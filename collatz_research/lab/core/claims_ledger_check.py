"""Machine-checked verification of theory/39_CLAIMS_LEDGER.md against Lean 4 kernel axioms."""

from __future__ import annotations

import argparse
import os
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile
from dataclasses import dataclass

ALLOWED_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})

FORBIDDEN_PATTERNS = [
    (r"\bsorry\b", "sorry"),
    (r"\badmit\b", "admit"),
    (r"\baxiom\b", "axiom"),
    (r"\bopaque\b", "opaque"),
    (r"\bunsafe\b", "unsafe"),
    (r"@\[implemented_by\]", "@[implemented_by]"),
    (r"\bSystem\.exit\b", "System.exit"),
    (r"\bIO\.FS\b", "IO.FS"),
    (r"\bdecide\s*\+\s*kernel\b", "decide +kernel"),
    (r"\bnative_decide\b", "native_decide"),
    (r"\bsorryAx\b", "sorryAx"),
    (r"\bofReduceBool\b", "ofReduceBool"),
    (r"\bMathlib\b", "Mathlib"),
    (r"\bLean\.", "Lean.*"),
]
FORBIDDEN_RE = re.compile("|".join(p for p, _ in FORBIDDEN_PATTERNS))

THEOREM_REF_RE = re.compile(
    r"`((?:CollatzResearch|CollatzBenchmarks)\.[A-Za-z_][A-Za-z0-9_'.]*)`"
    r"\s*\(\s*`(lean/[^`]+\.lean):(\d+)`\s*\)"
)
BACKTICK_IDENT_RE = re.compile(r"`([^`]+)`")
TIER_RE = re.compile(r"^Tier ([1-5])$")
NOVELTY_RE = re.compile(r"^\(([a-e])\)$")
AXIOM_DEPS_RE = re.compile(r"^'([^']+)' depends on axioms: \[([^\]]*)\]\s*$")
AXIOM_START_RE = re.compile(r"^'[^']+' (?:depends on axioms:|does not depend on any axioms)")
AXIOM_NONE_RE = re.compile(r"^'([^']+)' does not depend on any axioms\s*$")


@dataclass
class TheoremRef:
    full_name: str
    namespace: str
    decl_name: str
    rel_path: str
    line: int


@dataclass
class LedgerRow:
    row_id: str
    stage: str
    statement: str
    source: str
    axioms_cell: str
    tier: int
    novelty: str
    caveats: str
    mode: str  # "lean" or "nonlean"
    theorems: list[TheoremRef]


def strip_lean_comments_and_strings(text: str) -> str:
    """Strip `--` line comments, nested `/- ... -/` block comments, and string literals
    while preserving line breaks."""
    out: list[str] = []
    i = 0
    n = len(text)
    depth = 0
    in_str = False
    while i < n:
        ch = text[i]
        if depth > 0:
            if text[i : i + 2] == "/-":
                depth += 1
                out.append("  ")
                i += 2
            elif text[i : i + 2] == "-/":
                depth -= 1
                out.append("  ")
                i += 2
            elif ch == "\n":
                out.append("\n")
                i += 1
            else:
                out.append(" ")
                i += 1
        elif in_str:
            if ch == "\\" and i + 1 < n:
                out.append(" \n" if text[i + 1] == "\n" else "  ")
                i += 2
            elif ch == '"':
                in_str = False
                out.append(" ")
                i += 1
            elif ch == "\n":
                in_str = False
                out.append("\n")
                i += 1
            else:
                out.append(" ")
                i += 1
        else:
            if text[i : i + 2] == "/-":
                depth = 1
                out.append("  ")
                i += 2
            elif text[i : i + 2] == "--":
                while i < n and text[i] != "\n":
                    out.append(" ")
                    i += 1
            elif ch == '"':
                in_str = True
                out.append(" ")
                i += 1
            else:
                out.append(ch)
                i += 1
    return "".join(out)


def split_md_row(line: str) -> list[str]:
    stripped = line.strip()
    if not (stripped.startswith("|") and stripped.endswith("|")):
        raise ValueError(f"Malformed Markdown table row: {line!r}")
    inner = stripped[1:-1]
    return [cell.strip() for cell in inner.split("|")]


def parse_ledger(ledger_path: pathlib.Path) -> list[LedgerRow]:
    lines = ledger_path.read_text(encoding="utf-8").splitlines()
    header_idx = None
    for idx, line in enumerate(lines):
        if line.strip().startswith("|") and "Plain Mathematical Statement" in line and "#print axioms" in line:
            header_idx = idx
            break
    if header_idx is None:
        raise ValueError(f"Could not find 8-column claims table header in {ledger_path}")

    headers = split_md_row(lines[header_idx])
    if len(headers) != 8:
        raise ValueError(f"Expected 8 columns in table header, got {len(headers)}: {headers}")

    if header_idx + 1 >= len(lines):
        raise ValueError("Missing table separator row after header")
    sep_cells = split_md_row(lines[header_idx + 1])
    if len(sep_cells) != 8 or not all(set(c.replace(":", "").replace("-", "").strip()) == set() for c in sep_cells):
        raise ValueError(f"Invalid Markdown table separator row: {lines[header_idx + 1]!r}")

    rows: list[LedgerRow] = []
    seen_ids: set[str] = set()
    for line_num, line in enumerate(lines[header_idx + 2 :], start=header_idx + 3):
        s = line.strip()
        if not s or not s.startswith("|"):
            break
        cells = split_md_row(s)
        if len(cells) != 8:
            raise ValueError(f"Line {line_num}: expected 8 columns, got {len(cells)}")
        row_id, stage, stmt, source, axioms_cell, tier_s, novelty_s, caveats = cells
        if not row_id or row_id in seen_ids:
            raise ValueError(f"Line {line_num}: duplicate or empty ID {row_id!r}")
        seen_ids.add(row_id)

        tier_m = TIER_RE.match(tier_s)
        if not tier_m:
            raise ValueError(f"Row {row_id}: invalid Tier {tier_s!r} (expected 'Tier 1'..'Tier 5')")
        tier = int(tier_m.group(1))

        nov_m = NOVELTY_RE.match(novelty_s)
        if not nov_m:
            raise ValueError(f"Row {row_id}: invalid Novelty {novelty_s!r} (expected '(a)'..'(e)')")
        novelty = f"({nov_m.group(1)})"

        has_nonlean_tag = ("theory only" in source) or ("numerics only" in source)
        refs: list[TheoremRef] = []
        for m in THEOREM_REF_RE.finditer(source):
            full_name, rel_path, ln_str = m.groups()
            ns = full_name.split(".", 1)[0]
            decl_name = full_name.rsplit(".", 1)[1]
            refs.append(
                TheoremRef(
                    full_name=full_name,
                    namespace=ns,
                    decl_name=decl_name,
                    rel_path=rel_path,
                    line=int(ln_str),
                )
            )

        if has_nonlean_tag:
            if refs or ".lean" in source:
                raise ValueError(f"Row {row_id}: mixes non-Lean mode with Lean file/theorem reference: {source!r}")
            if not axioms_cell.strip("` ").startswith("N/A"):
                raise ValueError(f"Row {row_id}: non-Lean row must have '#print axioms' starting with 'N/A', got {axioms_cell!r}")
            mode = "nonlean"
        else:
            if not refs:
                raise ValueError(
                    f"Row {row_id}: Lean row must use `<Namespace>.<thm>` (`lean/...:<line>`), got {source!r}"
                )
            # Ensure every `.lean:` reference in the cell matched the strict pattern
            lean_ref_count = len(re.findall(r"\.lean:\d+", source))
            if lean_ref_count != len(refs):
                raise ValueError(
                    f"Row {row_id}: found {lean_ref_count} `.lean:<line>` occurrences but only {len(refs)} "
                    f"properly qualified `<Namespace>.<thm>` (`lean/...:<line>`) entries in {source!r}"
                )
            mode = "lean"

        rows.append(
            LedgerRow(
                row_id=row_id,
                stage=stage,
                statement=stmt,
                source=source,
                axioms_cell=axioms_cell,
                tier=tier,
                novelty=novelty,
                caveats=caveats,
                mode=mode,
                theorems=refs,
            )
        )

    if not (25 <= len(rows) <= 200):
        raise ValueError(f"Ledger row count must be in [25, 200], found {len(rows)}")
    return rows


def verify_source_locations(rows: list[LedgerRow], repo_root: pathlib.Path) -> list[str]:
    errors: list[str] = []
    file_cache: dict[pathlib.Path, list[str]] = {}
    for row in rows:
        for ref in row.theorems:
            fpath = repo_root / ref.rel_path
            if not fpath.is_file():
                errors.append(f"{row.row_id}: referenced Lean file does not exist: {fpath}")
                continue
            lines = file_cache.get(fpath)
            if lines is None:
                lines = fpath.read_text(encoding="utf-8").splitlines()
                file_cache[fpath] = lines
            if not (1 <= ref.line <= len(lines)):
                errors.append(f"{row.row_id}: line {ref.line} out of range in {ref.rel_path} (1..{len(lines)})")
                continue
            lo = max(1, ref.line - 3)
            hi = min(len(lines), ref.line + 3)
            decl_rx = re.compile(rf"\b(?:theorem|lemma)\s+{re.escape(ref.decl_name)}\b")
            matched = any(decl_rx.search(lines[ln - 1]) for ln in range(lo, hi + 1))
            if not matched:
                errors.append(
                    f"{row.row_id}: theorem/lemma `{ref.decl_name}` not found within ±3 lines of "
                    f"{ref.rel_path}:{ref.line}"
                )
    return errors


def scan_forbidden_tokens(lean_dir: pathlib.Path) -> list[str]:
    targets: list[pathlib.Path] = []
    agg = lean_dir / "CollatzResearch.lean"
    if agg.is_file():
        targets.append(agg)
    targets.extend(sorted((lean_dir / "CollatzResearch").glob("*.lean")))
    main_results = lean_dir / "MainResults.lean"
    if main_results.is_file():
        targets.append(main_results)
    bench_dir = lean_dir / "Benchmarks"
    if bench_dir.is_dir():
        targets.extend(sorted(bench_dir.glob("*.lean")))

    hits: list[str] = []
    for fpath in targets:
        cleaned = strip_lean_comments_and_strings(fpath.read_text(encoding="utf-8"))
        for lineno, line in enumerate(cleaned.splitlines(), start=1):
            for m in FORBIDDEN_RE.finditer(line):
                hits.append(f"{fpath.relative_to(lean_dir.parent)}:{lineno}: forbidden token `{m.group(0)}`")
    return hits


def find_lake_executable(explicit_lake: str | None) -> str:
    if explicit_lake:
        return explicit_lake
    found = shutil.which("lake")
    if found:
        return found
    elan_bin = pathlib.Path.home() / ".elan" / "bin"
    for cand in ("lake.exe", "lake"):
        p = elan_bin / cand
        if p.is_file():
            return str(p)
    raise FileNotFoundError("Could not locate `lake` on PATH or in ~/.elan/bin")


def parse_expected_axioms_cell(cell: str) -> set[str] | None:
    """Parse ledger `#print axioms` cell into a set of axiom names, or None if unrecognized."""
    cleaned = cell.strip().strip("`").strip()
    lower = cleaned.lower()
    if lower in {"none", "no axioms", "empty", "∅"}:
        return set()
    parts = [p.strip().strip("`").strip() for p in cleaned.split(",") if p.strip()]
    if not parts:
        return None
    if all(p in ALLOWED_AXIOMS for p in parts):
        return set(parts)
    return None


def run_lake_env_lean(lake_exe: str, lean_dir: pathlib.Path, check_file: pathlib.Path) -> tuple[int, str]:
    env = os.environ.copy()
    elan_bin = str(pathlib.Path.home() / ".elan" / "bin")
    if elan_bin not in env.get("PATH", ""):
        env["PATH"] = elan_bin + os.pathsep + env.get("PATH", "")
    proc = subprocess.run(
        [lake_exe, "env", "lean", str(check_file)],
        cwd=str(lean_dir),
        env=env,
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
    )
    combined = "\n".join(part for part in (proc.stdout, proc.stderr) if part.strip())
    return proc.returncode, combined


def parse_lean_outputs(output: str) -> tuple[dict[str, set[str]], dict[str, str]]:
    """Parse `#print axioms` blocks and `#check` lines from `lake env lean` output."""
    axioms_map: dict[str, set[str]] = {}
    checks_map: dict[str, str] = {}
    lines = output.splitlines()
    i = 0
    while i < len(lines):
        line = lines[i].strip()
        m_none = AXIOM_NONE_RE.match(line)
        if m_none:
            axioms_map[m_none.group(1)] = set()
            i += 1
            continue
        m_deps = AXIOM_DEPS_RE.match(line)
        if m_deps:
            thm = m_deps.group(1)
            raw_list = m_deps.group(2).strip()
            axioms = {tok.strip() for tok in raw_list.split(",") if tok.strip()} if raw_list else set()
            axioms_map[thm] = axioms
            i += 1
            continue
        m_deps_start = re.match(r"^'([^']+)' depends on axioms: \[(.*)$", line)
        if m_deps_start:
            thm = m_deps_start.group(1)
            buf = [m_deps_start.group(2)]
            j = i + 1
            while j < len(lines) and "]" not in buf[-1]:
                buf.append(lines[j].strip())
                j += 1
            joined = " ".join(buf)
            raw_list = joined.split("]", 1)[0].strip()
            axioms = {tok.strip() for tok in raw_list.split(",") if tok.strip()} if raw_list else set()
            axioms_map[thm] = axioms
            i = j
            continue
        # Multi-line `#check` output starts with `<full_name> ... :`
        m_chk = re.match(r"^((?:CollatzResearch|CollatzBenchmarks)\.[A-Za-z0-9_'.]+)\b(.*)$", line)
        if m_chk and "depends on axioms" not in line and "does not depend on any axioms" not in line:
            thm = m_chk.group(1)
            buf = [line]
            j = i + 1
            while j < len(lines):
                nxt = lines[j]
                if not nxt.strip():
                    break
                if AXIOM_START_RE.match(nxt.strip()):
                    break
                if re.match(r"^(?:CollatzResearch|CollatzBenchmarks)\.[A-Za-z0-9_'.]+\b", nxt.strip()):
                    break
                if re.match(r"^[^:\s]+\.lean:\d+:\d+:", nxt):
                    break
                buf.append(nxt.strip())
                j += 1
            checks_map[thm] = " ".join(buf)
            i = j
            continue
        i += 1
    return axioms_map, checks_map


def verify_lean_kernel(
    rows: list[LedgerRow],
    repo_root: pathlib.Path,
    lean_dir: pathlib.Path,
    lake_exe: str,
    verbose: bool,
) -> list[str]:
    errors: list[str] = []
    cr_theorems: list[tuple[LedgerRow, TheoremRef]] = []
    bench_groups: dict[str, list[tuple[LedgerRow, TheoremRef]]] = {}

    for row in rows:
        for ref in row.theorems:
            if ref.namespace == "CollatzResearch":
                cr_theorems.append((row, ref))
            elif ref.namespace == "CollatzBenchmarks":
                bench_groups.setdefault(ref.rel_path, []).append((row, ref))
            else:
                errors.append(f"{row.row_id}: unsupported namespace {ref.namespace!r}")

    observed_axioms: dict[str, set[str]] = {}
    observed_checks: dict[str, str] = {}

    with tempfile.TemporaryDirectory(prefix="collatz_ledger_check_") as tmpdir_str:
        tmpdir = pathlib.Path(tmpdir_str)

        # 1. CollatzResearch library theorems
        if cr_theorems:
            cr_lines = ["import CollatzResearch", ""]
            seen_cr: set[str] = set()
            for row, ref in cr_theorems:
                if ref.full_name in seen_cr:
                    continue
                seen_cr.add(ref.full_name)
                cr_lines.append(f"#print axioms {ref.full_name}")
                if row.tier in (2, 5):
                    cr_lines.append(f"#check {ref.full_name}")
            cr_file = tmpdir / "check_collatz_research.lean"
            cr_file.write_text("\n".join(cr_lines) + "\n", encoding="utf-8")
            rc, out = run_lake_env_lean(lake_exe, lean_dir, cr_file)
            if rc != 0:
                errors.append(f"lake env lean failed on CollatzResearch check file (exit {rc}):\n{out}")
            else:
                ax, chk = parse_lean_outputs(out)
                observed_axioms.update(ax)
                observed_checks.update(chk)

        # 2. Standalone Benchmarks theorems
        for rel_path, items in sorted(bench_groups.items()):
            src_path = repo_root / rel_path
            src_text = src_path.read_text(encoding="utf-8")
            extra_lines = ["", "-- Generated ledger axiom checks"]
            seen_b: set[str] = set()
            for row, ref in items:
                if ref.full_name in seen_b:
                    continue
                seen_b.add(ref.full_name)
                extra_lines.append(f"#print axioms {ref.full_name}")
                if row.tier in (2, 5):
                    extra_lines.append(f"#check {ref.full_name}")
            b_file = tmpdir / f"check_{src_path.stem}.lean"
            b_file.write_text(src_text + "\n".join(extra_lines) + "\n", encoding="utf-8")
            rc, out = run_lake_env_lean(lake_exe, lean_dir, b_file)
            if rc != 0:
                errors.append(f"lake env lean failed on standalone {rel_path} (exit {rc}):\n{out}")
            else:
                ax, chk = parse_lean_outputs(out)
                observed_axioms.update(ax)
                observed_checks.update(chk)

    # Validate every Lean row against observed kernel outputs
    for row in rows:
        if row.mode != "lean":
            continue
        row_ax_sets: list[set[str]] = []
        for ref in row.theorems:
            if ref.full_name not in observed_axioms:
                errors.append(f"{row.row_id}: `#print axioms` output missing for {ref.full_name}")
                continue
            ax_set = observed_axioms[ref.full_name]
            bad = ax_set - ALLOWED_AXIOMS
            if bad:
                errors.append(
                    f"{row.row_id}: {ref.full_name} depends on non-standard axioms: {sorted(bad)}"
                )
            row_ax_sets.append(ax_set)

            if verbose:
                ax_desc = ", ".join(sorted(ax_set)) if ax_set else "no axioms"
                print(f"  [{row.row_id}] {ref.full_name} -> {ax_desc}")

            # Verify explicit conditional hypothesis parameters for Tier 2 and Tier 5
            if row.tier == 2:
                sig = observed_checks.get(ref.full_name, "")
                if "Log23IrrationalityMeasure 14 458" not in sig:
                    errors.append(
                        f"{row.row_id} (Tier 2): expected explicit `Log23IrrationalityMeasure 14 458` in "
                        f"`#check {ref.full_name}`, got: {sig!r}"
                    )
            elif row.tier == 5:
                sig = observed_checks.get(ref.full_name, "")
                if ("EffectiveABC" not in sig) and ("PolyMinEKGrowth" not in sig):
                    errors.append(
                        f"{row.row_id} (Tier 5): expected `EffectiveABC` or `PolyMinEKGrowth` in "
                        f"`#check {ref.full_name}`, got: {sig!r}"
                    )

        # Cross-check ledger `#print axioms` cell against observed union of axioms
        if row_ax_sets:
            observed_union = set().union(*row_ax_sets)
            expected_set = parse_expected_axioms_cell(row.axioms_cell)
            if expected_set is None:
                errors.append(
                    f"{row.row_id}: invalid `#print axioms` cell {row.axioms_cell!r} "
                    f"(observed: {sorted(observed_union) or 'no axioms'})"
                )
            elif expected_set != observed_union:
                errors.append(
                    f"{row.row_id}: ledger `#print axioms` cell {sorted(expected_set) or ['no axioms']} "
                    f"does not match Lean output {sorted(observed_union) or ['no axioms']}"
                )

    return errors


def main() -> int:
    repo_root = pathlib.Path(__file__).resolve().parents[2]
    parser = argparse.ArgumentParser(description="Verify theory/39_CLAIMS_LEDGER.md against Lean 4 kernel.")
    parser.add_argument(
        "--ledger",
        default=str(repo_root / "theory" / "core" / "39_CLAIMS_LEDGER.md"),
        help="Path to claims ledger markdown file.",
    )
    parser.add_argument(
        "--lean-dir",
        default=str(repo_root / "lean"),
        help="Path to Lean project directory (containing lakefile.toml).",
    )
    parser.add_argument("--lake", default=None, help="Optional explicit path to `lake` executable.")
    parser.add_argument("--verbose", action="store_true", help="Print per-theorem axiom details.")
    args = parser.parse_args()

    ledger_path = pathlib.Path(args.ledger)
    if not ledger_path.is_absolute():
        ledger_path = (pathlib.Path.cwd() / ledger_path).resolve()
    lean_dir = pathlib.Path(args.lean_dir)
    if not lean_dir.is_absolute():
        lean_dir = (pathlib.Path.cwd() / lean_dir).resolve()

    if not ledger_path.is_file():
        print(f"ERROR: ledger not found: {ledger_path}", file=sys.stderr)
        return 1
    if not (lean_dir / "lakefile.toml").is_file():
        print(f"ERROR: Lean project directory missing lakefile.toml: {lean_dir}", file=sys.stderr)
        return 1

    try:
        rows = parse_ledger(ledger_path)
    except ValueError as exc:
        print(f"ERROR parsing ledger: {exc}", file=sys.stderr)
        return 1

    lean_rows = [r for r in rows if r.mode == "lean"]
    nonlean_rows = [r for r in rows if r.mode == "nonlean"]
    total_theorems = sum(len(r.theorems) for r in lean_rows)
    print(
        f"Parsed {len(rows)} ledger rows ({len(lean_rows)} Lean rows covering {total_theorems} theorems, "
        f"{len(nonlean_rows)} non-Lean rows)."
    )

    all_errors: list[str] = []

    loc_errors = verify_source_locations(rows, repo_root)
    all_errors.extend(loc_errors)

    hygiene_hits = scan_forbidden_tokens(lean_dir)
    all_errors.extend(hygiene_hits)

    try:
        lake_exe = find_lake_executable(args.lake)
    except FileNotFoundError as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        return 1

    if not loc_errors:
        kernel_errors = verify_lean_kernel(rows, repo_root, lean_dir, lake_exe, args.verbose)
        all_errors.extend(kernel_errors)

    if all_errors:
        print("FAILED claims_ledger_check:", file=sys.stderr)
        for err in all_errors:
            print(f"  - {err}", file=sys.stderr)
        return 1

    print(
        f"PASS: All {total_theorems} Lean theorems verified via `lake env lean`; "
        f"0 forbidden tokens; all axioms within {sorted(ALLOWED_AXIOMS)}."
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
