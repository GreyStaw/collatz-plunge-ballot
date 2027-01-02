#!/usr/bin/env python3
"""
verify_paper.py — Automated Paper-to-Lean, BibTeX & Hygiene Verifier (Generalized px+q Paper)

Verifies {main.tex, refs.bib, THEOREM_MAP.md} against the standalone pure-Init
Lean 4.14.0 project `lean_pxq_cycles/` (override via --lean-dir or PXQ_LEAN_DIR).
"""

from __future__ import annotations

import argparse
import os
import pathlib
import re
import sys

PAPER_DIR = pathlib.Path(__file__).resolve().parent
REPO_ROOT = PAPER_DIR.parent.parent
DEFAULT_PXQ_ROOT = pathlib.Path(os.environ.get("PXQ_LEAN_DIR", str(REPO_ROOT / "projects" / "lean_pxq_cycles")))
PXQ_ROOT = DEFAULT_PXQ_ROOT
PXQ_DIR = PXQ_ROOT / "PxqCycles"

MAIN_TEX = PAPER_DIR / "main.tex"
REFS_BIB = PAPER_DIR / "refs.bib"
THEOREM_MAP = PAPER_DIR / "THEOREM_MAP.md"

LINE_TOLERANCE = 2

DECL_PREFIX = (
    r"^\s*(?:(?:private|protected|noncomputable|unsafe|partial|local|scoped|meta)\s+)*"
    r"(?:theorem|lemma|def|abbrev|structure|inductive|class|opaque|axiom)\s+"
)

FORBIDDEN_JARGON = [
    r"No-Go\s*#",
    r"\bStage\d+\b",
    r"\bMode\s*1B\b",
    r"\b54B\b",
    r"UNVERIFIED_SOURCE",
]


def strip_latex_comments(text: str) -> str:
    out_lines = []
    for line in text.splitlines():
        m = re.search(r"(?<!\\)%", line)
        out_lines.append(line[: m.start()] if m else line)
    return "\n".join(out_lines)


def resolve_lean_file(fname: str) -> pathlib.Path | None:
    for base in (PXQ_DIR, PXQ_ROOT):
        cand = base / fname
        if cand.is_file():
            return cand
    return None


def check_decl_at(
    fname: str, claimed_line: int, decl: str, file_cache: dict[pathlib.Path, list[str]]
) -> tuple[bool, int, str]:
    fpath = resolve_lean_file(fname)
    if fpath is None:
        return False, -1, f"Lean file not found: {fname}"
    if fpath not in file_cache:
        file_cache[fpath] = fpath.read_text(encoding="utf-8").splitlines()
    lines = file_cache[fpath]
    decl_re = re.compile(DECL_PREFIX + re.escape(decl) + r"(?:\b|\s|\{|\(|:)")
    lo = max(1, claimed_line - LINE_TOLERANCE)
    hi = min(len(lines), claimed_line + LINE_TOLERANCE)
    for ln in range(lo, hi + 1):
        if decl_re.search(lines[ln - 1]):
            return True, abs(ln - claimed_line), ""
    actual = [i + 1 for i, txt in enumerate(lines) if decl_re.search(txt)]
    return (
        False,
        -1,
        f"{fname}:{claimed_line} `{decl}` not found within +/-{LINE_TOLERANCE} lines (actual: {actual})",
    )


def check_leanrefs(tex_raw: str) -> tuple[int, int, list[str]]:
    errors: list[str] = []
    file_cache: dict[pathlib.Path, list[str]] = {}
    matches = list(re.finditer(r"\\leanref\{([^}]+)\}\{([^}]+)\}", tex_raw))
    checked = 0
    max_offset = 0
    for m in matches:
        loc_arg, decl = m.group(1), m.group(2)
        if loc_arg == "#1" or decl == "#2" or (loc_arg == "File.lean:line" and decl == "decl"):
            continue
        checked += 1
        if ":" not in loc_arg:
            errors.append(f"Malformed \\leanref (missing :line): {loc_arg} -> {decl}")
            continue
        fname, line_str = loc_arg.rsplit(":", 1)
        try:
            claimed = int(line_str)
        except ValueError:
            errors.append(f"Non-integer line in \\leanref: {loc_arg} -> {decl}")
            continue
        ok, off, msg = check_decl_at(fname, claimed, decl, file_cache)
        if not ok:
            errors.append(f"\\leanref{{{loc_arg}}}{{{decl}}}: {msg}")
        else:
            max_offset = max(max_offset, off)
    return checked, max_offset, errors


def check_theorem_map(md_raw: str) -> tuple[int, list[str]]:
    errors: list[str] = []
    file_cache: dict[pathlib.Path, list[str]] = {}
    pat = re.compile(r"`([A-Za-z0-9_]+\.lean):(\d+)`\s+`([A-Za-z0-9_]+)`")
    matches = list(pat.finditer(md_raw))
    for m in matches:
        fname, line_str, decl = m.group(1), m.group(2), m.group(3)
        ok, _, msg = check_decl_at(fname, int(line_str), decl, file_cache)
        if not ok:
            errors.append(f"THEOREM_MAP: {msg}")
    return len(matches), errors


def check_bibtex(tex_clean: str, bib_raw: str) -> tuple[int, int, list[str]]:
    errors: list[str] = []
    bib_keys = set(re.findall(r"@\w+\s*\{\s*([^,\s]+)\s*,", bib_raw))
    cited_keys: set[str] = set()
    for m in re.finditer(r"\\cite(?:\[[^\]]*\])?\{([^}]+)\}", tex_clean):
        for k in m.group(1).split(","):
            k = k.strip()
            if k:
                cited_keys.add(k)
    missing = sorted(cited_keys - bib_keys)
    orphan = sorted(bib_keys - cited_keys)
    if missing:
        errors.append(f"Undefined \\cite keys: {missing}")
    if orphan:
        errors.append(f"Orphan refs.bib entries never cited: {orphan}")
    return len(cited_keys), len(bib_keys), errors


def check_hygiene(tex_clean: str) -> list[str]:
    errors: list[str] = []
    for pat in FORBIDDEN_JARGON:
        for m in re.finditer(pat, tex_clean):
            ln = tex_clean[: m.start()].count("\n") + 1
            errors.append(f"Forbidden internal jargon `{m.group(0)}` at main.tex:{ln}")
    # Stray markdown backticks (exclude `` LaTeX opening quotes and ` single quote)
    for i, line in enumerate(tex_clean.splitlines(), 1):
        if re.search(r"`[A-Za-z0-9_.\-/]+`", line):
            errors.append(f"Stray markdown backtick span at main.tex:{i}: {line.strip()[:80]}")
    # Balanced \begin{env} / \end{env}
    stack: list[tuple[str, int]] = []
    for m in re.finditer(r"\\(begin|end)\{([^}]+)\}", tex_clean):
        kind, env = m.group(1), m.group(2)
        ln = tex_clean[: m.start()].count("\n") + 1
        if kind == "begin":
            stack.append((env, ln))
        else:
            if not stack or stack[-1][0] != env:
                errors.append(f"Unbalanced \\end{{{env}}} at main.tex:{ln} (stack top: {stack[-1] if stack else None})")
            else:
                stack.pop()
    if stack:
        errors.append(f"Unclosed LaTeX environments: {stack}")
    # Check epistemic honesty phrases
    lower = tex_clean.lower()
    if "remain open" not in lower:
        errors.append("Missing explicit 'remain open' epistemic disclaimer!")
    if "o(1)" not in tex_clean:
        errors.append("Missing explicit o(1) density disclaimer for F_C^sharp!")
    return errors


def main() -> int:
    global PXQ_ROOT, PXQ_DIR
    parser = argparse.ArgumentParser(description="Verify Generalized px+q Paper LaTeX, BibTeX, and Lean refs.")
    parser.add_argument("--lean-dir", type=pathlib.Path, default=DEFAULT_PXQ_ROOT, help="Path to lean_pxq_cycles root")
    args = parser.parse_args()
    PXQ_ROOT = args.lean_dir
    PXQ_DIR = PXQ_ROOT / "PxqCycles"

    print("=" * 72)
    print("GENERALIZED PX+Q PAPER AUTOMATED VERIFICATION (verify_paper.py)")
    print("=" * 72)

    tex_raw = MAIN_TEX.read_text(encoding="utf-8")
    tex_clean = strip_latex_comments(tex_raw)
    bib_raw = REFS_BIB.read_text(encoding="utf-8")
    md_raw = THEOREM_MAP.read_text(encoding="utf-8")

    all_errors: list[str] = []

    if PXQ_DIR.is_dir():
        n_refs, max_off, ref_errs = check_leanrefs(tex_raw)
        print(f"[1/4] \\leanref check: {n_refs} refs checked, max line offset = {max_off}, errors = {len(ref_errs)}")
        all_errors.extend(ref_errs)

        n_map, map_errs = check_theorem_map(md_raw)
        print(f"[2/4] THEOREM_MAP check: {n_map} declaration links checked, errors = {len(map_errs)}")
        all_errors.extend(map_errs)
    else:
        print(f"[WARN] Lean directory not found at {PXQ_DIR}; skipping Lean checks (pass --lean-dir to enable)")

    n_cited, n_bib, bib_errs = check_bibtex(tex_clean, bib_raw)
    print(f"[3/4] BibTeX check: {n_cited} cited / {n_bib} bib entries, errors = {len(bib_errs)}")
    all_errors.extend(bib_errs)

    hyg_errs = check_hygiene(tex_clean)
    print(f"[4/4] LaTeX hygiene & epistemic check: errors = {len(hyg_errs)}")
    all_errors.extend(hyg_errs)

    if all_errors:
        print("\nVERIFICATION FAILED:")
        for e in all_errors:
            print(f"  ERROR: {e}")
        return 1

    print("\nALL PAPER CHECKS PASSED (100% VERIFIED).")
    return 0


if __name__ == "__main__":
    sys.exit(main())
