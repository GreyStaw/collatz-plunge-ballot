#!/usr/bin/env python3
"""Independent Lean 4.14.0 kernel replay & static security/hygiene gate.

Verifies `MainResults`, `CollatzResearch`, and all `Stage16*`–`Stage18*` modules
(`Stage16DivergenceReduction`, `Stage16TrackResults`, `Stage17UpwardKL`,
`Stage17TrackResults`, `Stage18KLBootstrap`, `Stage18TrackResults`) by:
  1. Checking toolchain version (`leanprover/lean4:v4.14.0`) and `lean4checker`
     availability;
  2. Performing a repository-wide static security & hygiene scan across all
     `.lean` files under `lean/` (comments/docstrings/string literals stripped);
  3. Compiling `lean/MainResults.lean` to an isolated temporary `.olean` and
     building the native `lean/Replay/ReplayCheck.lean` kernel replay driver in
     a temporary directory (never modifying `lean/CollatzResearch/`,
     `lean/MainResults.lean`, `lean/CollatzResearch.lean`, or `lean-toolchain`);
  4. Replaying every safe constant from `mkEmptyEnvironment` through the Lean
     `v4.14.0` C++ kernel (`Environment.addDecl` with `maxHeartbeats := 0`,
     `debug.skipKernelTC := false`, `trustLevel := 0`) and confirming all 48
     `MainResults.main_*` theorems, zero custom axioms, and zero `opaque`s;
  5. Emitting S13-D3 compute-accounting telemetry (`workers`, `wall_sec`,
     `cpu_sec` via `psutil`, `max_time_sec`, `median_time_sec`).

Honesty note:
  Verbatim `Lean.Environment.replay` in `v4.14.0` hardcodes `Options.empty`
  (`maxHeartbeats = 200000`), which hits `(kernel) deterministic timeout` on
  `CollatzResearch.Stage18TrackResults` and
  `CollatzResearch.TwoPeakAndLowThresholdNonexistence`. `ReplayCheck.lean`
  uses the identical `Lean.Replay` traversal with `maxHeartbeats = 0` so every
  declaration still goes through full C++ kernel type-checking without
  `debug.skipKernelTC`.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
from datetime import datetime, timezone
from fractions import Fraction
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time
from typing import Sequence

try:
    import psutil  # type: ignore[import-untyped]
except Exception:  # pragma: no cover
    psutil = None  # type: ignore[assignment]


REQUIRED_TOOLCHAIN = "leanprover/lean4:v4.14.0"
REQUIRED_STAGE_MODULES = (
    "CollatzResearch.Stage16DivergenceReduction",
    "CollatzResearch.Stage16TrackResults",
    "CollatzResearch.Stage17UpwardKL",
    "CollatzResearch.Stage17TrackResults",
    "CollatzResearch.Stage18KLBootstrap",
    "CollatzResearch.Stage18TrackResults",
    "CollatzResearch.Stage19ChristoffelExtremal",
    "CollatzResearch.Stage19Half2Results",
)
ALLOWED_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
OPAQUE_WHITELIST: frozenset[str] = frozenset()

# Strict forbidden patterns for proof/library/facade/benchmark `.lean` files
PROOF_FORBIDDEN_PATTERNS: tuple[tuple[str, str], ...] = (
    (r"\bsorry\b", "sorry"),
    (r"\badmit\b", "admit"),
    (r"\baxiom\b", "axiom"),
    (r"\bsorryAx\b", "sorryAx"),
    (r"\bnative_decide\b", "native_decide"),
    (r"\bofReduceBool\b", "ofReduceBool"),
    (r"\bMathlib\b", "Mathlib"),
    (r"\bunsafe\b", "unsafe"),
    (r"@\[extern\b", "@[extern]"),
    (r"\bimplemented_by\b", "implemented_by"),
    (r"\baddDecl\b", "addDecl"),
    (r"\baddAndCompile\b", "addAndCompile"),
    (r"\baddDeclWithoutChecking\b", "addDeclWithoutChecking"),
    (r"\bskipKernelTC\b", "skipKernelTC"),
    (r"\bMetaM\b", "MetaM"),
    (r"\bElab\b", "Elab"),
    (r"\bCommandElabM\b", "CommandElabM"),
    (r"\bTermElabM\b", "TermElabM"),
    (r"\bTacticM\b", "TacticM"),
    (r"\bCoreM\b", "CoreM"),
    (r"\bLean\.", "Lean.*"),
    (r"\bopaque\b", "opaque"),
)
PROOF_FORBIDDEN_RE = re.compile("|".join(p for p, _ in PROOF_FORBIDDEN_PATTERNS))

# Separate audit patterns for the standalone verifier driver in lean/Replay/
DRIVER_FORBIDDEN_PATTERNS: tuple[tuple[str, str], ...] = (
    (r"\bsorry\b", "sorry"),
    (r"\badmit\b", "admit"),
    (r"\baxiom\b", "axiom"),
    (r"\bsorryAx\b", "sorryAx"),
    (r"\bnative_decide\b", "native_decide"),
    (r"\bofReduceBool\b", "ofReduceBool"),
    (r"\bMathlib\b", "Mathlib"),
    (r"\bunsafe\b", "unsafe"),
    (r"@\[extern\b", "@[extern]"),
    (r"\bimplemented_by\b", "implemented_by"),
    (r"\baddDeclWithoutChecking\b", "addDeclWithoutChecking"),
    (r"\bskipKernelTC\b", "skipKernelTC"),
    (r"\bopaque\b", "opaque"),
)
DRIVER_FORBIDDEN_RE = re.compile("|".join(p for p, _ in DRIVER_FORBIDDEN_PATTERNS))


@dataclass
class ModuleReplayStat:
    mod_idx: int
    name: str
    total_consts: int
    safe_consts: int
    unsafe_partial_consts: int
    axioms: int
    opaques: int
    elapsed_ms: int


def utc_iso_now() -> str:
    return datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def measure_proc_cpu_sec(pid: int | None = None) -> float:
    if psutil is not None:
        try:
            proc = psutil.Process(pid)
            ct = proc.cpu_times()
            total = float(getattr(ct, "user", 0.0) + getattr(ct, "system", 0.0))
            try:
                children = proc.children(recursive=True)
            except (psutil.NoSuchProcess, psutil.AccessDenied, psutil.ZombieProcess):
                children = []
            for child in children:
                try:
                    cct = child.cpu_times()
                    total += float(getattr(cct, "user", 0.0) + getattr(cct, "system", 0.0))
                except (psutil.NoSuchProcess, psutil.AccessDenied, psutil.ZombieProcess):
                    continue
            return max(0.0, total)
        except Exception:
            if pid is not None and pid != os.getpid():
                return 0.0
    if pid is None or pid == os.getpid():
        try:
            t = os.times()
            return max(0.0, float(t.user + t.system + t.children_user + t.children_system))
        except Exception:
            return 0.0
    return 0.0


def exact_median_sec(samples_ms: Sequence[int]) -> Fraction:
    ordered = sorted(samples_ms)
    n = len(ordered)
    if n == 0:
        return Fraction(0)
    mid = n // 2
    if n % 2 == 1:
        return Fraction(ordered[mid], 1000)
    return Fraction(ordered[mid - 1] + ordered[mid], 2000)


def strip_lean_comments_and_strings(text: str) -> str:
    """Strip `--` comments, nested `/- ... -/` block comments/docstrings,
    and string literals while preserving line numbers."""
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


def run_subprocess_tracked(
    cmd: list[str],
    cwd: Path,
    env: dict[str, str],
    stream_lines: bool = False,
) -> tuple[int, str, float]:
    """Run subprocess while polling `psutil` process tree so child CPU seconds
    are accurately captured even on Windows after child exit."""
    proc = subprocess.Popen(
        cmd,
        cwd=str(cwd),
        env=env,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
        encoding="utf-8",
        errors="replace",
    )
    peak_tree_cpu: dict[int, float] = {}

    def _sample_tree() -> None:
        if psutil is None:
            return
        try:
            root = psutil.Process(proc.pid)
            procs = [root]
            try:
                procs.extend(root.children(recursive=True))
            except (psutil.NoSuchProcess, psutil.AccessDenied, psutil.ZombieProcess):
                pass
            for p in procs:
                try:
                    ct = p.cpu_times()
                    val = float(getattr(ct, "user", 0.0) + getattr(ct, "system", 0.0))
                    prev = peak_tree_cpu.get(p.pid, 0.0)
                    if val > prev:
                        peak_tree_cpu[p.pid] = val
                except (psutil.NoSuchProcess, psutil.AccessDenied, psutil.ZombieProcess):
                    continue
        except (psutil.NoSuchProcess, psutil.AccessDenied, psutil.ZombieProcess):
            pass

    output_lines: list[str] = []
    assert proc.stdout is not None
    # Poll in background/read lines cleanly; use non-blocking sampler thread if needed
    import threading

    stop_evt = threading.Event()

    def _sampler() -> None:
        while not stop_evt.is_set():
            _sample_tree()
            stop_evt.wait(0.05)
        _sample_tree()

    t = threading.Thread(target=_sampler, daemon=True)
    t.start()
    try:
        for line in proc.stdout:
            output_lines.append(line)
            if stream_lines:
                sys.stdout.write(f"    {line}")
                sys.stdout.flush()
        rc = proc.wait()
    finally:
        stop_evt.set()
        t.join(timeout=2.0)

    child_cpu = sum(peak_tree_cpu.values())
    return rc, "".join(output_lines), child_cpu


def find_lean_tools(lean_dir: Path) -> tuple[str, str, Path, str | None]:
    env = os.environ.copy()
    elan_bin = Path.home() / ".elan" / "bin"
    if elan_bin.is_dir() and str(elan_bin) not in env.get("PATH", ""):
        env["PATH"] = str(elan_bin) + os.pathsep + env.get("PATH", "")

    lake_exe = shutil.which("lake", path=env.get("PATH"))
    lean_exe = shutil.which("lean", path=env.get("PATH"))
    if not lake_exe or not lean_exe:
        raise FileNotFoundError("Could not locate `lake` and `lean` on PATH or ~/.elan/bin")

    lean4checker_exe = shutil.which("lean4checker", path=env.get("PATH"))
    if not lean4checker_exe:
        for cand in (elan_bin / "lean4checker.exe", elan_bin / "lean4checker"):
            if cand.is_file():
                lean4checker_exe = str(cand)
                break

    proc = subprocess.run(
        [lake_exe, "env", "lean", "--print-prefix"],
        cwd=str(lean_dir),
        env=env,
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
    )
    if proc.returncode != 0 or not proc.stdout.strip():
        raise RuntimeError(f"`lake env lean --print-prefix` failed: {proc.stderr or proc.stdout}")
    toolchain_prefix = Path(proc.stdout.strip().splitlines()[-1].strip())
    return lake_exe, lean_exe, toolchain_prefix, lean4checker_exe


def scan_repository_hygiene(lean_dir: Path) -> dict[str, object]:
    """Scan all `.lean` files under `lean_dir` (excluding `.lake/`)."""
    proof_files: list[Path] = []
    driver_files: list[Path] = []
    for p in sorted(lean_dir.rglob("*.lean")):
        if ".lake" in p.parts:
            continue
        if "Replay" in p.relative_to(lean_dir).parts:
            driver_files.append(p)
        else:
            proof_files.append(p)

    proof_hits: list[str] = []
    driver_hits: list[str] = []
    replay_import_hits: list[str] = []
    opaque_decls: list[str] = []
    checked_files: list[str] = []

    for fpath in proof_files:
        rel = str(fpath.relative_to(lean_dir.parent)).replace("\\", "/")
        checked_files.append(rel)
        raw = fpath.read_text(encoding="utf-8")
        cleaned = strip_lean_comments_and_strings(raw)
        for lineno, line in enumerate(cleaned.splitlines(), start=1):
            for m in PROOF_FORBIDDEN_RE.finditer(line):
                tok = m.group(0)
                if tok == "opaque":
                    opaque_decls.append(f"{rel}:{lineno}: {line.strip()}")
                    if line.strip() in OPAQUE_WHITELIST:
                        continue
                proof_hits.append(f"{rel}:{lineno}: forbidden token `{tok}`")
            if re.search(r"^\s*import\s+Replay\b", line):
                replay_import_hits.append(f"{rel}:{lineno}: imports Replay driver")

    for fpath in driver_files:
        rel = str(fpath.relative_to(lean_dir.parent)).replace("\\", "/")
        raw = fpath.read_text(encoding="utf-8")
        cleaned = strip_lean_comments_and_strings(raw)
        for lineno, line in enumerate(cleaned.splitlines(), start=1):
            for m in DRIVER_FORBIDDEN_RE.finditer(line):
                driver_hits.append(f"{rel}:{lineno}: forbidden token `{m.group(0)}` in Replay driver")

    return {
        "proof_file_count": len(proof_files),
        "driver_file_count": len(driver_files),
        "proof_hits": proof_hits,
        "driver_hits": driver_hits,
        "replay_import_hits": replay_import_hits,
        "opaque_decls": opaque_decls,
        "checked_files": checked_files,
    }


def parse_print_axioms_output(output: str) -> tuple[int, list[str]]:
    axiom_errors: list[str] = []
    checked = 0
    lines = output.splitlines()
    i = 0
    while i < len(lines):
        s = lines[i].strip()
        m_none = re.match(r"^'([^']+)' does not depend on any axioms\s*$", s)
        if m_none:
            checked += 1
            i += 1
            continue
        m_deps = re.match(r"^'([^']+)' depends on axioms: \[([^\]]*)\]\s*$", s)
        if m_deps:
            thm = m_deps.group(1)
            raw_list = m_deps.group(2).strip()
            axs = {tok.strip() for tok in raw_list.split(",") if tok.strip()}
            bad = axs - ALLOWED_AXIOMS
            if bad:
                axiom_errors.append(f"{thm}: non-standard axioms {sorted(bad)}")
            checked += 1
            i += 1
            continue
        m_start = re.match(r"^'([^']+)' depends on axioms: \[(.*)$", s)
        if m_start:
            thm = m_start.group(1)
            buf = [m_start.group(2)]
            j = i + 1
            while j < len(lines) and "]" not in buf[-1]:
                buf.append(lines[j].strip())
                j += 1
            raw_list = " ".join(buf).split("]", 1)[0].strip()
            axs = {tok.strip() for tok in raw_list.split(",") if tok.strip()}
            bad = axs - ALLOWED_AXIOMS
            if bad:
                axiom_errors.append(f"{thm}: non-standard axioms {sorted(bad)}")
            checked += 1
            i = j
            continue
        i += 1
    return checked, axiom_errors


def build_replay_binary(
    lean_dir: Path,
    lake_exe: str,
    toolchain_prefix: Path,
    tmpdir: Path,
    base_env: dict[str, str],
) -> tuple[Path, float]:
    driver_rel = Path("Replay") / "ReplayCheck.lean"
    driver_abs = lean_dir / driver_rel
    if not driver_abs.is_file():
        raise FileNotFoundError(f"Missing standalone replay driver: {driver_abs}")

    c_file = tmpdir / "ReplayCheck.c"
    o_file = tmpdir / "ReplayCheck.o"
    exe_name = "ReplayCheck_shared.exe" if os.name == "nt" else "ReplayCheck_shared"
    exe_file = tmpdir / exe_name

    total_child_cpu = 0.0
    rc, out, c1 = run_subprocess_tracked(
        [lake_exe, "env", "lean", "-c", str(c_file), str(driver_rel)],
        cwd=lean_dir,
        env=base_env,
    )
    total_child_cpu += c1
    if rc != 0:
        raise RuntimeError(f"Failed compiling ReplayCheck.lean to C (exit {rc}):\n{out}")

    clang = toolchain_prefix / "bin" / ("clang.exe" if os.name == "nt" else "clang")
    if not clang.is_file():
        raise FileNotFoundError(f"Toolchain clang not found at {clang}")

    rc, out, c2 = run_subprocess_tracked(
        [
            str(clang),
            "-I",
            str(toolchain_prefix / "include"),
            "--sysroot",
            str(toolchain_prefix),
            "-nostdinc",
            "-isystem",
            str(toolchain_prefix / "include" / "clang"),
            "-O2",
            "-fwrapv",
            "-c",
            str(c_file),
            "-o",
            str(o_file),
        ],
        cwd=lean_dir,
        env=base_env,
    )
    total_child_cpu += c2
    if rc != 0:
        raise RuntimeError(f"Failed compiling ReplayCheck.c (exit {rc}):\n{out}")

    link_cmd = [
        str(clang),
        "--sysroot",
        str(toolchain_prefix),
        "-fuse-ld=lld",
        "-o",
        str(exe_file),
        str(o_file),
        "-L",
        str(toolchain_prefix / "lib" / "lean"),
        "-L",
        str(toolchain_prefix / "lib"),
        "-lleanshared",
        "-lleanshared_1",
        "-lInit_shared",
        "-lleanrt",
        "-lc++",
        "-lc++abi",
        "-lgmp",
    ]
    if os.name == "nt":
        link_cmd.append("-Wl,--stack,104857600")
    rc, out, c3 = run_subprocess_tracked(link_cmd, cwd=lean_dir, env=base_env)
    total_child_cpu += c3
    if rc != 0:
        raise RuntimeError(f"Failed linking ReplayCheck binary (exit {rc}):\n{out}")

    return exe_file, total_child_cpu


def parse_replay_output(output: str) -> tuple[dict[str, str], list[ModuleReplayStat]]:
    summary: dict[str, str] = {}
    modules: list[ModuleReplayStat] = []
    for raw in output.splitlines():
        line = raw.strip()
        if line.startswith("MODULE|"):
            parts = line.split("|")
            # MODULE|idx|name|total=..|safe=..|unsafe_partial=..|axioms=..|opaques=..|ms=..
            kv = dict(item.split("=", 1) for item in parts[3:] if "=" in item)
            modules.append(
                ModuleReplayStat(
                    mod_idx=int(parts[1]),
                    name=parts[2],
                    total_consts=int(kv["total"]),
                    safe_consts=int(kv["safe"]),
                    unsafe_partial_consts=int(kv["unsafe_partial"]),
                    axioms=int(kv["axioms"]),
                    opaques=int(kv["opaques"]),
                    elapsed_ms=int(kv["ms"]),
                )
            )
        elif line.startswith("SUMMARY|"):
            parts = line.split("|")[1:]
            summary = dict(item.split("=", 1) for item in parts if "=" in item)
    return summary, modules


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Stage 19 Lean v4.14.0 Kernel Replay & Static Security Gate")
    parser.add_argument(
        "--targets",
        nargs="+",
        default=None,
        help="Optional Lean module(s) to replay (default: MainResults, covering CollatzResearch + all Stage16*-19*).",
    )
    parser.add_argument(
        "--smoke",
        action="store_true",
        help="Fast smoke check on CollatzResearch.Core only (for quick harness self-testing).",
    )
    parser.add_argument(
        "--strict-verbatim",
        action="store_true",
        help="Call Lean.Environment.replay verbatim with 200k heartbeat cap (expected to timeout on Stage18TrackResults/TwoPeak).",
    )
    parser.add_argument(
        "--json-out",
        default=None,
        help="Optional path to write structured JSON verification report.",
    )
    parser.add_argument(
        "--quiet-modules",
        action="store_true",
        help="Do not stream per-module replay lines.",
    )
    args = parser.parse_args(argv)

    repo_root = Path(__file__).resolve().parents[2]
    lean_dir = repo_root / "lean"
    toolchain_path = lean_dir / "lean-toolchain"

    t0_wall_ns = time.perf_counter_ns()
    t0_self_cpu = measure_proc_cpu_sec()
    start_ts = utc_iso_now()
    child_cpu_total = 0.0

    print("=== Stage 19 Kernel Replay & Static Security/Hygiene Gate ===")
    print(f"Repository: {repo_root}")
    print(f"Start UTC : {start_ts}")

    if not toolchain_path.is_file():
        print(f"ERROR: Missing {toolchain_path}", file=sys.stderr)
        return 1
    toolchain_val = toolchain_path.read_text(encoding="utf-8").strip()
    if toolchain_val != REQUIRED_TOOLCHAIN:
        print(f"ERROR: Expected toolchain {REQUIRED_TOOLCHAIN!r}, found {toolchain_val!r}", file=sys.stderr)
        return 1

    lake_exe, lean_exe, toolchain_prefix, lean4checker_exe = find_lean_tools(lean_dir)
    base_env = os.environ.copy()
    elan_bin = str(Path.home() / ".elan" / "bin")
    tc_bin = str(toolchain_prefix / "bin")
    base_env["PATH"] = os.pathsep.join([tc_bin, elan_bin, base_env.get("PATH", "")])

    ver_proc = subprocess.run(
        [lake_exe, "env", "lean", "--version"],
        cwd=str(lean_dir),
        env=base_env,
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
    )
    lean_version_line = ver_proc.stdout.strip().splitlines()[0] if ver_proc.stdout.strip() else "unknown"
    print(f"Toolchain : {toolchain_val} ({lean_version_line})")
    print(f"lean4checker on PATH/~/.elan: {lean4checker_exe or 'NOT INSTALLED (using Lean.Replay / ReplayKernel.replay)'}")

    # ------------------------------------------------------------------
    # Phase 1: Full-Repository Static Security & Hygiene Scan
    # ------------------------------------------------------------------
    print("\n--- [1/3] Static Security & Hygiene Scan across lean/ ---")
    hygiene = scan_repository_hygiene(lean_dir)
    proof_hits: list[str] = hygiene["proof_hits"]  # type: ignore[assignment]
    driver_hits: list[str] = hygiene["driver_hits"]  # type: ignore[assignment]
    replay_import_hits: list[str] = hygiene["replay_import_hits"]  # type: ignore[assignment]
    opaque_decls: list[str] = hygiene["opaque_decls"]  # type: ignore[assignment]

    print(f"  Scanned proof/library/benchmark files : {hygiene['proof_file_count']}")
    print(f"  Scanned standalone Replay driver files: {hygiene['driver_file_count']}")
    print(f"  Proof forbidden-token hits            : {len(proof_hits)}")
    print(f"  Replay driver forbidden-token hits    : {len(driver_hits)}")
    print(f"  Imports of Replay in proof files      : {len(replay_import_hits)}")
    print(f"  `opaque` declarations in proof files  : {len(opaque_decls)}")

    hygiene_errors = proof_hits + driver_hits + replay_import_hits
    if hygiene_errors:
        for err in hygiene_errors[:50]:
            print(f"  [FAIL] {err}", file=sys.stderr)
        return 1
    print("  [PASS] Zero forbidden tokens, zero `opaque` declarations, zero driver imports.")

    # ------------------------------------------------------------------
    # Phase 2: Build Isolated Replay Binary & MainResults.olean
    # ------------------------------------------------------------------
    print("\n--- [2/3] Building Native Kernel Replay Binary & Checking MainResults.lean ---")
    with tempfile.TemporaryDirectory(prefix="collatz_kernel_replay_") as tmp_str:
        tmpdir = Path(tmp_str)
        replay_exe, build_cpu = build_replay_binary(lean_dir, lake_exe, toolchain_prefix, tmpdir, base_env)
        child_cpu_total += build_cpu
        print(f"  Built isolated replay binary: {replay_exe.name}")

        targets = args.targets
        if args.smoke:
            targets = ["CollatzResearch.Core"]
        elif targets is None:
            targets = ["MainResults"]

        main_axioms_checked = 0
        expected_main_headlines = 0
        main_axiom_errors: list[str] = []
        if "MainResults" in targets:
            mr_src = strip_lean_comments_and_strings((lean_dir / "MainResults.lean").read_text(encoding="utf-8"))
            expected_main_headlines = len(re.findall(r"\btheorem\s+(main_[A-Za-z0-9_']+)\b", mr_src))
            if expected_main_headlines <= 0:
                print("  [FAIL] Could not find any `theorem main_*` in MainResults.lean", file=sys.stderr)
                return 1
            mr_olean = tmpdir / "MainResults.olean"
            rc_mr, out_mr, mr_cpu = run_subprocess_tracked(
                [lake_exe, "env", "lean", "-o", str(mr_olean), "MainResults.lean"],
                cwd=lean_dir,
                env=base_env,
            )
            child_cpu_total += mr_cpu
            if rc_mr != 0 or not mr_olean.is_file():
                print(f"  [FAIL] MainResults.lean compilation failed (exit {rc_mr}):\n{out_mr}", file=sys.stderr)
                return 1
            main_axioms_checked, main_axiom_errors = parse_print_axioms_output(out_mr)
            if main_axiom_errors:
                for err in main_axiom_errors:
                    print(f"  [FAIL] {err}", file=sys.stderr)
                return 1
            print(
                f"  Compiled MainResults.lean -> temp .olean ({mr_olean.stat().st_size} bytes); "
                f"verified {main_axioms_checked} `#print axioms` statements within {sorted(ALLOWED_AXIOMS)}."
            )

        # ------------------------------------------------------------------
        # Phase 3: Independent Kernel Replay Verification
        # ------------------------------------------------------------------
        print(f"\n--- [3/3] Independent Lean v4.14.0 Kernel Replay (targets={targets}) ---")
        replay_cmd = [lake_exe, "env", str(replay_exe), "--extra-olean-dir", str(tmpdir)]
        if args.strict_verbatim:
            replay_cmd.append("--strict-verbatim")
        replay_cmd.extend(targets)

        rc_rep, out_rep, rep_cpu = run_subprocess_tracked(
            replay_cmd,
            cwd=lean_dir,
            env=base_env,
            stream_lines=not args.quiet_modules,
        )
        child_cpu_total += rep_cpu

        summary, mod_stats = parse_replay_output(out_rep)

        if rc_rep != 0:
            status = "BLOCKED" if "deterministic timeout" in out_rep else "FAILED"
            print(f"\n{status}: Kernel replay exited with code {rc_rep}.", file=sys.stderr)
            if not args.quiet_modules:
                pass
            else:
                print(out_rep, file=sys.stderr)
            return rc_rep

        # Verify required target modules were actually replayed (unless --smoke)
        replayed_names = {m.name for m in mod_stats}
        required_checks = list(targets)
        if not args.smoke and args.targets is None:
            required_checks.extend(["CollatzResearch", *REQUIRED_STAGE_MODULES])
        missing_mods = [m for m in required_checks if m not in replayed_names]
        if missing_mods:
            print(f"[FAIL] Missing required modules from kernel replay: {missing_mods}", file=sys.stderr)
            return 1

        for m in mod_stats:
            if m.axioms != 0 or m.opaques != 0:
                print(
                    f"[FAIL] Module {m.name} has non-zero project axioms={m.axioms} or opaques={m.opaques}",
                    file=sys.stderr,
                )
                return 1

        if "MainResults" in targets:
            verified_headlines = int(summary.get("main_headlines_verified", "0"))
            if verified_headlines != expected_main_headlines or main_axioms_checked != expected_main_headlines:
                print(
                    f"[FAIL] Expected {expected_main_headlines} MainResults headline theorems in replayed env "
                    f"(and `#print axioms`), got replayed={verified_headlines}, axioms_checked={main_axioms_checked}",
                    file=sys.stderr,
                )
                return 1

    t1_wall_ns = time.perf_counter_ns()
    t1_self_cpu = measure_proc_cpu_sec()
    end_ts = utc_iso_now()

    wall_sec = Fraction(t1_wall_ns - t0_wall_ns, 1_000_000_000)
    self_cpu_sec = max(0.0, t1_self_cpu - t0_self_cpu)
    cpu_sec = self_cpu_sec + child_cpu_total

    mod_times_ms = [m.elapsed_ms for m in mod_stats]
    max_time_sec = Fraction(max(mod_times_ms) if mod_times_ms else 0, 1000)
    med_time_sec = exact_median_sec(mod_times_ms)

    print("\n=== Stage 16-19 & MainResults Replay Summary ===")
    focus_set = {"MainResults", "CollatzResearch", *REQUIRED_STAGE_MODULES}
    for m in mod_stats:
        if m.name in focus_set:
            print(
                f"  [PASS] {m.name}: total={m.total_consts}, safe_replayed={m.safe_consts}, "
                f"compiler_aux={m.unsafe_partial_consts}, axioms={m.axioms}, opaques={m.opaques}, "
                f"time={m.elapsed_ms / 1000.0:.3f} s"
            )

    print(
        f"\nTotals: total_modules={summary.get('total_modules')}, "
        f"project_modules={summary.get('project_modules')}, "
        f"replayed_total_safe={summary.get('replayed_total_safe')}, "
        f"project_safe_replayed={summary.get('project_safe_replayed')}, "
        f"project_axioms={summary.get('project_axioms')}, "
        f"project_opaques={summary.get('project_opaques')}, "
        f"main_headlines_verified={summary.get('main_headlines_verified')}"
    )
    print(f"End UTC   : {end_ts}")
    print(
        f"TELEMETRY: workers=1 wall_sec={float(wall_sec):.6f} cpu_sec={cpu_sec:.6f} "
        f"max_time_sec={float(max_time_sec):.6f} median_time_sec={float(med_time_sec):.6f}"
    )
    print("PASS: Independent Lean v4.14.0 kernel replay and full-repo static security scan succeeded.")

    if args.json_out:
        payload = {
            "status": "PASS",
            "toolchain": toolchain_val,
            "lean_version": lean_version_line,
            "lean4checker": lean4checker_exe,
            "start_ts": start_ts,
            "end_ts": end_ts,
            "targets": targets,
            "hygiene": {
                "proof_file_count": hygiene["proof_file_count"],
                "driver_file_count": hygiene["driver_file_count"],
                "proof_hits": proof_hits,
                "driver_hits": driver_hits,
                "replay_import_hits": replay_import_hits,
                "opaque_decls": opaque_decls,
            },
            "main_axioms_checked": main_axioms_checked,
            "summary": summary,
            "modules": [m.__dict__ for m in mod_stats],
            "telemetry": {
                "workers": 1,
                "wall_sec": float(wall_sec),
                "cpu_sec": cpu_sec,
                "max_time_sec": float(max_time_sec),
                "median_time_sec": float(med_time_sec),
            },
        }
        Path(args.json_out).write_text(json.dumps(payload, indent=2), encoding="utf-8")

    return 0


if __name__ == "__main__":
    sys.exit(main())
