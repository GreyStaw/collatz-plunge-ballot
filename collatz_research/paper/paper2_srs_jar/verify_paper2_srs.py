"""Automated cross-audit script for paper/paper2_srs_jar.

Checks (read-only with respect to lean/, lab/, theory/):
1. Every \\leanref{File.lean:line}{decl} in main.tex resolves to an exact declaration
   within +-2 lines in lean/CollatzResearch/File.lean.
2. Every Lean anchor in THEOREM_MAP.md resolves to an exact declaration within +-2 lines.
3. Every \\cite{...} in main.tex exists in refs.bib (and checks exact BibTeX entry count),
   and every \\ref{...}/\\Cref{...} resolves to a defined \\label{...}.
4. Exact 1-to-1 numeric parity against s15_r1_results.json, s15_r4_results.json,
   s14_obstruction_spectra.json, live 15-module repo_stats.py counts,
   srs_loc_breakdown.py Core/Cert split, and all 494 .drat proofs.
5. Zero banned exaggeration terms across paper docs.
6. Zero leaked internal engineering log identifiers in main.tex prose.
"""

from __future__ import annotations

import json
import math
from pathlib import Path
import re
import subprocess
import sys

PAPER_DIR = Path(__file__).resolve().parent
ROOT = PAPER_DIR.parents[1]
LEAN_DIR = ROOT / "lean" / "CollatzResearch"
PROOFS_DIR = ROOT / "lab" / "srs" / "proofs"

MAIN_TEX = PAPER_DIR / "main.tex"
REFS_BIB = PAPER_DIR / "refs.bib"
THEOREM_MAP = PAPER_DIR / "THEOREM_MAP.md"
ARTIFACT_README = PAPER_DIR / "ARTIFACT_README.md"
REFEREE_AUDIT = PAPER_DIR / "REFEREE_SELF_AUDIT.md"

if str(PAPER_DIR) not in sys.path:
    sys.path.insert(0, str(PAPER_DIR))
import srs_loc_breakdown  # noqa: E402

BANNED_WORDS = (
    "breakthrough",
    "decisive",
    "resolves",
    "completely solves",
    "ultimate",
    "\u5f7b\u5e95",
    "\u51b3\u5b9a\u6027",
    "\u7ec8\u6781",
    "\u66b4\u6da8",
    "\u7a7f\u900f",
)

SRS_MODULE_NAMES = {
    "SRSCore",
    "MatrixInterpretation",
    "CollatzSRS",
    "Stage12Certificates",
    "Stage13NewCerts",
    "Stage13Visitation",
    "Stage13HumanProofs",
    "Stage13Certificates",
    "Stage14RationalCycles",
    "Stage14LeftFiniteness",
    "Stage14LadderCerts",
    "Stage14Obstructions",
    "Stage15BoundaryTheory",
    "Stage15BoundaryCerts",
    "Stage15YAHClosure",
}

INTERNAL_JARGON_RE = re.compile(
    r"No-Go|Stage[~ ]1[2345]|O1\.3|O2\.2|Gate 2|Repair A|"
    r"\\textbf\{\([bd]\)\}|class \([bd]\)|Tracks?[~ ][A-E]"
)


def _check_lean_decl(file_name: str, line_no: int, decl_name: str, cache: dict[str, list[str]]) -> tuple[bool, str]:
    path = LEAN_DIR / file_name
    if not path.exists():
        return False, f"missing Lean file {file_name}"
    if file_name not in cache:
        cache[file_name] = path.read_text(encoding="utf-8").splitlines()
    lines = cache[file_name]
    lo = max(0, line_no - 3)
    hi = min(len(lines), line_no + 2)
    decl_re = re.compile(rf"\b(theorem|lemma|def|structure|inductive|abbrev)\s+{re.escape(decl_name)}\b")
    for idx in range(lo, hi):
        if decl_re.search(lines[idx]):
            return True, f"{file_name}:{idx + 1}"
    for idx, ln in enumerate(lines):
        if decl_re.search(ln):
            return False, f"{file_name}:{line_no} ({decl_name}) shifted -> actual line {idx + 1}"
    return False, f"{file_name}:{line_no} declaration {decl_name} not found"


def check_leanrefs(tex: str, cache: dict[str, list[str]]) -> list[str]:
    errors: list[str] = []
    matches = re.findall(r"\\leanref\{([^}]+)\}\{([^}]+)\}", tex)
    if not matches:
        return ["No \\leanref macros found in main.tex"]
    for loc, raw_decl in matches:
        if ":" not in loc:
            errors.append(f"Malformed \\leanref location: {loc}")
            continue
        fname, lstr = loc.split(":", 1)
        fname = fname.replace(r"\_", "_")
        decl = raw_decl.replace(r"\_", "_")
        try:
            lno = int(lstr)
        except ValueError:
            errors.append(f"Non-integer line in \\leanref: {loc}")
            continue
        ok, msg = _check_lean_decl(fname, lno, decl, cache)
        if not ok:
            errors.append(f"\\leanref mismatch: {msg}")
    print(f"[CHECK 1] main.tex \\leanref anchors checked: {len(matches)} (errors={len(errors)})")
    return errors


def check_theorem_map(md: str, tex_labels: set[str], cache: dict[str, list[str]]) -> list[str]:
    errors: list[str] = []
    map_refs = re.findall(r"\\ref\{([^}]+)\}", md)
    for r in map_refs:
        if r not in tex_labels:
            errors.append(f"THEOREM_MAP.md references undefined LaTeX label: {r}")
    checked = 0
    for ln in md.splitlines():
        if not ln.startswith("|"):
            continue
        cols = [c.strip() for c in ln.strip().strip("|").split("|")]
        if len(cols) < 6:
            continue
        loc_m = re.match(r"`([A-Za-z0-9_]+\.lean):(\d+)`", cols[1])
        if not loc_m:
            continue
        fname, lno = loc_m.group(1), int(loc_m.group(2))
        decl_m = re.match(r"`([A-Za-z0-9_']+)`", cols[2])
        if not decl_m:
            continue
        decl = decl_m.group(1)
        checked += 1
        ok, msg = _check_lean_decl(fname, lno, decl, cache)
        if not ok:
            errors.append(f"THEOREM_MAP mismatch: {msg}")
    print(f"[CHECK 2] THEOREM_MAP.md anchors checked: {checked} Lean, {len(map_refs)} LaTeX refs (errors={len(errors)})")
    return errors


def check_latex_refs_and_cites(tex: str, bib: str) -> tuple[set[str], list[str]]:
    errors: list[str] = []
    labels = set(re.findall(r"\\label\{([^}]+)\}", tex))
    bib_keys = set(re.findall(r"@\w+\{([^,]+),", bib))
    cites: set[str] = set()
    for group in re.findall(r"\\cite(?:\[[^\]]*\])?\{([^}]+)\}", tex):
        for k in group.split(","):
            cites.add(k.strip())
    for c in sorted(cites):
        if c not in bib_keys:
            errors.append(f"Undefined citation key in main.tex: {c}")
    uncited = sorted(bib_keys - cites)
    if uncited:
        errors.append(f"Uncited entries in refs.bib: {uncited}")
    refs: set[str] = set()
    for group in re.findall(r"\\(?:Cref|cref|ref|eqref)\{([^}]+)\}", tex):
        for r in group.split(","):
            refs.add(r.strip())
    for r in sorted(refs):
        if r not in labels:
            errors.append(f"Undefined \\ref/\\Cref label in main.tex: {r}")
    if len(bib_keys) != 28:
        errors.append(f"Expected 28 BibTeX entries in refs.bib, found {len(bib_keys)}")
    print(f"[CHECK 3] BibTeX entries: {len(bib_keys)} (all cited: {len(cites)}); labels: {len(labels)}, refs: {len(refs)} (errors={len(errors)})")
    return labels, errors


def check_json_drat_and_stats(tex: str) -> list[str]:
    errors: list[str] = []

    # 1. Stage 15 R1 JSON
    r1 = json.loads((PROOFS_DIR / "s15_r1_results.json").read_text(encoding="utf-8"))
    targets = r1["targets"]
    tp = sum(1 for t in targets if t["H5d_prediction"] == "OPEN" and not t["proved"])
    fp = sum(1 for t in targets if t["H5d_prediction"] == "OPEN" and t["proved"])
    tn = sum(1 for t in targets if t["H5d_prediction"] == "PROVABLE" and t["proved"])
    fn = sum(1 for t in targets if t["H5d_prediction"] == "PROVABLE" and not t["proved"])
    any_sat = sum(1 for t in targets if t["any_sat"])
    acc = (tp + tn) / len(targets)
    mcc = (tp * tn - fp * fn) / math.sqrt((tp + fp) * (tp + fn) * (tn + fp) * (tn + fn))
    assert (tp, fp, tn, fn, any_sat) == (12, 0, 20, 8, 40), (tp, fp, tn, fn, any_sat)
    assert abs(acc - 0.80) < 1e-9
    assert abs(mcc - 0.65465367) < 1e-5
    r1_needles = [
        r"\mathrm{TP}=12", r"\mathrm{FP}=0", r"\mathrm{TN}=20", r"\mathrm{FN}=8",
        "80.0\\%", "0.6547", "4.510",
        "1{,}393", "3{,}320.311", "515.749", "796361050c2088cf3ec965575f83fe5b2786ca83",
        "Unproved (120s)",
    ]
    for needle in r1_needles:
        if needle not in tex:
            errors.append(f"Missing R1 figure/string in main.tex: {needle}")

    # 2. Stage 15 R4 JSON
    r4 = json.loads((PROOFS_DIR / "s15_r4_results.json").read_text(encoding="utf-8"))
    s4 = r4["summary"]
    assert s4["total_slots"] == 13
    assert s4["total_calls"] == 19
    assert s4["status_counts"] == {"SAT": 0, "UNSAT": 4, "TIMEOUT": 15, "ERROR": 0}
    assert abs(s4["cpu_sec"] - 46719.795) < 1e-3
    assert abs(s4["wall_sec"] - 10816.0) < 1e-3
    assert abs(s4["max_single_cpu_sec"] - 7690.937) < 1e-3
    assert s4["count_ge_1800s_cpu"] == 13
    assert s4["count_ge_7200s_cpu"] == 4
    assert s4["proved_targets"] == []
    for needle in ("46{,}719.795", "10,816.0", "7{,}690.937", "1.9276", "1.0241", "46{,}567.8"):
        if needle not in tex:
            errors.append(f"Missing R4 figure/string in main.tex: {needle}")

    # 3. Stage 14 spectra JSON
    sp = json.loads((PROOFS_DIR / "s14_obstruction_spectra.json").read_text(encoding="utf-8"))
    assert sp["run_metadata"]["target_count"] == 74
    h1 = sp["hypotheses"]["H1_neg_int_YAH"]
    assert (h1["tp"], h1["fp"], h1["tn"], h1["fn"]) == (7, 24, 9, 0)

    # 4. Exact 494 DRAT files on disk
    s12_drat = sorted(PROOFS_DIR.glob("proof_*.drat"))
    s13_drat = sorted((PROOFS_DIR / "s13_drat").glob("*.drat"))
    s12_bytes = sum(p.stat().st_size for p in s12_drat)
    s13_bytes = sum(p.stat().st_size for p in s13_drat)
    tot_drat = len(s12_drat) + len(s13_drat)
    tot_bytes = s12_bytes + s13_bytes
    if (len(s12_drat), len(s13_drat), s12_bytes, s13_bytes) != (148, 346, 12972992, 8516310):
        errors.append(
            f"DRAT corpus mismatch: s12=({len(s12_drat)},{s12_bytes}), s13=({len(s13_drat)},{s13_bytes})"
        )
    missing_zero = 0
    for p in s12_drat + s13_drat:
        lines = [ln.strip() for ln in p.read_text(encoding="utf-8", errors="ignore").splitlines() if ln.strip()]
        if "0" not in lines:
            missing_zero += 1
    if missing_zero:
        errors.append(f"{missing_zero} DRAT files missing empty clause '0'")

    # 5. Live 15-module repo_stats parity + Core/Cert LOC split parity
    proc = subprocess.run(
        [sys.executable, str(ROOT / "lab" / "core" / "repo_stats.py")],
        cwd=str(ROOT),
        capture_output=True,
        text=True,
        check=True,
    )
    loc_sum = pub_sum = priv_sum = tot_sum = def_sum = 0
    found_mods = 0
    for ln in proc.stdout.splitlines():
        m = re.match(r"^\s*(\d+)\s+([A-Za-z0-9_]+)\s+(\d+)\s+(\d+)\s+(\d+)\s+(\d+)\s+(\d+)\s*$", ln)
        if m and m.group(2) in SRS_MODULE_NAMES:
            found_mods += 1
            loc_sum += int(m.group(3))
            pub_sum += int(m.group(4))
            priv_sum += int(m.group(5))
            tot_sum += int(m.group(6))
            def_sum += int(m.group(7))
    if (found_mods, loc_sum, pub_sum, priv_sum, tot_sum, def_sum) != (15, 43332, 970, 1016, 1986, 1185):
        errors.append(
            f"15 SRS modules repo_stats mismatch: {(found_mods, loc_sum, pub_sum, priv_sum, tot_sum, def_sum)}"
        )

    tot_core = tot_cert = tot_check = 0
    for name, pure in srs_loc_breakdown.SRS_MODULES:
        res = srs_loc_breakdown.classify_module(name, pure)
        tot_check += res["total"]
        tot_core += res["core"]
        tot_cert += res["cert"]
    if (tot_check, tot_core, tot_cert) != (43332, 33464, 9868):
        errors.append(f"LOC breakdown mismatch: total={tot_check}, core={tot_core}, cert={tot_cert}")

    for needle in (
        "43{,}332", "33{,}464", "9{,}868", "970", "1{,}986",
        "21{,}489{,}302", "494", "34/34",
        "yah\\_all\\_10\\_S\\_without\\_sn",
        "b1WitnessT0\\_approxNeg1\\_lower\\_all",
        "b3Witness\\_approxNeg1\\_lower\\_all",
    ):
        if needle not in tex:
            errors.append(f"Missing repo/DRAT/closure figure in main.tex: {needle}")
    for stale in ("1,833", "1{,}833", "41,627", "41{,}627", "26/34"):
        if stale in tex:
            errors.append(f"Stale pre-closure string {stale!r} found in main.tex")

    print(
        f"[CHECK 4] JSON/DRAT/repo_stats/LOC parity: R1(12/0/20/8), R4(13 slots, 46719.795s CPU), "
        f"DRAT({tot_drat} files, {tot_bytes} B, 0-clause ok), "
        f"SRS({found_mods} mods, {loc_sum} LOC = {tot_core} core + {tot_cert} cert, {tot_sum} thms) "
        f"(errors={len(errors)})"
    )
    return errors


def check_banned_words() -> list[str]:
    errors: list[str] = []
    docs = [p for p in (MAIN_TEX, THEOREM_MAP, ARTIFACT_README, REFEREE_AUDIT) if p.exists()]
    for path in docs:
        text = path.read_text(encoding="utf-8")
        low = text.lower()
        for bw in BANNED_WORDS:
            if bw.lower() in low:
                errors.append(f"Banned word {bw!r} found in {path.name}")
    print(f"[CHECK 5] Banned exaggeration lint across {len(docs)} paper docs (errors={len(errors)})")
    return errors


def check_dejargon(tex: str) -> list[str]:
    errors: list[str] = []
    for idx, ln in enumerate(tex.splitlines(), start=1):
        m = INTERNAL_JARGON_RE.search(ln)
        if m:
            errors.append(f"Internal jargon {m.group(0)!r} leaked at main.tex:{idx}")
    print(f"[CHECK 6] main.tex de-jargonization lint (errors={len(errors)})")
    return errors


def main() -> int:
    tex = MAIN_TEX.read_text(encoding="utf-8")
    bib = REFS_BIB.read_text(encoding="utf-8")
    md = THEOREM_MAP.read_text(encoding="utf-8")
    cache: dict[str, list[str]] = {}

    all_errors: list[str] = []
    all_errors.extend(check_leanrefs(tex, cache))
    labels, ref_errs = check_latex_refs_and_cites(tex, bib)
    all_errors.extend(ref_errs)
    all_errors.extend(check_theorem_map(md, labels, cache))
    all_errors.extend(check_json_drat_and_stats(tex))
    all_errors.extend(check_banned_words())
    all_errors.extend(check_dejargon(tex))

    if all_errors:
        print("\nAUDIT FAILED:")
        for e in all_errors:
            print(f"  - {e}")
        return 1
    print("\nALL PAPER CROSS-AUDITS PASSED (0 errors).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
