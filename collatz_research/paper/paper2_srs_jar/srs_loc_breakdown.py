"""Reproducible LOC breakdown for the 15 pure-Init Lean 4 SRS modules:
Core Meta-Theory / Verification Engine LOC vs. Exported Certificate Data & Plumbing LOC.

Classification rule (transparent, deterministic, declaration-level):
1. Ten modules are 100% hand-written meta-theory, verification checkers, arithmetic bridges,
   or obstruction theorems (no SAT/SMT-exported certificate payloads):
   SRSCore, MatrixInterpretation, CollatzSRS, Stage13NewCerts, Stage13Visitation,
   Stage13HumanProofs, Stage14RationalCycles, Stage14LeftFiniteness,
   Stage14Obstructions, Stage15BoundaryTheory.
2. In the five certificate-carrying modules (Stage12Certificates, Stage13Certificates,
   Stage14LadderCerts, Stage15BoundaryCerts, Stage15YAHClosure), every top-level
   declaration span [start_line, next_decl_line) is classified as Exported Certificate
   Data & Proof-Chain Plumbing (`cert_loc`) if:
   - it defines a matrix/automaton certificate or concrete witness data structure
     (type mentions `NatRuleCert`, `ArcticRuleCert`, `ArcticIntCert`, `BlockTri*Cert`,
     `TwoSidedAutoCert`, `BoundaryVectorNatCert`, `SemanticModel`, `FinSemanticModel`), OR
   - its identifier matches the automated exporter naming convention for intermediate
     chain definitions/steps (`_cert`, `_step_`, `_dp_`, `_T_<n>`, `_R_<n>`, `_weak`,
     `_rev`, `_empty_sn`, `_sn_stage_`, `_terminates_`, `_rel_step`, `_dpSyms`,
     `_RelB_`, `_RelDX_`, `_DA_`, `_full_sn`, `s12_`, `s13_`, `s14_`, `s15_`, `trackc_`,
     `r3_sem_`, `r3_bt_`, `r3_az_`, `resPredTable_`, `m<M>RankChunks`, `vt_M<M>_rank`,
     `b1WitnessT0_act`, `b1WitnessT0_mat`, `b1WitnessT0_R1`, `b2Witness_`, `b2AZWitness_`,
     `b3Witness_cert`),
   EXCEPT hand-written arithmetic bridges, obstruction theorems, universal escape proofs,
   and final top-level `SN` target theorems (`sn_*`, `*_convergent*`, `*_avoiding_*`,
   `*_escapes_*`, `*_approxNeg1_*`, `vt_*`, `nogo*`, `arctic_full_*`, `collatz_*`,
   `t_mod*`, `tminus_*`, `yah_all_*`), which are counted under `core_loc`.
   Blank/comment header lines before the first declaration go to `core_loc`.
"""

from __future__ import annotations

from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[2]
LEAN_DIR = ROOT / "lean" / "CollatzResearch"

SRS_MODULES = [
    ("SRSCore", True),
    ("MatrixInterpretation", True),
    ("CollatzSRS", True),
    ("Stage12Certificates", False),
    ("Stage13NewCerts", True),
    ("Stage13Visitation", True),
    ("Stage13HumanProofs", True),
    ("Stage13Certificates", False),
    ("Stage14RationalCycles", True),
    ("Stage14LeftFiniteness", True),
    ("Stage14LadderCerts", False),
    ("Stage14Obstructions", True),
    ("Stage15BoundaryTheory", True),
    ("Stage15BoundaryCerts", False),
    ("Stage15YAHClosure", False),
]

TOP_DECL_RE = re.compile(
    r"^(?:@\[[^\]]*\]\s*)*(?:(private|protected)\s+)?"
    r"(?:(?:noncomputable|partial|unsafe)\s+)*"
    r"(theorem|lemma|def|structure|inductive|abbrev)\s+"
    r"([A-Za-z_][A-Za-z0-9_']*)"
)

CERT_TYPE_RE = re.compile(
    r"\b(NatRuleCert|ArcticRuleCert|ArcticIntCert|BlockTriNatCert|BlockTriArcticCert|"
    r"BlockTriArcticIntCert|TwoSidedAutoCert|BoundaryVectorNatCert|SemanticModel|FinSemanticModel)\b"
)

ALWAYS_CORE_NAME_RE = re.compile(
    r"^(collatz_|arctic_full_|nogo|t_mod|tminus_|g_T_|vt_M\d+|"
    r"b1WitnessT0_approxNeg1_|b1WitnessT0_escapes_|b3Witness_approxNeg1_|b3Witness_escapes_|"
    r"b3Witness_eval_rep_t|b1WitnessT0_apply_|b1WitnessT0_eval_rep_t|"
    r"yah_all_10_S_without_sn|.*_convergent.*|.*_avoiding_.*|"
    r"twoSided_|lexBoundary|boundaryVec_|checkTwoSided|checkLexBoundary|checkBoundaryVec|"
    r"evalTwoSided|evalBoundaryVec|labelStr2|labelSRS2|allLabSyms2|evalState[LR])"
)

CERT_NAME_RE = re.compile(
    r"(_cert\b|_cert_\d+|_step_\d+|_dp_|_T_\d+|_R_\d+|_weak\b|_rev\b|_rev_|"
    r"_empty_sn|_sn_stage_|_terminates_|_rel_step|_dpSyms|_RelB_|_RelDX_|_DA_|"
    r"_full_sn|^(?:s12|s13|s14|s15)_(?!.*convergent)|^trackc_|^r3_(?:sem|bt|az)_|"
    r"^resPredTable_|^m\d+RankChunks|^vt_M\d+_rank\b|"
    r"^b1WitnessT0_(?:act|mat|cert|R1|check)|^b2(?:AZ)?Witness_(?:cert|R1|R2|check)|^b3Witness_(?:cert|check)|"
    r"^sn_A_cert$|^sn_A_rules_b1$)"
)


def classify_module(mod_name: str, is_pure_core: bool) -> dict[str, int]:
    path = LEAN_DIR / f"{mod_name}.lean"
    lines = path.read_text(encoding="utf-8").splitlines()
    total = len(lines)
    if is_pure_core:
        return {"total": total, "core": total, "cert": 0}

    # Find top-level declaration start indices
    decls: list[tuple[int, str, str]] = []
    for idx, ln in enumerate(lines):
        m = TOP_DECL_RE.match(ln)
        if m:
            decls.append((idx, m.group(2), m.group(3)))

    if not decls:
        return {"total": total, "core": total, "cert": 0}

    core = decls[0][0]
    cert = 0
    for i, (start, kind, name) in enumerate(decls):
        end = decls[i + 1][0] if i + 1 < len(decls) else total
        span = end - start
        head = " ".join(lines[start : min(end, start + 4)])
        if ALWAYS_CORE_NAME_RE.search(name):
            core += span
        elif kind == "def" and CERT_TYPE_RE.search(head):
            cert += span
        elif CERT_NAME_RE.search(name):
            cert += span
        else:
            core += span

    assert core + cert == total
    return {"total": total, "core": core, "cert": cert}


def main() -> int:
    print(f"{'Module':<28} {'Total LOC':>10} {'Core LOC':>10} {'Cert LOC':>10} {'Core %':>8}")
    print("-" * 70)
    tot_all = tot_core = tot_cert = 0
    for name, pure in SRS_MODULES:
        res = classify_module(name, pure)
        tot_all += res["total"]
        tot_core += res["core"]
        tot_cert += res["cert"]
        pct = 100.0 * res["core"] / res["total"]
        print(f"{name:<28} {res['total']:>10,d} {res['core']:>10,d} {res['cert']:>10,d} {pct:>7.1f}%")
    print("-" * 70)
    pct_all = 100.0 * tot_core / tot_all
    print(f"{'TOTAL (15 SRS Modules)':<28} {tot_all:>10,d} {tot_core:>10,d} {tot_cert:>10,d} {pct_all:>7.1f}%")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
