#!/usr/bin/env python3
"""
verify_paper.py — Automated Paper-to-Lean & Citation Consistency Verifier

Verifies paper/paper1_half2_arxiv/{main.tex, refs.bib, THEOREM_MAP.md}
against the live Pure-Init Lean 4.14.0 repository without modifying any Lean/repo files.

Checks:
  1. Every \\leanref{file:line}{decl} in main.tex resolves to an actual Lean declaration
     inside lean/ within +/-2 lines (strict).
  2. Every MainResults headline entry in THEOREM_MAP.md resolves in lean/MainResults.lean
     within +/-2 lines (strict).
  3. BibTeX integrity: 0 undefined cites, 0 orphan .bib entries, 0 UNVERIFIED_SOURCE,
     0 withdrawn arXiv:2605.13886 / Tong Niu mentions.
  4. LaTeX cross-reference, environment balance, and stray-backtick hygiene.
  5. Epistemic / anti-exaggeration compliance & exact constant calibration check.
"""

from __future__ import annotations

import argparse
import os
import pathlib
import re
import sys

PAPER_DIR = pathlib.Path(__file__).resolve().parent
REPO_ROOT = PAPER_DIR.parent.parent
DEFAULT_LEAN_DIR = pathlib.Path(os.environ.get("COLLATZ_LEAN_DIR", str(REPO_ROOT / "lean")))
LEAN_DIR = DEFAULT_LEAN_DIR
CR_DIR = LEAN_DIR / "CollatzResearch"

MAIN_TEX = PAPER_DIR / "main.tex"
REFS_BIB = PAPER_DIR / "refs.bib"
THEOREM_MAP = PAPER_DIR / "THEOREM_MAP.md"

LINE_TOLERANCE = 2

DECL_PREFIX = (
    r"^\s*(?:(?:private|protected|noncomputable|unsafe|partial|local|scoped|meta)\s+)*"
    r"(?:theorem|lemma|def|abbrev|structure|inductive|class|opaque|axiom)\s+"
)


def strip_latex_comments(text: str) -> str:
    out_lines = []
    for line in text.splitlines():
        # Strip unescaped % comments
        m = re.search(r"(?<!\\)%", line)
        out_lines.append(line[: m.start()] if m else line)
    return "\n".join(out_lines)


def resolve_lean_file(fname: str) -> pathlib.Path | None:
    for base in (CR_DIR, LEAN_DIR):
        cand = base / fname
        if cand.is_file():
            return cand
    return None


def check_leanrefs(tex_raw: str) -> tuple[int, list[str]]:
    errors: list[str] = []
    file_cache: dict[pathlib.Path, list[str]] = {}
    matches = list(re.finditer(r"\\leanref\{([^}]+)\}\{([^}]+)\}", tex_raw))
    checked = 0
    max_abs_offset = 0

    for m in matches:
        loc_arg, decl = m.group(1), m.group(2)
        # Skip the \newcommand{\leanref} definition itself
        if loc_arg == "#1" or decl == "#2":
            continue
        checked += 1
        # Skip generic placeholder in Section 2 intro prose
        if loc_arg == "File.lean:line" and decl == "decl":
            checked -= 1
            continue

        if ":" not in loc_arg:
            errors.append(f"Malformed \\leanref location (no :line): {loc_arg} -> {decl}")
            continue

        fname, line_str = loc_arg.rsplit(":", 1)
        try:
            claimed_line = int(line_str)
        except ValueError:
            errors.append(f"Non-integer line in \\leanref: {loc_arg} -> {decl}")
            continue

        fpath = resolve_lean_file(fname)
        if fpath is None:
            errors.append(f"Lean file not found for \\leanref{{{loc_arg}}}{{{decl}}}")
            continue

        if fpath not in file_cache:
            file_cache[fpath] = fpath.read_text(encoding="utf-8").splitlines()
        lines = file_cache[fpath]

        decl_re = re.compile(DECL_PREFIX + re.escape(decl) + r"(?:\b|\s|\{|\(|:)")
        lo = max(1, claimed_line - LINE_TOLERANCE)
        hi = min(len(lines), claimed_line + LINE_TOLERANCE)

        found_line = None
        for ln in range(lo, hi + 1):
            if decl_re.search(lines[ln - 1]):
                found_line = ln
                break

        if found_line is None:
            # Search entire file to give diagnostic actual line
            actual = [
                i + 1 for i, txt in enumerate(lines) if decl_re.search(txt)
            ]
            errors.append(
                f"\\leanref{{{loc_arg}}}{{{decl}}}: NOT found within +/-{LINE_TOLERANCE} lines "
                f"(actual lines in {fname}: {actual})"
            )
        else:
            offset = abs(found_line - claimed_line)
            if offset > max_abs_offset:
                max_abs_offset = offset

    print(
        f"[Check 1] \\leanref strict +/-{LINE_TOLERANCE}-line check: "
        f"{checked} references checked, max |offset| = {max_abs_offset}, {len(errors)} errors"
    )
    return checked, errors


def check_theorem_map_mainresults() -> list[str]:
    errors: list[str] = []
    mr_path = LEAN_DIR / "MainResults.lean"
    mr_lines = mr_path.read_text(encoding="utf-8").splitlines()
    tm_text = THEOREM_MAP.read_text(encoding="utf-8")

    # Match lines like: - **`#49`** (`:929`): `main_christoffel_Cmin_max_unique`
    entries = re.findall(
        r"-\s+\*\*`#(\d+)`\*\*\s+\(`:(\d+)`\):\s+`([A-Za-z0-9_]+)`", tm_text
    )
    if len(entries) != 35:
        errors.append(
            f"THEOREM_MAP.md MainResults checklist expected 35 entries, found {len(entries)}"
        )

    for num_str, line_str, decl in entries:
        claimed_line = int(line_str)
        decl_re = re.compile(DECL_PREFIX + re.escape(decl) + r"(?:\b|\s|\{|\(|:)")
        lo = max(1, claimed_line - LINE_TOLERANCE)
        hi = min(len(mr_lines), claimed_line + LINE_TOLERANCE)
        if not any(decl_re.search(mr_lines[ln - 1]) for ln in range(lo, hi + 1)):
            actual = [i + 1 for i, txt in enumerate(mr_lines) if decl_re.search(txt)]
            errors.append(
                f"THEOREM_MAP.md #{num_str} `{decl}` at :{claimed_line} not within "
                f"+/-{LINE_TOLERANCE} lines in MainResults.lean (actual: {actual})"
            )

    print(
        f"[Check 2] THEOREM_MAP.md MainResults check: "
        f"{len(entries)} headlines verified within +/-{LINE_TOLERANCE} lines, {len(errors)} errors"
    )
    return errors


def check_theorem_map_mod119() -> list[str]:
    errors: list[str] = []
    m119_path = CR_DIR / "Stage27SharpEntropyAndLMN.lean"
    if not m119_path.is_file():
        errors.append(f"Missing Module #119 file: {m119_path}")
        return errors
    m119_lines = m119_path.read_text(encoding="utf-8").splitlines()
    tm_text = THEOREM_MAP.read_text(encoding="utf-8")
    sec4_idx = tm_text.find("## 4.")
    sec4 = tm_text[sec4_idx:] if sec4_idx >= 0 else ""
    entries = re.findall(r"-\s+`([A-Za-z0-9_]+)`\s+\(`:(\d+)`\)", sec4)
    if len(entries) != 25:
        errors.append(f"THEOREM_MAP.md Section 4 expected 25 Module #119 entries, found {len(entries)}")
    for decl, line_str in entries:
        claimed_line = int(line_str)
        decl_re = re.compile(DECL_PREFIX + re.escape(decl) + r"(?:\b|\s|\{|\(|:)")
        lo = max(1, claimed_line - LINE_TOLERANCE)
        hi = min(len(m119_lines), claimed_line + LINE_TOLERANCE)
        if not any(decl_re.search(m119_lines[ln - 1]) for ln in range(lo, hi + 1)):
            actual = [i + 1 for i, txt in enumerate(m119_lines) if decl_re.search(txt)]
            errors.append(
                f"THEOREM_MAP.md Mod#119 `{decl}` at :{claimed_line} not within "
                f"+/-{LINE_TOLERANCE} lines in Stage27SharpEntropyAndLMN.lean (actual: {actual})"
            )
    print(
        f"[Check 2b] THEOREM_MAP.md Module #119 check: "
        f"{len(entries)} theorems verified within +/-{LINE_TOLERANCE} lines, {len(errors)} errors"
    )
    return errors


def check_bibtex(tex_clean: str, bib_raw: str) -> list[str]:
    errors: list[str] = []

    bib_keys = re.findall(r"^\s*@[A-Za-z]+\{([^,\s]+)\s*,", bib_raw, flags=re.MULTILINE)
    bib_set = set(bib_keys)
    if len(bib_keys) != len(bib_set):
        errors.append("Duplicate BibTeX keys detected in refs.bib")

    cited_keys: set[str] = set()
    for m in re.finditer(r"\\cite(?:\[[^\]]*\])*\{([^}]+)\}", tex_clean):
        for k in m.group(1).split(","):
            k = k.strip()
            if k:
                cited_keys.add(k)

    missing = sorted(cited_keys - bib_set)
    orphan = sorted(bib_set - cited_keys)
    if missing:
        errors.append(f"Undefined citations in main.tex: {missing}")
    if orphan:
        errors.append(f"Uncited orphan entries in refs.bib: {orphan}")

    if "UNVERIFIED_SOURCE" in bib_raw or "UNVERIFIED_SOURCE" in tex_clean:
        errors.append("UNVERIFIED_SOURCE marker found in paper files")

    for forbidden_ref in ("2605.13886", "Tong Niu"):
        if forbidden_ref.lower() in bib_raw.lower() or forbidden_ref.lower() in tex_clean.lower():
            errors.append(f"Withdrawn preprint reference still present: {forbidden_ref}")

    print(
        f"[Check 3] BibTeX integrity: {len(bib_set)} entries in refs.bib, "
        f"{len(cited_keys)} unique citations in main.tex, {len(errors)} errors"
    )
    return errors


def check_latex_structure(tex_clean: str) -> list[str]:
    errors: list[str] = []

    labels = re.findall(r"\\label\{([^}]+)\}", tex_clean)
    seen_labels: set[str] = set()
    for lb in labels:
        if lb in seen_labels:
            errors.append(f"Duplicate \\label{{{lb}}} in main.tex")
        seen_labels.add(lb)

    refs = re.findall(r"\\(?:ref|eqref|cref|Cref)\{([^}]+)\}", tex_clean)
    for r in refs:
        for item in r.split(","):
            item = item.strip()
            if item and item not in seen_labels:
                errors.append(f"Undefined reference label: {item}")

    # Environment balance
    stack: list[str] = []
    for m in re.finditer(r"\\(begin|end)\{([^}]+)\}", tex_clean):
        kind, env = m.group(1), m.group(2)
        if kind == "begin":
            stack.append(env)
        else:
            if not stack or stack[-1] != env:
                errors.append(f"Mismatched \\end{{{env}}} (stack top: {stack[-1] if stack else 'EMPTY'})")
                break
            stack.pop()
    if stack:
        errors.append(f"Unclosed environments: {stack}")

    # Stray single backticks (Markdown code spans; LaTeX quotes use ``)
    stray = list(re.finditer(r"(?<!`)`(?!`)", tex_clean))
    if stray:
        errors.append(f"Found {len(stray)} stray single backtick(s) in main.tex")

    print(
        f"[Check 4] LaTeX structure: {len(seen_labels)} labels, {len(refs)} cross-refs, "
        f"{len(errors)} errors"
    )
    return errors


def check_epistemic_and_constants(tex_clean: str) -> list[str]:
    errors: list[str] = []
    lower = tex_clean.lower()

    banned = [
        "breakthrough",
        "decisive",
        "resolves",
        "completely solves",
        "ultimate",
        "彻底",
        "决定性",
        "终极",
        "穿透",
    ]
    for word in banned:
        if word in lower:
            errors.append(f"Banned exaggeration word found in main.tex: '{word}'")

    required_constants = [
        "623{,}217{,}985",
        "458",
        "27{,}000",
        "4{,}723{,}957{,}906",
        "470{,}450",
        "34{,}986",
        "471{,}420",
        "34{,}990",
        "48{,}438",
        "1{,}548",
        "0.949956",
    ]
    for c in required_constants:
        if c not in tex_clean:
            errors.append(f"Expected calibrated constant missing from main.tex: {c}")

    # Verify honesty boundary appears in Abstract, Introduction, and Conclusion
    abs_m = re.search(r"\\begin\{abstract\}(.*?)\\end\{abstract\}", tex_clean, flags=re.S)
    if not abs_m or "remain open" not in abs_m.group(1).lower():
        errors.append("Abstract missing explicit honesty disclaimer")
    if "remain unproven, and this paper does not prove them" not in lower:
        errors.append("Introduction missing explicit honesty disclaimer")
    if "remain wide open" not in lower:
        errors.append("Conclusion missing explicit honesty disclaimer")

    # Verify G1 v2 never claims finite D^{-0.474} affirmatively
    for m in re.finditer(r"D\^\{-0\.474\}", tex_clean):
        ctx = tex_clean[max(0, m.start() - 80) : m.end() + 40].lower()
        if "never" not in ctx and "invalid" not in ctx:
            errors.append("Affirmative finite D^{-0.474} claim detected!")

    print(
        f"[Check 5] Epistemic & constant calibration: {len(required_constants)} constants "
        f"& {len(banned)} banned words checked, {len(errors)} errors"
    )
    return errors


def check_no_internal_jargon(tex_raw: str) -> list[str]:
    """Check 6: Ensure zero internal repository codes leak into visible paper prose/tables/figures."""
    errors: list[str] = []
    jargon_pat = re.compile(
        r"No-Go|Mode[~ ]1[AB]|adv15|54B|51D|Stage[~ ]?[0-9]+|\bS19\b|\bR5\b|"
        r"G1[~ ]v2|GenericPool|Scorecard|Tier[~ ][45]|"
        r"#(?:4|28|29|30|31|32|33|34|35|36|37|38|40)\b|"
        r"farey_milestone|checkChain50|K_trackX|Vlow|Vwalk|phiFamilyA|InFamily[BC]|"
        r"InSwapNeighborhood|InHammingBall|blockTargetWeight"
    )
    for lineno, line in enumerate(tex_raw.splitlines(), 1):
        # Strip % comments
        m = re.search(r"(?<!\\)%", line)
        code = line[: m.start()] if m else line
        # Strip allowed \leanref{...}{...} anchors and invisible \label/\ref keys
        code = re.sub(r"\\leanref\{[^}]+\}\{[^}]+\}", "", code)
        code = re.sub(r"\\(?:label|ref|eqref|cref|Cref)\{[^}]+\}", "", code)
        # Allow real .lean module names in Table 4's module column
        if re.match(r"^\s*1[01][0-9]\s*&\s*\\texttt\{Stage", code):
            code = re.sub(r"\\texttt\{Stage[A-Za-z0-9]+\}", "", code)
        hits = jargon_pat.findall(code)
        if hits:
            errors.append(
                f"Internal repository tag(s) {hits} leaked at main.tex:{lineno}: {line.strip()[:100]}"
            )

    print(
        f"[Check 6] Internal repository jargon hygiene: "
        f"{len(errors)} leaked tags outside \\leanref & Table 4"
    )
    return errors


def main() -> int:
    global LEAN_DIR, CR_DIR
    parser = argparse.ArgumentParser(description="Verify Paper 2 LaTeX, BibTeX, Lean refs, and THEOREM_MAP.")
    parser.add_argument("--lean-dir", type=pathlib.Path, default=DEFAULT_LEAN_DIR, help="Path to lean/ directory")
    args = parser.parse_args()
    LEAN_DIR = args.lean_dir
    CR_DIR = LEAN_DIR / "CollatzResearch"

    tex_raw = MAIN_TEX.read_text(encoding="utf-8")
    tex_clean = strip_latex_comments(tex_raw)
    bib_raw = REFS_BIB.read_text(encoding="utf-8")

    all_errors: list[str] = []
    if LEAN_DIR.is_dir():
        _, e1 = check_leanrefs(tex_raw)
        all_errors.extend(e1)
        all_errors.extend(check_theorem_map_mainresults())
        all_errors.extend(check_theorem_map_mod119())
    else:
        print(f"[WARN] Lean directory not found at {LEAN_DIR}; skipping Lean line checks (pass --lean-dir to enable)")
    all_errors.extend(check_bibtex(tex_clean, bib_raw))
    all_errors.extend(check_latex_structure(tex_clean))
    all_errors.extend(check_epistemic_and_constants(tex_clean))
    all_errors.extend(check_no_internal_jargon(tex_raw))

    if all_errors:
        print("\nFAILURES DETECTED:")
        for err in all_errors:
            print(f"  - {err}")
        return 1

    print("\nALL CHECKS PASSED (0 errors).")
    return 0


if __name__ == "__main__":
    sys.exit(main())
