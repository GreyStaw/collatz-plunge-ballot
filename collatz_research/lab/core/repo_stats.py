"""Repository statistics and hygiene audit for E:\\CollatzResearch."""

from __future__ import annotations

import pathlib
import re
import sys
from dataclasses import dataclass


ROOT = pathlib.Path(__file__).resolve().parents[2]
LEAN_DIR = ROOT / "lean"
MOD_DIR = LEAN_DIR / "CollatzResearch"
AGG_FILE = LEAN_DIR / "CollatzResearch.lean"
LAB_DIR = ROOT / "lab"

DECL_RE = re.compile(
    r"^[ \t]*(?:@\[[^\]]*\]\s*)*(?:(private|protected)\s+)?"
    r"(?:(?:noncomputable|partial|unsafe)\s+)*"
    r"(theorem|lemma|def|structure|inductive|abbrev)\s+"
    r"([A-Za-z_][A-Za-z0-9_'.]*)",
    re.MULTILINE,
)

FORBIDDEN_RE = re.compile(
    r"\b(sorry|admit|native_decide|axiom|sorryAx|ofReduceBool|Mathlib)\b"
)


def strip_lean_comments_and_strings(text: str) -> str:
    """Strip `--` line comments, nested `/- ... -/` block comments, and string literals
    while preserving line structure."""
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
                if text[i + 1] == "\n":
                    out.append(" \n")
                else:
                    out.append("  ")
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


@dataclass
class ModStats:
    idx: int
    name: str
    loc: int
    pub_thm: int
    priv_thm: int
    pub_def: int
    priv_def: int
    hygiene_hits: list[tuple[int, str]]

    @property
    def tot_thm(self) -> int:
        return self.pub_thm + self.priv_thm


def analyze_lean_file(idx: int, name: str, path: pathlib.Path) -> ModStats:
    raw = path.read_text(encoding="utf-8")
    loc = len(raw.splitlines())
    cleaned = strip_lean_comments_and_strings(raw)

    pub_thm = priv_thm = pub_def = priv_def = 0
    for m in DECL_RE.finditer(cleaned):
        vis, kind, _ident = m.groups()
        if kind in ("theorem", "lemma"):
            if vis == "private":
                priv_thm += 1
            else:
                pub_thm += 1
        else:
            if vis == "private":
                priv_def += 1
            else:
                pub_def += 1

    hygiene_hits: list[tuple[int, str]] = []
    for lineno, line in enumerate(cleaned.splitlines(), start=1):
        for fm in FORBIDDEN_RE.finditer(line):
            hygiene_hits.append((lineno, fm.group(1)))

    return ModStats(
        idx=idx,
        name=name,
        loc=loc,
        pub_thm=pub_thm,
        priv_thm=priv_thm,
        pub_def=pub_def,
        priv_def=priv_def,
        hygiene_hits=hygiene_hits,
    )


def summarize_group(label: str, items: list[ModStats]) -> dict[str, int]:
    loc = sum(s.loc for s in items)
    pub_thm = sum(s.pub_thm for s in items)
    priv_thm = sum(s.priv_thm for s in items)
    tot_thm = pub_thm + priv_thm
    pub_def = sum(s.pub_def for s in items)
    priv_def = sum(s.priv_def for s in items)
    return {
        "count": len(items),
        "loc": loc,
        "pub_thm": pub_thm,
        "priv_thm": priv_thm,
        "tot_thm": tot_thm,
        "pub_def": pub_def,
        "priv_def": priv_def,
    }


def main() -> int:
    agg_raw = AGG_FILE.read_text(encoding="utf-8")
    agg_loc = len(agg_raw.splitlines())
    imported = [
        line.strip().removeprefix("import CollatzResearch.")
        for line in agg_raw.splitlines()
        if line.strip().startswith("import CollatzResearch.")
    ]
    disk_files = {p.stem: p for p in sorted(MOD_DIR.glob("*.lean"))}

    missing_on_disk = [m for m in imported if m not in disk_files]
    unimported = [m for m in disk_files if m not in set(imported)]

    stats: list[ModStats] = []
    for idx, mod_name in enumerate(imported, start=1):
        stats.append(analyze_lean_file(idx, mod_name, disk_files[mod_name]))

    agg_cleaned = strip_lean_comments_and_strings(agg_raw)
    agg_hits: list[tuple[int, str]] = []
    for lineno, line in enumerate(agg_cleaned.splitlines(), start=1):
        for fm in FORBIDDEN_RE.finditer(line):
            agg_hits.append((lineno, fm.group(1)))

    total_mods = len(stats)
    g_1_49 = summarize_group("Modules 1-49", stats[:49])
    g_50_59 = summarize_group("Modules 50-59", stats[49:59])
    g_60_64 = summarize_group("Modules 60-64", stats[59:64])
    g_65_end = summarize_group(f"Modules 65-{total_mods}", stats[64:])
    g_1_59 = summarize_group("Modules 1-59", stats[:59])
    g_all = summarize_group(f"Modules 1-{total_mods}", stats)

    active_subdirs = (
        "core",
        "gates",
        "phase1_rounds",
        "stages02_10_barriers",
        "half1_stages16_18",
        "half2_stages19_21",
        "half2_stages22_26",
    )
    py_files = sorted(
        p
        for sub in active_subdirs
        if (LAB_DIR / sub).is_dir()
        for p in (LAB_DIR / sub).glob("*.py")
    )
    py_stats = [(p.relative_to(LAB_DIR).as_posix(), len(p.read_text(encoding="utf-8").splitlines())) for p in py_files]
    py_total_loc = sum(loc for _, loc in py_stats)

    all_hygiene_hits = [
        (s.name, lineno, tok)
        for s in stats
        for lineno, tok in s.hygiene_hits
    ] + [("CollatzResearch.lean", lineno, tok) for lineno, tok in agg_hits]

    print("=== CollatzResearch Repository Statistics ===")
    print(f"Lean modules (lean/CollatzResearch/*.lean): {len(disk_files)}")
    print(f"Lean imported in CollatzResearch.lean:      {len(imported)}")
    print(f"Lean total .lean files (incl. root):        {len(disk_files) + 1}")
    print(f"Missing on disk: {missing_on_disk} | Unimported: {unimported}")
    print()
    print("--- Lean Breakdown ---")
    header = f"{'Group':<16} {'Mods':>4} {'LOC':>8} {'PubThm':>8} {'PrivThm':>8} {'TotThm':>8} {'PubDef':>8}"
    print(header)
    print("-" * len(header))
    for label, g in [
        ("Modules 1-49", g_1_49),
        ("Modules 50-59", g_50_59),
        ("Modules 60-64", g_60_64),
        (f"Modules 65-{total_mods}", g_65_end),
        ("Modules 1-59", g_1_59),
        (f"Modules 1-{total_mods}", g_all),
    ]:
        print(
            f"{label:<16} {g['count']:>4} {g['loc']:>8} {g['pub_thm']:>8} "
            f"{g['priv_thm']:>8} {g['tot_thm']:>8} {g['pub_def']:>8}"
        )
    print(f"CollatzResearch.lean LOC: {agg_loc}")
    print(f"Total Lean LOC (incl. CollatzResearch.lean): {g_all['loc'] + agg_loc}")
    print()
    print(f"--- Modules 50-{total_mods} Per-Module Breakdown ---")
    mhead = f"{'#':>3} {'Module':<46} {'LOC':>6} {'PubThm':>7} {'PrivThm':>8} {'TotThm':>7} {'PubDef':>7}"
    print(mhead)
    print("-" * len(mhead))
    for s in stats[49:]:
        print(
            f"{s.idx:>3} {s.name:<46} {s.loc:>6} {s.pub_thm:>7} "
            f"{s.priv_thm:>8} {s.tot_thm:>7} {s.pub_def:>7}"
        )
    print()
    print("--- Python Lab Scripts (active lab/<group>/*.py, excl. archive/ & srs/) ---")
    print(f"Python script count: {len(py_stats)}")
    print(f"Python total LOC:    {py_total_loc}")
    print()
    print("--- Lean Code Hygiene Scan (outside comments/docstrings/strings) ---")
    print(f"Forbidden token hits (sorry/admit/native_decide/axiom/sorryAx/ofReduceBool/Mathlib): {len(all_hygiene_hits)}")
    if all_hygiene_hits:
        for mod, ln, tok in all_hygiene_hits:
            print(f"  HIT: {mod}:{ln}: {tok}")
        return 1
    if missing_on_disk or unimported:
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
