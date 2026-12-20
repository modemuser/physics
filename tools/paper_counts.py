#!/usr/bin/env python3
"""Generate paper/counts.tex from the physics package (expected failures, group counts, and ledger counts).

Run:
  python3 tools/paper_counts.py           # write paper/counts.tex
  python3 tools/paper_counts.py --check   # exit 1 if paper/counts.tex differs from render_counts()
"""
from __future__ import annotations

import argparse
import json
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
SRC_PYTHON = ROOT / "src" / "python"
COUNTS_TEX = ROOT / "paper" / "counts.tex"

if str(SRC_PYTHON) not in sys.path:
    sys.path.insert(0, str(SRC_PYTHON))

_SMALL_WORDS = (
    "zero", "one", "two", "three", "four", "five", "six", "seven", "eight", "nine",
    "ten", "eleven", "twelve", "thirteen", "fourteen", "fifteen", "sixteen", "seventeen",
    "eighteen", "nineteen",
)
_TENS_WORDS = ("", "", "twenty", "thirty", "forty", "fifty", "sixty", "seventy", "eighty", "ninety")


def english_word(n: int, zero: str = "zero") -> str:
    """Return lowercase English word for a small non-negative integer."""
    if n == 0:
        return zero
    if 0 < n < 20:
        return _SMALL_WORDS[n]
    if 20 <= n < 100:
        tens, ones = divmod(n, 10)
        return _TENS_WORDS[tens] if ones == 0 else f"{_TENS_WORDS[tens]}-{_SMALL_WORDS[ones]}"
    return str(n)


def group_macro_name(group: str) -> str:
    """Deterministic ASCII-letters-only LaTeX macro name (without leading backslash) for a LETTER_GROUPS key."""
    stem = group[4:] if group.startswith("The ") else group
    words = re.findall(r"[A-Za-z]+", stem)
    name = "nGroup" + "".join(w[:1].upper() + w[1:] for w in words)
    assert re.fullmatch(r"[A-Za-z]+", name), f"invalid macro name {name!r} for {group!r}"
    return name


def count_tests() -> tuple[int, int]:
    """The package's tests: module-level functions named test_* in physics/tests/**/test_*.py, and the modules that
    hold at least one."""
    import ast

    tests = modules = 0
    for f in sorted((SRC_PYTHON / "physics" / "tests").rglob("test_*.py")):
        tree = ast.parse(f.read_text(encoding="utf-8"))
        n = sum(1 for x in tree.body
                if isinstance(x, (ast.FunctionDef, ast.AsyncFunctionDef)) and x.name.startswith("test_"))
        if n:
            tests += n
            modules += 1
    return tests, modules


def compute_counts() -> dict[str, str]:
    """Compute all paper count macros from the physics package."""
    from physics import config
    from physics.tests.test_paper import LETTER_GROUPS, NOT_PHYSICS, expected_failures_by_module

    by_mod = expected_failures_by_module()
    phys = {k: v for k, v in by_mod.items() if k not in NOT_PHYSICS}
    sets = sum(phys[k] for k in LETTER_GROUPS["The data sets"])
    total = sum(phys.values())
    single = total - sets

    out: dict[str, str] = {
        "nTargetsTotal": str(total),
        "nTargetsSingle": str(single),
        "nTargetsDataSets": str(sets),
        "nTargetsDataSetsWord": english_word(sets),
        "nTargetModules": str(len(phys)),
    }
    # No total of tests: it changes with every test any branch adds, so counts.tex would go stale on every car (16 Dec).

    for group, modules in LETTER_GROUPS.items():
        macro = group_macro_name(group)
        assert macro not in out, f"duplicate macro name {macro!r}"
        out[macro] = str(sum(phys[k] for k in modules))

    kinds = config.counts_by_kind()
    price = {c: sum(1 for p in config.PRICES.values() if p.number == c) for c in config.NUMBER_CLASSES}
    priced_total = sum(price.values())

    ledger = {
        "nSettingsTotal": str(sum(kinds.values())),
        "nSettingsPutIn": str(kinds["put in"]),
        "nSettingsInterpretation": str(kinds["interpretation"]),
        "nSettingsBorrowed": str(kinds["borrowed"]),
        "nSettingsFound": str(kinds["found"]),
        "nSettingsNumerics": str(kinds["numerics"]),
        "nSettingsGiven": str(kinds["given"]),
        "nSettingsAnsatz": str(kinds["ansatz"]),
        "nSettingsAnsatzWord": "ansatz" if kinds["ansatz"] == 1 else 'ans\\"atze',
        "nSettingsPriced": str(priced_total),
        "nSettingsPricedWord": english_word(priced_total).capitalize(),
        "nPriceWhole": str(price["whole"]),
        "nPriceRational": str(price["rational"]),
        "nPriceAlgebraic": str(price["algebraic"]),
        "nPriceAlgebraicWord": english_word(price["algebraic"], zero="none"),
        "nPriceModem": str(price["modem"]),
        "nPriceSwitch": str(price["switch"]),
        "nPriceSwitchWord": english_word(price["switch"]),
        "nPriceMeasured": str(price["measured"]),
        "nPriceMeasuredWord": english_word(price["measured"]),
    }
    for k, v in ledger.items():
        assert re.fullmatch(r"[A-Za-z]+", k), f"invalid macro name {k!r}"
        assert k not in out, f"duplicate macro name {k!r}"
        out[k] = v

    established = json.loads((ROOT / "registry" / "established.json").read_text(encoding="utf-8"))
    est_counts = {
        "nEstablishedTotal": str(len(established)),
        "nEstablishedFilled": str(sum(1 for r in established if r.get("state") in ("filled", "escaped")))    # reached, as Status counts it,
    }
    for k, v in est_counts.items():
        assert re.fullmatch(r"[A-Za-z]+", k), f"invalid macro name {k!r}"
        assert k not in out, f"duplicate macro name {k!r}"
        out[k] = v

    return out


def render_counts() -> str:
    """Render the full contents of paper/counts.tex."""
    counts = compute_counts()
    lines = [
        "% Generated by tools/paper_counts.py from the physics package; do not edit by hand.",
    ]
    for name, value in counts.items():
        lines.append(f"\\newcommand{{\\{name}}}{{{value}}}")
    return "\n".join(lines) + "\n"


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Generate or check paper/counts.tex from the physics package.")
    parser.add_argument("--check", action="store_true", help="Check that paper/counts.tex matches render_counts().")
    args = parser.parse_args(argv)

    rendered = render_counts()
    if args.check:
        if not COUNTS_TEX.is_file():
            print(f"MISSING: {COUNTS_TEX}", file=sys.stderr)
            return 1
        current = COUNTS_TEX.read_text(encoding="utf-8")
        if current != rendered:
            print(f"OUT OF DATE: {COUNTS_TEX} differs from tools/paper_counts.py output.", file=sys.stderr)
            return 1
        print(f"OK: {COUNTS_TEX} is up to date.")
        return 0

    COUNTS_TEX.write_text(rendered, encoding="utf-8")
    print(f"Wrote {COUNTS_TEX} ({len(compute_counts())} macros).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
