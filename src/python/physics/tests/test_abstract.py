"""The one abstract (paper/abstract.tex), guarded against the package (15 Dec).

**TEST-DRIVEN PHYSICS. Every run, every brief, every agent, no exception:**
**1. The test list comes FIRST, as the chapter: the published and measured TARGETS, each a test that states the target.**
**2. Run it, see it RED. Then write the physics in the package until it turns green.**
**3. A target not reached stays an EXPECTED FAILURE (tests/targets.py) stating the target. Never a passing test that
   asserts the miss. It turns green, and its mark goes, when the target is reached.**
**4. Every brief to an agent opens with these four lines, copied verbatim.**

The note, the letter, the article and the book open with one abstract, `paper/abstract.tex`, by `\\input{abstract}`, so
the four levels cannot say it differently. It shows no marks; its claims are tied to their tests by LaTeX comment lines,
which neither the PDF nor the web page shows:

    % claim: <short claim> | <module>::<test function>      the test exists and is not an expected failure
    % claim: <short claim> | TODO                           no passing test yet: listed by an expected failure here
    % number: <as printed> | <module>:<expression>          the package's output, printed so, is the number shown
    % not yet: <target> | <module>::<test function>         the target's test is still an expected failure

This guard holds no copy of the text and no number's value: it holds the names of the claims and of the targets the
abstract names as not yet reached, reads abstract.tex, and checks it against the package.

Run: python -m physics.tests.test_abstract
"""
from __future__ import annotations

import ast
import importlib
import importlib.util
import math
import re
import sys
from fractions import Fraction
from functools import lru_cache
from pathlib import Path

from physics.math import alphabet

from physics.tests.targets import run_module

ROOT = Path(__file__).resolve().parents[4]          # the repository (this file is src/python/physics/tests/)
PAPER = ROOT / "paper"
ABSTRACT = PAPER / "abstract.tex"
LEVELS = ("note", "letter", "article", "book")

# The claims every sentence that states a result carries, by name only (each must have a '% claim:' line).
CLAIMS = (
    "the form is degenerate at nine",
    "the modem's rapidity",
    "signature (3,1) at twelve",
    "four null links",
    "Dirac's mass shell",
    "the tick sorts the 240 roots into multiplets",
    "the standard model's charges",
    "the clocks of 2, 3 and 5 fused",
    "trinification",
    "sin^2 theta_W = 3/8 at unification",
    "Schwarzschild's metric",
    "light bending",
    "the perihelion",
    "Tolman's law",
    "Einstein's equations from delta Q = T dS",
    "8 pi G",
    "Hawking's temperature",
    "the lifetime 5120 pi M^3",
    "Page's curve",
    "Born's rule",
    "the correlation -a.b",
    "Fock's sphere",
    "hydrogen's levels",
    "Koide's form forced by the family cycle",
    "the sum of the events of two",
    "the phase sigma_e sigma_o = 2/9",
    "the lepton mass ratios",
    "the chart's bindings",
    "the chart's two fitted numbers",
    "hydrogen's levels in NIST's table",
    "hydrogen's levels with the Lamb shift",
    "what we put in is counted once",
)
# The targets the abstract names as not yet reached (each must have a '% not yet:' line).
NOT_YET = ("the quark masses", "Cabibbo's angle", "the binding energies of the light nuclei")

# What is notation and not a number: the storeys' names, the proof assistant's version, the signature, sin^2.
NOTATION = re.compile(r"E_\{?\d+\}?|Lean 4|\(3,\s*1\)|\\sin\^2|\\cos\^2")
NUMBER = re.compile(r"10\^\{-?\d+\}|\d+(?:\.\d+)?(?:/\d+)?(?:\s*\\pi)?")
QUOTE = r"\\begin\{quote\}\\small\s*\\input\{abstract\}\s*\\end\{quote\}"
LINE = re.compile(r"^\s*%\s*(claim|number|not yet):\s*(.*?)\s*\|\s*(.*?)\s*$")


# ---- reading abstract.tex ----------------------------------------------------------------------------------------------

def _read() -> str:
    assert ABSTRACT.is_file(), f"{ABSTRACT.relative_to(ROOT)} is missing: the one abstract of the four levels"
    return ABSTRACT.read_text(encoding="utf-8")


def tagged(kind: str) -> list[tuple[str, str]]:
    """(left, right) of every '% <kind>: left | right' line of abstract.tex."""
    return [(m.group(2), m.group(3)) for m in map(LINE.match, _read().splitlines()) if m and m.group(1) == kind]


def visible() -> str:
    """The text the PDF shows: abstract.tex without its comments."""
    out = []
    for line in _read().splitlines():
        out.append(re.sub(r"(?<!\\)%.*", "", line))
    return "\n".join(out)


# ---- reading the tests ---------------------------------------------------------------------------------------------------

@lru_cache(maxsize=None)
def _test_functions(module: str) -> dict[str, bool]:
    """name -> marked expected failure, for every function of a test module, read from its source (as test_targets)."""
    spec = importlib.util.find_spec(module)
    assert spec is not None and spec.origin, f"no module {module}"
    tree = ast.parse(Path(spec.origin).read_text(encoding="utf-8"))
    return {n.name: any("expected_failure" in ast.unparse(d) for d in n.decorator_list)
            for n in tree.body if isinstance(n, ast.FunctionDef)}


def _split_test(ref: str) -> tuple[str, str]:
    module, sep, name = ref.partition("::")
    assert sep and module and name, f"'{ref}' is not <module>::<test function>"
    return module, name


# ---- reading a number ------------------------------------------------------------------------------------------------------

def _value(ref: str):
    """The package's output: '<module>:<expression>' evaluated in the module (a callable result is called)."""
    module, sep, expr = ref.partition(":")
    assert sep and module and expr, f"'{ref}' is not <module>:<expression>"
    v = eval(expr, vars(importlib.import_module(module)))                     # noqa: S307 (our own comment lines)
    return v() if callable(v) else v


def _tex_value(printed: str) -> float:
    """A printed form with pi and a mass M (at M = 1) as a value: '1/(8\\pi M)' -> 1/(8 pi)."""
    s = printed.replace("\\pi", " pi ").replace("{", "(").replace("}", ")").replace("^", "**")
    s = re.sub(r"(?<=[\w)])\s+(?=[\w(])", "*", " ".join(s.split()))
    return float(eval(s, {"__builtins__": {}}, {"pi": float(alphabet.half_turn()), "M": 1}))   # noqa: S307


def shows(printed: str, v) -> bool:
    """Whether the package's output v is printed as `printed`: a decimal to its digits, 10^{-k} as the order of
    magnitude (10^(-k-1) < v <= 10^(-k)), a\\times10^{-k} to the mantissa's digits, a whole number or a fraction exactly when v is exact, else to 1e-9."""
    m = re.fullmatch(r"10\^\{(-?\d+)\}", printed)
    if m:
        k = int(m.group(1))
        return 10.0 ** (k - 1) < float(v) <= 10.0 ** k
    m = re.fullmatch(r"-?\d+\.(\d+)", printed)
    if m:
        return f"{float(v):.{len(m.group(1))}f}" == printed
    m = re.fullmatch(r"(-?\d+(?:\.(\d+))?)\\times\s*10\^\{(-?\d+)\}", printed)
    if m:
        return f"{float(v):.{len(m.group(2) or '')}e}" == f"{m.group(1)}e{int(m.group(3)):+03d}"
    if re.fullmatch(r"-?\d+(?:/\d+)?", printed) and isinstance(v, (int, Fraction)):
        return Fraction(v) == Fraction(printed)
    want = _tex_value(printed)
    return abs(float(v) - want) <= 1e-9 * abs(want)


def _occurs(printed: str) -> re.Pattern:
    return re.compile(r"(?<![\d./])" + re.escape(printed) + r"(?![\d./])")


# ---- the tests -------------------------------------------------------------------------------------------------------------

def test_each_claim_is_tied_to_a_test() -> None:
    """Every claim in CLAIMS has a '% claim:' line; each line names a test that exists and is not an expected failure
    (a line may say TODO instead: the next test lists those)."""
    lines = tagged("claim")
    names = {c for c, _ in lines}
    missing = [c for c in CLAIMS if c not in names]
    assert not missing, f"claims with no '% claim:' line in abstract.tex: {missing}"
    stray = sorted(names - set(CLAIMS))
    assert not stray, f"'% claim:' lines not in CLAIMS (add them there): {stray}"
    for claim, ref in lines:
        if ref == "TODO":
            continue
        module, name = _split_test(ref)
        fns = _test_functions(module)
        assert name in fns, f"claim '{claim}': no test {name} in {module}"
        assert not fns[name], f"claim '{claim}': {module}::{name} is an expected failure, not a passing test"


def test_every_claim_has_a_passing_test() -> None:
    """Target: every claim the abstract states has a passing test in the package (no '% claim: ... | TODO' line)."""
    todo = [c for c, ref in tagged("claim") if ref == "TODO"]
    assert not todo, f"claims with no passing test yet: {todo}"


def test_each_number_is_the_packages_output() -> None:
    """Every '% number:' line: the package's output, printed the way the text prints it, is the number shown, and the
    number is in the text."""
    lines = tagged("number")
    assert lines, "abstract.tex has no '% number:' line"
    text = visible()
    for printed, ref in lines:
        assert _occurs(printed).search(text), f"'% number: {printed}' is not in the text"
        v = _value(ref)
        assert shows(printed, v), f"{printed}: the package gives {v} ({ref})"


def test_every_number_in_the_text_has_its_line() -> None:
    """Outside the storeys' names, 'Lean 4', the signature (3,1) and sin^2, every number the text shows has a
    '% number:' line: what is left after taking out each printed number (the longest first) holds no number."""
    text = NOTATION.sub(" ", visible())
    for printed in sorted({p for p, _ in tagged("number")}, key=len, reverse=True):
        text = _occurs(printed).sub(" ", text)
    left = NUMBER.findall(text)
    assert not left, f"numbers in the abstract with no '% number:' line: {left}"


def test_what_is_not_yet_reached_is_still_not_reached() -> None:
    """Every target in NOT_YET has a '% not yet:' line and is named in the text; each line's test is still an expected
    failure. When one is no longer marked, the abstract must be rewritten."""
    lines = tagged("not yet")
    names = {t for t, _ in lines}
    missing = [t for t in NOT_YET if t not in names]
    assert not missing, f"targets with no '% not yet:' line: {missing}"
    stray = sorted(names - set(NOT_YET))
    assert not stray, f"'% not yet:' lines not in NOT_YET (add them there): {stray}"
    text = " ".join(visible().split())
    for target, ref in lines:
        assert target in text, f"'{target}' is not named in the abstract"
        module, name = _split_test(ref)
        fns = _test_functions(module)
        assert name in fns, f"'{target}': no test {name} in {module}"
        assert fns[name], f"target {target} reached: rewrite the abstract ({module}::{name} is no longer marked)"


def test_all_four_levels_open_with_it() -> None:
    """note, letter, article and book each \\input the abstract once, in a quote right after their \\levels line (a
    \\vspace between is allowed), and none keeps an abstract of its own."""
    for level in LEVELS:
        src = (PAPER / f"{level}.tex").read_text(encoding="utf-8")
        assert src.count("\\input{abstract}") == 1, f"{level}.tex: \\input{{abstract}} not exactly once"
        assert "\\begin{abstract}" not in src, f"{level}.tex has an abstract environment of its own"
        lines = [ln.strip() for ln in src.splitlines()]
        i = next((k for k, ln in enumerate(lines) if ln.startswith("\\levels{")), None)
        assert i is not None, f"{level}.tex has no \\levels line"
        after = [ln for ln in lines[i + 1:] if ln and not ln.startswith("\\vspace")]
        assert re.match(QUOTE, " ".join(after[:3])), \
            f"{level}.tex: the line after \\levels is not the quote with \\input{{abstract}} alone: {after[:3]}"
        first = re.search(r"\\begin\{quote\}.*?\\end\{quote\}", src, re.S)
        assert first and re.fullmatch(QUOTE, " ".join(first.group(0).split())), \
            f"{level}.tex: its first quote is not the abstract's"


def test_no_marker_in_the_abstract() -> None:
    """The abstract shows no marks: the paper underneath carries them."""
    assert "\\mk{" not in _read()


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
