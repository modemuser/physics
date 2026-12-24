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

Whatever the abstract says, every level takes up in its body, however briefly (the owner, 18 Dec). Each level's body ties
its passage to the claim by a comment line beside it, which neither the PDF nor the web page shows:

    % abstract: <claim>                                     the claim's name as in CLAIMS, or a target of NOT_YET

The paragraph the tie stands in must say the claim (CLAIM_WORDS) and carry a mark; a number of the claim's sentence that
the paragraph repeats must be the abstract's. A new abstract sentence lands with its passages in all four levels.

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
SUMMARY = PAPER / "summary.tex"      # the long form: the note opens its body with it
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
    "the sum over histories is a matrix power",
    "QED's diagrams grow factorially",
    "the matrix power's work grows linearly",
    "three generations",
    "energy and momentum from the charges",
    "the electron's phase 2/9 from its energy and mass",
    "Koide's form from a stay and a step",
    "the proton is the electron turned over",
    "the lepton mass ratios",
    "the chart's bindings",
    "the chart's two fitted numbers",
    "hydrogen's levels in NIST's table",
    "hydrogen's levels with the Lamb shift",
    "water is bent",
    "what we put in is counted once",
)
# The targets the abstract names as not yet reached (each must have a '% not yet:' line).
NOT_YET = ("the quark masses", "Cabibbo's angle", "the binding energies of the light nuclei",
           "the electron's anomalous moment")

# What is notation and not a number: the storeys' names, the proof assistant's version, the signature, sin^2.
NOTATION = re.compile(r"E_\{?\d+\}?|Lean 4|\(3,\s*1\)|\\sin\^2|\\cos\^2")
NUMBER = re.compile(r"10\^\{-?\d+\}|\d+(?:\.\d+)?(?:/\d+)?(?:\s*\\pi)?")
QUOTE = r"\\begin\{quote\}\\small\s*\\input\{abstract\}\s*\\end\{quote\}"
LINE = re.compile(r"^\s*%\s*(claim|number|not yet):\s*(.*?)\s*\|\s*(.*?)\s*$")


# ---- reading abstract.tex ----------------------------------------------------------------------------------------------

def _read() -> str:
    assert ABSTRACT.is_file(), f"{ABSTRACT.relative_to(ROOT)} is missing: the one abstract of the four levels"
    assert SUMMARY.is_file(), f"{SUMMARY.relative_to(ROOT)} is missing: the abstract's long form, which the note carries"
    # the short abstract, then its long form: the ties (claim, number, not yet) stand in the summary, and a number the
    # abstract shows is held by the summary's '% number:' line for it
    return ABSTRACT.read_text(encoding="utf-8") + "\n\n" + SUMMARY.read_text(encoding="utf-8")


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


def test_the_abstract_is_short_and_the_summary_carries_the_rest() -> None:
    """Target (the owner, 19 Dec): the abstract is a paper's abstract, a short box: it opens with the question and the
    method (physics in Git: targets written first, with their sources), in at most 250 words; the long form is the summary (paper/summary.tex), which the note alone opens its body
    with. The abstract's "more than seven hundred" targets not yet reached is the package's count."""
    shown = " ".join(ln for ln in ABSTRACT.read_text(encoding="utf-8").splitlines() if not ln.lstrip().startswith("%"))
    words = re.sub(r"\$[^$]*\$", " x ", shown).split()
    assert len(words) <= 250, f"the abstract has {len(words)} words"
    assert shown.lstrip().startswith("How much of established physics can be reached from whole numbers?"), shown[:80]
    assert "We put physics in Git" in shown and "counts and reflections" in shown, "the title's words"
    assert "effective theory" in shown and "a step we call the modem" in shown
    assert SUMMARY.is_file(), "paper/summary.tex is missing"
    assert len(" ".join(ln for ln in SUMMARY.read_text(encoding="utf-8").splitlines()
                        if not ln.lstrip().startswith("%")).split()) > len(words), "the summary is the longer form"
    # the summary is read on its own (the owner, 19 Dec: "the summary starts with at 12 ... what at 12? There's a
    # sentence missing"): its opening says what a tick is and what is counted; the particles come first, the modem after
    # them (the owner, 24 Dec: the standalone paper, from ticks to the standard model, "should become part of all")
    first = " ".join(ln for ln in "\n".join(SUMMARY.read_text(encoding="utf-8").split("\n\n")[:2]).splitlines()
                     if not ln.lstrip().startswith("%"))
    assert first.startswith("One tick is the nine reflections of affine $E_8$") and "a bit" in first, first[:80]
    for level in LEVELS:
        n = (PAPER / f"{level}.tex").read_text(encoding="utf-8").count("\\input{summary}")
        assert n == (1 if level == "note" else 0), f"{level}.tex inputs the summary {n} times"
    total = int(re.search(r"\\newcommand\{\\nTargetsTotal\}\{(\d+)\}", (PAPER / "counts.tex").read_text()).group(1))
    assert "More than seven hundred targets" in shown and total > 700, total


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


# ---- every level takes the abstract up in its body (the owner, 18 Dec) -------------------------------------------------------
# "If that sentence goes in the abstract, every paper needs to pick it up in the body, however short ... you can't say
# something in the abstract and then not have it in the paper." The tie is a comment line beside the passage that takes
# a claim up, in each level's own text:
#
#     % abstract: <claim>          the claim's name exactly as in CLAIMS (or a target of NOT_YET)
#
# A tie belongs to the paragraph it stands in (the lines between two blank lines, with a sentence that runs on past a
# displayed equation). That paragraph must say the claim in
# its own words (CLAIM_WORDS: the word or formula without which the claim is not said; a stray mention elsewhere does not
# count, the tie names the place) and carry a mark, \mk{<letter> <record>}, as every claim of the body does (a mark whose
# record is still to write counts when test_marks lists it in UNREACHED, as the sentences on the settings are). So the tie
# cannot drift from its passage, a passage cannot drop its claim or its mark without this test failing, and a claim
# added to the abstract fails until its passage is written in all four levels.

# The words a passage must say to take a claim up (a regular expression, case ignored, on the passage as printed).
CLAIM_WORDS = {
    "the form is degenerate at nine": r"degenerate|9\s*-\s*n\b",
    "the modem's rapidity": r"rapidity|\\tanh",
    "signature (3,1) at twelve": r"\(\s*3\s*,\s*1\s*\)|x\^2\s*\+\s*y\^2\s*\+\s*z\^2\s*-\s*t\^2",
    "four null links": r"null (?:links?|vectors?)",
    "Dirac's mass shell": r"mass[- ]shell",
    "the tick sorts the 240 roots into multiplets": r"multiplet",
    "the standard model's charges": r"charge",
    "the clocks of 2, 3 and 5 fused": r"\bfus(?:ed|es|ing|ion)\b|clocks multiplied|\\otimes",
    "trinification": r"trinification",
    "sin^2 theta_W = 3/8 at unification": r"3/8|\\[td]?frac\s*\{?3\}?\s*\{?8\}?|three eighths",
    "Schwarzschild's metric": r"Schwarzschild",
    "light bending": r"\bben[dt]|deflect",
    "the perihelion": r"perihelion",
    "Tolman's law": r"Tolman",
    "Einstein's equations from delta Q = T dS": r"Clausius|\\delta\s*Q",
    "8 pi G": r"8\s*\\pi\s*G",
    "Hawking's temperature": r"Hawking|\\frac\{1\}\{8\\pi M\}|1/\(8\\pi M\)",
    "the lifetime 5120 pi M^3": r"5120",
    "Page's curve": r"Page",
    "Born's rule": r"Born",
    "the correlation -a.b": r"-\s*(?:\\[,;!]\s*)*(?:\\(?:mathbf|vec|boldsymbol)\{)?a\}?\s*\\cdot",
    "Fock's sphere": r"Fock",
    "hydrogen's levels": r"hydrogen|\\frac\{E_1\}\{n\^2\}|E_1\s*/\s*n\^2",
    "the sum over histories is a matrix power": r"matrix power",
    "QED's diagrams grow factorially": r"factorial",
    "the matrix power's work grows linearly": r"\blinear",
    "three generations": r"three generations|k = 3|three places",
    "energy and momentum from the charges": r"hypercharge|Y\\,?\s*T_3",
    "Koide's form from a stay and a step": r"Koide",
    "the proton is the electron turned over": r"turned over",
    "the electron's phase 2/9 from its energy and mass": r"2/9|\\[td]?frac\s*\{?2\}?\s*\{?9\}?|two ninths",
    "the lepton mass ratios": r"m_\\mu\s*/\s*m_e|\\frac\{m_\\mu\}\{m_e\}|206\.\d",
    "the chart's bindings": r"IAEA",
    "the chart's two fitted numbers": r"\bfit",
    "hydrogen's levels in NIST's table": r"NIST",
    "hydrogen's levels with the Lamb shift": r"Lamb",
    "water is bent": r"\bbent\b",
    "what we put in is counted once": r"ledger",
}
NOT_YET_WORDS = {
    "the quark masses": r"quark masses|masses of the quarks|quark mass",
    "Cabibbo's angle": r"Cabibbo",
    "the binding energies of the light nuclei": r"light nuclei",
    "the electron's anomalous moment": r"anomalous (?:magnetic )?moment",
}
TIE = re.compile(r"^\s*%\s*abstract:\s*(.*?)\s*$")
MARK = re.compile(r"\\mk\{\s*[LCDHRPOF]\b[^}]*\b[A-Z]{3}-(?:NEW-)?\d+")
# What is not the body: the shared abstract itself, and the generated or front matter each level \input's.
NOT_BODY = ("abstract", "title", "levels", "counts", "version", "sheets/")


def body(level: str) -> list[tuple[str, int, str]]:
    """(file, line number, line) of a level's body as a reader meets it: from the line after the abstract's quote to the
    bibliography, every \\input followed in order, comment lines kept (they hold the ties). A file's end is a blank."""
    def read(name: str) -> list[tuple[str, int, str]]:
        path = PAPER / (name if name.endswith(".tex") else name + ".tex")
        if not path.is_file():
            return []
        rel = str(path.relative_to(ROOT))
        out: list[tuple[str, int, str]] = [(rel, 0, "")]
        for k, line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
            out.append((rel, k, line))
            for m in re.finditer(r"\\input\{([^}]+)\}", re.sub(r"(?<!\\)%.*", "", line)):
                if not m.group(1).startswith(NOT_BODY):
                    out.extend(read(m.group(1)))
                    out.append((rel, k, ""))
        out.append((rel, 0, ""))
        return out

    lines = read(level)
    start = next(i for i, (_, _, ln) in enumerate(lines) if "\\input{abstract}" in ln)
    end = next((i for i, (_, _, ln) in enumerate(lines) if i > start and re.match(r"\s*\\bibliography\{", ln)),
               len(lines))
    return lines[start + 1:end]


# A sentence that runs on past a displayed equation is one passage: a block that opens with a display, a mark or a
# lower-case word continues the block before it.
CONTINUES = re.compile(r"\s*(?:\\\[|\$\$|\\begin\{(?:equation|align|gather|multline)\*?\}|\\mk\{|[a-z(,;:.])")


def blocks(level: str) -> list[list[tuple[str, int, str]]]:
    """The body's passages: its lines between blank lines, a block that continues a sentence joined to the one before."""
    out: list[list[tuple[str, int, str]]] = []
    block: list[tuple[str, int, str]] = []
    for f, k, ln in body(level) + [("", 0, "")]:
        if ln.strip():
            block.append((f, k, ln))
            continue
        if block:
            first = next((x for _, _, x in block if not x.lstrip().startswith("%")), "")
            if out and first and CONTINUES.match(first) and out[-1][-1][0] == block[0][0]:
                out[-1].extend(block)
            else:
                out.append(block)
        block = []
    return out


def passages(level: str) -> list[dict]:
    """The body's passages that carry a tie: {'where': file:line of the tie, 'ties': [names], 'text': the passage as
    printed (comments dropped)}."""
    out = []
    for block in blocks(level):
        ties = [(f, k, m.group(1)) for f, k, ln in block if (m := TIE.match(ln))]
        if ties:
            text = " ".join(re.sub(r"(?<!\\)%.*", "", ln) for _, _, ln in block)
            out.append({"where": f"{ties[0][0]}:{ties[0][1]}", "ties": [t for _, _, t in ties],
                        "text": " ".join(text.split())})
    return out


def _marked(p: dict) -> bool:
    """The passage carries a mark naming a record, or a mark whose record is still to write and is listed so, by its
    file and the words before it, in test_marks.UNREACHED (the method's own sentences: the settings, the guards)."""
    from physics.tests.test_marks import UNREACHED
    if MARK.search(p["text"]):
        return True
    where = p["where"].rsplit(":", 1)[0]
    return any(f == where and " ".join(phrase.split()) + " \\mk{" in p["text"] for f, phrase in UNREACHED)


def _words_of(name: str) -> str | None:
    return CLAIM_WORDS.get(name) or NOT_YET_WORDS.get(name)


def _taken_up(level: str) -> dict[str, list[dict]]:
    """name -> the passages of the level that tie it and say it with a mark."""
    found: dict[str, list[dict]] = {}
    for p in passages(level):
        for name in p["ties"]:
            words = _words_of(name)
            if words and re.search(words, p["text"], re.I) and _marked(p):
                found.setdefault(name, []).append(p)
    return found


def test_the_words_name_every_claim_and_target() -> None:
    """CLAIM_WORDS names exactly the claims of CLAIMS, NOT_YET_WORDS exactly the targets of NOT_YET."""
    assert set(CLAIM_WORDS) == set(CLAIMS), sorted(set(CLAIM_WORDS) ^ set(CLAIMS))
    assert set(NOT_YET_WORDS) == set(NOT_YET), sorted(set(NOT_YET_WORDS) ^ set(NOT_YET))


def test_each_tie_stands_beside_its_passage() -> None:
    """Every '% abstract:' line of a level's body names a claim or a not-yet target of the abstract, stands in a
    paragraph that prints prose, and that paragraph says the claim in its words and carries a mark with its record."""
    problems = []
    for level in LEVELS:
        for p in passages(level):
            for name in p["ties"]:
                words = _words_of(name)
                if words is None:
                    problems.append(f"{level} {p['where']}: '{name}' is no claim or target of the abstract")
                elif not re.search(words, p["text"], re.I):
                    problems.append(f"{level} {p['where']}: the passage tied to '{name}' does not say it ({words})")
                elif not _marked(p):
                    problems.append(f"{level} {p['where']}: the passage tied to '{name}' carries no mark")
    assert not problems, f"{len(problems)} ties:\n" + "\n".join(problems)


def test_every_claim_of_the_abstract_is_taken_up_in_every_levels_body() -> None:
    """Target (the owner, 18 Dec): every distinct claim of the abstract is taken up in the body of the note, the letter,
    the article and the book, by a passage tied to it that says it and carries its mark."""
    names = list(dict.fromkeys(c for c, _ in tagged("claim")))
    missing = {level: [c for c in names if c not in _taken_up(level)] for level in LEVELS}
    missing = {level: cs for level, cs in missing.items() if cs}
    assert not missing, "claims of the abstract no passage takes up:\n" + "\n".join(
        f"  {level} ({len(cs)}): {cs}" for level, cs in missing.items())


def test_the_method_the_abstract_names_is_said_in_every_level() -> None:
    """Target (the owner, 19 Dec: "we talk about Git in the abstract, and there's no Git to be found in the paper"): what
    the abstract says of how the theory is kept (in Git, targets first, one ledger, the history) is said in the body
    of the note, the letter, the article and the book."""
    import glob
    import os
    paper = os.path.join(ROOT, "paper")
    files = {"note": ["note.tex"], "letter": ["letter/*.tex"], "article": ["article/*.tex"],
             "book": ["book/front.tex", "book/how-it-is-built.tex"]}
    missing = []
    for level, pats in files.items():
        body = " ".join(open(f, encoding="utf-8").read() for pat in pats for f in sorted(glob.glob(os.path.join(paper, pat))))
        body = " ".join(body.split())
        for words in ("Git repository", "written first", "swapped", "keeps every step"):
            if words not in body:
                missing.append(f"{level}: {words}")
    assert not missing, missing


def test_every_level_names_what_is_not_yet_reached() -> None:
    """Every target the abstract names as not yet reached is named in the body of each level (section 6, an appendix
    or the open problems may serve), by a passage tied to it that names it and carries its mark."""
    names = list(dict.fromkeys(t for t, _ in tagged("not yet")))
    missing = {level: [t for t in names if t not in _taken_up(level)] for level in LEVELS}
    missing = {level: ts for level, ts in missing.items() if ts}
    assert not missing, "targets not yet reached that a level's body does not name:\n" + "\n".join(
        f"  {level}: {ts}" for level, ts in missing.items())


def _groups() -> list[tuple[list[tuple[str, str]], list[str]]]:
    """The abstract's sentences as their comment blocks: ([(printed, ref) of its numbers], [its claims]); a block is the
    comment lines between two printed lines."""
    out: list[tuple[list[tuple[str, str]], list[str]]] = []
    nums: list[tuple[str, str]] = []
    claims: list[str] = []
    for line in _read().splitlines():
        m = LINE.match(line)
        if m:
            if m.group(1) == "number":
                nums.append((m.group(2), m.group(3)))
            elif m.group(1) == "claim":
                claims.append(m.group(2))
        elif not line.lstrip().startswith("%"):
            if nums or claims:
                out.append((nums, claims))
            nums, claims = [], []
    if nums or claims:
        out.append((nums, claims))
    return out


# A number in a passage repeats one of the abstract's numbers when it lies within this share of it. A passage that
# repeats it must print the package's value at least once, to the digits it shows; numbers near it beside that are other
# quantities set next to it (a measured value, a count of a part: 65 levels and the ionization limit beside NIST's 66).
# Small whole numbers and bounds by order of magnitude (10^{-k}) are not read: they recur in other senses. Nor is a
# number with a unit after it: the abstract's numbers are pure.
REPEAT_WITHIN = 0.02
BODY_NUMBER = re.compile(r"(?<![\w.^{\\/])(\d+(?:\.\d+)?(?:/\d+)?)(?:\s*\\times\s*10\^\{(-?\d+)\})?(?![\d./])")
UNIT = re.compile(r"\$?\s*(?:~|\\,|\\ )?\s*(?:\\mathrm\{)?(?:[kMG]?eV|[kMG]?Hz|cm|km|fm|mas|K\b|s\b)")


def _ratio(printed: str) -> float:
    """A printed number as a value: a decimal, a whole number, or a ratio of them ('8.46/2' of $8.46/2\\pi$)."""
    top, _, bottom = printed.partition("/")
    return float(Fraction(top)) / float(Fraction(bottom or "1"))


def _repeats() -> list[str]:
    problems = []
    groups = [([(pr, _value(ref)) for pr, ref in nums if not re.fullmatch(r"\d|10\^\{-?\d+\}", pr)], claims)
              for nums, claims in _groups()]
    for level in LEVELS:
        for p in passages(level):
            text = p["text"]
            shown = [(f"{m.group(1)}\\times10^{{{m.group(2)}}}" if m.group(2) else m.group(1),
                      _ratio(m.group(1)) * (10.0 ** int(m.group(2)) if m.group(2) else 1.0))
                     for m in BODY_NUMBER.finditer(text) if not UNIT.match(text, m.end())]
            for nums, claims in groups:
                if not set(claims) & set(p["ties"]):
                    continue
                for printed, v in nums:
                    near = [s for s, x in shown if x and abs(x - float(v)) <= REPEAT_WITHIN * abs(float(v))]
                    if near and not any(shows(s, v) for s in near):
                        problems.append(f"{level} {p['where']}: {', '.join(near)} where the abstract prints {printed}")
    return problems


def test_a_number_the_body_repeats_is_the_abstracts() -> None:
    """A passage tied to a claim that repeats a number of the claim's sentence prints the same number: the package's
    value to the digits the passage shows."""
    problems = _repeats()
    assert not problems, "\n".join(problems)


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
