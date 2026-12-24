"""Every symbol is introduced at its first use, in reading order (procedure rule 19, 15 Dec).

A reader of the article met a Hebrew letter with no word on what it is, and never met aleph at all: a symbol that
arrives unannounced makes the text unreadable, so every symbol is introduced bit by bit.

Each paper (note, letter, article, book) is read as a reader reads it: its main file with every \\input expanded in
order, comments dropped. For each symbol below, the sentence of its FIRST appearance must introduce it: say what it is
(its name) and, where it is a count, its value. The appendices of generated sheets are skipped (they come after the
text and carry their own key).
"""
from __future__ import annotations

import os
import re

from physics.tests.targets import run_module

PAPER = os.path.normpath(os.path.join(os.path.dirname(__file__), "..", "..", "..", "..", "paper"))

PAPERS = ("note", "letter", "article", "book")

# symbol (a regex on the LaTeX) -> what its first sentence must contain (regexes, all of them). The order is roughly
# the order a reader meets them: the shares and the modem, the storeys, the counting, the sides, the charges, gravity.
INTRODUCTIONS: dict[str, tuple[str, ...]] = {
    # the two shares of the ticks, and what the modem makes of them
    r"\\alpha(?![_^A-Za-z])": (r"empty",),
    r"\\omega(?![_^A-Za-z])": (r"bit",),
    r"\bmodem\b": (r"modulat|projection|device|turns|counting becomes measuring",),
    r"(?<![\\A-Za-z_{])u\s*=": (r"velocit|step",),
    r"\\theta(?![_A-Za-z])": (r"angle|latitude|Mercator",),
    r"\\eta(?![_A-Za-z])": (r"rapidity",),
    r"(?<![\\A-Za-z_{(,])N\s*=": (r"lapse|clock",),
    r"\\psi(?![_A-Za-z])": (r"conformal|ruler",),
    r"\bput in\b": (r"counted|ledger|settings?|chosen|structure",),
    r"\\mk\{": (r"Lean",),
    # the diagram and its storeys
    r"E_n\b|E_\{n\}": (r"node|first",),
    r"\bstoreys?\b": (r"node|E_n|E_\{?n|diagram",),
    r"\bchronon": (r"root|first storey|distinction|\\chi",),
    r"\bholons?\b": (r"E_8|E_\{8\}|frame|whole",),
    r"\blinks?\b": (r"null|direction",),
    r"\blink sets?\b": (r"four|links",),
    # the counting: the tick and its four letters
    r"\\aleph\b": (r"tick",),
    r"\\gimel\b": (r"hour", r"10|\\daleth\s*/\s*3|ten"),
    r"\bhours?\b": (r"10|\\gimel|ten",),
    r"\\daleth\b": (r"day", r"30"),
    r"\bday\b": (r"30|\\daleth|thirty",),
    r"\\beth\b": (r"year", r"120|4\s*\\daleth"),
    r"\\vartheta\b": (r"highest root",),
    r"g_t\b|g_\{t\}": (r"bit|\\vartheta|highest root",),
    r"\bcarriers?\b": (r"clock|period|2|R_|force",),
    # the two sides of a root's day
    r"E_e\b|E_\{e\}": (r"even",),
    r"E_o\b|E_\{o\}": (r"odd",),
    r"(?<![A-Za-z\\{_])B(?=\s*=\s*E_e|\s*u_s|\^2|\\sigma)": (r"E_e|sum|total",),
    r"\\sigma_e\b|\\sigma_\{e\}": (r"side",),
    r"\\sigma_o\b|\\sigma_\{o\}": (r"side",),
    r"u_s\b|u_\{s\}": (r"side|\\sigma_e",),
    r"\\varphi\b": (r"golden",),
    # the two sums of squares (the texts rebuilt from the standalone paper, 24 Dec), and the rings of the tick
    r"p_\+": (r"even",),
    r"p_-": (r"odd",),
    r"\brings\b": (r"two|2|tick",),
    # the charges
    r"(?<![A-Za-z\\{_])Y\s*=|\$Y\$": (r"[Hh]ypercharge|count",),
    r"T_3\b|T_\{3\}": (r"isospin|weak",),
    r"\\delta(?![_A-Za-z])(?!\s*Q)": (r"phase|null root|imaginary root|\\alpha_0|sum|mass over twice the energy",),
    # gravity
    r"\bdark spheres?\b": (r"black hole|stops|no tick is empty",),
    # the model's words a newcomer meets without a symbol
    r"\bevents? of two\b": (r"sum|difference|meet|reflection",),
    r"\bwalkers?\b": (r"walk",),
    r"\bthe net\b(?! chirality)": (r"lattice|links|net of",),
    r"\bthe lens\b": (r"Dirac|projection|level|reads|depth",),
    r"\bhub(?:'s)?\b": (r"branch|node",),
    r"\bthe package\b": (r"code|tests?\b|functions?",),
}

SKIP_INPUTS = ("sheets/",)
HEADING = re.compile(r"(\\(?:part|chapter|(?:sub)*section|paragraph)\*?)(?:\[[^\]]*\])?\{(?:[^{}]|\{[^{}]*\})*\}")


def _read(name: str) -> str:
    path = os.path.join(PAPER, name if name.endswith(".tex") else name + ".tex")
    if not os.path.exists(path):
        return ""
    text = open(path, encoding="utf-8").read()
    text = re.sub(r"(?<!\\)%.*", "", text)

    def expand(m: re.Match[str]) -> str:
        inner = m.group(1)
        if inner.startswith(SKIP_INPUTS) or inner in ("title", "levels", "version.tex"):
            return ""
        return _read(inner)

    return re.sub(r"\\input\{([^}]+)\}", expand, text)


def reading_order(paper: str) -> str:
    """the paper's text as a reader meets it, from the abstract on"""
    text = _read(paper)
    start = text.find("\\begin{document}")
    text = text[start:] if start >= 0 else text
    # a name in typewriter type is a name in the code, not a use of the word
    text = re.sub(r"\\texttt\{(?:[^{}]|\{[^{}]*\})*\}", "", text)
    # a heading names what the text under it introduces: its title is not a use
    return HEADING.sub(lambda m: m.group(1) + "{}", text)


END = re.compile(r"\.\s|\n\s*\n|\\paragraph\b|\\(?:sub)*section\b|\\chapter\b|\\part\b|\\item\b")


def first_sentence_with(text: str, symbol: str) -> str | None:
    """the sentence (from the last full stop, blank line, heading or item before it to the next) of a symbol's first
    use"""
    m = re.search(symbol, text)
    if not m:
        return None
    a = max((e.end() for e in END.finditer(text, 0, m.start())), default=0)
    after = END.search(text, m.end())
    b = after.start() if after else len(text)
    return text[a:b + 1]


def missing_introductions() -> list[str]:
    out = []
    for paper in PAPERS:
        text = reading_order(paper)
        for symbol, needs in INTRODUCTIONS.items():
            sentence = first_sentence_with(text, symbol)
            if sentence is None:
                continue
            lacking = [n for n in needs if not re.search(n, sentence)]
            if lacking:
                out.append(f"{paper}: {symbol} first used without {lacking}: ...{' '.join(sentence.split())[:160]}...")
    return out


def test_every_symbol_is_introduced_where_it_is_first_used() -> None:
    """In every paper, the first sentence that uses a symbol says what it is (and, for a count, its value)."""
    missing = missing_introductions()
    assert not missing, "\n".join(missing)


def test_the_four_letters_stand_together_where_the_counting_begins() -> None:
    """Every paper that uses a Hebrew letter introduces all four together in one passage, beginning with aleph, the
    tick: the count of ticks is where the letters begin."""
    bad = []
    letters = ("aleph", "gimel", "daleth", "beth")
    for paper in PAPERS:
        text = reading_order(paper)
        pos = {
            sym: (m.start() if (m := re.search(rf"\\{sym}\b", text)) else None)
            for sym in letters
        }
        if not any(pos[s] is not None for s in ("gimel", "daleth", "beth")):
            continue
        missing = [s for s in letters if pos[s] is None]
        if missing:
            bad.append(f"{paper}: missing {missing}")
            continue
        lo = min(pos[s] for s in letters if pos[s] is not None)
        hi = max(pos[s] for s in letters if pos[s] is not None)
        if pos["aleph"] != lo:
            bad.append(f"{paper}: aleph ({pos['aleph']}) does not lead {pos}")
        elif hi - lo > 1000 or re.search(r"\\(?:part|chapter|(?:sub)*section)\b", text[lo:hi]):
            bad.append(f"{paper}: letters spread apart ({hi - lo} chars) or split by heading")
    assert not bad, "; ".join(bad)


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    raise SystemExit(main())
