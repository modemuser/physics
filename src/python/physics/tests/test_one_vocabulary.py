"""The papers say one word for one thing (24 Dec): the machine has ticks and rings, the modem carriers, the observer clocks.

The owner, 24 Dec: "we probably don't even need the Chi and all the Hebrew letters ... give the tick a symbol, and that's
the Aleph"; "the clocks live on the observer side"; "rings going in a loop is probably the right wording". Thirty ticks
are a frame. Every file of the four levels, the common files and the printed sheets is read, comments left out.

  1. no Hebrew letter but aleph, and no chi or rho as the sign of a chronon or a holon;
  2. thirty ticks are a frame: no "day" of ticks, no "hour" of ticks;
  3. the tick's parts of 2, 3 and 5 are rings, not clocks;
  4. the two sums of squares are p_+ and p_-, with no second pair of letters for them.
"""
from __future__ import annotations

import os
import re
from collections import Counter
from pathlib import Path

from physics.tests.targets import run_module

PAPER = Path(os.path.normpath(os.path.join(os.path.dirname(__file__), "..", "..", "..", "..", "paper")))
LEVELS = {"note": ("note.tex", "summary.tex"), "common": ("common/*.tex",), "letter": ("letter.tex", "letter/*.tex"),
          "article": ("article.tex", "article/*.tex"), "book": ("book.tex", "book/**/*.tex"), "sheets": ("sheets/*.tex",)}
# an observer's day, hour or year is time as a calendar has it: said of the Earth, the sky, a laboratory or a date
CALENDAR = re.compile(r"arcsec|a (?:day|year) (?:on|of) Earth|solar|sidereal|calendar|days? (?:old|later|after)|"
                      r"half-?li(?:fe|ves)|\byears?\b|today|per day|Julian|24 hours|GW\d|SGR|supernova", re.I)

# a label, a key of a section and the name of a test or a setting are addresses, not words of the text
KEY = re.compile(r"\\(?:label|ref|eqref|pageref|texttt|input)\{(?:[^{}]|\{\})*\}")


def _lines(level: str):
    for pat in LEVELS[level]:
        for f in sorted(PAPER.glob(pat)):
            for i, line in enumerate(f.read_text(encoding="utf-8").splitlines(), 1):
                yield f.relative_to(PAPER).as_posix(), i, KEY.sub("", re.sub(r"(?<!\\)%.*", "", line))


def _found(pattern: str, spare: re.Pattern | None = None) -> list[str]:
    hits = [(name, i, m.group(0), line[max(0, m.start() - 40):m.end() + 40])
            for level in LEVELS for name, i, line in _lines(level) for m in re.finditer(pattern, line)
            if not (spare and spare.search(line[max(0, m.start() - 60):m.end() + 60]))]
    per = Counter(name for name, *_ in hits)
    return [f"{len(hits)} in {len(per)} files: " + ", ".join(f"{n} {c}" for n, c in per.most_common(12))] + [
        f"{n}:{i}: ...{t}..." for n, i, _, t in hits[:12]] if hits else []


def _none(pattern: str, spare: re.Pattern | None = None) -> None:
    hits = _found(pattern, spare)
    assert not hits, "\n".join(hits)


def test_no_hebrew_letter_but_aleph() -> None:
    _none(r"\\(?:daleth|gimel|beth)(?![A-Za-z])")


def test_no_sign_for_the_chronon_or_the_holon() -> None:
    """The first storey's root is the chronon and the whole of E8 the holon, by name. A character of a group or a
    characteristic polynomial (chi with the element as its index) and a density (rho) are other things."""
    _none(r"chronons? \$\\chi|\$\\chi\$|holons? \$\\rho|\$\\rho\$ ?,? the holon|\\chi_[1-5k]\b|\\chi_\{[1-5k]\}")


def test_thirty_ticks_are_a_frame() -> None:
    _none(r"\b[Dd]ays?\b|\b[Hh]ours?\b", CALENDAR)


def test_the_ticks_parts_are_rings() -> None:
    _none(r"\b[Cc]locks? of (?:\$?[235]\b|two|three|five)|\b[Ff]used (?:clock|hour)|\b(?:three|its|tick's) clocks\b")


def test_one_pair_of_letters_for_the_two_sums_of_squares() -> None:
    _none(r"\\sigma_(?:[eo]\b|\{[eo](?:,[eo])?\})|(?<![A-Za-z\\])E_(?:[eo](?![a-z]{2})|\{[eo](?:,[eo])?\})|(?<![A-Za-z\\])u_s\b")


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    raise SystemExit(main())
