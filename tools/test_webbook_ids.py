#!/usr/bin/env python3
"""Self-test: a heading's id on the web pages depends only on its own section (scripts/webbook.lua).

Cited links never die and never silently move. pandoc's own ids number a repeated heading ("What is open") through
the whole page (what-is-open-6), so an edit in an earlier section moved every later one. The pages now give an
unlabelled heading its slug scoped by the enclosing section: <section>--<slug>, then -2, -3 within that section.
A heading with its own \\label keeps it. A heading whose words occur once in the page also keeps its plain slug as
an alias, so the addresses cited before stay where they were.

Two small books are built with the pages' own reader and filter: the second adds a repeated heading in an earlier
section, and a new section before the later ones; every id from the later sections must be unchanged.
Every retired anchor in webbook.ANCHOR_ALIASES points at an id that the built page (site/<page>.html) still has, and
the built page carries the alias (test_alias_targets_exist). tools/build_site.sh runs this file before the pages are
built (the alias check then skips the pages not built) and again with --aliases after scripts/webbook.py (every page
of ANCHOR_ALIASES that the build makes must then pass).
Needs pandoc. Run: python3 tools/test_webbook_ids.py [--aliases | --ids]
"""
from __future__ import annotations

import glob
import os
import re
import sys

sys.dont_write_bytecode = True
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, 'scripts'))

import webbook  # noqa: E402

BOOK_A = r"""
\part{One}\label{part:one}
\chapter{First}\label{ch:first}
\section{Alpha}\label{alpha}
\paragraph{What is open}
a.
\section{Beta}\label{beta}
\paragraph{The reading}
b.
\paragraph{What is open}
c.
\paragraph{What is open}
d.
\section{Gamma, no label}
\paragraph{What is open}
e.
\paragraph{A unique head}
f.
\chapter{Second}\label{ch:second}
\paragraph{What is open}
g.
"""

# the same book with a repeated heading added in an earlier section and a new section before the later ones
BOOK_B = BOOK_A.replace(r"""\paragraph{What is open}
a.""", r"""\paragraph{What is open}
new.
\paragraph{What is open}
a.""").replace(r"""\section{Beta}\label{beta}""", r"""\section{Inserted}
\paragraph{The reading}
x.
\paragraph{What is open}
y.
\section{Beta}\label{beta}""")

PAPER = r"""
\section{Intro}\label{sec:intro}
\paragraph{What is open.}
a.
\section{Results}
\paragraph{What is open.}
b.
\subsection{Details}
\paragraph{What is open.}
c.
"""


def _after(ids: list[str], first: str) -> list[str]:
    return ids[ids.index(first):]


def test_later_ids_do_not_move() -> None:
    a, b = webbook.heading_ids(BOOK_A), webbook.heading_ids(BOOK_B)
    assert _after(a, 'beta') == _after(b, 'beta'), f'ids after an earlier edit moved:\n  A {_after(a, "beta")}\n  B {_after(b, "beta")}'
    # an alias is kept only while its words are unique in the page: it goes (and the URL check fails) rather than move
    al_a, al_b = webbook.heading_ids(BOOK_A, aliases=True), webbook.heading_ids(BOOK_B, aliases=True)
    assert 'the-reading' in al_a and 'the-reading' not in al_b, (al_a, al_b)
    assert 'a-unique-head' in al_a and 'a-unique-head' in al_b, (al_a, al_b)


def test_scheme() -> None:
    a = webbook.heading_ids(BOOK_A)
    for want in ('part:one', 'ch:first', 'alpha', 'beta', 'ch:second',                       # labels kept
                 'alpha--what-is-open', 'beta--the-reading', 'beta--what-is-open', 'beta--what-is-open-2',
                 'ch:first--gamma-no-label', 'ch:first--gamma-no-label--what-is-open',      # an unlabelled section
                 'ch:first--gamma-no-label--a-unique-head',
                 'ch:second--what-is-open'):                                                # before any section
        assert want in a, f'{want} missing from {a}'
    assert 'a-unique-head' in webbook.heading_ids(BOOK_A, aliases=True)                     # its plain alias
    assert 'what-is-open' not in a and not any(x.startswith('what-is-open-') for x in a), f'a page-wide number: {a}'
    assert len(a) == len(set(a)), f'an id twice: {a}'


def test_paper_sections_scope() -> None:
    a = webbook.heading_ids(PAPER, kind='paper')
    for want in ('sec:intro', 'sec:intro--what-is-open.', 'results', 'results--what-is-open.',
                 'results--details', 'results--what-is-open.-2'):
        assert want in a, f'{want} missing from {a}'


COUNTS_A = r"""
\section{Not reached}\label{app:not-reached}
\subsection*{Meetings: annihilation, pair creation and binding (33)}
a.
\subsection*{Put in (55)}
b.
\paragraph{The atoms (16).}
c.
\section{From $E_8$ to SU(5)}
\subsection*{Orbit SO(16), U(1) and permutation (5)(3)(2)}
d.
"""

COUNTS_B = (
    COUNTS_A
    .replace('(33)', '(34)')
    .replace('(55)', '(61)')
    .replace('(16).', '(19).')
)


def test_counts_do_not_change_ids() -> None:
    a = webbook.heading_ids(COUNTS_A, kind='paper')
    b = webbook.heading_ids(COUNTS_B, kind='paper')
    assert a == b, f'heading counts changed ids:\n  A {a}\n  B {b}'
    for bad in ('-33', '-34', '-55', '-61', '-16', '-19'):
        assert not any(bad in hid for hid in a + b), f'trailing count {bad!r} leaked into ids: {a}'
    for want in (
        'app:not-reached--meetings-annihilation-pair-creation-and-binding',
        'app:not-reached--put-in',
        'app:not-reached--the-atoms.',
        'from-e_8-to-su5',
        'from-e_8-to-su5--orbit-so16-u1-and-permutation-532',
    ):
        assert want in a, f'{want} missing from {a}'
    al_a = webbook.heading_ids(COUNTS_A, kind='paper', aliases=True)
    al_b = webbook.heading_ids(COUNTS_B, kind='paper', aliases=True)
    assert al_a == al_b, f'heading counts changed aliases:\n  A {al_a}\n  B {al_b}'
    assert 'meetings-annihilation-pair-creation-and-binding' in al_a, al_a
    assert 'put-in' in al_a, al_a
    assert 'the-atoms.' in al_a, al_a


def test_a_shared_section_is_a_chapter_of_the_book() -> None:
    """The book takes the article's section 2 as a chapter: its \\section one level up, its \\subsection one level up, and
    no other heading of the book moved. The chapters of the built text are those the source names."""
    raw = open(os.path.join(ROOT, 'paper', 'book.tex'), encoding='utf-8').read()
    tex = webbook.inline_inputs(raw)
    shared = open(os.path.join(ROOT, 'paper', 'article', '2-energy-momentum-mass.tex'), encoding='utf-8').read()
    assert '\\let\\subsection' not in tex, 'a heading redefined for pandoc, which keeps it to the end of the book'
    body = tex[tex.index('\\begin{document}'):]
    main = body[:body.index('\\appendix')] if '\\appendix' in body else body
    named = len(re.findall(r'^\\chapter\{', raw, flags=re.M))
    got = len(re.findall(r'^\\chapter\{', main, flags=re.M))
    assert got <= named + 1, f'{got} chapters in the text, {named} named and one taken from the article'
    for sub in re.findall(r'^\\subsection\{(.*)\}', shared, flags=re.M):
        assert '\\section{' + sub + '}' in main, f'not one level up in the book: {sub}'


def test_alias_targets_exist(require: bool = False) -> tuple[int, int]:
    """an alias whose target id is gone inserts nothing (apply_anchor_aliases finds no match): the retired address then
    dies silently. Each target must be an id of the built page, and the alias must stand there."""
    built = 0
    skipped_aliases = 0
    for page, pairs in webbook.ANCHOR_ALIASES.items():
        path = os.path.join(ROOT, 'site', page + '.html')
        if not os.path.isfile(path):
            skipped_aliases += len(pairs)
            print(f'test_webbook_ids: skip site/{page}.html (not built, {len(pairs)} aliases not checked)')
            continue
        built += 1
        # the book is a page per chapter (site/book/<chapter>.html): the alias stands beside its target on the page that holds it
        texts = [open(path, encoding='utf-8').read()] + [open(f, encoding='utf-8').read() for f in sorted(glob.glob(os.path.join(ROOT, 'site', page, '*.html')))]
        for old_id, target_id in pairs:
            holds = [t for t in texts if f'id="{target_id}"' in t]
            assert holds, f'{page}: alias {old_id!r} points at {target_id!r}, which the page does not have'
            assert any(f'id="{old_id}"' in t for t in holds), f'{page}: alias {old_id!r} missing from the built page'
    assert built or not require, 'no page of ANCHOR_ALIASES is built (run tools/build_site.sh)'
    return built, skipped_aliases


if __name__ == '__main__':
    if '--aliases' in sys.argv:
        built, skipped = test_alias_targets_exist(require=True)
        suffix = f' ({skipped} aliases on unbuilt optional pages skipped)' if skipped else ''
        print(f'test_webbook_ids: {built} pages checked, every anchor alias stands at its target{suffix}.')
        sys.exit(0)
    test_later_ids_do_not_move()
    test_scheme()
    test_paper_sections_scope()
    test_counts_do_not_change_ids()
    test_a_shared_section_is_a_chapter_of_the_book()
    if '--ids' in sys.argv:   # the ids only (tools/build_fast.py: the pages there may be an earlier build's; --aliases follows the build)
        print('test_webbook_ids: the ids checked.')
        sys.exit(0)
    built, skipped = test_alias_targets_exist()
    if built == 0:
        print(f'test_webbook_ids: id checks passed; alias check skipped ({skipped} aliases: site/ pages not built).')
    elif skipped:
        print(f'test_webbook_ids: all built checks passed ({skipped} aliases on unbuilt optional pages skipped).')
    else:
        print('test_webbook_ids: all checks passed.')
