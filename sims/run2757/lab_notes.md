# Run 2757: the book reads fast (site work; no physics record)

The owner (16 Dec): the book is one 4.15 MB page, slow to load, jerky to scroll, ten seconds to follow a menu link.
The targets came first (tools/test_book_speed.py, written by the coordinator and seen red: MathJax on the page, no page
per chapter, no content-visibility), then the change in scripts/webbook.py, scripts/webbook.lua and the site's CSS.

## Searched first

`registry.py find webbook mathjax` and `seen.py webbook mathjax` (0 records, 0 lines); `find book page site css`
(121 records, none on the web book's speed: the best hits are physics records that mention a book section).
Nothing earlier on rendering the formulas at build or cutting the book into pages. New relative to everything.

## Predictions (before the change)

1. MathML at build removes the MathJax typesetting of 24 630 formulas: the time to a usable page falls from tens of
   seconds to about the time to parse the HTML (under a second for a chapter on this machine).
2. MathML is wordier than TeX: the whole book grows from 4.15 MB to roughly 2x; cut at its 33 chapters no page passes
   1 MB (the target's budget), the largest about 0.6 to 0.9 MB.
3. Some TeX pandoc's MathML (texmath) does not read; expected a handful of macros, each defined for pandoc.
4. Scroll frames on a chapter page near 16 ms (one display frame); on the old page hundreds of ms.

## Results

Targets (tools/test_book_speed.py): all 3 green; 3 guards added (never loosened): no formula left as raw TeX, every
link into the book lands on the page that holds its anchor, book.html#bell (the address given in correspondence) still
has id="bell".

Built: site/book.html is the contents (292 KB: title, abstract, each part's opening, every chapter and section with
its own id), site/book/<chapter>.html 33 pages (the 4 front chapters, 24 chapters, 2 appendices, the sheets, the
references), site/book/anchors.json (2684 anchors -> page) for the other pages' generators (tools/book_pages.py).

Page weight (bytes): atoms-nuclei 694 033, masses 585 878, gravity 569 734, quantum 509 840, not-reached 509 838,
day 489 497, the-sheets 475 073, tick 446 133, ... smallest the-theories-on-one-map 74 436; all 33 = 8.8 MB.
Whole book as pandoc writes it: 9.99 MB with MathML (prediction 2: about 2x, right), 6.71 MB after dropping the
xmlns attribute and the TeX annotations (the TeX is in paper/ and the PDF).

Browser pane (Chrome 156), machine load average 30 to 170 during the runs:

| | before (one page, MathJax) | after (chapter page, MathML) |
|---|---|---|
| DOMContentLoaded | 2.2 s | 0.07 s (tick), 0.14 s (atoms-nuclei, 917 KB build) |
| load event | 29.4 s | 0.07 s (tick), 0.14 s (atoms-nuclei); contents page 0.04 s |
| formulas drawn | 37.7 s (MathJax done) | at parse (no script) |
| long tasks | 95, 68.7 s in all | 0 (tick), 1 of 102 ms (atoms-nuclei) |
| scripted scroll, 120 frames of 200 px, frame median | 233.5 ms | 8.3 ms |
| frame p95 / max | 792 ms / 1024 ms | 9.2 / 41.5 ms (tick); 9.4 / 100.6 ms (atoms-nuclei) |
| frames over 50 ms | 86 of 119 | 0 (tick), 1 (atoms-nuclei) |

Prediction 1: right (0.07 s against 38 s). Prediction 4: right (8.3 ms median; the pane runs at 120 Hz).
Prediction 3: 336 formulas failed in the first build, from four causes, each fixed by saying the TeX the way texmath
reads it (in scripts/webbook.lua, before pandoc's MathML): `{\rm x}` as `\mathrm{x}` (272), a mark's gray
(`\textcolor`, `\color` inside a formula: kept gray by MathML's mathcolor), a citation inside a formula's `\text`
(taken out of the formula, so citeproc numbers it), `\overline\mathrm{MS}` braced; `\tbinom` as `\binom` (letter and
article). The sheets' TeX (written for MathJax by tools/build_sheets.py) is put through the same pandoc. 0 warnings.

Checked by eye in the pane (screenshots in the run's scratch): pmatrix, fractions, \tfrac, \sqrt, \mathbb{Z}[\varphi],
sub- and superscripts, \mathrm, \operatorname-style names; light and dark.

Other checks: tools/test_collapse.py (CSS sync, static and live browser) green on the book (answers.html is not
built, an earlier gap); tools/test_webbook_ids.py green (its alias check now reads the chapter pages);
tools/check_site_nav.py: no problem on book.html's own links or the 33 chapter pages (11 problems, all pages not rebuilt
since Answers, Laws and Observations joined the menu); tools/check_urls.py: 1 of 9425 broken,
book.html#in-lean-the-steps-of-own-time-the-charge-and-the-colour-clock, a heading the book's text no longer has
(it is missing from the whole page as pandoc makes it today, before any cut: not this run's). Before the anchors were
put at the contents' entries it was 1213.

## Slips

- First split: the side contents' anchors pointed into the page cut short (a slice ended before the `<article` the
  pattern looks ahead to). Caught at once.
- The site's `html { scroll-behavior: smooth }` with content-visibility: a jump to an anchor animated through every
  section in between, laying each out, and landed 4000 px short. Jumps are instant on chapter pages
  (`html:has(section.wbsec)`); the anchor now lands at 0 px.
- Chrome's default math font has no stretchy brackets here (a matrix's parentheses stayed one line high): the formulas
  take Latin Modern Math, STIX Two Math, Cambria Math, then math. A reader with none of them gets small brackets; a
  webfont (Latin Modern Math, about 0.4 MB woff2) would settle it and is not shipped.
- \cos m ran together (MathML gives the function application no space): a thin space after a function's name unless a
  bracket follows.
- A citation in a chapter first went to the references page; each chapter page now keeps the references it cites.

## Limits

- The other papers (note, letter, article, questions, answers, method, how it was made) use the same code: built into
  scratch, 0 formulas left as TeX; the site's copies stay MathJax until the next site build (not touched here).
- The other generators (claims, status, scoreboard, the home page, s/<key>.html, Feynman page) link to the chapter
  page through tools/book_pages.py from their next build; until then their book.html#<key> links land on the contents
  entry of that section.
- Old addresses book.html#<anchor> land on the chapter's entry in the contents (no forwarding); only book.html#bell,
  given in correspondence, opens its section.
