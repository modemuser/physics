# Site navigation rules

One structure for the whole site, so menus never shift between pages.

1. **Two levels, never three.** Level 1 is the top bar (`<header class='sitebar'><nav class='sitenav' aria-label='Site'>`), identical on every page. Level 2 is a real second bar (`<div class='subbar'><div class='subbar-in'><p class='subnav'>`) directly under the top bar: the same height, place, and style on every page of a section, with nothing between the two bars; a page's own title and tools come below both. Nothing else is navigation: no third bar, no page-local `<nav>`, no tabs acting as menus.
2. **One table is the source.** `SITE_HOME` and `SITE_SECTIONS` in `tools/site_common.py` hold the ordered sections and each section's ordered pages `(key, label, address)`. The top bar and every second bar are generated from that table and nothing else. **Method** is how the framework is built and checked; **Tools** is how to use it; **About** is who made it and why.
3. **Identical second bar across a section.** Every page in a section shows the same items in the same order, with only the current page marked (`aria-current='page'`). A page-specific action (PDF of this page, download, print) is not navigation: it goes as a small right-aligned action link (`.page-action`) in the page header, never in the second bar.
4. **One section per page; breadcrumbs on item pages.** Every page belongs to one section. A section page is listed in its section line. A book chapter page (`book/<chapter>.html`, including `book/references.html`) is a section page of `Read` under `Book`: it carries `Read`'s second bar (with `Book` marked `aria-current='page'`) and carries no breadcrumb. An item page (one claim, one established target, a secondary index such as PDFs or book sections) is not listed in any line; it shows a breadcrumb (`<p class='breadcrumb'>`), `Section › [Index ›] This page`, where every part except the last is an internal link and the last is plain text. One click always goes up.
5. **Reachable from the homepage.** Every non-redirect page is reachable from `index.html`: a section page listed in a section line or a section index in at most 2 clicks, an item page or book chapter page (`book/<chapter>.html`) in at most 3 clicks (`index.html` → `note.html` → `book.html` → `book/<chapter>.html`). No orphan pages. `tools/check_site_nav.py` crawls from `index.html` and fails on any unreachable or overly deep page.
6. **Consistent labels.** One short noun per page, identical wherever it appears (bar, section line, breadcrumb, homepage, links in text). Bar labels name sections, not pages.
7. **External links.** In the top bar and section lines, only GitHub leaves the site; it sits at the right end of the top bar, beside the theme button. It is visibly external: GitHub mark, label, and `↗`, with classes `repo`, `external`, and `iconlink` and `rel="noopener"`. Every other bar, line, or breadcrumb link is internal. In body text, links to outside sources (papers, PDG, NIST, IAEA) carry `↗` via one CSS rule on `a[href^="http"]` excluding the site's own hosts.
8. **Nothing moves.** The top bar and section line keep fixed height and position; clicking never alters which sections the bar shows or which pages a line shows. Browser back always works (no scripts swapping menus or rewriting history).
9. **Size limits.** At most 7 sections in the top bar (beside Home and GitHub) and at most 9 pages in a section line. Larger sections use an index page (as Claims does).

## Sections

| Bar | Section line |
|---|---|
| `⌂ physics` | homepage (no section line) |
| `Read` | `Note · Letter · Article · Book · Questions · Answers` (`book/<chapter>.html` and `book/references.html` carry this bar under `Book`, with no breadcrumb) |
| `Method` | `Method · Ledger · Proofs · Progress` (Ledger, every setting of the package's ledger in a table a kind, right after the essay that speaks of it, 18 Dec) |
| `Tools` | `Visuals · Tables · Hypercube · Feynman diagrams · Dependence` (Visuals first, 18 Dec; Tools opens Visuals; Dependence, the ledger's settings against the parts of the package from the fuzz run, last, 18 Dec; the three sheets, `One-page table`, `By subject` and `Machine view`, and the PDG sheet are item pages under Tables: `Tools › Tables › <sheet>`; the holodeck is parked: not built, not on the menu) |
| `Status` | `Overview · Laws · Observations · PDG · IAEA · NIST · CODATA · Planck` (the data sets in the overview's order, `site_common.DATASETS`) |
| `Claims` | index page (claim pages carry `Claims › <ID>`) |
| `About` | `how-it-was-made.html` (no section line) |
| `GitHub ↗` | external link to the repository (at the right end of the top bar, beside the theme button) |
