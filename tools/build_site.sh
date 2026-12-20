#!/usr/bin/env bash
# Build the web site into site/, exactly as GitHub Pages serves it. site/ is generated and not tracked.
#
#   tools/build_site.sh              run the generators, then assemble site/
#   tools/build_site.sh --assemble   only copy the assets into an existing site/ (the generators already ran)
#   tools/build_site.sh --fast       the site only, for clicking through: no TeX, no sweep of the cited addresses, the
#                                    pages overwritten in place; the generators run side by side (tools/build_fast.py)
#                                    and each is skipped when nothing it reads has changed (tools/site_memo.py,
#                                    .cache/site/; the web papers keep their pandoc passes in .cache/webbook/).
#                                    The pages are the same as a full build's (tools/test_fast_build.py).
#
# The generators write their pages into site/ themselves:
#   scripts/spine_index.py   docs/SPINE-INDEX.md (tracked, not a page; rebuilt so the indexes match the site)
#   scripts/registry.py map  docs/MAP.md, docs/MAP-old.md, docs/ESTABLISHED.md; site/crystal.html,
#                            site/crystal-old.html, site/one-map.html
#   scripts/webbook.py       site/note.html, letter.html, article.html, article-illustrated.html (the article with the
#                            holodeck's scenes beside it, beats in holodeck/article_beats.json; only with a holodeck/), book.html, questions.html
#                            (needs pandoc)
#   tools/build_visuals.py   site/visuals/index.html (Visuals, one page: machine, modem, spacetime, stages; built by
#                            visuals/modem/build.py from the package, after the pages)
#   tools/claim_pages.py     site/claims/<ID>.html, one page a record
#   tools/build_sheets.py    site/tables/ (cheat sheets and NIST sheet when present)
#   tools/build_status.py    site/status/ (IAEA, NIST, PDG slot, open problems, trends)
#   tools/build_feynman_page.py site/feynman.html (Feynman diagrams drawn from physics.modem.screen.feynman's histories)
#   tools/build_dependence_page.py site/dependence.html (which setting of the ledger reaches which part, from the fuzz run)
#   tools/build_ledger_page.py site/ledger.html (the ledger: every setting of physics.config, a table a kind)
#   tools/hypercube.py       site/hypercube/index.html (the cube of physics as a 4D tesseract)
#   tools/build_site_pages.py site/site.css, index.html, s/<key>.html, redirects, placeholders
#   tools/site_meta.py       last, over every page: description, Open Graph, canonical, icons, skip link, JSON-LD;
#                            site/robots.txt, sitemap.xml, feed.xml, 404.html, favicon.svg, og-image.png
#   tools/check_urls.py      verifies every address and #anchor in registry/urls.json
# This script then copies what the pages link to: the figures, the README,
# and the PDFs if they were built (CI's job papers puts them in paper/).
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT"
if [ -z "${PYTHON:-}" ] && [ -x .venv/bin/python ]; then PYTHON=.venv/bin/python; fi
PYTHON="${PYTHON:-python3}"
SITE=site

ASSEMBLE_ONLY=0
SKIP_URL_CHECK=0
FAST=0   # --fast: the site only, for clicking through: no TeX (the PDFs already built stay), no sweep of the cited addresses
for arg in "$@"; do
  case "$arg" in
    --assemble) ASSEMBLE_ONLY=1 ;;
    --skip-url-check) SKIP_URL_CHECK=1 ;;
    --fast) FAST=1; SKIP_URL_CHECK=1 ;;
    *) echo "usage: tools/build_site.sh [--fast] [--assemble] [--skip-url-check]" >&2; exit 2 ;;
  esac
done

if [ "$ASSEMBLE_ONLY" -eq 0 ]; then
  if [ "$FAST" -eq 0 ]; then rm -rf "$SITE"; fi   # --fast overwrites the pages in place and keeps the PDFs
  mkdir -p "$SITE"
  echo "== the generators"
  "$PYTHON" scripts/spine_index.py
  "$PYTHON" scripts/registry.py map
  if [ "$FAST" -eq 1 ] || [ "${BUILD_NO_TEX:-0}" = 1 ]; then   # BUILD_NO_TEX=1: the full build's pages without its PDFs (tools/test_fast_build.py)
    echo "== the papers: not typeset (--fast or BUILD_NO_TEX=1); the PDFs already built are kept"
  elif command -v tectonic >/dev/null 2>&1; then
    echo "== the papers (tectonic)"
    (cd paper/sheets && for f in sheet-*.tex; do tectonic "$f"; done)
    for lvl in note letter article book questions answers; do
      (cd paper && tectonic "${lvl}.tex")
    done
  else
    echo "WARNING: tectonic not found: the paper PDFs are not built" >&2
  fi
  if [ "$FAST" -eq 1 ] && command -v pandoc >/dev/null 2>&1; then
    # side by side, each generator skipped when nothing it reads has changed (tools/build_fast.py, tools/site_memo.py)
    "$PYTHON" tools/build_fast.py
  else
    if command -v pandoc >/dev/null 2>&1; then
      "$PYTHON" tools/test_webbook_ids.py   # a heading's id depends only on its own section (cited links never move)
      "$PYTHON" scripts/webbook.py
      "$PYTHON" tools/test_webbook_ids.py --aliases   # every retired anchor stands at a target the built page has
    else
      echo "WARNING: pandoc not found: the web papers (note.html, letter.html, ...) are not built" >&2
    fi
    "$PYTHON" tools/claim_pages.py
    if [ "${BUILD_NO_TEX:-0}" = 1 ]; then "$PYTHON" tools/build_sheets.py --no-tex; else "$PYTHON" tools/build_sheets.py; fi
    "$PYTHON" tools/build_status.py
    "$PYTHON" tools/build_feynman_page.py
    "$PYTHON" tools/build_dependence_page.py
    "$PYTHON" tools/build_ledger_page.py
    "$PYTHON" tools/hypercube.py --site "$SITE"
  fi
fi

echo "== the assets"
mkdir -p "$SITE/paper/figures"
if [ -d tools/fonts ]; then
  mkdir -p "$SITE/fonts"
  cp -f tools/fonts/*.woff2 "$SITE/fonts/"
fi
cp -f README.md "$SITE/"
cp -f paper/figures/*.svg "$SITE/paper/figures/"
# The holodeck is parked (16 Dec): its source stays in holodeck/, it is not built and not on the menu.

# The PDFs, if built: tectonic's paper/<level>.pdf (the pages link these), and the download names and their
# listing (paper/Physics-in-Git-*.pdf, paper/index.html), which CI's job papers makes.
shopt -s nullglob
pdfs=(paper/note.pdf paper/letter.pdf paper/article.pdf paper/book.pdf paper/questions.pdf paper/answers.pdf)
for f in "${pdfs[@]}"; do [ -f "$f" ] && cp -f "$f" "$SITE/paper/"; done
# CI's site job has the PDFs under their download names only (the papers job's artifact): the link under each
# page's title is paper/<level>.pdf, so each gets its copy under that name.
for f in note letter article book questions answers; do
  L="$(echo "${f:0:1}" | tr a-z A-Z)${f:1}"
  if [ ! -f "paper/$f.pdf" ] && [ -f "paper/Physics-in-Git-$L.pdf" ]; then
    cp -f "paper/Physics-in-Git-$L.pdf" "$SITE/paper/$f.pdf"
  fi
done
sheet_pdfs=(paper/sheets/sheet-*.pdf)
if [ "${#sheet_pdfs[@]}" -gt 0 ]; then
  mkdir -p "$SITE/tables"
  cp -f "${sheet_pdfs[@]}" "$SITE/tables/"
fi
named=(paper/Physics-in-Git-*.pdf)
if [ "${#named[@]}" -gt 0 ]; then
  cp -f "${named[@]}" "$SITE/paper/"
  [ -f paper/index.html ] && cp -f paper/index.html "$SITE/paper/"
fi
shopt -u nullglob

if [ "$FAST" -eq 1 ]; then
  "$PYTHON" tools/site_memo.py site_pages tools/build_site_pages.py
else
  "$PYTHON" tools/build_site_pages.py
fi
"$PYTHON" tools/build_visuals.py --site "$SITE"
# last: every page's description, preview card, canonical address, icons and skip link; robots.txt, sitemap.xml,
# feed.xml, 404.html (tools/site_meta.py; a page is rewritten only when it changes)
"$PYTHON" tools/site_meta.py --site "$SITE"

if [ "$SKIP_URL_CHECK" -eq 0 ] && [ -f registry/urls.json ]; then
  "$PYTHON" tools/check_urls.py
fi

echo "site/ built: $(find "$SITE" -type f | wc -l | tr -d ' ') files"
