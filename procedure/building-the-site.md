# Building the site

Two builds, one for clicking through and one for a release. Both write the same pages into `site/`.

## The fast loop: `tools/build_site.sh --fast`

For looking at a change in the browser. It builds the pages only:

- no TeX: the PDFs are not typeset; the ones built before stay in `site/`;
- no sweep of the cited addresses (`tools/check_urls.py` goes out to the network);
- `site/` is not emptied first: the pages are overwritten in place;
- the generators run side by side (`tools/build_fast.py`, four at a time, `SITE_JOBS`);
- a generator runs only when something it reads has changed (`tools/site_memo.py`): it is watched while it runs, and
  what it opened, listed, imported and asked git is kept in `.cache/site/` with what it wrote; next time, if all of
  that is the same, its pages are put back from there instead;
- each pandoc pass of the web papers is kept in `.cache/webbook/` under a hash of everything it reads.

What it takes (16 Dec; the machine busy, load average about 9):

| change | `--fast` |
|---|---|
| nothing | 16 s |
| one book section | 22 to 24 s |
| one record | 26 s |
| no `.cache/` at all | 27 to 30 s |

The full build took 290 s at load 15 before (158 s at load 20 for the same steps). The targets, on an idle machine:
under 30 s after one edit, under 90 s cold (`tools/test_fast_build.py section`, `... cold`).

`.cache/` is not tracked and can be deleted at any time: the next build is then a cold one. `SITE_MEMO=0` runs every
generator; `WEBBOOK_NO_CACHE=1` runs every pandoc pass.

## Before a release: `tools/build_site.sh`

The full build: `site/` emptied, the papers and the sheets typeset with tectonic, every generator run one after the
other with no cache, and the cited addresses swept. CI builds the site this way.

## The guard

`python tools/test_fast_build.py guard` builds the site the full way (without the PDFs, `BUILD_NO_TEX=1`), then the
fast way from an empty `site/`, and compares every file. They must be the same: the fast build changes how the pages
are made, never what they contain. Run it after a change to a generator, to `tools/site_memo.py` or to
`tools/build_fast.py` (about four minutes).

A generator added to the site goes into both builds: `tools/build_site.sh` (the full build) and the lanes of
`tools/build_fast.py`. In the lanes it runs through `tools/site_memo.py` unless it runs commands other than git (then
it is run every time, and says so).
