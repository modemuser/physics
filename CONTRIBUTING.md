# Contributing to `physics`

Scientific and formal integrity come first. The same rules hold for people and for automated agents; `AGENTS.md`
gives the vocabulary of the registry and a protocol for reviewing a claim.

A question about a claim goes in an issue, a broader one in the Discussions. For what does not fit either, write to
physics (at) misera (dot) org.

## 1. Search before you compute or prove

Check whether the question has already been tested, proven or ruled out:

    python3 scripts/registry.py find <keywords>
    python3 scripts/seen.py <keywords>

Run both with at least two different sets of keywords. In every report or pull request, say what was found and what is
new relative to which earlier record.

## 2. State predictions before running; report failures plainly

- Every run in `sims/runNNNN/` has a `lab_notes.md`: what was searched first, what is tested, the prediction made
  before running, the results, and any failed predictions, slips or limits of scope.
- Never drop or hide a negative result or a failed prediction.
- No measured value is used inside `src/lean/Physics/` to tune or select anything. Published and measured results are kept in
  `registry/established.json` and in the records that compare with them; `tools/check_forbidden.py` refuses measured
  values in `src/lean/Physics/`.

## 3. Two trees, kept apart by the build

Six Lean libraries in two trees, each a folder of `src/lean/` (the `srcDir` of `lakefile.toml`, so module names start at
the library: `src/lean/Physics/E8/Basic.lean` is `Physics.E8.Basic`): bottom-up (`Physics`, `Reached`) and top-down (`TopDown`).

| Library | Holds now | May import |
|---|---|---|
| `Physics` | bottom-up: derived from $E_8$, its tick, the stack at $E_9$ and the complement at $E_{12}$; every file reaches the trunk `Physics.E8.Basic` | `Physics`, Mathlib |
| `Reached` | bottom-up: named laws, each stated in the file that proves the objects of `Physics` meet it | `Reached`, `Physics`, `Laws`, Mathlib |
| `TopDown` | top-down: an earlier formalisation that puts the target in and checks it on the model | `TopDown`, `Laws`, Mathlib (never `Physics`) |
| `Mixed` | results that use both trees | `Mixed`, `Physics`, `Laws`, `Reached`, `TopDown`, Mathlib |
| `Laws` | empty for now (a placeholder); meant for laws in textbook form, with no object of `Physics` | `Laws`, Mathlib |
| `Contrib` | outside contributions awaiting review (a placeholder) | anything; nothing imports `Contrib` |

Every registry record carries `direction` (`bottom-up`, `top-down` or `mixed`). What a theorem needs and is not
derived is a put-in: never an axiom, always a hypothesis of the theorems that use it, with a record of its own
(`status: put-in`, `origin`, `origin_note`), counted once.

## 4. Quarantine and promotion (`src/lean/Contrib/`)

- A pull request from outside touches only `src/lean/Contrib/`, `registry/contrib/` (see its `README.md`) and its own
  `sims/runNNNN/` folder.
- Passing CI is necessary, not sufficient: a definition chosen knowing the answer cannot be caught by Lean. Promotion
  from `src/lean/Contrib/` into `src/lean/Physics/` or `src/lean/Reached/` is a separate maintainer commit after a hostile review, recorded in the
  registry.
- Never weaken a statement, and never add `sorry`, `admit`, `axiom` or `native_decide` to make a build pass.

## 5. Branches and registry ids

- `main` receives only finished steps (a proof that builds, or a run with lab notes and its record) that pass
  `./tools/check.sh`.
- Lines of work live on branches, one a line, pushed when ready. On a branch, new records use placeholder ids
  (`CRY-NEW-1`, `DRAFT-...`), checked with `python3 scripts/registry.py check --branch`. At the merge, final ids are
  assigned (`python3 scripts/registry.py next <rope>`) and `python3 scripts/registry.py check` must pass.
- The generated Markdown indexes in `docs/` (`MAP.md`, `MAP-old.md`, `ESTABLISHED.md`, `SPINE-INDEX.md`) are
  tracked; rebuild them with `python3 scripts/registry.py map` and `python3 scripts/spine_index.py` before a commit
  that changes their sources. The pages (`one-map.html`, the web papers, `claims/`, ...) are not tracked:
  `tools/build_site.sh` builds them into `site/`, as GitHub Pages serves it, and CI does the same.

## 6. Building

    lake exe cache get            # once: Mathlib, prebuilt
    tools/get-build.sh            # once: our own libraries, prebuilt, from the last release (it also runs the line above)
    lake build                    # the six libraries: minutes after get-build.sh (only what changed), hours without it
    lake build Physics.E8.Basic   # one module and what it imports
    tools/build_site.sh           # every page into site/, as GitHub Pages serves it (needs pandoc for the web papers)

`tools/build_site.sh` runs the generators (`scripts/spine_index.py`, `scripts/registry.py map`, `scripts/spine.py`,
`scripts/webbook.py`, `tools/claim_pages.py`), which write the pages into `site/` and the indexes into `docs/`, then
copies what the pages link to (figures, PDFs if built) and makes `site/index.html`.
`site/` is not tracked. Open `site/note.html` or `site/one-map.html` in a browser.

## 7. Gates before pushing or merging to `main`

    ./tools/check.sh              # everything, with a full Lean build (hours; a large machine)
    ./tools/check.sh --no-build   # everything but the build (seconds), plus a build of the modules you changed

Build one module at a time on a laptop (`lake build <Module>`): the trunk alone takes about 22 minutes and 10.6 GB, and
some modules need up to 16 GB (`tools/heavy_modules.log`). The gates:

1. the Lean build of all six libraries, with no `sorry`, `axiom` or `native_decide` and only `propext`,
   `Classical.choice` and `Quot.sound` in `#print axioms` of every cited theorem (`tools/check_axioms.py --with-lean`);
2. the import rule of the two trees (`tools/check_imports.py`);
3. the registry and the spine's filing (`scripts/registry.py check`, `scripts/spine_index.py --check`);
4. a script for computed records (`tools/check_computations.py`);
5. forbidden words, and no measured values in `src/lean/Physics/` (`tools/check_forbidden.py`; it reads `site/` too when built).

On GitHub, gates 2 to 5 run on every push and pull request; the Lean build runs while the repository is public, or by
hand (see the switch at the top of `.github/workflows/ci.yml`). Report the exact results; never say a check passed
unless it ran after the last edit.

## 8. Credit

Every contribution is credited: in the git history, on the record of the claim it touches, and in the list of
contributors in each paper's acknowledgements. Co-authorship of a later version of a paper is offered, by agreement,
when a contribution carries one of its results (for example a proof that fills a named law, or one that settles an
objection), with each person's part stated in the usual roles (CRediT). Each released version stands as it was
released.

## 9. Commits

Plain messages, no attribution trailers. Cite only files that are in the repository.
