# Contributing to `physics`

The method is **physics in Git**, with **test-driven physics** as its first tool, and it holds for people and for automated agents alike. It is set out in one
place, [`METHOD.md`](METHOD.md) (generated from `procedure/rules.toml`), with the checks that hold each principle; this
file says only how the work is organised: how to set up, which commands to run, where things go and how a change lands. [`AGENTS.md`](AGENTS.md) gives the
registry's vocabulary and a protocol for reviewing a claim.

A question about a claim goes in an issue, a broader one in the Discussions. For what does not fit either, write to
physics (at) misera (dot) org.

## 1. Set up

    git clone https://github.com/modemuser/physics && cd physics
    pip install -r requirements.txt          # the package physics and what it needs (Python 3.10 or later)
    tools/install_hooks.sh                   # the repository's git hooks
    tools/get-build.sh                       # only for Lean: Mathlib prebuilt, and our last release's build if attached

## 2. The commands

    python3 scripts/registry.py find <words>       # search the records, twice with different words, before a run
    python3 scripts/seen.py <words>                # search Lean headers, notes and lab notes
    python3 tools/claim.py <ID>                    # one record: its tests, its Lean, its runs
    python3 tools/procedure.py --short             # the method's principles, one line each
    python3 tools/touched_tests.py                 # the test modules a change touches
    cd src/python && python -m physics.tests.<module>   # one module's tests
    cd src/python && python -m physics.tests.run_all    # the whole suite (several minutes)
    python3 tools/commit.py "message" paths...     # a commit (section 10)

## 3. What a run adds

A run adds or changes a module of the package, with its tests, and keeps its own folder small:

    sims/runNNNN/lab_notes.md    the sections searched first, predictions, results, slips (tools/procedure.py --lab-notes)
    sims/runNNNN/out.txt         what the run printed (small outputs only)
    src/python/physics/<name>.py the structure the run found, each docstring naming its put-ins and the records it reaches
    src/python/physics/tests/test_<name>.py   its targets and guards; registered in physics/tests/run_all.py
    registry/results/<rope>.jsonl one record a claim (schema in registry/README.md)

Check that a run's number is free before creating its folder. The physics goes into the package with its tests; the
run folder keeps the notes and small outputs only, and a script stays there only when its notes say why. A target not
reached is marked with `expected_failure(reason)` from `physics/tests/targets.py`.

**The package, by its sides.** `physics/sides.py` says which side each module stands on, by its top folder, and what it
may read (`test_sides` enforces it): `physics/math` (E8, its lattices and counts; reads nothing of physics),
`physics/machine` (what ticks; names nothing), `physics/modem` (E9: modulation, demodulation, projection, the screen,
the stack), and `physics/observer` (the dictionary of names, space-time at E12, the universe, and the applications:
atoms, nuclei, light, quantum, ...). `config` and `bus` belong to every side. Measured values come from
`physics/data/`, one module a source (`codata.py`, `pdg.py`, `nist.py`, `iaea.py`, `planck.py`, `gwtc.py`, `gpb.py`);
the tables and the scripts that fetched them are in `registry/data/`. `physics/tests/` mirrors the package;
`tests/laws/` holds the named laws as tests, and what is not yet tested is listed in `tests/NOT_TESTED.md`. To start
reading: `physics/observer/sheets/machine_sheet.py` (the storeys concept by concept), `physics/observer/universe.py`
(a universe end to end), `physics/tests/laws/test_established.py` (what is claimed against the literature).

**The settings file.** `src/python/physics/config.py` holds every setting with its meaning, its kind (given, put in, ansatz,
reading, numerical, borrowed law, found law), the functions that use it and its price (whole number, fraction,
algebraic number, measured real). A module that uses a borrowed law declares it, `BORROWED_LAWS = ("law_...",)`, and
is listed in that law's `used_by`; `test_config` checks that the two agree, and a borrowed law becomes found only by a
test. Which setting moves which output is read off the traced read graph (`tools/read_graph.py`) and the ledger's fuzz
table (`tools/fuzz_ledger.py`), in `sims/run2795`.

**Lean, by choice, afterwards,** for exact statements a reader cannot check by running code, for the claims the papers
rest on, for a settled result read a second time, and for a named law made whole. The Python docstring then cites the
Lean theorem by name. Every Lean file has a header saying what is shown and what is NOT shown, and a `Rests on:` line;
never `sorry`, `admit`, `axiom` or `native_decide`.

## 4. Two trees, kept apart by the build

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
derived is a hypothesis of the theorems that use it, with a record of its own (`status: put-in`, `origin`,
`origin_note`), counted once. No measured value is used inside `src/lean/Physics/`; `tools/check_forbidden.py` refuses
them there.

## 5. Quarantine and promotion (`src/lean/Contrib/`)

- A pull request from outside touches only `src/lean/Contrib/`, `registry/contrib/` (see its `README.md`) and its own
  `sims/runNNNN/` folder.
- Passing CI is necessary, not sufficient: a definition chosen knowing the answer cannot be caught by Lean. Promotion
  from `src/lean/Contrib/` into `src/lean/Physics/` or `src/lean/Reached/` is a separate maintainer commit after a
  hostile review, recorded in the registry.
- Never weaken a statement to make a build pass.

## 6. Branches and registry ids

- Lines of work live on branches, one a line. On a branch, new records use placeholder ids (`ONE-NEW-1`, `DRAFT-...`),
  checked with `python3 scripts/registry.py check --branch`. At the merge, final ids are assigned
  in the ONE series, `ONE-001`, `ONE-002`, ... with no gap (`python3 scripts/registry.py next <rope>` prints the next);
  the series before it, `CRY-nnn` and the others, keep their ids, and `registry/one-ids.json` keeps the placeholder
  each of the first ONE ids was written under and `python3 scripts/registry.py check` must pass.
- Before a merge into `main`, the registry's open records (leads, questions, debts, open results) are read against
  the package as it stands. A record is settled only when a later record and a passing test, or a Lean theorem, carry
  the answer; one answered in part keeps its status and its open text is rewritten to what is still open; one that
  cannot be decided stays open. The issues follow the registry after the merge, so this is what closes an answered
  issue. An issue is never closed silently: the sync first writes one comment naming what settled it (the record's
  `settled_by`), then closes it. A rewritten text gets no comment; the issue's edit history keeps the earlier versions.
- The generated Markdown indexes in `docs/` (`MAP.md`, `MAP-old.md`, `ESTABLISHED.md`, `SPINE-INDEX.md`) are
  tracked; rebuild them with `python3 scripts/registry.py map` and `python3 scripts/spine_index.py` before a commit
  that changes their sources. `METHOD.md` is tracked and generated too: after a change to `procedure/rules.toml`, run
  `python3 tools/procedure.py --method`. The pages (`progress.html`, the web papers, `claims/`, ...) are not tracked.

## 7. Building

    tools/get-build.sh            # once: Mathlib prebuilt, and our libraries from the last release if it has them attached
    lake build                    # the six libraries: minutes with our release build (only what changed), hours without it
    lake build Physics.E8.Basic   # one module and what it imports
    tools/build_site.sh           # every page into site/, as GitHub Pages serves it (needs pandoc for the web papers)
    tools/build_site.sh --fast    # the pages only, in seconds after a change (no TeX; procedure/building-the-site.md)

Build one module at a time on a laptop (`lake build <Module>`): the trunk alone takes about 22 minutes and 10.6 GB, and
some modules need up to 16 GB (`tools/heavy_modules.log`; `tools/claim.py` flags the heavy modules a claim depends on).
`tools/build_site.sh` runs the generators (`scripts/spine_index.py`, `scripts/registry.py map`, `scripts/webbook.py`,
`tools/claim_pages.py`), which write the pages into `site/` and the indexes into `docs/`. `site/` is not tracked; open
`site/note.html` or `site/progress.html` in a browser. The site's menus, section lines and each page's place change only
through the one table in `docs/SITE-NAV.md` and its check (`tools/check_site_nav.py`); every page has a light and a
dark theme.

## 8. Gates before a pull request

    ./tools/check.sh              # everything, with a full Lean build (hours; a large machine)
    ./tools/check.sh --no-build   # everything but the build (seconds), plus a build of the modules you changed

The gates:

1. the Lean build of all six libraries, with no `sorry`, `axiom` or `native_decide` and only `propext`,
   `Classical.choice` and `Quot.sound` in `#print axioms` of every cited theorem (`tools/check_axioms.py --with-lean`);
2. the import rule of the two trees (`tools/check_imports.py`);
3. the registry and the sections' filing (`scripts/registry.py check`, `scripts/spine_index.py --check`);
4. a script for computed records (`tools/check_computations.py`);
5. forbidden words, and no measured values in `src/lean/Physics/` (`tools/check_forbidden.py`; it reads `site/` too
   when built).

On GitHub, gates 2 to 5 run on every push and pull request; the Lean build runs while the repository is public, or by
hand (see the switch at the top of `.github/workflows/ci.yml`). Report the exact results; a check counts as passed only
when it ran after the last edit.

## 9. Credit

Every contribution is credited: in the git history, on the record of the claim it touches, and in the list of
contributors in each paper's acknowledgements. Co-authorship of a later version of a paper is offered, by agreement,
when a contribution carries one of its results (for example a proof that fills a named law, or one that settles an
objection), with each person's part stated in the usual roles (CRediT). Each released version stands as it was
released.

## 10. How a change lands

A change runs the tests it touches (`python3 tools/touched_tests.py` lists them; the whole suite only when asked), and
after a change to the package `tools/targets_watch.py` runs every expected failure, so that a target the change
reached is seen at once. Commits are made with `tools/commit.py`, which takes the author from `CITATION.cff`, checks a
run's lab notes and runs the targets watch; messages are plain and cite only files in the repository. Work reaches
`main` only by a reviewed pull request.
