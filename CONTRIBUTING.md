# Contributing to `physics`

Scientific and formal integrity come first. The same rules hold for people and for automated agents; `AGENTS.md`
gives the vocabulary of the registry and a protocol for reviewing a claim.

A question about a claim goes in an issue, a broader one in the Discussions. For what does not fit either, write to
physics (at) misera (dot) org.

## 0. Test-driven physics: the method

Every contribution follows **test-driven physics** (`METHOD.md`), with no exception:

1. **The test list comes first, as the chapter.** Before any physics is written, the published and measured targets of
   the subject are written as tests, each stating its target: the law as a textbook states it, the measured value read
   from its source.
2. **Run them and see them red.** Then the physics is written in the package until they turn green.
3. **A target not reached stays an expected failure** (`physics/tests/targets.py`, `expected_failure(reason)`): the test
   states the target, the mark states why it is not reached. A miss is never rewritten as a passing test that asserts
   the miss. When the target is reached the mark itself fails and is removed. `test_targets` reads every test module and
   refuses a miss written as a pass.
4. **Where no textbook exists, the tests are the textbook:** the targets plus every earlier proof, each checked against
   the package's present objects, never re-implemented to pass. A failing one is a result.

A pull request that adds physics without its target tests first, or that turns a missed target into a passing test, is
not merged.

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

## 3. Python first, Lean after

The physics is built in the Python package `physics` (`src/python/physics/`) first. Lean comes after, for chosen claims.

**A run is a module.** A run adds or changes a module of the package, with its tests, and keeps its own folder small:

    sims/runNNNN/lab_notes.md    searched first, the put-ins, predictions written before the run, results, failed
                                 predictions, slips, limits
    sims/runNNNN/out.txt         what the run printed (small outputs only)
    src/python/physics/<name>.py the structure the run found: small exact functions, each docstring naming its put-ins
                                 and the records it reaches
    src/python/physics/tests/test_<name>.py   each claim an experiment; registered in `run_all.py`

A script in the run folder is the exception: only for what does not fit the package (a scan, a plot, a one-off
comparison). Then say in the lab notes why it stays there.

**Put-ins in Python, as in Lean.** What a module needs and does not derive is named once, in the module's docstring
and in the registry (`status: put-in`), never hidden in a constant. A fit or a measured value may guide a run; it is
never used inside the package to select anything.

**Laws as tests.** Every law is a function of the package and every claim a test that fails if the claim fails; the
whole suite runs in about five minutes (`python3 -m physics.tests.run_all` from `src/python`). A textbook law the code
uses is either *borrowed* (not yet given by the structure) or *found* (a test shows it coming out). A module that uses a
borrowed law declares it, `BORROWED_LAWS = ("law_...",)`, and is listed in that law's `used_by` in
`src/python/physics/config.py`; `test_config` checks the two agree. A borrowed law is promoted to found only by a test.

**One settings file, priced.** Every number the code uses that does not come out of the structure stands in
`src/python/physics/config.py`, with its meaning, its kind (given, put in, reading, numerical, borrowed law, found law),
the functions that use it, and its price: whole number, fraction, algebraic number, or measured real. A measured real
carries the machine's number it is read as and the record where the gap is worked out. A number chosen with the target
in view (a coupling solved from the value it is to give, a scale chosen after a curve met the data) counts as an input,
like a measured value. No literal of physics inside a module: read it from the settings file.

**Names are labels; settings are dials.** The code runs on the structure alone. The names of physics are labels,
typed by level in `src/python/physics/labels.py` (a root, a grain, a nucleus, a reading): a label names an output and
moves none. A dial is a setting that moves an output; `labels.dials()` finds them by nudging each setting and watching
the outputs. Count dials as put-ins, not names. A new output worth naming gets a label there; a new setting must show up
in `dials()` if it moves anything.

**Speed as a probe.** A slow test is a question: a loop that rebuilds the same thing many times usually rebuilds a
structure not yet seen. Build it once, name it, and say what it is.

**A pull request is ready without Lean** when the package is coherent (one name for one thing, no duplicate
definitions), every old test passes, the new tests pass, and the models it touches fit at least as well as on `main`.

**Lean, by choice, afterwards,** for:
1. exact statements a reader cannot check by running code (a cancellation, a count over all cases, a symmetry);
2. the claims the papers rest on;
3. a settled result, read a second time by a prover that counts every case;
4. a named law, made whole when the textbook law is a Lean theorem about the package's objects.
The Python docstring then cites the Lean theorem by name. Lean is not asked of explorations, fits, numerics, or
anything still moving.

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
derived is a put-in: never an axiom, always a hypothesis of the theorems that use it, with a record of its own
(`status: put-in`, `origin`, `origin_note`), counted once.

## 5. Quarantine and promotion (`src/lean/Contrib/`)

- A pull request from outside touches only `src/lean/Contrib/`, `registry/contrib/` (see its `README.md`) and its own
  `sims/runNNNN/` folder.
- Passing CI is necessary, not sufficient: a definition chosen knowing the answer cannot be caught by Lean. Promotion
  from `src/lean/Contrib/` into `src/lean/Physics/` or `src/lean/Reached/` is a separate maintainer commit after a hostile review, recorded in the
  registry.
- Never weaken a statement, and never add `sorry`, `admit`, `axiom` or `native_decide` to make a build pass.

## 6. Branches and registry ids

- `main` receives only finished steps (a proof that builds, or a run with lab notes and its record) that pass
  `./tools/check.sh`.
- Lines of work live on branches, one a line, pushed when ready. On a branch, new records use placeholder ids
  (`CRY-NEW-1`, `DRAFT-...`), checked with `python3 scripts/registry.py check --branch`. At the merge, final ids are
  assigned (`python3 scripts/registry.py next <rope>`) and `python3 scripts/registry.py check` must pass.
- The generated Markdown indexes in `docs/` (`MAP.md`, `MAP-old.md`, `ESTABLISHED.md`, `SPINE-INDEX.md`) are
  tracked; rebuild them with `python3 scripts/registry.py map` and `python3 scripts/spine_index.py` before a commit
  that changes their sources. The pages (`one-map.html`, the web papers, `claims/`, ...) are not tracked:
  `tools/build_site.sh` builds them into `site/`, as GitHub Pages serves it, and CI does the same.

## 7. Building

    tools/get-build.sh            # once: Mathlib prebuilt, and our libraries from the last release if it has them attached
    lake build                    # the six libraries: minutes with our release build (only what changed), hours without it
    lake build Physics.E8.Basic   # one module and what it imports
    tools/build_site.sh           # every page into site/, as GitHub Pages serves it (needs pandoc for the web papers)

`tools/build_site.sh` runs the generators (`scripts/spine_index.py`, `scripts/registry.py map`, `scripts/spine.py`,
`scripts/webbook.py`, `tools/claim_pages.py`), which write the pages into `site/` and the indexes into `docs/`, then
copies what the pages link to (figures, PDFs if built) and makes `site/index.html`.
`site/` is not tracked. Open `site/note.html` or `site/one-map.html` in a browser.

## 8. Gates before pushing or merging to `main`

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

## 9. Credit

Every contribution is credited: in the git history, on the record of the claim it touches, and in the list of
contributors in each paper's acknowledgements. Co-authorship of a later version of a paper is offered, by agreement,
when a contribution carries one of its results (for example a proof that fills a named law, or one that settles an
objection), with each person's part stated in the usual roles (CRediT). Each released version stands as it was
released.

## 10. Commits

Plain messages, no attribution trailers. Cite only files that are in the repository.
