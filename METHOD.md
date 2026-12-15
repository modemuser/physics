# Method

How a claim here is made, checked and shown. Each step below is enforced by code in this repository, not by care
alone; the check that enforces it is named.

## Test-driven physics

The method has a name: **test-driven physics**. Every result here is made in this order, by people and by agents alike.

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

## One structure, counted

We start from whole numbers and the reflections of one root system. The machine is E8 and its reflections: a tick is
one turn of the nine reflections of affine E8, thirty ticks are a day. Above it, the storeys E9 (the modem, where what
is counted becomes what is measured) and E12 (spacetime, signature (3, 1)). Every number the code uses is either
counted on this structure (roots, orders, Coxeter numbers, the shares of a root's two sides), or put in and priced, or
measured and read from a source. Nothing else.

## A law is a test

The physics is a Python package, `physics`. A result is a function in the package and a test that checks it; the claim
names its test, and the test names the claim. "Computed" means: this test passes on this commit.

- Exact statements go to Lean 4. A named law (Newton, Schwarzschild, Dirac, Born, Bell, ...) counts as reached when the
  law as a textbook states it is a Lean theorem about the structure's own objects; its own free constants (a mass, a
  charge) do not count against it. (`lake build`, the axiom check: only `propext`, `Classical.choice`, `Quot.sound`.)
- Numerical statements stay in Python with their tolerance written in the test.

## What goes in is counted once

- **Put-ins.** Every number the structure does not yet give is one named setting in `physics/config.py`, with its kind
  (put in, interpretation, numerics, borrowed law, found law) and a price (whole, rational, real). Modules read it by
  name. A module that calls something put in without reading the ledger fails `test_config`.
- **Measured values** come only from the data modules in `physics.data`, each named by its source: CODATA 2022
  (`data.codata`, and its measured transitions in `data.codata_transitions`), the PDG (`data.pdg`), NIST atomic data
  (`data.nist`), the IAEA nuclear tables (`data.iaea`), Planck 2018 (`data.planck`), the GWTC-1 gravitational-wave
  remnants (`data.gwtc`) and Gravity Probe B (`data.gpb`). No measured number is typed anywhere, tests included;
  `test_config` scans the package for typed CODATA values.
- **Numbers.** A number appears only as the output of a law, at the storey that first builds it, or where it meets a
  measurement. `test_numbers` counts bare numbers in every module and fails if any module gains one.
- **Sides.** Code on the machine's side may not read the observer's side (`test_sides`): the measured world cannot leak
  into what is counted.

## Every comparison, kept

Each measured table has one list of comparisons, read by both the tests and this site: the PDG list
(`particles/pdg_views.py`), the atoms against NIST, the nuclear chart against the IAEA. A comparison that misses stays
on the list, with its size; nothing is dropped for missing. Quantities with no route yet are listed with the reason.

Published results we aim at are listed before they are tried (the established results), and each carries a state:
filled, in part, different (the structure gives a definite other answer), broken (no route as it stands), hollow (not
yet tried), and for no-go theorems escaped, evaded or not evaded.

## Exploring and claiming

A guess, a fit or a near match may guide where to look; it is called a guide and is never shown as a result. A count
match without a law behind it is reported with the chance of finding it by search (e.g. m_p/m_e = 6π⁵: a hit with 1.7
per cent chance in the alphabet searched, kept off the comparison lists). A result goes on the map only when it is
forced and has had a second, hostile read; reads are done in batches and their retractions are recorded.

## Records and addresses

Every result is one record with a permanent address (`/claims/<ID>.html`): what is claimed, how (Lean, computed, by
hand), what it rests on, what is still open, and the runs behind it (`sims/runNNNN/lab_notes.md`: what was searched
first, what was predicted before running, what came out, slips). Open items are issues. Withdrawn records stay,
marked withdrawn.


## The method as code

The method is half of what this work finds, so it is kept as code beside the physics. Its firm rules are data in
`procedure/rules.toml`: each rule has a one-line statement and says what holds it. Most are
held by a check, a test of the package or a step of `tools/check.sh`, and a check, once written, holds even when
memory does not. A rule no code can hold yet is marked discipline, with the reason, until a check exists. The steps
that were easiest to forget are tools: `tools/commit.py` makes a commit without a signature and runs the watch on the
targets after a change to the package; `tools/brief.py` writes a brief that opens with the method's four lines and
carries the search of the records it ran first. `test_procedure` checks the list, the tools and the lab notes of every
run (`procedure/README.md`).

## The code: a generator with the world as its test suite

The method and the code grew together, and the code is now where the physics lives. The package `physics`
(`src/python/physics`) generates everything: the numbers in the papers, the cheat sheets, the tables on this site. The
measured world enters as tests: CODATA, the PDG, NIST and the IAEA tables are read by data modules, and a law holds
where its test against them passes. Changing a setting in config and rerunning the tests shows at once which laws
still hold and which break.

**The package, by the sides of the modem.** `physics/sides.py` says which side each module stands on and what it may
read; `test_sides` enforces it.

| Side | Modules | What it holds |
|---|---|---|
| math | `e8`, `alphabet`, `units` | the diagrams, roots and lattices; the shares; the four axes and the constants as roots. Reads nothing of physics |
| machine | `machine`, `particles` | E8 and its tick; the names of its roots (one set of particle labels) |
| modem | `modem`, `stack` | E9: modulation and demodulation, the projection, the stack of frames |
| spacetime | `spacetime` | the complement of E8 at E12, signature (3, 1) |
| observer | `observer` | sees the modem's screen only |
| universe | `universe` | holds a machine, its modem and its observers; the step loop |
| application | `atoms`, `nuclei`, `molecules`, `light`, `quantum`, `thermo`, ... | physics computed on top; may read any side, no side reads it |

`config` (the settings and their prices) and `bus` (the frames that cross between the sides) belong to every side.

**The world as data.** `physics/data/`: `codata.py`, `codata_transitions.py`, `pdg.py`, `nist.py`, `iaea.py`,
`planck.py`, `gwtc.py`, `gpb.py`, one module a source; the tables themselves and the scripts that fetched them are in
`registry/data/`.

**Laws as tests.** `physics/tests/` mirrors the package. `tests/laws/` holds the named laws and the established results
as tests, one per result, each docstring carrying the result's source and statement; what is not yet tested is listed
with its reason in `tests/NOT_TESTED.md`. The comparison lists (`particles/pdg_views.py` and its siblings) are read by
both the tests and this site, so a number on a page is the number a test checked.

**Proofs.** Lean 4 in `src/lean/`: `Physics` (the structure's own objects), `Reached` (named laws, each stated where
the objects of `Physics` meet it), `Laws` (textbook statements as targets), `Mixed`, and `Contrib` (outside
contributions awaiting review).

**The record.** `registry/` holds one record per result (`results/*.jsonl`), the established results
(`established.json`) and the book's sections (`headlines.json`); `sims/runNNNN/lab_notes.md` says for each run what was
searched, predicted and found. `sheets/` holds the generated cheat sheets, `tools/` the site and the checks.

**Where to start reading.** `physics/machine_sheet.py` builds the storeys E0 to E16 concept by concept, each from the
functions that compute it; `physics/universe.py` runs a world end to end; `physics/tests/laws/test_established.py`
is the list of what is claimed against the literature.

Run one module's tests:

```
cd src/python && python -m physics.tests.particles.test_pdg_views
```

## Four lengths of text

The same work is written at four lengths, each saying what the shorter one says with more detail: the note, the
letter, the article and the book. Each statement in them points to its Lean theorem or its test.
