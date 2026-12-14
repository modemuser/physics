# Method

How a claim here is made, checked and shown. Each step below is enforced by code in this repository, not by care
alone; the check that enforces it is named.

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
- **Measured values** come only from five data modules: CODATA 2022 (`physics.codata`), the PDG
  (`particles.measured`), NIST atomic data (`atoms.measured`), the IAEA nuclear tables (`nuclei.measured`), Planck 2018
  (`spacetime.measured`). No measured number is typed anywhere, tests included; `test_config` scans the package for
  typed CODATA values.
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

## Four lengths of text

The same work is written at four lengths, each saying what the shorter one says with more detail: the note, the
letter, the article and the book. Each statement in them points to its Lean theorem or its test.
