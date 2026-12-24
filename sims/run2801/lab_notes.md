# Run 2801: which side's code a finding really runs

Tool `tools/machine_use.py`, tests `tools/test_machine_use.py` (written first, seen red, then green). Branch `machine-use`.

## Why

An outside read of the note (20 Dec) said: take E8 and the ticks away, keep the ledger, and almost every headline
number still comes out. That is a statement about the package, so the package can answer it.

## Searched first

- `scripts/registry.py find` for Distler, chiral, mirror, Koide, Schwinger, 137: the records on chirality (CRY-886,
  CRY-641), Koide's wheel (ONE-412), the sum over histories (ONE-509, ONE-487), gravity's coupling (ONE-516).
- Run 2795 (ONE-510) traced which settings a test reads and built the import graph; it did not trace which side's
  functions a test runs. New here relative to ONE-510: the trace is of functions started, test by test, cold.

## Tested

Each test is run in a process of its own with the disk cache off; every function of the package that starts is noted
once (`sys.monitoring`, `PY_START`; module bodies and the tests' own code left out). A file belongs to one part:
machine (`physics/math` but the turn and the units, `physics/machine`), modem (`physics/modem`), observer
(`physics/observer`), shared (settings, data, cache, bus). A test's class is the deepest part it runs.

1. The summary's claims: the 40 lines `% claim: ... | module::test` of `paper/summary.tex` (`claims.json`).
2. The established results reached (44) or reached in part (49), each through the tests that carry its id or a
   record's id, or that its records cite by name (`established.json`, 115 tests).

## Predicted (said before the run)

Run on E8: the multiplets and charges, 3/8, the signature (3,1), the thirty-tick day and its carriers, the 120 lines.
Not on E8: hydrogen, the nuclei, probably gravity.

## Results

The summary's 40 claims: 22 run E8 or the tick, 6 the modem without E8, 12 neither.

- Run neither: Schwarzschild's metric, light bending, the perihelion, Tolman's law, Page's curve, Born's rule, the
  correlation -a.b, Fock's sphere, Dirac's mass shell, the signature (3,1) (two tests), the ledger's count.
- Run the modem only: the modem's rapidity, Einstein's equations from dQ = T dS, 8 pi G, Hawking's temperature, the
  lifetime, hydrogen with the Lamb shift (five modem functions: the hinge, the lens's level speed, a screening).
- Run E8 or the tick: degenerate at nine, four null links, the multiplets, the charges, the fused clocks,
  trinification, 3/8, the sum over histories and its counts, Koide's form, the phase 2/9, the lepton ratios; and
  also hydrogen's levels (the light kernel), hydrogen in NIST's table, the chart's bindings, water.

The established results (93): 32 run E8 or the tick (12 reached, 20 in part), 9 the modem only (5, 4), 20 neither
(15, 5); 29 have no test in the package, their evidence is a run from before it (11, 18); 2 are Lean alone; for 1
nothing was found (H-040).

## Failed predictions and slips

- Gravity: as predicted, its classic tests run neither E8 nor the modem.
- Hydrogen in NIST's table, the chart's bindings and water were predicted "not on E8": they do run it (the tick,
  a root's kind, the modem's screen and read-out). Whether their numbers need it is not decided by this run.
- The signature (3,1) was predicted "on E8" and comes out "neither": its E_n forms are computed in
  `physics/observer/spacetime/__init__.py` (`complement_gram`, `signature`), so the folder rule files E_n's own
  algebra with the observer. The class is right about the folders and wrong about the mathematics for this claim.
- The first table mapped results by ids in test names only (58 of 93); citing by name in the records added three.

## Limits

- 'Runs' is an upper bound on 'needs': a test may start a function of the machine whose value does not move its
  result. The sharp test is to change the machine and see whether the number moves (not done).
- 'Neither' does not see a value made when a module loads and only read by the test.
- 29 results rest on runs from before the package and are not classed.

## Added the same night: the sharp form, a machine that is not ours (`wrong_machines.json`)

The 40 claims' tests under two settings of the process: the nine reflections in the diagram's own order, and E8's
own Coxeter element as the tick. 27 stay green under both; 13 turn red under at least one.

- Stay: all of gravity, the modem's six, Born, the singlet, Fock, Dirac's mass shell, the signature; and of the
  claims that run E8: degenerate at nine, four null links, the charges, the fused clocks, 3/8, Koide's form, the
  events of two, the chart's two fitted numbers.
- Turn red: the sorting into multiplets (both tests), trinification's families, hydrogen's levels from the light
  kernel, the sum over histories and its three counts, the phase 2/9 and the lepton ratios (under E8's own element
  only), the chart's bindings, hydrogen in NIST's table, water.

Failed prediction: 3/8 was expected to turn red; no order of the reflections moves it.

Limit: red is not 'the number moved'. The chart, hydrogen in NIST's table and water stop in the construction of the
screen ('Could not locate five_chi', 'Could not construct integer Pi5 intertwiner'): the package cannot build its
screen on a wrong tick. Whether their numbers would differ on a screen that could be built is not shown.
