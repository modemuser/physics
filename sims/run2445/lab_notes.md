# Run 2445: cleanup after the balanced link order (and the shake that follows)

Stale since run 2436 (the default link order became 'forward then mirror', length 8): the observer's durations
(spacetime.durations, modem.durations) were written for 't mod 4' (t % 4 in the code): period 60, link share 15.

Cleaned: the link order is a parameter of every duration (the modem's, modem.links). Under the default order the
observer's period is lcm(30, 8) = 120, the machine's year, and each link gets 30 ticks, every tick of the day exactly
once (link 0 gets t = 0, 5 mod 8: all evens and all odds of the day once each). So over a period every root moves its day
sum on every link, c_j = f, and only the steady clock is seen. The 't mod 4' values (60, 15, c_j = 15 (f/30 - (sigma/2)
(-1)^j)) stay as tests with the order named.

Found in the cleanup: nuclei.force.period_product (run 2423) rested on 't mod 4'. Under the default order every
nucleon moves (-3, -3, -3, -3) a year and the product of two periods is -12 f f' = -108 for every pair: the isospin term
900 t3 t3' is gone. The module is pinned to 't mod 4' (ORDER, PERIOD) and a test states the default-order value; which
order the nuclear force is read in is open.

Not changed: machine.plate keeps 't mod 4' (the plate's own order, named in modem.links). modem.e12_tick reads the
machine's W from the modem side.

## The shake (procedure: private now/shake/PROCEDURE.md)

Full suite after the cleanup: 542 passed, 0 failed, 15 skipped, 564 s (suite.txt). The skipped: 14 slow tests and one
that returns skip. All 14 slow tests run with CORE_SLOW=1 (slow_runner.py, slow.txt): all pass after the restructuring
(hydrogen lines from the light kernel 129 s, silver and gold 60 s, the cascade 41 s, the rest under 40 s). Five take
2 to 11 s and are back in the default run (neon, carrier days, observer and focus limits, the entropic gap). The one that
returns skip, machine/test_plate.test_sharing_a_modem, imports the viewer's server module, which is not in this
repository: it can never run here (dead; reported, not removed).

Profiled the eight slowest (cProfile). Structures written in, the slow path kept as each test's check:
- modem.durations.link_map: a window's move on the links is one 4 x 8 integer matrix, c = M a. Over the default
  order's period (the year) M has rank 1, four equal rows, the day vector's: every link reads only the day sum. Over
  't mod 4''s 60 ticks, rank 2. clocks_seen: one matrix product M P_d (20 s to under 1 s).
- modem.modulation.form: a carrier's brightness is one integer quadratic form, |P_d a|^2 = a^T F_d a / 30, F_d =
  30 G P_d, symmetric, ranks 1, 1, 2, 4, adding to 30 G.
- labels.reading cached per root: a root's reading is the root's, not its name's (the renaming test 27 s to 1 s).
- machine.world: the tick as the permutation of the 240 roots (its rings, tick.rings: 23 rings, 15 x 6, 5 x 6, 10 x 4,
  30 x 2, 6 x 2, 3 x 2, 2 x 1) and the bit as a table on them; the matrix stays the rule off the table (proton and
  antiproton 41 s; the whole world module now 22 s). Slip: I first wrote eight rings of thirty; the test caught it.
- per_link through the link map; my shortcut of repeating years was wrong for the 'shifted' order (period 240): the
  check against the fold caught it; dropped.

Not done yet: the spin-isospin Hamiltonian (lithium 7, 47 s; the dials, 22 s) is Wigner's SU(4), whose levels may be
a closed form in Casimirs; the cluster swap builds 4.6 million Root objects (overhead, no structure); the molecules'
FFT and the atoms' tridiagonal solves are honest numerics.
