# Run 2721: one arrow: the beginning and the wall

Test-driven physics: the targets come first as tests (tests/machine/test_one_arrow.py), seen red, then the physics in the
package (machine.plate, additive at its end). No scripts here; the tests are the run.

## Searched first

The coordinator's search (brief, two sets of words, registry.py find and seen.py):

- `second law horizon`: WAL-009 (proven: the laws of heat off the steady counts), WAL-010 (open: which entropy has a
  second law in time; the dynamic paper's rule breaks "a mark is not undone" where the field goes flat), BOT-146 (open:
  the machine's stream at a place forgets in the mean), BOT-243, WAL-091; HL-87 (what is conserved and what never
  returns: the tick of order thirty, E9 never returns, a rising count). WAL-083 (proven), WAL-200 (open: the
  generalised second law), BOT-091 / P4 (adopted: the wall only adds).
- `baryon asymmetry Sakharov`: CRY-138 (open, old map: Sakharov necessity on a Boltzmann ODE, the sphaleron 28/79, a
  w_0 CP Nelson-Barr leptogenesis: a top-down target specification, demoted on 30 Nov), CRY-357 (open: eta_B and
  Omega_DM/Omega_b as dimensionless targets), CRY-150 (proven: the 16/-16 mirror in E8).
- Mine, in the package: run 2719 (CRY-NEW-513, tests/machine/test_arrow.py, read whole): BothWaysPlate ('pass_both',
  'fuse_both') keeps Theta, CP and CPT exactly; no W(E8) rule breaks CP; the plate's arrow lives only in one-way fusion
  and in passing's order of reading. Run 2718 (CRY-NEW-512, test_cpt.py). The modem's marks (modem.modem.Modem.marks,
  run 2417): written only by Observer.look, a list that only grows; Universe.run refuses to run back past a mark;
  tests/test_universe.py::test_a_mark_is_only_added_and_the_universe_will_not_run_back_past_it. The dark sphere's
  evaporation (spacetime.evaporation, runs 2606, 2710): S_BH = A/4 from the first law, the radiation's entropy 4/3 of
  the sphere's loss (test_evaporation::test_zurek_...). The plate's own meeting count nmeet is signed by the direction
  (_sgn): it is undone by a run back, not a wall.

What is new relative to them: run 2719 asked which rules keep CPT; here, with those CPT-whole rules, where the arrow
comes from instead (the start), whether the wall's count adds whichever way the machine runs, and eta_B as a target.

## The setting

    one tick:  S = M H (plate.BothWaysPlate, meets 'pass_both' and 'fuse_both': Theta S^-1 Theta^-1 = S exactly, 2719)
    start S0:  the source, all 240 roots of E8 on one pixel (plate.add_source), the centre (32, 32) of a 64 x 64 plate
    coarse-grained counts (stated before computing), over the chronons shown (on):
        K(t) = the number of occupied pixels
        H(t) = - sum_x (n_x/N) ln(n_x/N),   n_x the chronons shown on pixel x, N = sum n_x   (Shannon, nats)
    K(0) = 1, H(0) = 0: the lowest the counts can be.
    Backwards from the start: unstep^n S0 (the rules run back), which by 2719 equals Theta^-1 step^n Theta S0.

    B(t) = baryon number of the shown chronons, each named by its root in the tick-0 frame
           (particles.invariants.baryon: a third a quark, minus a third an antiquark)
    eta_B (target) = n_b/n_gamma = omega_b (3 H100^2/(8 pi G m_p)) / ((2 zeta(3)/pi^2)(k T0/(hbar c))^3),
           omega_b = Omega_b h^2 from Planck 2018 VI Table 2 (TT,TE,EE+lowE+lensing+BAO), T0 from Fixsen 2009
           (physics.data.planck), G, m_p, k, hbar, c from CODATA (physics.data.codata); H100 = 100 km/s/Mpc (the
           definition of h). The coefficient is computed, not typed.

## Predictions (by hand, written before any computation of this run)

Part 1, the arrow from the beginning.
1. K(t) > 1 and H(t) > 0 for every t != 0 in [-30, 30], for both rules: the start is the strict minimum. At t = +-1
   the 240 roots hop by g in {-2..2} along one link: five pixels.
2. Exactly symmetric: K(-t) = K(t) and H(-t) = H(t) for every t in [0, 30], both rules. Reason: Theta S0 is the
   source again (c = 0 reversed is 0; the 240 roots permuted by c0; the pixel moved by the plate map), the plate is
   periodic and the rules treat the chronons alike, so step^n Theta S0 has the counts of step^n S0, and unstep^n S0 =
   Theta^-1 step^n Theta S0 has them too.
3. The mean of K over t = 1..30 (and over t = -1..-30) is well above 1; K(30) between 40 and 200 (of 240).
4. Loschmidt: Theta step^n Theta (step^n S0) = S0 exactly (what the plate shows, the stack of fusions included), and
   K falls back to 1 along that run: the rules allow the fall; only the start's state sets the rise.
5. From a high start (240 chronons at random on the 64 x 64 plate, K(0) near 233), no arrow: |K(t) - K(0)| <= 5 per cent
   of K(0) for every t in [-30, 30].

Part 2, the wall.
6. The modem's mark count only adds under every rule that writes to it (Observer.look) with the machine stepped
   forward and the machine stepped back (Places.unstep), for every meeting rule of machine.world: a list that is only
   appended to. A look made while the machine runs back, at a meeting still in the machine's record and not yet marked,
   writes a mark: the wall adds whichever way the machine runs.
7. Bekenstein's generalised second law on the package's evaporation: S_BH(M(t)) + S_rad(t) never decreases, since the
   radiation carries 4/3 of the sphere's loss (test_zurek): dS_total = (4/3 - 1)|dS_BH| = |dS_BH|/3 > 0. Hawking's
   classical area theorem is broken by the evaporation (A falls), as in nature.
8. The package has no count that is the horizon's area and is written by marks: the target "the wall's count is the
   horizon's area" stays an expected failure (WAL-200 open).

Part 3, Sakharov.
9. From the source at the centre (CP S0 = S0 up to the chronons' labels: C negates the 240 roots, a permutation of them;
   P keeps the centre pixel of an even plate), B(t) = 0 exactly at every tick, forward and back where the rule runs back,
   for every rule (True, 'pass', 'fuse', 'light', 'pass_both', 'fuse_both'): CP exact and a CP-even start leave no
   excess.
10. Baryon number alone is broken by the meetings (B is not linear in the roots, particles.invariants): on a gas B
    changes under the turning meeting (a quark meeting a lepton, (a, b) -> (-b, -a), turns B = 1/3 into -1/3).
11. C alone is broken by the hop (g(-a) = -g(a): C reverses every move unless P comes with it), CP kept (2718, 2719).
12. eta_B (target) = 6.13e-10 +- 0.04e-10 (2.734e-8 x 0.02242); the plate gives eta_B = 0 by construction: an
    expected failure.

## Results

All in tests/machine/test_one_arrow.py (11 ok, 4 expected failures, about 1.5 s). Package: machine.plate, additive at
its end: occupied_pixels, occupation_entropy, baryon_number, lights, baryon_to_photon. No Setting added or read.
Red first: five tests failed at import of the missing functions before the package code was written.

Part 1, the beginning (both rules):

    t        1   2   3   4   5   ...  16  ...  30   |  60  120  180
    K pass   5   7  21  33  33        67        33   |  21   21   23
    K fuse   5   7  21  33  33        61        19   |   9    9    9
    K free                            59             |   5    5    5      (w^60 = 1, each class moved by its drift)
    K turn                            69             |  19   26   31  29  51  59  (six periods)
    H(t) for t = 1, 5, 10, 20, 30:  pass 1.063 3.265 3.221 3.103 2.721;  fuse 1.063 3.265 3.159 3.040 2.481

- Past hypothesis (Boltzmann, Penrose): K(t) > 1 and H(t) > 0 at every t != 0 in [-30, 30]; the start is the strict
  minimum, both ways. Reached.
- Symmetry: K(-t) = K(t) at every t; H(-t) = H(t) for 'pass_both'; for 'fuse_both' H(-8) - H(8) = 0.0137 nats. A tick's
  state sits on its boundary meeting: the run forward reads it after the meeting, unstep before (238 shown forward,
  240 back: a fusion at tick 8). With the meeting applied, M unstep^t S0, the counts equal those of step^t S0 and of
  step^t Theta S0 exactly (Theta = Theta_0 M, run 2719).
- Loschmidt: Theta step^30 Theta (step^30 S0) = S0 exactly; K falls from its grown value back to 1. Reached.
- High start (240 at random, K(0) = 232): K stays in [225, 239] (pass), [226, 239] (fuse) over [-30, 30]: no arrow.
- Recurrence (Poincare, Zermelo): the free hop returns exactly every sixty ticks, K(60k) = 5. Reached.
- Approach to equilibrium (Boltzmann's H theorem): at whole periods K stays at 21 to 23 ('pass_both') and 9 ('fuse_both')
  against 232: expected failure. From the source the meetings are rare (14 passes, 2 fusions in a day, 0 splits).
  The turning meeting (also run back exactly by Theta, 2718) does scramble the return: 19 -> 59 over six periods.
  So the arrow from the beginning lives within a period of sixty on the CPT-whole rules.

Part 2, the wall:
- The modem's mark count (Modem.marks; the one writer is Observer.look) never decreases with the machine run back
  (Places.unstep, the universe itself refuses) and forward again, for annihilate, fuse, reflect and recoil; a look while
  the machine runs back writes marks (2, one per observer): the wall adds whichever way the machine runs. Reached on the
  modem (Hawking 1971 in the wall's form, P4).
- Generalised second law (Bekenstein 1974) on spacetime.evaporation: S_BH + S_rad rises along M(t) (dS = |dS_BH|/3),
  the area falls (the classical area theorem broken by the evaporation, as in nature). Reached.
- No count is both a horizon's area and written by marks: expected failure (WAL-200).

Part 3, Sakharov:
- Target: eta_B = 2.734e-8 x 0.02242 = (6.130 +- 0.038) x 10^-10 (Planck 2018 VI, Table 2, TT,TE,EE+lowE+lensing+BAO;
  T0 = 2.72548 K, Fixsen 2009; CODATA G, m_p, k, hbar, c; zeta(3) from scipy).
- From the CP-even source B = 0 at every tick, forward and back, for all six rules: eta_B = 0. Expected failure.
- B broken on a gas by turning, 'pass', 'pass_both'; kept by 'fuse', 'fuse_both', 'light'. C alone broken by the hop,
  CP kept. Of Sakharov's three: B violation yes, departure from equilibrium yes (one-way fusion; the start), CP no.

Predictions: 1 HELD; 2 HELD for 'pass_both', FAILED for 'fuse_both' (H at t = 8; kept as an expected failure in its
test); 3 mean HELD, K(30) in [40, 200] FAILED (33, 19: the refocusing toward sixty was not foreseen); 4 HELD; 5 HELD;
6 HELD; 7 HELD; 8 HELD; 9 HELD; 10 HELD (both passings break B too, not predicted); 11 HELD; 12 HELD.

What is new relative to CRY-138 (old map, open): that record is a top-down specification (a Boltzmann equation with
the three conditions as switches, the sphaleron 28/79, a w_0 CP leptogenesis), no machine run. Here the machine is run
from a CP-even start and makes no excess; the missing condition is named: CP. Places a CP-odd rule could come from:
the plate's one table that tells alpha from -alpha (plate._SIGN, light's hidden root) and the shared i (CRY-857).

Record: CRY-NEW-515 (514 left to the other agent's run 2720), section reversing-the-turn, also cosmology-targets.

## Slips

1. The conversion coefficient of the target (2.734e-8) was computed in the scratchpad before the predictions were
   written (it is the target's, not the plate's), and prediction 12 quotes it.
2. A first draft of the tests typed the textbook's 273.9 and bounds round 6.1e-10 (rule 3); removed before any run of
   the module: the target is read only from the data modules.
3. Scratch scripts (counts at long times, B per rule) ran in the scratchpad, not kept (rule 5b).

## Limits

One start (the source at the centre), one plate (64 x 64, layout ii), a day each way (six periods for the recurrence);
B by names in the tick-0 frame (reading A); the target's mass per baryon taken as m_p (the textbooks' 273.9 uses the
mean mass with helium and T0 = 2.725 K); the wall test on machine.world's undo-log run back (World.unstep cannot go
below a chronon's birth, so the machine's past before the start is not run there); no Lean. test_paper: the letter's
count gains this module's 4 expected failures (3 targets and 1 failed prediction), not yet in LETTER_GROUPS nor in the
article's appendix B (paper/ not touched; run 2719's module test_arrow is in the same state).
