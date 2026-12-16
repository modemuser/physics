# Run 2761: the Hubble constant on gravity's screened coupling (plan item BE)

## Searched first (myself; words: hubble / H0, then 2760 / gravitational_coupling_read_by_the_proton / 1920)
- Target: tests/observer/test_cosmos.py::test_target_the_hubble_constant_from_the_package_is_plancks, an expected
  failure; `_h_machine()` read the bare coupling, modem.projection.gravitational_coupling(reading_point()) = 2^-127.
- Run 2760 (commit 8468b8ec): modem.translation.screening.gravitational_coupling_read_by_the_proton(u, mu, pairs, w)
  = 2^-127 x inv0/(inv0 - 2/3), the span config Setting gravity_full_turn (kind ansatz), reaches CODATA's alpha_G at
  +0.38 sigma. Its lab notes saw H0 = 67.65 read-only.
- CRY-NEW-352 (run 2532): 1920 put in; H0 = 67.653 with CODATA's alpha_G, 66.99 (1.6 sigma low) with 2^-127;
  open: "1920 was read from H0: a fit; H0 from it is circular". CRY-NEW-345, -346, -348: the 0.49 per cent gap.
- Run 2760 left no registry record; this run's record is the first to carry the screened coupling.

## Tested
Does the SAME function and setting that reached alpha_G (no new number, the arguments of run 2760's target: the
reading point, M_Z, the PDG pairs of test_alpha_from_the_hinge, M_W) also reach Planck 2018's H0 = 67.66 +- 0.42?

## Predicted (before the change)
H = c^3/(2 G m_p N) with N = 1920/alpha_G^2, so H goes as alpha_G^2: 66.99 x 1.0048879^2 = 67.65, about -0.02 sigma.
Reached. But said before running: this is not an independent second target. 1920 was read from Planck's H0 with
CODATA's alpha_G (CRY-NEW-352), and the read coupling equals CODATA's within 2.2e-5, so H0 follows from the alpha_G
hit and from 1920 together; the ansatz cannot be told from a one-number fit by this test.

## Done
- tests/observer/test_cosmos.py: `_alpha_G_read()` calls gravitational_coupling_read_by_the_proton(reading_point(),
  M_Z, pairs, M_W) with test_alpha_from_the_hinge._pairs_and_scales, exactly as run 2760's target does; `_h_machine()`
  reads it. test_the_hubble_constant_from_1920 no longer asserts the bare 66.99 as the package's H0: it keeps the bare
  number as the base and checks that H scales as alpha_G^2 (no passing test asserts the miss). `_planck_h0_miss` gone.
- Seen: with a probe mark the target raised TargetReached; the mark was removed; the test is plain and green.
- config gravity_full_turn: `reaches` is now a tuple of target tests (the field's type changed from str), holding the
  alpha_G target and the H0 target; config's own check and test_ansatze loop over them; to_find says the H0 hit is
  not independent.
- Papers: the group "The Hubble constant" had one expected failure, so the group goes: test_paper's LETTER_GROUPS,
  appendix B's subsection, the article's and letter's section 6 items, the note's list, the book's negative-results
  paragraph and cosmology-targets item; the book's universe-count paragraph rewritten as reached; answers.tex 67.65.
  paper/counts.tex regenerated: 392 -> 391 targets not reached, 386 -> 385 single.

## Results
H0 = 67.654 km/s/Mpc against Planck 2018's 67.66 +- 0.42: -0.014 sigma. Before (bare 2^-127): 66.998, -1.58 sigma.
Shift: +1.56 sigma, the factor 1.0048879^2 = 1.00980. Prediction held (67.65, about -0.02 sigma).
Tests: observer.test_cosmos 3 ok 1 xfail -> 4 ok; test_ansatze 4 ok; test_config 5 ok; test_paper 48 passed;
test_targets 10 ok. registry.py check --branch: 0 problems (record CRY-NEW-552, placeholder id).

## Slips
- The brief's "add H0 to reaches" needed a type change: `reaches` was one string. Made it a tuple.
- The paper's group count would have gone to 0 with a macro still used in four texts; the group was removed whole.

## Limits (said plainly)
- Not an independent second target. 1920 was read from Planck's H0 with CODATA's alpha_G (CRY-NEW-352); the read
  coupling equals CODATA's alpha_G within 2.2e-5, so H0 = 67.653 x (1 +- 4e-5) follows. The ansatz holds the second
  target only because the first put-in (1920) was fitted to it. A derivation of 1920 would make it a test.
- G cannot tell the resummed form (+0.38 sigma on alpha_G) from the first order 1 + 2 alpha(0)/3 (-0.68 sigma); on H0
  both are inside Planck's error (67.654 and 67.651).
- Left as it was: observer.scoreboard._hubble_kms_mpc (Planck's H0 row) still reads the bare 2^-127; it needs the PDG
  pairs, which only a test module assembles. A follow-up: a package function for the pairs, then the scoreboard reads it.
