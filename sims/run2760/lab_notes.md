# Run 2760: gravity's coupling as the proton reads it, from the package's own running (no new setting)

History: first briefed as a priced put-in (1 + 2 alpha/3 as a Setting); held after the search and the baseline; then
the aim changed (the owner: "A short run, one function, the target, and no new settings"). The put-in was never written.

## Tested (the target first)

Target: physics/tests/laws/test_views_of_the_basics.py::test_target_the_machines_alpha_G_is_codatas_within_Gs_uncertainty,
CODATA 2022 alpha_G = G m_p^2/(hbar c) within G's 2.2e-5. Seen red (xfail, 2^-127 0.488 per cent low) after the
fast-forward onto train/move (2d6af6aa).

Question: does the package's own running, read for gravity, give the factor 1.0048793 +- 0.000022?
The package's running: 1/alpha moves by (w/3 pi) ln(mu^2/m^2) per pair (modem_screening). 1 + 2 alpha/3 is
1/alpha shifted by 2/3: one pair of unit charge (w = 1) over a Mercator distance ln(mu^2/m^2) = 2 pi, one full turn.

Prediction (before code): with 1/alpha(0) = 137.058 read the package's way, the inverse shifted by S = 2/3 gives
factor 1/(1 - 2 alpha(0)/3) = 1.004888, +0.4 sigma (the first-order 1 + 2 alpha(0)/3 = 1.004864 would be -0.68 sigma;
from 1/128 instead of alpha(0) it would be +15 sigma, red).

## Predictions (before the run)
The package's own running, read for gravity with one more unit-charge pair over one full turn, gives 2^127 alpha_G
= 1 + 2 alpha(0)/3 + ... = 1.00486 to 1.00489, inside CODATA's 1.0048793 +- 0.000022; read from 1/128 instead it
would miss (+15 sigma). Held: +0.38 sigma from alpha(0).

## The function (modem.translation.screening.gravitational_coupling_read_by_the_proton(u, mu, pairs, w_mass))

    1/alpha(0) = inverse_alpha_at_zero_read_by_the_modem(1/alpha(u), mu, pairs, w_mass)        (run 2538, = 137.0578)
    S          = modem_screening(e^pi, [(1, 1)]) = (1/3 pi) x 1 x 2 pi = 2/3                    (one full turn, w = 1)
    alpha_G    = tick_laws.gravitational_coupling(u) x (1/alpha(0)) / (1/alpha(0) - S)
No new Setting; masses come from the caller (the test passes the PDG pairs, as test_alpha_from_the_hinge does).
tick_laws.gravitational_coupling stays exact (2^-127); the layers-sheet guard is untouched.

## Results

factor 2^127 alpha_G = 1.0048879 against CODATA 1.0048793 +- 0.000022: +8.6e-6, +0.38 sigma. Reached; the mark went.
Steps that did it: (1) the hinge's 1/128 read down to 1/alpha(0) = 137.058 by the modem's screening (run 2538, PDG
masses); (2) one more pair of unit charge screening over one full turn of the Mercator, 1/alpha -> 1/alpha - 2/3;
(3) the ratio alpha'/alpha(0) multiplies the bare 2^-127.
Tests: laws.test_views_of_the_basics 61 ok 1 xfail -> 62 ok; observer.atoms.test_alpha_from_the_hinge unchanged
(3 ok 1 xfail); modem.projection.test_screening_targets (1 xfail), modem.test_spin_law_on_the_roots (3 ok),
modem.projection.test_reading_point (8 ok 4 xfail) unchanged; observer.test_cosmos unchanged (3 ok, the H0 target
still xfail: it reads modem.projection.gravitational_coupling, the bare 2^-127; with the read coupling it would give
H0 = 67.65, -0.02 sigma, not wired in this run).

## Slips, limits (said plainly)
Slip: the first brief asked for 2 alpha/3 as a put-in; it was held at the baseline (a put-in would only fit the one
number, the Hubble constant being the same one) and replaced by this derivation through the package's own running.


- Not forced: the full turn (2 pi Mercator distance) and the unit charge are this run's reading, chosen with
  1 + 2 alpha/3 as the guide. The model's unit is the full turn, and the proton's charge is one, but nothing in the
  package says why gravity reads one more turn of the proton's own screening. A count of choices: one (the span).
- Which alpha is the base matters: from alpha(0) green, from 1/128 red (+15 sigma). alpha(0) carries the PDG masses
  through the screening, so the result is a float and depends on the one-loop budget (0.03 in 1/alpha(0), i.e.
  about 1e-6 in the factor: well inside 2.2e-5).
- The resummed form (inverse coupling shifted) is +0.38 sigma; the first-order 1 + 2 alpha(0)/3 is -0.68 sigma. Both
  pass G's uncertainty, so this measurement cannot tell them apart.
- The proton-mass reading (below) is not supported by the Cottingham comparison.

## Searched first (package and registry/results/*.jsonl; words: alpha_G, gravitational_coupling, gravity_halvings,
   2 alpha/3, self-energy; then 1.0048 / 0.488 / half per cent, m_Planck / 63.5)

- Package: tick_laws.gravitational_coupling(u) = fine_structure(u) / 2^gravity_halvings (a Fraction; 2^-127 at u = -1/4);
  modem.projection.gravitational_coupling wraps it; config gravity_halvings = 120 (put in, price "120 = the body");
  tick_laws.universe_count = 1920/alpha_G^2.
- CRY-NEW-345: alpha_G sits at 2^-126.993; "the modem moves it 0.49 per cent"; open: why the 0.49 per cent.
- CRY-NEW-346: the 120 halvings put in; open: "The modem's 0.49 per cent on gravity is owed."
- CRY-NEW-352: H0 = 66.99 (1.6 sigma low) with 2^-127, 67.653 with CODATA's alpha_G.
- CRY-NEW-375, CRY-NEW-408: ratio 1.0049 (-0.486 per cent). CRY-354: alpha_G open on the clean crystal.
- CRY-NEW-290 / 294: the nucleon's EM self-energy appears only as the quark-root n-p lift (+1/(3 sqrt 2) alpha hbar c/u),
  splitting owed. No record names 2 alpha/3 or 1 + alpha/3 on alpha_G or m_p: new.
- The package's alpha(0): screening.inverse_alpha_at_zero_read_by_the_modem(128, M_Z, PDG pairs, M_W) = 137.05779
  (run 2538; a float: logs of PDG masses from physics.data; no package function assembles the pairs, the test
  test_alpha_from_the_hinge._pairs_and_scales does).

## The numbers (computed, read only; no package change)

CODATA 2022: alpha_G 2^127 = 1.0048793 +- 0.000022 (G's 2.2e-5).
    factor 1 + 2 alpha/3 with alpha(0) of the package (1/137.0578):  1.0048641, -1.51e-5, -0.68 sigma
    with CODATA's alpha (1/137.036, a guide only):                     1.0048649, -1.43e-5, -0.65 sigma
    with the reading point's alpha = 1/128 (the exact Fraction 1 + 1/192): 1.0052083, +3.27e-4, +14.9 sigma
H0 from 1920 (Planck 67.66 +- 0.42): 2^-127: 66.998 (-1.58 sigma); dressed with alpha(0): 67.651 (-0.02 sigma);
dressed with 1/128: 67.697 (+0.09 sigma).
Only alpha(0) gives the target; it is a float, so alpha_G stops being a Fraction (exact on the modem side is lost).

Proton mass reading: m_p = 2^-63.5 m_Planck (1 + alpha/3); alpha/3 m_p = 938.272/(3 x 137.06) = 2.28 MeV, against the
textbook EM self-energy of the proton (Cottingham, the EM part of m_p - m_n, ~0.6 to 0.8 MeV). Not the same quantity
(total EM self-energy against an EM splitting), and 3 to 4 times larger: the reading is not supported by it.

## Baseline (before any change; 45 modules reading alpha_G, gravity_halvings, the cosmos or the sheets)

All modules ran; the alpha_G-relevant states:
- laws.test_views_of_the_basics: 61 ok, 1 xfail (test_target_the_machines_alpha_G_is_codatas_within_Gs_uncertainty)
- observer.sheets.test_layers_sheet: 4 ok, 4 xfail (incl. test_target_the_gravitational_coupling_from_the_tick_laws_is_codatas, -216 sigma)
- observer.test_cosmos: 3 ok, 1 xfail (test_target_the_hubble_constant_from_the_package_is_plancks, -1.6 sigma)
- modem.projection.test_reading_point: 8 ok, 4 xfail (test_one_reading_point_holds_every_coupling_target names alpha_G among the misses)
- observer.sheets.test_storeys_below 5 ok; test_hypercube_page 5 ok; test_sides 6 ok 2 xfail; test_targets 10 ok;
  observer.spacetime: cosmology 3 ok, dark_energy 5 xfail, gravity 13 ok, higher 11 ok 1 xfail, horizons 16 ok,
  evaporation 23 ok 1 xfail, jacobson 16 ok 3 xfail; sheets: machine 12 ok, rotation 16 ok, unskew 12 ok, views 12 ok;
  light.test_coupling 2 ok; thermo modem_information 8 ok, surface_bits 13 ok, moving 10 ok; scoreboard 10 ok 5 xfail;
  math: turn 25, alphabet 6, cube 5, series_overview 15, first_numbers 6 ok; modem: test_modem 29, seesaw 16 ok 1 xfail,
  two_pairs 13, one_arrow 11 ok 4 xfail; atoms.test_binding 28 ok 2 xfail; nuclei.test_chart 20 ok 11 xfail;
  collision_labels 10 ok 4 xfail; established_reached 1 ok 1 xfail; paper_sheets 4 ok.
Already red on the branch, none about alpha_G (they hide later checks in their modules):
- observer.sheets.test_cheatsheet: stops at its first test (cell points at missing machine/test_stateless.py::test_the_measured_steps_from_its_chronons_alone); the alpha_G cells (line ~319) unchecked
- test_three_sides: the same missing test_stateless test
- test_config: a typed Planck time 5.391247e-44 in tests/observer/test_si.py:41 (the gravity_halvings put-in check above it passes)
- test_paper: 2 fail (appendices: chronons_meeting / universe_meeting; letter's not-reached count)
- test_numwatch, test_cache (meeting_fluid cached dicts), test_one_text (webbook free prose)

## What would change if the factor goes in (predicted, not run)

FIXED (xfail -> ok): the views target (-0.68 sigma, inside 1 sigma), the layers sheet target (within CODATA's s),
the Hubble target (-0.02 sigma). BROKEN (ok -> FAIL): test_layers_sheet's guard asserting
gravitational_coupling(reading_point()) == Fraction(1, 2**127) and its |alpha_G - alpha_em 2^-beth| check;
test_storeys_below and the cheat sheet's ALPHA_G_REST if they read the bare 2^-120 law (they read gravity_halvings
directly, so likely unchanged); the reading-point xfail's message. By the brief's rule a break keeps the Setting off.
