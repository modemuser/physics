# Run 2763 (plan item AG): the electron's anomaly and gravity's screening, one machinery

Question: does the SAME screening that took 2^127 alpha_G to CODATA's (run 2760: one more pair of unit charge over one
full turn of the Mercator, 1/alpha(0) -> 1/alpha(0) - 2/3, config ansatz gravity_full_turn), with no new setting and no
new choice, put the electron's anomaly on CODATA's a_e? A hit would be the full turn's first independent second target.

## Searched first
- Module physics.observer.particles.anomalous_moment (runs 2591, 2592); tests tests/observer/particles/test_anomalous_moment.py.
- Run 2760 (sims/run2760/lab_notes.md), modem.translation.screening.gravitational_coupling_read_by_the_proton.
- Records CRY-NEW-291, 341, 411, 412, 540, 550, 552; older CRY-081/082/296/302/448/587/647/666 (as listed in the brief).
- The data module's a_e: physics.data.codata "electron mag. mom. anomaly" = 0.00115965218046(18) (the 2018 adjustment's
  value; the brief quotes 2022's 0.00115965218059(13): the two differ by 0.7 of the older sigma; measured values come
  only from the data module, so its value is used).

## What the marks say today (before any change)
- test_target_the_one_loop_coefficient_is_schwingers: "the one-loop coefficient through the modem's read-out is
  8.4628/(2 pi), on the discrete day 8/5 = 10.05/(2 pi)". Still true: the read-out gives the 1/(2 pi), the coefficient
  in front of it is (2/3)(11 phi - 7) sqrt(3 - phi) = 8.4628, not 1. The mark stays.
- test_target_the_two_loop_coefficient_is_petermanns: a_4 with theta's turn negative on the five e, 10 to 356 times Petermann's.
- test_target_the_electron_anomaly_is_codatas: at one loop through the read-out 8.48 times the measured (measured alpha
  put in); two loops on the discrete day 9.52 to 10.05 times.
- test_target_the_muon_anomaly_is_codatas: no line of the muon's own.

## Which number the screening would change
Only the coupling: a = a_2 g_c^2 + a_4 g_c^4 + ..., g_c^2 = alpha. The screening moves alpha, not a_2:
    alpha(0):   1/alpha(0) = 137.0578 (the hinge's 128 read down at M_Z by modem_screening, PDG pairs, the W)
    full turn:  1/alpha'   = 1/alpha(0) - S,  S = modem_screening(e^pi, [(1, 1)]) = (1/3 pi) 2 pi = 2/3
As a series in alpha the screened coupling alpha' = alpha/(1 - S alpha) adds S a_2 to the alpha^2 coefficient: the one
structural, precision-free place the full turn can be tested on the electron.

## Prediction (formed before the script ran; see slips)
- The modem's one loop is 8.4628/(2 pi): any coupling within a per cent leaves a_e about 8.5 times the measured. The
  screening (0.016 per cent from alpha(0), 0.49 per cent from the full turn) cannot touch a factor 8.5. Miss.
- Like with like (Schwinger's and the published higher-loop coefficients borrowed, only to isolate the coupling): the
  package's alpha(0) differs from the a_e-fitted alpha by 1.6e-4, so a_e moves by about -1.6e-4 relative, some 1e6 of
  a_e's sigma (1.6e-10 relative). The full turn moves 1/alpha by -2/3: a_e up by about +0.5 per cent, wrong way and
  larger. Miss.
- At order alpha^2: the turn adds S/(2 pi) = 1/(3 pi) = 0.106 to the coefficient of alpha^2, i.e. pi/3 = +1.047 in
  units of (alpha/pi)^2, against Petermann's -0.328. Wrong sign: the full turn is excluded on the electron's line at two
  loops, independently of alpha's precision.
- So the full turn gains no independent target here.

## Tested (the target first)
New target, seen red as an expected failure: test_anomalous_moment.py::
test_target_the_electron_anomaly_through_gravitys_full_turn_is_codatas (CODATA's a_e within its sigma, from the
package alone: the modem's one loop with the coupling read as gravity's). The other four targets of the module were
already there; none of their reasons changed.

## The package (physics.observer.particles.anomalous_moment, below the run-2763 line)
- screened_series(series, S): with alpha' = alpha/(1 - S alpha), sum_j a_(2j) alpha'^j = sum_m c_m alpha^m,
  c_m = sum_(j=1..m) a_(2j) C(m-1, m-j) S^(m-j); c_1 = a_2, c_2 = a_4 + S a_2 (exact, Fractions).
- full_turn_shift(): S = modem_screening(e^(turn/2), [(1, 1)]) = 2/3 (config gravity_full_turn, unchanged; its
  used_by gains this function, its reaches unchanged, its to_find notes the miss).
- electron_anomaly_read_through_the_screening(u, mu, pairs, w_mass, full_turn): a_2^modem / (1/alpha(0) - S).
No new Setting, no new number.

## Results
                                     1/alpha     package (modem one loop)    like with like (borrowed series, a guide)
    CODATA alpha (guide)             137.035999  9.8288e-3  (8.476 x)         -3.9e-9 rel (my truncated series)
    package alpha(0)                 137.057788  9.8273e-3  (8.474 x)         -1.587e-4 rel  (~ -1.0e6 sigma)
    full turn, resummed              136.391122  9.8753e-3  (8.516 x)         +4.721e-3 rel  (~ +3.0e7 sigma)
    full turn, first order           136.394349  9.8751e-3  (8.516 x)         +4.697e-3 rel
    hinge 1/128                      128         1.0523e-2  (9.074 x)         +7.05e-2 rel
CODATA a_e (data module) = 1.15965218046(18)e-3, sigma/a_e = 1.6e-10.
alpha^2 coefficient: the turn adds S a_2; with Schwinger's a_2 = 1/(2 pi), S/(2 pi) = 0.1061 = (pi/3)/pi^2: +1.047 in
units of (alpha/pi)^2 against Petermann's -0.328479. With the modem's a_2 = 1.3469 the shift is 0.898 per alpha^2.

Which comparison is fair. CODATA's a_e is the whole series (five QED loops, hadronic, weak) to 1.6e-10; Schwinger's
alpha/(2 pi) alone is 0.15 per cent above it, so Schwinger against a_e is not fair, and neither is the package's one
loop against a_e. Two comparisons are fair: (1) coefficient by coefficient, a_2 against 1/(2 pi) and c_2 against
Petermann's, which does not care about alpha's precision; the turn enters only c_2, where it adds +pi/3 against
-0.328: the wrong sign, a clean exclusion; (2) the coupling alone, with the textbook series borrowed: alpha(0) is off
by 1.6e-4 (inside the package's one-loop budget for 1/alpha(0), far outside a_e's), the turn by 4.7e-3 the wrong way.
Predictions held in every line.

Answer to the question: no. The same screening does not put a_e on CODATA's; it moves a_e the wrong way and gives the
alpha^2 coefficient the wrong sign. The full turn gains no independent second target; it stays a one-target ansatz
(alpha_G; H0 not independent). Where it goes wrong: read as a screening every unit charge sees, the turn is excluded
by the electron's two-loop coefficient; if it is to stand, it must be something the proton (or gravity) reads and the
electron's loop does not.

Tests: observer.particles.test_anomalous_moment 21 ok, 4 xfail -> 22 ok, 5 xfail (the new fact
test_gravitys_full_turn_on_the_electrons_line_moves_only_the_coupling green; the new target xfail); test_ansatze ok
(after the 'ansatz: gravity_full_turn' mark in full_turn_shift's docstring); test_config ok; test_targets ok;
test_paper 48 ok; tools/paper_counts.py: 393 targets (387 single), magnetic anomalies 5; appendix B row added.
Record CRY-NEW-554 (section tests-of-gravity, as CRY-NEW-550); registry.py check --branch: 0 problems.

## Slips, limits
- Slip: the numbers were computed by a scratch script before this file was written; the predictions above were formed
  in reasoning before the script ran and are written as they were, but they were not on disk first.
- The data module's a_e is CODATA 2018's (0.00115965218046(18)); the brief quoted 2022's (...059(13)). The difference
  (1.1e-13) is irrelevant against every miss here.
- The like-with-like column borrows Schwinger's and the published higher-loop coefficients (and an approximate
  hadronic/weak remainder): a guide to isolate the coupling, not a package result; it is not in the code.
- The step "the electron reads the same full turn" is the obvious transfer of run 2760's ansatz, no new choice; a
  turn read only by the proton or only by gravity is not excluded by this run.
