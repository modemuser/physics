# Run 2753: the reading point u = -1/4, derived where it can be, priced where not, and what moves when it moves

Test-driven physics: the targets are the chapter, src/python/physics/tests/modem/test_reading_point.py (each with its
source), written first and seen red; then the physics in the package (physics/modem/reading_point.py, new). Record
CRY-NEW-549. The test test_sides.test_the_reading_point_is_priced_or_derived was the coordinator's red target.

## Searched first

The coordinator's search (both registries; `hinge reading point`, `weak angle 3/8 full symmetry fine structure 128`):
CRY-NEW-158 (run 2373: alpha_em = alpha omega/30 = (1 - u^2)/120; the measured 127.951 and 137.036 sit at
u = -0.2493 and -0.3526; open: "what moves u with the energy scale"), CRY-NEW-157 (the point (5/8, 3/8) named, omega =
3/8 = sin^2 theta_W at full symmetry), CRY-010 (Lean, old map: the hypercharge direction forced by blindness to the
colour and weak nodes, squared length 5/6, sin^2 = 3/8), CRY-1553 (the hinge map among six ingredients not in E8),
CRY-1605 (Lean: |eps_5 - theta|^2 at E11 is 3/8, beside the weak angle), CRY-837 (the census: 3/8 at the top is
structure), CRY-1554 (alpha omega = 15/64). Mine, this repository's registry: `registry.py find matching point
couplings read modem` (nothing closer than CRY-NEW-525, 538, 536, none on the point), `registry.py find running slide u
energy scale screening`: CRY-NEW-163 (1/alpha(0) from 128 with leptons and quarks at m_N/3), CRY-NEW-160 (the modem's
screening; 1/128 seen at 179 GeV on-shell), CRY-NEW-158; `seen.py reading point price unified weak angle`: nothing.
Read whole: sims/run2373/lab_notes.md; modem/tick_laws.py, modem/projection.py, modem/unification.py,
modem/screening.py, light/__init__.py (mixing_angle: (1/2)/(1/2 + 5/6) on E8's form), dictionary.weinberg_angle (the
trace form), tests/atoms/test_alpha_from_the_hinge.py (137.06), tests/machine/test_condensate.py (run 2742: sin^2 at
M_Z from 3/8 where the PDG's couplings meet; the machine's light is 3/8 photon, 5/8 Z).

Where the point stands in the package today: thermo/modem_information.py `HINGE_U = Fraction(-1, 4)` (imported by
scoreboard, rotation_sheet, machine_sheet, cheatsheet, mass_law_guesses), literal Fraction(-1, 4) in dictionary.py
(_outputs), modem/unification.py (three places), and in 16 test modules. Nothing derives it, nothing prices it.

New relative to them: (1) the point computed from the angle, in one function, every copy replaced; (2) what is put in
said as one config entry with its price; (3) the cascade: the point moved, every coupling target set against it;
(4) the running read as a slide of u, set against QED's screening (CRY-NEW-158's open); (5) the alpha_W leg.

## What is tested, and predictions (written before any code)

The point: u = omega - alpha = 2 omega - 1 (alpha + omega = 1). With omega = sin^2 theta_W at full symmetry = 3/8,
u = -1/4, (alpha, omega) = (5/8, 3/8). The tick laws there (modem.tick_laws):
    1/alpha_em = ℶ/(1 - u^2) = 120/(15/16) = 128,   sin^2 theta_W = (1 - u^2)/4 = 15/64,
    alpha_G = alpha_em 2^-120 = 2^-127,   alpha_W = 1/30, alpha_s = 1/10 (both u-free).

(1) DERIVED where it can be. The full-symmetry angle on E8's roots three ways: |T3|^2/(|T3|^2 + |Y|^2) in E8's form
    = (1/2)/(1/2 + 5/6) (light.mixing_angle), the trace form Tr T3^2/Tr Q^2 over the 240 roots
    (dictionary.weinberg_angle), k/(1 + k) with k = Tr T3^2/Tr Y^2 = 3/5 (unification). Predict: 3/8 all three (I saw
    the three print 3/8 while reading the code, before writing the tests: this one is not a blind prediction).
    PUT IN, one entry: that the modem reads the couplings where the bit share omega equals that angle.
    Predict: once the function is in, an AST guard finds no literal -1/4 feeding a coupling, and moving the config
    entry moves every coupling the package reads.
(2) The cascade, by hand, at u = -1/3 (thirds), -1/4, -1/5, 0, and u_Z = -sqrt(1 - 120/127.951) = -0.2493:
        1/alpha_em(M_Z) = 120/(1 - u^2):            135,     128,     125,     120,     127.951
        1/alpha(0) (the modem's screening, +9.06):  144.06,  137.06,  134.06,  129.06,  137.01
        sin^2 theta_W(M_Z) = (1 - u^2)/4:           0.2222,  0.2344,  0.2400,  0.2500,  0.2343
        unification (2742's three meeting, alpha_s = 1/10): sin^2 = 0.17164 + 5.423 alpha_em = 0.2118, 0.2140,
            0.2150, 0.2168, 0.2140; to reach 0.23122 it needs 1/alpha_em = 91, i.e. u^2 < 0: no point holds it
        alpha_G = (1 - u^2) 2^-120/120:             -0.6%-ish around 2^-127; it asks u = -0.241
        hydrogen (Rydberg energy, alpha(0)^2): follows 1/alpha(0)
    Targets with tolerances: 1/alpha_em(M_Z) = 127.951(9) (PDG review 93, the edition 2742 used), 1/alpha(0) CODATA
    within the package's one-loop budget 0.03 (config alpha_one_loop_budget), sin^2 theta_W(M_Z) = 0.23122(4),
    alpha_s(M_Z) = 0.1180(9) (PDG 9.25), alpha_G CODATA within G's uncertainty, the Rydberg energy CODATA within the
    budget carried to alpha^2 (2 x 0.03/137.036).
    Predict: at -1/4 held: 1/alpha(0) and hydrogen (one target twice). Missed: alpha_em(M_Z) (5 sigma), sin^2 (1.4 per
    cent), alpha_s (15 per cent, u-free), the unification (no u holds it), alpha_G (0.5 per cent). The u each target
    asks: -0.2493, -0.2496, -0.274, none, none, -0.241. No single point holds all: RED.
    Predict GREEN: among u = -p/q with q <= 30 only -1/4 holds 1/alpha(0) (window |u| in [0.2492, 0.2501]; a fraction
    p/q != 1/4 is at least 1/(4q) >= 1/120 from 1/4).
(3) The slide. Read -1/4 at M_Z, carry 1/alpha down with the package's screening, read u back: predict u(0) =
    -0.3528 against the measured -0.3526; the slide crosses the thirds (1/alpha = 135) near 0.46 GeV, between the
    quarks' one place m_N/3 and the tau. A slide that is a law of its own, phi steady in ln mu (phi = atanh u, the
    Mercator coordinate) through the two ends (m_e and M_Z), predict RED: QED's running is piecewise straight in ln mu
    with kinks at each mass, and most of it happens above m_N/3: the steady slide misses in the middle by more than
    0.5 in 1/alpha.
(4) alpha_W = 1/30. The PDG's pair at M_Z gives alpha_2 = alpha_em/sin^2 = 1/(127.951 x 0.23122) = 1/29.585. Predict
    RED against 1/30 (1.4 per cent), and RED for "derived": no share-equals-angle reading of the structure gives 1/30.
    The two M_Z readings ask different u (-0.2493 from alpha_em, -0.274 from sin^2) precisely because alpha_W is 1/30
    and not 1/29.585: the alpha_W leg, not the point, carries that miss.

## Results (computed; exact where rational; tests/modem/test_reading_point.py: red first 10 FAIL, 2 xfail, 0 ok on
## 12 (no module, and the guard found typed copies on 35 lines); now 12 tests, 8 ok, 4 expected failures)

(1) Derived. The full-symmetry angle on E8's roots, in the modem (modem.reading_point.unified_weak_angle_three_ways):
    |h_T3|^2 = q C^-1 q = 1/2,  |h_Y|^2 = 5/6  (h the Cartan direction of the charge, C E8's Cartan matrix, linearity
    checked on all 240 roots), so sin^2 theta_W = (1/2)/(1/2 + 5/6) = 3/8; the trace form Tr T3^2/Tr Q^2 = 3/8;
    k/(1 + k) = (3/5)/(8/5) = 3/8. The test also checks light.mixing_angle and dictionary.weinberg_angle give 3/8.
    reading_point() = u_from_shares(1 - 3/8, 3/8) = 3/8 - 5/8 = -1/4. HELD.
    Put in, one entry: config "reading_share" = "unified weak angle", kind put in, price class switch (a choice of
    form, not a number): the share of bits where the modem reads equals the full-symmetry angle. Turned to 1/3, the
    package reads at u = -1/3: alpha_em = 1/135 and unification's 1/alpha_1 = (3/5)(135 - 30) follow by themselves.
    Every typed copy replaced (35 lines: dictionary._outputs, thermo.modem_information's HINGE_U, unification's three,
    16 test modules); HINGE_U stays as an alias read through module __getattr__ (the name goes with run 2751's split).
    The AST guard (test_no_module_types_the_reading_point) finds none now.
(2) The cascade (cascade_table in the test; the measured point u_Z = -sqrt(1 - 120/127.951) = -0.24928):
                                     target            -1/3      -1/4      -1/5      0         u_Z       asks u
    1/alpha_em(M_Z)                  127.951(9)        135       128       125       120       127.951   -0.24928
    1/alpha(0), screened (+-0.03)    137.035999        144.058   137.058*  134.058   129.058   137.009*  -0.24968
    sin^2 theta_W(M_Z)               0.23122(4)        0.22222   0.23438   0.24000   0.25000   0.23447   -0.27408
    alpha_s(M_Z)                     0.1180(9)         0.1       0.1       0.1       0.1       0.1       none
    sin^2(M_Z) where the three meet  0.23122(4)        0.21181   0.21401   0.21503   0.21683   0.21402   none
    alpha_G (CODATA, G's sigma)      5.90615e-39       5.5727    5.8775    6.0185    6.2693    5.8797    -0.24068
    Rydberg energy (budget)          13.605693 eV      12.3117   13.6014*  14.2169   15.3399   13.6111*  -0.24968
    (* held.) At -1/4: held 1/alpha(0) and the Rydberg energy (one target twice); missed 1/alpha_em(M_Z) by +0.04 per
    cent (5.4 sigma), sin^2 by +1.36 per cent, alpha_s by -15 per cent (u-free), the meeting's sin^2 by -7.4 per cent
    (no point on the projection holds it: it needs 1/alpha_em = 91, u^2 < 0), alpha_G by -0.49 per cent. Every
    prediction of (2) held. Among u = -p/q, q <= 30, only -1/4 holds 1/alpha(0) (and still for q <= 300, checked
    once by hand, not in the test).
(3) The slide. -1/4 at M_Z, carried down by the modem's screening: u(0) = -0.352785 against the measured -0.352587
    (the same miss as 137.058 against 137.036, within the budget carried to u). It passes the thirds (1/alpha = 135)
    at 0.461 GeV (predicted 0.46). Along the way: u = -0.2500 (M_Z), -0.2890 (10 GeV), -0.3167 (1.77), -0.3239 (1),
    -0.3379 (0.31), -0.3423 (0.105), -0.3461 (0.0157), -0.3528 (m_e). A steady slide (phi = atanh u straight in
    ln mu through m_e and M_Z) is off QED's running by -3.67 in 1/alpha at 0.31 GeV (predicted > 0.5): RED. So the
    running is a slide of u only as QED's screening re-read; no law of its own is found. CRY-NEW-158's open is
    answered that far: what moves u with the scale is the charged pairs' screening, nothing else in the modem.
(4) alpha_W. 1/alpha_2(M_Z) = 127.951 x 0.23122 = 29.585 +- 0.006 against 30: +1.40 per cent, RED. The two M_Z
    readings ask u = -0.2493 (alpha_em) and -0.2741 (sin^2); with alpha_em = alpha_W sin^2 theta_W at one u, their
    ratio is alpha_W alone, so that disagreement is the alpha_W leg, not the point. "alpha_W derived like the point":
    RED (weak_per_day stays a put-in, a count match).

## Slips

- The guard's own test was red on the first run for a slip of mine, not of the package: ast.walk visits statements
  before the calls inside them, so the lines came out [1, 3, 2, 5]; the guard now returns its lines sorted.
- The first version of unified_weak_angle_three_ways read light.mixing_angle and dictionary.weinberg_angle from the
  modem; test_sides refused both (the modem may not read the dictionary or an application). The modem now computes the
  three itself from the machine's labels (particles) and E8's Cartan matrix; the test checks light and the dictionary
  agree.
- Prediction (1) was not blind: I saw the three readings print 3/8 while reading the code, before writing the tests.

## Limits

- What is derived is the angle; that the modem reads where a share equals it is put in (config "reading_share").
  The lead for forcing it: run 2742's W3 has shares 3/8 photon, 5/8 Z, the same pair (omega, alpha); not tested here.
- One loop only (config one_loop_running, spin_screening_law borrowed); the tolerances on 1/alpha(0) and the Rydberg
  energy are the package's one-loop budget (0.03 in 1/alpha), the others the measured uncertainties.
- MS-bar at M_Z from the PDG's review 93 (the edition run 2742 used); the 2024 electroweak fit's 127.930(8) and
  0.23129(4) would move the asks slightly (-0.2490 from 127.930), not the verdicts.
- The steady slide is one probe of a slide law (phi straight in ln mu); u straight in ln mu was not tried.
- alpha_s and the gravity halvings are other legs, not moved here; the cascade moves the point only.
- No Lean, no hostile read.

## Landed by run 2758 (16 Dec)

Applied on main after run 2758 (584ca69e). Conflicts, both mechanical: run_all.py (screen_algebra and reading_point,
both kept) and crystal.jsonl (both sides' records kept; the line where run 2756 joined CRY-NEW-546 and CRY-NEW-551 split
in two). Paper lines: reading_share in appendix A (a switch), the reading point's four expected failures in appendix B
under the couplings, test_sides' reached row out, reading_point in the couplings' group; the ledger 128 = 59 put in,
23 switches; 394 not reached, 388 single. test_marks' UNREACHED keys follow the ledger ("23 switches"), and the site's
legends "(proven)", "(computed)" and the observation states are listed in its DEFINITIONS as labels, not claims.
