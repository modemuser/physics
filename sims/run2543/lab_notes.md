# Run 2543: where the three couplings meet, counted on E8's roots and run from the hinge; the X roots' mass; the proton

## Searched first
- `registry.py find` "unification" (18), "GUT" (26), "3/8" (88): the 3/8 at full symmetry is proven (CRY-010, CRY-624:
  hypercharge forced by blindness to the colour and weak nodes, |Y|^2 = 5/6; CRY-436 Lean, k_Y = 5/3 on 16, 48, 64,
  240 roots; CRY-NEW-64 the 3/8 as five chronon pairs and the W pair). CRY-438 (put-in, wave 6): "beta1, beta2, beta3
  read as 1-loop SM running coefficients". CRY-457: "direct E8 root-summed betas" (Lean, identities, no scale).
  CRY-1554: the hinge's alpha omega = 15/64 = 0.2344 against the measured angle; standard one-loop running from 3/8
  with (41/10, -19/6, -7) typed in and measured alpha_em(M_Z), alpha_s gives 0.2076. CRY-837: the desert's failure.
  CRY-840: induced couplings excluded for the framework's content (Dynkin sums 30, 30, 30 over the 248).
- `registry.py find` "proton decay" (6): CRY-NEW-205 (the tick keeps every root's name, so no proton decays),
  CRY-NEW-216 (B - L kept by E8, B and L alone only by the meeting rule; a rule making X roots breaks them with
  Delta B = Delta L), CRY-467 (orbifold proton stability, Lean, old wave). "X boson": none. "leptoquark" (32): CRY-460
  (open: (B, L) vertex census, 144 leptoquark transitions violating, M_X^4 dimension-six scaling as a shape).
  "M_X": CRY-460, CRY-494 (parked). "proton lifetime": CRY-642 only (thirteen diamonds). "running coupling beta",
  "b0 spin law": none.
- `seen.py` "unification", "proton decay", "X boson", "running couplings": the established results H-020 (3/8 and
  proton decay, in part: missing the running to 0.231, a unification scale and a proton lifetime), H-139 (the
  couplings do not unify with Standard-Model content, Amaldi, de Boer, Fuerstenau 1991; not decided; "leaning not
  evaded"), H-140 (proton lifetime against the X roots, Super-Kamiokande 2020; not decided); run 2280 and run 2315
  lab notes (X bosons hidden; X get mass where neutral L stands).
- The package: run 2539 (`modem/screening.py`: `spin_weight`, `gauge_root_trace`, `colour_t3`,
  `strong_b0_from_roots`: b0 = 11 - (2/3) n_f from the gluon roots); run 2538 (the hinge's 1/128 read at M_Z);
  `modem/tick_laws.py`: alpha_W = 1/30, alpha_s = 3/30 = 1/10 (config weak_per_day, strong_per_day),
  alpha_em = alpha_W (1 - u^2)/4 = 1/128 at u = -1/4. CRY-NEW-179: 1/alpha_s about 9.2 to 9.3 at the hinge from
  the measured run (a guide). Run 2544 (parallel): six Higgs-shaped doublets, both places other than k0.
- The data: `particles.measured` has no alpha_s(M_Z) and no sin^2 theta_W entry; it has the proton's mean life as a
  limit, S016T "p MEAN LIFE > 9 E29 years" (mode-independent). The p -> e+ pi0 partial limit of H-140 is not in the
  data and is not typed here.

New here, against CRY-1554, CRY-438 and CRY-457: all three coefficients counted on the labelled roots by the one spin
law of run 2539 (nothing typed but the law), with the GUT normalisation 3/5 itself counted on the 240 roots; the run
started from the machine's own couplings at the hinge (1/30, 1/128, 1/10) instead of measured ones; the meeting point
in turns of the Mercator as an exact fraction; the X roots' mass, alpha_s(M_Z) and sin^2 predicted from that; the
proton's lifetime against the PDG limit.

## What is tested and why
H-139 and H-140 are undecided. If the light content (three families, one Higgs doublet, gluon and W roots) gives
the textbook coefficients exactly on the roots, then the machine's own hinge couplings either meet at one scale (a
unification scale and an X mass, H-020's missing pieces) or miss by a definite amount (H-139 not evaded on the
machine's own inputs). A meeting fixes M_X and with it a proton lifetime to hold against the measured limit (H-140).

## Laws used
- One-loop running: d(1/alpha_i)/d ln mu = -b_i/(2 pi), b_i = sum over light fields of c(s) Tr G_i^2, with
  c(s) = -(-1)^(2s)((2s)^2 - 1/3) (config "spin_screening_law", borrowed). On the modem ln mu is the Mercator distance,
  so each 1/alpha_i is a straight line on it; a meeting is a number of turns t, ln(M/M_Z) = 2 pi t.
- G_1 = sqrt(k) Y with k = sum_240 T3^2 / sum_240 Y^2 (a coupling is its length in E8's one form, CRY-206, CRY-624);
  G_2 = T3 on the W roots; G_3 = T3c on the gluon roots.
- The hinge: alpha_2 = alpha_W = 1/30, alpha_em = 1/128, so 1/alpha_1 = k (1/alpha_em - 1/alpha_2), sin^2 = 30/128.
  alpha_3 = 1/10 (tick_laws.strong_coupling).
- Proton: tau ~ M_X^4/(alpha_X^2 m_p^5) (dimension-six estimate, order of magnitude), hbar from CODATA, the Julian
  year (365.25 days, a unit) to convert.

## Predictions (written before computing; the arithmetic by hand)
1. k = 3/5 from the roots (sum T3^2 = 30, sum Y^2 = 50 over the 240). b = (41/10, -19/6, -7) exactly, the same for
   any three of the four families and any one of the ten L-shaped pairs as the Higgs (one loop sees only the charges).
2. The three do not meet. alpha_1 = alpha_2 at t_12 = (1/alpha_1 - 1/alpha_2)/(b_1 - b_2) = (144/5)/(109/15) =
   432/109 = 3.963 turns, ln(M_X/M_Z) = 24.90, M_X about 6e12 GeV; there 1/alpha_X = 30 + (19/6)(432/109) =
   4638/109 = 42.55, while 1/alpha_3 = 10 + 7 (432/109) = 4114/109 = 37.74: a miss of 524/109 = 4.81 in 1/alpha.
3. alpha_3(M_Z) predicted from the alpha_1 = alpha_2 meeting: 1/alpha_3 = 4638/109 - 7 (432/109) = 1614/109 = 14.81,
   alpha_s = 0.0675, against the hinge's 1/10 (a third too small). No measured alpha_s(M_Z) in the data to compare.
4. sin^2 theta_W predicted from the hinge's alpha_em and alpha_s with all three meeting:
   t = (k/alpha_em - (1 + k)/alpha_3)/(b_1 + k b_2 - (1 + k) b_3) = 304/67, sin^2 = 2753/12864 = 0.2140, against the
   hinge's own 15/64 = 0.2344 (CRY-1554 found 0.2076 from measured inputs).
5. The proton: with M_X about 6e12 GeV and alpha_X = 109/4638, tau about 1e22 to 1e23 years, below the PDG's
   mode-independent limit 9e29 years by about seven orders: the X roots at the alpha_1 = alpha_2 meeting are excluded.
   The other meetings: alpha_2 = alpha_3 at 120/23 turns (about 1.6e16 GeV), alpha_1 = alpha_3 at 488/111 turns
   (about 7e13 GeV).

## Done
- Test first: `tests/modem/test_unification.py` (9 tests, 4 of them `test_owed_...`), red on the missing module, then
  `modem/unification.py`; registered in `tests/run_all.py` ("modem/unification").
- Run: `PYTHONPATH=. python -m physics.tests.modem.test_unification` from `src/python`: 9 ok, 0.3 s. Touched beside
  it: `test_config` (put-ins and typed constants; borrowed laws) and `test_sides`: ok.

## Results (exact fractions from the code; the scales with M_Z from the PDG)
1. k = 30/50 = 3/5 counted on the 240 roots. b = (41/10, -19/6, -7) exactly, for all 4 choices of three families out
   of four and all 6 Higgs-shaped pairs (both places other than k0 = 0): 24 combinations, one answer.
   Prediction 1 held.
2. alpha_1 = alpha_2 at t_12 = 432/109 = 3.9633 turns, ln(M_X/M_Z) = 24.902, M_X = 5.95e12 GeV,
   1/alpha_X = 4638/109 = 42.550. 1/alpha_3 there: 4114/109 = 37.743; miss 524/109 = 4.807. Other meetings:
   alpha_2 = alpha_3 at 120/23 = 5.217 turns (1.57e16 GeV, 1/alpha = 1070/23 = 46.52); alpha_1 = alpha_3 at
   488/111 = 4.396 turns (9.05e13 GeV, 1/alpha = 4526/111 = 40.77). The three do not meet. With the fourth family
   light as well: t_12 unchanged (432/109), 1/alpha_X = 4062/109. Prediction 2 held.
3. alpha_3(M_Z) from the alpha_1 = alpha_2 meeting: 1/alpha_3 = 1614/109 = 14.807, alpha_s = 0.0675, against the
   hinge's 1/10. Prediction 3 held; as a statement about the hinge it fails: the hinge's alpha_s is 48 per cent
   larger than the meeting allows. No measured alpha_s(M_Z) in the data sets.
4. sin^2 theta_W with all three meeting, from the hinge's 1/128 and 1/10: t = 304/67 = 4.537 turns (2.2e14 GeV),
   sin^2 = 2753/12864 = 0.21401, against the hinge's 15/64 = 0.23438. Prediction 4 held.
5. Proton: tau = M_X^4/(alpha_X^2 m_p^5) hbar = 6.5e22 years at the alpha_1 = alpha_2 meeting; the PDG's S016T
   (mode-independent) limit is > 9e29 years: short by a factor 1.4e7. At alpha_1 = alpha_3: 3.2e27 years, also short.
   At alpha_2 = alpha_3: 3.8e36 years, clears it. Prediction 5 held.

## Through the modem
Each 1/alpha_i is a straight line on the Mercator; every meeting is a whole fraction of turns (432/109, 120/23,
488/111, 304/67), because the hinge's couplings (30, 128, 10) and the slopes are fractions. The miss is a fraction too:
524/109 in 1/alpha at the alpha_1 = alpha_2 meeting. The weak and the strong lines meet at 120/23 turns, about
1.6e16 GeV, the scale the proton limit allows; it is hypercharge's line (its normalisation k = 3/5 and the hinge's
128) that crosses early.

## Verdicts for the established results
- H-139 (the couplings do not unify with Standard-Model content): reached on the machine's own inputs: with the light
  content on the roots and the hinge's 1/30, 1/128, 1/10 the three lines form a triangle (4.81 in 1/alpha); state
  "not evaded".
- H-140 (proton lifetime against the X roots): if the X roots sit at the alpha_1 = alpha_2 meeting with the meeting's
  coupling, the proton lives 6.5e22 years, against > 9e29: excluded. At this alpha_X the mode-independent limit
  needs M_X above 5.95e12 x (9e29/6.5e22)^(1/4) = 3.6e14 GeV, or the quark-lepton vertex forbidden (CRY-NEW-216's meeting
  rule): state "not evaded" for the meeting of alpha_1 and alpha_2.
- H-020: a unification scale and a proton lifetime are now stated; both fail. The running to 0.231 stays missing.

## Slips
- The first module read hbar from `physics.codata` inside `modem/`; `test_sides` failed it (the modem does not read
  the observer's data). hbar is now the caller's argument.
- The test went red on the import alone (the module did not exist); the assertions were then met at first run.

## Limits
- One loop, no thresholds: the top, W, Z and Higgs all light from M_Z up, the X roots, the ring roots, the fourth
  family and the other Higgs-shaped pairs all absent below the meeting. A two-loop run moves t by a few per cent, not
  4.8 in 1/alpha.
- The hinge's couplings are taken as the couplings at M_Z (config "alpha_reading", run 2538, for 1/128); alpha_W = 1/30
  and alpha_s = 1/10 are put-ins (weak_per_day, strong_per_day). With CRY-NEW-179's 9.2 for 1/alpha_3 the miss grows.
- tau ~ M_X^4/(alpha_X^2 m_p^5) is an order of magnitude: no hadronic matrix element, no mode, no mixing factors.
  The p -> e+ pi0 limit of H-140 is not in `particles.measured`; the mode-independent 9e29 years is the comparison.
- The Julian year (365.25 days) is a unit written in the module, not a measured value.
