# Run 2787: the neutron-proton step

Brief (17 Dec): the package's step m_n - m_p = 0.270 MeV (CODATA 2022: 1.29333251(38)) closes free neutron decay and
blocks the early universe (run 2772: n/p 0.74, Y_p 0.85). Find which piece is wrong and by how much; test whether the
down-up step is five electron masses for a reason in the structure; never fit.

## Searched first (registry.py find, seen.py; twice, different words)

- "neutron proton difference", "down up step", "isospin breaking", "quark light", "masses by mode", "freeze-out helium":
  nothing.
- "Cottingham": run 2760's lab notes only (the proton's EM self-energy, not used for the step).
- "neutron step", "CRY-NEW-171", "neutron decay": CRY-NEW-166 (run 2380: the step is no modem number; split as
  Delta_q - Delta_EM with the light from the roots, Delta_q = 1.562 near m_N/600), CRY-NEW-167 (run 2381: the light
  alpha hbar c/(3 sqrt2 u) from like quark pairs one raster step apart), CRY-NEW-168 (run 2382, withdrawn in part: k = 0
  table m_u = 0, m_d = m_e stands; the factor of three colours does not), CRY-NEW-169 (run 2383: one modem angle
  moves the step -3.7 to -2.3 per cent, at the old u), CRY-NEW-171 (hostile read: one quark changes, m_e - light, a
  failed reading), CRY-NEW-183/184 (the machine is charge symmetric; the step is the only source of its breaking),
  CRY-NEW-381 (run 2568: the PDG list, the step 0.270 against 1.293, -79 per cent), CRY-NEW-100 (neutron decay
  balances the drift f). No record has compared the two pieces with the lattice split (BMW) or the Cottingham
  estimate, or run the machine's step through the package's quark-mass running.

## Sources read at source (17 Dec)

- BMW: Borsanyi et al., Science 347 (2015) 1452, arXiv:1406.4088, Table 1 (n - p): total 1.51(16)(23), QCD
  2.52(17)(24), QED -1.00(07)(14) MeV; text: with the measured M_n - M_p, (M_n - M_p)_QCD/(M_n - M_p)_QED =
  -2.49(23)(29). The separation needs a convention (their ref. 17).
- Cottingham: Gasser, Leutwyler, Rusetsky, EPJC 80 (2020) 1121, arXiv:2008.05806, abstract: m_QED^(p-n) = 0.58 +-
  0.16 MeV, i.e. -0.58(16) MeV in m_n - m_p. (The brief named "Gasser-Leutwyler 1982 / Walker-Loud et al." for this
  number: GL 1982 gave 0.76(30) and Walker-Loud, Carlson, Miller 2012 gave 1.30(03)(47); the 0.58(16) is GLR 2020.)
- PDG (physics.data.pdg): m_u = 2.16(7), m_d = 4.70(7) MeV, MS-bar at 2 GeV; m_d - m_u = 2.54 = 4.97 m_e (a guide).
- CODATA 2022 (physics.data.codata): m_n - m_p = 1.29333251(38) MeV (the brief's 1.29333205 is CODATA 2018),
  m_e = 0.51099895069 MeV, so Q_beta = m_n - m_p - m_e = 0.78233 MeV.

## Predictions (written before the tests were run)

Slip, said plainly: the mode table (masses_by_mode for e|L, d|Qd, u|Qu under H_d and H_u) and the running factors
below were computed while reading the code, before these lines were written. The predictions for what was not yet
computed:

1. The pieces: QCD part m_e = 0.511 against BMW 2.52(29): miss by about 7 sigma; QED part
   -alpha m_N/(9 sqrt10) = -0.241 against BMW -1.00(16): about 5 sigma; against GLR's -0.58(16): about 2 sigma, just
   outside two errors. Both pieces too small, the QCD piece the larger miss (2.0 MeV of it).
2. The ratio of the pieces, -0.511/0.241 = -2.12, against BMW's -2.49(37): inside two errors (it would pass): both
   pieces short by about the same factor.
3. No mode reading gives 5 m_e: same-mode readings give 1 (k = 0) or 0; cross-mode ratios are 15 sqrt10 over the
   mode masses, phi^3 = 4.236 and 4.353 at most. Nothing in the ring of five gives a factor 5 that I can see.
4. The machine's m_d = m_e run as an MS-bar quark mass from a package scale to 2 GeV with the package's one-loop
   running: a factor 3 to 3.6 (meetings to Planck), so m_d - m_u = 1.5 to 1.85 MeV against PDG 2.54(10): fails
   everywhere; the factor 4.97 needs a scale above the Planck mass.
5. Cascade (line/27's freeze_out, not yet on cloud): with 0.270 MeV, n/p about 0.74, Y_p about 0.85 (run 2772); the
   textbook formula of test_bbn_targets gives Y_p about 0.8.

## Tests: red, then what is green (physics/tests/observer/particles/test_neutron_proton_step.py, LEVEL 1)

Slip in the order: the module physics.observer.particles.neutron_proton_step was written before the test module was
first run, so "red" was seen by running the test bodies with their expected-failure marks lifted (a scratch harness
replacing targets.expected_failure by the identity):

    GREEN test_the_ring_modes_give_e_d_and_u_one_mass_each_and_u_none_at_mode_zero
    GREEN test_the_down_up_step_is_one_electron_at_mode_zero_and_none_at_the_others
    GREEN test_the_two_pieces_stand_in_bmws_ratio
    RED   test_the_neutron_proton_step_is_codatas -> 0.2702575215412364
    RED   test_the_quark_piece_is_bmws_qcd_part -> 0.5109989506900001
    RED   test_the_light_piece_is_bmws_qed_part -> -0.24074142914876376
    RED   test_the_light_piece_is_the_cottingham_estimate -> -0.24074142914876376
    RED   test_a_ring_mode_reading_gives_the_pdgs_down_up_step -> 4.352501798965643
    RED   test_the_machines_step_run_to_two_gev_is_the_pdgs -> {m_b 0.555, m_Z 0.709, m_t(m_t) 0.736,
          alpha_1 = alpha_2 1.511, alpha_1 = alpha_3 1.579, alpha_2 = alpha_3 1.703, Planck 1.853}
    RED   test_the_free_neutron_decays_with_codatas_q_value -> -0.24074142914876362

Nothing was forced that turns a red green; the seven stay expected failures stating their targets (appendix B rows
added, LETTER_GROUPS "The quark and family masses", paper/counts.tex regenerated). The one green target is the ratio.

## Results

The pieces, in MeV (m_n - m_p = (m_d - m_u) - alpha hbar c/(3 sqrt2 u), u = 3 sqrt5 hbar/(m_N c) = 1.41 fm):

| piece | package | BMW 2015 | Cottingham (GLR 2020) | miss |
|---|---|---|---|---|
| QCD, m_d - m_u | +0.511 | +2.52(29) | (1.87(16) by subtraction) | 6.8 sigma, x 4.93 |
| QED, the light | -0.241 | -1.00(16) | -0.58(16) | 4.8 sigma (x 4.15); 2.1 sigma (x 2.4) |
| total | 0.270 | 1.51(28) | | CODATA 1.29333: -79 per cent |
| QCD/QED | -2.12 | -2.49(37) | | 1.0 sigma: GREEN |

Both pieces are too small, by about the same factor against BMW (hence the ratio holds); the QCD piece carries most
of the miss (2.01 of the 1.02 MeV net, the light's shortfall 0.76 offsetting part of it). The sign of the light is
right (the proton's own light is the larger).

Ring modes (prediction 3 held): e and d equal at every mode, u equal except none at k = 0; m_0 = 15 sqrt10 day units,
m_(+-2)^2, m_(+-1)^2 = 2250 (1/2 +- 1/sqrt5), m_2/m_1 = phi^3. Same-mode readings give 1 or 0 electrons. All 125 cross
readings: {-3.236, -0.764, -0.744, 0, 0.027, 0.028, 0.116, 0.230, 0.236, 0.744, 0.764,
0.770, 0.791, 0.973, 1, 1.0275, 2 phi = 3.236, 3.353, phi^3 = 4.236, 4.353}. No 5. The sums over the ring give no 5 either: sum over modes of m_d - m_u is the k = 0
term alone (1 electron); sum of squares d : u : e(k=0) = 3 : 2 : 1. So 5 m_e has no reason in the structure that I
found; the three colours (withdrawn, CRY-NEW-171) and the ring's five are the only small counts nearby, and neither
multiplies the step.

Running (prediction 4 held): factor m(2 GeV)/m(mu) at the package's one loop: m_b 1.085, Z 1.388, m_t(m_t) 1.440,
alpha_1 = alpha_2 2.957, alpha_1 = alpha_3 3.091, alpha_2 = alpha_3 3.332, Planck 3.625; the factor 4.97 needs a
scale above the Planck mass. Guide only: from the Planck mass the quark piece is 1.85 MeV, beside the measured step
less the Cottingham, 1.87(16); with the package's light the step is then 1.61 (+25 per cent). From alpha_1 = alpha_2:
1.511 - 0.241 = 1.270 (-1.8 per cent). Both are a choice of scale among seven, not forced: not put in.

Cascade (prediction 5 held; line/27's freeze_out, worktree of line/27, not yet on cloud; package couplings, no tau_n):

| step (MeV) | T_f | t_f | n/p freeze | n/p at 0.075 MeV | Y_p | textbook Y_p |
|---|---|---|---|---|---|---|
| package 0.270 | 0.836 | 1.07 s | 0.724 | 0.741 | 0.851 | 0.742 |
| CODATA 1.2933 | 0.785 | 1.22 s | 0.193 | 0.194 | 0.325 | 0.250 |

(The package-coupling run with CODATA's step gives 0.325 because the weak rates come from alpha_W = 1/30 and no
measured lifetime; the guard with tau_n gives 0.2469.) The step does not move in this run, so neither does the cascade.
For information only, other readings: 4.353 m_e less the light, 1.983: Y_p 0.022; run from alpha_1 = alpha_2, 1.270:
0.338; from Planck, 1.612: 0.148.

## Slips

- The module was written before the first test run; red was shown afterwards by running the bodies with their marks
  lifted (the order of test-driven physics was broken once, the reds are real).
- The brief named Gasser-Leutwyler 1982 for -0.58(16); read at source it is Gasser, Leutwyler, Rusetsky 2020 (1982
  gave 0.76(30)). The brief named CODATA 2018; the data module holds CODATA 2022.
- The record took CRY-NEW-569, which the night's fuzzing brief had reserved; the fuzzing's record is renumbered when
  it lands.

## Limits

- BMW's split is convention-dependent (their ref. 17); the QCD part of M_n - M_p and the MS-bar m_d - m_u are related
  by the isovector scalar charge (about 1), not equal by definition.
- The light uses alpha(0) and the like pairs at one raster step only; no magnetic or elastic (Cottingham) terms.
- The running is one loop; the electron is taken not to run.
- The brief's "Gasser-Leutwyler 1982 / Walker-Loud" for -0.58(16) was corrected to GLR 2020 (read at source).
