# run2130: is momentum kept, and is the motion the same in a moving frame, under rule D2? (7 Dec, discussion for debt CRY-1798, item 2)

Abbreviations: EIH = the first post-Newtonian (1PN) Einstein-Infeld-Hoffmann equations of motion, harmonic gauge, G = c = 1;
PN = post-Newtonian; eps = M/a (total mass over semi-major axis); mu = m1 m2/M (reduced mass); v_N = sqrt(M/a) (orbital speed scale);
q = m2/m1; e = eccentricity; V = v_cm, the speed of the boost.
Rules (all from sims/run2128/batch.py, read only): **D2** = B(c = 2, gm_dot = True), each body rides the other's static modem metric
Lorentz-boosted with the other's velocity, source m_j (1 - m_i/r), plus the leading-order term +4 m_i m_j/r^3 from the source's acceleration
(the rule under test, CRY-1797); **B0** = B(c = 0, gm_dot = False) (boosted field only); **static** = run2123's rule (no boost, no source factor,
no acceleration term; = batch.static_acc on the relative vector).

## Searched first
`registry.py find momentum centre of mass drift`, `find EIH momentum`, `find action reaction`, `find boost Lorentz precession`; `seen.py momentum conserved two-body`, `seen.py centre of mass`, `seen.py boost invariance EIH`.
- **CRY-1794** (computed, runs 2123/2124): the static rule's centre of mass drifted, 23x EIH's at q = 0.25, from a linear fit of the NEWTONIAN centre of mass; "suggests momentum not conserved at 1PN; not settled: the 1PN centre of mass was not used". This run uses the 1PN integrals.
- **CRY-1797** (computed, run 2128): D2 reproduces EIH's periastron advance at 1PN for every e and q (c* = 2.000 +- 0.002).
- **CRY-1798** (open debt): item 2 is "that momentum and the centre of mass are kept (the static rule drifted, CRY-1794)". This run is that item.
- **CRY-071** (open; Lean shape, a target spec only): the 1PN EIH Lagrangian is translation-invariant, Noether momentum conserved. Used here only as the textbook statement that the EIH system has a 1PN momentum; nothing in the tower is proven by it.
- **BOD-068 / STA-071** (old map): which writing keeps momentum, for two unequal bodies AT REST and at the first instant only (run 1232): with the forced amount the pulls cancel to 1e-10; other rules miss at first order. Nothing there on moving bodies or orbits.
- **run 2123 boost test** (`sims/run2123/boost.py`): v_cm = 0.3, equal masses; EIH itself moved by -18% (initial simultaneity neglected, contracted positions only); the static rule by +115%. Not quantified.
Nothing on file measures the 1PN momentum or a clean boost test for any boosted-field rule. New relative to CRY-1794: the 1PN integrals, orbit-averaging, three eps, three rules; relative to run 2123's boost test: lab data on a true lab simultaneity slice of the comoving solution, small V, and a direct worldline comparison.

## Tested
(a) For EIH, D2, B0, static: the 1PN harmonic-gauge EIH integrals (textbook; Blanchet, Living Rev. Rel. 17 (2014) 2, eq. (4.4) truncated at 1PN = the Noether integrals of the EIH Lagrangian)
  P = sum_a m_a v_a (1 + v_a^2/2 - m_b/(2r)) - (m1 m2/(2r)) (n.v1 + n.v2) n,
  G = sum_a m_a x_a (1 + v_a^2/2 - m_b/(2r)),  dG/dt = P,
  E = sum_a (m_a v_a^2/2 + 3/8 m_a v_a^4) - m1 m2/r + m1 m2/(2r) [3(v1^2 + v2^2) - 7 v1.v2 - (n.v1)(n.v2)] + m1 m2 M/(2 r^2).
Orbit-averaged over radial periods (window between successive periastra); per-orbit increments rotated into the periastron frame and averaged (a secular force fixed in the orbit frame adds up; oscillations cancel). Cases q = 0.25, 0.5; e = 0.3, 0.5; eps = 0.01, 0.005, 0.0025; 10 orbits.
(b) Boost test (see boost.py): EIH and D2, eps = 0.01, e = 0.3, q = 1 and 0.25, V = 0.02, 0.05, 0.1, 0.3.

## Predicted (sent to us before the run; verbatim)
- (a) Under D2, no secular drift of the 1PN momentum or centre of mass beyond EIH's own (numerical/2PN) level; B(c=0) (no source factor, no acceleration term) and the static rule do drift at 1PN.
- (b) At v_cm = 0.02 to 0.1, D2's change of precession equals EIH's within the noise; EIH's own Delta shrinks with v_cm (the 0.3 artifact was mostly the O(v^4) non-invariance of 1PN equations plus simultaneity).

## Expected scalings (by hand, before the sweep)
Newtonian momentum scale p_N = mu v_N ~ mu eps^(1/2). A force imbalance F_1 + F_2 of 1PN size is ~ mu (M/a^2) eps; one with a nonzero orbit average
(along the major axis, so ~ e) changes P per radial period T ~ 2 pi a^(3/2)/M^(1/2) by mu eps^(3/2), i.e. **D_P := |Delta P per orbit| / (mu v_N) ~ eps for a 1PN violation, ~ eps^2 for a 2PN one** (EIH's own truncation).
A rule whose own conserved momentum differs from EIH's P by a 1PN term with nonzero orbit average (gauge-like) shows, through precession (Delta varpi ~ 6 pi eps per orbit), a per-orbit increment ~ mu v_N eps * eps: also ~ eps^2. So the discriminator is the slope in eps: eps^1 = 1PN violation; eps^2 = 2PN or gauge.
Same for Q := G - int P dt (centre of mass moving uniformly with velocity P/E), normalised as a momentum: D_Q = |Delta Q per orbit|/(mu v_N T).
Boost (b), EIH's own floor: EIH is Lorentz-invariant only to 1PN; the residual is a 2PN force, O(V^2 eps) and O(V^4) relative to Newton. Change of precession relative: ~ c1 V^2 + c2 V^4/eps (if the V^4 piece is not pure Newtonian rescaling). At V = 0.3, eps = 0.01: V^2 = 0.09, V^4/eps = 0.8: the old -18% is of this size.

## By hand: the source factor's action/reaction imbalance
Static (velocity-free) 1PN parts of the acceleration of body i (n_ji the unit vector from j to i):
- D2: rides the field of m_j' = m_j (1 - m_i/r): -m_j'/r^2 + 4 m_j'^2/r^3 (isotropic Schwarzschild, beta = gamma = 1) plus the acceleration term +4 m_i m_j/r^3:
  a_i = n_ji [-m_j/r^2 + (m_i m_j + 4 m_j^2 + 4 m_i m_j)/r^3] + O(eps^3) = n_ji [-m_j/r^2 + (5 m_i m_j + 4 m_j^2)/r^3],
  **exactly EIH's static terms** (5 m1 m2/r^3 + 4 m2^2/r^3).
- Imbalance m_1 a_1 + m_2 a_2 (static part): source factor gives m1 m2 (m1 - m2)/r^3 n_21; the 4 m_j'^2 term gives 4 m1 m2 (m2 - m1)/r^3 n_21; the acceleration term 4 m1 m2 (m1 - m2)/r^3 n_21: total m1 m2 (m1 - m2)/r^3 n_21 = EIH's own static imbalance. In EIH that imbalance is cancelled in dP/dt by the time derivative of -sum_a m_a v_a m_b/(2r) - (m1 m2/(2r))(n.v1 + n.v2) n together with the velocity terms. So **the source factor's asymmetry is not a defect: it is the asymmetry EIH has, and P's 1PN corrections cancel it** (by hand; velocity parts checked numerically below, not by hand).
- static rule: static part -m_j/r^2 + 4 m_j^2/r^3, imbalance 4 m1 m2 (m2 - m1)/r^3 n_21, which P's corrections (built for EIH's m1 m2 (m1 - m2)) do not cancel: expect a 1PN drift ~ e (m1 - m2).

## Probe (probe.py, probe2.py; probe_out.txt, probe2_out.txt)
- EIH integrals validated (q = 0.25, e = 0.3, one orbit, RK4 8000 steps/orbit): max |P - P(0)|/(mu v_N) = 5.89, 6.01, 6.05 x eps^2 at eps = 0.01, 0.005, 0.0025 (the Newtonian sum m v: 0.153, 0.150, 0.148 x eps^1);
  max |E - E(0)|/E_N = 43, 44.5, 45.2 x eps^2; max |dG/dt - P|/(mu v_N) = 1.63, 1.70, 1.72 x eps^2. Conserved to O(eps^2) as the textbook says, dG/dt = P to O(eps^2). RK4 is not the floor (G_N vs P_N agree to 7e-10).
- **Found in the probe, before the sweep (computed):** along a Newtonian orbit (q = 0.25, e = 0.3) max |a_D2 - a_EIH| / (M/a^2) = 15.1, 15.3, 15.4 x eps^2 at eps = 0.01, 0.005, 0.0025. **D2's equations of motion are EIH's at 1PN, in the same coordinates; they differ only at 2PN.** B0: 2.45, 2.39, 2.36 x eps^1; static: 0.880, 0.878, 0.878 x eps^1 (both differ at 1PN).
  In boosted states (Newtonian orbit Lorentz-boosted by V) the difference is 2PN-sized also in V: 16 eps^2 at V = 0.02, ~ V^2 eps and V^4 terms at V = 0.1, 0.3 (both rules are only 1PN-accurate there; EIH's own truncation is of the same order).
  Consequence: (a) and (b) for D2 should follow from EIH at 1PN; the sweep tests it on the dynamics.
- Timing (one core): EIH 0.17 ms/step (K = 1); D2 0.57 (K = 1), 0.71 (K = 12); B0 0.68 (K = 12); static 0.21 (K = 12) ms/step.
- **Runtime estimate** (a): 4 rules x 80 000 steps (10 orbits x 8000), K = 12: EIH ~15 s, D2 ~57 s, B0 ~55 s, static ~17 s: about 2.5 min.
  (b): comoving runs K = 2 x 9 orbits x 12 000 steps and lab runs K = 8 x ~10 orbits x 12 000: about 1.5 min (EIH) + 3 min (D2): about 5 min.
- (b) extended before running (my choice, cheap): eps = 0.005 added beside 0.01 (to tell a 2PN residual, Delta/prec ~ V^2 independent of eps, from a 1PN preferred-frame term, Delta/prec ~ V^2/eps or V/sqrt(eps)), and the static rule as a positive control (a rule that breaks boost invariance at 1PN). New estimate: about 9 min. Smoke test (2.2 orbits, 4000 steps/orbit, in the scratchpad) ran clean.

## Results (a): momentum and centre of mass (sweep_a.py; sweep_a_out.txt, drift.json, drift_fits.json, dashboard_a.html). 2.5 min, as estimated.
Measure: orbit averages of P over radial periods (9 windows in 10 orbits), per-orbit increments rotated into the periastron frame and averaged:
D_P = |<R(-varpi_k) (<P>_(k+1) - <P>_k)>_k| / (mu v_N), the secular change of the 1PN momentum per orbit in units of the Newtonian momentum scale.
D_Q the same for Q = G - int_0^t P dt (Q constant iff dG/dt = P), per orbit, in units of mu v_N T. p = fitted power of eps over eps = 0.01, 0.005, 0.0025.
(The lab-frame linear-fit slope gives the same numbers to 10-25% at eps = 0.01 and to 1% at 0.0025: drift.json, DP_fit.)

| rule | q | e | D_P at eps = 0.01, 0.005, 0.0025 | p (D_P) | D_Q at eps = 0.01 ... 0.0025 | p (D_Q) |
|---|---|---|---|---|---|---|
| EIH | 0.25 | 0.3 | 5.50e-4, 1.40e-4, 3.52e-5 | 1.98 | 6.51e-5, 1.66e-5, 4.20e-6 | 1.98 |
| EIH | 0.25 | 0.5 | 1.77e-3, 4.29e-4, 1.06e-4 | 2.03 | 1.44e-4, 3.60e-5, 8.99e-6 | 2.00 |
| EIH | 0.5 | 0.3 | 2.98e-4, 7.57e-5, 1.91e-5 | 1.98 | 3.55e-5, 9.06e-6, 2.29e-6 | 1.98 |
| EIH | 0.5 | 0.5 | 9.59e-4, 2.32e-4, 5.72e-5 | 2.03 | 7.84e-5, 1.96e-5, 4.88e-6 | 2.00 |
| **D2** | 0.25 | 0.3 | 1.23e-3, 3.05e-4, 7.58e-5 | **2.01** | 6.47e-5, 1.66e-5, 4.19e-6 | 1.97 |
| **D2** | 0.25 | 0.5 | 3.61e-3, 8.46e-4, 2.05e-4 | **2.07** | 1.43e-4, 3.59e-5, 8.97e-6 | 2.00 |
| **D2** | 0.5 | 0.3 | 6.53e-4, 1.62e-4, 4.02e-5 | **2.01** | 3.53e-5, 9.03e-6, 2.28e-6 | 1.98 |
| **D2** | 0.5 | 0.5 | 1.91e-3, 4.47e-4, 1.08e-4 | **2.07** | 7.81e-5, 1.95e-5, 4.87e-6 | 2.00 |
| B0 | 0.25 | 0.3 | 3.40e-2, 1.66e-2, 8.22e-3 | **1.02** | 5.80e-5, 1.48e-5, 3.73e-6 | 1.98 |
| B0 | 0.25 | 0.5 | 7.94e-2, 3.79e-2, 1.85e-2 | **1.05** | 1.23e-4, 3.15e-5, 7.98e-6 | 1.98 |
| B0 | 0.5 | 0.3 | 1.93e-2, 9.32e-3, 4.59e-3 | **1.04** | 3.08e-5, 7.73e-6, 1.93e-6 | 2.00 |
| B0 | 0.5 | 0.5 | 4.47e-2, 2.12e-2, 1.03e-2 | **1.06** | 6.56e-5, 1.64e-5, 4.13e-6 | 2.00 |
| static | 0.25 | 0.3 | 1.19e-2, 6.20e-3, 3.18e-3 | **0.95** | 4.99e-5, 1.31e-5, 3.36e-6 | 1.95 |
| static | 0.25 | 0.5 | 2.80e-2, 1.42e-2, 7.17e-3 | **0.98** | 1.07e-4, 2.81e-5, 7.15e-6 | 1.95 |
| static | 0.5 | 0.3 | 6.45e-3, 3.41e-3, 1.76e-3 | **0.94** | 2.45e-5, 6.44e-6, 1.65e-6 | 1.95 |
| static | 0.5 | 0.5 | 1.51e-2, 7.79e-3, 3.96e-3 | **0.97** | 5.27e-5, 1.37e-5, 3.49e-6 | 1.95 |

The rows 'static' above are static_nodt (slip 1). run2123's rule exactly (sweep_a_static2123_out.txt): D_P = 1.22e-2, 6.27e-3, 3.19e-3 (p = 0.96) at q = 0.25, e = 0.3; 2.86e-2 ... 7.20e-3 (p = 1.00) at e = 0.5; 6.74e-3 ... 1.77e-3 (p = 0.96) and 1.58e-2 ... 3.99e-3 (p = 0.99) at q = 0.5; D_Q ~ eps^1.96-1.98; precession 0.579 of GR at q = 0.25, e = 0.3, eps = 0.01 (run2123: 0.576). At eps = 0.01, q = 0.25, e = 0.3 its D_P is 22 x EIH's (run2123's Newtonian centre-of-mass drift: 23 x).

- **D2 (computed): the 1PN momentum has no secular change at 1PN.** D_P scales as eps^2.01 to eps^2.07, the scaling of EIH's own 2PN truncation (eps^1.98 to 2.03); in units of eps^2 D2's coefficient is 2.0 to 2.2 times EIH's (12 vs 5.5 at q = 0.25, e = 0.3). Both are 2PN-sized: EIH's P is not the integral of either system beyond 1PN, and the orbit-frame increment also picks up 1PN gauge-like offsets turned by the precession (~ eps^2, see the scalings), so the 2PN coefficient carries no meaning here.
- **B0 and static (computed): P changes secularly at 1PN**, D_P ~ eps^0.94 to eps^1.06, 15 to 45 times EIH's at eps = 0.01 and 90 to 175 times at 0.0025. Larger for unequal masses (q = 0.25 about twice q = 0.5) and for larger e: the orbit-averaged imbalance lies along the major axis and grows with e, as expected by hand. This confirms CRY-1794's "suggests momentum is not conserved at 1PN" for the static rule with the 1PN integral, and adds that the boosted field alone (B0) does not keep it either.
- **Centre of mass:** D_Q ~ eps^2 for every rule (including B0 and static): dG/dt = P holds to 1PN for all four, so the centre of mass moves with the velocity P/M. Under EIH and D2 that velocity is constant to 1PN: **the centre of mass moves uniformly**. Under B0 and static the centre of mass accelerates at the 1PN rate of P (CRY-1794's drift, now seen as a change of P, not of the G-P relation).
- By-product (computed, drift.json dE): the 1PN energy E per orbit, relative to E_N = mu M/(2a): EIH 4.4e-7 -> 2.5e-9, D2 1.6e-6 -> 8.6e-9 (eps = 0.01 -> 0.0025, ~ eps^3.8, both 2PN or beyond); B0 9.1e-4 -> 1.0e-4 (~ eps^1.6), static 5.0e-4 -> 3.4e-5 (~ eps^1.9). B0 and static do not keep EIH's 1PN energy either; not pursued.
- Source-factor asymmetry, numerically: D2's static parts are EIH's (by hand above) and its full acceleration is EIH's to 2PN (probe); the sweep shows the asymmetric source factor costs nothing at 1PN. **Prediction (a) held**, with the remark that D2's 2PN residual is about twice EIH's.

## Slips (as they happened)
1. **The first 'static' rule was not run2123's rule.** `static_rule_acc` (batch.static_acc on the relative vector) is the geodesic of the other body's static metric with the metric's time change through the source's motion DROPPED (Christoffels with d_t g set to zero). run2123's Hamiltonian H_a = N_b sqrt(m_a^2 + p_a^2/psi_b^4) with x_b(t) moving includes it. Caught by the rest precession: 0.41 of GR at q = 0.25 against run2123's 0.576. The extra term (by hand, for g_00 = -N^2, g_ij = A delta_ij, d_t = -v_b . grad):
   a_extra = v_a [ d_t N/N - d_t A/A + v_a^2 d_t A/(2 N^2) ] (about +6 v_a (v_b . grad u) at 1PN).
   Added as `static2123_acc` (key 'static' in rules.py); agrees with run2123's Hamiltonian flow to 1e-9 at random states and gives 0.5788 of GR at q = 0.25, e = 0.3, eps = 0.01 (run2123: 0.576). The first rule is kept as 'static_nodt' (in drift.json and boost.json it is labelled 'static'; summarize.py relabels it). Both drift at 1PN; the conclusions do not change.
   Note for run2128's family (not acted on): batch.B_acc likewise drops the time change of the boosted metric, and puts back only its leading part through gm_dot. D2 is EIH at 1PN anyway (probe), so nothing here depends on it.
2. The run2123-rule boost run crashed when its q = 0.25, V = 0.3 lab binary blew up (the bodies met); the script now records a blown-up case, and the dashboard tolerates such rows; rerun.
3. Beyond the brief (my choice, said before running): eps = 0.005 in (b), the static rules as positive controls in (b), the energy E in (a), and a local check of boost invariance (boost_local.py).

## Results (b): the clean boost test (boost.py; boost_out.txt, boost.json, boost_table.md, dashboard.html; boost_local.py)
Method as in the brief: lab data on the lab slice t = 0 from the comoving solution (each body at its own comoving time t'_a = -V x'_a, cubic Hermite interpolation with the rule's own accelerations), Lorentz-transformed; lab evolution with the same rule (dt_lab = gamma dt'); both worldlines back to the comoving frame, Hermite-interpolated onto the comoving run's grid; batch.run's periastron estimator on both, over the same window and the same periastra (9 orbits). Delta = (precession boosted - precession at rest)/precession at rest; noise = std over orbits / sqrt(n). Also max |rel_boosted - rel_rest|/a, the worldline deviation of the relative vector (an invariant rule gives zero).

Local check first (boost_local.py, boost_local_out.txt; eps = 0.01): the rule's acceleration at the lab state against the second lab-time derivative of the Lorentz-transformed comoving worldline, in units of M/a^2:
| rule | q = 1, V = 0.02 | q = 1, V = 0.1 | q = 0.25, V = 0.02 (body 1, body 2) | q = 0.25, V = 0.1 |
|---|---|---|---|---|
| EIH | 1.5e-5 | 3.4e-4 | 6.1e-6, 2.4e-5 | 1.4e-4, 5.3e-4 |
| D2 | 6.4e-6 | 1.5e-4 | 4.1e-6, 4.1e-6 | 9.9e-5, 9.9e-5 |
| static (run2123's metric, no d_t) | 4.5e-4 | 2.8e-3 | 4.2e-5, 1.6e-3 | 6.7e-4, 8.4e-3 |
EIH and D2 are boost-invariant up to 2PN-sized residuals (~ V eps^(3/2), V^2 eps); D2's residual is 2 to 6 times smaller than EIH's. The static metric misses at 1PN (~ V eps^(1/2)).

Random states (probe3.py, probe3_out.txt; 2000 draws per eps, q uniform in [0.05, 1], r in [0.5, 2]/eps, velocities Gaussian ~ sqrt(eps), any directions): |a_D2 - a_EIH|/(M/r^2) has median 8.2, 8.4, 8.4, 7.7 x eps^2 at eps = 0.01, 0.005, 0.0025, 0.00125. B0 and run2123's static rule differ from EIH at eps^1. **D2 = EIH + O(2PN) as equations of motion, in the same (harmonic) coordinates, for any masses and velocities** (computed; not done by hand for the velocity terms).

Boost table (from boost_table.md; eps = 0.01 and 0.005, e = 0.3, 9 orbits; Delta = change of precession / precession at rest):
| rule | eps | q | V = 0.02 | 0.05 | 0.1 | 0.3 | Delta/(V^2) at V = 0.02 |
|---|---|---|---|---|---|---|---|
| EIH | 0.01 | 1 | -5.78e-4 (+-2e-6) | -3.63e-3 | -1.47e-2 | -0.162 | -1.44 |
| D2 | 0.01 | 1 | -3.32e-4 (+-4e-5) | -2.08e-3 | -8.42e-3 | -0.088 | -0.83 |
| EIH | 0.005 | 1 | -4.97e-4 (+-2e-6) | -3.14e-3 | -1.30e-2 | -0.176 | -1.24 |
| D2 | 0.005 | 1 | -3.79e-4 (+-2e-5) | -2.38e-3 | -9.64e-3 | -0.101 | -0.95 |
| EIH | 0.01 | 0.25 | -2.22e-3 (+-2e-4) | -7.03e-3 | -1.74e-2 | +0.010 (+-0.046) | -5.5 |
| D2 | 0.01 | 0.25 | -1.07e-3 (+-9e-5) | -3.46e-3 | -9.64e-3 | -0.069 | -2.7 |
| EIH | 0.005 | 0.25 | -1.17e-3 (+-1e-4) | -4.28e-3 | -1.21e-2 | -0.047 (+-0.034) | -2.9 |
| D2 | 0.005 | 0.25 | -6.10e-4 (+-5e-5) | -2.44e-3 | -7.98e-3 | -0.070 | -1.5 |
| static (run2123) | 0.01 | 1 | +5.21e-3 | +3.24e-2 | +0.128 | +1.19 | +13.0 |
| static (run2123) | 0.005 | 1 | +1.01e-2 | +6.32e-2 | +0.250 | +1.97 | +25.3 |
| static (run2123) | 0.01 | 0.25 | +0.34 (+-0.08) | +1.66 | +2.37 | blew up | |
| static (run2123) | 0.005 | 0.25 | +0.21 (+-0.05) | +1.63 | +4.99 | blew up | |
(static_nodt in boost_table.md: +206 V^2 at eps = 0.01, +403 V^2 at 0.005, q = 1.) Worldline deviation max |rel_b - rel|/a at V = 0.02, eps = 0.01: EIH 4.3e-3 (q = 1), 5.8e-2 (q = 0.25); D2 1.2e-3, 1.6e-2; static 0.12, 0.31.

Reading of the table:
- **The scaling separates the orders.** A 1PN preferred-frame term (a force ~ V v or V^2 times Newton's) changes the precession, itself of size eps, by Delta ~ V^2/eps or V/sqrt(eps): it grows as eps falls. A 2PN residual (V^2 eps, V eps^(3/2) times Newton's) gives Delta ~ V^2 or V sqrt(eps): constant or shrinking as eps falls.
- **EIH (textbook: Lorentz-invariant at 1PN):** q = 1: Delta = -1.44 V^2 (eps = 0.01), -1.24 V^2 (0.005), the same at V = 0.02, 0.05, 0.1: a 2PN residual, independent of eps, as expected. q = 0.25: larger at small V (an odd-in-V piece, ~ V sqrt(eps), which symmetry removes at q = 1), and it shrinks as eps falls (-2.2e-3 -> -1.2e-3 at V = 0.02): 2PN.
- **D2 (computed): no 1PN preferred frame.** q = 1: Delta = -0.83 V^2, -0.95 V^2: the same V^2 law, eps-independent, coefficient 0.58 to 0.77 of EIH's. q = 0.25: shrinks as eps falls (-1.07e-3 -> -0.61e-3 at V = 0.02), half of EIH's. Its worldlines stay 3 to 4 times closer to the comoving solution than EIH's, and its local residual is 2 to 6 times smaller (D2 is built from exact boosts; EIH is a truncated expansion).
- **run2123's static rule (positive control): a 1PN preferred frame.** q = 1: Delta = 13.0 V^2 at eps = 0.01, 25.3 V^2 at 0.005: Delta = 0.13 V^2/eps (doubles when eps halves). At V = 0.3, eps = 0.01: +119% (run2123: +115%); the measurement sees a 1PN violation at once.
- **run2123's -18%:** with a true lab slice, EIH still changes by -16.2% at V = 0.3 (eps = 0.01) and -17.6% (0.005). So the old artifact was NOT mostly simultaneity: it is EIH's own 2PN non-invariance, -1.45 V^2 = -13% from the V^2 eps force terms, the rest from higher powers of V (the coefficient grows to -1.80 at V = 0.3).

## Predictions against results
- (a) "Under D2, no secular drift of the 1PN momentum or centre of mass beyond EIH's own (numerical/2PN) level; B(c=0) and the static rule do drift at 1PN": **held.** D2: D_P ~ eps^2.01-2.07 (EIH eps^1.98-2.03), centre of mass uniform to 1PN; the coefficient of D2's 2PN residual is 2.0 to 2.2 times EIH's (both 2PN; not a 1PN effect). B0 and static (both versions): eps^0.94-1.06, 1PN.
- (b) "At v_cm = 0.02 to 0.1, D2's change of precession equals EIH's within the noise": **failed as stated.** The noise (1e-6 to 1e-4) is far below the difference: D2's change is 0.58 to 0.77 of EIH's at q = 1 and about half at q = 0.25. Both are 2PN (V^2 and eps-independent, or shrinking with eps), and the rules differ at 2PN, so they need not agree; the test the prediction stood for (no 1PN preferred frame in D2) passed, with the static rule as the positive control. "EIH's own Delta shrinks with v_cm": **held** (as V^2 at q = 1). "(the 0.3 artifact was mostly the O(v^4) non-invariance plus simultaneity)": **failed in its detail**: simultaneity was a small part (-18% old, -16% clean), and the leading term is O(V^2 eps) in the force (Delta ~ V^2), not O(V^4); V^4 adds about a fifth at V = 0.3.

## Labels
- Textbook: the 1PN EIH integrals P, G, E and dG/dt = P; EIH's Lorentz invariance at 1PN; PPN preferred-frame effects (for the static rule; our reading).
- Known, our reading: the scalings (D_P ~ eps for a 1PN violation, eps^2 for 2PN; Delta ~ V^2/eps vs V^2).
- New to us (computed): D2's equations of motion are EIH's at 1PN in the same coordinates, any masses and velocities (|a_D2 - a_EIH| ~ 8 eps^2 M/r^2); D2 keeps EIH's 1PN momentum, centre-of-mass motion and energy to 2PN; D2 has no 1PN preferred frame, and its boost residual is smaller than EIH's; the B0 rule and run2123's static rule break momentum conservation at 1PN (D_P ~ 2 to 8 eps), and the static rule has a 1PN preferred frame, Delta = 0.13 V^2/eps at q = 1, e = 0.3. By hand: the static parts of D2 equal EIH's, so the source factor's action/reaction asymmetry is EIH's own (m1 m2 (m1 - m2)/r^3), cancelled by P's 1PN corrections.

## Limits
One round; 9 to 10 orbits; eps down to 0.0025 in (a) and 0.005 in (b); e = 0.3 only in (b). The 2PN coefficients (D2's drift 2x EIH's, its boost residual 0.6x) are not interpreted: EIH is truncated at 1PN, so neither 2PN residual is "right". The orbit-frame increment estimator is my construction (checked against a lab-frame linear fit: same to 10-25% at eps = 0.01, 1% at 0.0025). Point masses, planar orbits, RK4. D2 itself is a reading (CRY-1797): the boosted instantaneous field with the time change put back only at leading order (gm_dot); the full time-dependent geodesic is run2129's job, not touched here.

## Runtime
(a) 2.5 min (estimate 2.5 min) + 33 s for run2123's rule. (b) 9.6 min for EIH, D2 and static_nodt at two eps (estimate after the extension: about 9 min) + 3 min for run2123's rule (run twice because of slip 2). Probes about 1 min. One core.

## Files
rules.py (rules incl. static2123_acc, driver, integrals, estimator), dash.py, probe.py/probe2.py/probe3.py (+ _out.txt), sweep_a.py -> sweep_a_out.txt, drift.json, drift_fits.json, dashboard_a.html, progress_a.json; sweep_a.py static _static2123 -> sweep_a_static2123_out.txt, drift_static2123.json, drift_fits_static2123.json; boost.py -> boost_out.txt, boost.json, dashboard.html, progress.json; boost.py static _static2123 -> boost_static2123_out.txt, boost_static2123.json, dashboard_static2123.html; boost_local.py -> boost_local_out.txt; boost_diag.py (diagnostic of deviation growth, 3 orbits, scratch); summarize.py -> boost_table.md.
