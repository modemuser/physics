# run2209: deformed nuclei from the walk's control B: Nilsson levels, deformed Strutinsky, ground-state shapes

Nothing but the work. This run deforms run 2206's
share well and redoes the Strutinsky sum at every shape. **Everything here is a GUIDE (exploring), not a result.**

**Short answer.** The walk's control B gets the deformed nuclei's shapes right. With one put-in energy unit and the
textbook liquid drop, the minimum of E(beta2, beta4) lands at:

- rare earths Gd to Yb: beta2 = 0.27 to 0.30 (mean 0.287), all prolate;
- actinides Th to Cm: beta2 = 0.21 to 0.24 (mean 0.229), all prolate, rising from Th to Cm;
- doubly magic O-16, Ca-40, Sn-132 and Pb-208: beta2 = 0.

The textbook values (FRDM-like, from memory) are about 0.28 and 0.23. The sign of beta4 also follows the textbook
trend: + in Gd, 0 in Er, - in Yb, and + in the actinides.

The deformation energy gained is large: 10 to 18 MeV in the rare earths and 4 to 14 MeV in the actinides at
c_hw = 490.7 MeV per walk unit, and about twice that at the tie. This run has no pairing, which takes some of it back.
Two misses:

- The Nilsson diagram's Z = 100 deformed gap is not there at beta4 = 0. A gap at Z = 102 appears instead, with
  Z = 108 at beta2 = 0.3.
- N = 152 is the largest gap at beta2 = 0.30 but not at 0.25.

Over the whole chart (642 even-even nuclei, beta4 = 0), one scale on the deformed microscopic energy does two things:

- it takes the chart formula from 1.746 to 1.647 MeV, and cuts its signed misses at N or Z = 50 (+2.72 -> +1.68) and
  82 (+1.96 -> +0.94), but worsens N = 126 and the rare earths;
- it takes the textbook five terms from 2.265 to 1.511 MeV. The spherical term reached only 1.811 on the same nuclei.

That is a lead for the chart, not an update: one more fitted number, outside the no-loss rule. 90% of the nuclei come
out deformed, too many, since there is no pairing.

## Searched first

- `registry.py find` with: deformation nucleus; Nilsson deformed; quadrupole deformation beta2; rare earth actinide;
  shell correction deformed; liquid drop deformation energy; Bohr-Wheeler fission surface Coulomb. 0 records each.
- `seen.py deformation`, `seen.py Nilsson`, `seen.py Bohr-Wheeler`. These find only the old map's CRY-158 and the
  CRY-476..493 archive: a Lean target file with the ellipsoid's surface and Coulomb second derivatives 4/5 and -2/5, and
  an FCC12 Bohr-Wheeler fission. That is old-map Target spec, not built on.
- No deformed single-particle spectrum and no deformed Strutinsky energy exists on either map.
- Read: run 2206 (lab_notes, solver.py, run.py; CRY-2019, CRY-2020), run 2200's record draft (CRY-2012..2014), and
  `src/python/physics/nucleus.py` and `src/python/physics/tests/test_nucleus.py` (CRY-1869).

## Tested

1. **Deformed well.** Run 2206's well unchanged (r0 = 24/100^(1/3), a = 2.4, D = 0.10, g_v/g_s = 0.8, isospin 33/51),
   with its radius made $R(\theta) = c\,R_0\,(1 + \beta_2 Y_{20} + \beta_4 Y_{40})$. The constant c keeps the volume:
   $\tfrac12\int_{-1}^{1}(R/R_0)^3\,d\mu = 1$. The Coulomb field in the single-particle well stays spherical (put in).
2. **Basis.** Run 2206's own spherical eigenstates, one set per kappa (l <= 15, 56 k points). States below
   E_cut = 0.10 walk units are kept (about 930 states in all). Their radial upper and lower functions are
   $u_n(r) = \sum_k C_{kn}\,s_k\,a_k\,j_l(kr)$ and $w_n(r) = S_\kappa \sum_k C_{kn}\,s_k\,b_k\,j_{\bar l}(kr)$.
   The deformation is expanded as $\delta f(r,\mu) = \sum_{\lambda\ \mathrm{even}\,\le 16} f_\lambda(r)\,P_\lambda(\mu)$.
   Blocks of Omega and parity:
   $$H_{n\kappa,n'\kappa'} = E_n\delta + \sum_\lambda \langle\Omega_\kappa|P_\lambda|\Omega_{\kappa'}\rangle
     \int r^2 dr\,[\,c_S\,u_n u_{n'} + c_D\,w_n w_{n'}\,] f_\lambda(r),$$
   with $c_S = -(g_s - g_v)$ and $c_D = g_s + g_v$. Levels above the cut stay spherical.
   - The lower component has $\sigma\cdot\hat p$'s angular structure. Run 2206 shows the step's generator carries
     $n\cdot\alpha$, and the lbar assignment forces this. So its angular density is pointwise equal to the upper
     one's, $(\sigma\cdot\hat r\,\Omega_\kappa)^\dagger(\sigma\cdot\hat r\,\Omega_{\kappa'}) = \Omega_\kappa^\dagger\Omega_{\kappa'}$.
   - The relative sign $S_\kappa = -1$ ($j = l + 1/2$), $+1$ ($j = l - 1/2$) comes from
     $\sigma\cdot p = -i\,\sigma\cdot\hat r(\partial_r - \sigma\cdot L/r)$.
3. **Strutinsky.** Run 2206's function, imported unchanged: gamma = 1.1 hw(A), order 6, Kruppa's subtraction with the
   free or Coulomb-only reference. Each deformed level is twofold. No pairing.
4. **Liquid drop.** Sharp surface. Myers and Swiatecki's $a_s = 17.944$ MeV, $\kappa_s = 1.7826$ and $a_c = 0.7053$ MeV
   (textbook, from memory; put in):
   $$E_{LD,def} = a_s(1-\kappa_s I^2)A^{2/3}(B_s - 1) + a_c\,Z^2A^{-1/3}(B_c - 1).$$
   $B_s$ is the exact surface area of the shape. $B_c$ is exact: a double Legendre sum with the closed-form radial
   integral $I_L(a,b)$, converged to 1e-7 at L = 40.
5. **Energy.** $E(\beta_2,\beta_4) = c\,\delta E_{shell}(\beta_2,\beta_4) + E_{LD,def}$, with two units, both put in:
   - $c_{hw} = 41\,\mathrm{MeV}/(hw_{100}\,100^{1/3}) = 490.7$ MeV per walk unit (the well's hw(A) matched to the
     textbook's $41A^{-1/3}$);
   - the tie, 938.92 MeV.

   Grid: beta2 from -0.30 to 0.50 in steps of 0.05, with parabolic refinement in beta2; beta4 in
   {-0.08, -0.04, 0, 0.04, 0.08, 0.12}.
6. **Nilsson diagrams.** beta2 from -0.3 to 0.5 in steps of 0.025, beta4 = 0, for A = 166 (Er) and A = 252 (Fm),
   neutrons and protons (`nilsson.svg`, `nilsson.json`, `out_nilsson.txt`, `out_gap_ranks.txt`).
7. **Chart (part 4).** All 642 measured even-even nuclei with Z, N >= 8, at beta2 in
   {-0.2, -0.1, 0, 0.1, 0.2, 0.25, 0.3, 0.35, 0.4} and beta4 = 0. Their deformation gain is correlated with
   nucleus.py's misses (measured less formula; the measured table is read as test_nucleus.py does).

## Checks (out_check.txt, out_check_sign.txt)

- **Spherical limit.** For Pb-208 and Sm-154, neutrons and protons, the levels equal run 2206's to 6e-16, and dE
  equals run 2206's shells.npz to every printed digit (Pb-208 -0.009829 / -0.010224; Sm-154 +0.013596 / +0.009886).
- **Angular factors.** These equal the 3j formula up to a per-kappa sign convention, which cancels. The lambda = 0
  factor is the identity to 1e-14.
- **Symmetry limits** at beta2 = 0.3, beta4 = 0.05:
  - With Delta = 0, the deformed spectrum has exact spin doublets (median partner gap 1e-17).
  - With Sigma = 0, it has exact pseudospin doublets (median 5e-17).
  - Unpaired levels are the Lambda = 0 singlets and the top of the l <= 15 basis.
- **Convergence** (U-238, beta2 = 0.4, beta4 = 0.08):
  - lambda_max 12 against 16 against 20: dE moves 5e-6.
  - cut 0.06 / 0.10 / 0.16: +0.00867 / +0.00903 / +0.00923, a drift of 2e-4 walk units (0.1 MeV at c_hw) per step.
    It is zero at beta = 0 by construction.
- **Liquid drop factors** agree with second order at small beta2 ($B_s = 1 + \tfrac25\alpha^2$,
  $B_c = 1 - \tfrac15\alpha^2$, $\alpha^2 = 5\beta_2^2/4\pi$). For example, beta2 = 0.05: 1.000396 against 1.000398.
- **Slip, found and fixed.** The intended control for the sign $S_\kappa S_{\kappa'}$ (remove it in the pseudospin
  limit) was uninformative. With Sigma = 0 the sign is a change of basis signs, so the spectrum is identical, as seen.
  `check_sign.py` tests it with the full well instead. The sign matters: U-238's dE at beta2 = 0.3 moves from
  +0.004314 to +0.003470, about 0.4 MeV at c_hw. The sign used is the one derived (point 2), not one picked by its
  effect.

## Predicted (predictions.md, written before any deformed level was computed) against found

| | predicted | found | |
|---|---|---|---|
| P0 spherical limit, symmetry limits | exact | 6e-16; doublets to 1e-17 | held |
| P1 N = 152 among the top 3 gaps for 140-160 at beta2 = 0.25 (55%) | yes | rank 6 at 0.25; rank 3 at 0.20; **rank 1 at 0.30** (0.65 MeV at c_hw) | failed as stated (held 0.05 higher) |
| P1 Z = 100 among the top 3 for 90-110 at beta2 = 0.25 (50%) | yes | rank 10 of 11; the gap sits at **Z = 102** (0.20-0.25) and **Z = 108** (rank 1 at 0.30) | failed |
| P1 pattern | high-j intruders fan out; low-Omega down-sloping on the prolate side | seen (nilsson.svg) | held |
| (not predicted) | | N = 162 is the largest gap for 156-170 at beta2 = 0.20, 0.25 and 0.30; rare-earth N = 98 and 104 rank 2 and 3 at 0.30 | |
| P2 rare earths beta2 0.22-0.40, mean 0.30 +- 0.05 | | 0.269-0.299, mean **0.287** | held |
| P2 actinides 0.18-0.32, mean 0.25 +- 0.05 | | 0.210-0.243, mean **0.229** | held |
| P2 doubly magic abs(beta2) <= 0.05 | | 0.000 for all four | held |
| P2 all prolate | | all prolate | held |
| P2 tie: beta2 within 0.05 of c_hw | | 20 of 21 deformed; Dy-162 0.271 against 0.326 | held but for one |
| P3 gain, c_hw: rare earths 5-15, actinides 4-12 MeV | | rare earths 9.8-18.0 (mean 13.9); actinides 4.3-14.4 (mean 9.1) | held in the mean, too high at the top (Yb, Cm) |
| P3 tie about twice | | rare earths 29.6, actinides 19.9 mean | held |
| P4 beta4: + at Gd/Dy, <= 0 at Yb; actinides + (50%) | | Gd +0.08/+0.04, Dy +0.04, Er 0, Yb -0.04; Th-Cm +0.04 to +0.12 | held |
| P5 gain against the formula's residual, rare earths | r ~ -0.3 | -0.50 (150-190); -0.61 (100-149) | held (stronger) |
| P5 overall | near 0 | -0.02 (gain); but E_micro(min) +0.40 | held for the gain |
| P5 no repair of +2.7 at 50 and +1.9 at 82 | no repair | with one s on E_micro: +2.72 -> +1.68 and +1.96 -> +0.94 (signed) | **failed**: partly repaired |
| P5 control: textbook five + s E_micro | 1.6-1.9 MeV | **1.51** (spherical 1.81) | held, better than predicted |
| (not predicted) deformed share | | 90% with abs(beta2) >= 0.1 | too many (no pairing) |

## Results (out_set.txt, out_nilsson.txt, out_gap_ranks.txt)

**Ground states.** beta2 and beta4 at the minimum, and the gain E(0) - E(min) in MeV. The textbook beta2 is from
memory and NOT checked against a source: first the B(E2)-derived value, then the FRDM-like value.

| nucleus | dE_sph (walk) | c_hw: beta2, beta4, gain | tie: beta2, beta4, gain | textbook beta2 |
|---|---|---|---|---|
| O-16 | -0.0121 | 0, 0, 0 | 0, 0, 0 | 0 |
| Ca-40 | -0.0120 | 0, 0, 0 | 0, 0, 0 | 0 |
| Sn-132 | -0.0195 | 0, 0, 0 | 0, 0, 0 | 0 |
| Pb-208 | -0.0201 | 0, 0, 0 | 0, 0, 0 | 0 |
| Sm-154 | +0.0235 | 0.262, +0.08, 9.1 | 0.282, +0.12, 21.4 | 0.34; 0.27 |
| Gd-156 | +0.0236 | 0.269, +0.08, 9.8 | 0.276, +0.08, 21.9 | 0.34; 0.27 |
| Gd-158 | +0.0270 | 0.278, +0.04, 11.3 | 0.279, +0.08, 24.8 | 0.35; 0.28 |
| Dy-162 | +0.0312 | 0.271, +0.04, 12.6 | 0.326, +0.08, 27.8 | 0.34; 0.28 |
| Dy-164 | +0.0322 | 0.299, +0.04, 13.6 | 0.327, +0.08, 29.3 | 0.35; 0.29 |
| Er-166 | +0.0325 | 0.295, 0, 13.8 | 0.303, 0, 28.9 | 0.34; 0.28 |
| Er-168 | +0.0325 | 0.299, 0, 13.6 | 0.307, 0, 28.6 | 0.34; 0.28 |
| Yb-172 | +0.0348 | 0.292, -0.04, 15.0 | 0.303, -0.04, 31.7 | 0.33; 0.28 |
| Yb-174 | +0.0374 | 0.295, -0.04, 17.1 | 0.304, -0.04, 35.7 | 0.33; 0.28 |
| Yb-176 | +0.0387 | 0.286, -0.04, 18.0 | 0.305, -0.08, 38.0 | 0.31; 0.27 |
| Th-232 | +0.0162 | 0.219, +0.08, 4.4 | 0.219, +0.12, 12.3 | 0.26; 0.21 |
| U-234 | +0.0135 | 0.210, +0.12, 4.3 | 0.211, +0.12, 12.4 | 0.27; 0.22 |
| U-236 | +0.0151 | 0.220, +0.08, 4.7 | 0.215, +0.12, 12.5 | 0.28; 0.22 |
| U-238 | +0.0158 | 0.231, +0.08, 5.0 | 0.221, +0.12, 12.0 | 0.29; 0.23 |
| Pu-240 | +0.0224 | 0.219, +0.08, 9.6 | 0.220, +0.08, 20.6 | 0.29; 0.23 |
| Pu-242 | +0.0225 | 0.230, +0.08, 9.8 | 0.232, +0.08, 21.1 | 0.29; 0.24 |
| Pu-244 | +0.0239 | 0.243, +0.04, 10.6 | 0.232, +0.08, 21.7 | 0.29; 0.24 |
| Cm-244 | +0.0275 | 0.238, +0.08, 13.9 | 0.239, +0.08, 28.7 | 0.30; 0.23 |
| Cm-246 | +0.0289 | 0.242, +0.04, 14.4 | 0.241, +0.08, 29.1 | 0.30; 0.24 |
| Cm-248 | +0.0294 | 0.239, +0.04, 14.3 | 0.241, +0.04, 28.5 | 0.30; 0.24 |
| Fm-254 | +0.0337 | 0.235, 0, 16.8 | 0.236, 0, 32.9 | ~0.25 (FRDM-like, memory) |

- The shell energy at the minimum (c_hw) is -2.8 to +1.1 MeV for the deformed nuclei, against +6.6 to +19.0 MeV
  spherical. Deformation turns run 2206's large positive mid-shell term into a near-zero one. This is the "standard
  reason" named in run 2206, now computed.
- The doubly magic nuclei are stiff: Pb-208 rises by 5.2 to 6.2 MeV at beta2 = -+0.1, and Sn-132 by 2.9 to
  3.2 MeV.
- U-238 has a shallow minimum: only 2.6 MeV at beta4 = 0, and 5.0 MeV at beta4 = +0.08. The Th-U group has the
  smallest gains (4.3 to 5.0 MeV). Pu and Cm have 10 to 14 MeV.
- The c_hw and tie minima agree in beta2 to within 0.01 for 15 of the 21 deformed nuclei, to within 0.02 for 19, and
  to within 0.05 for 20. The exception is Dy-162 (0.271 against 0.326). The tie tends slightly larger. **The shapes
  hardly depend on the unit**, because the shell term dominates the liquid drop's stiffness at both units.

**Nilsson diagrams.** These are the levels against beta2 at beta4 = 0 (`nilsson.svg`). The high-j intruders fan out
as in the textbook diagrams. Gaps from out_gap_ranks.txt, at c_hw:

| gap | beta2 | size, rank in its window |
|---|---|---|
| N = 152 | 0.30 | 0.65 MeV, rank 1 |
| N = 162 | 0.20 to 0.30 | rank 1 throughout |
| Z = 108 | 0.30 | 0.97 MeV, rank 1 |
| Z = 102 | 0.20 to 0.25 | rank 1 |
| Z = 100 | any | no gap |
| N = 98 and N = 104 (rare earths) | 0.30 | rank 2 and rank 3 |

The deformed gaps sit about 0.05 higher in beta2 than the textbook's ~0.25, from memory. The Z = 100 gap of
Woods-Saxon calculations needs beta4 and beta6 (from memory). It was not looked for with beta4 != 0 here.

**Chart (part 4).** All 642 measured even-even nuclei with Z, N >= 8; beta4 = 0; beta2 on 9 points; c_hw
(out_chart.txt, out_chart_regions.txt). Here $E_{micro} = c\,\delta E_{shell}(\beta_{min}) + E_{LD,def}(\beta_{min})$, and
the residual is measured less the formula of nucleus.py (CRY-1869). On this subset the formula's mean miss is
1.746 MeV.

- **Too many deformed.** 90% of the nuclei come out with |beta2| >= 0.1 (N = 126: 0%; N or Z = 82: 39%). Real nuclei
  have fewer: from memory roughly half of the even-even ones. This is the expected effect of the missing pairing.
- **The gain** E(0) - E(min) hardly correlates with the formula's residual overall (r = -0.02). It correlates
  negatively in 100-149 (-0.61) and 150-190 (-0.50), and positively above 208 (+0.61).
- **E_micro itself** correlates with the residual at r = +0.40 overall: +0.84 in 100-149, +0.70 in 150-190.
- **One scale s (linear least squares, outside the no-loss rule):**

| region | n | formula | formula + s(-E_micro), s = 0.290 | textbook five | five + s(-E_micro) |
|---|---|---|---|---|---|
| all | 642 | 1.75 (+0.06) | **1.65** (+0.21) | 2.27 | **1.51** |
| N or Z = 50 | 28 | 2.72 (+2.72) | 1.70 (+1.68) | 3.66 | 1.37 |
| N or Z = 82 | 31 | 2.40 (+1.96) | 2.15 (+0.94) | 4.23 | 1.55 |
| 150-190 | 139 | 1.19 (+0.87) | 1.28 (+1.22) | 0.80 | 0.89 |
| N = 126 | 7 | 1.08 (-1.08) | 3.04 (-3.04) | 5.94 | 1.09 |
| A > 208 | 102 | 2.27 (-1.93) | 2.07 (-1.66) | 2.99 | 1.83 |

  These are mean |miss| in MeV, with the mean signed miss in brackets. On the same nuclei, the spherical E_micro
  (run 2206's kind) gives formula 1.746 -> 1.763 (s = 0.049) and textbook 2.265 -> 1.811. At the tie the formula goes
  to 1.617 (s = 0.172) and the textbook to 1.543.
- **Reading.** Deformation does what run 2206 could not. Once the mid-shell nuclei deform, their shell energy is
  near zero instead of +5 to +19 MeV. The fit can then use the closed-shell nuclei's negative shell energies, and the
  formula's signed miss at 50 falls from +2.72 to +1.68 while the +1.96 at 82 goes to +0.94. The price: N = 126 and the
  rare earths get worse, and the overall gain is 0.1 MeV (6%). This is a lead for the chart, not an update. It is
  outside the no-loss rule, even-even only, at beta4 = 0, without pairing, and with one more fitted number.

## Reading

- The walk's control B in the share well carries the deformed shell structure. Ground-state beta2 of the right size
  falls out in both regions: it is not tuned, and it has the right ordering (rare earths above actinides, Th lowest)
  and the right beta4 trend. The shapes rest on the shell term's beta-dependence, not on its overall scale. That is
  why the unit (c_hw against the tie) hardly matters for beta2.
- The deformation energies are too large for the textbook: 10 to 18 MeV in the rare earths at c_hw against roughly
  5 to 10 (from memory). Pairing is missing, and run 2206 found the well's gaps strong. The two point the same way.
- The Nilsson gaps are near, but not exactly at, the textbook places (152 and 162 yes; 100 no, 102 instead). This is
  the walk's spin-orbit at g_v/g_s = 0.8, untuned.

## Slips

- The first chart launch used 3 workers, with the measured table imported in the main process, at about 1.1 GB.
  It was stopped within a minute (my own processes only) and rerun with 2 workers and a light table read, at about
  0.5 GB. The first set run was also stopped at start (about 400 MB a process) and rerun after the matrix elements
  were split by parity (about 180 MB a process).
- The sign-control slip (Checks).
- The first `ang()` crashed on an empty block (Omega above every j of one parity). Fixed before any result.

## Limits

- No pairing: neither the BCS occupation in the shell sum nor the pairing correction. This is the main reason the
  deformation energies are high.
- No beta6, no triaxiality (gamma), no octupole. beta4 is on a coarse grid (step 0.04). The chart uses beta4 = 0 and
  a coarse beta2 grid.
- The Coulomb field in the single-particle well is spherical. The liquid drop is sharp-surface Myers-Swiatecki, with
  no finite range and no curvature (put in, textbook, from memory).
- The deformation is applied to the potential's half-depth surface with "distance" r - R(theta), not the normal
  distance, as in quick Woods-Saxon codes.
- The truncated basis gives 0.1 MeV per 0.06 of cut at beta2 = 0.4.
- The textbook beta2 values used for comparison are from memory and not checked against a source. The B(E2) beta2
  and a model's shape beta2 are different quantities: B(E2) values run about 0.05 higher.
- The run inherits everything put in by run 2206: the well (r0, a, D, r_v), the isospin term, gamma = 1.1 hw,
  hw_100 = 0.018, Kruppa's subtraction, the cut q < 0.8, l <= 15, control B only.

## Put-ins and fitted numbers (this run's own)

- **Fitted:** none for the shapes. In part (4), one scale s per comparison (linear least squares), as reported there.
- **Put in:**
  - the shape family R(theta) with volume conservation;
  - the spherical Coulomb in the well;
  - the liquid drop's a_s, kappa_s and a_c;
  - the unit c_hw = 490.7 MeV (from the textbook's hw = 41 A^(-1/3) MeV);
  - the basis cut 0.10 and lambda <= 16.
- **No fit (alternative):** the tie, 938.92 MeV.

## NEW relative to earlier records

- Relative to **CRY-2019** (the spherical shell correction does not improve the chart): the first DEFORMED
  single-particle spectra and deformed Strutinsky energies on either map. Mid-shell, the spherical term's +6.6 to +19
  MeV (c_hw) becomes -3 to +1 MeV at the deformed minimum, which removes the term run 2206 identified as the reason a
  spherical shell term fails. It also gives the ground-state shapes: beta2 0.27-0.30 for the rare earths, 0.21-0.24
  for the actinides, 0 for the doubly magic nuclei, with the textbook beta4 trend.
- Relative to **CRY-2020** (the lower component is sqrt2 times Dirac's; a radial no-pair solver): the same solver
  extended to axial deformation in blocks of Omega and parity. The lower component's sigma.p angular structure and its
  sign $S_\kappa S_{\kappa'}$ are derived, and the sign is shown to matter (0.4 MeV in U-238). The spin and pseudospin
  symmetry limits hold to 1e-17.
- Relative to **CRY-2012..2014** (spherical closures in the share well): the deformed closures. N = 152, N = 162 and
  Z = 108 appear as gaps near beta2 = 0.3; Z = 100 does not appear at beta4 = 0.

## Files

run.py (check, nilsson, set, chart, chartreport), check_sign.py, analyse_chart.py; out.txt is the concatenation of the out_*.txt files.
- nilsson.json was trimmed after the gap analysis to levels below +0.005 walk units (size); out_gap_ranks.txt was computed from the full file.
