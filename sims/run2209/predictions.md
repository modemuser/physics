# run2209: predictions, written before any deformed level or energy was computed

Everything here is a GUIDE (exploring), not a result.

## Searched first

`registry.py find` with "deformation nucleus", "Nilsson deformed", "quadrupole deformation beta2", "rare earth actinide",
"shell correction deformed", "liquid drop deformation energy", "Bohr-Wheeler fission surface Coulomb": 0 records each.
`seen.py deformation`, `seen.py Nilsson`, `seen.py Bohr-Wheeler`: only the old map's CRY-158 / CRY-476..493 archive (a
Lean target file with the ellipsoid's surface and Coulomb second derivatives 4/5 and -2/5, FCC12 Bohr-Wheeler fission),
which is old-map Target spec, not built on here. No deformed single-particle spectrum and no deformed Strutinsky energy
exists on either map. Nearest new-map records: CRY-2019, CRY-2020 (run 2206: spherical Strutinsky from control B; the
lower component is sqrt2 times Dirac's; the spherical term does not improve the chart's formula), CRY-2012..2014
(run 2200: control B in the share well, closures at g_v/g_s = 0.8), CRY-1869 (the chart's formula, a fit).

What run 2206 already says that bears on this run: the spherical dE is large and positive mid-shell (Sm-154 +0.0235,
U-238 +0.0158 walk units), "the standard reason a spherical Strutinsky term is never used alone"; and at the tie
(938.92 MeV per walk unit) the shells are about twice too strong.

## Set-up (put in; a GUIDE)

- Run 2206's well, unchanged (r0 = 24/100^(1/3), a = 2.4, D = 0.10, r_v = 0.8, isospin 33/51, Coulomb of a uniform sphere),
  with the radius made R(theta) = c R0 (1 + beta2 Y20 + beta4 Y40), c fixing the volume inside R(theta). The Coulomb field
  in the single-particle well is kept spherical (put in; the Coulomb deformation energy is in the liquid drop).
- Basis: run 2206's spherical eigenstates (each kappa, l <= 15), kept up to a cut; blocks of Omega and parity; the
  deformation's multipoles lambda = 0, 2, ..., 16 couple them. The lower component carries Dirac's sigma.p angular
  structure, so its angular factor equals the upper one's, with the sign S_kappa S_kappa'.
- Strutinsky as run 2206 (gamma = 1.1 hw, order 6, Kruppa's subtraction); no pairing.
- Liquid drop deformation energy: sharp surface, Myers and Swiatecki's a_s = 17.944 MeV, kappa_s = 1.7826,
  a_c = 0.7053 MeV (textbook, from memory; put in); B_s and B_c computed exactly for the shape.
- Energy unit (two, both reported): c_hw = 41 MeV / (hw_100 100^(1/3)) = 490.7 MeV per walk unit (the textbook's
  hw = 41 A^(-1/3) MeV matched to the well's hw(A); put in) and the tie 938.92 MeV (no fitted number).

## Predictions

P0 (check). At beta = 0 the levels equal run 2206's to 1e-10 (by construction) and dE equals run 2206's shells.npz.
With Sigma = 0 (lower only) the deformed spectrum shows exact pseudospin doublets; with Delta = 0 (upper only), exact
spin doublets (Omega = Lambda +- 1/2). If either fails, the sign structure is wrong.

P1 (Nilsson diagram). The familiar pattern: high-j intruders (h11/2, i13/2, j15/2) split into down-sloping low-Omega and
up-sloping high-Omega levels on the prolate side. Deformed gaps (textbook, from memory): N = 152 and Z = 100 at
beta2 ~ 0.25 to 0.3; in the rare earths N ~ 98 to 104. Prediction: N = 152 is among the three largest neutron gaps for
140 <= N <= 160 at beta2 = 0.25 (55 per cent); Z = 100 among the three largest proton gaps for 90 <= Z <= 110 (50 per
cent). Risk: run 2206's spin-orbit splittings look smaller than the textbook's (Pb-208 p3/2 - p1/2 only 0.0012).

P2 (ground-state deformations, c_hw unit). Rare earths Gd to Yb: beta2 between 0.22 and 0.40, mean 0.30 +- 0.05
(textbook, from memory: 0.25 to 0.35; B(E2) values about 0.33). Actinides Th to Cm: beta2 between 0.18 and 0.32, mean
0.25 +- 0.05 (textbook 0.2 to 0.25 FRDM-like, B(E2) about 0.27 to 0.30). Controls O-16, Ca-40, Sn-132, Pb-208:
|beta2| <= 0.05. Prolate (beta2 > 0) for every rare earth and actinide. Same signs and beta2 within 0.05 at the tie.

P3 (deformation energy gained, E(0) - E(min)). c_hw: rare earths 5 to 15 MeV, actinides 4 to 12 MeV (textbook, from
memory: roughly 5 to 10 MeV, without pairing somewhat more); at the tie about twice as much. Doubly magic: 0.

P4 (beta4). Rare earths beta4 >= 0 at the light end (Gd, Dy) drifting to <= 0 at Yb; actinides beta4 > 0 (textbook,
from memory: U-238 beta4 ~ +0.06 to +0.1). 50 per cent: the beta4 grid is coarse.

P5 (whole chart, if cheap, against the chart formula's misses). From run 2206's diagnostic (the formula's residual
correlates +0.45 with -dE_sph in the rare earths: mid-shell nuclei are already over-bound by the formula), the
deformation energy gained will correlate NEGATIVELY with the formula's residual (measured less formula) in the rare
earths (r ~ -0.3) and near zero overall; so it will not repair the chart's formula, in particular not its +2.7 at 50 or
+1.9 at 82 (spherical nuclei, gain ~ 0). Control: the textbook five terms + c E_micro(beta_min) (one more fitted
number) will do better than run 2206's spherical 2.148 MeV: 1.6 to 1.9 MeV mean.
