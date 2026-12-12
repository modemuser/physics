# Run 2334: the first molecule on the net, H2+ and H2
## Searched
registry 'H2 molecule', 'hydrogen molecule bond', 'two protons two electrons', 'Heitler London', 'covalent bond': none.
So nothing on molecules before. Used: matter.atom (the net's one-electron H: the walk's dispersion
arccos(cos m prod cos q) - m, and the kernel potential K, CRY-NEW-22), matter.manybody (the charges from the roots and
the sign of each pair from light.exchange: e-p attract, e-e and p-p repel, with the same alpha K), matter.valence
(run 2333: hydrogen's place open, closed only as the even singlet).
## Method
- H2+ exactly on the net: one electron, two protons at A and B, H = T + V_A + V_B; its two lowest states sigma_g, sigma_u.
- H2: the two electrons in sigma_g and sigma_u of that same H, everything else exact on the net:
      singlet (gerade):  lowest of [[2 e_g + J_gg, K_gu], [K_gu, 2 e_u + J_uu]] + V_pp
      triplet:           e_g + e_u + J_gu - K_gu + V_pp
  with J, K the net's two-electron integrals over alpha K(x - y) (by FFT). Bound if below 2 e_1s (two atoms, same box).
  This is a variational bound from above for the singlet (two configurations); the triplet's one configuration is exact
  in this space.
- Units: energies in |e_1s| (the net's hydrogen), distances in the net 1s's own a = <r>/(3/2).
## Put in
Nothing new: the protons are held still (no recoil, the Born-Oppenheimer step); the two-configuration space.
## Predicted
M1. H2+ binds: e_g + V_pp below e_1s, minimum near R = 2 a with depth near 0.2 |e_1s| (continuum: R_e = 2.00 a0,
    D_e = 2.79 eV = 0.205 Ry), if the net is fine enough; sigma_u + V_pp repulsive.
M2. H2 singlet binds: minimum below 2 e_1s near R = 1.4 a, depth between 0.25 and 0.35 |e_1s| (measured 0.349 Ry; two
    configurations underbind in the continuum, so nearer 0.3).
M3. H2 triplet repulsive at every R.
M4. At large R both approach 2 e_1s (the two-configuration singlet dissociates to two atoms; one configuration would not).
Caveat in advance: the net's kernel is not 1/r near a proton (run 2333: its 1s is smaller and its tail heavier), so
depths in |e_1s| may differ from the continuum's; the sign pattern M1 to M4 should not.
## Results (L = 96, nominal a_B = 8 sites; the net's 1s has a = 7.48 sites; out.txt, results.json)
Energies against the separated atoms in |e_1s|, distances in a; minima from a parabola through the three lowest points.
- M1 HELD: H2+ binds, R_e = 1.96 a, D_e = 0.213 |e_1s| (continuum, exact: 2.00 a0, 0.205 Ry). sigma_u repulsive at
  every R.
- M2 HALF HELD: the H2 singlet binds, R_e = 1.50 a (measured 1.40 a0), but D_e = 0.190 |e_1s|, below the predicted band
  0.25 to 0.35 (measured 0.349). Two configurations built from H2+'s orbitals underbind by more than I expected; the
  one configuration alone gives 0.15 at its minimum and fails at large R.
- M3 HELD: the triplet is above two atoms at every R (lowest +0.013 at 5.3 a): it repels.
- M4 HELD to 0.004: the two-configuration singlet goes to two atoms (+0.004 |e_1s| at 5.3 a, the box's images); the one
  configuration goes wrong (+0.34).
- Direction on the net: along the body diagonal (7, 7, 7), R = 1.62 a, against the axis (12, 0, 0), R = 1.60 a:
  singlet -0.1835 against -0.1885, H2+ -0.194 against -0.197. The net's grain shows at 3 per cent.
## What this says
A bond on the net: two protons, two electrons, the singlet binds and the triplet repels, with the signs of every pair
from the roots and nothing fitted. H2+ lands on the exact continuum numbers within 2 and 4 per cent. H2's length is
within 7 per cent, its depth is 55 per cent of the measured: the two-electron space is too small, not the net (H2+,
exact on the net, shows the net is fine enough).
## Slip
None in procedure. The depth prediction for H2 was too optimistic.
## Next
H2's depth with the electrons' own correlation: manybody's signed walkers with two centres (exact in the singlet, the
fixed node the triplet's). Then the bond's vibration, which needs the proton's mass, from the two-body walk.
