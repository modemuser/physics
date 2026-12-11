# run2211: predictions, written before any pile or irrep was computed

Exploring. Nothing here is a result. Run 2209 puts in the textbook ellipsoid (beta2, beta4) as a control.
This run asks what shape the construction itself gives, from two things already in it.

## Searched first

`registry.py find deformation quadrupole` (31 hits: gravitational-wave quadrupoles, tensor modes; none nuclear),
`registry.py find alpha cluster pile` (CRY-1874 the beam pile and its colourings, CRY-1884, CRY-1910, CRY-1927, CRY-1930,
old map CRY-491 FCC12 archive), `registry.py find Elliott` (nothing), `seen.py deformation ellipsoid`, `seen.py Elliott SU3`.
Run 2209's predictions.md (read only): "deformation nucleus", "Nilsson", "beta2": 0 records. So: no record on either map
gives a nuclear shape from the pile or from the shells' U(3). Nearest: CRY-1869 (the chart's formula, P(u) the pairs of the
closest pile, a fit), CRY-1874 (which 15-pile is "the" pile is not fixed by the raster: ties), CRY-2016 (Sym^N(R^4) =
sum Sym^m(R^3), the oscillator shells from N holons), CRY-2006 (two per orbital state, the event of two).

## Conventions (borrowed, by hand)

Mass quadrupole tensor Q_ij = sum (3 x_i x_j - r^2 delta_ij), eigenvalues q_k; Q = sqrt(2/3 sum q_k^2) (= Q0 for an axial
shape); beta2 = sqrt(5 pi) Q / (3 A R0^2), R0 = 1.2 A^(1/3) fm (leading order of R(theta) = R0 (1 + beta Y20), uniform
sphere); gamma from q_k proportional to cos(gamma - 2 pi k / 3): 0 prolate, 60 deg oblate.
Pile: an alpha at each raster site, its own density spherical (adds nothing to Q, adds to r^2 only); touching distance d
fixed by the textbook density: one alpha per FCC cell volume d^3/sqrt2 = 4 x (4 pi/3)(1.2 fm)^3, d = 3.447 fm (a put-in:
the density, the same as in R0).
Measured: |beta2| from B(E2; 0+ -> 2+_1) in registry/data/iaea_gammas.csv (W.u.), beta2 = 4 pi sqrt(5 B_down)/(3 Z R0^2 e);
the sign from Q(2+_1) in iaea_levels.csv where given (Q < 0 prolate). For A = 4u the even-even isobar used is N = Z where
measured, else the most bound even-even isobar.

## Predictions

P-A1 (by hand). Piles with cubic or tetrahedral symmetry have Q = 0 exactly: tetrahedron u = 4, octahedron u = 6,
tetrahedron u = 10, cuboctahedron + centre u = 13, octahedron u = 19, tetrahedron u = 20. Prediction: at u = 4 and u = 6 the
optimal pile is unique; at u = 10 the tetrahedron is optimal (24 pairs) but tied with other shapes (60 per cent); u = 13
unique (36 pairs, 70 per cent).
P-A2. u = 2 prolate (dumbbell), u = 3 oblate (triangle), u = 5 a tie: square pyramid (oblate) and tetrahedron plus a cap on
an edge (prolate, triaxial), both 8 pairs (by hand; 80 per cent).
P-A3. Against measured: O-16 (u 4) and Ca-40 (u 10) spherical: hit if the tetrahedra lead. Mg-24 (u 6) spherical from the
octahedron: MISS (measured |beta2| about 0.6). Ne-20 not decided (tie).
P-A4. For u >= 20 the closest piles are compact; |beta2| of every optimal pile found <= 0.12, falling roughly as u^(-1/3)
apart from symmetric magic piles at 0. Rare earths (u 38 to 44, measured 0.28 to 0.35) and actinides (u 57 to 60, 0.25 to
0.30): MISS by a factor 3 or more. Correlation of |beta2_pile| (best pile, or the mean over ties) with measured |beta2|
over u = 5..60: |r| < 0.3.
P-A5. The number of distinct optimal piles grows with u; at many u the ties include both prolate and oblate shapes, so the
pile does not decide the sign.

P-B1 (computed exactly). The leading SU(3) irreps (max C2 within the most symmetric spatial Young diagram [4,4,...,r]
allowed by four states per orbital state): Ne-20 (8,0), Mg-24 (8,4), Si-28 (12,0) and (0,12) tied, S-32 (4,8), Ar-36
(0,8), Ca-40 (0,0); Ti-44 (12,0), Cr-48 (16,4), Fe-52 (24,0) (or a tie), Ni-56 (20,8). 85 per cent on the sd list.
P-B2. Signs against measured: Ne, Mg prolate (hit); Si-28 tie (measured oblate: not decided by SU(3) alone); S-32 oblate
(measured Q(2+) negative = prolate: miss, 50 per cent); Ar-36 oblate (hit, sign from memory); Ni-56 strongly deformed
(MISS: doubly magic with spin-orbit; SU(3) has no spin-orbit).
P-B3. beta2 (Draayer's map, sqrt(4 pi/5) sqrt(C2+3)/N0, N0 = sum (N + 3/2) over all A nucleons): Ne-20 about 0.30, Mg-24
about 0.32; the measured B(E2) betas larger by a factor 1.5 to 2.5 (bare charges, no core polarisation): within 0.6 of
measured in ratio, never above it.
P-B4 (a reading, if cheap). Pseudo-SU(3) with uniform shares in normal parity: rare earths 0.15 to 0.30 prolate; actinides
0.12 to 0.25 prolate; nearer the measured than the pile.

P-C. (B) beats (A) wherever both apply (sd, fp shells): signs and the rise and fall across the shell; (A) gives the light
closures O-16 and Ca-40 by symmetry but nothing heavy. Neither decides Si-28. Run 2209 (if out by then) is the textbook
ellipsoid and should beat both in the heavy nuclei.
