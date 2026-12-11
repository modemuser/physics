# run2211: the shape the construction gives, with no ellipsoid put in

Run 2209 puts in the textbook ellipsoid (beta2, beta4) as a control. This run tries two shapes that are
already in the construction: (A) the closest pile of helium-4 units that the chart's formula counts, and (B) the U(3) of
an oscillator shell, Sym^m(R^3), from N holons (CRY-2016).

## Searched first

`registry.py find deformation quadrupole` (31 hits, all gravitational-wave or tensor quadrupoles), `registry.py find alpha
cluster pile` (CRY-1874, CRY-1884, CRY-1910, CRY-1927, CRY-1930; old-map CRY-491), `registry.py find Elliott` (none),
`seen.py deformation ellipsoid`, `seen.py Elliott SU3`; run 2209's predictions (no nuclear-shape record on either map).
Nothing on either map gives a nuclear shape from the pile or from the shells' U(3). Relevant: CRY-1869 (the chart's
formula with P(u), the pairs of the closest pile), CRY-1874 (which 15-pile counts as "the pile" is not fixed by the raster),
CRY-2016 (shells from holons), CRY-2006 (two per orbital state as the event of two).

## What was tested

(A) For u = 1..60 units on the raster with twelve neighbours (x + y + z even): the largest number of touching pairs and
the set of piles that reach it, up to the 48 point symmetries and translations.
- Exact for u <= 18. Piles are grown one site at a time, keeping only those above a bound. The bound comes from the
  degree argument: an optimal n-pile with c pairs has a site of degree at most floor(2c/n). The same set comes out with
  the bound set to 0 (every connected pile) for u <= 8. The one caveat to exactness: each intermediate pile in the chain
  must be connected.
- Above 18: a local search (single-site moves, 8 seeds), then a walk over the plateau of ties by single-site moves,
  capped. This gives a lower bound on the pairs and only a sample of the ties.
- For each pile the mass quadrupole of the unit centres gives beta2 and gamma. The density sets the touching distance
  d = 3.447 fm. The units' own spherical density adds nothing to Q.
- Measured |beta2| comes from B(E2; 2+_1 -> 0+) in registry/data/iaea_gammas.csv and the sign from Q(2+_1) in
  iaea_levels.csv, both read only.

(B) For an oscillator shell N with valence nucleons at four states per orbital state, the spatial Young diagram is
[4,..,4,r]. Its SU(3) content is computed exactly as the plethysm s_[f](x^n, n in shell N): a dual Jacobi-Trudi
determinant of the e_k, then a Vandermonde peel. The dimensions check (126, 1764, 4116, ...). The leading irrep is the one
with the largest C2. beta uses Draayer's map, beta = sqrt(4 pi/5) sqrt(C2+3)/N0 with N0 = sum (N_i + 3/2). Its classical
part, sqrt(4 pi/5) sqrt(l^2 + l m + m^2)/N0, was derived here by hand from the highest-weight state:
q = ((2l+m), (m-l), -(l+2m)) b^2 and sum r^2 = N0 b^2. Pseudo-SU(3) for 30 heavy nuclei is a reading only (see slips).

## Predictions (predictions.md) against results

| prediction | result |
|---|---|
| P-A1 unique tetrahedron u=4, octahedron u=6 | HIT: both unique, beta = 0 |
| P-A1 tetrahedron optimal at u=10 | **FAILED**: the maximum is 25 pairs, not 24. The single optimal 10-pile is prolate (beta 0.61, gamma 8 deg). The chart's `_PAIRS_COUNTED[10] = 24` (src/python/physics/nucleus.py) is one short: a slip in the chart's table, not fixed here |
| P-A1 u=13 unique | **FAILED**: 2 optimal piles (cuboctahedron + centre, beta 0; and an oblate one, 0.40) |
| P-A2 u=2 prolate, 3 oblate, 5 a tie | HIT (u=5: square pyramid oblate 0.36, tetrahedron + edge cap prolate 0.65) |
| P-A3 O-16 spherical, Mg-24 spherical (miss), Ca-40 spherical | O-16 hit; Mg-24 MISS as predicted; Ca-40 **MISS** (prolate 0.61 against measured 0.12) |
| P-A4 large piles round, beta <= 0.12 | **FAILED**: optimal piles at u = 20..60 have beta 0.2 to 0.4. Partial facet layers give Q of order u^(-1/3), which is about 0.27 at u = 50, not small |
| P-A4 no tracking, abs(r) < 0.3 | HIT: r = -0.10 (mean over the ties), -0.20 (smallest of the ties), n = 56 |
| P-A5 ties of both signs at many u | in part: ties at u = 5, 8, 9, 11, 13, 15 to 17 (exact). Many u have a single optimal pile: 2, 3, 4, 6, 7, 10, 12, 14, 18 |
| P-B1 leading irreps sd: (8,0), (8,4), (12,0)=(0,12), (4,8), (0,8) | HIT, all five exact; Ti-44 (12,0), Cr-48 (16,4), Fe-52 (24,0), Ni-56 (20,8) HIT |
| P-B2 signs | Ne and Mg prolate: hit. Si-28 a tie: not decided (measured oblate, Q(2+) = +0.16). S-32 gamma 39 (oblate side) against measured prolate Q(2+) = -0.16: MISS. Ar-36 oblate: hit (sign from memory). Ni-56 deformed: MISS (measured 0.14, doubly magic in the spin-orbit shell) |
| P-B3 Ne-20 about 0.30, Mg-24 about 0.32, ratio to measured <= 0.6 | 0.302 and 0.304: hit. The ratio over 15 nuclei is 0.17 to 1.61 (median 0.57). Fe-52 is 1.0 and Ni-56 1.6: "never above" FAILED. r = 0.53 |
| P-B4 pseudo-SU(3) rare earths 0.15 to 0.30 | **FAILED** in size: 0.08 to 0.095, ratio 0.31 to measured; correlation 0.89 over 30 nuclei. Hf to Pt come out oblate (gamma > 45), whereas Hf and W are prolate (memory): miss |
| P-C (B) beats (A) where both apply | HIT for the light nuclei: (B) gets Ca-40 and O-16 spherical and Ne and Mg prolate; (A) gets Mg-24 and Ca-40 wrong |

## Results (claims, each marked)

1. **Computed exactly, u <= 18.** Closest-pile pair counts 0, 1, 3, 6, 8, 12, 15, 18, 21, **25**, 28, 32, 36, 40, 44, 48,
   52, 56. The number of optimal piles is 1, 1, 1, 2, 1, 1, 3, 4, 1, 3, 1, 2, 1, 2, 3, 2, 1. From u = 19 to 60 the search
   gives lower bounds (60, 64, ..., 144 at u = 38 for the truncated octahedron, 243 at u = 60), within 2 pairs of the
   chart's smooth P(u).
2. **Computed exactly / in digits.** The closest pile has a shape, and at most u it is forced: 9 of the 17 sizes u = 2..18
   have a single optimal pile. But the shape does not track the nucleus. It is spherical where nuclei are deformed:
   Mg-24 (octahedron), Sm-152 (u = 38, truncated octahedron), Sr-76 (u = 19, octahedron). It is deformed where nuclei are
   spherical: Ca-40 (0.61), Pb-208 (0.32 prolate), Sn-120 (0.30), Sr-88 (0.32). r = -0.10. In the rare earths (u 41 to 44)
   the piles are prolate at 0.20 to 0.26 against 0.33 to 0.35; the actinides come out triaxial or oblate.
3. **Computed exactly.** Elliott's leading SU(3) irreps from the plethysm, for the light N = Z nuclei: O (0,0); Ne (8,0);
   Mg (8,4); Si (12,0) and (0,12) tied; S (4,8); Ar (0,8); Ca (0,0); Ti (12,0); Cr (16,4); Fe (24,0); Ni (20,8); Zn (20,8)
   and (8,20) tied; Ge (8,20); Se (0,24); Kr (4,16); Sr (0,12). For n > Omega the largest-C2 irrep differs from the
   "filling" irrep (Ge-64: filling (24,0), leading (8,20); Se-68: filling (12,12), leading (0,24)).
4. **By hand (classical) / from memory (the +3 and the (l+1, m+1) shifts).** beta2 = sqrt(4 pi/5) sqrt(l^2 + l m + m^2)/N0,
   gamma = atan(sqrt3 m/(2l + m)).
5. **A reading.** The sign pattern of (B) in the sd and fp shells: prolate in the lower half and oblate in the upper half,
   with ties at mid-shell. It hits Ne, Mg, Ar and (from memory) Se-68 and Kr-72 oblate. It misses S-32 and, through the
   missing spin-orbit, Ni-56 and Sr-76. The size is about half the B(E2) value (bare quadrupole, no core polarisation).

## What is the construction and what is borrowed

- Construction: the raster with twelve neighbours, the units, and "most touching pairs" (from the chart's own P(u));
  Sym^m(R^3) as shell m (CRY-2016); two states per orbital state as the event of two (CRY-2006).
- Borrowed: four states per orbital state, i.e. two kinds treated alike (isospin); the most symmetric spatial diagram
  (Wigner's supermultiplet: short-range attraction prefers spatial symmetry); and the largest C2 as the selector
  (Elliott's Q.Q force, 1958, from memory). Without these three, (B) gives the whole content of [f], not a shape.
- Also borrowed: beta2's convention, R0 = 1.2 A^(1/3), the density that sets d, and the W.u.-to-e^2 fm^4 conversion.
- Neither (A) nor (B) decides Si-28 (tie in (B); (A) says prolate, the measurement says oblate).

## Slips

- The first estimate of P-A4 (round piles) ignored that partial facet layers give beta of order u^(-1/3) at u <= 60.
- Run 2209's out.txt did not exist when this run finished (its folder has out_nilsson.txt, out_set.txt and others, in
  progress). (C) against 2209 was therefore not done.
- The pseudo-SU(3) part used a uniform share of the valence nucleons in normal parity and the factor (N~+1)/N~, both from
  memory. It leaves out the intruders, which carry much of the prolate quadrupole. Its size (a third of measured) is not a
  test of the idea.
- The IAEA levels table gives Q(2+) of Dy-160 as +1.8 b; from memory it is about -1.9 b (prolate). Signs from that column
  are read with caution.

## Limits

- Exactness of (A) at u <= 18 rests on the connected-chain argument. Above 18 the counts are search lower bounds and the
  ties are a capped sample.
- (A) uses A = 4u (units only). The chart's fractional u and the units' own sizes are left out of Q.
- Measured betas are B(E2) betas. They include vibration (the doubly magic nuclei have nonzero B(E2) betas: O-16 0.35,
  Ca-40 0.12, Pb-208 0.06).
- The textbook deformations quoted in the brief (Ne and Mg 0.4 to 0.5; rare earths 0.25 to 0.35; actinides 0.2 to 0.25)
  are from memory. The table here gives |beta2| = 0.71 for Ne-20 and 0.61 for Mg-24, 0.31 to 0.35 for the rare earths
  and 0.25 to 0.30 for the actinides.
- The alpha-cluster model is a published relative (from memory: C-12 a triangle, O-16 a tetrahedron, Ne-20 a trigonal
  bipyramid). On this raster the bipyramid does not exist: a triangle has one tetrahedral apex and one octahedral hole.
  The u = 5 optimum is a tie of the square pyramid and the capped tetrahedron.

## New relative to which records

- Relative to CRY-1869: the closest pile at u = 10 has 25 pairs, not 24. The chart's table is short by one there. The
  smooth P(u) is within 2 pairs of the search up to u = 60.
- Relative to CRY-1874: the exact set of optimal piles and their counts up to u = 18. At u = 15 there are 2 optimal piles
  of 44 pairs, consistent with CRY-1874's best 15-pile.
- Relative to CRY-2016 and CRY-2006: the first use of the shell's U(3) for a shape, with Elliott's irreps computed
  exactly.
- No earlier record on either map gives a nuclear shape.
