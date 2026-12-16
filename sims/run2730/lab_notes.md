# Run 2730: the bulk and its boundary quasicrystal

Test-driven physics: the targets come first as tests (src/python/physics/tests/e8/test_bulk_boundary.py), seen red,
then the physics goes into the package (a new module physics.e8.bulk). No scripts here; the tests are the run.
Record CRY-NEW-526.

Source (found by the owner): Boyle, Dickens and Flicker, "Conformal Quasicrystals and Holography", Phys. Rev. X 10,
011009 (2020), doi 10.1103/PhysRevX.10.011009 (BDF). A regular {p, q} tessellation of the hyperbolic plane carries on
its boundary a self-similar quasicrystal; one layer of vertex completion is an inflation with det 1 and a
Pisot-Vijayaraghavan (PV) largest eigenvalue lambda_+ = gamma + (gamma^2 - 1)^(1/2), gamma = (p - 2)(q - 2)/2 - 1
(eqs. 7, 10, 11); the {3,5,3} honeycomb's boundary is Penrose-like, N_(k+1)/N_k -> phi^8 (their ref. 50, Nemeth 2017).

## Searched first

The coordinator (brief): `registry.py find` and `seen.py` with `bulk boundary quasicrystal hyperbolic` and
`Salem Pisot inflation`, this repository and the private tree: CRY-NEW-524 (run 2727: a crystal in eight dimensions,
a quasicrystal on the screen, Elser-Sloane reached; Penrose's vertex set an expected failure), CRY-1810 (open: the
modem at E9 the flat boundary between E8's sphere and the hyperbolic storeys, depth in a hyperbolic space), CRY-330
(the exact word-growth ladder W(E10..E14); the Coxeter radii from Lehmer's number to the plastic number). Run 2729
(running in parallel) tests the screen's layers: the classes of A4*/A4, Penrose, the tick's Sigma = I + w + w^-1 on A4*
as a PV inflation with unit phi, self-sameness and lossless deflation; this run does not repeat those.

What is new relative to them: CRY-330 has the storeys' stretches as numbers; CRY-1810 has the picture. Here the
storeys' hyperbolic Weyl groups are set against BDF's bulk, cell by cell: which tessellation they carry, which growth
is Salem and which is Pisot, and whether the modem's projection is BDF's global coordinate.

## Tested, and why (the targets, each a test)

1. BDF eqs. 6, 7, 10, 11 for {7,3}, {5,4}, {4,5}: the abelianized letter inflation, det 1, lambda_+ PV; and BDF's
   construction itself: vertex completion on the tessellation built from the Coxeter group [p, q] (exact arithmetic,
   2 cos(pi/m) as the largest eigenvalue of the path with m - 1 nodes, so no turn is read), the tiles of each new ring
   counted and set against the cell inflation (eqs. 8, 9) applied to the seed's string.
2. The storeys' Weyl groups in their hyperbolic spaces (Kac 1990; Vinberg's criterion): which chamber has finite
   volume; whether a storey's group is the symmetry group of a regular tessellation; [p, q] and [3,5,3] as BDF's groups.
3. Salem against Pisot: the storey's Coxeter stretch lambda_n against BDF's PV inflation; whether a Salem inflation can
   carry a quasicrystal (Bombieri and Taylor 1986/87; Solomyak 1997: a self-similar tiling of the line has Bragg
   peaks only if its inflation is Pisot).
4. The holon's 'the part is the whole' as BDF's self-sameness: the inflation of a boundary found in E8.
5. BDF's discrete Weyl transformation (sec. VI, eqs. 12-14) against the modem's projection u = sin theta = tanh phi.

## Predictions (written before any computation of this run)

1. BDF's matrices: M = [[-1, q-2], [2-p, (p-2)(q-2)-1]]; det 1; trace 2 gamma; {7,3}: gamma = 3/2, lambda_+ = phi^2;
   {5,4} and {4,5}: gamma = 2, lambda_+ = 2 + sqrt3; all PV (quadratic units > 1, conjugate 1/lambda_+). The rings of
   vertex completion from one tile, counted on the Coxeter group's own tessellation: {7,3}: 7, 21, 56, 147, 385;
   {5,4}: 10, 40, 150, 560; {4,5}: 12, 48, 180, 672; equal, ring by ring, to the cell inflation applied to the seed.
2. No storey's Weyl group is the symmetry group of a regular tessellation of its hyperbolic space: every label of
   E_n's diagram is 3 (simply laced), so every linear subdiagram is an A_k (a simplex's group), never [p, q] with
   1/p + 1/q < 1/2. E10's chamber is a simplex of finite volume with one ideal vertex (removing the last node leaves E9,
   affine); from E11 a vertex lies beyond the boundary (removing the last node leaves E10, neither finite nor affine):
   infinite volume. [p, q]'s Gram matrix has signature (2, 1); [3,5,3]'s (3, 1), with every vertex group finite
   (compact). A lead, guessed: the growth rate of the triangle group Delta(2, 3, n - 3) (the symmetry group of the
   regular {n - 3, 3} tiling) equals the storey's stretch lambda_n for every n >= 10. Published at n = 10: both are
   Lehmer's number (Cannon and Wagreich 1992; McMullen 2002). For n >= 11: my guess, about even odds. Delta(2, 3, oo)
   (the Farey tiling, the modular group) would then grow by the plastic number, the limit of lambda_n, a PV number
   (Floyd 1992: cusped planar Coxeter groups grow by PV numbers, cocompact ones by Salem numbers).
3. lambda_n is Salem (not PV) for n = 10..16 (CRY-330); BDF's lambda_+ is PV. The target "the storey's Coxeter stretch
   is the PV inflation of a quasicrystal on its boundary" fails: expected failure. If the lead in 2 holds, the PV
   inflation of the boundary of the storey's own tiling {n - 3, 3} is gamma = (n - 7)/2: E10 phi^2 (golden, the field
   of E8's icosians), E11 2 + sqrt3, E12 (5 + sqrt21)/2.
4. E8's golden multiplication Phi (e8.icosian, an integer 8 x 8 matrix, Phi^2 = Phi + 1, det 1) squared, on the
   Z[phi]-line of a root e (basis Phi e, e), is the matrix [[2, 1], [1, 1]]: exactly BDF's {7,3} cell inflation
   (2, 3) -> (223, 23); its inverse (Phi - 1)^2 is integral: deflation lossless. Phi^8 has the eigenvalue phi^8,
   Nemeth's {3,5,3} ratio. The target "the screen's shown set is the {3,5,3} conformal quasicrystal" stays red.
   The {3,5,3} ratio itself, computed on the Coxeter group [3,5,3] over Z[phi]: rings of cells from one icosahedron;
   I expect the ratio of ring sizes to approach 47 (phi^8 = 46.98..., phi^8 + phi^-8 = 47) but only three or four
   rings are within reach, so I predict "near 47" and do not predict that the test passes.
5. BDF's ds^2 = (d rho^2 + sin^2 rho dOmega^2)/cos^2 rho is the hyperbolic metric dr^2 + sinh^2 r dOmega^2 with
   cos rho cosh r = 1, i.e. sin rho = tanh r: the modem's u = sin theta = tanh phi with theta = rho, phi = r. Exact.
   BDF's Weyl transformation f -> f/Omega is the depth shift r -> r + ln Omega, which multiplies the induced boundary
   metric by Omega^2 as epsilon -> 0. The lens's depth y = k ln lambda is then a uniform discrete Weyl transformation
   with Omega = lambda a layer. The discrete one between two conformal quasicrystals of a storey (Q(S) -> Q(M(S)))
   stays red: no storey has a boundary quasicrystal of its own.

## Red first

The tests were written first (tests/e8/test_bulk_boundary.py) and run against an empty physics.e8.bulk: 9 FAIL
(every target that needs the module), 4 xfail, and 2 ok: the two continuum tests of item 5 (BDF's global coordinate
and its Weyl transformation) were green from the start, through modem.projection as it stood.

## Results (computed; exact where integer or polynomial)

1. BDF reproduced. Eq. 6 counted gives eq. 7, M = [[-1, q-2], [2-p, (p-2)(q-2)-1]], det 1, trace 2 gamma;
   lambda_+ = phi^2 ({7,3}), 2 + sqrt3 ({5,4}, {4,5}), each a Pisot unit. The construction itself, on the Coxeter
   group [p, q] over Z[2 cos(pi/p), 2 cos(pi/q)] (2 cos(pi/m) the largest eigenvalue of the path with m - 1 nodes; no
   turn read): rings of vertex completion from one tile
       {7,3}: 7, 21, 56, 147, 385, ...        types (2, 3): (7, 0), (14, 7), (35, 21), (91, 56), (238, 147)
       {5,4}: 10, 40, 150, 560, 2090, ...     types (1, 2): (5, 5), (15, 25), (55, 95), ...
       {4,5}: 12, 48, 180, 672, 2508, ...     types (1, 2): (8, 4), (28, 20), (104, 76), ...
   every ring's type vector is BDF's cell matrix (eqs. 8, 9) times the previous ring's, exactly, seven rings deep;
   the ratio tends to lambda_+ (within 1e-3 at the seventh ring). As predicted.
2. The storeys' chambers (Vinberg): E10's simplex has nine finite vertices and one ideal (E9 left when the last
   node is removed): finite volume, not compact. E11..E14: one ideal and n - 10 beyond the boundary: infinite volume.
   Only E10 among E3..E14. [p, q] signature (2, 1); [3,5,3] (3, 1), compact; [3,5] and [5,3] of order 120. No storey's
   diagram is a path with a label >= 4: no storey's Weyl group is a regular tessellation's group (expected failure).
   THE LEAD HELD, and is published in general: Steinberg's sum for Delta(2, 3, m) is
       1/W(1/t) = (t - 1) P_(m+3)(t) / ((t^m - 1)(t + 1)^2 (t^2 + t + 1)),
   P_n the Coxeter polynomial of E_n = T(2, 3, n - 3); as an identity with xm = t^m kept as a symbol the numerator is
   xm t (t^3 - t - 1) + t^3 + t^2 - 1 = (t - 1) P_n(t), checked against e8.series for E3..E20. So the growth rate of
   the symmetry group of the regular tiling {n - 3, 3} is the storey's stretch lambda_n, for every n >= 10:
   E10 <-> {7,3} (Lehmer), E11 <-> {8,3}, E12 <-> {9,3}. The storey's arms (2, 3, n - 3) are the triangle's angles
   (pi/2, pi/3, pi/(n - 3)). Published: Kellerhals and Liechti 2022 (the growth rates of planar hyperbolic Coxeter
   groups are spectral radii of Coxeter transformations; doi 10.1007/s00031-022-09715-x), McMullen 2002 for (2,3,7).
   The cusped limit Delta(2, 3, oo) (the Farey tiling) grows by the plastic number x^3 = x + 1, lim lambda_n: Pisot
   (Floyd 1992).
3. Salem against Pisot: lambda_10..lambda_16 are Salem, none Pisot; BDF's lambda_+ of the storey's own tiling
   {n - 3, 3} is Pisot with gamma = (n - 7)/2: E10 phi^2, E11 2 + sqrt3, E12 (5 + sqrt21)/2. One tiling, two counts:
   by word length (crossing one wall a step) it grows by the Salem lambda_n; by vertex completion (one layer a step)
   by the Pisot lambda_+. ln lambda_+ / ln lambda_10 = ln phi^2 / ln(Lehmer) = 5.93: no whole number of letters a
   layer. The storey's stretch inflates no quasicrystal (Solomyak 1997: non-Pisot self-similar tilings of the line are
   weakly mixing, no Bragg peaks): expected failure, stated as the target.
4. E8 carries the inflation of E10's boundary: Phi (e8.icosian) squared on the Z[phi]-line of any simple root, basis
   (Phi e, e) ordered by length phi : 1, is [[2, 1], [1, 1]] = BDF's {7,3} cell matrix (2, 3) -> (223, 23), the same
   for all eight roots; Phi^-2 = [[1, -1], [-1, 2]] integral: lossless deflation. Phi^8 = [[34, 21], [21, 13]],
   eigenvalue phi^8. Run 2729 has the screen's own inflation (the tick's Sigma, unit phi) and its self-sameness; not
   repeated here.
   {3,5,3} on [3,5,3] over Z[phi]: rings from one icosahedron 92, 4412, 207362 (types by vertices on the patch:
   (1: 72, 3: 20), (1: 3372, 3: 800, 4: 240), (1: 158412, 3: 37400, 4: 11550)); ratios 47.96, 46.9995 against
   phi^8 = 46.979 (4e-4 off at the third ring; the fourth, about ten million cells, not computed). Nemeth's phi^8
   reached to 1e-3. [3,5,3]'s form over Q(sqrt5) has signature (3, 1) and its Galois conjugate (4, 0): restricted to
   Q, (7, 1) in eight dimensions, as H4's (4, 0) + (4, 0) give E8's (8, 0) through the icosians; no storey has (7, 1)
   (expected failure; not excluded: a (7, 1) sublattice of E10's lattice was not looked for).
5. BDF's global coordinate is the modem's projection: cos rho cosh r = 1, sin rho = tanh r, d rho / cos rho = dr, so
   rho = theta and r = phi (the depth) in u = sin theta = tanh phi. The Weyl transformation f -> f/Omega is the depth
   shift phi -> phi + ln Omega (the boundary metric times Omega^2, the clock N = exp(-2 phi) over Omega^2). The
   observer's step at E12, y -> y + ln lambda_12 (physics.observer), is a uniform shift of this kind; it is not a
   scale symmetry of the conformal quasicrystal on E12's tiling {9,3}, whose scales are powers of (5 + sqrt21)/2
   (degree 2) while lambda_12 has degree 10 (expected failure).

## Predictions against results

Held: 1 (all three counts as predicted, ring by ring), 2 (chambers; signatures; no storey a tessellation group; the
lead, which I gave about even odds for n >= 11: it holds for every n, and is published), 3, 4 (the matrix exactly),
5. Not predicted: E11..E14's chambers have one ideal vertex besides those beyond (n - 10 of them). The {3,5,3} ratio,
predicted "near 47, the test may not pass", came within 4e-4 of phi^8 at the third ring and the test passes at 1e-3.

## Slips

- The first run of the ring test asked for the ratio within 1e-3 after five rings: 385/147 = 2.6190 against
  phi^2 = 2.6180, a convergence slip, not a target miss; the test now takes seven rings (the bar unchanged).
- triangle_growth_denominator_matches_storey first compared numerators in lowest terms; for odd m sympy cancels the
  (t - 1), so it failed at m = 7; it now compares the rational functions themselves (the target unchanged).
- The {3,5,3} rings first took 77 s (einsum over the ring tensor); a product split by the ring's basis takes 6 s.
- I first wrote "found here for every storey" for the triangle identity; Crossref showed Kellerhals and Liechti 2022
  prove the general statement: it is a target reached, with its source, not a new finding.

## Limits

- Vertex completion is counted, not drawn; the quasicrystal on the boundary is read through its cell counts, not
  through its diffraction.
- The {3,5,3} ratio rests on three rings. Its cell types (1, 3, 4) are counted but no 3 x 3 inflation is fitted.
- [3,5,3] inside a storey: only the restriction of scalars in equal dimension was tested.
- No Lean; no hostile read.
