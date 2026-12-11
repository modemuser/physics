# Run 2201: the chronon's two squares and the storeys; the storey stretch against Fock's ladder; the SO(4)s on one quaternionic pair (9 Dec)


Files: `predictions.md` (written before computing), `run.py`, `out.txt` (about 60 s, 78 MB peak; sympy, Fractions;
the lambda_n are in digits).

## Searched first
`registry.py find`: "rapidity E10 shares", "Hopf latitude Minkowski E12", "two squares chronon" (no hits at
threshold); "rapidity" (BOD-002, BOD-003, BOT-133: u = tanh(rapidity), a body's clock); "E12 complement signature"
(CRY-761, CRY-871: the four null links, Gram 1 - J, signature (3,1); CRY-1413, CRY-1462; H-045). `seen.py`:
"rapidity shares", "plain square Hopf", "Fock ladder storey", "Salem Fock", "gamma factor modem" (0 each);
"rapidity" -> HL-35 (MAP-old.md: CRY-1583 to CRY-1585 already have the step (1, u) under three forms, with E8, E9 and
E10 positive, degenerate and Lorentzian on a plane each; CRY-1508/1510: E10 adds the second null direction).
Read: lab notes of runs 2195 to 2198; CRY-1987 to CRY-1999 with their open notes; the hostile read of 9 Dec night
(item 3 asked for this comparison of quadratic forms); CRY-831, CRY-844, CRY-192, CRY-202, CRY-1281, CRY-1902,
CRY-1913, CRY-1923; src/python/physics/spacetime.py and src/python/physics/frame.py (v = sum f_i n_i, T = sum f_i, <v,v> = sum f^2 - T^2).
No record compares the two latitudes on one fibre, puts Hopf's form against the storeys' signatures, tests the
stretch against Fock's ladder, or runs the SO(4) census on a pair.

## Notation
q = q0 + q1 i + q2 j + q3 k = z1 + z2 j (CRY-844), omega = |z1|^2, alpha = |z2|^2, phase q -> q e^{i psi}.

$$h(q) = |z_1|^2 - |z_2|^2 = \langle q, i q \bar i\rangle\ \ (2,2),\qquad p(q) = \mathrm{Re}(q^2) = q_0^2 - |\vec q|^2 = \langle q, \bar q\rangle\ \ (1,3).$$

## Results

### Test 1: which square, which storey (computed exactly unless marked)
- Census by hand, checked: every form <q, M q> with M an orthogonal involution has signature fixed by tr M:
  4, 2, 0, -2, -4 <-> (4,0), (3,1), (2,2), (1,3), (0,4). Hopf's M is conjugation by i (tr 0, det +1, a rotation);
  the plain square's M is q -> conj q (tr -2, det -1, a reflection). The two squares are the two classes of
  nontrivial involution: a half turn in a plane (Hopf) against a mirror in a hyperplane (plain).
- Reading A, (t; x) = (q0; q_vec) in orthonormal coordinates: E12's form |x|^2 - t^2 = -p(q). The plain latitude IS
  E12's form, up to the sign convention. A tautology once the reading is made; said as one.
- Reading B, the chronon's four numbers as coefficients on the four null links (frame.py's v = sum f_i n_i):

  $$\langle v,v\rangle = |q|^2 - 4\langle q,e\rangle^2 = -|q|^2 - 2\,\mathrm{Re}\big((q\bar e)^2\big),\qquad e = \tfrac12(1+i+j+k),$$

  for every q (exact). So E12 reads the plain latitude about the time axis e, a Hurwitz unit (a fixed turn), shifted
  and scaled; its light cone on unit chronons is Re((q conj e)^2) = -1/2, the chronons 60 degrees from e. The four
  links are 1, i, j, k: unit chronons, all on that cone. The 24 Hurwitz units (the four's 24 roots, CRY-202): 2
  time-like (+-e), 16 null, 6 space-like.
- Sylvester (by hand): Hopf's (2,2) form is no storey's. The complements of E8 have signature (n - 9, 1) (E10 (1,1),
  E11 (2,1), E12 (3,1), E13 (4,1), E14 (5,1), physics.spacetime.signature); E9's complement is the null line delta (form 0).
  No real linear map carries h to a multiple of any of them. Only E12 carries a four-dimensional form, and it is the
  plain square's.
- **The exact relation on one chronon** (P1.4 HELD). Along the Hopf fibre, z1 = sqrt(omega) e^{i phi1}:

  $$p(q\,e^{i\psi}) = \omega\cos 2(\psi+\varphi_1) - \alpha = \tfrac12\big[(1+u)\cos 2\psi' - (1-u)\big],\qquad h = \omega - \alpha = u .$$

  So Hopf's latitude is the plain latitude maximised over the phase that Hopf forgets; the minimum is -1, the phase
  average is -alpha = (u - 1)/2. They are not related by a fixed turn (different signatures), not by Cayley and not by
  a half angle. They agree exactly where h - p = 2 q1^2 = 0: the hyperplane q1 = 0, the gauge slice "z1 real", which
  meets each fibre at q and -q (over the pole u = -1, where z1 = 0, the whole fibre lies in it). On that slice Fock's
  xi_4 = p = u = sin theta, so chi_F = pi/2 - theta: CRY-1989's reading is exactly this gauge slice, and CRY-1995's
  map is the same chronon away from it.
- Which storey reads Hopf's u (computed exactly; the storey naming a reading). Hopf's square lands on E12's light
  cone: (t; x) = (|q|^2; q i conj q) is null in reading A. Its latitude is read on the (1,1) plane (t, x_i), where
  t^2 - x_i^2 = 4 alpha omega. With the shares on E10's two null links, v = omega n_1 + alpha n_2 (Gram [[0,-1],[-1,0]]):

  $$\langle v,v\rangle = -2\alpha\omega,\quad T = \alpha+\omega = 1,\quad u = \tanh\varphi,\quad \frac{\sqrt{-2\langle v,v\rangle}}{T} = 2\sqrt{\alpha\omega} = \operatorname{sech}\varphi = \cos\theta = \frac1\gamma .$$

  The modem's cos theta is the time-dilation factor of the share vector in E10's plane. (That E10 is Lorentzian on
  this plane is CRY-1585; the new part is the chronon's two latitudes placed against it.)
- **Answer to the brief's question.** In part. E12 reads the plain square (reading A exactly; reading B after the
  fixed turn by e). "E9 reads Hopf's" FAILS as posed: E9's form is degenerate and reads only the total
  t = |q|^2 = alpha + omega (the One), neither latitude. Hopf's latitude is a velocity on a (1,1) plane, which is E10's
  complement; Hopf's form itself, (2,2), belongs to no storey. A reading of the split, stated as one: the Hopf square
  treats the chronon as light (its square is a null vector of E12 and the latitude is a direction on the sky, the
  Hopf base S^2); the plain square treats the chronon as a vector of E12 (its latitude is its norm, Fock's xi_4 for
  (p0; p)). The modem's equator u = 0 is, in the plain reading, E12's light cone of (p0; p) (p = p0).

### Test 2: the storey stretch against Fock's ladder (NO; plain)
- The Coxeter polynomial formula equals the characteristic polynomial of the product of the n reflections built from
  core's Cartan matrix, n = 5..13 (exact).
- **No ladder.** lambda_n (n >= 10) is a root of the monic integer C_n with C_n(0) = 1. By hand: if lambda^k were
  rational it would be an integer m >= 2 (algebraic integer); the minimal polynomial f of lambda divides x^k - m, so
  |f(0)| = m^(deg f / k) > 1; but f divides C_n, so |f(0)| divides 1. Contradiction: no number of storey steps
  multiplies a momentum by a ratio n'/n of Fock levels. In digits: ln lambda_n = 0.1624 (E10), 0.2321 (E12),
  0.2810 (E30), up to ln(plastic) = 0.28120, below ln 2 = 0.6931, Fock's first step. A single boost gives an
  arithmetic ladder in Mercator's phi; Fock's levels sit at ln n. (P2.1 HELD.)
- Under n - 9 <-> E and the smallest Coxeter angle 2 pi/h <-> p0: n - 9 = -5..-1 for E4..E8 against
  1/h^2 ratios 36, 225/16, 25/4, 25/9, 1. Not Fock's -1/n^2. (P2.4 HELD.)
- **What holds: three Fock s-waves.** Exactly, for n = 4..20:

  $$\frac{C_n(x)}{x^{n/2}} = U_n(c) - U_{n-4}(c) - U_{n-6}(c),\qquad c = \cos\tfrac z2\ \ (x = e^{iz}),\qquad U_k(\cos\chi) = \frac{\sin (k+1)\chi}{\sin\chi}.$$

  U_k(cos chi) is Fock's s-wave of level k + 1 at polar angle chi on S^3; at c = cosh(eta/2) it is its continuation
  to the hyperboloid. So below the modem the storey's polynomial is a sum of three bound s-waves (levels n + 1, n - 3,
  n - 5) at chi = z/2; above it the same sum of scattering waves; E9 is threshold. This is CRY-1913 divided by
  sin(z/2); the Fock naming is a reading (any reciprocal polynomial is a Chebyshev sum; the three-term form with
  steps 4 and 6 is the E_n content). E8: C_8 = Phi_30 divides (x^30 - 1)/(x - 1) = x^(29/2) U_29(cos(z/2)): E8's
  Coxeter angles are the eight primitive nodes of the level-30 s-wave (exponents 1, 7, ..., 29). Generic for any
  element of order 30; the 30 is the day's.

### Test 3: SO(4)s on one quaternionic pair (chi1, chi2) in R^8 = H + H (computed exactly)
Dimension of the part of each so(4) that fixes each latitude (6 = all of it):

| SO(4) on (chi1, chi2) | u_H (Hopf, chi1) | u_P (plain, chi1) | xi_4 = <chi1,chi2> (Fock) | u_C3 = pair share |
|---|---|---|---|---|
| S1 point SO(4) on chi1 (the four's; CRY-192, run 2193) | 2 | 3 | 0 | 6 |
| S2 point SO(4) on both alike (a chi b-bar) | 2 | 3 | **6** | 6 |
| S3 Fock's, left on each (g chi1, h chi2) (CRY-1996) | 4 | 3 | 3 | 6 |
| S4 right on each | 4 | 3 | 3 | 6 |
| S5 SO(3) x SO(3), rotations of each | 4 | 6 | 3 | 6 |
| KS U(2) = SU(2)_L x U(1)_R on chi1 (of 4) | 2 | 1 | 0 | 4 |

- Hopf's u of a chronon is fixed by no SO(4) acting on that chronon; only the torus U(1)_L x U(1)_R about i (P3.1 HELD).
- Fock's latitude xi_4 is fixed by S2 alone: there the left SU(2) turns Fock's point as a rotation (a xi conj a) and
  the right SU(2) is the gauge. Fock's own S3 moves it (it is the symmetry of the sphere; its fixing part is the
  diagonal, the rotations).
- **Fock's SO(4) is the stabiliser of the pair share** (P3.2 HELD): Sp(2) acting on H^2 from the left is a closed
  10-dimensional subalgebra of so(8), commuting with the common right SU(2) (the gauge); the part fixing
  u_C3 = |chi1|^2 - |chi2|^2 is 6-dimensional and is S3. Sp(2) = Spin(5) is the symmetry of the S^4 of run 2197's C3
  and run 2198's Madelung lens; the degree-K harmonics of S^4 have the dimension of Fock's levels 1..K+1 together
  (1, 5, 14, 30, 55, 91, 140, checked K = 0..6; the branching SO(5) -> SO(4) is textbook, from memory). So the
  modem's u as the pair share is the axis of S^4, and at each latitude u Fock's S^3 is the latitude sphere.
- **Inside E8** (so(4) in so(16) in E8, 16 = the pair's R^8 + 8 trivial; weights of 120 + 128 peeled):
  S1, S3, S4 give the same 248 = (1,0) + (0,1) + 12 (1/2,1/2) + 32 (1/2,0) + 32 (0,1/2) + 66 (0,0), both chiralities
  of the 128 (P3.3 HELD, 50 %): the four's point SO(4) and Fock's SO(4) carry identical content in E8 although their
  8-dimensional actions differ ((1/2,1/2) + 4 (0,0) against (1/2,0) + (0,1/2)). S2 and S5 give
  (1,1) + 11 (1,0) + 11 (0,1) + 32 (1/2,1/2) + 45 (0,0): a (1,1) in one E8, but for S2 the labels are
  (rotation, gauge), not hydrogen's (j,j), and for S5 (rotations of chi1, rotations of chi2): a label match only.
  For the conflict noted on CRY-1987/CRY-1990: the counts of CRY-1986/1987 are the same under either SO(4), so the
  counts cannot decide which one is the atom's; what differs is the meaning of the (1/2,1/2) (n = 2 in Fock's
  reading, fibre-charged in KS's).

## Failed predictions
- P1.5 in part: "E9 reads Hopf" fails as posed (E9's form reads neither latitude); Hopf's u is read on a (1,1)
  plane (E10's) and Hopf's form belongs to no storey. Predicted in this refined form at 75 %; the brief's version fails.
- P3.3 refined: S2 and S5 have the same branching as each other (not predicted); S2 holds a (1,1) (predicted "n up to 2").
- No other prediction failed.

## Slips
- run.py first carried a dead block in the Coxeter-matrix builder and a no-op `.subs({})` line; removed before the
  recorded run. The statement "-1 - 2 Re((q conj e)^2) on |q| = 1" is checked through the identity for every q.

## Limits
- Reading A and reading B are the two ways the records attach four numbers to E12 (orthonormal (t; x) and the link
  coefficients); that a chronon's four numbers ARE an E12 vector is a reading.
- E8 branchings are equal characters on the 248 (linear equivalence); conjugacy of S1 and S3 inside E8 is not shown.
- Only five SO(4)s (and KS's U(2)) on one pair, as the brief asked; no search of all so(4) in so(8).
- SO(5) -> SO(4) branching of S^4 harmonics checked by dimension only.
- The Fock naming of the U_k in Test 2 is a reading; nothing there fixes p0, m or alpha.

## NEW relative to earlier records
- vs CRY-1990 / CRY-1995 / CRY-1989 and the hostile read's item 3: the two latitudes as the two involution classes
  (2,2) and (1,3); the exact relation on one fibre p = omega cos 2psi' - alpha (Hopf = max over the phase, average
  -alpha); agreement exactly on the gauge slice q1 = 0, where CRY-1989's chi_F = pi/2 - theta holds.
- vs CRY-761 / CRY-871 / CRY-1902: E12's form in link coefficients is the plain latitude about e = (1+i+j+k)/2;
  the four links are unit chronons on that cone; Hopf's (2,2) is no storey's form; Hopf's u on E10's plane with
  cos theta = 1/gamma (beside CRY-1585).
- vs CRY-1913 / CRY-1923: the stretch is not Fock's ladder (no power of lambda_n is rational, ln lambda_n < ln 2);
  the storey polynomial as U_n - U_(n-4) - U_(n-6) at cos(z/2).
- vs CRY-1986 / 1987 / 1988 / 1990 / 1996: SO(4) census on a pair; Fock's SO(4) = Stab_Sp(2)(pair share); the four's
  and Fock's SO(4) have the same 248 branching; xi_4 is fixed only by the point SO(4) on both alike.
