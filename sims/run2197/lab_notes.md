# Run 2197: Fock's sphere on the modem. The map is the chronon's plain square, eta^2 (Cayley), not its Hopf square; Fock's point is the relative turn of two chronons; level n is n - 1 copies of the pair (9 Dec)



Files: `predictions.md` (written before computing), `run.py`, `out.txt` (11 s, 97 MB peak; sympy and rationals only).

## Searched first
`registry.py find` (Fock sphere; hydrogen harmonics; quaternionic Hopf) and `seen.py` (Fock Hopf; Peter-Weyl quaternion).
Fock is in CRY-1989 only (run 2195: u = tanh ln(p0/p) = xi_4, a reading, S^3 against the modem's S^2) and in CRY-1990's
context (run 2196, KS). No record has the Cayley transform, the quaternionic Hopf map, Peter-Weyl, or Fock's point as
a product of chronons. Read: runs 2195 and 2196 (lab notes, out), the hostile read of 9 Dec evening (it names the gap:
the Hopf latitude is quadratic in chi, Fock's xi_4 linear in xi), CRY-1987, 1989, 1990, 192, 202, 844, BOT-102, BOT-103.

## Tested, predicted
Candidates C1 (half angle), C2 (relative of two chronons), C3 (quaternionic Hopf of a pair), each against T1 (xi_4 =
the modem's u for every direction of p), T2 (Fock's SO(4) natural on chronons), T3 (meaning of the phase the Hopf
square forgets); hydrogen verified exactly; the construction across holons. Eight predictions, see predictions.md.

Convention: q = z1 + z2 j, z1 = q0 + q1 i, z2 = q2 + q3 i (CRY-844); M(q) = [[z1, z2], [-conj z2, conj z1]].

## Results

### 0. Why the Hopf square cannot be Fock's map (computed; and by hand)
A linear function c.q is constant along every phase circle q e^{i phi} only for c = 0 (solved exactly). The Hopf
latitude is constant along them. So no identification of Fock's S^3 with one chronon's S^3 makes Fock's (linear)
xi_4 equal the Hopf (quadratic) latitude: the gap of CRY-1989 / the hostile read is a theorem, not a convention. Reproduced:
with xi read as a chronon, its Hopf latitude is -1 for p along the Hopf axis and 1 - 2 xi_4^2 at right angles.

### 1. C1: Fock's map is the chronon's plain square (computed exactly; T1 HOLDS for every direction)
With eta = (p0 + p)/|p0 + p| (real part p0, vector part the momentum p):

$$\xi = \eta^2 = \frac{p_0 + \vec p}{p_0 - \vec p}\quad(\text{Cayley}),\qquad \xi_4 = \eta_0^2 - |\vec\eta|^2,\qquad \vec\xi = 2\eta_0\vec\eta .$$

Splitting eta into its time part and its space part, omega = eta_0^2 = p0^2/(p0^2 + p^2), alpha = |eta_vec|^2 = p^2/(p0^2 + p^2):

$$u = \omega - \alpha = \xi_4,\qquad \cos\theta = 2\sqrt{\alpha\omega} = |\vec\xi|,\qquad \frac{\omega}{\alpha} = e^{2\varphi},\ \ \frac{p}{p_0} = e^{-\varphi},$$

for every direction of p (sympy, 0). So the modem's formula (u = omega - alpha, cos^2 theta = 4 alpha omega) is
Fock's sphere exactly, when the two shares are the time and space parts of one chronon read as (t; x) = (p0; p), and
the curling up is the square q -> q^2 (polar angle doubled, chi_F = 2 zeta with tan zeta = p/p0), not the Hopf square
q -> q i conj q. xi_4 = Re(eta^2) is BOT-102's "determinant Re(q^2)" of a half. The Hopf (z1 | z2) split of the same
eta gives -xi_4 for p perpendicular to the Hopf axis i and -1 along it (computed): that is the gap, located.

### 2. Which split works (computed exactly; uniqueness by hand)
For a partner chi2 = M chi1 with M = 2P - 1 (P a projection), xi = chi conj(M chi) has Re xi = omega - alpha and |xi| = |chi|^2
for every split. Its image: the 1|3 and 3|1 splits (also tilted by a rational rotation) give Jacobian rank 4, all of
S^3; the 2|2 split (the Hopf one, also tilted) gives rank 3: a great S^2, and there xi = (chi i conj chi) conj(i),
the Hopf square times a fixed unit. By hand: every 2|2 involution of R^4 is q -> a q b with a, b pure unit quaternions,
so xi = chi conj(b) conj(chi) conj(a) lies in one great S^2; and <M chi, chi> = |chi|^2 forces M chi = chi, so for a
fixed orthogonal partner the split determines M. So: the time|space split is the only one (up to omega <-> alpha and
the choice of time axis) that fills Fock's S^3; the Hopf split fills a great S^2, which is Fock's sphere for p in a
plane (checked: for eta = p0 + p_y j + p_z k, (eta i conj eta) conj(i)/|eta|^2 is Fock's xi with p_x = 0): the modem's
own sphere (theta, beta) is the planar section of Fock's S^3, beta the direction of p in that plane.

### 3. C2: Fock's point is the relative turn of two chronons (computed exactly; T2 HOLDS)
xi = chi1 conj(chi2); xi_4 = <chi1, chi2> = cos(angle between them). (g chi1) conj(h chi2) = g xi conj(h): Fock's
SO(4) = SU(2) x SU(2) is each chronon turned on its own from the left (CRY-192's left threes, one per chronon). A
common right turn (chi1 k, chi2 k) leaves xi fixed: an SU(2) gauge containing the Hopf phase. M(chi1) M(chi2)^dag =
M(xi), and D^j(chi1 conj chi2) = D^j(chi1) D^j(chi2)^dag (j = 1/2, 1, 3/2; unitary basis; rational chronons).
C1 is a gauge of C2: for three rational pairs a unit k with chi2 k = conj(chi1 k) was built in exact radicals, and
eta = chi1 k has eta^2 = xi. So T1 holds in C2 in the gauge where the partner is the conjugate (t; -x).
Ends: p = 0 is chi2 = chi1; p = p0 (the modem's equator, u = 0) the two at right angles; p -> infinity chi2 = -chi1, a
chronon and its opposite (a reading of where "the root and its opposite" sits).

### 4. Hydrogen exactly (computed exactly; the radial functions from memory, checked normalised)
Fourier transforms of 1s, 2s, 2p, 3s, 3p, 3d (Laplace formula, exact; each int F^2 p^2 dp = 1):
F_nl(p) (p0^2 + p^2)^2 / |xi_vec|^l with p0 = 1/n is a polynomial in xi_4 of degree exactly n - 1 - l in all six cases.
Assembled with the solid harmonic, the 4D functions are

$$1s: 1,\quad 2s: \xi_4,\quad 2p: \xi_3,\quad 3s: 3\xi_4^2 - |\vec\xi|^2,\quad 3p: \xi_4\xi_3,\quad 3d: 2\xi_3^2 - \xi_1^2 - \xi_2^2$$

(up to constants), all harmonic on R^4, all in the span of the entries of D^((n-1)/2)(xi); the entries of D^j span
exactly the (2j+1)^2 = n^2 harmonics of degree 2j (n = 1..5). With Yhat unit on S^3 (volume 2 pi^2):
phi_nl0(p) = c (p0^2 + p^2)^(-2) Yhat(xi) with |c| = 4 p0^(5/2) for all six (Fock's normalisation, now checked).

### 5. The states as functions of chronons (computed exactly)
- C1: Y(eta^2) has degree 2(n - 1) in eta (KS's shell number N) but is NOT harmonic in eta for 2s, 3s, 3p, 3d (it is
  for 1s and 2p). So the plain square is not the KS map; the shared count N = 2(n - 1) is a count.
- C2: Y(chi1 conj chi2) has bidegree (n - 1, n - 1) and is harmonic in chi1 and in chi2 separately, for all six.

### 6. T3: the forgotten phase (computed exactly; its naming a reading)
chi1 -> chi1 e^{i phi} moves Fock's point by a LEFT turn about chi1's own Hopf square:

$$\xi \to (\cos\phi + \sin\phi\,X_1)\,\xi,\quad X_1 = \chi_1 i\bar\chi_1;\qquad \chi_2 \to \chi_2 e^{i\phi}:\ \xi \to \xi\,(\cos\phi - \sin\phi\,X_2);$$

the same phase on both: xi unchanged. d xi_4/d phi = -X1 . xi_vec: it changes |p|, so it is not a rotation. In Fock's
SO(4) a left turn is half rotation (g xi conj g) and half the Lenz-type turn (g xi g) (by hand; the identification of
SU(2)_L with (L + A)/2 is textbook, from memory). Reading: the phase each chronon's square cannot see is, on the atom's
sphere, a turn about that chronon's light-like direction which mixes rotation and Runge-Lenz; only the relative phase
of the two chronons is seen.

### 7. C3: quaternionic Hopf of a pair (computed exactly; T1 FAILS as posed)
(q1, q2) = (sqrt(omega) chi1, sqrt(alpha) chi2) -> (|q1|^2 - |q2|^2, 2 q1 conj q2) = (omega - alpha, 2 sqrt(alpha omega) xi),
xi = chi1 conj chi2, on S^4; stereographic y = q1 q2^(-1) = sqrt(omega/alpha) xi = e^varphi xi. The modem's u is then the
pair's share, a fifth coordinate orthogonal to Fock's S^3: Fock's S^3 is the angular part (the equator u = 0), and
Mercator's varphi the log-radius of y in R^4. Fibre: the common right SU(2) of Part 3. Not Fock's xi_4.

### 8. Across holons (computed exactly for the counts; the holon reading is a reading)
Write each copy of the pair as the 2 x 2 matrix xi_ab = (M(chi1) M(chi2)^dag)_ab (one 4-vector, (1/2,1/2)). For k = n - 1
copies, polynomials symmetric in the k left indices and separately in the k right indices span exactly n^2 = 4, 9, 16,
25 and are all harmonic; all of Sym^k of the 4-vector spans C(k+3, 3) = sum of (d+1)^2, d = k, k-2, ... (10, 20, 35). The
removed part is the determinant, det M(xi) = |xi|^2 = |chi1|^2 |chi2|^2 = 1, i.e. two copies contracted into the singlet.

The construction (C2 + Peter-Weyl):

$$\psi_{n}(\chi_1,\chi_2) \in \mathrm{span}\,D^{j}_{mm'}(\chi_1\bar\chi_2) = \sum_k D^j_{mk}(\chi_1)\,\overline{D^j_{m'k}(\chi_2)},\qquad j = \tfrac{n-1}{2} .$$

- Level n is n - 1 copies of the pair: Sym^(n-1) of chi1's spinor times Sym^(n-1) of chi2's, contracted over the gauge
  index: 2(n - 1) chronon spinors, KS's shell N = 2(n - 1); n^2 states = dim V_j (x) V_j.
- Raising n by one adds one copy of the pair: one spinor on each side (run 2196's raiser a^dag b^dag; run 2195's one
  more copy of the 4-vector).
- What is forced: on unit chronons the trace is 1, so it is not a new state; the functions of degree <= n - 1 on S^3 are
  levels 1..n each once (Peter-Weyl, L^2(SU(2)) = sum V_j (x) V_j*), so "trace-free" is forced as "what is new at
  degree n - 1". Equivalently each side's n - 1 spinors are bosons separately (symmetric); exchange symmetry of whole
  copies alone gives all of Sym^(n-1), levels n, n - 2, ... together. If the n - 1 copies are the same pair (one Fock
  point), the symmetry is automatic; if they are distinct (copies in different holons, run 2195), it is a choice.

## Failed predictions and refinements
- P5 refined: Y(eta^2) is harmonic in eta for 1s and 2p, not for 2s, 3s, 3p, 3d (predicted "not harmonic for n >= 2").
- P7: as predicted, C3 does not give Fock's xi_4 as its latitude (T1 fails for C3).
- P2: one slip in the first check of "xi = (chi i conj chi) i": the factor is conj(i), fixed.
- No other prediction failed.

## Slips
Three checks printed False before being fixed (code, not mathematics): a subs applied after simplify (the 1 - 2 xi_4^2
check), an operator-precedence slip in the stereographic check, and a missing |chi1|^2 in the d xi_4/d phi check. All
fixed, rerun, and every printed check now reads True.

## Limits
- The hydrogen radial functions, Fock's construction, KS, Peter-Weyl and the SU(2)_L <-> (L + A)/2 dictionary are
  textbook from memory; checked here exactly where stated (normalisations, harmonicity, spans, Fock's constant).
- That an atom's momentum-space amplitude IS a function of a chronon (C1) or of a pair (C2) is a reading; so is the
  identification of a copy of the pair with a holon. Nothing here fixes p0 = m Z alpha/n, m or alpha (put in, CRY-1989).
- The time|space split is not the chronon's complex split of CRY-844 / CRY-1990: the modem's formula holds in both,
  for different splits. Which split the modem uses for an atom is open; the one that fills Fock's S^3 is time|space.
- Which SO(4) inside E8 is the atom's (CRY-1990 vs CRY-1987) is not settled here; C2 says Fock's SO(4) is the left
  turns of TWO chronons (one SU(2) on each), not the point SO(4) of one.

## NEW relative to earlier records
- vs CRY-1989 (u = xi_4 as a reading, S^3 against the modem's S^2): the map is found: xi = eta^2 (Cayley), eta = (p0; p),
  u = omega - alpha for the time|space split, for every direction; the modem's S^2 is the planar section.
- vs CRY-1990 (the Hopf/KS square, u its latitude): the Hopf latitude can never be Fock's xi_4 (no fibre-invariant linear
  function); the Hopf split fills only a great S^2; the plain square fills S^3. Two squares of one chronon: q i conj q
  (Hopf, phase-blind, S^2) and q q (Cayley/Fock, sign-blind, S^3).
- vs CRY-1987 (level n as n - 1 symmetrised traceless copies of the 4-vector, a reading): each copy is a pair of
  chronons, xi = chi1 conj chi2; the trace is the determinant |chi1|^2 |chi2|^2; trace-free is forced by Peter-Weyl on
  unit chronons; the states are D^j(chi1) D^j(chi2)^dag, harmonic in each chronon; the chronon count is KS's N.
