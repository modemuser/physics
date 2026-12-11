# Run 2197: predictions, written before any computation (9 Dec)



## Searched first
`registry.py find` Fock sphere / hydrogen harmonics / quaternionic Hopf; `seen.py` Fock Hopf / Peter-Weyl quaternion.
Fock appears only in CRY-1989 (run 2195: u = tanh ln(p0/p) = xi_4, a reading) and the KS record CRY-1990 (run 2196);
quaternionic Hopf, Peter-Weyl, Cayley transform: no record. The hostile read of 9 Dec evening (section 2) names the
gap: the square's latitude is quadratic in chi, Fock's xi_4 linear in xi.

## A by-hand remark before computing (to be checked)
If Fock's S^3 is identified isometrically with one chronon's S^3 and the modem's u is the latitude of its Hopf square,
T1 cannot hold: xi_4 is a linear function on S^3, the Hopf latitude is constant on the phase circles, and no nonzero
linear function is constant on a great circle through... (every linear function changes along the fibre q e^{i phi}
unless it vanishes on its plane). So the map must be quadratic, or the latitude must be taken with another split.

## Predictions
- **P1 (C1, the half angle).** With eta = (p0 + p)/|p0 + p| (a unit quaternion: real part p0, vector part p),
  eta^2 = (p0 + p)/(p0 - p) (the Cayley transform) is exactly Fock's point xi. Then xi_4 = Re(eta^2) = eta_0^2 - |eta_vec|^2,
  which is omega - alpha for the split of eta into its time part (omega = eta_0^2) and its space part (alpha = |eta_vec|^2),
  FOR EVERY direction of p; cos theta = 2 sqrt(alpha omega) = |xi_vec|. The complex (Hopf) split of the same eta gives
  a latitude that depends on the direction (= -xi_4 for p perpendicular to the Hopf axis i, -1 along it).
  Confidence 95 %.
- **P2 (which split works).** For a partner chi2 = M chi1 (M orthogonal), Re(chi1 conj chi2) = omega - alpha of a split
  (omega = |P chi|^2) for all chi1 iff M = 2P - 1; the image of xi = chi1 conj(M chi1) is all of S^3 for the 1|3 and
  3|1 splits and only a great S^2 for the 2|2 split (the Hopf one): the Hopf square is Fock's sphere of the PLANAR atom
  (p in a plane, its direction the Hopf azimuth). Confidence 85 %.
- **P3 (C2, the relative of two chronons).** xi = chi1 conj(chi2) is a unit quaternion; Fock's SO(4) acts as
  xi -> g xi conj(h) = (g chi1) conj(h chi2): each chronon turned on its own from the left (CRY-192's left threes); a
  common right turn (chi1 k, chi2 k) leaves xi fixed (an SU(2) gauge, the quaternionic Hopf fibre, which contains the
  Hopf phase). xi_4 = Re(chi1 conj chi2) = cos(angle between the two chronons). C1 is a gauge of C2: for every pair
  there is k with chi2 k = conj(chi1 k), and then xi = eta^2 with eta = chi1 k. D^j(chi1 conj chi2) =
  D^j(chi1) D^j(chi2)^dag (j = 1/2, 1, 3/2). p = 0 is chi2 = chi1, p = p0 right angles, p -> infinity chi2 = -chi1
  (a chronon and its opposite). Confidence 95 %.
- **P4 (hydrogen exactly).** Fourier transforms of the textbook 1s, 2s, 2p, 3s, 3p, 3d position states, with
  p0 = 1/n (atomic units), equal const * (p0^2 + p^2)^(-2) * Y(xi) with Y a harmonic homogeneous polynomial of degree
  n - 1 on R^4; all such Y lie in the span of the matrix elements of D^((n-1)/2), which has dimension n^2 (n = 1..5).
  1s normalised: phi_1s = (2 sqrt 2/pi)(1 + p^2)^(-2). Confidence 90 % (risk: conventions, signs).
- **P5 (not the oscillator directly).** f(eta^2), f harmonic of degree n - 1 in xi, is homogeneous of degree 2(n - 1)
  in eta (the KS shell number N = 2(n - 1)) but NOT harmonic in eta for n >= 2. Confidence 80 %.
- **P6 (T3, the hidden phase).** Turning chi1 by its own phase, chi1 -> chi1 e^{i phi}, moves Fock's point by a left
  turn: xi -> exp(phi X1) xi with X1 = chi1 i conj(chi1), chi1's Hopf square. So the phase each chronon's square forgets
  is a turn of Fock's SO(4) about that chronon's own Hopf direction (left: (L + A)/2; for chi2 right: (L - A)/2): a
  Runge-Lenz-and-rotation turn. A common phase of both is invisible. Confidence 90 %.
- **P7 (C3, quaternionic Hopf).** With (q1, q2) = (sqrt(omega) chi1, sqrt(alpha) chi2): (|q1|^2 - |q2|^2, 2 q1 conj q2) =
  (u, cos theta xi), xi = chi1 conj chi2; stereographic y = q1 q2^(-1) = e^phi xi. So in C3 the modem's u is the
  pair's share, a coordinate ORTHOGONAL to Fock's S^3: T1 fails for C3; Fock's S^3 is the equator / the angular part.
  Confidence 85 %.
- **P8 (across holons).** Level n is D^((n-1)/2)(chi1 conj chi2): Sym^(n-1) of chi1's spinor times Sym^(n-1) of chi2's,
  contracted over the gauge index: n - 1 copies of the pair, 2(n - 1) chronon spinors (the KS shell N); raising n by one
  adds one pair (one spinor each side; run 2196's a^dag b^dag). The trace removed is the determinant (det M(chi) = |chi|^2
  = 1), i.e. a pair of copies contracted to the singlet; on the unit chronons it is not a new state, so "trace-free" is
  forced by Peter-Weyl (L^2(SU(2)) = sum V_j (x) V_j*, each level once), and is equivalent to bosonic symmetry of each
  side's spinors separately. Counts n^2 for n = 1..6. Confidence 85 % (the counting); the identification of a copy with
  a holon is a reading.
