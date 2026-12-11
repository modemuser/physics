# Run 2201: predictions (written before any computation, 9 Dec)

Searched first (see lab_notes.md): the two squares are CRY-1990 (Hopf/KS) and CRY-1995 to CRY-1997 (plain square,
pair); the modem as E8 positive / E9 degenerate / E10 Lorentzian on a plane is CRY-1585 (HL-35); u = tanh(rapidity)
is BOD-002/BOD-003/BOT-133; E12's form on the four null links is 1 - J, signature (3,1) (CRY-761, CRY-871); the
complements are U + A_(n-10), signature (n-9,1) (CRY-1902, run 2196 D5); the storey function is CRY-1913/CRY-1923.

Notation. q = q0 + q1 i + q2 j + q3 k = z1 + z2 j, z1 = q0 + q1 i, z2 = q2 + q3 i (CRY-844); phase q -> q e^{i psi}.
Hopf latitude h(q) = |z1|^2 - |z2|^2 = <q, M_H q>, M_H = diag(1,1,-1,-1) (= conjugation by i).
Plain latitude p(q) = Re(q^2) = q0^2 - |q_vec|^2 = <q, M_P q>, M_P = diag(1,-1,-1,-1) (= conjugation q -> conj q).

## Test 1: which square, which storey
P1.1 (certain; a tautology to be said as one) Reading A, (t; x) = (q0; q_vec) in orthonormal Minkowski coordinates:
     E12's form (signature (3,1), space positive) is |x|^2 - t^2 = -p(q). The plain latitude IS E12's form, sign flipped.
P1.2 (90 %) Reading B, the chronon's four numbers as the coefficients on the four null links (v = sum q_i n_i, Gram
     1 - J): <v,v> = |q|^2 - (sum q_i)^2 = |q|^2 - 4<q, e>^2 with e = (1 + i + j + k)/2 (a Hurwitz unit); on unit
     chronons <v,v> = -1 - 2 Re((q conj e)^2): the plain latitude about the time axis e, affinely. Light cone at
     Re((q conj e)^2) = -1/2 (60 degrees from e). The four links 1, i, j, k are null unit chronons. Of the 24 Hurwitz
     units: 2 time-like (+-e), 16 null, 6 space-like.
P1.3 (certain, Sylvester) Hopf's form has signature (2,2); no storey's complement has (2,2) (they are (n-9,1));
     no real linear map takes h to a multiple of E12's form. The plain (1,3) form is E12's only.
P1.4 (85 %) The exact relation on one chronon, along its Hopf fibre: with omega = |z1|^2, alpha = |z2|^2,
     z1 = sqrt(omega) e^{i phi1}:   p(q e^{i psi}) = omega cos 2(psi + phi1) - alpha.
     So h = max over the phase of p, and the phase average of p is -alpha = (h - 1)/2. They agree exactly on q1 = 0
     (h - p = 2 q1^2), a great S^2 that meets each Hopf fibre twice; on it Fock's chi_F = pi/2 - theta (CRY-1989's
     reading is the statement on that gauge slice). Not a fixed turn, not Cayley, not a half angle.
P1.5 (75 %, a reading to be stated as such) Storey reading: Hopf's latitude is the velocity u = x_i/t in the (1,1)
     plane (t, x_i) of the null vector q i conj q: the light-cone pair (omega, alpha) on E10's two null links gives
     <v,v> = -2 alpha omega = -cos^2(theta)/2 with T = alpha + omega = 1: cos theta = 1/gamma. E9's complement (delta
     alone) sees only t = |q|^2. So: "which square" = "which storey reads it" holds in the form: E10's plane reads
     Hopf's u (one chronon, light: its square is on E12's cone, the latitude is a direction on the sky), E12 reads
     the plain square (the chronon as a vector, its norm). Not "E9 reads Hopf": E9's form reads neither latitude.

## Test 2: the storey stretch against Fock's ladder
P2.1 (95 %) No. lambda_n (n >= 10) is a root of a monic integer polynomial in (1, 2), hence an irrational algebraic
     integer; no power of it is a ratio n'/n of Fock levels; ln lambda_n < ln(plastic) = 0.2812 < ln 2 (the first Fock
     step). Any single boost gives an arithmetic ladder in phi; Fock's is ln n (the multiplicative monoid of the
     integers).
P2.2 (80 %) Exact identity: C_n(x)/x^(n/2) = U_n(c) - U_(n-4)(c) - U_(n-6)(c), c = cos(z/2) at x = e^{iz} (cosh above
     nine): the storey's polynomial is three of Fock's s-waves (levels n+1, n-3, n-5) at Fock's angle z/2; sine side
     = Fock's S^3 (bound), sinh side = Fock's hyperboloid (E > 0), E9 = threshold. A reading of a shape.
P2.3 (certain, generic) E8's Coxeter polynomial Phi_30 divides U_29(cos(z/2)) x^(29/2) = (x^30 - 1)/(x - 1): E8's
     Coxeter angles are the primitive nodes of Fock's level-30 s-wave. True of any element of order h.
P2.4 (90 %) The storey function does not give Fock's -1/n^2 under n - 9 <-> E, theta <-> p0 (Coxeter numbers
     5, 8, 12, 18, 30 are not a 1/n ladder of the storeys 4..8).

## Test 3: SO(4)s on one quaternionic pair (chi1, chi2) in R^8 = H^2 (two of the sixteen's four fours)
Candidates: S1 point SO(4) on chi1 alone (the four's, CRY-192, run 2193); S2 the same on both chronons alike;
S3 Fock's (g chi1, h chi2) (CRY-1996); S4 right turns on each; S5 SO(3) x SO(3) (rotations of each chronon).
Latitudes: u_H (Hopf, of chi1), u_P (plain, of chi1), xi_4 = <chi1, chi2> (Fock's, C2), u_C3 = |chi1|^2 - |chi2|^2.
P3.1 (90 %) Invariant under the whole group: S1: u_C3 only (and not xi_4); S2: u_C3 and xi_4 (acts on xi as
     rotations, the right SU(2) is the gauge); S3: u_C3 only (it moves xi_4: it is the symmetry of Fock's sphere);
     S4: u_C3; S5: u_C3, u_P. No SO(4) acting on chi1 fixes u_H (only a torus U(1) x U(1) does).
P3.2 (90 %) Fock's SO(4) is exactly the stabiliser of u_C3 inside Sp(2) = Spin(5) acting on H^2 from the left (the
     symmetry of run 2198's S^4); the degree-K harmonics of S^4 branch to Fock's levels n = 1..K+1 once each.
P3.3 (50 %) E8 branching (so(4) in so(16) in E8, 16 = R^8 + 8 trivial): S1 and S3 give the same 248 branching
     (the four's and Fock's so(4) related by triality inside E8's so(8) + so(8)); S2 gives n up to 2 with more copies;
     S5 has no (1/2,1/2).
