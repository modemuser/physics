# Run 2202: predictions, written before computing (9 Dec)



Notation. A chronon is a unit quaternion chi = z1 + z2 j, as a matrix U(chi) = [[z1, -conj z2], [z2, conj z1]] in SU(2);
its spinor is the first column (z1, z2); its Hopf image h(chi) = chi i conj(chi) is the spin axis. The event of two
E(a, b) = ((a + b)/sqrt2, (a - b)/sqrt2) (P3; TopDown/Rule/SquaresForced). Relative turn xi = chi1 conj(chi2) (CRY-1996).

## (1) Sum and difference channels of two chronons
P1. Applied to a = psi (x) phi and b = SWAP a = phi (x) psi, the event gives the symmetric part (sum) and the
    antisymmetric part (difference). Exactly: Diff = 0 iff psi and phi are parallel (rank of psi phi^T - phi psi^T is 0 or 2).
P2. Same orbital o, spinors s1, s2: Diff = (o (x) o) (x) det[s1 s2] (e1 e2 - e2 e1)/sqrt2; |Diff|^2 = 1 - |<s1, s2>|^2 =
    sin^2(Theta/2), Theta the angle between the two Hopf images h(chi1), h(chi2). Same spin (Theta = 0): empty.
    Opposite spin (Theta = pi): full. Sum channel 1 + cos^2(Theta/2).
P3. Occupation of one orbital state (spin two-valued): the space common to the difference channels of all pairs of k
    chronons has dimension 1, 2, 1, 0 for k = 0, 1, 2, 3. Per subshell max 2(2l + 1); per hydrogen level sum = 2 n^2.
P4. Reading of "unlike" (MAT-007): the difference channel is nonzero iff the two one-chronon states are not parallel.
    Inside one orbital state the only label left is spin, so "unlike" = opposite spin (any non-parallel spin gives a
    part, full only for opposite). "Going different ways on a link" is an orbital label (different orbital state);
    "different tables" would be a further label and makes the two not alike. Prediction: only "differ in some label of
    the one-chronon state" makes "only unlike things meet" and "the difference channel" the same statement.

## (2) The sign of exchange and the 2 pi turn
P5. D^j(-chi) = (-1)^(2j) D^j(chi) (j = 1/2, 1, 3/2, 2); h(-chi) = h(chi), h(chi e^(i phi)) = h(chi) (the Hopf square,
    spin 1, does not see the 2 pi turn).
P6. A half turn U (a pure unit quaternion) has U^2 = -1. So if a rigid half turn of the pair carries chi1 onto chi2,
    it carries chi2 onto -chi1, chi1 turned through 2 pi: (chi1, chi2) -> (chi2, -chi1). Such a half turn exists iff
    <chi1, chi2> = Re xi = 0 (the relative turn is itself a half turn), and its axis is xi.
P7. On those pairs (call the set O) the label-plane rotation (cos t chi1 + sin t chi2, -sin t chi1 + cos t chi2) stays
    on unit chronons and equals the common turn exp(-xi t) of both; off O it leaves the unit chronons.
P8. The event of two keeps two unit chronons iff Re xi = 0: |(chi1 +- chi2)/sqrt2|^2 = 1 +- <chi1, chi2>.
    Like chronons (chi2 = chi1): the difference channel is empty also at this level.
P9. Exchange on the relative turn: xi -> conj(xi); the 2 pi turn of one: xi -> -xi; the two agree exactly on O.
    D^j(conj xi) = D^j(xi)^dagger, and on O = (-1)^(2j) D^j(xi).
P10. Rotation-invariant pair amplitudes of two spin-1/2 chronons, f_M(chi1, chi2) = sum eps_ab M_a'b' D_aa'(chi1)
    D_bb'(chi2): the swap-even one (M antisymmetric, the run-1760 compensation by the second factor) is proportional to
    <chi1, chi2> = Re(conj chi1 chi2) and vanishes on O; the three swap-odd ones survive. For spin 1 the opposite:
    on O every invariant amplitude is swap-even. (Expected: on O swap acts as eta -> -eta on eta = conj(chi1) chi2.)
P11. Spin-statistics: READING, not a derivation. If the exchange of two like chronons is read as the rigid half turn
    that carries one onto the other (Finkelstein-Rubinstein / Berry-Robbins line, from memory), the pair picks up
    (-1)^(2j): -1 for a chronon, +1 for the Hopf square. What is put in: that identification, and that the amplitude is
    single-valued under it. Expected miss: run 1760's second factor is not removed in general, only on O.
P12 (side). Hydrogen's level n as degree n - 1 harmonics of xi (CRY-1996): the swap chi1 <-> chi2 acts on the n^2
    states as (-1)^l (orbital parity), with dimensions sum over even l and odd l of (2l + 1).

## (3) A third chronon
P13. With a two-valued spin in one orbital, the totally antisymmetric part of three chronons is zero (2^3 = 8 dim,
    common difference channel of the pairs (12), (23), (13) is {0}). By hand: a third spinor is a combination of the two.
P14. The pair's difference channel in one orbital is the spin singlet: S^2 = 0 on it, and it is the one state with
    all three exchanges E_a = SWAP (U_a (x) U_a) at eigenvalue -1 (run 1760's (-,-,-)).
P15. Side: P3's "no meeting of three in whole numbers" (TopDown/Rule/NoMeetingOfThree) and Lambda^3(C^2) = 0 are different facts;
    expected: no identity between them, only a resonance.
