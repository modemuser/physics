# Run 2212: predictions, written before computing (9 Dec)

We (discussion on measurement): Born's rule from the event of two by the swap-symmetry
route (Zurek's envariance, PRL 90, 120404 (2003) and PRA 71, 052105 (2005): from memory, not opened).

Notation. A chronon as a qubit chi = (sqrt(alpha) e^{ia}, sqrt(omega) e^{ib}), alpha + omega = 1. Its turns are
SU(2) (unit quaternions). P3's event of two E(a, b) = ((a + b)/sqrt2, (a - b)/sqrt2). The singlet
S = (|01> - |10>)/sqrt2 is the difference channel of a = |0>|1>, b = SWAP a (CRY-2006). The half turn m with
m chi1 = chi2, m chi2 = -chi1 (CRY-2007) is m = [[0, -1], [1, 0]] in the basis (chi1, chi2) = (|0>, |1>).

p_Psi(k) is the probability of outcome k (the modem's split z1 | z2, read in the basis |0>, |1>) on the near
chronon A when the pair is in state Psi.

## Premises I expect to need (named before computing)
Z0  p_Psi(k) is fixed by Psi (a function of the joint state, blind to a global phase); p >= 0, sum 1.
Z1  Covariance: if a turn U on A permutes the outcome basis by pi (up to phases), p_{U Psi}(pi k) = p_Psi(k)
    (the label goes with its amplitude).
Z2  A far turn changes nothing here: p_{(1 x V) Psi}(k) = p_Psi(k) for any turn V on the partner
    (QUA-089 / QUA-096 read as no-signalling; the far place only turns, writes nothing).
Z3  Additivity under fine-graining: p_Psi(A = k) = sum_j p_Psi(A = k, C = j) when an ancilla C is read beside A.
Z4  Monotonicity (or continuity) in alpha, to pass from the exactly reached weights to all.

## Predictions
P1. Envariance of the singlet: (U x U) S = S for every U in SU(2) (det U = 1), exactly; hence
    (U x 1) S = (1 x U^dagger) S. In particular for m: (m x m) S = S with no phase.
P2. Z0 + Z1 + Z2 on S give p(0) = p(1) = 1/2, exactly, in a three-line chain.
P3. Phases: for Psi = sqrt(alpha) e^{ia}|0>|e0> + sqrt(omega) e^{ib}|1>|e1>, the phase turn diag(e^{-ia}, e^{-ib})
    on A is undone by diag(e^{ia}, e^{ib}) on the partner, so p depends on (alpha, omega) only, not on a, b.
P4. For alpha != omega the swap on A is undone by NO turn on the partner (the reduced states of A differ:
    diag(alpha, omega) against diag(omega, alpha)); envariance under the swap holds iff alpha = omega.
P5. Fine-graining: for alpha = m/M, the state M^{-1/2} sum_j |f(j)>_A |j>_C |j>_E (f(j) = 0 for j < m) has
    reduced state diag(m/M, (M - m)/M) on A, every swap of two AC pointer states is undone by a swap on E,
    so each fine outcome has 1/M and p(A = 0) = m/M by Z3. For M = 3, m = 1 an explicit far-side unitary carries
    the plain Schmidt state into the fine-grained one (exact in sympy).
P6. Reach of P3 alone. With events of two (H on any two lines), permutations of lines and the chronon's quarter
    and eighth turns (phases i, e^{i pi/4}), every amplitude lies in Z[zeta8, 1/2], every weight |z|^2 in
    Z[sqrt2, 1/2], and the only rational weights reached are dyadic, m/2^k. Prediction: 1/3 is never reached
    exactly; irrational weights in Q(sqrt2) ARE reached (interference of overlapping halves), e.g. 3/8 + sqrt2/4.
    Every dyadic m/2^k is reached, already fine-grained (k events of two on a tree plus a marking permutation).
    Adding E8's own turns (icosians, entries in Z[phi, 1/2]) still gives only dyadic rationals: an odd
    denominator q needs an entry 1/sqrt(q), an event of q, which P3 forbids for q = 3 (no meeting of three).
    So P3 + envariance give Born exactly on the dyadic weights; Z4 is needed for all the rest.
P7. Against the race (QUA-023): the race at finite step with ties thrown away is NOT fine-graining invariant:
    two coarse clocks (rates m/M, (M-m)/M) give a different chance from M equal clocks grouped m | M - m;
    the difference is O(s) for the linear clock, O(s^2) for the exponential clock with ties split evenly.
    Envariance with Z3 therefore forces the race's small-step limit, and forbids QUA-112/116's bending.

## What would count as failure
- (U x U) S != S for some U in SU(2), or a leftover phase in P1 (would break the chain at Z0).
- A non-dyadic rational weight reached by P3 + quarter/eighth turns (would make P6 wrong).
- The race grouped and ungrouped agreeing at finite step (P7 wrong).
