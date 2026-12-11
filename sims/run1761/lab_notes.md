# run 1761: antimatter on one object (same mass, opposite charge on the pair's tick)

## Searched first
- `registry.py find antimatter charge conjugation`: 19 records; the relevant ones are CRY-150 (name: antimatter pairing; part
  earned = CRY-629, the sixteen and its mirror, q3(-v) = -q3(v), Tits split 128/112; "charge conjugation on a walk (C8_u,
  C8_a hand-written) and pair creation are owed"; "reading the pairing as particle/antiparticle is a reading").
- `seen.py antiparticle same mass opposite charge`: only the hostile-read target Physics/SpaceTime/AntiparticleSameMassOnThePair.lean
  (hands, not antiparticles; conjugate eigenvector at -omega is true of any real matrix; charge on another object).
- Names free: sims/run1761 and Physics/Attach/AntimatterOnOneObject.lean did not exist.

## Tested and predicted (written down honestly: I wrote these AFTER seeing the first numbers of the first script, so they are
   expectations, not blind predictions)
Matrices: Kr = [[0,-T1^T],[T1,0]], U0(k) = diag(V*, V_R) taken from sims/run1741/common.py (the same matrices as the Lean files),
W_m(k) = (cos m - sin m K) U(k); checked orthogonal (4e-16), K^2 = -1.
Expected: (a) no k-independent real skew Q beyond scalars commutes with W_m(k) for all k, because U(k) carries Gamma_a terms
that anticommute with K and rotate the octet; (b) at fixed k the commutant is large (polynomials in W) so a k-dependent J exists
but is tautological; (c) at k = 0 K commutes with W.

## Results (run.py; 8 random k in [-3,3]^3, 8 random m)
- Commutant of W_m(k) over ALL real 16x16 matrices: one (m,k): dim 28 (skew part rank 14); one m, 8 k: dim 1; 8 m, 8 k: dim 1.
  Even at m = 0 (W = U) with 8 momenta: skew commutant 0. So the commutant for all k is the scalars only: NO k-independent
  charge exists on the pair, real or (by complexification) complex. In particular no k-independent Q with Q^2 = -1.
- K does not commute with W for k != 0: |[K,U(k)]| = 1.3; at k = 0 it does ([K,U0] = 0, [K,W] = 1e-16), where U0 has
  eigenvalues +1 (x10), -1 (x6) and W = e^{-+ i m} U0 on K = +- i. So K is the rest-phase number only at rest; the momentum
  terms (Gamma_a, anticommuting with K on the octet) break it. That is the same as Dirac: the mass's i (gamma^0) is not conserved.
- k-dependent J(k) = A (-A^2)^(-1/2), A = (W - W^T)/2: J^2 = -1 on all 16 (rank 16), commutes with W (1e-15), |J(k1) - J(k2)| = 0.62
  so it depends on k. Its +i / -i eigenspaces are the e^{+i omega}, e^{-i omega} eigenspaces (omega in (0, pi)): positive and
  negative frequency. Sample spectrum at one k: +-{1.2387, 1.2991 x2, 1.5658 x2, 1.8425 x2, 1.9029}, i.e. 8 conjugate pairs.
- Linear k-independent intertwiners S W_m(k) = W'(m,k) S (8 m, 8 k): to W(m,-k): dim 1 (a parity, orthogonal up to scale); to
  W(-m,k): dim 1 and it is pairZ (the known Z W_m Z = W_{-m}); to W(-m,-k): dim 1; to W^T (= W^-1), to W(m,-k)^T, W(-m,k)^T and to
  -W: dim 0. So there is no k-independent LINEAR map exchanging omega with -omega; the only omega -> -omega map is complex
  conjugation (antilinear), which exists because W is real.

## Predictions: result
(a) confirmed; (b) confirmed; (c) confirmed. Nothing failed. Not predicted beforehand: the parity S (k -> -k) exists as a unique linear
intertwiner; and that W^T has no k-independent linear intertwiner.

## Verdict: NOT REACHED
Charge conjugation on one object needs a conserved charge Q (a symmetry generator). The pair's tick has none that is
momentum-independent: commutant over k is the scalars. What exists is (i) the antilinear complex conjugation, omega -> -omega
at the same k with the same shell cos omega = cos m cos phi (already in the Night file, `star v`; true of any real orthogonal
matrix, and J(k) is just "sign of omega", a tautology not an independent charge), and (ii) K as the rest-phase number at k = 0 only.
The charge of the sixteen (q3) lives on E8 roots; nothing in any file joins q3 to the 16 = 8 + 8 of the pair's hands (the pair's
16 is W8 + W8, hands; the sixteen's 16 are roots with q3 in {0:2, +-1:3, +-2:3, +-3:1}). No tie: none.
No Lean file written: the only statements true here are generic (real W, Q hypothesis) with no tower content, or numerical.
## Missing for a law
A conserved U(1) acting on the pair (a k-independent Q commuting with W_m(k)); that needs extra structure on the pair beyond
(hands, T1, m): a second pair (two chi each, not adopted) so that Q = rotation between
them commutes with everything. Candidate lead (not tested here): doubling the pair by a complex structure, where the
commutant would then contain the doubling's i; that would be put in, not forced.
## Limits
Numerics at 8 random momenta (rank/commutant to tol 1e-9), not a proof; the Lean statement "commutant = scalars" would need
explicit 16x16 matrices at several k and was not attempted.
