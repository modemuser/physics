# Run 2205: predictions (written before computing, 9 Dec)

Brief: the same N holons carry the atom's level (traces removed) and the nucleus's closure (traces kept). One holon
carries one chronon pair, the (1/2,1/2) = R^4. Test the identities, what a trace between two holons is on E8's
lattice, the clique bound against the last magic numbers, and one tiny spectrum.

Settled by hand before the run (said so that the run is not mistaken for discovery):
- 2 C(N+3,3) = 2, 8, 20, ..., 240 is 2 dim Pol_N(R^4); Sym^N(1/2,1/2) = sum over k = N, N-2, ... of (k/2,k/2)
  (Cauchy / Schur-Weyl with GL(2) x GL(2)); the harmonic part is (N/2,N/2), (N+1)^2 states.
- 2 C(N+2,3) + 2(N+1) = 2, 6, 14, 28, 50, 82, 126, 184 (binomial algebra).
- While writing this I noticed: Madelung's even closures A(2m) = 4, 20, 56, 120 (spinless halves of 2, 10 ... no:
  A(2m) itself, with spin) equal C(2m+2,3) = dim Sym^(2m-1)(R^4). To be checked, not yet a result.

## (1) Identities and branchings
- P1a. All three identities hold exactly for N = 0..30 (binomial algebra; nothing can fail).
- P1b. Under the diagonal SO(3) the shell N (Sym^N minus Sym^(N-2)) has l = N, N-2, ...; with spin, the stretched
  j = N + 1/2 (2N + 2 states) occurs only once in Sym^N(x)spin and only inside the harmonic (N/2,N/2). So the
  spin-orbit closure at N = 'all of Sym^(N-1) with spin (traces kept)' + 'the stretched top of the harmonic of N'.
- P1c. Madelung group k carries hydrogen's level ceil(k/2) (CRY-1998): ceil(k/2) - 1 holons, trace-free. Why twice:
  I expect NO representation-theoretic reason to appear, only the dimension identity A(2m) = dim Sym^(2m-1)(R^4)
  (traces kept, no spin) and A(2m-1) = ? (to be computed). Prediction: the 'twice' stays a count.

## (2) The trace between two holons on E8's lattice
Model (a reading): E8 > SO(16) > SO(4) x SO(12) on D8 coordinates {1,2} | {3..8}; 248 = (6,1) + (1,66) + (4,12)
+ spinors, and the 48 roots of (4,12) are r = w + u, w in {+-e1, +-e2} (the R^4 index, one chronon pair), u in
{+-e3..+-e8} (which of the 12 copies). A holon's chronon pair = one copy u. The SO(4) trace of two pairs is
the pairing w' = -w.
- P2a. (exact, by equivariance) The bracket [ , ] on (4,12) x (4,12) lands in (6,1) + (1,66) only; it kills the
  SO(4)-harmonic part (1,1) of every pair of copies.
- P2b. Same copy (u' = u, the case where symmetrising over holons is automatic, CRY-1996): no bracket at all; the
  trace is a SUM-channel pair with a.b = 0, the two steps compose to 2u: pixels TWO apart, not adjacent.
- P2c. Perpendicular copies (u.u' = 0): the bracket sees exactly the SO(4) trace and lands on the root u + u'
  (a closed triangle, the difference channel a.b = -1, CRY-1888, CRY-2008). Opposite copies: trace and Lambda^2.
- P2d. So the lead 'trace = adjacency (sum channel)' fails as stated: adjacency (a triangle) carries the trace only
  between different copies, via the DIFFERENCE channel; between identical copies the trace is the sum channel at
  distance two. Neither adjacency nor the bracket ever carries the harmonic part.
- P2e. In displacement: the trace is the SO(4)-neutral step (zero net displacement in the SO(4) plane), the
  harmonic top the step straight out (2w). Reading: nucleus (traces kept) = compact, atom (harmonic) = spread out.

## (3) The clique bound
Max clique 9 (CRY-1887). Three countings of 'holons needed for shell N':
- N holons (CRY-2010's tensor count): shells up to 9 fit: spin-orbit closures through 350, oscillator through 440.
- N + 1 (with a centre holon): shells up to 8: through 258 / 330.
- N + 2 pixels (CRY-1887's count, osc(n) on n + 1 pixels, n = N + 1): shells up to 7: through 184 / 240.
- P3a. No counting puts the end at 126 (the last observed neutron number); only CRY-1887's puts it at 184, the
  predicted and unobserved island number, and then 'no magic number beyond 184' is the neck-out.
- P3b. Atoms: induced chains (consecutive adjacent, others not) exist for every length (a straight line x + k r);
  counts from a pixel: 240, 240 x 183 = 43,920, and a computed third.

## (4) A tiny spectrum
k holons of a clique (all pairs adjacent), one C^4 each, couplings on every pair.
- P4a. Sum channel attractive, H = -sum P_sym: lowest band Sym^k, dim C(k+3,3) = 4, 10, 20, 35 (Schur-Weyl; sure).
- P4b. Difference channel, H = +sum P_anti: lowest band again Sym^k (not the harmonic). H = -sum P_anti: lowest
  band Lambda^k (dims 4, 6, 4, 1; empty at k = 5). The brief's 'difference channel gives (N+1)^2' FAILS.
- P4c. The harmonic (k+1)^2 = 4, 9, 16, 25 is the lowest band only with the SO(4) trace projector K as a separate
  repulsive term: H = -sum P_sym + sum K_ij; on Sym^k sum K = (k(k+2) - m(m+2))/2 on (m/2,m/2).
