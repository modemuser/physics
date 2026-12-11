# run1617: where does the mirror tetrahedron live in E12?

## Searched first
registry find: "mirror" (280 hits: BOT-056, BOT-101, MAT-075, MAT-163, CRY-273, CRY-275), "three mirrors tower" (BOT-217, BOT-246, MAT-075, MAT-163, WAL-169),
"A3 tail reversed glue" (nothing on the glue). seen.py: "mirror four links", "mirror tetrahedron parity image" (CRY-533 = run 1613).
Read: TopDown/Rule/Bottom.lean (corners_are_two_fours), TopDown/Rule/FourLinks.lean (tick, tick8, tick8_is_rule, eight_is_two_fours_exchanged), CRY-410 +
notes/atlas-stack-web/e12-closing-node-delta9-involution-and-unified-bridge.md and sims/run1597/run.py (tau), runs 1612, 1613, 1615.
MAT-163 already says: "inversion reverses the order of thirds and nothing else (the other tetrahedron of body diagonals)".

## Predictions (written before the exact runs; items 1-3 by hand from the n-basis, 4 from a small-k expansion)
1. M' = S(M) has half-integer n-coordinates, so M' is not in M and M+ = M+M' has index 2 over M; M+ is NOT integral (n_i.m_i = -3/2).
   M' is isometric to M (S is). M' = A3+Zw glued with the class-3 spinor instead of class 1 (tail reversed).
2. No element of W(E12) or O(Q(E12)) maps M to M' (M' is not inside Q = E8+M). tau = Chevalley involution times a sign character: acts as -1 on M (time reversal), not the mirror.
   The mirror links are not in Q^*.
3. scatter8 = (1/4)J-I = -reflection in the all-ones vector; on the 8 wires = S on the P-even sector, -1 on the P-odd sector; descends to S on M+ (x) Q.
4. Two-tick walk W = D^-1 S D S: first order +-k per two ticks, isotropic (omega = |k|/2 a tick), two flat bands; not exactly the 8-link law.

## Results (run.py, run_walk.py, run_walk2.py; exact sympy / numeric checks; not Lean)
Setup reproduced: Q(E12) = E8 (+) Z n_1..n_4 (basis determinant 1), Gram n_i.n_j = -1 (i != j), w.w = -12. delta_9 (CRY-410) = theta + c8 = -n_1 and w_time = 4 delta_9 + 3a10 + 2a11 + a12 = -w.
1. L0 = A3 + Zw (det -48). M = L0 + Z(w/4+s_1), M' = L0 + Z(w/4-s_1) (glue (1,1) and (3,1) in Z4 x Z4). [M:L0] = [M':L0] = 4, M cap M' = L0 + Z(n_i+n_j) (index 2 in each, det -12, even), M+ = M+M' with [M+:M] = 2, [M+:L0] = 8,
   det M+ = -3/4, not integral (Gram entries -3/2), not even. M, M' even, det -3, isometric (S). M' not in M, M' not in M^*. M^* = M + Z(w/3) (index 3), M'^* = M' + Z(w/3); (M+)^* is in both, [M^*:(M+)^*] = 2.
   A3^* + Z(w/4) (index 16 over L0) contains M+ with index 2. Tail reversal: the diagram automorphism g (c9<->c11) extended by 1 on E8 and on w maps n_i to the mirror links m_i' = w/2 - n_{5-i}; g(M) = M' exactly; S = w0 g with w0 in W(A3) = reversal permutation of n_i. A naive reversal inside Q (c8 attached to c11 through -n_4 + r) gives the same Q (E8 unimodular), so it is no mirror.
2. -1 maps M to M. tau's character (-1)^<delta_9, .> on n_i is (+,-,-,-) (s_9 = +1) and (-,+,+,+) (s_9 = -1): it singles out one link, delta_9 = -n_1. S does not preserve Q, Q^*, or any lattice of the form E8 (+) M^(*); it preserves E8 (+) L0, E8 (+) (M cap M'), E8 (+) M+, A3^*+Zw/4. g(Q) = E8 (+) M' is a second copy of Q(E12) (isometric, c8' = r - m, not in Q), Q + g(Q) = E8 (+) M+.
3. Verified: round2 o round1 = H4 = (1/2)[[1,1,1,1],[1,-1,1,-1],[1,1,-1,-1],[1,-1,-1,1]] (symmetric involution), tick4 = H4 diag(1,-1,-1,-1) H4 = (1/2)J - I = S. tick8 (a=1,b=-1, events normalised) = (H4+H4) K (H4+H4), K = Meet diag(1,-1^7) Meet = -I + 2 nu nu^T (exchange of the two sum wires, -1 elsewhere), (H4+H4) nu = u/sqrt8, so scatter8 = (1/4)J_8 - I = -(reflection in u) (BOT-051/Lean agree, exact). With P = swap x_i<->y_i: scatter8 = S on P-even, -I on P-odd; scatter8 - (S+S) = (1/4) J (x) [[-1,1],[1,-1]]. Map Phi: wires -> M+ (x) Q, Phi(e_xi)=n_i, Phi(e_yi)=m_i: rank 4, kernel dim 4, Phi scatter8 = S Phi, scatter8 = -1 on the kernel, Phi(u) = 2w. So on M+ (x) Q scatter8 = S = -s_w.
4. W = D(-k) S D(k) S (even tick forward tetra, odd tick mirror tetra): charpoly = (lam-1)^2 (lam^2 + c lam + 1), 2cos(2 omega_W) = -c = 4(C^2+S^2) - 2, i.e. cos^2 omega_W = C^2 + S^2 with C = prod cos(k_a/2), S = prod sin(k_a/2) (2000 random k: error 6e-15). Leading: omega_W = |k|/2 isotropic, deviations from the 8-link law cos omega = C only at S^2 (order k^6 in cos, k^5 in omega); exact on coordinate planes. One tetrahedron alone (U1) is anisotropic (run 1615).

## Failures / slips
No prediction failed. Not predicted: the exact (lam-1)^2 factor and cos^2 = C^2+S^2 (my 4 only gave the leading order). Slip: first sympy symbolic charpoly with simplify took >2 min; replaced by polynomial in z_i. The "8-link vs 2-tick" comparison is a Bloch comparison on different cells (the walk W lives on the A3 root lattice per two ticks); not a bisimulation.

## Limits
Computed, no Lean. The tau reading uses the CRY-410 description (I_c times sign character), taken from notes and run 1597 code, not re-derived. Which wire of y pairs with which of x is conventional for scatter8 (it depends only on the total and own wire). Not shown: that the real dynamics alternate tetrahedra (a put-in).
