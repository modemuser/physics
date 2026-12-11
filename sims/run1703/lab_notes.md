# Run 1703: the top island E38_Phi30 and E61's double pocket, characterised in today's terms

(Written before the probes; results appended below.)

## Searched first
registry find / seen on: pocket, Phi_30, E38, double pocket, roof latch floor cycle. Prior records CRY-287, 291, 299, 310, 318, 321, 323, 328, 534; notes/atlas-stack-web/e18-e25-e38-pockets-and-copies.md, e38-top-of-pocket-ladder..., higher-pockets-...e61-double-pocket.md; runs 1517, 1532, 1534 code (same conventions: C_N = E8 nodes 1..8 (tower/e8.py), node 9 on node 8, chain 10..N; T_N = G_N F_N bipartite, F = {2,3} + odd i >= 5). Today's lens: CRY-541, 652, 656, 665 (links), 664, 674, 677, 679 (families), 668, 610, 632, 638.

## What is tested
(a) rebuild ker Phi_30(T_38) on Z^38 exactly, Gram, det, min vectors, theta series, similarity to E8.
(b) coordinates E8 + links: node 9 = n_1 - theta, nodes 10.. = n_{i+1} - n_i (CRY-652); decompose pocket vectors v = (a in E8, c in links); how T acts on the 30 links.
(c) counts table for T/W.
(d) projections ||P v_r||^2 per copy, per member, per tick-orbit; family weights K.
(e) powers of T on E8 roots and copies.
(f) E61: ker Phi_8 and ker Phi_18 of T_61, orthogonality, saturation, E8 projection ranks, torus angles.

## Predictions (before any probe)
P1 Gram reproduces det 1711^2, min 10, 60 shortest vectors (two 30-cycles).
P2 NOT similar to E8 (E8 would have 240 minimal vectors; the sum Gram_E8 + Gram_A29 is not proportional to E8). Confidence high.
P3 The pocket is a graph over E8: v = (a, c) with E8 part an arbitrary a in Q(E8) and link part c_j = <a, rho_j> with rho_j the Coxeter orbit of the highest root theta (because node 9 fixes c_1 = coefficient of node 8 = <a, omega_8> and omega_8 = theta); sum c_j = 0 (zero proper time: pure space).
P4 T acts on the 30 links as a single 30-cycle, and on a as E8's Coxeter element.
P5 copy means as in the notes: 679/1711, 679/1711, 716/1711, 514/1711.
P6 T^10 has order 3 on the pocket with no fixed vector, but is NOT the family cycle P (as at E8, E9: CRY-674); T^15 = -1 sends a root to its opposite.
P7 E61: Phi_8 part lives in D5 + 7 A7, Phi_18 part in E7 + 3 A17; the two E8-projections overlap (the E8 image of the 10D pocket has rank < 10, so probably 8).
P8 Counts: nothing at the top is singled out for T/W beyond the capacity bound T >= 6.359 W; I expect no table entry to be special.

## Results (run.py, exact integer / Fraction / sympy arithmetic, 1.4 s; results.json)

Conventions as runs 1517/1532/1534; T = G F bipartite = the tower's turn. All of it COMPUTED unless marked; no Lean; no hostile read yet.

### (a) E38_Phi30 rebuilt
- ker Phi_30(T_38) on Z^38: rank 8 = phi(30). rref over Q on pivots = nodes 1..8 is already integral, so the saturated lattice is {v(a) : a in Z^8}: the pocket is the graph of a map over the E8 root lattice. Zero node 9 and v_8 + v_10 = 0 on every pocket vector.
- det Gram = 2927521 = 1711^2 = (29 x 59)^2; signature (8,0,0); min norm 10, exactly 60 minimal vectors (30 antipodal pairs, two 30-cycles under T); theta series by norm: 10:60, 14:60, 16:60, 18:60, 20:330, 22:90, 24:330, 26:330, 28:270, 30:510, 32:510, 34:780, 36:1050, 38:1020, 40:1680. T has order 30 on the pocket, T^15 = -I, T^30 = I. All as in CRY-299.
- IS IT E8: NO. Not isometric, not similar: E8 (any scale) has 240 minimal vectors; this has 60. det: a sublattice similar to sqrt(s) E8 (s an integer, since E8's Gram has odd entries) has s^8 = 1711^2 d^2, so s^4 = 1711 d, so 1711 | s: no E8-like sublattice of small index (shortest norm of any such >= 2 x 1711). The pocket is the E8 root lattice as a Z[zeta_30]-module (rank 1) with a DIFFERENT invariant form: G = C8 + M, M = sum_k (C8 rho_k)(C8 rho_k)^T over the 30 roots rho_k = c^k theta, c = E8's Coxeter element. C8^{-1} G has characteristic polynomial (x^4 - 34 x^3 + 336 x^2 - 1294 x + 1711)^2 (four Coxeter planes, eigenvalues 3.2288, 4.3682, 5.9236, 20.4794: unequal, E8 would have all equal; the product 1711). The E8 form is the "1" in these eigenvalues; the links add the rest.

### (b) where it sits: the exact diagonal statement (the main finding)
- Coordinates (CRY-652/541): Z^38 = E8 root lattice + 30 null links n_1..n_30 (n_i.n_i = 0, n_i.n_j = -1); node k<=8 = simple root, node 9 = n_1 - theta (theta = highest root = the tower's CLOSING root, tower/e8.py), node 9+i = n_{i+1} - n_i. The embedding reproduces the 38 x 38 Cartan matrix exactly (checked). So v = (a, c): a in E8, c in Z^30.
- Every pocket vector has v_9 = 0, hence sum_k c_k = 0: ZERO PROPER TIME, the pocket lies in the 29-dimensional space-like hyperplane of the links (form there = sum c_k^2, positive). Pure space.
- Theorem (computed, all 8 basis vectors and the full Gram): the pocket is {(a, c(a)) : a in E8} with c_k(a) = <a, c^k theta> (k = 0..29, the 30 links in the order of the tower's bipartite 30-cycle: the link order is k = 0, 1, -1, 2, -2, ...; relabelled by k the cyclic shift), norm Q(a) = |a|^2 + sum_{k=0}^{29} <a, c^k theta>^2. The 30 rho_k are 30 distinct E8 roots, EXACTLY the Coxeter orbit of theta. Since <a, c^k theta> = <c^{-k} a, theta> = the coefficient on node 8 of the E8 state after -k ticks (omega_8 = theta): THE 30 LINKS ARE THE ROOF READINGS (the ceiling, node 8's coefficient) OF THE 30 SUCCESSIVE TICKS OF A DAY. The closing node's condition (alpha_9 . v = 0) says: link 1 carries exactly <a, theta>, the E8 state's reading at the roof.
- T on the pocket = (E8's own Coxeter element c on a) x (a single 30-cycle on the 30 links): verified: T acts on the E8 part as c (matrix equality), and permutes the 30 links in ONE 30-cycle (cycle type [30]). So the link index IS the tick number mod 30, and the pocket is the set of vectors where E8's tick and the links' cyclic shift agree (the diagonal of tick-in-E8 x tick-among-links), glued at the closing node.
- E8 part determinant 1 (every E8 vector occurs once): the top island does contain the whole E8 once, bare, as its shadow on the E8 side. Not a copy of E8 as a lattice, but E8 with its form dressed by its own day.

### (c) the roof and the cycle; counts
- At the top the closing node is the zero node: s_9 fixes the pocket pointwise (no gate acts at the seam on the pocket), and T^30 = 1 exactly on the pocket (at E9 the day is a shear by delta, CRY-674; here it closes). So the pocket is the part of E38 in which the day is a closed cycle: the tick returns the E8 state after 30 ticks and the roof record is periodic. READING (not a theorem about gates): this is the "roof feeds floor" cycle written as a lattice: the roof reading is link 1, the floor E8 is a, the day of 30 closes.
- The 21 non-primitive frequencies of the 30-cycle on the links (periods 2, 3, 5, 6, 10, 15 ticks) are NOT paired with E8 in this pocket: only the 8 primitive modes (exponents 1,7,11,13,17,19,23,29, exactly E8's exponents, checked on c) are.
- Counts at the top, G = (48/pi^2)(W/T), S = 3.7289 T/W nats (CRY-610), bound T/W >= 6.359 (run 1650): T/W = 8: G 0.6079, S 29.8; 10: 0.4863; 29: 0.1677; 30: 0.1621, S 111.9; 38: 0.1280; 60: 0.0811; 240: 0.0203, S 894.9; 248: 0.0196; 1920: 0.0025. All of 8 and up pass the bound; nothing is singled out by anything computed here. "30 links, one walker a link" gives T/W = 30; it is a naming, no mechanism found. Table in results.json (counts_table).

### (d) copies and members on the pocket (projection ||P v_r||^2, exact, the 16-root sets)
- Copy means: C1 679/1711, C2 679/1711, C3 716/1711, C4 514/1711 (as CRY-299). 240-root range 370/1711 .. 894/1711; no root projects to zero.
- NEW exact reading of the 2+1+1: the node-8 coefficient <r, theta> (the roof reading, tick 0) on the 16 roots of each copy is constant: C1: 0, C2: 0, C3: +1, C4: -1. So the split {C1,C2} | {C3} | {C4} IS the roof reading 0, 0, +1, -1. Mean of the other tick readings (sum_k <r, rho_k>^2 over the 30 links): C1 13, C2 13, C3 12, C4 22 (C4 lies on orbits 2,4,6,7 only; its roots are the best aligned with the theta-orbit, hence smallest projection).
- Quark minus lepton: in EVERY copy the mean projection of the quark roots exceeds the lepton roots by 72/1711 (C1: 697 vs 625, C2 same, C3 734 vs 662, C4 532 vs 460). Mechanism not tested. Member means (u,d, u^c,d^c, nu, e, e^c, nu^c): see results.json member_mean_projection; the copy order of weights differs by member (e.g. nu: 626, 550, 698; e^c: 774, 550, 626; each over 1711).
- Family weights (CRY-668 guide, report not fit): K = identity at delta = 2/9 gives singular-value ratios 206.770, 16.818 (the guide, by construction). Putting the pocket weights in as K = diag over copies 1,2,3: copy means: 206.83, 16.824; nu,e: 207.71, 16.907; e^c, nu^c: 208.63, 17.013; u,d: 206.96, 16.836; u^c, d^c: 209.09, 17.003. Equivalent shift of delta for the same first ratio (nu, e^c, u, d computed): 0.22222 -> 0.22223 to 0.22238 (<= 0.07 percent); u^c, d^c (ratio 209.1) would be a larger shift, not computed. The weights per member lie between 0.32 and 0.46: a perturbation of the equal weights, no hierarchy; the pocket does not set delta.

### (e) powers of the turn
- T^k acts on E8 roots as c^k (identical to E8's own tick; the pocket adds nothing). Eigen-exponents of c on E8: exactly {1,7,11,13,17,19,23,29} (of 30). T^30 = 1. T^15 = -1: matter -> its opposite (the 64 mirror roots; none of the 64 opposites of matter is itself matter: 0 of 64). T^10: order 3, minimal polynomial x^2 + x + 1, no fixed vector: E8 becomes a Z[omega] (Eisenstein) module, all four planes turn by 120 degrees. T^6: order 5.
- Is T^10 (or any power) the family cycle P? NO (prediction P6 held): for k = 1..29 no power maps the 64 matter roots into themselves (best 35 of 64, at k = +-1; k = 10 gives 16 of 64); only k = 30. As at E8 and E9 (CRY-674) the cube root of the day moves another plane, it is not P.

### (f) E61 double pocket (same bipartite tower order; the "o_bip" of the notes IS the tower's order, correction to the brief)
- V8 = ker Phi_8(T_61), dim 4, det 64516 = 254^2, min 16 (8 vectors); zero nodes 6,14,22,30,38,46,54: components D5 [1..5] + seven A7 [7..13],[15..21],...,[55..61] (all h = 8). V18 = ker Phi_18(T_61), dim 6, det 3054243 = 3 x 1009^2, min 14 (18 vectors); zero nodes 8,26,44: E7 [1..7] + three A17 (h = 18). Cross-Gram all zero; saturation index of V8 + V18 in ker(Phi_8 Phi_18) = 1; det of the 10D lattice 197047541388 = 3 (254 x 1009)^2; signature (10,0,0); no zero node. Matches CRY-321.
- T order 8 on V8 (angles 2 pi x {1,3,5,7}/8: two planes, 45 and 135 degrees), 18 on V18 (2 pi x {1,5,7,11,13,17}/18: three planes, 20, 100, 140 degrees); joint order 72 = lcm; a torus of FIVE independent phases. The split is 4 + 6 (not 8 + 2): a SO(10)-type Coxeter number 8 (from D5) next to E7's 18.
- Where it sits: E8-parts have rank 4 (V8: node 6 coefficient 0, so inside D5 + A2) and 6 (V18: node 8 = 0, so inside E7), together rank 8 (they fill E8 and overlap); link parts rank 4, 6 and together 10 of the 53 links (61 - 8). UNLIKE E38 the pockets carry proper time: v_9 is a nonzero functional on both (V8 minimal vectors: v_9 in {-1,0,1} = 3,2,3 of 8; V18: -1: 2, 0: 14, +1: 2 of 18), and T rotates it. Copy means on V8+V18: C1=C2=C3 308533/768858, C4 496753/768858 (as notes: the 2+1+1 is only in the multiset).
- E61 time component means its proper time oscillates under the turn with periods 8 and 18 ticks: there is a nonzero "time" in the pocket, at E38 there is none.

## Predictions vs results
P1 yes. P2 yes. P3 yes (and sharper: rho_k exactly the theta orbit, link 1 = roof reading). P4 yes. P5 yes. P6 yes. P7 half: E8 projection of the 10D pocket has rank 8 (yes) but my code's support test ("E8 part on nodes 1..5 and 1..7") was mis-specified (V8 contains nodes 7,8,9 of block [7..13]); the right statement is node 6 = 0 for V8 and node 8 = 0 for V18 (above). P8 yes.
Unexpected finds (kept as leads, not results): (i) the 30 links are the roof readings of the 30 ticks; (ii) 2+1+1 equals the roof reading 0,0,+1,-1; (iii) quark minus lepton projection a constant 72/1711 in all four copies; (iv) E38 pocket has zero proper time, E61's have nonzero.
## Slips
- First E61 support test wrong (see P7); not used in any claim. No failed run.
## Limits
Only the tower's bipartite order (one cut of 2^37); the all-cut invariance is CRY-321. The roof-reading reading is a computed identity of E38's lattice plus a reading of "roof" (the node-8 coefficient is the tower's ceiling): the roof-feeds-floor cycle is not derived here. No gate content. No comparison with measurement (Koide ratios are a guide). Hostile read not done; no Lean.
