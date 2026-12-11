# Run 1614: the E13 Phi_8 pocket against E8-perp (exact, sympy)

Files: run.py (T_N, pocket, helpers), part3.py (null links), part4.py (T on V, planes, projections), part5.py (rung table), part6.py, part7.py; results.json.

## Searched first
`registry.py find pocket E13 turn` (16 records; CRY-283, 293, 318, 321, 323 ...), `seen.py Phi_8 pocket cyclotomic`, `seen.py "Phi_8 eigenspace" T_13`: nothing on V against E8-perp or on T acting on the null links. Definition of T_N and pocket copied from runs 1532/1539: Bourbaki edges (1,3),(3,4),(4,2),(4,5),(5,6)...; F={2,3} and odd i>=5, G the rest; T=G*F, reflections acting on simple-root coordinate columns; pocket = kernel of Phi_m(T).

## Predictions (written before computing)
P1: V is 4-dim, det 196, signature (3,1) as stated in the brief. P2: V lies in the tail plus E8, partly inside M4, dim V cap M4 about 1 to 2. P3: T permutes or at least preserves M4. P4: V has null vectors with equal pairings.

## Results
- charpoly T13 = (x+1)(x^4+1)(x^8-x^5-x^4-x^3+1); Salem-type degree-8 factor of signature (7,1) holds the hyperbolic part; (x+1) part has Gram [12].
- V basis (columns, simple-root coords) = nodes: (-1,0,0,0,0,0,0,0,0,1,0,0,0), (0,0,-1,0,0,0,0,0,1,0,1,0,0), (1,0,0,-1,0,0,0,1,0,0,0,1,0)... full matrix in part4 output. Gram [[4,-3,-2,1],[-3,6,-2,-2],[-2,-2,8,-4],[1,-2,-4,10]], det 196, **positive definite (4,0,0)**.
- T|V = [[1,-2,2,0],[1,-1,1,0],[1,-1,1,-1],[0,0,1,-1]], det 1, preserves Gram, T^4=-I, minimal poly x^4+1; with cyclic vector e1 it is the companion matrix of x^4+1 (Krylov det 1), so V is a rank-1 Z[zeta_8]-module, T = multiplication by zeta_8.
- Invariant real planes over Q(sqrt 2): ker(T^2 - sqrt2 T + 1) (angle pi/4) and ker(T^2 + sqrt2 T + 1) (angle 3pi/4); both positive definite (Gram dets 144 -+ 64 sqrt2 > 0), mutually orthogonal. So T|V is a plain rotation in SO(4), angles (pi/4, 3pi/4). By hand: as left times right multiplication on quaternions the half-sum and half-difference are pi/2 and pi/4 (a with a^2=-1, b with b^4=-1); convention-dependent reading.
- zero_nodes=[6]: every vector of V has node-6 coordinate 0; V lives in D5 (nodes 1..5) + A7 (nodes 7..13), where h(D5)=h(A7)=8, and satisfies v_5+v_7=0 in all four basis vectors, i.e. (Cv)_6=0, so s_6 acts trivially and T acts as T_D5 x T_A7 on V: V is the "anti-diagonal" of the two Phi_8 eigenspaces (4+4) cut by that one condition.
- V against E8-perp: **V is not inside M4** (dim V cap M4 = 0). Also V cap E8 = 0 (the tail nodes 10..13 determine v: identity block). The E8 pairing map V -> Q^8 has rank 4. V mixes E8 and tail: nodes 1-5,7,8 plus 9-13. Orthogonal projections (E8 unimodular so integral): to E8 Gram [[2,-1,-2,1],[-1,4,-1,-2],[-2,-1,6,-3],[1,-2,-3,8]] det 80 (positive); to M4 Gram [[2,-2,0,0],[-2,2,-1,0],[0,-1,2,-1],[0,0,-1,2]], det -4, **signature (3,1)**. So the (3+1) of the earlier notes lives in the M4-part of V, not in V's own form. Complement of that 4-space in M4 is the positive line spanned by (2,3,4,6,5,4,3,2,1,2,3,2,1), norm 4.
- M4 (E8-perp in Q(E13)): rank 5, Gram det -4, signature (4,1), integer null basis with Gram I-J (5 links, all pairs -1): n = (-4,-6,-8,-12,-10,-8,-6,-4,-2,-1,-2,-2,-1), (..,-1,-1,-2,-1), (-2,-3,-4,-6,-5,-4,-3,-2,-1,-1,-1,-1,-1), (..,-1,-1,-1,-1,0), (-2,-3,-4,-6,-5,-4,-3,-2,-1,0,0,0,0); span index 1 in the saturated M4. w=sum n, w.w=-20 (= -4*5). M3 (E12): 4 links, Gram I-J, det -3, w.w=-12, reproduces the old crystal's place.
- **T does not act on the null links.** T n_j is again null (isometry) but not in M: E8 pairings of T n_j vanish except nodes 7,8 where they are (c_j,-c_j); N=13: c=(1,1,1,1,0), N=12: c=(3,1,1,1). The E8 component is c_j(w7-w8) (norm-2 root [2,3,4,6,5,4,3,1]). rank[M|TM] = dim M + 1. Largest T-invariant subspace of M: 0 for both E12 and E13. Reason: s_1..s_8 fix M pointwise, s_9..s_N do not. T acts on the Salem part with infinite order, so null-link orbits grow (max coordinate 12,12,13,16,20,25,33,42 for the first link). T12 charpoly = (x^2+x+1)(x^10-x^8-x^5-x^2+1); no Phi_8 pocket in E12.
- Null vectors of V: none (positive definite); no time-like direction in V. V-projections of the five links have Gram [[3,3,1,1,2],[3,26/7,9/7,10/7,2],[1,9/7,4/7,3/7,5/7],[1,10/7,3/7,5/7,5/7],[2,2,5/7,5/7,10/7]], rank 4, not equal pairings.
- Rung table (T on V, order m, T^{m/2}=-I for even m): E9 Phi5 dim 4 det 125 (4,0,0) zero node 5 angles 2pi/5,4pi/5; E13 Phi8 dim 4 det 196 (4,0,0) node 6, pi/4, 3pi/4; E18 Phi12 dim 4 det 676 (4,0,0) node 7, pi/6, 5pi/6; E25 Phi18 dim 6 det 15987 (6,0,0) node 8, pi/9, 5pi/9, 7pi/9; E38 Phi30 dim 8 det 2927521 (8,0,0) node 9, pi/15, 7pi/15, 11pi/15, 13pi/15. All pockets positive definite.

## Failures and slips
P1 failed (signature (4,0,0), the brief's (3,1) is the M4-projection's); P2 failed (V cap M4 = 0); P3 failed (T leaves M4); P4 moot. I ran the first V computation before writing predictions for steps 2 to 6 down; the predictions above are as I held them before part 2.

## Limits
V is the Phi_8 eigenspace of one fixed bipartite turn T_13; other cuts give conjugate pockets (CRY-323). Lattice V cap Q(E13) is the nullspace basis, saturated (unit pivots). Quaternion reading by hand only. No Lean.
