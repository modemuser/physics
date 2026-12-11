# run1619: E8 riding on the null links of E12 (exact)

## Searched first
`registry.py find null link E12` (31 records, CRY-445 etc.: top-down targets, nothing on links carrying E8 roots), `registry.py find affine delta null root` (89; CRY-123, 252: stack hops, not this), `seen.py affine node E9`. Not found in this form. Builds on runs 1612 (null links), 1614 (T, M-part and E8-part of T n_j).

## Tested
Q(E_N) simple-root coordinates, Bourbaki edges as in run 1614 (nodes 1..8 = E8, 9 = connecting node c8, 10..12 = space roots c9..c11). Split v = m + e (m in E8-perp M, e in E8; E8 unimodular so e = G8^-1 (pairings with nodes 1..8)). Items: r and delta; (m.m,e.e) catalogue of real roots (membership by descent with simple reflections; W(E8) fixes M pointwise so one representative e per W(E8)-orbit suffices); s_c8 and the group of nodes 9..12; fusion of two carried roots; T iterates.

## Predictions (written before running)
1. r = -theta, theta = (2,3,4,6,5,4,3,2) highest root; delta = c8 + theta null, orthogonal to E8, delta = -n_1 exactly for E9..E12.
2. Pairs (m.m,e.e) with sum 2; every norm-2 vector found is a real root; a null m (nonzero) carries all 240 roots; (2,0) at every |t| (12 at t=0, 12,24,24,48...).
3. s_c8 fixes n_1, n_j -> n_j + n_1 - r null. The group of nodes 9..12 is W(A4)=S5, finite: orbit of the four links = 5 null vectors with Gram I-J (a fifth link outside M). Reachable null m: e = 0 only if m null; vectors with m time-like carry e.e = -m.m.
4. All n_i+e (e root) are real roots; for i!=j fusion root iff e1.e2 = 0 (126 partners per root); result m=n_i+n_j (norm -2), e norm 4.
5. T: e = c_j * root on T n_j; matter e grows with ticks (infinite-order Salem part), m turns time-like (m.m = -e.e).

## Results (run.py, part2.py, part2b.py; exact integers; results.json, part2.json)
1. delta = c8 + theta = (2,3,4,6,5,4,3,2,1[,0..]) is null and orthogonal to nodes 1..8 for E9..E12. r = -theta (theta = omega_8 = highest root, c8.theta = -2). With n_1 := -delta: c8 = -n_1 - theta, Gram of n_1..n_4 = I-J, w.w=-12 (E12). E10/E11: same with 2/3 links by c_{8+j} = n_j - n_{j+1}.
2. Catalogue, per sign of t (s = sum k_j = 4t, m = sum k_j n_j, m.m = sum k^2 - s^2), (m.m, e.e), #m real-root-carrying / #m of that norm:
   t=0: (2,0) 12/12; (0,2) m=0, 240. t=1/4: (0,2) 4/4 [the links; x240]; (2,0) 0/12. t=1/2: (-2,4) 6/6 [x2160]; (0,2) 4/8 (only 2n_j); (2,0) 0/24. t=3/4: (-4,6) 12/12 [x6720], (-6,8) 4/4 only for e in the 17280-orbit (not e=2*root), (0,2) 4/16 (3n_j). t=1: (-6,8) 12/24 (m = (3,1,0,0) perms), (0,2) 4/8 (4n_j), (-2,4),(-4,6) 0. Data fit: real root iff all k_j >= 0 (and for (1,1,1,0) e not 2*root); I did not prove it. Every norm-2 vector at t>0 with m space-like (m.m=2) is NOT a real root (0 of 12..84): norm 2 is not enough in E12. Descent test checked on 300 random W-images (all recognised).
3. s_c8(n_1)=n_1, s_c8(n_j)=n_j+n_1+theta (null, m=(1,1,.,.)-type, m.m=-2, e=theta, e.e=2). Group of nodes 9..12 is W(A4)=S5: orbit of the 4 links has 10 null vectors: 4 links (m.m 0, e=0) and 6 pair-links n_i+n_j+theta (m.m=-2, e=theta). Orbit under all W(E12), depth<=4: 26 vectors: (m.m,e.e) = (0,0):4, (-2,2):20, (-6,6):2. Always e.e = -m.m (isometry, null): null vectors with time-like m carry e of norm -m.m.
4. n_j + e is a real root for all 240 e and all four j. i != j: (n_i+e1)+(n_j+e2) has norm 2+2 e1.e2; real root for all 1008 sampled cases with e1.e2=0 (126 partners per root: counts of partners by e1.e2 = 2:1, 1:56, 0:126, -1:56, -2:1); e1.e2=-1: null (m.m=-2, e.e=2); e1.e2=1: norm 4; e2=-e1: m=n_i+n_j, e=0, norm -2. Same link: 2n_i+e1+e2 root iff e1.e2=-1 (all 448 sampled real roots).
5. T on bare links: T n_1 = n_2 (tick1, e=0), then e appears: (m.m,e.e) = (-2,2),(-6,6),(-12,12) at ticks 2,3,4 (m = (0,1,0,1),(0,1,1,1),w), plateau at m=w for ticks 4-7 with e coordinates shrinking, then t keeps growing: (-18),(-34),(-70),(-124),(-190) at ticks 8-12; e.e = -m.m throughout. n_1+theta: carried root stays on m null/zero for 7 ticks, then (-2,4),(-6,8),(-12,14). n_2+theta: tick 1 becomes (m.m,e.e)=(2,0): pure A3 space root, ticks 5-9 m=0 pure E8 root.

## Predictions vs results
P1 confirmed. P2 failed (not all norm-2 vectors are roots; (2,0) at t>0 never roots; nonzero null m carries roots only for m = k n_j). P3 partly failed: orbit size 10, not 5 (the fifth is not a link; six pair-links carry theta); rest confirmed. P4 confirmed (only n_j+e tested with 240; fusion confirmed). P5 confirmed (e grows without bound over 12 ticks, m time-like).
Slips: first catalogue used one m per class (L[0]), wrong; redone per m in part2.py. Limits: |s|<=8 (|t|<=2), e.e<=8 only; membership by descent; rule k>=0 not proved; T from run 1614 turn(12) with one bipartite cut. No Lean.
