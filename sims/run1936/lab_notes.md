# Run 1936: which of the evening's exact facts hold in all 256 orders of the nine reflections

new: for each of the 256 orders: characteristic polynomial, ring lengths, classes of counts (E, Q), the day vector, harmonics, the two rings through theta, straight movers, and the partitions of the 240 roots by class, with the flip graph of the orders (conjugation by one reflection) and which flips fix theta.
reproduced: CRY-246/967 (order 30, ring lengths 2,3,5,6,10,15,30 with 2,6,30,12,40,90,60 and <b,b> = 30 in all 256) and CRY-1508/1509 in the standard order.

## searched first
registry find order nine 256: CRY-244, CRY-246, CRY-255, CRY-258 (moving the first factor to the end is a conjugation by that reflection), CRY-967 (all 256: order 30, cycle type, <b,b> = 30), CRY-1515 (matter ladder in every order, each root's T changes). Not found: the classes of counts (E, Q) over the 256 orders, theta fixed.

## tested
Per order o (matrix W_o = word(o)): the facts 1 to 8 of the brief, exactly in integers. Flip graph: o -> o' by moving the first factor k to the end; W' = s_k W s_k, so bits'(a) = <W^t s_k a, s_k theta>. By hand: s_k theta = theta for k = 1..7 (theta is orthogonal to those simple roots), s_0 theta = -theta (bit sign flips, class kept), only k = 8 moves theta to a new root.

## predicted (before running)
1. Characteristic polynomial and ring lengths: all 256 (CRY-967 already says rings).
2. Multiset of (E, Q) the same in all 256, because flips by k != 8 relabel roots by an element fixing theta up to sign. Prediction on the flip at 8: it changes the partition but I expect the multiset to survive too; if it fails, it fails in orders where s_8 is flipped relative to the standard (about half). Day vector: <b,b> = 30 in all.
3. Class a function of |f| for f != 0 and 2+6+20 at f = 0: all 256 if 2 holds.
4. Period 2, 3, 5 only: all 256.
5. The simple roots on the rings through +-theta: varies with the order; nodes 5..8 only in the standard-like orders. Expect more than one distribution.
6. Ten straight movers in all 256.
7. Distinct partitions: more than one; related by the stabiliser of theta up to sign (W(E7) x Z2) at least for flips not at 8.
8. Facts depend only on the orientation pattern of the edges (0,8) and (8,7) at most; one normal form per pattern.

## results (run.py, run2.py, run3.py; exact integers; mpmath 40 digits only for the DFT cross-check)
1. All 256: W^30 = 1, the charpoly of the 8x8 W equals (x-1)(x+1)(x^2+x+1)(x^4+x^3+x^2+x+1) as polynomials (sympy), P(W) = 0, ring lengths 2,3,5,6,10,15,30 with root counts 2,6,30,12,40,90,60.
2. All 256: multiset of (E,Q) = 2,6,60,52,60,50,10 on (0,30),(10,20),(14,16),(15,15),(16,14),(18,12),(24,6); histogram of f identical (5,6,15,20,30,30,28,30,30,20,15,6,5); <b,b> = 30; theta itself is always in (14,16).
3. All 256: class is a function of |f| for f != 0 (1:(14,16), 2:(16,14), 3:(15,15), 4:(18,12), 5:(15,15), 6:(24,6)); f = 0 splits 2 + 6 + 20 on (0,30),(10,20),(18,12).
4. All 256: P(shift) g = 0 for every root and shift (0 failures); DFT at all frequencies but periods 1,2,3,5 below 4e-39 in three orders.
5. All 256: the 60 roots with a size-two bit are exactly the ring of theta (30 roots, f = 1) and the ring of -theta (f = -1), one size-two tick a day each. Which simple roots lie on them varies: 32 distinct subsets of {4,5,6,7,8} (nodes 1,2,3 never). Rule (verified in all 256): node k in 5..8 lies on the rings iff the nine-order passes through it (one of its two diagram edges points in, one out); the hub 4 iff its out-neighbours are exactly {5} or exactly {2,3}. Sizes of the subset: 0:12, 1:52, 2:88, 3:72, 4:28, 5:4 orders. The standard order's subset {5,6,7,8} occurs in 12 of the 256 orders ({4,5,6,7,8} in 4 more). Positive simple root a_k vs its negative: node 8 only as -alpha_8 on ring(theta); 4..7 either sign.
6. All 256: 10 roots with |f| = Q (straight movers).
7. 128 distinct partitions of the 240 roots into the seven classes, each shared by exactly two orders: an order and its reverse (all eight edges flipped; W^-1). The two are not related by a single edge.
8. Every one of the 256 orders is W_o = g W_std g^-1 with g a product of s_1..s_7 and -s_theta, so g fixes theta (g in W(E7) = stabiliser of theta, found by moving the first factor to the end, never node 8, W' = s_k W s_k), and then partition_o = g(partition_std) and b_o = g b_std, in all 256 (checked, 256/256). So ONE normal form up to the stabiliser of theta. Flipping any single edge changes the partition (256/256 for each of the 8 edges), so the partition depends on the whole orientation, not on the (s0,s8) or (s2,s4) pattern alone; the pattern-independent facts are exactly the label-free ones above. Without -s_theta (flips at 0) and 8, only 128 orders are reached.

## slips and failed predictions
- Predicted 8: facts depend only on the (0,8),(8,7) pattern. Wrong in form: the label-free facts depend on no edge at all; the partition changes with every edge.
- Predicted 2/3 as possibly failing in flips at s_8: they do not fail; s_8 never needs to be flipped (every order reachable without it, g fixes theta).
- Not predicted: orders paired by reversal share their partition.
- My first rule guess for item 5 (positive simple roots only) gave 176 mismatches; wrong because ring(-theta) carries the negatives. Used the union.
- Run 1936's run.py first compared simple roots only up to sign of the union: stated in 5.

## limits
Label-free only; no tick-frame labels (undefined for other orders). Partition equality is checked against g(standard), not the group-theoretic size of the stabiliser of the partition. Classes are of (E,Q) only, not of rings or the finer day-sum.
