# Run 1367: the 64 pairs of hops at rOne against the split chi -> q chi c (Box 2 of the seventh second read)

## Searched first
- `registry.py find`: "hop pair split" (CRY-186 and CRY-088 only), "axis split chi" (nothing new).
- `seen.py`: "hop mirror pairs", "split along axis quaternion" (CRY-186, CRY-192, run 1365's W4 line; no earlier test of the pairs of hops against the nine splits).
- Read: second-read-wave-seven (Box 2), the explorer's note (W4: "computed: two mirrors of the four; which sign goes forward: put in"), CRY-186, 187, 192, 193, 195, HopAndDay and FairHops headers, tower/stack.py.
- Code reused: sims/run1365/run.py (copied, not imported, because importing it rewrites its results.json): the quaternion coordinates of the first four, L_q, R_q, the nine maps chi -> q chi c, the blocks and copies.

## Tested
For each ordered pair (n, n') of the eight halves of rOne (64): the composite of the stack's two hop mirrors, mirror in (-n', 1) after mirror in (-n, 1) in C9 (tower/stack.py `mirror`), read as a map on E8 parts plus a frame change (by hand: mirror_ofPair gives x -> s_a x, frame n -> n - pair(x,a); this is also checked by running tower/stack.mirror on the 9-vectors). Its action on the 16 roots of each of the 8 copies, on the half blocks, and on a half block's four lines in the quaternion coordinates. Compared with the nine maps x -> q x c.

## Predicted before (saved before the first run)
1. Every composite keeps each of the 8 copies (a mirror in a root of the first four touches only the first four's part) and each half block (P10 of run 1365: such a mirror exchanges two wires of F_v0, with a flip of both or none, so the product of the four signs stays).
2. Sorting by n - n': nought gives the identity (8 pairs).
3. Along an axis (face vector): pair(n, n') = 1 by FairHops item 4 (frame 1 = 2 - pair), so the composite of two mirrors in roots at 60 degrees has order 3, not 2. All nine maps chi -> q chi c square to the identity. So I predict REFUTED for all three axes: the face pairs give order-3 maps, of the form x -> p x q with p, q Hurwitz units, not an involution.
4. Edge pairs (pair 0): commuting mirrors, an involution that is minus one on a plane; I predict these are among the nine, but with no fixed c across the two pairs of one edge vector (not tested before: a guess).
5. Step pairs (pair -1): order 3 again, so not among the nine.
6. So the order question (Box item 5) is not asked if all axes are refuted; I will report what the step pairs are as x -> p x q.
7. The other half block sees the same 4x4 map (the map acts on the first four's coordinates alone and the two half blocks' lines both live there), not a conjugate split.

## Results (computed, exact; sims/run1367/run.py, results.json)
- All 64 composites: the E8 part is the product of two mirrors of the first four, checked against the stack's own 9-dimensional mirrors (tower/stack.form with C9) on all 240 roots at frame 0; the rest of the 8 coordinates is untouched. The frame change at rOne is 0, 1, 2, 3 for nought, face, edge, step pairs (FairHops item 4 reproduced); on the 240 roots the frame change is spread (nought: 0 on all; face: -2..2 as 1, 56, 126, 56, 1; edge: 14, 64, 84, 64, 14; step: 2, 27, 54, 74, 54, 27, 2 for -3..3).
- Prediction 1 held: every composite keeps each of the 8 copies, each half block (8 of 8 for all 64), and permutes each half block's four lines among themselves (both blocks of copy (1,0,0) checked).
- On the quaternion coordinates every composite is x -> p x q with p = n' conj(n), q = conj(n) n' (n, n' unit quaternions of the halves; verified as a matrix identity for all 64).
- Nought (8 pairs): the identity. Edge pairs (12 vectors, 2 each): order 2, and BOTH ordered pairs of an edge vector are among the nine: for the edge vector with nonzero coordinates on axes a, b (a before b in i,j,k) they are x -> a x b and x -> b x a, with sign + when the two nonzero coordinates have the same sign, - when they differ (so the two pairs of one edge vector have q and c swapped, no fixed c); opposite edge vectors give the same two maps.
- Face pairs (6 vectors, 4 each): order 3 for all 24 pairs. Not one is among the nine (all nine have square 1). Axis verdicts: i, j, k all REFUTED (8 pairs each, 0 in the nine). What they are: x -> p x q with p and q of real part 1/2, and, for the difference along axis m with sign s, the m-component of both p and q equal to -s/2 (1/2 for s=-1... as computed: s=-1 gives +1/2, s=+1 gives -1/2), the other two components free in signs: four different maps per face vector (so also no fixed c), 4+4 = 8 distinct maps per axis with those of -q the inverses (reversed pair is the inverse, computed).
- Step pairs (8 vectors, 1 each): order 3: x -> p x p with p = (-1 - (x i + y j + z k))/2 for the step (x, y, z): one omega-type unit per step. Not among the nine.
- Other half block: the very same 4x4 map (it acts on the first four's coordinates alone); no conjugate split appears. Prediction 7 held.
- Order question (Box item 5): not asked, since the axes are refuted. NOT tried: whether a step composite equals a product of three face or edge composites in a fixed order (they are not "axis splits" here); not tried: other places than rOne; not tried: hop pairs taken as left-right pairs of two different frames up (here both hops one frame up from the same frame, as in FairHops).

## Failed predictions
None. All seven held (3 and 4 included). The refutation was predicted from order 3.

## Slips
First run crashed: a loop variable t was overwritten by the copy index; fixed and re-run (the only run of the results; no remainder chased).

## Limits
Place rOne only; the cube basis emb; hops one frame up; the composite taken as the product of the two mirrors in the stack's order (first n, then n'), the reverse order being the inverse.

## What it is and is not
Computed, exact, finite (64 pairs, 240 roots). The test refutes the statement "pairs along an axis are the split x -> q x c". It does not say a split is absent from the stack: the single mirrors (reflections) are not splits either, and the edge pairs ARE splits of two-axis form (a x b), a shape worth noting as a lead, not a result.
