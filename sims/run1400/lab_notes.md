# Run 1400: the two-slit count in whole counts, made of NOR gates; and what a net that reads only shares cannot do

Exploration towards BOT-131 (the bridge from gates to amounts on links). One round. Whole numbers only, every start counted, no random numbers, no seeds.

## Searched first
`registry.py find`: "bridge gates amounts", "interference count falls path"; `seen.py`: "two slit", "signed count", "minus sign NOT flip", "doubling root two". Read in full: BOT-131, BOT-291, BOT-254 to BOT-258, WAL-192, WAL-193, WAL-147, BOT-118, BOT-146, BOT-116, BOT-117, BOT-126, BOT-278, BOT-279, EIN-116, EIN-117, WAL-134, WAL-142 to WAL-145, BOT-153, BOT-299, BOT-014, QUA-116, QUA-117, BOT-282 to BOT-287, BOT-294 to BOT-296, BOT-123, BOT-122, BOT-136, WAL-151, BOT-259 to BOT-267, BOT-125, BOT-115, QUA-096, the three redo-read notes (bridge_leads, next_test), notes/holon-informs-map-2026-11-27.md.

Already on the map, so not new here:
- A meeting of two sign patterns PLACE BY PLACE is the whole count n − 2d, each place an XNOR of four NORs (BOT-278, TopDown/Floor/MeetingCount). The adder is not built.
- The eighth turn on two whole counts (T, B) is the event of two with outputs swapped; its sign is a comparison (BOT-279). Not said there: what net of wires does it.
- Over the grid of all pairs of places of two stretches a NOR hands on exactly (ticks of one) × (ticks of the other) (WAL-144, TopDown/Horizon/GateHeat.grid_product); in time the same for coprime periods (BOT-136). These are products of SHARES, for NOR.
- Means of finite streams turn exactly only by quarter turns; a scaled eighth turn keeps at most half the square (BOT-255). A plain doubling of NORs from one NOR has no distinctions (BOT-122).
- No "two slit", no "signed count over a bundle", no statement that ties the 1/√2 of the event of two to the doubling of the graph was found.

## Tested
Reading put in (named, not new as a sign reading: BOT-254, BOT-278; new as a reading of a LINK): a link is a bundle of n wires of one layer; its amount is the signed count T = (noughts) − (ones). Nothing is a balanced bundle (T = 0), not an empty one. Joining two bundles is laying their wires side by side. A NOT is NOR(x, x).

A. The event of two by wiring: from bundles A, B of n wires, A' = A ∪ B and B' = A ∪ NOT B (every wire feeds two places: fan-out two, the layer doubles).
B. The reading: the pair grid of a bundle with itself, one XNOR (four NORs) for every ordered pair of wires.
C. The two-slit net, NOR gates only: source S (n wires), nothing V = W ∪ NOT W; paths P1 = S ∪ V, P2 = S ∪ NOT V; a shutter on a path replaces it by H ∪ NOT H (H its first half); ports bright = P1 ∪ P2, dark = P1 ∪ NOT P2; pair grids on both ports. Counted for every S and every W, n = 2 and 4, shutters: none, on 1, on 2, on both.
D. What nets that read only shares do: every Boolean function of (x1, x2, y1, y2), two unlinked reads of each of two paths (65536 functions), its exact share polynomial f(p, q) over the grid; "closed" = share nought. Which have f(p, p) = 0 for an inner p, and what do they show for one path?
E. The plain NOR in signs on the grid, and its linear part about the growing graph's own share (3 − √5)/2 (sympy, exact).
F. Whole-number turns (T, B) → (aT − bB, bT + aB) by copies and NOTs: wires needed (|a| + |b|) n against the growth a² + b² of the squares' sum; for which (a, b) is no padding with nothing needed (|a|, |b| ≤ 6).
G. In time: a stream of period n met by XNOR with a copy slowed n-fold, over n² ticks (all n ≤ 6, all patterns).

## Predicted before (written and saved before the first run)
1. A: counts T + B and T − B exactly, for every pattern; squares' sum doubles while the wires of a link double; done twice the count is 2T on 4n wires. By hand, certain.
2. B: signed count of the pair grid = T² exactly; share of pairs that differ = 2αω with α, ω the bundle's shares. Certain (algebra).
3. C: dark port grid count 0, T², T², 0 and bright 4T², T², T², 0 for shutters (none, 1, 2, both), T the source's count, for EVERY S and W. T²/wires summed over ports and shutters stays T²/n: 1, 0 with both open; a quarter, a quarter and a half at the shutter with one closed. I expect no exception; if my shutter H ∪ NOT H were wrong it would show here.
4. D: every function with f(p, p) = 0 at an inner p is the constant nought (every input pattern has positive weight), so no net that reads the two paths unlinked shows an exactly dark share at inner strength. Among functions with f(p, 0) = f(0, p) for all p (symmetric single-path shares) and f(p,p) < f(p,0) for small p: I expect the fall on opening the second path to be of order p² at most when f(0,0) = 0, never the full 2√(pq)-kind first-order cancelling; i.e. f(p,p) − 2 f(p,0) = O(p²) for every one of the 65536 (derivative argument). Certain by calculus; the count is a check of my own argument.
5. E: sign of NOR = (1 − s_x − s_y − s_x s_y)/2; about the fixed mean m* = √5 − 2 the linear part is −(δx + δy)(1 + m*)/2 = −(δx + δy)/φ with φ the golden ratio. Guide only; I do not know yet what it is good for.
6. F: no padding needed exactly when |a|, |b| ≤ 1: the event of two, and the trivial cases. By hand (|a| + |b| = a² + b² over whole numbers).
7. G: signed count over n² ticks = T² exactly (each bit of the slow copy meets every bit of the fast one once).
I differ from the brief's guess in one place: there "two events of two = one doubling"; my count says ONE event of two is one doubling of a link's wires (two rounds a tick would be a fourfold growth a tick).

## Results (computed, `run.py`, about 1 s, results.json; Lean where marked)
- A (event of two by wiring): holds for all 1364 pairs of patterns, n = 1 to 5: counts T + B and T − B, squares' sum doubled, wires of a link doubled, done twice 2T and 2B on 4n wires. PROVEN for all bundles: TopDown/Bridge/SignedCounts.event_sum, event_diff, event_squares, event_length, event_twice_first, event_twice_second. That fewer than 2n wires cannot do it: needs_doubling (proven).
- B (pair grid): for all 126 patterns, n = 1 to 6: agreements minus differences = T²; pairs that differ = 2 · noughts · ones. PROVEN for all bundles with the gate XOR: grid_xor (product of two counts), grid_square, pairs_differ. (With XNOR, whose one means "agree", the grid's signed count is −T²: a sign convention; the run counts agreements minus differences.)
- C (two-slit net, NOR gates only): as predicted for every source S and every W: n = 2 (32 cases), n = 4 (256), n = 6 (2048; 9 492 480 NOR gates evaluated). Shutters (none, on 1, on 2, both): bright grid 4T², T², T², 0; dark grid 0, T², T², 0. Example row n = 4, T = 4: 64, 16, 16, 0 and 0, 16, 16, 0. T²/wires over ports and shutter adds to the source's T²/n in every case: 1 and 0 of it with both open; a quarter, a quarter, and a half at the shutter with one closed. PROVEN for all bundles: two_slit_both, two_slit_one, two_slit_other, two_slit_none (a closed path there is ANY balanced bundle), grid_join (the interference term is twice the count of the cross grid).
- D (nets that read only shares, closed = empty): of the 65536 functions of two unlinked reads of each of two paths, exactly one has share nought at p = q = 1/2: the constant nought. The first-order part of f(p,p) − f(p,0) − f(0,p) + f(0,0) is zero for all 65536. Of the 6144 that are empty at nothing and show the same share for either path alone, 5120 have a first-order single-path strength, and for every one of them f(p,p)/f(p,0) → 2 as p → 0: opening the second path DOUBLES at low strength, it never cancels. None is identically dark with a single-path share. XOR of one read each: f(p,p) = 2p − 2p², f(p,0) = p. PROVEN in general: TopDown/Bridge/NoTwoSlitFromShares.no_two_slit (any f differentiable at nothing), dark_means_constant (any number of unlinked reads at inner shares), mono_eval (no NOT, no lowering).
- E (plain NOR in signs): sign = (1 − s_x − s_y − s_x s_y)/2 on the four rows; on the grid 2T' = n_A n_B − n_B T_A − n_A T_B − T_A T_B (all patterns, sizes 1..4 × 1..3; PROVEN: grid_nor). About the fixed mean √5 − 2 (share of ones (3 − √5)/2, the growing graph's own, BOT-123) the linear part is −(δx + δy)/φ, φ the golden ratio (sympy, exact). A guide, not a result: what it means is run 1401's subject and the note's lead.
- F (whole-number turns): padding (a² + b²) − (a + b) is zero only for (0,1), (1,0), (1,1) among 0 ≤ a, b ≤ 6; PROVEN for all whole a, b: no_padding_iff. The wirings for (1,1), (2,1), (3,4) give the right counts and squares for all patterns n = 1 to 3.
- G (in time): for all 126 patterns of periods 1 to 6, a stream met by XNOR with its copy slowed n-fold has agreements minus differences = T² over n² ticks. Computed only.

## Failed predictions
None in this run. (Prediction 4 was "certain by calculus" and the count agrees; it is a check of my argument, not a discovery.)

## Slips
- First version of part B had a dead test (`... or True`) for the grid's sign; replaced by the right statement (XNOR's one is "agree", so the grid's signed count is −T²) and rerun; results unchanged.
- In the brief's words the target was "a share that goes to zero when both paths are open". What goes to zero here is NOT a bare share of ones: it is agreements minus differences of the dark port's pair grid (its share of ones stays a half). Part D proves a bare share cannot do it in an unlinked reading. I say this plainly because it is the point where the worked example departs from the wording of the task.

## Limits
- The bundling is put in: which wires make a link. Nothing here says a link of the map is a bundle.
- Nothing turns a signed count into one bit: no adder, no comparator built (BOT-279 has the same gap). The count is a property of a bundle; each grid gate gives one bit for one meeting.
- The pair grid costs the square of the wires in gates.
- Phases: only whole-number turns (tan of the angle a fraction), with balanced wires added except for the event of two; quarter turns need two bundles a link (BOT-254). No general angle (BOT-258 stands).
- Part G (time) is counted for periods up to 6 only and is not in Lean. Nothing here is a statement about streams in time beyond it.
- Sizes: A n ≤ 5, B n ≤ 6, C n = 2, 4, 6, D two reads a path, F |a|, |b| ≤ 6 (Lean covers all sizes for A, B, C, F and the general no-go for D).

## What it is and is not
It is: an exact worked example, in whole counts and NOR gates, of sum-with-sign, of the square as a meeting of two, and of the two-slit count; with a proof that the same cannot be had when a closed path is an empty one and the paths are read by their shares. It is not: a derivation of the map's amounts from the model. Three things are put in (bundles as links; nothing as balance; the pair grid as the reading), and each is named in the note notes/nuts/bridge-2026-11-28.md with what it would take to force it.
