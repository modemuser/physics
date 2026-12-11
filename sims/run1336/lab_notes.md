# Run 1336: the sign round a loop of the map's own place rule; a seam; the edge of a region; every link a twist (BOT-336, BOT-217; 28 Nov box)

## Searched first
`registry.py find`/`seen.py` on odd loop sign, seam edge horizon, every link twist (as in run 1335's notes; BOT-336, BOT-217, BOT-246, BOT-256, run 1335, TopDown/Bridge/LoopSign, TopDown/Rule/ComplexEventGauge, TopDown/Quantum/LoopPhaseSeen, TopDown/Floor/Twist, TopDown/Horizon/MirrorIsSignFlip). Names sims/run1336 and TopDown/Bridge/SeamAndEdge were free (ls).

## Tested
The map's place rule on amounts on arcs (a link taken one way): the amount arriving along arc a_j leaves along the back of a_k with M[k][j] = 2/q - delta (q = links a place; own entry -(1-2/q) = -1/2 at q=4, -3/4 at q=8; off-diagonal +2/q). Exact fractions, sparse propagation. Nets: ring n=3,4,5 with 2 (q=4) or 4 (q=8) parallel links per pair; torus 2x2, 3x3, 4x4 (q=4); body-centred torus, hops (+-1,+-1,+-1), period 2 and 3 (q=8).
1. Classes (Z2, arc graph): which sign readings are relabellings of "all plus".
2. Random sign relabelling D of arcs (covers flips of link direction and of a place's ones and noughts): <a|(D U D)^m|a> and all others against plain.
3. Lap amplitude (winding one, back at the same arc) by number of turnings back; a seam (every link of one cut flipped); traces of U^m plain against seam.
4. Edge of a region S (links with exactly one end in S flipped): exact against plain times D(b)D(a), D(arc) = -1 iff its head is in S.
5. -U against U.

## Predicted before: predictions.md (saved first).

## Results (computed, exact fractions; results.json)
1. Sign class (odd transitions after a BFS potential; zero = pure relabelling): "minus per turning back" (the rule's own) is NONZERO on every net, bipartite or not (18/48 ... 762/1728). "Minus per link" (every step -) is zero on exactly the bipartite nets (ring 4, torus 2x2, 4x4, bcc 2) and nonzero on the odd ones (ring 3,5; torus 3x3; bcc 3). The product of the two (what separates them: minus per transmission) is nonzero everywhere. So the rule's sign is not "minus per link" on any net; they differ on a lap of transmissions.
2. Random D (6 starts, 6 steps): diagonal return amplitudes equal exactly, off-diagonal ones equal plain times D[b]D[a] exactly (ring 3, torus 2x2, 3x3, bcc 2); 44 to 390 off-diagonal entries really changed sign. So the invariant is the closed walk; a single entry is not.
3. Lap, ring n=3,4,5, q=4: the first lap (m = n, no turning back) is +1/2, positive on odd and even rings; with the seam -1/2. For m > n the winding-one sum is exactly 0 (the reversal terms, which carry (-1)^r and different sizes, cancel; the table of unsigned weights by r is in results.json). So the sign of the sum is not a sign beyond the first lap; only the sign of single walks is. Literal seam (cut links flipped) traces: ring 3: tr U^m plain 0,6,6,6,0,12,... seam 0,6,-6,6,0,12,...: first difference at m=n, the m=2n traces equal (two laps back). Ring 4: 16 against 0 at m=4, equal at 8. Torus 3x3 plane seam: differs from m=3; torus 4x4: from m=4.
4. Edge: ring 12 (S = 6 places), torus 4x4 (2x2 block; one place), bcc 3 (one place): outside to outside amplitudes identical, every amplitude = plain times D[b]D[a], exactly (192 to 3584 entries per case). Loops cross an edge evenly: unseen from outside, inside amplitudes' sign flipped relative to outside.
5. Every link a twist (-U): bipartite nets (ring 4, torus 2x2, 4x4, bcc 2): all diagonal amplitudes identical for every m <= 7, off-diagonals times (+1 same colour of heads, -1 different): a pure relabelling, exactly; a neighbour's amplitude is flipped, the neighbour's neighbour's is not. Odd nets: diagonal differs exactly at the odd m >= n (ring 3: m=3; ring 5: m=5; torus 3x3, bcc 3: m=3,5,7). (On the rings the later odd m agree because the winding-one sum is zero there.)

## Slips
First gauge test had D wrongly applied to the start vector (reported false); fixed and rerun (true). First run wrote results.json to the repo root by mistake (cwd), overwriting an untracked root results.json that was there at the start; NOT restorable by me, and flagged to the lead. No other file outside the owned ones touched.

## Limits
Finite nets listed. Sizes (2/q, -(1-2/q)) enter: only signs of single walks are invariant. "Sign of the sum" is not meaningful once reversals cancel. Z4/complex phases not tried. Gate-level horizon not tested.

## What it is and is not
A computation, plus Lean (TopDown/Bridge/SeamAndEdge: gauge facts for any net). Nothing derived from bits and ticks; the rule's own signs are the map's rule, not new; no horizon derived.
