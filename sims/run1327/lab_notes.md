# Run 1327: rings of NOTs joined to two more rings; are the lap counts handed on? (D06, D07, BOT-331)

## Searched first
registry.py find (joined rings lap count; ring NOT link sum difference), seen.py (ring NOT lap; LINK_ENTRY joined). Found: BOT-331 (this question, open, "not started"), BOT-329 (a place of an even ring read over a lap = T_E - T_O), BOT-318 (no event of two between plain-NOR layers), BOT-326, BOT-336, BOT-299/run1303, runs 1265/1266 (LINK_ENTRY). No record already answers it. Name sims/run1327 and Physics/Bridge/JoinedRings.lean free (ls).

## Tested
Rings A (nA) and B (nB) of NOTs, 2..8 each, every start (2^nA x 2^nB). Lap count s = signed count (nought +1, one -1) of one gate (gate 0) over one lap (even ring: n ticks; odd ring: 2n ticks, "std") and also over one lap for every ring ("one"). Rings C and D of m NOTs (m = 2..8), start all zero (put in), fed from A and B by three joinings:
- nor2: C0(t+1) = NOR(A_a(t), B_b(t)); the rest of C is a chain of NOTs (open).
- entry2: ring closed, C0 = NOR(C_{m-1}, A_a), C_{m//2} = NOR(C_{m//2-1}, B_b) (two LINK_ENTRY erase entries).
- g3: ring of NOTs whose gate 0 writes C_{m-1} xor NOR(A_a, B_b) then NOTs (the gate of three's write r xor NOR(p,q); A and B pass on untouched).
C taps (a,b) = (0,0); D taps (1,1) mod size. C read at gate 0 and gate m-1, window from tick 1 and from tick 17 (after the transient).
Question 1: are sC (and sD, and the pair) functions of (sA, sB) alone? Which: linear (event of two: rows (+-1,+-1)), bilinear/product, other. Spread = distinct sC per (sA,sB) cell; also share of variance explained by cell means.
Question 2 (D07): flip one start bit of A, B or C; over every start and tick count how many of the four joint readings (A_a, B_b at t; C0, D0 at t+1) change, tally even/odd among nonzero changes.

## Predicted before (saved before the first real run)
1. nor2 and entry2 hand on a function of (sA,sB) only at special sizes, never the sum and difference; at most a count-like function (a NOR's meeting term). Odd A or B under "std" has sA = 0 always (BOT-329), so no information passes there.
2. g3 hands on more: where C's size equals a lap of A, a closed ring with xor feeds linearly mod 2 but the signed count is not a function of (sA,sB) in general because meeting terms enter via NOR(a,b).
3. In no joining is (sC, sD) the pair (sA + sB, sA - sB) up to scale for all sizes.
4. A single flip changes an even number of the four joint readings only where the NOR's other input is 0 (both change); odd otherwise; so neither "always pairs" nor "always odd" for plain NOR joints. Where every wire travels with its NOT (pairs (w, not w)) parity is even trivially.

## Results (run.py, results.json, summ.py; 8232 rows; one round, nothing chased twice)
Sizes nA, nB, m each 2 to 8 (343 size triples), every start of A and B (up to 65536), 3 joinings, C and D, 2 lap modes, 2 gates, 2 windows. Computed, exhaustive over starts; C and D start at zero (put in).
1. nor2 (pure NOR join) and g3 (gate of three): in no case is the lap count of C or D a function of (sA, sB). Best explained share of variance by (sA,sB) cell means: nor2 0.0 to 0.8 depending on parities (largest for even A, even B, odd C: 0.79); g3 under 0.2 everywhere (about 0.00 to 0.04 at gate 0): the xor feed makes the count nearly independent of the lap counts.
2. entry2 (two erase entries on a closed ring of NOTs): functional only in a few cases (36 of 5488 C or D rows in "std", 14 in "one"), all at m equal to nA or nB (the entering ring's own length). In "std" they are: constant (odd C over two laps gives nothing, BOT-190 in signs; 12 cases) or a nonlinear table of 9 cells (nA, nB, m = 2,2,3 / 2,2,5 / 2,2,7 / 2,5,5 / 3,2,3 / 7,2,7). In "one" (one lap for odd rings) the linear cases are sC = -sB or sC = -sA alone: one entering ring's lap count handed on with a minus, no sum, no difference, no meeting term (14 rows). The pair (sC, sD) is functional in 18 rows, never as sum and difference (all constant, or the 9-cell table).
3. Odd rings: with the lap rule of BOT-329 ("std": two laps) sA = 0 for every start of an odd ring, so nothing is carried (explained 0.00 where A and B are both odd). With one lap an odd ring's seam is an alternating sum, not a total.
4. D07, flip one start bit of A (or B), 4 joint readings (A_a, B_b, C0, D0), nonzero changes only, sizes with nA, nB <= 6, m in {2,4,5,8}: nor2: even 412352, odd 824704 (exactly 1:2); g3: even 458640, odd 1315280; entry2 flip A: 391584 even, 948368 odd; flip B: 30822 even, 1078456 odd. So at a NOR joint a single flip changes an odd number of readings about two thirds or more of the time; not pairs. (Where every wire travels with its NOT pairs are even by construction: by hand, not run.)

## Failed predictions
- Prediction 2 (g3 "hands on more") failed: g3 hands on least (explained under 0.2). The xor with the previous C bit scrambles the lap count.
- Prediction 4: right in kind (mixed even and odd), but entry2's flip in B is nearly always odd (97 percent); I had not predicted that.
- The 'entry2' only works as a copy with a minus (sC = -sB), not predicted; the prediction "only at special sizes" was right: m = nA or nB.

## Slips
results.json first landed at the repo root (cwd); moved into sims/run1327. D readings use tap (1,1) mod size; D shares A and B with C, so (sC, sD) are not independent beyond that.

## Limits
Taps (0,0) for C and (1,1) for D only; C and D start at zero; one gate read; C, D sizes equal; three joinings only (not an exhaustive family of wirings). The D07 readings are the four chosen wires, not the eight links of a place. The sum-and-difference question is about lap counts of single gates, not bundles.

## What it is and is not
Computed, exhaustive on the sizes named. Not a proof; no Lean (finite check). It answers BOT-331 as worded for these joinings: no event of two is handed on; the only clean carry is a closed ring's entry copying one input's lap count with a minus. The meeting term is not in the lap count at all; it goes into the stream's detail (spread), which is not a function of lap counts.
