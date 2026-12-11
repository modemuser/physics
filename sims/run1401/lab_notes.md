# Run 1401: a doubling layer of plain NORs, in signed counts (does the map's own growing wiring do an event of two?)

Exploration towards BOT-131, a companion of run 1400. One round, whole numbers, every pattern counted, no random numbers, no seeds.

## Searched first
As run 1400 (see there). For this run also: BOT-122 (a plain doubling of NORs from one NOR has no distinctions), BOT-123 and BOT-294 to BOT-296 (the growing graph's share (3 − √5)/2; from one NOR on (0,0) the wirings a1, a2, a4 are a square wave; run 1304 already has the slope −1.236 of q → (1 − q)² by hand), run 1277's lab notes (the wirings a1, a2 and the corrected a4: gate j of the new layer reads parent j>>1 and a second gate of the old layer). Not found: the layer's signed count written exactly for every pattern.

## Tested
Layer of N wires on a ring, pattern s (nought +1, one −1), signed count T. New layer of 2N plain NORs, gate j = NOR(old[j>>1], old[g(j)]):
- a1: g(j) = (j>>1) + 1 mod N;
- a2: g(j) = (j>>1) − 1 for j even, (j>>1) + 1 for j odd, mod N;
- a4 (run 1277's corrected one): g(j) = 3 (j>>1) + 1 mod N, N a power of two.
Every pattern of N = 2 to 12 wires (a4: N = 2, 4, 8, 16).

## Predicted before (written and saved before the run)
By hand from run 1400's sign of a NOR, (1 − s_x − s_y − s_x s_y)/2, and the fact that in each wiring every old wire is read twice as first and twice as second input:
1. T' = N − 2T − C exactly, for every pattern, with C the meeting count of the old layer with itself along the wiring: C = Σ_i s_i s_(i+1) for a1 and a2, C = Σ_i s_i s_(3i+1) for a4. So a doubling layer of plain NORs is: a constant, minus TWICE the count, minus a meeting count. It is not an event of two: no difference of two bundles appears, and the constant N means nothing (a balanced layer) is not kept.
2. From a balanced layer (T = 0), T' = N − C > 0 for every balanced pattern on the ring (a balanced pattern has at least two places where neighbours differ, so C ≤ N − 4 for a1, a2): a NOR layer never hands on nothing as nothing. For a4 I expect the same but have not done it by hand (i → 3i+1 has a fixed point only if 2i + 1 = 0 mod N, never for even N, so C ≤ N; equality would need s constant on the orbits of i → 3i + 1; whether a balanced pattern can do that I do not know: this is the uncertain prediction).
3. In means, unlinked (C/N = m²): m' = (1 − 2m − m²)/2, fixed at m = √5 − 2 (share of ones (3 − √5)/2), slope −(1 + m) = 1 − √5 = −1.236 there: not new (run 1304), stated for completeness.

## Results (computed, `run.py`, under a minute, results.json)
- Prediction 1 holds: T' = N − 2T − C for every pattern: a1 and a2, N = 2 to 12 (8188 patterns each); a4, N = 2, 4, 8, 16 (65812 patterns). In each wiring every old wire is read twice as first and twice as second input (checked).
- From a balanced layer: a1, a2: the new count is at least 4 for all 1274 balanced patterns; no balanced layer is handed on balanced. a4: 6 of 12948 balanced patterns ARE handed on balanced (see failed predictions).
- Prediction 3: by hand only, not new.

## Failed predictions
- Prediction 2 for a4 (the one I marked uncertain) failed: 6 balanced patterns are handed on balanced. By hand afterwards, not separately counted: i → 3i + 1 mod N has two orbits of N/2 places for N = 4, 8 (0→1→0, 2→3→2; 0→1→4→5→0, 2→7→6→3→2), so the pattern that is +1 on one orbit and −1 on the other is balanced with C = N; two such patterns a size would give 6 over N = 4, 8, 16. For a1, a2 it holds as predicted.

## Slips
None found.

## Limits
One layer only, rings up to 12 (a4 to 16), three wirings. Nothing about many layers (BOT-123, BOT-296 are that).

## What it is and is not
It is: an exact count showing that a doubling layer of plain NORs, the map's own growing wirings, does NOT do an event of two on signed counts: it gives a constant, minus twice the count, minus a meeting count, and (a1, a2) never keeps nothing as nothing. So the tie "one event of two = one doubling" found in run 1400 holds for a layer of copies and NOTs, not for these wirings. By hand, one line: in a net where every wire of a layer comes through the same number of NOTs, every wire carries the same sign of its source, so only sums can be made; a difference needs two paths whose numbers of NOTs differ by an odd number (a wire passed beside a wire flipped: the floor's gate that passes its inputs, the gate of three, or an odd ring). It is not: a statement that NOR nets cannot do the event (a NOR fed one wire twice is the NOT used in run 1400).
