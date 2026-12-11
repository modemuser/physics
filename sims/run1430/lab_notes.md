# Run 1430: E8's roots in eight "wire" coordinates, and the tower's counts read there

Part of the eight-wires exploration of 28 Nov (the integrator's guess, not ours, not adopted).
Notes for decision: `notes/nuts/eight-wires-2026-11-28.md`.

## Searched first
- `registry.py find 112 128`: BOT-228, BOT-229, BOT-240 (the hub's 240 = 128 + 112, leads; "a map of the 112 onto plus-or-minus e_i plus-or-minus e_j and of the 128 onto the even half-spin signs that the box respects" listed as NOT tried).
- `registry.py find Hadamard Weyl D8`: nothing. `seen.py so16 spinor half-spin`: nothing. `seen.py eight wires pairs`: BOT-311 (pair grid), BOT-229, BOT-238, WAL-192.
- `registry.py find scattering reflection root E8`: MAT-127, MAT-128, MAT-130 (reflection nets on the diagram), nothing that reads the map's scattering rule as a reflection of E8.
- Read: BOT-224 to BOT-240, BOT-261, MAT-046, MAT-130, MAT-135, MAT-145 to MAT-150, BOT-153, BOT-310, BOT-311, BOT-318, BOT-059, COS-048; Lean headers Physics/E8/Storeys, Physics/E8/RootsAsPieces, TopDown/Bridge/SignedCounts, TopDown/Bridge/LayerParity, TopDown/Rule/TickAsRounds, TopDown/Rule/TickAsGraph.
- So: the wire coordinates are not on the map. The tower's E8 is on the map only in simple-root coordinates (Mathlib's Cartan matrix, Bourbaki order, certified list P8).

## Tested
1. A change of coordinates from the certified roots (P8 of Physics/E8/Storeys, read from the Lean file) to eight wire coordinates, with Bourbaki's simple roots: a1 = (1,-1,-1,-1,-1,-1,-1,1)/2, a2 = e1+e2, a3 = e2-e1, a4 = e3-e2, ..., a8 = e7-e6. Exact integers (coordinates doubled).
2. Which nodes each wire direction is made of (the inverse map, exact fractions).
3. The tower's counts in wire coordinates: slabs, the grading by the top root, the four 16s and three 27s (MAT-145, MAT-146), frames of eight orthogonal roots and pairings of eight wires (MAT-135), copies of the wire frame inside E8.

## Predicted before (written before the first run)
The integrator's: the 240 are 112 signed pairs and 128 even sign patterns; "do the slabs' counts have a reading as pairs and patterns that involve wire n for the first time".
Mine:
- P1. The Gram matrix of the eight wire vectors is the Cartan matrix; all 240 certified roots land on the 112 + 128, one to one. (Textbook; expected to hold.)
- P2. A root is of the 128 kind exactly when its coefficient on node 1 is odd. By node-1 coefficient the 240 split 14, 64, 84, 64, 14 (coefficients -2 .. 2). The 112 are the roots of nodes 2 to 8 (a D7, 84) and the 28 with node-1 coefficient 2 or -2.
- P3. Wires 1 and 2 are made of nodes 2 and 3 alone; wire k (3 to 7) adds node k+1; wire 8 needs node 1 and every other node. The top root is e7 + e8.
- P4. Slabs (2, 2, 4, 12, 20, 32, 54, 114) split into (pair kind, sign-pattern kind) as (0,2), (2,0), (2,2), (8,4), (8,12), (20,12), (22,32), (50,64). So NO reading "wire n for the first time": node 1 (storey 1) already involves all eight wires. The pairs that involve wire n for the first time number 4(n-1) = 0, 4, 8, 12, 16, 20, 24, 28, which is not the slab list.
- P5. By the top root: 1, 56, 126, 56, 1 with the 56 = 24 pairs + 32 sign patterns, the 126 = 62 pairs + 64 sign patterns.
- P6. Each of the four 16s (MAT-146) and each 27 (MAT-145): mixed kinds; my guess 8 + 8 for the 16s; no guess for the 27s.
- P7. Frames of eight mutually orthogonal root lines: 2025 in all; exactly 105 use pair roots only, one for each pairing of the eight wires into four (the piano's "eight slots paired into four"). The rest: no guess for the split between mixed and all-sign-pattern frames.
- P8. The wire frame itself is one of 135 (norm-4 vectors of the lattice, 2160, in classes of 16).
- P9. The 256 chords of the box read as sign patterns (a chord's slots carry the minus signs): the even chords are E8's 128; the odd chords are the other half and are not roots. The box's 112 (even chords less the 16 kernel chords) are then sign patterns, not signed pairs.

## Results
All computed, exact integers and fractions, one round (`run.py`, `results.json`). The root list is the certified P8 of Physics/E8/Storeys, read from the Lean file; an own generator gives the same 240.
- P1 holds. The table of inner products of the eight wire vectors is the Cartan matrix; the 240 land one to one on exactly the 112 signed pairs and the 128 even sign patterns. (Textbook; now also Lean: Mixed/Bridge/EightWires.gram, kinds, kinds_card, all_pairs_hit, all_patterns_hit.)
- P2 holds. Sign pattern exactly when the node-1 coefficient is odd; by that coefficient 14, 64, 84, 64, 14; the pair kind sits at -2, 0, 2 (14 + 84 + 14).
- P3 holds. e1 = (a2 - a3)/2, e2 = (a2 + a3)/2, e_k = e_(k-1) + a_(k+1) for k = 3..7; e8 = 2 a1 + (5/2) a2 + (7/2) a3 + 5 a4 + 4 a5 + 3 a6 + 2 a7 + a8. Wires 1 to 7 use nodes 2 to 8 only; wire 8 alone needs node 1, and needs every node. The top root is e7 + e8.
- P4 FAILED in two slabs and in its conclusion. Slabs split (pair, pattern): (0,2), (2,0), (2,2), (8,4), (12,8), (16,16), (22,32), (50,64). I had (8,12) and (20,12) for slabs 5 and 6: I took nodes 2 to 5 for a chain (20 roots); they are a star (24 roots). And there IS a reading by wires, with the storey one ahead of the wire: storey n holds 2(n-1)(n-2) pairs (all signed pairs of the first n-1 wires) and 2^(n-1) sign patterns for n = 3..6, so slab n = 4(n-2) new pairs (those that use wire n-1 for the first time) + 2^(n-2) new patterns for n = 4, 5, 6: 12 = 8 + 4, 20 = 12 + 8, 32 = 16 + 16. It breaks at the top: slab 7 = 20 + 32 + 2 (the 2 are ±(e8 - e7), the seventh storey's top root, node-1 coefficient ±2: the first pair that uses wire 8), slab 8 = 24 + 64 + 26 (the 26 are the other pairs that use wire 8). Cumulative patterns: 2, 2, 4, 8, 16, 32, 64, 128. Textbook underneath (storey n holds the D of n-1 wires and its half-spin patterns); the count in the tower's order is computed here.
- P5 holds: 1, 56 (24 + 32), 126 (62 + 64), 56, 1.
- P6: each of the four 16s is 8 pairs + 8 patterns (guess held); each of the three 27s is 11 pairs + 16 patterns.
- P7 holds: 2025 frames of eight orthogonal root lines; 105 of pair roots only, one for each pairing of the eight wires into four; 1680 with four pair roots and four patterns; 240 of patterns only.
- P8 holds: 2160 norm-4 vectors in 135 classes of 16: the wire frame is one of 135.
- P9 holds: read plainly (a chord's slots carry the minus signs) the 128 even chords are E8's sign-pattern roots, the 16 kernel chords (slot k = slot k+4) among them; the odd chords are not roots. With the sign convention of one slot turned round the odd chords are the roots instead.

## Slips
- P4 as above (a star taken for a chain).
- In the first draft of these notes I wrote that frames number 135; that is the count of wire frames (P8), not of frames of roots (2025). Corrected before the run.

## Limits
- Counts of E8 alone, in one choice of wire coordinates among 135 and one order of nodes (the tower's, put in).
- "Storey n is n-1 wires" holds for storeys 3 to 6 only.

## What it is and is not
It is a dictionary: the tower's certified roots written as signed pairs and sign patterns of eight wires, with the tower's own counts re-read there. It is not a derivation of anything from gates, and no count here shows a gate at work.

