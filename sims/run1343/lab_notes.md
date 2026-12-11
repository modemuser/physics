# Run 1343: the two fours inside E8 (BOT-103, BOT-396)

## Searched first
registry find / seen.py (two fours E8; octonion quaternion; Hurwitz D4; Kirmse integral octonions): see the hand-back notes/box-wave-2026-11-28/two-fours-in-e8.json, "searched". Related on the map: MAT-046, BOT-333 (EightWires), BOT-103, BOT-396, BOT-369, batch-read-l.

## Tested
(1) split of the 240 (map's wire coordinates, EightWires.Bl) by the two fours (wires 0..3 | 4..7; the first sign of a link, as in EightWires.four); is each 24 the root system D4, and Hurwitz units after u -> u(1+i).
(2) frames of 8 mutually orthogonal roots (the units); octonion tables (Fano plane read off the frame's supports, 128 sign tables); closure of the 240 (scaled to norm 1) under the product; a non-closed frame; whether a closed frame has the two fours as the Cayley-Dickson halves.
(3) the storeys E_n (first n Bourbaki nodes): roots within first four, second four, across.
(4) BOT-396: of the 4096 sign patterns for L_1, L_2, L_3, which keep the 240 (L_a as signed permutations of the wires; (1+L_a)(1+L_b)/2), by class of commutation. L_1 is the round that flips the first sign = joins wire i with wire i+4 = the two fours.

## Predicted before (saved before the first real run)
1. 24 + 24 + 192 (pairs: 24+24 within a four, 64 across; all 128 halves across). Each 24 is D4 and is the Hurwitz units after u(1+i).
2. Closed octonion frames exist (u(1+i)-type rotation of the pairs frame, rational with ratio 1/sqrt 2; not a signed permutation of the wires: wire coordinates give norm 2 and the product cannot close with rational entries). Some frame with the same 16+224 shape is not closed.
3. First root across the two fours at E3 or E4 (lead's prediction). My own doubt: node 1 is a half pattern (all eight wires), so it may be at E1.
4. Nothing in the E8-keeping test forces the three turns to anticommute.

## Results (results.json; run.py, one round)
1. Split of the 240 in the map's wire frame (EightWires.Bl; orbit of Bl equals the 112+128 list, checked): 24 within the first four, 24 within the second, 192 across (64 signed pairs + all 128 sign patterns). Prediction held. Each 24 is closed under its reflections, rank 4, all (+-1,+-1,0,0): D4. Hurwitz: the 24 Hurwitz units (8 of +-1,+-i,+-j,+-k; 16 of (+-1+-i+-j+-k)/2) times (1+i) on the right are exactly the 24 D4 roots (e.g. ½(1+i+j+k)(1+i) = i+j); same set for the second four.
2. Octonions: 2025 frames of 8 mutually orthogonal root pairs; each frame in the coordinates c_i = (w.u_i)/2 (w real wire coordinates, u_i the frame's roots) has the 240 as 16 (+-e_i) and 224 (four entries +-1/2 on 14 supports, all 16 signs): the rational similarity of ratio 1/sqrt 2 (R R^T = 1/2). No signed permutation of the wire coordinates can close under the product (roots have norm 2, norm-1 product needs the 1/sqrt 2). For a fixed octonion table 7 of the 30 Hamming-code supports close and 23 do not; the NAIVE one (supports = 0 + a line of the table's Fano plane, and the complements) is among the 23 that do NOT close (this is the Kirmse-type frame; attribution to Kirmse is the lead's textbook statement, not checked against his paper). All 30 Fano planes give 7 of 30. Every one of the 2025 frames has a relabelling that closes (checked all 2025 by exact integers). The nine frames that respect the two fours (units 4+4 inside the two fours: 3 pairings x 3 pairings) each have 2016 closed relabellings whose first four is {1, i, j, k} (a quaternion subalgebra) and second four the complement. Natural frame (units -(e0+e1), -e0+e1, -(e2+e3), -e2+e3 | -(e4+e5), -e4+e5, -(e6+e7), -e6+e7; labels 0..5, then 7, 6; table T0 signing (1,1,1,1,-1,-1,-1)): all 57600 products of the 240 checked with exact fractions: 0 failures; the 24 roots of the first four map to the 8 units +-1,+-i,+-j,+-k and 16 half-sums of the quaternion subalgebra: Hurwitz.
3. Storeys (first n Bourbaki nodes; first / second / across; total): E1 0/0/2; E2 2/0/2; E3 4/0/4; E4 12/0/8; E5 24/0/16; E6 24/0/48; E7 24/6/96; E8 24/24/192. Node 1 is a half pattern (all eight wires), nodes 2 to 5 sit in wires 0 to 3, node 6 on wires 3,4 (across), nodes 7, 8 in the second four.
4. Rounds: L1 (the round of the first sign) joins wire i with wire i+4 and has entries only between the fours; L2, L3 stay inside each four. All 4096 patterns: every L_a keeps the 240 (signed permutations, 16 of 16 each). The products (1+L_a)(1+L_b)/2 keep the 240 for all three pairs in: all-commute 64 of 128, all-anticommute 64 of 128, one-anti-two-commute 192 of 384, two-anti-one-commute 192 of 384, and in none of the classes with a pair that neither commutes nor anticommutes (cnn 0 of 1536, ann 0 of 1536). So keeping E8 rules out "neither" pairs and nothing else: the commuting class survives. The Lean pattern keeps.

## Slips
First closure search read the code off the frame's own lines (the naive frame) and found 0 closed: that was the Kirmse-type frame, not a bug in the product. Prediction 3 (first across root at E3 or E4) failed as worded: it is at E1 in this frame.

## Limits
Frame-dependent: "across" is relative to the wire coordinates (the map's orientation of Bourbaki's frame). The closure counts use one table (plane 0); other planes give 7 of 30 each (checked 3 signings each). Lean covers the split and the storey counts only.

## What it is and is not
Computed exact counts and exact-fraction closure; textbook: E8 roots as the integral octonions, D4 = Hurwitz units times (1+i). Not derived from bits and ticks; nothing here forces anticommutation.
