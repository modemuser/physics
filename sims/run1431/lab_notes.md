# Run 1431: what the machine's moves on eight signed wires generate, against E8's symmetries

Part of the eight-wires exploration of 28 Nov (the integrator's guess, not ours, not adopted).

## Searched first
As run 1430. In addition, read TopDown/Rule/TickAsRounds and TopDown/Rule/TickAsGraph: the map's scattering rule at a place of eight links is already in Lean as `scatter8` = 2·(sum) − 8·(own) (eight times the rule), and `nor_is_single_flips` shows it is the three rounds, a minus on each of the seven difference wires, the three rounds again. `mirror8` is the NAND's rule. Nothing on the map reads either as a reflection of E8 (`registry.py find scattering reflection root E8`: MAT-127, MAT-130 are reflections on the diagram's nodes, a different thing).

## Tested
The 240 roots in the wire coordinates of run 1430; the eight wires are taken to be the eight links of a place (TopDown/Rule/TickAsRounds.Link, three signs), which is PUT IN. Moves: swap two wires; a NOT on one wire (minus sign, TopDown/Bridge/SignedCounts.sc_flip); NOTs on two wires; one, two and three rounds of events of two (TickAsRounds.round1, round2, round3) with the root of the doubling; the map's scattering rule on eight links and on each four; the NAND's mirror rule. For each: does it carry the 240 onto the 240. Orders of generated groups exactly (Schreier and Sims on the 240 roots, sympy). The same question for other numbers of links.

## Predicted before (written before the first run)
The integrator's: wire swaps and even NOTs give the Weyl group of D8 (order 5160960); E8's is 135 times larger and needs one more move, the reflection in (1/2, ..., 1/2); "is the 8 by 8 matrix of three nested events of two a symmetry of the E8 root set, or of the set scaled, or does it map E8 to another copy".
Mine:
- Q1. Swaps and NOTs on two wires: order 5160960.
- Q2. A NOT on ONE wire is not a symmetry: it keeps the 112 and sends all 128 sign patterns off the roots (to the other half). This goes against the guess as worded ("flip a wire (a NOT)").
- Q3. The map's scattering rule on eight links, scatter8/8 = (sum)/4 − (own), carries the 240 onto the 240: it is minus the reflection in (1/2, ..., 1/2). The NAND's mirror rule mirror8/8 is the reflection in the sign pattern (1/2)·par, which has four minus signs and so is a root.
- Q4. Swaps, NOTs on two wires and the scattering rule generate the whole Weyl group of E8, order 696729600.
- Q5. One round over root two: no root goes to a root. Two rounds over two (any two of the three): a symmetry of the 240, outside D8's group, and with swaps and pair NOTs gives all of E8's group. Three rounds over root eight: no root goes to a root; root two times the image is 16 vectors of one entry ±2 and 224 vectors of four entries ±1 on the 14 words of weight four of the Hamming code of length eight; the 112 pairs go to 112 of the 224, the 128 sign patterns to the 16 and the other 112.
- Q6. Scattering on both fours at once is a symmetry; on one four alone it is not. No guess for the order with wire swaps.
- Q7. For n links, wire swaps with NOTs in pairs and the rule (2/n)·(sum) − (own): the product of a pair reflection and the rule has trace n − 2 + ... such that it can have finite order only when n divides 8. At 4: order 384 with pair NOTs, 1152 with single NOTs. At 8 with a single NOT allowed: an element of infinite order (a rational trace that is not whole). At 16: infinite.
- Q8. No guess: the order from wire swaps and the scattering rule alone (no NOT).

## Results
All computed, exact (Fractions; group orders by Schreier and Sims on the 240 roots, sympy), one round (`run.py`, `results.json`, `out.txt`).
- Q1 holds: 5160960.
- Q2 holds: a NOT on one wire keeps the 112 pairs and none of the 128 sign patterns.
- Q3 holds: scatter8/8 carries the 240 onto the 240 and equals minus the reflection in (1/2, ..., 1/2); it sends 56 pairs to pairs and 56 to patterns. mirror8/8 is the reflection in (1/2)·par, a root. (Now Lean: Mixed/Bridge/EightWires.scatter_keeps, mirror_keeps.)
- Q4 holds: swaps, NOTs on two wires and the scattering rule: 696729600, the whole group. The same with the mirror rule in place of the scattering rule.
- Q5 holds. One round: every root has a nonzero image with entries (fraction)/root two, so no root goes to a root. Two rounds over two: all 240 kept for each choice of two; 64 of the 112 pairs go to patterns; with swaps and pair NOTs 696729600. Three rounds over root eight: root two times the image is 16 vectors with one entry ±2 (from 16 of the patterns) and 224 with four entries ±1 on 14 sets of four, which with the empty and the full set are 16 words closed under sum (the Hamming code of length eight); the 112 pairs give 112 of them, the other 112 patterns the rest. scatter8/8 = (three rounds)(NOT on the seven difference wires)(three rounds)/8, and the reflection itself = (three rounds)(NOT on the sum wire alone)(three rounds)/8.
- Q6 holds: one four alone keeps only 112; both fours keep 240. Orders: swaps and both fours 2903040; with pair NOTs 696729600.
- Q7 holds. The trace of (pair reflection)(rule on n links) is 4 - n - 8/n: whole only for n = 2, 4, 8 among 2..16. With a single NOT in place of the pair reflection the trace is 4 - n - 4/n: whole only at n = 2, 4. Orders: n = 2: 4 (pair NOTs), 8 (single); n = 4: 384 and 1152; n = 8 with pair NOTs 696729600; n = 8 with a single NOT, and n = 3, 5, 6, 16 with pair NOTs: the set of vectors reached passed 5000 and the search was stopped (consistent with no end; that there is no end follows by hand from the trace, see the notes). The product (NOT on wire 1)(reflection) at n = 8 has trace 9/2.
- Q8 (no guess): swaps and the scattering rule with no NOT: 80640 = 2 × 8!. Swaps, scattering rule and mirror rule, no NOT: 2903040. Swaps, scattering rule, both fours, no NOT: 2903040.
- Not predicted: swaps and two rounds, with NO NOT at all, already give 696729600 (the rounds carry their own minus signs). The three two-round moves alone: a group of 4.

## Slips
- The script holds a dead loop of 2000 matrix powers (its result is not used); it cost time only.
- The key `Q5_three_rounds_images_that_are_rational_roots` is set by hand to 0 in the script (the reason is in the comment beside it), not computed.
- The two trace formulas (4 - n - 8/n and 4 - n - 4/n) were worked out by hand after the run and agree with every row of the table (n = 2..16); in the first draft of these notes the second was written wrongly.

## Limits
- "No end" for n = 3, 5, 6, 16 and for a single NOT at 8 is by hand (a product of two of the moves whose trace is a fraction that is not whole cannot have finite order), with the stopped searches as a check only.
- The wires are taken to be the links of a place; the group orders are facts about eight coordinates whatever they are called.
- Group orders are not in Lean.

## What it is and is not
It is an exact tie between two things already on the map: the scattering rule at a place of eight links (Lean, TopDown/Rule/TickAsRounds) and the tower's E8 (Lean, Physics/E8/Storeys): the rule is, up to a sign on everything, one of E8's reflections, the one kind the wirings and NOTs do not give. It is not a derivation of E8 from the rule: the 240 were put in as the set to keep, and the finding that the moves close on a finite set only when the number of links divides eight uses "closing on a finite set" as a requirement nobody has adopted.

