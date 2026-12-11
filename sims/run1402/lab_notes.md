# Run 1402: the stack (E9), drawn by shape

28 Nov 2026. Part of the atlas of the stack and the web. One round, exact (whole numbers), from the clean crystal's calculator only (`tower/e8.py`, `tower/stack.py`, `tower/standard_model.py` for the names of `notes/ATLAS.md`). No Lean. Nothing here is a result on the map; it is a drawing of what is there.

## Searched first

`registry.py find` and `seen.py` with "stack frame affine", "stack ninth node", "closing node shift lines", "affine imaginary root null"; then the new map's records alone (crystal.jsonl) for "stack", "nine-node", "closing node", "E9". Found on the new map: CRY-034 (E9 is one E8 for every whole number along one direction of length nought; 240 a frame; the closing mirror's frame moves 1, 56, 126, 56, 1), CRY-049 (two mirrors a frame apart are a shift), CRY-053 (thirty nine-turns are a pure shift by a vector of square 30; frame moves from minus 6 to 6), CRY-185 (a moved frame), CRY-235 (a lead: "the parallel lines are the only lines the stack has"), CRY-250 (the fourth copy as sums of three), CRY-252 (a nine-turn holds one hop). Not found: a table of the stack as a net (steps between things), the stack restricted to storeys, sums of two and three by frame, the tilts table. So parts 1, 3 and 4 will mostly redraw what the records have; 2, 5 and 6 are new drawing.

## What is put in

E8 and the tower's node order; the closing node as ninth, hanging on node 8; a thing of the stack is a nine-vector of square 2 (a root of E8 and a whole frame number) or a whole multiple, not nought, of the one direction of length nought (a pure frame step); the frame number is the closing node's coefficient; "meets" means pairs to minus one; the order of the nine mirrors in a turn is the tower's numbering, 1 to 8 then the closing node (one of 256, left loose); the names are those of `notes/ATLAS.md` as coded in `tower/standard_model.py`.

## Tested and why

What is there, in six parts: things, neighbours, lines, moves, sub-stacks, composites.

## Predictions (written before the first run)

1. 240 things at every frame, alike in names and in every pairing. The form on the difference of two things takes only 0, 2, 4, 6, 8, with counts 1, 56, 126, 56, 1 from one thing to any frame, whatever the gap: the form does not see the frame gap.
2. 56 neighbours at every frame. By the form alone the net is one piece and any two things are at most 3 steps apart (3 only for a root and its opposite), at any frames. By the nine mirrors as steps, far is far: I guess the least number of mirror steps to go one frame on along one's own line is between 5 and 15, and grows in a straight line with the gap.
3. Lines: the only endless rows are along the frame step (the same root at every frame). A tilted row is three long at most: a thing, a pure frame step, the opposite thing. No fractional tilt among things.
4. Each of the nine mirrors leaves 126 things a frame where they are; the eight keep every frame number; the closing mirror moves 114 a frame to another frame (1, 56, 56, 1). Every whole vector of E8 gives a shift; a shift keeps every name and every line; a root's shift leaves 126 a frame, the day's 28. The nine-turn leaves no thing where it is; its action on names has cycles of lengths dividing 30 (I do not know the counts).
5. Storeys below the roof: none of their things changes frame under any single one of the nine mirrors. Under its own mirrors the χ alone (E1) moves only in steps of two frames, so its stack is two pieces (even and odd); storey 2 four pieces, storey 3 three, storeys 4 to 8 one piece each. One copy of the sixteen is not closed under its own mirrors or under sums.
6. Two things add to a thing exactly when they meet; the sum sits at the sum of the two frame numbers. The frame number adds in every sum. The number of ways to make a thing from two things further back grows in a straight line with the frame number.

## Results (one round; exact; `results.json`)

1. Held. 240 a frame, the same eleven kinds; below frame nought all nine numbers are nought or less, above it nought or more; frame nought splits 120 and 120; the sum of the nine numbers grows by 30 a frame. Eight nodes sit at frame nought, the closing node at frame one (it is the carrier from the third copy onto the fourth). The form on a difference: 0, 2, 4, 6, 8 with counts 1, 56, 126, 56, 1 at every gap.
2. Held for the form's net: 56 neighbours a frame; one piece; steps 1 (pairing −1), 2 (pairings 0, 1, and the same root at another frame), 3 (opposites). FAILED for the mirror net's number: one frame on along one's own row costs 29 mirror steps (238 roots) or 31 (the top root and its opposite), not 5 to 15. From node 1 at frame nought, frame gap n of 2 or more: least 29(n − 1), most 28 + 29n steps. Balls grow by 16 to 17 a step.
3. Held. Three in a row: only the same root at three frames, or thing, frame step, opposite thing; a tilted row stops at three. Shifts by vectors of square 2, 4, 6, 8: frame moves and the tilts read from them 1/2, 2/3, 1, 3/2, 2, 3 (a reading put in).
4. Held. Each mirror leaves 126 a frame and swaps 114; the closing mirror's frame changes 1, 56, 126, 56, 1. Shifts: every whole vector of E8, no other (determinant 1). The nine-turn: no thing and no name kept; rings of names 2, 3, 3, six of 5, two of 6, four of 10, six of 15, two of 30; drift rates 0, ±1/30, ±1/15, ±1/10, ±2/15, ±1/6, ±1/5 frames a turn; order 30 on names; the day's vector (−7, −9, −12, −15, −10, −6, −3, −1), square 30, 28 a frame stay.
5. Held: pieces 2, 4, 3, 1, 1, 1, 1, 1 for storeys 1 to 8; no thing below the roof changes frame under a single mirror. WRONG AS SAID: a copy of the sixteen is closed under sums, emptily (no two members meet); it is not closed under its own mirrors (they drag in 72). New: the 112 outside the copies are closed; the three copies drag in all 240.
6. Held. 13,440 ordered pairs a pair of frames add to a thing, 240 to a pure frame step; frames add. Triples: 1,260,720 ordered add to a thing, 756 unordered ways for one given thing without opposites or repeats; 60 of them one from each of three copies for a member of the fourth's mirror (agrees with CRY-250). Ways from two further back: least 29(n − 1), most 28 + 29n at frame n: 29 more a frame.

## Slips

- The first run searched the mirror net 70 steps deep and reached only gaps −1 to 1 whole. Raised to 220 and rerun once; a line was added recording which roots need 31 steps. Nothing else changed.

## Limits

- One round, no second read, no Lean. The turn and the day are for one order of the nine mirrors (the tower's numbering). The mirror-net table by gap is from node 1 only. Each pure frame step is counted once (textbook counts eight). The kinds rest on the labelling in `tower/standard_model.py`, not rechecked. That the least and most ways equal the least and most mirror steps was seen, not looked into.
- Standing: computed. A drawing; nothing adopted, nothing proven, no name hunted, no comparison with measurements.
