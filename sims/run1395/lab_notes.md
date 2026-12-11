# Run 1395: two alike things in half-steps (CRY-238, CRY-240, CRY-257)

On 28 Nov we primary sources. CRY-238: CRY-237: "Charge 2 lives in the web means that atoms must live in the web, because these are composites with a history. And interaction." Not chased by name and not scored: the run lays out what the scaffolding does with two alike things, half-step by half-step.

## Searched first
- `registry.py find two alike pair exclusion`: QUA-102 (old map, open: two like bodies), QUA-103 (parked), CRY-238, CRY-240.
- `registry.py find exchange mirror same place`, `find exchange alike drift keep step`: nothing on two things followed through the run; CRY-232 (three copies alike under labels), CRY-209.
- `seen.py exclusion alike`: MAP lines for CRY-240, CRY-238, QUA-109 (old map: shells). `seen.py exchange half-step`: 0 lines. `seen.py half-step pair meet`: nothing exact.
- Read: run 1386 (two alike: the static table, notes/storeys/two-alike.md), run 1385 (composites), run 1394 (the two half-steps), run 1392, the night's hostile read, the atlas.
- Not found before: a pair followed through the half-steps; the frame gap of two alike things; which exchange mirrors the run itself uses; how a level-one root moves under the run; how many places a name has in a frame set beside the textbook count.

## What is put in
The nine mirrors and the stack with its base; the atlas's names, the copies' numbering, the matter sign; names read at half-step 0, the five first (all as run 1394). New here: the two half-steps are let act on the web's ten-vectors by the same nine mirrors (the tenth node's mirror is NOT in the step: put in). A second way, the tenth node coloured with the four, is only probed.

## Code
`setup_copied.py` is sims/run1394/setup_copied.py unchanged (itself lines 1 to 316 of run 1393). The half-step helpers and the history loop are retyped from run 1394's run.py. The web's ten-vector helpers are tower/stack.py's (C10, mirror, level, frame10, xpart), as runs 1385 and 1386 use them. Names assumed. Exact integers and fractions.

## Tested
1. Pairs through a day: (a) the same root twice; (b) the same name in two copies; (c) the same name at two frames; (d) a thing and its opposite; (e) two members of one copy. The pairing, the frame gap half-step by half-step, the drift a day; the level-one root that carries the sum, followed under the nine.
2. Exchange: the mirror in the difference; whether it is one of the nine; at which half-step of the two-way run it is used; places per name per frame.
3. Meeting table for "alike in all but one label".
4. Passing through each other's places; one-to-one; closest approach.
5. Places (level-one roots) and the stack roots two places share.

## Predicted before the first run
- P1 (by hand). Every half-step keeps the pairing of two stack roots, so no pair ever changes kind: a sum that is not a root at the start is never a root; the cost 1 + pairing of the sum of the two things' E8 parts never changes.
- P2 (by hand). The frame gap of two things that are one root apart is the frame number of their difference followed as a thing; the drift a day is the difference's frames a day. All twelve carriers between copies move in the uncut run (the places' rungs are all different), so no pair "same name, two copies" keeps step; the gap history is the same for all sixteen names of a pair of copies.
- P3. A level-one root moves under the nine as a point: after a day its E8 part is x plus or minus T, and its frame (the cost) is c0 plus or minus d times the pairing of x with T plus 15 d squared after d days. Inside a day the place of twice a root will pass through cheaper places; my guess: for some roots it stands at the place of a single root, and for some at the place of nought.
- P4. The level-one root for r + s is at right angles to both parts when each stands at frame 2 + pairing, and stays so for ever.
- P5. Every stack root whose E8 part moves under the day is the mirror of exactly one half-step of the two-way run, at each frame; a root at rest never. So the exchange of the same name in two copies is done by one mirror of the run exactly once for every frame gap.
- P6. "Alike in all but one label" always pairs to plus one (the difference is a root). The five's pair (a member and its weak partner in the paired copy): my guess pairing nought.
- P7. A thing and its opposite set n frames apart, n the frame the thing has when it stands as its own opposite, exchange places at that odd half-step.
- P8. The same name in two copies: on one round for a minority of pairs (unsure).
- P9. Two places a root apart share 126 stack roots; at square four 84; at square six 74.
- P10. With the tenth mirror in the four's half, stack roots leave level nought and do not come back within a few half-steps.

## Results (computed, exact; run.py, results.json; the note is notes/nuts/two-alike-in-half-steps.md)
1. The pairing of two things is kept by both halves (all 57600 ordered pairs), so a pair never changes kind. For two things one root apart the frame gap is the frame of their difference followed as a thing (13440 pairs, 61 half-steps). Same name in two copies: one gap history for all sixteen names of a pair of copies; drift a day -3, -1, -2, 2, 1, -1 for copies (1,2), (1,3), (1,4), (2,3), (2,4), (3,4); never in step. Over all 256 cuts the carriers between copies, colour's six, the weak pair and node 5's root move in every cut. A thing and its opposite: frames add to a constant (all 240, 601 half-steps). The straight is kept by all nine mirrors. Inside a copy: 6 of 120 pairs keep step over the day (4 at pairing one, their difference a slab 5 root at rest; 2 at right angles). No two of the 240 have one frame history. 1568 ordered pairs one root apart have a difference at rest.
2. Level one: the nine keep the level; a level-one root moves as a point; after a day its E8 part is x + T; cost at day d is c0 + d <x,T> + 15 d^2 (checked d = -2..2 on the examples); its pairing with the carried tenth root is kept; its two parts at frame 2 + pairing stay at right angles to it (241 half-steps). The tenth root is carried through the places of twelve single roots (half-steps 1 to 12), then on. Twice a root: least cost 0 to 3 in the two-way window; 14 of 240 come to a single root's place; none to nought's. With the tenth mirror in the four's half the 240 leave level nought at once and the largest level grows (2 until half-step 15, 92 at 60).
3. Exchange: the mirror in a carrier at gap nought swaps the two copies' sixteen names, keeps the other two copies root by root, keeps 126, turns over 2, moves 112, keeps every charge. One of the nine for (1,2) node 7, (2,3) node 8, (3,4 a frame on) closing. Every stack root with a moving E8 part, at each of the gaps -3..3, is the single mirror of exactly one half-step of the two-way run (1484 of 1484); a root at rest never (196 of 196). The half-step moves by minus sixty over the frames a day per frame of gap (212 roots).
4. Places per name per frame: one root for each (name, colour, copy, side): 64 and 64.
5. Meetings: alike in all but one label (colour, copy, weak label, the node 5 label) always pairs to plus one; pairing one iff the difference is a root; a meeting iff one root away from the other's opposite. A member and what the five makes of it: 32 at right angles, 32 meet (sum a triplet root).
6. Each half is one-to-one (1680 images of 1680). After every odd count of half-steps the map from the start is its own inverse: a pairing-off of the stack. A thing and its opposite set n frames on have exchanged places at the thing's odd half-step (212 of 212). Same name in two copies on one track: 4 of 96 pairs.
7. Two places share exactly the stack roots at right angles to their difference: 126 at square two, 84 at four, 74 at six, 126 at twice a root.

## Predictions
Held: P1, P2, P4, P5, P7, P8 (4 of 96), P9, P10 (grows; slowly at first). P3 held in its formula (the sign is plus T) and for single roots' places (14 of 240); FAILED for nought: twice a root never stands at the place of nought. P6 held for one label; the guess for the five's pair FAILED in half: 32 of the 64 members meet what the five makes of them.

## Slips
- Four executions of the one script. The first crashed in section 4 (two of my example things, the neutrino and the first-colour up quark of copy 1, are at rest in the uncut run and have no exchange with their opposite). The second was complete. The third appended section 6 (a json key of mine was a tuple: fixed, no number changed). The fourth appended the straight-line check of the exchange steps.
- A guess by hand between executions was wrong: that twice a root stands at a single root's place only where the thing stands as the opposite of the root the tenth root is carried to. It also happens later (half-steps 21 to 24, 31, 32), where the tenth root has been carried to a place of square 6 or 10. I had the arithmetic of the squares wrong.
- A line of dead code in the first draft (a check that was never evaluated) was taken out before the first execution.

## Limits
The uncut run only, five first, names read at half-step 0 (the 256 cuts only for whether the labels' carriers move). Level one only; levels two and three (where twice a root also sits) not followed. The tenth mirror in the step: a probe of sixty half-steps, nothing by name. Mirror copies not tabled separately. Three alike not tried. No sign is computed: the scaffolding as built has roots and mirrors, nothing that takes a sign. Not an exclusion rule and not claimed as one.
