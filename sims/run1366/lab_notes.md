# Run 1366: a pointer at each of the 24 places of a four (no chance, whole numbers)

## Searched first
`registry.py find` pointer rotor hops / closed net four: 0 records; `seen.py` rotor pointer, fixed order four: CRY-189 (run 1364, infinite
net of eight steps), CRY-186 (a hop is a split and keep one half), CRY-118 (the four, three sets), CRY-117 (turn of 6), CRY-061, BOT-339, HopAndDay (CRY-123).
No record has a rotor walk on the closed four: new as a test, not a new concept. Textbook, from memory: rotor-router on a digraph with in-degree = out-degree
settles into one Eulerian circuit (Yanovski, Wagner, Bruckstein 2003).
## Tested
Places = the 24 roots with only nodes 1..5 (tower/e8.py), hop = h -> h+a with a meeting h (8 halves, checked equal to (h +- rI +- rJ +- rK)/2 for the three orthogonal root pairs at every place).
Frame: a signed triple (rI,rJ,rK) of roots orthogonal to h at every place, carried by the hop's own mirror s_a (a = target - h), three gauges (a BFS tree from place 0, from place 17, and an antipodal one with F(-h) = -F(h)).
Orders of the 8 halves (by signs of the three axes): a splits one after the other; b halves four apart; c all six 3-digit counters, Gray code; d five random fixed orders (seed 1366); e per-place random orders (4 seeds); a', b' by root index (frame free).
Pointers all start at 0; all 24 start places. Carried-frame walk: the frame goes with the walker, positions read in the frame it carries (cap 20000 steps, starts 0, 5, 11 only).
Lift: each hop applied as the 9-dimensional mirror in a + delta (tower/stack.py), checked to give (h+a) one frame up.
## Predicted before
See predicted.md (saved before the first full run).
## Results (computed unless said)
1. Gauge walks, 54 (gauge, order) cases x 24 starts, plus 4 per-place random seeds x 3 gauges, plus frame-free a', b': every period is exactly 192; lead-in 0 to 87 (gauge walks), 6 to 133 (frame free). No period of 6, 24, 30, 8, 12. 192 = 8 x 24 = also the number of roots in neither four: a match of counts, no mechanism shown, not tried: other nets with in = out = 8.
   Holonomy of the carried frame: per hop, 72 of 192 hops (80 in the antipodal gauge) leave the frame unchanged; the loops from place 0 give a group of order 8: only sign changes of axes (all 8 sign patterns), NO axis permutation, in all three gauges. So the three axes come back unpermuted, with signs flipped (by-hand reading: the three axes are the three orthogonal root pairs of the A1 x A1 x A1 round a root).
   Carried-frame walk: NOT settled: 7 orders x 2 gauges x 3 starts, no period found within 20000 steps (state is bigger: place, 24 pointers, frame). Not tried: longer cap, other starts, reading the pointer in the gauge frame while carrying.
2. Every limit cycle checked (98 cycles) is one circuit of all 192 hops: each of the 24 places visited 8 times, each hop used once (textbook Eulerian-circuit theorem confirmed for all these orders).
3. Sets: a hop never stays in its set (all 192 change set); from every place 4 halves go to each other set (both gauges); so in each period the two directions mod 3 are used exactly 96 and 96; no order gives all steps the same way round (impossible, by hand: a place sends 4 halves each way). Direction repeats at the next step 64 to 120 times of 192 depending on order and start (a pure 0,1,2,0,1,2 would be 192). Not a hand in the sets; whatever order the halves are in decides only the pattern. The closest to the fixed order of thirds BOT-339 is thus NOT found on the sets; the hand found in run 1364 was the 1:2:4 dipole, not here tested.
4. Two walkers (own pointers): in the antipodal gauge they stay opposite for all 24 starts, all orders, and never meet; with a tree gauge they separate at once and first meet (same place or sum a root) at step 2 to 28 (all starts meet); pair period 192 in all cases checked. By hand: the antipodal gauge makes the map h -> -h carry halves to halves with the same sign pattern.
5. Lift (5 (gauge, order) cases, all 24 starts): after one period the walker is back at its root exactly 192 frames up, same for all places and orders (each hop adds one frame: by hand and checked with the 9-dimensional mirror). The composite of the 192 mirrors is a pure translation (M v - v in span delta for every v) in every case; its frame change on the nine node vectors differs from order to order (a translation vector that depends on the order), so it is a pure shift, not the same shift. Not tried: its size and what it is as a lattice vector.
## Slips
Lift test first used the start place as the cycle's first place (it is not): fixed, rerun. First run with carried frame capped at 300000 for 24 starts took too long: cap cut to 20000 and 3 starts.
## Limits
Starts: all pointers alike (put in). Orders by frame signs depend on the gauge (frame = put in, carried by the hop's mirror, one per place); results on periods do not. Carried walk open. One seed for random orders.
## What it is and is not
A finite, chance-free walk on the closed four: always one circuit of 192 hops. A hop = one frame up. Not a derivation of anything; a day of the machine is not shown to be such a pointer.
