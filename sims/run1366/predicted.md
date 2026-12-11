# Predicted before (saved before the first real run), run 1366

Setting: the four of the roof, 24 places, 8 halves each (hop targets h+a), one pointer a place, no chance.
P1. Every order and every start gives a finite lead-in and a limit cycle of period EXACTLY 192 (textbook: rotor
    walks on a strongly connected digraph with in-degree = out-degree settle into one Eulerian circuit; in = out = 8 here).
    So no period of 6, 24, 30, 8 or 12 appears; 192 = 8 x 24 = the 192 roots in neither four: a match of counts only.
    Lead-in: below a few thousand steps. This holds for frame-gauge orders (a), (b), (c), (d) and per-place random orders.
P2. In one period: every place 8 visits, every hop once (limit cycle = one circuit of all 192 hops).
P3. Sets: a hop always changes set; from a place 4 halves go to each other set, so in one period +1 and -1 (mod 3)
    each occur exactly 96 times: no fixed cyclic order 0,1,2,0,1,2 of the sets for any pointer order (it is impossible
    when the pointer visits all 8 halves). Order decides which halves are early, hence repeats of direction, not the count.
P4. Two independent walkers (own pointers, same start pointers) started at h and -h: stay exactly opposite if the gauge
    is antipodal (F(-h) = -F(h)); with a generic tree gauge they do not stay opposite, and meet (same place or sum a root)
    within a few steps.
P5. Carried frame: the frame at a place depends on the path (holonomy is a signed permutation of the three axes, not the
    identity in general; guess: includes axis permutations). With a carried-frame pointer order the period differs from 192
    (the state is bigger) and may not be a multiple of 192.
P6. Lift: every hop adds one frame, so after one period (192) the walker is back at its root 192 frames up, the same for
    every place; the composite of the 192 mirrors is NOT in general a pure translation (guess), tested.
