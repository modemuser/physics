# Run 2776: the 256 orders as a tick of their own

The owner (16 Dec): "I have a feeling that the 256 orders are kind of like a new kind of 'tick', that it goes through all of
them. And that's why we are close to 2^256 somewhere." Exploring, one round: a lead, not a result, unless forced.

Code: `src/python/physics/modem/stack/order_tick.py`; tests `src/python/physics/tests/modem/stack/test_order_tick.py`.

## Searched first

`scripts/registry.py find`: "orientation joins orders" (0), "256 ticks" (CRY-1560, CRY-1643), "source sink" (0),
"Gray code" (CRY-1435: the latch's four flips are a Gray code on W(E2)), "2^256" (CRY-NEW-348), "orders conjugate
theta" (0); `scripts/seen.py orders tick`, `acyclic orientation`: CRY-1525, CRY-1487, CRY-1472, CRY-1435.
Read: CRY-258 (Lean: moving a first mirror to the end is a conjugation w -> s w s; orders agreeing at every join give
one turn), CRY-246 (the 256 day vectors are the corners of a box, b = 1/2 sum_j eps_j v_j, v_j orthogonal, |v_j|^2 the
product of the two marks at join j, sum 120), CRY-1560 / CRY-1643 (all 256 conjugate by an element fixing theta),
CRY-1100, CRY-NEW-348 (Hubble sphere 2^264.89 protons, baryons 2^260.54, horizon 2^406.97 bits, Dirac 2^254).
None of them asks how the 256 are WALKED: the orbit structure of the source-to-sink moves, a closed walk through all
256, and what a round of them composes to are new here.

## Tested

1. The graph of the structure's own move (a source of the oriented diagram made a sink: w -> s w s): its components;
   the all-sources-at-once map (all sources flipped in one step) and the one-source map (the first mirror of the
   order moved to the end), their orbits on the 256.
2. A closed walk through all 256 orders, each step one source-to-sink move (a directed Hamiltonian cycle); how many.
3. A round: the product of one day of each order (on the stack), and the product of the 256 ticks along the walk
   (on E8 and on the stack); whether any count doubles.
4. The big numbers as targets (CODATA, Planck 2018 from physics.data).

## Predictions (written before computing)

P1 (forced, by a theorem): the source-to-sink graph is connected, one class of 256. E9's diagram is a tree, and for a
   graph the classes of acyclic orientations under source-to-sink flips number T_G(1, 0) (Tutte), 1 for a tree
   (Eriksson & Eriksson 2009; Macauley & Mortveit 2009; Shi 2001 for Coxeter elements).
P2: flipping all sources at once is not a permutation of the 256; every orientation ends in the 2-cycle of the two
   bipartite orientations (the tree is bipartite), possibly with other cycles beside it.
P3: the one-source map (first mirror to the end of the canonical order) has several cycles, not one of 256.
P4: directed closed walks through all 256 exist, and many: the walk is a choice (an ansatz), not the structure's.
P5 (forced): one day of each order composes to the identity on the stack: a day of order o is the shift by its day
   vector b_o, shifts commute, and the 256 corners of the box sum to zero.
P6: the product of the 256 ticks along a walk is an affine isometry: a finite-order part on E8 and an additive shift on
   the stack; nothing doubles (an affine Weyl group grows polynomially, degree 8). Zero doublings in a round.
P7: the big numbers are not reached by a round: 2^256 appears only as a count of choices (2^256 subsets of the orders,
   or 256^32 sequences), never as the machine's own count; Dirac's 2^254 and the baryons' 2^260.54 stay expected
   failures.

## Results (computed exactly; src/python/physics/modem/stack/order_tick.py; 9 guards and targets green, 5 expected failures)

1. **One class of 256** (P1 confirmed, forced by the Tutte theorem): the single-mirror conjugations w -> s w s (a
   source made a sink, or back) join all 256 orders. Degrees in that graph 3 to 9 (#sources + #sinks); not bipartite.
   Sources per order: 1 (9 orders), 2 (74), 3 (116), 4 (54), 5 (3).
2. **All sources at once** (P2 confirmed): not a permutation; all 256 fall into ONE cycle of 2, the two bipartite
   orientations (every join from the even nodes to the odd, and back).
3. **First mirror to the end** (canonical order, smallest source first) (P3 FAILED: I predicted several cycles): all 256
   fall into ONE cycle of 9, the nine rotations of the word (8, 0, 7, 6, 5, 4, 2, 3, 1). Neither map is a permutation;
   neither visits the 256.
4. **No forward walk through the 256** (forced, by hand, lemma computed on all 256): read an orientation as heights,
   h(v) = h(u) + 1 along u -> v; a source s made a sink raises h(s) by 2 against all others. A closed forward walk
   returns every height up to one shift, so every mirror is moved equally often, m times: its length is 9m.
   256 = 9 x 28 + 4, so no forward closed walk visits each order once. (A closed forward walk covering all 256 is at
   least 9 x 29 = 261 long; not searched.)
5. **Walks with both moves exist, many** (P4 confirmed): Posa's rotation search finds closed walks through all 256, one
   mirror's conjugation a step (forward or backward), in under a second; 3 distinct ones in 3 tries. A choice, not
   the structure's.
6. **A day of each order is nothing** (P5 confirmed, forced): w_x^30 is the shift (alpha, n) -> (alpha, n + <alpha, d_x>);
   the 256 d_x are distinct, |d_x|^2 = 30, d_x = (1/2) sum_j eps_j v_j with the v_j orthogonal, |v_j|^2 the products
   of the marks at join j (2, 6, 12, 20, 30, 24, 18, 8; sum 120): CRY-246's box, centred on zero. Sum over the 256 = 0,
   so a day of every order, in any sequence, is the identity on the stack.
   SLIP found on the way: machine.tick.day_vector (theta read at the start of the tick) equals d_x when the join
   (0, 8) points out of node 0 and -d_x otherwise: it folds the box to 128 vectors summing to 128 theta. Not an error
   in machine.tick (its bits read theta before node 0 acts), but the two "day vectors" are not the same object; noted,
   not edited (run 2771 owns physics/machine).
7. **A round** (P6 confirmed): one tick of each order along a walk is an affine Weyl element. Along the first walk its
   E8 part has order 6 (char. poly (x^2 - 1)(x^6 - 1)), and six rounds shift by 15(1,1,1,1,2,2,1,0), norm 900 = 30^2;
   but other walks give orders 24, 20, 12, 14, 12, 12, 9 and shifts of norm 0, 0, 120, 0, 0, 384, 2106: walk-
   dependent, not the structure's. The forward 9-cycle (each mirror moved once) composes to an element of order 12
   on E8. The largest level any root reaches in a round is 11 (2^3.46). Nothing doubles: an affine Weyl group acts
   by isometries and grows polynomially (degree 8), so no count in a round of ticks can double each step.
8. **The big numbers** (P7 confirmed): the round's own count is 2^3.46. 2^256 arises only as a count of choices, one bit
   for each order (subsets of the 256), or 256^32 sequences of orders; then against CODATA Dirac's (1/alpha_G)^2 =
   2^253.986 is 2^2.01 below, the Planck 2018 baryons 2^260.54 are 2^4.54 above. Both stay expected failures. Guide
   only: a day of free order choices is 256^30 = 2^240, a bit for each root.

## Slips

- First search (directed, depth-first) ran without end: it was looking for a walk the heights lemma forbids. Killed.
- First day test used machine.tick.day_vector and failed (sum 128 theta, not 0): the stack's own day shift is the box.
- Prediction P3 failed (one 9-cycle, not several).

## Limits

- The walk is chosen; its round is walk-dependent. Not Lean. The minimal covering forward walk (>= 261) not found.
- 2^256 is reached only by counting choices (one bit an order), which is a reading, not the machine's count.
