# run2143: predictions, written BEFORE the scripts were written or run (7 Dec)

The rule is a PUT-IN (as run 2142's arm B): one E8 root a pixel; a tick is three thirds in one fixed order (BOT-339);
in third k the pixels are paired (x, x + d_k) and the pixel at x + d_k acts one way on x: a -> s_b a = a - <a,b> b.

## The coordinator's (verbatim)
"All arms are reversible and keep counts; none freezes. Triangular plate: a change spreads to all sides, the changed
area grows as t^2, and the front is six-sided. The fixed order of the thirds gives the wake a hand, so it is not
mirror-symmetric. Square plate with one direction always left out: a half plane. Three-dimensional net with three
links: a one-sided cone, volume as t^3. With all four links: all of space. Nothing compact travels in any arm. I am
least sure of this one."

## Mine (by hand, before any code)
Notation: a change passes from the actor to the target, so it moves by -d_k in third k. The set a change CAN reach
(the causal set) is fixed by the schedule alone; the set it DOES change is inside it.
M1. Reversible, one root a pixel kept, W drops out: all hold (each third is a product of disjoint involutions).
M2. No freeze. A target changes in a third iff <a,b> != 0: 114 of 240 for random roots, so about 0.47 x 1/2 = 0.24
    changes a pixel a third (run 2142's 0.234 to 0.239), about 0.7 a pixel a tick with three thirds. Small plates
    (L = 2) come back within some thousands of ticks; L = 4 not within the cap.
M3. Causal set = sites -sum n_k d_k reachable under the parities; its hull is the positive span of the -d_k:
    TRI: the whole plane, a hexagon (not regular: the fixed order lets -d_1 - d_2 happen inside one tick but -d_2 - d_1
    needs two; speeds between 1/2 and 1 pixel a tick, not the same on all six sides);
    SQ3 (a): the half plane on the -e2 side with its edge row through the source; (b): the whole plane, a square/diamond;
    BCC3: the cone spanned by -s_1, -s_2, -s_3 (its axis is +s_4), a tetrahedron growing as t^3; BCC4: all directions.
    Run 2142's case: the quadrant, 1/2 pixel a tick.
M4. Growth: the changed count follows the causal set with a filled share of 55 to 75 per cent (run 2142: 58 to 75);
    fitted exponents come out a little under the true 2 and 3 (short windows before wrapping; BCC worst: I expect
    2.4 to 2.9 fitted on L = 16). No healing in any arm; the changed pixel itself stays changed in the arms with a
    pointed cone (SQ3a, BCC3, the quadrant); in TRI, SQ3b, BCC4 it can be changed back and forth, but the damage as a whole never dies.
M5. Hand: the causal hexagon on TRI is chiral at the scale of a pixel or two (a bounded offset, not growing with t);
    the averaged wake's mirror asymmetry is small (a few per cent) and does not grow; no rotation of the pattern.
    The orders (1,2,3) and (1,3,2) give wakes that are mirror images only if the pair partition is mirrored too
    (the partition is a second place where a hand enters; I expect two partitions, mirror images of each other).
M6. Uniform background: the same reduced rule per third, x <- -(x + h) mod 3 on the three chronons of the A2 of a
    and c, linear over F_3; so a full tick on a pixel that is target in all three thirds is
    x <- -x - h_1 + h_2 - h_3 (h_k the actor's value when third k happens). <a,c> = 0 and c = -a: stays put
    (one pixel or nothing), as in run 2142. <a,c> = +-1: a self-similar wake (growing holes), not a carrier.
M7. Gliders: none. Reason I expect: the rule is linear over F_3 and commutes with translations of the doubled
    lattice, so a finite pattern that translates needs an eigenvalue of the two-tick map that is a (root of a)
    monomial; for the bipartite BCC arm the two-tick map has lambda + 1/lambda = K^2 + 1 with
    K = -T_1 + T_2 - T_3 (seven terms), which no monomial satisfies. I expect the same on the plates, but the
    upstream argument of run 2142 (the most upstream changed pixel never heals) no longer applies where the
    directions span the whole plane (TRI, SQ3b, BCC4), so this is the arm where I could be wrong. Oscillators on an
    unbounded plate: none either (same argument with shift 0).
M8. Period-2 and period-3 backgrounds: wakes, no carrier; inside one A2 the difference obeys the same linear rule
    whatever the background (linearity), so only impurities outside the background's A2 are a new test.
M9. Class <root, u2> and the bit: no dependence (as run 2142); the one thing that matters is <new, old> = -2.
M10. With four sub-steps a tick on BCC (all four links, plain): a target on a uniform background is not changed at
    all (x <- x + h_1 - h_2 + h_3 - h_4 = x), unlike three thirds (x <- -x - h).
