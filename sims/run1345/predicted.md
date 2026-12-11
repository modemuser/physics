# Run 1345: predicted before the first real run

Saved before run.py was run. At this point only `tower/checks.py` had been run (77 asserts that
reproduce numbers the Lean files already state). Nothing below had been computed. Each line says
where the guess comes from.

## Plug in

P1. The root of node 1 at the roof touches all eight wires, each at +-1/2 (so both fours).
    From reading the bridge's matrix B (its first row is 1, -1, -1, -1, -1, -1, -1, 1). So the
    dot that E1 gives is not a pair of two wires.
P2. Half the root of node 1 is not in the lattice the roots span; twice it is. Its square is 1/2.
    By hand (it pairs to -1/2 with node 3).
P3. One wire of the roof's frame alone (square 1) is not in the lattice either. By hand.
P4. The five wires of storey 5 are not five of the roof's eight wires (follows from P1: node 1 is
    the pair e0 - e1 of the five, yet eight halves at the roof).
P5. The sixteen with names (put in): the electron is the choice {0, 1, 2, 4} (all but slot 3),
    charge -1; its mass partner is {3, 4}, the electron's conjugate, charge +1. By hand from the
    weights (-1, -1, -1, 3, 0) thirds.
P6. Smallest way to an electron-like dot: one root added to the neutrino {0, 1, 2, 3} (the weak
    root: two signs flipped, slots 3 and 4). From the empty choice: two roots (four signs).
    One sign flipped from all five plus (which is not among the sixteen; it is in the half going
    down). By hand.
P7. How many of the sixteen are two wires and how many eight halves at the roof: I do not know.
    Guess: all sixteen are eight halves.

## Days (charge "kept" means the electric charge of the dot is the same after a step)

D1. E8's own turn: every root has an orbit of 30; eight orbits. The electron leaves the sixteen at
    step 1; at step 15 it is minus itself. Charge NOT kept.
D2. The place rule: orbit of length 2 for both dots. Charge NOT kept in general.
D3. A shift by the top root: never returns; the dot leaves the 240 at the first step. Charge KEPT
    with the sixteen's charge (the top root has q3 = 9 - 24 + 15 = 0, by hand); NOT kept with the
    hub-only form (c1 - (4/3) c3 gives 3 - 8 = -5).
D4. All nine mirrors (my addition): never returns. Its turning part has order 6 (textbook guess:
    arms of the nine-node diagram 2, 3, 6), and six steps are a pure shift, not nought. Charge:
    do not know; guess NOT kept.
D5. The triangle's turn: the electron does not move (it is blind to colour); the root of node 1
    has an orbit of 3. Charge KEPT, on all 240.
D6. Minus the triangle's turn: electron orbit 2 (itself and its negative), node 1's root orbit 6.
    Charge turned round each step, so not kept.
D7. The mass pairing: orbit 2 for both; electron to the electron's conjugate; node 1's root to its
    negative. Charge turned round.
D8. In the flat picture, E8's own turn moves every dot by a thirtieth round its ring: eight rings
    of 30.
