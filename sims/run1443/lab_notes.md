# Run 1443: the order of the thirds against the direction of a ring of three (pure counting)

Working premise BOT-339, with our picture (28 Nov).

## Searched first

- `registry.py find fixed order thirds` (39 records; BOT-339, BOT-165, QUA-127, QUA-129 on top), `registry.py find mirror walk parity time reversal`, `seen.py doubler Wilson hand`, `seen.py rotor ring three direction`.
- Read: BOT-339, QUA-126 to QUA-131, BOT-059, BOT-023, COS-042, COS-048, MAT-119, MAT-121 to MAT-124, MAT-132 to MAT-134, MAT-093, MAT-147, QUA-080, EIN-119, BOT-217, BOT-164, BOT-165, BOT-291, WAL-156, BOD-043; notes/nuts/order-of-thirds-2026-11-28.md; notes/second-read-lorentz.json; Lean headers of TopDown/Quantum/OrderOfThirds, LorentzOnNet, PalindromeWalk, Mixed/Particles/HandedSlab, TopDown/Rule/TwoFoursOrder, TopDown/Dynamics/Body/DiracWalk, MassLaw; sims/run1282 and run1283 lab notes; tower code runs 600, 619, 651.
- Already on the map and not redone here: the six orders give two half traces (OrderOfThirds.re_*); weyl(-p) = star(weylMirror p) (PalindromeWalk.weyl_neg); the doubler is the particle with one axis reversed, with the same mass (HandedSlab.doubler_is_reflected, doubler_same_mass, doubler_law_is_mirror); the second read of run 1282 computed that the doubler as a walk is j (mirror body)^dagger j^-1 and that the mirror body has the particle's hand at its own rest point; run 1283 found at W = 0 that the partner binds the same face with the same E(k) "identical to 5 digits" and reversed winding; the sign table of order and hop for the second chi (TwoFoursOrder.sign_table); the second read of the Lorentz file: the cubic is "inversion-odd and tetrahedral, not chiral".

- Tower code read (data, not run): run619.py: the ring is `1-s[(i-1)%3]`, gate i reads gate i-1: the direction is the wiring. run651.py: the hub reads loop `order[t%len(order)]` and the code runs both (2,3,5) and (2,5,3). run600.py: "D'Ariano-Perinotti Weyl automaton on BCC (one of the two inequivalent ones)", u = ccc - s sss with s = +1 chosen.

## Tested

1. Ring of three NOTs wired i-1 to i, and the ring wired the other way: where the odd one out sits, tick by tick, on the six-state orbit; the reader's sum z (BOT-291) for both.
2. The screw of COS-048: axis t mod 3; the reversed screw.
3. The six orders of three things under "start at another third": classes.
4. Run 651's hub with the loops read in the order (2,3,5) and in the order (2,5,3) (own code after reading the tower's): attractors, periods, mean on-shares.

## Predicted before (written before the first run)

- P1 the odd one out moves one gate a tick in the direction of the wiring: 0, 1, 2, 0, ... ; with every wire reversed 0, 2, 1, 0, ... The reader's sum turns by a sixth of a turn one way, and the other way for the reversed ring.
- P2 the screw's axes are 0, 1, 2, 0, ...: the same cyclic order as the forward ring, by counting; a cyclic order of three things has exactly two values, so "ring direction", "screw direction" and "class of the order of thirds" are each one two-valued thing. What is NOT counting: one step of the ring is one whole tick in the tower's code, one axis of the screw is one third of a tick.
- P3 run 651: both reading orders give one attractor of period 6 (BOT-165 says so); my guess is that the two attractors differ only by which loop is read when, with the same on-shares of the hub.

## Results (computed, `run.py`, `results.json`; proven where it says so)

1. P1 held. Ring wired i-1 to i: from each of the 6 starts that are not all alike, the odd one out steps +1 a tick (0, 1, 2, 0, ...) and the reader's sum z turns by -1 sixth of a turn a tick (BOT-291). Every wire reversed: the odd one out steps -1 (0, 2, 1, 0, ...) and z turns +1 sixth. Proven by decide over the 8 states: `FixedOrderHand.ring_forward`, `ring_reversed`. 000 and 111 have no odd one out.
2. P2 held (counting): the screw's axes are 0, 1, 2, 0, ...; reversed 0, 2, 1, .... The six orders of three things fall into exactly two classes under "start at another third": {xyz, yzx, zxy} and {xzy, yxz, zyx}; these are the two half traces (OrderOfThirds.re_*).
3. P3 held, and more: run 651's hub gives one attractor of period 6 from all 256 starts for all six reading orders of the loops 2, 3, 5, and it is the SAME set of gate states for all six (hub 1, 0, 1, 0, 1, 0; every gate on half the time). The hub's clock does not see the reading order at all.

## Where the order came in, in the tower (read, not run)

- Run 619 (the rotor): `1-s[(i-1)%3]`. The direction is the wiring: gate i reads gate i-1. Nothing else carries it.
- Run 651 (the scheduler): `order[t%len(order)]`, a counter put in (BOT-165); the result does not depend on the order (item 3).
- Run 600 (the handed walk): "one of the two inequivalent ones", u = ccc - s sss with s = +1 picked by hand; the walk is borrowed. This is where a fixed order of thirds with a sign entered the tower's handed matter.
- The day in thirds (runs 735, 841, 894): beats of a day, the latch in one of them; an order of beats in time, not of axes.

## Slips

None.

## Limits

- The ring's step is one whole tick in the tower's code; the screw's axis changes each third of a tick. That a ring step is a third is BOT-059's open question, not settled here.
- Which gate of the ring is which axis is a naming; nothing ties them.
- Only the ring of NOTs (one-input NORs), as BOT-291.

## What it is and is not

Counting: "the direction of a ring of three" and "the class of the order of the thirds" are each one two-valued thing, and reversing the wires reverses the order. It is not a derivation of the walk's order from the floor's ring.
