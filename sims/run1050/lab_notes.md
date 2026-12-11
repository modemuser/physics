# Run 1050: the octonion and the phase of a wave in one structure (2026-11-18, a count; not for the papers)


The spiral, in the model: the amplitude turns by its phase per step; on the body that turn is "times i from
the right" (J). Run 1048: with all seven directions of the octonion the phase adds nothing (28 turns with or
without it), so J is made of the octonion's own turns. This run asks how.
Predictions.
P1. J is a product of two of the octonion's flips (multiplications by two of the seven units), up to sign.
    Guess from the formulas of run 1042: the flips along (0,1) and (0,i), with a sign that differs on the
    two halves, so not exactly; then it is a sum of such products. I list what it is.
P2. The octonion product has 14 turns that respect it (turns T with T(xy) = (Tx)(Ty), counted by their
    generators). Known from textbooks; checked here for the product as we use it.
P3. Of these 14, those that also commute with J: guess 8 (the textbook case of an octonion with one of its
    units picked out) if J were a multiplication by one unit; J is not one, so I do not know. Count.

Results (`both1050.py`, `res_both.json`).
P1: J is exactly minus (the flip along (0,j)) times (the flip along (0,k)): one term, coefficient -1.000,
    misfit 4e-16. My guess (the flips along (0,1) and (0,i)) was wrong. J is not one multiplication by a unit.
    Proven after the run: `Kinds.phase_is_two_flips`.
P2 held: 14.
P3: 4 (I had no prediction). Further counts of the 14 that commute with: multiplying by i, 8; the mass flip, 8;
    the dwell flip, 8; mass and dwell flips together, 3; the move's i, j, k, 3; J and the mass flip, 1.

Summary. The spiral is inside the octonion. Its seven directions are all in use:
    i, j, k          the momentum (the move)
    (0,1)            the mass
    (0,i)            the dwell (the ruler)
    (0,j), (0,k)     together the phase of a wave: their product is "times i from the right"
So the U(1) of a wave is not a further thing; it is the plane of the two directions that run 1042 called
unused. This also says why a steady flip along (0,j) (run 1043) shifted the phase per step up for one wave and
down for the other and was not a mass: it is a turn in the plane of the phase.
Not shown: anything about the few per cent we mention; whether this one structure fixes any number.
