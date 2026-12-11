# Run 1145: Feynman's paths: the sum over zigzags and mass times length

The ladder says a body is one link and its phase along a link is its mass times
the link's length. The lattice body in one direction of space is a zigzag: at every tick it moves one cell the
way it is going and then turns with the mass angle mu (stay: cos mu; turn: +sin mu or -sin mu). n ticks are a
sum over all zigzags (exact; Lean, PathSum.lean, by sub-agent).

Question for the run: does the sum over all zigzags between two events depend on the events only through the
mass times the length s = sqrt(n^2 - x^2) of the link between them?

Setup: one direction of space, a body starting at cell 0 going right, n ticks, no field (alpha = omega = 1/2).
Read the amplitude to arrive going left at cell x. Cases: (mu, n) = (0.05, 400), (0.025, 800), (0.0125, 1600):
the same mu n = 20.

## Predictions (before the run)
P1. The amplitude to arrive turned is mu J_0(mu s) to leading order (J_0 the Bessel function): a function of
    mass times length alone. Largest deviation over |x| <= 0.8 n, as a fraction of mu: below 5% at mu = 0.05,
    and it halves each time mu is halved.
P2. Control: at fixed n the amplitude is NOT a function of x alone or of n alone: two events with the same
    s but different (x, n) have the same amplitude over mu (to the accuracy of P1), two with the same n and
    different s do not.

## Results (zigzag1145.py)
P1. Held, and better than said: largest |amplitude/mu - J_0(mu s)| over |x| <= 0.8 n is 0.0020, 0.0005, 0.0001
    at mu = 0.05, 0.025, 0.0125 (largest J_0 there 0.218; so 0.9%, 0.2%, 0.06% of it). It falls by four per
    halving, not by two as I predicted. s is taken with the arrival cell counted one further left (offset -1).
P2. Held, with a poor choice of point: (x, n) = (40, 300) and (268, 400) have lengths 297.45 and 297.84 (cells
    are whole, so not equal) and amplitudes/mu 0.0121 and 0.0090, against J_0 0.0120 and 0.0080: both follow J_0,
    but the point sits next to a zero of J_0, where a third of a cell in s changes it by a third. Same n = 400,
    x = 40 against 268: 0.1727 against 0.0090.

## What it means
In one direction of space, without a field, the sum over all zigzags between two events is a function of the
mass angle times the length of the link between them, mu J_0(mu s), to a part in a thousand and better as the
mass angle shrinks. That is the ladder's statement "a body is one link, its phase is mass times length" seen
from the lattice's side: the link is what is left of all the zigzags. J_0(mu s) is the textbook kernel of a
body with mass in one direction of space (Feynman's checkerboard); nothing new, but it is ours exactly.
Limits: one direction of space; no field; arrival turned only (the unturned arrival has the partner form with
J_1, not checked); three directions and a field not run.
Lean: PathSum.lean (sub-agent, checked): pow_eq_path_sum, turn_weight, turn_weight_total, flip_pow_eq_zigzag_sum. States are bare labels: nothing about places or the limit.
