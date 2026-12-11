# Run 1061: is the erased bit the body's spreading? (19 Nov 2026)

Why: run 1060 left a standing remainder after writing once per beat. Per beat the sharp term is
(slope of clock/ruler)/sin(theta) x (od at the + step - od at the - step). For a state that is the same from beat
to beat the difference is itself of order theta, so the term is finite at every field. A packet spreads between
the two steps; that change, over sin(theta), would be the remainder. We adopted writing once per beat and said:
pull the strings.

Setup: one dimension, the adopted step, uniform field from outside, per beat (two amounts at a site added).
- S: a standing wave: momenta +p and -p with the same energy, p = 2 pi k/n with k = 8 (n = 4096), m = 0.2,
  fields 1e-2 to 1e-8.
- P: Gaussian packets at rest, width 20, masses m = 0.1, 0.2, 0.4, 0.8, fields 1e-3 and 1e-5.
- P2: the same packet with its spreading taken out: every momentum component given the same phase per beat by
  hand (not a physical step; a control).

Predictions, before the run:
- S: the negative share does not grow as the field goes flat; I expect zero at every field.
- P: at fixed width and field the lighter body takes back more (it spreads faster); roughly as 1/m for small m.
- P2: with the spreading taken out the remainder falls by orders of magnitude.

## Results

S, standing wave (m = 0.2): negative share per beat exactly 0 at fields 1e-2, 1e-4, 1e-6, 1e-8, although its
weight has near-nodes (between 4.8e-7 and 4.9e-4 per site). Prediction held.

P, packets at rest, width 20, 32 steps. Negative share per beat / with the spreading taken out by hand:

| field | m = 0.1 | m = 0.2 | m = 0.4 | m = 0.8 |
|---|---|---|---|---|
| 1e-3 | 1.3e-2 / 7e-5 | 9.3e-5 / 4e-10 | 9e-13 / 2e-29 | 1e-30 / 1e-30 |
| 1e-5 | 0.95 / 9.7e-3 | 2.0e-2 / 2e-5 | 2.2e-5 / 1e-16 | 6e-23 / 5e-29 |

- Direction of the prediction held: the lighter body takes back more. Its size was wrong: I said roughly as 1/m;
  it falls far faster, by 2, 8 and 17 orders of magnitude for each doubling of the mass at a field of 1e-3.
- P2 held: with the spreading taken out the remainder falls by 2 to 16 orders. It is not zero for the light
  bodies because the control only resets the packet between beats; inside a beat it still spreads once.
- (Run 1060 gave 2.2e-4 for m = 0.2, width 20, field 1e-3 over 64 steps; here 9.3e-5 over 32 steps. The packet
  keeps spreading, so the mean depends on how long one watches.)

Meaning: written once per beat, a body that keeps its shape takes back nothing at any field, down to 1e-8. What
is taken back comes from the change of the body's shape between the two steps of a beat, and for a packet that
is its spreading, which is set by the mass times the width (the width against 1/m). One dimension, the adopted
step, uniform field from outside. Not done: three dimensions; a body that is held together by something.
