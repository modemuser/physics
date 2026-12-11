# Run 1062: momentum with writing once per beat (19 Nov 2026)

Why: ticking.tex now says a body writes once per beat and that the balance of momentum is not yet checked for it.
My omission, recorded: run 1015 had already found that a rule of this kind (the mean of the last two steps,
written at every step) keeps momentum only to 0.5% (one dimension) and 1.4 to 6% (three), while writing at every
step keeps it to rounding. I recommended writing once per beat to us without recalling this.

From run 1015's algebra: the body gains -sum (slope of its angle in the field it read) x overlap x D(that field);
the field gains -sum source(t) x D U(t). Rules compared (one dimension, run 1015's setup: a pulse passing
through a body, 2400 steps, g = 1e-4, both flip angles in one flip, mu +- theta in turn):
- step: read and write at every step (reference).
- beat: read at every step, write the sum of the two amounts at the second step of each beat (as adopted).
- beat_read: read once per beat: the field of the beat's first step is used for both steps; the sum of the two
  amounts is written into that field step (the field's next value is computed after the body's two steps), and
  the following field step has no source.
- pair: run 1015's mean of the last two steps, written at every step.
Count as in run 1015: body after the step plus the field's momentum between the two field values around it; for
the beat rules, taken at the end of each beat.

Predictions, before the run:
- step: constant to about 1e-13 of the momentum moved.
- beat: off by 1e-3 to 1e-2.
- beat_read: constant to about 1e-12 (exact by the algebra).
- pair: 5.5e-3 as in run 1015.
- The momentum that moves between pulse and body is the same for step and beat_read to within 1%.

## Results (`beat1062.py`, one dimension, 2400 steps)

| rule | total momentum changes by (of what moves) | negative share of what is written |
|---|---|---|
| step | 4.1e-13 | 6e-11 |
| beat (as adopted) | 9.0e-3 | 5e-12 |
| beat_read | 2.2e-3 | 5e-10 |
| pair (mean of two, every step) | 5.8e-3 | 7e-14 |

- step, beat, pair: predictions held. beat_read: FAILED. I said exact (1e-12); it is 2.2e-3.
- Why (`debug1062.py`): beat by beat the algebra holds to 1e-15 for the first 300 beats; then the body's gain
  departs from -sum D(angle) x overlap, by 2e-10 at beat 600, 3e-8 at beat 900, 1e-7 at beat 1100. That identity
  needs a field with no content at the shortest wavelengths.
- `rough1062.py`, `rough_beat1062.py`, `rough_pair1062.py`: share of the field / of the amplitudes at
  wavelengths under 4 sites:
  step: 1e-27 / 1e-27 throughout. pair: 1e-27 / 1e-26 throughout.
  beat_read: 7e-22 / 1e-23 at beat 100, 6e-12 / 2e-9 at 600, 3e-9 / 8e-6 at 1199.
  beat (as adopted): 9e-18 / 3e-21 at beat 100, 4e-8 / 9e-8 at 600, 4e-6 / 2e-4 at 1199.
- So writing the whole sum at every second step is unstable: content at the scale of single sites grows from
  rounding, steadily, with both ways of reading. The 60 steps of run 1060's joined test were too short to see it.
  Writing the mean of the last two amounts at every step is smooth and stable.
- (My first roughness run for pair gave NaN: I let the first step write its whole single amount, a kick of
  1/sin(theta) that pushed the ratio past 1. With nothing written at the first step it is clean.)

Where this leaves the rule:
- at every step, the single amount: momentum to rounding, single sites take back in turn (run 1015, run 1060);
- at every step, the mean of the last two amounts: smooth, stable, nothing taken back but the spreading
  remainder; momentum to 0.6% here, 1.4 to 6% in three dimensions (run 1015);
- the sum at every second step: momentum 0.2 to 0.9%, and unstable. Not to be used.
I do not have a rule that keeps momentum to rounding and never takes back. An exact one would need the body to
read the mean of the field at both steps of a beat, which means reading a field value that depends on what the
body is about to write: an implicit rule, not a body that reads what arrives.
