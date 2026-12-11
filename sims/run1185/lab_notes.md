# Run 1185: the full step of a body, in rapidity and direction

23 Nov 2026. Run 1183 showed the adopted pull gives a ninth of
Einstein's turn and the static paper's energy H = N E(p/L) all of it.

## By hand, before the run
H's own step, written for rapidity phi and direction n, c = N/L (light's speed in the cell):
  place += c tanh(phi) n
  phi   += -c (n . grad ln N)
  n     += c [ -(grad ln N)_perp / tanh(phi) + tanh(phi) (grad ln L)_perp ]
Three changes against the adopted R10: the factor c; the turning over tanh(phi), not phi; the
ruler's sideways slope. For light: n += -(grad c)_perp.

## Predictions
 S1  The oval of run 1183 turns 35.9 degrees a turn (Einstein's path there).
 S2  Clock times cosh(phi) is kept.
 S3  A wide slow circle (r = 60) takes Kepler's time.

## Results
 S1  HELD at the small step: 35.99 at the first turn (step 0.01); it creeps up by 0.1 a turn,
     and at step 0.1 it is 37.2 and creeps faster: the plain stepping, not the rule.
 S2  HELD to 2.6e-4 (step 0.01), 4.3e-3 (step 0.1).
 S3  HELD: 0.9998 of Kepler's time.
Lean: `BodyStep.lean` (the three lines from Hamilton's step; clock x cosh kept; light).
Limits: smooth field of one body, no lattice; the chain rule is a premise in Lean; no charge.
