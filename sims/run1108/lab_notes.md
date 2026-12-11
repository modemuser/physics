# Run 1108: an exact balance for the body's momentum in a table that differs from cell to cell (2026-11-20; probing)



By hand. Momentum is <-i d/dx>. The moves, the mass flip and a uniform dwell do not change it. A turn
V = exp(-i a(x) G(x)) that differs from cell to cell changes it by <-i V^-1 dV>, summed over cells:
- a tilt's turn exp(-i phi(x) S), S a fixed spin axis:   - (d phi) <S>     (run 1089's rule: with the turn
  before a part of the move and the turn back after, (d phi) (spin before - spin after));
- the direction's turn, G = Y x sigma.n with n(x) a unit direction, a = s beta/2:
     - (d a) <Y x sigma.n>  -  sin a cos a <Y x sigma.(d n)>  +  sin^2 a <1 x sigma.(n x d n)>.
  Three pieces, because turns about different directions do not commute.
Along y and z only (the parity sign s depends on x).

## Predictions
X1. Run 1107's packet at (32,26,36), 16 steps: the gain of momentum along y and z at every step equals the
    sum of these amounts over the step's eight turns to 1e-9 (not to rounding: the slopes are taken through
    the box's waves, and the recipe's square roots are not as smooth as run 1089's tilts).
X2. The summed balance against the rays of run 1107: the rays are off by 10-20%, i.e. the shortfall was the
    rays', not the lattice's.

## Results
X1. Held, better than said: the gain of momentum along y and z equals the balance at every one of 16 steps
    to 7.7e-13 (gains per step up to 1.0e-3). So the rule is exact also for the direction's turn with its
    three pieces. Over the 16 steps the balance (-0.00097, -0.01155) is made of two opposing parts: the
    tilts' turns (+0.00211, +0.0075) and the direction's turns (-0.00308, -0.01905).
X2. Along z measured over rays 0.945. Along y the rays' figure is small (-0.00018, a near-cancellation) and
    the ratio means nothing (5.3). So the 10-20% of run 1107 is how well rays stand for a packet five cells
    wide in a table that changes over seven to ten cells; the lattice's own account closes to 1e-12.

## What it means
The body's momentum along y and z changes by exactly: for each tilt, slope of the tilt x (spin about its
axis before the part of the move less after); for the direction, slope of its size x <Y sigma.n>, and two
pieces with the slope of its pointing. No remainder. What is NOT exact, and stays computed: that these
amounts equal the slope of the law's energy for a packet (run 1089: single waves exact, packets to 1%),
and so the step from this balance to "the force the repaired ruler gives". Along x: not covered.
