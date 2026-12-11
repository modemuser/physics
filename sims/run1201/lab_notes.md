# Run 1201: "the inside holds no more of a signal than the signal", for a box

24 Nov 2026. (the wall's premise in WallTurn.lean, put to a box)

## Predictions
 S1 squares inside + squares sent out so far = squares put in so far: exact.
 S2 steady signal of size one on one outer link: size on every inner link at most one for a
    pair (4/7 by hand); I expected it to pass one in large boxes with slow leaks.

## Results
 S1 HELD: 1e-12 .. 1e-11 over 200 ticks, boxes of 2, 4, 15, 27, 59, 89 places.
 S2 my prediction FAILED: largest size on an inner link 0.57, 0.42, 0.33, 0.67, 0.45, 0.80,
    0.58, 0.47, 0.74, 0.61 for 2 .. 331 places (slowest leak up to 0.9981 a tick). Never above
    one, no rise. Squares summed over the inside per unit signal: up to 45.
 First pass of S2 (balls): wrong, 1.87 and 2.83 and a singular solve: the hidden fillings sit at
 pitch nothing; left out in the second pass (signal1201.py) and in bigger1201.py (pitches of the
 slow leaks plus a sweep of 241).

## Limits
One field; the lattice's places; balls only beyond four places; in bigger1201.py not every pitch.
