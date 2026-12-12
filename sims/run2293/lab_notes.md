# Run 2293: the observer faces the wall: the turning angle as a phase on the day
Tom (12 Dec): "we're all looking at the same wall, so we all turned in the same direction ... our speed dictates the
angle, but we must always face the wall ... this gives a direction kind of for free."
Searched: "aberration" (CRY-2067: links carry D^4; BOT-171), "viewpoint" (COS-024, CRY-831, CRY-961), "observer angle"
(CRY-1171: three generations on every third of a ring of nine give Koide's form with the phase 2/9 = alpha omega at
(1/3, 2/3), if a step between generations is one tick), "line of sight", "celestial sphere" (none). Working
description BOT-126: the observer's angle moves on each tick by alpha omega.
Reading: an observer who keeps facing the wall while the machine ticks turns by an angle delta per tick. Then each
tick's contribution reaches the observer with the phase e^(i delta t), and the day's mass matrix of run 2282 becomes
its Fourier component at delta:  D(delta) = sum_t e^(i delta t) P^(30 - t) M P^t.  delta = 0 is run 2282.
Why this can break the family symmetry: the ring's turn still commutes with D(delta), so the masses are still the
modes k = 0, +-1, +-2; but D(delta) is complex, and the reflection (complex conjugation) that paired k with -k now maps
delta to -delta. A turning observer has a hand: it can split +k from -k, as the phase does in Koide's circulant.
Tested: singular values of the e_L -> ebar block of D(delta), delta from 0 to 2 pi, with and without the lens weights
of run 2291; marked values: one tick of the day 2 pi/30 = 0.2094 and alpha omega = 2/9 = 0.2222 (a guide).
Predictions: (1) delta = 0 reproduces 2282; (2) delta != 0 splits +-k: five distinct masses; (3) large ratios only
near angles where one mode's sum cancels; at 2 pi/30 and 2/9 order-one splittings; no 1 : 16.8 : 3477.

## Results (`out.txt`, ~4 min)
- (1) HELD: delta = 0 is run 2282 (plain) and run 2292 (lens).
- (2) HELD: any delta not a multiple of 2 pi/10 splits +k from -k: five distinct masses, e.g. delta = pi/10:
  1 : 1.32 : 1.76 : 2.26 : 3.35. At multiples of 2 pi/10 one pair stays degenerate (10.3923 twice).
- At delta = 2 pi/30 (the observer turning one tick of the day per tick) the day's matrix is exactly zero (1e-15): the
  line's tick orbit is 10, so the day is three equal periods, and their phases 1, e^(2 pi i/3), e^(4 pi i/3) cancel.
  At alpha omega = 2/9 (0.0128 off that point) all masses are about ten times smaller than at delta = 0 (largest 1.40
  against 13.90): an overall suppression by near cancellation, the same for every family; ratios 1 : 1.27 : 1.62 :
  2.06 : 3.77.
- (3) HELD: no hierarchy. Over all delta in [0, 2 pi), the largest heaviest/lightest is 4.49 (plain), 3.67 (lens).
## Verdict
A turning observer gives the direction: it is a hand, and it splits the ring's paired modes (five distinct masses
instead of three). It does not give a hierarchy between families (ratios below 5). Two things stand apart: the lens's
exponential acts between rows of the hidden plane, and the turning acts on the ring's modes; nothing yet moves a family
from one row to another. Not tested: the observer's tilt in space (aberration of the lens's sphere, sin theta = v, with
the D^4 weight of CRY-2067), which would move the Higgs places between rows by direction.
