# Run 2441: two slits on four links over thirty ticks; fringe spacing against omega and against a moving start

**Searched first.** CRY-NEW-233 (run 2440: one link a tick with turns at bit ticks: light speed on one link for every
root, packets slower with omega; interference not decided on a 14-tick screen; an even start cancels under the
quarter turn); CRY-NEW-232 (1+1: fringes need a phase that depends on the way).

**Set-up (probe.py).** Version (P) of run 2440 on arrays: a way's place on the links (c0, c1, c2, c3), sum c = t;
every way starts at the origin on link 0; each tick it moves one step on its link; at a tick with g != 0 it may change
link. x = (c0 + c1 - c2 - c3)/2 (the screen's links). Slits: the planes x = -1 and x = +1 at tick 6; screen at tick 30.
Turn phases: (U) a uniform i; (Q) the screen's quarter turn i^((j - j') mod 4); (C) 1, the control. A moving start:
each step along link j carries e^(i k x_j), x_j = +-1/2 (a plane wave along x), k = 0, pi/4, pi/2, 3 pi/4.
Measured: the cross term I_AB(x) - I_A(x) - I_B(x) along x, its sign changes and mean spacing; the destructive share
point by point.

**Predicted.** (C): no sign changes. (U) and (Q): fringes. Against omega: if omega is mass, the spacing shrinks as
omega grows (a shorter Compton length). Against k: de Broglie, the spacing shrinks as 1/k. Either may fail; the run
decides which phase, if any, carries both.

**Results (omega.out, momentum.out; exact propagation, digits in the measures).** (sign changes of the cross term along
x, mean spacing, destructive share point by point), for the uniform i (U), the quarter turn (Q), the control (C):
- C: no interference for any kind (as it must).
- U: at most 3 sign changes (ring 3, u^c 2), destructive share up to 0.18; most kinds 0 or 1.
- Q: u^c and X 10 sign changes, spacing 2.2 and 2.0, destructive share 0.50 and 0.52; others 0, shares up to 0.23.
- e, e^c, Q, Qbar, Lbar: the two slits reach no common screen point in thirty ticks (cross term 0 everywhere).
Neither the count nor the spacing follows omega: the fringes depend on the exact ticks the bits fall on.
- A moving start (each step e^(i k x_j)): no change at all (u^c, X; k = 0, pi/4, pi/2).

**Slip (design).** A factor e^(i k x_j) on every step multiplies a whole way by e^(i k (x_end - x_0)): the same for
every way to one point, so it cancels in the interference. It is a gauge, not a momentum. A de Broglie test needs an
extended source with a phase gradient.

**Predictions.** C held. Fringes in U and Q: only for a few kinds. Spacing shrinking with omega: FAILED (no order).
De Broglie: not tested (the slip).

**Reading.** Turns allowed only at the ticks that carry a bit, with full weight, make the set of ways depend on the
exact bit timing; interference then is sparse and erratic. In the checkerboard the turn has a small amplitude at
every tick (the mass), not full weight at some. The candidate the structure offers: the bit itself as the amplitude to
turn, i g_t (the bit is the off-diagonal entry n_j theta^T G W of the tick T_j: the coupling of E8 to the links).
