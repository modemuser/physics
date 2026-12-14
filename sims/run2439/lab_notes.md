# Run 2439: interference in the modem: add the ways before squaring (first round, a toy, no package code)

**Searched first.** Tom's lead (14 Dec, passed on from a side chat): today a place sums its chronons' bits linearly,
but the sum becomes one whole step on one link, so a place has one point and no phase; two routes to one screen point
never add as waves. CRY-NEW-228 / -229 (the link order: one chosen way; 2716 balanced orders, 576 with equal shares,
the uneven ones a common boost (f/8) N); HL-31 (the four waves of the bits); CRY-NEW-231 (nothing moves at light speed,
carriers have no range); Feynman's checkerboard (published relative: an i per change of direction on a 1+1 light
cone gives Dirac's propagator).

**What a way is (the reading tested).** The modem lays tick t's bit on one link; a way is the choice of link at each
tick, w in {links}^N. Today the modem takes one way (the link order). Here it takes all: psi(x) = sum over the ways
that reach x of e^{i phi_w}, I = |psi|^2. This also removes the choice among the 576 equal-share orders (all are
summed) and reads the uneven ones (a boost) as the ways that carry momentum.

**The toy.** 1+1: two null links, 0 and 1; a root's bits g_t(alpha) of the machine; a way's end point
(c0, c1) = sum_t g_t e_(w_t); space s = c0 - c1, time tau = c0 + c1. Two slits: at tick 20 only s = -d or +d are kept.
Screen at tick 60: I(s) = sum_tau |psi(s, tau)|^2. Phases:
- (A) none: every way 1.
- (B) the four waves at arrival (the relay's proposal): z_t the complex signal whose real part is g_t, built from the
  day's own Fourier parts (positive frequencies; no setting); a way that arrives at tick N carries arg z_N; ways of
  every length N from 21 to 60 add.
- (C) an i per turn (a change of link), Feynman's checkerboard.

**Predicted.** (A) no fringes: I_both = I_A + I_B (all weights positive, but squaring a sum of positive counts gives a
cross term that is positive everywhere: no sign changes). (B) fringes with spacings set by 2, 3, 5, the same for every
root of a given ring. (C) fringes whose spacing depends on the root's bits. One way only (the link order) gives
|e^{i phi}|^2 = 1: today's results, by construction.

**Slip.** The first run renormalized the amplitude after the slits in each of the three runs (A only, B only, both),
so each totalled one and the cross term could not change sign: no fringes anywhere, even for the checkerboard. Fixed:
one fixed factor 1/sqrt2 a tick, nothing after the slits.

**Results (toy.py; 1+1, two links, slits at tick 20 at s = -d, +d, screen at tick 60; sign changes of the cross term
I_both - I_A - I_B across the screen).**
| root (f) | A none, d = 2 / 4 | B four waves at arrival | C an i per turn |
|---|---|---|---|
| electron (3) | 0 / 0 | 0 / 0 | 6 / 4 |
| positron (-3) | 0 / 0 | 0 / 0 | 6 / 4 |
| u (-4) | 0 / 0 | 0 / 0 | 0 / 2 |
| d (2) | 0 / 0 | 0 / 0 | 6 / 4 |
| Q (-1) | 0 / 0 | 0 / 0 | 12 / 8 |
| L (3) | 0 / 0 | 0 / 0 | 6 / 4 |
(B) is within 0.01 of (A) in the size of the cross term.

**Predictions.** (A) held. (B) FAILED: no fringes. A phase that depends only on the tick a way arrives is the same for
every way arriving together; it cannot set two ways to one event against each other. (C) held: fringes, their number
set by the root's bits (12 for Q, none at d = 2 for u).

**Reading.** Adding the ways before squaring gives interference only if a way's phase depends on the way: which link
it takes when. The i per turn does this (Feynman's checkerboard; the i the one shared i, CRY-857). The four waves do
not, read at arrival. Limits: a 1+1 toy on two of the four links; sign changes counted, not spacings fitted to a
wavelength; whether the fringes follow de Broglie (spacing against momentum) is not tested; the 3+1 form of the
checkerboard on four links is not chosen here (known to be the hard part of the checkerboard).
