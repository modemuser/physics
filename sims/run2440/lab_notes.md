# Run 2440: the sum over ways on four links: what moves at light speed, bodies, two slits

**Searched first.** CRY-NEW-232 (run 2439: on a 1+1 toy, adding the ways before squaring gives fringes only with a
phase that depends on the way, an i per change of link; the four waves at arrival give none); CRY-NEW-228 (the four
orders that put every tick on one link make all 212 moving roots light-like); CRY-NEW-231 (carriers with f = 0 return
each year: no range). The picture to test: one link is light, a body is four frames; mass is turning.

**Two versions (probe.py; ways = a link for each tick; psi = sum of amplitudes over the ways to a point).**
- (S) the bit as the step: tick t moves the way by g_t along its link; changing link costs a factor i.
- (P) one link a tick: every way moves one step along its link each tick; a tick that carries a bit (g_t != 0) is an
  event where the way may change link, factor i for each of the three others; an empty tick passes straight on (a
  chronon that meets nothing can only go on). The bit's value then plays no part, only whether there is one: the
  share omega of ticks with a bit is the only thing the root gives. Mass read as how often a way may turn.
Amplitude a tick: stay 1, turn i; a fixed overall factor; no renormalization.

**Measured.** (1) Straight ways (never turning): their speed in space per tick, for every root kind, both versions.
(2) The packet: probability-weighted root-mean-square distance in space per tick after N ticks, against light (1/2 a
tick on the screen's scale: a link's spatial part is sqrt3/2 of length... measured as the ratio to a straight way's).
(3) Two slits (planes x = -d, +d at tick T_s), screen at tick N, I(x) summed over the other coordinates; sign changes of
I_both - I_A - I_B.

**Predicted.** (S): the ring roots, W and gluons (f = 0) do not travel on a straight way: no light (fails 1 for
them). (P): every straight way at light speed for every root (by construction); the packet slower than light, the
more so the larger omega (more turns); fringes in (P), their number growing with omega. Whether the spacing follows
de Broglie: undecided (in (P) a body has no momentum yet unless the start gives it one).

**Results (probe.py, fringes.py, fringes_c4.py, fringes_one_link.py; N = 14 ticks; exact in the propagation, digits
in the measures).**
(1) Straight ways. (P): one link a tick for every root kind, ring roots, W and gluons included: light speed, 0.866 in
space a tick. (S): a straight way moves |f|/30 of that: 0 for the ring roots, W and gluons (f = 0), 0.03 to 0.2 for
the rest.
(2) The packet (rms distance in space after 14 ticks, in units of light's): (P) e 0.53 (omega = 0.2); u, u^c 0.50,
ring 0.45 (0.4); d 0.40 (0.47); L, Lbar 0.30, 0.34, X 0.42 (0.5); Q 0.43 (0.53); gluon 0.26 (0.67); W 0.19 (1.0):
slower the more ticks carry a bit, with spread among kinds of equal omega (when the bits come matters). (S): 0.09 to
0.27, no order with omega.
(3) Interference (the cross term 2 Re psi_A conj psi_B point by point, slit planes x = -0.5, +0.5 at tick 5, screen
tick 14): with an i per turn and the even start, destructive share 0 to 0.17; the control (turn factor 1) 0.
**Slip:** with the screen's quarter turn i^((j - j') mod 4) and an even start on four links everything cancels at the
first turn (1 + i - 1 - i = 0); rerun with every way started on link 0: destructive shares 0 to 1 with no pattern, and
for 7 of 14 kinds the two slits reach no common screen point in 14 ticks. Not decided: the screen is too small.

**Predictions.** (S) fails light for f = 0 roots: held. (P) light for every root: held (by construction). (P) packet
slower with larger omega: held as a trend, not strictly. Fringes in (P): not decided.

**Reading.** With one link a tick and turns only at ticks that carry a bit, what moves at light speed is a way on one
link, for every root; a body is a way that turns among the four, and the more of its ticks carry a bit, the slower it
spreads: the premise 'the more rarely they meet the lighter it is', read with omega. The bit as the step (S) gives
neither. The phase a turn carries on four links is not settled by this round; the uniform i of the 1+1 checkerboard
gives little interference here, the screen's quarter turn needs a start that is not even.

**Not in the package.** A toy of the modem; the package keeps one way (the link order).
