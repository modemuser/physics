# Run 2414: the screen as 3 + 1 reals and a C4; the observer's depth as a boost

**Asked.** The observer sees no whole numbers: it sees 3 + 1 reals and a C4, through its lens; the modem's inside is
what physicists built from what the screen shows.

**Searched first.** Run 2413 (CRY-NEW-208) handed the observer the four bits a tick and a place in whole counts.
`spacetime.link_reading` reads four link counts by E12's form; `observer.boost_plane` (run 2303, CRY-781) has E_12's
Coxeter boost plane; the depth y acted nowhere.

**Built (code).**
- `modem.modem`: the screen's four links $n_i = (\tfrac{\sqrt3}{2};\ \tfrac12 s_i)$, $s_i$ the tetrahedron's corners;
  `point(bits)` $= \sum_i g_i n_i \in \mathbb R^{3,1}$; the screen's C4 `SCREEN_TURN`, $L n_j = n_{j-1}$.
  `Modem.read` hands on: the turn (a 4 x 4 real table), per body its labels, its point at each tick, its place, and
  each annihilation with the place it happened. No whole number crosses.
- `observer.screen_boost(y)`, `Observer.lens`: the boost of rapidity $y$ in the plane spanned by E_12's boost plane
  projected onto the links. `Observer.look` boosts every point and conjugates the turn, then reads each point by
  $-t^2 + x^2 + y^2 + z^2$ (`spacetime.point_reading`).
- Put-in `lens_plane` in config (a switch).

**Predicted.** (1) The screen's links have E12's link Gram, so the form is the same. (2) L is a Lorentz
transformation of order 4 fixing time, with eigenvalues $1, -1, \pm i$ and a hand. (3) Two observers agree on body,
light or space and on the form, and differ in time.

**Results (tests/test_universe.py, 11 pass).**
- $\langle n_i, n_j\rangle = -1$ ($i\ne j$), $0$ ($i=j$): E12's link Gram.
- $L$: keeps $\eta$, $L^4 = 1$, fixes $t$, eigenvalues $1$ (time), $-1$ (one axis), $\pm i$ (the plane across it),
  $\det L|_{\text{space}} = -1$. $x(C_4 a) = L\,x(a)$ at every tick of a day for all 240 roots.
- On E8 the machine's $C_4$ has eigenvalues $1^{\times5}, -1, \pm i$: one four turned like the links, one four fixed.
  $\theta$ is orthogonal to all it fixes: the screen shows only the turned four, and at one tick
  $g_0 + g_1 + g_2 + g_3 = 0$, so every chronon at tick 0 is a point of pure space ($t = 0$); time comes with ticking.
- The reading by the form on the screen equals E12's reading on the bits for every root and tick of a day.
- The boost keeps the form, $B(y)B(y') = B(y+y')$; observers at depth 0 and 0.7 read hydrogen alike, with the same form
  at every point, at different times; the turn they see is still of order four.

**Slips.** None.

**Limits.** The lens plane is a put-in (E_12's turn with nodes in order 0..11, projected). The corners' assignment to
links is a frame (axes, sense of the hand). Labels still come from the machine's dictionary at the modem. The rest of
the package still bypasses the modem.

**Asked during the run: is E8 still perpendicular to space-time at E12?** Yes, and the screen is built on it (test
`test_e8_stands_perpendicular_to_the_screen_and_one_c4_turns_both`): the four links are perpendicular to every simple
root of E8; E8 has det 1, so E12 = E8 + its complement (signature (3, 1)); the links' Gram has det -3 = det E12, so the
links span the complement exactly. So the machine's C4 on E8 and the shift of the links together are one isometry of
the E12 lattice: one C4 turns both sides of the split.

**Asked: is this the one i and the global tick?** Not yet. The C4 is one isometry of E12 for every chronon, and it
is an i on one plane of space ($L^2 = -1$ there; $+1$ on time and on the axis). But it does not commute with the tick:
$C W C^{-1}$ is another element of order 30, no power of $W$ (test `test_the_four_links_tick_by_four_conjugate_ticks`).
So link $i$ carries the root ticked by the conjugate tick $C^{-i} W C^{i}$: one tick seen from four turned frames.
The i of quantum theory commutes with time ($e^{-iHt}$) and acts on amplitudes, not on a plane of space; neither holds
here. CRY-NEW-207 stays open; one tick for every place holds in the code by construction (one World, one W).

**Asked next: are the two ticks not one tick, turned through the modem? What does the C4 do both ways?** Computed
(test `test_time_on_the_screen_is_the_four_the_turn_fixes_carried_into_view_by_the_tick`, all 240 roots, a day):
- The C4 passes the modem both ways unchanged: a root turned at birth shows as $L$ on every point
  ($x(C_4 a) = L\,x(a)$), and $L$ on a day of points demodulates back to $C_4 a$ (six ticks of bits fix a root).
- The two ticks are one tick, and the order in which the modem turns and ticks decides what the screen shows.
  The modem turns, then ticks, then reads: $g_i = \langle W^s C_4^{\,i} a, \theta\rangle$. With
  $P = \tfrac14(1 + C + C^2 + C^3)$ (what $C_4$ fixes) and $Q = 1 - P$ (what it turns): a point's time comes from
  $P a$ alone, its space from $Q a$ alone. At tick 0 $\theta$ sees nothing of $P a$, so the screen starts as pure
  space; the tick carries the fixed four into view, and that is time. Time values over a day, in units of
  $\sqrt3/2$: $-8 \dots 8$ (no $\pm6, \pm7$).
- The other order (tick, then turn: $g_i = \langle C_4^{\,i} W^s a, \theta\rangle$, literally one tick on all four
  links) gives a screen with no time at all: the four bits add to 0 at every tick.
- So one global tick on the links and a time on the screen exclude each other: the conjugate ticks
  $C_4^{-i} W C_4^{\,i}$ on the links are the price of time. In the machine the turn evolves with the tick,
  $C_4(s) = W^{-s} C_4 W^{s}$ (as an operator in Heisenberg's picture); on the screen it is the fixed $L$.

**Asked next: an origin story? a global tick, the same i spinning?** Computed (test
`test_the_day_has_a_beat_of_pure_space_that_tells_which_tick_runs`):
- Pure space is not once: $W^{30} = 1$, and every chronon, whenever born, is pure space at ticks 28, 29 and 0 of
  every day and at no other tick ($P\,W^{-s}\theta = 0$ exactly for $s = 0, 1, 2$). A chronon born at tick 7 is pure
  space at its birth for only 32 of 240 roots: the beat belongs to the world's day, not to a birth.
- The beat tells which tick runs: run back ($W^{-1}$) it falls at 0, 1, 2; the conjugate ticks $C^{-k} W C^{k}$ beat at
  (0, 1, 29), (0, 1, 2), (0, 10, 20).
- The turn as the machine sees it, $W^{-s} C_4 W^{s}$, comes back only after a full day: the i goes round once a day in
  the machine and stands still on the screen as $L$.
- Time gained in a day, by root, is symmetric about 0 (from $-24$ to $24$ in units of $\sqrt3/2$; 26 roots gain none):
  no net growth of time for a full set of roots.
- Empty ticks a day on the reader $\theta$: 15 of 30 ($\alpha = \omega$) for 52 roots; none ($\alpha = 0$) for 2;
  10, 14, 16, 18, 24 for the rest.

**A picture offered in the session (13 Dec):** in the beginning everything is pure light, no distinction,
$\alpha = \omega$; then the first tilt, $\alpha = 1$, $\omega = 0$, the first distinction. What fits and what does not
is said in the session; nothing adopted.
