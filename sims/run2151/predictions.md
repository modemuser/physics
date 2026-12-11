# run2151: predictions, written BEFORE any script was written or run (7 Dec)

Rule tested (our proposal, ONE put-in): a chronon's tick is the eight reflections c (E8's own Coxeter element) always;
the ninth reflection happens only where two chronons a, b share a pixel, in the root the two make:
r = a + b if <a,b> = -1, r = a - b if <a,b> = +1; no root for products 0, +-2.

## The coordinator's (verbatim)
P1. A lonely chronon never moves: it only turns under c (period 30) and stays on its pixel and its frame.
P2. On the roots the ninth reflection in a + b is (a, b) -> (-b, -a) after c: run 2146's R3. So a - b is kept up to c
    and a + b is reversed: the pair's sum evolves as r -> -c r.
P3. For product -1, <a, r> = <b, r> = 1: both get the same hop, so the two stay on one pixel for ever and keep meeting:
    a pair bound with nothing else put in. In version D it hops +-1 on each link in turn, so per four ticks it advances
    in lattice time T with no net motion in space, or closes; one of the two, depending on the sign of -c r against r.
P4. For product +1, <a, r> = 1 and <b, r> = -1: the two hop opposite ways along the link, part after one tick and are
    then lonely and frozen. So product +1 is an emission of two that freeze.
P5. In version F the position term makes the bound pair slide with the stretch 1.2612 a tick as in run 2142, or not at
    all; guess: it does not, because r changes every tick.
P6. No three stays on one pixel with all three meeting pairwise under any variant (guess).

## Mine (by hand, before the run)
Form used: the meeting is the E12 reflection in beta = -n_j - e r (e = +-1 the sign of r, a convention to be run both
ways), after c:  a1 = c a,  p = k S_j(x) - <a1, e r>,  a <- a1 + p e r,  x_j <- x_j + p,  S_j(x) = sum_(i != j) x_i;
k = 0 is version D, k = 1 version F.  (e = +1 is run 2142's form with theta -> r; e = -1 is the brief's g = <a', r>.)

M1. D, product -1: p = -e for both, (a, b) -> (-c b, -c a), two ticks = c^2 on both. Since c^15 = -1, -c = c^16 has
    order 15: after 15 ticks (a, b) -> (b, a) (the two have changed places in the pair), after 30 the ordered pair is
    back, with the link's phase after 60. ALL 13,440 ordered pairs do the same thing in position: x_j <- x_j - e on each
    link in turn, so T = sum x changes by -e every tick (4 per four ticks, 60 per 60) with no motion in space and a
    closed loop of four on the plate in both layouts. It ALWAYS advances; it never "closes" (P3's alternative fails):
    the hop <a', r> does not see the sign of -c r. Nothing depends on drift class or day sum.
M2. A lemma: if at some tick no meeting happens anywhere, nothing ever moves again (c keeps every product and no
    position changes). So everything that moves is being met every tick.
M3. D, product +1 with ONE reflection (one r for both): the two hop opposite ways and exchange roots; which goes which
    way is the sign of r = a - b against b - a and cannot be fixed without ordering the two: a real ambiguity. With the
    orientation "own minus other" for each (two different mirrors) both hop the same way and the +1 pair is bound as
    well. So P4 depends on this choice.
M4. Products 0, +-2 on one pixel: nothing, for ever.
M5. One tick is NOT a bijection on configurations (single-r rule): two with product +1 on one pixel have no past; two
    with product +1 two links apart have two pasts (two lonely ones, or a +1 pair that has just split). On -1 pairs alone
    it is a bijection.
M6. F: for a pair on one pixel the reflection keeps <v_a, v_b> and the norms in E12, so with q(x) = sum x_i^2 - (sum x_i)^2:
    n(a) = 2 + q_0 - q, <a,b> = -1 + q_0 - q, n(a + b) = 2 + 4(q_0 - q): the pair makes a root again iff q(x) = q(x_0),
    i.e. iff the E8 parts are roots; q changes by -2 p S_j, so the pair lives only on S_j = 0 (hop) or p = 0 (S_j = e:
    no hop). From x = 0: one hop as in D, then p = -2e, E8 parts of norm 6, no root made, frozen at tick 2. So no
    slide and no stretch 1.2612 (P5's guess holds, for another reason: the pair leaves the roots). F depends on where the
    pixel is (the mirrors pass through x = 0); I guess no start pixel gives a pair that lives for ever.
M7. Three on a pixel with all products -1 (a + b + d = 0): "nobody meets" and "reflect in the sum" freeze; "add the
    pairwise terms" gives 2a, 2b, 2d (not roots) and freezes; pair after pair in an order gives the reflection in the
    MIDDLE one's root only (s_a s_b s_d = s_b in an A2): order dependent. So P6 holds (guess).
M8. In D all bound pairs hop in step, so two bound pairs never approach each other; a bound pair runs into a resting
    chronon only if that one sits on its line in T. With "three on a pixel: nobody meets" the pair is caught and
    everything stops.
M9. sigma = <a, u2> is not kept by c (c u2 = theta - u2), so drift classes and the counts (E, Q), which are read with W,
    are not kept even by a lonely chronon. a - b is kept up to c, a + b up to -c; the pair's E12 norms are kept.
M10. Period-3, period-5 roots and +-u2: nothing special under this rule; c^10 is not visible in which pairs hold (guess).
