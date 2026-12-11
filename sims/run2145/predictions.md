# run2145: predictions, written BEFORE run.py was written or run (7 Dec)

## The coordinator's (verbatim)
"The ladder is closed. The reflections come from a finite group, so the 'runaway' returns to the starting pair after a
whole number of days. No resting pair reaches the light pair +-u2 in one reflection that keeps the sum. Some reach a
period-3 or period-5 pure root. A reversible assignment of all 63 resting pairs to pure-tone pairs is impossible with
one root a chronon, because there are only 14 pure lines. The rung reached does depend on the drift classes. I do not
predict a clean threshold."

## Mine (by hand, before any code)
P1. Pure roots: 2, 6, 20, none steady only. The 26 of period 3 and 5 have sigma = 0 (run 2139: "26 do not drift at
    all"), so 13 of the 63 resting lines ARE pure lines already; the question is about the other 50.
P2. One reflection to light: never. sigma(s_c u2) = 2 - <u2,c>^2 is 2, 1 or -2, never 0. Two reflections: every resting
    root (the stabiliser of u2, W(E7), is transitive on the 126 roots orthogonal to u2).
P3. A resting non-pure root reaches a pure root p in one reflection iff <a, p> = +-1. Guess: every one of the 100
    reaches some period-5 root; not all reach a period-3 root (DECK-PLAN: the electron reaches none).
P4. Best single reflection: guess it sends at most about 10 of the 50 non-pure resting lines onto pure lines.
P5. No element of E8's Weyl group that commutes with W (or sends W to a power of W) moves a non-pure line to a pure
    line: the pure roots are exactly the roots in W's eigenspaces of period 2, 3, 5, and such an element keeps them.
P6. The held ladder, opposite pair: s_theta fixes every root with <., theta> = 0, so 'reflect on bit ticks' is
    a -> s_theta W a on EVERY tick (except the one tick where W a = +-theta, |bit| = 2, which the engine leaves).
    s_theta W = the product of the eight simple reflections = E8's own Coxeter element C, order 30, C^15 = -1.
    So: closed; in the turning frame the pair is swapped after 15 ticks and back after 30 = one day. Read at tick 0
    (W^(-t) C^t a) the period divides 30. Rungs: one per bit tick, between 6 and 30 a day.
P7. With the hop, an isolated opposite pair hops by +g and -g on its first bit tick and is two pixels apart: the real
    ladder of ONE isolated pair is short (guess 0 or 1 reflections, then they are apart for good or meet again
    periodically without firing). The holodeck's chain needs a neighbour pair on every pixel.
P8. Drift: one firing changes (sigma_1, sigma_2) by (-k, +k), k = g <c, u2> with c = W^(-t) theta. If <theta, u2> != 0
    the relative drift changes by 2 at a firing. Whether a firing happens depends on the drift classes; I expect a
    selection rule (|sigma| <= 2 forbids some), not a threshold in sigma_1 - sigma_2.
