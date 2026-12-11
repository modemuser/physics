# run2142: predictions, written BEFORE the scripts were written or run (7 Dec)

## The coordinator's (verbatim)
"Arm A: two sources that differ only in the dropped coordinates now give different plates, because the hop's size
depends on <x, delta>. So a dropped coordinate shows, but as a stretch growing about 1.26 a tick, not as a steady
picture. Arm B without the move: reversible, counts kept, no freeze. A one-pixel change spreads in a cone and does not
heal. Whether a change travels differently by its <root, u2> I do not predict. Arm B with the move: reversible, but the
E8 parts leave the 240 roots within a few ticks, as in arm A."

## Mine (by hand)
Arm A (the full hop; one tick is LINEAR on (a, x): a1 = L a (the eight reflections), p = sum_(k != j) x_k - <a1, theta>,
a = a1 + p theta, x_j += p):
A0. In the frame that turns with the links the product of t ticks is P^t W_12^t, P = s10 s11 s12 the links' turn
    (n1 -> n2 -> n3 -> n4 -> n1), W_12 = s12 s11 s10 s9 c8 E12's Coxeter turn. So four ticks = W_12^4 exactly.
A1. Each hop is an involution, the tick has an exact inverse (integer matrix, determinant +-1).
A2. a.a + q(x) = 2 kept, q(x) = sum x_k^2 - (sum x_k)^2; the E8 part is a root exactly while q(x) = 0; some stay roots
    for ten to twenty ticks, none past about 30; growth 1.2612 a tick from about tick 35.
A3. Sources differing by k in ker(pi) show differently from tick 1 or 2 (the first tick whose link has <k, n_j> != 0);
    the difference of the plate paths is linear in k, pi X M_t (0, k), and injective on ker(pi) (rank 2) within 4 ticks.
    But the full hop is NOT translation invariant: its mirrors pass through x = 0, so the plate has a centre.
A4. No period, no loops, no steady drift: one growing line. In the turning frame the growing line's link content is
    turned every tick, so on the plate I expect a growing jitter of period 4 (not smooth), with most of the growing
    line in the dropped lattice time T (CRY-1572: common speed 0.148). The bounded part is quasi-periodic (not 60).
Arm B-still (put-in):
B1. Reversible (each tick is its own inverse), counts kept, W drops out exactly.
B2. The orientation matters decisively. If head = tail + d_j with the links' own directions (layout (i): +e1, +e2,
    -e1, -e2) and run 2139's partition, the even pixels are always the tail: pixels of parity (odd, odd) never change,
    the plate is a three-layer feed-forward, all periods are short and a change reaches at most 2 pixels: the
    coordinator's "no freeze" and "spreads in a cone" FAIL there. If the actor is always the +e neighbour (truly one
    way on the plate), a change spreads only into the quadrant (-e1, -e2), 1/2 pixel a tick per axis, never heals at
    the changed pixel, never reaches the other three quadrants (until it wraps).
B3. Uniform plate (root a) with one pixel c, <a, c> = +-1: everything stays in the A2 of a and c; as chronons (lines)
    it is a three-state rule x <- -(x + h) mod 3, linear over F_3: the disturbance is a Pascal triangle mod 3
    (Sierpinski), its front smooth at 1/2 pixel a tick one way, its inside not a compact carrier. <a, c> = 0: invisible.
B4. No dependence on <root, u2> or on the bit beyond chance (W drops out); what matters is the product of the changed
    root with its neighbours.
Arm B-move (put-in): the hop twice is NOT the identity (the mover leaves its actor); a' is a root iff p = 0 or
<x, n_j> = 0 (a'.a' = 2 - 2 p <x, n_j>); a dropped coordinate shows at the first meeting: p changes by -<k, n_j>.
