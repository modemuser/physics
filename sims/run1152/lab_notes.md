# Run 1152: paper III's rule in time on the closed world

The rule (Tick.lean, tickStep; paper III eq. time):
   tau(t+1) = 2 (1 - k) avg(tau(t)) - tau(t-1),     eta(t+1) = 2 avg(eta(t)) - eta(t-1) + 2 k avg(tau(t)).
Same closed lattice as runs 1150, 1151 (20^3, the matter's set of 2000 cells). Cases A (one cell, k = 0.5) and
B (five cells).

## By hand, before the run
Hopping is tau <- M tau with M = (1 - k) avg; its late state is M's top pattern phi, M phi = (1 - Gamma) phi.
The rule in time is tau(t+1) + tau(t-1) = 2 M tau(t). On phi it gives tau = a(t) phi with
a(t+1) + a(t-1) = 2 (1 - Gamma) a(t): a = A cos(theta t), cos(theta) = 1 - Gamma, theta^2 ~ 2 Gamma.
So: the same shape in space as hopping, a swing in time instead of a decay.
Rate of swelling omega-dot/alpha = theta tan(theta t): its SQUARE is 2 Gamma tan^2(theta t): the square goes as the
matter, which is Friedmann's scaling. In empty cells lap(omega) = 2 Gamma alpha as for hopping, so the energy
equation's left side is 12 h^2 - Gamma alpha/(2 omega^5) = Gamma [ 24 tan^2(theta t) - alpha/(2 omega^5) ] (to leading
order): both terms now of the same order in Gamma. Not zero at all times: zero once, near theta t = 0.42 for a
start with alpha = 1/2 at rest.

## Predictions
W1. Started in the pattern phi at rest (tau(0) = phi/2-scaled so alpha = 1/2 far away, tau(1) = cos(theta) tau(0)):
    tau(t, x)/tau(0, x) is the same in every cell (spread below 1e-8) and equals cos(theta t) with
    cos(theta) = 1 - Gamma, Gamma from hopping (to 1e-8).
W2. omega-dot/alpha (centred over two steps) is the same in every cell and equals sin(theta) tan(theta t)/... to
    leading order theta tan(theta t) (within 1%). At the same phase theta t = 0.5 its square in case B over case A
    is Gamma_B/Gamma_A within 1%.
W3. Energy equation's left side in empty cells: negative at first, zero near theta t = 0.42, positive after.
    The rate over the rate that equation would need is sqrt(48 omega^5 tan^2(theta t)/alpha): passes one there.
W4. The free share reaches zero at t = pi/(2 theta) and goes negative after it (the known fault of the rule's
    swings: a tick made from a bit).
W5. Started uniform and at rest (alpha = 1/2 everywhere at steps 0 and 1) instead: omega-dot/alpha is NOT the same
    in every cell, and the spread does not die (the rule keeps its energy, nothing damps the other patterns):
    spread over the empty cells at theta t = 0.5 above 1% of the rate.

## First pass: my preparation was impure
Means as predicted (tau/tau(0) = cos(theta t) to six figures; omega-dot/alpha = theta tan(theta t) to 0.03%), but the
spread from cell to cell was 1e-3 to 1e-2 in tau and up to 20% in the rate, and the energy equation's left side
ranged over +-2e-2, a hundred times the size it should have. Cause: M = (1 - k) avg links the two halves of
the set, so with the top pattern phi+ (factor 1 - Gamma) comes a twin phi- (the same with the sign flipped on one
half, factor -(1 - Gamma)), and the late hopping state holds both. Second pass: phi+ taken as
s(t) + s(t+1)/(1 - Gamma) from two consecutive hopping steps. Predictions unchanged.

## Results (second pass; wave1152.py)
W1. Held: tau(t, x)/tau(0, x) the same in every cell (spread 2e-11 to 2e-10 in A, 1e-12 to 7e-12 in B); equal to
    cos(theta t) to five figures and better (A at theta t = 1.21: 0.354465 against 0.354525, the pattern itself
    is right only to 2e-8).
W2. Held, with one tolerance of mine too tight: omega-dot/alpha the same in every cell (spread 1e-12 to 2e-9) and
    over theta tan(theta t) = 1.00003 to 1.00018 (A), 0.99965 (B). theta^2/(2 Gamma) = 1.00004, 1.00018.
    Square of the rate at "theta t = 0.5", B over A: 5.04 against Gamma_B/Gamma_A = 4.89 (3%; I said 1%). The
    steps are whole, so the phases were 0.5000 and 0.5067, and tan^2 differs by 3.1% between them.
W3. Held: the energy equation's left side in empty cells is negative at first, crosses zero near theta t = 0.42
    (rate over the needed rate 0.984 in A, 0.976 in B at the nearest steps) and is positive after; the rate over
    the needed one goes 0.18, 0.39, 0.59, 0.98, 1.35, 4.0, 27.
W4. Held: the free share passes zero at pi/(2 theta) (75.4 and 34.1 steps) and goes negative.
W5. Held: from a uniform start at rest the rate ranges over the empty cells from -0.10 to +0.15 (A) and -0.31 to
    +0.31 (B), twenty times the pattern's own rate; nothing damps it.
Lean: ClosedWorld.swing, swing_on_pattern, swing_rate.

## What it means
On a closed world the rule in time and hopping share the pattern in space and differ in time: hopping decays
at Gamma, the rule in time swings with cos(theta) = 1 - Gamma, theta^2 = 2 Gamma. So under the rule in time the
SQUARE of the rate of swelling goes as the matter: Friedmann's scaling, which hopping did not have. In the pure
pattern the rate is the same in every cell (the count-down's condition).
It is still not Friedmann's equation: the rate is theta tan(theta t), it grows, the energy equation is met at one
moment (theta t near 0.42 from a start at rest) and not kept; and the swing carries the free share through zero
in a finite time, which is the rule's known fault. From a start that is not the pattern the rate is nowhere
near alike from cell to cell, for ever: the rule keeps its energy and has no way to settle.
So three laws for the bit share in empty space while it changes:
   hopping        lap(omega) = 2 omega-dot                 rate ~ matter
   rule in time   lap(omega) = omega-ddot                  rate^2 ~ matter, but accelerating and not kept
   energy eq.     lap(omega) = 48 omega^5 (omega-dot/alpha)^2    rate^2 ~ matter (Friedmann)
Not done: a rule that gives the third.
