# run2135 brief: gravity as a carry — eight links as sigma-delta streams (7 Dec, discussion)

Not started.

## Idea (discussion)
Run 2131 Part A: integer counts on eight links reach Newton and the 1PN perihelion with force error 1/K, but
need K ≈ 2^16..2^20; at K = 64..1024 every link reads 0 (the weak field is less than one count a tick).
Reading: the field is not lost below the count; each link keeps a remainder and fires one whole count when
it fills (sigma-delta modulation, textbook; the modem's modulation half run as a stream):

    r_{t+1} = r_t + K φ_t − b_t,   b_t = floor(r_t + K φ_t) ∈ Z,   (1/T) Σ b_t → K φ, error ≤ 1/T.

Gravity is then a carry over many ticks, where the other forces are single events (one root exchanged a
meeting). Its weakness would be one over the ticks needed to fill a count: a lead only, not fitted to G.

## Searched first
- WAL-134 (old map, proven; second read "weaker than claimed"): THE CARRY RULE: a counter gains a(t) and
  sends a one when it reaches one; count of ones = floor(running sum), never ahead, never a whole one behind;
  the tape's ones plus the remainder kept inside give the running sum exactly. This run uses it on the
  eight links of a body: new relative to WAL-134 is its use for the gravitational field and orbits.
- CRY-1389, CRY-1452 (batch 22): Halton dither IN SPACE on a BCC walk: bending wrong size or sign. That was
  spatial dither on a lattice; here the carry is in TIME on each link, no lattice. Say how they differ.
- run 2131 (resolution 1/K, the B-φ-N source rule = D2 to ε²), runs 2128–2130 (D2 is Einstein at 1PN,
  keeps momentum, no preferred frame).

## Tested
Run 2131 Part A with K = 64 fixed and each of the eight links a carry stream (remainder kept per link),
one body plus a test body; then two bodies under B-φ-N. Vary ticks per orbit T (dt) at fixed K.

## Predictions
1. Newton's force and the 1PN perihelion reached; error falls as 1/T (ticks per orbit), not 1/K; K = 64
   enough where run 2131 needed 2^16..2^20.
2. Momentum kept exactly as an integer count, remainders counted in the total.
3. A jitter at the tick rate the orbit does not see: report its spectrum and size (no size predicted).
If 1 fails, gravity needs many counts a tick after all and the carry reading is dead.

## How
Small probe first, time it, extrapolate; dashboard.html + progress.json live; one round; lab notes:
searched, tested, predicted (verbatim), results, slips, limits; label textbook / our reading / new to us.
