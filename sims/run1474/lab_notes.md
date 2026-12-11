# Run 1474: the back share at a marking face, straight on, exactly reduced to a line (axis and body diagonal)

Why a second face run: run 1472 (packets in a 72^3 box) was badly set up (see its Slips: the slab was one plane
off centre and the box too small for the back-going part to separate, so no plateau). This is not a second
chase of a remainder: it is the same question with a set-up that can answer it.

## Searched first
As runs 1470 to 1473.

## Tested
A body going straight at a face has no momentum along the face, so its amounts depend only on u (u = z for a
face normal to an axis; u = x + y + z for a face normal to the body diagonal (1,1,1)). The map's walk then is
exactly a walk on the line of u: each third hops u by +1 or -1 by its spin part (on the axis face the x and y
thirds do nothing). Ring of 4096 planes; the body is free on 1201 planes around the start and every amount
found outside is taken off after every tick (WAL-133's marking wall, put in by hand), the same on both sides,
placed mirror-symmetric about the packet's centre. Packet: width 40 planes (in amounts), momentum K = +-0.2 a
axis (and 0.1), on one branch (w = +: phase e^(-iE) a tick; w = -: the mirror branch), summed over the four
inner settings. Read: the share B still on the net at ticks 1500 to 3000 (the back share), the absorbed count,
the drift. Cases: order s = +-, branch w = +-, sign of K; turn 0.3.

## Predicted before (saved before the first run)
1. Exact at every tick: B(s, w, K) = B(s, -w, K) (Pi Kj) and B(s, w, K) = B(-s, w, -K) (Pi).
2. Axis face: all eight equal. Guide: WAL-133's 0.087 on a line for turn 0.3 (its momentum is not recorded
   here, so only the order of size is expected).
3. Diagonal face: two values, B(+) for s * sign(K) = + and B(-) for s * sign(K) = -; they differ, relatively by
   something of the order of K (guide, the cubic). Sign not predicted.
4. So at ONE diagonal face: a body going in and its mirror branch going in the same way (which has the
   opposite momentum) have different back shares, B(+) and B(-), exchanged at the opposite face and when the
   order is reversed.

## Results (computed; `results.json`)
1. Met exactly: at each face and momentum the eight cases give one history (axis) or two (diagonal), equal to
   every printed digit at every recorded tick. The two on the diagonal are s * sign(K) = + and = -.
2. Axis face, K = 0.2: all eight equal; back share 0.3001 (ticks 2000 and 2500 agree to six digits; the packet
   moves 0.539 a tick). K = 0.1: no plateau within 3000 ticks (speed 0.306), not read.
   (On the axis line the x and y thirds do nothing, so the order cannot matter there: that equality is
   trivial; the equality between branches is not.)
3. Diagonal face, K = 0.2 a axis: s K = -: speed 1.450 a tick in u, share 0.209667 at tick 600 and 0.209666 at
   tick 1000: back share 0.2097. s K = +: speed 1.030, share 0.3257 at tick 1000 (read once: the arrival is
   over by about tick 750 and the back-going part reaches the other face from about tick 1400; 0.216 at 1500).
   So B(+) is about 0.33 against B(-) = 0.21: they differ, by half as much again. K = 0.1: 0.395 against 0.352
   at tick 1500 (speeds 0.751 and 0.908), read once, no clean plateau.
4. So, at one face normal to a body diagonal, with the order as it stands: of a body going straight in about
   0.33 (or 0.21, by the face's class) is sent back and the rest marked; of its mirror branch going in the
   same way 0.21 (or 0.33). At the opposite face, or with the order reversed, the two are exchanged.

## Failed predictions
- The size: I expected a relative difference "of the order of K". It is 0.55 at K = 0.2 and 0.12 at K = 0.1:
  larger, and growing faster than K. The slower of the two is sent back more, as on the axis (0.30 at speed
  0.54; more at 0.31).

## Slips
- The recorded ticks were fixed before I knew the speeds, so B(+) at K = 0.2 rests on one tick, and K = 0.1 has
  no clean plateau on either face.
- The `B` printed in the log is the share at tick 3000, after the back-going part has met the other face: it
  is not the back share. Use the histories.

## Limits
Straight-on arrival only, one turn (0.3), one width, two momenta; a perfect taker on both sides; the marking
face is put in by hand (WAL-133). The mean over the four inner settings is taken; single inner states were not
looked at. A face normal to (1,1,0) or a general direction was not run. Nothing is said about bodies arriving
at a slant, and nothing about which class of face a horizon of the model has.

## What it is and is not
A computed back share for the borrowed walk at a put-in marking face. It shows that the walk lets a
body-diagonal face tell a body from its mirror branch, with a sign that is (class of the face) times (order of
the thirds). It does not show that any horizon picks one: the eight body-diagonal faces of a closed horizon are
four of each class.
