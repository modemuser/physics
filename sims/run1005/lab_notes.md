# Run 1005: the always-move lattice of the tower (every site is space) (2026-11-15)

There are no half ticks. Paper I's hop (stay or move, chances 1/4, 1/2, 1/4 per axis) is two
elementary ticks; in an elementary tick every axis moves by exactly +-1. Take the finer lattice as the real one and
every site as space ("option 2"). That is the body-centred lattice of runs 185b-191 and 933, which the tower calls
"the real BCC lattice"; the stay-or-move hop came in with run 942 to remove parity copies.

## The model tested

Sites: points of Z^3 whose three coordinates have the same parity; eight neighbours at (+-1, +-1, +-1).
Field u(t, x) at every site and every tick, far value 1 (tau = 2 alpha). Rule, one tick:

    u(t+1, x) = 2 (1 - k(t+1, x)) * mean of u(t, .) over the eight neighbours of x  -  u(t-1, x)

A node's new value is twice the mean of its neighbours minus its old value; matter takes the share 1 - k.
The rule joins only events (t, x) with the same parity of t + x: two sheets, A (even sites at even ticks) and B.
For matter fixed in time a time-independent u is a fixed point exactly when u = (1 - k) mean u, which is run 933's
`BCCSteady.ticks`.

Proven static values (Lean, `Extended934.two_cells`, `adjacent_pair`), with G(0) = 1.3932039297 (Watson's BCC
integral) and Q_s = 2 k_s * mean of u over the neighbours of s:

    one site, k = 1/2:                 Q = 2/(1 + G(0))  = 0.835700
    two adjacent sites, k = 1/2 each:  Q = 1/G(0)        = 0.717770 each

## By hand, before any run

1. Everything that moves at every tick stays on its sheet. Only a thing that stays at one site (paper I's matter
   cell) touches both sheets, each every other tick.
2. A body in a world without "stay" can be at rest only by going back and forth between two neighbouring sites, one
   even and one odd: it occupies a link. This would be the reason for "matter spans two cells; light one". Such a
   zigzag sits on an even site at even ticks and an odd site at odd ticks, so it acts on sheet A only, and on sheet A
   it is, tick for tick, the static adjacent pair.
3. In a periodic box the rule has no growing mode except a uniform drift (mode equation A(t+1) + A(t-1) = 2 c A(t),
   c = cos qx cos qy cos qz, growth only at |c| = 1). The growing alternating modes of the three-term rule need corner
   values that grow in space.

## Predictions (written before the runs)

P1 Matter at rest (ramp 60 ticks, then to tick 220):
   a. one fixed even site, k = 1/2: Q -> 0.835700 on both sheets (each sheet meets it every other tick).
   b. one fixed odd site: the same.
   c. two fixed adjacent sites, k = 1/2 each: Q -> 0.717770 each, both sheets.
   d. zigzag at rest (k = 1/2 at s on even ticks, at s + (1,1,1) on odd ticks): sheet A as c, Q -> 0.717770 each;
      sheet B stays exactly uniform.
   Expected accuracy 1e-4 or better.
P2 Smooth blob on all sites (sigma = 3 sites, sum of k = 1), v = 1/3 and 3/5: both sheets carry the same field to
   about 1e-3; ahead = behind once the centre is shifted by a constant; side / ahead = 1/sqrt(1 - v^2) to about 0.1%.
P3 Point matter in motion:
   a. one fixed-type site jumping two sites at a time along an axis (v = 1/3): fails as in runs 984-990: Q swings by
      several per cent, a wake of short waves, ahead and behind differ by more than 1% after any shift. But bounded.
   b. zigzag walker (k = 1/2 at the one site it occupies; x steps +,+,- for v = 1/3 and +,+,+,+,- for v = 3/5; y and z
      alternate): sheet B exactly untouched. On sheet A I expect short waves at the period of the step pattern and a
      swinging Q, with the mean far field about right (ahead = behind after a shift, side factor within a few per
      cent). Whether it does better than the jumping site I do not know; my guess is yes, because it never jumps
      two sites and never stays.

Box: 256^3 even sites (512 sites across), 220 ticks, the geometry of run 982 in sites.

## Results

Engine check (`check1005.py`, 20^3): with matter on both kinds of site, two ticks are one step of the kernel,
E(t+2) + 2 E(t) + E(t-2) = 4 (1 - kE) up((1 - kO) down E(t)), residual 2e-15.

Full runs (`bcc1005.py`, table in `report1005.txt`).

P1, matter at rest. All four held, to the six digits printed.
- one fixed even site: Q = 0.835700 on each sheet, at every second tick (0 in between). Proven 0.835700.
- one fixed odd site: the same with the sheets exchanged.
- two fixed adjacent sites: Q = 0.717770 each, every tick, both sheets. Proven 0.717770.
- zigzag at rest: sheet A 0.717770 each tick; sheet B untouched, deviation exactly 0. Far field r U = 0.9137 against
  (2/pi) * 2 * 0.71777 = 0.9139.

P2, smooth blob on all sites. Held.
- v = 1/3: the two sheets agree (r U = 1.13545 and 1.13546 at 64 sites); ahead = behind to 1e-5 once the centre is
  shifted by 0.334 sites on sheet A (predicted: v, the matter being read on arrival); side / mean = 1.0602 at 64
  sites and rising, against 1.0607. r U = (2/pi) * (Q_A + Q_B) to 0.02%.
- v = 3/5: shift 0.603; ahead = behind to 0.02% at 24 to 48 sites; side / behind = 1.2483 at 48 and 1.2493 at 64
  sites against 1.2500; ahead at 64 sites has not arrived, as in run 982.

P3, point matter in motion.
- a. jumping fixed-type site, v = 1/3: fails, more badly than predicted. Q swings by 215% (predicted: several per
  cent); tau between -0.13 and 1.87. Smoothed over 3 sites: ahead and behind differ by 1 to 5%, the side factor is
  1.03-1.04 instead of 1.061, and the two sheets carry different fields. Bounded, as predicted.
- b. zigzag walker, v = 1/3 and 3/5: sheet B untouched, exactly, as predicted. Q swings by 12% and 10%. Read at
  single points on the axis the field is swamped by short waves (r U between -11 and +27), so "about right" does not
  hold for the raw field. Smoothed over 3 sites it does: at v = 1/3 ahead = behind to 0.06% or better with the
  centre shifted by 0.333 = v, r U = 0.9130 = (2/pi) * 2 * Q to 0.01%, and side / mean divided by the same ratio at
  rest (the walker's mean position is off the axis by half a site) is 1.0592, 1.0601, 1.0604 at 32, 48, 64 sites
  against 1.0607. At v = 3/5: ahead = behind to 0.6% at 32-48 sites, side factor 1.226, 1.232, 1.236 against 1.25,
  still rising. The guess that the zigzag does better than the jumping site was right.
- Not predicted: why the raw axis field is so rough. A point that hops +-1 on every axis at every tick moves at
  exactly the field's speed along each axis, so along an axis it keeps pace with what it emits.

Readings.
- The always-move lattice has the proven statics, carries smooth moving matter, and its two sheets never mix.
- A thing that moves at every tick lives on one sheet. At rest it is a zigzag over two neighbouring sites and has
  exactly the field of two adjacent cells. A thing that stays at one site touches both sheets.
- If matter is made of things that always move, the second sheet is never touched: the world is one sheet, the
  events (t, x, y, z) with all four numbers of one parity, and every site is used at every second tick.
- A body still has to be spread over several sites, as in run 990: a point zigzag radiates short waves.

Not done: a smooth body living on one sheet only (it is the blob run read on sheet A, since the sheets do not mix);
time-averaged readings; the Lean statement that the rule's fixed points are `BCCSteady`.
