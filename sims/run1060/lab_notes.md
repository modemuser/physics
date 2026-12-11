# Run 1060: does writing per block remove the taking back? (19 Nov 2026)

Why: box W40. With the step of run 1041 a body writes the forced amount in total, but single sites take back
(negative amounts), the more the flatter the field. A box can be drawn at any level. Paper IV:
records must be coarse. So: sum what is written over blocks of B sites per axis and measure the negative share.

Setup: run 1041's lattice step and packet on 64^3, m = 0.3, uniform field 1e-3 and 1e-5, widths 4 and 8.
Blocks of B = 1, 2, 4, 8, 16 per axis, every offset of the block grid (B = 1, 2, 4) or 8 offsets (B = 8, 16).
Negative share = -(sum of the negative block amounts)/(sum of all).

Prediction, before the run: little help from B = 2 and 4. The pattern has the sign of the four, summed over the
eight links of a site, which is odd in direction: a smooth derivative of the weight over the body, not a
site-to-site flip. I expect the negative share to fall by less than a factor 3 at B = 2, and to vanish only when
the block is about the size of the body (B = 8 for width 4, B = 16 for width 8). If it flips from site to site
instead, B = 2 removes nearly all of it and I am wrong.

## Results: blocks (64^3)

Prediction held in the main: blocks of 2 and 4 hardly help (field 1e-3, width 4: 5.6% at single sites, 5.4% for
blocks of 2, 4.6% for 4; field 1e-5, width 8: 22%, 22%, 21%). The pattern is smooth over the body, not a
site-to-site flip. Wrong in one point: I expected it to vanish for blocks the size of the body; blocks of 16
still leave 0.6% (1e-3, width 4) and 11% to 36% (1e-5). Coarse records do not remove the taking back.

## Results: the split by hand (`split1060.py`, 32^3, width 4)

Per link, with c = conj(amplitude at this end) x (amplitude from the other end), w2 = |amplitude from the other
end|^2, chi the sign of the four:
  mass-angle part  = mu' x ( -cos^2(theta) Re c + chi sin(theta) cos(theta) (sin(mu) Im c - cos(mu) w2) )
  dwell-angle part = theta' x chi x ( cos(mu) Im c + sin(mu) w2 )
The sum agrees with run 1041's code to 1e-9 at fields 0.02, 1e-3, 1e-5.
- My mistake, said to us before the check: "the clock part is clean". The mass-angle part is smooth but writes
  MINUS half of the total at every field (-0.504, -0.500, -0.500): mu = m x ruler grows with the field. The
  dwell-angle part writes +1.5 of the total. (For a body at rest the forced amount is m; -N/L x m L' = -m and
  -(N/L)' x m L = +2m; the packet here has -0.5 and +1.5.)
- The dwell-angle part alone has negative share 3.5e-4, 3.6%, 154% at the three fields; theta' = 6.9, 31.6, 316.
  Every term that grows in a flat field carries theta'.

## Results: the limit against width and field (`limit1060.py`, 64^3, m = 0.3)

Negative share of what single sites write:

| width | 1e-2 | 1e-3 | 1e-4 | 1e-5 | 1e-6 |
|---|---|---|---|---|---|
| 4  | 3.2e-3 | 5.6e-2 | 0.39 | 1.7 | 6.0 |
| 6  | 1.6e-4 | 8.3e-3 | 0.10 | 0.61 | 2.5 |
| 8  | 1.8e-6 | 8.3e-4 | 2.5e-2 | 0.22 | 1.1 |
| 10 | 0 | 0 | 2.3e-3 | 6.2e-2 | 0.44 |

- No prediction was written for this part; it is a map.
- It is a threshold, not a slow fall: a body of width 10 takes back nothing at all at fields of 1e-3 and above;
  width 8 has 2e-6 at 1e-2. Below the threshold the share rises as the field goes flat, by a factor 3 to 30 per
  decade.
- No clean power law in width or field comes out of these 20 numbers. Width 10 has 47% of its weight in the mode
  k = 0 on this grid, so it is at the edge of what 64^3 carries (run 1041's widths that failed had 73% and 96%).
- So: "a bit is not erased" holds at every single site for a body wide enough in a field strong enough, and
  fails below a threshold that moves to weaker fields as the body gets wider. At a flat field it always fails.

## Fourth part: writing once per pair of steps (`pair1060.py`)

State it as a limit AND keep hunting; "if it's not the angle, it must be kind of like its local
tick rate". The limit is now in ticking.tex. The hunt: in the adopted step of run 1023 (one dimension) the
dangerous term of the amount is sg x (slope of clock/ruler)/sin(theta) x od, with sg = +1, -1 in turn. sin^2(theta)
is linear in the field (about 4U): a rate. If a site writes once per pair of steps (one beat), the two signs meet
at the same site.

Setup: one dimension, uniform field given from outside (no back-reaction), m = 0.2, packets of width 20 and 40,
at rest (p = 0) and moving (p = 0.3), fields 1e-2 to 1e-6. Negative share of the amounts at the sites: per step,
and per pair of steps (the two amounts at one site added).

Prediction, before the run: at rest the pair sum removes the negative amounts almost entirely (drop by orders of
magnitude). Moving: a remainder stays, of the order of the body's shift in one step over its width times the
per-step value.

### Result (one dimension, uniform field from outside, 64 steps)

Negative share of what the sites write, per step and per pair of steps:

| body | field | per step | per pair (+ then -) | per pair (- then +) |
|---|---|---|---|---|
| rest, width 20 | 1e-2 | 2.5 | 4e-7 | 4e-7 |
| rest, width 20 | 1e-4 | 29 | 5e-3 | 5e-3 |
| rest, width 20 | 1e-6 | 295 | 0.49 | 0.49 |
| rest, width 40 | 1e-2 | 1.2 | 1e-19 | 1e-19 |
| rest, width 40 | 1e-4 | 16 | 1e-7 | 9e-8 |
| rest, width 40 | 1e-6 | 167 | 1.4e-3 | 1.4e-3 |
| p = 0.3, width 20 | 1e-4 | 3.1 | 1.2e-2 | 5e-28 |
| p = 0.3, width 20 | 1e-6 | 35 | 0.98 | 0.63 |
| p = 0.3, width 40 | 1e-4 | 1.3 | 5e-6 | 9e-30 |
| p = 0.3, width 40 | 1e-6 | 17 | 0.12 | 8e-28 |

- Prediction for a body at rest held: five to twenty orders of magnitude less taken back.
- Prediction for a moving body was wrong in direction: I expected a larger remainder than at rest. With the pair
  taken as (- then +) the moving body takes back nothing to rounding at every field but the weakest with the
  narrow packet; with (+ then -) a small remainder stays.
- The sharp term (the one with 1/sin(theta)), summed over its absolute value at the sites and divided by the total:
  per step it grows without bound as the field goes flat (6, 19, 59, 187, 590 for rest, width 20); per pair it
  stays at 1.9 to 2.5 (rest) and 1.2 to 3.0 (moving). So in the pair the 1/sqrt(U) cancels and what is left is
  finite and of the size of the total.
- Limits of this test: one dimension; the adopted step, not the quaternion step; a uniform field given from
  outside, no slope, no field of the body's own; the packet is built as a steady state of the pair of steps; the
  two amounts are added at the same site index although the amplitudes have moved one site in between.
- Not done: three dimensions; a field with a slope; joined to the rule in time (a source written at every second
  step; `Tick.parity_closed` says the events of one parity evolve by themselves, which may fit or may clash).

## Fifth part: the pair writing in three dimensions, with a slope, and joined (`pair3d1060.py`)

Yes, test it. Three tests on run 1023's three-dimensional adopted step (128^3, m = 0.3, width 7):
- A. Uniform field from outside, fields 1e-2 to 1e-5, body at rest and moving with p = (0.3, 0, 0); 16 steps.
- B. Field with a slope across the body, U = U0 (1 + 0.3 (x - centre)/width) kept above U0/4, U0 = 1e-3 and 1e-4.
- C. Joined to its own field by the rule in time (run 1023's "lone", coupling 0.3, background 0.02 and 0.002, 60
  steps): C1 the source written at every step as before, pair sums only measured; C2 the source written once
  per pair: the sum of the two amounts, at the second step of each pair.
Negative share = -(sum of negative amounts at the sites)/(sum of all), per step and per pair.

Predictions, before the run:
- A: as in one dimension, the pair takes back at least three orders of magnitude less than the single step.
- B: with a slope the cancelling is less complete; at least two orders less.
- C1: at least two orders less. C2: the field read at the body stays within 1% of C1's and nothing grows; I am
  not sure of this one, since writing at every second step feeds only one parity of events.

### Results (128^3, width 7, m = 0.3)

A, uniform field from outside. Negative share per step / per pair (+ then -) / per pair (- then +):
- at rest: 1e-2: 1.6 / 2.3e-5 / 1.1e-5; 1e-3: 6.1 / 1.6e-3 / 1.3e-3; 1e-4: 20 / 2.0e-2 / 1.9e-2; 1e-5: 66 / 0.22 / 0.21.
- p = 0.3: 1e-2: 0.37 / 1.4e-9 / 6.0e-5; 1e-3: 2.0 / 2.7e-5 / 9.3e-3; 1e-4: 7.0 / 0.15 / 6.3e-3; 1e-5: 23 / 0.85 / 0.51.
B, slope across the body (30% of the field per width), at rest: 1e-3: 6.5 / 4.5e-3 / 3.5e-3; 1e-4: 22 / 2.7e-2 / 2.7e-2.
C, joined to its own field (coupling 0.3, 60 steps):
- background 0.02: per step 0.62, per pair 3.3e-7. Writing once per pair (C2): total 0.37852 against 0.37858, field
  at the body at the end 0.020764 against 0.020761, field between 0.02000 and 0.02102 (C1: 0.02000 and 0.02101).
- background 0.002: per step 2.3, per pair 2.9e-4. C2: total 0.38862 against 0.39096, field at the body at the
  end 0.002753 against 0.002756; the field never goes below the background (C1 dips to 0.00199).

Against the predictions:
- A (at least three orders): holds at rest down to 1e-4; fails at 1e-5 at rest (2.5 orders) and for the moving
  body at 1e-4 and 1e-5 (1.5 to 3 orders, depending on the pairing).
- B (at least two orders): holds, about three orders.
- C1 (at least two orders): holds, four to six orders. C2 (field within 1%, nothing grows): holds, 0.02% and 0.1%.

What it means:
- The pair numbers are close to what the quaternion step of run 1041 gives per single step (width 8, field 1e-5:
  22% there; width 7 here: 21.5%; field 1e-3: 0.083% there, 0.16% here). The pair removes the part that goes back
  and forth in time; what is left is the standing pattern mapped in the third part. The very large gains in one
  dimension came from the width of those bodies (20 and 40 sites).
- Writing once per pair is a workable rule: joined to its own field it gives the same field to 0.02% and 0.1%,
  is stable over 60 steps, and keeps the field at or above the background.
- Open: how fast the standing remainder falls with width (one dimension, per pair, at rest: width 20 gives 4e-7,
  2e-4, 5e-3, 4e-2, 0.49 at fields 1e-2 to 1e-6; width 40 gives 1e-19, 4e-12, 1e-7, 4e-5, 1.4e-3). No law fitted.
