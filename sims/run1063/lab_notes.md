# Run 1063: the quaternion step joined to its own field: momentum and what is written (19 Nov 2026)

Why: on 19 Nov we : exact momentum is not negotiable; everything exact in the end; if two things clash, change the
structure. Runs 1015 and 1062: momentum is exact when a body writes its single amount at every step; the adopted
step then takes back in turn, because its dwell is +theta at one step and -theta at the next. The quaternion
step of runs 1040 and 1041 (each four turned by itself) carries that sign in the four of the link, not in the
parity of the step: the two halves act at the same step. Run 1041 found nothing going back and forth in time,
but only in a field given from outside.

Setup: run 1041's step on 64^3, m = 0.3, packet of width 5 at rest, joined to the rule in time
U(t+1) = 2 avg U(t) - U(t-1) + 2 g s(t), g = 0.3, s the single amount of every step. The field starts as a
uniform background (0.02 and 0.002) plus a smooth bump (height 20% of the background... see script, width 6,
8 sites from the body along x) so that momentum moves. 80 steps. Momentum along x: body by the Fourier
derivative, field as in run 1015, -(1/2g) sum U(t+1) D U(t), both counted after the step.

Predictions, before the run:
- Q1. Total momentum constant to better than 1e-8 of the largest momentum the body gains.
- Q2. The total written per step does not alternate: step-to-step change under 1%.
- Q3. The field and the amplitudes stay smooth: share at wavelengths under 4 sites does not grow.
- Q4. Negative share of what is written: small, of the size of run 1060's standing remainder (about 1e-3 at
  0.002 for this width, much less at 0.02), and not alternating.

## Results (64^3, width 5, 80 steps)

| background | momentum the body gains | total changes by (of that) | negative share, mean / largest | rough field / amplitudes at the end |
|---|---|---|---|---|
| 0.02 | 5.9e-4 | 1.9e-11 | 1.7e-5 / 2.6e-4 | 5.6e-12 / 4e-17 |
| 0.002 | 6.3e-5 | 3.3e-10 | 1.4e-3 / 1.4e-2 | 1.1e-12 / 1e-17 |

- Q1 held: momentum of body plus field constant to 2e-11 and 3e-10 of what moves, with the single amount
  written at every step.
- Q2 FAILED as stated. The total written per step is 0.39 to 0.49: it wobbles by up to 23% from one step to the
  next (mean change 9%), with no fixed period of two (0.387 0.486 0.391 0.448 0.445 0.399 0.473 ...), the same
  size at both backgrounds, and dying down (0.10 at step 20, 0.04 at step 40). It is never negative and does not
  grow as the field goes flat, so it is not the +10, -8 in turn of the adopted step (run 1015). My reading, not
  checked: ringing of the packet, which is not a clean state (its momentum at the start is -0.006, the slanted
  reference vector noted in run 1049).
- Q3 held for 80 steps: nothing at short wavelengths above 1e-11. The field's share there does rise, from 5e-13
  to 6e-12 (0.02) and from 2e-14 to 1e-12 (0.002). Too small and too short to call; a longer run is started.
- Q4 held: negative share 1.7e-5 and 1.4e-3 on average, the size of the standing remainder of run 1060, and
  falling with time (0.002: 1e-3 at step 20, 1e-4 at step 39).

So the quaternion step, writing its single amount at every step, keeps momentum to rounding and does not take
back in turn. What it still takes back is the spreading remainder. Limits: one body beside a field bump, 80
steps; no second body; the wobble not explained; its law has sqrt(ccc^2 + sss^2) where the adopted step has
ccc + sss.

## Long run (background 0.002, 400 steps)

- Momentum: the total changes by at most 3.3e-10 of what the body gains, over all 400 steps.
- Short wavelengths: the amplitudes stay at 1e-17 to 2e-17 throughout (the rules of run 1062 that were unstable
  went from 1e-21 to 1e-8). The field's share wanders between 2e-13 and 1e-11 (2e-13, 2e-13, 8e-13, 3e-13, 2e-13,
  3e-12, 1e-12, 1e-11 at steps 49 to 399): no steady growth by orders, but a slow rise I cannot exclude. By step
  400 the waves from the bump have gone round the box of 64 sites several times.
- Written per step: 0.39 to 0.48, wobble up to 18% from step to step, still there at the end (so "dying down"
  in the first note was too quick: the wobble does not go away in 400 steps). Never negative in total.
- Negative share at single sites: mean 3e-4 over the run, zero to rounding at many of the later steps.

No instability seen. The rule should be found, not decided: "we are forced into one read, write
rule". Next on this line: the quaternion family scanned against the requirements (exact momentum, no negative
amount, the mass and ruler laws, whole ticks on eight links).
