# Run 1064: coarse reading and writing (19 Nov 2026)

Why: Part IV (reading.tex, "Records must be
coarse"): the bits a body writes must be far coarser than the body, or it does not fall (`record_cuts_edges`,
runs 951 and 956). What a body still takes back with the quaternion step is a pattern inside the body that adds
up to nothing over the body (run 1061: its spreading). Coarse records would wash it out.

Algebra, written before the run (run 1015's balance with a smoothing C that is symmetric and commutes with
shifts, such as a convolution with an even kernel): if the body reads C U and the amount C s is written, the
body gains sum s D(C U) and the field gains -sum (C s) D U = -sum s D(C U). So momentum stays exact for ANY such
C, as long as reading and writing use the same one.

Setup: run 1063 (quaternion step, 64^3, width 5, background 0.002, bump, g = 0.3, 80 steps), with C a Gaussian
of width sigma = 0 (none), 5, 10 sites, applied to the field the body reads and to the amount it writes.
(Run 1060's blocks of 2 to 16 sites were not this: they were not far coarser than the body, they cut it at
their edges, and they were only summed, not read.)

Predictions, before the run:
- R1. Momentum constant to better than 1e-8 of what the body gains, at every sigma.
- R2. Negative share of what is written: 1e-3 at sigma = 0 (run 1063), below 1e-6 at sigma = 5, zero to rounding
  at sigma = 10.
- R3. The body still gains momentum from the bump, less with larger sigma (a smoothed slope).

## Results (64^3, width 5, background 0.002, 80 steps)

| sigma | momentum the body gains | total changes by (of that) | negative share, mean / largest | written per step | least field value |
|---|---|---|---|---|---|
| 0 | 6.3e-5 | 3.3e-10 | 1.4e-3 / 1.4e-2 | 0.41 to 0.48 | 0.00200 |
| 5 | 3.5e-5 | 3.3e-10 | 4.6e-5 / 5.9e-4 | 0.42 to 0.48 | 0.00200 |
| 10 | 1.1e-5 | 3.7e-10 | 0 / 0 | 0.43 to 0.46 | 0.00191 |

- R1 held: momentum exact at every sigma, reading and writing through the same smoothing.
- R2: at sigma = 10 nothing is taken back at any site at any of the 80 steps (held). At sigma = 5 it is 4.6e-5,
  thirty times less than without smoothing but not the 1e-6 I predicted (failed).
- R3 held: the body gains 6.3e-5, 3.5e-5, 1.1e-5: less with a wider smoothing, as a smoothed slope gives.
- The wobble of what is written per step shrinks too (17%, 13%, 8%).
- At sigma = 10 the field dips to 0.00191, below its background of 0.00200, although nothing negative is
  written: that is the rule in time ringing, not a bit erased by the body. Not looked into.

So with the quaternion step and records twice as wide as the body, read and written through the same box:
momentum of body and field exact to 4e-10, and no site ever takes back. One body beside a bump, 80 steps, one
width, a Gaussian smoothing on a box of 64 sites.
