# Run 1066: the two halves on the two sublattices; dwell sign by the parity of the site (19 Nov 2026)

Why: run 1065 and our remark (one tetrahedron is the in-between value of the other). The step with spin, with
the dwell angle +theta on sites with even x and -theta on sites with odd x, the same at every step. No extra
index, no count of steps. The body: Psi_A = the old packet kept on the even sites, Psi_B = e^{iE} W+ (old packet)
kept on the odd sites; one set of amplitudes, total size one.

Setup as run 1065 (128^3, width 7, m = 0.3, background 0.002, bump, g = 0.3, 60 steps, arriving field).
- "site": the body reads the arriving field and writes its single amount at the site.
- "cell": the body reads and writes through the same box C = (1 + mean over the 8 neighbours)/2, a site with
  its neighbours (momentum then exact by run 1064's algebra).

Predictions, before the run:
- S1. Momentum constant to better than 1e-9 in both.
- S2. "site": the total written is positive and as in run 1065's double; single sites take back a great deal
  (negative share above 1), one sublattice against the other.
- S3. "cell": negative share of the order of run 1065's double (1e-5 to 1e-4).
- S4. The weight on the even sites is one half at every step, to 1e-3.
- S5. Nothing grows at short wavelengths beyond the content the two sublattices bring by themselves.

## First attempt: FAILED through my setup (kept as `res_site_first.json`, `res_cell_first.json`)

site: total momentum changes by 0.90 of what the body gains; written per step between -3.0 and +3.5 (mean 0.38);
negative share 13. cell: 0.91; -3.0 to +3.4; 7.9. S1, S2, S3 failed; S4 held (0.500000).
Two mistakes of mine:
1. The step moves first and turns after, so the dwell acts with the sign of the site arrived at. I gave the half
   on the even sites the state prepared for +theta first, but it moves to odd sites and gets -theta. The state
   was then not a state of one phase per step: hence the swinging totals.
2. With the sign alternating along x the model is the same under shifts of two sites along x only. I counted
   momentum along x with the Fourier derivative, which assumes shifts of one (the start value was -1.9e-3 for a
   body at rest). Along y and z single shifts are still symmetries.
Second attempt: sign +theta on the odd sites (the sites the even half arrives at); the bump displaced along y;
momentum counted along y. Predictions unchanged.

## Second attempt (sign on the arrival sublattice; bump and momentum along y)

| | site (bare) | cell (a site with its 8 neighbours, read and written) |
|---|---|---|
| total momentum changes by, of what the body gains | 4.4e-13 | 3.3e-13 |
| momentum the body gains | 5.45e-5 | 5.09e-5 |
| written per step after step 10 (mean) | 0.23 to 0.59 (0.391) | 0.31 to 0.47 (0.389) |
| negative share of what is written, mean / largest | 2.9 / 8.1 | 2.6e-4 / 1.8e-3 (2e-5 to 7e-5 from step 39 on) |
| weight on the even sites | 0.500000 | 0.500000 |

- S1 held (4e-13, 3e-13). S4 held.
- S2 held: at bare sites one sublattice takes back against the other, 2.9 times the total. The numbers of "site"
  are those of run 1065's "single" (gain 5.45e-5 against 5.39e-5, negative share 2.9, the same totals): with the
  arriving field each half of the body reads and writes its own half of the events (the remark of run 1018), so
  the bare-site form is two copies of the old body that never meet.
- S3: through the box the negative share is 2.6e-4 on average, 2e-5 to 7e-5 at late steps: the size of run 1065's
  double at late steps, about ten times its mean (the early steps are larger here). Held at late steps, not for
  the mean.
- The wide range of the totals in both is the first 20 steps (0.237 0.582 0.232 0.523 ...); by step 40 both
  write 0.38 with the five-step pattern of about 8%.
- Sign by the parity of x only; on the body-centred lattice (all coordinates even or all odd) that is the
  sublattice.

So: the body with spin on both sublattices, the second half computed from the first, the dwell sign the parity
of the site and the same at every step, read and written through a site with its neighbours: momentum exact to
3e-13, and what is written is negative only at the level of 1e-4. No extra index, no count of steps. One body
beside a bump, 60 steps, one field strength.
