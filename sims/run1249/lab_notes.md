# Run 1249: a place whose clock goes to nothing, seen from outside: a mirror, a slow sponge, or neither?

Everything here uses the step with the ruler in it: the turn is μ + θ at one tick and μ − θ at the
next, μ = m·N, cos θ = N/L (BOD-032, put in; WAL-111). One line of links (the radius only), one
link a tick. The tick at a place: the coin (cos a, −i sin a) on the two amounts arriving, then each
goes on one link (as run 1236's code; my own code).

## Searched first

`registry.py find` and `seen.py` with "mirror horizon clock", "two-angle ruler light", "sponge held
entered", "graded field horizon light", "mirror", "horizon light", "ruler step", "reflect",
"slow light", "clock ruler", "thrown back". What bears on this:

* **WAL-139** (proven, `TopDown/Horizon/WallOneWay`): what arrives never stays. The sum law (squares held,
  added over all ticks, per arriving unit = (inner links − kept fillings)/links in) is computed by
  two readers, not proven. With the ruler: share in ~ (N/L)², held given in ~ (L/N)², computed by
  one reader (`notes/one-way-second-read.json`); graded 7×7: no mirror.
* **PlaceShows** (`TopDown/Horizon/PlaceShows.share_through`, `share_back`, proven): one arrives on one link
  of q; each other link gets 2c/q, c = cos of the turn; the share let through is 4(q−1)/q²·c².
  **So the one-place law of question 1 is already proven** for any turn; with c = N/L and q = 2 it
  is (N/L)². Only the specialisation is new.
* **Run 1236** (lab notes, by hand): a body is turned back "where light's speed = sin of the phase
  a tick", at a gap 8·RH·sin E above the horizon; lighter bodies get closer. WAL-097 (computed),
  WAL-100 (failed creeping), WAL-125 (gap by hand). **So the turning rule of question 4 is known by
  hand.** What is new to check: that it is the band top of the law, and that light obeys it too.
* **MassAngleKnot** (`lawSq`, `traceB_law`, proven): the two-angle law sin²E = sin²μ·cos²k + (N/L)²·sin²k.
* WAL-077 (a quarter turn passes nothing), WAL-028 (shares of one body: N = (1 − u)/(1 + u),
  L = (1 + u)², u = RH/r, the tick share nothing at r = RH = M/2), WAL-136 (a wall's (1 − v)/(1 + v)
  for the one-angle step), WAL-137, WAL-111.
* Seen (`seen.py reflect`): `ChiOnLinks.line_ticking_reflects` (other matter). Run 1140 H4
  (thrown back at a face, other setting).

## Tested

1. One place and one layer on a line, exact (Lean: `TopDown/Horizon/ClockMirror.lean`).
2. The same drop of N/L as one jump and spread over w = 2, 4, 8, 16 layers, a slab of 400 links,
   light packets (long and short), and a body packet.
3. Paper one's profile (u = RH/r) on a line down to the horizon place, RH = 25 to 400 links;
   light packets fixed in links and fixed in units of RH; a half-link offset that lets the line go
   on into the mirror side.
4. Bodies: 2 with a body packet; 3 with a body let go at rest at 2·RH.

## Predicted before running

Ours:
* T1. One place passes the amount times cos θ = N/L, squares (N/L)²; held given entered as (L/N)²
  then follows from the sum law (share in × held given in = the sum law's number): one law, not two.
* T2. The (N/L)² mirror is the jump at the edge, not the depth; a field that falls smoothly lets
  light in and turns it back deeper down.
* T3. With the real profile the time until light is back grows without bound as the grain gets
  finer, like the log of the grain, as ∫ dr·L/N does.

Mine:
* P1. T1 holds exactly for the share at one tick (a corollary of `PlaceShows.share_through`, q = 2).
  The sum law itself is a telescoping identity for ANY step that keeps squares and repeats in time
  (with two angles in turn included): over N ticks, held squares summed over all arrivals at each
  phase = P·(inner links) − what is still inside after N ticks. I expect to prove that finite form.
  Then held given in = (sum law)/(share in): the second law is not new. On a line with no kept
  filling the mean held per arrival is n − 1 for n places, whatever the profile.
* P2. Only partly T2. The law sin E = (N/L)·sin k has a top: no wave with |sin E| > N/L runs in a
  place. So a deep region turns back every wave above its band top whatever the grading: a jump at
  once, a ramp where N/L = |sin E| inside the ramp. Long waves (|sin E| < s_min) are partly sent back
  by a jump, the long-wave limit about ((1 − s)/(1 + s))² (a guess, s = N/L), and hardly at all by a
  ramp of 16 layers. The one-tick share (N/L)² is a number for all wave numbers down to the grain
  at once, not the mirror that long waves see.
* P3. Light of quasi-energy E turns where N/L = |sin E|, about 8·RH·|sin E| links above the horizon
  (run 1236's rule, now for light). It reaches the grain next to the horizon only if
  |sin E| < 1/(8·RH). All comes back but a sliver; nothing much thrown back early (< 1e-3, smooth
  profile). Time back ≈ 2∫ dr·L/N down to the turning gap; near the horizon the integrand is
  8·RH/(r − RH), so time ≈ 16·RH·ln(1/|sin E|) + c·RH. For a packet fixed in links: time/RH flat
  in RH. For a packet fixed in units of RH (wavelength ∝ RH): time/RH grows like 16·ln RH.
  So "forever" holds as the log of the grain only for waves scaled with the body.
  With a half-link offset into the mirror side: crossing share tiny (< 1e-3).
* P4. A body turns where the band top max(sin(m·N), N/L) falls to sin E; a body never enters a deep
  slab whose top is below its sin E, graded or not; graded, it turns inside the ramp. At rest at
  2·RH: gap ≈ 8·RH·sin(m/3) above the horizon (run 1236's rule), gap/RH flat in RH for m fixed.
* P5. Generic, by hand: the sum law (any step that keeps squares); a band top that falls with N/L
  (any step with one link a tick carrying light at N/L at all wave numbers up to the grain);
  so the turning at the band top. Special to the turned scattering: the exact (N/L)² at one tick.

## Results

Code: `run.py q1|q2|q3|q4`, tables `table.py`; numbers in `results/q*.json`. Squares kept to
1e-12 wherever nothing is taken off at an end.

### 1. One place, exact (proven, `TopDown/Horizon/ClockMirror.lean`, `lake env lean` exit 0)

* `line_place_through`, `line_place_back`, `two_angles_pass_alike` (proven; corollaries of
  `PlaceShows.share_through`, `share_back` at q = 2): one place on a line lets through (N/L)² of
  what arrives and sends back 1 − (N/L)², at either of the two ticks. The amount let through is
  N/L, as we said. Computed check: 0.25, 0.04, 0.01, 0.0025 at s = 0.5, 0.2, 0.1, 0.05, both ticks.
  The box count of WAL-139 follows by hand: on a 5×5 box 12 links in meet a side place (3 of its 4
  links lead in, 3 × (s/2)² = ¾s²) and 8 meet a corner (½s²): (12·¾ + 8·½)/20 = 0.65·s², exact
  at one tick, as the second reader computed.
* `held_sum` (proven): the sum law in its finite form, for ANY step that keeps squares and repeats
  in time with period P (the two angles in turn included, any profile, any turn): the squares held,
  added over the first N ticks and over one unit on each link in at each phase, are
  P·(inner links) − the squares still inside after N ticks. Computed check on lines of 6 and 9
  places with random clocks, light and a body of turn 0.3: identity to 1e-12; per arrival 8.000
  (= n − 1, nothing kept) for 9 places with light.
* So our T1 holds: share in × held given in = the sum law's number, which has no N/L in it.
  Held given in ∝ (L/N)² is not a second law; it is the first law divided into the sum law.
  The limit N → ∞ (what stays is the kept part) is not in the file (`RegionSplit`, plain tick only).
* `band_top`, `band_top_reached`, `no_wave_above`, `light_no_wave_above` (proven): the two-angle law
  sin²E = sin²μ·cos²k + (N/L)²·sin²k is never above max(sin²μ, (N/L)²) and reaches it; a phase a tick
  above it has no wave number: nothing of that phase runs at that place.

### 2. Jump or ramp (computed; slab of 400 links at s_min, ramps of w layers each side; s = N/L)

Share that gets in (= 1 − what is back before anything could have crossed the slab), light:

| s_min | wide long wave, jump | 2s/(1+s) | long (σ 16) w=0 / 2 / 4 / 8 / 16 | short (σ 2) band share; w=0 / 16 |
|---|---|---|---|---|
| 0.5 | 0.6666 | 0.6667 | 0.666 / 0.906 / 0.951 / 0.977 / 0.990 | 0.964; 0.596 / 0.951 |
| 0.2 | 0.3332 | 0.3333 | 0.330 / 0.728 / 0.857 / 0.943 / 0.981 | 0.579; 0.160 / 0.550 |
| 0.1 | 0.1816 | 0.1818 | 0.173 / 0.526 / 0.712 / 0.883 / 0.961 | 0.311; 0.045 / 0.282 |
| 0.05 | 0.0948 | 0.0952 | 0.073 / 0.277 / 0.430 / 0.632 / 0.790 (band 0.89) | 0.159; 0.012 / 0.137 |

* **A jump lets in 2s/(1 + s) of a long wave and sends back (1 − s)/(1 + s)** (computed, four places, to 4e-4; by hand (second read): in the slab the long right-going wave of the two-tick step is (cos θ/2, i sin θ/2), cos θ = s; the two amounts go on unchanged across the jump, so back = tan²(θ/2) = (1 − s)/(1 + s) in squares and in flux, in = 2s/(1 + s) as flux (density 2/(1 + s) times speed s); they add to one (checked 1e-14, both ticks). The same identity as WAL-136's: the back-going share over the forward share of the slab's own wave, with forward − back = its speed s (by hand, second read); not in Lean.
  So the long-wave mirror goes as 1 − 2s, not as 1 − s²; the share in goes as s, not s².
* **A ramp takes the mirror away for waves that fit in the band**: w = 16 lets in 0.99, 0.98, 0.96
  (and 0.79 of the 0.89 that fits at s = 0.05). Our T2 held for these.
* **Waves above the band top are sent back whatever the grading** (band top, proven): light with
  sin E = sin 0.3 = 0.296 against s_min = 0.2, 0.1, 0.05: back 0.9995 to 1.0000 for every w; the
  deepest single place reached moves with the ramp (3, 5, 7, 10, 18 places in at s_min = 0.1):
  it turns inside the ramp where N/L = |sin E|. The short packet never gets in more than its band
  share (0.159 at s = 0.05), graded or not.
* The one-tick (N/L)² share is the share for all wave numbers at once, at the grain: the one-place
  law. A long wave meets a jump as 2s/(1 + s); a short one meets the band top. The WAL-139 box
  numbers are the grain's.
* Time held given in (long wave, w = 16): 854, 2127, 4478, 10383 ticks at s = 0.5 … 0.05, about the
  slab's length over s (800, 2000, 4000, 8000) plus the ramps: a slow passage, not a sponge.

### 3. Paper one's profile (computed; u = RH/r, last place at r = RH is a quarter turn, WAL-077)

| RH (links) | 25 | 50 | 100 | 200 | 400 |
|---|---|---|---|---|---|
| wave fixed in links (k 0.3): time back / RH | 116.1 | 113.3 | 111.9 | 111.2 | 110.8 |
| its law (packet-averaged group speed) | 117.1 | 114.0 | 111.8 | 111.2 | 110.8 |
| nearest place reached, gap / RH | 1.08 | 1.12 | 1.14 | 1.16 | 1.18 |
| wave fixed in RH (k = 4/RH, σ = 2RH): time back / RH | 129.3 | 136.9 | 145.9 | 155.9 | 166.4 |
| its law (∫ dr·cos E/√(s² − sin² E), packet-averaged; second read) | 129.25 | 136.87 | 145.88 | 155.86 | 166.45 |
| nearest place reached, gap in links | 15 | 16 | 17 | 18 | 18 |

* All comes back (1.000); nothing comes back before half the return time (< 1e-6): the profile
  throws nothing back early. No part of the packet has |sin E| below N/L at the place next to the
  horizon (share 0): **none of these packets reaches the grain next to the horizon**; each wave turns where N/L = |sin E|, about 8·RH·|sin E| links out. A wave reaches the place next to the horizon only if |sin E| is below N/L there (about 1/(8·RH)): packets with k = 0.01 and k = 0 at RH = 25 do (second read: 0.07 and 0.46 of the squares at that place), and still nothing crosses (< 1e-12).
* With the line going on into the mirror side (places half a link off, RH = 50 and 200): nothing
  ever crosses (< 1e-6).
* **Time back.** By hand: ∫ dr·L/N = RH·[y − 4 ln y + 1/y + 8 ln(y − 1)], y = r/RH; near the
  horizon 8·RH/(r − RH), so the round trip to a gap g is 16·RH·ln(RH/g) + c·RH. For a wave fixed in
  links the gap grows with RH (turning at fixed N/L), time/RH tends to a constant (110.8): it does
  NOT take forever. For a wave fixed in units of RH the gap is fixed in links (18 nearest, 30 by the
  law), and time/RH grows by 7.6, 9.0, 10.0, 10.6 per doubling, towards 16·ln 2 = 11.1: like
  16·ln(grain), without bound. Our T3 holds in one limit only: grain finer with the wave fixed in units of RH (k·RH fixed), so that the turning gap, about 8·k·RH links, is fixed in links and goes to nothing in units of RH. At any fixed grain the time back is finite (at most about 16·RH·ln(8·RH), a turn at the last place); for a wave fixed in links it tends to a constant.

### 4. Bodies (computed; turn m·N with the ruler, as run 1236)

* Slab, body of turn 0.2 at wave number 0.3 (sin E = 0.351): s_min = 0.5 (top 0.5) lets in 0.486
  (jump) to 0.987 (w = 16); s_min = 0.2, 0.1, 0.05 (top 0.2 and below) send back 0.998 to 1.0000
  for every w; deepest place 4, 6, 8, 12, 19 places in for w = 0 … 16 (s_min = 0.2): it turns
  inside the ramp, where the top max(sin mN, N/L) falls to sin E.
* Let go at rest at 2·RH, turn 0.05: nearest gap (packet middle) 19.6, 17.5, 27.1, 51.3 links at
  RH = 50, 100, 200, 400; the band-top law 7, 13, 26, 51; run 1236's rule 6.7, 13.3, 26.7, 53.3.
  Turn 0.2, RH 100: 47.1 against 47; turn 0.02: 23.5 against 6. Where the gap is well above the
  packet's width the band top gives the gap; else the packet's width and the grain stop it
  further out. gap/RH = 0.136, 0.128 at RH = 200, 400 (band-top law with the exact shares 0.13, 0.1275; 8·sin(m/3) = 0.133); flat in the grain is seen at two points only. Back at the top in
  about twice the time to the nearest place. WAL-097's "never gets inside, stops at a gap that
  grows with its mass" holds, and is the band top (proven) read in a slowly changing field (by hand).

### 5. The model's or the step's?

* Proven for any step that keeps squares: the sum law (`held_sum`). So "share in × held given in
  is fixed" survives any step.
* The one-place (N/L)² is the turned scattering's (2c/q to each other link with c = N/L): special to
  putting the ruler in as cos of a turn.
* The band top: proven for two turns in turn. For other steps nothing is shown: the top of the band is set by the step's whole law, not by its long-wave speed, and "light runs at N/L for all wave numbers" is not defined for another step. Turning where the band top meets |sin E| is shown (as a formula) for the two-angle step only. The exact form |sin E| = N/L is the step's.
* 2s/(1 + s) at a jump: computed for this step only; a reading that it is the (1 − v)/(1 + v) of
  WAL-136. Any step with light at s and the same "impedance" would give it; not shown.
* The log of the grain: from L/N of paper one's shares near r = RH, whatever the step, once light
  runs at N/L (by hand); the gap fixed in links is the band top's (the step's, as above).

## Failed predictions

* P2's long-wave mirror at a jump ((1 − s)/(1 + s))²: failed. It is (1 − s)/(1 + s), unsquared.
* P3's "time/RH grows like 16·ln RH" was right only in the limit; at RH = 25 … 400 the growth per
  doubling is 7.6 to 10.6, approaching 11.1.
* P4's "gap ≈ 8·RH·sin(m/3)" failed for small gaps (RH = 50, 100 at turn 0.05; turn 0.02): the
  packet's middle stops at about 20 links.
* Our T2 in its form "the (N/L)² mirror is the jump at the edge": the (N/L)² is the one-tick,
  all-wave-number share; the jump's own mirror is (1 − s)/(1 + s) for long waves. The rest of T2
  (smooth fall lets light in) held for waves in the band; waves above the band are turned back by
  any grading (shallower, inside the ramp), not deeper down.

## Slips

* First go of Q3 and Q4: the far end sent back what reached it and the return was read as a
  difference (returned 0, times negative); the far taper had a sign slip for the short body line.
  Mended (the far end takes off; flux read at one free link a tick); rerun once.
* First go of Q2: the left end sent the reflected light back into the slab for s ≤ 0.2 (shares in
  of 1.0 with nothing through). Mended (ends take off, counted); rerun once. Only the mended
  numbers are reported.
* Q3, RH = 200, packet fixed in RH: the law's packet average gave 176.6 against 155.9 run; the same
  packet on the line that goes on inside gave 155.2. Cause (second read): `t_law` sums 1/v over places, and 1/v blows up at the turning place; a place lying just outside it gives a spike. The proper integral, packet-averaged, gives 155.86 (and 129.25, 136.87, 145.88, 166.45 at the other RH, all within 0.01 of the runs).
* `held_given_entered` for packets that do not get in is a ratio of two near-nothings: ignore.

## Limits

* The two-angle step is put in (BOD-032, WAL-111); all of this is about it.
* The field kept as it is; one line (the radius only); the far profile tapered to nothing between
  20·RH and 40·RH (a device to start in free line).
* 2s/(1 + s) is a reading of numbers at four values, not derived or proven.
* `held_sum` is finite in N; the limit and the kept part for the turned tick are not shown;
  `hU` for the two-angle region is checked numerically (1e-16), by hand in Lean terms.
* Packets on a line only; packet single places checked (deepest place, nearest place), not a net
  of several dimensions.
