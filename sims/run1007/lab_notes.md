# Run 1007: the other moving-matter results with the rule itself (box W30) (2026-11-16)

Paper II's numerical results on width of matter, diagonals, source strength against speed, two bodies, fly-by,
radiation and ringing clumps (runs 979-995) were computed with the two-step form, matter on the even sites. Here
they are redone with the rule itself,

    u(t+1, x) = 2 (1 - k(t+1, x)) * mean of u(t) over the eight neighbours - u(t-1, x),

with matter on sites of either kind. Lengths in sites, times in steps: a length of the old runs is doubled, a
duration is doubled, a blob with total conversion K over the even sites becomes one with total 2K over all sites.
The matter is read on arrival, so a moving field is centred one step ahead of where the matter was last placed
(run 1004); distances along the motion are taken from there.

## Predictions (written before the runs)

- rest: two cells 12 sites apart reach Q = 0.817637 each; the potential on a single cell is 1.164300.
- width: a Gaussian of width 2 sites keeps its field at v = 0.3 and 0.6 (ahead = behind and the side factor within
  0.5%, source strength steady to 0.5%). Narrower ones do at least as well as in the two-step form, because the
  matter now sits on twice as many sites: I expect 1.6 to pass at v = 0.3 and to show a wake of a few per cent at
  0.6, and 1.2 to fail at 0.6. A sharp-edged block fails (ripple of several per cent).
- diagonals: a blob of width 3 keeps its field along a face diagonal at v = 0.6 and along a body diagonal up to
  v = 0.85, side factor right to about 1%.
- speed: (1 - Q(v)/Q(0))/v^2 is 0.3 to 0.4 times the blob's self-shielding for all five blobs.
- two bodies: shielding deficit against rest is 1/sqrt(1 - v^2) side by side and 1 in line, each times Q(v)/Q(0),
  within 2%.
- fly-by: deficit of the resting body over the field of the passing one stays within 3% of its value at rest.
- radiation: r U swings by 0.95 to 1.0 of the source's swing at 20 to 80 sites, lagging by the distance in steps.
- clumps: the late mean mass equals run 1006's static value (14.2357 for R = 8, k = 0.5; 22.3779 for R = 12;
  14.8904 for R = 8, k = 0.99) within 0.1% for the gentle switch-on; ringing dies out for k = 0.5 by a factor of
  about three per 200 steps; for k = 0.99 switched on fast it is large and slow.
- stability: one cell with k = 0.5 switched on at once in a periodic box stays bounded over 20,000 steps.

## Results

Engine check (`check1007.py`): the several-body engine gives the same Q as run 1005's engine for two adjacent cells,
digit for digit.

- rest: one cell 0.835700 at every second step, potential on the cell 1.164301 (proven 1.164300); two cells 12 sites
  apart 0.8176368 and 0.8176365 at the last two steps (proven 0.817637). Held.
- table (N = 256, T = 220, blob sigma 3, total conversion 1): v = 0.1: r U 1.13958 ahead and behind at 80 sites,
  2Q/pi 1.13965, side/ahead 1.0050. v = 0.3: 1.13632, 1.13632, 1.13627, 1.0481 (1.0483). v = 0.6: ahead 1.12312 at
  48 sites, behind 1.12225 at 80, 2Q/pi 1.12179, side/behind 1.2488 (1.2500); ahead at 80 has not arrived.
- width (N = 192, T = 180, read at 32 sites): sigma 1.2, 1.6, 2.0, 3.0: ahead and behind within 0.03%, side
  1.0473-1.0477 (1.0483) and 1.2460-1.2486 (1.2500), Q swing below 0.005%. sigma 0.9: ahead/behind 1.003/0.991 and
  0.998/0.978, swing 0.4%. sigma 0.7: 1.115/0.866 and 1.001/1.041, swing 4%. sigma 0.5: lost, swing 20%.
  Sharp block: behind 0.94 (v = 0.3) and 1.32 (v = 0.6), swing 0.8-1.8%. Predicted: 2.0 passes (held); 1.6 a wake at
  0.6 and 1.2 failing at 0.6 (wrong: both pass; the limit is near 0.9); block fails (held).
- diagonals: face v = 0.6 side 1.2465 at r = 34; body v = 0.3: 1.0481, v = 0.6: 1.2483, v = 0.85: 1.8876 (1.8983)
  at r = 42, rising; ahead = behind to 0.02-0.3% where the field has arrived. Held.
- speed: (1 - Q(v)/Q(0))/v^2 over the self-shielding: 0.345-0.355 at v = 0.3, 0.406-0.433 at v = 0.6, five blobs.
  Held at 0.3; slightly above the predicted range at 0.6.
- two bodies (16 sites apart): deficit / deficit at rest, side by side 1.0353 and 1.1750, in line 0.9938 and 0.9682.
  My prediction (gamma times Q(v)/Q(0): 1.0434, 1.2220; in line 0.9953, 0.9776) missed by 3.8% at v = 0.6 side by
  side. It left out that the deficit carries both bodies' strengths: gamma times (Q(v)/Q(0))^2 gives 1.0386 and
  1.1947, and 0.9907 and 0.9558 in line, within 1.6%. This second comparison was made after seeing the numbers.
- fly-by: deficit over the mover's field 0.8523 at rest; v = 0.3: 0.8524-0.8646; v = 0.6: 0.8516-0.8592 from step
  120 on (earlier the field has not arrived). Held.
- pulsating source: r U swings by 0.9654-0.9668 of the source's swing at 20-80 sites; lag 19.0, 39.0, 19.0, 39.0
  steps modulo 40: the distance minus one step (the matter is read on arrival). Held.
- clumps with absorbing edges: late mean M 5-9% above run 1006's static value (ratios 1.053-1.092). The edge pins
  the field at a finite distance and raises the mass by about (ball radius)/(distance to the edge); the prediction
  overlooked this. Without the edge (`clump0`, N = 256, T = 440, switch-on 240): 14.2357 (static 14.2357),
  14.8904 (14.8904), 22.3774 (22.3779). Ringing, half swing over mean in six windows: R = 8, k = 0.5, switch-on 48:
  0.217, 0.076, 0.023, 0.035, 0.018, 0.016; R = 12, k = 0.5: 3.51, 2.14, 1.21, 0.67, 0.40, 0.18; R = 8, k = 0.99:
  3.28 ... 2.93; lowest u -0.23, -0.56, -0.41. Switch-on 240: 0.11 falling to 0.02, lowest u -0.004.
- abrupt switch-on, 32^3 even sites, 20,000 steps: largest |u| 1.073 (one cell), 1.076 (blob); far value 1. Held.

## Added 16 Nov: the turning ring (`ring`)

Asked by the hostile read of paper II: its section 5 said "the rule in time does not change this" of a turning ring
with only run 997 (two-step form, not in the repository) behind it.

No prediction was written down for this run. The paper's sentence stood in for one: the fields of the turning ring
equal those at rest "apart from the small change of source strength with speed", which for a straight-moving blob
is about 0.04 v^2 = 0.4% at v = 0.3.

Run: N = 192, T = 240, switch-on 48; ring of radius 16 sites in the x-y plane, 24 blobs of width 2 and K = 0.1
each, rim speed 0, +0.3, -0.3; U read at 11 points.

Result: Q = 4.3141328 at rest and 4.3141327 for both senses; U equal to 1.2e-7 of its value or better at all
points; the two senses are mirror images of each other. The paper's sentence was wrong about the change of source
strength: there is none.

Why, seen afterwards: 24 blobs of width 2 on a circle of radius 16 are 4.2 sites apart and overlap into a nearly
uniform ring. The rule knows matter only through k(x, t), and a uniform ring that turns has the same k at every
step as one at rest. So the equality is exact for a uniform ring and needs no run; the 1e-7 is the ripple left by
the 24 blobs. A ring of well-separated lumps would show the speed dependence of section 3.2. The paper now gives
the argument and cites the run as a check.


## Added 18 Nov: W38, the paper's sentences on these runs checked against the stored results

- Clumps (`res_clump.json`): the windows are 120 steps long, starting at steps 200, 400, 600, 800, 1000 and 1280;
  the box is 256 sites across with absorbing edges, 1400 steps. Radius 12 loses a factor of 1.64, 1.76, 1.82, 1.66
  from window to window (200 steps) and 2.19 over the last 280: about 1.7 per 200 steps, where the paper said 1.8.
- `u` is twice the tick share (far value 1). The lowest u of -0.0041 with the slow switch-on is a tick share of
  -0.002; the paper said -0.004.
- Without the absorbing edges (`res_clump0.json`, a box 512 across): radius 8, k = 0.5: 14.23567 (14.23557 to
  14.23578) against 14.2357; k = 0.99: 14.8904 (14.874 to 14.907) against 14.8904; radius 12: 22.3774 (21.91 to
  22.84, still ringing by 2%) against 22.3779, that is 2 parts in 1e5, not five digits.
- Width and diagonals (`res_width.json`, `res_diag.json`): "side" is r U to the side over 2Q/pi, not over the
  value ahead as in the paper's table. Width: 1.0473 to 1.0477 and 1.2460 to 1.2486, within 0.3% of
  1/sqrt(1 - v^2); over the value ahead the worst case is 0.6% (width 3, v = 0.6, read at 32 sites). Diagonals at
  42 sites: over 2Q/pi 1.0481, 1.2483, 1.8876; over the value ahead 1.0474, 1.2454 (at 0.85 the field ahead has
  not arrived). The paper now names the quantity.
- Everything else quoted from this run matches.
