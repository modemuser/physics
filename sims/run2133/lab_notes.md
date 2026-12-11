# run2133: places made by events — a net grown from meetings (7 Dec)

Brief: `BRIEF.md` (we approved). Our choices, not varied: synchronized clocks; roots meet only if their
product is ±1 (orthogonal, equal and opposite roots pass); a meeting is of exactly two χ (chronons); one root is exchanged, in
two exact forms X1 (CRY-1579: the sum for product −1, the difference for +1) and X2 (the reflection s_α(x) = x − ⟨x, α⟩ α).

Abbreviations: χ a chronon (an E8 root with its opposite); MM the Myrheim–Meyer dimension (from the ordering fraction of a
causal interval); D_k the design defect at harmonic degree k (defined below); DAG directed acyclic graph (the net of events).

## Searched first
BRIEF.md's list (CRY-1579, COS-018, COS-122/123, QUA-096, causal sets: Bombelli–Lee–Meyer–Sorkin 1987, Rideout–Sorkin 2000;
the 3-design target of runs 2125/2129) plus, for the coordinator's problem (`registry.py find E12 complement null links`,
`find projection space directions`, `find root link direction map`, `seen.py events places meeting net growth`,
`seen.py link direction root projection`):
- CRY-531 (Lean, `Physics/SpaceTime/FourNullLinks`): the complement M of E8 in E12 is spanned by four null links n_1..n_4, each
  orthogonal to the eight E8 simple roots (`n_orth_E8`), Gram 1 − J. CRY-532: their space parts are the tetrahedron
  s_i = (1/2)(±1, ±1, ±1), even number of minus signs; with the backward four, the eight corners of the cube (BCC).
- CRY-645: an E12 real root splits as m + e (M part, E8 part) with m.m = 2 − e.e: an E8 root with an M part has a NULL M part;
  the twelve space-like real roots are the A3 roots ±(n_i − n_j), pure complement, no E8 part. Not a map from an E8 root.
- CRY-1057 (Lean, `Physics/SpaceTime/FourTicksOnTheRoots`): the turn T_j α = Wα + g(α) n_j, g(α) = ⟨Wα, θ⟩ ∈ {−2..2}. The root
  fixes only the sign and size g; the link j is the turn's index, not the root's: no map root → direction by itself.
- CRY-1047: a map φ(α) = Σ ⟨α, e_i⟩ n_i onto the eight links of E16 (seven space directions), not E12's three. Not used.
- **CRY-1512, CRY-1515, CRY-1520, Lean CRY-1611 (`Physics/Matter/AveragedFrame`); code `src/python/physics/frame.py`** ("a body as a
  frame: four day sums on four links"): v(α) = Σ_i f(C4^i α) n_i, f the day sum, C4 = s_θ s_8 s_7 the turn of four. This IS a
  map from a root into E12's (3,1) complement. Its space part is Σ_i f_i s_i. **Map F, the primary map of this run.**
- CRY-1466, CRY-1467 (run 1910/1911; our reading of 7 Dec, memory "position and charge are one count"): the first three
  products (p_1, p_2, p_3) = (⟨α,a_1⟩, ⟨α,a_2⟩, ⟨α,a_3⟩) read as position on the observer's side, induced form
  (2/3)(p_1² + p_3² + p_1 p_3) + p_2²/2 (the orthogonal projection onto E3 = A2 × A1). **Map E3.**
- CRY-1435 (run 1908; our 3 + 1 reading): the latch's three numbers (A, x, y). **Map L** (the Euclidean metric on (A, x, y)
  is this run's choice: the record gives no metric for that reading; a guide only). Put on the links (core's other reading,
  A as time), the latch's frame has space part x(s_0 − s_2) + y(s_1 − s_3): planar (checked: rank 2), so it can never be a
  2-design on the sphere; not run further.

What is new relative to which record: CRY-1579 grew from the first distinction with the reader's root and found a doubling
tree (no two χ ever meet); COS-018 (runs 960, 1307) grew a web from pair events on a different rule (no E8). Nothing on
file grows a net of events from χ–χ meetings with E8's product rule and synchronized clocks, nor measures MM dimension,
interval density, light links or link balance on such a net.

## The coordinator's problem, checked first (`check_projection.py`, `projection.out`, `projection.json`)
- Exact: the orthogonal projection (E12 form, Lean convention of FourNullLinks: chain 0..10, node 11 on 2, E8 = 0..6, 11)
  of every one of the 240 E8 roots onto M = span(n_1..n_4) is **exactly 0** (largest component 0, Fractions); in core's
  convention ⟨root, n_i⟩ = 0 for all 240 × 4. As it must be: M is defined as E8's orthogonal complement. **The brief's
  "exchanged root projected to the 3D space" is identically zero; measure (2) rests entirely on which stated map is used.**
- Images over the 240 roots: F: 40 roots without a space direction (all four day sums equal), 26 distinct directions,
  rank 3, all eight cube corners ±s_i among them. E3: 30 without direction (the A5 of CRY-1466), 26 directions, rank 3,
  no cube corner. L: 4 without, 78 directions. Lk (latch on links): 60 without, 8 directions, rank 2 (planar).
- F depends on the day phase: F(W^t α) ≠ F(α) in 6246 of 6960 (root, t) cases. So two conventions are run: **F** (the
  χ's root at frame zero, the frame being a whole day's calculation) and **Ft** (the root at the meeting's tick, W^t α).
- Synchronized clocks: ⟨W^t a, W^t b⟩ = ⟨a, b⟩ and W s_b(a) = s_{Wb}(W a), so the common phase drops out of who meets and of
  both rules; the dynamics is carried on frame-zero representatives with no loss.

## Tested
A net grown from meetings alone (`net.py`, `analyse.py`, `run_all.py`). Things are χ: E8 roots, exact integer simple-root
coordinates (`src/python/physics/e8.py`). Each tick (all clocks together): a matching; a pair may meet only if ⟨a, b⟩ = ±1. A meeting is
one event with links to the last events of the two χ.
- X1 (CRY-1579 joining, parents stay): a child χ is born with s_b(a) = a − ⟨a,b⟩ b (a + b for −1, a − b for +1); the parents
  keep their roots. One root out. (Note, by hand: X1's child is exactly X2's new a.)
- X2: a → s_b(a), b → s_a(b); each changes by one root, −⟨a,b⟩ b and −⟨a,b⟩ a. (For −1 both become a + b; for +1 they
  become ±(a − b): after a meeting the two are on one line and pass each other.)
- X1m (side arm, the other reading of "one root out": two in, one out): a and b end, one χ s_b(a) goes on.
- Bodies (with-bodies arms): seeded groups of four χ with all six mutual products ±1; each tick a body's members meet each
  other first (a perfect matching inside if possible, else one pair); only the rest meet outside.
- Link of a χ at a meeting carries the exchanged root as seen from that χ: X1 the root out, s_b(a); X2 the root received,
  −⟨a,b⟩ b.

Which parts the structure gave and which the run chose:
- Structure: the meeting rule (product ±1, from E8's form), the sum/difference and the reflection (CRY-1579, the Weyl
  reflection), the map F (CRY-1512/1515/1611, src/python/physics/frame.py) and E3 (CRY-1466/1467); synchronized clocks.
- Run's choices: the start (a few random roots with their opposites; seeds 1, 2, 3); a random maximal matching each tick
  (which pairs meet first when several could); body seeding (four roots with mutual products ±1) and the body's priority;
  one seed event per starting χ at tick 0 (spacelike to each other); the metric on L; the frame-zero vs meeting-tick
  convention for F; body detection after the fact (pairs that met at least twice in the last 30 ticks, components ≥ 4).

Measures: (1) meetings and live χ per tick; for sampled causal pairs x ≺ y the interval I (events strictly between) against
the longest chain L (DAG path) and the tick gap; power-law and exponential fits of ⟨|I|⟩(L); early against late half.
(2) the last eight links (with a direction) of each seeded body, each found body, and each χ with ≥ 8 links; defect
D_k = sqrt((1/n²) Σ_ij P_k(x̂_i·x̂_j)) for k = 1..4 (zero iff balanced at degree k; 8 random directions ≈ 0.35; the cube's
eight corners: D_1 = D_2 = D_3 = 0, D_4 = 0.509); a null of eight links drawn at random from the same net.
(3) MM: ordering fraction r = R / C(n, 2) of an interval with endpoints, r(d) = Γ(d+1)Γ(d/2)/(2Γ(3d/2)) inverted (r = 1, 1/2,
0.1 for d = 1, 2, 4). (4) light: χ-links with a gap of ≥ 2 ticks: is the interval between their ends empty, and what is the
longest chain between them; against all causal pairs at the same gap.

## Predicted (BRIEF.md, verbatim)
- With synchronized clocks nothing limits meetings per patch but the roots' products, so the plain rule
  fails COS-018's way (clumps or inflates). What could settle it: bodies (four χ that keep meeting each
  other) take up their own meetings and limit how many they make outward: test with and without bodies.
- In a settling variant the eight-link sets are balanced through degree 2 at least (momentum and isotropic
  stress); degree 3 only with X2 (reflections preserve the root system's symmetry). Degree 4 is not
  balanced (the cube's 2PN grain), unless the icosahedral (φ) projection appears.
- Dimension: not predicted with confidence; 4 would be a major result, anything else a clear number to report.

Coordinator's addition: the E8-to-complement projection is identically zero, so measure (2) depends entirely on which
stated map is used.

Mine (written before the full run, after the 600-event smoke test): X1 inflates (meetings grow about ×1.4–1.5 a tick, as in
CRY-1579's 1.42); X2 keeps the number of χ, so it cannot inflate in χ, but with no locality in who meets (each root can meet
112 of 240) the net is mean-field: past cones cover all χ within about log2 N ticks, so intervals grow exponentially at
first and then linearly (a strip of fixed width): MM near 1 at large intervals, near 2 at small ones; nowhere 4. Bodies
under X1 keep their roots and so are perpetual sources (two births a tick each); under X2 they fall apart within days.
Directions: no balance beyond chance except where links come in ± pairs (odd degrees cancel).

## Runtime
Smoke test (`run_all.py --small`, results_small.json): five arms, 254 to 589 events, 1.5 s in all. Scaling: closure ~n²/64
word operations, an interval of size |I| costs |I| big-integer ANDs of n bits. At n = 14 000 events, 500 intervals capped at
2 500 elements and 1 500 light links: estimate 10 to 30 s an arm, 18 arms (6 arms × 3 seeds): 3 to 9 minutes. Run in the
background with nohup.
Actual: the whole main run (18 nets, up to 21 000 events each) took about 17 s; the extra arms and the width scan a few
seconds more. The estimate was ten times too high (Python's big integers do the closure fast).

## Results (computed; exact integers for roots and rules; the statistics are counts over sampled intervals)
Files: `results.json` (main arms, seeds 1 to 3), `results_extra.json` (512 χ with and without bodies), `width_scan.json`,
`bodycheck.json`, `projection.out`; `dashboard.html` (final), `progress.json`.

### (1) Density: settles, clumps or inflates?
| arm | χ at the end | meetings a tick | what happens |
|---|---|---|---|
| X1, 16 χ, no bodies | 14 297 to 20 968 (tick 17 to 18) | ×1.500 a tick, all seeds | inflates |
| X1, 16 χ + 4 bodies | 19 448 to 20 213 (tick 16) | ×1.500 a tick | inflates, bodies change nothing |
| X2, 16 χ | 16 | 0.17 to 0.25 a χ a tick; roots on 4 to 6 lines | sparse; seed 3 FROZE at tick 6 |
| X2, 128 χ | 128 | 0.494 a χ a tick (63 to 64 of 64 possible) | steady; 75 to 81 of 240 roots in use |
| X2, 64 χ + 16 bodies | 128 | 0.494 | the same as without bodies |
| X2, 512 χ (with or without 64 bodies) | 512 | 0.499 | the same |
| X1m (two in, one out), 128 χ | 2 to 4 | — | dies out in 6 to 7 ticks (by hand: halves a tick) |

- X1 inflates exactly: every live χ meets every tick (meetings = half the live χ before births, every tick, every seed),
  so the count goes N → (3/2) N a tick (by hand from the perfect matching; computed 1.500). CRY-1579's joining rule gave
  1.4205 from the reader's root alone; here two χ meet directly and nothing is left idle. Intervals grow exponentially in
  their longest chain: ⟨|I|⟩ ≈ e^{0.48 L} (log-residual 0.9 against 2.8 for a power law). The roots fill all 240 in two
  seeds and 126 in one.
- X2 neither clumps nor inflates: the rule conserves the number of χ; with 128 χ almost every χ meets every tick; ⟨|I|⟩
  at fixed L is the same in the first and second half of the run (e.g. L = 14: 240 and 240; L = 15: 308 and 299), the
  spread at fixed L is small (CV 0.01 to 0.05 beyond L = 13), meetings per χ have CV 0.008. Intervals grow exponentially
  until the past cone holds all χ (L ≈ 13 for 128 χ), then linearly, about N/2 a step (L = 30: 1243; L = 40: 1874): a strip of
  fixed width, every χ able to meet 112 of the 240 roots, so no locality at all. With 16 χ the net either freezes (all χ on
  mutually orthogonal or equal lines: COS-018's freeze) or meets sparsely on a few lines.
- Bodies. X1: a seeded body (four roots, all six products ±1) keeps its roots, finds a perfect matching inside every tick,
  and makes NO meeting outside (0 of 256 member-meetings, each seed); it emits two new χ a tick, so it does not limit growth
  (×1.5 with and without). X2: a closed four cannot keep meeting: after one inner perfect matching the two new lines have
  product ⟨s_b a, s_d c⟩ = ⟨a,c⟩ − ⟨c,d⟩⟨a,d⟩ − ⟨a,b⟩⟨b,c⟩ + ⟨a,b⟩⟨c,d⟩⟨b,d⟩, a sum of four ±1, so even (0 or ±2):
  never ±1 (by hand; 200 of 200 random bodies stuck after one step, `bodycheck.py`). In the net, seeded bodies keep meeting
  inside only because outsiders re-tilt them: 53% of their members' meetings are inside, 47% outside. They change no
  density statistic.

### (2) Balance of eight links (maps F, Ft, E3, L)
No eight-link set in any arm is balanced even at degree 1 and 2 together: 0 of every count (bodies: 12 seeded X1, 48 seeded
X2, 64 at 512 χ, 2 to 59 found; single χ: 24 to 1195 per arm), for every map. Mean defects D_1/D_2/D_3/D_4 (random 8 links
of the same net in brackets, about 0.33/0.36/0.34/0.37):
- X1 bodies, F: 0.45/0.67/0.40/0.72 (worse than random); Ft 0.26/0.41/0.35/0.59; E3 0.35/0.58/0.34/0.54.
- X1 single χ, F: 0.61/0.40/0.37/0.39: worse than random at degree 1, because every root a χ sends out leans on its own
  root (⟨s_b a, a⟩ = 1, by hand).
- X2 bodies (128 χ), F: 0.26/0.45/0.32/0.38; E3 0.25/0.37/0.32/0.40; Ft 0.34/0.35/0.36/0.38.
- X2 single χ, F: 0.16/0.37/0.33/0.38 (all X2 arms), E3 0.17, L 0.18–0.19, but Ft 0.35: degree 1 is half the random value.
  By hand: under X2 a χ's received roots telescope, Σ Δ_k = a_8 − a_0 (its root after the eight links minus before), and F,
  E3, L are linear, so the eight mapped vectors add to the map of one difference of two roots; Ft breaks this because the
  map changes with the tick. This is a property of X2's bookkeeping, not a balance of directions; degree 2 stays at random.
- The cube's eight corners are in F's image (projection.out), so a balanced set was possible; the net never makes one.

### (3) Dimension (Myrheim–Meyer)
- MM grows with the interval and with the number of χ; there is no plateau. X2 medians by interval size n (endpoints
  included) 20–60 / 60–200 / 200–800 / >800: 16 χ: 1.53 / 1.26; 64 χ: 2.36 / 2.70 / 1.80 / 1.46; 128 χ: 2.36 / 3.08 / 2.92 /
  1.75; 256 χ: 2.20 / 3.26 / 3.68 / 2.13; 512 χ: 2.18 / 3.10 / 4.10 / 3.95; 1024 χ: 2.24 / 3.45 / 4.25 / 4.47. The peak rises
  with the width (1.5, 2.7, 3.1, 3.7, 4.1, 4.5) and then falls toward 1 once intervals span the strip. The value 4 at 512 χ is
  a size effect, not a dimension.
- X1 (three seeds, nets 16 to 18 ticks old): 2.42 / 3.15 / 3.61 without bodies, 2.41 / 3.27 / 3.95 with: rising with the
  interval, as for an expanding net with no locality.
- Every related pair's longest chain equals its tick gap (mean L/Δt = 0.999 to 1.000 in the dense arms; 0.92 to 0.94 for
  16 χ): the order is maximally time-like at every gap.

### (4) Light
- χ that meet nothing for a while are rare in the dense nets and never for long: gaps of 2 or more ticks are 73 of 100 556
  χ-links (X1), 970 of 83 490 (X2, 128 χ), 74 of 29 108 (512 χ), the longest gap 3 ticks. With 16 χ, 2 768 of 5 724, again
  at most 3 ticks.
- Where a χ does idle, its link is null-like: the interval between its two events is empty in 85% to 99% of the cases at
  gaps 2 and 3 (16 χ: 86%, 80%), against 0% for random causal pairs at gaps of 3 or more in the dense nets (44% and 60% at
  gaps 2, 3 for 16 χ). So the only null relations are idle χ-links; they are the SHORTEST chains between their ends (one
  link), not the longest; the longest chains go tick by tick.

### Against the predictions
- BRIEF 1, "the plain rule fails COS-018's way (clumps or inflates)": HELD for X1 (inflates, exactly ×3/2 a tick). FAILED
  as worded for X2: it neither clumps nor inflates; the rule itself fixes the number of χ and the net is a steady strip with
  no locality (with few χ it can freeze, COS-018's third outcome). "Bodies could settle it": FAILED: X1 bodies seal
  themselves off and still feed growth; X2 bodies cannot keep meeting on their own (the parity fact above) and change
  nothing.
- BRIEF 2, "balanced through degree 2 at least ... degree 3 only with X2 ... degree 4 not": FAILED at degree 1 and 2 under
  every map; no variant settled in the brief's sense, so the condition was not met either; degree 4 not balanced (trivially).
- BRIEF 3, dimension: a clear number cannot be given: MM has no plateau and grows with the number of χ; it passes 4 near
  512 χ only because of the width.
- Coordinator's: the projection is identically zero (exact): HELD; measure (2) does depend on the map, but no map balances.
- Mine: X1 inflates ×1.4–1.5 (held, 1.5 exactly); X2 a strip, MM near 2 at small and 1 at large intervals (held in shape;
  the middle peak 3 to 4.5 and its growth with width I did not predict); X2 bodies fall apart (held, and exactly by parity);
  no balance beyond chance except odd degrees from ± pairs (half right: degree 1 is lowered, by telescoping, not by ± pairs).

Labels: Myrheim–Meyer, the ordering fraction and Alexandrov intervals are textbook (causal sets); that a mean-field random
matching gives an expander-like order with no fixed dimension is known for random graphs (our reading here); the E8 facts
(products, reflections, the parity of a body's second step) are textbook E8 used by hand; the outcomes of X1/X2 nets, the
telescoping under X2, and that idle χ-links are the only null relations are new to us (computed here).

## Slips
- The first extra arm asked for 256 distinct roots with their opposites (there are only 120 pairs); fixed by drawing roots
  with repetition above 120 (`net.py`); no result was affected.
- In the balance measure the X1 "found" bodies are the seeded ones (the window rule finds exactly them); counted once.
- The prediction labelled "mine" was written after the 600-event smoke test had been seen, not before any run.

## Limits
- The start (random roots with opposites, one seed event each), the random maximal matching and the bodies' priority are
  this run's; a different order of meetings could change the numbers (not the inflation of X1, which follows from a
  perfect matching, nor the parity fact for X2 bodies).
- No locality enters anywhere: who meets is set only by products, which link each root to 112 of 240. Any net built this
  way is mean-field; this is the run's main finding and also why its dimension depends on size.
- The maps F, E3, L are those on file; the projection asked for in the brief is zero. The turn T_j (CRY-1057) and the E16
  map (CRY-1047) were not run (no root-only map to E12's three directions). Ft (map at the meeting's tick) is included
  because F depends on the day phase.
- Nets of 10^4 events, X1 only 16 to 18 ticks deep; MM from 400 to 500 sampled intervals per net, intervals above 2 500
  elements (6 000 in the width scan) left out of MM.
- One round. Nothing here is in Lean.
