# run2136: the history of meetings is the state — locality from who met whom (7 Dec)

Brief: `BRIEF.md`. Rule: run 2133's X2 (reflection exchange), no bodies, synchronized clocks.

Abbreviations: χ a chronon (here: one E8 root, as in run 2133); X2 the rule a → s_b(a) = a − ⟨a,b⟩ b, b → s_a(b), both from
the old values, allowed only when ⟨a,b⟩ = ±1; MDS classical multidimensional scaling; D_k the design defect at harmonic
degree k (run 2133: D_k = sqrt((1/n²) Σ_ij P_k(x̂_i·x̂_j)), zero iff the n directions balance at degree k; eight random
directions give about 0.35); MM the Myrheim–Meyer dimension (ordering fraction of a causal interval); d_s the spectral
dimension (from a random walk's return probability, P(s) ~ s^(−d_s/2)); "like" pair: two χ in equal or opposite states
(product +2 or −2), the pairs the product rule forbids to meet.

## Searched first
- `registry.py find history meetings locality`: CRY-1805 (run 2133: the X2 net is mean-field, no near and far, MM grows with
  size, no balance), CRY-650 (unrelated, Bell). Nothing on file builds a graph of who met whom from the meeting log.
- `seen.py Pauli exclusion meet`: MAT-007 and QUA-102 (old map, open: why only unlike things meet; two like bodies), BOXES
  line 1374 (old adoption, 23 Nov: things of one table do not meet), `notes/physics-coverage-2026-11-26.md` (exclusion:
  one hint only). New map: CRY-162 (Cl(10) mode exclusion, a target spec, part in Lean), CRY-766/772/785 (two fermion modes,
  the exchange sign of two walkers, Lean), CRY-238 (our Pauli hunch: 2a is not an E8 root, Cl(10) c†² = 0), **CRY-240**
  (run 1386: two alike things, nothing forbidden outright; in E10's web the same root twice costs 3, a meeting 0, a root with
  its opposite −1).
- `registry.py find Pauli like bodies`, `registry.py find repeat partner equal opposite roots reflection`: QUA-102, QUA-109,
  QUA-110 (parked: shells, degeneracy push), CRY-236, CRY-645; nothing on repeat meetings or history distances.
- `seen.py quantum graphity Markopoulou`: only this brief and two notes saying quantum graphity was never searched
  (`notes/HOLLOW-DIAMONDS.md`). Published relatives named in the brief (quantum graphity, Van Raamsdonk 2010, causal sets)
  were not read for this run.
- Run 2133 (`sims/run2133/net.py`): the meeting log exists in memory (tick, event, chi_a, chi_b, link_root_a, link_root_b,
  product) but the saved results hold only summaries, not the log. So X2 was rerun here with the log kept
  (`log_N*_s*.npy`) and with the extra bookkeeping this run needs (who met whom, when, the weights, how like pairs arose).

What is new relative to which record: CRY-1805 measured the event net (per tick) of the same rule; this run measures the
graph of who met whom (the history), the eligibility of a pair as a function of the time since it last met, and how
pairs in like states arise. CRY-240 and CRY-238 are statements about two equal roots in E8/E10, not about a history.

## The coordinator's note (by hand, before the run), checked
Coordinator's note, as given: "Under X2 (a -> s_b(a) = a - <a,b> b, b -> s_a(b), both from the old values), a meeting of a
pair with <a,b> = +1 gives a' = a - b, b' = b - a = -a' (opposite states, product -2); with <a,b> = -1 gives a' = b' = a + b
(equal states, product 2). So EVERY meeting leaves the pair in equal or opposite states, the very pair that the product
rule forbids from meeting (product +-2, never +-1). Consequences to test: A pair can never meet twice in a row; it can meet
again only after at least one of the two has met someone else. ... The brief's Pauli prediction ('equal-state chi have no
shared history and keep a floor of distance') is contradicted as stated: equal (and opposite) states are CREATED by meeting,
so the closest pairs in the history are exactly the pairs the rule blocks."

Check (`check_note.py`, `check_note.json`; exact integers, all ordered root pairs): 13 440 ordered pairs with ⟨a,b⟩ = +1 and
13 440 with −1; every one gives a' = a − b, b' = −a', ⟨a',b'⟩ = −2 (resp. a' = b' = a + b, ⟨a',b'⟩ = +2); 0 mismatches.
**The note holds exactly.** Two further facts, exact:
- If after the meeting exactly one of the two meets a third χ x (⟨a',x⟩ = ±1), the pair is reopened with certainty:
  ⟨s_x a', a'⟩ = 2 − ⟨a',x⟩² = 1, so the product is ±1 (checked on all 240 × 112).
- If both meet thirds (x, y, equal case), the new product is ±1 in 50.0% of the (x, y) choices, 0 in 48.2%, ±2 in 1.8%
  (sampled over a third of the roots, all eligible x, y).
So a pair that just met is blocked for exactly one tick, then is about as meetable as any pair (base: 112 of 238 = 0.47).

## Tested
`run.py` (my code; run 2133's E8 tables and its causal-set functions imported, nothing of run 2133 written). Per tick: a
random maximal matching (χ in random order, each picks uniformly among the free χ with product ±1), then X2. Start as run
2133: N/2 random roots with their opposites (roots repeat above 240 χ). N = 16, 32, 64, 128, 256, 512, 1024; seeds 1 to 3;
200 ticks. Measures:
1. Repeats: per meeting, had the two met before? Against the naive mean field (partner uniform over all N − 1) and the
   exact conditional null (partner uniform over the free eligible χ at the moment of choice: that IS the rule, so observed =
   expected up to noise; a check of the bookkeeping). The only place locality can enter is eligibility, so: the share of
   pairs that may meet, as a function of the lag since they last met, against pairs that never met.
2. History graph: w_ab(t) = Σ_{s∈H_ab} λ^{t−s}, λ = 1, 0.9, 0.5; edge length −ln(w_ab / w_max), w_max = Σ_{s≤t} λ^{t−s}
   (the run's normalisation of the brief's −ln w: it makes every length ≥ 0, since no pair meets every tick); distance =
   shortest chain. Also the window graph of the last L = 4 and 8 ticks (hop count). Spectral dimension d_s from the lazy
   walk's return probability on the weighted graph; ball growth |B(r)| on the window graph; MM on the event net (first
   ≤ 20 000 events, run 2133's code), for comparison with CRY-1805.
3. Balance: MDS of each history distance into 3D; each χ's last eight partners as directions from the χ; D_1..D_4; nulls:
   eight random χ, and the eight nearest χ in the embedding. Also how much of the distance the 3D embedding holds (share of
   the positive eigenvalues in the top three).
4. Light: idle spells (ticks a χ meets no one); idle χ-links in the event net: is the interval between their ends empty,
   and the longest chain; correlation of a χ's idleness (last 20 ticks) with its mean history distance.
5. Pauli, reformulated by the coordinator: among pairs now like, how many got there by their own meeting (and stayed like
   since), how many by other routes (each met someone else), how many from the start; and the history distance of like
   pairs (and of each origin) against meetable and orthogonal pairs; the minimum distance of like pairs against all pairs.

Run's choices (not the structure's): the start, the random order of the matching, T = 200, the λ values and windows, the
normalisation w_max, MDS into exactly 3 dimensions, the two nulls, the snapshot ticks (T/2 and T).

## Predicted
BRIEF.md, verbatim:
- The history graph clusters (repeat rate above mean-field) and its dimension settles where the per-tick
  dimension did not. Value of the dimension: not predicted with confidence.
- Pauli: equal-state χ have no shared history and keep a floor of distance (exact by the products above);
  whether the floor is one step of the history metric or larger is not predicted.
- Balance and light: no confident prediction; report plainly.

Coordinator's: immediate repeats are zero by rule; like (equal or opposite) chronons are NEAR in the history (the meeting
made them so), not far; whether later repeats exceed mean-field and whether the history graph's dimension settles: no
confident prediction.

Mine (written after the smoke test at 16 to 512 χ, 60 to 100 ticks, so not blind): repeats at the mean-field level once
N ≥ 64 (the pair is reopened after one tick with eligibility ≈ 0.47, the base rate); no locality; d_s of the history
graph without plateau (an expander); like pairs nearer than average at small λ and in short windows (fresh meetings), at
the average for like pairs made by other routes; no balance beyond what nearness alone gives.

## Runtime
Smoke test: 16 to 512 χ, 100 ticks, 5.5 s in all (512 χ: 3.6 s). Per tick the cost is ~N² (product matrix, lag table)
plus the matching (~N/2 numpy calls); the snapshots cost ~N³ (shortest paths, eigenvalues, MDS). Estimate for 1024 χ,
200 ticks: about 4 × 2 × 3.4 s for the growth plus 8 × the snapshot cost: about 1 minute a seed; the whole run
(7 sizes × 3 seeds) 3 to 5 minutes. Run in the background with nohup.
Actual: 21 nets in about 72 s (1024 χ: 17 s a seed, growth and both snapshots included). The estimate was right in order.

## Results (computed; roots and rules exact integers; the statistics are counts over the logged meetings)
Files: `res_N<N>_s<seed>.json` (all measures, snapshots at ticks 100 and 200), `log_N<N>_s<seed>.npy` (the full meeting log,
rows (tick, event, chi_a, chi_b, link_root_a, link_root_b, product)), `tables.md` (all tables, from `summarize.py`),
`check_note.json`, `dashboard.html`, `progress.json`. Means over three seeds. Two of the three 16-χ nets froze (ticks 7 and
12: no pair left with product ±1, as in run 2133); 16 χ is too few for any statistic below and is left out of the readings.

### 1. Repeats: mean field, with the one-tick block the note predicted
| N | meetings/χ/tick | roots in use | repeat (met before) observed | conditional null | naive null | eligible at lag 1 | lag 2 | lag 3 | lag 4-10 | lag 11-60 | never met |
|---|---|---|---|---|---|---|---|---|---|---|---|
| 32 | 0.461 | 17 | 0.833 | 0.828 | 0.833 | 0 | 0.464 | 0.507 | 0.498 | 0.500 | 0.482 |
| 64 | 0.487 | 43 | 0.691 | 0.691 | 0.696 | 0 | 0.481 | 0.469 | 0.466 | 0.464 | 0.466 |
| 128 | 0.494 | 79 | 0.493 | 0.490 | 0.492 | 0 | 0.491 | 0.469 | 0.467 | 0.467 | 0.466 |
| 256 | 0.497 | 133 | 0.303 | 0.303 | 0.306 | 0 | 0.496 | 0.470 | 0.466 | 0.467 | 0.467 |
| 512 | 0.499 | 187 | 0.170 | 0.170 | 0.172 | 0 | 0.497 | 0.469 | 0.466 | 0.467 | 0.467 |
| 1024 | 0.499 | 230 | 0.0907 | 0.0904 | 0.0912 | 0 | 0.500 | 0.467 | 0.467 | 0.467 | 0.467 |

- "Eligible at lag k": the share of pairs whose last meeting was k ticks ago that may meet now (product ±1). Lag 1: exactly
  0 in every net (the note). Lag 2: 0.50, the by-hand value (both partners have almost surely met a third; then 50% of the
  choices give ±1). From lag 3 on: 0.467 = 112/240, the same as pairs that never met. **A past meeting carries no memory
  beyond two ticks.**
- The observed repeat share equals both nulls to within 1%; it is very slightly BELOW the naive mean field (the lag-1 block
  removes the immediate repeat). Lags of repeats are flat from 2 on (seed 1 at 1024 χ: 99, 118, 98, 84, 112, 82, 98, 116
  for lags 2 to 9). No clustering.

### 2. Dimension of the history graph: an expander, no plateau
Spectral dimension d_s(s) = −2 d ln P/d ln s of the lazy walk, at walk length s (selected; all in `tables.md`):
| N | λ=0.9: s=4 | s=8 | s=16 | window 8: s=4 | s=8 | s=16 | window 8: mean degree, |B(1)|, |B(2)|, |B(3)| | MDS: share in 3D (λ=0.9) |
|---|---|---|---|---|---|---|---|---|
| 32 | 2.74 | 1.71 | 0.37 | 2.48 | 1.94 | 0.72 | 6.9, 7.9, 27.5, 32 | 0.36 |
| 64 | 3.37 | 2.55 | 0.73 | 2.86 | 2.74 | 1.32 | 7.3, 8.3, 39.9, 63.9 | 0.21 |
| 128 | 3.84 | 3.43 | 1.25 | 3.10 | 3.48 | 2.07 | 7.7, 8.7, 50.3, 124 | 0.13 |
| 256 | 4.16 | 4.32 | 1.92 | 3.26 | 4.13 | 2.89 | 7.9, 8.9, 57.8, 213 | 0.07 |
| 512 | 4.34 | 5.19 | 2.73 | 3.33 | 4.61 | 3.80 | 7.9, 8.9, 61.0, 301 | 0.04 |
| 1024 | 4.45 | 5.97 | 3.63 | 3.37 | 4.93 | 4.72 | 8.0, 9.0, 63.0, 369 | 0.02 |
- d_s at any fixed s rises with N by about 0.8 to 0.9 per doubling (λ = 0.9, s = 8) and then collapses once the walk has
  mixed (P(s)·N → 1); the curve has no plateau at any N, for any λ or window. The values at mid-run (tick 100) and the end
  (200) agree to 0.01: the graph is stationary, so this is not a transient.
- Ball growth on the 8-tick window graph: |B(2)| ≈ 63 = 1 + 8 + 8·6.8, |B(3)| ≈ 369: each step multiplies by about
  the degree minus one. That is a tree-like (random regular) graph, of infinite dimension in the limit (textbook for random
  regular graphs; our reading here).
- Classical MDS: the top three eigenvalues hold 2% (λ = 0.9) to 6% (λ = 0.5) of the positive spectrum at 1024 χ, falling
  with N: the history distance has no three-dimensional shape.
- MM on the event net (first ≤ 20 000 events) reproduces run 2133 (CRY-1805): medians by interval size 20-60 / 60-200 /
  200-800 / >800: 1024 χ: 2.23 / 3.23 / 4.27 / 4.80; 128 χ: 2.41 / 3.04 / 2.87 / 1.76. No plateau.

### 3. Balance: none
In every net and every metric no χ's last eight partners make a design: 0 sets with D_1 and D_2 both below 0.1 (out of up
to 600 per net). At 1024 χ, D_1/D_2/D_3/D_4: λ = 0.9 partners 0.48/0.35/0.34/0.34; eight random χ 0.68/0.47/0.39/0.36
(random χ lie to one side, since in MDS the χ is off-centre); the eight NEAREST χ in the embedding 0.40/0.35/0.34/0.34;
window 8: partners 0.40/0.33/0.34/0.34, nearest 0.40/0.35/0.35/0.35. Partners are exactly as balanced as nearest neighbours
and at degrees 2 to 4 as random directions (0.354): nothing beyond nearness.

### 4. Light
- Idle χ are rare and brief in the dense nets: idle share of χ-ticks 0.078 (32 χ), 0.013 (128), 0.001 (1024); spells of
  one tick almost always (1024 χ seed 1: 272 spells, all of length 1; 32 χ: 378 of 1 tick, 20 of 2).
- An idle χ-link (a χ's two consecutive events two or more ticks apart) is null-like in the event net: the interval between
  its ends is empty in 89% (32 χ) to 100% (1024 χ) of the cases at gap 2, the longest chain 1.0 to 1.1 links. As in run
  2133: the idle χ-links are the SHORTEST chains between their ends, not the longest; the longest chains go tick by tick.
- In the history graph an idle χ is farther from everyone: correlation of idleness (last 20 ticks) with mean history
  distance 0.34 (λ = 0.9) and 0.17 (window 8) at 1024 χ, 0.45 / 0.25 at 128. Fewer meetings give smaller weights: a
  bookkeeping consequence, not a separate finding.

### 5. Pauli, as reformulated by the coordinator
At the end (sums over seeds): like pairs (equal or opposite states) and how they got there:
| N | like pairs | by their own meeting | by other routes | from the start | ever met (like pairs) | ever met (all pairs) |
|---|---|---|---|---|---|---|
| 64 | 163 | 0.626 | 0.374 | 0 | 0.975 | 0.957 |
| 128 | 408 | 0.488 | 0.512 | 0 | 0.931 | 0.790 |
| 256 | 1 094 | 0.356 | 0.644 | 0 | 0.704 | 0.544 |
| 512 | 4 261 | 0.185 | 0.815 | 0 | 0.440 | 0.324 |
| 1024 | 14 975 | 0.105 | 0.895 | 0 | 0.263 | 0.178 |
- "By their own meeting" is almost entirely "met last tick" (0.102 of 0.105 at 1024 χ): a pair made like by its meeting
  stays like about one tick. "Other routes" are almost all both partners meeting thirds (2 559 136 events against 6 624
  with only one side changing, over the 1024-χ runs). The fresh pairs are N/2 a tick; chance coincidences grow as
  N²/240 (about 4 400 at 1024 χ against the 4 990 like pairs per seed), so the share made by meeting falls with N.
- History distance (mean, and mean percentile rank among all pairs, 0 = nearest), 1024 χ:
  | metric | like, by own meeting | like, by other route | meetable (±1) | orthogonal | all: min / median | like: min |
  |---|---|---|---|---|---|---|
  | λ = 0.5 | 0.71 | 8.11 | 8.16 (0.47) | 8.16 (0.47) | 0.54 / 8.32 | 0.54 |
  | λ = 0.9 | 2.30 | 7.58 | 7.61 (0.50) | 7.61 (0.50) | 1.74 / 7.86 | 1.74 |
  | λ = 1 | 5.16 | 8.85 | 8.85 (0.36) | 8.85 (0.36) | 3.69 / 9.50 | 4.10 |
  | window 8 (hops) | 1.00 | 3.61 | 3.62 (0.28) | 3.62 (0.28) | 1 / 4 | 1 |
  Equal and opposite pairs together: rank 0.41 to 0.44 (λ = 0.5, 0.9) and 0.24 (window 8) against 0.47 to 0.50 for meetable
  pairs; at 64 to 128 χ, where fresh pairs dominate, rank 0.09 to 0.25. With λ = 0.5, 0.9 and the 8-tick window the
  nearest pair of the whole net is a like pair (like min = all min); only with λ = 1 (all history counted equally) is the
  nearest pair an unlike one.
- **So like pairs are NEARER in the history, not farther, and there is no floor**: they reach the smallest distance in the
  net. Their nearness comes entirely from the pairs that just met (one tick old); like pairs that arose by other routes sit
  exactly at the average distance of meetable and orthogonal pairs. Equal-state χ do share history: 26% have met against
  18% of all pairs (1024 χ).

### Against the predictions
- BRIEF 1, "the history graph clusters (repeat rate above mean-field) and its dimension settles": FAILED on both. Repeats
  are at the mean field (slightly below, by the one-tick block); eligibility forgets a meeting after two ticks; the history
  graph is a stationary expander whose spectral dimension at fixed scale grows with N and has no plateau.
- BRIEF 2, Pauli, "equal-state χ have no shared history and keep a floor of distance": FAILED as stated, as the coordinator
  said by hand: every meeting creates a like pair, like pairs have met more often than average, and in three of the four
  metrics the nearest pair of the net is a like pair. Blocked (like) pairs are nearer than unblocked ones; the effect is all
  in the one-tick-old pairs.
- BRIEF 3, balance and light: no balance at all; light (idle χ-links) is null-like and the shortest chain, as in run 2133.
- Coordinator's: immediate repeats zero by rule: HELD (exactly 0 eligible at lag 1, in all 21 nets). Like chronons NEAR in
  the history because the meeting made them so: HELD, with the qualification that only freshly met like pairs are near; like
  pairs by other routes, the majority from 256 χ on, are at the average. Later repeats: at mean field (lag 2 slightly above
  base, 0.50 against 0.467, exactly as the by-hand check gives). Dimension does not settle.
- Mine: held (repeats at mean field from 64 χ; expander; like pairs near only when fresh; no balance beyond nearness).
  Written after the smoke test, so not a blind test.

Labels. Textbook: E8 products and reflections; random regular graphs are expanders with exponential ball growth and no
finite spectral dimension; classical MDS; Myrheim–Meyer. Known but our reading: that a uniform random matching over an
eligibility relation that forgets the past gives a mean-field history. New to us (computed here): under X2 a pair is
blocked for exactly one tick and then is as meetable as any pair (0.50, then 0.467); every like pair made by a meeting is
the nearest kind of pair in the history; like pairs from other routes carry no history signal; no locality forms from who
met whom under this rule.

What the structure gave and what the run chose. Structure: the product rule (±1 meets), the reflections, synchronized
clocks. Run: the random matching (uniform over free eligible χ), the start, T = 200, the λ values, the windows,
the normalisation −ln(w/w_max), MDS into 3D, the nulls. The main negative (no locality) follows from the matching being
uniform over a relation that forgets the past after two ticks; it does not rest on these choices except the matching.

## Slips
- First smoke test: idle χ were counted wrongly (a χ that looked for a partner and found none was marked busy); fixed
  before the main run (`matched` array). Only the light measure was affected, and only in the smoke test.
- The mean-rank computation was quadratic (would have taken hours at 1024 χ); replaced by a sorted search before the main
  run. No result changed.
- A wait loop (`pgrep -f "run.py --N 16"`) matched its own command line and did not end; stopped by hand. No effect on results.
- The brief's d = −ln w is negative for w > 1; the run used −ln(w/w_max). Said above as the run's choice.

## Limits
- One rule (X2), one matching (uniform among free eligible χ, random order). A matching that prefers past partners would
  put locality in by hand; one that prefers recent partners was not tried. Bodies were not included (run 2133: under X2 a
  four cannot keep meeting by itself).
- "MM of the history graph": the history graph has no order, so MM was measured on the event net (as in run 2133); the
  history graph's dimension is the spectral dimension and the ball growth.
- 200 ticks; 16 to 1024 χ; roots repeat above 240 χ (by 1024 χ, 230 roots in use), so many like pairs above 256 χ are
  chance coincidences of roots, which the reformulated Pauli test separates from those made by meeting.
- The light measure has few idle links at large N (49 at 1024 χ per seed).
- One round. Nothing here is in Lean.
