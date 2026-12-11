# Run 940 (2026-11-13): tying down T, how slow must marks be? (numerics, desktop)

Every claim is labelled **textbook** / **known, our reading** / **new to us**.
Numerics only: Python/NumPy (`.venv`) plus run 928's C RK4 kernel (`top928.c`, copied unchanged).
Live dashboard `dashboard.html` on port 5211.

Question (brief): with coins from the E8 roof (run 928's source and readouts), what is the smallest ticks-per-mark
T at which the mark race gives clean Born? This bounds the tower's T from below.

Not on disk: run 937 (the NOR-loop tie rule) and runs 557–558 ("about 300 ticks per mark in E8"). Nothing under
a private folder or the notes vault mentions them. Both are taken from the brief as stated.

## Abbreviations and words
- **Roof / E8 top**: run 928's generalised Euler top dM/dt = [M, I⁻¹M] on compact E8 (D = 248 components), I
  diagonal, I_a ~ Uniform[1, 2] (inertia seeds 1–4), start M uniform on the unit sphere, burn-in 100 time units,
  RK4 with dt = 0.1 (files `roof928.py`, `world905.py`, `lie905.py`, `top928.c`, `results/e8_compact.npz` copied
  unchanged from run 928).
- **Tick**: one tick = one read of the walls = 0.5 time units of the top = 5 RK4 steps of dt = 0.1. This is run
  928's snapshot interval (its lags were counted in these reads). A tick is NOT one RK4 step.
- **Wall bit h** (heat = 1, P(h = 1) = 3/4 exactly in both readouts, run 928 P1):
  *sign* walls = NAND(M_a > 0, M_b > 0) over run 928's generic pairing (random perfect matching, seed 928,
  124 disjoint walls); *share* walls = heat when s_a = M_a²/|M|² is in the top 3/4 of its Beta(1/2, 247/2) law
  (248 walls, taken in a fixed random order, seed 940).
- **Outcome i**: one of N possible marks (N = 3 or N = 8), with fixed **Born weights** w_i:
  N = 3: w = (0.50, 0.30, 0.20); N = 8: w = (0.30, 0.20, 0.15, 0.12, 0.09, 0.07, 0.04, 0.03).
- **Coin pattern**: outcome i reads its own K = 15 wall bits (outcome i gets walls 15i … 15i + 14; N = 8 uses 120
  of the 124 sign walls). It **fires** at a tick when its 15-bit word is in its **fire set**. The fire set is chosen
  greedily (most probable words first, word index order inside a class) so that its probability under independent
  Bernoulli(3/4) bits is the largest value ≤ the target p_i(T) = 1 − exp(−w_i/T). The residual is below
  4⁻¹⁵ ≈ 9e-10 (relative ≤ 1.3e-4 at the smallest target). The same fire sets serve sign and share walls.
  For sign walls the 15 bits of one outcome, and the bits of different outcomes, are exactly independent at equal
  time (signs of a uniform sphere point are i.i.d. fair; disjoint walls; **textbook**), so the per-tick fire chance
  is exactly the tuned value. For share walls they are only nearly independent (run 928 P2: pair covariance
  −1.18e-4), so the achieved chance is measured.
- **T (ticks per mark)**: the tuning parameter. In a memoryless race the mean wait is ≈ T ticks (Σ w_i = 1).
  Sweep: 20 values log-spaced from 4 to 3000.
- **Race**: starts at a tick s. At each tick from s on, every outcome fires or not. The first tick at which exactly
  one outcome fires ends the race and marks that outcome. A tick where two or more fire is a **tie**: it is thrown
  away and the race goes on at the next tick (run 937's rule as stated in the brief).
- **Triggered races** (primary): the race starts at a tick that knows nothing about the coins (every tick of a
  trajectory is used as a start; with per-tick starts the winner frequency is Σ over marked ticks of the gap back to
  the previous marked tick, divided by the number of starts). This is the law of one measurement started at an
  arbitrary time.
- **Back-to-back marks** (secondary): each race starts the tick after the previous mark. The mark frequencies are
  then just the fractions of "exactly one fires" ticks per outcome.
- **Memoryless control**: (a) *ideal coin*: each outcome fires i.i.d. per tick with exactly p_i(T); (b) *i.i.d.
  bits*: i.i.d. Bernoulli(3/4) wall bits through the same fire sets. Same estimator code as the roof.
- **Redraw part** (exact, **textbook** competing geometric clocks): for memoryless coins the winner law given no tie
  is P_i = r_i/Σr with r_i = p_i/(1 − p_i) = e^{w_i/T} − 1, so P_i/w_i − 1 = (w_i − Σw²)/(2T) + O(T⁻²).
- **Memoryless reference for the roof**: P_i^ref = (ticks where i fires alone)/(ticks where exactly one fires), the
  memoryless race with the roof's own equal-time law (for sign walls this equals r_i/Σr with the tuned p up to
  sampling; for share walls it also absorbs the small equal-time correlations). **Memory excess** = P_trig − P_ref.
- **Deviation size** δ(P, Q) = sqrt(Σ_i (P_i − Q_i)²/Q_i) (chi distance). Redraw part δ_red(T) = δ(P^ML(ideal p), w).
  Memory part δ_mem(T) = δ(P_trig, P_ref), debiased by subtracting the bootstrap noise term Σ var_i/Q_i from δ².
- **t½**: run 928's definition. c(t) = same-wall lagged covariance of x = h − 3/4 (known mean), pooled over walls,
  origins and replicas; ε(t) = 2|c(t)|; t½ = first lag after the peak where ε − floor ≤ half the peak (log-
  interpolated). Floors from run 928: sign 0, share 1.18e-4.
- **Entry rate / extremal index θ_i**: θ_i = P(i did not fire at t − 1 | i fires at t); p_iθ_i is the rate of
  fresh runs ("clusters") of i's fire ticks (**textbook**, extreme-value theory of dependent sequences, Leadbetter).
- **Δ (tick spacing check)**: the same trajectories read every Δ-th tick (Δ = 1, 2, 4, 8, 16, 32, 64; all Δ phase
  offsets used), i.e. a coarser tick of 0.5Δ time units with the same fire sets.
- **Error bars**: bootstrap over replicas (independent sphere starts) within inertia seeds, after summing every count
  per replica.

## Pre-registration (written 2026-11-13 before the probe and before any run-940 data)
- **H1 (the brief's prediction)**: the memory excess in triggered races falls as T grows and drops below the redraw
  part at T* of at least a few t½ (with t½ ≈ 20 ticks for sign and ≈ 10 ticks for share from run 928: T* ≈ 40–200
  ticks).
- **H2 (my mechanism prediction, from extreme-value reasoning, before data)**: with a tick (0.5 time units) much
  shorter than t½, a fire pattern persists for several ticks, so fire ticks come in clusters. In a long triggered
  race the winner law is then set by the cluster rates p_iθ_i, not by p_i: P_trig,i ≈ p_iθ_i / Σ p_jθ_j
  (**known, our reading**). The θ_i depend on which words are in i's fire set (how many cold bits it requires), so
  they differ between outcomes of different weight, and this does not go away as T grows at a fixed tick; it fades
  only slowly as the fire sets need more cold bits. Prediction: δ_mem plateaus at the percent level over T = 4–3000,
  δ_red falls as 1/T, so there is no clean-Born T* in the swept range at the 0.5-time-unit tick, for either readout.
  The measured P_trig matches the cluster-rate prediction p_iθ_i/Σ within errors.
- **H3 (tick spacing)**: coarsening the tick to Δ·0.5 time units ≳ 2 t½ makes the per-tick coin nearly fresh,
  θ_i → 1 and δ_mem → small; the clean-Born condition is then on the tick spacing (the time between reads), not on T.
- **H4 (back-to-back marks)**: the back-to-back mark frequencies equal the single-tick law exactly (stationarity;
  zero memory excess in expectation, **textbook** ergodic counting), but successive marks repeat the same outcome far
  more often than Σ P_i² (clusters).
- **Controls**: both memoryless controls reproduce r_i/Σr within errors at every T (else the estimator is wrong and
  nothing else counts).
- **T* rule**: T* = the smallest swept T at which the bootstrap 95% upper bound of δ_mem is below δ_red. If δ_mem's
  95% band straddles δ_red at every larger T, report "unresolved" with the range. Reported in ticks and in t½.

## Log
- 2026-11-13 10:43: run set up; files copied from run 928; notes and pre-registration above written before the probe.
- 2026-11-13 10:45, probe (`run940.py probe`, `probe_look.py`): 1 E8 job (inertia seed 1, 8 replicas × 4000 ticks)
  + 2 control jobs (8 × 40 000 ticks). Integration 343 µs per replica-tick including the reads (run 928: 64 µs per RK4
  step × 5); analysis 0.4 s. Drift |E| 3e-10, |M|² 8e-10. P(heat) 0.747 (sign), 0.751 (share).
  c(t) in ticks, sign: 0.183, 0.167, 0.109, 0.055, 0.011 at t = 1, 4, 16, 32, 64 → t½ ≈ 19 ticks; share: 0.176, 0.144,
  0.049, 0.012, 0.000 → t½ ≈ 9 ticks (run 928: 10 and 5 time units, consistent).
  First race numbers (N = 3, low statistics, not for conclusions): at Δ = 1 sign fire runs last ~10 ticks
  (θ ≈ 0.07–0.11; share 0.14–0.27), triggered races last ≈ 10 T ticks (T = 4: 51 ticks; T = 130: 574) against T for
  the controls, back-to-back marks repeat the same outcome 95% (sign) / 89% (share) of the time vs 38% memoryless.
  At Δ = 16 θ is 0.6–1. Controls reproduce r/Σr at T = 4, 23, 130 within noise. Per-replica fire fractions scatter
  far from the tuned p (clusters), so the full run needs long replicas.
- Full sweep plan (fixed before launch): 4 inertia seeds × 6 jobs × 8 replicas × 300 000 ticks (= 5.8e7 replica-ticks,
  races up to ~30 000 ticks long at T = 3000); Δ = 1 … 128 (added 128 after the probe; 64 tu ≈ 6 t½ for sign).
  Controls: 4 jobs × 32 × 300 000 ticks per memoryless mode. Extrapolated 24 × (8 × 3e5 × 343 µs ≈ 820 s + ~60 s
  analysis) / 6 workers ≈ 60 min wall + controls; hard cap 2.5 h (`timeout 9000`), nice 5.
- 2026-11-13 12:15: full sweep launched (PID 63817, `timeout 9000`, nice 5, 6 workers). E8 jobs take 900 s each
  (estimate 880 s).
- 2026-11-13 12:31, interim look at inertia seed 1 only (6 jobs, 48 replicas; `ana940.py`, `look940.py`; numbers will
  change with the other seeds): t½ = 19.7 ticks (sign), 9.5 ticks (share).
  At Δ = 1 (the 0.5-time-unit tick) δ_mem is 0.04–0.11 at every T from 4 to 3000 (falls from ≈0.09 at T = 4 to ≈0.04
  at T ≈ 30–100, then flat within noise). δ_red falls from 0.016 to 2e-5. No T* at Δ = 1, 2, 4, 8, 16 for either
  readout. Direction: the heaviest outcome (w = 0.5) loses 4–6%, the light ones gain. Its fire set needs fewer cold
  bits, so its fire runs persist longer (smaller θ). The cluster-rate law p_iθ_i/Σ matches P_trig from T ≥ 11
  (χ² ≈ 0–5 over 3 outcomes), not at T = 4. Back-to-back frequencies sit on the single-tick law; repeats 0.91–0.95
  against 0.38.
  Clean (95% upper bound of δ_mem below δ_red at T = 4): sign from Δ = 64 (32 tu ≈ 3.3 t½), share from Δ = 32
  (16 tu ≈ 3.4 t½). There θ ≈ 0.9–1 and P_trig matches P_ref within 1σ at every T.
- 2026-11-13 12:15–13:15: full sweep, 32 jobs on 6 workers, 3635 s wall (estimate 60–62 min). E8 jobs 883–904 s each.
  Worst drift (energy or |M|²) 5.7e-8. P(heat) 0.7494 (sign), 0.7501 (share).
- Analysis fixes, all before the verdict: NaN → null in JSON (browser parse); control z-scores only on valid cells;
  added a 95% lower bound of δ_mem to sort every cell into clean / excess / unresolved (post hoc, after seeing the
  interim grid). Fit of δ_mem against spacing/t½ (`fit940.py`): post hoc.
- A cell is **valid** when the mean race length × 10 < the replica length and there are ≥ 200 independent races.
  All 20 T values are valid at every Δ.

## Results (2026-11-13; `results/summary.json`, `results/dashboard_final.html`, `results/dash_final.png`)
Files: `race940.py` (fire sets, race estimator, roof + control jobs), `run940.py probe|full`, `ana940.py`,
`report940.py` (derived numbers, verdict), `fit940.py` (post hoc fit), `check940.py` (estimator vs slow loop),
`look940.py` / `probe_look.py` (printouts). Words of job j0 per seed kept in `results/jobs/*_words.npz` for
re-analysis with other fire sets.

- **t½** (run 928's definition, in ticks of 0.5 tu): sign 20.8, share 10.0 (run 928: about 10 and 5 tu). *Known (run 928).*
- **Controls**: i.i.d.-bits and ideal coins reproduce the exact memoryless law r_i/Σr at every T (rms z 0.98/1.06
  and 0.92/0.94 for N = 3/8). Their Born deviation follows δ_red until noise. The estimator is right.
  *Redraw law: textbook.*
- **H1 (the brief) fails at run 928's tick.** At Δ = 1, δ_mem (debiased chi distance between triggered races and the
  single-tick law) is 0.083 / 0.108 (sign N = 3 / 8) and 0.078 / 0.100 (share) at T = 4. It falls to a plateau by
  T ≈ 30–90: median over T ≥ 92 is 0.047 / 0.065 (sign) and 0.032 / 0.041 (share), flat up to T = 3000. At T = 3000 a
  race is ~640 t½ long (sign). δ_red is 0.016 at T = 4, 7e-4 at T = 92 and 2e-5 at T = 3000. Every cell at Δ ≤ 8 is
  "excess" up to T ≈ 500–1500, then "unresolved" (noise). No T*. *New to us.*
- **H2 holds in size and direction, not exactly in form.** θ (chance that a fire tick starts a new run) is 0.08–0.17
  (sign) and 0.14–0.30 (share) at Δ = 1, rising slowly with T as the fire sets need more cold bits. The heavy
  outcome (w = 0.5) loses 3–8% at every T; the light ones gain. The run-start law P ∝ p_iθ_i fits P_trig for share at
  T ≥ 11 (χ² 31.5/34 for N = 3, 134/119 for N = 8). For sign it leaves a residual (102/34, 168/119), small next to the
  excess itself. At T = 4 it fails for both (χ² 340–850): the race is then too short for the run picture.
  Mechanism: *textbook* (extremal index, Leadbetter); its use here: *known, our reading*; the size for E8 walls:
  *new to us*.
- **H3 holds, sharper than predicted: δ_mem collapses on x = read spacing / t½.** At T = 4, sign and share walls at
  equal x agree within 0.001–0.002 (e.g. x = 0.77/0.80: 0.050/0.049; x = 1.54/1.60: 0.023/0.022; x = 3.08/3.19:
  0.005/0.006). The same holds for N = 8. Post hoc fit: δ_mem ≈ 0.10·exp(−0.94 x) (N = 3) and 0.11·exp(−1.05 x)
  (N = 8) at T = 4 (rms log residual ≤ 0.08). Crossing δ_red: interpolated x* = 1.8–2.0 (grid), fit 1.96 (N = 3) /
  2.20 (N = 8). At T = 11, x* = 2.35 / 2.38; at T = 32, x* = 2.89 / 2.40. *New to us.*
- **T* by the pre-registered rule** (ticks of the given spacing): none for Δ = 1–32 (sign) and Δ = 1–16 (share); T* = 4
  (the smallest swept) at Δ = 64 (3.1 t½, sign) and Δ = 32 (3.2 t½, share), and at every larger Δ. In those rows the
  clean cells are T = 4–16 and no cell shows excess. Beyond that δ_red falls below what we can resolve (95% bounds
  0.3–2%), so those cells are unresolved.
- **Cost per mark when clean**: at the clean grid points a triggered race lasts 316 base ticks (15.2 t½, sign) and
  159 base ticks (15.9 t½, share). With the fit, the cheapest clean mark is ≈ 9.3 t½ (N = 3) / 9.6 t½ (N = 8) at T = 4,
  i.e. ≈ 190 base ticks with sign walls. The cost rises with T (≈ 27 t½ at T = 11, ≈ 80–95 t½ at T = 32), because the
  redraw part falls as 1/T while the memory part falls only exponentially in the spacing. Runs 557–558's "about 300
  ticks per mark in E8" sits right at the sign grid point (316) if their tick is ours. Their notes are not on disk, so
  this is unchecked. T < 4 was not swept.
- **H4 holds.** Back-to-back mark frequencies sit on the single-tick law (median chi distance to the memoryless law
  for the achieved p: 0.4–1.6%, at the noise level). Successive marks repeat the same outcome 0.95→0.91 (sign N = 3,
  T = 4→3000), 0.93→0.88 (sign N = 8), 0.91→0.83 and 0.86→0.76 (share), against Σ P² = 0.38 / 0.18. *Textbook*
  (stationarity).

**Verdict.** Run 928's tick (0.5 tu) gives no clean-Born T at all: the memory excess plateaus at 3–6% and does not
fall with T. The bound is on how often the coin is read, not on T: reads must be at least ≈ 2 t½ apart (≈ 3 t½ for a
margin at T = 11–32). Then even T = 4 reads per mark is clean, and a clean mark costs ≈ 10–16 t½ of top time. In ticks
of 0.5 tu with sign walls that is ≈ 190–320 ticks per mark, and it grows with T. For the tower: its T must be counted
in fresh reads (one per ≈ 2–3 t½), not in steps of the top. The pre-registered prediction "T of at least a few t½"
was right about the scale of the time per mark and wrong about what sets it.

Open / not done: T < 4 (cheaper marks with larger redraw); other fire-set constructions (minimal cold bits per
outcome, or equalising θ across outcomes, which might cancel the bias at short spacing) — the saved words allow this
without new integration; resolving the excess below δ_red for T > 16 at Δ ≥ 64 (needs ~10× the data); runs 557–558's
tick definition.
