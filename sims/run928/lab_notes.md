# Run 928 (2026-11-13): same coins, roof and floor? (numerics, desktop)

Every claim is labelled **textbook** / **known, our reading** / **new to us**.
Numerics only: Python/NumPy/SciPy (`.venv`) plus a small C RK4 kernel (`top928.c`).
Live dashboard `dashboard.html` on port 5209.

Question (brief): read through the same NAND wall, does the E8 roof (Euler-type top) give the same coins as
the Critters box (runs 912/916)?

Not on disk: runs 903 and 912 (no notes or code found under a private folder). The roof's "race wall readout" is
taken from run 905 (share coin, see below); the box is taken from run 916 (`ca916.py`, copied unchanged) and
the floor law from run 924 (`Physics/Floor924.lean`).

## Abbreviations and words
- **Roof**: generalised Euler top dM/dt = [M, I⁻¹M] on a compact Lie algebra, I diagonal in an orthonormal
  basis, I_a ~ Uniform[1, 2] (run 905's "uniform12"). Algebras: **E8** (D = 248, run 905's checked compact
  basis X_α, Y_α, Z_k), **so(8)** (D = 28) and **so(16)** (D = 120) as checks. D = dimension = number of components.
- **Box**: the Critters Margolus block automaton on an L × L torus (run 916), n = L² cells.
- **Replica**: one independent start. Roof start: M uniform on the unit sphere |M| = 1. Box start: uniform
  random cells.
- **Wall bit h** (heat = 1). Box: NAND of the two cells (i, 2j), (i, 2j+1), a disjoint tiling of L²/2 H walls.
  Roof readout (a) **sign**: NAND(M_a > 0, M_b > 0) over a fixed set of disjoint component pairs:
  *generic* = a random perfect matching (seed 928); *sameroot* (E8 only) = X_α with Y_α (120 walls) and Cartan
  pairs Z0Z1, Z2Z3, Z4Z5, Z6Z7. Roof readout (b) **share** (run 905's race coin): heat_a = 1 when the share
  s_a = M_a²/|M|² is in the top θ = 3/4 of its law. On the sphere s_a ~ Beta(1/2, (D−1)/2) exactly
  (**textbook**), so the threshold is the exact quantile and P(heat) = 3/4 like the box.
- **c(t)**: same-wall lagged covariance E[(h_s − 3/4)(h_{s+t} − 3/4)], known-mean estimator, pooled over walls,
  time origins and replicas. **ε(t) = 2|c(t)|**: total variation between the joint law of (h_s, h_{s+t}) and the
  product law (**textbook** for two bits; same ε as runs 916/920).
- **Lag t**: box in steps; roof in time units (snapshots every 0.5, RK4 dt = 0.1, |M| = 1).
- **Equal-time pair covariance**: E[(h_a − 3/4)(h_b − 3/4)] for distinct walls a ≠ b at the same time.
- **Null**: the same estimator with the late read taken from another replica (true c = 0).
- **Error bars**: bootstrap over independent units after summing every row for that unit (run 916's lesson):
  roof unit = replica (within an inertia draw), box unit = word of 64 replicas.
- **Floor**: the long-lag value of c(t) where it stops changing. **Conserved values C**: box: the
  alternating-frame particle number N (run 916/924); roof: energy E = ½Σ M_a²/I_a, |M|² (fixed to 1 here) and
  the Casimirs.
- **g(C) = P(heat | C)**. **Law of total covariance** (**textbook**): if the dynamics mixes within each level
  set of C, then c(t) → Cov(g(C), g(C)) = Var g(C) as t → ∞ (box at odd lags: Cov(g(N), g(n − N))).
- **t½**: the first lag where ε(t) − floor drops below half of its largest value (after the peak).
- **Sign automorphism**: a diagonal ±1 map of the basis that preserves all structure constants
  (d_a d_b d_c = 1 whenever f_abc ≠ 0). It commutes with a diagonal inertia, so it is a symmetry of the top
  and fixes E and every Casimir.

## Build and checks (2026-11-13)
- Copies: `lie905.py`, `world905.py`, `results/e8_compact.npz` (run 905, Jacobi exhaustive 1e-14, Killing
  −60δ); `ca916.py` (run 916, checked against the Lean rule table); `e8_reflections.py` (run 908).
- `top928.c`: RK4 for dM_c/dt = Σ_{a<b} g_abc M_a M_b (run 905's halved form) in C. Against run 905's NumPy
  RK4 after 50 steps: max difference 6e-17 (so(8)), 3e-17 (so(16)), 3e-17 (E8).
  Speed per replica-step: so(8) 1.1 µs, so(16) 6 µs, E8 64 µs (NumPy batched E8 was 296 µs per replica).
- `box928.py`: per-replica bit counts checked against a slow loop; alternating-frame N conserved (checked).
- `sym928.py` (`results/symmetry.json`): sign automorphism groups by F2 elimination over all nonzero f_abc:
  so(8) 2^7, so(16) 2^15 (conjugation by diag(±1), **textbook**), E8 2^9 = the 2^8 order-2 torus elements
  times the Cartan involution θ (X ↦ X, Y ↦ −Y, Z ↦ −Z) (**known, our reading**; run 908 had only the torus).
  Every single component can be flipped. Every wall in every pairing can be flipped (some automorphism flips
  M_a M_b) except the four Cartan walls Z–Z of the E8 sameroot pairing. Consequence (**new to us**, a short
  argument): for every flippable sign wall, P(heat | E, Casimirs) = 3/4 exactly, because the sphere start law
  is invariant under the automorphisms and the inner ones fix every conserved value.
  Correction found while building (2026-11-13, before the sweep): for so(2k), a flip with det = −1 is an outer
  automorphism and reverses the Pfaffian (checked numerically). The det = +1 flips alone still flip every single
  component and every generic wall (`so_inner_check`: True for so(8) and so(16)), so the conclusion stands.
  E8 has no outer automorphisms, so θ and the torus elements are inner and fix all Casimirs (**textbook**).

## Probe (2026-11-13)
- so(8), 32 replicas, 1024 time units, lags 0.5 … 512: 0.35 s in all. Drift |M|² 7e-9, E 5e-9.
  P(heat) 0.752 (sign), 0.750 (share). Equal-time cross-wall covariance: sign −1.9e-4 (noise), share −9.5e-4
  (sphere formula below: −10.8e-4). c(t), sign: 0.18, 0.16, 0.097, 0.0076, 0.0028, −0.0006 at
  t = 0.5, 2, 8, 32, 128, 512. Share: 0.175, 0.140, 0.049, 0.009, 0.0049, 0.0017. so(8) is slow at long lags
  (run 905 saw single so(8) walls with τ ≈ 97).
- E8, 16 replicas, 512 time units: 6.6 s. Drift 4e-10. P(heat) 0.7498 / 0.7500 / 0.7493. Equal-time share
  covariance −1.3e-4 (formula −1.18e-4). c(t), sign: 0.18, 0.17, 0.11, 0.0085, −0.001 at t = 0.5, 2, 8, 32, 128;
  share: 0.18, 0.14, 0.048, 0.0009, 0.0001. Sign coins forget more slowly than share coins at short lags
  (a sign flips only when M_a passes through 0).
- Box timing (16384 replicas): L = 64 ≈ 11 ms/step, L = 128 (8192 replicas) ≈ 25 ms/step.

## Full sweep plan (fixed before launch)
- Roof: so(8), so(16), E8; inertia seeds 1–4; replicas per inertia: so(8) 256, so(16) 128, E8 128 (jobs of 32
  or 64). Burn-in 100 time units (does nothing for the sphere start, done anyway), then T = 4096 time units,
  snapshots every 0.5. Lags 0.5 … 2048 time units (24, log spaced).
- Box: L = 8, 16, 32, 64, 128; 16384 replicas (8192 at L = 128), 4 jobs each; reads at t0 = 0 and 1;
  lags 1 … 4097 steps (44, log spaced, each as an even/odd pair).
- Extrapolated cost: roof ≈ 512 E8 replicas × 42 000 steps × 64 µs ≈ 1400 CPU-s + so(n) ≈ 180 CPU-s +
  lag sums ≈ 300 CPU-s; box ≈ 300 CPU-s. ≈ 2200 CPU-s on 6 workers ≈ 6–8 min wall. Hard cap 30 min.
- Floor prediction (static, no dynamics): sample the stationary law (sphere) for each inertia, compute h and
  the conserved values, regress h_a on a quadratic polynomial in the standardised conserved values
  (energy; so(n): tr M⁴, tr M⁶, Pfaffian for so(8), plus tr M⁸ for so(16); E8: tr ad⁸, tr ad¹² on a sub-sample),
  two-fold cross-fitted; predicted floor = mean over walls of Cov(ĝ_a from one fold, h_a in the other).
  Box: the same pipeline with N, and run 924's exact formula.

## Pre-registration (written 2026-11-13 before the full sweep)
"Same coins" would mean all three of: (S1) same P(heat) and same equal-time pair structure, (S2) the same tail
power, (S3) a floor that the conserved quantities explain, through the law of total covariance, in both.

- P1 (exact; textbook for box and share, symmetry argument for sign): P(heat) = 3/4 at every time, in box and
  roof, for every readout.
- P2 (equal-time pair covariance between distinct disjoint walls): box 0 exactly (product start, stationary);
  roof sign 0 exactly (signs of a uniform sphere point are i.i.d. fair, **textbook**); roof share negative,
  ≈ −2[zφ(z)]²/(D − 1), z = Φ⁻¹(1 − θ/2) = 0.3186 (run 905's formula, θ = 3/4): −0.0292/(D − 1) =
  −1.08e-3 (so(8)), −2.45e-4 (so(16)), −1.18e-4 (E8). So S1 already differs for the share readout and agrees
  for the sign readout.
- P3 (tail): box ε falls as a power law t^−α with α ≈ 1 (run 916: diffusive tail of the conserved density,
  **known, our reading**). Roof: no conserved local density, chaotic mixing → faster than any power before the
  floor (local log-slope keeps steepening; run 905 saw faster-than-exponential decay of the share coin).
  Prediction: S2 fails (not the same tail power).
- P4 (sign of c): box c > 0 at even lags and < 0 at odd lags at long lags (complementary frames). Roof: no
  parity alternation; the sign readout may undershoot below 0 at intermediate lags (components oscillate).
- P5 (floors and their prediction):
  box: Var g(N) = (2n−1)/(8n(n−1)) (even), −(2n−3)/(8n(n−1)) (odd) (run 924, exact), e.g. L = 16: ±9.8e-4.
  roof sign walls: floor 0 exactly wherever a sign automorphism flips the wall (all walls except E8 Z–Z), given
  mixing within shells. E8 sameroot Z–Z walls (4 of 124): may be nonzero; pooled effect at most 4/124 of theirs.
  roof share walls: floor > 0, same sign at all lags; leading term from the energy alone (linear response
  around the sphere): ≈ κ²/(2D) with κ = 2zφ(z) = 0.2417, i.e. 0.0292/D = 1.04e-3 (so(8)), 2.4e-4 (so(16)),
  1.18e-4 (E8). Casimirs add a little for so(n) (quartic Casimirs tr M⁴, Pf move the 4th moments of the
  shares); for E8 nothing at quartic order (E8 has no quartic Casimir; degrees 2, 8, 12, …).
  Test: measured floor = regression-predicted floor within 2σ for every system. A measured floor above the
  prediction would mean the top does not mix within its shells (extra near-invariants).
  Prediction: S3 holds for both, but the floors differ in form (alternating ±1/(4n) vs one-signed ~0.03/D,
  and exactly 0 for the sign readout).
- P6 (shape): after rescaling time by each system's t½, box and roof curves do not overlay (power law vs
  steeper); the box curves for different L overlay each other before the floor.
- Verdict rule: "same coins" only if S1, S2, S3 all hold for the sign readout or for the share readout.
  Predicted verdict: not the same coins; same P(heat), different tail; floors explained by conserved values
  in both but with different form.

## Log
- 2026-11-13: run set up, checks above, probe above, pre-registration above.
- 2026-11-13 01:03–01:09: full sweep, 60 jobs on 6 workers, 379 s wall (extrapolated 6–8 min). E8 jobs 102–112 s
  each. Drift: worst |M|² or energy 3e-8 (so(8)), 2e-9 (E8). Null calibration: rms z = 0.6–1.3 per series.
- Floor prediction (`floor928.py`, 01:10–01:18): so(8) 4×400k, so(16) 4×200k, E8 4×200k static samples
  (+ 4×100k with tr ad⁸, tr ad¹², checked tr ad² = −60|M|² to 3e-14). Pfaffian checked against det (1e-16),
  after fixing a sign bug in the elimination (used row k+1 where column k+1 is needed). Box pipeline vs run
  924's exact formula: agree within 1σ at L = 8…128.
- Analysis fixes, both before looking at the verdict but after seeing the curves (labelled post hoc):
  (1) the flat-floor picker accepted a tail with one 4σ point (χ²/dof < 2 alone); now every tail point must also
  be within 3σ of the tail mean. (2) Shape curves are cut where c − floor < 2σ or at the flat start.
- Lesson again: `pgrep -f "run928.py full"` in an until-loop matches the loop's own shell, so the wait never
  ends. Wait on the PID or on the job-file count instead.

## Results (2026-11-13; `results/summary.json`, `results/dashboard_final.html`, `results/dash_final.png`)
Scorecard against the pre-registration:
- P1 holds. P(heat) = 0.7493–0.7501 in every system and readout (each within 2σ of 3/4). *Textbook / symmetry.*
- P2 holds exactly as written. Equal-time disjoint-wall covariance: box |c| ≤ 5e-5 (all ≤ 1.9σ), roof sign
  7e-6 ± 5e-6 (E8), 9e-6 ± 1.1e-5 (so(16)), −4e-5 ± 3e-5 (so(8)). Roof share: E8 −1.18e-4 ± 0.015e-4 (formula
  −1.18e-4), so(16) −2.45e-4 ± 0.03e-4 (−2.45e-4), so(8) −1.09e-3 ± 0.02e-3 (−1.08e-3). Run 905's formula holds
  at θ = 3/4 with no fit. *Formula: new to us (run 905); confirmation at θ = 3/4: new to us.*
- P3 holds for E8 and so(16), not cleanly for so(8). Box: c ∝ k^−α, α = 1.04 (local slopes 0.6–1.7, no trend)
  at L = 128, 0.98 at L = 64. *Known, our reading* (diffusive tail). E8: local slope steepens 2.3 → 4.5 (share),
  2.1 → 4.9 (sign), so the decay is faster than any power. so(16): 1.8 → 3.0. so(8): 0.7–2.4 with no clear trend
  over t = 14–300, so its tail looks roughly like the box's over a decade (post hoc).
- P4 holds. Box: c > 0 at even k, c < 0 at odd k, at all long lags. Roof: c > 0 at every lag before the floor,
  no parity effect. Late negative values (sign readout) are within 2σ of 0.
- P5: holds for box, E8 and so(16); fails for so(8).
  Box floors (even / odd ×1e-4): L = 8: 40.4 ± 1.2 / −38.2 (pred 39.4 / −38.8); L = 16: 9.87 ± 0.26 / −9.79
  (9.78 / −9.75); L = 32: 3.09 ± 0.27 / −2.37 (2.44 / −2.44); L = 64: 0.75 ± 0.07 / −0.42 ± 0.13 (0.61 / −0.61);
  L = 128: 0.14 ± 0.06 / −0.24 ± 0.05 (0.15 / −0.15). χ² ≈ 16 for 10 floors (p ≈ 0.1). Conditioning on each
  replica's own N does not remove the 2σ points, so they are noise at this sample size.
  E8 share: 1.18e-4 ± 0.10e-4, prediction from the energy 1.21e-4 (per inertia 1.20/1.18/1.24/1.22e-4); the
  linear-response formula κ²/(2D) = 0.0292/D gives 1.18e-4. E8 Casimirs (tr ad⁸, tr ad¹²) add ≤ 4e-7. That fits
  E8 having no quartic Casimir. *New to us.*
  E8 sign: −1.7e-5 ± 1.7e-5 (generic), +2.9e-5 ± 2.0e-5 (sameroot), predicted 0. The four unflippable Z–Z walls:
  −0.7e-5 ± 9.5e-5, also 0. *Symmetry argument new to us; confirmed.*
  so(16): share 2.95e-4 ± 0.22e-4 vs 2.60e-4 (1.6σ); sign −1.9e-5 ± 4.8e-5 vs 0.
  so(8): share 1.60e-3 ± 0.08e-3 vs 1.37e-3 (3σ; Casimirs give 0.07e-3 of the prediction); sign 2.6e-4 ± 0.6e-4
  vs 0 (4.5σ). Both are still falling at t = 512–2048, so "floor" here is an upper bound on a slow tail. The
  sign coin's per-replica long-lag covariance spreads 1.39× wider than the shuffled null (E8 1.09, so(16) 1.10).
  So a few so(8) trajectories keep memory far longer than the rest. They have not mixed within their shells by
  t = 2048 (*known, our reading*: sticky regions of a mixed phase space give slow, power-like tails; only 28
  dimensions here).
- P6 holds. After rescaling time by t½ (box ≈ 5 steps; roof share ≈ 5, sign ≈ 10 time units), the box curves
  for L = 64 and 128 overlay on a 1/x line. At t/t½ = 8 they keep 9–10% of the peak. E8 keeps 0.13% (sign) and
  0.22% (share), so(16) 1.1%, so(8) 2–4%. The roof curves bend away from the box after t/t½ ≈ 2.

**Verdict: not the same coins.** P(heat) is the same (by construction). For the sign readout, the equal-time
independence of disjoint walls is the same too. In both systems the floor is what the conserved quantities give
through the law of total covariance (box: particle count; E8 roof: energy; sign walls: zero by symmetry). The
tail differs: diffusive 1/t in the box, faster than any power in E8 and so(16). The floors differ in form:
box ±1/(4n) alternating with the parity of the lag; roof share one-signed ≈ 0.029/D; roof sign exactly 0. Read
through sign walls the E8 roof forgets completely, while the box never does in a finite box. The pre-registered
verdict rule (S1 ∧ S2 ∧ S3 for one readout) fails on S2 for both readouts. so(8) (D = 28) is the only roof that
comes close to the box's tail, and it is also the only one that fails S3. Both of those are post hoc.

Open / not done: so(8) beyond t = 2048 (does the sign tail reach 0?); Lyapunov spectra per replica, to tie the
sticky so(8) replicas to near-regular motion; E8 with log-uniform inertia (run 905 showed only D matters there).
