# Run 935 (2026-11-13): motion in the counts' field (numerics, desktop)

Every claim is labelled **textbook** / **known, our reading** / **new to us**.
Numerics only: Python/NumPy/SciPy (`.venv`). Live dashboard `dashboard.html` on port 5210.

Context (brief): run 933 (Lean, a side copy of the repository, `Physics/Profile933.lean`) gives on the BCC lattice
U = Q·G from the counts, M = (2/π)·Q, clock = ticks/heat = N(U), ruler = node count/n₀ = L(U). A single source
has M < ~0.9 lattice steps (Q < 2/G(0)), so this run uses weak-field tests only.

## Abbreviations and words
- **BCC**: body-centred cubic lattice, in cubic coordinates (run 933): sites x ∈ ℤ³ with all three
  coordinates of the same parity; the 8 hops are e = (±1,±1,±1). One hop has Euclidean length √3.
  |x| = Euclidean norm in cubic coordinates (run 933's `eucl`).
- **G**: the lattice Green's function G(x) = Σ_n Pⁿ(0,x) of the 8-neighbour hop; G(0) = 1.3932 (Watson);
  G ≈ (2/π)/|x| far away (**textbook**, Lawler–Limic). Tabulated here exactly (1D product series + analytic tail).
- **U = Q·G**, **M = (2/π)·Q** (run 933). **N(U) = (1 − U/2)/(1 + U/2)** (clock: own ticks per global step),
  **L(U) = (1 + U/2)²** (ruler: proper length of one cell). With U = M/r these are isotropic Schwarzschild
  (**textbook**).
- **Global step**: one update of the world; coordinate time t counts global steps.
- **c = √3**: Euclidean distance per global step of a free (U = 0) walker (one hop per step). Our reading of
  "light speed" in lattice units.
- **CRN**: common random numbers: the field run and the U ≡ 0 control use the same flip coins (a hash of
  walker id, own-tick index and component), so differences come from the field only.
- **GR**: general relativity. **1PN**: first post-Newtonian order.

## The test body (rule fixed before running)
Brief: a checkerboard / Dirac walker. It moves one step per local tick (pace = local clock, step length = local
ruler) and keeps its direction, flipping it at a fixed rate m per own tick. m = 0 is light. No other rule;
motion is not steered by U.

**Our reading (fixed here, before any code runs):**
- State: site x (BCC), direction d ∈ {±1}³ (one of the 8 hops), clock phase s ∈ [0,1), ruler progress p ∈ [0,1).
- Each global step: s += N(U(x)). If s ≥ 1 (an **own tick**): s −= 1, then
  1. **flip**: each component d_i changes sign independently with probability m;
  2. **step**: p += 1/L(U(x)); if p ≥ 1: p −= 1 and x += d.
- So one own tick carries the walker one ruler unit of proper length = 1/L of a cell; its coordinate speed is
  c·N/L, the isotropic-Schwarzschild coordinate speed of light (**textbook**, our reading of "step length the
  local ruler").
- Why per-component flips: the BCC hop is three independent 1D walks (run 933), so the walker is three 1D
  Feynman checkerboards, one per axis. A flip that only reverses d would keep the walker on one line forever.
  Variant F2 (checked once): on a flip (probability m) d is redrawn uniformly from the 8 hops.
- Clock and ruler enter through deterministic accumulators (s, p), not coins, to cut noise. Initial s, p are
  uniform in [0,1). Variant A′ (**clock only**, ruler removed: p += 1) is run as a control.
- "Averaged over flips" = averaged over the walker ensemble (classical stochastic reading). The amplitude
  (quantum) reading of the checkerboard is not run here; see "where the field could enter" below.

## Pre-registered numbers (from the brief; written before running)
1. Light (m = 0) bending: **4M/b** (Newton-only would give 2M/b).
2. Massive walkers, averaged over flips: perihelion shift **6πM/a** per orbit (weak field); Kepler,
   **period² ∝ a³**.
3. Equivalence: walkers with different m fall the same to the run's precision.
4. If walkers do not fall at all (no bending, no orbits), say so: the rule then needs the field to enter
   elsewhere; report where.
Not tested here: innermost stable orbit at 6M (needs M ≫ 1 lattice step; wait for run 934).

Decision rule (fixed now): a coefficient **matches** if the fit is within 2σ of the prediction and σ < 10 % of
it; it **fails** if it is more than 3σ away; otherwise **inconclusive**.

## Our prior expectation (written before running; to be checked, not assumed)
Under the reading above the walker's direction changes only by flips, flips do not read U, and the clock and
ruler change only the speed along the current direction. So:
- (L1) **m = 0 bending is exactly 0** for every b, both offset directions: a light walker is a straight line.
  → item 4 for light.
- (L2) Positive control, the field does enter the timing: **Shapiro delay** of a light walker =
  (1/c)·∫(L/N − 1) dl along its straight line ≈ (4M/c)·asinh(X/b) (**textbook** leading order).
- (L3) "Where": the arrival time T(b) of neighbouring straight light walkers tilts the front (the surface of
  equal arrival time) by α_front = c·|dT/db| = **4M/b** (2M/b in the clock-only control A′). This is Fermat /
  Huygens (**textbook**); a single walker cannot read it.
- (M1) Massive walkers released at rest (d uniform over the 8 hops) at radius a: **no Newtonian fall**. At early
  times (t ≪ 1/m) each walker keeps its direction; inward movers slow, outward movers speed up, so the centroid
  accelerates **outward** at (2/3)·c²M/a² (average of (d̂·r̂)² over the 8 hops is 1/3; v = c·N/L ≈ c(1 − 2U)),
  i.e. g_eff/g_Newton ≈ **−2/3** for every m. Later (t ≫ 1/m) a drift ∝ |∇L|/m, outward, so m-dependent:
  equivalence (item 3) fails beyond the flip time. Stationary density ∝ L/N (walkers linger near the mass).
- (M2) Tangential launches: **no bound orbits**, no Kepler law, no perihelion (the flip-averaged velocity decays
  as (1 − 2m)^k; there is no inertia to hold an orbit). m = 0 tangential walker: zero radial displacement vs
  control.
- Baseline (geodesics of the counts' metric ds² = −N²c²dt² + L²dx², U = M/r): 4M/b, 6πM/a, Kepler, to the
  integrator's precision (**textbook**; checks the measurement code).

Ranges: b ∈ {6, 8, 12, 16, 24, 32, 48, 64}; a ∈ {8, 12, 16, 24, 32}; m ∈ {0, 0.01, 0.03, 0.1, 0.3};
Q ∈ {0.6, 1.2} (M = 0.382, 0.764; U(0) = 0.836, 1.672 < 2). Directions: light along a body diagonal
(the only directions an m = 0 walker has) with face-diagonal and other offsets; massive releases on an axis
(a,0,0) and on a body diagonal (a,a,a)/√3; baseline rays along axis and diagonal.

## Log
- 2026-11-13 ~10:14 — notes and pre-registration written; no code run yet.
- 2026-11-13 10:18 — **Probe** (`run935.py probe`, small grid): 1.25e-7 s per walker-step (NumPy, one core),
  so the full run is minutes, not hours. Light (Q = 1.2, n0 = 200, b ≤ 11): deflection 0.0 exactly, Shapiro
  κ = 3.985 ± 0.028.
- ~10:16 — **G table** (`green935.py`): exact on |x_i| ≤ 64 (1D product series, 4e5 terms + analytic Gaussian
  tail); G(0) = 1.3932039292 vs Watson 1.3932039297. Anisotropy: G·|x|/(2/π) − 1 ≈ −0.48/|x|² on an axis,
  +0.38/|x|² on a body diagonal (−4.9e-4 at (32,0,0), +2.8e-4 at (20,20,20)). Outside the table: far field (2/π)/|x|
  (mismatch at the edge ≤ 1.2e-4 relative).
- ~10:19 — **Fit change before the full run** (probe finding, not a result change): reading U at the
  walker's current cell delays the speed change by about one step, so Δ(t) has a linear term. The trial fit
  ½gt² + jt³ (no linear term) could not absorb it and flipped the sign. The fall fit is now
  **Δ(t) = α + βt + ½gt² on t ∈ [1, a/(2c)]**, reported inward-positive as g_eff/g_N (GR/Newton +1, prior −2/3).
  Errors: standard error over antithetic pairs, inflated by the reduced χ² when it is above 1 (successive Δ(t)
  share walkers). Equivalence test: g_eff/g_N equal across m at each (Q, a, axis), same decision rule.
  Late drift: linear slope of Δ(t) over the second half of each run.
- ~10:18 — **Baseline** (`geo935.py`, textbook): weak-field limits light κ → 4.003 (clock only 2.000),
  perihelion κ_p → 6.000 (clock only 2.000 = PPN γ = 0), Kepler T²Mc²/(4π²a³) → 1.000. The measurement code
  reproduces GR. (A first version had an `np.unwrap` bug in the perihelion angle; fixed.)
- 10:22 — Full run started: `run935.py all` (light, fall K = 40 000, orbit K = 20 000 × 3000 steps, variants).
  Estimated about 5 min from the probe; capped at 20 min.
  (Times in this log are approximate to a few minutes; the run log `results/full.log` has exact stamps.)
- 10:22 — **Light done** (3 s). Walker deflection 0.0 exactly for all b ∈ [2.8, 136], both offset families,
  Q = 0.6 and 1.2; 0 direction changes. Arrival-time front: κ = 4.0006 ± 0.0001 (Q = 0.6), 3.9989 ± 0.0003
  (Q = 1.2); clock only 2.0003 / 1.9998. Delays match the discrete sum Σ(L/N − 1) along the path to ≤ 0.04 steps.
- 10:24 — Full run crashed at fall Q=1.2 diag a=16 m=0.03: points with se = 0 (t = 1, no walker moved yet) got weight 1e12 → singular fit matrix. Fix: drop se = 0 points, pinv. Rerun of everything.
- 10:26 — Second fit bug: se at t = 1 is 1.4e-17 (roundoff), weight 1e16 pinned the fit (σ printed 0.000). Floor se > 1e-9; fall and variant fits are recomputed from the stored Δ(t) curves in report935.py (no rerun needed).
- 10:27 — **Full run done** in 231 s (`results/full.log`; light 3 s, fall 82 s, orbit 142 s, variants 4 s).
  Report: `report935.py` → `results/summary.txt`, `results/dashboard_final.html`, `results/dash_final.png`
  (the preview pane was full again, 5 servers held by other chats, so the live dashboard was never opened there).
- 10:30 — Checks after the run: (i) the front κ moves by ≤ 0.0008 when b_min is 8, 16 or 32 → quoted with
  that spread as a systematic; (ii) fall fits at a = 16 have only 3 usable points in [1, a/2c] → not measured;
  (iii) m = 0 fall curvature depends on the window (shorter [1, a/4c]: −0.33…−0.85 ± 0.07–0.19, consistent
  with −2/3); the pre-registered window [1, a/2c] is what is reported.

## Results (2026-11-13)

**Item 1, light bending 4M/b: fails for the walker.** Bending is 0.0 rad exactly, for every b (2.8–136),
both offset families (face-diagonal and (1,1,−2)), both Q, with 0 direction changes. This is structural: an
m = 0 walker changes direction only by flips and has none. (**new to us**, though forced by the rule.)
The field *is* in the walker's timing:
- Shapiro delay equals Σ(L/N − 1) along the path to ≤ 0.04 steps (**textbook**, positive control).
- Front tilt c·|dT/db| (arrival-time difference between neighbouring straight walkers): κ = **4.000 ± 0.001**
  (Q = 0.6: 4.0006 ± 0.0004; Q = 1.2: 3.9989 ± 0.0009). Clock only (A′): **2.000 ± 0.0003**. Local tilts at
  finite b sit above 4 by O(M/b) (4.05 at b ≥ 16, Q = 0.6), like the geodesic baseline. Face vs other offsets
  agree. (Fermat/Huygens: **textbook**; that the counts' walkers carry exactly 4M/b in their arrival times,
  with the ruler supplying the second 2M/b: **known, our reading**.)

**Fall from rest (m > 0 "massive"; inward-positive g_eff/g_N, GR/Newton +1): no walker falls in.** Every
measured value is ≤ +0.06. m = 0 (isotropic release): **outward**, −0.57 ± 0.02 on the axis, −0.68…−0.72 on the
body diagonal (a = 48–64), pooled −0.627 ± 0.007. The prior −2/3 holds only as t → 0; the window adds
direction-dependent O(ct/a) terms (axis vs diagonal 4σ apart at a = 64). Clock only: −0.30 ± 0.03 (prior
−1/3). Why: inward movers slow down, outward movers speed up, and nothing turns them. (**new to us**: the
counts' walker "falls up" at about (2/3)·g_N.) Late drift is outward, ~1e-3 to 1e-4 per step; it is **not**
∝ 1/m (v·m runs 3e-6 to 5e-4), so that part of the prior was wrong.

**Item 3, equivalence: fails.** g_eff/g_N runs from about −0.6 (m = 0) through −0.5 (0.01), −0.35 (0.03),
−0.1 (0.1) to ≈ 0 (0.3) at every a, both directions, both Q; m vs m = 0 differs by up to 26σ. Flips wash out
the speed-gradient effect, so the response depends on m. Variant F2 (redraw on flip) gives the same pattern
(−0.55, −0.50, −0.33 at m = 0, 0.03, 0.1).

**Item 2, orbits, Kepler, perihelion: fails; not measurable.** Tangential launches at a = 17 and 31, 20 000
walkers, 3000 steps (the geodesic period at a = 32 is 871 steps): bound fraction r(T) < 2a is the same as the
control (e.g. 0.095 vs 0.089 at a = 31, m = 0.3; 0.000 vs 0.000 at m ≤ 0.01). ⟨r⟩_field − ⟨r⟩_control is
negative, but it is a time lag, not a fall: for m = 0 it is −9.94 / −8.97 against the Shapiro lag
−c·(2M/c)·asinh(L/b) ≈ −9.8 / −8.9 (the path is identical). For m > 0 it is about −2 to −3, flat, with no
oscillation. With no orbits there is no period and no perihelion. Massive walkers have no inertia: the
flip-averaged velocity decays as (1 − 2m)^k.

**Baseline (geodesics of the counts' metric, textbook):** light κ → 4.003 / 4.046 (M = 0.38 / 0.76; 2.000
clock only); perihelion κ_p → 6.000 / 6.002 (2.000 clock only = PPN γ = 0); Kepler T²Mc²/(4π²a³) → 1.000 / 1.002.

**Item 4, where the field must enter (our reading).** The counts reach this walker only through the pace
(clock) and the step (ruler), and both act along the walker's current direction. The direction update reads
nothing. So the field is in **arrival-time differences across neighbouring cells**, and that front carries
exactly 4M/b (clock + ruler). For motion to follow it, the direction update must see the front:
1. **An extended body** whose parts sit in neighbouring cells and tick on their own local clocks, so the
   body turns toward its slow side (marching-column refraction). This is Fermat's ray equation, so 4M/b and
   geodesics follow (**textbook** mechanism). This is not steering by U: each part obeys the same rule, and the
   turn comes from the body holding together.
2. **Amplitudes instead of probabilities** (the actual Feynman/D'Ariano–Perinotti walk): sum over flip
   histories with a phase per own tick, so the stationary-phase path is the geodesic. But a direction-keeper
   with m = 0 still cannot bend even then: light must be a two-component (Weyl) walker whose step mixes
   directions, not a direction-keeper.
3. **Massive bodies also need inertia**: something that keeps the flip-averaged velocity (a momentum or phase)
   which the classical flip erases at rate m. Without it there are no orbits, whatever the field does.
Not tested here: whether option 1 or 2 on the lattice gives 4M/b and 6πM/a with the right lattice corrections.
That is a natural next run.
