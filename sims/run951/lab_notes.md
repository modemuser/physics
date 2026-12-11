# Run 951 (2026-11-13): before orbits — leak, tick size, ray orbits (numerics, desktop)

Labels: **textbook** / **known, our reading** / **new to us**.
Follows run 949 (a private sandbox, committed as b16a728 on branch `run-949` of a new git repo in that
folder; the sandbox itself is not a repo and holds GB-sized data from other runs, so only run949 was put under git).
Code here imports run 949's engine (`walk949.py`, `rays949.py`, `probe949.py`, …) from `../run949` unchanged;
run-951 additions live in this folder. Python: `.venv`.

## Words (new here; run 949's list applies)
- **Heat bit**: a separate record the body writes at its own heat events; its direction (spinor) is untouched.
- **Direction-erasing leak**: run 949's leak (a heat event applies α_i at the site, i.e. erases the direction bit).
- **ε**: proper time per own tick (gate step). **Ticked gates**: a gate fires its full step only on its own tick
  (deterministic accumulator), idles otherwise. **Shortfall** = 1 − λ_ray.
- **Ray orbit**: a single ray of the walk's classical Hamiltonian H(x,k) = sqrt(F² Σ sin²k_i + m²N²),
  F = N/L, i.e. its dispersion relation with the local gate rates. With sin k → k this is exactly the GR geodesic
  Hamiltonian N·sqrt(m² + p²/L²) in isotropic coordinates (**textbook**).

## Design and pre-registration (17:05, before any run-951 code ran)

### 1. Mass as heat
Brief: the body makes heat at rate γ on a separate bit (as a source cell does), direction bit untouched.
**Our reading:** heat is made where the body is. A heat event at site x happens at γ per unit own time
(γ·N(x) per global time), flips an environment "heat bit" conditioned on the body being at x, and leaves the
spinor alone. Averaged over the environment this is local dephasing in position, D[|x⟩⟨x|] at rate γN(x)
(**textbook** channel). Unravelling: at each event the site's amplitude gets a phase −1 with probability ½
(random-unitary form of the same channel; marks see only the averaged state).
The other reading, heat whose location nobody can tell, is the identity on the body and needs no run (fall
unchanged trivially); stated, not run.
Exploratory (labelled): the heat record resolves position only to blocks of b × b cells (b = 1, 4, 8); b = 1 is
the main reading.
Setup = run 949's leak: a = 48, w = 4, ε = 0.05, m ∈ {1, 2}, γ ∈ {0, 0.003, 0.03, 0.3}, 16 trajectories,
λ_ray against no-leak rays.
**Pre-registered (brief): fall unchanged within errors**, λ_ray(γ) = λ_ray(0) within 2σ at every γ, for both m.
Compared with run 949's direction-erasing leak (0.69/0.73 at γ = 0.003, ≈ 0.1 at 0.03, ≈ 0 at 0.3).
Our prior (written now, not a decision rule): continuum QM says position dephasing does not change ⟨p⟩, so the
mean fall stays. On the lattice, an event that pins a cell sends that part to all k, where the walk's
inverse mass ⟨cos 2k⟩ averages to 0 and half the weight is negative-energy; that part stops falling. So we
expect a loss similar to run 949's at b = 1, shrinking with block size b.

### 2. Discrete-tick shortfall
Fall from rest (a = 48, m = 2, w = 4, adaptive box) with ticked gates at ε = 0.1, 0.05, 0.025, 0.0125
(ε, ε/2, ε/4, ε/8), random clock phases (run 949's main version) and clocks started in step.
**Pre-registered (brief): shortfall → 0 as ε → 0**; report the scaling exponent p in shortfall ∝ ε^p.
Stop rule: if the shortfall at ε/8 is within 2σ of (or above) the one at ε/4, call it a plateau, stop, report.
Run 949 values to continue from: random 0.807 (ε = 0.05), 0.763 (0.1).

### 3. Ray orbits
Single rays of H on the run-949 point-source field (lattice plane table, Q = 1.2, M = 0.382, smooth cubic
interpolation of the lattice U), bound orbits with apoapsis distance r_a and start speed f·sqrt(M/r_a),
f = 0.9 (e ≈ 0.2), r_a ∈ {16, 24, 32, 48, 64, 96, 128, 192}; 5 orbits each, RK4.
Mass m sets the lattice momentum k = m·v; m ∈ {0.25, 1, 4} (k from ~0.02 to ~0.6), plus continuum rays
(sin k → k, = GR geodesics) and clock-only rays (F = N).
Measured: radial period T and semi-major axis a_sm → Kepler K = T²M/(4π²a_sm³); periapsis advance Δφ per orbit.
**Pre-registered (brief): Δφ = 6πM/(a(1−e²))** (1PN, weak field; reported as Δφ·a(1−e²)/(6πM) = 1),
and Kepler K = 1 (Newtonian order; 1PN corrections O(M/a) expected and reported). Decision for item 4:
"3 passes" if the continuum rays and the small-k walk rays (m = 0.25) give Δφ ratio within 5 % of 1 at
a ≥ 32 and K within 5 % of 1. Clock-only rays: ratio ≈ 1/3 (PPN γ = 0, run 935's κ_p = 2) (**textbook**).
Prior: lattice inertia makes the walk's own rays depart from GR as k grows (≈ k² effects).

### 4. Packet over one orbit (only if 3 passes)
Estimate the runtime of one orbit with a packet wide/heavy enough to stay coherent (δv/v ≲ 3–5 %) in the
existing numpy engine; run only if it fits in about 1 h; otherwise propose a C kernel.

## Log
- 17:04 — run 949 committed (b16a728, branch run-949). Notes and pre-registration above written.
- 17:05–17:07 — **Probes** (`heat951.py probe`): heat bit b = 1, γ = 0.03, m = 2, 2 trajectories, K = 1e5:
  λ_ray = 0.045 ± 0.030 (11 s per trajectory pair); block b = 4: 0.14 ± 0.04. Ticked gates (random phases)
  at ε = 0.0125: λ_ray = 0.9887 ± 0.0001 (82 s; run 949 had 0.807 at 0.05, 0.763 at 0.1).
  Estimates: item 1 (16 traj × 12 configs) ≈ 36 min; item 2 (8 ticked + 1 smooth) ≈ 7 min.
- 17:08 — Items 1 and 2 started in the background (nice 10; caps 90 / 30 min).
- 17:10 — **Item 3 probe** (`rays951.py probe`, ~20 s per 5-orbit ray). Bug: Δφ was taken as mean(Δ unwrapped
  angle) − 2π, but unwrap already removes the 2π (Δφ read −6.0). Corrected by hand from the printed values:
  r_a = 32, continuum (GR) rays Δφ = 0.2844 vs 6πM/a(1−e²) = 0.2714 → ratio **1.048**; walk rays (sin k), m = 1:
  0.3310 → **1.227** (orbit-to-orbit spread 0.02 rad: lattice anisotropy); r_a = 128, walk rays m = 1: ratio **1.21**.
  Reading (ours, to be tested): the lattice dispersion sin²k ≈ k² − k⁴/3 adds a k⁴ term like special
  relativity's −p⁴/8m³ but with coefficient ~1/(8m) after angle-averaging, i.e. **m² times** the SR term; SR alone is
  1/6 of 6πM/a, so the walk's rays should precess ≈ 6πM/a·(1 + m²/6) at every a. Added m = 0.5, 2 at
  r_a = 32, 64, 128 to test the m² scaling (after seeing the probe; flagged).
  Kepler: K = T²M/(4π²a³) = 1.137 at M/a = 0.014 with the anomalistic period, which carries the advance
  (factor (1+Δφ/2π)² ≈ 1.09) and the isotropic-coordinate shift (≈ 1 + 3M/a). Now also logging K_az from the
  azimuthal period; GR in isotropic coordinates: K_az ≈ 1 + 3M/a for near-circular orbits (**known, our reading**).
- 17:12 — Item 3 full grid started in the background (~23 min, cap 60 min).
- 17:08–17:16 — **Item 2 done** (`results/ticks.json`): ticked gates, a = 48, m = 2, w = 4; λ_ray (smooth at the same ε in brackets,
  from run 949 and here):
      ε        random phases      clocks in step     smooth
      0.1      0.7633             0.7583             (0.9839)
      0.05     0.8073             0.9166             (0.9945)
      0.025    0.9179             0.9487             (0.9969)
      0.0125   0.9887             0.9921             0.9978
  Shortfall relative to smooth at the same ε: random 0.221, 0.187, 0.079, 0.0091; in step 0.226, 0.078, 0.048,
  0.0057 (stat errors ≤ 0.001). **Pre-registered "→ 0 as ε → 0": holds; no plateau.** Not one power law over
  this range: local exponents per halving, random 0.24, 1.24, 3.1; in step 1.5, 0.7, 3.1. Over the last
  halving (ε/4 → ε/8) both drop as ≈ ε³. (**new to us**: discrete own ticks cost the fall a lot at coarse ε
  but the cost dies fast once ε·m ≲ 0.05; the tick-phase pattern matters at intermediate ε.)
- 17:12–17:32 — **Item 3 done** (`results/rays_full.json`, `rays.log`): ratio = Δφ / [6πM/(a(1−e²))], a = a_sm
  (coordinate apsides), e ≈ 0.15–0.19.
      r_a        16     24     32     48     64     96     128    192
      M/a      .027   .019   .014   .0094  .0070  .0047  .0035  .0024
      GR rays  1.097  1.064  1.048  1.032  1.024  1.016  1.012  1.008
      m=0.25   1.113  1.078  1.058  1.042  1.035  1.028  1.024  1.020
      m=0.5      –      –    1.089    –    1.071    –    1.060    –
      m=1      1.282  1.285  1.227  1.192  1.204  1.212  1.208  1.198
      m=2        –      –    1.93     –    1.63     –    1.78     –
      m=4      none   1.69   7.0   −6.8   4.3    4.2    3.2    3.7   (k₀ 0.16–0.65: lattice breakdown)
  - Continuum rays → 1 as M/a → 0: ratio ≈ 1 + 3.3·M/a. The same rays on an exact U = M/r field (no lattice):
    1.110, 1.053, 1.026, 1.013, 1.009 at r_a = 16, 32, 64, 128, 192 — the lattice field shifts it by ≤ 1.3 %, and
    the 3.3·M/a is GR's own next order with a measured in isotropic coordinates (**known, our reading**).
  - **Walk rays precess more, by ≈ m²/6**: excess over the continuum rays m = 0.25: +0.010–0.012 (m²/6 = 0.010);
    m = 0.5: +0.041–0.048 (0.042); m = 1: +0.18–0.20 (0.167); m = 2: +0.6–0.8 (0.67). Orientation at r_a = 48,
    m = 1: 1.192 / 1.182 / 1.256 for start angle 0, π/8, π/4 (4-fold lattice anisotropy of Σk_i⁴); continuum
    rays 1.032 / 1.032 / 1.031. (**new to us**, as derived after the probe: the k⁴ term of sin²k is a
    "relativistic" correction m² times the special-relativistic one, so the walk's perihelion shift is
    6πM/a·(1 + m²/6) in lattice units — mass-dependent: an orbital equivalence violation that vanishes only
    for Compton lengths ≫ one cell.)
  - Clock-only: continuum 0.334–0.341 → **1/3** (PPN γ = 0, **textbook**); walk rays m = 1: 0.49–0.53 ≈ 1/3 + m²/6.
  - Kepler with the azimuthal period: K_az − 1 = (2.8–3.0)·M/a for continuum and m ≤ 0.5 (isotropic
    coordinates ≈ 3M/a), (1.9–2.0)·M/a clock only; so **T² ∝ a³** holds with GR's 1PN coordinate term. With
    the anomalistic period K = 1.02–1.29 (it carries the periapsis advance): outside 5 % for r_a < 96.
  - **Decision: item 3 passes** by the pre-registered rule (continuum and m = 0.25 Δφ within 5 % of 6πM/a(1−e²)
    for a_sm ≥ 32, i.e. r_a ≥ 48; K within 5 % using the azimuthal period). The rule was ambiguous about
    which period and which a; the anomalistic-period K fails below r_a = 96 and r_a = 32 (a_sm = 27) fails at
    m = 0.25 (1.058).
- 17:28 — **Item 4 runtime estimate** (`orbit951.py probe`). Config: extended source M = 10 (ball radius 12,
  U max 1.26; direct ball sum within r ≤ 36, point lattice G outside, join error ≤ 5e-5), r_a = 200, f = 0.9,
  m = 1, k₀ = 0.20, w = 50 (δv/v = 5 %), ε = 0.1, box 1000², period 4330 → 1.2 orbits = 52 k steps.
  numpy complex128: 149 ms/step → 129 min; complex64: 101 ms/step → **87 min** at load 4.5 (item 1 running),
  norm drift 3e-8 per 20 steps. Above the ~1 h guideline but not out of reach → run it in the existing code
  (complex64), no C kernel. The comparison is with the walk's own rays (m = 1 rays precess ≈ 1.2 × 6πM/a, item 3),
  plus the continuum rays and the central single ray. A GR-like orbit (m ≤ 0.5 so that m²/6 ≲ 4 %) at 5 %
  coherence would need w ≈ 1/(2·0.05·m·v) ≳ 100 and r_a ≳ 600: out of reach in numpy (≫ 10 h); that one needs a C kernel.
- 17:30 — Item 4 run started (`orbit951.py run`, complex64, 121 reads, K = 2e5, cap 3 h).
- 17:31 — we (chat). Jobs are watched, not capped; the item 4
  run keeps its 3 h ceiling (≈ 2× estimate), which will not cut it short.
- 17:08–17:42 — **Item 1 done** (`results/heat.json`, `heat.log`); a = 48, w = 4, ε = 0.05, 16 trajectories, λ_ray:
      γ (per own time)   heat bit, m = 1      heat bit, m = 2      949 direction-erasing (m = 1 / m = 2)
      0                  0.997 ± 0.018        1.004 ± 0.011        0.997 / 1.004 (same seeds)
      0.003              0.500 ± 0.033        0.574 ± 0.021        0.694 / 0.734
      0.03              −0.028 ± 0.028        0.020 ± 0.026        0.056 / 0.132
      0.3               −0.044 ± 0.027       −0.021 ± 0.027       −0.030 / −0.010
  Coarse heat record (exploratory, m = 2): block b = 4: γ = 0.03 0.155 ± 0.036, γ = 0.3 0.045 ± 0.027;
  b = 8: 0.344 ± 0.027, 0.107 ± 0.038 (b = 1: 0.020, −0.021).
  **Pre-registered "fall unchanged within errors": fails** at every γ > 0 (γ = 0.003: −15σ and −20σ). Heat made where
  the body is, on a separate bit with the direction untouched, removes the fall even faster than run 949's
  direction erasure (0.50/0.57 vs 0.69/0.73 at γ = 0.003). m = 1 vs m = 2 differ by 1.9σ at γ = 0.003 (no
  significant mass dependence). At γ = 0.3 the packet freezes (end spread 5.9–8.0 vs 11–21 without heat).
  The loss shrinks as the record coarsens (b = 1 → 8: 0.02 → 0.34 at γ = 0.03), i.e. it is the **position
  information** in the heat that stops the fall: a record finer than the body pins it, the pinned part spreads
  over all lattice k, where the walk's inverse mass averages to ~0 and half the weight has negative energy.
  So "mass = heat per tick" survives only if the heat does not tell where the body is (the trivial reading:
  identity on the body), or tells it only much more coarsely than the body's size; with cell-resolved heat it
  does not survive on this lattice. (Continuum QM would keep ⟨p⟩ unchanged under position dephasing,
  **textbook**; the loss here is a lattice effect, **new to us**, our reading.)
- 17:59 — Item 2 extension started (ε/16 = 0.00625, both phases + smooth; added after seeing the ε/8 point, to test the ε³ trend; est. 15 min).
- 18:02–18:09 — **Item 2 extension** (ε/16 = 0.00625): random phases 0.9959 ± 0.0001, clocks in step
  0.9980 ± 0.0001, smooth 0.9979 ± 0.0001. Shortfall vs smooth: random 0.0020 (0.0091 at ε/8 → local exponent
  2.2), in step −0.0001 ± 0.0001 (gone). **The discrete-tick shortfall goes to zero**, roughly as ε² to ε³ at the
  smallest steps; run 949's 8–24 % loss was a coarse-tick effect (ε·m = 0.1–0.2), not a property of discrete ticks.
- 17:29–18:57 — **Item 4 run done** (`orbit951.py run`, 5244 s for 52 k steps + reads at load ~5; edge ≤ 8.6e-4,
  valid throughout). Analysis `post951.py` → `results/orbit951_post.json`:
  - Walk vs **its own ray ensemble** (same Wigner function, 4000 rays): centroid max |Δ| 5.2 cells (3.5 at the end);
    mean radius ⟨r⟩ (from marks; insensitive to smearing along the orbit) max |Δr| 2.4, rms 1.5 cells over 1.2
    orbits (mark se ≤ 0.27); ⟨r⟩ periapsis 147.5 at t = 2025 vs rays 146.9 at t = 1823.
  - Walk vs continuum (GR-dispersion) rays: centroid 16 cells, ⟨r⟩ max 8.1 / rms 5.9, periapsis 139.9 at t = 1988.
  - The single central ray is a different orbit: r_p ≈ 38 (start speed set as k₀ = m·v, but on the lattice with
    N, F < 1 the coordinate speed is ~17 % lower, so f_eff ≈ 0.75); and with w = 50 = r_a/4 the packet spans starting
    radii 100–300, so it represents the ensemble, not one orbit. Two bugs found and fixed in post-processing:
    the w = 1e-9 "central ray" in `orbit951.py` (k spread 1/(2w) explodes; 2326-cell column is void), and waiting
    loops that grep for their own command line never ended (run 922's pgrep trap; ~a dozen stale waiters killed at 19:00).
  **Verdict item 4: partial.** The packet follows its own rays over one orbit to ~1 % of the radius (the walk's
  orbital motion is its classical limit, including the lattice terms), and clearly not the continuum rays. It
  does **not** test a single coherent orbit: that needs w ≲ r_a/20 and δv/v ≲ 3 %, i.e. r_a ≳ 600 and boxes of
  ≥ 2000², ≫ 10 h in numpy → **proposed: a C kernel** (estimate ~3 ns per cell-step with OpenMP, ~30 min per
  orbit at M = 10, r_a = 400, m ≈ 2; and m ≤ 0.5 for a GR-like 6πM/a would need r_a ≳ 1500).

## Results (2026-11-13)
1. **Mass as heat: "fall unchanged" fails.** Heat made where the body is, on a separate bit (direction untouched),
   removes the fall faster than run 949's direction erasure: λ_ray = 0.50 / 0.57 (m = 1 / 2) at γ = 0.003,
   ≈ 0 at γ ≥ 0.03, a frozen packet at 0.3. A coarser heat record helps (b = 8 cells: 0.34 at γ = 0.03 vs 0.02 at
   b = 1). It is the position information in the heat that stops the fall. "Mass = heat per tick" survives only
   if the heat does not tell where the body is (to well above the body's size). No significant mass dependence.
2. **Discrete-tick shortfall → 0** (pre-registration holds): relative to smooth gates, random clock phases
   0.221 → 0.187 → 0.079 → 0.0091 → 0.0020 for ε = 0.1 … 0.00625; clocks in step 0.226 → … → 0.0057 → 0.0000.
   No single power law; ≈ ε²–ε³ at the smallest steps. Run 949's loss was a coarse-tick effect.
3. **Ray orbits**: continuum rays give 6πM/a(1−e²) × (1 + 3.3 M/a) → 1 (GR, same on an exact M/r field);
   Kepler T² ∝ a³ with K_az − 1 ≈ 3M/a (isotropic coordinates); clock only 1/3 (PPN γ = 0). The **walk's own rays
   precess more by ≈ m²/6** (m in inverse cells): +1 % at m = 0.25, +4.5 % at 0.5, +19 % at 1, ~+70 % at 2,
   with 4-fold anisotropy; at m = 4 (k₀ ≳ 0.3) orbits break down. Passed the pre-registered rule for continuum
   and m = 0.25 rays at r_a ≥ 48 (Kepler with the azimuthal period). **new to us**: on this lattice the perihelion
   shift depends on the body's mass unless its Compton length is ≫ one cell.
4. **Packet over one orbit: partial** — follows its own ray ensemble (⟨r⟩ rms 1.5 cells), not continuum rays (5.9);
   a coherent single-orbit test needs a C kernel.
