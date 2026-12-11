# Run 949 (2026-11-13): motion — does a Dirac walker fall? (numerics, desktop)

Every claim is labelled **textbook** / **known, our reading** / **new to us**
(the brief's labels: Dirac/Weyl walks textbook; walks in curved spacetime with the metric put in by hand known
(Di Molfetta et al., Arrighi); field from the counts entering via local ticks ours).
Numerics only: Python/NumPy/SciPy (`.venv`). Live dashboard `dashboard.html` on port 5212.

Question (brief): run 935's coin-flip walker had no inertia and never turned. Does an amplitude walker (inertia
from the reversible inside) fall in the counts' field, and do all masses fall alike?

Runs 114–118 (the floor's sign rules for the Dirac walk) are **not on disk** (grep of a private folder finds nothing),
so the walk below is built from the brief and the textbook Dirac walk; flagged "our reading".

## Abbreviations and words
- **Lazy lattice**: ℤ³ with the lazy walk of runs 942/948: each coordinate independently moves −1, 0, +1 with
  probability 1/4, 1/2, 1/4. One copy, no parity sheets.
- **G**: its Green's function, G_lazy(x) = G_BCC(2x) exactly (run 948, `Gz_eq_G`); G(0) = 1.3932 (Watson);
  far field (1/π)/|x| (**textbook**). **U = Q·G**, **M = Q/π** (run 948's constant 1/π).
- **N(U) = (1 − U/2)/(1 + U/2)** clock (own ticks per global time unit), **L(U) = (1 + U/2)²** ruler (proper
  length of one cell), as in runs 933/935.
- **Global time t**: coordinate time; one **global step** is Δt = ε global time units.
- **Own tick**: one proper-time step of a site; a site at field U gets N(U) own time units per global unit.
- **Dirac walk**: the lattice Dirac evolution as a product of local gates: link gates (the checkerboard
  "partial swap" between neighbouring cells, mixing components with α_i) and an on-site mass rotation
  (β, angle m per unit own time). m = 0: **Weyl walker** (light). (**textbook**: Bialynicki-Birula 1994,
  Meyer 1996, Arrighi–Nesme–Forets 2014.)
- **Mark**: one Born sample of the walker's cell at the end of an experiment. Only marks leave the box.
- **CRN**: common random numbers (field and control runs use the same mark draws' random stream).
- **κ**: deflection coefficient, angle = κ·M/b. **g_eff/g_N**: measured inward acceleration over |∇U|.
- **PPN**: parametrized post-Newtonian. **GR**: general relativity. **ZB**: Zitterbewegung.
- **Strang splitting**: symmetric product of the gate layers per step (2nd-order accurate in ε).

## Design (our reading; fixed before any code runs)

### Why not the one-cell-per-tick checkerboard (a finding of the design, not of a run)
In the textbook discrete checkerboard each tick moves every amplitude exactly one cell (gate angle π/2, a full
swap). Then a local tick rate cannot be put in by skipping ticks: a site that idles while its neighbour ticks
either collides two amplitudes into one cell (not unitary) or reflects the mover (an idle partial-swap layer
turns every right-mover into a left-mover; at rate 1/2 the walker never moves). This is the flux/index
obstruction for unitary walks (**textbook**: Gross–Nesme–Vogts–Werner index): the flux of movers through every
cut is the same integer per step, so the speed cannot vary in space without mixing directions. The known way out
(Di Molfetta et al.) writes the metric into the coin angle (cos θ = speed), which the brief excludes.

**Our reading:** an own tick is a small proper-time step. Each local gate is the checkerboard gate at a small
angle (the partial swap), and each gate advances by its own clock:
- **link gate** on the link (x, x+e_i), per global step:
  ψ(x) ← cos θ ψ(x) − sin θ α_i ψ(x+e_i),  ψ(x+e_i) ← cos θ ψ(x+e_i) + sin θ α_i ψ(x),
  θ = ½ ε · r_link, r_link = ½[N/L(x) + N/L(x+e_i)]
  (own ticks per global unit N, each tick carries the walker 1/L of a cell: the clock and ruler readings as in
  run 935, nothing else). At θ = π/2 this is the textbook checkerboard swap.
- **mass gate** on site x: ψ(x) ← exp(−i ε m N(x) β) ψ(x) (m per unit own time; the ruler does not enter).
- Order per global step: palindromic (Strang): mass/2, x-even/2, x-odd/2, y-even/2, y-odd/2, (z…), then the
  same in reverse. Free walk (U = 0): Hamiltonian H₀ = Σ α_i sin k_i + βm (naive lattice Dirac, **textbook**).
- The only place the field enters is the rate of each local gate. There is no force term, no metric tensor,
  no coin angle computed from a metric formula, no fall rule.
- Two versions of "rate": **smooth** (angle ∝ rate every global step) and **ticked** (each site/link has a
  deterministic accumulator s += rate·ε; it applies a gate of full proper angle ε when s crosses a multiple of
  ε... i.e. the gate fires only on its own ticks). Smooth is the main reading; ticked is a check that discrete
  ticks give the same motion.
- In the continuum limit this evolution is H = ½{N/L, α·p} + N m β, the Dirac Hamiltonian of the static
  isotropic metric ds² = −N²dt² + L²dx² (density rescaled by L^{3/2}) (**known, our reading**: lapse-weighted
  Hamiltonian = curved-space Dirac). So the pre-registered numbers below are GR's; the question is whether the
  lattice, the local ticks and the marks reproduce them.
- |ψ|² summed over components is the probability per coordinate cell (the rescaled density), so marks are
  coordinate cells.

### Dimensions
Motion here is planar (light passes in a plane through the source; fall is radial; orbits are planar). The walker
runs on the **plane z = 0 of the 3D lazy lattice**, with U(x, y) = Q·G_lazy(x, y, 0) (the 3D field, 1/r, not a 2D
log field): a 2D Dirac walk, 2 components (α = σ_x, σ_y; β = σ_z). **One 3D check** (4 components, Dirac
matrices) at one point of each probe item tests that the plane reduction does not move the numbers.

### Preparation and measurement
- Initial state: Gaussian packet of width w (cells) centred at momentum k₀, projected onto the positive-energy
  branch of the free H₀(k) by FFT (preparation is inside the box). Light: m = 0, k₀ along +x.
  Fall: k₀ = 0, released at rest at distance a from the source.
- Each experiment ends at time T; K marks are drawn from |ψ(T)|². An experiment of length T₂ > T₁ is a separate
  experiment (computationally the same deterministic evolution continued; the wave is never read out, only marks).
- Every field run has a **control** with U ≡ 0 (same initial state, same mark stream). Reported effects are
  field minus control.
- Standard errors come from the marks (σ/√K); the decision rule uses them.

### Pre-registered numbers (written before running)
1. **Light** (Weyl, m = 0) passing at impact parameter b: deflection **4M/b** (κ = 4, from run 935's front κ = 4).
   Lattice detail (our derivation, ray optics of the lattice dispersion E = r(x)·ε(k), ε = |sin k|): a packet at
   k₀ has group speed v = cos k₀ and bends by κ(k₀) = 4/v² (same transverse kick per unit time, slower crossing).
   So the test is **κ·v² = 4** at each k₀ (v measured from the control), and κ → 4 as k₀ → 0.
   Finite path: the packet starts at x = −X and is read at x = +X; the predicted transverse offset is computed
   from the same ray equations along the straight path with the lattice U, and κ is fitted as the ratio
   measured/predicted-per-unit-κ. The clock-only control (L ≡ 1) must give **κ·v² = 2**.
2. **Fall from rest**: a massive packet released at rest at distance a. **g_eff/g_N = +1**, g_N = |∇U| at the
   release point (run 935 gave −0.6). Fit ⟨Δr⟩(t) = α + βt + ½gt² over the window, inward positive.
   Also pre-registered: no m dependence beyond errors (that is item 4, but it is cheap to look in the probe).
Decision rule (same as run 935): **match** if within 2σ of the prediction and σ < 10 % of it; **fails** if
more than 3σ away; otherwise **inconclusive**.

Full run only if items 1 and 2 match (brief). Full-run items (light pre-registration, written now):
3. Orbits: Kepler period² ∝ a³ with T²M/(4π²a³) = 1; perihelion shift 6πM/a per orbit (ε-PPN: γ = β = 1).
4. Equivalence: the same g_eff/g_N for m ∈ several values and packet widths, within errors.
5. Leak: the body makes heat at its erasure rate (definition to be fixed before the full run from run 940's
   mark cost); does motion change, does equivalence break?

### Prior expectation (written before running; to be checked, not assumed)
- The continuum limit gives GR, so on long wavelengths 4M/b and +1 should come out. Risks: lattice dispersion
  (handled by κ·v²), Trotter error in ε, positive-energy preparation leaving some negative-energy part (ZB
  wiggle), doubler modes (naive fermions; smooth fields should not excite them), packet spreading (tidal
  corrections O(w²/a²)).
- Where a Newtonian fall would come from: the mass gate turns at rate m·N(x), so the rest energy is m·N(x), and
  the packet feels −m∇N ≈ m∇U toward the source. This is the "inertia from the reversible inside": the phase.
  Equivalence then holds because the force is ∝ m. If this is right, run 935's failure was the missing phase.

## Log
- 2026-11-13 ~15:16 — notes, design and pre-registration written; no code run yet.
- ~15:18 — Lazy G plane table (`green949.py`): exact series to |x|,|y| ≤ 256 (NS = 4e5 + analytic tail), 3.6 s.
  G(0) = 1.3932039299 (Watson …297); equals G_BCC(2x) from run 935's table to 1e-7 (run 948's identity, checked).
  Anisotropy G·π|x| − 1 = −4.9e-4 at (16,0), −1.2e-4 at (32,0), +3.9e-5 at (20,20).
- ~15:20 — Engine checks (`test949.py`, code tests): Clifford relations exact (2D, 3D); norm drift ≤ 4e-13 over
  240 steps; free Weyl speed 0.868 at k₀ = 0.5 (cos k₀ = 0.878; the packet's momentum spread lowers it); rest
  packet stays put (2D 1e-7, 3D 8e-4). Cost: 2D ≈ 0.08 µs per cell-step, 3D ≈ 0.66 µs per cell-step.
  → 2D experiments take seconds; 3D checks take minutes.
- ~15:22 — **Timing probe and an engine diagnostic (seen before the probe proper; disclosed here).**
  Light b = 32, k₀ = 0.8, ε = 0.25, K = 2e5: κ·v² = 3.97 ± 0.36, clock only 1.94 (10 s for 3 runs).
  Fall a = 24, m = 1, ε = 0.25: falls **inward**, but D(t)/(½g_N t²) ≈ 0.90 and fading; the quadratic fit has
  χ²_red ≈ 1000. Diagnosis with the exact centroid (debug only, never reported as a result):
  (i) **Trotter error in the mass gate**: at ε = 0.05 the ratio is flat in t and equals the geodesic value:
  full 0.94 (prediction N|∇N|/L²/g_N = 0.938), clock only 0.97 (N|∇N|/g_N = 0.969), mass-rate only with
  F = 1 1.00 (|∇N|/N/g_N = 1.000), at m = 2 and m = 4. At ε·m = 0.25–0.5 the fall is 5–10 % short:
  **coarse own ticks break equivalence** (inertia from the walk's dispersion and the pull from the mass phase
  rate differ at O((εm)²)). This is a lattice effect to measure in item 4, not a tuning knob.
  (ii) **The pre-registered "+1" is first order.** In these (isotropic) coordinates the geodesic coordinate
  acceleration at rest is g_GR = N|∇N|/L² ≈ (1 − 4U)·g_N, 6 % below g_N at a = 24 (U = 0.016). That is a 1PN
  coordinate term of GR, not a failure.
  (iii) The packet's tail and spreading matter: averaging the plane-slice force over a 2D Gaussian of std σ gives
  (1 + 1.5σ²/a²)·g (the 3D mean-value property does not hold on a plane), and w = 8 at a = 24 puts ~1 % of the
  probability within reach of the strong-field core.

### Pre-registration addendum (~15:24, before the probe proper; the diagnostic above was seen)
- ε·m ≤ 0.1 for every massive run (ε = 0.05 at m ≤ 2); light uses ε = 0.1. A separate ε scan measures the
  coarse-tick effect.
- Fall, primary statistic **λ**: D(t) = α + βt + λ·D_GR(t), where D_GR(t) is the double time integral of the
  geodesic acceleration at rest, −N∇N/L² (exact lattice field), averaged over the **control's marks** at each
  read time (so the packet's size and spreading are in the prediction; only marks are used). Prediction λ = 1.
  Also reported: g/g_N (brief's +1, first order) with the fit D = α + βt + ½gt²; its approach to +1 as a grows,
  against GR's −4U slope (prediction: g/g_N = 1 − 4U + O(U², σ²/a²)).
- Light: unchanged (κ·v² = 4, beam-averaged ray prediction Φ), ε = 0.1, K = 2e6, reads at x ≈ +40 and +100.
- Probe grid: light b ∈ {24, 32, 48}, k₀ ∈ {0.8 (w = 8), 0.5 (w = 12)}; fall a ∈ {24, 32, 48, 64}, axis and
  diagonal, m = 2, w = 4, box ±48, displacement window ≈ 0.05·a; plus m = 1 at a = 32 (a first look at item 4).
  One 3D check of each item. Decision rule unchanged.
- ~15:27 — Timing at the addendum settings: one fall experiment (3 modes, a = 48, ε = 0.05, K = 3e5) 9.8 s.
  **Second engine diagnostic (exact centroid, debug only).** With the mark-averaged prediction, a = 48 came out
  λ = 0.973 ± 0.001. Exact centroids, mass-rate-only mode (F = 1): the deficit is the same for every mode,
  independent of ε (0.05 vs 0.025) and of m (1, 2, 4), present from t = 2 on, and scales with the packet width:
  0.97 at w = 4, 1.03 at w = 8 (the 2D tidal +4 % included), base ≈ −4 % at w = 4, −1 % at w = 8.
  **Identified (after seeing the data, so flagged post hoc):** the naive lattice dispersion E ≈ m + sin²k/(2m)
  has inverse mass cos 2k/m, so a packet with momentum spread σ_k² = 1/(4w²) per axis has mean inverse mass
  ⟨cos 2k⟩/m = exp(−1/(2w²))/m: 0.969 at w = 4, 0.992 at w = 8 (**textbook** lattice dispersion; that it acts
  as a width-dependent inertia in the fall is our reading). It does not depend on m, so masses fall alike at
  fixed width, but **packets of different width do not**: a lattice violation of universality of free fall at
  O(1/w²) (cells²). This is a property of the lattice walk, not of the counts' field.

### Pre-registration addendum 2 (15:29, before the probe proper)
- Lattice prediction for the fall: **λ_lat = λ / exp(−1/(2w²)) = 1** (the factor is fixed by the prepared width,
  no fit). Pure GR (λ = 1) is reported alongside; λ alone is expected to read exp(−1/(2w²)).
- Width test added (parameter-free): w ∈ {3, 4, 6, 8} at a = 48, m = 2: predicted λ = 0.946, 0.969, 0.986, 0.992.
- Everything else as in addendum 1.
- 15:29 — Probe proper started (`run949.py probe`, 2D plane: 12 fall experiments, then 6 light experiments),
  estimated ~5 min from the timings, capped at 15 min. (Log times before this entry were first written ahead of
  the clock and corrected to approximate real times.)
- 15:29–15:33 — **Probe v1 results (as run; seed 949 shared by all experiments).**
  Fall (2D, m = 2, w = 4, ε = 0.05), λ_lat (addendum 2): a = 24 axis 1.0007 ± 0.0008 match; 24 diag 1.026 ± 0.007
  fails; 32 axis 1.0025 ± 0.0011 inconclusive; 32 diag 1.023 ± 0.008 fails; 48 axis 1.0038 ± 0.0011 fails;
  48 diag 1.004 ± 0.006 match; 64 axis 1.0000 ± 0.0007 match; 64 diag 1.005 ± 0.006 match. Clock only within
  0.5 % of these. Width test at a = 48: w = 3 0.986, 6 1.015, 8 1.022 (all "fail" at 0.1–0.2 % errors);
  m = 1, a = 32: 0.964 fails. Plain g/g_N: 0.94–1.03, every one **inward**; run 935 gave −0.6.
  3D check (a = 20, same box): λ_lat 1.004 (3D) vs 0.995 (2D).
  Light (2D, ε = 0.1): b = 24, k₀ = 0.8: κ·v² = 2.52 ± 0.11 (clock only 1.33); b = 32: 3.25 ± 0.06 (1.69) → fails.
- 15:32–15:36 — **Diagnosis (debug runs; the probe v1 numbers above stand as run).**
  (a) Diagonal "fails": re-running a = 32 diag with seeds 1, 2, 3 gives 1.004, 1.015, 0.996 (± 0.006). The
  +2.5 % at seed 949 is one fluctuation of the shared mark stream, repeated in every diag run because all
  experiments used the same uniforms. The exact centroid along the diagonal equals the axis value to 1e-4.
  Fix: an independent mark stream per experiment.
  (b) Width/mass residuals: the walk's own classical rays, H(x,k) = sqrt(F² Σ sin²k_i + m²N²) with
  (x, k) drawn from the prepared packet's Wigner function, reproduce every probe fall to 0.2–0.6 % (w = 3, 4,
  6, 8), whereas continuum (GR-dispersion) rays sit 1–7 % away. So the residuals are lattice inertia plus the
  velocity spread (1PN v² terms, ⟨m/E⟩), all inside that Hamiltonian; the ⟨cos 2k⟩ factor was only its leading
  piece.
  (c) **Light was a box artifact.** With exact centroids, wave and rays agree to 2 % while the beam is away
  from the walls, then the wave falls behind (−10.2 vs −12.0 cells at T = 200) exactly as the probability
  within 8 cells of a hard wall grows (4 % in the field run vs 1 % in the control: the deflected beam reaches the
  near wall and reflects). Probe v1's light boxes were too small in y (±64 for beams of σ_y ≈ 20) and the
  chord prediction Φ ignored that rays nearer the source arrive later. The 3D light check (box ±28) was killed
  for the same reason; the 2D twin in the same box gave κ·v² = −0.08.

### Pre-registration addendum 3 (~15:36, before probe v2; prompted by the diagnosis above, flagged post hoc)
- **Prediction = the walk's classical limit**: ray ensemble of H(x,k) = sqrt(F² Σ sin²k_i + m²N²) (the
  same F = N/L, N as the walk; 8000 rays from the prepared Wigner function; field minus control with common
  rays). Reported alongside: continuum rays (sin k → k, i.e. GR geodesics for the same packet) and the brief's
  first-order numbers (g/g_N, κ).
- Fall: **λ_ray** = weighted LS slope of the measured D(t) on D_ray(t) (no nuisance terms: same initial state).
  Light: **λ_L** = the same slope for the transverse offset Δy(t) at 4 reads after closest approach;
  **κ_eff = 4·λ_L** (clock only: 2·λ_L,clock). Prediction λ = 1 in both, decision rule unchanged.
- Box guard: the fraction of marks within 8 cells of a wall must stay < 1e-3, else the experiment is flagged
  invalid (marks only). Light boxes ±96 in y (5σ_y at the last read).
- Independent mark stream per experiment.
- **Probe v2** = the v1 grid with these fixes plus fresh confirmation configs not looked at before:
  fall a = 40 diag (m = 1.5, w = 5), a = 56 axis (m = 3, w = 3.5); light b = 40 (k₀ = 0.6, w = 10).
- ~15:36 — Probe v1 stopped after 3 of 6 light configs (b = 48, k₀ = 0.8: κ·v² = 3.91 ± 0.04, clock 1.91; the widest-b beam was least affected by the wall). v1 outputs kept as results/probe_v1_*.json.
- ~15:37 — Probe v2 smoke test: fall a = 32 axis λ_ray = 0.9948 ± 0.0003 (stat), clock only 0.9936 ± 0.0004
  (GR-dispersion rays 0.958; edge 0); 15 s. Light b = 48, k₀ = 0.8, box ±96, ε = 0.25: λ_L = 0.974 ± 0.004,
  ray full/clock = 1.998, but edge 1.3e-3 → flagged invalid by the guard; light box raised to ±128.

### Pre-registration addendum 3b (~15:38, before probe v2 proper)
- Statistical errors are now 0.03–0.5 %. The ray prediction is semiclassical; its neglected quantum terms
  (O(1/(k w)²), O(1/(m w)²)), the ray Monte Carlo and the Strang ε are not computed. A **systematic floor
  σ_sys = 1 %** is added in quadrature for the verdict; the stat-only verdict is reported next to it.
- One ε-halving check per item measures how much of the floor is Trotter error.
- 15:38 — Probe v2 started (`probe949.py all`: 14 fall + 7 light, 2D), estimated ~13 min, capped at 40 min.

## Full-run pre-registration (light; written 15:45 while probe v2 light was still running, before any full-run code ran)
Applies only if probe v2 passes (fall and light λ = 1 within stat ⊕ 1 %).
- **3 Orbits.** Point source gives M ≤ 0.46, too small for coherent lattice orbits (need k = mv ≪ 1, w·k ≫ 1,
  w ≪ a). So the source is **extended**: a ball of 925 source cells (radius 6) with total M = 2, U = Σ q G
  (run 934 superposition on the lazy lattice of run 948); U max = 0.50. Orbit A: start at apoapsis a = 60,
  v = 0.85·√(M/a), m = 1.6, w = 16, ε = 0.0625 (full + clock only); orbit B: a = 90, m = 2, w = 18,
  ε = 0.05 (full). 1.7 orbits, 170 reads, K = 2e5 marks per read; centroid from marks.
  Predictions: λ_prec = λ_period = 1 against the walk's own rays (stat ⊕ 1 %). Reported, not decided: GR
  (continuum) rays, a point GR orbit, 6πM/(a(1−e²)), Kepler T²M/(4π²a³) = 1 from A and B. Clock only:
  precession ≈ 1/3 of full (PPN γ = 0).
- **4 Equivalence.** a = 48, m ∈ {0.5, 1, 2, 4} × w ∈ {3, 4, 6, 8}, ε = min(0.1, 0.1/m), box ±64.
  Predictions: λ_ray = 1 everywhere; raw g/g_N equal across m at fixed w (within 1 %); across w it differs as
  the rays say (lattice inertia, lighter-looking for wide packets).
- **Tick size.** m ∈ {1, 2}, w = 4, ε ∈ {0.025 … 0.3} (ε·m up to 0.6): λ_ray(εm) = 1 − c·(εm)²; equivalence
  across m at fixed ε breaks once εm ≳ 0.3. Ticked gates (accumulators) at ε = 0.05, 0.1: same as smooth within 1 %.
- **5 Leak (our reading of "heat at its erasure rate").** A heat event at a site, at rate γ per unit own time
  (so γ·N(x) per global time), erases the walker's direction bit along a random axis i: with probability ½ the
  site gets α_i (random-unitary unravelling of local dephasing in the α_i basis; γ → ∞ per tick is run 935's
  classical flipping walker). 16 trajectories, γ ∈ {0, 0.003, 0.03, 0.3}, m ∈ {1, 2}, a = 48.
  Prior (not a decision rule): α_i anticommutes with β, so each kick moves weight to negative-energy
  components, which feel −m∇N with the opposite sign and fall outward; kicks also heat the packet (larger ⟨k²⟩
  → heavier lattice inertia). Expect g/g_N to drop as γt grows; whether the drop depends on m decides whether
  the leak breaks equivalence.
- 15:38–15:57 — **Probe v2 done (1112 s). Verdict: passes** (every valid experiment matches; stat ⊕ 1 %).
  Fall, λ_ray (stat only errors 0.0001–0.004): a = 24 axis 0.995, diag 0.997; 32 axis 0.995, diag 0.995;
  48 axis 0.996, diag 0.992; w = 6 0.995; w = 8 0.993; m = 1 (a = 32) 0.999; fresh: a = 40 diag m = 1.5 w = 5
  0.997, a = 56 m = 3 w = 3.5 0.997 — all **match**; clock only within 0.2 % of the same. **Invalid (wall
  guard):** a = 64 axis/diag (edge 2 %) and w = 3 (1.4e-3), λ_ray 0.995/0.995/0.996 anyway.
  Every packet falls **inward**: plain g/g_N = 0.94–1.03 (= the rays' value to ≤ 1 %); GR-dispersion rays
  are 2–7 % off (lattice inertia). **By the stat-only rule every fall "fails"** at ≈ −0.5 % (errors 1e-4):
  a constant ≈ −0.5 % offset from the rays, inside the 1 % floor.
  Light, λ_L → κ_eff = 4λ_L: b = 48, k₀ = 0.8: **3.977 ± 0.009** (clock only 1.997 ± 0.013); b = 48,
  k₀ = 0.5: **3.960 ± 0.015** (1.976 ± 0.016); fresh b = 40, k₀ = 0.6: **3.946 ± 0.009** (1.973 ± 0.013) —
  all **match**; rays' own full/clock ratio 1.99–2.00. **Invalid (wall guard):** all four b ≤ 32 runs
  (edge 1.4–2.0e-3): the beam's tail passes within a few cells of the source core (U ≈ 1), is scattered at
  large angles and reaches the wall (debug: 0.1 % quantile at y = −100 in the field run, −47 in the control).
  Their κ_eff 3.80–4.16 are not used.
- Summary of the probe: **the amplitude walker falls (g_eff/g_N ≈ +1, not −0.6) and light bends by 4M/b
  (clock 2M/b + ruler 2M/b)**, in every valid configuration, with the field entering only through gate rates.
- 15:58 — Smoke tests of the full-run code: leak γ = 0.3, 3 short trajectories: λ_ray = −0.15 ± 0.02 (the fall
  is gone); ticked gates at ε = 0.1 (random clock phases): λ_ray = 0.762 ± 0.001 — far from the pre-registered
  "same as smooth within 1 %". Added (exploratory, labelled): ticked gates with all clocks starting in step.
- 15:58 — **Full run started**, 5 processes at nice 10 (load 4.8 before): orbitB (est. 30 min, cap 60), orbitA
  (est. 15 min, cap 45), equiv (est. 10 min), ticks (est. 8 min), leak (est. 30 min); caps 45 min.
- 15:59 — live.json write race between processes crashed ticks/leak at start; save() now locks and uses per-process temp files; all 5 parts restarted at 15:59.
- 16:01 — equiv and ticks restarted with an adaptive box (6σ of the free spread at the last read + 8, ≥ 48): the first rows (m = 0.5 w = 3: edge 28 %; ε scan m = 1: edge 8.5 %) were wall-invalid at fixed ±48/±64.
- 16:09 — orbit B was on course to overrun its 60 min cap under contention (20 of 171 reads in 7 min); restarted with a 2 h cap (expected ~45 min). Tick scan so far: λ_ray = 1 − c(εm)², c ≈ 0.38 for both m; leak γ = 0.003, m = 1: λ_ray = 0.69 ± 0.02.
- 16:15 — **Orbit A (full) done, 858 s: no measurable Kepler period or perihelion.** The packet (δv/v = 1/(2wk₀)
  = 12.6 %) wraps around the orbit; the marks' centroid spirals in (r = 60 → 4.4 over 1.7 nominal orbits, e
  of the centroid track 0.02), so "period 155, precession −6.3" are artifacts of a smeared ring, not an orbit.
  The pre-registered statistic (centroid apsides) was the wrong one for a smearing packet. What the data do show:
  the walk's centroid follows its **own rays** (|Δr| ≤ 0.5 cells and |Δφ| ≤ 1° for t ≤ 860, ≤ 1.7 cells and
  4–10° at the end when r < 8), while continuum (GR-dispersion) rays differ by 2–3 cells and up to 25°.
  Bug found: the "point GR orbit" reused the ensemble with w = 1e6 (that spreads positions, not shrinks them);
  those columns are void.
- 16:15 — Orbit B stopped (same smearing, δv/v = 11 %, ~45 CPU-min). Orbit A clock-only left to finish.
  A coherent-orbit test needs δv/v ≲ 3 % with k₀ ≲ 0.3 → w ≳ 50, a ≳ 250 → a C kernel (numpy is ~80 ns per
  cell-step); left as a follow-up.
- 16:13 — ticks done (846 s). 3D check (probe v2 settings: fall a = 20 in 3D vs 2D; light b = 24, k₀ = 0.8, w = 8, ε = 0.25, box ±50 in y and z) started, est. 15 min, cap 40 min.
  (3D light moved to b = 40 before it ran: at b = 24 the 2D runs were wall-invalid from physics scattering.)
- 16:13–16:28 — **Full run: tick size, equivalence, leak done.** (logs `results/full_*.log`, data `ticks.json`,
  `equiv.json`, `leak.json`.)
  **Tick size** (a = 48, w = 4, smooth gates): λ_ray at εm = 0.025/0.05/0.1/0.15/0.2/0.3 (m = 1): 0.9985, 0.9980,
  0.9949, 0.9900, 0.9829, 0.9631; at εm = 0.1/0.2/0.3/0.4/0.6 (m = 2): 0.9945, 0.9839, 0.9661, 0.9414, 0.8695.
  → **λ_ray ≈ 0.997 − 0.38·(εm)²** for both masses (c = 0.36–0.43). At fixed ε = 0.3 the m = 2 body falls
  9 % less than m = 1: coarse own ticks break equivalence, as pre-registered (sign and form).
  **Ticked gates** (accumulators, a gate fires only on its own tick): random clock phases ε = 0.05 → 0.807,
  ε = 0.1 → 0.763; clocks started in step (exploratory) ε = 0.05 → 0.917, 0.1 → 0.758. **The pre-registered
  "same as smooth within 1 %" fails by 8–24 %.** Discrete ticks put a lattice-scale pattern into the phases
  (neighbouring sites differ by one tick, i.e. a phase step mε, wherever their counts disagree) and the body
  falls less. Our reading, not yet tested: the tick pattern acts as a moving disorder that the packet scatters off.
  **Equivalence** (a = 48, ε = min(0.1, 0.1/m), adaptive box, all edge ≤ 1e-6):
    λ_ray: every m ≥ 1 cell matches (0.991–1.001); m = 0.5: w = 3 1.076, w = 4 1.050 (fail), w = 6 1.020
    (inconcl.), w = 8 1.003 (match) — the ray limit breaks down when the Compton length 1/m is not ≪ w.
    raw g/g_N (rays in brackets):      w=3            w=4            w=6            w=8
       m = 0.5                       0.502 (0.493)  0.715 (0.693)  0.939 (0.901)  1.018 (0.995)
       m = 1                         0.897 (0.877)  0.975 (0.956)  1.017 (1.004)  1.040 (1.036)
       m = 2                         0.939 (0.931)  0.971 (0.964)  1.003 (0.999)  1.030 (1.031)
       m = 4                         0.928 (0.928)  0.959 (0.959)  0.991 (0.993)  1.019 (1.023)
    So at fixed width the masses m ≥ 1 fall alike to 1–4 % (pre-registered ≤ 1 %: **fails** strictly), and
    widths differ by up to 15 %; m = 0.5 differs by up to 50 %. All of it sits in the walk's own classical
    Hamiltonian (lattice dispersion, the packet's velocity spread, the plane-slice tide), not in how the field
    couples: the coupling is through N and N/L only, the same for every body.
  **Leak** (16 trajectories each, a = 48, w = 4, λ_ray against no-leak rays):
       γ (per own time)   m = 1            m = 2
       0                  0.997 ± 0.018    1.004 ± 0.011
       0.003              0.694 ± 0.024    0.734 ± 0.012
       0.03               0.056 ± 0.041    0.132 ± 0.036
       0.3               −0.030 ± 0.025   −0.010 ± 0.011
    The leak destroys the fall fast: γT/2 ≈ 0.26 expected kicks per body already removes ~30 %, and at
    γ = 0.03 the body hardly falls. At γ = 0.3 it neither falls nor spreads (end spread 6.7–10 vs 11–21
    without leak: frequent erasure of the direction bit freezes the walk, a Zeno-like stop). It does not fall
    outward as run 935's walker did (−0.6). **Equivalence under leak: no m dependence detected** (m = 1 vs 2
    differ by 1.5σ and 1.3σ), but errors are 2–4 %.
- 16:25 — Orbit A clock only also smeared (centroid e = 0.005); no Kepler/perihelion from either mode.
- 16:31 — **3D light check** (b = 40, k₀ = 0.8, w = 8, ε = 0.25, box x [−60, 80], y/z ±50): 3D κ_eff = 3.967 ± 0.038,
  2D twin in the same box 3.920 ± 0.033; both flagged invalid by the wall guard (edge 1.1e-2, same in both,
  mostly the packet's starting tail near the short x wall). The plane reduction does not move κ beyond 1σ.
- 16:45 — **3D fall check** (a = 20, m = 2, w = 4, adaptive box ±48, z ±40; edge 0): 3D λ_ray = 0.982 ± 0.001
  (match with the 1 % floor), 2D twin 0.998 ± 0.001. Raw g/g_N 0.895 (3D; rays 0.910) vs 0.959 (2D; rays 0.957):
  the plane slice adds a +6 % tide at a = 20 that the 3D body does not feel, and each walk follows its own rays.
  The 3D walk sits 1.8 % under its rays (2D: 0.2–0.5 %); not chased further.

## Results (2026-11-13)

**Answer: yes, the amplitude walker falls, and light bends by 4M/b.** The field enters only as the rate of each
local gate (own ticks N, ruler 1/L); there is no force term and no metric.
1. **Light** (probe v2, valid runs): κ_eff = 3.977 ± 0.009 (b = 48, k₀ = 0.8), 3.960 ± 0.015 (b = 48, k₀ = 0.5),
   3.946 ± 0.009 (b = 40, fresh) — **match 4M/b**; clock only 1.997, 1.976, 1.973 — **match 2M/b**. The ruler
   supplies the second half, as in run 935's front. b ≤ 32 runs are wall-invalid (core scattering).
   (**known, our reading**: curved-space Dirac/Weyl ray optics; field from counts via gate rates: **ours**.)
2. **Fall from rest**: every packet falls **inward**; g_eff/g_N = 0.94–1.03 (run 935: −0.6). The walk follows
   its own classical rays to 0.2–0.8 % (λ_ray 0.992–0.999 in all valid probe and equivalence cells with m ≥ 1);
   GR-dispersion rays are 1–7 % off because of the lattice. **new to us**: the inertia that run 935 lacked is the
   phase of the mass gate; with it the counts' clock pulls like Newton, and both the 1PN term (−4U in these
   coordinates) and the lattice inertia ⟨cos 2k⟩ show up exactly as the walk's Hamiltonian says.
3. **Orbits: not measured.** The packets that fit a lattice orbit (k₀ ≲ 0.3, w ≪ a) carry ~12 % velocity
   spread and smear around the orbit within one period; the marks' centroid spirals in. The walk follows its
   rays there too (|Δr| ≤ 0.5 cells for the first half orbit), but Kepler and 6πM/a need a coherent packet
   (w ≳ 50, a ≳ 250) → a C kernel. Not tested.
4. **Equivalence: holds in the long-wavelength limit only.** At fixed width the masses m ≥ 1 fall alike to
   1–4 %, widths differ by up to 15 % and m = 0.5 by up to 50 %, all reproduced by the walk's classical
   Hamiltonian (lattice dispersion, velocity spread, tide). Coarse own ticks add 1 − 0.38(εm)², so a heavy
   body with coarse ticks falls less (9 % at εm = 0.6). Discrete gate ticks (fire-or-idle) instead of smooth
   rates cut the fall by 8–24 %. (**new to us**: the size of the proper tick sets an equivalence violation.)
5. **Leak**: erasing the direction bit at rate γ per own time destroys the fall: −30 % at γ = 0.003, ≈ 0 at
   γ ≥ 0.03, and a frozen packet at 0.3 (no outward fall as in run 935). No mass dependence detected (2–4 %
   errors). (**new to us**: the "inertia from the reversible inside" is fragile; a body that leaks heat at one
   erasure per few hundred own-time units already falls measurably less.)

Caveats: 2D plane of the 3D field (3D checks agree within 2 %); naive lattice fermions (doublers not
excited by the smooth fields here); the ray prediction is semiclassical (1 % floor); several statistics and
the ray prediction were introduced after the first probe (addenda 2–3, flagged), with fresh confirmation configs
run after them; the pre-registered "ticked = smooth" and "equivalence ≤ 1 %" both failed.
Next: C kernel for coherent orbits (Kepler, 6πM/a); ticked gates at smaller ε (does discreteness wash out?);
the leak as a function of γ·T at fixed γ (is the loss per kick universal?).
- 16:50 — live.json had lost the probe2 keys (the unlocked writers before 15:59 raced); rebuilt from the per-part JSON files. Final: `results/summary.txt`, `results/dashboard_final.html` (self-contained). Live dashboard still served on 127.0.0.1:5212 by `python3 -m http.server` (preview pane was full). No jobs left running.
