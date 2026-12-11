# Run 226 — growing the proven gravity result: rotation, then two bodies, then waves

Lab notebook, 2026-11-08. Repo: `` (folder `run226/`). Dashboard: `run226/dashboard.html`
(served on port 5187, launch config `run226-dashboard` in a private sandbox).

Abbreviations, defined once:
- MC = walker Monte Carlo (the run-205 rules, simulated walker by walker);
- exact mean = the linear equations for the mean densities. They are exact for independent walkers (Stage 6 of physics);
- LT = Lense–Thirring (frame dragging at first order in the spin);
- KS = Kerr–Schild form, g = η + φ k⊗k;
- O(J) = first order in the angular momentum J;
- ω = −g_tφ/g_φφ, the dragging angular velocity;
- ρ = cylindrical radius √(x² + y²).

Base model, unchanged from physics (Stage 6): ticks and heat hop alike; the box boundary is a reservoir at λ ticks + λ heat
per cell; a tick arriving in matter turns to heat with probability k. U = (heat − ticks)/λ.
Here the box is a **ball** of radius R (cells with |x| ≤ R; everything outside is reservoir), so U = M(1/r − 1/R_b).
Matter is the lattice ball |x| ≤ a.

---

## 226a — Rotation (Kerr)

### Step 0: setup and the ways to spin the source (15:00)

The brief offers two ways to give the source angular momentum. I add a third, the extension under test.
- **DRIFT** (walkers circulate inside matter): in matter, hops get an antisymmetric bias δ on bonds, taken from a stream function ψ
  on the plaquettes of each xy-layer (δ_x = Δ_yψ, δ_y = −Δ_xψ). This makes the bias divergence-free.
  Out- and in-flow of every cell stay exactly 1, so the total density stays uniform. Motion stays type-blind (ticks and heat are biased alike).
- **SINK** (a rotating absorber): the conversion probability depends on the arrival direction e,
  k_e = k(1 − s·e·v/|v|max), with v = Ω ẑ×x. A moving absorber eats head-on ticks more often.
- **LABELS** (the extension): a conversion in matter at y stamps the new heat walker with a vector label of mean v(y).
  The label is discrete: +x̂/−x̂ with probability |v_x|, +ŷ/−ŷ with probability |v_y|. Labels ride along, motion ignores them,
  nothing else creates them, and they leave with the walker. Read-out: W̃ = 2·(label sum per cell)/λ, on the same footing as
  U = 2·(conversion heat per cell)/λ.

Code: `lattice.py` (geometry, exact mean), `mc.py` (walker MC with 10 jackknife blocks), `analysis.py`, `compare.py`, `theory_checks.py`.

### Step 1: theory first (paper + sympy, `theory_checks.py`, 3 s)

**(T1) No-go for the two counts and their currents (new to us; the ingredient, Fick's law for independent walkers, is textbook).**
Outside matter every hop is unbiased (p = 1/6), so the exact mean current on every bond is j(x→x+e) = (f(x) − f(x+e))/6
for f = ticks, heat or total. That is a lattice gradient. Its circulation around **every** closed loop that avoids matter is exactly 0,
at any J and for any source (drift, sink, anything that only acts inside matter). The exterior of a ball is simply connected,
so the dragging content of the currents vanishes identically: their curl, the gravitomagnetic field, is 0.
A tick/heat current, or any count density, can only carry a pure-gauge g_tφ, which a time shift t → t + f(x) removes.
The scalar fields can become chiral, but a scalar puts nothing into g_tφ.

The same holds for finite-memory vectors. If a walker carries a direction that decays, its mean obeys W = (1−γ)PW + source.
That is a screened equation, so W ~ e^{−r/ℓ} with ℓ ≈ 1/√(6γ). Only a **conserved** label (γ = 0) can give a power law.

**(T2) Minimal extension: a conserved vector label on the conversion heat (our construction; gravitomagnetism textbook).**
With γ = 0 the label sum obeys the same equation, with the same Green's function, as the conversion heat:
U = Σ G·s and W̃ = Σ G·s·v, where s = conversions per step. Outside matter this is the linearised gravitomagnetic potential.
For rigid rotation, W̃ = (J × x)/(2r³) with **J/M = Ω⟨ρ²⟩_s**. That ratio is parameter-free: the same events source both.

**(T3) Read-out and the factor 4 (textbook gravitomagnetism, our counts reading).**
At first order the counts give h_00 = 2U and h_ij = 2Uδ_ij. Lorentz covariance (boost the static source, so every conversion label = v
and W̃ = Uv) then fixes g_0i = −4W̃_i. This gives ω = 2J/r³: Lense–Thirring.

**(T4) All orders in M at O(J): "labels per node" (new to us).**
I used sympy (Ricci tensor to first order in J) on isotropic Schwarzschild plus g_tφ = −2J sin²θ F(r)/r, that is,
g_0i = −4W̃_i·F:
- F = 1 (linear read-out) **fails**: R_tφ = 32JMr(M² − 6Mr + 16r²) sin²θ / ((2r − M)(M + 2r)⁶) ≠ 0 at O(MJ);
- **F = 1/H² solves it exactly** (R_tφ = 0), and then ω = 2J/R³ with R = rH² the areal radius. That is Hartle's exterior: slowly rotating Kerr at all M.
- The ODE for F is second order with solutions {1/H², r³H⁴}. The second is ω = const, a rotating frame. So decay plus F(0) = 1 make
  **F = 1/H² unique**.

H² is the ruler, the node count relative to far away. So the dragging read-out is **labels per node**: g_0i = −4·W̃_i/(n/n₀).
It sits next to clock = ticks/heat and ruler = nodes.

**(T5) Exact Kerr is not reachable with a sink (KS φ known; the sink reading is new to us).**
KS φ = 2Mr³/(r⁴ + a²z²) equals 2M·Re[1/√(x² + y² + (z − ia)²)], the Appell potential, harmonic in flat space.
I checked this numerically at 3 random points; it agrees to 16 digits. Its flat-space source is a disk of radius a with surface density
**negative everywhere** (σ = −0.159, −0.183, −0.311, −1.92 at ρ/a = 0, 0.3, 0.6, 0.9, for M = a = 1) plus a positive singular ring.
That is Israel's 1970 source of Kerr. A sink has conversion probability k ≥ 0, so its U-source s ≥ 0, and it cannot produce this φ.
Also textbook (Hartle–Thorne): a generic rotating body is Kerr only at O(J). Its O(J²) quadrupole depends on the body.
So the right target for a rotating sink is O(J), all M, which (T4) gives.

### Step 2: probe (exact mean R = 12, MC R = 12; timings measured)

- Exact mean R = 12, a = 4, Ω = 0.15: 0.9 s per variant (direct sparse solve, N = 7153).
  - Total density: 4.000000000000 in every cell, for all three variants.
  - Loops fully outside matter (s ≥ 5): circulation 0 (≤ 1e-16) for both total and ticks.
  - Drift: loops through matter have −20.5 (s = 2), −7.7 (s = 3). The probe sees circulation where it exists.
  - Scalars are chiral outside: max|τ − mirror| = 2.6e-3 (drift) and 1.1e-3 (sink). Nonzero, but scalar.
  - Labels: **J/M from the W̃ fit = 1.1710, from source moments Ω⟨ρ²⟩_s = 1.1711.**
    Equatorial ω r³/(2J) falls from 0.94 to 0.13 towards the wall, as expected for the Dirichlet ball (1 − r³/R_b³ factor).
- Solver timing: direct spsolve N = 33 k took 35.5 s; GMRES + ILU at N = 73.5 k took 12.1 s, so direct is now used only for N ≤ 8000.
- MC R = 12: about 1.3 ms/step. Labels (2000 steps): M 8.90 ± 0.08 (exact 8.86), J 8.83 ± 0.21 (exact 8.56), J/M 0.992 ± 0.023 (exact 0.966).
  Per-cell pulls: U rms 1.12, W_φ rms 1.16. Expected for 10-block jackknife (t₉): 1.13.
- MC timing (measured, 300 steps after a 200-step warm-up): R = 24 (231 k walkers) about 3.6 ms/step settling and 13.4 ms/step measuring;
  R = 32 (548 k walkers) 8.4 and 34 ms/step.

**Bug 1.** My stream function turned clockwise while the labels' Ω turns counter-clockwise (the drift loop circulation came out negative).
I flipped the sign of ψ so both turn counter-clockwise.

### Step 3: pre-registration (light), before the full runs — 15:16

Full runs: MC at R = 32, a = 6, k = 0.3, λ = 2, Ω = 0.7/(a√2), 6000 settle + 40000 measured steps, 4 worlds in parallel:
`A-labels`, `A-drift` (drift 0.03, max |δ| = 0.15 < 1/6), `A-sink` (s = 0.5), and `A-labels-decay` (γ = 0.01, control).
Plus exact mean at R = 40, a = 6 for the falloff, and a γ sweep (exact mean only).
Expected time: about 24 min per world, from the measured 34 ms/step; parallel slowdown unknown.

Predictions (pass = all hold):
1. Drift and sink: loop circulation outside matter is 0 within 3σ for every square loop with s ≥ a + 1; drift loops through matter ≠ 0.
2. Labels: falloff of ω (equator) consistent with 2J(1/r³ − 1/R_b³): exponent of the r³-corrected ω in [−3.1, −2.9]
   from the exact mean over a + 3 ≤ r ≤ R/2; MC per-cell W_φ pulls with rms ≤ 1.2.
3. J/M (W̃ fit) = Ω⟨ρ²⟩_s within 2% (exact mean) and within 2σ (MC).
4. Decay control: W̃ falls exponentially, with ℓ within 20% of 1/√(6γ) (screened). Not a power law.

### Step 4: full exact mean, R = 40, a = 6 (`exact_full.py`, 20.4 min including the γ sweep; 2–4 min per solve with GMRES + ILU, N = 268 k)

| quantity | result | pre-registered | verdict |
|---|---|---|---|
| total density | 4 ± 3·10⁻¹⁰ (solver tolerance) everywhere | uniform | ✔ |
| M (U fit, r = 9…37) | 12.3562, R_b = 40.292, rms 2.5·10⁻⁴ | — | — |
| J (W̃_φ dipole fit) | 20.3259, R_b = 40.296, rms 1.6·10⁻⁴ | — | — |
| **J/M fit vs Ω⟨ρ²⟩_s** | **1.64499 vs 1.64524 (−0.015 %)** | within 2 % | ✔ |
| **falloff exponent of ω/(1 − r³/R_b³)**, 9 ≤ ρ ≤ 20 (11 rings) | **−2.9934** | [−3.1, −2.9] | ✔ |
| same, wide 9 ≤ ρ ≤ 36 | −2.9958 | — | — |
| same, without the wall correction | −3.124 | — | (wall) |
| ω ρ³/(2J) corrected, ρ = 12…30 | 0.998–1.001 | — | LT amplitude |
| B_z = curl W̃ on the axis, r = 9…16 | 0.6–1.5 % above J(1/r³ − 1/R_b³) | — | ✔ (plaquette sits √½ off axis) |
| drift: loop circulation, s = 2…5 (through matter) | 7.7, 17.3, 22.1, 6.7 | ≠ 0 | ✔ |
| drift: loops s ≥ 6, all plaquettes off matter | 0 exactly (total and ticks) | 0 | ✔ |
| sink: every loop, even through matter | 0 exactly | 0 outside | ✔ (a sink moves no walker, so its currents are gradients everywhere) |
| chiral part of τ outside | 1.4·10⁻³ (drift), 1.5·10⁻³ (sink) | — | scalar only |

Label-decay sweep (control for "a memory that fades"): fitted screening length of W̃_φ ∝ (1 + r/ℓ)e^{−r/ℓ}/r² over a + 3 ≤ r ≤ R − 4.

| γ | ℓ fit | 1/√(6γ) | lattice 1/acosh(3/(1−γ) − 2) |
|---|---|---|---|
| 0.001 | 10.6 | 12.9 | 12.9 (ℓ ≈ R/3, so the wall interferes) |
| 0.003 | 7.11 | 7.45 | 7.45 |
| 0.01 | 4.05 | 4.08 | 4.07 |
| 0.03 | 2.34 | 2.36 | 2.34 |
| 0.1 | 1.25 | 1.29 | 1.26 |

A fading label is screened (exponential) with the predicted length. Only the conserved label (γ = 0) gives the 1/r³ power law.

### Step 5: Lean, Stage 9 (`Physics/Stage9.lean`; standard axioms only, no `sorry`; 15:19–15:37)

| theorem | statement | label |
|---|---|---|
| `no_circulation` | unbiased (gradient) bond currents sum to 0 around any closed walk | new to us (reading of a textbook fact) |
| `labels_follow_heat` | leaking lattice: the label field of a uniformly moving source is v·(conversion heat) exactly (maximum principle), the boost relation behind g_0i = −4W̃_i | new to us |
| `labels_per_node_drag` | read-out g_tφ = −4W_φ/H² with W_φ = J sin²θ/(2r) ⇒ ω = 2J/R³, R = rH² | new to us |
| `hartle_holds` | ω = 2J/R³ solves Hartle's exterior equation R⁴ dω/dR = const | textbook |
| `hartle_unique` | Hartle exterior + ω → 0 ⇒ ω = −C/(3R³) on r > M/2 | textbook, our proof |
| `labels_per_node_unique` | any read-out factor F with F(0⁺) = 1 giving a Hartle exterior is 1/H² for all r > M/2 | new to us |

Compile: four rounds of fixes (about 2.5 min each, under CPU load from the MC). Full `lake build` 4 min 34 s.

### Bugs and falsified attempts (226a)
1. ψ turned the wrong way (clockwise). Fixed before the full runs (see Step 2).
2. The falloff window a + 3 … R/2 held one ring at R = 16, so polyfit through a single point gave "exponent −0.79". The data were fine
   (corrected ω r³/2J = 1.00–1.01). At R = 40 the window holds 11 rings; I also added a wide-range exponent.
3. `loop_circulation` fills non-world bonds with 0, so loops that leave the ball are meaningless. Restricted to s ≤ (R − 1)/√2.
4. Lean round 1: Mathlib's `HasDerivAt.pow` gives the pointwise power `(arealR M ^ 3) r`, and `positivity` cannot use the hypothesis
   R > 0. Fixed with `Pi.pow_apply` and explicit `pow_pos`. Later rounds: argument order of `Tendsto.inv₀`, and a wrong
   `linear_combination` coefficient (−1/2 instead of 1/2).
5. The dashboard was not viewed in the browser pane: the preview tool allows 5 servers per folder and other chats hold them (as in run 225).
   The page is static; its script passes `node --check`. Serve it with `python3 -m http.server 5187 --directory `run226`.
6. The first "falsified attempt" is the brief's own suggestion: a tick current or flux vector. (T1) shows that any count current is a
   gradient off matter, so it carries no frame dragging at all. The drift and sink worlds confirm this.

### Step 6: full walker MC, R = 32, a = 6, seed 1 (15:16–15:52; 4 worlds in parallel, 43–45 ms/step under load vs 34 measured alone; 33–35 min each)

| world | M: MC vs exact | per-cell U pull rms | outside loops (s = 7…21) total / ticks: max \|pull\| | key result |
|---|---|---|---|---|
| A-labels | 12.861 ± 0.014 vs 12.844 (+1.3σ) | 1.147 | 2.14 / 2.55 | **J 21.16 ± 0.12 vs 21.12; J/M 1.6451 ± 0.0091 vs source 1.6448 (+0.03σ)**; W̃_φ pull rms 1.141; equatorial ω rings ρ = 9…28 pull rms 0.50; ω(10) 4.113·10⁻² vs 4.102·10⁻² |
| A-drift | 12.853 ± 0.018 vs 12.844 | 1.143 | 1.48 / 1.73 | through matter: 7.66 ± 0.03, 17.29 ± 0.05, 22.16 ± 0.04, 6.78 ± 0.03 vs exact 7.68, 17.28, 22.08, 6.72 |
| A-sink | 12.837 ± 0.014 vs 12.843 | 1.125 | 2.43 / **3.25** | every loop consistent with 0 except one tick loop (s = 14) |
| A-labels-decay | 12.863 ± 0.019 vs 12.844 | 1.126 | **5.41** / 2.67 | screening ℓ = 4.07 ± 0.02 vs 4.08 ✔; W̃ pull rms 1.94 ✘ (see bugs 7–8) |

The t₉ expectation for pulls from a 10-block jackknife is rms 1.13.

Pre-registration, item by item:
1. Drift and sink, outside loops within 3σ: drift ✔. Sink: 29 of 30 ✔; one tick loop at 3.25σ ✘ by the letter.
   With 120 loop tests across the four worlds and t₉ tails, about 1–2 such loops are expected.
2. Labels: exponent −2.993 (exact) ✔; W̃_φ per-cell pull rms 1.141 ≤ 1.2 ✔.
3. J/M: exact −0.015 % ✔; MC +0.03σ ✔.
4. Decay control screened, ℓ within 20 %: −0.4 % ✔ (exact mean: +0.7 %).

Not pre-registered, but it must be explained: the decay world has a **total-current loop at s = 16 at −5.41σ** (−0.159 ± 0.029 per step),
negative in all 10 blocks. Motion in that world is identical to A-labels, because labels do not steer.
Given positions, every step's circulation has conditional mean exactly 0, so the blocks are independent.

7. **Bug (MC vs mean-equation mismatch, decay world only).** The MC applied label decay after stamping, so new labels were also
   thinned at once. The MC then solves W = (1−γ)(PW + v·s), not W = (1−γ)PW + v·s. The effect is a 1 % lower amplitude:
   J 7.008 ± 0.021 vs exact 7.055 is −2.2σ, and +1.1σ against 0.99 × exact. Fixed in `mc.py` (decay before stamping) for the rerun.
8. **Not a bug: W̃ pulls in the decay world.** The rescale does not fix the pull rms (1.92). By radius, the pulls are fine (rms 1.12–1.19)
   for r < 26. At r = 26–33 (|W̃| ≈ 7·10⁻⁵) a label is so rare that block estimates are sparse integer counts, so Gaussian pulls do not apply.
9. The "J/M vs source" line in the decay world is not a test. Ω⟨ρ²⟩_s holds only for a conserved label.
10. Process: my completion monitor counted the `*.compare.txt` files, which the shell creates when the compare *starts*.
    It fired while the last compare was still running. Harmless, because I waited for the report file before reading.

Follow-up (pre-registered here, before looking, 16:05): rerun the decay and sink worlds with seed 2. The MC now also records the
**per-step** circulation of every loop. Batch means over 100 batches are then honest errors (martingale differences).
Pass: no outside loop beyond 3.5σ in either world, and outside χ²/dof within 0.6–1.6.

### Step 7: seed-2 reruns with per-step loop series (15:58–16:21; 2 worlds in parallel, 23–24 min each)

| world | outside loops s = 7…21, 100 batch means: total | ticks | lag-1 autocorrelation | other |
|---|---|---|---|---|
| A-labels-decay-s2 | max \|1.93\|σ, χ²/dof 1.05 | max \|2.57\|σ, χ²/dof 1.04 | +0.002 / 0.000 | J 7.074 ± 0.028 vs exact 7.055 (+0.7σ): **ordering bug 7 fixed** |
| A-sink-s2 | max \|2.00\|σ, χ²/dof 0.85 | max \|1.66\|σ, χ²/dof 0.61 | −0.001 / 0.000 | M 12.840 ± 0.013 vs 12.843 |

Follow-up pre-registration: no loop beyond 3.5σ ✔; χ²/dof within 0.6–1.6 ✔ (0.61 is at the edge).

**Seed 1's 5.4σ loop explained (a statistics bug, not physics).** Against batch means and the iid error, the 10-block jackknife error of a single loop
scatters by ±25–40 %. For example, at s = 8 the 10-block error is 0.029 against 0.048 and 0.046. The per-step series are martingale differences
(lag-1 ≈ 0), so the iid error is right: about 0.066 for s = 16. Seed 1's −0.159 is then −2.4σ, and the sink's 3.25σ tick loop is about 2σ.
Lesson (bug 11): for single-loop tests, use per-step series, not 10 blocks.
W̃ pull rms in the decay world is still 1.91 after the fix. As in bug 8, the excess comes from the sparse labels at r > 26.

---

## Gate A — report (16:22)

**Run 226, Stage 226a: GATE PASSED. There is frame dragging at first order in J with the Lense–Thirring 1/r³ falloff.
It comes from a minimal extension, not from the two counts.**

1. **The two counts cannot drag frames, exactly.** Off matter every hop is unbiased, so every count current (ticks, heat, total)
   is a lattice gradient. Its circulation around any loop that avoids matter is 0 at any J (`no_circulation`, Lean).
   The rotating sink circulates nowhere, not even inside. Circulating walkers (drift) circulate only inside matter (7.7–22.1 units),
   and the exterior is exactly 0. The walker MC agrees (all outside loops ≤ 2.6σ with honest errors).
   A finite-memory direction is screened, e^{−r/ℓ} with ℓ = 1/√(6γ) (fit within 0.4–1 %).
   *New to us; ingredient textbook (Fick's law for independent walkers).*
2. **Minimal extension: a conserved vector label on conversion heat.** Matter stamps the heat it makes with its own velocity.
   Motion ignores the label, so all of physics's static results stand unchanged.
   The label field W̃ is the gravitomagnetic potential: it has the same Green's function and the same events as U.
   - Exact mean, R = 40: the wall-corrected dragging falls as r^−2.993; ω r³/(2J) = 1.000 ± 0.001 over r = 12…30.
   - **J/M = Ω⟨ρ²⟩_s, parameter-free:** 1.64499 vs 1.64524 (exact mean), and 1.6451 ± 0.0091 vs 1.6448 (MC).
   - For a uniformly moving source the label field is exactly v·U (`labels_follow_heat`, Lean). Lorentz covariance of the counts'
     linear metric then fixes g_0i = −4W̃_i.
   *Our construction; gravitomagnetism textbook.*
3. **All orders in M at O(J): "labels per node".** With g_tφ = −4W_φ/H² (label count over node count, next to clock = ticks/heat and
   ruler = nodes), the metric is slowly rotating Kerr outside the horizon, ω = 2J/R³ (Hartle). The linear read-out fails at O(MJ) (sympy, R_tφ).
   F = 1/H² is the **only** read-out with F(0⁺) = 1 (`labels_per_node_unique`, Lean). *New to us.*
4. **Exact Kerr: no, and this is not the counts' fault alone.**
   - The KS function of Kerr is twice the Appell potential. Its flat-space source has negative density on the whole disk (Israel 1970), so a sink (k ≥ 0) cannot make it.
   - A generic rotating body is Kerr only at O(J) in GR too (Hartle–Thorne), because the quadrupole depends on the body.
   *KS/Israel textbook; the sink reading is new to us.*

**Answer to the brief's question:** a counts rule gives Kerr **to first order in J** (at all M, with labels per node). It does not give exact Kerr.
The two counts alone give **no dragging at all**.

**Open, not done:** O(J²) (centrifugal shape → quadrupole) was not tested. Labels are an added rule, not derived from pair events.
Whether a split/merge mechanism could produce "labels per node" dynamically, as nodes produce the ruler, is the natural next question.

Stopping here as the protocol asks. Stage 226b (two bodies) waits for go-ahead.

Times: theory 3 s (sympy); probe about 10 min; exact mean R = 40 20.4 min; MC 4 × 35 min + 2 × 24 min reruns; Lean Stage 9 about 18 min
including the build. Session 15:00–16:22.

---

## 226b — Two bodies (go-ahead from us, 16:25)

### Step 1: theory (sympy `theory_b.py`, 1.7 s; paper)

**(B1) U superposes linearly; the sources shield each other (new to us).** Given the conversions, U is exactly linear: the same Green's function, summed.
But a sink's conversion rate follows the tick density it sits in, ticks = λT(U_ext) = λ(1 − U_ext/2).
So in another body's field each sink converts less: **x_a = 1 − x_b·U_b(x_a)/2** (2×2 linear system, any k).
This is exact when U_b is uniform over sink a; tides give induced multipoles.

**(B2) Binding = GR's 1PN static binding (1PN textbook; counts reading new to us).** Far-field mass:
M = M₁(1 − U₂(x₁)/2) + M₂(1 − U₁(x₂)/2) = M₁ + M₂ − **M₁M₂/d** at first order, the Newtonian binding energy.
That is GR's ADM mass of a static binary at 1PN. In GR the −M₁M₂/d splits as −2M₁M₂/d (each body's redshift) + M₁M₂/d (strut stress).
The PPN check: g₀₀ = −1 + 2U − 2U² + 4Φ₂ + 6Φ₄ with conserved masses m*: −6 + 4 + 1 = −1.
In the counts each body carries −1/2 and there is no strut. The far field (monopole) is the same; the near-zone split differs.
The quadrupole of the binding source: two points, versus GR's strut line.

**(B3) The clock is exactly vacuum for ANY harmonic U (new to us).** With ds² = −(T/H)²dt² + H⁴dx² and U harmonic but otherwise arbitrary,
**R₀₀ ≡ 0 exactly**, to all orders. So the 1PN two-body metric holds outside matter: g₀₀ = −1 + 2U − 2U² with the cross term −4U₁U₂.
That is the EIH/1PN structure in isotropic (= harmonic at this order) coordinates.

**(B4) The ruler is not vacuum off spherical symmetry: the first deviation from GR (new to us; related to known results on conformally flat static vacua).**
**R_ij = 2·S_ij/(4 − U²), with S_ij = U∂ᵢ∂ⱼU − 3∂ᵢU∂ⱼU + δᵢⱼ|∇U|²** (trace-free when U is harmonic, so R = 0).
- S_ij = −(U⁴/2)∂ᵢ∂ⱼ(U⁻²) + δᵢⱼ|∇U|², so it vanishes iff U⁻² has an isotropic Hessian. With U harmonic that means **U = M/|x − x₀|**: one spherical mass.
- For two bodies R_ij ~ M₁M₂·(∂U₁∂U₂ terms), smooth everywhere. Numerically, R₁₁ = 9.6·10⁻³ at (0.3, 2, 1) for M = 1, 0.7, d = 6.
- In PN counting this sits in g_ij at O(U²), which is **2PN**. 1PN needs g_ij only to O(U), and that is right.
- GR's static two-body solution (Weyl) is vacuum except on the strut. A GR-matching 2PN ruler needs **anisotropic** spatial terms ~∂ᵢU∂ⱼU.
  The node counts are already per axis (n_x, n_y, n_z), so the natural repair is axis rulers that respond to ∂ᵢU∂ⱼU. Not attempted here.

### Step 2: run 205's two-lump walker world vs the exact mean (`b_run205check.py`, 1.5 min)

49³ cube, two 3×3×3 lumps 10 apart, k = 0.035, 60 000 walker steps with nodes (run 205 data, heat at full speed).
- Shielding (exact mean): x = 0.977150 / 0.977197. Prediction (2×2): 0.977140 / 0.977188; first order 0.97661. Total-mass ratio 0.97717.
  Run 205's fitted "U = 0.969 × sum of one-lump fields" was this shielding, read through a fit.
- Superposition with shielded masses: U − (x₁U₁ + x₂U₂) rms 1.2·10⁻⁵ (U rms 0.036), max 4·10⁻⁴ next to the lumps (induced multipoles).
- **Ruler between the lumps (757 cells, 3 ≤ r₁, r₂ ≤ 9): walker nodes − H(U_total)² = +0.00029 ± 0.00015.**
  Against the product rule H(U₁)²H(U₂)²: −0.0036 (the cross term is −0.0039). The sum rule wins by about 25σ.
  The ruler is a function of the local total U, as Stage 6 says.
- Walker U vs exact: rms 0.0056 per cell (noise). Between the lumps the clock vs T/H(U_exact) gives −0.0010 ± 0.00017.
  That error is naive, because neighbouring cells are correlated. I did not chase it; the clock-vs-measured-U relation is an identity.

### Step 3: probe and pre-registration of the sweep (16:40)

Probe: one config (k = 0.3, d = 10, two balls a = 3) at R = 24: 15 s for 3 solves.
At strong field (U_surface 1.61, U from the partner 0.33): x = 0.8629 vs 2×2 0.8602 (tides) vs first order 0.8375; binding / (1PN value) = 0.84.

Sweep: k ∈ {0.01, 0.05, 0.3, 1.0} × d ∈ {8, 12, 16} × sizes {(3,3), (3,2)}, R = 24, about 6 min.
Predictions:
1. x_a vs the 2×2 rule: relative deviation ≤ 0.5 % for all configs (≤ 0.05 % when U_other ≤ 0.05).
2. binding / GR-1PN binding → 1 as u → 0. A linear fit in u_mean = (u₁₂ + u₂₁)/2 over configs with u_mean ≤ 0.1 extrapolates to 1.00 ± 0.01.
3. Induced-multipole residual rms ≤ 2 % of U rms.

### Step 4: sweep results (`b_sweep.py`, R = 24, 24 configs, 12.0 min; slower than the probe because other jobs shared the CPU)

| k | d | sizes | u_mean | x vs 2×2 (max rel. dev.) | binding / GR-1PN | induced residual / U rms |
|---|---|---|---|---|---|---|
| 0.01 | 8 | 3,3 | 0.084 | 1.2·10⁻⁴ | 0.957 | 0.16 % |
| 0.01 | 12 | 3,3 | 0.044 | 2.3·10⁻⁵ | 0.978 | 0.08 % |
| 0.01 | 16 | 3,2 | 0.016 | 1.9·10⁻⁶ | 0.992 | 0.01 % |
| 0.05 | 16 | 3,3 | 0.076 | 7.9·10⁻⁵ | 0.961 | 0.19 % |
| 0.3 | 16 | 3,3 | 0.137 | 4.4·10⁻⁴ | 0.930 | 0.58 % |
| 0.3 | 8 | 3,3 | 0.455 | 7.4·10⁻³ | 0.788 | 2.05 % |
| 1.0 | 16 | 3,2 | 0.128 | 4.8·10⁻⁴ | 0.935 | 0.48 % |
| 1.0 | 8 | 3,3 | 0.537 | 1.29·10⁻² | 0.751 | 3.04 % |

The full 24 rows are in `results/b_sweep_R24.json`. U_surface runs from 0.5 (k = 0.01) to 1.87 (k = 1).

- **Binding / GR-1PN vs u_mean: linear fit (u ≤ 0.1, 9 configs) gives intercept 0.9998 and slope −0.504.** A quadratic over all 24 gives
  intercept 0.9996 ± 0.0007. The slope −1/2 is the counts' own prediction: binding/GR = x_b ≈ 1 − u/2.
- Pre-registration:
  1. x vs 2×2 ≤ 0.5 % for all configs: **✘ by the letter.** It fails in 5 strong, close configs (d = 8 with k ≥ 0.3, and k = 1 at d = 12),
     up to 1.29 %. Weak field (U_other ≤ 0.05): 2.3·10⁻⁵ ✔. The cause is tides: the partner's U varies across a sink of radius 3 at distance 8,
     and the 2×2 rule assumes it is uniform.
  2. binding/GR → 1.00 ± 0.01: **✔ (0.9998).**
  3. induced residual ≤ 2 %: **✘ for 2 configs** (2.05 %, 3.04 %, both d = 8 with k ≥ 0.3). It holds for the other 22.

### Step 5: Lean, Stage 10 (`Physics/Stage10.lean`; standard axioms; two compile rounds of about 4.5 min each under load)

| theorem | statement | label |
|---|---|---|
| `shielding_solution` | x₁ = (1 − u₂₁/2)/(1 − u₂₁u₁₂/4), likewise x₂ | new to us |
| `two_body_mass` | M₁x₁ + M₂x₂ = (M₁ + M₂ − M₁M₂/d)/(1 − M₁M₂/(4d²)) | new to us |
| `binding_first_order` | = M₁ + M₂ − M₁M₂/d + M_tot·M₁M₂/(4d²): the 1PN binding plus a second-order remainder | new to us (binding textbook) |
| `ruler_sum_vs_product`, `ruler_sum_lt_product` | H(u₁+u₂)² − H(u₁)²H(u₂)² = −u₁u₂/2 − u₁u₂(u₁+u₂)/4 − u₁²u₂²/16 < 0 | algebra |
| `clock_cross` | T² − (1 − 2U + 2U²)H² = −3U³/2 − U⁴/2: 1PN g₀₀, cross term +4u₁u₂ | algebra |

The Ricci results (B3) and (B4) are sympy only. Lean has no ready metric/Ricci machinery for this, so they are not formalised.

### Bugs and falsified attempts (226b)
1. "The ruler multiplies" (product rule H(U₁)²H(U₂)²) is falsified by run 205's walkers at about 25σ. The ruler is a function of the local total U.
2. Pre-registration items 1 and 3 fail by the letter at strong field and short distance (tides). My thresholds were set for the weak field, without allowing for d = 8.
3. Lean: `field_simp` could not clear (4d² − M₁M₂)⁻¹ without a nonzero hypothesis, so I rewrote the step via `eq_div_iff` + `linear_combination`.
   `shielding_solution`'s first proof (nlinarith) was replaced by substitution before compiling.
4. The clock-vs-exact-U offset between run 205's lumps (−0.0010 ± 0.00017, naive error) is not chased.
   The error ignores correlations between neighbouring cells; it is not a read-out test.

---

## Gate B — report (17:10)

**Run 226, Stage 226b: GATE PASSED at 1PN. The first deviation from GR is identified at 2PN (spatial metric).**

1. **Weak field: superposition holds** (new to us). U is exactly linear in the sources. The clock and ruler are T/H and H² of the **summed** U.
   Run 205's walkers confirm the sum rule for the ruler and exclude the product rule (about 25σ).
2. **First nonlinear correction, part 1: mutual shielding** (new to us). Each sink converts less in the other's potential, by 1 − U_other/2 (2×2 rule, any k;
   2·10⁻⁵ at weak field, ≤ 1.3 % at strong field and d = 8 from tides). Far-field mass: **M₁ + M₂ − M₁M₂/d**, the Newtonian binding energy.
   That is **GR's static 1PN ADM mass** (textbook). Measured: binding/GR → 0.9998, slope −0.504 (predicted −1/2). In Lean: `binding_first_order`.
   Difference from GR: in GR the binding is −2 (redshift) + 1 (strut stress); in the counts it is −1/2 per body and there is no strut.
   Same monopole; the near-zone quadrupole of the binding differs.
3. **First nonlinear correction, part 2: the metric** (new to us). The clock satisfies R₀₀ ≡ 0 for any harmonic U.
   So outside matter g₀₀ = −1 + 2U − 2U² (cross term −4U₁U₂) is exactly the 1PN two-body form in isotropic coordinates (textbook).
   g_ij = 1 + 2U is right at 1PN.
4. **Where it breaks: 2PN spatial curvature** (new to us). R_ij = 2S_ij/(4 − U²) ≠ 0 for any non-spherical U, with S_ij = U∂ᵢ∂ⱼU − 3∂ᵢU∂ⱼU + δᵢⱼ|∇U|².
   The isotropic ruler H² is vacuum **only** for one spherical mass. Two bodies leave a smooth O(M₁M₂) Ricci curvature everywhere, which GR forbids
   (GR's Weyl two-body solution is vacuum except on the strut). The repair, untested, is anisotropic axis rulers that respond to ∂ᵢU∂ⱼU.
   The model already has per-axis node counts.

**Consequence for Stage C (waves):** linearised GR is first order, so the 2PN defect does not block it. But the counts are static and
diffusive (U obeys a Laplace/diffusion equation; walkers random-walk). Before running anything, the honest prior is that disturbances spread diffusively,
not at light speed, and that two scalar counts plus one vector label cannot carry the spin-2 + and × polarisations. The C probe should test exactly that.

Stopping at the gate as the protocol asks. Times: theory 2 s; run-205 check 1.5 min; probe 15 s; sweep 12 min; Lean about 15 min with the build. 16:25–17:10.
