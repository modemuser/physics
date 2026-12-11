# Run 249: Is the momentum label just conserved momentum? (deriving it from pair events)

Lab notebook, 2026-11-08. Repo: ``, folder `run249/` (pointer in a private sandbox).
Dashboard: `run249/dashboard.html`, served on port 5189.
Python: `../.venv/bin/python` (numpy 2.4.6, scipy 1.17.1). The machine was shared with other jobs (load average 70–120 on 10 cores),
so every timing here is under load.

Abbreviations, defined once:
- MC = walker Monte Carlo (simulated walker by walker);
- WALK = the existing hop rule (every step a fresh random direction out of 6, independent of everything);
- GAS6 / GAS18 = momentum-conserving walker gases (run 249's candidate changes) with 6 or 18 velocities, see Step 2;
- D_tag = diffusion constant of something a walker carries passively (a tag, the conversion heat that makes U, run 226's label).
  Unit convention: WALK has D_tag = 1/6 per step;
- ν = kinematic shear viscosity: the diffusion constant of transverse momentum (same units);
- LT = Lense–Thirring; J/M = spin over mass read from the far fields; ⟨ρ²⟩_s = conversion-weighted mean of x² + y² in matter.

Hypothesis: the label is momentum. If all events conserve momentum (Noether, for a shift-invariant rule), a conserved momentum
density exists automatically and obeys the label's transport. Counter-hypothesis: some existing event does not conserve momentum.

---

## Step 1: audit (16:45)

### 1a. Reading the code

Code read: a private sandbox (`step`, `_pair_events`), `run226/mc.py` (hops, conversion, label stamping),
`run226/lattice.py` (mean equations). Two meanings of "momentum" make sense for a walker:
- **kinematic**: the walker's velocity, i.e. the hop it makes (on a lattice with unit time step: its displacement);
- **carried**: a vector the walker holds and moves with, but which does not steer it (run 226's label is this kind).

| event | what the code does to walkers / nodes | kinematic momentum | carried vector | nodes |
|---|---|---|---|---|
| hop (`gravity205.step` 1; `mc.py` 1) | every walker draws `d = rng.integers(0, 6)`, independent of its last hop | **not conserved**: each step replaces every velocity by an independent random unit vector; the difference goes to the lattice (nothing else takes it) | rides along: conserved | — |
| exit / entry (reservoir) | open boundary: walkers leave; Poisson entries pointing inward | exchanged with the reservoir (open system) | labels leave; entries unlabelled | — |
| conversion, run 205 (`typ[conv] = 1`) | type flip only; position and next hop unchanged | conserved (nothing moves) | conserved | — |
| conversion, run 226 sink variant | direction-dependent probability, still a flip | conserved | conserved | — |
| conversion + label stamp (run 226) | new heat gets label ±x̂/±ŷ with mean v | — | **created from nothing** unless matter is debited −v per stamp | — |
| split (`_pair_events`) | `n_a += 1` per heat pair | walkers untouched: conserved | untouched | +1 node; nodes carry no vector |
| merge (`_pair_events`) | `n_a −= 1` per pair on an existing node | untouched | untouched | −1 node |
| floor | `n ≥ 1` clip | — | — | node count only |

So the pair events and the conversion are **scalar bookkeeping**: they never touch a walker's position, velocity or label, so they conserve
any momentum trivially. The only events that touch momentum are the **hop** (destroys kinematic momentum every step) and the
**stamp** (creates label). *Our reading of the code; the fact that an unbiased random walk forgets its velocity in one step is textbook.*

### 1b. Closed-box simulation (`audit_box.py`, 2000 steps, 2 min 38 s for all four worlds)

Periodic 21³ torus (translation-invariant, no walls, no reservoir), λ = 2 ticks + 2 heat per cell (37 038 walkers), a 3³ matter lump,
k = 0.3, run 205's pair events **by its own code** (`Gravity205._pair_events`, subclassed, unchanged; merge rule 1, q = 1/4, n0 = 20).
Initial velocities and labels: 30 % +x̂, the rest uniform, so both momenta start near (11 100, 0, 0). The ledger records the change of
every sum, event by event.

| world | P_kin: start → after 1 step → end | Σ\|ΔP_kin\| by hops | by conversion | by pair events | P_lab start → end | walker+matter (labels) |
|---|---|---|---|---|---|---|
| WALK, flip | (11098, 31, −23) → (−119, 37, 16) → (38, −108, 8) | 7.6·10⁵ | 0 | 0 | conserved exactly | — |
| WALK, flip + stamp v = (0.2, 0.1, 0) | same → (−119, 37, 16) | 7.6·10⁵ | 0 | 0 | (11041, 126, −15) → (10127, 935, −26) | **0 drift** with matter ledger (916, −811, 9) |
| GAS6, flip | (11098, 31, −23) → unchanged → unchanged | 0 | 0 | 0 (collisions 0) | conserved | — |
| GAS6, scramble + stamp | (11098, 31, −23) → (11003, 49, −30) | 0 | moves to matter | 0 | (11044, 124, −14) → (9815, 1223, 7) | **0 drift** both for P_kin + matter and P_lab + matter |

- WALK: the kinematic momentum is gone after **one** hop (11 098 → −119). Afterwards P_kin,x has sd 113.0 (iid expectation √(N/3) = 111.1)
  and lag-1 autocorrelation −0.013 (expected 0 ± 0.022). The lattice absorbs about 273 units of momentum per step (rms).
- Pair events: walkers byte-identical before and after `_pair_events` in **every** step of every world (59.8 M splits, 59.1 M merges in the
  WALK world). ΔP = 0 exactly.
- Labels: conserved exactly by hops, conversion-flip and pair events; the stamp changes them, and walker + matter-ledger is exact.

**Step 1 verdict: the counter-hypothesis holds.** The hop does not conserve momentum; it is the only event that touches momentum,
and it destroys it completely every step. Pair events and conversion are blind to momentum.

### 1c. Why Noether does not apply (theory)

- Noether's theorem needs dynamics derived from an action (or a Hamiltonian). A random walk is a dissipative Markov rule. For Markov
  processes the Noether-type theorem (Baez & Fong 2013) links conserved observables to symmetries generated by those observables,
  i.e. to *diagonal* operators that commute with the generator. A lattice shift is not diagonal. What shift invariance does give is that
  Fourier modes e^{ik·x} do not mix: the mean density of mode k decays at Γ(k) = −ln((cos k_x + cos k_y + cos k_z)/3).
  The only mode with Γ → 0 as k → 0 is the walker number. One hydrodynamic mode (number), no conserved vector.
  *Known (Baez–Fong; hydrodynamic modes of a random walk); our reading.*
- The walker's lost momentum goes to the lattice. Physically the walk is a particle in a fixed medium (a Lorentz gas), and the medium
  absorbs every recoil. Translation invariance of the *rule* says nothing about momentum unless the medium's recoil is tracked; here the
  medium is the fixed lattice.
- The kinematic momentum density of WALK is the walker current, j(x → x+e) = (f(x) − f(x+e))/6 off matter, a lattice gradient.
  It is exactly what Stage 9's `no_circulation` covers. So the momentum that the existing rules do have **cannot drag frames**: off matter
  it circulates nowhere, at any J. *New to us (a consequence of Stage 9).*

---
## Step 2: derive, or find the minimal change (16:50–)

### 2a. Theory: what a momentum-conserving change must look like

**(T1) Diffusion plus independence excludes momentum conservation.** A single walker that diffuses must change its velocity, so its
momentum goes somewhere. With independent walkers (the basis of Stage 6's exact mean equations and Stage 8's exact merge factorization)
the only possible taker is the lattice. So momentum conservation needs **walker–walker collisions**, i.e. interacting walkers.
The natural place for them is the pair meeting that already drives splits and merges. *Textbook (a free particle that conserves momentum moves
ballistically); the consequence for physics is ours.*

**(T2) On the 6-neighbour lattice, conserved momentum cannot spread sideways (new to us; the HPP analogue is textbook).**
If momentum is kinematic (velocity = hop), a walker carrying y-momentum hops along y and never leaves its x-plane. Collisions are local
and conserve momentum. Hence for **any** momentum-conserving local rule with 6 axis velocities, the y-momentum of every x-plane is
conserved separately (and the x-momentum of every y-plane). The momentum-flux tensor Σ_c c_x c_y f_c is identically 0: zero shear
viscosity. For a rotating source this means: g_y is confined to the slab |x| ≤ a, g_x to |y| ≤ a, and the mean momentum
outside both slabs is exactly 0. No 1/r³, no LT. (This is the 3D version of the HPP gas's spurious invariants, which is why lattice-gas
hydrodynamics moved to the hexagonal FHP lattice, Frisch–Hasslacher–Pomeau 1986.)

**(T3) The smallest cubic fix is 18 velocities (textbook LBM).** Faces + edges with weights w_face = 2 w_edge = 1/12 have an isotropic
4th moment (`gas18.check_tables`: Σw c_x⁴ = 1/2 = 3 Σw c_x²c_y²). This changes the hop set of physics (diagonal hops).

**(T4) What GAS18 should give, if it is a fluid.** Tags (conversion heat → U; labels) diffuse with D_tag; transverse momentum with ν.
Steady state: D_tag ∇²E = −s, D_tag ∇²W = −v s (label), ν ∇²g_T = −f_T, with f = the momentum actually injected at conversions.
So J_mom / J_lab = (D_tag/ν) · (τ_net/τ_v), where τ_net is the net torque injected (stamped heat velocity minus the arriving tick's velocity)
and τ_v the torque of v alone. The label result J/M = Ω⟨ρ²⟩_s is recovered **only if** D_tag = ν (Schmidt number 1) **and** arriving ticks
carry no co-rotating momentum. Neither is guaranteed: a fluid co-rotates near the source, and ν/D_tag is a property of the collision rule.
The momentum field is the transverse part of the label field (Coulomb gauge vs harmonic gauge), so the gravitomagnetic field B = curl W
agrees but W itself does not for a translating source. *Gravitomagnetism and the Stokes rotlet are textbook; the comparison is ours.*

**(T5) Matter must recoil.** Conservation with stamping means the matter takes −(v − e_arrival) per conversion: a rotating source spins
down at the rate τ_net per step, and in the label model the same torque flows out to the reservoir unbooked. *New to us; simple bookkeeping.*

**(T6) Boost covariance fixes the stamp, not Noether.** "Heat is scrambled" read in the matter's rest frame (isotropic there) gives a lab
mean velocity v: that is the stamping rule's value. The flip rule ("keep the velocity") is also boost covariant and stamps nothing. So the
stamp needs the scramble reading of heat; momentum conservation only says who pays for it (the matter). *Our reading.*

### 2b. GAS6 / GAS18 rules (`gas.py`, `gas18.py`) and transport (`transport.py`, `msd.py`)

Both gases: walkers stream by their velocity; in each cell walkers meet in random disjoint pairs (`rounds` pairings per step); a pair's
ordered velocities are redrawn among the ordered pairs with the same total momentum, with weight w_i w_j (symmetric kernel, so
equilibrium = independent velocities with probabilities w). Number and momentum conserved exactly (Step 1 box: GAS6 collisions change
P_kin by 0 in all 2000 steps). Conversion 'scramble': new velocity from w_c(1 + s c·v), mean exactly v (s = 3 for GAS6, 2 for GAS18).

Transport, periodic box, ρ = 4 per cell:

| rule | D_tag (MSD, L = 24, 400 steps) | D_tag (tag-wave decay, L = 48) | ν (shear wave along x, L = 48, m = 1 / m = 2) | ν (wave along x+y) |
|---|---|---|---|---|
| WALK | 0.1672 / 0.1684 (exact 1/6) | 0.163 | momentum gone after 1 step | — |
| GAS6, 2 rounds | 0.407 | 0.37–0.38 | **0 exactly** (amplitude constant to 1e-16: the plane invariant) | — |
| GAS18, 1 round | 0.897, 0.903 (2 seeds) | 0.91–0.92 | 0.53–0.56 / 0.53–0.54 | 0.59–0.60 |
| GAS18, 2 rounds | — | 0.56–0.58 | 0.35–0.36 | — |

So GAS18 has D_tag/ν ≈ 0.90/0.57 ≈ 1.6 (ν slightly anisotropic, 0.54 axis vs 0.60 diagonal). Two rounds change both, not the ratio.

**Bug 1.** zsh does not word-split `$a`; the first batch of transport runs got one argument each and crashed. Fixed with `${=a}`.
**Bug 2.** `msd.py` divided by 3 twice (WALK gave 0.055 = (1/6)/3). Fixed; WALK now 0.167.

### 2c. Probe, R = 16, a = 5, Ω = 0.06, k = 0.3, λ = 2, 3000 measured steps (`rot.py`, `rot_compare.py`)

Timing (measured, under load): WALK 4.4 ms/step, GAS6 31 ms, GAS18 34 ms (68 k walkers).

| world | M | J_lab/M vs Ω⟨ρ²⟩_s | J_mom/J_lab | τ_net/τ_v | density in matter | momentum W_φ off both slabs vs labels |
|---|---|---|---|---|---|---|
| WALK (+ exact mean) | 11.61 ± 0.03 (exact 11.68) | 0.779 ± 0.013 vs 0.788 (exact 0.788) | — | — | 0.992 ± 0.002 | — |
| GAS6 | 8.30 ± 0.02 | 0.710 ± 0.010 vs 0.718 | (fit meaningless: slabs) | 0.765 | **0.955** | **−0.0037 ± 0.0020** vs 0.0075 ± 0.0002 |
| GAS18 | 7.47 ± 0.02 | 0.718 ± 0.011 vs 0.692 (+2.3σ) | **1.47 ± 0.12** | 0.887 | **0.958** | 0.0097 ± 0.0018 vs 0.0072 ± 0.0002 |

Prediction (T4) for GAS18: (0.90/0.57)·0.887 = 1.40 ± 0.07. Probe 1.47 ± 0.12: consistent.
New: in both gases the total density in matter drops by 4 % (the scramble absorbs the inward momentum of arriving ticks, and the
fluid answers with a pressure gradient). Stage 6's exactly uniform total density, which makes S = 2 and the ruler H², is lost there.

### 2d. Pre-registration of the full runs (17:05, written before launch)

Worlds (R = 20, a = 5, Ω = 0.06, λ = 2, settle 2000, 30 000 measured steps, 20 blocks):
`F-walk` (k = 0.3; validation), `F-q6` (k = 0.3, 2 rounds), `F-q18` (k = 0.3, 1 round), `F-q18-k1` (k = 1.0, 1 round).
Expected time: GAS18 at R = 20 ≈ 70 ms/step alone (scaled from 34 ms at 68 k walkers), so about 40 min; parallel slowdown unknown.

Predictions (hypothesis "the label is momentum" passes only if 3 and 4 hold):
1. Validation: F-walk M, J_lab within 3σ of run 226's exact mean; J_lab/M = Ω⟨ρ²⟩_s within 3σ.
2. GAS6: momentum W_φ off both slabs consistent with 0 (|z| < 3) while the labels there are > 10σ.
3. GAS18: J_mom/J_lab = 1 within 3σ (hypothesis) **vs** = (D_tag/ν)(τ_net/τ_v) within 10 % (fluid prediction, T4).
4. GAS18, k = 0.3 vs k = 1: J_mom/M the same within 3σ (parameter-free, hypothesis) **vs** different, following τ_net/τ_v (T4).
5. Labels in both gases: J_lab/M = Ω⟨ρ²⟩_s within 3 % (labels ride on tags, as U does).
6. GAS18 dragging falloff: wall-corrected exponent of ω_mom over a + 3 ≤ ρ ≤ R/2 + 2 within [−3.3, −2.7] (rotlet = LT shape).

### 2e. Validation world F-walk (R = 20, 30 000 steps, 5.5 min at 10 ms/step)

| quantity | MC | run 226 exact mean | pull |
|---|---|---|---|
| M | 10.896 ± 0.017 | 10.907 | −0.7σ |
| J_lab | 8.663 ± 0.034 | 8.593 | +2.0σ |
| J_lab/M | 0.7951 ± 0.0028 | 0.7878 (source Ω⟨ρ²⟩_s 0.7876) | +2.6σ |
| total density in matter | 1.0007 ± 0.0015 | 1 | +0.5σ |
| wall-corrected ω falloff exponent (labels) | −3.016 | −3 | — |

Pre-registered item 1 passes (all within 3σ; J/M at 2.6σ, and 20-block jackknife errors scatter by about ±25 %).
The probe's matter density 0.992 ± 0.002 (Step 2c) was a fluctuation: the R = 20 run gives 1.0007 ± 0.0015.

---

## Step 3 (replaced): Lean no-go instead of the derivation — `Physics/Momentum249.lean`

The brief asks for Step 3 only if Step 2 holds. It does not hold (Step 1: the hop destroys momentum; Step 2: the only conserving
change on physics's lattice cannot transport momentum sideways). So instead of "momentum ⇒ label", I proved the two no-go facts that
the result rests on. Standard axioms only, no `sorry`; compiled standalone (`lake env lean Physics/Momentum249.lean`, 4.5 min under load).

| theorem | statement | label |
|---|---|---|
| `walk_forgets` | an unbiased 6-direction hop has mean velocity 0, whatever came before: the walk keeps no momentum | textbook |
| `plane_momentum_stream` | on a periodic box, streaming keeps the y-momentum of every plane x = x₀ when y-carrying velocities have no x-component | new to us |
| `plane_momentum_invariant` | the same for any sequence of cell-by-cell momentum-conserving collisions, for all time | new to us (HPP analogue textbook) |
| `six_axis_plane_invariant` | instance for physics's 6 axis velocities: every momentum-conserving walker gas on this lattice keeps each plane's y-momentum | new to us |

Not wired into `Physics.lean` / `Axioms.lean`: another session (run 226b) was editing those files and `Stage10.lean` at the same time
(its `lake env lean Axioms.lean` was running at 17:06). The module imports only Mathlib, so wiring it in is two lines; I left that to avoid a clash.

**Bug 3 (Lean).** `Fintype (ZMod n)` needs `[NeZero n]`. **Bug 4 (Lean).** `deriving Fintype` for the 6-constructor inductive produced
an ill-typed instance in this toolchain (`enumList_nodup` type mismatch). I replaced it with a hand-written `Fintype` instance.

### 2f. Full GAS18 worlds (R = 20, a = 5, Ω = 0.06, 1 round, 30 000 steps; 17:05–17:53, 87 ms/step, 4 worlds in parallel under load)

| quantity | F-q18 (k = 0.3) | F-q18-k1 (k = 1) |
|---|---|---|
| M (U fit) | 7.186 ± 0.011 | 8.751 ± 0.008 |
| J_lab/M vs Ω⟨ρ²⟩_s | 0.6959 ± 0.0040 vs 0.6919 (+0.6 %, +1.0σ) | 0.8533 ± 0.0028 vs 0.8473 (+0.7 %, +2.1σ) |
| **J_mom/M** | **0.990 ± 0.018** | **1.311 ± 0.011** |
| **J_mom/J_lab** | **1.423 ± 0.029** | **1.537 ± 0.014** |
| τ_net/τ_v (net torque injected / torque of v alone) | 0.8841 ± 0.0020 | 0.9142 ± 0.0021 |
| fluid prediction (D_tag/ν)(τ_net/τ_v), D_tag/ν = 1.58 ± 0.09 | 1.40 ± 0.08 (measured +1.9 %) | 1.44 ± 0.08 (measured +6.4 %) |
| J_mom / (M Ω⟨ρ²⟩_s) | 1.431 ± 0.026 | 1.548 ± 0.013 |
| wall-corrected ω falloff exponent: labels / momentum | −3.017 / −3.25 | −3.033 / −3.07 |
| momentum W_φ off both slabs vs labels | 0.0071 ± 0.0007 vs 0.0057 | 0.0137 ± 0.0006 vs 0.0086 |
| total density in matter | **0.9598 ± 0.0003** | **0.8900 ± 0.0002** |
| total density, shells r ≥ 6 | 1.0000 ± 0.0002 | within 0.0002 of 1 (shell r ≈ 5.3, touching matter: 0.994) |

Pre-registration, item by item:
3. Hypothesis "J_mom = J_lab": **fails**, by 14σ (k = 0.3) and 38σ (k = 1). Fluid prediction within 10 %: ✔ (+1.9 %, +6.4 %).
4. Parameter-free J/M: **fails**. J_mom/(M Ω⟨ρ²⟩_s) is 1.431 ± 0.026 at k = 0.3 and 1.548 ± 0.013 at k = 1 (4.0σ apart).
   The torque ratio explains part of the change (+3.4 %), not all of it (+8.2 % observed). The rest is not explained here;
   candidates are ν's anisotropy (0.54 axis vs 0.60 diagonal) weighting differently when the conversions move to the surface (k = 1),
   and the kinetic (Knudsen) layer at the matter. Not chased.
5. Labels: J_lab/M = Ω⟨ρ²⟩_s within 3 %: ✔ (0.6 %, 0.7 %). Labels ride on tags, as U does, also in a colliding gas.
6. GAS18 dragging falloff exponent in [−3.3, −2.7]: ✔ (−3.25, −3.07; the k = 0.3 value is noisy, the fitted momentum wall radius is ±0.8).

So momentum in a fluid **does drag frames with the Lense–Thirring 1/r³ shape** (the Stokes rotlet; textbook), but its strength is not
the label's: J_mom/M carries the Schmidt number D_tag/ν ≈ 1.6 and the co-rotation feedback τ_net/τ_v, both properties of the
collision rule and of k. The label's J/M = Ω⟨ρ²⟩_s holds in the same worlds to < 1 %.

New cost of momentum conservation: the scramble takes the inward momentum of arriving ticks, the gas answers with pressure, and the
total density inside matter drops by 4 % (k = 0.3) to 11 % (k = 1). Stage 6's exactly uniform total density, which gives S = 2 and the
ruler H², is lost inside matter (outside it stays uniform to 2·10⁻⁴). The node ruler was not simulated in these worlds.

### 2g. Full GAS6 world (R = 20, 2 rounds, k = 0.3, 30 000 steps; 17:05–18:23, 148 ms/step)

| quantity | F-q6 |
|---|---|
| **momentum W_φ, mean over the 4256 cells off both slabs (\|x\|, \|y\| > a + 1, \|z\| ≤ a)** | **−0.00016 ± 0.00043** (−0.4σ: zero) |
| labels W_φ, same cells | 0.00678 ± 0.00007 (96σ) |
| mean \|g_y\| outside the slab \|x\| > a + 1 / inside the slab / per-cell noise | 0.011 / 0.026 / 0.013 |
| J_lab/M vs Ω⟨ρ²⟩_s | 0.7094 ± 0.0040 vs 0.7387 (**−4.0 %, −7σ**) |
| U fit rms (1/r − 1/R_b) | 0.0147 (GAS18: 0.0060) |
| total density in matter | 0.9686 ± 0.0001 |
| "J_mom" from a dipole fit | 4.49 ± 0.20; meaningless, since the field is not a dipole (slabs) |

Pre-registration item 2: ✔. The theorem `six_axis_plane_invariant` predicts exactly this: off both slabs, the conserved momentum is zero.
Item 5 for GAS6: ✘. Labels miss Ω⟨ρ²⟩_s by 4 %, and U fits 1/r 2.5× worse than in GAS18. GAS6 is not a fluid. Its tag transport has
long memory (spurious invariants, ballistic stretches between head-on collisions), and the slab-confined flow advects the heat.
Not chased: GAS6 is ruled out by item 2 anyway.

---

## Gate report (18:26)

**Run 249: the hypothesis fails. The label is not the momentum of the existing rules, and no minimal momentum-conserving change gives
it back with its parameter-free J/M. The counter-hypothesis holds: the hop does not conserve momentum.**

1. **Audit.** Pair events (splits, merges, floor) and the conversion never touch a walker's position, velocity or label. In the closed
   box they change momentum by exactly 0 in every one of 2000 steps (59.8 M splits, 59.1 M merges, run 205's own code). The **hop**
   erases kinematic momentum in one step (11 098 → −119; lag-1 autocorrelation −0.013). Noether does not apply: the walk is a
   dissipative Markov rule whose only hydrodynamic mode is the walker number; recoil goes to the fixed lattice.
   *Known (random walk, Baez–Fong); our reading of the code.* Lean: `walk_forgets`.
2. **The momentum the rules do have is the walker current**, a lattice gradient off matter, so by Stage 9's `no_circulation` it cannot drag
   frames. *New to us (consequence of Stage 9).*
3. **Momentum conservation needs walker–walker collisions** (independent diffusing walkers cannot conserve it). This gives up the
   independence that makes Stages 6 and 8 exact.
4. **On physics's 6-neighbour lattice, conserved momentum is stuck in planes**: the y-momentum of every x-plane is conserved for any
   momentum-conserving local rule (`six_axis_plane_invariant`, Lean). No shear viscosity, no 1/r³. MC: momentum off both slabs
   −0.0002 ± 0.0004 vs labels 0.0068. *New to us; HPP analogue textbook.*
5. **With 18 neighbours (the smallest isotropic cubic set), momentum is a fluid and does drag with the LT 1/r³ shape** (exponents
   −3.07, −3.25). But J_mom/J_lab = 1.42 ± 0.03 (k = 0.3) and 1.54 ± 0.01 (k = 1): the Schmidt number D_tag/ν ≈ 1.6 times the
   co-rotation feedback, within 2–6 % of that prediction. J/M depends on the collision rule and on k. The label's J/M = Ω⟨ρ²⟩_s holds
   in the same worlds to 0.6–0.7 %. *Rotlet textbook; the comparison is ours.*
6. **Costs of the conserving change:** total density inside matter drops 4 % (k = 0.3) to 11 % (k = 1); walkers stop being independent.
   Both undercut the exact static results (S = 2, Poisson pairs).
7. **What survives as a reading of the label.** It is momentum-like (a conserved vector, sourced by v per conversion), and the stamp's value v
   follows from "heat is scrambled in the matter's rest frame" (boost covariance), not from Noether. Matter must then recoil, so a rotating
   source spins down at τ_net per step. But "carried by a walker and ignored by its motion" is exactly what physical momentum is not.
   The label stays an added rule: a passive conserved vector on heat, not derived from the existing events.

**Step 3** (Lean derivation "momentum ⇒ label") was not attempted, since Step 2 does not hold. Instead, `Physics/Momentum249.lean` proves
the no-go facts (standard axioms only, not yet wired into `Physics.lean`).

Times (all under load 70–120 on 10 cores): audit 2.6 min; transport and MSD about 25 min; probes about 10 min; full worlds 5.5 min (walk),
48 min (GAS18 ×2), 78 min (GAS6); Lean 3 compiles of about 4.5 min each. Session 16:45–18:26.

**Open:** the extra 5 % k-dependence of J_mom in GAS18 (item 4); the node ruler in a colliding gas (not simulated); whether a passive
vector that nodes absorb and release in splits and merges could make "labels per node" dynamic (Gate A's open question, still open).
