import Mathlib
import Physics.SpaceTime.RuleInTimeOnLinks
import Physics.SpaceTime.SumOverPathsOnLinks
import Physics.SpaceTime.ChainOnTheBox
import Physics.SpaceTime.PlaneWaveStates
import Physics.SpaceTime.TranslationSymmetryOfTheTick
import Physics.SpaceTime.NoetherOnTheTick

/-!
# Noether energy conservation on the model's tick and box plane-wave eigenphases

**Records:** CRY-799
**Shows:**
- **Time-translation Noether conservation on `chain Net` (`tick_energy_conserved`, `tick_energy_sym_conserved`, `tick_energy_kernel_conserved`, `tick_energy_bound`):**
- the model's one-tick map `W := scatter (chain Net n hn) 8` commutes with itself and preserves the `ℓ²` inner product (`NoetherOnTheTick.tick_preserves_inner`), so for EVERY initial state `f : Link n → ℝ` and every `t : ℕ`: `∑ ℓ, (W^[t] f) ℓ * W (W^[t] f) ℓ = ∑ ℓ, f ℓ * W f ℓ` (and likewise in kernel-power form `K n hn.
- From `Rule In Time On Links.chain runs backwards`, `invTick f := turn (W (turn f))` is the two-sided inverse and `ℓ²`-adjoint of `W`, and `symTick f := (1/2) • (W f + invTick f)` is self-adjoint, commutes with `W`, and has the same expectation `∑ ℓ, f ℓ * symTick f ℓ = ∑ ℓ, f ℓ * W f ℓ`.
- Moreover `|∑ ℓ, f ℓ * W f ℓ| ≤ ∑ ℓ, (f ℓ) ^ 2` (so the normalized value lies in `[-1, 1]`).
- **Plane-wave subspace `span(Dst, Src)` and identification with `cos ω` (`scatter_Src_eigen`, `scatter_planeWave_recurrence`, `symTick_planeWave_eigen`, `planeWave_energy_eq_cos`, `boxWaveState_energy_conserved`, `exists_boxWaveState_energy`):**
**Does not show:**
- Diagonalisability or spectral completeness of `W` across all 8 bands (only the propagating 2-plane `span(Dst, Src)` and an explicit `+1` frozen-band witness `frozenLoop` are constructed).
- Continuum energy `E = ω / Δt` or identification of the tick count with coordinate time (`CRY-780`).
- Non-periodic infinite lattice `ℤ⁴` (`chain Net` is on the finite box `Fin 4 → ZMod n`).
- `n : ℕ` with `[NeZero n]` and `hn : 2 ≤ n` (from `Rule In Time On Links.chain Net`).
**Rests on:** none (mathematics only)
-/

namespace Physics.SpaceTime.NoetherEnergyOnTheTick

open Real Complex Finset Matrix
open Physics.Util.FiniteNet
open Physics.SpaceTime.RuleInTimeOnLinks
open Physics.SpaceTime.SumOverPathsOnLinks
open Physics.SpaceTime.DispersionFromRule
open Physics.SpaceTime.ChainOnTheBox
open Physics.SpaceTime.PlaneWaveStates
open Physics.SpaceTime.TranslationSymmetryOfTheTick
open Physics.SpaceTime.NoetherOnTheTick

set_option linter.unusedSectionVars false

noncomputable section

/-! ### 1. Time-translation Noether conservation and `symTick` on `towerNet` -/

/-- Inverse of `scatter (towerNet n hn) 8`, built directly from `RuleInTimeOnLinks.tower_runs_backwards`. -/
def invTick (n : ℕ) [NeZero n] (hn : 2 ≤ n) (f : Link n → ℝ) : Link n → ℝ :=
  turn (towerNet n hn) (scatter (towerNet n hn) 8 (turn (towerNet n hn) f))

/-- Time-symmetric tick observable `(1/2) (W + W⁻¹) = (1/2) (W + Wᵀ)` on `Link n → ℝ`. -/
def symTick (n : ℕ) [NeZero n] (hn : 2 ≤ n) (f : Link n → ℝ) : Link n → ℝ :=
  (1 / 2 : ℝ) • (scatter (towerNet n hn) 8 f + invTick n hn f)

lemma turn_turn_tower (n : ℕ) [NeZero n] (hn : 2 ≤ n) (f : Link n → ℝ) :
    turn (towerNet n hn) (turn (towerNet n hn) f) = f := by
  funext ℓ
  simp [turn, (towerNet n hn).rev_rev]

theorem invTick_left (n : ℕ) [NeZero n] (hn : 2 ≤ n) (f : Link n → ℝ) :
    invTick n hn (scatter (towerNet n hn) 8 f) = f :=
  tower_runs_backwards n hn f

theorem invTick_right (n : ℕ) [NeZero n] (hn : 2 ≤ n) (f : Link n → ℝ) :
    scatter (towerNet n hn) 8 (invTick n hn f) = f := by
  have h := tower_runs_backwards n hn (turn (towerNet n hn) f)
  have h' := congrArg (turn (towerNet n hn)) h
  rw [turn_turn_tower, turn_turn_tower] at h'
  exact h'

lemma invTick_add (n : ℕ) [NeZero n] (hn : 2 ≤ n) (f g : Link n → ℝ) :
    invTick n hn (f + g) = invTick n hn f + invTick n hn g := by
  have hturn : ∀ a b : Link n → ℝ, turn (towerNet n hn) (a + b) =
      turn (towerNet n hn) a + turn (towerNet n hn) b := by
    intro a b; funext ℓ; simp [turn]
  unfold invTick
  rw [hturn, scatter_add, hturn]

lemma invTick_smul (n : ℕ) [NeZero n] (hn : 2 ≤ n) (c : ℝ) (f : Link n → ℝ) :
    invTick n hn (c • f) = c • invTick n hn f := by
  have hturn : ∀ (r : ℝ) (a : Link n → ℝ), turn (towerNet n hn) (r • a) =
      r • turn (towerNet n hn) a := by
    intro r a; funext ℓ; simp [turn]
  have h0 : scatter (towerNet n hn) 8 0 = 0 := by
    funext e; simp [scatter, Net.p]
  have hlin := scatter_linear (towerNet n hn) 8 c (turn (towerNet n hn) f) 0
  rw [add_zero, h0, add_zero] at hlin
  unfold invTick
  rw [hturn, hlin, hturn]

lemma scatter_smul (n : ℕ) [NeZero n] (hn : 2 ≤ n) (c : ℝ) (f : Link n → ℝ) :
    scatter (towerNet n hn) 8 (c • f) = c • scatter (towerNet n hn) 8 f := by
  have h0 : scatter (towerNet n hn) 8 0 = 0 := by
    funext e; simp [scatter, Net.p]
  have hlin := scatter_linear (towerNet n hn) 8 c f 0
  rwa [add_zero, h0, add_zero] at hlin

theorem invTick_adjoint (n : ℕ) [NeZero n] (hn : 2 ≤ n) (g f : Link n → ℝ) :
    ∑ ℓ : Link n, g ℓ * invTick n hn f ℓ =
      ∑ ℓ : Link n, scatter (towerNet n hn) 8 g ℓ * f ℓ := by
  rw [← tick_preserves_inner n hn g (invTick n hn f), invTick_right]

theorem symTick_commutes (n : ℕ) [NeZero n] (hn : 2 ≤ n) (f : Link n → ℝ) :
    scatter (towerNet n hn) 8 (symTick n hn f) = symTick n hn (scatter (towerNet n hn) 8 f) := by
  unfold symTick
  rw [scatter_smul, scatter_add, invTick_right, invTick_left, add_comm]

theorem symTick_selfAdjoint (n : ℕ) [NeZero n] (hn : 2 ≤ n) (g f : Link n → ℝ) :
    ∑ ℓ : Link n, g ℓ * symTick n hn f ℓ = ∑ ℓ : Link n, symTick n hn g ℓ * f ℓ := by
  have h1 : ∀ x : Link n, g x * symTick n hn f x =
      (1 / 2 : ℝ) * (g x * scatter (towerNet n hn) 8 f x) +
        (1 / 2 : ℝ) * (g x * invTick n hn f x) := by
    intro x; simp [symTick]; ring
  have h2 : ∀ x : Link n, symTick n hn g x * f x =
      (1 / 2 : ℝ) * (scatter (towerNet n hn) 8 g x * f x) +
        (1 / 2 : ℝ) * (invTick n hn g x * f x) := by
    intro x; simp [symTick]; ring
  simp_rw [h1, h2, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [invTick_adjoint n hn g f]
  have h3 : ∑ ℓ : Link n, invTick n hn g ℓ * f ℓ =
      ∑ ℓ : Link n, g ℓ * scatter (towerNet n hn) 8 f ℓ := by
    calc ∑ ℓ : Link n, invTick n hn g ℓ * f ℓ
        = ∑ ℓ : Link n, f ℓ * invTick n hn g ℓ := by
          refine Finset.sum_congr rfl (fun ℓ _ => mul_comm _ _)
      _ = ∑ ℓ : Link n, scatter (towerNet n hn) 8 f ℓ * g ℓ := invTick_adjoint n hn f g
      _ = ∑ ℓ : Link n, g ℓ * scatter (towerNet n hn) 8 f ℓ := by
          refine Finset.sum_congr rfl (fun ℓ _ => mul_comm _ _)
  rw [h3]
  ring

theorem symTick_expectation_eq (n : ℕ) [NeZero n] (hn : 2 ≤ n) (f : Link n → ℝ) :
    ∑ ℓ : Link n, f ℓ * symTick n hn f ℓ =
      ∑ ℓ : Link n, f ℓ * scatter (towerNet n hn) 8 f ℓ := by
  have h1 : ∀ x : Link n, f x * symTick n hn f x =
      (1 / 2 : ℝ) * (f x * scatter (towerNet n hn) 8 f x) +
        (1 / 2 : ℝ) * (f x * invTick n hn f x) := by
    intro x; simp [symTick]; ring
  simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [invTick_adjoint n hn f f]
  have hcomm : ∑ ℓ : Link n, scatter (towerNet n hn) 8 f ℓ * f ℓ =
      ∑ ℓ : Link n, f ℓ * scatter (towerNet n hn) 8 f ℓ :=
    Finset.sum_congr rfl (fun ℓ _ => mul_comm _ _)
  rw [hcomm]
  ring

/-- **Energy conservation on the tower's tick (`CRY-093`):**
since `W := scatter (towerNet n hn) 8` commutes with itself and preserves the `ℓ²` inner product,
`⟨W^[t] f, W (W^[t] f)⟩ = ⟨f, W f⟩` for every `f : Link n → ℝ` and every `t : ℕ`. -/
theorem tick_energy_conserved (n : ℕ) [NeZero n] (hn : 2 ≤ n)
    (f : Link n → ℝ) (t : ℕ) :
    ∑ ℓ : Link n, ((scatter (towerNet n hn) 8)^[t] f) ℓ *
        scatter (towerNet n hn) 8 ((scatter (towerNet n hn) 8)^[t] f) ℓ =
      ∑ ℓ : Link n, f ℓ * scatter (towerNet n hn) 8 f ℓ :=
  tick_noether_conserved n hn (scatter (towerNet n hn) 8) (fun _ => rfl) f f t

/-- Symmetric energy form: `⟨W^[t] f, symTick (W^[t] f)⟩ = ⟨f, W f⟩` for all `t : ℕ`. -/
theorem tick_energy_sym_conserved (n : ℕ) [NeZero n] (hn : 2 ≤ n)
    (f : Link n → ℝ) (t : ℕ) :
    ∑ ℓ : Link n, ((scatter (towerNet n hn) 8)^[t] f) ℓ *
        symTick n hn ((scatter (towerNet n hn) 8)^[t] f) ℓ =
      ∑ ℓ : Link n, f ℓ * scatter (towerNet n hn) 8 f ℓ := by
  rw [symTick_expectation_eq, tick_energy_conserved]

/-- Kernel-power form: `⟨K^t f, K (K^t f)⟩ = ⟨f, K f⟩` for all `t : ℕ`. -/
theorem tick_energy_kernel_conserved (n : ℕ) [NeZero n] (hn : 2 ≤ n)
    (f : Link n → ℝ) (t : ℕ) :
    ∑ ℓ : Link n, ((K n hn ^ t) *ᵥ f) ℓ * (K n hn *ᵥ ((K n hn ^ t) *ᵥ f)) ℓ =
      ∑ ℓ : Link n, f ℓ * (K n hn *ᵥ f) ℓ := by
  simp_rw [← tower_iterate_eq_pow n hn t f, ← tower_scatter_eq_kernel n hn]
  exact tick_energy_conserved n hn f t

/-- By orthogonality of `W`, `|⟨f, W f⟩| ≤ |f|²`, so `⟨f, W f⟩ / |f|² ∈ [-1, 1]`. -/
theorem tick_energy_bound (n : ℕ) [NeZero n] (hn : 2 ≤ n) (f : Link n → ℝ) :
    |∑ ℓ : Link n, f ℓ * scatter (towerNet n hn) 8 f ℓ| ≤ ∑ ℓ : Link n, (f ℓ) ^ 2 := by
  set Wf := scatter (towerNet n hn) 8 f
  have hsq : ∑ ℓ : Link n, (Wf ℓ) ^ 2 = ∑ ℓ : Link n, (f ℓ) ^ 2 :=
    tower_keeps_squares n hn f
  have hpos1 : 0 ≤ ∑ ℓ : Link n, (f ℓ - Wf ℓ) ^ 2 :=
    Finset.sum_nonneg (fun ℓ _ => sq_nonneg _)
  have hpos2 : 0 ≤ ∑ ℓ : Link n, (f ℓ + Wf ℓ) ^ 2 :=
    Finset.sum_nonneg (fun ℓ _ => sq_nonneg _)
  have hexp1 : ∑ ℓ : Link n, (f ℓ - Wf ℓ) ^ 2 =
      ∑ ℓ : Link n, (f ℓ) ^ 2 - 2 * ∑ ℓ : Link n, f ℓ * Wf ℓ + ∑ ℓ : Link n, (Wf ℓ) ^ 2 := by
    have hpt : ∀ ℓ : Link n, (f ℓ - Wf ℓ) ^ 2 = (f ℓ) ^ 2 - 2 * (f ℓ * Wf ℓ) + (Wf ℓ) ^ 2 := by
      intro ℓ; ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hexp2 : ∑ ℓ : Link n, (f ℓ + Wf ℓ) ^ 2 =
      ∑ ℓ : Link n, (f ℓ) ^ 2 + 2 * ∑ ℓ : Link n, f ℓ * Wf ℓ + ∑ ℓ : Link n, (Wf ℓ) ^ 2 := by
    have hpt : ∀ ℓ : Link n, (f ℓ + Wf ℓ) ^ 2 = (f ℓ) ^ 2 + 2 * (f ℓ * Wf ℓ) + (Wf ℓ) ^ 2 := by
      intro ℓ; ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsq] at hexp1 hexp2
  rw [abs_le]
  constructor <;> linarith

/-! ### 2. Plane-wave subspace `span(Dst, Src)` and identification with `cos ω` -/

/-- Link-level plane-wave state on the tower's box (`PlaneWaveStates` family for `boxWave`). -/
def boxWaveState (n : ℕ) [NeZero n] (m : Fin 4 → ℤ) (φ x y : ℝ) : Link n → ℝ :=
  x • Dst n (boxWave n m φ) + y • Src n (boxWave n m φ)

/-- Scattering of `Src g` for any place eigenmode `g` with neighbour sum `8 * F * g`:
`scatter (Src g) = (2 * F) • Src g - Dst g`. -/
theorem scatter_Src_eigen (n : ℕ) [NeZero n] (hn : 2 ≤ n) (F : ℝ) (g : Place n → ℝ)
    (hg : ∀ v, ∑ i : Fin 4, (g (v + ei n i) + g (v - ei n i)) = 8 * F * g v) :
    scatter (towerNet n hn) 8 (Src n g) = (2 * F) • Src n g - Dst n g := by
  funext e
  obtain ⟨i, b, u⟩ := e
  rw [tower_scatter_cell n hn (Src n g) u (i, b)]
  have hs : ∀ c' : Fin 4 × Bool,
      Src n g ((towerNet n hn).rev (c'.1, c'.2, u)) = g (u + step n c'.2 c'.1) / 8 :=
    fun _ => rfl
  rw [Finset.sum_congr rfl (fun c' _ => hs c'), ← Finset.sum_div, sum_step_add, hg u, hs (i, b)]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Src, Dst]
  ring

/-- Every state `x • Dst g + y • Src g` (with neighbour sum `8 F g`) satisfies
`W (W f) + f = (2 * F) • W f`. -/
theorem scatter_planeWave_recurrence (n : ℕ) [NeZero n] (hn : 2 ≤ n) (F : ℝ) (g : Place n → ℝ)
    (hg : ∀ v, ∑ i : Fin 4, (g (v + ei n i) + g (v - ei n i)) = 8 * F * g v)
    (x y : ℝ) :
    let W := scatter (towerNet n hn) 8
    let f := x • Dst n g + y • Src n g
    W (W f) + f = (2 * F) • W f := by
  intro W f
  have hW1 : W f = (-y) • Dst n g + (x + 2 * F * y) • Src n g := by
    dsimp only [W, f]
    rw [scatter_comb hn x y (Dst n g) (Src n g), scatter_Dst hn, scatter_Src_eigen n hn F g hg]
    funext ℓ
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hW2 : W (W f) = (-(x + 2 * F * y)) • Dst n g + (-y + 2 * F * (x + 2 * F * y)) • Src n g := by
    dsimp only [W] at hW1 ⊢
    rw [hW1, scatter_comb hn, scatter_Dst hn, scatter_Src_eigen n hn F g hg]
    funext ℓ
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hW2, hW1]
  funext ℓ
  simp only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- On `span(Dst g, Src g)`, `invTick f = (2 * F) • f - W f`, so `symTick f = F • f`. -/
theorem symTick_planeWave_eigen (n : ℕ) [NeZero n] (hn : 2 ≤ n) (F : ℝ) (g : Place n → ℝ)
    (hg : ∀ v, ∑ i : Fin 4, (g (v + ei n i) + g (v - ei n i)) = 8 * F * g v)
    (x y : ℝ) :
    symTick n hn (x • Dst n g + y • Src n g) = F • (x • Dst n g + y • Src n g) := by
  set W := scatter (towerNet n hn) 8
  set f := x • Dst n g + y • Src n g
  have hrec : W (W f) + f = (2 * F) • W f :=
    scatter_planeWave_recurrence n hn F g hg x y
  have hinv_eq : invTick n hn f = (2 * F) • f - W f := by
    have h1 := congrArg (invTick n hn) hrec
    rw [invTick_add, invTick_smul, invTick_left, invTick_left] at h1
    funext ℓ
    have h1ℓ := congrFun h1 ℓ
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h1ℓ ⊢
    linarith
  unfold symTick
  rw [hinv_eq]
  funext ℓ
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- For every state `f = x • Dst g + y • Src g` (with neighbour sum `8 F g`),
`⟨f, W f⟩ = F * |f|²`. -/
theorem planeWave_energy_eq (n : ℕ) [NeZero n] (hn : 2 ≤ n) (F : ℝ) (g : Place n → ℝ)
    (hg : ∀ v, ∑ i : Fin 4, (g (v + ei n i) + g (v - ei n i)) = 8 * F * g v)
    (x y : ℝ) :
    let f := x • Dst n g + y • Src n g
    ∑ ℓ : Link n, f ℓ * scatter (towerNet n hn) 8 f ℓ = F * ∑ ℓ : Link n, (f ℓ) ^ 2 := by
  intro f
  rw [← symTick_expectation_eq n hn f, symTick_planeWave_eigen n hn F g hg x y]
  have hsq : ∀ ℓ : Link n, f ℓ * (F • (x • Dst n g + y • Src n g)) ℓ = F * (f ℓ) ^ 2 := by
    intro ℓ
    simp only [Pi.smul_apply, smul_eq_mul]
    change f ℓ * (F * f ℓ) = F * (f ℓ) ^ 2
    ring
  rw [Finset.sum_congr rfl (fun ℓ _ => hsq ℓ), ← Finset.mul_sum]

/-- For every box plane-wave state `f = boxWaveState n m φ x y` with `cos ω = FP (Pm n m)` and
every `t : ℕ`, the conserved tick energy equals `cos ω * |f|²`, and `W^[t] f` remains an
eigenstate of `symTick` with eigenvalue `cos ω`. -/
theorem boxWaveState_energy_conserved (n : ℕ) [NeZero n] (hn : 2 ≤ n)
    (m : Fin 4 → ℤ) (φ x y ω : ℝ) (hω : Real.cos ω = FP (Pm n m)) (t : ℕ) :
    let W := scatter (towerNet n hn) 8
    let f := boxWaveState n m φ x y
    (∑ ℓ : Link n, (W^[t] f) ℓ * W (W^[t] f) ℓ = Real.cos ω * ∑ ℓ : Link n, (f ℓ) ^ 2) ∧
    symTick n hn (W^[t] f) = Real.cos ω • (W^[t] f) := by
  intro W f
  have heig : ∀ v, ∑ i : Fin 4, (boxWave n m φ (v + ei n i) + boxWave n m φ (v - ei n i)) =
      8 * Real.cos ω * boxWave n m φ v := by
    intro v
    rw [boxWave_eigen, hω]
  have hsym0 : symTick n hn f = Real.cos ω • f :=
    symTick_planeWave_eigen n hn (Real.cos ω) (boxWave n m φ) heig x y
  have hsymt : symTick n hn (W^[t] f) = Real.cos ω • (W^[t] f) := by
    induction t with
    | zero => simpa using hsym0
    | succ t ih =>
      dsimp only [W] at ih ⊢
      rw [Function.iterate_succ_apply', ← symTick_commutes n hn, ih, scatter_smul]
  have hcons := tick_energy_conserved n hn f t
  have he := planeWave_energy_eq n hn (Real.cos ω) (boxWave n m φ) heig x y
  exact ⟨hcons.trans he, hsymt⟩

/-- Non-vacuity of `Dst n (boxWave n m 0)`: its `ℓ²` norm squared is strictly positive (`≥ 1/8`). -/
theorem boxWaveState_Dst_normSq_pos (n : ℕ) [NeZero n] (m : Fin 4 → ℤ) :
    0 < ∑ ℓ : Link n, (boxWaveState n m 0 1 0 ℓ) ^ 2 := by
  have hval : boxWaveState n m 0 1 0 (0, true, 0 - step n true 0) = 1 / 8 := by
    simp [boxWaveState, Dst, boxWave_nonzero]
  have hge : (boxWaveState n m 0 1 0 (0, true, 0 - step n true 0)) ^ 2 ≤
      ∑ ℓ : Link n, (boxWaveState n m 0 1 0 ℓ) ^ 2 :=
    Finset.single_le_sum (fun ℓ _ => sq_nonneg _) (Finset.mem_univ _)
  rw [hval] at hge
  linarith

/-- Full-time realization of `PlaneWaveStates.exists_states` with conserved energy `cos ω |f₀|²`:
the three-tick condition extends to all `t : ℕ` via `tower_rule_in_time`, and the link state
lies in `boxWaveState` so its conserved energy is `cos ω * ∑ ℓ, (f₀ ℓ)^2`. -/
theorem exists_boxWaveState_energy (n : ℕ) [NeZero n] (hn : 2 ≤ n)
    (m : Fin 4 → ℤ) (φ A α ω : ℝ) (hω : Real.cos ω = FP (Pm n m)) :
    ∃ x y : ℝ,
      let f₀ := boxWaveState n m φ x y
      let W := scatter (towerNet n hn) 8
      (∀ t : ℕ, ∀ v : Place n,
        (towerNet n hn).p (W^[t] f₀) v = (A * Real.cos (ω * t + α)) * boxWave n m φ v) ∧
      (∀ t : ℕ,
        ∑ ℓ : Link n, (W^[t] f₀) ℓ * W (W^[t] f₀) ℓ =
          Real.cos ω * ∑ ℓ : Link n, (f₀ ℓ) ^ 2) := by
  set F := FP (Pm n m) with hF
  have heig : ∀ v, ∑ i : Fin 4, (boxWave n m φ (v + ei n i) + boxWave n m φ (v - ei n i)) =
      8 * F * boxWave n m φ v := fun v => boxWave_eigen m φ v
  have hxy : ∃ x y : ℝ,
      (∀ v, (towerNet n hn).p (boxWaveState n m φ x y) v = (A * Real.cos α) * boxWave n m φ v) ∧
      (∀ v, (towerNet n hn).p (scatter (towerNet n hn) 8 (boxWaveState n m φ x y)) v =
        (A * Real.cos (ω + α)) * boxWave n m φ v) := by
    by_cases h1 : F ^ 2 = 1
    · have hs : Real.sin ω = 0 := by
        have hsc := Real.sin_sq_add_cos_sq ω
        rw [hω, h1] at hsc
        exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
      have hT : A * Real.cos (ω + α) = F * (A * Real.cos α) := by
        rw [Real.cos_add, hs, hω]; ring
      obtain ⟨a, b⟩ := family hn F (boxWave n m φ) heig (A * Real.cos α) 0
      refine ⟨A * Real.cos α, 0, fun v => by simpa [boxWaveState] using a v, fun v => ?_⟩
      dsimp only [boxWaveState]
      rw [b v, hT]
      ring
    · set y := (A * Real.cos (ω + α) - F * (A * Real.cos α)) / (F ^ 2 - 1)
      set x := A * Real.cos α - y * F
      obtain ⟨a, b⟩ := family hn F (boxWave n m φ) heig x y
      refine ⟨x, y, fun v => ?_, fun v => ?_⟩
      · simpa [boxWaveState, x] using by rw [a v]; ring
      · have hy : y * (F ^ 2 - 1) = A * Real.cos (ω + α) - F * (A * Real.cos α) := by
          dsimp [y]; field_simp [sub_ne_zero.mpr h1]
        simpa [boxWaveState] using by rw [b v]; linear_combination (boxWave n m φ v) * hy
  obtain ⟨x, y, hp0, hp1⟩ := hxy
  refine ⟨x, y, ?_, fun t => (boxWaveState_energy_conserved n hn m φ x y ω hω t).1⟩
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    rcases t with _ | _ | t
    · intro v; simpa using hp0 v
    · intro v; simpa using hp1 v
    · intro v
      have hrule := tower_rule_in_time n hn ((scatter (towerNet n hn) 8)^[t] (boxWaveState n m φ x y))
        ((scatter (towerNet n hn) 8)^[t + 1] (boxWaveState n m φ x y))
        ((scatter (towerNet n hn) 8)^[t + 2] (boxWaveState n m φ x y))
        (Function.iterate_succ_apply' (scatter (towerNet n hn) 8) t (boxWaveState n m φ x y))
        (Function.iterate_succ_apply' (scatter (towerNet n hn) 8) (t + 1) (boxWaveState n m φ x y)) v
      have ih0 := ih t (by omega)
      have ih1 := ih (t + 1) (by omega)
      simp only [ih0, ih1] at hrule
      have hmean : (1 / 8 : ℝ) * ∑ i : Fin 4,
          ((A * Real.cos (ω * ((t + 1 : ℕ) : ℝ) + α)) * boxWave n m φ (v + ei n i) +
            (A * Real.cos (ω * ((t + 1 : ℕ) : ℝ) + α)) * boxWave n m φ (v - ei n i)) =
          (A * Real.cos (ω * ((t + 1 : ℕ) : ℝ) + α)) * (F * boxWave n m φ v) := by
        simp_rw [← mul_add]
        rw [← Finset.mul_sum, boxWave_eigen]
        ring
      rw [hmean] at hrule
      have hcos : Real.cos (ω * ((t : ℝ) + 2) + α) + Real.cos (ω * (t : ℝ) + α) =
          2 * F * Real.cos (ω * ((t : ℝ) + 1) + α) := by
        have e1 : ω * ((t : ℝ) + 2) + α = (ω * ((t : ℝ) + 1) + α) + ω := by ring
        have e2 : ω * (t : ℝ) + α = (ω * ((t : ℝ) + 1) + α) - ω := by ring
        rw [e1, e2, Real.cos_add, Real.cos_sub, hω]
        ring
      have hfinal : (towerNet n hn).p ((scatter (towerNet n hn) 8)^[t + 2] (boxWaveState n m φ x y)) v =
          (2 * F * (A * Real.cos (ω * ((t : ℝ) + 1) + α)) -
            A * Real.cos (ω * (t : ℝ) + α)) * boxWave n m φ v := by
        push_cast at hrule
        linarith
      rw [hfinal, show ((t + 2 : ℕ) : ℝ) = (t : ℝ) + 2 by push_cast; ring]
      linear_combination -(A * boxWave n m φ v) * hcos

/-! ### 3. Complex eigenphase identification on `Link n → ℂ` -/

/-- Complexified one-tick kernel on `Link n → ℂ`. -/
def Kℂ (n : ℕ) [NeZero n] (hn : 2 ≤ n) : Matrix (Link n) (Link n) ℂ :=
  (K n hn).map (algebraMap ℝ ℂ)

/-- Complex destination wave on `Link n → ℂ`. -/
def Dstℂ (n : ℕ) [NeZero n] (g : Place n → ℂ) : Link n → ℂ :=
  fun l => g (l.2.2 + step n l.2.1 l.1) / 8

/-- Complex source wave on `Link n → ℂ`. -/
def Srcℂ (n : ℕ) [NeZero n] (g : Place n → ℂ) : Link n → ℂ :=
  fun l => g l.2.2 / 8

private lemma sum_step_addℂ {n : ℕ} [NeZero n] (g : Place n → ℂ) (v : Place n) :
    ∑ c : Fin 4 × Bool, g (v + step n c.2 c.1) =
      ∑ i : Fin 4, (g (v + ei n i) + g (v - ei n i)) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp [step, sub_eq_add_neg]

private lemma sum_inℂ (n : ℕ) [NeZero n] (hn : 2 ≤ n) (f : Link n → ℂ) (v : Place n) :
    ∑ e ∈ univ.filter (fun e => (towerNet n hn).dst e = v), f e =
      ∑ c : Fin 4 × Bool, f (c.1, c.2, v - step n c.2 c.1) := by
  refine Finset.sum_nbij' (fun e => (e.1, e.2.1)) (fun c => (c.1, c.2, v - step n c.2 c.1))
    ?_ ?_ ?_ ?_ ?_
  · intros; simp
  · intro c _; rw [Finset.mem_filter]; simp [towerNet]
  · intro e he
    obtain ⟨i, b, x⟩ := e
    have he' : x + step n b i = v := by simpa [towerNet] using (Finset.mem_filter.1 he).2
    simp [eq_sub_of_add_eq he']
  · intro c _; simp
  · intro e he
    obtain ⟨i, b, x⟩ := e
    have he' : x + step n b i = v := by simpa [towerNet] using (Finset.mem_filter.1 he).2
    simp [eq_sub_of_add_eq he']

lemma Kℂ_mulVec_cell (n : ℕ) [NeZero n] (hn : 2 ≤ n) (f : Link n → ℂ)
    (v : Place n) (c : Fin 4 × Bool) :
    (Kℂ n hn *ᵥ f) (c.1, c.2, v) =
      (1 / 4 : ℂ) * ∑ c' : Fin 4 × Bool, f ((towerNet n hn).rev (c'.1, c'.2, v)) -
        f ((towerNet n hn).rev (c.1, c.2, v)) := by
  have hsub : ∀ x : Link n,
      Kℂ n hn (c.1, c.2, v) x * f x =
        (1 / 4 : ℂ) * (if (towerNet n hn).dst x = v then f x else 0) -
          (if x = (towerNet n hn).rev (c.1, c.2, v) then f x else 0) := by
    intro x
    have hsrc : (towerNet n hn).src (c.1, c.2, v) = v := rfl
    simp only [Kℂ, K, Matrix.map_apply, Matrix.of_apply, hsrc]
    change (((1 / 4 : ℝ) * (if (towerNet n hn).dst x = v then (1 : ℝ) else 0) -
      (if x = (towerNet n hn).rev (c.1, c.2, v) then (1 : ℝ) else 0) : ℝ) : ℂ) * f x = _
    split_ifs <;> push_cast <;> ring
  have h1 : (Kℂ n hn *ᵥ f) (c.1, c.2, v) =
      (1 / 4 : ℂ) * (∑ x ∈ univ.filter (fun e => (towerNet n hn).dst e = v), f x) -
        f ((towerNet n hn).rev (c.1, c.2, v)) := by
    simp only [Matrix.mulVec, dotProduct]
    simp_rw [hsub, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_filter]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have h2 : ∑ x ∈ univ.filter (fun e => (towerNet n hn).dst e = v), f x =
      ∑ c' : Fin 4 × Bool, f ((towerNet n hn).rev (c'.1, c'.2, v)) := by
    rw [sum_inℂ n hn f v]
    refine Finset.sum_nbij' (fun c' => (c'.1, !c'.2)) (fun c' => (c'.1, !c'.2)) ?_ ?_ ?_ ?_ ?_
    · intro c' _; simp
    · intro c' _; simp
    · intro c' _; ext <;> simp
    · intro c' _; ext <;> simp
    · intro c' _
      simp [towerNet, step_not, sub_eq_add_neg]
  rw [h1, h2]

theorem Kℂ_Dstℂ (n : ℕ) [NeZero n] (hn : 2 ≤ n) (g : Place n → ℂ) :
    Kℂ n hn *ᵥ Dstℂ n g = Srcℂ n g := by
  funext ℓ
  obtain ⟨i, b, u⟩ := ℓ
  rw [Kℂ_mulVec_cell n hn (Dstℂ n g) u (i, b)]
  have hrev : ∀ c : Fin 4 × Bool,
      Dstℂ n g ((towerNet n hn).rev (c.1, c.2, u)) = g u / 8 := by
    intro c
    simp [Dstℂ, towerNet, step_not]
  rw [Finset.sum_congr rfl (fun c _ => hrev c), hrev (i, b)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool, nsmul_eq_mul, Srcℂ]
  ring

theorem Kℂ_Srcℂ (n : ℕ) [NeZero n] (hn : 2 ≤ n) (F : ℂ) (g : Place n → ℂ)
    (hg : ∀ v, ∑ i : Fin 4, (g (v + ei n i) + g (v - ei n i)) = 8 * F * g v) :
    Kℂ n hn *ᵥ Srcℂ n g = (2 * F) • Srcℂ n g - Dstℂ n g := by
  funext ℓ
  obtain ⟨i, b, u⟩ := ℓ
  rw [Kℂ_mulVec_cell n hn (Srcℂ n g) u (i, b)]
  have hrev : ∀ c : Fin 4 × Bool,
      Srcℂ n g ((towerNet n hn).rev (c.1, c.2, u)) = g (u + step n c.2 c.1) / 8 :=
    fun _ => rfl
  rw [Finset.sum_congr rfl (fun c _ => hrev c), ← Finset.sum_div, sum_step_addℂ, hg u, hrev (i, b)]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Srcℂ, Dstℂ]
  ring

/-- Neighbour sum of the complexified box wave `boxPlaneWave n m φ`. -/
theorem boxPlaneWave_eigen_sum (n : ℕ) [NeZero n] (hn : 2 ≤ n)
    (m : Fin 4 → ℤ) (φ : ℝ) (v : Place n) :
    ∑ i : Fin 4, (boxPlaneWave n m φ (v + ei n i) + boxPlaneWave n m φ (v - ei n i)) =
      (8 * FP (Pm n m) : ℂ) * boxPlaneWave n m φ v := by
  have hsub : ∀ i : Fin 4,
      boxPlaneWave n m φ (v - ei n i) =
        Complex.exp (-Complex.I * (Pm n m i : ℝ)) * boxPlaneWave n m φ v :=
    fun i => boxPlaneWave_ei_eigenvalue n hn m φ v i
  have hadd : ∀ i : Fin 4,
      boxPlaneWave n m φ (v + ei n i) =
        Complex.exp (Complex.I * (Pm n m i : ℝ)) * boxPlaneWave n m φ v := by
    intro i
    have h1 := boxPlaneWave_ei_eigenvalue n hn m φ (v + ei n i) i
    rw [add_sub_cancel_right] at h1
    have hmul := congrArg (fun z => Complex.exp (Complex.I * (Pm n m i : ℝ)) * z) h1
    rw [← mul_assoc, ← Complex.exp_add] at hmul
    have hexp0 : Complex.I * (Pm n m i : ℝ) + -Complex.I * (Pm n m i : ℝ) = 0 := by ring
    rw [hexp0, Complex.exp_zero, one_mul] at hmul
    exact hmul.symm
  have hterm : ∀ i : Fin 4,
      boxPlaneWave n m φ (v + ei n i) + boxPlaneWave n m φ (v - ei n i) =
        (2 * Real.cos (Pm n m i) : ℂ) * boxPlaneWave n m φ v := by
    intro i
    rw [hadd i, hsub i, ← add_mul]
    congr 1
    have hcos : Complex.exp (Complex.I * (Pm n m i : ℝ)) + Complex.exp (-Complex.I * (Pm n m i : ℝ)) =
        2 * Complex.cos (Pm n m i : ℂ) := by
      rw [Complex.cos, mul_comm Complex.I (Pm n m i : ℂ), mul_comm (-Complex.I) (Pm n m i : ℂ)]
      have hneg : -(Pm n m i : ℂ) * Complex.I = -((Pm n m i : ℂ) * Complex.I) := by ring
      rw [hneg]
      field_simp
    rw [hcos, Complex.ofReal_cos]
  simp_rw [hterm, ← Finset.sum_mul]
  congr 1
  unfold FP
  push_cast
  rw [← Finset.mul_sum]
  ring

/-- **Complex eigenmode identification:** for any box momentum `m`, phase `φ`, and `cos ω = FP (Pm n m)`,
the complex link modes `ψ_± := Dstℂ g - exp (± I * ω) • Srcℂ g` (`g = boxPlaneWave n m φ`) are exact
eigenvectors of `Kℂ n hn` with eigenvalues `exp (± I * ω)` (and non-zero whenever `sin ω ≠ 0`,
while when `sin ω = 0`, `Srcℂ g ≠ 0` is an eigenvector with eigenvalue `exp (I * ω)`).
Their complex Rayleigh expectation has real part `cos ω * ∑ ℓ, normSq (ψ_+ ℓ)`. -/
theorem Kℂ_boxPlaneWave_eigenvector (n : ℕ) [NeZero n] (hn : 2 ≤ n)
    (m : Fin 4 → ℤ) (φ ω : ℝ) (hω : Real.cos ω = FP (Pm n m)) :
    let g := boxPlaneWave n m φ
    let ψ_plus := Dstℂ n g - Complex.exp (Complex.I * ω) • Srcℂ n g
    let ψ_minus := Dstℂ n g - Complex.exp (-Complex.I * ω) • Srcℂ n g
    (Kℂ n hn *ᵥ ψ_plus = Complex.exp (Complex.I * ω) • ψ_plus) ∧
    (Kℂ n hn *ᵥ ψ_minus = Complex.exp (-Complex.I * ω) • ψ_minus) ∧
    (Real.sin ω ≠ 0 → ψ_plus ≠ 0 ∧ ψ_minus ≠ 0) ∧
    (Real.sin ω = 0 → Srcℂ n g ≠ 0 ∧ Kℂ n hn *ᵥ Srcℂ n g = Complex.exp (Complex.I * ω) • Srcℂ n g) ∧
    (∑ ℓ : Link n, star (ψ_plus ℓ) * (Kℂ n hn *ᵥ ψ_plus) ℓ).re =
      Real.cos ω * ∑ ℓ : Link n, Complex.normSq (ψ_plus ℓ) := by
  intro g ψ_plus ψ_minus
  have hg : ∀ v, ∑ i : Fin 4, (g (v + ei n i) + g (v - ei n i)) =
      8 * (Real.cos ω : ℂ) * g v := by
    intro v
    rw [boxPlaneWave_eigen_sum n hn m φ v, ← hω]
  have hsum_exp : Complex.exp (Complex.I * ω) + Complex.exp (-Complex.I * ω) = 2 * (Real.cos ω : ℂ) := by
    rw [Complex.ofReal_cos, Complex.cos]
    have h1 : (ω : ℂ) * Complex.I = Complex.I * ω := mul_comm _ _
    have h2 : -(ω : ℂ) * Complex.I = -Complex.I * ω := by ring
    rw [h1, h2]
    field_simp
  have hprod_exp : Complex.exp (Complex.I * ω) * Complex.exp (-Complex.I * ω) = 1 := by
    rw [← Complex.exp_add]
    simp
  have hK_plus : Kℂ n hn *ᵥ ψ_plus = Complex.exp (Complex.I * ω) • ψ_plus := by
    dsimp only [ψ_plus]
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Kℂ_Dstℂ, Kℂ_Srcℂ n hn (Real.cos ω) g hg]
    funext ℓ
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have h2F : (2 * (Real.cos ω : ℂ)) * Complex.exp (Complex.I * ω) =
        1 + Complex.exp (Complex.I * ω) * Complex.exp (Complex.I * ω) := by
      rw [← hsum_exp]
      linear_combination hprod_exp
    linear_combination -Srcℂ n g ℓ * h2F
  have hK_minus : Kℂ n hn *ᵥ ψ_minus = Complex.exp (-Complex.I * ω) • ψ_minus := by
    dsimp only [ψ_minus]
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Kℂ_Dstℂ, Kℂ_Srcℂ n hn (Real.cos ω) g hg]
    funext ℓ
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have h2F : (2 * (Real.cos ω : ℂ)) * Complex.exp (-Complex.I * ω) =
        1 + Complex.exp (-Complex.I * ω) * Complex.exp (-Complex.I * ω) := by
      rw [← hsum_exp]
      linear_combination hprod_exp
    linear_combination -Srcℂ n g ℓ * h2F
  refine ⟨hK_plus, hK_minus, ?_, ?_, ?_⟩
  · intro hsin
    have h_ne : ∀ s : ℝ, Real.sin s ≠ 0 →
        ∀ (f : Link n → ℂ),
          f = Dstℂ n g - Complex.exp (Complex.I * (s : ℂ)) • Srcℂ n g → f ≠ 0 := by
      intro s hs f hf hzero
      have h0 : g 0 ≠ 0 := by
        simp [g, boxPlaneWave, Complex.exp_ne_zero]
      have h0t : (Dstℂ n g (0, true, 0) + Dstℂ n g (0, false, 0)) / (g 0) =
          (Real.cos (Pm n m 0) : ℂ) / 4 := by
        have h1 : boxPlaneWave n m φ (0 + ei n 0) =
            Complex.exp (Complex.I * (Pm n m 0 : ℝ)) * g 0 := by
          have hsub := boxPlaneWave_ei_eigenvalue n hn m φ (0 + ei n 0) 0
          rw [add_sub_cancel_right] at hsub
          have hmul := congrArg (fun z => Complex.exp (Complex.I * (Pm n m 0 : ℝ)) * z) hsub
          rw [← mul_assoc, ← Complex.exp_add] at hmul
          have hexp0 : Complex.I * (Pm n m 0 : ℝ) + -Complex.I * (Pm n m 0 : ℝ) = 0 := by ring
          rw [hexp0, Complex.exp_zero, one_mul] at hmul
          exact hmul.symm
        have h2 : boxPlaneWave n m φ (0 - ei n 0) =
            Complex.exp (-Complex.I * (Pm n m 0 : ℝ)) * g 0 :=
          boxPlaneWave_ei_eigenvalue n hn m φ 0 0
        simp only [Dstℂ, step, ↓reduceIte, Bool.false_eq_true, zero_add]
        have h1' : g (ei n 0) = Complex.exp (Complex.I * (Pm n m 0 : ℝ)) * g 0 := by
          simpa using h1
        have h2' : g (-ei n 0) = Complex.exp (-Complex.I * (Pm n m 0 : ℝ)) * g 0 := by
          simpa using h2
        rw [h1', h2']
        have hcos0 : Complex.exp (Complex.I * (Pm n m 0 : ℝ)) +
            Complex.exp (-Complex.I * (Pm n m 0 : ℝ)) = 2 * (Real.cos (Pm n m 0) : ℂ) := by
          rw [Complex.ofReal_cos, Complex.cos]
          have a1 : (Pm n m 0 : ℂ) * Complex.I = Complex.I * (Pm n m 0 : ℝ) := mul_comm _ _
          have a2 : -(Pm n m 0 : ℂ) * Complex.I = -Complex.I * (Pm n m 0 : ℝ) := by ring
          rw [a1, a2]
          field_simp
        have hdiv0 : (Complex.exp (Complex.I * (Pm n m 0 : ℝ)) * g 0 / 8 +
            Complex.exp (-Complex.I * (Pm n m 0 : ℝ)) * g 0 / 8) / g 0 =
            (Complex.exp (Complex.I * (Pm n m 0 : ℝ)) +
              Complex.exp (-Complex.I * (Pm n m 0 : ℝ))) / 8 := by
          field_simp [h0]
        rw [hdiv0, hcos0]
        ring
      have hf1 : f (0, true, 0) = 0 := by rw [hzero]; rfl
      have hf2 : f (0, false, 0) = 0 := by rw [hzero]; rfl
      rw [hf] at hf1 hf2
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Srcℂ] at hf1 hf2
      have hsumf : Dstℂ n g (0, true, 0) + Dstℂ n g (0, false, 0) =
          2 * Complex.exp (Complex.I * (s : ℂ)) * (g 0 / 8) := by
        linear_combination hf1 + hf2
      have hdiv := congrArg (fun z => z / g 0) hsumf
      rw [h0t] at hdiv
      have hdiv2 : (Real.cos (Pm n m 0) : ℂ) / 4 = Complex.exp (Complex.I * (s : ℂ)) / 4 := by
        rw [hdiv]
        field_simp [h0]
        ring
      have him := congrArg Complex.im hdiv2
      have himL : ((Real.cos (Pm n m 0) : ℂ) / 4).im = 0 := by
        rw [show (Real.cos (Pm n m 0) : ℂ) / 4 = ((Real.cos (Pm n m 0) / 4 : ℝ) : ℂ) by push_cast; ring]
        exact Complex.ofReal_im _
      have himR : (Complex.exp (Complex.I * (s : ℂ)) / 4).im = Real.sin s / 4 := by
        rw [mul_comm Complex.I (s : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        simp only [Complex.div_ofNat_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add]
      rw [himL, himR] at him
      exact hs (by linarith)
    have hsin_neg : Real.sin (-ω) ≠ 0 := by rw [Real.sin_neg]; exact neg_ne_zero.mpr hsin
    refine ⟨h_ne ω hsin ψ_plus rfl, h_ne (-ω) hsin_neg ψ_minus ?_⟩
    dsimp [ψ_minus]
    rw [show (-Complex.I * (ω : ℂ) : ℂ) = Complex.I * ((-ω : ℝ) : ℂ) by push_cast; ring]
  · intro hsin
    have hnz : Srcℂ n g ≠ 0 := by
      intro hzero
      have h0 : Srcℂ n g (0, true, 0) = 0 := by rw [hzero]; rfl
      simp [Srcℂ, g, boxPlaneWave, Complex.exp_ne_zero] at h0
    have hcos_sq : Real.cos ω ^ 2 = 1 := by
      have := Real.sin_sq_add_cos_sq ω
      rw [hsin] at this
      linarith
    have hexp_eq : Complex.exp (Complex.I * ω) = (Real.cos ω : ℂ) := by
      rw [mul_comm Complex.I (ω : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hsin]
      simp
    have hDS : ∀ (l : Link n), Dstℂ n g l = (Real.cos ω : ℂ) * Srcℂ n g l := by
      intro l
      obtain ⟨i, b, x⟩ := l
      have hP : (g (x + step n b i) : ℂ) = (Real.cos ω : ℂ) * g x := by
        have hFpm : FP (Pm n m) = 1 ∨ FP (Pm n m) = -1 := by
          have : FP (Pm n m) ^ 2 = 1 := by rw [← hω]; exact hcos_sq
          exact sq_eq_one_iff.mp this
        have hcos_i : Real.cos (Pm n m i) = Real.cos ω := by
          have hle : ∀ j : Fin 4, Real.cos (Pm n m j) ≤ 1 := fun j => Real.cos_le_one _
          have hge : ∀ j : Fin 4, -1 ≤ Real.cos (Pm n m j) := fun j => Real.neg_one_le_cos _
          have hsum : Real.cos (Pm n m 0) + Real.cos (Pm n m 1) +
              Real.cos (Pm n m 2) + Real.cos (Pm n m 3) = 4 * Real.cos ω := by
            have := hω
            unfold FP at this
            rw [Fin.sum_univ_four] at this
            linarith
          rcases hFpm with hF1 | hFm1
          · have hcos1 : Real.cos ω = 1 := hω.trans hF1
            rw [hcos1] at hsum ⊢
            have hc0 : Real.cos (Pm n m 0) = 1 := by linarith [hle 0, hle 1, hle 2, hle 3]
            have hc1 : Real.cos (Pm n m 1) = 1 := by linarith [hle 0, hle 1, hle 2, hle 3]
            have hc2 : Real.cos (Pm n m 2) = 1 := by linarith [hle 0, hle 1, hle 2, hle 3]
            have hc3 : Real.cos (Pm n m 3) = 1 := by linarith [hle 0, hle 1, hle 2, hle 3]
            fin_cases i
            · exact hc0
            · exact hc1
            · exact hc2
            · exact hc3
          · have hcosm1 : Real.cos ω = -1 := hω.trans hFm1
            rw [hcosm1] at hsum ⊢
            have hc0 : Real.cos (Pm n m 0) = -1 := by linarith [hge 0, hge 1, hge 2, hge 3]
            have hc1 : Real.cos (Pm n m 1) = -1 := by linarith [hge 0, hge 1, hge 2, hge 3]
            have hc2 : Real.cos (Pm n m 2) = -1 := by linarith [hge 0, hge 1, hge 2, hge 3]
            have hc3 : Real.cos (Pm n m 3) = -1 := by linarith [hge 0, hge 1, hge 2, hge 3]
            fin_cases i
            · exact hc0
            · exact hc1
            · exact hc2
            · exact hc3
        have hsin_i : Real.sin (Pm n m i) = 0 := by
          have := Real.sin_sq_add_cos_sq (Pm n m i)
          rw [hcos_i, hcos_sq] at this
          exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
        have hexp_i : Complex.exp (Complex.I * (Pm n m i : ℝ)) = (Real.cos ω : ℂ) := by
          rw [mul_comm Complex.I _, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
            hsin_i, hcos_i]
          simp
        have hexp_neg_i : Complex.exp (-Complex.I * (Pm n m i : ℝ)) = (Real.cos ω : ℂ) := by
          rw [show (-Complex.I * (Pm n m i : ℝ) : ℂ) = (-Pm n m i : ℝ) * Complex.I by push_cast; ring]
          rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
            Real.sin_neg, hsin_i, neg_zero, Real.cos_neg, hcos_i]
          simp
        cases b
        · simp only [step, ↓reduceIte, Bool.false_eq_true, ← sub_eq_add_neg]
          change boxPlaneWave n m φ (x - ei n i) = (Real.cos ω : ℂ) * boxPlaneWave n m φ x
          rw [boxPlaneWave_ei_eigenvalue n hn m φ x i, hexp_neg_i]
        · simp only [step, ↓reduceIte]
          have hsub := boxPlaneWave_ei_eigenvalue n hn m φ (x + ei n i) i
          rw [add_sub_cancel_right] at hsub
          have hmul := congrArg (fun z => Complex.exp (Complex.I * (Pm n m i : ℝ)) * z) hsub
          rw [← mul_assoc, ← Complex.exp_add] at hmul
          have hexp0 : Complex.I * (Pm n m i : ℝ) + -Complex.I * (Pm n m i : ℝ) = 0 := by ring
          rw [hexp0, Complex.exp_zero, one_mul, hexp_i] at hmul
          exact hmul.symm
      simp only [Dstℂ, Srcℂ, hP]
      ring
    refine ⟨hnz, ?_⟩
    rw [Kℂ_Srcℂ n hn (Real.cos ω) g hg, hexp_eq]
    funext l
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hDS l]
    ring
  · have hsum : (∑ ℓ : Link n, star (ψ_plus ℓ) * (Kℂ n hn *ᵥ ψ_plus) ℓ) =
        Complex.exp (Complex.I * ω) * ∑ ℓ : Link n, (Complex.normSq (ψ_plus ℓ) : ℂ) := by
      rw [hK_plus]
      have hterm : ∀ ℓ : Link n, star (ψ_plus ℓ) * (Complex.exp (Complex.I * ω) • ψ_plus) ℓ =
          Complex.exp (Complex.I * ω) * (Complex.normSq (ψ_plus ℓ) : ℂ) := by
        intro ℓ
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [← mul_assoc, mul_comm (star (ψ_plus ℓ)) (Complex.exp (Complex.I * ω)), mul_assoc]
        congr 1
        rw [Complex.normSq_eq_conj_mul_self]
        rfl
      simp_rw [hterm, ← Finset.mul_sum]
    rw [hsum]
    have hreal : (∑ ℓ : Link n, (Complex.normSq (ψ_plus ℓ) : ℂ)) =
        ((∑ ℓ : Link n, Complex.normSq (ψ_plus ℓ) : ℝ) : ℂ) := by push_cast; rfl
    rw [hreal, mul_comm Complex.I (ω : ℂ), Complex.exp_mul_I]
    simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]

/-! ### 4. Frozen-band sharpness witness (`p f = 0` yet `<f, W f> = |f|² ≠ cos ω |f|²`) -/

/-- Antisymmetric dipole on a link `a` and its reverse `rev a`: `(towerNet n hn).p` sees
`[dst a = v] - [src a = v]`, and `turn` negates it. -/
def edgeDipole (n : ℕ) [NeZero n] (hn : 2 ≤ n) (a : Link n) (ℓ : Link n) : ℝ :=
  (if ℓ = a then 1 else 0) - (if ℓ = (towerNet n hn).rev a then 1 else 0)

lemma edgeDipole_turn (n : ℕ) [NeZero n] (hn : 2 ≤ n) (a ℓ : Link n) :
    edgeDipole n hn a ((towerNet n hn).rev ℓ) = - edgeDipole n hn a ℓ := by
  have h1 : (towerNet n hn).rev ℓ = a ↔ ℓ = (towerNet n hn).rev a := by
    constructor
    · intro h; rw [← h, (towerNet n hn).rev_rev]
    · intro h; rw [h, (towerNet n hn).rev_rev]
  have h2 : (towerNet n hn).rev ℓ = (towerNet n hn).rev a ↔ ℓ = a := by
    constructor
    · intro h
      have := congrArg (towerNet n hn).rev h
      simpa [(towerNet n hn).rev_rev] using this
    · intro h; rw [h]
  unfold edgeDipole
  rw [if_congr h1 rfl rfl, if_congr h2 rfl rfl]
  ring

lemma edgeDipole_p (n : ℕ) [NeZero n] (hn : 2 ≤ n) (a : Link n) (v : Place n) :
    (towerNet n hn).p (edgeDipole n hn a) v =
      (if (towerNet n hn).dst a = v then (1 : ℝ) else 0) -
        (if (towerNet n hn).src a = v then 1 else 0) := by
  unfold Net.p edgeDipole
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, (towerNet n hn).dst_rev]

/-- Explicit closed 4-plaquette loop in directions `(0, 1)` on `Link n → ℝ`, for any `n ≥ 2`. -/
def frozenLoop (n : ℕ) [NeZero n] (hn : 2 ≤ n) : Link n → ℝ :=
  edgeDipole n hn (0, true, 0) +
  edgeDipole n hn (1, true, ei n 0) +
  edgeDipole n hn (0, false, ei n 0 + ei n 1) +
  edgeDipole n hn (1, false, ei n 1)

theorem frozenLoop_nonzero (n : ℕ) [NeZero n] (hn : 2 ≤ n) :
    frozenLoop n hn (0, true, 0) = 1 := by
  have he1 : ei n 1 ≠ 0 := by simpa [step] using step_ne n hn true 1
  have hr1 : (0, true, (0 : Place n)) ≠ (towerNet n hn).rev (0, true, 0) := by
    intro h
    have hb := congrArg (fun l : Link n => l.2.1) h
    simp [towerNet] at hb
  have hr3 : (0, true, (0 : Place n)) ≠ (towerNet n hn).rev (1, true, ei n 0) := by
    intro h
    have hf := congrArg (fun l : Link n => l.1) h
    simp [towerNet] at hf
  have hr5 : (0, true, (0 : Place n)) ≠ (towerNet n hn).rev (0, false, ei n 0 + ei n 1) := by
    intro h
    have hx := congrArg (fun l : Link n => l.2.2) h
    simp [towerNet, step] at hx
    exact he1 hx.symm
  have hr7 : (0, true, (0 : Place n)) ≠ (towerNet n hn).rev (1, false, ei n 1) := by
    intro h
    have hf := congrArg (fun l : Link n => l.1) h
    simp [towerNet] at hf
  unfold frozenLoop edgeDipole
  simp [hr1, hr3, hr5, hr7]

theorem frozenLoop_p_zero (n : ℕ) [NeZero n] (hn : 2 ≤ n) (v : Place n) :
    (towerNet n hn).p (frozenLoop n hn) v = 0 := by
  have hp_add : ∀ a b : Link n → ℝ,
      (towerNet n hn).p (a + b) v = (towerNet n hn).p a v + (towerNet n hn).p b v := by
    intro a b; simp [Net.p, Finset.sum_add_distrib]
  unfold frozenLoop
  rw [hp_add, hp_add, hp_add, edgeDipole_p, edgeDipole_p, edgeDipole_p, edgeDipole_p]
  have hd1 : (towerNet n hn).dst (0, true, (0 : Place n)) = ei n 0 := by
    simp [towerNet, step]
  have hs1 : (towerNet n hn).src (0, true, (0 : Place n)) = 0 := rfl
  have hd2 : (towerNet n hn).dst (1, true, ei n 0) = ei n 0 + ei n 1 := by
    simp [towerNet, step]
  have hs2 : (towerNet n hn).src (1, true, ei n 0) = ei n 0 := rfl
  have hd3 : (towerNet n hn).dst (0, false, ei n 0 + ei n 1) = ei n 1 := by
    simp [towerNet, step]
  have hs3 : (towerNet n hn).src (0, false, ei n 0 + ei n 1) = ei n 0 + ei n 1 := rfl
  have hd4 : (towerNet n hn).dst (1, false, ei n 1) = 0 := by
    simp [towerNet, step]
  have hs4 : (towerNet n hn).src (1, false, ei n 1) = ei n 1 := rfl
  rw [hd1, hs1, hd2, hs2, hd3, hs3, hd4, hs4]
  ring

theorem frozenLoop_fixed (n : ℕ) [NeZero n] (hn : 2 ≤ n) :
    scatter (towerNet n hn) 8 (frozenLoop n hn) = frozenLoop n hn := by
  funext ℓ
  unfold scatter
  rw [frozenLoop_p_zero n hn ((towerNet n hn).src ℓ)]
  have hrev : frozenLoop n hn ((towerNet n hn).rev ℓ) = - frozenLoop n hn ℓ := by
    unfold frozenLoop
    simp only [Pi.add_apply, edgeDipole_turn]
    ring
  rw [hrev]
  ring

theorem frozenLoop_energy (n : ℕ) [NeZero n] (hn : 2 ≤ n) (t : ℕ) :
    let W := scatter (towerNet n hn) 8
    0 < ∑ ℓ : Link n, (frozenLoop n hn ℓ) ^ 2 ∧
    ∑ ℓ : Link n, (W^[t] (frozenLoop n hn)) ℓ * W (W^[t] (frozenLoop n hn)) ℓ =
      1 * ∑ ℓ : Link n, (frozenLoop n hn ℓ) ^ 2 := by
  intro W
  have hpos : 0 < ∑ ℓ : Link n, (frozenLoop n hn ℓ) ^ 2 := by
    have h1 : (frozenLoop n hn (0, true, 0)) ^ 2 ≤ ∑ ℓ : Link n, (frozenLoop n hn ℓ) ^ 2 :=
      Finset.single_le_sum (fun ℓ _ => sq_nonneg _) (Finset.mem_univ _)
    rw [frozenLoop_nonzero n hn] at h1
    linarith
  have he : ∑ ℓ : Link n, (W^[t] (frozenLoop n hn)) ℓ * W (W^[t] (frozenLoop n hn)) ℓ =
      1 * ∑ ℓ : Link n, (frozenLoop n hn ℓ) ^ 2 := by
    rw [tick_energy_conserved n hn (frozenLoop n hn) t, frozenLoop_fixed n hn]
    simp [sq]
  exact ⟨hpos, he⟩

/-! ### 5. Collecting theorem -/

/-- **Collecting theorem (`CRY-093` Noether energy on the tower's tick):**
For `W := scatter (towerNet n hn) 8` (`n ≥ 2`), any `f : Link n → ℝ`, `t : ℕ`, any box momentum
`m : Fin 4 → ℤ`, phase `φ`, amplitudes `x, y, A, α`, and eigenphase `ω` with
`Real.cos ω = FP (Pm n m)`:
1. **Conserved tick energy for every state:**
   `∑ ℓ, (W^[t] f) ℓ * W (W^[t] f) ℓ = ∑ ℓ, f ℓ * W f ℓ`
   (and equivalently via `symTick`, via kernel powers `K n hn ^ t`, bounded by `|f|²`).
2. **Exact plane-wave identification on `span(Dst, Src)`:**
   for `f_pw := boxWaveState n m φ x y`,
   `∑ ℓ, (W^[t] f_pw) ℓ * W (W^[t] f_pw) ℓ = Real.cos ω * ∑ ℓ, (f_pw ℓ) ^ 2`
   and `symTick n hn (W^[t] f_pw) = Real.cos ω • (W^[t] f_pw)`, with non-zero witness `x = 1, y = 0, φ = 0`.
3. **Full-time `PlaneWaveStates` realization:**
   there exist `x₀, y₀` with place amounts `(A * cos (ω * t + α)) * boxWave n m φ v` for all `t`
   and conserved energy `cos ω * |f₀|²`.
4. **Complex eigenphase of `Kℂ`:**
   `ψ_+ := Dstℂ n (boxPlaneWave n m φ) - exp (I * ω) • Srcℂ n (boxPlaneWave n m φ)` and
   `ψ_- := Dstℂ n (boxPlaneWave n m φ) - exp (-I * ω) • Srcℂ n (boxPlaneWave n m φ)` are exact
   eigenvectors of `Kℂ n hn` with eigenvalues `exp (± I * ω)` (non-zero if `sin ω ≠ 0`; otherwise
   `Srcℂ ≠ 0` has eigenvalue `exp (I * ω)`), and `(∑ ℓ, star (ψ_+ ℓ) * (Kℂ *ᵥ ψ_+) ℓ).re = cos ω * ∑ ℓ, normSq (ψ_+ ℓ)`.
5. **Frozen-band sharpness witness:**
   `frozenLoop n hn` is non-zero, has zero place amount `(towerNet n hn).p (frozenLoop n hn) v = 0`
   at every place, is fixed by `W`, and has conserved energy `1 * |frozenLoop|²`. -/
theorem energy_is_kept (n : ℕ) [NeZero n] (hn : 2 ≤ n)
    (m : Fin 4 → ℤ) (φ x y A α ω : ℝ) (hω : Real.cos ω = FP (Pm n m))
    (f : Link n → ℝ) (t : ℕ) :
    let W := scatter (towerNet n hn) 8
    (∑ ℓ : Link n, (W^[t] f) ℓ * W (W^[t] f) ℓ = ∑ ℓ : Link n, f ℓ * W f ℓ) ∧
    (∑ ℓ : Link n, (W^[t] f) ℓ * symTick n hn (W^[t] f) ℓ = ∑ ℓ : Link n, f ℓ * W f ℓ) ∧
    (∑ ℓ : Link n, ((K n hn ^ t) *ᵥ f) ℓ * (K n hn *ᵥ ((K n hn ^ t) *ᵥ f)) ℓ =
      ∑ ℓ : Link n, f ℓ * (K n hn *ᵥ f) ℓ) ∧
    (|∑ ℓ : Link n, f ℓ * W f ℓ| ≤ ∑ ℓ : Link n, (f ℓ) ^ 2) ∧
    (∑ ℓ : Link n, (W^[t] (boxWaveState n m φ x y)) ℓ *
        W (W^[t] (boxWaveState n m φ x y)) ℓ =
      Real.cos ω * ∑ ℓ : Link n, (boxWaveState n m φ x y ℓ) ^ 2) ∧
    (symTick n hn (W^[t] (boxWaveState n m φ x y)) =
      Real.cos ω • (W^[t] (boxWaveState n m φ x y))) ∧
    (0 < ∑ ℓ : Link n, (boxWaveState n m 0 1 0 ℓ) ^ 2) ∧
    (∃ x₀ y₀ : ℝ,
      (∀ t' : ℕ, ∀ v : Place n,
        (towerNet n hn).p (W^[t'] (boxWaveState n m φ x₀ y₀)) v =
          (A * Real.cos (ω * t' + α)) * boxWave n m φ v) ∧
      (∀ t' : ℕ,
        ∑ ℓ : Link n, (W^[t'] (boxWaveState n m φ x₀ y₀)) ℓ *
            W (W^[t'] (boxWaveState n m φ x₀ y₀)) ℓ =
          Real.cos ω * ∑ ℓ : Link n, (boxWaveState n m φ x₀ y₀ ℓ) ^ 2)) ∧
    (let g := boxPlaneWave n m φ
     let ψ_plus := Dstℂ n g - Complex.exp (Complex.I * ω) • Srcℂ n g
     let ψ_minus := Dstℂ n g - Complex.exp (-Complex.I * ω) • Srcℂ n g
     Kℂ n hn *ᵥ ψ_plus = Complex.exp (Complex.I * ω) • ψ_plus ∧
     Kℂ n hn *ᵥ ψ_minus = Complex.exp (-Complex.I * ω) • ψ_minus ∧
     (Real.sin ω ≠ 0 → ψ_plus ≠ 0 ∧ ψ_minus ≠ 0) ∧
     (Real.sin ω = 0 → Srcℂ n g ≠ 0 ∧ Kℂ n hn *ᵥ Srcℂ n g = Complex.exp (Complex.I * ω) • Srcℂ n g) ∧
     (∑ ℓ : Link n, star (ψ_plus ℓ) * (Kℂ n hn *ᵥ ψ_plus) ℓ).re =
       Real.cos ω * ∑ ℓ : Link n, Complex.normSq (ψ_plus ℓ)) ∧
    (0 < ∑ ℓ : Link n, (frozenLoop n hn ℓ) ^ 2 ∧
     (∀ v : Place n, (towerNet n hn).p (frozenLoop n hn) v = 0) ∧
     W (frozenLoop n hn) = frozenLoop n hn ∧
     ∑ ℓ : Link n, (W^[t] (frozenLoop n hn)) ℓ * W (W^[t] (frozenLoop n hn)) ℓ =
       1 * ∑ ℓ : Link n, (frozenLoop n hn ℓ) ^ 2) := by
  refine ⟨tick_energy_conserved n hn f t, tick_energy_sym_conserved n hn f t,
    tick_energy_kernel_conserved n hn f t, tick_energy_bound n hn f,
    (boxWaveState_energy_conserved n hn m φ x y ω hω t).1,
    (boxWaveState_energy_conserved n hn m φ x y ω hω t).2,
    boxWaveState_Dst_normSq_pos n m,
    exists_boxWaveState_energy n hn m φ A α ω hω,
    Kℂ_boxPlaneWave_eigenvector n hn m φ ω hω,
    (frozenLoop_energy n hn t).1,
    frozenLoop_p_zero n hn,
    frozenLoop_fixed n hn,
    (frozenLoop_energy n hn t).2⟩

end

end Physics.SpaceTime.NoetherEnergyOnTheTick

#print axioms Physics.SpaceTime.NoetherEnergyOnTheTick.energy_is_kept
