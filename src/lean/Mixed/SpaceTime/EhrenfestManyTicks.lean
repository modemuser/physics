import Mathlib
import Mixed.Gravity.EhrenfestWithField
import Mixed.Gravity.CowOnTheTowerPair

/-!
# Iterated Ehrenfest force law over many ticks

**Records:** CRY-801
**Shows:**
- **Exact `ℓ²` norm conservation (`norm rot`, `norm Sq field Step`, `norm Sq full Tick iterate`):** Both `rot K a` (from `EhrenfestWithField.inner_rot_rot`) and `F` (from `hiso`) preserve the `ℓ²` norm, so `norm Sq ((full Tick K F θ)^[t] ψ) = norm Sq ψ` and `norm Sq (F ((full Tick K F θ)^[s] ψ)) = norm Sq ψ` for every.
- **Multi-tick general phase-gradient bound (`sin_p_first_order_many_ticks`):** If `|θ (x + 1) - θ x| ≤ δ ≤ 1` for all `x : ZMod n`, then `|sin P K ((full Tick K F θ)^[t] ψ) - sin P K ψ + ∑ s ∈ Finset.range t, ∑ x, (θ (x + 1) - θ x) * bond Re (F ((full Tick K F θ)^[s] ψ)) x| ≤ (t : ℝ) * (3 / 4 * δ ^ 2 * norm Sq ψ)`.
- **Multi-tick Ehrenfest force with the model's clock (`ehrenfest_many_ticks_exact_clock`, `ehrenfest_many_ticks_small`, `ehrenfest_many_ticks`):** With `clockTick K F μ Φ := fullTick K F (fun x => μ * N (Φ x))`, `ψ_s := (clockTick K F μ Φ)^[s] ψ`, and `a_x^(s) := bondRe (F ψ_s) x`, for `0 ≤ μ`, `0 ≤ Φ x ≤ ε`, `|N (Φ (x.
- `norm Sq ψ t = norm Sq ψ`,
- `|sin P K ψ t - sin P K ψ - ∑ s ∈ Finset.range t, μ * ∑ x, a x^(s) * (Φ (x + 1) - Φ x)| ≤ (t : ℝ) * (3 / 4 * (μ * M) ^ 2 * norm Sq ψ + μ * ε ^ 2 * norm Sq ψ)`, i.e., `Δ⟨sin p⟩` equals the sum over ticks of `μ ∑_x a_x^(s) (Φ(x+1) - Φ(x))` up to `t` times the one-tick remainder from.
**Does not show:**
- Instantiating `F` by the model's spatial 4D box walk `scatter (chain Net n hn) 8` (missing bridge: embedding/pairing `Link n → ℝ` into 1D `ZMod n → EuclideanSpace ℝ DP.P16` with a `Kp`-commuting spatial shift step; `RealMeeting.pairK_inverts` gives `Kp * U = Uᵀ * Kp` rather than `[Kp, U] = 0` at nonzero momentum).
- Continuum limit `Δt → 0`, `⟨cos p⟩ → 1`, or a time-uniform remainder (the error grows as `O(t)`).
- That `fieldStep` acts by `R(μ N(Φ x))` (inherited put-in from `EhrenfestWithField`).
- `hK : K * K = -1`, `hskew : ∀ v w : E, inner ℝ (K v) w = - inner ℝ v (K w)`.
**Rests on:** BodyMeetingAtClockRate
-/

namespace Mixed.SpaceTime.EhrenfestManyTicks

open scoped BigOperators
open Physics.Gravity.TwoRulesGiveSchwarzschild (N)
open Physics.Masses.ThreeFamiliesOneClock (rot)
open Physics.SpaceTime.DiracOnThePair (P16 Kp U0)
open Mixed.Gravity.EhrenfestWithField
open Mixed.Gravity.CowOnTheTowerPair

set_option linter.unusedSectionVars false

noncomputable section

section Core

variable {n : ℕ} [NeZero n]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- One full tick of Ehrenfest dynamics: free step `F` followed by `fieldStep K θ`,
matching `EhrenfestWithField.full_tick_change`. -/
def fullTick (K : Module.End ℝ E) (F : (ZMod n → E) → (ZMod n → E))
    (θ : ZMod n → ℝ) (ψ : ZMod n → E) : ZMod n → E :=
  fieldStep K θ (F ψ)

/-- One full tick with the tower's clock rate `θ x = μ * N (Φ x)`. -/
def clockTick (K : Module.End ℝ E) (F : (ZMod n → E) → (ZMod n → E))
    (μ : ℝ) (Φ : ZMod n → ℝ) (ψ : ZMod n → E) : ZMod n → E :=
  fullTick K F (fun x => μ * N (Φ x)) ψ

/-- Alternative tick order: `fieldStep K θ` followed by the free step `F`. -/
def fullTickFieldFirst (K : Module.End ℝ E) (F : (ZMod n → E) → (ZMod n → E))
    (θ : ZMod n → ℝ) (ψ : ZMod n → E) : ZMod n → E :=
  F (fieldStep K θ ψ)

/-! ### 1. Exact `ℓ²` norm conservation across ticks -/

section NormConservation

variable (K : Module.End ℝ E) (hK : K * K = -1)
  (hskew : ∀ v w : E, inner ℝ (K v) w = - inner ℝ v (K w))

include hK hskew in
/-- Every rotation `rot K a` is an isometry on `E`. -/
theorem norm_rot (a : ℝ) (v : E) : ‖rot K a v‖ = ‖v‖ := by
  have hsq : ‖rot K a v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      inner_rot_rot K hK hskew a a v v]
    simp
  have h1 : 0 ≤ ‖rot K a v‖ := norm_nonneg _
  have h2 : 0 ≤ ‖v‖ := norm_nonneg _
  nlinarith

include hK hskew in
/-- `fieldStep K θ` preserves `normSq`. -/
theorem normSq_fieldStep (θ : ZMod n → ℝ) (ψ : ZMod n → E) :
    normSq (fieldStep K θ ψ) = normSq ψ := by
  unfold normSq fieldStep
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [norm_rot K hK hskew]

/-- An `ℓ²`-isometric free step `F` preserves `normSq`. -/
theorem normSq_free (F : (ZMod n → E) → (ZMod n → E))
    (hiso : ∀ ψ φ, ∑ x, inner ℝ (F ψ x) (F φ x) = ∑ x, inner ℝ (ψ x) (φ x))
    (ψ : ZMod n → E) :
    normSq (F ψ) = normSq ψ := by
  unfold normSq
  simp_rw [← real_inner_self_eq_norm_sq]
  exact hiso ψ ψ

include hK hskew in
/-- One full tick preserves `normSq`. -/
theorem normSq_fullTick (F : (ZMod n → E) → (ZMod n → E))
    (hiso : ∀ ψ φ, ∑ x, inner ℝ (F ψ x) (F φ x) = ∑ x, inner ℝ (ψ x) (φ x))
    (θ : ZMod n → ℝ) (ψ : ZMod n → E) :
    normSq (fullTick K F θ ψ) = normSq ψ := by
  unfold fullTick
  rw [normSq_fieldStep K hK hskew, normSq_free F hiso]

include hK hskew in
/-- `t` full ticks preserve `normSq`. -/
theorem normSq_fullTick_iterate (F : (ZMod n → E) → (ZMod n → E))
    (hiso : ∀ ψ φ, ∑ x, inner ℝ (F ψ x) (F φ x) = ∑ x, inner ℝ (ψ x) (φ x))
    (θ : ZMod n → ℝ) (ψ : ZMod n → E) (t : ℕ) :
    normSq ((fullTick K F θ)^[t] ψ) = normSq ψ := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', normSq_fullTick K hK hskew F hiso, ih]

include hK hskew in
/-- `normSq (F ((fullTick K F θ)^[s] ψ)) = normSq ψ` for every tick `s`. -/
theorem normSq_free_fullTick_iterate (F : (ZMod n → E) → (ZMod n → E))
    (hiso : ∀ ψ φ, ∑ x, inner ℝ (F ψ x) (F φ x) = ∑ x, inner ℝ (ψ x) (φ x))
    (θ : ZMod n → ℝ) (ψ : ZMod n → E) (s : ℕ) :
    normSq (F ((fullTick K F θ)^[s] ψ)) = normSq ψ := by
  rw [normSq_free F hiso, normSq_fullTick_iterate K hK hskew F hiso]

include hK hskew in
/-- `t` ticks of `fullTickFieldFirst` preserve `normSq`. -/
theorem normSq_fullTickFieldFirst_iterate (F : (ZMod n → E) → (ZMod n → E))
    (hiso : ∀ ψ φ, ∑ x, inner ℝ (F ψ x) (F φ x) = ∑ x, inner ℝ (ψ x) (φ x))
    (θ : ZMod n → ℝ) (ψ : ZMod n → E) (t : ℕ) :
    normSq ((fullTickFieldFirst K F θ)^[t] ψ) = normSq ψ := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact (normSq_free F hiso _).trans ((normSq_fieldStep K hK hskew _ _).trans ih)

end NormConservation

/-! ### 2. Multi-tick telescoping and general first-order phase-gradient bound -/

section MultiTick

variable (K : Module.End ℝ E) (hK : K * K = -1)
  (hskew : ∀ v w : E, inner ℝ (K v) w = - inner ℝ v (K w))

private theorem sum_range_sub_sinP (step : (ZMod n → E) → (ZMod n → E))
    (ψ : ZMod n → E) (t : ℕ) :
    ∑ s ∈ Finset.range t, (sinP K (step^[s + 1] ψ) - sinP K (step^[s] ψ)) =
      sinP K (step^[t] ψ) - sinP K ψ := by
  have h := Finset.sum_range_sub (fun s => sinP K (step^[s] ψ)) t
  simpa using h

private theorem telescope_bound_of_step {step : (ZMod n → E) → (ZMod n → E)}
    {term rem : ℕ → ℝ} (ψ : ZMod n → E) (t : ℕ)
    (hstep : ∀ s, |sinP K (step^[s + 1] ψ) - sinP K (step^[s] ψ) - term s| ≤ rem s) :
    |sinP K (step^[t] ψ) - sinP K ψ - ∑ s ∈ Finset.range t, term s| ≤
      ∑ s ∈ Finset.range t, rem s := by
  have htele : sinP K (step^[t] ψ) - sinP K ψ - ∑ s ∈ Finset.range t, term s =
      ∑ s ∈ Finset.range t, (sinP K (step^[s + 1] ψ) - sinP K (step^[s] ψ) - term s) := by
    rw [← sum_range_sub_sinP K step ψ t, ← Finset.sum_sub_distrib]
  rw [htele]
  calc
    |∑ s ∈ Finset.range t, (sinP K (step^[s + 1] ψ) - sinP K (step^[s] ψ) - term s)|
        ≤ ∑ s ∈ Finset.range t, |sinP K (step^[s + 1] ψ) - sinP K (step^[s] ψ) - term s| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ s ∈ Finset.range t, rem s := Finset.sum_le_sum fun s _ => hstep s

include hK hskew in
/-- **Multi-tick first-order law for arbitrary phase profile `θ`:**
if every phase difference `d_x = θ(x+1) - θ x` has `|d_x| ≤ δ ≤ 1`, then after `t` full ticks
`|sinP K ψ_t - sinP K ψ + ∑ s < t, ∑ x, (θ(x+1) - θ x) * bondRe (F ψ_s) x| ≤ t * (3/4 * δ² * normSq ψ)`. -/
theorem sin_p_first_order_many_ticks (F : (ZMod n → E) → (ZMod n → E))
    (hS : ∀ ψ x, F ψ (x + 1) = F (fun y => ψ (y + 1)) x)
    (hKc : ∀ ψ x, K (F ψ x) = F (fun y => K (ψ y)) x)
    (hiso : ∀ ψ φ, ∑ x, inner ℝ (F ψ x) (F φ x) = ∑ x, inner ℝ (ψ x) (φ x))
    (θ : ZMod n → ℝ) (ψ : ZMod n → E) {δ : ℝ} (hδ : δ ≤ 1)
    (hd : ∀ x, |θ (x + 1) - θ x| ≤ δ) (t : ℕ) :
    |sinP K ((fullTick K F θ)^[t] ψ) - sinP K ψ
        + ∑ s ∈ Finset.range t, ∑ x, (θ (x + 1) - θ x) * bondRe (F ((fullTick K F θ)^[s] ψ)) x|
      ≤ (t : ℝ) * (3 / 4 * δ ^ 2 * normSq ψ) := by
  have hstep : ∀ s,
      |sinP K ((fullTick K F θ)^[s + 1] ψ) - sinP K ((fullTick K F θ)^[s] ψ)
          - (- ∑ x, (θ (x + 1) - θ x) * bondRe (F ((fullTick K F θ)^[s] ψ)) x)|
        ≤ 3 / 4 * δ ^ 2 * normSq ψ := by
    intro s
    set ψs := (fullTick K F θ)^[s] ψ
    have hsucc : (fullTick K F θ)^[s + 1] ψ = fieldStep K θ (F ψs) := by
      rw [Function.iterate_succ_apply']; rfl
    rw [hsucc, full_tick_change K F hS hKc hiso θ ψs]
    have h1 := sin_p_first_order K hK hskew θ (F ψs) hδ hd
    rw [normSq_free_fullTick_iterate K hK hskew F hiso θ ψ s] at h1
    simpa [sub_neg_eq_add] using h1
  have htele := telescope_bound_of_step K (step := fullTick K F θ)
    (term := fun s => - ∑ x, (θ (x + 1) - θ x) * bondRe (F ((fullTick K F θ)^[s] ψ)) x)
    (rem := fun _ => 3 / 4 * δ ^ 2 * normSq ψ) ψ t hstep
  simp only [Finset.sum_neg_distrib, sub_neg_eq_add, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul] at htele
  exact htele

/-! ### 3. Multi-tick Ehrenfest force with the tower's clock `N(Φ)` -/

include hK hskew in
/-- **Multi-tick Ehrenfest force with exact per-tick clock remainder** (no `Φ ≤ ε` bound needed):
after `t` ticks of `clockTick K F μ Φ`, `Δ⟨sin p⟩` equals `∑_{s < t} μ ∑_x a_x^(s) (Φ(x+1) - Φ x)`
up to `t * (3/4) (μ M)² ‖ψ‖²` plus the summed clock remainder. -/
theorem ehrenfest_many_ticks_exact_clock (F : (ZMod n → E) → (ZMod n → E))
    (hS : ∀ ψ x, F ψ (x + 1) = F (fun y => ψ (y + 1)) x)
    (hKc : ∀ ψ x, K (F ψ x) = F (fun y => K (ψ y)) x)
    (hiso : ∀ ψ φ, ∑ x, inner ℝ (F ψ x) (F φ x) = ∑ x, inner ℝ (ψ x) (φ x))
    (μ : ℝ) (hμ : 0 ≤ μ) (Φ : ZMod n → ℝ) (hΦ : ∀ x, 0 ≤ Φ x) {M : ℝ}
    (hM : ∀ x, |N (Φ (x + 1)) - N (Φ x)| ≤ M) (hμM : μ * M ≤ 1)
    (ψ : ZMod n → E) (t : ℕ) :
    |sinP K ((clockTick K F μ Φ)^[t] ψ) - sinP K ψ
        - ∑ s ∈ Finset.range t,
            μ * ∑ x, bondRe (F ((clockTick K F μ Φ)^[s] ψ)) x * (Φ (x + 1) - Φ x)|
      ≤ (t : ℝ) * (3 / 4 * (μ * M) ^ 2 * normSq ψ)
        + ∑ s ∈ Finset.range t,
            μ * ∑ x, |bondRe (F ((clockTick K F μ Φ)^[s] ψ)) x| * ((Φ x ^ 2 + Φ (x + 1) ^ 2) / 2) := by
  have hstep : ∀ s,
      |sinP K ((clockTick K F μ Φ)^[s + 1] ψ) - sinP K ((clockTick K F μ Φ)^[s] ψ)
          - μ * ∑ x, bondRe (F ((clockTick K F μ Φ)^[s] ψ)) x * (Φ (x + 1) - Φ x)|
        ≤ 3 / 4 * (μ * M) ^ 2 * normSq ψ
          + μ * ∑ x, |bondRe (F ((clockTick K F μ Φ)^[s] ψ)) x| *
              ((Φ x ^ 2 + Φ (x + 1) ^ 2) / 2) := by
    intro s
    set ψs := (clockTick K F μ Φ)^[s] ψ
    have hsucc : (clockTick K F μ Φ)^[s + 1] ψ =
        fieldStep K (fun x => μ * N (Φ x)) (F ψs) := by
      rw [Function.iterate_succ_apply']; rfl
    rw [hsucc, full_tick_change K F hS hKc hiso (fun x => μ * N (Φ x)) ψs]
    have h1 := ehrenfest_force K hK hskew μ hμ Φ hΦ hM hμM (F ψs)
    have hn : normSq (F ψs) = normSq ψ :=
      normSq_free_fullTick_iterate K hK hskew F hiso (fun x => μ * N (Φ x)) ψ s
    rwa [hn] at h1
  have htele := telescope_bound_of_step K (step := clockTick K F μ Φ)
    (term := fun s => μ * ∑ x, bondRe (F ((clockTick K F μ Φ)^[s] ψ)) x * (Φ (x + 1) - Φ x))
    (rem := fun s => 3 / 4 * (μ * M) ^ 2 * normSq ψ
      + μ * ∑ x, |bondRe (F ((clockTick K F μ Φ)^[s] ψ)) x| * ((Φ x ^ 2 + Φ (x + 1) ^ 2) / 2))
    ψ t hstep
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at htele
  exact htele

include hK hskew in
/-- **Multi-tick Ehrenfest force in the weak-field regime `0 ≤ Φ ≤ ε`:**
the clock remainder is also bounded independently of `s` by `μ ε² ‖ψ‖²`, giving literally
`t` times the one-tick remainder from `EhrenfestWithField.ehrenfest_force_small`. -/
theorem ehrenfest_many_ticks_small (F : (ZMod n → E) → (ZMod n → E))
    (hS : ∀ ψ x, F ψ (x + 1) = F (fun y => ψ (y + 1)) x)
    (hKc : ∀ ψ x, K (F ψ x) = F (fun y => K (ψ y)) x)
    (hiso : ∀ ψ φ, ∑ x, inner ℝ (F ψ x) (F φ x) = ∑ x, inner ℝ (ψ x) (φ x))
    (μ : ℝ) (hμ : 0 ≤ μ) (Φ : ZMod n → ℝ) (hΦ : ∀ x, 0 ≤ Φ x) {ε M : ℝ}
    (hε : ∀ x, Φ x ≤ ε) (hM : ∀ x, |N (Φ (x + 1)) - N (Φ x)| ≤ M) (hμM : μ * M ≤ 1)
    (ψ : ZMod n → E) (t : ℕ) :
    |sinP K ((clockTick K F μ Φ)^[t] ψ) - sinP K ψ
        - ∑ s ∈ Finset.range t,
            μ * ∑ x, bondRe (F ((clockTick K F μ Φ)^[s] ψ)) x * (Φ (x + 1) - Φ x)|
      ≤ (t : ℝ) * (3 / 4 * (μ * M) ^ 2 * normSq ψ + μ * ε ^ 2 * normSq ψ) := by
  have hstep : ∀ s,
      |sinP K ((clockTick K F μ Φ)^[s + 1] ψ) - sinP K ((clockTick K F μ Φ)^[s] ψ)
          - μ * ∑ x, bondRe (F ((clockTick K F μ Φ)^[s] ψ)) x * (Φ (x + 1) - Φ x)|
        ≤ 3 / 4 * (μ * M) ^ 2 * normSq ψ + μ * ε ^ 2 * normSq ψ := by
    intro s
    set ψs := (clockTick K F μ Φ)^[s] ψ
    have hsucc : (clockTick K F μ Φ)^[s + 1] ψ =
        fieldStep K (fun x => μ * N (Φ x)) (F ψs) := by
      rw [Function.iterate_succ_apply']; rfl
    rw [hsucc, full_tick_change K F hS hKc hiso (fun x => μ * N (Φ x)) ψs]
    have h1 := ehrenfest_force_small K hK hskew μ hμ Φ hΦ hε hM hμM (F ψs)
    have hn : normSq (F ψs) = normSq ψ :=
      normSq_free_fullTick_iterate K hK hskew F hiso (fun x => μ * N (Φ x)) ψ s
    rwa [hn] at h1
  have htele := telescope_bound_of_step K (step := clockTick K F μ Φ)
    (term := fun s => μ * ∑ x, bondRe (F ((clockTick K F μ Φ)^[s] ψ)) x * (Φ (x + 1) - Φ x))
    (rem := fun _ => 3 / 4 * (μ * M) ^ 2 * normSq ψ + μ * ε ^ 2 * normSq ψ)
    ψ t hstep
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at htele
  exact htele

include hK hskew in
/-- **Reversed tick order (`F ∘ fieldStep`):** when each tick applies `fieldStep` before `F`,
the force sum uses `bondRe (ψ'_s) x` directly, with the same `t` times one-tick remainder. -/
theorem ehrenfest_many_ticks_field_first (F : (ZMod n → E) → (ZMod n → E))
    (hS : ∀ ψ x, F ψ (x + 1) = F (fun y => ψ (y + 1)) x)
    (hKc : ∀ ψ x, K (F ψ x) = F (fun y => K (ψ y)) x)
    (hiso : ∀ ψ φ, ∑ x, inner ℝ (F ψ x) (F φ x) = ∑ x, inner ℝ (ψ x) (φ x))
    (μ : ℝ) (hμ : 0 ≤ μ) (Φ : ZMod n → ℝ) (hΦ : ∀ x, 0 ≤ Φ x) {ε M : ℝ}
    (hε : ∀ x, Φ x ≤ ε) (hM : ∀ x, |N (Φ (x + 1)) - N (Φ x)| ≤ M) (hμM : μ * M ≤ 1)
    (ψ : ZMod n → E) (t : ℕ) :
    let step' := fullTickFieldFirst K F (fun x => μ * N (Φ x))
    |sinP K (step'^[t] ψ) - sinP K ψ
        - ∑ s ∈ Finset.range t, μ * ∑ x, bondRe (step'^[s] ψ) x * (Φ (x + 1) - Φ x)|
      ≤ (t : ℝ) * (3 / 4 * (μ * M) ^ 2 * normSq ψ + μ * ε ^ 2 * normSq ψ) := by
  intro step'
  have hstep : ∀ s,
      |sinP K (step'^[s + 1] ψ) - sinP K (step'^[s] ψ)
          - μ * ∑ x, bondRe (step'^[s] ψ) x * (Φ (x + 1) - Φ x)|
        ≤ 3 / 4 * (μ * M) ^ 2 * normSq ψ + μ * ε ^ 2 * normSq ψ := by
    intro s
    set ψs := step'^[s] ψ
    have hsucc : step'^[s + 1] ψ = F (fieldStep K (fun x => μ * N (Φ x)) ψs) := by
      rw [Function.iterate_succ_apply']; rfl
    rw [hsucc, (shift_commutes_free K F hS hKc hiso _).2]
    have h1 := ehrenfest_force_small K hK hskew μ hμ Φ hΦ hε hM hμM ψs
    have hn : normSq ψs = normSq ψ :=
      normSq_fullTickFieldFirst_iterate K hK hskew F hiso (fun x => μ * N (Φ x)) ψ s
    rwa [hn] at h1
  have htele := telescope_bound_of_step K (step := step')
    (term := fun s => μ * ∑ x, bondRe (step'^[s] ψ) x * (Φ (x + 1) - Φ x))
    (rem := fun _ => 3 / 4 * (μ * M) ^ 2 * normSq ψ + μ * ε ^ 2 * normSq ψ)
    ψ t hstep
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at htele
  exact htele

include hK hskew in
/-- **Density-weighted form over many ticks:** replacing the bond weight `a_x^(s)` by the
edge density mean `w_x^(s) = (‖F ψ_s x‖² + ‖F ψ_s (x + 1)‖²) / 2` adds `(μ L / 2)` times the
accumulated Dirichlet energy `∑_{s < t} ∑_x ‖F ψ_s (x + 1) - F ψ_s x‖²`, where
`|Φ (x + 1) - Φ x| ≤ L` (for instance `L = ε` when `0 ≤ Φ ≤ ε`). -/
theorem ehrenfest_many_ticks_density (F : (ZMod n → E) → (ZMod n → E))
    (hS : ∀ ψ x, F ψ (x + 1) = F (fun y => ψ (y + 1)) x)
    (hKc : ∀ ψ x, K (F ψ x) = F (fun y => K (ψ y)) x)
    (hiso : ∀ ψ φ, ∑ x, inner ℝ (F ψ x) (F φ x) = ∑ x, inner ℝ (ψ x) (φ x))
    (μ : ℝ) (hμ : 0 ≤ μ) (Φ : ZMod n → ℝ) (hΦ : ∀ x, 0 ≤ Φ x) {ε M L : ℝ}
    (hε : ∀ x, Φ x ≤ ε) (hL : ∀ x, |Φ (x + 1) - Φ x| ≤ L)
    (hM : ∀ x, |N (Φ (x + 1)) - N (Φ x)| ≤ M) (hμM : μ * M ≤ 1)
    (ψ : ZMod n → E) (t : ℕ) :
    |sinP K ((clockTick K F μ Φ)^[t] ψ) - sinP K ψ
        - ∑ s ∈ Finset.range t,
            μ * ∑ x, ((‖F ((clockTick K F μ Φ)^[s] ψ) x‖ ^ 2
              + ‖F ((clockTick K F μ Φ)^[s] ψ) (x + 1)‖ ^ 2) / 2) * (Φ (x + 1) - Φ x)|
      ≤ (t : ℝ) * (3 / 4 * (μ * M) ^ 2 * normSq ψ + μ * ε ^ 2 * normSq ψ)
        + μ * L / 2 * ∑ s ∈ Finset.range t,
            ∑ x, ‖F ((clockTick K F μ Φ)^[s] ψ) (x + 1) - F ((clockTick K F μ Φ)^[s] ψ) x‖ ^ 2 := by
  have h1 := ehrenfest_many_ticks_small K hK hskew F hS hKc hiso μ hμ Φ hΦ hε hM hμM ψ t
  have hdiff : ∀ s,
      |μ * ∑ x, bondRe (F ((clockTick K F μ Φ)^[s] ψ)) x * (Φ (x + 1) - Φ x)
        - μ * ∑ x, ((‖F ((clockTick K F μ Φ)^[s] ψ) x‖ ^ 2
            + ‖F ((clockTick K F μ Φ)^[s] ψ) (x + 1)‖ ^ 2) / 2) * (Φ (x + 1) - Φ x)|
      ≤ μ * L / 2 *
          ∑ x, ‖F ((clockTick K F μ Φ)^[s] ψ) (x + 1) - F ((clockTick K F μ Φ)^[s] ψ) x‖ ^ 2 := by
    intro s
    have hbw := bond_weight_vs_density (F ((clockTick K F μ Φ)^[s] ψ))
      (fun x => Φ (x + 1) - Φ x) hL
    have e : μ * ∑ x, bondRe (F ((clockTick K F μ Φ)^[s] ψ)) x * (Φ (x + 1) - Φ x)
        - μ * ∑ x, ((‖F ((clockTick K F μ Φ)^[s] ψ) x‖ ^ 2
            + ‖F ((clockTick K F μ Φ)^[s] ψ) (x + 1)‖ ^ 2) / 2) * (Φ (x + 1) - Φ x)
        = μ * (∑ x, bondRe (F ((clockTick K F μ Φ)^[s] ψ)) x * (Φ (x + 1) - Φ x)
          - ∑ x, ((‖F ((clockTick K F μ Φ)^[s] ψ) x‖ ^ 2
            + ‖F ((clockTick K F μ Φ)^[s] ψ) (x + 1)‖ ^ 2) / 2) * (Φ (x + 1) - Φ x)) := by ring
    rw [e, abs_mul, abs_of_nonneg hμ]
    calc
      μ * |∑ x, bondRe (F ((clockTick K F μ Φ)^[s] ψ)) x * (Φ (x + 1) - Φ x)
            - ∑ x, ((‖F ((clockTick K F μ Φ)^[s] ψ) x‖ ^ 2
              + ‖F ((clockTick K F μ Φ)^[s] ψ) (x + 1)‖ ^ 2) / 2) * (Φ (x + 1) - Φ x)|
          ≤ μ * (L / 2 * ∑ x, ‖F ((clockTick K F μ Φ)^[s] ψ) (x + 1) -
              F ((clockTick K F μ Φ)^[s] ψ) x‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hbw hμ
      _ = _ := by ring
  have h2 : |∑ s ∈ Finset.range t,
        μ * ∑ x, bondRe (F ((clockTick K F μ Φ)^[s] ψ)) x * (Φ (x + 1) - Φ x)
      - ∑ s ∈ Finset.range t,
          μ * ∑ x, ((‖F ((clockTick K F μ Φ)^[s] ψ) x‖ ^ 2
            + ‖F ((clockTick K F μ Φ)^[s] ψ) (x + 1)‖ ^ 2) / 2) * (Φ (x + 1) - Φ x)|
      ≤ μ * L / 2 * ∑ s ∈ Finset.range t,
          ∑ x, ‖F ((clockTick K F μ Φ)^[s] ψ) (x + 1) - F ((clockTick K F μ Φ)^[s] ψ) x‖ ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    calc
      |∑ s ∈ Finset.range t,
          (μ * ∑ x, bondRe (F ((clockTick K F μ Φ)^[s] ψ)) x * (Φ (x + 1) - Φ x)
            - μ * ∑ x, ((‖F ((clockTick K F μ Φ)^[s] ψ) x‖ ^ 2
                + ‖F ((clockTick K F μ Φ)^[s] ψ) (x + 1)‖ ^ 2) / 2) * (Φ (x + 1) - Φ x))|
          ≤ ∑ s ∈ Finset.range t,
              |μ * ∑ x, bondRe (F ((clockTick K F μ Φ)^[s] ψ)) x * (Φ (x + 1) - Φ x)
                - μ * ∑ x, ((‖F ((clockTick K F μ Φ)^[s] ψ) x‖ ^ 2
                    + ‖F ((clockTick K F μ Φ)^[s] ψ) (x + 1)‖ ^ 2) / 2) * (Φ (x + 1) - Φ x)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ s ∈ Finset.range t,
            (μ * L / 2 * ∑ x, ‖F ((clockTick K F μ Φ)^[s] ψ) (x + 1) -
                F ((clockTick K F μ Φ)^[s] ψ) x‖ ^ 2) :=
          Finset.sum_le_sum fun s _ => hdiff s
      _ = _ := by rw [← Finset.mul_sum]
  set A := sinP K ((clockTick K F μ Φ)^[t] ψ) - sinP K ψ
  set B := ∑ s ∈ Finset.range t,
    μ * ∑ x, bondRe (F ((clockTick K F μ Φ)^[s] ψ)) x * (Φ (x + 1) - Φ x)
  set C := ∑ s ∈ Finset.range t,
    μ * ∑ x, ((‖F ((clockTick K F μ Φ)^[s] ψ) x‖ ^ 2
      + ‖F ((clockTick K F μ Φ)^[s] ψ) (x + 1)‖ ^ 2) / 2) * (Φ (x + 1) - Φ x)
  have htri : A - C = (A - B) + (B - C) := by ring
  rw [htri]
  exact (abs_add_le (A - B) (B - C)).trans (add_le_add h1 h2)

end MultiTick

end Core

/-! ### 4. Tower pair specialization, rest tick `U0`, and non-vacuity -/

section Tower

variable {n : ℕ} [NeZero n]

/-- The tower's zero-momentum (`k = 0`) pair tick `Matrix.toEuclideanLin DP.U0` applied
pointwise on `ZMod n → EuclideanSpace ℝ DP.P16`. Note: this is a pointwise internal tick at rest,
NOT a spatial box walk (`scatter (towerNet n hn) 8` lives on 4D `Link n → ℝ`). -/
def pairRestFreeStep (ψ : ZMod n → EuclideanSpace ℝ P16) : ZMod n → EuclideanSpace ℝ P16 :=
  fun x => Matrix.toEuclideanLin U0 (ψ x)

/-- `pairRestFreeStep` satisfies the three hypotheses (`hS`, `hKc`, `hiso`) with
`K = Matrix.toEuclideanLin DP.Kp`, proved from `CowOnTheTowerPair`. -/
theorem pairRestFreeStep_props :
    (∀ ψ : ZMod n → EuclideanSpace ℝ P16, ∀ x,
      pairRestFreeStep ψ (x + 1) = pairRestFreeStep (fun y => ψ (y + 1)) x) ∧
    (∀ ψ : ZMod n → EuclideanSpace ℝ P16, ∀ x,
      Matrix.toEuclideanLin Kp (pairRestFreeStep ψ x) =
        pairRestFreeStep (fun y => Matrix.toEuclideanLin Kp (ψ y)) x) ∧
    (∀ ψ φ : ZMod n → EuclideanSpace ℝ P16,
      ∑ x, inner ℝ (pairRestFreeStep ψ x) (pairRestFreeStep φ x) =
        ∑ x, inner ℝ (ψ x) (φ x)) := by
  refine ⟨fun _ _ => rfl, ?_, ?_⟩
  · intro ψ x
    have h := congrArg (fun f : Module.End ℝ (EuclideanSpace ℝ P16) => f (ψ x)) Kp_lin_comm_U0_lin
    simpa [pairRestFreeStep] using h
  · intro ψ φ
    refine Finset.sum_congr rfl fun x _ => ?_
    have h := polarization_isometry (Matrix.toEuclideanLin U0) U0_lin_isometry (ψ x) (φ x)
    exact h
where
  polarization_isometry (U : Module.End ℝ (EuclideanSpace ℝ P16))
      (hU : ∀ u, ‖U u‖ = ‖u‖) (u v : EuclideanSpace ℝ P16) :
      inner ℝ (U u) (U v) = inner ℝ u v := by
    have hsum : ‖U (u + v)‖ ^ 2 = ‖u + v‖ ^ 2 := by rw [hU]
    have hu : ‖U u‖ ^ 2 = ‖u‖ ^ 2 := by rw [hU]
    have hv : ‖U v‖ ^ 2 = ‖v‖ ^ 2 := by rw [hU]
    have hadd : U (u + v) = U u + U v := map_add U u v
    rw [hadd, norm_add_sq_real, norm_add_sq_real, hu, hv] at hsum
    linarith

/-- On the tower's pair space, `pairRestFreeStep` leaves every individual bond `bondRe` unchanged. -/
theorem bondRe_pairRestFreeStep (ψ : ZMod n → EuclideanSpace ℝ P16) (x : ZMod n) :
    bondRe (pairRestFreeStep ψ) x = bondRe ψ x := by
  unfold bondRe pairRestFreeStep
  have h1 := pairRestFreeStep_props (n := n).2.2 (fun _ => ψ x) (fun _ => ψ (x + 1))
  -- direct pointwise inner product preservation:
  have hU : ∀ u v : EuclideanSpace ℝ P16,
      inner ℝ (Matrix.toEuclideanLin U0 u) (Matrix.toEuclideanLin U0 v) = inner ℝ u v := by
    intro u v
    have hsum : ‖Matrix.toEuclideanLin U0 (u + v)‖ ^ 2 = ‖u + v‖ ^ 2 := by
      rw [U0_lin_isometry]
    have hu : ‖Matrix.toEuclideanLin U0 u‖ ^ 2 = ‖u‖ ^ 2 := by rw [U0_lin_isometry]
    have hv : ‖Matrix.toEuclideanLin U0 v‖ ^ 2 = ‖v‖ ^ 2 := by rw [U0_lin_isometry]
    rw [map_add, norm_add_sq_real, norm_add_sq_real, hu, hv] at hsum
    linarith
  exact hU (ψ x) (ψ (x + 1))

/-- **Multi-tick Ehrenfest force on the tower's pair space** `E = EuclideanSpace ℝ DP.P16`,
`K = Matrix.toEuclideanLin DP.Kp`, for any abstract shift-invariant `K`-commuting isometry `F`. -/
theorem ehrenfest_many_ticks_tower
    (F : (ZMod n → EuclideanSpace ℝ P16) → (ZMod n → EuclideanSpace ℝ P16))
    (hS : ∀ ψ x, F ψ (x + 1) = F (fun y => ψ (y + 1)) x)
    (hKc : ∀ ψ x, Matrix.toEuclideanLin Kp (F ψ x) = F (fun y => Matrix.toEuclideanLin Kp (ψ y)) x)
    (hiso : ∀ ψ φ, ∑ x, inner ℝ (F ψ x) (F φ x) = ∑ x, inner ℝ (ψ x) (φ x))
    (μ : ℝ) (hμ : 0 ≤ μ) (Φ : ZMod n → ℝ) (hΦ : ∀ x, 0 ≤ Φ x) {ε M : ℝ}
    (hε : ∀ x, Φ x ≤ ε) (hM : ∀ x, |N (Φ (x + 1)) - N (Φ x)| ≤ M) (hμM : μ * M ≤ 1)
    (ψ : ZMod n → EuclideanSpace ℝ P16) (t : ℕ) :
    normSq ((clockTick (Matrix.toEuclideanLin Kp) F μ Φ)^[t] ψ) = normSq ψ ∧
    |sinP (Matrix.toEuclideanLin Kp) ((clockTick (Matrix.toEuclideanLin Kp) F μ Φ)^[t] ψ)
        - sinP (Matrix.toEuclideanLin Kp) ψ
        - ∑ s ∈ Finset.range t,
            μ * ∑ x, bondRe (F ((clockTick (Matrix.toEuclideanLin Kp) F μ Φ)^[s] ψ)) x
              * (Φ (x + 1) - Φ x)|
      ≤ (t : ℝ) * (3 / 4 * (μ * M) ^ 2 * normSq ψ + μ * ε ^ 2 * normSq ψ) :=
  ⟨normSq_fullTick_iterate _ Kp_lin_sq Kp_lin_skew F hiso _ ψ t,
   ehrenfest_many_ticks_small _ Kp_lin_sq Kp_lin_skew F hS hKc hiso μ hμ Φ hΦ hε hM hμM ψ t⟩

/-- **Tower-pair rest instantiation (`F = pairRestFreeStep`):** discharges all hypotheses on `K`
and `F` from `CowOnTheTowerPair` (`Kp_lin_sq`, `Kp_lin_skew`, `Kp_lin_comm_U0_lin`,
`U0_lin_isometry`). Note that `pairRestFreeStep` is the pointwise `k = 0` tick, not a spatial
translation walk on the 4D box. -/
theorem ehrenfest_many_ticks_tower_rest
    (μ : ℝ) (hμ : 0 ≤ μ) (Φ : ZMod n → ℝ) (hΦ : ∀ x, 0 ≤ Φ x) {ε M : ℝ}
    (hε : ∀ x, Φ x ≤ ε) (hM : ∀ x, |N (Φ (x + 1)) - N (Φ x)| ≤ M) (hμM : μ * M ≤ 1)
    (ψ : ZMod n → EuclideanSpace ℝ P16) (t : ℕ) :
    normSq ((clockTick (Matrix.toEuclideanLin Kp) pairRestFreeStep μ Φ)^[t] ψ) = normSq ψ ∧
    |sinP (Matrix.toEuclideanLin Kp)
          ((clockTick (Matrix.toEuclideanLin Kp) pairRestFreeStep μ Φ)^[t] ψ)
        - sinP (Matrix.toEuclideanLin Kp) ψ
        - ∑ s ∈ Finset.range t,
            μ * ∑ x, bondRe ((clockTick (Matrix.toEuclideanLin Kp) pairRestFreeStep μ Φ)^[s] ψ) x
              * (Φ (x + 1) - Φ x)|
      ≤ (t : ℝ) * (3 / 4 * (μ * M) ^ 2 * normSq ψ + μ * ε ^ 2 * normSq ψ) := by
  obtain ⟨hS, hKc, hiso⟩ := pairRestFreeStep_props (n := n)
  obtain ⟨hn, hb⟩ := ehrenfest_many_ticks_tower pairRestFreeStep hS hKc hiso
    μ hμ Φ hΦ hε hM hμM ψ t
  refine ⟨hn, ?_⟩
  simpa [bondRe_pairRestFreeStep] using hb

/-- **Non-vacuity witness on the tower's pair space:** on `ZMod 4 → EuclideanSpace ℝ DP.P16` with
`F = pairRestFreeStep`, `μ = 1/10`, `ε = 1/4`, `M = 1/2`, `t = 1`, all hypotheses hold,
`normSq ψ > 0`, and the multi-tick force term is strictly positive (`> 0`, hence nonzero). -/
theorem ehrenfest_many_ticks_nonvacuous :
    ∃ (μ ε M : ℝ) (Φ : ZMod 4 → ℝ) (ψ : ZMod 4 → EuclideanSpace ℝ P16),
      0 ≤ μ ∧ (∀ x, 0 ≤ Φ x) ∧ (∀ x, Φ x ≤ ε) ∧
      (∀ x, |N (Φ (x + 1)) - N (Φ x)| ≤ M) ∧ μ * M ≤ 1 ∧
      0 < normSq ψ ∧
      0 < ∑ s ∈ Finset.range 1,
        μ * ∑ x, bondRe (pairRestFreeStep ((clockTick (Matrix.toEuclideanLin Kp) pairRestFreeStep μ Φ)^[s] ψ)) x
          * (Φ (x + 1) - Φ x) := by
  let e0 : EuclideanSpace ℝ P16 := EuclideanSpace.single (Sum.inl (Sum.inl 0)) (1 : ℝ)
  let Φ : ZMod 4 → ℝ := fun x => if x = 0 then 0 else 1 / 4
  let ψ : ZMod 4 → EuclideanSpace ℝ P16 := fun x => if x = 0 ∨ x = 1 then e0 else 0
  have hN0 : N (0 : ℝ) = 1 := by
    rw [Physics.Gravity.TwoRulesGiveSchwarzschild.N_form (by norm_num)]; norm_num
  have hN14 : N (1 / 4 : ℝ) = 7 / 9 := by
    rw [Physics.Gravity.TwoRulesGiveSchwarzschild.N_form (by norm_num)]; norm_num
  refine ⟨1 / 10, 1 / 4, 1 / 2, Φ, ψ, by norm_num, ?_, ?_, ?_, by norm_num, ?_, ?_⟩
  · intro x
    dsimp only [Φ]
    split_ifs <;> norm_num
  · intro x
    dsimp only [Φ]
    split_ifs <;> norm_num
  · intro x
    dsimp only [Φ]
    split_ifs <;> (try rw [hN0]) <;> (try rw [hN14]) <;> norm_num
  · have he0 : ‖e0‖ ^ 2 = 1 := by simp [e0]
    have h0 : ‖ψ 0‖ ^ 2 = 1 := by simp [ψ, he0]
    have h0nonneg : ∀ x : ZMod 4, 0 ≤ ‖ψ x‖ ^ 2 := fun _ => sq_nonneg _
    have hmem : (0 : ZMod 4) ∈ Finset.univ := Finset.mem_univ 0
    have hle : ‖ψ 0‖ ^ 2 ≤ ∑ x : ZMod 4, ‖ψ x‖ ^ 2 :=
      Finset.single_le_sum (fun x _ => h0nonneg x) hmem
    unfold normSq
    linarith
  · have h01 : (0 : ZMod 4) + 1 = 1 := by decide
    have h10 : (1 : ZMod 4) ≠ 0 := by decide
    have h20 : (2 : ZMod 4) ≠ 0 := by decide
    have h21 : (2 : ZMod 4) ≠ 1 := by decide
    have hbond : ∀ x : ZMod 4,
        bondRe (pairRestFreeStep ψ) x = if x = 0 then 1 else 0 := by
      intro x
      rw [bondRe_pairRestFreeStep]
      unfold bondRe
      dsimp only [ψ]
      by_cases hx0 : x = 0
      · subst hx0
        simp [h01, e0]
      · simp only [hx0, false_or]
        by_cases hx1 : x = 1
        · subst hx1
          have h11 : (1 : ZMod 4) + 1 = 2 := by decide
          simp [h11, h20, h21]
        · simp [hx1]
    simp only [Finset.range_one, Finset.sum_singleton, Function.iterate_zero, id_eq]
    rw [Finset.sum_eq_single (0 : ZMod 4)]
    · have hb0 : bondRe (pairRestFreeStep ψ) 0 = 1 := by simp [hbond]
      have hp0 : Φ 0 = 0 := by simp [Φ]
      have hp1 : Φ 1 = 1 / 4 := by simp [Φ, h10]
      rw [hb0, h01, hp0, hp1]
      norm_num
    · intro x _ hx
      simp [hbond, hx]
    · intro hmem
      exact absurd (Finset.mem_univ (0 : ZMod 4)) hmem

end Tower

/-! ### 5. Collecting theorem `ehrenfest_many_ticks` -/

section Collecting

variable {n : ℕ} [NeZero n]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Ehrenfest force law iterated over `t` ticks (`CRY-092`):**
For any inner product space `E` with skew-adjoint `K : Module.End ℝ E` (`K * K = -1`), any
shift-invariant `K`-commuting isometry `F : (ZMod n → E) → (ZMod n → E)`, and any potential
`Φ : ZMod n → ℝ` with `0 ≤ Φ x ≤ ε`, `|N (Φ (x + 1)) - N (Φ x)| ≤ M`, `0 ≤ μ`, `μ * M ≤ 1`,
iterating `ψ_{s+1} := clockTick K F μ Φ ψ_s = fieldStep K (fun x => μ * N (Φ x)) (F ψ_s)` gives:
1. Exact `ℓ²` norm conservation: `normSq ψ_t = normSq ψ`.
2. First-order multi-tick force bound with `t` times the one-tick remainder from
   `EhrenfestWithField.ehrenfest_force_small`:
   `|sinP K ψ_t - sinP K ψ - ∑_{s < t} μ ∑_x a_x^(s) (Φ(x+1) - Φ x)| ≤ t * (3/4 (μ M)² ‖ψ‖² + μ ε² ‖ψ‖²)`,
   where `a_x^(s) = bondRe (F ψ_s) x`.
3. Exact-clock remainder form (matching `EhrenfestWithField.ehrenfest_force` summed over ticks).
4. Tower pair specialization (`E = EuclideanSpace ℝ DP.P16`, `K = Matrix.toEuclideanLin DP.Kp`),
   with `F = pairRestFreeStep` discharging all operator hypotheses via `CowOnTheTowerPair`. -/
theorem ehrenfest_many_ticks
    (K : Module.End ℝ E) (hK : K * K = -1)
    (hskew : ∀ v w : E, inner ℝ (K v) w = - inner ℝ v (K w))
    (F : (ZMod n → E) → (ZMod n → E))
    (hS : ∀ ψ x, F ψ (x + 1) = F (fun y => ψ (y + 1)) x)
    (hKc : ∀ ψ x, K (F ψ x) = F (fun y => K (ψ y)) x)
    (hiso : ∀ ψ φ, ∑ x, inner ℝ (F ψ x) (F φ x) = ∑ x, inner ℝ (ψ x) (φ x))
    (μ : ℝ) (hμ : 0 ≤ μ) (Φ : ZMod n → ℝ) (hΦ : ∀ x, 0 ≤ Φ x) {ε M : ℝ}
    (hε : ∀ x, Φ x ≤ ε) (hM : ∀ x, |N (Φ (x + 1)) - N (Φ x)| ≤ M) (hμM : μ * M ≤ 1)
    (ψ : ZMod n → E) (t : ℕ) :
    normSq ((clockTick K F μ Φ)^[t] ψ) = normSq ψ ∧
    |sinP K ((clockTick K F μ Φ)^[t] ψ) - sinP K ψ
        - ∑ s ∈ Finset.range t,
            μ * ∑ x, bondRe (F ((clockTick K F μ Φ)^[s] ψ)) x * (Φ (x + 1) - Φ x)|
      ≤ (t : ℝ) * (3 / 4 * (μ * M) ^ 2 * normSq ψ + μ * ε ^ 2 * normSq ψ) ∧
    |sinP K ((clockTick K F μ Φ)^[t] ψ) - sinP K ψ
        - ∑ s ∈ Finset.range t,
            μ * ∑ x, bondRe (F ((clockTick K F μ Φ)^[s] ψ)) x * (Φ (x + 1) - Φ x)|
      ≤ (t : ℝ) * (3 / 4 * (μ * M) ^ 2 * normSq ψ)
        + ∑ s ∈ Finset.range t,
            μ * ∑ x, |bondRe (F ((clockTick K F μ Φ)^[s] ψ)) x| * ((Φ x ^ 2 + Φ (x + 1) ^ 2) / 2) :=
  ⟨normSq_fullTick_iterate K hK hskew F hiso _ ψ t,
   ehrenfest_many_ticks_small K hK hskew F hS hKc hiso μ hμ Φ hΦ hε hM hμM ψ t,
   ehrenfest_many_ticks_exact_clock K hK hskew F hS hKc hiso μ hμ Φ hΦ hM hμM ψ t⟩

end Collecting

end

end Mixed.SpaceTime.EhrenfestManyTicks

#print axioms Mixed.SpaceTime.EhrenfestManyTicks.ehrenfest_many_ticks
