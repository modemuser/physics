import TopDown.Statics.Bodies.DeepInsideMatter

/-!
# Deep inside matter, with matter on every site (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** STA-053
**Shows:**
- Formalises top-down statements including avg_le, steps_sub_lsteps, ticks_deep, gap_deep.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Statics.Bodies.DeepInsideMatterEverySite

open TopDown.Statics.Rule.Schwarzschild TopDown.Statics.Rule.Defs TopDown.Statics.Rule.PairEvents TopDown.Statics.Rule.PairBridgeFromWalkers TopDown.Statics.Green.GreenFunction TopDown.Statics.Bodies.NewtonPotential TopDown.Statics.Bodies.ExtendedMatter TopDown.Statics.Green.LazyWalk TopDown.Statics.Bodies.DeepInsideMatter
open Finset

noncomputable section

/-- The mean over the eight neighbours keeps upper bounds. -/
lemma avg_le {f : Z3 → ℝ} {x : Z3} {c : ℝ} (h : ∀ e ∈ steps, f (x + e) ≤ c) : avg f x ≤ c := by
  unfold avg
  have h1 : ∑ e ∈ steps, f (x + e) ≤ ∑ _e ∈ steps, c := sum_le_sum h
  rw [sum_const, card_steps] at h1
  simp only [nsmul_eq_mul] at h1
  push_cast at h1
  linarith

lemma steps_sub_lsteps {e : Z3} (he : e ∈ steps) : e ∈ lsteps := by
  rw [lsteps_mem_iff]
  intro i
  rcases steps_mem he i with h | h <;> simp [h]

variable {k : Z3 → ℝ} {lam : ℝ} {τ η : Z3 → ℝ}

/-- **Ticks die out exponentially with depth**, with matter on sites of either parity. -/
theorem ticks_deep (hs : BCCSteady k lam τ η) (hlam : 0 ≤ lam) (hk0 : ∀ x, 0 ≤ k x)
    (hk1 : ∀ x, k x ≤ 1) {k₀ : ℝ} (hk₀ : k₀ ≤ 1) :
    ∀ (d : ℕ) (x : Z3), Deep k k₀ d x → τ x ≤ lam * (1 - k₀) ^ d := by
  intro d
  induction d with
  | zero => intro x _; simpa using ticks_le hs hlam hk0 hk1 x
  | succ d ih =>
    intro x hx
    have hkx : k₀ ≤ k x := hx x fun i => by simp
    have havg : avg τ x ≤ lam * (1 - k₀) ^ d :=
      avg_le fun e he => ih (x + e) (hx.step (steps_sub_lsteps he))
    have hnn : 0 ≤ lam * (1 - k₀) ^ d := mul_nonneg hlam (pow_nonneg (by linarith) d)
    rw [hs.ticks x, pow_succ]
    calc (1 - k x) * avg τ x ≤ (1 - k x) * (lam * (1 - k₀) ^ d) :=
          mul_le_mul_of_nonneg_left havg (by linarith [hk1 x])
      _ ≤ (1 - k₀) * (lam * (1 - k₀) ^ d) := mul_le_mul_of_nonneg_right (by linarith) hnn
      _ = lam * ((1 - k₀) ^ d * (1 - k₀)) := by ring

/-- **The gap to a horizon is exponentially small deep inside matter**:
`0 < 2 − U ≤ 2(1 − k₀)^d` at a `d` deep site. -/
theorem gap_deep (hs : BCCSteady k lam τ η) (hlam : 0 < lam) (hk0 : ∀ x, 0 ≤ k x)
    (hk1 : ∀ x, k x < 1) {k₀ : ℝ} (hk₀ : k₀ ≤ 1) {d : ℕ} {x : Z3} (hx : Deep k k₀ d x) :
    0 < 2 - potential lam τ η x ∧ 2 - potential lam τ η x ≤ 2 * (1 - k₀) ^ d := by
  have hU := (potential_bounds hs hlam hk0 hk1 x).2
  have ht := ticks_deep hs hlam.le hk0 (fun y => (hk1 y).le) hk₀ d x hx
  rw [ticks_eq hs hlam.ne' x] at ht
  refine ⟨by linarith, ?_⟩
  have := (mul_le_mul_iff_right₀ hlam).mp ht
  linarith

end

end TopDown.Statics.Bodies.DeepInsideMatterEverySite
