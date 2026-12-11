import TopDown.Statics.Green.LazyWalkCarry

/-!
# Deep inside matter the gap to a horizon is exponentially small (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** STA-053
**Shows:**
- Formalises top-down statements including w1_nonneg, wt_nonneg, sum_wt, avgL_le, lazy_ticks_le, lazy_ticks_eq.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Statics.Bodies.DeepInsideMatter

open TopDown.Statics.Rule.Schwarzschild TopDown.Statics.Rule.Defs TopDown.Statics.Rule.PairEvents TopDown.Statics.Rule.PairBridgeFromWalkers TopDown.Statics.Green.GreenFunction TopDown.Statics.Bodies.NewtonPotential TopDown.Statics.Bodies.ExtendedMatter TopDown.Statics.Green.LazyWalk TopDown.Statics.Green.LazyWalkCarry
open Finset

noncomputable section

lemma w1_nonneg (t : ℤ) : 0 ≤ w1 t := by
  unfold w1; split_ifs <;> norm_num

lemma wt_nonneg (d : Z3) : 0 ≤ wt d := prod_nonneg fun i _ => w1_nonneg (d i)

/-- The 27 hop chances add up to `1`. -/
lemma sum_wt : ∑ d ∈ lsteps, wt d = 1 := by
  unfold lsteps wt
  rw [← Finset.prod_univ_sum]
  have h : ∑ t ∈ ({-1, 0, 1} : Finset ℤ), w1 t = 1 := by
    simp [w1]; norm_num
  simp [h]

/-- The mean step is monotone and preserves upper bounds. -/
lemma avgL_le {f : Z3 → ℝ} {x : Z3} {c : ℝ} (h : ∀ d ∈ lsteps, f (x + d) ≤ c) : avgL f x ≤ c := by
  unfold avgL
  calc ∑ d ∈ lsteps, wt d * f (x + d) ≤ ∑ d ∈ lsteps, wt d * c :=
        sum_le_sum fun d hd => mul_le_mul_of_nonneg_left (h d hd) (wt_nonneg d)
    _ = c := by rw [← sum_mul, sum_wt, one_mul]

variable {k : Z3 → ℝ} {lam : ℝ} {τ η : Z3 → ℝ}

/-- Ticks never exceed their far-field value. -/
lemma lazy_ticks_le (hs : LazySteady k lam τ η) (hlam : 0 ≤ lam) (hk0 : ∀ x, 0 ≤ k x)
    (hk1 : ∀ x, k x ≤ 1) (x : Z3) : τ x ≤ lam := by
  have h := ticks_le (lift_steady hs) hlam (kL_nonneg hk0) (kL_le hk1) (dbl x)
  rwa [lift_dbl] at h

/-- Ticks and the potential: `τ = λ(1 − U/2)`. -/
lemma lazy_ticks_eq (hs : LazySteady k lam τ η) (hlam : lam ≠ 0) (x : Z3) :
    τ x = lam * (1 - potential lam τ η x / 2) := by
  have h := ticks_eq (lift_steady hs) hlam (dbl x)
  rwa [lift_dbl, potential_lift] at h

/-- `x` is `d` deep in matter of strength at least `k₀`. -/
def Deep (k : Z3 → ℝ) (k₀ : ℝ) (d : ℕ) (x : Z3) : Prop :=
  ∀ y : Z3, (∀ i, |y i - x i| < (d : ℤ)) → k₀ ≤ k y

/-- A neighbour of a `d + 1` deep cell is `d` deep. -/
lemma Deep.step {k₀ : ℝ} {d : ℕ} {x : Z3} (h : Deep k k₀ (d + 1) x) {s : Z3} (hs : s ∈ lsteps) :
    Deep k k₀ d (x + s) := by
  intro y hy
  apply h y
  intro i
  have hsi := lsteps_mem_iff.mp hs i
  have hyi := hy i
  have e : (x + s) i = x i + s i := rfl
  rw [e] at hyi
  rw [abs_lt] at hyi ⊢
  push_cast
  rcases hsi with h1 | h1 | h1 <;> rw [h1] at hyi <;> constructor <;> linarith [hyi.1, hyi.2]

/-- **Ticks die out exponentially with depth.** -/
theorem ticks_deep (hs : LazySteady k lam τ η) (hlam : 0 ≤ lam) (hk0 : ∀ x, 0 ≤ k x)
    (hk1 : ∀ x, k x ≤ 1) {k₀ : ℝ} (hk₀ : k₀ ≤ 1) :
    ∀ (d : ℕ) (x : Z3), Deep k k₀ d x → τ x ≤ lam * (1 - k₀) ^ d := by
  intro d
  induction d with
  | zero => intro x _; simpa using lazy_ticks_le hs hlam hk0 hk1 x
  | succ d ih =>
    intro x hx
    have hkx : k₀ ≤ k x := hx x fun i => by simp
    have havg : avgL τ x ≤ lam * (1 - k₀) ^ d := avgL_le fun s hsm => ih (x + s) (hx.step hsm)
    have hnn : 0 ≤ lam * (1 - k₀) ^ d := mul_nonneg hlam (pow_nonneg (by linarith) d)
    rw [hs.ticks x, pow_succ]
    calc (1 - k x) * avgL τ x ≤ (1 - k x) * (lam * (1 - k₀) ^ d) :=
          mul_le_mul_of_nonneg_left havg (by linarith [hk1 x])
      _ ≤ (1 - k₀) * (lam * (1 - k₀) ^ d) := mul_le_mul_of_nonneg_right (by linarith) hnn
      _ = lam * ((1 - k₀) ^ d * (1 - k₀)) := by ring

/-- **The gap to a horizon is exponentially small deep inside matter**:
`0 < 2 − U ≤ 2(1 − k₀)^d` at a `d` deep cell. -/
theorem gap_deep (hs : LazySteady k lam τ η) (hlam : 0 < lam) (hk0 : ∀ x, 0 ≤ k x)
    (hk1 : ∀ x, k x < 1) {k₀ : ℝ} (hk₀ : k₀ ≤ 1) {d : ℕ} {x : Z3} (hx : Deep k k₀ d x) :
    0 < 2 - potential lam τ η x ∧ 2 - potential lam τ η x ≤ 2 * (1 - k₀) ^ d := by
  have hU := (lazy_potential_bounds hs hlam hk0 hk1 x).2
  have ht := ticks_deep hs hlam.le hk0 (fun y => (hk1 y).le) hk₀ d x hx
  rw [lazy_ticks_eq hs hlam.ne' x] at ht
  refine ⟨by linarith, ?_⟩
  have := (mul_le_mul_iff_right₀ hlam).mp ht
  linarith

end

end TopDown.Statics.Bodies.DeepInsideMatter
