import TopDown.Statics.Green.LazyWalkCarry

/-!
# Matter that moves relative to the lattice: the field is cut off (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** STA-055
**Shows:**
- Formalises top-down statements including w1_neg, wt_neg, steps_sum_axis, sum_wθ, mean_wθ, Pθ_eq.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Statics.Bodies.DriftCutOff

open TopDown.Statics.Rule.Schwarzschild TopDown.Statics.Rule.Defs TopDown.Statics.Rule.PairEvents TopDown.Statics.Rule.PairBridgeFromWalkers TopDown.Statics.Green.GreenFunction TopDown.Statics.Green.LazyWalk TopDown.Statics.Green.LazyWalkCarry
open Finset Real

noncomputable section

lemma w1_neg (t : ℤ) : w1 (-t) = w1 t := by
  unfold w1
  have h1 : (-t = 0) ↔ t = 0 := neg_eq_zero
  have h2 : (-t = 1 ∨ -t = -1) ↔ (t = 1 ∨ t = -1) := by
    constructor <;> rintro (h | h) <;> [right; left; right; left] <;> omega
  simp only [h1, h2]

lemma wt_neg (s : Z3) : wt (-s) = wt s := by
  unfold wt; exact prod_congr rfl fun i _ => w1_neg (s i)

/-- A sum over the eight steps of a function of the first coordinate. -/
lemma steps_sum_axis (g : ℤ → ℝ) : ∑ e ∈ steps, g (e 0) = 4 * (g 1 + g (-1)) := by
  have key : ∀ e : Z3, g (e 0) = ∏ j : Fin 3, (if j = 0 then g (e j) else 1) := by
    intro e
    rw [Fin.prod_univ_three]
    simp
  simp_rw [key]
  unfold steps
  rw [← Finset.prod_univ_sum (fun _ => ({1, -1} : Finset ℤ)) (fun j t => if j = 0 then g t else 1)]
  rw [Fin.prod_univ_three]
  have h1 : (1 : ℤ) ≠ -1 := by decide
  simp [Finset.sum_pair h1]
  ring

/-- Chance of the step `e` for the walk with drift `θ` along the first axis. -/
def wθ (θ : ℝ) (e : Z3) : ℝ := Real.exp (θ * e 0) / (8 * Real.cosh θ)

/-- The drifted hop chances add up to `1`. -/
theorem sum_wθ (θ : ℝ) : ∑ e ∈ steps, wθ θ e = 1 := by
  have hc := Real.cosh_pos θ
  have h := steps_sum_axis (fun t => Real.exp (θ * t) / (8 * Real.cosh θ))
  unfold wθ
  rw [h]
  have e1 : Real.exp (θ * ((1 : ℤ) : ℝ)) = Real.exp θ := by push_cast; rw [mul_one]
  have e2 : Real.exp (θ * ((-1 : ℤ) : ℝ)) = Real.exp (-θ) := by push_cast; rw [mul_neg, mul_one]
  rw [e1, e2, Real.cosh_eq]
  have hpos : 0 < Real.exp θ + Real.exp (-θ) := add_pos (Real.exp_pos _) (Real.exp_pos _)
  field_simp
  ring

/-- The mean step along the axis is `tanh θ`: the speed of the drift. -/
theorem mean_wθ (θ : ℝ) : ∑ e ∈ steps, (e 0 : ℝ) * wθ θ e = Real.tanh θ := by
  have hc := Real.cosh_pos θ
  have h := steps_sum_axis (fun t => (t : ℝ) * (Real.exp (θ * t) / (8 * Real.cosh θ)))
  unfold wθ
  rw [h]
  have e1 : Real.exp (θ * ((1 : ℤ) : ℝ)) = Real.exp θ := by push_cast; rw [mul_one]
  have e2 : Real.exp (θ * ((-1 : ℤ) : ℝ)) = Real.exp (-θ) := by push_cast; rw [mul_neg, mul_one]
  rw [e1, e2, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have hpos : 0 < Real.exp θ + Real.exp (-θ) := add_pos (Real.exp_pos _) (Real.exp_pos _)
  push_cast
  field_simp
  ring

/-- The drifted kernel: chance to be at `x` after `n` steps, starting at `0`. The last step, from
`x + e` to `x`, is `−e`. -/
def Pθ (θ : ℝ) : ℕ → Z3 → ℝ
  | 0, x => if x = 0 then 1 else 0
  | n + 1, x => ∑ e ∈ steps, wθ θ (-e) * Pθ θ n (x + e)

/-- **Tilting.** `Pθ_n(x) = e^{θ·x₀} · P_n(x) / (cosh θ)^n`. -/
theorem Pθ_eq (θ : ℝ) (n : ℕ) (x : Z3) :
    Pθ θ n x = Real.exp (θ * x 0) * Pn n x / Real.cosh θ ^ n := by
  induction n generalizing x with
  | zero =>
    by_cases hx : x = 0
    · simp [Pθ, Pn_zero, hx]
    · simp [Pθ, Pn_zero, hx]
  | succ n ih =>
    have hM := (Real.cosh_pos θ).ne'
    have hstep : Pn (n + 1) x = (∑ e ∈ steps, Pn n (x + e)) / 8 := by rw [Pn_succ]; rfl
    show ∑ e ∈ steps, wθ θ (-e) * Pθ θ n (x + e) = _
    rw [hstep, mul_div_assoc, sum_div, sum_div, mul_sum]
    refine sum_congr rfl fun e _ => ?_
    rw [ih (x + e), wθ]
    have e' : Real.exp (θ * ((-e) 0 : ℤ)) * Real.exp (θ * ((x + e) 0 : ℤ)) = Real.exp (θ * x 0) := by
      rw [← Real.exp_add]
      congr 1
      have : ((x + e) 0 : ℤ) = x 0 + e 0 := rfl
      have h' : ((-e) 0 : ℤ) = -e 0 := rfl
      rw [this, h']
      push_cast
      ring
    rw [pow_succ]
    field_simp
    rw [← e']
    ring

lemma Pθ_nonneg (θ : ℝ) (n : ℕ) (x : Z3) : 0 ≤ Pθ θ n x := by
  rw [Pθ_eq]
  exact div_nonneg (mul_nonneg (Real.exp_pos _).le (Pn_nonneg n x)) (pow_nonneg (Real.cosh_pos θ).le n)

lemma Pθ_le (θ : ℝ) (n : ℕ) (x : Z3) : Pθ θ n x ≤ Real.exp (θ * x 0) * Pn n x := by
  rw [Pθ_eq]
  exact div_le_self (mul_nonneg (Real.exp_pos _).le (Pn_nonneg n x)) (one_le_pow₀ (Real.one_le_cosh θ))

lemma Pθ_summable (θ : ℝ) (x : Z3) : Summable (fun n => Pθ θ n x) :=
  Summable.of_nonneg_of_le (fun n => Pθ_nonneg θ n x) (fun n => Pθ_le θ n x)
    ((Pn_summable x).mul_left _)

/-- The drifted Green's function: expected number of visits to `x`. -/
def Gθ (θ : ℝ) (x : Z3) : ℝ := ∑' n, Pθ θ n x

/-- **The drifted Green's function is at most the tilted plain one.** -/
theorem Gθ_le (θ : ℝ) (x : Z3) : Gθ θ x ≤ Real.exp (θ * x 0) * G x := by
  unfold Gθ G
  rw [← tsum_mul_left]
  exact (Pθ_summable θ x).tsum_le_tsum (fun n => Pθ_le θ n x) ((Pn_summable x).mul_left _)

/-- **Upstream cut-off.** With drift `θ ≥ 0` along the first axis and `x₀ = −d`, the Green's
function is at most `e^{−θ·d}` times its plain value at the origin. -/
theorem Gθ_upstream {θ : ℝ} (_hθ : 0 ≤ θ) {x : Z3} {d : ℕ} (hx : x 0 = -(d : ℤ)) :
    Gθ θ x ≤ Real.exp (-(θ * d)) * G 0 := by
  have h := Gθ_le θ x
  rw [hx] at h
  have e : θ * ((-(d : ℤ) : ℤ) : ℝ) = -(θ * d) := by push_cast; ring
  rw [e] at h
  exact h.trans (mul_le_mul_of_nonneg_left (G_le_G0 x) (Real.exp_pos _).le)

end

end TopDown.Statics.Bodies.DriftCutOff
