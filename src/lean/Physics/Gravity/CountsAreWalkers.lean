import Mathlib
import Physics.E8.Basic

/-!
# Counts as walkers: the squares of the scattering amplitudes are chances, and stationary counts are harmonic

**Records:** CRY-569
**Shows:**
- Part 1 (one place). `S = (2/q) J - 1` (`J` all ones) is an orthogonal involution (`S_mul_S`, `S_transpose`). Its entrywise squares `T i j = (S i j)²` are non-negative with every row and every column summing to 1 (`T_row_sum`, `T_col_sum`): `T` is doubly stochastic.
- `stationary_link_formula` (A): `Balance f → f x b = (1/(2(q-2))) (n (nb x b) + (1 - 4/q) n x)`.
- `stationary_mean_value` (B): `Balance f → q n x = Σ_b n (nb x b)`, i.e. the place count of a stationary state is the average of its neighbours.
- `harmonic_gives_stationary` (C): if `n` has the mean-value property, the formula in (A) is a stationary state with place count `n`.
- `link_nonneg` (D): for `q ≥ 4` and `n ≥ 0` the formula is `≥ 0`.
**Does not show:**
- That the model's counts *are* such walkers (a put-in: a share is its square, CRY-567); two species and marking at a body; anything in time (the time rule is diffusive, run 1633); the model's net itself (`FourNullLinks`, `MirrorLinks`); that a net with these maps exists for a given `q` (only the axioms are assumed).
**Rests on:** none (mathematics only)
-/

namespace Physics.Gravity.CountsAreWalkers

open Matrix Finset

section Scatter

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The number of links, as a real. -/
noncomputable def qq (ι : Type*) [Fintype ι] : ℝ := Fintype.card ι

lemma qq_pos [Nonempty ι] : 0 < qq ι := by
  unfold qq; exact_mod_cast Fintype.card_pos

/-- The scattering matrix `(2/q) J - 1`. -/
noncomputable def S : Matrix ι ι ℝ := fun i j => 2 / qq ι - if i = j then 1 else 0

/-- Chances: squares of the amplitudes. -/
noncomputable def T : Matrix ι ι ℝ := fun i j => (S i j) ^ 2

lemma T_apply [Nonempty ι] (i j : ι) :
    T i j = (1 - 4 / qq ι) * (if i = j then 1 else 0) + 4 / (qq ι) ^ 2 := by
  have := (qq_pos (ι := ι)).ne'
  by_cases h : i = j
  · simp only [T, S, h, if_true]; field_simp; ring
  · simp only [T, S, h, if_false]; field_simp; ring

lemma S_transpose : (S : Matrix ι ι ℝ)ᵀ = S := by
  ext i j; simp [S, transpose_apply, eq_comm]

lemma S_mul_S [Nonempty ι] : (S : Matrix ι ι ℝ) * S = 1 := by
  have hq := (qq_pos (ι := ι)).ne'
  ext i j
  have hc : (Fintype.card ι : ℝ) = qq ι := rfl
  simp only [Matrix.mul_apply, S, sub_mul, mul_sub, Finset.sum_sub_distrib]
  simp [Finset.sum_ite_eq, Finset.sum_ite_eq', hc, one_apply]
  by_cases h : i = j <;> simp [h] <;> field_simp <;> ring

lemma T_nonneg (i j : ι) : 0 ≤ T i j := by unfold T; positivity

lemma T_row_sum [Nonempty ι] (i : ι) : ∑ j, T i j = 1 := by
  have hq := (qq_pos (ι := ι)).ne'
  have hc : (Fintype.card ι : ℝ) = qq ι := rfl
  simp only [T_apply, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp [hc]
  field_simp; ring

lemma T_col_sum [Nonempty ι] (j : ι) : ∑ i, T i j = 1 := by
  have hq := (qq_pos (ι := ι)).ne'
  have hc : (Fintype.card ι : ℝ) = qq ι := rfl
  simp only [T_apply, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp [hc]
  field_simp; ring

lemma T_mulVec_one [Nonempty ι] : (T : Matrix ι ι ℝ) *ᵥ (fun _ => 1) = fun _ => 1 := by
  ext i; simpa [Matrix.mulVec, dotProduct] using T_row_sum i

lemma T_mulVec_zero_sum [Nonempty ι] (v : ι → ℝ) (hv : ∑ j, v j = 0) :
    (T : Matrix ι ι ℝ) *ᵥ v = (1 - 4 / qq ι) • v := by
  ext i
  simp only [Matrix.mulVec, dotProduct, T_apply, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hv]
  simp [mul_assoc]

/-- `q = 8`: back with chance 9/16. -/
lemma T_eight_back [Nonempty ι] (h : qq ι = 8) (i : ι) : T i i = 9 / 16 := by
  rw [T_apply, h]; norm_num

lemma T_eight_other [Nonempty ι] (h : qq ι = 8) {i j : ι} (hij : i ≠ j) : T i j = 1 / 16 := by
  rw [T_apply, h]; simp [hij]; norm_num

lemma T_eight_coeffs (h : qq ι = 8) : (1 - 4 / qq ι) = 1 / 2 ∧ 4 / (qq ι) ^ 2 = 1 / 16 := by
  rw [h]; norm_num

end Scatter

section Net

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- Stationarity: walkers at `x` that arrived on `b` left `y = nb x b` on `rev x b`. -/
def Balance (nb : V → ι → V) (rev : V → ι → ι) (f : V → ι → ℝ) : Prop :=
  ∀ x b, f x b = ∑ c, f (nb x b) c * T c (rev x b)

/-- The place count. -/
def count (f : V → ι → ℝ) (x : V) : ℝ := ∑ b, f x b

lemma sum_T (F : ι → ℝ) (r : ι) :
    ∑ c, F c * T c r = (1 - 4 / qq ι) * F r + 4 / (qq ι) ^ 2 * ∑ c, F c := by
  simp only [T_apply, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  · simp; ring
  · apply Finset.sum_congr rfl; intro c _; ring

variable {nb : V → ι → V} {rev : V → ι → ι}

lemma balance_step {f : V → ι → ℝ} (hf : Balance nb rev f) (x : V) (b : ι) :
    f x b = (1 - 4 / qq ι) * f (nb x b) (rev x b) + 4 / (qq ι) ^ 2 * count f (nb x b) := by
  rw [hf x b]
  simp only [T_apply, mul_add, Finset.sum_add_distrib, count, Finset.mul_sum]
  congr 1
  · simp; ring
  · apply Finset.sum_congr rfl; intro c _; ring

theorem stationary_link_formula
    (h1 : ∀ x b, nb (nb x b) (rev x b) = x) (h2 : ∀ x b, rev (nb x b) (rev x b) = b)
    (hq : 3 ≤ Fintype.card ι) {f : V → ι → ℝ} (hf : Balance nb rev f) (x : V) (b : ι) :
    f x b = 1 / (2 * (qq ι - 2)) * (count f (nb x b) + (1 - 4 / qq ι) * count f x) := by
  have hq3 : (3 : ℝ) ≤ qq ι := by unfold qq; exact_mod_cast hq
  have hq0 : qq ι ≠ 0 := by linarith
  have hq2 : qq ι - 2 ≠ 0 := by linarith
  have e1 := balance_step hf x b
  have e2 := balance_step hf (nb x b) (rev x b)
  rw [h1, h2] at e2
  have key : f x b * (1 - (1 - 4 / qq ι) ^ 2) =
      4 / (qq ι) ^ 2 * (count f (nb x b) + (1 - 4 / qq ι) * count f x) := by
    linear_combination e1 + (1 - 4 / qq ι) * e2
  have hne : (1 - (1 - 4 / qq ι) ^ 2) ≠ 0 := by
    have : (1 - (1 - 4 / qq ι) ^ 2) = 8 * (qq ι - 2) / (qq ι) ^ 2 := by field_simp; ring
    rw [this]; positivity
  have : f x b = 4 / (qq ι) ^ 2 * (count f (nb x b) + (1 - 4 / qq ι) * count f x)
      / (1 - (1 - 4 / qq ι) ^ 2) := by
    rw [eq_div_iff hne]; exact key
  rw [this]
  have e : (1 - (1 - 4 / qq ι) ^ 2) = 8 * (qq ι - 2) / (qq ι) ^ 2 := by field_simp; ring
  rw [e]; field_simp; ring

theorem stationary_mean_value
    (h1 : ∀ x b, nb (nb x b) (rev x b) = x) (h2 : ∀ x b, rev (nb x b) (rev x b) = b)
    (hq : 3 ≤ Fintype.card ι) {f : V → ι → ℝ} (hf : Balance nb rev f) (x : V) :
    qq ι * count f x = ∑ b, count f (nb x b) := by
  have hq3 : (3 : ℝ) ≤ qq ι := by unfold qq; exact_mod_cast hq
  have hq0 : qq ι ≠ 0 := by linarith
  have hq2 : qq ι - 2 ≠ 0 := by linarith
  have hc : (Fintype.card ι : ℝ) = qq ι := rfl
  have hs : count f x = ∑ b, f x b := rfl
  have : count f x = 1 / (2 * (qq ι - 2)) *
      (∑ b, count f (nb x b) + qq ι * (1 - 4 / qq ι) * count f x) := by
    conv_lhs => rw [hs]
    simp_rw [stationary_link_formula h1 h2 hq hf x]
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    simp [hc, mul_assoc]
  field_simp at this ⊢
  nlinarith [this]

theorem harmonic_gives_stationary
    (h1 : ∀ x b, nb (nb x b) (rev x b) = x) (h2 : ∀ x b, rev (nb x b) (rev x b) = b)
    (hq : 3 ≤ Fintype.card ι) (n : V → ℝ) (hn : ∀ x, qq ι * n x = ∑ b, n (nb x b)) :
    Balance nb rev (fun x b => 1 / (2 * (qq ι - 2)) * (n (nb x b) + (1 - 4 / qq ι) * n x)) ∧
    ∀ x, count (fun x b => 1 / (2 * (qq ι - 2)) * (n (nb x b) + (1 - 4 / qq ι) * n x)) x = n x := by
  have hq3 : (3 : ℝ) ≤ qq ι := by unfold qq; exact_mod_cast hq
  have hq0 : qq ι ≠ 0 := by linarith
  have hq2 : qq ι - 2 ≠ 0 := by linarith
  have hc : (Fintype.card ι : ℝ) = qq ι := rfl
  have hcount : ∀ x, count (fun x b => 1 / (2 * (qq ι - 2)) * (n (nb x b) + (1 - 4 / qq ι) * n x)) x
      = n x := by
    intro x
    unfold count
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    simp [hc, ← hn x]
    field_simp; ring
  refine ⟨?_, hcount⟩
  intro x b
  set y := nb x b
  rw [sum_T]
  have hy := hn y
  have hsum : ∑ c, 1 / (2 * (qq ι - 2)) * (n (nb y c) + (1 - 4 / qq ι) * n y)
      = 1 / (2 * (qq ι - 2)) * (qq ι * n y + qq ι * (1 - 4 / qq ι) * n y) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← hy]
    simp [hc, mul_assoc]
  rw [hsum]
  have : nb y (rev x b) = x := h1 x b
  show _ = (1 - 4 / qq ι) * (1 / (2 * (qq ι - 2)) * (n (nb y (rev x b)) + (1 - 4 / qq ι) * n y)) + _
  rw [this]
  field_simp; ring

theorem link_nonneg (hq : 4 ≤ Fintype.card ι) (n : V → ℝ) (hn : ∀ x, 0 ≤ n x) (x : V) (b : ι)
    (nb : V → ι → V) :
    0 ≤ 1 / (2 * (qq ι - 2)) * (n (nb x b) + (1 - 4 / qq ι) * n x) := by
  have hq4 : (4 : ℝ) ≤ qq ι := by unfold qq; exact_mod_cast hq
  have hq0 : 0 < qq ι := by linarith
  have ha : 0 ≤ 1 - 4 / qq ι := by
    rw [sub_nonneg, div_le_one hq0]; exact hq4
  have : 0 < qq ι - 2 := by linarith
  have := hn x; have := hn (nb x b)
  positivity

theorem link_formula_eight (h : qq ι = 8) (n : V → ℝ) (x : V) (b : ι) (nb : V → ι → V) :
    1 / (2 * (qq ι - 2)) * (n (nb x b) + (1 - 4 / qq ι) * n x) = n (nb x b) / 12 + n x / 24 := by
  rw [h]; ring

end Net

end Physics.Gravity.CountsAreWalkers
