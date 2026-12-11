import Mathlib
import TopDown.Horizon.WaysBalance
import TopDown.Einstein.FresnelDragging
import TopDown.Chi.CellChi

/-!
# How light is counted (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** MAT-031, WAL-020
**Shows:**
- Formalises top-down statements including light_one_exact, light_one_ratio, light_first_order, light_same_weight, light_weight_exp, light_cost_exact.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Charge.LightCount

open Real

/-! ## 1. First order: light is free in the count -/

/-- BOTTOM. Light of amount one in a neutral cell, exact in ℕ: plus table `m + 1`, minus `m − 1`,
`C(n,m+1)·C(n,m−1)·(m+1)(n−m+1) = C(n,m)²·(n−m)·m`. -/
theorem light_one_exact (n m : ℕ) (h1 : 1 ≤ m) (h2 : m ≤ n) :
    n.choose (m + 1) * n.choose (m - 1) * ((m + 1) * (n - m + 1)) =
      n.choose m * n.choose m * ((n - m) * m) := by
  have hu := TopDown.Horizon.HorizonCells.ways_up n m
  have hd := TopDown.Horizon.HorizonCells.ways_down n m h1 h2
  calc n.choose (m + 1) * n.choose (m - 1) * ((m + 1) * (n - m + 1))
        = (n.choose (m + 1) * (m + 1)) * (n.choose (m - 1) * (n - m + 1)) := by ring
    _ = (n.choose m * (n - m)) * (n.choose m * m) := by rw [hu, hd]
    _ = n.choose m * n.choose m * ((n - m) * m) := by ring

/-- BOTTOM. The ratio of ways for light of amount one: `[(n−m)/(m+1)]·[m/(n−m+1)]`. -/
theorem light_one_ratio (n m : ℕ) (h1 : 1 ≤ m) (h2 : m < n) :
    ((n.choose (m + 1) * n.choose (m - 1) : ℕ) : ℝ) / ((n.choose m * n.choose m : ℕ) : ℝ) =
      ((n : ℝ) - m) / ((m : ℝ) + 1) * ((m : ℝ) / ((n : ℝ) - m + 1)) := by
  rw [← TopDown.Horizon.Thermodynamics.boltzmann_ratio n m h2, ← TopDown.Horizon.HorizonCells.ways_down_ratio n m h1 h2.le]
  push_cast
  rw [div_mul_div_comm]

/-- BOTTOM. First order, in shares: the plus table's factor is the clock `α/ω`, the minus table's
its inverse `ω/α`; `(α/ω)·(ω/α) = 1` (`HorizonCells.clock_times_inverse`). -/
theorem light_first_order (α ω : ℝ) (hα : α ≠ 0) (hω : ω ≠ 0) : α / ω * (ω / α) = 1 :=
  TopDown.Horizon.HorizonCells.clock_times_inverse α ω hα hω

/-- BOTTOM. So at first order light has the same weight, one, in any two cells, whatever their
clocks. -/
theorem light_same_weight (αA ωA αB ωB : ℝ) (hαA : αA ≠ 0) (hωA : ωA ≠ 0) (hαB : αB ≠ 0)
    (hωB : ωB ≠ 0) : αA / ωA * (ωA / αA) = αB / ωB * (ωB / αB) := by
  rw [light_first_order αA ωA hαA hωA, light_first_order αB ωB hαB hωB]

/-- BOTTOM. The same as a weight `exp(q ln N)`: one bit up in one table and one down in the other
weigh `exp(ln N − ln N) = 1` at every clock `N`; contrast `HorizonWays.ii_balance_far`, where one table
alone gives different weights at different clocks. -/
theorem light_weight_exp (NA NB : ℝ) :
    exp (1 * log NA + (-1) * log NA) = exp (1 * log NB + (-1) * log NB) := by
  simp

/-! ## 2. Second order: what light costs -/

/-- The exact ratio of ways for light of amount one, with `n`, `m` read as real numbers. -/
noncomputable def ratio (n m : ℝ) : ℝ := (n - m) / (m + 1) * (m / (n - m + 1))

/-- BOTTOM. The cost, exact: `1 − ratio = (n + 1)/((m + 1)(n − m + 1))` for `0 ≤ m ≤ n`. -/
theorem light_cost_exact (n m : ℝ) (h0 : 0 ≤ m) (h1 : m ≤ n) :
    1 - ratio n m = (n + 1) / ((m + 1) * (n - m + 1)) := by
  have a : m + 1 ≠ 0 := by linarith
  have b : n - m + 1 ≠ 0 := by linarith
  unfold ratio
  field_simp
  ring

/-- BOTTOM. Light always costs some ways: the ratio is less than one for `0 ≤ m ≤ n`. -/
theorem light_costs (n m : ℝ) (h0 : 0 ≤ m) (h1 : m ≤ n) : ratio n m < 1 := by
  have e := light_cost_exact n m h0 h1
  have : 0 < (n + 1) / ((m + 1) * (n - m + 1)) :=
    div_pos (by linarith) (mul_pos (by linarith) (by linarith))
  linarith

/-- BOTTOM. The ratio is not negative for `0 ≤ m ≤ n`, so the cost is at most one. -/
theorem ratio_nonneg (n m : ℝ) (h0 : 0 ≤ m) (h1 : m ≤ n) : 0 ≤ ratio n m := by
  unfold ratio
  exact mul_nonneg (div_nonneg (by linarith) (by linarith)) (div_nonneg h0 (by linarith))

/-- BOTTOM. The cost in shares, `α = (n−m)/n`, `ω = m/n`: `(n + 1)/((nω + 1)(nα + 1))`. -/
theorem light_cost_shares (n m : ℝ) (hn : n ≠ 0) :
    (n + 1) / ((m + 1) * (n - m + 1)) =
      (n + 1) / ((n * (m / n) + 1) * (n * ((n - m) / n) + 1)) := by
  rw [mul_div_cancel₀ m hn, mul_div_cancel₀ (n - m) hn]

/-- BOTTOM. In shares, `1/(nαω) = n/(m(n − m))`. -/
theorem inv_n_alpha_omega (n m : ℝ) (hn : n ≠ 0) :
    1 / (n * ((n - m) / n) * (m / n)) = n / (m * (n - m)) := by
  rcases eq_or_ne m 0 with hm | hm
  · subst hm; simp
  rcases eq_or_ne (n - m) 0 with hnm | hnm
  · rw [hnm]; simp
  field_simp

/-- BOTTOM. Two-sided bound: for `1 ≤ m` and `m + 1 ≤ n` the cost lies between a quarter of
`n/(m(n − m)) = 1/(nαω)` and `1/(nαω)` itself. -/
theorem light_cost_bounds (n m : ℝ) (h1 : 1 ≤ m) (h2 : m + 1 ≤ n) :
    n / (4 * (m * (n - m))) ≤ (n + 1) / ((m + 1) * (n - m + 1)) ∧
      (n + 1) / ((m + 1) * (n - m + 1)) ≤ n / (m * (n - m)) := by
  have hm : 0 < m := by linarith
  have hk : 1 ≤ n - m := by linarith
  have hk0 : 0 < n - m := by linarith
  have hP : 0 < m * (n - m) := mul_pos hm hk0
  have hD : 0 < (m + 1) * (n - m + 1) := mul_pos (by linarith) (by linarith)
  constructor
  · rw [div_le_div_iff₀ (by linarith) hD]
    have hle : (m + 1) * (n - m + 1) ≤ (2 * m) * (2 * (n - m)) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    nlinarith
  · rw [div_le_div_iff₀ hD hP]
    nlinarith [sq_nonneg (n - m), sq_nonneg m, mul_pos hm hk0]

/-- BOTTOM. With clock `N = α/ω` and ruler `L = (2ω)²`, `N·L = 4αω` (`FresnelDragging.clock_times_ruler`),
so `1/(nαω) = 4/(n·N·L)`. -/
theorem cost_in_clock_ruler (n α ω : ℝ) (hω : ω ≠ 0) :
    1 / (n * α * ω) = 4 / (n * (α / ω * (2 * ω) ^ 2)) := by
  rw [TopDown.Einstein.FresnelDragging.clock_times_ruler α ω hω]
  rcases eq_or_ne n 0 with hn | hn
  · subst hn; simp
  rcases eq_or_ne α 0 with ha | ha
  · subst ha; simp
  field_simp

/-! ## 3. Any amount of light: the count is log-concave -/

/-- BOTTOM. The step, exact in ℕ, for any `j`, `k`:
`C(n,k+1)·C(n,j)·(k+1)(n−j) = C(n,k)·C(n,j+1)·(n−k)(j+1)`. -/
theorem step_exact (n j k : ℕ) :
    n.choose (k + 1) * n.choose j * ((k + 1) * (n - j)) =
      n.choose k * n.choose (j + 1) * ((n - k) * (j + 1)) := by
  have hk := TopDown.Horizon.HorizonCells.ways_up n k
  have hj := TopDown.Horizon.HorizonCells.ways_up n j
  calc n.choose (k + 1) * n.choose j * ((k + 1) * (n - j))
        = (n.choose (k + 1) * (k + 1)) * (n.choose j * (n - j)) := by ring
    _ = (n.choose k * (n - k)) * (n.choose (j + 1) * (j + 1)) := by rw [hk, ← hj]
    _ = n.choose k * n.choose (j + 1) * ((n - k) * (j + 1)) := by ring

/-- BOTTOM. Moving the two indices apart by one does not raise the product: for `j ≤ k`,
`C(n,k+1)·C(n,j) ≤ C(n,k)·C(n,j+1)`. -/
theorem step_le (n j k : ℕ) (hjk : j ≤ k) :
    n.choose (k + 1) * n.choose j ≤ n.choose k * n.choose (j + 1) := by
  rcases Nat.lt_or_ge j n with hj | hj
  · have hX : 0 < (k + 1) * (n - j) := Nat.mul_pos (by omega) (by omega)
    have hYX : (n - k) * (j + 1) ≤ (k + 1) * (n - j) := by
      rw [Nat.mul_comm (k + 1)]
      exact Nat.mul_le_mul (by omega) (by omega)
    have e := step_exact n j k
    have h : n.choose (k + 1) * n.choose j * ((k + 1) * (n - j)) ≤
        n.choose k * n.choose (j + 1) * ((k + 1) * (n - j)) := by
      rw [e]; exact Nat.mul_le_mul_left _ hYX
    exact Nat.le_of_mul_le_mul_right h hX
  · have : n.choose (k + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [this]

/-- BOTTOM. Strictly, when `j < k ≤ n`. -/
theorem step_lt (n j k : ℕ) (hjk : j < k) (hkn : k ≤ n) :
    n.choose (k + 1) * n.choose j < n.choose k * n.choose (j + 1) := by
  have hX : 0 < (k + 1) * (n - j) := Nat.mul_pos (by omega) (by omega)
  have hYX : (n - k) * (j + 1) < (k + 1) * (n - j) := by
    have hb : n - k + 1 ≤ n - j := by omega
    generalize n - k = a at hb ⊢
    generalize n - j = b at hb ⊢
    nlinarith
  have hB : 0 < n.choose k * n.choose (j + 1) :=
    Nat.mul_pos (Nat.choose_pos hkn) (Nat.choose_pos (by omega))
  have e := step_exact n j k
  have h : n.choose (k + 1) * n.choose j * ((k + 1) * (n - j)) <
      n.choose k * n.choose (j + 1) * ((k + 1) * (n - j)) := by
    rw [e]; exact Nat.mul_lt_mul_of_pos_left hYX hB
  exact Nat.lt_of_mul_lt_mul_right h

/-- The ways of a cell with both tables about `m` and a difference `2d`: plus `m + d`, minus `m − d`. -/
def light (n m d : ℕ) : ℕ := n.choose (m + d) * n.choose (m - d)

/-- BOTTOM. One more amount of light, exact in ℕ:
`light(d+1)·(m+d+1)(n−(m−d−1)) = light(d)·(n−(m+d))(m−d)`, for `d + 1 ≤ m`. -/
theorem light_step_exact (n m d : ℕ) (hd : d + 1 ≤ m) :
    light n m (d + 1) * ((m + d + 1) * (n - (m - (d + 1)))) =
      light n m d * ((n - (m + d)) * (m - d)) := by
  unfold light
  have e1 : m + (d + 1) = m + d + 1 := by omega
  have e2 : m - d = m - (d + 1) + 1 := by omega
  rw [e1, e2]
  exact step_exact n (m - (d + 1)) (m + d)

/-- BOTTOM. One more amount of light never raises the ways: `light(d+1) ≤ light(d)` for `d + 1 ≤ m`. -/
theorem light_step_le (n m d : ℕ) (hd : d + 1 ≤ m) : light n m (d + 1) ≤ light n m d := by
  unfold light
  have e1 : m + (d + 1) = m + d + 1 := by omega
  have e2 : m - d = m - (d + 1) + 1 := by omega
  rw [e1, e2]
  exact step_le n (m - (d + 1)) (m + d) (by omega)

/-- BOTTOM. Strictly, while the plus table still fits: `m + d ≤ n`. -/
theorem light_step_lt (n m d : ℕ) (hd : d + 1 ≤ m) (hn : m + d ≤ n) :
    light n m (d + 1) < light n m d := by
  unfold light
  have e1 : m + (d + 1) = m + d + 1 := by omega
  have e2 : m - d = m - (d + 1) + 1 := by omega
  rw [e1, e2]
  exact step_lt n (m - (d + 1)) (m + d) (by omega) hn

/-- BOTTOM. The ways fall as the amount of light grows: `d₁ ≤ d₂ ≤ m` gives `light d₂ ≤ light d₁`. -/
theorem light_antitone (n m d₁ d₂ : ℕ) (h12 : d₁ ≤ d₂) (h2 : d₂ ≤ m) :
    light n m d₂ ≤ light n m d₁ := by
  induction d₂, h12 using Nat.le_induction with
  | base => exact le_rfl
  | succ d _ ih => exact (light_step_le n m d h2).trans (ih (by omega))

/-- BOTTOM. Log-concavity: `C(n,m+d)·C(n,m−d) ≤ C(n,m)²` for `d ≤ m`. -/
theorem light_le_none (n m d : ℕ) (hd : d ≤ m) : light n m d ≤ n.choose m * n.choose m := by
  have h := light_antitone n m 0 d (Nat.zero_le d) hd
  simpa [light] using h

/-- BOTTOM. The product form, in reals: for `d ≤ m`, `m + d ≤ n`,
`light(d) = C(n,m)² · ∏_{i<d} (n−m−i)(m−i)/((m+i+1)(n−m+i+1))`. -/
theorem light_product (n m d : ℕ) (hd : d ≤ m) (hn : m + d ≤ n) :
    (light n m d : ℝ) = (n.choose m : ℝ) ^ 2 *
      ∏ i ∈ Finset.range d, (((n : ℝ) - m - i) * ((m : ℝ) - i)) /
        (((m : ℝ) + i + 1) * ((n : ℝ) - m + i + 1)) := by
  induction d with
  | zero => simp [light, sq]
  | succ d ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ← ih (by omega) (by omega)]
    have e := light_step_exact n m d hd
    have eR : ((light n m (d + 1) : ℕ) : ℝ) * (((m : ℝ) + d + 1) * ((n : ℝ) - m + d + 1)) =
        (light n m d : ℝ) * (((n : ℝ) - m - d) * ((m : ℝ) - d)) := by
      have := congrArg (fun x : ℕ => (x : ℝ)) e
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at this
      rw [Nat.cast_sub (by omega : m - (d + 1) ≤ n), Nat.cast_sub (by omega : d + 1 ≤ m),
        Nat.cast_sub (by omega : m + d ≤ n), Nat.cast_sub (by omega : d ≤ m)] at this
      push_cast at this
      linarith
    have hX : ((m : ℝ) + d + 1) * ((n : ℝ) - m + d + 1) ≠ 0 := by
      have : (m : ℝ) + d + 1 ≤ n := by exact_mod_cast (by omega : m + d + 1 ≤ n)
      apply mul_ne_zero <;> linarith
    rw [← mul_div_assoc, eq_div_iff hX]
    exact eR

/-- BOTTOM. Each factor of the product is less than one (for `i < m` and `m + i < n`). -/
theorem factor_lt_one (n m i : ℝ) (hi : 0 ≤ i) (hm : i < m) (hn : m + i < n) :
    ((n - m - i) * (m - i)) / ((m + i + 1) * (n - m + i + 1)) < 1 := by
  rw [div_lt_one (mul_pos (by linarith) (by linarith))]
  have h1 : n - m - i < n - m + i + 1 := by linarith
  have h2 : m - i < m + i + 1 := by linarith
  nlinarith [mul_lt_mul'' h1 h2 (by linarith) (by linarith)]

/-! ## 4. Gravity for comparison: the sum of the tables -/

/-- BOTTOM. Both tables one bit up, exact in ℕ: `C(n,m+1)²·(m+1)² = C(n,m)²·(n−m)²`, the square of
one table's step (`HorizonCells.ways_up`). -/
theorem sum_one_exact (n m : ℕ) :
    n.choose (m + 1) * n.choose (m + 1) * ((m + 1) * (m + 1)) =
      n.choose m * n.choose m * ((n - m) * (n - m)) := by
  have hu := TopDown.Horizon.HorizonCells.ways_up n m
  calc n.choose (m + 1) * n.choose (m + 1) * ((m + 1) * (m + 1))
        = (n.choose (m + 1) * (m + 1)) * (n.choose (m + 1) * (m + 1)) := by ring
    _ = (n.choose m * (n - m)) * (n.choose m * (n - m)) := by rw [hu]
    _ = n.choose m * n.choose m * ((n - m) * (n - m)) := by ring

/-- BOTTOM. The pair. In shares, the sum of the tables raised by `d` weighs `N^(2d)` and two cells
with different clocks give it different weights; the difference weighs `N·(1/N) = 1` in both. -/
theorem sum_counted_difference_not (NA NB : ℝ) (hA : 0 < NA) (hB : 0 < NB) (hne : NA ≠ NB)
    (d : ℕ) (hd : d ≠ 0) :
    NA ^ (2 * d) ≠ NB ^ (2 * d) ∧ NA * (1 / NA) = NB * (1 / NB) := by
  constructor
  · intro h
    exact hne ((pow_left_inj₀ hA.le hB.le (by omega)).mp h)
  · rw [mul_one_div_cancel hA.ne', mul_one_div_cancel hB.ne']

/-! ## 5. A wall holds no light -/

/-- BOTTOM. A wall cell has all bits in both tables, `m = n`; any difference `d ≥ 1` has no ways. -/
theorem wall_no_light (n d : ℕ) (hd : 1 ≤ d) : light n n d = 0 := by
  unfold light
  rw [Nat.choose_eq_zero_of_lt (by omega : n < n + d), zero_mul]

/-- BOTTOM. One bit short of the wall, `m = n − 1`, the ratio for light of amount one is
`(n − 1)/(2n)`. -/
theorem ratio_next_to_wall (n : ℝ) (hn : n ≠ 0) : ratio n (n - 1) = (n - 1) / (2 * n) := by
  unfold ratio
  have e1 : n - (n - 1) = 1 := by ring
  rw [e1, sub_add_cancel]
  field_simp
  ring

/-- BOTTOM. At the wall, `m = n`, the exact cost is one (no ways left), and it is never more than one. -/
theorem cost_at_most_one (n m : ℝ) (h0 : 0 ≤ m) (h1 : m ≤ n) :
    1 - ratio n m ≤ 1 ∧ (0 ≤ n → 1 - ratio n n = 1) := by
  refine ⟨by linarith [ratio_nonneg n m h0 h1], fun _ => ?_⟩
  unfold ratio; simp

/-! ## 6. Charge at rest costs ways too -/

/-- BOTTOM. Of all cells whose two tables hold `a + b = 2m` bits, the one with no difference has the
most ways: `C(n,a)·C(n,b) ≤ C(n,m)²`. -/
theorem charge_costs (n m a b : ℕ) (hab : a + b = 2 * m) :
    n.choose a * n.choose b ≤ n.choose m * n.choose m := by
  rcases le_total b a with h | h
  · have ha : a = m + (a - m) := by omega
    have hb : b = m - (a - m) := by omega
    have := light_le_none n m (a - m) (by omega)
    unfold light at this
    rw [← ha, ← hb] at this
    exact this
  · have ha : b = m + (b - m) := by omega
    have hb : a = m - (b - m) := by omega
    have := light_le_none n m (b - m) (by omega)
    unfold light at this
    rw [← ha, ← hb] at this
    rw [Nat.mul_comm]; exact this

/-- BOTTOM. Strictly, when the two tables differ and the even split fits (`m ≤ n`). -/
theorem charge_costs_strict (n m a b : ℕ) (hab : a + b = 2 * m) (hne : a ≠ b) (hm : m ≤ n) :
    n.choose a * n.choose b < n.choose m * n.choose m := by
  have key : ∀ x y : ℕ, x + y = 2 * m → y < x →
      n.choose x * n.choose y < n.choose m * n.choose m := by
    intro x y hxy hyx
    have hx : x = m + (x - m) := by omega
    have hy : y = m - (x - m) := by omega
    have h1 := light_antitone n m 1 (x - m) (by omega) (by omega)
    have h2 := light_step_lt n m 0 (by omega) (by omega)
    have h3 : light n m (x - m) < light n m 0 := lt_of_le_of_lt h1 h2
    unfold light at h3
    rw [← hx, ← hy] at h3
    simpa using h3
  rcases lt_or_gt_of_ne hne with h | h
  · rw [Nat.mul_comm]; exact key b a (by omega) h
  · exact key a b hab h

/-! ## 7. The same product in χ -/

/-- A cell's table of shares with a sideways part `c`. -/
def sideChi (α ω c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![α, c; c, ω]

/-- BOTTOM. Its determinant is `αω − c²` (compare `CellChi.coherence_three`). -/
theorem sideChi_det (α ω c : ℝ) : (sideChi α ω c).det = α * ω - c ^ 2 := by
  rw [sideChi, Matrix.det_fin_two_of]; ring

/-- BOTTOM. The determinant is not negative exactly when `c² ≤ αω`. -/
theorem sideChi_det_nonneg_iff (α ω c : ℝ) : 0 ≤ (sideChi α ω c).det ↔ c ^ 2 ≤ α * ω := by
  rw [sideChi_det, sub_nonneg]

/-- BOTTOM. An identity only: `1/(nαω) = n·(1/n)²/(αω)`. -/
theorem cost_as_side (n α ω : ℝ) (hn : n ≠ 0) :
    1 / (n * α * ω) = n * (1 / n) ^ 2 / (α * ω) := by
  rcases eq_or_ne α 0 with ha | ha
  · subst ha; simp
  rcases eq_or_ne ω 0 with hw | hw
  · subst hw; simp
  field_simp

/-! ## 8. Balance for light under the count -/

/-- BOTTOM. Light of amount one moves from cell A to cell B (both neutral otherwise), exact in ℕ:
with `P(m) = (n−m)m`, `Q(m) = (m+1)(n−m+1)`, after·P(m_A)Q(m_B) = before·Q(m_A)P(m_B). -/
theorem move_exact (n mA mB : ℕ) (hA1 : 1 ≤ mA) (hAn : mA ≤ n) (hB1 : 1 ≤ mB) (hBn : mB ≤ n) :
    (n.choose mA * n.choose mA) * light n mB 1 * (((n - mA) * mA) * ((mB + 1) * (n - mB + 1))) =
      light n mA 1 * (n.choose mB * n.choose mB) *
        (((mA + 1) * (n - mA + 1)) * ((n - mB) * mB)) := by
  have hA := light_one_exact n mA hA1 hAn
  have hB := light_one_exact n mB hB1 hBn
  unfold light
  calc n.choose mA * n.choose mA * (n.choose (mB + 1) * n.choose (mB - 1)) *
        ((n - mA) * mA * ((mB + 1) * (n - mB + 1)))
      = (n.choose mA * n.choose mA * ((n - mA) * mA)) *
          (n.choose (mB + 1) * n.choose (mB - 1) * ((mB + 1) * (n - mB + 1))) := by ring
    _ = (n.choose (mA + 1) * n.choose (mA - 1) * ((mA + 1) * (n - mA + 1))) *
          (n.choose mB * n.choose mB * ((n - mB) * mB)) := by rw [hA, hB]
    _ = n.choose (mA + 1) * n.choose (mA - 1) * (n.choose mB * n.choose mB) *
          ((mA + 1) * (n - mA + 1) * ((n - mB) * mB)) := by ring

/-- BOTTOM. In reals: the move multiplies the product of ways by `ratio(m_B)/ratio(m_A)`. -/
theorem move_ratio (n mA mB : ℕ) (hA1 : 1 ≤ mA) (hAn : mA < n) (hB1 : 1 ≤ mB) (hBn : mB < n) :
    (((n.choose mA * n.choose mA) * light n mB 1 : ℕ) : ℝ) =
      ((light n mA 1 * (n.choose mB * n.choose mB) : ℕ) : ℝ) * (ratio n mB / ratio n mA) := by
  have rA := light_one_ratio n mA hA1 hAn
  have rB := light_one_ratio n mB hB1 hBn
  have cA : ((n.choose mA * n.choose mA : ℕ) : ℝ) ≠ 0 := by
    have := Nat.choose_pos hAn.le; positivity
  have cB : ((n.choose mB * n.choose mB : ℕ) : ℝ) ≠ 0 := by
    have := Nat.choose_pos hBn.le; positivity
  have hrA : ratio n mA ≠ 0 := by
    unfold ratio
    have h1 : (1 : ℝ) ≤ mA := by exact_mod_cast hA1
    have h2 : (mA : ℝ) < n := by exact_mod_cast hAn
    apply mul_ne_zero <;> apply div_ne_zero <;> linarith
  have eA : ((light n mA 1 : ℕ) : ℝ) = ((n.choose mA * n.choose mA : ℕ) : ℝ) * ratio n mA := by
    unfold ratio; rw [← rA]; unfold light; field_simp
  have eB : ((light n mB 1 : ℕ) : ℝ) = ((n.choose mB * n.choose mB : ℕ) : ℝ) * ratio n mB := by
    unfold ratio; rw [← rB]; unfold light; field_simp
  push_cast at eA eB ⊢
  rw [eA, eB]
  field_simp

/-- BOTTOM. At first order the move's factor is one: in shares each ratio is `N·(1/N)`. -/
theorem move_first_order (αA ωA αB ωB : ℝ) (hαA : αA ≠ 0) (hωA : ωA ≠ 0) (hαB : αB ≠ 0)
    (hωB : ωB ≠ 0) : (αB / ωB * (ωB / αB)) / (αA / ωA * (ωA / αA)) = 1 := by
  rw [light_first_order αA ωA hαA hωA, light_first_order αB ωB hαB hωB]; norm_num

/-- BOTTOM. Second order: the move gains ways exactly when `m(n − m)` is larger at B, for
`0 ≤ m_A, m_B ≤ n`. -/
theorem move_gains_iff (n mA mB : ℝ) (hA0 : 0 ≤ mA) (hAn : mA ≤ n) (hB0 : 0 ≤ mB) (hBn : mB ≤ n) :
    ratio n mA < ratio n mB ↔ mA * (n - mA) < mB * (n - mB) := by
  have eA := light_cost_exact n mA hA0 hAn
  have eB := light_cost_exact n mB hB0 hBn
  have dA : (mA + 1) * (n - mA + 1) = mA * (n - mA) + (n + 1) := by ring
  have dB : (mB + 1) * (n - mB + 1) = mB * (n - mB) + (n + 1) := by ring
  have pA : 0 < (mA + 1) * (n - mA + 1) := mul_pos (by linarith) (by linarith)
  have pB : 0 < (mB + 1) * (n - mB + 1) := mul_pos (by linarith) (by linarith)
  have hiff : ratio n mA < ratio n mB ↔
      (n + 1) / ((mB + 1) * (n - mB + 1)) < (n + 1) / ((mA + 1) * (n - mA + 1)) := by
    constructor <;> intro h <;> linarith
  rw [hiff, div_lt_div_iff_of_pos_left (by linarith) pB pA, dA, dB]
  constructor <;> intro h <;> linarith

/-- BOTTOM. In shares `m(n − m) = n²·αω` with `α = (n−m)/n`, `ω = m/n`. -/
theorem product_in_shares (n m : ℝ) (hn : n ≠ 0) : m * (n - m) = n ^ 2 * (((n - m) / n) * (m / n)) := by
  field_simp

/-- BOTTOM. The ratio is largest in the middle: for `n = 2h` and `0 ≤ m ≤ n`, `ratio(m) ≤ ratio(h)`,
strictly when `m ≠ h`. -/
theorem ratio_largest_middle (h m : ℝ) (h0 : 0 ≤ m) (h1 : m ≤ 2 * h) :
    ratio (2 * h) m ≤ ratio (2 * h) h ∧ (m ≠ h → ratio (2 * h) m < ratio (2 * h) h) := by
  have hh : 0 ≤ h := by linarith
  have key : m * (2 * h - m) = h * (2 * h - h) - (h - m) ^ 2 := by ring
  constructor
  · rcases eq_or_ne m h with e | e
    · rw [e]
    · exact le_of_lt ((move_gains_iff (2 * h) m h h0 h1 hh (by linarith)).mpr
        (by rw [key]; have := pow_pos (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm e))) 2
            rw [sq_abs] at this; linarith))
  · intro e
    exact (move_gains_iff (2 * h) m h h0 h1 hh (by linarith)).mpr
      (by rw [key]; have := pow_pos (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm e))) 2
          rw [sq_abs] at this; linarith)

/-- BOTTOM. Out of deep cells toward flat space: on the deep side (`n < m_A + m_B`), moving light
from the cell with more bits `m_B` to the one with fewer `m_A` gains ways. -/
theorem deep_to_flat (n mA mB : ℝ) (hA0 : 0 ≤ mA) (hAB : mA < mB) (hBn : mB ≤ n)
    (hdeep : n < mA + mB) : ratio n mB < ratio n mA := by
  rw [move_gains_iff n mB mA (by linarith) hBn hA0 (by linarith)]
  nlinarith

end TopDown.Charge.LightCount
