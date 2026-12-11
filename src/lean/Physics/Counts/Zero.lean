import Physics.E8.Ground
import Physics.Counts.Chi

/-!
# Storey E0: nothing told apart, and where α and ω live

**Records:** CRY-039
**Shows:**
- A run is a list of `Bool`, one entry a tick, `true` showing `chiRoot` and `false` showing `-chiRoot`.
- `shares_add`: for a nonempty run, `α + ω = 1` (P1: the shares add to one, the One).
- `mean_eq`: the mean of the first ceiling over the run is `ω - α`.
- `four_alpha_omega`: `4·α·ω = 1 - (ω - α)^2`.
- `swap_*`: swapping the names of the root and its opposite swaps α and ω, changes the sign of the mean, and leaves the product `α·ω` unchanged.
**Does not show:**
- `Physics` (storey 0). `omega`, `alpha`: the shares of the root and of its opposite; which is which is a naming (P1: "a tick is a 0, a bit a 1"; the model's own status word for α and ω as the two weights of the U(1): "reading"). `meanCeiling`.
**Rests on:** CountsNonNegative
-/

namespace Physics.Counts.Zero

open Physics.E8.Ground Physics.Counts.Chi

/-! ## Put in -/

/-- **Put in (a name).** Storey 0, the One: no node, no root, nothing told apart. Tower status word for its content: "E0: nothing stored". -/
def emptyStorey : Set (Fin 8 → ℤ) := Storey 0

/-- The root a tick may show: `true` is `chiRoot`, `false` is its opposite. Which of the two is
the bit and which the tick is not fixed here. -/
def showRoot (b : Bool) : Fin 8 → ℤ := if b then chiRoot else -chiRoot

/-- A run: one entry a tick, each showing the root (`true`) or its opposite (`false`). Putting a
tick as showing a root of E1 is a reading, put in. -/
abbrev Run := List Bool

/-- How many ticks of the run show the root. -/
def countR (s : Run) : ℕ := s.count true

/-- How many ticks of the run show the opposite. -/
def countM (s : Run) : ℕ := s.count false

/-- **Put in (a naming).** The share of the run showing the root: count over length. In P1's words
"a tick is a 0, a bit a 1" the share of the bits or of the ticks, depending on the naming. Tower
status word: "reading". -/
def omega (s : Run) : ℚ := (countR s : ℚ) / s.length

/-- **Put in (a naming).** The share of the run showing the opposite root. -/
def alpha (s : Run) : ℚ := (countM s : ℚ) / s.length

/-- The mean of the first ceiling (the coefficient on node 1) over the run. -/
def meanCeiling (s : Run) : ℚ :=
  ((s.map fun b => ceiling 0 (showRoot b)).sum : ℤ) / s.length

/-- The run with the names of the root and its opposite swapped. -/
def swapRun (s : Run) : Run := s.map not

/-! ## The ground: storey 0 and storey 1 -/

/-- Storey 0 is empty (re-exported from `Ground.chain`). -/
theorem storey_zero : emptyStorey = ∅ := (chain).1

/-- Storey 1 is exactly the root and its opposite (re-exported from `Chi.storey_one`). -/
theorem storey_one' : Storey 1 = {chiRoot, -chiRoot} := storey_one

/-- The first ceiling is +1 on the root. -/
theorem ceiling_chi : ceiling 0 chiRoot = 1 := by
  simp [ceiling, chiRoot]

/-- The first ceiling is -1 on the opposite root. -/
theorem ceiling_neg_chi : ceiling 0 (-chiRoot) = -1 := by
  simp [ceiling, chiRoot]

/-- The first ceiling is `levelZeroSigns` of `Chi` (same function). -/
theorem levelZero_is_ceiling : levelZeroSigns = ceiling 0 := rfl

/-! ## Counts, shares, mean -/

theorem count_add (s : Run) : countR s + countM s = s.length := by
  unfold countR countM
  induction s with
  | nil => simp
  | cons b t ih => cases b <;> simp [List.count_cons] <;> omega

theorem sum_eq (s : Run) :
    (s.map fun b => ceiling 0 (showRoot b)).sum = (countR s : ℤ) - countM s := by
  unfold countR countM
  induction s with
  | nil => simp
  | cons b t ih =>
    have e : ∀ c : Bool, ceiling 0 (showRoot c) = (if c then (1 : ℤ) else -1) := by
      intro c; cases c <;> simp [showRoot, ceiling_chi, ceiling_neg_chi]
    simp only [List.map_cons, List.sum_cons, e] at ih ⊢
    cases b <;> simp [List.count_cons] at ih ⊢ <;> omega

/-- P1: the two shares add to one (the One), for a run of at least one tick. -/
theorem shares_add (s : Run) (h : s ≠ []) : alpha s + omega s = 1 := by
  have hl : (s.length : ℚ) ≠ 0 := by
    have := List.length_pos_iff.mpr h
    exact_mod_cast this.ne'
  have hc : (countR s : ℚ) + countM s = s.length := by exact_mod_cast count_add s
  unfold alpha omega
  rw [← add_div, add_comm, hc]
  exact div_self hl

/-- The mean of the first ceiling over the run is ω - α. -/
theorem mean_eq (s : Run) : meanCeiling s = omega s - alpha s := by
  unfold meanCeiling omega alpha
  rw [sum_eq, ← sub_div]
  push_cast
  rfl

/-- `4αω = 1 - (ω - α)²`: the shape of `4fb = 1 - v²`. -/
theorem four_alpha_omega (s : Run) (h : s ≠ []) :
    4 * alpha s * omega s = 1 - (omega s - alpha s) ^ 2 := by
  have := shares_add s h
  have h2 : omega s = 1 - alpha s := by linarith
  rw [h2]; ring

/-- The same with the mean of the ceiling. -/
theorem four_alpha_omega_mean (s : Run) (h : s ≠ []) :
    4 * alpha s * omega s = 1 - meanCeiling s ^ 2 := by
  rw [mean_eq]; exact four_alpha_omega s h

/-! ## Swapping the names -/

theorem swap_countR (s : Run) : countR (swapRun s) = countM s := by
  unfold countR countM swapRun
  induction s with
  | nil => simp
  | cons b t ih => cases b <;> simp [List.count_cons] <;> omega

theorem swap_countM (s : Run) : countM (swapRun s) = countR s := by
  unfold countR countM swapRun
  induction s with
  | nil => simp
  | cons b t ih => cases b <;> simp [List.count_cons] <;> omega

theorem swap_length (s : Run) : (swapRun s).length = s.length := by
  simp [swapRun]

theorem swap_omega (s : Run) : omega (swapRun s) = alpha s := by
  unfold omega alpha; rw [swap_countR, swap_length]

theorem swap_alpha (s : Run) : alpha (swapRun s) = omega s := by
  unfold omega alpha; rw [swap_countM, swap_length]

/-- The product of the two shares does not see the names. -/
theorem swap_product (s : Run) : alpha (swapRun s) * omega (swapRun s) = alpha s * omega s := by
  rw [swap_omega, swap_alpha, mul_comm]

/-- The mean changes sign when the names are swapped. -/
theorem swap_mean (s : Run) : meanCeiling (swapRun s) = - meanCeiling s := by
  rw [mean_eq, mean_eq, swap_omega, swap_alpha]; ring

/-- **The product fixes the pair.** For shares adding to one, the product `α·ω` determines the
unordered pair: another pair with the same sum and product is the same pair or its swap. -/
theorem product_determines_pair {a w a' w' : ℚ} (h : a + w = 1) (h' : a' + w' = 1)
    (hp : a * w = a' * w') : (a' = a ∧ w' = w) ∨ (a' = w ∧ w' = a) := by
  have hw : w = 1 - a := by linarith
  have hw' : w' = 1 - a' := by linarith
  subst hw hw'
  have : (a' - a) * (a' - (1 - a)) = 0 := by nlinarith
  rcases mul_eq_zero.mp this with h1 | h1
  · left; constructor <;> linarith
  · right; constructor <;> linarith

/-! ## The numbers of the angle's step -/

/-- At shares 1/3 and 2/3 the product is 2/9. -/
theorem product_third : (1 / 3 : ℚ) * (2 / 3) = 2 / 9 := by norm_num

/-- A run of three ticks, two showing the root, one the opposite, has those shares and product 2/9. -/
theorem run_three :
    omega [true, true, false] = 2 / 3 ∧ alpha [true, true, false] = 1 / 3 ∧
      alpha [true, true, false] * omega [true, true, false] = 2 / 9 := by
  simp [omega, alpha, countR, countM, List.count_cons]
  norm_num

theorem replicate_countR (n : ℕ) : countR (List.replicate n true) = n := by
  unfold countR; induction n with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, List.count_cons, ih]

theorem replicate_countM (n : ℕ) : countM (List.replicate n true) = 0 := by
  unfold countM; induction n with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, List.count_cons, ih]

/-- All ticks show the root: product nought, mean +1. -/
theorem product_all_r (n : ℕ) (hn : 0 < n) :
    alpha (List.replicate n true) * omega (List.replicate n true) = 0 ∧
      meanCeiling (List.replicate n true) = 1 := by
  have hl : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have hm : alpha (List.replicate n true) = 0 := by
    simp [alpha, replicate_countM]
  have ho : omega (List.replicate n true) = 1 := by
    simp [omega, replicate_countR, hl]
  refine ⟨by rw [hm]; ring, ?_⟩
  rw [mean_eq, hm, ho]; ring

/-- All ticks show the opposite: product nought, mean -1 (the swap of the case above). -/
theorem product_all_neg (n : ℕ) (hn : 0 < n) :
    alpha (swapRun (List.replicate n true)) * omega (swapRun (List.replicate n true)) = 0 ∧
      meanCeiling (swapRun (List.replicate n true)) = -1 := by
  obtain ⟨h1, h2⟩ := product_all_r n hn
  refine ⟨by rw [swap_product]; exact h1, ?_⟩
  rw [swap_mean, h2]

/-! ## The total only grows -/

/-- Appending a tick: one longer, exactly one of the two counts one larger. -/
theorem grows_length (s : Run) (b : Bool) : (s ++ [b]).length = s.length + 1 := by
  simp

theorem grows_root (s : Run) :
    countR (s ++ [true]) = countR s + 1 ∧ countM (s ++ [true]) = countM s := by
  simp [countR, countM, List.count_append]

theorem grows_opposite (s : Run) :
    countM (s ++ [false]) = countM s + 1 ∧ countR (s ++ [false]) = countR s := by
  simp [countR, countM, List.count_append]

end Physics.Counts.Zero
