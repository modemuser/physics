import Mathlib

/-!
# The race with any number of outcomes, ties discarded (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** QUA-024
**Shows:**
- Formalises top-down statements including pattern_sum, pattern_nonneg, sole_nonneg, decided_le_one, win_hasSum, sole_eq_odds.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Quantum.RaceManyOutcomes

open Finset Filter Topology

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Chance that exactly the outcomes in `S` fire in one step (independent fires). -/
def pattern (p : ι → ℝ) (S : Finset ι) : ℝ := (∏ i ∈ S, p i) * ∏ i ∈ Sᶜ, (1 - p i)

/-- The fire patterns exhaust a step. -/
theorem pattern_sum (p : ι → ℝ) : ∑ S : Finset ι, pattern p S = 1 := by
  have h := Finset.prod_add p (fun i => 1 - p i) (univ : Finset ι)
  simp only [add_sub_cancel, prod_const_one, powerset_univ] at h
  rw [h]
  exact sum_congr rfl fun S _ => by rw [pattern, compl_eq_univ_sdiff]

theorem pattern_nonneg {p : ι → ℝ} (h0 : ∀ i, 0 ≤ p i) (h1 : ∀ i, p i ≤ 1) (S : Finset ι) :
    0 ≤ pattern p S :=
  mul_nonneg (prod_nonneg fun i _ => h0 i) (prod_nonneg fun i _ => by linarith [h1 i])

/-- Chance that outcome `i` fires alone in one step. -/
def sole (p : ι → ℝ) (i : ι) : ℝ := pattern p {i}

/-- Chance that a step is decided (exactly one outcome fires). -/
def decided (p : ι → ℝ) : ℝ := ∑ i, sole p i

theorem sole_nonneg {p : ι → ℝ} (h0 : ∀ i, 0 ≤ p i) (h1 : ∀ i, p i ≤ 1) (i : ι) : 0 ≤ sole p i :=
  pattern_nonneg h0 h1 _

theorem decided_le_one {p : ι → ℝ} (h0 : ∀ i, 0 ≤ p i) (h1 : ∀ i, p i ≤ 1) : decided p ≤ 1 := by
  have hinj : Function.Injective (fun i : ι => ({i} : Finset ι)) := fun _ _ h => by simpa using h
  have h : decided p = ∑ S ∈ univ.image (fun i : ι => ({i} : Finset ι)), pattern p S := by
    rw [sum_image fun a _ b _ hab => hinj hab]; rfl
  rw [h, ← pattern_sum p]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun S _ _ => pattern_nonneg h0 h1 S

/-- **The winner.** Outcome `i` wins after `n` discarded steps with chance
`(1 − decided)ⁿ · sole i`; summed over `n` this is `sole i / decided`. -/
theorem win_hasSum {p : ι → ℝ} (h0 : ∀ i, 0 ≤ p i) (h1 : ∀ i, p i ≤ 1) (hD : 0 < decided p)
    (i : ι) : HasSum (fun n : ℕ => (1 - decided p) ^ n * sole p i) (sole p i / decided p) := by
  have hr0 : 0 ≤ 1 - decided p := by linarith [decided_le_one h0 h1]
  have hr1 : 1 - decided p < 1 := by linarith
  have h := (hasSum_geometric_of_lt_one hr0 hr1).mul_right (sole p i)
  convert h using 1
  rw [sub_sub_cancel, div_eq_inv_mul]

/-- The odds of a per-step chance. -/
def odds (p : ι → ℝ) (i : ι) : ℝ := p i / (1 - p i)

theorem sole_eq_odds {p : ι → ℝ} (h1 : ∀ i, p i < 1) (i : ι) :
    sole p i = odds p i * ∏ j, (1 - p j) := by
  have hi : 1 - p i ≠ 0 := by linarith [h1 i]
  rw [Fintype.prod_eq_mul_prod_compl i, sole, pattern, prod_singleton, odds]
  field_simp

/-- **Exact law of the winner**: the odds, normalised. -/
theorem win_eq_odds {p : ι → ℝ} (h1 : ∀ i, p i < 1) (i : ι) :
    sole p i / decided p = odds p i / ∑ j, odds p j := by
  have hP : (∏ j, (1 - p j)) ≠ 0 := prod_ne_zero_iff.mpr fun j _ => by linarith [h1 j]
  have hD : decided p = (∑ j, odds p j) * ∏ j, (1 - p j) := by
    rw [decided, sum_mul]; exact sum_congr rfl fun j _ => sole_eq_odds h1 j
  rw [hD, sole_eq_odds h1 i, mul_div_mul_right _ _ hP]

omit [Fintype ι] [DecidableEq ι] in
/-- With firing chance `1 − exp(−x)` the odds are `exp x − 1`. -/
theorem odds_exp (x : ι → ℝ) (i : ι) :
    odds (fun j => 1 - Real.exp (-x j)) i = Real.exp (x i) - 1 := by
  have he : Real.exp (-x i) ≠ 0 := (Real.exp_pos _).ne'
  rw [odds, sub_sub_cancel, Real.exp_neg]
  have hx : Real.exp (x i) ≠ 0 := (Real.exp_pos _).ne'
  field_simp

/-- **The race of the paper, exactly.** Weights `w i ≥ 0`, not all zero, `T > 0`; outcome `i` fires
per step with chance `1 − exp(−w i / T)`; ties are discarded. Then the chances of "`i` wins after
`n` discarded steps" sum to `(exp(w i/T) − 1) / ∑ j, (exp(w j/T) − 1)`. -/
theorem race_many_exact {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) {i₀ : ι} (hpos : 0 < w i₀) {T : ℝ}
    (hT : 0 < T) (i : ι) :
    let p : ι → ℝ := fun j => 1 - Real.exp (-(w j / T))
    HasSum (fun n : ℕ => (1 - decided p) ^ n * sole p i)
      ((Real.exp (w i / T) - 1) / ∑ j, (Real.exp (w j / T) - 1)) := by
  intro p
  have hx : ∀ j, 0 ≤ w j / T := fun j => div_nonneg (hw j) hT.le
  have h0 : ∀ j, 0 ≤ p j := fun j => by
    have : Real.exp (-(w j / T)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hx j])
    simp only [p]; linarith
  have h1 : ∀ j, p j < 1 := fun j => by
    have := Real.exp_pos (-(w j / T)); simp only [p]; linarith
  have hodds : ∀ j, odds p j = Real.exp (w j / T) - 1 := fun j => odds_exp (fun j => w j / T) j
  have hoddsnn : ∀ j, 0 ≤ odds p j := fun j => by
    rw [hodds]; linarith [Real.one_le_exp (hx j)]
  have hoddspos : 0 < odds p i₀ := by
    rw [hodds]; linarith [Real.one_lt_exp_iff.mpr (div_pos hpos hT)]
  have hsum : 0 < ∑ j, odds p j :=
    lt_of_lt_of_le hoddspos (single_le_sum (fun j _ => hoddsnn j) (mem_univ i₀))
  have hP : 0 < ∏ j, (1 - p j) := prod_pos fun j _ => by linarith [h1 j]
  have hD : 0 < decided p := by
    have : decided p = (∑ j, odds p j) * ∏ j, (1 - p j) := by
      rw [decided, sum_mul]; exact sum_congr rfl fun j _ => sole_eq_odds h1 j
    rw [this]; positivity
  have h := win_hasSum h0 (fun j => (h1 j).le) hD i
  rw [win_eq_odds h1 i] at h
  simp_rw [hodds] at h
  exact h

/-- `T·(exp(w/T) − 1) → w` as `T → ∞`. -/
theorem scaled_odds_tendsto (w : ℝ) :
    Tendsto (fun T : ℝ => T * (Real.exp (w / T) - 1)) atTop (𝓝 w) := by
  have hd : HasDerivAt (fun ε : ℝ => Real.exp (w * ε)) w 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).const_mul w).exp
    simpa using h
  have hs := hd.tendsto_slope_zero
  have hinv : Tendsto (fun T : ℝ => T⁻¹) atTop (𝓝[≠] 0) :=
    tendsto_inv_atTop_nhdsGT_zero.mono_right
      (nhdsWithin_mono _ fun x hx => (Set.mem_Ioi.mp hx).ne')
  refine (hs.comp hinv).congr fun T => ?_
  simp [div_eq_mul_inv]

omit [DecidableEq ι] in
/-- **Small-step limit.** As `T → ∞` the exact law tends to `w i / ∑ j, w j`: rates become
frequencies. -/
theorem race_many_limit {w : ι → ℝ} (hsum : (∑ j, w j) ≠ 0) (i : ι) :
    Tendsto (fun T : ℝ => (Real.exp (w i / T) - 1) / ∑ j, (Real.exp (w j / T) - 1)) atTop
      (𝓝 (w i / ∑ j, w j)) := by
  have hnum := scaled_odds_tendsto (w i)
  have hden : Tendsto (fun T : ℝ => ∑ j, T * (Real.exp (w j / T) - 1)) atTop (𝓝 (∑ j, w j)) :=
    tendsto_finsetSum _ fun j _ => scaled_odds_tendsto (w j)
  refine (hnum.div hden hsum).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  simp only [Pi.div_apply]
  rw [← mul_sum, mul_div_mul_left _ _ hT.ne']

end

end TopDown.Quantum.RaceManyOutcomes
