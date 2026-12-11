import TopDown.Statics.Green.GreenLeadingStep

/-!
# Run 968 step 3, part 4 — the tail sums (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** none
**Shows:**
- Formalises top-down statements including φ_intervalIntegrable, quad_comp.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Statics.Green.GreenLeadingTails

open TopDown.Statics.Green.GreenFunction TopDown.Statics.Green.LazyWalk TopDown.Statics.Green.LazyWalkCoins TopDown.Statics.Green.GreenTail TopDown.Statics.Green.GreenSlopeLazy
open TopDown.Statics.Green.GreenThirdOrder TopDown.Statics.Green.GreenTrapezoid TopDown.Statics.Green.GreenSums TopDown.Statics.Green.GreenLeadingStep
open Finset Filter Topology MeasureTheory Set intervalIntegral

noncomputable section

/-- The summed trapezoid bound for `φ_{−a}` from `n₁` on. -/
def Zq (a c : ℝ) (n₁ : ℕ) : ℝ :=
  a * (a + 1) * ((1 + 2 / (n₁ : ℝ)) ^ (a + 2) * (Real.Gamma (a + 1) * c ^ (1 - (a + 2)))) +
    2 * (a + 1) * c * ((1 + 2 / (n₁ : ℝ)) ^ (a + 3) * (Real.Gamma (a + 2) * c ^ (1 - (a + 3)))) +
    c ^ 2 * ((1 + 2 / (n₁ : ℝ)) ^ (a + 4) * (Real.Gamma (a + 3) * c ^ (1 - (a + 4))))

lemma φ_intervalIntegrable (p c : ℝ) {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
    IntervalIntegrable (φ p c) volume u v :=
  ((φ_continuousOn p c).mono (fun _ hs => lt_of_lt_of_le hu hs.1)).intervalIntegrable_of_Icc huv

/-- **One component's tail.** `Σ_{k} g(n₁+k) − ∫_{n₁}^∞ g − g(n₁)/2` is at most `Zq/12`. -/
theorem quad_comp {a c : ℝ} (ha : 1 < a) (hc : 0 < c) {n₁ : ℕ} (hn : 2 ≤ n₁) :
    Summable (fun k : ℕ => φ (-a) c (n₁ + k)) ∧
      |∑' k : ℕ, φ (-a) c (n₁ + k) - φ (-a) c n₁ / 2 - ∫ s in Ioi (n₁ : ℝ), φ (-a) c s| ≤ Zq a c n₁ / 12 := by
  set g := φ (-a) c with hg
  have hn' : (2 : ℝ) ≤ n₁ := by exact_mod_cast hn
  have hn1 : 1 ≤ n₁ := by omega
  obtain ⟨hgs, -⟩ := sum_φ_le ha hc hn
  have hI : IntegrableOn g (Ioi (n₁ : ℝ)) :=
    (integral_φ ha hc).1.mono_set (fun s (hs : (n₁ : ℝ) < s) => lt_trans (by linarith : (0 : ℝ) < n₁) hs)
  -- the cells
  set d : ℕ → ℝ := fun k => (g (n₁ + k) + g (n₁ + k + 1)) / 2 - ∫ s in ((n₁ : ℝ) + k)..((n₁ : ℝ) + k + 1), g s with hd
  set z : ℕ → ℝ := fun k => (a * (a + 1) * ((n₁ : ℝ) + k) ^ (-(a + 2)) * Real.exp (-c / ((n₁ : ℝ) + k + 1)) +
      2 * (a + 1) * c * (((n₁ : ℝ) + k) ^ (-(a + 3)) * Real.exp (-c / ((n₁ : ℝ) + k + 1))) +
      c ^ 2 * (((n₁ : ℝ) + k) ^ (-(a + 4)) * Real.exp (-c / ((n₁ : ℝ) + k + 1)))) / 12 with hz
  have hdz : ∀ k, |d k| ≤ z k := by
    intro k
    have hpos : (0 : ℝ) < (n₁ : ℝ) + k := by positivity
    have h := trap_cell (a := a) (c := c) (by linarith) hc.le hpos
    refine h.trans (le_of_eq ?_)
    simp only [hz, ζ]
    rw [show -a - 2 = -(a + 2) by ring, show -a - 3 = -(a + 3) by ring, show -a - 4 = -(a + 4) by ring]
    ring
  obtain ⟨s2, t2⟩ := sum_ζ_le (q := a + 2) (by linarith) hc hn1
  obtain ⟨s3, t3⟩ := sum_ζ_le (q := a + 3) (by linarith) hc hn1
  obtain ⟨s4, t4⟩ := sum_ζ_le (q := a + 4) (by linarith) hc hn1
  have hzs : Summable z := by
    have := ((s2.mul_left (a * (a + 1))).add (s3.mul_left (2 * (a + 1) * c))).add (s4.mul_left (c ^ 2))
    refine (this.div_const 12).congr (fun k => ?_)
    simp only [hz]; ring
  have hzt : ∑' k, z k ≤ Zq a c n₁ / 12 := by
    have e : ∑' k, z k = (a * (a + 1) * ∑' k : ℕ, ((n₁ : ℝ) + k) ^ (-(a + 2)) * Real.exp (-c / ((n₁ : ℝ) + k + 1)) +
        2 * (a + 1) * c * ∑' k : ℕ, ((n₁ : ℝ) + k) ^ (-(a + 3)) * Real.exp (-c / ((n₁ : ℝ) + k + 1)) +
        c ^ 2 * ∑' k : ℕ, ((n₁ : ℝ) + k) ^ (-(a + 4)) * Real.exp (-c / ((n₁ : ℝ) + k + 1))) / 12 := by
      rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left,
        ← (s2.mul_left _).tsum_add (s3.mul_left _), ← ((s2.mul_left _).add (s3.mul_left _)).tsum_add (s4.mul_left _),
        ← tsum_div_const]
      congr 1; funext k; simp only [hz]; ring
    rw [e]; unfold Zq
    have h2 : 0 ≤ a * (a + 1) := by positivity
    have h3 : 0 ≤ 2 * (a + 1) * c := by positivity
    have h4 : 0 ≤ c ^ 2 := by positivity
    rw [show (1 : ℝ) - (a + 2) = 1 - (a + 2) by rfl] at t2
    have := mul_le_mul_of_nonneg_left t2 h2
    have := mul_le_mul_of_nonneg_left t3 h3
    have := mul_le_mul_of_nonneg_left t4 h4
    rw [show a + 2 - 1 = a + 1 by ring] at *
    rw [show a + 3 - 1 = a + 2 by ring] at *
    rw [show a + 4 - 1 = a + 3 by ring] at *
    apply div_le_div_of_nonneg_right _ (by norm_num)
    linarith
  have hds : Summable d := Summable.of_norm_bounded hzs (fun k => by rw [Real.norm_eq_abs]; exact hdz k)
  -- partial sums telescope
  have hpart : ∀ M : ℕ, ∑ k ∈ range M, d k =
      ∑ k ∈ range M, g (n₁ + k) - g n₁ / 2 + g (n₁ + M) / 2 - ∫ s in (n₁ : ℝ)..((n₁ : ℝ) + M), g s := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [sum_range_succ, ih, sum_range_succ]
      have hii : IntervalIntegrable g volume (n₁ : ℝ) ((n₁ : ℝ) + M) :=
        φ_intervalIntegrable _ _ (by linarith) (by linarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M)])
      have hjj : IntervalIntegrable g volume ((n₁ : ℝ) + M) ((n₁ : ℝ) + M + 1) :=
        φ_intervalIntegrable _ _ (by positivity) (by linarith)
      have hadd := integral_add_adjacent_intervals hii hjj
      simp only [hd]
      push_cast
      rw [show (n₁ : ℝ) + (M + 1) = (n₁ : ℝ) + M + 1 by ring, ← hadd]
      ring
  -- limits
  have L1 : Tendsto (fun M => ∑ k ∈ range M, d k) atTop (𝓝 (∑' k, d k)) := hds.hasSum.tendsto_sum_nat
  have L2 : Tendsto (fun M => ∑ k ∈ range M, g (n₁ + k)) atTop (𝓝 (∑' k : ℕ, g ((n₁ : ℝ) + k))) :=
    hgs.hasSum.tendsto_sum_nat
  have L3 : Tendsto (fun M : ℕ => g (n₁ + M)) atTop (𝓝 0) := hgs.tendsto_atTop_zero
  have L4 : Tendsto (fun M : ℕ => ∫ s in (n₁ : ℝ)..((n₁ : ℝ) + M), g s) atTop (𝓝 (∫ s in Ioi (n₁ : ℝ), g s)) :=
    intervalIntegral_tendsto_integral_Ioi _ hI
      (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop)
  have L5 := ((L2.sub_const (g n₁ / 2)).add (L3.div_const 2)).sub L4
  rw [zero_div, add_zero] at L5
  have heq : ∑' k, d k = ∑' k : ℕ, g ((n₁ : ℝ) + k) - g n₁ / 2 - ∫ s in Ioi (n₁ : ℝ), g s :=
    tendsto_nhds_unique L1 (L5.congr (fun M => (hpart M).symm))
  refine ⟨hgs, ?_⟩
  have hb : |∑' k, d k| ≤ ∑' k, z k := by
    have h1 := norm_tsum_le_tsum_norm hds.norm
    simp only [Real.norm_eq_abs] at h1
    exact h1.trans (Summable.tsum_le_tsum hdz hds.abs hzs)
  calc |∑' k : ℕ, g ((n₁ : ℝ) + k) - g n₁ / 2 - ∫ s in Ioi (n₁ : ℝ), g s| = |∑' k, d k| := by rw [heq]
    _ ≤ ∑' k, z k := hb
    _ ≤ Zq a c n₁ / 12 := hzt

end

end TopDown.Statics.Green.GreenLeadingTails
