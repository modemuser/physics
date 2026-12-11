import TopDown.Horizon.WallTape

/-!
# The race and the tape: when does "the wall is memory" keep Born? (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** WAL-131
**Shows:**
- (a) Recording changes no chance, in this model. `tape_changes_no_chance`: for any measure on the starts (the world's seed may sit inside the state, as in run 543), every event about the inside has the same measure with and without the tape.
- (b) A feedback rule, by hand and by formula. The setting is described, not built: two outcomes with Born chances `p`, `1 − p`; a tape entry scales the last winner's rate by `1 − m` (`m` the knob; `m = 1`: cannot win twice in a row; `m < 0`: the winner is favoured).
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Quantum.RaceAndTape

open MeasureTheory Filter Topology Finset TopDown.Horizon.WallTape

/-! ## (a) Recording changes no chance -/

section Record

variable {S E : Type*} [MeasurableSpace S]

/-- **(a)** Every event about the inside has the same measure with the tape and without it. A set
equality that follows from `inside_alone`: the step takes no tape, so the tape cannot matter. -/
theorem tape_changes_no_chance (μ : Measure S) (step : S → S × E) (t : Tape E) (n : ℕ)
    (P : S → Prop) :
    μ {s | P (wallRun step n (s, t)).1} = μ {s | P ((inner step)^[n] s)} := by
  simp_rw [inside_alone]

/-- **(a)** The law of the tape is the law of what the inside run alone throws away. -/
theorem tape_law_is_written_law (μ : Measure S) (step : S → S × E) (t : Tape E) (n : ℕ)
    (L : Tape E) :
    μ {s | (wallRun step n (s, t)).2 = L} = μ {s | written step s n ++ t = L} := by
  simp_rw [tape_is_worked_out]

omit [MeasurableSpace S] in
/-- **(a)** The newest entry is the discard of the inside run alone. -/
theorem newest_entry (step : S → S × E) (s : S) (t : Tape E) (n : ℕ) :
    (wallRun step (n + 1) (s, t)).2.head? = some (discard step ((inner step)^[n] s)) := by
  rw [tape_is_worked_out]; rfl

end Record

/-! ## (b) A tape that feeds back -/

section Feedback

/-- From last winner 2 to winner 1: outcome 2's rate scaled by `1 − m`. -/
noncomputable def stay12 (p m : ℝ) : ℝ := p / (1 - (1 - p) * m)

/-- From last winner 1 to winner 2: outcome 1's rate scaled by `1 − m`. -/
noncomputable def go21 (p m : ℝ) : ℝ := (1 - p) / (1 - p * m)

/-- The formula for the long-run share of outcome 1 in the feedback race (by hand; see the header). -/
noncomputable def fbShare (p m : ℝ) : ℝ := p * (1 - p * m) / (1 - m * (p ^ 2 + (1 - p) ^ 2))

variable {p m : ℝ}

lemma den1 (hp0 : 0 < p) (hp1 : p < 1) (hm : m ≤ 1) : 0 < 1 - p * m := by
  rcases le_or_gt 0 m with h | h <;> nlinarith

lemma den2 (hp0 : 0 < p) (hp1 : p < 1) (hm : m ≤ 1) : 0 < 1 - (1 - p) * m := by
  rcases le_or_gt 0 m with h | h <;> nlinarith

lemma denD (hp0 : 0 < p) (hp1 : p < 1) (hm : m ≤ 1) : 0 < 1 - m * (p ^ 2 + (1 - p) ^ 2) := by
  have hq : p ^ 2 + (1 - p) ^ 2 < 1 := by nlinarith
  have hq0 : 0 < p ^ 2 + (1 - p) ^ 2 := by nlinarith
  rcases le_or_gt 0 m with h | h <;> nlinarith

/-- **(b)** The balance equation of the two-state chain for `fbShare`: flow 1 → 2 equals flow
2 → 1. That the chain is the feedback race, and that this is its long-run share, is by hand. -/
theorem fb_stationary (hp0 : 0 < p) (hp1 : p < 1) (hm : m ≤ 1) :
    fbShare p m * go21 p m = (1 - fbShare p m) * stay12 p m := by
  have h1 := den1 hp0 hp1 hm; have h2 := den2 hp0 hp1 hm; have hD := denD hp0 hp1 hm
  have h2' : 1 + p * m - m ≠ 0 := by nlinarith
  have hD' : 1 - m * (p ^ 2 + (1 - p) ^ 2) ≠ 0 := hD.ne'
  unfold fbShare go21 stay12
  rw [div_mul_div_comm, one_sub_div hD', div_mul_div_comm, div_eq_div_iff (by positivity)
    (mul_ne_zero hD' h2.ne')]
  ring

/-- **(b)** Distance from Born. -/
theorem fb_sub_born (hp0 : 0 < p) (hp1 : p < 1) (hm : m ≤ 1) :
    fbShare p m - p = p * m * (2 * p - 1) * (p - 1) / (1 - m * (p ^ 2 + (1 - p) ^ 2)) := by
  have hD := denD hp0 hp1 hm
  unfold fbShare; field_simp; ring

/-- **(b)** Distance from one half. -/
theorem fb_sub_half (hp0 : 0 < p) (hp1 : p < 1) (hm : m ≤ 1) :
    fbShare p m - 1 / 2 = (2 * p - 1) * (1 - m) / (2 * (1 - m * (p ^ 2 + (1 - p) ^ 2))) := by
  have hD := denD hp0 hp1 hm
  unfold fbShare; field_simp; ring

/-- **(b)** The share is Born exactly when the knob is off or the two chances are equal. -/
theorem fb_born_iff (hp0 : 0 < p) (hp1 : p < 1) (hm : m ≤ 1) :
    fbShare p m = p ↔ m = 0 ∨ p = 1 / 2 := by
  have hD := denD hp0 hp1 hm
  rw [← sub_eq_zero, fb_sub_born hp0 hp1 hm, div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · rcases mul_eq_zero.mp h with h | h
      · rcases mul_eq_zero.mp h with h | h
        · rcases mul_eq_zero.mp h with h | h
          · exact absurd h hp0.ne'
          · exact Or.inl h
        · right; linarith
      · exact absurd h (by linarith)
    · exact absurd h hD.ne'
  · rintro (h | h)
    · left; rw [h]; ring
    · left; rw [h]; ring

/-- **(b)** A tape that bars the last winner (`0 < m ≤ 1`) pulls the bright share towards one
half: it lies in `[1/2, p)`. -/
theorem fb_pulls_to_half (hp : 1 / 2 < p) (hp1 : p < 1) (hm0 : 0 < m) (hm : m ≤ 1) :
    1 / 2 ≤ fbShare p m ∧ fbShare p m < p := by
  have hp0 : 0 < p := by linarith
  have hD := denD hp0 hp1 hm
  constructor
  · have h := fb_sub_half hp0 hp1 hm
    have : 0 ≤ (2 * p - 1) * (1 - m) / (2 * (1 - m * (p ^ 2 + (1 - p) ^ 2))) :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    linarith
  · have h := fb_sub_born hp0 hp1 hm
    have : p * m * (2 * p - 1) * (p - 1) / (1 - m * (p ^ 2 + (1 - p) ^ 2)) < 0 :=
      div_neg_of_neg_of_pos
        (mul_neg_of_pos_of_neg (mul_pos (mul_pos hp0 hm0) (by linarith)) (by linarith)) hD
    linarith

/-- **(b)** A tape that favours the last winner (`m < 0`) pushes the bright share above Born. -/
theorem fb_pushes_from_half (hp : 1 / 2 < p) (hp1 : p < 1) (hm0 : m < 0) :
    p < fbShare p m := by
  have hp0 : 0 < p := by linarith
  have hm : m ≤ 1 := by linarith
  have hD := denD hp0 hp1 hm
  have h := fb_sub_born hp0 hp1 hm
  have : 0 < p * m * (2 * p - 1) * (p - 1) / (1 - m * (p ^ 2 + (1 - p) ^ 2)) :=
    div_pos (mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hp0 hm0)
      (by linarith)) (by linarith)) hD
  linarith

/-- `m = 1` (cannot win twice in a row): the share is one half, whatever `p`. -/
theorem fb_no_twice (hp0 : 0 < p) (hp1 : p < 1) : fbShare p 1 = 1 / 2 := by
  have h := fb_sub_half hp0 hp1 le_rfl
  simp only [sub_self, mul_zero, zero_div] at h
  linarith

end Feedback

/-! ## (c) Clocks with memory: uniform thresholds -/

section Uniform

/-- **(c)** `∫₀¹ min(1, k y) dy = 1 − 1/(2k)` for `k ≥ 1`: the bright clock's chance to win with
uniform thresholds and rate ratio `k` (the Fubini step is by hand). -/
theorem uniform_race_integral {k : ℝ} (hk : 1 ≤ k) :
    ∫ y in (0 : ℝ)..1, min 1 (k * y) = 1 - 1 / (2 * k) := by
  have hk0 : 0 < k := by linarith
  have hc : Continuous (fun y : ℝ => min 1 (k * y)) := continuous_const.min (continuous_const.mul continuous_id)
  have hb : 0 ≤ 1 / k := by positivity
  have hb1 : 1 / k ≤ 1 := by rw [div_le_one hk0]; exact hk
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 1 / k)
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  have e1 : ∫ y in (0 : ℝ)..1 / k, min 1 (k * y) = ∫ y in (0 : ℝ)..1 / k, k * y := by
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [Set.uIcc_of_le hb] at hy
    have : k * y ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hy.2 hk0.le
      rwa [mul_one_div_cancel hk0.ne'] at this
    simp [min_eq_right this]
  have e2 : ∫ y in (1 / k)..1, min 1 (k * y) = ∫ _ in (1 / k)..1, (1 : ℝ) := by
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [Set.uIcc_of_le hb1] at hy
    have : 1 ≤ k * y := by
      have := mul_le_mul_of_nonneg_left hy.1 hk0.le
      rwa [mul_one_div_cancel hk0.ne'] at this
    simp [min_eq_left this]
  rw [e1, e2, intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const]
  have hk' : k ≠ 0 := hk0.ne'
  simp only [smul_eq_mul, mul_one]
  field_simp
  ring

/-- **(c)** With uniform thresholds the dim clock wins with `r₂/(2r₁)`, less than Born's
`r₂/(r₁ + r₂)` when `r₂ < r₁`. -/
theorem uniform_dim_below_born {r₁ r₂ : ℝ} (h2 : 0 < r₂) (h12 : r₂ < r₁) :
    r₂ / (2 * r₁) < r₂ / (r₁ + r₂) := by
  apply div_lt_div_of_pos_left h2 (by linarith) (by linarith)

end Uniform

/-! ## (d) The wall keeps its heat: Born frequencies without randomness -/

section Carried

variable {ι : Type*} [Fintype ι]

/-- **(d)** Detector `i` has fired `⌊rᵢ t⌋` times by time `t`; the share of its clicks tends to
`rᵢ/∑ rⱼ`. -/
theorem carried_heat_shares (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i) (hsum : (∑ j, r j) ≠ 0) (i : ι) :
    Tendsto (fun t : ℝ => (⌊r i * t⌋₊ : ℝ) / ∑ j, (⌊r j * t⌋₊ : ℝ)) atTop
      (𝓝 (r i / ∑ j, r j)) := by
  have hnum := tendsto_nat_floor_mul_div_atTop (hr i)
  have hden : Tendsto (fun t : ℝ => ∑ j, (⌊r j * t⌋₊ : ℝ) / t) atTop (𝓝 (∑ j, r j)) :=
    tendsto_finsetSum _ fun j _ => tendsto_nat_floor_mul_div_atTop (hr j)
  refine (hnum.div hden hsum).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  simp only [Pi.div_apply]
  rw [← Finset.sum_div, div_div_div_cancel_right₀ ht.ne']

end Carried

end TopDown.Quantum.RaceAndTape
