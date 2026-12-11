import Physics.Counts.Zero
import TopDown.Statics.Rule.Schwarzschild
import TopDown.Statics.Light.RedshiftAndDelay
import TopDown.Horizon.WaysBalance

/-!
# The rule at rest, one number: carried from a run of the bottom-up construction

**Records:** CRY-051
**Shows:**
- `Tr_eq`, `Hr_eq`, `budget`: `T = 2 alpha`, `H = 2 omega`, `T + H = 2`.
- `perfect_square`: `H^2 - 2u = T^2`, proved from `alpha + omega = 1` (`perfect_square_old` is the old lemma `Hr_sq_sub` at this `u`; both given).
- `clock_eq`, `ruler_eq`: the put-in readings (clock `alpha/omega`, ruler `(2 omega)^2`) are the old `Nr`, `Lr` at this `u`.
- `run_is_schwarzschild`: for `0 < alpha < omega` (that is `0 < u < 2`) both of Schwarzschild's isotropic conditions hold, for any `M > 0`, with `r := M/u` a definition.
- `horizon_run`, `horizon_iff`, `horizon_areal`: the run with no tick (all bits: `alpha = 0`) is exactly `u = 2`. It is OUTSIDE the old range (`u < 2` fails), so `rule_is_schwarzschild` is not applied there; the old `horizon` (the clock stops iff `u = 2`; `R = 2M`) is.
**Does not show:**
- Relies on imported bottom-up and top-down interfaces; does not derive the top-down target premises internally.
**Rests on:** none (mathematics only)
-/

namespace Mixed.Bridge.RuleOnARun

open TopDown.Statics.Rule.Defs TopDown.Statics.Rule.Schwarzschild Physics.Counts.Zero

noncomputable section

/-- **Put in (a normalisation).** The old rule's potential `u`, read off a run: twice the mean of
the first ceiling. -/
def ur (s : Run) : ℝ := ((2 * meanCeiling s : ℚ) : ℝ)

theorem cast_shares (s : Run) (h : s ≠ []) : (alpha s : ℝ) + (omega s : ℝ) = 1 := by
  exact_mod_cast shares_add s h

theorem ur_eq (s : Run) : ur s = 2 * ((omega s : ℝ) - (alpha s : ℝ)) := by
  unfold ur; rw [mean_eq]; push_cast; ring

/-- Swapping the names of tick and bit changes the sign of `u`. -/
theorem ur_swap (s : Run) : ur (swapRun s) = - ur s := by
  unfold ur; rw [swap_mean]; push_cast; ring

/-! ## The budget and the shares -/

theorem Tr_eq (s : Run) (h : s ≠ []) : Tr (ur s) = 2 * (alpha s : ℝ) := by
  have := cast_shares s h
  unfold Tr; rw [ur_eq]; linarith

theorem Hr_eq (s : Run) (h : s ≠ []) : Hr (ur s) = 2 * (omega s : ℝ) := by
  have := cast_shares s h
  unfold Hr; rw [ur_eq]; linarith

/-- The budget: `T + H = 2` (the old `total_uniform`, here from `alpha + omega = 1`). -/
theorem budget (s : Run) (h : s ≠ []) : Tr (ur s) + Hr (ur s) = 2 := by
  rw [Tr_eq s h, Hr_eq s h]; have := cast_shares s h; linarith

/-- Schwarzschild's perfect square from `alpha + omega = 1` alone: `H^2 - 2u = T^2`. -/
theorem perfect_square (s : Run) (h : s ≠ []) :
    Hr (ur s) ^ 2 - 2 * ur s = Tr (ur s) ^ 2 := by
  have h1 := cast_shares s h
  have hw : (omega s : ℝ) = 1 - alpha s := by linarith
  rw [Tr_eq s h, Hr_eq s h, ur_eq, hw]; ring

/-- The old lemma `Hr_sq_sub` at this `u`. -/
theorem perfect_square_old (s : Run) : Hr (ur s) ^ 2 - 2 * ur s = Tr (ur s) ^ 2 :=
  Hr_sq_sub (ur s)

/-! ## The readings -/

theorem clock_eq (s : Run) (h : s ≠ []) (hw : (omega s : ℝ) ≠ 0) :
    Nr (ur s) = (alpha s : ℝ) / omega s := by
  unfold Nr; rw [Tr_eq s h, Hr_eq s h]; field_simp

theorem ruler_eq (s : Run) (h : s ≠ []) : Lr (ur s) = (2 * (omega s : ℝ)) ^ 2 := by
  unfold Lr; rw [Hr_eq s h]

/-! ## Schwarzschild's clock and ruler -/

theorem ur_pos (s : Run) (h : s ≠ []) (hlt : alpha s < omega s) : 0 < ur s := by
  rw [ur_eq]
  have : (alpha s : ℝ) < omega s := by exact_mod_cast hlt
  linarith

theorem ur_lt_two (s : Run) (h : s ≠ []) (ha : 0 < alpha s) : ur s < 2 := by
  have h1 := cast_shares s h
  have : (0 : ℝ) < alpha s := by exact_mod_cast ha
  rw [ur_eq]; linarith

/-- **Schwarzschild at a run.** Some ticks and bits in the majority (`0 < alpha < omega`, that is
`0 < u < 2`): the clock `alpha/omega` and ruler `(2 omega)^2` meet both of Schwarzschild's
isotropic conditions, for any `M > 0` (with `r := M/u`, a definition). -/
theorem run_is_schwarzschild {M : ℝ} (hM : 0 < M) (s : Run) (h : s ≠ [])
    (ha : 0 < alpha s) (hlt : alpha s < omega s) :
    S1 M Nr Lr (ur s) ∧ S2 M Lr (ur s) :=
  rule_is_schwarzschild hM (ur_pos s h hlt) (ur_lt_two s h ha)

/-! ## The horizon: the run with no tick -/

theorem alpha_zero_iff (s : Run) (h : s ≠ []) : alpha s = 0 ↔ countM s = 0 := by
  have hl : (s.length : ℚ) ≠ 0 := by
    have := List.length_pos_iff.mpr h
    exact_mod_cast this.ne'
  unfold alpha
  rw [div_eq_zero_iff]
  constructor
  · rintro (h0 | h0)
    · exact_mod_cast h0
    · exact absurd h0 hl
  · intro h0; left; exact_mod_cast h0

/-- The run with no tick (no entry showing the opposite: all bits) is `u = 2`. It is outside the
old range `u < 2`; there the clock is nought. -/
theorem horizon_run (s : Run) (h : s ≠ []) (h0 : countM s = 0) :
    alpha s = 0 ∧ omega s = 1 ∧ ur s = 2 ∧ Nr (ur s) = 0 ∧ ¬ ur s < 2 := by
  have ha : alpha s = 0 := (alpha_zero_iff s h).mpr h0
  have h1 := cast_shares s h
  have ha' : (alpha s : ℝ) = 0 := by exact_mod_cast ha
  have hw : (omega s : ℝ) = 1 := by linarith
  have hu : ur s = 2 := by rw [ur_eq, hw, ha']; norm_num
  refine ⟨ha, by exact_mod_cast hw, hu, ?_, by rw [hu]; exact lt_irrefl _⟩
  unfold Nr; rw [Tr_eq s h, ha']; simp

/-- For `u > 0` the clock stops exactly at the run with no tick (the old `horizon`). -/
theorem horizon_iff (s : Run) (h : s ≠ []) (hu : 0 < ur s) :
    Nr (ur s) = 0 ↔ countM s = 0 := by
  rw [(horizon (M := 0)).1 (ur s) hu, ← alpha_zero_iff s h, ur_eq]
  have h1 := cast_shares s h
  constructor
  · intro e
    have : (alpha s : ℝ) = 0 := by linarith
    exact_mod_cast this
  · intro e
    have : (alpha s : ℝ) = 0 := by exact_mod_cast e
    linarith

/-- At the run with no tick the areal radius `R = (M/u) L` is `2M` (the old `horizon`, second
half). `M` is put in. -/
theorem horizon_areal (M : ℝ) (s : Run) (h : s ≠ []) (h0 : countM s = 0) :
    M / ur s * Lr (ur s) = 2 * M := by
  obtain ⟨-, -, hu, -⟩ := horizon_run s h h0
  rw [hu]; exact (horizon (M := M)).2

/-! ## Redshift: a ratio of two runs' clocks -/

/-- Two runs, one phase per step `E` at both: the frequencies are in the inverse ratio of the
clocks (old `redshift`, `redshift_shares`). -/
theorem redshift_two_runs (E : ℝ) (sA sB : Run) (hA : sA ≠ []) (hB : sB ≠ []) (hE : E ≠ 0)
    (a1 : (alpha sA : ℝ) ≠ 0) (w1 : (omega sA : ℝ) ≠ 0)
    (a2 : (alpha sB : ℝ) ≠ 0) (w2 : (omega sB : ℝ) ≠ 0) :
    (E / Nr (ur sA)) / (E / Nr (ur sB)) = Nr (ur sB) / Nr (ur sA) ∧
      (E / Nr (ur sA)) / (E / Nr (ur sB)) =
        ((alpha sB : ℝ) * omega sA) / ((alpha sA : ℝ) * omega sB) := by
  have cA := clock_eq sA hA w1
  have cB := clock_eq sB hB w2
  have nA : Nr (ur sA) ≠ 0 := by rw [cA]; exact div_ne_zero a1 w1
  have nB : Nr (ur sB) ≠ 0 := by rw [cB]; exact div_ne_zero a2 w2
  refine ⟨TopDown.Statics.Light.RedshiftAndDelay.redshift E _ _ hE nA nB, ?_⟩
  rw [cA, cB]
  exact TopDown.Statics.Light.RedshiftAndDelay.redshift_shares E _ _ _ _ hE a1 w1 a2 w2

/-- Round one body of mass `M` (put in), two runs placed at `r := M/u`: the squared frequency
ratio is Schwarzschild's `(1 - 2M/R_B)/(1 - 2M/R_A)`, with `R = (M/u) L` (old
`redshift_schwarzschild`). The runs need `0 < alpha < omega`. -/
theorem redshift_schwarzschild_runs {M : ℝ} (hM : 0 < M) (E : ℝ) (sA sB : Run)
    (hA : sA ≠ []) (hB : sB ≠ []) (hE : E ≠ 0)
    (aA : 0 < alpha sA) (lA : alpha sA < omega sA)
    (aB : 0 < alpha sB) (lB : alpha sB < omega sB) :
    ((E / Nr (ur sA)) / (E / Nr (ur sB))) ^ 2 =
      (1 - 2 * M / (M / ur sB * Lr (ur sB))) / (1 - 2 * M / (M / ur sA * Lr (ur sA))) := by
  have wA : (omega sA : ℝ) ≠ 0 := by
    have : (0 : ℚ) < omega sA := lt_trans aA lA
    exact_mod_cast this.ne'
  have wB : (omega sB : ℝ) ≠ 0 := by
    have : (0 : ℚ) < omega sB := lt_trans aB lB
    exact_mod_cast this.ne'
  have a1 : (alpha sA : ℝ) ≠ 0 := by exact_mod_cast aA.ne'
  have a2 : (alpha sB : ℝ) ≠ 0 := by exact_mod_cast aB.ne'
  have nA : Nr (ur sA) ≠ 0 := by rw [clock_eq sA hA wA]; exact div_ne_zero a1 wA
  have nB : Nr (ur sB) ≠ 0 := by rw [clock_eq sB hB wB]; exact div_ne_zero a2 wB
  exact TopDown.Statics.Light.RedshiftAndDelay.redshift_schwarzschild E _ _ M _ _ hE nA nB
    (run_is_schwarzschild hM sA hA aA lA).1 (run_is_schwarzschild hM sB hB aB lB).1

/-! ## Tolman: temperature times clock is one -/

/-- Temperature (bits over ticks) times clock is one, for every run with both shares nonzero. -/
theorem tolman_run (s : Run) (h : s ≠ []) (ha : (alpha s : ℝ) ≠ 0) (hw : (omega s : ℝ) ≠ 0) :
    TopDown.Horizon.HorizonCells.temp (alpha s : ℝ) (omega s : ℝ) * Nr (ur s) = 1 := by
  rw [clock_eq s h hw]; exact TopDown.Horizon.WaysBalance.temp_clock_one _ _ ha hw

/-- Any two runs: temperature times clock is the same (old `two_cells_alike`). -/
theorem tolman_two_runs (sA sB : Run) (hA : sA ≠ []) (hB : sB ≠ [])
    (a1 : (alpha sA : ℝ) ≠ 0) (w1 : (omega sA : ℝ) ≠ 0)
    (a2 : (alpha sB : ℝ) ≠ 0) (w2 : (omega sB : ℝ) ≠ 0) :
    TopDown.Horizon.HorizonCells.temp (alpha sA : ℝ) (omega sA : ℝ) * Nr (ur sA) =
      TopDown.Horizon.HorizonCells.temp (alpha sB : ℝ) (omega sB : ℝ) * Nr (ur sB) := by
  rw [tolman_run sA hA a1 w1, tolman_run sB hB a2 w2]

end

end Mixed.Bridge.RuleOnARun
