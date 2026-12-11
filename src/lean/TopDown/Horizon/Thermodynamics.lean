import Mathlib

/-!
# Heat, entropy and temperature in the two shares (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** WAL-008, WAL-011, WAL-013, WAL-015, WAL-038
**Shows:**
- Formalises top-down statements including entropy_slope, entropy_slope_is_potential, clock_is_exp_slope, entropy_flat_is_one_bit, entropy_le_one_bit, tolman_balance.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
- Before using 'temperature' say which weight is meant. The older theorems are kept and marked (25 Nov); that (ii) is exactly N^q is not proven (only for large counts).
**Rests on:** none (mathematics only)
-/

namespace TopDown.Horizon.Thermodynamics

open Real

/-- The slope of the entropy of a draw in the share of bits. -/
theorem entropy_slope (ω : ℝ) (h0 : ω ≠ 0) (h1 : ω ≠ 1) :
    HasDerivAt binEntropy (log (1 - ω) - log ω) ω :=
  hasDerivAt_binEntropy h0 h1

/-- With `α = 1 − ω` that slope is the potential `ln (α/ω)`. -/
theorem entropy_slope_is_potential (α ω : ℝ) (hα : 0 < α) (hω : 0 < ω) (hb : α + ω = 1) :
    log (1 - ω) - log ω = log (α / ω) := by
  rw [show 1 - ω = α by linarith, log_div hα.ne' hω.ne']

/-- The clock is the exponential of the entropy's slope. -/
theorem clock_is_exp_slope (α ω : ℝ) (hα : 0 < α) (hω : 0 < ω) :
    α / ω = exp (log α - log ω) := by
  rw [← log_div hα.ne' hω.ne', exp_log (div_pos hα hω)]

/-- Far from matter a draw holds exactly one bit. -/
theorem entropy_flat_is_one_bit : binEntropy 2⁻¹ = log 2 := binEntropy_two_inv

/-- And nowhere more. -/
theorem entropy_le_one_bit (ω : ℝ) : binEntropy ω ≤ log 2 := binEntropy_le_log_two

/-- **Balance by light.** Two cells read one phase per step `E` as the frequencies `E ω/α`. Their
weights `exp(−f/T)` agree exactly when `T α/ω` is the same at both. -/
theorem tolman_balance (E αA ωA αB ωB TA TB : ℝ) (hE : E ≠ 0) (h1 : αA ≠ 0) (h2 : ωA ≠ 0)
    (h3 : αB ≠ 0) (h4 : ωB ≠ 0) (hA : TA ≠ 0) (hB : TB ≠ 0) :
    exp (-(E * ωA / αA) / TA) = exp (-(E * ωB / αB) / TB) ↔ TA * αA / ωA = TB * αB / ωB := by
  rw [exp_eq_exp]
  constructor
  · intro h
    field_simp at h ⊢
    linarith
  · intro h
    field_simp at h ⊢
    linarith

/-- **Boltzmann's counting, exact.** -/
theorem boltzmann_step (n m : ℕ) : n.choose (m + 1) * (m + 1) = n.choose m * (n - m) :=
  Nat.choose_succ_right_eq n m

/-- Marking one more tick changes the number of ways by ticks over bits-plus-one. -/
theorem boltzmann_ratio (n m : ℕ) (hm : m < n) :
    (n.choose (m + 1) : ℝ) / (n.choose m : ℝ) = ((n : ℝ) - m) / ((m : ℝ) + 1) := by
  have h := boltzmann_step n m
  have hc : (n.choose m : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hm.le).ne'
  have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
  have h' : (n.choose (m + 1) : ℝ) * ((m : ℝ) + 1) = (n.choose m : ℝ) * ((n : ℝ) - m) := by
    have := congrArg (fun x : ℕ => (x : ℝ)) h
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at this
    rw [this, Nat.cast_sub hm.le]
  field_simp
  linarith

/-- **The entropy of a cell,** if its bits were made on the spot: slope the clock. -/
theorem entropy_of_cell (ω : ℝ) (hω : ω ≠ 0) :
    HasDerivAt (fun x : ℝ => log (2 * x) - x) ((1 - ω) / ω) ω := by
  have h1 : HasDerivAt (fun x : ℝ => 2 * x) 2 ω := by
    simpa using (hasDerivAt_id ω).const_mul (2 : ℝ)
  have h2 := h1.log (by positivity : (2 : ℝ) * ω ≠ 0)
  have h3 := h2.sub (hasDerivAt_id ω)
  convert h3 using 1
  · rfl
  · field_simp

/-- Nothing in flat space. -/
theorem entropy_of_cell_flat : log (2 * (1 / 2 : ℝ)) - 1 / 2 + 1 / 2 = 0 := by norm_num

/-- `ln 2 − ½` at a wall. -/
theorem entropy_of_cell_wall : log (2 * (1 : ℝ)) - 1 + 1 / 2 = log 2 - 1 / 2 := by
  rw [mul_one]; ring

/-- In Einstein's letters: half the logarithm of the ruler less a quarter of the field. -/
theorem entropy_in_einstein (ω : ℝ) (_hω : 0 < ω) :
    log (2 * ω) - ω + 1 / 2 = 1 / 2 * log ((2 * ω) ^ 2) - (2 * (ω - (1 - ω))) / 4 := by
  rw [log_pow]; push_cast; ring

/-- For one more bit: the entropy of heat changes by the exponential of what Boltzmann's does. -/
theorem two_slopes (α ω : ℝ) (hα : 0 < α) (hω : 0 < ω) : exp (log (α / ω)) = α / ω :=
  exp_log (div_pos hα hω)

/-- The shares are Fermi's function of the potential. -/
theorem bits_fermi (α ω : ℝ) (hα : 0 < α) (hω : 0 < ω) (hb : α + ω = 1) :
    ω = 1 / (1 + exp (log (α / ω))) ∧ α = 1 / (1 + exp (-log (α / ω))) := by
  rw [exp_neg, exp_log (div_pos hα hω)]
  constructor
  · field_simp; linarith
  · field_simp; linarith

/-- Shannon's entropy in the potential. -/
theorem shannon_link (α ω : ℝ) (hα : 0 < α) (hω : 0 < ω) (hb : α + ω = 1) :
    binEntropy ω = -log ω - α * log (α / ω) := by
  have h1 : 1 - ω = α := by linarith
  rw [binEntropy, h1, log_inv, log_inv, log_div hα.ne' hω.ne']
  have : ω = 1 - α := by linarith
  rw [this]; ring

/-- **The ruler is information.** -/
theorem ruler_is_information (α ω : ℝ) (hα : 0 < α) (hω : 0 < ω) (hb : α + ω = 1) :
    log (2 * ω) = (log 2 - binEntropy ω) + α * log (ω / α) := by
  rw [shannon_link α ω hα hω hb, log_mul (by norm_num) hω.ne', log_div hα.ne' hω.ne',
    log_div hω.ne' hα.ne']
  ring

/-- **The two entropies linked.** -/
theorem two_entropies_linked (α ω : ℝ) (hα : 0 < α) (hω : 0 < ω) (hb : α + ω = 1) :
    (log (2 * ω) - ω + 1 / 2) + (ω - 1 / 2) = (log 2 - binEntropy ω) + α * log (ω / α) := by
  rw [← ruler_is_information α ω hα hω hb]; ring

/-- A bit made at the clock `N` and carried out to flat space. -/
theorem carried_out (N : ℝ) : log N + (log 1 - log N) = 0 ∧ N + (1 - N) = 1 := by
  rw [log_one]; constructor <;> ring

/-- A bit moved from the clock `NA` to the clock `NB`. -/
theorem moved_bit (q NA NB Tfar : ℝ) (hA : 0 < NA) (hB : 0 < NB) (_hT : Tfar ≠ 0) :
    q * NB / Tfar - q * NA / Tfar = q * (NB - NA) / Tfar ∧ log NB - log NA = log (NB / NA) := by
  refine ⟨by ring, (log_div hB.ne' hA.ne').symm⟩

/-- **The count of bits is the whole.** -/
theorem count_of_bits_total (q N Tfar : ℝ) : q * N / Tfar + q * (1 - N) / Tfar = q / Tfar := by
  ring

end TopDown.Horizon.Thermodynamics
