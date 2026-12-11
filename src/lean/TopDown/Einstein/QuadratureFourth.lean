import TopDown.Einstein.QuadrupoleRadiation

/-!
# The mean over the fourteen directions gives the sphere's fourth moment (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** EIN-086
**Shows:**
- Formalises top-down statements including mean_fourth, mean_second, mean_qf_sq, mean_lf2.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Einstein.QuadratureFourth

open TopDown.Einstein.QuadrupoleRadiation

/-- Kronecker's delta in the reals. -/
def dR (i j : Fin 3) : ℝ := if i = j then 1 else 0

set_option maxHeartbeats 4000000 in
/-- **The mean over the fourteen directions of `n_i n_j n_k n_l` is the sphere's value.** -/
theorem mean_fourth : ∀ i j k l : Fin 3,
    mean (fun s => s i * s j * s k * s l / (∑ m, s m ^ 2) ^ 2)
      = (1 / 15) * (dR i j * dR k l + dR i k * dR j l + dR i l * dR j k) := by
  intro i j k l
  unfold mean dR
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [Fin.sum_univ_three] <;> norm_num

/-- The mean of `n_i n_j` is `δ_ij / 3`. -/
theorem mean_second : ∀ i j : Fin 3,
    mean (fun s => s i * s j / (∑ m, s m ^ 2)) = (1 / 3) * dR i j := by
  intro i j
  unfold mean dR
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_three] <;> norm_num

variable (A : Fin 3 → Fin 3 → ℝ)

/-- **Its use in the parent**: the mean of `(n·A·n)²` for a symmetric `A`, the sphere's value
`(1/15)(2·A:A + (tr A)²)`. Computed on the fourteen directions directly. -/
theorem mean_qf_sq (hsym : ∀ i j, A i j = A j i) :
    mean (fun s => qf A s ^ 2) = (1 / 15) * (2 * AA A + trA A ^ 2) := by
  unfold mean qf AA trA
  simp [Fin.sum_univ_three]
  rw [hsym 1 0, hsym 2 0, hsym 2 1]
  ring

/-- The mean of `|A·n|²` is `(1/3)·A:A` for a symmetric `A`. -/
theorem mean_lf2 (hsym : ∀ i j, A i j = A j i) :
    mean (lf2 A) = (1 / 3) * AA A := by
  unfold mean lf2 AA
  simp [Fin.sum_univ_three]
  rw [hsym 1 0, hsym 2 0, hsym 2 1]
  ring

end TopDown.Einstein.QuadratureFourth
