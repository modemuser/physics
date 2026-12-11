import Mathlib

/-!
# The radiated power of the three counts (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** EIN-086
**Shows:**
- Formalises top-down statements including mean_one, mean_xx, mean_xxxx, mean_xxyy, field_power, flow_power.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Einstein.QuadrupoleRadiation

/-- `n·A·n` for the direction of `s`. -/
noncomputable def qf (A : Fin 3 → Fin 3 → ℝ) (s : Fin 3 → ℝ) : ℝ :=
  (∑ i, ∑ j, A i j * s i * s j) / (∑ i, s i ^ 2)

/-- `|A·n|²` for the direction of `s`. -/
noncomputable def lf2 (A : Fin 3 → Fin 3 → ℝ) (s : Fin 3 → ℝ) : ℝ :=
  (∑ i, (∑ j, A i j * s j) ^ 2) / (∑ i, s i ^ 2)

/-- `A:A`. -/
def AA (A : Fin 3 → Fin 3 → ℝ) : ℝ := ∑ i, ∑ j, A i j ^ 2

/-- The trace. -/
def trA (A : Fin 3 → Fin 3 → ℝ) : ℝ := ∑ i, A i i

/-- The mean over the six axes (weight `1/15` each) and the eight body diagonals (`3/40` each). -/
noncomputable def mean (f : (Fin 3 → ℝ) → ℝ) : ℝ :=
  (1 / 15) * (f ![1, 0, 0] + f ![-1, 0, 0] + f ![0, 1, 0] + f ![0, -1, 0] + f ![0, 0, 1]
      + f ![0, 0, -1])
    + (3 / 40) * (f ![1, 1, 1] + f ![1, 1, -1] + f ![1, -1, 1] + f ![1, -1, -1] + f ![-1, 1, 1]
      + f ![-1, 1, -1] + f ![-1, -1, 1] + f ![-1, -1, -1])

theorem mean_one : mean (fun _ => 1) = 1 := by unfold mean; norm_num

theorem mean_xx : mean (fun s => s 0 ^ 2 / (∑ i, s i ^ 2)) = 1 / 3 := by
  unfold mean; simp [Fin.sum_univ_three]; norm_num

theorem mean_xxxx : mean (fun s => s 0 ^ 4 / (∑ i, s i ^ 2) ^ 2) = 1 / 5 := by
  unfold mean; simp [Fin.sum_univ_three]; norm_num

theorem mean_xxyy : mean (fun s => s 0 ^ 2 * s 1 ^ 2 / (∑ i, s i ^ 2) ^ 2) = 1 / 15 := by
  unfold mean; simp [Fin.sum_univ_three]; norm_num

variable (A : Fin 3 → Fin 3 → ℝ)

/-- **The field's power.** -/
theorem field_power (hsym : ∀ i j, A i j = A j i) :
    mean (fun s => ((1 / 2) * qf A s + (1 / 2) * trA A) ^ 2)
      = (1 / 30) * AA A + (13 / 30) * trA A ^ 2 := by
  unfold mean qf AA trA
  simp [Fin.sum_univ_three]
  rw [hsym 1 0, hsym 2 0, hsym 2 1]
  ring

/-- **The flow's power**, with its weight `−4`. -/
theorem flow_power (hsym : ∀ i j, A i j = A j i) :
    -4 * mean (fun s => (1 / 4) * lf2 A s) = -(1 / 3) * AA A := by
  unfold mean lf2 AA
  simp [Fin.sum_univ_three]
  rw [hsym 1 0, hsym 2 0, hsym 2 1]
  ring

/-- **The tensor count's power**: `2·(W:W) − 2·(tr W)²` with `W = ½·A`. -/
theorem tensor_power :
    2 * (∑ i, ∑ j, ((1 / 2) * A i j) ^ 2) - 2 * (∑ i, (1 / 2) * A i i) ^ 2
      = (1 / 2) * AA A - (1 / 2) * trA A ^ 2 := by
  unfold AA trA
  simp [Fin.sum_univ_three]
  ring

/-- **Together: general relativity's formula.** -/
theorem total_power :
    ((1 / 30) * AA A + (13 / 30) * trA A ^ 2) + (-(1 / 3) * AA A)
        + ((1 / 2) * AA A - (1 / 2) * trA A ^ 2)
      = (1 / 5) * (AA A - trA A ^ 2 / 3) := by
  ring

/-- `A:A − T²/3` is the square of the part of `A` without trace. -/
theorem traceless_sq :
    AA A - trA A ^ 2 / 3 = ∑ i, ∑ j, (A i j - (if i = j then trA A / 3 else 0)) ^ 2 := by
  unfold AA trA
  simp [Fin.sum_univ_three]
  ring

/-- **On a circular orbit** (`T = 0`) the three counts radiate `1/6`, `−5/3` and `5/2` of general
relativity's power; the field and the flow alone `−3/2`. -/
theorem circle_shares (hT : trA A = 0) :
    (1 / 30) * AA A + (13 / 30) * trA A ^ 2 = (1 / 6) * ((1 / 5) * (AA A - trA A ^ 2 / 3))
      ∧ -(1 / 3) * AA A = -(5 / 3) * ((1 / 5) * (AA A - trA A ^ 2 / 3))
      ∧ (1 / 2) * AA A - (1 / 2) * trA A ^ 2 = (5 / 2) * ((1 / 5) * (AA A - trA A ^ 2 / 3))
      ∧ ((1 / 30) * AA A + (13 / 30) * trA A ^ 2) + (-(1 / 3) * AA A)
          = -(3 / 2) * ((1 / 5) * (AA A - trA A ^ 2 / 3)) := by
  rw [hT]
  refine ⟨by ring, by ring, by ring, by ring⟩

end TopDown.Einstein.QuadrupoleRadiation
