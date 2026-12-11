import Mathlib
import Physics.Tick.TickIsThreeClocks

/-!
# The two orthogonal `A₄`s

**Records:** CRY-1017, CRY-1037
**Shows:**
- Shown (exact integer algebra & `240`-root verification; no `sorry`, no `axiom`, no `native_decide`).**
- `still_turning_counts_and_orth`: `still20` (`P5_30 *ᵥ r = 0`) and `turn20` (`P5_30 *ᵥ r = 30 • r`) each contain `20` E8 roots and are mutually orthogonal (`pair a d = 0` for all `a ∈ still20`, `d ∈ turn20`).
- `still_five_perm_and_b`: explicit vectors `c5 i := 5 * c_i` (`i : Fin 5`) summing to `0`, with `5 • b = 2 • (c5 0 + c5 1 + c5 2) - 3 • (c5 3 + c5 4)`, such that `W` acts as a `(3, 2)` permutation `(0 -> 2 -> 1 -> 0)(3 <-> 4)` on `c5`, and every `a ∈ still20` has `5 • a = c5 i - c5 j` for some `i ≠ j`.
- `turn_five_cycle`: explicit vectors `d5 i := 5 * d_i` summing to `0` containing every `d ∈ turn20` as `5 • d = d5 i - d5 j` (`i ≠ j`), on which `W` acts as the `5`-cycle `(0 -> 4 -> 3 -> 2 -> 1 -> 0)`.
- `mixed200_pair_b_split`: the remaining `200` roots (`P5_30 *ᵥ r ≠ 0 ∧ P5_30 *ᵥ r ≠ 30 • r`) split `100 + 100` into `100` roots with `⟨r, b⟩ ∈ {±2, ±3}` and `100` roots with `⟨r, b⟩ ∈ {±1, ±4, ±6}`.
**Does not show:**
- `E8Storeys.E8`, `ThreeAndFamilies.rl`, and `TickIsThreeClocks` (`W`, `b`, `P2_30`, `P3_30`, `P5_30`).
- Outward order only (`DayOutFromHub.outOrder`); the other `255` orientations are not shown.
- Converse inclusions showing every difference `c5 i - c5 j` or `d5 i - d5 j` (`i ≠ j`) lies in `still20` or `turn20`.
- Still-`A₄` weight projections `⟨r, c_i⟩` assigning `mixed200` to `(5, 5bar, 10, 10bar)` (`run 1824`).
**Rests on:** none (mathematics only)
-/

namespace Physics.Tick.TwoOrthogonalA4s

open Matrix Physics.E8.Storeys
open Physics.E8.Roof (pair)
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Tick.TickIsThreeClocks

/-- `20` roots in `ker P5_30` (the still `A₄`). -/
def still20 : List (Fin 8 → ℤ) := rl.filter fun r => decide (P5_30 *ᵥ r = 0)

/-- `20` roots in `im P5_30` (the turning `A₄`). -/
def turn20 : List (Fin 8 → ℤ) := rl.filter fun r => decide (P5_30 *ᵥ r = 30 • r)

/-- The remaining `200` mixed roots (`5`-clock projection neither `0` nor `1`). -/
def mixed200 : List (Fin 8 → ℤ) :=
  rl.filter fun r => decide (P5_30 *ᵥ r ≠ 0 ∧ P5_30 *ᵥ r ≠ 30 • r)

theorem still_turning_counts_and_orth :
    still20.length = 20 ∧
    turn20.length = 20 ∧
    mixed200.length = 200 ∧
    (∀ a ∈ still20, ∀ d ∈ turn20, pair a d = 0) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  have hall : (still20.all fun a => turn20.all fun d => decide (pair a d = 0)) = true := by
    decide +kernel
  intro a ha d hd
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hall a ha) d hd)

/-- Five times the weights `c_i` of the still `A₄` (`(3, 2)` ordered: `{0,1,2}` cycled, `{3,4}` swapped). -/
def c5 : Fin 5 → (Fin 8 → ℤ)
  | 0 => ![-6, -7, -11, -15, -10, -7, -6, -2]
  | 1 => ![-1, -2, -1, -5, -5, -2, -1, -2]
  | 2 => ![4, 3, 4, 5, 5, 3, 4, 3]
  | 3 => ![4, 8, 9, 15, 10, 8, 4, 3]
  | 4 => ![-1, -2, -1, 0, 0, -2, -1, -2]

/-- Five times the weights `d_i` of the turning `A₄` (`5`-cycle). -/
def d5 : Fin 5 → (Fin 8 → ℤ)
  | 0 => ![-3, -6, -8, -10, -10, -6, -3, -1]
  | 1 => ![-3, -1, -3, -5, -5, -6, -3, -1]
  | 2 => ![2, -1, 2, 0, 0, -1, -3, -1]
  | 3 => ![2, 4, 2, 5, 5, 4, 2, -1]
  | 4 => ![2, 4, 7, 10, 10, 9, 7, 4]

theorem still_five_perm_and_b :
    (c5 0 + c5 1 + c5 2 + c5 3 + c5 4 = 0) ∧
    ((5 : ℤ) • b = (2 : ℤ) • (c5 0 + c5 1 + c5 2) - (3 : ℤ) • (c5 3 + c5 4)) ∧
    W *ᵥ c5 0 = c5 2 ∧ W *ᵥ c5 2 = c5 1 ∧ W *ᵥ c5 1 = c5 0 ∧
    W *ᵥ c5 3 = c5 4 ∧ W *ᵥ c5 4 = c5 3 ∧
    (∀ a ∈ still20, ∃ i j : Fin 5, i ≠ j ∧ (5 : ℤ) • a = c5 i - c5 j) := by
  refine ⟨by decide, by decide, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, ?_⟩
  have hall : (still20.all fun a =>
      (List.finRange 5).any fun i => (List.finRange 5).any fun j =>
        decide (i ≠ j ∧ (5 : ℤ) • a = c5 i - c5 j)) = true := by
    decide +kernel
  intro a ha
  have h1 := List.any_eq_true.mp (List.all_eq_true.mp hall a ha)
  rcases h1 with ⟨i, _, hi⟩
  rcases List.any_eq_true.mp hi with ⟨j, _, hij⟩
  exact ⟨i, j, of_decide_eq_true hij⟩

theorem turn_five_cycle :
    (d5 0 + d5 1 + d5 2 + d5 3 + d5 4 = 0) ∧
    W *ᵥ d5 0 = d5 4 ∧ W *ᵥ d5 4 = d5 3 ∧ W *ᵥ d5 3 = d5 2 ∧
    W *ᵥ d5 2 = d5 1 ∧ W *ᵥ d5 1 = d5 0 ∧
    (∀ d ∈ turn20, ∃ i j : Fin 5, i ≠ j ∧ (5 : ℤ) • d = d5 i - d5 j) := by
  refine ⟨by decide, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, ?_⟩
  have hall : (turn20.all fun d =>
      (List.finRange 5).any fun i => (List.finRange 5).any fun j =>
        decide (i ≠ j ∧ (5 : ℤ) • d = d5 i - d5 j)) = true := by
    decide +kernel
  intro d hd
  have h1 := List.any_eq_true.mp (List.all_eq_true.mp hall d hd)
  rcases h1 with ⟨i, _, hi⟩
  rcases List.any_eq_true.mp hi with ⟨j, _, hij⟩
  exact ⟨i, j, of_decide_eq_true hij⟩

/-- On `mixed200`, `pair r b` partitions cleanly `100 + 100` into `100` roots with values in
`{±2, ±3}` and `100` roots with values in `{±1, ±4, ±6}`. -/
theorem mixed200_pair_b_split :
    (mixed200.filter fun r => decide (pair r b ∈ [-2, 3, 2, -3])).length = 100 ∧
    (mixed200.filter fun r => decide (pair r b ∈ [-4, 1, 6, 4, -1, -6])).length = 100 ∧
    ∀ r ∈ mixed200, pair r b ∈ [-2, 3, 2, -3, -4, 1, 6, 4, -1, -6] := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  have hall : (mixed200.all fun r => decide (pair r b ∈ [-2, 3, 2, -3, -4, 1, 6, 4, -1, -6])) = true := by
    decide +kernel
  intro r hr
  exact of_decide_eq_true (List.all_eq_true.mp hall r hr)

#print axioms still_turning_counts_and_orth
#print axioms still_five_perm_and_b
#print axioms turn_five_cycle
#print axioms mixed200_pair_b_split

end Physics.Tick.TwoOrthogonalA4s
