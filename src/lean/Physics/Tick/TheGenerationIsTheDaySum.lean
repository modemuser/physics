import Mathlib
import Physics.Tick.TheJoint
import Physics.Stack.ProductsAndRemainder

/-!
# The Generation is the Day Sum (`TheGenerationIsTheDaySum`)

**Records:** CRY-1531
**Shows:**
- §1 `a3Roots_p1_to_p5_zero`: all `12` roots of the joint `A3` satisfy `p_1 = p_2 = p_3 = p_4 = p_5 = 0` (every node up to storey `5`; `p_6 ∈ {-1, 0, 1}`).
- §2 `weylA3_copy_diff_R5`: since `weylA3List` preserves `p_1..p_5`, the difference `R_n(M *ᵥ v) - R_n(v)` equals `daySum(M *ᵥ v) - daySum(v)` identically for every `n ≤ 5` and `M ∈ weylA3List`.
- §3 `all256_b_regular_on_A3`: in all `256` orientations (`entries256`), `pair r e.2 ≠ 0` for every `r ∈ a3RootsList` (so `b_ord` is regular on `A3`, spacing the four copies by `1`).
**Does not show:**
- `a3RootsList`, `weylA3List`, `entries256`, `pAt`, `FAt`.
- Explicit `83` orbits on `rl` separated by `(p_1..p_5)` (computed in `sims/earlier stage/P2_TheGenerationIsTheDaySum/run.py` and formalized in `P4`).
**Rests on:** none (mathematics only)
-/

namespace Physics.Tick.TheGenerationIsTheDaySum

open Matrix Physics.E8.Storeys
open Physics.E8.Roof (pair node)
open Physics.Tick.NoFamilySafeTickFrame
  (chunk0 chunk1 chunk2 chunk3 chunk4 chunk5 chunk6 chunk7 entries256)
open Physics.Stack.TheStoreysWeylGroups (Vec8 Mat8 mulVec8 mulVec8_eq pair8 pair_eq_pair8)
open Physics.Stack.TheLatchTurnsInFour (daySum)
open Physics.Tick.TheJoint
  (a3RootsList weylA3List weylA3_fixes_p1_to_p5)
open Physics.Stack.ProductsAndRemainder (pAt pAt_eq_pair)

set_option maxHeartbeats 4000000

/-! ## §1 `p_1..p_5 = 0` on all 12 `A3` roots -/

private lemma a3_p15_check :
    a3RootsList.all (fun r =>
      decide (pAt r 0 = 0 ∧ pAt r 1 = 0 ∧ pAt r 2 = 0 ∧ pAt r 3 = 0 ∧ pAt r 4 = 0)) = true := by
  decide +kernel

theorem a3Roots_p1_to_p5_zero (r : Vec8) (hr : r ∈ a3RootsList) (k : Fin 8) (hk : k.1 < 5) :
    pair r (node k) = 0 := by
  have h := of_decide_eq_true (List.all_eq_true.mp a3_p15_check r hr)
  rw [pAt_eq_pair]
  fin_cases k
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2.1
  · exact h.2.2.2.2
  all_goals (exfalso; dsimp at hk; omega)

/-! ## §2 Storey `1..5` remainder difference = day-sum difference under `W(A3)` -/

theorem weylA3_copy_diff_R (M : Mat8) (hM : M ∈ weylA3List) (v : Vec8)
    (c : Fin 5 → ℚ) :
    ((daySum (M *ᵥ v) : ℚ) - ∑ i : Fin 5, c i * (pair (M *ᵥ v) (node ⟨i.1, by omega⟩) : ℚ)) -
    ((daySum v : ℚ) - ∑ i : Fin 5, c i * (pair v (node ⟨i.1, by omega⟩) : ℚ)) =
    ((daySum (M *ᵥ v) : ℚ) - (daySum v : ℚ)) := by
  have hp : ∀ i : Fin 5, pair (M *ᵥ v) (node ⟨i.1, by omega⟩) = pair v (node ⟨i.1, by omega⟩) := by
    intro i
    exact weylA3_fixes_p1_to_p5 M hM v ⟨i.1, by omega⟩ i.2
  have hsum :
      (∑ i : Fin 5, c i * (pair (M *ᵥ v) (node ⟨i.1, by omega⟩) : ℚ)) =
      (∑ i : Fin 5, c i * (pair v (node ⟨i.1, by omega⟩) : ℚ)) := by
    apply Finset.sum_congr rfl; intro i _; rw [hp i]
  rw [hsum]
  ring

/-! ## §3 Regularity of `b_ord` on `A3` across all `256` orientations -/

private def regOnA3 (e : List ℕ × Vec8) : Bool :=
  a3RootsList.all fun r => decide (pair8 r e.2 ≠ 0)

private lemma r0_ok : (chunk0.all regOnA3) = true := by decide +kernel
private lemma r1_ok : (chunk1.all regOnA3) = true := by decide +kernel
private lemma r2_ok : (chunk2.all regOnA3) = true := by decide +kernel
private lemma r3_ok : (chunk3.all regOnA3) = true := by decide +kernel
private lemma r4_ok : (chunk4.all regOnA3) = true := by decide +kernel
private lemma r5_ok : (chunk5.all regOnA3) = true := by decide +kernel
private lemma r6_ok : (chunk6.all regOnA3) = true := by decide +kernel
private lemma r7_ok : (chunk7.all regOnA3) = true := by decide +kernel

theorem all256_b_regular_on_A3 (e : List ℕ × Vec8) (he : e ∈ entries256)
    (r : Vec8) (hr : r ∈ a3RootsList) : pair r e.2 ≠ 0 := by
  have hok : regOnA3 e = true := by
    simp only [entries256, List.mem_append] at he
    rcases he with ((((((h0 | h1) | h2) | h3) | h4) | h5) | h6) | h7
    · exact List.all_eq_true.mp r0_ok e h0
    · exact List.all_eq_true.mp r1_ok e h1
    · exact List.all_eq_true.mp r2_ok e h2
    · exact List.all_eq_true.mp r3_ok e h3
    · exact List.all_eq_true.mp r4_ok e h4
    · exact List.all_eq_true.mp r5_ok e h5
    · exact List.all_eq_true.mp r6_ok e h6
    · exact List.all_eq_true.mp r7_ok e h7
  have hr' := List.all_eq_true.mp hok r hr
  rw [pair_eq_pair8]
  exact of_decide_eq_true hr'

end Physics.Tick.TheGenerationIsTheDaySum
