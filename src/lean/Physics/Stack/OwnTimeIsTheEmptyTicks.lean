import Mathlib
import Physics.Tick.TickIsThreeClocks
import Physics.Tick.CountsOfARoot

/-!
# Own Time Is the Empty Ticks (`OwnTimeIsTheEmptyTicks`)

**Records:** CRY-1651
**Shows:**
- Proves the main results (small_vs_two_fast, sqrt_small_bit, list_countP_eq_sum_ite, emptyCount_eq_sum_ite, own_time_is_empty_ticks) on the module's objects.
**Does not show:**
- Mathematical results on the module's stated definitions and hypotheses; does not derive external physical identifications or unstated continuum limits.
**Rests on:** none (mathematics only)
-/

namespace Physics.Stack.OwnTimeIsTheEmptyTicks

open Physics.E8.Storeys
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Tick.CountsOfARoot

/-- `true` iff every bit of `r` has magnitude at most `1`. -/
def isSmallBit (r : Vec8) : Bool :=
  (List.finRange 30).all fun t => decide (Int.natAbs (bit r t) ≤ 1)

private def isSmallBitV8 (u : V8) : Bool :=
  (List.finRange 30).all fun t => decide (Int.natAbs (dotV8 u (thetaDualV8 t)) ≤ 1)

private def sizeTwoCountV8 (u : V8) : ℕ :=
  ((List.finRange 30).filter fun t => decide (Int.natAbs (dotV8 u (thetaDualV8 t)) = 2)).length

private lemma small_vs_two_fast :
    (rl.filter fun r => isSmallBitV8 (toV8 r)).length = 180 ∧
    (rl.filter fun r => decide (sizeTwoCountV8 (toV8 r) = 1)).length = 60 ∧
    rl.all (fun r =>
      let u := toV8 r
      (List.finRange 30).all (fun t => decide (Int.natAbs (dotV8 u (thetaDualV8 t)) ≤ 2)) &&
      (isSmallBitV8 u || decide (sizeTwoCountV8 u = 1))) = true := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

private lemma sqrt_small_bit (x : ℤ) (hx : Int.natAbs x ≤ 1) :
    Real.sqrt (1 - (x : ℝ) ^ 2) = if x = 0 then (1 : ℝ) else 0 := by
  have hx' : x = -1 ∨ x = 0 ∨ x = 1 := by omega
  rcases hx' with rfl | rfl | rfl <;> norm_num

private lemma list_countP_eq_sum_ite {α : Type*} (l : List α) (p : α → Bool) :
    l.countP p = (l.map fun a => if p a then (1 : ℕ) else 0).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.countP_cons, List.map_cons, List.sum_cons, ih]
    cases p a <;> simp <;> omega

private lemma emptyCount_eq_sum_ite (r : Vec8) :
    (emptyCount r : ℝ) = ∑ t : Fin 30, (if bit r t = 0 then (1 : ℝ) else 0) := by
  unfold emptyCount bitsOf
  rw [List.countP_map, list_countP_eq_sum_ite]
  simp only [Function.comp_apply, decide_eq_true_eq]
  have heq : (∑ t : Fin 30, if bit r t = 0 then (1 : ℝ) else 0) =
      (((List.finRange 30).map fun a => if bit r a = 0 then (1 : ℕ) else 0).sum : ℕ) := by
    rw [Fin.sum_univ_def, Nat.cast_list_sum, List.map_map]
    congr 1
    refine List.map_congr_left fun a _ => ?_
    simp only [Function.comp_apply]
    split_ifs <;> simp
  exact heq.symm

/-- **Main theorem (`CRY-1557`, `W7`):**
    1. Partition `240 = 180 + 60` by `isSmallBit` vs single size-`2` tick.
    2. For every small-bit root (`180`), `∑ t, √(1 - g_t²) = E`.
    3. For every size-`2` root (`60`), there is a unique tick `t₀` with `1 - g_{t₀}² = -3`, while
       `E = ∑ t ∈ univ \ {t₀}, √(1 - g_t²)` still counts empty ticks. -/
theorem own_time_is_empty_ticks :
    (rl.filter isSmallBit).length = 180 ∧
    (rl.filter fun r => !isSmallBit r).length = 60 ∧
    (∀ r ∈ rl, isSmallBit r →
      (∑ t : Fin 30, Real.sqrt (1 - (bit r t : ℝ) ^ 2)) = (emptyCount r : ℝ)) ∧
    (∀ r ∈ rl, !isSmallBit r →
      ∃ t₀ : Fin 30,
        (1 : ℝ) - (bit r t₀ : ℝ) ^ 2 = -3 ∧
        (∀ t : Fin 30, t ≠ t₀ → Int.natAbs (bit r t) ≤ 1) ∧
        (∑ t ∈ Finset.univ.erase t₀, Real.sqrt (1 - (bit r t : ℝ) ^ 2)) = (emptyCount r : ℝ)) := by
  obtain ⟨h180, _, hall⟩ := small_vs_two_fast
  have hbit_eq : ∀ r : Vec8, ∀ t : Fin 30, dotV8 (toV8 r) (thetaDualV8 t) = bit r t :=
    fun r t => (bit_eq_dotV8 r t).symm
  have hisSmall_eq : ∀ r : Vec8, isSmallBit r = isSmallBitV8 (toV8 r) := fun r => by
    unfold isSmallBit isSmallBitV8
    simp only [hbit_eq]
  have hsmall_count : (rl.filter isSmallBit).length = 180 := by
    have hf : isSmallBit = fun r => isSmallBitV8 (toV8 r) := funext hisSmall_eq
    rw [hf]; exact h180
  have hnon_small_count : (rl.filter fun r => !isSmallBit r).length = 60 := by
    have hsplit : (rl.filter isSmallBit).length + (rl.filter fun r => !isSmallBit r).length = rl.length := by
      clear h180 hall hisSmall_eq hsmall_count
      induction rl with
      | nil => simp
      | cons a l ih =>
        simp only [List.filter_cons, List.length_cons]
        by_cases ha : isSmallBit a <;> simp [ha] <;> omega
    have hrl : rl.length = 240 := by decide +kernel
    omega
  refine ⟨hsmall_count, hnon_small_count, fun r hr hsm => ?_, fun r hr hn => ?_⟩
  · have hbound : ∀ t : Fin 30, Int.natAbs (bit r t) ≤ 1 := by
      intro t
      have ha := List.all_eq_true.mp hsm t (List.mem_finRange t)
      exact decide_eq_true_eq.mp ha
    rw [emptyCount_eq_sum_ite]
    refine Finset.sum_congr rfl fun t _ => ?_
    exact sqrt_small_bit (bit r t) (hbound t)
  · have hallr := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hall r hr)
    have hle2 : ∀ t : Fin 30, Int.natAbs (bit r t) ≤ 2 := by
      intro t
      have ha := List.all_eq_true.mp hallr.1 t (List.mem_finRange t)
      simp only [decide_eq_true_eq, hbit_eq] at ha
      exact ha
    have hcnt : sizeTwoCountV8 (toV8 r) = 1 := by
      have hor := Bool.or_eq_true_iff.mp hallr.2
      rcases hor with hsmv | htwo
      · rw [← hisSmall_eq] at hsmv; simp [hsmv] at hn
      · exact decide_eq_true_iff.mp htwo
    unfold sizeTwoCountV8 at hcnt
    set L := (List.finRange 30).filter fun t => decide (Int.natAbs (dotV8 (toV8 r) (thetaDualV8 t)) = 2)
    cases hL : L with
    | nil => simp [hL] at hcnt
    | cons t₀ ts =>
      have hts : ts = [] := by
        simp only [hL, List.length_cons] at hcnt
        exact List.eq_nil_of_length_eq_zero (by omega)
      subst hts
      have ht₀_mem : t₀ ∈ L := by rw [hL]; simp
      have ht₀_abs : Int.natAbs (bit r t₀) = 2 := by
        have hm := (List.mem_filter.mp ht₀_mem).2
        simp only [decide_eq_true_eq, hbit_eq] at hm
        exact hm
      have ht₀_sq : (1 : ℝ) - (bit r t₀ : ℝ) ^ 2 = -3 := by
        have hc : bit r t₀ = 2 ∨ bit r t₀ = -2 := by omega
        rcases hc with h2 | h2 <;> (rw [h2]; norm_num)
      have hne_le1 : ∀ t : Fin 30, t ≠ t₀ → Int.natAbs (bit r t) ≤ 1 := by
        intro t hne
        have hnot : t ∉ L := by rw [hL]; simp [hne]
        have hnot2 : Int.natAbs (bit r t) ≠ 2 := by
          intro heq2
          apply hnot
          exact List.mem_filter.mpr ⟨List.mem_finRange t, by simp [hbit_eq, heq2]⟩
        have hle := hle2 t
        omega
      refine ⟨t₀, ht₀_sq, hne_le1, ?_⟩
      rw [emptyCount_eq_sum_ite]
      have herase : (∑ t ∈ Finset.univ.erase t₀, Real.sqrt (1 - (bit r t : ℝ) ^ 2)) =
          ∑ t ∈ Finset.univ.erase t₀, (if bit r t = 0 then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun t ht => ?_
        exact sqrt_small_bit (bit r t) (hne_le1 t (Finset.ne_of_mem_erase ht))
      rw [herase]
      have hzero_t0 : (if bit r t₀ = 0 then (1 : ℝ) else 0) = 0 := by
        have : bit r t₀ ≠ 0 := by omega
        simp [this]
      rw [← Finset.sum_erase_add (a := t₀) (h := Finset.mem_univ t₀), hzero_t0, add_zero]

end Physics.Stack.OwnTimeIsTheEmptyTicks
