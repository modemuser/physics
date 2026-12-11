import Mathlib
import Physics.Particles.TheFiveChi

/-!
# The Tick Turns the Five (`TheTickTurnsTheFive`)

**Records:** CRY-1678
**Shows:**
- Proves the main results (sub_toV8, toV8_inj, W_cycles_chiFive, diff_chiFive_prop, diff_chiFive_inj, mover_iff_check, mover_count_check, the_tick_turns_the_five) on the module's objects.
**Does not show:**
- Generalizes to all `256` orders in `InAllOrders` (F8). No `sorry`, no `axiom`, no `native_decide`.
**Rests on:** none (mathematics only)
-/

namespace Physics.Particles.TheTickTurnsTheFive

open Matrix Physics.E8.Storeys
open Physics.E8.Roof (pair)
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Tick.TickIsThreeClocks (W)
open Physics.Tick.CountsOfARoot
  (Vec8 V8 toV8 dotV8 daySum bDualV8 bDualV8_eq)
open Physics.Tick.ClassesInTheTicksFrame (TickKind tickKind)
open Physics.Particles.TheFiveChi
  (chiFive chiFiveV8 chiFiveDualV8 toV8_chiFive pair_chiFive_eq_dotV8)

private def isMoverV8 (u : V8) : Bool :=
  (List.finRange 5).any fun j =>
    (List.finRange 5).any fun k =>
      decide (j ≠ k) &&
      decide (dotV8 u (chiFiveDualV8 j) = 1) &&
      decide (dotV8 u (chiFiveDualV8 k) = -1) &&
      (List.finRange 5).all fun l =>
        decide (l = j ∨ l = k ∨ dotV8 u (chiFiveDualV8 l) = 0)

private def isDiffChiV8 (u : V8) : Bool :=
  (List.finRange 5).any fun j =>
    (List.finRange 5).any fun k =>
      let cj := chiFiveV8 j
      let ck := chiFiveV8 k
      decide (j ≠ k) &&
      (u == ⟨cj.x0 - ck.x0, cj.x1 - ck.x1, cj.x2 - ck.x2, cj.x3 - ck.x3,
             cj.x4 - ck.x4, cj.x5 - ck.x5, cj.x6 - ck.x6, cj.x7 - ck.x7⟩)

private lemma sub_toV8 (a b : Vec8) :
    (⟨(toV8 a).x0 - (toV8 b).x0, (toV8 a).x1 - (toV8 b).x1,
      (toV8 a).x2 - (toV8 b).x2, (toV8 a).x3 - (toV8 b).x3,
      (toV8 a).x4 - (toV8 b).x4, (toV8 a).x5 - (toV8 b).x5,
      (toV8 a).x6 - (toV8 b).x6, (toV8 a).x7 - (toV8 b).x7⟩ : V8) = toV8 (a - b) := rfl

private lemma toV8_inj : Function.Injective toV8 := by
  intro a b h
  ext i
  fin_cases i
  · exact congrArg V8.x0 h
  · exact congrArg V8.x1 h
  · exact congrArg V8.x2 h
  · exact congrArg V8.x3 h
  · exact congrArg V8.x4 h
  · exact congrArg V8.x5 h
  · exact congrArg V8.x6 h
  · exact congrArg V8.x7 h

private lemma W_cycles_chiFive (k : Fin 5) : W *ᵥ chiFive k = chiFive (k + 1) := by
  fin_cases k <;> decide +kernel

private lemma diff_chiFive_prop (j k : Fin 5) (hjk : j ≠ k) :
    chiFive j - chiFive k ∈ rl ∧
    tickKind (chiFive j - chiFive k) = .nuCSinglet ∧
    daySum (chiFive j - chiFive k) = 0 := by
  fin_cases j <;> fin_cases k <;>
    first | exact absurd rfl hjk | exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private lemma diff_chiFive_inj :
    ∀ j₁ k₁ j₂ k₂ : Fin 5, j₁ ≠ k₁ → j₂ ≠ k₂ →
      chiFive j₁ - chiFive k₁ = chiFive j₂ - chiFive k₂ → j₁ = j₂ ∧ k₁ = k₂ := by
  intro j₁ k₁ j₂ k₂ h1 h2 heq
  fin_cases j₁ <;> fin_cases k₁ <;> fin_cases j₂ <;> fin_cases k₂ <;>
    first | exact absurd rfl h1 | exact absurd rfl h2 | exact ⟨rfl, rfl⟩ |
      exact absurd heq (by decide)

private lemma mover_iff_check :
    ((rl.map toV8).all fun u => isDiffChiV8 u == isMoverV8 u) = true := by
  decide +kernel

private lemma mover_count_check :
    ((rl.map toV8).filter isMoverV8).length = 20 := by
  decide +kernel

/-- **Main theorem (`F3`, `CRY-1624` L3):**
    1. `W *ᵥ chiFive k = chiFive (k + 1)` (`1 → 2 → 3 → 4 → X → 1`).
    2. Their `20` differences `chiFive j - chiFive k` (`j ≠ k`) are distinct roots in `rl`,
       all with `tickKind = .nuCSinglet` and `daySum = 0`.
    3. On `rl`, `r` is such a difference iff `pair r (chiFive j) = 1`, `pair r (chiFive k) = -1`,
       and `pair r (chiFive l) = 0` for all `l ≠ j, k`; there are `20` such roots in `rl`. -/
theorem the_tick_turns_the_five :
    (∀ k : Fin 5, W *ᵥ chiFive k = chiFive (k + 1)) ∧
    (∀ j k : Fin 5, j ≠ k →
      chiFive j - chiFive k ∈ rl ∧
      tickKind (chiFive j - chiFive k) = .nuCSinglet ∧
      daySum (chiFive j - chiFive k) = 0) ∧
    (∀ j₁ k₁ j₂ k₂ : Fin 5, j₁ ≠ k₁ → j₂ ≠ k₂ →
      chiFive j₁ - chiFive k₁ = chiFive j₂ - chiFive k₂ → j₁ = j₂ ∧ k₁ = k₂) ∧
    (∀ r ∈ rl,
      (∃ j k : Fin 5, j ≠ k ∧ r = chiFive j - chiFive k) ↔
      (∃ j k : Fin 5, j ≠ k ∧
        pair r (chiFive j) = 1 ∧ pair r (chiFive k) = -1 ∧
        ∀ l : Fin 5, l ≠ j → l ≠ k → pair r (chiFive l) = 0)) ∧
    (rl.filter fun r =>
      decide (∃ j k : Fin 5, j ≠ k ∧
        pair r (chiFive j) = 1 ∧ pair r (chiFive k) = -1 ∧
        ∀ l : Fin 5, l ≠ j → l ≠ k → pair r (chiFive l) = 0)).length = 20 := by
  refine ⟨W_cycles_chiFive, diff_chiFive_prop, diff_chiFive_inj, ?_, ?_⟩
  · intro r hr
    have hmem : toV8 r ∈ rl.map toV8 := List.mem_map_of_mem hr
    have heq := List.all_eq_true.mp mover_iff_check (toV8 r) hmem
    simp only [beq_iff_eq] at heq
    have hd : isDiffChiV8 (toV8 r) = true ↔ ∃ j k : Fin 5, j ≠ k ∧ r = chiFive j - chiFive k := by
      simp only [isDiffChiV8, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true,
        decide_eq_true_eq, beq_iff_eq]
      constructor
      · rintro ⟨j, k, hjk, hru⟩
        refine ⟨j, k, hjk, toV8_inj ?_⟩
        rw [hru, ← toV8_chiFive j, ← toV8_chiFive k, sub_toV8]
      · rintro ⟨j, k, hjk, rfl⟩
        refine ⟨j, k, hjk, ?_⟩
        rw [← toV8_chiFive j, ← toV8_chiFive k, sub_toV8]
    have hm : isMoverV8 (toV8 r) = true ↔
        ∃ j k : Fin 5, j ≠ k ∧
          pair r (chiFive j) = 1 ∧ pair r (chiFive k) = -1 ∧
          ∀ l : Fin 5, l ≠ j → l ≠ k → pair r (chiFive l) = 0 := by
      simp only [isMoverV8, List.any_eq_true, List.all_eq_true, List.mem_finRange, true_and,
        Bool.and_eq_true, decide_eq_true_eq, ← pair_chiFive_eq_dotV8]
      constructor
      · rintro ⟨j, k, ⟨⟨hjk, hj⟩, hk⟩, hl⟩
        refine ⟨j, k, hjk, hj, hk, fun l hlj hlk => ?_⟩
        rcases hl l trivial with h1 | h2 | h3
        · exact absurd h1 hlj
        · exact absurd h2 hlk
        · exact h3
      · rintro ⟨j, k, hjk, hj, hk, hl⟩
        refine ⟨j, k, ⟨⟨hjk, hj⟩, hk⟩, fun l _ => ?_⟩
        by_cases hlj : l = j
        · exact Or.inl hlj
        · by_cases hlk : l = k
          · exact Or.inr (Or.inl hlk)
          · exact Or.inr (Or.inr (hl l hlj hlk))
    rw [← hd, heq, hm]
  · have hlen :
        (rl.filter fun r =>
          decide (∃ j k : Fin 5, j ≠ k ∧
            pair r (chiFive j) = 1 ∧ pair r (chiFive k) = -1 ∧
            ∀ l : Fin 5, l ≠ j → l ≠ k → pair r (chiFive l) = 0)) =
        (rl.filter fun r => isMoverV8 (toV8 r)) := by
      congr 1
      funext r
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq, isMoverV8, List.any_eq_true, List.all_eq_true,
        List.mem_finRange, true_and, Bool.and_eq_true, ← pair_chiFive_eq_dotV8]
      constructor
      · rintro ⟨j, k, hjk, hj, hk, hl⟩
        refine ⟨j, k, ⟨⟨hjk, hj⟩, hk⟩, fun l _ => ?_⟩
        by_cases hlj : l = j
        · exact Or.inl hlj
        · by_cases hlk : l = k
          · exact Or.inr (Or.inl hlk)
          · exact Or.inr (Or.inr (hl l hlj hlk))
      · rintro ⟨j, k, ⟨⟨hjk, hj⟩, hk⟩, hl⟩
        refine ⟨j, k, hjk, hj, hk, fun l hlj hlk => ?_⟩
        rcases hl l trivial with h1 | h2 | h3
        · exact absurd h1 hlj
        · exact absurd h2 hlk
        · exact h3
    rw [hlen]
    have hmap : ((rl.map toV8).filter isMoverV8).length =
        (rl.filter fun r => isMoverV8 (toV8 r)).length := by
      rw [List.filter_map, List.length_map]; rfl
    rw [← hmap, mover_count_check]

end Physics.Particles.TheTickTurnsTheFive
