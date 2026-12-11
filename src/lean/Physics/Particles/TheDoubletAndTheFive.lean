import Mathlib
import Physics.Particles.TheFiveChi
import Physics.Masses.TheHiggsTypeRoots

/-!
# The Doublet and the Five (`TheDoubletAndTheFive`)

**Records:** CRY-1681
**Shows:**
- Proves the main results (yp5_eq_dotV8, doublet_pattern_check, card_placesOf_eq, the_doublet_and_the_five) on the module's objects.
**Does not show:**
- Does not cover the `W` roots (`pair w (chiFive k) = 0` for all `k`). No `sorry`, no `axiom`, no `native_decide`.
**Rests on:** none (mathematics only)
-/

namespace Physics.Particles.TheDoubletAndTheFive

open Matrix Physics.E8.Storeys
open Physics.E8.Roof (pair)
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Tick.CountsOfARoot (Vec8 V8 toV8 dotV8)
open Physics.Tick.ClassesInTheTicksFrame (TickKind tickKind)
open Physics.Masses.TheHiggsTypeRoots
  (yp5 isHiggsType isNeutralHiggs placesOf cB5Tick)
open Physics.Particles.TheFiveChi
  (chiFive chiFiveDualV8 pair_chiFive_eq_dotV8)

private def cB5DualH6 : Fin 5 → V8
  | 0 => ⟨2, -2, 2, -1, 1, 1, -4, 1⟩
  | 1 => ⟨-3, 3, 2, -1, 1, -4, 1, 1⟩
  | 2 => ⟨2, -2, -3, 4, -4, 1, 1, 1⟩
  | 3 => ⟨-3, -2, 2, -1, 1, 1, 1, 1⟩
  | 4 => ⟨2, 3, -3, -1, 1, 1, 1, -4⟩

private lemma yp5_eq_dotV8 (r : Vec8) (a : Fin 5) : yp5 r a = dotV8 (toV8 r) (cB5DualH6 a) := by
  have hc : ∀ k : Fin 5, E8 *ᵥ cB5Tick k =
      fun j => match k with
      | 0 => (![2, -2, 2, -1, 1, 1, -4, 1] : Vec8) j
      | 1 => (![-3, 3, 2, -1, 1, -4, 1, 1] : Vec8) j
      | 2 => (![2, -2, -3, 4, -4, 1, 1, 1] : Vec8) j
      | 3 => (![-3, -2, 2, -1, 1, 1, 1, 1] : Vec8) j
      | 4 => (![2, 3, -3, -1, 1, 1, 1, -4] : Vec8) j := by
    intro k; fin_cases k <;> ext j <;> fin_cases j <;> decide
  unfold yp5 pair
  rw [hc a]
  fin_cases a <;> simp [dotV8, toV8, cB5DualH6, dotProduct, Fin.sum_univ_eight]

private lemma doublet_pattern_check :
    (rl.all fun r =>
      let u := toV8 r
      if tickKind r = .L then
        decide (((List.finRange 5).filter fun a => decide ((dotV8 u (cB5DualH6 a)).natAbs = 3)).length = 2) &&
        (List.finRange 5).all fun k =>
          decide (dotV8 u (chiFiveDualV8 k) =
            if (dotV8 u (cB5DualH6 k)).natAbs = 3 then 0 else -1)
      else if tickKind r = .Lbar then
        decide (((List.finRange 5).filter fun a => decide ((dotV8 u (cB5DualH6 a)).natAbs = 3)).length = 2) &&
        (List.finRange 5).all fun k =>
          decide (dotV8 u (chiFiveDualV8 k) =
            if (dotV8 u (cB5DualH6 k)).natAbs = 3 then 0 else 1)
      else true) = true := by
  decide +kernel

private lemma card_placesOf_eq (r : Vec8) :
    (placesOf r).card =
      ((List.finRange 5).filter fun a => decide ((yp5 r a).natAbs = 3)).length := by
  unfold placesOf
  have hnd : (List.finRange 5).Nodup := List.nodup_finRange 5
  rw [← (List.toFinset_card_of_nodup (hnd.filter _))]
  congr 1
  ext a
  simp

/-- **Main theorem (`F6`, `CRY-1624` L6):**
    Every lepton-doublet root `r ∈ rl` (`isHiggsType r`, neutral or charged) sits on a `2`-element
    pair `placesOf r : Finset (Fin 5)` and satisfies:
    1. If `tickKind r = .L`, `pair r (chiFive k) = 0` on `placesOf r` and `-1` on the other three.
    2. If `tickKind r = .Lbar`, `pair r (chiFive k) = 0` on `placesOf r` and `+1` on the other three.
    3. Both neutral (`isNeutralHiggs r`) and charged (`isHiggsType r ∧ ¬ isNeutralHiggs r`)
       doublets obey this exact rule. -/
theorem the_doublet_and_the_five :
    (∀ r ∈ rl, isHiggsType r → (placesOf r).card = 2) ∧
    (∀ r ∈ rl, tickKind r = .L →
      ∀ k : Fin 5, pair r (chiFive k) = if k ∈ placesOf r then 0 else -1) ∧
    (∀ r ∈ rl, tickKind r = .Lbar →
      ∀ k : Fin 5, pair r (chiFive k) = if k ∈ placesOf r then 0 else 1) ∧
    (∀ r ∈ rl, isNeutralHiggs r →
      (placesOf r).card = 2 ∧
      (∀ k : Fin 5, pair r (chiFive k) =
        if k ∈ placesOf r then 0 else if tickKind r = .L then -1 else 1)) ∧
    (∀ r ∈ rl, isHiggsType r → ¬ isNeutralHiggs r →
      (placesOf r).card = 2 ∧
      (∀ k : Fin 5, pair r (chiFive k) =
        if k ∈ placesOf r then 0 else if tickKind r = .L then -1 else 1)) := by
  have hmain : ∀ r ∈ rl, isHiggsType r →
      (placesOf r).card = 2 ∧
      (∀ k : Fin 5, pair r (chiFive k) =
        if k ∈ placesOf r then 0 else if tickKind r = .L then -1 else 1) := by
    intro r hr hht
    have hchk := List.all_eq_true.mp doublet_pattern_check r hr
    rcases hht with hL | hLb
    · simp only [hL, ite_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        List.mem_finRange, ← yp5_eq_dotV8, ← pair_chiFive_eq_dotV8] at hchk
      refine ⟨?_, fun k => ?_⟩
      · rw [card_placesOf_eq]; exact hchk.1
      · have hk := hchk.2 k trivial
        by_cases hmem : k ∈ placesOf r
        · have h3 : (yp5 r k).natAbs = 3 := by simpa [placesOf] using hmem
          simpa [hL, hmem, h3] using hk
        · have h3 : (yp5 r k).natAbs ≠ 3 := by simpa [placesOf] using hmem
          simpa [hL, hmem, h3] using hk
    · have hne : tickKind r ≠ .L := by rw [hLb]; decide
      have hneL : TickKind.Lbar ≠ TickKind.L := by decide
      simp only [hLb, if_neg hneL, ite_true, Bool.and_eq_true, decide_eq_true_eq,
        List.all_eq_true, List.mem_finRange, ← yp5_eq_dotV8,
        ← pair_chiFive_eq_dotV8] at hchk
      refine ⟨?_, fun k => ?_⟩
      · rw [card_placesOf_eq]; exact hchk.1
      · have hk := hchk.2 k trivial
        by_cases hmem : k ∈ placesOf r
        · have h3 : (yp5 r k).natAbs = 3 := by simpa [placesOf] using hmem
          simpa [hmem, h3, hne] using hk
        · have h3 : (yp5 r k).natAbs ≠ 3 := by simpa [placesOf] using hmem
          simpa [hmem, h3, hne] using hk
  refine ⟨fun r hr h => (hmain r hr h).1, fun r hr hL k => ?_, fun r hr hLb k => ?_,
    fun r hr hn => hmain r hr hn.1, fun r hr h _ => hmain r hr h⟩
  · have h := (hmain r hr (Or.inl hL)).2 k
    simpa [hL] using h
  · have h := (hmain r hr (Or.inr hLb)).2 k
    have hne : tickKind r ≠ .L := by rw [hLb]; decide
    simpa [hne] using h

end Physics.Particles.TheDoubletAndTheFive
