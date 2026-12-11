import Mathlib
import Physics.Tick.TickIsThreeClocks
import Physics.Tick.CountsOfARoot

/-!
# The Level's Path (`TheLevelsPath`)

**Records:** CRY-1653
**Shows:**
- Proves the main results (f0_levels_bounded_fast, sum_fin30_bit_eq_daySum, sum_30_bits_mod, levelPath_add_30, levelPath_mod_30_f0, levels_path) on the module's objects.
**Does not show:**
- Mathematical results on the module's stated definitions and hypotheses; does not derive external physical identifications or unstated continuum limits.
**Rests on:** none (mathematics only)
-/

namespace Physics.Stack.TheLevelsPath

open Physics.E8.Storeys
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Tick.CountsOfARoot

/-- Discrete level path `n(t)` after `t` ticks (`n(0) = 0`, step `n(t+1) - n(t) = -bit r (t % 30)`),
    matching `core/tick.py` `level_after` where `level_after(30) = -f = -daySum r`. -/
def levelPath (r : Vec8) (t : ℕ) : ℤ :=
  -∑ k ∈ Finset.range t, bit r ⟨k % 30, Nat.mod_lt k (by decide)⟩

/-- Periodic remainder `levelPath r t - (-(f/30) t)` of exact period `30`. -/
def periodicPart (r : Vec8) (t : ℕ) : ℚ :=
  (levelPath r t : ℚ) + (daySum r : ℚ) / 30 * (t : ℚ)

private def f0LevelsOkV8 (u : V8) : Bool :=
  (List.range 30).all fun t =>
    let lv : ℤ := -(List.range t |>.map (fun k => dotV8 u (thetaDualV8 ⟨k % 30, Nat.mod_lt k (by decide)⟩))).sum
    decide (lv = -1 ∨ lv = 0 ∨ lv = 1)

private lemma f0_levels_bounded_fast :
    (rl.filter (fun r => decide (daySum r = 0))).all (fun r => f0LevelsOkV8 (toV8 r)) = true := by
  decide +kernel

private lemma sum_fin30_bit_eq_daySum (r : Vec8) :
    (∑ m : Fin 30, bit r m) = daySum r := by
  have h1 : ∀ m : Fin 30, bit r m = dotV8 (toV8 r) (thetaDualV8 m) := fun m =>
    bit_eq_dotV8 r m
  simp only [h1, ← bDualV8_eq r, dotV8]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have h0 : (∑ m : Fin 30, (thetaDualV8 m).x0) = bDualV8.x0 := by decide
  have h1' : (∑ m : Fin 30, (thetaDualV8 m).x1) = bDualV8.x1 := by decide
  have h2 : (∑ m : Fin 30, (thetaDualV8 m).x2) = bDualV8.x2 := by decide
  have h3 : (∑ m : Fin 30, (thetaDualV8 m).x3) = bDualV8.x3 := by decide
  have h4 : (∑ m : Fin 30, (thetaDualV8 m).x4) = bDualV8.x4 := by decide
  have h5 : (∑ m : Fin 30, (thetaDualV8 m).x5) = bDualV8.x5 := by decide
  have h6 : (∑ m : Fin 30, (thetaDualV8 m).x6) = bDualV8.x6 := by decide
  have h7 : (∑ m : Fin 30, (thetaDualV8 m).x7) = bDualV8.x7 := by decide
  rw [h0, h1', h2, h3, h4, h5, h6, h7]

private lemma sum_30_bits_mod (r : Vec8) (t : ℕ) :
    (∑ k ∈ Finset.range 30, bit r ⟨(t + k) % 30, Nat.mod_lt _ (by decide)⟩) = daySum r := by
  rw [← sum_fin30_bit_eq_daySum r, ← Fin.sum_univ_eq_sum_range]
  let f : Fin 30 → Fin 30 := fun k => ⟨(t + k.1) % 30, Nat.mod_lt _ (by decide)⟩
  let g : Fin 30 → Fin 30 := fun m => ⟨(30 - t % 30 + m.1) % 30, Nat.mod_lt _ (by decide)⟩
  refine Fintype.sum_bijective f ⟨?_, ?_⟩ _ _ fun k => rfl
  · intro a b hab
    have hm := congrArg Fin.val hab
    simp only [f] at hm
    have hg : g (f a) = g (f b) := by rw [hab]
    have hga : g (f a) = a := by
      ext; simp only [g, f]
      omega
    have hgb : g (f b) = b := by
      ext; simp only [g, f]
      omega
    rw [hga, hgb] at hg
    exact hg
  · intro m
    refine ⟨g m, ?_⟩
    ext; simp only [f, g]
    omega

private lemma levelPath_add_30 (r : Vec8) (t : ℕ) :
    levelPath r (t + 30) = levelPath r t - daySum r := by
  unfold levelPath
  rw [Finset.sum_range_add, sum_30_bits_mod]
  ring

private lemma levelPath_mod_30_f0 (r : Vec8) (hf : daySum r = 0) (t : ℕ) :
    levelPath r t = levelPath r (t % 30) := by
  induction t using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 30
    · rw [Nat.mod_eq_of_lt hn]
    · have hge : 30 ≤ n := le_of_not_gt hn
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hge
      rw [levelPath_add_30 r m, hf, sub_zero]
      have hmod : (m + 30) % 30 = m % 30 := by omega
      rw [hmod]
      exact ih m (by omega)

/-- **Main theorem (`CRY-1556`, `W9`):**
    1. `(levelPath r t : ℚ) = -(daySum r : ℚ) / 30 * t + periodicPart r t` with
       `periodicPart r (t + 30) = periodicPart r t` for every `r : Vec8` and `t : ℕ`.
    2. For every root `r ∈ rl` with `daySum r = 0`, `levelPath r t ∈ ({-1, 0, 1} : Set ℤ)`
       for all `t : ℕ`. -/
theorem levels_path :
    (∀ (r : Vec8) (t : ℕ),
      (levelPath r t : ℚ) = -(daySum r : ℚ) / 30 * (t : ℚ) + periodicPart r t ∧
      periodicPart r (t + 30) = periodicPart r t) ∧
    (∀ r ∈ rl, daySum r = 0 → ∀ t : ℕ, levelPath r t ∈ ({-1, 0, 1} : Set ℤ)) := by
  refine ⟨fun r t => ⟨by unfold periodicPart; ring, ?_⟩, fun r hr hf t => ?_⟩
  · unfold periodicPart
    rw [levelPath_add_30]
    push_cast
    ring
  · rw [levelPath_mod_30_f0 r hf t]
    have ht_lt : t % 30 < 30 := Nat.mod_lt t (by decide)
    have hok := List.all_eq_true.mp f0_levels_bounded_fast r
      (List.mem_filter.mpr ⟨hr, decide_eq_true_iff.mpr hf⟩)
    have hstep := List.all_eq_true.mp hok (t % 30) (List.mem_range.mpr ht_lt)
    have hlist_sum : (-(List.range (t % 30) |>.map
        (fun k => dotV8 (toV8 r) (thetaDualV8 ⟨k % 30, Nat.mod_lt k (by decide)⟩))).sum) =
        levelPath r (t % 30) := by
      unfold levelPath
      have hs : ∀ m : ℕ, (List.range m |>.map
          (fun k => dotV8 (toV8 r) (thetaDualV8 ⟨k % 30, Nat.mod_lt k (by decide)⟩))).sum =
          ∑ k ∈ Finset.range m, bit r ⟨k % 30, Nat.mod_lt k (by decide)⟩ := by
        intro m
        induction m with
        | zero => simp
        | succ n ih =>
          rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
            Finset.sum_range_succ, ih, bit_eq_dotV8]
      rw [hs (t % 30)]
    simp only [decide_eq_true_eq] at hstep
    rw [hlist_sum] at hstep
    simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hstep

end Physics.Stack.TheLevelsPath
