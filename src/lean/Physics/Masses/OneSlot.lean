import Mathlib
import Physics.Particles.TheFiveChi
import Physics.Particles.AKindIsHowManyItMeets
import Physics.Masses.TheHiggsTypeRoots
import Physics.Masses.ThreeIsFiveMinusTwo

/-!
# One Slot (`OneSlot`)

**Records:** CRY-1694
**Shows:**
- Proves the main results (y5V8_eq, yp5V8_eq, tickKindV8_eq, isNeutralLV8_eq, pairE8V8_eq, toV8_sub, mem_placesOf_iff, disjBool_iff) on the module's objects.
**Does not show:**
- Mathematical results on the module's stated definitions and hypotheses; does not derive external physical identifications or unstated continuum limits.
**Rests on:** none (mathematics only)
-/

namespace Physics.Masses.OneSlot

open Matrix Physics.E8.Storeys
open Physics.E8.Roof (pair)
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Tick.CountsOfARoot
  (Vec8 V8 toV8 ofV8 dotV8 daySum emptyCount carryCount emptyV8 carryV8
   emptyCount_eq carryCount_eq bDualV8 bDualV8_eq)
open Physics.Tick.ClassesInTheTicksFrame (TickKind tickKind y5 c5Tick)
open Physics.Masses.TheHiggsTypeRoots
  (cB5Tick yp5 isHiggsType isNeutralHiggs placesOf)
open Physics.Masses.ThreeIsFiveMinusTwo
  (tenPlace fbarPlaces isNeutralL isChargedL lepton_sum_zero_iff_partition)

/-! ### Fast `V8` evaluators matching `pair` and `placesOf` -/

private def y5V8 (u : V8) : Fin 5 → ℤ
  | 0 => dotV8 u ⟨-1, 1, 4, -2, -3, 2, 2, -3⟩
  | 1 => dotV8 u ⟨-1, 1, -1, -2, 2, 2, -3, 2⟩
  | 2 => dotV8 u ⟨4, 1, -1, -2, 2, -3, 2, 2⟩
  | 3 => dotV8 u ⟨-1, 1, -1, 3, -3, 2, -3, 2⟩
  | 4 => dotV8 u ⟨-1, -4, -1, 3, 2, -3, 2, -3⟩

private def cB5DualV8 : Fin 5 → V8
  | 0 => ⟨2, -2, 2, -1, 1, 1, -4, 1⟩
  | 1 => ⟨-3, 3, 2, -1, 1, -4, 1, 1⟩
  | 2 => ⟨2, -2, -3, 4, -4, 1, 1, 1⟩
  | 3 => ⟨-3, -2, 2, -1, 1, 1, 1, 1⟩
  | 4 => ⟨2, 3, -3, -1, 1, 1, 1, -4⟩

private def yp5V8 (u : V8) (a : Fin 5) : ℤ := dotV8 u (cB5DualV8 a)

private def tickKindV8 (u : V8) : TickKind :=
  let y0 := y5V8 u 0; let y1 := y5V8 u 1; let y2 := y5V8 u 2
  let y3 := y5V8 u 3; let y4 := y5V8 u 4
  let f6 := -dotV8 u bDualV8
  let w0 := 3 * y0 - (y0 + y1 + y2)
  let w1 := 3 * y1 - (y0 + y1 + y2)
  let w2 := 3 * y2 - (y0 + y1 + y2)
  let wn := w0 * w0 + w1 * w1 + w2 * w2
  let at3 := (y3 - y4).natAbs
  if wn = 450 then .gluon
  else if at3 = 10 then .W
  else if (wn = 150) && (at3 = 5) && (f6.natAbs = 5) then .X
  else if (wn = 0) && (at3 = 0) && (f6 = 0) then .nuCSinglet
  else if wn = 150 then
    let is3b := (max w0 (max w1 w2) == 10)
    if !is3b && (at3 = 5) && (f6 = 1) then .Q
    else if is3b && (at3 = 5) && (f6 = -1) then .Qbar
    else if is3b && (at3 = 0) && (f6 = -4) then .uC
    else if !is3b && (at3 = 0) && (f6 = 4) then .uBar
    else if is3b && (at3 = 0) && (f6 = 2) then .dC
    else if !is3b && (at3 = 0) && (f6 = -2) then .dBar
    else .other
  else if wn = 0 then
    if (at3 = 5) && (f6 = -3) then .L
    else if (at3 = 5) && (f6 = 3) then .Lbar
    else if (at3 = 0) && (f6 = 6) then .eC
    else if (at3 = 0) && (f6 = -6) then .eBar
    else .other
  else .other

private lemma y5V8_eq (r : Vec8) (i : Fin 5) : y5V8 (toV8 r) i = y5 r i := by
  have hc : ∀ k : Fin 5, E8 *ᵥ c5Tick k =
      ofV8 (match k with
        | 0 => ⟨-1, 1, 4, -2, -3, 2, 2, -3⟩
        | 1 => ⟨-1, 1, -1, -2, 2, 2, -3, 2⟩
        | 2 => ⟨4, 1, -1, -2, 2, -3, 2, 2⟩
        | 3 => ⟨-1, 1, -1, 3, -3, 2, -3, 2⟩
        | 4 => ⟨-1, -4, -1, 3, 2, -3, 2, -3⟩) := by
    intro k; fin_cases k <;> ext j <;> fin_cases j <;> decide
  unfold y5 pair
  rw [hc i]
  fin_cases i <;> simp [y5V8, dotV8, toV8, ofV8, dotProduct, Fin.sum_univ_eight]

private lemma yp5V8_eq (r : Vec8) (a : Fin 5) : yp5V8 (toV8 r) a = yp5 r a := by
  have hc : ∀ k : Fin 5, E8 *ᵥ cB5Tick k = ofV8 (cB5DualV8 k) := by
    intro k; fin_cases k <;> ext j <;> fin_cases j <;> decide
  unfold yp5 pair
  rw [hc a]
  simp only [yp5V8, dotV8, toV8, ofV8, dotProduct, Fin.sum_univ_eight]

private lemma tickKindV8_eq (r : Vec8) : tickKindV8 (toV8 r) = tickKind r := by
  have hy := y5V8_eq r
  unfold tickKindV8 tickKind
  rw [hy 0, hy 1, hy 2, hy 3, hy 4, bDualV8_eq]
  rfl

private def isNeutralLV8 (u : V8) : Bool :=
  decide (tickKindV8 u = .L) &&
    decide (3 * (y5V8 u 3 - y5V8 u 4) - 5 * dotV8 u bDualV8 = 0)

private lemma isNeutralLV8_eq (r : Vec8) : isNeutralLV8 (toV8 r) = decide (isNeutralL r) := by
  unfold isNeutralLV8 isNeutralL isNeutralHiggs isHiggsType
  rw [tickKindV8_eq, y5V8_eq r 3, y5V8_eq r 4, bDualV8_eq]
  by_cases hL : tickKind r = .L <;> simp [hL]

/-- Fast `E8` inner product directly on `V8`. -/
private def pairE8V8 (u v : V8) : ℤ :=
  2 * (u.x0 * v.x0 + u.x1 * v.x1 + u.x2 * v.x2 + u.x3 * v.x3 +
       u.x4 * v.x4 + u.x5 * v.x5 + u.x6 * v.x6 + u.x7 * v.x7) -
  (u.x0 * v.x2 + u.x2 * v.x0 +
   u.x1 * v.x3 + u.x3 * v.x1 +
   u.x2 * v.x3 + u.x3 * v.x2 +
   u.x3 * v.x4 + u.x4 * v.x3 +
   u.x4 * v.x5 + u.x5 * v.x4 +
   u.x5 * v.x6 + u.x6 * v.x5 +
   u.x6 * v.x7 + u.x7 * v.x6)

private lemma pairE8V8_eq (a b : Vec8) : pairE8V8 (toV8 a) (toV8 b) = pair a b := by
  have hE8 : E8 = ![![2, 0, -1, 0, 0, 0, 0, 0],
                      ![0, 2, 0, -1, 0, 0, 0, 0],
                      ![-1, 0, 2, -1, 0, 0, 0, 0],
                      ![0, -1, -1, 2, -1, 0, 0, 0],
                      ![0, 0, 0, -1, 2, -1, 0, 0],
                      ![0, 0, 0, 0, -1, 2, -1, 0],
                      ![0, 0, 0, 0, 0, -1, 2, -1],
                      ![0, 0, 0, 0, 0, 0, -1, 2]] := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  unfold pair pairE8V8 toV8
  rw [hE8]
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_eight]
  simp [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private def subV8 (u v : V8) : V8 :=
  ⟨u.x0 - v.x0, u.x1 - v.x1, u.x2 - v.x2, u.x3 - v.x3,
   u.x4 - v.x4, u.x5 - v.x5, u.x6 - v.x6, u.x7 - v.x7⟩

private lemma toV8_sub (a b : Vec8) : toV8 (a - b) = subV8 (toV8 a) (toV8 b) := rfl

private def pMemV8 (u : V8) (k : Fin 5) : Bool := decide ((yp5V8 u k).natAbs = 3)
private lemma mem_placesOf_iff (r : Vec8) (k : Fin 5) : k ∈ placesOf r ↔ pMemV8 (toV8 r) k = true := by
  unfold placesOf pMemV8; simp [yp5V8_eq]

private def disjBool (u v : V8) : Bool :=
  !(pMemV8 u 0 && pMemV8 v 0) && !(pMemV8 u 1 && pMemV8 v 1) &&
  !(pMemV8 u 2 && pMemV8 v 2) && !(pMemV8 u 3 && pMemV8 v 3) && !(pMemV8 u 4 && pMemV8 v 4)

private def interCount (u v : V8) : ℕ :=
  (if pMemV8 u 0 && pMemV8 v 0 then 1 else 0) +
  (if pMemV8 u 1 && pMemV8 v 1 then 1 else 0) +
  (if pMemV8 u 2 && pMemV8 v 2 then 1 else 0) +
  (if pMemV8 u 3 && pMemV8 v 3 then 1 else 0) +
  (if pMemV8 u 4 && pMemV8 v 4 then 1 else 0)

private lemma disjBool_iff (a b : Vec8) : disjBool (toV8 a) (toV8 b) = true ↔ Disjoint (placesOf a) (placesOf b) := by
  rw [Finset.disjoint_left]; unfold disjBool
  constructor
  · intro h k hka hkb
    have ha := (mem_placesOf_iff a k).mp hka
    have hb := (mem_placesOf_iff b k).mp hkb
    fin_cases k <;> simp_all
  · intro h
    have hn : ∀ k : Fin 5, !(pMemV8 (toV8 a) k && pMemV8 (toV8 b) k) = true := fun k => by
      by_cases hka : pMemV8 (toV8 a) k = true
      · have hkb : pMemV8 (toV8 b) k = false := Bool.eq_false_iff.mpr fun ht =>
          h ((mem_placesOf_iff a k).mpr hka) ((mem_placesOf_iff b k).mpr ht)
        simp [hka, hkb]
      · simp [Bool.eq_false_iff.mpr hka]
    simp only [Bool.and_eq_true]
    exact ⟨⟨⟨⟨hn 0, hn 1⟩, hn 2⟩, hn 3⟩, hn 4⟩

private lemma interCount_eq (a b : Vec8) : interCount (toV8 a) (toV8 b) = (placesOf a ∩ placesOf b).card := by
  have hf : placesOf a ∩ placesOf b = Finset.univ.filter fun k : Fin 5 => (pMemV8 (toV8 a) k && pMemV8 (toV8 b) k) = true := by
    ext k; simp [mem_placesOf_iff]
  rw [hf, Finset.card_filter, Fin.sum_univ_five]
  unfold interCount
  simp

private def rlV8 : List V8 := rl.map toV8
private def nlV8 : List V8 := rlV8.filter isNeutralLV8
private def wV8 : List V8 := rlV8.filter fun u => decide (tickKindV8 u = .W)

private lemma mem_rlV8_of_mem {r : Vec8} (hr : r ∈ rl) : toV8 r ∈ rlV8 := List.mem_map_of_mem hr

private lemma nl_count_check : nlV8.length = 10 := by decide +kernel
private lemma nl_counts_daySum_check :
    (nlV8.all fun u => decide (emptyV8 u = 15 ∧ carryV8 u = 15 ∧ dotV8 u bDualV8 = 3)) = true := by
  decide +kernel
private lemma nl_pairW_check :
    (wV8.all fun w => nlV8.all fun u => decide ((pairE8V8 w u).natAbs = 1) &&
      nlV8.all fun v => decide (pairE8V8 w u = pairE8V8 w v)) = true := by
  decide +kernel
private lemma nl_inner_mover_check :
    (nlV8.all fun u => nlV8.all fun v =>
      decide (u = v) ||
      (decide (pairE8V8 u v = 0) == disjBool u v) &&
      (decide (pairE8V8 u v = 1) == !disjBool u v) &&
      (disjBool u v || (decide (interCount u v = 1) &&
        decide (subV8 u v ∈ rlV8) && decide (tickKindV8 (subV8 u v) = .nuCSinglet)))) = true := by
  decide +kernel
private lemma nl_petersen_check :
    (nlV8.all fun u => decide ((nlV8.filter fun v => decide (u ≠ v) && disjBool u v).length = 3)) = true := by
  decide +kernel

/-- **Theorem 1:** Exactly `10` neutral lepton-doublet roots in `rl`, all `(15, 15)` with `daySum = 3`. -/
theorem neutralL_card_and_counts :
    (rl.filter fun r => decide (isNeutralL r)).length = 10 ∧
    ∀ r ∈ rl, isNeutralL r → emptyCount r = 15 ∧ carryCount r = 15 ∧ daySum r = 3 := by
  constructor
  · have hlen : (rl.filter fun r => decide (isNeutralL r)).length = nlV8.length := by
      rw [nlV8, rlV8, List.filter_map]
      simp [Function.comp_def, isNeutralLV8_eq]
    rw [hlen, nl_count_check]
  · intro r hr hn
    have hu : toV8 r ∈ nlV8 := by simp [nlV8, mem_rlV8_of_mem hr, isNeutralLV8_eq, hn]
    have hchk := List.all_eq_true.mp nl_counts_daySum_check (toV8 r) hu
    simp only [decide_eq_true_eq] at hchk
    simpa only [emptyCount_eq, carryCount_eq, bDualV8_eq] using hchk

/-- **Theorem 2 (`W` symmetry across all `10`):**
    every `W` root pairs to `±1` (`|pair w a| = 1`) and identically across all `10` neutral `L` roots. -/
theorem neutralL_pair_W (w : Vec8) (hw : w ∈ rl) (htw : tickKind w = .W) :
    ∀ a ∈ rl, isNeutralL a → (pair w a).natAbs = 1 ∧ ∀ b ∈ rl, isNeutralL b → pair w a = pair w b := by
  intro a ha hna
  have hwV : toV8 w ∈ wV8 := by simp [wV8, mem_rlV8_of_mem hw, tickKindV8_eq, htw]
  have haV : toV8 a ∈ nlV8 := by simp [nlV8, mem_rlV8_of_mem ha, isNeutralLV8_eq, hna]
  have hchk := List.all_eq_true.mp (List.all_eq_true.mp nl_pairW_check (toV8 w) hwV) (toV8 a) haV
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  refine ⟨by rw [← pairE8V8_eq]; exact hchk.1, fun b hb hnb => ?_⟩
  have hbV : toV8 b ∈ nlV8 := by simp [nlV8, mem_rlV8_of_mem hb, isNeutralLV8_eq, hnb]
  have heq := List.all_eq_true.mp hchk.2 (toV8 b) hbV
  simp only [decide_eq_true_eq, pairE8V8_eq] at heq
  exact heq

/-- **Theorem 3 (Yukawa slot):**
    `e^c_k + ℓ_b + a = 0` iff `tenPlace e`, `fbarPlaces b`, and `placesOf a` are pairwise
    disjoint and cover all `5` places. -/
theorem neutralL_yukawa_iff_disjoint (e b a : Vec8)
    (he : e ∈ rl) (hb : b ∈ rl) (ha : a ∈ rl)
    (hte : tickKind e = .eC) (htb : isChargedL b) (hta : isNeutralL a) :
    e + b + a = 0 ↔
      Disjoint (tenPlace e) (fbarPlaces b) ∧
      Disjoint (tenPlace e) (placesOf a) ∧
      Disjoint (fbarPlaces b) (placesOf a) ∧
      tenPlace e ∪ fbarPlaces b ∪ placesOf a = Finset.univ :=
  lepton_sum_zero_iff_partition e b a he hb ha hte htb hta

/-- **Theorem 4 (Pairwise inner products & Petersen movers):**
    for any two distinct `a, b ∈ neutralL`, `pair a b = 0 ↔ Disjoint (placesOf a) (placesOf b)`,
    `pair a b = 1 ↔ ¬Disjoint (placesOf a) (placesOf b)`, and when not disjoint,
    `(placesOf a ∩ placesOf b).card = 1` and `a - b ∈ rl` is a mover (`.nuCSinglet`). -/
theorem neutralL_inner_and_mover (a b : Vec8)
    (ha : a ∈ rl) (hb : b ∈ rl) (hna : isNeutralL a) (hnb : isNeutralL b) (hne : a ≠ b) :
    (pair a b = 0 ↔ Disjoint (placesOf a) (placesOf b)) ∧
    (pair a b = 1 ↔ ¬Disjoint (placesOf a) (placesOf b)) ∧
    (¬Disjoint (placesOf a) (placesOf b) →
      (placesOf a ∩ placesOf b).card = 1 ∧ a - b ∈ rl ∧ tickKind (a - b) = .nuCSinglet) := by
  have haV : toV8 a ∈ nlV8 := by simp [nlV8, mem_rlV8_of_mem ha, isNeutralLV8_eq, hna]
  have hbV : toV8 b ∈ nlV8 := by simp [nlV8, mem_rlV8_of_mem hb, isNeutralLV8_eq, hnb]
  have hneV : toV8 a ≠ toV8 b := by
    intro heq
    apply hne
    ext i; fin_cases i <;> simp_all [toV8]
  have hchk := List.all_eq_true.mp (List.all_eq_true.mp nl_inner_mover_check (toV8 a) haV) (toV8 b) hbV
  simp only [Bool.or_eq_true, decide_eq_true_eq, hneV, false_or, Bool.and_eq_true, beq_iff_eq] at hchk
  have hd_iff := disjBool_iff a b
  have hp : pairE8V8 (toV8 a) (toV8 b) = pair a b := pairE8V8_eq a b
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro h0; apply hd_iff.mp; rw [← hchk.1.1, decide_eq_true_eq, hp]; exact h0
    · intro hd; rw [← hp]; apply of_decide_eq_true; rw [hchk.1.1]; exact hd_iff.mpr hd
  · constructor
    · intro h1
      have hdf : disjBool (toV8 a) (toV8 b) = false := by
        have ht : decide (pairE8V8 (toV8 a) (toV8 b) = 1) = true := decide_eq_true (by rw [hp]; exact h1)
        rw [hchk.1.2] at ht; simp_all
      intro hd; exact absurd (hd_iff.mpr hd) (by simp [hdf])
    · intro hnd
      have hdf : disjBool (toV8 a) (toV8 b) = false := Bool.eq_false_iff.mpr fun ht => hnd (hd_iff.mp ht)
      have ht : decide (pairE8V8 (toV8 a) (toV8 b) = 1) = true := by rw [hchk.1.2, hdf]; rfl
      rw [← hp]; exact of_decide_eq_true ht
  · intro hnd
    have hdf : disjBool (toV8 a) (toV8 b) = false := Bool.eq_false_iff.mpr fun ht => hnd (hd_iff.mp ht)
    rcases hchk.2 with hdt | hrest
    · exact absurd hdt (by simp [hdf])
    · rcases hrest with ⟨⟨hcard, hmem_rlV8⟩, hmv⟩
      have hmem_rl : a - b ∈ rl := by
        simp only [rlV8, List.mem_map] at hmem_rlV8
        rcases hmem_rlV8 with ⟨c, hc, hce⟩
        have hsub : a - b = c := by
          ext i; fin_cases i
          · simpa [toV8_sub, subV8, toV8] using (congrArg V8.x0 hce).symm
          · simpa [toV8_sub, subV8, toV8] using (congrArg V8.x1 hce).symm
          · simpa [toV8_sub, subV8, toV8] using (congrArg V8.x2 hce).symm
          · simpa [toV8_sub, subV8, toV8] using (congrArg V8.x3 hce).symm
          · simpa [toV8_sub, subV8, toV8] using (congrArg V8.x4 hce).symm
          · simpa [toV8_sub, subV8, toV8] using (congrArg V8.x5 hce).symm
          · simpa [toV8_sub, subV8, toV8] using (congrArg V8.x6 hce).symm
          · simpa [toV8_sub, subV8, toV8] using (congrArg V8.x7 hce).symm
        rw [hsub]; exact hc
      rw [← toV8_sub, tickKindV8_eq] at hmv
      exact ⟨by rw [← interCount_eq]; exact hcard, hmem_rl, hmv⟩

/-- **Theorem 5 (Petersen graph degree `3`):**
    every neutral lepton-doublet root `a` is disjoint from exactly `3` others of the `10`. -/
theorem neutralL_petersen_three (a : Vec8) (ha : a ∈ rl) (hna : isNeutralL a) :
    (rl.filter fun b => decide (isNeutralL b ∧ a ≠ b ∧ Disjoint (placesOf a) (placesOf b))).length = 3 := by
  have haV : toV8 a ∈ nlV8 := by simp [nlV8, mem_rlV8_of_mem ha, isNeutralLV8_eq, hna]
  have hchk := List.all_eq_true.mp nl_petersen_check (toV8 a) haV
  simp only [decide_eq_true_eq] at hchk
  have hlen : (rl.filter fun b => decide (isNeutralL b ∧ a ≠ b ∧ Disjoint (placesOf a) (placesOf b))).length =
      (nlV8.filter fun v => decide (toV8 a ≠ v) && disjBool (toV8 a) v).length := by
    rw [nlV8, rlV8, List.filter_filter, List.filter_map, List.length_map]
    congr 1; apply List.filter_congr
    intro b _
    have hne_iff : (a ≠ b) ↔ (toV8 a ≠ toV8 b) := by
      constructor
      · intro h heq; apply h; ext i; fin_cases i <;>
          [exact congrArg V8.x0 heq; exact congrArg V8.x1 heq; exact congrArg V8.x2 heq;
           exact congrArg V8.x3 heq; exact congrArg V8.x4 heq; exact congrArg V8.x5 heq;
           exact congrArg V8.x6 heq; exact congrArg V8.x7 heq]
      · exact fun h heq => h (congrArg toV8 heq)
    apply Bool.eq_iff_iff.mpr
    simp only [Function.comp_def, Bool.and_eq_true, decide_eq_true_eq, isNeutralLV8_eq,
      disjBool_iff, hne_iff]
    tauto
  rw [hlen, hchk]

end Physics.Masses.OneSlot
