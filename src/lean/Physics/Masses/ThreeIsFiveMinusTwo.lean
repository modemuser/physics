import Mathlib
import Physics.Particles.TheFiveChi
import Physics.Particles.AKindIsHowManyItMeets
import Physics.Masses.TheHiggsTypeRoots

/-!
# Three Is Five Minus Two (`ThreeIsFiveMinusTwo`)

**Records:** CRY-1693
**Shows:**
- Proves the main results (y5V8_eq, yp5V8_eq, tickKindV8_eq, isTenV8_eq, isFbarV8_eq, isNeutralLV8_eq, isChargedLV8_eq, add3ZeroV8_iff) on the module's objects.
**Does not show:**
- Mathematical results on the module's stated definitions and hypotheses; does not derive external physical identifications or unstated continuum limits.
**Rests on:** none (mathematics only)
-/

namespace Physics.Masses.ThreeIsFiveMinusTwo

open Matrix Physics.E8.Storeys
open Physics.E8.Roof (pair)
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Tick.CountsOfARoot
  (Vec8 V8 toV8 ofV8 dotV8 bDualV8 bDualV8_eq)
open Physics.Tick.ClassesInTheTicksFrame (TickKind tickKind y5)
open Physics.Masses.TheHiggsTypeRoots
  (cB5Tick yp5 isHiggsType isNeutralHiggs placesOf)
open Physics.Particles.TheFiveChi
  (chiFive chiFiveDualV8 pair_chiFive_eq_dotV8)

/-- Place singleton of a ten-type root (`Q`, `u^c`, `e^c`). -/
def tenPlace (r : Vec8) : Finset (Fin 5) :=
  if tickKind r = .Q then Finset.univ.filter fun k => pair r (chiFive k) ≠ 0
  else if tickKind r = .uC then Finset.univ.filter fun k => pair r (chiFive k) = 0
  else if tickKind r = .eC then Finset.univ.filter fun k => pair r (chiFive k) = 2
  else ∅

/-- Pair of places of a five-bar root (`d^c` or `L`). -/
def fbarPlaces (r : Vec8) : Finset (Fin 5) :=
  if tickKind r = .dC then Finset.univ.filter fun k => pair r (chiFive k) ≠ 0
  else if tickKind r = .L then Finset.univ.filter fun k => pair r (chiFive k) = 0
  else ∅

def isTen (r : Vec8) : Prop := tickKind r = .Q ∨ tickKind r = .uC ∨ tickKind r = .eC
def isFbar (r : Vec8) : Prop := tickKind r = .dC ∨ tickKind r = .L
def isNeutralL (r : Vec8) : Prop := tickKind r = .L ∧ isNeutralHiggs r
def isChargedL (r : Vec8) : Prop := tickKind r = .L ∧ ¬isNeutralHiggs r

instance (r : Vec8) : Decidable (isTen r) :=
  inferInstanceAs (Decidable (tickKind r = .Q ∨ tickKind r = .uC ∨ tickKind r = .eC))
instance (r : Vec8) : Decidable (isFbar r) :=
  inferInstanceAs (Decidable (tickKind r = .dC ∨ tickKind r = .L))
instance (r : Vec8) : Decidable (isNeutralL r) :=
  inferInstanceAs (Decidable (tickKind r = .L ∧ isNeutralHiggs r))
instance (r : Vec8) : Decidable (isChargedL r) :=
  inferInstanceAs (Decidable (tickKind r = .L ∧ ¬isNeutralHiggs r))

/-! ### Fast `V8` evaluators for `decide +kernel` -/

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
  have hc : ∀ k : Fin 5, E8 *ᵥ Physics.Tick.ClassesInTheTicksFrame.c5Tick k =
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

private def isTenV8 (u : V8) : Bool :=
  decide (tickKindV8 u = .Q ∨ tickKindV8 u = .uC ∨ tickKindV8 u = .eC)

private def isFbarV8 (u : V8) : Bool :=
  decide (tickKindV8 u = .dC ∨ tickKindV8 u = .L)

private def isNeutralLV8 (u : V8) : Bool :=
  decide (tickKindV8 u = .L) &&
    decide (3 * (y5V8 u 3 - y5V8 u 4) - 5 * dotV8 u bDualV8 = 0)

private def isChargedLV8 (u : V8) : Bool :=
  decide (tickKindV8 u = .L) &&
    decide (3 * (y5V8 u 3 - y5V8 u 4) - 5 * dotV8 u bDualV8 ≠ 0)

private lemma isTenV8_eq (r : Vec8) : isTenV8 (toV8 r) = decide (isTen r) := by
  by_cases h1 : tickKind r = .Q <;> by_cases h2 : tickKind r = .uC <;> by_cases h3 : tickKind r = .eC <;>
    simp [isTenV8, isTen, tickKindV8_eq, h1, h2, h3]

private lemma isFbarV8_eq (r : Vec8) : isFbarV8 (toV8 r) = decide (isFbar r) := by
  by_cases h1 : tickKind r = .dC <;> by_cases h2 : tickKind r = .L <;>
    simp [isFbarV8, isFbar, tickKindV8_eq, h1, h2]

private lemma isNeutralLV8_eq (r : Vec8) : isNeutralLV8 (toV8 r) = decide (isNeutralL r) := by
  unfold isNeutralLV8 isNeutralL isNeutralHiggs isHiggsType
  rw [tickKindV8_eq, y5V8_eq r 3, y5V8_eq r 4, bDualV8_eq]
  by_cases hL : tickKind r = .L
  · simp [hL]
  · simp [hL]

private lemma isChargedLV8_eq (r : Vec8) : isChargedLV8 (toV8 r) = decide (isChargedL r) := by
  unfold isChargedLV8 isChargedL isNeutralHiggs isHiggsType
  rw [tickKindV8_eq, y5V8_eq r 3, y5V8_eq r 4, bDualV8_eq]
  by_cases hL : tickKind r = .L
  · simp [hL]
  · simp [hL]

private def add3ZeroV8 (u1 u2 u3 : V8) : Bool :=
  decide (u1.x0 + u2.x0 + u3.x0 = 0 ∧ u1.x1 + u2.x1 + u3.x1 = 0 ∧
          u1.x2 + u2.x2 + u3.x2 = 0 ∧ u1.x3 + u2.x3 + u3.x3 = 0 ∧
          u1.x4 + u2.x4 + u3.x4 = 0 ∧ u1.x5 + u2.x5 + u3.x5 = 0 ∧
          u1.x6 + u2.x6 + u3.x6 = 0 ∧ u1.x7 + u2.x7 + u3.x7 = 0)

private lemma add3ZeroV8_iff (r1 r2 r3 : Vec8) :
    add3ZeroV8 (toV8 r1) (toV8 r2) (toV8 r3) = true ↔ r1 + r2 + r3 = 0 := by
  unfold add3ZeroV8 toV8
  simp only [decide_eq_true_eq]
  constructor
  · intro ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
    ext i; fin_cases i <;> simpa [Pi.add_apply] using
      (by first | exact h0 | exact h1 | exact h2 | exact h3 |
                  exact h4 | exact h5 | exact h6 | exact h7)
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simpa [Pi.add_apply] using congrFun h _

private def tenMemV8 (u : V8) (k : Fin 5) : Bool :=
  let tk := tickKindV8 u
  if tk = .Q then decide (dotV8 u (chiFiveDualV8 k) ≠ 0)
  else if tk = .uC then decide (dotV8 u (chiFiveDualV8 k) = 0)
  else if tk = .eC then decide (dotV8 u (chiFiveDualV8 k) = 2)
  else false

private def fbarMemV8 (u : V8) (k : Fin 5) : Bool :=
  let tk := tickKindV8 u
  if tk = .dC then decide (dotV8 u (chiFiveDualV8 k) ≠ 0)
  else if tk = .L then decide (dotV8 u (chiFiveDualV8 k) = 0)
  else false

private def placesOfMemV8 (u : V8) (k : Fin 5) : Bool :=
  decide ((yp5V8 u k).natAbs = 3)

private lemma mem_tenPlace_iff (r : Vec8) (k : Fin 5) :
    k ∈ tenPlace r ↔ tenMemV8 (toV8 r) k = true := by
  by_cases hQ : tickKind r = .Q <;> by_cases hU : tickKind r = .uC <;> by_cases hE : tickKind r = .eC <;>
    simp [tenPlace, tenMemV8, tickKindV8_eq, hQ, hU, hE, pair_chiFive_eq_dotV8]

private lemma mem_fbarPlaces_iff (r : Vec8) (k : Fin 5) :
    k ∈ fbarPlaces r ↔ fbarMemV8 (toV8 r) k = true := by
  by_cases hD : tickKind r = .dC <;> by_cases hL : tickKind r = .L <;>
    simp [fbarPlaces, fbarMemV8, tickKindV8_eq, hD, hL, pair_chiFive_eq_dotV8]

private lemma mem_placesOf_iff (r : Vec8) (k : Fin 5) :
    k ∈ placesOf r ↔ placesOfMemV8 (toV8 r) k = true := by
  unfold placesOf placesOfMemV8; simp [yp5V8_eq]

private def pop5 (p : Fin 5 → Bool) : ℕ :=
  (if p 0 then 1 else 0) + (if p 1 then 1 else 0) + (if p 2 then 1 else 0) +
  (if p 3 then 1 else 0) + (if p 4 then 1 else 0)

private lemma card_filter_eq_pop5 (s : Finset (Fin 5)) (p : Fin 5 → Bool)
    (hs : ∀ k : Fin 5, k ∈ s ↔ p k = true) : s.card = pop5 p := by
  have hf : s = Finset.univ.filter fun k : Fin 5 => p k = true := by
    ext k; simp [hs]
  rw [hf, Finset.card_filter, Fin.sum_univ_five]
  simp only [pop5]

private def disjBool (p q : Fin 5 → Bool) : Bool :=
  !(p 0 && q 0) && !(p 1 && q 1) && !(p 2 && q 2) && !(p 3 && q 3) && !(p 4 && q 4)

private def coverBool (p q s : Fin 5 → Bool) : Bool :=
  (p 0 || q 0 || s 0) && (p 1 || q 1 || s 1) && (p 2 || q 2 || s 2) &&
  (p 3 || q 3 || s 3) && (p 4 || q 4 || s 4)

private lemma disjBool_iff (A B : Finset (Fin 5)) (p q : Fin 5 → Bool)
    (hp : ∀ k, k ∈ A ↔ p k = true) (hq : ∀ k, k ∈ B ↔ q k = true) :
    disjBool p q = true ↔ Disjoint A B := by
  rw [Finset.disjoint_left]
  unfold disjBool
  constructor
  · intro h k hkA hkB
    have hpa := (hp k).mp hkA
    have hqb := (hq k).mp hkB
    fin_cases k <;> simp_all
  · intro h
    have hnot : ∀ k : Fin 5, !(p k && q k) = true := fun k => by
      by_cases hpk : p k = true
      · have hqk : q k ≠ true := fun hq_t => h ((hp k).mpr hpk) ((hq k).mpr hq_t)
        have hqf : q k = false := Bool.eq_false_iff.mpr hqk
        simp [hpk, hqf]
      · have hpf : p k = false := Bool.eq_false_iff.mpr hpk
        simp [hpf]
    simp only [Bool.and_eq_true]
    exact ⟨⟨⟨⟨hnot 0, hnot 1⟩, hnot 2⟩, hnot 3⟩, hnot 4⟩

private lemma coverBool_iff (A B C : Finset (Fin 5)) (p q s : Fin 5 → Bool)
    (hp : ∀ k, k ∈ A ↔ p k = true) (hq : ∀ k, k ∈ B ↔ q k = true) (hs : ∀ k, k ∈ C ↔ s k = true) :
    coverBool p q s = true ↔ A ∪ B ∪ C = Finset.univ := by
  unfold coverBool
  constructor
  · intro h
    ext k
    simp only [Finset.mem_union, Finset.mem_univ, iff_true, hp, hq, hs]
    fin_cases k <;> simp_all
  · intro h
    have hall : ∀ k : Fin 5, (p k || q k || s k) = true := fun k => by
      have hk : k ∈ A ∪ B ∪ C := by rw [h]; exact Finset.mem_univ k
      rw [Finset.mem_union, Finset.mem_union, hp, hq, hs] at hk
      rcases hk with (hpk | hqk) | hsk
      · simp [hpk]
      · simp [hqk]
      · simp [hsk]
    simp only [Bool.and_eq_true]
    exact ⟨⟨⟨⟨hall 0, hall 1⟩, hall 2⟩, hall 3⟩, hall 4⟩

private lemma kind_cards_check :
    (rl.all fun x =>
      let u := toV8 x
      (!isTenV8 u || decide (pop5 (tenMemV8 u) = 1)) &&
      (!isFbarV8 u || decide (pop5 (fbarMemV8 u) = 2)) &&
      (!isNeutralLV8 u || decide (pop5 (placesOfMemV8 u) = 2))) = true := by
  decide +kernel

/-- Place cardinalities on `rl`: tens have `1`, five-bars have `2`, neutral `L` roots have `2`. -/
theorem kind_place_cards (r : Vec8) (hr : r ∈ rl) :
    (isTen r → (tenPlace r).card = 1) ∧
    (isFbar r → (fbarPlaces r).card = 2) ∧
    (isNeutralL r → (placesOf r).card = 2) := by
  have hx := List.all_eq_true.mp kind_cards_check r hr
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not, isTenV8_eq, isFbarV8_eq, isNeutralLV8_eq] at hx
  refine ⟨?_, ?_, ?_⟩
  · intro ht
    rcases hx.1.1 with hne | hc
    · exact absurd ht hne
    · rw [card_filter_eq_pop5 _ _ (mem_tenPlace_iff r), hc]
  · intro hf
    rcases hx.1.2 with hne | hc
    · exact absurd hf hne
    · rw [card_filter_eq_pop5 _ _ (mem_fbarPlaces_iff r), hc]
  · intro hn
    rcases hx.2 with hne | hc
    · exact absurd hn hne
    · rw [card_filter_eq_pop5 _ _ (mem_placesOf_iff r), hc]

private def rlV8 : List V8 := rl.map toV8
private def ecV8List : List V8 := rlV8.filter fun u => decide (tickKindV8 u = .eC)
private def chargedLV8List : List V8 := rlV8.filter isChargedLV8
private def neutralLV8List : List V8 := rlV8.filter isNeutralLV8
private def tenV8List : List V8 := rlV8.filter isTenV8
private def fbarV8List : List V8 := rlV8.filter isFbarV8

private lemma mem_rlV8_of_mem {r : Vec8} (hr : r ∈ rl) : toV8 r ∈ rlV8 :=
  List.mem_map_of_mem hr

private lemma lepton_iff_check :
    (ecV8List.all fun u1 =>
      chargedLV8List.all fun u2 =>
        neutralLV8List.all fun u3 =>
          decide (add3ZeroV8 u1 u2 u3 =
            (disjBool (tenMemV8 u1) (fbarMemV8 u2) &&
             disjBool (tenMemV8 u1) (placesOfMemV8 u3) &&
             disjBool (fbarMemV8 u2) (placesOfMemV8 u3) &&
             coverBool (tenMemV8 u1) (fbarMemV8 u2) (placesOfMemV8 u3)))) = true := by
  decide +kernel

/-- **Exact lepton-channel `↔` (`CRY-1622`):**
    for `e^c`, charged `L`, and neutral `L`, `r1 + r2 + r3 = 0` iff their place sets are
    pairwise disjoint and cover all `5` places. -/
theorem lepton_sum_zero_iff_partition (r1 r2 r3 : Vec8)
    (hr1 : r1 ∈ rl) (hr2 : r2 ∈ rl) (hr3 : r3 ∈ rl)
    (ht1 : tickKind r1 = .eC) (ht2 : isChargedL r2) (ht3 : isNeutralL r3) :
    r1 + r2 + r3 = 0 ↔
      Disjoint (tenPlace r1) (fbarPlaces r2) ∧
      Disjoint (tenPlace r1) (placesOf r3) ∧
      Disjoint (fbarPlaces r2) (placesOf r3) ∧
      tenPlace r1 ∪ fbarPlaces r2 ∪ placesOf r3 = Finset.univ := by
  have hu1 : toV8 r1 ∈ ecV8List := by
    simp [ecV8List, mem_rlV8_of_mem hr1, tickKindV8_eq, ht1]
  have hu2 : toV8 r2 ∈ chargedLV8List := by
    simp [chargedLV8List, mem_rlV8_of_mem hr2, isChargedLV8_eq, ht2]
  have hu3 : toV8 r3 ∈ neutralLV8List := by
    simp [neutralLV8List, mem_rlV8_of_mem hr3, isNeutralLV8_eq, ht3]
  have hchk := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    lepton_iff_check (toV8 r1) hu1) (toV8 r2) hu2) (toV8 r3) hu3
  simp only [decide_eq_true_eq] at hchk
  have hadd := add3ZeroV8_iff r1 r2 r3
  have hd12 := disjBool_iff _ _ _ _ (mem_tenPlace_iff r1) (mem_fbarPlaces_iff r2)
  have hd13 := disjBool_iff _ _ _ _ (mem_tenPlace_iff r1) (mem_placesOf_iff r3)
  have hd23 := disjBool_iff _ _ _ _ (mem_fbarPlaces_iff r2) (mem_placesOf_iff r3)
  have hcov := coverBool_iff _ _ _ _ _ _ (mem_tenPlace_iff r1) (mem_fbarPlaces_iff r2) (mem_placesOf_iff r3)
  constructor
  · intro h
    have hm := hadd.mpr h
    rw [hchk] at hm
    simp only [Bool.and_eq_true] at hm
    exact ⟨hd12.mp hm.1.1.1, hd13.mp hm.1.1.2, hd23.mp hm.1.2, hcov.mp hm.2⟩
  · rintro ⟨d12, d13, d23, cov⟩
    apply hadd.mp
    rw [hchk]
    simp only [Bool.and_eq_true]
    exact ⟨⟨⟨hd12.mpr d12, hd13.mpr d13⟩, hd23.mpr d23⟩, hcov.mpr cov⟩

private def negAddV8 (u1 u2 : V8) : V8 :=
  ⟨-(u1.x0 + u2.x0), -(u1.x1 + u2.x1), -(u1.x2 + u2.x2), -(u1.x3 + u2.x3),
   -(u1.x4 + u2.x4), -(u1.x5 + u2.x5), -(u1.x6 + u2.x6), -(u1.x7 + u2.x7)⟩

private lemma forward_partition_check :
    (tenV8List.all fun u1 =>
      fbarV8List.all fun u2 =>
        let target := negAddV8 u1 u2
        !(neutralLV8List.contains target) ||
          (disjBool (tenMemV8 u1) (fbarMemV8 u2) &&
           disjBool (tenMemV8 u1) (placesOfMemV8 target) &&
           disjBool (fbarMemV8 u2) (placesOfMemV8 target) &&
           coverBool (tenMemV8 u1) (fbarMemV8 u2) (placesOfMemV8 target))) = true := by
  decide +kernel

/-- **Forward partition for ALL ten + five-bar + neutral `L` (`CRY-1622`):**
    whenever `r1 + r2 + r3 = 0`, `{tenPlace r1}`, `fbarPlaces r2`, `placesOf r3` are pairwise
    disjoint and cover all `5` places. -/
theorem sum_zero_implies_partition (r1 r2 r3 : Vec8)
    (hr1 : r1 ∈ rl) (hr2 : r2 ∈ rl) (hr3 : r3 ∈ rl)
    (ht1 : isTen r1) (ht2 : isFbar r2) (ht3 : isNeutralL r3)
    (hsum : r1 + r2 + r3 = 0) :
    Disjoint (tenPlace r1) (fbarPlaces r2) ∧
    Disjoint (tenPlace r1) (placesOf r3) ∧
    Disjoint (fbarPlaces r2) (placesOf r3) ∧
    tenPlace r1 ∪ fbarPlaces r2 ∪ placesOf r3 = Finset.univ := by
  have hu1 : toV8 r1 ∈ tenV8List := by simp [tenV8List, mem_rlV8_of_mem hr1, isTenV8_eq, ht1]
  have hu2 : toV8 r2 ∈ fbarV8List := by simp [fbarV8List, mem_rlV8_of_mem hr2, isFbarV8_eq, ht2]
  have hu3 : toV8 r3 ∈ neutralLV8List := by simp [neutralLV8List, mem_rlV8_of_mem hr3, isNeutralLV8_eq, ht3]
  have hchk := List.all_eq_true.mp (List.all_eq_true.mp forward_partition_check (toV8 r1) hu1) (toV8 r2) hu2
  have htarg : negAddV8 (toV8 r1) (toV8 r2) = toV8 r3 := by
    have hz := (add3ZeroV8_iff r1 r2 r3).mpr hsum
    unfold add3ZeroV8 at hz
    simp only [decide_eq_true_eq] at hz
    rcases hz with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
    cases h_r3 : toV8 r3
    simp only [h_r3] at h0 h1 h2 h3 h4 h5 h6 h7
    unfold negAddV8
    congr 1 <;> linarith
  dsimp only at hchk
  rw [htarg] at hchk
  have hcontains : neutralLV8List.contains (toV8 r3) = true := List.contains_iff_mem.mpr hu3
  simp only [hcontains, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hchk
  have hd12 := disjBool_iff _ _ _ _ (mem_tenPlace_iff r1) (mem_fbarPlaces_iff r2)
  have hd13 := disjBool_iff _ _ _ _ (mem_tenPlace_iff r1) (mem_placesOf_iff r3)
  have hd23 := disjBool_iff _ _ _ _ (mem_fbarPlaces_iff r2) (mem_placesOf_iff r3)
  have hcov := coverBool_iff _ _ _ _ _ _ (mem_tenPlace_iff r1) (mem_fbarPlaces_iff r2) (mem_placesOf_iff r3)
  exact ⟨hd12.mp hchk.1.1.1, hd13.mp hchk.1.1.2, hd23.mp hchk.1.2, hcov.mp hchk.2⟩

private lemma exists_triple_check :
    (neutralLV8List.all fun u3 =>
      (List.finRange 5).all fun k =>
        placesOfMemV8 u3 k ||
          ecV8List.any fun u1 =>
            chargedLV8List.any fun u2 =>
              tenMemV8 u1 k && add3ZeroV8 u1 u2 u3) = true := by
  decide +kernel

/-- **Converse existence:** for every neutral joining root `r3` and every place `k ∉ placesOf r3`,
    there exist `r1, r2 ∈ rl` (`isTen r1`, `isFbar r2`, `tenPlace r1 = {k}`) with `r1 + r2 + r3 = 0`. -/
theorem joining_exists_at_complement (r3 : Vec8) (hr3 : r3 ∈ rl) (ht3 : isNeutralL r3)
    (k : Fin 5) (hk : k ∉ placesOf r3) :
    ∃ r1 ∈ rl, ∃ r2 ∈ rl, isTen r1 ∧ isFbar r2 ∧ tenPlace r1 = {k} ∧ r1 + r2 + r3 = 0 := by
  have hu3 : toV8 r3 ∈ neutralLV8List := by simp [neutralLV8List, mem_rlV8_of_mem hr3, isNeutralLV8_eq, ht3]
  have hchk := List.all_eq_true.mp (List.all_eq_true.mp exists_triple_check (toV8 r3) hu3) k (List.mem_finRange k)
  have hnk : placesOfMemV8 (toV8 r3) k = false := by
    by_contra ht
    simp only [Bool.not_eq_false] at ht
    exact hk ((mem_placesOf_iff r3 k).mpr ht)
  rw [hnk, Bool.false_or, List.any_eq_true] at hchk
  rcases hchk with ⟨u1, hu1_mem, hu2_any⟩
  rw [List.any_eq_true] at hu2_any
  rcases hu2_any with ⟨u2, hu2_mem, hcond⟩
  simp only [Bool.and_eq_true] at hcond
  rcases hcond with ⟨hten_k, hsum0⟩
  simp only [ecV8List, List.mem_filter, rlV8, List.mem_map, decide_eq_true_eq] at hu1_mem
  rcases hu1_mem with ⟨⟨r1, hr1, hr1_eq⟩, htk1⟩
  simp only [chargedLV8List, List.mem_filter, rlV8, List.mem_map] at hu2_mem
  rcases hu2_mem with ⟨⟨r2, hr2, hr2_eq⟩, hcl2⟩
  subst hr1_eq; subst hr2_eq
  rw [tickKindV8_eq] at htk1
  rw [isChargedLV8_eq, decide_eq_true_eq] at hcl2
  have ht1 : isTen r1 := Or.inr (Or.inr htk1)
  have hf2 : isFbar r2 := Or.inr hcl2.1
  have hsum : r1 + r2 + r3 = 0 := (add3ZeroV8_iff r1 r2 r3).mp hsum0
  have hcard1 : (tenPlace r1).card = 1 := (kind_place_cards r1 hr1).1 ht1
  have hk1 : k ∈ tenPlace r1 := (mem_tenPlace_iff r1 k).mpr hten_k
  have hsing : tenPlace r1 = {k} := by
    rcases Finset.card_eq_one.mp hcard1 with ⟨a, ha⟩
    rw [ha] at hk1 ⊢
    simp only [Finset.mem_singleton] at hk1
    rw [hk1]
  exact ⟨r1, hr1, r2, hr2, ht1, hf2, hsing, hsum⟩

/-- Places joined by a neutral lepton-doublet root `r3`. -/
def joinedPlaces (r3 : Vec8) : Finset (Fin 5) :=
  Finset.univ.filter fun k =>
    ∃ r1 ∈ rl, ∃ r2 ∈ rl, isTen r1 ∧ isFbar r2 ∧ tenPlace r1 = {k} ∧ r1 + r2 + r3 = 0

/-- **Corollary (`CRY-1622`):** one joining root on `{s, t}` joins exactly the `3 = 5 - 2`
    complementary places `Finset.univ \ placesOf r3`. -/
theorem joining_joins_three (r3 : Vec8) (hr3 : r3 ∈ rl) (ht3 : isNeutralL r3) :
    joinedPlaces r3 = Finset.univ \ placesOf r3 ∧ (joinedPlaces r3).card = 3 := by
  have heq : joinedPlaces r3 = Finset.univ \ placesOf r3 := by
    ext k
    simp only [joinedPlaces, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨r1, hr1, r2, hr2, ht1, hf2, hsing, hsum⟩
      have hpart := sum_zero_implies_partition r1 r2 r3 hr1 hr2 hr3 ht1 hf2 ht3 hsum
      intro hk3
      have hdk := Finset.disjoint_left.mp hpart.2.1
      exact hdk (by rw [hsing]; simp) hk3
    · intro hk
      exact joining_exists_at_complement r3 hr3 ht3 k hk
  refine ⟨heq, ?_⟩
  rw [heq, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  have hc2 : (placesOf r3).card = 2 := (kind_place_cards r3 hr3).2.2 ht3
  omega

end Physics.Masses.ThreeIsFiveMinusTwo
