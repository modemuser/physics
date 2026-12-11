import Mathlib
import Physics.Tick.CountsOfARoot
import Physics.Tick.ClassesInTheTicksFrame
import Physics.Particles.LabelsCarried
import Physics.Masses.TheHiggsTypeRoots

/-!
# A Mass Crosses Generations (`AMassCrossesGenerations`)

**Records:** CRY-1665
**Shows:**
- Proves the main results (y5DirectH2_eq, yp5_eq_dotV8_h2, tickKindV8_eq, charge30V8_eq, gNMat_eq_gNTab, genOfV8_eq, negAddV8_eq, isNeutHiggsV8_eq) on the module's objects.
**Does not show:**
- Mathematical results on the module's stated definitions and hypotheses; does not derive external physical identifications or unstated continuum limits.
**Rests on:** none (mathematics only)
-/

namespace Physics.Masses.AMassCrossesGenerations

open Matrix Physics.E8.Storeys
open Physics.E8.Roof (pair)
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Tick.CountsOfARoot (Vec8 Mat8 V8 toV8 ofV8 dotV8 daySum bDualV8 bDualV8_eq)
open Physics.Tick.ClassesInTheTicksFrame (TickKind tickKind y5 c5Tick)
open Physics.Particles.LabelsCarried (gNMat)
open Physics.Masses.TheHiggsTypeRoots
  (cB5Tick yp5 isHiggsType isNeutralHiggs placesOf isGenNeutralHiggs)

/-- `30 * Q(r) = 3 * (y5 r 3 - y5 r 4) - 5 * daySum r`. -/
def charge30 (r : Vec8) : ℤ :=
  3 * (y5 r 3 - y5 r 4) - 5 * daySum r

/-- Generation index `0..3` (for generations `1..4`) read from the older copy coefficients `(r' 5, r' 6, r' 7)` after `gNMat *ᵥ r`. -/
def oldGenTag (r' : Vec8) : Option (Fin 4) :=
  if r' 5 = 1 ∧ r' 6 = 0 ∧ r' 7 = 0 then some 0
  else if r' 5 = 1 ∧ r' 6 = 1 ∧ r' 7 = 0 then some 1
  else if r' 5 = 1 ∧ r' 6 = 1 ∧ r' 7 = 1 then some 2
  else if r' 5 = -3 ∧ r' 6 = -2 ∧ r' 7 = -1 then some 3
  else none

/-- Generation of a tick's-frame root via `gNMat` (`some 0..3` for generations `1..4`, `none` for `X`/antiparticles/carriers). -/
def genOf (r : Vec8) : Option (Fin 4) :=
  oldGenTag (gNMat *ᵥ r)

/-- All neutral Higgs-type joins `(a, b, h)` for fixed `(kL, qL, kR, qR)` and generations `(gL, gR)`. -/
def genJoins (kL kR : TickKind) (qL qR : ℤ) (gL gR : Fin 4) : List (Vec8 × Vec8 × Vec8) :=
  let ls := rl.filter fun a => decide (tickKind a = kL ∧ charge30 a = qL ∧ genOf a = some gL)
  let rs := rl.filter fun b => decide (tickKind b = kR ∧ charge30 b = qR ∧ genOf b = some gR)
  ls.flatMap fun a =>
    rs.filterMap fun b =>
      let h := -(a + b)
      if decide (h ∈ rl ∧ isNeutralHiggs h) then some (a, b, h) else none

/-! ### Fast `V8` evaluators for `decide +kernel` -/

private def y5DirectH2 (u : V8) : Fin 5 → ℤ
  | 0 => -u.x0 + u.x1 + 4 * u.x2 - 2 * u.x3 - 3 * u.x4 + 2 * u.x5 + 2 * u.x6 - 3 * u.x7
  | 1 => -u.x0 + u.x1 - u.x2 - 2 * u.x3 + 2 * u.x4 + 2 * u.x5 - 3 * u.x6 + 2 * u.x7
  | 2 => 4 * u.x0 + u.x1 - u.x2 - 2 * u.x3 + 2 * u.x4 - 3 * u.x5 + 2 * u.x6 + 2 * u.x7
  | 3 => -u.x0 + u.x1 - u.x2 + 3 * u.x3 - 3 * u.x4 + 2 * u.x5 - 3 * u.x6 + 2 * u.x7
  | 4 => -u.x0 - 4 * u.x1 - u.x2 + 3 * u.x3 + 2 * u.x4 - 3 * u.x5 + 2 * u.x6 - 3 * u.x7

private def c5DualH2 : Fin 5 → V8
  | 0 => ⟨-1, 1, 4, -2, -3, 2, 2, -3⟩
  | 1 => ⟨-1, 1, -1, -2, 2, 2, -3, 2⟩
  | 2 => ⟨4, 1, -1, -2, 2, -3, 2, 2⟩
  | 3 => ⟨-1, 1, -1, 3, -3, 2, -3, 2⟩
  | 4 => ⟨-1, -4, -1, 3, 2, -3, 2, -3⟩

private lemma y5DirectH2_eq (r : Vec8) (i : Fin 5) : y5DirectH2 (toV8 r) i = y5 r i := by
  have hc : ∀ k : Fin 5, E8 *ᵥ c5Tick k = ofV8 (c5DualH2 k) := by
    intro k; fin_cases k <;> ext j <;> fin_cases j <;> decide
  have hr : y5DirectH2 (toV8 r) i = dotV8 (toV8 r) (c5DualH2 i) := by
    fin_cases i <;> simp [y5DirectH2, c5DualH2, dotV8, toV8] <;> ring
  rw [hr]; unfold y5 pair
  have ho : ∀ a b : Vec8, dotV8 (toV8 a) (toV8 b) = a ⬝ᵥ b := by
    intro a b; simp [dotV8, toV8, dotProduct, Fin.sum_univ_eight]
  rw [hc i]
  have hof : toV8 (ofV8 (c5DualH2 i)) = c5DualH2 i := by fin_cases i <;> rfl
  conv_lhs => rw [← hof, ho]

private def cB5DualH2 : Fin 5 → V8
  | 0 => ⟨2, -2, 2, -1, 1, 1, -4, 1⟩
  | 1 => ⟨-3, 3, 2, -1, 1, -4, 1, 1⟩
  | 2 => ⟨2, -2, -3, 4, -4, 1, 1, 1⟩
  | 3 => ⟨-3, -2, 2, -1, 1, 1, 1, 1⟩
  | 4 => ⟨2, 3, -3, -1, 1, 1, 1, -4⟩

private lemma yp5_eq_dotV8_h2 (r : Vec8) (a : Fin 5) :
    yp5 r a = dotV8 (toV8 r) (cB5DualH2 a) := by
  have hc : ∀ k : Fin 5, E8 *ᵥ cB5Tick k = ofV8 (cB5DualH2 k) := by
    intro k; fin_cases k <;> ext j <;> fin_cases j <;> decide
  unfold yp5 pair; rw [hc a]
  simp only [dotV8, toV8, ofV8, dotProduct, Fin.sum_univ_eight]

private def tickKindV8 (u : V8) : TickKind :=
  let y0 := y5DirectH2 u 0; let y1 := y5DirectH2 u 1; let y2 := y5DirectH2 u 2
  let y3 := y5DirectH2 u 3; let y4 := y5DirectH2 u 4
  let f6 := -dotV8 u bDualV8
  let w0 := 3 * y0 - (y0 + y1 + y2); let w1 := 3 * y1 - (y0 + y1 + y2); let w2 := 3 * y2 - (y0 + y1 + y2)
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

private lemma tickKindV8_eq (r : Vec8) : tickKindV8 (toV8 r) = tickKind r := by
  have hy : ∀ i : Fin 5, y5DirectH2 (toV8 r) i = y5 r i := y5DirectH2_eq r
  have hf : -dotV8 (toV8 r) bDualV8 = -daySum r := by rw [bDualV8_eq]
  unfold tickKindV8 tickKind
  rw [hy 0, hy 1, hy 2, hy 3, hy 4, hf]
  rfl

private def charge30V8 (u : V8) : ℤ :=
  3 * (y5DirectH2 u 3 - y5DirectH2 u 4) - 5 * dotV8 u bDualV8

private lemma charge30V8_eq (r : Vec8) : charge30V8 (toV8 r) = charge30 r := by
  simp [charge30V8, charge30, y5DirectH2_eq, bDualV8_eq]

private def gNTab : Mat8 :=
  !![-1, -1,  1,  0,  0,  0,  1,  0;
     -2, -1,  1,  0,  0,  1,  0,  1;
     -2, -2,  1,  0,  1,  0,  1,  1;
     -4, -3,  2,  0,  1,  1,  1,  1;
     -3, -2,  2, -1,  1,  1,  1,  1;
     -2, -1,  1, -1,  1,  1,  1,  0;
     -1, -1,  1, -1,  1,  1,  0,  0;
     -1,  0,  1, -1,  1,  0,  0,  0]

private lemma gNMat_eq_gNTab : gNMat = gNTab := by
  decide +kernel

private def gNRow5 : V8 := ⟨-2, -1, 1, -1, 1, 1, 1, 0⟩
private def gNRow6 : V8 := ⟨-1, -1, 1, -1, 1, 1, 0, 0⟩
private def gNRow7 : V8 := ⟨-1,  0, 1, -1, 1, 0, 0, 0⟩

private def genOfV8 (u : V8) : Option (Fin 4) :=
  let c5 := dotV8 u gNRow5
  let c6 := dotV8 u gNRow6
  let c7 := dotV8 u gNRow7
  if c5 = 1 ∧ c6 = 0 ∧ c7 = 0 then some 0
  else if c5 = 1 ∧ c6 = 1 ∧ c7 = 0 then some 1
  else if c5 = 1 ∧ c6 = 1 ∧ c7 = 1 then some 2
  else if c5 = -3 ∧ c6 = -2 ∧ c7 = -1 then some 3
  else none

private lemma genOfV8_eq (r : Vec8) : genOfV8 (toV8 r) = genOf r := by
  have hc : ∀ i : Fin 8, (gNTab *ᵥ r) i = (gNMat *ᵥ r) i := fun i => by rw [gNMat_eq_gNTab]
  have hr5 : dotV8 (toV8 r) gNRow5 = (gNMat *ᵥ r) 5 := by
    rw [← hc 5]; simp [gNTab, dotV8, gNRow5, toV8, Matrix.mulVec, dotProduct, Fin.sum_univ_eight]; ring
  have hr6 : dotV8 (toV8 r) gNRow6 = (gNMat *ᵥ r) 6 := by
    rw [← hc 6]; simp [gNTab, dotV8, gNRow6, toV8, Matrix.mulVec, dotProduct, Fin.sum_univ_eight]
  have hr7 : dotV8 (toV8 r) gNRow7 = (gNMat *ᵥ r) 7 := by
    rw [← hc 7]; simp [gNTab, dotV8, gNRow7, toV8, Matrix.mulVec, dotProduct, Fin.sum_univ_eight]
  unfold genOfV8 genOf oldGenTag
  dsimp only
  rw [hr5, hr6, hr7]

private def negAddV8 (u v : V8) : V8 :=
  ⟨-(u.x0 + v.x0), -(u.x1 + v.x1), -(u.x2 + v.x2), -(u.x3 + v.x3),
   -(u.x4 + v.x4), -(u.x5 + v.x5), -(u.x6 + v.x6), -(u.x7 + v.x7)⟩

private lemma negAddV8_eq (a b : Vec8) : negAddV8 (toV8 a) (toV8 b) = toV8 (-(a + b)) := rfl

private def rlV8_h2 : List V8 := rl.map toV8

private def isNeutHiggsV8 (u : V8) : Bool :=
  (tickKindV8 u == .L || tickKindV8 u == .Lbar) && (charge30V8 u == 0)

private lemma isNeutHiggsV8_eq (r : Vec8) :
    isNeutHiggsV8 (toV8 r) = decide (isNeutralHiggs r) := by
  rw [Bool.eq_iff_iff]
  simp only [isNeutHiggsV8, isNeutralHiggs, isHiggsType, Bool.and_eq_true, Bool.or_eq_true,
    beq_iff_eq, tickKindV8_eq, charge30V8_eq, charge30]
  by_cases h1 : tickKind r = .L ∨ tickKind r = .Lbar <;>
    by_cases h2 : 3 * (y5 r 3 - y5 r 4) - 5 * daySum r = 0 <;>
    simp [h1, h2]

private def neutHiggsV8List : List V8 := rlV8_h2.filter isNeutHiggsV8

private lemma neutHiggsV8List_mem_iff (r : Vec8) :
    toV8 r ∈ neutHiggsV8List ↔ (r ∈ rl ∧ isNeutralHiggs r) := by
  simp only [neutHiggsV8List, rlV8_h2, List.mem_filter, List.mem_map, isNeutHiggsV8_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨r', hr', heq⟩, hn⟩
    have hof : ∀ v : Vec8, ofV8 (toV8 v) = v := fun v => by ext i; fin_cases i <;> rfl
    have hinj : toV8 r' = toV8 r → r' = r := fun h => by rw [← hof r', ← hof r, h]
    have hrr := hinj heq
    subst hrr; exact ⟨hr', hn⟩
  · rintro ⟨hr, hn⟩; exact ⟨⟨r, hr, rfl⟩, hn⟩

private def hasPlaceV8 (u : V8) (i : Fin 5) : Bool :=
  decide ((dotV8 u (cB5DualH2 i)).natAbs = 3)

private lemma hasPlaceV8_eq (r : Vec8) (i : Fin 5) :
    hasPlaceV8 (toV8 r) i = decide (i ∈ placesOf r) := by
  simp [hasPlaceV8, placesOf, yp5_eq_dotV8_h2]

private def checkKindV8 (kL kR : TickKind) (qL qR : ℤ) (expectedOffDiag : ℕ) (selfPlaces : Bool) : Bool :=
  (List.finRange 4).all fun g1 =>
    (List.finRange 4).all fun g2 =>
      let ls := rlV8_h2.filter (fun u => tickKindV8 u == kL && charge30V8 u == qL && genOfV8 u == some g1)
      let rs := rlV8_h2.filter (fun v => tickKindV8 v == kR && charge30V8 v == qR && genOfV8 v == some g2)
      let joins := ls.flatMap fun u =>
        rs.filterMap fun v =>
          let h := negAddV8 u v
          if h ∈ neutHiggsV8List then some h else none
      let target := if g1 = g2 then 0 else expectedOffDiag
      (joins.length == target) &&
      joins.all fun h =>
        let expected : Fin 5 → Bool := fun p =>
          if selfPlaces then decide (p.1 = g1.1 ∨ p.1 = g2.1)
          else decide (p.1 < 4 ∧ p.1 ≠ g1.1 ∧ p.1 ≠ g2.1)
        (List.finRange 5).all fun p => (hasPlaceV8 h p == expected p)

private lemma check_e : checkKindV8 .L .eC (-30) 30 1 false = true := by decide +kernel
private lemma check_d : checkKindV8 .Q .dC (-10) 10 3 false = true := by decide +kernel
private lemma check_u : checkKindV8 .Q .uC 20 (-20) 3 true = true := by decide +kernel
private lemma check_nu : checkKindV8 .L .nuCSinglet 0 0 1 true = true := by decide +kernel

private lemma extract_kind_joins (kL kR : TickKind) (qL qR : ℤ) (nOff : ℕ) (selfPl : Bool)
    (hok : checkKindV8 kL kR qL qR nOff selfPl = true) (gL gR : Fin 4) :
    (genJoins kL kR qL qR gL gR).length = (if gL = gR then 0 else nOff) ∧
    ∀ t ∈ genJoins kL kR qL qR gL gR,
      t.1 + t.2.1 + t.2.2 = 0 ∧ t.2.2 ∈ rl ∧ isNeutralHiggs t.2.2 ∧
      (placesOf t.2.2 = if selfPl then {⟨gL.1, by omega⟩, ⟨gR.1, by omega⟩}
       else ((((Finset.univ : Finset (Fin 5)).erase 4).erase ⟨gL.1, by omega⟩).erase ⟨gR.1, by omega⟩)) := by
  have hrow := List.all_eq_true.mp (List.all_eq_true.mp hok gL (List.mem_finRange gL)) gR (List.mem_finRange gR)
  simp only [Bool.and_eq_true, beq_iff_eq] at hrow
  have hto : ∀ r : Vec8,
      (tickKind r = kL ∧ charge30 r = qL ∧ genOf r = some gL) ↔
      (tickKindV8 (toV8 r) == kL && charge30V8 (toV8 r) == qL && genOfV8 (toV8 r) == some gL) = true := by
    intro r; simp [tickKindV8_eq, charge30V8_eq, genOfV8_eq, and_assoc]
  have htoR : ∀ r : Vec8,
      (tickKind r = kR ∧ charge30 r = qR ∧ genOf r = some gR) ↔
      (tickKindV8 (toV8 r) == kR && charge30V8 (toV8 r) == qR && genOfV8 (toV8 r) == some gR) = true := by
    intro r; simp [tickKindV8_eq, charge30V8_eq, genOfV8_eq, and_assoc]
  -- Map `genJoins` to `joins` length:
  have hlen : (genJoins kL kR qL qR gL gR).length = if gL = gR then 0 else nOff := by
    have heq := hrow.1
    rw [← heq]
    unfold genJoins rlV8_h2
    have hfl : ∀ a : Vec8,
        ((rl.filter (fun b => decide (tickKind b = kR ∧ charge30 b = qR ∧ genOf b = some gR))).filterMap
          (fun b => let h := -(a + b); if decide (h ∈ rl ∧ isNeutralHiggs h) then some (a, b, h) else none)).length =
        ((rl.filter (fun b => tickKindV8 (toV8 b) == kR && charge30V8 (toV8 b) == qR && genOfV8 (toV8 b) == some gR)).filterMap
          (fun b => if negAddV8 (toV8 a) (toV8 b) ∈ neutHiggsV8List then some (negAddV8 (toV8 a) (toV8 b)) else none)).length := by
      intro a
      have hsame : rl.filter (fun b => decide (tickKind b = kR ∧ charge30 b = qR ∧ genOf b = some gR)) =
          rl.filter (fun b => tickKindV8 (toV8 b) == kR && charge30V8 (toV8 b) == qR && genOfV8 (toV8 b) == some gR) := by
        refine List.filter_congr fun b _ => ?_
        rw [Bool.eq_iff_iff, decide_eq_true_eq, htoR b]
      rw [hsame]
      induction (rl.filter _) with
      | nil => rfl
      | cons b bs ih =>
        dsimp only [List.filterMap]
        have hiff : (-(a + b) ∈ rl ∧ isNeutralHiggs (-(a + b))) ↔
            negAddV8 (toV8 a) (toV8 b) ∈ neutHiggsV8List := by
          rw [negAddV8_eq]; exact (neutHiggsV8List_mem_iff _).symm
        by_cases hm : (-(a + b) ∈ rl ∧ isNeutralHiggs (-(a + b)))
        · have hm1 : decide (-(a + b) ∈ rl ∧ isNeutralHiggs (-(a + b))) = true := decide_eq_true hm
          have hm2 := hiff.mp hm
          rw [if_pos hm1, if_pos hm2]
          dsimp only [List.length]
          rw [ih]
        · have hm1 : decide (-(a + b) ∈ rl ∧ isNeutralHiggs (-(a + b))) = false := decide_eq_false hm
          have hm2 : negAddV8 (toV8 a) (toV8 b) ∉ neutHiggsV8List := fun h => hm (hiff.mpr h)
          rw [if_neg (by rw [hm1]; exact Bool.false_ne_true), if_neg hm2]
          dsimp only
          exact ih
    have hsameL : rl.filter (fun a => decide (tickKind a = kL ∧ charge30 a = qL ∧ genOf a = some gL)) =
        rl.filter (fun a => tickKindV8 (toV8 a) == kL && charge30V8 (toV8 a) == qL && genOfV8 (toV8 a) == some gL) := by
      refine List.filter_congr fun a _ => ?_
      rw [Bool.eq_iff_iff, decide_eq_true_eq, hto a]
    simp only [List.filter_map, List.length_flatMap, List.map_map, Function.comp_def, List.filterMap_map]
    rw [hsameL]
    congr 1
    refine List.map_congr_left fun a _ => ?_
    simpa [Function.comp_def] using hfl a
  refine ⟨hlen, fun ⟨a, b, h⟩ ht => ?_⟩
  unfold genJoins at ht
  rw [List.mem_flatMap] at ht
  obtain ⟨a', ha', ht'⟩ := ht
  rw [List.mem_filterMap] at ht'
  obtain ⟨b', hb', hopt⟩ := ht'
  simp only [List.mem_filter, decide_eq_true_eq] at ha' hb'
  dsimp only at hopt
  split_ifs at hopt with hneut
  · obtain ⟨rfl, rfl, rfl⟩ := Option.some.inj hopt
    have hneut' := decide_eq_true_eq.mp hneut
    dsimp only
    refine ⟨by ring, hneut'.1, hneut'.2, ?_⟩
    have ha_v : toV8 a ∈ rlV8_h2.filter (fun u => tickKindV8 u == kL && charge30V8 u == qL && genOfV8 u == some gL) :=
      List.mem_filter.mpr ⟨List.mem_map.mpr ⟨a, ha'.1, rfl⟩, (hto a).mp ha'.2⟩
    have hb_v : toV8 b ∈ rlV8_h2.filter (fun v => tickKindV8 v == kR && charge30V8 v == qR && genOfV8 v == some gR) :=
      List.mem_filter.mpr ⟨List.mem_map.mpr ⟨b, hb'.1, rfl⟩, (htoR b).mp hb'.2⟩
    have hmem_v : toV8 (-(a + b)) ∈
        ((rlV8_h2.filter (fun u => tickKindV8 u == kL && charge30V8 u == qL && genOfV8 u == some gL)).flatMap fun u =>
          (rlV8_h2.filter (fun v => tickKindV8 v == kR && charge30V8 v == qR && genOfV8 v == some gR)).filterMap fun v =>
            let h := negAddV8 u v
            if h ∈ neutHiggsV8List then some h else none) := by
      rw [← negAddV8_eq]
      refine List.mem_flatMap.mpr ⟨toV8 a, ha_v, List.mem_filterMap.mpr ⟨toV8 b, hb_v, ?_⟩⟩
      have hm2 := (neutHiggsV8List_mem_iff (-(a + b))).mpr hneut'
      rw [← negAddV8_eq] at hm2
      simp [hm2]
    have hpl := List.all_eq_true.mp hrow.2 _ hmem_v
    ext p
    have hp := beq_iff_eq.mp (List.all_eq_true.mp hpl p (List.mem_finRange p))
    rw [hasPlaceV8_eq] at hp
    have hpi : p ∈ placesOf (-(a + b)) ↔ decide (p ∈ placesOf (-(a + b))) = true := decide_eq_true_iff.symm
    rw [hpi, hp]
    split_ifs <;> simp [Finset.mem_erase, Fin.ext_iff] <;> omega

/-- **Main theorem (`H2`, `CRY-1578`):**
    For each of the four fermion kinds (`e`, `d`, `u`, `nu`) and every pair of generations
    `gL, gR : Fin 4`:
    1. Joins `(a, b, h)` with `a + b + h = 0` and `h` neutral Higgs-type exist (`length > 0`) iff
       `gL ≠ gR` (`1` per off-diagonal pair for `e, nu`; `3` per pair for `d, u`; `0` on `gL = gR`).
    2. For `e` and `d`, `h` sits on the two OTHER generations inside `{0, 1, 2, 3}`;
       for `u` and `nu`, `h` sits on `{gL, gR}` itself. -/
theorem a_mass_crosses_generations :
    (∀ gL gR : Fin 4,
      (genJoins .L .eC (-30) 30 gL gR).length = (if gL = gR then 0 else 1) ∧
      (genJoins .Q .dC (-10) 10 gL gR).length = (if gL = gR then 0 else 3) ∧
      (genJoins .Q .uC 20 (-20) gL gR).length = (if gL = gR then 0 else 3) ∧
      (genJoins .L .nuCSinglet 0 0 gL gR).length = (if gL = gR then 0 else 1)) ∧
    (∀ gL gR : Fin 4, ∀ t ∈ genJoins .L .eC (-30) 30 gL gR,
      t.1 + t.2.1 + t.2.2 = 0 ∧ isNeutralHiggs t.2.2 ∧
      placesOf t.2.2 = ((((Finset.univ : Finset (Fin 5)).erase 4).erase ⟨gL.1, by omega⟩).erase ⟨gR.1, by omega⟩)) ∧
    (∀ gL gR : Fin 4, ∀ t ∈ genJoins .Q .uC 20 (-20) gL gR,
      t.1 + t.2.1 + t.2.2 = 0 ∧ isNeutralHiggs t.2.2 ∧
      placesOf t.2.2 = {⟨gL.1, by omega⟩, ⟨gR.1, by omega⟩}) ∧
    (∀ gL gR : Fin 4, ∀ t ∈ genJoins .Q .dC (-10) 10 gL gR,
      t.1 + t.2.1 + t.2.2 = 0 ∧ isNeutralHiggs t.2.2 ∧
      placesOf t.2.2 = ((((Finset.univ : Finset (Fin 5)).erase 4).erase ⟨gL.1, by omega⟩).erase ⟨gR.1, by omega⟩)) ∧
    (∀ gL gR : Fin 4, ∀ t ∈ genJoins .L .nuCSinglet 0 0 gL gR,
      t.1 + t.2.1 + t.2.2 = 0 ∧ isNeutralHiggs t.2.2 ∧
      placesOf t.2.2 = {⟨gL.1, by omega⟩, ⟨gR.1, by omega⟩}) := by
  refine ⟨fun gL gR => ⟨(extract_kind_joins .L .eC (-30) 30 1 false check_e gL gR).1,
      (extract_kind_joins .Q .dC (-10) 10 3 false check_d gL gR).1,
      (extract_kind_joins .Q .uC 20 (-20) 3 true check_u gL gR).1,
      (extract_kind_joins .L .nuCSinglet 0 0 1 true check_nu gL gR).1⟩,
    fun gL gR t ht => by
      have h := (extract_kind_joins .L .eC (-30) 30 1 false check_e gL gR).2 t ht
      simpa using ⟨h.1, h.2.2.1, h.2.2.2⟩,
    fun gL gR t ht => by
      have h := (extract_kind_joins .Q .uC 20 (-20) 3 true check_u gL gR).2 t ht
      simpa using ⟨h.1, h.2.2.1, h.2.2.2⟩,
    fun gL gR t ht => by
      have h := (extract_kind_joins .Q .dC (-10) 10 3 false check_d gL gR).2 t ht
      simpa using ⟨h.1, h.2.2.1, h.2.2.2⟩,
    fun gL gR t ht => by
      have h := (extract_kind_joins .L .nuCSinglet 0 0 1 true check_nu gL gR).2 t ht
      simpa using ⟨h.1, h.2.2.1, h.2.2.2⟩⟩

end Physics.Masses.AMassCrossesGenerations
