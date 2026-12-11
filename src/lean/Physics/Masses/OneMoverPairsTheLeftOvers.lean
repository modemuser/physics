import Mathlib
import Physics.Tick.CountsOfARoot
import Physics.Tick.ClassesInTheTicksFrame
import Physics.Masses.TheHiggsTypeRoots
import Physics.Particles.TheFiveChi
import Physics.Masses.ThreeIsFiveMinusTwo

/-!
# One Mover Pairs the Left-Overs (`OneMoverPairsTheLeftOvers`)

**Records:** CRY-1710
**Shows:**
- Proves the main results (E8_mulVec_mover4X, pair_mover4X_eq_dotV8, mover_is_valid, counts_check, ortho_check, cert_check, one_mover_pairs_leftovers) on the module's objects.
**Does not show:**
- Mathematical results on the module's stated definitions and hypotheses; does not derive external physical identifications or unstated continuum limits.
**Rests on:** none (mathematics only)
-/

namespace Physics.Masses.OneMoverPairsTheLeftOvers

open Matrix Physics.E8.Storeys
open Physics.E8.Roof (pair)
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Tick.CountsOfARoot (Vec8 V8 toV8 ofV8 dotV8)
open Physics.Tick.ClassesInTheTicksFrame (TickKind tickKind)
open Physics.Particles.TheFiveChi (chiFive chiFiveDualV8 pair_chiFive_eq_dotV8)

def mover4X : Vec8 := ![0, 0, 1, 1, 1, 1, 1, 1]
def mover4XV8 : V8 := ⟨0, 0, 1, 1, 1, 1, 1, 1⟩
def mover4XDualV8 : V8 := ⟨-1, -1, 1, 0, 0, 0, 0, 1⟩

private lemma E8_mulVec_mover4X : E8 *ᵥ mover4X = ofV8 mover4XDualV8 := by
  ext j; fin_cases j <;> decide

lemma pair_mover4X_eq_dotV8 (r : Vec8) :
    pair r mover4X = dotV8 (toV8 r) mover4XDualV8 := by
  unfold pair
  rw [E8_mulVec_mover4X]
  simp only [dotProduct, dotV8, toV8, ofV8, Fin.sum_univ_eight]

def isMatterKind (k : TickKind) : Bool :=
  match k with
  | .Q | .Qbar | .uC | .uBar | .eC | .eBar | .dC | .dBar | .L | .Lbar => true
  | _ => false

def isFbarKind (k : TickKind) : Bool :=
  match k with
  | .dC | .dBar | .L | .Lbar => true
  | _ => false

def isTenKind (k : TickKind) : Bool :=
  match k with
  | .Q | .Qbar | .uC | .uBar | .eC | .eBar => true
  | _ => false

/-- Places of any matter root via `chiFive` (`0..4` = `1, 2, 3, 4, X`). -/
def meetsPlaceV8 (k : TickKind) (u : V8) (p : Fin 5) : Bool :=
  match k with
  | .Q | .Qbar | .dC | .dBar => decide (dotV8 u (chiFiveDualV8 p) ≠ 0)
  | .uC | .uBar | .L | .Lbar => decide (dotV8 u (chiFiveDualV8 p) = 0)
  | .eC | .eBar => decide ((dotV8 u (chiFiveDualV8 p)).natAbs = 2)
  | _ => false

def inThree123V8 (k : TickKind) (u : V8) : Bool :=
  isMatterKind k && !meetsPlaceV8 k u 3 && !meetsPlaceV8 k u 4

def fbarOn4XV8 (k : TickKind) (u : V8) : Bool :=
  isFbarKind k && !meetsPlaceV8 k u 0 && !meetsPlaceV8 k u 1 && !meetsPlaceV8 k u 2

def pairedLeftoverV8 (k : TickKind) (u : V8) : Bool :=
  isMatterKind k && !inThree123V8 k u && !fbarOn4XV8 k u

def addV8 (u v : V8) : V8 :=
  ⟨u.x0 + v.x0, u.x1 + v.x1, u.x2 + v.x2, u.x3 + v.x3,
   u.x4 + v.x4, u.x5 + v.x5, u.x6 + v.x6, u.x7 + v.x7⟩

/-- Explicit `50`-pair certificate (`(a, a + mover4X)`). -/
def pairs50V8 : List (V8 × V8) :=
  [ (⟨-2,-3,-4,-6,-5,-4,-3,-2⟩, ⟨-2,-3,-3,-5,-4,-3,-2,-1⟩),
    (⟨-2,-2,-4,-5,-4,-3,-2,-1⟩, ⟨-2,-2,-3,-4,-3,-2,-1, 0⟩),
    (⟨-1,-2,-3,-5,-4,-3,-2,-1⟩, ⟨-1,-2,-2,-4,-3,-2,-1, 0⟩),
    (⟨-1,-2,-3,-4,-3,-3,-2,-1⟩, ⟨-1,-2,-2,-3,-2,-2,-1, 0⟩),
    (⟨-1,-2,-3,-4,-3,-2,-2,-1⟩, ⟨-1,-2,-2,-3,-2,-1,-1, 0⟩),
    (⟨-1,-2,-3,-4,-3,-2,-1,-1⟩, ⟨-1,-2,-2,-3,-2,-1, 0, 0⟩),
    (⟨-1,-1,-2,-3,-3,-2,-2,-1⟩, ⟨-1,-1,-1,-2,-2,-1,-1, 0⟩),
    (⟨-1,-1,-2,-3,-3,-2,-1,-1⟩, ⟨-1,-1,-1,-2,-2,-1, 0, 0⟩),
    (⟨-1,-1,-2,-3,-2,-2,-2,-1⟩, ⟨-1,-1,-1,-2,-1,-1,-1, 0⟩),
    (⟨-1,-1,-2,-3,-2,-2,-1,-1⟩, ⟨-1,-1,-1,-2,-1,-1, 0, 0⟩),
    (⟨-1,-1,-2,-3,-2,-1,-1,-1⟩, ⟨-1,-1,-1,-2,-1, 0, 0, 0⟩),
    (⟨-1,-1,-2,-2,-2,-2,-2,-1⟩, ⟨-1,-1,-1,-1,-1,-1,-1, 0⟩),
    (⟨-1,-1,-2,-2,-2,-2,-1,-1⟩, ⟨-1,-1,-1,-1,-1,-1, 0, 0⟩),
    (⟨-1,-1,-2,-2,-2,-1,-1,-1⟩, ⟨-1,-1,-1,-1,-1, 0, 0, 0⟩),
    (⟨-1,-1,-2,-2,-1,-1,-1,-1⟩, ⟨-1,-1,-1,-1, 0, 0, 0, 0⟩),
    (⟨-1, 0,-1,-1,-1,-1,-1,-1⟩, ⟨-1, 0, 0, 0, 0, 0, 0, 0⟩),
    (⟨ 0,-1,-1,-2,-2,-2,-1,-1⟩, ⟨ 0,-1, 0,-1,-1,-1, 0, 0⟩),
    (⟨ 0,-1,-1,-2,-2,-1,-1,-1⟩, ⟨ 0,-1, 0,-1,-1, 0, 0, 0⟩),
    (⟨ 0,-1,-1,-2,-1,-1,-1,-1⟩, ⟨ 0,-1, 0,-1, 0, 0, 0, 0⟩),
    (⟨ 0,-1,-1,-1,-1,-1,-1,-1⟩, ⟨ 0,-1, 0, 0, 0, 0, 0, 0⟩),
    (⟨ 0, 0,-1,-1,-1,-1,-1, 0⟩, ⟨ 0, 0, 0, 0, 0, 0, 0, 1⟩),
    (⟨ 0, 0,-1,-1,-1,-1, 0, 0⟩, ⟨ 0, 0, 0, 0, 0, 0, 1, 1⟩),
    (⟨ 0, 0,-1,-1,-1, 0, 0, 0⟩, ⟨ 0, 0, 0, 0, 0, 1, 1, 1⟩),
    (⟨ 0, 0,-1,-1, 0, 0, 0, 0⟩, ⟨ 0, 0, 0, 0, 1, 1, 1, 1⟩),
    (⟨ 0, 0,-1, 0, 0, 0, 0, 0⟩, ⟨ 0, 0, 0, 1, 1, 1, 1, 1⟩),
    (⟨ 0, 0, 0,-1,-1,-1,-1,-1⟩, ⟨ 0, 0, 1, 0, 0, 0, 0, 0⟩),
    (⟨ 0, 0, 0, 0,-1,-1,-1,-1⟩, ⟨ 0, 0, 1, 1, 0, 0, 0, 0⟩),
    (⟨ 0, 0, 0, 0, 0,-1,-1,-1⟩, ⟨ 0, 0, 1, 1, 1, 0, 0, 0⟩),
    (⟨ 0, 0, 0, 0, 0, 0,-1,-1⟩, ⟨ 0, 0, 1, 1, 1, 1, 0, 0⟩),
    (⟨ 0, 0, 0, 0, 0, 0, 0,-1⟩, ⟨ 0, 0, 1, 1, 1, 1, 1, 0⟩),
    (⟨ 0, 1, 0, 0, 0, 0, 0, 0⟩, ⟨ 0, 1, 1, 1, 1, 1, 1, 1⟩),
    (⟨ 0, 1, 0, 1, 0, 0, 0, 0⟩, ⟨ 0, 1, 1, 2, 1, 1, 1, 1⟩),
    (⟨ 0, 1, 0, 1, 1, 0, 0, 0⟩, ⟨ 0, 1, 1, 2, 2, 1, 1, 1⟩),
    (⟨ 0, 1, 0, 1, 1, 1, 0, 0⟩, ⟨ 0, 1, 1, 2, 2, 2, 1, 1⟩),
    (⟨ 1, 0, 0, 0, 0, 0, 0, 0⟩, ⟨ 1, 0, 1, 1, 1, 1, 1, 1⟩),
    (⟨ 1, 1, 1, 1, 0, 0, 0, 0⟩, ⟨ 1, 1, 2, 2, 1, 1, 1, 1⟩),
    (⟨ 1, 1, 1, 1, 1, 0, 0, 0⟩, ⟨ 1, 1, 2, 2, 2, 1, 1, 1⟩),
    (⟨ 1, 1, 1, 1, 1, 1, 0, 0⟩, ⟨ 1, 1, 2, 2, 2, 2, 1, 1⟩),
    (⟨ 1, 1, 1, 1, 1, 1, 1, 0⟩, ⟨ 1, 1, 2, 2, 2, 2, 2, 1⟩),
    (⟨ 1, 1, 1, 2, 1, 0, 0, 0⟩, ⟨ 1, 1, 2, 3, 2, 1, 1, 1⟩),
    (⟨ 1, 1, 1, 2, 1, 1, 0, 0⟩, ⟨ 1, 1, 2, 3, 2, 2, 1, 1⟩),
    (⟨ 1, 1, 1, 2, 1, 1, 1, 0⟩, ⟨ 1, 1, 2, 3, 2, 2, 2, 1⟩),
    (⟨ 1, 1, 1, 2, 2, 1, 0, 0⟩, ⟨ 1, 1, 2, 3, 3, 2, 1, 1⟩),
    (⟨ 1, 1, 1, 2, 2, 1, 1, 0⟩, ⟨ 1, 1, 2, 3, 3, 2, 2, 1⟩),
    (⟨ 1, 2, 2, 3, 2, 1, 0, 0⟩, ⟨ 1, 2, 3, 4, 3, 2, 1, 1⟩),
    (⟨ 1, 2, 2, 3, 2, 1, 1, 0⟩, ⟨ 1, 2, 3, 4, 3, 2, 2, 1⟩),
    (⟨ 1, 2, 2, 3, 2, 2, 1, 0⟩, ⟨ 1, 2, 3, 4, 3, 3, 2, 1⟩),
    (⟨ 1, 2, 2, 4, 3, 2, 1, 0⟩, ⟨ 1, 2, 3, 5, 4, 3, 2, 1⟩),
    (⟨ 2, 2, 3, 4, 3, 2, 1, 0⟩, ⟨ 2, 2, 4, 5, 4, 3, 2, 1⟩),
    (⟨ 2, 3, 3, 5, 4, 3, 2, 1⟩, ⟨ 2, 3, 4, 6, 5, 4, 3, 2⟩) ]

private def rlV8 : List V8 := rl.map toV8

private lemma mover_is_valid : mover4X ∈ rl ∧ tickKind mover4X = .nuCSinglet := by
  exact ⟨by decide +kernel, by decide +kernel⟩

private lemma counts_check :
    (rl.countP fun r => inThree123V8 (tickKind r) (toV8 r)) = 90 ∧
    (rl.countP fun r => fbarOn4XV8 (tickKind r) (toV8 r)) = 10 ∧
    (rl.countP fun r => pairedLeftoverV8 (tickKind r) (toV8 r)) = 100 := by
  decide +kernel

private lemma ortho_check :
    (rl.all fun r =>
      let u := toV8 r
      let k := tickKind r
      !(inThree123V8 k u || fbarOn4XV8 k u) || decide (dotV8 u mover4XDualV8 = 0)) = true := by
  decide +kernel

private def flatPairs : List V8 := pairs50V8.flatMap fun p => [p.1, p.2]

private lemma cert_check :
    pairs50V8.length = 50 ∧
    flatPairs.Nodup ∧
    (pairs50V8.all fun p => decide (p.2 = addV8 p.1 mover4XV8)) = true ∧
    (flatPairs.all fun u => rlV8.contains u) = true ∧
    (rl.all fun r =>
      let u := toV8 r
      !pairedLeftoverV8 (tickKind r) u || flatPairs.contains u) = true := by
  decide +kernel

/-- **Main theorem (`E4`):** the single mover `4 > X` is orthogonal to all `90` roots in `{1,2,3}`
    and the `10` five-bars on `{4, X}`, and pairs all `100` remaining leftover matter roots into
    `50` disjoint pairs `b = a + mover4X`. -/
theorem one_mover_pairs_leftovers :
    (mover4X ∈ rl ∧ tickKind mover4X = .nuCSinglet) ∧
    (∀ r ∈ rl, inThree123V8 (tickKind r) (toV8 r) = true ∨ fbarOn4XV8 (tickKind r) (toV8 r) = true →
      pair r mover4X = 0) ∧
    (pairs50V8.length = 50 ∧ flatPairs.Nodup ∧
      ∀ p ∈ pairs50V8, p.2 = addV8 p.1 mover4XV8 ∧ p.1 ∈ rlV8 ∧ p.2 ∈ rlV8) ∧
    (∀ r ∈ rl, pairedLeftoverV8 (tickKind r) (toV8 r) = true → toV8 r ∈ flatPairs) := by
  refine ⟨mover_is_valid, ?_, ?_, ?_⟩
  · intro r hr hor
    have hc := List.all_eq_true.mp ortho_check r hr
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_true_eq] at hc
    rw [pair_mover4X_eq_dotV8]
    rcases hc with ⟨h1, h2⟩ | h0
    · rcases hor with ht | hf <;> simp_all
    · exact h0
  · refine ⟨cert_check.1, cert_check.2.1, fun p hp => ?_⟩
    have heq := decide_eq_true_eq.mp (List.all_eq_true.mp cert_check.2.2.1 p hp)
    have h1 : p.1 ∈ flatPairs := List.mem_flatMap.mpr ⟨p, hp, by simp⟩
    have h2 : p.2 ∈ flatPairs := List.mem_flatMap.mpr ⟨p, hp, by simp⟩
    have hm1 := List.contains_iff_mem.mp (List.all_eq_true.mp cert_check.2.2.2.1 p.1 h1)
    have hm2 := List.contains_iff_mem.mp (List.all_eq_true.mp cert_check.2.2.2.1 p.2 h2)
    exact ⟨heq, hm1, hm2⟩
  · intro r hr hpl
    have hc := List.all_eq_true.mp cert_check.2.2.2.2 r hr
    simp only [Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem] at hc
    rcases hc with hne | hin
    · rw [hpl] at hne; exact absurd hne (by decide)
    · exact hin

end Physics.Masses.OneMoverPairsTheLeftOvers
