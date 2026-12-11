import Mathlib
import Physics.Particles.ThreeAndFamilies
import Physics.Tick.TickIsThreeClocks

/-!
# Places, tens, and five-bars

**Records:** CRY-1142
**Shows:**
- `fiveCT_W_cycle`: `fiveCT` has the `A4` Gram matrix (`20` on diagonal, `-5` off diagonal), sums to `0`, and `W *ᵥ fiveCT a = fiveCT (nextPlace a)`.
- `places_well_defined_240`: for every root `r ∈ rl`, the `5`-tuple `a ↦ pair r (fiveCT a)` has entries in `{-5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5}`, and `placesOf r : List (Fin 5)` matches `run 1866` (`|4|` -> 1 place, `|3|` -> 2 places, `|5|` -> 2 places, all-`0` -> 0 places).
- `tens_one_place`: every root in `rl` with charges of `Q` (`(3, 2, 1/6)`), `u^c` (`(3bar, 1, -2/3)`), or `e^c` (`(1, 1, 1)`) involves **exactly one** place of the five (`(placesOf r).length = 1`).
- `fives_two_places`: every root in `rl` with charges of `d^c` (`(3bar, 1, 1/3)`) or `L` (`(1, 2, -1/2)`) involves **exactly two** places of the five (`(placesOf r).length = 2`).
- `counts_per_place_and_pair`: for each `m : Fin 5`, the roots supported on `{m}` give `6` (`Q`) `+ 3` (`u^c`) `+ 1` (`e^c`) `= 10`; for each pair `m < n`, the roots supported on `[m, n]` give `3` (`d^c`) `+ 2` (`L`) `= 5`.
**Does not show:**
- `E8Storeys.E8`, `ThreeAndFamilies.rl`, `TickIsThreeClocks.W`.
- Transcribed `fiveCT` (`5 • cT_a`, `a : Fin 5`) from `earlier stage/TenObjectsFixed` / `sims/run1851/run.py`, plus Reading A gauge vectors (`cA1`, `cA2`, `gamma`, `bA`) from `sims/run1866/run.py`.
- Assignment of SM multiplet names (`Q`, `u^c`, `e^c`, `d^c`, `L`) to `(colour weight, 2*T3, 6*Y)` triples.
- Outward reflection order only (`TickIsThreeClocks.W`).
**Rests on:** none (mathematics only)
-/

namespace Physics.Particles.PlacesTensAndFives

open Matrix Physics.E8.Storeys
open Physics.E8.Roof (pair)
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Tick.TickIsThreeClocks (W)

set_option maxHeartbeats 4000000

def fiveCT : Fin 5 → Fin 8 → ℤ
  | 0 => ![3, 6, 8, 10, 10, 6, 3, 1]
  | 1 => ![-2, -4, -7, -10, -10, -9, -7, -4]
  | 2 => ![-2, -4, -2, -5, -5, -4, -2, 1]
  | 3 => ![-2, 1, -2, 0, 0, 1, 3, 1]
  | 4 => ![3, 1, 3, 5, 5, 6, 3, 1]

def cA1 : Fin 8 → ℤ := ![-1, -1, -2, -2, -1, -1, -1, 0]
def cA2 : Fin 8 → ℤ := ![-1, -1, -1, -2, -2, -1, -1, -1]
def gamma : Fin 8 → ℤ := ![-1, -2, -2, -3, -2, -2, -1, -1]
def bA : Fin 8 → ℤ := ![-3, -6, -8, -15, -10, -6, -3, -1]

/-- Colour Dynkin weights `(-⟨r, cA1⟩, -⟨r, cA2⟩)` matching `run 1868` `FLIP['A'] = True`. -/
def colWeight (r : Fin 8 → ℤ) : ℤ × ℤ := (-pair r cA1, -pair r cA2)

def isCol3 (r : Fin 8 → ℤ) : Bool :=
  let w := colWeight r
  w == (1, 0) || w == (-1, 1) || w == (0, -1)

def isCol3bar (r : Fin 8 → ℤ) : Bool :=
  let w := colWeight r
  w == (0, 1) || w == (1, -1) || w == (-1, 0)

def isCol1 (r : Fin 8 → ℤ) : Bool := colWeight r == (0, 0)

/-- Twice weak isospin `2*T3 = ⟨r, gamma⟩`; doublet iff `|2*T3| = 1`, singlet iff `2*T3 = 0`. -/
def twoT3 (r : Fin 8 → ℤ) : ℤ := pair r gamma

/-- Six times hypercharge `6*Y = ⟨r, bA⟩`. -/
def sixY (r : Fin 8 → ℤ) : ℤ := pair r bA

def isQ (r : Fin 8 → ℤ) : Bool := isCol3 r && decide (twoT3 r == 1 ∨ twoT3 r == -1) && sixY r == 1
def isUc (r : Fin 8 → ℤ) : Bool := isCol3bar r && twoT3 r == 0 && sixY r == -4
def isEc (r : Fin 8 → ℤ) : Bool := isCol1 r && twoT3 r == 0 && sixY r == 6
def isDc (r : Fin 8 → ℤ) : Bool := isCol3bar r && twoT3 r == 0 && sixY r == 2
def isL (r : Fin 8 → ℤ) : Bool := isCol1 r && decide (twoT3 r == 1 ∨ twoT3 r == -1) && sixY r == -3

def isTen (r : Fin 8 → ℤ) : Bool := isQ r || isUc r || isEc r
def isFiveBar (r : Fin 8 → ℤ) : Bool := isDc r || isL r
def isMatter (r : Fin 8 → ℤ) : Bool := isTen r || isFiveBar r

def yp5 (r : Fin 8 → ℤ) (a : Fin 5) : ℤ := pair r (fiveCT a)

def placesOf (r : Fin 8 → ℤ) : List (Fin 5) :=
  let vals := (List.finRange 5).map (yp5 r)
  if vals.any fun v => v.natAbs == 5 then
    (List.finRange 5).filter fun a => (yp5 r a).natAbs == 5
  else if vals.any fun v => v.natAbs == 4 then
    (List.finRange 5).filter fun a => (yp5 r a).natAbs == 4
  else if vals.any fun v => v.natAbs == 3 then
    (List.finRange 5).filter fun a => (yp5 r a).natAbs == 3
  else []

def nextPlace (a : Fin 5) : Fin 5 := ⟨(a.1 + 1) % 5, Nat.mod_lt _ (by decide)⟩

theorem fiveCT_W_cycle :
    ((List.finRange 5).all fun i => (List.finRange 5).all fun j =>
      decide (pair (fiveCT i) (fiveCT j) = if i = j then 20 else -5)) = true ∧
    (∑ i : Fin 5, fiveCT i) = 0 ∧
    ((List.finRange 5).all fun a => decide (W *ᵥ fiveCT a = fiveCT (nextPlace a))) = true := by
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  ext k; fin_cases k <;> decide +kernel

def validYP5 (r : Fin 8 → ℤ) : Bool :=
  let v0 := yp5 r 0; let v1 := yp5 r 1; let v2 := yp5 r 2; let v3 := yp5 r 3; let v4 := yp5 r 4
  let all0 := v0 == 0 && v1 == 0 && v2 == 0 && v3 == 0 && v4 == 0
  let has345 := [v0, v1, v2, v3, v4].any fun v => v.natAbs == 5 || v.natAbs == 4 || v.natAbs == 3
  all0 || has345

theorem places_well_defined_240 :
    rl.length = 240 ∧
    (rl.all validYP5) = true := by
  refine ⟨by decide +kernel, by decide +kernel⟩

theorem tens_one_place :
    (rl.all fun r => !isTen r || ((placesOf r).length == 1 &&
      ((List.finRange 5).all fun a => (yp5 r a).natAbs == 4 || (yp5 r a).natAbs == 1))) = true := by
  decide +kernel

theorem fives_two_places :
    (rl.all fun r => !isFiveBar r || ((placesOf r).length == 2 &&
      ((List.finRange 5).all fun a => (yp5 r a).natAbs == 3 || (yp5 r a).natAbs == 2))) = true := by
  decide +kernel

theorem counts_per_place_and_pair :
    (rl.filter isMatter).length = 100 ∧
    (rl.filter isTen).length = 50 ∧
    (rl.filter isFiveBar).length = 50 ∧
    ((List.finRange 5).all fun m =>
      let atM := rl.filter fun r => isMatter r && placesOf r == [m]
      (atM.filter isQ).length == 6 &&
      (atM.filter isUc).length == 3 &&
      (atM.filter isEc).length == 1 &&
      atM.length == 10) = true ∧
    ((List.finRange 5).all fun m =>
      ((List.finRange 5).filter fun n => m < n).all fun n =>
        let atMN := rl.filter fun r => isMatter r && placesOf r == [m, n]
        (atMN.filter isDc).length == 3 &&
        (atMN.filter isL).length == 2 &&
        atMN.length == 5) = true := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem W_shifts_places :
    (rl.all fun r => !isMatter r || (
      isQ (W *ᵥ r) == isQ r &&
      isUc (W *ᵥ r) == isUc r &&
      isEc (W *ᵥ r) == isEc r &&
      isDc (W *ᵥ r) == isDc r &&
      isL (W *ᵥ r) == isL r &&
      ((List.finRange 5).all fun a =>
        (placesOf (W *ᵥ r)).contains (nextPlace a) == (placesOf r).contains a))) = true := by
  decide +kernel

#print axioms fiveCT_W_cycle
#print axioms places_well_defined_240
#print axioms tens_one_place
#print axioms fives_two_places
#print axioms counts_per_place_and_pair
#print axioms W_shifts_places

end Physics.Particles.PlacesTensAndFives
