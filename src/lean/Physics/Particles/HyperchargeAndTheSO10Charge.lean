import Mathlib
import Physics.Particles.ThreeAndFamilies
import Physics.Tick.HubLessTurn

/-!
# Hypercharge and the SO(10) charge

**Records:** CRY-1081
**Shows:**
- `storey_charge_identities`: exact vector equalities `Y_old = -(5/6) c_4`, `c_5 = -(1/4)(5 (B-L) - 4 Y_old)`, `B-L = -(2/3) c_4 - (4/5) c_5`, and `Y_H - Y_old` in storey coweights.
- `coord_charge_identities`: on all `r ∈ rl`, `6 ⟨r, Y_old⟩ = -5 r_4 + 6 r_5`, `3 ⟨r, B-L⟩ = -2 r_4 + 3 r_6`, and `6 ⟨r, Y_H - Y_old⟩ = 4 r_4 - 6 r_5`.
- `copies_valid_and_disjoint`: `copy1..copy4` each have `16` distinct roots in `rl`, pairwise disjoint, and disjoint from their negatives (`64 + 64 = 128` matter + mirror roots).
- `copy_charges_c6_c7_c8`: `c_6, c_7, c_8` are constant on each copy (and opposite on mirrors) with exact values `(1, -1/3, -1/3, -1/3)`, `(0, 1, -1/2, -1/2)`, `(0, 0, 1, -1)`.
- `diff Y norm and values`: `⟨Y_H - Y_old, Y_H - Y_old⟩ = 4/3`, and on each copy the `16` roots take the exact `Y_H - Y_old` values `(-1/3, 1/3, -2/3, 0, -1, 0)` (copies 1..3) and `(2/3, 4/3, 1/3, 1, 0, 1)` (copy 4) for `(Q[6], u^c[3], d^c[3], L[2], e^c[1], ν^c[1])`.
**Does not show:**
- `E8Storeys.E8`, `ThreeAndFamilies.rl`, `HubLessTurn.omega4`.
- Reading B charge vectors (`Yv6 = 6 Y_old`, `BLv3 = 3 (B-L)` from `lib_hinge.py`), storey coweights `c4, c5, c6, c7, c8` (`run 1850`), and the four 16-root copy lists `copy1..copy4` (`lib_hinge.COPIES`).
- Reading B only; that the copy labels are the physical assignment (`CRY-213`, put in).
**Rests on:** none (mathematics only)
-/

namespace Physics.Particles.HyperchargeAndTheSO10Charge

set_option maxHeartbeats 2000000

open Matrix Physics.E8.Storeys
open Physics.E8.Roof (pair)
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Tick.HubLessTurn (omega4)

def Yv6 : Fin 8 → ℤ := ![-2, -3, -4, -6, 0, 0, 0, 0]
def BLv3 : Fin 8 → ℤ := ![-2, -3, -4, -6, -3, 0, 0, 0]
def YHv6 : Fin 8 → ℤ := -omega4
def dYv6 : Fin 8 → ℤ := YHv6 - Yv6

-- Storey coweight numerators (c4/5, c5/4, c6/3, c7/2, c8/1)
def c4_5 : Fin 8 → ℤ := ![2, 3, 4, 6, 0, 0, 0, 0]
def c5_4 : Fin 8 → ℤ := ![2, 3, 4, 6, 5, 0, 0, 0]
def c6_3 : Fin 8 → ℤ := ![2, 3, 4, 6, 5, 4, 0, 0]
def c7_2 : Fin 8 → ℤ := ![2, 3, 4, 6, 5, 4, 3, 0]
def c8_1 : Fin 8 → ℤ := ![2, 3, 4, 6, 5, 4, 3, 2]

def E8Q : Matrix (Fin 8) (Fin 8) ℚ := E8.map (Int.castRingHom ℚ)
def pairQ (u v : Fin 8 → ℚ) : ℚ := u ⬝ᵥ (E8Q *ᵥ v)
def toQ (v : Fin 8 → ℤ) (d : ℚ) : Fin 8 → ℚ := fun k => (v k : ℚ) / d

def YoldQ : Fin 8 → ℚ := toQ Yv6 6
def BLQ : Fin 8 → ℚ := toQ BLv3 3
def YHQ : Fin 8 → ℚ := toQ YHv6 6
def dYQ : Fin 8 → ℚ := toQ dYv6 6
def c4Q : Fin 8 → ℚ := toQ c4_5 5
def c5Q : Fin 8 → ℚ := toQ c5_4 4
def c6Q : Fin 8 → ℚ := toQ c6_3 3
def c7Q : Fin 8 → ℚ := toQ c7_2 2
def c8Q : Fin 8 → ℚ := toQ c8_1 1

theorem storey_charge_identities :
    YoldQ = (-5 / 6 : ℚ) • c4Q ∧
    c5Q = (-1 / 4 : ℚ) • ((5 : ℚ) • BLQ - (4 : ℚ) • YoldQ) ∧
    BLQ = (-2 / 3 : ℚ) • c4Q - (4 / 5 : ℚ) • c5Q ∧
    YHQ - YoldQ = (2 / 3 : ℚ) • c4Q - (1 / 5 : ℚ) • c5Q - (1 / 4 : ℚ) • c6Q - (1 / 3 : ℚ) • c7Q - (1 / 2 : ℚ) • c8Q := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (ext k; fin_cases k <;> decide +kernel)

theorem coord_charge_identities :
    (rl.all fun r =>
      (pair r Yv6 == -5 * r 3 + 6 * r 4) &&
      (pair r BLv3 == -2 * r 3 + 3 * r 5) &&
      (pair r dYv6 == 4 * r 3 - 6 * r 4)) = true := by
  decide +kernel

def copy1 : List (Fin 8 → ℤ) :=
  [![0, 0, 0, 0, 0, 1, 0, 0],
   ![0, 0, 0, 0, 1, 1, 0, 0],
   ![0, 0, 0, 1, 1, 1, 0, 0],
   ![0, 0, 1, 1, 1, 1, 0, 0],
   ![0, 1, 0, 1, 1, 1, 0, 0],
   ![0, 1, 1, 1, 1, 1, 0, 0],
   ![0, 1, 1, 2, 1, 1, 0, 0],
   ![0, 1, 1, 2, 2, 1, 0, 0],
   ![1, 0, 1, 1, 1, 1, 0, 0],
   ![1, 1, 1, 1, 1, 1, 0, 0],
   ![1, 1, 1, 2, 1, 1, 0, 0],
   ![1, 1, 1, 2, 2, 1, 0, 0],
   ![1, 1, 2, 2, 1, 1, 0, 0],
   ![1, 1, 2, 2, 2, 1, 0, 0],
   ![1, 1, 2, 3, 2, 1, 0, 0],
   ![1, 2, 2, 3, 2, 1, 0, 0]]
def copy2 : List (Fin 8 → ℤ) :=
  [![0, 0, 0, 0, 0, 1, 1, 0],
   ![0, 0, 0, 0, 1, 1, 1, 0],
   ![0, 0, 0, 1, 1, 1, 1, 0],
   ![0, 0, 1, 1, 1, 1, 1, 0],
   ![0, 1, 0, 1, 1, 1, 1, 0],
   ![0, 1, 1, 1, 1, 1, 1, 0],
   ![0, 1, 1, 2, 1, 1, 1, 0],
   ![0, 1, 1, 2, 2, 1, 1, 0],
   ![1, 0, 1, 1, 1, 1, 1, 0],
   ![1, 1, 1, 1, 1, 1, 1, 0],
   ![1, 1, 1, 2, 1, 1, 1, 0],
   ![1, 1, 1, 2, 2, 1, 1, 0],
   ![1, 1, 2, 2, 1, 1, 1, 0],
   ![1, 1, 2, 2, 2, 1, 1, 0],
   ![1, 1, 2, 3, 2, 1, 1, 0],
   ![1, 2, 2, 3, 2, 1, 1, 0]]
def copy3 : List (Fin 8 → ℤ) :=
  [![0, 0, 0, 0, 0, 1, 1, 1],
   ![0, 0, 0, 0, 1, 1, 1, 1],
   ![0, 0, 0, 1, 1, 1, 1, 1],
   ![0, 0, 1, 1, 1, 1, 1, 1],
   ![0, 1, 0, 1, 1, 1, 1, 1],
   ![0, 1, 1, 1, 1, 1, 1, 1],
   ![0, 1, 1, 2, 1, 1, 1, 1],
   ![0, 1, 1, 2, 2, 1, 1, 1],
   ![1, 0, 1, 1, 1, 1, 1, 1],
   ![1, 1, 1, 1, 1, 1, 1, 1],
   ![1, 1, 1, 2, 1, 1, 1, 1],
   ![1, 1, 1, 2, 2, 1, 1, 1],
   ![1, 1, 2, 2, 1, 1, 1, 1],
   ![1, 1, 2, 2, 2, 1, 1, 1],
   ![1, 1, 2, 3, 2, 1, 1, 1],
   ![1, 2, 2, 3, 2, 1, 1, 1]]
def copy4 : List (Fin 8 → ℤ) :=
  [![-2, -3, -4, -6, -5, -3, -2, -1],
   ![-2, -3, -4, -6, -4, -3, -2, -1],
   ![-2, -3, -4, -5, -4, -3, -2, -1],
   ![-2, -3, -3, -5, -4, -3, -2, -1],
   ![-2, -2, -4, -5, -4, -3, -2, -1],
   ![-2, -2, -3, -5, -4, -3, -2, -1],
   ![-2, -2, -3, -4, -4, -3, -2, -1],
   ![-2, -2, -3, -4, -3, -3, -2, -1],
   ![-1, -3, -3, -5, -4, -3, -2, -1],
   ![-1, -2, -3, -5, -4, -3, -2, -1],
   ![-1, -2, -3, -4, -4, -3, -2, -1],
   ![-1, -2, -3, -4, -3, -3, -2, -1],
   ![-1, -2, -2, -4, -4, -3, -2, -1],
   ![-1, -2, -2, -4, -3, -3, -2, -1],
   ![-1, -2, -2, -3, -3, -3, -2, -1],
   ![-1, -1, -2, -3, -3, -3, -2, -1]]

def allCopies : List (Fin 8 → ℤ) := copy1 ++ copy2 ++ copy3 ++ copy4
def allMirrors : List (Fin 8 → ℤ) := allCopies.map fun r => -r

theorem copies_valid_and_disjoint :
    copy1.length = 16 ∧ copy2.length = 16 ∧ copy3.length = 16 ∧ copy4.length = 16 ∧
    (allCopies ++ allMirrors).length = 128 ∧
    (allCopies ++ allMirrors).Nodup ∧
    ((allCopies ++ allMirrors).all fun r => rl.contains r) = true := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem copy_charges_c6_c7_c8 :
    (copy1.all fun r => (pair r c6_3 == 3) && (pair r c7_2 == 0) && (pair r c8_1 == 0)) = true ∧
    (copy2.all fun r => (pair r c6_3 == -1) && (pair r c7_2 == 2) && (pair r c8_1 == 0)) = true ∧
    (copy3.all fun r => (pair r c6_3 == -1) && (pair r c7_2 == -1) && (pair r c8_1 == 1)) = true ∧
    (copy4.all fun r => (pair r c6_3 == -1) && (pair r c7_2 == -1) && (pair r c8_1 == -1)) = true := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def countDY_Y (cp : List (Fin 8 → ℤ)) (val6 y6 : ℤ) : Nat :=
  (cp.filter fun r => (pair r dYv6 == val6) && (pair r Yv6 == y6)).length

-- Multiplicities inside each 16 separated by Y_old (6*Y_old: Q=1, u^c=-4, d^c=2, L=-3, e^c=6, nu^c=0):
-- Copies 1..3: Q(-1/3,1)->6, u^c(1/3,-4)->3, d^c(-2/3,2)->3, L(0,-3)->2, e^c(-1,6)->1, nu^c(0,0)->1
-- Copy 4:      Q(2/3,1)->6,  u^c(4/3,-4)->3, d^c(1/3,2)->3,  L(1,-3)->2, e^c(0,6)->1,  nu^c(1,0)->1
theorem diff_Y_norm_and_values :
    pairQ dYQ dYQ = 4 / 3 ∧
    ([copy1, copy2, copy3].all fun cp =>
      (countDY_Y cp (-2) 1 == 6) && (countDY_Y cp 2 (-4) == 3) && (countDY_Y cp (-4) 2 == 3) &&
      (countDY_Y cp 0 (-3) == 2) && (countDY_Y cp (-6) 6 == 1) && (countDY_Y cp 0 0 == 1)) = true ∧
    (countDY_Y copy4 4 1 == 6) ∧ (countDY_Y copy4 8 (-4) == 3) ∧ (countDY_Y copy4 2 2 == 3) ∧
    (countDY_Y copy4 6 (-3) == 2) ∧ (countDY_Y copy4 0 6 == 1) ∧ (countDY_Y copy4 6 0 == 1) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

#print axioms storey_charge_identities
#print axioms coord_charge_identities
#print axioms copies_valid_and_disjoint
#print axioms copy_charges_c6_c7_c8
#print axioms diff_Y_norm_and_values

end Physics.Particles.HyperchargeAndTheSO10Charge