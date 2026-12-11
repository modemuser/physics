import Mathlib
import Physics.Particles.ThreeAndFamilies

/-!
# Matter is a spinor of SO(16)

**Records:** CRY-1083
**Shows:**
- `d8 axes orthonormal`: `⟨e_i, e_j⟩ = δ_ij` (`⟨2 e_i, 2 e_j⟩ = 4 δ_ij`).
- `d8_112_roots`: the `112` vectors `±e_i ± e_j` (`i < j`) are pairwise distinct, belong to `rl`, and are exactly the roots in `rl` with integer coordinates `⟨r, e_i⟩` (`⟨r, 2 e_i⟩` even).
- `d8 128 half spinor`: the remaining `128` roots in `rl` all have coordinates `(±1/2, ..., ±1/2)` with an even number of minus signs.
- `matter 128 eq spinor`, `matter_hands_parity`: those `128` roots equal `M_PLUS ∪ M_MINUS` (`64 + 64`), with every root in `M_PLUS` having an odd number of minus signs on the `5` `SO(10)` axes (`3..7`) and an odd number on the `3` `SU(4)` axes (`0..2`), and every root in `M_MINUS` even on both.
**Does not show:**
- `E8Storeys.E8`, `ThreeAndFamilies.rl` (`240` E8 roots).
- Reading B matter/mirror lists `M_PLUS` (`64`), `M_MINUS` (`64`) from `sims/earlier stage/lib_hinge.py`, and the eight `D8` axes `twoE_0..twoE_7` (`2 • e_i`, `e_0..e_2` in `SU(4)`, `e_3..e_7` in `SO(10)`) from `sims/run1853/results.json["matter_D8_frame"]`; Lean checks all identities directly.
- Reading B (old labels) only.
- Uniqueness of this `D8` among the `135` `D8`s in `E8` (computed exhaustively in `run 1853`, `matter_D8_count = 1`).
**Rests on:** none (mathematics only)
-/

namespace Physics.Tick.MatterIsASpinorOfSO16

set_option maxHeartbeats 2000000

open Matrix Physics.E8.Storeys
open Physics.E8.Roof (pair)
open Physics.Particles.ThreeAndFamilies (rl)

def twoE : Fin 8 → Fin 8 → ℤ
  | 0 => ![2, 3, 4, 6, 5, 4, 4, 2]
  | 1 => ![-2, -3, -4, -6, -5, -4, -2, -2]
  | 2 => ![-2, -3, -4, -6, -5, -4, -2, 0]
  | 3 => ![-2, -1, -2, -2, -1, 0, 0, 0]
  | 4 => ![0, -1, -2, -2, -1, 0, 0, 0]
  | 5 => ![0, -1, 0, -2, -1, 0, 0, 0]
  | 6 => ![0, -1, 0, 0, -1, 0, 0, 0]
  | 7 => ![0, -1, 0, 0, 1, 0, 0, 0]

def E8Q : Matrix (Fin 8) (Fin 8) ℚ := E8.map (Int.castRingHom ℚ)
def pairQ (u v : Fin 8 → ℚ) : ℚ := u ⬝ᵥ (E8Q *ᵥ v)
def eAxisQ (i : Fin 8) : Fin 8 → ℚ := fun k => (twoE i k : ℚ) / 2

theorem d8_axes_orthonormal (i j : Fin 8) :
    pair (twoE i) (twoE j) = (if i = j then 4 else 0) ∧
    pairQ (eAxisQ i) (eAxisQ j) = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> refine ⟨by decide +kernel, by decide +kernel⟩

def d8Pairs : List (Fin 8 × Fin 8 × ℤ × ℤ) :=
  (List.finRange 8).flatMap fun i =>
    ((List.finRange 8).filter fun j => i < j).flatMap fun j =>
      [1, -1].flatMap fun s1 => [1, -1].map fun s2 => (i, j, s1, s2)

def d8Roots112 : List (Fin 8 → ℤ) :=
  d8Pairs.map fun (i, j, s1, s2) => fun k => (s1 * twoE i k + s2 * twoE j k) / 2

def isIntCoords (r : Fin 8 → ℤ) : Bool :=
  (List.finRange 8).all fun i => pair r (twoE i) % 2 == 0

theorem d8_112_roots :
    d8Roots112.length = 112 ∧ d8Roots112.Nodup ∧
    (d8Pairs.all fun (i, j, s1, s2) =>
      decide (2 • (fun k => (s1 * twoE i k + s2 * twoE j k) / 2) = fun k => s1 * twoE i k + s2 * twoE j k)) = true ∧
    (rl.filter isIntCoords).length = 112 ∧
    (d8Roots112.all fun r => rl.contains r && isIntCoords r) = true := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def spinor128RL : List (Fin 8 → ℤ) := rl.filter fun r => !(isIntCoords r)
private def isHalfSpinor (r : Fin 8 → ℤ) : Bool :=
  ((List.finRange 8).all fun i => let c := pair r (twoE i); (c == 1) || (c == -1)) &&
  (((List.finRange 8).countP fun i => pair r (twoE i) == -1) % 2 == 0)

theorem d8_128_half_spinor :
    spinor128RL.length = 128 ∧
    (spinor128RL.all isHalfSpinor) = true := by
  refine ⟨by decide +kernel, by decide +kernel⟩

def mPlus : List (Fin 8 → ℤ) :=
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
   ![1, 2, 2, 3, 2, 1, 0, 0],
   ![0, 0, 0, 0, 0, 1, 1, 0],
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
   ![1, 2, 2, 3, 2, 1, 1, 0],
   ![-2, -3, -4, -6, -5, -3, -2, -1],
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
   ![-1, -1, -2, -3, -3, -3, -2, -1],
   ![0, 0, 0, 0, 0, 1, 1, 1],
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
def mMinus : List (Fin 8 → ℤ) :=
  [![0, 0, 0, 0, 0, -1, 0, 0],
   ![0, 0, 0, 0, -1, -1, 0, 0],
   ![0, 0, 0, -1, -1, -1, 0, 0],
   ![0, 0, -1, -1, -1, -1, 0, 0],
   ![0, -1, 0, -1, -1, -1, 0, 0],
   ![0, -1, -1, -1, -1, -1, 0, 0],
   ![0, -1, -1, -2, -1, -1, 0, 0],
   ![0, -1, -1, -2, -2, -1, 0, 0],
   ![-1, 0, -1, -1, -1, -1, 0, 0],
   ![-1, -1, -1, -1, -1, -1, 0, 0],
   ![-1, -1, -1, -2, -1, -1, 0, 0],
   ![-1, -1, -1, -2, -2, -1, 0, 0],
   ![-1, -1, -2, -2, -1, -1, 0, 0],
   ![-1, -1, -2, -2, -2, -1, 0, 0],
   ![-1, -1, -2, -3, -2, -1, 0, 0],
   ![-1, -2, -2, -3, -2, -1, 0, 0],
   ![0, 0, 0, 0, 0, -1, -1, 0],
   ![0, 0, 0, 0, -1, -1, -1, 0],
   ![0, 0, 0, -1, -1, -1, -1, 0],
   ![0, 0, -1, -1, -1, -1, -1, 0],
   ![0, -1, 0, -1, -1, -1, -1, 0],
   ![0, -1, -1, -1, -1, -1, -1, 0],
   ![0, -1, -1, -2, -1, -1, -1, 0],
   ![0, -1, -1, -2, -2, -1, -1, 0],
   ![-1, 0, -1, -1, -1, -1, -1, 0],
   ![-1, -1, -1, -1, -1, -1, -1, 0],
   ![-1, -1, -1, -2, -1, -1, -1, 0],
   ![-1, -1, -1, -2, -2, -1, -1, 0],
   ![-1, -1, -2, -2, -1, -1, -1, 0],
   ![-1, -1, -2, -2, -2, -1, -1, 0],
   ![-1, -1, -2, -3, -2, -1, -1, 0],
   ![-1, -2, -2, -3, -2, -1, -1, 0],
   ![2, 3, 4, 6, 5, 3, 2, 1],
   ![2, 3, 4, 6, 4, 3, 2, 1],
   ![2, 3, 4, 5, 4, 3, 2, 1],
   ![2, 3, 3, 5, 4, 3, 2, 1],
   ![2, 2, 4, 5, 4, 3, 2, 1],
   ![2, 2, 3, 5, 4, 3, 2, 1],
   ![2, 2, 3, 4, 4, 3, 2, 1],
   ![2, 2, 3, 4, 3, 3, 2, 1],
   ![1, 3, 3, 5, 4, 3, 2, 1],
   ![1, 2, 3, 5, 4, 3, 2, 1],
   ![1, 2, 3, 4, 4, 3, 2, 1],
   ![1, 2, 3, 4, 3, 3, 2, 1],
   ![1, 2, 2, 4, 4, 3, 2, 1],
   ![1, 2, 2, 4, 3, 3, 2, 1],
   ![1, 2, 2, 3, 3, 3, 2, 1],
   ![1, 1, 2, 3, 3, 3, 2, 1],
   ![0, 0, 0, 0, 0, -1, -1, -1],
   ![0, 0, 0, 0, -1, -1, -1, -1],
   ![0, 0, 0, -1, -1, -1, -1, -1],
   ![0, 0, -1, -1, -1, -1, -1, -1],
   ![0, -1, 0, -1, -1, -1, -1, -1],
   ![0, -1, -1, -1, -1, -1, -1, -1],
   ![0, -1, -1, -2, -1, -1, -1, -1],
   ![0, -1, -1, -2, -2, -1, -1, -1],
   ![-1, 0, -1, -1, -1, -1, -1, -1],
   ![-1, -1, -1, -1, -1, -1, -1, -1],
   ![-1, -1, -1, -2, -1, -1, -1, -1],
   ![-1, -1, -1, -2, -2, -1, -1, -1],
   ![-1, -1, -2, -2, -1, -1, -1, -1],
   ![-1, -1, -2, -2, -2, -1, -1, -1],
   ![-1, -1, -2, -3, -2, -1, -1, -1],
   ![-1, -2, -2, -3, -2, -1, -1, -1]]

private def oddNeg5OddNeg3 (r : Fin 8 → ℤ) : Bool :=
  (([3, 4, 5, 6, 7] : List (Fin 8)).countP (fun i => pair r (twoE i) == -1) % 2 == 1) &&
  (([0, 1, 2] : List (Fin 8)).countP (fun i => pair r (twoE i) == -1) % 2 == 1)

private def evenNeg5EvenNeg3 (r : Fin 8 → ℤ) : Bool :=
  (([3, 4, 5, 6, 7] : List (Fin 8)).countP (fun i => pair r (twoE i) == -1) % 2 == 0) &&
  (([0, 1, 2] : List (Fin 8)).countP (fun i => pair r (twoE i) == -1) % 2 == 0)

theorem matter_128_eq_spinor :
    mPlus.length = 64 ∧ mMinus.length = 64 ∧ (mPlus ++ mMinus).Nodup ∧
    ((mPlus ++ mMinus).all fun r => spinor128RL.contains r) = true ∧
    (spinor128RL.all fun r => (mPlus ++ mMinus).contains r) = true := by
  refine ⟨by decide, by decide, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem matter_hands_parity :
    (mPlus.all oddNeg5OddNeg3) = true ∧
    (mMinus.all evenNeg5EvenNeg3) = true := by
  refine ⟨by decide +kernel, by decide +kernel⟩

#print axioms d8_axes_orthonormal
#print axioms d8_112_roots
#print axioms d8_128_half_spinor
#print axioms matter_128_eq_spinor
#print axioms matter_hands_parity

end Physics.Tick.MatterIsASpinorOfSO16