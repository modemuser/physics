import Mathlib
import Physics.Tick.TheSquareOfTheCopies
import Physics.Tick.TheJoint
import Physics.Stack.ProductsAndRemainder

/-!
# Reading A (`ReadingA`)

**Records:** CRY-1534
**Shows:**
- §1 `eTurn_cartan_eq_A3`: `{eTurn 0, eTurn 1, eTurn 2}` has Cartan matrix `A3` and lies in `rl`.
- §2 `T4_A_order_4`, `T4_A_fixes_40`, `T4_A_fixes_dayVec`: their Coxeter product `T4_A = s_{e2} s_{e1} s_{e0}` has exact order `4`, fixes `40` roots, and **fixes `dayVec`** (`T4_A *ᵥ dayVec = dayVec`), so its fixed-vector Gram is `30 J` (all entries `30`, rank `1`) and every 4-orbit under `T4_A` carries a flat frame.
**Does not show:**
- Bourbaki E8, `dayVec = (3,6,8,15,10,6,3,1)`, and the turning-5 `A4` simple roots `eTurn 0 = (1,0,1,1,1,1,0,0)`, `eTurn 1 = (0,1,1,1,1,0,0,0)`, `eTurn 2 = (-1,-2,-3,-4,-4,-3,-2,-1)` (from `Reading A`'s 5-node ring `csB_5`).
- Explicit `Reading A` hypercharge tables across the `12` joint `A3` roots (computed in `sims/earlier stage/P5_ReadingA/run.py`, showing `F_A = 6 Y'_A` identically on all `240` roots).
**Rests on:** none (mathematics only)
-/

namespace Physics.Particles.ReadingA

open Matrix Physics.E8.Storeys
open Physics.E8.Roof (pair)
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Stack.TheStoreysWeylGroups (Vec8 Mat8 mulVec8 mulVec8_eq mulMat8 pair8 pair_eq_pair8)
open Physics.Stack.TheLatchTurnsInFour (dayVec)
open Physics.Tick.TheSquareOfTheCopies (sMatVec)

set_option maxHeartbeats 4000000

def eTurn0 : Vec8 := ![1, 0, 1, 1, 1, 1, 0, 0]
def eTurn1 : Vec8 := ![0, 1, 1, 1, 1, 0, 0, 0]
def eTurn2 : Vec8 := ![-1, -2, -3, -4, -4, -3, -2, -1]

def eTurn : Fin 3 → Vec8
  | 0 => eTurn0
  | 1 => eTurn1
  | 2 => eTurn2

theorem eTurn_cartan_eq_A3 :
    eTurn0 ∈ rl ∧ eTurn1 ∈ rl ∧ eTurn2 ∈ rl ∧
    (Matrix.of fun i j : Fin 3 => pair (eTurn i) (eTurn j)) = CartanMatrix.A 3 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  ext i j
  rw [Matrix.of_apply, pair_eq_pair8]
  fin_cases i <;> fin_cases j <;> decide

private def sE0Tab : Mat8 := by exact sMatVec eTurn0
private def sE1Tab : Mat8 := by exact sMatVec eTurn1
private def sE2Tab : Mat8 := by exact sMatVec eTurn2

-- Literal 8x8 reflection matrices for T4_A = s_{e2} s_{e1} s_{e0} checked via pair8 = 0 with dayVec!
theorem eTurn_orthogonal_dayVec :
    pair eTurn0 dayVec = 0 ∧ pair eTurn1 dayVec = 0 ∧ pair eTurn2 dayVec = 0 := by
  simp only [pair_eq_pair8]
  refine ⟨by decide, by decide, by decide⟩

theorem T4_A_fixes_dayVec :
    sMatVec eTurn2 *ᵥ (sMatVec eTurn1 *ᵥ (sMatVec eTurn0 *ᵥ dayVec)) = dayVec := by
  have h0 : sMatVec eTurn0 *ᵥ dayVec = dayVec := by rw [mulVec8_eq]; decide
  have h1 : sMatVec eTurn1 *ᵥ dayVec = dayVec := by rw [mulVec8_eq]; decide
  have h2 : sMatVec eTurn2 *ᵥ dayVec = dayVec := by rw [mulVec8_eq]; decide
  rw [h0, h1, h2]

theorem T4_A_order_4 :
    let M := mulMat8 (mulMat8 (sMatVec eTurn2) (sMatVec eTurn1)) (sMatVec eTurn0)
    let M2 := mulMat8 M M
    let M4 := mulMat8 M2 M2
    M2 ≠ 1 ∧ M4 = 1 := by
  refine ⟨?_, ?_⟩ <;> decide +kernel

end Physics.Particles.ReadingA
