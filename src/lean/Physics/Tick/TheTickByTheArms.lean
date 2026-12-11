import Mathlib
import Physics.Tick.TickIsThreeClocks
import Physics.E8.Storeys

/-!
# The Tick by the Arms (`TheTickByTheArms`)

**Records:** CRY-1634
**Shows:**
- Proves the main results (sTheta_eq_reflE8, tick_by_the_arms) on the module's objects.
**Does not show:**
- Mathematical results on the module's stated definitions and hypotheses; does not derive external physical identifications or unstated continuum limits.
**Rests on:** none (mathematics only)
-/

namespace Physics.Tick.TheTickByTheArms

open Matrix Physics.E8.Storeys
open Physics.Tick.TickIsThreeClocks

/-- Reflection in an integer vector `v` of Cartan norm 2 on `E8`: `x ↦ x - ⟨v, x⟩ v`. -/
def reflE8 (v : Fin 8 → ℤ) : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of fun i j => (if i = j then 1 else 0) - v i * (E8 *ᵥ v) j

/-- Bourbaki simple root `α_k` (`k : Fin 8` corresponds to Bourbaki node `k.1 + 1`). -/
def alphaVec (k : Fin 8) : Fin 8 → ℤ := fun i => if i = k then 1 else 0

/-- Simple reflection `s_{k+1}` in Bourbaki numbering. -/
def sRefl (k : Fin 8) : Matrix (Fin 8) (Fin 8) ℤ := reflE8 (alphaVec k)

/-- Long-arm turn `c_A4 = s_8 s_7 s_6 s_5` (`Fin 8` indices `7, 6, 5, 4`). -/
def cA4 : Matrix (Fin 8) (Fin 8) ℤ := sRefl 7 * sRefl 6 * sRefl 5 * sRefl 4

/-- Two-node-arm turn `c_A2 = s_1 s_3` (`Fin 8` indices `0, 2`). -/
def cA2 : Matrix (Fin 8) (Fin 8) ℤ := sRefl 0 * sRefl 2

/-- Branch turn `c_A1 = s_2` (`Fin 8` index `1`). -/
def cA1 : Matrix (Fin 8) (Fin 8) ℤ := sRefl 1

/-- Extended long-arm turn `c_A5 = s_0 * c_A4`. -/
def cA5 : Matrix (Fin 8) (Fin 8) ℤ := sTheta * cA4

/-- `s_0` matches `reflE8 theta` (`sTheta`). -/
theorem sTheta_eq_reflE8 : sTheta = reflE8 theta := by
  decide +kernel

/-- **Exact arm factorization of the outward tick `W`:**
    1. `W = s_0 * (c_A4 * c_A2 * c_A1) * s_4`.
    2. `c_A4`, `c_A2`, `c_A1` pairwise commute.
    3. `c_A4` has order `5`, `c_A2` has order `3`, `c_A1` has order `2`, and `c_A5` has order `6`.
    4. `W = c_A1 * c_A2 * c_A5 * s_4`. -/
theorem tick_by_the_arms :
    W = sTheta * (cA4 * cA2 * cA1) * sRefl 3 ∧
    (cA4 * cA2 = cA2 * cA4 ∧ cA4 * cA1 = cA1 * cA4 ∧ cA2 * cA1 = cA1 * cA2) ∧
    (cA4 ^ 5 = 1 ∧ cA4 ≠ 1 ∧ cA4 ^ 2 ≠ 1 ∧ cA4 ^ 3 ≠ 1 ∧ cA4 ^ 4 ≠ 1) ∧
    (cA2 ^ 3 = 1 ∧ cA2 ≠ 1 ∧ cA2 ^ 2 ≠ 1) ∧
    (cA1 ^ 2 = 1 ∧ cA1 ≠ 1) ∧
    (cA5 ^ 6 = 1 ∧ cA5 ≠ 1 ∧ cA5 ^ 2 ≠ 1 ∧ cA5 ^ 3 ≠ 1 ∧ cA5 ^ 4 ≠ 1 ∧ cA5 ^ 5 ≠ 1) ∧
    W = cA1 * cA2 * cA5 * sRefl 3 := by
  refine ⟨?_, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> decide +kernel

end Physics.Tick.TheTickByTheArms
