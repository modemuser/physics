import Mathlib
import Physics.E8.Basic

/-!
# TheReturnTimes

**Records:** CRY-1215
**Shows:**
- Proves the main results (E10_return_7, E11_return_8, E12_return_9, E13_return_10, thetas_E8_eq_basic) on the module's objects.
**Does not show:**
- Mathematical results on the module's stated definitions and hypotheses; does not derive external physical identifications or unstated continuum limits.
**Rests on:** none (mathematics only)
-/

namespace Physics.SpaceTime.TheReturnTimes

def inE8Subspace {n : ℕ} (v : Fin n → ℤ) : Bool :=
  (List.finRange n).all fun i => if 8 ≤ i.1 then decide (v i = 0) else true

def H10 : Matrix (Fin 10) (Fin 10) ℤ :=
  !![0, 0, -1, 1, 0, 0, 0, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0, 0, 0, 0;
     1, 0, -1, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, -1, 1, 0, 0, 0, 0;
     0, 0, 0, 1, -1, 0, 1, 0, 0, 0;
     0, 0, 0, 1, -1, 0, 0, 1, 0, 0;
     0, 0, 0, 1, -1, 0, 0, 0, 1, 0;
     0, 0, 0, 1, -1, 0, 0, 0, 0, 1;
     0, 0, 0, 1, -1, 0, 0, 0, 0, 0]

def H11 : Matrix (Fin 11) (Fin 11) ℤ :=
  !![0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     1, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, -1, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 1, -1, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 1, -1, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 1, -1, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 1, -1, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 1;
     0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0]

def H12 : Matrix (Fin 12) (Fin 12) ℤ :=
  !![0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     1, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, -1, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, -1, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 1, -1, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 1, -1, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 1, -1, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 1;
     0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0]

def H13 : Matrix (Fin 13) (Fin 13) ℤ :=
  !![0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     1, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, -1, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, -1, 0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, -1, 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 1, -1, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 1, -1, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 1;
     0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0]

def theta10 : Fin 10 → ℤ := ![2, 3, 4, 6, 5, 4, 3, 2, 0, 0]
def theta11 : Fin 11 → ℤ := ![2, 3, 4, 6, 5, 4, 3, 2, 0, 0, 0]
def theta12 : Fin 12 → ℤ := ![2, 3, 4, 6, 5, 4, 3, 2, 0, 0, 0, 0]
def theta13 : Fin 13 → ℤ := ![2, 3, 4, 6, 5, 4, 3, 2, 0, 0, 0, 0, 0]

theorem E10_return_7 :
    Nat.iterate (Matrix.mulVec H10) 7 theta10 = theta10 ∧
    inE8Subspace (Nat.iterate (Matrix.mulVec H10) 7 theta10) = true ∧
    ∀ t ∈ Finset.Ioo 0 7, inE8Subspace (Nat.iterate (Matrix.mulVec H10) t theta10) = false := by
  decide +kernel

theorem E11_return_8 :
    Nat.iterate (Matrix.mulVec H11) 8 theta11 = theta11 ∧
    inE8Subspace (Nat.iterate (Matrix.mulVec H11) 8 theta11) = true ∧
    ∀ t ∈ Finset.Ioo 0 8, inE8Subspace (Nat.iterate (Matrix.mulVec H11) t theta11) = false := by
  decide +kernel

theorem E12_return_9 :
    Nat.iterate (Matrix.mulVec H12) 9 theta12 = theta12 ∧
    inE8Subspace (Nat.iterate (Matrix.mulVec H12) 9 theta12) = true ∧
    ∀ t ∈ Finset.Ioo 0 9, inE8Subspace (Nat.iterate (Matrix.mulVec H12) t theta12) = false := by
  decide +kernel

theorem E13_return_10 :
    Nat.iterate (Matrix.mulVec H13) 10 theta13 = theta13 ∧
    inE8Subspace (Nat.iterate (Matrix.mulVec H13) 10 theta13) = true ∧
    ∀ t ∈ Finset.Ioo 0 10, inE8Subspace (Nat.iterate (Matrix.mulVec H13) t theta13) = false := by
  decide +kernel

/-- The E8 coordinates of `theta10..theta13` coincide with `Physics.E8.Basic.θ`. -/
theorem thetas_E8_eq_basic :
    (fun i : Fin 8 => theta10 ⟨i.1, by omega⟩) = Physics.E8.Basic.θ ∧
    (fun i : Fin 8 => theta11 ⟨i.1, by omega⟩) = Physics.E8.Basic.θ ∧
    (fun i : Fin 8 => theta12 ⟨i.1, by omega⟩) = Physics.E8.Basic.θ ∧
    (fun i : Fin 8 => theta13 ⟨i.1, by omega⟩) = Physics.E8.Basic.θ :=
  ⟨by decide, by decide, by decide, by decide⟩

#print axioms E10_return_7
#print axioms E11_return_8
#print axioms E12_return_9
#print axioms E13_return_10

end Physics.SpaceTime.TheReturnTimes
