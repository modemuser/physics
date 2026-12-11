import Mathlib
import Physics.E8.Basic

/-!
# Higgs directions as quaternion units

**Records:** CRY-1084
**Shows:**
- `units_signed_perm_skew_sq`: `Iu, Ju, Ku, Id, Jd, Kd` are skew-symmetric signed permutation matrices squaring to `-1` over `ℤ`.
- `up_quaternion_algebra`, `down_quaternion_algebra`: `I * J = K`, `J * K = I`, `K * I = J`, and `I * J = -J * I` for both classes.
- `hodge_duality_classes`: under the explicit `4D` Hodge star `hodgeStar` (`(*A)_{ab} = (1/2) ∑ ε_{abcd} A_{cd}` with `ε_{0123} = +1`), every up-type unit is anti-self-dual (`hodgeStar M = -M`) and every down-type unit is self-dual (`hodgeStar M = M`).
- `up_down_commute`: every up-type unit commutes with every down-type unit (`u * d = d * u`).
**Does not show:**
- Reading B copy structure (`CRY-213`, `lib_hinge.py`) and gauge diagonal `Dg = diag(1, 1, 1, -1)` (`run 1855`).
- Transcribed `4 × 4` integer matrices `Iu, Ju, Ku` (up-type) and `Id, Jd, Kd` (down-type).
- Reading B only; derivation of the `4 × 4` blocks from the `E8` Lie bracket (`ad(E_r) + ad(E_{-r})`) is computed in `sims/run1855/partE.py`, not formalised here.
**Rests on:** none (mathematics only)
-/

namespace Physics.Particles.HiggsQuaternionUnits

open Matrix

def Iu : Matrix (Fin 4) (Fin 4) ℤ :=
  !![0, 1, 0, 0;
     -1, 0, 0, 0;
     0, 0, 0, -1;
     0, 0, 1, 0]
def Ju : Matrix (Fin 4) (Fin 4) ℤ :=
  !![0, 0, 1, 0;
     0, 0, 0, 1;
     -1, 0, 0, 0;
     0, -1, 0, 0]
def Ku : Matrix (Fin 4) (Fin 4) ℤ :=
  !![0, 0, 0, 1;
     0, 0, -1, 0;
     0, 1, 0, 0;
     -1, 0, 0, 0]

def Id : Matrix (Fin 4) (Fin 4) ℤ :=
  !![0, -1, 0, 0;
     1, 0, 0, 0;
     0, 0, 0, -1;
     0, 0, 1, 0]
def Jd : Matrix (Fin 4) (Fin 4) ℤ :=
  !![0, 0, -1, 0;
     0, 0, 0, 1;
     1, 0, 0, 0;
     0, -1, 0, 0]
def Kd : Matrix (Fin 4) (Fin 4) ℤ :=
  !![0, 0, 0, -1;
     0, 0, -1, 0;
     0, 1, 0, 0;
     1, 0, 0, 0]

def isSignedPerm (M : Matrix (Fin 4) (Fin 4) ℤ) : Bool :=
  ((List.finRange 4).all fun i => ((List.finRange 4).map fun j => Int.natAbs (M i j)).sum == 1) &&
  ((List.finRange 4).all fun j => ((List.finRange 4).map fun i => Int.natAbs (M i j)).sum == 1)

theorem units_signed_perm_skew_sq :
    ([Iu, Ju, Ku, Id, Jd, Kd].all fun M =>
      isSignedPerm M && decide (Mᵀ = -M) && decide (M * M = -1)) = true := by
  decide +kernel

theorem up_quaternion_algebra :
    Iu * Ju = Ku ∧ Ju * Ku = Iu ∧ Ku * Iu = Ju ∧ Iu * Ju = -(Ju * Iu) := by
  refine ⟨by decide, by decide, by decide, by decide⟩

theorem down_quaternion_algebra :
    Id * Jd = Kd ∧ Jd * Kd = Id ∧ Kd * Id = Jd ∧ Id * Jd = -(Jd * Id) := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- Hodge star on `4 × 4` skew-symmetric matrices (`ε_{0123} = +1`, `(*A)_{ab} = (1/2) ∑_{c,d} ε_{abcd} A_{cd}`). -/
def hodgeStar (A : Matrix (Fin 4) (Fin 4) ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of fun a b =>
    match a, b with
    | 0, 1 => A 2 3 | 1, 0 => -A 2 3
    | 2, 3 => A 0 1 | 3, 2 => -A 0 1
    | 0, 2 => -A 1 3 | 2, 0 => A 1 3
    | 1, 3 => -A 0 2 | 3, 1 => A 0 2
    | 0, 3 => A 1 2 | 3, 0 => -A 1 2
    | 1, 2 => A 0 3 | 2, 1 => -A 0 3
    | _, _ => 0

theorem hodge_duality_classes :
    hodgeStar Iu = -Iu ∧ hodgeStar Ju = -Ju ∧ hodgeStar Ku = -Ku ∧
    hodgeStar Id = Id ∧ hodgeStar Jd = Jd ∧ hodgeStar Kd = Kd := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem up_down_commute :
    ([Iu, Ju, Ku].all fun u => [Id, Jd, Kd].all fun d => decide (u * d = d * u)) = true := by
  decide +kernel

#print axioms units_signed_perm_skew_sq
#print axioms up_quaternion_algebra
#print axioms down_quaternion_algebra
#print axioms hodge_duality_classes
#print axioms up_down_commute

end Physics.Particles.HiggsQuaternionUnits