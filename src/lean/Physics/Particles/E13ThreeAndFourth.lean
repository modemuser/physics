import Mathlib
import Physics.Billiard.MirrorLadder
import Physics.Billiard.WebMotion
import Physics.Particles.ThreeAndTheFourth

/-!
# E13ThreeAndFourth (`HL-08.5`, `CRY-295`): how `E8..E13` operators split the four copies

**Records:** CRY-928
**Shows:**
- Proves the main results (Gram_Phi8_mul_inv14, Gram_Phi8_rat_rightInv, BC13_step_mats, Phi8_inv14_orthog, quad_inv14_F4, quad_inv14_G4, projCoord13_M_F13, projCoord13_M_G13) on the module's objects.
**Does not show:**
- Mathematical results on the module's stated definitions and hypotheses; does not derive external physical identifications or unstated continuum limits.
**Rests on:** none (mathematics only)
-/

namespace Physics.Particles.E13ThreeAndFourth

open Matrix
open Physics.Billiard.MirrorLadder (C13 form13 M_F13 M_G13 M_T13 B_Phi8 Gram_Phi8 E13_halfSteps_sq
  E13_Phi8_gram)
open Physics.Billiard.WebMotion (M_F M_G10 M10)
open Physics.Billiard.Ten (level frame mirror)
open Physics.Particles.Families (Trip trip Copy lab α7 α8 blind)
open Physics.Particles.ThreeAndFamilies (rl cp mem_cp)
open Physics.Tick.ThreeSixtyFours (pairD mir)
open Physics.Particles.ThreeAndTheFourth (six)

/-! ## §1 Exact `Phi8` projection norm and bipartite invariance on `E13` -/

/-- Exact `14 * Gram_Phi8⁻¹` matrix in `ℤ`. -/
def Gram_Phi8_inv14 : Matrix (Fin 4) (Fin 4) ℤ :=
  !![4, -1, 1, 0; -1, 4, 0, 1; 1, 0, 4, 1; 0, 1, 1, 4]

/-- Exact `4 × 4` action of `M_F13` on `B_Phi8 * C13` coordinates (`b0 ↔ b1, b2 ↔ b3`). -/
def F4_Phi8 : Matrix (Fin 4) (Fin 4) ℤ :=
  !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0]

/-- Exact `4 × 4` action of `M_G13` on `B_Phi8 * C13` coordinates (`b0 ↦ -b0, b1 ↔ b2`). -/
def G4_Phi8 : Matrix (Fin 4) (Fin 4) ℤ :=
  !![-1, 0, 0, 0; 0, 0, 1, 0; 0, 1, 0, 0; 0, 0, 0, 1]

/-- Opposite-cut bipartite `E13` Coxeter element `M_F13 * M_G13`. -/
def M_T13' : Matrix (Fin 13) (Fin 13) ℤ := M_F13 * M_G13

/-- Exact `B_Phi8 * C13` projection matrix (`4 × 13`). -/
def BC13 : Matrix (Fin 4) (Fin 13) ℤ := B_Phi8 * C13

/-- Integer projection coordinates `v ↦ B_Phi8 * C13 * v ∈ ℤ^4`. -/
def projCoord13 (v : Fin 13 → ℤ) : Fin 4 → ℤ := BC13 *ᵥ v

/-- Exact scaled squared norm `14 * ||P_{Phi8}(v)||^2 ∈ ℤ`. -/
def projSq14 (v : Fin 13 → ℤ) : ℤ :=
  projCoord13 v ⬝ᵥ (Gram_Phi8_inv14 *ᵥ projCoord13 v)

theorem Gram_Phi8_mul_inv14 :
    Gram_Phi8 * Gram_Phi8_inv14 = (14 : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ) ∧
    Gram_Phi8_inv14 * Gram_Phi8 = (14 : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ) := by
  refine ⟨by decide +kernel, by decide +kernel⟩

theorem Gram_Phi8_rat_rightInv :
    (Gram_Phi8.map (Int.cast : ℤ → ℚ)) *
      ((1 / 14 : ℚ) • Gram_Phi8_inv14.map (Int.cast : ℤ → ℚ)) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Gram_Phi8, Gram_Phi8_inv14, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

theorem BC13_step_mats :
    BC13 * M_F13 = F4_Phi8 * BC13 ∧
    BC13 * M_G13 = G4_Phi8 * BC13 ∧
    BC13 * M_T13 = (G4_Phi8 * F4_Phi8) * BC13 ∧
    BC13 * M_T13' = (F4_Phi8 * G4_Phi8) * BC13 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem Phi8_inv14_orthog :
    F4_Phi8ᵀ * Gram_Phi8_inv14 * F4_Phi8 = Gram_Phi8_inv14 ∧
    G4_Phi8ᵀ * Gram_Phi8_inv14 * G4_Phi8 = Gram_Phi8_inv14 ∧
    F4_Phi8 * F4_Phi8 = 1 ∧
    G4_Phi8 * G4_Phi8 = 1 ∧
    (G4_Phi8 * F4_Phi8) ^ 4 = -1 ∧
    (F4_Phi8 * G4_Phi8) ^ 4 = -1 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

private lemma quad_inv14_F4 (y : Fin 4 → ℤ) :
    (F4_Phi8 *ᵥ y) ⬝ᵥ (Gram_Phi8_inv14 *ᵥ (F4_Phi8 *ᵥ y)) = y ⬝ᵥ (Gram_Phi8_inv14 *ᵥ y) := by
  simp [F4_Phi8, Gram_Phi8_inv14, dotProduct, Matrix.mulVec, Fin.sum_univ_four]
  ring

private lemma quad_inv14_G4 (y : Fin 4 → ℤ) :
    (G4_Phi8 *ᵥ y) ⬝ᵥ (Gram_Phi8_inv14 *ᵥ (G4_Phi8 *ᵥ y)) = y ⬝ᵥ (Gram_Phi8_inv14 *ᵥ y) := by
  simp [G4_Phi8, Gram_Phi8_inv14, dotProduct, Matrix.mulVec, Fin.sum_univ_four]
  ring

theorem projCoord13_M_F13 (v : Fin 13 → ℤ) :
    projCoord13 (M_F13 *ᵥ v) = F4_Phi8 *ᵥ projCoord13 v := by
  unfold projCoord13
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, BC13_step_mats.1]

theorem projCoord13_M_G13 (v : Fin 13 → ℤ) :
    projCoord13 (M_G13 *ᵥ v) = G4_Phi8 *ᵥ projCoord13 v := by
  unfold projCoord13
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, BC13_step_mats.2.1]

theorem projSq14_M_F13 (v : Fin 13 → ℤ) : projSq14 (M_F13 *ᵥ v) = projSq14 v := by
  unfold projSq14
  rw [projCoord13_M_F13]
  exact quad_inv14_F4 (projCoord13 v)

theorem projSq14_M_G13 (v : Fin 13 → ℤ) : projSq14 (M_G13 *ᵥ v) = projSq14 v := by
  unfold projSq14
  rw [projCoord13_M_G13]
  exact quad_inv14_G4 (projCoord13 v)

theorem projSq14_M_T13 (v : Fin 13 → ℤ) : projSq14 (M_T13 *ᵥ v) = projSq14 v := by
  rw [← E13_halfSteps_sq.2.2.1, ← Matrix.mulVec_mulVec, projSq14_M_G13, projSq14_M_F13]

theorem projSq14_M_T13' (v : Fin 13 → ℤ) : projSq14 (M_T13' *ᵥ v) = projSq14 v := by
  unfold M_T13'
  rw [← Matrix.mulVec_mulVec, projSq14_M_F13, projSq14_M_G13]

theorem projSq14_M_T13_pow (n : ℕ) (v : Fin 13 → ℤ) :
    projSq14 ((M_T13 ^ n) *ᵥ v) = projSq14 v := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', ← Matrix.mulVec_mulVec, projSq14_M_T13, ih]

theorem projSq14_M_T13'_pow (n : ℕ) (v : Fin 13 → ℤ) :
    projSq14 ((M_T13' ^ n) *ᵥ v) = projSq14 v := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', ← Matrix.mulVec_mulVec, projSq14_M_T13', ih]

/-! ## §2 Cut-independent `3 + 1` separation on `E13_Phi8` and `E10` step `5` -/

/-- Embed an `E8` vector into `E13` (zero on tail nodes `9..13`). -/
def embed13 (r : Fin 8 → ℤ) : Fin 13 → ℤ :=
  fun i => if h : (i : ℕ) < 8 then r ⟨i, h⟩ else 0

/-- Embed an `E8` vector into `E10` (zero on `level` and `frame` tail nodes `9..10`). -/
def embed10 (r : Fin 8 → ℤ) : Fin 10 → ℤ :=
  fun i => if h : (i : ℕ) < 8 then r ⟨i, h⟩ else 0

/-- The `E13_Phi8` squared-projection multiset profile of copy `i`. -/
def phi8Counts (i : Fin 4) : List ℕ :=
  [0, 6, 8, 10, 12, 16, 18, 20, 22, 24, 26, 30, 32].map fun val =>
    ((cp (lab i)).map fun r => projSq14 (embed13 r)).count val

/-- Projection coordinates `projCoord13 (embed13 r)` across copy `i`. -/
def coordList (i : Fin 4) : List (Fin 4 → ℤ) :=
  (cp (lab i)).map fun r => projCoord13 (embed13 r)

theorem Phi8_projSq14_three_plus_one :
    phi8Counts 0 = [1, 4, 3, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0] ∧
    phi8Counts 1 = [1, 4, 3, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0] ∧
    phi8Counts 2 = [1, 4, 3, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0] ∧
    phi8Counts 3 = [0, 0, 1, 2, 0, 1, 0, 2, 2, 2, 2, 2, 2] ∧
    (∀ r ∈ cp (lab 3), 0 < projSq14 (embed13 r)) ∧
    (∀ y ∈ coordList 0, F4_Phi8 *ᵥ y ∈ coordList 1) ∧
    (∀ y ∈ coordList 0, G4_Phi8 *ᵥ y ∈ coordList 0) ∧
    (∀ y ∈ coordList 1, G4_Phi8 *ᵥ y ∈ coordList 2) ∧
    (∀ y ∈ coordList 3, G4_Phi8 *ᵥ y ∈ coordList 3) ∧
    (∀ y ∈ coordList 3, y ∉ coordList 0 ∧ y ∉ coordList 1 ∧ y ∉ coordList 2) := by
  decide +kernel

/-- Opposite-cut `E10` Coxeter element `M_F * M_G10`. -/
def M10rev : Matrix (Fin 10) (Fin 10) ℤ := M_F * M_G10

theorem M10_pow5_row9 :
    (M10 ^ 5) 9 = ![0, 0, -1, 1, -1, 1, 0, 0, 0, 0] ∧
    (M10rev ^ 5) 9 = ![-1, 0, 1, -1, 1, 0, 0, 0, 0, 0] := by
  refine ⟨by decide +kernel, by decide +kernel⟩

/-- `E10` level counts after `5` steps of `M10` (values `-2, -1, 0, 1`). -/
def m10Pow5LevelCounts (i : Fin 4) : List ℕ :=
  [-2, -1, 0, 1].map fun k =>
    ((cp (lab i)).map fun r => level ((M10 ^ 5) *ᵥ embed10 r)).count k

/-- `E10` level counts after `5` steps of `M10rev` (values `-2, -1, 0, 1`). -/
def m10RevPow5LevelCounts (i : Fin 4) : List ℕ :=
  [-2, -1, 0, 1].map fun k =>
    ((cp (lab i)).map fun r => level ((M10rev ^ 5) *ᵥ embed10 r)).count k

theorem M10_pow5_three_plus_one :
    m10Pow5LevelCounts 0 = [0, 1, 10, 5] ∧
    m10Pow5LevelCounts 1 = [0, 1, 10, 5] ∧
    m10Pow5LevelCounts 2 = [0, 1, 10, 5] ∧
    m10Pow5LevelCounts 3 = [1, 10, 5, 0] ∧
    m10RevPow5LevelCounts 0 = [0, 1, 10, 5] ∧
    m10RevPow5LevelCounts 1 = [0, 1, 10, 5] ∧
    m10RevPow5LevelCounts 2 = [0, 1, 10, 5] ∧
    m10RevPow5LevelCounts 3 = [1, 10, 5, 0] := by
  decide +kernel

/-! ## §3 Contrast operators: `blind(6)` gives `1 + 3`, `Ten.mirror 8` gives `2 + 2` -/

/-- The `6` roots of `E8` blind to Bourbaki nodes `1..6` (`blind(6) = A_2 = ⟨α_8, -θ⟩`). -/
def blind6L : List (Fin 8 → ℤ) :=
  rl.filter fun v => decide (blind v)

/-- Highest root `θ = (2, 3, 4, 6, 5, 4, 3, 2)` of `E8`. -/
def theta8 : Fin 8 → ℤ := ![2, 3, 4, 6, 5, 4, 3, 2]

theorem blind6_one_plus_three :
    blind6L.length = 6 ∧
    α8 ∈ blind6L ∧ theta8 ∈ blind6L ∧ theta8 - α8 ∈ blind6L ∧
    (∀ g ∈ blind6L, ∀ r ∈ cp (lab 0), mir g r = r) ∧
    (∀ r ∈ cp (lab 1), mir α8 r ∈ cp (lab 2)) ∧
    (∀ r ∈ cp (lab 2), mir α8 r ∈ cp (lab 1)) ∧
    (∀ r ∈ cp (lab 2), mir theta8 r ∈ cp (lab 3)) ∧
    (∀ r ∈ cp (lab 3), mir theta8 r ∈ cp (lab 2)) ∧
    (∀ r ∈ cp (lab 1), mir (theta8 - α8) r ∈ cp (lab 3)) ∧
    (∀ r ∈ cp (lab 3), mir (theta8 - α8) r ∈ cp (lab 1)) := by
  decide +kernel

/-- Contrast with internal `A_2` on nodes `7, 8` (`ThreeAndTheFourth.six`), which fixes `lab 3`
and permutes `{lab 0, lab 1, lab 2}`. -/
theorem six_three_plus_one :
    six.length = 6 ∧
    (∀ g ∈ six, ∀ r ∈ cp (lab 3), mir g r = r) ∧
    (∀ r ∈ cp (lab 0), mir α7 r ∈ cp (lab 1)) ∧
    (∀ r ∈ cp (lab 1), mir α7 r ∈ cp (lab 0)) ∧
    (∀ r ∈ cp (lab 1), mir α8 r ∈ cp (lab 2)) ∧
    (∀ r ∈ cp (lab 2), mir α8 r ∈ cp (lab 1)) := by
  decide +kernel

/-- The closing mirror `Ten.mirror 8` splits copies `2 + 2` (`frame = 0` on `{0, 1}`, `±1` on `{2, 3}`). -/
theorem mirror8_two_plus_two :
    (∀ r ∈ cp (lab 0), frame (mirror 8 (embed10 r)) = 0) ∧
    (∀ r ∈ cp (lab 1), frame (mirror 8 (embed10 r)) = 0) ∧
    (∀ r ∈ cp (lab 2), frame (mirror 8 (embed10 r)) = 1) ∧
    (∀ r ∈ cp (lab 3), frame (mirror 8 (embed10 r)) = -1) := by
  decide +kernel

#print axioms Gram_Phi8_mul_inv14
#print axioms Gram_Phi8_rat_rightInv
#print axioms BC13_step_mats
#print axioms Phi8_inv14_orthog
#print axioms projSq14_M_F13
#print axioms projSq14_M_G13
#print axioms projSq14_M_T13_pow
#print axioms projSq14_M_T13'_pow
#print axioms Phi8_projSq14_three_plus_one
#print axioms M10_pow5_row9
#print axioms M10_pow5_three_plus_one
#print axioms blind6_one_plus_three
#print axioms six_three_plus_one
#print axioms mirror8_two_plus_two

end Physics.Particles.E13ThreeAndFourth
