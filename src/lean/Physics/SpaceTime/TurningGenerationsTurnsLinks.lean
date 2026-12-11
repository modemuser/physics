import Mathlib
import Physics.Particles.E10126AndE11E12GravityLine
import Physics.SpaceTime.SpaceTimeNullLinks
import Physics.Tick.TheSquareOfTheCopies
import Physics.Tick.CountsOfARoot
import Physics.Particles.OneTableTwoDictionaries

/-!
# Turning Generations Turns the Null Links (`TurningGenerationsTurnsLinks`)

**Records:** CRY-1602
**Shows:**
- Proves the main results (c4_pow_checks, frame4_C4, linkTurnInv_basis_check, linkTurnInv_add, linkTurnInv_smul, vLink_C4_equivariant, vLink_C4_all_240) on the module's objects.
**Does not show:**
- Blank `III.x`: the choice of which of the 4 generations goes with each non-level link is only fixed up to `A_3` symmetry (turning `C4` cycles all four consistently).
**Rests on:** none (mathematics only)
-/

namespace Physics.SpaceTime.TurningGenerationsTurnsLinks

open Matrix
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Particles.E10126AndE11E12GravityLine (sE)
open Physics.SpaceTime.SpaceTimeNullLinks (nLink)
open Physics.Tick.TheSquareOfTheCopies (C4 C4_2 C4inv)
open Physics.Tick.CountsOfARoot (daySum)
open Physics.Particles.OneTableTwoDictionaries (gMatTab)

/-- Four day sums of `α` along the `C4` cycle `α, C4 α, C4² α, C4⁻¹ α`. -/
def frame4 (r : Fin 8 → ℤ) : Fin 4 → ℤ :=
  ![daySum r, daySum (C4 *ᵥ r), daySum (C4_2 *ᵥ r), daySum (C4inv *ᵥ r)]

/-- Signed four null links of `E_{12}` (`-nLink 3 j`). -/
def negLink12 (j : Fin 4) : Fin 12 → ℤ := fun i => -(nLink 3 j i)

/-- Frame vector in the `E_8`-orthogonal complement of `E_{12}`: `v(α) = ∑_{i=0..3} f_i n_i`. -/
def vLink (r : Fin 8 → ℤ) : Fin 12 → ℤ :=
  ∑ i : Fin 4, frame4 r i • negLink12 i

/-- Tail turn `(s_{10} s_{11} s_{12})⁻¹ = s_{12} s_{11} s_{10}` on `Fin 12 → ℤ`. -/
def linkTurnInv (x : Fin 12 → ℤ) : Fin 12 → ℤ :=
  sE 12 11 (sE 12 10 (sE 12 9 x))

/-- Forward tail turn `s_{10} s_{11} s_{12}` on `Fin 12 → ℤ`. -/
def linkTurn (x : Fin 12 → ℤ) : Fin 12 → ℤ :=
  sE 12 9 (sE 12 10 (sE 12 11 x))

private lemma c4_pow_checks :
    C4 * C4 = C4_2 ∧ C4 * C4_2 = C4inv ∧ C4 * C4inv = 1 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem frame4_C4 (r : Fin 8 → ℤ) :
    frame4 (C4 *ᵥ r) =
      ![frame4 r 1, frame4 r 2, frame4 r 3, frame4 r 0] := by
  have hc := c4_pow_checks
  have h1 : C4 *ᵥ (C4 *ᵥ r) = C4_2 *ᵥ r := by rw [Matrix.mulVec_mulVec, hc.1]
  have h2 : C4_2 *ᵥ (C4 *ᵥ r) = C4inv *ᵥ r := by
    have hmul : C4_2 * C4 = C4inv := by decide +kernel
    rw [Matrix.mulVec_mulVec, hmul]
  have h3 : C4inv *ᵥ (C4 *ᵥ r) = r := by
    have hmul : C4inv * C4 = 1 := by decide +kernel
    rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
  ext i
  fin_cases i <;> simp [frame4, h1, h2, h3]

private lemma linkTurnInv_basis_check :
    linkTurnInv (negLink12 0) = negLink12 3 ∧
    linkTurnInv (negLink12 1) = negLink12 0 ∧
    linkTurnInv (negLink12 2) = negLink12 1 ∧
    linkTurnInv (negLink12 3) = negLink12 2 ∧
    (∀ j : Fin 4, linkTurn (linkTurnInv (negLink12 j)) = negLink12 j) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    fun j => by fin_cases j <;> decide +kernel⟩

private lemma linkTurnInv_add (x y : Fin 12 → ℤ) :
    linkTurnInv (x + y) = linkTurnInv x + linkTurnInv y := by
  have hs : ∀ (k : Fin 12) (a b : Fin 12 → ℤ), sE 12 k (a + b) = sE 12 k a + sE 12 k b := by
    intro k a b
    simp only [sE, Physics.Particles.E10126AndE11E12GravityLine.pairE, add_dotProduct]
    ext i
    simp [Pi.sub_apply, Pi.add_apply]
    ring
  simp only [linkTurnInv, hs]

private lemma linkTurnInv_smul (c : ℤ) (x : Fin 12 → ℤ) :
    linkTurnInv (c • x) = c • linkTurnInv x := by
  have hs : ∀ (k : Fin 12) (c : ℤ) (a : Fin 12 → ℤ), sE 12 k (c • a) = c • sE 12 k a := by
    intro k c a
    simp only [sE, Physics.Particles.E10126AndE11E12GravityLine.pairE, smul_dotProduct]
    ext i
    simp [Pi.sub_apply, Pi.smul_apply]
    ring
  simp only [linkTurnInv, hs]

/-- **Equivariance theorem (`CRY-1512`)**: turning the four generations by `C4` on any vector `r`
    (in particular all `240` E8 roots `r ∈ rl`) turns `vLink r` by `(s_{10} s_{11} s_{12})⁻¹`. -/
theorem vLink_C4_equivariant (r : Fin 8 → ℤ) :
    vLink (C4 *ᵥ r) = linkTurnInv (vLink r) := by
  unfold vLink
  rw [Fin.sum_univ_four, frame4_C4]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_succ, Matrix.vecHead, Matrix.vecTail, Function.comp_apply]
  rw [Fin.sum_univ_four, linkTurnInv_add, linkTurnInv_add, linkTurnInv_add,
    linkTurnInv_smul, linkTurnInv_smul, linkTurnInv_smul, linkTurnInv_smul]
  rw [linkTurnInv_basis_check.1, linkTurnInv_basis_check.2.1,
    linkTurnInv_basis_check.2.2.1, linkTurnInv_basis_check.2.2.2.1]
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem vLink_C4_all_240 :
    ∀ r ∈ rl, vLink (C4 *ᵥ r) = linkTurnInv (vLink r) := fun r _ =>
  vLink_C4_equivariant r

end Physics.SpaceTime.TurningGenerationsTurnsLinks
