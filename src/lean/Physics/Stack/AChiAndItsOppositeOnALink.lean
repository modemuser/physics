import Mathlib
import Physics.Particles.E10126AndE11E12GravityLine
import Physics.Particles.ThreeAndFamilies
import Physics.SpaceTime.SpaceTimeNullLinks
import Physics.SpaceTime.TwelveFromFourPerpendicular
import Physics.Tick.CountsOfARoot

/-!
# A χ and its opposite on one null link of E12 (`AChiAndItsOppositeOnALink`)

**Records:** CRY-1846
**Shows:**
- `chi_and_opposite_on_one_link`: for every `α : Fin 8 → ℤ` with `pairE 8 α α = 2`, `i : Fin 4`, and `a, b : ℤ`, letting `r₁ = pad8 12 _ α + a • nLink 3 i` and `r₂ = pad8 12 _ (-α) + b • nLink 3 i`:
- `pairE 12 r₁ r₁ = 2` and `pairE 12 r₂ r₂ = 2` (norm-2 vectors in `E12`),
- `pairE 12 r₁ r₂ = -2` (never a meeting `-1`),
- `r₁ + r₂ = (a + b) • nLink 3 i`,
- `pairE 12 (r₁ + r₂) (r₁ + r₂) = 0` (null),
**Does not show:**
- That `r₁, r₂` lie in the `W(E12)`-orbit of simple roots (real roots of `E12`, `run 1969`);
- Compton scattering or emission counts (`608` pairs).
**Rests on:** none (mathematics only)
-/

namespace Physics.Stack.AChiAndItsOppositeOnALink

open Physics.Particles.E10126AndE11E12GravityLine (cartanE pairE)
open Physics.E8.Roof (pair)
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.SpaceTime.SpaceTimeNullLinks (nLink nLink_null nLink_pair_ne nLink_orth_E8 e8Root)
open Physics.SpaceTime.TwelveFromFourPerpendicular (pad8 pairE_symm pairE_pad8_pad8)
open Physics.Tick.CountsOfARoot (daySum)

private lemma pairE12_add_left (u v w : Fin 12 → ℤ) :
    pairE 12 (u + v) w = pairE 12 u w + pairE 12 v w := by
  unfold pairE; rw [add_dotProduct]

private lemma pairE12_add_right (u v w : Fin 12 → ℤ) :
    pairE 12 u (v + w) = pairE 12 u v + pairE 12 u w := by
  unfold pairE; rw [Matrix.mulVec_add, dotProduct_add]

private lemma pairE12_smul_left (c : ℤ) (u v : Fin 12 → ℤ) :
    pairE 12 (c • u) v = c * pairE 12 u v := by
  unfold pairE; exact smul_dotProduct c u _

private lemma pairE12_smul_right (c : ℤ) (u v : Fin 12 → ℤ) :
    pairE 12 u (c • v) = c * pairE 12 u v := by
  unfold pairE; rw [Matrix.mulVec_smul, dotProduct_smul]; rfl

private lemma e8Root_eq_pad8 (k : Fin 8) :
    e8Root 3 k = pad8 12 (by omega) (fun j : Fin 8 => if j = k then 1 else 0) := by
  ext i
  simp only [e8Root, Physics.Particles.E10126AndE11E12GravityLine.eVec, pad8]
  by_cases hi : i.1 < 8
  · simp only [hi, ↓reduceDIte]
    split_ifs with h1
    · rw [Fin.ext_iff] at h1; simp [Pi.single_apply, Fin.ext_iff]; exact h1
    · simp only [Fin.ext_iff] at h1; simp [Fin.ext_iff, h1]
  · simp only [hi, ↓reduceDIte]
    have hne : i ≠ ⟨k.1, by omega⟩ := fun h => hi (by rw [h]; exact k.2)
    simp [hne]

lemma pairE12_nLink_pad8 (i : Fin 4) (u : Fin 8 → ℤ) :
    pairE 12 (nLink 3 i) (pad8 12 (by omega) u) = 0 := by
  have hu : pad8 12 (by omega) u = ∑ k : Fin 8, u k • e8Root 3 k := by
    ext j
    simp only [pad8, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, e8Root_eq_pad8]
    by_cases hj : j.1 < 8
    · simp [hj]
    · simp [hj]
  rw [hu]
  induction (Finset.univ : Finset (Fin 8)) using Finset.induction_on with
  | empty => simp [pairE]
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, pairE12_add_right, pairE12_smul_right,
      nLink_orth_E8 3 i k, mul_zero, zero_add]
    exact ih

lemma pairE12_pad8_nLink (u : Fin 8 → ℤ) (i : Fin 4) :
    pairE 12 (pad8 12 (by omega) u) (nLink 3 i) = 0 := by
  rw [pairE_symm, pairE12_nLink_pad8]

private lemma pad8_neg (α : Fin 8 → ℤ) :
    pad8 12 (by omega) (-α) = -pad8 12 (by omega) α := by
  ext i; simp only [pad8, Pi.neg_apply]; split_ifs <;> ring

private lemma pairE12_neg_left (u v : Fin 12 → ℤ) : pairE 12 (-u) v = -pairE 12 u v := by
  unfold pairE; rw [neg_dotProduct]

private lemma pairE12_neg_right (u v : Fin 12 → ℤ) : pairE 12 u (-v) = -pairE 12 u v := by
  unfold pairE; rw [Matrix.mulVec_neg, dotProduct_neg]

private lemma pairE8_eq_pair (u v : Fin 8 → ℤ) : pairE 8 u v = pair u v := by
  unfold pairE pair
  have he : cartanE 8 = Physics.E8.Storeys.E8 := by decide
  rw [he]

/-- **1. A root and its opposite on one null link of `E12`.** -/
theorem chi_and_opposite_on_one_link (α : Fin 8 → ℤ) (hα : pair α α = 2)
    (i : Fin 4) (a b : ℤ) :
    let r₁ := pad8 12 (by omega) α + a • nLink 3 i
    let r₂ := pad8 12 (by omega) (-α) + b • nLink 3 i
    pairE 12 r₁ r₁ = 2 ∧
    pairE 12 r₂ r₂ = 2 ∧
    pairE 12 r₁ r₂ = -2 ∧
    r₁ + r₂ = (a + b) • nLink 3 i ∧
    pairE 12 (r₁ + r₂) (r₁ + r₂) = 0 ∧
    (∀ u : Fin 8 → ℤ, pairE 12 (r₁ + r₂) (pad8 12 (by omega) u) = 0) := by
  dsimp only
  have h8 : pairE 8 α α = 2 := by rw [pairE8_eq_pair]; exact hα
  have hnull : pairE 12 (nLink 3 i) (nLink 3 i) = 0 := by
    unfold pairE; exact nLink_null 3 i
  have h11 : pairE 12 (pad8 12 (by omega) α + a • nLink 3 i)
      (pad8 12 (by omega) α + a • nLink 3 i) = 2 := by
    rw [pairE12_add_left, pairE12_add_right, pairE12_add_right,
      pairE12_smul_left, pairE12_smul_right, pairE12_smul_left, pairE12_smul_right,
      pairE_pad8_pad8, h8, pairE12_pad8_nLink, pairE12_nLink_pad8, hnull]
    ring
  have h22 : pairE 12 (pad8 12 (by omega) (-α) + b • nLink 3 i)
      (pad8 12 (by omega) (-α) + b • nLink 3 i) = 2 := by
    rw [pad8_neg, pairE12_add_left, pairE12_add_right, pairE12_add_right,
      pairE12_neg_left, pairE12_neg_right, pairE12_neg_left, pairE12_neg_right,
      pairE12_smul_left, pairE12_smul_right, pairE12_smul_left, pairE12_smul_right,
      pairE_pad8_pad8, h8, pairE12_pad8_nLink, pairE12_nLink_pad8, hnull]
    ring
  have h12 : pairE 12 (pad8 12 (by omega) α + a • nLink 3 i)
      (pad8 12 (by omega) (-α) + b • nLink 3 i) = -2 := by
    rw [pad8_neg, pairE12_add_left, pairE12_add_right, pairE12_add_right,
      pairE12_neg_right, pairE12_smul_left, pairE12_smul_right, pairE12_smul_left,
      pairE12_smul_right, pairE12_neg_right, pairE_pad8_pad8, h8, pairE12_pad8_nLink,
      pairE12_nLink_pad8, hnull]
    ring
  have hsum : (pad8 12 (by omega) α + a • nLink 3 i) +
      (pad8 12 (by omega) (-α) + b • nLink 3 i) = (a + b) • nLink 3 i := by
    rw [pad8_neg]
    ext k; simp; ring
  refine ⟨h11, h22, h12, hsum, ?_, fun u => ?_⟩
  · rw [hsum, pairE12_smul_left, pairE12_smul_right, hnull]; ring
  · rw [hsum, pairE12_smul_left, pairE12_nLink_pad8, mul_zero]

/-- **2. On two different links `i ≠ j`:** product `-2 - a * b`, sum norm `-2 * a * b`. -/
theorem chi_and_opposite_on_two_links (α : Fin 8 → ℤ) (hα : pair α α = 2)
    (i j : Fin 4) (hij : i ≠ j) (a b : ℤ) :
    let r₁ := pad8 12 (by omega) α + a • nLink 3 i
    let r₂ := pad8 12 (by omega) (-α) + b • nLink 3 j
    pairE 12 r₁ r₂ = -2 - a * b ∧
    pairE 12 (r₁ + r₂) (r₁ + r₂) = -2 * a * b := by
  dsimp only
  have h8 : pairE 8 α α = 2 := by rw [pairE8_eq_pair]; exact hα
  have hnull_i : pairE 12 (nLink 3 i) (nLink 3 i) = 0 := by unfold pairE; exact nLink_null 3 i
  have hnull_j : pairE 12 (nLink 3 j) (nLink 3 j) = 0 := by unfold pairE; exact nLink_null 3 j
  have hij' : pairE 12 (nLink 3 i) (nLink 3 j) = -1 := by unfold pairE; exact nLink_pair_ne 3 hij
  have hji' : pairE 12 (nLink 3 j) (nLink 3 i) = -1 := by unfold pairE; exact nLink_pair_ne 3 hij.symm
  have h12 : pairE 12 (pad8 12 (by omega) α + a • nLink 3 i)
      (pad8 12 (by omega) (-α) + b • nLink 3 j) = -2 - a * b := by
    rw [pad8_neg, pairE12_add_left, pairE12_add_right, pairE12_add_right,
      pairE12_neg_right, pairE12_smul_left, pairE12_smul_right, pairE12_smul_left,
      pairE12_smul_right, pairE12_neg_right, pairE_pad8_pad8, h8, pairE12_pad8_nLink,
      pairE12_nLink_pad8, hij']
    ring
  have hsum : (pad8 12 (by omega) α + a • nLink 3 i) +
      (pad8 12 (by omega) (-α) + b • nLink 3 j) =
      a • nLink 3 i + b • nLink 3 j := by
    rw [pad8_neg]; ext k; simp; ring
  refine ⟨h12, ?_⟩
  rw [hsum, pairE12_add_left, pairE12_add_right, pairE12_add_right,
    pairE12_smul_left, pairE12_smul_right, pairE12_smul_left, pairE12_smul_right,
    pairE12_smul_left, pairE12_smul_right, pairE12_smul_left, pairE12_smul_right,
    hnull_i, hnull_j, hij', hji']
  ring

/-- **3. Day sums cancel:** `daySum α + daySum (-α) = 0`, so taking `a, b` as day sums gives `0`. -/
theorem daySum_coeffs_cancel (α : Fin 8 → ℤ) : daySum α + daySum (-α) = 0 := by
  unfold daySum pair
  rw [neg_dotProduct]
  ring

/-- **4. Witness:** `α = ![1, 0, 0, 0, 0, 0, 0, 0] ∈ rl`, `pair α α = 2`, `i = 0, a = 1, b = 2`. -/
theorem witness_chi_on_link :
    ∃ α ∈ rl, pair α α = 2 ∧
      let r₁ := pad8 12 (by omega) α + (1 : ℤ) • nLink 3 0
      let r₂ := pad8 12 (by omega) (-α) + (2 : ℤ) • nLink 3 0
      pairE 12 r₁ r₁ = 2 ∧ pairE 12 r₂ r₂ = 2 ∧ pairE 12 r₁ r₂ = -2 ∧
      r₁ + r₂ = (3 : ℤ) • nLink 3 0 ∧ pairE 12 (r₁ + r₂) (r₁ + r₂) = 0 := by
  have hmem : (![1, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) ∈ rl := by decide +kernel
  have hnorm : pair (![1, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) ![1, 0, 0, 0, 0, 0, 0, 0] = 2 := by
    decide
  have h := chi_and_opposite_on_one_link ![1, 0, 0, 0, 0, 0, 0, 0] hnorm 0 1 2
  refine ⟨![1, 0, 0, 0, 0, 0, 0, 0], hmem, hnorm, h.1, h.2.1, h.2.2.1, ?_, h.2.2.2.2.1⟩
  simpa using h.2.2.2.1

end Physics.Stack.AChiAndItsOppositeOnALink

#print axioms Physics.Stack.AChiAndItsOppositeOnALink.chi_and_opposite_on_one_link
#print axioms Physics.Stack.AChiAndItsOppositeOnALink.chi_and_opposite_on_two_links
#print axioms Physics.Stack.AChiAndItsOppositeOnALink.daySum_coeffs_cancel
#print axioms Physics.Stack.AChiAndItsOppositeOnALink.witness_chi_on_link
