import Mathlib
import Physics.SpaceTime.RowOfSeven
import Physics.SpaceTime.ComplementSpannedByLinks

/-!
# E12's root lattice is E8's root lattice plus the link lattice

**Records:** CRY-982
**Shows:**
- `delta1`, `nLink_zero_eq_neg_delta1`, `nLink_one_eq`, `nLink_two_eq`, `nLink_three_eq`: in Bourbaki numbering, `n_1 = -δ_1` with `δ_1 = (2, 3, 4, 6, 5, 4, 3, 2, 1, 0, 0, 0)`, and `n_2 = n_1 - α_{10}`, `n_3 = n_2 - α_{11}`, `n_4 = n_3 - α_{12}` (where `α_k = Pi.single (k-1) 1`; equivalently in `FourNullLinks`.
- `basisMat`, `basisMatInv`, `basisMat_mul_inv`, `inv_mul_basisMat`, `det_basisMat`: the `12 × 12` integer change-of-basis matrix whose rows are the eight simple roots of `E8` (`α_1..α_8`) and the four links (`n_1..n_4`) is lower triangular with diagonal `(1^8, (-1)^4)`, has exact integer inverse `basisMatInv`, and.
- `lattice_is_direct_sum`: every `v : Fin 12 → ℤ` in E12's root lattice decomposes uniquely as `v = embed8Z e + ∑ j : Fin 4, a j • nLink j` (`E8 ⊕ L`, zero glue / index `1`), with the two summands orthogonal under `RowOfSeven.pair12B` (`e8_orth_link_sum`).
**Does not show:**
- E12 Cartan matrix and Bourbaki node order (`RowOfSeven.G12`, `FourNullLinks.G`).
- Classification of real vs imaginary roots of E12 (computed in Python, run 1806).
- Any dynamical or physical reading of the lattice decomposition.
**Rests on:** none (mathematics only)
-/

namespace Physics.SpaceTime.LatticeIsASum

open Matrix
open Physics.SpaceTime.RowOfSeven (G12 pair12B nLink nLink_orth_E8)
open Physics.SpaceTime.FourNullLinks (n1 n2 n3 n4)

/-! ## §1 Explicit formulas for `n_1..n_4` in Bourbaki and `FourNullLinks` coordinates -/

/-- The affine E8 null root `δ_1 = θ + α_9` embedded in Bourbaki E12. -/
def delta1 : Fin 12 → ℤ := ![2, 3, 4, 6, 5, 4, 3, 2, 1, 0, 0, 0]

/-- Simple root `α_{k+1}` (`k : Fin 12`) in `ℤ^{12}`. -/
def alphaZ (k : Fin 12) : Fin 12 → ℤ := Pi.single k 1

theorem nLink_zero_eq_neg_delta1 : nLink 0 = -delta1 := by
  decide +kernel

theorem nLink_one_eq : nLink 1 = nLink 0 - alphaZ 9 := by
  decide +kernel

theorem nLink_two_eq : nLink 2 = nLink 1 - alphaZ 10 := by
  decide +kernel

theorem nLink_three_eq : nLink 3 = nLink 2 - alphaZ 11 := by
  decide +kernel

theorem fnl_links_recurrence :
    n2 = n1 + Pi.single 8 (1 : ℤ) ∧
    n3 = n2 + Pi.single 9 (1 : ℤ) ∧
    n4 = n3 + Pi.single 10 (1 : ℤ) := by
  decide +kernel

/-! ## §2 Change-of-basis matrix from simple roots to `(α_1..α_8, n_1..n_4)` -/

/-- Rows `0..7` are `α_1..α_8`, rows `8..11` are `nLink 0 .. nLink 3` (`n_1..n_4`). -/
def basisMat : Matrix (Fin 12) (Fin 12) ℤ :=
  Matrix.of fun i j =>
    if h : i.val < 8 then (if i = j then 1 else 0)
    else nLink ⟨i.val - 8, by omega⟩ j

/-- Explicit integer inverse of `basisMat`. -/
def basisMatInv : Matrix (Fin 12) (Fin 12) ℤ := !![
   1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  1,  0,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  1,  0,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  1,  0,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  1,  0,  0,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  1,  0,  0,  0,  0;
  -2, -3, -4, -6, -5, -4, -3, -2, -1,  0,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  1, -1,  0,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  1, -1,  0;
   0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  1, -1]

theorem basisMat_mul_inv : basisMat * basisMatInv = 1 := by
  decide +kernel

theorem inv_mul_basisMat : basisMatInv * basisMat = 1 := by
  decide +kernel

theorem basisMat_lower : basisMat.IsLowerTriangular := by
  intro i j hij
  have hij' : i < j := hij
  revert hij'
  fin_cases i <;> fin_cases j <;>
    first | (intro h; exact absurd h (by decide)) | (intro _; decide +kernel)

theorem det_basisMat : basisMat.det = 1 := by
  rw [Matrix.det_of_isLowerTriangular basisMat basisMat_lower]
  decide

/-! ## §3 Unique direct-sum decomposition `Λ_{E12} = E_8 ⊕ L` -/

/-- Embed `e : Fin 8 → ℤ` into Bourbaki `E_{12}` (`Fin 12 → ℤ`) at indices `0..7`. -/
def embed8Z (e : Fin 8 → ℤ) : Fin 12 → ℤ := fun i =>
  if h : i.val < 8 then e ⟨i.val, h⟩ else 0

/-- Exact E8 part of `v : Fin 12 → ℤ` in `E_8 ⊕ L`. -/
def e8Coord (v : Fin 12 → ℤ) (m : Fin 8) : ℤ :=
  v ⟨m.val, by omega⟩ - v 8 * delta1 ⟨m.val, by omega⟩

/-- Exact link coordinates of `v : Fin 12 → ℤ` in `E_8 ⊕ L`. -/
def linkCoord (v : Fin 12 → ℤ) : Fin 4 → ℤ :=
  ![-v 8 + v 9, -v 9 + v 10, -v 10 + v 11, -v 11]

private lemma nLink_tail_vals :
    (nLink 0 8 = -1 ∧ nLink 0 9 = 0 ∧ nLink 0 10 = 0 ∧ nLink 0 11 = 0) ∧
    (nLink 1 8 = -1 ∧ nLink 1 9 = -1 ∧ nLink 1 10 = 0 ∧ nLink 1 11 = 0) ∧
    (nLink 2 8 = -1 ∧ nLink 2 9 = -1 ∧ nLink 2 10 = -1 ∧ nLink 2 11 = 0) ∧
    (nLink 3 8 = -1 ∧ nLink 3 9 = -1 ∧ nLink 3 10 = -1 ∧ nLink 3 11 = -1) := by
  decide +kernel

private lemma nLink_head_eq_neg_delta1 (j : Fin 4) (m : Fin 8) :
    nLink j ⟨m.val, by omega⟩ = -delta1 ⟨m.val, by omega⟩ := by
  revert j m; decide +kernel

theorem eq_e8Coord_add_linkCoord (v : Fin 12 → ℤ) :
    v = embed8Z (e8Coord v) + ∑ j : Fin 4, linkCoord v j • nLink j := by
  funext i
  simp only [Pi.add_apply, Fin.sum_univ_four, Pi.smul_apply, smul_eq_mul]
  have ht := nLink_tail_vals
  have hc0 : linkCoord v 0 = -v 8 + v 9 := rfl
  have hc1 : linkCoord v 1 = -v 9 + v 10 := rfl
  have hc2 : linkCoord v 2 = -v 10 + v 11 := rfl
  have hc3 : linkCoord v 3 = -v 11 := rfl
  by_cases h : i.val < 8
  · have hi : (⟨i.val, h⟩ : Fin 8).val < 8 := h
    have heq : (⟨(⟨i.val, h⟩ : Fin 8).val, by omega⟩ : Fin 12) = i := Fin.ext rfl
    simp only [embed8Z, h, ↓reduceDIte, e8Coord]
    have hn0 : nLink 0 i = -delta1 i := heq ▸ nLink_head_eq_neg_delta1 0 ⟨i.val, h⟩
    have hn1 : nLink 1 i = -delta1 i := heq ▸ nLink_head_eq_neg_delta1 1 ⟨i.val, h⟩
    have hn2 : nLink 2 i = -delta1 i := heq ▸ nLink_head_eq_neg_delta1 2 ⟨i.val, h⟩
    have hn3 : nLink 3 i = -delta1 i := heq ▸ nLink_head_eq_neg_delta1 3 ⟨i.val, h⟩
    rw [heq, hn0, hn1, hn2, hn3, hc0, hc1, hc2, hc3]
    ring
  · have htail : i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 := by omega
    simp only [embed8Z, h, ↓reduceDIte, zero_add]
    rcases htail with rfl | rfl | rfl | rfl
    · simp only [ht.1.1, ht.2.1.1, ht.2.2.1.1, ht.2.2.2.1, hc0, hc1, hc2, hc3]; ring
    · simp only [ht.1.2.1, ht.2.1.2.1, ht.2.2.1.2.1, ht.2.2.2.2.1, hc0, hc1, hc2, hc3]; ring
    · simp only [ht.1.2.2.1, ht.2.1.2.2.1, ht.2.2.1.2.2.1, ht.2.2.2.2.2.1, hc0, hc1, hc2, hc3]; ring
    · simp only [ht.1.2.2.2, ht.2.1.2.2.2, ht.2.2.1.2.2.2, ht.2.2.2.2.2.2, hc0, hc1, hc2, hc3]; ring

theorem lattice_is_direct_sum (v : Fin 12 → ℤ) :
    ∃! p : (Fin 8 → ℤ) × (Fin 4 → ℤ),
      v = embed8Z p.1 + ∑ j : Fin 4, p.2 j • nLink j := by
  refine ⟨(e8Coord v, linkCoord v), eq_e8Coord_add_linkCoord v, ?_⟩
  rintro ⟨e, a⟩ hv
  have ht := nLink_tail_vals
  have h8 : v 8 = -(a 0 + a 1 + a 2 + a 3) := by
    have h := congrFun hv 8
    simp [embed8Z, Fin.sum_univ_four, ht.1.1, ht.2.1.1, ht.2.2.1.1, ht.2.2.2.1] at h
    omega
  have h9 : v 9 = -(a 1 + a 2 + a 3) := by
    have h := congrFun hv 9
    simp [embed8Z, Fin.sum_univ_four, ht.1.2.1, ht.2.1.2.1, ht.2.2.1.2.1, ht.2.2.2.2.1] at h
    omega
  have h10 : v 10 = -(a 2 + a 3) := by
    have h := congrFun hv 10
    simp [embed8Z, Fin.sum_univ_four, ht.1.2.2.1, ht.2.1.2.2.1, ht.2.2.1.2.2.1, ht.2.2.2.2.2.1] at h
    omega
  have h11 : v 11 = -(a 3) := by
    have h := congrFun hv 11
    simp [embed8Z, Fin.sum_univ_four, ht.1.2.2.2, ht.2.1.2.2.2, ht.2.2.1.2.2.2, ht.2.2.2.2.2.2] at h
    omega
  have ha : a = linkCoord v := by
    funext j
    fin_cases j
    · change a 0 = -v 8 + v 9; omega
    · change a 1 = -v 9 + v 10; omega
    · change a 2 = -v 10 + v 11; omega
    · change a 3 = -v 11; omega
  subst ha
  have he : e = e8Coord v := by
    funext m
    have hm := congrFun hv ⟨m.val, by omega⟩
    simp only [Pi.add_apply, Fin.sum_univ_four,
      Pi.smul_apply, smul_eq_mul, embed8Z, m.isLt, ↓reduceDIte, Fin.eta] at hm
    rw [nLink_head_eq_neg_delta1 0 m, nLink_head_eq_neg_delta1 1 m,
      nLink_head_eq_neg_delta1 2 m, nLink_head_eq_neg_delta1 3 m] at hm
    have hsum : linkCoord v 0 + linkCoord v 1 + linkCoord v 2 + linkCoord v 3 = -v 8 := by
      simp [linkCoord]
    have hfac :
        linkCoord v 0 * -delta1 ⟨m.val, by omega⟩ +
        linkCoord v 1 * -delta1 ⟨m.val, by omega⟩ +
        linkCoord v 2 * -delta1 ⟨m.val, by omega⟩ +
        linkCoord v 3 * -delta1 ⟨m.val, by omega⟩ =
        -(linkCoord v 0 + linkCoord v 1 + linkCoord v 2 + linkCoord v 3) *
          delta1 ⟨m.val, by omega⟩ := by ring
    rw [hfac, hsum] at hm
    simp only [neg_neg] at hm
    simp only [e8Coord]
    linarith
  subst he
  rfl

theorem e8_orth_link (m : Fin 8) (j : Fin 4) :
    pair12B (alphaZ ⟨m.val, by omega⟩) (nLink j) = 0 := by
  revert m j; decide +kernel

theorem e8_orth_link_sum (e : Fin 8 → ℤ) (a : Fin 4 → ℤ) :
    pair12B (embed8Z e) (∑ j : Fin 4, a j • nLink j) = 0 := by
  have he : embed8Z e = ∑ m : Fin 8, e m • alphaZ ⟨m.val, by omega⟩ := by
    funext i
    simp only [embed8Z, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, alphaZ]
    by_cases h : i.val < 8
    · simp only [h, ↓reduceDIte]
      rw [Finset.sum_eq_single ⟨i.val, h⟩]
      · simp
      · intro b _ hb; simp [Pi.single_apply, Fin.ext_iff]; intro hbi; exact absurd (Fin.ext hbi.symm) hb
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · simp only [h, ↓reduceDIte]
      rw [Finset.sum_eq_zero]
      intro b _
      have hne : (⟨b.val, by omega⟩ : Fin 12) ≠ i := by
        intro heq; rw [← heq] at h; exact h b.isLt
      simp [hne.symm]
  rw [he]
  unfold pair12B
  rw [sum_dotProduct]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [smul_dotProduct, smul_eq_mul, Matrix.mulVec_sum, dotProduct_sum]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun j _ => ?_)
  rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
  exact mul_eq_zero_of_right _ (e8_orth_link m j)

#print axioms det_basisMat
#print axioms lattice_is_direct_sum
#print axioms e8_orth_link_sum

end Physics.SpaceTime.LatticeIsASum
