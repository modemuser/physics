import Mathlib
import Physics.Particles.E10126AndE11E12GravityLine
import Physics.SpaceTime.SpaceTimeNullLinks
import Physics.SpaceTime.ComplementOfE8
import Physics.SpaceTime.NullLinks

/-!
# Node 10 Swaps the Two Null Coordinates While `E_8` Fixes Them (`TheNodeSwapsTheRays`)

**Records:** CRY-1600
**Shows:**
- Proves the main results (pairE_left_eVec, pairE_right_eVec, pairE_add_left, pairE_sub_left, pairE_smul_left, pairE_eVec_eVec, pairE_deltaN_eVec9, pairE_deltaPrime_eVec9) on the module's objects.
**Does not show:**
- Any physical interpretation of `δ, δ'` or the Weyl reflection `s_{10}`.
**Rests on:** none (mathematics only)
-/

namespace Physics.SpaceTime.TheNodeSwapsTheRays

open Matrix Physics.E8.Storeys
open Physics.Particles.E10126AndE11E12GravityLine (cartanE pairE pairE_symm eVec sE)
open Physics.SpaceTime.SpaceTimeNullLinks (nLink nLink_orth_E8)
open Physics.SpaceTime.ComplementOfE8 (deltaN deltaPrimeN uaBasis)
open Physics.SpaceTime.NullLinks (nLink_zero_eq_delta nLink_one_eq_deltaPrime)

private lemma pairE_left_eVec (n : ℕ) (k : Fin n) (v : Fin n → ℤ) :
    pairE n (eVec n k) v = (cartanE n *ᵥ v) k := by
  unfold pairE eVec
  simp [dotProduct, Matrix.mulVec, Pi.single_apply]

private lemma pairE_right_eVec (n : ℕ) (v : Fin n → ℤ) (k : Fin n) :
    pairE n v (eVec n k) = (cartanE n *ᵥ v) k := by
  rw [pairE_symm, pairE_left_eVec]

private lemma pairE_add_left (n : ℕ) (u v w : Fin n → ℤ) :
    pairE n (u + v) w = pairE n u w + pairE n v w := by
  simp [pairE, add_dotProduct]

private lemma pairE_sub_left (n : ℕ) (u v w : Fin n → ℤ) :
    pairE n (u - v) w = pairE n u w - pairE n v w := by
  simp [pairE, sub_dotProduct]

private lemma pairE_smul_left (n : ℕ) (c : ℤ) (u w : Fin n → ℤ) :
    pairE n (c • u) w = c * pairE n u w := by
  simp only [pairE, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

private lemma pairE_eVec_eVec (n : ℕ) (k l : Fin n) :
    pairE n (eVec n k) (eVec n l) = cartanE n k l := by
  rw [pairE_left_eVec]
  unfold Matrix.mulVec dotProduct eVec
  simp [Pi.single_apply]

private lemma pairE_deltaN_eVec9 {d : ℕ} (hd : 1 ≤ d) :
    pairE (9 + d) (deltaN (9 + d)) (eVec (9 + d) ⟨9, by omega⟩) = -1 := by
  rw [pairE_right_eVec]
  unfold Matrix.mulVec dotProduct
  have hterm : ∀ j : Fin (9 + d), cartanE (9 + d) ⟨9, by omega⟩ j * deltaN (9 + d) j =
      if j = ⟨8, by omega⟩ then -1 else 0 := by
    intro j
    by_cases hj8 : j = ⟨8, by omega⟩
    · subst hj8
      have hc : cartanE (9 + d) ⟨9, by omega⟩ ⟨8, by omega⟩ = -1 := by
        simp [cartanE, show ¬ (9 < 8 ∧ (8 : ℕ) < 8) by omega]
      have hd8 : deltaN (9 + d) ⟨8, by omega⟩ = 1 := by norm_num [deltaN]
      simp [hc, hd8]
    · have hjval : j.val ≠ 8 := fun h => hj8 (Fin.ext h)
      by_cases hjlt8 : j.val < 8
      · have hc : cartanE (9 + d) ⟨9, by omega⟩ j = 0 := by
          dsimp only [cartanE, Matrix.of_apply]
          have h98 : ¬ (9 < 8 ∧ j.val < 8) := by omega
          have hne : (⟨9, by omega⟩ : Fin (9 + d)) ≠ j := fun h => by
            have := congrArg Fin.val h; dsimp at this; omega
          have hcond : ¬ ((7 ≤ 9 ∧ 9 + 1 = j.val) ∨ (7 ≤ j.val ∧ j.val + 1 = 9)) := by omega
          rw [dif_neg h98, if_neg hne, if_neg hcond]
        simp [hc, hj8]
      · have hdz : deltaN (9 + d) j = 0 := by simp [deltaN, hjlt8, hjval]
        simp [hdz, hj8]
  simp_rw [hterm]
  simp

private lemma pairE_deltaPrime_eVec9 {d : ℕ} (hd : 1 ≤ d) :
    pairE (9 + d) (deltaPrimeN (9 + d) (by omega)) (eVec (9 + d) ⟨9, by omega⟩) = 1 := by
  unfold deltaPrimeN
  rw [pairE_add_left, pairE_deltaN_eVec9 hd, pairE_eVec_eVec]
  have hc : cartanE (9 + d) ⟨9, by omega⟩ ⟨9, by omega⟩ = 2 := by
    simp [cartanE, show ¬ ((9 : ℕ) < 8) by omega]
  rw [hc]; norm_num

theorem s10_swaps_null_pair {d : ℕ} (hd : 1 ≤ d) :
    let s10 := sE (9 + d) ⟨9, by omega⟩
    let δ := deltaN (9 + d)
    let δ' := deltaPrimeN (9 + d) (by omega)
    s10 δ = δ' ∧ s10 δ' = δ := by
  intro s10 δ δ'
  refine ⟨?_, ?_⟩
  · change δ - (pairE (9 + d) δ (eVec (9 + d) ⟨9, by omega⟩)) • eVec (9 + d) ⟨9, by omega⟩ = δ'
    rw [pairE_deltaN_eVec9 hd]
    change δ - (-1 : ℤ) • eVec (9 + d) ⟨9, by omega⟩ = δ + eVec (9 + d) ⟨9, by omega⟩
    rw [neg_one_smul, sub_neg_eq_add]
  · change δ' - (pairE (9 + d) δ' (eVec (9 + d) ⟨9, by omega⟩)) • eVec (9 + d) ⟨9, by omega⟩ = δ
    rw [pairE_deltaPrime_eVec9 hd]
    change (δ + eVec (9 + d) ⟨9, by omega⟩) - (1 : ℤ) • eVec (9 + d) ⟨9, by omega⟩ = δ
    rw [one_smul, add_sub_cancel_right]

theorem s10_fixes_A_tail {d : ℕ} (hd : 1 ≤ d) (j : Fin (d + 1)) (hj : 2 ≤ j.val) :
    sE (9 + d) ⟨9, by omega⟩ (uaBasis (9 + d) ⟨j.val, by omega⟩) =
      uaBasis (9 + d) ⟨j.val, by omega⟩ := by
  have hjne0 : j.val ≠ 0 := by omega
  have hjne1 : j.val ≠ 1 := by omega
  have hlt : j.val < (9 + d) - 8 := by omega
  by_cases hj2 : j.val = 2
  · have hju : uaBasis (9 + d) ⟨j.val, hlt⟩ =
        eVec (9 + d) ⟨10, by omega⟩ - deltaN (9 + d) := by
      simp [uaBasis, hjne0, hjne1, hj2]
    rw [hju, sE, pairE_sub_left, pairE_eVec_eVec, pairE_deltaN_eVec9 hd]
    have hc : cartanE (9 + d) ⟨10, by omega⟩ ⟨9, by omega⟩ = -1 := by
      simp [cartanE, show ¬ ((10 : ℕ) < 8 ∧ (9 : ℕ) < 8) by omega]
    rw [hc]
    simp
  · have hju : uaBasis (9 + d) ⟨j.val, hlt⟩ = eVec (9 + d) ⟨8 + j.val, by omega⟩ := by
      simp [uaBasis, hjne0, hjne1, hj2]
    rw [hju, sE, pairE_eVec_eVec]
    have hc : cartanE (9 + d) ⟨8 + j.val, by omega⟩ ⟨9, by omega⟩ = 0 := by
      dsimp only [cartanE, Matrix.of_apply]
      have h8 : ¬ (8 + j.val < 8 ∧ 9 < 8) := by omega
      have hne : (⟨8 + j.val, by omega⟩ : Fin (9 + d)) ≠ ⟨9, by omega⟩ := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      have hcond : ¬ ((7 ≤ 8 + j.val ∧ (8 + j.val) + 1 = 9) ∨ (7 ≤ 9 ∧ 9 + 1 = 8 + j.val)) := by
        omega
      rw [dif_neg h8, if_neg hne, if_neg hcond]
    rw [hc, zero_smul, sub_zero]

theorem e8_refls_fix_null_pair {d : ℕ} (hd : 1 ≤ d) (k : Fin 8) :
    let sk := sE (9 + d) ⟨k.val, by omega⟩
    let δ := deltaN (9 + d)
    let δ' := deltaPrimeN (9 + d) (by omega)
    sk δ = δ ∧ sk δ' = δ' := by
  intro sk δ δ'
  have h0 : pairE (9 + d) δ (eVec (9 + d) ⟨k.val, by omega⟩) = 0 := by
    change pairE (9 + d) (deltaN (9 + d)) (eVec (9 + d) ⟨k.val, by omega⟩) = 0
    rw [← nLink_zero_eq_delta d]
    exact nLink_orth_E8 d 0 k
  have h1 : pairE (9 + d) δ' (eVec (9 + d) ⟨k.val, by omega⟩) = 0 := by
    change pairE (9 + d) (deltaPrimeN (9 + d) (by omega)) (eVec (9 + d) ⟨k.val, by omega⟩) = 0
    rw [← nLink_one_eq_deltaPrime d hd]
    exact nLink_orth_E8 d ⟨1, by omega⟩ k
  refine ⟨?_, ?_⟩
  · change δ - (pairE (9 + d) δ (eVec (9 + d) ⟨k.val, by omega⟩)) • eVec (9 + d) ⟨k.val, by omega⟩ = δ
    rw [h0, zero_smul, sub_zero]
  · change δ' - (pairE (9 + d) δ' (eVec (9 + d) ⟨k.val, by omega⟩)) • eVec (9 + d) ⟨k.val, by omega⟩ = δ'
    rw [h1, zero_smul, sub_zero]

theorem s10_swaps_U_coords {d : ℕ} (hd : 1 ≤ d) (a b : ℤ) (c : Fin (9 + d) → ℤ)
    (hc : pairE (9 + d) c (eVec (9 + d) ⟨9, by omega⟩) = 0) :
    sE (9 + d) ⟨9, by omega⟩ (a • deltaN (9 + d) + b • deltaPrimeN (9 + d) (by omega) + c) =
      b • deltaN (9 + d) + a • deltaPrimeN (9 + d) (by omega) + c := by
  have hp : pairE (9 + d) (a • deltaN (9 + d) + b • deltaPrimeN (9 + d) (by omega) + c)
      (eVec (9 + d) ⟨9, by omega⟩) = b - a := by
    rw [pairE_add_left, pairE_add_left, pairE_smul_left, pairE_smul_left,
      pairE_deltaN_eVec9 hd, pairE_deltaPrime_eVec9 hd, hc]
    ring
  unfold sE
  rw [hp]
  change (a • deltaN (9 + d) + b • (deltaN (9 + d) + eVec (9 + d) ⟨9, by omega⟩) + c) -
      (b - a) • eVec (9 + d) ⟨9, by omega⟩ =
    b • deltaN (9 + d) + a • (deltaN (9 + d) + eVec (9 + d) ⟨9, by omega⟩) + c
  ext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

end Physics.SpaceTime.TheNodeSwapsTheRays
