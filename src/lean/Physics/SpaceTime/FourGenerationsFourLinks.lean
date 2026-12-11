import Mathlib
import Physics.Particles.E10126AndE11E12GravityLine
import Physics.SpaceTime.SpaceTimeNullLinks
import Physics.SpaceTime.RowOfSeven

/-!
# The Chain Weights (`7..n`) and the Null Links (`FourGenerationsFourLinks`)

**Records:** CRY-1601
**Shows:**
- Proves the main results (pairEQ_scale, weightEZ_step, weightEQ_step, negLinkZ_eq_weight_add_kappa, negLinkQ_eq_weight_add_kappa, weight_kappa_Z_d1, weight_kappa_Z_d2, weight_kappa_Z_d3) on the module's objects.
**Does not show:**
- Outside `n = 12`, `kappaQ d` has nonzero norm `(12 - n)/(n - 5)`, so `κ` being null holds only at `n = 12`.
**Rests on:** none (mathematics only)
-/

namespace Physics.SpaceTime.FourGenerationsFourLinks

open Matrix
open Physics.Particles.E10126AndE11E12GravityLine (cartanE pairE eVec)
open Physics.SpaceTime.SpaceTimeNullLinks (nLink nLink3_eq_reindexed_FNL)
open Physics.SpaceTime.RowOfSeven
  (nLink_eq_neg_fnl nLinkQ E E_orthonormal simple_root_eq_E_diff nLink_eq_tau4_sub_E)

/-- Rational bilinear form of `cartanE n` on `Fin n → ℚ`. -/
def pairEQ (n : ℕ) (u v : Fin n → ℚ) : ℚ :=
  u ⬝ᵥ ((cartanE n).map (Int.castRingHom ℚ) *ᵥ v)

private lemma pairEQ_scale (n : ℕ) (m : ℤ) (hm : m ≠ 0) (uZ vZ : Fin n → ℤ)
    (uQ vQ : Fin n → ℚ) (hu : ∀ i, uQ i = (uZ i : ℚ) / (m : ℚ))
    (hv : ∀ i, vQ i = (vZ i : ℚ) / (m : ℚ)) :
    pairEQ n uQ vQ = (pairE n uZ vZ : ℚ) / ((m : ℚ) * (m : ℚ)) := by
  have hmk : (m : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hm
  unfold pairEQ pairE
  simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, eq_intCast]
  have h1 : (∑ i : Fin n, uQ i * ∑ j : Fin n, (cartanE n i j : ℚ) * vQ j) =
      (∑ i : Fin n, (uZ i : ℚ) * ∑ j : Fin n, (cartanE n i j : ℚ) * (vZ j : ℚ)) /
        ((m : ℚ) * (m : ℚ)) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hvj : (∑ j : Fin n, (cartanE n i j : ℚ) * vQ j) =
        (∑ j : Fin n, (cartanE n i j : ℚ) * (vZ j : ℚ)) / (m : ℚ) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hv j, mul_div_assoc]
    rw [hu i, hvj, div_mul_div_comm]
  rw [h1]
  push_cast
  rfl

/-- Integer-scaled weights `(4 + d) * e_a` for the `A_{n-6}` chain (`n = 9 + d`, `a : Fin (4 + d)`). -/
def weightEZ (d : ℕ) (a : Fin (4 + d)) (i : Fin (9 + d)) : ℤ :=
  (if i.val < 6 then 0 else (9 + d : ℤ) - (i.val : ℤ)) -
  (if 6 ≤ i.val ∧ i.val < 6 + a.val then (4 + d : ℤ) else 0)

def weightEQ (d : ℕ) (a : Fin (4 + d)) (i : Fin (9 + d)) : ℚ :=
  (weightEZ d a i : ℚ) / ((4 + d : ℤ) : ℚ)

/-- Signed links `n_j = -nLink d j` matching `core/spacetime.py` `null_links`. -/
def negLink (d : ℕ) (j : Fin (d + 1)) (i : Fin (9 + d)) : ℤ := -(nLink d j i)

def negLinkQ (d : ℕ) (j : Fin (d + 1)) (i : Fin (9 + d)) : ℚ := (negLink d j i : ℚ)

/-- Integer-scaled offset `(4 + d) * κ_d` where `κ_d = n_0 - e_4`. -/
def kappaZ (d : ℕ) (i : Fin (9 + d)) : ℤ :=
  (4 + d : ℤ) * negLink d 0 i - weightEZ d ⟨3, by omega⟩ i

def kappaQ (d : ℕ) (i : Fin (9 + d)) : ℚ := (kappaZ d i : ℚ) / ((4 + d : ℤ) : ℚ)

private lemma weightEZ_step (d : ℕ) (a : Fin (3 + d)) (i : Fin (9 + d)) :
    weightEZ d ⟨a.val + 1, by omega⟩ i =
      weightEZ d ⟨a.val, by omega⟩ i - (4 + d : ℤ) * eVec (9 + d) ⟨6 + a.val, by omega⟩ i := by
  simp only [weightEZ, eVec, Pi.single_apply, Fin.ext_iff]
  split_ifs <;> omega

theorem weightEQ_step (d : ℕ) (a : Fin (3 + d)) :
    weightEQ d ⟨a.val + 1, by omega⟩ =
      weightEQ d ⟨a.val, by omega⟩ - fun i => (eVec (9 + d) ⟨6 + a.val, by omega⟩ i : ℚ) := by
  ext i
  have hm : ((4 + d : ℤ) : ℚ) ≠ 0 := by positivity
  have hz := congrArg (Int.cast : ℤ → ℚ) (weightEZ_step d a i)
  push_cast at hm hz ⊢
  simp only [weightEQ, Pi.sub_apply]
  push_cast
  rw [hz]
  field_simp [hm]

private lemma negLinkZ_eq_weight_add_kappa (d : ℕ) (j : Fin (d + 1)) (i : Fin (9 + d)) :
    (4 + d : ℤ) * negLink d j i = weightEZ d ⟨3 + j.val, by omega⟩ i + kappaZ d i := by
  simp only [negLink, weightEZ, kappaZ, nLink, Fin.val_zero, add_zero]
  by_cases hi8 : i.val < 8
  · by_cases hi6 : i.val < 6
    · have hnot1 : ¬ (6 ≤ i.val ∧ i.val < 6 + (3 + j.val)) := by omega
      have hnot2 : ¬ (6 ≤ i.val ∧ i.val < 6 + 3) := by omega
      simp [hi8, hi6, hnot1, hnot2]
    · have hlt1 : 6 ≤ i.val ∧ i.val < 6 + (3 + j.val) := by omega
      have hlt2 : 6 ≤ i.val ∧ i.val < 6 + 3 := by omega
      simp [hi8, hi6, hlt1, hlt2]
  · have hi6 : ¬ (i.val < 6) := by omega
    by_cases hi8eq : i.val = 8
    · have hjle : i.val ≤ 8 + j.val := by omega
      have h0le : i.val ≤ 8 := by omega
      have hlt1 : 6 ≤ i.val ∧ i.val < 6 + (3 + j.val) := by omega
      have hlt2 : 6 ≤ i.val ∧ i.val < 6 + 3 := by omega
      simp [hi8, hi6, hjle, h0le, hlt1, hlt2]
    · have h0gt : ¬ (i.val ≤ 8) := by omega
      have hlt9 : ¬ (i.val < 9) := by omega
      by_cases hjle : i.val ≤ 8 + j.val
      · have hlt1 : 6 ≤ i.val ∧ i.val < 6 + (3 + j.val) := by omega
        simp [hi8, hi6, hjle, h0gt, hlt1, hlt9]
        ring
      · have hnot1 : ¬ (6 ≤ i.val ∧ i.val < 6 + (3 + j.val)) := by omega
        simp [hi8, hi6, hjle, h0gt, hnot1, hlt9]

theorem negLinkQ_eq_weight_add_kappa (d : ℕ) (j : Fin (d + 1)) :
    negLinkQ d j = weightEQ d ⟨3 + j.val, by omega⟩ + kappaQ d := by
  ext i
  have hm : ((4 + d : ℤ) : ℚ) ≠ 0 := by positivity
  have hz := congrArg (Int.cast : ℤ → ℚ) (negLinkZ_eq_weight_add_kappa d j i)
  push_cast at hm hz ⊢
  simp only [negLinkQ, weightEQ, kappaQ, Pi.add_apply]
  push_cast
  have heq : (negLink d j i : ℚ) = ((4 + (d : ℚ)) * (negLink d j i : ℚ)) / (4 + (d : ℚ)) := by
    field_simp [hm]
  rw [heq, hz]
  field_simp [hm]

private lemma weight_kappa_Z_d1 :
    (∀ a b : Fin 5, pairE 10 (weightEZ 1 a) (weightEZ 1 b) = if a = b then 5 * 4 else -5) ∧
    pairE 10 (kappaZ 1) (kappaZ 1) = 2 * 5 := by
  refine ⟨by decide +kernel, by decide +kernel⟩

private lemma weight_kappa_Z_d2 :
    (∀ a b : Fin 6, pairE 11 (weightEZ 2 a) (weightEZ 2 b) = if a = b then 6 * 5 else -6) ∧
    pairE 11 (kappaZ 2) (kappaZ 2) = 1 * 6 := by
  refine ⟨by decide +kernel, by decide +kernel⟩

private lemma weight_kappa_Z_d3 :
    (∀ a b : Fin 7, pairE 12 (weightEZ 3 a) (weightEZ 3 b) = if a = b then 7 * 6 else -7) ∧
    pairE 12 (kappaZ 3) (kappaZ 3) = 0 * 7 := by
  refine ⟨by decide +kernel, by decide +kernel⟩

private lemma weight_kappa_Z_d4 :
    (∀ a b : Fin 8, pairE 13 (weightEZ 4 a) (weightEZ 4 b) = if a = b then 8 * 7 else -8) ∧
    pairE 13 (kappaZ 4) (kappaZ 4) = (-1) * 8 := by
  refine ⟨by decide +kernel, by decide +kernel⟩

private lemma weight_kappa_Z_d5 :
    (∀ a b : Fin 9, pairE 14 (weightEZ 5 a) (weightEZ 5 b) = if a = b then 9 * 8 else -9) ∧
    pairE 14 (kappaZ 5) (kappaZ 5) = (-2) * 9 := by
  refine ⟨by decide +kernel, by decide +kernel⟩

private lemma weight_kappa_Z_d6 :
    (∀ a b : Fin 10, pairE 15 (weightEZ 6 a) (weightEZ 6 b) = if a = b then 10 * 9 else -10) ∧
    pairE 15 (kappaZ 6) (kappaZ 6) = (-3) * 10 := by
  refine ⟨by decide +kernel, by decide +kernel⟩

private lemma weight_kappa_Z_d7 :
    (∀ a b : Fin 11, pairE 16 (weightEZ 7 a) (weightEZ 7 b) = if a = b then 11 * 10 else -11) ∧
    pairE 16 (kappaZ 7) (kappaZ 7) = (-4) * 11 := by
  refine ⟨by decide +kernel, by decide +kernel⟩

private lemma pairEQ_weight_of_Z (d : ℕ)
    (hw : ∀ a b : Fin (4 + d), pairE (9 + d) (weightEZ d a) (weightEZ d b) =
      if a = b then (4 + (d : ℤ)) * (3 + (d : ℤ)) else -(4 + (d : ℤ)))
    (hk : pairE (9 + d) (kappaZ d) (kappaZ d) = (3 - (d : ℤ)) * (4 + (d : ℤ))) :
    (∀ a b : Fin (4 + d), pairEQ (9 + d) (weightEQ d a) (weightEQ d b) =
      (if a = b then (1 : ℚ) else 0) - 1 / ((4 + (d : ℤ)) : ℚ)) ∧
    pairEQ (9 + d) (kappaQ d) (kappaQ d) = (3 - (d : ℚ)) / (4 + (d : ℚ)) := by
  have hmZ : (4 + (d : ℤ)) ≠ 0 := by positivity
  have hmQ : ((4 + (d : ℤ)) : ℚ) ≠ 0 := by positivity
  refine ⟨?_, ?_⟩
  · intro a b
    rw [pairEQ_scale (9 + d) (4 + d) hmZ (weightEZ d a) (weightEZ d b) (weightEQ d a)
      (weightEQ d b) (fun _ => rfl) (fun _ => rfl), hw a b]
    by_cases hab : a = b
    · subst hab; simp only [↓reduceIte]; push_cast; field_simp [hmQ]; ring
    · simp only [hab, ↓reduceIte]; push_cast; field_simp [hmQ]; ring
  · rw [pairEQ_scale (9 + d) (4 + d) hmZ (kappaZ d) (kappaZ d) (kappaQ d) (kappaQ d)
      (fun _ => rfl) (fun _ => rfl), hk]
    push_cast
    field_simp [hmQ]

/-- **Chain weights `(7..n)` and links for all `n = 10..16` (`d = 1..7`)**:
    `weightEQ d` has Gram `δ_{ab} - 1 / (4 + d)`, `negLinkQ d j = weightEQ d (3 + j) + kappaQ d`,
    and `pairEQ (9 + d) (kappaQ d) (kappaQ d) = (3 - d) / (4 + d) = (12 - n) / (n - 5)`
    (null uniquely at `n = 12`). -/
theorem chain_weights_and_kappa_all :
    ∀ d ∈ ([1, 2, 3, 4, 5, 6, 7] : List ℕ),
      (∀ a b : Fin (4 + d), pairEQ (9 + d) (weightEQ d a) (weightEQ d b) =
        (if a = b then (1 : ℚ) else 0) - 1 / ((4 + (d : ℤ)) : ℚ)) ∧
      (∀ j : Fin (d + 1), negLinkQ d j = weightEQ d ⟨3 + j.val, by omega⟩ + kappaQ d) ∧
      (pairEQ (9 + d) (kappaQ d) (kappaQ d) = (3 - (d : ℚ)) / (4 + (d : ℚ))) ∧
      (pairEQ (9 + d) (kappaQ d) (kappaQ d) = 0 ↔ d = 3) := by
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h := pairEQ_weight_of_Z 1 weight_kappa_Z_d1.1 weight_kappa_Z_d1.2
    exact ⟨h.1, negLinkQ_eq_weight_add_kappa 1, h.2, by rw [h.2]; norm_num⟩
  · have h := pairEQ_weight_of_Z 2 weight_kappa_Z_d2.1 weight_kappa_Z_d2.2
    exact ⟨h.1, negLinkQ_eq_weight_add_kappa 2, h.2, by rw [h.2]; norm_num⟩
  · have h := pairEQ_weight_of_Z 3 weight_kappa_Z_d3.1 weight_kappa_Z_d3.2
    exact ⟨h.1, negLinkQ_eq_weight_add_kappa 3, h.2, by rw [h.2]; norm_num⟩
  · have h := pairEQ_weight_of_Z 4 weight_kappa_Z_d4.1 weight_kappa_Z_d4.2
    exact ⟨h.1, negLinkQ_eq_weight_add_kappa 4, h.2, by rw [h.2]; norm_num⟩
  · have h := pairEQ_weight_of_Z 5 weight_kappa_Z_d5.1 weight_kappa_Z_d5.2
    exact ⟨h.1, negLinkQ_eq_weight_add_kappa 5, h.2, by rw [h.2]; norm_num⟩
  · have h := pairEQ_weight_of_Z 6 weight_kappa_Z_d6.1 weight_kappa_Z_d6.2
    exact ⟨h.1, negLinkQ_eq_weight_add_kappa 6, h.2, by rw [h.2]; norm_num⟩
  · have h := pairEQ_weight_of_Z 7 weight_kappa_Z_d7.1 weight_kappa_Z_d7.2
    exact ⟨h.1, negLinkQ_eq_weight_add_kappa 7, h.2, by rw [h.2]; norm_num⟩

/-- **Exact join at `n = 12` (`d = 3`) to `RowOfSeven` (`CRY-867`)**:
    `RowOfSeven.nLinkQ j = negLinkQ 3 j`, `kappaQ 3` is null, and `weightEQ 3 3` is shared by
    generations `0..3` and links `0..3`. -/
theorem row_of_seven_join :
    (∀ j : Fin 4, nLinkQ j = negLinkQ 3 j) ∧
    (pairEQ 12 (kappaQ 3) (kappaQ 3) = 0) ∧
    (∀ a b : Fin 7, Physics.SpaceTime.RowOfSeven.pairQ12B (E a) (E b) =
      if a = b then 1 else 0) := by
  refine ⟨?_, ?_, E_orthonormal⟩
  · intro j
    ext i
    have hidx : Physics.SpaceTime.RowOfSeven.bourbakiToFNL i =
        Physics.SpaceTime.SpaceTimeNullLinks.bourbakiToFNL i := by
      fin_cases i <;> rfl
    simp only [nLinkQ, negLinkQ, negLink, Physics.SpaceTime.RowOfSeven.nLink,
      Physics.SpaceTime.FourCopiesAndFourLinks.cast12, hidx, ← nLink3_eq_reindexed_FNL j i]
  · exact (pairEQ_weight_of_Z 3 weight_kappa_Z_d3.1 weight_kappa_Z_d3.2).2.trans (by norm_num)

end Physics.SpaceTime.FourGenerationsFourLinks
