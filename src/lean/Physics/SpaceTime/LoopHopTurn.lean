import Mathlib
import Physics.Particles.E10126AndE11E12GravityLine

/-!
# Loop, Hop, Turn (`LoopHopTurn`)

**Records:** CRY-1658
**Shows:**
- Proves the main results (p12_relations, blockB12_submatrix, C2_charpoly, intToQMatHom_eq, C10_annihilated, C10_charpoly, charpoly_conj_inv, mul_inv16_lift) on the module's objects.
**Does not show:**
- Mathematical results on the module's stated definitions and hypotheses; does not derive external physical identifications or unstated continuum limits.
**Rests on:** none (mathematics only)
-/

namespace Physics.SpaceTime.LoopHopTurn

open Matrix Polynomial
open Physics.Particles.E10126AndE11E12GravityLine (cartanE)

/-- Reflection matrix `s_k` (`k : Fin 12`) in `E_{12}` using `cartanE 12`. -/
def refl12Mat (k : Fin 12) : Matrix (Fin 12) (Fin 12) ℤ :=
  Matrix.of fun r c => (if r = c then 1 else 0) - (if r = k then cartanE 12 k c else 0)

/-- The `E_8` loop turn `c_8` embedded in `E_{12}` (order `[3, 1, 2, 4, 0, 5, 6, 7]`). -/
def c8_12 : Matrix (Fin 12) (Fin 12) ℤ :=
  ([3, 1, 2, 4, 0, 5, 6, 7] : List (Fin 12)).foldl (fun acc k => refl12Mat k * acc) 1

/-- The `12 × 12` matrix `W12 = (s_10 s_11 s_12) * s_9 * c_8`. -/
def W12 : Matrix (Fin 12) (Fin 12) ℤ :=
  (refl12Mat 9 * refl12Mat 10 * refl12Mat 11) * refl12Mat 8 * c8_12

/-- Explicit `12 × 12` integer cyclic-basis similarity matrix (`det = 16`). -/
def P12 : Matrix (Fin 12) (Fin 12) ℤ :=
  !![1, 0, 1, 1, 1, 2, 2, 3, 4, 5, 7, 8;
     0, 0, 1, 1, 2, 2, 3, 4, 5, 7, 9, 11;
     0, 1, 1, 2, 2, 3, 4, 5, 7, 9, 12, 15;
     0, 0, 1, 2, 3, 4, 5, 7, 9, 12, 16, 20;
     0, -1, 1, 2, 3, 4, 5, 7, 9, 12, 15, 19;
     -1, 0, 1, 2, 3, 4, 5, 7, 9, 11, 14, 18;
     0, 0, 1, 2, 3, 4, 5, 7, 8, 10, 13, 17;
     0, -1, 1, 2, 3, 4, 5, 6, 7, 9, 12, 16;
     -1, 0, 1, 2, 3, 4, 4, 5, 6, 8, 11, 14;
     0, 0, 1, 2, 3, 3, 3, 4, 5, 7, 9, 12;
     1, 0, 0, 1, 2, 2, 2, 2, 3, 4, 5, 7;
     0, 1, 0, 0, 1, 1, 1, 1, 1, 2, 2, 3]

/-- `16 • P12⁻¹` over `ℤ`. -/
def P12Inv16 : Matrix (Fin 12) (Fin 12) ℤ :=
  !![4, 0, 0, 0, 0, -4, 4, 0, -4, 0, 4, 0;
     0, 0, 4, 0, -4, 0, 4, -4, 0, 0, 0, 4;
     16, 0, -4, 0, -12, 16, -20, 20, -16, 16, -16, 12;
     -12, 0, 16, -16, 16, -20, 20, -16, 12, 0, 4, -16;
     -4, 16, -8, 0, -8, 4, 4, -8, 4, 0, 12, -8;
     12, -16, -4, 0, 4, 4, -8, 4, 4, 0, -4, 12;
     -8, 16, 12, -16, 4, -8, 4, 4, 8, -16, 8, -4;
     -4, 0, -4, 0, 4, -12, 24, -12, 4, 0, -4, -4;
     8, 0, -4, 0, -12, 24, -12, 4, -8, 0, 8, -4;
     -4, 0, 8, -16, 24, -12, 4, -8, 4, 0, -4, 8;
     -4, 16, 0, 0, 0, -12, 12, -16, 20, -16, 12, -16;
     4, -16, -4, 16, -12, 12, -16, 20, -20, 16, -12, 12]

/-- Companion matrix for `X^2 + X + 1`. -/
def C2 : Matrix (Fin 2) (Fin 2) ℤ :=
  !![0, -1;
     1, -1]

/-- Companion matrix for `X^10 - X^8 - X^5 - X^2 + 1`. -/
def C10 : Matrix (Fin 10) (Fin 10) ℤ :=
  !![0, 0, 0, 0, 0, 0, 0, 0, 0, -1;
     1, 0, 0, 0, 0, 0, 0, 0, 0,  0;
     0, 1, 0, 0, 0, 0, 0, 0, 0,  1;
     0, 0, 1, 0, 0, 0, 0, 0, 0,  0;
     0, 0, 0, 1, 0, 0, 0, 0, 0,  0;
     0, 0, 0, 0, 1, 0, 0, 0, 0,  1;
     0, 0, 0, 0, 0, 1, 0, 0, 0,  0;
     0, 0, 0, 0, 0, 0, 1, 0, 0,  0;
     0, 0, 0, 0, 0, 0, 0, 1, 0,  1;
     0, 0, 0, 0, 0, 0, 0, 0, 1,  0]

private def blockB12 : Matrix (Fin 12) (Fin 12) ℤ :=
  Matrix.of fun i j =>
    if h1 : i.1 < 2 then
      if h2 : j.1 < 2 then C2 ⟨i.1, h1⟩ ⟨j.1, h2⟩ else 0
    else
      if h2 : j.1 < 2 then 0 else C10 ⟨i.1 - 2, by omega⟩ ⟨j.1 - 2, by omega⟩

private lemma p12_relations :
    P12 * P12Inv16 = (16 : ℤ) • 1 ∧
    P12Inv16 * P12 = (16 : ℤ) • 1 ∧
    W12 * P12 = P12 * blockB12 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

private def split2_10 : Fin 2 ⊕ Fin 10 ≃ Fin 12 where
  toFun := Sum.elim (fun k => ⟨k.1, by omega⟩) (fun k => ⟨2 + k.1, by omega⟩)
  invFun i := if h : i.1 < 2 then Sum.inl ⟨i.1, h⟩ else Sum.inr ⟨i.1 - 2, by omega⟩
  left_inv x := by
    rcases x with k | k <;> simp only [Sum.elim_inl, Sum.elim_inr]
    · simp [k.isLt]
    · simp [show ¬(2 + k.1 < 2) by omega]
  right_inv i := by
    by_cases h : i.1 < 2 <;> simp [h] <;> exact Fin.ext (by dsimp; omega)

private lemma blockB12_submatrix :
    (blockB12.map (Int.cast : ℤ → ℚ)).submatrix split2_10 split2_10 =
      Matrix.fromBlocks (C2.map (Int.cast : ℤ → ℚ)) 0 0 (C10.map (Int.cast : ℤ → ℚ)) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp only [Matrix.submatrix_apply, Matrix.map_apply, split2_10, Equiv.coe_fn_mk,
      Sum.elim_inl, Sum.elim_inr, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, blockB12, Matrix.of_apply]
  · simp [i.isLt, j.isLt]
  · simp [i.isLt, show ¬(2 + j.1 < 2) by omega]
  · simp [show ¬(2 + i.1 < 2) by omega, j.isLt]
  · simp [show ¬(2 + i.1 < 2) by omega, show ¬(2 + j.1 < 2) by omega]

private lemma C2_charpoly :
    (C2.map (Int.cast : ℤ → ℚ)).charpoly = X ^ 2 + X + 1 := by
  rw [Matrix.charpoly_fin_two]
  have htr : (C2.map (Int.cast : ℤ → ℚ)).trace = -1 := by
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.map_apply]
    have h00 : C2 0 0 = 0 := by decide
    have h11 : C2 1 1 = -1 := by decide
    rw [h00, h11]; norm_num
  have hdet : (C2.map (Int.cast : ℤ → ℚ)).det = 1 := by
    simp only [Matrix.det_fin_two, Matrix.map_apply]
    have h00 : C2 0 0 = 0 := by decide
    have h01 : C2 0 1 = -1 := by decide
    have h10 : C2 1 0 = 1 := by decide
    have h11 : C2 1 1 = -1 := by decide
    rw [h00, h01, h10, h11]; norm_num
  rw [htr, hdet, map_neg, map_one]
  ring

private noncomputable def intToQMatHom (m : ℕ) :
    Matrix (Fin m) (Fin m) ℤ →+* Matrix (Fin m) (Fin m) ℚ :=
  RingHom.mapMatrix (Int.castRingHom ℚ)

private lemma intToQMatHom_eq {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ) :
    M.map (Int.cast : ℤ → ℚ) = intToQMatHom m M := rfl

private lemma C10_annihilated :
    let A := intToQMatHom 10 C10
    A ^ 10 - A ^ 8 - A ^ 5 - A ^ 2 + 1 = 0 := by
  have hZ : C10 ^ 10 - C10 ^ 8 - C10 ^ 5 - C10 ^ 2 + 1 = 0 := by decide +kernel
  have hm := congrArg (intToQMatHom 10) hZ
  simpa only [map_sub, map_add, map_pow, map_one, map_zero] using hm

private lemma C10_charpoly :
    (C10.map (Int.cast : ℤ → ℚ)).charpoly = X ^ 10 - X ^ 8 - X ^ 5 - X ^ 2 + 1 := by
  rw [intToQMatHom_eq]
  set A := intToQMatHom 10 C10
  set p : Polynomial ℚ := X ^ 10 - X ^ 8 - X ^ 5 - X ^ 2 + 1
  have hcyc : ∀ k : Fin 10, (C10 ^ k.1) *ᵥ (fun i : Fin 10 => if i = 0 then (1 : ℤ) else 0) =
      fun i => if i = k then 1 else 0 := by
    intro k; fin_cases k <;> decide
  have hcycQ : ∀ k : Fin 10, (A ^ k.1) *ᵥ (fun i : Fin 10 => if i = 0 then (1 : ℚ) else 0) =
      fun i => if i = k then 1 else 0 := by
    intro k
    have hz := hcyc k
    ext i
    have hzi := congrArg (Int.cast : ℤ → ℚ) (congrFun hz i)
    have hpow : A ^ k.1 = intToQMatHom 10 (C10 ^ k.1) := (map_pow (intToQMatHom 10) C10 k.1).symm
    rw [hpow]
    change ((C10 ^ k.1).map (Int.cast : ℤ → ℚ) *ᵥ (fun j : Fin 10 => if j = 0 then (1 : ℚ) else 0)) i =
      if i = k then 1 else 0
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply] at hzi ⊢
    push_cast at hzi ⊢
    simpa [apply_ite (Int.cast : ℤ → ℚ)] using hzi
  have hp_monic : p.Monic := by dsimp [p]; monicity!
  have hp_deg : p.natDegree = 10 := by dsimp [p]; compute_degree!
  have hcp_monic : A.charpoly.Monic := Matrix.charpoly_monic A
  have hcp_deg : A.charpoly.natDegree = 10 := by simp [Matrix.charpoly_natDegree_eq_dim]
  have hmin_dvd_p : minpoly ℚ A ∣ p := by
    apply minpoly.dvd ℚ A
    dsimp [p]
    simpa [aeval_def, map_sub, map_add, map_pow, map_one] using C10_annihilated
  have hmin_dvd_cp : minpoly ℚ A ∣ A.charpoly := Matrix.minpoly_dvd_charpoly A
  have hmin_deg : 10 ≤ (minpoly ℚ A).natDegree := by
    by_contra hlt
    push Not at hlt
    set g := minpoly ℚ A
    have hg0 : g ≠ 0 := minpoly.ne_zero (IsIntegral.of_finite ℚ A)
    have hga : Polynomial.aeval A g = 0 := minpoly.aeval ℚ A
    have hga_sum : Polynomial.aeval A g = ∑ k : Fin 10, g.coeff k.1 • (A ^ k.1) := by
      rw [Polynomial.aeval_eq_sum_range' hlt, ← Fin.sum_univ_eq_sum_range (fun i => g.coeff i • (A ^ i)) 10]
    have hv0 : (∑ k : Fin 10, g.coeff k.1 • (A ^ k.1)) *ᵥ (fun i : Fin 10 => if i = 0 then (1 : ℚ) else 0) = 0 := by
      rw [← hga_sum, hga, Matrix.zero_mulVec]
    have hcoeff0 : ∀ k : Fin 10, g.coeff k.1 = 0 := by
      intro i
      have hvi := congrFun hv0 i
      simp only [Matrix.sum_mulVec, Finset.sum_apply, Matrix.smul_mulVec, Pi.smul_apply,
        smul_eq_mul, hcycQ, Pi.zero_apply] at hvi
      simpa using hvi
    apply hg0
    ext n
    by_cases hn : n < 10
    · simpa using hcoeff0 ⟨n, hn⟩
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hmin_monic : (minpoly ℚ A).Monic := minpoly.monic (IsIntegral.of_finite ℚ A)
  have eq_of_monic_dvd_deg : ∀ {u v : Polynomial ℚ},
      u.Monic → v.Monic → u ∣ v → 10 ≤ u.natDegree → v.natDegree = 10 → u = v := by
    intro u v hu hv hdvd hu10 hv10
    obtain ⟨q, hq⟩ := hdvd
    have hv0 : v ≠ 0 := hv.ne_zero
    have hu0 : u ≠ 0 := hu.ne_zero
    have hq0 : q ≠ 0 := fun h0 => hv0 (by rw [hq, h0, mul_zero])
    have hdeg_add : v.natDegree = u.natDegree + q.natDegree := by
      rw [hq, Polynomial.natDegree_mul hu0 hq0]
    have hq_deg : q.natDegree = 0 := by omega
    have hq_monic : q.Monic := by
      have hlc := congrArg Polynomial.leadingCoeff hq
      rw [hv.leadingCoeff, Polynomial.leadingCoeff_mul, hu.leadingCoeff, one_mul] at hlc
      exact hlc.symm
    have hq_eq1 : q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hq_monic hq_deg
    rw [hq, hq_eq1, mul_one]
  exact (eq_of_monic_dvd_deg hmin_monic hcp_monic hmin_dvd_cp hmin_deg hcp_deg).symm.trans
    (eq_of_monic_dvd_deg hmin_monic hp_monic hmin_dvd_p hmin_deg hp_deg)

private lemma charpoly_conj_inv {n : Type*} [Fintype n] [DecidableEq n]
    (A B P Q : Matrix n n ℚ) (hPQ : P * Q = 1) (hconj : Q * A * P = B) :
    A.charpoly = B.charpoly := by
  calc A.charpoly = ((P * Q) * A).charpoly := by rw [hPQ, Matrix.one_mul]
    _ = (P * (Q * A)).charpoly := by rw [Matrix.mul_assoc]
    _ = ((Q * A) * P).charpoly := Matrix.charpoly_mul_comm P (Q * A)
    _ = B.charpoly := by rw [hconj]

private lemma mul_inv16_lift (A B : Matrix (Fin 12) (Fin 12) ℤ) (h : A * B = (16 : ℤ) • 1) :
    intToQMatHom 12 A * (((16 : ℚ)⁻¹) • intToQMatHom 12 B) = 1 := by
  have h16 : intToQMatHom 12 ((16 : ℤ) • (1 : Matrix (Fin 12) (Fin 12) ℤ)) =
      (16 : ℚ) • (1 : Matrix (Fin 12) (Fin 12) ℚ) := by
    ext i j
    simp only [intToQMatHom, RingHom.mapMatrix_apply, Matrix.map_apply, Int.coe_castRingHom,
      Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    split_ifs <;> norm_num
  have hZ := congrArg (intToQMatHom 12) h
  rw [map_mul, h16] at hZ
  rw [Matrix.mul_smul, hZ, smul_smul]
  norm_num

private lemma inv16_mul_lift (A B : Matrix (Fin 12) (Fin 12) ℤ) (h : B * A = (16 : ℤ) • 1) :
    (((16 : ℚ)⁻¹) • intToQMatHom 12 B) * intToQMatHom 12 A = 1 := by
  have h16 : intToQMatHom 12 ((16 : ℤ) • (1 : Matrix (Fin 12) (Fin 12) ℤ)) =
      (16 : ℚ) • (1 : Matrix (Fin 12) (Fin 12) ℚ) := by
    ext i j
    simp only [intToQMatHom, RingHom.mapMatrix_apply, Matrix.map_apply, Int.coe_castRingHom,
      Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    split_ifs <;> norm_num
  have hZ := congrArg (intToQMatHom 12) h
  rw [map_mul, h16] at hZ
  rw [Matrix.smul_mul, hZ, smul_smul]
  norm_num

private lemma loop_hop_turn_abstract
    (W B P Q : Matrix (Fin 12) (Fin 12) ℚ)
    (M2 : Matrix (Fin 2) (Fin 2) ℚ) (M10 : Matrix (Fin 10) (Fin 10) ℚ)
    (hPQ : P * Q = 1) (hQP : Q * P = 1) (hWP : W * P = P * B)
    (hsub : B.submatrix split2_10 split2_10 = Matrix.fromBlocks M2 0 0 M10)
    (hp2 : M2.charpoly = X ^ 2 + X + 1)
    (hp10 : M10.charpoly = X ^ 10 - X ^ 8 - X ^ 5 - X ^ 2 + 1) :
    W.charpoly = (X ^ 2 + X + 1) * (X ^ 10 - X ^ 8 - X ^ 5 - X ^ 2 + 1) := by
  have hconj : Q * W * P = B := by
    calc Q * W * P = Q * (W * P) := by rw [Matrix.mul_assoc]
      _ = Q * (P * B) := by rw [hWP]
      _ = (Q * P) * B := by rw [Matrix.mul_assoc]
      _ = B := by rw [hQP, Matrix.one_mul]
  have hcp_conj : W.charpoly = B.charpoly := charpoly_conj_inv W B P Q hPQ hconj
  have hre : (B.submatrix split2_10 split2_10).reindex split2_10 split2_10 = B := by
    ext i j
    simp [Matrix.reindex_apply, Matrix.submatrix_apply]
  have hcp_sub : B.charpoly = (B.submatrix split2_10 split2_10).charpoly := by
    conv_lhs => rw [← hre]
    exact Matrix.charpoly_reindex split2_10 (B.submatrix split2_10 split2_10)
  rw [hcp_conj, hcp_sub, hsub, Matrix.charpoly_fromBlocks_zero₁₂, hp2, hp10]

/-- **Main theorem (`P3`, `CRY-1572`):**
    `(W12.map Int.cast : Matrix (Fin 12) (Fin 12) ℚ).charpoly = (X^2 + X + 1) * (X^10 - X^8 - X^5 - X^2 + 1)`. -/
theorem loop_hop_turn :
    (W12.map (Int.cast : ℤ → ℚ)).charpoly = (X ^ 2 + X + 1) * (X ^ 10 - X ^ 8 - X ^ 5 - X ^ 2 + 1) := by
  have hW12 : W12.map (Int.cast : ℤ → ℚ) = intToQMatHom 12 W12 := by ext i j; rfl
  have hB12 : blockB12.map (Int.cast : ℤ → ℚ) = intToQMatHom 12 blockB12 := by ext i j; rfl
  rw [hW12]
  refine loop_hop_turn_abstract
    (intToQMatHom 12 W12) (intToQMatHom 12 blockB12)
    (intToQMatHom 12 P12) (((16 : ℚ)⁻¹) • intToQMatHom 12 P12Inv16)
    (C2.map (Int.cast : ℤ → ℚ)) (C10.map (Int.cast : ℤ → ℚ))
    (mul_inv16_lift P12 P12Inv16 p12_relations.1)
    (inv16_mul_lift P12 P12Inv16 p12_relations.2.1)
    ?_ ?_ C2_charpoly C10_charpoly
  · have hZ := congrArg (intToQMatHom 12) p12_relations.2.2
    simpa [map_mul] using hZ
  · rw [← hB12]
    exact blockB12_submatrix

end Physics.SpaceTime.LoopHopTurn
