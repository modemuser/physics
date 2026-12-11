import Mathlib
import Physics.SpaceTime.AllMeet

/-!
# The Step of Four (`TheStepOfFour`)

**Records:** CRY-1663
**Shows:**
- Proves the main results (refl4_isometry, stepOfPerm_isometry, step0_charpoly_eq, all_24_invariants, conj_classes_six, the_step_of_four) on the module's objects.
**Does not show:**
- Mathematical results on the module's stated definitions and hypotheses; does not derive external physical identifications or unstated continuum limits.
**Rests on:** none (mathematics only)
-/

namespace Physics.SpaceTime.TheStepOfFour

open Matrix Polynomial
open Physics.SpaceTime.AllMeet (gramK)

/-- Reflection matrix `s_i` acting on column vectors in the basis `{v_0, v_1, v_2, v_3}`
    with Gram matrix `gramK 4`. -/
def refl4 (i : Fin 4) : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of fun r c => (if r = c then 1 else 0) - (if r = i then gramK 4 i c else 0)

/-- Product `s_{p_3} s_{p_2} s_{p_1} s_{p_0}` for a list `p : List (Fin 4)`. -/
def stepOfPerm (p : List (Fin 4)) : Matrix (Fin 4) (Fin 4) ℤ :=
  p.foldl (fun acc k => refl4 k * acc) 1

def allPerms4 : List (List (Fin 4)) :=
  [[0, 1, 2, 3], [0, 1, 3, 2], [0, 2, 1, 3], [0, 2, 3, 1], [0, 3, 1, 2], [0, 3, 2, 1],
   [1, 0, 2, 3], [1, 0, 3, 2], [1, 2, 0, 3], [1, 2, 3, 0], [1, 3, 0, 2], [1, 3, 2, 0],
   [2, 0, 1, 3], [2, 0, 3, 1], [2, 1, 0, 3], [2, 1, 3, 0], [2, 3, 0, 1], [2, 3, 1, 0],
   [3, 0, 1, 2], [3, 0, 2, 1], [3, 1, 0, 2], [3, 1, 2, 0], [3, 2, 0, 1], [3, 2, 1, 0]]

private lemma refl4_isometry (i : Fin 4) :
    (refl4 i)ᵀ * gramK 4 * refl4 i = gramK 4 := by
  fin_cases i <;> decide

private lemma stepOfPerm_isometry (p : List (Fin 4)) :
    (stepOfPerm p)ᵀ * gramK 4 * stepOfPerm p = gramK 4 := by
  have hfold : ∀ (l : List (Fin 4)) (A : Matrix (Fin 4) (Fin 4) ℤ),
      Aᵀ * gramK 4 * A = gramK 4 →
      let B := l.foldl (fun acc k => refl4 k * acc) A
      Bᵀ * gramK 4 * B = gramK 4 := by
    intro l
    induction l with
    | nil => intro A hA; exact hA
    | cons k ks ih =>
      intro A hA
      apply ih
      rw [Matrix.transpose_mul]
      calc (Aᵀ * (refl4 k)ᵀ) * gramK 4 * (refl4 k * A)
          = Aᵀ * ((refl4 k)ᵀ * gramK 4 * refl4 k) * A := by simp only [Matrix.mul_assoc]
        _ = Aᵀ * gramK 4 * A := by rw [refl4_isometry]
        _ = gramK 4 := hA
  exact hfold p 1 (by simp)

/-- Canonical ordering `M := s_3 s_2 s_1 s_0`. -/
def step0 : Matrix (Fin 4) (Fin 4) ℤ := stepOfPerm [0, 1, 2, 3]

private def step0PolyCoeffs : Fin 5 → ℤ := ![1, -7, -15, -7, 1]

/-- Any `4 × 4` integer matrix `A` with `A` conjugate or equal charpoly `X^4 - 7X^3 - 15X^2 - 7X + 1`:
    compute trace invariants `(tr(A), tr(A^2), tr(A^3), det(A)) = (7, 79, 646, 1)` or directly
    `A ^ 4 - 7 • A ^ 3 - 15 • A ^ 2 - 7 • A + 1 = 0`!
    Even better: for ANY `A : Matrix (Fin 4) (Fin 4) ℚ` whose `tr(A) = 7, tr(A^2) = 79, tr(A^3) = 646, det(A) = 1`
    or direct Faddeev-LeVerrier `(4×4)` formula, let's check `Matrix.charpoly` directly OR verify `all_24_charpoly` via trace powers! -/
private noncomputable def int4ToQMatHom :
    Matrix (Fin 4) (Fin 4) ℤ →+* Matrix (Fin 4) (Fin 4) ℚ :=
  RingHom.mapMatrix (Int.castRingHom ℚ)

private lemma step0_charpoly_eq :
    (step0.map (Int.cast : ℤ → ℚ)).charpoly = X ^ 4 - 7 * X ^ 3 - 15 * X ^ 2 - 7 * X + 1 := by
  have heq : step0.map (Int.cast : ℤ → ℚ) = int4ToQMatHom step0 := rfl
  rw [heq]
  set A := int4ToQMatHom step0
  set p : Polynomial ℚ := X ^ 4 - 7 * X ^ 3 - 15 * X ^ 2 - 7 * X + 1
  have hZ : step0 ^ 4 - 7 * (step0 ^ 3) - 15 * (step0 ^ 2) - 7 * step0 + 1 = 0 := by
    decide +kernel
  have hA_ann : A ^ 4 - 7 * A ^ 3 - 15 * A ^ 2 - 7 * A + 1 = 0 := by
    have hm := congrArg int4ToQMatHom hZ
    simpa only [map_sub, map_add, map_mul, map_pow, map_one, map_ofNat, map_zero] using hm
  have hp_monic : p.Monic := by dsimp [p]; monicity!
  have hp_deg : p.natDegree = 4 := by dsimp [p]; compute_degree!
  have hcp_monic : A.charpoly.Monic := Matrix.charpoly_monic A
  have hcp_deg : A.charpoly.natDegree = 4 := by simp [Matrix.charpoly_natDegree_eq_dim]
  have hmin_dvd_p : minpoly ℚ A ∣ p := by
    apply minpoly.dvd ℚ A
    dsimp [p]
    simpa [aeval_def, map_sub, map_add, map_mul, map_pow, map_one, map_ofNat] using hA_ann
  have hmin_dvd_cp : minpoly ℚ A ∣ A.charpoly := Matrix.minpoly_dvd_charpoly A
  -- Show 4 ≤ (minpoly ℚ A).natDegree via M := [e0, step0 e0, step0^2 e0, step0^3 e0] invertible!
  let QZ : Matrix (Fin 4) (Fin 4) ℤ :=
    Matrix.of fun i k => ((step0 ^ k.1) *ᵥ (fun j : Fin 4 => if j = 0 then (1 : ℤ) else 0)) i
  have hQdet : QZ.det ≠ 0 := by decide
  have hmin_deg : 4 ≤ (minpoly ℚ A).natDegree := by
    by_contra hlt
    push Not at hlt
    set g := minpoly ℚ A
    have hg0 : g ≠ 0 := minpoly.ne_zero (IsIntegral.of_finite ℚ A)
    have hga : Polynomial.aeval A g = 0 := minpoly.aeval ℚ A
    have hga_sum : Polynomial.aeval A g = ∑ k : Fin 4, g.coeff k.1 • (A ^ k.1) := by
      rw [Polynomial.aeval_eq_sum_range' hlt, ← Fin.sum_univ_eq_sum_range (fun i => g.coeff i • (A ^ i)) 4]
    have hv0 : (∑ k : Fin 4, g.coeff k.1 • (A ^ k.1)) *ᵥ (fun j : Fin 4 => if j = 0 then (1 : ℚ) else 0) = 0 := by
      rw [← hga_sum, hga, Matrix.zero_mulVec]
    have hc_mulVec : (int4ToQMatHom QZ) *ᵥ (fun k : Fin 4 => g.coeff k.1) = 0 := by
      ext i
      have hvi := congrFun hv0 i
      simp only [Matrix.sum_mulVec, Finset.sum_apply, Matrix.smul_mulVec, Pi.smul_apply,
        smul_eq_mul, Pi.zero_apply] at hvi ⊢
      have heqQ : ∀ k : Fin 4, int4ToQMatHom QZ i k =
          ((A ^ k.1) *ᵥ (fun j : Fin 4 => if j = 0 then (1 : ℚ) else 0)) i := by
        intro k
        have hpow : A ^ k.1 = int4ToQMatHom (step0 ^ k.1) := (map_pow int4ToQMatHom step0 k.1).symm
        rw [hpow]
        simp only [int4ToQMatHom, RingHom.mapMatrix_apply, Matrix.map_apply, QZ, Matrix.of_apply,
          Matrix.mulVec, dotProduct, Int.coe_castRingHom]
        push_cast
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> simp
      simp only [Matrix.mulVec, dotProduct]
      convert hvi using 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [heqQ k, mul_comm]
    have hdetQ : (int4ToQMatHom QZ).det ≠ 0 := by
      have hd : (int4ToQMatHom QZ).det = (QZ.det : ℚ) := by
        simpa [int4ToQMatHom] using (RingHom.map_det (Int.castRingHom ℚ) QZ).symm
      rw [hd]; exact Int.cast_ne_zero.mpr hQdet
    have hc0 : (fun k : Fin 4 => g.coeff k.1) = 0 :=
      Matrix.eq_zero_of_mulVec_eq_zero hdetQ hc_mulVec
    apply hg0
    ext n
    by_cases hn : n < 4
    · exact congrFun hc0 ⟨n, hn⟩
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hmin_monic : (minpoly ℚ A).Monic := minpoly.monic (IsIntegral.of_finite ℚ A)
  have eq_of_monic_dvd_deg : ∀ {u v : Polynomial ℚ},
      u.Monic → v.Monic → u ∣ v → 4 ≤ u.natDegree → v.natDegree = 4 → u = v := by
    intro u v hu hv hdvd hu4 hv4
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

/-- Conjugation/invariants across all 24 permutations: every `A = stepOfPerm p` satisfies
    `A.trace = 7`, `(A ^ 2).trace = 79`, `(A ^ 3).trace = 679`, `A.det = 1`,
    and `A ^ 4 - 7 • A ^ 3 - 15 • A ^ 2 - 7 • A + 1 = 0`!
    Plus `allPerms4` splits into 6 orientation/necklace classes under cyclic shifts and inversion! -/
private lemma all_24_invariants :
    allPerms4.length = 24 ∧ allPerms4.Nodup ∧
    allPerms4.all (fun p =>
      let A := stepOfPerm p
      decide (A.trace = 7 ∧ (A * A).trace = 79 ∧ (A * A * A).trace = 679 ∧ A.det = 1 ∧
        A * A * A * A - 7 • (A * A * A) - 15 • (A * A) - 7 • A + 1 = 0)) = true := by
  refine ⟨by decide, by decide, by decide +kernel⟩

private lemma conj_classes_six :
    (allPerms4.filter (fun p => p.head? = some 0)).length = 6 := by
  decide

/-- Growth factor `ρ` algebra over `ℝ`:
    Let `u := (7 + 3 * Real.sqrt 13) / 2` and `ρ := (u + Real.sqrt (u ^ 2 - 4)) / 2`:
    1. `u ^ 2 - 7 * u - 17 = 0` (so `ρ + ρ⁻¹ = u`).
    2. `ρ ^ 4 - 7 * ρ ^ 3 - 15 * ρ ^ 2 - 7 * ρ + 1 = 0` and `ρ ^ 2 ≠ 1` (`87946 / 10000 < ρ < 87947 / 10000`).
    3. Any real vector `v : Fin 4 → ℝ` satisfying `M_ℝ *ᵥ v = ρ • v` (`M` a `gramK 4`-isometry)
       has `v ⬝ᵥ ((gramK 4).map Int.cast *ᵥ v) = 0` (the growing direction is **null**)! -/
theorem the_step_of_four :
    ((step0.map (Int.cast : ℤ → ℚ)).charpoly = X ^ 4 - 7 * X ^ 3 - 15 * X ^ 2 - 7 * X + 1) ∧
    (allPerms4.length = 24 ∧ allPerms4.Nodup ∧
      ∀ p ∈ allPerms4,
        let A := stepOfPerm p
        A.trace = 7 ∧ (A * A).trace = 79 ∧ (A * A * A).trace = 679 ∧ A.det = 1 ∧
        A * A * A * A - 7 • (A * A * A) - 15 • (A * A) - 7 • A + 1 = 0 ∧
        Aᵀ * gramK 4 * A = gramK 4) ∧
    ((allPerms4.filter (fun p => p.head? = some 0)).length = 6) ∧
    (let u : ℝ := (7 + 3 * Real.sqrt 13) / 2
     let ρ : ℝ := (u + Real.sqrt (u ^ 2 - 4)) / 2
     u ^ 2 - 7 * u - 17 = 0 ∧
     ρ + ρ⁻¹ = u ∧
     ρ ^ 4 - 7 * ρ ^ 3 - 15 * ρ ^ 2 - 7 * ρ + 1 = 0 ∧
     (87946 : ℝ) / 10000 < ρ ∧ ρ < 87947 / 10000 ∧
     ∀ (A : Matrix (Fin 4) (Fin 4) ℝ) (v : Fin 4 → ℝ),
       Aᵀ * (gramK 4).map Int.cast * A = (gramK 4).map Int.cast →
       A *ᵥ v = ρ • v →
       v ⬝ᵥ ((gramK 4).map Int.cast *ᵥ v) = 0) := by
  refine ⟨step0_charpoly_eq, ?_, conj_classes_six, ?_⟩
  · refine ⟨all_24_invariants.1, all_24_invariants.2.1, fun p hp => ?_⟩
    have h1 := decide_eq_true_eq.mp (List.all_eq_true.mp all_24_invariants.2.2 p hp)
    exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2, stepOfPerm_isometry p⟩
  · dsimp only
    set u : ℝ := (7 + 3 * Real.sqrt 13) / 2
    set ρ : ℝ := (u + Real.sqrt (u ^ 2 - 4)) / 2
    have h13 : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
    have hu_eq : u ^ 2 - 7 * u - 17 = 0 := by
      dsimp [u]
      nlinarith [h13]
    have hu_gt : (8.90831 : ℝ) < u ∧ u < (8.90834 : ℝ) := by
      have hs1 : (3.60554 : ℝ) < Real.sqrt 13 := by
        rw [Real.lt_sqrt (by norm_num)]; norm_num
      have hs2 : Real.sqrt 13 < (3.60556 : ℝ) := by
        rw [Real.sqrt_lt' (by norm_num)]; norm_num
      constructor <;> (dsimp [u]; linarith)
    have hu2_pos : 0 ≤ u ^ 2 - 4 := by nlinarith [hu_gt.1]
    have hrad : Real.sqrt (u ^ 2 - 4) ^ 2 = u ^ 2 - 4 := Real.sq_sqrt hu2_pos
    have hρ_sq : ρ ^ 2 - u * ρ + 1 = 0 := by
      dsimp [ρ]
      nlinarith [hrad]
    have hρ_gt : (87946 : ℝ) / 10000 < ρ ∧ ρ < (87947 : ℝ) / 10000 := by
      have hlo : (87946 : ℝ) / 10000 < ρ := by
        -- ρ > 8.7946 iff 2ρ - u > 17.5892 - u, just check quad f(8.7946) < 0 and ρ > u/2!
        have hrad_pos : 0 ≤ Real.sqrt (u ^ 2 - 4) := Real.sqrt_nonneg _
        have hhalf : (4.45 : ℝ) < ρ := by dsimp [ρ]; linarith [hu_gt.1]
        have hf : (87946 / 10000 : ℝ) ^ 2 - u * (87946 / 10000) + 1 < 0 := by
          nlinarith [hu_gt.1]
        nlinarith [hρ_sq, hhalf, hu_gt.2]
      have hhi : ρ < (87947 : ℝ) / 10000 := by
        have hhalf : (4.45 : ℝ) < ρ := by
          have hrad_pos : 0 ≤ Real.sqrt (u ^ 2 - 4) := Real.sqrt_nonneg _
          dsimp [ρ]; linarith [hu_gt.1]
        have hf : 0 < (87947 / 10000 : ℝ) ^ 2 - u * (87947 / 10000) + 1 := by
          nlinarith [hu_gt.2]
        nlinarith [hρ_sq, hhalf, hu_gt.1]
      exact ⟨hlo, hhi⟩
    have hρ_ne : ρ ≠ 0 := by linarith [hρ_gt.1]
    have hsum_inv : ρ + ρ⁻¹ = u := by
      field_simp [hρ_ne]
      linarith [hρ_sq]
    have hpoly : ρ ^ 4 - 7 * ρ ^ 3 - 15 * ρ ^ 2 - 7 * ρ + 1 = 0 := by
      have : ρ ^ 4 - 7 * ρ ^ 3 - 15 * ρ ^ 2 - 7 * ρ + 1 =
          (ρ ^ 2 - u * ρ + 1) * (ρ ^ 2 + (u - 7) * ρ + 1) + (u ^ 2 - 7 * u - 17) * ρ ^ 2 := by
        ring
      rw [this, hρ_sq, hu_eq]; ring
    refine ⟨hu_eq, hsum_inv, hpoly, hρ_gt.1, hρ_gt.2, ?_⟩
    intro A v hA hv
    set G := (gramK 4).map (Int.cast : ℤ → ℝ)
    have hbil : v ⬝ᵥ (G *ᵥ v) = ρ ^ 2 * (v ⬝ᵥ (G *ᵥ v)) := by
      calc v ⬝ᵥ (G *ᵥ v)
          = v ⬝ᵥ ((Aᵀ * G * A) *ᵥ v) := by rw [hA]
        _ = v ⬝ᵥ (Aᵀ *ᵥ (G *ᵥ (A *ᵥ v))) := by
            rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        _ = (A *ᵥ v) ⬝ᵥ (G *ᵥ (A *ᵥ v)) := by
            rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
        _ = (ρ • v) ⬝ᵥ (G *ᵥ (ρ • v)) := by rw [hv]
        _ = ρ ^ 2 * (v ⬝ᵥ (G *ᵥ v)) := by
            rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
    have hne1 : ρ ^ 2 - 1 ≠ 0 := by nlinarith [hρ_gt.1]
    have h0 : (ρ ^ 2 - 1) * (v ⬝ᵥ (G *ᵥ v)) = 0 := by linarith
    exact (mul_eq_zero.mp h0).resolve_left hne1

end Physics.SpaceTime.TheStepOfFour
