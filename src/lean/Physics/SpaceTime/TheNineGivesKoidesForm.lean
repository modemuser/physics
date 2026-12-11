import Mathlib
import Physics.E8.Basic

/-!
# TheNineGivesKoidesForm

**Records:** CRY-1214
**Shows:**
- Proves the main results (cos_two_pi_div_three, sin_two_pi_div_three, cos_four_pi_div_three, sin_four_pi_div_three, sum_cos_three, sum_cos_sq_three, koide_sum, koide_sq_sum) on the module's objects.
**Does not show:**
- Mathematical results on the module's stated definitions and hypotheses; does not derive external physical identifications or unstated continuum limits.
**Rests on:** none (mathematics only)
-/

namespace Physics.SpaceTime.TheNineGivesKoidesForm

open Real Complex

noncomputable def koideVal (c' : ℝ) (k : Fin 3) : ℝ :=
  1 + Real.sqrt 2 * Real.cos (2 * Real.pi * (k : ℝ) / 3 + c')

private lemma cos_two_pi_div_three : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
  have h : (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 := by ring
  rw [h, Real.cos_pi_sub, Real.cos_pi_div_three]

private lemma sin_two_pi_div_three : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
  have h : (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 := by ring
  rw [h, Real.sin_pi_sub, Real.sin_pi_div_three]

private lemma cos_four_pi_div_three : Real.cos (4 * Real.pi / 3) = -(1 / 2 : ℝ) := by
  have h : (4 * Real.pi / 3 : ℝ) = 2 * Real.pi - 2 * Real.pi / 3 := by ring
  rw [h, Real.cos_two_pi_sub, cos_two_pi_div_three]

private lemma sin_four_pi_div_three : Real.sin (4 * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
  have h : (4 * Real.pi / 3 : ℝ) = 2 * Real.pi - 2 * Real.pi / 3 := by ring
  rw [h, Real.sin_two_pi_sub, sin_two_pi_div_three]

lemma sum_cos_three (c' : ℝ) :
    ∑ k : Fin 3, Real.cos (2 * Real.pi * (k : ℝ) / 3 + c') = 0 := by
  rw [Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  rw [show (2 * Real.pi * 0 / 3 + c' : ℝ) = c' by ring,
      show (2 * Real.pi * 1 / 3 + c' : ℝ) = 2 * Real.pi / 3 + c' by ring,
      show (2 * Real.pi * 2 / 3 + c' : ℝ) = 4 * Real.pi / 3 + c' by ring]
  rw [Real.cos_add (2 * Real.pi / 3) c', Real.cos_add (4 * Real.pi / 3) c',
      cos_two_pi_div_three, sin_two_pi_div_three,
      cos_four_pi_div_three, sin_four_pi_div_three]
  ring

lemma sum_cos_sq_three (c' : ℝ) :
    ∑ k : Fin 3, (Real.cos (2 * Real.pi * (k : ℝ) / 3 + c')) ^ 2 = 3 / 2 := by
  rw [Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  rw [show (2 * Real.pi * 0 / 3 + c' : ℝ) = c' by ring,
      show (2 * Real.pi * 1 / 3 + c' : ℝ) = 2 * Real.pi / 3 + c' by ring,
      show (2 * Real.pi * 2 / 3 + c' : ℝ) = 4 * Real.pi / 3 + c' by ring]
  rw [Real.cos_add (2 * Real.pi / 3) c', Real.cos_add (4 * Real.pi / 3) c',
      cos_two_pi_div_three, sin_two_pi_div_three,
      cos_four_pi_div_three, sin_four_pi_div_three]
  have hsc := Real.cos_sq_add_sin_sq c'
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  calc (Real.cos c') ^ 2
        + (-(1 / 2) * Real.cos c' - Real.sqrt 3 / 2 * Real.sin c') ^ 2
        + (-(1 / 2) * Real.cos c' - -(Real.sqrt 3 / 2) * Real.sin c') ^ 2
      = (3 / 2) * (Real.cos c') ^ 2 + (Real.sqrt 3 ^ 2 / 2) * (Real.sin c') ^ 2 := by ring
    _ = (3 / 2) * ((Real.cos c') ^ 2 + (Real.sin c') ^ 2) := by rw [h3]; ring
    _ = 3 / 2 := by rw [hsc]; ring

theorem koide_sum (c' : ℝ) :
    ∑ k : Fin 3, koideVal c' k = 3 := by
  simp only [koideVal, Finset.sum_add_distrib, ← Finset.mul_sum, sum_cos_three]
  norm_num

theorem koide_sq_sum (c' : ℝ) :
    ∑ k : Fin 3, (koideVal c' k) ^ 2 = 6 := by
  have hexp : ∀ k : Fin 3, (koideVal c' k) ^ 2 =
      1 + 2 * Real.sqrt 2 * Real.cos (2 * Real.pi * (k : ℝ) / 3 + c') +
        2 * (Real.cos (2 * Real.pi * (k : ℝ) / 3 + c')) ^ 2 := by
    intro k
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    calc (koideVal c' k) ^ 2
        = (1 + Real.sqrt 2 * Real.cos (2 * Real.pi * (k : ℝ) / 3 + c')) ^ 2 := rfl
      _ = 1 + 2 * Real.sqrt 2 * Real.cos (2 * Real.pi * (k : ℝ) / 3 + c') +
            Real.sqrt 2 ^ 2 * (Real.cos (2 * Real.pi * (k : ℝ) / 3 + c')) ^ 2 := by ring
      _ = _ := by rw [h2]
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, sum_cos_three, sum_cos_sq_three]
  norm_num

theorem koide_Q_eq_two_thirds (c' : ℝ) :
    (∑ k : Fin 3, (koideVal c' k) ^ 2) / (∑ k : Fin 3, koideVal c' k) ^ 2 = 2 / 3 := by
  rw [koide_sq_sum, koide_sum]
  norm_num

/-! ## 9-ring spectrum and 3-step coset Koide identity -/

noncomputable def nineRingEig (φ : ℝ) (n : Fin 9) : ℝ :=
  2 * Real.cos (2 * Real.pi * (n : ℝ) / 9 + φ)

lemma nineRingEig_coset_eq (φ : ℝ) (j k : Fin 3) :
    1 + nineRingEig φ ⟨j.1 + 3 * k.1, by omega⟩ / Real.sqrt 2 =
      koideVal (2 * Real.pi * (j : ℝ) / 9 + φ) k := by
  dsimp only [nineRingEig, koideVal]
  have hang : (2 * Real.pi * ((j.1 + 3 * k.1 : ℕ) : ℝ) / 9 + φ) =
      2 * Real.pi * (k : ℝ) / 3 + (2 * Real.pi * (j : ℝ) / 9 + φ) := by
    push_cast; ring
  have hsqrt2 : (2 : ℝ) / Real.sqrt 2 = Real.sqrt 2 := by
    rw [div_eq_iff (by positivity)]
    exact (Real.mul_self_sqrt (by norm_num)).symm
  rw [hang]
  calc 1 + 2 * Real.cos (2 * Real.pi * ↑↑k / 3 + (2 * Real.pi * ↑↑j / 9 + φ)) / Real.sqrt 2
      = 1 + (2 / Real.sqrt 2) * Real.cos (2 * Real.pi * ↑↑k / 3 + (2 * Real.pi * ↑↑j / 9 + φ)) := by ring
    _ = 1 + Real.sqrt 2 * Real.cos (2 * Real.pi * ↑↑k / 3 + (2 * Real.pi * ↑↑j / 9 + φ)) := by rw [hsqrt2]

theorem nine_ring_coset_koide (φ : ℝ) (j : Fin 3) :
    let σ := fun k : Fin 3 => 1 + nineRingEig φ ⟨j.1 + 3 * k.1, by omega⟩ / Real.sqrt 2
    ∑ k : Fin 3, σ k = 3 ∧
    ∑ k : Fin 3, (σ k) ^ 2 = 6 ∧
    (∑ k : Fin 3, (σ k) ^ 2) / (∑ k : Fin 3, σ k) ^ 2 = 2 / 3 := by
  have hσ : (fun k : Fin 3 => 1 + nineRingEig φ ⟨j.1 + 3 * k.1, by omega⟩ / Real.sqrt 2) =
      koideVal (2 * Real.pi * (j : ℝ) / 9 + φ) := by
    funext k; exact nineRingEig_coset_eq φ j k
  rw [hσ]
  exact ⟨koide_sum _, koide_sq_sum _, koide_Q_eq_two_thirds _⟩

/-! ## Exact 9-ring block Schur complement on anchors {0, 3, 6} -> effective phase 3φ -/

noncomputable def ring9M (E z : ℂ) : Matrix (Fin 9) (Fin 9) ℂ :=
  Matrix.of fun i j =>
    if i = j then E
    else if (i.1 + 1) % 9 = j.1 then -z
    else if (j.1 + 1) % 9 = i.1 then -(star z)
    else 0

-- Anchor indices {0, 3, 6} and interior indices {1, 2, 4, 5, 7, 8}
private def anchorIdx : Fin 3 → Fin 9
  | 0 => 0
  | 1 => 3
  | 2 => 6

private def interIdx : Fin 6 → Fin 9
  | 0 => 1
  | 1 => 2
  | 2 => 4
  | 3 => 5
  | 4 => 7
  | 5 => 8

noncomputable def ring9_B_se (E z : ℂ) : Matrix (Fin 3) (Fin 6) ℂ :=
  Matrix.of fun a b => ring9M E z (anchorIdx a) (interIdx b)

noncomputable def ring9_C_es (E z : ℂ) : Matrix (Fin 6) (Fin 3) ℂ :=
  Matrix.of fun a b => ring9M E z (interIdx a) (anchorIdx b)

noncomputable def ring9_D_ee (E z : ℂ) : Matrix (Fin 6) (Fin 6) ℂ :=
  Matrix.of fun a b => ring9M E z (interIdx a) (interIdx b)

noncomputable def ring9_M_ss (E z : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun a b => ring9M E z (anchorIdx a) (anchorIdx b)

noncomputable def ring9_Dinv (E z : ℂ) : Matrix (Fin 6) (Fin 6) ℂ :=
  let d := E ^ 2 - 1
  Matrix.of fun a b =>
    if a.1 / 2 = b.1 / 2 then
      (if a = b then E / d
       else if a.1 % 2 = 0 then z / d
       else (star z) / d)
    else 0

theorem ring9_D_ee_mul_Dinv (E z : ℂ) (hz : z * star z = 1) (hd : E ^ 2 - 1 ≠ 0) :
    ring9_D_ee E z * ring9_Dinv E z = 1 := by
  have hz0 : z ≠ 0 := left_ne_zero_of_mul_eq_one hz
  have hstar : starRingEnd ℂ z = z⁻¹ := eq_inv_of_mul_eq_one_right hz
  ext a b
  fin_cases a <;> fin_cases b <;>
  · simp [Matrix.mul_apply, ring9_D_ee, ring9_Dinv, ring9M, interIdx, Fin.sum_univ_six, hstar]
    try (field_simp [hd, hz0]; try ring)

noncomputable def ring9_Meff (E z : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  let d := E ^ 2 - 1
  Matrix.of fun a b =>
    if a = b then E - 2 * E / d
    else if (a.1 + 1) % 3 = b.1 then -(z ^ 3) / d
    else -((star z) ^ 3) / d

theorem ring9_schur_complement_eq (E z : ℂ) (hz : z * star z = 1) (hd : E ^ 2 - 1 ≠ 0) :
    ring9_M_ss E z - ring9_B_se E z * ring9_Dinv E z * ring9_C_es E z = ring9_Meff E z := by
  have hz0 : z ≠ 0 := left_ne_zero_of_mul_eq_one hz
  have hstar : starRingEnd ℂ z = z⁻¹ := eq_inv_of_mul_eq_one_right hz
  ext a b
  fin_cases a <;> fin_cases b <;>
  · simp [Matrix.mul_apply, ring9_M_ss, ring9_B_se, ring9_Dinv, ring9_C_es, ring9_Meff,
      ring9M, anchorIdx, interIdx, Fin.sum_univ_six, hstar]
    field_simp [hd, hz0]
    try ring

theorem ring9_schur_unit_phase (E φ : ℝ) :
    ring9_Meff (E : ℂ) (Complex.exp (Complex.I * φ)) 0 1 =
      -(Complex.exp (Complex.I * (3 * φ))) / ((E : ℂ) ^ 2 - 1) := by
  have hexp : Complex.exp (Complex.I * φ) ^ 3 = Complex.exp (Complex.I * (3 * φ)) := by
    rw [← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  simp [ring9_Meff, hexp]

#print axioms koide_sum
#print axioms koide_sq_sum
#print axioms koide_Q_eq_two_thirds
#print axioms nine_ring_coset_koide
#print axioms ring9_D_ee_mul_Dinv
#print axioms ring9_schur_complement_eq
#print axioms ring9_schur_unit_phase

end Physics.SpaceTime.TheNineGivesKoidesForm
