import Physics.Billiard.ChiralCliffordAndKasner
import Mathlib

/-!
# Clean-lattice Anticommuting Dwell Algebras, Universal Dispersion, Local Householder Stub, and Discrete Momentum Telescoping (Lean Milestone 16)

**Records:** CRY-393, CRY-397, CRY-398, CRY-399, CRY-400
**Shows:**
- Proves the main results (gamma8_tr, gamma8_sq, gamma8_ac, PF16_tr, cliff3_tr, cliff3_sq, cliff3_ac_disjoint, cliff3_ac_share2) on the module's objects.
**Does not show:**
- Mathematical results on the module's stated definitions and hypotheses; does not derive external physical identifications or unstated continuum limits.
**Rests on:** none (mathematics only)
-/

namespace Physics.Gravity.DwellFlipAndStub

open Matrix Physics.Stack.Weil16 Physics.Billiard.Spinor32AndEuler
  Physics.Billiard.ChiralCliffordAndKasner

/-! ## §1 Crystal Dwell Clifford Algebras (`16D` Complex, `16D` Real, `32D` `E_{10}`) -/

private lemma gamma8_tr (a : Fin 8) : (gamma8 a)ᵀ = gamma8 a :=
  gamma8_symm_clifford_and_PF16.1 a

private lemma gamma8_sq (a : Fin 8) : gamma8 a * gamma8 a = 1 := by
  have h := gamma8_symm_clifford_and_PF16.2.1 a a
  simp only [↓reduceIte] at h
  ext i j
  have hij := congrFun (congrFun h i) j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply] at hij ⊢
  omega

private lemma gamma8_ac {a b : Fin 8} (hab : a ≠ b) :
    gamma8 a * gamma8 b = -(gamma8 b * gamma8 a) := by
  have h := gamma8_symm_clifford_and_PF16.2.1 a b
  simp only [hab, ↓reduceIte, zero_smul] at h
  exact eq_neg_of_add_eq_zero_left h

private lemma PF16_tr : PF16ᵀ = PF16 := by
  ext i j
  simp only [PF16, Matrix.transpose_apply, Matrix.of_apply]
  by_cases h : i = j <;> simp [h, eq_comm]

private lemma cliff3_tr {x y z : Matrix (Fin 16) (Fin 16) ℤ}
    (hx : xᵀ = x) (hy : yᵀ = y) (hz : zᵀ = z)
    (hxy : x * y = -(y * x)) (hxz : x * z = -(z * x)) (hyz : y * z = -(z * y)) :
    (x * y * z)ᵀ = -(x * y * z) := by
  have hyx : y * x = -(x * y) := by rw [hxy, neg_neg]
  have hzx : z * x = -(x * z) := by rw [hxz, neg_neg]
  have hzy : z * y = -(y * z) := by rw [hyz, neg_neg]
  calc
    (x * y * z)ᵀ = zᵀ * (x * y)ᵀ := Matrix.transpose_mul (x * y) z
    _ = zᵀ * (yᵀ * xᵀ) := by rw [Matrix.transpose_mul]
    _ = z * (y * x) := by rw [hx, hy, hz]
    _ = (z * y) * x := by rw [mul_assoc]
    _ = -(y * z) * x := by rw [hzy]
    _ = -(y * (z * x)) := by rw [neg_mul, mul_assoc]
    _ = -(y * (-(x * z))) := by rw [hzx]
    _ = (y * x) * z := by rw [mul_neg, neg_neg, mul_assoc]
    _ = -(x * y) * z := by rw [hyx]
    _ = -(x * y * z) := by rw [neg_mul]

private lemma cliff3_sq {x y z : Matrix (Fin 16) (Fin 16) ℤ}
    (hx : x * x = 1) (hy : y * y = 1) (hz : z * z = 1)
    (hxy : x * y = -(y * x)) (hxz : x * z = -(z * x)) (hyz : y * z = -(z * y)) :
    (x * y * z) * (x * y * z) = -1 := by
  have hzx : z * x = -(x * z) := by rw [hxz, neg_neg]
  have hzy : z * y = -(y * z) := by rw [hyz, neg_neg]
  have hyx : y * x = -(x * y) := by rw [hxy, neg_neg]
  calc
    (x * y * z) * (x * y * z)
        = x * y * (z * x) * y * z := by simp only [mul_assoc]
    _ = x * y * (-(x * z)) * y * z := by rw [hzx]
    _ = -(x * (y * x) * (z * y) * z) := by simp only [mul_neg, neg_mul, mul_assoc]
    _ = -(x * (-(x * y)) * (-(y * z)) * z) := by rw [hyx, hzy]
    _ = -((x * x) * (y * y) * (z * z)) := by simp only [mul_neg, neg_mul, neg_neg, mul_assoc]
    _ = -1 := by rw [hx, hy, hz, mul_one, mul_one]

private lemma cliff3_ac_disjoint {x y z a : Matrix (Fin 16) (Fin 16) ℤ}
    (hxa : x * a = -(a * x)) (hya : y * a = -(a * y)) (hza : z * a = -(a * z)) :
    (x * y * z) * a = -(a * (x * y * z)) := by
  calc
    (x * y * z) * a = x * y * (z * a) := by rw [mul_assoc]
    _ = -(x * (y * a) * z) := by rw [hza]; simp only [mul_neg, mul_assoc]
    _ = (x * a) * y * z := by rw [hya]; simp only [mul_neg, neg_mul, neg_neg, mul_assoc]
    _ = -(a * (x * y * z)) := by rw [hxa]; simp only [neg_mul, mul_assoc]

private lemma cliff3_ac_share2 {x y z w : Matrix (Fin 16) (Fin 16) ℤ}
    (hx : x * x = 1) (hy : y * y = 1)
    (hxy : x * y = -(y * x)) (hxz : x * z = -(z * x)) (hyz : y * z = -(z * y))
    (hxw : x * w = -(w * x)) (hyw : y * w = -(w * y)) (hzw : z * w = -(w * z)) :
    (x * y * z) * (x * y * w) = -((x * y * w) * (x * y * z)) := by
  have hyx : y * x = -(x * y) := by rw [hxy, neg_neg]
  have hzx : z * x = -(x * z) := by rw [hxz, neg_neg]
  have hzy : z * y = -(y * z) := by rw [hyz, neg_neg]
  have hwx : w * x = -(x * w) := by rw [hxw, neg_neg]
  have hwy : w * y = -(y * w) := by rw [hyw, neg_neg]
  have hL : (x * y * z) * (x * y * w) = -(z * w) := by
    calc
      (x * y * z) * (x * y * w)
          = x * y * (z * x) * y * w := by simp only [mul_assoc]
      _ = -(x * (y * x) * (z * y) * w) := by rw [hzx]; simp only [mul_neg, neg_mul, mul_assoc]
      _ = -(x * (-(x * y)) * (-(y * z)) * w) := by rw [hyx, hzy]
      _ = -((x * x) * (y * y) * (z * w)) := by simp only [mul_neg, neg_mul, neg_neg, mul_assoc]
      _ = -(z * w) := by rw [hx, hy, one_mul, one_mul]
  have hR : (x * y * w) * (x * y * z) = -(w * z) := by
    calc
      (x * y * w) * (x * y * z)
          = x * y * (w * x) * y * z := by simp only [mul_assoc]
      _ = -(x * (y * x) * (w * y) * z) := by rw [hwx]; simp only [mul_neg, neg_mul, mul_assoc]
      _ = -(x * (-(x * y)) * (-(y * w)) * z) := by rw [hyx, hwy]
      _ = -((x * x) * (y * y) * (w * z)) := by simp only [mul_neg, neg_mul, neg_neg, mul_assoc]
      _ = -(w * z) := by rw [hx, hy, one_mul, one_mul]
  rw [hL, hR, hzw, neg_neg]

private lemma cliff5_tr_and_sq {a b c d e : Matrix (Fin 16) (Fin 16) ℤ}
    (haT : aᵀ = a) (hbT : bᵀ = b) (hcT : cᵀ = c) (hdT : dᵀ = d) (heT : eᵀ = e)
    (ha2 : a * a = 1) (hb2 : b * b = 1) (hc2 : c * c = 1) (hd2 : d * d = 1) (he2 : e * e = 1)
    (hab : a * b = -(b * a)) (hac : a * c = -(c * a)) (had : a * d = -(d * a)) (hae : a * e = -(e * a))
    (hbc : b * c = -(c * b)) (hbd : b * d = -(d * b)) (hbe : b * e = -(e * b))
    (hcd : c * d = -(d * c)) (hce : c * e = -(e * c)) (hde : d * e = -(e * d)) :
    (a * b * c * d * e)ᵀ = a * b * c * d * e ∧
    (a * b * c * d * e) * (a * b * c * d * e) = 1 := by
  let U := a * b
  let V := c * d * e
  have hba : b * a = -(a * b) := by rw [hab, neg_neg]
  have hca : c * a = -(a * c) := by rw [hac, neg_neg]
  have hda : d * a = -(a * d) := by rw [had, neg_neg]
  have hea : e * a = -(a * e) := by rw [hae, neg_neg]
  have hcb : c * b = -(b * c) := by rw [hbc, neg_neg]
  have hdb : d * b = -(b * d) := by rw [hbd, neg_neg]
  have heb : e * b = -(b * e) := by rw [hbe, neg_neg]
  have hUT : Uᵀ = -U := by
    calc
      (a * b)ᵀ = bᵀ * aᵀ := Matrix.transpose_mul a b
      _ = b * a := by rw [haT, hbT]
      _ = -(a * b) := hba
  have hU2 : U * U = -1 := by
    calc
      (a * b) * (a * b) = a * (b * a) * b := by simp only [mul_assoc]
      _ = a * (-(a * b)) * b := by rw [hba]
      _ = -((a * a) * (b * b)) := by simp only [mul_neg, neg_mul, mul_assoc]
      _ = -1 := by rw [ha2, hb2, mul_one]
  have hVT : Vᵀ = -V := cliff3_tr hcT hdT heT hcd hce hde
  have hV2 : V * V = -1 := cliff3_sq hc2 hd2 he2 hcd hce hde
  have hVa : V * a = -(a * V) := cliff3_ac_disjoint hca hda hea
  have hVb : V * b = -(b * V) := cliff3_ac_disjoint hcb hdb heb
  have hUV : U * V = V * U := by
    have haV : a * V = -(V * a) := by rw [hVa, neg_neg]
    have hbV : b * V = -(V * b) := by rw [hVb, neg_neg]
    calc
      (a * b) * V = a * (b * V) := by rw [mul_assoc]
      _ = -(a * (V * b)) := by rw [hbV, mul_neg]
      _ = -((a * V) * b) := by rw [← mul_assoc]
      _ = -((-(V * a)) * b) := by rw [haV]
      _ = V * (a * b) := by simp only [neg_mul, neg_neg, mul_assoc]
  have hEq : a * b * c * d * e = U * V := by simp only [U, V, mul_assoc]
  rw [hEq]
  refine ⟨?_, ?_⟩
  · calc
      (U * V)ᵀ = Vᵀ * Uᵀ := Matrix.transpose_mul U V
      _ = (-V) * (-U) := by rw [hVT, hUT]
      _ = V * U := by simp only [neg_mul, mul_neg, neg_neg]
      _ = U * V := hUV.symm
  · calc
      (U * V) * (U * V) = U * (V * U) * V := by simp only [mul_assoc]
      _ = U * (U * V) * V := by rw [hUV.symm]
      _ = (U * U) * (V * V) := by simp only [mul_assoc]
      _ = (-1) * (-1) := by rw [hU2, hV2]
      _ = 1 := by simp

private lemma cliff5_ac_disjoint {a b c d e x : Matrix (Fin 16) (Fin 16) ℤ}
    (ha : a * x = -(x * a)) (hb : b * x = -(x * b)) (hc : c * x = -(x * c))
    (hd : d * x = -(x * d)) (he : e * x = -(x * e)) :
    (a * b * c * d * e) * x = -(x * (a * b * c * d * e)) := by
  calc
    (a * b * c * d * e) * x
        = a * b * c * d * (e * x) := by rw [mul_assoc]
    _ = -(a * b * c * (d * x) * e) := by rw [he]; simp only [mul_neg, mul_assoc]
    _ = a * b * (c * x) * d * e := by rw [hd]; simp only [mul_neg, neg_mul, neg_neg, mul_assoc]
    _ = -(a * (b * x) * c * d * e) := by rw [hc]; simp only [mul_neg, neg_mul, mul_assoc]
    _ = (a * x) * b * c * d * e := by rw [hb]; simp only [mul_neg, neg_mul, neg_neg, mul_assoc]
    _ = -(x * (a * b * c * d * e)) := by rw [ha]; simp only [neg_mul, mul_assoc]

private lemma cliff5_comm_of_4ac {a b c d e x : Matrix (Fin 16) (Fin 16) ℤ}
    (h1 : (a * x = x * a ∧ b * x = -(x * b) ∧ c * x = -(x * c) ∧ d * x = -(x * d) ∧ e * x = -(x * e)) ∨
          (a * x = -(x * a) ∧ b * x = x * b ∧ c * x = -(x * c) ∧ d * x = -(x * d) ∧ e * x = -(x * e)) ∨
          (a * x = -(x * a) ∧ b * x = -(x * b) ∧ c * x = x * c ∧ d * x = -(x * d) ∧ e * x = -(x * e)) ∨
          (a * x = -(x * a) ∧ b * x = -(x * b) ∧ c * x = -(x * c) ∧ d * x = x * d ∧ e * x = -(x * e)) ∨
          (a * x = -(x * a) ∧ b * x = -(x * b) ∧ c * x = -(x * c) ∧ d * x = -(x * d) ∧ e * x = x * e)) :
    (a * b * c * d * e) * x = x * (a * b * c * d * e) := by
  rcases h1 with ⟨ha, hb, hc, hd, he⟩ | ⟨ha, hb, hc, hd, he⟩ | ⟨ha, hb, hc, hd, he⟩ |
    ⟨ha, hb, hc, hd, he⟩ | ⟨ha, hb, hc, hd, he⟩
  · calc (a * b * c * d * e) * x = a * b * c * d * (e * x) := by rw [mul_assoc]
      _ = -(a * b * c * (d * x) * e) := by rw [he]; simp only [mul_neg, mul_assoc]
      _ = a * b * (c * x) * d * e := by rw [hd]; simp only [mul_neg, neg_mul, neg_neg, mul_assoc]
      _ = -(a * (b * x) * c * d * e) := by rw [hc]; simp only [mul_neg, neg_mul, mul_assoc]
      _ = (a * x) * b * c * d * e := by rw [hb]; simp only [mul_neg, neg_mul, neg_neg, mul_assoc]
      _ = x * (a * b * c * d * e) := by rw [ha]; simp only [mul_assoc]
  · calc (a * b * c * d * e) * x = a * b * c * d * (e * x) := by rw [mul_assoc]
      _ = -(a * b * c * (d * x) * e) := by rw [he]; simp only [mul_neg, mul_assoc]
      _ = a * b * (c * x) * d * e := by rw [hd]; simp only [mul_neg, neg_mul, neg_neg, mul_assoc]
      _ = -(a * (b * x) * c * d * e) := by rw [hc]; simp only [mul_neg, neg_mul, mul_assoc]
      _ = -((a * x) * b * c * d * e) := by rw [hb]; simp only [mul_assoc]
      _ = x * (a * b * c * d * e) := by rw [ha]; simp only [neg_mul, neg_neg, mul_assoc]
  · calc (a * b * c * d * e) * x = a * b * c * d * (e * x) := by rw [mul_assoc]
      _ = -(a * b * c * (d * x) * e) := by rw [he]; simp only [mul_neg, mul_assoc]
      _ = a * b * (c * x) * d * e := by rw [hd]; simp only [mul_neg, neg_mul, neg_neg, mul_assoc]
      _ = a * (b * x) * c * d * e := by rw [hc]; simp only [mul_assoc]
      _ = -((a * x) * b * c * d * e) := by rw [hb]; simp only [mul_neg, neg_mul, mul_assoc]
      _ = x * (a * b * c * d * e) := by rw [ha]; simp only [neg_mul, neg_neg, mul_assoc]
  · calc (a * b * c * d * e) * x = a * b * c * d * (e * x) := by rw [mul_assoc]
      _ = -(a * b * c * (d * x) * e) := by rw [he]; simp only [mul_neg, mul_assoc]
      _ = -(a * b * (c * x) * d * e) := by rw [hd]; simp only [mul_assoc]
      _ = a * (b * x) * c * d * e := by rw [hc]; simp only [mul_neg, neg_mul, neg_neg, mul_assoc]
      _ = -((a * x) * b * c * d * e) := by rw [hb]; simp only [mul_neg, neg_mul, mul_assoc]
      _ = x * (a * b * c * d * e) := by rw [ha]; simp only [neg_mul, neg_neg, mul_assoc]
  · calc (a * b * c * d * e) * x = a * b * c * d * (e * x) := by rw [mul_assoc]
      _ = a * b * c * (d * x) * e := by rw [he]; simp only [mul_assoc]
      _ = -(a * b * (c * x) * d * e) := by rw [hd]; simp only [mul_neg, neg_mul, mul_assoc]
      _ = a * (b * x) * c * d * e := by rw [hc]; simp only [mul_neg, neg_mul, neg_neg, mul_assoc]
      _ = -((a * x) * b * c * d * e) := by rw [hb]; simp only [mul_neg, neg_mul, mul_assoc]
      _ = x * (a * b * c * d * e) := by rw [ha]; simp only [neg_mul, neg_neg, mul_assoc]

/-- `16D` complex-form mass flip `M16 = gamma8 3` (`CRY-393` Part 12a). -/
def M16 : Matrix (Fin 16) (Fin 16) ℤ := gamma8 3
/-- `16D` complex-form anticommuting dwell generator `G_dwell16 = gamma8 4 * gamma8 5 * gamma8 6`. -/
def G_dwell16 : Matrix (Fin 16) (Fin 16) ℤ := gamma8 4 * gamma8 5 * gamma8 6
/-- `16D` complex-form parity reflection `P16 = gamma8 0 * gamma8 1 * gamma8 2 * gamma8 3 * gamma8 7`. -/
def P16 : Matrix (Fin 16) (Fin 16) ℤ :=
  gamma8 0 * gamma8 1 * gamma8 2 * gamma8 3 * gamma8 7

/-- **Theorem 1 (Exact `16D` `<hatT 0..7>` Complex-Form Dwell Algebra, `CRY-393` Part 12a):**
Purely algebraic derivation from `gamma8_symm_clifford_and_PF16`: all 13 transpose, square,
commutation, and anticommutation identities plus `P16 * G_dwell16 = -PF16`. -/
theorem dwell16_complex_algebra :
    G_dwell16ᵀ = -G_dwell16 ∧
    G_dwell16 * G_dwell16 = -1 ∧
    M16ᵀ = M16 ∧
    M16 * M16 = 1 ∧
    P16ᵀ = P16 ∧
    P16 * P16 = 1 ∧
    (∀ a : Fin 3, M16 * gamma8 ⟨a.val, by omega⟩ = -(gamma8 ⟨a.val, by omega⟩ * M16)) ∧
    (∀ a : Fin 3, G_dwell16 * gamma8 ⟨a.val, by omega⟩ = -(gamma8 ⟨a.val, by omega⟩ * G_dwell16)) ∧
    G_dwell16 * M16 = -(M16 * G_dwell16) ∧
    (∀ a : Fin 3, P16 * gamma8 ⟨a.val, by omega⟩ = gamma8 ⟨a.val, by omega⟩ * P16) ∧
    P16 * M16 = M16 * P16 ∧
    P16 * G_dwell16 = -(G_dwell16 * P16) ∧
    P16 * G_dwell16 = -PF16 := by
  have hP := cliff5_tr_and_sq
    (gamma8_tr 0) (gamma8_tr 1) (gamma8_tr 2) (gamma8_tr 3) (gamma8_tr 7)
    (gamma8_sq 0) (gamma8_sq 1) (gamma8_sq 2) (gamma8_sq 3) (gamma8_sq 7)
    (gamma8_ac (by decide)) (gamma8_ac (by decide)) (gamma8_ac (by decide)) (gamma8_ac (by decide))
    (gamma8_ac (by decide)) (gamma8_ac (by decide)) (gamma8_ac (by decide))
    (gamma8_ac (by decide)) (gamma8_ac (by decide)) (gamma8_ac (by decide))
  refine ⟨?_, ?_, ?_, ?_, hP.1, hP.2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact cliff3_tr (gamma8_tr 4) (gamma8_tr 5) (gamma8_tr 6)
      (gamma8_ac (by decide)) (gamma8_ac (by decide)) (gamma8_ac (by decide))
  · exact cliff3_sq (gamma8_sq 4) (gamma8_sq 5) (gamma8_sq 6)
      (gamma8_ac (by decide)) (gamma8_ac (by decide)) (gamma8_ac (by decide))
  · exact gamma8_tr 3
  · exact gamma8_sq 3
  · intro a; fin_cases a <;> exact gamma8_ac (by decide)
  · intro a; fin_cases a <;>
      exact cliff3_ac_disjoint (gamma8_ac (by decide)) (gamma8_ac (by decide)) (gamma8_ac (by decide))
  · exact cliff3_ac_disjoint (gamma8_ac (by decide)) (gamma8_ac (by decide)) (gamma8_ac (by decide))
  · intro a; fin_cases a
    · exact cliff5_comm_of_4ac (Or.inl ⟨rfl, gamma8_ac (by decide), gamma8_ac (by decide),
        gamma8_ac (by decide), gamma8_ac (by decide)⟩)
    · exact cliff5_comm_of_4ac (Or.inr (Or.inl ⟨gamma8_ac (by decide), rfl, gamma8_ac (by decide),
        gamma8_ac (by decide), gamma8_ac (by decide)⟩))
    · exact cliff5_comm_of_4ac (Or.inr (Or.inr (Or.inl ⟨gamma8_ac (by decide), gamma8_ac (by decide),
        rfl, gamma8_ac (by decide), gamma8_ac (by decide)⟩)))
  · exact cliff5_comm_of_4ac (Or.inr (Or.inr (Or.inr (Or.inl ⟨gamma8_ac (by decide),
      gamma8_ac (by decide), gamma8_ac (by decide), rfl, gamma8_ac (by decide)⟩))))
  · have h4 : P16 * gamma8 4 = -(gamma8 4 * P16) := cliff5_ac_disjoint
      (a := gamma8 0) (b := gamma8 1) (c := gamma8 2) (d := gamma8 3) (e := gamma8 7) (x := gamma8 4)
      (gamma8_ac (by decide)) (gamma8_ac (by decide)) (gamma8_ac (by decide))
      (gamma8_ac (by decide)) (gamma8_ac (by decide))
    have h5 : P16 * gamma8 5 = -(gamma8 5 * P16) := cliff5_ac_disjoint
      (a := gamma8 0) (b := gamma8 1) (c := gamma8 2) (d := gamma8 3) (e := gamma8 7) (x := gamma8 5)
      (gamma8_ac (by decide)) (gamma8_ac (by decide)) (gamma8_ac (by decide))
      (gamma8_ac (by decide)) (gamma8_ac (by decide))
    have h6 : P16 * gamma8 6 = -(gamma8 6 * P16) := cliff5_ac_disjoint
      (a := gamma8 0) (b := gamma8 1) (c := gamma8 2) (d := gamma8 3) (e := gamma8 7) (x := gamma8 6)
      (gamma8_ac (by decide)) (gamma8_ac (by decide)) (gamma8_ac (by decide))
      (gamma8_ac (by decide)) (gamma8_ac (by decide))
    calc
      P16 * G_dwell16 = (P16 * gamma8 4) * gamma8 5 * gamma8 6 := by simp only [G_dwell16, mul_assoc]
      _ = -(gamma8 4 * (P16 * gamma8 5) * gamma8 6) := by
            rw [h4]; simp only [neg_mul, mul_assoc]
      _ = gamma8 4 * gamma8 5 * (P16 * gamma8 6) := by
            rw [h5]; simp only [neg_mul, mul_neg, neg_neg, mul_assoc]
      _ = -(G_dwell16 * P16) := by
            rw [h6]; simp only [G_dwell16, mul_neg, mul_assoc]
  · have h74 : gamma8 7 * gamma8 4 = -(gamma8 4 * gamma8 7) := gamma8_ac (by decide)
    have h75 : gamma8 7 * gamma8 5 = -(gamma8 5 * gamma8 7) := gamma8_ac (by decide)
    have h76 : gamma8 7 * gamma8 6 = -(gamma8 6 * gamma8 7) := gamma8_ac (by decide)
    calc
      P16 * G_dwell16
          = gamma8 0 * gamma8 1 * gamma8 2 * gamma8 3 * (gamma8 7 * gamma8 4) * gamma8 5 * gamma8 6 := by
            simp only [P16, G_dwell16, mul_assoc]
      _ = -(gamma8 0 * gamma8 1 * gamma8 2 * gamma8 3 * gamma8 4 * (gamma8 7 * gamma8 5) * gamma8 6) := by
            rw [h74]; simp only [mul_neg, neg_mul, mul_assoc]
      _ = gamma8 0 * gamma8 1 * gamma8 2 * gamma8 3 * gamma8 4 * gamma8 5 * (gamma8 7 * gamma8 6) := by
            rw [h75]; simp only [mul_neg, neg_mul, neg_neg, mul_assoc]
      _ = -(gamma8 0 * gamma8 1 * gamma8 2 * gamma8 3 * gamma8 4 * gamma8 5 * gamma8 6 * gamma8 7) := by
            rw [h76]; simp only [mul_neg, mul_assoc]
      _ = -PF16 := by rw [gamma8_symm_clifford_and_PF16.2.2.1]

/-- `16D` `100% REAL` orthogonal mass flip `M16_real = gamma8 3 * gamma8 4 * gamma8 5`. -/
def M16_real : Matrix (Fin 16) (Fin 16) ℤ := gamma8 3 * gamma8 4 * gamma8 5
/-- `16D` `100% REAL` orthogonal dwell generator `G_dwell16_real = gamma8 3 * gamma8 4 * gamma8 6`. -/
def G_dwell16_real : Matrix (Fin 16) (Fin 16) ℤ := gamma8 3 * gamma8 4 * gamma8 6
/-- `16D` `100% REAL` orthogonal parity reflection `P16_real = gamma8 0 * gamma8 1 * gamma8 2 * gamma8 5 * gamma8 7`. -/
def P16_real : Matrix (Fin 16) (Fin 16) ℤ :=
  gamma8 0 * gamma8 1 * gamma8 2 * gamma8 5 * gamma8 7

/-- **Theorem 2 (Exact `16D` `100% REAL` Orthogonal Dwell Triplet, `CRY-393` Part 12a):**
Purely algebraic derivation of all 13 transpose, square, commutation, and anticommutation
identities for the strictly real `SO(16)` dwell triplet plus `P16_real * G_dwell16_real = -PF16`. -/
theorem dwell16_real_triplet_algebra :
    M16_realᵀ = -M16_real ∧
    M16_real * M16_real = -1 ∧
    G_dwell16_realᵀ = -G_dwell16_real ∧
    G_dwell16_real * G_dwell16_real = -1 ∧
    P16_realᵀ = P16_real ∧
    P16_real * P16_real = 1 ∧
    M16_real * G_dwell16_real = -(G_dwell16_real * M16_real) ∧
    (∀ a : Fin 3, M16_real * gamma8 ⟨a.val, by omega⟩ = -(gamma8 ⟨a.val, by omega⟩ * M16_real)) ∧
    (∀ a : Fin 3, G_dwell16_real * gamma8 ⟨a.val, by omega⟩ = -(gamma8 ⟨a.val, by omega⟩ * G_dwell16_real)) ∧
    (∀ a : Fin 3, P16_real * gamma8 ⟨a.val, by omega⟩ = gamma8 ⟨a.val, by omega⟩ * P16_real) ∧
    P16_real * M16_real = M16_real * P16_real ∧
    P16_real * G_dwell16_real = -(G_dwell16_real * P16_real) ∧
    P16_real * G_dwell16_real = -PF16 := by
  have hP := cliff5_tr_and_sq
    (gamma8_tr 0) (gamma8_tr 1) (gamma8_tr 2) (gamma8_tr 5) (gamma8_tr 7)
    (gamma8_sq 0) (gamma8_sq 1) (gamma8_sq 2) (gamma8_sq 5) (gamma8_sq 7)
    (gamma8_ac (by decide)) (gamma8_ac (by decide)) (gamma8_ac (by decide)) (gamma8_ac (by decide))
    (gamma8_ac (by decide)) (gamma8_ac (by decide)) (gamma8_ac (by decide))
    (gamma8_ac (by decide)) (gamma8_ac (by decide)) (gamma8_ac (by decide))
  have hP3 : P16_real * gamma8 3 = -(gamma8 3 * P16_real) := cliff5_ac_disjoint
    (a := gamma8 0) (b := gamma8 1) (c := gamma8 2) (d := gamma8 5) (e := gamma8 7) (x := gamma8 3)
    (gamma8_ac (by decide)) (gamma8_ac (by decide)) (gamma8_ac (by decide))
    (gamma8_ac (by decide)) (gamma8_ac (by decide))
  have hP4 : P16_real * gamma8 4 = -(gamma8 4 * P16_real) := cliff5_ac_disjoint
    (a := gamma8 0) (b := gamma8 1) (c := gamma8 2) (d := gamma8 5) (e := gamma8 7) (x := gamma8 4)
    (gamma8_ac (by decide)) (gamma8_ac (by decide)) (gamma8_ac (by decide))
    (gamma8_ac (by decide)) (gamma8_ac (by decide))
  have hP5 : P16_real * gamma8 5 = gamma8 5 * P16_real :=
    cliff5_comm_of_4ac (Or.inr (Or.inr (Or.inr (Or.inl ⟨gamma8_ac (by decide),
      gamma8_ac (by decide), gamma8_ac (by decide), rfl, gamma8_ac (by decide)⟩))))
  have hP6 : P16_real * gamma8 6 = -(gamma8 6 * P16_real) := cliff5_ac_disjoint
    (a := gamma8 0) (b := gamma8 1) (c := gamma8 2) (d := gamma8 5) (e := gamma8 7) (x := gamma8 6)
    (gamma8_ac (by decide)) (gamma8_ac (by decide)) (gamma8_ac (by decide))
    (gamma8_ac (by decide)) (gamma8_ac (by decide))
  refine ⟨?_, ?_, ?_, ?_, hP.1, hP.2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact cliff3_tr (gamma8_tr 3) (gamma8_tr 4) (gamma8_tr 5)
      (gamma8_ac (by decide)) (gamma8_ac (by decide)) (gamma8_ac (by decide))
  · exact cliff3_sq (gamma8_sq 3) (gamma8_sq 4) (gamma8_sq 5)
      (gamma8_ac (by decide)) (gamma8_ac (by decide)) (gamma8_ac (by decide))
  · exact cliff3_tr (gamma8_tr 3) (gamma8_tr 4) (gamma8_tr 6)
      (gamma8_ac (by decide)) (gamma8_ac (by decide)) (gamma8_ac (by decide))
  · exact cliff3_sq (gamma8_sq 3) (gamma8_sq 4) (gamma8_sq 6)
      (gamma8_ac (by decide)) (gamma8_ac (by decide)) (gamma8_ac (by decide))
  · exact cliff3_ac_share2 (gamma8_sq 3) (gamma8_sq 4)
      (gamma8_ac (by decide)) (gamma8_ac (by decide)) (gamma8_ac (by decide))
      (gamma8_ac (by decide)) (gamma8_ac (by decide)) (gamma8_ac (by decide))
  · intro a; fin_cases a <;>
      exact cliff3_ac_disjoint (gamma8_ac (by decide)) (gamma8_ac (by decide)) (gamma8_ac (by decide))
  · intro a; fin_cases a <;>
      exact cliff3_ac_disjoint (gamma8_ac (by decide)) (gamma8_ac (by decide)) (gamma8_ac (by decide))
  · intro a; fin_cases a
    · exact cliff5_comm_of_4ac (Or.inl ⟨rfl, gamma8_ac (by decide), gamma8_ac (by decide),
        gamma8_ac (by decide), gamma8_ac (by decide)⟩)
    · exact cliff5_comm_of_4ac (Or.inr (Or.inl ⟨gamma8_ac (by decide), rfl, gamma8_ac (by decide),
        gamma8_ac (by decide), gamma8_ac (by decide)⟩))
    · exact cliff5_comm_of_4ac (Or.inr (Or.inr (Or.inl ⟨gamma8_ac (by decide), gamma8_ac (by decide),
        rfl, gamma8_ac (by decide), gamma8_ac (by decide)⟩)))
  · calc
      P16_real * M16_real = (P16_real * gamma8 3) * gamma8 4 * gamma8 5 := by
            simp only [M16_real, mul_assoc]
      _ = -(gamma8 3 * (P16_real * gamma8 4) * gamma8 5) := by
            rw [hP3]; simp only [neg_mul, mul_assoc]
      _ = gamma8 3 * gamma8 4 * (P16_real * gamma8 5) := by
            rw [hP4]; simp only [neg_mul, mul_neg, neg_neg, mul_assoc]
      _ = M16_real * P16_real := by rw [hP5]; simp only [M16_real, mul_assoc]
  · calc
      P16_real * G_dwell16_real = (P16_real * gamma8 3) * gamma8 4 * gamma8 6 := by
            simp only [G_dwell16_real, mul_assoc]
      _ = -(gamma8 3 * (P16_real * gamma8 4) * gamma8 6) := by
            rw [hP3]; simp only [neg_mul, mul_assoc]
      _ = gamma8 3 * gamma8 4 * (P16_real * gamma8 6) := by
            rw [hP4]; simp only [neg_mul, mul_neg, neg_neg, mul_assoc]
      _ = -(G_dwell16_real * P16_real) := by
            rw [hP6]; simp only [G_dwell16_real, mul_neg, mul_assoc]
  · have h73 : gamma8 7 * gamma8 3 = -(gamma8 3 * gamma8 7) := gamma8_ac (by decide)
    have h74 : gamma8 7 * gamma8 4 = -(gamma8 4 * gamma8 7) := gamma8_ac (by decide)
    have h76 : gamma8 7 * gamma8 6 = -(gamma8 6 * gamma8 7) := gamma8_ac (by decide)
    have h53 : gamma8 5 * gamma8 3 = -(gamma8 3 * gamma8 5) := gamma8_ac (by decide)
    have h54 : gamma8 5 * gamma8 4 = -(gamma8 4 * gamma8 5) := gamma8_ac (by decide)
    calc
      P16_real * G_dwell16_real
          = gamma8 0 * gamma8 1 * gamma8 2 * gamma8 5 * (gamma8 7 * gamma8 3) * gamma8 4 * gamma8 6 := by
            simp only [P16_real, G_dwell16_real, mul_assoc]
      _ = -(gamma8 0 * gamma8 1 * gamma8 2 * gamma8 5 * gamma8 3 * (gamma8 7 * gamma8 4) * gamma8 6) := by
            rw [h73]; simp only [mul_neg, neg_mul, mul_assoc]
      _ = gamma8 0 * gamma8 1 * gamma8 2 * gamma8 5 * gamma8 3 * gamma8 4 * (gamma8 7 * gamma8 6) := by
            rw [h74]; simp only [mul_neg, neg_mul, neg_neg, mul_assoc]
      _ = -(gamma8 0 * gamma8 1 * gamma8 2 * (gamma8 5 * gamma8 3) * gamma8 4 * gamma8 6 * gamma8 7) := by
            rw [h76]; simp only [mul_neg, mul_assoc]
      _ = gamma8 0 * gamma8 1 * gamma8 2 * gamma8 3 * (gamma8 5 * gamma8 4) * gamma8 6 * gamma8 7 := by
            rw [h53]; simp only [mul_neg, neg_mul, neg_neg, mul_assoc]
      _ = -(gamma8 0 * gamma8 1 * gamma8 2 * gamma8 3 * gamma8 4 * gamma8 5 * gamma8 6 * gamma8 7) := by
            rw [h54]; simp only [mul_neg, neg_mul, mul_assoc]
      _ = -PF16 := by rw [gamma8_symm_clifford_and_PF16.2.2.1]

/-- Pauli `sigma_x` in `M_2(ℤ)`. -/
def matSX : Matrix (Fin 2) (Fin 2) ℤ := ![![0, 1], ![1, 0]]

private def fin32Equiv : Fin 16 × Fin 2 ≃ Fin 32 where
  toFun p := ⟨2 * p.1.val + p.2.val, by omega⟩
  invFun c := (⟨c.val / 2, by omega⟩, ⟨c.val % 2, by omega⟩)
  left_inv := by intro ⟨i, p⟩; ext <;> dsimp <;> omega
  right_inv := by intro c; ext; dsimp; omega

private lemma kron16x2_mul (A A' : Matrix (Fin 16) (Fin 16) ℤ)
    (B B' : Matrix (Fin 2) (Fin 2) ℤ) :
    kron16x2 A B * kron16x2 A' B' = kron16x2 (A * A') (B * B') := by
  ext a b
  simp only [Matrix.mul_apply, kron16x2, Matrix.of_apply]
  rw [← fin32Equiv.sum_comp, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hdiv : (2 * i.val + p.val) / 2 = i.val := by omega
  have hmod : (2 * i.val + p.val) % 2 = p.val := by omega
  simp only [fin32Equiv, Equiv.coe_fn_mk, hdiv, hmod]
  ring

private lemma kron16x2_tr (A : Matrix (Fin 16) (Fin 16) ℤ) (B : Matrix (Fin 2) (Fin 2) ℤ) :
    (kron16x2 A B)ᵀ = kron16x2 Aᵀ Bᵀ := by
  ext a b; simp [kron16x2]

private lemma kron16x2_neg_left (A : Matrix (Fin 16) (Fin 16) ℤ) (B : Matrix (Fin 2) (Fin 2) ℤ) :
    kron16x2 (-A) B = -kron16x2 A B := by
  ext a b; simp [kron16x2]

private lemma kron16x2_neg_right (A : Matrix (Fin 16) (Fin 16) ℤ) (B : Matrix (Fin 2) (Fin 2) ℤ) :
    kron16x2 A (-B) = -kron16x2 A B := by
  ext a b; simp [kron16x2]

private lemma kron16x2_add_left (A A' : Matrix (Fin 16) (Fin 16) ℤ) (B : Matrix (Fin 2) (Fin 2) ℤ) :
    kron16x2 (A + A') B = kron16x2 A B + kron16x2 A' B := by
  ext a b; simp [kron16x2, add_mul]

private lemma kron16x2_smul_left (c : ℤ) (A : Matrix (Fin 16) (Fin 16) ℤ) (B : Matrix (Fin 2) (Fin 2) ℤ) :
    kron16x2 (c • A) B = c • kron16x2 A B := by
  ext a b; simp [kron16x2, mul_assoc]

private lemma matI2_eq_one : matI2 = (1 : Matrix (Fin 2) (Fin 2) ℤ) := by decide

private lemma kron16x2_one : kron16x2 1 matI2 = 1 := by
  rw [matI2_eq_one]
  ext a b
  simp only [kron16x2, Matrix.of_apply, Matrix.one_apply]
  by_cases hab : a = b
  · subst hab; simp
  · have hne : ¬ ((⟨a.val / 2, by omega⟩ : Fin 16) = ⟨b.val / 2, by omega⟩ ∧
        (⟨a.val % 2, by omega⟩ : Fin 2) = ⟨b.val % 2, by omega⟩) := by
      rintro ⟨h1, h2⟩
      have h1' : a.val / 2 = b.val / 2 := congrArg Fin.val h1
      have h2' : a.val % 2 = b.val % 2 := congrArg Fin.val h2
      exact hab (Fin.ext (by omega))
    simp only [hab, ↓reduceIte]
    by_cases h1 : (⟨a.val / 2, by omega⟩ : Fin 16) = ⟨b.val / 2, by omega⟩
    · have h2 : ¬ ((⟨a.val % 2, by omega⟩ : Fin 2) = ⟨b.val % 2, by omega⟩) :=
        fun h2 => hne ⟨h1, h2⟩
      simp [h1, h2]
    · simp [h1]

private lemma matI2_tr : matI2ᵀ = matI2 := by decide
private lemma matSX_tr : matSXᵀ = matSX := by decide
private lemma matSX_sq : matSX * matSX = matI2 := by decide
private lemma matJ2_tr : matJ2ᵀ = -matJ2 := by decide
private lemma matJ2_sq : matJ2 * matJ2 = -matI2 := by decide
private lemma matJ2_mul_matSX : matJ2 * matSX = -(matSX * matJ2) := by decide
private lemma matSX_mul_matJ2_ac : matSX * matJ2 = -(matJ2 * matSX) := by decide
private lemma matJ2_mul_matSZ : matJ2 * matSZ = matSX := by decide
private lemma matSX_mul_matJ2 : matSX * matJ2 = matSZ := by decide
private lemma matSZ_mul_matI2 : matSZ * matI2 = matSZ := by decide

/-- `32D` `E_{10}` `8`-spatial Clifford generators `gamma32 a = gamma8 a ⊗ I_2`. -/
def gamma32 (a : Fin 8) : Matrix (Fin 32) (Fin 32) ℤ := kron16x2 (gamma8 a) matI2
/-- `32D` `E_{10}` mass flip `M32 = PF16 ⊗ sigma_x`. -/
def M32 : Matrix (Fin 32) (Fin 32) ℤ := kron16x2 PF16 matSX
/-- `32D` `E_{10}` `8`-spatial anticommuting dwell generator `G_dwell32 = PF16 ⊗ J_2`. -/
def G_dwell32 : Matrix (Fin 32) (Fin 32) ℤ := kron16x2 PF16 matJ2
/-- `32D` `E_{10}` parity reflection `P32 = I_{16} ⊗ sigma_x`. -/
def P32 : Matrix (Fin 32) (Fin 32) ℤ := kron16x2 1 matSX

/-- **Theorem 3 (Exact `32D` `E_{10}` `8`-Spatial Dwell Algebra & Native Mirror Identifications):**
Proved purely algebraically via `kron16x2` (zero `32 x 32` brute force!): ALL `8` spatial
`Q(E_8)` gammas anticommute with `G_dwell32` and `M32` and commute with `P32`, AND the dwell
operators are literally products of `E_{10}`'s own mirrors and gradings:
`G_dwell32 = PF32 * T32 9 = T32 1 * T32 4 * T32 9`, `P32 = T32 9 * Z32`,
`M32 = G_dwell32 * Z32`, and `P32 * G_dwell32 = ZP32`. -/
theorem dwell32_E10_all8_spatial_algebra :
    (∀ a : Fin 8, (gamma32 a)ᵀ = gamma32 a) ∧
    (∀ a b : Fin 8, gamma32 a * gamma32 b + gamma32 b * gamma32 a =
      (if a = b then (2 : ℤ) else 0) • (1 : Matrix (Fin 32) (Fin 32) ℤ)) ∧
    G_dwell32ᵀ = -G_dwell32 ∧
    G_dwell32 * G_dwell32 = -1 ∧
    M32ᵀ = M32 ∧
    M32 * M32 = 1 ∧
    P32ᵀ = P32 ∧
    P32 * P32 = 1 ∧
    G_dwell32 * M32 = -(M32 * G_dwell32) ∧
    (∀ a : Fin 8, G_dwell32 * gamma32 a = -(gamma32 a * G_dwell32)) ∧
    (∀ a : Fin 8, M32 * gamma32 a = -(gamma32 a * M32)) ∧
    (∀ a : Fin 8, P32 * gamma32 a = gamma32 a * P32) ∧
    P32 * M32 = M32 * P32 ∧
    P32 * G_dwell32 = -(G_dwell32 * P32) ∧
    G_dwell32 = PF32 * T32 9 ∧
    G_dwell32 = T32 1 * T32 4 * T32 9 ∧
    P32 = T32 9 * Z32 ∧
    M32 = G_dwell32 * Z32 ∧
    P32 * G_dwell32 = ZP32 := by
  have hPF_sq : PF16 * PF16 = 1 := PF16_comm_and_sole_mixer.1
  have hPF_ac : ∀ a : Fin 8, PF16 * gamma8 a = -(gamma8 a * PF16) :=
    fun a => by rw [gamma8_symm_clifford_and_PF16.2.2.2 a, neg_neg]
  have hSM := E10_sole_mixers_Z32_PF32_ZP32
  have hT9 : T32 9 = kron16x2 1 matJ2 := T32_eq_kron.2.2.1
  have hZ32 : Z32 = kron16x2 1 matSZ := T32_eq_kron.2.2.2
  have hPF32 : PF32 = kron16x2 PF16 matI2 := hSM.1
  have hPF32_14 : PF32 = T32 1 * T32 4 := hSM.2.1
  have hZP32 : ZP32 = Z32 * PF32 := hSM.2.2.1
  have hG_PF : G_dwell32 = PF32 * T32 9 := by
    rw [hPF32, hT9, kron16x2_mul, mul_one, matI2_eq_one, one_mul]; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hG_PF, ?_, ?_, ?_, ?_⟩
  · intro a; rw [gamma32, kron16x2_tr, gamma8_tr, matI2_tr]
  · intro a b
    rw [gamma32, gamma32, kron16x2_mul, kron16x2_mul, matI2_eq_one, mul_one,
      ← kron16x2_add_left, gamma8_symm_clifford_and_PF16.2.1 a b,
      kron16x2_smul_left, ← matI2_eq_one, kron16x2_one]
  · rw [G_dwell32, kron16x2_tr, PF16_tr, matJ2_tr, kron16x2_neg_right]
  · rw [G_dwell32, kron16x2_mul, hPF_sq, matJ2_sq, kron16x2_neg_right, kron16x2_one]
  · rw [M32, kron16x2_tr, PF16_tr, matSX_tr]
  · rw [M32, kron16x2_mul, hPF_sq, matSX_sq, kron16x2_one]
  · rw [P32, kron16x2_tr, Matrix.transpose_one, matSX_tr]
  · rw [P32, kron16x2_mul, one_mul, matSX_sq, kron16x2_one]
  · rw [G_dwell32, M32, kron16x2_mul, kron16x2_mul, hPF_sq, matJ2_mul_matSX, kron16x2_neg_right]
  · intro a
    rw [G_dwell32, gamma32, kron16x2_mul, kron16x2_mul, hPF_ac a,
      matI2_eq_one, mul_one, one_mul, kron16x2_neg_left]
  · intro a
    rw [M32, gamma32, kron16x2_mul, kron16x2_mul, hPF_ac a,
      matI2_eq_one, mul_one, one_mul, kron16x2_neg_left]
  · intro a
    rw [P32, gamma32, kron16x2_mul, kron16x2_mul, one_mul, mul_one,
      matI2_eq_one, mul_one, one_mul]
  · rw [P32, M32, kron16x2_mul, kron16x2_mul, one_mul, mul_one]
  · rw [P32, G_dwell32, kron16x2_mul, kron16x2_mul, one_mul, mul_one,
      matSX_mul_matJ2_ac, kron16x2_neg_right]
  · rw [hG_PF, hPF32_14]
  · rw [hT9, hZ32, kron16x2_mul, one_mul, matJ2_mul_matSZ]; rfl
  · rw [G_dwell32, hZ32, kron16x2_mul, mul_one, matJ2_mul_matSZ]; rfl
  · rw [P32, G_dwell32, hZP32, hZ32, hPF32, kron16x2_mul, kron16x2_mul,
      one_mul, matSX_mul_matJ2, matSZ_mul_matI2]

/-! ## §2 Universal Ring-Theoretic Dwell Dispersion & Algebraic Hellmann-Feynman -/

section UniversalDwellRing

variable {K R : Type*} [CommRing K] [Ring R] [Algebra K R]

/-- **Theorem 4 (Universal Associative-Algebra Dwell Identities, `CRY-393` Part 12a & 12c):**
Over ANY commutative ring `K` and associative `K`-algebra `R` (zero divisions, zero square roots),
proves exact inverses, repulsive naive `cos E = cos(theta) * c0`, attractive parity-dwell
`sin^2 E = cos^2(theta) * (1 - c0^2)`, symmetric split `W_single^2 = W_split` with
`cos E_split = 1 - 2 cos^2(theta) (1 - c0^2)`, quadratic/quartic annihilating polynomials,
and the zero-derivative algebraic Hellmann-Feynman identity
`ct • {G, W' + W'_inv} = (-2 * st) • (W' - W'_inv)`. -/
theorem universal_dwell_ring_identities
    (c0 ct st : K) (X G P : R)
    (hctst : ct ^ 2 + st ^ 2 = 1)
    (hX2 : X * X = -(1 - c0 ^ 2) • (1 : R))
    (hG2 : G * G = -1)
    (hP2 : P * P = 1)
    (hGX : G * X = -(X * G))
    (hPX : P * X = X * P)
    (hPG : P * G = -(G * P)) :
    let U0 : R := c0 • 1 + X
    let U0_inv : R := c0 • 1 - X
    let Dp : R := ct • 1 + st • G
    let Dm : R := ct • 1 - st • G
    let W_naive : R := Dp * U0
    let W_naive_inv : R := U0_inv * Dm
    let W_single : R := P * Dp * U0
    let W_single_inv : R := U0_inv * Dm * P
    let W_split : R := Dm * U0 * Dp * U0
    let W_split_inv : R := U0_inv * Dm * U0_inv * Dp
    let W_prime : R := P * U0 * Dp
    let W_prime_inv : R := Dm * U0_inv * P
    let c_split : K := 1 - 2 * ct ^ 2 * (1 - c0 ^ 2)
    (U0 * U0_inv = 1 ∧ U0_inv * U0 = 1) ∧
    (Dp * Dm = 1 ∧ Dm * Dp = 1) ∧
    (W_naive * W_naive_inv = 1 ∧ W_naive_inv * W_naive = 1) ∧
    (W_single * W_single_inv = 1 ∧ W_single_inv * W_single = 1) ∧
    (W_split * W_split_inv = 1 ∧ W_split_inv * W_split = 1) ∧
    (W_prime * W_prime_inv = 1 ∧ W_prime_inv * W_prime = 1) ∧
    W_naive + W_naive_inv = (2 * ct * c0) • (1 : R) ∧
    W_naive ^ 2 - (2 * ct * c0) • W_naive + 1 = 0 ∧
    W_single - W_single_inv = (2 * ct) • (P * X) ∧
    (W_single - W_single_inv) ^ 2 = -(4 * ct ^ 2 * (1 - c0 ^ 2)) • (1 : R) ∧
    W_single ^ 2 = W_split ∧
    W_split + W_split_inv = (2 * c_split) • (1 : R) ∧
    W_split ^ 2 - (2 * c_split) • W_split + 1 = 0 ∧
    W_single ^ 4 - (2 * c_split) • W_single ^ 2 + 1 = 0 ∧
    W_prime * U0 = U0 * W_single ∧
    W_prime - W_prime_inv = (2 * ct) • (P * X) ∧
    G * (W_prime + W_prime_inv) + (W_prime + W_prime_inv) * G = (-4 * st) • (P * X) ∧
    ct • (G * (W_prime + W_prime_inv) + (W_prime + W_prime_inv) * G) =
      (-2 * st) • (W_prime - W_prime_inv) := by
  intro U0 U0_inv Dp Dm W_naive W_naive_inv W_single W_single_inv
    W_split W_split_inv W_prime W_prime_inv c_split
  have hXG : X * G = -(G * X) := by rw [hGX, neg_neg]
  have hGP : G * P = -(P * G) := by rw [hPG, neg_neg]
  have hXP : X * P = P * X := hPX.symm
  have hU0_r : U0 * U0_inv = 1 := by
    change (c0 • (1 : R) + X) * (c0 • 1 - X) = 1
    simp only [add_mul, mul_sub, smul_add, smul_mul_assoc, mul_smul_comm, smul_smul, one_mul, mul_one, hX2]
    have hcoeff : c0 * c0 + (1 - c0 ^ 2) = 1 := by ring
    conv_rhs => rw [← one_smul K (1 : R), ← hcoeff]
    module
  have hU0_l : U0_inv * U0 = 1 := by
    change (c0 • (1 : R) - X) * (c0 • 1 + X) = 1
    simp only [sub_mul, mul_add, smul_sub, smul_mul_assoc, mul_smul_comm, smul_smul, one_mul, mul_one, hX2]
    have hcoeff : c0 * c0 + (1 - c0 ^ 2) = 1 := by ring
    conv_rhs => rw [← one_smul K (1 : R), ← hcoeff]
    module
  have hD_r : Dp * Dm = 1 := by
    change (ct • (1 : R) + st • G) * (ct • 1 - st • G) = 1
    simp only [add_mul, mul_sub, smul_add, smul_mul_assoc, mul_smul_comm, smul_smul, one_mul, mul_one, hG2, smul_neg]
    have hcoeff : ct * ct + st * st = 1 := by linear_combination hctst
    rw [show st * ct = ct * st from mul_comm st ct]
    conv_rhs => rw [← one_smul K (1 : R), ← hcoeff]
    module
  have hD_l : Dm * Dp = 1 := by
    change (ct • (1 : R) - st • G) * (ct • 1 + st • G) = 1
    simp only [sub_mul, mul_add, smul_sub, smul_mul_assoc, mul_smul_comm, smul_smul, one_mul, mul_one, hG2, smul_neg]
    have hcoeff : ct * ct + st * st = 1 := by linear_combination hctst
    rw [show st * ct = ct * st from mul_comm st ct]
    conv_rhs => rw [← one_smul K (1 : R), ← hcoeff]
    module
  have hPU0 : P * U0 = U0 * P := by
    change P * (c0 • 1 + X) = (c0 • 1 + X) * P
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, hPX]
  have hPU0_inv : P * U0_inv = U0_inv * P := by
    change P * (c0 • 1 - X) = (c0 • 1 - X) * P
    simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, hPX]
  have hPDp : P * Dp = Dm * P := by
    change P * (ct • 1 + st • G) = (ct • 1 - st • G) * P
    simp only [mul_add, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, hPG, smul_neg]
    module
  have hPDm : P * Dm = Dp * P := by
    change P * (ct • 1 - st • G) = (ct • 1 + st • G) * P
    simp only [mul_sub, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, hPG, smul_neg]
    module
  have hW_naive_r : W_naive * W_naive_inv = 1 := by
    calc (Dp * U0) * (U0_inv * Dm) = Dp * (U0 * U0_inv) * Dm := by simp only [mul_assoc]
      _ = 1 := by rw [hU0_r, mul_one, hD_r]
  have hW_naive_l : W_naive_inv * W_naive = 1 := by
    calc (U0_inv * Dm) * (Dp * U0) = U0_inv * (Dm * Dp) * U0 := by simp only [mul_assoc]
      _ = 1 := by rw [hD_l, mul_one, hU0_l]
  have hW_single_r : W_single * W_single_inv = 1 := by
    calc (P * Dp * U0) * (U0_inv * Dm * P) = P * Dp * (U0 * U0_inv) * Dm * P := by simp only [mul_assoc]
      _ = P * (Dp * Dm) * P := by rw [hU0_r, mul_one]; simp only [mul_assoc]
      _ = 1 := by rw [hD_r, mul_one, hP2]
  have hW_single_l : W_single_inv * W_single = 1 := by
    calc (U0_inv * Dm * P) * (P * Dp * U0) = U0_inv * Dm * (P * P) * Dp * U0 := by simp only [mul_assoc]
      _ = U0_inv * (Dm * Dp) * U0 := by rw [hP2, mul_one]; simp only [mul_assoc]
      _ = 1 := by rw [hD_l, mul_one, hU0_l]
  have hW_split_r : W_split * W_split_inv = 1 := by
    calc (Dm * U0 * Dp * U0) * (U0_inv * Dm * U0_inv * Dp)
          = Dm * U0 * Dp * (U0 * U0_inv) * Dm * U0_inv * Dp := by simp only [mul_assoc]
      _ = Dm * U0 * (Dp * Dm) * U0_inv * Dp := by rw [hU0_r, mul_one]; simp only [mul_assoc]
      _ = Dm * (U0 * U0_inv) * Dp := by rw [hD_r, mul_one]; simp only [mul_assoc]
      _ = 1 := by rw [hU0_r, mul_one, hD_l]
  have hW_split_l : W_split_inv * W_split = 1 := by
    calc (U0_inv * Dm * U0_inv * Dp) * (Dm * U0 * Dp * U0)
          = U0_inv * Dm * U0_inv * (Dp * Dm) * U0 * Dp * U0 := by simp only [mul_assoc]
      _ = U0_inv * Dm * (U0_inv * U0) * Dp * U0 := by rw [hD_r, mul_one]; simp only [mul_assoc]
      _ = U0_inv * (Dm * Dp) * U0 := by rw [hU0_l, mul_one]; simp only [mul_assoc]
      _ = 1 := by rw [hD_l, mul_one, hU0_l]
  have hW_prime_r : W_prime * W_prime_inv = 1 := by
    calc (P * U0 * Dp) * (Dm * U0_inv * P) = P * U0 * (Dp * Dm) * U0_inv * P := by simp only [mul_assoc]
      _ = P * (U0 * U0_inv) * P := by rw [hD_r, mul_one]; simp only [mul_assoc]
      _ = 1 := by rw [hU0_r, mul_one, hP2]
  have hW_prime_l : W_prime_inv * W_prime = 1 := by
    calc (Dm * U0_inv * P) * (P * U0 * Dp) = Dm * U0_inv * (P * P) * U0 * Dp := by simp only [mul_assoc]
      _ = Dm * (U0_inv * U0) * Dp := by rw [hP2, mul_one]; simp only [mul_assoc]
      _ = 1 := by rw [hU0_l, mul_one, hD_l]
  have hNaiveSum : W_naive + W_naive_inv = (2 * ct * c0) • (1 : R) := by
    change (ct • (1 : R) + st • G) * (c0 • 1 + X) + (c0 • 1 - X) * (ct • 1 - st • G) =
      (2 * ct * c0) • 1
    simp only [add_mul, mul_add, sub_mul, mul_sub, smul_add, smul_sub, smul_mul_assoc, mul_smul_comm,
      smul_smul, one_mul, mul_one, hXG, smul_neg]
    rw [show c0 * ct = ct * c0 from mul_comm c0 ct, show c0 * st = st * c0 from mul_comm c0 st]
    module
  have hNaivePoly : W_naive ^ 2 - (2 * ct * c0) • W_naive + 1 = 0 := by
    have hmul : (W_naive + W_naive_inv) * W_naive = (2 * ct * c0) • W_naive := by
      rw [hNaiveSum, smul_mul_assoc, one_mul]
    rw [add_mul, hW_naive_l, ← sq] at hmul
    calc
      W_naive ^ 2 - (2 * ct * c0) • W_naive + 1 = (W_naive ^ 2 + 1) - (2 * ct * c0) • W_naive := by abel
      _ = (2 * ct * c0) • W_naive - (2 * ct * c0) • W_naive := by rw [hmul]
      _ = 0 := sub_self _
  have hSingleDiff : W_single - W_single_inv = (2 * ct) • (P * X) := by
    have h1 : W_single = P * (Dp * U0) := by simp only [W_single, mul_assoc]
    have h2 : W_single_inv = P * (U0_inv * Dp) := by
      calc U0_inv * Dm * P = U0_inv * (Dm * P) := by rw [mul_assoc]
        _ = U0_inv * (P * Dp) := by rw [hPDp]
        _ = (U0_inv * P) * Dp := by rw [mul_assoc]
        _ = (P * U0_inv) * Dp := by rw [hPU0_inv]
        _ = P * (U0_inv * Dp) := by rw [mul_assoc]
    have hsub : Dp * U0 - U0_inv * Dp = (2 * ct) • X := by
      change (ct • (1 : R) + st • G) * (c0 • 1 + X) - (c0 • 1 - X) * (ct • 1 + st • G) = (2 * ct) • X
      simp only [add_mul, mul_add, sub_mul, smul_add, smul_sub, smul_mul_assoc, mul_smul_comm,
        smul_smul, one_mul, mul_one, hXG, smul_neg]
      rw [show c0 * ct = ct * c0 from mul_comm c0 ct, show c0 * st = st * c0 from mul_comm c0 st]
      module
    rw [h1, h2, ← mul_sub, hsub, mul_smul_comm]
  have hSingleDiffSq : (W_single - W_single_inv) ^ 2 = -(4 * ct ^ 2 * (1 - c0 ^ 2)) • (1 : R) := by
    rw [hSingleDiff, sq, smul_mul_assoc, mul_smul_comm, smul_smul]
    have hPX2 : (P * X) * (P * X) = -(1 - c0 ^ 2) • (1 : R) := by
      calc (P * X) * (P * X) = P * (X * P) * X := by simp only [mul_assoc]
        _ = P * (P * X) * X := by rw [hXP]
        _ = (P * P) * (X * X) := by simp only [mul_assoc]
        _ = -(1 - c0 ^ 2) • (1 : R) := by rw [hP2, one_mul, hX2]
    rw [hPX2, smul_smul]
    congr 1; ring
  have hSingleSq : W_single ^ 2 = W_split := by
    rw [sq]
    calc (P * Dp * U0) * (P * Dp * U0) = P * Dp * (U0 * P) * Dp * U0 := by simp only [mul_assoc]
      _ = P * (Dp * P) * U0 * Dp * U0 := by rw [← hPU0]; simp only [mul_assoc]
      _ = P * (P * Dm) * U0 * Dp * U0 := by rw [hPDm]
      _ = (P * P) * Dm * U0 * Dp * U0 := by simp only [mul_assoc]
      _ = Dm * U0 * Dp * U0 := by rw [hP2, one_mul]
  have hSingleInvSq : W_single_inv ^ 2 = W_split_inv := by
    rw [sq]
    calc (U0_inv * Dm * P) * (U0_inv * Dm * P)
          = U0_inv * Dm * (P * U0_inv) * Dm * P := by simp only [mul_assoc]
      _ = U0_inv * Dm * U0_inv * (P * Dm) * P := by rw [hPU0_inv]; simp only [mul_assoc]
      _ = U0_inv * Dm * U0_inv * Dp * (P * P) := by rw [hPDm]; simp only [mul_assoc]
      _ = U0_inv * Dm * U0_inv * Dp := by rw [hP2, mul_one]
  have hSplitSum : W_split + W_split_inv = (2 * c_split) • (1 : R) := by
    have hsq : (W_single - W_single_inv) ^ 2 = W_split + W_split_inv - (2 : K) • (1 : R) := by
      rw [sq, sub_mul, mul_sub, mul_sub, ← sq, ← sq, hSingleSq, hSingleInvSq,
        hW_single_r, hW_single_l]
      module
    have heq : W_split + W_split_inv = (W_single - W_single_inv) ^ 2 + (2 : K) • (1 : R) := by
      rw [hsq]; abel
    rw [heq, hSingleDiffSq, ← add_smul]
    congr 1; dsimp only [c_split]; ring
  have hSplitPoly : W_split ^ 2 - (2 * c_split) • W_split + 1 = 0 := by
    have hmul : (W_split + W_split_inv) * W_split = (2 * c_split) • W_split := by
      rw [hSplitSum, smul_mul_assoc, one_mul]
    rw [add_mul, hW_split_l, ← sq] at hmul
    calc W_split ^ 2 - (2 * c_split) • W_split + 1 = (W_split ^ 2 + 1) - (2 * c_split) • W_split := by abel
      _ = (2 * c_split) • W_split - (2 * c_split) • W_split := by rw [hmul]
      _ = 0 := sub_self _
  have hSingleQuartic : W_single ^ 4 - (2 * c_split) • W_single ^ 2 + 1 = 0 := by
    have h4 : W_single ^ 4 = W_split ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hSingleSq]
    rw [h4, hSingleSq]; exact hSplitPoly
  have hPrimeConj : W_prime * U0 = U0 * W_single := by
    calc (P * U0 * Dp) * U0 = (P * U0) * Dp * U0 := by simp only [mul_assoc]
      _ = (U0 * P) * Dp * U0 := by rw [hPU0]
      _ = U0 * (P * Dp * U0) := by simp only [mul_assoc]
  have hW_prime_inv_eq : W_prime_inv = P * (Dp * U0_inv) := by
    calc Dm * U0_inv * P = Dm * (U0_inv * P) := by rw [mul_assoc]
      _ = Dm * (P * U0_inv) := by rw [hPU0_inv]
      _ = (Dm * P) * U0_inv := by rw [mul_assoc]
      _ = (P * Dp) * U0_inv := by rw [hPDp]
      _ = P * (Dp * U0_inv) := by rw [mul_assoc]
  have hPrimeDiff : W_prime - W_prime_inv = (2 * ct) • (P * X) := by
    have h1 : W_prime = P * (U0 * Dp) := by simp only [W_prime, mul_assoc]
    have hsub : U0 * Dp - Dp * U0_inv = (2 * ct) • X := by
      change (c0 • (1 : R) + X) * (ct • 1 + st • G) - (ct • 1 + st • G) * (c0 • 1 - X) = (2 * ct) • X
      simp only [add_mul, mul_add, mul_sub, smul_add, smul_mul_assoc, mul_smul_comm,
        smul_smul, one_mul, mul_one, hXG, smul_neg]
      rw [show c0 * ct = ct * c0 from mul_comm c0 ct, show c0 * st = st * c0 from mul_comm c0 st]
      module
    rw [h1, hW_prime_inv_eq, ← mul_sub, hsub, mul_smul_comm]
  have hPrimeSum : W_prime + W_prime_inv =
      (2 * c0 * ct) • P + (2 * c0 * st) • (P * G) - (2 * st) • (P * (G * X)) := by
    have h1 : W_prime = P * (U0 * Dp) := by simp only [W_prime, mul_assoc]
    have hadd : U0 * Dp + Dp * U0_inv =
        (2 * c0 * ct) • (1 : R) + (2 * c0 * st) • G - (2 * st) • (G * X) := by
      change (c0 • (1 : R) + X) * (ct • 1 + st • G) + (ct • 1 + st • G) * (c0 • 1 - X) =
        (2 * c0 * ct) • 1 + (2 * c0 * st) • G - (2 * st) • (G * X)
      simp only [add_mul, mul_add, mul_sub, smul_add, smul_mul_assoc, mul_smul_comm,
        smul_smul, one_mul, mul_one, hXG, smul_neg]
      rw [show ct * c0 = c0 * ct from mul_comm ct c0, show st * c0 = c0 * st from mul_comm st c0]
      module
    rw [h1, hW_prime_inv_eq, ← mul_add, hadd]
    simp only [mul_sub, mul_add, mul_smul_comm, mul_one]
  have hHF1 : G * (W_prime + W_prime_inv) + (W_prime + W_prime_inv) * G = (-4 * st) • (P * X) := by
    have hGP_sum : G * P + P * G = 0 := by rw [hGP]; abel
    have hGPG_sum : G * (P * G) + (P * G) * G = 0 := by
      calc G * (P * G) + (P * G) * G = (G * P) * G + P * (G * G) := by simp only [mul_assoc]
        _ = (-(P * G)) * G + P * (-1) := by rw [hGP, hG2]
        _ = -(P * (G * G)) - P := by simp only [neg_mul, mul_neg, mul_one, mul_assoc, sub_eq_add_neg]
        _ = 0 := by rw [hG2, mul_neg, mul_one, neg_neg]; abel
    have hGPGX_sum : G * (P * (G * X)) + (P * (G * X)) * G = (2 : K) • (P * X) := by
      have ht1 : G * (P * (G * X)) = P * X := by
        calc G * (P * (G * X)) = (G * P) * (G * X) := by simp only [mul_assoc]
          _ = (-(P * G)) * (G * X) := by rw [hGP]
          _ = -(P * (G * G) * X) := by simp only [neg_mul, mul_assoc]
          _ = P * X := by rw [hG2]; simp only [mul_neg, mul_one, neg_mul, neg_neg]
      have ht2 : (P * (G * X)) * G = P * X := by
        calc (P * (G * X)) * G = P * (G * (X * G)) := by simp only [mul_assoc]
          _ = P * (G * (-(G * X))) := by rw [hXG]
          _ = -(P * ((G * G) * X)) := by simp only [mul_neg, mul_assoc]
          _ = P * X := by rw [hG2]; simp only [neg_mul, one_mul, mul_neg, neg_neg]
      rw [ht1, ht2]; module
    rw [hPrimeSum]
    simp only [mul_sub, mul_add, sub_mul, add_mul, mul_smul_comm, smul_mul_assoc]
    calc
      (2 * c0 * ct) • (G * P) + (2 * c0 * st) • (G * (P * G)) - (2 * st) • (G * (P * (G * X))) +
          ((2 * c0 * ct) • (P * G) + (2 * c0 * st) • ((P * G) * G) - (2 * st) • ((P * (G * X)) * G))
          = (2 * c0 * ct) • (G * P + P * G) + (2 * c0 * st) • (G * (P * G) + (P * G) * G) -
              (2 * st) • (G * (P * (G * X)) + (P * (G * X)) * G) := by module
      _ = -((2 * st) • ((2 : K) • (P * X))) := by
            rw [hGP_sum, hGPG_sum, hGPGX_sum, smul_zero, smul_zero, add_zero, zero_sub]
      _ = (-4 * st) • (P * X) := by
            rw [smul_smul, ← neg_smul]; congr 1; ring
  have hHF2 : ct • (G * (W_prime + W_prime_inv) + (W_prime + W_prime_inv) * G) =
      (-2 * st) • (W_prime - W_prime_inv) := by
    rw [hHF1, hPrimeDiff, smul_smul, smul_smul]; congr 1; ring
  exact ⟨⟨hU0_r, hU0_l⟩, ⟨hD_r, hD_l⟩, ⟨hW_naive_r, hW_naive_l⟩,
    ⟨hW_single_r, hW_single_l⟩, ⟨hW_split_r, hW_split_l⟩, ⟨hW_prime_r, hW_prime_l⟩,
    hNaiveSum, hNaivePoly, hSingleDiff, hSingleDiffSq,
    hSingleSq, hSplitSum, hSplitPoly, hSingleQuartic,
    hPrimeConj, hPrimeDiff, hHF1, hHF2⟩

/-- **Theorem 5 (Chiral Walk Free Step `U_0 = F_h * S_m * F_h` & Interleaved Naive `W_naive`):**
Reduces any anticommuting mass-and-move chiral step `F_h * S_m * F_h` to `c0 • 1 + X` with
`X^2 = -(1 - c0^2) • 1`, and proves that the interleaved naive dwell step `F_h * D_p * F_h * S_m`
from `sims/run1584/run.py` ALSO obeys `W_naive_inter + W_naive_inter_inv = (2 * ct * c0) • 1`
(repulsive `cos E = cos(theta) * cos E_0`). -/
theorem universal_chiral_walk_step_and_interleaved_naive
    (cm sm ck sk ct st : K) (A B G P : R)
    (hm : cm ^ 2 + sm ^ 2 = 1)
    (hk : ck ^ 2 + sk ^ 2 = 1)
    (ht : ct ^ 2 + st ^ 2 = 1)
    (hA2 : A * A = -1) (hB2 : B * B = -1) (hAB : A * B = -(B * A))
    (hG2 : G * G = -1) (hGA : G * A = -(A * G)) (hGB : G * B = -(B * G))
    (hPA : P * A = A * P) (hPB : P * B = B * P) :
    let Fh : R := cm • 1 + sm • A
    let Fhm : R := cm • 1 - sm • A
    let Sm : R := ck • 1 + sk • B
    let Smm : R := ck • 1 - sk • B
    let Dp : R := ct • 1 + st • G
    let Dm : R := ct • 1 - st • G
    let c0 : K := (cm ^ 2 - sm ^ 2) * ck
    let X : R := (2 * cm * sm * ck) • A + sk • B
    let W_naive_inter : R := Fh * Dp * Fh * Sm
    let W_naive_inter_inv : R := Smm * Fhm * Dm * Fhm
    Fh * Sm * Fh = c0 • 1 + X ∧
    X * X = -(1 - c0 ^ 2) • (1 : R) ∧
    G * X = -(X * G) ∧
    P * X = X * P ∧
    (W_naive_inter * W_naive_inter_inv = 1 ∧ W_naive_inter_inv * W_naive_inter = 1) ∧
    W_naive_inter + W_naive_inter_inv = (2 * ct * c0) • (1 : R) ∧
    W_naive_inter ^ 2 - (2 * ct * c0) • W_naive_inter + 1 = 0 := by
  intro Fh Fhm Sm Smm Dp Dm c0 X W_naive_inter W_naive_inter_inv
  have hBA : B * A = -(A * B) := by rw [hAB, neg_neg]
  have hAG : A * G = -(G * A) := by rw [hGA, neg_neg]
  have hBG : B * G = -(G * B) := by rw [hGB, neg_neg]
  have hF_r : Fh * Fhm = 1 := by
    change (cm • (1 : R) + sm • A) * (cm • 1 - sm • A) = 1
    simp only [add_mul, mul_sub, smul_add, smul_mul_assoc, mul_smul_comm, smul_smul, one_mul, mul_one, hA2, smul_neg]
    have hc : cm * cm + sm * sm = 1 := by linear_combination hm
    rw [show sm * cm = cm * sm from mul_comm sm cm]
    conv_rhs => rw [← one_smul K (1 : R), ← hc]
    module
  have hF_l : Fhm * Fh = 1 := by
    change (cm • (1 : R) - sm • A) * (cm • 1 + sm • A) = 1
    simp only [sub_mul, mul_add, smul_sub, smul_mul_assoc, mul_smul_comm, smul_smul, one_mul, mul_one, hA2, smul_neg]
    have hc : cm * cm + sm * sm = 1 := by linear_combination hm
    rw [show sm * cm = cm * sm from mul_comm sm cm]
    conv_rhs => rw [← one_smul K (1 : R), ← hc]
    module
  have hS_r : Sm * Smm = 1 := by
    change (ck • (1 : R) + sk • B) * (ck • 1 - sk • B) = 1
    simp only [add_mul, mul_sub, smul_add, smul_mul_assoc, mul_smul_comm, smul_smul, one_mul, mul_one, hB2, smul_neg]
    have hc : ck * ck + sk * sk = 1 := by linear_combination hk
    rw [show sk * ck = ck * sk from mul_comm sk ck]
    conv_rhs => rw [← one_smul K (1 : R), ← hc]
    module
  have hS_l : Smm * Sm = 1 := by
    change (ck • (1 : R) - sk • B) * (ck • 1 + sk • B) = 1
    simp only [sub_mul, mul_add, smul_sub, smul_mul_assoc, mul_smul_comm, smul_smul, one_mul, mul_one, hB2, smul_neg]
    have hc : ck * ck + sk * sk = 1 := by linear_combination hk
    rw [show sk * ck = ck * sk from mul_comm sk ck]
    conv_rhs => rw [← one_smul K (1 : R), ← hc]
    module
  have hD_r : Dp * Dm = 1 := by
    change (ct • (1 : R) + st • G) * (ct • 1 - st • G) = 1
    simp only [add_mul, mul_sub, smul_add, smul_mul_assoc, mul_smul_comm, smul_smul, one_mul, mul_one, hG2, smul_neg]
    have hc : ct * ct + st * st = 1 := by linear_combination ht
    rw [show st * ct = ct * st from mul_comm st ct]
    conv_rhs => rw [← one_smul K (1 : R), ← hc]
    module
  have hD_l : Dm * Dp = 1 := by
    change (ct • (1 : R) - st • G) * (ct • 1 + st • G) = 1
    simp only [sub_mul, mul_add, smul_sub, smul_mul_assoc, mul_smul_comm, smul_smul, one_mul, mul_one, hG2, smul_neg]
    have hc : ct * ct + st * st = 1 := by linear_combination ht
    rw [show st * ct = ct * st from mul_comm st ct]
    conv_rhs => rw [← one_smul K (1 : R), ← hc]
    module
  have hFhB : Fh * B * Fh = B := by
    have h1 : Fh * B = B * Fhm := by
      change (cm • (1 : R) + sm • A) * B = B * (cm • 1 - sm • A)
      simp only [add_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hAB, smul_neg]
      module
    rw [h1, mul_assoc, hF_l, mul_one]
  have hFhG : Fh * G * Fh = G := by
    have h1 : Fh * G = G * Fhm := by
      change (cm • (1 : R) + sm • A) * G = G * (cm • 1 - sm • A)
      simp only [add_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hAG, smul_neg]
      module
    rw [h1, mul_assoc, hF_l, mul_one]
  have hFhmG : Fhm * G * Fhm = G := by
    have h1 : Fhm * G = G * Fh := by
      change (cm • (1 : R) - sm • A) * G = G * (cm • 1 + sm • A)
      simp only [sub_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hAG, smul_neg]
      module
    rw [h1, mul_assoc, hF_r, mul_one]
  have hFhSq : Fh * Fh = (cm ^ 2 - sm ^ 2) • (1 : R) + (2 * cm * sm) • A := by
    change (cm • (1 : R) + sm • A) * (cm • 1 + sm • A) = (cm ^ 2 - sm ^ 2) • 1 + (2 * cm * sm) • A
    simp only [add_mul, mul_add, smul_add, smul_mul_assoc, mul_smul_comm, smul_smul, one_mul, mul_one, hA2]
    have h1 : cm * cm - sm * sm = cm ^ 2 - sm ^ 2 := by ring
    have h2 : cm * sm + sm * cm = 2 * cm * sm := by ring
    calc (cm * cm) • (1 : R) + (cm * sm) • A + ((sm * cm) • A + (sm * sm) • (-1 : R))
        = (cm * cm - sm * sm) • (1 : R) + (cm * sm + sm * cm) • A := by module
      _ = (cm ^ 2 - sm ^ 2) • (1 : R) + (2 * cm * sm) • A := by rw [h1, h2]
  have hFhmSq : Fhm * Fhm = (cm ^ 2 - sm ^ 2) • (1 : R) - (2 * cm * sm) • A := by
    change (cm • (1 : R) - sm • A) * (cm • 1 - sm • A) = (cm ^ 2 - sm ^ 2) • 1 - (2 * cm * sm) • A
    simp only [sub_mul, mul_sub, smul_sub, smul_mul_assoc, mul_smul_comm, smul_smul, one_mul, mul_one, hA2]
    have h1 : cm * cm - sm * sm = cm ^ 2 - sm ^ 2 := by ring
    have h2 : cm * sm + sm * cm = 2 * cm * sm := by ring
    calc (cm * cm) • (1 : R) - (cm * sm) • A - ((sm * cm) • A - (sm * sm) • (-1 : R))
        = (cm * cm - sm * sm) • (1 : R) - (cm * sm + sm * cm) • A := by module
      _ = (cm ^ 2 - sm ^ 2) • (1 : R) - (2 * cm * sm) • A := by rw [h1, h2]
  have hU0 : Fh * Sm * Fh = c0 • 1 + X := by
    change Fh * (ck • (1 : R) + sk • B) * Fh = c0 • 1 + X
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, hFhB, hFhSq]
    dsimp only [c0, X]
    simp only [smul_add, smul_smul]
    rw [show ck * (cm ^ 2 - sm ^ 2) = (cm ^ 2 - sm ^ 2) * ck from mul_comm _ _,
      show ck * (2 * cm * sm) = 2 * cm * sm * ck from by ring, add_assoc]
  have hX2 : X * X = -(1 - c0 ^ 2) • (1 : R) := by
    dsimp only [X, c0]
    simp only [add_mul, mul_add, smul_add, smul_mul_assoc, mul_smul_comm,
      smul_smul, hA2, hB2, hBA, smul_neg]
    have hcoeff : 1 - ((cm ^ 2 - sm ^ 2) * ck) ^ 2 = (2 * cm * sm * ck) * (2 * cm * sm * ck) + sk * sk := by
      linear_combination -(((cm ^ 2 + sm ^ 2) + 1) * ck ^ 2 * hm + hk)
    rw [show sk * (2 * cm * sm * ck) = 2 * cm * sm * ck * sk from mul_comm _ _, hcoeff]
    module
  have hGX : G * X = -(X * G) := by
    dsimp only [X]
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, hGA, hGB, smul_neg, neg_add]
  have hPX : P * X = X * P := by
    dsimp only [X]
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, hPA, hPB]
  have hWi_r : W_naive_inter * W_naive_inter_inv = 1 := by
    calc (Fh * Dp * Fh * Sm) * (Smm * Fhm * Dm * Fhm)
          = Fh * Dp * Fh * (Sm * Smm) * Fhm * Dm * Fhm := by simp only [mul_assoc]
      _ = Fh * Dp * (Fh * Fhm) * Dm * Fhm := by rw [hS_r, mul_one]; simp only [mul_assoc]
      _ = Fh * (Dp * Dm) * Fhm := by rw [hF_r, mul_one]; simp only [mul_assoc]
      _ = 1 := by rw [hD_r, mul_one, hF_r]
  have hWi_l : W_naive_inter_inv * W_naive_inter = 1 := by
    calc (Smm * Fhm * Dm * Fhm) * (Fh * Dp * Fh * Sm)
          = Smm * Fhm * Dm * (Fhm * Fh) * Dp * Fh * Sm := by simp only [mul_assoc]
      _ = Smm * Fhm * (Dm * Dp) * Fh * Sm := by rw [hF_l, mul_one]; simp only [mul_assoc]
      _ = Smm * (Fhm * Fh) * Sm := by rw [hD_l, mul_one]; simp only [mul_assoc]
      _ = 1 := by rw [hF_l, mul_one, hS_l]
  have hWi_sum : W_naive_inter + W_naive_inter_inv = (2 * ct * c0) • (1 : R) := by
    let c2 : K := cm ^ 2 - sm ^ 2
    let s2 : K := 2 * cm * sm
    have hFDF : Fh * Dp * Fh = (ct * c2) • (1 : R) + (ct * s2) • A + st • G := by
      change Fh * (ct • (1 : R) + st • G) * Fh = _
      simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, hFhG, hFhSq, smul_add, smul_smul]
      rfl
    have hFDFm : Fhm * Dm * Fhm = (ct * c2) • (1 : R) - (ct * s2) • A - st • G := by
      change Fhm * (ct • (1 : R) - st • G) * Fhm = _
      simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, hFhmG, hFhmSq, smul_sub, smul_smul]
      dsimp only [c2, s2]; rw [mul_sub]
    have h1 : W_naive_inter = (Fh * Dp * Fh) * Sm := rfl
    have h2 : W_naive_inter_inv = Smm * (Fhm * Dm * Fhm) := by simp only [W_naive_inter_inv, mul_assoc]
    rw [h1, h2, hFDF, hFDFm]
    change ((ct * c2) • (1 : R) + (ct * s2) • A + st • G) * (ck • 1 + sk • B) +
        (ck • 1 - sk • B) * ((ct * c2) • 1 - (ct * s2) • A - st • G) =
      (2 * ct * (c2 * ck)) • 1
    simp only [add_mul, mul_add, sub_mul, mul_sub, smul_add, smul_sub, smul_mul_assoc, mul_smul_comm,
      smul_smul, one_mul, mul_one, hBA, hBG, smul_neg]
    have hc1 : 2 * ct * (c2 * ck) = ct * c2 * ck + ck * (ct * c2) := by ring
    have hc2 : ck * (ct * s2) = ct * s2 * ck := by ring
    have hc3 : ck * st = st * ck := mul_comm ck st
    have hc4 : sk * (ct * c2) = ct * c2 * sk := mul_comm _ _
    have hc5 : sk * (ct * s2) = ct * s2 * sk := mul_comm _ _
    have hc6 : sk * st = st * sk := mul_comm sk st
    rw [hc1, hc2, hc3, hc4, hc5, hc6]
    module
  have hWi_poly : W_naive_inter ^ 2 - (2 * ct * c0) • W_naive_inter + 1 = 0 := by
    have hmul : (W_naive_inter + W_naive_inter_inv) * W_naive_inter = (2 * ct * c0) • W_naive_inter := by
      rw [hWi_sum, smul_mul_assoc, one_mul]
    rw [add_mul, hWi_l, ← sq] at hmul
    calc W_naive_inter ^ 2 - (2 * ct * c0) • W_naive_inter + 1
          = (W_naive_inter ^ 2 + 1) - (2 * ct * c0) • W_naive_inter := by abel
      _ = (2 * ct * c0) • W_naive_inter - (2 * ct * c0) • W_naive_inter := by rw [hmul]
      _ = 0 := sub_self _
  exact ⟨hU0, hX2, hGX, hPX, ⟨hWi_r, hWi_l⟩, hWi_sum, hWi_poly⟩

end UniversalDwellRing

private lemma cexp_neg_add_pos (E : ℝ) :
    Complex.exp (-(E : ℂ) * Complex.I) + Complex.exp ((E : ℂ) * Complex.I) =
      (2 * Real.cos E : ℂ) := by
  have h1 : -(E : ℂ) * Complex.I = ((-E : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h1, Complex.exp_mul_I, Complex.exp_mul_I]
  have hcos : Complex.cos ((-E : ℝ) : ℂ) = Complex.cos (E : ℂ) := by
    rw [Complex.ofReal_neg, Complex.cos_neg]
  have hsin : Complex.sin ((-E : ℝ) : ℂ) = -Complex.sin (E : ℂ) := by
    rw [Complex.ofReal_neg, Complex.sin_neg]
  rw [hcos, hsin, ← Complex.ofReal_cos]
  push_cast; ring

private lemma cexp_neg_sub_pos (E : ℝ) :
    Complex.exp (-(E : ℂ) * Complex.I) - Complex.exp ((E : ℂ) * Complex.I) =
      -(2 : ℂ) * Complex.I * (Real.sin E : ℂ) := by
  have h1 : -(E : ℂ) * Complex.I = ((-E : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h1, Complex.exp_mul_I, Complex.exp_mul_I]
  have hcos : Complex.cos ((-E : ℝ) : ℂ) = Complex.cos (E : ℂ) := by
    rw [Complex.ofReal_neg, Complex.cos_neg]
  have hsin : Complex.sin ((-E : ℝ) : ℂ) = -Complex.sin (E : ℂ) := by
    rw [Complex.ofReal_neg, Complex.sin_neg]
  rw [hcos, hsin, ← Complex.ofReal_sin]
  push_cast; ring

private lemma inv_mulVec_of_eig {n : ℕ} {M M_inv : Matrix (Fin n) (Fin n) ℂ}
    (hinv : M_inv * M = 1) (E : ℝ) {v : Fin n → ℂ}
    (heig : M *ᵥ v = Complex.exp (-(E : ℂ) * Complex.I) • v) :
    M_inv *ᵥ v = Complex.exp ((E : ℂ) * Complex.I) • v := by
  have h1 : M_inv *ᵥ (M *ᵥ v) = v := by rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
  rw [heig, Matrix.mulVec_smul] at h1
  have h2 := congrArg (fun w => Complex.exp ((E : ℂ) * Complex.I) • w) h1
  rw [smul_smul, ← Complex.exp_add] at h2
  have hz : (E : ℂ) * Complex.I + -(E : ℂ) * Complex.I = 0 := by ring
  rw [hz, Complex.exp_zero, one_smul] at h2
  exact h2

private lemma star_conjTranspose_mulVec_dot {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (φ w : Fin n → ℂ) :
    star φ ⬝ᵥ (A *ᵥ w) = star (Aᴴ *ᵥ φ) ⬝ᵥ w := by
  simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply,
    Finset.mul_sum, Finset.sum_mul, star_sum, star_mul', star_star]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring

/-- **Theorem 6 (Universal Eigenvalue Dispersion Laws & Zero-Derivative Algebraic `ReadMustWrite` Source Law):**
Over `ℂ`, translates Theorem 4 directly into exact eigenvalue dispersion laws (`cos E = cos θ cos E_0`
for repulsive `W_naive`, `sin^2 E = (cos θ sin E_0)^2` for attractive `W_single`,
`cos E = 1 - 2 (cos θ sin E_0)^2` & `sin^2(E/2) = (cos θ sin E_0)^2` for `W_split`) AND the
zero-derivative algebraic source law `(cos θ / sin θ) ⟨φ | -i G | φ⟩ = tan E` explaining Trial #12 P7. -/
theorem universal_dwell_eigenvalue_dispersion_and_source
    {n : ℕ} (θ E0 E : ℝ) (X G P : Matrix (Fin n) (Fin n) ℂ)
    (hX2 : X * X = (-(Real.sin E0 ^ 2 : ℝ) : ℂ) • 1)
    (hG2 : G * G = -1) (hP2 : P * P = 1)
    (hGX : G * X = -(X * G)) (hPX : P * X = X * P) (hPG : P * G = -(G * P)) :
    let U0 : Matrix (Fin n) (Fin n) ℂ := (Real.cos E0 : ℂ) • 1 + X
    let Dp : Matrix (Fin n) (Fin n) ℂ := (Real.cos θ : ℂ) • 1 + (Real.sin θ : ℂ) • G
    let Dm : Matrix (Fin n) (Fin n) ℂ := (Real.cos θ : ℂ) • 1 - (Real.sin θ : ℂ) • G
    let W_naive := Dp * U0
    let W_single := P * Dp * U0
    let W_split := Dm * U0 * Dp * U0
    let W_prime := P * U0 * Dp
    (∀ v : Fin n → ℂ, v ≠ 0 →
      W_naive *ᵥ v = Complex.exp (-(E : ℂ) * Complex.I) • v →
      Real.cos E = Real.cos θ * Real.cos E0) ∧
    (∀ v : Fin n → ℂ, v ≠ 0 →
      W_single *ᵥ v = Complex.exp (-(E : ℂ) * Complex.I) • v →
      Real.sin E ^ 2 = (Real.cos θ * Real.sin E0) ^ 2) ∧
    (∀ v : Fin n → ℂ, v ≠ 0 →
      W_split *ᵥ v = Complex.exp (-(E : ℂ) * Complex.I) • v →
      Real.cos E = 1 - 2 * (Real.cos θ * Real.sin E0) ^ 2 ∧
      Real.sin (E / 2) ^ 2 = (Real.cos θ * Real.sin E0) ^ 2) ∧
    (Xᴴ = -X → Gᴴ = -G → Pᴴ = P →
      ∀ φ : Fin n → ℂ,
      W_prime *ᵥ φ = Complex.exp (-(E : ℂ) * Complex.I) • φ →
      ((Real.cos θ * Real.cos E : ℝ) : ℂ) * (star φ ⬝ᵥ ((-Complex.I) • (G *ᵥ φ))) =
        ((Real.sin θ * Real.sin E : ℝ) : ℂ) * (star φ ⬝ᵥ φ)) ∧
    (Xᴴ = -X → Gᴴ = -G → Pᴴ = P →
      Real.sin θ ≠ 0 → Real.cos E ≠ 0 →
      ∀ φ : Fin n → ℂ, star φ ⬝ᵥ φ = 1 →
      W_prime *ᵥ φ = Complex.exp (-(E : ℂ) * Complex.I) • φ →
      ((Real.cos θ / Real.sin θ : ℝ) : ℂ) * (star φ ⬝ᵥ ((-Complex.I) • (G *ᵥ φ))) =
        (Real.tan E : ℂ)) := by
  intro U0 Dp Dm W_naive W_single W_split W_prime
  have hctst : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq θ
  have h1mc0 : (1 : ℂ) - (Real.cos E0 : ℂ) ^ 2 = (Real.sin E0 : ℂ) ^ 2 := by
    have h : (Real.cos E0 : ℂ) ^ 2 + (Real.sin E0 : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq E0
    linear_combination -h
  have hX2' : X * X = -((1 : ℂ) - (Real.cos E0 : ℂ) ^ 2) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    rw [h1mc0]; simpa [Complex.ofReal_neg, Complex.ofReal_pow] using hX2
  have hRing := universal_dwell_ring_identities (K := ℂ) (R := Matrix (Fin n) (Fin n) ℂ)
    (Real.cos E0 : ℂ) (Real.cos θ : ℂ) (Real.sin θ : ℂ) X G P
    hctst hX2' hG2 hP2 hGX hPX hPG
  have hNaive_inv := hRing.2.2.1.2
  have hSingle_inv := hRing.2.2.2.1.2
  have hSplit_inv := hRing.2.2.2.2.1.2
  have hPrime_inv := hRing.2.2.2.2.2.1.2
  have hNaiveSum := hRing.2.2.2.2.2.2.1
  have hSingleDiffSq := hRing.2.2.2.2.2.2.2.2.2.1
  have hSplitSum := hRing.2.2.2.2.2.2.2.2.2.2.2.1
  have hHF2 := hRing.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hHF_proof : Xᴴ = -X → Gᴴ = -G → Pᴴ = P →
      ∀ φ : Fin n → ℂ,
      W_prime *ᵥ φ = Complex.exp (-(E : ℂ) * Complex.I) • φ →
      ((Real.cos θ * Real.cos E : ℝ) : ℂ) * (star φ ⬝ᵥ ((-Complex.I) • (G *ᵥ φ))) =
        ((Real.sin θ * Real.sin E : ℝ) : ℂ) * (star φ ⬝ᵥ φ) := by
    intro hXh hGh hPh φ hφ
    let U0_inv : Matrix (Fin n) (Fin n) ℂ := (Real.cos E0 : ℂ) • 1 - X
    let W_prime_inv : Matrix (Fin n) (Fin n) ℂ := Dm * U0_inv * P
    have hφ_inv : W_prime_inv *ᵥ φ = Complex.exp ((E : ℂ) * Complex.I) • φ :=
      inv_mulVec_of_eig hPrime_inv E hφ
    have hU0h : U0ᴴ = U0_inv := by
      dsimp only [U0, U0_inv]
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hXh,
        Complex.star_def, Complex.conj_ofReal, sub_eq_add_neg]
    have hDph : Dpᴴ = Dm := by
      dsimp only [Dp, Dm]
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_one, hGh, Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal,
        smul_neg, sub_eq_add_neg]
    have hWph : W_primeᴴ = W_prime_inv := by
      dsimp only [W_prime, W_prime_inv]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hDph, hU0h, hPh, mul_assoc]
    have hSumH : (W_prime + W_prime_inv)ᴴ = W_prime + W_prime_inv := by
      rw [Matrix.conjTranspose_add, hWph, ← hWph, Matrix.conjTranspose_conjTranspose, add_comm]
    have hSumEig : (W_prime + W_prime_inv) *ᵥ φ = (2 * Real.cos E : ℂ) • φ := by
      rw [Matrix.add_mulVec, hφ, hφ_inv, ← add_smul, cexp_neg_add_pos]
    have hDiffEig : (W_prime - W_prime_inv) *ᵥ φ = (-(2 : ℂ) * Complex.I * (Real.sin E : ℂ)) • φ := by
      rw [Matrix.sub_mulVec, hφ, hφ_inv, ← sub_smul, cexp_neg_sub_pos]
    have hdot := congrArg (fun M => star φ ⬝ᵥ (M *ᵥ φ)) hHF2
    rw [Matrix.smul_mulVec, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.smul_mulVec, hSumEig, hDiffEig, Matrix.mulVec_smul, dotProduct_smul, dotProduct_add,
      dotProduct_smul, dotProduct_smul, dotProduct_smul,
      star_conjTranspose_mulVec_dot (W_prime + W_prime_inv) φ (G *ᵥ φ), hSumH, hSumEig,
      star_smul, smul_dotProduct] at hdot
    have hstar2cos : star (2 * (Real.cos E : ℂ)) = (2 * (Real.cos E : ℂ)) := by
      rw [star_mul', star_ofNat, Complex.star_def, Complex.conj_ofReal]
    rw [hstar2cos] at hdot
    have hdot' : ((4 * Real.cos θ * Real.cos E : ℝ) : ℂ) * (star φ ⬝ᵥ (G *ᵥ φ)) =
        (4 : ℂ) * Complex.I * ((Real.sin θ * Real.sin E : ℝ) : ℂ) * (star φ ⬝ᵥ φ) := by
      simp only [smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_ofNat] at hdot ⊢
      linear_combination hdot
    have hscaled := congrArg (fun z : ℂ => (-Complex.I) * z) hdot'
    rw [dotProduct_smul, smul_eq_mul]
    have hI2 : (-Complex.I) * Complex.I = (1 : ℂ) := by
      rw [neg_mul, Complex.I_mul_I, neg_neg]
    have h4 : (4 : ℂ) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h4
    simp only [Complex.ofReal_mul, Complex.ofReal_ofNat] at hscaled ⊢
    linear_combination hscaled + 4 * (Real.sin θ : ℂ) * (Real.sin E : ℂ) * (star φ ⬝ᵥ φ) * hI2
  refine ⟨?_, ?_, ?_, hHF_proof, ?_⟩
  · intro v hv heig
    let U0_inv : Matrix (Fin n) (Fin n) ℂ := (Real.cos E0 : ℂ) • 1 - X
    let W_naive_inv : Matrix (Fin n) (Fin n) ℂ := U0_inv * Dm
    have hinv_v : W_naive_inv *ᵥ v = Complex.exp ((E : ℂ) * Complex.I) • v :=
      inv_mulVec_of_eig hNaive_inv E heig
    have h1 := congrArg (fun M => M *ᵥ v) hNaiveSum
    rw [Matrix.add_mulVec, heig, hinv_v, ← add_smul, cexp_neg_add_pos,
      Matrix.smul_mulVec, Matrix.one_mulVec] at h1
    have hsc := smul_left_injective ℂ hv h1
    have hsc' : ((2 * Real.cos E : ℝ) : ℂ) = ((2 * Real.cos θ * Real.cos E0 : ℝ) : ℂ) := by
      simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]; exact hsc
    have hR := Complex.ofReal_injective hsc'
    linarith
  · intro v hv heig
    let U0_inv : Matrix (Fin n) (Fin n) ℂ := (Real.cos E0 : ℂ) • 1 - X
    let W_single_inv : Matrix (Fin n) (Fin n) ℂ := U0_inv * Dm * P
    have hinv_v : W_single_inv *ᵥ v = Complex.exp ((E : ℂ) * Complex.I) • v :=
      inv_mulVec_of_eig hSingle_inv E heig
    have hdiff_v : (W_single - W_single_inv) *ᵥ v =
        (-(2 : ℂ) * Complex.I * (Real.sin E : ℂ)) • v := by
      rw [Matrix.sub_mulVec, heig, hinv_v, ← sub_smul, cexp_neg_sub_pos]
    have h1 := congrArg (fun M => M *ᵥ v) hSingleDiffSq
    rw [sq, ← Matrix.mulVec_mulVec, hdiff_v, Matrix.mulVec_smul, hdiff_v, smul_smul,
      Matrix.smul_mulVec, Matrix.one_mulVec, h1mc0] at h1
    have hsc := smul_left_injective ℂ hv h1
    have hsqI : (-(2 : ℂ) * Complex.I * (Real.sin E : ℂ)) *
        (-(2 : ℂ) * Complex.I * (Real.sin E : ℂ)) = ((-4 * Real.sin E ^ 2 : ℝ) : ℂ) := by
      simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_ofNat]
      ring_nf; rw [Complex.I_sq]; ring
    rw [hsqI] at hsc
    have hsc' : ((-4 * Real.sin E ^ 2 : ℝ) : ℂ) =
        ((-(4 * Real.cos θ ^ 2 * Real.sin E0 ^ 2) : ℝ) : ℂ) := by
      conv_rhs => simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_ofNat]
      exact hsc
    have hR := Complex.ofReal_injective hsc'
    linarith
  · intro v hv heig
    let U0_inv : Matrix (Fin n) (Fin n) ℂ := (Real.cos E0 : ℂ) • 1 - X
    let W_split_inv : Matrix (Fin n) (Fin n) ℂ := U0_inv * Dm * U0_inv * Dp
    have hinv_v : W_split_inv *ᵥ v = Complex.exp ((E : ℂ) * Complex.I) • v :=
      inv_mulVec_of_eig hSplit_inv E heig
    have h1 := congrArg (fun M => M *ᵥ v) hSplitSum
    rw [Matrix.add_mulVec, heig, hinv_v, ← add_smul, cexp_neg_add_pos,
      Matrix.smul_mulVec, Matrix.one_mulVec, h1mc0] at h1
    have hsc := smul_left_injective ℂ hv h1
    have hsc' : ((2 * Real.cos E : ℝ) : ℂ) =
        ((2 * (1 - 2 * Real.cos θ ^ 2 * Real.sin E0 ^ 2) : ℝ) : ℂ) := by
      simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_ofNat,
        Complex.ofReal_one]
      exact hsc
    have hR := Complex.ofReal_injective hsc'
    have hcos : Real.cos E = 1 - 2 * (Real.cos θ * Real.sin E0) ^ 2 := by
      rw [mul_pow]; linarith
    refine ⟨hcos, ?_⟩
    have hhalf : Real.cos E = 1 - 2 * Real.sin (E / 2) ^ 2 := by
      have h2 := Real.cos_two_mul' (E / 2)
      rw [show 2 * (E / 2) = E from by ring] at h2
      have hs := Real.cos_sq_add_sin_sq (E / 2)
      linarith
    linarith
  · intro hXh hGh hPh hst hce φ hnorm hφ
    have h4 := hHF_proof hXh hGh hPh φ hφ
    rw [hnorm, mul_one] at h4
    have hstC : (Real.sin θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hst
    have hceC : (Real.cos E : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hce
    rw [Real.tan_eq_sin_div_cos, Complex.ofReal_div, Complex.ofReal_div]
    rw [div_mul_eq_mul_div, div_eq_div_iff hstC hceC]
    push_cast at h4 ⊢
    linear_combination h4

/-- **Theorem 7 (Direct Crystal Instantiations: `16D` `100% REAL` `O(16)` Stationary Dwell & `32D` `E_{10}` `8`-Spatial Walk):**
1. Purely over `ℝ` (ZERO `ℂ`), the `16D` real dwell triplet (`M16_real, G_dwell16_real, P16_real`)
   generates an exact `O(16)` orthogonal split step `W_split_real` obeying
   `W_split_real * W_split_realᵀ = 1` and `W_split_real + W_split_realᵀ = 2(1 - 2(cos θ sin μ)^2) • 1`.
2. Over `ℂ`, for ANY `8D` unit vector `s : Fin 8 → ℝ` (`∑ s_a^2 = 1`), the `32D` `E_{10}`
   operators `A32 = -i M32`, `B32 = -i ∑ s_a gamma32 a`, `G32 = G_dwell32`, `P32` satisfy ALL
   hypotheses of Theorem 5 (`A^2 = B^2 = G^2 = -1`, pairwise anticommutation, `P^2 = 1`,
   `P` commuting with `A, B` and anticommuting with `G`). -/
theorem crystal_dwell_16D_real_and_32D_instantiation (μ θ : ℝ) (s : Fin 8 → ℝ)
    (hs : ∑ a : Fin 8, (s a) ^ 2 = 1) :
    let MR : Matrix (Fin 16) (Fin 16) ℝ := M16_real.map Int.cast
    let GR : Matrix (Fin 16) (Fin 16) ℝ := G_dwell16_real.map Int.cast
    let U0R : Matrix (Fin 16) (Fin 16) ℝ := Real.cos μ • 1 + Real.sin μ • MR
    let DpR : Matrix (Fin 16) (Fin 16) ℝ := Real.cos θ • 1 + Real.sin θ • GR
    let DmR : Matrix (Fin 16) (Fin 16) ℝ := Real.cos θ • 1 - Real.sin θ • GR
    let WsplitR : Matrix (Fin 16) (Fin 16) ℝ := DmR * U0R * DpR * U0R
    let A32 : Matrix (Fin 32) (Fin 32) ℂ := (-Complex.I) • M32.map Int.cast
    let B32 : Matrix (Fin 32) (Fin 32) ℂ :=
      (-Complex.I) • ∑ a : Fin 8, (s a : ℂ) • (gamma32 a).map Int.cast
    let G32 : Matrix (Fin 32) (Fin 32) ℂ := G_dwell32.map Int.cast
    let P32C : Matrix (Fin 32) (Fin 32) ℂ := P32.map Int.cast
    (WsplitR * WsplitRᵀ = 1 ∧ WsplitRᵀ * WsplitR = 1 ∧
      WsplitR + WsplitRᵀ = (2 * (1 - 2 * (Real.cos θ * Real.sin μ) ^ 2)) • (1 : Matrix (Fin 16) (Fin 16) ℝ)) ∧
    (A32 * A32 = -1 ∧ B32 * B32 = -1 ∧ A32 * B32 = -(B32 * A32) ∧
      G32 * G32 = -1 ∧ G32 * A32 = -(A32 * G32) ∧ G32 * B32 = -(B32 * G32) ∧
      P32C * P32C = 1 ∧ P32C * A32 = A32 * P32C ∧ P32C * B32 = B32 * P32C ∧
      P32C * G32 = -(G32 * P32C)) := by
  intro MR GR U0R DpR DmR WsplitR A32 B32 G32 P32C
  let PR : Matrix (Fin 16) (Fin 16) ℝ := P16_real.map Int.cast
  obtain ⟨h16_Mtr, h16_Msq, h16_Gtr, h16_Gsq, _, h16_Psq, h16_MG, _, _, _, h16_PM, h16_PG, _⟩ :=
    dwell16_real_triplet_algebra
  obtain ⟨_, h32_cl, _, h32_Gsq, _, h32_Msq, _, h32_Psq, h32_GM, h32_Gg, h32_Mg, h32_Pg, h32_PM, h32_PG, _⟩ :=
    dwell32_E10_all8_spatial_algebra
  have hmapR16_mul : ∀ A B : Matrix (Fin 16) (Fin 16) ℤ,
      A.map (Int.cast : ℤ → ℝ) * B.map Int.cast = (A * B).map Int.cast := fun A B => by
    ext i j; simp [Matrix.mul_apply]
  have hmapR16_one : (1 : Matrix (Fin 16) (Fin 16) ℤ).map (Int.cast : ℤ → ℝ) = 1 := by
    ext i j; simp [Matrix.one_apply]
  have hmapR16_neg : ∀ A : Matrix (Fin 16) (Fin 16) ℤ,
      (-A).map (Int.cast : ℤ → ℝ) = -(A.map Int.cast) := fun A => by ext i j; simp
  have hmapR16_tr : ∀ A : Matrix (Fin 16) (Fin 16) ℤ,
      (A.map (Int.cast : ℤ → ℝ))ᵀ = Aᵀ.map Int.cast := fun A => by ext i j; simp
  have hmapC32_mul : ∀ A B : Matrix (Fin 32) (Fin 32) ℤ,
      A.map (Int.cast : ℤ → ℂ) * B.map Int.cast = (A * B).map Int.cast := fun A B => by
    ext i j; simp [Matrix.mul_apply]
  have hmapC32_one : (1 : Matrix (Fin 32) (Fin 32) ℤ).map (Int.cast : ℤ → ℂ) = 1 := by
    ext i j; simp [Matrix.one_apply]
  have hmapC32_neg : ∀ A : Matrix (Fin 32) (Fin 32) ℤ,
      (-A).map (Int.cast : ℤ → ℂ) = -(A.map Int.cast) := fun A => by ext i j; simp
  have hmapC32_add : ∀ A B : Matrix (Fin 32) (Fin 32) ℤ,
      (A + B).map (Int.cast : ℤ → ℂ) = A.map Int.cast + B.map Int.cast := fun A B => by ext i j; simp
  have hmapC32_smul : ∀ (c : ℤ) (A : Matrix (Fin 32) (Fin 32) ℤ),
      (c • A).map (Int.cast : ℤ → ℂ) = (c : ℂ) • A.map Int.cast := fun c A => by
    ext i j; simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul]
  refine ⟨?_, ?_⟩
  · have hMR2 : MR * MR = -1 := by rw [hmapR16_mul, h16_Msq, hmapR16_neg, hmapR16_one]
    have hGR2 : GR * GR = -1 := by rw [hmapR16_mul, h16_Gsq, hmapR16_neg, hmapR16_one]
    have hPR2 : PR * PR = 1 := by rw [hmapR16_mul, h16_Psq, hmapR16_one]
    have hMG : MR * GR = -(GR * MR) := by
      rw [hmapR16_mul, hmapR16_mul, ← hmapR16_neg, h16_MG]
    have hGM : GR * MR = -(MR * GR) := by rw [hMG, neg_neg]
    have hPM : PR * MR = MR * PR := by
      rw [hmapR16_mul, hmapR16_mul, h16_PM]
    have hPG : PR * GR = -(GR * PR) := by
      rw [hmapR16_mul, hmapR16_mul, ← hmapR16_neg, h16_PG]
    have hX2 : (Real.sin μ • MR) * (Real.sin μ • MR) =
        -(1 - Real.cos μ ^ 2) • (1 : Matrix (Fin 16) (Fin 16) ℝ) := by
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, hMR2, smul_neg, ← neg_smul]
      congr 1; linear_combination -Real.cos_sq_add_sin_sq μ
    have hGX : GR * (Real.sin μ • MR) = -((Real.sin μ • MR) * GR) := by
      rw [mul_smul_comm, smul_mul_assoc, hGM, smul_neg]
    have hPX : PR * (Real.sin μ • MR) = (Real.sin μ • MR) * PR := by
      rw [mul_smul_comm, smul_mul_assoc, hPM]
    have hRing := universal_dwell_ring_identities (K := ℝ) (R := Matrix (Fin 16) (Fin 16) ℝ)
      (Real.cos μ) (Real.cos θ) (Real.sin θ) (Real.sin μ • MR) GR PR
      (Real.cos_sq_add_sin_sq θ) hX2 hGR2 hPR2 hGX hPX hPG
    have hMR_tr : MRᵀ = -MR := by rw [hmapR16_tr, h16_Mtr, hmapR16_neg]
    have hGR_tr : GRᵀ = -GR := by rw [hmapR16_tr, h16_Gtr, hmapR16_neg]
    have hU0_tr : U0Rᵀ = Real.cos μ • 1 - Real.sin μ • MR := by
      dsimp only [U0R]
      rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul,
        Matrix.transpose_one, hMR_tr, smul_neg, sub_eq_add_neg]
    have hDp_tr : DpRᵀ = DmR := by
      dsimp only [DpR, DmR]
      rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul,
        Matrix.transpose_one, hGR_tr, smul_neg, sub_eq_add_neg]
    have hDm_tr : DmRᵀ = DpR := by
      rw [← hDp_tr, Matrix.transpose_transpose]
    have hWsplit_tr : WsplitRᵀ = (Real.cos μ • 1 - Real.sin μ • MR) * DmR *
        (Real.cos μ • 1 - Real.sin μ • MR) * DpR := by
      dsimp only [WsplitR]
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
        hU0_tr, hDp_tr, hDm_tr, mul_assoc, mul_assoc]
    rw [hWsplit_tr]
    have h1mc : 1 - Real.cos μ ^ 2 = Real.sin μ ^ 2 := by linear_combination -Real.cos_sq_add_sin_sq μ
    refine ⟨hRing.2.2.2.2.1.1, hRing.2.2.2.2.1.2, ?_⟩
    have hsum := hRing.2.2.2.2.2.2.2.2.2.2.2.1
    rw [h1mc] at hsum
    dsimp only [WsplitR, DmR, DpR, U0R] at hsum ⊢
    convert hsum using 2
    ring
  · have hM2 : M32.map (Int.cast : ℤ → ℂ) * M32.map Int.cast = 1 := by
      rw [hmapC32_mul, h32_Msq, hmapC32_one]
    have hG2 : G32 * G32 = -1 := by
      rw [hmapC32_mul, h32_Gsq, hmapC32_neg, hmapC32_one]
    have hP2 : P32C * P32C = 1 := by
      rw [hmapC32_mul, h32_Psq, hmapC32_one]
    have hGM : G32 * M32.map (Int.cast : ℤ → ℂ) = -(M32.map Int.cast * G32) := by
      rw [hmapC32_mul, hmapC32_mul, ← hmapC32_neg, h32_GM]
    have hGg : ∀ a : Fin 8, G32 * (gamma32 a).map (Int.cast : ℤ → ℂ) = -((gamma32 a).map Int.cast * G32) :=
      fun a => by
        rw [hmapC32_mul, hmapC32_mul, ← hmapC32_neg, h32_Gg a]
    have hMg : ∀ a : Fin 8, M32.map (Int.cast : ℤ → ℂ) * (gamma32 a).map Int.cast =
        -((gamma32 a).map Int.cast * M32.map Int.cast) := fun a => by
      rw [hmapC32_mul, hmapC32_mul, ← hmapC32_neg, h32_Mg a]
    have hPg : ∀ a : Fin 8, P32C * (gamma32 a).map (Int.cast : ℤ → ℂ) = (gamma32 a).map Int.cast * P32C :=
      fun a => by
        rw [hmapC32_mul, hmapC32_mul, h32_Pg a]
    have hPM : P32C * M32.map (Int.cast : ℤ → ℂ) = M32.map Int.cast * P32C := by
      rw [hmapC32_mul, hmapC32_mul, h32_PM]
    have hPG : P32C * G32 = -(G32 * P32C) := by
      rw [hmapC32_mul, hmapC32_mul, ← hmapC32_neg, h32_PG]
    have hgg_cl : ∀ a b : Fin 8,
        (gamma32 a).map (Int.cast : ℤ → ℂ) * (gamma32 b).map Int.cast +
        (gamma32 b).map Int.cast * (gamma32 a).map Int.cast =
        (if a = b then (2 : ℂ) else 0) • (1 : Matrix (Fin 32) (Fin 32) ℂ) := fun a b => by
      rw [hmapC32_mul, hmapC32_mul, ← hmapC32_add, h32_cl a b, hmapC32_smul, hmapC32_one]
      split_ifs <;> simp
    have hS_sq : (∑ a : Fin 8, (s a : ℂ) • (gamma32 a).map (Int.cast : ℤ → ℂ)) *
        (∑ b : Fin 8, (s b : ℂ) • (gamma32 b).map Int.cast) = 1 := by
      let S : Matrix (Fin 32) (Fin 32) ℂ := ∑ a : Fin 8, (s a : ℂ) • (gamma32 a).map Int.cast
      have h2S : (2 : ℂ) • (S * S) = (2 : ℂ) • (1 : Matrix (Fin 32) (Fin 32) ℂ) := by
        have hsum1 : S * S = ∑ a : Fin 8, ∑ b : Fin 8,
            ((s a : ℂ) * (s b : ℂ)) • ((gamma32 a).map Int.cast * (gamma32 b).map Int.cast) := by
          dsimp only [S]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [smul_mul_assoc, mul_smul_comm, smul_smul]
        have hsum2 : S * S = ∑ a : Fin 8, ∑ b : Fin 8,
            ((s a : ℂ) * (s b : ℂ)) • ((gamma32 b).map Int.cast * (gamma32 a).map Int.cast) := by
          rw [hsum1, Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [mul_comm (s a : ℂ) (s b : ℂ)]
        have hadd : S * S + S * S = (2 : ℂ) • (1 : Matrix (Fin 32) (Fin 32) ℂ) := by
          have hpair : S * S + S * S =
              (∑ a : Fin 8, ∑ b : Fin 8, ((s a : ℂ) * (s b : ℂ)) • ((gamma32 a).map Int.cast * (gamma32 b).map Int.cast)) +
              (∑ a : Fin 8, ∑ b : Fin 8, ((s a : ℂ) * (s b : ℂ)) • ((gamma32 b).map Int.cast * (gamma32 a).map Int.cast)) :=
            congrArg₂ (· + ·) hsum1 hsum2
          rw [hpair, ← Finset.sum_add_distrib]
          have hinner : ∀ a : Fin 8,
              (∑ b : Fin 8, ((s a : ℂ) * (s b : ℂ)) • ((gamma32 a).map Int.cast * (gamma32 b).map Int.cast)) +
              (∑ b : Fin 8, ((s a : ℂ) * (s b : ℂ)) • ((gamma32 b).map Int.cast * (gamma32 a).map Int.cast)) =
              ((2 : ℂ) * (s a : ℂ) ^ 2) • (1 : Matrix (Fin 32) (Fin 32) ℂ) := fun a => by
            rw [← Finset.sum_add_distrib]
            have hterm : ∀ b : Fin 8,
                ((s a : ℂ) * (s b : ℂ)) • ((gamma32 a).map Int.cast * (gamma32 b).map Int.cast) +
                ((s a : ℂ) * (s b : ℂ)) • ((gamma32 b).map Int.cast * (gamma32 a).map Int.cast) =
                if a = b then ((2 : ℂ) * (s a : ℂ) ^ 2) • (1 : Matrix (Fin 32) (Fin 32) ℂ) else 0 := fun b => by
              rw [← smul_add, hgg_cl a b]
              by_cases hab : a = b
              · subst hab; simp only [↓reduceIte, smul_smul]; congr 1; ring
              · simp [hab]
            simp_rw [hterm]
            simp
          simp_rw [hinner, ← Finset.sum_smul, ← Finset.mul_sum]
          have hsC : ∑ a : Fin 8, (s a : ℂ) ^ 2 = 1 := by exact_mod_cast hs
          rw [hsC, mul_one]
        rw [← two_smul ℂ (S * S)] at hadd
        exact hadd
      exact smul_right_injective (Matrix (Fin 32) (Fin 32) ℂ) (by norm_num : (2 : ℂ) ≠ 0) h2S
    refine ⟨?_, ?_, ?_, hG2, ?_, ?_, hP2, ?_, ?_, hPG⟩
    · dsimp only [A32]
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, hM2]
      have hI : (-Complex.I) * (-Complex.I) = (-1 : ℂ) := by rw [neg_mul_neg, Complex.I_mul_I]
      rw [hI, neg_one_smul]
    · dsimp only [B32]
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, hS_sq]
      have hI : (-Complex.I) * (-Complex.I) = (-1 : ℂ) := by rw [neg_mul_neg, Complex.I_mul_I]
      rw [hI, neg_one_smul]
    · dsimp only [A32, B32]
      rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm, Finset.mul_sum, Finset.sum_mul,
        ← smul_neg, ← smul_neg, ← Finset.sum_neg_distrib]
      congr 2; refine Finset.sum_congr rfl fun a _ => ?_
      rw [mul_smul_comm, smul_mul_assoc, hMg a, smul_neg]
    · dsimp only [A32]
      rw [mul_smul_comm, smul_mul_assoc, hGM, smul_neg]
    · dsimp only [B32]
      rw [mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul, ← smul_neg, ← Finset.sum_neg_distrib]
      congr 1; refine Finset.sum_congr rfl fun a _ => ?_
      rw [mul_smul_comm, smul_mul_assoc, hGg a, smul_neg]
    · dsimp only [A32]
      rw [mul_smul_comm, smul_mul_assoc, hPM]
    · dsimp only [B32]
      rw [mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
      congr 1; refine Finset.sum_congr rfl fun a _ => ?_
      rw [mul_smul_comm, smul_mul_assoc, hPg a]

/-! ## §3 Universal Graph-Theoretic Householder Local 2-Step Stub Theorem -/

/-- Any finite `z`-regular symmetric graph (covering `A_3`, `D_4`, `Q(E_8)/L Q(E_8)`, non-Cayley
graphs, and multigraphs with self-loops) encoded by an involution on directed darts. -/
structure SymRegGraph (V : Type*) (z : ℕ) where
  rev : V × Fin z → V × Fin z
  rev_involutive : Function.Involutive rev

def SymRegGraph.nbr {V : Type*} {z : ℕ} (G : SymRegGraph V z) (x : V) (e : Fin z) : V :=
  (G.rev (x, e)).1

def SymRegGraph.revEquiv {V : Type*} {z : ℕ} (G : SymRegGraph V z) :
    (V × Fin z) ≃ (V × Fin z) where
  toFun := G.rev
  invFun := G.rev
  left_inv := G.rev_involutive
  right_inv := G.rev_involutive

noncomputable section GraphStub

variable {V : Type*} [Fintype V] {z : ℕ}

def bbar (b : V × Fin z → ℝ) (x : V) : ℝ :=
  (1 / (z : ℝ)) * ∑ e : Fin z, b (x, e)

def avgNbr (G : SymRegGraph V z) (f : V → ℝ) (x : V) : ℝ :=
  (1 / (z : ℝ)) * ∑ e : Fin z, f (G.nbr x e)

def rS1 (k : ℝ) (b : V × Fin z → ℝ) (h : V → ℝ) (x : V) : ℝ :=
  (1 - k) * bbar b x + k * h x

def bOutS1 (k : ℝ) (b : V × Fin z → ℝ) (h : V → ℝ) (d : V × Fin z) : ℝ :=
  2 * rS1 k b h d.1 - b d

/-- One driven `(S1)` Householder step with vertex source `δ : V → ℝ`. -/
def stepDrivenS1 (G : SymRegGraph V z) (k : ℝ) (δ : V → ℝ)
    (b : V × Fin z → ℝ) (h : V → ℝ) : (V × Fin z → ℝ) × (V → ℝ) :=
  (fun d => bOutS1 k b h (G.rev d), fun x => 2 * rS1 k b h x - h x + δ x)

/-- Undriven `(S1)` 1-register Householder step. -/
def stepS1 (G : SymRegGraph V z) (k : ℝ) (b : V × Fin z → ℝ) (h : V → ℝ) :
    (V × Fin z → ℝ) × (V → ℝ) :=
  stepDrivenS1 G k 0 b h

/-- Iterated undriven `(S1)` trajectory starting from `(b0, h0)`. -/
def trajS1 (G : SymRegGraph V z) (k : ℝ) (b0 : V × Fin z → ℝ) (h0 : V → ℝ) :
    ℕ → (V × Fin z → ℝ) × (V → ℝ)
  | 0 => (b0, h0)
  | t + 1 => let st := trajS1 G k b0 h0 t; stepS1 G k st.1 st.2

def trajRS1 (G : SymRegGraph V z) (k : ℝ) (b0 : V × Fin z → ℝ) (h0 : V → ℝ)
    (t : ℕ) (x : V) : ℝ :=
  let st := trajS1 G k b0 h0 t; rS1 k st.1 st.2 x

/-- Exact quadratic energy for `(S1)` with unique stub weight `w_stub = k / (1 - k)`. -/
def energyS1 (k : ℝ) (b : V × Fin z → ℝ) (h : V → ℝ) : ℝ :=
  (1 / (z : ℝ)) * (∑ x : V, ∑ e : Fin z, (b (x, e)) ^ 2) +
  (k / (1 - k)) * (∑ x : V, (h x) ^ 2)

omit [Fintype V] in
private lemma two_step_driven_r_recurrence (G : SymRegGraph V z) (hz : 0 < z) (k : ℝ)
    (δ0 δ1 : V → ℝ) (b0 : V × Fin z → ℝ) (h0 : V → ℝ) (x : V) :
    let st1 := stepDrivenS1 G k δ0 b0 h0
    let st2 := stepDrivenS1 G k δ1 st1.1 st1.2
    rS1 k st2.1 st2.2 x + rS1 k b0 h0 x =
      2 * (1 - k) * avgNbr G (rS1 k st1.1 st1.2) x +
      2 * k * rS1 k st1.1 st1.2 x +
      k * (δ1 x - δ0 x) := by
  intro st1 st2
  have hzR : (z : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hz)
  have hb2 : ∀ e : Fin z,
      st2.1 (x, e) = 2 * rS1 k st1.1 st1.2 (G.nbr x e) - 2 * rS1 k b0 h0 x + b0 (x, e) := by
    intro e
    dsimp only [st2, st1, stepDrivenS1, bOutS1, SymRegGraph.nbr]
    rw [G.rev_involutive (x, e)]
    ring
  have hbbar2 : bbar st2.1 x =
      2 * avgNbr G (rS1 k st1.1 st1.2) x - 2 * rS1 k b0 h0 x + bbar b0 x := by
    dsimp only [bbar, avgNbr]
    simp_rw [hb2, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hzR]
  have hh2 : st2.2 x = 2 * rS1 k st1.1 st1.2 x - 2 * rS1 k b0 h0 x + h0 x + (δ1 x - δ0 x) := by
    dsimp only [st2, st1, stepDrivenS1]
    ring
  have hr0 : rS1 k b0 h0 x = (1 - k) * bbar b0 x + k * h0 x := rfl
  dsimp only [rS1]
  rw [hbbar2, hh2]
  dsimp only [rS1] at hr0 ⊢
  linarith

omit [Fintype V] in
private lemma pointwise_householder_S1 (hz : 0 < z) (k : ℝ) (hk : k ≠ 1)
    (b : V × Fin z → ℝ) (h : V → ℝ) (x : V) :
    (1 / (z : ℝ)) * (∑ e : Fin z, (bOutS1 k b h (x, e)) ^ 2) +
      (k / (1 - k)) * (2 * rS1 k b h x - h x) ^ 2 =
    (1 / (z : ℝ)) * (∑ e : Fin z, (b (x, e)) ^ 2) +
      (k / (1 - k)) * (h x) ^ 2 := by
  have hzR : (z : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hz)
  have hk1 : 1 - k ≠ 0 := sub_ne_zero.mpr (Ne.symm hk)
  have hexp : ∑ e : Fin z, (bOutS1 k b h (x, e)) ^ 2 =
      4 * (z : ℝ) * (rS1 k b h x) ^ 2 - 4 * rS1 k b h x * (∑ e : Fin z, b (x, e)) +
        ∑ e : Fin z, (b (x, e)) ^ 2 := by
    dsimp only [bOutS1]
    have hsq : ∀ e : Fin z, (2 * rS1 k b h x - b (x, e)) ^ 2 =
        4 * (rS1 k b h x) ^ 2 - 4 * rS1 k b h x * b (x, e) + (b (x, e)) ^ 2 := fun e => by ring
    simp_rw [hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hexp]
  dsimp only [rS1, bbar]
  field_simp [hzR, hk1]
  ring

private lemma stepS1_energy_inv (G : SymRegGraph V z) (hz : 0 < z) (k : ℝ) (hk : k ≠ 1)
    (b : V × Fin z → ℝ) (h : V → ℝ) :
    let st := stepS1 G k b h
    energyS1 k st.1 st.2 = energyS1 k b h := by
  intro st
  have hrev_sum : (∑ x : V, ∑ e : Fin z, (bOutS1 k b h (G.rev (x, e))) ^ 2) =
      ∑ x : V, ∑ e : Fin z, (bOutS1 k b h (x, e)) ^ 2 := by
    rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
    exact G.revEquiv.sum_comp (fun d : V × Fin z => (bOutS1 k b h d) ^ 2)
  dsimp only [energyS1, st, stepS1, stepDrivenS1]
  simp only [Pi.zero_apply, add_zero]
  rw [hrev_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => pointwise_householder_S1 hz k hk b h x

/-- **Theorem 8 (Universal `(S1)` Householder Local Energy Conservation & 2-Step Wave Recurrence):**
On EVERY finite `z`-regular symmetric graph `SymRegGraph V z` (covering `A_3` `z = 12`, `D_4`
`z = 24`, `Q(E_8)/L Q(E_8)` `z = 240`), proves exact pointwise and global quadratic energy
conservation with unique stub weight `w_stub = k / (1 - k)` for ALL ticks `t : ℕ`, AND the exact
2-step discrete wave recurrence `r_{t+2} + r_t = 2(1 - k) avgNbr(r_{t+1}) + 2 k r_{t+1}`. -/
theorem graph_stub_S1_energy_and_wave_recurrence
    (G : SymRegGraph V z) (hz : 0 < z) (k : ℝ)
    (b0 : V × Fin z → ℝ) (h0 : V → ℝ) :
    (k ≠ 1 → ∀ x : V,
      (1 / (z : ℝ)) * (∑ e : Fin z, (bOutS1 k b0 h0 (x, e)) ^ 2) +
        (k / (1 - k)) * (2 * rS1 k b0 h0 x - h0 x) ^ 2 =
      (1 / (z : ℝ)) * (∑ e : Fin z, (b0 (x, e)) ^ 2) +
        (k / (1 - k)) * (h0 x) ^ 2) ∧
    (k ≠ 1 → ∀ t : ℕ,
      let st := trajS1 G k b0 h0 t
      energyS1 k st.1 st.2 = energyS1 k b0 h0) ∧
    (∀ (t : ℕ) (x : V),
      trajRS1 G k b0 h0 (t + 2) x + trajRS1 G k b0 h0 t x =
        2 * (1 - k) * avgNbr G (trajRS1 G k b0 h0 (t + 1)) x +
        2 * k * trajRS1 G k b0 h0 (t + 1) x) := by
  refine ⟨fun hk x => pointwise_householder_S1 hz k hk b0 h0 x, ?_, ?_⟩
  · intro hk t
    induction t with
    | zero => rfl
    | succ t ih =>
      dsimp only [trajS1]
      rw [stepS1_energy_inv G hz k hk, ih]
  · intro t x
    let st0 := trajS1 G k b0 h0 t
    have hrec := two_step_driven_r_recurrence G hz k 0 0 st0.1 st0.2 x
    have hr2 : trajRS1 G k b0 h0 (t + 2) x =
        rS1 k (stepDrivenS1 G k 0 (stepDrivenS1 G k 0 st0.1 st0.2).1
          (stepDrivenS1 G k 0 st0.1 st0.2).2).1
          (stepDrivenS1 G k 0 (stepDrivenS1 G k 0 st0.1 st0.2).1
          (stepDrivenS1 G k 0 st0.1 st0.2).2).2 x := rfl
    have hr1 : trajRS1 G k b0 h0 (t + 1) =
        rS1 k (stepDrivenS1 G k 0 st0.1 st0.2).1 (stepDrivenS1 G k 0 st0.1 st0.2).2 := rfl
    have hr0 : trajRS1 G k b0 h0 t x = rS1 k st0.1 st0.2 x := rfl
    rw [hr2, hr1, hr0]
    simp only [Pi.zero_apply, sub_self, mul_zero, add_zero] at hrec
    exact hrec

def stepS2b (G : SymRegGraph V z) (k : ℝ) (b : V × Fin z → ℝ) (h g : V → ℝ) :
    (V × Fin z → ℝ) × (V → ℝ) × (V → ℝ) :=
  (fun d => bOutS1 k b g (G.rev d), fun x => 2 * rS1 k b g x - g x, h)

def stepS2a (G : SymRegGraph V z) (k : ℝ) (b : V × Fin z → ℝ) (h g : V → ℝ) :
    (V × Fin z → ℝ) × (V → ℝ) × (V → ℝ) :=
  (fun d => bOutS1 k b h (G.rev d), fun x => 2 * rS1 k b h x - g x, h)

def energyS2 (k : ℝ) (b : V × Fin z → ℝ) (h g : V → ℝ) : ℝ :=
  energyS1 k b g + (k / (1 - k)) * (∑ x : V, (h x) ^ 2)

/-- **Theorem 9 (Universal 2-Register `(S2b)` Conservation & Explicit `(S2a)` Counterexample):**
Proves `(S2b)` (reading `g_x`) conserves `energyS2` on EVERY finite `z`-regular symmetric graph,
while literal `(S2a)` (reading `h_x`) breaks `energyS2` conservation (`1 ≠ 3` on `Unit`, `z = 1`, `k = 1/2`). -/
theorem graph_stub_S2b_conservation_and_S2a_counterexample
    (G : SymRegGraph V z) (hz : 0 < z) (k : ℝ) (hk : k ≠ 1)
    (b : V × Fin z → ℝ) (h g : V → ℝ) :
    (let st := stepS2b G k b h g
     energyS2 k st.1 st.2.1 st.2.2 = energyS2 k b h g) ∧
    (∃ (G0 : SymRegGraph Unit 1) (k0 : ℝ) (b0 : Unit × Fin 1 → ℝ) (h0 g0 : Unit → ℝ),
      k0 ≠ 1 ∧ 0 < k0 ∧ k0 < 1 ∧
      let st0 := stepS2a G0 k0 b0 h0 g0
      energyS2 k0 b0 h0 g0 = 1 ∧ energyS2 k0 st0.1 st0.2.1 st0.2.2 = 3 ∧
      energyS2 k0 st0.1 st0.2.1 st0.2.2 ≠ energyS2 k0 b0 h0 g0) := by
  refine ⟨?_, ?_⟩
  · have h1 := stepS1_energy_inv G hz k hk b g
    dsimp only [energyS2, stepS2b, energyS1, stepS1, stepDrivenS1] at h1 ⊢
    simp only [Pi.zero_apply, add_zero] at h1
    linarith
  · refine ⟨⟨id, fun _ => rfl⟩, 1 / 2, fun _ => 0, fun _ => 1, fun _ => 0,
      by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
    · simp [energyS2, energyS1]; norm_num
    · simp [energyS2, energyS1, stepS2a, bOutS1, rS1, bbar]; norm_num
    · simp [energyS2, energyS1, stepS2a, bOutS1, rS1, bbar]; norm_num

/-! ## §4 Universal Driven Stub & `ReadMustWrite` Discrete Telescoping Identities -/

def drivenState (G : SymRegGraph V z) (k : ℝ) (δ : ℕ → V → ℝ) :
    ℕ → (V × Fin z → ℝ) × (V → ℝ)
  | 0 => (fun _ => 0, fun _ => 0)
  | t + 1 => let st := drivenState G k δ t; stepDrivenS1 G k (δ t) st.1 st.2

def drivenR (G : SymRegGraph V z) (k : ℝ) (δ : ℕ → V → ℝ) (t : ℕ) (x : V) : ℝ :=
  let st := drivenState G k δ t; rS1 k st.1 st.2 x

def drivenU (G : SymRegGraph V z) (k : ℝ) (δ : ℕ → V → ℝ) : ℕ → V → ℝ
  | 0, _ => 0
  | t + 1, x => drivenU G k δ t x + drivenR G k δ (t + 1) x

omit [Fintype V] in
/-- **Theorem 10 (Universal Driven `(S1)` Integrated-Potential Discrete Wave Telescoping):**
On EVERY `z`-regular symmetric graph and arbitrary source history `δ : ℕ → V → ℝ`, the
zero-initialized driven `(S1)` stub with `U_{t+1} = U_t + r_{t+1}` obeys exact wave telescoping
`U_{t+2} + U_t - 2 k U_{t+1} - 2(1 - k) avgNbr(U_{t+1}) = k * δ_{t+1}` for ALL `t : ℕ`, `x : V`. -/
theorem driven_stub_integrated_wave_telescoping
    (G : SymRegGraph V z) (hz : 0 < z) (k : ℝ) (δ : ℕ → V → ℝ) :
    (∀ x : V, drivenU G k δ 0 x = 0 ∧ drivenU G k δ 1 x = k * δ 0 x) ∧
    (∀ (t : ℕ) (x : V),
      drivenR G k δ (t + 2) x + drivenR G k δ t x -
        2 * k * drivenR G k δ (t + 1) x -
        2 * (1 - k) * avgNbr G (drivenR G k δ (t + 1)) x =
      k * (δ (t + 1) x - δ t x)) ∧
    (∀ (t : ℕ) (x : V),
      drivenU G k δ (t + 2) x + drivenU G k δ t x -
        2 * k * drivenU G k δ (t + 1) x -
        2 * (1 - k) * avgNbr G (drivenU G k δ (t + 1)) x =
      k * δ (t + 1) x) := by
  have hr0 : ∀ x : V, drivenR G k δ 0 x = 0 := fun x => by
    simp [drivenR, drivenState, rS1, bbar]
  have hst1 : drivenState G k δ 1 = (fun _ => 0, δ 0) := by
    ext d
    · simp [drivenState, stepDrivenS1, bOutS1, rS1, bbar]
    · simp [drivenState, stepDrivenS1, rS1, bbar]
  have hr1 : ∀ x : V, drivenR G k δ 1 x = k * δ 0 x := fun x => by
    simp [drivenR, hst1, rS1, bbar]
  have hu1 : ∀ x : V, drivenU G k δ 1 x = k * δ 0 x := fun x => by
    simp [drivenU, hr1]
  have hrecR : ∀ (t : ℕ) (x : V),
      drivenR G k δ (t + 2) x + drivenR G k δ t x -
        2 * k * drivenR G k δ (t + 1) x -
        2 * (1 - k) * avgNbr G (drivenR G k δ (t + 1)) x =
      k * (δ (t + 1) x - δ t x) := by
    intro t x
    let st := drivenState G k δ t
    have h := two_step_driven_r_recurrence G hz k (δ t) (δ (t + 1)) st.1 st.2 x
    have hr2 : drivenR G k δ (t + 2) x =
        rS1 k (stepDrivenS1 G k (δ (t + 1)) (stepDrivenS1 G k (δ t) st.1 st.2).1
          (stepDrivenS1 G k (δ t) st.1 st.2).2).1
          (stepDrivenS1 G k (δ (t + 1)) (stepDrivenS1 G k (δ t) st.1 st.2).1
          (stepDrivenS1 G k (δ t) st.1 st.2).2).2 x := rfl
    have hr1 : drivenR G k δ (t + 1) = rS1 k (stepDrivenS1 G k (δ t) st.1 st.2).1
        (stepDrivenS1 G k (δ t) st.1 st.2).2 := rfl
    have hr0' : drivenR G k δ t x = rS1 k st.1 st.2 x := rfl
    rw [hr2, hr1, hr0']
    linarith [h]
  refine ⟨fun x => ⟨rfl, hu1 x⟩, hrecR, ?_⟩
  intro t
  induction t with
  | zero =>
    intro x
    have hb2 : ∀ e : Fin z, (drivenState G k δ 2).1 (x, e) = 2 * (k * δ 0 (G.nbr x e)) := by
      intro e
      change bOutS1 k (drivenState G k δ 1).1 (drivenState G k δ 1).2 (G.rev (x, e)) = _
      rw [hst1]
      simp [bOutS1, rS1, bbar, SymRegGraph.nbr]
    have hbbar2 : bbar (drivenState G k δ 2).1 x = 2 * avgNbr G (drivenU G k δ 1) x := by
      dsimp only [bbar, avgNbr]
      simp_rw [hb2, hu1, ← Finset.mul_sum]
      ring
    have hh2 : (drivenState G k δ 2).2 x = (2 * k - 1) * δ 0 x + δ 1 x := by
      change 2 * rS1 k (drivenState G k δ 1).1 (drivenState G k δ 1).2 x -
        (drivenState G k δ 1).2 x + δ 1 x = _
      rw [hst1]
      simp [rS1, bbar]
      ring
    have hr2 : drivenR G k δ 2 x =
        2 * (1 - k) * avgNbr G (drivenU G k δ 1) x + (2 * k - 1) * (k * δ 0 x) + k * δ 1 x := by
      dsimp only [drivenR, rS1]
      rw [hbbar2, hh2]
      ring
    have hu2 : drivenU G k δ 2 x = drivenU G k δ 1 x + drivenR G k δ 2 x := rfl
    rw [hu2, hr2, hu1]
    change k * δ 0 x + (2 * (1 - k) * avgNbr G (drivenU G k δ 1) x + (2 * k - 1) * (k * δ 0 x) + k * δ 1 x) +
        0 - 2 * k * (k * δ 0 x) - 2 * (1 - k) * avgNbr G (drivenU G k δ 1) x = k * δ 1 x
    ring
  | succ t ih =>
    intro x
    have havg : avgNbr G (drivenU G k δ (t + 2)) x =
        avgNbr G (drivenU G k δ (t + 1)) x + avgNbr G (drivenR G k δ (t + 2)) x := by
      dsimp only [avgNbr]
      have hpt : ∀ e : Fin z, drivenU G k δ (t + 2) (G.nbr x e) =
          drivenU G k δ (t + 1) (G.nbr x e) + drivenR G k δ (t + 2) (G.nbr x e) := fun _ => rfl
      simp_rw [hpt, Finset.sum_add_distrib, mul_add]
    have hU3 : drivenU G k δ (t + 3) x = drivenU G k δ (t + 2) x + drivenR G k δ (t + 3) x := rfl
    have hU2 : drivenU G k δ (t + 2) x = drivenU G k δ (t + 1) x + drivenR G k δ (t + 2) x := rfl
    have hU1 : drivenU G k δ (t + 1) x = drivenU G k δ t x + drivenR G k δ (t + 1) x := rfl
    have hih := ih x
    have hR : drivenR G k δ (t + 3) x + drivenR G k δ (t + 1) x -
        2 * k * drivenR G k δ (t + 2) x -
        2 * (1 - k) * avgNbr G (drivenR G k δ (t + 2)) x =
        k * (δ (t + 2) x - δ (t + 1) x) := hrecR (t + 1) x
    rw [hU2, hU1] at hih
    rw [hU3, hU2, hU1, havg]
    rw [show t + 1 + 1 = t + 2 from rfl]
    linarith

end GraphStub

noncomputable section AbelianFieldMomentum

variable {G : Type*} [AddCommGroup G] [Fintype G] {z : ℕ}

def cayleyGraph (step : Fin z → G) (opp : Fin z → Fin z)
    (hopp : Function.Involutive opp) (hstep : ∀ e : Fin z, step (opp e) = -step e) :
    SymRegGraph G z where
  rev d := (d.1 + step d.2, opp d.2)
  rev_involutive := by
    intro ⟨x, e⟩
    apply Prod.ext
    · dsimp; rw [hstep, add_neg_cancel_right]
    · exact hopp e

def centeredDiff (a : G) (f : G → ℝ) (x : G) : ℝ :=
  (f (x + a) - f (x - a)) / 2

def cayleyAvg (step : Fin z → G) (f : G → ℝ) (x : G) : ℝ :=
  (1 / (z : ℝ)) * ∑ e : Fin z, f (x + step e)

def fieldMom (a : G) (U : ℕ → G → ℝ) (t : ℕ) : ℝ :=
  -∑ x : G, U (t + 1) x * centeredDiff a (U t) x

/-- **Theorem 11 (Universal Abelian-Lattice `ReadMustWrite` Discrete Field-Momentum Telescoping):**
On EVERY finite abelian group `G` with symmetric Cayley step family `(step, opp)` (simultaneously
covering `1D ZMod N`, `3D A_3`, `4D D_4`, and `8D Q(E_8)/L Q(E_8)`), proves skew-symmetry and
vanishing homogeneous integrals, exact single-step field-momentum telescoping, AND the end-to-end
closed-loop identity composed with the driven `(S1)` Householder stub (Theorem 10). -/
theorem abelian_lattice_field_momentum_telescoping
    (step : Fin z → G) (opp : Fin z → Fin z)
    (hopp : Function.Involutive opp) (hstep : ∀ e : Fin z, step (opp e) = -step e)
    (a : G) (k g : ℝ) :
    (∀ f h : G → ℝ, ∑ x : G, f x * centeredDiff a h x = -∑ x : G, h x * centeredDiff a f x) ∧
    (∀ f : G → ℝ, ∑ x : G, f x * centeredDiff a f x = 0) ∧
    (∀ f : G → ℝ, ∑ x : G, cayleyAvg step f x * centeredDiff a f x = 0) ∧
    (∀ (U src : ℕ → G → ℝ) (t : ℕ),
      (∀ x : G, U (t + 2) x + U t x - 2 * k * U (t + 1) x -
          2 * (1 - k) * cayleyAvg step (U (t + 1)) x = g * src (t + 1) x) →
      fieldMom a U (t + 1) - fieldMom a U t =
        -g * ∑ x : G, src (t + 1) x * centeredDiff a (U (t + 1)) x) ∧
    (0 < z → k ≠ 0 → g ≠ 0 → ∀ (src : ℕ → G → ℝ) (t : ℕ),
      let Γ := cayleyGraph step opp hopp hstep
      let U := drivenU Γ k (fun m x => (g / k) * src m x)
      (1 / g) * fieldMom a U (t + 1) - (1 / g) * fieldMom a U t =
        -∑ x : G, src (t + 1) x * centeredDiff a (U (t + 1)) x) := by
  have hskew : ∀ f h : G → ℝ,
      ∑ x : G, f x * centeredDiff a h x = -∑ x : G, h x * centeredDiff a f x := by
    intro f h
    have hs1 : ∑ x : G, f x * h (x + a) = ∑ y : G, h y * f (y - a) := by
      have hre := Equiv.sum_comp (Equiv.subRight a) (fun x : G => f x * h (x + a))
      rw [← hre]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp [Equiv.subRight, mul_comm]
    have hs2 : ∑ x : G, f x * h (x - a) = ∑ y : G, h y * f (y + a) := by
      have hre := Equiv.sum_comp (Equiv.addRight a) (fun x : G => f x * h (x - a))
      rw [← hre]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp [Equiv.addRight, mul_comm]
    have hL : ∑ x : G, f x * centeredDiff a h x =
        (1 / 2) * (∑ x : G, f x * h (x + a) - ∑ x : G, f x * h (x - a)) := by
      dsimp only [centeredDiff]
      rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => by ring
    have hR : ∑ y : G, h y * centeredDiff a f y =
        (1 / 2) * (∑ y : G, h y * f (y + a) - ∑ y : G, h y * f (y - a)) := by
      dsimp only [centeredDiff]
      rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ => by ring
    rw [hL, hR, hs1, hs2]; ring
  have hself : ∀ f : G → ℝ, ∑ x : G, f x * centeredDiff a f x = 0 := fun f => by
    have h := hskew f f; linarith
  have hcayley : ∀ f : G → ℝ, ∑ x : G, cayleyAvg step f x * centeredDiff a f x = 0 := by
    intro f
    have hpair : (∑ e : Fin z, ∑ x : G, f (x + step e) * f (x + a)) =
        ∑ e : Fin z, ∑ x : G, f (x + step e) * f (x - a) := by
      let oppEquiv : Fin z ≃ Fin z := ⟨opp, opp, hopp, hopp⟩
      rw [← Equiv.sum_comp oppEquiv]
      refine Finset.sum_congr rfl fun e _ => ?_
      change ∑ x : G, f (x + step (opp e)) * f (x + a) = ∑ x : G, f (x + step e) * f (x - a)
      have hre := Equiv.sum_comp (Equiv.addRight (step e - a))
        (fun x : G => f (x + step (opp e)) * f (x + a))
      rw [← hre]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [Equiv.coe_addRight]
      rw [hstep e, show x + (step e - a) + -step e = x - a from by abel,
        show x + (step e - a) + a = x + step e from by abel, mul_comm]
    have hL : ∑ x : G, cayleyAvg step f x * centeredDiff a f x =
        (1 / (z : ℝ)) * (1 / 2) *
          ((∑ e : Fin z, ∑ x : G, f (x + step e) * f (x + a)) -
           (∑ e : Fin z, ∑ x : G, f (x + step e) * f (x - a))) := by
      dsimp only [cayleyAvg, centeredDiff]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
            (f := fun e x => f (x + step e) * f (x + a)),
          Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
            (f := fun e x => f (x + step e) * f (x - a)),
          ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_sub_distrib, mul_assoc, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => by ring
    rw [hL, hpair, sub_self, mul_zero]
  have htele : ∀ (U src : ℕ → G → ℝ) (t : ℕ),
      (∀ x : G, U (t + 2) x + U t x - 2 * k * U (t + 1) x -
          2 * (1 - k) * cayleyAvg step (U (t + 1)) x = g * src (t + 1) x) →
      fieldMom a U (t + 1) - fieldMom a U t =
        -g * ∑ x : G, src (t + 1) x * centeredDiff a (U (t + 1)) x := by
    intro U src t hwave
    dsimp only [fieldMom]
    have hflip := hskew (U (t + 1)) (U t)
    have hcomb : -∑ x : G, U (t + 2) x * centeredDiff a (U (t + 1)) x -
        -∑ x : G, U (t + 1) x * centeredDiff a (U t) x =
        -∑ x : G, (U (t + 2) x + U t x) * centeredDiff a (U (t + 1)) x := by
      rw [hflip]
      have hadd : ∀ x : G, (U (t + 2) x + U t x) * centeredDiff a (U (t + 1)) x =
          U (t + 2) x * centeredDiff a (U (t + 1)) x + U t x * centeredDiff a (U (t + 1)) x :=
        fun x => add_mul _ _ _
      simp_rw [hadd, Finset.sum_add_distrib]
      ring
    rw [hcomb]
    have hsub : ∀ x : G, U (t + 2) x + U t x =
        2 * k * U (t + 1) x + 2 * (1 - k) * cayleyAvg step (U (t + 1)) x + g * src (t + 1) x :=
      fun x => by linarith [hwave x]
    have hsplit : ∑ x : G, (U (t + 2) x + U t x) * centeredDiff a (U (t + 1)) x =
        2 * k * (∑ x : G, U (t + 1) x * centeredDiff a (U (t + 1)) x) +
        2 * (1 - k) * (∑ x : G, cayleyAvg step (U (t + 1)) x * centeredDiff a (U (t + 1)) x) +
        g * (∑ x : G, src (t + 1) x * centeredDiff a (U (t + 1)) x) := by
      have hterm : ∀ x : G, (U (t + 2) x + U t x) * centeredDiff a (U (t + 1)) x =
          2 * k * (U (t + 1) x * centeredDiff a (U (t + 1)) x) +
          2 * (1 - k) * (cayleyAvg step (U (t + 1)) x * centeredDiff a (U (t + 1)) x) +
          g * (src (t + 1) x * centeredDiff a (U (t + 1)) x) := fun x => by rw [hsub x]; ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsplit, hself (U (t + 1)), hcayley (U (t + 1))]
    ring
  refine ⟨hskew, hself, hcayley, htele, ?_⟩
  intro hz hk hg src t Γ U
  have hwave_U : ∀ x : G, U (t + 2) x + U t x - 2 * k * U (t + 1) x -
      2 * (1 - k) * cayleyAvg step (U (t + 1)) x = g * src (t + 1) x := by
    intro x
    have h10 := (driven_stub_integrated_wave_telescoping Γ hz k (fun m y => (g / k) * src m y)).2.2 t x
    have havg_eq : avgNbr Γ (U (t + 1)) x = cayleyAvg step (U (t + 1)) x := rfl
    rw [← havg_eq]
    calc U (t + 2) x + U t x - 2 * k * U (t + 1) x - 2 * (1 - k) * avgNbr Γ (U (t + 1)) x
        = k * ((g / k) * src (t + 1) x) := h10
      _ = (k * (g / k)) * src (t + 1) x := by rw [mul_assoc]
      _ = g * src (t + 1) x := by rw [mul_div_cancel₀ g hk]
  have hm := htele U src t hwave_U
  calc (1 / g) * fieldMom a U (t + 1) - (1 / g) * fieldMom a U t
      = (1 / g) * (fieldMom a U (t + 1) - fieldMom a U t) := by ring
    _ = (1 / g) * (-g * ∑ x : G, src (t + 1) x * centeredDiff a (U (t + 1)) x) := by rw [hm]
    _ = -(((1 / g) * g) * ∑ x : G, src (t + 1) x * centeredDiff a (U (t + 1)) x) := by ring
    _ = -∑ x : G, src (t + 1) x * centeredDiff a (U (t + 1)) x := by rw [one_div_mul_cancel hg, one_mul]

end AbelianFieldMomentum

#print axioms dwell16_complex_algebra
#print axioms dwell16_real_triplet_algebra
#print axioms dwell32_E10_all8_spatial_algebra
#print axioms universal_dwell_ring_identities
#print axioms universal_chiral_walk_step_and_interleaved_naive
#print axioms universal_dwell_eigenvalue_dispersion_and_source
#print axioms crystal_dwell_16D_real_and_32D_instantiation
#print axioms graph_stub_S1_energy_and_wave_recurrence
#print axioms graph_stub_S2b_conservation_and_S2a_counterexample
#print axioms driven_stub_integrated_wave_telescoping
#print axioms abelian_lattice_field_momentum_telescoping

end Physics.Gravity.DwellFlipAndStub

