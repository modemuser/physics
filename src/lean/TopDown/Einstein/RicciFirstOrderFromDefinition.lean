import Mathlib
import TopDown.Einstein.LinearisedEinstein

/-!
# The linearised Ricci tensor from the definition, for the true inverse, and the second order (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** EIN-062
**Shows:**
- Formalises top-down statements including etaM_mul_etaM, up_eq, inverse_second, inverse_unique, ricci_first_order_true_inverse, ricci_old_second.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

set_option linter.unusedSimpArgs false

namespace TopDown.Einstein.RicciFirstOrderFromDefinition

open Finset TopDown.Einstein.LinearisedEinstein

section Inverse

variable {A : Type*} [CommRing A]

/-- The flat metric as a matrix. -/
def etaM : Matrix (Fin 4) (Fin 4) A := Matrix.of fun a b => eta a b

theorem etaM_mul_etaM : (etaM : Matrix (Fin 4) (Fin 4) A) * etaM = 1 := by
  ext a c
  fin_cases a <;> fin_cases c <;> simp [etaM, eta, Matrix.mul_apply]

/-- The matrix of a function of two indices. -/
def mat (f : Fin 4 → Fin 4 → A) : Matrix (Fin 4) (Fin 4) A := Matrix.of f

/-- Raising both indices with the flat metric, as a matrix: `ηaη`. -/
def upM (f : Fin 4 → Fin 4 → A) : Matrix (Fin 4) (Fin 4) A := etaM * mat f * etaM

/-- Raising both indices with the flat metric: `ηaη`. -/
def up (f : Fin 4 → Fin 4 → A) (a b : Fin 4) : A := upM f a b

theorem up_eq (f : Fin 4 → Fin 4 → A) (a b : Fin 4) : up f a b = sg a * f a b * sg b := by
  unfold up upM
  fin_cases a <;> fin_cases b <;>
    simp [etaM, mat, eta, sg, Matrix.mul_apply]

/-- **The inverse of a metric up to second order.** -/
theorem inverse_second (ε : A) (hε : ε * ε * ε = 0) (a h : Matrix (Fin 4) (Fin 4) A) :
    let g := etaM + ε • a + (ε * ε) • h
    let c := etaM - ε • (etaM * a * etaM)
      + (ε * ε) • (etaM * a * etaM * a * etaM - etaM * h * etaM)
    g * c = 1 ∧ c * g = 1 := by
  intro g c
  have e := etaM_mul_etaM (A := A)
  have ee : ∀ M : Matrix (Fin 4) (Fin 4) A, etaM * (etaM * M) = M := fun M => by
    rw [← Matrix.mul_assoc, e, Matrix.one_mul]
  have e3 : ∀ M : Matrix (Fin 4) (Fin 4) A, (ε * ε * ε) • M = 0 := fun M => by
    rw [hε, zero_smul]
  have e3' : ∀ M : Matrix (Fin 4) (Fin 4) A, (ε * (ε * ε)) • M = 0 := fun M => by
    rw [← mul_assoc, hε, zero_smul]
  have e4 : ∀ M : Matrix (Fin 4) (Fin 4) A, (ε * ε * (ε * ε)) • M = 0 := fun M => by
    have : ε * ε * (ε * ε) = ε * ε * ε * ε := by ring
    rw [this, hε, zero_mul, zero_smul]
  constructor
  · simp only [g, c, add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_smul,
      Matrix.mul_assoc, ee, e, Matrix.mul_one, Matrix.one_mul, smul_sub, smul_add, e3, e3', e4,
      sub_zero, add_zero]
    abel
  · simp only [g, c, add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_smul,
      Matrix.mul_assoc, ee, e, Matrix.mul_one, Matrix.one_mul, smul_sub, smul_add, e3, e3', e4,
      sub_zero, add_zero]
    abel

/-- The entries of the matrix `ηaηaη`. -/
def upup (a : Fin 4 → Fin 4 → A) : Matrix (Fin 4) (Fin 4) A :=
  etaM * mat a * etaM * mat a * etaM

/-- **Any right inverse of `η + ε·a + ε²·h` is the one above.** -/
theorem inverse_unique (ε : A) (hε : ε * ε * ε = 0) (a h gi : Fin 4 → Fin 4 → A)
    (hgi : ∀ x z, ∑ d, (eta x d + ε * a x d + ε * ε * h x d) * gi d z = if x = z then 1 else 0)
    (x z : Fin 4) :
    gi x z = eta x z - ε * up a x z + ε * ε * (upup a x z - up h x z) := by
  have hg : Matrix.of (fun x d => eta x d + ε * a x d + ε * ε * h x d)
      = etaM + ε • mat a + (ε * ε) • mat h := by
    ext x d; simp [etaM, mat]
  have hm : Matrix.of (fun x d => eta x d + ε * a x d + ε * ε * h x d) * Matrix.of gi = 1 := by
    ext x z
    rw [Matrix.mul_apply]
    simp only [Matrix.of_apply, Matrix.one_apply]
    exact hgi x z
  rw [hg] at hm
  obtain ⟨-, hc⟩ := inverse_second ε hε (mat a) (mat h)
  have : Matrix.of gi = etaM - ε • (etaM * mat a * etaM)
      + (ε * ε) • (etaM * mat a * etaM * mat a * etaM - etaM * mat h * etaM) := by
    calc Matrix.of gi = 1 * Matrix.of gi := (Matrix.one_mul _).symm
      _ = _ := by
        rw [← hc, Matrix.mul_assoc, hm, Matrix.mul_one]
  have := congrFun (congrFun this x) z
  simpa [up, upM, upup, Matrix.sub_apply, Matrix.add_apply, etaM, Matrix.smul_apply] using this

end Inverse

section Ricci

variable {A : Type*} [CommRing A] (D : Fin 4 → Derivation ℤ A A)

/-- **First order, from the definition, for the true inverse.** Let `ε` be constant with
`ε² = 0`, `h` symmetric, and `gi` ANY right inverse of `η + ε·h`. Then four times the Ricci tensor
of the definition is `2·ε·ricci2 h`. -/
theorem ricci_first_order_true_inverse (hD : ∀ a b x, D a (D b x) = D b (D a x)) (ε : A)
    (hε : ε * ε = 0) (hDε : ∀ a, D a ε = 0) (h gi : Fin 4 → Fin 4 → A)
    (hsym : ∀ a b, h a b = h b a)
    (hgi : ∀ x z, ∑ d, (eta x d + ε * h x d) * gi d z = if x = z then 1 else 0) (b c : Fin 4) :
    ricci4 D (fun a b => eta a b + ε * h a b) gi b c = 2 * (ε * ricci2 D h b c) := by
  have hε3 : ε * ε * ε = 0 := by rw [hε, zero_mul]
  have hi : ∀ x z, gi x z = eta x z - ε * up h x z := fun x z => by
    have := inverse_unique ε hε3 h (fun _ _ => 0) gi
      (fun x z => by simpa using hgi x z) x z
    rw [this, hε]; ring
  have : gi = fun x z => eta x z - ε * up h x z := funext fun x => funext fun z => hi x z
  rw [this]
  exact ricci_first_order D hD ε hε hDε h (up h) hsym b c

/-- Twice the first-order Christoffel symbols of a first-order metric part `m`, in the form
`sg d · (∂_c m_db + ∂_b m_dc − ∂_d m_bc)` (index `d` up). -/
def Gf (m : Fin 4 → Fin 4 → A) (d b c : Fin 4) : A :=
  sg d * (D c (m d b) + D b (m d c) - D d (m b c))

/-- The part of second order of the Christoffel symbols, coming from the first-order inverse
`−ε·ηmη` meeting the first-order derivatives: `−sg_a · Σ_d m_ad · Gf_dbc`. -/
def C2 (m : Fin 4 → Fin 4 → A) (a b c : Fin 4) : A :=
  -(∑ d, sg a * m a d * Gf D m d b c)

/-- **The part of the Ricci tensor quadratic in the first-order part `m`**, written out from the
definition: the derivatives of the second-order Christoffel part `C2`, and the products of two
first-order Christoffel symbols. -/
def Qpart (m : Fin 4 → Fin 4 → A) (b c : Fin 4) : A :=
  2 * ∑ a, (D a (C2 D m a b c) - D c (C2 D m a b a))
    + ∑ a, ∑ d, (Gf D m a a d * Gf D m d b c - Gf D m a c d * Gf D m d b a)

/-- **Ricci to second order, the part from the first-order metric part.** With `ε³ = 0`,
the metric `η + ε·m` with the inverse `η − ε·ηmη` (the inverse to first order) has Ricci tensor
`2·ε·ricci2 m + ε²·Qpart m`. -/
theorem ricci_old_second (hD : ∀ a b x, D a (D b x) = D b (D a x)) (ε : A)
    (hε : ε * ε * ε = 0) (hDε : ∀ a, D a ε = 0) (m : Fin 4 → Fin 4 → A)
    (hsym : ∀ a b, m a b = m b a) (b c : Fin 4) :
    ricci4 D (fun a b => eta a b + ε * m a b) (fun a b => eta a b + ε * (-up m a b)) b c
      = 2 * (ε * ricci2 D m b c) + ε * ε * Qpart D m b c := by
  have dε : ∀ a x, D a (ε * x) = ε * D a x := fun a x => by
    rw [Derivation.leibniz, hDε, smul_zero, add_zero, smul_eq_mul]
  have dsg : ∀ a b x, D a (sg b * x) = sg b * D a x := fun a b x => by
    rw [Derivation.leibniz, D_sg, smul_zero, add_zero, smul_eq_mul]
  have dεε : ∀ a x, D a (ε * ε * x) = ε * ε * D a x := fun a x => by
    rw [mul_assoc, dε, dε, mul_assoc]
  have key : ∀ a b c, christ2 D (fun a b => eta a b + ε * m a b)
      (fun a b => eta a b + ε * (-up m a b)) a b c
        = ε * Gf D m a b c + ε * ε * C2 D m a b c := by
    intro a b c
    unfold christ2 C2
    have step : ∀ d, (eta a d + ε * (-up m a d)) * (D c (eta d b + ε * m d b)
        + D b (eta d c + ε * m d c) - D d (eta b c + ε * m b c))
        = eta a d * (ε * (D c (m d b) + D b (m d c) - D d (m b c)))
          - ε * ε * (sg a * m a d * Gf D m d b c) := by
      intro d
      simp only [map_add, D_eta, zero_add, dε, up_eq, Gf]
      ring
    rw [Finset.sum_congr rfl (fun d _ => step d), Finset.sum_sub_distrib, ← Finset.mul_sum]
    have : ∑ d, eta a d * (ε * (D c (m d b) + D b (m d c) - D d (m b c)))
        = ε * Gf D m a b c := by
      simp only [eta, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Gf, sg]
      split_ifs <;> ring
    rw [this]; ring
  have z : ∀ (x y u v : A), (ε * x + ε * ε * u) * (ε * y + ε * ε * v) = ε * x * (ε * y) :=
    fun x y u v => by linear_combination (x * v + u * y + ε * u * v) * hε
  unfold ricci4 Qpart
  simp only [key]
  have lin : ∀ a, D a (ε * Gf D m a b c + ε * ε * C2 D m a b c)
      - D c (ε * Gf D m a b a + ε * ε * C2 D m a b a)
      = ε * (D a (Gf D m a b c) - D c (Gf D m a b a))
        + ε * ε * (D a (C2 D m a b c) - D c (C2 D m a b a)) := fun a => by
    rw [map_add, map_add, dε, dε, dεε, dεε]; ring
  rw [Finset.sum_congr rfl (fun a _ => lin a), Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum]
  have prod : ∀ a d, (ε * Gf D m a a d + ε * ε * C2 D m a a d)
        * (ε * Gf D m d b c + ε * ε * C2 D m d b c)
      - (ε * Gf D m a c d + ε * ε * C2 D m a c d) * (ε * Gf D m d b a + ε * ε * C2 D m d b a)
      = ε * ε * (Gf D m a a d * Gf D m d b c - Gf D m a c d * Gf D m d b a) := fun a d => by
    rw [z, z]; ring
  simp only [prod, ← Finset.mul_sum]
  have g1 : ∑ a, (D a (Gf D m a b c) - D c (Gf D m a b a)) = ricci2 D m b c := by
    rw [← G_sum D hD m hsym b c]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Gf, dsg]
  rw [g1]
  ring

/-- **Ricci to second order, in full, from the definition.** Let `ε` be constant with `ε³ = 0`,
`a` and `h` symmetric, and `gi` ANY right inverse of the metric `η + ε·a + ε²·h`. Then four times
the Ricci tensor of the definition is
`2·ε·ricci2 a + ε²·(2·ricci2 h + Qpart a)`:
the first-order bracket of `a`, plus at second order the same bracket of `h` and the part
quadratic in `a` written out in `Qpart`. -/
theorem ricci_second_order_full (hD : ∀ a b x, D a (D b x) = D b (D a x)) (ε : A)
    (hε : ε * ε * ε = 0) (hDε : ∀ a, D a ε = 0) (a h gi : Fin 4 → Fin 4 → A)
    (hsa : ∀ x y, a x y = a y x) (hsh : ∀ x y, h x y = h y x)
    (hgi : ∀ x z, ∑ d, (eta x d + ε * a x d + ε * ε * h x d) * gi d z = if x = z then 1 else 0)
    (b c : Fin 4) :
    ricci4 D (fun x y => eta x y + ε * a x y + ε * ε * h x y) gi b c
      = 2 * (ε * ricci2 D a b c)
        + ε * ε * (2 * ricci2 D h b c + Qpart D a b c) := by
  have : gi = fun x z => eta x z + ε * (-up a x z)
      - ε * ε * (up h x z - upup a x z) := funext fun x => funext fun z => by
    rw [inverse_unique ε hε a h gi hgi x z]; ring
  rw [this, ricci_second_order_part D hD ε hε hDε a (fun x z => -up a x z) h
    (fun x z => up h x z - upup a x z) hsh b c, ricci_old_second D hD ε hε hDε a hsa b c]
  ring

end Ricci

end TopDown.Einstein.RicciFirstOrderFromDefinition
