import Mathlib
import Physics.Counts.TheStep
import Physics.Stack.TheSeriesTurnsAtNine
import Physics.Particles.E10126AndE11E12GravityLine

/-!
# Three Forms on the Plane of the Step and in `E_n` (`ThreeForms`)

**Records:** CRY-1585
**Shows:**
- §1 `three_forms_on_step`: all four plane normalisation/projection identities (`Q_deg`, `Q_lor`, `Q_pos` radial giving `tan α = u`, and `Q_pos` circle projection giving `sin θ = u`), plus explicit disproof `sin α ≠ u` whenever `u ≠ 0`.
- §2 `series_forms_at_8_9_10`: `det(cartanE n) = 9 - n` (`n = 8, 9, 10`) and the three 2-plane restrictions of `cartanE n` (`n = 8, 9, 10`).
**Does not show:**
- `Hinge`, `cartanE` (`CartanMatrix.E`), `delta` (`E9` null vector).
- Any dynamical derivation of `u = ω - α` as a velocity or angle (both are readings of the map).
**Rests on:** none (mathematics only)
-/

namespace Physics.Counts.ThreeForms

open Matrix Real
open Physics.Counts.ThreeCoordinates
open Physics.Counts.TheStep
open Physics.Stack.TheSeriesTurnsAtNine (det_nine_minus_n cartanMat_8_eq_E8 cartanMat_9_eq_C9 cartanMat_10_eq_C10)
open Physics.Particles.E10126AndE11E12GravityLine (cartanE cartanE_eq_mathlib pairE)

/-! ## §1 The three forms on the `(t, x)` plane of the step `(1, u)` -/

def Qpos (t x : ℝ) : ℝ := t ^ 2 + x ^ 2
def Qdeg (t _x : ℝ) : ℝ := t ^ 2
def Qlor (t x : ℝ) : ℝ := t ^ 2 - x ^ 2

theorem three_forms_on_step (h : Hinge) :
    let u := h.u
    let α := Real.arctan u
    (Qdeg 1 u = 1) ∧
    (Qlor (Real.cosh h.phi) (Real.sinh h.phi) = 1 ∧
      Real.cosh h.phi = 1 / Real.sqrt (1 - u ^ 2) ∧
      Real.sinh h.phi = u / Real.sqrt (1 - u ^ 2) ∧
      Real.tanh h.phi = u) ∧
    (Qpos (Real.cos α) (Real.sin α) = 1 ∧
      Real.cos α = 1 / Real.sqrt (1 + u ^ 2) ∧
      Real.sin α = u / Real.sqrt (1 + u ^ 2) ∧
      Real.tan α = u ∧
      (u ≠ 0 → Real.sin α ≠ u)) ∧
    (Qpos (Real.cos h.theta) (Real.sin h.theta) = 1 ∧
      Real.cos h.theta = Real.sqrt (1 - u ^ 2) ∧
      Real.sin h.theta = u ∧
      Real.cos h.theta = 1 / Real.cosh h.phi) := by
  intro u α
  have hu : u ∈ Set.Ioo (-1 : ℝ) 1 := h.u_mem_Ioo
  have h1mu : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
  have hsqrt1mu : 0 < Real.sqrt (1 - u ^ 2) := Real.sqrt_pos.mpr h1mu
  have hcos_th : Real.cos h.theta = Real.sqrt (1 - u ^ 2) := by
    have hcos_pos : 0 < Real.cos h.theta := Real.cos_pos_of_mem_Ioo h.theta_mem_Ioo
    have hsq : Real.cos h.theta ^ 2 = 1 - u ^ 2 := by
      have h1 := Real.sin_sq_add_cos_sq h.theta
      rw [h.sin_theta] at h1
      linarith
    rw [← Real.sqrt_sq hcos_pos.le, hsq]
  have hcosh_eq : Real.cosh h.phi = 1 / Real.sqrt (1 - u ^ 2) := by
    have hprod := cos_theta_cosh_phi_eq_one h
    rw [hcos_th] at hprod
    exact eq_div_of_mul_eq hsqrt1mu.ne' (by linarith)
  have hsinh_eq : Real.sinh h.phi = u / Real.sqrt (1 - u ^ 2) := by
    have hch : Real.cosh h.phi ≠ 0 := (Real.cosh_pos h.phi).ne'
    have ht : Real.sinh h.phi = Real.tanh h.phi * Real.cosh h.phi := by
      rw [Real.tanh_eq_sinh_div_cosh]; field_simp [hch]
    rw [ht, h.tanh_phi, hcosh_eq]; ring
  have h1pu : 0 < 1 + u ^ 2 := by positivity
  have hcos_al : Real.cos α = 1 / Real.sqrt (1 + u ^ 2) := by
    dsimp [α]; rw [Real.cos_arctan]
  have hsin_al : Real.sin α = u / Real.sqrt (1 + u ^ 2) := by
    dsimp [α]; rw [Real.sin_arctan]
  refine ⟨by simp [Qdeg], ?_, ?_, ?_⟩
  · refine ⟨by simp [Qlor, Real.cosh_sq_sub_sinh_sq], hcosh_eq, hsinh_eq, h.tanh_phi⟩
  · refine ⟨by simp [Qpos, Real.cos_sq_add_sin_sq], hcos_al, hsin_al, Real.tan_arctan u, ?_⟩
    intro hu0 hsin_eq
    rw [hsin_al] at hsin_eq
    have hsq1 : Real.sqrt (1 + u ^ 2) = 1 := by
      have : u / Real.sqrt (1 + u ^ 2) = u / 1 := by simpa using hsin_eq
      have hmul : u * 1 = u * Real.sqrt (1 + u ^ 2) := (div_eq_div_iff (Real.sqrt_pos.mpr h1pu).ne' one_ne_zero).mp this
      exact (mul_left_cancel₀ hu0 hmul).symm
    have hsq2 : 1 + u ^ 2 = 1 := by
      calc 1 + u ^ 2 = Real.sqrt (1 + u ^ 2) ^ 2 := (Real.sq_sqrt h1pu.le).symm
        _ = 1 ^ 2 := by rw [hsq1]
        _ = 1 := by norm_num
    have : u ^ 2 = 0 := by linarith
    exact hu0 (sq_eq_zero_iff.mp this)
  · refine ⟨by simp [Qpos, Real.cos_sq_add_sin_sq], hcos_th, h.sin_theta, ?_⟩
    have hch : Real.cosh h.phi ≠ 0 := (Real.cosh_pos h.phi).ne'
    exact eq_div_of_mul_eq hch (cos_theta_cosh_phi_eq_one h)

/-! ## §2 Restrictions of `cartanE n` (`n = 8, 9, 10`) to 2-planes -/

def delta9 : Fin 9 → ℤ := ![2, 3, 4, 6, 5, 4, 3, 2, 1]
def delta10 : Fin 10 → ℤ := ![2, 3, 4, 6, 5, 4, 3, 2, 1, 0]
def delta10' : Fin 10 → ℤ := ![2, 3, 4, 6, 5, 4, 3, 2, 1, 1]

private def cartanE8 (u v : Fin 8 → ℤ) : ℤ := pairE 8 u v
private def cartanE9 (u v : Fin 9 → ℤ) : ℤ := pairE 9 u v
private def cartanE10 (u v : Fin 10 → ℤ) : ℤ := pairE 10 u v

private lemma cartanE_det_8_9_10 :
    (cartanE 8).det = 1 ∧ (cartanE 9).det = 0 ∧ (cartanE 10).det = -1 := by
  have h8 : cartanE 8 = Physics.Stack.OneCubicAboveTheStack.cartanMat 8 := by
    rw [cartanE_eq_mathlib]; decide
  have h9 : cartanE 9 = Physics.Stack.OneCubicAboveTheStack.cartanMat 9 := by
    rw [cartanE_eq_mathlib]; decide
  have h10 : cartanE 10 = Physics.Stack.OneCubicAboveTheStack.cartanMat 10 := by
    rw [cartanE_eq_mathlib]; decide
  rw [h8, h9, h10]
  exact ⟨det_nine_minus_n.2.2.1, det_nine_minus_n.2.2.2.1, det_nine_minus_n.2.2.2.2.1⟩

private def e8_6 : Fin 8 → ℤ := Pi.single 6 1
private def e8_7 : Fin 8 → ℤ := Pi.single 7 1
private def e9_7 : Fin 9 → ℤ := Pi.single 7 1

theorem series_forms_at_8_9_10 :
    ((cartanE 8).det = 1 ∧ (cartanE 9).det = 0 ∧ (cartanE 10).det = -1) ∧
    (∀ t x : ℤ,
      let v := t • e8_6 + x • e8_7
      pairE 8 v v = 2 * t ^ 2 - 2 * t * x + 2 * x ^ 2 ∧
      ((t ≠ 0 ∨ x ≠ 0) → 0 < pairE 8 v v)) ∧
    (∀ t x : ℤ,
      let v := t • delta9 + x • e9_7
      pairE 9 v v = 2 * x ^ 2 ∧
      0 ≤ pairE 9 v v ∧
      (x = 0 → pairE 9 v v = 0)) ∧
    (∀ t x : ℤ,
      let eT := delta10 + delta10'
      let eX := delta10 - delta10'
      let v := t • eT + x • eX
      pairE 10 delta10 delta10 = 0 ∧
      pairE 10 delta10' delta10' = 0 ∧
      pairE 10 delta10 delta10' = -1 ∧
      pairE 10 v v = -2 * (t ^ 2 - x ^ 2)) := by
  refine ⟨cartanE_det_8_9_10, ?_, ?_, ?_⟩
  · intro t x
    have hq : pairE 8 (t • e8_6 + x • e8_7) (t • e8_6 + x • e8_7) =
        2 * t ^ 2 - 2 * t * x + 2 * x ^ 2 := by
      have h66 : pairE 8 e8_6 e8_6 = 2 := by decide
      have h67 : pairE 8 e8_6 e8_7 = -1 := by decide
      have h76 : pairE 8 e8_7 e8_6 = -1 := by decide
      have h77 : pairE 8 e8_7 e8_7 = 2 := by decide
      simp only [pairE, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
        dotProduct_smul, smul_dotProduct, smul_eq_mul] at h66 h67 h76 h77 ⊢
      rw [h66, h67, h76, h77]; ring
    refine ⟨hq, ?_⟩
    intro hne
    rw [hq]
    have hpos : 0 < (t - x) ^ 2 + t ^ 2 + x ^ 2 := by
      rcases hne with ht | hx
      · positivity
      · positivity
    linarith
  · intro t x
    have hq : pairE 9 (t • delta9 + x • e9_7) (t • delta9 + x • e9_7) = 2 * x ^ 2 := by
      have hdd : pairE 9 delta9 delta9 = 0 := by decide
      have hde : pairE 9 delta9 e9_7 = 0 := by decide
      have hed : pairE 9 e9_7 delta9 = 0 := by decide
      have hee : pairE 9 e9_7 e9_7 = 2 := by decide
      simp only [pairE, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
        dotProduct_smul, smul_dotProduct, smul_eq_mul] at hdd hde hed hee ⊢
      rw [hdd, hde, hed, hee]; ring
    refine ⟨hq, ?_, ?_⟩
    · rw [hq]; positivity
    · intro hx; rw [hq, hx]; norm_num
  · intro t x
    have hdd : pairE 10 delta10 delta10 = 0 := by decide
    have hdd' : pairE 10 delta10 delta10' = -1 := by decide
    have hd'd : pairE 10 delta10' delta10 = -1 := by decide
    have hd'd' : pairE 10 delta10' delta10' = 0 := by decide
    refine ⟨hdd, hd'd', hdd', ?_⟩
    simp only [pairE, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul,
      dotProduct_add, dotProduct_sub, add_dotProduct, sub_dotProduct,
      dotProduct_smul, smul_dotProduct, smul_eq_mul] at hdd hdd' hd'd hd'd' ⊢
    rw [hdd, hdd', hd'd, hd'd']; ring

end Physics.Counts.ThreeForms
