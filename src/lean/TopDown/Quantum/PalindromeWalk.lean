import TopDown.Quantum.LorentzOnNet
import TopDown.Dynamics.Body.MassLaw

/-!
# A step that alternates the order of the thirds has no cubic (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** QUA-128
**Shows:**
- `pal_re`: the half trace of the two moves together is `cos 2x · cos 2y · cos 2z`: exactly the field's symbol at the doubled momentum `2p`. (`pal_re_swap`: the other order of the two ticks gives the same.)
- `two_ticks_trace`, `pal_trace`, `pal_massless`, `pal_law`: for the two ticks with one flip angle `a` (`a = μ`, light at one link a tick, `θ = 0`): `U + U⁻¹ = 2(cos²a · R₁ − sin²a · R₂)·1`, a scalar, so the phases come in the pairs `±E₂` as for the old walk, `R₁ = cos 2x cos 2y cos 2z`, `R₂ = Re(w̃* w)` (`R2`).
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Quantum.PalindromeWalk

open Quaternion Matrix TopDown.Dynamics.Body.DiracWalk TopDown.Dynamics.Body.MassLaw TopDown.Quantum.LorentzOnNet TopDown.Statics.Green.GreenFunction

noncomputable section

/-! ## The two ticks as matrices -/

/-- The second tick uses `w₂`, the first `w₁`, same flip angle `a`. -/
theorem two_ticks_trace (a : ℝ) (w₁ w₂ : ℍ[ℝ]) :
    step a w₂ * step a w₁ + stepInv a w₁ * stepInv a w₂ =
      (2 * (Real.cos a ^ 2 * (w₂ * w₁).re - Real.sin a ^ 2 * (star w₂ * w₁).re) : ℝ) •
        (1 : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) := by
  apply mat2_ext
  · rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    show Real.cos a • w₂ * Real.cos a • w₁ + -(Real.sin a • star w₂) * Real.sin a • w₁ +
        (Real.cos a • star w₁ * Real.cos a • star w₂ + Real.sin a • star w₁ * -(Real.sin a • w₂)) =
      (2 * (Real.cos a ^ 2 * (w₂ * w₁).re - Real.sin a ^ 2 * (star w₂ * w₁).re) : ℝ) • (1 : ℍ[ℝ])
    ext <;> simp <;> ring
  · rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    show Real.cos a • w₂ * -(Real.sin a • star w₁) + -(Real.sin a • star w₂) * Real.cos a • star w₁ +
        (Real.cos a • star w₁ * Real.sin a • star w₂ + Real.sin a • star w₁ * Real.cos a • w₂) =
      (2 * (Real.cos a ^ 2 * (w₂ * w₁).re - Real.sin a ^ 2 * (star w₂ * w₁).re) : ℝ) • (0 : ℍ[ℝ])
    ext <;> simp <;> ring
  · rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    show Real.sin a • w₂ * Real.cos a • w₁ + Real.cos a • star w₂ * Real.sin a • w₁ +
        (-(Real.sin a • w₁) * Real.cos a • star w₂ + Real.cos a • w₁ * -(Real.sin a • w₂)) =
      (2 * (Real.cos a ^ 2 * (w₂ * w₁).re - Real.sin a ^ 2 * (star w₂ * w₁).re) : ℝ) • (0 : ℍ[ℝ])
    ext <;> simp <;> ring
  · rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    show Real.sin a • w₂ * -(Real.sin a • star w₁) + Real.cos a • star w₂ * Real.cos a • star w₁ +
        (-(Real.sin a • w₁) * Real.sin a • star w₂ + Real.cos a • w₁ * Real.cos a • w₂) =
      (2 * (Real.cos a ^ 2 * (w₂ * w₁).re - Real.sin a ^ 2 * (star w₂ * w₁).re) : ℝ) • (1 : ℍ[ℝ])
    ext <;> simp <;> ring

theorem pal_re (p : Fin 3 → ℝ) :
    (weylMirror p * weyl p).re = Real.cos (2 * p 0) * Real.cos (2 * p 1) * Real.cos (2 * p 2) := by
  simp [weylMirror, weyl, qx, qy, qz, Real.cos_two_mul']
  ring


def R2 (p : Fin 3 → ℝ) : ℝ := (star (weylMirror p) * weyl p).re


def palMat (a : ℝ) (p : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℍ[ℝ] := step a (weylMirror p) * step a (weyl p)
def palMatInv (a : ℝ) (p : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℍ[ℝ] := stepInv a (weyl p) * stepInv a (weylMirror p)

theorem palMat_unitary (a : ℝ) (p : Fin 3 → ℝ) : palMat a p * palMatInv a p = 1 := by
  unfold palMat palMatInv
  rw [mul_assoc, ← mul_assoc (step a (weyl p)), step_unitary _ (weyl_normSq p), one_mul,
    step_unitary _ (weylMirror_normSq p)]

theorem palMat_conjTranspose (a : ℝ) (p : Fin 3 → ℝ) : (palMat a p)ᴴ = palMatInv a p := by
  unfold palMat palMatInv
  rw [conjTranspose_mul, step_conjTranspose, step_conjTranspose]

theorem pal_trace (a : ℝ) (p : Fin 3 → ℝ) :
    palMat a p + palMatInv a p =
      (2 * (Real.cos a ^ 2 * (Real.cos (2 * p 0) * Real.cos (2 * p 1) * Real.cos (2 * p 2))
        - Real.sin a ^ 2 * R2 p) : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) := by
  unfold palMat palMatInv
  rw [two_ticks_trace, pal_re]
  rfl

theorem pal_massless (p : Fin 3 → ℝ) :
    palMat 0 p + palMatInv 0 p =
      (2 * (Real.cos (2 * p 0) * Real.cos (2 * p 1) * Real.cos (2 * p 2)) : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) := by
  rw [pal_trace]; simp

theorem pal_law (μ : ℝ) (p : Fin 3 → ℝ) :
    palMat μ p + palMatInv μ p =
      (2 - 4 * (Real.sin μ ^ 2 + Real.cos μ ^ 2 * ((1 - Real.cos (2 * p 0) * Real.cos (2 * p 1) * Real.cos (2 * p 2)) / 2)
        - Real.sin μ ^ 2 * ((1 - R2 p) / 2)) : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) := by
  rw [pal_trace]
  congr 1
  have := Real.sin_sq_add_cos_sq μ
  nlinarith [this]

theorem weylMirror_neg (p : Fin 3 → ℝ) : weylMirror (-p) = star (weyl p) := by
  ext <;> simp [weylMirror, weyl, qx, qy, qz] <;> ring

theorem weyl_neg (p : Fin 3 → ℝ) : weyl (-p) = star (weylMirror p) := by
  ext <;> simp [weylMirror, weyl, qx, qy, qz] <;> ring

theorem pal_re_even (p : Fin 3 → ℝ) : (weylMirror (-p) * weyl (-p)).re = (weylMirror p * weyl p).re := by
  rw [pal_re, pal_re]; simp [Real.cos_neg]

theorem R2_even (p : Fin 3 → ℝ) : R2 (-p) = R2 p := by
  unfold R2
  rw [weylMirror_neg, weyl_neg]
  simp only [star_star]
  have : (weyl p * star (weylMirror p)).re = (star (weylMirror p) * weyl p).re := by
    simp; ring
  exact this

theorem R2_swap (p : Fin 3 → ℝ) : (star (weyl p) * weylMirror p).re = R2 p := by
  unfold R2
  have : star (weyl p) * weylMirror p = star (star (weylMirror p) * weyl p) := by
    rw [star_mul, star_star]
  rw [this]; exact Quaternion.re_star _

theorem pal_re_swap (p : Fin 3 → ℝ) : (weyl p * weylMirror p).re = (weylMirror p * weyl p).re := by
  rw [pal_re]
  simp [weylMirror, weyl, qx, qy, qz, Real.cos_two_mul']
  ring

theorem pal_re_shift (x y z : ℝ) :
    (weylMirror ![x + Real.pi, y, z] * weyl ![x + Real.pi, y, z]).re = (weylMirror ![x, y, z] * weyl ![x, y, z]).re := by
  rw [pal_re, pal_re]
  have : 2 * (x + Real.pi) = 2 * x + 2 * Real.pi := by ring
  simp [this]

theorem old_doubler : (weyl ![Real.pi / 2, Real.pi / 2, Real.pi / 2]).re = 1 := by
  rw [weyl_re]; simp

theorem pal_at_old_doubler : (weylMirror ![Real.pi / 2, Real.pi / 2, Real.pi / 2] * weyl ![Real.pi / 2, Real.pi / 2, Real.pi / 2]).re = -1 := by
  rw [pal_re]
  have : 2 * (Real.pi / 2) = Real.pi := by ring
  simp [this]

theorem pal_new_zero : (weylMirror ![Real.pi / 2, Real.pi / 2, 0] * weyl ![Real.pi / 2, Real.pi / 2, 0]).re = 1 ∧
    (weyl ![Real.pi / 2, Real.pi / 2, 0]).re = 0 := by
  rw [pal_re, weyl_re]
  have : 2 * (Real.pi / 2) = Real.pi := by ring
  simp [this]


/-! ## The expansion: no cubic -/

theorem pal_D {x y z : ℝ} (hx : |x| ≤ 1 / 2) (hy : |y| ≤ 1 / 2) (hz : |z| ≤ 1 / 2) :
    |(1 - Real.cos (2 * x) * Real.cos (2 * y) * Real.cos (2 * z)) / 2 -
      ((x ^ 2 + y ^ 2 + z ^ 2) - ((x ^ 2 + y ^ 2 + z ^ 2) ^ 2
        + 4 * (x ^ 2 * y ^ 2 + x ^ 2 * z ^ 2 + y ^ 2 * z ^ 2)) / 3)|
      ≤ 4 * (x ^ 2 + y ^ 2 + z ^ 2) ^ 3 / 5 := by
  have hx1 : |2 * x| ≤ 1 := by rw [abs_mul]; norm_num; linarith
  have hy1 : |2 * y| ≤ 1 := by rw [abs_mul]; norm_num; linarith
  have hz1 : |2 * z| ≤ 1 := by rw [abs_mul]; norm_num; linarith
  have h := field_symbol hx1 hy1 hz1
  have e : (1 - Real.cos (2 * x) * Real.cos (2 * y) * Real.cos (2 * z)) / 2 -
      ((x ^ 2 + y ^ 2 + z ^ 2) - ((x ^ 2 + y ^ 2 + z ^ 2) ^ 2
        + 4 * (x ^ 2 * y ^ 2 + x ^ 2 * z ^ 2 + y ^ 2 * z ^ 2)) / 3) =
      ((1 - Real.cos (2 * x) * Real.cos (2 * y) * Real.cos (2 * z)) -
        (((2 * x) ^ 2 + (2 * y) ^ 2 + (2 * z) ^ 2) / 2 - ((2 * x) ^ 4 + (2 * y) ^ 4 + (2 * z) ^ 4) / 24
          - ((2 * x) ^ 2 * (2 * y) ^ 2 + (2 * x) ^ 2 * (2 * z) ^ 2 + (2 * y) ^ 2 * (2 * z) ^ 2) / 4)) / 2 := by
    ring
  have e2 : ((2 * x) ^ 2 + (2 * y) ^ 2 + (2 * z) ^ 2) ^ 3 / 40 / 2 = 4 * (x ^ 2 + y ^ 2 + z ^ 2) ^ 3 / 5 := by
    ring
  rw [e, abs_div, abs_two, ← e2]
  linarith

theorem pal_E2 {x y z E : ℝ} (hx : |x| ≤ 1 / 4) (hy : |y| ≤ 1 / 4) (hz : |z| ≤ 1 / 4)
    (hE : |E| ≤ 1) (hc : Real.cos E = Real.cos (2 * x) * Real.cos (2 * y) * Real.cos (2 * z)) :
    |E ^ 2 / 4 - ((x ^ 2 + y ^ 2 + z ^ 2) - 4 * (x ^ 2 * y ^ 2 + x ^ 2 * z ^ 2 + y ^ 2 * z ^ 2) / 3)|
      ≤ 16 * (x ^ 2 + y ^ 2 + z ^ 2) ^ 3 / 5 := by
  have hx1 : |2 * x| ≤ 1 / 2 := by rw [abs_mul]; norm_num; linarith
  have hy1 : |2 * y| ≤ 1 / 2 := by rw [abs_mul]; norm_num; linarith
  have hz1 : |2 * z| ≤ 1 / 2 := by rw [abs_mul]; norm_num; linarith
  have h := field_omega hx1 hy1 hz1 hE hc
  have e : E ^ 2 / 4 - ((x ^ 2 + y ^ 2 + z ^ 2) - 4 * (x ^ 2 * y ^ 2 + x ^ 2 * z ^ 2 + y ^ 2 * z ^ 2) / 3) =
      (E ^ 2 - (((2 * x) ^ 2 + (2 * y) ^ 2 + (2 * z) ^ 2)
        - ((2 * x) ^ 2 * (2 * y) ^ 2 + (2 * x) ^ 2 * (2 * z) ^ 2 + (2 * y) ^ 2 * (2 * z) ^ 2) / 3)) / 4 := by
    ring
  have e2 : ((2 * x) ^ 2 + (2 * y) ^ 2 + (2 * z) ^ 2) ^ 3 / 5 / 4 = 16 * (x ^ 2 + y ^ 2 + z ^ 2) ^ 3 / 5 := by
    ring
  rw [e, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 4), ← e2]
  linarith


/-! ## On the lattice -/

def mirrorMove (ψ : Z3 → ℍ[ℝ]) : Z3 → ℍ[ℝ] := move Kq 2 (move Jq 1 (move Iq 0 ψ))
def mirrorInv (ψ : Z3 → ℍ[ℝ]) : Z3 → ℍ[ℝ] := moveInv Iq 0 (moveInv Jq 1 (moveInv Kq 2 ψ))

def mirrorStep (a : Z3 → ℝ) (Ψ : (Z3 → ℍ[ℝ]) × (Z3 → ℍ[ℝ])) : (Z3 → ℍ[ℝ]) × (Z3 → ℍ[ℝ]) :=
  (fun n => Real.cos (a n) • mirrorMove Ψ.1 n - Real.sin (a n) • mirrorInv Ψ.2 n,
   fun n => Real.sin (a n) • mirrorMove Ψ.1 n + Real.cos (a n) • mirrorInv Ψ.2 n)

def palStep (a : Z3 → ℝ) (Ψ : (Z3 → ℍ[ℝ]) × (Z3 → ℍ[ℝ])) : (Z3 → ℍ[ℝ]) × (Z3 → ℍ[ℝ]) :=
  mirrorStep a (latticeStep a Ψ)

theorem mirrorMove_pw (p : Fin 3 → ℝ) (χ : ℍ[ℝ]) : mirrorMove (pw p χ) = pw p (weylMirror p * χ) := by
  unfold mirrorMove weylMirror
  rw [move_pw, move_pw, move_pw, qx_eq, qy_eq, qz_eq, mul_assoc, mul_assoc]

theorem mirrorInv_pw (p : Fin 3 → ℝ) (χ : ℍ[ℝ]) :
    mirrorInv (pw p χ) = pw p (star (weylMirror p) * χ) := by
  unfold mirrorInv weylMirror
  rw [moveInv_pw, moveInv_pw, moveInv_pw, qx_star, qy_star, qz_star, star_mul, star_mul, mul_assoc, mul_assoc]

/-- vector form of one step -/
def stepVec (a : ℝ) (w : ℍ[ℝ]) (χ : ℍ[ℝ] × ℍ[ℝ]) : ℍ[ℝ] × ℍ[ℝ] :=
  (Real.cos a • w * χ.1 + -(Real.sin a • star w) * χ.2, Real.sin a • w * χ.1 + Real.cos a • star w * χ.2)

theorem mirrorStep_pw (a : ℝ) (p : Fin 3 → ℝ) (χ₁ χ₂ : ℍ[ℝ]) :
    mirrorStep (fun _ => a) (pw p χ₁, pw p χ₂) =
      (pw p (stepVec a (weylMirror p) (χ₁, χ₂)).1, pw p (stepVec a (weylMirror p) (χ₁, χ₂)).2) := by
  unfold mirrorStep stepVec
  rw [mirrorMove_pw, mirrorInv_pw]
  refine Prod.ext ?_ ?_
  · funext n
    simp only [pw, add_mul, neg_mul, smul_mul_assoc, sub_eq_add_neg]
  · funext n
    simp only [pw, add_mul, smul_mul_assoc]

theorem latticeStep_pw' (a : ℝ) (p : Fin 3 → ℝ) (χ₁ χ₂ : ℍ[ℝ]) :
    latticeStep (fun _ => a) (pw p χ₁, pw p χ₂) =
      (pw p (stepVec a (weyl p) (χ₁, χ₂)).1, pw p (stepVec a (weyl p) (χ₁, χ₂)).2) :=
  latticeStep_pw a p χ₁ χ₂

theorem palStep_pw (a : ℝ) (p : Fin 3 → ℝ) (χ₁ χ₂ : ℍ[ℝ]) :
    palStep (fun _ => a) (pw p χ₁, pw p χ₂) =
      (pw p (stepVec a (weylMirror p) (stepVec a (weyl p) (χ₁, χ₂))).1,
       pw p (stepVec a (weylMirror p) (stepVec a (weyl p) (χ₁, χ₂))).2) := by
  unfold palStep
  rw [latticeStep_pw', mirrorStep_pw]

/-! locality -/
theorem mirrorMove_local {ψ φ : Z3 → ℍ[ℝ]} {n : Z3} (h : ∀ e ∈ steps, ψ (n + e) = φ (n + e)) :
    mirrorMove ψ n = mirrorMove φ n := by
  unfold mirrorMove
  apply move_congr <;> apply move_congr <;> apply move_congr <;>
    (apply leaf h; rw [TopDown.Statics.Green.GreenSlopeBcc.mem_steps_iff]; intro i; fin_cases i <;> simp [ax])

theorem mirrorInv_local {ψ φ : Z3 → ℍ[ℝ]} {n : Z3} (h : ∀ e ∈ steps, ψ (n + e) = φ (n + e)) :
    mirrorInv ψ n = mirrorInv φ n := by
  unfold mirrorInv
  apply moveInv_congr <;> apply moveInv_congr <;> apply moveInv_congr <;>
    (apply leaf h; rw [TopDown.Statics.Green.GreenSlopeBcc.mem_steps_iff]; intro i; fin_cases i <;> simp [ax])

theorem mirrorStep_local (a : Z3 → ℝ) {Ψ Φ : (Z3 → ℍ[ℝ]) × (Z3 → ℍ[ℝ])} {n : Z3}
    (h1 : ∀ e ∈ steps, Ψ.1 (n + e) = Φ.1 (n + e)) (h2 : ∀ e ∈ steps, Ψ.2 (n + e) = Φ.2 (n + e)) :
    (mirrorStep a Ψ).1 n = (mirrorStep a Φ).1 n ∧ (mirrorStep a Ψ).2 n = (mirrorStep a Φ).2 n := by
  unfold mirrorStep
  simp only
  rw [mirrorMove_local h1, mirrorInv_local h2]
  exact ⟨rfl, rfl⟩

theorem palStep_local (a : Z3 → ℝ) {Ψ Φ : (Z3 → ℍ[ℝ]) × (Z3 → ℍ[ℝ])} {n : Z3}
    (h1 : ∀ e ∈ steps, ∀ e' ∈ steps, Ψ.1 (n + e + e') = Φ.1 (n + e + e'))
    (h2 : ∀ e ∈ steps, ∀ e' ∈ steps, Ψ.2 (n + e + e') = Φ.2 (n + e + e')) :
    (palStep a Ψ).1 n = (palStep a Φ).1 n ∧ (palStep a Ψ).2 n = (palStep a Φ).2 n := by
  unfold palStep
  apply mirrorStep_local
  · intro e he
    exact (latticeStep_local a (n := n + e) (fun e' he' => h1 e he e' he')
      (fun e' he' => h2 e he e' he')).1
  · intro e he
    exact (latticeStep_local a (n := n + e) (fun e' he' => h1 e he e' he')
      (fun e' he' => h2 e he e' he')).2


/-! norm -/
theorem mirrorMove_fin {ψ : Z3 → ℍ[ℝ]} (hψ : Fin0 ψ) : Fin0 (mirrorMove ψ) :=
  move_fin _ _ (move_fin _ _ (move_fin _ _ hψ))

theorem mirrorInv_fin {ψ : Z3 → ℍ[ℝ]} (hψ : Fin0 ψ) : Fin0 (mirrorInv ψ) :=
  moveInv_fin _ _ (moveInv_fin _ _ (moveInv_fin _ _ hψ))

theorem mirrorMove_norm {ψ : Z3 → ℍ[ℝ]} (hψ : Fin0 ψ) :
    ∑' n, normSq (mirrorMove ψ n) = ∑' n, normSq (ψ n) := by
  unfold mirrorMove
  rw [move_norm (Or.inr (Or.inr rfl)) 2 (move_fin _ _ (move_fin _ _ hψ)),
    move_norm (Or.inr (Or.inl rfl)) 1 (move_fin _ _ hψ), move_norm (Or.inl rfl) 0 hψ]

theorem mirrorInv_norm {ψ : Z3 → ℍ[ℝ]} (hψ : Fin0 ψ) :
    ∑' n, normSq (mirrorInv ψ n) = ∑' n, normSq (ψ n) := by
  unfold mirrorInv
  rw [moveInv_norm (Or.inl rfl) 0 (moveInv_fin _ _ (moveInv_fin _ _ hψ)),
    moveInv_norm (Or.inr (Or.inl rfl)) 1 (moveInv_fin _ _ hψ), moveInv_norm (Or.inr (Or.inr rfl)) 2 hψ]

theorem mirrorStep_norm (a : Z3 → ℝ) {Ψ : (Z3 → ℍ[ℝ]) × (Z3 → ℍ[ℝ])} (h1 : Fin0 Ψ.1) (h2 : Fin0 Ψ.2) :
    ∑' n, (normSq ((mirrorStep a Ψ).1 n) + normSq ((mirrorStep a Ψ).2 n)) =
      ∑' n, normSq (Ψ.1 n) + ∑' n, normSq (Ψ.2 n) := by
  have hrot : ∀ n, normSq ((mirrorStep a Ψ).1 n) + normSq ((mirrorStep a Ψ).2 n) =
      normSq (mirrorMove Ψ.1 n) + normSq (mirrorInv Ψ.2 n) := by
    intro n
    exact rot_sq _ _ (by rw [add_comm]; exact Real.sin_sq_add_cos_sq (a n)) _ _
  have hf1 : Fin0 (mirrorMove Ψ.1) := mirrorMove_fin h1
  have hf2 : Fin0 (mirrorInv Ψ.2) := mirrorInv_fin h2
  have s1 : Summable fun n => normSq (mirrorMove Ψ.1 n) := by
    have := fin_comp hf1 (fun χ => normSq χ) (by simp) 0
    simp only [add_zero] at this
    exact summable_of_hasFiniteSupport this
  have s2 : Summable fun n => normSq (mirrorInv Ψ.2 n) := by
    have := fin_comp hf2 (fun χ => normSq χ) (by simp) 0
    simp only [add_zero] at this
    exact summable_of_hasFiniteSupport this
  rw [tsum_congr hrot, Summable.tsum_add s1 s2, mirrorMove_norm h1, mirrorInv_norm h2]

theorem latticeStep_fin (a : Z3 → ℝ) {Ψ : (Z3 → ℍ[ℝ]) × (Z3 → ℍ[ℝ])} (h1 : Fin0 Ψ.1) (h2 : Fin0 Ψ.2) :
    Fin0 (latticeStep a Ψ).1 ∧ Fin0 (latticeStep a Ψ).2 := by
  have hf1 : Fin0 (weylMove Ψ.1) := move_fin _ _ (move_fin _ _ (move_fin _ _ h1))
  have hf2 : Fin0 (weylInv Ψ.2) := moveInv_fin _ _ (moveInv_fin _ _ (moveInv_fin _ _ h2))
  have sub : ∀ f g : Z3 → ℍ[ℝ], Fin0 f → Fin0 g → ∀ F : Z3 → ℍ[ℝ], (∀ n, F n ≠ 0 → f n ≠ 0 ∨ g n ≠ 0) → Fin0 F := by
    intro f g hf hg F hF
    refine (hf.union hg).subset fun n hn => ?_
    by_cases h : f n = 0
    · right; simpa [Function.mem_support, h] using hF n hn
    · left; exact h
  refine ⟨sub _ _ hf1 hf2 _ fun n hn => ?_, sub _ _ hf1 hf2 _ fun n hn => ?_⟩
  · by_contra hc; push Not at hc; apply hn; simp [latticeStep, hc.1, hc.2]
  · by_contra hc; push Not at hc; apply hn; simp [latticeStep, hc.1, hc.2]

/-- **Two ticks keep the sum of squares.** -/
theorem palStep_norm (a : Z3 → ℝ) {Ψ : (Z3 → ℍ[ℝ]) × (Z3 → ℍ[ℝ])} (h1 : Fin0 Ψ.1) (h2 : Fin0 Ψ.2) :
    ∑' n, (normSq ((palStep a Ψ).1 n) + normSq ((palStep a Ψ).2 n)) =
      ∑' n, normSq (Ψ.1 n) + ∑' n, normSq (Ψ.2 n) := by
  obtain ⟨f1, f2⟩ := latticeStep_fin a h1 h2
  unfold palStep
  have s1 : Summable fun n => normSq ((latticeStep a Ψ).1 n) := by
    have := fin_comp f1 (fun χ => normSq χ) (by simp) 0
    simp only [add_zero] at this
    exact summable_of_hasFiniteSupport this
  have s2 : Summable fun n => normSq ((latticeStep a Ψ).2 n) := by
    have := fin_comp f2 (fun χ => normSq χ) (by simp) 0
    simp only [add_zero] at this
    exact summable_of_hasFiniteSupport this
  rw [mirrorStep_norm a f1 f2, ← Summable.tsum_add s1 s2, latticeStep_norm a h1 h2]


end
end TopDown.Quantum.PalindromeWalk
