import TopDown.Dynamics.Body.DirectionOctonion

/-!
# The ruler's turn is forced (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOD-036
**Shows:**
- Formalises top-down statements including hI, hJ, hK, hIJ, hKK, quat_decomp.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Dynamics.Body.RulerForced

open Quaternion TopDown.Dynamics.Body.MassLaw TopDown.Dynamics.Body.BodyOctonion TopDown.Dynamics.Body.DirectionOctonion
open TopDown.Dynamics.Body.DiracWalk (Iq Jq Kq)

noncomputable section

theorem hI : star Iq = -Iq := by ext <;> simp [Iq]
theorem hJ : star Jq = -Jq := by ext <;> simp [Jq]
theorem hK : star Kq = -Kq := by ext <;> simp [Kq]
theorem hIJ : Iq * Jq = Kq := by ext <;> simp [Iq, Jq, Kq]
theorem hKK : Kq * Kq = -1 := by ext <;> simp [Kq]

theorem quat_decomp (x : ℍ[ℝ]) : x = x.re • 1 + x.imI • Iq + x.imJ • Jq + x.imK • Kq := by
  ext <;> simp [Iq, Jq, Kq]

theorem Lo_q0 (q x y : ℍ[ℝ]) : Lo (q, 0) (x, y) = (q * x, star q * y) := by simp [omul]
theorem Lo_01 (x y : ℍ[ℝ]) : Lo (0, 1) (x, y) = (-y, x) := by simp [omul]
theorem Lo_0I (x y : ℍ[ℝ]) : Lo (0, Iq) (x, y) = (y * Iq, x * Iq) := by simp [omul, hI]

/-- A map of quaternions that anticommutes with multiplying by `i`, `j` and `k` from the left is
zero. -/
theorem zero_of_anti (g : ℍ[ℝ] → ℍ[ℝ]) (gI : ∀ x, g (Iq * x) = -(Iq * g x))
    (gJ : ∀ x, g (Jq * x) = -(Jq * g x)) (gK : ∀ x, g (Kq * x) = -(Kq * g x)) : ∀ x, g x = 0 := by
  intro x
  have h1 : g (Kq * x) = Kq * g x := by
    rw [← hIJ, mul_assoc, gI, gJ, mul_neg, neg_neg, mul_assoc]
  have h2 : Kq * g x = 0 := by
    have := gK x
    rw [h1] at this
    have h3 : (2 : ℝ) • (Kq * g x) = 0 := by rw [two_smul]; nth_rewrite 2 [this]; simp
    exact (smul_eq_zero.mp h3).resolve_left (by norm_num)
  have h4 : Kq * (Kq * g x) = -g x := by rw [← mul_assoc, hKK, neg_mul, one_mul]
  rw [h2, mul_zero] at h4
  exact neg_eq_zero.mp h4.symm

/-- A linear map of quaternions that commutes with multiplying by `i`, `j` and `k` from the left
is multiplying from the right by its value at one. -/
theorem right_mul_of_comm (g : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]) (gI : ∀ x, g (Iq * x) = Iq * g x)
    (gJ : ∀ x, g (Jq * x) = Jq * g x) (gK : ∀ x, g (Kq * x) = Kq * g x) : ∀ x, g x = x * g 1 := by
  intro x
  have e1 := gI 1
  have e2 := gJ 1
  have e3 := gK 1
  rw [mul_one] at e1 e2 e3
  conv_lhs => rw [quat_decomp x]
  conv_rhs => rw [quat_decomp x]
  simp only [map_add, map_smul, e1, e2, e3, add_mul, smul_mul_assoc, one_mul]

/-- **The ruler's turn is forced.** A linear map `A` of the body's pair of quaternions that
anticommutes with the three moves and with the mass, keeps the phase, and squares to minus one, is
multiplication by the unit `(0, i)` or by its negative. -/
theorem ruler_unit_forced (A : Module.End ℝ (ℍ[ℝ] × ℍ[ℝ]))
    (aI : A * Lo (Iq, 0) = -(Lo (Iq, 0) * A)) (aJ : A * Lo (Jq, 0) = -(Lo (Jq, 0) * A))
    (aK : A * Lo (Kq, 0) = -(Lo (Kq, 0) * A)) (aM : A * Lo (0, 1) = -(Lo (0, 1) * A))
    (ph : ∀ Ψ : ℍ[ℝ] × ℍ[ℝ], A (Ψ.1 * Iq, Ψ.2 * Iq) = ((A Ψ).1 * Iq, (A Ψ).2 * Iq))
    (sq : A * A = -1) : A = Lo (0, Iq) ∨ A = -Lo (0, Iq) := by
  -- the hypotheses at a point
  have pt : ∀ q : ℍ[ℝ], A * Lo (q, 0) = -(Lo (q, 0) * A) →
      ∀ x y, A (q * x, star q * y) = (-(q * (A (x, y)).1), -(star q * (A (x, y)).2)) := by
    intro q h x y
    have := congrArg (fun F : Module.End ℝ (ℍ[ℝ] × ℍ[ℝ]) => F (x, y)) h
    simp only [Module.End.mul_apply, LinearMap.neg_apply] at this
    rw [Lo_q0] at this
    rw [this, ← Prod.mk.eta (p := A (x, y)), Lo_q0]
    simp
  have pI := pt Iq aI
  have pJ := pt Jq aJ
  have pK := pt Kq aK
  -- the four blocks
  have g11 : ∀ x, (A (x, 0)).1 = 0 := by
    refine zero_of_anti (fun x => (A (x, 0)).1) ?_ ?_ ?_
    · intro x; have := congrArg Prod.fst (pI x 0); simpa using this
    · intro x; have := congrArg Prod.fst (pJ x 0); simpa using this
    · intro x; have := congrArg Prod.fst (pK x 0); simpa using this
  have g22 : ∀ y, (A (0, y)).2 = 0 := by
    have key : ∀ q : ℍ[ℝ], star q = -q → (∀ x y, A (q * x, star q * y)
        = (-(q * (A (x, y)).1), -(star q * (A (x, y)).2))) →
        ∀ y, (A (0, q * y)).2 = -(q * (A (0, y)).2) := by
      intro q hq h y
      have := congrArg Prod.snd (h 0 (-y))
      simp only [mul_zero, hq, neg_mul, mul_neg, neg_neg] at this
      rw [this]
      have hneg : A (0, -y) = -A (0, y) := by
        rw [show ((0 : ℍ[ℝ]), -y) = -((0 : ℍ[ℝ]), y) by simp, map_neg]
      rw [hneg]; simp
    exact zero_of_anti (fun y => (A (0, y)).2) (key Iq hI pI) (key Jq hJ pJ) (key Kq hK pK)
  let g21 : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] := (LinearMap.snd ℝ ℍ[ℝ] ℍ[ℝ]).comp (A.comp (LinearMap.inl ℝ ℍ[ℝ] ℍ[ℝ]))
  let g12 : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] := (LinearMap.fst ℝ ℍ[ℝ] ℍ[ℝ]).comp (A.comp (LinearMap.inr ℝ ℍ[ℝ] ℍ[ℝ]))
  have g21c : ∀ q : ℍ[ℝ], star q = -q → (∀ x y, A (q * x, star q * y)
      = (-(q * (A (x, y)).1), -(star q * (A (x, y)).2))) → ∀ x, g21 (q * x) = q * g21 x := by
    intro q hq h x
    have := congrArg Prod.snd (h x 0)
    simp only [mul_zero, hq, neg_mul, neg_neg] at this
    simpa [g21] using this
  have g12c : ∀ q : ℍ[ℝ], star q = -q → (∀ x y, A (q * x, star q * y)
      = (-(q * (A (x, y)).1), -(star q * (A (x, y)).2))) → ∀ y, g12 (q * y) = q * g12 y := by
    intro q hq h y
    have := congrArg Prod.fst (h 0 (-y))
    simp only [mul_zero, hq, neg_mul, mul_neg, neg_neg] at this
    have hneg : A (0, -y) = -A (0, y) := by
      rw [show ((0 : ℍ[ℝ]), -y) = -((0 : ℍ[ℝ]), y) by simp, map_neg]
    rw [hneg] at this
    simpa [g12] using this
  set a : ℍ[ℝ] := g21 1 with ha
  set b : ℍ[ℝ] := g12 1 with hb
  have r21 := right_mul_of_comm g21 (g21c Iq hI pI) (g21c Jq hJ pJ) (g21c Kq hK pK)
  have r12 := right_mul_of_comm g12 (g12c Iq hI pI) (g12c Jq hJ pJ) (g12c Kq hK pK)
  have form : ∀ x y, A (x, y) = (y * b, x * a) := by
    intro x y
    have hsplit : ((x, y) : ℍ[ℝ] × ℍ[ℝ]) = (x, 0) + (0, y) := by simp
    rw [hsplit, map_add]
    refine Prod.ext ?_ ?_
    · have h1 := g11 x
      have h2 : (A (0, y)).1 = y * b := r12 y
      simp [h1, h2]
    · have h1 : (A (x, 0)).2 = x * a := r21 x
      have h2 := g22 y
      simp [h1, h2]
  -- the mass: a = b
  have hab : b = a := by
    have := congrArg (fun F : Module.End ℝ (ℍ[ℝ] × ℍ[ℝ]) => F (1, 0)) aM
    simp only [Module.End.mul_apply, LinearMap.neg_apply, Lo_01, form] at this
    have := congrArg Prod.fst this
    simpa using this
  -- the phase: a commutes with i
  have hci : Iq * a = a * Iq := by
    have := congrArg Prod.fst (ph (0, 1))
    simp only [form, zero_mul, one_mul, hab] at this
    exact this
  -- the square: a a = -1
  have hsq : a * a = -1 := by
    have := congrArg (fun F : Module.End ℝ (ℍ[ℝ] × ℍ[ℝ]) => F (1, 0)) sq
    simp only [Module.End.mul_apply, LinearMap.neg_apply, Module.End.one_apply, form, hab] at this
    have := congrArg Prod.fst this
    simpa using this
  -- so a = i or a = -i
  have cJ : a.imJ = 0 := by
    have := congrArg (fun z : ℍ[ℝ] => z.imK) hci
    simp [Iq] at this; linarith
  have cK : a.imK = 0 := by
    have := congrArg (fun z : ℍ[ℝ] => z.imJ) hci
    simp [Iq] at this; linarith
  have s0 := congrArg (fun z : ℍ[ℝ] => z.re) hsq
  have s1 := congrArg (fun z : ℍ[ℝ] => z.imI) hsq
  simp [cJ, cK] at s0 s1
  have hre : a.re = 0 := by
    by_contra hne
    have hi0 : a.imI = 0 := by
      have : a.re * a.imI = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left hne
    rw [hi0] at s0
    nlinarith [sq_nonneg a.re]
  have him : a.imI = 1 ∨ a.imI = -1 := by
    rw [hre] at s0
    have : (a.imI - 1) * (a.imI + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h | h
    · left; linarith
    · right; linarith
  rcases him with h | h
  · left
    have ea : a = Iq := by ext <;> simp [Iq, hre, h, cJ, cK]
    refine LinearMap.ext fun Ψ => ?_
    rw [← Prod.mk.eta (p := Ψ), form, Lo_0I, hab, ea]
  · right
    have ea : a = -Iq := by ext <;> simp [Iq, hre, h, cJ, cK]
    refine LinearMap.ext fun Ψ => ?_
    rw [← Prod.mk.eta (p := Ψ), form, LinearMap.neg_apply, Lo_0I, hab, ea]
    simp

end

end TopDown.Dynamics.Body.RulerForced
