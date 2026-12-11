import TopDown.Chi.StepQIsStepE
import TopDown.Rule.FourLinks

/-!
# The step that swaps the two χ (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOT-112
**Shows:**
- Formalises top-down statements including swapStep_apply, swapStepInv_apply, swapStep_inv, swap_shares, swapV_omul_only, swapStep_sq_apply.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Chi.SwapStep

open Quaternion TopDown.Dynamics.Body.MassLaw TopDown.Dynamics.Body.DwellFlip TopDown.Dynamics.Body.DiracWalk

noncomputable section

/-- **The swap with a spin turn**: `(P, M) ↦ (c₁·M, c₂·P)`. -/
def swapV (c₁ c₂ : ℍ[ℝ]) : Module.End ℝ Amp :=
  ((LinearMap.mulLeft ℝ c₁).comp (LinearMap.snd ℝ ℍ[ℝ] ℍ[ℝ])).prod
    ((LinearMap.mulLeft ℝ c₂).comp (LinearMap.fst ℝ ℍ[ℝ] ℍ[ℝ]))

/-- **The swapping step**: the move, then the swap with a spin turn. -/
def swapStep (c₁ c₂ w : ℍ[ℝ]) : Module.End ℝ Amp := swapV c₁ c₂ * mvE w

/-- The swapping step undone. -/
def swapStepInv (c₁ c₂ w : ℍ[ℝ]) : Module.End ℝ Amp := mvE (star w) * swapV (star c₂) (star c₁)

/-- A turn about the second axis `j`: `cos t + sin t·j`. -/
def jturn (t : ℝ) : ℍ[ℝ] := ⟨Real.cos t, 0, Real.sin t, 0⟩

theorem swapStep_apply (c₁ c₂ w P M : ℍ[ℝ]) :
    swapStep c₁ c₂ w (P, M) = (c₁ * (star w * M), c₂ * (w * P)) := by
  simp [swapStep, swapV, mvE]

theorem swapStepInv_apply (c₁ c₂ w P M : ℍ[ℝ]) :
    swapStepInv c₁ c₂ w (P, M) = (star w * (star c₂ * M), w * (star c₁ * P)) := by
  simp [swapStepInv, swapV, mvE]

/-- **The step is undone** by `swapStepInv` when the turns and the move have size one. -/
theorem swapStep_inv {c₁ c₂ w : ℍ[ℝ]} (h1 : normSq c₁ = 1) (h2 : normSq c₂ = 1)
    (hw : normSq w = 1) : swapStep c₁ c₂ w * swapStepInv c₁ c₂ w = 1 := by
  apply end_ext; intro P M
  rw [Module.End.mul_apply, swapStepInv_apply, swapStep_apply]
  simp only [Module.End.one_apply]
  refine Prod.ext ?_ ?_
  · show c₁ * (star w * (w * (star c₁ * P))) = P
    rw [← mul_assoc (star w), unit_star_mul hw, one_mul, ← mul_assoc, unit_mul_star h1, one_mul]
  · show c₂ * (w * (star w * (star c₂ * M))) = M
    rw [← mul_assoc w, unit_mul_star hw, one_mul, ← mul_assoc, unit_mul_star h2, one_mul]

/-- **The two χ change places fully every tick.** -/
theorem swap_shares {c₁ c₂ w : ℍ[ℝ]} (h1 : normSq c₁ = 1) (h2 : normSq c₂ = 1)
    (hw : normSq w = 1) (P M : ℍ[ℝ]) :
    normSq (swapStep c₁ c₂ w (P, M)).1 = normSq M ∧ normSq (swapStep c₁ c₂ w (P, M)).2 = normSq P := by
  rw [swapStep_apply]
  simp [map_mul, normSq_star, h1, h2, hw]

/-- **The swap is one octonion from the left only without a spin turn**: if
`swapV c₁ c₂ = omul o` then `c₂` is a plain number and `c₁ = −c₂`. -/
theorem swapV_omul_only (c₁ c₂ : ℍ[ℝ]) (o : ℍ[ℝ] × ℍ[ℝ]) (h : ∀ Ψ, swapV c₁ c₂ Ψ = omul o Ψ) :
    c₂ = (c₂.re : ℍ[ℝ]) ∧ c₁ = -c₂ := by
  have e10 := h (1, 0)
  have e01 := h (0, 1)
  have ei := h (Iq, 0)
  have ej := h (Jq, 0)
  obtain ⟨o1, o2⟩ := o
  simp [swapV, omul, Prod.ext_iff] at e10 e01 ei ej
  obtain ⟨-, hb⟩ := e10
  subst hb
  have ei2 := ei.2
  have ej2 := ej.2
  have hre : c₂ = (c₂.re : ℍ[ℝ]) := by
    have a1 := congrArg (fun q : ℍ[ℝ] => q.imJ) ei2
    have a2 := congrArg (fun q : ℍ[ℝ] => q.imK) ei2
    have a3 := congrArg (fun q : ℍ[ℝ] => q.imI) ej2
    have a4 := congrArg (fun q : ℍ[ℝ] => q.imK) ej2
    simp [Iq, Jq] at a1 a2 a3 a4
    ext <;> simp <;> linarith
  refine ⟨hre, ?_⟩
  rw [e01.1]
  have hs : star c₂ = c₂ := by rw [hre, Quaternion.star_coe]
  rw [hs]

/-- **Two ticks keep the two χ apart.** -/
theorem swapStep_sq_apply (c₁ c₂ w P M : ℍ[ℝ]) :
    (swapStep c₁ c₂ w * swapStep c₁ c₂ w) (P, M) =
      (c₁ * star w * c₂ * w * P, c₂ * w * c₁ * star w * M) := by
  rw [Module.End.mul_apply, swapStep_apply, swapStep_apply]
  simp only [mul_assoc]

lemma re_mul_comm (x y : ℍ[ℝ]) : (x * y).re = (y * x).re := by
  simp only [Quaternion.re_mul]; ring

/-- **The law of the swapping step**: two ticks plus their undoing is `2·Re(c₁ w̄ c₂ w)`. -/
theorem swap_law (c₁ c₂ w : ℍ[ℝ]) :
    swapStep c₁ c₂ w * swapStep c₁ c₂ w + swapStepInv c₁ c₂ w * swapStepInv c₁ c₂ w =
      (2 * (c₁ * star w * c₂ * w).re) • (1 : Module.End ℝ Amp) := by
  have hB : (c₂ * w * c₁ * star w).re = (c₁ * star w * c₂ * w).re := by
    rw [show c₂ * w * c₁ * star w = (c₂ * w) * (c₁ * star w) by simp only [mul_assoc],
      re_mul_comm, show c₁ * star w * (c₂ * w) = c₁ * star w * c₂ * w by simp only [mul_assoc]]
  apply end_ext; intro P M
  rw [LinearMap.add_apply, swapStep_sq_apply, Module.End.mul_apply, swapStepInv_apply,
    swapStepInv_apply]
  simp only [LinearMap.smul_apply, Module.End.one_apply, Prod.mk_add_mk, Prod.smul_mk]
  refine Prod.ext ?_ ?_
  · show c₁ * star w * c₂ * w * P + star w * (star c₂ * (w * (star c₁ * P))) =
      (2 * (c₁ * star w * c₂ * w).re) • P
    have hs : star (c₁ * star w * c₂ * w) = star w * star c₂ * w * star c₁ := by
      simp [star_mul, mul_assoc]
    have k : c₁ * star w * c₂ * w + star (c₁ * star w * c₂ * w) =
        ((2 * (c₁ * star w * c₂ * w).re : ℝ) : ℍ[ℝ]) := self_add_star' _
    rw [hs] at k
    calc _ = (c₁ * star w * c₂ * w + star w * star c₂ * w * star c₁) * P := by
          simp only [add_mul, mul_assoc]
      _ = _ := by rw [k, Quaternion.coe_mul_eq_smul]
  · show c₂ * w * c₁ * star w * M + w * (star c₁ * (star w * (star c₂ * M))) =
      (2 * (c₁ * star w * c₂ * w).re) • M
    have hs : star (c₂ * w * c₁ * star w) = w * star c₁ * star w * star c₂ := by
      simp [star_mul, mul_assoc]
    have k : c₂ * w * c₁ * star w + star (c₂ * w * c₁ * star w) =
        ((2 * (c₂ * w * c₁ * star w).re : ℝ) : ℍ[ℝ]) := self_add_star' _
    rw [hs, hB] at k
    calc _ = (c₂ * w * c₁ * star w + w * star c₁ * star w * star c₂) * M := by
          simp only [add_mul, mul_assoc]
      _ = _ := by rw [k, Quaternion.coe_mul_eq_smul]

/-! ## What the swap is made of -/

/-- The plain swap of the two χ: `(P, M) ↦ (M, P)`. -/
def plainSwap : Module.End ℝ Amp :=
  (LinearMap.snd ℝ ℍ[ℝ] ℍ[ℝ]).prod (LinearMap.fst ℝ ℍ[ℝ] ℍ[ℝ])

/-- The same spin turn of both χ from the left: `(P, M) ↦ (q·P, q·M)`. -/
def spinBoth (q : ℍ[ℝ]) : Module.End ℝ Amp :=
  (LinearMap.mulLeft ℝ q).prodMap (LinearMap.mulLeft ℝ q)

open Real in
/-- **The swap with the turns of the law is three pieces**: the plain swap, the same turn of
both χ by `m` about `j`, and a fixed move by `p` about `j` (`mvE`, an octonion `(w, 0)` from the
left). So the rest angle `m` is a turn of both χ alike, the light angle `p` a fixed move. -/
theorem swapV_pieces (m p : ℝ) :
    swapV (jturn (m - p)) (jturn (p + m)) = mvE (jturn (-p)) * spinBoth (jturn m) * plainSwap := by
  apply end_ext; intro P M
  simp only [Module.End.mul_apply]
  simp [swapV, mvE, spinBoth, plainSwap, ← mul_assoc]
  constructor
  · left
    ext <;> simp [jturn, cos_sub, sin_sub, cos_neg, sin_neg] <;> ring
  · left
    ext <;> simp [jturn, cos_add, sin_add] <;> ring

/-! ## One axis: the law of the back and forth -/

open Real in
lemma weyl_x (κ : ℝ) : weyl ![κ, 0, 0] = qx κ := by ext <;> simp [weyl, qx, qy, qz]

open Real in
lemma weyl_y (κ : ℝ) : weyl ![0, κ, 0] = qy κ := by ext <;> simp [weyl, qx, qy, qz]

open Real in
lemma weyl_z (κ : ℝ) : weyl ![0, 0, κ] = qz κ := by ext <;> simp [weyl, qx, qy, qz]

open Real in
/-- **Along the first axis**: `Re(c₁ w̄ c₂ w) = 1 − 2(sin² m cos² κ + sin² p sin² κ)`. -/
theorem swap_axis_re (m p κ : ℝ) :
    (jturn (m - p) * star (qx κ) * jturn (p + m) * qx κ).re =
      1 - 2 * (sin m ^ 2 * cos κ ^ 2 + sin p ^ 2 * sin κ ^ 2) := by
  have hm := cos_sq_add_sin_sq m
  have hp := cos_sq_add_sin_sq p
  have hk := cos_sq_add_sin_sq κ
  simp [jturn, qx, cos_sub, sin_sub, cos_add, sin_add]
  linear_combination
    (cos κ ^ 2 * cos p ^ 2 + cos κ ^ 2 * sin p ^ 2 + cos p ^ 2 * sin κ ^ 2 - sin κ ^ 2 * sin p ^ 2) * hm
    + (-2 * cos κ ^ 2 * sin m ^ 2 + cos κ ^ 2 + sin κ ^ 2) * hp + hk

open Real in
/-- **Along the third axis**: the same. -/
theorem swap_axis_re_z (m p κ : ℝ) :
    (jturn (m - p) * star (qz κ) * jturn (p + m) * qz κ).re =
      1 - 2 * (sin m ^ 2 * cos κ ^ 2 + sin p ^ 2 * sin κ ^ 2) := by
  have hm := cos_sq_add_sin_sq m
  have hp := cos_sq_add_sin_sq p
  have hk := cos_sq_add_sin_sq κ
  simp [jturn, qz, cos_sub, sin_sub, cos_add, sin_add]
  linear_combination
    (cos κ ^ 2 * cos p ^ 2 + cos κ ^ 2 * sin p ^ 2 + cos p ^ 2 * sin κ ^ 2 - sin κ ^ 2 * sin p ^ 2) * hm
    + (-2 * cos κ ^ 2 * sin m ^ 2 + cos κ ^ 2 + sin κ ^ 2) * hp + hk

open Real in
/-- **Along the second axis**: no dependence on `κ`. -/
theorem swap_re_y (m p κ : ℝ) :
    (jturn (m - p) * star (qy κ) * jturn (p + m) * qy κ).re = 1 - 2 * sin m ^ 2 := by
  have hm := cos_sq_add_sin_sq m
  have hp := cos_sq_add_sin_sq p
  have hk := cos_sq_add_sin_sq κ
  simp [jturn, qy, cos_sub, sin_sub, cos_add, sin_add]
  linear_combination
    ((cos κ ^ 2 + sin κ ^ 2) * (cos p ^ 2 + sin p ^ 2)) * hm
    + (-(cos κ ^ 2 + sin κ ^ 2) * (2 * sin m ^ 2 - 1)) * hp + (1 - 2 * sin m ^ 2) * hk

open Real in
/-- **The swapping step has the back-and-forth law on the first axis**, rest sine `sin m`, light
`sin p`. -/
theorem swap_axis_law (m p κ : ℝ) :
    swapStep (jturn (m - p)) (jturn (p + m)) (weyl ![κ, 0, 0]) *
        swapStep (jturn (m - p)) (jturn (p + m)) (weyl ![κ, 0, 0]) +
      swapStepInv (jturn (m - p)) (jturn (p + m)) (weyl ![κ, 0, 0]) *
        swapStepInv (jturn (m - p)) (jturn (p + m)) (weyl ![κ, 0, 0]) =
      (2 * (1 - 2 * (sin m ^ 2 * cos κ ^ 2 + sin p ^ 2 * sin κ ^ 2))) • (1 : Module.End ℝ Amp) := by
  rw [swap_law, weyl_x, swap_axis_re]

open Real in
/-- **And on the third axis.** -/
theorem swap_axis_law_z (m p κ : ℝ) :
    swapStep (jturn (m - p)) (jturn (p + m)) (weyl ![0, 0, κ]) *
        swapStep (jturn (m - p)) (jturn (p + m)) (weyl ![0, 0, κ]) +
      swapStepInv (jturn (m - p)) (jturn (p + m)) (weyl ![0, 0, κ]) *
        swapStepInv (jturn (m - p)) (jturn (p + m)) (weyl ![0, 0, κ]) =
      (2 * (1 - 2 * (sin m ^ 2 * cos κ ^ 2 + sin p ^ 2 * sin κ ^ 2))) • (1 : Module.End ℝ Amp) := by
  rw [swap_law, weyl_z, swap_axis_re_z]

open Real in
/-- **On the second axis the swapping step is flat**: two ticks plus their undoing do not depend
on `κ`. -/
theorem swap_flat_y (m p κ : ℝ) :
    swapStep (jturn (m - p)) (jturn (p + m)) (weyl ![0, κ, 0]) *
        swapStep (jturn (m - p)) (jturn (p + m)) (weyl ![0, κ, 0]) +
      swapStepInv (jturn (m - p)) (jturn (p + m)) (weyl ![0, κ, 0]) *
        swapStepInv (jturn (m - p)) (jturn (p + m)) (weyl ![0, κ, 0]) =
      (2 * (1 - 2 * sin m ^ 2)) • (1 : Module.End ℝ Amp) := by
  rw [swap_law, weyl_y, swap_re_y]

open Real in
/-- **The swapping step and the back-and-forth pair agree on the first axis**: with
`sin² p = cos² θ` and `sin² m = (cos θ sin μ)²`, two swapping steps plus their undoing equal
`twoE μ θ + twoEInv μ θ` at every `κ`. -/
theorem swap_is_pair_axis (μ θ m p κ : ℝ) (hp : sin p ^ 2 = cos θ ^ 2)
    (hm : sin m ^ 2 = (cos θ * sin μ) ^ 2) :
    swapStep (jturn (m - p)) (jturn (p + m)) (weyl ![κ, 0, 0]) *
        swapStep (jturn (m - p)) (jturn (p + m)) (weyl ![κ, 0, 0]) +
      swapStepInv (jturn (m - p)) (jturn (p + m)) (weyl ![κ, 0, 0]) *
        swapStepInv (jturn (m - p)) (jturn (p + m)) (weyl ![κ, 0, 0]) =
      twoE μ θ (weyl ![κ, 0, 0]) + twoEInv μ θ (weyl ![κ, 0, 0]) := by
  rw [swap_axis_law, dwell3_axis]
  congr 1
  have hμ := sin_sq_add_cos_sq μ
  have hκ := sin_sq_add_cos_sq κ
  rw [hp, hm]
  linear_combination (-4 * cos θ ^ 2 * cos κ ^ 2) * hμ + (-4 * cos θ ^ 2) * hκ

/-! ## Three axes: a bound for any spin turns -/

/-- **On all three axes at once only a heavy body.** For any spin turns `c₁`, `c₂` of size one:
if the swapping step has `cos 2E = 1 − 2S²` at rest (`w = 1`) and `cos 2E = 1 − 2c²` at the
half-way points of the three axes (`w = i, j, k`), then `S² ≥ 3c² − 2`. -/
theorem three_axes_bound (c₁ c₂ : ℍ[ℝ]) (h1 : normSq c₁ = 1) (h2 : normSq c₂ = 1) (S c : ℝ)
    (h0 : (c₁ * star 1 * c₂ * 1).re = 1 - 2 * S ^ 2)
    (hi : (c₁ * star Iq * c₂ * Iq).re = 1 - 2 * c ^ 2)
    (hj : (c₁ * star Jq * c₂ * Jq).re = 1 - 2 * c ^ 2)
    (hk : (c₁ * star Kq * c₂ * Kq).re = 1 - 2 * c ^ 2) :
    3 * c ^ 2 - 2 ≤ S ^ 2 := by
  rw [Quaternion.normSq_def'] at h1 h2
  simp [Iq, Jq, Kq] at h0 hi hj hk
  nlinarith [sq_nonneg (c₁.re + c₂.re), sq_nonneg (c₁.imI + c₂.imI),
    sq_nonneg (c₁.imJ + c₂.imJ), sq_nonneg (c₁.imK + c₂.imK)]

/-! ## The light value sits in the turns: the root of the field -/

/-- **The light value is a distance between the step's turns.** If at `w = i` (the half-way point
of the first axis) the step has `cos 2E = 1 − 2c²`, then `normSq (c₁ + star (star i·c₂·i)) = 4(1 − c²)`. -/
theorem root_forced (c₁ c₂ : ℍ[ℝ]) (h1 : normSq c₁ = 1) (h2 : normSq c₂ = 1) (c : ℝ)
    (hi : (c₁ * star Iq * c₂ * Iq).re = 1 - 2 * c ^ 2) :
    normSq (c₁ + star (star Iq * c₂ * Iq)) = 4 * (1 - c ^ 2) := by
  rw [Quaternion.normSq_def'] at h1 h2 ⊢
  simp [Iq] at hi ⊢
  linear_combination h1 + h2 + 2 * hi

/-- **So light is at most one**: no swapping step has `c² > 1` (the field below zero). -/
theorem light_at_most_one (c₁ c₂ : ℍ[ℝ]) (h1 : normSq c₁ = 1) (h2 : normSq c₂ = 1) (c : ℝ)
    (hi : (c₁ * star Iq * c₂ * Iq).re = 1 - 2 * c ^ 2) : c ^ 2 ≤ 1 := by
  have h := root_forced c₁ c₂ h1 h2 c hi
  have := Quaternion.normSq_nonneg (a := c₁ + star (star Iq * c₂ * Iq))
  linarith

/-! ## The swap of two wires as events of two -/

/-- **The swap of two wires is an event, a flip of one wire, the event again** (twice the swap). -/
theorem swap_is_two_events {A : Type*} [CommRing A] (x y : A) :
    TopDown.Rule.FourLinks.meet ((TopDown.Rule.FourLinks.meet (x, y)).1, -(TopDown.Rule.FourLinks.meet (x, y)).2) =
      (2 * y, 2 * x) := by
  simp only [TopDown.Rule.FourLinks.meet, Prod.mk.injEq]
  constructor <;> ring

end

end TopDown.Chi.SwapStep
