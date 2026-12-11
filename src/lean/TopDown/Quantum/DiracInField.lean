import Mathlib

/-!
# The step in a field: Dirac's equation with a centred difference in time (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** QUA-007, QUA-009
**Shows:**
- Formalises top-down statements including F_Ft, Ft_F, W_W', W'_W, step_in_field, kinetic_split.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Quantum.DiracInField

variable {R : Type*} [Ring R]

/-- The turns and the field's coefficients: what is used of them. -/
structure Field (R : Type*) [Ring R] where
  S : R
  S' : R
  Y : R
  X : R
  c0 : R
  cm : R
  cd : R
  SS' : S * S' = 1
  S'S : S' * S = 1
  YS : Y * S = S' * Y
  XS : X * S = S' * X
  YY : Y * Y = -1
  XX : X * X = -1
  XY : X * Y = -(Y * X)
  Y0 : Y * c0 = c0 * Y
  Ym : Y * cm = cm * Y
  Yd : Y * cd = cd * Y
  X0 : X * c0 = c0 * X
  Xm : X * cm = cm * X
  Xd : X * cd = cd * X
  m0 : cm * c0 = c0 * cm
  d0 : cd * c0 = c0 * cd
  dm : cd * cm = cm * cd
  norm : c0 * c0 + cm * cm + cd * cd = 1

namespace Field

variable (G : Field R)

/-- The flip at the sites. -/
def F : R := G.c0 + G.cm * G.Y + G.cd * G.X
/-- Its inverse. -/
def Ft : R := G.c0 - G.cm * G.Y - G.cd * G.X
/-- One step: the move, then the flip. -/
def W : R := G.F * G.S
/-- One step back. -/
def W' : R := G.S' * G.Ft

set_option linter.unusedSimpArgs false in
theorem F_Ft : G.F * G.Ft = 1 := by
  have a1 : ∀ w : R, G.Y * (G.c0 * w) = G.c0 * (G.Y * w) := fun w => by
    rw [← mul_assoc, G.Y0, mul_assoc]
  have a2 : ∀ w : R, G.Y * (G.cm * w) = G.cm * (G.Y * w) := fun w => by
    rw [← mul_assoc, G.Ym, mul_assoc]
  have a3 : ∀ w : R, G.Y * (G.cd * w) = G.cd * (G.Y * w) := fun w => by
    rw [← mul_assoc, G.Yd, mul_assoc]
  have b1 : ∀ w : R, G.X * (G.c0 * w) = G.c0 * (G.X * w) := fun w => by
    rw [← mul_assoc, G.X0, mul_assoc]
  have b2 : ∀ w : R, G.X * (G.cm * w) = G.cm * (G.X * w) := fun w => by
    rw [← mul_assoc, G.Xm, mul_assoc]
  have b3 : ∀ w : R, G.X * (G.cd * w) = G.cd * (G.X * w) := fun w => by
    rw [← mul_assoc, G.Xd, mul_assoc]
  have c1 : ∀ w : R, G.cm * (G.c0 * w) = G.c0 * (G.cm * w) := fun w => by
    rw [← mul_assoc, G.m0, mul_assoc]
  have c2 : ∀ w : R, G.cd * (G.c0 * w) = G.c0 * (G.cd * w) := fun w => by
    rw [← mul_assoc, G.d0, mul_assoc]
  have c3 : ∀ w : R, G.cd * (G.cm * w) = G.cm * (G.cd * w) := fun w => by
    rw [← mul_assoc, G.dm, mul_assoc]
  have y2 : ∀ w : R, G.Y * (G.Y * w) = -w := fun w => by rw [← mul_assoc, G.YY, neg_mul, one_mul]
  have x2 : ∀ w : R, G.X * (G.X * w) = -w := fun w => by rw [← mul_assoc, G.XX, neg_mul, one_mul]
  have xy : ∀ w : R, G.X * (G.Y * w) = -(G.Y * (G.X * w)) := fun w => by
    rw [← mul_assoc, G.XY, neg_mul, mul_assoc]
  unfold F Ft
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, a1, a2, a3, b1, b2, b3, c1, c2, c3,
    G.Y0, G.Ym, G.Yd, G.X0, G.Xm, G.Xd, G.m0, G.d0, G.dm, y2, x2, xy, G.YY, G.XX, G.XY,
    mul_neg, neg_mul, neg_neg, mul_one]
  rw [← G.norm]
  abel

set_option linter.unusedSimpArgs false in
theorem Ft_F : G.Ft * G.F = 1 := by
  have a1 : ∀ w : R, G.Y * (G.c0 * w) = G.c0 * (G.Y * w) := fun w => by
    rw [← mul_assoc, G.Y0, mul_assoc]
  have a2 : ∀ w : R, G.Y * (G.cm * w) = G.cm * (G.Y * w) := fun w => by
    rw [← mul_assoc, G.Ym, mul_assoc]
  have a3 : ∀ w : R, G.Y * (G.cd * w) = G.cd * (G.Y * w) := fun w => by
    rw [← mul_assoc, G.Yd, mul_assoc]
  have b1 : ∀ w : R, G.X * (G.c0 * w) = G.c0 * (G.X * w) := fun w => by
    rw [← mul_assoc, G.X0, mul_assoc]
  have b2 : ∀ w : R, G.X * (G.cm * w) = G.cm * (G.X * w) := fun w => by
    rw [← mul_assoc, G.Xm, mul_assoc]
  have b3 : ∀ w : R, G.X * (G.cd * w) = G.cd * (G.X * w) := fun w => by
    rw [← mul_assoc, G.Xd, mul_assoc]
  have c1 : ∀ w : R, G.cm * (G.c0 * w) = G.c0 * (G.cm * w) := fun w => by
    rw [← mul_assoc, G.m0, mul_assoc]
  have c2 : ∀ w : R, G.cd * (G.c0 * w) = G.c0 * (G.cd * w) := fun w => by
    rw [← mul_assoc, G.d0, mul_assoc]
  have c3 : ∀ w : R, G.cd * (G.cm * w) = G.cm * (G.cd * w) := fun w => by
    rw [← mul_assoc, G.dm, mul_assoc]
  have y2 : ∀ w : R, G.Y * (G.Y * w) = -w := fun w => by rw [← mul_assoc, G.YY, neg_mul, one_mul]
  have x2 : ∀ w : R, G.X * (G.X * w) = -w := fun w => by rw [← mul_assoc, G.XX, neg_mul, one_mul]
  have xy : ∀ w : R, G.X * (G.Y * w) = -(G.Y * (G.X * w)) := fun w => by
    rw [← mul_assoc, G.XY, neg_mul, mul_assoc]
  unfold F Ft
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, a1, a2, a3, b1, b2, b3, c1, c2, c3,
    G.Y0, G.Ym, G.Yd, G.X0, G.Xm, G.Xd, G.m0, G.d0, G.dm, y2, x2, xy, G.YY, G.XX, G.XY,
    mul_neg, neg_mul, neg_neg, mul_one]
  rw [← G.norm]
  abel

/-- A step and a step back undo each other. -/
theorem W_W' : G.W * G.W' = 1 := by
  unfold W W'
  rw [mul_assoc, ← mul_assoc G.S, G.SS', one_mul, G.F_Ft]

/-- A step back and a step undo each other. -/
theorem W'_W : G.W' * G.W = 1 := by
  unfold W W'
  rw [mul_assoc, ← mul_assoc G.Ft, G.Ft_F, one_mul, G.S'S]

/-- **The step in a field.** One step less one step back, for coefficients that differ from site
to site. -/
theorem step_in_field :
    G.W - G.W' = (G.c0 * G.S - G.S' * G.c0) + (G.cm * G.S' + G.S' * G.cm) * G.Y
      + (G.cd * G.S' + G.S' * G.cd) * G.X := by
  have e1 : G.cm * G.Y * G.S = G.cm * G.S' * G.Y := by rw [mul_assoc, G.YS, ← mul_assoc]
  have e2 : G.cd * G.X * G.S = G.cd * G.S' * G.X := by rw [mul_assoc, G.XS, ← mul_assoc]
  unfold W W' F Ft
  rw [add_mul, add_mul, e1, e2]
  noncomm_ring

/-- **The first term is speed times momentum, the speed on both sides, and a commutator.** Twice
`c₀·S − S⁻¹·c₀` is `c₀·(S − S⁻¹) + (S − S⁻¹)·c₀` plus `c₀·(S + S⁻¹) − (S + S⁻¹)·c₀`. -/
theorem kinetic_split :
    (G.c0 * G.S - G.S' * G.c0) + (G.c0 * G.S - G.S' * G.c0)
      = (G.c0 * (G.S - G.S') + (G.S - G.S') * G.c0)
        + (G.c0 * (G.S + G.S') - (G.S + G.S') * G.c0) := by
  noncomm_ring

/-- **The ruler's term holds only the change of the field from site to site.** If the ruler's
coefficient is `s·d` with `s` the sign of the site's parity, which the move turns over, the term is
`s·(d·S⁻¹ − S⁻¹·d)`. -/
theorem ruler_term (s d : R) (hcd : G.cd = s * d) (hs : s * G.S' = -(G.S' * s)) :
    G.cd * G.S' + G.S' * G.cd = s * (d * G.S' - G.S' * d) := by
  rw [hcd, mul_sub, ← mul_assoc s G.S', hs]
  noncomm_ring

/-- **In a uniform field** the coefficients pass the move, and what is left is `c₀` and `c_m`
times the walk without ruler: `W − W⁻¹ = c₀·(S − S⁻¹) + 2·c_m·S⁻¹·Y`. -/
theorem uniform_field (s d : R) (hcd : G.cd = s * d) (hs : s * G.S' = -(G.S' * s))
    (h0 : G.S' * G.c0 = G.c0 * G.S') (hm : G.S' * G.cm = G.cm * G.S') (hd : G.S' * d = d * G.S') :
    G.W - G.W' = G.c0 * (G.S - G.S') + (G.cm * G.S' + G.cm * G.S') * G.Y := by
  rw [G.step_in_field, G.ruler_term s d hcd hs, h0, hm, hd]
  noncomm_ring

/-- **Twice over, in a uniform field: the mass and the momentum, squared.** Where the coefficients
pass the move, one step less one step back, taken twice, is `c₀²·(S − S⁻¹)²` less four times
`c_m²`. On a state of one phase per step the left side is `−4 sin² E`; with `P = (S − S⁻¹)/2i` the
right side is `−4 (c_m² + c₀² P²)`. So `sin² E = c_m² + c₀² P²`: the energy squared is the mass
squared plus the speed squared times the momentum squared, exactly. -/
theorem uniform_squared (s d : R) (hcd : G.cd = s * d) (hs : s * G.S' = -(G.S' * s))
    (h0 : G.S' * G.c0 = G.c0 * G.S') (hm : G.S' * G.cm = G.cm * G.S') (hd : G.S' * d = d * G.S') :
    (G.W - G.W') * (G.W - G.W')
      = G.c0 * G.c0 * ((G.S - G.S') * (G.S - G.S'))
        - (G.cm * G.cm + G.cm * G.cm + G.cm * G.cm + G.cm * G.cm) := by
  -- the move passes the coefficients too, and the mass's turn sends the move back
  have k0 : G.S * G.c0 = G.c0 * G.S := by
    have := congrArg (fun z => G.S * z * G.S) h0
    simp only [← mul_assoc, G.SS', one_mul] at this
    rw [mul_assoc, G.S'S, mul_one] at this
    exact this.symm
  have km : G.S * G.cm = G.cm * G.S := by
    have := congrArg (fun z => G.S * z * G.S) hm
    simp only [← mul_assoc, G.SS', one_mul] at this
    rw [mul_assoc, G.S'S, mul_one] at this
    exact this.symm
  have YS' : G.Y * G.S' = G.S * G.Y := by
    have := congrArg (fun z => G.S * z * G.S') G.YS
    simp only [← mul_assoc, G.SS', one_mul] at this
    rw [mul_assoc, mul_assoc, G.SS', mul_one] at this
    exact this.symm
  set A : R := G.c0 * (G.S - G.S') with hA
  set B : R := G.cm * G.S' + G.cm * G.S' with hB
  set B2 : R := G.cm * G.S + G.cm * G.S with hB2
  have e : G.W - G.W' = A + B * G.Y := G.uniform_field s d hcd hs h0 hm hd
  have yA : G.Y * A = -(A * G.Y) := by
    rw [hA, ← mul_assoc, G.Y0, mul_assoc, mul_sub, G.YS, YS']
    noncomm_ring
  have yB : G.Y * B = B2 * G.Y := by
    rw [hB, hB2, mul_add, ← mul_assoc, G.Ym, mul_assoc, YS']
    noncomm_ring
  have AB : A * B = B * A := by
    rw [hA, hB]
    have c1 : G.c0 * G.cm = G.cm * G.c0 := G.m0.symm
    have t1 : (G.S - G.S') * G.cm = G.cm * (G.S - G.S') := by rw [sub_mul, mul_sub, km, hm]
    have t2 : (G.S - G.S') * G.S' = G.S' * (G.S - G.S') := by
      rw [sub_mul, mul_sub, G.SS', G.S'S]
    have t3 : G.S' * G.c0 = G.c0 * G.S' := h0
    calc G.c0 * (G.S - G.S') * (G.cm * G.S' + G.cm * G.S')
        = G.c0 * (((G.S - G.S') * G.cm) * G.S') + G.c0 * (((G.S - G.S') * G.cm) * G.S') := by
          noncomm_ring
      _ = G.c0 * G.cm * ((G.S - G.S') * G.S') + G.c0 * G.cm * ((G.S - G.S') * G.S') := by
          rw [t1]; noncomm_ring
      _ = G.cm * (G.S' * G.c0) * (G.S - G.S') + G.cm * (G.S' * G.c0) * (G.S - G.S') := by
          rw [t2, c1, t3]; noncomm_ring
      _ = (G.cm * G.S' + G.cm * G.S') * (G.c0 * (G.S - G.S')) := by noncomm_ring
  have BB2 : B * B2 = G.cm * G.cm + G.cm * G.cm + G.cm * G.cm + G.cm * G.cm := by
    rw [hB, hB2]
    have t : G.cm * G.S' * (G.cm * G.S) = G.cm * G.cm := by
      rw [mul_assoc, ← mul_assoc G.S', hm, mul_assoc, G.S'S, mul_one]
    calc (G.cm * G.S' + G.cm * G.S') * (G.cm * G.S + G.cm * G.S)
        = G.cm * G.S' * (G.cm * G.S) + G.cm * G.S' * (G.cm * G.S)
          + G.cm * G.S' * (G.cm * G.S) + G.cm * G.S' * (G.cm * G.S) := by noncomm_ring
      _ = _ := by rw [t]
  have AA : A * A = G.c0 * G.c0 * ((G.S - G.S') * (G.S - G.S')) := by
    rw [hA]
    have t : (G.S - G.S') * G.c0 = G.c0 * (G.S - G.S') := by rw [sub_mul, mul_sub, k0, h0]
    calc G.c0 * (G.S - G.S') * (G.c0 * (G.S - G.S'))
        = G.c0 * (((G.S - G.S') * G.c0) * (G.S - G.S')) := by noncomm_ring
      _ = _ := by rw [t]; noncomm_ring
  calc (G.W - G.W') * (G.W - G.W')
      = (A + B * G.Y) * (A + B * G.Y) := by rw [e]
    _ = A * A + A * B * G.Y + B * (G.Y * A) + B * (G.Y * B) * G.Y := by noncomm_ring
    _ = A * A + B * A * G.Y - B * A * G.Y + B * B2 * (G.Y * G.Y) := by
        rw [yA, yB, AB]; noncomm_ring
    _ = A * A - B * B2 := by rw [G.YY]; noncomm_ring
    _ = _ := by rw [AA, BB2]

end Field

/-! ## The energy of motion, exactly -/

open Real in
/-- `sin² a − sin² b = sin (a − b)·sin (a + b)`. -/
theorem sin_sq_sub (a b : ℝ) : sin a ^ 2 - sin b ^ 2 = sin (a - b) * sin (a + b) := by
  rw [sin_sub, sin_add]
  linear_combination (sin b ^ 2) * (sin_sq_add_cos_sq a) - (sin a ^ 2) * (sin_sq_add_cos_sq b)

open Real in
/-- **The energy of motion, exactly.** Let `E` be the phase per step of a body with the law
`sin² E = cos² θ·(1 − cos² μ·r²)` and `E_r` its phase at rest, `sin E_r = cos θ·sin μ`. Then

  `sin (E − E_r)·sin (E + E_r) = cos² θ·cos² μ·(1 − r²)`,

and `1 − r²` is the lattice's momentum squared. For a slow body the left side is
`(E − E_r)·sin (2 E_r)`: Schrödinger's `p²/2M` with the mass `M = sin (2 E_r)/(2 cos² θ cos² μ)`. -/
theorem motion_exact (E Er θ μ r : ℝ) (hE : sin E ^ 2 = cos θ ^ 2 * (1 - cos μ ^ 2 * r ^ 2))
    (hr : sin Er = cos θ * sin μ) :
    sin (E - Er) * sin (E + Er) = cos θ ^ 2 * cos μ ^ 2 * (1 - r ^ 2) := by
  rw [← sin_sq_sub, hE, hr]
  linear_combination (-(cos θ ^ 2)) * (sin_sq_add_cos_sq μ)

open Real in
/-- At rest (`r = 1`) the energy of motion is nothing: `sin (E − E_r)·sin (E + E_r) = 0`. -/
theorem motion_rest (E Er θ μ : ℝ) (hE : sin E ^ 2 = cos θ ^ 2 * (1 - cos μ ^ 2 * 1 ^ 2))
    (hr : sin Er = cos θ * sin μ) : sin (E - Er) * sin (E + Er) = 0 := by
  rw [motion_exact E Er θ μ 1 hE hr]; ring

end TopDown.Quantum.DiracInField
