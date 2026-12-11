import TopDown.Dynamics.Body.DiracWalk
import TopDown.Dynamics.Body.DwellFlip
import TopDown.Dynamics.Field.Tick

/-!
# The field and the body as one walk (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOD-015, BOD-035, BOD-043, BOD-044, BOD-048
**Shows:**
- Formalises top-down statements including weyl Mirror norm Sq, weylMirror_re, field_is_mean, body_and_mirror, step_axis, pair_law.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Dynamics.Body.MassLaw

open Quaternion Matrix TopDown.Dynamics.Body.DiracWalk

noncomputable section

/-! ## The body's move and its mirror image -/

/-- The move of the mirror image: the three axes in the other order. -/
def weylMirror (p : Fin 3 → ℝ) : ℍ[ℝ] := qz (p 2) * qy (p 1) * qx (p 0)

theorem weylMirror_normSq (p : Fin 3 → ℝ) : normSq (weylMirror p) = 1 := by
  unfold weylMirror
  rw [map_mul, map_mul, normSq_qx, normSq_qy, normSq_qz]
  norm_num

/-- The half trace of the mirror image: the handed part has the other sign. -/
theorem weylMirror_re (p : Fin 3 → ℝ) :
    (weylMirror p).re = Real.cos (p 0) * Real.cos (p 1) * Real.cos (p 2) -
      Real.sin (p 0) * Real.sin (p 1) * Real.sin (p 2) := by
  simp [weylMirror, qx, qy, qz]
  ring

/-- **The field's step is the mean of the body's move and its mirror image**, summed over spin:
`½·(re w + re w') = cos p₀·cos p₁·cos p₂`, the factor by which the mean over the eight neighbours
multiplies a plane wave. -/
theorem field_is_mean (p : Fin 3 → ℝ) : ((weyl p).re + (weylMirror p).re) / 2 = TopDown.Dynamics.Field.Tick.csym p := by
  rw [weyl_re, weylMirror_re]
  unfold TopDown.Dynamics.Field.Tick.csym
  rw [Fin.prod_univ_three]
  ring

/-- **The body and its mirror image together have the field's law times `cos a`.** -/
theorem body_and_mirror (a : ℝ) (p : Fin 3 → ℝ) :
    (step a (weyl p) + stepInv a (weyl p)) + (step a (weylMirror p) + stepInv a (weylMirror p)) =
      (4 * Real.cos a * TopDown.Dynamics.Field.Tick.csym p) • (1 : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) := by
  rw [step_trace, step_trace, ← add_smul]
  congr 1
  have h := field_is_mean p
  linear_combination (4 * Real.cos a) * h

/-- **Along a lattice axis** the body has `U + U⁻¹ = 2·cos a·cos κ`: `cos E = cos a·cos κ`. -/
theorem step_axis (a κ : ℝ) :
    step a (weyl ![κ, 0, 0]) + stepInv a (weyl ![κ, 0, 0]) =
      (2 * Real.cos a * Real.cos κ) • (1 : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) := by
  have hr : (weyl ![κ, 0, 0]).re = Real.cos κ := by rw [weyl_re]; simp
  rw [step_trace, hr]

/-! ## The field's walk with an angle, along an axis -/

section Pair

variable {K : Type*} [CommRing K]

/-- The field's walk on the two patterns "all equal" and "by direction along the axis", for motion
along a lattice axis: going one link is `!![c, t; t, c]` (`c = cos κ`, `t = i·sin κ`), and the turning
rule with going back gives the two patterns the factors `1` and `z²` (`z = e^{iD/2}`). -/
def pair (c t z : K) : Matrix (Fin 2) (Fin 2) K := !![c, t * z ^ 2; t, c * z ^ 2]

/-- **The law of the pair.** If `1 + z² = 2·a·z` and `c² − t² = 1`, then
`W² − 2·a·c·z·W + z² = 0`. -/
theorem pair_law (a c t z : K) (hz : 1 + z ^ 2 = 2 * a * z) (ht : c ^ 2 - t ^ 2 = 1) :
    pair c t z * pair c t z - (2 * a * c * z) • pair c t z + z ^ 2 • (1 : Matrix (Fin 2) (Fin 2) K) = 0 := by
  ext i j
  fin_cases i <;> fin_cases j
  · simp [pair]
    linear_combination c ^ 2 * hz - z ^ 2 * ht
  · simp [pair]
    linear_combination c * t * z ^ 2 * hz
  · simp [pair]
    linear_combination c * t * hz
  · simp [pair]
    linear_combination z ^ 2 * c ^ 2 * hz - z ^ 2 * ht

end Pair

/-- **The field's walk with the angle `D`, along a lattice axis at the momentum `κ`**:
with `z = cos(D/2) + i·sin(D/2)`, `W² − 2·cos(D/2)·cos κ·z·W + z² = 0`. So `W/z` has the phases
`±E` with `cos E = cos(D/2)·cos κ`: a body with the mass `D/2`, with the law of paper II's body
along an axis (`step_axis` with `a = D/2`). -/
theorem pair_law_angle (D κ : ℝ) :
    let z : ℂ := (Real.cos (D / 2) : ℂ) + (Real.sin (D / 2) : ℂ) * Complex.I
    let W : Matrix (Fin 2) (Fin 2) ℂ := pair (Real.cos κ : ℂ) ((Real.sin κ : ℂ) * Complex.I) z
    W * W - (2 * (Real.cos (D / 2) : ℂ) * (Real.cos κ : ℂ) * z) • W + z ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
  intro z W
  have h1 : (Real.cos (D / 2) : ℂ) ^ 2 + (Real.sin (D / 2) : ℂ) ^ 2 = 1 := by
    have := Real.cos_sq_add_sin_sq (D / 2)
    exact_mod_cast this
  have h2 : (Real.cos κ : ℂ) ^ 2 + (Real.sin κ : ℂ) ^ 2 = 1 := by
    have := Real.cos_sq_add_sin_sq κ
    exact_mod_cast this
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  refine pair_law (Real.cos (D / 2) : ℂ) (Real.cos κ : ℂ) ((Real.sin κ : ℂ) * Complex.I) z ?_ ?_
  · show 1 + ((Real.cos (D / 2) : ℂ) + (Real.sin (D / 2) : ℂ) * Complex.I) ^ 2
      = 2 * (Real.cos (D / 2) : ℂ) * ((Real.cos (D / 2) : ℂ) + (Real.sin (D / 2) : ℂ) * Complex.I)
    linear_combination (-1 : ℂ) * h1 + (Real.sin (D / 2) : ℂ) ^ 2 * hI
  · linear_combination h2 - (Real.sin κ : ℂ) ^ 2 * hI

/-! ## A phase on what bounces is a mass -/

section Mass

variable {R : Type*} [Ring R] [Algebra ℂ R]

/-- **The mass law.** Let `A` be "go your link and be counted from the other end" and `Γ` a turning
rule "these patterns pass, the rest bounce"; both are their own inverses, and the step without mass
is `W₀ = A·Γ`. Give what bounces the phase `e^{iD}`; with `c = cos(D/2)`, `s = sin(D/2)` the step
divided by `e^{iD/2}` is `V = c·A·Γ − i·s·A`. Then `V` has the inverse `V' = c·Γ·A + i·s·A`, and

  `V + V' = c·(W₀ + W₀⁻¹)`.

So every phase `ν₀` of the thing without mass becomes the pair `D/2 ± E` with
`cos E = cos(D/2)·cos ν₀`: a mass `D/2`, at every momentum, for any set of links and any choice of
what passes. -/
theorem mass_law (A Γ : R) (hA : A * A = 1) (hΓ : Γ * Γ = 1) (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) :
    ((c : ℂ) • (A * Γ) - (Complex.I * s) • A) * ((c : ℂ) • (Γ * A) + (Complex.I * s) • A) = 1 ∧
    ((c : ℂ) • (Γ * A) + (Complex.I * s) • A) * ((c : ℂ) • (A * Γ) - (Complex.I * s) • A) = 1 ∧
    ((c : ℂ) • (A * Γ) - (Complex.I * s) • A) + ((c : ℂ) • (Γ * A) + (Complex.I * s) • A)
      = (c : ℂ) • (A * Γ + Γ * A) := by
  set k : ℂ := Complex.I * s with hk
  have hkk : (c : ℂ) * c - k * k = 1 := by
    have hc : ((c : ℂ)) ^ 2 + ((s : ℂ)) ^ 2 = 1 := by exact_mod_cast h
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    rw [hk]
    linear_combination hc - (s : ℂ) ^ 2 * hI
  have p1 : A * Γ * (Γ * A) = 1 := by rw [mul_assoc, ← mul_assoc Γ, hΓ, one_mul, hA]
  have p2 : Γ * A * (A * Γ) = 1 := by rw [mul_assoc, ← mul_assoc A, hA, one_mul, hΓ]
  have p3 : A * (Γ * A) = A * Γ * A := (mul_assoc _ _ _).symm
  have p4 : Γ * A * A = Γ := by rw [mul_assoc, hA, mul_one]
  have p5 : A * (A * Γ) = Γ := by rw [← mul_assoc, hA, one_mul]
  refine ⟨?_, ?_, ?_⟩
  · have e : ((c : ℂ) • (A * Γ) - k • A) * ((c : ℂ) • (Γ * A) + k • A)
        = ((c : ℂ) * c - k * k) • (1 : R) := by
      simp only [sub_mul, mul_add, smul_mul_assoc, mul_smul_comm, p1, p3, hA]
      module
    rw [e, hkk, one_smul]
  · have e : ((c : ℂ) • (Γ * A) + k • A) * ((c : ℂ) • (A * Γ) - k • A)
        = ((c : ℂ) * c - k * k) • (1 : R) := by
      simp only [add_mul, mul_sub, smul_mul_assoc, mul_smul_comm, p2, p4, p5, hA]
      module
    rw [e, hkk, one_smul]
  · module

omit [Algebra ℂ R] in
/-- **What passes sets the law.** With `Γ = 2P − 1` ("the patterns `P` pass, the rest bounce",
`P·P = P`) and `A` one step along a link, the sum of the step and its inverse, `A·Γ + Γ·A`, taken on
what passes, is twice `P·A·P`. With `mass_law`: the travelling phases of the rule are the eigenvalues
of `P·A·P` on what passes, times `cos(D/2)`. -/
theorem pass_part (A P : R) (hP : P * P = P) :
    P * (A * (P + P - 1) + (P + P - 1) * A) * P = P * A * P + P * A * P := by
  have h1 : (P + P - 1) * P = P := by rw [sub_mul, add_mul, hP, one_mul]; abel
  have h2 : P * (P + P - 1) = P := by rw [mul_sub, mul_add, hP, mul_one]; abel
  calc P * (A * (P + P - 1) + (P + P - 1) * A) * P
      = P * A * ((P + P - 1) * P) + P * (P + P - 1) * A * P := by
        simp only [mul_add, add_mul, mul_assoc]
    _ = P * A * P + P * A * P := by rw [h1, h2]

/-- **The ruler law**, the twin of `mass_law`. Let `S` be one step of a walk (with its mass), `S'`
its inverse, and `K` a flip (`K·K = −1`) that turns the walk into minus its inverse:
`K·S' = −S·K`. Apply the flip by the angle `θ` at every step, the same at every step:
`V = S·(cos θ + sin θ·K)`. Then `V` has the inverse `V' = (cos θ − sin θ·K)·S'` and

  `V − V' = cos θ·(S − S')`.

So every phase `E₀` of the walk becomes `E` with `sin E = cos θ·sin E₀`: everything is slowed by
`cos θ`, the thing at rest included. This is the law of the step with the dwell flip
(`DwellFlip.dwell_law`), here in one step and without taking `+θ` and `−θ` in turn. -/
theorem ruler_law (S S' K : R) (hS : S * S' = 1) (hS' : S' * S = 1) (hK : K * K = -1)
    (hKS : K * S' = -(S * K)) (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) :
    (S * ((c : ℂ) • (1 : R) + (s : ℂ) • K)) * (((c : ℂ) • (1 : R) - (s : ℂ) • K) * S') = 1 ∧
    (((c : ℂ) • (1 : R) - (s : ℂ) • K) * S') * (S * ((c : ℂ) • (1 : R) + (s : ℂ) • K)) = 1 ∧
    S * ((c : ℂ) • (1 : R) + (s : ℂ) • K) - ((c : ℂ) • (1 : R) - (s : ℂ) • K) * S'
      = (c : ℂ) • (S - S') := by
  have hc : (c : ℂ) * c + (s : ℂ) * s = 1 := by
    have : ((c : ℂ)) ^ 2 + ((s : ℂ)) ^ 2 = 1 := by exact_mod_cast h
    linear_combination this
  have m1 : ((c : ℂ) • (1 : R) + (s : ℂ) • K) * ((c : ℂ) • (1 : R) - (s : ℂ) • K) = 1 := by
    have e : ((c : ℂ) • (1 : R) + (s : ℂ) • K) * ((c : ℂ) • (1 : R) - (s : ℂ) • K)
        = ((c : ℂ) * c + (s : ℂ) * s) • (1 : R) := by
      simp only [add_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hK]
      module
    rw [e, hc, one_smul]
  have m2 : ((c : ℂ) • (1 : R) - (s : ℂ) • K) * ((c : ℂ) • (1 : R) + (s : ℂ) • K) = 1 := by
    have e : ((c : ℂ) • (1 : R) - (s : ℂ) • K) * ((c : ℂ) • (1 : R) + (s : ℂ) • K)
        = ((c : ℂ) * c + (s : ℂ) * s) • (1 : R) := by
      simp only [sub_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hK]
      module
    rw [e, hc, one_smul]
  refine ⟨?_, ?_, ?_⟩
  · calc (S * ((c : ℂ) • (1 : R) + (s : ℂ) • K)) * (((c : ℂ) • (1 : R) - (s : ℂ) • K) * S')
        = S * (((c : ℂ) • (1 : R) + (s : ℂ) • K) * ((c : ℂ) • (1 : R) - (s : ℂ) • K)) * S' := by
          simp only [mul_assoc]
      _ = 1 := by rw [m1, mul_one, hS]
  · calc (((c : ℂ) • (1 : R) - (s : ℂ) • K) * S') * (S * ((c : ℂ) • (1 : R) + (s : ℂ) • K))
        = ((c : ℂ) • (1 : R) - (s : ℂ) • K) * (S' * S) * ((c : ℂ) • (1 : R) + (s : ℂ) • K) := by
          simp only [mul_assoc]
      _ = 1 := by rw [hS', mul_one, m2]
  · simp only [mul_add, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, hKS]
    module

/-- **The flip of the ruler is the hop taken with the sign of its four.** Let `A` be "go your
link and be counted from the other end", `Γ` a turning rule, and `X` the twist (multiply every link
by `χ = e_x·e_y·e_z`, the sign of its four): `X·X = 1`, `X·A = −A·X` (going back changes the four),
`X·Γ = Γ·X` (the rule treats the two fours alike, as "each four by itself" does). Let the mass be a
flip about `A` in two halves, `F = u − v·A` before and after the move `A·Γ`. Then `K = X·A` has
`K·K = −1` and turns the walk with its mass, `S = F·A·Γ·F`, into minus its inverse
`S' = F'·Γ·A·F'` (`F' = u + v·A`): the hypotheses of `ruler_law`. -/
theorem twist_mirror (A Γ X : R) (hA : A * A = 1) (hX : X * X = 1) (hXA : X * A = -(A * X))
    (hXΓ : X * Γ = Γ * X) (u v : ℂ) :
    (X * A) * (X * A) = -1 ∧
    (X * A) * ((u • (1 : R) + v • A) * (Γ * A) * (u • (1 : R) + v • A))
      = -(((u • (1 : R) - v • A) * (A * Γ) * (u • (1 : R) - v • A)) * (X * A)) := by
  have hAX : A * X = -(X * A) := by rw [hXA, neg_neg]
  have k1 : X * A * A = X := by rw [mul_assoc, hA, mul_one]
  have k2 : A * (X * A) = -X := by rw [← mul_assoc, hAX, neg_mul, k1]
  have kF : (X * A) * (u • (1 : R) + v • A) = (u • (1 : R) - v • A) * (X * A) := by
    simp only [mul_add, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, k1, k2]
    module
  have kM : (X * A) * (Γ * A) = -((A * Γ) * (X * A)) := by
    have e1 : A * Γ * (X * A) = A * (X * Γ) * A := by rw [hXΓ]; simp only [mul_assoc]
    have e2 : A * (X * Γ) * A = (A * X) * (Γ * A) := by simp only [mul_assoc]
    rw [e1, e2, hAX, neg_mul, neg_neg]
  refine ⟨?_, ?_⟩
  · calc X * A * (X * A) = X * (A * (X * A)) := by rw [mul_assoc]
      _ = -1 := by rw [k2, mul_neg, hX]
  · calc (X * A) * ((u • (1 : R) + v • A) * (Γ * A) * (u • (1 : R) + v • A))
        = ((X * A) * (u • (1 : R) + v • A)) * (Γ * A) * (u • (1 : R) + v • A) := by
          simp only [mul_assoc]
      _ = (u • (1 : R) - v • A) * ((X * A) * (Γ * A)) * (u • (1 : R) + v • A) := by
          rw [kF]; simp only [mul_assoc]
      _ = -((u • (1 : R) - v • A) * (A * Γ) * ((X * A) * (u • (1 : R) + v • A))) := by
          rw [kM]; simp only [mul_neg, neg_mul, mul_assoc]
      _ = -(((u • (1 : R) - v • A) * (A * Γ) * (u • (1 : R) - v • A)) * (X * A)) := by
          rw [kF]; simp only [mul_assoc]

/-- **A step is the move times one quaternion.** `A` the hop, `Γ` the turning rule, `X` the twist,
with `X·A = −A·X` and `X·Γ = Γ·X`. Then `i·X`, `i·A` and `X·A` square to `−1` and anticommute: the
units of a quaternion (`twist_mirror` has `(X·A)² = −1`). Take the step `V = A·Γ·Q` with
`Q = a − x·X − m·A + k·X·A` and `V' = Q̄·Γ·A`, `Q̄ = a + x·X + m·A − k·X·A`. Then

  `V − V' = (a + x·X)·(A·Γ − Γ·A) − 2m·A·Γ·A`,

and the part along `X·A` has dropped out. -/
theorem quaternion_step (A Γ X : R) (hXA : X * A = -(A * X)) (hXΓ : X * Γ = Γ * X) (a x m k : ℂ) :
    A * Γ * (a • (1 : R) - x • X - m • A + k • (X * A))
        - (a • (1 : R) + x • X + m • A - k • (X * A)) * (Γ * A)
      = (a • (1 : R) + x • X) * (A * Γ - Γ * A) - (2 * m) • (A * Γ * A) := by
  have hAX : A * X = -(X * A) := by rw [hXA, neg_neg]
  have r1 : A * (Γ * X) = -(X * (A * Γ)) := by
    rw [← hXΓ, ← mul_assoc, hAX, neg_mul, mul_assoc]
  have r2 : A * (Γ * (X * A)) = -(X * (A * (Γ * A))) := by
    rw [← mul_assoc Γ, ← hXΓ, mul_assoc X, ← mul_assoc A, hAX, neg_mul, mul_assoc]
  simp only [mul_sub, mul_add, sub_mul, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul,
    mul_assoc, r1, r2]
  module

/-- **The law of the quaternion step.** With `D = A·Γ − Γ·A` (the walk minus its inverse) and
`N = A·Γ·A`: if `X` anticommutes with `D`, commutes with `N`, `D` anticommutes with `N`, and
`X² = N² = 1` (all of which hold for the hop, a turning rule that treats the fours alike, and the
twist), then

  `((a + x·X)·D − c·N)² = (a² − x²)·D² + c²`.

With `quaternion_step`, `x = i·q_X`, `c = 2i·q_A`: `(V − V⁻¹)² = (q₀² + q_X²)·(W₀ − W₀⁻¹)² − 4·q_A²`,
that is `sin² E = (q₀² + q_X²)·sin² ν₀ + q_A²`. The mass is the part of `Q` along the hop, the ruler
is the part along the hop with the sign of its four (it only takes away from `q₀² + q_X²`), and the
part along the twist does nothing to the law. -/
theorem quaternion_law (X D N : R) (hX : X * X = 1) (hN : N * N = 1) (hXD : X * D = -(D * X))
    (hDN : D * N = -(N * D)) (hXN : X * N = N * X) (a x c : ℂ) :
    ((a • (1 : R) + x • X) * D - c • N) * ((a • (1 : R) + x • X) * D - c • N)
      = (a * a - x * x) • (D * D) + (c * c) • (1 : R) := by
  have hDX : D * X = -(X * D) := by rw [hXD, neg_neg]
  have hDP : D * (a • (1 : R) + x • X) = (a • (1 : R) - x • X) * D := by
    simp only [mul_add, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, hDX]
    module
  have hPP : (a • (1 : R) + x • X) * (a • (1 : R) - x • X) = (a * a - x * x) • (1 : R) := by
    simp only [add_mul, mul_sub, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, hX]
    module
  have hNP : N * (a • (1 : R) + x • X) = (a • (1 : R) + x • X) * N := by
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, hXN]
  have t1 : (a • (1 : R) + x • X) * D * ((a • (1 : R) + x • X) * D) = (a * a - x * x) • (D * D) := by
    calc (a • (1 : R) + x • X) * D * ((a • (1 : R) + x • X) * D)
        = (a • (1 : R) + x • X) * (D * (a • (1 : R) + x • X)) * D := by simp only [mul_assoc]
      _ = (a • (1 : R) + x • X) * (a • (1 : R) - x • X) * (D * D) := by rw [hDP]; simp only [mul_assoc]
      _ = (a * a - x * x) • (D * D) := by rw [hPP, smul_mul_assoc, one_mul]
  have t2 : N * ((a • (1 : R) + x • X) * D) = -((a • (1 : R) + x • X) * D * N) := by
    have hND : N * D = -(D * N) := by rw [hDN, neg_neg]
    calc N * ((a • (1 : R) + x • X) * D) = (N * (a • (1 : R) + x • X)) * D := by rw [mul_assoc]
      _ = (a • (1 : R) + x • X) * (N * D) := by rw [hNP, mul_assoc]
      _ = -((a • (1 : R) + x • X) * D * N) := by rw [hND, mul_neg, mul_assoc]
  simp only [sub_mul, mul_sub, mul_smul_comm, smul_mul_assoc, t1, t2, hN]
  module

/-- **A mirror that turns the walk into its inverse is a mass**, for any walk: if `K·K = −1` and
`K·S' = S·K` (`S'` the inverse of `S`), then `V = S·(c + s·K)` has the inverse `V' = (c − s·K)·S'`
and `V + V' = c·(S + S')`. (`ruler_law` is the same with `K·S' = −S·K` and a difference in place of
the sum.) -/
theorem mirror_mass (S S' K : R) (hS : S * S' = 1) (hS' : S' * S = 1) (hK : K * K = -1)
    (hKS : K * S' = S * K) (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) :
    (S * ((c : ℂ) • (1 : R) + (s : ℂ) • K)) * (((c : ℂ) • (1 : R) - (s : ℂ) • K) * S') = 1 ∧
    (((c : ℂ) • (1 : R) - (s : ℂ) • K) * S') * (S * ((c : ℂ) • (1 : R) + (s : ℂ) • K)) = 1 ∧
    S * ((c : ℂ) • (1 : R) + (s : ℂ) • K) + ((c : ℂ) • (1 : R) - (s : ℂ) • K) * S'
      = (c : ℂ) • (S + S') := by
  have hc : (c : ℂ) * c + (s : ℂ) * s = 1 := by
    have : ((c : ℂ)) ^ 2 + ((s : ℂ)) ^ 2 = 1 := by exact_mod_cast h
    linear_combination this
  have m1 : ((c : ℂ) • (1 : R) + (s : ℂ) • K) * ((c : ℂ) • (1 : R) - (s : ℂ) • K) = 1 := by
    have e : ((c : ℂ) • (1 : R) + (s : ℂ) • K) * ((c : ℂ) • (1 : R) - (s : ℂ) • K)
        = ((c : ℂ) * c + (s : ℂ) * s) • (1 : R) := by
      simp only [add_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hK]
      module
    rw [e, hc, one_smul]
  have m2 : ((c : ℂ) • (1 : R) - (s : ℂ) • K) * ((c : ℂ) • (1 : R) + (s : ℂ) • K) = 1 := by
    have e : ((c : ℂ) • (1 : R) - (s : ℂ) • K) * ((c : ℂ) • (1 : R) + (s : ℂ) • K)
        = ((c : ℂ) * c + (s : ℂ) * s) • (1 : R) := by
      simp only [sub_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hK]
      module
    rw [e, hc, one_smul]
  refine ⟨?_, ?_, ?_⟩
  · calc (S * ((c : ℂ) • (1 : R) + (s : ℂ) • K)) * (((c : ℂ) • (1 : R) - (s : ℂ) • K) * S')
        = S * (((c : ℂ) • (1 : R) + (s : ℂ) • K) * ((c : ℂ) • (1 : R) - (s : ℂ) • K)) * S' := by
          simp only [mul_assoc]
      _ = 1 := by rw [m1, mul_one, hS]
  · calc (((c : ℂ) • (1 : R) - (s : ℂ) • K) * S') * (S * ((c : ℂ) • (1 : R) + (s : ℂ) • K))
        = ((c : ℂ) • (1 : R) - (s : ℂ) • K) * (S' * S) * ((c : ℂ) • (1 : R) + (s : ℂ) • K) := by
          simp only [mul_assoc]
      _ = 1 := by rw [hS', mul_one, m2]
  · simp only [mul_add, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, hKS]
    module

/-- **The walk with its mass as two half flips about the hop can be undone**: with `u² − v² = 1`
(for `u = cos(μ/2)`, `v = i·sin(μ/2)`), `S = F·A·Γ·F` and `S' = F'·Γ·A·F'` are inverse to each other.
With `twist_mirror` this gives all the hypotheses of `ruler_law`. -/
theorem twist_walk_inv (A Γ : R) (hA : A * A = 1) (hΓ : Γ * Γ = 1) (u v : ℂ) (h : u * u - v * v = 1) :
    ((u • (1 : R) - v • A) * (A * Γ) * (u • (1 : R) - v • A))
        * ((u • (1 : R) + v • A) * (Γ * A) * (u • (1 : R) + v • A)) = 1 ∧
    ((u • (1 : R) + v • A) * (Γ * A) * (u • (1 : R) + v • A))
        * ((u • (1 : R) - v • A) * (A * Γ) * (u • (1 : R) - v • A)) = 1 := by
  have f1 : (u • (1 : R) - v • A) * (u • (1 : R) + v • A) = 1 := by
    have e : (u • (1 : R) - v • A) * (u • (1 : R) + v • A) = (u * u - v * v) • (1 : R) := by
      simp only [sub_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hA]
      module
    rw [e, h, one_smul]
  have f2 : (u • (1 : R) + v • A) * (u • (1 : R) - v • A) = 1 := by
    have e : (u • (1 : R) + v • A) * (u • (1 : R) - v • A) = (u * u - v * v) • (1 : R) := by
      simp only [add_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hA]
      module
    rw [e, h, one_smul]
  have g1 : A * Γ * (Γ * A) = 1 := by rw [mul_assoc, ← mul_assoc Γ, hΓ, one_mul, hA]
  have g2 : Γ * A * (A * Γ) = 1 := by rw [mul_assoc, ← mul_assoc A, hA, one_mul, hΓ]
  refine ⟨?_, ?_⟩
  · calc ((u • (1 : R) - v • A) * (A * Γ) * (u • (1 : R) - v • A))
          * ((u • (1 : R) + v • A) * (Γ * A) * (u • (1 : R) + v • A))
        = (u • (1 : R) - v • A) * ((A * Γ) * (((u • (1 : R) - v • A) * (u • (1 : R) + v • A))
            * (Γ * A))) * (u • (1 : R) + v • A) := by simp only [mul_assoc]
      _ = 1 := by rw [f1, one_mul, g1, mul_one, f1]
  · calc ((u • (1 : R) + v • A) * (Γ * A) * (u • (1 : R) + v • A))
          * ((u • (1 : R) - v • A) * (A * Γ) * (u • (1 : R) - v • A))
        = (u • (1 : R) + v • A) * ((Γ * A) * (((u • (1 : R) + v • A) * (u • (1 : R) - v • A))
            * (A * Γ))) * (u • (1 : R) - v • A) := by simp only [mul_assoc]
      _ = 1 := by rw [f2, one_mul, g2, mul_one, f2]

omit [Algebra ℂ R] in
/-- **The hop, a turning rule that treats the fours alike, and the twist meet the hypotheses of
`quaternion_law`**: with `D = A·Γ − Γ·A` and `N = A·Γ·A`, `X` anticommutes with `D`, `D`
anticommutes with `N`, `X` commutes with `N`, and `N·N = 1`. -/
theorem quaternion_hyps (A Γ X : R) (hA : A * A = 1) (hΓ : Γ * Γ = 1) (hXA : X * A = -(A * X))
    (hXΓ : X * Γ = Γ * X) :
    X * (A * Γ - Γ * A) = -((A * Γ - Γ * A) * X) ∧
    (A * Γ - Γ * A) * (A * Γ * A) = -((A * Γ * A) * (A * Γ - Γ * A)) ∧
    X * (A * Γ * A) = A * Γ * A * X ∧ A * Γ * A * (A * Γ * A) = 1 := by
  have rXA : ∀ t : R, X * (A * t) = -(A * (X * t)) := fun t => by
    rw [← mul_assoc, hXA, neg_mul, mul_assoc]
  have rXΓ : ∀ t : R, X * (Γ * t) = Γ * (X * t) := fun t => by rw [← mul_assoc, hXΓ, mul_assoc]
  have rAA : ∀ t : R, A * (A * t) = t := fun t => by rw [← mul_assoc, hA, one_mul]
  have rΓΓ : ∀ t : R, Γ * (Γ * t) = t := fun t => by rw [← mul_assoc, hΓ, one_mul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [mul_sub, sub_mul, mul_assoc, rXA, rXΓ, hXA, hXΓ, mul_neg]
    abel
  · simp only [mul_sub, sub_mul, mul_assoc, rAA, rΓΓ, hΓ, mul_one]
    abel
  · simp only [mul_assoc, rXA, rXΓ, hXA, mul_neg, neg_neg]
  · simp only [mul_assoc, rAA, rΓΓ, hA]

end Mass

/-- **The angle between the two fours.** Take the field's pattern with the two fours of links turned
against each other by the angle `β`: the amplitude `e^{−iβχ/2}` on a link, `χ = e_x·e_y·e_z`. One step
along a link, counted from the other end, has on this pattern the mean value
`(1/8)·Σ_e cos(p·e + β·χ_e)`, and that is

  `cos β · cos a · cos b · cos c + sin β · sin a · sin b · sin c`.

So by `pass_part` and `mass_law` the rule "this pattern passes, the rest bounce with the phase `D`"
has `cos E = cos(D/2)·(cos β·ccc + sin β·sss)`: at rest and `D = 0`, `E = β`. At `β = 0` it is the
field; at `β = π/4` it is `cos(π/4)·(ccc + sss)`, the law of paper II's body with the mass `π/4`.
(25 Nov: run 1212 counts `β` with the other sign, `− sin β·sss`; the convention is stated in
`Body/Handedness`.) -/
theorem twist_law (β a b c : ℝ) :
    Real.cos (a + b + c + β) + Real.cos (a + b - c - β) + Real.cos (a - b + c - β)
      + Real.cos (a - b - c + β) + Real.cos (-a + b + c - β) + Real.cos (-a + b - c + β)
      + Real.cos (-a - b + c + β) + Real.cos (-a - b - c - β)
      = 8 * (Real.cos β * (Real.cos a * Real.cos b * Real.cos c)
          + Real.sin β * (Real.sin a * Real.sin b * Real.sin c)) := by
  simp only [Real.cos_add, Real.sin_add, Real.cos_sub, Real.sin_sub, Real.cos_neg, Real.sin_neg]
  ring

/-! ## The body as one octonion -/

section BodyOctonion

open Quaternion TopDown.Dynamics.Body.DiracWalk TopDown.Dynamics.Body.DwellFlip

/-- The product of two pairs of quaternions that makes them octonions (one of the usual ways of
doubling): `(a, b)·(c, d) = (a·c − d·b̄, ā·d + c·b)`. -/
def omul (x y : ℍ[ℝ] × ℍ[ℝ]) : ℍ[ℝ] × ℍ[ℝ] :=
  (x.1 * y.1 - y.2 * star x.2, star x.1 * y.2 + y.1 * x.2)

/-- **The move of the body is multiplying by the quaternion `w`**, taken as the octonion `(w, 0)`. -/
theorem move_is_omul (w : ℍ[ℝ]) (Ψ : ℍ[ℝ] × ℍ[ℝ]) : mvE w Ψ = omul (w, 0) Ψ := by
  simp [mvE, omul]

/-- **The mass flip is multiplying by the octonion `cos a + sin a·ℓ`**, `ℓ = (0, 1)`. -/
theorem flip_is_omul (a : ℝ) (Ψ : ℍ[ℝ] × ℍ[ℝ]) :
    flE a Ψ = omul ((Real.cos a : ℍ[ℝ]), (Real.sin a : ℍ[ℝ])) Ψ := by
  refine Prod.ext ?_ ?_
  · simp [flE, rotE, omul, Quaternion.coe_mul_eq_smul, Quaternion.mul_coe_eq_smul, sub_eq_add_neg]
  · simp [flE, rotE, omul, Quaternion.coe_mul_eq_smul, Quaternion.mul_coe_eq_smul]

/-- **The dwell flip is multiplying by the octonion `cos θ + sin θ·(0, i)`.** So the momentum sits in
`i, j, k`, the mass in `ℓ` and the dwell in `i·ℓ`: three parts of one octonion. -/
theorem dwell_is_omul (θ : ℝ) (Ψ : ℍ[ℝ] × ℍ[ℝ]) :
    dwE θ Ψ = omul ((Real.cos θ : ℍ[ℝ]), Real.sin θ • Iq) Ψ := by
  have hI : star Iq = -Iq := by ext <;> simp [Iq]
  refine Prod.ext ?_ ?_
  · simp [dwE, GE, omul, Quaternion.coe_mul_eq_smul, hI]
  · simp [dwE, GE, omul, Quaternion.coe_mul_eq_smul]

/-- **The law of one step of the body.** One step (the move, half the mass flip, the dwell flip,
half the mass flip) plus its inverse is `2·cos θ·cos μ·Re w`. With the three lemmas above this is
`cos E = Re(Q·w)` for the one octonion `Q = cos θ cos μ + cos θ sin μ·ℓ + sin θ·iℓ`: the momentum,
the mass and the dwell in one product. (For the two steps with `+θ` and `−θ` in turn the law is
`DwellFlip.dwell3_dispersion`.) -/
theorem one_step_law (μ θ : ℝ) (w : ℍ[ℝ]) :
    stepE μ θ w + stepEInv μ θ w
      = (2 * (Real.cos θ * Real.cos μ * w.re)) • (1 : Module.End ℝ Amp) := by
  have hs : 2 * Real.cos (μ / 2) * Real.sin (μ / 2) = Real.sin μ := by
    have := Real.sin_two_mul (μ / 2)
    rw [show 2 * (μ / 2) = μ by ring] at this
    linarith
  have e : flE (-(μ / 2)) * dwE (-θ) * flE (-(μ / 2))
      = (Real.cos θ * Real.cos μ) • (1 : Module.End ℝ Amp) - (Real.cos θ * Real.sin μ) • rotE
        - Real.sin θ • GE := by
    have h := three_as_one rotE GE (Real.cos (μ / 2)) (-Real.sin (μ / 2)) (Real.cos θ) (-Real.sin θ)
      rotE_sq GE_rotE (by rw [neg_sq]; exact cs _)
    have k1 : Real.cos θ * (Real.cos (μ / 2) ^ 2 - (-Real.sin (μ / 2)) ^ 2) = Real.cos θ * Real.cos μ := by
      rw [neg_sq, cos_half]
    have k2 : Real.cos θ * (2 * Real.cos (μ / 2) * -Real.sin (μ / 2)) = -(Real.cos θ * Real.sin μ) := by
      rw [← hs]; ring
    unfold flE dwE
    rw [Real.cos_neg, Real.sin_neg, Real.cos_neg, Real.sin_neg, h, k1, k2]
    module
  have hI : stepEInv μ θ w = mvE (star w) * ((Real.cos θ * Real.cos μ) • (1 : Module.End ℝ Amp)
      - (Real.cos θ * Real.sin μ) • rotE - Real.sin θ • GE) := by
    rw [← e]; unfold stepEInv; simp only [mul_assoc]
  have hadd : (Real.cos θ * Real.cos μ) • mvE w + (Real.cos θ * Real.cos μ) • mvE (star w)
      = (2 * (Real.cos θ * Real.cos μ * w.re)) • (1 : Module.End ℝ Amp) := by
    rw [← smul_add, mvE_add, smul_smul]; congr 1; ring
  rw [step_one_flip, hI, ← hadd]
  simp only [add_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, rotE_mvE, GE_mvE]
  abel

/-- **The phase of a wave is made of the two directions left over.** Multiplying the body's octonion
by `(0, k)` and then by `(0, j)` is minus "times `i` from the right" on both quaternions, and
"times `i` from the right" is what a wave of the body turns by from site to site (`DiracWalk.pw`). So of
the seven directions of the octonion, `i, j, k` hold the momentum, `(0,1)` the mass, `(0,i)` the
dwell, and `(0,j)`, `(0,k)` together the phase. -/
theorem phase_is_two_flips (Ψ : ℍ[ℝ] × ℍ[ℝ]) :
    omul (0, Jq) (omul (0, Kq) Ψ) = (-(Ψ.1 * Iq), -(Ψ.2 * Iq)) := by
  have hJ : star Jq = -Jq := by ext <;> simp [Jq]
  have hK : star Kq = -Kq := by ext <;> simp [Kq]
  have hkj : Kq * Jq = -Iq := by ext <;> simp [Kq, Jq, Iq]
  refine Prod.ext ?_ ?_
  · simp only [omul, zero_mul, zero_sub, star_zero, zero_add, hJ, hK, mul_neg, neg_neg, mul_assoc, hkj]
  · simp only [omul, zero_mul, zero_sub, star_zero, zero_add, hJ, hK, mul_neg, neg_neg, mul_assoc, hkj]

end BodyOctonion

end

end TopDown.Dynamics.Body.MassLaw
