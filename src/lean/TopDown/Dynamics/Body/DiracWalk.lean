import TopDown.Dynamics.Coupling.ForcedSource
import TopDown.Statics.Green.GreenSlopeBcc

/-!
# A walk with whole steps on the lattice in three dimensions that feels clock and ruler (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOD-040, BOD-041, BOD-042, BOD-052
**Shows:**
- Formalises top-down statements including norm Sq qx, norm Sq qy, norm Sq qz, weyl norm Sq, weyl_re, unit_mul_star.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Dynamics.Body.DiracWalk

open Quaternion Matrix

noncomputable section

/-! ## The move -/

/-- One axis: the amplitude moves `+1` or `−1` according to its spin along the axis. -/
def qx (p : ℝ) : ℍ[ℝ] := ⟨Real.cos p, -Real.sin p, 0, 0⟩
def qy (p : ℝ) : ℍ[ℝ] := ⟨Real.cos p, 0, -Real.sin p, 0⟩
def qz (p : ℝ) : ℍ[ℝ] := ⟨Real.cos p, 0, 0, -Real.sin p⟩

/-- The move along all three axes, at momentum `p`. -/
def weyl (p : Fin 3 → ℝ) : ℍ[ℝ] := qx (p 0) * qy (p 1) * qz (p 2)

lemma normSq_qx (p : ℝ) : normSq (qx p) = 1 := by
  rw [normSq_def']; simp [qx]

lemma normSq_qy (p : ℝ) : normSq (qy p) = 1 := by
  rw [normSq_def']; simp [qy]

lemma normSq_qz (p : ℝ) : normSq (qz p) = 1 := by
  rw [normSq_def']; simp [qz]

/-- **The move is a rotation.** -/
theorem weyl_normSq (p : Fin 3 → ℝ) : normSq (weyl p) = 1 := by
  unfold weyl
  rw [map_mul, map_mul, normSq_qx, normSq_qy, normSq_qz]
  norm_num

/-- **Its half trace.** -/
theorem weyl_re (p : Fin 3 → ℝ) :
    (weyl p).re = Real.cos (p 0) * Real.cos (p 1) * Real.cos (p 2) +
      Real.sin (p 0) * Real.sin (p 1) * Real.sin (p 2) := by
  simp [weyl, qx, qy, qz]

/-! ## Unit quaternions -/

lemma unit_mul_star {w : ℍ[ℝ]} (h : normSq w = 1) : w * star w = 1 := by
  rw [self_mul_star, h]; rfl

lemma unit_star_mul {w : ℍ[ℝ]} (h : normSq w = 1) : star w * w = 1 := by
  rw [star_mul_self, h]; rfl

lemma unit_sq_re {w : ℍ[ℝ]} (h : normSq w = 1) : (w * w).re = 2 * w.re ^ 2 - 1 := by
  rw [normSq_def'] at h
  rw [re_mul]
  nlinarith

lemma unit_sq_add {w : ℍ[ℝ]} (h : normSq w = 1) :
    w * w + star w * star w = ((2 * (2 * w.re ^ 2 - 1) : ℝ) : ℍ[ℝ]) := by
  have e : star w * star w = star (w * w) := by rw [star_mul]
  rw [e, self_add_star', unit_sq_re h]

/-! ## One step -/

/-- **One step**: the move (`w` on the first handedness, its conjugate on the second), then the
flip by the angle `a` between the two. A 2 × 2 matrix of quaternions: four complex amplitudes. -/
def step (a : ℝ) (w : ℍ[ℝ]) : Matrix (Fin 2) (Fin 2) ℍ[ℝ] :=
  !![Real.cos a • w, -(Real.sin a • star w); Real.sin a • w, Real.cos a • star w]

/-- The step undone. -/
def stepInv (a : ℝ) (w : ℍ[ℝ]) : Matrix (Fin 2) (Fin 2) ℍ[ℝ] :=
  !![Real.cos a • star w, Real.sin a • star w; -(Real.sin a • w), Real.cos a • w]

lemma mat2_ext {A B : Matrix (Fin 2) (Fin 2) ℍ[ℝ]} (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> assumption

lemma coe_eq_smul_one (s : ℝ) : ((s : ℝ) : ℍ[ℝ]) = s • (1 : ℍ[ℝ]) := by
  ext <;> simp

/-- The step undone is its conjugate transpose. -/
theorem step_conjTranspose (a : ℝ) (w : ℍ[ℝ]) : (step a w)ᴴ = stepInv a w := by
  apply mat2_ext
  · show star (Real.cos a • w) = Real.cos a • star w
    rw [Quaternion.star_smul]
  · show star (Real.sin a • w) = Real.sin a • star w
    rw [Quaternion.star_smul]
  · show star (-(Real.sin a • star w)) = -(Real.sin a • w)
    rw [star_neg, Quaternion.star_smul, star_star]
  · show star (Real.cos a • star w) = Real.cos a • w
    rw [Quaternion.star_smul, star_star]

/-- **One step keeps the sum of squares.** -/
theorem step_unitary (a : ℝ) {w : ℍ[ℝ]} (h : normSq w = 1) : step a w * stepInv a w = 1 := by
  have h1 := unit_mul_star h
  have h2 := unit_star_mul h
  have hcs : Real.cos a * Real.cos a + Real.sin a * Real.sin a = 1 := by
    nlinarith [Real.sin_sq_add_cos_sq a]
  rw [step, stepInv, mul_fin_two, one_fin_two]
  have e11 : Real.cos a • w * Real.cos a • star w + -(Real.sin a • star w) * -(Real.sin a • w) = 1 := by
    rw [neg_mul_neg, smul_mul_smul_comm, smul_mul_smul_comm, h1, h2, ← add_smul, hcs, one_smul]
  have e12 : Real.cos a • w * Real.sin a • star w + -(Real.sin a • star w) * Real.cos a • w = 0 := by
    rw [neg_mul, smul_mul_smul_comm, smul_mul_smul_comm, h1, h2, mul_comm (Real.sin a)]; abel
  have e21 : Real.sin a • w * Real.cos a • star w + Real.cos a • star w * -(Real.sin a • w) = 0 := by
    rw [mul_neg, smul_mul_smul_comm, smul_mul_smul_comm, h1, h2, mul_comm (Real.sin a)]; abel
  have e22 : Real.sin a • w * Real.sin a • star w + Real.cos a • star w * Real.cos a • w = 1 := by
    rw [smul_mul_smul_comm, smul_mul_smul_comm, h1, h2, ← add_smul, add_comm, hcs, one_smul]
  rw [e11, e12, e21, e22]

/-- **One step: `U + U⁻¹ = 2·cos a·r`** with `r` the half trace of the move. So the phase `E` of a
step obeys `cos E = cos a · r`. -/
theorem step_trace (a : ℝ) (w : ℍ[ℝ]) :
    step a w + stepInv a w = (2 * Real.cos a * w.re : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) := by
  have hs : w + star w = (2 * w.re : ℝ) • (1 : ℍ[ℝ]) := by rw [self_add_star', coe_eq_smul_one]
  have hs' : star w + w = (2 * w.re : ℝ) • (1 : ℍ[ℝ]) := by rw [add_comm]; exact hs
  apply mat2_ext
  · show Real.cos a • w + Real.cos a • star w = (2 * Real.cos a * w.re : ℝ) • (1 : ℍ[ℝ])
    rw [← smul_add, hs, smul_smul]; congr 1; ring
  · show -(Real.sin a • star w) + Real.sin a • star w = (2 * Real.cos a * w.re : ℝ) • (0 : ℍ[ℝ])
    rw [smul_zero]; abel
  · show Real.sin a • w + -(Real.sin a • w) = (2 * Real.cos a * w.re : ℝ) • (0 : ℍ[ℝ])
    rw [smul_zero]; abel
  · show Real.cos a • star w + Real.cos a • w = (2 * Real.cos a * w.re : ℝ) • (1 : ℍ[ℝ])
    rw [← smul_add, hs', smul_smul]; congr 1; ring

/-! ## Two steps, with two flip angles in turn -/

/-- General form: a step with the angle `a₁`, then one with `a₂`. -/
theorem two_steps_trace (a₁ a₂ : ℝ) {w : ℍ[ℝ]} (h : normSq w = 1) :
    step a₂ w * step a₁ w + stepInv a₁ w * stepInv a₂ w =
      (2 * (Real.cos a₁ * Real.cos a₂ * (2 * w.re ^ 2 - 1) - Real.sin a₁ * Real.sin a₂) : ℝ) •
        (1 : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) := by
  have h1 := unit_mul_star h
  have h2 := unit_star_mul h
  have hY : star w * star w = (2 * (2 * w.re ^ 2 - 1) : ℝ) • (1 : ℍ[ℝ]) - w * w := by
    rw [eq_sub_iff_add_eq, add_comm, unit_sq_add h, coe_eq_smul_one]
  apply mat2_ext
  · rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    show Real.cos a₂ • w * Real.cos a₁ • w + -(Real.sin a₂ • star w) * Real.sin a₁ • w +
        (Real.cos a₁ • star w * Real.cos a₂ • star w + Real.sin a₁ • star w * -(Real.sin a₂ • w)) =
      (2 * (Real.cos a₁ * Real.cos a₂ * (2 * w.re ^ 2 - 1) - Real.sin a₁ * Real.sin a₂) : ℝ) • (1 : ℍ[ℝ])
    simp only [smul_mul_smul_comm, neg_mul, mul_neg, h2, hY]
    module
  · rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    show Real.cos a₂ • w * -(Real.sin a₁ • star w) + -(Real.sin a₂ • star w) * Real.cos a₁ • star w +
        (Real.cos a₁ • star w * Real.sin a₂ • star w + Real.sin a₁ • star w * Real.cos a₂ • w) =
      (2 * (Real.cos a₁ * Real.cos a₂ * (2 * w.re ^ 2 - 1) - Real.sin a₁ * Real.sin a₂) : ℝ) • (0 : ℍ[ℝ])
    simp only [smul_mul_smul_comm, neg_mul, mul_neg, h1, h2, smul_zero]
    module
  · rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    show Real.sin a₂ • w * Real.cos a₁ • w + Real.cos a₂ • star w * Real.sin a₁ • w +
        (-(Real.sin a₁ • w) * Real.cos a₂ • star w + Real.cos a₁ • w * -(Real.sin a₂ • w)) =
      (2 * (Real.cos a₁ * Real.cos a₂ * (2 * w.re ^ 2 - 1) - Real.sin a₁ * Real.sin a₂) : ℝ) • (0 : ℍ[ℝ])
    simp only [smul_mul_smul_comm, neg_mul, mul_neg, h1, h2, smul_zero]
    module
  · rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    show Real.sin a₂ • w * -(Real.sin a₁ • star w) + Real.cos a₂ • star w * Real.cos a₁ • star w +
        (-(Real.sin a₁ • w) * Real.sin a₂ • star w + Real.cos a₁ • w * Real.cos a₂ • w) =
      (2 * (Real.cos a₁ * Real.cos a₂ * (2 * w.re ^ 2 - 1) - Real.sin a₁ * Real.sin a₂) : ℝ) • (1 : ℍ[ℝ])
    simp only [smul_mul_smul_comm, neg_mul, mul_neg, h1, hY]
    module

/-- Two steps: first with the flip angle `μ + θ`, then with `μ − θ`. -/
def twoStep (μ θ : ℝ) (w : ℍ[ℝ]) : Matrix (Fin 2) (Fin 2) ℍ[ℝ] := step (μ - θ) w * step (μ + θ) w

/-- The two steps undone. -/
def twoStepInv (μ θ : ℝ) (w : ℍ[ℝ]) : Matrix (Fin 2) (Fin 2) ℍ[ℝ] :=
  stepInv (μ + θ) w * stepInv (μ - θ) w

theorem twoStep_conjTranspose (μ θ : ℝ) (w : ℍ[ℝ]) : (twoStep μ θ w)ᴴ = twoStepInv μ θ w := by
  unfold twoStep twoStepInv
  rw [conjTranspose_mul, step_conjTranspose, step_conjTranspose]

/-- **Two steps keep the sum of squares.** -/
theorem twoStep_unitary (μ θ : ℝ) {w : ℍ[ℝ]} (h : normSq w = 1) :
    twoStep μ θ w * twoStepInv μ θ w = 1 := by
  unfold twoStep twoStepInv
  rw [mul_assoc, ← mul_assoc (step (μ + θ) w), step_unitary _ h, one_mul, step_unitary _ h]

lemma two_angle_r (μ θ r : ℝ) :
    Real.cos (μ + θ) * Real.cos (μ - θ) * (2 * r ^ 2 - 1) - Real.sin (μ + θ) * Real.sin (μ - θ) =
      1 - 2 * (Real.sin μ ^ 2 * r ^ 2 + Real.cos θ ^ 2 * (1 - r ^ 2)) := by
  have e1 : Real.cos (μ + θ) * Real.cos (μ - θ) =
      Real.cos μ ^ 2 * Real.cos θ ^ 2 - Real.sin μ ^ 2 * Real.sin θ ^ 2 := by
    rw [Real.cos_add, Real.cos_sub]; ring
  have e2 : Real.sin (μ + θ) * Real.sin (μ - θ) =
      Real.sin μ ^ 2 * Real.cos θ ^ 2 - Real.cos μ ^ 2 * Real.sin θ ^ 2 := by
    rw [Real.sin_add, Real.sin_sub]; ring
  rw [e1, e2]
  have hθ : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := by rw [add_comm]; exact Real.sin_sq_add_cos_sq θ
  have h := TopDown.Dynamics.Coupling.ForcedSource.two_angle_algebra (Real.sin μ ^ 2) (Real.cos μ ^ 2) (Real.cos θ ^ 2) (Real.sin θ ^ 2)
    (1 - r ^ 2) (r ^ 2) (Real.sin_sq_add_cos_sq μ) hθ (by ring)
  have e3 : r ^ 2 - (1 - r ^ 2) = 2 * r ^ 2 - 1 := by ring
  rw [e3] at h
  linarith

/-- **The law of the walk in three dimensions.** With the flip angles `μ + θ` and `μ − θ` in turn,
two steps `V` at momentum `p` satisfy `V + V⁻¹ = 2 − 4·(sin² μ·r² + cos² θ·(1 − r²))` with
`r = cos p₀ cos p₁ cos p₂ + sin p₀ sin p₁ sin p₂`. So with `E` the phase turned per step,
`sin² E = sin² μ·r² + cos² θ·(1 − r²)`. -/
theorem dirac3_dispersion (μ θ : ℝ) (p : Fin 3 → ℝ) :
    twoStep μ θ (weyl p) + twoStepInv μ θ (weyl p) =
      (2 - 4 * (Real.sin μ ^ 2 * (weyl p).re ^ 2 + Real.cos θ ^ 2 * (1 - (weyl p).re ^ 2)) : ℝ) •
        (1 : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) := by
  unfold twoStep twoStepInv
  rw [two_steps_trace (μ + θ) (μ - θ) (weyl_normSq p), two_angle_r]
  congr 1
  ring

/-- **Along a lattice axis the law is that of the walk in one dimension**:
`sin² E = sin² μ·cos² κ + cos² θ·sin² κ`. -/
theorem dirac3_axis (μ θ κ : ℝ) :
    twoStep μ θ (weyl ![κ, 0, 0]) + twoStepInv μ θ (weyl ![κ, 0, 0]) =
      (2 - 4 * (Real.sin μ ^ 2 * Real.cos κ ^ 2 + Real.cos θ ^ 2 * Real.sin κ ^ 2) : ℝ) •
        (1 : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) := by
  have hr : (weyl ![κ, 0, 0]).re = Real.cos κ := by rw [weyl_re]; simp
  have e : 1 - Real.cos κ ^ 2 = Real.sin κ ^ 2 := by linarith [Real.sin_sq_add_cos_sq κ]
  rw [dirac3_dispersion, hr, e]

/-- **At rest** the phase per step is the flip angle: `V + V⁻¹ = 2·cos 2μ`. -/
theorem dirac3_rest (μ θ : ℝ) :
    twoStep μ θ (weyl ![0, 0, 0]) + twoStepInv μ θ (weyl ![0, 0, 0]) =
      (2 * Real.cos (2 * μ) : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) := by
  rw [dirac3_dispersion, weyl_re]
  have h := Real.sin_sq_add_cos_sq μ
  congr 1
  simp [Real.cos_two_mul]
  nlinarith

/-- **Light**: without mass, `sin² E = cos² θ·(1 − r²)`. The alternating angle slows light and gives
it no mass: at `p = 0` the phase is zero. -/
theorem dirac3_light (θ : ℝ) (p : Fin 3 → ℝ) :
    twoStep 0 θ (weyl p) + twoStepInv 0 θ (weyl p) =
      (2 - 4 * (Real.cos θ ^ 2 * (1 - (weyl p).re ^ 2)) : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) := by
  rw [dirac3_dispersion]
  congr 1
  simp

/-! ## The walk on the lattice

So far a step was a matrix at a given momentum. Here it is a rule on the sites of the lattice. An
amplitude of one handedness is a quaternion at each site (two complex amplitudes; the complex unit
acts from the right as the quaternion `i`). -/

open TopDown.Statics.Green.GreenFunction

/-- The quaternion units. -/
def Iq : ℍ[ℝ] := ⟨0, 1, 0, 0⟩
def Jq : ℍ[ℝ] := ⟨0, 0, 1, 0⟩
def Kq : ℍ[ℝ] := ⟨0, 0, 0, 1⟩

/-- One site along the axis `a`. -/
def ax (a : Fin 3) : Z3 := Pi.single a 1

/-- **The move along one axis.** The part of the amplitude with spin up along the axis comes from
the site behind, the part with spin down from the site ahead. (`q` is the quaternion unit of the
axis; the spin along the axis is `χ ↦ −q·χ·i`.) -/
def move (q : ℍ[ℝ]) (a : Fin 3) (ψ : Z3 → ℍ[ℝ]) (n : Z3) : ℍ[ℝ] :=
  (1 / 2 : ℝ) • (ψ (n - ax a) - q * ψ (n - ax a) * Iq) + (1 / 2 : ℝ) • (ψ (n + ax a) + q * ψ (n + ax a) * Iq)

/-- The move along one axis undone: the two directions exchanged. -/
def moveInv (q : ℍ[ℝ]) (a : Fin 3) (ψ : Z3 → ℍ[ℝ]) (n : Z3) : ℍ[ℝ] :=
  (1 / 2 : ℝ) • (ψ (n + ax a) - q * ψ (n + ax a) * Iq) + (1 / 2 : ℝ) • (ψ (n - ax a) + q * ψ (n - ax a) * Iq)

/-- **The move of the first handedness**: along z, then y, then x. Every axis moves by one. -/
def weylMove (ψ : Z3 → ℍ[ℝ]) : Z3 → ℍ[ℝ] := move Iq 0 (move Jq 1 (move Kq 2 ψ))

/-- The move of the second handedness: the first undone. -/
def weylInv (ψ : Z3 → ℍ[ℝ]) : Z3 → ℍ[ℝ] := moveInv Kq 2 (moveInv Jq 1 (moveInv Iq 0 ψ))

/-- **One step of the walk on the lattice**: both handednesses move, then they are turned into each
other by the angle `a n`, which may differ from site to site. -/
def latticeStep (a : Z3 → ℝ) (Ψ : (Z3 → ℍ[ℝ]) × (Z3 → ℍ[ℝ])) : (Z3 → ℍ[ℝ]) × (Z3 → ℍ[ℝ]) :=
  (fun n => Real.cos (a n) • weylMove Ψ.1 n - Real.sin (a n) • weylInv Ψ.2 n,
   fun n => Real.sin (a n) • weylMove Ψ.1 n + Real.cos (a n) • weylInv Ψ.2 n)

/-! ### Plane waves -/

/-- The phase `e^{i t}`, as a quaternion. -/
def cexp (t : ℝ) : ℍ[ℝ] := ⟨Real.cos t, Real.sin t, 0, 0⟩

lemma cexp_add (s t : ℝ) : cexp (s + t) = cexp s * cexp t := by
  ext <;> simp [cexp, Real.cos_add, Real.sin_add] <;> ring

def dotp (p : Fin 3 → ℝ) (n : Z3) : ℝ := ∑ i, p i * (n i : ℝ)

lemma dotp_add_ax (p : Fin 3 → ℝ) (n : Z3) (a : Fin 3) : dotp p (n + ax a) = dotp p n + p a := by
  unfold dotp ax
  fin_cases a <;> simp [Fin.sum_univ_three, Pi.single_apply] <;> ring

lemma dotp_sub_ax (p : Fin 3 → ℝ) (n : Z3) (a : Fin 3) : dotp p (n - ax a) = dotp p n - p a := by
  unfold dotp ax
  fin_cases a <;> simp [Fin.sum_univ_three, Pi.single_apply] <;> ring

/-- A plane wave of momentum `p` with the amplitude `χ`. -/
def pw (p : Fin 3 → ℝ) (χ : ℍ[ℝ]) (n : Z3) : ℍ[ℝ] := χ * cexp (dotp p n)

lemma pw_add (p : Fin 3 → ℝ) (χ : ℍ[ℝ]) (n : Z3) (a : Fin 3) :
    pw p χ (n + ax a) = pw p χ n * cexp (p a) := by
  unfold pw; rw [dotp_add_ax, cexp_add, mul_assoc]

lemma pw_sub (p : Fin 3 → ℝ) (χ : ℍ[ℝ]) (n : Z3) (a : Fin 3) :
    pw p χ (n - ax a) = pw p χ n * cexp (-p a) := by
  unfold pw; rw [dotp_sub_ax, sub_eq_add_neg, cexp_add, mul_assoc]

lemma move_alg (q X : ℍ[ℝ]) (t : ℝ) :
    (1 / 2 : ℝ) • (X * cexp (-t) - q * (X * cexp (-t)) * Iq) + (1 / 2 : ℝ) • (X * cexp t + q * (X * cexp t) * Iq) =
      ((Real.cos t : ℍ[ℝ]) - Real.sin t • q) * X := by
  ext <;> simp [cexp, Iq] <;> ring

lemma moveInv_alg (q X : ℍ[ℝ]) (t : ℝ) :
    (1 / 2 : ℝ) • (X * cexp t - q * (X * cexp t) * Iq) + (1 / 2 : ℝ) • (X * cexp (-t) + q * (X * cexp (-t)) * Iq) =
      ((Real.cos t : ℍ[ℝ]) + Real.sin t • q) * X := by
  ext <;> simp [cexp, Iq] <;> ring

/-- **A move turns a plane wave into a plane wave**, with the amplitude multiplied from the left by
`cos p_a − sin p_a·q`. -/
theorem move_pw (q : ℍ[ℝ]) (a : Fin 3) (p : Fin 3 → ℝ) (χ : ℍ[ℝ]) :
    move q a (pw p χ) = pw p (((Real.cos (p a) : ℍ[ℝ]) - Real.sin (p a) • q) * χ) := by
  funext n
  unfold move
  rw [pw_sub, pw_add, move_alg]
  unfold pw
  rw [mul_assoc]

theorem moveInv_pw (q : ℍ[ℝ]) (a : Fin 3) (p : Fin 3 → ℝ) (χ : ℍ[ℝ]) :
    moveInv q a (pw p χ) = pw p (((Real.cos (p a) : ℍ[ℝ]) + Real.sin (p a) • q) * χ) := by
  funext n
  unfold moveInv
  rw [pw_sub, pw_add, moveInv_alg]
  unfold pw
  rw [mul_assoc]

lemma qx_eq (t : ℝ) : ((Real.cos t : ℍ[ℝ]) - Real.sin t • Iq) = qx t := by ext <;> simp [qx, Iq]
lemma qy_eq (t : ℝ) : ((Real.cos t : ℍ[ℝ]) - Real.sin t • Jq) = qy t := by ext <;> simp [qy, Jq]
lemma qz_eq (t : ℝ) : ((Real.cos t : ℍ[ℝ]) - Real.sin t • Kq) = qz t := by ext <;> simp [qz, Kq]
lemma qx_star (t : ℝ) : ((Real.cos t : ℍ[ℝ]) + Real.sin t • Iq) = star (qx t) := by ext <;> simp [qx, Iq]
lemma qy_star (t : ℝ) : ((Real.cos t : ℍ[ℝ]) + Real.sin t • Jq) = star (qy t) := by ext <;> simp [qy, Jq]
lemma qz_star (t : ℝ) : ((Real.cos t : ℍ[ℝ]) + Real.sin t • Kq) = star (qz t) := by ext <;> simp [qz, Kq]

/-- **The move of the first handedness on a plane wave** multiplies the amplitude by `weyl p`. -/
theorem weylMove_pw (p : Fin 3 → ℝ) (χ : ℍ[ℝ]) : weylMove (pw p χ) = pw p (weyl p * χ) := by
  unfold weylMove weyl
  rw [move_pw, move_pw, move_pw, qx_eq, qy_eq, qz_eq, mul_assoc, mul_assoc]

/-- The move of the second handedness multiplies it by the conjugate of `weyl p`. -/
theorem weylInv_pw (p : Fin 3 → ℝ) (χ : ℍ[ℝ]) : weylInv (pw p χ) = pw p (star (weyl p) * χ) := by
  unfold weylInv weyl
  rw [moveInv_pw, moveInv_pw, moveInv_pw, qx_star, qy_star, qz_star, star_mul, star_mul, mul_assoc, mul_assoc]

/-- **On plane waves the step on the lattice is the matrix `step`.** With the same flip angle `a`
at every site, the plane wave of momentum `p` with amplitudes `(χ₁, χ₂)` goes to the plane wave with
amplitudes `step a (weyl p)` applied to `(χ₁, χ₂)`. So the law proven for the matrices
(`dirac3_dispersion`) is the law of this walk. -/
theorem latticeStep_pw (a : ℝ) (p : Fin 3 → ℝ) (χ₁ χ₂ : ℍ[ℝ]) :
    latticeStep (fun _ => a) (pw p χ₁, pw p χ₂) =
      (pw p (Real.cos a • weyl p * χ₁ + -(Real.sin a • star (weyl p)) * χ₂),
       pw p (Real.sin a • weyl p * χ₁ + Real.cos a • star (weyl p) * χ₂)) := by
  unfold latticeStep
  rw [weylMove_pw, weylInv_pw]
  refine Prod.ext ?_ ?_
  · funext n
    simp only [pw, add_mul, neg_mul, smul_mul_assoc, sub_eq_add_neg]
  · funext n
    simp only [pw, add_mul, smul_mul_assoc]

/-! ### Every axis moves by one: the step uses the eight neighbours only -/

lemma move_congr {q : ℍ[ℝ]} {a : Fin 3} {ψ φ : Z3 → ℍ[ℝ]} {n : Z3}
    (h1 : ψ (n - ax a) = φ (n - ax a)) (h2 : ψ (n + ax a) = φ (n + ax a)) :
    move q a ψ n = move q a φ n := by
  unfold move; rw [h1, h2]

lemma moveInv_congr {q : ℍ[ℝ]} {a : Fin 3} {ψ φ : Z3 → ℍ[ℝ]} {n : Z3}
    (h1 : ψ (n + ax a) = φ (n + ax a)) (h2 : ψ (n - ax a) = φ (n - ax a)) :
    moveInv q a ψ n = moveInv q a φ n := by
  unfold moveInv; rw [h1, h2]

lemma leaf {ψ φ : Z3 → ℍ[ℝ]} {n : Z3} (h : ∀ e ∈ steps, ψ (n + e) = φ (n + e)) (P : Z3)
    (hP : P - n ∈ steps) : ψ P = φ P := by
  have := h _ hP
  rwa [add_sub_cancel] at this

/-- **The move reaches the eight neighbours and no other site**: if two amplitudes agree at the
eight sites `n + e`, with every coordinate of `e` equal to `+1` or `−1`, their moves agree at `n`.
Nothing stays, and nothing moves along fewer than three axes. -/
theorem weylMove_local {ψ φ : Z3 → ℍ[ℝ]} {n : Z3} (h : ∀ e ∈ steps, ψ (n + e) = φ (n + e)) :
    weylMove ψ n = weylMove φ n := by
  unfold weylMove
  apply move_congr <;> apply move_congr <;> apply move_congr <;>
    (apply leaf h; rw [TopDown.Statics.Green.GreenSlopeBcc.mem_steps_iff]; intro i; fin_cases i <;> simp [ax])

theorem weylInv_local {ψ φ : Z3 → ℍ[ℝ]} {n : Z3} (h : ∀ e ∈ steps, ψ (n + e) = φ (n + e)) :
    weylInv ψ n = weylInv φ n := by
  unfold weylInv
  apply moveInv_congr <;> apply moveInv_congr <;> apply moveInv_congr <;>
    (apply leaf h; rw [TopDown.Statics.Green.GreenSlopeBcc.mem_steps_iff]; intro i; fin_cases i <;> simp [ax])

/-- **One step of the walk uses the eight neighbours only**, whatever the flip angles. -/
theorem latticeStep_local (a : Z3 → ℝ) {Ψ Φ : (Z3 → ℍ[ℝ]) × (Z3 → ℍ[ℝ])} {n : Z3}
    (h1 : ∀ e ∈ steps, Ψ.1 (n + e) = Φ.1 (n + e)) (h2 : ∀ e ∈ steps, Ψ.2 (n + e) = Φ.2 (n + e)) :
    (latticeStep a Ψ).1 n = (latticeStep a Φ).1 n ∧ (latticeStep a Ψ).2 n = (latticeStep a Φ).2 n := by
  unfold latticeStep
  simp only
  rw [weylMove_local h1, weylInv_local h2]
  exact ⟨rfl, rfl⟩

/-! ### The walk keeps the sum of squares, in any field -/

open Function in
/-- An amplitude that vanishes outside finitely many sites. -/
def Fin0 (ψ : Z3 → ℍ[ℝ]) : Prop := (Function.support ψ).Finite

/-- The part with spin up along the axis of `q`, and the part with spin down. -/
def up (q χ : ℍ[ℝ]) : ℍ[ℝ] := (1 / 2 : ℝ) • (χ - q * χ * Iq)
def dn (q χ : ℍ[ℝ]) : ℍ[ℝ] := (1 / 2 : ℝ) • (χ + q * χ * Iq)

lemma up_zero (q : ℍ[ℝ]) : up q 0 = 0 := by simp [up]
lemma dn_zero (q : ℍ[ℝ]) : dn q 0 = 0 := by simp [dn]

lemma move_eq (q : ℍ[ℝ]) (a : Fin 3) (ψ : Z3 → ℍ[ℝ]) (n : Z3) :
    move q a ψ n = up q (ψ (n - ax a)) + dn q (ψ (n + ax a)) := rfl

lemma moveInv_eq (q : ℍ[ℝ]) (a : Fin 3) (ψ : Z3 → ℍ[ℝ]) (n : Z3) :
    moveInv q a ψ n = up q (ψ (n + ax a)) + dn q (ψ (n - ax a)) := rfl

/-- The two spin parts are at right angles: their squares add. -/
lemma split_sq {q : ℍ[ℝ]} (hq : q = Iq ∨ q = Jq ∨ q = Kq) (A B : ℍ[ℝ]) :
    normSq (up q A + dn q B) = normSq (up q A) + normSq (dn q B) := by
  rcases hq with rfl | rfl | rfl <;>
    (simp only [normSq_def', up, dn, Iq, Jq, Kq]; simp; ring)

lemma whole_sq {q : ℍ[ℝ]} (hq : q = Iq ∨ q = Jq ∨ q = Kq) (χ : ℍ[ℝ]) :
    normSq (up q χ) + normSq (dn q χ) = normSq χ := by
  rcases hq with rfl | rfl | rfl <;>
    (simp only [normSq_def', up, dn, Iq, Jq, Kq]; simp; ring)

lemma fin_comp {ψ : Z3 → ℍ[ℝ]} (hψ : Fin0 ψ) (F : ℍ[ℝ] → ℝ) (hF : F 0 = 0) (d : Z3) :
    (Function.support fun n => F (ψ (n + d))).Finite := by
  have h1 : (Function.support fun n => ψ (n + d)).Finite :=
    Set.Finite.preimage (Set.injOn_of_injective (add_left_injective d)) hψ
  refine h1.subset fun n hn => ?_
  intro h0
  apply hn
  show F (ψ (n + d)) = 0
  rw [show ψ (n + d) = 0 from h0, hF]

lemma tsum_shift (f : Z3 → ℝ) (d : Z3) : ∑' n, f (n + d) = ∑' n, f n :=
  (Equiv.addRight d).tsum_eq f

/-- **A move keeps the sum of squares.** -/
theorem move_norm {q : ℍ[ℝ]} (hq : q = Iq ∨ q = Jq ∨ q = Kq) (a : Fin 3) {ψ : Z3 → ℍ[ℝ]} (hψ : Fin0 ψ) :
    ∑' n, normSq (move q a ψ n) = ∑' n, normSq (ψ n) := by
  have hu : ∀ d, Summable fun n => normSq (up q (ψ (n + d))) := fun d =>
    summable_of_hasFiniteSupport (fin_comp hψ (fun χ => normSq (up q χ)) (by simp [up_zero]) d)
  have hd : ∀ d, Summable fun n => normSq (dn q (ψ (n + d))) := fun d =>
    summable_of_hasFiniteSupport (fin_comp hψ (fun χ => normSq (dn q χ)) (by simp [dn_zero]) d)
  have e1 : ∀ n, normSq (move q a ψ n) =
      normSq (up q (ψ (n + -ax a))) + normSq (dn q (ψ (n + ax a))) := by
    intro n; rw [move_eq, split_sq hq, sub_eq_add_neg]
  rw [tsum_congr e1, Summable.tsum_add (hu _) (hd _),
    tsum_shift (fun n => normSq (up q (ψ n))), tsum_shift (fun n => normSq (dn q (ψ n)))]
  have h0u := hu 0; have h0d := hd 0
  simp only [add_zero] at h0u h0d
  rw [← Summable.tsum_add h0u h0d]
  exact tsum_congr fun n => whole_sq hq (ψ n)

theorem moveInv_norm {q : ℍ[ℝ]} (hq : q = Iq ∨ q = Jq ∨ q = Kq) (a : Fin 3) {ψ : Z3 → ℍ[ℝ]} (hψ : Fin0 ψ) :
    ∑' n, normSq (moveInv q a ψ n) = ∑' n, normSq (ψ n) := by
  have hu : ∀ d, Summable fun n => normSq (up q (ψ (n + d))) := fun d =>
    summable_of_hasFiniteSupport (fin_comp hψ (fun χ => normSq (up q χ)) (by simp [up_zero]) d)
  have hd : ∀ d, Summable fun n => normSq (dn q (ψ (n + d))) := fun d =>
    summable_of_hasFiniteSupport (fin_comp hψ (fun χ => normSq (dn q χ)) (by simp [dn_zero]) d)
  have e1 : ∀ n, normSq (moveInv q a ψ n) =
      normSq (up q (ψ (n + ax a))) + normSq (dn q (ψ (n + -ax a))) := by
    intro n; rw [moveInv_eq, split_sq hq, sub_eq_add_neg]
  rw [tsum_congr e1, Summable.tsum_add (hu _) (hd _),
    tsum_shift (fun n => normSq (up q (ψ n))), tsum_shift (fun n => normSq (dn q (ψ n)))]
  have h0u := hu 0; have h0d := hd 0
  simp only [add_zero] at h0u h0d
  rw [← Summable.tsum_add h0u h0d]
  exact tsum_congr fun n => whole_sq hq (ψ n)

/-- A move of an amplitude that vanishes outside finitely many sites vanishes outside finitely many. -/
lemma move_fin (q : ℍ[ℝ]) (a : Fin 3) {ψ : Z3 → ℍ[ℝ]} (hψ : Fin0 ψ) : Fin0 (move q a ψ) := by
  have h1 : (Function.support fun n => ψ (n + -ax a)).Finite :=
    Set.Finite.preimage (Set.injOn_of_injective (add_left_injective _)) hψ
  have h2 : (Function.support fun n => ψ (n + ax a)).Finite :=
    Set.Finite.preimage (Set.injOn_of_injective (add_left_injective _)) hψ
  refine (h1.union h2).subset fun n hn => ?_
  by_contra hnot
  simp only [Set.mem_union, Function.mem_support, not_or, not_not] at hnot
  apply hn
  show move q a ψ n = 0
  rw [move_eq, sub_eq_add_neg, hnot.1, hnot.2, up_zero, dn_zero, add_zero]

lemma moveInv_fin (q : ℍ[ℝ]) (a : Fin 3) {ψ : Z3 → ℍ[ℝ]} (hψ : Fin0 ψ) : Fin0 (moveInv q a ψ) := by
  have h1 : (Function.support fun n => ψ (n + -ax a)).Finite :=
    Set.Finite.preimage (Set.injOn_of_injective (add_left_injective _)) hψ
  have h2 : (Function.support fun n => ψ (n + ax a)).Finite :=
    Set.Finite.preimage (Set.injOn_of_injective (add_left_injective _)) hψ
  refine (h1.union h2).subset fun n hn => ?_
  by_contra hnot
  simp only [Set.mem_union, Function.mem_support, not_or, not_not] at hnot
  apply hn
  show moveInv q a ψ n = 0
  rw [moveInv_eq, sub_eq_add_neg, hnot.1, hnot.2, up_zero, dn_zero, add_zero]

theorem weylMove_norm {ψ : Z3 → ℍ[ℝ]} (hψ : Fin0 ψ) :
    ∑' n, normSq (weylMove ψ n) = ∑' n, normSq (ψ n) := by
  unfold weylMove
  rw [move_norm (Or.inl rfl) 0 (move_fin _ _ (move_fin _ _ hψ)),
    move_norm (Or.inr (Or.inl rfl)) 1 (move_fin _ _ hψ), move_norm (Or.inr (Or.inr rfl)) 2 hψ]

theorem weylInv_norm {ψ : Z3 → ℍ[ℝ]} (hψ : Fin0 ψ) :
    ∑' n, normSq (weylInv ψ n) = ∑' n, normSq (ψ n) := by
  unfold weylInv
  rw [moveInv_norm (Or.inr (Or.inr rfl)) 2 (moveInv_fin _ _ (moveInv_fin _ _ hψ)),
    moveInv_norm (Or.inr (Or.inl rfl)) 1 (moveInv_fin _ _ hψ), moveInv_norm (Or.inl rfl) 0 hψ]

lemma rot_sq (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) (A B : ℍ[ℝ]) :
    normSq (c • A - s • B) + normSq (s • A + c • B) = normSq A + normSq B := by
  simp only [normSq_def']
  simp
  linear_combination (A.re ^ 2 + A.imI ^ 2 + A.imJ ^ 2 + A.imK ^ 2 + B.re ^ 2 + B.imI ^ 2 + B.imJ ^ 2 + B.imK ^ 2) * h

/-- **One step of the walk keeps the sum of squares, in any field**: the flip angle may differ from
site to site. Stated for amplitudes that vanish outside finitely many sites. -/
theorem latticeStep_norm (a : Z3 → ℝ) {Ψ : (Z3 → ℍ[ℝ]) × (Z3 → ℍ[ℝ])} (h1 : Fin0 Ψ.1) (h2 : Fin0 Ψ.2) :
    ∑' n, (normSq ((latticeStep a Ψ).1 n) + normSq ((latticeStep a Ψ).2 n)) =
      ∑' n, normSq (Ψ.1 n) + ∑' n, normSq (Ψ.2 n) := by
  have hrot : ∀ n, normSq ((latticeStep a Ψ).1 n) + normSq ((latticeStep a Ψ).2 n) =
      normSq (weylMove Ψ.1 n) + normSq (weylInv Ψ.2 n) := by
    intro n
    exact rot_sq _ _ (by rw [add_comm]; exact Real.sin_sq_add_cos_sq (a n)) _ _
  have hf1 : Fin0 (weylMove Ψ.1) := move_fin _ _ (move_fin _ _ (move_fin _ _ h1))
  have hf2 : Fin0 (weylInv Ψ.2) := moveInv_fin _ _ (moveInv_fin _ _ (moveInv_fin _ _ h2))
  have s1 : Summable fun n => normSq (weylMove Ψ.1 n) := by
    have := fin_comp hf1 (fun χ => normSq χ) (by simp) 0
    simp only [add_zero] at this
    exact summable_of_hasFiniteSupport this
  have s2 : Summable fun n => normSq (weylInv Ψ.2 n) := by
    have := fin_comp hf2 (fun χ => normSq χ) (by simp) 0
    simp only [add_zero] at this
    exact summable_of_hasFiniteSupport this
  rw [tsum_congr hrot, Summable.tsum_add s1 s2, weylMove_norm h1, weylInv_norm h2]

/-! ### The heaviest body: it turns at every step, is back after two, and cannot move -/

lemma back_alg (q : ℍ[ℝ]) (hq : q = Iq ∨ q = Jq ∨ q = Kq) (X Y Z : ℍ[ℝ]) :
    (1 / 2 : ℝ) • (((1 / 2 : ℝ) • (X - q * X * Iq) + (1 / 2 : ℝ) • (Y + q * Y * Iq))
        - q * ((1 / 2 : ℝ) • (X - q * X * Iq) + (1 / 2 : ℝ) • (Y + q * Y * Iq)) * Iq)
      + (1 / 2 : ℝ) • (((1 / 2 : ℝ) • (Z - q * Z * Iq) + (1 / 2 : ℝ) • (X + q * X * Iq))
        + q * ((1 / 2 : ℝ) • (Z - q * Z * Iq) + (1 / 2 : ℝ) • (X + q * X * Iq)) * Iq) = X := by
  rcases hq with h | h | h <;> subst h <;> ext <;> simp [Iq, Jq, Kq] <;> ring

/-- A move undone is no move. -/
theorem moveInv_move (q : ℍ[ℝ]) (hq : q = Iq ∨ q = Jq ∨ q = Kq) (a : Fin 3) (ψ : Z3 → ℍ[ℝ]) :
    moveInv q a (move q a ψ) = ψ := by
  funext n
  unfold moveInv move
  have e1 : n + ax a - ax a = n := by abel
  have e2 : n - ax a + ax a = n := by abel
  rw [e1, e2]
  exact back_alg q hq (ψ n) (ψ (n + ax a + ax a)) (ψ (n - ax a - ax a))

theorem move_moveInv (q : ℍ[ℝ]) (hq : q = Iq ∨ q = Jq ∨ q = Kq) (a : Fin 3) (ψ : Z3 → ℍ[ℝ]) :
    move q a (moveInv q a ψ) = ψ := by
  funext n
  unfold moveInv move
  beta_reduce
  have e1 : n + ax a - ax a = n := by abel
  have e2 : n - ax a + ax a = n := by abel
  rw [e1, e2]
  exact back_alg q hq (ψ n) (ψ (n - ax a - ax a)) (ψ (n + ax a + ax a))

/-- The move of the second handedness undoes that of the first, and the other way round. -/
theorem weylInv_weylMove (ψ : Z3 → ℍ[ℝ]) : weylInv (weylMove ψ) = ψ := by
  unfold weylInv weylMove
  rw [moveInv_move Iq (Or.inl rfl), moveInv_move Jq (Or.inr (Or.inl rfl)),
    moveInv_move Kq (Or.inr (Or.inr rfl))]

theorem weylMove_weylInv (ψ : Z3 → ℍ[ℝ]) : weylMove (weylInv ψ) = ψ := by
  unfold weylInv weylMove
  rw [move_moveInv Kq (Or.inr (Or.inr rfl)), move_moveInv Jq (Or.inr (Or.inl rfl)),
    move_moveInv Iq (Or.inl rfl)]

lemma move_neg (q : ℍ[ℝ]) (a : Fin 3) (ψ : Z3 → ℍ[ℝ]) :
    move q a (fun n => -ψ n) = fun n => -move q a ψ n := by
  funext n
  unfold move
  simp only [mul_neg, neg_mul, smul_neg, smul_sub, smul_add]
  abel

lemma moveInv_neg (q : ℍ[ℝ]) (a : Fin 3) (ψ : Z3 → ℍ[ℝ]) :
    moveInv q a (fun n => -ψ n) = fun n => -moveInv q a ψ n := by
  funext n
  unfold moveInv
  simp only [mul_neg, neg_mul, smul_neg, smul_sub, smul_add]
  abel

lemma weylMove_neg (ψ : Z3 → ℍ[ℝ]) : weylMove (fun n => -ψ n) = fun n => -weylMove ψ n := by
  unfold weylMove
  rw [move_neg, move_neg, move_neg]

/-- **Light only moves.** With the flip angle zero a step is the move alone. (In one dimension it
then never comes back to a site. In three dimensions it can: the spins along the three axes do not
commute, and of an amplitude on one site a quarter of the weight is back after two moves; run 1025.) -/
theorem light_moves_on (Ψ : (Z3 → ℍ[ℝ]) × (Z3 → ℍ[ℝ])) :
    latticeStep (fun _ => 0) Ψ = (weylMove Ψ.1, weylInv Ψ.2) := by
  unfold latticeStep
  refine Prod.ext ?_ ?_ <;> funext n <;> simp

/-- **The heaviest body.** With the flip angle `π/2` at every site, two steps of the walk are minus
the identity: every amplitude is back on its site, whatever the amplitudes were. Such a body goes
one step and comes back, and nothing moves it. -/
theorem heaviest_returns (Ψ : (Z3 → ℍ[ℝ]) × (Z3 → ℍ[ℝ])) :
    latticeStep (fun _ => Real.pi / 2) (latticeStep (fun _ => Real.pi / 2) Ψ)
      = (fun n => -Ψ.1 n, fun n => -Ψ.2 n) := by
  have h1 : latticeStep (fun _ => Real.pi / 2) Ψ = (fun n => -weylInv Ψ.2 n, weylMove Ψ.1) := by
    unfold latticeStep
    refine Prod.ext ?_ ?_ <;> funext n <;> simp
  have h2 : ∀ Φ : (Z3 → ℍ[ℝ]) × (Z3 → ℍ[ℝ]),
      latticeStep (fun _ => Real.pi / 2) Φ = (fun n => -weylInv Φ.2 n, weylMove Φ.1) := by
    intro Φ
    unfold latticeStep
    refine Prod.ext ?_ ?_ <;> funext n <;> simp
  rw [h1, h2]
  simp only
  rw [weylInv_weylMove, weylMove_neg, weylMove_weylInv]

/-- The same in the law of the walk: at the flip angle `π/2`, without the ruler, the two-step matrix
plus its inverse is `−2` at every momentum, so the phase per step is `π/2` whatever the momentum. -/
theorem dirac3_heaviest (p : Fin 3 → ℝ) :
    twoStep (Real.pi / 2) 0 (weyl p) + twoStepInv (Real.pi / 2) 0 (weyl p) =
      (-2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) := by
  rw [dirac3_dispersion]
  congr 1
  simp
  ring

end

end TopDown.Dynamics.Body.DiracWalk
