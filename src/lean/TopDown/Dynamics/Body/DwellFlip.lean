import TopDown.Dynamics.Body.DiracWalk
import TopDown.Dynamics.Coupling.WalkMomentum

/-!
# The step with the dwell flip about the second axis (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOD-035, BOD-063
**Shows:**
- Formalises top-down statements including exp4, core, dwell_law, sandwich, flip_unit, flip_turned.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Dynamics.Body.DwellFlip

open Quaternion

noncomputable section

/-! ## The law, in any ring -/

section Abstract

variable {R : Type*} [Ring R] [Module ℝ R] [IsScalarTower ℝ R R] [SMulCommClass ℝ R R]

lemma exp4 (c : ℝ) (X Y Z W : R) :
    (c • X - Y) * (c • Z + W) = (c * c) • (X * Z) + c • (X * W) - c • (Y * Z) - Y * W := by
  simp only [sub_mul, mul_add, smul_mul_assoc, mul_smul_comm]
  module

/-- The two steps, with everything turned by half a mass flip: `(c − P)·A·(c + P)·A` and its
inverse add up to `c²·(A² + A⁻²) − 2·P²`. -/
lemma core (c : ℝ) (A A' P : R) (hAA' : A * A' = 1) (hA'A : A' * A = 1) (hPA : P * A = A' * P) :
    (c • (1 : R) - P) * A * ((c • (1 : R) + P) * A) + A' * (c • (1 : R) - P) * (A' * (c • (1 : R) + P))
      = (c * c) • (A * A + A' * A') - (2 : ℝ) • (P * P) := by
  have hAP : A * P = P * A' := by
    calc A * P = A * P * (A * A') := by rw [hAA', mul_one]
      _ = A * (P * A) * A' := by simp only [mul_assoc]
      _ = A * (A' * P) * A' := by rw [hPA]
      _ = (A * A') * P * A' := by simp only [mul_assoc]
      _ = P * A' := by rw [hAA', one_mul]
  have e1 : (c • (1 : R) - P) * A = c • A - A' * P := by rw [sub_mul, smul_mul_assoc, one_mul, hPA]
  have e2 : (c • (1 : R) + P) * A = c • A + A' * P := by rw [add_mul, smul_mul_assoc, one_mul, hPA]
  have e3 : A' * (c • (1 : R) - P) = c • A' - A' * P := by rw [mul_sub, mul_smul_comm, mul_one]
  have e4 : A' * (c • (1 : R) + P) = c • A' + A' * P := by rw [mul_add, mul_smul_comm, mul_one]
  have f1 : A * (A' * P) = P := by rw [← mul_assoc, hAA', one_mul]
  have f2 : A' * P * A = A' * A' * P := by rw [mul_assoc, hPA, ← mul_assoc]
  have f3 : A' * P * (A' * P) = P * P := by
    calc A' * P * (A' * P) = A' * (P * A') * P := by simp only [mul_assoc]
      _ = A' * (A * P) * P := by rw [hAP]
      _ = (A' * A) * P * P := by simp only [mul_assoc]
      _ = P * P := by rw [hA'A, one_mul]
  have f4 : A' * (A' * P) = A' * A' * P := by rw [mul_assoc]
  have f5 : A' * P * A' = P := by rw [mul_assoc, ← hAP, ← mul_assoc, hA'A, one_mul]
  rw [e1, e2, e3, e4, exp4, exp4, f1, f2, f3, f4, f5]
  module

/-- **The law of the step with the dwell flip, in any ring.** `F` is half the mass flip, `M` the
move, `G` the generator of the dwell flip, `c` and `s` the cosine and sine of the dwell angle. If
`G` turns `F` and `M` into their inverses and the walk without dwell has `F·M·F + its inverse = 2e`,
then the two steps `T = (F·(c − sG)·F·M)·(F·(c + sG)·F·M)` and their inverse `T'` satisfy
`T + T' = 2·(1 − 2c²·(1 − e²))`. -/
theorem dwell_law (F F' M M' G : R) (c s e : ℝ)
    (hF : F * F' = 1) (hF' : F' * F = 1) (hM : M * M' = 1) (hM' : M' * M = 1)
    (hG : G * G = -1) (hGF : G * F = F' * G) (hGM : G * M = M' * G)
    (hcs : c ^ 2 + s ^ 2 = 1)
    (hA : F * M * F + F' * M' * F' = (2 * e) • (1 : R)) :
    (F * (c • (1 : R) - s • G) * F * M) * (F * (c • (1 : R) + s • G) * F * M)
      + (M' * F' * (c • (1 : R) - s • G) * F') * (M' * F' * (c • (1 : R) + s • G) * F')
      = (2 * (1 - 2 * c ^ 2 * (1 - e ^ 2))) • (1 : R) := by
  set A := F * M * F with hAdef
  set A' := F' * M' * F' with hA'def
  set P := s • G with hP
  have hAA' : A * A' = 1 := by
    calc A * A' = F * M * (F * F') * M' * F' := by simp only [hAdef, hA'def, mul_assoc]
      _ = F * (M * M') * F' := by rw [hF, mul_one]; simp only [mul_assoc]
      _ = 1 := by rw [hM, mul_one, hF]
  have hA'A : A' * A = 1 := by
    calc A' * A = F' * M' * (F' * F) * M * F := by simp only [hAdef, hA'def, mul_assoc]
      _ = F' * (M' * M) * F := by rw [hF', mul_one]; simp only [mul_assoc]
      _ = 1 := by rw [hM', mul_one, hF']
  have hGA : G * A = A' * G := by
    calc G * A = (G * F) * M * F := by simp only [hAdef, mul_assoc]
      _ = F' * (G * M) * F := by rw [hGF]; simp only [mul_assoc]
      _ = F' * M' * (G * F) := by rw [hGM]; simp only [mul_assoc]
      _ = A' * G := by rw [hGF]; simp only [hA'def, mul_assoc]
  have hPA : P * A = A' * P := by rw [hP, smul_mul_assoc, hGA, mul_smul_comm]
  have hPP : P * P = -(s ^ 2) • (1 : R) := by
    rw [hP, smul_mul_assoc, mul_smul_comm, hG, smul_smul]
    module
  -- the two steps and their inverse, turned by half a mass flip
  have t1 : (F * (c • (1 : R) - P) * F * M) * (F * (c • (1 : R) + P) * F * M)
      = F * ((c • (1 : R) - P) * A * ((c • (1 : R) + P) * A)) * F' := by
    have : F * M = A * F' := by
      rw [hAdef, mul_assoc (F * M), hF, mul_one]
    calc (F * (c • (1 : R) - P) * F * M) * (F * (c • (1 : R) + P) * F * M)
        = F * (c • (1 : R) - P) * A * (c • (1 : R) + P) * (F * M) := by simp only [hAdef, mul_assoc]
      _ = F * (c • (1 : R) - P) * A * (c • (1 : R) + P) * (A * F') := by rw [this]
      _ = F * ((c • (1 : R) - P) * A * ((c • (1 : R) + P) * A)) * F' := by simp only [mul_assoc]
  have t2 : (M' * F' * (c • (1 : R) - P) * F') * (M' * F' * (c • (1 : R) + P) * F')
      = F * (A' * (c • (1 : R) - P) * (A' * (c • (1 : R) + P))) * F' := by
    have : M' * F' = F * A' := by
      rw [hA'def, ← mul_assoc, ← mul_assoc, hF, one_mul]
    calc (M' * F' * (c • (1 : R) - P) * F') * (M' * F' * (c • (1 : R) + P) * F')
        = (M' * F') * (c • (1 : R) - P) * A' * (c • (1 : R) + P) * F' := by simp only [hA'def, mul_assoc]
      _ = (F * A') * (c • (1 : R) - P) * A' * (c • (1 : R) + P) * F' := by rw [this]
      _ = F * (A' * (c • (1 : R) - P) * (A' * (c • (1 : R) + P))) * F' := by simp only [mul_assoc]
  have hsq : A * A + A' * A' = (4 * e ^ 2 - 2) • (1 : R) := by
    have h2 : (A + A') * (A + A') = (2 * e) • (1 : R) * (2 * e) • (1 : R) := by rw [hA]
    rw [add_mul, mul_add, mul_add, hAA', hA'A, smul_mul_smul_comm, mul_one] at h2
    have : A * A + A' * A' = (2 * e * (2 * e)) • (1 : R) - (2 : ℝ) • (1 : R) := by
      rw [← h2]; module
    rw [this]; module
  rw [t1, t2, ← add_mul, ← mul_add, core c A A' P hAA' hA'A hPA, hsq, hPP]
  have : (c * c) • (4 * e ^ 2 - 2) • (1 : R) - (2 : ℝ) • -(s ^ 2) • (1 : R)
      = (2 * (1 - 2 * c ^ 2 * (1 - e ^ 2))) • (1 : R) := by
    have hs : s ^ 2 = 1 - c ^ 2 := by linarith
    rw [hs]; module
  rw [this, mul_smul_comm, mul_one, smul_mul_assoc, hF]

/-- Half flips on both sides of a move: for a generator `r` of the mass flip (`r² = −1`) that turns
the move into its inverse, `(c + s·r)·M·(c + s·r) + (c − s·r)·M⁻¹·(c − s·r) = (c² − s²)·(M + M⁻¹)`. -/
lemma sandwich (r M M' : R) (c s : ℝ) (hr : r * r = -1) (hrM : r * M = M' * r) (hrM' : r * M' = M * r) :
    (c • (1 : R) + s • r) * M * (c • (1 : R) + s • r) + (c • (1 : R) - s • r) * M' * (c • (1 : R) - s • r)
      = (c ^ 2 - s ^ 2) • (M + M') := by
  have g1 : M' * r * r = -M' := by rw [mul_assoc, hr, mul_neg, mul_one]
  have g2 : M * r * r = -M := by rw [mul_assoc, hr, mul_neg, mul_one]
  have e1 : (c • (1 : R) + s • r) * M * (c • (1 : R) + s • r)
      = (c * c) • M + (c * s) • (M * r) + (s * c) • (M' * r) + (s * s) • (M' * r * r) := by
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul, hrM, smul_add]
    module
  have e2 : (c • (1 : R) - s • r) * M' * (c • (1 : R) - s • r)
      = (c * c) • M' - (c * s) • (M' * r) - (s * c) • (M * r) + (s * s) • (M * r * r) := by
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul, hrM', smul_sub]
    module
  rw [e1, e2, g1, g2]
  module

/-- A flip and the flip back. -/
lemma flip_unit (r : R) (c s : ℝ) (hr : r * r = -1) (h : c ^ 2 + s ^ 2 = 1) :
    (c • (1 : R) + s • r) * (c • (1 : R) - s • r) = 1 ∧ (c • (1 : R) - s • r) * (c • (1 : R) + s • r) = 1 := by
  have e : (c * c + s * s) • (1 : R) = 1 := by
    rw [show c * c + s * s = 1 by nlinarith, one_smul]
  have k1 : (c • (1 : R) + s • r) * (c • (1 : R) - s • r) = (c * c + s * s) • (1 : R) := by
    simp only [add_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hr]
    module
  have k2 : (c • (1 : R) - s • r) * (c • (1 : R) + s • r) = (c * c + s * s) • (1 : R) := by
    simp only [sub_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hr]
    module
  exact ⟨k1.trans e, k2.trans e⟩

/-- A generator that anticommutes with `r` turns the flip about `r` into the flip back. -/
lemma flip_turned (G r : R) (c s : ℝ) (h : G * r = -(r * G)) :
    G * (c • (1 : R) + s • r) = (c • (1 : R) - s • r) * G := by
  simp only [mul_add, sub_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, h]
  module

/-- **The three flips are one flip.** With `r` and `G` the generators of the mass flip and of the
dwell flip (`r² = G² = −1`, `G·r = −r·G`), half the mass flip, the dwell flip and half the mass flip
make `C·(c² − s²) + C·2cs·r + S·G`, where `c`, `s` are cosine and sine of half the mass angle and
`C`, `S` those of the dwell angle. -/
lemma three_as_one (r G : R) (c s C S : ℝ) (hr : r * r = -1) (hGr : G * r = -(r * G))
    (hcs : c ^ 2 + s ^ 2 = 1) :
    (c • (1 : R) + s • r) * (C • (1 : R) + S • G) * (c • (1 : R) + s • r)
      = (C * (c ^ 2 - s ^ 2)) • (1 : R) + (C * (2 * c * s)) • r + S • G := by
  have e1 : (c • (1 : R) + s • r) * (c • (1 : R) + s • r) = (c ^ 2 - s ^ 2) • (1 : R) + (2 * c * s) • r := by
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hr]
    module
  have e2 : G * (c • (1 : R) + s • r) = (c • (1 : R) - s • r) * G := flip_turned G r c s hGr
  have e3 := (flip_unit r c s hr hcs).1
  calc (c • (1 : R) + s • r) * (C • (1 : R) + S • G) * (c • (1 : R) + s • r)
      = C • ((c • (1 : R) + s • r) * (c • (1 : R) + s • r))
        + S • ((c • (1 : R) + s • r) * (G * (c • (1 : R) + s • r))) := by
        simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, mul_one, one_mul, mul_assoc]
        module
    _ = C • ((c ^ 2 - s ^ 2) • (1 : R) + (2 * c * s) • r) + S • (((c • (1 : R) + s • r) * (c • (1 : R) - s • r)) * G) := by
        rw [e1, e2, ← mul_assoc]
    _ = (C * (c ^ 2 - s ^ 2)) • (1 : R) + (C * (2 * c * s)) • r + S • G := by
        rw [e3, one_mul]; module

end Abstract

/-! ## Three dimensions: the maps of the amplitudes of a plane wave -/

open TopDown.Dynamics.Body.DiracWalk

/-- The amplitudes of the two handednesses of a plane wave. -/
abbrev Amp := ℍ[ℝ] × ℍ[ℝ]

/-- The move at a given momentum: `w` on the first handedness, its conjugate on the second. -/
def mvE (w : ℍ[ℝ]) : Module.End ℝ Amp :=
  (LinearMap.mulLeft ℝ w).prodMap (LinearMap.mulLeft ℝ (star w))

/-- The generator of the mass flip: `(P, M) ↦ (−M, P)`. -/
def rotE : Module.End ℝ Amp :=
  (-(LinearMap.snd ℝ ℍ[ℝ] ℍ[ℝ])).prod (LinearMap.fst ℝ ℍ[ℝ] ℍ[ℝ])

/-- The mass flip by the angle `a`: `(P, M) ↦ (cos a·P − sin a·M, sin a·P + cos a·M)`. -/
def flE (a : ℝ) : Module.End ℝ Amp := Real.cos a • (1 : Module.End ℝ Amp) + Real.sin a • rotE

/-- The generator of the dwell flip: `(P, M) ↦ (M·i, P·i)`. -/
def GE : Module.End ℝ Amp :=
  ((LinearMap.mulRight ℝ Iq).comp (LinearMap.snd ℝ ℍ[ℝ] ℍ[ℝ])).prod
    ((LinearMap.mulRight ℝ Iq).comp (LinearMap.fst ℝ ℍ[ℝ] ℍ[ℝ]))

/-- The dwell flip by the angle `θ`: `(P, M) ↦ (cos θ·P + sin θ·M·i, cos θ·M + sin θ·P·i)`. -/
def dwE (θ : ℝ) : Module.End ℝ Amp := Real.cos θ • (1 : Module.End ℝ Amp) + Real.sin θ • GE

/-- **One step**: the move, half the mass flip, the dwell flip, half the mass flip. -/
def stepE (μ θ : ℝ) (w : ℍ[ℝ]) : Module.End ℝ Amp := flE (μ / 2) * dwE θ * flE (μ / 2) * mvE w

/-- The step undone. -/
def stepEInv (μ θ : ℝ) (w : ℍ[ℝ]) : Module.End ℝ Amp :=
  mvE (star w) * flE (-(μ / 2)) * dwE (-θ) * flE (-(μ / 2))

/-- Two steps: the dwell flip by `+θ` at the first and by `−θ` at the second. -/
def twoE (μ θ : ℝ) (w : ℍ[ℝ]) : Module.End ℝ Amp := stepE μ (-θ) w * stepE μ θ w

/-- The two steps undone. -/
def twoEInv (μ θ : ℝ) (w : ℍ[ℝ]) : Module.End ℝ Amp := stepEInv μ θ w * stepEInv μ (-θ) w

lemma end_ext {f g : Module.End ℝ Amp} (h : ∀ a b : ℍ[ℝ], f (a, b) = g (a, b)) : f = g :=
  LinearMap.ext fun x => h x.1 x.2

lemma Iq_sq (a : ℍ[ℝ]) : a * Iq * Iq = -a := by ext <;> simp [Iq]

lemma rotE_sq : rotE * rotE = -1 := by
  apply end_ext; intro a b
  simp [rotE]

lemma GE_sq : GE * GE = -1 := by
  apply end_ext; intro a b
  simp [GE, Iq_sq]

lemma GE_rotE : GE * rotE = -(rotE * GE) := by
  apply end_ext; intro a b
  simp [GE, rotE]

lemma GE_mvE (w : ℍ[ℝ]) : GE * mvE w = mvE (star w) * GE := by
  apply end_ext; intro a b
  simp [GE, mvE, mul_assoc]

lemma rotE_mvE (w : ℍ[ℝ]) : rotE * mvE w = mvE (star w) * rotE := by
  apply end_ext; intro a b
  simp [rotE, mvE]

lemma mvE_mul {w : ℍ[ℝ]} (h : normSq w = 1) : mvE w * mvE (star w) = 1 := by
  apply end_ext; intro a b
  simp [mvE, ← mul_assoc, unit_mul_star h, unit_star_mul h]

lemma mvE_mul' {w : ℍ[ℝ]} (h : normSq w = 1) : mvE (star w) * mvE w = 1 := by
  apply end_ext; intro a b
  simp [mvE, ← mul_assoc, unit_mul_star h, unit_star_mul h]

lemma mvE_add (w : ℍ[ℝ]) : mvE w + mvE (star w) = (2 * w.re) • (1 : Module.End ℝ Amp) := by
  have hs : w + star w = (2 * w.re : ℝ) • (1 : ℍ[ℝ]) := by rw [self_add_star', coe_eq_smul_one]
  have hs' : star w + w = (2 * w.re : ℝ) • (1 : ℍ[ℝ]) := by rw [add_comm]; exact hs
  apply end_ext; intro a b
  simp only [mvE, LinearMap.add_apply, LinearMap.prodMap_apply, LinearMap.mulLeft_apply, star_star,
    LinearMap.smul_apply, Module.End.one_apply, Prod.mk_add_mk, Prod.smul_mk, ← add_mul, hs, hs',
    smul_mul_assoc, one_mul]

lemma flE_neg (a : ℝ) : flE (-a) = Real.cos a • (1 : Module.End ℝ Amp) - Real.sin a • rotE := by
  rw [flE, Real.cos_neg, Real.sin_neg]; module

lemma dwE_neg (θ : ℝ) : dwE (-θ) = Real.cos θ • (1 : Module.End ℝ Amp) - Real.sin θ • GE := by
  rw [dwE, Real.cos_neg, Real.sin_neg]; module

lemma cs (a : ℝ) : Real.cos a ^ 2 + Real.sin a ^ 2 = 1 := by rw [add_comm]; exact Real.sin_sq_add_cos_sq a

/-- **One step can be undone.** -/
theorem stepE_inv (μ θ : ℝ) {w : ℍ[ℝ]} (h : normSq w = 1) : stepE μ θ w * stepEInv μ θ w = 1 := by
  unfold stepE stepEInv
  have f := (flip_unit rotE (Real.cos (μ / 2)) (Real.sin (μ / 2)) rotE_sq (cs _)).1
  have d := (flip_unit GE (Real.cos θ) (Real.sin θ) GE_sq (cs _)).1
  rw [flE_neg, dwE_neg]
  unfold flE dwE
  calc _ = (Real.cos (μ / 2) • (1 : Module.End ℝ Amp) + Real.sin (μ / 2) • rotE) *
        ((Real.cos θ • (1 : Module.End ℝ Amp) + Real.sin θ • GE) *
          ((Real.cos (μ / 2) • (1 : Module.End ℝ Amp) + Real.sin (μ / 2) • rotE) * (mvE w * mvE (star w)) *
            (Real.cos (μ / 2) • (1 : Module.End ℝ Amp) - Real.sin (μ / 2) • rotE)) *
          (Real.cos θ • (1 : Module.End ℝ Amp) - Real.sin θ • GE)) *
        (Real.cos (μ / 2) • (1 : Module.End ℝ Amp) - Real.sin (μ / 2) • rotE) := by simp only [mul_assoc]
    _ = 1 := by rw [mvE_mul h, mul_one, f, mul_one, d, mul_one, f]

lemma cos_half (μ : ℝ) : Real.cos (μ / 2) ^ 2 - Real.sin (μ / 2) ^ 2 = Real.cos μ := by
  have h1 := Real.cos_two_mul (μ / 2)
  rw [show 2 * (μ / 2) = μ by ring] at h1
  have h2 := Real.sin_sq_add_cos_sq (μ / 2)
  linarith

/-- The walk without dwell, with half the mass flip on either side of the move: its phase `E₀` has
`cos E₀ = cos μ·r`. -/
lemma half_move_half (μ : ℝ) (w : ℍ[ℝ]) :
    (Real.cos (μ / 2) • (1 : Module.End ℝ Amp) + Real.sin (μ / 2) • rotE) * mvE w *
        (Real.cos (μ / 2) • (1 : Module.End ℝ Amp) + Real.sin (μ / 2) • rotE) +
      (Real.cos (μ / 2) • (1 : Module.End ℝ Amp) - Real.sin (μ / 2) • rotE) * mvE (star w) *
        (Real.cos (μ / 2) • (1 : Module.End ℝ Amp) - Real.sin (μ / 2) • rotE)
      = (2 * (Real.cos μ * w.re)) • (1 : Module.End ℝ Amp) := by
  have hrM' : rotE * mvE (star w) = mvE w * rotE := by
    have := rotE_mvE (star w); rwa [star_star] at this
  rw [sandwich rotE (mvE w) (mvE (star w)) _ _ rotE_sq (rotE_mvE w) hrM', cos_half, mvE_add, smul_smul]
  congr 1; ring

/-- **The law of the step in three dimensions.** With the mass flip `μ`, the dwell flip `+θ` and
`−θ` in turn, two steps `T` at momentum `p` satisfy `T + T⁻¹ = 2·(1 − 2·cos² θ·(1 − cos² μ·r²))`,
with `r = cos p₀ cos p₁ cos p₂ + sin p₀ sin p₁ sin p₂`. So with `E` the phase turned per step,
`sin² E = cos² θ·(1 − cos² μ·r²)`: the sine of the phase of the walk without dwell, times `cos θ`. -/
theorem dwell3_dispersion (μ θ : ℝ) (p : Fin 3 → ℝ) :
    twoE μ θ (weyl p) + twoEInv μ θ (weyl p) =
      (2 * (1 - 2 * Real.cos θ ^ 2 * (1 - (Real.cos μ * (weyl p).re) ^ 2))) • (1 : Module.End ℝ Amp) := by
  have hw := weyl_normSq p
  have hF := flip_unit rotE (Real.cos (μ / 2)) (Real.sin (μ / 2)) rotE_sq (cs _)
  have key := dwell_law (Real.cos (μ / 2) • (1 : Module.End ℝ Amp) + Real.sin (μ / 2) • rotE)
    (Real.cos (μ / 2) • (1 : Module.End ℝ Amp) - Real.sin (μ / 2) • rotE) (mvE (weyl p)) (mvE (star (weyl p)))
    GE (Real.cos θ) (Real.sin θ) (Real.cos μ * (weyl p).re)
    hF.1 hF.2 (mvE_mul hw) (mvE_mul' hw) GE_sq (flip_turned GE rotE _ _ GE_rotE) (GE_mvE (weyl p)) (cs θ)
    (half_move_half μ (weyl p))
  unfold twoE twoEInv stepE stepEInv
  rw [neg_neg, flE_neg, dwE_neg]
  unfold flE dwE
  convert key

/-- **One step is the move and one flip.** Half the mass flip, the dwell flip and half the mass flip
are one flip of the two handednesses: `cos θ·cos μ + cos θ·sin μ·(mass generator) + sin θ·(dwell
generator)`. Its angle `Ω` has `cos Ω = cos θ·cos μ`, and its axis is tipped out of the axis of the
mass flip towards that of the dwell flip, to one side for `+θ` and to the other for `−θ`. -/
theorem step_one_flip (μ θ : ℝ) (w : ℍ[ℝ]) :
    stepE μ θ w = ((Real.cos θ * Real.cos μ) • (1 : Module.End ℝ Amp)
      + (Real.cos θ * Real.sin μ) • rotE + Real.sin θ • GE) * mvE w := by
  have h := three_as_one rotE GE (Real.cos (μ / 2)) (Real.sin (μ / 2)) (Real.cos θ) (Real.sin θ)
    rotE_sq GE_rotE (cs _)
  have hs : 2 * Real.cos (μ / 2) * Real.sin (μ / 2) = Real.sin μ := by
    have := Real.sin_two_mul (μ / 2)
    rw [show 2 * (μ / 2) = μ by ring] at this
    linarith
  rw [cos_half, hs] at h
  unfold stepE flE dwE
  rw [h]

/-- **Along a lattice axis**: `sin² E = cos² θ·(1 − cos² μ·cos² κ)`, the law in one dimension. -/
theorem dwell3_axis (μ θ κ : ℝ) :
    twoE μ θ (weyl ![κ, 0, 0]) + twoEInv μ θ (weyl ![κ, 0, 0]) =
      (2 * (1 - 2 * Real.cos θ ^ 2 * (1 - (Real.cos μ * Real.cos κ) ^ 2))) • (1 : Module.End ℝ Amp) := by
  have hr : (weyl ![κ, 0, 0]).re = Real.cos κ := by rw [weyl_re]; simp
  rw [dwell3_dispersion, hr]

/-- **At rest**: `sin E = cos θ·sin μ`. -/
theorem dwell3_rest (μ θ : ℝ) :
    twoE μ θ (weyl ![0, 0, 0]) + twoEInv μ θ (weyl ![0, 0, 0]) =
      (2 * (1 - 2 * (Real.cos θ * Real.sin μ) ^ 2)) • (1 : Module.End ℝ Amp) := by
  have hr : (weyl ![0, 0, 0]).re = 1 := by rw [weyl_re]; simp
  rw [dwell3_dispersion, hr]
  congr 1
  have h := Real.sin_sq_add_cos_sq μ
  nlinarith

/-- **Light**: without mass, `sin² E = cos² θ·(1 − r²)`, as for the walk with two angles. -/
theorem dwell3_light (θ : ℝ) (p : Fin 3 → ℝ) :
    twoE 0 θ (weyl p) + twoEInv 0 θ (weyl p) =
      (2 * (1 - 2 * Real.cos θ ^ 2 * (1 - (weyl p).re ^ 2))) • (1 : Module.End ℝ Amp) := by
  rw [dwell3_dispersion]
  simp

/-- **Without dwell** the two steps have the law of the walk with one angle: `cos E = cos μ·r`. -/
theorem dwell3_flat (μ : ℝ) (p : Fin 3 → ℝ) :
    twoE μ 0 (weyl p) + twoEInv μ 0 (weyl p) =
      (2 * (2 * (Real.cos μ * (weyl p).re) ^ 2 - 1)) • (1 : Module.End ℝ Amp) := by
  rw [dwell3_dispersion]
  congr 1
  simp
  ring

/-! ## The step on the lattice, in any field -/

open TopDown.Statics.Green.GreenFunction

/-- The mass flip at every site, by an angle that may differ from site to site. -/
def siteFlip (a : Z3 → ℝ) (Ψ : (Z3 → ℍ[ℝ]) × (Z3 → ℍ[ℝ])) : (Z3 → ℍ[ℝ]) × (Z3 → ℍ[ℝ]) :=
  (fun n => Real.cos (a n) • Ψ.1 n - Real.sin (a n) • Ψ.2 n,
   fun n => Real.sin (a n) • Ψ.1 n + Real.cos (a n) • Ψ.2 n)

/-- The dwell flip at every site: the two handednesses are turned into each other with the imaginary
unit. -/
def siteDwell (θ : Z3 → ℝ) (Ψ : (Z3 → ℍ[ℝ]) × (Z3 → ℍ[ℝ])) : (Z3 → ℍ[ℝ]) × (Z3 → ℍ[ℝ]) :=
  (fun n => Real.cos (θ n) • Ψ.1 n + Real.sin (θ n) • (Ψ.2 n * Iq),
   fun n => Real.cos (θ n) • Ψ.2 n + Real.sin (θ n) • (Ψ.1 n * Iq))

/-- **One step on the lattice**: the move, half the mass flip, the dwell flip, half the mass flip.
The mass flip `μ n` and the dwell flip `θ n` may differ from site to site. -/
def dwellStep (μ θ : Z3 → ℝ) (Ψ : (Z3 → ℍ[ℝ]) × (Z3 → ℍ[ℝ])) : (Z3 → ℍ[ℝ]) × (Z3 → ℍ[ℝ]) :=
  siteFlip (fun n => μ n / 2) (siteDwell θ (latticeStep (fun n => μ n / 2) Ψ))

lemma cexp_Iq (t : ℝ) : cexp t * Iq = Iq * cexp t := by ext <;> simp [cexp, Iq]

lemma pw_Iq (p : Fin 3 → ℝ) (χ : ℍ[ℝ]) (n : Z3) : pw p χ n * Iq = pw p (χ * Iq) n := by
  unfold pw; rw [mul_assoc, cexp_Iq, ← mul_assoc]

lemma pw_lin (p : Fin 3 → ℝ) (c s : ℝ) (χ₁ χ₂ : ℍ[ℝ]) (n : Z3) :
    c • pw p χ₁ n + s • pw p χ₂ n = pw p (c • χ₁ + s • χ₂) n := by
  unfold pw; rw [add_mul, smul_mul_assoc, smul_mul_assoc]

lemma pw_lin' (p : Fin 3 → ℝ) (c s : ℝ) (χ₁ χ₂ : ℍ[ℝ]) (n : Z3) :
    c • pw p χ₁ n - s • pw p χ₂ n = pw p (c • χ₁ - s • χ₂) n := by
  unfold pw; rw [sub_mul, smul_mul_assoc, smul_mul_assoc]

/-- **On plane waves the step on the lattice is the map `stepE`.** With the same angles at every
site, the plane wave of momentum `p` with amplitudes `χ` goes to the plane wave with amplitudes
`stepE μ θ (weyl p) χ`. So `dwell3_dispersion` is the law of this walk. -/
theorem dwellStep_pw (μ θ : ℝ) (p : Fin 3 → ℝ) (χ : Amp) :
    dwellStep (fun _ => μ) (fun _ => θ) (pw p χ.1, pw p χ.2) =
      (pw p (stepE μ θ (weyl p) χ).1, pw p (stepE μ θ (weyl p) χ).2) := by
  obtain ⟨χ₁, χ₂⟩ := χ
  unfold dwellStep
  rw [latticeStep_pw]
  have e : stepE μ θ (weyl p) (χ₁, χ₂) =
      (flE (μ / 2)) ((dwE θ) ((flE (μ / 2)) ((mvE (weyl p)) (χ₁, χ₂)))) := rfl
  rw [e]
  refine Prod.ext ?_ ?_
  · funext n
    simp only [siteFlip, siteDwell, pw_Iq, pw_lin, pw_lin']
    congr 1
    simp [flE, dwE, GE, rotE, mvE, add_mul]
    module
  · funext n
    simp only [siteFlip, siteDwell, pw_Iq, pw_lin, pw_lin']
    congr 1
    simp [flE, dwE, GE, rotE, mvE, add_mul]
    module

/-- **One step uses the eight neighbours only**, whatever the angles. -/
theorem dwellStep_local (μ θ : Z3 → ℝ) {Ψ Φ : (Z3 → ℍ[ℝ]) × (Z3 → ℍ[ℝ])} {n : Z3}
    (h1 : ∀ e ∈ steps, Ψ.1 (n + e) = Φ.1 (n + e)) (h2 : ∀ e ∈ steps, Ψ.2 (n + e) = Φ.2 (n + e)) :
    (dwellStep μ θ Ψ).1 n = (dwellStep μ θ Φ).1 n ∧ (dwellStep μ θ Ψ).2 n = (dwellStep μ θ Φ).2 n := by
  obtain ⟨l1, l2⟩ := latticeStep_local (fun n => μ n / 2) h1 h2
  unfold dwellStep siteFlip siteDwell
  simp only
  rw [l1, l2]
  exact ⟨rfl, rfl⟩

lemma dwell_sq (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) (A B : ℍ[ℝ]) :
    normSq (c • A + s • (B * Iq)) + normSq (c • B + s • (A * Iq)) = normSq A + normSq B := by
  simp only [normSq_def']
  simp [Iq]
  linear_combination (A.re ^ 2 + A.imI ^ 2 + A.imJ ^ 2 + A.imK ^ 2 + B.re ^ 2 + B.imI ^ 2 + B.imJ ^ 2 + B.imK ^ 2) * h

/-- **One step keeps the sum of squares, in any field**: both angles may differ from site to site.
Stated for amplitudes that vanish outside finitely many sites. -/
theorem dwellStep_norm (μ θ : Z3 → ℝ) {Ψ : (Z3 → ℍ[ℝ]) × (Z3 → ℍ[ℝ])} (h1 : Fin0 Ψ.1) (h2 : Fin0 Ψ.2) :
    ∑' n, (normSq ((dwellStep μ θ Ψ).1 n) + normSq ((dwellStep μ θ Ψ).2 n)) =
      ∑' n, normSq (Ψ.1 n) + ∑' n, normSq (Ψ.2 n) := by
  have hrot : ∀ n, normSq ((dwellStep μ θ Ψ).1 n) + normSq ((dwellStep μ θ Ψ).2 n) =
      normSq ((latticeStep (fun n => μ n / 2) Ψ).1 n) + normSq ((latticeStep (fun n => μ n / 2) Ψ).2 n) := by
    intro n
    unfold dwellStep siteFlip
    simp only
    rw [rot_sq _ _ (cs (μ n / 2))]
    exact dwell_sq _ _ (cs (θ n)) _ _
  rw [tsum_congr hrot, latticeStep_norm _ h1 h2]

/-! ## The momentum of a step of three flips -/

section Mom

open TopDown.Dynamics.Coupling.WalkMomentum Finset

variable {A V : Type*} [CommRing A] [Algebra ℝ A] [AddCommGroup V] [Module A V]

/-- The setting of `WalkMomentum.lean` with another generator of the flip. -/
def withK (S : Setting A V) (K : V →ₗ[A] V) (hanti : ∀ ψ φ, S.B ψ (K φ) = -S.B (K ψ) φ)
    (hKK : ∀ ψ, K (K ψ) = -ψ) (hJK : ∀ ψ, S.J (K ψ) = K (S.J ψ)) (hdK : ∀ ψ, S.dV (K ψ) = K (S.dV ψ)) :
    Setting A V :=
  { S with K := K, K_anti := hanti, K_K := hKK, J_K := hJK, dV_K := hdK }

/-- **The momentum of the joined system for a step of a move and three flips.** `S` is the setting
with the generator of the mass flip, `S₂` the same setting with the generator of the dwell flip.
Every body moves, is flipped by half the mass angle (cosine `c₁`, sine `s₁`), by the dwell angle
(`c₂`, `s₂`) about the second generator, and by half the mass angle again. Both angles are functions
of the arriving field `avg U₁`, with slopes `a₁` and `a₂` (`hchain₁`, `hchain₂`). If the body writes
minus the slope of each angle times the overlap for that flip, taken just before that flip, then the
momenta of the bodies after the step plus the field's momentum counted through the mean equal the
same sum one step before. -/
theorem three_flip_momentum (S : Setting A V) (K₂ : V →ₗ[A] V)
    (hanti : ∀ ψ φ, S.B ψ (K₂ φ) = -S.B (K₂ ψ) φ) (hKK : ∀ ψ, K₂ (K₂ ψ) = -ψ)
    (hJK : ∀ ψ, S.J (K₂ ψ) = K₂ (S.J ψ)) (hdK : ∀ ψ, S.dV (K₂ ψ) = K₂ (S.dV ψ))
    {ι : Type*} (bodies : Finset ι) (ψ ψ' : ι → V)
    (c₁ s₁ c₂ s₂ a₁ a₂ : ι → A) (U₀ U₁ U₂ : A) (g : ℝ) (hg : g ≠ 0)
    (hunit₁ : ∀ i ∈ bodies, c₁ i * c₁ i + s₁ i * s₁ i = 1)
    (hunit₂ : ∀ i ∈ bodies, c₂ i * c₂ i + s₂ i * s₂ i = 1)
    (hchain₁ : ∀ i ∈ bodies, c₁ i * S.dA (s₁ i) - s₁ i * S.dA (c₁ i) = a₁ i * S.dA (S.avg U₁))
    (hchain₂ : ∀ i ∈ bodies, c₂ i * S.dA (s₂ i) - s₂ i * S.dA (c₂ i) = a₂ i * S.dA (S.avg U₁))
    (hwalk : ∀ i ∈ bodies, ψ' i = flip S (c₁ i) (s₁ i)
      (flip (withK S K₂ hanti hKK hJK hdK) (c₂ i) (s₂ i) (flip S (c₁ i) (s₁ i) (S.move (ψ i)))))
    (hfield : U₂ + U₀ = S.avg U₁ + S.avg U₁ + (2 * g) • ∑ i ∈ bodies,
      -(a₁ i * ov S (S.move (ψ i))
        + a₂ i * ov (withK S K₂ hanti hKK hJK hdK) (flip S (c₁ i) (s₁ i) (S.move (ψ i)))
        + a₁ i * ov S (flip (withK S K₂ hanti hKK hJK hdK) (c₂ i) (s₂ i)
            (flip S (c₁ i) (s₁ i) (S.move (ψ i)))))) :
    ∑ i ∈ bodies, mom S (ψ' i) + Pfa S g U₁ U₂ = ∑ i ∈ bodies, mom S (ψ i) + Pfa S g U₀ U₁ := by
  set S₂ := withK S K₂ hanti hKK hJK hdK with hS₂
  have hmom : ∀ φ, mom S₂ φ = mom S φ := fun _ => rfl
  have hb : ∀ i ∈ bodies, mom S (ψ' i) = mom S (ψ i)
      - S.I ((a₁ i * ov S (S.move (ψ i))
        + a₂ i * ov S₂ (flip S (c₁ i) (s₁ i) (S.move (ψ i)))
        + a₁ i * ov S (flip S₂ (c₂ i) (s₂ i) (flip S (c₁ i) (s₁ i) (S.move (ψ i))))) * S.dA (S.avg U₁)) := by
    intro i hi
    have f2 := flip_mom S₂ (c₂ i) (s₂ i) (hunit₂ i hi) (flip S (c₁ i) (s₁ i) (S.move (ψ i)))
    rw [hmom, hmom] at f2
    have e2 : S₂.I = S.I := rfl
    have e3 : S₂.dA = S.dA := rfl
    rw [e2, e3] at f2
    rw [hwalk i hi, flip_mom S _ _ (hunit₁ i hi), f2, flip_mom S _ _ (hunit₁ i hi), hchain₁ i hi,
      hchain₂ i hi, move_mom, sub_sub, sub_sub, ← map_add, ← map_add]
    congr 2
    ring
  have hf := field_mom_arriving S g hg hfield
  have e : S.I ((∑ i ∈ bodies, -(a₁ i * ov S (S.move (ψ i))
        + a₂ i * ov S₂ (flip S (c₁ i) (s₁ i) (S.move (ψ i)))
        + a₁ i * ov S (flip S₂ (c₂ i) (s₂ i) (flip S (c₁ i) (s₁ i) (S.move (ψ i)))))) * S.dA (S.avg U₁))
      = -∑ i ∈ bodies, S.I ((a₁ i * ov S (S.move (ψ i))
        + a₂ i * ov S₂ (flip S (c₁ i) (s₁ i) (S.move (ψ i)))
        + a₁ i * ov S (flip S₂ (c₂ i) (s₂ i) (flip S (c₁ i) (s₁ i) (S.move (ψ i))))) * S.dA (S.avg U₁)) := by
    rw [sum_mul, map_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← map_neg]
    congr 1
    ring
  rw [sum_congr rfl hb, sum_sub_distrib]
  rw [e] at hf
  linarith

end Mom

end

end TopDown.Dynamics.Body.DwellFlip
