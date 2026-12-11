import Mathlib
import TopDown.Einstein.ClosedFormCount
import TopDown.Einstein.TwoBodiesRepair
import TopDown.Statics.Curvature.SmoothSlopes

/-!
# The two plain hypotheses of the closed-form count (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** EIN-069
**Shows:**
- `restrict_agree`: for every family `Dx` of `ℚ`-derivations, the same maps read as `ℤ`-derivations agree with them on every element. So `hD'` can always be met.
- `two_bodies_repair_closed`: `TwoBodiesRepair.two_bodies_repair` with `D'` and `hD'` removed (the `ℤ` reading of `Dx` put in).
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Einstein.SmoothLogSlope

open TopDown.Einstein.ClosedFormCount TopDown.Statics.Curvature.SmoothSlopes

open scoped ContDiff

noncomputable section

/-! ## The two readings of the slopes agree, in the parent's setting -/

section Parent

variable {A : Type*} [Field A] [CharZero A]

/-- **Two readings agree**: a `ℚ`-derivation read as a `ℤ`-derivation is the same map. -/
theorem restrict_agree (Dx : Fin 3 → Derivation ℚ A A) :
    ∃ D' : Fin 3 → Derivation ℤ A A, ∀ k f, D' k f = Dx k f :=
  ⟨fun k => (Dx k).restrictScalars ℤ, fun _ _ => rfl⟩

variable (Dx Da Db : Fin 3 → Derivation ℚ A A)

set_option maxHeartbeats 4000000 in
/-- **`two_bodies_repair` without the agreement premise**: the `ℤ` reading of `Dx` put in. -/
theorem two_bodies_repair_closed (ξ η : Fin 3 → A) (w1 w2 ℓ p q e A1 A2 B1 B2 : A)
    (hξ : ∀ i j, Dx i (ξ j) = if i = j then 1 else 0)
    (hη : ∀ i j, Dx i (η j) = if i = j then 1 else 0)
    (hw1 : w1 = (qd ξ)⁻¹) (hq1 : qd ξ ≠ 0) (hw2 : w2 = (qd η)⁻¹) (hq2 : qd η ≠ 0)
    (hxx : ∀ i j f, Dx i (Dx j f) = Dx j (Dx i f))
    (hxa : ∀ i j f, Dx i (Da j f) = Da j (Dx i f))
    (hxb : ∀ i j f, Dx i (Db j f) = Db j (Dx i f))
    (hba : ∀ i j f, Db i (Da j f) = Da j (Db i f))
    (haa : ∀ i j f, Da i (Da j f) = Da j (Da i f))
    (hbb : ∀ i j f, Db i (Db j f) = Db j (Db i f))
    (hT : ∀ i, Dx i ℓ = -(Da i ℓ + Db i ℓ))
    (hL : lap3 Dx ℓ = p * q) (hLa : lap3 Da ℓ = p * e) (hLb : lap3 Db ℓ = q * e)
    (hpb : ∀ i, Db i p = 0) (hqa : ∀ i, Da i q = 0)
    (hpT : ∀ i, Dx i p + Da i p = 0) (hqT : ∀ i, Dx i q + Db i q = 0)
    (heT : ∀ i, Da i e + Db i e = 0)
    (hDp : ∀ i, Dx i p = -(ξ i * p * w1)) (hDq : ∀ i, Dx i q = -(η i * q * w2))
    (hpw : p * p = w1) (hqw : q * q = w2)
    (hp0 : lap3 Dx p = 0) (hq0 : lap3 Dx q = 0)
    (hA1 : ∀ i, Dx i A1 = 0) (hA2 : ∀ i, Dx i A2 = 0) (hB1 : ∀ i, Dx i B1 = 0)
    (hB2 : ∀ i, Dx i B2 = 0) (i j : Fin 3) :
    TopDown.Einstein.TwoBodiesRepair.bracketPlusCross (fun k => (Dx k).restrictScalars ℤ)
        (A1 * p + A2 * q) (B1 * p + B2 * q)
        (fun a b => (2 : A)⁻¹ * TopDown.Einstein.TwoBodiesRepair.twoX Da Db ξ η w1 w2 ℓ A1 A2 B1 B2 a b)
        i j =
      -(4 * (Dx i (-(2 * (A1 * B2 + A2 * B1) * ((p - q) * Db j e))) +
        Dx j (-(2 * (A1 * B2 + A2 * B1) * ((p - q) * Db i e))))) :=
  TopDown.Einstein.TwoBodiesRepair.two_bodies_repair Dx Da Db ξ η w1 w2 ℓ p q e A1 A2 B1 B2 hξ hη hw1 hq1
    hw2 hq2 hxx hxa hxb hba haa hbb hT hL hLa hLb hpb hqa hpT hqT heT hDp hDq hpw hqw hp0 hq0
    hA1 hA2 hB1 hB2 (fun k => (Dx k).restrictScalars ℤ) (fun _ _ => rfl) i j

end Parent

/-! ## Smooth functions -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A family of three slopes, in the directions `u 0, u 1, u 2`, read over `ℚ`. -/
def family (u : Fin 3 → E) (i : Fin 3) : Derivation ℚ (Sm E) (Sm E) :=
  (slope (u i)).restrictScalars ℚ

/-- **Slopes in any two families commute** (symmetry of second derivatives). -/
theorem family_comm (u w : Fin 3 → E) :
    ∀ i j f, family u i (family w j f) = family w j (family u i f) :=
  fun _ _ f => slope_comm _ _ f

/-- **The `ℤ` and `ℚ` readings agree** on smooth functions. -/
theorem family_agree (u : Fin 3 → E) :
    ∀ k f, (family u k).restrictScalars ℤ f = family u k f :=
  fun _ _ => rfl

/-- The logarithm of a smooth positive function, as a smooth function. -/
def logSm (f : Sm E) (hf : ∀ x, 0 < (f : E → ℝ) x) : Sm E :=
  ⟨fun x => Real.log ((f : E → ℝ) x), (smooth f).log (fun x => (hf x).ne')⟩

/-- **The slope of the logarithm** at a point: `D(log f) = D f / f`. -/
theorem slope_log_apply (f : Sm E) (hf : ∀ x, 0 < (f : E → ℝ) x) (v x : E) :
    (slope v (logSm f hf) : E → ℝ) x = (slope v f : E → ℝ) x / (f : E → ℝ) x := by
  rw [slope_apply, slope_apply]
  show fderiv ℝ (fun y => Real.log ((f : E → ℝ) y)) x v = _
  rw [((diff f x).hasFDerivAt.log (hf x).ne').fderiv]
  simp [div_eq_inv_mul]

/-- **The slope of the logarithm**, division cleared: `D(log f)·f = D f`. -/
theorem slope_log (f : Sm E) (hf : ∀ x, 0 < (f : E → ℝ) x) (v : E) :
    slope v (logSm f hf) * f = slope v f := by
  apply Subtype.ext; funext x
  show (slope v (logSm f hf) : E → ℝ) x * (f : E → ℝ) x = _
  rw [slope_log_apply, div_mul_cancel₀ _ (hf x).ne']

/-- **The logarithm of a perimeter**: `D(log(r₁ + r₂ + d))·(r₁ + r₂ + d) = D r₁ + D r₂ + D d`. -/
theorem slope_log_perimeter (r1 r2 d : Sm E) (hS : ∀ x, 0 < ((r1 + r2 + d : Sm E) : E → ℝ) x)
    (v : E) :
    slope v (logSm (r1 + r2 + d) hS) * (r1 + r2 + d) = slope v r1 + slope v r2 + slope v d := by
  rw [slope_log, map_add, map_add]

end

end TopDown.Einstein.SmoothLogSlope
