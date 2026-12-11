import Mathlib
import TopDown.Statics.Curvature.RicciHarmonic

/-!
# Smooth functions with their partial derivatives: commuting slopes on a ring, not a field (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** STA-056
**Shows:**
- `slope`: for every direction `v`, the slope is a derivation `Derivation ℝ (Sm E) (Sm E)`.
- `slope_comm`: slopes in any two directions commute (symmetry of second derivatives).
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Statics.Curvature.SmoothSlopes

open scoped ContDiff

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable (E) in
/-- The smooth real functions on `E`, as a subalgebra of all functions `E → ℝ`. -/
def Sm : Subalgebra ℝ (E → ℝ) where
  carrier := {f | ContDiff ℝ ∞ f}
  mul_mem' := by intro f g (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g); exact hf.mul hg
  add_mem' := by intro f g (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g); exact hf.add hg
  algebraMap_mem' := fun r => (contDiff_const : ContDiff ℝ ∞ (fun _ : E => r))

lemma smooth (f : Sm E) : ContDiff ℝ ∞ (f : E → ℝ) := f.2

lemma diff (f : Sm E) (x : E) : DifferentiableAt ℝ (f : E → ℝ) x :=
  ((smooth f).differentiable (by simp)) x

lemma smooth_fderiv (f : Sm E) : ContDiff ℝ ∞ (fderiv ℝ (f : E → ℝ)) :=
  (contDiff_infty_iff_fderiv.1 (smooth f)).2

/-- The slope of `f` in the direction `v`, as a smooth function. -/
def slopeFun (v : E) (f : Sm E) : Sm E :=
  ⟨fun x => fderiv ℝ (f : E → ℝ) x v, (smooth_fderiv f).clm_apply contDiff_const⟩

@[simp] lemma slopeFun_apply (v : E) (f : Sm E) (x : E) :
    (slopeFun v f : E → ℝ) x = fderiv ℝ (f : E → ℝ) x v := rfl

/-- **The slope in a direction is a derivation** of the smooth functions. -/
def slope (v : E) : Derivation ℝ (Sm E) (Sm E) :=
  Derivation.mk'
    { toFun := slopeFun v
      map_add' := fun f g => by
        apply Subtype.ext; funext x
        show fderiv ℝ (fun y => (f : E → ℝ) y + (g : E → ℝ) y) x v = _
        rw [fderiv_fun_add (diff f x) (diff g x)]
        rfl
      map_smul' := fun c f => by
        apply Subtype.ext; funext x
        show fderiv ℝ (fun y => c * (f : E → ℝ) y) x v = _
        have : (fun y => c * (f : E → ℝ) y) = c • (f : E → ℝ) := rfl
        rw [this, fderiv_const_smul (diff f x)]
        rfl }
    (fun f g => by
      apply Subtype.ext; funext x
      show fderiv ℝ (fun y => (f : E → ℝ) y * (g : E → ℝ) y) x v = _
      rw [fderiv_fun_mul (diff f x) (diff g x)]
      show _ = (f : E → ℝ) x * fderiv ℝ (g : E → ℝ) x v + (g : E → ℝ) x * fderiv ℝ (f : E → ℝ) x v
      simp)

@[simp] lemma slope_apply (v : E) (f : Sm E) (x : E) :
    (slope v f : E → ℝ) x = fderiv ℝ (f : E → ℝ) x v := rfl

/-- The slope of a slope is the second derivative, read in the order of the directions. -/
lemma slope_slope_apply (v w : E) (f : Sm E) (x : E) :
    (slope v (slope w f) : E → ℝ) x = fderiv ℝ (fderiv ℝ (f : E → ℝ)) x v w := by
  rw [slope_apply]
  show fderiv ℝ (fun y => fderiv ℝ (f : E → ℝ) y w) x v = _
  rw [fderiv_clm_apply (((smooth_fderiv f).differentiable (by simp)) x)
    (differentiableAt_const w)]
  simp

/-- **Slopes in any two directions commute**: the symmetry of second derivatives. -/
theorem slope_comm (v w : E) (f : Sm E) : slope v (slope w f) = slope w (slope v f) := by
  apply Subtype.ext; funext x
  rw [slope_slope_apply, slope_slope_apply]
  exact ((smooth f).contDiffAt.isSymmSndFDerivAt (by simp)) v w

/-! ## Four places, as the parent reads them -/

/-- The unit step in the place `a` of `(t, x, y, z)`. -/
def unit (a : Fin 4) : Fin 4 → ℝ := Pi.single a 1

/-- The four partial derivatives `∂_t, ∂_x, ∂_y, ∂_z` on smooth functions of `(t, x, y, z)`, read
over `ℚ` as in `RicciHarmonic`. -/
def partials (a : Fin 4) : Derivation ℚ (Sm (Fin 4 → ℝ)) (Sm (Fin 4 → ℝ)) :=
  (slope (E := Fin 4 → ℝ) (unit a)).restrictScalars ℚ

/-- **The parent's hypothesis `hc` holds** for the four partial derivatives. -/
theorem partials_comm : ∀ a b x, partials a (partials b x) = partials b (partials a x) :=
  fun _ _ x => slope_comm _ _ x

/-- The coordinate `x_b` as a smooth function. -/
def coord (b : Fin 4) : Sm (Fin 4 → ℝ) :=
  ⟨fun x => x b, by show ContDiff ℝ ∞ (fun x : Fin 4 → ℝ => x b); fun_prop⟩

/-- `∂_a x_b = δ_ab`. -/
theorem partials_coord (a b : Fin 4) :
    partials a (coord b) = if a = b then 1 else 0 := by
  apply Subtype.ext; funext x
  show fderiv ℝ (fun y : Fin 4 → ℝ => y b) x (unit a) = _
  rw [show (fun y : Fin 4 → ℝ => y b) =
      ⇑(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) b) from rfl,
    ContinuousLinearMap.fderiv]
  by_cases h : a = b
  · subst h; simp [unit]
  · simp [h, unit, Ne.symm h]

/-- **The smooth functions are not a field**: the coordinate `t` is not zero and has no inverse. -/
theorem not_isField : ¬ IsField (Sm (Fin 4 → ℝ)) := by
  intro hF
  have hne : coord 0 ≠ 0 := by
    intro h
    have := congrArg (fun f : Sm (Fin 4 → ℝ) => (f : (Fin 4 → ℝ) → ℝ) (Pi.single 0 1)) h
    simp [coord] at this
  obtain ⟨g, hg⟩ := hF.mul_inv_cancel hne
  have := congrArg (fun f : Sm (Fin 4 → ℝ) => (f : (Fin 4 → ℝ) → ℝ) 0) hg
  simp [coord] at this

end

end TopDown.Statics.Curvature.SmoothSlopes
