import TopDown.Dynamics.Body.DwellFlip
import TopDown.Quantum.DiracInField

/-!
# The step in a field, on the lattice (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** QUA-008
**Shows:**
- Formalises top-down statements including move_add, move_smul, moveInv_add, moveInv_smul, move_Iq, moveInv_Iq.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Quantum.DiracInFieldOnSites

open Quaternion TopDown.Statics.Rule.Defs TopDown.Statics.Rule.PairEvents TopDown.Statics.Rule.Schwarzschild TopDown.Statics.Rule.PairBridgeFromWalkers TopDown.Statics.Green.GreenFunction TopDown.Dynamics.Body.DiracWalk TopDown.Dynamics.Body.DwellFlip TopDown.Quantum.DiracInField

noncomputable section

/-- The states on the lattice: two quaternions at every site. -/
abbrev Lat := (Z3 → ℍ[ℝ]) × (Z3 → ℍ[ℝ])

theorem move_add (q : ℍ[ℝ]) (a : Fin 3) (ψ φ : Z3 → ℍ[ℝ]) :
    move q a (ψ + φ) = move q a ψ + move q a φ := by
  funext n
  simp only [move, Pi.add_apply, mul_add, add_mul]
  module

theorem move_smul (q : ℍ[ℝ]) (a : Fin 3) (r : ℝ) (ψ : Z3 → ℍ[ℝ]) :
    move q a (r • ψ) = r • move q a ψ := by
  funext n
  simp only [move, Pi.smul_apply, mul_smul_comm, smul_mul_assoc]
  module

theorem moveInv_add (q : ℍ[ℝ]) (a : Fin 3) (ψ φ : Z3 → ℍ[ℝ]) :
    moveInv q a (ψ + φ) = moveInv q a ψ + moveInv q a φ := by
  funext n
  simp only [moveInv, Pi.add_apply, mul_add, add_mul]
  module

theorem moveInv_smul (q : ℍ[ℝ]) (a : Fin 3) (r : ℝ) (ψ : Z3 → ℍ[ℝ]) :
    moveInv q a (r • ψ) = r • moveInv q a ψ := by
  funext n
  simp only [moveInv, Pi.smul_apply, mul_smul_comm, smul_mul_assoc]
  module

/-- Moving commutes with the phase, "times `i` from the right". -/
theorem move_Iq (q : ℍ[ℝ]) (a : Fin 3) (ψ : Z3 → ℍ[ℝ]) :
    move q a (fun n => ψ n * Iq) = fun n => move q a ψ n * Iq := by
  funext n
  simp only [move, add_mul, smul_mul_assoc, sub_mul, mul_assoc]

theorem moveInv_Iq (q : ℍ[ℝ]) (a : Fin 3) (ψ : Z3 → ℍ[ℝ]) :
    moveInv q a (fun n => ψ n * Iq) = fun n => moveInv q a ψ n * Iq := by
  funext n
  simp only [moveInv, add_mul, smul_mul_assoc, sub_mul, mul_assoc]

/-- The move of the first handedness, as a linear map. -/
def wM : (Z3 → ℍ[ℝ]) →ₗ[ℝ] (Z3 → ℍ[ℝ]) where
  toFun := weylMove
  map_add' ψ φ := by unfold weylMove; rw [move_add, move_add, move_add]
  map_smul' r ψ := by unfold weylMove; rw [move_smul, move_smul, move_smul]; rfl

/-- Its inverse, the move of the second handedness. -/
def wI : (Z3 → ℍ[ℝ]) →ₗ[ℝ] (Z3 → ℍ[ℝ]) where
  toFun := weylInv
  map_add' ψ φ := by unfold weylInv; rw [moveInv_add, moveInv_add, moveInv_add]
  map_smul' r ψ := by unfold weylInv; rw [moveInv_smul, moveInv_smul, moveInv_smul]; rfl

theorem wM_Iq (ψ : Z3 → ℍ[ℝ]) : wM (fun n => ψ n * Iq) = fun n => wM ψ n * Iq := by
  show weylMove _ = _
  unfold weylMove
  rw [move_Iq, move_Iq, move_Iq]
  rfl

theorem wI_Iq (ψ : Z3 → ℍ[ℝ]) : wI (fun n => ψ n * Iq) = fun n => wI ψ n * Iq := by
  show weylInv _ = _
  unfold weylInv
  rw [moveInv_Iq, moveInv_Iq, moveInv_Iq]
  rfl

/-- The move on both handednesses. -/
def Sop : Module.End ℝ Lat := wM.prodMap wI
/-- The move undone. -/
def Sop' : Module.End ℝ Lat := wI.prodMap wM

/-- The mass's turn: `(P, M) ↦ (−M, P)`. -/
def Yop : Module.End ℝ Lat where
  toFun Ψ := (-Ψ.2, Ψ.1)
  map_add' Ψ Φ := by
    show (-(Ψ.2 + Φ.2), Ψ.1 + Φ.1) = (-Ψ.2 + -Φ.2, Ψ.1 + Φ.1)
    rw [neg_add]
  map_smul' r Ψ := by
    show (-(r • Ψ.2), r • Ψ.1) = (r • -Ψ.2, r • Ψ.1)
    rw [smul_neg]

/-- The ruler's turn: `(P, M) ↦ (M·i, P·i)` at every site. -/
def Xop : Module.End ℝ Lat where
  toFun Ψ := (fun n => Ψ.2 n * Iq, fun n => Ψ.1 n * Iq)
  map_add' Ψ Φ := by
    refine Prod.ext ?_ ?_ <;> funext n <;> simp [add_mul]
  map_smul' r Ψ := by
    refine Prod.ext ?_ ?_ <;> funext n <;> simp

/-- A number at every site. -/
def site (c : Z3 → ℝ) : Module.End ℝ Lat where
  toFun Ψ := (fun n => c n • Ψ.1 n, fun n => c n • Ψ.2 n)
  map_add' Ψ Φ := by
    refine Prod.ext ?_ ?_ <;> funext n <;> simp [smul_add]
  map_smul' r Ψ := by
    refine Prod.ext ?_ ?_ <;> funext n
    · show c n • (r • Ψ.1 n) = r • (c n • Ψ.1 n)
      exact smul_comm _ _ _
    · show c n • (r • Ψ.2 n) = r • (c n • Ψ.2 n)
      exact smul_comm _ _ _

theorem site_mul (c d : Z3 → ℝ) : site c * site d = site (fun n => c n * d n) := by
  refine LinearMap.ext fun Ψ => ?_
  refine Prod.ext ?_ ?_ <;> funext n <;> simp [site, mul_smul]

theorem site_comm (c d : Z3 → ℝ) : site c * site d = site d * site c := by
  rw [site_mul, site_mul]; congr 1; funext n; ring

theorem Y_site (c : Z3 → ℝ) : Yop * site c = site c * Yop := by
  refine LinearMap.ext fun Ψ => ?_
  refine Prod.ext ?_ ?_ <;> funext n <;> simp [site, Yop]

theorem X_site (c : Z3 → ℝ) : Xop * site c = site c * Xop := by
  refine LinearMap.ext fun Ψ => ?_
  refine Prod.ext ?_ ?_ <;> funext n <;> simp [site, Xop]

theorem site_add (c d : Z3 → ℝ) : site c + site d = site (fun n => c n + d n) := by
  refine LinearMap.ext fun Ψ => ?_
  refine Prod.ext ?_ ?_ <;> funext n
  · show c n • Ψ.1 n + d n • Ψ.1 n = (c n + d n) • Ψ.1 n
    rw [add_smul]
  · show c n • Ψ.2 n + d n • Ψ.2 n = (c n + d n) • Ψ.2 n
    rw [add_smul]

theorem site_one : site (fun _ => 1) = 1 := by
  refine LinearMap.ext fun Ψ => ?_
  refine Prod.ext ?_ ?_ <;> funext n
  · show (1 : ℝ) • Ψ.1 n = Ψ.1 n
    rw [one_smul]
  · show (1 : ℝ) • Ψ.2 n = Ψ.2 n
    rw [one_smul]

theorem S_S' : Sop * Sop' = 1 := by
  refine LinearMap.ext fun Ψ => ?_
  refine Prod.ext ?_ ?_
  · exact weylMove_weylInv Ψ.1
  · exact weylInv_weylMove Ψ.2

theorem S'_S : Sop' * Sop = 1 := by
  refine LinearMap.ext fun Ψ => ?_
  refine Prod.ext ?_ ?_
  · exact weylInv_weylMove Ψ.1
  · exact weylMove_weylInv Ψ.2

theorem Y_S : Yop * Sop = Sop' * Yop := by
  refine LinearMap.ext fun Ψ => ?_
  refine Prod.ext ?_ ?_
  · show -(wI Ψ.2) = wI (-Ψ.2)
    rw [map_neg]
  · rfl

theorem X_S : Xop * Sop = Sop' * Xop := by
  refine LinearMap.ext fun Ψ => ?_
  refine Prod.ext ?_ ?_
  · show (fun n => wI Ψ.2 n * Iq) = wI (fun n => Ψ.2 n * Iq)
    rw [wI_Iq]
  · show (fun n => wM Ψ.1 n * Iq) = wM (fun n => Ψ.1 n * Iq)
    rw [wM_Iq]

theorem Y_Y : Yop * Yop = -1 := by
  refine LinearMap.ext fun Ψ => ?_
  refine Prod.ext ?_ ?_ <;> simp [Yop]

theorem X_X : Xop * Xop = -1 := by
  refine LinearMap.ext fun Ψ => ?_
  refine Prod.ext ?_ ?_ <;> funext n <;> simp [Xop, Iq_sq]

theorem X_Y : Xop * Yop = -(Yop * Xop) := by
  refine LinearMap.ext fun Ψ => ?_
  refine Prod.ext ?_ ?_ <;> funext n <;> simp [Xop, Yop]

theorem lat_norm (μ θ : Z3 → ℝ) :
    site (fun n => Real.cos (θ n) * Real.cos (μ n)) * site (fun n => Real.cos (θ n) * Real.cos (μ n))
      + site (fun n => Real.cos (θ n) * Real.sin (μ n))
        * site (fun n => Real.cos (θ n) * Real.sin (μ n))
      + site (fun n => Real.sin (θ n)) * site (fun n => Real.sin (θ n)) = 1 := by
  rw [site_mul, site_mul, site_mul, site_add, site_add, ← site_one]
  congr 1
  funext n
  nlinarith [Real.sin_sq_add_cos_sq (θ n), Real.sin_sq_add_cos_sq (μ n)]

/-- **The turns and coefficients of the lattice in a field** obey the rules of `DiracInField.Field`. -/
def lat (μ θ : Z3 → ℝ) : DiracInField.Field (Module.End ℝ Lat) where
  S := Sop
  S' := Sop'
  Y := Yop
  X := Xop
  c0 := site (fun n => Real.cos (θ n) * Real.cos (μ n))
  cm := site (fun n => Real.cos (θ n) * Real.sin (μ n))
  cd := site (fun n => Real.sin (θ n))
  SS' := S_S'
  S'S := S'_S
  YS := Y_S
  XS := X_S
  YY := Y_Y
  XX := X_X
  XY := X_Y
  Y0 := Y_site _
  Ym := Y_site _
  Yd := Y_site _
  X0 := X_site _
  Xm := X_site _
  Xd := X_site _
  m0 := site_comm _ _
  d0 := site_comm _ _
  dm := site_comm _ _
  norm := lat_norm μ θ

/-- Half the mass flip, the ruler's flip, half the mass flip, at one site, are one flip. -/
theorem one_flip_at (c s C T cμ sμ : ℝ) (h1 : c ^ 2 + s ^ 2 = 1) (hc : c ^ 2 - s ^ 2 = cμ)
    (hs : 2 * c * s = sμ) (A B : ℍ[ℝ]) :
    c • (C • (c • A - s • B) + T • ((s • A + c • B) * Iq))
        - s • (C • (s • A + c • B) + T • ((c • A - s • B) * Iq))
      = (C * cμ) • A + (C * sμ) • (-B) + T • (B * Iq)
    ∧ s • (C • (c • A - s • B) + T • ((s • A + c • B) * Iq))
        + c • (C • (s • A + c • B) + T • ((c • A - s • B) * Iq))
      = (C * cμ) • B + (C * sμ) • A + T • (A * Iq) := by
  have e1 : T • (B * Iq) = ((c ^ 2 + s ^ 2) * T) • (B * Iq) := by rw [h1, one_mul]
  have e2 : T • (A * Iq) = ((c ^ 2 + s ^ 2) * T) • (A * Iq) := by rw [h1, one_mul]
  rw [e1, e2, ← hc, ← hs]
  constructor <;> ext <;> simp [Iq] <;> ring

/-- **The lattice's step is the move and one flip, in any field.** -/
theorem dwellStep_eq (μ θ : Z3 → ℝ) (Ψ : Lat) : dwellStep μ θ Ψ = (lat μ θ).W Ψ := by
  have hsq : ∀ n, Real.cos (μ n / 2) ^ 2 + Real.sin (μ n / 2) ^ 2 = 1 := fun n => cs _
  have hcos : ∀ n, Real.cos (μ n / 2) ^ 2 - Real.sin (μ n / 2) ^ 2 = Real.cos (μ n) := fun n =>
    cos_half _
  have hsin : ∀ n, 2 * Real.cos (μ n / 2) * Real.sin (μ n / 2) = Real.sin (μ n) := fun n => by
    have := Real.sin_two_mul (μ n / 2)
    rw [show 2 * (μ n / 2) = μ n by ring] at this
    linarith
  refine Prod.ext ?_ ?_ <;> funext n
  · have h := (one_flip_at _ _ (Real.cos (θ n)) (Real.sin (θ n)) _ _ (hsq n) (hcos n) (hsin n)
      (weylMove Ψ.1 n) (weylInv Ψ.2 n)).1
    simpa [dwellStep, siteFlip, siteDwell, latticeStep, DiracInField.Field.W, DiracInField.Field.F, lat, site, Yop, Xop, Sop,
      wM, wI] using h
  · have h := (one_flip_at _ _ (Real.cos (θ n)) (Real.sin (θ n)) _ _ (hsq n) (hcos n) (hsin n)
      (weylMove Ψ.1 n) (weylInv Ψ.2 n)).2
    simpa [dwellStep, siteFlip, siteDwell, latticeStep, DiracInField.Field.W, DiracInField.Field.F, lat, site, Yop, Xop, Sop,
      wM, wI] using h

/-- **The step in a field, on the lattice.** For every state and all angles `μ n`, `θ n`: one step
less one step back is the three terms of `DiracInField.step_in_field`, with the lattice's own move. -/
theorem lattice_step_in_field (μ θ : Z3 → ℝ) (Ψ : Lat) :
    dwellStep μ θ Ψ - (lat μ θ).W' Ψ
      = (((lat μ θ).c0 * (lat μ θ).S - (lat μ θ).S' * (lat μ θ).c0)
          + ((lat μ θ).cm * (lat μ θ).S' + (lat μ θ).S' * (lat μ θ).cm) * (lat μ θ).Y
          + ((lat μ θ).cd * (lat μ θ).S' + (lat μ θ).S' * (lat μ θ).cd) * (lat μ θ).X) Ψ := by
  rw [dwellStep_eq, ← (lat μ θ).step_in_field]
  rfl

/-- One step back undoes the lattice's step. -/
theorem dwellStep_undone (μ θ : Z3 → ℝ) (Ψ : Lat) : (lat μ θ).W' (dwellStep μ θ Ψ) = Ψ := by
  rw [dwellStep_eq]
  exact congrArg (fun F : Module.End ℝ Lat => F Ψ) (lat μ θ).W'_W

end

end TopDown.Quantum.DiracInFieldOnSites
