import Mathlib
import TopDown.Dynamics.Field.Tick

/-!
# A divergence that starts at nothing with slope nothing stays nothing (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** EIN-058
**Shows:**
- Formalises top-down statements including tickStep_zero, net_zero, net_unique, net_zero_vacuum, sym2, slope_along.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Einstein.DivergenceStaysNothing

open TopDown.Statics.Rule.Schwarzschild TopDown.Statics.Rule.Defs TopDown.Statics.Rule.PairEvents TopDown.Statics.Rule.PairBridgeFromWalkers TopDown.Statics.Green.GreenFunction TopDown.Statics.Bodies.PotentialOnMatter TopDown.Dynamics.Field.Tick

/-! ## The net's own form -/

lemma tickStep_zero (k : Z3 → ℝ) : tickStep k (fun _ => 0) (fun _ => 0) = fun _ => 0 := by
  funext x
  unfold tickStep
  rw [avg_const]
  ring

/-- **On the net a field nothing in its first two frames stays nothing for ever**, with matter
that may change from tick to tick. -/
theorem net_zero (k : ℕ → Z3 → ℝ) (u : ℕ → Z3 → ℝ)
    (hu : ∀ t, u (t + 2) = tickStep (k t) (u (t + 1)) (u t))
    (h0 : ∀ x, u 0 x = 0) (h1 : ∀ x, u 1 x = 0) : ∀ t x, u t x = 0 := by
  have key : ∀ t, (∀ x, u t x = 0) ∧ (∀ x, u (t + 1) x = 0) := by
    intro t
    induction t with
    | zero => exact ⟨h0, h1⟩
    | succ t ih =>
      refine ⟨ih.2, fun x => ?_⟩
      have e1 : u (t + 1) = fun _ => 0 := funext ih.2
      have e0 : u t = fun _ => 0 := funext ih.1
      rw [hu t, e1, e0, tickStep_zero]
  exact fun t => (key t).1

/-- **Uniqueness on the net**: two fields under the same rule with the same first two frames
are the same field for ever. -/
theorem net_unique (k : ℕ → Z3 → ℝ) (u v : ℕ → Z3 → ℝ)
    (hu : ∀ t, u (t + 2) = tickStep (k t) (u (t + 1)) (u t))
    (hv : ∀ t, v (t + 2) = tickStep (k t) (v (t + 1)) (v t))
    (h0 : ∀ x, u 0 x = v 0 x) (h1 : ∀ x, u 1 x = v 1 x) : ∀ t x, u t x = v t x := by
  have := net_zero k (fun t x => u t x - v t x)
    (fun t => by
      funext x
      have a := congrFun (hu t) x
      have b := congrFun (hv t) x
      simp only [tickStep, avg_sub] at a b ⊢
      rw [a, b]
      ring)
    (fun x => by simp [h0 x]) (fun x => by simp [h1 x])
  intro t x
  have := this t x
  linarith

/-- **The divergence on the net**: the rule without matter (`□ = 0`, `k = 0`) and two zero
frames. -/
theorem net_zero_vacuum (u : ℕ → Z3 → ℝ)
    (hu : ∀ t, u (t + 2) = tickStep 0 (u (t + 1)) (u t))
    (h0 : ∀ x, u 0 x = 0) (h1 : ∀ x, u 1 x = 0) : ∀ t x, u t x = 0 :=
  net_zero (fun _ => 0) u hu h0 h1

/-! ## The line, in the smooth form -/

/-- Mixed second derivatives of a `C²` function agree. -/
lemma sym2 {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 2 F) (z v w : ℝ × ℝ) :
    fderiv ℝ (fderiv ℝ F) z v w = fderiv ℝ (fderiv ℝ F) z w v := by
  have h : ContDiffAt ℝ 2 F z := hF.contDiffAt
  exact h.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField]) v w

/-- Along the direction `(1, a)` the slope `F_t − a·F_x` changes by `F_tt − a²·F_xx`. -/
lemma slope_along {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 2 F) (a : ℝ) (z : ℝ × ℝ) :
    fderiv ℝ (fderiv ℝ F) z (1, a) (1, -a) =
      fderiv ℝ (fderiv ℝ F) z (1, 0) (1, 0) - a ^ 2 * fderiv ℝ (fderiv ℝ F) z (0, 1) (0, 1) := by
  have e1 : ((1 : ℝ), a) = (1, 0) + a • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  have e2 : ((1 : ℝ), -a) = (1, 0) + (-a) • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  rw [e1, e2]
  simp only [map_add, map_smul, add_apply, smul_apply,
    smul_eq_mul]
  rw [sym2 hF z (0, 1) (1, 0)]
  ring

/-- **A slope carried along a line is carried unchanged** if the wave equation holds. -/
lemma carried {c : ℝ} {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 2 F)
    (hwave : ∀ z, fderiv ℝ (fderiv ℝ F) z (1, 0) (1, 0) =
      c ^ 2 * fderiv ℝ (fderiv ℝ F) z (0, 1) (0, 1))
    (a : ℝ) (ha : a ^ 2 = c ^ 2)
    (h0 : ∀ x, fderiv ℝ F (0, x) (1, -a) = 0) (t x : ℝ) :
    fderiv ℝ F (t, x) (1, -a) = 0 := by
  set G := fderiv ℝ F with hGdef
  have hG1 : ContDiff ℝ 1 G := hF.fderiv_right (by norm_num)
  have hGd : Differentiable ℝ G := hG1.differentiable (by norm_num)
  set x0 := x - a * t with hx0
  -- the line through (0, x0) with direction (1, a)
  have hline : ∀ s : ℝ, HasDerivAt (fun r : ℝ => ((r, x0 + a * r) : ℝ × ℝ)) ((1, a) : ℝ × ℝ) s := by
    intro s
    refine (hasDerivAt_id s).prodMk ?_
    simpa using ((hasDerivAt_id s).const_mul a).const_add x0
  have hg : ∀ s : ℝ, HasDerivAt (fun r : ℝ => G (r, x0 + a * r) (1, -a)) 0 s := by
    intro s
    have h1 := (ContinuousLinearMap.apply ℝ ℝ ((1, -a) : ℝ × ℝ)).hasFDerivAt.comp
      ((s, x0 + a * s) : ℝ × ℝ) (hGd _).hasFDerivAt
    have h2 := h1.comp_hasDerivAt s (hline s)
    have h3 : (ContinuousLinearMap.comp (ContinuousLinearMap.apply ℝ ℝ ((1, -a) : ℝ × ℝ))
        (fderiv ℝ G (s, x0 + a * s))) ((1, a) : ℝ × ℝ) = 0 := by
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
      rw [slope_along hF a, hwave, ha]
      ring
    rw [h3] at h2
    exact h2
  have hconst := is_const_of_deriv_eq_zero (f := fun r : ℝ => G (r, x0 + a * r) (1, -a))
    (fun s => (hg s).differentiableAt) (fun s => (hg s).deriv) t 0
  have : x0 + a * t = x := by rw [hx0]; ring
  simp only [this, mul_zero, add_zero] at hconst
  rw [hconst]
  exact h0 x0

/-- **A twice continuously differentiable solution of the wave equation on the line, with
nothing and slope nothing at the first moment, is nothing everywhere** (d'Alembert, by
characteristics). `F_tt = c²·F_xx`, `c ≠ 0`. -/
theorem dAlembert_zero {c : ℝ} (hc : c ≠ 0) {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 2 F)
    (hwave : ∀ z, fderiv ℝ (fderiv ℝ F) z (1, 0) (1, 0) =
      c ^ 2 * fderiv ℝ (fderiv ℝ F) z (0, 1) (0, 1))
    (h0 : ∀ x, F (0, x) = 0) (h1 : ∀ x, fderiv ℝ F (0, x) (1, 0) = 0) :
    ∀ z, F z = 0 := by
  have hFd : Differentiable ℝ F := hF.differentiable (by norm_num)
  -- F_x = 0 at the first moment, because F(0, ·) is nothing
  have hx : ∀ x, fderiv ℝ F (0, x) (0, 1) = 0 := by
    intro x
    have hl : HasDerivAt (fun r : ℝ => ((0, r) : ℝ × ℝ)) ((0, 1) : ℝ × ℝ) x :=
      (hasDerivAt_const x (0 : ℝ)).prodMk (hasDerivAt_id x)
    have h2 := (hFd _).hasFDerivAt.comp_hasDerivAt x hl
    have h3 : HasDerivAt (fun r : ℝ => F (0, r)) 0 x := by
      have : (fun r : ℝ => F (0, r)) = fun _ => 0 := funext h0
      rw [this]; exact hasDerivAt_const x 0
    exact h2.unique h3
  have hp : ∀ a : ℝ, a ^ 2 = c ^ 2 → ∀ z : ℝ × ℝ, fderiv ℝ F z (1, -a) = 0 := by
    intro a ha z
    refine carried hF hwave a ha (fun x => ?_) z.1 z.2
    have e : ((1 : ℝ), -a) = (1, 0) + (-a) • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    rw [e, map_add, map_smul, h1, hx]; simp
  have hA : ∀ z : ℝ × ℝ, fderiv ℝ F z (1, -c) = 0 := hp c rfl
  have hB : ∀ z : ℝ × ℝ, fderiv ℝ F z (1, c) = 0 := fun z => by
    have := hp (-c) (by ring) z
    simpa using this
  have hgrad : ∀ z : ℝ × ℝ, fderiv ℝ F z = 0 := by
    intro z
    have a1 := hA z
    have b1 := hB z
    have split : ∀ y : ℝ, ((1 : ℝ), y) = (1, 0) + y • ((0 : ℝ), (1 : ℝ)) := fun y => by
      ext <;> simp
    rw [split, map_add, map_smul, smul_eq_mul] at a1 b1
    rw [show -c = (-c : ℝ) from rfl] at a1
    have ht : fderiv ℝ F z (1, 0) = 0 := by linarith
    have hxx : fderiv ℝ F z (0, 1) = 0 := by
      have : c * fderiv ℝ F z (0, 1) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hc
      · exact h
    refine ContinuousLinearMap.ext fun v => ?_
    have : v =v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    rw [this, map_add, map_smul, map_smul, ht, hxx]; simp
  intro z
  have := is_const_of_fderiv_eq_zero hFd hgrad z (0, z.2)
  rw [this]
  exact h0 z.2

end TopDown.Einstein.DivergenceStaysNothing
