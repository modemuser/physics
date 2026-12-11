import TopDown.Chi.ChiFromQuaternion

/-!
# The quaternion step is the Lean's own step (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOT-107
**Shows:**
- Formalises top-down statements including rotE_is_omul, GE_is_omul, stepE_is_stepQ, dwellStep_is_stepQ, step_on_first, step_on_second.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Chi.StepQIsStepE

open Quaternion TopDown.Dynamics.Body.MassLaw TopDown.Dynamics.Body.DwellFlip TopDown.Dynamics.Body.DiracWalk TopDown.Chi.ChiFromQuaternion

noncomputable section

/-! ## The dictionary: the generators are octonion units -/

/-- **The mass flip's generator is the multiplication by `ℓ = (0, 1)`.** -/
theorem rotE_is_omul (Ψ : Amp) : rotE Ψ = omul (0, 1) Ψ := by
  obtain ⟨P, M⟩ := Ψ
  simp [rotE, omul]

/-- **The dwell flip's generator is the multiplication by `iℓ = (0, i)`.** -/
theorem GE_is_omul (Ψ : Amp) : GE Ψ = omul (0, Iq) Ψ := by
  obtain ⟨P, M⟩ := Ψ
  have hI : star Iq = -Iq := by ext <;> simp [Iq]
  simp [GE, omul, hI]

/-- **The Lean's step is the quaternion step**: `stepE μ θ w Ψ = stepQ μ θ · ((w, 0)·Ψ)`, with the
state `Ψ = (P, M)` read unchanged as the octonion. -/
theorem stepE_is_stepQ (μ θ : ℝ) (w : ℍ[ℝ]) (Ψ : Amp) :
    stepE μ θ w Ψ = omul (stepQ μ θ) (omul (w, 0) Ψ) := by
  rw [step_one_flip]
  obtain ⟨P, M⟩ := Ψ
  have hI : star Iq = -Iq := by ext <;> simp [Iq]
  refine Prod.ext ?_ ?_ <;> ext <;>
    simp [stepQ, omul, rotE, GE, mvE, Iq, Quaternion.coe_mul_eq_smul, Quaternion.mul_coe_eq_smul] <;>
    ring

/-- **On the lattice**: one step of `dwellStep` on a plane wave is the quaternion step on its
amplitudes. -/
theorem dwellStep_is_stepQ (μ θ : ℝ) (p : Fin 3 → ℝ) (Ψ : Amp) :
    dwellStep (fun _ => μ) (fun _ => θ) (pw p Ψ.1, pw p Ψ.2) =
      (pw p (omul (stepQ μ θ) (omul (weyl p, 0) Ψ)).1,
       pw p (omul (stepQ μ θ) (omul (weyl p, 0) Ψ)).2) := by
  rw [dwellStep_pw, stepE_is_stepQ]

/-! ## Which steps keep the hands apart -/

lemma step_on_first (μ θ : ℝ) (w P : ℍ[ℝ]) :
    (stepE μ θ w (P, 0)).2 = w * P * (stepQ μ θ).2 := by
  rw [stepE_is_stepQ]; simp [omul]

lemma step_on_second (μ θ : ℝ) (w M : ℍ[ℝ]) :
    (stepE μ θ w (0, M)).1 = -(star w * M * star (stepQ μ θ).2) := by
  rw [stepE_is_stepQ]; simp [omul]

/-- **`step_keeps_hands_iff` for the Lean's own step.** For any move `w ≠ 0`, one step sends every
state on the first hand to the first hand and every state on the second hand to the second hand
exactly when `sin μ = 0` and `sin θ = 0`. -/
theorem stepE_keeps_hands_iff (μ θ : ℝ) (w : ℍ[ℝ]) (hw : w ≠ 0) :
    ((∀ P : ℍ[ℝ], (stepE μ θ w (P, 0)).2 = 0) ∧ (∀ M : ℍ[ℝ], (stepE μ θ w (0, M)).1 = 0))
      ↔ (Real.sin μ = 0 ∧ Real.sin θ = 0) := by
  rw [← step_keeps_hands_iff]
  have hn : normSq w ≠ 0 := by rwa [Ne, Quaternion.normSq_eq_zero]
  constructor
  · rintro ⟨h, -⟩
    have e := h (star w)
    rw [step_on_first, self_mul_star, Quaternion.coe_mul_eq_smul] at e
    exact (smul_eq_zero.mp e).resolve_left hn
  · intro h
    refine ⟨fun P => ?_, fun M => ?_⟩
    · rw [step_on_first, h, mul_zero]
    · rw [step_on_second, h, star_zero, mul_zero, neg_zero]

lemma pw_eq_zero_iff (p : Fin 3 → ℝ) (χ : ℍ[ℝ]) : pw p χ = 0 ↔ χ = 0 := by
  constructor
  · intro h
    have e := congrFun h 0
    simp [pw, dotp, cexp] at e
    rcases e with e | e
    · exact e
    · have := congrArg (fun z : ℍ[ℝ] => z.re) e
      simp at this
  · rintro rfl
    funext n; simp [pw]

lemma weyl_ne_zero (p : Fin 3 → ℝ) : weyl p ≠ 0 := by
  intro h
  have := weyl_normSq p
  rw [h, map_zero] at this
  exact zero_ne_one this

/-- **On the lattice**: at every momentum `p`, one step keeps a plane wave on one hand on that
hand, for every amplitude, exactly when `sin μ = 0` and `sin θ = 0`. -/
theorem dwellStep_keeps_hands_iff (μ θ : ℝ) (p : Fin 3 → ℝ) :
    ((∀ P : ℍ[ℝ], (dwellStep (fun _ => μ) (fun _ => θ) (pw p P, pw p 0)).2 = 0) ∧
     (∀ M : ℍ[ℝ], (dwellStep (fun _ => μ) (fun _ => θ) (pw p 0, pw p M)).1 = 0))
      ↔ (Real.sin μ = 0 ∧ Real.sin θ = 0) := by
  rw [← stepE_keeps_hands_iff μ θ (weyl p) (weyl_ne_zero p)]
  have e1 : ∀ P : ℍ[ℝ], (dwellStep (fun _ => μ) (fun _ => θ) (pw p P, pw p 0)).2
      = pw p (stepE μ θ (weyl p) (P, 0)).2 := fun P => by
    have := dwellStep_pw μ θ p (P, 0)
    exact congrArg Prod.snd this
  have e2 : ∀ M : ℍ[ℝ], (dwellStep (fun _ => μ) (fun _ => θ) (pw p 0, pw p M)).1
      = pw p (stepE μ θ (weyl p) (0, M)).1 := fun M => by
    have := dwellStep_pw μ θ p (0, M)
    exact congrArg Prod.fst this
  simp only [e1, e2, pw_eq_zero_iff]

/-! ## The paper's pair of steps, `+θ` then `−θ` -/

/-- **What the pair of steps turns from the first hand into the second.** With `c = cos θ cos μ`
and `q± = (stepQ μ (±θ)).2`: `(twoE μ θ w (P, 0)).2 = c·(|w|²·P·q₊ + w·w·P·q₋)`. -/
theorem twoE_mixing (μ θ : ℝ) (w P : ℍ[ℝ]) :
    (twoE μ θ w (P, 0)).2 = (Real.cos θ * Real.cos μ) •
      ((normSq w) • (P * (stepQ μ θ).2) + w * w * P * (stepQ μ (-θ)).2) := by
  have e : twoE μ θ w (P, 0) = stepE μ (-θ) w (stepE μ θ w (P, 0)) := rfl
  rw [e, stepE_is_stepQ, stepE_is_stepQ]
  simp only [omul, stepQ, Real.cos_neg, Real.sin_neg]
  ext <;> simp [Quaternion.normSq_def', Iq, Quaternion.coe_mul_eq_smul, Quaternion.mul_coe_eq_smul] <;> ring

/-- **At rest the pair keeps the hands apart exactly when `cos² θ·cos μ·sin μ = 0`.** -/
theorem twoE_rest_keeps_iff (μ θ : ℝ) :
    (∀ P : ℍ[ℝ], (twoE μ θ 1 (P, 0)).2 = 0) ↔ Real.cos θ ^ 2 * Real.cos μ * Real.sin μ = 0 := by
  have key : ∀ P : ℍ[ℝ], (twoE μ θ 1 (P, 0)).2
      = (2 * (Real.cos θ ^ 2 * Real.cos μ * Real.sin μ)) • P := fun P => by
    rw [twoE_mixing]
    ext <;> simp [stepQ, Iq, Quaternion.mul_coe_eq_smul] <;> ring
  constructor
  · intro h
    have e := h 1
    rw [key] at e
    have e2 := congrArg (fun z : ℍ[ℝ] => z.re) e
    simp at e2
    rcases e2 with (h | h) | h <;> simp [h]
  · intro h P
    rw [key, h, mul_zero, zero_smul]

/-- **The ruler's mixing cancels over the pair at rest, and only at rest.** With `μ = 0` and
`θ = π/4`: one step mixes the hands (`sin θ ≠ 0`); the pair `±θ` does not mix them at rest;
at the momentum `p = (−π/2, 0, 0)` (`weyl p = i`) the pair sends `(1, 0)` to a second hand `i`.
The name says more than is proven: this is one case at rest and one counterexample; the condition
at every momentum is by hand. -/
theorem ruler_cancels_only_at_rest :
    Real.sin (Real.pi / 4) ≠ 0 ∧
    (∀ P : ℍ[ℝ], (twoE 0 (Real.pi / 4) 1 (P, 0)).2 = 0) ∧
    weyl ![-(Real.pi / 2), 0, 0] = Iq ∧
    (twoE 0 (Real.pi / 4) Iq (1, 0)).2 = Iq := by
  have hs : Real.sin (Real.pi / 4) = Real.sqrt 2 / 2 := Real.sin_pi_div_four
  have hc : Real.cos (Real.pi / 4) = Real.sqrt 2 / 2 := Real.cos_pi_div_four
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hs]; positivity
  · rw [twoE_rest_keeps_iff]; simp
  · ext <;> simp [weyl, qx, qy, qz, Iq]
  · rw [twoE_mixing]
    ext <;> simp [stepQ, Iq, hs, hc, Quaternion.normSq_def']
    all_goals nlinarith [h2]

end

end TopDown.Chi.StepQIsStepE
