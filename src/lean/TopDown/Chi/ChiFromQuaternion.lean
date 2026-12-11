import TopDown.Dynamics.Body.SteadyStepLaw
import TopDown.Rule.FourLinks
import TopDown.Chi.ManyChi

/-!
# A χ is a quaternion; its square is the four numbers (t; x) (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOT-102, BOT-103
**Shows:**
- Formalises top-down statements including meet_is_re_mul, det_is_re_sq, star_toQ, squares_with_conj, rounds_twice, tick_in_rounds.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Chi.ChiFromQuaternion

open Quaternion TopDown.Dynamics.Body.MassLaw TopDown.Chi.ManyChi TopDown.Rule.FourLinks

noncomputable section

/-! ## A χ's four numbers as a quaternion -/

/-- The four numbers `(t; x⃗)` of a χ as a quaternion: `t` real, `x⃗` along `i`, `j`, `k`. -/
def toQ (t : ℝ) (x : Fin 3 → ℝ) : ℍ[ℝ] := ⟨t, x 0, x 1, x 2⟩

/-- **The meeting is the real part of the product.** -/
theorem meet_is_re_mul (ta tb : ℝ) (xa xb : Fin 3 → ℝ) :
    mink ta xa tb xb = (toQ ta xa * toQ tb xb).re := by
  simp [mink, toQ, dot]
  ring

/-- **The determinant is the real part of the square.** -/
theorem det_is_re_sq (t : ℝ) (x : Fin 3 → ℝ) : det4 t x = (toQ t x * toQ t x).re := by
  simp [det4, toQ, dot]
  ring

/-- **The conjugate: time keeps, space flips.** -/
theorem star_toQ (t : ℝ) (x : Fin 3 → ℝ) : star (toQ t x) = toQ t (fun i => -x i) := by
  ext <;> simp [toQ]

/-- **The plain sum of squares is with the conjugate.** -/
theorem squares_with_conj (ta tb : ℝ) (xa xb : Fin 3 → ℝ) :
    ta * tb + dot xa xb = (toQ ta xa * star (toQ tb xb)).re := by
  simp [toQ, dot]
  ring

/-! ## The tick of a place, read after the two rounds -/

/-- Four wires read as a quaternion. -/
def ofFour (y : Four ℝ) : ℍ[ℝ] := ⟨y.1, y.2.1, y.2.2.1, y.2.2.2⟩

/-- **The two rounds done twice** (in the other order) are four times what went in. -/
theorem rounds_twice (x : Four ℝ) :
    round2 (round1 (round1 (round2 x))) = (4 * x.1, 4 * x.2.1, 4 * x.2.2.1, 4 * x.2.2.2) := by
  simp only [round1, round2, meet, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-- **The tick read after the rounds.** With real turns `a` (sum) and `b` (differences) and
`q` the four wires after the two rounds, the tick read the same way is
`4·((a+b)/2·q + (a−b)/2·q̄)`. -/
theorem tick_in_rounds (a b : ℝ) (x : Four ℝ) :
    ofFour (round2 (round1 (tick a b x)))
      = (4 : ℝ) • (((a + b) / 2) • ofFour (round2 (round1 x))
          + ((a - b) / 2) • star (ofFour (round2 (round1 x)))) := by
  ext <;> simp [ofFour, tick, round1, round2, turn, meet] <;> ring

/-- **The field's tick is the conjugate**: the sum keeps, the three differences flip. -/
theorem field_tick_is_conj (x : Four ℝ) :
    ofFour (round2 (round1 (tick 1 (-1) x))) = (4 : ℝ) • star (ofFour (round2 (round1 x))) := by
  rw [tick_in_rounds]
  norm_num

/-! ## Which part of the body's step turns one half into the other -/

/-- **Each half stays on its own exactly when the second quaternion of `Q` is nothing.** -/
theorem keeps_hands_iff (Q : ℍ[ℝ] × ℍ[ℝ]) :
    ((∀ P : ℍ[ℝ], (omul Q (P, 0)).2 = 0) ∧ (∀ M : ℍ[ℝ], (omul Q (0, M)).1 = 0)) ↔ Q.2 = 0 := by
  constructor
  · rintro ⟨h, -⟩
    have := h 1
    simpa [omul] using this
  · intro h
    refine ⟨fun P => ?_, fun M => ?_⟩ <;> simp [omul, h]

/-- The step's steady octonion (the paper's step): `cos θ cos μ + cos θ sin μ·ℓ + sin θ·iℓ`. -/
def stepQ (μ θ : ℝ) : ℍ[ℝ] × ℍ[ℝ] :=
  ((Real.cos θ * Real.cos μ : ℝ), ((Real.cos θ * Real.sin μ : ℝ) : ℍ[ℝ]) + Real.sin θ • TopDown.Dynamics.Body.DiracWalk.Iq)

/-- **The step keeps the halves apart exactly when there is no mass and no ruler**:
`sin μ = 0` and `sin θ = 0`. -/
theorem step_keeps_hands_iff (μ θ : ℝ) :
    (stepQ μ θ).2 = 0 ↔ (Real.sin μ = 0 ∧ Real.sin θ = 0) := by
  constructor
  · intro h
    have h1 := congrArg (fun z : ℍ[ℝ] => z.re) h
    have h2 := congrArg (fun z : ℍ[ℝ] => z.imI) h
    simp [stepQ, TopDown.Dynamics.Body.DiracWalk.Iq] at h1 h2
    have hc : Real.cos θ ≠ 0 := by
      intro hc
      have := Real.sin_sq_add_cos_sq θ
      rw [hc, h2] at this
      norm_num at this
    rcases h1 with h1 | h1
    · exact absurd h1 hc
    · exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    ext <;> simp [stepQ, TopDown.Dynamics.Body.DiracWalk.Iq, h1, h2]

/-! ## One half of the body is a χ; its square -/

/-- The direction made from a quaternion: `q·i·q̄`. -/
def dirOf (q : ℍ[ℝ]) : Fin 3 → ℝ :=
  fun n => ![(q * TopDown.Dynamics.Body.DiracWalk.Iq * star q).imI, (q * TopDown.Dynamics.Body.DiracWalk.Iq * star q).imJ,
    (q * TopDown.Dynamics.Body.DiracWalk.Iq * star q).imK] n

/-- **The square of one χ has nothing for its determinant**: `(|q|²; q·i·q̄)`. -/
theorem one_hand_null (q : ℍ[ℝ]) : det4 (normSq q) (dirOf q) = 0 := by
  simp [det4, dot, dirOf, TopDown.Dynamics.Body.DiracWalk.Iq, Quaternion.normSq_def']
  ring

/-- **It does not see the wave's phase**: `q` and `q·e^{iφ}` give the same square. -/
theorem one_hand_phase_free (q : ℍ[ℝ]) (φ : ℝ) :
    normSq (q * TopDown.Dynamics.Body.DiracWalk.cexp φ) = normSq q ∧ dirOf (q * TopDown.Dynamics.Body.DiracWalk.cexp φ) = dirOf q := by
  have hs := Real.sin_sq_add_cos_sq φ
  constructor
  · rw [map_mul]
    simp [TopDown.Dynamics.Body.DiracWalk.cexp, Quaternion.normSq_def']
  · funext n
    fin_cases n
    · simp [dirOf, TopDown.Dynamics.Body.DiracWalk.cexp, TopDown.Dynamics.Body.DiracWalk.Iq]
      linear_combination (q.re ^ 2 + q.imI ^ 2 - q.imJ ^ 2 - q.imK ^ 2) * hs
    · simp [dirOf, TopDown.Dynamics.Body.DiracWalk.cexp, TopDown.Dynamics.Body.DiracWalk.Iq]
      linear_combination (2 * (q.imI * q.imJ + q.re * q.imK)) * hs
    · simp [dirOf, TopDown.Dynamics.Body.DiracWalk.cexp, TopDown.Dynamics.Body.DiracWalk.Iq]
      linear_combination (2 * (q.imI * q.imK - q.re * q.imJ)) * hs

/-- **The squares of the two halves meet with twice the square of the `j`, `k` part of `P̄·M`.** -/
theorem hands_meet (P M : ℍ[ℝ]) :
    mink (normSq P) (dirOf P) (normSq M) (dirOf M)
      = 2 * ((star P * M).imJ ^ 2 + (star P * M).imK ^ 2) := by
  simp [mink, dot, dirOf, TopDown.Dynamics.Body.DiracWalk.Iq, Quaternion.normSq_def']
  ring

/-- **The square of the pair** (the sum of the two squares) has determinant four times that square. -/
theorem pair_det (P M : ℍ[ℝ]) :
    det4 (normSq P + normSq M) (fun n => dirOf P n + dirOf M n)
      = 4 * ((star P * M).imJ ^ 2 + (star P * M).imK ^ 2) := by
  simp [det4, dot, dirOf, TopDown.Dynamics.Body.DiracWalk.Iq, Quaternion.normSq_def']
  ring

end

end TopDown.Chi.ChiFromQuaternion
