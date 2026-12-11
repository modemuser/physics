import TopDown.Chi.ChiFromQuaternion
import TopDown.Horizon.OnesAndZeros
import TopDown.Rule.Bottom

/-!
# A mark needs a meeting (QUA-096): what a turn keeps, what an event shows, and which "meeting" (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** QUA-097, QUA-098, QUA-099
**Shows:**
- A turn and the squares.
- `turn_keeps_square`, `keeps_square_iff_unit` (one complex wire): multiplying a wire by `u` keeps its square for every amount exactly when `|u|² = 1`. (Real wires: `Bottom.one wire only flips`.)
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Quantum.MarkNeedsMeeting

open ComplexConjugate Quaternion

noncomputable section

/-! ## 1. A turn keeps the square of its wire -/

/-- **A turn of norm one keeps the wire's square.** -/
theorem turn_keeps_square (u z : ℂ) (hu : Complex.normSq u = 1) :
    Complex.normSq (u * z) = Complex.normSq z := by
  rw [map_mul, hu, one_mul]

/-- **Exactly the turns of norm one keep every square.** -/
theorem keeps_square_iff_unit (u : ℂ) :
    (∀ z : ℂ, Complex.normSq (u * z) = Complex.normSq z) ↔ Complex.normSq u = 1 := by
  constructor
  · intro h
    simpa using h 1
  · intro hu z
    exact turn_keeps_square u z hu

/-- **A quaternion χ turned on either side by a unit keeps its square.** -/
theorem qturn_keeps_square (u q : ℍ[ℝ]) (hu : Quaternion.normSq u = 1) :
    Quaternion.normSq (u * q) = Quaternion.normSq q ∧
      Quaternion.normSq (q * u) = Quaternion.normSq q := by
  constructor <;> simp [map_mul, hu]

/-- **Exactly the units keep every χ's square** (left side; the right side is the same). -/
theorem qkeeps_square_iff_unit (u : ℍ[ℝ]) :
    (∀ q : ℍ[ℝ], Quaternion.normSq (u * q) = Quaternion.normSq q) ↔ Quaternion.normSq u = 1 := by
  constructor
  · intro h
    simpa using h 1
  · intro hu q
    exact (qturn_keeps_square u q hu).1

/-- **Only single-wire turns keep each wire's own square.** A linear step on two complex wires
keeps each output's square equal to its own input's, for every input, exactly when it does not
mix the wires and turns each by norm one. -/
theorem keeps_each_square_iff (a b c d : ℂ) :
    (∀ x y : ℂ, Complex.normSq (a * x + b * y) = Complex.normSq x ∧
        Complex.normSq (c * x + d * y) = Complex.normSq y) ↔
      (b = 0 ∧ c = 0 ∧ Complex.normSq a = 1 ∧ Complex.normSq d = 1) := by
  constructor
  · intro h
    have h1 := h 0 1
    have h2 := h 1 0
    simp at h1 h2
    exact ⟨h1.1, h2.2, h2.1, h1.2⟩
  · rintro ⟨hb, hc, ha, hd⟩ x y
    subst hb hc
    simp [map_mul, ha, hd]

/-- **Whatever is fed by the wires' squares is unchanged by turns of norm one.** -/
theorem turns_keep_what_squares_feed {ι X : Type*} (F : (ι → ℝ) → X) (u z : ι → ℂ)
    (hu : ∀ i, Complex.normSq (u i) = 1) :
    F (fun i => Complex.normSq (u i * z i)) = F (fun i => Complex.normSq (z i)) := by
  congr 1
  funext i
  exact turn_keeps_square _ _ (hu i)

/-- **The carry stream fed by a wire's square is unchanged by turns of norm one** (a turn may
differ from tick to tick). -/
theorem turns_keep_carry (u z : ℕ → ℂ) (hu : ∀ t, Complex.normSq (u t) = 1) (c₀ : ℝ) :
    TopDown.Horizon.OnesAndZeros.carry (fun t => Complex.normSq (u t * z t)) c₀ =
      TopDown.Horizon.OnesAndZeros.carry (fun t => Complex.normSq (z t)) c₀ :=
  turns_keep_what_squares_feed (fun a => TopDown.Horizon.OnesAndZeros.carry a c₀) u z hu

/-! ## 2. The event of two and its cross term -/

/-- **The sum's square less the difference's is four times the cross term.** -/
theorem event_cross (x y : ℂ) :
    Complex.normSq (x + y) - Complex.normSq (x - y) = 4 * (x * conj y).re := by
  rw [Complex.normSq_add, Complex.normSq_sub]
  ring

/-- **Together they are twice the two squares.** -/
theorem event_total (x y : ℂ) :
    Complex.normSq (x + y) + Complex.normSq (x - y) = 2 * (Complex.normSq x + Complex.normSq y) := by
  rw [Complex.normSq_add, Complex.normSq_sub]
  ring

/-- **The same for quaternion χ: the cross term is `Re(p·q̄)`.** -/
theorem qevent_cross (p q : ℍ[ℝ]) :
    Quaternion.normSq (p + q) - Quaternion.normSq (p - q) = 4 * (p * star q).re := by
  simp only [Quaternion.normSq_def', Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star,
    Quaternion.imJ_star, Quaternion.imK_star, Quaternion.re_add, Quaternion.imI_add,
    Quaternion.imJ_add, Quaternion.imK_add, Quaternion.re_sub, Quaternion.imI_sub,
    Quaternion.imJ_sub, Quaternion.imK_sub]
  ring

theorem qevent_total (p q : ℍ[ℝ]) :
    Quaternion.normSq (p + q) + Quaternion.normSq (p - q) =
      2 * (Quaternion.normSq p + Quaternion.normSq q) := by
  simp only [Quaternion.normSq_def', Quaternion.re_add, Quaternion.imI_add,
    Quaternion.imJ_add, Quaternion.imK_add, Quaternion.re_sub, Quaternion.imI_sub,
    Quaternion.imJ_sub, Quaternion.imK_sub]
  ring

/-- **One amount alone: the two outputs are equal, whatever turns stand on the inputs.** -/
theorem alone_halves (x u v : ℂ) (hu : Complex.normSq u = 1) :
    Complex.normSq (u * x + v * 0) = Complex.normSq x ∧
      Complex.normSq (u * x - v * 0) = Complex.normSq x := by
  simp [map_mul, hu]

/-- **An event's output is blind to every turn on one input exactly when one input is nothing.** -/
theorem blind_to_turns_iff (x y : ℂ) :
    (∀ u : ℂ, Complex.normSq u = 1 → Complex.normSq (x + u * y) = Complex.normSq (x + y)) ↔
      (x = 0 ∨ y = 0) := by
  constructor
  · intro h
    have h1 := h (-1) (by simp)
    have h2 := h Complex.I (by simp)
    have hre : (x * conj y).re = 0 := by
      have e1 := Complex.normSq_add x ((-1) * y)
      have e2 := Complex.normSq_add x y
      have e3 : Complex.normSq ((-1 : ℂ) * y) = Complex.normSq y := by simp
      have e4 : (x * conj ((-1 : ℂ) * y)).re = -(x * conj y).re := by simp
      linarith
    have him : (x * conj y).im = 0 := by
      have e1 := Complex.normSq_add x (Complex.I * y)
      have e2 := Complex.normSq_add x y
      have e3 : Complex.normSq (Complex.I * y) = Complex.normSq y := by simp
      have e4 : (x * conj (Complex.I * y)).re = (x * conj y).im := by
        simp [Complex.mul_re, Complex.mul_im]
        ring
      linarith
    have h0 : x * conj y = 0 := Complex.ext hre him
    rcases mul_eq_zero.mp h0 with hx | hy
    · exact Or.inl hx
    · right; simpa using hy
  · rintro (hx | hy) u hu
    · subst hx; simp [map_mul, hu]
    · subst hy; simp

/-- **One amount split, turned on one arm, met again, sees the turn.** First event on `(z, 0)`,
then `u` on the difference's arm, then the event again: the sum's square is `|z|²·(2 + 2·Re u)`
when `|u|² = 1`. -/
theorem one_amount_split_meets_itself (z u : ℂ) (hu : Complex.normSq u = 1) :
    let p := TopDown.Rule.FourLinks.meet (z, (0 : ℂ))
    Complex.normSq (TopDown.Rule.FourLinks.meet (p.1, u * p.2)).1 = Complex.normSq z * (2 + 2 * u.re) := by
  simp only [TopDown.Rule.FourLinks.meet, add_zero, sub_zero]
  have : z + u * z = (1 + u) * z := by ring
  rw [this, map_mul, Complex.normSq_add, hu]
  simp
  ring

/-- **One amount through a place of four links**: its own wire gets `(a + 3b)·z`, every other
wire `(a − b)·z` (the tick four times over, as `FourLinks.tick`). -/
theorem one_amount_through_place (a b z : ℂ) :
    TopDown.Rule.FourLinks.tick a b (z, 0, 0, 0) = ((a + 3 * b) * z, (a - b) * z, (a - b) * z, (a - b) * z) := by
  rw [TopDown.Rule.FourLinks.tick_is_rule]
  simp only [TopDown.Rule.FourLinks.total, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-- **Where one amount goes at a place depends on the place's turns**: with `|a| = |b| = 1`, its
own wire's square is `(10 + 6·Re(a·b̄))·|z|²`, each other wire's `(2 − 2·Re(a·b̄))·|z|²`. -/
theorem one_amount_shares (a b z : ℂ) (ha : Complex.normSq a = 1) (hb : Complex.normSq b = 1) :
    Complex.normSq ((a + 3 * b) * z) = (10 + 6 * (a * conj b).re) * Complex.normSq z ∧
      Complex.normSq ((a - b) * z) = (2 - 2 * (a * conj b).re) * Complex.normSq z := by
  have h3 : Complex.normSq (3 * b) = 9 := by
    rw [map_mul, hb]; simp; norm_num
  have hc : (a * conj (3 * b)).re = 3 * (a * conj b).re := by
    simp [Complex.mul_re]; ring
  constructor
  · rw [map_mul, Complex.normSq_add, ha, h3, hc]; ring
  · rw [map_mul, Complex.normSq_sub, ha, hb]; ring

/-- The four squares out add to sixteen times the square in. -/
theorem one_amount_total (r : ℝ) : (10 + 6 * r) + 3 * (2 - 2 * r) = 16 := by ring

/-- **A turn on the amount before the place changes no output square.** -/
theorem turn_before_place_unseen (a b z u : ℂ) (hu : Complex.normSq u = 1) :
    Complex.normSq ((a + 3 * b) * (u * z)) = Complex.normSq ((a + 3 * b) * z) ∧
      Complex.normSq ((a - b) * (u * z)) = Complex.normSq ((a - b) * z) := by
  simp [map_mul, hu]

/-! ## 3. Which product; the map's meeting against the cross term -/

open TopDown.Chi.ChiFromQuaternion TopDown.Chi.ManyChi

/-- **The cross term is the product with the conjugate, from either side.** -/
theorem cross_is_conj_product (p q : ℍ[ℝ]) : (p * star q).re = (star p * q).re := by
  simp only [Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
    Quaternion.imK_star]
  ring

/-- **It is not the plain product** (`p = q = i`: one against minus one). -/
theorem cross_not_plain_product :
    ∃ p q : ℍ[ℝ], (p * star q).re ≠ (p * q).re := by
  refine ⟨⟨0, 1, 0, 0⟩, ⟨0, 1, 0, 0⟩, ?_⟩
  simp
  norm_num

/-- **The cross term and the map's meeting share one whole**: with `c = P̄·M`,
`(Re c)² + c_i² + meeting/2 = |P|²·|M|²`. -/
theorem cross_and_meeting (P M : ℍ[ℝ]) :
    (star P * M).re ^ 2 + (star P * M).imI ^ 2
        + mink (Quaternion.normSq P) (dirOf P) (Quaternion.normSq M) (dirOf M) / 2
      = Quaternion.normSq P * Quaternion.normSq M := by
  rw [hands_meet]
  have h : Quaternion.normSq (star P * M) = Quaternion.normSq P * Quaternion.normSq M := by
    rw [map_mul, Quaternion.normSq_star]
  rw [Quaternion.normSq_def'] at h
  linarith

/-- **One χ's meeting with itself is nothing** (`one_hand_null`, as a meeting). -/
theorem self_meeting_nothing (P : ℍ[ℝ]) :
    mink (Quaternion.normSq P) (dirOf P) (Quaternion.normSq P) (dirOf P) = 0 := by
  have := one_hand_null P
  simpa [det4, mink, sq] using this

/-- **One χ's cross term with itself is its whole square.** -/
theorem self_cross_full (P : ℍ[ℝ]) : (star P * P).re = Quaternion.normSq P := by
  simp only [Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
    Quaternion.imK_star, Quaternion.normSq_def']
  ring

/-- **A phase on one χ leaves the map's meeting of the two as it was.** -/
theorem meeting_phase_blind (P M : ℍ[ℝ]) (φ : ℝ) :
    mink (Quaternion.normSq P) (dirOf P) (Quaternion.normSq (M * TopDown.Dynamics.Body.DiracWalk.cexp φ))
        (dirOf (M * TopDown.Dynamics.Body.DiracWalk.cexp φ))
      = mink (Quaternion.normSq P) (dirOf P) (Quaternion.normSq M) (dirOf M) := by
  obtain ⟨h1, h2⟩ := one_hand_phase_free M φ
  rw [h1, h2]

/-- **The same phase turns the cross term**: `cos φ·Re c − sin φ·c_i`, `c = P̄·M`. -/
theorem cross_sees_phase (P M : ℍ[ℝ]) (φ : ℝ) :
    (star P * (M * TopDown.Dynamics.Body.DiracWalk.cexp φ)).re
      = Real.cos φ * (star P * M).re - Real.sin φ * (star P * M).imI := by
  rw [← mul_assoc]
  simp [TopDown.Dynamics.Body.DiracWalk.cexp]
  ring

/-- **Two χ turned on the left by `u` and `v` meet through `ū·v` alone.** -/
theorem meeting_relative_turn (u v P M : ℍ[ℝ]) :
    star (u * P) * (v * M) = star P * (star u * v) * M := by
  rw [star_mul]
  simp only [mul_assoc]

/-- **A left turn does change the meeting**: `P = M = 1`, `u = j`, `v = 1` give 2, against
nothing unturned. -/
theorem left_turn_changes_meeting :
    mink (Quaternion.normSq ((⟨0, 0, 1, 0⟩ : ℍ[ℝ]) * 1)) (dirOf ((⟨0, 0, 1, 0⟩ : ℍ[ℝ]) * 1))
        (Quaternion.normSq (1 : ℍ[ℝ])) (dirOf 1) = 2 ∧
      mink (Quaternion.normSq (1 : ℍ[ℝ])) (dirOf 1) (Quaternion.normSq (1 : ℍ[ℝ])) (dirOf 1) = 0 := by
  constructor
  · rw [hands_meet]
    simp
  · exact self_meeting_nothing 1

end

end TopDown.Quantum.MarkNeedsMeeting
