import TopDown.Body.MassAngleKnot

/-!
# The ruler in a body's step: light at clock over ruler and a fixed sum of squares through no (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** WAL-137
**Shows:**
- `quarter_wave_light`: if a step's law `sin² E = S² cos² k + c² sin² k` (`MassAngleKnot.lawSq`) holds at the quarter-turn wave with a real phase `E`, then `c² ≤ 1`. Nothing about a line or a lattice is used: only the law's form at that wave.
- `top_is_flat`: any `F` with `F ≤ 1` everywhere, `F 0 = 1`, and a slope `d` at `0`, has `d = 0`.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Body.RulerInStep

open Real Set

/-- Clock over ruler as in `MassAngleKnot`. -/
noncomputable def clockOverRuler (U : ℝ) : ℝ := (1 - U / 2) / (1 + U / 2) ^ 3

/-- **Light is at most one** at a quarter-turn wave, for any step whose law has that form there. -/
theorem quarter_wave_light (S c E : ℝ)
    (h : sin E ^ 2 = TopDown.Body.MassAngleKnot.lawSq S c (π / 2)) : c ^ 2 ≤ 1 := by
  unfold TopDown.Body.MassAngleKnot.lawSq at h
  rw [cos_pi_div_two, sin_pi_div_two] at h
  have := sin_sq_le_one E
  nlinarith

/-- **A highest point is flat.** -/
theorem top_is_flat (F : ℝ → ℝ) (d : ℝ) (hle : ∀ U, F U ≤ 1) (h0 : F 0 = 1)
    (hd : HasDerivAt F d 0) : d = 0 := by
  have hmax : IsLocalMax F 0 :=
    Filter.Eventually.of_forall (fun U => by rw [h0]; exact hle U)
  exact hmax.hasDerivAt_eq_zero hd

/-- **No light speed at most one, with a slope at no field, follows a target with a slope.** -/
theorem no_smooth_light (g : ℝ → ℝ) (s : ℝ) (hg0 : g 0 = 1) (hs : s ≠ 0)
    (hg : HasDerivWithinAt g s (Ici 0) 0) :
    ¬ ∃ (F : ℝ → ℝ) (d : ℝ), (∀ U, F U ≤ 1) ∧ (∀ U, 0 ≤ U → F U = g U) ∧ HasDerivAt F d 0 := by
  rintro ⟨F, d, hle, hFg, hd⟩
  have hF0 : F 0 = 1 := by rw [hFg 0 le_rfl, hg0]
  have d0 : d = 0 := top_is_flat F d hle hF0 hd
  have hgF : HasDerivWithinAt F s (Ici 0) 0 :=
    hg.congr (fun U hU => hFg U hU) (hFg 0 le_rfl)
  have : d = s := (uniqueDiffWithinAt_Ici 0).eq_deriv _ hd.hasDerivWithinAt hgF
  exact hs (this ▸ d0)

/-- **Light at clock over ruler cannot be carried smoothly through no field.** -/
theorem no_smooth_ruler :
    ¬ ∃ (F : ℝ → ℝ) (d : ℝ), (∀ U, F U ≤ 1) ∧ (∀ U, 0 ≤ U → F U = clockOverRuler U ^ 2) ∧
      HasDerivAt F d 0 := by
  have h := TopDown.Body.MassAngleKnot.ruler_sq_slope
  exact no_smooth_light (fun U => clockOverRuler U ^ 2) (-4)
    (by unfold clockOverRuler; norm_num) (by norm_num) h.hasDerivWithinAt

/-- The clock squared, `((1 − U/2)/(1 + U/2))²`, has slope `−2` at no field. -/
theorem clock_sq_slope :
    HasDerivAt (fun U : ℝ => ((1 - U / 2) / (1 + U / 2)) ^ 2) (-2) 0 := by
  have hid : HasDerivAt (fun u : ℝ => u / 2) (1 / 2) 0 := (hasDerivAt_id 0).div_const 2
  have hp : HasDerivAt (fun u : ℝ => 1 + u / 2) (1 / 2) 0 := hid.const_add 1
  have hq : HasDerivAt (fun u : ℝ => 1 - u / 2) (-(1 / 2)) 0 := hid.const_sub 1
  have hg := (hq.div hp (by norm_num)).pow 2
  convert hg using 1
  norm_num

/-- **The clock alone clashes too**: light slowed by `N` cannot be carried smoothly either. -/
theorem no_smooth_clock :
    ¬ ∃ (F : ℝ → ℝ) (d : ℝ), (∀ U, F U ≤ 1) ∧
      (∀ U, 0 ≤ U → F U = ((1 - U / 2) / (1 + U / 2)) ^ 2) ∧ HasDerivAt F d 0 :=
  no_smooth_light _ (-2) (by norm_num) (by norm_num) clock_sq_slope.hasDerivWithinAt

/-- **Two turns in turn are the two-angle step**: rest sine `sin((a+b)/2)`, light `cos((a−b)/2)`. -/
theorem two_turns_forced (a b k : ℝ) :
    cos a * cos b * cos (2 * k) - sin a * sin b =
      1 - 2 * TopDown.Body.MassAngleKnot.lawSq (sin ((a + b) / 2)) (cos ((a - b) / 2)) k := by
  have h := TopDown.Body.MassAngleKnot.traceB_law ((a + b) / 2) ((a - b) / 2) k
  unfold TopDown.Body.MassAngleKnot.traceB at h
  have e1 : (a + b) / 2 + (a - b) / 2 = a := by ring
  have e2 : (a + b) / 2 - (a - b) / 2 = b := by ring
  rw [e1, e2] at h
  exact h

/-- **Two turns with a slope in the field cannot carry light at `N/L`** on `U ≥ 0`. -/
theorem two_turns_not_smooth (a b : ℝ → ℝ) (da db : ℝ)
    (ha : HasDerivAt a da 0) (hb : HasDerivAt b db 0) :
    ¬ (∀ U, 0 ≤ U → cos ((a U - b U) / 2) ^ 2 = clockOverRuler U ^ 2) := by
  intro h
  apply no_smooth_ruler
  have hh : HasDerivAt (fun U => (a U - b U) / 2) ((da - db) / 2) 0 := (ha.sub hb).div_const 2
  refine ⟨fun U => cos ((a U - b U) / 2) ^ 2, _, fun U => ?_, h, (hh.cos.pow 2)⟩
  have := cos_sq_le_one ((a U - b U) / 2)
  simpa using this

/-- **Below no field light at `N/L` asks more than one**: `(N/L)² > 1`, against `c² ≤ 1`. -/
theorem below_nothing_clash (U c : ℝ) (h0 : -2 < U) (h1 : U < 0) (hc : c ^ 2 ≤ 1) :
    c ^ 2 ≠ clockOverRuler U ^ 2 := by
  have h := TopDown.Body.MassAngleKnot.no_ruler_angle_below U h0 h1
  unfold clockOverRuler
  intro he
  nlinarith

end TopDown.Body.RulerInStep
