import Mathlib
import TopDown.Statics.Bodies.NewtonPotential
import TopDown.Charge.ChargedBody

/-!
# The statics of charge, from the bottom: two tables (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** MAT-004, MAT-010
**Shows:**
- Formalises top-down statements including two_tables_budget, neutral_tables_agree, clock_of_shares, readings_are_charged_solution, energy_two_clocks, newton_and_coulomb.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Charge.Coulomb

open TopDown.Statics.Rule.Schwarzschild TopDown.Statics.Rule.Defs TopDown.Statics.Rule.PairEvents TopDown.Statics.Rule.PairBridgeFromWalkers TopDown.Statics.Green.GreenFunction TopDown.Statics.Bodies.NewtonPotential

/-- **Two budgets.** Each table, obeying the lattice rule on its own, has ticks plus bits `2λ` in
every cell, so its two shares add to one. -/
theorem two_tables_budget {kp km : Z3 → ℝ} {lam : ℝ} {τp ηp τm ηm : Z3 → ℝ}
    (hp : BCCSteady kp lam τp ηp) (hm : BCCSteady km lam τm ηm) (hlam : lam ≠ 0) :
    ∀ x, (τp x + ηp x = 2 * lam ∧ τm x + ηm x = 2 * lam) ∧
      (τp x / (2 * lam) + ηp x / (2 * lam) = 1 ∧ τm x / (2 * lam) + ηm x / (2 * lam) = 1) := by
  intro x
  have h1 := bcc_total hp x
  have h2 := bcc_total hm x
  refine ⟨⟨h1, h2⟩, ?_, ?_⟩
  · rw [← add_div, h1]; field_simp
  · rw [← add_div, h2]; field_simp

/-- **No charge, the static paper.** Two tables with the same shares give the ruler `(2ω)²`, the
clock `α/ω` and no electric potential. -/
theorem neutral_tables_agree (α ω : ℝ) (_hsum : α + ω = 1) (_hω : ω ≠ 0) :
    (2 * ω) * (2 * ω) = (2 * ω) ^ 2 ∧ (α / ω + α / ω) / 2 = α / ω ∧ (α / ω - α / ω) / 2 = 0 := by
  refine ⟨by ring, by ring, by ring⟩

/-- A table's clock from its shares `(1 − u)/2`, `(1 + u)/2`. -/
lemma clock_of_shares (u : ℝ) (h : 1 + u ≠ 0) : ((1 - u) / 2) / ((1 + u) / 2) = (1 - u) / (1 + u) := by
  field_simp

/-- **The readings are the charged solution.** With shares `(1 ∓ u±)/2` and `u± = (M ± Q)/2r`,
the ruler, the mean clock and the half difference of the clocks are the exact field of one
charged body. -/
theorem readings_are_charged_solution (M Q r up um : ℝ) (hr : r ≠ 0)
    (h1 : 1 + up ≠ 0) (h2 : 1 + um ≠ 0)
    (hup : up = (M + Q) / (2 * r)) (hum : um = (M - Q) / (2 * r)) :
    (2 * ((1 + up) / 2)) * (2 * ((1 + um) / 2)) = 1 + M / r + (M ^ 2 - Q ^ 2) / (4 * r ^ 2) ∧
      (((1 - up) / 2) / ((1 + up) / 2) + ((1 - um) / 2) / ((1 + um) / 2)) / 2
        = (1 - up * um) / ((1 + up) * (1 + um)) ∧
      (((1 - um) / 2) / ((1 + um) / 2) - ((1 - up) / 2) / ((1 + up) / 2)) / 2
        = Q / (r * ((2 * ((1 + up) / 2)) * (2 * ((1 + um) / 2)))) := by
  have hL : (2 * ((1 + up) / 2)) * (2 * ((1 + um) / 2)) = (1 + up) * (1 + um) := by ring
  rw [clock_of_shares up h1, clock_of_shares um h2, hL]
  refine ⟨?_, (ChargedBody.rn_clock_mean up um h1 h2).symm,
    (ChargedBody.rn_potential M Q r up um hr h1 h2 hup hum).symm⟩
  rw [hup, hum]; exact ChargedBody.rn_ruler M Q r hr

/-- **The energy reads two clocks.** `m N + q Φ` is `(m − q)/2` times the plus clock plus
`(m + q)/2` times the minus clock. -/
theorem energy_two_clocks (m q Np Nm : ℝ) :
    m * ((Np + Nm) / 2) + q * ((Nm - Np) / 2) = (m - q) / 2 * Np + (m + q) / 2 * Nm :=
  ChargedBody.two_clocks_read m q Np Nm

/-- **Newton and Coulomb, exactly.** The energy is `m − (mM − qQ)/r` plus a remainder with a
factor `1/r²`, written out in full. -/
theorem newton_and_coulomb (m q M Q r up um : ℝ) (hr : r ≠ 0) (h1 : 1 + up ≠ 0) (h2 : 1 + um ≠ 0)
    (hup : up = (M + Q) / (2 * r)) (hum : um = (M - Q) / (2 * r)) :
    (m - q) / 2 * ((1 - up) / (1 + up)) + (m + q) / 2 * ((1 - um) / (1 + um))
      = m - (m * M - q * Q) / r
        + ((m - q) * (M + Q) ^ 2 * (1 + (M - Q) / (2 * r))
            + (m + q) * (M - Q) ^ 2 * (1 + (M + Q) / (2 * r)))
          / (4 * r ^ 2 * ((1 + up) * (1 + um))) := by
  rw [← hup, ← hum]
  have e1 : M + Q = 2 * r * up := by rw [hup]; field_simp
  have e2 : M - Q = 2 * r * um := by rw [hum]; field_simp
  have eM : M = r * (up + um) := by linarith
  have eQ : Q = r * (up - um) := by linarith
  rw [e1, e2, eM, eQ]
  field_simp
  ring

/-- **Like charges push, masses pull.** For charges of one sign the charge term `qQ/r` is
positive; for positive masses the mass term `−mM/r` is negative. -/
theorem like_charges_push (m q M Q r : ℝ) (hr : 0 < r) :
    (0 < q * Q → 0 < q * Q / r) ∧ (0 < m → 0 < M → -(m * M) / r < 0) := by
  refine ⟨fun h => div_pos h hr, fun hm hM => ?_⟩
  exact div_neg_of_neg_of_pos (by nlinarith [mul_pos hm hM]) hr

/-- **Balanced, no force.** With charge equal to mass, for the source and the test body alike,
the energy is `m` at every `r`: the minus table is flat and the body reads only it. -/
theorem balanced_no_force (m M r : ℝ) :
    (m - m) / 2 * ((1 - (M + M) / (2 * r)) / (1 + (M + M) / (2 * r)))
      + (m + m) / 2 * ((1 - (M - M) / (2 * r)) / (1 + (M - M) / (2 * r))) = m := by
  simp only [sub_self, zero_div, sub_zero, add_zero, div_one, zero_mul, zero_add]
  ring

/-- **The mirror case.** With `Q = −M` and `q = −m` the plus table is flat and the energy is `m`
at every `r`. -/
theorem balanced_no_force_mirror (m M r : ℝ) :
    (m - -m) / 2 * ((1 - (M + -M) / (2 * r)) / (1 + (M + -M) / (2 * r)))
      + (m + -m) / 2 * ((1 - (M - -M) / (2 * r)) / (1 + (M - -M) / (2 * r))) = m := by
  simp only [add_neg_cancel, zero_div, sub_zero, add_zero, div_one, mul_one, zero_mul]
  ring

/-- **Opposite charges pull more.** With `Q = M` and `q = −m` the energy is `m` times the clock
`(1 − M/r)/(1 + M/r)`: the neutral clock of a field twice as strong. -/
theorem opposite_charges_pull_more (m M r Nm : ℝ) :
    (m - -m) / 2 * ((1 - (M + M) / (2 * r)) / (1 + (M + M) / (2 * r))) + (m + -m) / 2 * Nm
      = m * ((1 - M / r) / (1 + M / r)) := by
  have e : (M + M) / (2 * r) = M / r := by
    rcases eq_or_ne r 0 with h | h
    · simp [h]
    · field_simp; ring
  rw [e]; ring

/-- **Two strengths.** If the plus field is `S₊ g` and the minus field `S₋ g` for one shape `g`,
then with `S₊ = M + Q`, `S₋ = M − Q` the mass is the mean of the strengths and the charge half
their difference; the mean field is `M g` and the half difference `Q g`. -/
theorem two_strengths (M Q g Sp Sm up um : ℝ) (hSp : Sp = M + Q) (hSm : Sm = M - Q)
    (hup : up = Sp * g) (hum : um = Sm * g) :
    M = (Sp + Sm) / 2 ∧ Q = (Sp - Sm) / 2 ∧ (up + um) / 2 = M * g ∧ (up - um) / 2 = Q * g := by
  subst hSp hSm hup hum
  refine ⟨by ring, by ring, by ring, by ring⟩

end TopDown.Charge.Coulomb
