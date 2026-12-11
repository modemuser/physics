import Mathlib

/-!
# A charged body in the two counts (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** MAT-003
**Shows:**
- Formalises top-down statements including rn_ruler, rn_clock, rn_ruler_two_tables, rn_clock_mean, rn_potential, two_clocks_read.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Charge.ChargedBody

/-- The ruler of a charged body. -/
theorem rn_ruler (M Q r : ℝ) (hr : r ≠ 0) :
    (1 + (M + Q) / (2 * r)) * (1 + (M - Q) / (2 * r)) = 1 + M / r + (M ^ 2 - Q ^ 2) / (4 * r ^ 2) := by
  field_simp
  ring

/-- The clock squared is the textbook's, at the radius `R = r · ruler`. -/
theorem rn_clock (M Q r up um L R N : ℝ) (hr : r ≠ 0) (hL : L ≠ 0)
    (hup : up = (M + Q) / (2 * r)) (hum : um = (M - Q) / (2 * r)) (hLd : L = (1 + up) * (1 + um))
    (hR : R = r * L) (hN : N = (1 - up * um) / L) :
    N ^ 2 = 1 - 2 * M / R + Q ^ 2 / R ^ 2 := by
  have hRne : R ≠ 0 := by rw [hR]; exact mul_ne_zero hr hL
  have e1 : R = r + M + (M ^ 2 - Q ^ 2) / (4 * r) := by
    rw [hR, hLd, hup, hum]; field_simp; ring
  have e2 : N * R = r - (M ^ 2 - Q ^ 2) / (4 * r) := by
    rw [hN, hR, hup, hum]; field_simp; ring
  have e3 : N ^ 2 * R ^ 2 = R ^ 2 - 2 * M * R + Q ^ 2 := by
    have : N ^ 2 * R ^ 2 = (N * R) ^ 2 := by ring
    rw [this, e2, e1]; field_simp; ring
  field_simp
  linarith

/-- The ruler is two tables set beside each other: the bits of one times the bits of the other. -/
theorem rn_ruler_two_tables (up um : ℝ) :
    (1 + up) * (1 + um) = (2 * ((1 + up) / 2)) * (2 * ((1 + um) / 2)) := by ring

/-- **The clock is the mean of the two clocks.** -/
theorem rn_clock_mean (up um : ℝ) (h1 : 1 + up ≠ 0) (h2 : 1 + um ≠ 0) :
    (1 - up * um) / ((1 + up) * (1 + um)) = ((1 - up) / (1 + up) + (1 - um) / (1 + um)) / 2 := by
  field_simp
  ring

/-- **The electric potential is half the difference of the two clocks.** -/
theorem rn_potential (M Q r up um : ℝ) (hr : r ≠ 0) (h1 : 1 + up ≠ 0) (h2 : 1 + um ≠ 0)
    (hup : up = (M + Q) / (2 * r)) (hum : um = (M - Q) / (2 * r)) :
    Q / (r * ((1 + up) * (1 + um))) = ((1 - um) / (1 + um) - (1 - up) / (1 + up)) / 2 := by
  have hd : up - um = Q / r := by rw [hup, hum]; field_simp; ring
  have : ((1 - um) / (1 + um) - (1 - up) / (1 + up)) / 2 = (up - um) / ((1 + up) * (1 + um)) := by
    field_simp; ring
  rw [this, hd]; field_simp

/-- **Charge is how unequally a body reads two clocks.** -/
theorem two_clocks_read (m q Np Nm : ℝ) :
    m * ((Np + Nm) / 2) + q * ((Nm - Np) / 2) = (m - q) / 2 * Np + (m + q) / 2 * Nm := by ring

/-- With no charge the two tables are one. -/
theorem rn_neutral (M r : ℝ) : (M + 0) / (2 * r) = (M - 0) / (2 * r) := by ring

/-- Charge equal to mass: the second table is flat, and clock times ruler is one. -/
theorem rn_balanced (up : ℝ) (h1 : 1 + up ≠ 0) :
    (1 + up) * (1 + (0 : ℝ)) = 1 + up ∧
      (1 - up * 0) / ((1 + up) * (1 + (0 : ℝ))) * ((1 + up) * (1 + (0 : ℝ))) = 1 := by
  constructor
  · ring
  · field_simp; ring

end TopDown.Charge.ChargedBody
