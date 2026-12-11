import TopDown.Einstein.RicciTwoShares
import TopDown.Body.TwoWritings

/-!
# The time-time Ricci of a static clock and ruler is the clock's own expression (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** EIN-093
**Shows:**
- `ricci_00_is_clock_expression`: `R₀₀ = α/(64·ω⁷) · E`, where `E` is the clock's own expression of `clock_rule_is_ticks_rule` for `N = α/ω`, `ψ = 2ω`, with the three space derivations. The factor `α/(64·ω⁷)` is not zero, so `R₀₀ = 0` exactly when `E = 0`, for any static clock and ruler.
- `ricci_00_zero_iff_ticks_add`: where the bits' field adds (`Δω = 0`), `R₀₀ = 0` exactly when the ticks' field `N·ψ = 2α` adds (the Laplacian of `N·ψ` is zero). Also in terms of `Δα`.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Einstein.RicciIsClockRule

open TopDown.Einstein.RicciTwoShares TopDown.Statics.Curvature.RicciHarmonic

noncomputable section

variable {A : Type*} [Field A] [CharZero A]

/-- The three space derivations `D 1, D 2, D 3` as `ℤ`-derivations (plain restriction of scalars
from `ℚ` to `ℤ`; the same maps). -/
def spaceD (D : Fin 4 → Derivation ℚ A A) : Fin 3 → Derivation ℤ A A :=
  fun i => (D i.succ).restrictScalars ℤ

/-- The clock's own expression of `TwoWritings.clock_rule_is_ticks_rule`, for the clock `N` and
the ruler's root `ψ`, written with `D 1, D 2, D 3`. -/
def clockExpr (D : Fin 4 → Derivation ℚ A A) (N ψ : A) : A :=
  D 1 (ψ * ψ * D 1 N) + D 2 (ψ * ψ * D 2 N) + D 3 (ψ * ψ * D 3 N)

/-- `clockExpr` is the left side of `clock_rule_is_ticks_rule` for `spaceD D`. -/
lemma clockExpr_eq (D : Fin 4 → Derivation ℚ A A) (N ψ : A) :
    clockExpr D N ψ =
      ψ * (lap D (N * ψ)) - N * ψ * lap D ψ := by
  have h := TopDown.Body.TwoWritings.clock_rule_is_ticks_rule (spaceD D) N ψ
  simpa [clockExpr, lap, spaceD] using h

/-- The clock times the ruler's root, with `N = α/ω` and `ψ = 2ω`, is `2α`. -/
lemma clock_times_root (a w : A) (hw : w ≠ 0) : Ns a w * (2 * w) = 2 * a := by
  unfold Ns
  field_simp

lemma d_two_mul (D : Fin 4 → Derivation ℚ A A) (x : A) (i : Fin 4) :
    D i (2 * x) = 2 * D i x := by
  rw [Derivation.leibniz, D_two D i]
  simp

lemma lap_two_mul (D : Fin 4 → Derivation ℚ A A) (a : A) (h2 : ∀ (x : A) i, D i (2 * x) = 2 * D i x) :
    lap D (2 * a) = 2 * lap D a := by
  unfold lap
  simp only [h2]
  ring

/-- **`R₀₀` is the clock's own expression**, up to the non-zero factor `α/(64·ω⁷)`:
`ψ = 2ω` is the bits' field, `N = α/ω` the clock, `N·ψ = 2α` the ticks' field. -/
theorem ricci_00_is_clock_expression {D : Fin 4 → Derivation ℚ A A} {a w : A}
    (ha : a ≠ 0) (hw : w ≠ 0) (ha0 : D 0 a = 0) (hw0 : D 0 w = 0) :
    ricci D (gS a w) (gSi a w) 0 0 = a / (64 * w ^ 7) * clockExpr D (Ns a w) (2 * w) := by
  have h2 := d_two_mul D
  rw [ricci_00_shares ha hw ha0 hw0, clockExpr_eq, clock_times_root a w hw,
    lap_two_mul D a h2, lap_two_mul D w h2]
  field_simp
  ring

/-- **Where the bits' field adds, `R₀₀ = 0` exactly when the ticks' field adds.** With `ψ = 2ω`
(bits' field, `Δψ = 0` iff `Δω = 0`), `N = α/ω`, the ticks' field `N·ψ = 2α`. -/
theorem ricci_00_zero_iff_ticks_add {D : Fin 4 → Derivation ℚ A A} {a w : A}
    (ha : a ≠ 0) (hw : w ≠ 0) (ha0 : D 0 a = 0) (hw0 : D 0 w = 0)
    (hlw : lap D w = 0) :
    ricci D (gS a w) (gSi a w) 0 0 = 0 ↔ lap D (Ns a w * (2 * w)) = 0 := by
  have h2 := d_two_mul D
  have hlψ : lap D (2 * w) = 0 := by rw [lap_two_mul D w h2, hlw, mul_zero]
  rw [ricci_00_is_clock_expression ha hw ha0 hw0, clockExpr_eq, hlψ, mul_zero, sub_zero]
  have hc : a / (64 * w ^ 7) ≠ 0 := div_ne_zero ha (mul_ne_zero (by norm_num) (pow_ne_zero 7 hw))
  have h2w : (2 * w) ≠ 0 := mul_ne_zero two_ne_zero hw
  constructor
  · intro h
    have := (mul_eq_zero.mp h).resolve_left hc
    exact (mul_eq_zero.mp this).resolve_left h2w
  · intro h
    rw [h, mul_zero, mul_zero]

/-- The same, with the ticks' field named by its share: `R₀₀ = 0` iff `Δα = 0`. -/
theorem ricci_00_zero_iff_alpha_harmonic {D : Fin 4 → Derivation ℚ A A} {a w : A}
    (ha : a ≠ 0) (hw : w ≠ 0) (ha0 : D 0 a = 0) (hw0 : D 0 w = 0)
    (hlw : lap D w = 0) :
    ricci D (gS a w) (gSi a w) 0 0 = 0 ↔ lap D a = 0 := by
  have h2 := d_two_mul D
  rw [ricci_00_zero_iff_ticks_add ha hw ha0 hw0 hlw, clock_times_root a w hw,
    lap_two_mul D a h2]
  constructor
  · intro h; exact (mul_eq_zero.mp h).resolve_left two_ne_zero
  · intro h; rw [h, mul_zero]

end

end TopDown.Einstein.RicciIsClockRule
