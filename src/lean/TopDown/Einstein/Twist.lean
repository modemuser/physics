import TopDown.Einstein.SixEquationsLeftover

/-!
# The twist: the part of the electric field that is not a slope (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** EIN-051, MAT-020
**Shows:**
- Formalises top-down statements including flux_is_field, clock_times_ruler, twist_is_flux_gap, twist_is_flux_and_slope, flux_curl, faraday_from_twist.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Einstein.Twist

open Finset TopDown.Statics.Curvature.RicciHarmonic TopDown.Einstein.RicciTwoShares TopDown.Charge.EinsteinMaxwell TopDown.Einstein.EnergyEquationAtRest
  TopDown.Einstein.SixEquationsLeftover

noncomputable section

variable {A : Type*} [Field A] [CharZero A] {D : Fin 4 → Derivation ℚ A A} {χ ψ : A}

/-- The tables' cross slope, `Gᵢ = ψ·Dᵢχ − χ·Dᵢψ`: `L²` times the electric field. -/
def flux (D : Fin 4 → Derivation ℚ A A) (χ ψ : A) (i : Fin 4) : A := ψ * D i χ - χ * D i ψ

/-- Half the difference of the two tables' clocks, `Φ = 1/ψ − 1/χ`. -/
def potential (χ ψ : A) : A := ψ⁻¹ - χ⁻¹

/-- The flux is `L²` times the field of `EnergyEquationAtRest`. -/
theorem flux_is_field (hχ : χ ≠ 0) (hψ : ψ ≠ 0) (i : Fin 4) :
    flux D χ ψ i = (χ * ψ) ^ 2 * fieldE D χ ψ i := by
  unfold flux fieldE; field_simp

/-- Clock times ruler is `χ + ψ − χψ = 1 − u₊u₋`. -/
theorem clock_times_ruler (hχ : χ ≠ 0) (hψ : ψ ≠ 0) : Ntw χ ψ * (χ * ψ) = χ + ψ - χ * ψ := by
  unfold Ntw; field_simp

/-- **The twist is the flux's gap over the potential's slope**: `Wᵢ = N·Gᵢ − L·DᵢΦ`. -/
theorem twist_is_flux_gap (hχ : χ ≠ 0) (hψ : ψ ≠ 0) (i : Fin 4) :
    twist D χ ψ i = Ntw χ ψ * flux D χ ψ i - χ * ψ * D i (potential χ ψ) := by
  unfold twist Ntw flux potential
  simp only [map_sub, Derivation.leibniz_inv, smul_eq_mul]
  field_simp
  ring

/-- `Wᵢ = −Gᵢ − Δᵢ`. -/
theorem twist_is_flux_and_slope (i : Fin 4) :
    twist D χ ψ i = -flux D χ ψ i - diffSlope D χ ψ i := by
  unfold twist flux diffSlope; ring

/-- **The flux's curl** is twice the cross product of the two tables' slopes. -/
theorem flux_curl (hc : ∀ i j x, D i (D j x) = D j (D i x)) (i j : Fin 4) :
    D i (flux D χ ψ j) - D j (flux D χ ψ i) = 2 * (D i ψ * D j χ - D j ψ * D i χ) := by
  unfold flux
  simp only [map_sub, Derivation.leibniz, smul_eq_mul]
  rw [hc i j χ, hc i j ψ]
  ring

/-- **Faraday's side from the twist**: the curl of `N·G/L` is the curl of `W/L`. -/
theorem faraday_from_twist (hχ : χ ≠ 0) (hψ : ψ ≠ 0)
    (hc : ∀ i j x, D i (D j x) = D j (D i x)) (i j : Fin 4) :
    D i (Ntw χ ψ * flux D χ ψ j / (χ * ψ)) - D j (Ntw χ ψ * flux D χ ψ i / (χ * ψ)) =
      D i (twist D χ ψ j / (χ * ψ)) - D j (twist D χ ψ i / (χ * ψ)) := by
  have hL : χ * ψ ≠ 0 := mul_ne_zero hχ hψ
  have e : ∀ k, Ntw χ ψ * flux D χ ψ k / (χ * ψ) =
      twist D χ ψ k / (χ * ψ) + D k (potential χ ψ) := fun k => by
    rw [twist_is_flux_gap hχ hψ k]; field_simp; ring
  rw [e i, e j, map_add, map_add, hc i j (potential χ ψ)]
  ring

/-- `X_ij = 2GᵢGⱼ + GᵢΔⱼ + ΔᵢGⱼ`. -/
theorem xTerm_flux (i j : Fin 4) :
    xTerm D χ ψ i j = 2 * flux D χ ψ i * flux D χ ψ j + flux D χ ψ i * diffSlope D χ ψ j +
      diffSlope D χ ψ i * flux D χ ψ j := by
  unfold xTerm
  rw [twist_is_flux_and_slope, twist_is_flux_and_slope]
  ring

/-- **No twist: the leftover is the cross term over clock times ruler**, at any strength. -/
theorem no_twist_leftover (hχ : χ ≠ 0) (hψ : ψ ≠ 0) (hm : χ + ψ - χ * ψ ≠ 0)
    (hχ0 : D 0 χ = 0) (hψ0 : D 0 ψ = 0) (hχh : lap D χ = 0) (hψh : lap D ψ = 0)
    (hc : ∀ i j x, D i (D j x) = D j (D i x)) (hW : ∀ k, twist D χ ψ k = 0) (i j : Fin 4)
    (hi : i ≠ 0) (hj : j ≠ 0) :
    ricci D (gL (Ntw χ ψ) (χ * ψ)) (gLi (Ntw χ ψ) (χ * ψ)) i j -
        (χ * ψ) ^ 2 * ((if i = j then fieldE2 D χ ψ else 0) -
          2 * fieldE D χ ψ i * fieldE D χ ψ j) =
      crossTerm D χ ψ i j / (χ + ψ - χ * ψ) := by
  rw [two_shapes_ricci_ij hχ hψ hm hχ0 hψ0 hχh hψh hc i j hi hj]
  have hX : ∀ a b, xTerm D χ ψ a b = 0 := fun a b => by unfold xTerm; rw [hW a, hW b]; ring
  simp [hX]

/-- **No twist: no time–time leftover.** -/
theorem no_twist_time (hχ : χ ≠ 0) (hψ : ψ ≠ 0) (hm : χ + ψ - χ * ψ ≠ 0)
    (hχ0 : D 0 χ = 0) (hψ0 : D 0 ψ = 0) (hχh : lap D χ = 0) (hψh : lap D ψ = 0)
    (hW : ∀ k, twist D χ ψ k = 0) :
    ricci D (gL (Ntw χ ψ) (χ * ψ)) (gLi (Ntw χ ψ) (χ * ψ)) 0 0 / Ntw χ ψ ^ 2 =
      fieldE2 D χ ψ := by
  have h := two_shapes_ricci_00 hχ hψ hm hχ0 hψ0 hχh hψh
  rw [hW 1, hW 2, hW 3] at h
  simp at h
  linear_combination h

end

end TopDown.Einstein.Twist
