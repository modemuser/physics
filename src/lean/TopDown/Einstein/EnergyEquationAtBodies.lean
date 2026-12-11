import TopDown.Einstein.EnergyEquationAtRest

/-!
# Bodies at rest: Einstein's energy equation AT the bodies, exactly (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** EIN-048
**Shows:**
- `energy_with_sources`: for any static clock `N`, `energyComb = 2|E|² + 4(ψ·s₊ + χ·s₋)/L³`. The earlier by-hand claim is right, with this pairing: each table's source is weighed by the OTHER table (`s₊`, the source of `χ`, comes with `ψ`).
- `energy_with_sources_general`: the same with no source named: the extra term is `−4(ψ·Δχ + χ·Δψ)/L³`, for any static `χ`, `ψ`.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Einstein.EnergyEquationAtBodies

open TopDown.Statics.Curvature.RicciHarmonic TopDown.Charge.EinsteinMaxwell TopDown.Einstein.EnergyEquationAtRest

noncomputable section

variable {A : Type*} [Field A] [CharZero A] {D : Fin 4 → Derivation ℚ A A}

set_option maxHeartbeats 3200000 in
/-- **The energy equation for any static tables.** For any static `χ`, `ψ` (not zero), ruler
`χψ` and any static clock: `energyComb = 2|E|² − 4(ψ·Δχ + χ·Δψ)/(χψ)³`. -/
theorem energy_with_sources_general {N χ ψ : A} (hN : N ≠ 0) (hχ : χ ≠ 0) (hψ : ψ ≠ 0)
    (hN0 : D 0 N = 0) (hχ0 : D 0 χ = 0) (hψ0 : D 0 ψ = 0)
    (hc : ∀ i j x, D i (D j x) = D j (D i x)) :
    energyComb D N (χ * ψ) =
      2 * fieldE2 D χ ψ - 4 * (ψ * lap D χ + χ * lap D ψ) / (χ * ψ) ^ 3 := by
  rw [energy_any_clock hN (mul_ne_zero hχ hψ) hN0 (by simp [Derivation.leibniz, hχ0, hψ0]) hc]
  simp only [lap, grad2, fieldE2, fieldE, Derivation.leibniz, smul_eq_mul, map_add]
  field_simp
  ring

/-- **Einstein's energy equation at the bodies.** With `Δχ = −s₊`, `Δψ = −s₋`:
`energyComb = 2|E|² + 4(ψ·s₊ + χ·s₋)/(χψ)³`. -/
theorem energy_with_sources {N χ ψ sp sm : A} (hN : N ≠ 0) (hχ : χ ≠ 0) (hψ : ψ ≠ 0)
    (hN0 : D 0 N = 0) (hχ0 : D 0 χ = 0) (hψ0 : D 0 ψ = 0)
    (hχs : lap D χ = -sp) (hψs : lap D ψ = -sm)
    (hc : ∀ i j x, D i (D j x) = D j (D i x)) :
    energyComb D N (χ * ψ) =
      2 * fieldE2 D χ ψ + 4 * (ψ * sp + χ * sm) / (χ * ψ) ^ 3 := by
  rw [energy_with_sources_general hN hχ hψ hN0 hχ0 hψ0 hc, hχs, hψs]
  ring

/-- **No source: the parent's theorem back.** -/
theorem energy_no_source {N χ ψ : A} (hN : N ≠ 0) (hχ : χ ≠ 0) (hψ : ψ ≠ 0)
    (hN0 : D 0 N = 0) (hχ0 : D 0 χ = 0) (hψ0 : D 0 ψ = 0)
    (hχh : lap D χ = 0) (hψh : lap D ψ = 0)
    (hc : ∀ i j x, D i (D j x) = D j (D i x)) :
    energyComb D N (χ * ψ) = 2 * fieldE2 D χ ψ := by
  rw [energy_with_sources (sp := 0) (sm := 0) hN hχ hψ hN0 hχ0 hψ0 (by rw [hχh, neg_zero])
    (by rw [hψh, neg_zero]) hc]
  ring

/-- **Gauss's law with sources.** `Σᵢ Dᵢ((χψ)²·Eᵢ) = χ·s₋ − ψ·s₊`. -/
theorem gauss_with_sources {χ ψ sp sm : A} (hχ : χ ≠ 0) (hψ : ψ ≠ 0)
    (hχs : lap D χ = -sp) (hψs : lap D ψ = -sm) :
    D 1 ((χ * ψ) ^ 2 * fieldE D χ ψ 1) + D 2 ((χ * ψ) ^ 2 * fieldE D χ ψ 2) +
      D 3 ((χ * ψ) ^ 2 * fieldE D χ ψ 3) = χ * sm - ψ * sp := by
  have e : ∀ i, (χ * ψ) ^ 2 * fieldE D χ ψ i = ψ * D i χ - χ * D i ψ := fun i => by
    unfold fieldE; field_simp
  rw [e, e, e]
  simp only [Derivation.leibniz, smul_eq_mul, map_sub]
  unfold lap at hχs hψs
  linear_combination ψ * hχs - χ * hψs

/-- **The three momentum equations at the bodies**: `R₀ᵢ = 0` for ruler `χψ`, whatever the
sources. -/
theorem momentum_with_sources {N χ ψ : A} (hN : N ≠ 0) (hχ : χ ≠ 0) (hψ : ψ ≠ 0)
    (hN0 : D 0 N = 0) (hχ0 : D 0 χ = 0) (hψ0 : D 0 ψ = 0)
    (hc : ∀ i j x, D i (D j x) = D j (D i x)) (c : Fin 4) (hc0 : c ≠ 0) :
    ricci D (gL N (χ * ψ)) (gLi N (χ * ψ)) 0 c = 0 :=
  momentum_any hN (mul_ne_zero hχ hψ) hN0 (by simp [Derivation.leibniz, hχ0, hψ0]) hc c hc0

/-- **Time–time leftover is minus the trace of the space–space leftover, at the bodies.** With
`S = 2(ψ·s₊ + χ·s₋)/(χψ)³`: `R₀₀/N² − |E|² − S = −(ΣRᵢᵢ/L² − |E|² − S)`. -/
theorem time_is_minus_trace_with_sources {N χ ψ sp sm : A} (hN : N ≠ 0) (hχ : χ ≠ 0)
    (hψ : ψ ≠ 0) (hN0 : D 0 N = 0) (hχ0 : D 0 χ = 0) (hψ0 : D 0 ψ = 0)
    (hχs : lap D χ = -sp) (hψs : lap D ψ = -sm)
    (hc : ∀ i j x, D i (D j x) = D j (D i x)) :
    ricci D (gL N (χ * ψ)) (gLi N (χ * ψ)) 0 0 / N ^ 2 - fieldE2 D χ ψ -
        2 * (ψ * sp + χ * sm) / (χ * ψ) ^ 3 =
      -((ricci D (gL N (χ * ψ)) (gLi N (χ * ψ)) 1 1 + ricci D (gL N (χ * ψ)) (gLi N (χ * ψ)) 2 2 +
          ricci D (gL N (χ * ψ)) (gLi N (χ * ψ)) 3 3) / (χ * ψ) ^ 2 - fieldE2 D χ ψ -
        2 * (ψ * sp + χ * sm) / (χ * ψ) ^ 3) := by
  have h := energy_with_sources hN hχ hψ hN0 hχ0 hψ0 hχs hψs hc
  unfold energyComb at h
  linear_combination h

/-- **Equal tables, one source (no charge)**: `energyComb = 8·s/χ⁵`. -/
theorem energy_equal_tables {N χ s : A} (hN : N ≠ 0) (hχ : χ ≠ 0) (hN0 : D 0 N = 0)
    (hχ0 : D 0 χ = 0) (hχs : lap D χ = -s) (hc : ∀ i j x, D i (D j x) = D j (D i x)) :
    energyComb D N (χ * χ) = 8 * s / χ ^ 5 := by
  rw [energy_with_sources hN hχ hχ hN0 hχ0 hχ0 hχs hχs hc]
  simp only [fieldE2, no_charge_no_field]
  field_simp
  ring

end

end TopDown.Einstein.EnergyEquationAtBodies
