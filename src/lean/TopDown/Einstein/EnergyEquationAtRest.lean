import TopDown.Charge.EinsteinMaxwell

/-!
# Any number of bodies at rest, any masses and charges: Einstein's energy equation, exactly (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** EIN-048, EIN-093, MAT-015
**Shows:**
- Formalises top-down statements including energy_any_clock, energy_two_tables, gauss_two_tables, momentum_any, time_is_minus_trace, no_charge_no_field.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Einstein.EnergyEquationAtRest

open Finset TopDown.Statics.Curvature.RicciHarmonic TopDown.Einstein.RicciTwoShares TopDown.Charge.EinsteinMaxwell

noncomputable section

variable {A : Type*} [Field A] [CharZero A] {D : Fin 4 → Derivation ℚ A A}

/-- The energy combination: `R₀₀/N² + (R₁₁ + R₂₂ + R₃₃)/L²`, twice `G₀₀/N²`. -/
def energyComb (D : Fin 4 → Derivation ℚ A A) (N L : A) : A :=
  ricci D (gL N L) (gLi N L) 0 0 / N ^ 2 +
    (ricci D (gL N L) (gLi N L) 1 1 + ricci D (gL N L) (gLi N L) 2 2 +
      ricci D (gL N L) (gLi N L) 3 3) / L ^ 2

/-- The electric field of two tables `χ`, `ψ`, measured with the local ruler:
`Eᵢ = (ψ·Dᵢχ − χ·Dᵢψ)/(χψ)²`. -/
def fieldE (D : Fin 4 → Derivation ℚ A A) (χ ψ : A) (i : Fin 4) : A :=
  (ψ * D i χ - χ * D i ψ) / (χ * ψ) ^ 2

/-- Its square, summed over the three directions. -/
def fieldE2 (D : Fin 4 → Derivation ℚ A A) (χ ψ : A) : A :=
  fieldE D χ ψ 1 ^ 2 + fieldE D χ ψ 2 ^ 2 + fieldE D χ ψ 3 ^ 2

set_option maxHeartbeats 3200000 in
/-- **The energy equation is about the ruler alone.** For any static clock `N` and ruler `L`,
`R₀₀/N² + (R₁₁ + R₂₂ + R₃₃)/L² = −4ΔL/L³ + 2|∇L|²/L⁴`. -/
theorem energy_any_clock {N L : A} (hN : N ≠ 0) (hL : L ≠ 0) (hN0 : D 0 N = 0) (hL0 : D 0 L = 0)
    (hc : ∀ i j x, D i (D j x) = D j (D i x)) :
    energyComb D N L = -4 * lap D L / L ^ 3 + 2 * grad2 D L / L ^ 4 := by
  unfold energyComb
  rw [ricci_00_general hN hL hN0 hL0,
    ricci_ij_general hN hL hN0 hL0 hc 1 1 (by decide) (by decide),
    ricci_ij_general hN hL hN0 hL0 hc 2 2 (by decide) (by decide),
    ricci_ij_general hN hL hN0 hL0 hc 3 3 (by decide) (by decide)]
  simp only [lap, dot, grad2, ite_true]
  field_simp
  ring

set_option maxHeartbeats 3200000 in
/-- **Einstein's energy equation for two tables of any shapes.** `χ`, `ψ` static, non-zero and
harmonic in space, ruler `χψ`, any static clock: the energy combination is `2|E|²`. -/
theorem energy_two_tables {N χ ψ : A} (hN : N ≠ 0) (hχ : χ ≠ 0) (hψ : ψ ≠ 0) (hN0 : D 0 N = 0)
    (hχ0 : D 0 χ = 0) (hψ0 : D 0 ψ = 0) (hχh : lap D χ = 0) (hψh : lap D ψ = 0)
    (hc : ∀ i j x, D i (D j x) = D j (D i x)) :
    energyComb D N (χ * ψ) = 2 * fieldE2 D χ ψ := by
  have h3χ : D 3 (D 3 χ) = -D 1 (D 1 χ) - D 2 (D 2 χ) := by
    unfold lap at hχh; linear_combination hχh
  have h3ψ : D 3 (D 3 ψ) = -D 1 (D 1 ψ) - D 2 (D 2 ψ) := by
    unfold lap at hψh; linear_combination hψh
  rw [energy_any_clock hN (mul_ne_zero hχ hψ) hN0 (by simp [Derivation.leibniz, hχ0, hψ0]) hc]
  simp only [lap, grad2, fieldE2, fieldE, Derivation.leibniz, smul_eq_mul, map_add, h3χ, h3ψ]
  field_simp
  ring

/-- **Gauss's law for the tables' field.** `Σᵢ Dᵢ((χψ)²·Eᵢ) = 0` for harmonic `χ`, `ψ`. -/
theorem gauss_two_tables {χ ψ : A} (hχ : χ ≠ 0) (hψ : ψ ≠ 0) (hχh : lap D χ = 0)
    (hψh : lap D ψ = 0) :
    (∀ i, (χ * ψ) ^ 2 * fieldE D χ ψ i = ψ * D i χ - χ * D i ψ) ∧
      D 1 ((χ * ψ) ^ 2 * fieldE D χ ψ 1) + D 2 ((χ * ψ) ^ 2 * fieldE D χ ψ 2) +
        D 3 ((χ * ψ) ^ 2 * fieldE D χ ψ 3) = 0 := by
  have e : ∀ i, (χ * ψ) ^ 2 * fieldE D χ ψ i = ψ * D i χ - χ * D i ψ := fun i => by
    unfold fieldE; field_simp
  refine ⟨e, ?_⟩
  rw [e, e, e]
  simp only [Derivation.leibniz, smul_eq_mul, map_sub]
  unfold lap at hχh hψh
  linear_combination ψ * hχh - χ * hψh

/-- **The three momentum equations**: `R₀ᵢ = 0` for any static clock and ruler. -/
theorem momentum_any {N L : A} (hN : N ≠ 0) (hL : L ≠ 0) (hN0 : D 0 N = 0) (hL0 : D 0 L = 0)
    (hc : ∀ i j x, D i (D j x) = D j (D i x)) (c : Fin 4) (hc0 : c ≠ 0) :
    ricci D (gL N L) (gLi N L) 0 c = 0 :=
  (ricci_0i_general hN hL hN0 hL0 hc c hc0).1

/-- **Time–time leftover is minus the trace of the space–space leftover**, in a local frame, for
any static clock: `(R₀₀/N² − |E|²) = −(ΣRᵢᵢ/L² − |E|²)`; the source's own space–space trace is
`3|E|² − 2|E|² = |E|²`. -/
theorem time_is_minus_trace {N χ ψ : A} (hN : N ≠ 0) (hχ : χ ≠ 0) (hψ : ψ ≠ 0) (hN0 : D 0 N = 0)
    (hχ0 : D 0 χ = 0) (hψ0 : D 0 ψ = 0) (hχh : lap D χ = 0) (hψh : lap D ψ = 0)
    (hc : ∀ i j x, D i (D j x) = D j (D i x)) :
    ricci D (gL N (χ * ψ)) (gLi N (χ * ψ)) 0 0 / N ^ 2 - fieldE2 D χ ψ =
      -((ricci D (gL N (χ * ψ)) (gLi N (χ * ψ)) 1 1 + ricci D (gL N (χ * ψ)) (gLi N (χ * ψ)) 2 2 +
          ricci D (gL N (χ * ψ)) (gLi N (χ * ψ)) 3 3) / (χ * ψ) ^ 2 - fieldE2 D χ ψ) := by
  have h := energy_two_tables hN hχ hψ hN0 hχ0 hψ0 hχh hψh hc
  unfold energyComb at h
  linear_combination h

/-- **No charge, no field**: equal tables give `E = 0`. -/
theorem no_charge_no_field (χ : A) (i : Fin 4) : fieldE D χ χ i = 0 := by
  simp [fieldE]

/-- **Bodies without charge**: with equal harmonic tables the energy combination is zero. -/
theorem flat_space_curvature {N χ : A} (hN : N ≠ 0) (hχ : χ ≠ 0) (hN0 : D 0 N = 0)
    (hχ0 : D 0 χ = 0) (hχh : lap D χ = 0) (hc : ∀ i j x, D i (D j x) = D j (D i x)) :
    energyComb D N (χ * χ) = 0 := by
  rw [energy_two_tables hN hχ hχ hN0 hχ0 hχ0 hχh hχh hc]
  simp only [fieldE2, no_charge_no_field]
  ring

/-- **One shape**: for `χ = 1 + a·g`, `ψ = 1 + b·g` with constants `a`, `b`, the field is
`(a − b)·Dᵢg/L²`. -/
theorem field_one_shape {a b g : A} (ha : ∀ i, D i a = 0) (hb : ∀ i, D i b = 0) (i : Fin 4) :
    fieldE D (1 + a * g) (1 + b * g) i = (a - b) * D i g / ((1 + a * g) * (1 + b * g)) ^ 2 := by
  have h1 : D i (1 : A) = 0 := (D i).map_one_eq_zero
  unfold fieldE
  simp only [Derivation.leibniz, smul_eq_mul, map_add, h1, ha, hb]
  ring

end

end TopDown.Einstein.EnergyEquationAtRest
