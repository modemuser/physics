import TopDown.Einstein.EinsteinJoins

/-!
# N·G/L is the electric field in components (diagonal frame) (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** EIN-053
**Shows:**
- Formalises top-down statements including frame orthonormal, N_flux_over_L, frame_field_iff, magnetic_begins_frame.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Einstein.TwistElectricComponents

open TopDown.Charge.EinsteinMaxwell TopDown.Einstein.EnergyEquationAtRest TopDown.Einstein.SixEquationsLeftover TopDown.Einstein.Twist

noncomputable section

variable {A : Type*} [Field A] [CharZero A] {D : Fin 4 → Derivation ℚ A A} {χ ψ : A}

/-- The frame's factors: clock for time, ruler for space. The frame vectors are `eₐ = ∂ₐ / sₐ`. -/
def scale (N L : A) (a : Fin 4) : A := if a = 0 then N else L

/-- The component of a two-index field along the frame, `F(eᵢ, e₀) = Fᵢ₀/(sᵢ·s₀)`. -/
def frameField (N L : A) (F : Fin 4 → A) (i : Fin 4) : A := F i / (scale N L i * scale N L 0)

omit [CharZero A] in
/-- **The frame is orthonormal**: `g(eₐ, e_b) = η_ab`, with `η = diag(−1, 1, 1, 1)`. -/
theorem frame_orthonormal {N L : A} (hN : N ≠ 0) (hL : L ≠ 0) (a b : Fin 4) :
    gL N L a b / (scale N L a * scale N L b) =
      if a = b then (if a = 0 then -1 else 1) else 0 := by
  unfold gL TopDown.Statics.Curvature.RicciHarmonic.met scale
  by_cases hab : a = b
  · subst hab
    by_cases ha : a = 0
    · simp [ha]; field_simp
    · simp [ha]; field_simp
  · simp [hab]

/-- `N·Gᵢ/L` is the ruler-measured field times clock times ruler. -/
theorem N_flux_over_L (hχ : χ ≠ 0) (hψ : ψ ≠ 0) (i : Fin 4) :
    Ntw χ ψ * flux D χ ψ i / (χ * ψ) = Ntw χ ψ * (χ * ψ) * fieldE D χ ψ i := by
  have hL : χ * ψ ≠ 0 := mul_ne_zero hχ hψ
  rw [flux_is_field hχ hψ i]; field_simp

/-- **`N·G/L` is the electric field in components**: for `i` a space direction, the coordinate
field `Fᵢ₀` is `N·Gᵢ/L` exactly when its frame component is the tables' field `Eᵢ`. -/
theorem frame_field_iff (hχ : χ ≠ 0) (hψ : ψ ≠ 0) (hN : Ntw χ ψ ≠ 0) (F : Fin 4 → A)
    (i : Fin 4) (hi : i ≠ 0) :
    F i = Ntw χ ψ * flux D χ ψ i / (χ * ψ) ↔
      frameField (Ntw χ ψ) (χ * ψ) F i = fieldE D χ ψ i := by
  have hL : χ * ψ ≠ 0 := mul_ne_zero hχ hψ
  unfold frameField scale
  simp only [hi, ite_false, ite_true]
  rw [N_flux_over_L hχ hψ i, div_eq_iff (mul_ne_zero hL hN)]
  constructor <;> intro h <;> linear_combination h

/-- **A magnetic field begins**, with the hypothesis in components: the field's electric part,
in the frame of clock and ruler, is the tables' field. -/
theorem magnetic_begins_frame (hχ : χ ≠ 0) (hψ : ψ ≠ 0) (hN : Ntw χ ψ ≠ 0)
    (hc : ∀ i j x, D i (D j x) = D j (D i x)) (P : Fin 4 → A)
    (hE : ∀ i, i ≠ 0 →
      frameField (Ntw χ ψ) (χ * ψ) (fun k => D k (P 0) - D 0 (P k)) i = fieldE D χ ψ i)
    (i j : Fin 4) (hi : i ≠ 0) (hj : j ≠ 0) :
    D 0 (D i (P j) - D j (P i)) =
      -(D i (twist D χ ψ j / (χ * ψ)) - D j (twist D χ ψ i / (χ * ψ))) := by
  have hi0 : ∀ k, k ≠ 0 → D k (P 0) - D 0 (P k) = Ntw χ ψ * flux D χ ψ k / (χ * ψ) :=
    fun k hk => (frame_field_iff hχ hψ hN (fun k => D k (P 0) - D 0 (P k)) k hk).2 (hE k hk)
  have h := faraday_from_twist hχ hψ hc i j
  rw [← hi0 j hj, ← hi0 i hi] at h
  simp only [map_sub] at h ⊢
  have c1 := hc i j (P 0)
  have c2 := hc i 0 (P j)
  have c3 := hc j 0 (P i)
  linear_combination -h - c2 + c3 + c1

end

end TopDown.Einstein.TwistElectricComponents
