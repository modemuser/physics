import TopDown.Statics.Curvature.RicciHarmonic

/-!
# The mixed part of the Ricci tensor of the steady metric with a flow (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** EIN-100
**Shows:**
- Formalises top-down statements including g_mul_gi, ricci_0i_flow, ricci_0i_flow_iff, ricci_0i_flow_all.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
- Lean now gives R_0i + F_i R_00 = -(1/(2LN)) d_j[(N3/L)(d_jF_i - d_iF_j)] exactly in F for the steady metric (SteadyMixedRicci), so the rule is Einstein's time-space equation when R_00 = 0.
**Rests on:** none (mathematics only)
-/

set_option linter.unusedSimpArgs false

namespace TopDown.Einstein.SteadyMixedRicci

open Finset TopDown.Statics.Curvature.RicciHarmonic

noncomputable section

variable {A : Type*} [Field A] [CharZero A]

/-- The metric `−N²(dt − F·dx)² + L²dx²`; `F 0` is not used. -/
def gF (N L : A) (F : Fin 4 → A) : Fin 4 → Fin 4 → A := fun a b =>
  if a = 0 then (if b = 0 then -N ^ 2 else N ^ 2 * F b)
  else if b = 0 then N ^ 2 * F a
  else (if a = b then L ^ 2 else 0) - N ^ 2 * F a * F b

/-- Its inverse: `g⁰⁰ = −1/N² + |F|²/L²`, `g⁰ʲ = F_j/L²`, `gⁱʲ = δ_ij/L²`. -/
def gFi (N L : A) (F : Fin 4 → A) : Fin 4 → Fin 4 → A := fun a b =>
  if a = 0 then (if b = 0 then -(N ^ 2)⁻¹ + (F 1 ^ 2 + F 2 ^ 2 + F 3 ^ 2) * (L ^ 2)⁻¹
    else F b * (L ^ 2)⁻¹)
  else if b = 0 then F a * (L ^ 2)⁻¹
  else (if a = b then (L ^ 2)⁻¹ else 0)

/-- `Σ_j D_j[(N³/L)(D_jF_i − D_iF_j)]` over spatial `j`. -/
def curlDivF (D : Fin 4 → Derivation ℚ A A) (N L : A) (F : Fin 4 → A) (i : Fin 4) : A :=
  D 1 (N ^ 3 / L * (D 1 (F i) - D i (F 1))) + D 2 (N ^ 3 / L * (D 2 (F i) - D i (F 2)))
    + D 3 (N ^ 3 / L * (D 3 (F i) - D i (F 3)))

omit [CharZero A] in
/-- `gFi` is the inverse of `gF`. -/
theorem g_mul_gi {N L : A} (hN : N ≠ 0) (hL : L ≠ 0) (F : Fin 4 → A) (a c : Fin 4) :
    ∑ b, gF N L F a b * gFi N L F b c = if a = c then 1 else 0 := by
  fin_cases a <;> fin_cases c <;>
    simp [Fin.sum_univ_four, gF, gFi] <;> field_simp <;> ring

variable {D : Fin 4 → Derivation ℚ A A} {N L : A} {F : Fin 4 → A}

set_option maxHeartbeats 12800000 in
/-- **`R₀ᵢ + F_i·R₀₀ = −Δ_w F_i/(2·L·N)`** for spatial `i`, exact in `F`. -/
theorem ricci_0i_flow (hN : N ≠ 0) (hL : L ≠ 0) (hN0 : D 0 N = 0) (hL0 : D 0 L = 0)
    (hF0 : ∀ i, D 0 (F i) = 0)
    (hc : ∀ i j x, D i (D j x) = D j (D i x)) (i : Fin 4) (hi : i ≠ 0) :
    ricci D (gF N L F) (gFi N L F) 0 i + F i * ricci D (gF N L F) (gFi N L F) 0 0 =
      -(curlDivF D N L F i) / (2 * L * N) := by
  have hN0' : ∀ j, D 0 (D j N) = 0 := fun j => by rw [hc 0 j, hN0, map_zero]
  have hL0' : ∀ j, D 0 (D j L) = 0 := fun j => by rw [hc 0 j, hL0, map_zero]
  have hF0' : ∀ j k, D 0 (D j (F k)) = 0 := fun j k => by rw [hc 0 j, hF0, map_zero]
  have hN0'' : ∀ j, D j (D 0 N) = 0 := fun j => by rw [hN0, map_zero]
  have hL0'' : ∀ j, D j (D 0 L) = 0 := fun j => by rw [hL0, map_zero]
  have hF0'' : ∀ j k, D j (D 0 (F k)) = 0 := fun j k => by rw [hF0, map_zero]
  have sN : ∀ j k, D j (D k N) = D k (D j N) := fun j k => hc j k N
  have sL : ∀ j k, D j (D k L) = D k (D j L) := fun j k => hc j k L
  have sF : ∀ j k m, D j (D k (F m)) = D k (D j (F m)) := fun j k m => hc j k (F m)
  have e1 := sN 2 1; have e2 := sN 3 1; have e3 := sN 3 2
  have l1 := sL 2 1; have l2 := sL 3 1; have l3 := sL 3 2
  have a1 := sF 2 1 1; have a2 := sF 3 1 1; have a3 := sF 3 2 1
  have b1 := sF 2 1 2; have b2 := sF 3 1 2; have b3 := sF 3 2 2
  have c1 := sF 2 1 3; have c2 := sF 3 1 3; have c3 := sF 3 2 3
  unfold ricci
  have hch : christ D (gF N L F) (gFi N L F) = fun a b c => christ D (gF N L F) (gFi N L F) a b c :=
    rfl
  fin_cases i <;> first
    | (simp at hi; done)
    | (simp [Fin.sum_univ_four, christ, gF, gFi, curlDivF, div_eq_mul_inv, Derivation.leibniz, Derivation.leibniz_pow,
          Derivation.leibniz_inv, D_two, D_four, hN0, hL0, hF0, hN0', hL0', hF0', hN0'', hL0'', hF0'', e1, e2, e3, l1, l2, l3, a1, a2, a3, b1, b2, b3, c1, c2, c3]
       field_simp
       ring)

/-- **With `R₀₀ = 0`, `R₀ᵢ = 0` exactly when the weighted curl of the offsets has zero divergence.** -/
theorem ricci_0i_flow_iff (hN : N ≠ 0) (hL : L ≠ 0) (hN0 : D 0 N = 0) (hL0 : D 0 L = 0)
    (hF0 : ∀ i, D 0 (F i) = 0) (hc : ∀ i j x, D i (D j x) = D j (D i x))
    (h00 : ricci D (gF N L F) (gFi N L F) 0 0 = 0) (i : Fin 4) (hi : i ≠ 0) :
    ricci D (gF N L F) (gFi N L F) 0 i = 0 ↔ curlDivF D N L F i = 0 := by
  have h := ricci_0i_flow hN hL hN0 hL0 hF0 hc i hi
  rw [h00, mul_zero, add_zero] at h
  have hk : (2 * L * N) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hL) hN
  rw [h, div_eq_zero_iff, neg_eq_zero]
  exact ⟨fun h' => h'.resolve_right hk, fun h' => Or.inl h'⟩

/-- **The weighted curl rule for all spatial `i`**, the rule of `TurningBodyExact`
(`∂ⱼ[(N³/L)(∂ⱼFᵢ − ∂ᵢFⱼ)] = 0`), is exactly the vanishing of `R₀ᵢ` for all spatial `i`, given
`R₀₀ = 0`. -/
theorem ricci_0i_flow_all (hN : N ≠ 0) (hL : L ≠ 0) (hN0 : D 0 N = 0) (hL0 : D 0 L = 0)
    (hF0 : ∀ i, D 0 (F i) = 0) (hc : ∀ i j x, D i (D j x) = D j (D i x))
    (h00 : ricci D (gF N L F) (gFi N L F) 0 0 = 0) :
    (∀ i : Fin 4, i ≠ 0 → ricci D (gF N L F) (gFi N L F) 0 i = 0) ↔
      (∀ i : Fin 4, i ≠ 0 → curlDivF D N L F i = 0) :=
  ⟨fun h i hi => (ricci_0i_flow_iff hN hL hN0 hL0 hF0 hc h00 i hi).mp (h i hi),
    fun h i hi => (ricci_0i_flow_iff hN hL hN0 hL0 hF0 hc h00 i hi).mpr (h i hi)⟩

end

end TopDown.Einstein.SteadyMixedRicci
