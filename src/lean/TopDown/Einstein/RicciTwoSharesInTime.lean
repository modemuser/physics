import TopDown.Statics.Curvature.RicciHarmonic
import TopDown.Einstein.RicciTwoShares

/-!
# The Ricci tensor of the two shares' metric when the shares depend on time (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** EIN-047
**Shows:**
- Formalises top-down statements including christ_time, GamT_static, christ_shares_time, D_ratio, ricci_0i_time', ricci_0i_time.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Einstein.RicciTwoSharesInTime

open Finset TopDown.Statics.Curvature.RicciHarmonic TopDown.Einstein.RicciTwoShares

noncomputable section

variable {A : Type*} [Field A] [CharZero A]

/-- The table of Christoffel symbols of `diag(−N², B, B, B)` when `N`, `B` may depend on time. -/
def GamT (D : Fin 4 → Derivation ℚ A A) (N B : A) (a b c : Fin 4) : A :=
  if a = 0 then
    (if b = 0 ∧ c = 0 then D 0 N * N⁻¹
     else if b = 0 then D c N * N⁻¹
     else if c = 0 then D b N * N⁻¹
     else if b = c then D 0 B * (2 * N ^ 2)⁻¹ else 0)
  else if b = 0 ∧ c = 0 then N * D a N * B⁻¹
  else if b = 0 then (if a = c then D 0 B * (2 * B)⁻¹ else 0)
  else if c = 0 then (if a = b then D 0 B * (2 * B)⁻¹ else 0)
  else (if a = b then D c B * (2 * B)⁻¹ else 0) + (if a = c then D b B * (2 * B)⁻¹ else 0) -
    (if b = c then D a B * (2 * B)⁻¹ else 0)

/-- **Christoffel symbols of a metric** `diag(−N², B, B, B)`, `N` and `B` any functions. -/
theorem christ_time (D : Fin 4 → Derivation ℚ A A) {N B : A} (hN : N ≠ 0) (hB : B ≠ 0)
    (a b c : Fin 4) : christ D (met N B) (metInv N B) a b c = GamT D N B a b c := by
  unfold christ
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp [met, metInv, GamT, Derivation.leibniz_pow] <;>
    field_simp

/-- With static `N`, `B` the table is the static table `Gam`. -/
theorem GamT_static (D : Fin 4 → Derivation ℚ A A) {N B : A} (hN0 : D 0 N = 0)
    (hB0 : D 0 B = 0) (a b c : Fin 4) : GamT D N B a b c = Gam D N B a b c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [GamT, Gam, hN0, hB0]

variable {D : Fin 4 → Derivation ℚ A A} {a w : A}

/-- The Christoffel symbols of the shares' metric, no share static. -/
lemma christ_shares_time (ha : a ≠ 0) (hw : w ≠ 0) :
    christ D (gS a w) (gSi a w) = GamT D (Ns a w) (Bs w) := by
  funext i b c
  exact christ_time D (Ns_ne ha hw) (Bs_ne hw) i b c

/-- `Dᵢ(D₀ω/α)` written out. -/
lemma D_ratio (ha : a ≠ 0) (i : Fin 4) :
    D i (D 0 w / a) = (D i (D 0 w) * a - D 0 w * D i a) / a ^ 2 := by
  simp [div_eq_mul_inv, Derivation.leibniz, Derivation.leibniz_inv]
  field_simp
  ring

set_option maxHeartbeats 3200000 in
/-- **`R₀ᵢ` with the derivative written out**, spatial `i`:
`R₀ᵢ = −4·(α/ω)·(DᵢD₀ω·α − D₀ω·Dᵢα)/α²`. -/
theorem ricci_0i_time' (ha : a ≠ 0) (hw : w ≠ 0)
    (hc : ∀ i j x, D i (D j x) = D j (D i x)) (i : Fin 4) (hi : i ≠ 0) :
    ricci D (gS a w) (gSi a w) 0 i =
      -4 * (a / w) * ((D i (D 0 w) * a - D 0 w * D i a) / a ^ 2) := by
  have h1a : D 1 (D 0 a) = D 0 (D 1 a) := hc 1 0 a
  have h2a : D 2 (D 0 a) = D 0 (D 2 a) := hc 2 0 a
  have h3a : D 3 (D 0 a) = D 0 (D 3 a) := hc 3 0 a
  have h1w : D 1 (D 0 w) = D 0 (D 1 w) := hc 1 0 w
  have h2w : D 2 (D 0 w) = D 0 (D 2 w) := hc 2 0 w
  have h3w : D 3 (D 0 w) = D 0 (D 3 w) := hc 3 0 w
  unfold ricci
  rw [christ_shares_time ha hw]
  fin_cases i <;> first
    | (simp at hi; done)
    | (simp [Fin.sum_univ_four, GamT, Ns, Bs, Derivation.leibniz,
          Derivation.leibniz_pow, Derivation.leibniz_inv, D_two, D_four, h1a, h2a, h3a,
          h1w, h2w, h3w]
       field_simp
       ring)

/-- **`R₀ᵢ = −4·(α/ω)·Dᵢ(D₀ω/α)`**, spatial `i`, shares depending on time. -/
theorem ricci_0i_time (ha : a ≠ 0) (hw : w ≠ 0)
    (hc : ∀ i j x, D i (D j x) = D j (D i x)) (i : Fin 4) (hi : i ≠ 0) :
    ricci D (gS a w) (gSi a w) 0 i = -4 * (a / w) * D i (D 0 w / a) := by
  rw [ricci_0i_time' ha hw hc i hi, D_ratio ha]

set_option maxHeartbeats 3200000 in
/-- **`Rᵢ₀ = −4·(α/ω)·Dᵢ(D₀ω/α)`**, the other order of the indices. -/
theorem ricci_i0_time (ha : a ≠ 0) (hw : w ≠ 0)
    (hc : ∀ i j x, D i (D j x) = D j (D i x)) (i : Fin 4) (hi : i ≠ 0) :
    ricci D (gS a w) (gSi a w) i 0 = -4 * (a / w) * D i (D 0 w / a) := by
  have h1w : D 1 (D 0 w) = D 0 (D 1 w) := hc 1 0 w
  have h2w : D 2 (D 0 w) = D 0 (D 2 w) := hc 2 0 w
  have h3w : D 3 (D 0 w) = D 0 (D 3 w) := hc 3 0 w
  rw [D_ratio ha]
  unfold ricci
  rw [christ_shares_time ha hw]
  fin_cases i <;> first
    | (simp at hi; done)
    | (simp [Fin.sum_univ_four, GamT, Ns, Bs, Derivation.leibniz,
          Derivation.leibniz_pow, Derivation.leibniz_inv, D_two, D_four, h1w, h2w, h3w]
       field_simp
       ring)

/-- **`R₀ᵢ = 0` for all spatial `i` exactly when `Dᵢ(D₀ω/α) = 0` for all spatial `i`.** -/
theorem ricci_0i_time_zero_iff (ha : a ≠ 0) (hw : w ≠ 0)
    (hc : ∀ i j x, D i (D j x) = D j (D i x)) :
    (∀ i : Fin 4, i ≠ 0 → ricci D (gS a w) (gSi a w) 0 i = 0) ↔
      (∀ i : Fin 4, i ≠ 0 → D i (D 0 w / a) = 0) := by
  have hk : (-4 : A) * (a / w) ≠ 0 := mul_ne_zero (by norm_num) (div_ne_zero ha hw)
  constructor
  · intro h i hi
    have := h i hi
    rw [ricci_0i_time ha hw hc i hi] at this
    exact (mul_eq_zero.mp this).resolve_left hk
  · intro h i hi
    rw [ricci_0i_time ha hw hc i hi, h i hi, mul_zero]

/-- **Static check.** If `D 0 ω = 0` then `R₀ᵢ = 0`, as in `RicciTwoShares.ricci_0i_shares`. -/
theorem ricci_0i_time_static (ha : a ≠ 0) (hw : w ≠ 0)
    (hc : ∀ i j x, D i (D j x) = D j (D i x)) (hw0 : D 0 w = 0) (i : Fin 4) (hi : i ≠ 0) :
    ricci D (gS a w) (gSi a w) 0 i = 0 := by
  rw [ricci_0i_time ha hw hc i hi, hw0]
  simp

set_option maxHeartbeats 6400000 in
/-- **`G₀₀ = (α/ω)²·(12·(D₀ω/α)² − Δω/(4ω⁵))`**, with `R = Σ_m g^{mm} R_mm` and
`G₀₀ = R₀₀ − ½·g₀₀·R`. -/
theorem einstein_00_time (ha : a ≠ 0) (hw : w ≠ 0) :
    ricci D (gS a w) (gSi a w) 0 0 -
        (1 / 2) * gS a w 0 0 * ∑ m, gSi a w m m * ricci D (gS a w) (gSi a w) m m =
      (a / w) ^ 2 * (12 * (D 0 w / a) ^ 2 - lap D w / (4 * w ^ 5)) := by
  unfold ricci
  rw [christ_shares_time ha hw]
  simp [Fin.sum_univ_four, gS, gSi, met, metInv, GamT, Ns, Bs, lap, Derivation.leibniz,
    Derivation.leibniz_pow, Derivation.leibniz_inv, D_two, D_four]
  field_simp
  ring

end

end TopDown.Einstein.RicciTwoSharesInTime
