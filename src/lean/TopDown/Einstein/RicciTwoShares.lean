import TopDown.Statics.Curvature.RicciHarmonic

/-!
# The Ricci tensor of a static metric written with two shares (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** EIN-047, MAT-002
**Shows:**
- Formalises top-down statements including Ns_ne, Bs_ne, D0_Ns, D0_Bs, christ_shares, ricci_00_shares.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
- Not adopted and in no paper (to be decided); a lattice with two share-fields is not built.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Einstein.RicciTwoShares

open Finset TopDown.Statics.Curvature.RicciHarmonic

noncomputable section

variable {A : Type*} [Field A] [CharZero A]

/-- Clock factor `N = α/ω`. -/
def Ns (a w : A) : A := a * w⁻¹
/-- Ruler factor `B = (2ω)⁴`. -/
def Bs (w : A) : A := (2 * w) ^ 4

/-- The metric of the two shares. -/
def gS (a w : A) : Fin 4 → Fin 4 → A := met (Ns a w) (Bs w)
/-- Its inverse. -/
def gSi (a w : A) : Fin 4 → Fin 4 → A := metInv (Ns a w) (Bs w)

/-- `∇f·∇g = D₁f·D₁g + D₂f·D₂g + D₃f·D₃g`. -/
def dot (D : Fin 4 → Derivation ℚ A A) (f g : A) : A :=
  D 1 f * D 1 g + D 2 f * D 2 g + D 3 f * D 3 g

variable {D : Fin 4 → Derivation ℚ A A} {a w : A}

omit [CharZero A] in
lemma Ns_ne (ha : a ≠ 0) (hw : w ≠ 0) : Ns a w ≠ 0 := mul_ne_zero ha (inv_ne_zero hw)

lemma Bs_ne (hw : w ≠ 0) : Bs w ≠ 0 := pow_ne_zero 4 (mul_ne_zero two_ne_zero hw)

lemma D0_Ns (ha0 : D 0 a = 0) (hw0 : D 0 w = 0) : D 0 (Ns a w) = 0 := by
  simp [Ns, Derivation.leibniz, Derivation.leibniz_inv, ha0, hw0]

lemma D0_Bs (hw0 : D 0 w = 0) : D 0 (Bs w) = 0 := by
  simp [Bs, Derivation.leibniz_pow, Derivation.leibniz, D_two, hw0]

/-- The Christoffel symbols of the shares' metric, as a function. -/
lemma christ_shares (ha : a ≠ 0) (hw : w ≠ 0) (ha0 : D 0 a = 0) (hw0 : D 0 w = 0) :
    christ D (gS a w) (gSi a w) = Gam D (Ns a w) (Bs w) := by
  funext i b c
  exact christ_static D (Ns_ne ha hw) (Bs_ne hw) (D0_Ns ha0 hw0) (D0_Bs hw0) i b c

set_option maxHeartbeats 1600000 in
/-- **`R₀₀ = α·(ω·Δα − α·Δω)/(16·ω⁷)`.** -/
theorem ricci_00_shares (ha : a ≠ 0) (hw : w ≠ 0) (ha0 : D 0 a = 0) (hw0 : D 0 w = 0) :
    ricci D (gS a w) (gSi a w) 0 0 = a * (w * lap D a - a * lap D w) / (16 * w ^ 7) := by
  unfold ricci
  rw [christ_shares ha hw ha0 hw0]
  simp [Fin.sum_univ_four, Gam, Ns, Bs, lap, Derivation.leibniz, Derivation.leibniz_pow,
    Derivation.leibniz_inv, D_two]
  field_simp
  ring

/-- **`R₀ᵢ = 0` and `Rᵢ₀ = 0`.** -/
theorem ricci_0i_shares (ha : a ≠ 0) (hw : w ≠ 0) (ha0 : D 0 a = 0) (hw0 : D 0 w = 0)
    (hc : ∀ i j x, D i (D j x) = D j (D i x)) (c : Fin 4) (hc0 : c ≠ 0) :
    ricci D (gS a w) (gSi a w) 0 c = 0 ∧ ricci D (gS a w) (gSi a w) c 0 = 0 := by
  have ha0' : ∀ i, D 0 (D i a) = 0 := fun i => by rw [hc 0 i, ha0, map_zero]
  have hw0' : ∀ i, D 0 (D i w) = 0 := fun i => by rw [hc 0 i, hw0, map_zero]
  unfold ricci
  rw [christ_shares ha hw ha0 hw0]
  fin_cases c <;> first
    | (simp at hc0; done)
    | (constructor <;>
        simp [Fin.sum_univ_four, Gam, Ns, Bs, Derivation.leibniz, Derivation.leibniz_pow,
          Derivation.leibniz_inv, D_two, D_four, ha0, hw0, ha0', hw0'])

set_option maxHeartbeats 3200000 in
/-- **`R_ij` for the two shares**, spatial `i, j`:
`R_ij = −(α·DᵢDⱼω + ω·DᵢDⱼα − 3(Dᵢα·Dⱼω + Dⱼα·Dᵢω))/(α·ω) − δᵢⱼ·2(α·Δω + ∇α·∇ω)/(α·ω)`. -/
theorem ricci_ij_shares (ha : a ≠ 0) (hw : w ≠ 0) (ha0 : D 0 a = 0) (hw0 : D 0 w = 0)
    (hc : ∀ i j x, D i (D j x) = D j (D i x)) (b c : Fin 4) (hb : b ≠ 0) (hc0 : c ≠ 0) :
    ricci D (gS a w) (gSi a w) b c =
      -(a * D b (D c w) + w * D b (D c a) - 3 * (D b a * D c w + D c a * D b w)) / (a * w) -
        (if b = c then 2 * (a * lap D w + dot D a w) / (a * w) else 0) := by
  have h21 : D 2 (D 1 a) = D 1 (D 2 a) := hc 2 1 a
  have h31 : D 3 (D 1 a) = D 1 (D 3 a) := hc 3 1 a
  have h32 : D 3 (D 2 a) = D 2 (D 3 a) := hc 3 2 a
  have k21 : D 2 (D 1 w) = D 1 (D 2 w) := hc 2 1 w
  have k31 : D 3 (D 1 w) = D 1 (D 3 w) := hc 3 1 w
  have k32 : D 3 (D 2 w) = D 2 (D 3 w) := hc 3 2 w
  unfold ricci
  rw [christ_shares ha hw ha0 hw0]
  fin_cases b <;> fin_cases c <;> first
    | (simp at hb; done)
    | (simp at hc0; done)
    | (simp [Fin.sum_univ_four, Gam, Ns, Bs, lap, dot, Derivation.leibniz,
          Derivation.leibniz_pow, Derivation.leibniz_inv, D_two, D_four, h21, h31, h32,
          k21, k31, k32]
       field_simp
       ring)

/-- **The spatial trace**: `R₁₁ + R₂₂ + R₃₃ = −(ω·Δα + 7·α·Δω)/(α·ω)`. -/
theorem ricci_trace_shares (ha : a ≠ 0) (hw : w ≠ 0) (ha0 : D 0 a = 0) (hw0 : D 0 w = 0)
    (hc : ∀ i j x, D i (D j x) = D j (D i x)) :
    ricci D (gS a w) (gSi a w) 1 1 + ricci D (gS a w) (gSi a w) 2 2 +
        ricci D (gS a w) (gSi a w) 3 3 =
      -(w * lap D a + 7 * a * lap D w) / (a * w) := by
  rw [ricci_ij_shares ha hw ha0 hw0 hc 1 1 (by decide) (by decide),
    ricci_ij_shares ha hw ha0 hw0 hc 2 2 (by decide) (by decide),
    ricci_ij_shares ha hw ha0 hw0 hc 3 3 (by decide) (by decide)]
  simp only [ite_true, lap, dot]
  field_simp
  ring

/-- **Both shares harmonic ⇒ `R₀₀ = 0` and the spatial trace is `0`.** -/
theorem shares_vacuum_scalar (ha : a ≠ 0) (hw : w ≠ 0) (ha0 : D 0 a = 0) (hw0 : D 0 w = 0)
    (hc : ∀ i j x, D i (D j x) = D j (D i x)) (hla : lap D a = 0) (hlw : lap D w = 0) :
    ricci D (gS a w) (gSi a w) 0 0 = 0 ∧
      ricci D (gS a w) (gSi a w) 1 1 + ricci D (gS a w) (gSi a w) 2 2 +
        ricci D (gS a w) (gSi a w) 3 3 = 0 := by
  rw [ricci_00_shares ha hw ha0 hw0, ricci_trace_shares ha hw ha0 hw0 hc, hla, hlw]
  simp

/-- **`R₀₀ = 0` and spatial trace `= 0` exactly when both shares are harmonic.** -/
theorem shares_vacuum_scalar_iff (ha : a ≠ 0) (hw : w ≠ 0) (ha0 : D 0 a = 0) (hw0 : D 0 w = 0)
    (hc : ∀ i j x, D i (D j x) = D j (D i x)) :
    (ricci D (gS a w) (gSi a w) 0 0 = 0 ∧
      ricci D (gS a w) (gSi a w) 1 1 + ricci D (gS a w) (gSi a w) 2 2 +
        ricci D (gS a w) (gSi a w) 3 3 = 0) ↔ (lap D a = 0 ∧ lap D w = 0) := by
  refine ⟨fun ⟨h00, htr⟩ => ?_, fun ⟨hla, hlw⟩ => shares_vacuum_scalar ha hw ha0 hw0 hc hla hlw⟩
  rw [ricci_00_shares ha hw ha0 hw0] at h00
  rw [ricci_trace_shares ha hw ha0 hw0 hc] at htr
  have hw7 : (16 : A) * w ^ 7 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 7 hw)
  have haw : a * w ≠ 0 := mul_ne_zero ha hw
  have e1 : w * lap D a - a * lap D w = 0 := by
    rcases div_eq_zero_iff.mp h00 with h | h
    · exact (mul_eq_zero.mp h).resolve_left ha
    · exact absurd h hw7
  have e2 : w * lap D a + 7 * a * lap D w = 0 := by
    rcases div_eq_zero_iff.mp htr with h | h
    · exact neg_eq_zero.mp h
    · exact absurd h haw
  have e3 : a * lap D w = 0 := by
    have : (8 : A) * (a * lap D w) = 0 := by linear_combination e2 - e1
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  have hlw : lap D w = 0 := (mul_eq_zero.mp e3).resolve_left ha
  have hla : lap D a = 0 := by
    rw [hlw, mul_zero, sub_zero] at e1
    exact (mul_eq_zero.mp e1).resolve_left hw
  exact ⟨hla, hlw⟩

/-- **Check against the counts' metric.** With `α = (1 − P)/2`, `ω = (1 + P)/2` the shares'
metric is the counts' metric of `RicciHarmonic.lean`. -/
theorem gS_counts (P : A) :
    gS ((1 - P) / 2) ((1 + P) / 2) = gC P ∧ gSi ((1 - P) / 2) ((1 + P) / 2) = gCi P := by
  have hN : Ns ((1 - P) / 2) ((1 + P) / 2) = Nc P := by
    unfold Ns Nc
    by_cases h : 1 + P = 0
    · simp [h]
    · field_simp
  have hB : Bs ((1 + P) / 2) = Bc P := by
    unfold Bs Bc
    congr 1
    field_simp
  unfold gS gSi gC gCi
  rw [hN, hB]
  exact ⟨rfl, rfl⟩

/-- **Check against `ricci_ij_harmonic`.** For harmonic static `P` and spatial `i, j`, the
formula of `ricci_ij_shares` at `α = (1 − P)/2`, `ω = (1 + P)/2` is the formula of
`RicciHarmonic.ricci_ij_harmonic`: `2(P·DᵢDⱼP − 3pᵢpⱼ + δᵢⱼ|∇P|²)/((1 + P)(1 − P))`. -/
theorem ricci_ij_shares_counts {P : A} (hH : 1 + P ≠ 0) (hT : 1 - P ≠ 0) (h0 : D 0 P = 0)
    (hc : ∀ i j x, D i (D j x) = D j (D i x)) (hharm : lap D P = 0) (b c : Fin 4) (hb : b ≠ 0)
    (hc0 : c ≠ 0) :
    ricci D (gS ((1 - P) / 2) ((1 + P) / 2)) (gSi ((1 - P) / 2) ((1 + P) / 2)) b c =
      2 * (P * D b (D c P) - 3 * D b P * D c P + (if b = c then grad2 D P else 0)) /
          ((1 + P) * (1 - P)) := by
  have hT' : (1 - P) / 2 ≠ 0 := div_ne_zero hT two_ne_zero
  have hH' : (1 + P) / 2 ≠ 0 := div_ne_zero hH two_ne_zero
  have dT : ∀ i, D i ((1 - P) / 2) = -(D i P) / 2 := fun i => by
    rw [Derivation.leibniz_div_const _ _ _ (D_two D i)]; simp [div_eq_inv_mul]
  have dH : ∀ i, D i ((1 + P) / 2) = D i P / 2 := fun i => by
    rw [Derivation.leibniz_div_const _ _ _ (D_two D i)]; simp [div_eq_inv_mul]
  have ddT : ∀ i j, D i (D j ((1 - P) / 2)) = -(D i (D j P)) / 2 := fun i j => by
    rw [dT, Derivation.leibniz_div_const _ _ _ (D_two D i)]; simp [div_eq_inv_mul]
  have ddH : ∀ i j, D i (D j ((1 + P) / 2)) = D i (D j P) / 2 := fun i j => by
    rw [dH, Derivation.leibniz_div_const _ _ _ (D_two D i)]; simp [div_eq_inv_mul]
  have hT0 : D 0 ((1 - P) / 2) = 0 := by rw [dT, h0]; simp
  have hH0 : D 0 ((1 + P) / 2) = 0 := by rw [dH, h0]; simp
  have hlH : lap D ((1 + P) / 2) = 0 := by
    unfold lap at hharm ⊢
    rw [ddH, ddH, ddH, ← add_div, ← add_div, hharm, zero_div]
  rw [ricci_ij_shares hT' hH' hT0 hH0 hc b c hb hc0, hlH]
  simp only [ddT, ddH]
  simp only [dot, grad2, dT, dH]
  by_cases hbc : b = c
  · simp only [hbc, ite_true]; field_simp; ring
  · simp only [hbc, ite_false]; field_simp; ring

end

end TopDown.Einstein.RicciTwoShares
