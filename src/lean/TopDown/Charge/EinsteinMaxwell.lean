import TopDown.Statics.Curvature.RicciHarmonic
import TopDown.Einstein.RicciTwoShares

/-!
# Einstein's equations with charge, for the readings of the two tables (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** MAT-014
**Shows:**
- Formalises top-down statements including christ_L, ricci_00_general, ricci_0i_general, ricci_ij_general, D0_inv, balanced_ricci_00.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Charge.EinsteinMaxwell

open Finset TopDown.Statics.Curvature.RicciHarmonic TopDown.Einstein.RicciTwoShares

noncomputable section

variable {A : Type*} [Field A] [CharZero A] {D : Fin 4 → Derivation ℚ A A}

/-- The metric with clock `N` and ruler `L`: `diag(−N², L², L², L²)`. -/
def gL (N L : A) : Fin 4 → Fin 4 → A := met N (L ^ 2)
/-- Its inverse. -/
def gLi (N L : A) : Fin 4 → Fin 4 → A := metInv N (L ^ 2)

/-- The Christoffel symbols of the metric with clock `N` and ruler `L`, as a function. -/
lemma christ_L {N L : A} (hN : N ≠ 0) (hL : L ≠ 0) (hN0 : D 0 N = 0) (hL0 : D 0 L = 0) :
    christ D (gL N L) (gLi N L) = Gam D N (L ^ 2) := by
  funext i b c
  exact christ_static D hN (pow_ne_zero 2 hL) hN0 (by simp [Derivation.leibniz_pow, hL0]) i b c

set_option maxHeartbeats 1600000 in
/-- **`R₀₀` for any static clock and ruler**: `R₀₀ = N·(ΔN + ∇L·∇N/L)/L²`. -/
theorem ricci_00_general {N L : A} (hN : N ≠ 0) (hL : L ≠ 0) (hN0 : D 0 N = 0)
    (hL0 : D 0 L = 0) :
    ricci D (gL N L) (gLi N L) 0 0 = N * (lap D N + dot D L N / L) / L ^ 2 := by
  unfold ricci
  rw [christ_L hN hL hN0 hL0]
  simp [Fin.sum_univ_four, Gam, lap, dot, Derivation.leibniz, Derivation.leibniz_pow,
    Derivation.leibniz_inv]
  field_simp
  ring

/-- **`R₀ᵢ = 0` and `Rᵢ₀ = 0` for any static clock and ruler.** -/
theorem ricci_0i_general {N L : A} (hN : N ≠ 0) (hL : L ≠ 0) (hN0 : D 0 N = 0)
    (hL0 : D 0 L = 0) (hc : ∀ i j x, D i (D j x) = D j (D i x)) (c : Fin 4) (hc0 : c ≠ 0) :
    ricci D (gL N L) (gLi N L) 0 c = 0 ∧ ricci D (gL N L) (gLi N L) c 0 = 0 := by
  have hN0' : ∀ i, D 0 (D i N) = 0 := fun i => by rw [hc 0 i, hN0, map_zero]
  have hL0' : ∀ i, D 0 (D i L) = 0 := fun i => by rw [hc 0 i, hL0, map_zero]
  unfold ricci
  rw [christ_L hN hL hN0 hL0]
  fin_cases c <;> first
    | (simp at hc0; done)
    | (constructor <;>
        simp [Fin.sum_univ_four, Gam, Derivation.leibniz, Derivation.leibniz_pow,
          Derivation.leibniz_inv, D_two, hN0, hL0, hN0', hL0'])

set_option maxHeartbeats 3200000 in
/-- **`R_ij` for any static clock and ruler**, spatial `i, j`:
`R_ij = −DᵢDⱼL/L + 2·DᵢL·DⱼL/L² − (DᵢDⱼN − (DᵢN·DⱼL + DⱼN·DᵢL)/L)/N − δᵢⱼ·(ΔL/L + ∇L·∇N/(L·N))`. -/
theorem ricci_ij_general {N L : A} (hN : N ≠ 0) (hL : L ≠ 0) (hN0 : D 0 N = 0)
    (hL0 : D 0 L = 0) (hc : ∀ i j x, D i (D j x) = D j (D i x)) (b c : Fin 4) (hb : b ≠ 0)
    (hc0 : c ≠ 0) :
    ricci D (gL N L) (gLi N L) b c =
      -D b (D c L) / L + 2 * D b L * D c L / L ^ 2 -
          (D b (D c N) - (D b N * D c L + D c N * D b L) / L) / N -
        (if b = c then lap D L / L + dot D L N / (L * N) else 0) := by
  have h21 : D 2 (D 1 N) = D 1 (D 2 N) := hc 2 1 N
  have h31 : D 3 (D 1 N) = D 1 (D 3 N) := hc 3 1 N
  have h32 : D 3 (D 2 N) = D 2 (D 3 N) := hc 3 2 N
  have k21 : D 2 (D 1 L) = D 1 (D 2 L) := hc 2 1 L
  have k31 : D 3 (D 1 L) = D 1 (D 3 L) := hc 3 1 L
  have k32 : D 3 (D 2 L) = D 2 (D 3 L) := hc 3 2 L
  unfold ricci
  rw [christ_L hN hL hN0 hL0]
  fin_cases b <;> fin_cases c <;> first
    | (simp at hb; done)
    | (simp at hc0; done)
    | (simp [Fin.sum_univ_four, Gam, lap, dot, Derivation.leibniz,
          Derivation.leibniz_pow, Derivation.leibniz_inv, D_two, h21, h31, h32,
          k21, k31, k32]
       field_simp
       ring)

/-! ## The balanced case: Majumdar–Papapetrou -/

/-- The right-hand sides of Einstein's equations with an electric potential `Φ` alone, for the
clock `N` and ruler `L`: `R₀₀ = |∇Φ|²/L²`, `R₀ᵢ = 0`, `R_ij = (δᵢⱼ|∇Φ|² − 2DᵢΦ·DⱼΦ)/N²`. -/
def emRhs (D : Fin 4 → Derivation ℚ A A) (N L Φ : A) (b c : Fin 4) : A :=
  if b = 0 ∧ c = 0 then grad2 D Φ / L ^ 2
  else if b = 0 ∨ c = 0 then 0
  else ((if b = c then grad2 D Φ else 0) - 2 * D b Φ * D c Φ) / N ^ 2

variable {ψ : A}

lemma D0_inv (h0 : D 0 ψ = 0) : D 0 ψ⁻¹ = 0 := by simp [Derivation.leibniz_inv, h0]

set_option maxHeartbeats 1600000 in
/-- **Balanced, `R₀₀`.** For `ψ` static, non-zero and harmonic in space, clock `1/ψ`, ruler `ψ`
and potential `1 − 1/ψ` give `R₀₀ = |∇Φ|²/B` with `B = ψ²`. -/
theorem balanced_ricci_00 (hψ : ψ ≠ 0) (h0 : D 0 ψ = 0) (hharm : lap D ψ = 0) :
    ricci D (gL ψ⁻¹ ψ) (gLi ψ⁻¹ ψ) 0 0 = grad2 D (1 - ψ⁻¹) / ψ ^ 2 := by
  have h3 : D 3 (D 3 ψ) = -D 1 (D 1 ψ) - D 2 (D 2 ψ) := by
    unfold lap at hharm; linear_combination hharm
  rw [ricci_00_general (inv_ne_zero hψ) hψ (D0_inv h0) h0]
  simp [lap, dot, grad2, Derivation.leibniz, Derivation.leibniz_pow, Derivation.leibniz_inv, h3]
  field_simp
  ring

/-- **Balanced, `R₀ᵢ = 0`** (and `Rᵢ₀ = 0`). -/
theorem balanced_ricci_0i (hψ : ψ ≠ 0) (h0 : D 0 ψ = 0)
    (hc : ∀ i j x, D i (D j x) = D j (D i x)) (c : Fin 4) (hc0 : c ≠ 0) :
    ricci D (gL ψ⁻¹ ψ) (gLi ψ⁻¹ ψ) 0 c = 0 ∧ ricci D (gL ψ⁻¹ ψ) (gLi ψ⁻¹ ψ) c 0 = 0 :=
  ricci_0i_general (inv_ne_zero hψ) hψ (D0_inv h0) h0 hc c hc0

set_option maxHeartbeats 3200000 in
/-- **Balanced, `R_ij`.** For spatial `i, j`, `R_ij = (δᵢⱼ|∇Φ|² − 2DᵢΦ·DⱼΦ)/N²` with
`N = 1/ψ`, `Φ = 1 − 1/ψ`. -/
theorem balanced_ricci_ij (hψ : ψ ≠ 0) (h0 : D 0 ψ = 0) (hharm : lap D ψ = 0)
    (hc : ∀ i j x, D i (D j x) = D j (D i x)) (b c : Fin 4) (hb : b ≠ 0) (hc0 : c ≠ 0) :
    ricci D (gL ψ⁻¹ ψ) (gLi ψ⁻¹ ψ) b c =
      ((if b = c then grad2 D (1 - ψ⁻¹) else 0) - 2 * D b (1 - ψ⁻¹) * D c (1 - ψ⁻¹)) /
        (ψ⁻¹) ^ 2 := by
  have h3 : D 3 (D 3 ψ) = -D 1 (D 1 ψ) - D 2 (D 2 ψ) := by
    unfold lap at hharm; linear_combination hharm
  rw [ricci_ij_general (inv_ne_zero hψ) hψ (D0_inv h0) h0 hc b c hb hc0]
  by_cases hbc : b = c
  · subst hbc
    simp [lap, dot, grad2, Derivation.leibniz, Derivation.leibniz_pow, Derivation.leibniz_inv,
      h3]
    field_simp
    ring
  · simp [hbc, Derivation.leibniz, Derivation.leibniz_pow, Derivation.leibniz_inv]
    field_simp
    ring

/-- **Any number of bodies (Majumdar–Papapetrou).** For every static, non-zero `ψ` harmonic in
space, all components of Einstein's equations with charge hold: `R_bc = emRhs b c` for clock
`1/ψ`, ruler `ψ`, potential `1 − 1/ψ`. -/
theorem balanced_any_number_of_bodies (hψ : ψ ≠ 0) (h0 : D 0 ψ = 0) (hharm : lap D ψ = 0)
    (hc : ∀ i j x, D i (D j x) = D j (D i x)) (b c : Fin 4) :
    ricci D (gL ψ⁻¹ ψ) (gLi ψ⁻¹ ψ) b c = emRhs D ψ⁻¹ ψ (1 - ψ⁻¹) b c := by
  unfold emRhs
  by_cases hb : b = 0
  · by_cases hc0 : c = 0
    · subst hb; subst hc0; simpa using balanced_ricci_00 hψ h0 hharm
    · subst hb; simp [hc0, (balanced_ricci_0i hψ h0 hc c hc0).1]
  · by_cases hc0 : c = 0
    · subst hc0; simp [hb, (balanced_ricci_0i hψ h0 hc b hb).2]
    · simp [hb, hc0, balanced_ricci_ij hψ h0 hharm hc b c hb hc0]

/-- **Gauss's law in the balanced field.** `Σᵢ Dᵢ(ψ²·DᵢΦ) = 0` for `Φ = 1 − 1/ψ` and `ψ`
harmonic: here `√−g·g⁰⁰·gⁱⁱ = −ψ²`, so the electric field has no divergence away from sources. -/
theorem balanced_gauss (hψ : ψ ≠ 0) (hharm : lap D ψ = 0) :
    D 1 (ψ ^ 2 * D 1 (1 - ψ⁻¹)) + D 2 (ψ ^ 2 * D 2 (1 - ψ⁻¹)) +
      D 3 (ψ ^ 2 * D 3 (1 - ψ⁻¹)) = 0 := by
  have e : ∀ i, ψ ^ 2 * D i (1 - ψ⁻¹) = D i ψ := fun i => by
    simp [Derivation.leibniz_inv]; field_simp
  rw [e, e, e]
  simpa [lap] using hharm

/-! ## Two tables with one shape: the leftover -/

variable {a b g : A}

/-- Ruler of two tables with one shape: `L = (1 + a·g)(1 + b·g)`. -/
def Lsh (a b g : A) : A := (1 + a * g) * (1 + b * g)
/-- Clock of two tables with one shape: `N = (1 − a·g·b·g)/L`. -/
def Nsh (a b g : A) : A := (1 - a * g * (b * g)) / Lsh a b g
/-- Potential of two tables with one shape: `Φ = (a·g − b·g)/L`. -/
def Phish (a b g : A) : A := (a * g - b * g) / Lsh a b g

/-- `g·DᵢDⱼg − 3·Dᵢg·Dⱼg + δᵢⱼ|∇g|²`: the shape's own term, the one of
`RicciHarmonic.ricci_ij_harmonic`. -/
def shapeTerm (D : Fin 4 → Derivation ℚ A A) (g : A) (i j : Fin 4) : A :=
  g * D i (D j g) - 3 * D i g * D j g + (if i = j then grad2 D g else 0)

omit [CharZero A] in
lemma Lsh_ne (h1 : 1 + a * g ≠ 0) (h2 : 1 + b * g ≠ 0) : Lsh a b g ≠ 0 := mul_ne_zero h1 h2

omit [CharZero A] in
lemma Nsh_ne (h1 : 1 + a * g ≠ 0) (h2 : 1 + b * g ≠ 0) (h3 : 1 - a * b * g ^ 2 ≠ 0) :
    Nsh a b g ≠ 0 := by
  unfold Nsh
  refine div_ne_zero ?_ (Lsh_ne h1 h2)
  intro h; apply h3; linear_combination h

lemma D0_Lsh (ha : ∀ i, D i a = 0) (hb : ∀ i, D i b = 0) (h0 : D 0 g = 0) :
    D 0 (Lsh a b g) = 0 := by
  simp [Lsh, Derivation.leibniz, ha, hb, h0]

lemma D0_Nsh (ha : ∀ i, D i a = 0) (hb : ∀ i, D i b = 0) (h0 : D 0 g = 0) :
    D 0 (Nsh a b g) = 0 := by
  simp [Nsh, Lsh, div_eq_mul_inv, Derivation.leibniz, Derivation.leibniz_inv, ha, hb, h0]

set_option maxHeartbeats 3200000 in
/-- **One shape, `R₀₀`: no leftover.** For constants `a, b` and `g` static and harmonic, the
two tables' clock, ruler and potential give `R₀₀ = |∇Φ|²/L²` exactly. -/
theorem one_shape_ricci_00 (ha : ∀ i, D i a = 0) (hb : ∀ i, D i b = 0) (h0 : D 0 g = 0)
    (hharm : lap D g = 0) (h1 : 1 + a * g ≠ 0) (h2 : 1 + b * g ≠ 0)
    (h3 : 1 - a * b * g ^ 2 ≠ 0) :
    ricci D (gL (Nsh a b g) (Lsh a b g)) (gLi (Nsh a b g) (Lsh a b g)) 0 0 =
      emRhs D (Nsh a b g) (Lsh a b g) (Phish a b g) 0 0 := by
  have h33 : D 3 (D 3 g) = -D 1 (D 1 g) - D 2 (D 2 g) := by
    unfold lap at hharm; linear_combination hharm
  have h3' : 1 - a * g * (b * g) ≠ 0 := by intro h; apply h3; linear_combination h
  rw [ricci_00_general (Nsh_ne h1 h2 h3) (Lsh_ne h1 h2) (D0_Nsh ha hb h0) (D0_Lsh ha hb h0)]
  simp [emRhs, Nsh, Lsh, Phish, lap, dot, grad2, div_eq_mul_inv, Derivation.leibniz,
    Derivation.leibniz_pow, Derivation.leibniz_inv, ha, hb, h33]
  field_simp
  ring_nf
  simp

/-- **One shape, `R₀ᵢ = 0`** (and `Rᵢ₀ = 0`): no leftover. -/
theorem one_shape_ricci_0i (ha : ∀ i, D i a = 0) (hb : ∀ i, D i b = 0) (h0 : D 0 g = 0)
    (h1 : 1 + a * g ≠ 0) (h2 : 1 + b * g ≠ 0) (h3 : 1 - a * b * g ^ 2 ≠ 0)
    (hc : ∀ i j x, D i (D j x) = D j (D i x)) (c : Fin 4) (hc0 : c ≠ 0) :
    ricci D (gL (Nsh a b g) (Lsh a b g)) (gLi (Nsh a b g) (Lsh a b g)) 0 c = 0 ∧
      ricci D (gL (Nsh a b g) (Lsh a b g)) (gLi (Nsh a b g) (Lsh a b g)) c 0 = 0 :=
  ricci_0i_general (Nsh_ne h1 h2 h3) (Lsh_ne h1 h2) (D0_Nsh ha hb h0) (D0_Lsh ha hb h0) hc c hc0

set_option maxHeartbeats 6400000 in
/-- **One shape, `R_ij`: the leftover.** For spatial `i, j`,
`R_ij − (δᵢⱼ|∇Φ|² − 2DᵢΦ·DⱼΦ)/N² = 2ab·(g·DᵢDⱼg − 3·Dᵢg·Dⱼg + δᵢⱼ|∇g|²)/(1 − ab·g²)`. -/
theorem one_shape_ricci_ij (ha : ∀ i, D i a = 0) (hb : ∀ i, D i b = 0) (h0 : D 0 g = 0)
    (hharm : lap D g = 0) (h1 : 1 + a * g ≠ 0) (h2 : 1 + b * g ≠ 0)
    (h3 : 1 - a * b * g ^ 2 ≠ 0) (hc : ∀ i j x, D i (D j x) = D j (D i x)) (i j : Fin 4)
    (hi : i ≠ 0) (hj : j ≠ 0) :
    ricci D (gL (Nsh a b g) (Lsh a b g)) (gLi (Nsh a b g) (Lsh a b g)) i j -
        emRhs D (Nsh a b g) (Lsh a b g) (Phish a b g) i j =
      2 * a * b * shapeTerm D g i j / (1 - a * b * g ^ 2) := by
  have h33 : D 3 (D 3 g) = -D 1 (D 1 g) - D 2 (D 2 g) := by
    unfold lap at hharm; linear_combination hharm
  have h3' : 1 - a * g * (b * g) ≠ 0 := by intro h; apply h3; linear_combination h
  rw [ricci_ij_general (Nsh_ne h1 h2 h3) (Lsh_ne h1 h2) (D0_Nsh ha hb h0) (D0_Lsh ha hb h0) hc
    i j hi hj]
  by_cases hij : i = j
  · subst hij
    simp [emRhs, shapeTerm, hi, Nsh, Lsh, Phish, lap, dot, grad2, div_eq_mul_inv,
      Derivation.leibniz, Derivation.leibniz_pow, Derivation.leibniz_inv, ha, hb, h33]
    field_simp
    ring
  · simp [emRhs, shapeTerm, hi, hj, hij, Nsh, Lsh, Phish, div_eq_mul_inv,
      Derivation.leibniz, Derivation.leibniz_pow, Derivation.leibniz_inv, ha, hb]
    field_simp
    ring

/-- **The leftover vanishes when one table is flat** (`a·b = 0`), or when the shape's own term
`g·DᵢDⱼg − 3·Dᵢg·Dⱼg + δᵢⱼ|∇g|²` vanishes. -/
theorem one_shape_no_leftover (ha : ∀ i, D i a = 0) (hb : ∀ i, D i b = 0) (h0 : D 0 g = 0)
    (hharm : lap D g = 0) (h1 : 1 + a * g ≠ 0) (h2 : 1 + b * g ≠ 0)
    (h3 : 1 - a * b * g ^ 2 ≠ 0) (hc : ∀ i j x, D i (D j x) = D j (D i x)) (i j : Fin 4)
    (hi : i ≠ 0) (hj : j ≠ 0) (h : a * b = 0 ∨ shapeTerm D g i j = 0) :
    ricci D (gL (Nsh a b g) (Lsh a b g)) (gLi (Nsh a b g) (Lsh a b g)) i j =
      emRhs D (Nsh a b g) (Lsh a b g) (Phish a b g) i j := by
  have e := one_shape_ricci_ij ha hb h0 hharm h1 h2 h3 hc i j hi hj
  rcases h with h | h
  · rw [mul_assoc 2 a b, h] at e; rw [← sub_eq_zero, e]; simp
  · rw [h] at e; rw [← sub_eq_zero, e]; simp

/-- **Gauss's law for one shape.** `(L/N)·DᵢΦ = (a − b)·Dᵢg`; here `√−g·g⁰⁰·gⁱⁱ = −L/N`, so the
divergence `Σᵢ Dᵢ((L/N)·DᵢΦ) = (a − b)·Δg = 0`. -/
theorem one_shape_gauss (ha : ∀ i, D i a = 0) (hb : ∀ i, D i b = 0) (hharm : lap D g = 0)
    (h1 : 1 + a * g ≠ 0) (h2 : 1 + b * g ≠ 0) (h3 : 1 - a * b * g ^ 2 ≠ 0) :
    (∀ i, Lsh a b g / Nsh a b g * D i (Phish a b g) = (a - b) * D i g) ∧
      D 1 (Lsh a b g / Nsh a b g * D 1 (Phish a b g)) +
          D 2 (Lsh a b g / Nsh a b g * D 2 (Phish a b g)) +
        D 3 (Lsh a b g / Nsh a b g * D 3 (Phish a b g)) = 0 := by
  have h3' : 1 - a * g * (b * g) ≠ 0 := by intro h; apply h3; linear_combination h
  have hL := Lsh_ne h1 h2
  have hLi : ∀ i, D i (Lsh a b g) = (a + b + 2 * a * b * g) * D i g := fun i => by
    simp [Lsh, Derivation.leibniz, ha, hb]; ring
  have e : ∀ i, Lsh a b g / Nsh a b g * D i (Phish a b g) = (a - b) * D i g := fun i => by
    simp only [Nsh, Phish, div_eq_mul_inv, Derivation.leibniz, Derivation.leibniz_inv, ha, hb,
      hLi, map_sub, smul_eq_mul]
    have h4 : 1 - g ^ 2 * a * b ≠ 0 := by intro h; apply h3; linear_combination h
    field_simp
    unfold Lsh
    ring_nf
    field_simp
    ring
  refine ⟨e, ?_⟩
  rw [e, e, e]
  simp only [Derivation.leibniz, ha, hb, smul_eq_mul, map_sub]
  unfold lap at hharm
  linear_combination (a - b) * hharm

end

end TopDown.Charge.EinsteinMaxwell
