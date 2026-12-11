import Mathlib

/-!
# The weights of the three energies (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** EIN-085
**Shows:**
- Formalises top-down statements including pair_energy, energy_balance, energy_balance_sym, coupling_is_metric, coupling_symm, weights.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Einstein.EnergyWeights

section Balance

variable {A : Type*} [CommRing A] (Dt : Derivation ℤ A A) (D : Fin 3 → Derivation ℤ A A)

/-- The wave operator: `∂_t² − ∇²`. -/
def wv (x : A) : A := Dt (Dt x) - (D 0 (D 0 x) + D 1 (D 1 x) + D 2 (D 2 x))

/-- The energy of a pair of potentials. -/
def en (x y : A) : A := Dt x * Dt y + (D 0 x * D 0 y + D 1 x * D 1 y + D 2 x * D 2 y)

/-- Its flow along the axis `i`. -/
def fl (i : Fin 3) (x y : A) : A := Dt x * D i y + Dt y * D i x

/-- **The energy of a pair of potentials changes by their sources.** -/
theorem pair_energy (hD : ∀ i x, Dt (D i x) = D i (Dt x)) (x y : A) :
    Dt (en Dt D x y) - (D 0 (fl Dt D 0 x y) + D 1 (fl Dt D 1 x y) + D 2 (fl Dt D 2 x y))
      = Dt x * wv Dt D y + Dt y * wv Dt D x := by
  unfold en fl wv
  simp only [map_add, Derivation.leibniz, smul_eq_mul, hD]
  ring

variable {ι : Type*} [Fintype ι]

/-- **The balance of energy for any table of weights.** -/
theorem energy_balance (hD : ∀ i x, Dt (D i x) = D i (Dt x)) (K : ι → ι → ℤ) (ψ : ι → A) :
    Dt (∑ a, ∑ b, K a b • en Dt D (ψ a) (ψ b))
        - (D 0 (∑ a, ∑ b, K a b • fl Dt D 0 (ψ a) (ψ b))
          + D 1 (∑ a, ∑ b, K a b • fl Dt D 1 (ψ a) (ψ b))
          + D 2 (∑ a, ∑ b, K a b • fl Dt D 2 (ψ a) (ψ b)))
      = ∑ a, ∑ b, K a b • (Dt (ψ a) * wv Dt D (ψ b) + Dt (ψ b) * wv Dt D (ψ a)) := by
  simp only [map_sum, map_zsmul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← smul_add,
    ← smul_sub]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [pair_energy Dt D hD]

/-- With a table that is the same when its two entries are exchanged, the right side is twice
`Σ K_ab ∂_t ψ_a · w_b`. -/
theorem energy_balance_sym (K : ι → ι → ℤ) (hK : ∀ a b, K a b = K b a) (ψ : ι → A) :
    ∑ a, ∑ b, K a b • (Dt (ψ a) * wv Dt D (ψ b) + Dt (ψ b) * wv Dt D (ψ a))
      = (∑ a, ∑ b, K a b • (Dt (ψ a) * wv Dt D (ψ b)))
        + (∑ a, ∑ b, K a b • (Dt (ψ a) * wv Dt D (ψ b))) := by
  simp only [smul_add, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [hK b a]

end Balance

section Table

/-- How the potentials stand in a body's energy, with the sign turned: the body's counts are
`t` (energy), `x` (momentum), `S` (stress); the potentials `Φ`, `L`, `W`. -/
def B (t x1 x2 x3 S11 S22 S33 S12 S13 S23 Φ L1 L2 L3 W11 W22 W33 W12 W13 W23 : ℝ) : ℝ :=
  t * (Φ + (W11 + W22 + W33)) + (S11 + S22 + S33) * (Φ - (W11 + W22 + W33))
    - 4 * (x1 * L1 + x2 * L2 + x3 * L3)
    + 2 * (S11 * W11 + S22 * W22 + S33 * W33 + 2 * (S12 * W12 + S13 * W13 + S23 * W23))

/-- **A body's energy in the first-order metric is `−B`.** `h = 4Ψ − 2ηΨ` with `Ψ₀₀ = Φ`,
`Ψ₀ᵢ = −Lᵢ`, `Ψ_ij = W_ij`; the body has `p = (t, x)`. -/
theorem coupling_is_metric (t x1 x2 x3 Φ L1 L2 L3 W11 W22 W33 W12 W13 W23 : ℝ) (ht : t ≠ 0) :
    -(1 / 2) * ((4 * Φ + 2 * (-Φ + (W11 + W22 + W33))) * t ^ 2
        + 2 * t * (4 * (-L1) * x1 + 4 * (-L2) * x2 + 4 * (-L3) * x3)
        + ((4 * W11 - 2 * (-Φ + (W11 + W22 + W33))) * x1 ^ 2 + (4 * W22 - 2 * (-Φ + (W11 + W22 + W33))) * x2 ^ 2 + (4 * W33 - 2 * (-Φ + (W11 + W22 + W33))) * x3 ^ 2
          + 2 * (4 * W12 * x1 * x2 + 4 * W13 * x1 * x3 + 4 * W23 * x2 * x3))) / t
      = -B t x1 x2 x3 (x1 * x1 / t) (x2 * x2 / t) (x3 * x3 / t) (x1 * x2 / t) (x1 * x3 / t)
          (x2 * x3 / t) Φ L1 L2 L3 W11 W22 W33 W12 W13 W23 := by
  unfold B
  field_simp
  ring

/-- **What a body reads, it writes**: `B` is the same with counts and potentials exchanged. -/
theorem coupling_symm (t x1 x2 x3 S11 S22 S33 S12 S13 S23 Φ L1 L2 L3 W11 W22 W33 W12 W13 W23 : ℝ) :
    B t x1 x2 x3 S11 S22 S33 S12 S13 S23 Φ L1 L2 L3 W11 W22 W33 W12 W13 W23
      = B Φ L1 L2 L3 W11 W22 W33 W12 W13 W23 t x1 x2 x3 S11 S22 S33 S12 S13 S23 := by
  unfold B; ring

/-- **The weights.** `B` of the potentials with themselves: the field `Φ + tr W` squared, minus
four times the flow squared, plus `2·W:W − 2·(tr W)²`. -/
theorem weights (Φ L1 L2 L3 W11 W22 W33 W12 W13 W23 : ℝ) :
    B Φ L1 L2 L3 W11 W22 W33 W12 W13 W23 Φ L1 L2 L3 W11 W22 W33 W12 W13 W23
      = (Φ + (W11 + W22 + W33)) ^ 2 - 4 * (L1 ^ 2 + L2 ^ 2 + L3 ^ 2)
        + (2 * (W11 ^ 2 + W22 ^ 2 + W33 ^ 2 + 2 * (W12 ^ 2 + W13 ^ 2 + W23 ^ 2))
          - 2 * (W11 + W22 + W33) ^ 2) := by
  unfold B; ring

end Table

end TopDown.Einstein.EnergyWeights
