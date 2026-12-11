import Mathlib
import TopDown.Einstein.RicciTwoSharesInTime

/-!
# A swelling world in ticks and bits (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** WAL-062
**Shows:**
- Formalises top-down statements including counts_budget, counts_field, exchange, swelling_rule, boost_budget, boost_field.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Cosmos.SwellingWorld

open Finset TopDown.Statics.Curvature.RicciHarmonic TopDown.Einstein.RicciTwoShares TopDown.Einstein.RicciTwoSharesInTime

/-- The two counts add to the budget. -/
theorem counts_budget (s u : ℝ) : s * (1 - u) / 2 + s * (1 + u) / 2 = s := by ring

/-- They differ by the field's count. -/
theorem counts_field (s u : ℝ) : s * (1 + u) / 2 - s * (1 - u) / 2 = s * u := by ring

/-- **The exchange.** `ds`, `dsu` are the rates of change of the budget `s` and of the field's count
`s u`. If the first grows and the second shrinks at the rate `h`, bits are made at `h` times the
ticks and ticks at `h` times the bits. -/
theorem exchange (s u h ds dsu : ℝ) (h1 : ds = h * s) (h2 : dsu = -(h * (s * u))) :
    (ds + dsu) / 2 = h * (s * (1 - u) / 2) ∧ (ds - dsu) / 2 = h * (s * (1 + u) / 2) := by
  subst h1 h2
  constructor <;> ring

/-- **The swelling rule.** New ticks from every thing present, less the ticks marked. -/
theorem swelling_rule (h τ η : ℝ) : h * (τ + η) - h * τ = h * η := by ring

/-! ## The swelling is a boost of every cell's pair of counts -/

/-- The ticks of a cell after a boost by the rapidity `φ`. -/
noncomputable def boostT (φ τ η : ℝ) : ℝ := Real.cosh φ * τ + Real.sinh φ * η

/-- The bits of a cell after a boost by the rapidity `φ`. -/
noncomputable def boostE (φ τ η : ℝ) : ℝ := Real.sinh φ * τ + Real.cosh φ * η

/-- **The budget grows.** -/
theorem boost_budget (φ τ η : ℝ) : boostT φ τ η + boostE φ τ η = Real.exp φ * (τ + η) := by
  unfold boostT boostE
  rw [← Real.cosh_add_sinh]
  ring

/-- **The field's count shrinks.** -/
theorem boost_field (φ τ η : ℝ) : boostE φ τ η - boostT φ τ η = Real.exp (-φ) * (η - τ) := by
  unfold boostT boostE
  rw [← Real.cosh_sub_sinh]
  ring

/-- **Kept:** the budget times the field's count, `η² − τ²`. -/
theorem boost_invariant (φ τ η : ℝ) : boostE φ τ η ^ 2 - boostT φ τ η ^ 2 = η ^ 2 - τ ^ 2 := by
  unfold boostT boostE
  have h := Real.cosh_sq φ
  linear_combination (η ^ 2 - τ ^ 2) * h

/-- Two boosts are one boost by the sum of the rapidities. -/
theorem boost_compose (φ ψ τ η : ℝ) :
    boostT ψ (boostT φ τ η) (boostE φ τ η) = boostT (φ + ψ) τ η ∧
      boostE ψ (boostT φ τ η) (boostE φ τ η) = boostE (φ + ψ) τ η := by
  unfold boostT boostE
  rw [Real.cosh_add, Real.sinh_add]
  constructor <;> ring

/-- **The clock and the swelling add as two speeds do.** With `N₀ = τ/η` and `v = tanh φ`. -/
theorem boost_clock (φ τ η : ℝ) (hη : η ≠ 0) (hd : boostE φ τ η ≠ 0) :
    boostT φ τ η / boostE φ τ η = (τ / η + Real.tanh φ) / (1 + Real.tanh φ * (τ / η)) := by
  have hc : Real.cosh φ ≠ 0 := (Real.cosh_pos φ).ne'
  have hd' : Real.sinh φ * τ + Real.cosh φ * η ≠ 0 := hd
  have h1 : 1 + Real.tanh φ * (τ / η) = (Real.sinh φ * τ + Real.cosh φ * η) / (Real.cosh φ * η) := by
    rw [Real.tanh_eq_sinh_div_cosh]; field_simp; ring
  have h2 : τ / η + Real.tanh φ = (Real.cosh φ * τ + Real.sinh φ * η) / (Real.cosh φ * η) := by
    rw [Real.tanh_eq_sinh_div_cosh]; field_simp
  unfold boostT boostE
  rw [h1, h2]
  field_simp

/-- **Einstein's swelling world with one mass is paper one's world boosted.** With `s = √a` and the
rapidity `ln s`, paper one's counts `(1 − u)/2`, `(1 + u)/2` become `s (1 − u/s²)/2`, `s (1 + u/s²)/2`. -/
theorem mcvittie_is_boost (s u : ℝ) (hs : 0 < s) :
    boostT (Real.log s) ((1 - u) / 2) ((1 + u) / 2) = s * (1 - u / s ^ 2) / 2 ∧
      boostE (Real.log s) ((1 - u) / 2) ((1 + u) / 2) = s * (1 + u / s ^ 2) / 2 := by
  unfold boostT boostE
  rw [Real.cosh_log hs, Real.sinh_log hs]
  constructor <;> field_simp <;> ring

/-- Hopping and the boost commute: the boost of a weighted mean is the mean of the boosts. -/
theorem boost_mean {ι : Type*} (S : Finset ι) (wt τ η : ι → ℝ) (φ : ℝ) :
    ∑ y ∈ S, wt y * boostT φ (τ y) (η y) = boostT φ (∑ y ∈ S, wt y * τ y) (∑ y ∈ S, wt y * η y) := by
  unfold boostT
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun y _ => by ring

/-- **What matter does in the boosted counts.** A cell of paper one that takes the heat `q` out of the
mean `aτ` of ticks and puts it to the mean `aη` of bits is, after the boost, a cell that takes
`e^{−φ} q` out of the boosted mean of ticks and puts it to the boosted mean of bits. -/
theorem boost_matter (φ aτ aη q : ℝ) :
    boostT φ (aτ - q) (aη + q) = boostT φ aτ aη - Real.exp (-φ) * q ∧
      boostE φ (aτ - q) (aη + q) = boostE φ aτ aη + Real.exp (-φ) * q := by
  unfold boostT boostE
  rw [← Real.cosh_sub_sinh]
  constructor <;> ring

/-- **Matter marks the ticks that were there.** In the boosted counts the heat `e^{−φ} k aτ` is
`(k/2)·(B₀²/B − (field's count))`, with `B₀ = aτ + aη` the budget before and `B = e^{φ} B₀` after. -/
theorem matter_rule (φ k aτ aη : ℝ) (hB : aτ + aη ≠ 0) :
    Real.exp (-φ) * (k * aτ) =
      k / 2 * ((aτ + aη) ^ 2 / (Real.exp φ * (aτ + aη)) - (boostE φ aτ aη - boostT φ aτ aη)) := by
  rw [boost_field, Real.exp_neg]
  have he : Real.exp φ ≠ 0 := (Real.exp_pos φ).ne'
  field_simp
  ring

noncomputable section

variable {A : Type*} [Field A] [CharZero A] {D : Fin 4 → Derivation ℚ A A} {a w : A}

/-- **No flow is needed.** If bits are made at `h` times the ticks present and `h` is alike in
space, the mixed equations hold. -/
theorem swelling_no_flow (ha : a ≠ 0) (hw : w ≠ 0) (hc : ∀ i j x, D i (D j x) = D j (D i x))
    (h : A) (hh : D 0 w = h * a) (i : Fin 4) (hi : i ≠ 0) (hhi : D i h = 0) :
    ricci D (gS a w) (gSi a w) 0 i = 0 := by
  rw [ricci_0i_time ha hw hc i hi, hh, mul_div_assoc, div_self ha, mul_one, hhi, mul_zero]

/-- **The density is alike everywhere.** If also the bits obey the plain rule in space, the energy
equation's left side is `(a/w)² · 12 h²`. -/
theorem swelling_energy (ha : a ≠ 0) (hw : w ≠ 0) (h : A) (hh : D 0 w = h * a)
    (hlap : lap D w = 0) :
    ricci D (gS a w) (gSi a w) 0 0 -
        (1 / 2) * gS a w 0 0 * ∑ m, gSi a w m m * ricci D (gS a w) (gSi a w) m m =
      (a / w) ^ 2 * (12 * h ^ 2) := by
  rw [einstein_00_time ha hw, hh, mul_div_assoc, div_self ha, mul_one, hlap, zero_div, sub_zero]

end

end TopDown.Cosmos.SwellingWorld
