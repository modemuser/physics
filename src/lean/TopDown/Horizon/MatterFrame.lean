import TopDown.Cosmos.SwellingWorld

/-!
# Matter's frame (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** WAL-006, WAL-007
**Shows:**
- Formalises top-down statements including arrivals, kept_number_rule, readings_agree, tick_rule, kept_rule, matter_rule_unique.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Horizon.MatterFrame

open TopDown.Cosmos.SwellingWorld

/-- What arrives in a step under the pace `1/B²`. -/
theorem arrivals (B : ℝ) (hB : B ≠ 0) : B * (1 / B ^ 2) = 1 / B := by
  field_simp

/-- **The rule in the number the boost keeps.** -/
theorem kept_number_rule (φ k aτ aη : ℝ) (hB : aτ + aη ≠ 0) :
    Real.exp (-φ) * (k * aτ) =
      1 / (Real.exp φ * (aτ + aη)) *
        (k / 2 * ((aτ + aη) ^ 2 - (boostE φ aτ aη ^ 2 - boostT φ aτ aη ^ 2))) := by
  rw [boost_invariant, Real.exp_neg]
  have he : Real.exp φ ≠ 0 := (Real.exp_pos φ).ne'
  field_simp
  ring

/-- At budget one the two readings of paper one's rule are one. -/
theorem readings_agree (τ η : ℝ) (h1 : τ + η = 1) : (1 - (η ^ 2 - τ ^ 2)) / 2 = τ := by
  have : η = 1 - τ := by linarith
  subst this; ring

/-- "Marks every arriving tick" at the pace `1/B²`. -/
theorem tick_rule (k τ η : ℝ) (hB : τ + η ≠ 0) :
    k * τ / (τ + η) ^ 2 = k / (2 * (τ + η)) * (1 - (η - τ) / (τ + η)) := by
  field_simp
  ring

/-- The rule in the kept number. -/
theorem kept_rule (k τ η : ℝ) (hB : τ + η ≠ 0) :
    1 / (τ + η) * (k / 2 * (1 - (η ^ 2 - τ ^ 2))) = k / (2 * (τ + η)) * (1 - (η - τ) * (τ + η)) := by
  field_simp
  ring

/-- **Forced.** A heat that goes as the arrivals do under every boost and is paper one's at budget
one is `(k / 2B)(1 − (η² − τ²))`. -/
theorem matter_rule_unique (f : ℝ → ℝ → ℝ) (k : ℝ)
    (hcov : ∀ φ a b, f (boostT φ a b) (boostE φ a b) = Real.exp (-φ) * f a b)
    (hone : ∀ a b, a + b = 1 → f a b = k * a) (τ η : ℝ) (hB : 0 < τ + η) :
    f τ η = k / (2 * (τ + η)) * (1 - (η ^ 2 - τ ^ 2)) := by
  set φ := Real.log (τ + η) with hφ
  have hexp : Real.exp φ = τ + η := Real.exp_log hB
  have hsum : boostT (-φ) τ η + boostE (-φ) τ η = 1 := by
    rw [boost_budget, Real.exp_neg, hexp]; field_simp
  have hback := boost_compose (-φ) φ τ η
  have hT0 : boostT (-φ + φ) τ η = τ := by unfold boostT; simp
  have hE0 : boostE (-φ + φ) τ η = η := by unfold boostE; simp
  have h1 := hcov φ (boostT (-φ) τ η) (boostE (-φ) τ η)
  rw [hback.1, hback.2, hT0, hE0, hone _ _ hsum] at h1
  rw [h1, Real.exp_neg, hexp]
  unfold boostT
  rw [Real.cosh_neg, Real.sinh_neg, hφ, Real.cosh_log hB, Real.sinh_log hB]
  have hne : τ + η ≠ 0 := hB.ne'
  field_simp
  ring

/-- A far cell sets the rate of the budget. -/
theorem far_cell_budget (h τ η dτ dη : ℝ) (hfar : τ = η) (hstay : dτ = dη) (hη : dη = h * τ) :
    dτ + dη = h * (τ + η) := by
  rw [hstay, hη, ← hfar]; ring

/-- **No flow and the first law make a boost.** -/
theorem no_flow_first_law (h τ η dτ dη : ℝ) (hη : dη = h * τ) (hB : dτ + dη = h * (τ + η)) :
    dτ = h * η := by
  linarith

/-- Then the kept number is kept. -/
theorem kept_number_kept (h τ η dτ dη : ℝ) (hη : dη = h * τ) (hτ : dτ = h * η) :
    2 * η * dη - 2 * τ * dτ = 0 := by
  rw [hη, hτ]; ring

/-- **The heat is forced.** -/
theorem heat_forced (φ aτ aη q Q : ℝ)
    (hcell : boostT φ aτ aη - Q = boostT φ (aτ - q) (aη + q)) : Q = Real.exp (-φ) * q := by
  rw [(boost_matter φ aτ aη q).1] at hcell
  linarith

/-- A far cell is only scaled by a boost. -/
theorem far_cell_no_rest (φ c : ℝ) :
    boostT φ c c = Real.exp φ * c ∧ boostE φ c c = Real.exp φ * c := by
  unfold boostT boostE
  rw [← Real.cosh_add_sinh]
  constructor <;> ring

/-- **A pair with more ticks than bits has a frame with no bits.** `s` is `e^ψ`. -/
theorem rest_frame (s τ η : ℝ) (hs : 0 < s) (h : s ^ 2 * (τ + η) = τ - η) :
    boostE (Real.log s) τ η = 0 ∧ boostT (Real.log s) τ η ^ 2 = τ ^ 2 - η ^ 2 := by
  have hE : boostE (Real.log s) τ η = 0 := by
    unfold boostE
    rw [Real.cosh_log hs, Real.sinh_log hs]
    have hne : s ≠ 0 := hs.ne'
    field_simp
    linarith
  refine ⟨hE, ?_⟩
  have := boost_invariant (Real.log s) τ η
  rw [hE] at this
  linarith

/-- A brand-new χ, ticks and no bits, seen at the rapidity `φ`. -/
theorem new_chi_boosted (φ b : ℝ) :
    boostT φ b 0 = b * Real.cosh φ ∧ boostE φ b 0 = b * Real.sinh φ := by
  unfold boostT boostE
  constructor <;> ring

/-- **The matter's rule with the matter's own pair.** -/
theorem chi_rule (φ k b aτ aη : ℝ) (hb : b ≠ 0) :
    k * (boostT φ aτ aη * boostT φ b 0 - boostE φ aτ aη * boostE φ b 0)
        / (boostT φ b 0 + boostE φ b 0) = Real.exp (-φ) * (k * aτ) := by
  have hnum : boostT φ aτ aη * boostT φ b 0 - boostE φ aτ aη * boostE φ b 0 = b * aτ := by
    unfold boostT boostE
    linear_combination (aτ * b) * Real.cosh_sq φ
  have hden : boostT φ b 0 + boostE φ b 0 = Real.exp φ * b := by
    rw [boost_budget]; ring
  have he : Real.exp φ ≠ 0 := (Real.exp_pos φ).ne'
  rw [hnum, hden, Real.exp_neg]
  field_simp

/-- With the matter's pair at rest it is paper one. -/
theorem chi_rule_at_rest (k τ η : ℝ) : k * (τ * 1 - η * 0) / (1 + 0) = k * τ := by simp

/-- **The product of two pairs is the same in every frame.** -/
theorem product_kept (φ a b c d : ℝ) :
    boostT φ a b * boostT φ c d - boostE φ a b * boostE φ c d = a * c - b * d := by
  unfold boostT boostE
  linear_combination (a * c - b * d) * Real.cosh_sq φ

/-- **With the size of the matter's pair the chance `k`,** the heat is the product over the budget. -/
theorem size_is_chance (φ k aτ aη : ℝ) (h1 : aτ + aη = 1) :
    (boostT φ aτ aη * boostT φ k 0 - boostE φ aτ aη * boostE φ k 0)
        / (boostT φ aτ aη + boostE φ aτ aη) = Real.exp (-φ) * (k * aτ) := by
  rw [product_kept, boost_budget, h1, Real.exp_neg]
  have he : Real.exp φ ≠ 0 := (Real.exp_pos φ).ne'
  field_simp
  ring

/-- In a cell with no field the product is `k/2`. -/
theorem bare (k : ℝ) : (1 / 2 : ℝ) * k - (1 / 2) * 0 = k / 2 := by ring

/-- In a cell with the field `U = 2(η − τ)` at budget one the product is less by `k U / 4`. -/
theorem shielded (k τ η U : ℝ) (h1 : τ + η = 1) (hU : U = 2 * (η - τ)) :
    τ * k - η * 0 = k / 2 - k * U / 4 := by
  have : η = 1 - τ := by linarith
  subst this; subst hU; ring

/-- The density of the energy equation times the volume of a cell. -/
theorem proper_mass (ω lapω : ℝ) (hω : ω ≠ 0) :
    -lapω / (32 * Real.pi * ω ^ 5) * (2 * ω) ^ 6 = 2 * ω * (-lapω / Real.pi) := by
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-- **Both pairs boosted at one rate keep their product.** -/
theorem product_rate (h τ η mτ mη dτ dη dmτ dmη : ℝ) (hτ : dτ = h * η) (hη : dη = h * τ)
    (hmτ : dmτ = h * mη) (hmη : dmη = h * mτ) :
    dτ * mτ + τ * dmτ - (dη * mη + η * dmη) = 0 := by
  rw [hτ, hη, hmτ, hmη]; ring

/-- **Nothing special is asked of matter.** -/
theorem matter_swells_too (φ k aτ aη : ℝ) (h1 : aτ + aη = 1) :
    (boostT φ aτ aη * boostT φ k 0 - boostE φ aτ aη * boostE φ k 0)
        / (boostT φ aτ aη + boostE φ aτ aη) = Real.exp (-φ) * (k * aτ) :=
  size_is_chance φ k aτ aη h1

/-- The matter's pair after the boost: budget `k e^φ`, size `k`. -/
theorem matter_gains_bits (φ k : ℝ) :
    boostT φ k 0 + boostE φ k 0 = Real.exp φ * k ∧
      boostT φ k 0 ^ 2 - boostE φ k 0 ^ 2 = k ^ 2 := by
  refine ⟨by rw [boost_budget]; ring, ?_⟩
  have := boost_invariant φ k 0
  linarith

/-- The product in the matter's hand is the cross product in the hand of space. -/
theorem mirror (τ η mτ mη μτ μη : ℝ) (h1 : μτ = mη) (h2 : μη = mτ) :
    τ * mτ - η * mη = τ * μη - η * μτ := by
  rw [h1, h2]

/-- **The heat is heat that travels:** from the higher share of bits to the lower. -/
theorem heat_is_diffusion (τ η μτ μη : ℝ) (hB : τ + η ≠ 0) (hμ : μτ + μη ≠ 0) :
    (τ * μη - η * μτ) / (τ + η) = (μτ + μη) * (μη / (μτ + μη) - η / (τ + η)) := by
  field_simp
  ring

/-- **A swap that is blind to what the things are.** The cell gives `x` things in its own shares
and gets `x` things in the matter's shares. -/
theorem exchange_is_hopping (x τ η μτ μη : ℝ) (hB : τ + η ≠ 0) (hμ : μτ + μη ≠ 0) :
    (τ - x * (τ / (τ + η)) + x * (μτ / (μτ + μη))) + (η - x * (η / (τ + η)) + x * (μη / (μτ + μη)))
        = τ + η ∧
      (η - x * (η / (τ + η)) + x * (μη / (μτ + μη))) - η
        = x * (μη / (μτ + μη) - η / (τ + η)) := by
  constructor
  · field_simp; ring
  · ring

/-- **Paper one's step is such a swap** with a pair that is all bits. -/
theorem paper_one_is_exchange (k aτ aη : ℝ) (h1 : aτ + aη = 1) :
    aτ - k * (aτ / (aτ + aη)) + k * (0 / (0 + 1)) = (1 - k) * aτ ∧
      aη - k * (aη / (aτ + aη)) + k * (1 / (0 + 1)) = aη + k * aτ := by
  rw [h1]
  have : aη = 1 - aτ := by linarith
  subst this
  constructor <;> ring

/-- **No heat uphill.** -/
theorem no_heat_uphill (τ η μτ μη : ℝ) (hB : 0 < τ + η) (hμ : 0 < μτ + μη) :
    0 ≤ (τ * μη - η * μτ) / (τ + η) ↔ η / (τ + η) ≤ μη / (μτ + μη) := by
  rw [heat_is_diffusion τ η μτ μη hB.ne' hμ.ne']
  constructor
  · intro h
    have := nonneg_of_mul_nonneg_right h hμ
    linarith
  · intro h
    exact mul_nonneg hμ.le (by linarith)

/-- **Matter and space come to one share as the world swells.** -/
theorem matter_cools (φ u0 : ℝ) :
    boostE φ 0 1 / (boostT φ 0 1 + boostE φ 0 1)
        - boostE φ ((1 - u0) / 2) ((1 + u0) / 2)
          / (boostT φ ((1 - u0) / 2) ((1 + u0) / 2) + boostE φ ((1 - u0) / 2) ((1 + u0) / 2))
      = (1 - u0) * Real.exp (-(2 * φ)) / 2 := by
  rw [boost_budget, boost_budget]
  unfold boostE
  have he : Real.exp φ ≠ 0 := (Real.exp_pos φ).ne'
  have e2 : Real.exp (-(2 * φ)) = (Real.exp φ)⁻¹ ^ 2 := by
    rw [← Real.exp_neg, ← Real.exp_nat_mul]; congr 1; ring
  rw [e2, Real.cosh_eq, Real.sinh_eq, Real.exp_neg]
  field_simp
  ring

/-- The cross product is kept by the boost. -/
theorem cross_kept (φ a b c d : ℝ) :
    boostT φ a b * boostE φ c d - boostE φ a b * boostT φ c d = a * d - b * c := by
  unfold boostT boostE
  linear_combination (a * d - b * c) * Real.cosh_sq φ

/-- The store's budget stays. -/
theorem store_budget (μτ μη q : ℝ) : (μτ + q) + (μη - q) = μτ + μη := by ring

/-- Matter makes no bit: what the cell gains the store loses. -/
theorem no_bit_made (η μη q : ℝ) : (η + q) + (μη - q) = η + μη := by ring

/-- The store's share of bits falls by the heat over its budget. -/
theorem store_runs_down (μτ μη q : ℝ) (hK : μτ + μη ≠ 0) :
    (μη - q) / ((μτ + q) + (μη - q)) = μη / (μτ + μη) - q / (μτ + μη) := by
  rw [store_budget]; field_simp

/-- The store's size squared falls by twice the heat times its budget. -/
theorem store_size (μτ μη q : ℝ) :
    (μη - q) ^ 2 - (μτ + q) ^ 2 = (μη ^ 2 - μτ ^ 2) - 2 * q * (μτ + μη) := by ring

/-- **No heat inside.** -/
theorem no_heat_inside (τ η μτ μη : ℝ) (hB : τ + η ≠ 0) (hμ : μτ + μη ≠ 0)
    (h : η / (τ + η) = μη / (μτ + μη)) : (τ * μη - η * μτ) / (τ + η) = 0 := by
  rw [heat_is_diffusion τ η μτ μη hB hμ, h]; ring

/-- **The two views.** -/
theorem two_views (mτ mη μτ μη : ℝ) (h1 : μτ = mη) (h2 : μη = mτ) :
    μτ + μη = mτ + mη ∧ μη ^ 2 - μτ ^ 2 = -(mη ^ 2 - mτ ^ 2) := by
  rw [h1, h2]; constructor <;> ring

end TopDown.Horizon.MatterFrame
