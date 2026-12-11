import Physics.Thermo.CrowdTemperature

/-!
# Fifteen ticks and bit doubling at share ω = 1/3

**Records:** CRY-921
**Shows:**
- **Shown (`#print axioms`: standard `[propext, Classical.choice, Quot.sound]` only; no `sorry`, no `axiom`, no `native_decide`).**
- `one_bit_ratio_eq` and `one_bit_ratio_lt_two`: for every `m : ℕ`, adding one bit gives `C(3m, m + 1) / C(3m, m) = 2m / (m + 1) < 2`. So one whole bit never doubles the ways at any finite `m`.
- `two_bits_ratio_eq`: for `m ≥ 1`, adding two bits gives `C(3m, m + 2) / C(3m, m) = (2m * (2m - 1)) / ((m + 1) * (m + 2))`.
- `two_bits_small_ratios` and `no_k_doubles_lt_fifteen`: for `m ∈ {1, 2, 3, 4}` (`B = 3, 6, 9, 12`), no choice of `k` doubles the ways (`C(3m, k) < 2 * C(3m, m)`), and the best ratios are `1, 4/3, 3/2, 28/15`.
- `fifteen_ticks_doubling_iff`: for `m ≥ 1`, two added bits at least double the ways (`2 * C(3m, m) ≤ C(3m, m + 2)`) if and only if `5 ≤ m` (`15 ≤ 3 * m`, `B ≥ 15`).
**Does not show:**
- A tick bath of `B = 3 * m` ticks holding `Q = m` bits (`ω = 1/3`, `α = 2/3`), with ways `C(B, Q)` (`CRY-858`, `CRY-864`).
- Landauer's thermodynamic interpretation (`T ln 2` and dynamical erasure / second law).
**Rests on:** LimitSpherePlaceCount
-/

namespace Physics.Thermo.FifteenTicksBitDoubling

open Filter Topology

/-! ## §1 Exact one-bit and two-bit ratios at share ω = 1/3 (B = 3m, Q = m) -/

/-- Exact one-bit ratio at `(B, Q) = (3m, m)` (`m ≥ 1`):
`C(3m, m + 1) / C(3m, m) = 2m / (m + 1)`. -/
theorem one_bit_ratio_eq (m : ℕ) (hm : 1 ≤ m) :
    ((3 * m).choose (m + 1) : ℝ) / ((3 * m).choose m : ℝ) =
      (2 * (m : ℝ)) / ((m : ℝ) + 1) := by
  have hmlt : m < 3 * m := by omega
  rw [Physics.Thermo.CrowdTemperature.binom_one_step (3 * m) m hmlt]
  push_cast
  ring

/-- For every finite `m : ℕ`, adding one bit at `ω = 1/3` gives strictly less than a doubling. -/
theorem one_bit_ratio_lt_two (m : ℕ) :
    (3 * m).choose (m + 1) < 2 * (3 * m).choose m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · decide
  · have hpos : (0 : ℝ) < ((3 * m).choose m : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : m ≤ 3 * m)
    have hrat : ((3 * m).choose (m + 1) : ℝ) / ((3 * m).choose m : ℝ) < 2 := by
      rw [one_bit_ratio_eq m hm]
      have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      rw [div_lt_iff₀ hm1]
      linarith
    have hR : ((3 * m).choose (m + 1) : ℝ) < 2 * ((3 * m).choose m : ℝ) := by
      rwa [div_lt_iff₀ hpos] at hrat
    exact_mod_cast hR

/-- Exact two-bit ratio at `(B, Q) = (3m, m)` (`m ≥ 1`):
`C(3m, m + 2) / C(3m, m) = (2m * (2m - 1)) / ((m + 1) * (m + 2))`. -/
theorem two_bits_ratio_eq (m : ℕ) (hm : 1 ≤ m) :
    ((3 * m).choose (m + 2) : ℝ) / ((3 * m).choose m : ℝ) =
      (2 * (m : ℝ) * (2 * (m : ℝ) - 1)) / (((m : ℝ) + 1) * ((m : ℝ) + 2)) := by
  have h1 : ((3 * m).choose (m + 1) : ℝ) / ((3 * m).choose m : ℝ) =
      (2 * (m : ℝ)) / ((m : ℝ) + 1) := one_bit_ratio_eq m hm
  have hm1lt : m + 1 < 3 * m := by omega
  have h2 := Physics.Thermo.CrowdTemperature.binom_one_step (3 * m) (m + 1) hm1lt
  have hpos0 : ((3 * m).choose m : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega : m ≤ 3 * m)).ne'
  have hpos1 : ((3 * m).choose (m + 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega : m + 1 ≤ 3 * m)).ne'
  have hmul :
      ((3 * m).choose (m + 2) : ℝ) / ((3 * m).choose m : ℝ) =
        (((3 * m).choose (m + 2) : ℝ) / ((3 * m).choose (m + 1) : ℝ)) *
          (((3 * m).choose (m + 1) : ℝ) / ((3 * m).choose m : ℝ)) := by
    field_simp [hpos0, hpos1]
  rw [hmul, h2, h1]
  push_cast
  have hm1R : (m : ℝ) + 1 ≠ 0 := by positivity
  have hm2R : (m : ℝ) + 2 ≠ 0 := by positivity
  field_simp [hm1R, hm2R]
  ring

/-! ## §2 Finite threshold at B = 15 (m = 5) and small-B check -/

/-- For `B = 3, 6, 9, 12` (`m = 1, 2, 3, 4`), no integer `k` at `ω = 1/3` doubles the ways. -/
theorem no_k_doubles_lt_fifteen (m k : ℕ) (hm1 : 1 ≤ m) (hm4 : m ≤ 4) :
    (3 * m).choose k < 2 * (3 * m).choose m := by
  interval_cases m
  · by_cases hk : k ≤ 3
    · interval_cases k <;> decide
    · rw [Nat.choose_eq_zero_of_lt (by omega)]; decide
  · by_cases hk : k ≤ 6
    · interval_cases k <;> decide
    · rw [Nat.choose_eq_zero_of_lt (by omega)]; decide
  · by_cases hk : k ≤ 9
    · interval_cases k <;> decide
    · rw [Nat.choose_eq_zero_of_lt (by omega)]; decide
  · by_cases hk : k ≤ 12
    · interval_cases k <;> decide
    · rw [Nat.choose_eq_zero_of_lt (by omega)]; decide

/-- Exact maximum ratios for `B = 3, 6, 9, 12` (`1, 4/3, 3/2, 28/15`), and `15/7 > 2` at `B = 15`. -/
theorem two_bits_small_ratios :
    ((3 : ℕ).choose 2 : ℚ) / (3 : ℕ).choose 1 = 1 ∧
    ((6 : ℕ).choose 3 : ℚ) / (6 : ℕ).choose 2 = 4 / 3 ∧
    ((9 : ℕ).choose 4 : ℚ) / (9 : ℕ).choose 3 = 3 / 2 ∧
    ((12 : ℕ).choose 6 : ℚ) / (12 : ℕ).choose 4 = 28 / 15 ∧
    ((15 : ℕ).choose 7 : ℚ) / (15 : ℕ).choose 5 = 15 / 7 := by
  norm_num [Nat.choose]

/-- Two whole bits pay for a doubling at `ω = 1/3` (`2 * C(3m, m) ≤ C(3m, m + 2)`) if and only
if `5 ≤ m`, i.e. from `B = 15` ticks up. -/
theorem fifteen_ticks_doubling_iff (m : ℕ) (hm : 1 ≤ m) :
    2 * (3 * m).choose m ≤ (3 * m).choose (m + 2) ↔ 5 ≤ m := by
  have hpos : (0 : ℝ) < ((3 * m).choose m : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : m ≤ 3 * m)
  have hden : (0 : ℝ) < ((m : ℝ) + 1) * ((m : ℝ) + 2) := by positivity
  have hle :
      (2 * (3 * m).choose m ≤ (3 * m).choose (m + 2)) ↔
        2 ≤ ((3 * m).choose (m + 2) : ℝ) / ((3 * m).choose m : ℝ) := by
    rw [le_div_iff₀ hpos]
    constructor <;> intro h <;> exact_mod_cast h
  rw [hle, two_bits_ratio_eq m hm, le_div_iff₀ hden]
  have hpoly :
      2 * (((m : ℝ) + 1) * ((m : ℝ) + 2)) ≤ 2 * (m : ℝ) * (2 * (m : ℝ) - 1) ↔
        (0 : ℝ) ≤ ((m : ℝ) - 5) * ((m : ℝ) + 1) + 3 := by
    constructor <;> intro h <;> linarith
  rw [hpoly]
  constructor
  · intro h
    by_contra hm5
    have hm4 : m ≤ 4 := by omega
    have hm4R : (m : ℝ) ≤ 4 := by exact_mod_cast hm4
    have hm0R : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith
  · intro hm5
    have hm5R : (5 : ℝ) ≤ m := by exact_mod_cast hm5
    nlinarith

/-! ## §3 Large-bath limit: one bit pays the erasure (`→ 2`), two bits double twice (`→ 4`) -/

private lemma tendsto_inv_add_one :
    Tendsto (fun m : ℕ => ((m : ℝ) + 1) / (m : ℝ)) atTop (𝓝 1) := by
  have hinv : Tendsto (fun m : ℕ => ((m : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hsum : Tendsto (fun m : ℕ => (1 : ℝ) + ((m : ℝ))⁻¹) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add hinv
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hmR]

private lemma tendsto_inv_add_two :
    Tendsto (fun m : ℕ => ((m : ℝ) + 2) / (m : ℝ)) atTop (𝓝 1) := by
  have hinv : Tendsto (fun m : ℕ => (2 : ℝ) * ((m : ℝ))⁻¹) atTop (𝓝 (2 * 0)) :=
    tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  have hsum : Tendsto (fun m : ℕ => (1 : ℝ) + 2 * ((m : ℝ))⁻¹) atTop (𝓝 (1 + 2 * 0)) :=
    tendsto_const_nhds.add hinv
  rw [mul_zero, add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hmR]

private lemma tendsto_two_sub_inv :
    Tendsto (fun m : ℕ => (2 * (m : ℝ) - 1) / (m : ℝ)) atTop (𝓝 2) := by
  have hinv : Tendsto (fun m : ℕ => ((m : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hsub : Tendsto (fun m : ℕ => (2 : ℝ) - ((m : ℝ))⁻¹) atTop (𝓝 (2 - 0)) :=
    tendsto_const_nhds.sub hinv
  rw [sub_zero] at hsub
  refine hsub.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hmR]

/-- In the limit of many ticks (`B = 3m, Q = m, m → ∞`), one bit pays for a doubling (`ratio → 2`)
and two bits quadruple the ways (`ratio → 4`). -/
theorem many_ticks_bit_pays_erasure :
    Tendsto (fun m : ℕ => ((3 * m).choose (m + 1) : ℝ) / ((3 * m).choose m : ℝ)) atTop (𝓝 2) ∧
    Tendsto (fun m : ℕ => ((3 * m).choose (m + 2) : ℝ) / ((3 * m).choose m : ℝ)) atTop (𝓝 4) := by
  constructor
  · have h1 : Tendsto (fun m : ℕ => (2 : ℝ) * (((m : ℝ) + 1) / (m : ℝ))⁻¹) atTop (𝓝 (2 * 1⁻¹)) :=
      tendsto_const_nhds.mul (tendsto_inv_add_one.inv₀ one_ne_zero)
    rw [inv_one, mul_one] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    rw [one_bit_ratio_eq m hm]
    have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hm1R : (m : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hmR, hm1R]
  · have h2 :
        Tendsto
          (fun m : ℕ =>
            (2 : ℝ) * ((2 * (m : ℝ) - 1) / (m : ℝ)) *
              ((((m : ℝ) + 1) / (m : ℝ))⁻¹ * (((m : ℝ) + 2) / (m : ℝ))⁻¹))
          atTop (𝓝 (2 * 2 * (1⁻¹ * 1⁻¹))) :=
      ((tendsto_const_nhds.mul tendsto_two_sub_inv).mul
        ((tendsto_inv_add_one.inv₀ one_ne_zero).mul (tendsto_inv_add_two.inv₀ one_ne_zero)))
    norm_num at h2
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    rw [two_bits_ratio_eq m hm]
    have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hm1R : (m : ℝ) + 1 ≠ 0 := by positivity
    have hm2R : (m : ℝ) + 2 ≠ 0 := by positivity
    field_simp [hmR, hm1R, hm2R]

#print axioms one_bit_ratio_eq
#print axioms one_bit_ratio_lt_two
#print axioms two_bits_ratio_eq
#print axioms no_k_doubles_lt_fifteen
#print axioms two_bits_small_ratios
#print axioms fifteen_ticks_doubling_iff
#print axioms many_ticks_bit_pays_erasure

end Physics.Thermo.FifteenTicksBitDoubling
