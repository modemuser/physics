import Mathlib
import TopDown.Floor.NinePoints
import TopDown.Horizon.HeatPerBit

/-!
# The observer's share product from whole counts (lead BOT-252) (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOT-343
**Shows:**
- (1) `shareProd_eq`: with `u = (nb - na)/T`, the product is `(1 - u²)/4`. `shareProd_le`: never above a quarter. `shareProd_quarter_iff`: a quarter exactly when `na = nb` (rest). `shareProd_two_ninths_iff`: `2/9` exactly when `nb = 2 na` or `na = 2 nb` (`u = ±1/3`), for `T > 0`.
- (2) `line_divisible`: a line of `T` layers carries `2/9` only if `3 ∣ T` (and then the counts are `T/3`, `2T/3`). General: `line_divisible_general`: if `na nb / T² = p r/(p+r)²` with `p, r` coprime, then `(p+r) ∣ T`.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Floor.ObserverShareProduct

open TopDown.Floor TopDown.Horizon.HeatPerBit

/-- The share of one kind times the share of the other, for `na`, `nb` steps. -/
def shareProd (na nb : ℕ) : ℚ := (na * nb : ℚ) / ((na + nb : ℕ) : ℚ) ^ 2

/-- The observer's `u = (nb - na)/(na + nb)`. -/
def speed (na nb : ℕ) : ℚ := ((nb : ℚ) - na) / ((na + nb : ℕ) : ℚ)

theorem shareProd_eq (na nb : ℕ) (h : 0 < na + nb) :
    shareProd na nb = (1 - speed na nb ^ 2) / 4 := by
  have hT : ((na + nb : ℕ) : ℚ) ≠ 0 := by exact_mod_cast h.ne'
  unfold shareProd speed
  push_cast at *
  field_simp
  ring

theorem shareProd_le (na nb : ℕ) (h : 0 < na + nb) : shareProd na nb ≤ 1 / 4 := by
  rw [shareProd_eq na nb h]
  nlinarith [sq_nonneg (speed na nb)]

theorem shareProd_quarter_iff (na nb : ℕ) (h : 0 < na + nb) :
    shareProd na nb = 1 / 4 ↔ na = nb := by
  have hT : ((na + nb : ℕ) : ℚ) ≠ 0 := by exact_mod_cast h.ne'
  unfold shareProd
  rw [div_eq_iff (pow_ne_zero 2 hT)]
  push_cast
  constructor
  · intro e
    have : ((na : ℚ) - nb) ^ 2 = 0 := by nlinarith
    have : (na : ℚ) = nb := by nlinarith [sq_eq_zero_iff.mp this]
    exact_mod_cast this
  · intro e; subst e; ring

theorem shareProd_two_ninths_iff (na nb : ℕ) (h : 0 < na + nb) :
    shareProd na nb = 2 / 9 ↔ nb = 2 * na ∨ na = 2 * nb := by
  have hT : ((na + nb : ℕ) : ℚ) ≠ 0 := by exact_mod_cast h.ne'
  unfold shareProd
  rw [div_eq_iff (pow_ne_zero 2 hT)]
  push_cast
  constructor
  · intro e
    have : (2 * (na : ℚ) - nb) * (na - 2 * nb) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h1 | h1
    · left; have : (nb : ℚ) = 2 * na := by linarith
      exact_mod_cast this
    · right; have : (na : ℚ) = 2 * nb := by linarith
      exact_mod_cast this
  · rintro (e | e)
    · have : (nb : ℚ) = 2 * na := by exact_mod_cast e
      rw [this]; ring
    · have : (na : ℚ) = 2 * nb := by exact_mod_cast e
      rw [this]; ring

/-- At `u = ±1/3` exactly. -/
theorem speed_third (na nb : ℕ) (h : 0 < na + nb) :
    shareProd na nb = 2 / 9 ↔ speed na nb ^ 2 = 1 / 9 := by
  rw [shareProd_eq na nb h]
  constructor <;> intro e <;> linarith

/-! ## 2. A line of `T` layers -/

/-- General: a share product `p r/(p+r)²` in lowest terms on a line of `T = na + nb` layers needs
`(p+r) ∣ T`. -/
theorem line_divisible_general (p r na nb : ℕ) (hc : Nat.Coprime p r)
    (e : na * nb * (p + r) ^ 2 = p * r * (na + nb) ^ 2) : (p + r) ∣ na + nb := by
  have hco := NinePoints.step_lowest_terms p r hc
  have hd : (p + r) ^ 2 ∣ p * r * (na + nb) ^ 2 := ⟨na * nb, by rw [← e]; ring⟩
  have h2 : (p + r) ^ 2 ∣ (na + nb) ^ 2 := hco.symm.dvd_of_dvd_mul_left hd
  exact (Nat.pow_dvd_pow_iff (by norm_num)).mp h2

/-- The line of `T` layers: `2/9` only if `3 ∣ T`. -/
theorem line_divisible (na nb : ℕ) (e : 9 * (na * nb) = 2 * (na + nb) ^ 2) : 3 ∣ na + nb := by
  have := line_divisible_general 1 2 na nb (by decide) (by nlinarith)
  simpa using this

/-- In fact the counts are a third and two thirds of `T` (either way round). -/
theorem two_ninths_counts (na nb : ℕ) (e : 9 * (na * nb) = 2 * (na + nb) ^ 2) :
    3 ∣ na + nb ∧ ((na + nb = 3 * na ∧ nb = 2 * na) ∨ (na + nb = 3 * nb ∧ na = 2 * nb)) := by
  have h3 := line_divisible na nb e
  have hq : (2 * (na : ℚ) - nb) * (na - 2 * nb) = 0 := by
    have : (9 * (na * nb) : ℚ) = 2 * ((na : ℚ) + nb) ^ 2 := by exact_mod_cast e
    nlinarith
  refine ⟨h3, ?_⟩
  rcases mul_eq_zero.mp hq with h1 | h1
  · left
    have : (nb : ℚ) = 2 * na := by linarith
    have hb : nb = 2 * na := by exact_mod_cast this
    exact ⟨by omega, hb⟩
  · right
    have : (na : ℚ) = 2 * nb := by linarith
    have hb : na = 2 * nb := by exact_mod_cast this
    exact ⟨by omega, hb⟩

/-- And a line of `T` layers carries it whenever `3 ∣ T` (counts `T/3`, `2T/3`). -/
theorem line_carries (k : ℕ) : shareProd k (2 * k) = 2 / 9 ∨ k = 0 := by
  by_cases hk : k = 0
  · exact Or.inr hk
  · left
    rw [shareProd_two_ninths_iff k (2 * k) (by omega)]
    exact Or.inl rfl

/-! ## 3. Three true statements at one share -/

theorem step_two_ninths : shareProd 1 2 = 2 / 9 := by
  unfold shareProd; norm_num

/-- The step is `2/9`; the period is nine; a NOR's heat is greatest at bit share `2/3`. Three
true statements at one share; no mechanism ties them (open lead). -/
theorem meet_at_third :
    shareProd 1 2 = 2 / 9
    ∧ (Nat.Coprime (1 * 2) ((1 + 2) ^ 2) ∧ (1 + 2) ^ 2 = 9 ∧ ∀ s : ℕ, s ^ 2 = 9 → s = 3)
    ∧ (heat (2 / 3) = 4 / 3 ∧ ∀ p : ℝ, 0 ≤ p → p ≤ 1 → p ≠ 2 / 3 → heat p < 4 / 3) :=
  ⟨step_two_ninths, NinePoints.nine, heat_two_thirds, fun _ h0 h1 hp => heat_lt_two_thirds h0 h1 hp⟩

end TopDown.Floor.ObserverShareProduct
