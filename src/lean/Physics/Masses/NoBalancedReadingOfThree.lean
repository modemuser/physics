import Mathlib
import Physics.E8.Basic

/-!
# No balanced reading of three

**Records:** CRY-1149
**Shows:**
- `koide_three_int_zero`: for any integers `g0, g1, g2 : ℤ`, `g0^2 + g1^2 + g2^2 = 4 * (g0 * g1 + g1 * g2 + g2 * g0) → g0 = 0 ∧ g1 = 0 ∧ g2 = 0`.
- `koide_three_rat_zero`: the same implication over `ℚ`.
- `no_balanced_rational_reading_of_three`: no triple `(x0, x1, x2 : ℚ)` satisfies `(x0^2 + x1^2 + x2^2) / (x0 + x1 + x2)^2 = 2 / 3` (since `x0 + x1 + x2 ≠ 0` forces the quadratic identity and hence `x0 = x1 = x2 = 0`, contradicting non-zero denominator).
**Does not show:**
- Standard integer and rational arithmetic (`Mathlib`).
- Irrational readings of a ring of three (where `A / c0 = sqrt 2` can be solved over `ℝ`, e.g. with phase `delta`).
- Imbalanced rational readings of a ring of three (e.g. `(1, 0, -1)` with `c0 = 0`, or `(1, 1, 0)` with `Q = 1/2`).
**Rests on:** none (mathematics only)
-/

namespace Physics.Masses.NoBalancedReadingOfThree

private lemma sq_mod_four (n : ℤ) : n ^ 2 % 4 = 0 ∨ n ^ 2 % 4 = 1 := by
  have hm : n % 2 = 0 ∨ n % 2 = 1 := by omega
  let q := n / 2
  rcases hm with h0 | h1
  · have hn : n = 2 * q := by omega
    have hsq : n ^ 2 = 4 * q ^ 2 := by rw [hn]; ring
    left; omega
  · have hn : n = 2 * q + 1 := by omega
    have hsq : n ^ 2 = 4 * (q ^ 2 + q) + 1 := by rw [hn]; ring
    right; omega

private lemma even_of_sq_sum_eq_four_mul (g0 g1 g2 m : ℤ)
    (h : g0 ^ 2 + g1 ^ 2 + g2 ^ 2 = 4 * m) :
    2 ∣ g0 ∧ 2 ∣ g1 ∧ 2 ∣ g2 := by
  have h0 := sq_mod_four g0
  have h1 := sq_mod_four g1
  have h2 := sq_mod_four g2
  have hsum : (g0 ^ 2 + g1 ^ 2 + g2 ^ 2) % 4 = 0 := by omega
  have hmod : g0 ^ 2 % 4 = 0 ∧ g1 ^ 2 % 4 = 0 ∧ g2 ^ 2 % 4 = 0 := by
    rcases h0 with a0 | a0 <;> rcases h1 with a1 | a1 <;> rcases h2 with a2 | a2 <;> omega
  have hev : ∀ x : ℤ, x ^ 2 % 4 = 0 → 2 ∣ x := by
    intro x hx
    by_contra hnot
    have ho : x % 2 = 1 := by omega
    let qx := x / 2
    have hx1 : x = 2 * qx + 1 := by omega
    have hsq : x ^ 2 = 4 * (qx ^ 2 + qx) + 1 := by rw [hx1]; ring
    omega
  exact ⟨hev g0 hmod.1, hev g1 hmod.2.1, hev g2 hmod.2.2⟩

private lemma koide_descent :
    ∀ n : ℕ, ∀ g0 g1 g2 : ℤ,
      g0.natAbs + g1.natAbs + g2.natAbs ≤ n →
      g0 ^ 2 + g1 ^ 2 + g2 ^ 2 = 4 * (g0 * g1 + g1 * g2 + g2 * g0) →
      g0 = 0 ∧ g1 = 0 ∧ g2 = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro g0 g1 g2 hle h
    by_cases hz : g0 = 0 ∧ g1 = 0 ∧ g2 = 0
    · exact hz
    · have hpos : 0 < g0.natAbs + g1.natAbs + g2.natAbs := by omega
      have ⟨⟨a0, ha0⟩, ⟨a1, ha1⟩, ⟨a2, ha2⟩⟩ :=
        even_of_sq_sum_eq_four_mul g0 g1 g2 (g0 * g1 + g1 * g2 + g2 * g0) h
      have ha_eq : a0 ^ 2 + a1 ^ 2 + a2 ^ 2 = 4 * (a0 * a1 + a1 * a2 + a2 * a0) := by
        rw [ha0, ha1, ha2] at h
        linarith
      have hn0 : (2 * a0).natAbs = 2 * a0.natAbs := by omega
      have hn1 : (2 * a1).natAbs = 2 * a1.natAbs := by omega
      have hn2 : (2 * a2).natAbs = 2 * a2.natAbs := by omega
      have hlt : a0.natAbs + a1.natAbs + a2.natAbs < n := by omega
      have ⟨z0, z1, z2⟩ := ih (a0.natAbs + a1.natAbs + a2.natAbs) hlt a0 a1 a2 (le_refl _) ha_eq
      subst z0; subst z1; subst z2
      exact ⟨by omega, by omega, by omega⟩

theorem koide_three_int_zero (g0 g1 g2 : ℤ)
    (h : g0 ^ 2 + g1 ^ 2 + g2 ^ 2 = 4 * (g0 * g1 + g1 * g2 + g2 * g0)) :
    g0 = 0 ∧ g1 = 0 ∧ g2 = 0 :=
  koide_descent (g0.natAbs + g1.natAbs + g2.natAbs) g0 g1 g2 (le_refl _) h

theorem koide_three_rat_zero (x0 x1 x2 : ℚ)
    (h : x0 ^ 2 + x1 ^ 2 + x2 ^ 2 = 4 * (x0 * x1 + x1 * x2 + x2 * x0)) :
    x0 = 0 ∧ x1 = 0 ∧ x2 = 0 := by
  let d0 : ℤ := (x0.den : ℤ)
  let d1 : ℤ := (x1.den : ℤ)
  let d2 : ℤ := (x2.den : ℤ)
  let D : ℤ := d0 * d1 * d2
  have hDpos : (0 : ℚ) < D := by
    dsimp [D, d0, d1, d2]; positivity
  have hDne : (D : ℚ) ≠ 0 := ne_of_gt hDpos
  have hx0 : ∃ g0 : ℤ, (D : ℚ) * x0 = g0 := by
    refine ⟨x0.num * d1 * d2, ?_⟩
    have hd0 : (d0 : ℚ) ≠ 0 := by dsimp [d0]; exact Nat.cast_ne_zero.mpr x0.den_nz
    have hr0 : (x0.num : ℚ) / (d0 : ℚ) = x0 := by dsimp [d0]; exact Rat.num_div_den x0
    have hmul0 : (d0 : ℚ) * x0 = (x0.num : ℚ) :=
      (congrArg ((d0 : ℚ) * ·) hr0.symm).trans (mul_div_cancel₀ _ hd0)
    calc (D : ℚ) * x0 = ((d1 * d2 : ℤ) : ℚ) * ((d0 : ℚ) * x0) := by dsimp [D]; push_cast; ring
      _ = ((d1 * d2 : ℤ) : ℚ) * (x0.num : ℚ) := congrArg _ hmul0
      _ = ((x0.num * d1 * d2 : ℤ) : ℚ) := by push_cast; ring
  have hx1 : ∃ g1 : ℤ, (D : ℚ) * x1 = g1 := by
    refine ⟨d0 * x1.num * d2, ?_⟩
    have hd1 : (d1 : ℚ) ≠ 0 := by dsimp [d1]; exact Nat.cast_ne_zero.mpr x1.den_nz
    have hr1 : (x1.num : ℚ) / (d1 : ℚ) = x1 := by dsimp [d1]; exact Rat.num_div_den x1
    have hmul1 : (d1 : ℚ) * x1 = (x1.num : ℚ) :=
      (congrArg ((d1 : ℚ) * ·) hr1.symm).trans (mul_div_cancel₀ _ hd1)
    calc (D : ℚ) * x1 = ((d0 * d2 : ℤ) : ℚ) * ((d1 : ℚ) * x1) := by dsimp [D]; push_cast; ring
      _ = ((d0 * d2 : ℤ) : ℚ) * (x1.num : ℚ) := congrArg _ hmul1
      _ = ((d0 * x1.num * d2 : ℤ) : ℚ) := by push_cast; ring
  have hx2 : ∃ g2 : ℤ, (D : ℚ) * x2 = g2 := by
    refine ⟨d0 * d1 * x2.num, ?_⟩
    have hd2 : (d2 : ℚ) ≠ 0 := by dsimp [d2]; exact Nat.cast_ne_zero.mpr x2.den_nz
    have hr2 : (x2.num : ℚ) / (d2 : ℚ) = x2 := by dsimp [d2]; exact Rat.num_div_den x2
    have hmul2 : (d2 : ℚ) * x2 = (x2.num : ℚ) :=
      (congrArg ((d2 : ℚ) * ·) hr2.symm).trans (mul_div_cancel₀ _ hd2)
    calc (D : ℚ) * x2 = ((d0 * d1 : ℤ) : ℚ) * ((d2 : ℚ) * x2) := by dsimp [D]; push_cast; ring
      _ = ((d0 * d1 : ℤ) : ℚ) * (x2.num : ℚ) := congrArg _ hmul2
      _ = ((d0 * d1 * x2.num : ℤ) : ℚ) := by push_cast; ring
  rcases hx0 with ⟨g0, hg0⟩
  rcases hx1 with ⟨g1, hg1⟩
  rcases hx2 with ⟨g2, hg2⟩
  have hq : ((g0 ^ 2 + g1 ^ 2 + g2 ^ 2 : ℤ) : ℚ) = ((4 * (g0 * g1 + g1 * g2 + g2 * g0) : ℤ) : ℚ) := by
    push_cast
    rw [← hg0, ← hg1, ← hg2]
    linear_combination (D : ℚ) ^ 2 * h
  have hint : g0 ^ 2 + g1 ^ 2 + g2 ^ 2 = 4 * (g0 * g1 + g1 * g2 + g2 * g0) :=
    Int.cast_injective hq
  have ⟨z0, z1, z2⟩ := koide_three_int_zero g0 g1 g2 hint
  rw [z0, Int.cast_zero] at hg0
  rw [z1, Int.cast_zero] at hg1
  rw [z2, Int.cast_zero] at hg2
  exact ⟨(mul_eq_zero.mp hg0).resolve_left hDne,
         (mul_eq_zero.mp hg1).resolve_left hDne,
         (mul_eq_zero.mp hg2).resolve_left hDne⟩

theorem no_balanced_rational_reading_of_three (x0 x1 x2 : ℚ) :
    (x0 ^ 2 + x1 ^ 2 + x2 ^ 2) / (x0 + x1 + x2) ^ 2 ≠ 2 / 3 := by
  intro hq
  have hsum : x0 + x1 + x2 ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by decide : 2 ≠ 0), div_zero] at hq
    norm_num at hq
  have hsq : (x0 + x1 + x2) ^ 2 ≠ 0 := pow_ne_zero 2 hsum
  have hcross : x0 ^ 2 + x1 ^ 2 + x2 ^ 2 = 4 * (x0 * x1 + x1 * x2 + x2 * x0) := by
    have hmul : 3 * (x0 ^ 2 + x1 ^ 2 + x2 ^ 2) = 2 * (x0 + x1 + x2) ^ 2 := by
      field_simp [hsq] at hq
      linarith
    linarith
  have ⟨z0, z1, z2⟩ := koide_three_rat_zero x0 x1 x2 hcross
  apply hsum
  simp [z0, z1, z2]

#print axioms koide_three_int_zero
#print axioms koide_three_rat_zero
#print axioms no_balanced_rational_reading_of_three
#print axioms no_balanced_rational_reading_of_three

end Physics.Masses.NoBalancedReadingOfThree
