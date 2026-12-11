import Mathlib

/-!
# Nine points: the step of the observer's angle, in lowest terms (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOT-273
**Shows:**
- `step_lowest_terms`: `Nat.Coprime p r → Nat.Coprime (p*r) ((p+r)^2)`: the fraction `p r/(p+r)²` is already in lowest terms, so its denominator, hence the period of the angle, is exactly `(p+r)²`.
- `period_first_return`: for `a` coprime to `d`, the first `n ≥ 1` with `d ∣ n a` is `d` (`d ∣ d a`, and `d ∣ n a, n > 0 → d ≤ n`).
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Floor.NinePoints

theorem step_lowest_terms (p r : ℕ) (h : Nat.Coprime p r) :
    Nat.Coprime (p * r) ((p + r) ^ 2) := by
  apply Nat.Coprime.pow_right
  apply Nat.Coprime.mul_left
  · simpa [Nat.coprime_comm, Nat.coprime_add_self_right] using h
  · simpa [Nat.coprime_comm, Nat.coprime_self_add_right] using h.symm

theorem period_first_return (a d : ℕ) (h : Nat.Coprime a d) :
    d ∣ d * a ∧ ∀ n : ℕ, 0 < n → d ∣ n * a → d ≤ n := by
  refine ⟨Dvd.intro _ rfl, fun n hn hd => ?_⟩
  have : d ∣ n := (Nat.Coprime.symm h).dvd_of_dvd_mul_right hd
  exact Nat.le_of_dvd hn this

theorem points_distinct (a d : ℕ) (h : Nat.Coprime a d) (k l : ℕ) (hk : k < d) (hl : l < d)
    (e : a * k % d = a * l % d) : k = l := by
  have e' : a * k ≡ a * l [MOD d] := e
  have := Nat.ModEq.cancel_left_of_coprime (Nat.Coprime.gcd_eq_one h.symm ▸ rfl) e'
  exact (Nat.ModEq.eq_of_lt_of_lt this hk hl)

theorem nine : Nat.Coprime (1 * 2) ((1 + 2) ^ 2) ∧ (1 + 2) ^ 2 = 9 ∧
    ∀ s : ℕ, s ^ 2 = 9 → s = 3 := by
  refine ⟨by decide, by norm_num, fun s hs => ?_⟩
  have : s ≤ 3 := by nlinarith
  interval_cases s <;> simp_all

theorem not_on_grid_30 (p r : ℕ) (h : Nat.Coprime p r) (hd : (p + r) ^ 2 ∣ 30 * (p * r)) :
    p + r = 1 := by
  have hc := step_lowest_terms p r h
  have h30 : (p + r) ^ 2 ∣ 30 := hc.symm.dvd_of_dvd_mul_right hd
  have hle : (p + r) ^ 2 ≤ 30 := Nat.le_of_dvd (by norm_num) h30
  have hq : p + r ≤ 5 := by nlinarith
  generalize p + r = q at *
  interval_cases q <;> simp_all

end TopDown.Floor.NinePoints
