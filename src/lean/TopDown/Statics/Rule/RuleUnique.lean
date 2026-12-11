import TopDown.Statics.Rule.Schwarzschild

/-!
# Stage 1 — the rule is the only one (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** STA-021
**Shows:**
- Formalises top-down statements including rule_mem_family, coeff_one_add_C_mul_X_pow, HP_ne_zero, TP_ne_zero, ite_one_eq_zero, S1_poly.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Statics.Rule.RuleUnique
open TopDown.Statics.Rule.Defs TopDown.Statics.Rule.Schwarzschild

open Polynomial

noncomputable section

/-- Tick count of the family, `T = 1 − a·u`. -/
def Tf (a u : ℝ) : ℝ := 1 - a * u

/-- Heat count of the family, `H = 1 + b·u`. -/
def Hf (b u : ℝ) : ℝ := 1 + b * u

/-- Clock of the family, `N = Tᵖ / H^q`. -/
def Nf (a b : ℝ) (p q : ℕ) (u : ℝ) : ℝ := Tf a u ^ p / Hf b u ^ q

/-- Ruler of the family, `L = Hˢ / Tᵗ`. -/
def Lf (a b : ℝ) (s t : ℕ) (u : ℝ) : ℝ := Hf b u ^ s / Tf a u ^ t

/-- The rule is the family member `(a, b, p, q, s, t) = (1/2, 1/2, 1, 1, 2, 0)`. -/
lemma rule_mem_family : Nf (1/2) (1/2) 1 1 = Nr ∧ Lf (1/2) (1/2) 2 0 = Lr := by
  constructor <;> funext u <;> simp only [Nf, Lf, Nr, Lr, Tf, Hf, Tr, Hr, pow_one, pow_zero,
    div_one] <;> ring

/-! ### Polynomial lemmas -/

/-- Coefficients of `(1 + c·X)ⁿ`: binomial theorem. -/
lemma coeff_one_add_C_mul_X_pow (c : ℝ) (n k : ℕ) :
    ((1 + C c * X) ^ n).coeff k = c ^ k * n.choose k := by
  induction n generalizing k with
  | zero => cases k <;> simp [coeff_one]
  | succ n ih =>
    have e : (1 + C c * X) ^ (n + 1) = (1 + C c * X) ^ n + ((1 + C c * X) ^ n * C c) * X := by
      ring
    rw [e, coeff_add]
    cases k with
    | zero => simp [ih]
    | succ k =>
      rw [coeff_mul_X, coeff_mul_C, ih, ih, Nat.choose_succ_succ]
      push_cast
      ring

/-- Polynomial version of `T`: `1 + (−a)·X`. -/
def TP (a : ℝ) : ℝ[X] := 1 + C (-a) * X

/-- Polynomial version of `H`: `1 + b·X`. -/
def HP (b : ℝ) : ℝ[X] := 1 + C b * X

@[simp] lemma eval_TP (a x : ℝ) : (TP a).eval x = Tf a x := by simp [TP, Tf]; ring

@[simp] lemma eval_HP (b x : ℝ) : (HP b).eval x = Hf b x := by simp [HP, Hf]

lemma HP_ne_zero (b : ℝ) : HP b ≠ 0 := fun h => by
  have := congrArg (eval 0) h; simp [Hf] at this

lemma TP_ne_zero (a : ℝ) : TP a ≠ 0 := fun h => by
  have := congrArg (eval 0) h; simp [Tf] at this

lemma ite_one_eq_zero {k : ℕ} (hk : k ≠ 1) : (if k = 1 then (2 : ℝ) else 0) = 0 := by
  simp [hk]

/-! ### Step 1: (S1) on an interval is a polynomial identity -/

/-- Cleared form of (S1) as an identity of polynomials. -/
lemma S1_poly {a b M ε : ℝ} {p q s t : ℕ} (ha : 0 < a) (hb : 0 < b) (hM : 0 < M) (hε : 0 < ε)
    (h1 : ∀ u ∈ Set.Ioo 0 ε, S1 M (Nf a b p q) (Lf a b s t) u) :
    TP a ^ (2 * p) * HP b ^ s + C 2 * X * TP a ^ t * HP b ^ (2 * q) = HP b ^ (2 * q + s) := by
  apply Polynomial.eq_of_infinite_eval_eq
  have hδ : 0 < min ε (1 / a) := lt_min hε (by positivity)
  refine Set.Infinite.mono ?_ (Set.Ioo_infinite hδ)
  intro u ⟨hu0, hu1⟩
  have huε : u < ε := lt_of_lt_of_le hu1 (min_le_left _ _)
  have hua : u < 1 / a := lt_of_lt_of_le hu1 (min_le_right _ _)
  have hT : 0 < Tf a u := by
    unfold Tf; rw [lt_div_iff₀ ha] at hua; linarith
  have hH : 0 < Hf b u := by unfold Hf; positivity
  have h := h1 u ⟨hu0, huε⟩
  unfold S1 Nf Lf at h
  rw [two_M_div_R hM.ne' hu0.ne'] at h
  show eval u _ = eval u _
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_TP, eval_HP]
  have hT' : Tf a u ^ t ≠ 0 := pow_ne_zero _ hT.ne'
  have hH' : Hf b u ^ s ≠ 0 := pow_ne_zero _ hH.ne'
  have hHq : Hf b u ^ q ≠ 0 := pow_ne_zero _ hH.ne'
  field_simp at h
  linear_combination h

/-! ### Step 2: order of vanishing at `u = −1/b` forces `s = 2q` -/

lemma s_eq_two_q {a b : ℝ} {p q s t : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hP : TP a ^ (2 * p) * HP b ^ s + C 2 * X * TP a ^ t * HP b ^ (2 * q) =
      HP b ^ (2 * q + s)) : s = 2 * q := by
  have hH0 : (HP b).eval (-1 / b) = 0 := by
    rw [eval_HP, Hf]; field_simp; ring
  have hT0 : 0 < (TP a).eval (-1 / b) := by
    rw [eval_TP, Tf]
    have e : a * (-1 / b) = -(a / b) := by ring
    rw [e]; linarith [div_pos ha hb]
  rcases lt_trichotomy s (2 * q) with hlt | heq | hgt
  · -- s < 2q: cancel H^s, evaluate at −1/b
    obtain ⟨k, hk⟩ : ∃ k, 2 * q = s + k + 1 := ⟨2 * q - s - 1, by omega⟩
    rw [hk] at hP
    have hc : HP b ^ s * (TP a ^ (2 * p) + C 2 * X * TP a ^ t * HP b ^ (k + 1)) =
        HP b ^ s * HP b ^ (s + k + 1) := by
      linear_combination hP
    have := congrArg (eval (-1 / b)) (mul_left_cancel₀ (pow_ne_zero _ (HP_ne_zero b)) hc)
    simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X] at this
    rw [hH0, zero_pow (show k + 1 ≠ 0 by omega), zero_pow (show s + k + 1 ≠ 0 by omega),
      mul_zero, add_zero] at this
    exact absurd this (pow_pos hT0 _).ne'
  · exact heq
  · -- s > 2q: cancel H^{2q}, evaluate at −1/b
    obtain ⟨k, hk⟩ : ∃ k, s = 2 * q + k + 1 := ⟨s - 2 * q - 1, by omega⟩
    rw [hk] at hP
    have hc : HP b ^ (2 * q) * (TP a ^ (2 * p) * HP b ^ (k + 1) + C 2 * X * TP a ^ t) =
        HP b ^ (2 * q) * HP b ^ (2 * q + k + 1) := by
      linear_combination hP
    have := congrArg (eval (-1 / b)) (mul_left_cancel₀ (pow_ne_zero _ (HP_ne_zero b)) hc)
    simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X] at this
    rw [hH0, zero_pow (show k + 1 ≠ 0 by omega), zero_pow (show 2 * q + k + 1 ≠ 0 by omega),
      mul_zero, zero_add] at this
    have hx : (2 : ℝ) * (-1 / b) ≠ 0 := mul_ne_zero two_ne_zero (div_ne_zero (by norm_num) hb.ne')
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hx
    · exact absurd h (pow_pos hT0 _).ne'

/-! ### Step 3: the root `u = 1/a` forces `t = 0` -/

lemma t_eq_zero {a b : ℝ} {p q t : ℕ} (ha : 0 < a) (hb : 0 < b) (hpq : ¬(p = 0 ∧ q = 0))
    (hP : TP a ^ (2 * p) + C 2 * X * TP a ^ t = HP b ^ (2 * q)) : t = 0 := by
  by_contra ht
  have hT1 : (TP a).eval (1 / a) = 0 := by
    rw [eval_TP, Tf, mul_one_div_cancel ha.ne', sub_self]
  have hH1 : 1 < (HP b).eval (1 / a) := by
    rw [eval_HP, Hf]; have : 0 < b * (1 / a) := by positivity
    linarith
  have := congrArg (eval (1 / a)) hP
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X] at this
  rw [hT1, zero_pow ht, mul_zero, add_zero] at this
  rcases Nat.eq_zero_or_pos p with hp | hp
  · subst hp
    have hq : q ≠ 0 := fun hq => hpq ⟨rfl, hq⟩
    rw [mul_zero, pow_zero] at this
    have := one_lt_pow₀ hH1 (n := 2 * q) (by omega)
    linarith
  · rw [zero_pow (by omega)] at this
    have := pow_pos (lt_trans one_pos hH1) (2 * q)
    linarith

/-! ### Step 4: coefficients of `H^{2q} = T^{2p} + 2u` -/

lemma final_step {a b : ℝ} {p q : ℕ} (ha : 0 < a) (hb : 0 < b) (hq : q ≠ 0)
    (hP : HP b ^ (2 * q) = TP a ^ (2 * p) + C 2 * X) :
    a = 1 / 2 ∧ b = 1 / 2 ∧ p = 1 ∧ q = 1 := by
  have co : ∀ k, b ^ k * ((2 * q).choose k : ℝ) =
      (-a) ^ k * ((2 * p).choose k : ℝ) + if k = 1 then 2 else 0 := by
    intro k
    have := congrArg (fun P => coeff P k) hP
    simp only [HP, TP, coeff_add, coeff_C_mul_X, coeff_one_add_C_mul_X_pow] at this
    exact this
  -- top coefficient: p = q
  have hpq : p = q := by
    rcases lt_trichotomy p q with h | h | h
    · have := co (2 * q)
      rw [Nat.choose_self, Nat.choose_eq_zero_of_lt (by omega), ite_one_eq_zero (by omega),
        Nat.cast_one, Nat.cast_zero, mul_one, mul_zero, add_zero] at this
      exact absurd this (pow_ne_zero _ hb.ne')
    · exact h
    · have := co (2 * p)
      rw [Nat.choose_self, Nat.choose_eq_zero_of_lt (by omega), ite_one_eq_zero (by omega),
        Nat.cast_one, Nat.cast_zero, mul_one, mul_zero, add_zero] at this
      exact absurd this.symm (pow_ne_zero _ (neg_ne_zero.mpr ha.ne'))
  subst hpq
  -- top coefficient again: a = b
  have hab : a = b := by
    have := co (2 * p)
    rw [Nat.choose_self, ite_one_eq_zero (by omega), Even.neg_pow ⟨p, by ring⟩,
      Nat.cast_one, mul_one, mul_one, add_zero] at this
    exact (pow_left_inj₀ ha.le hb.le (by omega)).mp this.symm
  subst hab
  -- u³ coefficient: 2·C(2p,3)·a³ = 0, so 2p < 3, so p = 1
  have hp1 : p = 1 := by
    have h3 := co 3
    rw [ite_one_eq_zero (by omega)] at h3
    have : ((2 * p).choose 3 : ℝ) * (2 * a ^ 3) = 0 := by linear_combination h3
    rcases mul_eq_zero.mp this with h | h
    · have := Nat.choose_eq_zero_iff.mp (by exact_mod_cast h); omega
    · exact absurd h (by positivity)
  subst hp1
  -- u coefficient: 4a = 2
  have h1 := co 1
  norm_num at h1
  refine ⟨?_, ?_, rfl, rfl⟩ <;> linarith

/-! ### Main theorems -/

/-- **(S1) alone singles out the rule.** If, for some mass `M > 0`, the clock law
`N² = 1 − 2M/R` holds exactly on some interval `0 < u < ε` for a family member, then
`a = b = 1/2`, `p = q = 1`, `s = 2`, `t = 0`. Physically: demanding only that clocks run at
Schwarzschild's rate everywhere near infinity already fixes how ticks and heat respond to the
mass, the clock (ticks/heat) and the ruler (heat²). -/
theorem unique_of_S1 {a b M ε : ℝ} {p q s t : ℕ} (ha : 0 < a) (hb : 0 < b) (hM : 0 < M)
    (hε : 0 < ε) (hpq : ¬(p = 0 ∧ q = 0)) (hst : ¬(s = 0 ∧ t = 0))
    (h1 : ∀ u ∈ Set.Ioo 0 ε, S1 M (Nf a b p q) (Lf a b s t) u) :
    a = 1 / 2 ∧ b = 1 / 2 ∧ p = 1 ∧ q = 1 ∧ s = 2 ∧ t = 0 := by
  have hP := S1_poly ha hb hM hε h1
  have hs := s_eq_two_q ha hb hP
  subst hs
  -- cancel H^{2q}
  have hc : HP b ^ (2 * q) * (TP a ^ (2 * p) + C 2 * X * TP a ^ t) =
      HP b ^ (2 * q) * HP b ^ (2 * q) := by
    linear_combination hP
  have hP' := mul_left_cancel₀ (pow_ne_zero _ (HP_ne_zero b)) hc
  have ht := t_eq_zero ha hb hpq hP'
  subst ht
  have hq : q ≠ 0 := fun hq => hst ⟨by omega, rfl⟩
  have hP'' : HP b ^ (2 * q) = TP a ^ (2 * p) + C 2 * X := by
    rw [← hP']; ring
  obtain ⟨h1, h2, h3, h4⟩ := final_step ha hb hq hP''
  exact ⟨h1, h2, h3, h4, by omega, rfl⟩

/-- **Stage 1b, uniqueness.** For all real `a, b > 0` and natural `p, q, s, t` (not `p = q = 0`,
not `s = t = 0`): if both Schwarzschild conditions (S1) and (S2) hold for every `u` in some
interval `(0, ε)`, then the family member is the rule, `a = b = 1/2`, `p = q = 1`, `s = 2`,
`t = 0`. No other way of tying clock and ruler to ticks and heat reproduces Schwarzschild. -/
theorem unique {a b M ε : ℝ} {p q s t : ℕ} (ha : 0 < a) (hb : 0 < b) (hM : 0 < M)
    (hε : 0 < ε) (hpq : ¬(p = 0 ∧ q = 0)) (hst : ¬(s = 0 ∧ t = 0))
    (h : ∀ u ∈ Set.Ioo 0 ε, S1 M (Nf a b p q) (Lf a b s t) u ∧ S2 M (Lf a b s t) u) :
    a = 1 / 2 ∧ b = 1 / 2 ∧ p = 1 ∧ q = 1 ∧ s = 2 ∧ t = 0 :=
  unique_of_S1 ha hb hM hε hpq hst (fun u hu => (h u hu).1)

/-- **…and the rule does pass.** The uniqueness theorem is not vacuous: the member
`(1/2, 1/2, 1, 1, 2, 0)` satisfies (S1) and (S2) on `(0, 2)`. -/
theorem rule_passes {M : ℝ} (hM : 0 < M) :
    ∀ u ∈ Set.Ioo (0 : ℝ) 2,
      S1 M (Nf (1/2) (1/2) 1 1) (Lf (1/2) (1/2) 2 0) u ∧ S2 M (Lf (1/2) (1/2) 2 0) u := by
  rw [rule_mem_family.1, rule_mem_family.2]
  exact fun u hu => rule_is_schwarzschild hM hu.1 hu.2

/-- The six values of `a` and `b` scanned in run 212. -/
def grid212 : Set ℝ := {1/4, 1/3, 1/2, 2/3, 1, 2}

/-- **Stage 1a, run-212 grid.** Among the 22,500 rules of run 212 (`a, b` from
`{1/4, 1/3, 1/2, 2/3, 1, 2}`, exponents `0…4`), the only one satisfying (S1) and (S2) on an
interval is `(1/2, 1/2, 1, 1, 2, 0)`. (The degenerate tuples `p = q = 0` or `s = t = 0`
fail (S1) outright; see `degenerate_fail`.) Proved as a corollary of `unique`. -/
theorem unique_finite {a b M ε : ℝ} {p q s t : ℕ} (ha : a ∈ grid212) (hb : b ∈ grid212)
    (_hp : p ≤ 4) (_hq : q ≤ 4) (_hs : s ≤ 4) (_ht : t ≤ 4) (hM : 0 < M) (hε : 0 < ε)
    (hpq : ¬(p = 0 ∧ q = 0)) (hst : ¬(s = 0 ∧ t = 0))
    (h : ∀ u ∈ Set.Ioo 0 ε, S1 M (Nf a b p q) (Lf a b s t) u ∧ S2 M (Lf a b s t) u) :
    a = 1 / 2 ∧ b = 1 / 2 ∧ p = 1 ∧ q = 1 ∧ s = 2 ∧ t = 0 := by
  have pos : ∀ x ∈ grid212, 0 < x := by
    intro x hx; simp only [grid212, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  exact unique (pos a ha) (pos b hb) hM hε hpq hst h

/-- **Degenerate members fail.** A frozen clock (`p = q = 0`, so `N = 1`) or a rigid ruler
(`s = t = 0`, so `L = 1`) cannot satisfy (S1) on any interval `(0, ε)`. -/
theorem degenerate_fail {a b M ε : ℝ} {p q s t : ℕ} (ha : 0 < a) (hb : 0 < b) (hM : 0 < M)
    (hε : 0 < ε) (hdeg : (p = 0 ∧ q = 0) ∨ (s = 0 ∧ t = 0)) :
    ¬ ∀ u ∈ Set.Ioo 0 ε, S1 M (Nf a b p q) (Lf a b s t) u := by
  intro h1
  have hP := S1_poly ha hb hM hε h1
  rcases hdeg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · -- N = 1: then 2u·Tᵗ = 0 as polynomials, impossible
    have h0 : C 2 * X * TP a ^ t = 0 := by linear_combination hP
    exact (mul_ne_zero (mul_ne_zero (by simp) X_ne_zero) (pow_ne_zero _ (TP_ne_zero a))) h0
  · -- L = 1: then T^{2p} = (1 − 2u)·H^{2q}
    have h2 : TP a ^ (2 * p) = (1 - C 2 * X) * HP b ^ (2 * q) := by linear_combination hP
    have e := congrArg (eval (1 / 2)) h2
    simp only [eval_pow, eval_mul, eval_sub, eval_one, eval_C, eval_X, eval_TP] at e
    rw [show (1 : ℝ) - 2 * (1 / 2) = 0 by norm_num, zero_mul] at e
    have hp : 2 * p ≠ 0 := by
      intro h; rw [h, pow_zero] at e; exact one_ne_zero e
    have ha2 : Tf a (1 / 2) = 0 := (pow_eq_zero_iff hp).mp e
    have : a = 2 := by unfold Tf at ha2; linarith
    subst this
    -- so T = 1 − 2u; cancel one factor and evaluate at u = 1/2
    have hTP : TP 2 = 1 - C 2 * X := by unfold TP; rw [C_neg]; ring
    obtain ⟨m, hm⟩ : ∃ m, 2 * p = m + 1 := ⟨2 * p - 1, by omega⟩
    rw [hTP, hm, pow_succ] at h2
    have hne : (1 - C 2 * X : ℝ[X]) ≠ 0 := fun h => by
      have := congrArg (eval 0) h; simp at this
    have h3 : (1 - C 2 * X) ^ m = HP b ^ (2 * q) :=
      mul_right_cancel₀ hne (h2.trans (mul_comm _ _))
    have e2 := congrArg (eval (1 / 2)) h3
    simp only [eval_pow, eval_sub, eval_one, eval_mul, eval_C, eval_X, eval_HP] at e2
    rw [show (1 : ℝ) - 2 * (1 / 2) = 0 by norm_num, zero_pow (by omega)] at e2
    have : 0 < Hf b (1 / 2) := by unfold Hf; positivity
    exact (pow_pos this _).ne e2

end

end TopDown.Statics.Rule.RuleUnique
