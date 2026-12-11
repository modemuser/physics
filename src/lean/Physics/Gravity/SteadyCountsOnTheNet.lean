import Mathlib
import Physics.SpaceTime.TwoTimes

/-!
# Steady counts on the net: the space reduction and the visit count

**Records:** CRY-829
**Shows:**
- (a) `rest_reduction`. On the infinite net `W = Fin 4 → ℤ` with the 8 steps `±e_i` (`stepW`): the doubled space image `X w a = ∑ i, w i * sg i a` (`sg i = 2 s_i`, with `two_mul_sv : 2 * sv i a = sg i a` and `X_real : ∑ i, (w i : ℝ) * sv i a = X w a / 2`, so `X/2` is the Lean's `x = ∑ w_i s_i` of `TwoTimes`), time `Tm w.
**Does not show:**
- (e) The far field: `|n| G n → 2/π` (precisely, `|G n - 2/(π |n|)| ≤ C / |n|^3` for `n` in doubled coordinates, `|n|` the Euclidean norm; run 1772's series gives `G = (1/(π r))(1 - (5/16) K4/r² + O(r⁻⁴))`, `r = |n|/2`).
- Uniqueness: that a steady count in balance with a finite source and tending to 0 equals `s G` (maximum principle).
- That the net `W` here is `chain Net`/`nbT` of `Reached/RuleInTimeOnLinks` and `Reached/earlier stage/GaussOnTheNet` (those are periodic boxes `Place n`; this file works on the infinite net `ℤ⁴` directly and does not import them).
- That a body at rest is a steady additive source (the source's additivity is a put-in of run 1772).
**Rests on:** none (mathematics only)
-/

namespace Physics.Gravity.SteadyCountsOnTheNet

noncomputable section

open Finset
open Physics.SpaceTime.TwoTimes (sv)

/-! ## (a) The reduction to space -/

/-- Places of the infinite net. -/
abbrev W := Fin 4 → ℤ

/-- The doubled space vectors `2 s_i`: all entries `±1`. -/
def sg : Fin 4 → Fin 3 → ℤ := ![![1, 1, 1], ![1, -1, -1], ![-1, 1, -1], ![-1, -1, 1]]

lemma two_mul_sv (i : Fin 4) (a : Fin 3) : 2 * sv i a = (sg i a : ℝ) := by
  fin_cases i <;> fin_cases a <;> simp [sv, sg] <;> norm_num

/-- Doubled space image of a place. -/
def X (w : W) : Fin 3 → ℤ := fun a => ∑ i, w i * sg i a

/-- Time of a place. -/
def Tm (w : W) : ℤ := ∑ i, w i

lemma X_real (w : W) (a : Fin 3) :
    (∑ i, (w i : ℝ) * sv i a) = (X w a : ℝ) / 2 := by
  have : ∀ i, (w i : ℝ) * sv i a = ((w i : ℝ) * (sg i a : ℝ)) / 2 := by
    intro i; rw [← two_mul_sv]; ring
  simp only [this, X]; push_cast; rw [← Finset.sum_div]

def ei (i : Fin 4) : W := Pi.single i 1

/-- the 8 steps `±e_i`. -/
def stepW (p : Fin 4 × Bool) : W := if p.2 then ei p.1 else -ei p.1

lemma X_add (w v : W) : X (w + v) = X w + X v := by
  funext a; simp [X, add_mul, Finset.sum_add_distrib]

lemma X_neg (v : W) : X (-v) = -X v := by
  funext a; simp [X, Finset.sum_neg_distrib]

lemma X_ei (i : Fin 4) : X (ei i) = sg i := by
  funext a; simp [X, ei, Pi.single_apply]

/-- the 8 space steps. -/
def stv (p : Fin 4 × Bool) : Fin 3 → ℤ := fun a => if p.2 then sg p.1 a else - sg p.1 a

lemma X_step (w : W) (p : Fin 4 × Bool) : X (w + stepW p) = X w + stv p := by
  rw [X_add]; congr 1
  rcases p with ⟨i, b⟩
  funext a
  cases b <;> simp [stepW, stv, X_neg, X_ei]

lemma Tm_step (w : W) (p : Fin 4 × Bool) :
    Tm (w + stepW p) = Tm w + (if p.2 then 1 else -1) := by
  rcases p with ⟨i, b⟩
  cases b <;> simp [stepW, Tm, ei, Finset.sum_add_distrib, Pi.single_apply, sub_eq_add_neg]

/-- sign vectors -/
def sgn (σ : Fin 3 → Bool) : Fin 3 → ℤ := fun a => if σ a then 1 else -1

def phi (p : Fin 4 × Bool) : Fin 3 → Bool := fun a => decide (p.2 = true ↔ 0 < sg p.1 a)

lemma phi_bij : Function.Bijective phi := by
  unfold phi sg; decide

lemma sgn_phi (p : Fin 4 × Bool) : sgn (phi p) = stv p := by
  rcases p with ⟨i, b⟩
  funext a
  fin_cases i <;> fin_cases a <;> cases b <;> simp [sgn, phi, stv, sg]

lemma sum_steps (g : (Fin 3 → ℤ) → ℝ) :
    ∑ p : Fin 4 × Bool, g (stv p) = ∑ σ : Fin 3 → Bool, g (sgn σ) :=
  Fintype.sum_bijective phi phi_bij _ _ (fun p => by rw [sgn_phi])

/-- all entries of the same parity -/
def SameParity (n : Fin 3 → ℤ) : Prop := ∀ a, n a % 2 = n 0 % 2

lemma X_parity (w : W) : SameParity (X w) := by
  intro a
  fin_cases a <;> simp [X, sg, Fin.sum_univ_four] <;> omega

lemma X_surj (n : Fin 3 → ℤ) (h : SameParity n) : ∃ w : W, X w = n := by
  have h1 := h 1; have h2 := h 2
  refine ⟨![(n 0 - n 0 % 2) / 2 + (n 1 - n 0 % 2) / 2 + (n 2 - n 0 % 2) / 2 + n 0 % 2,
    (n 0 - n 0 % 2) / 2, (n 1 - n 0 % 2) / 2, (n 2 - n 0 % 2) / 2], ?_⟩
  funext a
  fin_cases a <;> simp [X, sg, Fin.sum_univ_four] <;> omega

/-- (a) -/
theorem rest_reduction (f S : (Fin 3 → ℤ) → ℝ) :
    (∀ w : W, f (X w) = (1 / 8) * ∑ p : Fin 4 × Bool, f (X (w + stepW p)) + S (X w)) ↔
    (∀ n, SameParity n → f n = (1 / 8) * ∑ σ : Fin 3 → Bool, f (n + sgn σ) + S n) := by
  constructor
  · intro h n hn
    obtain ⟨w, rfl⟩ := X_surj n hn
    have := h w
    simp only [X_step] at this
    rw [sum_steps (fun m => f (X w + m))] at this
    exact this
  · intro h w
    have := h (X w) (X_parity w)
    simp only [X_step]
    rw [sum_steps (fun m => f (X w + m))]
    exact this


/-- the static fibre: adding `(k,k,k,k)` changes time by `4k` and not the space image. -/
theorem static_fibre (w : W) (k : ℤ) :
    X (w + fun _ => k) = X w ∧ Tm (w + fun _ => k) = Tm w + 4 * k := by
  constructor
  · funext a; fin_cases a <;> simp [X, sg, Fin.sum_univ_four] <;> ring
  · simp [Tm, Fin.sum_univ_four]; ring

/-- the kernel of the space map is exactly the static fibre. -/
theorem X_eq_zero_iff (w : W) : X w = 0 ↔ ∃ k : ℤ, w = fun _ => k := by
  constructor
  · intro h
    have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2
    simp [X, sg, Fin.sum_univ_four] at h0 h1 h2
    refine ⟨w 0, ?_⟩
    funext i; fin_cases i <;> simp <;> omega
  · rintro ⟨k, rfl⟩
    funext a; fin_cases a <;> simp [X, sg, Fin.sum_univ_four] <;> ring

/-! ## (b) The visit count -/

/-- binomial coefficient with integer lower index, zero below `0`. -/
def bn (m : ℕ) (j : ℤ) : ℝ := if 0 ≤ j then (m.choose j.toNat : ℝ) else 0

lemma bn_succ (m : ℕ) (j : ℤ) : bn (m + 1) j = bn m (j - 1) + bn m j := by
  rcases lt_trichotomy j 0 with h | h | h
  · have h1 : ¬ 0 ≤ j := by omega
    have h2 : ¬ 0 ≤ j - 1 := by omega
    unfold bn; rw [if_neg h1, if_neg h2, if_neg h1]; simp
  · subst h; simp [bn]
  · obtain ⟨t, rfl⟩ : ∃ t : ℕ, j = (t : ℤ) + 1 := ⟨(j - 1).toNat, by omega⟩
    have e : ((t : ℤ) + 1 - 1) = t := by ring
    have h1 : (0 : ℤ) ≤ (t : ℤ) + 1 := by omega
    have h2 : (0 : ℤ) ≤ (t : ℤ) := by omega
    unfold bn; rw [e, if_pos h1, if_pos h2, if_pos h1]
    simp [Nat.choose_succ_succ]

/-- one axis: probability that a simple walk of `m` steps is at `k`. -/
def q (m : ℕ) (k : ℤ) : ℝ := if 2 ∣ ((m : ℤ) + k) then bn m (((m : ℤ) + k) / 2) / 2 ^ m else 0

lemma q_succ (m : ℕ) (k : ℤ) : q (m + 1) k = (q m (k - 1) + q m (k + 1)) / 2 := by
  unfold q
  by_cases h : 2 ∣ ((m + 1 : ℕ) : ℤ) + k
  · obtain ⟨j, hj⟩ := h
    have e1 : 2 ∣ ((m : ℤ) + (k - 1)) := ⟨j - 1, by push_cast at hj; omega⟩
    have e2 : 2 ∣ ((m : ℤ) + (k + 1)) := ⟨j, by push_cast at hj; omega⟩
    have d0 : (((m + 1 : ℕ) : ℤ) + k) / 2 = j := by push_cast at hj ⊢; omega
    have d1 : ((m : ℤ) + (k - 1)) / 2 = j - 1 := by push_cast at hj; omega
    have d2 : ((m : ℤ) + (k + 1)) / 2 = j := by push_cast at hj; omega
    rw [if_pos ⟨j, hj⟩, if_pos e1, if_pos e2, d0, d1, d2, bn_succ]
    rw [pow_succ]; field_simp
  · have e1 : ¬ 2 ∣ ((m : ℤ) + (k - 1)) := by push_cast at h; omega
    have e2 : ¬ 2 ∣ ((m : ℤ) + (k + 1)) := by push_cast at h; omega
    rw [if_neg h, if_neg e1, if_neg e2]; simp

lemma q_zero (k : ℤ) : q 0 k = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk; simp [q, bn]
  · rw [if_neg hk]
    unfold q bn
    split_ifs with h1 h2
    · simp only [Nat.cast_zero, zero_add] at h1 h2 ⊢
      have : (k / 2).toNat ≠ 0 := by
        obtain ⟨j, hj⟩ := h1; omega
      simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero this)]
    · simp
    · simp

/-- three independent axes -/
def p (m : ℕ) (n : Fin 3 → ℤ) : ℝ := ∏ i, q m (n i)

lemma p_succ (m : ℕ) (n : Fin 3 → ℤ) :
    p (m + 1) n = (1 / 8) * ∑ σ : Fin 3 → Bool, p m (n + sgn σ) := by
  unfold p
  simp only [q_succ]
  have : ∀ i : Fin 3, (q m (n i - 1) + q m (n i + 1)) / 2
      = (1 / 2) * ∑ b : Bool, q m (n i + (if b then 1 else -1)) := by
    intro i; simp [Fintype.sum_bool]; ring_nf
  simp only [this]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  have h2 := Finset.prod_univ_sum (fun _ : Fin 3 => (Finset.univ : Finset Bool))
    (fun i b => q m (n i + (if b then 1 else -1)))
  rw [Fintype.piFinset_univ] at h2
  rw [h2]
  simp [sgn]; norm_num

lemma p_zero (n : Fin 3 → ℤ) : p 0 n = if n = 0 then 1 else 0 := by
  unfold p; simp only [q_zero]
  by_cases h : n = 0
  · subst h; simp
  · have : ∃ i, n i ≠ 0 := by
      by_contra hc; push_neg at hc; exact h (funext hc)
    obtain ⟨i, hi⟩ := this
    rw [if_neg h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-! Central bound. -/

lemma cb_sq (n : ℕ) : ((Nat.centralBinom n : ℝ)) ^ 2 * (2 * n + 1) ≤ 16 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := Nat.succ_mul_centralBinom_succ n
    have h' : ((n : ℝ) + 1) * (Nat.centralBinom (n + 1) : ℝ) = 2 * (2 * n + 1) * Nat.centralBinom n := by
      exact_mod_cast h
    have hn : (0 : ℝ) < ((n : ℝ) + 1) := by positivity
    have hc : (Nat.centralBinom (n + 1) : ℝ) = 2 * (2 * n + 1) * Nat.centralBinom n / ((n : ℝ) + 1) := by
      field_simp; linarith
    have hA : 4 * (2 * (n : ℝ) + 1) * (2 * n + 3) / ((n : ℝ) + 1) ^ 2 ≤ 16 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have hB : 0 ≤ (Nat.centralBinom n : ℝ) ^ 2 * (2 * n + 1) := by positivity
    have goal2 : (2 * (2 * (n : ℝ) + 1) * Nat.centralBinom n / ((n : ℝ) + 1)) ^ 2 * (2 * ((n : ℝ) + 1) + 1)
        ≤ 16 * 16 ^ n := by
      have key : (2 * (2 * (n : ℝ) + 1) * Nat.centralBinom n / ((n : ℝ) + 1)) ^ 2 * (2 * ((n : ℝ) + 1) + 1)
        = 4 * (2 * n + 1) * (2 * n + 3) / ((n : ℝ) + 1) ^ 2 * ((Nat.centralBinom n : ℝ) ^ 2 * (2 * n + 1)) := by
        field_simp; ring
      rw [key]
      calc _ ≤ 16 * ((Nat.centralBinom n : ℝ) ^ 2 * (2 * n + 1)) := mul_le_mul_of_nonneg_right hA hB
        _ ≤ _ := by linarith
    rw [hc]
    refine le_trans (le_of_eq ?_) (le_trans goal2 (le_of_eq ?_))
    · push_cast; ring
    · ring

/-- the middle binomial probability -/
def A (m : ℕ) : ℝ := (m.choose (m / 2) : ℝ) / 2 ^ m

lemma A_nonneg (m : ℕ) : 0 ≤ A m := by unfold A; positivity

lemma A_sq (m : ℕ) : A m ^ 2 * ((m : ℝ) + 1) ≤ 1 := by
  obtain ⟨n, hn | hn⟩ := Nat.even_or_odd' m
  · subst hn
    have hh : (2 * n) / 2 = n := by omega
    have := cb_sq n
    unfold A
    rw [hh, ← Nat.centralBinom_eq_two_mul_choose]
    have h4 : (2 : ℝ) ^ (2 * n) = 4 ^ n := by rw [pow_mul]; norm_num
    have h16 : (16 : ℝ) ^ n = (4 ^ n) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [h4, div_pow, div_mul_eq_mul_div, div_le_one (by positivity)]
    push_cast
    linarith [this, h16]
  · subst hn
    have hh : (2 * n + 1) / 2 = n := by omega
    have hcb : (Nat.centralBinom (n + 1) : ℝ) = 2 * ((2 * n + 1).choose n : ℝ) := by
      have h1 : (2 * (n + 1)).choose (n + 1) = (2 * n + 1).choose n + (2 * n + 1).choose (n + 1) := by
        rw [show 2 * (n + 1) = (2 * n + 1) + 1 by ring, Nat.choose_succ_succ]
      have h2 : (2 * n + 1).choose (n + 1) = (2 * n + 1).choose n := Nat.choose_symm_half n
      rw [Nat.centralBinom_eq_two_mul_choose]
      exact_mod_cast (by omega : (2 * (n + 1)).choose (n + 1) = 2 * (2 * n + 1).choose n)
    have := cb_sq (n + 1)
    unfold A
    rw [hh]
    have h4 : (2 : ℝ) ^ (2 * n + 1) = 2 * 4 ^ n := by rw [pow_succ, pow_mul]; norm_num; ring
    have h16 : (16 : ℝ) ^ n = (4 ^ n) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hc : ((2 * n + 1).choose n : ℝ) = (Nat.centralBinom (n + 1) : ℝ) / 2 := by rw [hcb]; ring
    rw [hc, h4]
    have h4pos : (0 : ℝ) < 4 ^ n := by positivity
    rw [div_pow, div_pow, div_mul_eq_mul_div, div_le_one (by positivity)]
    push_cast
    push_cast at this
    have h17 : (16 : ℝ) ^ (n + 1) = 16 * (4 ^ n) ^ 2 := by rw [pow_succ, h16]; ring
    rw [h17] at this
    nlinarith [this, h16]

lemma bn_le (m : ℕ) (j : ℤ) : 0 ≤ bn m j ∧ bn m j ≤ (m.choose (m / 2) : ℝ) := by
  unfold bn
  split_ifs with h
  · exact ⟨by positivity, by exact_mod_cast Nat.choose_le_middle _ _⟩
  · exact ⟨le_refl _, by positivity⟩

lemma q_nonneg (m : ℕ) (k : ℤ) : 0 ≤ q m k := by
  unfold q; split_ifs
  · exact div_nonneg (bn_le _ _).1 (by positivity)
  · exact le_refl _

lemma q_le_A (m : ℕ) (k : ℤ) : q m k ≤ A m := by
  unfold q; split_ifs
  · exact div_le_div_of_nonneg_right (bn_le _ _).2 (by positivity)
  · exact A_nonneg m

lemma A_le (m : ℕ) : A m ≤ ((m : ℝ) + 1) ^ (-(1 / 2 : ℝ)) := by
  have h := A_sq m
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have h1 : A m ≤ Real.sqrt (1 / ((m : ℝ) + 1)) := by
    apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀ hm]; exact h
  rw [Real.sqrt_eq_rpow, one_div, Real.inv_rpow hm.le, ← Real.rpow_neg hm.le] at h1
  exact h1

lemma p_nonneg (m : ℕ) (n : Fin 3 → ℤ) : 0 ≤ p m n :=
  Finset.prod_nonneg (fun i _ => q_nonneg m (n i))

lemma p_le (m : ℕ) (n : Fin 3 → ℤ) : p m n ≤ (((m : ℝ) + 1) ^ (-(1 / 2 : ℝ))) ^ 3 := by
  unfold p
  calc ∏ i, q m (n i) ≤ ∏ _i : Fin 3, ((m : ℝ) + 1) ^ (-(1 / 2 : ℝ)) :=
        Finset.prod_le_prod₀ (fun i _ => q_nonneg m _) (fun i _ => (q_le_A m _).trans (A_le m))
    _ = _ := by simp

lemma summable_bound : Summable (fun m : ℕ => (((m : ℝ) + 1) ^ (-(1 / 2 : ℝ))) ^ 3) := by
  have h := (Real.summable_nat_rpow_inv (p := 3 / 2)).mpr (by norm_num)
  have h2 := (summable_nat_add_iff 1).mpr h
  refine h2.congr (fun m => ?_)
  have hm : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
  push_cast
  rw [← Real.rpow_natCast, ← Real.rpow_mul hm, ← Real.rpow_neg hm]
  norm_num

/-- (b): the series is summable at every site. -/
theorem visit_summable (n : Fin 3 → ℤ) : Summable (fun m => p m n) :=
  Summable.of_nonneg_of_le (fun m => p_nonneg m n) (fun m => p_le m n) summable_bound

/-- The visit count of three independent simple walks started at `0`. -/
def G (n : Fin 3 → ℤ) : ℝ := ∑' m, p m n

lemma G_nonneg (n : Fin 3 → ℤ) : 0 ≤ G n := tsum_nonneg (fun m => p_nonneg m n)

/-- (c): the one-step identity, telescoped. -/
theorem visit_count_balance (n : Fin 3 → ℤ) :
    G n - (1 / 8) * ∑ σ : Fin 3 → Bool, G (n + sgn σ) = if n = 0 then 1 else 0 := by
  have hs : ∀ n, Summable (fun m => p m n) := visit_summable
  have h1 : (1 / 8 : ℝ) * ∑ σ : Fin 3 → Bool, G (n + sgn σ) = ∑' m, p (m + 1) n := by
    unfold G
    rw [← Summable.tsum_finsetSum (fun σ _ => hs _)]
    rw [← Summable.tsum_mul_left _ (summable_sum (fun σ _ => hs _))]
    exact tsum_congr (fun m => by rw [p_succ])
  rw [h1]
  unfold G
  rw [(hs n).tsum_eq_zero_add, p_zero]
  ring

lemma q_even_zero (n : ℕ) : q (2 * n) 0 = (Nat.centralBinom n : ℝ) / 4 ^ n := by
  have h : 2 ∣ (((2 * n : ℕ) : ℤ) + 0) := ⟨n, by push_cast; ring⟩
  have hj : ((((2 * n : ℕ) : ℤ) + 0) / 2) = (n : ℤ) := by omega
  unfold q
  rw [if_pos h, hj]
  have h4 : (2 : ℝ) ^ (2 * n) = 4 ^ n := by rw [pow_mul]; norm_num
  simp [bn, Nat.centralBinom_eq_two_mul_choose, h4]

lemma q_odd_zero (n : ℕ) : q (2 * n + 1) 0 = 0 := by
  have h : ¬ 2 ∣ (((2 * n + 1 : ℕ) : ℤ) + 0) := by omega
  unfold q; rw [if_neg h]

/-- (d): the value at the origin as a sum of cubes of central binomial probabilities. -/
theorem visit_count_at_origin :
    G 0 = ∑' n : ℕ, ((Nat.centralBinom n : ℝ) / 4 ^ n) ^ 3 := by
  have hs := visit_summable 0
  have he : Summable (fun k => p (2 * k) 0) :=
    hs.comp_injective (fun a b h => by omega)
  have ho : Summable (fun k => p (2 * k + 1) 0) :=
    hs.comp_injective (fun a b h => by omega)
  unfold G
  rw [← tsum_even_add_odd (f := fun m => p m 0) he ho]
  have e1 : ∀ k, p (2 * k) 0 = ((Nat.centralBinom k : ℝ) / 4 ^ k) ^ 3 := by
    intro k; unfold p
    rw [Fin.prod_univ_three]; simp only [Pi.zero_apply, q_even_zero]; ring
  have e2 : ∀ k, p (2 * k + 1) 0 = 0 := by
    intro k; unfold p
    rw [Fin.prod_univ_three]; simp only [Pi.zero_apply, q_odd_zero]; ring
  rw [tsum_congr e1, tsum_congr e2, tsum_zero, add_zero]

/-- The collected statement. -/
theorem steady_counts_on_the_net :
    -- (a) space reduction
    (∀ w : W, (∀ p : Fin 4 × Bool, X (w + stepW p) = X w + stv p) ∧
        (∀ p : Fin 4 × Bool, Tm (w + stepW p) = Tm w + (if p.2 then 1 else -1))) ∧
    Function.Bijective phi ∧ (∀ p, sgn (phi p) = stv p) ∧
    (∀ f S : (Fin 3 → ℤ) → ℝ,
      (∀ w : W, f (X w) = (1 / 8) * ∑ p : Fin 4 × Bool, f (X (w + stepW p)) + S (X w)) ↔
      (∀ n, SameParity n → f n = (1 / 8) * ∑ σ : Fin 3 → Bool, f (n + sgn σ) + S n)) ∧
    -- (b)
    (∀ n, Summable (fun m => p m n)) ∧
    -- (c)
    (∀ n, G n - (1 / 8) * ∑ σ : Fin 3 → Bool, G (n + sgn σ) = if n = 0 then 1 else 0) ∧
    -- (d)
    G 0 = ∑' n : ℕ, ((Nat.centralBinom n : ℝ) / 4 ^ n) ^ 3 :=
  ⟨fun w => ⟨X_step w, Tm_step w⟩, phi_bij, sgn_phi, rest_reduction, visit_summable,
    visit_count_balance, visit_count_at_origin⟩

end

end Physics.Gravity.SteadyCountsOnTheNet

#print axioms Physics.Gravity.SteadyCountsOnTheNet.steady_counts_on_the_net
