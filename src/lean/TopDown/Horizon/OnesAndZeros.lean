import TopDown.Horizon.WallTape
import TopDown.Horizon.MarkFromReading

/-!
# What crosses a link is ones and zeros; an amount is the share of ones (WAL-122) (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** WAL-134
**Shows:**
- `zeros_add_ones`, `shares_add_to_one`: over any stretch the zeros and the ones add to the ticks; the share of zeros and the share of ones add to one. True of every stream: each tick is one or the other.
- `carry_keeps_count`, `carry_is_floor`: for `0 ≤ a t ≤ 1` and `0 ≤ c₀ < 1`, the counter is always `c₀ + total − ones`, at least nothing and below one; so `ones = ⌊c₀ + total⌋` at every tick.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

noncomputable section

namespace TopDown.Horizon.OnesAndZeros

open Finset

/-! ## 1. A stream of zeros and ones -/

/-- How many ones crossed in ticks `0, …, t − 1`. -/
def ones (s : ℕ → Bool) (t : ℕ) : ℕ := ((range t).filter (fun i => s i = true)).card

/-- How many zeros crossed in ticks `0, …, t − 1`. -/
def zeros (s : ℕ → Bool) (t : ℕ) : ℕ := ((range t).filter (fun i => s i = false)).card

theorem ones_succ (s : ℕ → Bool) (t : ℕ) :
    ones s (t + 1) = ones s t + if s t = true then 1 else 0 := by
  unfold ones
  rw [range_add_one, filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem]; simp
  · rfl

theorem zeros_succ (s : ℕ → Bool) (t : ℕ) :
    zeros s (t + 1) = zeros s t + if s t = false then 1 else 0 := by
  unfold zeros
  rw [range_add_one, filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem]; simp
  · rfl

/-- Each tick is a zero or a one: zeros and ones add to the ticks. -/
theorem zeros_add_ones (s : ℕ → Bool) (t : ℕ) : zeros s t + ones s t = t := by
  induction t with
  | zero => simp [zeros, ones]
  | succ t ih =>
    rw [zeros_succ, ones_succ]
    cases s t <;> (simp; try omega)

/-- **The two shares add to one**: the share of zeros (`α`) and of ones (`ω`) over any stretch. -/
theorem shares_add_to_one (s : ℕ → Bool) (t : ℕ) (ht : t ≠ 0) :
    (zeros s t : ℝ) / t + (ones s t : ℝ) / t = 1 := by
  have h : (zeros s t : ℝ) + ones s t = t := by exact_mod_cast zeros_add_ones s t
  have ht' : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht
  rw [← add_div, h, div_self ht']

/-- The ones fix the stream. -/
theorem stream_of_ones (s s' : ℕ → Bool) (h : ∀ t, ones s t = ones s' t) : s = s' := by
  funext t
  have h1 := ones_succ s t
  have h2 := ones_succ s' t
  rw [h (t + 1), h t] at h1
  cases hs : s t <;> cases hs' : s' t <;> simp_all

/-! ## 2. The carry rule -/

/-- The running sum of an amount sent each tick. -/
def total (a : ℕ → ℝ) (t : ℕ) : ℝ := ∑ i ∈ range t, a i

theorem total_succ (a : ℕ → ℝ) (t : ℕ) : total a (t + 1) = total a t + a t := by
  simp [total, sum_range_succ]

/-- The counter of the carry rule, started at `c₀`. -/
def counter (a : ℕ → ℝ) (c₀ : ℝ) : ℕ → ℝ
  | 0 => c₀
  | t + 1 => if 1 ≤ counter a c₀ t + a t then counter a c₀ t + a t - 1 else counter a c₀ t + a t

/-- The carry rule: send a one when the counter has reached one. -/
def carry (a : ℕ → ℝ) (c₀ : ℝ) (t : ℕ) : Bool := decide (1 ≤ counter a c₀ t + a t)

/-- **The carry rule keeps count**: the counter is what is owed, and it stays in `[0, 1)`. -/
theorem carry_keeps_count (a : ℕ → ℝ) (c₀ : ℝ) (ha0 : ∀ t, 0 ≤ a t) (ha1 : ∀ t, a t ≤ 1)
    (hc0 : 0 ≤ c₀) (hc1 : c₀ < 1) (t : ℕ) :
    counter a c₀ t = c₀ + total a t - ones (carry a c₀) t ∧
      0 ≤ counter a c₀ t ∧ counter a c₀ t < 1 := by
  induction t with
  | zero => simp [counter, total, ones, hc0, hc1]
  | succ t ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have hs := ones_succ (carry a c₀) t
    rw [total_succ]
    simp only [counter]
    have ha0t := ha0 t
    have ha1t := ha1 t
    by_cases hc : 1 ≤ counter a c₀ t + a t
    · have hct : carry a c₀ t = true := by simp [carry, hc]
      rw [hct] at hs
      simp only [ite_true] at hs
      simp only [hc, ↓reduceIte]; rw [hs]
      push_cast
      refine ⟨by linarith, by linarith, by linarith⟩
    · have hct : carry a c₀ t = false := by simp [carry, hc]
      rw [hct] at hs
      simp only [Bool.false_eq_true, ite_false, add_zero] at hs
      simp only [hc, ↓reduceIte]; rw [hs]
      refine ⟨by linarith, by linarith, by linarith⟩

/-- **The carry rule sends the whole part**: `ones = ⌊c₀ + total⌋` at every tick. -/
theorem carry_is_floor (a : ℕ → ℝ) (c₀ : ℝ) (ha0 : ∀ t, 0 ≤ a t) (ha1 : ∀ t, a t ≤ 1)
    (hc0 : 0 ≤ c₀) (hc1 : c₀ < 1) (t : ℕ) :
    ((ones (carry a c₀) t : ℕ) : ℤ) = ⌊c₀ + total a t⌋ := by
  obtain ⟨h1, h2, h3⟩ := carry_keeps_count a c₀ ha0 ha1 hc0 hc1 t
  symm
  rw [Int.floor_eq_iff]
  push_cast
  constructor <;> linarith

/-- **Within one**: started at nothing, the ones never run ahead of the amount and never owe a
whole one. -/
theorem carry_within_one (a : ℕ → ℝ) (ha0 : ∀ t, 0 ≤ a t) (ha1 : ∀ t, a t ≤ 1) (t : ℕ) :
    0 ≤ total a t - ones (carry a 0) t ∧ total a t - ones (carry a 0) t < 1 := by
  obtain ⟨h1, h2, h3⟩ := carry_keeps_count a 0 ha0 ha1 le_rfl one_pos t
  constructor <;> linarith

/-- **Within a half**: started at a half, the carry rule rounds. -/
theorem rounding_within_half (a : ℕ → ℝ) (ha0 : ∀ t, 0 ≤ a t) (ha1 : ∀ t, a t ≤ 1) (t : ℕ) :
    |total a t - ones (carry a (1 / 2)) t| ≤ 1 / 2 := by
  obtain ⟨h1, h2, h3⟩ := carry_keeps_count a (1 / 2) ha0 ha1 (by norm_num) (by norm_num) t
  rw [abs_le]
  constructor <;> linarith

/-! ## 3. Sharpness and uniqueness -/

/-- **No stream does better than a half everywhere**: for the amount `1/2` a tick, after one tick
every stream is off by at least `1/2`. -/
theorem no_stream_within_half (s : ℕ → Bool) :
    (1 / 2 : ℝ) ≤ |total (fun _ => 1 / 2) 1 - ones s 1| := by
  have h := ones_succ s 0
  have h0 : ones s 0 = 0 := by simp [ones]
  rw [h0] at h
  simp only [total, range_one, sum_singleton]
  cases hs : s 0 <;> (simp_all; try norm_num [abs_of_neg, abs_of_pos])

/-- **The bound "below one" cannot be lowered** for streams that never run ahead. -/
theorem owed_bound_sharp (b : ℝ) (hb0 : 0 ≤ b) (hb1 : b < 1) :
    (∀ t, 0 ≤ (fun _ => b : ℕ → ℝ) t ∧ (fun _ => b : ℕ → ℝ) t ≤ 1) ∧
    ∀ s : ℕ → Bool, (∀ t, (ones s t : ℝ) ≤ total (fun _ => b) t) →
      total (fun _ => b) 1 - ones s 1 = b := by
  refine ⟨fun _ => ⟨hb0, hb1.le⟩, fun s hs => ?_⟩
  have h1 := hs 1
  have h := ones_succ s 0
  have h0 : ones s 0 = 0 := by simp [ones]
  rw [h0] at h
  simp only [total, range_one, sum_singleton] at h1 ⊢
  cases hs0 : s 0
  · simp_all
  · simp_all; linarith

/-- **Only the carry rule, once the two requirements are worded so**: the ones are the whole part
of the total at every tick. A stream is fixed by its counts, so this is one line; the work is
existence (`carry_is_floor`). The start at nothing and the whole part (not rounding) are in the
wording: chosen, not forced. -/
theorem only_stream (a : ℕ → ℝ) (ha0 : ∀ t, 0 ≤ a t) (ha1 : ∀ t, a t ≤ 1) (s : ℕ → Bool)
    (hs : ∀ t, (ones s t : ℝ) ≤ total a t ∧ total a t < ones s t + 1) : s = carry a 0 := by
  apply stream_of_ones
  intro t
  have h1 := carry_is_floor a 0 ha0 ha1 le_rfl one_pos t
  have h2 : ((ones s t : ℕ) : ℤ) = ⌊(0 : ℝ) + total a t⌋ := by
    symm; rw [Int.floor_eq_iff]; push_cast
    obtain ⟨h3, h4⟩ := hs t
    constructor <;> linarith
  exact_mod_cast h2.trans h1.symm

/-! ## 4. The long-run share -/

/-- **The share of ones tends to the mean amount**, with an error in count below one. Standard:
any stream whose error grows slower than the ticks has the same limit, a chance race included. -/
theorem share_tends (a : ℕ → ℝ) (ha0 : ∀ t, 0 ≤ a t) (ha1 : ∀ t, a t ≤ 1) (ā : ℝ)
    (h : Filter.Tendsto (fun t : ℕ => total a t / t) Filter.atTop (nhds ā)) :
    Filter.Tendsto (fun t : ℕ => (ones (carry a 0) t : ℝ) / t) Filter.atTop (nhds ā) := by
  have hgap : Filter.Tendsto (fun t : ℕ => (total a t - ones (carry a 0) t) / t)
      Filter.atTop (nhds 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_atTop_nhds_zero_nat
    · intro t
      exact div_nonneg (carry_within_one a ha0 ha1 t).1 (Nat.cast_nonneg t)
    · intro t
      exact div_le_div_of_nonneg_right (carry_within_one a ha0 ha1 t).2.le (Nat.cast_nonneg t)
  have := h.sub hgap
  simp only [sub_zero] at this
  refine this.congr (fun t => ?_)
  rw [sub_div]; ring

/-! ## 5. The body: one mark a bounce -/

theorem total_const (c : ℝ) (t : ℕ) : total (fun _ => c) t = t * c := by
  simp [total]

/-- **The body's ones**: for the amount `1/n` a tick, after `t` ticks the ones are `t / n`. -/
theorem body_ones (n : ℕ) (hn : n ≠ 0) (t : ℕ) : ones (carry (fun _ => 1 / (n : ℝ)) 0) t = t / n := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have ha0 : ∀ t : ℕ, 0 ≤ (fun _ => 1 / (n : ℝ)) t := fun _ => by positivity
  have ha1 : ∀ t : ℕ, (fun _ => 1 / (n : ℝ)) t ≤ 1 := fun _ => by
    show 1 / (n : ℝ) ≤ 1
    rw [div_le_one hn']; exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have h1 := carry_is_floor _ 0 ha0 ha1 le_rfl one_pos t
  have h2 : ⌊(0 : ℝ) + total (fun _ => 1 / (n : ℝ)) t⌋ = ((t / n : ℕ) : ℤ) := by
    rw [Int.floor_eq_iff, total_const]
    have hle : (t / n) * n ≤ t := Nat.div_mul_le_self t n
    have hlt : t < (t / n + 1) * n := by
      have := Nat.lt_div_mul_add (a := t) (Nat.pos_of_ne_zero hn)
      linarith
    have hle' : ((t / n : ℕ) : ℝ) * n ≤ t := by exact_mod_cast hle
    have hlt' : (t : ℝ) < ((t / n : ℕ) + 1 : ℝ) * n := by exact_mod_cast hlt
    push_cast
    constructor
    · rw [zero_add, ← div_eq_mul_one_div, le_div_iff₀ hn']; exact hle'
    · rw [zero_add, ← div_eq_mul_one_div, div_lt_iff₀ hn']; exact hlt'
  exact_mod_cast h1.trans h2

/-- **The body's stream is `0, …, 0, 1`**: a one exactly at the ticks that end a bounce. -/
theorem body_stream (n : ℕ) (hn : n ≠ 0) (t : ℕ) :
    carry (fun _ => 1 / (n : ℝ)) 0 t = true ↔ n ∣ t + 1 := by
  have h := ones_succ (carry (fun _ => 1 / (n : ℝ)) 0) t
  rw [body_ones n hn, body_ones n hn, Nat.succ_div] at h
  generalize carry (fun _ => 1 / (n : ℝ)) 0 t = b at h ⊢
  by_cases hd : n ∣ t + 1 <;> cases b <;> simp_all

/-- **One mark a bounce**: after `k` bounces of `n` ticks, exactly `k` ones; share `1/n`. -/
theorem body_share_at_bounces (n : ℕ) (hn : n ≠ 0) (k : ℕ) :
    ones (carry (fun _ => 1 / (n : ℝ)) 0) (k * n) = k ∧
      (ones (carry (fun _ => 1 / (n : ℝ)) 0) (k * n) : ℝ) / (k * n : ℕ) = 1 / n ∨ k = 0 := by
  have h1 : ones (carry (fun _ => 1 / (n : ℝ)) 0) (k * n) = k := by
    rw [body_ones n hn, Nat.mul_div_cancel k (Nat.pos_of_ne_zero hn)]
  by_cases hk : k = 0
  · exact Or.inr hk
  · left
    refine ⟨h1, ?_⟩
    rw [h1]; push_cast
    have : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
    have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    field_simp

/-- A formula written to match: `k` whole bounces written in by hand as the whole part, plus
`sin²(jθ)` of the bounce under way, `t = k n + j`, `θ = π/(2n)`. It uses no step of the bounce. -/
def turnedTotal (n : ℕ) (t : ℕ) : ℝ :=
  (t / n : ℕ) + Real.sin ((t % n : ℕ) * (Real.pi / (2 * n))) ^ 2

/-- Its increment a tick. -/
def turnedStep (n : ℕ) (t : ℕ) : ℝ := turnedTotal n (t + 1) - turnedTotal n t

theorem sin_step_facts (n j : ℕ) (hn : n ≠ 0) (hj : j < n) :
    0 ≤ Real.sin (j * (Real.pi / (2 * n))) ∧ Real.sin (j * (Real.pi / (2 * n))) < 1 ∧
      0 ≤ (j : ℝ) * (Real.pi / (2 * n)) ∧ (j : ℝ) * (Real.pi / (2 * n)) < Real.pi / 2 := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hjn : (j : ℝ) < n := by exact_mod_cast hj
  have hx0 : 0 ≤ (j : ℝ) * (Real.pi / (2 * n)) := by positivity
  have hx1 : (j : ℝ) * (Real.pi / (2 * n)) < Real.pi / 2 := by
    have : (j : ℝ) * (Real.pi / (2 * n)) = (j / n) * (Real.pi / 2) := by field_simp
    rw [this]
    have : (j : ℝ) / n < 1 := by rw [div_lt_one hn']; exact hjn
    nlinarith [Real.pi_pos]
  refine ⟨?_, ?_, hx0, hx1⟩
  · exact Real.sin_nonneg_of_nonneg_of_le_pi hx0 (by linarith [Real.pi_pos])
  · have := Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) le_rfl hx1
    rwa [Real.sin_pi_div_two] at this

/-- **The increments lie in `[0, 1]`**, so the carry rule applies to the turned total. -/
theorem turned_total_increments (n : ℕ) (hn : n ≠ 0) (t : ℕ) :
    0 ≤ turnedStep n t ∧ turnedStep n t ≤ 1 := by
  have hnpos := Nat.pos_of_ne_zero hn
  have hj : t % n < n := Nat.mod_lt t hnpos
  obtain ⟨s0, s1, -, -⟩ := sin_step_facts n (t % n) hn hj
  have hdm := Nat.div_add_mod t n
  have hdm' := Nat.div_add_mod (t + 1) n
  have hsd := Nat.succ_div (a := t) (b := n)
  unfold turnedStep turnedTotal
  by_cases hd : n ∣ t + 1
  · simp only [hd, ↓reduceIte] at hsd
    have hm : (t + 1) % n = 0 := Nat.mod_eq_zero_of_dvd hd
    rw [hm, hsd]
    push_cast
    simp only [zero_mul, Real.sin_zero]
    constructor <;> nlinarith
  · simp only [hd, ↓reduceIte, add_zero] at hsd
    have hm : (t + 1) % n = t % n + 1 := by
      rw [hsd] at hdm'
      omega
    rw [hm, hsd]
    have hj1 : t % n + 1 < n := by
      have := Nat.mod_lt (t + 1) hnpos
      omega
    obtain ⟨s0', s1', hx0', hx1'⟩ := sin_step_facts n (t % n + 1) hn hj1
    obtain ⟨-, -, hx0, hx1⟩ := sin_step_facts n (t % n) hn hj
    have hmono : Real.sin ((t % n : ℕ) * (Real.pi / (2 * n))) ≤
        Real.sin (((t % n + 1 : ℕ) : ℝ) * (Real.pi / (2 * n))) := by
      apply Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hx1'.le
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast Nat.le_succ _
    constructor
    · nlinarith
    · nlinarith

theorem turned_total_zero (n : ℕ) : turnedTotal n 0 = 0 := by simp [turnedTotal]

theorem total_turnedStep (n : ℕ) (t : ℕ) : total (turnedStep n) t = turnedTotal n t := by
  unfold total turnedStep
  rw [sum_range_sub (turnedTotal n), turned_total_zero, sub_zero]

/-- **About the formula `turnedTotal`**: the bounce count is written in as the whole part and a
fraction below one is added, so the floor is `t / n` and the ones are `t / n`. Any fraction below
one that grows inside a bounce gives the same stream. Nothing of the bounce's turning is used. -/
theorem turned_total_marks (n : ℕ) (hn : n ≠ 0) (t : ℕ) :
    ones (carry (turnedStep n) 0) t = t / n := by
  have ha0 : ∀ t, 0 ≤ turnedStep n t := fun t => (turned_total_increments n hn t).1
  have ha1 : ∀ t, turnedStep n t ≤ 1 := fun t => (turned_total_increments n hn t).2
  have h1 := carry_is_floor _ 0 ha0 ha1 le_rfl one_pos t
  rw [zero_add, total_turnedStep] at h1
  have hj : t % n < n := Nat.mod_lt t (Nat.pos_of_ne_zero hn)
  obtain ⟨s0, s1, -, -⟩ := sin_step_facts n (t % n) hn hj
  have h2 : ⌊turnedTotal n t⌋ = ((t / n : ℕ) : ℤ) := by
    rw [Int.floor_eq_iff, Int.cast_natCast]; unfold turnedTotal
    constructor <;> nlinarith
  exact_mod_cast h1.trans h2

/-- **The two streams agree**: the amount `1/n` and the written-to-match formula `turnedTotal`
give the same stream, because both have the bounce count as whole part. -/
theorem turned_same_as_body (n : ℕ) (hn : n ≠ 0) :
    carry (turnedStep n) 0 = carry (fun _ => 1 / (n : ℝ)) 0 :=
  stream_of_ones _ _ (fun t => by rw [turned_total_marks n hn, body_ones n hn])

/-- **At the bounce's end the running total is whole**: `k + sin²(nθ) = k + 1`. -/
theorem bounce_end_agrees (n k : ℕ) (hn : n ≠ 0) :
    (k : ℝ) + Real.sin (n * (Real.pi / (2 * n))) ^ 2 = (k + 1 : ℕ) := by
  rw [MarkFromReading.whole_bounce_is_one n hn]; push_cast; ring

/-! ## 6. The wall stores a sequence of ones and zeros -/

variable {S : Type*}

/-- An inside that steps by `f`, sends `a` of its state each tick, keeps the counter inside, and
writes its carry bit on the wall. -/
def carryStep (f : S → S) (a : S → ℝ) (x : S × ℝ) : (S × ℝ) × Bool :=
  ((f x.1, if 1 ≤ x.2 + a x.1 then x.2 + a x.1 - 1 else x.2 + a x.1),
    decide (1 ≤ x.2 + a x.1))

theorem carryStep_inner_iter (f : S → S) (a : S → ℝ) (s : S) (c₀ : ℝ) (i : ℕ) :
    (WallTape.inner (carryStep f a))^[i] (s, c₀) =
      (f^[i] s, counter (fun j => a (f^[j] s)) c₀ i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [WallTape.inner, carryStep, counter, Function.iterate_succ_apply']

theorem carryStep_discard (f : S → S) (a : S → ℝ) (s : S) (c₀ : ℝ) (i : ℕ) :
    WallTape.discard (carryStep f a) ((WallTape.inner (carryStep f a))^[i] (s, c₀)) =
      carry (fun j => a (f^[j] s)) c₀ i := by
  rw [carryStep_inner_iter]; rfl

theorem tape_count (f : S → S) (a : S → ℝ) (s : S) (c₀ : ℝ) (n : ℕ) :
    (WallTape.written (carryStep f a) (s, c₀) n).count true =
      ones (carry (fun j => a (f^[j] s)) c₀) n := by
  induction n with
  | zero => simp [WallTape.written, ones]
  | succ n ih =>
    rw [WallTape.written, List.count_cons, ih, ones_succ, carryStep_discard]
    cases carry (fun j => a (f^[j] s)) c₀ n <;> simp

/-- **The tape's ones**: with the entries chosen to be ones and zeros by `carryStep`, the tape's
ones are the whole part of the amount sent (with the start of the counter). -/
theorem tape_of_marks (f : S → S) (a : S → ℝ) (ha0 : ∀ x, 0 ≤ a x) (ha1 : ∀ x, a x ≤ 1)
    (s : S) (c₀ : ℝ) (hc0 : 0 ≤ c₀) (hc1 : c₀ < 1) (n : ℕ) :
    (((WallTape.written (carryStep f a) (s, c₀) n).count true : ℕ) : ℤ) =
      ⌊c₀ + ∑ i ∈ range n, a (f^[i] s)⌋ := by
  rw [tape_count]
  exact carry_is_floor _ c₀ (fun _ => ha0 _) (fun _ => ha1 _) hc0 hc1 n

/-- **Tape and counter give the running sum exactly**: the sum of the amounts (not each tick's
amount) is the tape's ones plus the counter, less `c₀`, with the counter in `[0, 1)`. Whole at the
wall and a remainder inside is put in by the definition of `carryStep`; the amount is sent but
never taken out of the inside state. Bookkeeping that holds together, not a derivation. -/
theorem amount_from_tape_and_counter (f : S → S) (a : S → ℝ) (ha0 : ∀ x, 0 ≤ a x)
    (ha1 : ∀ x, a x ≤ 1) (s : S) (c₀ : ℝ) (hc0 : 0 ≤ c₀) (hc1 : c₀ < 1) (n : ℕ) :
    ∑ i ∈ range n, a (f^[i] s) =
      ((WallTape.written (carryStep f a) (s, c₀) n).count true : ℝ) +
        ((WallTape.inner (carryStep f a))^[n] (s, c₀)).2 - c₀ ∧
    0 ≤ ((WallTape.inner (carryStep f a))^[n] (s, c₀)).2 ∧
      ((WallTape.inner (carryStep f a))^[n] (s, c₀)).2 < 1 := by
  rw [tape_count, carryStep_inner_iter]
  obtain ⟨h1, h2, h3⟩ := carry_keeps_count (fun j => a (f^[j] s)) c₀
    (fun _ => ha0 _) (fun _ => ha1 _) hc0 hc1 n
  refine ⟨?_, h2, h3⟩
  simp only at h1 ⊢
  rw [h1]; unfold total; ring

/-! ## 7. Amount or square -/

/-- **A square fits as a share**: one part of amounts whose squares add to one has its square in
`[0, 1]`. -/
theorem square_is_a_share {ι : Type*} (v : ι → ℝ) (T : Finset ι) (i : ι) (hi : i ∈ T)
    (h : ∑ j ∈ T, v j ^ 2 = 1) : 0 ≤ v i ^ 2 ∧ v i ^ 2 ≤ 1 := by
  refine ⟨sq_nonneg _, ?_⟩
  rw [← h]
  exact single_le_sum (fun j _ => sq_nonneg (v j)) hi

/-- **An amount below nothing is no share**: if the running total falls without bound, no stream
of ones stays within one of it. -/
theorem amount_not_a_share (a : ℕ → ℝ) (h : ∀ M : ℝ, ∃ t, total a t < M) (s : ℕ → Bool) :
    ∃ t, ¬ (|total a t - ones s t| < 1) := by
  obtain ⟨t, ht⟩ := h (-1)
  refine ⟨t, fun habs => ?_⟩
  rw [abs_lt] at habs
  have : (0 : ℝ) ≤ ones s t := Nat.cast_nonneg _
  linarith [habs.1]

end TopDown.Horizon.OnesAndZeros
