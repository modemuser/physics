import Mathlib

/-!
# No growth, no reals (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOT-116, BOT-117
**Shows:**
- `run_repeats` (T1): the run `s, f s, f (f s), ...` repeats from a lead-in `m` with a period `p`, `1 ≤ p` and `m + p ≤ card S` (pigeonhole).
- `run_repeats_of_finite`: on ANY type, a run that visits finitely many states repeats.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Floor.NoGrowthNoReals

open Filter Topology

/-! ## Streams, counts, repeating -/

/-- The count of ones in the first `n` ticks of a stream. -/
def ones (b : ℕ → Bool) (n : ℕ) : ℕ := ∑ i ∈ Finset.range n, if b i then 1 else 0

/-- A stream repeats from tick `m` with period `p`: `1 ≤ p` and `b (n + p) = b n` from `m` on. -/
def RepeatsFrom (b : ℕ → Bool) (m p : ℕ) : Prop := 0 < p ∧ ∀ n, m ≤ n → b (n + p) = b n

/-- A stream is eventually periodic. -/
def Repeats (b : ℕ → Bool) : Prop := ∃ m p, RepeatsFrom b m p

/-- The ones in one period, from tick `m` to tick `m + p`. -/
def perOnes (b : ℕ → Bool) (m p : ℕ) : ℕ := ones b (m + p) - ones b m

lemma ones_succ (b : ℕ → Bool) (n : ℕ) :
    ones b (n + 1) = ones b n + (if b n then 1 else 0) := Finset.sum_range_succ _ _

lemma ones_add_le (b : ℕ → Bool) (n j : ℕ) :
    ones b n ≤ ones b (n + j) ∧ ones b (n + j) ≤ ones b n + j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← Nat.add_assoc, ones_succ]
    split <;> omega

lemma ones_le (b : ℕ → Bool) (n : ℕ) : ones b n ≤ n := by
  have := (ones_add_le b 0 n).2
  simpa [ones] using this

lemma perOnes_le (b : ℕ → Bool) (m p : ℕ) : perOnes b m p ≤ p := by
  have := (ones_add_le b m p).2
  unfold perOnes; omega

/-- From `m` on, every window of `p` ticks holds the same count of ones as the first. -/
lemma ones_window (b : ℕ → Bool) {m p : ℕ} (h : RepeatsFrom b m p) :
    ∀ n, m ≤ n → ones b (n + p) = ones b n + perOnes b m p := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => have := (ones_add_le b m p).1; unfold perOnes; omega
  | succ n hmn ih =>
    have e : n + 1 + p = (n + p) + 1 := by omega
    rw [e, ones_succ, ones_succ, h.2 n hmn, ih]
    omega

/-! ## T1, T2: a finite box repeats -/

/-- One repeat makes the run repeat from there on, on any type. -/
theorem run_repeats_of_eq {α : Type*} (f : α → α) (s : α) {i p : ℕ}
    (h : f^[i + p] s = f^[i] s) : ∀ n, i ≤ n → f^[n + p] s = f^[n] s := by
  intro n hn
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  calc f^[i + d + p] s = f^[d] (f^[i + p] s) := by
          rw [← Function.iterate_add_apply, show d + (i + p) = i + d + p by omega]
    _ = f^[d] (f^[i] s) := by rw [h]
    _ = f^[i + d] s := by rw [← Function.iterate_add_apply, Nat.add_comm d i]

/-- **T1.** On a finite type, any run repeats: a lead-in `m` and a period `p ≥ 1` with
`m + p ≤ card S`. -/
theorem run_repeats {S : Type*} [Fintype S] (f : S → S) (s : S) :
    ∃ m p, 0 < p ∧ m + p ≤ Fintype.card S ∧ ∀ n, m ≤ n → f^[n + p] s = f^[n] s := by
  have hlt : Fintype.card S < Fintype.card (Fin (Fintype.card S + 1)) := by simp
  obtain ⟨x, y, hxy, he⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (Fintype.card S + 1) => f^[i.val] s) hlt
  have hx := x.isLt
  have hy := y.isLt
  have hne : x.val ≠ y.val := fun h => hxy (Fin.ext h)
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · refine ⟨x.val, y.val - x.val, by omega, by omega, run_repeats_of_eq f s ?_⟩
    rw [show x.val + (y.val - x.val) = y.val by omega]; exact he.symm
  · refine ⟨y.val, x.val - y.val, by omega, by omega, run_repeats_of_eq f s ?_⟩
    rw [show y.val + (x.val - y.val) = x.val by omega]; exact he

/-- On ANY type: a run that visits finitely many states repeats. -/
theorem run_repeats_of_finite {α : Type*} (f : α → α) (s : α)
    (h : (Set.range fun n => f^[n] s).Finite) :
    ∃ m p, 0 < p ∧ ∀ n, m ≤ n → f^[n + p] s = f^[n] s := by
  have : Finite (Set.range fun n => f^[n] s) := h.to_subtype
  obtain ⟨i, j, hij, he⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun n : ℕ => (⟨f^[n] s, n, rfl⟩ : Set.range fun n => f^[n] s))
  have he' : f^[i] s = f^[j] s := congrArg Subtype.val he
  rcases Nat.lt_or_gt_of_ne hij with hl | hl
  · refine ⟨i, j - i, by omega, run_repeats_of_eq f s ?_⟩
    rw [show i + (j - i) = j by omega]; exact he'.symm
  · refine ⟨j, i - j, by omega, run_repeats_of_eq f s ?_⟩
    rw [show j + (i - j) = i by omega]; exact he'

/-- **T2.** The read-out of a finite box repeats, with the run's `m` and `p`. -/
theorem stream_repeats {S : Type*} [Fintype S] (f : S → S) (s : S) (out : S → Bool) :
    ∃ m p, m + p ≤ Fintype.card S ∧ RepeatsFrom (fun n => out (f^[n] s)) m p := by
  obtain ⟨m, p, hp, hmp, h⟩ := run_repeats f s
  exact ⟨m, p, hmp, hp, fun n hn => by simp only [h n hn]⟩

/-! ## T3: the mean of a repeating stream is a fraction -/

/-- **T3, at every tick.** For a stream that repeats from `m` with period `p`, with `k` the ones in
one period: `|p · ones b n − n · k| ≤ p (m + p)` at every tick. -/
theorem ones_close_int (b : ℕ → Bool) {m p : ℕ} (h : RepeatsFrom b m p) (n : ℕ) :
    |(p : ℤ) * ones b n - n * perOnes b m p| ≤ p * (m + p) := by
  have hk := perOnes_le b m p
  have hp0 := h.1
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n < m + p
    · have h1 := ones_le b n
      have a1 : (ones b n : ℤ) ≤ n := by exact_mod_cast h1
      have a2 : (perOnes b m p : ℤ) ≤ p := by exact_mod_cast hk
      have a3 : (n : ℤ) ≤ m + p := by exact_mod_cast hn.le
      have a4 : (0 : ℤ) ≤ ones b n := by positivity
      have a5 : (0 : ℤ) ≤ perOnes b m p := by positivity
      have a6 : (0 : ℤ) ≤ n := by positivity
      have a7 : (0 : ℤ) ≤ p := by positivity
      rw [abs_le]; constructor <;> nlinarith
    · obtain ⟨n', rfl⟩ : ∃ n', n = n' + p := ⟨n - p, by omega⟩
      have hw := ones_window b h n' (by omega)
      have ih' := ih n' (by omega)
      rw [hw]
      have : (p : ℤ) * ((ones b n' + perOnes b m p : ℕ) : ℤ) - ((n' + p : ℕ) : ℤ) * perOnes b m p
          = (p : ℤ) * ones b n' - n' * perOnes b m p := by push_cast; ring
      rw [this]; exact ih'

/-- **T3, at every tick, as a share.** `|ones b n − n · k / p| ≤ m + p`. -/
theorem ones_close (b : ℕ → Bool) {m p : ℕ} (h : RepeatsFrom b m p) (n : ℕ) :
    |(ones b n : ℝ) - n * perOnes b m p / p| ≤ m + p := by
  have hp : (0 : ℝ) < p := by exact_mod_cast h.1
  have hz := ones_close_int b h n
  have hr : |(p : ℝ) * ones b n - n * perOnes b m p| ≤ p * (m + p) := by exact_mod_cast hz
  have e : (ones b n : ℝ) - n * perOnes b m p / p = ((p : ℝ) * ones b n - n * perOnes b m p) / p := by
    field_simp
  rw [e, abs_div, abs_of_pos hp, div_le_iff₀ hp]
  linarith

/-- **T3.** The mean of a stream that repeats from `m` with period `p` exists and is `k / p`, with
`k ≤ p` the ones in one period. -/
theorem mean_tendsto (b : ℕ → Bool) {m p : ℕ} (h : RepeatsFrom b m p) :
    perOnes b m p ≤ p ∧
      Tendsto (fun n => (ones b n : ℝ) / n) atTop (𝓝 ((perOnes b m p : ℝ) / p)) := by
  refine ⟨perOnes_le b m p, ?_⟩
  have hp : (0 : ℝ) < p := by exact_mod_cast h.1
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt ((m + p : ℝ) / ε)
  refine ⟨N + 1, fun n hn => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hNn : (N : ℝ) ≤ n := by exact_mod_cast (show N ≤ n by omega)
  rw [Real.dist_eq]
  have e : (ones b n : ℝ) / n - perOnes b m p / p = ((ones b n : ℝ) - n * perOnes b m p / p) / n := by
    field_simp
  rw [e, abs_div, abs_of_pos hn0, div_lt_iff₀ hn0]
  have hc := ones_close b h n
  have : (m + p : ℝ) < ε * n := by
    rw [div_lt_iff₀ hε] at hN; nlinarith
  linarith

/-- **T3 for a finite box.** The mean of any read-out of a finite box exists and is a fraction
`k / p` with `k ≤ p` and `1 ≤ p ≤ card S`. -/
theorem finite_box_mean {S : Type*} [Fintype S] (f : S → S) (s : S) (out : S → Bool) :
    ∃ k p : ℕ, 0 < p ∧ p ≤ Fintype.card S ∧ k ≤ p ∧
      Tendsto (fun n => (ones (fun n => out (f^[n] s)) n : ℝ) / n) atTop (𝓝 ((k : ℝ) / p)) := by
  obtain ⟨m, p, hmp, h⟩ := stream_repeats f s out
  obtain ⟨hk, ht⟩ := mean_tendsto _ h
  exact ⟨_, p, h.1, by omega, hk, ht⟩

/-! ## T4: a finite box with a periodic feed -/

/-- The run of a box fed `u n` at tick `n`. -/
def fedRun {S I : Type*} (f : S × I → S) (u : ℕ → I) (s : S) : ℕ → S
  | 0 => s
  | n + 1 => f (fedRun f u s n, u n)

/-- The fed box seen as a plain box on states and the feed's place in its period. -/
def fedStep {S I : Type*} (f : S × I → S) (u : ℕ → I) {q : ℕ} (hq : 0 < q) :
    S × Fin q → S × Fin q :=
  fun y => (f (y.1, u y.2.val), ⟨(y.2.val + 1) % q, Nat.mod_lt _ hq⟩)

lemma fedStep_iter {S I : Type*} (f : S × I → S) (u : ℕ → I) {q : ℕ} (hq : 0 < q)
    (hu : Function.Periodic u q) (s : S) (n : ℕ) :
    (fedStep f u hq)^[n] (s, ⟨0, hq⟩) = (fedRun f u s n, ⟨n % q, Nat.mod_lt _ hq⟩) := by
  induction n with
  | zero => simp [fedRun]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [fedStep, fedRun, hu.map_mod_nat, Prod.mk.injEq, true_and]
    exact Fin.ext (Nat.mod_add_mod n q 1)

/-- **T4.** A finite box fed by a feed of period `q` (any feed type `I`): the run and the feed
together repeat from a lead-in `m` with a period `P` that is a multiple of `q`, `m + P ≤ q · card S`. -/
theorem fed_run_repeats {S I : Type*} [Fintype S] (f : S × I → S) (u : ℕ → I) {q : ℕ}
    (hq : 0 < q) (hu : Function.Periodic u q) (s : S) :
    ∃ m P, 0 < P ∧ q ∣ P ∧ m + P ≤ q * Fintype.card S ∧
      ∀ n, m ≤ n → fedRun f u s (n + P) = fedRun f u s n ∧ u (n + P) = u n := by
  obtain ⟨m, P, hP, hmP, h⟩ := run_repeats (fedStep f u hq) (s, ⟨0, hq⟩)
  have hcard : Fintype.card (S × Fin q) = q * Fintype.card S := by
    simp [Fintype.card_prod, Nat.mul_comm]
  have hm := h m le_rfl
  rw [fedStep_iter f u hq hu, fedStep_iter f u hq hu] at hm
  have hmod : (m + P) % q = m % q := by
    have := congrArg (fun y : S × Fin q => y.2.val) hm; simpa using this
  have hdvd : q ∣ P := by
    have h1 : m + P ≡ m + 0 [MOD q] := by simpa [Nat.ModEq] using hmod
    exact (Nat.modEq_zero_iff_dvd).1 (Nat.ModEq.add_left_cancel' m h1)
  refine ⟨m, P, hP, hdvd, by omega, fun n hn => ⟨?_, ?_⟩⟩
  · have := h n hn
    rw [fedStep_iter f u hq hu, fedStep_iter f u hq hu] at this
    exact congrArg Prod.fst this
  · obtain ⟨t, rfl⟩ := hdvd
    have := hu.nat_mul t n
    simpa [Nat.mul_comm] using this

/-- **T4, the mean.** A finite box with a feed of period `q`, read out by any `out : S × I → Bool`:
the mean exists and is a fraction `k / P`, `k ≤ P`, `1 ≤ P ≤ q · card S`, `q ∣ P`. -/
theorem fed_box_mean {S I : Type*} [Fintype S] (f : S × I → S) (u : ℕ → I) {q : ℕ}
    (hq : 0 < q) (hu : Function.Periodic u q) (s : S) (out : S × I → Bool) :
    ∃ k P : ℕ, 0 < P ∧ q ∣ P ∧ P ≤ q * Fintype.card S ∧ k ≤ P ∧
      Tendsto (fun n => (ones (fun n => out (fedRun f u s n, u n)) n : ℝ) / n) atTop
        (𝓝 ((k : ℝ) / P)) := by
  obtain ⟨m, P, hP, hd, hmP, h⟩ := fed_run_repeats f u hq hu s
  have hr : RepeatsFrom (fun n => out (fedRun f u s n, u n)) m P :=
    ⟨hP, fun n hn => by simp only [(h n hn).1, (h n hn).2]⟩
  obtain ⟨hk, ht⟩ := mean_tendsto _ hr
  exact ⟨_, P, hP, hd, by omega, hk, ht⟩

/-! ## T5: no reals without growth -/

/-- **T5, first form.** A stream whose mean is irrational does not repeat. -/
theorem not_repeats_of_irrational (b : ℕ → Bool) {r : ℝ} (hr : Irrational r)
    (hb : Tendsto (fun n => (ones b n : ℝ) / n) atTop (𝓝 r)) : ¬ Repeats b := by
  rintro ⟨m, p, h⟩
  have e := tendsto_nhds_unique hb (mean_tendsto b h).2
  apply hr
  exact ⟨(perOnes b m p : ℚ) / p, by rw [e]; push_cast; rfl⟩

/-- **T5, sharp form, no feed.** On ANY type: if the read-out of a box is a stream that does not
repeat, the run visits infinitely many states. -/
theorem visits_infinitely_many {α : Type*} (f : α → α) (s : α) (out : α → Bool)
    (b : ℕ → Bool) (hb : ¬ Repeats b) (hout : ∀ n, out (f^[n] s) = b n) :
    (Set.range fun n => f^[n] s).Infinite := by
  intro hfin
  obtain ⟨m, p, hp, h⟩ := run_repeats_of_finite f s hfin
  exact hb ⟨m, p, hp, fun n hn => by rw [← hout, ← hout, h n hn]⟩

/-- **T5, sharp form, with a periodic feed.** On ANY type: if a box fed with period `q` reads out a
stream that does not repeat, its run visits infinitely many states. -/
theorem fed_visits_infinitely_many {S I : Type*} (f : S × I → S) (u : ℕ → I) {q : ℕ}
    (hq : 0 < q) (hu : Function.Periodic u q) (s : S) (out : S × I → Bool)
    (b : ℕ → Bool) (hb : ¬ Repeats b) (hout : ∀ n, out (fedRun f u s n, u n) = b n) :
    (Set.range (fedRun f u s)).Infinite := by
  intro hfin
  have hsub : (Set.range fun n => (fedStep f u hq)^[n] (s, ⟨0, hq⟩)) ⊆
      (Set.range (fedRun f u s)) ×ˢ Set.univ := by
    rintro _ ⟨n, rfl⟩
    show (fedStep f u hq)^[n] (s, ⟨0, hq⟩) ∈ _
    rw [fedStep_iter f u hq hu]
    exact ⟨⟨n, rfl⟩, trivial⟩
  have hF := (hfin.prod Set.finite_univ).subset hsub
  have := visits_infinitely_many (fedStep f u hq) (s, ⟨0, hq⟩)
    (fun y => out (y.1, u y.2.val)) b hb
    (fun n => by rw [fedStep_iter f u hq hu]; simp only [hu.map_mod_nat]; exact hout n)
  exact this hF

/-- **T5 for finite boxes.** A stream that does not repeat is the read-out of no finite box. -/
theorem not_finite_box {S : Type*} [Finite S] (f : S → S) (s : S) (out : S → Bool)
    (b : ℕ → Bool) (hb : ¬ Repeats b) : ¬ ∀ n, out (f^[n] s) = b n := fun hout =>
  visits_infinitely_many f s out b hb hout (Set.toFinite _)

/-- **T5 for finite boxes with a periodic feed.** -/
theorem not_fed_finite_box {S I : Type*} [Finite S] (f : S × I → S) (u : ℕ → I) {q : ℕ}
    (hq : 0 < q) (hu : Function.Periodic u q) (s : S) (out : S × I → Bool)
    (b : ℕ → Bool) (hb : ¬ Repeats b) : ¬ ∀ n, out (fedRun f u s n, u n) = b n := fun hout =>
  fed_visits_infinitely_many f u hq hu s out b hb hout (Set.toFinite _)

/-! ## T6: a growing whole-number rule reaches an irrational mean -/

/-- The whole-number rule: `⌊√(2(n+1)²)⌋ − ⌊√(2n²)⌋`, Nat.sqrt only. -/
def sqrtStep (n : ℕ) : ℕ := Nat.sqrt (2 * (n + 1) ^ 2) - Nat.sqrt (2 * n ^ 2)

/-- The stream: a one when the rule steps by 2, a zero when it steps by 1. -/
def sqrtBits (n : ℕ) : Bool := decide (sqrtStep n = 2)

lemma sqrt_bounds (n : ℕ) :
    n ≤ Nat.sqrt (2 * n ^ 2) ∧
      Nat.sqrt (2 * n ^ 2) + 1 ≤ Nat.sqrt (2 * (n + 1) ^ 2) ∧
      Nat.sqrt (2 * (n + 1) ^ 2) ≤ Nat.sqrt (2 * n ^ 2) + 2 := by
  set a := Nat.sqrt (2 * n ^ 2) with ha
  have h1 : a ^ 2 ≤ 2 * n ^ 2 := Nat.sqrt_le' _
  have h2 : 2 * n ^ 2 < (a + 1) ^ 2 := Nat.lt_succ_sqrt' _
  have hna : n ≤ a := Nat.le_sqrt.2 (by nlinarith)
  have ha2 : a ≤ 2 * n := by nlinarith
  refine ⟨hna, Nat.le_sqrt.2 (by nlinarith), ?_⟩
  have : Nat.sqrt (2 * (n + 1) ^ 2) < a + 3 := Nat.sqrt_lt'.2 (by nlinarith)
  omega

/-- **T6.** The rule steps by 1 or 2 each tick. -/
theorem sqrtStep_one_or_two (n : ℕ) : sqrtStep n = 1 ∨ sqrtStep n = 2 := by
  have := sqrt_bounds n
  unfold sqrtStep; omega

/-- The ones of the stream are `⌊√(2n²)⌋ − n` at every tick. -/
theorem ones_sqrtBits (n : ℕ) : ones sqrtBits n = Nat.sqrt (2 * n ^ 2) - n := by
  induction n with
  | zero => simp [ones]
  | succ n ih =>
    rw [ones_succ, ih]
    have hb := sqrt_bounds n
    have hb' := sqrt_bounds (n + 1)
    rcases sqrtStep_one_or_two n with h | h <;> simp only [sqrtBits, h] <;>
      unfold sqrtStep at h <;> simp <;> omega

/-- **T6.** The mean of the stream is `√2 − 1`. -/
theorem sqrtBits_mean :
    Tendsto (fun n => (ones sqrtBits n : ℝ) / n) atTop (𝓝 (Real.sqrt 2 - 1)) := by
  have hs : (0 : ℝ) ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have low : Tendsto (fun n : ℕ => Real.sqrt 2 - 1 - 1 / (n : ℝ)) atTop (𝓝 (Real.sqrt 2 - 1)) := by
    simpa using (tendsto_const_nhds (x := Real.sqrt 2 - 1)).sub tendsto_one_div_atTop_nhds_zero_nat
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low tendsto_const_nhds ?_ ?_
  all_goals
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hb := sqrt_bounds n
    set a := Nat.sqrt (2 * n ^ 2) with ha
    have h1 : a ^ 2 ≤ 2 * n ^ 2 := Nat.sqrt_le' _
    have h2 : 2 * n ^ 2 < (a + 1) ^ 2 := Nat.lt_succ_sqrt' _
    have h1r : (a : ℝ) ^ 2 ≤ 2 * (n : ℝ) ^ 2 := by exact_mod_cast h1
    have h2r : 2 * (n : ℝ) ^ 2 < ((a : ℝ) + 1) ^ 2 := by exact_mod_cast h2
    have ha0 : (0 : ℝ) ≤ a := by positivity
    rw [ones_sqrtBits, Nat.cast_sub hb.1]
  · -- below: √2 n < a + 1
    have hlt : Real.sqrt 2 * n < a + 1 := by
      by_contra hc; rw [not_lt] at hc
      nlinarith [mul_nonneg hs hn'.le]
    rw [sub_sub, le_div_iff₀ hn']
    have : (1 + 1 / (n : ℝ)) * n = n + 1 := by field_simp
    nlinarith
  · -- above: a ≤ √2 n
    have hle : (a : ℝ) ≤ Real.sqrt 2 * n := by
      by_contra hc; rw [not_le] at hc
      nlinarith [mul_nonneg hs hn'.le]
    rw [div_le_iff₀ hn']
    nlinarith

/-- `√2 − 1` is irrational. -/
theorem irrational_sqrt_two_sub_one : Irrational (Real.sqrt 2 - 1) := by
  rintro ⟨q, hq⟩
  apply irrational_sqrt_two
  exact ⟨q + 1, by push_cast; rw [hq]; ring⟩

/-- **T6.** The stream does not repeat, and any box that gives it, on any type, visits infinitely
many states; no finite box gives it, unfed or fed with a feed that repeats. -/
theorem sqrtBits_needs_growth :
    ¬ Repeats sqrtBits ∧
      (∀ {α : Type} (f : α → α) (s : α) (out : α → Bool),
        (∀ n, out (f^[n] s) = sqrtBits n) → (Set.range fun n => f^[n] s).Infinite) ∧
      (∀ {S I : Type} (f : S × I → S) (u : ℕ → I) {q : ℕ} (_ : 0 < q),
        Function.Periodic u q → ∀ (s : S) (out : S × I → Bool),
        (∀ n, out (fedRun f u s n, u n) = sqrtBits n) → (Set.range (fedRun f u s)).Infinite) := by
  have hn := not_repeats_of_irrational sqrtBits irrational_sqrt_two_sub_one sqrtBits_mean
  exact ⟨hn, fun f s out h => visits_infinitely_many f s out _ hn h,
    fun f u _ hq hu s out h => fed_visits_infinitely_many f u hq hu s out _ hn h⟩

/-! ## T7: every fraction is the mean of a finite box -/

lemma sum_lt_count (k n : ℕ) :
    (∑ i ∈ Finset.range n, if i < k then 1 else 0) = min n k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    split <;> omega

/-- **T7.** Every fraction `k / p` with `k ≤ p` and `1 ≤ p` is the mean of a finite box: `p` states
stepped round a ring, read out as a one on `k` of them. -/
theorem every_fraction (k p : ℕ) (hp : 0 < p) (hk : k ≤ p) :
    ∃ (f : Fin p → Fin p) (s : Fin p) (out : Fin p → Bool),
      Tendsto (fun n => (ones (fun n => out (f^[n] s)) n : ℝ) / n) atTop (𝓝 ((k : ℝ) / p)) := by
  let f : Fin p → Fin p := fun j => ⟨(j.val + 1) % p, Nat.mod_lt _ hp⟩
  have hit : ∀ n, f^[n] ⟨0, hp⟩ = ⟨n % p, Nat.mod_lt _ hp⟩ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      exact Fin.ext (Nat.mod_add_mod n p 1)
  refine ⟨f, ⟨0, hp⟩, fun j => decide (j.val < k), ?_⟩
  have hr : RepeatsFrom (fun n => decide ((f^[n] ⟨0, hp⟩).val < k)) 0 p :=
    ⟨hp, fun n _ => by simp only [hit, Nat.add_mod_right]⟩
  have ht := (mean_tendsto _ hr).2
  have hk' : perOnes (fun n => decide ((f^[n] ⟨0, hp⟩).val < k)) 0 p = k := by
    unfold perOnes ones
    simp only [Finset.range_zero, Finset.sum_empty, Nat.sub_zero, Nat.zero_add, hit,
      decide_eq_true_eq]
    rw [Finset.sum_congr rfl (fun i hi => by rw [Nat.mod_eq_of_lt (Finset.mem_range.1 hi)]),
      sum_lt_count]
    omega
  rw [hk'] at ht
  exact ht

end TopDown.Floor.NoGrowthNoReals
