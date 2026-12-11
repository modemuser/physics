import TopDown.Floor.ArmLoops

/-!
# Two boxes of stage 3b: the share of starts of a loop of 6m, and the parity of the bridge's tap (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOT-195, BOT-211
**Shows:**
- Formalises top-down statements including count_agree, fed_start_travel, gate0 from start, six_mod, quiet_count, six_thirds_share.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
- the E8 construction redone, stage 1. First reader and a hostile second reader (.json). Wiring put in: RING_WIRING and LINK_ENTRY.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Floor.ListeningCounts
open TopDown.Floor.RingClocks TopDown.Floor.RingLinks TopDown.Floor.ArmLoops Function Fin.CommRing Polynomial

theorem count_agree {n : ℕ} (Q : Finset (Fin n)) (e : Fin n → Bool) (r : ℕ) :
    (Finset.univ.filter (fun x : Fin n → Bool => (Q.filter (fun i => x i = e i)).card = r)).card
      = 2 ^ (n - Q.card) * Q.card.choose r := by
  classical
  have h1 : ∀ x : Fin n → Bool, (∏ i, (if i ∈ Q ∧ x i = e i then (X : ℕ[X]) else 1))
      = X ^ (Q.filter (fun i => x i = e i)).card := by
    intro x
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    congr 2
    ext i; simp [Finset.mem_filter]
  have h2 : ∑ x : Fin n → Bool, (∏ i, (if i ∈ Q ∧ x i = e i then (X : ℕ[X]) else 1))
      = (X + 1) ^ Q.card * C (2 ^ (n - Q.card)) := by
    have := Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset Bool))
      (fun i b => if i ∈ Q ∧ b = e i then (X : ℕ[X]) else 1)
    rw [Fintype.piFinset_univ] at this
    rw [← this]
    have h3 : ∀ i : Fin n, (∑ b : Bool, (if i ∈ Q ∧ b = e i then (X : ℕ[X]) else 1))
        = if i ∈ Q then X + 1 else 2 := by
      intro i
      by_cases hi : i ∈ Q <;> cases h : e i <;> simp [hi]; ring
    simp only [h3]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
    simp [Finset.filter_not, Finset.card_sdiff]
  have h4 := congrArg (fun p : ℕ[X] => p.coeff r) h2
  simp only [h1, finsetSum_coeff, coeff_X_pow, coeff_mul_C, coeff_X_add_one_pow] at h4
  simp_rw [@eq_comm _ r] at h4
  rw [Finset.card_filter, h4, mul_comm]; simp

variable {m : ℕ}

/-- Before the loop closes, a start value travels on, flipped each step. -/
theorem fed_start_travel (f : ℕ → Bool) (x : Fin (m + 1) → Bool) :
    ∀ (u j : ℕ), u ≤ j → j ≤ m →
      fedRun f x u (j : Fin (m + 1)) = (x ((j - u : ℕ) : Fin (m + 1)) ^^ odd? u) := by
  intro u
  induction u with
  | zero => intro j _ _; simp [fedRun, odd?]
  | succ u ih =>
    intro j hu hj
    have hne : (j : Fin (m + 1)) ≠ 0 := by
      intro h
      have := Fin.natCast_eq_zero.1 h
      exact absurd (Nat.le_of_dvd (by omega) this) (by omega)
    rw [fedRun, fedStep, ite_eq_right_of_eq_false _ _ (eq_false hne)]
    have hp : (j : Fin (m + 1)) - 1 = ((j - 1 : ℕ) : Fin (m + 1)) := by
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      push_cast; simp
    rw [hp, ih (j - 1) (by omega) (by omega), odd?_succ]
    have : j - 1 - u = j - (u + 1) := by omega
    rw [this]; cases x _ <;> cases odd? u <;> rfl

/-- Gate 0 at tick `i + 1` (`i ≤ m`) in terms of the start: `NOT (start_{rev i} xor odd i)` and `NOT f_i`. -/
theorem gate0_from_start (f : ℕ → Bool) (x : Fin (m + 1) → Bool) (i : Fin (m + 1)) :
    fedRun f x (i.val + 1) 0 = (!(x (Fin.rev i) ^^ odd? i.val) && !f i.val) := by
  rw [fedRun, fedStep, ite_eq_left_of_eq_true _ _ (eq_true rfl), pred_zero, fed_start_travel f x i.val m (by omega)
    (by omega)]
  have hr : ((m - i.val : ℕ) : Fin (m + 1)) = Fin.rev i := by
    apply Fin.ext
    rw [Fin.val_natCast, Fin.val_rev, Nat.mod_eq_of_lt (by omega)]
    omega
  rw [hr]
  cases x (Fin.rev i) <;> cases odd? i.val <;> cases f i.val <;> rfl

lemma six_mod (s t : ℕ) : six s t = six (s % 6) t := by
  unfold six; congr 1; apply propext; constructor <;> intro h <;> omega

/-- Three quiet ticks in every six, from any phase: in `6k` ticks exactly `3k`. -/
theorem quiet_count (s k : ℕ) :
    ((Finset.range (6 * k)).filter (fun i => six s i = false)).card = 3 * k := by
  rw [Finset.card_filter]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 6 * (k + 1) = 6 * k + 6 by ring, Finset.sum_range_add, ih]
    have h6 : ∀ a, six s (6 * k + a) = six s a := fun a => six_period s a (6 * k) (by simp) ▸ by
      rw [add_comm]
    have : ∑ a ∈ Finset.range 6, (if six s (6 * k + a) = false then 1 else 0) = 3 := by
      simp only [h6]
      simp only [six_mod s]
      have : ∀ r < 6, ∑ a ∈ Finset.range 6, (if six r a = false then 1 else 0) = 3 := by decide
      exact this _ (Nat.mod_lt _ (by norm_num))
    rw [this]; ring


/-- Starts of a ring of `m + 1 = 6k` NOT gates fed the six-tick stream whose entry is on at exactly `2k`
of the `6k` ticks `1 … 6k` (one third of the ticks of a lap): exactly `2^(3k) * C(3k, 2k)`. -/
theorem six_thirds_share {k : ℕ} (hm : m + 1 = 6 * k) (s : ℕ) :
    (Finset.univ.filter (fun x : Fin (m + 1) → Bool =>
      ((Finset.univ : Finset (Fin (m + 1))).filter
        (fun i => fedRun (six s) x (i.val + 1) 0 = true)).card = 2 * k)).card
      = 2 ^ (3 * k) * (3 * k).choose (2 * k) := by
  classical
  set Q : Finset (Fin (m + 1)) := Finset.univ.filter (fun i => six s i.val = false) with hQ
  have hQc : Q.card = 3 * k := by
    rw [hQ, ← quiet_count s k, ← hm]
    rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_eq_sum_range
      (fun i => if six s i = false then 1 else 0) (m + 1)]
  have key : ∀ x : Fin (m + 1) → Bool,
      ((Finset.univ : Finset (Fin (m + 1))).filter
        (fun i => fedRun (six s) x (i.val + 1) 0 = true)).card
      = (Q.filter (fun i => (x ∘ Fin.rev) i = odd? i.val)).card := by
    intro x
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hQ, Function.comp]
    rw [gate0_from_start]
    cases h1 : x (Fin.rev i) <;> cases h2 : odd? i.val <;> cases h3 : six s i.val <;> simp
  have step : (Finset.univ.filter (fun x : Fin (m + 1) → Bool =>
      ((Finset.univ : Finset (Fin (m + 1))).filter
        (fun i => fedRun (six s) x (i.val + 1) 0 = true)).card = 2 * k)).card
      = (Finset.univ.filter (fun y : Fin (m + 1) → Bool =>
          (Q.filter (fun i => y i = odd? i.val)).card = 2 * k)).card := by
    apply Finset.card_nbij' (fun x => x ∘ Fin.rev) (fun x => x ∘ Fin.rev)
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_coe] at hx ⊢
      rw [← key]; exact hx
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_coe] at hx ⊢
      rw [key (x ∘ Fin.rev)]
      have : (x ∘ Fin.rev) ∘ Fin.rev = x := by funext i; simp
      rw [this]; exact hx
    · intro x _; funext i; simp
    · intro x _; funext i; simp
  rw [step, count_agree Q (fun i => odd? i.val) (2 * k), hQc]
  congr 2
  omega


/-- **The settled entry repeats with the lap.** A ring of `m + 1` NOT gates (even, a multiple of 6) fed the
six-tick stream: from tick 1 on the entry at tick `t + N` is the entry at tick `t`. -/
theorem settled_period (he : Even (m + 1)) (h6 : 6 ∣ (m + 1)) (s : ℕ) (x : Fin (m + 1) → Bool) (t : ℕ) :
    fedRun (six s) x (t + 1 + (m + 1)) 0 = fedRun (six s) x (t + 1) 0 := by
  rw [fed_lap he, show t + 1 + m = t + (m + 1) by ring, six_period s t _ h6]
  have : fedRun (six s) x (t + 1) 0 = true → six s t = false := by
    intro h
    rw [fedRun, fedStep, ite_eq_left_of_eq_true _ _ (eq_true rfl)] at h
    revert h; cases six s t <;> simp [TopDown.Floor.RingClocks.nor]
  cases h : fedRun (six s) x (t + 1) 0
  · rfl
  · rw [this h]; rfl

/-! ## 2. BOT-195: the bridge's tap has one parity on every surviving cycle -/

/-- The stream at gate `j` of a loop of `m + 1` NOT gates that listens to gate `g` of a free triangle `d`:
the bridge's tap. -/
def tap (g : Fin 3) (d : Fin 3 → Bool) (y : Fin (m + 1) → Bool) (j t : ℕ) : Bool :=
  entryRun eraseE (fun k => (ringStep^[k] d) g) y t (j : Fin (m + 1))

lemma thirdPat_parity (s u : ℕ) (h : thirdPat s u = true) : (u + s) % 2 = 0 := by
  unfold thirdPat pat at h
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  omega

/-- A ticking floor: the tap of a loop coprime to 6 is the settled stream, flipped when `j` is odd. -/
theorem tap_ticking (hN : (m + 1) % 6 = 1 ∨ (m + 1) % 6 = 5) (g : Fin 3) (d : Fin 3 → Bool)
    (hd : ringStep^[2] d ≠ d) (j : ℕ) (hj : j ≤ m) :
    ∃ s, ∀ (y : Fin (m + 1) → Bool) (t : ℕ),
      tap g d y j (t + 4 * (m + 1) + j) = (thirdPat s (t + 4 * (m + 1)) ^^ odd? j) := by
  obtain ⟨s, hs⟩ := triangle_stream d hd g
  refine ⟨s, fun y t => ?_⟩
  unfold tap
  rw [show (fun k => (ringStep^[k] d) g) = six s from funext hs]
  exact coprime_gate hN s y t j hj

/-- **Even tap, ticking floor: one parity.** The tap is on only at ticks of one parity (`s mod 2`). -/
theorem tap_even_one_parity (hN : (m + 1) % 6 = 1 ∨ (m + 1) % 6 = 5) (g : Fin 3) (d : Fin 3 → Bool)
    (hd : ringStep^[2] d ≠ d) (j : ℕ) (hj : j ≤ m) (hje : odd? j = false) :
    ∃ s, ∀ (y : Fin (m + 1) → Bool) (v : ℕ), 4 * (m + 1) + j ≤ v → tap g d y j v = true → v % 2 = s % 2 := by
  obtain ⟨s, hs⟩ := tap_ticking hN g d hd j hj
  refine ⟨s, fun y v hv hv1 => ?_⟩
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hv
  rw [show 4 * (m + 1) + j + t = t + 4 * (m + 1) + j by ring, hs, hje, Bool.xor_false] at hv1
  have := thirdPat_parity s _ hv1
  have hj2 : j % 2 = 0 := by
    revert hje; unfold odd?; simp
  omega

/-- The roof (an even ring of 8) loses every lap class in which the input is ever on. If in every class
mod 8 the input is on at some tick `w` in `[T, T + 24)`, then from tick `T + 24` on gate 0 is 0. -/
theorem roof_dies (f : ℕ → Bool) (z : Fin 8 → Bool) (T : ℕ)
    (hcls : ∀ c < 8, ∃ w, T ≤ w ∧ w < T + 24 ∧ w % 8 = c ∧ f w = true) :
    ∀ u, T + 24 ≤ u → fedRun f z u 0 = false := by
  intro u hu
  obtain ⟨w, -, hw2, hw3, hw4⟩ := hcls ((u + 7) % 8) (Nat.mod_lt _ (by norm_num))
  have h0 : fedRun f z (w + 1) 0 = false := by
    rw [fedRun, fedStep, ite_eq_left_of_eq_true _ _ (eq_true rfl), hw4]
    simp [TopDown.Floor.RingClocks.nor]
  have := fed_erased_stays (m := 7) (by decide) f z (w + 1) h0 ((u - (w + 1)) / 8)
  rwa [show w + 1 + (u - (w + 1)) / 8 * (7 + 1) = u by omega] at this

lemma classes_odd : ∀ a < 8, ∀ b < 6, ∀ c < 8, ∃ t < 24, (t + a) % 8 = c ∧ ((t + b) % 6 ≠ 0 ∧ (t + b) % 6 ≠ 4) := by
  decide

/-- **Odd tap, ticking floor: no roof survives.** The tap is on at ticks of both parities, so every lap
class of the roof is erased and gate 0 of the roof ends at 0 from every start. -/
theorem odd_tap_kills (hN : (m + 1) % 6 = 1 ∨ (m + 1) % 6 = 5) (g : Fin 3) (d : Fin 3 → Bool)
    (hd : ringStep^[2] d ≠ d) (j : ℕ) (hj : j ≤ m) (hjo : odd? j = true) :
    ∀ (y : Fin (m + 1) → Bool) (z : Fin 8 → Bool), ∃ T, ∀ u, T ≤ u →
      fedRun (tap g d y j) z u 0 = false := by
  obtain ⟨s, hs⟩ := tap_ticking hN g d hd j hj
  intro y z
  refine ⟨4 * (m + 1) + j + 24, roof_dies _ z (4 * (m + 1) + j) ?_⟩
  intro c hc
  obtain ⟨t, ht, h1, h2, h3⟩ := classes_odd ((4 * (m + 1) + j) % 8) (Nat.mod_lt _ (by norm_num))
    ((4 * (m + 1) + s) % 6) (Nat.mod_lt _ (by norm_num)) c hc
  refine ⟨t + 4 * (m + 1) + j, by omega, by omega, by omega, ?_⟩
  rw [hs, hjo]
  unfold thirdPat pat
  have : ((t + 4 * (m + 1) + s) % 6 == 0 || (t + 4 * (m + 1) + s) % 6 == 4) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]; omega
  rw [this]; rfl

/-- The triangle's other cycle (`000`, `111`): the tap alternates, so it is on at ticks of one parity. -/
theorem tap_still_one_parity (ho : Even m) (g : Fin 3) (d : Fin 3 → Bool) (hd : ringStep^[2] d = d)
    (j : ℕ) (hj : j ≤ m) :
    ∃ p, ∀ (y : Fin (m + 1) → Bool) (v : ℕ), 2 * (m + 1) + j ≤ v → tap g d y j v = true → v % 2 = p := by
  have hF : ∀ k, (ringStep^[k] d) g = (d g ^^ odd? k) := triangle_still_pair d hd g
  refine ⟨if d g = true then 0 else 1, fun y v hv hv1 => ?_⟩
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hv
  unfold tap at hv1
  rw [show 2 * (m + 1) + j + t = t + 2 * (m + 1) + j by ring, entry_travel _ _ _ _ _ hj,
    show (fun k => (ringStep^[k] d) g) = (fun k => d g ^^ odd? k) from funext hF,
    flip_stream_settles ho _ (by
      intro u
      have : odd? (u + (m + 1)) = !odd? u := by
        rcases ho with ⟨r, hr⟩; simp only [odd?]; subst hr
        rcases Nat.mod_two_eq_zero_or_one u with h | h <;> simp [h] <;> omega
      rw [this]; cases d g <;> cases odd? u <;> rfl)] at hv1
  obtain ⟨r, hr⟩ := ho
  have e1 : odd? (t + (m + 1) + m) = !odd? t := by
    simp only [odd?]
    rcases Nat.mod_two_eq_zero_or_one t with h | h <;> simp [h] <;> omega
  have e2 : odd? j = (j % 2 == 1) := rfl
  rw [e1] at hv1
  cases hg : d g <;> simp only [hg] at hv1 ⊢ <;> simp [odd?] at hv1 <;> (try simp only [Bool.false_eq_true, ite_false, ite_true]) <;> omega


/-- **On every surviving cycle the bridge's tap has one parity.** A loop of `m + 1` NOT gates coprime to 6
listens to a free triangle (either of its cycles); its gate `j` feeds the roof's gate 0 (a ring of 8). If the
roof's gate 0 is on at arbitrarily late ticks (the roof survives), then from some tick on the tap is on only
at ticks of one parity. -/
theorem tap_one_parity (hN : (m + 1) % 6 = 1 ∨ (m + 1) % 6 = 5) (g : Fin 3) (d : Fin 3 → Bool)
    (y : Fin (m + 1) → Bool) (j : ℕ) (hj : j ≤ m) (z : Fin 8 → Bool)
    (hsurv : ∀ T, ∃ u, T ≤ u ∧ fedRun (tap g d y j) z u 0 = true) :
    ∃ T p, ∀ v, T ≤ v → tap g d y j v = true → v % 2 = p := by
  have ho : Even m := by rcases hN with h | h <;> exact ⟨m / 2, by omega⟩
  by_cases hd : ringStep^[2] d = d
  · obtain ⟨p, hp⟩ := tap_still_one_parity ho g d hd j hj
    exact ⟨2 * (m + 1) + j, p, fun v hv h => hp y v hv h⟩
  · cases hjo : odd? j
    · obtain ⟨s, hs⟩ := tap_even_one_parity hN g d hd j hj hjo
      exact ⟨4 * (m + 1) + j, s % 2, fun v hv h => hs y v hv h⟩
    · obtain ⟨T, hT⟩ := odd_tap_kills hN g d hd j hj hjo y z
      obtain ⟨u, hu, hu1⟩ := hsurv T
      rw [hT u hu] at hu1
      exact absurd hu1 (by simp)

/-- The record's sizes: loops of 5 and 7. Even taps leave a tap of one parity; odd taps kill the roof
whenever the floor ticks. -/
example (g : Fin 3) (d : Fin 3 → Bool) (hd : ringStep^[2] d ≠ d) (y : Fin 5 → Bool) (z : Fin 8 → Bool) :
    ∃ T, ∀ u, T ≤ u → fedRun (tap g d y 1) z u 0 = false ∧ fedRun (tap g d y 3) z u 0 = false := by
  obtain ⟨T1, h1⟩ := odd_tap_kills (m := 4) (by decide) g d hd 1 (by decide) (by decide) y z
  obtain ⟨T3, h3⟩ := odd_tap_kills (m := 4) (by decide) g d hd 3 (by decide) (by decide) y z
  exact ⟨max T1 T3, fun u hu => ⟨h1 u (le_trans (le_max_left _ _) hu), h3 u (le_trans (le_max_right _ _) hu)⟩⟩

/-- The sizes the record names for the thirds: 6, 12, 18 (24 of 64, 960 of 4096, 43008 of 262144). -/
example : 2 ^ (3 * 1) * (3 * 1).choose (2 * 1) = 24 ∧ 2 ^ (3 * 2) * (3 * 2).choose (2 * 2) = 960 ∧
    2 ^ (3 * 3) * (3 * 3).choose (2 * 3) = 43008 := by decide

end TopDown.Floor.ListeningCounts
