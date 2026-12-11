import Mathlib

/-!
# The model's clocks: rings of NOT nodes (one-input boolean nodes), with the ring sizes as parameters (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOT-190, BOT-191, BOT-192, BOT-193, BOT-194, BOT-329
**Shows:**
- `ringStep_iterate`: `k` ticks of a ring are a shift by `k` places and a flip when `k` is odd: `(T^k x)_i = x_{i-k} xor (k odd)`.
- `ringStep_full_turn`: after `N` ticks every node is back, flipped when `N` is odd. `ringStep_returns`: after `2N` ticks every start is back (nothing is forgotten; every start is on a cycle and every period divides `2N`); `evenRing_returns`: for even `N`, after `N` ticks.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
- the E8 construction redone, stage 1. First reader and a hostile second reader (.json). Wiring put in: RING_WIRING (each node a boolean map fed its predecessor on both inputs) and LINK_ENTRY (a link enters a boolean map's second input).
**Rests on:** none (mathematics only)
-/

namespace TopDown.Floor.RingClocks

open Fin.CommRing Function

/-- A NOR gate. -/
def nor (x y : Bool) : Bool := !(x || y)

@[simp] lemma nor_self (x : Bool) : nor x x = !x := by cases x <;> rfl

/-- Parity of a count of ticks, as a bit. -/
def odd? (k : ℕ) : Bool := k % 2 == 1

lemma odd?_succ (k : ℕ) : odd? (k + 1) = !odd? k := by
  unfold odd?; rcases Nat.mod_two_eq_zero_or_one k with h | h <;> simp [h, Nat.add_mod]

lemma odd?_iff (k : ℕ) : odd? k = true ↔ Odd k := by
  unfold odd?; simp [Nat.odd_iff]

variable {m : ℕ}

/-- **The ring (W1, the tower's wiring).** Gate `i` of a ring of `m + 1` gates reads its predecessor
on both inputs. -/
def ringStep (x : Fin (m + 1) → Bool) : Fin (m + 1) → Bool := fun i => nor (x (i - 1)) (x (i - 1))

/-- `k` ticks: a shift by `k` places and a flip when `k` is odd. -/
theorem ringStep_iterate (k : ℕ) (x : Fin (m + 1) → Bool) (i : Fin (m + 1)) :
    (ringStep^[k] x) i = (x (i - (k : Fin (m + 1))) ^^ odd? k) := by
  induction k generalizing i with
  | zero => simp [odd?]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ringStep, nor_self, ih, odd?_succ]
    have h : i - 1 - (k : Fin (m + 1)) = i - ((k + 1 : ℕ) : Fin (m + 1)) := by push_cast; ring
    rw [h]
    cases x (i - ((k + 1 : ℕ) : Fin (m + 1))) <;> cases odd? k <;> rfl

/-- Repeating after `k` ticks, said place by place. -/
theorem ringStep_periodic_iff (k : ℕ) (x : Fin (m + 1) → Bool) :
    ringStep^[k] x = x ↔ ∀ i, x i = (x (i - (k : Fin (m + 1))) ^^ odd? k) := by
  constructor
  · intro h i; rw [← ringStep_iterate, h]
  · intro h; funext i; rw [ringStep_iterate, ← h]

/-- **A full turn.** After `N` ticks every gate holds its start, flipped when `N` is odd. -/
theorem ringStep_full_turn (x : Fin (m + 1) → Bool) (i : Fin (m + 1)) :
    (ringStep^[m + 1] x) i = (x i ^^ odd? (m + 1)) := by
  rw [ringStep_iterate, Fin.natCast_self, sub_zero]

/-- **Every start comes back after `2N` ticks** (so every start is on a cycle, every period divides
`2N`, and nothing is forgotten). -/
theorem ringStep_returns (x : Fin (m + 1) → Bool) : ringStep^[2 * (m + 1)] x = x := by
  rw [two_mul, Function.iterate_add_apply]
  funext i
  rw [ringStep_full_turn, ringStep_full_turn, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

/-- For an even ring, after `N` ticks. -/
theorem evenRing_returns (he : Even (m + 1)) (x : Fin (m + 1) → Bool) : ringStep^[m + 1] x = x := by
  funext i
  have : odd? (m + 1) = false := by
    rcases (Bool.eq_false_or_eq_true (odd? (m + 1))) with h | h
    · exact absurd ((odd?_iff _).1 h) (Nat.not_odd_iff_even.2 he)
    · exact h
  rw [ringStep_full_turn, this, Bool.xor_false]

/-- **Odd loops never settle.** An odd ring has no fixed state. -/
theorem oddRing_no_fixed (ho : Odd (m + 1)) (x : Fin (m + 1) → Bool) : ringStep x ≠ x := by
  intro hx
  have h := congrFun (Function.iterate_fixed hx (m + 1)) 0
  rw [ringStep_full_turn, (odd?_iff _).2 ho] at h
  cases hx0 : x 0 <;> simp [hx0] at h

/-- The alternating state `x_i = b xor (i odd)`. -/
def alt (b : Bool) : Fin (m + 1) → Bool := fun i => b ^^ odd? i.val

/-- A fixed state of any ring is alternating, fixed by its gate 0. -/
theorem fixed_is_alt (x : Fin (m + 1) → Bool) (hx : ringStep x = x) : x = alt (x 0) := by
  funext i
  have h := congrFun (Function.iterate_fixed hx i.val) i
  rw [ringStep_iterate, Fin.cast_val_eq_self, sub_self] at h
  rw [alt, ← h]

/-- An alternating state is fixed when the ring is even. -/
theorem alt_fixed (he : Even (m + 1)) (b : Bool) : ringStep (alt (m := m) b) = alt b := by
  funext i
  simp only [ringStep, nor_self, alt]
  rw [Fin.coe_sub_one]
  have hm : m % 2 = 1 := by rcases he with ⟨r, hr⟩; omega
  split_ifs with h0
  · subst h0
    simp [odd?, hm]
  · have hi : 0 < i.val := Nat.pos_of_ne_zero (fun h => h0 (Fin.ext h))
    rcases Nat.mod_two_eq_zero_or_one i.val with h | h
    · have : (i.val - 1) % 2 = 1 := by omega
      simp [odd?, h, this]
    · have : (i.val - 1) % 2 = 0 := by omega
      simp [odd?, h, this]

/-- **Even loops can remember.** For an even ring, a state is fixed exactly when it alternates. -/
theorem evenRing_fixed_iff (he : Even (m + 1)) (x : Fin (m + 1) → Bool) :
    ringStep x = x ↔ ∃ b, x = alt b := by
  constructor
  · intro hx; exact ⟨x 0, fixed_is_alt x hx⟩
  · rintro ⟨b, rfl⟩; exact alt_fixed he b

/-- **Exactly two fixed states** in an even ring. -/
theorem evenRing_two_fixed (he : Even (m + 1)) :
    {x : Fin (m + 1) → Bool | ringStep x = x} = {alt false, alt true} ∧
      (alt false : Fin (m + 1) → Bool) ≠ alt true := by
  refine ⟨?_, ?_⟩
  · ext x
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    rw [evenRing_fixed_iff he]
    constructor
    · rintro ⟨b, rfl⟩; cases b <;> simp
    · rintro (h | h) <;> exact ⟨_, h⟩
  · intro h
    have := congrFun h 0
    simp [alt, odd?] at this

/-- The start with a single one, at gate 0. -/
def oneBit {N : ℕ} [NeZero N] : Fin N → Bool := fun i => decide (i = 0)

/-- The single one comes back only after a multiple of `N` ticks, and an even number of them
(for a ring of at least three gates). -/
theorem oneBit_return {n : ℕ} (k : ℕ) (hk : ringStep^[k] (oneBit (N := n + 3)) = oneBit) :
    (n + 3) ∣ k ∧ k % 2 = 0 := by
  rw [ringStep_periodic_iff] at hk
  set c : Fin (n + 3) := (k : Fin (n + 3)) with hc
  rcases Nat.mod_two_eq_zero_or_one k with h2 | h2
  · refine ⟨?_, h2⟩
    have h0 := hk 0
    have hodd : odd? k = false := by simp [odd?, h2]
    rw [hodd, Bool.xor_false] at h0
    simp only [oneBit] at h0
    have : (0 : Fin (n + 3)) - c = 0 := of_decide_eq_true h0.symm
    have hc0 : c = 0 := by
      have := sub_eq_zero.1 this; exact this.symm
    exact Fin.natCast_eq_zero.1 hc0
  · exfalso
    have hodd : odd? k = true := by simp [odd?, h2]
    have h2v : ((2 : Fin (n + 3)) : ℕ) = 2 := Nat.mod_eq_of_lt (a := 2) (b := n + 3) (by omega)
    have h01 : (1 : Fin (n + 3)) ≠ 0 := by simp
    have h02 : (2 : Fin (n + 3)) ≠ 0 := by
      intro h; have := congrArg Fin.val h; rw [h2v] at this; simp at this
    have h12 : (2 : Fin (n + 3)) ≠ 1 := by
      intro h; have := congrArg Fin.val h; rw [h2v] at this; simp at this
    -- a place that is neither 0 nor c
    obtain ⟨i, hi0, hic⟩ : ∃ i : Fin (n + 3), i ≠ 0 ∧ i ≠ c := by
      by_cases h : c = 1
      · exact ⟨2, h02, by rw [h]; exact h12⟩
      · exact ⟨1, h01, fun e => h e.symm⟩
    have := hk i
    rw [hodd] at this
    have hsub : i - c ≠ 0 := fun e => hic (sub_eq_zero.1 e)
    simp [oneBit, hi0, hsub] at this

/-- **The main clock.** The single one has least period `2N` on an odd ring and `N` on an even ring
(`N = n + 3 ≥ 3`). FLOOR_CLOCK = 2 × FLOOR_RING and ROOF_CLOCK = ROOF_RING are this one law. -/
theorem oneBit_period (n : ℕ) :
    minimalPeriod ringStep (oneBit (N := n + 3)) = if Odd (n + 3) then 2 * (n + 3) else n + 3 := by
  apply Nat.dvd_antisymm
  · apply IsPeriodicPt.minimalPeriod_dvd
    split_ifs with ho
    · exact ringStep_returns _
    · exact evenRing_returns (Nat.not_odd_iff_even.1 ho) _
  · obtain ⟨h1, h2⟩ := oneBit_return _ (isPeriodicPt_minimalPeriod ringStep (oneBit (N := n + 3)))
    split_ifs with ho
    · have hcop : Nat.Coprime 2 (n + 3) := (Nat.coprime_two_left).2 ho
      exact hcop.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mod_eq_zero h2) h1
    · exact h1

/-- **At one gate.** A gate's stream obeys `y(t + N) = y(t) xor (N odd)`: the ring, seen at one
gate, is one NOT fed its own answer `N` ticks back. -/
theorem gate_stream_lag (x : Fin (m + 1) → Bool) (i : Fin (m + 1)) (t : ℕ) :
    (ringStep^[t + (m + 1)] x) i = ((ringStep^[t] x) i ^^ odd? (m + 1)) := by
  rw [Nat.add_comm t (m + 1), Function.iterate_add_apply, ringStep_full_turn]

/-- **Half on.** In an odd ring, from every start, every window of `2N` ticks at any gate holds
exactly `N` ones. -/
theorem oddRing_half_on (ho : Odd (m + 1)) (x : Fin (m + 1) → Bool) (i : Fin (m + 1)) (t0 : ℕ) :
    ∑ t ∈ Finset.range (2 * (m + 1)), ((ringStep^[t0 + t] x) i).toNat = m + 1 := by
  have hodd : odd? (m + 1) = true := (odd?_iff _).2 ho
  rw [two_mul, Finset.sum_range_add, ← Finset.sum_add_distrib]
  have : ∀ t ∈ Finset.range (m + 1),
      ((ringStep^[t0 + t] x) i).toNat + ((ringStep^[t0 + (m + 1 + t)] x) i).toNat = 1 := by
    intro t _
    have e : t0 + (m + 1 + t) = (t0 + t) + (m + 1) := by ring
    rw [e, gate_stream_lag, hodd]
    cases (ringStep^[t0 + t] x) i <;> rfl
  rw [Finset.sum_congr rfl this]
  simp

/-- **Two rings side by side, unlinked.** The joint least period is the least common multiple. -/
theorem day_lcm {a b : ℕ} (x : Fin (a + 1) → Bool) (y : Fin (b + 1) → Bool) :
    minimalPeriod (Prod.map ringStep ringStep) (x, y) =
      Nat.lcm (minimalPeriod ringStep x) (minimalPeriod ringStep y) :=
  minimalPeriod_prodMap _ _ _

/-- **The day of the two main clocks**: an odd floor ring of `a + 3` and an even roof ring of
`b + 3`, each started from its single one: `lcm(2 (a + 3), b + 3)`. -/
theorem day_of_main_clocks (a b : ℕ) (ha : Odd (a + 3)) (hb : Even (b + 3)) :
    minimalPeriod (Prod.map ringStep ringStep) ((oneBit (N := a + 3)), (oneBit (N := b + 3))) =
      Nat.lcm (2 * (a + 3)) (b + 3) := by
  rw [day_lcm, oneBit_period, oneBit_period, ite_eq_left_of_eq_true _ _ (eq_true ha),
    ite_eq_right_of_eq_false _ _ (eq_false (Nat.not_odd_iff_even.2 hb))]

/-- **(3, 8) gives 24**, as an instance of the general statement. -/
theorem day_three_eight :
    minimalPeriod (Prod.map ringStep ringStep) ((oneBit (N := 3)), (oneBit (N := 8))) = 24 := by
  have := day_of_main_clocks 0 5 (by decide) (by decide)
  exact this.trans (by decide)

/-- **The rotor.** The ring of three from `100`: six states, back at tick 6. -/
theorem rotor_three :
    (List.range 7).map (fun t => (fun j : Fin 3 => (ringStep^[t] (oneBit (N := 3))) j) 0 ::
        (ringStep^[t] (oneBit (N := 3))) 1 :: (ringStep^[t] (oneBit (N := 3))) 2 :: []) =
      [[true, false, false], [true, false, true], [false, false, true], [false, true, true],
       [false, true, false], [true, true, false], [true, false, false]] := by
  decide

/-- **Another wiring (W2): each gate reads both neighbours.** -/
def bothStep (x : Fin (m + 1) → Bool) : Fin (m + 1) → Bool := fun i => nor (x (i - 1)) (x (i + 1))

/-- With W2 a ring of three settles: `100` is fixed. -/
theorem bothNeighbours_three_settles : bothStep (oneBit (N := 3)) = oneBit := by
  decide

/-! ## A ring fed from outside -/

/-- An even (or any) ring whose gate 0 also reads an outside bit `f` on its second input. -/
def fedStep (f : Bool) (x : Fin (m + 1) → Bool) : Fin (m + 1) → Bool :=
  fun i => if i = 0 then nor (x (i - 1)) f else !(x (i - 1))

/-- The run of a fed ring under an input stream `f`. -/
def fedRun (f : ℕ → Bool) (x : Fin (m + 1) → Bool) : ℕ → Fin (m + 1) → Bool
  | 0 => x
  | t + 1 => fedStep (f t) (fedRun f x t)

/-- Along the plain gates `1, …, m` the value of gate 0 travels on, flipped each step. -/
theorem fed_travel (f : ℕ → Bool) (x : Fin (m + 1) → Bool) (t j : ℕ) (hj : j ≤ m) :
    fedRun f x (t + j) (j : Fin (m + 1)) = (fedRun f x t 0 ^^ odd? j) := by
  induction j with
  | zero => simp [odd?]
  | succ j ih =>
    have hne : ((j + 1 : ℕ) : Fin (m + 1)) ≠ 0 := by
      intro h
      have := Fin.natCast_eq_zero.1 h
      exact absurd (Nat.le_of_dvd (Nat.succ_pos _) this) (by omega)
    rw [← add_assoc, fedRun, fedStep, ite_eq_right_of_eq_false _ _ (eq_false hne)]
    have hp : ((j + 1 : ℕ) : Fin (m + 1)) - 1 = (j : Fin (m + 1)) := by push_cast; ring
    rw [hp, ih (by omega), odd?_succ]
    cases fedRun f x t 0 <;> cases odd? j <;> rfl

/-- **One lap of an even fed ring.** Gate 0 one lap later holds its value AND NOT the input:
ones at the entry are only ever erased. -/
theorem fed_lap (he : Even (m + 1)) (f : ℕ → Bool) (x : Fin (m + 1) → Bool) (t : ℕ) :
    fedRun f x (t + (m + 1)) 0 = (fedRun f x t 0 && !f (t + m)) := by
  have hm : m % 2 = 1 := by rcases he with ⟨r, hr⟩; omega
  rw [← add_assoc, fedRun, fedStep, ite_eq_left_of_eq_true _ _ (eq_true rfl)]
  have hp : (0 : Fin (m + 1)) - 1 = (m : Fin (m + 1)) := by
    rw [zero_sub]
    have : ((m + 1 : ℕ) : Fin (m + 1)) = 0 := Fin.natCast_self _
    push_cast at this
    exact neg_eq_of_add_eq_zero_left this
  rw [hp, fed_travel f x t m le_rfl]
  have : odd? m = true := by simp [odd?, hm]
  rw [this]
  cases fedRun f x t 0 <;> cases f (t + m) <;> rfl

/-- **A quiet input keeps the lap.** Where the input is 0 one tick before the lap closes, gate 0 of an
even fed ring holds its value a whole lap: a lap class that the input never touches keeps the roof's
own clock. -/
theorem fed_lap_quiet (he : Even (m + 1)) (f : ℕ → Bool) (x : Fin (m + 1) → Bool) (t : ℕ)
    (hq : f (t + m) = false) : fedRun f x (t + (m + 1)) 0 = fedRun f x t 0 := by
  rw [fed_lap he, hq, Bool.not_false, Bool.and_true]

/-- **Erased stays erased.** Once gate 0 of an even fed ring is 0, it is 0 on every later lap. -/
theorem fed_erased_stays (he : Even (m + 1)) (f : ℕ → Bool) (x : Fin (m + 1) → Bool) (t : ℕ)
    (h : fedRun f x t 0 = false) (k : ℕ) : fedRun f x (t + k * (m + 1)) 0 = false := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [Nat.succ_mul, ← add_assoc, fed_lap he, ih, Bool.false_and]


/-! ## Counting starts: the tower's 70% for (3, 8) -/

/-- On the ring of three, a start has least period 6 exactly when it does not repeat after 2 ticks. -/
theorem three_six_iff (x : Fin 3 → Bool) : minimalPeriod ringStep x = 6 ↔ ringStep^[2] x ≠ x := by
  have hd : minimalPeriod ringStep x ∣ 6 := IsPeriodicPt.minimalPeriod_dvd (ringStep_returns x)
  have h3 : ringStep^[3] x ≠ x := by
    intro h; have := congrFun h 0
    rw [ringStep_full_turn] at this
    cases hx : x 0 <;> simp [hx, odd?] at this
  constructor
  · intro h6 h2
    have := IsPeriodicPt.minimalPeriod_dvd h2
    rw [h6] at this; omega
  · intro h2
    have hle := Nat.le_of_dvd (by norm_num) hd
    have hper := iterate_minimalPeriod (f := ringStep) (x := x)
    interval_cases hp : minimalPeriod ringStep x <;> try (first | rfl | omega)
    · exact absurd (Function.iterate_fixed (by simpa using hper) 2) h2
    · exact absurd hper h2
    · exact absurd hper h3

/-- On the ring of eight, a start has least period 8 exactly when it does not repeat after 4 ticks. -/
theorem eight_eight_iff (y : Fin 8 → Bool) : minimalPeriod ringStep y = 8 ↔ ringStep^[4] y ≠ y := by
  have hd : minimalPeriod ringStep y ∣ 8 :=
    IsPeriodicPt.minimalPeriod_dvd (evenRing_returns (m := 7) (by decide) y)
  constructor
  · intro h8 h4
    have := IsPeriodicPt.minimalPeriod_dvd h4
    rw [h8] at this; omega
  · intro h4
    by_contra hne
    apply h4
    have : minimalPeriod ringStep y ∣ 4 := by
      have hle := Nat.le_of_dvd (by norm_num) hd
      interval_cases hp : minimalPeriod ringStep y <;> omega
    exact (isPeriodicPt_iff_minimalPeriod_dvd.2 this)

theorem count_three_six :
    (Finset.univ.filter (fun x : Fin 3 → Bool => ringStep^[2] x ≠ x)).card = 6 := by decide +kernel

theorem count_eight_eight :
    (Finset.univ.filter (fun y : Fin 8 → Bool => ringStep^[4] y ≠ y)).card = 240 := by decide +kernel

open Classical in
/-- **The tower's 70%.** Of the 2^11 = 2048 starts of the ring of three and the ring of eight side by
side, exactly 1440 = 6 × 240 have joint least period 24 (1440 / 2048 = 45 / 64 = 70.3%). -/
theorem day_share_three_eight :
    (Finset.univ.filter (fun z : (Fin 3 → Bool) × (Fin 8 → Bool) =>
        minimalPeriod (Prod.map ringStep ringStep) z = 24)).card = 1440 := by
  have key : ∀ z : (Fin 3 → Bool) × (Fin 8 → Bool),
      minimalPeriod (Prod.map ringStep ringStep) z = 24 ↔
        (ringStep^[2] z.1 ≠ z.1 ∧ ringStep^[4] z.2 ≠ z.2) := by
    rintro ⟨x, y⟩
    rw [day_lcm, ← three_six_iff, ← eight_eight_iff]
    have hx : minimalPeriod ringStep x ∣ 6 := IsPeriodicPt.minimalPeriod_dvd (ringStep_returns x)
    have hy : minimalPeriod ringStep y ∣ 8 :=
      IsPeriodicPt.minimalPeriod_dvd (evenRing_returns (m := 7) (by decide) y)
    have hx3 : ¬ (minimalPeriod ringStep x ∣ 3) := by
      intro h
      have h3 := isPeriodicPt_iff_minimalPeriod_dvd.2 h
      have := congrFun h3 0
      change (ringStep^[3] x) 0 = x 0 at this
      rw [ringStep_full_turn] at this
      cases hx0 : x 0 <;> simp [hx0, odd?] at this
    have hxl := Nat.le_of_dvd (by norm_num) hx
    have hyl := Nat.le_of_dvd (by norm_num) hy
    generalize minimalPeriod ringStep x = p at *
    generalize minimalPeriod ringStep y = q at *
    interval_cases p <;> interval_cases q <;> revert hx hx3 hy <;> decide
  rw [Finset.filter_congr (fun z _ => key z), ← Finset.univ_product_univ,
    Finset.filter_product (p := fun x : Fin 3 → Bool => ringStep^[2] x ≠ x)
      (q := fun y : Fin 8 → Bool => ringStep^[4] y ≠ y), Finset.card_product]
  rw [show (Finset.univ.filter (fun x : Fin 3 → Bool => ringStep^[2] x ≠ x)).card = 6 from by
        convert count_three_six,
      show (Finset.univ.filter (fun y : Fin 8 → Bool => ringStep^[4] y ≠ y)).card = 240 from by
        convert count_eight_eight]

end TopDown.Floor.RingClocks

