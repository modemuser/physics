import Mathlib
import TopDown.Floor.RingClocks

/-!
# Starts of a ring of NOT nodes by period, for every ring size (BOT-191) (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOT-191
**Shows:**
- `ring_fix_card`: for every `k`, the number of states that are back after `k` ticks is `2^g`, with `g = gcd(k, N)`, if `k` is even or `N / g` is even, and `0` otherwise.
- `even_ring_fix_card`: even `N`: `2^gcd(k, N)` for every `k` (the plain rotation of `N` bits). `odd_ring_fix_card_even`: odd `N`, even `k`: `2^gcd(k, N)`. `odd_ring_fix_card_odd`: odd `N`, odd `k`: none (the inverted wire of the Johnson counter).
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Floor.NecklaceCount

open Fin.CommRing Function TopDown.Floor.RingClocks

variable {m : ℕ}

/-- Solutions of "shift by `s` flips by `n`" on a ring of `m + 1` places. -/
def Sol (m s : ℕ) (n : Bool) : Set (Fin (m + 1) → Bool) :=
  {f | ∀ j, f (j + (s : Fin (m + 1))) = (f j ^^ n)}

lemma odd?_mul_succ (v : ℕ) (n : Bool) :
    (odd? (v + 1) && n) = ((odd? v && n) ^^ n) := by
  rw [odd?_succ]; cases odd? v <;> cases n <;> rfl

lemma sol_iter {s : ℕ} {n : Bool} {f : Fin (m + 1) → Bool} (hf : f ∈ Sol m s n) (v : ℕ)
    (j : Fin (m + 1)) : f (j + ((v * s : ℕ) : Fin (m + 1))) = (f j ^^ (odd? v && n)) := by
  induction v with
  | zero => simp [odd?]
  | succ v ih =>
    have : j + (((v + 1) * s : ℕ) : Fin (m + 1)) = (j + ((v * s : ℕ) : Fin (m + 1))) + (s : Fin (m + 1)) := by
      push_cast; ring
    rw [this, hf, ih, odd?_mul_succ]
    cases f j <;> cases odd? v <;> cases n <;> rfl

lemma bezout (m s : ℕ) : ∃ v : ℕ, ((s * v : ℕ) : Fin (m + 1)) = ((Nat.gcd s (m + 1) : ℕ) : Fin (m + 1)) := by
  by_cases h : Nat.gcd s (m + 1) < m + 1
  · obtain ⟨v, -, hv⟩ := Nat.exists_mul_mod_eq_gcd h
    refine ⟨v, ?_⟩
    apply Fin.ext
    rw [Fin.val_natCast, Fin.val_natCast, hv, Nat.mod_eq_of_lt h]
  · have hg : Nat.gcd s (m + 1) = m + 1 := le_antisymm (Nat.gcd_le_right _ (by omega)) (by omega)
    refine ⟨0, ?_⟩
    rw [hg]; simp

lemma gcd_facts (m s : ℕ) : 0 < Nat.gcd s (m + 1) ∧ Nat.gcd s (m + 1) ∣ m + 1 ∧ Nat.gcd s (m + 1) ∣ s :=
  ⟨Nat.gcd_pos_of_pos_right _ (by omega), Nat.gcd_dvd_right _ _, Nat.gcd_dvd_left _ _⟩

/-- A solution of the quiet equation (shift by `s`, no flip) is also quiet under the shift by `gcd`. -/
lemma sol_gcd {s : ℕ} {f : Fin (m + 1) → Bool} (hf : f ∈ Sol m s false) :
    f ∈ Sol m (Nat.gcd s (m + 1)) false := by
  obtain ⟨v, hv⟩ := bezout m s
  intro j
  have := sol_iter hf v j
  rw [mul_comm, hv] at this
  simpa using this

lemma sol_quiet_mul {s : ℕ} {f : Fin (m + 1) → Bool} (hf : f ∈ Sol m s false) (q : ℕ)
    (j : Fin (m + 1)) : f (j + ((q * s : ℕ) : Fin (m + 1))) = f j := by
  simpa using sol_iter hf q j

lemma sol_quiet_reduce {s : ℕ} {f : Fin (m + 1) → Bool} (hf : f ∈ Sol m s false)
    (j : Fin (m + 1)) : f j = f (((j.val % Nat.gcd s (m + 1) : ℕ) : Fin (m + 1))) := by
  have hg := sol_gcd hf
  have h := sol_quiet_mul hg (j.val / Nat.gcd s (m + 1))
    (((j.val % Nat.gcd s (m + 1) : ℕ) : Fin (m + 1)))
  rw [← h]
  congr 1
  rw [← Nat.cast_add, Nat.mod_add_div' ]
  simp

lemma val_add_shift_mod (m s : ℕ) (j : Fin (m + 1)) :
    (j + (s : Fin (m + 1))).val % Nat.gcd s (m + 1) = j.val % Nat.gcd s (m + 1) := by
  obtain ⟨hg0, hgN, hgs⟩ := gcd_facts m s
  rw [Fin.val_add, Fin.val_natCast, Nat.mod_mod_of_dvd _ hgN, Nat.add_mod,
    Nat.mod_mod_of_dvd s hgN]
  have : s % Nat.gcd s (m + 1) = 0 := Nat.mod_eq_zero_of_dvd hgs
  rw [this]; simp

/-- The quiet solutions are free on the first `gcd` places. -/
noncomputable def quietEquiv (m s : ℕ) : Sol m s false ≃ (Fin (Nat.gcd s (m + 1)) → Bool) where
  toFun f := fun i => f.1 ((i.val : ℕ) : Fin (m + 1))
  invFun h := ⟨fun j => h ⟨j.val % Nat.gcd s (m + 1), Nat.mod_lt _ (gcd_facts m s).1⟩, by
    intro j
    simp only [Bool.xor_false]
    congr 1
    exact Fin.ext (val_add_shift_mod m s j)⟩
  left_inv f := by
    apply Subtype.ext
    funext j
    simp only
    have := sol_quiet_reduce f.2 j
    rw [this]
  right_inv h := by
    funext i
    simp only [Fin.val_natCast]
    congr 1
    apply Fin.ext
    simp only
    rw [Nat.mod_eq_of_lt (lt_of_lt_of_le i.2 (Nat.le_of_dvd (by omega) (gcd_facts m s).2.1)),
      Nat.mod_eq_of_lt i.2]

theorem card_quiet (m s : ℕ) : Nat.card (Sol m s false) = 2 ^ Nat.gcd s (m + 1) := by
  rw [Nat.card_congr (quietEquiv m s)]
  simp [Nat.card_eq_fintype_card]

/-- Translating by one solution: if there is one flipping solution, there are as many as quiet ones. -/
noncomputable def translateEquiv {m s : ℕ} {n : Bool} {f0 : Fin (m + 1) → Bool} (h0 : f0 ∈ Sol m s n) :
    Sol m s n ≃ Sol m s false where
  toFun f := ⟨fun j => f.1 j ^^ f0 j, by
    intro j
    have h1 := f.2 j
    have h2 := h0 j
    show (f.1 (j + (s : Fin (m + 1))) ^^ f0 (j + (s : Fin (m + 1)))) = ((f.1 j ^^ f0 j) ^^ false)
    rw [h1, h2]
    cases f.1 j <;> cases f0 j <;> cases n <;> rfl⟩
  invFun f := ⟨fun j => f.1 j ^^ f0 j, by
    intro j
    have h1 := f.2 j
    have h2 := h0 j
    simp only [Bool.xor_false] at h1
    show (f.1 (j + (s : Fin (m + 1))) ^^ f0 (j + (s : Fin (m + 1)))) = ((f.1 j ^^ f0 j) ^^ n)
    rw [h1, h2]
    cases f.1 j <;> cases f0 j <;> cases n <;> rfl⟩
  left_inv f := by
    apply Subtype.ext; funext j
    simp only
    cases f.1 j <;> cases f0 j <;> rfl
  right_inv f := by
    apply Subtype.ext; funext j
    simp only
    cases f.1 j <;> cases f0 j <;> rfl

/-- A flip every shift cannot be undone around the ring when `N / gcd` is odd: no solutions. -/
lemma sol_true_empty {s : ℕ} (hodd : ¬ Even ((m + 1) / Nat.gcd s (m + 1))) (f : Fin (m + 1) → Bool) :
    f ∉ Sol m s true := by
  intro hf
  obtain ⟨hg0, hgN, hgs⟩ := gcd_facts m s
  have h := sol_iter hf ((m + 1) / Nat.gcd s (m + 1)) 0
  have hz : (((m + 1) / Nat.gcd s (m + 1) * s : ℕ) : Fin (m + 1)) = 0 := by
    apply Fin.ext
    rw [Fin.val_natCast]
    obtain ⟨c, hc⟩ := hgs
    have : (m + 1) / Nat.gcd s (m + 1) * s = (m + 1) * c := by
      calc (m + 1) / Nat.gcd s (m + 1) * s = (m + 1) / Nat.gcd s (m + 1) * (Nat.gcd s (m + 1) * c) := by
            rw [← hc]
        _ = (m + 1) * c := by rw [← mul_assoc, Nat.div_mul_cancel hgN]
    rw [this, Nat.mul_mod_right]; rfl
  rw [hz, zero_add] at h
  have ho : odd? ((m + 1) / Nat.gcd s (m + 1)) = true := (odd?_iff _).2 (Nat.not_even_iff_odd.1 hodd)
  rw [ho] at h
  cases hh : f 0 <;> simp [hh] at h

lemma odd_flip (A Bq r' a' t s' q : ℕ) (ha : a' % 2 = 0) (hs : s' % 2 = 1) (e : s' = a' * q + r')
    (E : A + r' = Bq + a' * t) : odd? Bq = !odd? A := by
  have h1 : (a' * q) % 2 = 0 := by simp [Nat.mul_mod, ha]
  have h2 : (a' * t) % 2 = 0 := by simp [Nat.mul_mod, ha]
  unfold odd?
  rcases Nat.mod_two_eq_zero_or_one A with h | h <;> rcases Nat.mod_two_eq_zero_or_one Bq with h' | h' <;>
    simp [h, h'] <;> omega

/-- When `N / gcd` is even, the shift by `s` has a flipping solution: the parity of `⌊j / gcd⌋`. -/
lemma sol_true_exists {s : ℕ} (heven : Even ((m + 1) / Nat.gcd s (m + 1))) :
    (fun j : Fin (m + 1) => odd? (j.val / Nat.gcd s (m + 1))) ∈ Sol m s true := by
  obtain ⟨hg0, hgN, hgs⟩ := gcd_facts m s
  set g := Nat.gcd s (m + 1) with hg
  intro j
  have hcop : Nat.Coprime (s / g) ((m + 1) / g) := Nat.coprime_div_gcd_div_gcd hg0
  have e1 : g * ((m + 1) / g) = m + 1 := Nat.mul_div_cancel' hgN
  have e2 : g * (s / g) = s := Nat.mul_div_cancel' hgs
  have hgr : g ∣ s % (m + 1) := (Nat.dvd_mod_iff hgN).2 hgs
  obtain ⟨r', hr⟩ := hgr
  have hdiv := Nat.div_add_mod s (m + 1)
  have e : s / g = (m + 1) / g * (s / (m + 1)) + r' := by
    apply Nat.eq_of_mul_eq_mul_left hg0
    rw [e2, mul_add, ← mul_assoc, e1, ← hr]; exact hdiv.symm
  have ha : ((m + 1) / g) % 2 = 0 := Nat.even_iff.1 heven
  have hs : (s / g) % 2 = 1 := by
    by_contra hne
    have h2 : 2 ∣ s / g := by omega
    have h3 : 2 ∣ (m + 1) / g := by omega
    have := Nat.dvd_gcd h2 h3
    rw [hcop] at this
    omega
  have hval : (j + (s : Fin (m + 1))).val = (j.val + s % (m + 1)) % (m + 1) := by
    rw [Fin.val_add, Fin.val_natCast]
  have hmd := Nat.mod_add_div (j.val + s % (m + 1)) (m + 1)
  rw [← hval] at hmd
  set B := (j + (s : Fin (m + 1))).val with hB
  set t := (j.val + s % (m + 1)) / (m + 1) with ht
  have E1 : (j.val + g * r') / g = j.val / g + r' := by
    exact Nat.add_mul_div_left _ _ hg0
  have E2 : (B + g * ((m + 1) / g * t)) / g = B / g + (m + 1) / g * t := by
    exact Nat.add_mul_div_left _ _ hg0
  have E3 : j.val + g * r' = B + g * ((m + 1) / g * t) := by
    rw [← hr, ← mul_assoc, e1]; omega
  have E := E1.symm.trans ((congrArg (· / g) E3).trans E2)
  have := odd_flip (j.val / g) (B / g) r' ((m + 1) / g) t (s / g) (s / (m + 1)) ha hs e E
  show odd? ((j + (s : Fin (m + 1))).val / g) = (odd? (j.val / g) ^^ true)
  rw [this]
  cases odd? (j.val / g) <;> rfl

theorem card_sol (m s : ℕ) (n : Bool) :
    Nat.card (Sol m s n) =
      if n = false ∨ Even ((m + 1) / Nat.gcd s (m + 1)) then 2 ^ Nat.gcd s (m + 1) else 0 := by
  cases n with
  | false =>
    simp only [true_or, ↓reduceIte]
    exact card_quiet m s
  | true =>
    by_cases he : Even ((m + 1) / Nat.gcd s (m + 1))
    · have h : (true = false ∨ Even ((m + 1) / Nat.gcd s (m + 1))) := Or.inr he
      simp only [h, ↓reduceIte]
      rw [Nat.card_congr (translateEquiv (sol_true_exists he))]
      exact card_quiet m s
    · have h : ¬ (true = false ∨ Even ((m + 1) / Nat.gcd s (m + 1))) := by simp [he]
      simp only [h, ↓reduceIte]
      have : Sol m s true = ∅ := Set.eq_empty_iff_forall_notMem.2 (sol_true_empty he)
      rw [this]; simp

/-- A state repeats after `k` ticks exactly when it is a solution of "shift by `k`, flip when `k` is odd". -/
lemma repeat_iff_sol (k : ℕ) (x : Fin (m + 1) → Bool) :
    ringStep^[k] x = x ↔ x ∈ Sol m k (odd? k) := by
  rw [ringStep_periodic_iff]
  constructor
  · intro h j
    have := h (j + (k : Fin (m + 1)))
    rw [add_sub_cancel_right] at this
    exact this
  · intro h i
    have := h (i - (k : Fin (m + 1)))
    rw [sub_add_cancel] at this
    exact this

/-- **The count of states that repeat after `k` ticks, for every ring size and every `k`.**
With `g = gcd(k, N)`: `2^g` if `k` is even or `N / g` is even, and none otherwise. -/
theorem ring_fix_card (m k : ℕ) :
    Nat.card {x : Fin (m + 1) → Bool // ringStep^[k] x = x} =
      if odd? k = false ∨ Even ((m + 1) / Nat.gcd k (m + 1)) then 2 ^ Nat.gcd k (m + 1) else 0 := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight (fun x => repeat_iff_sol k x)), card_sol]

lemma gcd_dvd_even_aux (m k : ℕ) (hk : odd? k = true) (he : Even (m + 1)) :
    Even ((m + 1) / Nat.gcd k (m + 1)) := by
  obtain ⟨hg0, hgN, hgk⟩ := gcd_facts m k
  have hko : Odd k := (odd?_iff k).1 hk
  have hgo : Odd (Nat.gcd k (m + 1)) := Odd.of_dvd_nat hko hgk
  have hmul : Nat.gcd k (m + 1) * ((m + 1) / Nat.gcd k (m + 1)) = m + 1 := Nat.mul_div_cancel' hgN
  have : Even (Nat.gcd k (m + 1) * ((m + 1) / Nat.gcd k (m + 1))) := by rw [hmul]; exact he
  rcases Nat.even_mul.1 this with h | h
  · exact absurd h (Nat.not_even_iff_odd.2 hgo)
  · exact h

/-- **Even rings: a plain rotating register.** For every `k`, exactly `2^gcd(k, N)` states repeat
after `k` ticks. -/
theorem even_ring_fix_card (m k : ℕ) (he : Even (m + 1)) :
    Nat.card {x : Fin (m + 1) → Bool // ringStep^[k] x = x} = 2 ^ Nat.gcd k (m + 1) := by
  rw [ring_fix_card]
  by_cases hk : odd? k = true
  · have := gcd_dvd_even_aux m k hk he
    simp [this]
  · have h : odd? k = false := by simpa using hk
    simp [h]

/-- **Odd rings, even `k`:** `2^gcd(k, N)` states repeat. -/
theorem odd_ring_fix_card_even (m k : ℕ) (hk : Even k) :
    Nat.card {x : Fin (m + 1) → Bool // ringStep^[k] x = x} = 2 ^ Nat.gcd k (m + 1) := by
  rw [ring_fix_card]
  have : odd? k = false := by
    rcases Bool.eq_false_or_eq_true (odd? k) with h | h
    · exact absurd ((odd?_iff k).1 h) (Nat.not_odd_iff_even.2 hk)
    · exact h
  simp [this]

/-- **Odd rings, odd `k`:** no state repeats after an odd number of ticks (the Johnson counter's
inverted wire: `N / gcd` is odd when `N` is odd). -/
theorem odd_ring_fix_card_odd (m k : ℕ) (ho : Odd (m + 1)) (hk : Odd k) :
    Nat.card {x : Fin (m + 1) → Bool // ringStep^[k] x = x} = 0 := by
  rw [ring_fix_card]
  obtain ⟨hg0, hgN, hgk⟩ := gcd_facts m k
  have hmul : Nat.gcd k (m + 1) * ((m + 1) / Nat.gcd k (m + 1)) = m + 1 := Nat.mul_div_cancel' hgN
  have hodd : Odd ((m + 1) / Nat.gcd k (m + 1)) := by
    have : Odd (Nat.gcd k (m + 1) * ((m + 1) / Nat.gcd k (m + 1))) := by rw [hmul]; exact ho
    exact (Nat.odd_mul.1 this).2
  have h1 : odd? k = true := (odd?_iff k).2 hk
  have h2 : ¬ Even ((m + 1) / Nat.gcd k (m + 1)) := Nat.not_even_iff_odd.2 hodd
  simp [h1, h2]

open Classical in
/-- Number of states of the ring of `m + 1` NOT gates that are back after `k` ticks. -/
noncomputable def fixCount (m k : ℕ) : ℕ :=
  (Finset.univ.filter fun x : Fin (m + 1) → Bool => ringStep^[k] x = x).card

open Classical in
/-- Number of states of the ring of `m + 1` NOT gates whose least period is exactly `d`. -/
noncomputable def perCount (m d : ℕ) : ℕ :=
  (Finset.univ.filter fun x : Fin (m + 1) → Bool => minimalPeriod ringStep x = d).card

lemma fixCount_eq (m k : ℕ) :
    fixCount m k = Nat.card {x : Fin (m + 1) → Bool // ringStep^[k] x = x} := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  unfold fixCount
  congr

/-- **Counting by least period.** The states back after `k > 0` ticks are the states whose least
period divides `k`: `fixCount k = Σ_{d | k} perCount d`. -/
theorem fixCount_sum (m : ℕ) {k : ℕ} (hk : 0 < k) :
    fixCount m k = ∑ d ∈ k.divisors, perCount m d := by
  classical
  unfold fixCount perCount
  rw [Finset.card_eq_sum_card_fiberwise (f := fun x => minimalPeriod ringStep x)
    (t := k.divisors)]
  · apply Finset.sum_congr rfl
    intro d hd
    rw [Finset.filter_filter]
    congr 1
    apply Finset.filter_congr
    intro x _
    have hdk : d ∣ k := Nat.dvd_of_mem_divisors hd
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨?_, h⟩
      have : minimalPeriod ringStep x ∣ k := h ▸ hdk
      exact isPeriodicPt_iff_minimalPeriod_dvd.2 this
  · intro x hx
    have hx' : ringStep^[k] x = x := (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).2
    rw [Finset.mem_coe, Nat.mem_divisors]
    exact ⟨isPeriodicPt_iff_minimalPeriod_dvd.1 hx', by omega⟩

/-- No state of an even ring has a least period that does not divide `N`. -/
theorem even_perCount_zero (m : ℕ) (he : Even (m + 1)) {d : ℕ} (hd : ¬ d ∣ m + 1) :
    perCount m d = 0 := by
  classical
  unfold perCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x _ h
  apply hd
  rw [← h]
  exact isPeriodicPt_iff_minimalPeriod_dvd.1 (evenRing_returns he x)

/-- **Even rings: the count by least period is the necklace count, for every `N`.** For every `n > 0`
the number of states of least period exactly `n` is `Σ_{x y = n} μ(x) 2^{gcd(y, N)}`. -/
theorem even_perCount_moebius (m : ℕ) (he : Even (m + 1)) {n : ℕ} (hn : 0 < n) :
    (perCount m n : ℤ) =
      ∑ x ∈ n.divisorsAntidiagonal, (ArithmeticFunction.moebius x.1 : ℤ) * 2 ^ Nat.gcd x.2 (m + 1) := by
  have H : ∀ k > 0, ∑ i ∈ k.divisors, (perCount m i : ℤ) = 2 ^ Nat.gcd k (m + 1) := by
    intro k hk
    have := fixCount_sum m hk
    rw [fixCount_eq, even_ring_fix_card m k he] at this
    exact_mod_cast this.symm
  have := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (R := ℤ)
    (f := fun i => (perCount m i : ℤ)) (g := fun k => (2 : ℤ) ^ Nat.gcd k (m + 1))).1 H n hn
  simpa using this.symm

/-- **Necklace count of BOT-191 for even rings.** For `d` dividing `N`, the number of states of least
period exactly `d` is `Σ_{x y = d} μ(x) 2^y`, which is `d · L(d)` with `L(d)` the number of binary
Lyndon words of length `d` (the usual formula, written without the division by `d`). -/
theorem even_necklace (m : ℕ) (he : Even (m + 1)) {d : ℕ} (hd : d ∣ m + 1) :
    (perCount m d : ℤ) =
      ∑ x ∈ d.divisorsAntidiagonal, (ArithmeticFunction.moebius x.1 : ℤ) * 2 ^ x.2 := by
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
  rw [even_perCount_moebius m he hd0]
  apply Finset.sum_congr rfl
  intro x hx
  rw [Nat.mem_divisorsAntidiagonal] at hx
  have h2 : x.2 ∣ m + 1 := (Dvd.intro_left x.1 hx.1).trans hd
  rw [Nat.gcd_eq_left h2]

/-- Odd rings have no state of odd least period. -/
theorem odd_perCount_of_odd (m : ℕ) (ho : Odd (m + 1)) {p : ℕ} (hp : Odd p) : perCount m p = 0 := by
  classical
  have h0 : fixCount m p = 0 := by
    rw [fixCount_eq, odd_ring_fix_card_odd m p ho hp]
  unfold perCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x _ h
  have hfix : ringStep^[p] x = x := isPeriodicPt_iff_minimalPeriod_dvd.2 (h ▸ dvd_refl _)
  unfold fixCount at h0
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
  exact h0 (Finset.mem_univ x) hfix

/-- An odd ring has no state whose least period is `2 e` with `e` not dividing `N`. -/
theorem odd_perCount_zero (m : ℕ) {e : ℕ} (he : ¬ e ∣ m + 1) : perCount m (2 * e) = 0 := by
  classical
  unfold perCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x _ h
  apply he
  have : 2 * e ∣ 2 * (m + 1) := h ▸ isPeriodicPt_iff_minimalPeriod_dvd.1 (ringStep_returns x)
  exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) this

lemma odd_sum_double (m : ℕ) (ho : Odd (m + 1)) {e : ℕ} (he : 0 < e) :
    ∑ d ∈ e.divisors, perCount m (2 * d) = fixCount m (2 * e) := by
  rw [fixCount_sum m (by omega)]
  rw [← Finset.sum_image (f := fun p => perCount m p) (g := fun d => 2 * d)
    (s := e.divisors) (fun a _ b _ h => by simpa using h)]
  apply Finset.sum_subset
  · intro p hp
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hp
    rw [Nat.mem_divisors] at hd ⊢
    exact ⟨Nat.mul_dvd_mul_left 2 hd.1, by omega⟩
  · intro p hp hpn
    by_cases hpo : Odd p
    · exact odd_perCount_of_odd m ho hpo
    · exfalso
      apply hpn
      obtain ⟨d, hd⟩ := Nat.not_odd_iff_even.1 hpo
      rw [Finset.mem_image]
      refine ⟨d, ?_, by omega⟩
      rw [Nat.mem_divisors] at hp ⊢
      refine ⟨?_, by omega⟩
      have : 2 * d ∣ 2 * e := by rw [← two_mul] at hd; rw [← hd]; exact hp.1
      exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) this

/-- **Odd rings: the count by least period, for every `n > 0`.** The number of states of least
period exactly `2 n` is `Σ_{x y = n} μ(x) 2^{gcd(y, N)}`. -/
theorem odd_perCount_moebius (m : ℕ) (ho : Odd (m + 1)) {n : ℕ} (hn : 0 < n) :
    (perCount m (2 * n) : ℤ) =
      ∑ x ∈ n.divisorsAntidiagonal, (ArithmeticFunction.moebius x.1 : ℤ) * 2 ^ Nat.gcd x.2 (m + 1) := by
  have hcop : Nat.Coprime 2 (m + 1) := Nat.coprime_two_left.2 ho
  have H : ∀ k > 0, ∑ i ∈ k.divisors, (perCount m (2 * i) : ℤ) = 2 ^ Nat.gcd k (m + 1) := by
    intro k hk
    have := odd_sum_double m ho hk
    rw [fixCount_eq, odd_ring_fix_card_even m (2 * k) (even_two_mul k),
      Nat.Coprime.gcd_mul_left_cancel k hcop] at this
    exact_mod_cast this
  have := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (R := ℤ)
    (f := fun i => (perCount m (2 * i) : ℤ)) (g := fun k => (2 : ℤ) ^ Nat.gcd k (m + 1))).1 H n hn
  simpa using this.symm

/-- **Necklace count of BOT-191 for odd rings.** For `e` dividing `N`, the number of states of least
period exactly `2 e` is `Σ_{x y = e} μ(x) 2^y`, which is `e · L(e)`. -/
theorem odd_necklace (m : ℕ) (ho : Odd (m + 1)) {e : ℕ} (hd : e ∣ m + 1) :
    (perCount m (2 * e) : ℤ) =
      ∑ x ∈ e.divisorsAntidiagonal, (ArithmeticFunction.moebius x.1 : ℤ) * 2 ^ x.2 := by
  have hd0 : 0 < e := Nat.pos_of_dvd_of_pos hd (by omega)
  rw [odd_perCount_moebius m ho hd0]
  apply Finset.sum_congr rfl
  intro x hx
  rw [Nat.mem_divisorsAntidiagonal] at hx
  have h2 : x.2 ∣ m + 1 := (Dvd.intro_left x.1 hx.1).trans hd
  rw [Nat.gcd_eq_left h2]
end TopDown.Floor.NecklaceCount
