import Mathlib
import TopDown.Rule.TickAsRounds
import TopDown.Rule.FourLinks

/-!
# Do three never meet at once? What events of two can and cannot build (BOT-013) (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOT-351
**Shows:**
- Formalises top-down statements including round1_pairs, round2_pairs, round3_pairs, flip_involutive_free, eight_is_six_rounds, four_is_four_rounds.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Rule.ThreeWayMeeting

open Matrix

/-! ## Part 1: the rounds pair the links, and the rounds counted -/

section Rounds
open TopDown.Rule.TickAsRounds

/-- Flip the first sign of a link: the partner of a link in the first round. -/
def flip1 (s : Link) : Link := (!s.1, s.2)
/-- Partner in the second round. -/
def flip2 (s : Link) : Link := (s.1, !s.2.1, s.2.2)
/-- Partner in the third round. -/
def flip3 (s : Link) : Link := (s.1, s.2.1, !s.2.2)

/-- **Each round pairs every link with exactly one other**: row `s` of the first round has
non-zero entries exactly at `s` and its partner, all of size one. So the round is four events
of two on four disjoint pairs. -/
theorem round1_pairs (s t : Link) :
    (round1 s t ≠ 0 ↔ t = s ∨ t = flip1 s) ∧ (round1 s t) ^ 2 = if t = s ∨ t = flip1 s then 1 else 0 := by
  obtain ⟨a, b, c⟩ := s
  obtain ⟨d, e, f⟩ := t
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;>
    simp [round1, flip1, sgn]

theorem round2_pairs (s t : Link) :
    (round2 s t ≠ 0 ↔ t = s ∨ t = flip2 s) ∧ (round2 s t) ^ 2 = if t = s ∨ t = flip2 s then 1 else 0 := by
  obtain ⟨a, b, c⟩ := s
  obtain ⟨d, e, f⟩ := t
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;>
    simp [round2, flip2, sgn]

theorem round3_pairs (s t : Link) :
    (round3 s t ≠ 0 ↔ t = s ∨ t = flip3 s) ∧ (round3 s t) ^ 2 = if t = s ∨ t = flip3 s then 1 else 0 := by
  obtain ⟨a, b, c⟩ := s
  obtain ⟨d, e, f⟩ := t
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;>
    simp [round3, flip3, sgn]

theorem flip_involutive_free :
    (∀ s : Link, flip1 (flip1 s) = s ∧ flip1 s ≠ s) ∧ (∀ s : Link, flip2 (flip2 s) = s ∧ flip2 s ≠ s) ∧
      ∀ s : Link, flip3 (flip3 s) = s ∧ flip3 s ≠ s := by
  decide

/-- **Eight links: eight times the rule is six rounds (each four events of two on disjoint
pairs) and one sign pattern between them** (`TickAsRounds`, restated with the pairing facts). -/
theorem eight_is_six_rounds :
    (round1 * round2 * round3) * diagonal norSign * (round1 * round2 * round3) = scatter8 :=
  scatter_is_rounds_nor_rounds

end Rounds

/-- **Four links: four times the rule is four rounds** (`FourLinks.field_tick`): round 1 (pairs
13, 24), round 2 (pairs 12, 34), signs (sum keeps, differences flip), round 2, round 1. -/
theorem four_is_four_rounds {A : Type*} [CommRing A] (x : TopDown.Rule.FourLinks.Four A) :
    TopDown.Rule.FourLinks.tick 1 (-1) x =
      (2 * TopDown.Rule.FourLinks.total x - 4 * x.1, 2 * TopDown.Rule.FourLinks.total x - 4 * x.2.1,
        2 * TopDown.Rule.FourLinks.total x - 4 * x.2.2.1, 2 * TopDown.Rule.FourLinks.total x - 4 * x.2.2.2) :=
  TopDown.Rule.FourLinks.field_tick x

/-- **The normalising count**: `r` rounds with `1/√2` on every output multiply by
`(1/√2)^r`; for `r = 2k` that is `1/2^k = 1/n` at `n = 2^k` links. So the whole-number products
above (`4·rule` at four links, four rounds; `8·rule` at eight, six or, in exchange form, four
rounds, a swap of the two sum wires and six NOTs; normalised, `(1/√2)^4` times `FourLinks.twoFoursExchanged` is the rule itself, with no factor two, so `2 log₂ n` rounds is not the least count) are the rule exactly when `r = 2 log₂ n`
(six rounds at eight links), or four rounds with the exchange of sums (`FourLinks`). -/
theorem rounds_scale (k : ℕ) : ((1 : ℝ) / Real.sqrt 2) ^ (2 * k) = 1 / 2 ^ k := by
  have h : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [pow_mul, div_pow, one_pow, h, _root_.one_div_pow]

/-! ## Part 2: which `n` the events of two, swaps and NOTs reach -/

/-- The numbers `(a + b√2)/2^k` with `a`, `b` whole: where every entry of every product of
events (with `1/√2`), swaps and NOTs lives. -/
def Dy (x : ℝ) : Prop := ∃ (a b : ℤ) (k : ℕ), x = (a + b * Real.sqrt 2) / 2 ^ k

private lemma s2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)

lemma Dy_int (m : ℤ) : Dy m := ⟨m, 0, 0, by simp⟩

lemma Dy_zero : Dy 0 := by simpa using Dy_int 0
lemma Dy_one : Dy 1 := by simpa using Dy_int 1

lemma Dy_neg {x : ℝ} (h : Dy x) : Dy (-x) := by
  obtain ⟨a, b, k, rfl⟩ := h
  exact ⟨-a, -b, k, by push_cast; ring⟩

lemma Dy_add {x y : ℝ} (hx : Dy x) (hy : Dy y) : Dy (x + y) := by
  obtain ⟨a, b, k, rfl⟩ := hx
  obtain ⟨c, d, l, rfl⟩ := hy
  refine ⟨a * 2 ^ l + c * 2 ^ k, b * 2 ^ l + d * 2 ^ k, k + l, ?_⟩
  push_cast
  field_simp
  ring

lemma Dy_mul {x y : ℝ} (hx : Dy x) (hy : Dy y) : Dy (x * y) := by
  obtain ⟨a, b, k, rfl⟩ := hx
  obtain ⟨c, d, l, rfl⟩ := hy
  refine ⟨a * c + 2 * b * d, a * d + b * c, k + l, ?_⟩
  push_cast
  rw [div_mul_div_comm, pow_add]
  congr 1
  linear_combination ((b : ℝ) * d) * s2

/-- `1/√2`, the factor on each output of the one event. -/
noncomputable def h2 : ℝ := 1 / Real.sqrt 2

lemma Dy_h2 : Dy h2 := by
  refine ⟨0, 1, 1, ?_⟩
  unfold h2
  have : Real.sqrt 2 ≠ 0 := by positivity
  field_simp
  push_cast
  linear_combination (-1 : ℝ) * s2 + 0 * s2

variable {n : ℕ}

/-- **The one event on wires `i` and `j`** (`i ≠ j` is asked where it is used): sum and
difference of the two, each with `1/√2`; the other wires untouched. -/
noncomputable def meetM (i j : Fin n) : Matrix (Fin n) (Fin n) ℝ := fun a b =>
  if a = i ∧ b = i then h2 else if a = i ∧ b = j then h2 else if a = j ∧ b = i then h2
  else if a = j ∧ b = j then -h2 else if a = b then 1 else 0

/-- A NOT: a minus on wire `i`. -/
def notM (i : Fin n) : Matrix (Fin n) (Fin n) ℝ := diagonal fun a => if a = i then -1 else 1

/-- A swap (any permutation of the wires). -/
def permM (σ : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) ℝ := fun a b => if σ a = b then 1 else 0

/-- **Everything built from events of two, NOTs and swaps** (products of them). -/
inductive Reach (n : ℕ) : Matrix (Fin n) (Fin n) ℝ → Prop
  | one : Reach n 1
  | event (i j : Fin n) : i ≠ j → Reach n (meetM i j)
  | not (i : Fin n) : Reach n (notM i)
  | perm (σ : Equiv.Perm (Fin n)) : Reach n (permM σ)
  | mul {M N : Matrix (Fin n) (Fin n) ℝ} : Reach n M → Reach n N → Reach n (M * N)

/-- **Every entry of every reached matrix is `(a + b√2)/2^k`.** -/
theorem reach_entries {M : Matrix (Fin n) (Fin n) ℝ} (hM : Reach n M) (a b : Fin n) : Dy (M a b) := by
  induction hM generalizing a b with
  | one => rw [Matrix.one_apply]; split_ifs <;> [exact Dy_one; exact Dy_zero]
  | event i j _ =>
    unfold meetM
    split_ifs
    · exact Dy_h2
    · exact Dy_h2
    · exact Dy_h2
    · exact Dy_neg Dy_h2
    · exact Dy_one
    · exact Dy_zero
  | not i =>
    unfold notM
    rw [Matrix.diagonal_apply]
    split_ifs <;> first | exact Dy_neg Dy_one | exact Dy_one | exact Dy_zero
  | perm σ =>
    unfold permM
    split_ifs
    · exact Dy_one
    · exact Dy_zero
  | mul _ _ ih1 ih2 =>
    rw [Matrix.mul_apply]
    exact Finset.sum_induction _ Dy (fun _ _ => Dy_add) Dy_zero
      (fun c _ => Dy_mul (ih1 a c) (ih2 c b))

/-- If `2/m` is of the form `(a + b√2)/2^k` then `m` is a power of two (`m ≥ 1`). -/
theorem dy_two_div_power {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : Dy x) (hxm : x = 2 / (m : ℝ)) :
    ∃ j : ℕ, m = 2 ^ j := by
  obtain ⟨a, b, k, hab⟩ := hx
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  have hk0 : ((2 : ℝ) ^ k) ≠ 0 := by positivity
  have hab' := hab
  rw [hxm, div_eq_div_iff hm0 hk0] at hab'
  by_cases hb : b = 0
  · subst hb
    have key : (2 : ℝ) * 2 ^ k = a * m := by simpa using hab'
    have key' : (2 : ℤ) ^ (k + 1) = a * m := by
      have : ((2 : ℤ) ^ (k + 1) : ℝ) = (a * m : ℤ) := by push_cast; rw [pow_succ]; linarith
      exact_mod_cast this
    have hd : (m : ℤ) ∣ (2 : ℤ) ^ (k + 1) := ⟨a, by rw [key']; ring⟩
    have hd' : m ∣ 2 ^ (k + 1) := by exact_mod_cast hd
    obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hd'
    exact ⟨j, hj⟩
  · exfalso
    have hbr : (b : ℝ) ≠ 0 := by exact_mod_cast hb
    apply irrational_sqrt_two
    refine ⟨((2 * 2 ^ k / m - a) / b : ℚ), ?_⟩
    push_cast
    rw [div_eq_iff hbr]
    have e : (2 : ℝ) * 2 ^ k / m = (a + b * Real.sqrt 2) := by
      rw [div_eq_iff hm0]; linarith
    linarith

/-- **An alike, mixing rule that keeps squares:** with the own link counted separately,
`a + b` on the diagonal and `b` elsewhere (`a·1 + b·J`). If its rows have length one and are
at right angles to each other, and `b ≠ 0`, then `n·b = ±2`: it is `±` the rule
`(2/n)·(sum) − (own)` (`a = −n b/2`). -/
theorem alike_orthogonal {a b : ℝ} {m : ℕ} (hm : 2 ≤ m) (hb : b ≠ 0)
    (h1 : (a + b) ^ 2 + ((m : ℝ) - 1) * b ^ 2 = 1) (h2 : 2 * (a + b) * b + ((m : ℝ) - 2) * b ^ 2 = 0) :
    a = -(m : ℝ) * b / 2 ∧ ((m : ℝ) * b) ^ 2 = 4 := by
  have ha : a = -(m : ℝ) * b / 2 := by
    have : b * (2 * (a + b) + ((m : ℝ) - 2) * b) = 0 := by linarith
    have h3 := (mul_eq_zero.1 this).resolve_left hb
    linarith
  refine ⟨ha, ?_⟩
  subst ha
  have : ((m : ℝ) * b) ^ 2 = 4 := by nlinarith
  exact this

/-- **Three, five, six, seven links and every other non-power of two are out**: if a reached
matrix (events of two, swaps, NOTs) has an off-diagonal entry `±2/m`, then `m` is a power of two
(`m ≥ 1`). -/
theorem reach_alike_power_of_two {m : ℕ} (hm : 2 ≤ m) {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : Reach m M) (i j : Fin m) (hij : i ≠ j)
    (hent : M i j = 2 / (m : ℝ) ∨ M i j = -(2 / (m : ℝ))) : ∃ k : ℕ, m = 2 ^ k := by
  have hd := reach_entries hM i j
  rcases hent with h | h
  · exact dy_two_div_power (by omega) hd h
  · exact dy_two_div_power (by omega) (by simpa using Dy_neg hd) (by linarith)

/-- **Any alike, mixing rule that keeps squares and is built from events of two, NOTs and
swaps has a power of two for its number of links.** `M` has `b` off the diagonal (alike), rows of
length one at right angles (`h1`, `h2`), `b ≠ 0` (it mixes). -/
theorem alike_reach_power_of_two {a b : ℝ} {m : ℕ} (hm : 2 ≤ m) (hb : b ≠ 0)
    (h1 : (a + b) ^ 2 + ((m : ℝ) - 1) * b ^ 2 = 1)
    (h2 : 2 * (a + b) * b + ((m : ℝ) - 2) * b ^ 2 = 0)
    {M : Matrix (Fin m) (Fin m) ℝ} (hM : Reach m M) (hMe : ∀ i j, i ≠ j → M i j = b) :
    ∃ k : ℕ, m = 2 ^ k := by
  obtain ⟨_, hq⟩ := alike_orthogonal hm hb h1 h2
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  have hfac : ((m : ℝ) * b - 2) * ((m : ℝ) * b + 2) = 0 := by nlinarith
  have h0 : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  refine reach_alike_power_of_two hm hM _ _ h0 ?_
  rw [hMe _ _ h0]
  rcases mul_eq_zero.1 hfac with h | h
  · left; field_simp; linarith
  · right; field_simp; linarith

/-- **The rule on `m` links**: `(2/m)·(sum) − (own)`. -/
noncomputable def ruleM (m : ℕ) : Matrix (Fin m) (Fin m) ℝ := fun a b =>
  2 / (m : ℝ) - if a = b then 1 else 0

/-- **The rule itself is reached only at a power of two** (`m ≥ 2`). -/
theorem three_is_out {m : ℕ} (hm : 2 ≤ m) (hr : Reach m (ruleM m)) : ∃ k : ℕ, m = 2 ^ k := by
  have h0 : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  exact reach_alike_power_of_two hm hr _ _ h0 (Or.inl (by simp [ruleM, h0]))

theorem three_links_out : ¬ Reach 3 (ruleM 3) := by
  intro h
  obtain ⟨k, hk⟩ := three_is_out (by norm_num) h
  have : (3 : ℕ) ∣ 2 ^ k := by rw [← hk]
  have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three this
  omega

theorem five_links_out : ¬ Reach 5 (ruleM 5) := by
  intro h
  obtain ⟨k, hk⟩ := three_is_out (by norm_num) h
  have : (5 : ℕ) ∣ 2 ^ k := by rw [← hk]
  have := Nat.Prime.dvd_of_dvd_pow (by norm_num : Nat.Prime 5) this
  omega

theorem six_links_out : ¬ Reach 6 (ruleM 6) := by
  intro h
  obtain ⟨k, hk⟩ := three_is_out (by norm_num) h
  have : (3 : ℕ) ∣ 2 ^ k := by rw [← hk]; norm_num
  have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three this
  omega

/-! ## Part 2b: every power of two is reached by the Walsh rounds (whole-number form) -/

section Walsh
open TopDown.Rule.TickAsRounds

/-- The Walsh matrix of `k` rounds of sum-and-difference, one for each of `k` signs, in
whole numbers: the product of the `k` commuting rounds has this entry (a tensor product; for
`k = 3` it is `round1 * round2 * round3` of `TickAsRounds`). -/
def walsh (k : ℕ) : Matrix (Fin k → Bool) (Fin k → Bool) ℤ := fun s t => ∏ i, sgn (s i) (t i)

lemma sgn_sq (a c : Bool) : (∑ x : Bool, sgn a x * sgn x c) = if a = c then 2 else 0 := by
  cases a <;> cases c <;> simp [sgn]

/-- Twice-applied Walsh matrix is `2^k` times the identity. -/
theorem walsh_sq (k : ℕ) (s u : Fin k → Bool) :
    (walsh k * walsh k) s u = if s = u then (2 ^ k : ℤ) else 0 := by
  rw [Matrix.mul_apply]
  simp only [walsh]
  have : ∑ t : Fin k → Bool, (∏ i, sgn (s i) (t i)) * ∏ i, sgn (t i) (u i) =
      ∏ i, ∑ x : Bool, sgn (s i) x * sgn x (u i) := by
    symm
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    exact Finset.sum_congr rfl fun t _ => by rw [Finset.prod_mul_distrib]
  rw [this]
  rw [Finset.prod_congr rfl (fun i _ => sgn_sq (s i) (u i)), Finset.prod_ite_zero]
  by_cases h : s = u
  · subst h; simp
  · have : ¬ ∀ i, s i = u i := fun H => h (funext H)
    simp [this, h]

lemma walsh_zero_right (k : ℕ) (s : Fin k → Bool) : walsh k s (fun _ => false) = 1 := by
  simp [walsh, sgn]

lemma walsh_zero_left (k : ℕ) (u : Fin k → Bool) : walsh k (fun _ => false) u = 1 := by
  simp [walsh, sgn]

/-- **Walsh, NOR of `k` signs, Walsh is `2·J − 2^k·1`**: `2^k` times the rule on `n = 2^k`
links, in whole numbers. -/
theorem walsh_rule (k : ℕ) :
    walsh k * diagonal (fun t : Fin k → Bool => if t = fun _ => false then (1 : ℤ) else -1) * walsh k =
      fun s u => 2 - if s = u then (2 ^ k : ℤ) else 0 := by
  ext s u
  have hsq := walsh_sq k s u
  rw [Matrix.mul_apply] at hsq
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal]
  have e : ∀ t : Fin k → Bool,
      walsh k s t * (if t = fun _ => false then (1 : ℤ) else -1) * walsh k t u =
        2 * (if t = fun _ => false then walsh k s t * walsh k t u else 0) - walsh k s t * walsh k t u := by
    intro t
    by_cases h : t = fun _ => false <;> simp [h] <;> ring
  simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hsq, Finset.sum_ite_eq' Finset.univ (fun _ => false)]
  simp [walsh_zero_right, walsh_zero_left]

end Walsh

end TopDown.Rule.ThreeWayMeeting
