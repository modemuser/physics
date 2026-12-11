import Mathlib
import TopDown.Bridge.SignedCounts

/-!
# The bridge top down: what the amounts level demands of a machine of ones and noughts (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOT-355, BOT-356, BOT-357, BOT-358, BOT-359, BOT-360
**Shows:**
- *Signs.* A reading that adds wire by wire (`rd a`: a nought counts `a false`, a one counts `a true`). `one_kind_cannot_cancel`: if neither kind counts below nothing and a nought counts above it, a bundle holding a nought never reads nothing: two bundles cannot cancel.
- *The share is the square, with no smoothness asked.* `parallelogram_square`: a function on the whole numbers with `g 0 = 0` and `g (n + m) + g (n − m) = 2 g n + 2 g m` is `n² · g 1`.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
- Wires to 8; not run to 16. A reading that sees only which half or which layer a wire came from (not full order): tested with tags in runs 1334 and 1338 (hostile read batch-read-k, 28 Nov): tags that date a wire's last arrival, its last.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Bridge.TopDownRequirements

open TopDown.Bridge.SignedCounts
open TopDown.Floor.MeetingCount (sgn)

/-! ## 1. Signs -/

/-- A reading that adds wire by wire: a nought counts `a false`, a one counts `a true`. -/
def rd (a : Bool → ℤ) (l : List Bool) : ℤ := (l.map a).sum

lemma rd_cons (a : Bool → ℤ) (b : Bool) (l : List Bool) : rd a (b :: l) = a b + rd a l := by
  simp [rd]

lemma rd_nonneg (a : Bool → ℤ) (h0 : 0 ≤ a false) (h1 : 0 ≤ a true) (l : List Bool) :
    0 ≤ rd a l := by
  induction l with
  | nil => simp [rd]
  | cons b l ih => rw [rd_cons]; cases b <;> linarith

/-- **One kind of wire cannot cancel**: if neither a nought nor a one counts below nothing and a
nought counts above it, a bundle that holds a nought never reads nothing. -/
theorem one_kind_cannot_cancel (a : Bool → ℤ) (h0 : 0 < a false) (h1 : 0 ≤ a true)
    (l : List Bool) (hl : false ∈ l) : 0 < rd a l := by
  induction l with
  | nil => simp at hl
  | cons b l ih =>
    rw [rd_cons]
    have hn := rd_nonneg a h0.le h1 l
    cases b with
    | false => linarith
    | true =>
      have : false ∈ l := by simpa using hl
      linarith [ih this]

/-- **If a NOT on every wire is the minus sign, a one counts minus a nought.** -/
theorem not_is_minus_forces (a : Bool → ℤ) (h : ∀ l, rd a (flip l) = - rd a l) :
    a true = - a false := by
  have := h [false]
  simpa [rd, SignedCounts.flip] using this

/-- **Then the reading is noughts minus ones**, up to its unit. -/
theorem reading_forced (a : Bool → ℤ) (h : a true = - a false) (l : List Bool) :
    rd a l = a false * sc l := by
  induction l with
  | nil => simp [rd]
  | cons b l ih =>
    rw [rd_cons, ih, sc_cons]
    cases b <;> simp [sgn, h] <;> ring

/-! ## 2. The share is the square -/

/-- **The parallelogram law on whole numbers forces the square.** -/
theorem parallelogram_square (g : ℤ → ℚ) (h0 : g 0 = 0)
    (par : ∀ n m, g (n + m) + g (n - m) = 2 * g n + 2 * g m) (n : ℤ) :
    g n = (n : ℚ) ^ 2 * g 1 := by
  have even : ∀ m, g (-m) = g m := by
    intro m
    have := par 0 m
    simp only [zero_add, zero_sub, h0] at this
    linarith
  have nat : ∀ j : ℕ, g (j : ℤ) = (j : ℚ) ^ 2 * g 1 ∧ g ((j : ℤ) + 1) = ((j : ℚ) + 1) ^ 2 * g 1 := by
    intro j
    induction j with
    | zero => simp [h0]
    | succ j ih =>
      obtain ⟨ih1, ih2⟩ := ih
      refine ⟨by push_cast; exact ih2, ?_⟩
      have := par ((j : ℤ) + 1) 1
      have e1 : (j : ℤ) + 1 + 1 = ((j + 1 : ℕ) : ℤ) + 1 := by push_cast; ring
      have e2 : (j : ℤ) + 1 - 1 = (j : ℤ) := by ring
      rw [e2, ih1, ih2] at this
      rw [← e1]
      push_cast
      linarith
  obtain ⟨j, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · have := (nat j).1
    simpa using this
  · rw [even]
    have := (nat j).1
    simpa using this

/-- **The share of a whole count is its square over the number of wires.** `s n k` is the share
of a count `n` on a link that has doubled `k` times. If the event of two keeps the shares' sum
and nothing has share nought, then `s n k = n² · s 1 0 / 2^k`. -/
theorem share_is_square (s : ℤ → ℕ → ℚ)
    (kept : ∀ k n m, s n k + s m k = s (n + m) (k + 1) + s (n - m) (k + 1))
    (nothing : ∀ k, s 0 k = 0) (k : ℕ) (n : ℤ) :
    s n k = (n : ℚ) ^ 2 * s 1 0 / 2 ^ k := by
  have half : ∀ k n, s n k = 2 * s n (k + 1) := by
    intro k n
    have := kept k n 0
    simp only [add_zero, sub_zero, nothing] at this
    linarith
  have par : ∀ k n m, s (n + m) k + s (n - m) k = 2 * s n k + 2 * s m k := by
    intro k n m
    have h1 := kept k n m
    have h2 := half k (n + m)
    have h3 := half k (n - m)
    linarith
  have sq : ∀ k n, s n k = (n : ℚ) ^ 2 * s 1 k :=
    fun k n => parallelogram_square (fun n => s n k) (nothing k) (par k) n
  have lev : ∀ k, s 1 k = s 1 0 / 2 ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have := half k 1
      rw [pow_succ]
      field_simp
      rw [ih] at this
      field_simp at this
      linarith
  rw [sq k n, lev k]
  ring

/-! ## 3. Amounts that mix two generations -/

/-- The sum output of the event of two on `a + b√2`, written `(a, b)`: `(x + y)/√2`. -/
def evS (x y : ℚ × ℚ) : ℚ × ℚ := (x.2 + y.2, (x.1 + y.1) / 2)

/-- The difference output: `(x − y)/√2`. -/
def evD (x y : ℚ × ℚ) : ℚ × ℚ := (x.2 - y.2, (x.1 - y.1) / 2)

/-- `a² + 2 b²`: the whole part and the root-two part counted apart. -/
def nrm (x : ℚ × ℚ) : ℚ := x.1 ^ 2 + 2 * x.2 ^ 2

/-- `a · b`: the cross part (the square of `a + b√2` is `nrm + 2√2 · crs`). -/
def crs (x : ℚ × ℚ) : ℚ := x.1 * x.2

theorem mixed_norm_kept (x y : ℚ × ℚ) : nrm (evS x y) + nrm (evD x y) = nrm x + nrm y := by
  simp only [nrm, evS, evD]; ring

/-- **A second kept thing on mixed amounts.** -/
theorem mixed_cross_kept (x y : ℚ × ℚ) : crs (evS x y) + crs (evD x y) = crs x + crs y := by
  simp only [crs, evS, evD]; ring

/-- Every `a² + 2 b² + lam · a b` with `lam² ≤ 8` is never below nothing (and is kept, by the two
theorems above). The square is `lam = 2√2`, its conjugate `lam = −2√2`; they are the two ends. -/
theorem mixed_family_nonneg (lam : ℚ) (h : lam ^ 2 ≤ 8) (x : ℚ × ℚ) :
    0 ≤ nrm x + lam * crs x := by
  simp only [nrm, crs]
  have h1 : 0 ≤ (x.1 + lam * x.2 / 2) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ (8 - lam ^ 2) * x.2 ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  nlinarith [h1, h2]

/-- On a pure amount (one generation only) the cross part is nothing: all the kept shares agree. -/
theorem mixed_pure (x : ℚ × ℚ) (h : x.1 = 0 ∨ x.2 = 0) : crs x = 0 := by
  rcases h with h | h <;> simp [crs, h]

/-! ## 4. A square needs a meeting -/

/-- **On two wires the square of the count is not read wire by wire.** -/
theorem square_needs_meeting :
    ¬ ∃ g1 g2 : Bool → ℤ, ∀ a b, g1 a + g2 b = (sgn a + sgn b) ^ 2 := by
  rintro ⟨g1, g2, h⟩
  have h00 := h false false
  have h11 := h true true
  have h01 := h false true
  have h10 := h true false
  simp [sgn] at h00 h11 h01 h10
  linarith

/-! ## 5. Exclusive outputs -/

/-- **One output of the event of two is nothing exactly when the counts have the same size.** -/
theorem exclusive_iff (A B : List Bool) :
    (sc (A ++ B) = 0 ∨ sc (A ++ flip B) = 0) ↔ |sc A| = |sc B| := by
  rw [event_sum, event_diff, abs_eq_abs]
  constructor
  · rintro (h | h)
    · right; linarith
    · left; linarith
  · rintro (h | h)
    · right; linarith
    · left; linarith

/-- **Counts of the same size: one output nothing, the other of twice the size.** -/
theorem saturated_exclusive (A B : List Bool) (N : ℤ) (hA : |sc A| = N) (hB : |sc B| = N) :
    (sc (A ++ B) = 0 ∧ |sc (A ++ flip B)| = 2 * N) ∨
    (|sc (A ++ B)| = 2 * N ∧ sc (A ++ flip B) = 0) := by
  rw [event_sum, event_diff]
  rcases abs_eq_abs.mp (hA.trans hB.symm) with h | h
  · right
    refine ⟨?_, by linarith⟩
    have : sc A + sc B = 2 * sc A := by linarith
    rw [this, abs_mul, hA]; norm_num
  · left
    refine ⟨by linarith, ?_⟩
    have : sc A - sc B = 2 * sc A := by linarith
    rw [this, abs_mul, hA]; norm_num

/-! ## 6. The place of four by wiring -/

/-- What leaves a place of four on one link: a NOT of what came in on it, joined with the three
others. -/
def out4 (own o1 o2 o3 : List Bool) : List Bool := flip own ++ o1 ++ o2 ++ o3

theorem place_four_count (A B C D : List Bool) :
    sc (out4 A B C D) = (sc A + sc B + sc C + sc D) - 2 * sc A := by
  simp only [out4, sc_append, sc_flip]; ring

theorem place_four_length {n : ℕ} (A B C D : List Bool) (hA : A.length = n) (hB : B.length = n)
    (hC : C.length = n) (hD : D.length = n) : (out4 A B C D).length = 4 * n := by
  simp [out4, flip_length, hA, hB, hC, hD]; omega

/-- **The four squares' sum is four times what came in**, on four times the wires: `sc²/wires`,
summed over the four links, is kept. -/
theorem place_four_squares (A B C D : List Bool) :
    sc (out4 A B C D) ^ 2 + sc (out4 B A C D) ^ 2 + sc (out4 C A B D) ^ 2 +
        sc (out4 D A B C) ^ 2 =
      4 * (sc A ^ 2 + sc B ^ 2 + sc C ^ 2 + sc D ^ 2) := by
  simp only [place_four_count]; ring

/-- **Three alike and one against: everything leaves on the odd one's link.** -/
theorem place_four_odd_one_out (A B C D : List Bool) (N : ℤ) (hA : sc A = N) (hB : sc B = N)
    (hC : sc C = N) (hD : sc D = -N) :
    sc (out4 A B C D) = 0 ∧ sc (out4 B A C D) = 0 ∧ sc (out4 C A B D) = 0 ∧
      sc (out4 D A B C) = 4 * N := by
  simp only [place_four_count, hA, hB, hC, hD]
  refine ⟨by ring, by ring, by ring, by ring⟩

/-! ## 7. A quarter turn needs two bundles -/

theorem no_quarter_turn_on_one : ¬ ∃ j : ℤ, j * j = -1 := by
  rintro ⟨j, h⟩
  nlinarith [mul_self_nonneg j]

/-- **On two bundles the quarter turn is: swap them and put a NOT on one.** The step
`(X, Y) ↦ (a X + b Y, c X + d Y)` on counts, each new bundle being one old bundle bare or
through NOTs, that done twice is the minus sign. -/
theorem quarter_turn_is_swap_and_not (a b c d : ℤ) (hab : |a| + |b| = 1) (hcd : |c| + |d| = 1)
    (h11 : a * a + b * c = -1) (h22 : c * b + d * d = -1) :
    a = 0 ∧ d = 0 ∧ c = -b ∧ (b = 1 ∨ b = -1) := by
  have hb : b ≠ 0 := by
    rintro rfl
    simp at h11
    nlinarith [mul_self_nonneg a]
  have hc : c ≠ 0 := by
    rintro rfl
    simp at h22
    nlinarith [mul_self_nonneg d]
  have hb1 : 1 ≤ |b| := Int.one_le_abs hb
  have hc1 : 1 ≤ |c| := Int.one_le_abs hc
  have ha : a = 0 := abs_nonpos_iff.mp (by linarith [abs_nonneg a])
  have hd : d = 0 := abs_nonpos_iff.mp (by linarith [abs_nonneg d])
  subst ha; subst hd
  simp at hab h11
  refine ⟨rfl, rfl, ?_, ?_⟩
  · rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hab with h | h <;> subst h <;> linarith
  · exact abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hab

/-! ## 8. The doubling forces the event of two -/

lemma two_squares_two (p r : ℤ) (h : p ^ 2 + r ^ 2 = 2) : p ^ 2 = 1 ∧ r ^ 2 = 1 := by
  have hp1 : p ≤ 1 := by
    by_contra hc; rw [not_le] at hc; nlinarith [sq_nonneg r]
  have hp2 : -1 ≤ p := by
    by_contra hc; rw [not_le] at hc; nlinarith [sq_nonneg r]
  have hr1 : r ≤ 1 := by
    by_contra hc; rw [not_le] at hc; nlinarith [sq_nonneg p]
  have hr2 : -1 ≤ r := by
    by_contra hc; rw [not_le] at hc; nlinarith [sq_nonneg p]
  interval_cases p <;> interval_cases r <;> simp_all

/-- **On whole counts one doubling leaves only the sum and the difference.** -/
theorem doubling_forces_event (p q r t : ℤ)
    (h : ∀ x y : ℤ, (p * x + q * y) ^ 2 + (r * x + t * y) ^ 2 = 2 * (x ^ 2 + y ^ 2)) :
    p ^ 2 = 1 ∧ q ^ 2 = 1 ∧ r ^ 2 = 1 ∧ t ^ 2 = 1 ∧ p * q + r * t = 0 := by
  have h10 := h 1 0
  have h01 := h 0 1
  have h11 := h 1 1
  norm_num at h10 h01 h11
  obtain ⟨hp, hr⟩ := two_squares_two p r (by linarith)
  obtain ⟨hq, ht⟩ := two_squares_two q t (by linarith)
  refine ⟨hp, hq, hr, ht, ?_⟩
  nlinarith

/-! ## 9. The meeting from the event's two ports -/

/-- **The pair grid of two bundles is a quarter of what the event's two outputs' squares differ
by.** -/
theorem meeting_is_ports_difference (A B : List Bool) :
    sc (A ++ B) ^ 2 - sc (A ++ flip B) ^ 2 = 4 * sc (grid xor A B) := by
  rw [event_sum, event_diff, grid_xor]; ring

end TopDown.Bridge.TopDownRequirements
