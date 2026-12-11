import Mathlib
import TopDown.Rule.ThreeWayMeeting

/-!
# No meeting of three in whole numbers (BOT-013, BOT-352; P3) (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOT-397
**Shows:**
- `n = 2` (`two_classification`): the solutions are exactly `[[s, s u], [t, -t u]]` with `s, t, u = ±1`: the sum and the difference, up to NOTs and the order. (No "alike" asked: with a zero entry the square 2 is not a sum of two whole squares one of which is nought.)
- `n = 3` (`no_meeting_three`): there is no whole `3 × 3` matrix with `Mᵀ M = 3`, alike or not.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Rule.NoMeetingOfThree

open Matrix

/-- `M` multiplies the sum of squares by the number of wires: `Mᵀ M = n · 1`. -/
def Meets {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℤ) : Prop :=
  Mᵀ * M = (Fintype.card ι : ℤ) • (1 : Matrix ι ι ℤ)

/-- Every output reads every input. -/
def Alike {ι : Type*} (M : Matrix ι ι ℤ) : Prop := ∀ i j, M i j ≠ 0

/-- Copies and NOTs: every entry is `1` or `-1`. -/
def Signs {ι : Type*} (M : Matrix ι ι ℤ) : Prop := ∀ i j, M i j = 1 ∨ M i j = -1

lemma col_dot {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℤ} (h : Meets M) (j k : ι) :
    ∑ i, M i j * M i k = if j = k then (Fintype.card ι : ℤ) else 0 := by
  have := congrFun (congrFun h j) k
  simpa [Matrix.mul_apply, Matrix.one_apply] using this

lemma signs_alike {ι : Type*} {M : Matrix ι ι ℤ} (h : Signs M) : Alike M := by
  intro i j; rcases h i j with h | h <;> rw [h] <;> norm_num

/-! ## 1. Two wires -/

lemma sq2 {a b : ℤ} (h : a ^ 2 + b ^ 2 = 2) : (a = 1 ∨ a = -1) ∧ (b = 1 ∨ b = -1) := by
  have ha : -1 ≤ a ∧ a ≤ 1 := by constructor <;> nlinarith
  have hb : -1 ≤ b ∧ b ≤ 1 := by constructor <;> nlinarith
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hb1, hb2⟩ := hb
  interval_cases a <;> interval_cases b <;> simp_all

/-- **Two wires: exactly the event of two.** The whole matrices with `Mᵀ M = 2` are the eight
`[[s, s u], [t, -t u]]`, `s, t, u = ±1`. -/
theorem two_classification (M : Matrix (Fin 2) (Fin 2) ℤ) :
    Meets M ↔ ∃ s t u : ℤ, (s = 1 ∨ s = -1) ∧ (t = 1 ∨ t = -1) ∧ (u = 1 ∨ u = -1) ∧
      M = !![s, s * u; t, -(t * u)] := by
  constructor
  · intro h
    obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, M = !![a, b; c, d] := ⟨_, _, _, _, Matrix.eta_fin_two M⟩
    have h00 := col_dot h 0 0
    have h11 := col_dot h 1 1
    have h01 := col_dot h 0 1
    simp [Fin.sum_univ_two] at h00 h11 h01
    obtain ⟨ha, hc⟩ := sq2 (a := a) (b := c) (by nlinarith)
    obtain ⟨hb, hd⟩ := sq2 (a := b) (b := d) (by nlinarith)
    refine ⟨a, c, a * b, ha, hc, ?_, ?_⟩
    · rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp
    · rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
        rcases hd with rfl | rfl <;> simp_all
  · rintro ⟨s, t, u, hs, ht, hu, rfl⟩
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> rcases hu with rfl | rfl <;>
      (ext i j; fin_cases i <;> fin_cases j <;> simp [Meets, Matrix.mul_apply, Fin.sum_univ_two])

/-! ## 2. Three wires -/

lemma sq3 {a b c : ℤ} (h : a ^ 2 + b ^ 2 + c ^ 2 = 3) :
    (a = 1 ∨ a = -1) ∧ (b = 1 ∨ b = -1) ∧ (c = 1 ∨ c = -1) := by
  have ha : -1 ≤ a ∧ a ≤ 1 := by constructor <;> nlinarith [sq_nonneg b, sq_nonneg c]
  have hb : -1 ≤ b ∧ b ≤ 1 := by constructor <;> nlinarith [sq_nonneg a, sq_nonneg c]
  have hc : -1 ≤ c ∧ c ≤ 1 := by constructor <;> nlinarith [sq_nonneg a, sq_nonneg b]
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hb1, hb2⟩ := hb
  obtain ⟨hc1, hc2⟩ := hc
  interval_cases a <;> interval_cases b <;> interval_cases c <;> simp_all

/-- **No meeting of three.** There is no whole `3 × 3` matrix with `Mᵀ M = 3`. Parity: every
column is `(±1, ±1, ±1)`, and two such columns have an odd dot product. -/
theorem no_meeting_three (M : Matrix (Fin 3) (Fin 3) ℤ) : ¬ Meets M := by
  intro h
  have h00 := col_dot h 0 0
  have h11 := col_dot h 1 1
  have h01 := col_dot h 0 1
  simp [Fin.sum_univ_three] at h00 h11 h01
  obtain ⟨a0, a1, a2⟩ := sq3 (a := M 0 0) (b := M 1 0) (c := M 2 0) (by nlinarith)
  obtain ⟨b0, b1, b2⟩ := sq3 (a := M 0 1) (b := M 1 1) (c := M 2 1) (by nlinarith)
  rcases a0 with h0 | h0 <;> rcases a1 with h1 | h1 <;> rcases a2 with h2 | h2 <;>
  rcases b0 with g0 | g0 <;> rcases b1 with g1 | g1 <;> rcases b2 with g2 | g2 <;>
  simp_all

/-- **Odd `n` needs a square.** If `Mᵀ M = n` with `n` odd, then `n = e²`: `det² = nⁿ`. -/
theorem no_meeting_odd_nonsquare {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℤ}
    (h : Meets M) (hodd : Odd (Fintype.card ι)) : ∃ e : ℤ, (Fintype.card ι : ℤ) = e ^ 2 := by
  obtain ⟨m, hm⟩ := hodd
  set n : ℤ := (Fintype.card ι : ℤ) with hn
  have hdet : (M.det) ^ 2 = n ^ (Fintype.card ι) := by
    have := congrArg Matrix.det h
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul, Matrix.det_one, mul_one] at this
    rw [sq]; exact this
  have hn0 : n ≠ 0 := by rw [hn]; omega
  have hexp : n ^ (Fintype.card ι) = (n ^ m) ^ 2 * n := by
    rw [hm, ← pow_mul, ← pow_succ]; congr 1; ring
  have hne : n ^ m ≠ 0 := pow_ne_zero _ hn0
  have hdvd : (n ^ m) ^ 2 ∣ M.det ^ 2 := by rw [hdet, hexp]; exact Dvd.intro _ rfl
  obtain ⟨e, he⟩ := (Int.pow_dvd_pow_iff (by norm_num : (2 : ℕ) ≠ 0)).1 hdvd
  refine ⟨e, ?_⟩
  have h2 : (n ^ m) ^ 2 * n = (n ^ m) ^ 2 * e ^ 2 := by
    rw [← hexp, ← hdet, he]; ring
  exact mul_left_cancel₀ (pow_ne_zero 2 hne) h2

theorem no_meeting_five (M : Matrix (Fin 5) (Fin 5) ℤ) : ¬ Meets M := by
  intro h
  obtain ⟨e, he⟩ := no_meeting_odd_nonsquare h ⟨2, by simp⟩
  simp at he
  have : e ^ 2 = 5 := he.symm
  have h1 : e.natAbs ^ 2 = 5 := by
    have := congrArg Int.natAbs this; simpa [Int.natAbs_pow] using this
  have : e.natAbs ≤ 2 := by nlinarith
  interval_cases (e.natAbs) <;> omega

theorem no_meeting_seven (M : Matrix (Fin 7) (Fin 7) ℤ) : ¬ Meets M := by
  intro h
  obtain ⟨e, he⟩ := no_meeting_odd_nonsquare h ⟨3, by simp⟩
  simp at he
  have : e ^ 2 = 7 := he.symm
  have h1 : e.natAbs ^ 2 = 7 := by
    have := congrArg Int.natAbs this; simpa [Int.natAbs_pow] using this
  have : e.natAbs ≤ 3 := by nlinarith
  interval_cases (e.natAbs) <;> omega

/-! ## 3. All entries `±1`: Hadamard -/

/-- **Odd above one is impossible** (parity). -/
theorem hadamard_odd {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℤ}
    (hs : Signs M) (h : Meets M) (h2 : 2 ≤ Fintype.card ι) : Even (Fintype.card ι) := by
  obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card ι)
  have hd := col_dot h a b
  rw [if_neg hab] at hd
  have each : ∀ i, (2 : ℤ) ∣ M i a * M i b - 1 := by
    intro i
    rcases hs i a with h1 | h1 <;> rcases hs i b with h2 | h2 <;> rw [h1, h2] <;> norm_num
  have hdv : (2 : ℤ) ∣ ∑ i, (M i a * M i b - 1) := Finset.dvd_sum fun i _ => each i
  rw [Finset.sum_sub_distrib, hd] at hdv
  simp at hdv
  have : (2 : ℤ) ∣ (Fintype.card ι : ℤ) := by simpa using hdv
  exact even_iff_two_dvd.2 (by exact_mod_cast this)

lemma three_cols {a b c : ℤ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) (hc : c = 1 ∨ c = -1) :
    (4 : ℤ) ∣ (1 + a * b) * (1 + a * c) ∧ (a * b) * (a * c) = b * c := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> norm_num

/-- **Hadamard: four divides `n` from three columns.** With all entries `±1` and `n ≥ 3`,
`∑ (1 + x)(1 + y) = n` (`x, y` the products of column `a` with columns `b`, `c`), and every term is
`0` or `4`. This excludes `n ≡ 2 mod 4` above 2 and every odd `n` above 1. -/
theorem hadamard_four_dvd {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℤ}
    (hs : Signs M) (h : Meets M) (h3 : 3 ≤ Fintype.card ι) : 4 ∣ Fintype.card ι := by
  obtain ⟨a, b, c, hab, hac, hbc⟩ := Fintype.two_lt_card_iff.1 (by omega : 2 < Fintype.card ι)
  have dab := col_dot h a b
  have dac := col_dot h a c
  have dbc := col_dot h b c
  rw [if_neg hab] at dab
  rw [if_neg hac] at dac
  rw [if_neg hbc] at dbc
  have key : ∀ i, (1 + M i a * M i b) * (1 + M i a * M i c) =
      1 + M i a * M i b + M i a * M i c + M i b * M i c := by
    intro i
    have := (three_cols (hs i a) (hs i b) (hs i c)).2
    nlinarith [this]
  have hsum : ∑ i, (1 + M i a * M i b) * (1 + M i a * M i c) = (Fintype.card ι : ℤ) := by
    simp only [key, Finset.sum_add_distrib, dab, dac, dbc]
    simp
  have hdv : (4 : ℤ) ∣ ∑ i, (1 + M i a * M i b) * (1 + M i a * M i c) :=
    Finset.dvd_sum fun i _ => (three_cols (hs i a) (hs i b) (hs i c)).1
  rw [hsum] at hdv
  exact_mod_cast hdv

/-- **Hadamard orders.** Whole `±1` matrices with `Mᵀ M = n` exist only for `n = 1`, `2`, or `4 ∣ n`
(textbook: and conjecturally every multiple of 4). -/
theorem hadamard_order {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℤ}
    (hs : Signs M) (h : Meets M) :
    Fintype.card ι = 0 ∨ Fintype.card ι = 1 ∨ Fintype.card ι = 2 ∨ 4 ∣ Fintype.card ι := by
  by_cases h3 : 3 ≤ Fintype.card ι
  · exact Or.inr (Or.inr (Or.inr (hadamard_four_dvd hs h h3)))
  · omega

/-- In particular no `±1` meeting of three. -/
theorem no_signs_three (M : Matrix (Fin 3) (Fin 3) ℤ) (hs : Signs M) : ¬ Meets M := by
  intro h
  have := hadamard_four_dvd hs h (by simp)
  simp at this

/-! ## Existence at the powers of two, and at twelve -/

section Walsh
open TopDown.Rule.ThreeWayMeeting TopDown.Rule.TickAsRounds

lemma sgn_pm (a b : Bool) : sgn a b = 1 ∨ sgn a b = -1 := by
  cases a <;> cases b <;> simp [sgn]

lemma sgn_comm (a b : Bool) : sgn a b = sgn b a := by
  cases a <;> cases b <;> simp [sgn]

theorem walsh_signs (k : ℕ) : Signs (walsh k) := by
  intro s t
  simp only [walsh]
  refine Finset.prod_induction _ (fun x : ℤ => x = 1 ∨ x = -1) ?_ (Or.inl rfl) ?_
  · rintro x y (rfl | rfl) (rfl | rfl) <;> simp
  · intro i _; exact sgn_pm _ _

theorem walsh_symm (k : ℕ) : (walsh k)ᵀ = walsh k := by
  ext s t
  simp [walsh, Matrix.transpose_apply, sgn_comm]

/-- **Meetings of `2^k` wires exist:** the Walsh matrix of `k` rounds of events of two. -/
theorem walsh_meets (k : ℕ) : Meets (walsh k) := by
  unfold Meets
  rw [walsh_symm]
  ext s u
  rw [walsh_sq]
  simp [Matrix.one_apply, Fintype.card_fun]

theorem walsh_alike (k : ℕ) : Alike (walsh k) := signs_alike (walsh_signs k)

/-- Four wires and eight wires. -/
theorem four_meets : Meets (walsh 2) ∧ Signs (walsh 2) := ⟨walsh_meets 2, walsh_signs 2⟩
theorem eight_meets : Meets (walsh 3) ∧ Signs (walsh 3) := ⟨walsh_meets 3, walsh_signs 3⟩

/-- The three signs of a link as a function on `Fin 3`. -/
def toF (s : Link) : Fin 3 → Bool := ![s.1, s.2.1, s.2.2]

/-- **The eight is the three rounds of `TickAsRounds`:** `round1 · round2 · round3` has the entries of
`walsh 3`. -/
theorem walsh_three_is_rounds (s t : Link) :
    (round1 * round2 * round3) s t = walsh 3 (toF s) (toF t) := by
  revert s t
  decide

end Walsh

/-- **Twelve wires:** a `12 × 12` matrix of `±1` with `Mᵀ M = 12` (Paley, `q = 11`; computed by
`decide`). Twelve is not a power of two. -/
def paley12 : Matrix (Fin 12) (Fin 12) ℤ := !![
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1;
  -1, 1, 1, -1, 1, 1, 1, -1, -1, -1, 1, -1;
  -1, -1, 1, 1, -1, 1, 1, 1, -1, -1, -1, 1;
  -1, 1, -1, 1, 1, -1, 1, 1, 1, -1, -1, -1;
  -1, -1, 1, -1, 1, 1, -1, 1, 1, 1, -1, -1;
  -1, -1, -1, 1, -1, 1, 1, -1, 1, 1, 1, -1;
  -1, -1, -1, -1, 1, -1, 1, 1, -1, 1, 1, 1;
  -1, 1, -1, -1, -1, 1, -1, 1, 1, -1, 1, 1;
  -1, 1, 1, -1, -1, -1, 1, -1, 1, 1, -1, 1;
  -1, 1, 1, 1, -1, -1, -1, 1, -1, 1, 1, -1;
  -1, -1, 1, 1, 1, -1, -1, -1, 1, -1, 1, 1;
  -1, 1, -1, 1, 1, 1, -1, -1, -1, 1, -1, 1]

theorem paley_twelve : Meets paley12 ∧ Signs paley12 := by
  constructor
  · unfold Meets; decide +kernel
  · intro i j; fin_cases i <;> fin_cases j <;> simp [paley12]

/-! ## 4. The three-link rule is a meeting of nine, not of three -/

/-- `3 ·` the three-link scattering rule `2/3 J − 1`: whole, alike, and `Mᵀ M = 9`. -/
def threeRuleScaled : Matrix (Fin 3) (Fin 3) ℤ := !![-1, 2, 2; 2, -1, 2; 2, 2, -1]

theorem three_rule_scaled :
    threeRuleScaledᵀ * threeRuleScaled = (9 : ℤ) • (1 : Matrix (Fin 3) (Fin 3) ℤ) ∧
      Alike threeRuleScaled := by
  constructor
  · decide +kernel
  · intro i j; fin_cases i <;> fin_cases j <;> simp [threeRuleScaled]

end TopDown.Rule.NoMeetingOfThree
