import Physics.Billiard.MirrorLadder
import Mathlib

/-!
# A_m partition cutoff, universal all-rung level-1 lockout, and K_10 sigma_4 orbit weights

**Records:** CRY-272, CRY-312
**Shows:**
- §1 Universal `A_m` Partition Cutoff Theorem (`CRY-304`, `run 1525`): `partQ_ge_sum_sq_add`, `partQ_ge_len_mul_succ`, `qA_eq_sq_sum_diffTail`, `antidom_to_validPart`, `validPart_sum_le_six`, `no_partition_six_shells`, `antidom_locked_six_shells`.
- §2 Universal all-rung level-1 and `L < d_1` obstructions (`CRY-302`, `CRY-304`, Hostile Read E1): `level_lt_d1_s11_obstruction`, `level1_antidominant_locked_all_m`, `level1_u0_impossible`, `m4_E1_disconnected_closure`.
- §3 Fundamental chamber `K_10`, `W10 = -C10^{-1}`, and exact `sigma_4(m)` mass identity (`CRY-302`, `CRY-304`, `CRY-306`): `C10_mul_W10`, `W10 corner norms`, `W10_dual_basis`, `nrm_W10_eq`, `orbitsK10_42_certified`, `nonprim_enter_E12`.
**Does not show:**
- Bourbaki `E10` Cartan matrix `C10`, extended ladder `E_(10+m) = E10 + A_m`, and the finite ADE Weyl-group orders `|W(A_n)|, |W(D_n)|, |W(E_6)|, |W(E_7)|, |W(E_8)|` used for parabolic stabilizers `W_J`. **Textbook vs model's own.**
- Textbook: Kac-Moody real-root positive-pairing descent and connected support, finite parabolic stabilizer orders `|W_J|`, fundamental coweight cone `K_10 = {W10 * a : a >= 0}`, and the Smith-Minkowski-Siegel `sigma_4(m)` mass scaling on `II_{9,1}`.
- model's own: universal `A_m` Partition Cutoff Theorem `(sum d_j)^2 + sum d_j^2 = 2*m_web + 2` locking all six zero-partition shells `m_web in {1, 4, 7, 13, 19, 25}` out of `A_s`-antidominant lifts across EVERY rung `s` to infinity; universal all-rung `L < d_1` and level-1 (`L = 1`) obstructions across EVERY `m >= 1`.
**Rests on:** none (mathematics only)
-/

namespace Physics.Billiard.LevelOneLockout

open Physics.E8.Storeys Matrix Physics.Billiard.Ten Physics.Billiard.WebMotion Physics.Billiard.MirrorLadder

/-! ## §1 Universal `A_m` Partition Cutoff Theorem (`CRY-304`) -/

/-- Partition quadratic norm `(sum d_j)^2 + sum d_j^2` for an integer partition `d`. -/
def partQ (d : List ℕ) : ℕ :=
  d.sum ^ 2 + (d.map (fun x => x * x)).sum

/-- A valid integer partition: nonempty, all parts `>= 1`, non-increasing (`d_1 >= d_2 >= ...`). -/
def isValidPart (d : List ℕ) : Prop :=
  d ≠ [] ∧ (∀ x ∈ d, 1 ≤ x) ∧ d.Pairwise (· ≥ ·)

theorem sum_le_sum_sq (d : List ℕ) : d.sum ≤ (d.map (fun x => x * x)).sum := by
  induction d with
  | nil => simp
  | cons a t ih =>
    simp only [List.sum_cons, List.map_cons]
    have ha : a ≤ a * a := Nat.le_mul_self a
    omega

theorem len_le_sum {d : List ℕ} (h : ∀ x ∈ d, 1 ≤ x) : d.length ≤ d.sum := by
  induction d with
  | nil => simp
  | cons a t ih =>
    simp only [List.length_cons, List.sum_cons]
    have ha : 1 ≤ a := h a (List.mem_cons_self ..)
    have ht : t.length ≤ t.sum := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    omega

theorem partQ_ge_sum_sq_add (d : List ℕ) : d.sum ^ 2 + d.sum ≤ partQ d := by
  unfold partQ
  have h := sum_le_sum_sq d
  omega

theorem partQ_ge_len_mul_succ {d : List ℕ} (h : ∀ x ∈ d, 1 ≤ x) :
    d.length * (d.length + 1) ≤ partQ d := by
  have hl : d.length ≤ d.sum := len_le_sum h
  have hq : d.sum ^ 2 + d.sum ≤ partQ d := partQ_ge_sum_sq_add d
  have hsq : d.length * d.length ≤ d.sum ^ 2 := by
    rw [sq]; exact Nat.mul_le_mul hl hl
  nlinarith

/-- Forward difference sequence `d_j = k_j - k_{j+1}` (with `d_s = k_s`) of an `A_{s+1}` tail `k`. -/
def diffTail (s : ℕ) (k : Fin (s + 1) → ℤ) (i : Fin (s + 1)) : ℤ :=
  if h : i.val < s then k i - k ⟨i.val + 1, by omega⟩ else k (Fin.last s)

theorem diffTail_zero_succ (s : ℕ) (k : Fin (s + 2) → ℤ) :
    diffTail (s + 1) k 0 = k 0 - k 1 := by
  simp [diffTail]

theorem diffTail_succ (s : ℕ) (k : Fin (s + 2) → ℤ) (i : Fin (s + 1)) :
    diffTail (s + 1) k i.succ = diffTail s (Fin.tail k) i := by
  unfold diffTail
  by_cases hi : i.val < s
  · have hi' : i.succ.val < s + 1 := by simp; omega
    simp only [hi, hi', dite_true]
    rfl
  · have hi' : ¬ i.succ.val < s + 1 := by simp; omega
    simp only [hi, hi', dite_false]
    rfl

theorem diffTail_last (s : ℕ) (k : Fin (s + 1) → ℤ) :
    diffTail s k (Fin.last s) = k (Fin.last s) := by
  simp [diffTail, Fin.last]

theorem diffTail_head_eq (s : ℕ) (k : Fin (s + 1) → ℤ) :
    diffTail s k 0 = k 0 - kSecond k := by
  cases s with
  | zero => simp [diffTail, kSecond, Fin.last]
  | succ s' => simp [diffTail, kSecond]

theorem k0_eq_sum_diffTail : ∀ (s : ℕ) (k : Fin (s + 1) → ℤ),
    k 0 = ∑ i : Fin (s + 1), diffTail s k i
  | 0, k => by simp [diffTail, Fin.last]
  | s + 1, k => by
    rw [Fin.sum_univ_succ, diffTail_zero_succ]
    simp_rw [diffTail_succ]
    rw [← k0_eq_sum_diffTail s (Fin.tail k)]
    change k 0 = k 0 - k 1 + k 1
    ring

theorem qChain_eq_sum_sq_diffTail : ∀ (s : ℕ) (k : Fin (s + 1) → ℤ),
    qChain (s + 1) k = ∑ i : Fin (s + 1), (diffTail s k i) ^ 2
  | 0, k => by simp [qChain, diffTail, Fin.last]
  | s + 1, k => by
    rw [Fin.sum_univ_succ, diffTail_zero_succ]
    simp_rw [diffTail_succ]
    rw [← qChain_eq_sum_sq_diffTail s (Fin.tail k)]
    rfl

/-- Exact algebraic identity `qA (s + 1) k = (sum d_j)^2 + sum d_j^2` for ANY tail `k`. -/
theorem qA_eq_sq_sum_diffTail (s : ℕ) (k : Fin (s + 1) → ℤ) :
    qA (s + 1) k = (∑ i : Fin (s + 1), diffTail s k i) ^ 2 +
      ∑ i : Fin (s + 1), (diffTail s k i) ^ 2 := by
  change (k 0) ^ 2 + qChain (s + 1) k = _
  rw [← k0_eq_sum_diffTail s k, qChain_eq_sum_sq_diffTail s k]

/-- An `A_{s+1}` tail `k` is anti-dominant on `s_12..s_{10+s+1}` with positive last entry iff
`k_s >= 1` and `d_0 >= d_1 >= ... >= d_s` (since `pair_{11+j}(k) = d_j - d_{j-1} <= 0`). -/
def isAntidomTail (s : ℕ) (k : Fin (s + 1) → ℤ) : Prop :=
  1 ≤ k (Fin.last s) ∧ ∀ j : Fin s, diffTail s k j.succ ≤ diffTail s k j.castSucc

theorem isAntidomTail_tail {s : ℕ} {k : Fin (s + 2) → ℤ} (hk : isAntidomTail (s + 1) k) :
    isAntidomTail s (Fin.tail k) := by
  refine ⟨hk.1, fun j => ?_⟩
  have h := hk.2 j.succ
  simpa [diffTail_succ] using h

theorem antidom_diff_antitone : ∀ (s : ℕ) (k : Fin (s + 1) → ℤ), isAntidomTail s k →
    ∀ {i j : Fin (s + 1)}, i ≤ j → diffTail s k j ≤ diffTail s k i
  | 0, k, _, i, j, _ => by
    have hi : i = 0 := Fin.eq_zero i
    have hj : j = 0 := Fin.eq_zero j
    subst hi; subst hj; exact le_refl _
  | s + 1, k, hk, i, j, hij => by
    revert hij
    refine Fin.cases ?_ ?_ i
    · refine Fin.cases (fun _ => le_refl _) ?_ j
      intro j' _
      have h01 : diffTail (s + 1) k 1 ≤ diffTail (s + 1) k 0 := hk.2 0
      have h1j : diffTail s (Fin.tail k) j' ≤ diffTail s (Fin.tail k) 0 :=
        antidom_diff_antitone s (Fin.tail k) (isAntidomTail_tail hk) (Fin.zero_le j')
      rw [diffTail_succ]
      have h1 : diffTail s (Fin.tail k) 0 = diffTail (s + 1) k 1 := (diffTail_succ s k 0).symm
      linarith
    · intro i'
      refine Fin.cases (fun h => by exfalso; exact Fin.not_lt_zero _ (lt_of_lt_of_le (Fin.succ_pos i') h)) ?_ j
      intro j' hij'
      rw [diffTail_succ, diffTail_succ]
      exact antidom_diff_antitone s (Fin.tail k) (isAntidomTail_tail hk) (Fin.succ_le_succ_iff.mp hij')

theorem antidom_diff_ge_one (s : ℕ) (k : Fin (s + 1) → ℤ) (hk : isAntidomTail s k)
    (i : Fin (s + 1)) : 1 ≤ diffTail s k i := by
  have hle : diffTail s k (Fin.last s) ≤ diffTail s k i :=
    antidom_diff_antitone s k hk (Fin.le_last i)
  rw [diffTail_last] at hle
  linarith [hk.1]

/-- Integer partition list extracted from an `A_{s+1}` tail `k`. -/
def partOfTail (s : ℕ) (k : Fin (s + 1) → ℤ) : List ℕ :=
  (List.finRange (s + 1)).map (fun i => (diffTail s k i).toNat)

theorem list_sum_map_finRange : ∀ (n : ℕ) (f : Fin n → ℕ),
    ((List.finRange n).map f).sum = ∑ i : Fin n, f i
  | 0, f => by simp
  | n + 1, f => by
    rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map, Fin.sum_univ_succ]
    rw [← list_sum_map_finRange n (fun i => f i.succ)]
    rfl

theorem pairwise_finRange_le : ∀ n : ℕ, (List.finRange n).Pairwise (· ≤ ·)
  | 0 => List.Pairwise.nil
  | n + 1 => by
    rw [List.finRange_succ, List.pairwise_cons]
    refine ⟨fun a _ => Fin.zero_le a, ?_⟩
    rw [List.pairwise_map]
    exact (pairwise_finRange_le n).imp (fun h => Fin.succ_le_succ_iff.mpr h)

/-- Every `A_{s+1}`-antidominant tail `k` gives a valid partition `d = partOfTail s k` of length
`s + 1` with `d.sum = k 0` and `partQ d = qA (s + 1) k`. -/
theorem antidom_to_validPart (s : ℕ) (k : Fin (s + 1) → ℤ) (hk : isAntidomTail s k) :
    isValidPart (partOfTail s k) ∧
    (partOfTail s k).length = s + 1 ∧
    ((partOfTail s k).sum : ℤ) = k 0 ∧
    (partQ (partOfTail s k) : ℤ) = qA (s + 1) k := by
  have hge1 : ∀ i : Fin (s + 1), 1 ≤ diffTail s k i := antidom_diff_ge_one s k hk
  have hcast : ∀ i : Fin (s + 1), ((diffTail s k i).toNat : ℤ) = diffTail s k i :=
    fun i => Int.toNat_of_nonneg (by linarith [hge1 i])
  have hlen : (partOfTail s k).length = s + 1 := by simp [partOfTail]
  have hne : partOfTail s k ≠ [] := by
    intro h; rw [h] at hlen; simp at hlen
  have hpos : ∀ x ∈ partOfTail s k, 1 ≤ x := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
    have := hge1 i
    omega
  have hpair : (partOfTail s k).Pairwise (· ≥ ·) := by
    unfold partOfTail
    rw [List.pairwise_map]
    refine (pairwise_finRange_le (s + 1)).imp (fun {i j} hij => ?_)
    have hle := antidom_diff_antitone s k hk hij
    have hi := hge1 i
    have hj := hge1 j
    omega
  have hsum : ((partOfTail s k).sum : ℤ) = k 0 := by
    unfold partOfTail
    rw [list_sum_map_finRange, Nat.cast_sum, k0_eq_sum_diffTail s k]
    exact Finset.sum_congr rfl (fun i _ => hcast i)
  have hsq : (((partOfTail s k).map (fun x : ℕ => x * x)).sum : ℤ) =
      ∑ i : Fin (s + 1), (diffTail s k i) ^ 2 := by
    unfold partOfTail
    rw [List.map_map]
    change (((List.finRange (s + 1)).map (fun i => (diffTail s k i).toNat * (diffTail s k i).toNat)).sum : ℤ) = _
    rw [list_sum_map_finRange, Nat.cast_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Nat.cast_mul, hcast i, sq]
  have hq : (partQ (partOfTail s k) : ℤ) = qA (s + 1) k := by
    unfold partQ
    rw [Nat.cast_add, Nat.cast_pow, hsum, hsq, qA_eq_sq_sum_diffTail s k, ← k0_eq_sum_diffTail s k]
  exact ⟨⟨hne, hpos, hpair⟩, hlen, hsum, hq⟩

/-- All 29 integer partitions of `n in {1, 2, 3, 4, 5, 6}`. -/
def partsLe6 : List (List ℕ) :=
  [[1],
   [2], [1, 1],
   [3], [2, 1], [1, 1, 1],
   [4], [3, 1], [2, 2], [2, 1, 1], [1, 1, 1, 1],
   [5], [4, 1], [3, 2], [3, 1, 1], [2, 2, 1], [2, 1, 1, 1], [1, 1, 1, 1, 1],
   [6], [5, 1], [4, 2], [4, 1, 1], [3, 3], [3, 2, 1], [3, 1, 1, 1],
   [2, 2, 2], [2, 2, 1, 1], [2, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1]]

/-- Complete classification of valid partitions with `d.sum <= 6`. -/
theorem validPart_sum_le_six (d : List ℕ) (hd : isValidPart d) (hsum : d.sum ≤ 6) :
    d ∈ partsLe6 := by
  rcases hd with ⟨hne, hpos, hpair⟩
  match d with
  | [] => exact absurd rfl hne
  | [a] =>
    have ha1 : 1 ≤ a := hpos a (by simp)
    simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
    have : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  | [a, b] =>
    have ha1 : 1 ≤ a := hpos a (by simp)
    have hb1 : 1 ≤ b := hpos b (by simp)
    have hab : b ≤ a := by simpa using hpair
    simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
    have : (a = 1 ∧ b = 1) ∨ (a = 2 ∧ b = 1) ∨ (a = 2 ∧ b = 2) ∨
        (a = 3 ∧ b = 1) ∨ (a = 3 ∧ b = 2) ∨ (a = 4 ∧ b = 1) ∨
        (a = 5 ∧ b = 1) ∨ (a = 4 ∧ b = 2) ∨ (a = 3 ∧ b = 3) := by omega
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  | [a, b, c] =>
    have ha1 : 1 ≤ a := hpos a (by simp)
    have hb1 : 1 ≤ b := hpos b (by simp)
    have hc1 : 1 ≤ c := hpos c (by simp)
    have hord : b ≤ a ∧ c ≤ a ∧ c ≤ b := by
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true] at hpair
      exact ⟨hpair.1.1, hpair.1.2, hpair.2.1⟩
    simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
    have : (a = 1 ∧ b = 1 ∧ c = 1) ∨ (a = 2 ∧ b = 1 ∧ c = 1) ∨
        (a = 2 ∧ b = 2 ∧ c = 1) ∨ (a = 3 ∧ b = 1 ∧ c = 1) ∨
        (a = 4 ∧ b = 1 ∧ c = 1) ∨ (a = 3 ∧ b = 2 ∧ c = 1) ∨ (a = 2 ∧ b = 2 ∧ c = 2) := by omega
    rcases this with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide
  | [a, b, c, e] =>
    have ha1 : 1 ≤ a := hpos a (by simp)
    have hb1 : 1 ≤ b := hpos b (by simp)
    have hc1 : 1 ≤ c := hpos c (by simp)
    have he1 : 1 ≤ e := hpos e (by simp)
    have hord : b ≤ a ∧ c ≤ b ∧ e ≤ c := by
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true] at hpair
      exact ⟨hpair.1.1, hpair.2.1.1, hpair.2.2.1⟩
    simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
    have : (a = 1 ∧ b = 1 ∧ c = 1 ∧ e = 1) ∨ (a = 2 ∧ b = 1 ∧ c = 1 ∧ e = 1) ∨
        (a = 3 ∧ b = 1 ∧ c = 1 ∧ e = 1) ∨ (a = 2 ∧ b = 2 ∧ c = 1 ∧ e = 1) := by omega
    rcases this with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> decide
  | [a, b, c, e, f] =>
    have ha1 : 1 ≤ a := hpos a (by simp)
    have hb1 : 1 ≤ b := hpos b (by simp)
    have hc1 : 1 ≤ c := hpos c (by simp)
    have he1 : 1 ≤ e := hpos e (by simp)
    have hf1 : 1 ≤ f := hpos f (by simp)
    have hord : b ≤ a ∧ c ≤ b ∧ e ≤ c ∧ f ≤ e := by
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true] at hpair
      exact ⟨hpair.1.1, hpair.2.1.1, hpair.2.2.1.1, hpair.2.2.2.1⟩
    simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
    have : (a = 1 ∧ b = 1 ∧ c = 1 ∧ e = 1 ∧ f = 1) ∨
        (a = 2 ∧ b = 1 ∧ c = 1 ∧ e = 1 ∧ f = 1) := by omega
    rcases this with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ <;> decide
  | [a, b, c, e, f, g] =>
    have ha1 : 1 ≤ a := hpos a (by simp)
    have hb1 : 1 ≤ b := hpos b (by simp)
    have hc1 : 1 ≤ c := hpos c (by simp)
    have he1 : 1 ≤ e := hpos e (by simp)
    have hf1 : 1 ≤ f := hpos f (by simp)
    have hg1 : 1 ≤ g := hpos g (by simp)
    simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
    have : a = 1 ∧ b = 1 ∧ c = 1 ∧ e = 1 ∧ f = 1 ∧ g = 1 := by omega
    rcases this with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    decide
  | a :: b :: c :: e :: f :: g :: h :: rest =>
    exfalso
    have hl := len_le_sum hpos
    simp only [List.length_cons] at hl
    omega

/-- **Zero-partition lockout for ALL SIX forbidden shells `m_web in {1, 4, 7, 13, 19, 25}`
(`qA in {4, 10, 16, 28, 40, 52}`):**
NO integer partition `d` of ANY length satisfies `(sum d_j)^2 + sum d_j^2 in {4, 10, 16, 28, 40, 52}`. -/
theorem no_partition_six_shells (d : List ℕ) (hd : isValidPart d) :
    partQ d ≠ 4 ∧ partQ d ≠ 10 ∧ partQ d ≠ 16 ∧ partQ d ≠ 28 ∧ partQ d ≠ 40 ∧ partQ d ≠ 52 := by
  have hnone : ∀ p ∈ partsLe6,
      partQ p ≠ 4 ∧ partQ p ≠ 10 ∧ partQ p ≠ 16 ∧ partQ p ≠ 28 ∧ partQ p ≠ 40 ∧ partQ p ≠ 52 := by
    decide
  by_cases h52 : partQ d ≤ 52
  · have hbound := partQ_ge_sum_sq_add d
    have hsum6 : d.sum ≤ 6 := by nlinarith
    exact hnone d (validPart_sum_le_six d hd hsum6)
  · omega

/-- **All-rung lockout of all six shells `m_web in {1, 4, 7, 13, 19, 25}` across EVERY `E_(10+m)`
(`m >= 1` to infinity):** for EVERY rung `s : ℕ` and EVERY `A_{s+1}`-antidominant positive tail
`k : Fin (s + 1) → ℤ`, `qA (s + 1) k` can NEVER equal `4, 10, 16, 28, 40`, or `52`. -/
theorem antidom_locked_six_shells (s : ℕ) (k : Fin (s + 1) → ℤ) (hk : isAntidomTail s k) :
    qA (s + 1) k ≠ 4 ∧ qA (s + 1) k ≠ 10 ∧ qA (s + 1) k ≠ 16 ∧
    qA (s + 1) k ≠ 28 ∧ qA (s + 1) k ≠ 40 ∧ qA (s + 1) k ≠ 52 := by
  rcases antidom_to_validPart s k hk with ⟨hv, _, _, hq⟩
  rcases no_partition_six_shells (partOfTail s k) hv with ⟨h4, h10, h16, h28, h40, h52⟩
  rw [← hq]
  omega

/-! ## §2 Universal all-rung level-1 and `L < d_1` obstructions (`CRY-302`, `CRY-304`, Hostile Read E1) -/

/-- **Universal `L < d_1` and `L = d_1` `s_11`-obstruction (`CRY-304`):**
for ANY rung `s : ℕ`, ANY `y : Fin 10 → ℤ`, and ANY `A_{s+1}`-antidominant tail `k`:
1. If `Ten.level y < diffTail s k 0`, then `s_11` fires (`pair11 y k > 0`) and immediately creates
   a strictly negative coordinate `s11K y k 0 < 0`.
2. If `Ten.level y = diffTail s k 0`, `1 <= Ten.level y`, and `1 <= s`, then `s_11` fires
   (`pair11 y k > 0`) and immediately creates a disconnected non-negative support across node 11
   (`Ten.level (s11Y y k) >= 1`, `s11K y k 0 = 0`, and `kSecond (s11K y k) >= 1`). -/
theorem level_lt_d1_s11_obstruction (s : ℕ) (y : Fin 10 → ℤ) (k : Fin (s + 1) → ℤ)
    (hk : isAntidomTail s k) :
    (Ten.level y < diffTail s k 0 → pair11 y k > 0 ∧ s11K y k 0 < 0) ∧
    (Ten.level y = diffTail s k 0 → 1 ≤ Ten.level y → 1 ≤ s →
      pair11 y k > 0 ∧ s11K y k 0 = 0 ∧ 1 ≤ kSecond (s11K y k) ∧ 1 ≤ Ten.level (s11Y y k)) := by
  have hd : diffTail s k 0 = k 0 - kSecond k := diffTail_head_eq s k
  have hk0_ge : diffTail s k 0 ≤ k 0 := by
    rw [k0_eq_sum_diffTail s k]
    have h0 : diffTail s k 0 ≤ ∑ i : Fin (s + 1), diffTail s k i := by
      refine Finset.single_le_sum (fun i _ => ?_) (Finset.mem_univ 0)
      linarith [antidom_diff_ge_one s k hk i]
    exact h0
  have hd_ge1 : 1 ≤ diffTail s k 0 := antidom_diff_ge_one s k hk 0
  constructor
  · intro hlt
    have hp : pair11 y k = k 0 + diffTail s k 0 - Ten.level y := by
      unfold pair11; omega
    have hk0' : s11K y k 0 = Ten.level y - diffTail s k 0 := by
      rw [s11_k0]; omega
    omega
  · intro heq hL1 hs1
    cases s with
    | zero => omega
    | succ s' =>
      have hk1_ge1 : 1 ≤ k 1 := by
        have ht : k 1 = Fin.tail k 0 := rfl
        rw [ht, k0_eq_sum_diffTail s' (Fin.tail k)]
        have h0 : diffTail s' (Fin.tail k) 0 ≤ ∑ i : Fin (s' + 1), diffTail s' (Fin.tail k) i := by
          refine Finset.single_le_sum (fun i _ => ?_) (Finset.mem_univ 0)
          linarith [antidom_diff_ge_one s' (Fin.tail k) (isAntidomTail_tail hk) i]
        linarith [antidom_diff_ge_one s' (Fin.tail k) (isAntidomTail_tail hk) 0]
      have hp : pair11 y k = k 0 + diffTail (s' + 1) k 0 - Ten.level y := by
        unfold pair11; omega
      have hk0' : s11K y k 0 = Ten.level y - diffTail (s' + 1) k 0 := by
        rw [s11_k0]; omega
      have hk2' : kSecond (s11K y k) = k 1 := by
        rw [s11_kSecond]; rfl
      have hL' : Ten.level (s11Y y k) = Ten.level y := level_ofWeb _ _ _
      omega

/-- **Universal all-rung level-1 lockout (`CRY-302`, `CRY-304`):**
for EVERY `m >= 1`, EVERY rung `s : ℕ`, EVERY `y : Fin 10 → ℤ` with `Ten.level y = 1`, and EVERY
`A_{s+1}`-antidominant tail `k : Fin (s + 1) → ℤ` with `qA (s + 1) k = 2 * m + 2`, applying `s_11`
(`pair11 y k > 0`) ALWAYS yields EITHER a strictly negative coordinate `s11K y k 0 < 0` OR
disconnected support across node 11 (`Ten.level (s11Y y k) = 1`, `s11K y k 0 = 0`, `kSecond >= 1`). -/
theorem level1_antidominant_locked_all_m (m s : ℕ) (hm : 1 ≤ m) (y : Fin 10 → ℤ)
    (hL : Ten.level y = 1) (k : Fin (s + 1) → ℤ) (hk : isAntidomTail s k)
    (hq : qA (s + 1) k = 2 * m + 2) :
    (pair11 y k > 0 ∧ s11K y k 0 < 0) ∨
    (pair11 y k > 0 ∧ s11K y k 0 = 0 ∧ 1 ≤ kSecond (s11K y k) ∧ Ten.level (s11Y y k) = 1) := by
  have hd_ge1 : 1 ≤ diffTail s k 0 := antidom_diff_ge_one s k hk 0
  have hobs := level_lt_d1_s11_obstruction s y k hk
  by_cases hgt : 1 < diffTail s k 0
  · exact Or.inl (hobs.1 (by omega))
  · have hd1 : diffTail s k 0 = 1 := by omega
    have hs1 : 1 ≤ s := by
      cases s with
      | zero =>
        exfalso
        have hk0_eq : k 0 = 1 := by
          have := diffTail_head_eq 0 k
          simp [kSecond] at this
          omega
        have hq1 : qA 1 k = 2 := by rw [qA_one, hk0_eq]; ring
        have hm' : (1 : ℤ) ≤ m := by exact_mod_cast hm
        rw [hq1] at hq
        omega
      | succ s' => omega
    rcases hobs.2 (by omega) (by omega) hs1 with ⟨hp, hk0', hk2', _⟩
    exact Or.inr ⟨hp, hk0', hk2', by rw [s11Y, level_ofWeb, hL]⟩

/-- **Direct level-1 `u = 0` impossibility (`CRY-302`):** for EVERY `m >= 1`, EVERY rung `s : ℕ`,
and EVERY integer tail `k : Fin (s + 1) → ℤ` (not assumed anti-dominant!), `qA (s + 1) k = 2 * m + 2`
implies `k 0 ≠ m + 1` (so the `u = m + 1 - k 0 = 0` wall cannot be reached). -/
theorem level1_u0_impossible (m s : ℕ) (hm : 1 ≤ m) (k : Fin (s + 1) → ℤ)
    (hq : qA (s + 1) k = 2 * m + 2) : k 0 ≠ (m : ℤ) + 1 := by
  intro hk0
  have hbound : (k 0) ^ 2 + k 0 ≤ qA (s + 1) k := qA_ge_sq_add s k
  rw [hk0, hq] at hbound
  nlinarith

/-- **Explicit vector closure of Hostile Read E1's `(L = 1, k_2 = 1)` branch on `m_web = 4` (`CRY-304`):**
for ANY rung `m : ℕ`, ANY `y : Fin 10 → ℤ` with `Ten.level y = 1`, and ANY `k : Fin (m + 2) → ℤ`
with `k 0 = 2, k 1 = 1`, `s_11` fires (`pair11 y k = 2 > 0`), leaves `c'[:10] = y' - 0 * deltaV = y - 2 * deltaV = c[:10]`
unchanged (`s11Y y k = y - (2 : ℤ) • deltaV`), sets `s11K y k 0 = 0`, and keeps `Ten.level (s11Y y k) = 1`
and `kSecond (s11K y k) = 1` (disconnected support across node 11). -/
theorem m4_E1_disconnected_closure {m : ℕ} (y : Fin 10 → ℤ) (k : Fin (m + 2) → ℤ)
    (hL : Ten.level y = 1) (hk0 : k 0 = 2) (hk1 : k 1 = 1) :
    pair11 y k = 2 ∧
    s11K y k 0 = 0 ∧
    kSecond (s11K y k) = 1 ∧
    Ten.level (s11Y y k) = 1 ∧
    s11Y y k = y - (2 : ℤ) • deltaV := by
  have hp : pair11 y k = 2 := by
    simp only [pair11, kSecond, hL, hk0, hk1]; ring
  have hk0' : s11K y k 0 = 0 := by
    rw [s11_k0]; simp only [kSecond, hL, hk0, hk1]; ring
  have hk2' : kSecond (s11K y k) = 1 := by
    rw [s11_kSecond]; exact hk1
  have hL' : Ten.level (s11Y y k) = 1 := by
    rw [s11Y, level_ofWeb, hL]
  have hvec : s11Y y k = y - (2 : ℤ) • deltaV := by
    unfold s11Y
    rw [hp]
    ext i
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 =>
      simp [ofWeb, xpart, frame, Ten.level, deltaV]
      try ring
  exact ⟨hp, hk0', hk2', hL', hvec⟩

/-! ## §3 Fundamental chamber `K_10`, `W10 = -C10^{-1}`, and exact `sigma_4(m)` mass identity (`CRY-302`, `CRY-306`) -/

/-- The exact negative inverse `W10 = -C10^{-1}` whose columns are the 10 fundamental coweights
`w_1..w_10` spanning the fundamental Weyl chamber `K_10`. -/
def W10 : Matrix (Fin 10) (Fin 10) ℤ :=
  !![4, 7, 9, 14, 12, 10, 8, 6, 4, 2;
     7, 10, 14, 21, 18, 15, 12, 9, 6, 3;
     9, 14, 18, 28, 24, 20, 16, 12, 8, 4;
     14, 21, 28, 42, 36, 30, 24, 18, 12, 6;
     12, 18, 24, 36, 30, 25, 20, 15, 10, 5;
     10, 15, 20, 30, 25, 20, 16, 12, 8, 4;
     8, 12, 16, 24, 20, 16, 12, 9, 6, 3;
     6, 9, 12, 18, 15, 12, 9, 6, 4, 2;
     4, 6, 8, 12, 10, 8, 6, 4, 2, 1;
     2, 3, 4, 6, 5, 4, 3, 2, 1, 0]

theorem C10_mul_W10 : C10 * W10 = -1 := by decide +kernel

theorem W10_corner_norms (i : Fin 10) :
    nrm (fun j => W10 j i) = -(![4, 10, 18, 42, 30, 20, 12, 6, 2, 0] : Fin 10 → ℤ) i := by
  fin_cases i <;> decide +kernel

/-- Dual-basis identity on ALL `a : Fin 10 → ℤ`: `form (W10 *ᵥ a) (e_i) = -a i`, so
`W10 *ᵥ a` lies in `K_10` iff `a i >= 0` for all `i`. -/
theorem W10_dual_basis (a : Fin 10 → ℤ) (i : Fin 10) :
    form (W10 *ᵥ a) (Pi.single i 1) = -a i := by
  unfold form
  calc (W10 *ᵥ a) ⬝ᵥ (C10 *ᵥ Pi.single i 1)
      = ((W10 *ᵥ a) ᵥ* C10) ⬝ᵥ Pi.single i 1 := Matrix.dotProduct_mulVec _ _ _
    _ = (C10ᵀ *ᵥ (W10 *ᵥ a)) ⬝ᵥ Pi.single i 1 := by rw [← Matrix.mulVec_transpose]
    _ = (C10 *ᵥ (W10 *ᵥ a)) ⬝ᵥ Pi.single i 1 := by rw [C10_symm]
    _ = ((C10 * W10) *ᵥ a) ⬝ᵥ Pi.single i 1 := by rw [Matrix.mulVec_mulVec]
    _ = (-a) ⬝ᵥ Pi.single i 1 := by rw [C10_mul_W10, Matrix.neg_mulVec, Matrix.one_mulVec]
    _ = -a i := by simp [dotProduct, Pi.single_apply]

/-- Quadratic norm of ANY chamber vector `W10 *ᵥ a`: `nrm (W10 *ᵥ a) = -(a^T W10 a)`. -/
theorem nrm_W10_eq (a : Fin 10 → ℤ) :
    nrm (W10 *ᵥ a) = -(a ⬝ᵥ (W10 *ᵥ a)) := by
  unfold nrm form
  rw [Matrix.mulVec_mulVec, C10_mul_W10, Matrix.neg_mulVec, Matrix.one_mulVec, dotProduct_neg,
    dotProduct_comm]

/-- Computable `a^T W10 a` on a length-10 list `a : List ℕ` (equals `M^2 = -nrm (W10 *ᵥ a)`). -/
def W10Rows : List (List ℕ) :=
  [[4, 7, 9, 14, 12, 10, 8, 6, 4, 2],
   [7, 10, 14, 21, 18, 15, 12, 9, 6, 3],
   [9, 14, 18, 28, 24, 20, 16, 12, 8, 4],
   [14, 21, 28, 42, 36, 30, 24, 18, 12, 6],
   [12, 18, 24, 36, 30, 25, 20, 15, 10, 5],
   [10, 15, 20, 30, 25, 20, 16, 12, 8, 4],
   [8, 12, 16, 24, 20, 16, 12, 9, 6, 3],
   [6, 9, 12, 18, 15, 12, 9, 6, 4, 2],
   [4, 6, 8, 12, 10, 8, 6, 4, 2, 1],
   [2, 3, 4, 6, 5, 4, 3, 2, 1, 0]]

def dotNat (u v : List ℕ) : ℕ :=
  (List.zipWith (· * ·) u v).sum

def quadW10 (a : List ℕ) : ℕ :=
  dotNat a (W10Rows.map (fun row => dotNat row a))

/-- `E10` adjacency in Bourbaki indices `0..9`. -/
def e10Edges : List (ℕ × ℕ) :=
  [(0, 2), (2, 3), (3, 1), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (8, 9)]

def e10Adj (u v : ℕ) : Bool :=
  e10Edges.any (fun e => (e.1 == u && e.2 == v) || (e.1 == v && e.2 == u))

/-- Connected-component BFS inside a subset `nodes` of `0..9` (10-step fuel suffices for 10 nodes). -/
def bfsComp : ℕ → List ℕ → List ℕ → List ℕ → List ℕ
  | 0, _, _, vis => vis
  | _ + 1, _, [], vis => vis
  | f + 1, nodes, q :: qs, vis =>
    let nbrs := nodes.filter (fun w => e10Adj q w && !(vis.contains w) && !(qs.contains w))
    bfsComp f nodes (qs ++ nbrs) (vis ++ nbrs)

def allComps : ℕ → List ℕ → List (List ℕ)
  | 0, _ => []
  | _ + 1, [] => []
  | f + 1, u :: rest =>
    let c := bfsComp 10 (u :: rest) [u] [u]
    c :: allComps f (rest.filter (fun w => !(c.contains w)))

def factNat : ℕ → ℕ
  | 0 => 1
  | n + 1 => (n + 1) * factNat n

/-- Finite ADE Weyl-group order of a connected component `c` of a proper subgraph of `E10`
(returns `0` if `c` contains affine `E9` or hyperbolic `E10`, which never happens when `M^2 > 0`). -/
def compWeylOrder (c : List ℕ) : ℕ :=
  let n := c.length
  let deg3 := c.contains 3 && c.contains 1 && c.contains 2 && c.contains 4
  if !deg3 then
    factNat (n + 1) -- type A_n
  else
    let arm1 := (c.filter (fun x => x == 0 || x == 2)).length
    let arm3 := (c.filter (fun x => 4 ≤ x)).length
    if arm1 == 1 || arm3 == 1 then
      (2 ^ (n - 1)) * factNat n -- type D_n (arms [1, 1, n - 3])
    else if arm1 == 2 && arm3 == 2 then 51840 -- E_6
    else if arm1 == 2 && arm3 == 3 then 2903040 -- E_7
    else if arm1 == 2 && arm3 == 4 then 696729600 -- E_8
    else 0 -- affine E_9 or hyperbolic E_10

/-- Exact parabolic stabilizer order `|W_J|` for `J = {i in 0..9 : a[i] = 0}`. -/
def stabOrder10 (a : List ℕ) : ℕ :=
  let zeroNodes := (List.range 10).filter (fun i => a.getD i 1 == 0)
  (allComps 10 zeroNodes).foldl (fun acc c => acc * compWeylOrder c) 1

/-- Divisor power sum `sigma_4(m) = sum_{d | m} d^4`. -/
def sigma4 (m : ℕ) : ℕ :=
  ((List.range m).map (· + 1) |>.filter (fun d => m % d == 0) |>.map (fun d => d ^ 4)).sum

/-- All 124 `K_10` body orbits with `M^2 = 2..42` (`m = 1..21`, `CRY-302`, `CRY-306`). -/
def orbitsK10_42 : List (ℕ × List ℕ) :=
  [(1, [0, 0, 0, 0, 0, 0, 0, 0, 1, 0]), (2, [0, 0, 0, 0, 0, 0, 0, 0, 1, 1]), (2, [1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (3, [0, 0, 0, 0, 0, 0, 0, 0, 1, 2]), (3, [0, 0, 0, 0, 0, 0, 0, 1, 0, 0]), (4, [0, 0, 0, 0, 0, 0, 0, 0, 1, 3]),
   (4, [0, 0, 0, 0, 0, 0, 0, 0, 2, 0]), (4, [1, 0, 0, 0, 0, 0, 0, 0, 0, 1]), (5, [0, 0, 0, 0, 0, 0, 0, 0, 1, 4]),
   (5, [0, 0, 0, 0, 0, 0, 0, 1, 0, 1]), (5, [0, 1, 0, 0, 0, 0, 0, 0, 0, 0]), (6, [0, 0, 0, 0, 0, 0, 0, 0, 1, 5]),
   (6, [0, 0, 0, 0, 0, 0, 0, 0, 2, 1]), (6, [0, 0, 0, 0, 0, 0, 1, 0, 0, 0]), (6, [1, 0, 0, 0, 0, 0, 0, 0, 0, 2]),
   (7, [0, 0, 0, 0, 0, 0, 0, 0, 1, 6]), (7, [0, 0, 0, 0, 0, 0, 0, 1, 0, 2]), (7, [1, 0, 0, 0, 0, 0, 0, 0, 1, 0]),
   (8, [0, 0, 0, 0, 0, 0, 0, 0, 1, 7]), (8, [0, 0, 0, 0, 0, 0, 0, 0, 2, 2]), (8, [0, 0, 0, 0, 0, 0, 0, 1, 1, 0]),
   (8, [0, 1, 0, 0, 0, 0, 0, 0, 0, 1]), (8, [1, 0, 0, 0, 0, 0, 0, 0, 0, 3]), (8, [2, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (9, [0, 0, 0, 0, 0, 0, 0, 0, 1, 8]), (9, [0, 0, 0, 0, 0, 0, 0, 0, 3, 0]), (9, [0, 0, 0, 0, 0, 0, 0, 1, 0, 3]),
   (9, [0, 0, 0, 0, 0, 0, 1, 0, 0, 1]), (9, [0, 0, 1, 0, 0, 0, 0, 0, 0, 0]), (10, [0, 0, 0, 0, 0, 0, 0, 0, 1, 9]),
   (10, [0, 0, 0, 0, 0, 0, 0, 0, 2, 3]), (10, [0, 0, 0, 0, 0, 1, 0, 0, 0, 0]), (10, [1, 0, 0, 0, 0, 0, 0, 0, 0, 4]),
   (10, [1, 0, 0, 0, 0, 0, 0, 0, 1, 1]), (11, [0, 0, 0, 0, 0, 0, 0, 0, 1, 10]), (11, [0, 0, 0, 0, 0, 0, 0, 1, 0, 4]),
   (11, [0, 0, 0, 0, 0, 0, 0, 1, 1, 1]), (11, [0, 1, 0, 0, 0, 0, 0, 0, 0, 2]), (11, [1, 0, 0, 0, 0, 0, 0, 1, 0, 0]),
   (12, [0, 0, 0, 0, 0, 0, 0, 0, 1, 11]), (12, [0, 0, 0, 0, 0, 0, 0, 0, 2, 4]), (12, [0, 0, 0, 0, 0, 0, 0, 0, 3, 1]),
   (12, [0, 0, 0, 0, 0, 0, 0, 2, 0, 0]), (12, [0, 0, 0, 0, 0, 0, 1, 0, 0, 2]), (12, [0, 1, 0, 0, 0, 0, 0, 0, 1, 0]),
   (12, [1, 0, 0, 0, 0, 0, 0, 0, 0, 5]), (12, [2, 0, 0, 0, 0, 0, 0, 0, 0, 1]), (13, [0, 0, 0, 0, 0, 0, 0, 0, 1, 12]),
   (13, [0, 0, 0, 0, 0, 0, 0, 1, 0, 5]), (13, [0, 0, 0, 0, 0, 0, 1, 0, 1, 0]), (13, [0, 0, 1, 0, 0, 0, 0, 0, 0, 1]),
   (13, [1, 0, 0, 0, 0, 0, 0, 0, 1, 2]), (14, [0, 0, 0, 0, 0, 0, 0, 0, 1, 13]), (14, [0, 0, 0, 0, 0, 0, 0, 0, 2, 5]),
   (14, [0, 0, 0, 0, 0, 0, 0, 1, 1, 2]), (14, [0, 0, 0, 0, 0, 1, 0, 0, 0, 1]), (14, [0, 1, 0, 0, 0, 0, 0, 0, 0, 3]),
   (14, [1, 0, 0, 0, 0, 0, 0, 0, 0, 6]), (14, [1, 0, 0, 0, 0, 0, 0, 0, 2, 0]), (14, [1, 1, 0, 0, 0, 0, 0, 0, 0, 0]),
   (15, [0, 0, 0, 0, 0, 0, 0, 0, 1, 14]), (15, [0, 0, 0, 0, 0, 0, 0, 0, 3, 2]), (15, [0, 0, 0, 0, 0, 0, 0, 1, 0, 6]),
   (15, [0, 0, 0, 0, 0, 0, 0, 1, 2, 0]), (15, [0, 0, 0, 0, 0, 0, 1, 0, 0, 3]), (15, [0, 0, 0, 0, 1, 0, 0, 0, 0, 0]),
   (15, [1, 0, 0, 0, 0, 0, 0, 1, 0, 1]), (16, [0, 0, 0, 0, 0, 0, 0, 0, 1, 15]), (16, [0, 0, 0, 0, 0, 0, 0, 0, 2, 6]),
   (16, [0, 0, 0, 0, 0, 0, 0, 0, 4, 0]), (16, [0, 0, 0, 0, 0, 0, 0, 2, 0, 1]), (16, [0, 1, 0, 0, 0, 0, 0, 0, 1, 1]),
   (16, [1, 0, 0, 0, 0, 0, 0, 0, 0, 7]), (16, [1, 0, 0, 0, 0, 0, 0, 0, 1, 3]), (16, [1, 0, 0, 0, 0, 0, 1, 0, 0, 0]),
   (16, [2, 0, 0, 0, 0, 0, 0, 0, 0, 2]), (17, [0, 0, 0, 0, 0, 0, 0, 0, 1, 16]), (17, [0, 0, 0, 0, 0, 0, 0, 1, 0, 7]),
   (17, [0, 0, 0, 0, 0, 0, 0, 1, 1, 3]), (17, [0, 0, 0, 0, 0, 0, 1, 0, 1, 1]), (17, [0, 0, 1, 0, 0, 0, 0, 0, 0, 2]),
   (17, [0, 1, 0, 0, 0, 0, 0, 0, 0, 4]), (17, [0, 1, 0, 0, 0, 0, 0, 1, 0, 0]), (17, [2, 0, 0, 0, 0, 0, 0, 0, 1, 0]),
   (18, [0, 0, 0, 0, 0, 0, 0, 0, 1, 17]), (18, [0, 0, 0, 0, 0, 0, 0, 0, 2, 7]), (18, [0, 0, 0, 0, 0, 0, 0, 0, 3, 3]),
   (18, [0, 0, 0, 0, 0, 0, 1, 0, 0, 4]), (18, [0, 0, 0, 0, 0, 0, 1, 1, 0, 0]), (18, [0, 0, 0, 0, 0, 1, 0, 0, 0, 2]),
   (18, [0, 0, 1, 0, 0, 0, 0, 0, 1, 0]), (18, [1, 0, 0, 0, 0, 0, 0, 0, 0, 8]), (18, [1, 0, 0, 0, 0, 0, 0, 0, 2, 1]),
   (18, [3, 0, 0, 0, 0, 0, 0, 0, 0, 0]), (19, [0, 0, 0, 0, 0, 0, 0, 0, 1, 18]), (19, [0, 0, 0, 0, 0, 0, 0, 1, 0, 8]),
   (19, [0, 0, 0, 0, 0, 0, 0, 1, 2, 1]), (19, [0, 0, 0, 0, 0, 1, 0, 0, 1, 0]), (19, [1, 0, 0, 0, 0, 0, 0, 0, 1, 4]),
   (19, [1, 0, 0, 0, 0, 0, 0, 1, 0, 2]), (19, [1, 1, 0, 0, 0, 0, 0, 0, 0, 1]), (20, [0, 0, 0, 0, 0, 0, 0, 0, 1, 19]),
   (20, [0, 0, 0, 0, 0, 0, 0, 0, 2, 8]), (20, [0, 0, 0, 0, 0, 0, 0, 0, 4, 1]), (20, [0, 0, 0, 0, 0, 0, 0, 1, 1, 4]),
   (20, [0, 0, 0, 0, 0, 0, 0, 2, 0, 2]), (20, [0, 0, 0, 0, 1, 0, 0, 0, 0, 1]), (20, [0, 1, 0, 0, 0, 0, 0, 0, 0, 5]),
   (20, [0, 1, 0, 0, 0, 0, 0, 0, 1, 2]), (20, [0, 2, 0, 0, 0, 0, 0, 0, 0, 0]), (20, [1, 0, 0, 0, 0, 0, 0, 0, 0, 9]),
   (20, [1, 0, 0, 0, 0, 0, 0, 1, 1, 0]), (20, [1, 0, 1, 0, 0, 0, 0, 0, 0, 0]), (20, [2, 0, 0, 0, 0, 0, 0, 0, 0, 3]),
   (21, [0, 0, 0, 0, 0, 0, 0, 0, 1, 20]), (21, [0, 0, 0, 0, 0, 0, 0, 0, 3, 4]), (21, [0, 0, 0, 0, 0, 0, 0, 1, 0, 9]),
   (21, [0, 0, 0, 0, 0, 0, 0, 2, 1, 0]), (21, [0, 0, 0, 0, 0, 0, 1, 0, 0, 5]), (21, [0, 0, 0, 0, 0, 0, 1, 0, 1, 2]),
   (21, [0, 0, 0, 1, 0, 0, 0, 0, 0, 0]), (21, [0, 0, 1, 0, 0, 0, 0, 0, 0, 3]), (21, [0, 1, 0, 0, 0, 0, 0, 0, 2, 0]),
   (21, [1, 0, 0, 0, 0, 0, 1, 0, 0, 1])]

def checkShellSigma4 (m : ℕ) : Bool :=
  let sh := orbitsK10_42.filter (fun p => p.1 == m)
  let tot := (sh.map (fun p => 1393459200 / stabOrder10 p.2)).sum
  tot == sigma4 m

/-- **Certified 124-orbit census and exact `Omega(m) / Omega(1) = sigma_4(m)` (`m = 1..21`, `CRY-302`, `CRY-306`):**
certifies that the 124 tuples in `orbitsK10_42` are pairwise distinct, every entry satisfies
`a^T W10 a = 2*m`, every parabolic stabilizer `|W_J|` is finite and divides `1,393,459,200 = |W(E8+A1)|`,
raw counts match `[1,2,2,3,3,4,3,6,5,5,5,8,5,8,7,9,8,10,7,13,10]`, and for EVERY `m = 1..21` the
exact integer weight sum `sum_{v in shell m} (1393459200 / |W_J(v)|)` equals `sigma_4(m)`. -/
theorem orbitsK10_42_certified :
    orbitsK10_42.length = 124 ∧
    (orbitsK10_42.map Prod.snd).Nodup ∧
    orbitsK10_42.all (fun p =>
      p.2.length == 10 &&
      quadW10 p.2 == 2 * p.1 &&
      stabOrder10 p.2 > 0 &&
      1393459200 % stabOrder10 p.2 == 0) = true ∧
    ((List.range 21).map (fun i => (orbitsK10_42.filter (fun p => p.1 == i + 1)).length)) =
      [1, 2, 2, 3, 3, 4, 3, 6, 5, 5, 5, 8, 5, 8, 7, 9, 8, 10, 7, 13, 10] ∧
    ((List.range 21).all (fun i => checkShellSigma4 (i + 1))) = true := by
  decide +kernel

/-- Simple-root descent in `E12` (`Fin 12 → ℤ`) to certify non-primitive `gcd = 2` real roots
`M24_6 = 2*w_8` (`k = [4, 1]`) and `M40_12 = 2*w_2` (`k = [5, 1]`) from `CRY-304`. -/
def C12Row (i j : Fin 12) : ℤ :=
  if i = j then 2
  else if (i.val = 0 ∧ j.val = 2) ∨ (i.val = 2 ∧ j.val = 0) ∨
          (i.val = 2 ∧ j.val = 3) ∨ (i.val = 3 ∧ j.val = 2) ∨
          (i.val = 3 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 3) ∨
          (i.val ≥ 3 ∧ j.val = i.val + 1) ∨ (j.val ≥ 3 ∧ i.val = j.val + 1) then -1
  else 0

def pair12 (c : List ℤ) (i : ℕ) : ℤ :=
  ((List.range 12).map (fun j =>
    let ci := c.getD j 0
    if h1 : i < 12 then if h2 : j < 12 then C12Row ⟨i, h1⟩ ⟨j, h2⟩ * ci else 0 else 0)).sum

def refl12 (c : List ℤ) (i : ℕ) : List ℤ :=
  let p := pair12 c i
  (List.range 12).map (fun j => if j == i then c.getD j 0 - p else c.getD j 0)

def isSimpleRoot12 (c : List ℤ) : Bool :=
  c.length == 12 && c.all (· ≥ 0) && c.sum == 1

def descend12 : ℕ → List ℤ → Bool
  | 0, c => isSimpleRoot12 c
  | f + 1, c =>
    if isSimpleRoot12 c then true
    else if !(c.all (· ≥ 0)) then false
    else
      match (List.range 12).find? (fun i => pair12 c i > 0) with
      | none => false
      | some i => descend12 f (refl12 c i)

/-- **Non-primitive `gcd(a) = 2` orbits CAN enter `E12` (`CRY-304` surprise):**
both `M24_6 = 2*w_8` (`k = [4, 1]`, `c = [4,6,8,12,10,8,6,4,4,4,4,1]`) and `M40_12 = 2*w_2`
(`k = [5, 1]`, `c = [4,5,8,12,11,10,9,8,7,6,5,1]`) descend via positive `E12` simple reflections
all the way to a simple root `alpha_i` (`isSimpleRoot12`). -/
theorem nonprim_enter_E12 :
    descend12 80 [4, 6, 8, 12, 10, 8, 6, 4, 4, 4, 4, 1] = true ∧
    descend12 80 [4, 5, 8, 12, 11, 10, 9, 8, 7, 6, 5, 1] = true := by
  decide +kernel

/-! ## Axiom check on every headline theorem -/

#print axioms partQ_ge_sum_sq_add
#print axioms partQ_ge_len_mul_succ
#print axioms qA_eq_sq_sum_diffTail
#print axioms antidom_to_validPart
#print axioms validPart_sum_le_six
#print axioms no_partition_six_shells
#print axioms antidom_locked_six_shells
#print axioms level_lt_d1_s11_obstruction
#print axioms level1_antidominant_locked_all_m
#print axioms level1_u0_impossible
#print axioms m4_E1_disconnected_closure
#print axioms C10_mul_W10
#print axioms W10_corner_norms
#print axioms W10_dual_basis
#print axioms nrm_W10_eq
#print axioms orbitsK10_42_certified
#print axioms nonprim_enter_E12

end Physics.Billiard.LevelOneLockout
