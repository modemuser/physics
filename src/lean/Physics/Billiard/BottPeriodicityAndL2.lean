import Physics.Stack.RecurrenceAndLadder
import Mathlib

/-!
# Universal period-8 Bott periodicity of `E_N` spinor groups (`N >= 8` to infinity), `GL(64, ℝ)` `E_{12}` no-go, exact `s_{10}` duality, `(4, 1^9)` Pigeonhole collapse at `|w| = 13`, and all-orders `L = 2` parity cancellation

**Records:** CRY-383
**Shows:**
- §1 Universal period-8 Bott periodicity of `E_N` (`N >= 8` to infinity, `run 1565`): `quadEN_polar`, `odd_EN_radical_and_quad_alternation`, `even_EN_symplectic_basis_and_Bott_period_8`, `even_EN_nondegenerate_and_E12_counts`.
- §2 Universal `GL(64, ℝ)` `E_{12}` spinor no-go theorem (`run 1561`): `no GL64 real E12 spinor`.
- §3 Exact `s_{10}` `(x, L, f) <-> (x, f, L)` duality on `cartanCN 10` (`run 1566`): `s10_E10_Lf_duality`.
- §4 Universal `(4, 1^9)` Pigeonhole collapse at `|w| = 13` (`run 1564`): `E10_max_deg_le_3`, `E10_word13_4_1_9_pigeonhole_collapse`.
- §5 All-orders `L = 2` power-series parity cancellation (`run 1562`): `powerSeries_even_odd_phi8_split`, `L2_all_orders_odd_coeff_vanishing`.
**Does not show:**
- `PocketLadder.adjCN`, `PocketLadder.cartanCN`, and `PocketLadder.delta9`. **Textbook vs model's own.**
- Textbook: quadratic spaces `(F_2^N, omega, q)`, symplectic bases and Arf invariant, finite-group invariant inner product averaging `P = sum T_v^T T_v` (`GL(64, R)` -> skew-symmetric dimension obstruction `2080 > 2016`), Pigeonhole Principle, and formal power series even/odd parity.
- model's own: universal explicit symplectic basis of `E_{2k}` (`k >= 4`) proving exact period-8 Bott periodicity `Arf(E_{2k}) = ((k - 4) / 2) mod 2` (`0` for `N = 0, 2 mod 8`, `1` for `N = 4, 6 mod 8`) and universal odd radical `radOdd k` with `q(radOdd k) = k mod 2` (`0` for `N = 1 mod 4`, `1` for `N = 3 mod 4`) for.
**Rests on:** none (mathematics only)
-/

namespace Physics.Billiard.BottPeriodicityAndL2

open Physics.E8.Storeys Matrix Physics.Billiard.PocketLadder Physics.Stack.RecurrenceAndLadder

/-! ## §1 Universal Period-8 Bott Periodicity of `E_N` (`N >= 8` to infinity) -/

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by fin_cases a <;> rfl
private lemma zmod2_two_eq_zero : (2 : ZMod 2) = 0 := by rfl
private lemma zmod2_eq_zero_or_one (c : ZMod 2) : c = 0 ∨ c = 1 := by
  fin_cases c
  · left; rfl
  · right; rfl

private lemma adjCN_irrefl (i : ℕ) : adjCN i i = false := by
  unfold adjCN adjCNDir
  simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]
  omega

/-- Symplectic form `omega_N(x, y) = sum_{adj(i, j)} x_i y_j` over `ZMod 2` directly from `adjCN`. -/
def omegaEN (N : ℕ) (x y : Fin N → ZMod 2) : ZMod 2 :=
  ∑ i : Fin N, ∑ j : Fin N, if adjCN i.val j.val = true then x i * y j else 0

/-- Quadratic form `q_N(x) = sum_i x_i + sum_{i < j, adj(i, j)} x_i x_j` over `ZMod 2`. -/
def quadEN (N : ℕ) (x : Fin N → ZMod 2) : ZMod 2 :=
  (∑ i : Fin N, x i) +
  ∑ i : Fin N, ∑ j : Fin N, if i.val < j.val ∧ adjCN i.val j.val = true then x i * x j else 0

/-- **Universal quadratic-space polarization for ALL `N : ℕ` (`run 1565`):**
`(F_2^N, omegaEN N, quadEN N)` is an alternating bilinear form with exact polarization
`quadEN N (x + y) = quadEN N x + quadEN N y + omegaEN N x y`. -/
theorem quadEN_polar (N : ℕ) (x y : Fin N → ZMod 2) :
    omegaEN N x x = 0 ∧
    omegaEN N x y = omegaEN N y x ∧
    quadEN N (x + y) = quadEN N x + quadEN N y + omegaEN N x y := by
  have hsymm : omegaEN N x y = omegaEN N y x := by
    unfold omegaEN
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [adjCN_symm j.val i.val, mul_comm]
  have hsplit : ∀ f : Fin N → Fin N → ZMod 2,
      (∀ i, f i i = 0) →
      (∑ i : Fin N, ∑ j : Fin N, f i j) =
      (∑ i : Fin N, ∑ j : Fin N, if i.val < j.val then f i j else 0) +
      (∑ i : Fin N, ∑ j : Fin N, if i.val < j.val then f j i else 0) := by
    intro f hf0
    have hswap : (∑ i : Fin N, ∑ j : Fin N, if i.val < j.val then f j i else 0) =
        ∑ i : Fin N, ∑ j : Fin N, if j.val < i.val then f i j else 0 := by
      rw [Finset.sum_comm]
    rw [hswap, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy i.val j.val with hlt | heq | hgt
    · have hnot : ¬ j.val < i.val := by omega
      simp [hlt, hnot]
    · have hij : i = j := Fin.ext heq
      subst hij
      simp [hf0 i]
    · have hnot : ¬ i.val < j.val := by omega
      simp [hgt, hnot]
  have halt : omegaEN N x x = 0 := by
    unfold omegaEN
    rw [hsplit (fun i j => if adjCN i.val j.val = true then x i * x j else 0)
      (fun i => by simp [adjCN_irrefl])]
    have heq : (∑ i : Fin N, ∑ j : Fin N, if i.val < j.val then
        (if adjCN j.val i.val = true then x j * x i else 0) else 0) =
        (∑ i : Fin N, ∑ j : Fin N, if i.val < j.val then
        (if adjCN i.val j.val = true then x i * x j else 0) else 0) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [adjCN_symm j.val i.val, mul_comm]
    rw [heq, zmod2_add_self]
  have hpol : quadEN N (x + y) = quadEN N x + quadEN N y + omegaEN N x y := by
    unfold quadEN omegaEN
    have hlin : (∑ i : Fin N, (x + y) i) = (∑ i : Fin N, x i) + (∑ i : Fin N, y i) := by
      simp only [Pi.add_apply, Finset.sum_add_distrib]
    have hq : (∑ i : Fin N, ∑ j : Fin N, if i.val < j.val ∧ adjCN i.val j.val = true then
          (x + y) i * (x + y) j else 0) =
        (∑ i : Fin N, ∑ j : Fin N, if i.val < j.val ∧ adjCN i.val j.val = true then x i * x j else 0) +
        (∑ i : Fin N, ∑ j : Fin N, if i.val < j.val ∧ adjCN i.val j.val = true then y i * y j else 0) +
        (∑ i : Fin N, ∑ j : Fin N, if i.val < j.val then
          (if adjCN i.val j.val = true then x i * y j else 0) else 0) +
        (∑ i : Fin N, ∑ j : Fin N, if i.val < j.val then
          (if adjCN j.val i.val = true then x j * y i else 0) else 0) := by
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases hlt : i.val < j.val <;> by_cases hadj : adjCN i.val j.val = true
      · have hadj' : adjCN j.val i.val = true := by rw [adjCN_symm]; exact hadj
        simp only [hlt, hadj, hadj', and_self, ite_true, Pi.add_apply]
        ring
      · have hadj' : adjCN j.val i.val ≠ true := by rw [adjCN_symm]; exact hadj
        simp [hlt, hadj, hadj']
      · simp [hlt]
      · simp [hlt]
    have hom : (∑ i : Fin N, ∑ j : Fin N, if adjCN i.val j.val = true then x i * y j else 0) =
        (∑ i : Fin N, ∑ j : Fin N, if i.val < j.val then
          (if adjCN i.val j.val = true then x i * y j else 0) else 0) +
        (∑ i : Fin N, ∑ j : Fin N, if i.val < j.val then
          (if adjCN j.val i.val = true then x j * y i else 0) else 0) :=
      hsplit (fun i j => if adjCN i.val j.val = true then x i * y j else 0)
        (fun i => by simp [adjCN_irrefl])
    rw [hlin, hq, hom]
    ring
  exact ⟨halt, hsymm, hpol⟩

private lemma omegaEN_add_left (N : ℕ) (x1 x2 y : Fin N → ZMod 2) :
    omegaEN N (x1 + x2) y = omegaEN N x1 y + omegaEN N x2 y := by
  unfold omegaEN
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h : adjCN i.val j.val = true <;> simp [h, add_mul]

private lemma omegaEN_add_right (N : ℕ) (x y1 y2 : Fin N → ZMod 2) :
    omegaEN N x (y1 + y2) = omegaEN N x y1 + omegaEN N x y2 := by
  rw [(quadEN_polar N x (y1 + y2)).2.1, omegaEN_add_left,
      (quadEN_polar N y1 x).2.1, (quadEN_polar N y2 x).2.1]

private lemma omegaEN_single_right (N : ℕ) (x : Fin N → ZMod 2) (j0 : Fin N) :
    omegaEN N x (Pi.single j0 1) = ∑ i : Fin N, if adjCN i.val j0.val = true then x i else 0 := by
  unfold omegaEN
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single j0]
  · simp
  · intro j _ hne; simp [Pi.single_eq_of_ne hne]
  · intro h; exact (h (Finset.mem_univ j0)).elim

private lemma omegaEN_single_single (N : ℕ) (i0 j0 : Fin N) :
    omegaEN N (Pi.single i0 1) (Pi.single j0 1) = if adjCN i0.val j0.val = true then 1 else 0 := by
  rw [omegaEN_single_right]
  rw [Finset.sum_eq_single i0]
  · simp
  · intro i _ hne; simp [Pi.single_eq_of_ne hne]
  · intro h; exact (h (Finset.mem_univ i0)).elim

private lemma omegaEN_eq_zero_of_basis (N : ℕ) (x : Fin N → ZMod 2)
    (h : ∀ j : Fin N, omegaEN N x (Pi.single j 1) = 0) :
    ∀ y : Fin N → ZMod 2, omegaEN N x y = 0 := by
  intro y
  unfold omegaEN
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hj := h j
  rw [omegaEN_single_right] at hj
  calc (∑ i : Fin N, if adjCN i.val j.val = true then x i * y j else 0)
      = (∑ i : Fin N, if adjCN i.val j.val = true then x i else 0) * y j := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hadj : adjCN i.val j.val = true <;> simp [hadj]
    _ = 0 * y j := by rw [hj]
    _ = 0 := zero_mul _

/-- Support predicate of the universal independent chain `{1, 4, 6, 8, ..., 2*M}` (`M >= 3`):
used BOTH for the odd radical `radOdd k` (`M = k`) and the even hyperbolic tail vectors `sympA`
(`M = r`). -/
def chainSup (M : ℕ) (i : ℕ) : Bool :=
  (i == 1) || (4 ≤ i && i ≤ 2 * M && i % 2 == 0)

/-- Vector supported on `chainSup M` inside `Fin N → ZMod 2`. -/
def chainVec (N M : ℕ) : Fin N → ZMod 2 :=
  fun i => if chainSup M i.val = true then 1 else 0

private lemma adjCN_iff_cases (a b : ℕ) :
    adjCN a b = true ↔
      (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 1) ∨ (a = 3 ∧ b = 4) ∨
      (a = 4 ∧ b = 5) ∨ (a = 5 ∧ b = 6) ∨ (a = 6 ∧ b = 7) ∨ (7 ≤ a ∧ b = a + 1) ∨
      (b = 0 ∧ a = 2) ∨ (b = 2 ∧ a = 3) ∨ (b = 3 ∧ a = 1) ∨ (b = 3 ∧ a = 4) ∨
      (b = 4 ∧ a = 5) ∨ (b = 5 ∧ a = 6) ∨ (b = 6 ∧ a = 7) ∨ (7 ≤ b ∧ a = b + 1) := by
  unfold adjCN adjCNDir
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, or_assoc]

private lemma chainSup_iff (M i : ℕ) :
    chainSup M i = true ↔ i = 1 ∨ (4 ≤ i ∧ i ≤ 2 * M ∧ i % 2 = 0) := by
  unfold chainSup
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc]

private lemma chainSup_independent (M a b : ℕ)
    (ha : chainSup M a = true) (hb : chainSup M b = true) :
    adjCN a b = false := by
  rw [chainSup_iff] at ha hb
  cases h : adjCN a b
  · rfl
  · rw [adjCN_iff_cases] at h
    omega

private lemma chainSup_card_lt (N M : ℕ) (hM : 3 ≤ M) (hMN : 2 * M < N) :
    (Finset.univ.filter fun i : Fin N => chainSup M i.val = true).card = M := by
  have himg : (Finset.univ.filter fun i : Fin N => chainSup M i.val = true) =
      insert ⟨1, by omega⟩ ((Finset.range (M - 1)).attach.image fun t =>
        ⟨2 * (t.val + 2), by have := Finset.mem_range.mp t.property; omega⟩) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_image,
      Finset.mem_attach, Subtype.exists, Finset.mem_range, chainSup_iff]
    constructor
    · rintro (h1 | ⟨h4, hle, hev⟩)
      · left; exact Fin.ext h1
      · right
        have ht : i.val / 2 - 2 < M - 1 := by omega
        have heq : 2 * (i.val / 2 - 2 + 2) = i.val := by omega
        exact ⟨i.val / 2 - 2, ht, Fin.ext heq⟩
    · rintro (rfl | ⟨t, ht, rfl⟩)
      · left; rfl
      · right; simp only; omega
  rw [himg, Finset.card_insert_of_notMem, Finset.card_image_of_injective]
  · simp; omega
  · intro a b hab
    have hv := congrArg Fin.val hab
    simp only at hv
    exact Subtype.ext (by omega)
  · simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range,
      not_exists]
    intro t ht heq
    have hv := congrArg Fin.val heq
    simp only at hv
    omega

private lemma quadEN_chainVec (N M : ℕ) (hM : 3 ≤ M) (hMN : 2 * M < N) :
    quadEN N (chainVec N M) = (M : ZMod 2) := by
  unfold quadEN
  have hquad0 : (∑ i : Fin N, ∑ j : Fin N,
      if i.val < j.val ∧ adjCN i.val j.val = true then chainVec N M i * chainVec N M j else 0) = 0 := by
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    by_cases hcond : i.val < j.val ∧ adjCN i.val j.val = true
    · simp only [hcond, chainVec]
      by_cases hi : chainSup M i.val = true
      · by_cases hj : chainSup M j.val = true
        · have hfalse := chainSup_independent M i.val j.val hi hj
          rw [hcond.2] at hfalse; cases hfalse
        · simp [hj]
      · simp [hi]
    · simp only [hcond, ite_false]
  rw [hquad0, add_zero]
  unfold chainVec
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, chainSup_card_lt N M hM hMN]

private lemma omegaEN_chainVec_single (N M : ℕ) (hM : 3 ≤ M) (hMN : 2 * M < N) (j : Fin N) :
    omegaEN N (chainVec N M) (Pi.single j 1) = if j.val = 2 * M + 1 then 1 else 0 := by
  rw [omegaEN_single_right]
  unfold chainVec
  have hsum : (∑ i : Fin N, if adjCN i.val j.val = true then
        (if chainSup M i.val = true then (1 : ZMod 2) else 0) else 0) =
      ((Finset.univ.filter fun i : Fin N =>
        adjCN i.val j.val = true ∧ chainSup M i.val = true).card : ZMod 2) := by
    have hcongr : (∑ i : Fin N, if adjCN i.val j.val = true then
          (if chainSup M i.val = true then (1 : ZMod 2) else 0) else 0) =
        (∑ i : Fin N, if adjCN i.val j.val = true ∧ chainSup M i.val = true then (1 : ZMod 2) else 0) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h1 : adjCN i.val j.val = true <;> by_cases h2 : chainSup M i.val = true <;> simp [h1, h2]
    rw [hcongr, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hsum]
  by_cases hj3 : j.val = 3
  · have hset : (Finset.univ.filter fun i : Fin N =>
        adjCN i.val j.val = true ∧ chainSup M i.val = true) = {⟨1, by omega⟩, ⟨4, by omega⟩} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro ⟨hadj, hsup⟩
        rw [adjCN_iff_cases] at hadj; rw [chainSup_iff] at hsup
        have : i.val = 1 ∨ i.val = 4 := by omega
        rcases this with h1 | h4 <;> [left; right] <;> exact Fin.ext (by omega)
      · rintro (rfl | rfl)
        · refine ⟨?_, by rw [chainSup_iff]; left; rfl⟩
          dsimp only; rw [hj3]; decide
        · refine ⟨?_, by rw [chainSup_iff]; right; dsimp only; omega⟩
          dsimp only; rw [hj3]; decide
    rw [hset, Finset.card_pair (by intro h; have := congrArg Fin.val h; simp at this)]
    have hne : j.val ≠ 2 * M + 1 := by omega
    simp [hne, zmod2_two_eq_zero]
  · by_cases hjodd : j.val % 2 = 1 ∧ 5 ≤ j.val ∧ j.val ≤ 2 * M - 1
    · have hset : (Finset.univ.filter fun i : Fin N =>
          adjCN i.val j.val = true ∧ chainSup M i.val = true) =
          {⟨j.val - 1, by omega⟩, ⟨j.val + 1, by omega⟩} := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro ⟨hadj, hsup⟩
          rw [adjCN_iff_cases] at hadj; rw [chainSup_iff] at hsup
          have : i.val = j.val - 1 ∨ i.val = j.val + 1 := by omega
          rcases this with h1 | h2 <;> [left; right] <;> exact Fin.ext (by omega)
        · rintro (rfl | rfl)
          · refine ⟨?_, by rw [chainSup_iff]; right; dsimp only; omega⟩
            rw [adjCN_iff_cases]; dsimp only
            by_cases h5 : j.val = 5
            · right; right; right; right; left; omega
            · by_cases h7 : j.val = 7
              · right; right; right; right; right; right; left; omega
              · right; right; right; right; right; right; right; left; omega
          · refine ⟨?_, by rw [chainSup_iff]; right; dsimp only; omega⟩
            rw [adjCN_iff_cases]; dsimp only
            by_cases h5 : j.val = 5
            · right; right; right; right; right; right; right; right; right; right; right; right; right; left; omega
            · right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; omega
      rw [hset, Finset.card_pair (by intro h; have := congrArg Fin.val h; simp at this)]
      have hne : j.val ≠ 2 * M + 1 := by omega
      simp [hne, zmod2_two_eq_zero]
    · by_cases hjtop : j.val = 2 * M + 1
      · have hset : (Finset.univ.filter fun i : Fin N =>
            adjCN i.val j.val = true ∧ chainSup M i.val = true) = {⟨2 * M, by omega⟩} := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro ⟨hadj, hsup⟩
            rw [adjCN_iff_cases] at hadj; rw [chainSup_iff] at hsup
            exact Fin.ext (by dsimp only; omega)
          · rintro rfl
            refine ⟨?_, by rw [chainSup_iff]; right; dsimp only; omega⟩
            rw [adjCN_iff_cases]; dsimp only
            by_cases h3 : M = 3
            · right; right; right; right; right; right; left; omega
            · right; right; right; right; right; right; right; left; omega
        rw [hset, Finset.card_singleton]
        simp [hjtop]
      · have hset : (Finset.univ.filter fun i : Fin N =>
            adjCN i.val j.val = true ∧ chainSup M i.val = true) = ∅ := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
            not_and, adjCN_iff_cases, chainSup_iff]
          omega
        rw [hset, Finset.card_empty]
        simp [hjtop]

/-- Universal odd radical vector `r_{2k+1} = {1, 4, 6, ..., 2k}` in `F_2^{2k+1}`. -/
def radOdd (k : ℕ) : Fin (2 * k + 1) → ZMod 2 := chainVec (2 * k + 1) k

/-- **Universal odd-rank radical & quadratic alternation theorem (`N = 2k + 1 >= 9` to infinity, `run 1565`):**
for EVERY `k >= 4`, `radOdd k` is a nonzero vector in `rad(omegaEN (2*k + 1))` with
`quadEN (2*k + 1) (radOdd k) = (k : ZMod 2)`:
* `N = 1 mod 4` (`k` even: `E_9, E_{13}, E_{17}, ...`): `q(r_N) = 0`, staying inside `O^{+-}(2k, 2)`.
* `N = 3 mod 4` (`k` odd: `E_{11}, E_{15}, E_{19}, ...`): `q(r_N) = 1`, widening to `Sp(2k, 2)`. -/
theorem odd_EN_radical_and_quad_alternation (k : ℕ) (hk : 4 ≤ k) :
    radOdd k ≠ 0 ∧
    (∀ y : Fin (2 * k + 1) → ZMod 2, omegaEN (2 * k + 1) (radOdd k) y = 0) ∧
    quadEN (2 * k + 1) (radOdd k) = (k : ZMod 2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    have h1 := congrFun h0 ⟨1, by omega⟩
    simp [radOdd, chainVec, chainSup] at h1
  · refine omegaEN_eq_zero_of_basis (2 * k + 1) (radOdd k) fun j => ?_
    rw [radOdd, omegaEN_chainVec_single (2 * k + 1) k (by omega) (by omega) j]
    have hne : j.val ≠ 2 * k + 1 := by omega
    simp [hne]
  · exact quadEN_chainVec (2 * k + 1) k (by omega) (by omega)

/-- Explicit universal symplectic basis `(sympA k r, sympB k r)` (`r : Fin k`) of `E_{2k}` (`k >= 4`):
* `r = 0..3`: the `E_8` core pairs `({0}, {2})`, `({1}, {0, 3})`, `({1, 4}, {5})`, `({1, 4, 6}, {7})`;
* `r >= 4`: the tail pairs `(chainVec (2*k) r, e_{2*r + 1})` (`r = 4..k-1`). -/
def sympA (k : ℕ) (hk : 4 ≤ k) (r : Fin k) : Fin (2 * k) → ZMod 2 :=
  if r.val = 0 then Pi.single ⟨0, by omega⟩ 1
  else if r.val = 1 then Pi.single ⟨1, by omega⟩ 1
  else if r.val = 2 then Pi.single ⟨1, by omega⟩ 1 + Pi.single ⟨4, by omega⟩ 1
  else chainVec (2 * k) r.val

def sympB (k : ℕ) (hk : 4 ≤ k) (r : Fin k) : Fin (2 * k) → ZMod 2 :=
  if r.val = 0 then Pi.single ⟨2, by omega⟩ 1
  else if r.val = 1 then Pi.single ⟨0, by omega⟩ 1 + Pi.single ⟨3, by omega⟩ 1
  else if r.val = 2 then Pi.single ⟨5, by omega⟩ 1
  else Pi.single ⟨2 * r.val + 1, by omega⟩ 1

private lemma sympA_0 (k : ℕ) (hk : 4 ≤ k) (r : Fin k) (h : r.val = 0) :
    sympA k hk r = Pi.single ⟨0, by omega⟩ 1 := by unfold sympA; simp [h]
private lemma sympA_1 (k : ℕ) (hk : 4 ≤ k) (r : Fin k) (h : r.val = 1) :
    sympA k hk r = Pi.single ⟨1, by omega⟩ 1 := by unfold sympA; simp [h]
private lemma sympA_2 (k : ℕ) (hk : 4 ≤ k) (r : Fin k) (h : r.val = 2) :
    sympA k hk r = Pi.single ⟨1, by omega⟩ 1 + Pi.single ⟨4, by omega⟩ 1 := by unfold sympA; simp [h]
private lemma sympA_ge3 (k : ℕ) (hk : 4 ≤ k) (r : Fin k) (h : 3 ≤ r.val) :
    sympA k hk r = chainVec (2 * k) r.val := by
  unfold sympA
  have h0 : r.val ≠ 0 := by omega
  have h1 : r.val ≠ 1 := by omega
  have h2 : r.val ≠ 2 := by omega
  simp [h0, h1, h2]

private lemma sympB_0 (k : ℕ) (hk : 4 ≤ k) (r : Fin k) (h : r.val = 0) :
    sympB k hk r = Pi.single ⟨2, by omega⟩ 1 := by unfold sympB; simp [h]
private lemma sympB_1 (k : ℕ) (hk : 4 ≤ k) (r : Fin k) (h : r.val = 1) :
    sympB k hk r = Pi.single ⟨0, by omega⟩ 1 + Pi.single ⟨3, by omega⟩ 1 := by unfold sympB; simp [h]
private lemma sympB_2 (k : ℕ) (hk : 4 ≤ k) (r : Fin k) (h : r.val = 2) :
    sympB k hk r = Pi.single ⟨5, by omega⟩ 1 := by unfold sympB; simp [h]
private lemma sympB_ge3 (k : ℕ) (hk : 4 ≤ k) (r : Fin k) (h : 3 ≤ r.val) :
    sympB k hk r = Pi.single ⟨2 * r.val + 1, by omega⟩ 1 := by
  unfold sympB
  have h0 : r.val ≠ 0 := by omega
  have h1 : r.val ≠ 1 := by omega
  have h2 : r.val ≠ 2 := by omega
  simp [h0, h1, h2]

private lemma omegaEN_symp_exact (k : ℕ) (hk : 4 ≤ k) (r s : Fin k) :
    omegaEN (2 * k) (sympA k hk r) (sympA k hk s) = 0 ∧
    omegaEN (2 * k) (sympB k hk r) (sympB k hk s) = 0 ∧
    omegaEN (2 * k) (sympA k hk r) (sympB k hk s) = if r = s then 1 else 0 := by
  have hsingle := omegaEN_single_single (2 * k)
  have hch_ch : ∀ M1 M2 : ℕ, 3 ≤ M1 → 2 * M1 < 2 * k → 3 ≤ M2 → 2 * M2 < 2 * k →
      omegaEN (2 * k) (chainVec (2 * k) M1) (chainVec (2 * k) M2) = 0 := by
    intro M1 M2 hM1 h1 hM2 h2
    unfold omegaEN chainVec
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    by_cases hadj : adjCN i.val j.val = true
    · by_cases hi : chainSup M1 i.val = true
      · by_cases hj : chainSup M2 j.val = true
        · have hi' : chainSup (max M1 M2) i.val = true := by
            rw [chainSup_iff] at hi ⊢; omega
          have hj' : chainSup (max M1 M2) j.val = true := by
            rw [chainSup_iff] at hj ⊢; omega
          have hfalse := chainSup_independent (max M1 M2) i.val j.val hi' hj'
          rw [hadj] at hfalse; cases hfalse
        · simp [hadj, hj]
      · simp [hadj, hi]
    · simp [hadj]
  have hch_s : ∀ (M : ℕ) (hM : 3 ≤ M) (hMN : 2 * M < 2 * k) (a : Fin (2 * k)),
      a.val ≠ 2 * M + 1 →
      omegaEN (2 * k) (Pi.single a 1) (chainVec (2 * k) M) = 0 := by
    intro M hM hMN a hne
    rw [(quadEN_polar (2 * k) _ _).2.1, omegaEN_chainVec_single (2 * k) M hM hMN a]
    simp [hne]
  have hodd_adj : ∀ a b : ℕ, (a = 2 ∨ a = 0 ∨ a = 3 ∨ a = 5 ∨ (7 ≤ a ∧ a % 2 = 1)) →
      (7 ≤ b ∧ b % 2 = 1) → adjCN a b = false := by
    intro a b ha hb
    cases h : adjCN a b
    · rfl
    · rw [adjCN_iff_cases] at h; omega
  have hlow_odd : ∀ a b : ℕ, a ≤ 4 → 7 ≤ b → adjCN a b = false := by
    intro a b ha hb
    cases h : adjCN a b
    · rfl
    · rw [adjCN_iff_cases] at h; omega
  have hself : ∀ x : Fin (2 * k) → ZMod 2, omegaEN (2 * k) x x = 0 :=
    fun x => (quadEN_polar (2 * k) x x).1
  have hAA_aux : ∀ (r s : Fin k), r.val ≤ s.val →
      omegaEN (2 * k) (sympA k hk r) (sympA k hk s) = 0 := by
    intro r s hrs
    have hrlt := r.isLt; have hslt := s.isLt
    by_cases hr0 : r.val = 0
    · rw [sympA_0 k hk r hr0]
      by_cases hs0 : s.val = 0
      · rw [sympA_0 k hk s hs0]; exact hself _
      · by_cases hs1 : s.val = 1
        · rw [sympA_1 k hk s hs1, hsingle]; simp [adjCN, adjCNDir]
        · by_cases hs2 : s.val = 2
          · rw [sympA_2 k hk s hs2, omegaEN_add_right, hsingle, hsingle]; simp [adjCN, adjCNDir]
          · rw [sympA_ge3 k hk s (by omega)]
            exact hch_s s.val (by omega) (by omega) ⟨0, by omega⟩ (by dsimp only; omega)
    · by_cases hr1 : r.val = 1
      · rw [sympA_1 k hk r hr1]
        by_cases hs1 : s.val = 1
        · rw [sympA_1 k hk s hs1]; exact hself _
        · by_cases hs2 : s.val = 2
          · rw [sympA_2 k hk s hs2, omegaEN_add_right, hsingle, hsingle]; simp [adjCN, adjCNDir]
          · rw [sympA_ge3 k hk s (by omega)]
            exact hch_s s.val (by omega) (by omega) ⟨1, by omega⟩ (by dsimp only; omega)
      · by_cases hr2 : r.val = 2
        · rw [sympA_2 k hk r hr2]
          by_cases hs2 : s.val = 2
          · rw [sympA_2 k hk s hs2]; exact hself _
          · rw [sympA_ge3 k hk s (by omega), omegaEN_add_left,
                hch_s s.val (by omega) (by omega) ⟨1, by omega⟩ (by dsimp only; omega),
                hch_s s.val (by omega) (by omega) ⟨4, by omega⟩ (by dsimp only; omega), add_zero]
        · rw [sympA_ge3 k hk r (by omega), sympA_ge3 k hk s (by omega)]
          exact hch_ch r.val s.val (by omega) (by omega) (by omega) (by omega)
  have hAA : omegaEN (2 * k) (sympA k hk r) (sympA k hk s) = 0 := by
    rcases le_total r.val s.val with h | h
    · exact hAA_aux r s h
    · rw [(quadEN_polar (2 * k) _ _).2.1]; exact hAA_aux s r h
  have hBB_aux : ∀ (r s : Fin k), r.val ≤ s.val →
      omegaEN (2 * k) (sympB k hk r) (sympB k hk s) = 0 := by
    intro r s hrs
    have hrlt := r.isLt; have hslt := s.isLt
    by_cases hr0 : r.val = 0
    · rw [sympB_0 k hk r hr0]
      by_cases hs0 : s.val = 0
      · rw [sympB_0 k hk s hs0]; exact hself _
      · by_cases hs1 : s.val = 1
        · rw [sympB_1 k hk s hs1, omegaEN_add_right, hsingle, hsingle]; simp [adjCN, adjCNDir, zmod2_add_self]
        · by_cases hs2 : s.val = 2
          · rw [sympB_2 k hk s hs2, hsingle]; simp [adjCN, adjCNDir]
          · rw [sympB_ge3 k hk s (by omega), hsingle]
            simp [hodd_adj 2 (2 * s.val + 1) (Or.inl rfl) ⟨by omega, by omega⟩]
    · by_cases hr1 : r.val = 1
      · rw [sympB_1 k hk r hr1]
        by_cases hs1 : s.val = 1
        · rw [sympB_1 k hk s hs1]; exact hself _
        · by_cases hs2 : s.val = 2
          · rw [sympB_2 k hk s hs2, omegaEN_add_left, hsingle, hsingle]; simp [adjCN, adjCNDir]
          · rw [sympB_ge3 k hk s (by omega), omegaEN_add_left, hsingle, hsingle]
            simp [hodd_adj 0 (2 * s.val + 1) (Or.inr (Or.inl rfl)) ⟨by omega, by omega⟩,
                  hodd_adj 3 (2 * s.val + 1) (Or.inr (Or.inr (Or.inl rfl))) ⟨by omega, by omega⟩]
      · by_cases hr2 : r.val = 2
        · rw [sympB_2 k hk r hr2]
          by_cases hs2 : s.val = 2
          · rw [sympB_2 k hk s hs2]; exact hself _
          · rw [sympB_ge3 k hk s (by omega), hsingle]
            simp [hodd_adj 5 (2 * s.val + 1) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) ⟨by omega, by omega⟩]
        · rw [sympB_ge3 k hk r (by omega), sympB_ge3 k hk s (by omega), hsingle]
          simp [hodd_adj (2 * r.val + 1) (2 * s.val + 1)
            (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))) ⟨by omega, by omega⟩]
  have hBB : omegaEN (2 * k) (sympB k hk r) (sympB k hk s) = 0 := by
    rcases le_total r.val s.val with h | h
    · exact hBB_aux r s h
    · rw [(quadEN_polar (2 * k) _ _).2.1]; exact hBB_aux s r h
  have hAB : omegaEN (2 * k) (sympA k hk r) (sympB k hk s) = if r = s then 1 else 0 := by
    have hrlt := r.isLt; have hslt := s.isLt
    by_cases hr0 : r.val = 0
    · rw [sympA_0 k hk r hr0]
      by_cases hs0 : s.val = 0
      · have heq : r = s := Fin.ext (by omega)
        rw [sympB_0 k hk s hs0, hsingle]; simp [heq, adjCN, adjCNDir]
      · have hne : r ≠ s := fun h => hs0 (by rw [← h, hr0])
        simp only [hne, ite_false]
        by_cases hs1 : s.val = 1
        · rw [sympB_1 k hk s hs1, omegaEN_add_right, hsingle, hsingle]; simp [adjCN, adjCNDir]
        · by_cases hs2 : s.val = 2
          · rw [sympB_2 k hk s hs2, hsingle]; simp [adjCN, adjCNDir]
          · rw [sympB_ge3 k hk s (by omega), hsingle]
            simp [hlow_odd 0 (2 * s.val + 1) (by omega) (by omega)]
    · by_cases hr1 : r.val = 1
      · rw [sympA_1 k hk r hr1]
        by_cases hs0 : s.val = 0
        · have hne : r ≠ s := fun h => hr0 (by rw [h, hs0])
          rw [sympB_0 k hk s hs0, hsingle]; simp [hne, adjCN, adjCNDir]
        · by_cases hs1 : s.val = 1
          · have heq : r = s := Fin.ext (by omega)
            rw [sympB_1 k hk s hs1, omegaEN_add_right, hsingle, hsingle]; simp [heq, adjCN, adjCNDir]
          · have hne : r ≠ s := fun h => hs1 (by rw [← h, hr1])
            simp only [hne, ite_false]
            by_cases hs2 : s.val = 2
            · rw [sympB_2 k hk s hs2, hsingle]; simp [adjCN, adjCNDir]
            · rw [sympB_ge3 k hk s (by omega), hsingle]
              simp [hlow_odd 1 (2 * s.val + 1) (by omega) (by omega)]
      · by_cases hr2 : r.val = 2
        · rw [sympA_2 k hk r hr2]
          by_cases hs0 : s.val = 0
          · have hne : r ≠ s := fun h => hr0 (by rw [h, hs0])
            rw [sympB_0 k hk s hs0, omegaEN_add_left, hsingle, hsingle]; simp [hne, adjCN, adjCNDir]
          · by_cases hs1 : s.val = 1
            · have hne : r ≠ s := fun h => hr1 (by rw [h, hs1])
              rw [sympB_1 k hk s hs1, omegaEN_add_left, omegaEN_add_right,
                  omegaEN_add_right, hsingle, hsingle, hsingle, hsingle]; simp [hne, adjCN, adjCNDir, zmod2_add_self]
            · by_cases hs2 : s.val = 2
              · have heq : r = s := Fin.ext (by omega)
                rw [sympB_2 k hk s hs2, omegaEN_add_left, hsingle, hsingle]; simp [heq, adjCN, adjCNDir]
              · have hne : r ≠ s := fun h => hs2 (by rw [← h, hr2])
                rw [sympB_ge3 k hk s (by omega), omegaEN_add_left, hsingle, hsingle]
                simp [hne, hlow_odd 1 (2 * s.val + 1) (by omega) (by omega),
                      hlow_odd 4 (2 * s.val + 1) (by omega) (by omega)]
        · have hrge : 3 ≤ r.val := by omega
          rw [sympA_ge3 k hk r hrge]
          by_cases hs0 : s.val = 0
          · have hne : r ≠ s := fun h => hr0 (by rw [h, hs0])
            rw [sympB_0 k hk s hs0,
                omegaEN_chainVec_single (2 * k) r.val hrge (by omega) ⟨2, by omega⟩]
            have : (2 : ℕ) ≠ 2 * r.val + 1 := by omega
            simp [hne, this]
          · by_cases hs1 : s.val = 1
            · have hne : r ≠ s := fun h => hr1 (by rw [h, hs1])
              rw [sympB_1 k hk s hs1, omegaEN_add_right,
                  omegaEN_chainVec_single (2 * k) r.val hrge (by omega) ⟨0, by omega⟩,
                  omegaEN_chainVec_single (2 * k) r.val hrge (by omega) ⟨3, by omega⟩]
              have h2 : (3 : ℕ) ≠ 2 * r.val + 1 := by omega
              simp [hne, h2]
            · by_cases hs2 : s.val = 2
              · have hne : r ≠ s := fun h => hr2 (by rw [h, hs2])
                rw [sympB_2 k hk s hs2,
                    omegaEN_chainVec_single (2 * k) r.val hrge (by omega) ⟨5, by omega⟩]
                have h1 : (5 : ℕ) ≠ 2 * r.val + 1 := by omega
                simp [hne, h1]
              · rw [sympB_ge3 k hk s (by omega),
                    omegaEN_chainVec_single (2 * k) r.val hrge (by omega) ⟨2 * s.val + 1, by omega⟩]
                by_cases hrs : r = s
                · subst hrs; simp
                · have hne : 2 * s.val + 1 ≠ 2 * r.val + 1 := by
                    intro h; exact hrs (Fin.ext (by omega))
                  dsimp only; simp only [hne, hrs, ite_false]
  exact ⟨hAA, hBB, hAB⟩

private lemma quadEN_single (N : ℕ) (a : Fin N) :
    quadEN N (Pi.single (M := fun _ => ZMod 2) a 1) = 1 := by
  unfold quadEN
  have h1 : (∑ i : Fin N, (Pi.single (M := fun _ => ZMod 2) a 1) i) = 1 := by
    rw [Finset.sum_eq_single a]
    · simp
    · intro i _ hne; simp [Pi.single_eq_of_ne hne]
    · intro h; exact (h (Finset.mem_univ a)).elim
  have h2 : (∑ i : Fin N, ∑ j : Fin N,
      if i.val < j.val ∧ adjCN i.val j.val = true then
        (Pi.single (M := fun _ => ZMod 2) a 1) i * (Pi.single (M := fun _ => ZMod 2) a 1) j else 0) = 0 := by
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    by_cases hc : i.val < j.val ∧ adjCN i.val j.val = true
    · by_cases hi : i = a
      · subst hi
        have hne : j ≠ i := fun h => by rw [h] at hc; exact Nat.lt_irrefl _ hc.1
        simp [hc, hne]
      · simp [hc, Pi.single_apply, hi]
    · simp only [hc, ite_false]
  rw [h1, h2, add_zero]

private lemma quadEN_symp_pair (k : ℕ) (hk : 4 ≤ k) (r : Fin k) :
    quadEN (2 * k) (sympA k hk r) * quadEN (2 * k) (sympB k hk r) =
      if r.val = 0 then 1
      else if r.val = 1 then 0
      else if r.val = 2 then 0
      else (r.val : ZMod 2) := by
  by_cases hr0 : r.val = 0
  · rw [sympA_0 k hk r hr0, sympB_0 k hk r hr0, quadEN_single, quadEN_single, mul_one]; simp [hr0]
  · by_cases hr1 : r.val = 1
    · rw [sympA_1 k hk r hr1, sympB_1 k hk r hr1,
          quadEN_single, one_mul, (quadEN_polar (2 * k) _ _).2.2,
          quadEN_single, quadEN_single, omegaEN_single_single]
      have h03 : adjCN 0 3 = false := by decide
      simp [hr1, h03, zmod2_add_self]
    · by_cases hr2 : r.val = 2
      · rw [sympA_2 k hk r hr2, sympB_2 k hk r hr2,
            quadEN_single, mul_one, (quadEN_polar (2 * k) _ _).2.2,
            quadEN_single, quadEN_single, omegaEN_single_single]
        have h14 : adjCN 1 4 = false := by decide
        simp [hr2, h14, zmod2_add_self]
      · have hrge : 3 ≤ r.val := by omega
        rw [sympA_ge3 k hk r hrge, sympB_ge3 k hk r hrge, quadEN_single, mul_one]
        simp only [hr0, hr1, hr2, ite_false]
        exact quadEN_chainVec (2 * k) r.val hrge (by omega)

private lemma sum_zmod2_range (n : ℕ) :
    (∑ i ∈ Finset.range n, (i : ZMod 2)) = (((n / 2 : ℕ) : ZMod 2)) := by
  induction n with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      have hmod : m % 2 = 0 ∨ m % 2 = 1 := by omega
      rcases hmod with h0 | h1
      · have hdiv : (m + 1) / 2 = m / 2 := by omega
        have hm0 : (m : ZMod 2) = 0 := by
          rw [ZMod.natCast_eq_zero_iff]; exact Nat.dvd_of_mod_eq_zero h0
        rw [hdiv, hm0, add_zero]
      · have hdiv : (m + 1) / 2 = m / 2 + 1 := by omega
        have hm1 : (m : ZMod 2) = 1 := by
          have : m = 2 * (m / 2) + 1 := by omega
          conv_lhs => rw [this]
          push_cast; rw [zmod2_two_eq_zero, zero_mul, zero_add]
        rw [hdiv, hm1]; push_cast; rfl

/-- Arf invariant of `E_{2k}` (`k >= 4`) computed on the certified symplectic basis `(sympA, sympB)`. -/
def arfEN (k : ℕ) (hk : 4 ≤ k) : ZMod 2 :=
  ∑ r : Fin k, quadEN (2 * k) (sympA k hk r) * quadEN (2 * k) (sympB k hk r)

/-- **Universal Period-8 Bott Periodicity Theorem for ALL `E_{2k}` (`k >= 4` to infinity, `run 1565`):**
for EVERY `k >= 4`:
1. `(sympA k hk r, sympB k hk r)` (`r : Fin k`) is an exact orthogonal symplectic basis of `(F_2^{2k}, omegaEN (2*k))`;
2. `arfEN k hk = (((k - 4) / 2 : ℕ) : ZMod 2)`, which has **exact period 4 in `k` (period 8 in `N = 2k`)**:
   * `N = 0, 2 mod 8` (`E_8, E_{10}, E_{16}, E_{18}, ...`): `Arf = 0` (`2^{1+N}_+`, `O^+(N, 2)`, real `SO(2^{N/2})`);
   * `N = 4, 6 mod 8` (`E_{12}, E_{14}, E_{20}, E_{22}, ...`): `Arf = 1` (`2^{1+N}_-`, `O^-(N, 2)`, quaternionic `SU(2^{N/2})`). -/
theorem even_EN_symplectic_basis_and_Bott_period_8 (k : ℕ) (hk : 4 ≤ k) :
    (∀ r s : Fin k,
      omegaEN (2 * k) (sympA k hk r) (sympA k hk s) = 0 ∧
      omegaEN (2 * k) (sympB k hk r) (sympB k hk s) = 0 ∧
      omegaEN (2 * k) (sympA k hk r) (sympB k hk s) = if r = s then 1 else 0) ∧
    arfEN k hk = (((k - 4) / 2 : ℕ) : ZMod 2) ∧
    (arfEN k hk = 0 ↔ (2 * k) % 8 = 0 ∨ (2 * k) % 8 = 2) ∧
    (arfEN k hk = 1 ↔ (2 * k) % 8 = 4 ∨ (2 * k) % 8 = 6) := by
  have hsymp := omegaEN_symp_exact k hk
  have harf : arfEN k hk = (((k - 4) / 2 : ℕ) : ZMod 2) := by
    unfold arfEN
    have hstep : (∑ r : Fin k, quadEN (2 * k) (sympA k hk r) * quadEN (2 * k) (sympB k hk r)) =
        ∑ r ∈ Finset.range k,
          (if r = 0 then (1 : ZMod 2) else if r = 1 then 0 else if r = 2 then 0 else (r : ZMod 2)) := by
      rw [← Fin.sum_univ_eq_sum_range (fun r =>
        if r = 0 then (1 : ZMod 2) else if r = 1 then 0 else if r = 2 then 0 else (r : ZMod 2)) k]
      exact Finset.sum_congr rfl fun r _ => quadEN_symp_pair k hk r
    rw [hstep]
    have hsplit : Finset.range k = Finset.range 4 ∪ (Finset.Ico 4 k) := by
      ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    rw [hsplit, Finset.sum_union (by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2; omega)]
    have hcore : (∑ r ∈ Finset.range 4,
        (if r = 0 then (1 : ZMod 2) else if r = 1 then 0 else if r = 2 then 0 else (r : ZMod 2))) = 0 := by
      decide
    rw [hcore, zero_add]
    have htail : (∑ r ∈ Finset.Ico 4 k,
        (if r = 0 then (1 : ZMod 2) else if r = 1 then 0 else if r = 2 then 0 else (r : ZMod 2))) =
        ∑ m ∈ Finset.range (k - 4), (m : ZMod 2) := by
      refine Finset.sum_bij (fun r _ => r - 4) ?_ ?_ ?_ ?_
      · intro r hr; simp only [Finset.mem_Ico, Finset.mem_range] at hr ⊢; omega
      · intro a ha b hb hab; simp only [Finset.mem_Ico] at ha hb; omega
      · intro m hm; simp only [Finset.mem_range] at hm
        exact ⟨m + 4, by simp only [Finset.mem_Ico]; omega, by omega⟩
      · intro r hr
        simp only [Finset.mem_Ico] at hr
        have h0 : r ≠ 0 := by omega
        have h1 : r ≠ 1 := by omega
        have h2 : r ≠ 2 := by omega
        simp only [h0, h1, h2, ite_false]
        have hr4 : r = (r - 4) + 4 := by omega
        conv_lhs => rw [hr4]
        push_cast
        have h40 : (4 : ZMod 2) = 0 := by decide
        rw [h40, add_zero]
    rw [htail, sum_zmod2_range]
  have h0 : arfEN k hk = 0 ↔ (2 * k) % 8 = 0 ∨ (2 * k) % 8 = 2 := by
    rw [harf, ZMod.natCast_eq_zero_iff]
    constructor <;> intro h <;> omega
  have h1 : arfEN k hk = 1 ↔ (2 * k) % 8 = 4 ∨ (2 * k) % 8 = 6 := by
    rw [harf]
    have hcases := zmod2_eq_zero_or_one (((k - 4) / 2 : ℕ) : ZMod 2)
    constructor
    · intro hz
      have hne0 : (((k - 4) / 2 : ℕ) : ZMod 2) ≠ 0 := by rw [hz]; decide
      simp only [ne_eq, ZMod.natCast_eq_zero_iff] at hne0
      omega
    · intro hm
      have hne0 : ¬ (2 ∣ (k - 4) / 2) := by omega
      rw [← ZMod.natCast_eq_zero_iff] at hne0
      exact hcases.resolve_left hne0
  exact ⟨hsymp, harf, h0, h1⟩

/-- Exact `E_{12}` quadratic form evaluated directly over the `12` vertices and `11` edges of `adjCN`:
fast O(1) bit-level formula (proved identically equal to the double-fold `quad12Fold` below). -/
def quad12Fast (x : ℕ) : Bool :=
  let b := fun i => x.testBit i
  xor (xor (xor (xor (xor (b 0) (b 1)) (xor (b 2) (b 3)))
           (xor (xor (b 4) (b 5)) (xor (b 6) (b 7))))
           (xor (xor (b 8) (b 9)) (xor (b 10) (b 11))))
      (xor (xor (xor (b 0 && b 2) (b 1 && b 3)) (xor (b 2 && b 3) (b 3 && b 4)))
           (xor (xor (xor (b 4 && b 5) (b 5 && b 6)) (xor (b 6 && b 7) (b 7 && b 8)))
                (xor (xor (b 8 && b 9) (b 9 && b 10)) (b 10 && b 11))))

private def quad12Fold (x : ℕ) : Bool :=
  (List.finRange 12).foldl (fun acc i =>
    if x.testBit i.val then
      (List.finRange 12).foldl (fun acc2 j =>
        if i.val < j.val && x.testBit j.val && adjCN i.val j.val then !acc2 else acc2) (!acc)
    else acc) false

private lemma symp_linear_indep (k : ℕ) (hk : 4 ≤ k) :
    LinearIndependent (ZMod 2) (fun p : Fin k ⊕ Fin k =>
      match p with | Sum.inl r => sympA k hk r | Sum.inr r => sympB k hk r) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg p
  have hpair : ∀ y : Fin (2 * k) → ZMod 2,
      ∑ q : Fin k ⊕ Fin k, g q * omegaEN (2 * k)
        (match q with | Sum.inl r => sympA k hk r | Sum.inr r => sympB k hk r) y = 0 := by
    intro y
    have hlin : omegaEN (2 * k) (∑ q : Fin k ⊕ Fin k, g q •
        (match q with | Sum.inl r => sympA k hk r | Sum.inr r => sympB k hk r)) y =
        ∑ q : Fin k ⊕ Fin k, g q * omegaEN (2 * k)
          (match q with | Sum.inl r => sympA k hk r | Sum.inr r => sympB k hk r) y := by
      have hsum : ∀ (S : Finset (Fin k ⊕ Fin k)),
          omegaEN (2 * k) (∑ q ∈ S, g q •
            (match q with | Sum.inl r => sympA k hk r | Sum.inr r => sympB k hk r)) y =
          ∑ q ∈ S, g q * omegaEN (2 * k)
            (match q with | Sum.inl r => sympA k hk r | Sum.inr r => sympB k hk r) y := by
        intro S
        induction S using Finset.induction_on with
        | empty =>
            simp only [Finset.sum_empty]
            unfold omegaEN; simp
        | insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha, omegaEN_add_left, ih]
            congr 1
            rcases zmod2_eq_zero_or_one (g a) with hc | hc
            · rw [hc, zero_smul, zero_mul]; unfold omegaEN; simp
            · rw [hc, one_smul, one_mul]
      exact hsum Finset.univ
    rw [← hlin, hg]
    unfold omegaEN; simp
  cases p with
  | inl r =>
      have h := hpair (sympB k hk r)
      rw [Fintype.sum_sum_type] at h
      have h1 : (∑ s : Fin k, g (Sum.inl s) * omegaEN (2 * k) (sympA k hk s) (sympB k hk r)) =
          g (Sum.inl r) := by
        rw [Finset.sum_eq_single r]
        · rw [(omegaEN_symp_exact k hk r r).2.2]; simp
        · intro s _ hne; rw [(omegaEN_symp_exact k hk s r).2.2]; simp [hne]
        · intro hm; exact (hm (Finset.mem_univ r)).elim
      have h2 : (∑ s : Fin k, g (Sum.inr s) * omegaEN (2 * k) (sympB k hk s) (sympB k hk r)) = 0 := by
        refine Finset.sum_eq_zero fun s _ => ?_
        rw [(omegaEN_symp_exact k hk s r).2.1, mul_zero]
      rw [h1, h2, add_zero] at h
      exact h
  | inr r =>
      have h := hpair (sympA k hk r)
      rw [Fintype.sum_sum_type] at h
      have h1 : (∑ s : Fin k, g (Sum.inl s) * omegaEN (2 * k) (sympA k hk s) (sympA k hk r)) = 0 := by
        refine Finset.sum_eq_zero fun s _ => ?_
        rw [(omegaEN_symp_exact k hk s r).1, mul_zero]
      have h2 : (∑ s : Fin k, g (Sum.inr s) * omegaEN (2 * k) (sympB k hk s) (sympA k hk r)) =
          g (Sum.inr r) := by
        rw [Finset.sum_eq_single r]
        · rw [(quadEN_polar (2 * k) _ _).2.1, (omegaEN_symp_exact k hk r r).2.2]; simp
        · intro s _ hne
          rw [(quadEN_polar (2 * k) _ _).2.1, (omegaEN_symp_exact k hk r s).2.2]
          simp [Ne.symm hne]
        · intro hm; exact (hm (Finset.mem_univ r)).elim
      rw [h1, h2, zero_add] at h
      exact h

/-- **Universal nondegeneracy of `E_{2k}` (`k >= 4`) and exact `E_{12}` `2,080 / 2,016` split (`run 1561`, `run 1565`):**
for EVERY `k >= 4`, `omegaEN (2*k)` is nondegenerate (`rad = 0`); and on `F_2^{12}` (`4,096` vectors),
`Arf(E_{12}) = 1` flips the skew/symmetric balance to **`2,080`** vectors with `q_{12} = 1` vs
**`2,016`** vectors with `q_{12} = 0` (`2,080 > 2,016 = dim so(64)`!). -/
theorem even_EN_nondegenerate_and_E12_counts :
    (∀ (k : ℕ) (_hk : 4 ≤ k) (x : Fin (2 * k) → ZMod 2),
      (∀ y : Fin (2 * k) → ZMod 2, omegaEN (2 * k) x y = 0) → x = 0) ∧
    ((List.finRange 4096).filter fun x => quad12Fast x.val).length = 2080 ∧
    ((List.finRange 4096).filter fun x => !quad12Fast x.val).length = 2016 := by
  have h2080 : ((List.finRange 4096).filter fun x => quad12Fast x.val).length = 2080 := by
    decide +kernel
  have h2016 : ((List.finRange 4096).filter fun x => !quad12Fast x.val).length = 2016 := by
    decide +kernel
  refine ⟨?_, h2080, h2016⟩
  intro k hk x hrad
  let v := fun p : Fin k ⊕ Fin k =>
    match p with | Sum.inl r => sympA k hk r | Sum.inr r => sympB k hk r
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have _ : Nonempty (Fin k ⊕ Fin k) := ⟨Sum.inl ⟨0, by omega⟩⟩
  have hli : LinearIndependent (ZMod 2) v := symp_linear_indep k hk
  have hcard : Fintype.card (Fin k ⊕ Fin k) = Module.finrank (ZMod 2) (Fin (2 * k) → ZMod 2) := by
    simp; omega
  let hbas := basisOfLinearIndependentOfCardEqFinrank hli hcard
  have hrepr := hbas.sum_repr x
  have hsum_eq : (∑ q : Fin k ⊕ Fin k, hbas.repr x q • v q) = x := by
    simpa [hbas, coe_basisOfLinearIndependentOfCardEqFinrank] using hrepr
  have hcoef : ∀ p : Fin k ⊕ Fin k, hbas.repr x p = 0 := by
    intro p
    have hzero : ∀ y : Fin (2 * k) → ZMod 2,
        ∑ q : Fin k ⊕ Fin k, hbas.repr x q * omegaEN (2 * k) (v q) y = 0 := by
      intro y
      have hlin : omegaEN (2 * k) (∑ q : Fin k ⊕ Fin k, hbas.repr x q • v q) y =
          ∑ q : Fin k ⊕ Fin k, hbas.repr x q * omegaEN (2 * k) (v q) y := by
        have hsum : ∀ (S : Finset (Fin k ⊕ Fin k)),
            omegaEN (2 * k) (∑ q ∈ S, hbas.repr x q • v q) y =
            ∑ q ∈ S, hbas.repr x q * omegaEN (2 * k) (v q) y := by
          intro S
          induction S using Finset.induction_on with
          | empty => simp only [Finset.sum_empty]; unfold omegaEN; simp
          | insert a s ha ih =>
              rw [Finset.sum_insert ha, Finset.sum_insert ha, omegaEN_add_left, ih]
              have hterm : omegaEN (2 * k) (hbas.repr x a • v a) y = hbas.repr x a * omegaEN (2 * k) (v a) y := by
                rcases zmod2_eq_zero_or_one (hbas.repr x a) with hc | hc
                · rw [hc, zero_smul, zero_mul]; unfold omegaEN; simp
                · rw [hc, one_smul, one_mul]
              rw [hterm]
        exact hsum Finset.univ
      rw [← hlin, hsum_eq, hrad y]
    cases p with
    | inl r =>
        have h := hzero (sympB k hk r)
        rw [Fintype.sum_sum_type] at h
        have h1 : (∑ s : Fin k, hbas.repr x (Sum.inl s) * omegaEN (2 * k) (sympA k hk s) (sympB k hk r)) =
            hbas.repr x (Sum.inl r) := by
          rw [Finset.sum_eq_single r]
          · rw [(omegaEN_symp_exact k hk r r).2.2]; simp
          · intro s _ hne; rw [(omegaEN_symp_exact k hk s r).2.2]; simp [hne]
          · intro hm; exact (hm (Finset.mem_univ r)).elim
        have h2 : (∑ s : Fin k, hbas.repr x (Sum.inr s) * omegaEN (2 * k) (sympB k hk s) (sympB k hk r)) = 0 := by
          refine Finset.sum_eq_zero fun s _ => ?_
          rw [(omegaEN_symp_exact k hk s r).2.1, mul_zero]
        rw [h1, h2, add_zero] at h
        exact h
    | inr r =>
        have h := hzero (sympA k hk r)
        rw [Fintype.sum_sum_type] at h
        have h1 : (∑ s : Fin k, hbas.repr x (Sum.inl s) * omegaEN (2 * k) (sympA k hk s) (sympA k hk r)) = 0 := by
          refine Finset.sum_eq_zero fun s _ => ?_
          rw [(omegaEN_symp_exact k hk s r).1, mul_zero]
        have h2 : (∑ s : Fin k, hbas.repr x (Sum.inr s) * omegaEN (2 * k) (sympB k hk s) (sympA k hk r)) =
            hbas.repr x (Sum.inr r) := by
          rw [Finset.sum_eq_single r]
          · rw [(quadEN_polar (2 * k) _ _).2.1, (omegaEN_symp_exact k hk r r).2.2]; simp
          · intro s _ hne
            rw [(quadEN_polar (2 * k) _ _).2.1, (omegaEN_symp_exact k hk r s).2.2]
            simp [Ne.symm hne]
          · intro hm; exact (hm (Finset.mem_univ r)).elim
        rw [h1, h2, zero_add] at h
        exact h
  rw [← hsum_eq]
  exact Finset.sum_eq_zero fun q _ => by rw [hcoef q, zero_smul]

/-! ## §2 Universal `GL(64, ℝ)` `E_{12}` Spinor No-Go Theorem (`run 1561`) -/

private lemma list_foldl_congr {α β : Type*} {f g : β → α → β} {l : List α} {b : β}
    (h : ∀ x ∈ l, ∀ acc, f acc x = g acc x) :
    l.foldl f b = l.foldl g b := by
  induction l generalizing b with
  | nil => rfl
  | cons a as ih =>
      simp only [List.foldl_cons]
      rw [h a (List.mem_cons.mpr (Or.inl rfl)) b]
      exact ih fun x hx acc => h x (List.mem_cons.mpr (Or.inr hx)) acc

private def prodFromList {n : ℕ} (T : Fin 12 → Matrix (Fin n) (Fin n) ℝ)
    (l : List (Fin 12)) (v : Fin 12 → Bool) : Matrix (Fin n) (Fin n) ℝ :=
  l.foldl (fun acc k => if v k then acc * T k else acc) 1

private def Tmon {n : ℕ} (T : Fin 12 → Matrix (Fin n) (Fin n) ℝ) (v : Fin 4096) :
    Matrix (Fin n) (Fin n) ℝ :=
  prodFromList T (List.finRange 12) (fun k => v.val.testBit k.val)

private lemma foldl_mul_left {n : ℕ} (T : Fin 12 → Matrix (Fin n) (Fin n) ℝ)
    (l : List (Fin 12)) (v : Fin 12 → Bool) (A : Matrix (Fin n) (Fin n) ℝ) :
    l.foldl (fun acc k => if v k then acc * T k else acc) A = A * prodFromList T l v := by
  induction l generalizing A with
  | nil => simp [prodFromList]
  | cons a as ih =>
      unfold prodFromList
      simp only [List.foldl_cons]
      by_cases hv : v a = true
      · simp only [hv, ite_true, one_mul]
        rw [ih (A * T a), ih (T a), mul_assoc]
      · simp only [hv, Bool.false_eq_true, ite_false]
        exact ih A

private lemma prodFromList_cons {n : ℕ} (T : Fin 12 → Matrix (Fin n) (Fin n) ℝ)
    (a : Fin 12) (as : List (Fin 12)) (v : Fin 12 → Bool) :
    prodFromList T (a :: as) v = (if v a then T a else 1) * prodFromList T as v := by
  unfold prodFromList; simp only [List.foldl_cons]
  by_cases hv : v a = true
  · simp only [hv, ite_true, one_mul]; exact foldl_mul_left T as v (T a)
  · simp only [hv, Bool.false_eq_true, ite_false, one_mul]

private lemma cond_neg1_eq (b : Bool) : cond b (-1 : ℝ) 1 = if b = true then -1 else 1 := by
  cases b <;> rfl

private lemma prodFromList_comm_gen {n : ℕ} (T : Fin 12 → Matrix (Fin n) (Fin n) ℝ)
    (hrel : ∀ i j : Fin 12, T i * T j = (if adjCN i.val j.val = true then (-1 : ℝ) else 1) • (T j * T i))
    (l : List (Fin 12)) (v : Fin 12 → Bool) (j : Fin 12) :
    prodFromList T l v * T j =
      cond (l.foldl (fun acc i => if v i && adjCN i.val j.val then !acc else acc) false) (-1 : ℝ) 1 •
        (T j * prodFromList T l v) := by
  have hshift : ∀ (xs : List (Fin 12)) (b : Bool),
      xs.foldl (fun acc i => if v i && adjCN i.val j.val then !acc else acc) b =
      xor b (xs.foldl (fun acc i => if v i && adjCN i.val j.val then !acc else acc) false) := by
    intro xs
    induction xs with
    | nil => intro b; cases b <;> rfl
    | cons a as ih =>
        intro b; simp only [List.foldl_cons]
        rw [ih, ih (if v a && adjCN a.val j.val then !false else false)]
        cases (v a && adjCN a.val j.val) <;> cases b <;>
          cases (as.foldl (fun acc i => if v i && adjCN i.val j.val then !acc else acc) false) <;> rfl
  induction l with
  | nil => simp [prodFromList]
  | cons a as ih =>
      rw [prodFromList_cons, mul_assoc, ih, Matrix.mul_smul, ← mul_assoc]
      simp only [List.foldl_cons]
      rw [hshift as (if v a && adjCN a.val j.val then !false else false)]
      by_cases hv : v a = true
      · simp only [hv, ite_true, Bool.true_and, hrel a j, Matrix.smul_mul, smul_smul, mul_assoc]
        congr 1
        cases adjCN a.val j.val <;>
          cases (as.foldl (fun acc i => if v i && adjCN i.val j.val then !acc else acc) false) <;> norm_num
      · simp only [hv, Bool.false_eq_true, ite_false, Bool.false_and, Bool.false_xor, one_mul]

private lemma foldl_not_shift12 {α : Type*} (p : α → Bool) (xs : List α) :
    ∀ b : Bool, xs.foldl (fun acc a => if p a then !acc else acc) b =
      xor b (xs.foldl (fun acc a => if p a then !acc else acc) false) := by
  induction xs with
  | nil => intro b; cases b <;> rfl
  | cons a as ih =>
      intro b; simp only [List.foldl_cons]
      rw [ih, ih (if p a then !false else false)]
      cases p a <;> cases b <;> cases (as.foldl (fun acc a => if p a then !acc else acc) false) <;> rfl

private lemma prodFromList_sq {n : ℕ} (T : Fin 12 → Matrix (Fin n) (Fin n) ℝ)
    (hsq : ∀ k : Fin 12, T k * T k = -1)
    (hrel : ∀ i j : Fin 12, T i * T j = (if adjCN i.val j.val = true then (-1 : ℝ) else 1) • (T j * T i))
    (l : List (Fin 12)) (hl : l.Pairwise (fun a b => a.val < b.val)) (v : Fin 12 → Bool) :
    prodFromList T l v * prodFromList T l v =
      cond (l.foldl (fun acc i =>
        if v i then
          l.foldl (fun acc2 j =>
            if i.val < j.val && v j && adjCN i.val j.val then !acc2 else acc2) (!acc)
        else acc) false) (-1 : ℝ) 1 • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  have hfold_shift : ∀ (l1 l2 : List (Fin 12)) (b : Bool),
      l1.foldl (fun acc i =>
        if v i then
          l2.foldl (fun acc2 j =>
            if i.val < j.val && v j && adjCN i.val j.val then !acc2 else acc2) (!acc)
        else acc) b =
      xor b (l1.foldl (fun acc i =>
        if v i then
          l2.foldl (fun acc2 j =>
            if i.val < j.val && v j && adjCN i.val j.val then !acc2 else acc2) (!acc)
        else acc) false) := by
    intro l1 l2
    induction l1 with
    | nil => intro b; cases b <;> rfl
    | cons a as ih =>
        intro b; simp only [List.foldl_cons]
        by_cases hv : v a = true
        · simp only [hv, ite_true]
          rw [ih, ih (l2.foldl _ (!false)),
              foldl_not_shift12 (fun j : Fin 12 => decide (a.val < j.val) && v j && adjCN a.val j.val) l2 (!b),
              foldl_not_shift12 (fun j : Fin 12 => decide (a.val < j.val) && v j && adjCN a.val j.val) l2 (!false)]
          cases b <;>
            cases (l2.foldl (fun acc2 j => if a.val < j.val && v j && adjCN a.val j.val then !acc2 else acc2) false) <;>
            cases (as.foldl (fun acc i => if v i then l2.foldl (fun acc2 j =>
              if i.val < j.val && v j && adjCN i.val j.val then !acc2 else acc2) (!acc) else acc) false) <;> rfl
        · simp only [hv, Bool.false_eq_true, ite_false]
          exact ih b
  induction l with
  | nil => simp [prodFromList]
  | cons a as ih =>
      rw [List.pairwise_cons] at hl
      have htail_same : ∀ (b : Bool),
          as.foldl (fun acc i =>
            if v i then
              (a :: as).foldl (fun acc2 j =>
                if i.val < j.val && v j && adjCN i.val j.val then !acc2 else acc2) (!acc)
            else acc) b =
          as.foldl (fun acc i =>
            if v i then
              as.foldl (fun acc2 j =>
                if i.val < j.val && v j && adjCN i.val j.val then !acc2 else acc2) (!acc)
            else acc) b := by
        intro b
        refine list_foldl_congr fun i hi acc => ?_
        have hlt : a.val < i.val := hl.1 i hi
        have hnot : ¬ i.val < a.val := by omega
        by_cases hvi : v i = true
        · simp only [hvi, ite_true, List.foldl_cons, hnot, decide_false, Bool.false_and,
            Bool.false_eq_true, ite_false]
        · simp [hvi]
      have hhead_same :
          as.foldl (fun acc2 j =>
            if a.val < j.val && v j && adjCN a.val j.val then !acc2 else acc2) false =
          as.foldl (fun acc2 j => if v j && adjCN j.val a.val then !acc2 else acc2) false := by
        refine list_foldl_congr fun j hj acc2 => ?_
        have hlt : a.val < j.val := hl.1 j hj
        rw [adjCN_symm j.val a.val]
        simp [hlt]
      by_cases hv : v a = true
      · rw [prodFromList_cons]
        simp only [hv, ite_true]
        calc (T a * prodFromList T as v) * (T a * prodFromList T as v)
            = T a * (prodFromList T as v * T a) * prodFromList T as v := by simp only [mul_assoc]
          _ = T a * (cond (as.foldl (fun acc i => if v i && adjCN i.val a.val then !acc else acc) false)
                (-1 : ℝ) 1 • (T a * prodFromList T as v)) * prodFromList T as v := by
              rw [prodFromList_comm_gen T hrel as v a]
          _ = cond (as.foldl (fun acc i => if v i && adjCN i.val a.val then !acc else acc) false) (-1 : ℝ) 1 •
                ((T a * T a) * (prodFromList T as v * prodFromList T as v)) := by
              simp only [Matrix.mul_smul, Matrix.smul_mul, mul_assoc]
          _ = cond (as.foldl (fun acc i => if v i && adjCN i.val a.val then !acc else acc) false) (-1 : ℝ) 1 •
                ((-1 : Matrix (Fin n) (Fin n) ℝ) *
                  (cond (as.foldl (fun acc i => if v i then as.foldl (fun acc2 j =>
                      if i.val < j.val && v j && adjCN i.val j.val then !acc2 else acc2) (!acc) else acc) false)
                    (-1 : ℝ) 1 • (1 : Matrix (Fin n) (Fin n) ℝ))) := by
              rw [hsq a, ih hl.2]
          _ = _ := by
              rw [List.foldl_cons]
              simp only [hv, ite_true]
              rw [htail_same, List.foldl_cons]
              have hirr : ¬ a.val < a.val := Nat.lt_irrefl a.val
              simp only [hirr, decide_false, Bool.false_and, Bool.false_eq_true, ite_false]
              rw [foldl_not_shift12 (fun j : Fin 12 => decide (a.val < j.val) && v j && adjCN a.val j.val) as (!false),
                  hhead_same]
              conv_rhs => rw [hfold_shift as as]
              have hsign : ∀ (b1 b2 : Bool),
                  cond b1 (-1 : ℝ) 1 • ((-1 : Matrix (Fin n) (Fin n) ℝ) * (cond b2 (-1 : ℝ) 1 • (1 : Matrix (Fin n) (Fin n) ℝ))) =
                  cond (xor (xor (!false) b1) b2) (-1 : ℝ) 1 • (1 : Matrix (Fin n) (Fin n) ℝ) := by
                intro b1 b2; cases b1 <;> cases b2 <;> simp
              exact hsign _ _
      · rw [prodFromList_cons]
        simp only [hv, Bool.false_eq_true, ite_false, one_mul]
        rw [List.foldl_cons]
        simp only [hv, Bool.false_eq_true, ite_false]
        rw [htail_same, ih hl.2]

private lemma prodFromList_mul_T_sign {n : ℕ} (T : Fin 12 → Matrix (Fin n) (Fin n) ℝ)
    (hsq : ∀ k : Fin 12, T k * T k = -1)
    (hrel : ∀ i j : Fin 12, T i * T j = (if adjCN i.val j.val = true then (-1 : ℝ) else 1) • (T j * T i))
    (l : List (Fin 12)) (hnd : l.Nodup) (v : Fin 12 → Bool) (j : Fin 12) (hj : j ∈ l) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      prodFromList T l v * T j = s • prodFromList T l (fun k => if k = j then !(v j) else v k) := by
  induction l with
  | nil => cases hj
  | cons a as ih =>
      rw [List.nodup_cons] at hnd
      rcases List.mem_cons.mp hj with rfl | hj'
      · have hsame : prodFromList T as (fun k => if k = j then !(v j) else v k) = prodFromList T as v := by
          unfold prodFromList
          refine list_foldl_congr fun k hk acc => ?_
          have hne : k ≠ j := fun h => hnd.1 (h ▸ hk)
          simp [hne]
        rw [prodFromList_cons, prodFromList_cons, hsame, mul_assoc,
            prodFromList_comm_gen T hrel as v j, Matrix.mul_smul, ← mul_assoc]
        set s1 : ℝ := cond (as.foldl (fun acc i => if v i && adjCN i.val j.val then !acc else acc) false) (-1) 1
        have hs1 : s1 = 1 ∨ s1 = -1 := by
          dsimp only [s1]; cases as.foldl (fun acc i => if v i && adjCN i.val j.val then !acc else acc) false <;> simp
        by_cases hvj : v j = true
        · simp only [hvj, ite_true, Bool.not_true, Bool.false_eq_true, ite_false, hsq j, neg_mul, one_mul]
          refine ⟨-s1, by rcases hs1 with h | h <;> simp [h], ?_⟩
          rw [smul_neg, neg_smul]
        · simp only [hvj, Bool.false_eq_true, ite_false, Bool.not_false, ite_true, one_mul]
          exact ⟨s1, hs1, rfl⟩
      · have hne : a ≠ j := fun h => hnd.1 (h ▸ hj')
        obtain ⟨s, hs, hmul⟩ := ih hnd.2 hj'
        refine ⟨s, hs, ?_⟩
        rw [prodFromList_cons, prodFromList_cons, mul_assoc, hmul, Matrix.mul_smul]
        simp [hne]

/-- Exact algebraic bridge `quad12Fold x = quad12Fast x` for ALL `x : ℕ` (linear-size XOR fold!). -/
private lemma quad12Fold_eq_fast (x : ℕ) : quad12Fold x = quad12Fast x := by
  have hfin : List.finRange 12 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] := by decide
  have hstep : ∀ (a c acc : Bool),
      (if a = true then (if c = true then !!acc else !acc) else acc) = xor acc (xor a (a && c)) := by
    intro a c acc; cases a <;> cases c <;> cases acc <;> rfl
  have hlast : ∀ (a acc : Bool), (if a = true then !acc else acc) = xor acc a := by
    intro a acc; cases a <;> cases acc <;> rfl
  have hinner : ∀ (i : Fin 12) (b : Bool),
      (List.finRange 12).foldl (fun acc2 j =>
        if i.val < j.val && x.testBit j.val && adjCN i.val j.val then !acc2 else acc2) b =
      (match i.val with
       | 0 => if x.testBit 2 then !b else b
       | 1 => if x.testBit 3 then !b else b
       | 2 => if x.testBit 3 then !b else b
       | 3 => if x.testBit 4 then !b else b
       | 4 => if x.testBit 5 then !b else b
       | 5 => if x.testBit 6 then !b else b
       | 6 => if x.testBit 7 then !b else b
       | 7 => if x.testBit 8 then !b else b
       | 8 => if x.testBit 9 then !b else b
       | 9 => if x.testBit 10 then !b else b
       | 10 => if x.testBit 11 then !b else b
       | _ => b) := by
    intro i b
    rw [hfin]
    fin_cases i <;>
      simp only [List.foldl_cons, List.foldl_nil, Fin.val_zero, Fin.val_one, Fin.val_two,
        show (3 : Fin 12).val = 3 by rfl, show (4 : Fin 12).val = 4 by rfl,
        show (5 : Fin 12).val = 5 by rfl, show (6 : Fin 12).val = 6 by rfl,
        show (7 : Fin 12).val = 7 by rfl, show (8 : Fin 12).val = 8 by rfl,
        show (9 : Fin 12).val = 9 by rfl, show (10 : Fin 12).val = 10 by rfl,
        show (11 : Fin 12).val = 11 by rfl, adjCN, adjCNDir] <;>
      simp
  have hstep_all : ∀ (i : Fin 12) (acc : Bool),
      (if x.testBit i.val then
        (List.finRange 12).foldl (fun acc2 j =>
          if i.val < j.val && x.testBit j.val && adjCN i.val j.val then !acc2 else acc2) (!acc)
      else acc) =
      xor acc (match i.val with
       | 0 => xor (x.testBit 0) (x.testBit 0 && x.testBit 2)
       | 1 => xor (x.testBit 1) (x.testBit 1 && x.testBit 3)
       | 2 => xor (x.testBit 2) (x.testBit 2 && x.testBit 3)
       | 3 => xor (x.testBit 3) (x.testBit 3 && x.testBit 4)
       | 4 => xor (x.testBit 4) (x.testBit 4 && x.testBit 5)
       | 5 => xor (x.testBit 5) (x.testBit 5 && x.testBit 6)
       | 6 => xor (x.testBit 6) (x.testBit 6 && x.testBit 7)
       | 7 => xor (x.testBit 7) (x.testBit 7 && x.testBit 8)
       | 8 => xor (x.testBit 8) (x.testBit 8 && x.testBit 9)
       | 9 => xor (x.testBit 9) (x.testBit 9 && x.testBit 10)
       | 10 => xor (x.testBit 10) (x.testBit 10 && x.testBit 11)
       | _ => x.testBit 11) := by
    intro i acc
    rw [hinner i (!acc)]
    fin_cases i <;> (dsimp only; first | exact hstep _ _ _ | exact hlast _ _)
  unfold quad12Fold quad12Fast
  rw [list_foldl_congr (fun i _ acc => hstep_all i acc), hfin]
  simp only [List.foldl_cons, List.foldl_nil, Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Fin 12).val = 3 by rfl, show (4 : Fin 12).val = 4 by rfl,
    show (5 : Fin 12).val = 5 by rfl, show (6 : Fin 12).val = 6 by rfl,
    show (7 : Fin 12).val = 7 by rfl, show (8 : Fin 12).val = 8 by rfl,
    show (9 : Fin 12).val = 9 by rfl, show (10 : Fin 12).val = 10 by rfl,
    show (11 : Fin 12).val = 11 by rfl, Bool.false_xor]
  have hinj : Function.Injective (fun b : Bool => if b then (1 : ZMod 2) else 0) := by
    intro a b h; cases a <;> cases b <;> simp at h ⊢
  apply hinj
  have hxor_z2 : ∀ a b : Bool,
      (if xor a b then (1 : ZMod 2) else 0) =
      (if a then (1 : ZMod 2) else 0) + (if b then (1 : ZMod 2) else 0) := by
    intro a b; cases a <;> cases b <;> decide
  simp only [hxor_z2]
  ring

private lemma Tmon_sq {n : ℕ} (T : Fin 12 → Matrix (Fin n) (Fin n) ℝ)
    (hsq : ∀ k : Fin 12, T k * T k = -1)
    (hrel : ∀ i j : Fin 12, T i * T j = (if adjCN i.val j.val = true then (-1 : ℝ) else 1) • (T j * T i))
    (v : Fin 4096) :
    Tmon T v * Tmon T v = cond (quad12Fast v.val) (-1 : ℝ) 1 • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  rw [← quad12Fold_eq_fast v.val]
  unfold Tmon quad12Fold
  exact prodFromList_sq T hsq hrel (List.finRange 12)
    (List.pairwise_iff_getElem.mpr fun i j hi hj hij => by simp [hij])
    (fun k => v.val.testBit k.val)

private lemma Tmon_mul_Tmon_sign {n : ℕ} (T : Fin 12 → Matrix (Fin n) (Fin n) ℝ)
    (hsq : ∀ k : Fin 12, T k * T k = -1)
    (hrel : ∀ i j : Fin 12, T i * T j = (if adjCN i.val j.val = true then (-1 : ℝ) else 1) • (T j * T i))
    (u v : Fin 4096) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      Tmon T u * Tmon T v = s • Tmon T ⟨u.val ^^^ v.val, Nat.xor_lt_two_pow (n := 12) u.isLt v.isLt⟩ := by
  have hgen : ∀ (l : List (Fin 12)) (w : Fin 12 → Bool),
      l.Nodup →
      ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
        prodFromList T (List.finRange 12) w * prodFromList T l (fun k => v.val.testBit k.val) =
        s • prodFromList T (List.finRange 12) (fun k => if k ∈ l && v.val.testBit k.val then !(w k) else w k) := by
    intro l
    induction l with
    | nil =>
        intro w _
        refine ⟨1, Or.inl rfl, ?_⟩
        simp [prodFromList]
    | cons a as ih =>
        intro w hnd
        rw [List.nodup_cons] at hnd
        rw [prodFromList_cons, ← mul_assoc]
        by_cases hv : v.val.testBit a.val = true
        · simp only [hv, ite_true]
          obtain ⟨s1, hs1, hm1⟩ := prodFromList_mul_T_sign T hsq hrel (List.finRange 12)
            (List.nodup_finRange 12) w a (List.mem_finRange a)
          rw [hm1, Matrix.smul_mul]
          obtain ⟨s2, hs2, hm2⟩ := ih (fun k => if k = a then !(w a) else w k) hnd.2
          rw [hm2, smul_smul]
          refine ⟨s1 * s2, by rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl <;> norm_num, ?_⟩
          congr 1; unfold prodFromList
          refine list_foldl_congr fun k _ acc => ?_
          by_cases hka : k = a
          · subst hka; simp [hnd.1, hv]
          · simp [hka]
        · simp only [hv, Bool.false_eq_true, ite_false, mul_one]
          obtain ⟨s2, hs2, hm2⟩ := ih w hnd.2
          refine ⟨s2, hs2, ?_⟩
          rw [hm2]; congr 1; unfold prodFromList
          refine list_foldl_congr fun k _ acc => ?_
          by_cases hka : k = a
          · subst hka; simp [hnd.1, hv]
          · simp [hka]
  obtain ⟨s, hs, hm⟩ := hgen (List.finRange 12) (fun k => u.val.testBit k.val) (List.nodup_finRange 12)
  refine ⟨s, hs, ?_⟩
  unfold Tmon
  rw [hm]
  congr 1; unfold prodFromList
  refine list_foldl_congr fun k _ acc => ?_
  have hmem : k ∈ List.finRange 12 := List.mem_finRange k
  simp only [hmem, decide_true, Bool.true_and, Nat.testBit_xor]
  cases u.val.testBit k.val <;> cases v.val.testBit k.val <;> rfl

private lemma foldl_parity_eq_zmod2 (v : Fin 4096) (k : Fin 12) :
    ((if (List.finRange 12).foldl (fun acc i =>
        if v.val.testBit i.val && adjCN i.val k.val then !acc else acc) false
      then (1 : ZMod 2) else 0)) =
    omegaEN 12 (fun i : Fin 12 => if v.val.testBit i.val then 1 else 0) (Pi.single k 1) := by
  rw [omegaEN_single_right]
  suffices h : ∀ (l : List (Fin 12)) (b : Bool),
      (if l.foldl (fun acc i => if v.val.testBit i.val && adjCN i.val k.val then !acc else acc) b
        then (1 : ZMod 2) else 0) =
      (if b then (1 : ZMod 2) else 0) +
      (l.map fun i : Fin 12 => if adjCN i.val k.val = true then (if v.val.testBit i.val then (1 : ZMod 2) else 0) else 0).sum by
    rw [Fin.sum_univ_def]
    simpa using h (List.finRange 12) false
  intro l
  induction l with
  | nil => intro b; simp
  | cons a as ih =>
      intro b
      by_cases h1 : v.val.testBit a.val = true <;> by_cases h2 : adjCN a.val k.val = true
      · simp only [List.foldl_cons, List.map_cons, List.sum_cons, h1, h2, Bool.and_self, ite_true]
        rw [ih (!b)]
        cases b
        · simp
        · simp only [Bool.not_true, Bool.false_eq_true, ite_false, ite_true, zero_add]
          rw [← add_assoc, zmod2_add_self, zero_add]
      · simp only [List.foldl_cons, List.map_cons, List.sum_cons, h1, h2, Bool.and_false,
          Bool.false_eq_true, ite_false, zero_add]
        exact ih b
      · simp only [List.foldl_cons, List.map_cons, List.sum_cons, h1, h2, Bool.false_and,
          Bool.false_eq_true, ite_false, ite_true, zero_add]
        exact ih b
      · simp only [List.foldl_cons, List.map_cons, List.sum_cons, h1, h2, Bool.false_and,
          Bool.false_eq_true, ite_false, zero_add]
        exact ih b

private lemma Tmon_trace_zero_of_ne_zero {n : ℕ} (T : Fin 12 → Matrix (Fin n) (Fin n) ℝ)
    (hsq : ∀ k : Fin 12, T k * T k = -1)
    (hrel : ∀ i j : Fin 12, T i * T j = (if adjCN i.val j.val = true then (-1 : ℝ) else 1) • (T j * T i))
    (v : Fin 4096) (hv : v.val ≠ 0) :
    (Tmon T v).trace = 0 := by
  let xv : Fin 12 → ZMod 2 := fun i => if v.val.testBit i.val then 1 else 0
  have hxv : xv ≠ 0 := by
    intro h0
    have hbits : ∀ i < 12, v.val.testBit i = false := by
      intro i hi
      have hi0 := congrFun h0 ⟨i, hi⟩
      dsimp only [xv] at hi0
      cases hb : v.val.testBit i
      · rfl
      · simp [hb] at hi0
    apply hv
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.zero_testBit]
    by_cases hi : i < 12
    · exact hbits i hi
    · have hv12 : v.val < 2 ^ 12 := v.isLt
      have hpow : 2 ^ 12 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
      exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hv12 hpow)
  have hnonrad : ¬ ∀ k : Fin 12, omegaEN 12 xv (Pi.single k 1) = 0 := by
    intro hall
    exact hxv (even_EN_nondegenerate_and_E12_counts.1 6 (by omega) xv (omegaEN_eq_zero_of_basis 12 xv hall))
  push Not at hnonrad
  obtain ⟨k, hk⟩ := hnonrad
  have hom_eq : (List.finRange 12).foldl (fun acc i =>
      if v.val.testBit i.val && adjCN i.val k.val then !acc else acc) false = true := by
    have hpar := foldl_parity_eq_zmod2 v k
    cases hf : (List.finRange 12).foldl (fun acc i =>
        if v.val.testBit i.val && adjCN i.val k.val then !acc else acc) false
    · rw [hf] at hpar; simp only [Bool.false_eq_true, ite_false] at hpar; exact (hk hpar.symm).elim
    · rfl
  have hcomm := prodFromList_comm_gen T hrel (List.finRange 12) (fun i => v.val.testBit i.val) k
  rw [hom_eq] at hcomm
  simp only [Bool.cond_true, neg_one_smul] at hcomm
  have hcomm'' : T k * Tmon T v = -(Tmon T v * T k) := by
    change Tmon T v * T k = -(T k * Tmon T v) at hcomm
    rw [hcomm, neg_neg]
  have htr : (Tmon T v).trace = -(Tmon T v).trace := by
    calc (Tmon T v).trace
        = (-(-1 * Tmon T v)).trace := by simp
      _ = (-(T k * T k * Tmon T v)).trace := by rw [hsq k]
      _ = (-(T k * (T k * Tmon T v))).trace := by rw [mul_assoc]
      _ = (-(T k * (-(Tmon T v * T k)))).trace := by rw [hcomm'']
      _ = (T k * (Tmon T v * T k)).trace := by simp
      _ = ((Tmon T v * T k) * T k).trace := Matrix.trace_mul_comm _ _
      _ = (Tmon T v * (T k * T k)).trace := by rw [mul_assoc]
      _ = (Tmon T v * (-1)).trace := by rw [hsq k]
      _ = -(Tmon T v).trace := by simp
  linarith

private lemma Tmon_linear_indep_64 (T : Fin 12 → Matrix (Fin 64) (Fin 64) ℝ)
    (hsq : ∀ k : Fin 12, T k * T k = -1)
    (hrel : ∀ i j : Fin 12, T i * T j = (if adjCN i.val j.val = true then (-1 : ℝ) else 1) • (T j * T i)) :
    LinearIndependent ℝ (fun v : Fin 4096 => Tmon T v) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc u
  have h0 : (Tmon T u * ∑ v : Fin 4096, c v • Tmon T v).trace = 0 := by rw [hc, mul_zero, Matrix.trace_zero]
  rw [Finset.mul_sum, Matrix.trace_sum] at h0
  rw [Finset.sum_eq_single u] at h0
  · rw [Matrix.mul_smul, Matrix.trace_smul, Tmon_sq T hsq hrel u, Matrix.trace_smul,
        Matrix.trace_one, Fintype.card_fin] at h0
    simp only [smul_eq_mul, Nat.cast_ofNat] at h0
    cases hq : quad12Fast u.val
    · simp only [hq, Bool.cond_false] at h0; linarith
    · simp only [hq, Bool.cond_true] at h0; linarith
  · intro v _ hne
    rw [Matrix.mul_smul, Matrix.trace_smul]
    obtain ⟨s, _, hmul⟩ := Tmon_mul_Tmon_sign T hsq hrel u v
    rw [hmul, Matrix.trace_smul]
    have hxne : (u.val ^^^ v.val) ≠ 0 := by
      intro hx0
      apply hne
      apply Fin.ext
      have h1 := congrArg (· ^^^ v.val) hx0
      simp only [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, Nat.zero_xor] at h1
      exact h1.symm
    rw [Tmon_trace_zero_of_ne_zero T hsq hrel ⟨u.val ^^^ v.val, Nat.xor_lt_two_pow (n := 12) u.isLt v.isLt⟩ hxne,
        smul_zero, smul_zero]
  · intro hm; exact (hm (Finset.mem_univ u)).elim

private lemma Tmon_gram_props_64 (T : Fin 12 → Matrix (Fin 64) (Fin 64) ℝ)
    (hsq : ∀ k : Fin 12, T k * T k = -1)
    (hrel : ∀ i j : Fin 12, T i * T j = (if adjCN i.val j.val = true then (-1 : ℝ) else 1) • (T j * T i)) :
    let P : Matrix (Fin 64) (Fin 64) ℝ := ∑ v : Fin 4096, (Tmon T v)ᵀ * Tmon T v
    (∀ A : Matrix (Fin 64) (Fin 64) ℝ, P * A = 0 → A = 0) ∧
    (∀ v : Fin 4096, (P * Tmon T v)ᵀ = cond (quad12Fast v.val) (-1 : ℝ) 1 • (P * Tmon T v)) := by
  let P : Matrix (Fin 64) (Fin 64) ℝ := ∑ v : Fin 4096, (Tmon T v)ᵀ * Tmon T v
  have hPsymm : Pᵀ = P := by
    dsimp only [P]
    rw [Matrix.transpose_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  have hP_pos : ∀ x : Fin 64 → ℝ, x ≠ 0 → 0 < dotProduct x (P *ᵥ x) := by
    intro x hx
    dsimp only [P]
    rw [Matrix.sum_mulVec, dotProduct_sum]
    have hterm : ∀ v : Fin 4096, 0 ≤ dotProduct x (((Tmon T v)ᵀ * Tmon T v) *ᵥ x) := by
      intro v
      rw [← Matrix.mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
      exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have h0pos : 0 < dotProduct x (((Tmon T 0)ᵀ * Tmon T 0) *ᵥ x) := by
      have hT0 : Tmon T 0 = 1 := by
        unfold Tmon prodFromList
        have : ∀ l : List (Fin 12), l.foldl (fun acc k => if (0 : ℕ).testBit k.val then acc * T k else acc)
            (1 : Matrix (Fin 64) (Fin 64) ℝ) = 1 := by
          intro l; induction l with
          | nil => rfl
          | cons a as ih => rw [List.foldl_cons, Nat.zero_testBit]; exact ih
        exact this _
      rw [hT0, Matrix.transpose_one, one_mul, Matrix.one_mulVec]
      obtain ⟨i0, hi0⟩ : ∃ i : Fin 64, x i ≠ 0 := by
        by_contra hall; push Not at hall; exact hx (funext hall)
      exact Finset.sum_pos' (fun i _ => mul_self_nonneg (x i))
        ⟨i0, Finset.mem_univ i0, mul_self_pos.mpr hi0⟩
    have hsplit : (∑ v : Fin 4096, dotProduct x (((Tmon T v)ᵀ * Tmon T v) *ᵥ x)) =
        dotProduct x (((Tmon T 0)ᵀ * Tmon T 0) *ᵥ x) +
        ∑ v ∈ Finset.univ.erase (0 : Fin 4096), dotProduct x (((Tmon T v)ᵀ * Tmon T v) *ᵥ x) :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 4096))).symm
    rw [hsplit]
    have hrest : 0 ≤ ∑ v ∈ Finset.univ.erase (0 : Fin 4096),
        dotProduct x (((Tmon T v)ᵀ * Tmon T v) *ᵥ x) :=
      Finset.sum_nonneg fun v _ => hterm v
    linarith
  have hP_inj : ∀ A : Matrix (Fin 64) (Fin 64) ℝ, P * A = 0 → A = 0 := by
    intro A hPA
    ext i j
    by_contra hne
    let x : Fin 64 → ℝ := fun r => A r j
    have hx : x ≠ 0 := fun h0 => hne (congrFun h0 i)
    have hPx : P *ᵥ x = 0 := by
      ext r
      have h := congrFun (congrFun hPA r) j
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, x] using h
    have hpos := hP_pos x hx
    rw [hPx, dotProduct_zero] at hpos
    exact lt_irrefl 0 hpos
  have hP_invT : ∀ k : Fin 12, (T k)ᵀ * P * T k = P := by
    intro k
    have hk12 : 1 <<< k.val < 2 ^ 12 := by
      rw [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_lt_pow_right (by omega) k.isLt
    let flipk : Fin 4096 → Fin 4096 := fun v =>
      ⟨v.val ^^^ (1 <<< k.val), Nat.xor_lt_two_pow (n := 12) v.isLt hk12⟩
    dsimp only [P]
    rw [Finset.mul_sum, Finset.sum_mul]
    have hbij : ∀ v : Fin 4096, (T k)ᵀ * ((Tmon T v)ᵀ * Tmon T v) * T k =
        (Tmon T (flipk v))ᵀ * Tmon T (flipk v) := by
      intro v
      obtain ⟨s, hs, hmul⟩ := prodFromList_mul_T_sign T hsq hrel (List.finRange 12)
        (List.nodup_finRange 12) (fun i => v.val.testBit i.val) k (List.mem_finRange k)
      have hTeq : prodFromList T (List.finRange 12)
            (fun i => if i = k then !(v.val.testBit k.val) else v.val.testBit i.val) =
          Tmon T (flipk v) := by
        unfold Tmon prodFromList
        refine list_foldl_congr fun i _ acc => ?_
        have hbit : (flipk v).val.testBit i.val =
            (if i = k then !(v.val.testBit k.val) else v.val.testBit i.val) := by
          dsimp only [flipk]
          rw [Nat.testBit_xor, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
          by_cases hik : i = k
          · subst hik; simp
          · have hne : k.val ≠ i.val := fun h => hik (Fin.ext h.symm)
            simp [hik, hne]
        simp only [hbit]
      rw [hTeq] at hmul
      change Tmon T v * T k = _ at hmul
      calc (T k)ᵀ * ((Tmon T v)ᵀ * Tmon T v) * T k
          = ((Tmon T v * T k)ᵀ) * (Tmon T v * T k) := by
              rw [Matrix.transpose_mul]; simp only [mul_assoc]
        _ = (s • Tmon T (flipk v))ᵀ * (s • Tmon T (flipk v)) := by rw [hmul]
        _ = (s * s) • ((Tmon T (flipk v))ᵀ * Tmon T (flipk v)) := by
              rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        _ = (Tmon T (flipk v))ᵀ * Tmon T (flipk v) := by
              have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
              rw [hss, one_smul]
    simp_rw [hbij]
    refine Finset.sum_bij (fun v _ => flipk v) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
    · intro a _ b _ hab
      have hv := congrArg Fin.val hab
      dsimp only [flipk] at hv
      have : a.val = b.val := by
        have h1 : (a.val ^^^ (1 <<< k.val)) ^^^ (1 <<< k.val) =
            (b.val ^^^ (1 <<< k.val)) ^^^ (1 <<< k.val) := congrArg (· ^^^ (1 <<< k.val)) hv
        simpa [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] using h1
      exact Fin.ext this
    · intro b _
      refine ⟨flipk b, Finset.mem_univ _, Fin.ext (by
        dsimp only [flipk]
        rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero])⟩
  have hP_Tmon : ∀ v : Fin 4096, (P * Tmon T v)ᵀ =
      cond (quad12Fast v.val) (-1 : ℝ) 1 • (P * Tmon T v) := by
    intro v
    have hrev : ∀ (l : List (Fin 12)) (w : Fin 12 → Bool),
        (prodFromList T l w)ᵀ * P * prodFromList T l w = P := by
      intro l w
      induction l with
      | nil => simp [prodFromList]
      | cons a as ih =>
          rw [prodFromList_cons, Matrix.transpose_mul]
          by_cases hw : w a = true
          · simp only [hw, ite_true]
            calc (prodFromList T as w)ᵀ * (T a)ᵀ * P * (T a * prodFromList T as w)
                = (prodFromList T as w)ᵀ * ((T a)ᵀ * P * T a) * prodFromList T as w := by
                    simp only [mul_assoc]
              _ = (prodFromList T as w)ᵀ * P * prodFromList T as w := by rw [hP_invT a]
              _ = P := ih
          · simp only [hw, Bool.false_eq_true, ite_false, Matrix.transpose_one, mul_one, one_mul]
            exact ih
    have hv_orth : (Tmon T v)ᵀ * P * Tmon T v = P := hrev (List.finRange 12) (fun k => v.val.testBit k.val)
    calc (P * Tmon T v)ᵀ
        = (Tmon T v)ᵀ * P := by rw [Matrix.transpose_mul, hPsymm]
      _ = cond (quad12Fast v.val) (-1 : ℝ) 1 •
            (((Tmon T v)ᵀ * P * Tmon T v) * Tmon T v) := by
            rw [mul_assoc ((Tmon T v)ᵀ * P), Tmon_sq T hsq hrel v, Matrix.mul_smul,
                mul_one, smul_smul]
            cases quad12Fast v.val <;> simp
      _ = cond (quad12Fast v.val) (-1 : ℝ) 1 • (P * Tmon T v) := by rw [hv_orth]
  exact ⟨hP_inj, hP_Tmon⟩

private lemma card_filter_fin_eq_finRange (n : ℕ) (p : Fin n → Bool) :
    (Finset.univ.filter fun v : Fin n => p v = true).card = ((List.finRange n).filter p).length := by
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter p)]
  refine congrArg Finset.card ?_
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset,
    List.mem_filter, List.mem_finRange]

private lemma card_quad12_true :
    Fintype.card {v : Fin 4096 // quad12Fast v.val = true} = 2080 := by
  rw [Fintype.card_subtype, card_filter_fin_eq_finRange 4096 (fun v => quad12Fast v.val)]
  exact even_EN_nondegenerate_and_E12_counts.2.1

private lemma card_upper_fin (n : ℕ) :
    Fintype.card {p : Fin n × Fin n // p.1 < p.2} * 2 + n = n * n := by
  rw [Fintype.card_subtype]
  let Slt := Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2
  let Sgt := Finset.univ.filter fun p : Fin n × Fin n => p.2 < p.1
  let Seq := Finset.univ.filter fun p : Fin n × Fin n => p.1 = p.2
  have hsym : Slt.card = Sgt.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp; simp only [Slt, Sgt, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
    · intro a _ b _ hab; exact Prod.ext (congrArg Prod.snd hab) (congrArg Prod.fst hab)
    · intro p hp; simp only [Sgt, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact ⟨(p.2, p.1), by simp only [Slt, Finset.mem_filter, Finset.mem_univ, true_and]; exact hp, rfl⟩
  have heq : Seq.card = n := by
    have : Seq = Finset.univ.image fun i : Fin n => (i, i) := by
      ext ⟨a, b⟩; simp only [Seq, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro h; subst h; exact ⟨a, rfl⟩
      · rintro ⟨i, hi⟩; exact (congrArg Prod.fst hi).symm.trans (congrArg Prod.snd hi)
    rw [this, Finset.card_image_of_injective _ (fun a b h => congrArg Prod.fst h), Finset.card_fin]
  have hpart : Slt.card + Sgt.card + Seq.card = n * n := by
    have hu : Slt ∪ Sgt ∪ Seq = Finset.univ := by
      ext ⟨a, b⟩
      simp only [Slt, Sgt, Seq, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      rcases lt_trichotomy a b with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
      · exact Or.inl (Or.inr h)
    have hd1 : Disjoint Slt Sgt := by
      rw [Finset.disjoint_left]; intro p h1 h2
      simp only [Slt, Sgt, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; exact lt_asymm h1 h2
    have hd2 : Disjoint (Slt ∪ Sgt) Seq := by
      rw [Finset.disjoint_left]; intro p h1 h2
      simp only [Slt, Sgt, Seq, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      rcases h1 with h | h <;> rw [h2] at h <;> exact lt_irrefl _ h
    rw [← Finset.card_union_of_disjoint hd1, ← Finset.card_union_of_disjoint hd2, hu,
        Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  change Slt.card * 2 + n = n * n
  omega

private lemma card_upper_64 :
    Fintype.card {p : Fin 64 × Fin 64 // p.1 < p.2} = 2016 := by
  have h := card_upper_fin 64
  omega

/-- **Universal `GL(64, ℝ)` `E_{12}` spinor no-go theorem (`run 1561`):**
NO twelve `64 x 64` real matrices `T_0..T_{11} ∈ M_{64}(ℝ)` (not even in `GL(64, ℝ)`, let alone `SO(64)`)
can satisfy `T_k^2 = -1` and `T_i T_j = (-1)^{adjCN i j} T_j T_i`!
Proved cleanly via finite-group Gram averaging `P = ∑_{v < 4096} T_vᵀ T_v`: `P` is strictly positive
definite (hence invertible) and intertwines `T_vᵀ P = (-1)^{q_{12}(v)} P T_v`, mapping the `2,080`
linearly independent `q_{12}(v) = 1` monomials into the `2,016`-dimensional space of real `64 x 64`
skew-symmetric matrices (`2,080 ≤ 2,016`, contradiction!). -/
theorem no_GL64_real_E12_spinor :
    ¬ ∃ T : Fin 12 → Matrix (Fin 64) (Fin 64) ℝ,
      (∀ k : Fin 12, T k * T k = -1) ∧
      (∀ i j : Fin 12, T i * T j = (if adjCN i.val j.val = true then (-1 : ℝ) else 1) • (T j * T i)) := by
  rintro ⟨T, hsq, hrel⟩
  have hli := Tmon_linear_indep_64 T hsq hrel
  obtain ⟨hP_inj, hP_Tmon⟩ := Tmon_gram_props_64 T hsq hrel
  let P : Matrix (Fin 64) (Fin 64) ℝ := ∑ v : Fin 4096, (Tmon T v)ᵀ * Tmon T v
  let Q1 := {v : Fin 4096 // quad12Fast v.val = true}
  let Upper := {p : Fin 64 × Fin 64 // p.1 < p.2}
  let f : Q1 → (Upper → ℝ) := fun v p => (P * Tmon T v.val) p.val.1 p.val.2
  have hli_f : LinearIndependent ℝ f := by
    rw [Fintype.linearIndependent_iff]
    intro c hc v
    let M : Matrix (Fin 64) (Fin 64) ℝ := ∑ w : Q1, c w • (P * Tmon T w.val)
    have hMskew : Mᵀ = -M := by
      dsimp only [M]
      rw [Matrix.transpose_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Matrix.transpose_smul, hP_Tmon w.val, w.property, Bool.cond_true, neg_one_smul, smul_neg]
    have hM0 : M = 0 := by
      ext i j
      simp only [Matrix.zero_apply]
      rcases lt_trichotomy i j with hlt | heq | hgt
      · have h := congrFun hc ⟨(i, j), hlt⟩
        simpa [M, f, Matrix.sum_apply, Matrix.smul_apply] using h
      · subst heq
        have h := congrFun (congrFun hMskew i) i
        simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
        linarith
      · have hskew := congrFun (congrFun hMskew j) i
        have h := congrFun hc ⟨(j, i), hgt⟩
        have hji : M j i = 0 := by simpa [M, f, Matrix.sum_apply, Matrix.smul_apply] using h
        simp only [Matrix.transpose_apply, Matrix.neg_apply] at hskew
        linarith
    have hPA0 : P * (∑ w : Q1, c w • Tmon T w.val) = 0 := by
      rw [Finset.mul_sum]
      simpa [M, Matrix.mul_smul] using hM0
    have hA0 : ∑ w : Q1, c w • Tmon T w.val = 0 := hP_inj _ hPA0
    have hli_sub : LinearIndependent ℝ (fun w : Q1 => Tmon T w.val) := hli.comp Subtype.val Subtype.val_injective
    exact (Fintype.linearIndependent_iff.mp hli_sub) c hA0 v
  have hle : Fintype.card Q1 ≤ Fintype.card Upper := by
    have h1 := hli_f.fintype_card_le_finrank
    simpa [Module.finrank_pi] using h1
  have hQ1 : Fintype.card Q1 = 2080 := card_quad12_true
  have hUp : Fintype.card Upper = 2016 := card_upper_64
  omega

/-! ## §3 Exact `s_{10}` `(x, L, f) <-> (x, f, L)` Duality on `cartanCN 10` (`run 1566`) -/

/-- Simple reflection matrix `s_9` (Bourbaki `s_{10}`) of `cartanCN 10` on `Fin 10 → ℤ`. -/
def s10Mat : Matrix (Fin 10) (Fin 10) ℤ :=
  Matrix.of fun i j => (if i = j then 1 else 0) - if i.val = 9 then cartanCN 10 9 j else 0

/-- Embed `(x, L, f)` (`x : Fin 8 → ℤ`, `L f : ℤ`) into `E_{10}` root coordinates as
`x + f * delta9 + L * (delta9 + e_9)` (`e_9` = 0-based `9`, Bourbaki `alpha_{10}`). -/
def embedE10 (x : Fin 8 → ℤ) (L f : ℤ) : Fin 10 → ℤ :=
  fun i =>
    (if h : i.val < 8 then x ⟨i.val, h⟩ else 0) +
    (if h9 : i.val < 9 then (f + L) * delta9 ⟨i.val, h9⟩ else L)

/-- **Exact `s_{10}` duality theorem on `cartanCN 10` (`run 1566`):**
1. `s10Mat` is an exact Cartan isometry (`s10Mat * s10Mat = 1` and `s10Matᵀ * cartanCN 10 * s10Mat = cartanCN 10`);
2. For EVERY `x : Fin 8 → ℤ` and EVERY `L f : ℤ`, `s10Mat *ᵥ embedE10 x L f = embedE10 x f L`
   (fixing `x` and swapping `L <-> f` identically, proving `mult(x, L, f) = mult(x, f, L)`!). -/
theorem s10_E10_Lf_duality :
    s10Mat * s10Mat = 1 ∧
    s10Matᵀ * cartanCN 10 * s10Mat = cartanCN 10 ∧
    (∀ (x : Fin 8 → ℤ) (L f : ℤ), s10Mat *ᵥ embedE10 x L f = embedE10 x f L) := by
  have hsq : s10Mat * s10Mat = 1 := by decide +kernel
  have hiso : s10Matᵀ * cartanCN 10 * s10Mat = cartanCN 10 := by decide +kernel
  refine ⟨hsq, hiso, ?_⟩
  intro x L f
  ext i
  fin_cases i <;>
    simp [s10Mat, embedE10, cartanCN, adjCN, adjCNDir, delta9, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;>
    ring

/-! ## §4 Universal `(4, 1^9)` Pigeonhole Collapse at `|w| = 13` (`run 1564`) -/

/-- **Degree bound `deg(r) <= 3` on `E_{10}` (`run 1564`):**
every node `r : Fin 10` of `adjCN` has at most `3` neighbors in `Fin 10`. -/
theorem E10_max_deg_le_3 :
    ∀ r : Fin 10, (Finset.univ.filter fun j : Fin 10 => adjCN r.val j.val = true).card ≤ 3 := by
  decide +kernel

/-- **Universal `(4, 1^9)` Pigeonhole Collapse Theorem at `|w| = 13` (`run 1564`):**
if the `9` letters distinct from `r` in a length-`13` cyclic word of multiplicity partition `(4, 1^9)`
are partitioned into `4` disjoint gaps `G 0, G 1, G 2, G 3 : Finset (Fin 10)` between the `4`
occurrences of `r`, then at least ONE gap `g : Fin 4` contains **zero** neighbors of `r` in `E_{10}`!
Consequently `s_r` commutes cleanly across that gap to cancel `s_r * s_r = 1`, collapsing EVERY
`(4, 1^9)` cyclic word from length `13` to length `<= 11`! -/
theorem E10_word13_4_1_9_pigeonhole_collapse (r : Fin 10)
    (G : Fin 4 → Finset (Fin 10))
    (hdisj : Pairwise fun a b => Disjoint (G a) (G b)) :
    ∃ g : Fin 4, ∀ j ∈ G g, adjCN r.val j.val = false := by
  by_contra hall
  push Not at hall
  have hnonempty : ∀ g : Fin 4, ∃ j ∈ G g, adjCN r.val j.val = true := by
    intro g
    obtain ⟨j, hjG, hjne⟩ := hall g
    exact ⟨j, hjG, Bool.eq_true_of_not_eq_false hjne⟩
  let Nbr := Finset.univ.filter fun j : Fin 10 => adjCN r.val j.val = true
  have hcard4 : 4 ≤ (Finset.univ.biUnion fun g : Fin 4 => G g ∩ Nbr).card := by
    rw [Finset.card_biUnion]
    · have h1 : ∀ g : Fin 4, 1 ≤ (G g ∩ Nbr).card := by
        intro g
        obtain ⟨j, hjG, hjadj⟩ := hnonempty g
        exact Finset.card_pos.mpr ⟨j, Finset.mem_inter.mpr ⟨hjG, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjadj⟩⟩⟩
      calc 4 = ∑ _g : Fin 4, 1 := by decide
        _ ≤ ∑ g : Fin 4, (G g ∩ Nbr).card := Finset.sum_le_sum fun g _ => h1 g
    · intro a _ b _ hab
      exact (hdisj hab).mono Finset.inter_subset_left Finset.inter_subset_left
  have hsub : (Finset.univ.biUnion fun g : Fin 4 => G g ∩ Nbr) ⊆ Nbr := by
    intro j hj
    rw [Finset.mem_biUnion] at hj
    obtain ⟨_, _, hj'⟩ := hj
    exact (Finset.mem_inter.mp hj').2
  have hle3 : Nbr.card ≤ 3 := E10_max_deg_le_3 r
  have h4le3 : 4 ≤ 3 := le_trans hcard4 (le_trans (Finset.card_le_card hsub) hle3)
  omega

/-! ## §5 All-Orders `L = 2` Power-Series Parity Cancellation (`run 1562`) -/

/-- Sign-flip automorphism `q ↦ -q` on formal integer power series `PowerSeries ℤ`. -/
noncomputable def negVar (f : PowerSeries ℤ) : PowerSeries ℤ :=
  PowerSeries.mk fun n => (-1 : ℤ) ^ n * PowerSeries.coeff n f

private lemma negVar_mul (f g : PowerSeries ℤ) :
    negVar (f * g) = negVar f * negVar g := by
  ext n
  simp only [negVar, PowerSeries.coeff_mk, PowerSeries.coeff_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp' : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [← hp', pow_add]; ring

private lemma negVar_pow (f : PowerSeries ℤ) (k : ℕ) :
    negVar (f ^ k) = (negVar f) ^ k := by
  induction k with
  | zero =>
      ext n; simp only [pow_zero, negVar, PowerSeries.coeff_mk, PowerSeries.coeff_one]
      split_ifs with h <;> simp [h]
  | succ k ih =>
      rw [pow_succ, pow_succ, negVar_mul, ih]

private lemma negVar_invol (f : PowerSeries ℤ) : negVar (negVar f) = f := by
  ext n
  simp only [negVar, PowerSeries.coeff_mk]
  rw [← mul_assoc, ← mul_pow]; norm_num

private lemma even_iff_negVar (f : PowerSeries ℤ) :
    (∀ k : ℕ, PowerSeries.coeff (2 * k + 1) f = 0) ↔ negVar f = f := by
  constructor
  · intro h
    ext n
    simp only [negVar, PowerSeries.coeff_mk]
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [show k + k = 2 * k by omega, pow_mul]; norm_num
    · rw [h k, mul_zero]
  · intro h k
    have hc := congrArg (PowerSeries.coeff (2 * k + 1)) h
    simp only [negVar, PowerSeries.coeff_mk, pow_succ, pow_mul] at hc
    norm_num at hc
    linarith

private lemma odd_iff_negVar (f : PowerSeries ℤ) :
    (∀ k : ℕ, PowerSeries.coeff (2 * k) f = 0) ↔ negVar f = -f := by
  constructor
  · intro h
    ext n
    simp only [negVar, PowerSeries.coeff_mk, map_neg]
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [show k + k = 2 * k by omega, h k, mul_zero, neg_zero]
    · rw [pow_succ, pow_mul]; norm_num
  · intro h k
    have hc := congrArg (PowerSeries.coeff (2 * k)) h
    simp only [negVar, PowerSeries.coeff_mk, map_neg, pow_mul] at hc
    norm_num at hc
    linarith

/-- **Exact `φ(q)^8` even/odd theta split (`run 1562`, `shape, not a result`):**
for ANY formal power series `φ ∈ ℤ[[q]]` (in particular Euler's `φ(q)`), `2 * (φ(q)^8 + φ(-q)^8)`
has **zero** odd coefficients and `2 * (φ(q)^8 - φ(-q)^8)` has **zero** even coefficients to all orders! -/
theorem powerSeries_even_odd_phi8_split (φ : PowerSeries ℤ) :
    (∀ k : ℕ, PowerSeries.coeff (2 * k + 1) ((2 : PowerSeries ℤ) * (φ ^ 8 + (negVar φ) ^ 8)) = 0) ∧
    (∀ k : ℕ, PowerSeries.coeff (2 * k) ((2 : PowerSeries ℤ) * (φ ^ 8 - (negVar φ) ^ 8)) = 0) := by
  have hneg2 : negVar (2 : PowerSeries ℤ) = 2 := by
    rw [← even_iff_negVar]
    intro k
    change PowerSeries.coeff (2 * k + 1) (PowerSeries.C (2 : ℤ)) = 0
    rw [PowerSeries.coeff_C]; simp
  have hneg_add : ∀ a b : PowerSeries ℤ, negVar (a + b) = negVar a + negVar b := by
    intro a b; ext n; simp [negVar, mul_add]
  have hneg_sub : ∀ a b : PowerSeries ℤ, negVar (a - b) = negVar a - negVar b := by
    intro a b; ext n; simp [negVar, mul_sub]
  constructor
  · rw [even_iff_negVar, negVar_mul, hneg2, hneg_add, negVar_pow, negVar_pow, negVar_invol, add_comm]
  · rw [odd_iff_negVar, negVar_mul, hneg2, hneg_sub, negVar_pow, negVar_pow, negVar_invol]
    ring

/-- **All-orders `L = 2` parity cancellation law (`run 1562`, `shape, not a result`):**
if `G` and `H` are even power series in `ℤ[[q]]` (all odd coefficients vanish, modeling
`G(q) = F_{L2}(q) * φ(q)^8 = G_0(q^2)` and `H(q) = (Θ_{weak}(q) + 3 Θ_{P_F}(q)) / φ(q)^8`),
then EVERY odd coefficient `[q^{2f+1}] (G * H)` vanishes identically for ALL `f : ℕ`! -/
theorem L2_all_orders_odd_coeff_vanishing (G H : PowerSeries ℤ)
    (hG : ∀ k : ℕ, PowerSeries.coeff (2 * k + 1) G = 0)
    (hH : ∀ k : ℕ, PowerSeries.coeff (2 * k + 1) H = 0) :
    ∀ f : ℕ, PowerSeries.coeff (2 * f + 1) (G * H) = 0 := by
  rw [even_iff_negVar, negVar_mul, (even_iff_negVar G).mp hG, (even_iff_negVar H).mp hH]

/-! ## Axiom certification (all 10 headline theorems) -/

#print axioms quadEN_polar
#print axioms odd_EN_radical_and_quad_alternation
#print axioms even_EN_symplectic_basis_and_Bott_period_8
#print axioms even_EN_nondegenerate_and_E12_counts
#print axioms no_GL64_real_E12_spinor
#print axioms s10_E10_Lf_duality
#print axioms E10_max_deg_le_3
#print axioms E10_word13_4_1_9_pigeonhole_collapse
#print axioms powerSeries_even_odd_phi8_split
#print axioms L2_all_orders_odd_coeff_vanishing

end Physics.Billiard.BottPeriodicityAndL2
