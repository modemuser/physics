import Physics.Stack.Turn
import Physics.Tick.TurnIsArms
import Physics.Billiard.WeilMatterO8C
import Mathlib

/-!
# `CRY-080` recurrence & all-step non-return bridge, universal zero-glue `E_{10+m} = II_{9,1} (+) A_m` lattice splitting & `det(C_{10+m}) = -(m+1)`, and exact `16D` Schur/quaternion no-go theorems for `W(E_{10})` and `E_6 x A_3`

**Records:** CRY-080, CRY-275, CRY-276, CRY-359, CRY-391, CRY-626
**Shows:**
- §1 Clean-lattice `CRY-080` recurrence & all-step non-return bridge (`Turn`, `TurnIsArms`): `finite_bijection_returns`, `E8_turn_returns_exact_30`, `monotone_count_never_returns`, `E9_step9_all_step_never_returns`.
- §2 Universal zero-glue `E_{10+m} = II_{9,1} (+) A_m` splitting & determinant (`CRY-340`): `splitBasis_det_one`, `E10_plus_m_orthog_split`, `cartanAm_det`, `cartanCN_det_eq_neg_succ`.
- §3 Exact `16D` Schur & quaternion no-go theorems over any field with `2 ≠ 0` (`CRY-342`): `comm_E6_and_T8_16D`, `comm_E8_16D_eq_scalar`, `no_16D_E10_extension`, `no_16D_E6xA3_T10`.
**Does not show:**
- `Turn`, `Nine`, and `TurnIsArms` (`E_8` Coxeter turn `turn` of order `30` and `E_9` nine-turn `step9`), `PocketLadder.cartanCN`, and `Weil16.hatT 0..8` (`WeilMatterO8C.hatTSP16`).
- All physics labels (`recurrence`, `Loschmidt`, `E_6`, `A_3`, `W(E_{10})`, `chirality`) are marked `shape, not a result`; Loschmidt's paradox itself remains a reading. **Textbook vs model's own.**
- Textbook: finite-bijection pigeonhole return, monotone-count non-return, LU telescoping determinant of `A_m`, and Schur's lemma / quaternion commutants over any field of char `!= 2`.
- model's own: clean-lattice bridge for `CRY-080` tying `Turn.turn` (`order 30`, `TurnIsArms.Eh_order`) to finite recurrence and strengthening `Turn.never_back` to ALL positive steps `k > 0` across the `212` nonzero-shift roots of `E_8`; universal unimodular zero-glue orthogonal splitting `L_{E_{10+m}} = II_{9,1} (+).
**Rests on:** none (mathematics only)
-/

namespace Physics.Stack.RecurrenceAndLadder

open Physics.E8.Storeys Matrix Physics.E8.Roof Physics.Stack.Nine Physics.Stack.Turn Physics.Tick.TurnIsArms
  Physics.Billiard.PocketLadder Physics.Stack.Weil16 Physics.Billiard.WeilMatterO8C

/-! ## §1 Clean-crystal `CRY-080` recurrence & all-step non-return bridge -/

/-- **General finite-bijection recurrence (pigeonhole):**
every bijection `f` on a finite type returns every point `x` in some positive number of steps `k > 0`. -/
theorem finite_bijection_returns {X : Type*} [Fintype X] (f : X → X)
    (hf : Function.Bijective f) (x : X) :
    ∃ k : ℕ, 0 < k ∧ f^[k] x = x := by
  obtain ⟨a, b, hab, hfab⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => f^[n] x)
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · refine ⟨b - a, by omega, ?_⟩
    have hba : b = a + (b - a) := by omega
    rw [hba, Function.iterate_add_apply] at hfab
    exact (hf.1.iterate a) hfab.symm
  · refine ⟨a - b, by omega, ?_⟩
    have hab' : a = b + (a - b) := by omega
    rw [hab', Function.iterate_add_apply] at hfab
    exact (hf.1.iterate b) hfab

/-- **Clean-crystal `E_8` turn recurrence (`CRY-080`):**
the `E_8` Coxeter turn `Turn.turn` returns every vector (and every `E_8` root) in `30` steps,
with exact minimal matrix order `30` (`Turn.order_thirty` and `TurnIsArms.Eh_order`). -/
theorem E8_turn_returns_exact_30 :
    (∀ v : Fin 8 → ℤ, Turn.turn^[30] v = v) ∧
    orderOf Turn.Mt = 30 ∧
    orderOf Physics.Tick.TurnIsArms.Eh = 30 := by
  refine ⟨fun v => ?_, Turn.order_thirty, Physics.Tick.TurnIsArms.Eh_order⟩
  rw [Turn.turn_eq_step, Turn.iter_eq, Turn.Mt_pow.2.2.2.2.2.2, Matrix.one_mulVec]

/-- **General monotone-count non-return:**
if a step `f` strictly increases OR strictly decreases an integer count `cnt`, then NO positive
iterate `f^[m] s` (`m > 0`) ever returns to `s`. -/
theorem monotone_count_never_returns {S : Type*} (cnt : S → ℤ) (f : S → S)
    (hmono : (∀ s, cnt s < cnt (f s)) ∨ (∀ s, cnt (f s) < cnt s))
    (s : S) (m : ℕ) (hm : 0 < m) :
    f^[m] s ≠ s := by
  rcases hmono with hinc | hdec
  · have hlt : ∀ n : ℕ, 0 < n → cnt s < cnt (f^[n] s) := by
      intro n hn
      induction n with
      | zero => omega
      | succ k ih =>
          rw [Function.iterate_succ_apply']
          rcases Nat.eq_zero_or_pos k with rfl | hk
          · simpa using hinc s
          · exact lt_trans (ih hk) (hinc _)
    intro heq
    have := hlt m hm
    rw [heq] at this
    exact lt_irrefl _ this
  · have hgt : ∀ n : ℕ, 0 < n → cnt (f^[n] s) < cnt s := by
      intro n hn
      induction n with
      | zero => omega
      | succ k ih =>
          rw [Function.iterate_succ_apply']
          rcases Nat.eq_zero_or_pos k with rfl | hk
          · simpa using hdec s
          · exact lt_trans (hdec _) (ih hk)
    intro heq
    have := hgt m hm
    rw [heq] at this
    exact lt_irrefl _ this

/-- **Clean-crystal `E_9` all-step non-return (`CRY-080`):**
strengthening `Turn.never_back` from multiples of `30` to EVERY positive step `k > 0`: for any
`α : Fin 8 → ℤ` with `Nine.pair α Turn.beta ≠ 0` (which holds on `212` of the `240` certified
`E_8` roots), `Turn.step9^[k] (Nine.ofPair α n)` NEVER returns to `Nine.ofPair α n` for ANY `k > 0`!
(Note: Loschmidt's paradox itself remains a reading.) -/
theorem E9_step9_all_step_never_returns :
    (∀ (α : Fin 8 → ℤ) (n : ℤ), Physics.E8.Roof.pair α Turn.beta ≠ 0 →
      ∀ k : ℕ, 0 < k → Turn.step9^[k] (Nine.ofPair α n) ≠ Nine.ofPair α n) ∧
    ((rootList (k := 8) P8).filter (fun α => decide (Physics.E8.Roof.pair α Turn.beta ≠ 0))).length = 212 := by
  refine ⟨fun α n hpair k hk heq => ?_, by decide +kernel⟩
  have hmul : ∀ r : ℕ, Turn.step9^[k * r] (Nine.ofPair α n) = Nine.ofPair α n := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
        rw [Nat.mul_succ, Function.iterate_add_apply, heq, ih]
  have h30 : Turn.step9^[30 * k] (Nine.ofPair α n) = Nine.ofPair α n := by
    rw [mul_comm]
    exact hmul 30
  exact Turn.never_back α n hpair hk h30

/-! ## §2 Universal zero-glue `L_{E_{10+m}} = II_{9,1} (+) A_m` splitting & `det(C_{10+m}) = -(m+1)` (`CRY-340`) -/

/-- The `E_9` null root `DELTA_{10} = [2, 3, 4, 6, 5, 4, 3, 2, 1, 0]` inside `E_{10}`. -/
def delta10Vec : Fin 10 → ℤ := ![2, 3, 4, 6, 5, 4, 3, 2, 1, 0]

/-- Unimodular upper-unitriangular change-of-basis matrix `splitBasis m` on `Z^{10 + m}` replacing
`e_{10}` (the `11`th simple root, `0`-indexed `10`) by `r_{11} = e_{10} - DELTA_{10}` while fixing
all other basis vectors. -/
def splitBasis (m : ℕ) : Matrix (Fin (10 + m)) (Fin (10 + m)) ℤ :=
  Matrix.of fun i j =>
    (if i = j then 1 else 0) -
    (if h : i.val < 10 ∧ j.val = 10 then delta10Vec ⟨i.val, h.1⟩ else 0)

/-- Exact `m x m` unscaled `A_m` Cartan matrix (`2` on diagonal, `-1` on `|a - b| = 1`, else `0`). -/
def cartanAm (m : ℕ) : Matrix (Fin m) (Fin m) ℤ :=
  Matrix.of fun a b =>
    if a = b then 2 else if a.val + 1 = b.val ∨ b.val + 1 = a.val then -1 else 0

/-- Block-diagonal Gram matrix `II_{9,1} (+) A_m` on `Fin (10 + m)`. -/
def blockII91Am (m : ℕ) : Matrix (Fin (10 + m)) (Fin (10 + m)) ℤ :=
  Matrix.of fun a b =>
    if ha : a.val < 10 then
      if hb : b.val < 10 then cartanCN 10 ⟨a.val, ha⟩ ⟨b.val, hb⟩ else 0
    else
      if hb : b.val < 10 then 0 else cartanAm m ⟨a.val - 10, by omega⟩ ⟨b.val - 10, by omega⟩

/-- **`splitBasis m` is unimodular (`det = 1`) for EVERY `m : ℕ` (exact zero-glue `Z`-lattice
isomorphism):** -/
theorem splitBasis_det_one (m : ℕ) : (splitBasis m).det = 1 := by
  have hut : (splitBasis m).BlockTriangular id := by
    intro i j hij
    change j < i at hij
    have hne : i ≠ j := ne_of_gt hij
    have hnot : ¬ (i.val < 10 ∧ j.val = 10) := by
      intro ⟨hi, hj⟩
      have : j.val < i.val := hij
      omega
    simp [splitBasis, hne, hnot]
  rw [Matrix.det_of_isUpperTriangular hut]
  refine Finset.prod_eq_one fun i _ => ?_
  have hnot : ¬ (i.val < 10 ∧ i.val = 10) := by omega
  simp [splitBasis, hnot]

/-- Helper: `cartanCN (10 + m)` agrees with `cartanCN 10` on `{0..9}`. -/
private theorem cartanCN_prefix10 (m : ℕ) (a b : Fin (10 + m)) (ha : a.val < 10) (hb : b.val < 10) :
    cartanCN (10 + m) a b = cartanCN 10 ⟨a.val, ha⟩ ⟨b.val, hb⟩ := by
  unfold cartanCN
  simp only [Matrix.of_apply]
  by_cases hab : a = b
  · subst hab; simp
  · have hab' : (⟨a.val, ha⟩ : Fin 10) ≠ ⟨b.val, hb⟩ := fun h => hab (Fin.ext (Fin.mk.inj h))
    simp [hab, hab']

/-- Helper: `cartanCN (10 + m)` equals `cartanAm m` on `{10..9+m}`. -/
private theorem cartanCN_suffixAm (m : ℕ) (a b : Fin (10 + m)) (ha : ¬ a.val < 10) (hb : ¬ b.val < 10) :
    cartanCN (10 + m) a b = cartanAm m ⟨a.val - 10, by omega⟩ ⟨b.val - 10, by omega⟩ := by
  unfold cartanCN cartanAm
  simp only [Matrix.of_apply]
  by_cases hab : a = b
  · subst hab; simp
  · have hab' : (⟨a.val - 10, by omega⟩ : Fin m) ≠ ⟨b.val - 10, by omega⟩ := by
      intro h; exact hab (Fin.ext (by have := Fin.mk.inj h; omega))
    have hadj : adjCN a.val b.val = decide (a.val - 10 + 1 = b.val - 10 ∨ b.val - 10 + 1 = a.val - 10) := by
      have h7a : 7 ≤ a.val := by omega
      have h7b : 7 ≤ b.val := by omega
      unfold adjCN adjCNDir
      by_cases h1 : a.val + 1 = b.val
      · have h1' : a.val - 10 + 1 = b.val - 10 := by omega
        simp [h7a, h1, h1']
      · by_cases h2 : b.val + 1 = a.val
        · have h2' : b.val - 10 + 1 = a.val - 10 := by omega
          simp [h7b, h2, h2']
        · have hn1 : ¬ a.val - 10 + 1 = b.val - 10 := by omega
          have hn2 : ¬ b.val - 10 + 1 = a.val - 10 := by omega
          simp only [hn1, hn2, or_self, decide_false, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
            beq_eq_false_iff_ne, decide_eq_false_iff_not, not_le]
          omega
    simp [hab, hab', hadj]

/-- Helper: `cartanCN (10 + m)` off-diagonal between `{0..9}` and `{10..9+m}` is nonzero ONLY at `(9, 10)`! -/
private theorem cartanCN_cross10 (m : ℕ) (a b : Fin (10 + m)) (ha : a.val < 10) (hb : ¬ b.val < 10) :
    cartanCN (10 + m) a b = if a.val = 9 ∧ b.val = 10 then -1 else 0 := by
  have hne : a ≠ b := fun h => by subst h; omega
  unfold cartanCN
  simp only [Matrix.of_apply, hne, ite_false]
  by_cases h910 : a.val = 9 ∧ b.val = 10
  · rcases h910 with ⟨h9, h10⟩
    have hadj910 : adjCN 9 10 = true := by decide
    simp [h9, h10, hadj910]
  · have hadj : adjCN a.val b.val = false := by
      unfold adjCN adjCNDir
      simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne,
        decide_eq_false_iff_not, not_le]
      omega
    simp [h910, hadj]

private theorem cartanCN_symm (N : ℕ) (a b : Fin N) : cartanCN N a b = cartanCN N b a := by
  unfold cartanCN
  simp only [Matrix.of_apply, eq_comm, adjCN_symm]

private theorem delta10_dot_cartan10 (r : Fin 10) :
    (∑ i : Fin 10, cartanCN 10 r i * delta10Vec i) = if r.val = 9 then -1 else 0 := by
  revert r; decide +kernel

/-- **Universal zero-glue orthogonal splitting `L_{E_{10+m}} = II_{9,1} (+) A_m` (`CRY-340`):**
for EVERY `m : ℕ`, conjugating `cartanCN (10 + m)` by the unimodular basis `splitBasis m` produces
the EXACT block-diagonal Gram matrix `blockII91Am m = II_{9,1} (+) A_m` with zero cross terms! -/
theorem E10_plus_m_orthog_split (m : ℕ) :
    (splitBasis m)ᵀ * cartanCN (10 + m) * splitBasis m = blockII91Am m := by
  have hCB : ∀ (r b : Fin (10 + m)),
      (cartanCN (10 + m) * splitBasis m) r b =
        if b.val = 10 then
          if r.val < 10 then 0
          else cartanCN (10 + m) r b
        else cartanCN (10 + m) r b := by
    intro r b
    simp only [Matrix.mul_apply]
    by_cases hb10 : b.val = 10
    · simp only [hb10, ite_true]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin (10 + m) => k.val < 10)]
      have hge : ∑ k ∈ Finset.univ.filter (fun k : Fin (10 + m) => ¬ k.val < 10),
          cartanCN (10 + m) r k * splitBasis m k b = cartanCN (10 + m) r b := by
        rw [Finset.sum_eq_single b]
        · have hnot : ¬ (b.val < 10 ∧ b.val = 10) := by omega
          simp [splitBasis, hnot]
        · intro k hk hkb
          have hkge : ¬ k.val < 10 := (Finset.mem_filter.mp hk).2
          have hnot : ¬ (k.val < 10 ∧ b.val = 10) := by omega
          simp [splitBasis, hkb, hnot]
        · intro hnb; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ b, by omega⟩) hnb
      rw [hge]
      have hlt_sum : ∑ k ∈ Finset.univ.filter (fun k : Fin (10 + m) => k.val < 10),
          cartanCN (10 + m) r k * splitBasis m k b =
          -(∑ i : Fin 10, cartanCN (10 + m) r ⟨i.val, by omega⟩ * delta10Vec i) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_bij (fun k hk => ⟨k.val, (Finset.mem_filter.mp hk).2⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro k1 _ k2 _ h12; exact Fin.ext (Fin.mk.inj h12)
        · intro i _; exact ⟨⟨i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, Fin.ext rfl⟩
        · intro k hk
          have hklt : k.val < 10 := (Finset.mem_filter.mp hk).2
          have hne : k ≠ b := fun h => by subst h; omega
          have hcond : k.val < 10 ∧ b.val = 10 := ⟨hklt, hb10⟩
          simp [splitBasis, hne, hcond]
      rw [hlt_sum]
      by_cases hr : r.val < 10
      · simp only [hr, ite_true]
        have hsum10 : (∑ i : Fin 10, cartanCN (10 + m) r ⟨i.val, by omega⟩ * delta10Vec i) =
            ∑ i : Fin 10, cartanCN 10 ⟨r.val, hr⟩ i * delta10Vec i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [cartanCN_prefix10 m r ⟨i.val, by omega⟩ hr i.isLt]
        rw [hsum10, delta10_dot_cartan10 ⟨r.val, hr⟩, cartanCN_cross10 m r b hr (by omega)]
        simp [hb10]
      · simp only [hr, ite_false]
        have hz : (∑ i : Fin 10, cartanCN (10 + m) r ⟨i.val, by omega⟩ * delta10Vec i) = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [cartanCN_symm, cartanCN_cross10 m ⟨i.val, by omega⟩ r i.isLt hr]
          by_cases h9 : i.val = 9 ∧ r.val = 10
          · have hi9 : i = 9 := Fin.ext h9.1
            subst hi9; simp [delta10Vec]
          · simp [h9]
        rw [hz, neg_zero, zero_add]
    · simp only [hb10, ite_false]
      rw [Finset.sum_eq_single b]
      · have hnot : ¬ (b.val < 10 ∧ b.val = 10) := by omega
        simp [splitBasis, hnot]
      · intro k _ hkb
        have hnot : ¬ (k.val < 10 ∧ b.val = 10) := by omega
        simp [splitBasis, hkb, hnot]
      · intro h; exact absurd (Finset.mem_univ _) h
  rw [Matrix.mul_assoc]
  ext a b
  change (∑ k : Fin (10 + m), splitBasis m k a * (cartanCN (10 + m) * splitBasis m) k b) = blockII91Am m a b
  have hstep2 : (∑ k : Fin (10 + m), splitBasis m k a * (cartanCN (10 + m) * splitBasis m) k b) =
      if a.val = 10 then
        (cartanCN (10 + m) * splitBasis m) a b -
        ∑ i : Fin 10, delta10Vec i * (cartanCN (10 + m) * splitBasis m) ⟨i.val, by omega⟩ b
      else (cartanCN (10 + m) * splitBasis m) a b := by
    by_cases ha10 : a.val = 10
    · simp only [ha10, ite_true]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin (10 + m) => k.val < 10)]
      have hge : ∑ k ∈ Finset.univ.filter (fun k : Fin (10 + m) => ¬ k.val < 10),
          splitBasis m k a * (cartanCN (10 + m) * splitBasis m) k b =
          (cartanCN (10 + m) * splitBasis m) a b := by
        rw [Finset.sum_eq_single a]
        · have hnot : ¬ (a.val < 10 ∧ a.val = 10) := by omega
          simp [splitBasis, hnot]
        · intro k hk hka
          have hkge : ¬ k.val < 10 := (Finset.mem_filter.mp hk).2
          have hnot : ¬ (k.val < 10 ∧ a.val = 10) := by omega
          simp [splitBasis, hka, hnot]
        · intro hna; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ a, by omega⟩) hna
      rw [hge]
      have hlt_sum : ∑ k ∈ Finset.univ.filter (fun k : Fin (10 + m) => k.val < 10),
          splitBasis m k a * (cartanCN (10 + m) * splitBasis m) k b =
          -(∑ i : Fin 10, delta10Vec i * (cartanCN (10 + m) * splitBasis m) ⟨i.val, by omega⟩ b) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_bij (fun k hk => ⟨k.val, (Finset.mem_filter.mp hk).2⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro k1 _ k2 _ h12; exact Fin.ext (Fin.mk.inj h12)
        · intro i _; exact ⟨⟨i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, Fin.ext rfl⟩
        · intro k hk
          have hklt : k.val < 10 := (Finset.mem_filter.mp hk).2
          have hne : k ≠ a := fun h => by subst h; omega
          have hcond : k.val < 10 ∧ a.val = 10 := ⟨hklt, ha10⟩
          simp [splitBasis, hne, hcond]
      rw [hlt_sum, sub_eq_add_neg, add_comm]
    · simp only [ha10, ite_false]
      rw [Finset.sum_eq_single a]
      · have hnot : ¬ (a.val < 10 ∧ a.val = 10) := by omega
        simp [splitBasis, hnot]
      · intro k _ hka
        have hnot : ¬ (k.val < 10 ∧ a.val = 10) := by omega
        simp [splitBasis, hka, hnot]
      · intro h; exact absurd (Finset.mem_univ _) h
  rw [hstep2]
  unfold blockII91Am
  simp only [Matrix.of_apply]
  by_cases ha : a.val < 10
  · have ha10 : a.val ≠ 10 := by omega
    simp only [ha, ha10, dite_true, ite_false]
    rw [hCB a b]
    by_cases hb : b.val < 10
    · have hb10 : b.val ≠ 10 := by omega
      simp only [hb, hb10, dite_true, ite_false]
      exact cartanCN_prefix10 m a b ha hb
    · simp only [hb, dite_false]
      by_cases hb10 : b.val = 10
      · simp [hb10, ha]
      · simp only [hb10, ite_false]
        rw [cartanCN_cross10 m a b ha hb]
        simp [hb10]
  · simp only [ha, dite_false]
    by_cases hb : b.val < 10
    · simp only [hb, dite_true]
      have hb10 : b.val ≠ 10 := by omega
      by_cases ha10 : a.val = 10
      · simp only [ha10, ite_true]
        rw [hCB a b]
        simp only [hb10, ite_false]
        have hsum10 : (∑ i : Fin 10, delta10Vec i * (cartanCN (10 + m) * splitBasis m) ⟨i.val, by omega⟩ b) =
            ∑ i : Fin 10, cartanCN 10 ⟨b.val, hb⟩ i * delta10Vec i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hCB ⟨i.val, by omega⟩ b]
          simp only [hb10, ite_false]
          rw [cartanCN_prefix10 m ⟨i.val, by omega⟩ b i.isLt hb, cartanCN_symm, mul_comm]
        rw [hsum10, delta10_dot_cartan10 ⟨b.val, hb⟩, cartanCN_symm, cartanCN_cross10 m b a hb ha]
        simp [ha10]
      · simp only [ha10, ite_false]
        rw [hCB a b]
        simp only [hb10, ite_false]
        rw [cartanCN_symm, cartanCN_cross10 m b a hb ha]
        simp [ha10]
    · simp only [hb, dite_false]
      by_cases ha10 : a.val = 10
      · simp only [ha10, ite_true]
        have hz : (∑ i : Fin 10, delta10Vec i * (cartanCN (10 + m) * splitBasis m) ⟨i.val, by omega⟩ b) = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [hCB ⟨i.val, by omega⟩ b]
          by_cases hb10 : b.val = 10
          · simp [hb10, i.isLt]
          · simp only [hb10, ite_false]
            rw [cartanCN_cross10 m ⟨i.val, by omega⟩ b i.isLt hb]
            simp [hb10]
        rw [hz, sub_zero, hCB a b]
        by_cases hb10 : b.val = 10
        · simpa [ha10, hb10, ha] using cartanCN_suffixAm m a b ha hb
        · simpa [ha10, hb10] using cartanCN_suffixAm m a b ha hb
      · simp only [ha10, ite_false]
        rw [hCB a b]
        by_cases hb10 : b.val = 10
        · simpa [hb10, ha] using cartanCN_suffixAm m a b ha hb
        · simpa [hb10] using cartanCN_suffixAm m a b ha hb

/-- Exact rational LU telescoping determinant of `cartanAm m` (`det(A_m) = m + 1` for ALL `m : ℕ`)! -/
theorem cartanAm_det (m : ℕ) : (cartanAm m).det = (m : ℤ) + 1 := by
  have hq : ((cartanAm m).map (Int.cast : ℤ → ℚ)).det = ((m : ℚ) + 1) := by
    let L : Matrix (Fin m) (Fin m) ℚ := Matrix.of fun i j =>
      if i = j then 1
      else if i.val = j.val + 1 then -((j.val : ℚ) + 1) / ((j.val : ℚ) + 2)
      else 0
    let U : Matrix (Fin m) (Fin m) ℚ := Matrix.of fun i j =>
      if i = j then ((i.val : ℚ) + 2) / ((i.val : ℚ) + 1)
      else if j.val = i.val + 1 then -1
      else 0
    have hLU : L * U = (cartanAm m).map (Int.cast : ℤ → ℚ) := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.map_apply, cartanAm, Matrix.of_apply]
      by_cases hi0 : i.val = 0
      · rw [Finset.sum_eq_single i]
        · simp only [L, U, Matrix.of_apply, ite_true, one_mul, hi0, Nat.cast_zero, zero_add]
          by_cases hij : i = j
          · subst hij; simp
          · by_cases hij1 : i.val + 1 = j.val
            · have hj1 : j.val = 1 := by omega
              simp [hij, hj1]
            · have hj1 : j.val ≠ 1 := by omega
              have h1j : 1 ≠ j.val := by omega
              simp [hij, hj1, h1j]
        · intro k _ hki
          have hnot : ¬ i.val = k.val + 1 := by omega
          simp [L, hki.symm, hnot]
        · intro h; exact absurd (Finset.mem_univ _) h
      · set im1 : Fin m := ⟨i.val - 1, by omega⟩
        have him1_ne : im1 ≠ i := fun h => by have := congrArg Fin.val h; dsimp [im1] at this; omega
        have hsum2 : (∑ k : Fin m, L i k * U k j) = L i i * U i j + L i im1 * U im1 j := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          congr 1
          rw [Finset.sum_eq_single im1]
          · intro k hk hkim1
            have hki : k ≠ i := (Finset.mem_erase.mp hk).1
            have hnot : ¬ i.val = k.val + 1 := by
              intro heq; exact hkim1 (Fin.ext (by dsimp [im1]; omega))
            simp [L, hki.symm, hnot]
          · intro h; exact absurd (Finset.mem_erase.mpr ⟨him1_ne, Finset.mem_univ im1⟩) h
        rw [hsum2]
        have hLii : L i i = 1 := by simp [L]
        have hLim1 : L i im1 = -((i.val : ℚ)) / ((i.val : ℚ) + 1) := by
          have hi1 : i.val = im1.val + 1 := by dsimp [im1]; omega
          have hcast : ((im1.val : ℚ) + 1) = (i.val : ℚ) := by
            have : im1.val + 1 = i.val := by dsimp [im1]; omega
            exact_mod_cast this
          have hcast2 : ((im1.val : ℚ) + 2) = (i.val : ℚ) + 1 := by linarith
          simp only [L, Matrix.of_apply, him1_ne.symm, ite_false, hi1, ite_true, hcast, hcast2]
        rw [hLii, one_mul, hLim1]
        by_cases hij : i = j
        · subst hij
          have hUii : U i i = ((i.val : ℚ) + 2) / ((i.val : ℚ) + 1) := by simp [U]
          have hUim1 : U im1 i = -1 := by
            have h1 : i.val = im1.val + 1 := by dsimp [im1]; omega
            simp [U, him1_ne, h1]
          rw [hUii, hUim1]
          simp only [ite_true, Int.cast_ofNat]
          have hden : ((i.val : ℚ) + 1) ≠ 0 := by positivity
          field_simp [hden]; ring
        · by_cases hij1 : i.val + 1 = j.val
          · have hUij : U i j = -1 := by simp [U, hij, hij1.symm]
            have hUim1 : U im1 j = 0 := by
              have h1 : im1 ≠ j := fun h => by have := congrArg Fin.val h; dsimp [im1] at this; omega
              have h2 : ¬ j.val = im1.val + 1 := by dsimp [im1]; omega
              simp [U, h1, h2]
            rw [hUij, hUim1]
            simp [hij, hij1]
          · by_cases hji1 : j.val + 1 = i.val
            · have hj_eq : j = im1 := Fin.ext (by dsimp [im1]; omega)
              subst hj_eq
              have hUij : U i im1 = 0 := by
                have h2 : ¬ im1.val = i.val + 1 := by dsimp [im1]; omega
                simp [U, him1_ne.symm, h2]
              have hUim1 : U im1 im1 = ((i.val : ℚ) + 1) / (i.val : ℚ) := by
                have hcast : ((im1.val : ℚ) + 1) = (i.val : ℚ) := by
                  have : im1.val + 1 = i.val := by dsimp [im1]; omega
                  exact_mod_cast this
                have hcast2 : ((im1.val : ℚ) + 2) = (i.val : ℚ) + 1 := by linarith
                simp only [U, Matrix.of_apply, ite_true, hcast, hcast2]
              rw [hUij, hUim1, zero_add]
              simp only [hij, ite_false, hji1, or_true, ite_true, Int.cast_neg, Int.cast_one]
              have hden1 : (i.val : ℚ) ≠ 0 := by exact_mod_cast hi0
              have hden2 : ((i.val : ℚ) + 1) ≠ 0 := by positivity
              field_simp [hden1, hden2]
            · have hUij : U i j = 0 := by
                have h2 : ¬ j.val = i.val + 1 := by omega
                simp [U, hij, h2]
              have hUim1 : U im1 j = 0 := by
                have h1 : im1 ≠ j := fun h => by have := congrArg Fin.val h; dsimp [im1] at this; omega
                have h2 : ¬ j.val = im1.val + 1 := by dsimp [im1]; omega
                simp [U, h1, h2]
              rw [hUij, hUim1]
              simp [hij, hij1, hji1]
    have hLdet : L.det = 1 := by
      have hlt : L.BlockTriangular OrderDual.toDual := by
        intro i j hij
        change i < j at hij
        have hne : i ≠ j := ne_of_lt hij
        have hnot : ¬ i.val = j.val + 1 := by
          have : i.val < j.val := hij; omega
        simp [L, hne, hnot]
      rw [Matrix.det_of_isLowerTriangular L hlt]
      refine Finset.prod_eq_one fun i _ => by simp [L]
    have hUdet : U.det = (m : ℚ) + 1 := by
      have hut : U.BlockTriangular id := by
        intro i j hij
        change j < i at hij
        have hne : i ≠ j := ne_of_gt hij
        have hnot : ¬ j.val = i.val + 1 := by
          have : j.val < i.val := hij; omega
        simp [U, hne, hnot]
      rw [Matrix.det_of_isUpperTriangular hut]
      have hdiag : (∏ i : Fin m, U i i) = ∏ i : Fin m, (((i.val : ℚ) + 2) / ((i.val : ℚ) + 1)) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        change (if i = i then ((i.val : ℚ) + 2) / ((i.val : ℚ) + 1) else _) = _
        simp
      have htele : ∀ n : ℕ, (∏ k ∈ Finset.range n, (((k : ℚ) + 2) / ((k : ℚ) + 1))) = (n : ℚ) + 1 := by
        intro n
        induction n with
        | zero => simp
        | succ k ih =>
            rw [Finset.prod_range_succ, ih]
            have hden : ((k : ℚ) + 1) ≠ 0 := by positivity
            push_cast
            field_simp [hden]
            ring
      rw [hdiag, Fin.prod_univ_eq_prod_range (fun k : ℕ => ((k : ℚ) + 2) / ((k : ℚ) + 1)) m]
      exact htele m
    rw [← hLU, Matrix.det_mul, hLdet, hUdet, one_mul]
  have hcast : ((cartanAm m).det : ℚ) = ((cartanAm m).map (Int.cast : ℤ → ℚ)).det := by
    change (Int.castRingHom ℚ) (cartanAm m).det = ((Int.castRingHom ℚ).mapMatrix (cartanAm m)).det
    exact RingHom.map_det (Int.castRingHom ℚ) (cartanAm m)
  have heq : ((cartanAm m).det : ℚ) = (((m : ℤ) + 1 : ℤ) : ℚ) := by
    rw [hcast, hq]; push_cast; rfl
  exact_mod_cast heq

/-- Helper: exact `det(cartanCN 8) = 1` over `ℤ` via `60`-scaled integer LU matrices `P8L60 * C8 = U8R60`. -/
private def P8L60 : Matrix (Fin 8) (Fin 8) ℤ :=
  ![![60, 0, 0, 0, 0, 0, 0, 0],
    ![0, 60, 0, 0, 0, 0, 0, 0],
    ![30, 0, 60, 0, 0, 0, 0, 0],
    ![20, 30, 40, 60, 0, 0, 0, 0],
    ![24, 36, 48, 72, 60, 0, 0, 0],
    ![30, 45, 60, 90, 75, 60, 0, 0],
    ![40, 60, 80, 120, 100, 80, 60, 0],
    ![60, 90, 120, 180, 150, 120, 90, 60]]

private def U8R60 : Matrix (Fin 8) (Fin 8) ℤ :=
  ![![120, 0, -60, 0, 0, 0, 0, 0],
    ![0, 120, 0, -60, 0, 0, 0, 0],
    ![0, 0, 90, -60, 0, 0, 0, 0],
    ![0, 0, 0, 50, -60, 0, 0, 0],
    ![0, 0, 0, 0, 48, -60, 0, 0],
    ![0, 0, 0, 0, 0, 45, -60, 0],
    ![0, 0, 0, 0, 0, 0, 40, -60],
    ![0, 0, 0, 0, 0, 0, 0, 30]]

private theorem matrix_mul_eq_of_list {m n k : ℕ}
    (A : Matrix (Fin m) (Fin k) ℤ) (B : Matrix (Fin k) (Fin n) ℤ) (C : Matrix (Fin m) (Fin n) ℤ)
    (h : ((List.finRange m).all fun i => (List.finRange n).all fun j =>
      ((List.finRange k).map fun t => A i t * B t j).sum == C i j) = true) :
    A * B = C := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_def]
  rw [List.all_eq_true] at h
  have hi := h i (List.mem_finRange i)
  rw [List.all_eq_true] at hi
  exact beq_iff_eq.mp (hi j (List.mem_finRange j))

private theorem cartanCN_8_det : (cartanCN 8).det = 1 := by
  have hmul : P8L60 * cartanCN 8 = U8R60 :=
    matrix_mul_eq_of_list P8L60 (cartanCN 8) U8R60 (by decide +kernel)
  have hP : P8L60.det = 60 ^ 8 := by
    have hlt : P8L60.BlockTriangular OrderDual.toDual := by decide +kernel
    rw [Matrix.det_of_isLowerTriangular P8L60 hlt]; decide +kernel
  have hU : U8R60.det = 60 ^ 8 := by
    have hut : U8R60.BlockTriangular id := by decide +kernel
    rw [Matrix.det_of_isUpperTriangular hut]; decide +kernel
  have hdet := congrArg Matrix.det hmul
  rw [Matrix.det_mul, hP, hU] at hdet
  omega

/-- Helper: exact `det(cartanCN 10) = -1` via unimodular `E_8 (+) H` splitting (`e_8 ↦ DELTA_9`). -/
private def splitC10 : Matrix (Fin 10) (Fin 10) ℤ :=
  Matrix.of fun i j =>
    (if i = j then 1 else 0) +
    (if h : i.val < 8 ∧ j.val = 8 then delta10Vec ⟨i.val, by omega⟩ else 0)

private def hyp2 : Matrix (Fin 2) (Fin 2) ℤ := ![![0, -1], ![-1, 2]]

private def blockE8Hyp : Matrix (Fin 10) (Fin 10) ℤ :=
  Matrix.of fun a b =>
    if ha : a.val < 8 then
      if hb : b.val < 8 then cartanCN 8 ⟨a.val, ha⟩ ⟨b.val, hb⟩ else 0
    else
      if hb : b.val < 8 then 0 else hyp2 ⟨a.val - 8, by omega⟩ ⟨b.val - 8, by omega⟩

private def tmpC10 : Matrix (Fin 10) (Fin 10) ℤ :=
  Matrix.of fun i j => ((List.finRange 10).map fun l => splitC10 l i * cartanCN 10 l j).sum

private theorem cartanCN_10_det : (cartanCN 10).det = -1 := by
  have hSdet : splitC10.det = 1 := by
    have hut : splitC10.BlockTriangular id := by decide +kernel
    rw [Matrix.det_of_isUpperTriangular hut]; decide +kernel
  have h1 : splitC10ᵀ * cartanCN 10 = tmpC10 :=
    matrix_mul_eq_of_list splitC10ᵀ (cartanCN 10) tmpC10 (by decide +kernel)
  have h2 : tmpC10 * splitC10 = blockE8Hyp :=
    matrix_mul_eq_of_list tmpC10 splitC10 blockE8Hyp (by decide +kernel)
  have hconj10 : splitC10ᵀ * cartanCN 10 * splitC10 = blockE8Hyp := by
    rw [h1, h2]
  let e : Fin 8 ⊕ Fin 2 ≃ Fin 10 := finSumFinEquiv
  have hblk : Matrix.reindex e.symm e.symm blockE8Hyp =
      Matrix.fromBlocks (cartanCN 8) 0 0 hyp2 := by
    ext i j
    cases i with
    | inl i8 =>
        cases j with
        | inl j8 => simp [e, blockE8Hyp, finSumFinEquiv, i8.isLt, j8.isLt]
        | inr j2 =>
            have hnot : ¬ (8 + j2.val < 8) := by omega
            simp [e, blockE8Hyp, finSumFinEquiv, i8.isLt, hnot]
    | inr i2 =>
        cases j with
        | inl j8 =>
            have hnot : ¬ (8 + i2.val < 8) := by omega
            simp [e, blockE8Hyp, finSumFinEquiv, hnot, j8.isLt]
        | inr j2 =>
            have hnot1 : ¬ (8 + i2.val < 8) := by omega
            have hnot2 : ¬ (8 + j2.val < 8) := by omega
            simp [e, blockE8Hyp, finSumFinEquiv, hnot1, hnot2]
  have hdet_eq : blockE8Hyp.det = (cartanCN 8).det * hyp2.det := by
    have := congrArg Matrix.det hblk
    rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂] at this
    exact this
  have htot := congrArg Matrix.det hconj10
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hSdet, one_mul, mul_one,
      hdet_eq, cartanCN_8_det, one_mul] at htot
  have hhyp : hyp2.det = -1 := by decide +kernel
  rw [hhyp] at htot
  exact htot

/-- **Universal determinant formula `det(cartanCN (10 + m)) = -(m + 1)` (`CRY-340`, `CRY-341`):**
derived directly from `cartanCN (10 + m)` for EVERY `m : ℕ` (`E_{10}: -1, E_{11}: -2, E_{12}: -3, ...`)! -/
theorem cartanCN_det_eq_neg_succ (m : ℕ) :
    (cartanCN (10 + m)).det = -((m : ℤ) + 1) := by
  let e : Fin 10 ⊕ Fin m ≃ Fin (10 + m) := finSumFinEquiv
  have hblk : Matrix.reindex e.symm e.symm (blockII91Am m) =
      Matrix.fromBlocks (cartanCN 10) 0 0 (cartanAm m) := by
    ext i j
    cases i with
    | inl i10 =>
        cases j with
        | inl j10 =>
            simp [e, blockII91Am, finSumFinEquiv, i10.isLt, j10.isLt]
        | inr jm =>
            have hnot : ¬ (10 + jm.val < 10) := by omega
            simp [e, blockII91Am, finSumFinEquiv, i10.isLt, hnot]
    | inr im =>
        cases j with
        | inl j10 =>
            have hnot : ¬ (10 + im.val < 10) := by omega
            simp [e, blockII91Am, finSumFinEquiv, hnot, j10.isLt]
        | inr jm =>
            have hnot1 : ¬ (10 + im.val < 10) := by omega
            have hnot2 : ¬ (10 + jm.val < 10) := by omega
            simp [e, blockII91Am, finSumFinEquiv, hnot1, hnot2]
  have hdet_blk : (blockII91Am m).det = (cartanCN 10).det * (cartanAm m).det := by
    have := congrArg Matrix.det hblk
    rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂] at this
    exact this
  have hconj := congrArg Matrix.det (E10_plus_m_orthog_split m)
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, splitBasis_det_one m,
      one_mul, mul_one, hdet_blk, cartanCN_10_det, cartanAm_det m] at hconj
  linarith

/-! ## §3 Exact `16D` Schur & quaternion no-go theorems over any field with `2 ≠ 0` (`CRY-342`) -/

/-- Cast `Weil16.hatT k` (`k : Fin 9`) to any commutative ring `K`. -/
def hatTCast {K : Type*} [CommRing K] (k : Fin 9) : Matrix (Fin 16) (Fin 16) K :=
  (Weil16.hatT k).map Int.cast

/-- Helper: commuting with an integer signed-permutation matrix `(i ↦ (p i, s i))` yields
`Y i j * s j = s i * Y (p i) (p j)`. -/
private theorem sp16_comm_entry {K : Type*} [Field K]
    (Y : Matrix (Fin 16) (Fin 16) K) (A : SP16)
    (hbij : Function.Bijective (fun i : Fin 16 => (A i).1))
    (hcomm : Y * (sp16ToMat A).map (Int.cast : ℤ → K) = (sp16ToMat A).map (Int.cast : ℤ → K) * Y)
    (i j : Fin 16) :
    Y i j * ((A j).2 : K) = ((A i).2 : K) * Y (A i).1 (A j).1 := by
  have hent := congrFun (congrFun hcomm i) (A j).1
  simp only [Matrix.mul_apply, Matrix.map_apply, sp16ToMat, Matrix.of_apply] at hent
  rw [Finset.sum_eq_single j] at hent
  · rw [Finset.sum_eq_single (A i).1] at hent
    · simpa using hent
    · intro k _ hki
      have hne : k ≠ (A i).1 := hki
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro k _ hkj
    have hne : (A j).1 ≠ (A k).1 := fun h => hkj (hbij.1 h.symm)
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Exact `16D` `E_6` + `alpha_8` commutant theorem (`CRY-342`, valid over EVERY field `K` with `2 ≠ 0`):**
any `16 x 16` matrix `X` over `K` commuting with `hatT 0..5` (`E_6`) and `hatT 7` (`alpha_8`) MUST
lie in the `2`-dimensional commutative algebra `span_K(1, hatT 7)`:
`X = (X 0 0) • 1 + (X 0 2) • hatTCast 7`! -/
theorem comm_E6_and_T8_16D {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (X : Matrix (Fin 16) (Fin 16) K)
    (h0 : X * hatTCast 0 = hatTCast 0 * X)
    (h1 : X * hatTCast 1 = hatTCast 1 * X)
    (h2c : X * hatTCast 2 = hatTCast 2 * X)
    (h3 : X * hatTCast 3 = hatTCast 3 * X)
    (h4 : X * hatTCast 4 = hatTCast 4 * X)
    (h5 : X * hatTCast 5 = hatTCast 5 * X)
    (h7 : X * hatTCast 7 = hatTCast 7 * X) :
    X = (X 0 0) • (1 : Matrix (Fin 16) (Fin 16) K) + (X 0 2) • hatTCast 7 := by
  have hcast_mul : ∀ (A B : Matrix (Fin 16) (Fin 16) ℤ),
      A.map (Int.cast : ℤ → K) * B.map Int.cast = (A * B).map Int.cast := by
    intro A B; ext i j; simp [Matrix.mul_apply]
  have hhat_comm : ∀ k : Fin 8, k.val ∈ ([0, 1, 2, 3, 4, 5, 7] : List ℕ) →
      Weil16.hatT 7 * Weil16.hatT ⟨k.val, by omega⟩ = Weil16.hatT ⟨k.val, by omega⟩ * Weil16.hatT 7 := by
    intro k hk
    have h := Weil16.hatT_comm_anticomm 7 ⟨k.val, by omega⟩
    have hnadj : Weil16.adj9 7 ⟨k.val, by omega⟩ = false := by
      revert hk; fin_cases k <;> decide
    simpa [hnadj] using h
  have h7c : ∀ k : Fin 8, k.val ∈ ([0, 1, 2, 3, 4, 5, 7] : List ℕ) →
      hatTCast (K := K) 7 * hatTCast ⟨k.val, by omega⟩ = hatTCast ⟨k.val, by omega⟩ * hatTCast 7 := by
    intro k hk
    unfold hatTCast
    rw [hcast_mul, hcast_mul, hhat_comm k hk]
  let Y : Matrix (Fin 16) (Fin 16) K :=
    X - (X 0 0) • (1 : Matrix (Fin 16) (Fin 16) K) - (X 0 2) • hatTCast 7
  have hY_comm : ∀ (k : Fin 8), k.val ∈ ([0, 1, 2, 3, 4, 5, 7] : List ℕ) →
      Y * (sp16ToMat (hatTSP16 k)).map (Int.cast : ℤ → K) =
      (sp16ToMat (hatTSP16 k)).map (Int.cast : ℤ → K) * Y := by
    intro k hk
    rw [sp16ToMat_hatTSP16 k]
    have hXk : X * hatTCast ⟨k.val, by omega⟩ = hatTCast ⟨k.val, by omega⟩ * X := by
      fin_cases k
      · exact h0
      · exact h1
      · exact h2c
      · exact h3
      · exact h4
      · exact h5
      · simp at hk
      · exact h7
    have h7k := h7c k hk
    change (X - (X 0 0) • 1 - (X 0 2) • hatTCast 7) * hatTCast ⟨k.val, by omega⟩ =
      hatTCast ⟨k.val, by omega⟩ * (X - (X 0 0) • 1 - (X 0 2) • hatTCast 7)
    simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, hXk, h7k]
  have hY_mul : ∀ (A B : SP16),
      Y * (sp16ToMat A).map (Int.cast : ℤ → K) = (sp16ToMat A).map Int.cast * Y →
      Y * (sp16ToMat B).map (Int.cast : ℤ → K) = (sp16ToMat B).map Int.cast * Y →
      Y * (sp16ToMat (sp16Mul A B)).map (Int.cast : ℤ → K) =
      (sp16ToMat (sp16Mul A B)).map Int.cast * Y := by
    intro A B hA hB
    rw [sp16ToMat_mul, ← hcast_mul, ← Matrix.mul_assoc, hA, Matrix.mul_assoc, hB, ← Matrix.mul_assoc]
  let D0 : SP16 := sp16Mul (hatTSP16 3) (hatTSP16 7)
  let D2 : SP16 := sp16Mul (hatTSP16 1) (hatTSP16 2)
  let D3 : SP16 := sp16Mul (hatTSP16 1) (hatTSP16 4)
  let S1 : SP16 := hatTSP16 1
  let S2 : SP16 := hatTSP16 3
  let S4 : SP16 := hatTSP16 0
  let S8 : SP16 := sp16Mul (hatTSP16 3) (hatTSP16 5)
  have hD0c := hY_mul _ _ (hY_comm 3 (by decide)) (hY_comm 7 (by decide))
  have hD2c := hY_mul _ _ (hY_comm 1 (by decide)) (hY_comm 2 (by decide))
  have hD3c := hY_mul _ _ (hY_comm 1 (by decide)) (hY_comm 4 (by decide))
  have hS1c := hY_comm 1 (by decide)
  have hS2c := hY_comm 3 (by decide)
  have hS4c := hY_comm 0 (by decide)
  have hS8c := hY_mul _ _ (hY_comm 3 (by decide)) (hY_comm 5 (by decide))
  have hprops :
      (∀ i : Fin 16, (D0 i).1 = i ∧ ((D0 i).2 = 1 ∨ (D0 i).2 = -1)) ∧
      (∀ i : Fin 16, (D2 i).1 = i ∧ ((D2 i).2 = 1 ∨ (D2 i).2 = -1)) ∧
      (∀ i : Fin 16, (D3 i).1 = i ∧ ((D3 i).2 = 1 ∨ (D3 i).2 = -1)) ∧
      (∀ i j : Fin 16, j ≠ i → j.val ≠ Nat.xor i.val 2 →
        (D0 i).2 + (D0 j).2 = 0 ∨ (D2 i).2 + (D2 j).2 = 0 ∨ (D3 i).2 + (D3 j).2 = 0) ∧
      (∀ i : Fin 16, (S1 i).1.val = Nat.xor i.val 1 ∧ ((S1 i).2 = 1 ∨ (S1 i).2 = -1)) ∧
      (∀ i : Fin 16, (S2 i).1.val = Nat.xor i.val 2 ∧ ((S2 i).2 = 1 ∨ (S2 i).2 = -1)) ∧
      (∀ i : Fin 16, (S4 i).1.val = Nat.xor i.val 4 ∧ ((S4 i).2 = 1 ∨ (S4 i).2 = -1)) ∧
      (∀ i : Fin 16, (S8 i).1.val = Nat.xor i.val 8 ∧ ((S8 i).2 = 1 ∨ (S8 i).2 = -1)) ∧
      (∀ x y : Fin 16, (S1 x).1 = (S1 y).1 → x = y) ∧
      (∀ x y : Fin 16, (S2 x).1 = (S2 y).1 → x = y) ∧
      (∀ x y : Fin 16, (S4 x).1 = (S4 y).1 → x = y) ∧
      (∀ x y : Fin 16, (S8 x).1 = (S8 y).1 → x = y) := by
    refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
            by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
            by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  have hdiag_kill : ∀ (D : SP16),
      (∀ i, (D i).1 = i ∧ ((D i).2 = 1 ∨ (D i).2 = -1)) →
      Y * (sp16ToMat D).map (Int.cast : ℤ → K) = (sp16ToMat D).map Int.cast * Y →
      ∀ i j, (D i).2 + (D j).2 = 0 → Y i j = 0 := by
    intro D hD hDc i j hopp
    have hbij : Function.Bijective (fun x : Fin 16 => (D x).1) := by
      have heq : (fun x : Fin 16 => (D x).1) = id := funext fun x => (hD x).1
      rw [heq]; exact Function.bijective_id
    have he := sp16_comm_entry Y D hbij hDc i j
    rw [(hD i).1, (hD j).1] at he
    have hdj : (D j).2 = -(D i).2 := by omega
    rw [hdj] at he
    have hsi_ne : ((D i).2 : K) ≠ 0 := by
      rcases (hD i).2 with h1s | hm1s
      · rw [h1s]; simp
      · rw [hm1s]; simp
    have h2Y : (2 : K) * ((D i).2 : K) * Y i j = 0 := by
      push_cast at he
      linear_combination -he
    rcases mul_eq_zero.mp h2Y with h2s | hY0
    · rcases mul_eq_zero.mp h2s with h20 | hs0
      · exact absurd h20 h2
      · exact absurd hs0 hsi_ne
    · exact hY0
  have hY_band : ∀ i j : Fin 16, j ≠ i → j.val ≠ Nat.xor i.val 2 → Y i j = 0 := by
    intro i j h1 h2n
    rcases hprops.2.2.2.1 i j h1 h2n with h | h | h
    · exact hdiag_kill D0 hprops.1 hD0c i j h
    · exact hdiag_kill D2 hprops.2.1 hD2c i j h
    · exact hdiag_kill D3 hprops.2.2.1 hD3c i j h
  have hshift_zero : ∀ (S : SP16),
      (∀ x y : Fin 16, (S x).1 = (S y).1 → x = y) →
      (∀ i, (S i).2 = 1 ∨ (S i).2 = -1) →
      Y * (sp16ToMat S).map (Int.cast : ℤ → K) = (sp16ToMat S).map Int.cast * Y →
      ∀ i j, Y i j = 0 → Y (S i).1 (S j).1 = 0 := by
    intro S hinj hsgn hSc i j hYij
    have hbij : Function.Bijective (fun x : Fin 16 => (S x).1) :=
      (Finite.injective_iff_bijective).mp hinj
    have he := sp16_comm_entry Y S hbij hSc i j
    rw [hYij, zero_mul] at he
    have hsi_ne : ((S i).2 : K) ≠ 0 := by
      rcases hsgn i with h1s | hm1s
      · rw [h1s]; simp
      · rw [hm1s]; simp
    exact (mul_eq_zero.mp he.symm).resolve_left hsi_ne
  have hY00 : Y 0 0 = 0 := by
    have h700 : Weil16.hatT 7 0 0 = 0 := by decide
    simp [Y, hatTCast, h700]
  have hY02 : Y 0 2 = 0 := by
    have h702 : Weil16.hatT 7 0 2 = 1 := by decide
    simp [Y, hatTCast, h702]
  have hY_all_step : ∀ (i j : Fin 16), Y i j = 0 →
      Y ⟨Nat.xor i.val 1, xor_lt_16 i 1 (by omega)⟩ ⟨Nat.xor j.val 1, xor_lt_16 j 1 (by omega)⟩ = 0 ∧
      Y ⟨Nat.xor i.val 2, xor_lt_16 i 2 (by omega)⟩ ⟨Nat.xor j.val 2, xor_lt_16 j 2 (by omega)⟩ = 0 ∧
      Y ⟨Nat.xor i.val 4, xor_lt_16 i 4 (by omega)⟩ ⟨Nat.xor j.val 4, xor_lt_16 j 4 (by omega)⟩ = 0 ∧
      Y ⟨Nat.xor i.val 8, xor_lt_16 i 8 (by omega)⟩ ⟨Nat.xor j.val 8, xor_lt_16 j 8 (by omega)⟩ = 0 := by
    intro i j hYij
    refine ⟨?_, ?_, ?_, ?_⟩
    · have := hshift_zero S1 hprops.2.2.2.2.2.2.2.2.1 (fun x => (hprops.2.2.2.2.1 x).2) hS1c i j hYij
      rwa [show (S1 i).1 = ⟨Nat.xor i.val 1, xor_lt_16 i 1 (by omega)⟩ from Fin.ext (hprops.2.2.2.2.1 i).1,
           show (S1 j).1 = ⟨Nat.xor j.val 1, xor_lt_16 j 1 (by omega)⟩ from Fin.ext (hprops.2.2.2.2.1 j).1] at this
    · have := hshift_zero S2 hprops.2.2.2.2.2.2.2.2.2.1 (fun x => (hprops.2.2.2.2.2.1 x).2) hS2c i j hYij
      rwa [show (S2 i).1 = ⟨Nat.xor i.val 2, xor_lt_16 i 2 (by omega)⟩ from Fin.ext (hprops.2.2.2.2.2.1 i).1,
           show (S2 j).1 = ⟨Nat.xor j.val 2, xor_lt_16 j 2 (by omega)⟩ from Fin.ext (hprops.2.2.2.2.2.1 j).1] at this
    · have := hshift_zero S4 hprops.2.2.2.2.2.2.2.2.2.2.1 (fun x => (hprops.2.2.2.2.2.2.1 x).2) hS4c i j hYij
      rwa [show (S4 i).1 = ⟨Nat.xor i.val 4, xor_lt_16 i 4 (by omega)⟩ from Fin.ext (hprops.2.2.2.2.2.2.1 i).1,
           show (S4 j).1 = ⟨Nat.xor j.val 4, xor_lt_16 j 4 (by omega)⟩ from Fin.ext (hprops.2.2.2.2.2.2.1 j).1] at this
    · have := hshift_zero S8 hprops.2.2.2.2.2.2.2.2.2.2.2 (fun x => (hprops.2.2.2.2.2.2.2.1 x).2) hS8c i j hYij
      rwa [show (S8 i).1 = ⟨Nat.xor i.val 8, xor_lt_16 i 8 (by omega)⟩ from Fin.ext (hprops.2.2.2.2.2.2.2.1 i).1,
           show (S8 j).1 = ⟨Nat.xor j.val 8, xor_lt_16 j 8 (by omega)⟩ from Fin.ext (hprops.2.2.2.2.2.2.2.1 j).1] at this
  have hY_reach : ∀ (c : Fin 16), Y 0 c = 0 →
      ∀ i : Fin 16, Y i ⟨Nat.xor i.val c.val, xor_lt_16 i c.val c.isLt⟩ = 0 := by
    intro c h0c i
    have hbit0 : ∀ (a b : Fin 16) (flag : Bool), Y a b = 0 →
        Y (if flag then ⟨Nat.xor a.val 1, xor_lt_16 a 1 (by omega)⟩ else a)
          (if flag then ⟨Nat.xor b.val 1, xor_lt_16 b 1 (by omega)⟩ else b) = 0 := by
      intro a b flag h; cases flag
      · simpa only [Bool.false_eq_true, ite_false] using h
      · simpa only [ite_true] using (hY_all_step a b h).1
    have hbit1 : ∀ (a b : Fin 16) (flag : Bool), Y a b = 0 →
        Y (if flag then ⟨Nat.xor a.val 2, xor_lt_16 a 2 (by omega)⟩ else a)
          (if flag then ⟨Nat.xor b.val 2, xor_lt_16 b 2 (by omega)⟩ else b) = 0 := by
      intro a b flag h; cases flag
      · simpa only [Bool.false_eq_true, ite_false] using h
      · simpa only [ite_true] using (hY_all_step a b h).2.1
    have hbit2 : ∀ (a b : Fin 16) (flag : Bool), Y a b = 0 →
        Y (if flag then ⟨Nat.xor a.val 4, xor_lt_16 a 4 (by omega)⟩ else a)
          (if flag then ⟨Nat.xor b.val 4, xor_lt_16 b 4 (by omega)⟩ else b) = 0 := by
      intro a b flag h; cases flag
      · simpa only [Bool.false_eq_true, ite_false] using h
      · simpa only [ite_true] using (hY_all_step a b h).2.2.1
    have hbit3 : ∀ (a b : Fin 16) (flag : Bool), Y a b = 0 →
        Y (if flag then ⟨Nat.xor a.val 8, xor_lt_16 a 8 (by omega)⟩ else a)
          (if flag then ⟨Nat.xor b.val 8, xor_lt_16 b 8 (by omega)⟩ else b) = 0 := by
      intro a b flag h; cases flag
      · simpa only [Bool.false_eq_true, ite_false] using h
      · simpa only [ite_true] using (hY_all_step a b h).2.2.2
    have hres := hbit3 _ _ (i.val.testBit 3) (hbit2 _ _ (i.val.testBit 2)
      (hbit1 _ _ (i.val.testBit 1) (hbit0 0 c (i.val.testBit 0) h0c)))
    have hfold_eq : ∀ (x y : Fin 16),
        (if x.val.testBit 3 then ⟨Nat.xor (if x.val.testBit 2 then ⟨Nat.xor (if x.val.testBit 1 then ⟨Nat.xor (if x.val.testBit 0 then ⟨Nat.xor y.val 1, xor_lt_16 y 1 (by omega)⟩ else y).val 2, xor_lt_16 _ 2 (by omega)⟩ else (if x.val.testBit 0 then ⟨Nat.xor y.val 1, xor_lt_16 y 1 (by omega)⟩ else y)).val 4, xor_lt_16 _ 4 (by omega)⟩ else (if x.val.testBit 1 then ⟨Nat.xor (if x.val.testBit 0 then ⟨Nat.xor y.val 1, xor_lt_16 y 1 (by omega)⟩ else y).val 2, xor_lt_16 _ 2 (by omega)⟩ else (if x.val.testBit 0 then ⟨Nat.xor y.val 1, xor_lt_16 y 1 (by omega)⟩ else y))).val 8, xor_lt_16 _ 8 (by omega)⟩ else (if x.val.testBit 2 then ⟨Nat.xor (if x.val.testBit 1 then ⟨Nat.xor (if x.val.testBit 0 then ⟨Nat.xor y.val 1, xor_lt_16 y 1 (by omega)⟩ else y).val 2, xor_lt_16 _ 2 (by omega)⟩ else (if x.val.testBit 0 then ⟨Nat.xor y.val 1, xor_lt_16 y 1 (by omega)⟩ else y)).val 4, xor_lt_16 _ 4 (by omega)⟩ else (if x.val.testBit 1 then ⟨Nat.xor (if x.val.testBit 0 then ⟨Nat.xor y.val 1, xor_lt_16 y 1 (by omega)⟩ else y).val 2, xor_lt_16 _ 2 (by omega)⟩ else (if x.val.testBit 0 then ⟨Nat.xor y.val 1, xor_lt_16 y 1 (by omega)⟩ else y)))) =
        ⟨Nat.xor x.val y.val, xor_lt_16 x y.val y.isLt⟩ := by decide +kernel
    rw [hfold_eq i 0, hfold_eq i c] at hres
    have hi0 : (⟨Nat.xor i.val (0 : Fin 16).val, xor_lt_16 i (0 : Fin 16).val (0 : Fin 16).isLt⟩ : Fin 16) = i :=
      Fin.ext (Nat.xor_zero i.val)
    rwa [hi0] at hres
  have hY_zero : Y = 0 := by
    ext i j
    by_cases hij : j = i
    · subst hij
      have := hY_reach 0 hY00 j
      simpa using this
    · by_cases hij2 : j.val = Nat.xor i.val 2
      · have hj : j = ⟨Nat.xor i.val (2 : Fin 16).val, xor_lt_16 i 2 (by omega)⟩ := Fin.ext hij2
        rw [hj]
        exact hY_reach 2 hY02 i
      · exact hY_band i j hij hij2
  have : X - ((X 0 0) • (1 : Matrix (Fin 16) (Fin 16) K) + (X 0 2) • hatTCast 7) = 0 := by
    simpa [Y, sub_sub] using hY_zero
  exact sub_eq_zero.mp this

/-- **Exact `16D` Schur no-go theorem for `E_8` (`CRY-342`, over EVERY field `K` with `2 ≠ 0`):**
any `16 x 16` matrix `X` commuting with ALL eight `E_8` generators `hatT 0..7` MUST be a scalar
multiple of the identity `X = (X 0 0) • 1`! -/
theorem comm_E8_16D_eq_scalar {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (X : Matrix (Fin 16) (Fin 16) K)
    (hcomm : ∀ k : Fin 8, X * hatTCast ⟨k.val, by omega⟩ = hatTCast ⟨k.val, by omega⟩ * X) :
    X = (X 0 0) • (1 : Matrix (Fin 16) (Fin 16) K) := by
  have hX := comm_E6_and_T8_16D h2 X
    (hcomm 0) (hcomm 1) (hcomm 2) (hcomm 3) (hcomm 4) (hcomm 5) (hcomm 7)
  have h6 : X * hatTCast 6 = hatTCast 6 * X := hcomm 6
  rw [hX] at h6
  have hcast_mul : ∀ (A B : Matrix (Fin 16) (Fin 16) ℤ),
      A.map (Int.cast : ℤ → K) * B.map Int.cast = (A * B).map Int.cast := by
    intro A B; ext i j; simp [Matrix.mul_apply]
  have h76 : (Weil16.hatT 7 * Weil16.hatT 6) 0 3 = -1 := by decide +kernel
  have h67 : (Weil16.hatT 6 * Weil16.hatT 7) 0 3 = 1 := by decide +kernel
  have hent := congrFun (congrFun h6 0) 3
  simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hatTCast, hcast_mul, Matrix.map_apply,
    h76, h67] at hent
  have hb0 : X 0 2 = 0 := by
    have h2b : (2 : K) * X 0 2 = 0 := by
      push_cast at hent
      linear_combination -hent
    exact (mul_eq_zero.mp h2b).resolve_left h2
  rw [hb0, zero_smul, add_zero] at hX
  exact hX

/-- **Strict `16D` `W(E_{10})` braid obstruction (`CRY-342`):**
over ANY field `K` with `(2 : K) ≠ 0` (including `ℚ`, `ℝ`, `ℂ`), NO nonzero `16 x 16` matrix `U10`
commuting with all eight `E_8` generators `hatT 0..7` can satisfy the `E_{10}` braid relation
`(U10 * (1 + hatT 8))^3 = c • 1` for ANY scalar `c : K`! -/
theorem no_16D_E10_extension {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (U10 : Matrix (Fin 16) (Fin 16) K) (hU : U10 ≠ 0)
    (hcomm : ∀ k : Fin 8, U10 * hatTCast ⟨k.val, by omega⟩ = hatTCast ⟨k.val, by omega⟩ * U10)
    (c : K) :
    (U10 * (1 + hatTCast 8)) ^ 3 ≠ c • (1 : Matrix (Fin 16) (Fin 16) K) := by
  have hscal := comm_E8_16D_eq_scalar h2 U10 hcomm
  have ha_ne : U10 0 0 ≠ 0 := by
    intro h0; apply hU; rw [hscal, h0, zero_smul]
  intro hbraid
  have hcast_mul : ∀ (A B : Matrix (Fin 16) (Fin 16) ℤ),
      A.map (Int.cast : ℤ → K) * B.map Int.cast = (A * B).map Int.cast := by
    intro A B; ext i j; simp [Matrix.mul_apply]
  have h8sq : Weil16.hatT 8 * Weil16.hatT 8 = -(1 : Matrix (Fin 16) (Fin 16) ℤ) :=
    (Weil16.hatT_skew_and_sq 8).2
  have h8sqK : hatTCast (K := K) 8 * hatTCast 8 = -1 := by
    unfold hatTCast; rw [hcast_mul, h8sq]; ext i j; simp [Matrix.one_apply]
  have hcube : (1 + hatTCast (K := K) 8) ^ 3 = (2 : K) • (hatTCast 8 - 1) := by
    have h2pow : (1 + hatTCast (K := K) 8) ^ 2 = (2 : K) • hatTCast 8 := by
      rw [sq, add_mul, mul_add, mul_add, one_mul, mul_one, h8sqK]
      ext i j; simp; ring
    rw [pow_succ, h2pow, Matrix.smul_mul, mul_add, mul_one, h8sqK, sub_eq_add_neg]
  have hU3 : (U10 * (1 + hatTCast 8)) ^ 3 = ((U10 0 0) ^ 3 * (2 : K)) • (hatTCast 8 - 1) := by
    conv_lhs => rw [hscal]
    rw [Matrix.smul_mul, one_mul, smul_pow, hcube, smul_smul]
  rw [hU3] at hbraid
  have h801 : Weil16.hatT 8 0 1 = 1 := by decide
  have hent := congrFun (congrFun hbraid 0) 1
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, show (0 : Fin 16) ≠ 1 by decide,
    ite_false, sub_zero, smul_eq_mul, mul_zero, hatTCast, Matrix.map_apply, h801, Int.cast_one,
    mul_one] at hent
  rcases mul_eq_zero.mp hent with ha3 | h20
  · exact ha_ne ((pow_eq_zero_iff (by norm_num)).mp ha3)
  · exact h2 h20

/-- **Strict `16D` `E_6 x A_3` (`{8, 9, 10}`) obstruction (`CRY-342`, over EVERY field `K` with `2 ≠ 0`):**
any `16 x 16` matrix `T10` commuting with `E_6` (`hatT 0..5`) and `alpha_8` (`hatT 7`), squaring
to `-I_16`, and anticommuting with `hatT 8` (`theta`) MUST collapse onto `+-hatT 7` (`node 10 = +-node 8`)! -/
theorem no_16D_E6xA3_T10 {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (T10 : Matrix (Fin 16) (Fin 16) K)
    (h0 : T10 * hatTCast 0 = hatTCast 0 * T10)
    (h1 : T10 * hatTCast 1 = hatTCast 1 * T10)
    (h2c : T10 * hatTCast 2 = hatTCast 2 * T10)
    (h3 : T10 * hatTCast 3 = hatTCast 3 * T10)
    (h4 : T10 * hatTCast 4 = hatTCast 4 * T10)
    (h5 : T10 * hatTCast 5 = hatTCast 5 * T10)
    (h7 : T10 * hatTCast 7 = hatTCast 7 * T10)
    (hsq : T10 * T10 = -(1 : Matrix (Fin 16) (Fin 16) K))
    (hanti : T10 * hatTCast 8 + hatTCast 8 * T10 = 0) :
    T10 = hatTCast 7 ∨ T10 = -hatTCast 7 := by
  have hT := comm_E6_and_T8_16D h2 T10 h0 h1 h2c h3 h4 h5 h7
  have hcast_mul : ∀ (A B : Matrix (Fin 16) (Fin 16) ℤ),
      A.map (Int.cast : ℤ → K) * B.map Int.cast = (A * B).map Int.cast := by
    intro A B; ext i j; simp [Matrix.mul_apply]
  have h78_anti : Weil16.hatT 7 * Weil16.hatT 8 + Weil16.hatT 8 * Weil16.hatT 7 = 0 := by
    have h := Weil16.hatT_comm_anticomm 7 8
    have hadj : Weil16.adj9 7 8 = true := by decide
    simp only [hadj, ite_true, neg_smul, one_smul] at h
    rw [h, neg_add_cancel]
  have h78K : hatTCast (K := K) 7 * hatTCast 8 + hatTCast 8 * hatTCast 7 = 0 := by
    unfold hatTCast; rw [hcast_mul, hcast_mul]
    ext i j
    have hij := congrFun (congrFun h78_anti i) j
    simp only [Matrix.add_apply, Matrix.zero_apply] at hij
    simp only [Matrix.add_apply, Matrix.map_apply, Matrix.zero_apply]
    rw [← Int.cast_add, hij, Int.cast_zero]
  rw [hT] at hanti
  have h2a : ((2 : K) * T10 0 0) • hatTCast (K := K) 8 = 0 := by
    have hexp :
        ((T10 0 0) • (1 : Matrix (Fin 16) (Fin 16) K) + (T10 0 2) • hatTCast 7) * hatTCast 8 +
        hatTCast 8 * ((T10 0 0) • (1 : Matrix (Fin 16) (Fin 16) K) + (T10 0 2) • hatTCast 7) =
        ((2 : K) * T10 0 0) • hatTCast 8 +
        (T10 0 2) • (hatTCast 7 * hatTCast 8 + hatTCast 8 * hatTCast 7) := by
      simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one]
      ext i j; simp; ring
    rw [hexp, h78K, smul_zero, add_zero] at hanti
    exact hanti
  have h801 : Weil16.hatT 8 0 1 = 1 := by decide
  have ha0 : T10 0 0 = 0 := by
    have hent := congrFun (congrFun h2a 0) 1
    simp only [Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul, hatTCast, Matrix.map_apply,
      h801, Int.cast_one, mul_one] at hent
    exact (mul_eq_zero.mp hent).resolve_left h2
  rw [ha0, zero_smul, zero_add] at hT
  have h7sq : Weil16.hatT 7 * Weil16.hatT 7 = -(1 : Matrix (Fin 16) (Fin 16) ℤ) :=
    (Weil16.hatT_skew_and_sq 7).2
  have h7sqK : hatTCast (K := K) 7 * hatTCast 7 = -1 := by
    unfold hatTCast; rw [hcast_mul, h7sq]; ext i j; simp [Matrix.one_apply]
  rw [hT, Matrix.smul_mul, Matrix.mul_smul, smul_smul, h7sqK] at hsq
  have hb2 : T10 0 2 * T10 0 2 = 1 := by
    have hent := congrFun (congrFun hsq 0) 0
    simp only [Matrix.smul_apply, Matrix.neg_apply, Matrix.one_apply, ite_true, smul_eq_mul] at hent
    linear_combination -hent
  have hbfact : (T10 0 2 - 1) * (T10 0 2 + 1) = 0 := by linear_combination hb2
  rcases mul_eq_zero.mp hbfact with hb1 | hbm1
  · left; rw [hT, sub_eq_zero.mp hb1, one_smul]
  · right; rw [hT, eq_neg_of_add_eq_zero_left hbm1, neg_one_smul]

/-! ## Axiom check on every headline theorem -/

#print axioms finite_bijection_returns
#print axioms E8_turn_returns_exact_30
#print axioms monotone_count_never_returns
#print axioms E9_step9_all_step_never_returns
#print axioms splitBasis_det_one
#print axioms E10_plus_m_orthog_split
#print axioms cartanAm_det
#print axioms cartanCN_det_eq_neg_succ
#print axioms comm_E6_and_T8_16D
#print axioms comm_E8_16D_eq_scalar
#print axioms no_16D_E10_extension
#print axioms no_16D_E6xA3_T10

end Physics.Stack.RecurrenceAndLadder
