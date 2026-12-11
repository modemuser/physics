import Physics.Billiard.PocketLadder
import Mathlib

/-!
# Graph-level `C_N \ {v}` decomposition, full Tail-Invariance transitivity, universal `nRoot8` Tits double-cover relations, `E_9` shift-walk invariant, and `F_2^8` Pauli kernels

**Records:** CRY-334
**Shows:**
- §1 Graph-level `C_N \ {v}` decomposition directly from `cartanCN N` and `adjCN` (closing Hostile Read L's `classifyDel` loophole): `cartanCN_del_ge10_not_posdef`, `adjCN_cut_disconnects`, `adjCN_right_is_path`, `cartanCN_left_eq_E8`, `cartanCN_left_posdef_5_to_9`.
- §2 Full Tail-Invariance transitivity over all `2^{N-9}` tail orientations (closing Hostile Read K #1): `tailStep_cons`, `tail_flips_transitive`.
- §3 Universal `nRoot8` Tits double-cover relations and half-day `weakpair` spinor signs (closing Hostile Read K #2): `nRoot8_sq`, `nRoot8_comm_PF8`, `nRoot8_comm_orthog`, `nRoot8_braid_pm1`, `nRoot8_rWeak_matter64_and_D4`.
- §4 `E_9` shift-walk invariant and `CRY-326` `F_2^8` Pauli kernels (closing Hostile Read L #2): `E9_shift_walk_invariant`, `E9_shift_walk_iter_invariant`, `F2_pauli_kernels_exact`.
**Does not show:**
- Bourbaki `E8` Cartan matrix `E8lit`, ladder adjacency `adjCN` and `cartanCN N` (`PocketLadder`), wire transform `toWire2` (`HalfDayWeakpair`), and certified `matter64` (`shape, not a result`).
- The eight half-day `weakpair` roots `rWeak a b c` (`HalfDayWeakpair`; physics labels `weakpair`, `matter parity P_F`, `Z_GUT`, `Pauli`, `chirality` are put-in readings marked `shape, not a result`). **Textbook vs model's own.**
- Textbook: positive-definiteness of finite root lattices via orthonormal embeddings, Steinberg source/sink orientation flips on a path, simply-laced Tits double-cover lifts `n_r` on root lattices, affine Weyl shift invariant `2*f - pair(x, x)`, and `F_2^8` symplectic orthogonality.
- model's own: direct graph-level proof from `cartanCN N` and `adjCN` (closing Hostile Read L's `classifyDel` loophole) that deleting any `v >= 10` leaves an isotropic `delta9` vector inside `C_N \ {v}`, while deleting `v in {5, 6, 7, 8, 9}` strictly disconnects a positive-definite Bourbaki `E8` principal subdiagram.
**Rests on:** none (mathematics only)
-/

namespace Physics.Billiard.LadderKernels

open Physics.E8.Storeys Matrix Physics.Billiard.Ten Physics.Billiard.WebMotion Physics.SpaceTime.TitsShift
  Physics.Particles.EdgeAxes Physics.Billiard.LevelOneLockout Physics.Tick.HalfDayWeakpair
  Physics.Billiard.PocketLadder

/-! ## §1 Graph-level `C_N \ {v}` decomposition directly from `cartanCN N` and `adjCN` -/

/-- **Direct non-positive-definiteness of `C_N \ {v}` for EVERY `v >= 10` (`N >= v`):**
directly from `cartanCN N` (without any lookup table), deleting node `v` (`1`-based, `10 <= v <= N`)
leaves `PocketLadder.delta9` supported strictly inside `C_N \ {v}` (`d (v - 1) = 0`) with `d != 0`
and `d^T * cartanCN N * d = 0`. -/
theorem cartanCN_del_ge10_not_posdef (N v : ℕ) (hv10 : 10 ≤ v) (hvN : v ≤ N) :
    let d : Fin N → ℤ := fun i => if h : i.val < 9 then PocketLadder.delta9 ⟨i.val, h⟩ else 0
    d ≠ 0 ∧ d ⟨v - 1, by omega⟩ = 0 ∧ (d ⬝ᵥ (cartanCN N *ᵥ d)) = 0 := by
  have h9 : 9 ≤ N := by omega
  rcases E9_null_vector_cartanCN.2.2 N h9 with ⟨hne, hq⟩
  refine ⟨hne, ?_, hq⟩
  have hnotlt : ¬ (v - 1 < 9) := by omega
  simp [hnotlt]

/-- **Direct edge-disconnection of `C_N \ {v}` from `adjCN`:**
for EVERY `v in {5, 6, 7, 8, 9}` (`1`-based), NO node `i < v - 1` is adjacent in `adjCN` to any
node `j > v - 1`. Thus deleting node `v` genuinely separates `{0..v-2}` from `{v..N-1}` inside
`cartanCN N`. -/
theorem adjCN_cut_disconnects (v : ℕ)
    (hv : v = 5 ∨ v = 6 ∨ v = 7 ∨ v = 8 ∨ v = 9)
    (i j : ℕ) (hi : i < v - 1) (hj : v - 1 < j) :
    adjCN i j = false := by
  unfold adjCN adjCNDir
  rcases hv with rfl | rfl | rfl | rfl | rfl <;>
    interval_cases i <;>
    simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne,
      decide_eq_false_iff_not, not_le] <;>
    omega

/-- **Direct right-component path theorem from `adjCN`:**
for EVERY `i, j >= 5` (`0`-based, covering all right components `{v..N-1}` for `v in {5..9}`),
`adjCN i j` is literally the straight `A`-chain adjacency `(j == i + 1) || (i == j + 1)`. -/
theorem adjCN_right_is_path (i j : ℕ) (hi : 5 ≤ i) (hj : 5 ≤ j) :
    adjCN i j = ((j == i + 1) || (i == j + 1)) := by
  by_cases hij : j = i + 1
  · subst hij
    unfold adjCN adjCNDir
    by_cases h5 : i = 5
    · subst h5; decide
    by_cases h6 : i = 6
    · subst h6; decide
    have h7 : 7 ≤ i := by omega
    simp [h7]
  by_cases hji : i = j + 1
  · subst hji
    unfold adjCN adjCNDir
    by_cases h5 : j = 5
    · subst h5; decide
    by_cases h6 : j = 6
    · subst h6; decide
    have h7 : 7 ≤ j := by omega
    simp [h7]
  have hrhs : ((j == i + 1) || (i == j + 1)) = false := by
    simp [hij, hji]
  rw [hrhs]
  unfold adjCN adjCNDir
  simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne,
    decide_eq_false_iff_not, not_le]
  omega

/-- **Exact match between the `{0..7}` block of `cartanCN N` and Bourbaki `E8lit` (`e8Entry`)**
for EVERY rank `N >= 8`. -/
theorem cartanCN_left_eq_E8 (N : ℕ) (hN : 8 ≤ N) (i j : Fin 8) :
    cartanCN N ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ = e8Entry i j := by
  have h8 : cartanCN N ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ = cartanCN 8 i j := by
    simp only [cartanCN, Matrix.of_apply, Fin.ext_iff]
  rw [h8]
  fin_cases i <;> fin_cases j <;> decide

/-- Integer wire identity: `4 * pair8 x x = ∑ i, (toWire2 x i)^2` for ALL `x : Fin 8 → ℤ`. -/
theorem four_mul_pair8_eq_wire2 (x : Fin 8 → ℤ) :
    4 * pair8 x x = ∑ i : Fin 8, (toWire2 x i) ^ 2 := by
  simp only [pair8, toWire2, dotProduct, Matrix.mulVec, Fin.sum_univ_eight]
  simp only [E8lit, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Injectivity of `toWire2`: `toWire2 x = 0 → x = 0` for ALL `x : Fin 8 → ℤ`. -/
theorem toWire2_eq_zero_imp (x : Fin 8 → ℤ) (h : ∀ i : Fin 8, toWire2 x i = 0) : x = 0 := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
  have h4 := h 4; have h5 := h 5; have h6 := h 6; have h7 := h 7
  simp only [toWire2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3 h4 h5 h6 h7
  ext i
  fin_cases i <;> dsimp <;> omega

/-- Strict positive-definiteness of Bourbaki `E8` (`pair8 x x > 0` for all `x ≠ 0`). -/
theorem pair8_pos_of_ne_zero (x : Fin 8 → ℤ) (hx : x ≠ 0) : 0 < pair8 x x := by
  have h4 := four_mul_pair8_eq_wire2 x
  have hnonneg : 0 ≤ ∑ i : Fin 8, (toWire2 x i) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg (toWire2 x i)
  have hne0 : ∑ i : Fin 8, (toWire2 x i) ^ 2 ≠ 0 := by
    intro hsum0
    have hall : ∀ i : Fin 8, toWire2 x i = 0 := fun i => by
      have hi : (toWire2 x i) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (toWire2 x j))).mp hsum0 i (Finset.mem_univ i)
      exact sq_eq_zero_iff.mp hi
    exact hx (toWire2_eq_zero_imp x hall)
  omega

/-- **Direct positive-definiteness of ALL left subdiagrams `{0..k-1}` (`k <= 8`, covering `v = 5..9`)
of `cartanCN N`:** for EVERY `N >= 8`, EVERY `k <= 8`, and EVERY nonzero `x : Fin k → ℤ`, the
induced principal block of `cartanCN N` on `{0..k-1}` has strictly positive quadratic form! -/
theorem cartanCN_left_posdef_5_to_9 (N k : ℕ) (hN : 8 ≤ N) (hk : k ≤ 8)
    (x : Fin k → ℤ) (hx : x ≠ 0) :
    0 < x ⬝ᵥ (Matrix.submatrix (cartanCN N)
      (fun i : Fin k => ⟨i.val, by omega⟩)
      (fun j : Fin k => ⟨j.val, by omega⟩) *ᵥ x) := by
  let x8 : Fin 8 → ℤ := fun i => if h : i.val < k then x ⟨i.val, h⟩ else 0
  have hx8 : x8 ≠ 0 := by
    intro h0
    apply hx
    ext i
    have hi := congrFun h0 ⟨i.val, by omega⟩
    simp [x8, i.isLt] at hi
    exact hi
  have heq : x ⬝ᵥ (Matrix.submatrix (cartanCN N)
      (fun i : Fin k => ⟨i.val, by omega⟩)
      (fun j : Fin k => ⟨j.val, by omega⟩) *ᵥ x) = pair8 x8 x8 := by
    simp only [pair8, dotProduct, Matrix.mulVec, Matrix.submatrix_apply]
    have hinner : ∀ a : Fin 8, (ha : a.val < k) →
        (∑ b : Fin 8, E8lit a b * x8 b) =
        ∑ b : Fin k, cartanCN N ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ * x b := by
      intro a ha
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun b : Fin 8 => b.val < k)]
      have hz : ∑ b ∈ Finset.univ.filter (fun b : Fin 8 => ¬ b.val < k), E8lit a b * x8 b = 0 := by
        refine Finset.sum_eq_zero fun b hb => ?_
        have hnot : ¬ b.val < k := (Finset.mem_filter.mp hb).2
        simp [x8, hnot]
      rw [hz, add_zero]
      refine Finset.sum_bij (fun b hb => ⟨b.val, (Finset.mem_filter.mp hb).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro b1 _ b2 _ h12; exact Fin.ext (Fin.mk.inj h12)
      · intro b _; exact ⟨⟨b.val, by omega⟩, by simp [b.isLt], Fin.ext rfl⟩
      · intro b hb
        have hlt : b.val < k := (Finset.mem_filter.mp hb).2
        have hent : cartanCN N ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ = E8lit a b :=
          cartanCN_left_eq_E8 N hN a b
        simp only [x8, hlt, dite_true, hent]
    symm
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : Fin 8 => a.val < k)]
    have hz : ∑ a ∈ Finset.univ.filter (fun a : Fin 8 => ¬ a.val < k),
        x8 a * ∑ b : Fin 8, E8lit a b * x8 b = 0 := by
      refine Finset.sum_eq_zero fun a ha => ?_
      have hnot : ¬ a.val < k := (Finset.mem_filter.mp ha).2
      simp [x8, hnot]
    rw [hz, add_zero]
    refine Finset.sum_bij (fun a ha => ⟨a.val, (Finset.mem_filter.mp ha).2⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a1 _ a2 _ h12; exact Fin.ext (Fin.mk.inj h12)
    · intro a _; exact ⟨⟨a.val, by omega⟩, by simp [a.isLt], Fin.ext rfl⟩
    · intro a ha
      have hlt : a.val < k := (Finset.mem_filter.mp ha).2
      simp only [x8, hlt, dite_true, hinner a hlt]
  rw [heq]
  exact pair8_pos_of_ne_zero x8 hx8

/-! ## §2 Full Tail-Invariance transitivity over all `2^{N-9}` tail orientations (`CRY-321`, Hostile Read K #1) -/

/-- Valid single Steinberg source/sink flip strictly on a tail node `10 + k` (`k : Fin m`, NEVER
touching node `9`) acting on a tail orientation `o : Fin m → Bool` of edges `(9,10)..(N-1,N)`.
- If `k.val + 1 = m` (the leaf node `N`), `k` is always a source or sink and flips edge `k`.
- If `h : k.val + 1 < m` (interior tail node `10 + k`), `k` is a source or sink iff its two
  incident edges point oppositely (`o k ≠ o (k+1)`), and flipping toggles both edges. -/
def TailFlipAt {m : ℕ} (k : Fin m) (o₁ o₂ : Fin m → Bool) : Prop :=
  if h : k.val + 1 < m then
    o₁ k ≠ o₁ ⟨k.val + 1, h⟩ ∧
    o₂ = fun i => if i = k ∨ i = ⟨k.val + 1, h⟩ then !(o₁ i) else o₁ i
  else
    o₂ = fun i => if i = k then !(o₁ i) else o₁ i

/-- One valid `{10..N}` Steinberg tail flip step. -/
def TailStep {m : ℕ} (o₁ o₂ : Fin m → Bool) : Prop :=
  ∃ k : Fin m, TailFlipAt k o₁ o₂

/-- Lifting a valid `{11..N}` flip on `Fin m` to `Fin (m + 1)` leaves edge `0` (`(9, 10)`) fixed. -/
theorem tailStep_cons {m : ℕ} (b : Bool) {o₁ o₂ : Fin m → Bool} (hstep : TailStep o₁ o₂) :
    TailStep (Fin.cons b o₁) (Fin.cons b o₂) := by
  rcases hstep with ⟨k, hk⟩
  refine ⟨k.succ, ?_⟩
  unfold TailFlipAt at hk ⊢
  by_cases hlt : k.val + 1 < m
  · have hlt' : k.val + 1 + 1 < m + 1 := by omega
    have hmk : ∀ h : k.val + 1 + 1 < m + 1,
        (⟨k.val + 1 + 1, h⟩ : Fin (m + 1)) = (⟨k.val + 1, hlt⟩ : Fin m).succ := fun _ => rfl
    simp only [hlt, dite_true] at hk
    simp only [Fin.val_succ, hlt', dite_true]
    rcases hk with ⟨hne, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [Fin.cons_succ, hmk hlt', Fin.cons_succ]
      exact hne
    · ext i
      refine Fin.cases ?_ (fun j => ?_) i
      · have h1 : (0 : Fin (m + 1)) ≠ k.succ := (Fin.succ_ne_zero k).symm
        have h2 : (0 : Fin (m + 1)) ≠ (⟨k.val + 1, hlt⟩ : Fin m).succ := (Fin.succ_ne_zero _).symm
        simp only [Fin.cons_zero, hmk hlt', h1, h2, or_self, ite_false]
      · simp only [Fin.cons_succ, hmk hlt', Fin.succ_inj]
  · have hlt' : ¬ (k.succ.val + 1 < m + 1) := by simp; omega
    simp only [hlt, dite_false] at hk
    simp only [hlt', dite_false]
    subst hk
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · have h1 : (0 : Fin (m + 1)) ≠ k.succ := (Fin.succ_ne_zero k).symm
      simp [Fin.cons_zero, h1]
    · simp only [Fin.cons_succ, Fin.succ_inj]

/-- Lifting any multi-step `{11..N}` tail flip chain leaves edge `0` fixed. -/
theorem tailReach_cons {m : ℕ} (b : Bool) {o₁ o₂ : Fin m → Bool}
    (hreach : Relation.ReflTransGen TailStep o₁ o₂) :
    Relation.ReflTransGen TailStep (Fin.cons b o₁) (Fin.cons b o₂) := by
  induction hreach with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.tail ih (tailStep_cons b hstep)

/-- Decomposition of any `o : Fin (m + 1) → Bool` into `Fin.cons (o 0) (fun j => o j.succ)`. -/
theorem fin_cons_head_tail {m : ℕ} (o : Fin (m + 1) → Bool) :
    Fin.cons (o 0) (fun j : Fin m => o j.succ) = o := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [Fin.cons_zero]
  · simp [Fin.cons_succ]

/-- **Full Tail-Invariance transitivity theorem (`CRY-321`, Hostile Read K #1):**
for EVERY tail length `m = N - 9` (`m : ℕ`) and ANY two tail orientations `o₁, o₂ : Fin m → Bool`,
`o₂` is reachable from `o₁` by a finite sequence of valid Steinberg source/sink flips strictly
inside `{10..N}` (leaving the `E_9` orientation completely fixed). -/
theorem tail_flips_transitive :
    ∀ (m : ℕ) (o₁ o₂ : Fin m → Bool), Relation.ReflTransGen TailStep o₁ o₂
  | 0, o₁, o₂ => by
      have h : o₁ = o₂ := Subsingleton.elim o₁ o₂
      rw [h]
  | m + 1, o₁, o₂ => by
      let t₁ : Fin m → Bool := fun j => o₁ j.succ
      let t₂ : Fin m → Bool := fun j => o₂ j.succ
      by_cases h0 : o₁ 0 = o₂ 0
      · have hsub := tail_flips_transitive m t₁ t₂
        have hlifted := tailReach_cons (o₁ 0) hsub
        rw [fin_cons_head_tail o₁, h0, fin_cons_head_tail o₂] at hlifted
        exact hlifted
      · have hflip0 : (!o₁ 0) = o₂ 0 := by cases h1 : o₁ 0 <;> cases h2 : o₂ 0 <;> simp_all
        cases m with
        | zero =>
            refine Relation.ReflTransGen.single ⟨0, ?_⟩
            unfold TailFlipAt
            simp only [Fin.val_zero, zero_add, lt_self_iff_false, dite_false]
            ext i
            have hi : i = 0 := Fin.eq_zero i
            subst hi
            simp [hflip0]
        | succ m' =>
            let tMid : Fin (m' + 1) → Bool := fun _ => !o₁ 0
            have h1 := tailReach_cons (o₁ 0) (tail_flips_transitive (m' + 1) t₁ tMid)
            rw [fin_cons_head_tail o₁] at h1
            let tAfter : Fin (m' + 1) → Bool := fun j => if j = 0 then o₁ 0 else !o₁ 0
            have hstep : TailStep (Fin.cons (o₁ 0) tMid) (Fin.cons (o₂ 0) tAfter) := by
              refine ⟨0, ?_⟩
              unfold TailFlipAt
              have hlt : (0 : Fin (m' + 2)).val + 1 < m' + 2 := by simp
              have h1eq : (⟨(0 : Fin (m' + 2)).val + 1, hlt⟩ : Fin (m' + 2)) =
                  (0 : Fin (m' + 1)).succ := by ext; simp
              simp only [hlt, dite_true, h1eq]
              refine ⟨?_, ?_⟩
              · simp [Fin.cons_zero, tMid]
              · ext i
                refine Fin.cases ?_ (fun j => ?_) i
                · simp [Fin.cons_zero, hflip0]
                · simp only [Fin.cons_succ, Fin.succ_ne_zero, false_or, Fin.succ_inj]
                  by_cases hj : j = 0
                  · subst hj; simp [tMid, tAfter]
                  · simp [tMid, tAfter, hj]
            have h2 := tailReach_cons (o₂ 0) (tail_flips_transitive (m' + 1) tAfter t₂)
            rw [fin_cons_head_tail o₂] at h2
            exact Relation.ReflTransGen.trans (Relation.ReflTransGen.tail h1 hstep) h2

/-! ## §3 Universal `nRoot8` Tits double-cover relations and half-day `weakpair` spinor signs (`CRY-322`) -/

/-- Upper-triangular Bourbaki `E_8` bilinear form `B8Form u v`. -/
def B8Form (u v : Fin 8 → ℤ) : ℤ :=
  -(u 0 * v 2 + u 1 * v 3 + u 2 * v 3 + u 3 * v 4 + u 4 * v 5 + u 5 * v 6 + u 6 * v 7)

theorem B8Form_add_right (u a b : Fin 8 → ℤ) : B8Form u (a + b) = B8Form u a + B8Form u b := by
  simp only [B8Form, Pi.add_apply]; ring

theorem B8Form_sub_right (u a b : Fin 8 → ℤ) : B8Form u (a - b) = B8Form u a - B8Form u b := by
  simp only [B8Form, Pi.sub_apply]; ring

theorem B8Form_smul_right (u v : Fin 8 → ℤ) (c : ℤ) : B8Form u (c • v) = c * B8Form u v := by
  simp only [B8Form, Pi.smul_apply, smul_eq_mul]; ring

theorem pair8_symm (u v : Fin 8 → ℤ) : pair8 u v = pair8 v u := by
  simp only [pair8, dotProduct, Matrix.mulVec, Fin.sum_univ_eight]
  simp only [E8lit, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem pair8_add_right (u a b : Fin 8 → ℤ) : pair8 u (a + b) = pair8 u a + pair8 u b := by
  simp only [pair8, dotProduct, Matrix.mulVec, Fin.sum_univ_eight, Pi.add_apply]
  ring

theorem pair8_smul_right (u v : Fin 8 → ℤ) (c : ℤ) : pair8 u (c • v) = c * pair8 u v := by
  simp only [pair8, dotProduct, Matrix.mulVec, Fin.sum_univ_eight, Pi.smul_apply,
    smul_eq_mul]
  ring

theorem pair8_eq_B8_add (u v : Fin 8 → ℤ) :
    pair8 u v = B8Form u v + B8Form v u + 2 * (∑ i : Fin 8, u i * v i) := by
  simp only [pair8, B8Form, dotProduct, Matrix.mulVec, Fin.sum_univ_eight]
  simp only [E8lit, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem B8Form_zmod2_symm (u v : Fin 8 → ℤ) :
    ((B8Form u v : ℤ) : ZMod 2) + ((B8Form v u : ℤ) : ZMod 2) = (pair8 u v : ZMod 2) := by
  have h := pair8_eq_B8_add u v
  have hdvd : 2 ∣ pair8 u v - (B8Form u v + B8Form v u) :=
    ⟨∑ i : Fin 8, u i * v i, by omega⟩
  have heq := zmod2_eq_of_dvd_sub hdvd
  simpa [Int.cast_add] using heq.symm

/-- Universal `E_8` root Tits double-cover lift `nRoot8 r c (x, e)` on `ℤ^8 × ZMod 2`. -/
def nRoot8 (r : Fin 8 → ℤ) (c : ZMod 2) (st : (Fin 8 → ℤ) × ZMod 2) : (Fin 8 → ℤ) × ZMod 2 :=
  let p := pair8 r st.1
  (reflRoot8 r st.1,
    st.2 + ((tri p + p * B8Form r st.1 + tri (p - 1) * B8Form r r : ℤ) : ZMod 2) + (p : ZMod 2) * c)

/-- Matter parity involution `PF8 (x, e) = (x, e + x_6 mod 2)` on `ℤ^8 × ZMod 2` (`shape, not a result`). -/
def PF8 (st : (Fin 8 → ℤ) × ZMod 2) : (Fin 8 → ℤ) × ZMod 2 :=
  (st.1, st.2 + (st.1 5 : ZMod 2))

theorem tri_sub_one_add_neg (p : ℤ) :
    ((tri (p - 1) + tri (-p - 1) : ℤ) : ZMod 2) = (p : ZMod 2) := by
  have h1 := two_mul_tri (p - 1)
  have h2 := two_mul_tri (-p - 1)
  have hsum : tri (p - 1) + tri (-p - 1) = p * p := by nlinarith
  rw [hsum, Int.cast_mul, ← sq, zmod2_sq]

/-- Helper: `tri (z - 1) = tri z + z` in `ZMod 2`. -/
theorem tri_sub_one_zmod2 (z : ℤ) :
    ((tri (z - 1) : ℤ) : ZMod 2) = ((tri z : ℤ) : ZMod 2) + (z : ZMod 2) := by
  have h1 := two_mul_tri (z - 1)
  have h2 := two_mul_tri z
  have hdiff : tri z - tri (z - 1) = z := by linarith
  have hcast : ((tri z : ℤ) : ZMod 2) - ((tri (z - 1) : ℤ) : ZMod 2) = (z : ZMod 2) := by
    rw [← Int.cast_sub, hdiff]
  exact (by decide : ∀ a b c : ZMod 2, a - b = c → b = a + c) _ _ _ hcast

/-- Helper: `tri (a - b) = tri a + tri b + a * b + b` in `ZMod 2`. -/
theorem tri_sub_zmod2 (a b : ℤ) :
    ((tri (a - b) : ℤ) : ZMod 2) =
      ((tri a : ℤ) : ZMod 2) + ((tri b : ℤ) : ZMod 2) + (a : ZMod 2) * (b : ZMod 2) + (b : ZMod 2) := by
  have h1 := tri_add a (-b)
  have h2 := tri_add_tri_neg_zmod b
  have hself := zmod2_add_self ((tri b : ℤ) : ZMod 2)
  have hneg := zmod2_neg_eq (b : ZMod 2)
  have hsub : a - b = a + -b := sub_eq_add_neg a b
  rw [hsub, h1]
  push_cast at h2 ⊢
  rw [hneg]
  linear_combination h2 - hself

/-- **Universal `nRoot8` squaring formula (`CRY-322`):**
for EVERY `E_8` root `r` (`pair8 r r = 2`), EVERY `c : ZMod 2`, and EVERY `(x, e) : ℤ^8 × ZMod 2`,
`nRoot8 r c (nRoot8 r c (x, e)) = (x, e + pair8 r x mod 2)`! -/
theorem nRoot8_sq (r x : Fin 8 → ℤ) (hr : pair8 r r = 2) (c e : ZMod 2) :
    nRoot8 r c (nRoot8 r c (x, e)) = (x, e + (pair8 r x : ZMod 2)) := by
  set p := pair8 r x
  have hp' : pair8 r (reflRoot8 r x) = -p := by
    unfold reflRoot8
    rw [pair8_sub_right, pair8_smul_right, hr]; ring
  have hv : reflRoot8 r (reflRoot8 r x) = x := by
    change reflRoot8 r x - pair8 r (reflRoot8 r x) • r = x
    rw [hp']
    unfold reflRoot8
    ext i; simp; ring
  have hB' : B8Form r (reflRoot8 r x) = B8Form r x - p * B8Form r r := by
    unfold reflRoot8
    rw [B8Form_sub_right, B8Form_smul_right]
  unfold nRoot8
  dsimp only
  rw [hv, hp', hB']
  refine Prod.ext rfl ?_
  have htri1 : ((tri (-p) : ℤ) : ZMod 2) = ((tri p : ℤ) : ZMod 2) + (p : ZMod 2) := by
    have h := tri_add_tri_neg_zmod p
    have hself := zmod2_add_self ((tri p : ℤ) : ZMod 2)
    push_cast at h; linear_combination h - hself
  have htri2 : ((tri (-p - 1) : ℤ) : ZMod 2) = ((tri (p - 1) : ℤ) : ZMod 2) + (p : ZMod 2) := by
    have h := tri_sub_one_add_neg p
    have hself := zmod2_add_self ((tri (p - 1) : ℤ) : ZMod 2)
    push_cast at h; linear_combination h - hself
  push_cast
  rw [htri1, htri2]
  have hz : ∀ (e pz tp tpm bx brr c : ZMod 2),
      e + (tp + pz * bx + tpm * brr) + pz * c +
        (tp + pz + (-pz) * (bx - pz * brr) + (tpm + pz) * brr) + (-pz) * c = e + pz := by
    decide
  exact hz e (p : ZMod 2) ((tri p : ℤ) : ZMod 2) ((tri (p - 1) : ℤ) : ZMod 2)
    (B8Form r x : ZMod 2) (B8Form r r : ZMod 2) c

/-- **Universal `P_F` commutation of `nRoot8` (`CRY-322`):**
for EVERY root `r` with even 6th coordinate (`2 ∣ r 5`, including ALL `8` `rWeak a b c`),
`nRoot8 r c` commutes with `PF8` on ALL of `ℤ^8 × ZMod 2`. -/
theorem nRoot8_comm_PF8 (r : Fin 8 → ℤ) (h5 : 2 ∣ r 5) (c : ZMod 2)
    (st : (Fin 8 → ℤ) × ZMod 2) :
    nRoot8 r c (PF8 st) = PF8 (nRoot8 r c st) := by
  rcases st with ⟨x, e⟩
  unfold nRoot8 PF8 reflRoot8
  dsimp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  refine Prod.ext rfl ?_
  have hr5 : (r 5 : ZMod 2) = 0 := zmod2_int_even h5
  push_cast
  rw [hr5]
  ring

/-- **Universal orthogonal commutation of `nRoot8` (`CRY-322`):**
for ANY two orthogonal roots `r1, r2` (`pair8 r1 r1 = 2`, `pair8 r2 r2 = 2`, `pair8 r1 r2 = 0`),
ANY `c1, c2 : ZMod 2`, and ANY state `st : ℤ^8 × ZMod 2`, `nRoot8 r1 c1` and `nRoot8 r2 c2`
commute identically! -/
theorem nRoot8_comm_orthog (r1 r2 : Fin 8 → ℤ)
    (_h1 : pair8 r1 r1 = 2) (_h2 : pair8 r2 r2 = 2) (h12 : pair8 r1 r2 = 0)
    (c1 c2 : ZMod 2) (st : (Fin 8 → ℤ) × ZMod 2) :
    nRoot8 r1 c1 (nRoot8 r2 c2 st) = nRoot8 r2 c2 (nRoot8 r1 c1 st) := by
  rcases st with ⟨x, e⟩
  set p1 := pair8 r1 x
  set p2 := pair8 r2 x
  have h21 : pair8 r2 r1 = 0 := by rw [pair8_symm, h12]
  have hp1_s2 : pair8 r1 (reflRoot8 r2 x) = p1 := by
    unfold reflRoot8; rw [pair8_sub_right, pair8_smul_right, h12]; ring
  have hp2_s1 : pair8 r2 (reflRoot8 r1 x) = p2 := by
    unfold reflRoot8; rw [pair8_sub_right, pair8_smul_right, h21]; ring
  have hvec : reflRoot8 r1 (reflRoot8 r2 x) = reflRoot8 r2 (reflRoot8 r1 x) := by
    change reflRoot8 r2 x - pair8 r1 (reflRoot8 r2 x) • r1 =
      reflRoot8 r1 x - pair8 r2 (reflRoot8 r1 x) • r2
    rw [hp1_s2, hp2_s1]
    unfold reflRoot8
    ext i; simp; ring
  have hB12 : B8Form r1 (reflRoot8 r2 x) = B8Form r1 x - p2 * B8Form r1 r2 := by
    unfold reflRoot8; rw [B8Form_sub_right, B8Form_smul_right]
  have hB21 : B8Form r2 (reflRoot8 r1 x) = B8Form r2 x - p1 * B8Form r2 r1 := by
    unfold reflRoot8; rw [B8Form_sub_right, B8Form_smul_right]
  have hBsym : ((B8Form r1 r2 : ℤ) : ZMod 2) = ((B8Form r2 r1 : ℤ) : ZMod 2) := by
    have hs := B8Form_zmod2_symm r1 r2
    rw [h12, Int.cast_zero] at hs
    have hself := zmod2_add_self ((B8Form r2 r1 : ℤ) : ZMod 2)
    linear_combination hs - hself
  unfold nRoot8
  dsimp only
  rw [hvec, hp1_s2, hp2_s1, hB12, hB21]
  refine Prod.ext rfl ?_
  push_cast
  rw [hBsym]
  ring

theorem zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Helper `ZMod 2` polynomial identity for `nRoot8_braid_pm1` (`s = 1` case, 4 cases on `a1, a2`). -/
theorem braid_zmod2_pos (e a1 a2 t1 t2 b11 b22 b12 bx1 bx2 c1 c2 : ZMod 2) :
    e + (t1 + a1 * bx1 + (t1 + a1) * b11) + a1 * c1 +
      (t2 + t1 + a2 * a1 + a1 + (a2 - a1) * (bx2 - a1 * (1 + b12)) +
        (t2 + t1 + a2 * a1 + a1 + (a2 - a1)) * b22) + (a2 - a1) * c2 +
      (t2 + a2 + -(a2 * (bx1 - a1 * b11 - (a2 - a1) * b12)) +
        (t2 + a2 + -a2) * b11) + -(a2 * c1) =
    e + (t2 + a2 * bx2 + (t2 + a2) * b22) + a2 * c2 +
      (t1 + t2 + a1 * a2 + a2 + (a1 - a2) * (bx1 - a2 * b12) +
        (t1 + t2 + a1 * a2 + a2 + (a1 - a2)) * b11) + (a1 - a2) * c1 +
      (t1 + a1 + -(a1 * (bx2 - a2 * b22 - (a1 - a2) * (1 + b12))) +
        (t1 + a1 + -a1) * b22) + -(a1 * c2) := by
  rcases zmod2_cases a1 with rfl | rfl <;> rcases zmod2_cases a2 with rfl | rfl <;> ring_nf

/-- Helper `ZMod 2` polynomial identity for `nRoot8_braid_pm1` (`s = -1` case, 4 cases on `a1, a2`). -/
theorem braid_zmod2_neg (e a1 a2 t1 t2 b11 b22 b12 bx1 bx2 c1 c2 : ZMod 2) :
    e + (t1 + a1 * bx1 + (t1 + a1) * b11) + a1 * c1 +
      (t2 + (t1 + a1) + -(a2 * a1) + -a1 + (a2 - -a1) * (bx2 - a1 * (1 + b12)) +
        (t2 + (t1 + a1) + -(a2 * a1) + -a1 + (a2 - -a1)) * b22) + (a2 - -a1) * c2 +
      (t2 + a2 * (bx1 - a1 * b11 - (a2 - -a1) * b12) +
        (t2 + a2) * b11) + a2 * c1 =
    e + (t2 + a2 * bx2 + (t2 + a2) * b22) + a2 * c2 +
      (t1 + (t2 + a2) + -(a1 * a2) + -a2 + (a1 - -a2) * (bx1 - a2 * b12) +
        (t1 + (t2 + a2) + -(a1 * a2) + -a2 + (a1 - -a2)) * b11) + (a1 - -a2) * c1 +
      (t1 + a1 * (bx2 - a2 * b22 - (a1 - -a2) * (1 + b12)) +
        (t1 + a1) * b22) + a1 * c2 := by
  rcases zmod2_cases a1 with rfl | rfl <;> rcases zmod2_cases a2 with rfl | rfl <;> ring_nf

/-- **Universal braid relation of `nRoot8` (`CRY-322`):**
for ANY two roots `r1, r2` with `pair8 r1 r1 = 2`, `pair8 r2 r2 = 2`, and `pair8 r1 r2 ∈ {1, -1}`,
ANY `c1, c2 : ZMod 2`, and ANY state `st : ℤ^8 × ZMod 2`,
`nRoot8 r1 c1 (nRoot8 r2 c2 (nRoot8 r1 c1 st)) = nRoot8 r2 c2 (nRoot8 r1 c1 (nRoot8 r2 c2 st))`! -/
theorem nRoot8_braid_pm1 (r1 r2 : Fin 8 → ℤ)
    (h1 : pair8 r1 r1 = 2) (h2 : pair8 r2 r2 = 2)
    (h12 : pair8 r1 r2 = 1 ∨ pair8 r1 r2 = -1)
    (c1 c2 : ZMod 2) (st : (Fin 8 → ℤ) × ZMod 2) :
    nRoot8 r1 c1 (nRoot8 r2 c2 (nRoot8 r1 c1 st)) =
    nRoot8 r2 c2 (nRoot8 r1 c1 (nRoot8 r2 c2 st)) := by
  rcases st with ⟨x, e⟩
  set p1 := pair8 r1 x
  set p2 := pair8 r2 x
  set s := pair8 r1 r2
  have hs2 : s * s = 1 := by rcases h12 with h | h <;> rw [h] <;> decide
  have hs_zmod : (s : ZMod 2) = 1 := by rcases h12 with h | h <;> rw [h] <;> decide
  have h21 : pair8 r2 r1 = s := by rw [pair8_symm]
  have hBsym : ((B8Form r1 r2 : ℤ) : ZMod 2) + ((B8Form r2 r1 : ℤ) : ZMod 2) = 1 := by
    have h := B8Form_zmod2_symm r1 r2
    rw [hs_zmod] at h; exact h
  have hp1_1 : pair8 r1 (reflRoot8 r1 x) = -p1 := by
    unfold reflRoot8; rw [pair8_sub_right, pair8_smul_right, h1]; ring
  have hp2_2 : pair8 r2 (reflRoot8 r2 x) = -p2 := by
    unfold reflRoot8; rw [pair8_sub_right, pair8_smul_right, h2]; ring
  have hp2_1 : pair8 r2 (reflRoot8 r1 x) = p2 - s * p1 := by
    unfold reflRoot8; rw [pair8_sub_right, pair8_smul_right, h21]; ring
  have hp1_2 : pair8 r1 (reflRoot8 r2 x) = p1 - s * p2 := by
    unfold reflRoot8; rw [pair8_sub_right, pair8_smul_right]; ring
  have hp1_21 : pair8 r1 (reflRoot8 r2 (reflRoot8 r1 x)) = -s * p2 := by
    change pair8 r1 (reflRoot8 r1 x - pair8 r2 (reflRoot8 r1 x) • r2) = -s * p2
    rw [pair8_sub_right, pair8_smul_right, hp1_1, hp2_1]
    calc -p1 - (p2 - s * p1) * s = -p1 + (s * s) * p1 - s * p2 := by ring
      _ = -p1 + 1 * p1 - s * p2 := by rw [hs2]
      _ = -s * p2 := by ring
  have hp2_12 : pair8 r2 (reflRoot8 r1 (reflRoot8 r2 x)) = -s * p1 := by
    change pair8 r2 (reflRoot8 r2 x - pair8 r1 (reflRoot8 r2 x) • r1) = -s * p1
    rw [pair8_sub_right, pair8_smul_right, hp2_2, hp1_2, h21]
    calc -p2 - (p1 - s * p2) * s = -p2 + (s * s) * p2 - s * p1 := by ring
      _ = -p2 + 1 * p2 - s * p1 := by rw [hs2]
      _ = -s * p1 := by ring
  have hvec : reflRoot8 r1 (reflRoot8 r2 (reflRoot8 r1 x)) =
      reflRoot8 r2 (reflRoot8 r1 (reflRoot8 r2 x)) := by
    change (reflRoot8 r1 x - pair8 r2 (reflRoot8 r1 x) • r2) -
        pair8 r1 (reflRoot8 r2 (reflRoot8 r1 x)) • r1 =
      (reflRoot8 r2 x - pair8 r1 (reflRoot8 r2 x) • r1) -
        pair8 r2 (reflRoot8 r1 (reflRoot8 r2 x)) • r2
    rw [hp2_1, hp1_21, hp1_2, hp2_12]
    unfold reflRoot8
    ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rcases h12 with hs | hs <;> rw [hs] <;> ring
  have hB2_1 : B8Form r2 (reflRoot8 r1 x) = B8Form r2 x - p1 * B8Form r2 r1 := by
    unfold reflRoot8; rw [B8Form_sub_right, B8Form_smul_right]
  have hB1_21 : B8Form r1 (reflRoot8 r2 (reflRoot8 r1 x)) =
      B8Form r1 x - p1 * B8Form r1 r1 - (p2 - s * p1) * B8Form r1 r2 := by
    change B8Form r1 (reflRoot8 r1 x - pair8 r2 (reflRoot8 r1 x) • r2) = _
    rw [B8Form_sub_right, B8Form_smul_right, hp2_1]
    unfold reflRoot8; rw [B8Form_sub_right, B8Form_smul_right]
  have hB1_2 : B8Form r1 (reflRoot8 r2 x) = B8Form r1 x - p2 * B8Form r1 r2 := by
    unfold reflRoot8; rw [B8Form_sub_right, B8Form_smul_right]
  have hB2_12 : B8Form r2 (reflRoot8 r1 (reflRoot8 r2 x)) =
      B8Form r2 x - p2 * B8Form r2 r2 - (p1 - s * p2) * B8Form r2 r1 := by
    change B8Form r2 (reflRoot8 r2 x - pair8 r1 (reflRoot8 r2 x) • r1) = _
    rw [B8Form_sub_right, B8Form_smul_right, hp1_2]
    unfold reflRoot8; rw [B8Form_sub_right, B8Form_smul_right]
  have htri_neg : ∀ z : ℤ, ((tri (-z) : ℤ) : ZMod 2) = ((tri z : ℤ) : ZMod 2) + (z : ZMod 2) := by
    intro z
    have h := tri_add_tri_neg_zmod z
    have hself := zmod2_add_self ((tri z : ℤ) : ZMod 2)
    push_cast at h; linear_combination h - hself
  have hb21 : ((B8Form r2 r1 : ℤ) : ZMod 2) = 1 + ((B8Form r1 r2 : ℤ) : ZMod 2) := by
    have hself := zmod2_add_self ((B8Form r1 r2 : ℤ) : ZMod 2)
    linear_combination hBsym - hself
  unfold nRoot8
  dsimp only
  rw [hvec, hp2_1, hp1_21, hp1_2, hp2_12, hB2_1, hB1_21, hB1_2, hB2_12]
  change (reflRoot8 r2 (reflRoot8 r1 (reflRoot8 r2 x)),
    e + ((tri p1 + p1 * B8Form r1 x + tri (p1 - 1) * B8Form r1 r1 : ℤ) : ZMod 2) + (p1 : ZMod 2) * c1 +
      ((tri (p2 - s * p1) + (p2 - s * p1) * (B8Form r2 x - p1 * B8Form r2 r1) +
        tri (p2 - s * p1 - 1) * B8Form r2 r2 : ℤ) : ZMod 2) + ((p2 - s * p1 : ℤ) : ZMod 2) * c2 +
      ((tri (-s * p2) + (-s * p2) * (B8Form r1 x - p1 * B8Form r1 r1 - (p2 - s * p1) * B8Form r1 r2) +
        tri (-s * p2 - 1) * B8Form r1 r1 : ℤ) : ZMod 2) + ((-s * p2 : ℤ) : ZMod 2) * c1) =
    (reflRoot8 r2 (reflRoot8 r1 (reflRoot8 r2 x)),
    e + ((tri p2 + p2 * B8Form r2 x + tri (p2 - 1) * B8Form r2 r2 : ℤ) : ZMod 2) + (p2 : ZMod 2) * c2 +
      ((tri (p1 - s * p2) + (p1 - s * p2) * (B8Form r1 x - p2 * B8Form r1 r2) +
        tri (p1 - s * p2 - 1) * B8Form r1 r1 : ℤ) : ZMod 2) + ((p1 - s * p2 : ℤ) : ZMod 2) * c1 +
      ((tri (-s * p1) + (-s * p1) * (B8Form r2 x - p2 * B8Form r2 r2 - (p1 - s * p2) * B8Form r2 r1) +
        tri (-s * p1 - 1) * B8Form r2 r2 : ℤ) : ZMod 2) + ((-s * p1 : ℤ) : ZMod 2) * c2)
  refine Prod.ext rfl ?_
  push_cast
  rw [tri_sub_one_zmod2 p1, tri_sub_one_zmod2 p2,
      tri_sub_one_zmod2 (p2 - s * p1), tri_sub_one_zmod2 (-s * p2),
      tri_sub_one_zmod2 (p1 - s * p2), tri_sub_one_zmod2 (-s * p1)]
  rw [tri_sub_zmod2 p2 (s * p1), tri_sub_zmod2 p1 (s * p2)]
  rw [hb21]
  rcases h12 with hs1 | hsm1
  · rw [hs1]
    simp only [one_mul, neg_mul, Int.cast_neg, Int.cast_one, Int.cast_sub, htri_neg]
    exact braid_zmod2_pos e (p1 : ZMod 2) (p2 : ZMod 2)
      ((tri p1 : ℤ) : ZMod 2) ((tri p2 : ℤ) : ZMod 2)
      (B8Form r1 r1 : ZMod 2) (B8Form r2 r2 : ZMod 2) (B8Form r1 r2 : ZMod 2)
      (B8Form r1 x : ZMod 2) (B8Form r2 x : ZMod 2) c1 c2
  · rw [hsm1]
    simp only [neg_neg, one_mul, neg_mul, mul_neg, Int.cast_neg, Int.cast_one, Int.cast_sub,
      htri_neg]
    exact braid_zmod2_neg e (p1 : ZMod 2) (p2 : ZMod 2)
      ((tri p1 : ℤ) : ZMod 2) ((tri p2 : ℤ) : ZMod 2)
      (B8Form r1 r1 : ZMod 2) (B8Form r2 r2 : ZMod 2) (B8Form r1 r2 : ZMod 2)
      (B8Form r1 x : ZMod 2) (B8Form r2 x : ZMod 2) c1 c2

/-- **All 8 half-day `weakpair` Tits lifts (`CRY-322`, Hostile Read K #2):**
every `nRoot8 (rWeak a b c) c0` commutes with `PF8`, acts as exact `+1` (fixes `(x, e)`) on all
`32` fixed matter roots, acts as `n_r^2 = -1` (flips `e ↦ e + 1`) on all `32` moved matter roots,
and satisfies the exact `D_4` orthogonal commutation (`d_H = 2`) and braid (`d_H ∈ {1, 3}`)
relations across all `64` pairs on ALL of `ℤ^8 × ZMod 2`! -/
theorem nRoot8_rWeak_matter64_and_D4 (a b c : Bool) (c0 : ZMod 2) :
    (∀ st, nRoot8 (rWeak a b c) c0 (PF8 st) = PF8 (nRoot8 (rWeak a b c) c0 st)) ∧
    (∀ x ∈ matter64, ∀ e : ZMod 2,
      (pair8 (rWeak a b c) x = 0 → nRoot8 (rWeak a b c) c0 (x, e) = (x, e)) ∧
      (pair8 (rWeak a b c) x ≠ 0 →
        nRoot8 (rWeak a b c) c0 (nRoot8 (rWeak a b c) c0 (x, e)) = (x, e + 1))) ∧
    (∀ a2 b2 c2 : Bool, ∀ c1 : ZMod 2, ∀ st,
      (hamming3 a b c a2 b2 c2 = 2 →
        nRoot8 (rWeak a b c) c0 (nRoot8 (rWeak a2 b2 c2) c1 st) =
        nRoot8 (rWeak a2 b2 c2) c1 (nRoot8 (rWeak a b c) c0 st)) ∧
      ((hamming3 a b c a2 b2 c2 = 1 ∨ hamming3 a b c a2 b2 c2 = 3) →
        nRoot8 (rWeak a b c) c0 (nRoot8 (rWeak a2 b2 c2) c1 (nRoot8 (rWeak a b c) c0 st)) =
        nRoot8 (rWeak a2 b2 c2) c1 (nRoot8 (rWeak a b c) c0 (nRoot8 (rWeak a2 b2 c2) c1 st)))) := by
  have hr2 : pair8 (rWeak a b c) (rWeak a b c) = 2 := by
    have h := rWeak_gram_hamming a b c a b c
    have hh : hamming3 a b c a b c = 0 := by cases a <;> cases b <;> cases c <;> decide
    omega
  have h5 : 2 ∣ (rWeak a b c) 5 := by
    cases a <;> cases b <;> cases c <;> exact ⟨1, by decide⟩
  refine ⟨nRoot8_comm_PF8 (rWeak a b c) h5 c0, ?_, ?_⟩
  · intro x hx e
    constructor
    · intro hp0
      unfold nRoot8 reflRoot8
      dsimp only
      rw [hp0]
      have ht0 : tri 0 = 0 := by decide
      have htm1 : tri (-1) = 0 := by decide
      simp [ht0, htm1]
    · intro hpne
      have hodd : (pair8 (rWeak a b c) x : ZMod 2) = 1 := by
        have hall : ∀ (a' b' c' : Bool), ∀ y ∈ matter64,
            pair8 (rWeak a' b' c') y = 0 ∨ pair8 (rWeak a' b' c') y = 1 ∨
            pair8 (rWeak a' b' c') y = -1 := by decide +kernel
        rcases hall a b c x hx with h0 | h1 | hm1
        · exact absurd h0 hpne
        · rw [h1]; decide
        · rw [hm1]; decide
      rw [nRoot8_sq (rWeak a b c) x hr2 c0 e, hodd]
  · intro a2 b2 c2 c1 st
    have hr2' : pair8 (rWeak a2 b2 c2) (rWeak a2 b2 c2) = 2 := by
      have h := rWeak_gram_hamming a2 b2 c2 a2 b2 c2
      have hh : hamming3 a2 b2 c2 a2 b2 c2 = 0 := by cases a2 <;> cases b2 <;> cases c2 <;> decide
      omega
    have hgram := rWeak_gram_hamming a b c a2 b2 c2
    constructor
    · intro hd2
      exact nRoot8_comm_orthog (rWeak a b c) (rWeak a2 b2 c2) hr2 hr2' (by omega) c0 c1 st
    · intro hd13
      have hpm : pair8 (rWeak a b c) (rWeak a2 b2 c2) = 1 ∨
          pair8 (rWeak a b c) (rWeak a2 b2 c2) = -1 := by omega
      exact nRoot8_braid_pm1 (rWeak a b c) (rWeak a2 b2 c2) hr2 hr2' hpm c0 c1 st

/-! ## §4 `E_9` shift-walk invariant (`CRY-327`) and `CRY-326` `F_2^8` Pauli kernels (Hostile Read L #2) -/

/-- Level-1 `E_9` Weyl shift step `T_r (x, f) = (x + r, f + pair8 x r + 1)`. -/
def shiftE9 (r : Fin 8 → ℤ) (st : (Fin 8 → ℤ) × ℤ) : (Fin 8 → ℤ) × ℤ :=
  (st.1 + r, st.2 + pair8 st.1 r + 1)

/-- **Exact `E_9` level-1 Weyl shift-walk quadratic invariant (`CRY-327`, Hostile Read L #2):**
for EVERY `x, r : Fin 8 → ℤ` with `pair8 r r = 2` and EVERY `f : ℤ`,
`2 * (f + pair8 x r + 1) - pair8 (x + r) (x + r) = 2 * f - pair8 x x` identically. -/
theorem E9_shift_walk_invariant (x r : Fin 8 → ℤ) (hr : pair8 r r = 2) (f : ℤ) :
    let st' := shiftE9 r (x, f)
    2 * st'.2 - pair8 st'.1 st'.1 = 2 * f - pair8 x x := by
  dsimp only [shiftE9]
  have h1 : pair8 (x + r) (x + r) = pair8 x x + 2 * pair8 x r + pair8 r r := by
    rw [pair8_add_right, pair8_symm (x + r) x, pair8_add_right, pair8_symm (x + r) r,
        pair8_add_right, pair8_symm r x]
    ring
  rw [h1, hr]
  ring

/-- Iterated `E_9` level-1 root walk along an arbitrary sequence of root steps. -/
def walkE9 : List (Fin 8 → ℤ) → (Fin 8 → ℤ) × ℤ → (Fin 8 → ℤ) × ℤ
  | [], st => st
  | r :: rest, st => walkE9 rest (shiftE9 r st)

/-- **Universal `E_9` shift-walk invariant along ANY root path (`CRY-327`):**
starting from `(0, 0)`, every state `(x, f)` reached by ANY list of `E_8` roots satisfies
`2 * f = pair8 x x` identically. -/
theorem E9_shift_walk_iter_invariant (steps : List (Fin 8 → ℤ))
    (hsteps : ∀ r ∈ steps, pair8 r r = 2) :
    let st := walkE9 steps (0, 0)
    2 * st.2 = pair8 st.1 st.1 := by
  have hgen : ∀ (l : List (Fin 8 → ℤ)), (∀ r ∈ l, pair8 r r = 2) →
      ∀ st : (Fin 8 → ℤ) × ℤ,
        2 * (walkE9 l st).2 - pair8 (walkE9 l st).1 (walkE9 l st).1 = 2 * st.2 - pair8 st.1 st.1 := by
    intro l
    induction l with
    | nil => intro _ st; rfl
    | cons r rest ih =>
        intro hl st
        have hr : pair8 r r = 2 := hl r (List.mem_cons_self ..)
        have hrest : ∀ s ∈ rest, pair8 s s = 2 := fun s hs => hl s (List.mem_cons_of_mem r hs)
        simp only [walkE9]
        rw [ih hrest (shiftE9 r st)]
        exact E9_shift_walk_invariant st.1 r hr st.2
  have h0 := hgen steps hsteps (0, 0)
  have hp0 : pair8 0 0 = 0 := by decide
  rw [hp0] at h0
  omega

/-- Extract bit `i` of a natural bitmask `m` (`0..255`). -/
def bitN (m i : ℕ) : Bool := (m >>> i) % 2 == 1

/-- Encode any `E_8` integer vector modulo `2` as an 8-bit `Nat` mask in `0..255`. -/
def vecToMask (v : Fin 8 → ℤ) : ℕ :=
  (List.finRange 8).foldl (fun acc i => if v i % 2 = 0 then acc else acc + (1 <<< i.val)) 0

/-- Exact `E_8` `F_2^8` symplectic pairing on 8-bit masks (`pair8 mod 2`, `shape, not a result`):
Bourbaki edges `(0,2), (2,3), (3,1), (3,4), (4,5), (5,6), (6,7)`. -/
def symp8Mask (u v : ℕ) : Bool :=
  let b := bitN
  xor (xor (xor (xor (xor (xor
    (xor (b u 0 && b v 2) (b u 2 && b v 0))
    (xor (b u 2 && b v 3) (b u 3 && b v 2)))
    (xor (b u 3 && b v 1) (b u 1 && b v 3)))
    (xor (b u 3 && b v 4) (b u 4 && b v 3)))
    (xor (b u 4 && b v 5) (b u 5 && b v 4)))
    (xor (b u 5 && b v 6) (b u 6 && b v 5)))
    (xor (b u 6 && b v 7) (b u 7 && b v 6))

/-- Fast exact span membership over `F_2^8` via `Nat.xor` on 8-bit masks. -/
def inSpanMask : List ℕ → ℕ → Bool
  | [], u => u == 0
  | g :: gs, u => inSpanMask gs u || inSpanMask gs (u ^^^ g)

/-- Exact 8-bit masks of the 8 `rWeak a b c` roots, basis vectors `a_1..a_8`, and `c_PF`. -/
def rWeakMask (a b c : Bool) : ℕ := vecToMask (rWeak a b c)

def gensKAllM : List ℕ :=
  [rWeakMask false false false, rWeakMask false false true,
   rWeakMask false true false, rWeakMask true false false, 1, 128]

def gensKNeutM : List ℕ :=
  [rWeakMask false true false, rWeakMask false true true,
   rWeakMask true false false, rWeakMask true false true, 1, 128]

def gensKChgM : List ℕ :=
  [rWeakMask false false false, rWeakMask false false true,
   rWeakMask true true false, rWeakMask true true true, 1, 128]

-- c_PF = a_2 + a_5 = bit 1 + bit 4 = 2 + 16 = 18; a_1 = 1, a_4 = 8, a_5 = 16, a_7 = 64, a_8 = 128
def gensKInterM : List ℕ := [1, 18, 64, 128]
def gensKAllPerpM : List ℕ := [1, 18]
def gensKNeutPerpM : List ℕ := [1, 18, 8]
def gensKChgPerpM : List ℕ := [1, 18, 24]

/-- Bridge: `symp8Mask` equals `pair8 (u : Fin 8 → ℤ) v % 2` on all `E_8` basis pairs. -/
theorem symp8Mask_eq_pair8_mod2 (i j : Fin 8) :
    symp8Mask (1 <<< i.val) (1 <<< j.val) = (e8Entry i j % 2 != 0) := by
  fin_cases i <;> fin_cases j <;> decide

/-- **Exact `F_2^8` Pauli kernel anatomy of `<J(o)>` (`CRY-326`, Hostile Read L #2; `shape, not a result`):**
directly from `rWeak a b c mod 2` (`rWeakMask`) and `symp8Mask` across all `256` cosets of `F_2^8`:
1. Exact cardinalities: `|K_all| = 64` (`6`-dim), `|K_neutral| = 32` (`5`-dim), `|K_charged| = 32`
   (`5`-dim), `|K_neutral ∩ K_charged| = 16` (`4`-dim).
2. Exact linear coordinate characterizations:
   - `K_all`: `bit 2 = false ∧ bit 5 = false` (`c_2 = c_5 = 0`)
   - `K_neutral`: `bit 2 = false ∧ bit 5 = false ∧ bit 1 = bit 4`
   - `K_charged`: `bit 2 = false ∧ bit 5 = false ∧ xor (xor (bit 1) (bit 3)) (bit 4) = false`
3. Exact symplectic orthogonal complements:
   - `K_all^\perp = span(a_1, c_PF)` (`4` elements)
   - `K_neutral^\perp = span(a_1, c_PF, a_4)` (`8` elements, containing `a_1 + a_4 = 9 = 8*Z_GUT mod 2`)
   - `K_charged^\perp = span(a_1, c_PF, a_4 + a_5)` (`8` elements)
4. Exact intersection: `K_neutral ∩ K_charged = span(a_1, c_PF, a_7, a_8)` (`16` elements, NOT `D_4`). -/
theorem F2_pauli_kernels_exact :
    ((List.range 256).filter (fun m => inSpanMask gensKAllM m)).length = 64 ∧
    ((List.range 256).filter (fun m => inSpanMask gensKNeutM m)).length = 32 ∧
    ((List.range 256).filter (fun m => inSpanMask gensKChgM m)).length = 32 ∧
    ((List.range 256).filter (fun m => inSpanMask gensKNeutM m && inSpanMask gensKChgM m)).length = 16 ∧
    (∀ m ∈ List.range 256,
      inSpanMask gensKAllM m = (!bitN m 2 && !bitN m 5) ∧
      inSpanMask gensKNeutM m = (!bitN m 2 && !bitN m 5 && (bitN m 1 == bitN m 4)) ∧
      inSpanMask gensKChgM m = (!bitN m 2 && !bitN m 5 && !(xor (xor (bitN m 1) (bitN m 3)) (bitN m 4))) ∧
      (inSpanMask gensKNeutM m && inSpanMask gensKChgM m) = inSpanMask gensKInterM m) ∧
    (∀ m ∈ List.range 256,
      gensKAllM.all (fun g => !symp8Mask g m) = inSpanMask gensKAllPerpM m ∧
      gensKNeutM.all (fun g => !symp8Mask g m) = inSpanMask gensKNeutPerpM m ∧
      gensKChgM.all (fun g => !symp8Mask g m) = inSpanMask gensKChgPerpM m) ∧
    (inSpanMask gensKNeutPerpM 9 = true ∧
      ∀ m ∈ List.range 256, symp8Mask m 9 = xor (bitN m 1) (bitN m 4)) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

/-! ## Axiom check on every headline theorem -/

#print axioms cartanCN_del_ge10_not_posdef
#print axioms adjCN_cut_disconnects
#print axioms adjCN_right_is_path
#print axioms cartanCN_left_eq_E8
#print axioms cartanCN_left_posdef_5_to_9
#print axioms tailStep_cons
#print axioms tail_flips_transitive
#print axioms nRoot8_sq
#print axioms nRoot8_comm_PF8
#print axioms nRoot8_comm_orthog
#print axioms nRoot8_braid_pm1
#print axioms nRoot8_rWeak_matter64_and_D4
#print axioms E9_shift_walk_invariant
#print axioms E9_shift_walk_iter_invariant
#print axioms F2_pauli_kernels_exact

end Physics.Billiard.LadderKernels
