import Mathlib
import Physics.Stack.Nine
import Physics.Billiard.Ten
import Physics.Particles.E10126AndE11E12GravityLine
import Physics.SpaceTime.ComplementOfE8
import Physics.SpaceTime.NullLinks

/-!
# The Complement of `E_8` in `E_{10}` Is `U` (`TheComplementAtTenIsU`)

**Records:** CRY-1859
**Shows:**
- Proves the main results (det_Umat, B10_upper, B10_mul_inv, B10_det, B10_congruence, E8lit_det, det_cartanE10, cartanE10_symm) on the module's objects.
**Does not show:**
- Does not treat `E_n` for `n ≠ 10` (for `n = 12`, saturation of `E_8^⊥` is in `ComplementSpannedByLinks`).
- Does not derive string-theory worldsheet constructions from `E_{10}` (pure lattice theorem only).
**Rests on:** none (mathematics only)
-/

namespace Physics.Billiard.TheComplementAtTenIsU

open Matrix Physics.E8.Storeys
open Physics.Stack.Nine (E8_det E8inv E8inv_mul)
open Physics.Billiard.Ten (E8lit E8lit_eq)
open Physics.Particles.E10126AndE11E12GravityLine (cartanE pairE pairE_symm nrmE eVec)
open Physics.SpaceTime.SpaceTimeNullLinks (nLink linkGramD linkGramD_eq_one_sub_J)
open Physics.SpaceTime.ComplementOfE8 (deltaN deltaPrimeN)
open Physics.SpaceTime.NullLinks (nLink_zero_eq_delta nLink_one_eq_deltaPrime)

/-- The hyperbolic plane Gram matrix `U = !![0, -1; -1, 0]` (`det = -1`, even, unimodular). -/
def Umat : Matrix (Fin 2) (Fin 2) ℤ := !![0, -1; -1, 0]

theorem det_Umat : Umat.det = -1 := by decide

/-- Block diagonal matrix `E8lit ⊕ Umat` on `Fin 10`. -/
def blockE8U : Matrix (Fin 10) (Fin 10) ℤ :=
  Matrix.of fun i j =>
    if hi : i.val < 8 then
      if hj : j.val < 8 then E8lit ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else
      if hj : j.val < 8 then 0 else Umat ⟨i.val - 8, by omega⟩ ⟨j.val - 8, by omega⟩

/-- Basis-change matrix `B10` with columns `(eVec 10 0..7, deltaN 10, deltaPrimeN 10)`. -/
def B10 : Matrix (Fin 10) (Fin 10) ℤ :=
  Matrix.of fun i j =>
    if j.val < 8 then
      if i.val = j.val then 1 else 0
    else if j.val = 8 then
      deltaN 10 i
    else
      deltaPrimeN 10 (by omega) i

/-- Exact upper-triangular integer inverse of `B10`. -/
def B10Inv : Matrix (Fin 10) (Fin 10) ℤ :=
  Matrix.of fun i j =>
    if j.val < 8 then
      if i.val = j.val then 1 else 0
    else if j.val = 8 then
      if hi : i.val < 8 then -(θ ⟨i.val, hi⟩) else if i.val = 8 then 1 else 0
    else
      if i.val = 8 then -1 else if i.val = 9 then 1 else 0

theorem B10_upper : B10.IsUpperTriangular := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | (exfalso; revert hij; decide) | decide

theorem B10_mul_inv : B10 * B10Inv = 1 ∧ B10Inv * B10 = 1 :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem B10_det : B10.det = 1 := by
  rw [Matrix.det_of_isUpperTriangular B10_upper]
  refine Finset.prod_eq_one fun i _ => ?_
  fin_cases i <;> decide

theorem B10_congruence : B10ᵀ * cartanE 10 * B10 = blockE8U := by
  decide +kernel

private def split10Equiv : Fin 8 ⊕ Fin 2 ≃ Fin 10 where
  toFun := Sum.elim (fun i => ⟨i.val, by omega⟩) (fun j => ⟨8 + j.val, by omega⟩)
  invFun i := if h : i.val < 8 then Sum.inl ⟨i.val, h⟩ else Sum.inr ⟨i.val - 8, by omega⟩
  left_inv x := by
    rcases x with i | j <;> simp
  right_inv i := by
    by_cases h : i.val < 8
    · simp [h]
    · simp [h]
      exact Fin.ext (by dsimp; omega)

lemma E8lit_det : E8lit.det = 1 := by
  rw [← E8lit_eq, E8_det]

theorem det_cartanE10 : (cartanE 10).det = -1 := by
  have hsub : blockE8U.submatrix split10Equiv split10Equiv =
      Matrix.fromBlocks E8lit (0 : Matrix (Fin 8) (Fin 2) ℤ) 0 Umat := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · simp [blockE8U, split10Equiv]
    · simp [blockE8U, split10Equiv]
    · simp [blockE8U, split10Equiv]
    · simp [blockE8U, split10Equiv]
  have hdet_block : blockE8U.det = -1 := by
    rw [← Matrix.det_submatrix_equiv_self split10Equiv blockE8U, hsub,
      Matrix.det_fromBlocks_zero₂₁, E8lit_det, det_Umat]
    norm_num
  have hcong := congrArg Matrix.det B10_congruence
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, B10_det, hdet_block] at hcong
  linarith

theorem cartanE10_symm : (cartanE 10)ᵀ = cartanE 10 := by
  decide +kernel

/-- Every vector in `E_{10}` has even squared norm (`pairE 10 v v`). -/
theorem even_cartanE10 (v : Fin 10 → ℤ) : Even (pairE 10 v v) := by
  have hdiag : ∀ i : Fin 10, cartanE 10 i i = 2 := by intro i; fin_cases i <;> decide
  have hsymm : ∀ i j : Fin 10, cartanE 10 i j = cartanE 10 j i := fun i j =>
    (congrFun (congrFun cartanE10_symm i) j).symm
  let f : Fin 10 → Fin 10 → ℤ := fun i j => v i * (cartanE 10 i j * v j)
  have hf_symm : ∀ i j : Fin 10, f j i = f i j := fun i j => by
    dsimp [f]; rw [hsymm i j]; ring
  have hsplit : ∀ i j : Fin 10,
      f i j = (if i = j then f i i else 0) +
        ((if i < j then f i j else 0) + (if j < i then f j i else 0)) := fun i j => by
    rcases lt_trichotomy i j with hij | rfl | hij
    · have h1 : i ≠ j := ne_of_lt hij
      have h2 : ¬ j < i := not_lt_of_gt hij
      simp [hij, h1, h2]
    · simp
    · have h1 : i ≠ j := ne_of_gt hij
      have h2 : ¬ i < j := not_lt_of_gt hij
      simp [hij, h1, h2, hf_symm]
  have hpair : pairE 10 v v = ∑ i : Fin 10, ∑ j : Fin 10, f i j := by
    simp only [pairE, Matrix.mulVec, dotProduct, Finset.mul_sum, f]
  have hdiag_sum : (∑ i : Fin 10, f i i) = 2 * ∑ i : Fin 10, v i * v i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp [f]; rw [hdiag i]; ring
  have hsum : pairE 10 v v =
      (∑ i : Fin 10, f i i) + 2 * (∑ i : Fin 10, ∑ j : Fin 10, if i < j then f i j else 0) := by
    rw [hpair]
    have hsp : (∑ i : Fin 10, ∑ j : Fin 10, f i j) =
        (∑ i : Fin 10, ∑ j : Fin 10, if i = j then f i i else 0) +
        ((∑ i : Fin 10, ∑ j : Fin 10, if i < j then f i j else 0) +
         (∑ i : Fin 10, ∑ j : Fin 10, if j < i then f j i else 0)) := by
      have h0 : (∑ i : Fin 10, ∑ j : Fin 10, f i j) =
          ∑ i : Fin 10, ∑ j : Fin 10, ((if i = j then f i i else 0) +
            ((if i < j then f i j else 0) + (if j < i then f j i else 0))) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hsplit i j
      rw [h0]
      simp only [Finset.sum_add_distrib]
    rw [hsp]
    have h1 : (∑ x : Fin 10, ∑ x_1 : Fin 10, if x = x_1 then f x x else 0) =
        ∑ x : Fin 10, f x x :=
      Finset.sum_congr rfl fun x _ => by simp
    have h2 : (∑ x : Fin 10, ∑ y : Fin 10, if y < x then f y x else 0) =
        ∑ y : Fin 10, ∑ x : Fin 10, if y < x then f y x else 0 := Finset.sum_comm
    rw [h1, h2, two_mul]
  rw [hsum, hdiag_sum]
  refine ⟨(∑ i : Fin 10, v i * v i) + (∑ i : Fin 10, ∑ j : Fin 10, if i < j then f i j else 0), ?_⟩
  ring

private lemma E8inv_mul_E8lit : E8inv * E8lit = 1 := by
  rw [← E8lit_eq]
  exact E8inv_mul

private lemma eVec10_eq_col_B10 (k : Fin 8) (i : Fin 10) :
    eVec 10 ⟨k.val, by omega⟩ i = B10 i ⟨k.val, by omega⟩ := by
  simp only [eVec, B10, Matrix.of_apply, k.isLt, ↓reduceIte]
  by_cases h : i = ⟨k.val, by omega⟩
  · subst h; simp
  · have hne : i.val ≠ k.val := fun hh => h (Fin.ext hh)
    simp [h, hne]

private lemma deltaN10_eq_col8 (i : Fin 10) : deltaN 10 i = B10 i 8 := by
  simp [B10]

private lemma deltaPrimeN10_eq_col9 (i : Fin 10) : deltaPrimeN 10 (by omega) i = B10 i 9 := by
  simp [B10]

private lemma sum10_split (f : Fin 10 → ℤ) :
    (∑ j : Fin 10, f j) = (∑ m : Fin 8, f ⟨m.val, by omega⟩) + f 8 + f 9 := by
  simp [Fin.sum_univ_succ]
  ring

/-- `nLink 1 0 = deltaN 10`, `nLink 1 1 = deltaPrimeN 10`, and `linkGramD 1 = Umat`. -/
theorem null_links_at_ten_match_U :
    (∀ i : Fin 10, nLink 1 0 i = deltaN 10 i) ∧
    (∀ i : Fin 10, nLink 1 1 i = deltaPrimeN 10 (by omega) i) ∧
    linkGramD 1 = Umat := by
  refine ⟨fun i => congrFun (nLink_zero_eq_delta 1) i,
    fun i => congrFun (nLink_one_eq_deltaPrime 1 (by omega)) i, ?_⟩
  rw [linkGramD_eq_one_sub_J]
  decide

private lemma b10_decomp (v : Fin 10 → ℤ) :
    let w := B10Inv *ᵥ v
    v = (∑ m : Fin 8, w ⟨m.val, by omega⟩ • eVec 10 ⟨m.val, by omega⟩) +
      (w 8 • deltaN 10 + w 9 • deltaPrimeN 10 (by omega)) := by
  intro w
  have hv : v = B10 *ᵥ w := by
    calc v = (1 : Matrix (Fin 10) (Fin 10) ℤ) *ᵥ v := (Matrix.one_mulVec v).symm
      _ = (B10 * B10Inv) *ᵥ v := by rw [B10_mul_inv.1]
      _ = B10 *ᵥ w := (Matrix.mulVec_mulVec v B10 B10Inv).symm
  ext i
  conv_lhs => rw [hv]
  simp only [Matrix.mulVec, dotProduct, sum10_split, Finset.sum_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  have h8 : ∑ m : Fin 8, B10 i ⟨m.val, by omega⟩ * w ⟨m.val, by omega⟩ =
      ∑ m : Fin 8, w ⟨m.val, by omega⟩ * eVec 10 ⟨m.val, by omega⟩ i := by
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [eVec10_eq_col_B10 m i, mul_comm]
  rw [h8, ← deltaN10_eq_col8 i, ← deltaPrimeN10_eq_col9 i]
  ring

/-- Direct-sum lattice equivalence `E_{10} = E_8 ⊕ U` over `ℤ`:
1. `B10` is a unimodular (`det = 1`) integer change of basis taking `cartanE 10` to `E8lit ⊕ Umat`.
2. `(cartanE 10).det = -1` and `∀ v, Even (pairE 10 v v)` (even unimodular Lorentzian lattice of rank `10`).
3. Every `v : Fin 10 → ℤ` decomposes uniquely as `x + (c₀ • deltaN 10 + c₁ • deltaPrimeN 10)`
   with `x ∈ span_ℤ(E_8)` and `pairE 10 v v = x₈ ⬝ᵥ (E8lit *ᵥ x₈) + c ⬝ᵥ (Umat *ᵥ c)`.
4. **Integer saturation (`E_8^⊥ = U`):** every `v : Fin 10 → ℤ` orthogonal to all `8` simple roots of `E_8`
   is uniquely an integer combination `c 0 • deltaN 10 + c 1 • deltaPrimeN 10`. -/
theorem complement_e8_in_e10_is_U :
    (B10.det = 1 ∧ B10 * B10Inv = 1 ∧ B10Inv * B10 = 1) ∧
    (B10ᵀ * cartanE 10 * B10 = blockE8U) ∧
    ((cartanE 10).det = -1 ∧ ∀ v : Fin 10 → ℤ, Even (pairE 10 v v)) ∧
    (∀ v : Fin 10 → ℤ,
      let w := B10Inv *ᵥ v
      let x8 : Fin 8 → ℤ := fun m => w ⟨m.val, by omega⟩
      let c : Fin 2 → ℤ := ![w 8, w 9]
      (v = (∑ m : Fin 8, x8 m • eVec 10 ⟨m.val, by omega⟩) +
        (c 0 • deltaN 10 + c 1 • deltaPrimeN 10 (by omega))) ∧
      pairE 10 v v = x8 ⬝ᵥ (E8lit *ᵥ x8) + c ⬝ᵥ (Umat *ᵥ c)) ∧
    (∀ v : Fin 10 → ℤ,
      (∀ k : Fin 8, pairE 10 v (eVec 10 ⟨k.val, by omega⟩) = 0) →
      ∃! c : Fin 2 → ℤ, v = c 0 • deltaN 10 + c 1 • deltaPrimeN 10 (by omega)) := by
  refine ⟨⟨B10_det, B10_mul_inv⟩, B10_congruence, ⟨det_cartanE10, even_cartanE10⟩, ?_, ?_⟩
  · intro v
    dsimp only
    set w := B10Inv *ᵥ v
    set x8 : Fin 8 → ℤ := fun m => w ⟨m.val, by omega⟩
    set c : Fin 2 → ℤ := ![w 8, w 9]
    have hv : v = B10 *ᵥ w := by
      calc v = (1 : Matrix (Fin 10) (Fin 10) ℤ) *ᵥ v := (Matrix.one_mulVec v).symm
        _ = (B10 * B10Inv) *ᵥ v := by rw [B10_mul_inv.1]
        _ = B10 *ᵥ w := (Matrix.mulVec_mulVec v B10 B10Inv).symm
    refine ⟨b10_decomp v, ?_⟩
    have hp : pairE 10 v v = w ⬝ᵥ (blockE8U *ᵥ w) := by
      conv_lhs => rw [hv]
      simp only [pairE]
      calc (B10 *ᵥ w) ⬝ᵥ (cartanE 10 *ᵥ (B10 *ᵥ w))
          = (w ᵥ* B10ᵀ) ⬝ᵥ (cartanE 10 *ᵥ (B10 *ᵥ w)) := by rw [Matrix.vecMul_transpose]
        _ = w ⬝ᵥ (B10ᵀ *ᵥ (cartanE 10 *ᵥ (B10 *ᵥ w))) := (Matrix.dotProduct_mulVec w B10ᵀ _).symm
        _ = w ⬝ᵥ ((B10ᵀ * cartanE 10 * B10) *ᵥ w) := by simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = w ⬝ᵥ (blockE8U *ᵥ w) := by rw [B10_congruence]
    have hrow8 : (∑ j : Fin 10, blockE8U 8 j * w j) = -w 9 := by
      rw [sum10_split]
      have hz : ∑ m : Fin 8, blockE8U 8 ⟨m.val, by omega⟩ * w ⟨m.val, by omega⟩ = 0 :=
        Finset.sum_eq_zero fun m _ => by simp [blockE8U, m.isLt]
      have h88 : blockE8U 8 8 = 0 := by decide
      have h89 : blockE8U 8 9 = -1 := by decide
      rw [hz, h88, h89]; ring
    have hrow9 : (∑ j : Fin 10, blockE8U 9 j * w j) = -w 8 := by
      rw [sum10_split]
      have hz : ∑ m : Fin 8, blockE8U 9 ⟨m.val, by omega⟩ * w ⟨m.val, by omega⟩ = 0 :=
        Finset.sum_eq_zero fun m _ => by simp [blockE8U, m.isLt]
      have h98 : blockE8U 9 8 = -1 := by decide
      have h99 : blockE8U 9 9 = 0 := by decide
      rw [hz, h98, h99]; ring
    have hrowm : ∀ m : Fin 8, (∑ j : Fin 10, blockE8U ⟨m.val, by omega⟩ j * w j) =
        ∑ n : Fin 8, E8lit m n * w ⟨n.val, by omega⟩ := fun m => by
      rw [sum10_split]
      have h1 : blockE8U ⟨m.val, by omega⟩ 8 = 0 := by simp [blockE8U, m.isLt]
      have h2 : blockE8U ⟨m.val, by omega⟩ 9 = 0 := by simp [blockE8U, m.isLt]
      rw [h1, h2, zero_mul, zero_mul, add_zero, add_zero]
      refine Finset.sum_congr rfl fun n _ => ?_
      simp [blockE8U, m.isLt, n.isLt]
    have hleft : w ⬝ᵥ (blockE8U *ᵥ w) =
        (∑ m : Fin 8, w ⟨m.val, by omega⟩ * (∑ n : Fin 8, E8lit m n * w ⟨n.val, by omega⟩)) -
        2 * w 8 * w 9 := by
      simp only [dotProduct, Matrix.mulVec]
      rw [sum10_split]
      have hs1 : ∑ m : Fin 8, w ⟨m.val, by omega⟩ * ∑ j : Fin 10, blockE8U ⟨m.val, by omega⟩ j * w j =
          ∑ m : Fin 8, w ⟨m.val, by omega⟩ * ∑ n : Fin 8, E8lit m n * w ⟨n.val, by omega⟩ :=
        Finset.sum_congr rfl fun m _ => by rw [hrowm m]
      rw [hs1, hrow8, hrow9]; ring
    have hright : x8 ⬝ᵥ (E8lit *ᵥ x8) + c ⬝ᵥ (Umat *ᵥ c) =
        (∑ m : Fin 8, w ⟨m.val, by omega⟩ * (∑ n : Fin 8, E8lit m n * w ⟨n.val, by omega⟩)) -
        2 * w 8 * w 9 := by
      have hu00 : Umat 0 0 = 0 := rfl
      have hu01 : Umat 0 1 = -1 := rfl
      have hu10 : Umat 1 0 = -1 := rfl
      have hu11 : Umat 1 1 = 0 := rfl
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, c, x8, hu00, hu01, hu10, hu11]
      ring
    rw [hp, hleft, ← hright]
  · intro v hv_orth
    let w := B10Inv *ᵥ v
    have hbw : blockE8U *ᵥ w = B10ᵀ *ᵥ (cartanE 10 *ᵥ v) := by
      calc blockE8U *ᵥ (B10Inv *ᵥ v)
          = (B10ᵀ * cartanE 10 * B10) *ᵥ (B10Inv *ᵥ v) := by rw [B10_congruence]
        _ = B10ᵀ *ᵥ (cartanE 10 *ᵥ ((B10 * B10Inv) *ᵥ v)) := by simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = B10ᵀ *ᵥ (cartanE 10 *ᵥ v) := by rw [B10_mul_inv.1, Matrix.one_mulVec]
    have hw8_zero : E8lit *ᵥ (fun m : Fin 8 => w ⟨m.val, by omega⟩) = 0 := by
      ext k
      have hk1 : (blockE8U *ᵥ w) ⟨k.val, by omega⟩ =
          (E8lit *ᵥ (fun m : Fin 8 => w ⟨m.val, by omega⟩)) k := by
        simp only [Matrix.mulVec, dotProduct, sum10_split]
        have h1 : blockE8U ⟨k.val, by omega⟩ 8 = 0 := by simp [blockE8U, k.isLt]
        have h2 : blockE8U ⟨k.val, by omega⟩ 9 = 0 := by simp [blockE8U, k.isLt]
        rw [h1, h2, zero_mul, zero_mul, add_zero, add_zero]
        refine Finset.sum_congr rfl fun n _ => ?_
        simp [blockE8U, k.isLt, n.isLt]
      have hk2 : (B10ᵀ *ᵥ (cartanE 10 *ᵥ v)) ⟨k.val, by omega⟩ =
          pairE 10 v (eVec 10 ⟨k.val, by omega⟩) := by
        rw [pairE_symm]
        simp only [pairE, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [eVec10_eq_col_B10 k i]
      rw [← hk1, hbw, hk2, hv_orth k]; rfl
    have hw_tail : ∀ m : Fin 8, w ⟨m.val, by omega⟩ = 0 := by
      have hmul : (fun m : Fin 8 => w ⟨m.val, by omega⟩) = 0 := by
        calc (fun m : Fin 8 => w ⟨m.val, by omega⟩)
            = (E8inv * E8lit) *ᵥ (fun m : Fin 8 => w ⟨m.val, by omega⟩) := by
              rw [E8inv_mul_E8lit, Matrix.one_mulVec]
          _ = E8inv *ᵥ (E8lit *ᵥ (fun m : Fin 8 => w ⟨m.val, by omega⟩)) :=
              (Matrix.mulVec_mulVec _ E8inv E8lit).symm
          _ = E8inv *ᵥ 0 := by rw [hw8_zero]
          _ = 0 := Matrix.mulVec_zero _
      exact fun m => congrFun hmul m
    have hv_span : v = w 8 • deltaN 10 + w 9 • deltaPrimeN 10 (by omega) := by
      have hv_eq := b10_decomp v
      dsimp only at hv_eq
      change v = (∑ m : Fin 8, w ⟨m.val, by omega⟩ • eVec 10 ⟨m.val, by omega⟩) +
        (w 8 • deltaN 10 + w 9 • deltaPrimeN 10 (by omega)) at hv_eq
      simp only [hw_tail, zero_smul, Finset.sum_const_zero, zero_add] at hv_eq
      exact hv_eq
    refine ⟨![w 8, w 9], hv_span, ?_⟩
    intro c hc
    have h8 : deltaN 10 8 = 1 := by decide
    have h9 : deltaN 10 9 = 0 := by decide
    have hp8 : deltaPrimeN 10 (by omega) 8 = 1 := by decide
    have hp9 : deltaPrimeN 10 (by omega) 9 = 1 := by decide
    have hc8 := congrFun (hc.symm.trans hv_span) 8
    have hc9 := congrFun (hc.symm.trans hv_span) 9
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h8, h9, hp8, hp9, mul_one, mul_zero]
      at hc8 hc9
    ext i
    fin_cases i
    · dsimp; omega
    · dsimp; omega

end Physics.Billiard.TheComplementAtTenIsU

open Physics.Billiard.TheComplementAtTenIsU in
/-- Concrete witness showing `2 • δ + 3 • δ'` is orthogonal to all 8 simple roots of `E_8`,
    has norm² `-12 = ![2, 3] ⬝ᵥ U ![2, 3]`, and is uniquely represented on `U`. -/
theorem Physics.Billiard.TheComplementAtTenIsU.witness_complement_at_ten :
    let v : Fin 10 → ℤ :=
      2 • Physics.SpaceTime.ComplementOfE8.deltaN 10 +
      3 • Physics.SpaceTime.ComplementOfE8.deltaPrimeN 10 (by omega)
    (∀ k : Fin 8, Physics.Particles.E10126AndE11E12GravityLine.pairE 10 v
      (Physics.Particles.E10126AndE11E12GravityLine.eVec 10 ⟨k.val, by omega⟩) = 0) ∧
    Physics.Particles.E10126AndE11E12GravityLine.pairE 10 v v = -12 ∧
    (∃! c : Fin 2 → ℤ, v = c 0 • Physics.SpaceTime.ComplementOfE8.deltaN 10 +
      c 1 • Physics.SpaceTime.ComplementOfE8.deltaPrimeN 10 (by omega)) := by
  dsimp only
  have hv_orth : ∀ k : Fin 8, Physics.Particles.E10126AndE11E12GravityLine.pairE 10
      (2 • Physics.SpaceTime.ComplementOfE8.deltaN 10 +
        3 • Physics.SpaceTime.ComplementOfE8.deltaPrimeN 10 (by omega))
      (Physics.Particles.E10126AndE11E12GravityLine.eVec 10 ⟨k.val, by omega⟩) = 0 := by
    intro k
    fin_cases k <;> decide
  have hv_nrm : Physics.Particles.E10126AndE11E12GravityLine.pairE 10
      (2 • Physics.SpaceTime.ComplementOfE8.deltaN 10 +
        3 • Physics.SpaceTime.ComplementOfE8.deltaPrimeN 10 (by omega))
      (2 • Physics.SpaceTime.ComplementOfE8.deltaN 10 +
        3 • Physics.SpaceTime.ComplementOfE8.deltaPrimeN 10 (by omega)) = -12 := by
    decide
  exact ⟨hv_orth, hv_nrm, (Physics.Billiard.TheComplementAtTenIsU.complement_e8_in_e10_is_U.2.2.2.2 _ hv_orth)⟩

#print axioms Physics.Billiard.TheComplementAtTenIsU.det_Umat
#print axioms Physics.Billiard.TheComplementAtTenIsU.B10_mul_inv
#print axioms Physics.Billiard.TheComplementAtTenIsU.B10_det
#print axioms Physics.Billiard.TheComplementAtTenIsU.B10_congruence
#print axioms Physics.Billiard.TheComplementAtTenIsU.det_cartanE10
#print axioms Physics.Billiard.TheComplementAtTenIsU.even_cartanE10
#print axioms Physics.Billiard.TheComplementAtTenIsU.null_links_at_ten_match_U
#print axioms Physics.Billiard.TheComplementAtTenIsU.complement_e8_in_e10_is_U
#print axioms Physics.Billiard.TheComplementAtTenIsU.witness_complement_at_ten

