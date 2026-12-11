import Mathlib
import Physics.Stack.PlaceIsARoot
import Physics.Billiard.LevelOneLockout
import Physics.Stack.HalfSteps
import Physics.SpaceTime.TitsShift
import Physics.Billiard.Spinor32AndEuler
import Physics.SpaceTime.E12ParityAndS1WaveBridge
import Physics.SpaceTime.Core
import Physics.Gravity.E10KasnerBilliard
import Physics.Particles.StrongCP
import Physics.Particles.Z5Z6OrbifoldAndNelsonBarrCP

/-!
# Atlas E8-to-E12 Forms, Spectra, and Theta-QCD / Nelson-Barr No-Go

**Records:** CRY-265, CRY-266, CRY-267, CRY-268, CRY-270, CRY-271, CRY-272, CRY-275, CRY-276, CRY-277, CRY-521
**Shows:**
- Proves the main results (applyMat8_eq_mulVec, mulMat8_eq_mul, reflMat8_mulVec, vecEq8Loc_eq, memE8Fast_spec, a4Simple_preserves_e8Roots_chk, a4Simple_preserves_e8Roots, evalWordMatA4_preserves_e8Roots) on the module's objects.
**Does not show:**
- `CRY-263, 264, 269, 274` are explicitly deferred; `CRY-268` height-`5` `191,282`-word BFS, `CRY-270` `1,920`-nine census and `L >= 4` nets, `CRY-276` `169,701`-vector scan, and `CRY-355` continuum instanton / strong-CP selection (`CRY-355` stays OPEN) are NOT formalized.
**Rests on:** none (mathematics only)
-/

namespace Physics.Billiard.AtlasE8ToE12FormsAndThetaQCDNoGo

open Matrix Polynomial
open Physics.E8.Storeys
open Physics.Tick Physics.Stack Physics.SpaceTime Physics.Particles Physics.Billiard Physics.E8
open Physics.Gravity Physics.Particles Physics.SpaceTime

/-! ## Shared Arithmetic, Matrix, and Polynomial Helpers -/

/-- Fast explicit `8 x 8` integer matrix-vector product. -/
def applyMat8 (M : Matrix (Fin 8) (Fin 8) ℤ) (v : Fin 8 → ℤ) : Fin 8 → ℤ := fun i =>
  M i 0 * v 0 + M i 1 * v 1 + M i 2 * v 2 + M i 3 * v 3 +
  M i 4 * v 4 + M i 5 * v 5 + M i 6 * v 6 + M i 7 * v 7

/-- Fast explicit `8 x 8` integer matrix multiplication. -/
def mulMat8 (A B : Matrix (Fin 8) (Fin 8) ℤ) : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of fun i j =>
    A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j + A i 3 * B 3 j +
    A i 4 * B 4 j + A i 5 * B 5 j + A i 6 * B 6 j + A i 7 * B 7 j

private lemma applyMat8_eq_mulVec (M : Matrix (Fin 8) (Fin 8) ℤ) (v : Fin 8 → ℤ) :
    applyMat8 M v = M *ᵥ v := by
  ext i
  simp [applyMat8, Matrix.mulVec, dotProduct, Fin.sum_univ_eight]

private lemma mulMat8_eq_mul (A B : Matrix (Fin 8) (Fin 8) ℤ) :
    mulMat8 A B = A * B := by
  ext i j
  simp [mulMat8, Matrix.mul_apply, Fin.sum_univ_eight]

/-- `A_4` simple roots spanning `Phi_cent(G_{SM}) = SU(5)'` inside `E_8`. -/
def a4Simple : Fin 4 → Fin 8 → ℤ
  | 0 => ![2, 3, 4, 6, 5, 3, 2, 1]
  | 1 => ![0, 0, 0, 0, 0, 1, 0, 0]
  | 2 => ![0, 0, 0, 0, 0, 0, 1, 0]
  | 3 => ![0, 0, 0, 0, 0, 0, 0, 1]

/-- Exact `8 x 8` integer matrix of `E_8` root reflection `v -> v - <r, v> r`. -/
def reflMat8 (r : Fin 8 → ℤ) : Matrix (Fin 8) (Fin 8) ℤ :=
  let rC := applyMat8 Ten.E8lit r
  Matrix.of fun i j => (if i = j then 1 else 0) - r i * rC j

/-- Matrix of a word `w : List (Fin 4)` in `W(A_4) = W(SU(5)')`. -/
def evalWordMatA4 (w : List (Fin 4)) : Matrix (Fin 8) (Fin 8) ℤ :=
  w.foldr (fun k M => mulMat8 (reflMat8 (a4Simple k)) M) 1

/-- Canonical `120 = 2 * 3 * 4 * 5` reduced Coxeter words of `W(A_4) ~= S_5`. -/
def wA4_words120 : List (List (Fin 4)) :=
  ([[], [0]] : List (List (Fin 4))).flatMap fun w0 =>
    ([[], [1], [1, 0]] : List (List (Fin 4))).flatMap fun w1 =>
      ([[], [2], [2, 1], [2, 1, 0]] : List (List (Fin 4))).flatMap fun w2 =>
        ([[], [3], [3, 2], [3, 2, 1], [3, 2, 1, 0]] : List (List (Fin 4))).map fun w3 =>
          w0 ++ w1 ++ w2 ++ w3

/-- Explicit `120`-element list of `8 x 8` integer matrices of `W(A_4) = W(SU(5)')`. -/
def wA4_120 : List (Matrix (Fin 8) (Fin 8) ℤ) :=
  wA4_words120.map evalWordMatA4

/-- `Z_7` orbifold Kac grade `wZ7Grade(r) = (r_3 + r_4 + 6 r_6 + 3 r_7) mod 7` on `E_8`. -/
def wZ7Grade (r : Fin 8 → ℤ) : ℤ := (r 3 + r 4 + 6 * r 6 + 3 * r 7) % 7

private lemma reflMat8_mulVec (r v : Fin 8 → ℤ) :
    reflMat8 r *ᵥ v = HalfDayWeakpair.reflRoot8 r v := by
  ext i
  simp only [reflMat8, HalfDayWeakpair.reflRoot8, applyMat8_eq_mulVec, Matrix.mulVec, dotProduct,
    Matrix.of_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, WebMotion.pair8, sub_mul, ite_mul,
    one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  congr 1
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  have hij : Ten.E8lit j k = Ten.E8lit k j := by
    have hsym : Ten.E8litᵀ = Ten.E8lit := by decide
    have := congrFun (congrFun hsym k) j
    simpa [Matrix.transpose_apply] using this
  rw [hij]
  ring

private def vecEq8Loc (u v : Fin 8 → ℤ) : Bool :=
  (u 0 == v 0) && (u 1 == v 1) && (u 2 == v 2) && (u 3 == v 3) &&
  (u 4 == v 4) && (u 5 == v 5) && (u 6 == v 6) && (u 7 == v 7)

private lemma vecEq8Loc_eq {u v : Fin 8 → ℤ} (h : vecEq8Loc u v = true) : u = v := by
  ext i
  simp only [vecEq8Loc, Bool.and_eq_true, beq_iff_eq] at h
  fin_cases i <;> tauto

private def rootKeyA4 (v : Fin 8 → ℤ) : ℤ :=
  (((((((v 0 + 16) * 32 + (v 1 + 16)) * 32 + (v 2 + 16)) * 32 + (v 3 + 16)) * 32 +
    (v 4 + 16)) * 32 + (v 5 + 16)) * 32 + (v 6 + 16)) * 32 + (v 7 + 16)

private def e8RootsWithKey : List (ℤ × (Fin 8 → ℤ)) :=
  Physics.Particles.StandardModelBase.e8Roots.map fun r => (rootKeyA4 r, r)

private def memE8Fast (v : Fin 8 → ℤ) : Bool :=
  match e8RootsWithKey.find? (fun p => p.1 == rootKeyA4 v) with
  | some p => vecEq8Loc v p.2
  | none => false

private lemma memE8Fast_spec {v : Fin 8 → ℤ} (h : memE8Fast v = true) :
    v ∈ Physics.Particles.StandardModelBase.e8Roots := by
  unfold memE8Fast at h
  cases hf : e8RootsWithKey.find? (fun p => p.1 == rootKeyA4 v) with
  | none => simp [hf] at h
  | some p =>
    simp only [hf] at h
    have heq : v = p.2 := vecEq8Loc_eq h
    have hp := List.mem_of_find?_eq_some hf
    rcases List.mem_map.mp hp with ⟨r, hr, rfl⟩
    rwa [heq]

private lemma a4Simple_preserves_e8Roots_chk :
    (List.finRange 4).all (fun k =>
      Physics.Particles.StandardModelBase.e8Roots.all fun r =>
        memE8Fast (applyMat8 (reflMat8 (a4Simple k)) r)) = true := by
  decide +kernel

private lemma a4Simple_preserves_e8Roots (k : Fin 4) {r : Fin 8 → ℤ}
    (hr : r ∈ Physics.Particles.StandardModelBase.e8Roots) :
    reflMat8 (a4Simple k) *ᵥ r ∈ Physics.Particles.StandardModelBase.e8Roots := by
  have hk := List.all_eq_true.mp a4Simple_preserves_e8Roots_chk k (List.mem_finRange k)
  have hmem := memE8Fast_spec (List.all_eq_true.mp hk r hr)
  rwa [applyMat8_eq_mulVec] at hmem

private lemma evalWordMatA4_preserves_e8Roots (w : List (Fin 4)) {r : Fin 8 → ℤ}
    (hr : r ∈ Physics.Particles.StandardModelBase.e8Roots) :
    evalWordMatA4 w *ᵥ r ∈ Physics.Particles.StandardModelBase.e8Roots := by
  induction w with
  | nil => simpa [evalWordMatA4] using hr
  | cons k tl ih =>
    change mulMat8 (reflMat8 (a4Simple k)) (evalWordMatA4 tl) *ᵥ r ∈ Physics.Particles.StandardModelBase.e8Roots
    rw [mulMat8_eq_mul, ← Matrix.mulVec_mulVec]
    exact a4Simple_preserves_e8Roots k ih

private lemma wA4_120_isom_e8Roots {M : Matrix (Fin 8) (Fin 8) ℤ} (hM : M ∈ wA4_120)
    {r : Fin 8 → ℤ} (hr : r ∈ Physics.Particles.StandardModelBase.e8Roots) :
    M *ᵥ r ∈ Physics.Particles.StandardModelBase.e8Roots := by
  obtain ⟨w, _, rfl⟩ := List.mem_map.mp hM
  exact evalWordMatA4_preserves_e8Roots w hr

private def rhoA4Loc : Fin 8 → ℤ := ![4, 6, 8, 12, 10, 9, 7, 4]

private def vecKeyA4Loc (v : Fin 8 → ℤ) : List ℤ :=
  [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7]

private lemma wA4_120_nodup_chk :
    (wA4_120.map fun M => vecKeyA4Loc (applyMat8 M rhoA4Loc)).Nodup := by
  decide +kernel

private lemma wA4_120_len : wA4_120.length = 120 := rfl

private lemma wA4_120_nodup : wA4_120.Nodup :=
  List.Nodup.of_map (fun M => vecKeyA4Loc (applyMat8 M rhoA4Loc)) wA4_120_nodup_chk

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

private lemma q8_eq_two_mul_hh (x : Fin 8 → ℤ) :
    Ten.q8 x = 2 * PlaceIsARoot.hh x := by
  rw [← PlaceIsARoot.pair_self, PlaceIsARoot.pair_eq_lit]
  rfl

private lemma pair8_eq_placePair (x y : Fin 8 → ℤ) :
    WebMotion.pair8 x y = Roof.pair x y := by
  rw [PlaceIsARoot.pair_eq_lit]
  rfl

private lemma ofWeb_eq_mk (x : Fin 8 → ℤ) (L f : ℤ) :
    WebMotion.ofWeb x L f = PlaceIsARoot.mk x L f := by
  ext i
  fin_cases i <;> simp [WebMotion.ofWeb, PlaceIsARoot.mk] <;> ring

private lemma q8_zero_loc : Ten.q8 0 = 0 := by
  simp [Ten.q8]

private lemma pair8_zero_left_loc (y : Fin 8 → ℤ) : WebMotion.pair8 0 y = 0 := by
  simp [WebMotion.pair8]

private lemma pair8_zero_right_loc (x : Fin 8 → ℤ) : WebMotion.pair8 x 0 = 0 := by
  simp [WebMotion.pair8]

private lemma q8_neg_loc (x : Fin 8 → ℤ) : Ten.q8 (-x) = Ten.q8 x := by
  simp [Ten.q8, Matrix.mulVec_neg]

private lemma xpart_neg_loc (v : Fin 10 → ℤ) : Ten.xpart (-v) = -Ten.xpart v := by
  ext i
  fin_cases i <;> simp [Ten.xpart] <;> ring

private lemma level_neg_loc (v : Fin 10 → ℤ) : Ten.level (-v) = -Ten.level v := rfl

private lemma frame_neg_loc (v : Fin 10 → ℤ) : Ten.frame (-v) = -Ten.frame v := by
  simp [Ten.frame]
  ring

private lemma pair8_add_left_loc (x y z : Fin 8 → ℤ) :
    WebMotion.pair8 (x + y) z = WebMotion.pair8 x z + WebMotion.pair8 y z := by
  simp only [WebMotion.pair8, dotProduct, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private lemma pair8_smul_left_loc (c : ℤ) (x y : Fin 8 → ℤ) :
    WebMotion.pair8 (c • x) y = c * WebMotion.pair8 x y := by
  simp only [WebMotion.pair8, dotProduct, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

private lemma pair8_neg_right_loc (x y : Fin 8 → ℤ) :
    WebMotion.pair8 x (-y) = -WebMotion.pair8 x y := by
  rw [WebMotion.pair8_symm, ← neg_one_smul ℤ y, pair8_smul_left_loc, WebMotion.pair8_symm]
  ring

private lemma pair8_sub_left_loc (x y z : Fin 8 → ℤ) :
    WebMotion.pair8 (x - y) z = WebMotion.pair8 x z - WebMotion.pair8 y z := by
  rw [sub_eq_add_neg, pair8_add_left_loc, ← neg_one_smul ℤ y, pair8_smul_left_loc]
  ring

private lemma xpart_sub_smul_loc (p c : Fin 10 → ℤ) (k : ℤ) :
    Ten.xpart (p - k • c) = Ten.xpart p - k • Ten.xpart c := by
  ext i
  fin_cases i <;> simp [Ten.xpart] <;> ring

private lemma level_sub_smul_loc (p c : Fin 10 → ℤ) (k : ℤ) :
    Ten.level (p - k • c) = Ten.level p - k * Ten.level c := by
  simp [Ten.level]

private lemma frame_sub_smul_loc (p c : Fin 10 → ℤ) (k : ℤ) :
    Ten.frame (p - k • c) = Ten.frame p - k * Ten.frame c := by
  simp [Ten.frame]
  ring

private lemma ten_q8_nonneg (x : Fin 8 → ℤ) : 0 ≤ Ten.q8 x := Ten.q8_nonneg x

private lemma ten_form_symm (u v : Fin 10 → ℤ) : Ten.form u v = Ten.form v u := by
  rw [WebMotion.form_bilin, WebMotion.form_bilin, WebMotion.pair8_symm]
  ring

private lemma pair8_linear_combo_self (a b : ℤ) (x y : Fin 8 → ℤ) :
    Ten.q8 (a • x + b • y) = a ^ 2 * Ten.q8 x + 2 * a * b * WebMotion.pair8 x y + b ^ 2 * Ten.q8 y := by
  change WebMotion.pair8 (a • x + b • y) (a • x + b • y) =
    a ^ 2 * WebMotion.pair8 x x + 2 * a * b * WebMotion.pair8 x y + b ^ 2 * WebMotion.pair8 y y
  rw [pair8_add_left_loc, pair8_smul_left_loc, pair8_smul_left_loc,
    WebMotion.pair8_symm x (a • x + b • y), WebMotion.pair8_symm y (a • x + b • y),
    pair8_add_left_loc, pair8_add_left_loc,
    pair8_smul_left_loc, pair8_smul_left_loc, pair8_smul_left_loc, pair8_smul_left_loc,
    WebMotion.pair8_symm y x]
  ring

private lemma pair8_sub_eq (x y : Fin 8 → ℤ) :
    Ten.q8 (x - y) = Ten.q8 x - 2 * WebMotion.pair8 x y + Ten.q8 y := by
  have h := pair8_linear_combo_self 1 (-1) x y
  have hxy : (1 : ℤ) • x + (-1 : ℤ) • y = x - y := by
    ext i; simp [sub_eq_add_neg]
  rw [hxy] at h
  linarith

private lemma pair8_add_eq (x y : Fin 8 → ℤ) :
    Ten.q8 (x + y) = Ten.q8 x + 2 * WebMotion.pair8 x y + Ten.q8 y := by
  have h := pair8_linear_combo_self 1 1 x y
  have hxy : (1 : ℤ) • x + (1 : ℤ) • y = x + y := by
    ext i; simp
  rw [hxy] at h
  linarith

private lemma mem_e8Roots_iff_q8_eq_two (y : Fin 8 → ℤ) :
    y ∈ Physics.Particles.StandardModelBase.e8Roots ↔ Ten.q8 y = 2 := by
  rw [Physics.Particles.StandardModelBase.mem_e8Roots_iff_isRoot]
  constructor
  · intro hy
    rw [q8_eq_two_mul_hh, PlaceIsARoot.hh_root hy, mul_one]
  · intro hq
    apply Nine.norm_two_root
    rw [PlaceIsARoot.pair_eq_lit]
    exact hq

private lemma det_of_tri_mul {n : ℕ} (P A Q : Matrix (Fin n) (Fin n) ℤ)
    (hP_lo : ∀ i j : Fin n, i < j → P i j = 0)
    (hQ_up : ∀ i j : Fin n, j < i → Q i j = 0)
    (hPA : P * A = Q)
    (hP_det_pos : 0 < ∏ i : Fin n, P i i) :
    A.det = (∏ i : Fin n, Q i i) / (∏ i : Fin n, P i i) ∧
      (∏ i : Fin n, P i i) * A.det = ∏ i : Fin n, Q i i := by
  have hPd : P.det = ∏ i : Fin n, P i i :=
    Matrix.det_of_isLowerTriangular P (fun _ _ h => hP_lo _ _ h)
  have hQd : Q.det = ∏ i : Fin n, Q i i :=
    Matrix.det_of_isUpperTriangular (fun _ _ h => hQ_up _ _ h)
  have hmul : P.det * A.det = Q.det := by rw [← Matrix.det_mul, hPA]
  rw [hPd, hQd] at hmul
  refine ⟨?_, hmul⟩
  have hne : (∏ i : Fin n, P i i) ≠ 0 := ne_of_gt hP_det_pos
  have := congrArg (· / (∏ i : Fin n, P i i)) hmul
  simpa [Int.mul_ediv_cancel_left _ hne] using this

private lemma charpoly_of_cyclic_unimodular {n : ℕ} (_hn : 0 < n)
    (A P Q : Matrix (Fin n) (Fin n) ℤ) (v0 : Fin n → ℤ) (p : Polynomial ℤ)
    (hp_monic : p.Monic) (hp_deg : p.natDegree = n)
    (hQP : Q * P = 1)
    (hcols : ∀ j : Fin n, (A ^ j.val) *ᵥ v0 = fun i => P i j)
    (hCH : Polynomial.aeval (A.map (Int.castRingHom ℚ)) (p.map (Int.castRingHom ℚ)) = 0) :
    A.charpoly = p := by
  let f : ℤ →+* ℚ := Int.castRingHom ℚ
  let AQ : Matrix (Fin n) (Fin n) ℚ := A.map f
  let pQ : Polynomial ℚ := p.map f
  have hmap_mul : ∀ X Y : Matrix (Fin n) (Fin n) ℤ, (X * Y).map f = X.map f * Y.map f := by
    intro X Y; ext i j; simp [Matrix.mul_apply, map_sum, map_mul]
  have hmap_one : (1 : Matrix (Fin n) (Fin n) ℤ).map f = 1 := by
    ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  have hmap_mv : ∀ (X : Matrix (Fin n) (Fin n) ℤ) (v : Fin n → ℤ),
      (fun i => f ((X *ᵥ v) i)) = X.map f *ᵥ (fun j => f (v j)) := by
    intro X v; ext i; simp [Matrix.mulVec, dotProduct, map_sum, map_mul]
  have hpow : ∀ k : ℕ, AQ ^ k = (A ^ k).map f := fun k => by
    induction k with
    | zero => simp [AQ, hmap_one]
    | succ k ih => rw [pow_succ, pow_succ, ih, ← hmap_mul]
  have hpQ_monic : pQ.Monic := hp_monic.map f
  have hpQ_deg : pQ.degree = (n : ℕ) := by
    rw [Polynomial.degree_eq_natDegree hpQ_monic.ne_zero, hp_monic.natDegree_map f, hp_deg]
  have hmin_gt : ∀ q : Polynomial ℚ, q.degree < pQ.degree → q = 0 ∨ Polynomial.aeval AQ q ≠ 0 := by
    intro q hdeg
    by_cases hq0 : q = 0
    · exact Or.inl hq0
    · right
      intro haev
      have hndeg : q.natDegree < n := by
        rw [hpQ_deg] at hdeg
        exact (Polynomial.natDegree_lt_iff_degree_lt hq0).mpr hdeg
      have hsum : q = ∑ j ∈ Finset.range n, Polynomial.C (q.coeff j) * Polynomial.X ^ j :=
        Polynomial.as_sum_range_C_mul_X_pow' q hndeg
      have hsum_fin : q = ∑ j : Fin n, Polynomial.C (q.coeff j.val) * Polynomial.X ^ j.val := by
        rw [Fin.sum_univ_eq_sum_range (fun j => Polynomial.C (q.coeff j) * Polynomial.X ^ j) n]
        exact hsum
      let v0Q : Fin n → ℚ := fun i => f (v0 i)
      have hmv : (Polynomial.aeval AQ q) *ᵥ v0Q = 0 := by rw [haev, Matrix.zero_mulVec]
      rw [hsum_fin, map_sum] at hmv
      simp only [map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow, Algebra.algebraMap_eq_smul_one,
        smul_mul_assoc, one_mul, Matrix.sum_mulVec, Matrix.smul_mulVec] at hmv
      have hk_Q : ∀ j : Fin n, (AQ ^ j.val) *ᵥ v0Q = fun i => (P.map f) i j := fun j => by
        rw [hpow j.val]
        change (A ^ j.val).map f *ᵥ (fun k => f (v0 k)) = _
        rw [← hmap_mv]
        ext i
        simp [hcols j]
      simp_rw [hk_Q] at hmv
      have hP_mv : (P.map f) *ᵥ (fun j : Fin n => q.coeff j.val) = 0 := by
        ext i
        simpa [Matrix.mulVec, dotProduct, mul_comm, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
          congrFun hmv i
      have hc0 : (fun j : Fin n => q.coeff j.val) = 0 := by
        calc (fun j : Fin n => q.coeff j.val)
            = (1 : Matrix (Fin n) (Fin n) ℚ) *ᵥ (fun j : Fin n => q.coeff j.val) := by
                rw [Matrix.one_mulVec]
          _ = ((Q.map f) * (P.map f)) *ᵥ (fun j : Fin n => q.coeff j.val) := by
                rw [← hmap_mul, hQP, hmap_one]
          _ = (Q.map f) *ᵥ ((P.map f) *ᵥ (fun j : Fin n => q.coeff j.val)) := by
                rw [Matrix.mulVec_mulVec]
          _ = 0 := by rw [hP_mv, Matrix.mulVec_zero]
      have hq_zero : q = 0 := by
        rw [hsum_fin]
        exact Finset.sum_eq_zero fun j _ => by simp [congrFun hc0 j]
      exact hq0 hq_zero
  have hpQ_eq_min : pQ = minpoly ℚ AQ :=
    minpoly.unique' ℚ AQ hpQ_monic hCH hmin_gt
  have hchar_eq_min : AQ.charpoly = minpoly ℚ AQ := by
    refine minpoly.unique' ℚ AQ AQ.charpoly_monic (Matrix.aeval_self_charpoly AQ) ?_
    intro q hdeg
    have hcd : AQ.charpoly.degree = (n : ℕ) := by simp [Matrix.charpoly_degree_eq_dim]
    rw [hcd, ← hpQ_deg] at hdeg
    exact hmin_gt q hdeg
  have hcharQ : AQ.charpoly = pQ := hchar_eq_min.trans hpQ_eq_min.symm
  rw [show AQ = A.map f from rfl, Matrix.charpoly_map] at hcharQ
  exact Polynomial.map_injective f (by exact Int.cast_injective) hcharQ

/-!
## Part A: Ten Atlas E8-to-E12 Forms (`CRY-265..277`, `computed -> proven`)
-/

/-! ### §A1. `CRY-265`: `M10` Level Distributions, `W8` Projectors/Radii, and `15` Root Kinds -/

/-- Exact `8 x 8` action of `E_9`'s `M_dayStep` (`G9 * F`) on `Ten.xpart`. -/
def W8 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![0, 0, -1, 1, 0, 0, 0, -2;
     0, -1, 0, 1, 0, 0, 0, -3;
     1, 0, -1, 1, 0, 0, 0, -4;
     1, -1, -1, 2, -1, 1, 0, -6;
     0, 0, 0, 1, -1, 1, 0, -5;
     0, 0, 0, 1, -1, 1, -1, -3;
     0, 0, 0, 0, 0, 1, -1, -2;
     0, 0, 0, 0, 0, 1, -1, -1]

/-- Integer eigenprojector `30 * pi_1` onto the `1`-dimensional fixed line `ℝ * Tday`. -/
def P_T30 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![2, -3, -4, 6, -5, 4, -3, 2;
     0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0;
     6, -9, -12, 18, -15, 12, -9, 6;
     0, 0, 0, 0, 0, 0, 0, 0;
     4, -6, -8, 12, -10, 8, -6, 4;
     0, 0, 0, 0, 0, 0, 0, 0;
     2, -3, -4, 6, -5, 4, -3, 2]

/-- Integer eigenprojector `2 * pi_{-1}` onto the `1`-dimensional `-1`-line `ℝ * chi_root`. -/
def P2_2 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![0, 1, 0, 0, -1, 0, 1, 0;
     0, 2, 0, 0, -2, 0, 2, 0;
     0, 2, 0, 0, -2, 0, 2, 0;
     0, 3, 0, 0, -3, 0, 3, 0;
     0, 2, 0, 0, -2, 0, 2, 0;
     0, 2, 0, 0, -2, 0, 2, 0;
     0, 2, 0, 0, -2, 0, 2, 0;
     0, 1, 0, 0, -1, 0, 1, 0]

/-- Integer eigenprojector `3 * pi_3` onto the `2`-dimensional order-`3` plane (`Phi_3`). -/
def P3_3 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![1, 0, -2, 0, 2, -1, 0, 1;
     0, 0, -3, 0, 3, 0, 0, 0;
     0, 0, -3, 0, 3, 0, 0, 0;
     0, 0, -6, 0, 6, 0, 0, 0;
     0, 0, -6, 0, 6, 0, 0, 0;
     -1, 0, -4, 0, 4, 1, 0, -1;
     0, 0, -3, 0, 3, 0, 0, 0;
     1, 0, -2, 0, 2, -1, 0, 1]

/-- Integer eigenprojector `5 * pi_5` onto the `4`-dimensional order-`5` space (`Phi_5`). -/
def P5_5 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![3, -2, 4, -1, 0, 1, -2, -2;
     0, 0, 5, 0, 0, 0, -5, 0;
     0, -5, 10, 0, 0, 0, -5, 0;
     -1, -6, 12, 2, 0, -2, -6, -1;
     0, -5, 10, 0, 0, 0, -5, 0;
     1, -4, 8, -2, 0, 2, -4, 1;
     0, -5, 5, 0, 0, 0, 0, 0;
     -2, -2, 4, -1, 0, 1, -2, 3]

/-- Half-norm rational shares `(s_T, s_2, s_3, s_5)` of `v : Fin 8 → ℤ` in the `4` eigenspaces of `W8`. -/
def projSharesW8 (v : Fin 8 → ℤ) : ℚ × ℚ × ℚ × ℚ :=
  ((Ten.q8 (P_T30 *ᵥ v) : ℚ) / 1800,
   (Ten.q8 (P2_2 *ᵥ v) : ℚ) / 8,
   (Ten.q8 (P3_3 *ᵥ v) : ℚ) / 18,
   (Ten.q8 (P5_5 *ᵥ v) : ℚ) / 50)

/-- The invariant tuple `(pair8 r Tday, s_2 r, s_3 r, s_5 r)` separating `240` roots into `15` kinds. -/
def kindTuple15 (r : Fin 8 → ℤ) : ℤ × ℚ × ℚ × ℚ :=
  let sh := projSharesW8 r
  (WebMotion.pair8 r WebMotion.Tday, sh.2.1, sh.2.2.1, sh.2.2.2)

private def kindTuple15Z (r : Fin 8 → ℤ) : ℤ × ℤ × ℤ × ℤ :=
  (WebMotion.pair8 r WebMotion.Tday, Ten.q8 (P2_2 *ᵥ r), Ten.q8 (P3_3 *ᵥ r), Ten.q8 (P5_5 *ᵥ r))

private def M10_2lit : Matrix (Fin 10) (Fin 10) ℤ :=
  !![0, -1, 0, 1, -1, 1, 0, 0, 0, 0; 1, 0, -1, 1, -1, 1, 0, 0, 0, 0; 0, -1, -1, 2, -1, 1, 0, 0, 0, 0; 1, -1, -2, 3, -2, 2, -1, 1, 0, 0; 1, -1, -1, 2, -1, 1, -1, 1, 0, 0; 1, -1, -1, 2, -1, 1, -1, 1, -1, 1; 0, 0, 0, 1, -1, 1, -1, 1, -1, 1; 0, 0, 0, 1, -1, 1, -1, 1, -1, 0; 0, 0, 0, 0, 0, 1, -1, 1, -1, 0; 0, 0, 0, 0, 0, 1, -1, 0, 0, 0]

private def M10_3lit : Matrix (Fin 10) (Fin 10) ℤ :=
  !![1, 0, -1, 1, -1, 1, -1, 1, 0, 0; 0, -1, -1, 2, -1, 1, -1, 1, 0, 0; 1, -1, -1, 2, -2, 2, -1, 1, 0, 0; 1, -2, -2, 4, -3, 3, -2, 2, -1, 1; 1, -1, -2, 3, -2, 2, -1, 1, -1, 1; 1, -1, -2, 3, -2, 2, -1, 1, -1, 0; 1, -1, -1, 2, -1, 1, -1, 1, -1, 0; 1, -1, -1, 2, -1, 1, -1, 0, 0, 0; 0, 0, 0, 1, -1, 1, -1, 0, 0, 0; 0, 0, 0, 1, -1, 0, 0, 0, 0, 0]

private def M10_5lit : Matrix (Fin 10) (Fin 10) ℤ :=
  !![1, -1, -1, 2, -2, 2, -1, 1, -1, 0; 1, -1, -2, 3, -2, 2, -2, 2, -1, 0; 1, -2, -2, 4, -3, 3, -2, 2, -2, 1; 2, -3, -4, 7, -5, 5, -4, 3, -2, 1; 2, -2, -3, 5, -4, 4, -3, 2, -1, 1; 2, -2, -3, 5, -4, 3, -2, 2, -1, 1; 1, -2, -2, 4, -3, 2, -1, 1, 0, 0; 1, -2, -2, 3, -2, 2, -1, 1, 0, 0; 1, -1, -2, 2, -1, 1, 0, 0, 0, 0; 0, 0, -1, 1, -1, 1, 0, 0, 0, 0]

private def M10_6lit : Matrix (Fin 10) (Fin 10) ℤ :=
  !![1, -1, -2, 3, -2, 2, -2, 1, 0, 0; 1, -2, -2, 4, -3, 3, -2, 1, -1, 1; 2, -2, -3, 5, -4, 4, -3, 2, -1, 0; 3, -4, -5, 9, -7, 6, -4, 3, -2, 1; 2, -3, -4, 7, -5, 4, -3, 3, -2, 1; 2, -3, -4, 6, -4, 4, -3, 3, -2, 1; 2, -2, -3, 4, -3, 3, -2, 2, -1, 1; 1, -1, -2, 3, -3, 3, -2, 2, -1, 1; 0, -1, -1, 2, -2, 2, -1, 1, 0, 0; 0, -1, 0, 1, -1, 1, -1, 1, 0, 0]

private def M10_10lit : Matrix (Fin 10) (Fin 10) ℤ :=
  !![2, -3, -3, 6, -5, 4, -3, 3, -2, 1; 3, -4, -5, 8, -6, 6, -5, 4, -2, 1; 3, -5, -6, 11, -9, 8, -6, 5, -3, 2; 6, -8, -11, 18, -14, 13, -10, 8, -5, 3; 5, -6, -9, 14, -11, 10, -7, 6, -4, 2; 4, -6, -8, 13, -10, 9, -6, 5, -3, 1; 3, -5, -6, 10, -7, 6, -4, 3, -2, 1; 3, -4, -5, 8, -6, 5, -3, 2, -1, 1; 2, -2, -3, 5, -4, 3, -2, 1, 0, 0; 1, -1, -2, 3, -2, 1, -1, 1, 0, 0]

private def M10_30lit : Matrix (Fin 10) (Fin 10) ℤ :=
  !![53, -74, -99, 162, -126, 112, -82, 66, -40, 22; 74, -104, -137, 225, -175, 156, -114, 92, -56, 30; 99, -137, -183, 299, -233, 208, -152, 122, -74, 40; 162, -225, -299, 489, -381, 340, -248, 200, -122, 66; 126, -175, -233, 381, -297, 265, -193, 156, -96, 52; 112, -156, -208, 340, -265, 237, -173, 140, -86, 46; 82, -114, -152, 248, -193, 173, -127, 103, -63, 34; 66, -92, -122, 200, -156, 140, -103, 83, -51, 28; 40, -56, -74, 122, -96, 86, -63, 51, -31, 17; 22, -30, -40, 66, -52, 46, -34, 28, -17, 9]

private lemma M10_2_eq : WebMotion.M10 * WebMotion.M10 = M10_2lit :=
  Physics.SpaceTime.Core.mat_eq_of_bool (by decide +kernel)

private lemma M10_3_eq : M10_2lit * WebMotion.M10 = M10_3lit :=
  Physics.SpaceTime.Core.mat_eq_of_bool (by decide +kernel)

private lemma M10_5_eq : M10_3lit * M10_2lit = M10_5lit :=
  Physics.SpaceTime.Core.mat_eq_of_bool (by decide +kernel)

private lemma M10_10_eq : M10_5lit * M10_5lit = M10_10lit :=
  Physics.SpaceTime.Core.mat_eq_of_bool (by decide +kernel)

private lemma M10_30_a_eq : M10_10lit * M10_10lit * M10_10lit = M10_30lit :=
  Physics.SpaceTime.Core.mat_eq_of_bool (by decide +kernel)

private lemma M10_pows_eq :
    WebMotion.M10 ^ 2 = M10_2lit ∧ WebMotion.M10 ^ 3 = M10_3lit ∧
      WebMotion.M10 ^ 5 = M10_5lit ∧ WebMotion.M10 ^ 30 = M10_30lit := by
  have h2 : WebMotion.M10 ^ 2 = M10_2lit := by rw [sq, M10_2_eq]
  have h3 : WebMotion.M10 ^ 3 = M10_3lit := by rw [pow_succ, h2, M10_3_eq]
  have h5 : WebMotion.M10 ^ 5 = M10_5lit := by
    rw [show WebMotion.M10 ^ 5 = WebMotion.M10 ^ 3 * WebMotion.M10 ^ 2 from pow_add WebMotion.M10 3 2,
      h3, h2, M10_5_eq]
  have h10 : WebMotion.M10 ^ 10 = M10_10lit := by
    rw [show WebMotion.M10 ^ 10 = WebMotion.M10 ^ 5 * WebMotion.M10 ^ 5 from pow_add WebMotion.M10 5 5,
      h5, M10_10_eq]
  have h30 : WebMotion.M10 ^ 30 = M10_30lit := by
    rw [show WebMotion.M10 ^ 30 = WebMotion.M10 ^ 10 * WebMotion.M10 ^ 10 * WebMotion.M10 ^ 10 from by
      rw [← pow_add, ← pow_add], h10, M10_30_a_eq]
  exact ⟨h2, h3, h5, h30⟩

private lemma m10_lv1_counts_chk :
    (Physics.Particles.StandardModelBase.e8Roots.map (fun r => Ten.level (WebMotion.M10 *ᵥ WebMotion.ofWeb r 0 0))).countP (· > 0) = 57 ∧
    (Physics.Particles.StandardModelBase.e8Roots.map (fun r => Ten.level (WebMotion.M10 *ᵥ WebMotion.ofWeb r 0 0))).countP (· = 0) = 126 ∧
    (Physics.Particles.StandardModelBase.e8Roots.map (fun r => Ten.level (WebMotion.M10 *ᵥ WebMotion.ofWeb r 0 0))).countP (· < 0) = 57 ∧
    (Physics.Particles.StandardModelBase.e8Roots.map (fun r => Ten.level (WebMotion.M10 *ᵥ WebMotion.ofWeb r 0 0))).countP (· = 2) = 1 ∧
    (Physics.Particles.StandardModelBase.e8Roots.map (fun r => Ten.level (WebMotion.M10 *ᵥ WebMotion.ofWeb r 0 0))).countP (· = 1) = 56 ∧
    (Physics.Particles.StandardModelBase.e8Roots.map (fun r => Ten.level (WebMotion.M10 *ᵥ WebMotion.ofWeb r 0 0))).countP (· = -1) = 56 ∧
    (Physics.Particles.StandardModelBase.e8Roots.map (fun r => Ten.level (WebMotion.M10 *ᵥ WebMotion.ofWeb r 0 0))).countP (· = -2) = 1 := by
  decide +kernel

private lemma m10_lv2_counts_chk :
    (Physics.Particles.StandardModelBase.e8Roots.map (fun r => Ten.level (M10_2lit *ᵥ WebMotion.ofWeb r 0 0))).countP (· > 0) = 57 ∧
    (Physics.Particles.StandardModelBase.e8Roots.map (fun r => Ten.level (M10_2lit *ᵥ WebMotion.ofWeb r 0 0))).countP (· = 0) = 126 ∧
    (Physics.Particles.StandardModelBase.e8Roots.map (fun r => Ten.level (M10_2lit *ᵥ WebMotion.ofWeb r 0 0))).countP (· < 0) = 57 := by
  decide +kernel

private lemma m10_lv3_counts_chk :
    (Physics.Particles.StandardModelBase.e8Roots.map (fun r => Ten.level (M10_3lit *ᵥ WebMotion.ofWeb r 0 0))).countP (· > 0) = 57 ∧
    (Physics.Particles.StandardModelBase.e8Roots.map (fun r => Ten.level (M10_3lit *ᵥ WebMotion.ofWeb r 0 0))).countP (· = 0) = 126 ∧
    (Physics.Particles.StandardModelBase.e8Roots.map (fun r => Ten.level (M10_3lit *ᵥ WebMotion.ofWeb r 0 0))).countP (· < 0) = 57 := by
  decide +kernel

private lemma m10_lv5_counts_chk :
    (Physics.Particles.StandardModelBase.e8Roots.map (fun r => Ten.level (M10_5lit *ᵥ WebMotion.ofWeb r 0 0))).countP (· > 0) = 57 ∧
    (Physics.Particles.StandardModelBase.e8Roots.map (fun r => Ten.level (M10_5lit *ᵥ WebMotion.ofWeb r 0 0))).countP (· = 0) = 126 ∧
    (Physics.Particles.StandardModelBase.e8Roots.map (fun r => Ten.level (M10_5lit *ᵥ WebMotion.ofWeb r 0 0))).countP (· < 0) = 57 := by
  decide +kernel

private lemma m10_lv30_counts_chk :
    (Physics.Particles.StandardModelBase.e8Roots.map (fun r => Ten.level (M10_30lit *ᵥ WebMotion.ofWeb r 0 0))).countP (· > 0) = 120 ∧
    (Physics.Particles.StandardModelBase.e8Roots.map (fun r => Ten.level (M10_30lit *ᵥ WebMotion.ofWeb r 0 0))).countP (· = 0) = 0 ∧
    (Physics.Particles.StandardModelBase.e8Roots.map (fun r => Ten.level (M10_30lit *ᵥ WebMotion.ofWeb r 0 0))).countP (· < 0) = 120 := by
  decide +kernel

private lemma kindTuple15Z_dedup_len :
    (Physics.Particles.StandardModelBase.e8Roots.map kindTuple15Z).dedup.length = 15 := by
  decide +kernel

private lemma xpart_M_day30_eq (v : Fin 10 → ℤ) :
    Ten.xpart ((WebMotion.M_dayStep ^ 30) *ᵥ v) = Ten.xpart v + Ten.level v • WebMotion.Tday := by
  rw [WebMotion.day9_eq_shiftBy, WebMotion.shiftBy, WebMotion.xpart_ofWeb]

private lemma P2_2_mul_Tday : P2_2 *ᵥ WebMotion.Tday = 0 := by decide +kernel
private lemma P3_3_mul_Tday : P3_3 *ᵥ WebMotion.Tday = 0 := by decide +kernel
private lemma P5_5_mul_Tday : P5_5 *ᵥ WebMotion.Tday = 0 := by decide +kernel

/-- **CRY-265 (`s_10` place fix + `M10` level distributions):**
1. `Ten.mirror 9` swaps `level <-> frame`, hence fixes every `q8 = 4` level-1 frame-1 place `ofWeb x 1 1`.
2. Across `e8Roots`, `(M10 ^ k) *ᵥ ofWeb r 0 0` exposes the `57 / 126 / 57` sign split (`> 0 / = 0 / < 0`)
   for `k = 1, 2, 3, 5` (with the refined `1 / 56 / 126 / 56 / 1` level split checked internally for
   `k = 1` in `m10_lv1_counts_chk`), and `120 / 0 / 120` for `k = 30`. -/
theorem M10_frame0_level_counts :
    (∀ x : Fin 8 → ℤ, Ten.mirror 9 (WebMotion.ofWeb x 1 1) = WebMotion.ofWeb x 1 1) ∧
    ((Physics.Particles.StandardModelBase.e8Roots.map (fun r => Ten.level ((WebMotion.M10 ^ 1) *ᵥ WebMotion.ofWeb r 0 0))).countP (· > 0) = 57 ∧
     (Physics.Particles.StandardModelBase.e8Roots.map (fun r => Ten.level ((WebMotion.M10 ^ 1) *ᵥ WebMotion.ofWeb r 0 0))).countP (· = 0) = 126 ∧
     (Physics.Particles.StandardModelBase.e8Roots.map (fun r => Ten.level ((WebMotion.M10 ^ 1) *ᵥ WebMotion.ofWeb r 0 0))).countP (· < 0) = 57) ∧
    ((Physics.Particles.StandardModelBase.e8Roots.map (fun r => Ten.level ((WebMotion.M10 ^ 2) *ᵥ WebMotion.ofWeb r 0 0))).countP (· > 0) = 57 ∧
     (Physics.Particles.StandardModelBase.e8Roots.map (fun r => Ten.level ((WebMotion.M10 ^ 2) *ᵥ WebMotion.ofWeb r 0 0))).countP (· = 0) = 126 ∧
     (Physics.Particles.StandardModelBase.e8Roots.map (fun r => Ten.level ((WebMotion.M10 ^ 2) *ᵥ WebMotion.ofWeb r 0 0))).countP (· < 0) = 57) ∧
    ((Physics.Particles.StandardModelBase.e8Roots.map (fun r => Ten.level ((WebMotion.M10 ^ 3) *ᵥ WebMotion.ofWeb r 0 0))).countP (· > 0) = 57 ∧
     (Physics.Particles.StandardModelBase.e8Roots.map (fun r => Ten.level ((WebMotion.M10 ^ 3) *ᵥ WebMotion.ofWeb r 0 0))).countP (· = 0) = 126 ∧
     (Physics.Particles.StandardModelBase.e8Roots.map (fun r => Ten.level ((WebMotion.M10 ^ 3) *ᵥ WebMotion.ofWeb r 0 0))).countP (· < 0) = 57) ∧
    ((Physics.Particles.StandardModelBase.e8Roots.map (fun r => Ten.level ((WebMotion.M10 ^ 5) *ᵥ WebMotion.ofWeb r 0 0))).countP (· > 0) = 57 ∧
     (Physics.Particles.StandardModelBase.e8Roots.map (fun r => Ten.level ((WebMotion.M10 ^ 5) *ᵥ WebMotion.ofWeb r 0 0))).countP (· = 0) = 126 ∧
     (Physics.Particles.StandardModelBase.e8Roots.map (fun r => Ten.level ((WebMotion.M10 ^ 5) *ᵥ WebMotion.ofWeb r 0 0))).countP (· < 0) = 57) ∧
    ((Physics.Particles.StandardModelBase.e8Roots.map (fun r => Ten.level ((WebMotion.M10 ^ 30) *ᵥ WebMotion.ofWeb r 0 0))).countP (· > 0) = 120 ∧
     (Physics.Particles.StandardModelBase.e8Roots.map (fun r => Ten.level ((WebMotion.M10 ^ 30) *ᵥ WebMotion.ofWeb r 0 0))).countP (· = 0) = 0 ∧
     (Physics.Particles.StandardModelBase.e8Roots.map (fun r => Ten.level ((WebMotion.M10 ^ 30) *ᵥ WebMotion.ofWeb r 0 0))).countP (· < 0) = 120) := by
  have hs10 : ∀ x : Fin 8 → ℤ, Ten.mirror 9 (WebMotion.ofWeb x 1 1) = WebMotion.ofWeb x 1 1 := by
    intro x
    have hm := Ten.mirror_nine (WebMotion.ofWeb x 1 1)
    rw [← WebMotion.ofWeb_inv (Ten.mirror 9 (WebMotion.ofWeb x 1 1)),
      hm.1, hm.2.1, hm.2.2, WebMotion.level_ofWeb, WebMotion.frame_ofWeb, WebMotion.xpart_ofWeb]
  rcases M10_pows_eq with ⟨h2, h3, h5, h30⟩
  refine ⟨hs10, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [pow_one] using ⟨m10_lv1_counts_chk.1, m10_lv1_counts_chk.2.1, m10_lv1_counts_chk.2.2.1⟩
  · simpa only [h2] using m10_lv2_counts_chk
  · simpa only [h3] using m10_lv3_counts_chk
  · simpa only [h5] using m10_lv5_counts_chk
  · simpa only [h30] using m10_lv30_counts_chk

/-- **CRY-265 (`P_Lehmer` tight IVT bracket):**
`E10KasnerBilliard.P_Lehmer` has a root `lam ∈ (1.17628, 1.17629)`. -/
theorem E10_lehmer_tight_bracket :
    Physics.Gravity.E10KasnerBilliard.P_Lehmer ((117628 : ℝ) / 100000) < 0 ∧
    0 < Physics.Gravity.E10KasnerBilliard.P_Lehmer ((117629 : ℝ) / 100000) ∧
    ∃ lam : ℝ, (117628 : ℝ) / 100000 < lam ∧ lam < (117629 : ℝ) / 100000 ∧
      Physics.Gravity.E10KasnerBilliard.P_Lehmer lam = 0 := by
  have h0 : Physics.Gravity.E10KasnerBilliard.P_Lehmer ((117628 : ℝ) / 100000) < 0 := by
    unfold Physics.Gravity.E10KasnerBilliard.P_Lehmer; norm_num
  have h1 : 0 < Physics.Gravity.E10KasnerBilliard.P_Lehmer ((117629 : ℝ) / 100000) := by
    unfold Physics.Gravity.E10KasnerBilliard.P_Lehmer; norm_num
  have hcont : Continuous Physics.Gravity.E10KasnerBilliard.P_Lehmer := by
    unfold Physics.Gravity.E10KasnerBilliard.P_Lehmer
    exact (((((((((continuous_pow 10).add (continuous_pow 9)).sub (continuous_pow 7)).sub
      (continuous_pow 6)).sub (continuous_pow 5)).sub (continuous_pow 4)).sub
      (continuous_pow 3)).add continuous_id).add continuous_const)
  obtain ⟨lam, ⟨hle0, hle1⟩, hroot⟩ :=
    intermediate_value_Icc (by norm_num : (117628 : ℝ) / 100000 ≤ 117629 / 100000)
      hcont.continuousOn ⟨h0.le, h1.le⟩
  refine ⟨h0, h1, lam, lt_of_le_of_ne hle0 (fun h => by rw [← h] at hroot; linarith),
    lt_of_le_of_ne hle1 (fun h => by rw [h] at hroot; linarith), hroot⟩

/-- **CRY-265 (`W8` eigenspace invariance & `15`-kind partition):**
1. `(M_dayStep ^ 30)` keeps `P2_2, P3_3, P5_5` on `xpart` pointwise, hence keeps `s_2, s_3, s_5`,
   while `(s_T)` gains the `Tday` shift `(L * (q8 Tday)/2)` cleanly (`Tday` lies purely in `P_T30`).
2. When `level v = 0`, `(M_dayStep ^ 30)` preserves ALL `4` eigenspace radii `projSharesW8 (xpart v)`.
3. Across `240` `e8Roots`, `(pair8 r Tday, s_2 r, s_3 r, s_5 r)` assumes exactly `15` distinct values. -/
theorem CRY265_W8_radii_and_15_kinds :
    (∀ v : Fin 10 → ℤ,
      P2_2 *ᵥ Ten.xpart ((WebMotion.M_dayStep ^ 30) *ᵥ v) = P2_2 *ᵥ Ten.xpart v ∧
      P3_3 *ᵥ Ten.xpart ((WebMotion.M_dayStep ^ 30) *ᵥ v) = P3_3 *ᵥ Ten.xpart v ∧
      P5_5 *ᵥ Ten.xpart ((WebMotion.M_dayStep ^ 30) *ᵥ v) = P5_5 *ᵥ Ten.xpart v) ∧
    (∀ v : Fin 10 → ℤ, Ten.level v = 0 →
      projSharesW8 (Ten.xpart ((WebMotion.M_dayStep ^ 30) *ᵥ v)) = projSharesW8 (Ten.xpart v)) ∧
    (Physics.Particles.StandardModelBase.e8Roots.map kindTuple15).dedup.length = 15 := by
  have hkeep : ∀ v : Fin 10 → ℤ,
      P2_2 *ᵥ Ten.xpart ((WebMotion.M_dayStep ^ 30) *ᵥ v) = P2_2 *ᵥ Ten.xpart v ∧
      P3_3 *ᵥ Ten.xpart ((WebMotion.M_dayStep ^ 30) *ᵥ v) = P3_3 *ᵥ Ten.xpart v ∧
      P5_5 *ᵥ Ten.xpart ((WebMotion.M_dayStep ^ 30) *ᵥ v) = P5_5 *ᵥ Ten.xpart v := by
    intro v
    rw [xpart_M_day30_eq]
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, P2_2_mul_Tday, P3_3_mul_Tday, P5_5_mul_Tday,
      smul_zero, add_zero, and_self]
  refine ⟨hkeep, ?_, ?_⟩
  · intro v hv
    rw [xpart_M_day30_eq v, hv, zero_smul, add_zero]
  · let f : ℤ × ℤ × ℤ × ℤ → ℤ × ℚ × ℚ × ℚ :=
      fun t => (t.1, (t.2.1 : ℚ) / 8, (t.2.2.1 : ℚ) / 18, (t.2.2.2 : ℚ) / 50)
    have hf_inj : Function.Injective f := by
      rintro ⟨a1, b1, c1, d1⟩ ⟨a2, b2, c2, d2⟩ h
      simp only [f, Prod.mk.injEq] at h
      rcases h with ⟨rfl, hb, hc, hd⟩
      have hb' : b1 = b2 := by
        exact_mod_cast (div_left_inj' (by norm_num : (8 : ℚ) ≠ 0)).1 hb
      have hc' : c1 = c2 := by
        exact_mod_cast (div_left_inj' (by norm_num : (18 : ℚ) ≠ 0)).1 hc
      have hd' : d1 = d2 := by
        exact_mod_cast (div_left_inj' (by norm_num : (50 : ℚ) ≠ 0)).1 hd
      simp [hb', hc', hd']
    have hmap : Physics.Particles.StandardModelBase.e8Roots.map kindTuple15 =
        (Physics.Particles.StandardModelBase.e8Roots.map kindTuple15Z).map f := by
      rw [List.map_map]
      congr 1
    rw [hmap, List.dedup_map_of_injective hf_inj, List.length_map, kindTuple15Z_dedup_len]

/-! ### §A2. `CRY-266`: Web Speeds, Equal-Mass Floor, Fibonacci Boost, and `M2 = 8` Three Families -/

/-- Reading (`shape, not a result`): relativistic web speed-squared `1 - (nrm u * nrm v) / (form u v)^2`. -/
def webSpeedSq (u v : Fin 10 → ℤ) : ℚ :=
  1 - (((Ten.nrm u * Ten.nrm v : ℤ) : ℚ) / (((Ten.form u v : ℤ) : ℚ) ^ 2))

/-- **CRY-266 (`webSpeedSq` trichotomy):**
With respect to any timelike observer `u` (`nrm u < 0`, `form u v ≠ 0`),
every `C10` root has `1 < webSpeedSq`, every null vector has `webSpeedSq = 1`,
and every timelike vector has `webSpeedSq < 1`. -/
theorem webSpeedSq_trichotomy (u v : Fin 10 → ℤ)
    (hu : Ten.nrm u < 0) (hf : Ten.form u v ≠ 0) :
    (IsRoot Ten.C10 v → 1 < webSpeedSq u v) ∧
    (Ten.nrm v = 0 → webSpeedSq u v = 1) ∧
    (Ten.nrm v < 0 → webSpeedSq u v < 1) := by
  have hden : (0 : ℚ) < (((Ten.form u v : ℤ) : ℚ) ^ 2) := by
    have hfQ : ((Ten.form u v : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hf
    exact sq_pos_of_ne_zero hfQ
  have huQ : ((Ten.nrm u : ℤ) : ℚ) < 0 := Int.cast_lt_zero.mpr hu
  refine ⟨?_, ?_, ?_⟩
  · intro hv
    have hnrm2 : Ten.nrm v = 2 := by
      simpa [WebMotion.M2] using WebMotion.M2_root hv
    unfold webSpeedSq
    rw [hnrm2]
    push_cast
    have hnum : ((Ten.nrm u : ℤ) : ℚ) * 2 < 0 := by linarith
    have hdiv : ((Ten.nrm u : ℤ) : ℚ) * 2 / ((Ten.form u v : ℤ) : ℚ) ^ 2 < 0 :=
      div_neg_of_neg_of_pos hnum hden
    linarith
  · intro hv
    unfold webSpeedSq
    rw [hv]
    simp
  · intro hv
    have hvQ : ((Ten.nrm v : ℤ) : ℚ) < 0 := Int.cast_lt_zero.mpr hv
    unfold webSpeedSq
    push_cast
    have hnum : 0 < ((Ten.nrm u : ℤ) : ℚ) * ((Ten.nrm v : ℤ) : ℚ) := mul_pos_of_neg_of_neg huQ hvQ
    have hdiv : 0 < ((Ten.nrm u : ℤ) : ℚ) * ((Ten.nrm v : ℤ) : ℚ) / ((Ten.form u v : ℤ) : ℚ) ^ 2 :=
      div_pos hnum hden
    linarith

/-- **CRY-266 (240 splits of the smallest inside vector `(0, 1, 1)`):**
Every `a ∈ e8Roots` decomposes `ofWeb 0 1 1 = ofWeb a 0 1 + ofWeb (-a) 1 0` into two `C10` roots,
and by `WebMotion.level_one_root_split_unique` these `240` ordered `(0 + 1)` splits are unique. -/
theorem smallest_body_240_splits :
    (∀ a ∈ Physics.Particles.StandardModelBase.e8Roots,
      WebMotion.ofWeb 0 1 1 = WebMotion.ofWeb a 0 1 + WebMotion.ofWeb (-a) 1 0 ∧
      IsRoot Ten.C10 (WebMotion.ofWeb a 0 1) ∧
      IsRoot Ten.C10 (WebMotion.ofWeb (-a) 1 0)) ∧
    (∀ r1 r2 : Fin 10 → ℤ,
      WebMotion.ofWeb 0 1 1 = r1 + r2 → Ten.nrm r1 = 2 → Ten.nrm r2 = 2 →
      (Ten.level r1 = 0 ∧ ∃ a ∈ Physics.Particles.StandardModelBase.e8Roots,
        r1 = WebMotion.ofWeb a 0 1 ∧ r2 = WebMotion.ofWeb (-a) 1 0) ∨
      (Ten.level r2 = 0 ∧ ∃ a ∈ Physics.Particles.StandardModelBase.e8Roots,
        r2 = WebMotion.ofWeb a 0 1 ∧ r1 = WebMotion.ofWeb (-a) 1 0)) := by
  constructor
  · intro a ha
    have hq2 : Ten.q8 a = 2 := (mem_e8Roots_iff_q8_eq_two a).1 ha
    have hsum : WebMotion.ofWeb 0 1 1 = WebMotion.ofWeb a 0 1 + WebMotion.ofWeb (-a) 1 0 := by
      ext i
      fin_cases i <;> simp [WebMotion.ofWeb, Pi.add_apply, Pi.neg_apply] <;> ring
    have hr1 : IsRoot Ten.C10 (WebMotion.ofWeb a 0 1) := by
      rw [ofWeb_eq_mk]
      exact (PlaceIsARoot.tenth_mirror_frame_one ((Physics.Particles.StandardModelBase.mem_e8Roots_iff_isRoot a).1 ha)).1
    have hr2 : IsRoot Ten.C10 (WebMotion.ofWeb (-a) 1 0) := by
      have hneg_q2 : Ten.q8 (-a) = 2 := by rw [q8_neg_loc, hq2]
      have hhh : PlaceIsARoot.hh (-a) - 1 = 0 := by
        have := q8_eq_two_mul_hh (-a)
        omega
      have hpl : WebMotion.ofWeb (-a) 1 0 = PlaceIsARoot.place (-a) := by
        rw [ofWeb_eq_mk, PlaceIsARoot.place, hhh]
      rw [hpl]
      exact PlaceIsARoot.place_isRoot (-a)
    exact ⟨hsum, hr1, hr2⟩
  · intro r1 r2 hv h1 h2
    have hL1 : Ten.level (WebMotion.ofWeb 0 1 1) = 1 := WebMotion.level_ofWeb _ _ _
    have hneg : Ten.nrm (WebMotion.ofWeb 0 1 1) < 0 := by
      rw [Ten.form_eq, WebMotion.xpart_ofWeb, WebMotion.level_ofWeb, WebMotion.frame_ofWeb, q8_zero_loc]
      norm_num
    rcases WebMotion.no_opposite_level_root_split hL1 hneg hv h1 h2 with ⟨hL0, hL2⟩ | ⟨hL2, hL0⟩
    · left
      have huniq := WebMotion.level_one_root_split_unique hv h1 h2 hL0 hL2
      rcases huniq with ⟨hq, hx2, hr1f, hr2f⟩
      have hmem : Ten.xpart r1 ∈ Physics.Particles.StandardModelBase.e8Roots := (mem_e8Roots_iff_q8_eq_two _).2 hq
      have h0f1 : Ten.frame (WebMotion.ofWeb 0 1 1) = 1 := WebMotion.frame_ofWeb _ _ _
      have h0x1 : Ten.xpart (WebMotion.ofWeb 0 1 1) = 0 := WebMotion.xpart_ofWeb _ _ _
      have hf2 : Ten.frame r2 = 0 := by
        rw [h0x1, zero_sub, q8_neg_loc, hq] at hr1f
        omega
      have hf1 : Ten.frame r1 = 1 := by
        rw [h0f1, hf2, sub_zero] at hr2f
        exact hr2f
      have hr1_eq : r1 = WebMotion.ofWeb (Ten.xpart r1) 0 1 :=
        calc r1 = WebMotion.ofWeb (Ten.xpart r1) (Ten.level r1) (Ten.frame r1) := (WebMotion.ofWeb_inv r1).symm
          _ = WebMotion.ofWeb (Ten.xpart r1) 0 1 := by rw [hL0, hf1]
      have hr2_eq : r2 = WebMotion.ofWeb (-(Ten.xpart r1)) 1 0 :=
        calc r2 = WebMotion.ofWeb (Ten.xpart r2) (Ten.level r2) (Ten.frame r2) := (WebMotion.ofWeb_inv r2).symm
          _ = WebMotion.ofWeb (-(Ten.xpart r1)) 1 0 := by rw [hL2, hf2, hx2, h0x1, zero_sub]
      exact ⟨hL0, Ten.xpart r1, hmem, hr1_eq, hr2_eq⟩
    · right
      have hv' : WebMotion.ofWeb 0 1 1 = r2 + r1 := by rw [hv, add_comm]
      have huniq := WebMotion.level_one_root_split_unique hv' h2 h1 hL0 hL2
      rcases huniq with ⟨hq, hx2, hr1f, hr2f⟩
      have hmem : Ten.xpart r2 ∈ Physics.Particles.StandardModelBase.e8Roots := (mem_e8Roots_iff_q8_eq_two _).2 hq
      have h0f1 : Ten.frame (WebMotion.ofWeb 0 1 1) = 1 := WebMotion.frame_ofWeb _ _ _
      have h0x1 : Ten.xpart (WebMotion.ofWeb 0 1 1) = 0 := WebMotion.xpart_ofWeb _ _ _
      have hf2 : Ten.frame r1 = 0 := by
        rw [h0x1, zero_sub, q8_neg_loc, hq] at hr1f
        omega
      have hf1 : Ten.frame r2 = 1 := by
        rw [h0f1, hf2, sub_zero] at hr2f
        exact hr2f
      have hr2_eq : r2 = WebMotion.ofWeb (Ten.xpart r2) 0 1 :=
        calc r2 = WebMotion.ofWeb (Ten.xpart r2) (Ten.level r2) (Ten.frame r2) := (WebMotion.ofWeb_inv r2).symm
          _ = WebMotion.ofWeb (Ten.xpart r2) 0 1 := by rw [hL0, hf1]
      have hr1_eq : r1 = WebMotion.ofWeb (-(Ten.xpart r2)) 1 0 :=
        calc r1 = WebMotion.ofWeb (Ten.xpart r1) (Ten.level r1) (Ten.frame r1) := (WebMotion.ofWeb_inv r1).symm
          _ = WebMotion.ofWeb (-(Ten.xpart r2)) 1 0 := by rw [hL2, hf2, hx2, h0x1, zero_sub]
      exact ⟨hL0, Ten.xpart r2, hmem, hr2_eq, hr1_eq⟩

private lemma two_body_cauchy_schwarz_identity (u v : Fin 10 → ℤ) (M2 : ℤ)
    (hu : Ten.nrm u = -M2) (hv : Ten.nrm v = -M2) :
    2 * Ten.level u * Ten.level v * (-Ten.form u v) =
      Ten.q8 (Ten.level v • Ten.xpart u - Ten.level u • Ten.xpart v) +
        M2 * (Ten.level u ^ 2 + Ten.level v ^ 2) := by
  have hfu : 2 * Ten.level u * Ten.frame u = Ten.q8 (Ten.xpart u) + M2 := by
    have := Ten.form_eq u; linarith
  have hfv : 2 * Ten.level v * Ten.frame v = Ten.q8 (Ten.xpart v) + M2 := by
    have := Ten.form_eq v; linarith
  have hdiff : Ten.level v • Ten.xpart u - Ten.level u • Ten.xpart v =
      Ten.level v • Ten.xpart u + (-Ten.level u) • Ten.xpart v := by
    ext i; simp [sub_eq_add_neg]
  rw [hdiff, pair8_linear_combo_self, WebMotion.form_bilin]
  have h1 : 2 * Ten.level u * Ten.level v *
      (-(WebMotion.pair8 (Ten.xpart u) (Ten.xpart v) - Ten.level u * Ten.frame v - Ten.frame u * Ten.level v)) =
      (Ten.level u) ^ 2 * (2 * Ten.level v * Ten.frame v) + (Ten.level v) ^ 2 * (2 * Ten.level u * Ten.frame u) -
        2 * Ten.level u * Ten.level v * WebMotion.pair8 (Ten.xpart u) (Ten.xpart v) := by
    ring
  rw [h1, hfu, hfv]
  ring

/-- **CRY-266 (Universal equal-mass Cauchy-Schwarz speed floor & `k = 1..4` witnesses):**
For ALL distinct `u ≠ v` with equal timelike norm `-M2 < 0` and positive levels `0 < level u, level v`:
`-form u v ≥ M2 + 1` universally, forcing `(2*M2 + 1) / (M2 + 1)^2 ≤ webSpeedSq u v`.
Attained at `(0, 1, k)` vs `(θ, 1, k + 1)` (`k = 1..4`) with exact values `5/9, 9/25, 13/49, 17/81`. -/
theorem equal_mass_least_speed_floor :
    (∀ (u v : Fin 10 → ℤ) (M2 : ℤ),
      0 < M2 → Ten.nrm u = -M2 → Ten.nrm v = -M2 →
      0 < Ten.level u → 0 < Ten.level v → u ≠ v →
      M2 + 1 ≤ -Ten.form u v ∧
      ((2 * (M2 : ℚ) + 1) / ((M2 : ℚ) + 1) ^ 2) ≤ webSpeedSq u v) ∧
    (∀ k ∈ ([1, 2, 3, 4] : List ℤ),
      let u := WebMotion.ofWeb 0 1 k
      let v := WebMotion.ofWeb Physics.E8.Storeys.θ 1 (k + 1)
      Ten.nrm u = -(2 * k) ∧ Ten.nrm v = -(2 * k) ∧
      -Ten.form u v = 2 * k + 1 ∧
      webSpeedSq u v = (4 * (k : ℚ) + 1) / (2 * (k : ℚ) + 1) ^ 2) := by
  constructor
  · intro u v M2 hM2 hu hv hLu hLv hne
    have hcs := two_body_cauchy_schwarz_identity u v M2 hu hv
    have hq_nn : 0 ≤ Ten.q8 (Ten.level v • Ten.xpart u - Ten.level u • Ten.xpart v) :=
      Ten.q8_nonneg _
    have hge : M2 * (2 * Ten.level u * Ten.level v) ≤ 2 * Ten.level u * Ten.level v * (-Ten.form u v) := by
      have hsq : 2 * Ten.level u * Ten.level v ≤ Ten.level u ^ 2 + Ten.level v ^ 2 := by
        nlinarith [sq_nonneg (Ten.level u - Ten.level v)]
      nlinarith
    have hpos : 0 < 2 * Ten.level u * Ten.level v := by nlinarith
    have hle : M2 ≤ -Ten.form u v := by
      by_contra hlt
      have hgt : -Ten.form u v ≤ M2 - 1 := by omega
      have : 2 * Ten.level u * Ten.level v * (-Ten.form u v) < M2 * (2 * Ten.level u * Ten.level v) := by
        nlinarith
      linarith
    have hstrict : M2 + 1 ≤ -Ten.form u v := by
      by_contra hnot
      have heq : -Ten.form u v = M2 := by omega
      rw [heq] at hcs
      have hdiff0 : Ten.level u = Ten.level v := by
        have h1 : M2 * (Ten.level u - Ten.level v) ^ 2 +
            Ten.q8 (Ten.level v • Ten.xpart u - Ten.level u • Ten.xpart v) = 0 := by
          linarith
        have h2 : M2 * (Ten.level u - Ten.level v) ^ 2 ≤ 0 := by linarith
        have h3 : (Ten.level u - Ten.level v) ^ 2 ≤ 0 := by nlinarith
        nlinarith [sq_nonneg (Ten.level u - Ten.level v)]
      have hq0 : Ten.q8 (Ten.level v • Ten.xpart u - Ten.level v • Ten.xpart v) = 0 := by
        rw [hdiff0] at hcs
        have hnn' := ten_q8_nonneg (Ten.level v • Ten.xpart u - Ten.level v • Ten.xpart v)
        linarith
      have hxv : Ten.level v • Ten.xpart u - Ten.level v • Ten.xpart v = 0 := Ten.q8_eq_zero hq0
      have hx_eq : Ten.xpart u = Ten.xpart v := by
        ext i
        have hi := congrFun hxv i
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
        exact mul_left_cancel₀ (ne_of_gt hLv) (sub_eq_zero.mp hi)
      have hf_eq : Ten.frame u = Ten.frame v := by
        have hfu := Ten.form_eq u
        have hfv := Ten.form_eq v
        rw [hu, hx_eq, hdiff0] at hfu
        rw [hv] at hfv
        have h2f : 2 * Ten.level v * Ten.frame u = 2 * Ten.level v * Ten.frame v := by linarith
        exact mul_left_cancel₀ (by linarith : (2 * Ten.level v) ≠ 0) h2f
      apply hne
      rw [← WebMotion.ofWeb_inv u, ← WebMotion.ofWeb_inv v, hx_eq, hdiff0, hf_eq]
    refine ⟨hstrict, ?_⟩
    unfold webSpeedSq
    rw [hu, hv]
    have hM2Q : (0 : ℚ) < (M2 : ℚ) := Int.cast_pos.mpr hM2
    have hd_ge : (M2 : ℚ) + 1 ≤ -((Ten.form u v : ℤ) : ℚ) := by
      exact_mod_cast hstrict
    have hd_pos : 0 < -((Ten.form u v : ℤ) : ℚ) := by linarith
    have hsq : ((M2 : ℚ) + 1) ^ 2 ≤ ((Ten.form u v : ℤ) : ℚ) ^ 2 := by
      have : ((M2 : ℚ) + 1) ^ 2 ≤ (-((Ten.form u v : ℤ) : ℚ)) ^ 2 := by nlinarith
      simpa using this
    have hm1_pos : (0 : ℚ) < ((M2 : ℚ) + 1) ^ 2 := by positivity
    have hd2_pos : (0 : ℚ) < ((Ten.form u v : ℤ) : ℚ) ^ 2 := sq_pos_of_ne_zero (by linarith)
    have hdiv : ((M2 : ℚ) ^ 2) / ((Ten.form u v : ℤ) : ℚ) ^ 2 ≤
        ((M2 : ℚ) ^ 2) / ((M2 : ℚ) + 1) ^ 2 := by
      exact div_le_div_of_nonneg_left (sq_nonneg _) hm1_pos hsq
    have hnum_eq : ((-((M2 : ℤ)) * (-((M2 : ℤ))) : ℤ) : ℚ) = (M2 : ℚ) ^ 2 := by
      push_cast; ring
    rw [hnum_eq]
    have hid : (2 * (M2 : ℚ) + 1) / ((M2 : ℚ) + 1) ^ 2 = 1 - (M2 : ℚ) ^ 2 / ((M2 : ℚ) + 1) ^ 2 := by
      field_simp; ring
    linarith
  · intro k _
    have hqt : Ten.q8 Physics.E8.Storeys.θ = 2 := by decide
    have hu : Ten.nrm (WebMotion.ofWeb 0 1 k) = -(2 * k) := by
      rw [Ten.form_eq, WebMotion.xpart_ofWeb, WebMotion.level_ofWeb, WebMotion.frame_ofWeb, q8_zero_loc]
      ring
    have hv : Ten.nrm (WebMotion.ofWeb Physics.E8.Storeys.θ 1 (k + 1)) = -(2 * k) := by
      rw [Ten.form_eq, WebMotion.xpart_ofWeb, WebMotion.level_ofWeb, WebMotion.frame_ofWeb, hqt]
      ring
    have hf : -Ten.form (WebMotion.ofWeb 0 1 k) (WebMotion.ofWeb Physics.E8.Storeys.θ 1 (k + 1)) = 2 * k + 1 := by
      rw [WebMotion.form_bilin, WebMotion.xpart_ofWeb, WebMotion.xpart_ofWeb,
        WebMotion.level_ofWeb, WebMotion.level_ofWeb, WebMotion.frame_ofWeb, WebMotion.frame_ofWeb,
        pair8_zero_left_loc]
      ring
    refine ⟨hu, hv, hf, ?_⟩
    unfold webSpeedSq
    have hf_eq : Ten.form (WebMotion.ofWeb 0 1 k) (WebMotion.ofWeb Physics.E8.Storeys.θ 1 (k + 1)) = -(2 * k + 1) := by
      linarith
    rw [hu, hv, hf_eq]
    push_cast
    have hne0 : (2 * (k : ℚ) + 1) ^ 2 ≠ 0 := by
      intro hsq
      have : 2 * (k : ℚ) + 1 = 0 := sq_eq_zero_iff.mp hsq
      have hk_half : (2 : ℤ) * k + 1 = 0 := by exact_mod_cast this
      omega
    have hsq_eq : (-(2 * (k : ℚ) + 1)) ^ 2 = (2 * (k : ℚ) + 1) ^ 2 := by ring
    rw [hsq_eq]
    have hsum1 : ((4 * (k : ℚ) + 1) / (2 * (k : ℚ) + 1) ^ 2) +
        ((-(2 * (k : ℚ))) * (-(2 * (k : ℚ))) / (2 * (k : ℚ) + 1) ^ 2) = 1 := by
      rw [← add_div, div_eq_one_iff_eq hne0]
      ring
    linarith

private def refl10 (r v : Fin 10 → ℤ) : Fin 10 → ℤ := v - Ten.form v r • r

private lemma fib_boost_steps_chk :
    let r1 := WebMotion.ofWeb Physics.E8.Storeys.θ 0 1
    let r2 := WebMotion.ofWeb (-Physics.E8.Storeys.θ) 1 0
    let step := fun v => refl10 r1 (refl10 r2 v)
    let v0 := WebMotion.ofWeb 0 1 1
    let v1 := step v0
    let v2 := step v1
    let v3 := step v2
    let v4 := step v3
    Ten.nrm r1 = 2 ∧ Ten.nrm r2 = 2 ∧ Ten.form r1 r2 = -3 ∧
    (Ten.level v0, Ten.frame v0) = (1, 1) ∧
    (Ten.level v1, Ten.frame v1) = (2, 5) ∧
    (Ten.level v2, Ten.frame v2) = (13, 34) ∧
    (Ten.level v3, Ten.frame v3) = (89, 233) ∧
    (Ten.level v4, Ten.frame v4) = (610, 1597) := by
  decide +kernel

/-- **CRY-266 (Shift stretch & `p = -3` Fibonacci boost):**
1. Shifting `(0, 1, 1)` by `u` preserves `nrm = -2` and stretches `level + frame` to `2 + q8 u / 2`.
2. Alternating mirrors `refl10 r1 ∘ refl10 r2` along roots pairing to `-3` boosts `(L, f)` through
   `(1, 1), (2, 5), (13, 34), (89, 233), (610, 1597)`. -/
theorem shift_stretch_and_fibonacci_boost :
    (∀ u : Fin 8 → ℤ,
      let w := WebMotion.shiftBy u (WebMotion.ofWeb 0 1 1)
      Ten.nrm w = -2 ∧ Ten.level w + Ten.frame w = 2 + Ten.q8 u / 2) ∧
    (let r1 := WebMotion.ofWeb Physics.E8.Storeys.θ 0 1
     let r2 := WebMotion.ofWeb (-Physics.E8.Storeys.θ) 1 0
     let step := fun v => refl10 r1 (refl10 r2 v)
     Ten.nrm r1 = 2 ∧ Ten.nrm r2 = 2 ∧ Ten.form r1 r2 = -3 ∧
     ([0, 1, 2, 3, 4] : List ℕ).map (fun k =>
       let vk := step^[k] (WebMotion.ofWeb 0 1 1)
       (Ten.level vk, Ten.frame vk)) = [(1, 1), (2, 5), (13, 34), (89, 233), (610, 1597)]) := by
  constructor
  · intro u
    have hn : Ten.nrm (WebMotion.shiftBy u (WebMotion.ofWeb 0 1 1)) = -2 := by
      rw [WebMotion.shiftBy_nrm, Ten.form_eq, WebMotion.xpart_ofWeb, WebMotion.level_ofWeb,
        WebMotion.frame_ofWeb, q8_zero_loc]
      norm_num
    refine ⟨hn, ?_⟩
    rw [WebMotion.shiftBy, WebMotion.level_ofWeb, WebMotion.frame_ofWeb,
      WebMotion.xpart_ofWeb, WebMotion.level_ofWeb, WebMotion.frame_ofWeb,
      pair8_zero_left_loc, add_zero, one_mul]
    ring
  · simpa [Function.iterate_succ_apply'] using fib_boost_steps_chk

/-- Explicit `q8 = 4` `E_8` vector `![1, 1, 0, 0, 0, 0, 0, 0]` (`gcd = 1`) used in `M2 = 4, 8`. -/
def x_h2 : Fin 8 → ℤ := ![1, 1, 0, 0, 0, 0, 0, 0]

/-- Exact coordinate gcd of `v : Fin 10 → ℤ` (a `W(C10)`-invariant). -/
def gcdCoords10 (v : Fin 10 → ℤ) : ℕ :=
  Finset.univ.gcd fun i : Fin 10 => (v i).natAbs

/-- Finite sequence of `Ten.mirror` reflections (`W(C10)` action). -/
def applyMirrors10 (ms : List (Fin 10)) (v : Fin 10 → ℤ) : Fin 10 → ℤ :=
  ms.foldr Ten.mirror v

/-- Set of norm-`2` vectors in `Fin 10 → ℤ` orthogonal to `v`. -/
def orthNorm2Set (v : Fin 10 → ℤ) : Set (Fin 10 → ℤ) :=
  {w : Fin 10 → ℤ | Ten.nrm w = 2 ∧ Ten.form v w = 0}

private lemma mirror_invol (i : Fin 10) (v : Fin 10 → ℤ) :
    Ten.mirror i (Ten.mirror i v) = v :=
  Ten.mirror_mirror i v

private lemma mirror_injective (i : Fin 10) : Function.Injective (Ten.mirror i) :=
  Function.LeftInverse.injective (mirror_invol i)

private lemma nrm_mirror (i : Fin 10) (v : Fin 10 → ℤ) : Ten.nrm (Ten.mirror i v) = Ten.nrm v :=
  Ten.mirror_form i v v

private lemma form_mirror (i : Fin 10) (u v : Fin 10 → ℤ) :
    Ten.form (Ten.mirror i u) (Ten.mirror i v) = Ten.form u v :=
  Ten.mirror_form i u v

private lemma gcdCoords10_mirror (i : Fin 10) (v : Fin 10 → ℤ) :
    gcdCoords10 (Ten.mirror i v) = gcdCoords10 v := by
  have hdvd : ∀ (x : Fin 10 → ℤ) (d : ℕ),
      (∀ k : Fin 10, (d : ℤ) ∣ x k) → ∀ j : Fin 10, (d : ℤ) ∣ Ten.mirror i x j := by
    intro x d hx j
    have hmir : Ten.mirror i x j = x j - (Ten.C10 *ᵥ x) i * (Pi.single i (1 : ℤ) : Fin 10 → ℤ) j := by
      simp only [Ten.mirror, Physics.E8.Storeys.refl, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [hmir]
    by_cases hji : j = i
    · subst hji
      have hrow : (Ten.C10 *ᵥ x) j = ∑ k : Fin 10, Ten.C10 j k * x k := rfl
      rw [Pi.single_eq_same, mul_one]
      refine dvd_sub (hx j) ?_
      rw [hrow]
      exact Finset.dvd_sum fun k _ => dvd_mul_of_dvd_right (hx k) _
    · rw [Pi.single_eq_of_ne hji, mul_zero, sub_zero]
      exact hx j
  apply Nat.dvd_antisymm
  · unfold gcdCoords10
    rw [Finset.dvd_gcd_iff]
    intro j _
    rw [← Int.natCast_dvd]
    have hx : ∀ k : Fin 10, (gcdCoords10 (Ten.mirror i v) : ℤ) ∣ Ten.mirror i v k := fun k => by
      rw [Int.natCast_dvd]
      exact Finset.gcd_dvd (Finset.mem_univ k)
    have hback := hdvd (Ten.mirror i v) (gcdCoords10 (Ten.mirror i v)) hx j
    rwa [mirror_invol] at hback
  · unfold gcdCoords10
    rw [Finset.dvd_gcd_iff]
    intro j _
    rw [← Int.natCast_dvd]
    have hx : ∀ k : Fin 10, (gcdCoords10 v : ℤ) ∣ v k := fun k => by
      rw [Int.natCast_dvd]
      exact Finset.gcd_dvd (Finset.mem_univ k)
    exact hdvd v (gcdCoords10 v) hx j

private lemma gcdCoords10_applyMirrors (ms : List (Fin 10)) (v : Fin 10 → ℤ) :
    gcdCoords10 (applyMirrors10 ms v) = gcdCoords10 v := by
  induction ms with
  | nil => rfl
  | cons i rest ih =>
    change gcdCoords10 (Ten.mirror i (applyMirrors10 rest v)) = gcdCoords10 v
    rw [gcdCoords10_mirror, ih]

private lemma orthNorm2Set_mirror_eq (i : Fin 10) (v : Fin 10 → ℤ) :
    Ten.mirror i '' orthNorm2Set v = orthNorm2Set (Ten.mirror i v) := by
  ext w
  simp only [Set.mem_image, orthNorm2Set, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨u, ⟨hu2, hu0⟩, rfl⟩
    exact ⟨by rw [nrm_mirror, hu2], by rw [form_mirror, hu0]⟩
  · intro ⟨hw2, hw0⟩
    refine ⟨Ten.mirror i w, ⟨by rw [nrm_mirror, hw2], ?_⟩, mirror_invol i w⟩
    have := form_mirror i (Ten.mirror i v) w
    rw [mirror_invol] at this
    rw [this, hw0]

private lemma orthNorm2Set_ncard_applyMirrors (ms : List (Fin 10)) (v : Fin 10 → ℤ) :
    (orthNorm2Set (applyMirrors10 ms v)).ncard = (orthNorm2Set v).ncard := by
  induction ms with
  | nil => rfl
  | cons i rest ih =>
    change (orthNorm2Set (Ten.mirror i (applyMirrors10 rest v))).ncard = (orthNorm2Set v).ncard
    rw [← orthNorm2Set_mirror_eq, Set.ncard_image_of_injective _ (mirror_injective i), ih]

private lemma orthNorm2_cauchy_schwarz (x : Fin 8 → ℤ) (L f M2 : ℤ)
    (hnrm : Ten.nrm (WebMotion.ofWeb x L f) = -M2)
    (w : Fin 10 → ℤ) (hw2 : Ten.nrm w = 2)
    (horth : Ten.form (WebMotion.ofWeb x L f) w = 0) :
    Ten.q8 (L • Ten.xpart w - Ten.level w • x) + M2 * Ten.level w ^ 2 = 2 * L ^ 2 := by
  set y := Ten.xpart w
  set M := Ten.level w
  set g := Ten.frame w
  have h2Lf : 2 * L * f = Ten.q8 x + M2 := by
    have := Ten.form_eq (WebMotion.ofWeb x L f)
    rw [WebMotion.xpart_ofWeb, WebMotion.level_ofWeb, WebMotion.frame_ofWeb] at this
    linarith
  have h2Mg : 2 * M * g = Ten.q8 y - 2 := by
    have := Ten.form_eq w
    linarith
  have horth' : WebMotion.pair8 x y - L * g - f * M = 0 := by
    have := WebMotion.form_bilin (WebMotion.ofWeb x L f) w
    rw [WebMotion.xpart_ofWeb, WebMotion.level_ofWeb, WebMotion.frame_ofWeb] at this
    linarith
  have hdiff : L • y - M • x = L • y + (-M) • x := by
    ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hdiff, pair8_linear_combo_self]
  have hpair : WebMotion.pair8 y x = L * g + f * M := by
    rw [WebMotion.pair8_symm]; linarith
  rw [hpair]
  linear_combination -L ^ 2 * h2Mg - M ^ 2 * h2Lf

private lemma x_h2_orth_e8_count :
    (Physics.Particles.StandardModelBase.e8Roots.filter fun y => decide (WebMotion.pair8 x_h2 y % 2 = 0)).length = 112 := by
  decide +kernel

private lemma m2_8_gcds :
    gcdCoords10 (WebMotion.ofWeb 0 1 4) = 1 ∧
    gcdCoords10 (WebMotion.ofWeb x_h2 2 3) = 1 ∧
    gcdCoords10 (WebMotion.ofWeb 0 2 2) = 2 := by
  decide +kernel

/-- **CRY-266 (`M2 = 8` three distinct `W(E_{10})` families):**
`(0, 1, 4)`, `(x_h2, 2, 3)` (`x_h2 = ![1,1,0,0,0,0,0,0]`, `q8 = 4`), and `(0, 2, 2)` all have
`nrm = -8` (`M2 = 8`), and are separated pairwise by the `W(C10)`-invariants `(gcdCoords10, (orthNorm2Set v).ncard)`:
`(1, 240)`, `(1, 112)`, `(2, 242)`, hence no finite `applyMirrors10` word connects any two of them. -/
theorem M2_8_three_families :
    let v1 := WebMotion.ofWeb 0 1 4
    let v2 := WebMotion.ofWeb x_h2 2 3
    let v3 := WebMotion.ofWeb 0 2 2
    Ten.nrm v1 = -8 ∧ Ten.nrm v2 = -8 ∧ Ten.nrm v3 = -8 ∧
    gcdCoords10 v1 = 1 ∧ gcdCoords10 v2 = 1 ∧ gcdCoords10 v3 = 2 ∧
    (orthNorm2Set v1).ncard = 240 ∧ (orthNorm2Set v2).ncard = 112 ∧ (orthNorm2Set v3).ncard = 242 ∧
    (∀ ms : List (Fin 10),
      applyMirrors10 ms v1 ≠ v2 ∧ applyMirrors10 ms v1 ≠ v3 ∧ applyMirrors10 ms v2 ≠ v3) := by
  let v1 := WebMotion.ofWeb 0 1 4
  let v2 := WebMotion.ofWeb x_h2 2 3
  let v3 := WebMotion.ofWeb 0 2 2
  have hn1 : Ten.nrm v1 = -8 := by decide
  have hn2 : Ten.nrm v2 = -8 := by decide
  have hn3 : Ten.nrm v3 = -8 := by decide
  have hc1 : (orthNorm2Set v1).ncard = 240 := by
    have hset : orthNorm2Set v1 = (fun y => WebMotion.ofWeb y 0 0) '' (Physics.Particles.StandardModelBase.e8Roots.toFinset : Set (Fin 8 → ℤ)) := by
      ext w
      simp only [orthNorm2Set, Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe,
        List.mem_toFinset, mem_e8Roots_iff_q8_eq_two]
      constructor
      · rintro ⟨hw2, horth⟩
        have hcs := orthNorm2_cauchy_schwarz 0 1 4 8 hn1 w hw2 horth
        have hM0 : Ten.level w = 0 := by
          have hnn := ten_q8_nonneg ((1 : ℤ) • Ten.xpart w - Ten.level w • 0)
          have hlt : -1 < Ten.level w ∧ Ten.level w < 1 := ⟨by nlinarith, by nlinarith⟩
          omega
        have hq2 : Ten.q8 (Ten.xpart w) = 2 := by
          rw [Ten.form_eq, hM0, mul_zero, zero_mul, sub_zero] at hw2
          exact hw2
        have hg0 : Ten.frame w = 0 := by
          have := WebMotion.form_bilin v1 w
          rw [WebMotion.xpart_ofWeb, WebMotion.level_ofWeb, WebMotion.frame_ofWeb,
            pair8_zero_left_loc, hM0] at this
          linarith
        refine ⟨Ten.xpart w, hq2, ?_⟩
        have h := WebMotion.ofWeb_inv w
        rwa [hM0, hg0] at h
      · rintro ⟨y, hy2, rfl⟩
        refine ⟨?_, ?_⟩
        · rw [Ten.form_eq, WebMotion.xpart_ofWeb, WebMotion.level_ofWeb, WebMotion.frame_ofWeb, hy2]
          ring
        · rw [WebMotion.form_bilin, WebMotion.xpart_ofWeb, WebMotion.xpart_ofWeb,
            WebMotion.level_ofWeb, WebMotion.level_ofWeb, WebMotion.frame_ofWeb, WebMotion.frame_ofWeb,
            pair8_zero_left_loc]
          ring
    have hinj : Function.Injective (fun y : Fin 8 → ℤ => WebMotion.ofWeb y 0 0) := by
      intro a b h
      have := congrArg Ten.xpart h
      simpa [WebMotion.xpart_ofWeb] using this
    rw [hset, Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset,
      List.toFinset_card_of_nodup Physics.Particles.StandardModelBase.e8Roots_nodup, Physics.Particles.StandardModelBase.e8Roots_length]
  have hc2 : (orthNorm2Set v2).ncard = 112 := by
    let L2 := Physics.Particles.StandardModelBase.e8Roots.filter fun y => decide (WebMotion.pair8 x_h2 y % 2 = 0)
    have hL2_nd : L2.Nodup := Physics.Particles.StandardModelBase.e8Roots_nodup.filter _
    have hL2_len : L2.length = 112 := x_h2_orth_e8_count
    have hset : orthNorm2Set v2 = (fun y => WebMotion.ofWeb y 0 (WebMotion.pair8 x_h2 y / 2)) '' (L2.toFinset : Set (Fin 8 → ℤ)) := by
      ext w
      simp only [orthNorm2Set, Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe,
        List.mem_toFinset, L2, List.mem_filter, mem_e8Roots_iff_q8_eq_two, decide_eq_true_eq]
      constructor
      · rintro ⟨hw2, horth⟩
        have hcs := orthNorm2_cauchy_schwarz x_h2 2 3 8 hn2 w hw2 horth
        have hM_bound : Ten.level w ^ 2 ≤ 1 := by
          have hnn := ten_q8_nonneg ((2 : ℤ) • Ten.xpart w - Ten.level w • x_h2)
          nlinarith
        have hM_cases : Ten.level w = 0 ∨ Ten.level w = 1 ∨ Ten.level w = -1 := by
          have h1 : -1 ≤ Ten.level w ∧ Ten.level w ≤ 1 := ⟨by nlinarith, by nlinarith⟩
          omega
        rcases hM_cases with hM0 | hM1 | hMm1
        · have hq2 : Ten.q8 (Ten.xpart w) = 2 := by
            rw [Ten.form_eq, hM0, mul_zero, zero_mul, sub_zero] at hw2
            exact hw2
          have hpair : WebMotion.pair8 x_h2 (Ten.xpart w) = 2 * Ten.frame w := by
            have := WebMotion.form_bilin v2 w
            rw [WebMotion.xpart_ofWeb, WebMotion.level_ofWeb, WebMotion.frame_ofWeb, hM0] at this
            linarith
          have hmod : WebMotion.pair8 x_h2 (Ten.xpart w) % 2 = 0 := by omega
          have hdiv : WebMotion.pair8 x_h2 (Ten.xpart w) / 2 = Ten.frame w := by omega
          refine ⟨Ten.xpart w, ⟨hq2, hmod⟩, ?_⟩
          have h := WebMotion.ofWeb_inv w
          rwa [hM0, ← hdiv] at h
        · have hq0 : Ten.q8 ((2 : ℤ) • Ten.xpart w - (1 : ℤ) • x_h2) = 0 := by
            have hnn := ten_q8_nonneg ((2 : ℤ) • Ten.xpart w - Ten.level w • x_h2)
            rw [hM1] at hcs hnn
            linarith
          have heq0 := Ten.q8_eq_zero hq0
          have h0 := congrFun heq0 0
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, x_h2,
            Matrix.cons_val_zero] at h0
          omega
        · have hq0 : Ten.q8 ((2 : ℤ) • Ten.xpart w - (-1 : ℤ) • x_h2) = 0 := by
            have hnn := ten_q8_nonneg ((2 : ℤ) • Ten.xpart w - Ten.level w • x_h2)
            rw [hMm1] at hcs hnn
            linarith
          have heq0 := Ten.q8_eq_zero hq0
          have h0 := congrFun heq0 0
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, x_h2,
            Matrix.cons_val_zero] at h0
          omega
      · rintro ⟨y, ⟨hy2, hmod⟩, rfl⟩
        refine ⟨?_, ?_⟩
        · rw [Ten.form_eq, WebMotion.xpart_ofWeb, WebMotion.level_ofWeb, WebMotion.frame_ofWeb, hy2]
          ring
        · rw [WebMotion.form_bilin, WebMotion.xpart_ofWeb, WebMotion.xpart_ofWeb,
            WebMotion.level_ofWeb, WebMotion.level_ofWeb, WebMotion.frame_ofWeb, WebMotion.frame_ofWeb]
          omega
    have hinj : Function.Injective (fun y : Fin 8 → ℤ => WebMotion.ofWeb y 0 (WebMotion.pair8 x_h2 y / 2)) := by
      intro a b h
      have := congrArg Ten.xpart h
      simpa [WebMotion.xpart_ofWeb] using this
    rw [hset, Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset,
      List.toFinset_card_of_nodup hL2_nd, hL2_len]
  have hc3 : (orthNorm2Set v3).ncard = 242 := by
    let p1 : Fin 10 → ℤ := WebMotion.ofWeb 0 1 (-1)
    let pm1 : Fin 10 → ℤ := WebMotion.ofWeb 0 (-1) 1
    let S0 : Set (Fin 10 → ℤ) :=
      (fun y => WebMotion.ofWeb y 0 0) '' (Physics.Particles.StandardModelBase.e8Roots.toFinset : Set (Fin 8 → ℤ))
    have hS0_card : S0.ncard = 240 := by
      have hinj : Function.Injective (fun y : Fin 8 → ℤ => WebMotion.ofWeb y 0 0) := by
        intro a b h; have := congrArg Ten.xpart h; simpa [WebMotion.xpart_ofWeb] using this
      rw [Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset,
        List.toFinset_card_of_nodup Physics.Particles.StandardModelBase.e8Roots_nodup, Physics.Particles.StandardModelBase.e8Roots_length]
    have hS0_fin : S0.Finite :=
      ((Physics.Particles.StandardModelBase.e8Roots.toFinset.finite_toSet)).image _
    have hset : orthNorm2Set v3 = insert p1 (insert pm1 S0) := by
      ext w
      simp only [orthNorm2Set, Set.mem_ofPred_eq, Set.mem_insert_iff, S0, Set.mem_image,
        Finset.mem_coe, List.mem_toFinset, mem_e8Roots_iff_q8_eq_two]
      constructor
      · rintro ⟨hw2, horth⟩
        have hcs := orthNorm2_cauchy_schwarz 0 2 2 8 hn3 w hw2 horth
        have hM_bound : Ten.level w ^ 2 ≤ 1 := by
          have hnn := ten_q8_nonneg ((2 : ℤ) • Ten.xpart w - Ten.level w • 0)
          nlinarith
        have hM_cases : Ten.level w = 0 ∨ Ten.level w = 1 ∨ Ten.level w = -1 := by
          have h1 : -1 ≤ Ten.level w ∧ Ten.level w ≤ 1 := ⟨by nlinarith, by nlinarith⟩
          omega
        rcases hM_cases with hM0 | hM1 | hMm1
        · right; right
          have hq2 : Ten.q8 (Ten.xpart w) = 2 := by
            rw [Ten.form_eq, hM0, mul_zero, zero_mul, sub_zero] at hw2; exact hw2
          have hg0 : Ten.frame w = 0 := by
            have := WebMotion.form_bilin v3 w
            rw [WebMotion.xpart_ofWeb, WebMotion.level_ofWeb, WebMotion.frame_ofWeb,
              pair8_zero_left_loc, hM0] at this
            linarith
          refine ⟨Ten.xpart w, hq2, ?_⟩
          have h := WebMotion.ofWeb_inv w
          rwa [hM0, hg0] at h
        · left
          have hq0 : Ten.q8 ((2 : ℤ) • Ten.xpart w - (1 : ℤ) • 0) = 0 := by
            have hnn := ten_q8_nonneg ((2 : ℤ) • Ten.xpart w - Ten.level w • 0)
            rw [hM1] at hcs hnn
            linarith
          have hx0 : Ten.xpart w = 0 := by
            have := Ten.q8_eq_zero hq0
            ext i; have hi := congrFun this i
            simp at hi
            omega
          have hf0 : Ten.frame w = -1 := by
            rw [Ten.form_eq, hx0, q8_zero_loc, hM1] at hw2; linarith
          exact (WebMotion.ofWeb_inv w).symm.trans (by rw [hx0, hM1, hf0])
        · right; left
          have hq0 : Ten.q8 ((2 : ℤ) • Ten.xpart w - (-1 : ℤ) • 0) = 0 := by
            have hnn := ten_q8_nonneg ((2 : ℤ) • Ten.xpart w - Ten.level w • 0)
            rw [hMm1] at hcs hnn
            linarith
          have hx0 : Ten.xpart w = 0 := by
            have := Ten.q8_eq_zero hq0
            ext i; have hi := congrFun this i
            simp at hi
            omega
          have hf0 : Ten.frame w = 1 := by
            rw [Ten.form_eq, hx0, q8_zero_loc, hMm1] at hw2; linarith
          exact (WebMotion.ofWeb_inv w).symm.trans (by rw [hx0, hMm1, hf0])
      · rintro (rfl | rfl | ⟨y, hy2, rfl⟩)
        · exact ⟨by rw [Ten.form_eq, WebMotion.xpart_ofWeb, WebMotion.level_ofWeb, WebMotion.frame_ofWeb, q8_zero_loc]; ring,
            by rw [WebMotion.form_bilin, WebMotion.xpart_ofWeb, WebMotion.xpart_ofWeb,
                 WebMotion.level_ofWeb, WebMotion.level_ofWeb, WebMotion.frame_ofWeb,
                 WebMotion.frame_ofWeb, pair8_zero_left_loc]; ring⟩
        · exact ⟨by rw [Ten.form_eq, WebMotion.xpart_ofWeb, WebMotion.level_ofWeb, WebMotion.frame_ofWeb, q8_zero_loc]; ring,
            by rw [WebMotion.form_bilin, WebMotion.xpart_ofWeb, WebMotion.xpart_ofWeb,
                 WebMotion.level_ofWeb, WebMotion.level_ofWeb, WebMotion.frame_ofWeb,
                 WebMotion.frame_ofWeb, pair8_zero_left_loc]; ring⟩
        · refine ⟨?_, ?_⟩
          · rw [Ten.form_eq, WebMotion.xpart_ofWeb, WebMotion.level_ofWeb, WebMotion.frame_ofWeb, hy2]; ring
          · rw [WebMotion.form_bilin, WebMotion.xpart_ofWeb, WebMotion.xpart_ofWeb,
              WebMotion.level_ofWeb, WebMotion.level_ofWeb, WebMotion.frame_ofWeb, WebMotion.frame_ofWeb,
              pair8_zero_left_loc]
            ring
    have hp1_not_S0 : p1 ∉ S0 := by
      rintro ⟨y, _, hy⟩
      have := congrArg Ten.level hy
      simp [p1, WebMotion.level_ofWeb] at this
    have hpm1_not_S0 : pm1 ∉ S0 := by
      rintro ⟨y, _, hy⟩
      have := congrArg Ten.level hy
      simp [pm1, WebMotion.level_ofWeb] at this
    have hp1_ne : p1 ≠ pm1 := by
      intro h; have := congrArg Ten.level h; simp [p1, pm1, WebMotion.level_ofWeb] at this
    have hp1_not_ins : p1 ∉ insert pm1 S0 := by
      simp [hp1_ne, hp1_not_S0]
    rw [hset, Set.ncard_insert_of_notMem hp1_not_ins (hS0_fin.insert pm1),
      Set.ncard_insert_of_notMem hpm1_not_S0 hS0_fin, hS0_card]
  refine ⟨hn1, hn2, hn3, m2_8_gcds.1, m2_8_gcds.2.1, m2_8_gcds.2.2, hc1, hc2, hc3, ?_⟩
  intro ms
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have := congrArg (fun x => (orthNorm2Set x).ncard) h
    rw [orthNorm2Set_ncard_applyMirrors, hc1, hc2] at this
    omega
  · intro h
    have := congrArg gcdCoords10 h
    rw [gcdCoords10_applyMirrors, m2_8_gcds.1, m2_8_gcds.2.2] at this
    omega
  · intro h
    have := congrArg gcdCoords10 h
    rw [gcdCoords10_applyMirrors, m2_8_gcds.2.1, m2_8_gcds.2.2] at this
    omega

/-! ### §A3. `CRY-267`: Round a Place (`2 - d/2 - q` and `s_10` Tilt) -/

/-- **CRY-267 (Round a place, `2 - d/2 - q` linear separation, and `s_10` `2/r` tilt norm):**
1. Stack front `(a, m)` pairs with `place x` via `pair8 a x - m` (`= -1 ↔ m = 1 + pair8 a x`).
2. `nrm (place x - place y) = q8 (x - y)` (nonneg, `0 ↔ x = y`) and `nrm (place x + place y) = 8 - q8 (x - y)`.
3. Body `ofWeb x 1 (q8 x / 2 - 1 + q)` pairs with `place y` via `2 * form = 4 - q8 (x - y) - 2 * q` (zero `q * d` cross term).
4. `Ten.mirror 9 (place x) = ofWeb x (q8 x / 2 - 1) 1`, giving rational tilt norm `4 * d / (d - 2)^2` (`= 3/2` at `d = 6`). -/
theorem CRY267_round_a_place :
    (∀ x a : Fin 8 → ℤ, ∀ m : ℤ,
      Ten.form (PlaceIsARoot.place x) (WebMotion.ofWeb a 0 m) = WebMotion.pair8 a x - m ∧
      (Ten.form (PlaceIsARoot.place x) (WebMotion.ofWeb a 0 m) = -1 ↔ m = 1 + WebMotion.pair8 a x)) ∧
    (∀ x y : Fin 8 → ℤ,
      Ten.nrm (PlaceIsARoot.place x - PlaceIsARoot.place y) = Ten.q8 (x - y) ∧
      0 ≤ Ten.nrm (PlaceIsARoot.place x - PlaceIsARoot.place y) ∧
      (Ten.nrm (PlaceIsARoot.place x - PlaceIsARoot.place y) = 0 ↔ x = y) ∧
      Ten.nrm (PlaceIsARoot.place x + PlaceIsARoot.place y) = 8 - Ten.q8 (x - y)) ∧
    (∀ x y : Fin 8 → ℤ, ∀ q : ℤ,
      2 * Ten.form (WebMotion.ofWeb x 1 (Ten.q8 x / 2 - 1 + q)) (PlaceIsARoot.place y) =
        4 - Ten.q8 (x - y) - 2 * q) ∧
    (∀ x : Fin 8 → ℤ,
      Ten.mirror 9 (PlaceIsARoot.place x) = WebMotion.ofWeb x (Ten.q8 x / 2 - 1) 1) ∧
    (∀ d : ℤ, 4 ≤ d → 2 ∣ d →
      ((d : ℚ) / (((((d / 2 : ℤ) : ℚ) - 1) ^ 2))) = 4 * (d : ℚ) / (((d : ℚ) - 2) ^ 2)) ∧
    ((4 * (6 : ℚ) / (((6 : ℚ) - 2) ^ 2)) = 3 / 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, by norm_num⟩
  · intro x a m
    have h1 : Ten.form (PlaceIsARoot.place x) (WebMotion.ofWeb a 0 m) = WebMotion.pair8 a x - m := by
      rw [ofWeb_eq_mk, PlaceIsARoot.place_pairs_stack, pair8_eq_placePair]
    exact ⟨h1, by rw [h1]; constructor <;> intro h <;> omega⟩
  · intro x y
    have hpx : Ten.nrm (PlaceIsARoot.place x) = 2 := by
      simpa [WebMotion.M2] using WebMotion.M2_root (PlaceIsARoot.place_isRoot x)
    have hpy : Ten.nrm (PlaceIsARoot.place y) = 2 := by
      simpa [WebMotion.M2] using WebMotion.M2_root (PlaceIsARoot.place_isRoot y)
    have hfp : Ten.form (PlaceIsARoot.place x) (PlaceIsARoot.place y) = 2 - PlaceIsARoot.hh (x - y) :=
      PlaceIsARoot.place_pair_formula x y
    have hqhh := q8_eq_two_mul_hh (x - y)
    have hsub : PlaceIsARoot.place x - PlaceIsARoot.place y =
        PlaceIsARoot.place x + (-PlaceIsARoot.place y) := sub_eq_add_neg _ _
    have hneg_n : Ten.nrm (-PlaceIsARoot.place y) = 2 := by
      simpa [WebMotion.M2] using
        WebMotion.M2_root (IsRoot.neg Ten.C10_diag (PlaceIsARoot.place_isRoot y))
    have hneg_f : Ten.form (PlaceIsARoot.place x) (-PlaceIsARoot.place y) =
        -Ten.form (PlaceIsARoot.place x) (PlaceIsARoot.place y) := by
      rw [WebMotion.form_bilin, WebMotion.form_bilin, xpart_neg_loc,
        level_neg_loc, frame_neg_loc, pair8_neg_right_loc]
      ring
    have hd : Ten.nrm (PlaceIsARoot.place x - PlaceIsARoot.place y) = Ten.q8 (x - y) := by
      rw [hsub, WebMotion.nrm_add, hpx, hneg_n, hneg_f, hfp]
      linarith
    have hs : Ten.nrm (PlaceIsARoot.place x + PlaceIsARoot.place y) = 8 - Ten.q8 (x - y) := by
      rw [WebMotion.nrm_add, hpx, hpy, hfp]
      linarith
    refine ⟨hd, ?_, ?_, hs⟩
    · rw [hd]; exact Ten.q8_nonneg _
    · rw [hd]; constructor
      · intro h; exact sub_eq_zero.mp (Ten.q8_eq_zero h)
      · intro h; subst h; simp [q8_zero_loc]
  · intro x y q
    have hqh : Ten.q8 x / 2 = PlaceIsARoot.hh x := by
      have := q8_eq_two_mul_hh x; omega
    have hpl : PlaceIsARoot.place y = WebMotion.ofWeb y 1 (PlaceIsARoot.hh y - 1) := by
      rw [PlaceIsARoot.place, ofWeb_eq_mk]
    have hqhh := q8_eq_two_mul_hh (x - y)
    have hhh_sub := PlaceIsARoot.hh_sub x y
    rw [hpl, WebMotion.form_bilin, WebMotion.xpart_ofWeb, WebMotion.xpart_ofWeb,
      WebMotion.level_ofWeb, WebMotion.level_ofWeb, WebMotion.frame_ofWeb, WebMotion.frame_ofWeb,
      hqh, pair8_eq_placePair]
    linarith
  · intro x
    have hm := Ten.mirror_nine (PlaceIsARoot.place x)
    have hqh : Ten.q8 x / 2 = PlaceIsARoot.hh x := by
      have := q8_eq_two_mul_hh x; omega
    rw [← WebMotion.ofWeb_inv (Ten.mirror 9 (PlaceIsARoot.place x)),
      hm.1, hm.2.1, hm.2.2, PlaceIsARoot.xpart_place, PlaceIsARoot.level_place,
      PlaceIsARoot.frame_place, hqh]
  · rintro d _ ⟨k, rfl⟩
    have hk2 : 2 ≤ k := by omega
    have hdiv : (((2 * k / 2 : ℤ) : ℚ) - 1) = (k : ℚ) - 1 := by
      have hk : (2 * k) / 2 = k := by omega
      rw [hk]
    rw [hdiv]
    push_cast
    have hk1 : (k : ℚ) - 1 ≠ 0 := by
      have : (2 : ℚ) ≤ k := by exact_mod_cast hk2
      linarith
    field_simp
    ring

/-! ### §A4. `CRY-268`: Tenth Mirror, Leave-One-Out `9x9` Minors, Tilted Stack, and Focus Counts -/

private def c10P0 : Matrix (Fin 9) (Fin 9) ℤ := !![1, 0, 0, 0, 0, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0, 0, 0, 0; 1, 1, 2, 0, 0, 0, 0, 0, 0; 1, 1, 2, 2, 0, 0, 0, 0, 0; 1, 1, 2, 2, 2, 0, 0, 0, 0; 1, 1, 2, 2, 2, 2, 0, 0, 0; 1, 1, 2, 2, 2, 2, 2, 0, 0; 1, 1, 2, 2, 2, 2, 2, 2, 0; 1, 1, 2, 2, 2, 2, 2, 2, 2]
private def c10Q0 : Matrix (Fin 9) (Fin 9) ℤ := !![2, 0, -1, 0, 0, 0, 0, 0, 0; 0, 2, -1, 0, 0, 0, 0, 0, 0; 0, 0, 2, -2, 0, 0, 0, 0, 0; 0, 0, 0, 2, -2, 0, 0, 0, 0; 0, 0, 0, 0, 2, -2, 0, 0, 0; 0, 0, 0, 0, 0, 2, -2, 0, 0; 0, 0, 0, 0, 0, 0, 2, -2, 0; 0, 0, 0, 0, 0, 0, 0, 2, -2; 0, 0, 0, 0, 0, 0, 0, 0, 2]
private def c10P1 : Matrix (Fin 9) (Fin 9) ℤ := !![1, 0, 0, 0, 0, 0, 0, 0, 0; 1, 2, 0, 0, 0, 0, 0, 0, 0; 1, 2, 3, 0, 0, 0, 0, 0, 0; 1, 2, 3, 4, 0, 0, 0, 0, 0; 1, 2, 3, 4, 5, 0, 0, 0, 0; 1, 2, 3, 4, 5, 6, 0, 0, 0; 1, 2, 3, 4, 5, 6, 7, 0, 0; 1, 2, 3, 4, 5, 6, 7, 8, 0; 1, 2, 3, 4, 5, 6, 7, 8, 9]
private def c10Q1 : Matrix (Fin 9) (Fin 9) ℤ := !![2, -1, 0, 0, 0, 0, 0, 0, 0; 0, 3, -2, 0, 0, 0, 0, 0, 0; 0, 0, 4, -3, 0, 0, 0, 0, 0; 0, 0, 0, 5, -4, 0, 0, 0, 0; 0, 0, 0, 0, 6, -5, 0, 0, 0; 0, 0, 0, 0, 0, 7, -6, 0, 0; 0, 0, 0, 0, 0, 0, 8, -7, 0; 0, 0, 0, 0, 0, 0, 0, 9, -8; 0, 0, 0, 0, 0, 0, 0, 0, 10]
private def c10P2 : Matrix (Fin 9) (Fin 9) ℤ := !![1, 0, 0, 0, 0, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0, 0, 0, 0; 0, 1, 2, 0, 0, 0, 0, 0, 0; 0, 1, 2, 3, 0, 0, 0, 0, 0; 0, 1, 2, 3, 4, 0, 0, 0, 0; 0, 1, 2, 3, 4, 5, 0, 0, 0; 0, 1, 2, 3, 4, 5, 6, 0, 0; 0, 1, 2, 3, 4, 5, 6, 7, 0; 0, 1, 2, 3, 4, 5, 6, 7, 8]
private def c10Q2 : Matrix (Fin 9) (Fin 9) ℤ := !![2, 0, 0, 0, 0, 0, 0, 0, 0; 0, 2, -1, 0, 0, 0, 0, 0, 0; 0, 0, 3, -2, 0, 0, 0, 0, 0; 0, 0, 0, 4, -3, 0, 0, 0, 0; 0, 0, 0, 0, 5, -4, 0, 0, 0; 0, 0, 0, 0, 0, 6, -5, 0, 0; 0, 0, 0, 0, 0, 0, 7, -6, 0; 0, 0, 0, 0, 0, 0, 0, 8, -7; 0, 0, 0, 0, 0, 0, 0, 0, 9]
private def c10P3 : Matrix (Fin 9) (Fin 9) ℤ := !![1, 0, 0, 0, 0, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0, 0, 0, 0; 1, 0, 2, 0, 0, 0, 0, 0, 0; 0, 0, 0, 1, 0, 0, 0, 0, 0; 0, 0, 0, 1, 2, 0, 0, 0, 0; 0, 0, 0, 1, 2, 3, 0, 0, 0; 0, 0, 0, 1, 2, 3, 4, 0, 0; 0, 0, 0, 1, 2, 3, 4, 5, 0; 0, 0, 0, 1, 2, 3, 4, 5, 6]
private def c10Q3 : Matrix (Fin 9) (Fin 9) ℤ := !![2, 0, -1, 0, 0, 0, 0, 0, 0; 0, 2, 0, 0, 0, 0, 0, 0, 0; 0, 0, 3, 0, 0, 0, 0, 0, 0; 0, 0, 0, 2, -1, 0, 0, 0, 0; 0, 0, 0, 0, 3, -2, 0, 0, 0; 0, 0, 0, 0, 0, 4, -3, 0, 0; 0, 0, 0, 0, 0, 0, 5, -4, 0; 0, 0, 0, 0, 0, 0, 0, 6, -5; 0, 0, 0, 0, 0, 0, 0, 0, 7]
private def c10P4 : Matrix (Fin 9) (Fin 9) ℤ := !![1, 0, 0, 0, 0, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0, 0, 0, 0; 1, 0, 2, 0, 0, 0, 0, 0, 0; 2, 3, 4, 6, 0, 0, 0, 0, 0; 0, 0, 0, 0, 1, 0, 0, 0, 0; 0, 0, 0, 0, 1, 2, 0, 0, 0; 0, 0, 0, 0, 1, 2, 3, 0, 0; 0, 0, 0, 0, 1, 2, 3, 4, 0; 0, 0, 0, 0, 1, 2, 3, 4, 5]
private def c10Q4 : Matrix (Fin 9) (Fin 9) ℤ := !![2, 0, -1, 0, 0, 0, 0, 0, 0; 0, 2, 0, -1, 0, 0, 0, 0, 0; 0, 0, 3, -2, 0, 0, 0, 0, 0; 0, 0, 0, 5, 0, 0, 0, 0, 0; 0, 0, 0, 0, 2, -1, 0, 0, 0; 0, 0, 0, 0, 0, 3, -2, 0, 0; 0, 0, 0, 0, 0, 0, 4, -3, 0; 0, 0, 0, 0, 0, 0, 0, 5, -4; 0, 0, 0, 0, 0, 0, 0, 0, 6]
private def c10P5 : Matrix (Fin 9) (Fin 9) ℤ := !![1, 0, 0, 0, 0, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0, 0, 0, 0; 1, 0, 2, 0, 0, 0, 0, 0, 0; 2, 3, 4, 6, 0, 0, 0, 0, 0; 2, 3, 4, 6, 5, 0, 0, 0, 0; 0, 0, 0, 0, 0, 1, 0, 0, 0; 0, 0, 0, 0, 0, 1, 2, 0, 0; 0, 0, 0, 0, 0, 1, 2, 3, 0; 0, 0, 0, 0, 0, 1, 2, 3, 4]
private def c10Q5 : Matrix (Fin 9) (Fin 9) ℤ := !![2, 0, -1, 0, 0, 0, 0, 0, 0; 0, 2, 0, -1, 0, 0, 0, 0, 0; 0, 0, 3, -2, 0, 0, 0, 0, 0; 0, 0, 0, 5, -6, 0, 0, 0, 0; 0, 0, 0, 0, 4, 0, 0, 0, 0; 0, 0, 0, 0, 0, 2, -1, 0, 0; 0, 0, 0, 0, 0, 0, 3, -2, 0; 0, 0, 0, 0, 0, 0, 0, 4, -3; 0, 0, 0, 0, 0, 0, 0, 0, 5]
private def c10P6 : Matrix (Fin 9) (Fin 9) ℤ := !![1, 0, 0, 0, 0, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0, 0, 0, 0; 1, 0, 2, 0, 0, 0, 0, 0, 0; 2, 3, 4, 6, 0, 0, 0, 0, 0; 2, 3, 4, 6, 5, 0, 0, 0, 0; 2, 3, 4, 6, 5, 4, 0, 0, 0; 0, 0, 0, 0, 0, 0, 1, 0, 0; 0, 0, 0, 0, 0, 0, 1, 2, 0; 0, 0, 0, 0, 0, 0, 1, 2, 3]
private def c10Q6 : Matrix (Fin 9) (Fin 9) ℤ := !![2, 0, -1, 0, 0, 0, 0, 0, 0; 0, 2, 0, -1, 0, 0, 0, 0, 0; 0, 0, 3, -2, 0, 0, 0, 0, 0; 0, 0, 0, 5, -6, 0, 0, 0, 0; 0, 0, 0, 0, 4, -5, 0, 0, 0; 0, 0, 0, 0, 0, 3, 0, 0, 0; 0, 0, 0, 0, 0, 0, 2, -1, 0; 0, 0, 0, 0, 0, 0, 0, 3, -2; 0, 0, 0, 0, 0, 0, 0, 0, 4]
private def c10P7 : Matrix (Fin 9) (Fin 9) ℤ := !![1, 0, 0, 0, 0, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0, 0, 0, 0; 1, 0, 2, 0, 0, 0, 0, 0, 0; 2, 3, 4, 6, 0, 0, 0, 0, 0; 2, 3, 4, 6, 5, 0, 0, 0, 0; 2, 3, 4, 6, 5, 4, 0, 0, 0; 2, 3, 4, 6, 5, 4, 3, 0, 0; 0, 0, 0, 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 0, 0, 1, 2]
private def c10Q7 : Matrix (Fin 9) (Fin 9) ℤ := !![2, 0, -1, 0, 0, 0, 0, 0, 0; 0, 2, 0, -1, 0, 0, 0, 0, 0; 0, 0, 3, -2, 0, 0, 0, 0, 0; 0, 0, 0, 5, -6, 0, 0, 0, 0; 0, 0, 0, 0, 4, -5, 0, 0, 0; 0, 0, 0, 0, 0, 3, -4, 0, 0; 0, 0, 0, 0, 0, 0, 2, 0, 0; 0, 0, 0, 0, 0, 0, 0, 2, -1; 0, 0, 0, 0, 0, 0, 0, 0, 3]
private def c10P8 : Matrix (Fin 9) (Fin 9) ℤ := !![1, 0, 0, 0, 0, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0, 0, 0, 0; 1, 0, 2, 0, 0, 0, 0, 0, 0; 2, 3, 4, 6, 0, 0, 0, 0, 0; 2, 3, 4, 6, 5, 0, 0, 0, 0; 2, 3, 4, 6, 5, 4, 0, 0, 0; 2, 3, 4, 6, 5, 4, 3, 0, 0; 2, 3, 4, 6, 5, 4, 3, 2, 0; 0, 0, 0, 0, 0, 0, 0, 0, 1]
private def c10Q8 : Matrix (Fin 9) (Fin 9) ℤ := !![2, 0, -1, 0, 0, 0, 0, 0, 0; 0, 2, 0, -1, 0, 0, 0, 0, 0; 0, 0, 3, -2, 0, 0, 0, 0, 0; 0, 0, 0, 5, -6, 0, 0, 0, 0; 0, 0, 0, 0, 4, -5, 0, 0, 0; 0, 0, 0, 0, 0, 3, -4, 0, 0; 0, 0, 0, 0, 0, 0, 2, -3, 0; 0, 0, 0, 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 0, 0, 0, 2]

private def c10Minor (k : Fin 10) : Matrix (Fin 9) (Fin 9) ℤ :=
  Ten.C10.submatrix k.succAbove k.succAbove

private def isLoTri9 (M : Matrix (Fin 9) (Fin 9) ℤ) : Bool :=
  (List.finRange 9).all fun i =>
    (List.finRange 9).all fun j => !(decide (i < j)) || decide (M i j = 0)

private def isUpTri9 (M : Matrix (Fin 9) (Fin 9) ℤ) : Bool :=
  (List.finRange 9).all fun i =>
    (List.finRange 9).all fun j => !(decide (j < i)) || decide (M i j = 0)

private def diagProd9 (M : Matrix (Fin 9) (Fin 9) ℤ) : ℤ :=
  M 0 0 * M 1 1 * M 2 2 * M 3 3 * M 4 4 * M 5 5 * M 6 6 * M 7 7 * M 8 8

private lemma isLoTri9_spec (M : Matrix (Fin 9) (Fin 9) ℤ) (h : isLoTri9 M = true) :
    ∀ i j : Fin 9, i < j → M i j = 0 := by
  intro i j hij
  have h1 := List.all_eq_true.mp h i (List.mem_finRange i)
  have h2 := List.all_eq_true.mp h1 j (List.mem_finRange j)
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at h2
  rcases h2 with hnot | h0
  · exact absurd hij hnot
  · exact h0

private lemma isUpTri9_spec (M : Matrix (Fin 9) (Fin 9) ℤ) (h : isUpTri9 M = true) :
    ∀ i j : Fin 9, j < i → M i j = 0 := by
  intro i j hji
  have h1 := List.all_eq_true.mp h i (List.mem_finRange i)
  have h2 := List.all_eq_true.mp h1 j (List.mem_finRange j)
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at h2
  rcases h2 with hnot | h0
  · exact absurd hji hnot
  · exact h0

private lemma diagProd9_eq (M : Matrix (Fin 9) (Fin 9) ℤ) :
    (∏ i : Fin 9, M i i) = diagProd9 M := by
  rw [Fin.prod_univ_castSucc, Fin.prod_univ_eight]
  rfl

private lemma c10_minor_det_eq (k : Fin 10) (P Q : Matrix (Fin 9) (Fin 9) ℤ)
    (hPQ : Physics.SpaceTime.Core.matEqBool (P * c10Minor k) Q = true)
    (hlo : isLoTri9 P = true) (hup : isUpTri9 Q = true)
    (hpos : 0 < diagProd9 P) (d : ℤ) (hdiv : diagProd9 Q / diagProd9 P = d) :
    (c10Minor k).det = d := by
  have h1 := (det_of_tri_mul P (c10Minor k) Q
    (isLoTri9_spec P hlo) (isUpTri9_spec Q hup)
    (Physics.SpaceTime.Core.mat_eq_of_bool hPQ) (by rw [diagProd9_eq]; exact hpos)).1
  rw [diagProd9_eq, diagProd9_eq, hdiv] at h1
  exact h1

private lemma c10_minor_det_0 : (c10Minor 0).det = 4 :=
  c10_minor_det_eq 0 c10P0 c10Q0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) 4 (by decide +kernel)

private lemma c10_minor_det_1 : (c10Minor 1).det = 10 :=
  c10_minor_det_eq 1 c10P1 c10Q1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) 10 (by decide +kernel)

private lemma c10_minor_det_2 : (c10Minor 2).det = 18 :=
  c10_minor_det_eq 2 c10P2 c10Q2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) 18 (by decide +kernel)

private lemma c10_minor_det_3 : (c10Minor 3).det = 42 :=
  c10_minor_det_eq 3 c10P3 c10Q3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) 42 (by decide +kernel)

private lemma c10_minor_det_4 : (c10Minor 4).det = 30 :=
  c10_minor_det_eq 4 c10P4 c10Q4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) 30 (by decide +kernel)

private lemma c10_minor_det_5 : (c10Minor 5).det = 20 :=
  c10_minor_det_eq 5 c10P5 c10Q5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) 20 (by decide +kernel)

private lemma c10_minor_det_6 : (c10Minor 6).det = 12 :=
  c10_minor_det_eq 6 c10P6 c10Q6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) 12 (by decide +kernel)

private lemma c10_minor_det_7 : (c10Minor 7).det = 6 :=
  c10_minor_det_eq 7 c10P7 c10Q7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) 6 (by decide +kernel)

private lemma c10_minor_det_8 : (c10Minor 8).det = 2 :=
  c10_minor_det_eq 8 c10P8 c10Q8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) 2 (by decide +kernel)

private lemma c10_minor_9_eq : c10Minor 9 = Ten.C9 :=
  Physics.SpaceTime.Core.mat_eq_of_bool (by decide +kernel)

private lemma deltaV_eq_ofWeb : Ten.deltaV = WebMotion.ofWeb 0 0 1 := by
  decide

/-- **CRY-268 (`s_10` stack-swap, leave-one-out `9 x 9` dets, tilted stack, and focus counts):**
1. `Ten.mirror 9` swaps `L = 0 <-> f = 0`, fixing the `240` `L = f = 0` overlap.
2. Leave-one-out `9 x 9` principal minors of `C10` (`skip = 0..9`) have determinants
   `[4, 10, 18, 42, 30, 20, 12, 6, 2, 0]`, corresponding to ADE root counts
   `[144, 90, 74, 50, 50, 60, 84, 132, 242]` (`skip < 9`) vs affine `E_9` (`skip = 9`).
3. Tilted stack `u_x := refl10 (place x) deltaV` has `nrm u_x = 0`, `form u_x deltaV = -1`,
   and `iso x a := refl10 (place x) (ofWeb a 0 0)` is an isometric embedding `E_8 ↪ u_x^perp`.
4. `Roof.Blind n` (`n = 0..8`) has cardinality `[240, 126, 60, 30, 20, 12, 6, 2, 0]` and focus-pair symmetry `r ↔ -r`. -/
theorem CRY268_tenth_mirror_stack_and_focus :
    (∀ x : Fin 8 → ℤ, ∀ L f : ℤ, Ten.mirror 9 (WebMotion.ofWeb x L f) = WebMotion.ofWeb x f L) ∧
    (∀ skip : Fin 10, (Ten.C10.submatrix skip.succAbove skip.succAbove).det =
      (![4, 10, 18, 42, 30, 20, 12, 6, 2, 0] : Fin 10 → ℤ) skip) ∧
    (∀ x a b : Fin 8 → ℤ,
      let ux := refl10 (PlaceIsARoot.place x) Ten.deltaV
      let iso := fun z => refl10 (PlaceIsARoot.place x) (WebMotion.ofWeb z 0 0)
      ux = Ten.deltaV + PlaceIsARoot.place x ∧
      Ten.nrm ux = 0 ∧ Ten.form ux Ten.deltaV = -1 ∧
      Ten.nrm (iso a) = Ten.q8 a ∧ Ten.form (iso a) (iso b) = WebMotion.pair8 a b ∧
      Ten.form (iso a) ux = 0) ∧
    (∀ n : ℕ, n ≤ 8 →
      (Roof.Blind n).ncard = [240, 126, 60, 30, 20, 12, 6, 2, 0].getD n 0 ∧
      (∀ r : Fin 8 → ℤ, r ∈ Roof.Blind n ↔ -r ∈ Roof.Blind n)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x L f
    have hm := Ten.mirror_nine (WebMotion.ofWeb x L f)
    rw [← WebMotion.ofWeb_inv (Ten.mirror 9 (WebMotion.ofWeb x L f)),
      hm.1, hm.2.1, hm.2.2, WebMotion.xpart_ofWeb, WebMotion.level_ofWeb, WebMotion.frame_ofWeb]
  · intro skip
    fin_cases skip
    · exact c10_minor_det_0
    · exact c10_minor_det_1
    · exact c10_minor_det_2
    · exact c10_minor_det_3
    · exact c10_minor_det_4
    · exact c10_minor_det_5
    · exact c10_minor_det_6
    · exact c10_minor_det_7
    · exact c10_minor_det_8
    · change (c10Minor 9).det = 0
      rw [c10_minor_9_eq]
      exact Ten.det_C9.2
  · intro x a b
    have hd0 : Ten.deltaV = WebMotion.ofWeb 0 0 1 := deltaV_eq_ofWeb
    have hpx_d0 : Ten.form Ten.deltaV (PlaceIsARoot.place x) = -1 := by
      rw [hd0, WebMotion.form_bilin, WebMotion.xpart_ofWeb, WebMotion.level_ofWeb,
        WebMotion.frame_ofWeb, PlaceIsARoot.xpart_place, PlaceIsARoot.level_place,
        pair8_zero_left_loc]
      ring
    have hux_eq : refl10 (PlaceIsARoot.place x) Ten.deltaV = Ten.deltaV + PlaceIsARoot.place x := by
      unfold refl10; rw [hpx_d0]; ext i; simp
    have hp2 : Ten.nrm (PlaceIsARoot.place x) = 2 := by
      simpa [WebMotion.M2] using WebMotion.M2_root (PlaceIsARoot.place_isRoot x)
    have hd2 : Ten.nrm Ten.deltaV = 0 := by
      rw [hd0, Ten.form_eq, WebMotion.xpart_ofWeb, WebMotion.level_ofWeb, WebMotion.frame_ofWeb, q8_zero_loc]
      ring
    have hrefl_form : ∀ u v : Fin 10 → ℤ,
        Ten.form (refl10 (PlaceIsARoot.place x) u) (refl10 (PlaceIsARoot.place x) v) = Ten.form u v := by
      intro u v
      have hfp1 : Ten.form (PlaceIsARoot.place x) (PlaceIsARoot.place x) = 2 := hp2
      have hbil : ∀ p q c : Fin 10 → ℤ, ∀ k : ℤ,
          Ten.form (p - k • c) q = Ten.form p q - k * Ten.form c q := by
        intro p q c k
        rw [WebMotion.form_bilin, WebMotion.form_bilin, WebMotion.form_bilin,
          xpart_sub_smul_loc, level_sub_smul_loc, frame_sub_smul_loc,
          pair8_sub_left_loc, pair8_smul_left_loc]
        ring
      have hbil_r : ∀ p q c : Fin 10 → ℤ, ∀ k : ℤ,
          Ten.form p (q - k • c) = Ten.form p q - k * Ten.form p c := by
        intro p q c k
        rw [ten_form_symm, hbil, ten_form_symm q p, ten_form_symm c p]
      unfold refl10
      rw [hbil, hbil_r, hbil_r, hfp1, ten_form_symm u (PlaceIsARoot.place x),
        ten_form_symm (PlaceIsARoot.place x) v]
      ring
    have hux_nrm : Ten.nrm (refl10 (PlaceIsARoot.place x) Ten.deltaV) = 0 := by
      change Ten.form _ _ = 0
      rw [hrefl_form]
      exact hd2
    have hux_d0 : Ten.form (Ten.deltaV + PlaceIsARoot.place x) Ten.deltaV = -1 := by
      rw [WebMotion.form_bilin, hd0, WebMotion.xpart_ofWeb, WebMotion.level_ofWeb,
        WebMotion.frame_ofWeb]
      have hx : Ten.xpart (WebMotion.ofWeb 0 0 1 + PlaceIsARoot.place x) = x := by
        rw [WebMotion.xpart_add, WebMotion.xpart_ofWeb, PlaceIsARoot.xpart_place, zero_add]
      have hl : Ten.level (WebMotion.ofWeb 0 0 1 + PlaceIsARoot.place x) = 1 := by
        rw [WebMotion.level_add, WebMotion.level_ofWeb, PlaceIsARoot.level_place, zero_add]
      rw [hx, hl, pair8_zero_right_loc]
      ring
    have ha0_d0 : Ten.form (WebMotion.ofWeb a 0 0) Ten.deltaV = 0 := by
      rw [hd0, WebMotion.form_bilin, WebMotion.xpart_ofWeb, WebMotion.xpart_ofWeb,
        WebMotion.level_ofWeb, WebMotion.level_ofWeb, WebMotion.frame_ofWeb, WebMotion.frame_ofWeb,
        pair8_zero_right_loc]
      ring
    have hab0 : Ten.form (WebMotion.ofWeb a 0 0) (WebMotion.ofWeb b 0 0) = WebMotion.pair8 a b := by
      rw [WebMotion.form_bilin, WebMotion.xpart_ofWeb, WebMotion.xpart_ofWeb,
        WebMotion.level_ofWeb, WebMotion.level_ofWeb, WebMotion.frame_ofWeb, WebMotion.frame_ofWeb]
      ring
    refine ⟨hux_eq, hux_nrm, by rw [hux_eq]; exact hux_d0, ?_, ?_, ?_⟩
    · change Ten.form _ _ = _
      rw [hrefl_form]
      change Ten.nrm (WebMotion.ofWeb a 0 0) = Ten.q8 a
      rw [Ten.form_eq, WebMotion.xpart_ofWeb, WebMotion.level_ofWeb, WebMotion.frame_ofWeb]
      ring
    · rw [hrefl_form, hab0]
    · rw [hrefl_form, ha0_d0]
  · intro n hn
    refine ⟨Roof.blind_card n hn, ?_⟩
    intro r
    have hneg_r : ∀ v : Fin 8 → ℤ, IsRoot E8 v → IsRoot E8 (-v) :=
      fun _ h => IsRoot.neg Physics.E8.Storeys.cert8.diag h
    have hpair_neg : ∀ v w : Fin 8 → ℤ, Roof.pair (-v) w = -Roof.pair v w := by
      intro v w
      rw [← pair8_eq_placePair, ← pair8_eq_placePair, ← neg_one_smul ℤ v, pair8_smul_left_loc]
      ring
    constructor
    · rintro ⟨hr, hp⟩
      exact ⟨hneg_r r hr, fun w hw => by rw [hpair_neg, hp w hw, neg_zero]⟩
    · rintro ⟨hr, hp⟩
      have hr' := hneg_r (-r) hr
      rw [neg_neg] at hr'
      exact ⟨hr', fun w hw => by
        have := hp w hw
        rw [hpair_neg] at this
        omega⟩


/-! ### §A5. `CRY-270`: `256 = 1 + 120 + 135`, Bowl Bottom, `56` Place Pairs, Unique Mod-2 Cut, and Level-3 Nine -/

/-- Explicit level-`3` `E_8` `"nine"` (`9` norm-`8` vectors summing to `0`, all off-diagonal pairs `-1`,
all pairwise differences equal to `3` times an `E_8` root). -/
def level3Nine : Fin 9 → Fin 8 → ℤ
  | 0 => ![ 2, -1,  1,  0,  0,  0,  0,  0]
  | 1 => ![-1, -1,  1,  0,  0,  0,  0,  0]
  | 2 => ![-1, -1, -2,  0,  0,  0,  0,  0]
  | 3 => ![-1, -1, -2, -3,  0,  0,  0,  0]
  | 4 => ![-1, -1, -2, -3, -3,  0,  0,  0]
  | 5 => ![-1, -1, -2, -3, -3, -3,  0,  0]
  | 6 => ![-1, -1, -2, -3, -3, -3, -3,  0]
  | 7 => ![-1, -1, -2, -3, -3, -3, -3, -3]
  | 8 => ![ 5,  8, 10, 15, 12,  9,  6,  3]

private lemma e8Roots_pair_theta_one_count :
    (Physics.Particles.StandardModelBase.e8Roots.filter fun r => decide (r 7 = 1)).length = 56 := by
  decide +kernel

private lemma e8Roots_kMatter_mod2_chk :
    Physics.Particles.StandardModelBase.e8Roots.all (fun r =>
      decide (WebMotion.pair8 r TitsShift.kMatter % 2 = r 5 % 2)) = true := by
  decide +kernel

private lemma level3Nine_pair_mod3_chk :
    (∀ a b : Fin 9, a ≠ b →
      (∀ k : Fin 8, (level3Nine a k - level3Nine b k) % 3 = 0) ∧
      Ten.q8 (fun k => (level3Nine a k - level3Nine b k) / 3) = 2) := by
  decide +kernel

private lemma level3Nine_chk :
    (∀ i : Fin 9, Ten.q8 (level3Nine i) = 8) ∧
    (∑ i : Fin 9, level3Nine i) = 0 ∧
    (∀ i j : Fin 9, i ≠ j → WebMotion.pair8 (level3Nine i) (level3Nine j) = -1) ∧
    (∀ i j : Fin 9, i ≠ j → ∃ r : Fin 8 → ℤ,
      r ∈ Physics.Particles.StandardModelBase.e8Roots ∧ level3Nine i - level3Nine j = 3 • r) ∧
    (Physics.Particles.StandardModelBase.e8Roots.countP (fun r => WebMotion.pair8 r (level3Nine 0) % 3 = 0) = 72 ∧
     Physics.Particles.StandardModelBase.e8Roots.countP (fun r => WebMotion.pair8 r (level3Nine 0) % 3 = 1) = 84 ∧
     Physics.Particles.StandardModelBase.e8Roots.countP (fun r => WebMotion.pair8 r (level3Nine 0) % 3 = 2) = 84) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> decide
  · ext k; fin_cases k <;> decide
  · intro i j hij; fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide
  · intro i j hij
    obtain ⟨hmod, hq2⟩ := level3Nine_pair_mod3_chk i j hij
    refine ⟨fun k => (level3Nine i k - level3Nine j k) / 3, (mem_e8Roots_iff_q8_eq_two _).2 hq2, ?_⟩
    ext k
    simp only [Pi.sub_apply, Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat]
    exact (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero (hmod k))).symm
  · decide +kernel

private lemma theta_q8_eq : Ten.q8 Physics.E8.Storeys.θ = 2 := by decide

private lemma theta_mulVec_eq : Ten.E8lit *ᵥ Physics.E8.Storeys.θ = Pi.single 7 (1 : ℤ) := by decide

/-- **CRY-270 (Levels two and three: `256 = 1 + 120 + 135`, bowl bottom, `56` place pairs,
unique mod-2 matter functional, and explicit level-3 `"nine"`):**
1. Wires `Spinor32AndEuler.F2_8_three_orbits_exact` (`1 + 120 + 135 = 256`).
2. Bowl bottom: every `nrm r = 2`, `0 < level r` root has `-(1 : ℚ) / L^2 ≤ f / L`,
   attaining `-1` iff `xpart r = 0 ∧ level r = 1 ∧ frame r = -1` (`place 0`).
3. Exactly `56` ordered (`28` unordered) `place`-pairs `(a, θ - a)` (`a ∈ e8Roots, a 7 = 1`)
   sum to `ofWeb θ 2 0`.
4. Among all `256` functionals `c : Fin 8 → Fin 2`, `c i = (if i = 5 then 1 else 0)` (`= (E8 *ᵥ kMatter) mod 2`)
   is the unique functional separating `r 5 % 2 ≠ 0` (`112` vs `128`) on `e8Roots`.
5. `level3Nine` satisfies `q8 = 8`, `sum = 0`, all off-diagonal pairings `-1`, `v_i - v_j = 3 • r`,
   and splits `e8Roots` into `72 + 84 + 84` mod `3`. -/
theorem CRY270_levels_two_and_three :
    ((1 : ℕ) + ((List.finRange 256).filter fun x => Spinor32AndEuler.q8 x.val).length +
      ((List.finRange 256).filter fun x => x.val != 0 && !Spinor32AndEuler.q8 x.val).length = 256) ∧
    (∀ r : Fin 10 → ℤ, Ten.nrm r = 2 → 0 < Ten.level r →
      (-(1 : ℚ) / ((Ten.level r : ℚ) ^ 2)) ≤ (Ten.frame r : ℚ) / (Ten.level r : ℚ) ∧
      ((-(1 : ℚ) / ((Ten.level r : ℚ) ^ 2)) = (Ten.frame r : ℚ) / (Ten.level r : ℚ) ↔
        Ten.xpart r = 0 ∧ Ten.level r = 1 ∧ Ten.frame r = -1)) ∧
    (∀ a b : Fin 8 → ℤ, a ∈ Physics.Particles.StandardModelBase.e8Roots → b ∈ Physics.Particles.StandardModelBase.e8Roots →
      (PlaceIsARoot.place a + PlaceIsARoot.place b = WebMotion.ofWeb Physics.E8.Storeys.θ 2 0 ↔
        a 7 = 1 ∧ b = Physics.E8.Storeys.θ - a)) ∧
    (Physics.Particles.StandardModelBase.e8Roots.filter fun r => decide (r 7 = 1)).length = 56 ∧
    (∀ c : Fin 8 → Fin 2,
      (∀ r ∈ Physics.Particles.StandardModelBase.e8Roots,
        ((∑ i : Fin 8, (c i : ℤ) * r i) % 2 ≠ 0 ↔ r 5 % 2 ≠ 0)) ↔
      c = (fun i : Fin 8 => if i = 5 then 1 else 0)) ∧
    (∀ r ∈ Physics.Particles.StandardModelBase.e8Roots, WebMotion.pair8 r TitsShift.kMatter % 2 = r 5 % 2) ∧
    ((∀ i : Fin 9, Ten.q8 (level3Nine i) = 8) ∧
     (∑ i : Fin 9, level3Nine i) = 0 ∧
     (∀ i j : Fin 9, i ≠ j → WebMotion.pair8 (level3Nine i) (level3Nine j) = -1) ∧
     (∀ i j : Fin 9, i ≠ j → ∃ r : Fin 8 → ℤ,
       r ∈ Physics.Particles.StandardModelBase.e8Roots ∧ level3Nine i - level3Nine j = 3 • r) ∧
     (Physics.Particles.StandardModelBase.e8Roots.countP (fun r => WebMotion.pair8 r (level3Nine 0) % 3 = 0) = 72 ∧
      Physics.Particles.StandardModelBase.e8Roots.countP (fun r => WebMotion.pair8 r (level3Nine 0) % 3 = 1) = 84 ∧
      Physics.Particles.StandardModelBase.e8Roots.countP (fun r => WebMotion.pair8 r (level3Nine 0) % 3 = 2) = 84)) := by
  refine ⟨?_, ?_, ?_, e8Roots_pair_theta_one_count, ?_, ?_, level3Nine_chk⟩
  · have hsp := Spinor32AndEuler.F2_8_three_orbits_exact
    omega
  · intro r hnrm hL
    have hq : Ten.q8 (Ten.xpart r) = 2 + 2 * Ten.level r * Ten.frame r := by
      have := Ten.form_eq r; linarith
    have hnn : 0 ≤ Ten.q8 (Ten.xpart r) := Ten.q8_nonneg _
    have hLf : -1 ≤ Ten.level r * Ten.frame r := by linarith
    have hLQ_pos : (0 : ℚ) < (Ten.level r : ℚ) := Int.cast_pos.mpr hL
    have hL2_pos : (0 : ℚ) < (Ten.level r : ℚ) ^ 2 := sq_pos_of_pos hLQ_pos
    have hineq : -(1 : ℚ) / (Ten.level r : ℚ) ^ 2 ≤ (Ten.frame r : ℚ) / (Ten.level r : ℚ) := by
      have hLfQ : (-1 : ℚ) ≤ (Ten.level r : ℚ) * (Ten.frame r : ℚ) := by exact_mod_cast hLf
      rw [div_le_div_iff₀ hL2_pos hLQ_pos]
      nlinarith
    refine ⟨hineq, ?_⟩
    constructor
    · intro heq
      have hmul : -1 = Ten.level r * Ten.frame r := by
        have heq' : (-1 : ℚ) * (Ten.level r : ℚ) = (Ten.frame r : ℚ) * (Ten.level r : ℚ) ^ 2 :=
          (div_eq_div_iff hL2_pos.ne' hLQ_pos.ne').mp heq
        have hLfQ : (-1 : ℚ) = (Ten.level r : ℚ) * (Ten.frame r : ℚ) := by
          apply mul_left_cancel₀ hLQ_pos.ne'
          linarith
        exact_mod_cast hLfQ
      have hq0 : Ten.q8 (Ten.xpart r) = 0 := by linarith
      have hx0 : Ten.xpart r = 0 := Ten.q8_eq_zero hq0
      have hL1 : Ten.level r = 1 := by
        have hdv : Ten.level r ∣ (1 : ℤ) := dvd_neg.mp ⟨Ten.frame r, hmul⟩
        have hle := Int.le_of_dvd one_pos hdv
        omega
      have hf1 : Ten.frame r = -1 := by rw [hL1] at hmul; linarith
      exact ⟨hx0, hL1, hf1⟩
    · rintro ⟨hx0, hL1, hf1⟩
      rw [hL1, hf1]
      norm_num
  · intro a b ha hb
    have ha_root := (Physics.Particles.StandardModelBase.mem_e8Roots_iff_isRoot a).1 ha
    have hb_root := (Physics.Particles.StandardModelBase.mem_e8Roots_iff_isRoot b).1 hb
    have hha : PlaceIsARoot.hh a = 1 := PlaceIsARoot.hh_root ha_root
    have hhb : PlaceIsARoot.hh b = 1 := PlaceIsARoot.hh_root hb_root
    have hpa : PlaceIsARoot.place a = WebMotion.ofWeb a 1 0 := by
      rw [PlaceIsARoot.place, hha, sub_self, ofWeb_eq_mk]
    have hpb : PlaceIsARoot.place b = WebMotion.ofWeb b 1 0 := by
      rw [PlaceIsARoot.place, hhb, sub_self, ofWeb_eq_mk]
    rw [hpa, hpb]
    have hsum : WebMotion.ofWeb a 1 0 + WebMotion.ofWeb b 1 0 = WebMotion.ofWeb (a + b) 2 0 := by
      ext i
      fin_cases i <;> simp [WebMotion.ofWeb, Pi.add_apply] <;> ring
    rw [hsum]
    constructor
    · intro h
      have hx : a + b = Physics.E8.Storeys.θ := by
        have := congrArg Ten.xpart h
        simpa [WebMotion.xpart_ofWeb] using this
      have hb_eq : b = Physics.E8.Storeys.θ - a := eq_sub_of_add_eq' hx
      have hqa : Ten.q8 a = 2 := (mem_e8Roots_iff_q8_eq_two a).1 ha
      have hqb : Ten.q8 b = 2 := (mem_e8Roots_iff_q8_eq_two b).1 hb
      have hqt : Ten.q8 Physics.E8.Storeys.θ = 2 := theta_q8_eq
      have hsubq := pair8_sub_eq Physics.E8.Storeys.θ a
      rw [← hb_eq, hqb, hqt, hqa] at hsubq
      have hp1 : WebMotion.pair8 Physics.E8.Storeys.θ a = 1 := by linarith
      have ha7 : WebMotion.pair8 Physics.E8.Storeys.θ a = a 7 := by
        rw [WebMotion.pair8_symm, WebMotion.pair8, theta_mulVec_eq, dotProduct, Finset.sum_eq_single 7]
        · simp
        · intro j _ hj; simp [Pi.single_eq_of_ne hj]
        · intro h7; exact absurd (Finset.mem_univ (7 : Fin 8)) h7
      exact ⟨ha7.symm.trans hp1, hb_eq⟩
    · rintro ⟨_, hb_eq⟩
      subst hb_eq
      simp [add_sub_cancel]
  · intro c
    constructor
    · intro h
      ext i
      have hi_mem : (Pi.single i (1 : ℤ) : Fin 8 → ℤ) ∈ Physics.Particles.StandardModelBase.e8Roots :=
        (Physics.Particles.StandardModelBase.mem_e8Roots_iff_isRoot _).2 (IsRoot.simple i)
      have hi := h (Pi.single i (1 : ℤ)) hi_mem
      have hsum : (∑ j : Fin 8, (c j : ℤ) * (Pi.single i (1 : ℤ) : Fin 8 → ℤ) j) = (c i : ℤ) := by
        simp [Pi.single_apply]
      rw [hsum] at hi
      rcases fin2_cases (c i) with h0 | h1
      · by_cases hi5 : i = 5
        · subst hi5; simp [h0] at hi
        · simp [h0, hi5]
      · by_cases hi5 : i = 5
        · subst hi5; simp [h1]
        · simp [h1, Pi.single_eq_of_ne (Ne.symm hi5)] at hi
    · intro hc r hr
      subst hc
      have hsum : (∑ i : Fin 8, ((if i = (5 : Fin 8) then (1 : Fin 2) else 0 : Fin 2) : ℤ) * r i) = r 5 := by
        rw [Finset.sum_eq_single 5]
        · simp
        · intro b _ hb; simp [hb]
        · intro h5; exact absurd (Finset.mem_univ (5 : Fin 8)) h5
      rw [hsum]
  · intro r hr
    have hall := List.all_eq_true.mp e8Roots_kMatter_mod2_chk r hr
    simpa using hall

/-! ### §A6. `CRY-271`: `W8` Half-Day Reflection, Exact `charpoly`, Projectors, and `30` F-Step Identity -/

/-- Exact `E_8` root `chi_root = ![1, 2, 2, 3, 2, 2, 2, 1]` reflected by `W8 ^ 15`. -/
def chi_root : Fin 8 → ℤ := ![1, 2, 2, 3, 2, 2, 2, 1]

private def P8_cyc : Matrix (Fin 8) (Fin 8) ℤ :=
  !![1, 0, -1, 1, -1, 0, 2, -3;
     1, -1, 1, -1, 0, 0, 2, -3;
     0, 1, -1, 0, 0, -1, 4, -5;
     0, 0, 0, -1, 0, -1, 5, -7;
     0, 0, 0, 0, -1, 0, 4, -6;
     0, 0, 0, 0, -1, 0, 3, -5;
     0, 0, 0, 0, 0, -1, 3, -4;
     0, 0, 0, 0, 0, -1, 2, -2]

private def Q8_cyc : Matrix (Fin 8) (Fin 8) ℤ :=
  !![0, 1, 1, -1, -1, 1, 0, 0;
     -1, 1, 2, -2, -1, 2, 0, 0;
     -1, 1, 1, -2, 0, 1, 1, 0;
     0, 0, 0, -1, 1, -1, 2, -1;
     0, 0, 0, 0, 1, -2, 2, -2;
     0, 0, 0, 0, 2, -2, 0, -1;
     0, 0, 0, 0, 2, -2, -1, 1;
     0, 0, 0, 0, 1, -1, -1, 1]

private def v8_cyc0 : Fin 8 → ℤ := ![1, 1, 0, 0, 0, 0, 0, 0]

private noncomputable def p8Z : Polynomial ℤ :=
  X ^ 8 + C 2 * X ^ 7 + C 2 * X ^ 6 + X ^ 5 - X ^ 3 - C 2 * X ^ 2 - C 2 * X - 1

private def W8_pow2 : Matrix (Fin 8) (Fin 8) ℤ := W8 * W8
private def W8_pow3 : Matrix (Fin 8) (Fin 8) ℤ := W8_pow2 * W8
private def W8_pow4 : Matrix (Fin 8) (Fin 8) ℤ := W8_pow3 * W8
private def W8_pow5 : Matrix (Fin 8) (Fin 8) ℤ := W8_pow4 * W8
private def W8_pow6 : Matrix (Fin 8) (Fin 8) ℤ := W8_pow5 * W8
private def W8_pow7 : Matrix (Fin 8) (Fin 8) ℤ := W8_pow6 * W8
private def W8_pow8 : Matrix (Fin 8) (Fin 8) ℤ := W8_pow7 * W8
private def W8_pow15 : Matrix (Fin 8) (Fin 8) ℤ := W8_pow8 * W8_pow7
private def W8_pow30 : Matrix (Fin 8) (Fin 8) ℤ := W8_pow15 * W8_pow15

private lemma W8_basic_chk :
    Physics.SpaceTime.Core.matEqBool (Q8_cyc * P8_cyc) 1 = true ∧
    Physics.SpaceTime.Core.matEqBool (W8_pow8 + 2 • W8_pow7 + 2 • W8_pow6 + W8_pow5 -
      W8_pow3 - 2 • W8_pow2 - 2 • W8 - 1) 0 = true ∧
    Physics.SpaceTime.Core.matEqBool W8_pow15 (reflMat8 chi_root) = true ∧
    Physics.SpaceTime.Core.matEqBool W8_pow30 1 = true ∧
    Ten.q8 chi_root = 2 ∧
    W8 *ᵥ WebMotion.Tday = WebMotion.Tday ∧
    WebMotion.M_day30 8 9 = 15 := by
  decide +kernel

private lemma W8_cyc_step_chk :
    (fun i => P8_cyc i 0) = v8_cyc0 ∧
    W8 *ᵥ (fun i => P8_cyc i 0) = (fun i => P8_cyc i 1) ∧
    W8 *ᵥ (fun i => P8_cyc i 1) = (fun i => P8_cyc i 2) ∧
    W8 *ᵥ (fun i => P8_cyc i 2) = (fun i => P8_cyc i 3) ∧
    W8 *ᵥ (fun i => P8_cyc i 3) = (fun i => P8_cyc i 4) ∧
    W8 *ᵥ (fun i => P8_cyc i 4) = (fun i => P8_cyc i 5) ∧
    W8 *ᵥ (fun i => P8_cyc i 5) = (fun i => P8_cyc i 6) ∧
    W8 *ᵥ (fun i => P8_cyc i 6) = (fun i => P8_cyc i 7) := by
  decide +kernel

private lemma W8_cyc_cols (j : Fin 8) : (W8 ^ j.val) *ᵥ v8_cyc0 = fun i => P8_cyc i j := by
  rcases W8_cyc_step_chk with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  have c0 : (W8 ^ 0) *ᵥ v8_cyc0 = fun i => P8_cyc i 0 := by rw [pow_zero, Matrix.one_mulVec, h0]
  have c1 : (W8 ^ 1) *ᵥ v8_cyc0 = fun i => P8_cyc i 1 := by rw [pow_one, ← h0, h1]
  have c2 : (W8 ^ 2) *ᵥ v8_cyc0 = fun i => P8_cyc i 2 := by rw [pow_succ', ← Matrix.mulVec_mulVec, c1, h2]
  have c3 : (W8 ^ 3) *ᵥ v8_cyc0 = fun i => P8_cyc i 3 := by rw [pow_succ', ← Matrix.mulVec_mulVec, c2, h3]
  have c4 : (W8 ^ 4) *ᵥ v8_cyc0 = fun i => P8_cyc i 4 := by rw [pow_succ', ← Matrix.mulVec_mulVec, c3, h4]
  have c5 : (W8 ^ 5) *ᵥ v8_cyc0 = fun i => P8_cyc i 5 := by rw [pow_succ', ← Matrix.mulVec_mulVec, c4, h5]
  have c6 : (W8 ^ 6) *ᵥ v8_cyc0 = fun i => P8_cyc i 6 := by rw [pow_succ', ← Matrix.mulVec_mulVec, c5, h6]
  have c7 : (W8 ^ 7) *ᵥ v8_cyc0 = fun i => P8_cyc i 7 := by rw [pow_succ', ← Matrix.mulVec_mulVec, c6, h7]
  fin_cases j
  · exact c0
  · exact c1
  · exact c2
  · exact c3
  · exact c4
  · exact c5
  · exact c6
  · exact c7

private lemma W8_charpoly_eq : W8.charpoly = p8Z := by
  let q8P : Polynomial ℤ :=
    C 2 * X ^ 7 + C 2 * X ^ 6 + X ^ 5 - X ^ 3 - C 2 * X ^ 2 - C 2 * X - 1
  have hp_eq : p8Z = X ^ 8 + q8P := by simp [p8Z, q8P]; ring
  have hq_deg : q8P.degree < ((8 : ℕ) : WithBot ℕ) := by
    have d0 : (1 : Polynomial ℤ).degree ≤ ((7 : ℕ) : WithBot ℕ) :=
      le_trans Polynomial.degree_one_le (WithBot.coe_le_coe.mpr (by omega))
    have d1 : (C (2 : ℤ) * X).degree ≤ ((7 : ℕ) : WithBot ℕ) := by compute_degree!
    have d2 : (C (2 : ℤ) * X ^ 2).degree ≤ ((7 : ℕ) : WithBot ℕ) := by compute_degree!
    have d3 : (X ^ 3 : Polynomial ℤ).degree ≤ ((7 : ℕ) : WithBot ℕ) := by compute_degree!
    have d5 : (X ^ 5 : Polynomial ℤ).degree ≤ ((7 : ℕ) : WithBot ℕ) := by compute_degree!
    have d6 : (C (2 : ℤ) * X ^ 6).degree ≤ ((7 : ℕ) : WithBot ℕ) := by compute_degree!
    have d7 : (C (2 : ℤ) * X ^ 7).degree ≤ ((7 : ℕ) : WithBot ℕ) := by compute_degree!
    have hle : q8P.degree ≤ ((7 : ℕ) : WithBot ℕ) :=
      le_trans (Polynomial.degree_sub_le _ _) (max_le
        (le_trans (Polynomial.degree_sub_le _ _) (max_le
          (le_trans (Polynomial.degree_sub_le _ _) (max_le
            (le_trans (Polynomial.degree_sub_le _ _) (max_le
              (le_trans (Polynomial.degree_add_le _ _) (max_le
                (le_trans (Polynomial.degree_add_le _ _) (max_le d7 d6)) d5)) d3)) d2)) d1)) d0)
    have hlt78 : ((7 : ℕ) : WithBot ℕ) < ((8 : ℕ) : WithBot ℕ) := WithBot.coe_lt_coe.mpr (by omega)
    exact lt_of_le_of_lt hle hlt78
  have hp_monic : p8Z.Monic := by
    rw [hp_eq]
    exact Polynomial.monic_X_pow_add (by simpa [Polynomial.degree_X_pow] using hq_deg)
  have hp_deg : p8Z.natDegree = 8 := by
    rw [hp_eq]
    have hdl : q8P.degree < (X ^ 8 : Polynomial ℤ).degree := by
      simpa [Polynomial.degree_X_pow] using hq_deg
    have := Polynomial.natDegree_add_eq_left_of_degree_lt hdl
    simpa [Polynomial.natDegree_X_pow] using this
  have hQP : Q8_cyc * P8_cyc = 1 := Physics.SpaceTime.Core.mat_eq_of_bool W8_basic_chk.1
  have hZ : W8 ^ 8 + 2 • W8 ^ 7 + 2 • W8 ^ 6 + W8 ^ 5 - W8 ^ 3 - 2 • W8 ^ 2 - 2 • W8 - 1 = 0 := by
    have h0 := Physics.SpaceTime.Core.mat_eq_of_bool W8_basic_chk.2.1
    change W8_pow8 + 2 • W8_pow7 + 2 • W8_pow6 + W8_pow5 -
      W8_pow3 - 2 • W8_pow2 - 2 • W8 - 1 = 0 at h0
    have e2 : W8 ^ 2 = W8_pow2 := by rw [sq]; rfl
    have e3 : W8 ^ 3 = W8_pow3 := by rw [pow_succ, e2]; rfl
    have e4 : W8 ^ 4 = W8_pow4 := by rw [pow_succ, e3]; rfl
    have e5 : W8 ^ 5 = W8_pow5 := by rw [pow_succ, e4]; rfl
    have e6 : W8 ^ 6 = W8_pow6 := by rw [pow_succ, e5]; rfl
    have e7 : W8 ^ 7 = W8_pow7 := by rw [pow_succ, e6]; rfl
    have e8 : W8 ^ 8 = W8_pow8 := by rw [pow_succ, e7]; rfl
    rw [e2, e3, e5, e6, e7, e8]
    exact h0
  let f : ℤ →+* ℚ := Int.castRingHom ℚ
  have hCH : Polynomial.aeval (W8.map f) (p8Z.map f) = 0 := by
    have hmap_mul : ∀ A B : Matrix (Fin 8) (Fin 8) ℤ, (A * B).map f = A.map f * B.map f := fun A B => by
      ext i j; simp [Matrix.mul_apply, map_sum, map_mul]
    have hmap_one : (1 : Matrix (Fin 8) (Fin 8) ℤ).map f = 1 := by
      ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    have hpow : ∀ k : ℕ, (W8.map f) ^ k = (W8 ^ k).map f := fun k => by
      induction k with
      | zero => simp [hmap_one]
      | succ k ih => rw [pow_succ, pow_succ, ih, ← hmap_mul]
    have hZ' := congrArg (Matrix.map · f) hZ
    have hmap_add : ∀ A B : Matrix (Fin 8) (Fin 8) ℤ, (A + B).map f = A.map f + B.map f := fun A B => by
      ext i j; simp [map_add]
    have hmap_sub : ∀ A B : Matrix (Fin 8) (Fin 8) ℤ, (A - B).map f = A.map f - B.map f := fun A B => by
      ext i j; simp [map_sub]
    have hmap_zero : (0 : Matrix (Fin 8) (Fin 8) ℤ).map f = 0 := by ext i j; simp
    have htwo2 : (2 : ℕ) • (W8 ^ 7) = W8 ^ 7 + W8 ^ 7 := two_smul _ _
    have htwo_eq : ∀ A : Matrix (Fin 8) (Fin 8) ℤ, (2 : ℕ) • A = A + A := fun A => two_smul _ _
    simp only [htwo_eq, hmap_add, hmap_sub, hmap_one, hmap_zero] at hZ'
    have hf2 : f (2 : ℤ) = (2 : ℚ) := map_ofNat f 2
    simp only [p8Z, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one, map_sub, map_add, map_mul,
      map_pow, map_one, Polynomial.aeval_C, Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, hf2]
    have htwoQ : ∀ A : Matrix (Fin 8) (Fin 8) ℚ, (2 : ℚ) • A = A + A := fun A => two_smul _ _
    simp only [htwoQ]
    rw [hpow 8, hpow 7, hpow 6, hpow 5, hpow 3, hpow 2]
    exact hZ'
  exact charpoly_of_cyclic_unimodular (by omega) W8 P8_cyc Q8_cyc v8_cyc0 p8Z hp_monic hp_deg hQP W8_cyc_cols hCH

private lemma W8_proj_identities_chk :
    Physics.SpaceTime.Core.matEqBool (P_T30 + 15 • P2_2 + 10 • P3_3 + 6 • P5_5) (30 • 1) = true ∧
    Physics.SpaceTime.Core.matEqBool (P_T30ᵀ * Ten.E8lit * P2_2) 0 = true ∧
    Physics.SpaceTime.Core.matEqBool (P_T30ᵀ * Ten.E8lit * P3_3) 0 = true ∧
    Physics.SpaceTime.Core.matEqBool (P_T30ᵀ * Ten.E8lit * P5_5) 0 = true ∧
    Physics.SpaceTime.Core.matEqBool (P2_2ᵀ * Ten.E8lit * P3_3) 0 = true ∧
    Physics.SpaceTime.Core.matEqBool (P2_2ᵀ * Ten.E8lit * P5_5) 0 = true ∧
    Physics.SpaceTime.Core.matEqBool (P3_3ᵀ * Ten.E8lit * P5_5) 0 = true ∧
    Physics.SpaceTime.Core.matEqBool (P_T30ᵀ * Ten.E8lit * P_T30 + 225 • (P2_2ᵀ * Ten.E8lit * P2_2) +
      100 • (P3_3ᵀ * Ten.E8lit * P3_3) + 36 • (P5_5ᵀ * Ten.E8lit * P5_5)) (900 • Ten.E8lit) = true := by
  decide +kernel

private def matOrbitFrom (A B : Matrix (Fin 8) (Fin 8) ℤ) : ℕ → List (Matrix (Fin 8) (Fin 8) ℤ)
  | 0 => []
  | n + 1 => B :: matOrbitFrom A (B * A) n

private lemma matOrbitFrom_length (A B : Matrix (Fin 8) (Fin 8) ℤ) (n : ℕ) :
    (matOrbitFrom A B n).length = n := by
  induction n generalizing B with
  | zero => rfl
  | succ n ih => simp [matOrbitFrom, ih]

private lemma matOrbitFrom_getElem (A : Matrix (Fin 8) (Fin 8) ℤ) (k n t : ℕ) (ht : t < n) :
    (matOrbitFrom A (A ^ k) n)[t]'(by rw [matOrbitFrom_length]; exact ht) = A ^ (k + t) := by
  induction n generalizing k t with
  | zero => omega
  | succ n ih =>
    cases t with
    | zero => simp [matOrbitFrom]
    | succ t' =>
      simp only [matOrbitFrom, List.getElem_cons_succ, ← pow_succ]
      have := ih (k + 1) t' (by omega)
      rwa [show k + 1 + t' = k + (t' + 1) by omega] at this

private def W8_orbit30 : List (Matrix (Fin 8) (Fin 8) ℤ) :=
  matOrbitFrom W8 1 30

private lemma W8_orbit30_len : W8_orbit30.length = 30 :=
  matOrbitFrom_length W8 1 30

private def outerRow7 (M : Matrix (Fin 8) (Fin 8) ℤ) : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of fun i j => M 7 i * M 7 j

private lemma quad_outerRow7 (M : Matrix (Fin 8) (Fin 8) ℤ) (r : Fin 8 → ℤ) :
    r ⬝ᵥ (outerRow7 M *ᵥ r) = ((M *ᵥ r) 7) ^ 2 := by
  simp only [outerRow7, Matrix.mulVec, dotProduct, Matrix.of_apply, sq]
  calc ∑ i : Fin 8, r i * ∑ j : Fin 8, (M 7 i * M 7 j) * r j
      = ∑ i : Fin 8, (M 7 i * r i) * ∑ j : Fin 8, (M 7 j * r j) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
    _ = (∑ i : Fin 8, M 7 i * r i) * (∑ j : Fin 8, M 7 j * r j) := by
          rw [← Finset.sum_mul]

private def W8_orbit30_gram : Matrix (Fin 8) (Fin 8) ℤ :=
  (W8_orbit30.map outerRow7).foldl (· + ·) 0

private lemma foldl_add_mat (L : List (Matrix (Fin 8) (Fin 8) ℤ)) (A : Matrix (Fin 8) (Fin 8) ℤ) :
    L.foldl (· + ·) A = A + L.sum := by
  induction L generalizing A with
  | nil => simp
  | cons x xs ih => simp [List.foldl_cons, ih, add_assoc]

private lemma quad_list_sum (L : List (Matrix (Fin 8) (Fin 8) ℤ)) (r : Fin 8 → ℤ) :
    r ⬝ᵥ (L.sum *ᵥ r) = (L.map fun M => r ⬝ᵥ (M *ᵥ r)).sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.sum_cons, List.map_cons, Matrix.add_mulVec, dotProduct_add, ih]

private lemma W8_orbit30_gram_chk :
    Physics.SpaceTime.Core.matEqBool (900 • W8_orbit30_gram)
      (P_T30ᵀ * Ten.E8lit * P_T30 + 3375 • (P2_2ᵀ * Ten.E8lit * P2_2) +
        1000 • (P3_3ᵀ * Ten.E8lit * P3_3) + 216 • (P5_5ᵀ * Ten.E8lit * P5_5)) = true := by
  decide +kernel

private def xpartMat : Matrix (Fin 8) (Fin 10) ℤ :=
  !![1, 0, 0, 0, 0, 0, 0, 0, -2, 0;
     0, 1, 0, 0, 0, 0, 0, 0, -3, 0;
     0, 0, 1, 0, 0, 0, 0, 0, -4, 0;
     0, 0, 0, 1, 0, 0, 0, 0, -6, 0;
     0, 0, 0, 0, 1, 0, 0, 0, -5, 0;
     0, 0, 0, 0, 0, 1, 0, 0, -4, 0;
     0, 0, 0, 0, 0, 0, 1, 0, -3, 0;
     0, 0, 0, 0, 0, 0, 0, 1, -2, 0]

private def matEqBool8x10 (A B : Matrix (Fin 8) (Fin 10) ℤ) : Bool :=
  (List.finRange 8).all fun i => (List.finRange 10).all fun j => decide (A i j = B i j)

private lemma mat_eq_of_bool8x10 {A B : Matrix (Fin 8) (Fin 10) ℤ} (h : matEqBool8x10 A B = true) :
    A = B := by
  ext i j
  have h1 := List.all_eq_true.mp h i (List.mem_finRange i)
  have h2 := List.all_eq_true.mp h1 j (List.mem_finRange j)
  exact decide_eq_true_eq.mp h2

private lemma xpart_eq_xpartMat_mulVec (v : Fin 10 → ℤ) : Ten.xpart v = xpartMat *ᵥ v := by
  ext i
  fin_cases i <;>
    simp [Ten.xpart, xpartMat, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;>
    ring

private def thetaColMat : Matrix (Fin 8) (Fin 10) ℤ :=
  Matrix.of fun i j => if j = 9 then -Physics.E8.Storeys.θ i + (Pi.single 7 (1 : ℤ) : Fin 8 → ℤ) i else 0

private lemma thetaColMat_mulVec (v : Fin 10 → ℤ) :
    thetaColMat *ᵥ v = Ten.level v • (-Physics.E8.Storeys.θ + (Pi.single 7 (1 : ℤ) : Fin 8 → ℤ)) := by
  ext i
  simp only [thetaColMat, Matrix.mulVec, dotProduct, Matrix.of_apply,
    Pi.smul_apply, smul_eq_mul, Ten.level]
  rw [Finset.sum_eq_single 9]
  · simp; ring
  · intro b _ hb; simp [hb]
  · intro h9; exact absurd (Finset.mem_univ (9 : Fin 10)) h9

private lemma xpartMat_M_dayStep_eq :
    xpartMat * WebMotion.M_dayStep = W8 * xpartMat + thetaColMat :=
  mat_eq_of_bool8x10 (by decide +kernel)

private lemma e8_day_step_xpart (v : Fin 10 → ℤ) :
    Ten.xpart (WebMotion.M_dayStep *ᵥ v) =
      W8 *ᵥ Ten.xpart v + Ten.level v • (-Physics.E8.Storeys.θ + Pi.single 7 (1 : ℤ)) := by
  have hmv := congrArg (· *ᵥ v) xpartMat_M_dayStep_eq
  rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    ← xpart_eq_xpartMat_mulVec, ← xpart_eq_xpartMat_mulVec, thetaColMat_mulVec] at hmv
  exact hmv

/-- **CRY-271 (Quantum side read off: `W8` half-day reflection, `E_9` non-reflection,
exact projectors, Pythagorean sum, and `30` F-step energy identity):**
1. `form (ofWeb a 0 m) (ofWeb x L n) = pair8 a x - L * m`.
2. `xpart (M_dayStep *ᵥ v) = W8 *ᵥ xpart v + level v • (-θ + e_7)`, `W8 ^ 15 = reflMat8 chi_root`, `W8 ^ 30 = 1`,
   `W8 *ᵥ Tday = Tday`, `W8.charpoly = (X - 1)*(X + 1)*(X^2 + X + 1)*(X^4 + X^3 + X^2 + X + 1)`,
   whereas `(M_dayStep ^ 15) ^ 2 ≠ 1` (`E_9` half-day is NOT a reflection!).
3. Integer projectors `30 • v = P_T30 *ᵥ v + 15 • (P2_2 *ᵥ v) + 10 • (P3_3 *ᵥ v) + 6 • (P5_5 *ᵥ v)`
   are mutually `pair8`-orthogonal, satisfy `s_T v + s_2 v + s_3 v + s_5 v = q8 v / 2` universally,
   and satisfy `∑_{t=0}^{29} ((W8^t *ᵥ r) 7)^2 = 2 s_T r + 30 s_2 r + 20 s_3 r + 12 s_5 r`
   for all `240` `e8Roots`. -/
theorem CRY271_quantum_side_W8_projectors :
    (∀ a x : Fin 8 → ℤ, ∀ m L n : ℤ,
      Ten.form (WebMotion.ofWeb a 0 m) (WebMotion.ofWeb x L n) = WebMotion.pair8 a x - L * m) ∧
    (∀ v : Fin 10 → ℤ,
      Ten.xpart (WebMotion.M_dayStep *ᵥ v) =
        W8 *ᵥ Ten.xpart v + Ten.level v • (-Physics.E8.Storeys.θ + Pi.single 7 (1 : ℤ))) ∧
    (W8 ^ 15 = reflMat8 chi_root ∧
      Ten.q8 chi_root = 2 ∧ W8 ^ 30 = 1 ∧ W8 *ᵥ WebMotion.Tday = WebMotion.Tday ∧
      W8.charpoly = (X - 1) * (X + 1) * (X ^ 2 + X + 1) * (X ^ 4 + X ^ 3 + X ^ 2 + X + 1) ∧
      (WebMotion.M_dayStep ^ 15) ^ 2 ≠ 1) ∧
    (∀ u v : Fin 8 → ℤ,
      (30 : ℤ) • v = P_T30 *ᵥ v + 15 • (P2_2 *ᵥ v) + 10 • (P3_3 *ᵥ v) + 6 • (P5_5 *ᵥ v) ∧
      WebMotion.pair8 (P_T30 *ᵥ u) (P2_2 *ᵥ v) = 0 ∧
      WebMotion.pair8 (P_T30 *ᵥ u) (P3_3 *ᵥ v) = 0 ∧
      WebMotion.pair8 (P_T30 *ᵥ u) (P5_5 *ᵥ v) = 0 ∧
      WebMotion.pair8 (P2_2 *ᵥ u) (P3_3 *ᵥ v) = 0 ∧
      WebMotion.pair8 (P2_2 *ᵥ u) (P5_5 *ᵥ v) = 0 ∧
      WebMotion.pair8 (P3_3 *ᵥ u) (P5_5 *ᵥ v) = 0 ∧
      (let sh := projSharesW8 v
       sh.1 + sh.2.1 + sh.2.2.1 + sh.2.2.2 = (Ten.q8 v : ℚ) / 2)) ∧
    (∀ r ∈ Physics.Particles.StandardModelBase.e8Roots,
      let sh := projSharesW8 r
      ((∑ t : Fin 30, ((((W8 ^ t.val) *ᵥ r) 7 : ℤ) : ℚ) ^ 2) =
        2 * sh.1 + 30 * sh.2.1 + 20 * sh.2.2.1 + 12 * sh.2.2.2)) := by
  have hb := W8_basic_chk
  have h15 : W8 ^ 15 = reflMat8 chi_root := by
    have h15' : W8 ^ 15 = W8_pow15 := by
      have h8 : W8 ^ 8 = W8_pow8 := by
        have h2 : W8 ^ 2 = W8_pow2 := by rw [sq]; rfl
        have h3 : W8 ^ 3 = W8_pow3 := by rw [pow_succ, h2]; rfl
        have h4 : W8 ^ 4 = W8_pow4 := by rw [pow_succ, h3]; rfl
        have h5 : W8 ^ 5 = W8_pow5 := by rw [pow_succ, h4]; rfl
        have h6 : W8 ^ 6 = W8_pow6 := by rw [pow_succ, h5]; rfl
        have h7 : W8 ^ 7 = W8_pow7 := by rw [pow_succ, h6]; rfl
        rw [pow_succ, h7]; rfl
      have h7 : W8 ^ 7 = W8_pow7 := by
        have h2 : W8 ^ 2 = W8_pow2 := by rw [sq]; rfl
        have h3 : W8 ^ 3 = W8_pow3 := by rw [pow_succ, h2]; rfl
        have h4 : W8 ^ 4 = W8_pow4 := by rw [pow_succ, h3]; rfl
        have h5 : W8 ^ 5 = W8_pow5 := by rw [pow_succ, h4]; rfl
        have h6 : W8 ^ 6 = W8_pow6 := by rw [pow_succ, h5]; rfl
        rw [pow_succ, h6]; rfl
      have h15_split : W8 ^ 15 = W8 ^ 8 * W8 ^ 7 := by rw [← pow_add]
      rw [h15_split, h8, h7]; rfl
    rw [h15']
    exact Physics.SpaceTime.Core.mat_eq_of_bool hb.2.2.1
  have h30 : W8 ^ 30 = 1 := by
    have h30_split : W8 ^ 30 = W8 ^ 15 * W8 ^ 15 := by rw [← pow_add]
    rw [h30_split]
    have hp : W8 ^ 15 = W8_pow15 := by
      rw [h15]
      exact (Physics.SpaceTime.Core.mat_eq_of_bool hb.2.2.1).symm
    rw [hp]
    exact Physics.SpaceTime.Core.mat_eq_of_bool hb.2.2.2.1
  have hnonrefl : (WebMotion.M_dayStep ^ 15) ^ 2 ≠ 1 := by
    rw [← pow_mul, show 15 * 2 = 30 from rfl, WebMotion.M_dayStep_pow30]
    intro h1
    have h89 := congrArg (fun M => M 8 9) h1
    simp only [hb.2.2.2.2.2.2, Matrix.one_apply_ne (by decide : (8 : Fin 10) ≠ 9)] at h89
    omega
  have hfac : p8Z = (X - 1) * (X + 1) * (X ^ 2 + X + 1) * (X ^ 4 + X ^ 3 + X ^ 2 + X + 1) := by
    simp [p8Z]; ring
  have hpi := W8_proj_identities_chk
  have hpair_zero : ∀ M N : Matrix (Fin 8) (Fin 8) ℤ,
      Mᵀ * Ten.E8lit * N = 0 → ∀ u v : Fin 8 → ℤ, WebMotion.pair8 (M *ᵥ u) (N *ᵥ v) = 0 := by
    intro M N hMN u v
    unfold WebMotion.pair8
    calc (M *ᵥ u) ⬝ᵥ (Ten.E8lit *ᵥ (N *ᵥ v))
        = (u ᵥ* Mᵀ) ⬝ᵥ (Ten.E8lit *ᵥ (N *ᵥ v)) := by rw [Matrix.vecMul_transpose]
      _ = u ⬝ᵥ (Mᵀ *ᵥ (Ten.E8lit *ᵥ (N *ᵥ v))) := (Matrix.dotProduct_mulVec _ _ _).symm
      _ = u ⬝ᵥ ((Mᵀ * Ten.E8lit * N) *ᵥ v) := by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = 0 := by rw [hMN, Matrix.zero_mulVec, dotProduct_zero]
  refine ⟨?_, e8_day_step_xpart, ⟨h15, hb.2.2.2.2.1, h30, hb.2.2.2.2.2.1,
    W8_charpoly_eq.trans hfac, hnonrefl⟩, ?_, ?_⟩
  · intro a x m L n
    rw [WebMotion.form_bilin, WebMotion.xpart_ofWeb, WebMotion.xpart_ofWeb,
      WebMotion.level_ofWeb, WebMotion.level_ofWeb, WebMotion.frame_ofWeb, WebMotion.frame_ofWeb]
    ring
  · intro u v
    have hdecomp_mat : P_T30 + 15 • P2_2 + 10 • P3_3 + 6 • P5_5 = (30 : ℤ) • (1 : Matrix (Fin 8) (Fin 8) ℤ) :=
      Physics.SpaceTime.Core.mat_eq_of_bool hpi.1
    have hdecomp : (30 : ℤ) • v = P_T30 *ᵥ v + 15 • (P2_2 *ᵥ v) + 10 • (P3_3 *ᵥ v) + 6 • (P5_5 *ᵥ v) := by
      have hmv := congrArg (· *ᵥ v) hdecomp_mat
      rw [Matrix.add_mulVec, Matrix.add_mulVec, Matrix.add_mulVec,
        Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec] at hmv
      exact hmv.symm
    have hnorm_mat : P_T30ᵀ * Ten.E8lit * P_T30 + 225 • (P2_2ᵀ * Ten.E8lit * P2_2) +
        100 • (P3_3ᵀ * Ten.E8lit * P3_3) + 36 • (P5_5ᵀ * Ten.E8lit * P5_5) = (900 : ℤ) • Ten.E8lit :=
      Physics.SpaceTime.Core.mat_eq_of_bool hpi.2.2.2.2.2.2.2
    have hnorm_int : Ten.q8 (P_T30 *ᵥ v) + 225 * Ten.q8 (P2_2 *ᵥ v) +
        100 * Ten.q8 (P3_3 *ᵥ v) + 36 * Ten.q8 (P5_5 *ᵥ v) = 900 * Ten.q8 v := by
      have hquad : ∀ M : Matrix (Fin 8) (Fin 8) ℤ,
          v ⬝ᵥ ((Mᵀ * Ten.E8lit * M) *ᵥ v) = Ten.q8 (M *ᵥ v) := fun M => by
        unfold Ten.q8
        calc v ⬝ᵥ ((Mᵀ * Ten.E8lit * M) *ᵥ v)
            = v ⬝ᵥ (Mᵀ *ᵥ (Ten.E8lit *ᵥ (M *ᵥ v))) := by simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
          _ = (v ᵥ* Mᵀ) ⬝ᵥ (Ten.E8lit *ᵥ (M *ᵥ v)) := Matrix.dotProduct_mulVec _ _ _
          _ = (M *ᵥ v) ⬝ᵥ (Ten.E8lit *ᵥ (M *ᵥ v)) := by rw [Matrix.vecMul_transpose]
      have hmv := congrArg (fun M => v ⬝ᵥ (M *ᵥ v)) hnorm_mat
      simp only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
        smul_eq_mul, hquad] at hmv
      exact hmv
    have hpyth : (projSharesW8 v).1 + (projSharesW8 v).2.1 + (projSharesW8 v).2.2.1 + (projSharesW8 v).2.2.2 =
        (Ten.q8 v : ℚ) / 2 := by
      unfold projSharesW8
      have hQ : ((Ten.q8 (P_T30 *ᵥ v) : ℚ) + 225 * (Ten.q8 (P2_2 *ᵥ v) : ℚ) +
          100 * (Ten.q8 (P3_3 *ᵥ v) : ℚ) + 36 * (Ten.q8 (P5_5 *ᵥ v) : ℚ)) = 900 * (Ten.q8 v : ℚ) := by
        exact_mod_cast hnorm_int
      linarith
    refine ⟨hdecomp,
      hpair_zero P_T30 P2_2 (Physics.SpaceTime.Core.mat_eq_of_bool hpi.2.1) u v,
      hpair_zero P_T30 P3_3 (Physics.SpaceTime.Core.mat_eq_of_bool hpi.2.2.1) u v,
      hpair_zero P_T30 P5_5 (Physics.SpaceTime.Core.mat_eq_of_bool hpi.2.2.2.1) u v,
      hpair_zero P2_2 P3_3 (Physics.SpaceTime.Core.mat_eq_of_bool hpi.2.2.2.2.1) u v,
      hpair_zero P2_2 P5_5 (Physics.SpaceTime.Core.mat_eq_of_bool hpi.2.2.2.2.2.1) u v,
      hpair_zero P3_3 P5_5 (Physics.SpaceTime.Core.mat_eq_of_bool hpi.2.2.2.2.2.2.1) u v,
      hpyth⟩
  · intro r _
    have hgram : (900 : ℤ) • W8_orbit30_gram =
        P_T30ᵀ * Ten.E8lit * P_T30 + 3375 • (P2_2ᵀ * Ten.E8lit * P2_2) +
          1000 • (P3_3ᵀ * Ten.E8lit * P3_3) + 216 • (P5_5ᵀ * Ten.E8lit * P5_5) :=
      Physics.SpaceTime.Core.mat_eq_of_bool W8_orbit30_gram_chk
    have hquad_r : ∀ M : Matrix (Fin 8) (Fin 8) ℤ,
        r ⬝ᵥ ((Mᵀ * Ten.E8lit * M) *ᵥ r) = Ten.q8 (M *ᵥ r) := fun M => by
      unfold Ten.q8
      calc r ⬝ᵥ ((Mᵀ * Ten.E8lit * M) *ᵥ r)
          = r ⬝ᵥ (Mᵀ *ᵥ (Ten.E8lit *ᵥ (M *ᵥ r))) := by
              rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        _ = (r ᵥ* Mᵀ) ⬝ᵥ (Ten.E8lit *ᵥ (M *ᵥ r)) := Matrix.dotProduct_mulVec _ _ _
        _ = (M *ᵥ r) ⬝ᵥ (Ten.E8lit *ᵥ (M *ᵥ r)) := by rw [Matrix.vecMul_transpose]
    have heq : 900 * (r ⬝ᵥ (W8_orbit30_gram *ᵥ r)) =
        Ten.q8 (P_T30 *ᵥ r) + 3375 * Ten.q8 (P2_2 *ᵥ r) +
          1000 * Ten.q8 (P3_3 *ᵥ r) + 216 * Ten.q8 (P5_5 *ᵥ r) := by
      have hmv := congrArg (fun M => r ⬝ᵥ (M *ᵥ r)) hgram
      simp only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
        smul_eq_mul, hquad_r] at hmv
      exact hmv
    have hsum_eq : r ⬝ᵥ (W8_orbit30_gram *ᵥ r) =
        ∑ t : Fin 30, (((W8 ^ t.val) *ᵥ r) 7) ^ 2 := by
      have hsum_orbit : ∀ (n k : ℕ) (f : Matrix (Fin 8) (Fin 8) ℤ → ℤ),
          ((matOrbitFrom W8 (W8 ^ k) n).map f).sum = ∑ t : Fin n, f (W8 ^ (k + t.val)) := by
        intro n
        induction n with
        | zero => intro k f; simp [matOrbitFrom]
        | succ n ih =>
          intro k f
          simp only [matOrbitFrom, List.map_cons, List.sum_cons, Fin.sum_univ_succ,
            Fin.val_zero, add_zero, Fin.val_succ]
          rw [← pow_succ, ih (k + 1) f]
          refine congrArg (f (W8 ^ k) + ·) (Finset.sum_congr rfl fun t _ => ?_)
          rw [show k + 1 + t.val = k + (t.val + 1) by omega]
      rw [W8_orbit30_gram, foldl_add_mat, zero_add, quad_list_sum, List.map_map]
      simp_rw [Function.comp_def, quad_outerRow7]
      have h0 := hsum_orbit 30 0 (fun M => ((M *ᵥ r) 7) ^ 2)
      simpa [W8_orbit30, pow_zero] using h0
    rw [hsum_eq] at heq
    have heqQ : 900 * (∑ t : Fin 30, ((((W8 ^ t.val) *ᵥ r) 7 : ℤ) : ℚ) ^ 2) =
        (Ten.q8 (P_T30 *ᵥ r) : ℚ) + 3375 * (Ten.q8 (P2_2 *ᵥ r) : ℚ) +
          1000 * (Ten.q8 (P3_3 *ᵥ r) : ℚ) + 216 * (Ten.q8 (P5_5 *ᵥ r) : ℚ) := by
      have := congrArg (Int.cast : ℤ → ℚ) heq
      push_cast at this
      exact this
    unfold projSharesW8
    linarith

/-! ### §A7. `CRY-272`: Inside Vectors, Level-1 `240`-Way Bijection, `q8 = 4` `2,160` Completeness, and Multi-Family Witnesses -/

/-- The integer web sorting invariant `m = L * f - q8 x / 2` (`M2 = 2 * m`). -/
def mWeb (v : Fin 10 → ℤ) : ℤ :=
  Ten.level v * Ten.frame v - Ten.q8 (Ten.xpart v) / 2

/-- Integer embedding matrix `R_2Z` satisfying `R_2Zᵀ * R_2Z = 4 • E8lit`. -/
def R_2Z : Matrix (Fin 8) (Fin 8) ℤ :=
  !![ 1,  2, -2,  0,  0,  0,  0,  0;
     -1,  2,  2, -2,  0,  0,  0,  0;
     -1,  0,  0,  2, -2,  0,  0,  0;
     -1,  0,  0,  0,  2, -2,  0,  0;
     -1,  0,  0,  0,  0,  2, -2,  0;
     -1,  0,  0,  0,  0,  0,  2, -2;
     -1,  0,  0,  0,  0,  0,  0,  2;
      1,  0,  0,  0,  0,  0,  0,  0]

/-- Exact integer adjugate-scaled inverse `R_2Z_adj` (`R_2Z_adj * R_2Z = 4 • 1`). -/
def R_2Z_adj : Matrix (Fin 8) (Fin 8) ℤ :=
  !![ 0, 0, 0, 0, 0, 0, 0, 4;
      1, 1, 1, 1, 1, 1, 1, 5;
     -1, 1, 1, 1, 1, 1, 1, 7;
      0, 0, 2, 2, 2, 2, 2, 10;
      0, 0, 0, 2, 2, 2, 2, 8;
      0, 0, 0, 0, 2, 2, 2, 6;
      0, 0, 0, 0, 0, 2, 2, 4;
      0, 0, 0, 0, 0, 0, 2, 2]

private def uEven4List : List (Fin 8 → ℤ) :=
  (List.finRange 8).flatMap fun k => ([4, -4] : List ℤ).map fun s => Pi.single k s

private def mk2222Vec (a b c d : Fin 8) (s0 s1 s2 s3 : ℤ) : Fin 8 → ℤ := fun i =>
  if i = a then s0 else if i = b then s1 else if i = c then s2 else if i = d then s3 else 0

private def uEven2222List : List (Fin 8 → ℤ) :=
  (List.finRange 8).flatMap fun a =>
    ((List.finRange 8).filter (fun b => a < b)).flatMap fun b =>
      ((List.finRange 8).filter (fun c => b < c)).flatMap fun c =>
        ((List.finRange 8).filter (fun d => c < d)).flatMap fun d =>
          ([2, -2] : List ℤ).flatMap fun s0 =>
            ([2, -2] : List ℤ).flatMap fun s1 =>
              ([2, -2] : List ℤ).flatMap fun s2 =>
                ([2, -2] : List ℤ).map fun s3 =>
                  mk2222Vec a b c d s0 s1 s2 s3

private def mkOdd31Vec (k : Fin 8) (mask : Fin 128) : Fin 8 → ℤ :=
  let b : ℕ → ℤ := fun j => if ((mask.val >>> j) &&& 1) == 1 then 1 else -1
  let sum7 : ℤ := b 0 + b 1 + b 2 + b 3 + b 4 + b 5 + b 6
  let sk : ℤ := if (sum7 + 3) % 4 = 0 then 3 else -3
  fun i => if i = k then sk else b (if i.val < k.val then i.val else i.val - 1)

/-- Complete `2,160`-element list of `R_2Z`-images of `q8 = 4` vectors in `E_8`. -/
def e8Norm4UList : List (Fin 8 → ℤ) :=
  uEven4List ++ uEven2222List ++
    ((List.finRange 8).flatMap fun k => (List.finRange 128).map fun mask => mkOdd31Vec k mask)

/-- Complete `2,160`-element list of all `E_8` vectors `y` with `q8 y = 4`. -/
def e8Norm4List : List (Fin 8 → ℤ) :=
  e8Norm4UList.map fun u i => (R_2Z_adj *ᵥ u) i / 4

private lemma R_2Z_identities_chk :
    Physics.SpaceTime.Core.matEqBool (R_2Zᵀ * R_2Z) ((4 : ℤ) • Ten.E8lit) = true ∧
    Physics.SpaceTime.Core.matEqBool (R_2Z_adj * R_2Z) ((4 : ℤ) • (1 : Matrix (Fin 8) (Fin 8) ℤ)) = true ∧
    Physics.SpaceTime.Core.matEqBool (R_2Z * R_2Z_adj) ((4 : ℤ) • (1 : Matrix (Fin 8) (Fin 8) ℤ)) = true := by
  decide +kernel

private lemma list_length_flatMap_eq_sum {α β : Type*} (l : List α) (f : α → List β) :
    (l.flatMap f).length = (l.map fun x => (f x).length).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons, ih]

private lemma e8Norm4UList_len_chk : e8Norm4UList.length = 2160 := by
  have h4 : uEven4List.length = 16 := by decide
  have h2222 : uEven2222List.length = 1120 := by
    simp only [uEven2222List, list_length_flatMap_eq_sum, List.length_map, List.length_cons,
      List.length_nil]
    decide
  have hodd : ((List.finRange 8).flatMap fun k => (List.finRange 128).map fun mask =>
      mkOdd31Vec k mask).length = 1024 := by
    simp only [list_length_flatMap_eq_sum, List.length_map, List.length_finRange]
    decide
  simp only [e8Norm4UList, List.length_append, h4, h2222, hodd]

private lemma e8Norm4_4_div_mod4 (u : Fin 8 → ℤ)
    (hpar : ∀ i : Fin 8, (u i - u 7) % 2 = 0)
    (hsum4 : (∑ i : Fin 8, u i) % 4 = 0) :
    ∀ i : Fin 8, (R_2Z_adj *ᵥ u) i % 4 = 0 := by
  have h01 : (u 0 - u 1) % 2 = 0 := by have := hpar 0; have := hpar 1; omega
  have h23 : (u 2 - u 3) % 2 = 0 := by have := hpar 2; have := hpar 3; omega
  have h45 : (u 4 - u 5) % 2 = 0 := by have := hpar 4; have := hpar 5; omega
  have h67 : (u 6 - u 7) % 2 = 0 := hpar 6
  have h07 : (u 0 - u 7) % 2 = 0 := hpar 0
  have h37 : (u 3 - u 7) % 2 = 0 := hpar 3
  have h57 : (u 5 - u 7) % 2 = 0 := hpar 5
  have hsum : (∑ i : Fin 8, u i) = u 0 + u 1 + u 2 + u 3 + u 4 + u 5 + u 6 + u 7 := by
    simp [Fin.sum_univ_eight]
  intro i
  fin_cases i <;>
    simp [R_2Z_adj, Matrix.mulVec, dotProduct, Fin.sum_univ_eight] <;>
    omega

private lemma uEven4_nodup : uEven4List.Nodup := by decide +kernel

private lemma mk2222Vec_inj :
    ∀ a b c d : Fin 8, a < b → b < c → c < d →
    ∀ a' b' c' d' : Fin 8, a' < b' → b' < c' → c' < d' →
    ∀ s0 s1 s2 s3 s0' s1' s2' s3' : ℤ,
      s0 ≠ 0 → s1 ≠ 0 → s2 ≠ 0 → s3 ≠ 0 → s0' ≠ 0 → s1' ≠ 0 → s2' ≠ 0 → s3' ≠ 0 →
      mk2222Vec a b c d s0 s1 s2 s3 = mk2222Vec a' b' c' d' s0' s1' s2' s3' →
      a = a' ∧ b = b' ∧ c = c' ∧ d = d' ∧ s0 = s0' ∧ s1 = s1' ∧ s2 = s2' ∧ s3 = s3' := by
  intro a b c d hab hbc hcd a' b' c' d' ha'b' hb'c' hc'd' s0 s1 s2 s3 s0' s1' s2' s3'
    hs0 hs1 hs2 hs3 hs0' hs1' hs2' hs3' heq
  have hsupp : ∀ i : Fin 8,
      (mk2222Vec a b c d s0 s1 s2 s3 i ≠ 0 ↔ i = a ∨ i = b ∨ i = c ∨ i = d) := by
    intro i
    simp only [mk2222Vec]
    by_cases ha : i = a
    · simp [ha, hs0]
    · by_cases hb : i = b
      · subst hb; simp [ha, hs1]
      · by_cases hc : i = c
        · subst hc; simp [ha, hb, hs2]
        · by_cases hd : i = d
          · subst hd; simp [ha, hb, hc, hs3]
          · simp [ha, hb, hc, hd]
  have hsupp' : ∀ i : Fin 8,
      (mk2222Vec a' b' c' d' s0' s1' s2' s3' i ≠ 0 ↔ i = a' ∨ i = b' ∨ i = c' ∨ i = d') := by
    intro i
    simp only [mk2222Vec]
    by_cases ha : i = a'
    · simp [ha, hs0']
    · by_cases hb : i = b'
      · subst hb; simp [ha, hs1']
      · by_cases hc : i = c'
        · subst hc; simp [ha, hb, hs2']
        · by_cases hd : i = d'
          · subst hd; simp [ha, hb, hc, hs3']
          · simp [ha, hb, hc, hd]
  have hset : ({a, b, c, d} : Finset (Fin 8)) = {a', b', c', d'} := by
    ext i
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rw [← hsupp i, heq, hsupp' i]
  have hmin1 : a = a' := by
    have hmem1 : a' ∈ ({a, b, c, d} : Finset (Fin 8)) := by rw [hset]; simp
    have hmem2 : a ∈ ({a', b', c', d'} : Finset (Fin 8)) := by rw [← hset]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1 hmem2
    rcases hmem1 with rfl | rfl | rfl | rfl <;> rcases hmem2 with h | h | h | h <;> omega
  subst hmin1
  have hset2 : ({b, c, d} : Finset (Fin 8)) = {b', c', d'} := by
    ext i
    have hi := congrArg (i ∈ ·) hset
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi ⊢
    by_cases hia : i = a
    · subst hia; constructor <;> rintro (h | h | h) <;> omega
    · simpa [hia] using hi
  have hmin2 : b = b' := by
    have hmem1 : b' ∈ ({b, c, d} : Finset (Fin 8)) := by rw [hset2]; simp
    have hmem2 : b ∈ ({b', c', d'} : Finset (Fin 8)) := by rw [← hset2]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1 hmem2
    rcases hmem1 with rfl | rfl | rfl <;> rcases hmem2 with h | h | h <;> omega
  subst hmin2
  have hset3 : ({c, d} : Finset (Fin 8)) = {c', d'} := by
    ext i
    have hi := congrArg (i ∈ ·) hset2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi ⊢
    by_cases hib : i = b
    · subst hib; constructor <;> rintro (h | h) <;> omega
    · simpa [hib] using hi
  have hmin3 : c = c' := by
    have hmem1 : c' ∈ ({c, d} : Finset (Fin 8)) := by rw [hset3]; simp
    have hmem2 : c ∈ ({c', d'} : Finset (Fin 8)) := by rw [← hset3]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1 hmem2
    rcases hmem1 with rfl | rfl <;> rcases hmem2 with h | h <;> omega
  subst hmin3
  have hd_eq : d = d' := by
    have hmem : d ∈ ({c, d'} : Finset (Fin 8)) := by rw [← hset3]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl
    · exact absurd hcd (lt_irrefl _)
    · rfl
  subst hd_eq
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · have := congrFun heq a; simpa [mk2222Vec] using this
  · have := congrFun heq b; simpa [mk2222Vec, ne_of_gt hab] using this
  · have := congrFun heq c; simpa [mk2222Vec, ne_of_gt (lt_trans hab hbc), ne_of_gt hbc] using this
  · have := congrFun heq d
    simpa [mk2222Vec, ne_of_gt (lt_trans (lt_trans hab hbc) hcd), ne_of_gt (lt_trans hbc hcd),
      ne_of_gt hcd] using this

private lemma mkOdd31Vec_props (k : Fin 8) (mask : Fin 128) :
    (mkOdd31Vec k mask k = 3 ∨ mkOdd31Vec k mask k = -3) ∧
    (∀ j : Fin 7, mkOdd31Vec k mask (k.succAbove j) =
      if ((mask.val >>> j.val) &&& 1) == 1 then 1 else -1) ∧
    (∀ i : Fin 8, (mkOdd31Vec k mask i - mkOdd31Vec k mask 7) % 2 = 0) ∧
    (∑ i : Fin 8, mkOdd31Vec k mask i) % 4 = 0 ∧
    mkOdd31Vec k mask 0 % 2 ≠ 0 := by
  let b : ℕ → ℤ := fun j => if ((mask.val >>> j) &&& 1) == 1 then 1 else -1
  let sum7 : ℤ := b 0 + b 1 + b 2 + b 3 + b 4 + b 5 + b 6
  have hk_pm3 : mkOdd31Vec k mask k = 3 ∨ mkOdd31Vec k mask k = -3 := by
    simp only [mkOdd31Vec, ↓reduceIte]
    split_ifs <;> simp
  have hsucc : ∀ j : Fin 7, mkOdd31Vec k mask (k.succAbove j) =
      if ((mask.val >>> j.val) &&& 1) == 1 then 1 else -1 := fun j => by
    simp only [mkOdd31Vec, Fin.succAbove_ne k j, ↓reduceIte]
    by_cases hjk : j.castSucc < k
    · rw [Fin.succAbove_of_castSucc_lt k j hjk]
      have hlt : j.val < k.val := hjk
      simp only [Fin.val_castSucc, hlt, ↓reduceIte]
    · rw [Fin.succAbove_of_le_castSucc k j (le_of_not_gt hjk)]
      have hge : ¬ j.val + 1 < k.val := by
        have : k.val ≤ j.val := not_lt.mp hjk
        omega
      simp only [Fin.val_succ, hge, ↓reduceIte, Nat.add_sub_cancel]
  have hodd_entry : ∀ i : Fin 8, mkOdd31Vec k mask i % 2 = 1 := fun i => by
    by_cases hik : i = k
    · rw [hik]
      rcases hk_pm3 with h | h <;> rw [h] <;> decide
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik
      rw [hsucc j]
      split_ifs <;> decide
  have hpar : ∀ i : Fin 8, (mkOdd31Vec k mask i - mkOdd31Vec k mask 7) % 2 = 0 := fun i => by
    have := hodd_entry i
    have := hodd_entry 7
    omega
  have h0 : mkOdd31Vec k mask 0 % 2 ≠ 0 := by
    have := hodd_entry 0
    omega
  have hsum4 : (∑ i : Fin 8, mkOdd31Vec k mask i) % 4 = 0 := by
    rw [Fin.sum_univ_succAbove _ k]
    have hs7 : (∑ j : Fin 7, mkOdd31Vec k mask (k.succAbove j)) = sum7 := by
      rw [Finset.sum_congr rfl fun j _ => hsucc j, Fin.sum_univ_seven]
      rfl
    have hb_odd : ∀ t : ℕ, (b t + 1) % 2 = 0 := fun t => by
      dsimp only [b]
      split_ifs <;> norm_num
    have hmod2 : (sum7 + 3) % 2 = 0 := by
      have := hb_odd 0; have := hb_odd 1; have := hb_odd 2; have := hb_odd 3
      have := hb_odd 4; have := hb_odd 5; have := hb_odd 6
      dsimp only [sum7]
      omega
    have hkk : mkOdd31Vec k mask k = if (sum7 + 3) % 4 = 0 then 3 else -3 := by
      simp only [mkOdd31Vec, ↓reduceIte]
      rfl
    rw [hkk, hs7]
    split_ifs <;> omega
  exact ⟨hk_pm3, hsucc, hpar, hsum4, h0⟩

private lemma fin128_reconstruct :
    ∀ m : Fin 128, (∑ j : Fin 7, if ((m.val >>> j.val) &&& 1) == 1 then 2 ^ j.val else 0) = m.val := by
  decide +kernel

private lemma mkOdd31Vec_inj (k k' : Fin 8) (m m' : Fin 128)
    (heq : mkOdd31Vec k m = mkOdd31Vec k' m') : k = k' ∧ m = m' := by
  have hk : k = k' := by
    by_contra hne
    obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hne
    have h1 := (mkOdd31Vec_props k m).1
    have h2 := (mkOdd31Vec_props k' m').2.1 j
    rw [hj, ← heq] at h2
    rcases h1 with h1 | h1 <;> split_ifs at h2 <;> omega
  subst hk
  refine ⟨rfl, ?_⟩
  ext
  have hbits : ∀ j : Fin 7,
      (((m.val >>> j.val) &&& 1) == 1) = (((m'.val >>> j.val) &&& 1) == 1) := by
    intro j
    have h1 := (mkOdd31Vec_props k m).2.1 j
    have h2 := (mkOdd31Vec_props k m').2.1 j
    rw [heq] at h1
    rw [h1] at h2
    cases ha : ((m.val >>> j.val) &&& 1) == 1 <;>
      cases hb : ((m'.val >>> j.val) &&& 1) == 1 <;>
      simp only [ha, hb, Bool.false_eq_true, ↓reduceIte] at h2 <;>
      first | rfl | omega
  rw [← fin128_reconstruct m, ← fin128_reconstruct m']
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hbits j]

private lemma nodup_product_pair {α β : Type*} {la : List α} {lb : α → List β}
    (ha : la.Nodup) (hb : ∀ a ∈ la, (lb a).Nodup) :
    (la.flatMap fun a => (lb a).map fun b => (a, b)).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨fun a ha_mem => (hb a ha_mem).map (fun _ _ h => (Prod.ext_iff.mp h).2), ?_⟩
  refine ha.imp fun {a₁ a₂} hne x hx₁ hx₂ => ?_
  rw [List.mem_map] at hx₁ hx₂
  rcases hx₁ with ⟨_, _, rfl⟩
  rcases hx₂ with ⟨_, _, heq⟩
  exact hne (Prod.ext_iff.mp heq).1.symm

private lemma e8Norm4UList_nodup : e8Norm4UList.Nodup := by
  have h2222_nd : uEven2222List.Nodup := by
    let pm2 : List ℤ := [2, -2]
    have hpm2 : pm2.Nodup := by decide
    let idxList :=
      (List.finRange 8).flatMap fun a =>
        ((List.finRange 8).filter (fun b => a < b)).flatMap fun b =>
          ((List.finRange 8).filter (fun c => b < c)).flatMap fun c =>
            ((List.finRange 8).filter (fun d => c < d)).flatMap fun d =>
              pm2.flatMap fun s0 =>
                pm2.flatMap fun s1 =>
                  pm2.flatMap fun s2 =>
                    pm2.map fun s3 => (a, b, c, d, s0, s1, s2, s3)
    have hidx_nd : idxList.Nodup := by
      let ls23 := pm2.flatMap fun s2 => pm2.map fun s3 => (s2, s3)
      have hs23 : ls23.Nodup := nodup_product_pair hpm2 fun _ _ => hpm2
      let ls123 := pm2.flatMap fun s1 => ls23.map fun r => (s1, r)
      have hs123 : ls123.Nodup := nodup_product_pair hpm2 fun _ _ => hs23
      let ls0123 := pm2.flatMap fun s0 => ls123.map fun r => (s0, r)
      have hs0123 : ls0123.Nodup := nodup_product_pair hpm2 fun _ _ => hs123
      let ld := fun c : Fin 8 =>
        ((List.finRange 8).filter (fun d => c < d)).flatMap fun d => ls0123.map fun r => (d, r)
      have hd : ∀ c : Fin 8, (ld c).Nodup := fun c =>
        nodup_product_pair ((List.nodup_finRange 8).filter _) fun _ _ => hs0123
      let lc := fun b : Fin 8 =>
        ((List.finRange 8).filter (fun c => b < c)).flatMap fun c => (ld c).map fun r => (c, r)
      have hc : ∀ b : Fin 8, (lc b).Nodup := fun b =>
        nodup_product_pair ((List.nodup_finRange 8).filter _) fun c _ => hd c
      let lb := fun a : Fin 8 =>
        ((List.finRange 8).filter (fun b => a < b)).flatMap fun b => (lc b).map fun r => (b, r)
      have hb : ∀ a : Fin 8, (lb a).Nodup := fun a =>
        nodup_product_pair ((List.nodup_finRange 8).filter _) fun b _ => hc b
      let idxList' :=
        (List.finRange 8).flatMap fun a => (lb a).map fun r => (a, r)
      have hidx' : idxList'.Nodup :=
        nodup_product_pair (List.nodup_finRange 8) fun a _ => hb a
      have heq' : idxList = idxList' := by
        simp [idxList, idxList', lb, lc, ld, ls0123, ls123, ls23, List.map_flatMap]
        rfl
      rwa [heq']
    have hidx_bounds : ∀ t ∈ idxList,
        t.1 < t.2.1 ∧ t.2.1 < t.2.2.1 ∧ t.2.2.1 < t.2.2.2.1 ∧
        t.2.2.2.2.1 ≠ 0 ∧ t.2.2.2.2.2.1 ≠ 0 ∧ t.2.2.2.2.2.2.1 ≠ 0 ∧ t.2.2.2.2.2.2.2 ≠ 0 := by
      intro t ht
      simp only [idxList, pm2, List.mem_flatMap, List.mem_filter, List.mem_map,
        List.mem_finRange, true_and, decide_eq_true_eq, List.mem_cons,
        List.not_mem_nil, or_false] at ht
      rcases ht with ⟨a, b, hab, c, hbc, d, hcd, s0, hs0, s1, hs1, s2, hs2, s3, hs3, rfl⟩
      refine ⟨hab, hbc, hcd, ?_, ?_, ?_, ?_⟩
      · rcases hs0 with rfl | rfl <;> norm_num
      · rcases hs1 with rfl | rfl <;> norm_num
      · rcases hs2 with rfl | rfl <;> norm_num
      · rcases hs3 with rfl | rfl <;> norm_num
    have hmap_eq : uEven2222List =
        idxList.map (fun t => mk2222Vec t.1 t.2.1 t.2.2.1 t.2.2.2.1
          t.2.2.2.2.1 t.2.2.2.2.2.1 t.2.2.2.2.2.2.1 t.2.2.2.2.2.2.2) := by
      simp [uEven2222List, idxList, pm2, List.map_flatMap]
    rw [hmap_eq, List.nodup_map_iff_inj_on hidx_nd]
    intro t1 ht1 t2 ht2 heq
    have hk1 := hidx_bounds t1 ht1
    have hk2 := hidx_bounds t2 ht2
    rcases t1 with ⟨a1, b1, c1, d1, p1, q1, r1, s1⟩
    rcases t2 with ⟨a2, b2, c2, d2, p2, q2, r2, s2⟩
    have hres := mk2222Vec_inj a1 b1 c1 d1 hk1.1 hk1.2.1 hk1.2.2.1
      a2 b2 c2 d2 hk2.1 hk2.2.1 hk2.2.2.1
      p1 q1 r1 s1 p2 q2 r2 s2
      hk1.2.2.2.1 hk1.2.2.2.2.1 hk1.2.2.2.2.2.1 hk1.2.2.2.2.2.2
      hk2.2.2.2.1 hk2.2.2.2.2.1 hk2.2.2.2.2.2.1 hk2.2.2.2.2.2.2 heq
    rcases hres with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rfl
  let oddList := (List.finRange 8).flatMap fun k => (List.finRange 128).map fun mask => mkOdd31Vec k mask
  have hodd_nd : oddList.Nodup := by
    let pairs := (List.finRange 8).flatMap fun k => (List.finRange 128).map fun mask => (k, mask)
    have hp_nd : pairs.Nodup :=
      nodup_product_pair (List.nodup_finRange 8) fun _ _ => List.nodup_finRange 128
    have hmap : oddList = pairs.map (fun km => mkOdd31Vec km.1 km.2) := by
      simp [oddList, pairs, List.map_flatMap]
      rfl
    rw [hmap]
    refine hp_nd.map ?_
    rintro ⟨k1, m1⟩ ⟨k2, m2⟩ h
    have := mkOdd31Vec_inj k1 k2 m1 m2 h
    exact Prod.ext this.1 this.2
  have hdisj_12 : List.Disjoint uEven4List uEven2222List := by
    intro u hu1 hu2
    have hm1 : ∃ i, u i = 4 ∨ u i = -4 := by
      have : uEven4List.all (fun v => (List.finRange 8).any (fun i => v i == 4 || v i == -4)) = true := by
        decide +kernel
      simpa using List.all_eq_true.mp this u hu1
    have hb2 : ∀ i, u i = 0 ∨ u i = 2 ∨ u i = -2 := by
      simp only [uEven2222List, List.mem_flatMap, List.mem_map] at hu2
      rcases hu2 with ⟨a, _, b, _, c, _, d, _, s0, hs0, s1, hs1, s2, hs2, s3, hs3, rfl⟩
      intro i
      simp only [mk2222Vec]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs0 hs1 hs2 hs3
      split_ifs <;> simp [hs0, hs1, hs2, hs3]
    rcases hm1 with ⟨i, hi⟩
    rcases hb2 i with h | h | h <;> omega
  have heven4_ev : ∀ u ∈ uEven4List, u 0 % 2 = 0 := by
    have : uEven4List.all (fun u => u 0 % 2 == 0) = true := by decide +kernel
    intro u hu; simpa using List.all_eq_true.mp this u hu
  have heven2_ev : ∀ u ∈ uEven2222List, u 0 % 2 = 0 := by
    intro u hu
    simp only [uEven2222List, List.mem_flatMap, List.mem_map] at hu
    rcases hu with ⟨a, _, b, _, c, _, d, _, s0, hs0, s1, hs1, s2, hs2, s3, hs3, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs0 hs1 hs2 hs3
    simp only [mk2222Vec]
    split_ifs
    · rcases hs0 with rfl | rfl <;> norm_num
    · rcases hs1 with rfl | rfl <;> norm_num
    · rcases hs2 with rfl | rfl <;> norm_num
    · rcases hs3 with rfl | rfl <;> norm_num
    · norm_num
  have hodd_odd : ∀ u ∈ oddList, u 0 % 2 ≠ 0 := by
    intro u hu
    simp only [oddList, List.mem_flatMap, List.mem_map] at hu
    rcases hu with ⟨k, _, m, _, rfl⟩
    exact (mkOdd31Vec_props k m).2.2.2.2
  have hdisj_12_3 : List.Disjoint (uEven4List ++ uEven2222List) oddList := by
    intro u hu12 hu3
    have h1 : u 0 % 2 = 0 := by
      rcases List.mem_append.mp hu12 with h | h
      · exact heven4_ev u h
      · exact heven2_ev u h
    exact hodd_odd u hu3 h1
  unfold e8Norm4UList
  exact ((uEven4_nodup.append h2222_nd hdisj_12).append hodd_nd hdisj_12_3)

private lemma e8Norm4UList_all_props :
    ∀ u ∈ e8Norm4UList,
      (∀ i : Fin 8, (u i - u 7) % 2 = 0) ∧ (∑ i : Fin 8, u i) % 4 = 0 ∧
      (∑ i : Fin 8, (u i) ^ 2) = 16 := by
  intro u hu
  simp only [e8Norm4UList, List.mem_append] at hu
  rcases hu with (h1 | h2) | h3
  · have hk : uEven4List.all (fun v => decide ((∀ i : Fin 8, (v i - v 7) % 2 = 0) ∧
        (∑ i : Fin 8, v i) % 4 = 0 ∧ (∑ i : Fin 8, (v i) ^ 2) = 16)) = true := by decide +kernel
    simpa using List.all_eq_true.mp hk u h1
  · simp only [uEven2222List, List.mem_flatMap, List.mem_filter, List.mem_map] at h2
    rcases h2 with ⟨a, _, b, ⟨_, hab⟩, c, ⟨_, hbc⟩, d, ⟨_, hcd⟩,
      s0, hs0, s1, hs1, s2, hs2, s3, hs3, rfl⟩
    simp only [decide_eq_true_eq] at hab hbc hcd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs0 hs1 hs2 hs3
    have hpar : ∀ i : Fin 8, mk2222Vec a b c d s0 s1 s2 s3 i % 2 = 0 := by
      intro i; simp only [mk2222Vec]
      rcases hs0 with rfl | rfl <;> rcases hs1 with rfl | rfl <;>
        rcases hs2 with rfl | rfl <;> rcases hs3 with rfl | rfl <;> split_ifs <;> norm_num
    refine ⟨fun i => by have := hpar i; have := hpar 7; omega, ?_, ?_⟩
    · have ha_ne_b : a ≠ b := ne_of_lt hab
      have ha_ne_c : a ≠ c := ne_of_lt (lt_trans hab hbc)
      have ha_ne_d : a ≠ d := ne_of_lt (lt_trans (lt_trans hab hbc) hcd)
      have hb_ne_c : b ≠ c := ne_of_lt hbc
      have hb_ne_d : b ≠ d := ne_of_lt (lt_trans hbc hcd)
      have hc_ne_d : c ≠ d := ne_of_lt hcd
      have hsplit : ∀ i : Fin 8, mk2222Vec a b c d s0 s1 s2 s3 i =
          (if i = a then s0 else 0) + (if i = b then s1 else 0) +
          (if i = c then s2 else 0) + (if i = d then s3 else 0) := by
        intro i
        simp only [mk2222Vec]
        by_cases ha : i = a
        · subst ha; simp [ha_ne_b, ha_ne_c, ha_ne_d]
        · by_cases hb : i = b
          · subst hb; simp [ha, hb_ne_c, hb_ne_d]
          · by_cases hc : i = c
            · subst hc; simp [ha, hb, hc_ne_d]
            · by_cases hd : i = d
              · subst hd; simp [ha, hb, hc]
              · simp [ha, hb, hc, hd]
      have hsum : (∑ i : Fin 8, mk2222Vec a b c d s0 s1 s2 s3 i) = s0 + s1 + s2 + s3 := by
        simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [hsum]
      rcases hs0 with rfl | rfl <;> rcases hs1 with rfl | rfl <;>
        rcases hs2 with rfl | rfl <;> rcases hs3 with rfl | rfl <;> norm_num
    · have ha_ne_b : a ≠ b := ne_of_lt hab
      have ha_ne_c : a ≠ c := ne_of_lt (lt_trans hab hbc)
      have ha_ne_d : a ≠ d := ne_of_lt (lt_trans (lt_trans hab hbc) hcd)
      have hb_ne_c : b ≠ c := ne_of_lt hbc
      have hb_ne_d : b ≠ d := ne_of_lt (lt_trans hbc hcd)
      have hc_ne_d : c ≠ d := ne_of_lt hcd
      have hsplit2 : ∀ i : Fin 8, (mk2222Vec a b c d s0 s1 s2 s3 i) ^ 2 =
          (if i = a then s0 ^ 2 else 0) + (if i = b then s1 ^ 2 else 0) +
          (if i = c then s2 ^ 2 else 0) + (if i = d then s3 ^ 2 else 0) := by
        intro i
        simp only [mk2222Vec]
        by_cases ha : i = a
        · subst ha; simp [ha_ne_b, ha_ne_c, ha_ne_d]
        · by_cases hb : i = b
          · subst hb; simp [ha, hb_ne_c, hb_ne_d]
          · by_cases hc : i = c
            · subst hc; simp [ha, hb, hc_ne_d]
            · by_cases hd : i = d
              · subst hd; simp [ha, hb, hc]
              · simp [ha, hb, hc, hd]
      have hsum : (∑ i : Fin 8, (mk2222Vec a b c d s0 s1 s2 s3 i) ^ 2) =
          s0 ^ 2 + s1 ^ 2 + s2 ^ 2 + s3 ^ 2 := by
        simp_rw [hsplit2, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [hsum]
      rcases hs0 with rfl | rfl <;> rcases hs1 with rfl | rfl <;>
        rcases hs2 with rfl | rfl <;> rcases hs3 with rfl | rfl <;> norm_num
  · simp only [List.mem_flatMap, List.mem_map] at h3
    rcases h3 with ⟨k, _, m, _, rfl⟩
    have hp := mkOdd31Vec_props k m
    refine ⟨hp.2.2.1, hp.2.2.2.1, ?_⟩
    have hsq : ∑ i : Fin 8, (mkOdd31Vec k m i) ^ 2 =
        (mkOdd31Vec k m k) ^ 2 + ∑ j : Fin 7, (mkOdd31Vec k m (k.succAbove j)) ^ 2 :=
      Fin.sum_univ_succAbove _ k
    rw [hsq]
    have hk9 : (mkOdd31Vec k m k) ^ 2 = 9 := by
      rcases hp.1 with h | h <;> rw [h] <;> norm_num
    have hj1 : ∀ j : Fin 7, (mkOdd31Vec k m (k.succAbove j)) ^ 2 = 1 := fun j => by
      rw [hp.2.1 j]; split_ifs <;> norm_num
    simp [hk9, hj1]

private lemma sum_two_pow_lt (q : ℕ → Bool) :
    ∀ k : ℕ, (∑ j ∈ Finset.range k, if q j then 2 ^ j else 0) < 2 ^ k
  | 0 => by simp
  | k + 1 => by
    rw [Finset.sum_range_succ, pow_succ']
    have ih := sum_two_pow_lt q k
    split_ifs <;> omega

private lemma sum_two_pow_bit (q : ℕ → Bool) (k i : ℕ) :
    (((∑ j ∈ Finset.range k, if q j then 2 ^ j else 0) >>> i) &&& 1 == 1) =
      (decide (i < k) && q i) := by
  have hmod : ∀ k : ℕ,
      ((∑ j ∈ Finset.range k, if q j then 2 ^ j else 0) / 2 ^ i) % 2 =
        if i < k ∧ q i = true then 1 else 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      set S := ∑ j ∈ Finset.range k, if q j then 2 ^ j else 0
      have hlt : S < 2 ^ k := sum_two_pow_lt q k
      have hlt1 : S + (if q k then 2 ^ k else 0) < 2 ^ (k + 1) := by
        rw [pow_succ']; split_ifs <;> omega
      rcases lt_trichotomy i k with hik | rfl | hki
      · have hik1 : i < k + 1 := Nat.lt_succ_of_lt hik
        have hdiv : 2 ^ i * (2 * 2 ^ (k - i - 1)) = 2 ^ k := by
          rw [← pow_succ', ← pow_add, show i + (k - i - 1 + 1) = k by omega]
        by_cases hqk : q k = true
        · simp only [hqk, ↓reduceIte]
          rw [← hdiv, mul_comm (2 ^ i) _, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide))]
          rw [Nat.add_mul_mod_self_left]
          simpa [hik, hik1] using ih
        · simp only [hqk, Bool.false_eq_true, ↓reduceIte, add_zero]
          simpa [hik, hik1] using ih
      · have hi2 : i < i + 1 := Nat.lt_succ_self i
        by_cases hqi : q i = true
        · simp only [hqi, ↓reduceIte]
          rw [Nat.add_div_right _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt hlt]
          simp [hi2]
        · simp only [hqi, Bool.false_eq_true, ↓reduceIte, add_zero]
          rw [Nat.div_eq_of_lt hlt]
          simp [hi2]
      · have hik1 : ¬ i < k + 1 := by omega
        have hpow_le : 2 ^ (k + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [Nat.div_eq_of_lt (lt_of_lt_of_le hlt1 hpow_le)]
        simp [hik1]
  have h1 := hmod k
  simp only [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
  rcases Nat.mod_two_eq_zero_or_one ((∑ j ∈ Finset.range k, if q j then 2 ^ j else 0) / 2 ^ i) with h0 | h1' <;>
    by_cases hik : i < k <;> by_cases hqi : q i = true <;> simp [hik, hqi] at h1 ⊢ <;> omega

private lemma finRange8_pairwise_lt : (List.finRange 8).Pairwise (· < ·) := by decide

private lemma list_len4_eq {α : Type*} (L : List α) (h : L.length = 4) :
    ∃ a b c d, L = [a, b, c, d] := by
  rcases L with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, t⟩⟩⟩⟩⟩
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · exact ⟨a, b, c, d, rfl⟩
  · simp at h

private lemma finset_card4_fin8 (p : Fin 8 → Bool)
    (hp : (List.finRange 8).countP (fun i => p i) = 4) :
    ∃ a b c d : Fin 8, a < b ∧ b < c ∧ c < d ∧
      (∀ i : Fin 8, p i = true ↔ i = a ∨ i = b ∨ i = c ∨ i = d) := by
  let L := (List.finRange 8).filter (fun i => p i)
  have hlen : L.length = 4 := by
    dsimp only [L]
    rw [← List.countP_eq_length_filter]
    exact hp
  have hpw : L.Pairwise (· < ·) := finRange8_pairwise_lt.filter _
  obtain ⟨a, b, c, d, hL⟩ := list_len4_eq L hlen
  rw [hL] at hpw
  rcases List.pairwise_cons.mp hpw with ⟨ha, hpw'⟩
  rcases List.pairwise_cons.mp hpw' with ⟨hb, hpw''⟩
  rcases List.pairwise_cons.mp hpw'' with ⟨hc, _⟩
  refine ⟨a, b, c, d, ha b (by simp), hb c (by simp), hc d (by simp), fun i => ?_⟩
  have hmem : i ∈ L ↔ p i = true := by
    simp [L, List.mem_filter, List.mem_finRange]
  rw [← hmem, hL]
  simp only [List.mem_cons, List.not_mem_nil, or_false]

private lemma u_mem_e8Norm4UList (u : Fin 8 → ℤ)
    (hpar : ∀ i : Fin 8, (u i - u 7) % 2 = 0)
    (hsum4 : (∑ i : Fin 8, u i) % 4 = 0)
    (hsq : ∑ i : Fin 8, (u i) ^ 2 = 16) :
    u ∈ e8Norm4UList := by
  by_cases hev : u 7 % 2 = 0
  · have h2 : ∀ i : Fin 8, u i % 2 = 0 := fun i => by have := hpar i; omega
    let v : Fin 8 → ℤ := fun i => u i / 2
    have hv_eq : ∀ i : Fin 8, u i = 2 * v i := fun i => by
      have := h2 i
      dsimp only [v]
      omega
    have hvsq : ∑ i : Fin 8, (v i) ^ 2 = 4 := by
      have h4 : ∑ i : Fin 8, 4 * (v i) ^ 2 = 16 := by
        calc ∑ i : Fin 8, 4 * (v i) ^ 2 = ∑ i : Fin 8, (u i) ^ 2 := by
              refine Finset.sum_congr rfl fun i _ => ?_; rw [hv_eq i]; ring
          _ = 16 := hsq
      rw [← Finset.mul_sum] at h4; omega
    have hv_le : ∀ i : Fin 8, (v i) ^ 2 ≤ 4 := fun i => by
      have hnonneg : ∀ j : Fin 8, 0 ≤ (v j) ^ 2 := fun j => sq_nonneg _
      have := Finset.single_le_sum (fun j _ => hnonneg j) (Finset.mem_univ i)
      omega
    by_cases hex4 : ∃ k : Fin 8, (v k) ^ 2 = 4
    · rcases hex4 with ⟨k, hk⟩
      have hrest : ∑ j ∈ Finset.univ.erase k, (v j) ^ 2 = 0 := by
        have := Finset.add_sum_erase (Finset.univ : Finset (Fin 8)) (fun j => (v j) ^ 2) (Finset.mem_univ k)
        omega
      have hz : ∀ j : Fin 8, j ≠ k → v j = 0 := fun j hne => by
        have hmem : j ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩
        have h0 := Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (v i)) |>.1 hrest j hmem
        exact sq_eq_zero_iff.mp h0
      have hvk : v k = 2 ∨ v k = -2 := by
        have hm : (v k - 2) * (v k + 2) = 0 := by nlinarith
        rcases mul_eq_zero.mp hm with h | h <;> [left; right] <;> omega
      have hu_eq : u = Pi.single k (if v k = 2 then 4 else -4) := by
        ext j
        by_cases hjk : j = k
        · subst hjk; rw [hv_eq j, Pi.single_eq_same]; rcases hvk with h | h <;> simp [h]
        · rw [hv_eq j, hz j hjk, Pi.single_eq_of_ne hjk]; ring
      rw [hu_eq]
      simp only [e8Norm4UList, List.mem_append]
      left; left
      simp only [uEven4List, List.mem_flatMap, List.mem_finRange, List.mem_map, List.mem_cons,
        List.not_mem_nil, or_false, true_and]
      rcases hvk with h | h <;> refine ⟨k, ?_⟩
      · exact ⟨4, Or.inl rfl, by simp [h]⟩
      · exact ⟨-4, Or.inr rfl, by simp [h]⟩
    · have hv_01 : ∀ i : Fin 8, v i = 0 ∨ v i = 1 ∨ v i = -1 := fun i => by
        have := hv_le i
        have hne4 : (v i) ^ 2 ≠ 4 := fun h => hex4 ⟨i, h⟩
        have hb : -2 ≤ v i ∧ v i ≤ 2 := ⟨by nlinarith, by nlinarith⟩
        rcases (by omega : v i = -2 ∨ v i = -1 ∨ v i = 0 ∨ v i = 1 ∨ v i = 2) with h | h | h | h | h
        · exact absurd (by rw [h]; norm_num) hne4
        · right; right; exact h
        · left; exact h
        · right; left; exact h
        · exact absurd (by rw [h]; norm_num) hne4
      have hcnt4 : (List.finRange 8).countP (fun i => decide (v i ≠ 0)) = 4 := by
        have hsum_ind : ∑ i : Fin 8, (if v i ≠ 0 then (1 : ℤ) else 0) = 4 := by
          calc ∑ i : Fin 8, (if v i ≠ 0 then (1 : ℤ) else 0) = ∑ i : Fin 8, (v i) ^ 2 := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rcases hv_01 i with h | h | h <;> simp [h]
            _ = 4 := hvsq
        have hcp : ((List.finRange 8).countP (fun i => decide (v i ≠ 0)) : ℤ) =
            ∑ i : Fin 8, (if v i ≠ 0 then (1 : ℤ) else 0) := by
          have hcard : (Finset.univ.filter fun i : Fin 8 => v i ≠ 0).card =
              ((List.finRange 8).filter (fun i => decide (v i ≠ 0))).length := by
            rw [← List.toFinset_card_of_nodup ((List.nodup_finRange 8).filter (fun i => decide (v i ≠ 0)))]
            refine congrArg Finset.card ?_
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset,
              List.mem_filter, List.mem_finRange, decide_eq_true_eq]
          rw [List.countP_eq_length_filter, ← hcard]
          simp [Finset.sum_ite]
        omega
      obtain ⟨a, b, c, d, hab, hbc, hcd, hiff⟩ := finset_card4_fin8 (fun i => decide (v i ≠ 0)) hcnt4
      have hu_eq : u = mk2222Vec a b c d (u a) (u b) (u c) (u d) := by
        ext i
        simp only [mk2222Vec]
        by_cases ha : i = a
        · subst ha; simp
        · by_cases hb : i = b
          · subst hb; simp [ha]
          · by_cases hc : i = c
            · subst hc; simp [ha, hb]
            · by_cases hd : i = d
              · subst hd; simp [ha, hb, hc]
              · simp only [ha, hb, hc, hd, ↓reduceIte]
                have hnot : ¬ (decide (v i ≠ 0) = true) := by
                  rw [hiff i]; simp [ha, hb, hc, hd]
                have hv0 : v i = 0 := by simpa using hnot
                rw [hv_eq i, hv0, mul_zero]
      have hua : u a = 2 ∨ u a = -2 := by
        have hve := hv_eq a
        have hne0 : v a ≠ 0 := by simpa using (hiff a).2 (Or.inl rfl)
        rcases hv_01 a with h | h | h
        · exact absurd h hne0
        · left; omega
        · right; omega
      have hub : u b = 2 ∨ u b = -2 := by
        have hve := hv_eq b
        have hne0 : v b ≠ 0 := by simpa using (hiff b).2 (Or.inr (Or.inl rfl))
        rcases hv_01 b with h | h | h
        · exact absurd h hne0
        · left; omega
        · right; omega
      have huc : u c = 2 ∨ u c = -2 := by
        have hve := hv_eq c
        have hne0 : v c ≠ 0 := by simpa using (hiff c).2 (Or.inr (Or.inr (Or.inl rfl)))
        rcases hv_01 c with h | h | h
        · exact absurd h hne0
        · left; omega
        · right; omega
      have hud : u d = 2 ∨ u d = -2 := by
        have hve := hv_eq d
        have hne0 : v d ≠ 0 := by simpa using (hiff d).2 (Or.inr (Or.inr (Or.inr rfl)))
        rcases hv_01 d with h | h | h
        · exact absurd h hne0
        · left; omega
        · right; omega
      rw [hu_eq]
      simp only [e8Norm4UList, List.mem_append]
      left; right
      simp only [uEven2222List, List.mem_flatMap, List.mem_finRange, List.mem_filter,
        List.mem_map, decide_eq_true_eq, true_and, List.mem_cons, List.not_mem_nil, or_false]
      exact ⟨a, b, hab, c, hbc, d, hcd, u a, hua, u b, hub, u c, huc, u d, hud, rfl⟩
  · have hodd : ∀ i : Fin 8, u i % 2 ≠ 0 := fun i => by have := hpar i; omega
    have hge1 : ∀ i : Fin 8, 1 ≤ (u i) ^ 2 := fun i => by
      have hi := hodd i
      have hne0 : u i ≠ 0 := fun h => hi (by simp [h])
      rcases (by omega : u i ≤ -1 ∨ 1 ≤ u i) with h | h <;> nlinarith
    have hle16 : ∀ i : Fin 8, (u i) ^ 2 ≤ 16 := fun i => by
      have := Finset.single_le_sum (fun j _ => sq_nonneg (u j)) (Finset.mem_univ i)
      omega
    have hcases : ∀ i : Fin 8, (u i) ^ 2 = 1 ∨ (u i) ^ 2 = 9 := fun i => by
      have hi := hodd i
      have h16 := hle16 i
      have hb : -4 ≤ u i ∧ u i ≤ 4 := ⟨by nlinarith, by nlinarith⟩
      rcases (by omega : u i = -3 ∨ u i = -1 ∨ u i = 1 ∨ u i = 3) with h | h | h | h <;>
        [right; left; left; right] <;> rw [h] <;> norm_num
    have hex9 : ∃ k : Fin 8, (u k) ^ 2 = 9 := by
      by_contra hno
      have hall1 : ∀ i : Fin 8, (u i) ^ 2 = 1 := fun i => by
        rcases hcases i with h | h
        · exact h
        · exact absurd ⟨i, h⟩ hno
      have hsum8 : ∑ i : Fin 8, (u i) ^ 2 = 8 := by simp [hall1]
      omega
    rcases hex9 with ⟨k, hk9⟩
    have hrest1 : ∀ j : Fin 8, j ≠ k → (u j) ^ 2 = 1 := fun j hj => by
      by_contra hne1
      have hj9 : (u j) ^ 2 = 9 := by rcases hcases j with h | h; exact absurd h hne1; exact h
      have htwo : (u k) ^ 2 + (u j) ^ 2 ≤ ∑ i : Fin 8, (u i) ^ 2 := by
        have : (u k) ^ 2 + (u j) ^ 2 = ∑ i ∈ ({k, j} : Finset (Fin 8)), (u i) ^ 2 := by
          rw [Finset.sum_pair hj.symm]
        rw [this]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
      omega
    have hj_pm1 : ∀ j : Fin 7, u (k.succAbove j) = 1 ∨ u (k.succAbove j) = -1 := fun j => by
      have hne : k.succAbove j ≠ k := Fin.succAbove_ne k j
      have h1 := hrest1 (k.succAbove j) hne
      have hm : (u (k.succAbove j) - 1) * (u (k.succAbove j) + 1) = 0 := by nlinarith
      rcases mul_eq_zero.mp hm with h | h <;> [left; right] <;> omega
    let q7 : ℕ → Bool := fun j => if h : j < 7 then decide (u (k.succAbove ⟨j, h⟩) = 1) else false
    let mval : ℕ := ∑ j ∈ Finset.range 7, if q7 j then 2 ^ j else 0
    have hm_lt : mval < 128 := by simpa [mval] using sum_two_pow_lt q7 7
    have hbit : ∀ j : Fin 7, (((mval >>> j.val) &&& 1) == 1) = decide (u (k.succAbove j) = 1) := by
      intro j
      have := sum_two_pow_bit q7 7 j.val
      simpa [mval, q7, j.isLt] using this
    have hu_eq : u = mkOdd31Vec k ⟨mval, hm_lt⟩ := by
      have hsucc : ∀ j : Fin 7, mkOdd31Vec k ⟨mval, hm_lt⟩ (k.succAbove j) = u (k.succAbove j) := by
        intro j
        rw [(mkOdd31Vec_props k ⟨mval, hm_lt⟩).2.1 j, hbit j]
        rcases hj_pm1 j with h | h <;> simp [h]
      have hk_eq : mkOdd31Vec k ⟨mval, hm_lt⟩ k = u k := by
        have hs1 := (mkOdd31Vec_props k ⟨mval, hm_lt⟩).2.2.2.1
        have hsum_rest : ∑ j : Fin 7, mkOdd31Vec k ⟨mval, hm_lt⟩ (k.succAbove j) =
            ∑ j : Fin 7, u (k.succAbove j) := Finset.sum_congr rfl fun j _ => hsucc j
        have hsplit1 : ∑ i : Fin 8, mkOdd31Vec k ⟨mval, hm_lt⟩ i =
            mkOdd31Vec k ⟨mval, hm_lt⟩ k + ∑ j : Fin 7, mkOdd31Vec k ⟨mval, hm_lt⟩ (k.succAbove j) :=
          Fin.sum_univ_succAbove _ k
        have hsplit2 : ∑ i : Fin 8, u i = u k + ∑ j : Fin 7, u (k.succAbove j) :=
          Fin.sum_univ_succAbove _ k
        rw [hsplit1, hsum_rest] at hs1
        rw [hsplit2] at hsum4
        have hmk3 := (mkOdd31Vec_props k ⟨mval, hm_lt⟩).1
        have huk3 : u k = 3 ∨ u k = -3 := by
          have hm : (u k - 3) * (u k + 3) = 0 := by nlinarith
          rcases mul_eq_zero.mp hm with h | h <;> [left; right] <;> omega
        rcases hmk3 with ha | ha <;> rcases huk3 with hb | hb <;> omega
      ext i
      by_cases hik : i = k
      · rw [hik, hk_eq]
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik
        exact (hsucc j).symm
    rw [hu_eq]
    simp only [e8Norm4UList, List.mem_append]
    right
    simp only [List.mem_flatMap, List.mem_finRange, List.mem_map, true_and]
    exact ⟨k, ⟨mval, hm_lt⟩, rfl⟩

/-- **CRY-272 (`q8 = 4` complete `2,160`-vector theorem):**
`e8Norm4List` has exact length `2160`, no duplicates, and contains `y` iff `Ten.q8 y = 4`. -/
theorem e8Norm4List_complete :
    e8Norm4List.length = 2160 ∧ e8Norm4List.Nodup ∧
    (∀ y : Fin 8 → ℤ, Ten.q8 y = 4 ↔ y ∈ e8Norm4List) := by
  have hlen : e8Norm4List.length = 2160 := by
    simp [e8Norm4List, e8Norm4UList_len_chk]
  have hrt := Physics.SpaceTime.Core.mat_eq_of_bool R_2Z_identities_chk.1
  have hadjL := Physics.SpaceTime.Core.mat_eq_of_bool R_2Z_identities_chk.2.1
  have hadjR := Physics.SpaceTime.Core.mat_eq_of_bool R_2Z_identities_chk.2.2
  have h4q : ∀ y : Fin 8 → ℤ, ∑ i : Fin 8, ((R_2Z *ᵥ y) i) ^ 2 = 4 * Ten.q8 y := by
    intro y
    have hcalc : (R_2Z *ᵥ y) ⬝ᵥ (R_2Z *ᵥ y) = 4 * Ten.q8 y := by
      calc (R_2Z *ᵥ y) ⬝ᵥ (R_2Z *ᵥ y)
          = (y ᵥ* R_2Zᵀ) ⬝ᵥ (R_2Z *ᵥ y) := by rw [Matrix.vecMul_transpose]
        _ = y ⬝ᵥ (R_2Zᵀ *ᵥ (R_2Z *ᵥ y)) := (Matrix.dotProduct_mulVec _ _ _).symm
        _ = y ⬝ᵥ ((R_2Zᵀ * R_2Z) *ᵥ y) := by rw [← Matrix.mulVec_mulVec]
        _ = y ⬝ᵥ (((4 : ℤ) • Ten.E8lit) *ᵥ y) := by rw [hrt]
        _ = 4 * Ten.q8 y := by
            unfold Ten.q8
            rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    simpa [dotProduct, sq] using hcalc
  have hdiv : ∀ u ∈ e8Norm4UList, ∀ i : Fin 8, (R_2Z_adj *ᵥ u) i % 4 = 0 := fun u hu =>
    e8Norm4_4_div_mod4 u (e8Norm4UList_all_props u hu).1 (e8Norm4UList_all_props u hu).2.1
  have hinv_u : ∀ u ∈ e8Norm4UList, R_2Z *ᵥ (fun i => (R_2Z_adj *ᵥ u) i / 4) = u := by
    intro u hu
    have hmul : R_2Z *ᵥ (R_2Z_adj *ᵥ u) = (4 : ℤ) • u := by
      rw [Matrix.mulVec_mulVec, hadjR, Matrix.smul_mulVec, Matrix.one_mulVec]
    ext i
    have hi := congrFun hmul i
    have h4v : (4 : ℤ) • (fun j => (R_2Z_adj *ᵥ u) j / 4) = R_2Z_adj *ᵥ u := by
      ext j
      have hd := hdiv u hu j
      simp only [Pi.smul_apply, smul_eq_mul]
      omega
    have hmul' : (4 : ℤ) * (R_2Z *ᵥ (fun j => (R_2Z_adj *ᵥ u) j / 4)) i = 4 * u i := by
      calc (4 : ℤ) * (R_2Z *ᵥ (fun j => (R_2Z_adj *ᵥ u) j / 4)) i
          = (R_2Z *ᵥ ((4 : ℤ) • fun j => (R_2Z_adj *ᵥ u) j / 4)) i := by
              rw [Matrix.mulVec_smul]; simp
        _ = (R_2Z *ᵥ (R_2Z_adj *ᵥ u)) i := by rw [h4v]
        _ = 4 * u i := by simpa using hi
    omega
  have hnd : e8Norm4List.Nodup := by
    unfold e8Norm4List
    rw [List.nodup_map_iff_inj_on e8Norm4UList_nodup]
    intro u1 hu1 u2 hu2 heq
    have := congrArg (R_2Z *ᵥ ·) heq
    rwa [hinv_u u1 hu1, hinv_u u2 hu2] at this
  refine ⟨hlen, hnd, ?_⟩
  intro y
  constructor
  · intro hy4
    have hsq16 : ∑ i : Fin 8, ((R_2Z *ᵥ y) i) ^ 2 = 16 := by rw [h4q, hy4]; norm_num
    have hpar : ∀ i : Fin 8, ((R_2Z *ᵥ y) i - (R_2Z *ᵥ y) 7) % 2 = 0 := fun i => by
      fin_cases i <;> simp [R_2Z, Matrix.mulVec, dotProduct, Fin.sum_univ_eight] <;> omega
    have hsum4 : (∑ i : Fin 8, (R_2Z *ᵥ y) i) % 4 = 0 := by
      have : (∑ i : Fin 8, (R_2Z *ᵥ y) i) = 4 * (y 1 - y 0) := by
        simp [R_2Z, Matrix.mulVec, dotProduct, Fin.sum_univ_eight]; ring
      rw [this]; omega
    have hu_mem := u_mem_e8Norm4UList (R_2Z *ᵥ y) hpar hsum4 hsq16
    unfold e8Norm4List
    refine List.mem_map.mpr ⟨R_2Z *ᵥ y, hu_mem, ?_⟩
    ext i
    have hmul : (R_2Z_adj *ᵥ (R_2Z *ᵥ y)) i = 4 * y i := by
      rw [Matrix.mulVec_mulVec, hadjL, Matrix.smul_mulVec, Matrix.one_mulVec]
      rfl
    rw [hmul]
    omega
  · intro hy_mem
    unfold e8Norm4List at hy_mem
    rcases List.mem_map.mp hy_mem with ⟨u, hu, rfl⟩
    have hsq16 := (e8Norm4UList_all_props u hu).2.2
    have hRu : R_2Z *ᵥ (fun i => (R_2Z_adj *ᵥ u) i / 4) = u := hinv_u u hu
    have h4 := h4q (fun i => (R_2Z_adj *ᵥ u) i / 4)
    rw [hRu, hsq16] at h4
    omega

private lemma opposite_level_split_bound {x : Fin 8 → ℤ} {L f M2 : ℤ}
    (hv : Ten.nrm (WebMotion.ofWeb x L f) = -M2)
    {r1 r2 : Fin 10 → ℤ} (hsum : WebMotion.ofWeb x L f = r1 + r2)
    (hr1 : Ten.nrm r1 = 2) (hr2 : Ten.nrm r2 = 2)
    {k : ℤ} (_hk : 1 ≤ k) (hL1 : Ten.level r1 = -k) (hL2 : Ten.level r2 = L + k) :
    k * (L + k) * (M2 + 4) ≤ 2 * (k ^ 2 + (L + k) ^ 2) := by
  have hf_sum : 2 * Ten.form r1 r2 = -M2 - 4 := by
    have := WebMotion.nrm_add r1 r2
    rw [← hsum, hv, hr1, hr2] at this
    linarith
  have h1 : -2 * k * Ten.frame r1 = Ten.q8 (Ten.xpart r1) - 2 := by
    have := Ten.form_eq r1; rw [hL1] at this; linarith
  have h2 : 2 * (L + k) * Ten.frame r2 = Ten.q8 (Ten.xpart r2) - 2 := by
    have := Ten.form_eq r2; rw [hL2] at this; linarith
  have hfb : Ten.form r1 r2 =
      WebMotion.pair8 (Ten.xpart r1) (Ten.xpart r2) + k * Ten.frame r2 - (L + k) * Ten.frame r1 := by
    have := WebMotion.form_bilin r1 r2
    rw [hL1, hL2] at this
    linarith
  have hcs := pair8_linear_combo_self (L + k) k (Ten.xpart r1) (Ten.xpart r2)
  have hnn : 0 ≤ Ten.q8 ((L + k) • Ten.xpart r1 + k • Ten.xpart r2) := Ten.q8_nonneg _
  have hq1 : Ten.q8 (Ten.xpart r1) = 2 - 2 * k * Ten.frame r1 := by linarith
  have hq2 : Ten.q8 (Ten.xpart r2) = 2 + 2 * (L + k) * Ten.frame r2 := by linarith
  have hmul : 2 * k * (L + k) * Ten.form r1 r2 =
      Ten.q8 ((L + k) • Ten.xpart r1 + k • Ten.xpart r2) - 2 * (k ^ 2 + (L + k) ^ 2) := by
    rw [hcs, hq1, hq2, hfb]
    ring
  have hmul_lhs : 2 * k * (L + k) * Ten.form r1 r2 = -(k * (L + k) * (M2 + 4)) := by
    calc 2 * k * (L + k) * Ten.form r1 r2
        = k * (L + k) * (2 * Ten.form r1 r2) := by ring
      _ = k * (L + k) * (-M2 - 4) := by rw [hf_sum]
      _ = -(k * (L + k) * (M2 + 4)) := by ring
  linarith

private lemma cry272_x_h2_orth_chk :
    (Physics.Particles.StandardModelBase.e8Roots.filter fun y => decide (WebMotion.pair8 x_h2 y % 2 = 0)).length = 112 ∧
    (Physics.Particles.StandardModelBase.e8Roots.filter fun y => decide (Ten.q8 (x_h2 - y) % 4 = 2)).length = 112 ∧
    (Physics.Particles.StandardModelBase.e8Roots.filter fun y => decide (Ten.q8 (x_h2 - y) = 6)).length = 84 ∧
    (Physics.Particles.StandardModelBase.e8Roots.filter fun y => decide (WebMotion.pair8 Physics.E8.Storeys.θ y % 2 = 0)).length = 128 ∧
    (Physics.Particles.StandardModelBase.e8Roots.filter fun y => decide (Ten.q8 (Physics.E8.Storeys.θ - y) % 4 = 2)).length = 112 ∧
    (Physics.Particles.StandardModelBase.e8Roots.filter fun y => decide (Ten.q8 (Physics.E8.Storeys.θ - y) = 6)).length = 56 := by
  decide +kernel

private def w_h2_u : Fin 8 → ℤ := ![3, 1, -1, -1, -1, -1, -1, 1]
private def w_th_u : Fin 8 → ℤ := ![0, 0, 0, 0, 0, 0, 2, 2]

private lemma w_h2_th_chk :
    R_2Z *ᵥ x_h2 = w_h2_u ∧ R_2Z *ᵥ Physics.E8.Storeys.θ = w_th_u := by
  decide +kernel

private abbrev T8 := ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ

private def toT8 (u : Fin 8 → ℤ) : T8 :=
  (u 0, u 1, u 2, u 3, u 4, u 5, u 6, u 7)

private def t8ToFun (t : T8) : Fin 8 → ℤ :=
  ![t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2]

private lemma t8ToFun_toT8 (u : Fin 8 → ℤ) : t8ToFun (toT8 u) = u := by
  ext i
  fin_cases i <;> rfl

private lemma forall_fin8_iff (P : Fin 8 → Prop) :
    (∀ i : Fin 8, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 ∧ P 4 ∧ P 5 ∧ P 6 ∧ P 7 :=
  ⟨fun h => ⟨h 0, h 1, h 2, h 3, h 4, h 5, h 6, h 7⟩,
   fun ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ i => by fin_cases i <;> assumption⟩

private def key8 (r : Fin 8 → ℤ) : ℤ :=
  (((((((r 0 + 16) * 32 + (r 1 + 16)) * 32 + (r 2 + 16)) * 32 + (r 3 + 16)) * 32 +
    (r 4 + 16)) * 32 + (r 5 + 16)) * 32 + (r 6 + 16)) * 32 + (r 7 + 16)

private def isBounded16 (r : Fin 8 → ℤ) : Bool :=
  (List.finRange 8).all fun i => decide (-16 ≤ r i ∧ r i < 16)

private lemma isBounded16_spec {r : Fin 8 → ℤ} (h : isBounded16 r = true) :
    ∀ i : Fin 8, -16 ≤ r i ∧ r i < 16 := by
  intro i
  exact of_decide_eq_true ((List.all_eq_true.mp h) i (List.mem_finRange i))

private lemma key8_inj {u v : Fin 8 → ℤ}
    (hu : ∀ i : Fin 8, -16 ≤ u i ∧ u i < 16)
    (hv : ∀ i : Fin 8, -16 ≤ v i ∧ v i < 16)
    (hk : key8 u = key8 v) : u = v := by
  have hu0 := hu 0; have hu1 := hu 1; have hu2 := hu 2; have hu3 := hu 3
  have hu4 := hu 4; have hu5 := hu 5; have hu6 := hu 6; have hu7 := hu 7
  have hv0 := hv 0; have hv1 := hv 1; have hv2 := hv 2; have hv3 := hv 3
  have hv4 := hv 4; have hv5 := hv 5; have hv6 := hv 6; have hv7 := hv 7
  unfold key8 at hk
  have h7 : u 7 = v 7 := by omega
  have h6 : u 6 = v 6 := by omega
  have h5 : u 5 = v 5 := by omega
  have h4 : u 4 = v 4 := by omega
  have h3 : u 3 = v 3 := by omega
  have h2 : u 2 = v 2 := by omega
  have h1 : u 1 = v 1 := by omega
  have h0 : u 0 = v 0 := by omega
  ext i
  fin_cases i <;> assumption

private lemma mem_list_iff_key {L : List (Fin 8 → ℤ)}
    (hL : L.all isBounded16 = true) {u : Fin 8 → ℤ} (hu : isBounded16 u = true) :
    u ∈ L ↔ decide (key8 u ∈ L.map key8) = true := by
  constructor
  · intro h
    exact decide_eq_true (List.mem_map.2 ⟨u, h, rfl⟩)
  · intro h
    rcases List.mem_map.1 (of_decide_eq_true h) with ⟨v, hv, hkv⟩
    have hbv : isBounded16 v = true := (List.all_eq_true.mp hL) v hv
    have huv := key8_inj (isBounded16_spec hbv) (isBounded16_spec hu) hkv
    rwa [← huv]

private lemma e8Roots_bounded16 :
    Physics.Particles.StandardModelBase.e8Roots.all isBounded16 = true := by
  decide +kernel

private def mkOdd31T8 (k : Fin 8) (mask : Fin 128) : T8 :=
  let b0 : ℤ := if ((mask.val >>> 0) &&& 1) == 1 then 1 else -1
  let b1 : ℤ := if ((mask.val >>> 1) &&& 1) == 1 then 1 else -1
  let b2 : ℤ := if ((mask.val >>> 2) &&& 1) == 1 then 1 else -1
  let b3 : ℤ := if ((mask.val >>> 3) &&& 1) == 1 then 1 else -1
  let b4 : ℤ := if ((mask.val >>> 4) &&& 1) == 1 then 1 else -1
  let b5 : ℤ := if ((mask.val >>> 5) &&& 1) == 1 then 1 else -1
  let b6 : ℤ := if ((mask.val >>> 6) &&& 1) == 1 then 1 else -1
  let sk : ℤ := if (b0 + b1 + b2 + b3 + b4 + b5 + b6 + 3) % 4 = 0 then 3 else -3
  match k with
  | 0 => (sk, b0, b1, b2, b3, b4, b5, b6)
  | 1 => (b0, sk, b1, b2, b3, b4, b5, b6)
  | 2 => (b0, b1, sk, b2, b3, b4, b5, b6)
  | 3 => (b0, b1, b2, sk, b3, b4, b5, b6)
  | 4 => (b0, b1, b2, b3, sk, b4, b5, b6)
  | 5 => (b0, b1, b2, b3, b4, sk, b5, b6)
  | 6 => (b0, b1, b2, b3, b4, b5, sk, b6)
  | 7 => (b0, b1, b2, b3, b4, b5, b6, sk)

private lemma t8ToFun_mkOdd31T8 (k : Fin 8) (mask : Fin 128) :
    t8ToFun (mkOdd31T8 k mask) = mkOdd31Vec k mask := by
  fin_cases k <;> ext i <;> fin_cases i <;> simp [t8ToFun, mkOdd31T8, mkOdd31Vec]

private def e8Norm4UT8 : List T8 :=
  (uEven4List.map toT8) ++
  ((List.finRange 8).flatMap fun a =>
    ((List.finRange 8).filter (fun b => a < b)).flatMap fun b =>
      ((List.finRange 8).filter (fun c => b < c)).flatMap fun c =>
        ((List.finRange 8).filter (fun d => c < d)).flatMap fun d =>
          ([2, -2] : List ℤ).flatMap fun s0 =>
            ([2, -2] : List ℤ).flatMap fun s1 =>
              ([2, -2] : List ℤ).flatMap fun s2 =>
                ([2, -2] : List ℤ).map fun s3 => toT8 (mk2222Vec a b c d s0 s1 s2 s3)) ++
  ((List.finRange 8).flatMap fun k => (List.finRange 128).map fun mask => mkOdd31T8 k mask)

private lemma e8Norm4UList_eq_map_T8 : e8Norm4UList = e8Norm4UT8.map t8ToFun := by
  unfold e8Norm4UList e8Norm4UT8 uEven2222List
  rw [List.map_append, List.map_append]
  congr 1
  · congr 1
    · rw [List.map_map]; simp [Function.comp_def, t8ToFun_toT8]
    · simp only [List.map_flatMap, List.map_map, Function.comp_def, t8ToFun_toT8]
  · simp only [List.map_flatMap, List.map_map, Function.comp_def, t8ToFun_mkOdd31T8]

private def t8DotWh2B (t : T8) : Bool :=
  decide (3 * t.1 + t.2.1 - t.2.2.1 - t.2.2.2.1 - t.2.2.2.2.1 - t.2.2.2.2.2.1 -
    t.2.2.2.2.2.2.1 + t.2.2.2.2.2.2.2 = 8)

private def t8DotWthB (t : T8) : Bool :=
  decide (2 * t.2.2.2.2.2.2.1 + 2 * t.2.2.2.2.2.2.2 = 4)

private def t8Xh2EvenB (t : T8) : Bool :=
  (t.2.2.2.2.2.2.2 + 1) % 2 == 0 &&
  ((t.1 + t.2.1 + t.2.2.1 + t.2.2.2.1 + t.2.2.2.2.1 + t.2.2.2.2.2.1 +
    t.2.2.2.2.2.2.1 + 5 * t.2.2.2.2.2.2.2) / 4 + 1) % 2 == 0 &&
  ((-t.1 + t.2.1 + t.2.2.1 + t.2.2.2.1 + t.2.2.2.2.1 + t.2.2.2.2.2.1 +
    t.2.2.2.2.2.2.1 + 7 * t.2.2.2.2.2.2.2) / 4) % 2 == 0 &&
  ((2 * (t.2.2.1 + t.2.2.2.1 + t.2.2.2.2.1 + t.2.2.2.2.2.1 +
    t.2.2.2.2.2.2.1 + 5 * t.2.2.2.2.2.2.2)) / 4) % 2 == 0 &&
  ((2 * (t.2.2.2.1 + t.2.2.2.2.1 + t.2.2.2.2.2.1 + t.2.2.2.2.2.2.1 +
    4 * t.2.2.2.2.2.2.2)) / 4) % 2 == 0 &&
  ((2 * (t.2.2.2.2.1 + t.2.2.2.2.2.1 + t.2.2.2.2.2.2.1 +
    3 * t.2.2.2.2.2.2.2)) / 4) % 2 == 0 &&
  ((2 * (t.2.2.2.2.2.1 + t.2.2.2.2.2.2.1 + 2 * t.2.2.2.2.2.2.2)) / 4) % 2 == 0 &&
  ((2 * (t.2.2.2.2.2.2.1 + t.2.2.2.2.2.2.2)) / 4) % 2 == 0

private lemma t8DotWh2B_iff (t : T8) :
    t8ToFun t ⬝ᵥ w_h2_u = 8 ↔ t8DotWh2B t = true := by
  have hdot : t8ToFun t ⬝ᵥ w_h2_u =
      3 * t.1 + t.2.1 - t.2.2.1 - t.2.2.2.1 - t.2.2.2.2.1 - t.2.2.2.2.2.1 -
        t.2.2.2.2.2.2.1 + t.2.2.2.2.2.2.2 := by
    simp [t8ToFun, w_h2_u, dotProduct, Fin.sum_univ_eight]
    ring
  rw [hdot]
  simp [t8DotWh2B]

private lemma t8DotWthB_iff (t : T8) :
    t8ToFun t ⬝ᵥ w_th_u = 4 ↔ t8DotWthB t = true := by
  have hdot : t8ToFun t ⬝ᵥ w_th_u =
      2 * t.2.2.2.2.2.2.1 + 2 * t.2.2.2.2.2.2.2 := by
    simp [t8ToFun, w_th_u, dotProduct, Fin.sum_univ_eight]
    ring
  rw [hdot]
  simp [t8DotWthB]

private lemma t8Xh2EvenB_iff (t : T8) :
    (∀ i : Fin 8, ((R_2Z_adj *ᵥ t8ToFun t) i / 4 + x_h2 i) % 2 = 0) ↔ t8Xh2EvenB t = true := by
  have hr0 : (R_2Z_adj *ᵥ t8ToFun t) 0 / 4 + x_h2 0 = t.2.2.2.2.2.2.2 + 1 := by
    have hm : (R_2Z_adj *ᵥ t8ToFun t) 0 = 4 * t.2.2.2.2.2.2.2 := by
      simp [R_2Z_adj, t8ToFun, Matrix.mulVec, dotProduct, Fin.sum_univ_eight]
    simp [hm, x_h2]
  have hr1 : (R_2Z_adj *ᵥ t8ToFun t) 1 / 4 + x_h2 1 =
      (t.1 + t.2.1 + t.2.2.1 + t.2.2.2.1 + t.2.2.2.2.1 + t.2.2.2.2.2.1 +
        t.2.2.2.2.2.2.1 + 5 * t.2.2.2.2.2.2.2) / 4 + 1 := by
    have hm : (R_2Z_adj *ᵥ t8ToFun t) 1 =
        t.1 + t.2.1 + t.2.2.1 + t.2.2.2.1 + t.2.2.2.2.1 + t.2.2.2.2.2.1 +
          t.2.2.2.2.2.2.1 + 5 * t.2.2.2.2.2.2.2 := by
      simp [R_2Z_adj, t8ToFun, Matrix.mulVec, dotProduct, Fin.sum_univ_eight]
    simp [hm, x_h2]
  have hr2 : (R_2Z_adj *ᵥ t8ToFun t) 2 / 4 + x_h2 2 =
      (-t.1 + t.2.1 + t.2.2.1 + t.2.2.2.1 + t.2.2.2.2.1 + t.2.2.2.2.2.1 +
        t.2.2.2.2.2.2.1 + 7 * t.2.2.2.2.2.2.2) / 4 := by
    have hm : (R_2Z_adj *ᵥ t8ToFun t) 2 =
        -t.1 + t.2.1 + t.2.2.1 + t.2.2.2.1 + t.2.2.2.2.1 + t.2.2.2.2.2.1 +
          t.2.2.2.2.2.2.1 + 7 * t.2.2.2.2.2.2.2 := by
      simp [R_2Z_adj, t8ToFun, Matrix.mulVec, dotProduct, Fin.sum_univ_eight]
    simp [hm, x_h2]
  have hr3 : (R_2Z_adj *ᵥ t8ToFun t) 3 / 4 + x_h2 3 =
      (2 * (t.2.2.1 + t.2.2.2.1 + t.2.2.2.2.1 + t.2.2.2.2.2.1 +
        t.2.2.2.2.2.2.1 + 5 * t.2.2.2.2.2.2.2)) / 4 := by
    have hm : (R_2Z_adj *ᵥ t8ToFun t) 3 =
        2 * (t.2.2.1 + t.2.2.2.1 + t.2.2.2.2.1 + t.2.2.2.2.2.1 +
          t.2.2.2.2.2.2.1 + 5 * t.2.2.2.2.2.2.2) := by
      simp [R_2Z_adj, t8ToFun, Matrix.mulVec, dotProduct, Fin.sum_univ_eight]; ring
    simp [hm, x_h2]
  have hr4 : (R_2Z_adj *ᵥ t8ToFun t) 4 / 4 + x_h2 4 =
      (2 * (t.2.2.2.1 + t.2.2.2.2.1 + t.2.2.2.2.2.1 + t.2.2.2.2.2.2.1 +
        4 * t.2.2.2.2.2.2.2)) / 4 := by
    have hm : (R_2Z_adj *ᵥ t8ToFun t) 4 =
        2 * (t.2.2.2.1 + t.2.2.2.2.1 + t.2.2.2.2.2.1 + t.2.2.2.2.2.2.1 +
          4 * t.2.2.2.2.2.2.2) := by
      simp [R_2Z_adj, t8ToFun, Matrix.mulVec, dotProduct, Fin.sum_univ_eight]; ring
    simp [hm, x_h2]
  have hr5 : (R_2Z_adj *ᵥ t8ToFun t) 5 / 4 + x_h2 5 =
      (2 * (t.2.2.2.2.1 + t.2.2.2.2.2.1 + t.2.2.2.2.2.2.1 +
        3 * t.2.2.2.2.2.2.2)) / 4 := by
    have hm : (R_2Z_adj *ᵥ t8ToFun t) 5 =
        2 * (t.2.2.2.2.1 + t.2.2.2.2.2.1 + t.2.2.2.2.2.2.1 +
          3 * t.2.2.2.2.2.2.2) := by
      simp [R_2Z_adj, t8ToFun, Matrix.mulVec, dotProduct, Fin.sum_univ_eight]; ring
    simp [hm, x_h2]
  have hr6 : (R_2Z_adj *ᵥ t8ToFun t) 6 / 4 + x_h2 6 =
      (2 * (t.2.2.2.2.2.1 + t.2.2.2.2.2.2.1 + 2 * t.2.2.2.2.2.2.2)) / 4 := by
    have hm : (R_2Z_adj *ᵥ t8ToFun t) 6 =
        2 * (t.2.2.2.2.2.1 + t.2.2.2.2.2.2.1 + 2 * t.2.2.2.2.2.2.2) := by
      simp [R_2Z_adj, t8ToFun, Matrix.mulVec, dotProduct, Fin.sum_univ_eight]; ring
    simp [hm, x_h2]
  have hr7 : (R_2Z_adj *ᵥ t8ToFun t) 7 / 4 + x_h2 7 =
      (2 * (t.2.2.2.2.2.2.1 + t.2.2.2.2.2.2.2)) / 4 := by
    have hm : (R_2Z_adj *ᵥ t8ToFun t) 7 =
        2 * (t.2.2.2.2.2.2.1 + t.2.2.2.2.2.2.2) := by
      simp [R_2Z_adj, t8ToFun, Matrix.mulVec, dotProduct, Fin.sum_univ_eight]; ring
    simp [hm, x_h2]
  rw [forall_fin8_iff, hr0, hr1, hr2, hr3, hr4, hr5, hr6, hr7]
  simp only [t8Xh2EvenB, Bool.and_eq_true, beq_iff_eq, and_assoc]

private lemma e8Norm4UT8_count3_chk :
    e8Norm4UT8.foldl (fun (acc : ℕ × ℕ × ℕ) t =>
      (acc.1 + if t8DotWh2B t then 1 else 0,
       acc.2.1 + if t8DotWthB t then 1 else 0,
       acc.2.2 + if t8Xh2EvenB t then 1 else 0)) (0, 0, 0) = (280, 576, 16) := by
  decide +kernel

private lemma e8Norm4UList_cry272_counts_chk :
    e8Norm4UList.countP (fun u => decide (u ⬝ᵥ w_h2_u = 8)) = 280 ∧
    e8Norm4UList.countP (fun u => decide (u ⬝ᵥ w_th_u = 4)) = 576 ∧
    e8Norm4UList.countP (fun u =>
      decide (∀ i : Fin 8, ((R_2Z_adj *ᵥ u) i / 4 + x_h2 i) % 2 = 0)) = 16 := by
  have hfold : ∀ (L : List T8) (a b c : ℕ),
      L.foldl (fun (acc : ℕ × ℕ × ℕ) t =>
        (acc.1 + if t8DotWh2B t then 1 else 0,
         acc.2.1 + if t8DotWthB t then 1 else 0,
         acc.2.2 + if t8Xh2EvenB t then 1 else 0)) (a, b, c) =
      (a + L.countP t8DotWh2B, b + L.countP t8DotWthB, c + L.countP t8Xh2EvenB) := by
    intro L a b c
    induction L generalizing a b c with
    | nil => simp
    | cons x xs ih =>
      simp only [List.foldl_cons, List.countP_cons]
      rw [ih]
      cases t8DotWh2B x <;> cases t8DotWthB x <;> cases t8Xh2EvenB x <;> simp <;> omega
  have hres : (e8Norm4UT8.countP t8DotWh2B, e8Norm4UT8.countP t8DotWthB,
      e8Norm4UT8.countP t8Xh2EvenB) = (280, 576, 16) := by
    have h := (hfold e8Norm4UT8 0 0 0).symm.trans e8Norm4UT8_count3_chk
    simpa only [zero_add] using h
  have h123 := Prod.mk.inj hres
  have h23 := Prod.mk.inj h123.2
  have c1 : e8Norm4UT8.countP t8DotWh2B = 280 := h123.1
  have c2 : e8Norm4UT8.countP t8DotWthB = 576 := h23.1
  have c3 : e8Norm4UT8.countP t8Xh2EvenB = 16 := h23.2
  rw [e8Norm4UList_eq_map_T8]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.countP_map, ← c1, show (fun x => decide (x ⬝ᵥ w_h2_u = 8)) ∘ t8ToFun = t8DotWh2B from
      funext fun t => by rw [Function.comp_apply, Bool.eq_iff_iff, decide_eq_true_eq, t8DotWh2B_iff]]
  · rw [List.countP_map, ← c2, show (fun x => decide (x ⬝ᵥ w_th_u = 4)) ∘ t8ToFun = t8DotWthB from
      funext fun t => by rw [Function.comp_apply, Bool.eq_iff_iff, decide_eq_true_eq, t8DotWthB_iff]]
  · rw [List.countP_map, ← c3, show (fun x => decide (∀ i : Fin 8, ((R_2Z_adj *ᵥ x) i / 4 + x_h2 i) % 2 = 0)) ∘ t8ToFun =
      t8Xh2EvenB from funext fun t => by rw [Function.comp_apply, Bool.eq_iff_iff, decide_eq_true_eq, t8Xh2EvenB_iff]]

private lemma cry272_dot_equiv (u : Fin 8 → ℤ) (hu : u ∈ e8Norm4UList) :
    let y : Fin 8 → ℤ := fun i => (R_2Z_adj *ᵥ u) i / 4
    4 * WebMotion.pair8 x_h2 y = u ⬝ᵥ w_h2_u ∧
    4 * WebMotion.pair8 Physics.E8.Storeys.θ y = u ⬝ᵥ w_th_u := by
  have hrt := Physics.SpaceTime.Core.mat_eq_of_bool R_2Z_identities_chk.1
  have hadjR := Physics.SpaceTime.Core.mat_eq_of_bool R_2Z_identities_chk.2.2
  have hdiv : ∀ i : Fin 8, (R_2Z_adj *ᵥ u) i % 4 = 0 :=
    e8Norm4_4_div_mod4 u (e8Norm4UList_all_props u hu).1 (e8Norm4UList_all_props u hu).2.1
  have hRy : R_2Z *ᵥ (fun i => (R_2Z_adj *ᵥ u) i / 4) = u := by
    have hmul : R_2Z *ᵥ (R_2Z_adj *ᵥ u) = (4 : ℤ) • u := by
      rw [Matrix.mulVec_mulVec, hadjR, Matrix.smul_mulVec, Matrix.one_mulVec]
    have h4v : (4 : ℤ) • (fun j => (R_2Z_adj *ᵥ u) j / 4) = R_2Z_adj *ᵥ u := by
      ext j; have hd := hdiv j; simp only [Pi.smul_apply, smul_eq_mul]; omega
    ext i
    have hi := congrFun hmul i
    have hmul' : (4 : ℤ) * (R_2Z *ᵥ (fun j => (R_2Z_adj *ᵥ u) j / 4)) i = 4 * u i := by
      calc (4 : ℤ) * (R_2Z *ᵥ (fun j => (R_2Z_adj *ᵥ u) j / 4)) i
          = (R_2Z *ᵥ ((4 : ℤ) • fun j => (R_2Z_adj *ᵥ u) j / 4)) i := by rw [Matrix.mulVec_smul]; simp
        _ = (R_2Z *ᵥ (R_2Z_adj *ᵥ u)) i := by rw [h4v]
        _ = 4 * u i := by simpa using hi
    omega
  have hpair4 : ∀ x : Fin 8 → ℤ,
      4 * WebMotion.pair8 x (fun i => (R_2Z_adj *ᵥ u) i / 4) = u ⬝ᵥ (R_2Z *ᵥ x) := by
    intro x
    set y : Fin 8 → ℤ := fun i => (R_2Z_adj *ᵥ u) i / 4
    calc 4 * WebMotion.pair8 x y
        = x ⬝ᵥ (((4 : ℤ) • Ten.E8lit) *ᵥ y) := by
            unfold WebMotion.pair8
            rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      _ = x ⬝ᵥ ((R_2Zᵀ * R_2Z) *ᵥ y) := by rw [hrt]
      _ = x ⬝ᵥ (R_2Zᵀ *ᵥ u) := by rw [← Matrix.mulVec_mulVec, hRy]
      _ = (x ᵥ* R_2Zᵀ) ⬝ᵥ u := Matrix.dotProduct_mulVec _ _ _
      _ = (R_2Z *ᵥ x) ⬝ᵥ u := by rw [Matrix.vecMul_transpose]
      _ = u ⬝ᵥ (R_2Z *ᵥ x) := dotProduct_comm _ _
  exact ⟨by rw [hpair4 x_h2, w_h2_th_chk.1], by rw [hpair4 Physics.E8.Storeys.θ, w_h2_th_chk.2]⟩

private lemma theta_even_sum_e8_roots :
    (Physics.Particles.StandardModelBase.e8Roots.filter fun z =>
      decide (∀ i : Fin 8, (z i + Physics.E8.Storeys.θ i) % 2 = 0)).length = 2 := by
  decide +kernel

private lemma list_filter_map {α β : Type*} (p : β → Bool) (f : α → β) (l : List α) :
    (l.map f).filter p = (l.filter fun x => p (f x)).map f := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.filter_cons]
    cases p (f x) <;> simp [ih]

private lemma x_h2_q8_eq : Ten.q8 x_h2 = 4 := by decide

private lemma nrm_ofWeb_0_1_2 : Ten.nrm (WebMotion.ofWeb 0 1 2) = -4 := by decide
private lemma nrm_ofWeb_0_1_3 : Ten.nrm (WebMotion.ofWeb 0 1 3) = -6 := by decide
private lemma nrm_ofWeb_xh2_2_2 : Ten.nrm (WebMotion.ofWeb x_h2 2 2) = -4 := by decide
private lemma nrm_ofWeb_th_2_2 : Ten.nrm (WebMotion.ofWeb Physics.E8.Storeys.θ 2 2) = -6 := by decide

/-- **CRY-272 (Inside vectors: sorting integer `mWeb`, universal `240`-way level-1 bijection,
and exact `(pairs, orth)` invariant witnesses for `M2 = 2, 4, 6`):**
1. `M2 v = 2 * mWeb v`, separating root (`m = -1`), light (`m = 0`), and inside (`1 ≤ m`).
2. Universal `240`-way bijection from `e8Roots` onto all `(0 + 1)` norm-`2` root pairs summing
   to ANY level-`1` inside vector `ofWeb x 1 n` (`Ten.q8 x / 2 < n`).
3. Opposite-level root splits `(-k) + (2 + k)` (`k ≥ 1`) are impossible for ALL `M2 ≥ 4` at `L = 2`.
4. Exact universal orthogonal root counts & constituent filter counts for root-pair decompositions:
   - `(0, 1, 2)` (`M2 = 4`): `240` `(0 + 1)` splits (by part 2) and `240` orth norm-`2` roots;
   - `(x_h2, 2, 2)` (`M2 = 4`): constituent filter counts `112` (giving `224` ordered `(0 + 2)` splits)
     and `84, 280` (summing to `84 + 84 + 280 = 448` ordered `(1 + 1)` splits), without assembling the explicit
     unordered `(1 + 1)` pair bijection to `336`, plus `144` orth norm-`2` roots (`112 + 16 + 16`);
   - `(0, 1, 3)` (`M2 = 6`): `240` `(0 + 1)` splits (by part 2) and `240` orth norm-`2` roots;
   - `(θ, 2, 2)` (`M2 = 6`): constituent filter counts `112` (giving `224` ordered `(0 + 2)` splits)
     and `56, 576` (summing to `56 + 56 + 576 = 688` ordered `(1 + 1)` splits), without assembling the explicit
     unordered `(1 + 1)` pair bijection to `456`, plus `132` orth norm-`2` roots (`128 + 2 + 2`). -/
theorem CRY272_inside_vectors :
    (∀ v : Fin 10 → ℤ, WebMotion.M2 v = 2 * mWeb v) ∧
    (∀ x : Fin 8 → ℤ, ∀ n : ℤ, Ten.q8 x / 2 < n →
      let v := WebMotion.ofWeb x 1 n
      Ten.nrm v < 0 ∧
      (∀ r1 r2 : Fin 10 → ℤ, v = r1 + r2 → Ten.nrm r1 = 2 → Ten.nrm r2 = 2 →
        (Ten.level r1 = 0 ∧ ∃ a ∈ Physics.Particles.StandardModelBase.e8Roots,
          r1 = WebMotion.ofWeb a 0 (n - Ten.q8 x / 2 + WebMotion.pair8 x a) ∧
          r2 = WebMotion.ofWeb (x - a) 1 (Ten.q8 x / 2 - WebMotion.pair8 x a)) ∨
        (Ten.level r2 = 0 ∧ ∃ a ∈ Physics.Particles.StandardModelBase.e8Roots,
          r2 = WebMotion.ofWeb a 0 (n - Ten.q8 x / 2 + WebMotion.pair8 x a) ∧
          r1 = WebMotion.ofWeb (x - a) 1 (Ten.q8 x / 2 - WebMotion.pair8 x a))) ∧
      (∀ a ∈ Physics.Particles.StandardModelBase.e8Roots,
        let r1 := WebMotion.ofWeb a 0 (n - Ten.q8 x / 2 + WebMotion.pair8 x a)
        let r2 := WebMotion.ofWeb (x - a) 1 (Ten.q8 x / 2 - WebMotion.pair8 x a)
        v = r1 + r2 ∧ Ten.nrm r1 = 2 ∧ Ten.nrm r2 = 2)) ∧
    ((orthNorm2Set (WebMotion.ofWeb 0 1 2)).ncard = 240 ∧
     (orthNorm2Set (WebMotion.ofWeb x_h2 2 2)).ncard = 144 ∧
     (orthNorm2Set (WebMotion.ofWeb 0 1 3)).ncard = 240 ∧
     (orthNorm2Set (WebMotion.ofWeb Physics.E8.Storeys.θ 2 2)).ncard = 132) ∧
    (∀ v ∈ [WebMotion.ofWeb x_h2 2 2, WebMotion.ofWeb Physics.E8.Storeys.θ 2 2],
      ∀ r1 r2 : Fin 10 → ℤ, v = r1 + r2 → Ten.nrm r1 = 2 → Ten.nrm r2 = 2 →
        (Ten.level r1 = 0 ∧ Ten.level r2 = 2) ∨
        (Ten.level r1 = 1 ∧ Ten.level r2 = 1) ∨
        (Ten.level r1 = 2 ∧ Ten.level r2 = 0)) ∧
    (((Physics.Particles.StandardModelBase.e8Roots.filter fun y => decide (Ten.q8 (x_h2 - y) % 4 = 2)).length = 112 ∧
      (Physics.Particles.StandardModelBase.e8Roots.filter fun y => decide (Ten.q8 (x_h2 - y) = 6)).length = 84 ∧
      (e8Norm4List.filter fun y => decide (WebMotion.pair8 x_h2 y = 2)).length = 280) ∧
     ((Physics.Particles.StandardModelBase.e8Roots.filter fun y => decide (Ten.q8 (Physics.E8.Storeys.θ - y) % 4 = 2)).length = 112 ∧
      (Physics.Particles.StandardModelBase.e8Roots.filter fun y => decide (Ten.q8 (Physics.E8.Storeys.θ - y) = 6)).length = 56 ∧
      (e8Norm4List.filter fun y => decide (WebMotion.pair8 Physics.E8.Storeys.θ y = 1)).length = 576)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro v
    have h := Ten.form_eq v
    have hv2_div : 2 * (Ten.q8 (Ten.xpart v) / 2) = Ten.q8 (Ten.xpart v) :=
      Int.mul_ediv_cancel' (WebMotion.q8_even (Ten.xpart v))
    unfold WebMotion.M2 mWeb
    rw [h]
    conv_lhs => rw [← hv2_div]
    ring
  · intro x n hn
    have hqx2 : 2 * (Ten.q8 x / 2) = Ten.q8 x :=
      Int.mul_ediv_cancel' (WebMotion.q8_even x)
    have hv_neg : Ten.nrm (WebMotion.ofWeb x 1 n) < 0 := by
      rw [Ten.form_eq, WebMotion.xpart_ofWeb, WebMotion.level_ofWeb, WebMotion.frame_ofWeb]
      omega
    refine ⟨hv_neg, ?_, ?_⟩
    · intro r1 r2 hv h1 h2
      have hL1 : Ten.level (WebMotion.ofWeb x 1 n) = 1 := WebMotion.level_ofWeb _ _ _
      rcases WebMotion.no_opposite_level_root_split hL1 hv_neg hv h1 h2 with ⟨hL0, hL2⟩ | ⟨hL2, hL0⟩
      · left
        have hu := WebMotion.level_one_root_split_unique hv h1 h2 hL0 hL2
        rcases hu with ⟨hq, hx2, hf2, hf1⟩
        simp only [WebMotion.xpart_ofWeb, WebMotion.frame_ofWeb] at hx2 hf2 hf1
        have hsubq := pair8_sub_eq x (Ten.xpart r1)
        rw [hq] at hsubq
        have hfr2 : Ten.frame r2 = Ten.q8 x / 2 - WebMotion.pair8 x (Ten.xpart r1) := by omega
        have hfr1 : Ten.frame r1 = n - Ten.q8 x / 2 + WebMotion.pair8 x (Ten.xpart r1) := by omega
        have hr1_eq : r1 = WebMotion.ofWeb (Ten.xpart r1) 0 (n - Ten.q8 x / 2 + WebMotion.pair8 x (Ten.xpart r1)) :=
          (WebMotion.ofWeb_inv r1).symm.trans (by rw [hL0, hfr1])
        have hr2_eq : r2 = WebMotion.ofWeb (x - Ten.xpart r1) 1 (Ten.q8 x / 2 - WebMotion.pair8 x (Ten.xpart r1)) :=
          (WebMotion.ofWeb_inv r2).symm.trans (by rw [hL2, hx2, hfr2])
        exact ⟨hL0, Ten.xpart r1, (mem_e8Roots_iff_q8_eq_two _).2 hq, hr1_eq, hr2_eq⟩
      · right
        have hv' : WebMotion.ofWeb x 1 n = r2 + r1 := by rw [hv, add_comm]
        have hu := WebMotion.level_one_root_split_unique hv' h2 h1 hL0 hL2
        rcases hu with ⟨hq, hx2, hf2, hf1⟩
        simp only [WebMotion.xpart_ofWeb, WebMotion.frame_ofWeb] at hx2 hf2 hf1
        have hsubq := pair8_sub_eq x (Ten.xpart r2)
        rw [hq] at hsubq
        have hfr1 : Ten.frame r1 = Ten.q8 x / 2 - WebMotion.pair8 x (Ten.xpart r2) := by omega
        have hfr2 : Ten.frame r2 = n - Ten.q8 x / 2 + WebMotion.pair8 x (Ten.xpart r2) := by omega
        have hr2_eq : r2 = WebMotion.ofWeb (Ten.xpart r2) 0 (n - Ten.q8 x / 2 + WebMotion.pair8 x (Ten.xpart r2)) :=
          (WebMotion.ofWeb_inv r2).symm.trans (by rw [hL0, hfr2])
        have hr1_eq : r1 = WebMotion.ofWeb (x - Ten.xpart r2) 1 (Ten.q8 x / 2 - WebMotion.pair8 x (Ten.xpart r2)) :=
          (WebMotion.ofWeb_inv r1).symm.trans (by rw [hL2, hx2, hfr1])
        exact ⟨hL0, Ten.xpart r2, (mem_e8Roots_iff_q8_eq_two _).2 hq, hr2_eq, hr1_eq⟩
    · intro a ha
      have hqa : Ten.q8 a = 2 := (mem_e8Roots_iff_q8_eq_two a).1 ha
      have hsum : WebMotion.ofWeb x 1 n =
          WebMotion.ofWeb a 0 (n - Ten.q8 x / 2 + WebMotion.pair8 x a) +
          WebMotion.ofWeb (x - a) 1 (Ten.q8 x / 2 - WebMotion.pair8 x a) := by
        ext i; fin_cases i <;> simp [WebMotion.ofWeb, Pi.add_apply] <;> ring
      have hn1 : Ten.nrm (WebMotion.ofWeb a 0 (n - Ten.q8 x / 2 + WebMotion.pair8 x a)) = 2 := by
        rw [Ten.form_eq, WebMotion.xpart_ofWeb, WebMotion.level_ofWeb, WebMotion.frame_ofWeb, hqa]; ring
      have hn2 : Ten.nrm (WebMotion.ofWeb (x - a) 1 (Ten.q8 x / 2 - WebMotion.pair8 x a)) = 2 := by
        rw [Ten.form_eq, WebMotion.xpart_ofWeb, WebMotion.level_ofWeb, WebMotion.frame_ofWeb,
          pair8_sub_eq, hqa]
        omega
      exact ⟨hsum, hn1, hn2⟩
  · have hc012 : (orthNorm2Set (WebMotion.ofWeb 0 1 2)).ncard = 240 := by
      have hn : Ten.nrm (WebMotion.ofWeb 0 1 2) = -4 := nrm_ofWeb_0_1_2
      have hset : orthNorm2Set (WebMotion.ofWeb 0 1 2) =
          (fun y => WebMotion.ofWeb y 0 0) '' (Physics.Particles.StandardModelBase.e8Roots.toFinset : Set (Fin 8 → ℤ)) := by
        ext w
        simp only [orthNorm2Set, Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe,
          List.mem_toFinset, mem_e8Roots_iff_q8_eq_two]
        constructor
        · rintro ⟨hw2, horth⟩
          have hcs := orthNorm2_cauchy_schwarz 0 1 2 4 hn w hw2 horth
          have hM0 : Ten.level w = 0 := by
            have hnn := ten_q8_nonneg ((1 : ℤ) • Ten.xpart w - Ten.level w • 0)
            have hlt : -1 < Ten.level w ∧ Ten.level w < 1 := ⟨by nlinarith, by nlinarith⟩
            omega
          have hq2 : Ten.q8 (Ten.xpart w) = 2 := by
            rw [Ten.form_eq, hM0, mul_zero, zero_mul, sub_zero] at hw2; exact hw2
          have hg0 : Ten.frame w = 0 := by
            have := WebMotion.form_bilin (WebMotion.ofWeb 0 1 2) w
            rw [WebMotion.xpart_ofWeb, WebMotion.level_ofWeb, WebMotion.frame_ofWeb,
              pair8_zero_left_loc, hM0] at this
            linarith
          exact ⟨Ten.xpart w, hq2, by have h := WebMotion.ofWeb_inv w; rwa [hM0, hg0] at h⟩
        · rintro ⟨y, hy2, rfl⟩
          exact ⟨by rw [Ten.form_eq, WebMotion.xpart_ofWeb, WebMotion.level_ofWeb, WebMotion.frame_ofWeb, hy2]; ring,
            by rw [WebMotion.form_bilin, WebMotion.xpart_ofWeb, WebMotion.xpart_ofWeb,
                 WebMotion.level_ofWeb, WebMotion.level_ofWeb, WebMotion.frame_ofWeb,
                 WebMotion.frame_ofWeb, pair8_zero_left_loc]; ring⟩
      have hinj : Function.Injective (fun y : Fin 8 → ℤ => WebMotion.ofWeb y 0 0) := fun a b h => by
        have := congrArg Ten.xpart h; simpa [WebMotion.xpart_ofWeb] using this
      rw [hset, Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset,
        List.toFinset_card_of_nodup Physics.Particles.StandardModelBase.e8Roots_nodup, Physics.Particles.StandardModelBase.e8Roots_length]
    have hc013 : (orthNorm2Set (WebMotion.ofWeb 0 1 3)).ncard = 240 := by
      have hn : Ten.nrm (WebMotion.ofWeb 0 1 3) = -6 := nrm_ofWeb_0_1_3
      have hset : orthNorm2Set (WebMotion.ofWeb 0 1 3) =
          (fun y => WebMotion.ofWeb y 0 0) '' (Physics.Particles.StandardModelBase.e8Roots.toFinset : Set (Fin 8 → ℤ)) := by
        ext w
        simp only [orthNorm2Set, Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe,
          List.mem_toFinset, mem_e8Roots_iff_q8_eq_two]
        constructor
        · rintro ⟨hw2, horth⟩
          have hcs := orthNorm2_cauchy_schwarz 0 1 3 6 hn w hw2 horth
          have hM0 : Ten.level w = 0 := by
            have hnn := ten_q8_nonneg ((1 : ℤ) • Ten.xpart w - Ten.level w • 0)
            have hlt : -1 < Ten.level w ∧ Ten.level w < 1 := ⟨by nlinarith, by nlinarith⟩
            omega
          have hq2 : Ten.q8 (Ten.xpart w) = 2 := by
            rw [Ten.form_eq, hM0, mul_zero, zero_mul, sub_zero] at hw2; exact hw2
          have hg0 : Ten.frame w = 0 := by
            have := WebMotion.form_bilin (WebMotion.ofWeb 0 1 3) w
            rw [WebMotion.xpart_ofWeb, WebMotion.level_ofWeb, WebMotion.frame_ofWeb,
              pair8_zero_left_loc, hM0] at this
            linarith
          exact ⟨Ten.xpart w, hq2, by have h := WebMotion.ofWeb_inv w; rwa [hM0, hg0] at h⟩
        · rintro ⟨y, hy2, rfl⟩
          exact ⟨by rw [Ten.form_eq, WebMotion.xpart_ofWeb, WebMotion.level_ofWeb, WebMotion.frame_ofWeb, hy2]; ring,
            by rw [WebMotion.form_bilin, WebMotion.xpart_ofWeb, WebMotion.xpart_ofWeb,
                 WebMotion.level_ofWeb, WebMotion.level_ofWeb, WebMotion.frame_ofWeb,
                 WebMotion.frame_ofWeb, pair8_zero_left_loc]; ring⟩
      have hinj : Function.Injective (fun y : Fin 8 → ℤ => WebMotion.ofWeb y 0 0) := fun a b h => by
        have := congrArg Ten.xpart h; simpa [WebMotion.xpart_ofWeb] using this
      rw [hset, Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset,
        List.toFinset_card_of_nodup Physics.Particles.StandardModelBase.e8Roots_nodup, Physics.Particles.StandardModelBase.e8Roots_length]
    have hcx : (orthNorm2Set (WebMotion.ofWeb x_h2 2 2)).ncard = 144 := by
      have hn : Ten.nrm (WebMotion.ofWeb x_h2 2 2) = -4 := nrm_ofWeb_xh2_2_2
      let L0 := Physics.Particles.StandardModelBase.e8Roots.filter fun y => decide (WebMotion.pair8 x_h2 y % 2 = 0)
      let L1 := e8Norm4List.filter fun z => decide (∀ i : Fin 8, (z i + x_h2 i) % 2 = 0)
      let S0 : Set (Fin 10 → ℤ) :=
        (fun y => WebMotion.ofWeb y 0 (WebMotion.pair8 x_h2 y / 2)) '' (L0.toFinset : Set (Fin 8 → ℤ))
      let S1 : Set (Fin 10 → ℤ) :=
        (fun z => let y : Fin 8 → ℤ := fun i => (z i + x_h2 i) / 2
                  WebMotion.ofWeb y 1 ((Ten.q8 y - 2) / 2)) '' (L1.toFinset : Set (Fin 8 → ℤ))
      let Sm1 : Set (Fin 10 → ℤ) :=
        (fun z => let y : Fin 8 → ℤ := fun i => (z i - x_h2 i) / 2
                  WebMotion.ofWeb y (-1) (-((Ten.q8 y - 2) / 2))) '' (L1.toFinset : Set (Fin 8 → ℤ))
      have he8_4 := e8Norm4List_complete
      have hL1_len : L1.length = 16 := by
        have hu16 := e8Norm4UList_cry272_counts_chk.2.2
        rw [List.countP_eq_length_filter] at hu16
        simp only [L1, e8Norm4List, list_filter_map, List.length_map]
        exact hu16
      have hL1_nd : L1.Nodup := he8_4.2.1.filter _
      have hL0_nd : L0.Nodup := Physics.Particles.StandardModelBase.e8Roots_nodup.filter _
      have hset : orthNorm2Set (WebMotion.ofWeb x_h2 2 2) = S0 ∪ (S1 ∪ Sm1) := by
        ext w
        simp only [orthNorm2Set, Set.mem_ofPred_eq, Set.mem_union, S0, S1, Sm1, Set.mem_image,
          Finset.mem_coe, List.mem_toFinset, L0, L1, List.mem_filter, mem_e8Roots_iff_q8_eq_two,
          ← he8_4.2.2, decide_eq_true_eq]
        constructor
        · rintro ⟨hw2, horth⟩
          have hcs := orthNorm2_cauchy_schwarz x_h2 2 2 4 hn w hw2 horth
          have hMb : Ten.level w ^ 2 ≤ 2 := by
            have hnn := ten_q8_nonneg ((2 : ℤ) • Ten.xpart w - Ten.level w • x_h2)
            nlinarith
          have hMc : Ten.level w = 0 ∨ Ten.level w = 1 ∨ Ten.level w = -1 := by
            have hge : -1 ≤ Ten.level w := by by_contra h; nlinarith
            have hle : Ten.level w ≤ 1 := by by_contra h; nlinarith
            omega
          rcases hMc with hM0 | hM1 | hMm1
          · left
            have hq2 : Ten.q8 (Ten.xpart w) = 2 := by
              rw [Ten.form_eq, hM0, mul_zero, zero_mul, sub_zero] at hw2; exact hw2
            have hpair : WebMotion.pair8 x_h2 (Ten.xpart w) = 2 * Ten.frame w := by
              have := WebMotion.form_bilin (WebMotion.ofWeb x_h2 2 2) w
              rw [WebMotion.xpart_ofWeb, WebMotion.level_ofWeb, WebMotion.frame_ofWeb, hM0] at this
              linarith
            have hdiv : WebMotion.pair8 x_h2 (Ten.xpart w) / 2 = Ten.frame w := by omega
            exact ⟨Ten.xpart w, ⟨hq2, by omega⟩, by have h := WebMotion.ofWeb_inv w; rwa [hM0, ← hdiv] at h⟩
          · right; left
            let z := (2 : ℤ) • Ten.xpart w - x_h2
            have hqz4 : Ten.q8 z = 4 := by
              have h1 : (2 : ℤ) • Ten.xpart w - (1 : ℤ) • x_h2 = z := by ext i; simp [z]
              rw [hM1, h1] at hcs; linarith
            have hz_ev : ∀ i : Fin 8, (z i + x_h2 i) % 2 = 0 := fun i => by simp [z]
            have hy_eq : (fun i => (z i + x_h2 i) / 2) = Ten.xpart w := by ext i; simp [z]
            have hfr : (Ten.q8 (Ten.xpart w) - 2) / 2 = Ten.frame w := by
              have := Ten.form_eq w; rw [hM1] at this; omega
            refine ⟨z, ⟨hqz4, hz_ev⟩, ?_⟩
            rw [hy_eq, hfr, ← hM1]
            exact WebMotion.ofWeb_inv w
          · right; right
            let z := (2 : ℤ) • Ten.xpart w + x_h2
            have hqz4 : Ten.q8 z = 4 := by
              have h1 : (2 : ℤ) • Ten.xpart w - (-1 : ℤ) • x_h2 = z := by
                ext i; simp [z, sub_eq_add_neg]
              rw [hMm1, h1] at hcs; linarith
            have hz_ev : ∀ i : Fin 8, (z i + x_h2 i) % 2 = 0 := fun i => by
              simp [z]; omega
            have hy_eq : (fun i => (z i - x_h2 i) / 2) = Ten.xpart w := by ext i; simp [z]
            have hfr : -((Ten.q8 (Ten.xpart w) - 2) / 2) = Ten.frame w := by
              have := Ten.form_eq w; rw [hMm1] at this; omega
            refine ⟨z, ⟨hqz4, hz_ev⟩, ?_⟩
            rw [hy_eq, hfr, ← hMm1]
            exact WebMotion.ofWeb_inv w
        · rintro (⟨y, ⟨hy2, hmod⟩, rfl⟩ | ⟨z, ⟨hz4, hzev⟩, rfl⟩ | ⟨z, ⟨hz4, hzev⟩, rfl⟩)
          · exact ⟨by rw [Ten.form_eq, WebMotion.xpart_ofWeb, WebMotion.level_ofWeb, WebMotion.frame_ofWeb, hy2]; ring,
              by rw [WebMotion.form_bilin, WebMotion.xpart_ofWeb, WebMotion.xpart_ofWeb,
                   WebMotion.level_ofWeb, WebMotion.level_ofWeb, WebMotion.frame_ofWeb,
                   WebMotion.frame_ofWeb]; omega⟩
          · set y : Fin 8 → ℤ := fun i => (z i + x_h2 i) / 2
            have h2y : (2 : ℤ) • y - x_h2 = z := by ext i; have := hzev i; simp [y]; omega
            have h2y_ev : 2 * ((Ten.q8 y - 2) / 2) = Ten.q8 y - 2 :=
              Int.mul_ediv_cancel' (Int.dvd_sub (WebMotion.q8_even y) (dvd_refl 2))
            have hqx4 : Ten.q8 x_h2 = 4 := x_h2_q8_eq
            have hpy : 4 * Ten.q8 y - 4 * WebMotion.pair8 x_h2 y + 4 = 4 := by
              have hc := pair8_linear_combo_self 2 (-1) y x_h2
              have h2y' : (2 : ℤ) • y + (-1 : ℤ) • x_h2 = z := by ext i; simp [← h2y, sub_eq_add_neg]
              rw [h2y', hz4, hqx4, WebMotion.pair8_symm] at hc
              linarith
            refine ⟨?_, ?_⟩
            · rw [Ten.form_eq, WebMotion.xpart_ofWeb, WebMotion.level_ofWeb, WebMotion.frame_ofWeb]; omega
            · rw [WebMotion.form_bilin, WebMotion.xpart_ofWeb, WebMotion.xpart_ofWeb,
                WebMotion.level_ofWeb, WebMotion.level_ofWeb, WebMotion.frame_ofWeb, WebMotion.frame_ofWeb]
              omega
          · set y : Fin 8 → ℤ := fun i => (z i - x_h2 i) / 2
            have h2y : (2 : ℤ) • y + x_h2 = z := by ext i; have := hzev i; simp [y]; omega
            have h2y_ev : 2 * ((Ten.q8 y - 2) / 2) = Ten.q8 y - 2 :=
              Int.mul_ediv_cancel' (Int.dvd_sub (WebMotion.q8_even y) (dvd_refl 2))
            have hqx4 : Ten.q8 x_h2 = 4 := x_h2_q8_eq
            have hpy : 4 * Ten.q8 y + 4 * WebMotion.pair8 x_h2 y + 4 = 4 := by
              have hc := pair8_linear_combo_self 2 1 y x_h2
              have h2y' : (2 : ℤ) • y + (1 : ℤ) • x_h2 = z := by ext i; simp [← h2y]
              rw [h2y', hz4, hqx4, WebMotion.pair8_symm] at hc
              linarith
            refine ⟨?_, ?_⟩
            · rw [Ten.form_eq, WebMotion.xpart_ofWeb, WebMotion.level_ofWeb, WebMotion.frame_ofWeb]; omega
            · rw [WebMotion.form_bilin, WebMotion.xpart_ofWeb, WebMotion.xpart_ofWeb,
                WebMotion.level_ofWeb, WebMotion.level_ofWeb, WebMotion.frame_ofWeb, WebMotion.frame_ofWeb]
              omega
      have hcS0 : S0.ncard = 112 := by
        have hinj : Function.Injective (fun y : Fin 8 → ℤ => WebMotion.ofWeb y 0 (WebMotion.pair8 x_h2 y / 2)) :=
          fun a b h => by have := congrArg Ten.xpart h; simpa [WebMotion.xpart_ofWeb] using this
        rw [Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset,
          List.toFinset_card_of_nodup hL0_nd, cry272_x_h2_orth_chk.1]
      have hcS1 : S1.ncard = 16 := by
        have hinj : Set.InjOn (fun z : Fin 8 → ℤ =>
            let y : Fin 8 → ℤ := fun i => (z i + x_h2 i) / 2
            WebMotion.ofWeb y 1 ((Ten.q8 y - 2) / 2)) (L1.toFinset : Set (Fin 8 → ℤ)) := by
          intro z1 hz1 z2 hz2 heq
          have hx := congrArg Ten.xpart heq
          simp only [WebMotion.xpart_ofWeb] at hx
          have h1 : ∀ i : Fin 8, (z1 i + x_h2 i) % 2 = 0 := by
            simp only [Finset.mem_coe, List.mem_toFinset, L1, List.mem_filter, decide_eq_true_eq] at hz1
            exact hz1.2
          have h2 : ∀ i : Fin 8, (z2 i + x_h2 i) % 2 = 0 := by
            simp only [Finset.mem_coe, List.mem_toFinset, L1, List.mem_filter, decide_eq_true_eq] at hz2
            exact hz2.2
          ext i
          have hxi := congrFun hx i
          have := h1 i; have := h2 i
          omega
        rw [hinj.ncard_image, Set.ncard_coe_finset,
          List.toFinset_card_of_nodup hL1_nd, hL1_len]
      have hcSm1 : Sm1.ncard = 16 := by
        have hinj : Set.InjOn (fun z : Fin 8 → ℤ =>
            let y : Fin 8 → ℤ := fun i => (z i - x_h2 i) / 2
            WebMotion.ofWeb y (-1) (-((Ten.q8 y - 2) / 2))) (L1.toFinset : Set (Fin 8 → ℤ)) := by
          intro z1 hz1 z2 hz2 heq
          have hx := congrArg Ten.xpart heq
          simp only [WebMotion.xpart_ofWeb] at hx
          have h1 : ∀ i : Fin 8, (z1 i + x_h2 i) % 2 = 0 := by
            simp only [Finset.mem_coe, List.mem_toFinset, L1, List.mem_filter, decide_eq_true_eq] at hz1
            exact hz1.2
          have h2 : ∀ i : Fin 8, (z2 i + x_h2 i) % 2 = 0 := by
            simp only [Finset.mem_coe, List.mem_toFinset, L1, List.mem_filter, decide_eq_true_eq] at hz2
            exact hz2.2
          ext i
          have hxi := congrFun hx i
          have := h1 i; have := h2 i
          omega
        rw [hinj.ncard_image, Set.ncard_coe_finset,
          List.toFinset_card_of_nodup hL1_nd, hL1_len]
      have hd12 : Disjoint S1 Sm1 := Set.disjoint_left.mpr fun w hw1 hwm1 => by
        rcases hw1 with ⟨_, _, rfl⟩; rcases hwm1 with ⟨_, _, heq⟩
        have := congrArg Ten.level heq; simp [WebMotion.level_ofWeb] at this
      have hd0_12 : Disjoint S0 (S1 ∪ Sm1) := Set.disjoint_left.mpr fun w hw0 hw12 => by
        rcases hw0 with ⟨_, _, rfl⟩
        rcases hw12 with ⟨_, _, heq⟩ | ⟨_, _, heq⟩ <;>
          (have := congrArg Ten.level heq; simp [WebMotion.level_ofWeb] at this)
      have hfin0 : S0.Finite := (L0.toFinset.finite_toSet).image _
      have hfin1 : S1.Finite := (L1.toFinset.finite_toSet).image _
      have hfinm1 : Sm1.Finite := (L1.toFinset.finite_toSet).image _
      rw [hset, Set.ncard_union_eq hd0_12 hfin0 (hfin1.union hfinm1),
        Set.ncard_union_eq hd12 hfin1 hfinm1, hcS0, hcS1, hcSm1]
    have hcth : (orthNorm2Set (WebMotion.ofWeb Physics.E8.Storeys.θ 2 2)).ncard = 132 := by
      have hn : Ten.nrm (WebMotion.ofWeb Physics.E8.Storeys.θ 2 2) = -6 := nrm_ofWeb_th_2_2
      let L0 := Physics.Particles.StandardModelBase.e8Roots.filter fun y => decide (WebMotion.pair8 Physics.E8.Storeys.θ y % 2 = 0)
      let L1 := Physics.Particles.StandardModelBase.e8Roots.filter fun z => decide (∀ i : Fin 8, (z i + Physics.E8.Storeys.θ i) % 2 = 0)
      let S0 : Set (Fin 10 → ℤ) :=
        (fun y => WebMotion.ofWeb y 0 (WebMotion.pair8 Physics.E8.Storeys.θ y / 2)) '' (L0.toFinset : Set (Fin 8 → ℤ))
      let S1 : Set (Fin 10 → ℤ) :=
        (fun z => let y : Fin 8 → ℤ := fun i => (z i + Physics.E8.Storeys.θ i) / 2
                  WebMotion.ofWeb y 1 ((Ten.q8 y - 2) / 2)) '' (L1.toFinset : Set (Fin 8 → ℤ))
      let Sm1 : Set (Fin 10 → ℤ) :=
        (fun z => let y : Fin 8 → ℤ := fun i => (z i - Physics.E8.Storeys.θ i) / 2
                  WebMotion.ofWeb y (-1) (-((Ten.q8 y - 2) / 2))) '' (L1.toFinset : Set (Fin 8 → ℤ))
      have hL0_nd : L0.Nodup := Physics.Particles.StandardModelBase.e8Roots_nodup.filter _
      have hL1_nd : L1.Nodup := Physics.Particles.StandardModelBase.e8Roots_nodup.filter _
      have hset : orthNorm2Set (WebMotion.ofWeb Physics.E8.Storeys.θ 2 2) = S0 ∪ (S1 ∪ Sm1) := by
        ext w
        simp only [orthNorm2Set, Set.mem_ofPred_eq, Set.mem_union, S0, S1, Sm1, Set.mem_image,
          Finset.mem_coe, List.mem_toFinset, L0, L1, List.mem_filter, mem_e8Roots_iff_q8_eq_two,
          decide_eq_true_eq]
        constructor
        · rintro ⟨hw2, horth⟩
          have hcs := orthNorm2_cauchy_schwarz Physics.E8.Storeys.θ 2 2 6 hn w hw2 horth
          have hMb : Ten.level w ^ 2 ≤ 2 := by
            have hnn := ten_q8_nonneg ((2 : ℤ) • Ten.xpart w - Ten.level w • Physics.E8.Storeys.θ)
            nlinarith
          have hMc : Ten.level w = 0 ∨ Ten.level w = 1 ∨ Ten.level w = -1 := by
            have hge : -1 ≤ Ten.level w := by by_contra h; nlinarith
            have hle : Ten.level w ≤ 1 := by by_contra h; nlinarith
            omega
          rcases hMc with hM0 | hM1 | hMm1
          · left
            have hq2 : Ten.q8 (Ten.xpart w) = 2 := by
              rw [Ten.form_eq, hM0, mul_zero, zero_mul, sub_zero] at hw2; exact hw2
            have hpair : WebMotion.pair8 Physics.E8.Storeys.θ (Ten.xpart w) = 2 * Ten.frame w := by
              have := WebMotion.form_bilin (WebMotion.ofWeb Physics.E8.Storeys.θ 2 2) w
              rw [WebMotion.xpart_ofWeb, WebMotion.level_ofWeb, WebMotion.frame_ofWeb, hM0] at this
              linarith
            have hdiv : WebMotion.pair8 Physics.E8.Storeys.θ (Ten.xpart w) / 2 = Ten.frame w := by omega
            exact ⟨Ten.xpart w, ⟨hq2, by omega⟩, by have h := WebMotion.ofWeb_inv w; rwa [hM0, ← hdiv] at h⟩
          · right; left
            let z := (2 : ℤ) • Ten.xpart w - Physics.E8.Storeys.θ
            have hqz2 : Ten.q8 z = 2 := by
              have h1 : (2 : ℤ) • Ten.xpart w - (1 : ℤ) • Physics.E8.Storeys.θ = z := by ext i; simp [z]
              rw [hM1, h1] at hcs; linarith
            have hz_ev : ∀ i : Fin 8, (z i + Physics.E8.Storeys.θ i) % 2 = 0 := fun i => by simp [z]
            have hy_eq : (fun i => (z i + Physics.E8.Storeys.θ i) / 2) = Ten.xpart w := by ext i; simp [z]
            have hfr : (Ten.q8 (Ten.xpart w) - 2) / 2 = Ten.frame w := by
              have := Ten.form_eq w; rw [hM1] at this; omega
            refine ⟨z, ⟨hqz2, hz_ev⟩, ?_⟩
            rw [hy_eq, hfr, ← hM1]
            exact WebMotion.ofWeb_inv w
          · right; right
            let z := (2 : ℤ) • Ten.xpart w + Physics.E8.Storeys.θ
            have hqz2 : Ten.q8 z = 2 := by
              have h1 : (2 : ℤ) • Ten.xpart w - (-1 : ℤ) • Physics.E8.Storeys.θ = z := by
                ext i; simp [z, sub_eq_add_neg]
              rw [hMm1, h1] at hcs; linarith
            have hz_ev : ∀ i : Fin 8, (z i + Physics.E8.Storeys.θ i) % 2 = 0 := fun i => by simp [z]; omega
            have hy_eq : (fun i => (z i - Physics.E8.Storeys.θ i) / 2) = Ten.xpart w := by ext i; simp [z]
            have hfr : -((Ten.q8 (Ten.xpart w) - 2) / 2) = Ten.frame w := by
              have := Ten.form_eq w; rw [hMm1] at this; omega
            refine ⟨z, ⟨hqz2, hz_ev⟩, ?_⟩
            rw [hy_eq, hfr, ← hMm1]
            exact WebMotion.ofWeb_inv w
        · rintro (⟨y, ⟨hy2, hmod⟩, rfl⟩ | ⟨z, ⟨hz2, hzev⟩, rfl⟩ | ⟨z, ⟨hz2, hzev⟩, rfl⟩)
          · exact ⟨by rw [Ten.form_eq, WebMotion.xpart_ofWeb, WebMotion.level_ofWeb, WebMotion.frame_ofWeb, hy2]; ring,
              by rw [WebMotion.form_bilin, WebMotion.xpart_ofWeb, WebMotion.xpart_ofWeb,
                   WebMotion.level_ofWeb, WebMotion.level_ofWeb, WebMotion.frame_ofWeb,
                   WebMotion.frame_ofWeb]; omega⟩
          · set y : Fin 8 → ℤ := fun i => (z i + Physics.E8.Storeys.θ i) / 2
            have h2y : (2 : ℤ) • y - Physics.E8.Storeys.θ = z := by ext i; have := hzev i; simp [y]; omega
            have h2y_ev : 2 * ((Ten.q8 y - 2) / 2) = Ten.q8 y - 2 :=
              Int.mul_ediv_cancel' (Int.dvd_sub (WebMotion.q8_even y) (dvd_refl 2))
            have hqt2 : Ten.q8 Physics.E8.Storeys.θ = 2 := theta_q8_eq
            have hpy : 4 * Ten.q8 y - 4 * WebMotion.pair8 Physics.E8.Storeys.θ y + 2 = 2 := by
              have hc := pair8_linear_combo_self 2 (-1) y Physics.E8.Storeys.θ
              have h2y' : (2 : ℤ) • y + (-1 : ℤ) • Physics.E8.Storeys.θ = z := by ext i; simp [← h2y, sub_eq_add_neg]
              rw [h2y', hz2, hqt2, WebMotion.pair8_symm] at hc; linarith
            exact ⟨by rw [Ten.form_eq, WebMotion.xpart_ofWeb, WebMotion.level_ofWeb, WebMotion.frame_ofWeb]; omega,
              by rw [WebMotion.form_bilin, WebMotion.xpart_ofWeb, WebMotion.xpart_ofWeb,
                   WebMotion.level_ofWeb, WebMotion.level_ofWeb, WebMotion.frame_ofWeb,
                   WebMotion.frame_ofWeb]; omega⟩
          · set y : Fin 8 → ℤ := fun i => (z i - Physics.E8.Storeys.θ i) / 2
            have h2y : (2 : ℤ) • y + Physics.E8.Storeys.θ = z := by ext i; have := hzev i; simp [y]; omega
            have h2y_ev : 2 * ((Ten.q8 y - 2) / 2) = Ten.q8 y - 2 :=
              Int.mul_ediv_cancel' (Int.dvd_sub (WebMotion.q8_even y) (dvd_refl 2))
            have hqt2 : Ten.q8 Physics.E8.Storeys.θ = 2 := theta_q8_eq
            have hpy : 4 * Ten.q8 y + 4 * WebMotion.pair8 Physics.E8.Storeys.θ y + 2 = 2 := by
              have hc := pair8_linear_combo_self 2 1 y Physics.E8.Storeys.θ
              have h2y' : (2 : ℤ) • y + (1 : ℤ) • Physics.E8.Storeys.θ = z := by ext i; simp [← h2y]
              rw [h2y', hz2, hqt2, WebMotion.pair8_symm] at hc; linarith
            exact ⟨by rw [Ten.form_eq, WebMotion.xpart_ofWeb, WebMotion.level_ofWeb, WebMotion.frame_ofWeb]; omega,
              by rw [WebMotion.form_bilin, WebMotion.xpart_ofWeb, WebMotion.xpart_ofWeb,
                   WebMotion.level_ofWeb, WebMotion.level_ofWeb, WebMotion.frame_ofWeb,
                   WebMotion.frame_ofWeb]; omega⟩
      have hcS0 : S0.ncard = 128 := by
        have hinj : Function.Injective (fun y : Fin 8 → ℤ => WebMotion.ofWeb y 0 (WebMotion.pair8 Physics.E8.Storeys.θ y / 2)) :=
          fun a b h => by have := congrArg Ten.xpart h; simpa [WebMotion.xpart_ofWeb] using this
        rw [Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset,
          List.toFinset_card_of_nodup hL0_nd, cry272_x_h2_orth_chk.2.2.2.1]
      have hcS1 : S1.ncard = 2 := by
        have hinj : Set.InjOn (fun z : Fin 8 → ℤ =>
            let y : Fin 8 → ℤ := fun i => (z i + Physics.E8.Storeys.θ i) / 2
            WebMotion.ofWeb y 1 ((Ten.q8 y - 2) / 2)) (L1.toFinset : Set (Fin 8 → ℤ)) := by
          intro z1 hz1 z2 hz2 heq
          have hx := congrArg Ten.xpart heq
          simp only [WebMotion.xpart_ofWeb] at hx
          have h1 : ∀ i : Fin 8, (z1 i + Physics.E8.Storeys.θ i) % 2 = 0 := by
            simp only [Finset.mem_coe, List.mem_toFinset, L1, List.mem_filter, decide_eq_true_eq] at hz1
            exact hz1.2
          have h2 : ∀ i : Fin 8, (z2 i + Physics.E8.Storeys.θ i) % 2 = 0 := by
            simp only [Finset.mem_coe, List.mem_toFinset, L1, List.mem_filter, decide_eq_true_eq] at hz2
            exact hz2.2
          ext i; have hxi := congrFun hx i; have := h1 i; have := h2 i; omega
        rw [hinj.ncard_image, Set.ncard_coe_finset,
          List.toFinset_card_of_nodup hL1_nd, theta_even_sum_e8_roots]
      have hcSm1 : Sm1.ncard = 2 := by
        have hinj : Set.InjOn (fun z : Fin 8 → ℤ =>
            let y : Fin 8 → ℤ := fun i => (z i - Physics.E8.Storeys.θ i) / 2
            WebMotion.ofWeb y (-1) (-((Ten.q8 y - 2) / 2))) (L1.toFinset : Set (Fin 8 → ℤ)) := by
          intro z1 hz1 z2 hz2 heq
          have hx := congrArg Ten.xpart heq
          simp only [WebMotion.xpart_ofWeb] at hx
          have h1 : ∀ i : Fin 8, (z1 i + Physics.E8.Storeys.θ i) % 2 = 0 := by
            simp only [Finset.mem_coe, List.mem_toFinset, L1, List.mem_filter, decide_eq_true_eq] at hz1
            exact hz1.2
          have h2 : ∀ i : Fin 8, (z2 i + Physics.E8.Storeys.θ i) % 2 = 0 := by
            simp only [Finset.mem_coe, List.mem_toFinset, L1, List.mem_filter, decide_eq_true_eq] at hz2
            exact hz2.2
          ext i; have hxi := congrFun hx i; have := h1 i; have := h2 i; omega
        rw [hinj.ncard_image, Set.ncard_coe_finset,
          List.toFinset_card_of_nodup hL1_nd, theta_even_sum_e8_roots]
      have hd12 : Disjoint S1 Sm1 := Set.disjoint_left.mpr fun w hw1 hwm1 => by
        rcases hw1 with ⟨_, _, rfl⟩; rcases hwm1 with ⟨_, _, heq⟩
        have := congrArg Ten.level heq; simp [WebMotion.level_ofWeb] at this
      have hd0_12 : Disjoint S0 (S1 ∪ Sm1) := Set.disjoint_left.mpr fun w hw0 hw12 => by
        rcases hw0 with ⟨_, _, rfl⟩
        rcases hw12 with ⟨_, _, heq⟩ | ⟨_, _, heq⟩ <;>
          (have := congrArg Ten.level heq; simp [WebMotion.level_ofWeb] at this)
      have hfin0 : S0.Finite := (L0.toFinset.finite_toSet).image _
      have hfin1 : S1.Finite := (L1.toFinset.finite_toSet).image _
      have hfinm1 : Sm1.Finite := (L1.toFinset.finite_toSet).image _
      rw [hset, Set.ncard_union_eq hd0_12 hfin0 (hfin1.union hfinm1),
        Set.ncard_union_eq hd12 hfin1 hfinm1, hcS0, hcS1, hcSm1]
    exact ⟨hc012, hcx, hc013, hcth⟩
  · intro v hv r1 r2 hsum h1 h2
    have hLsum : Ten.level r1 + Ten.level r2 = 2 := by
      have := congrArg Ten.level hsum
      simp only [Pi.add_apply, Ten.level] at this
      rcases List.mem_cons.mp hv with rfl | hv'
      · simp [WebMotion.ofWeb] at this; exact this.symm
      · rcases List.mem_cons.mp hv' with rfl | hv''
        · simp [WebMotion.ofWeb] at this; exact this.symm
        · simp at hv''
    have hn_le : ∀ {M2 : ℤ} {x : Fin 8 → ℤ}, v = WebMotion.ofWeb x 2 2 → Ten.nrm v = -M2 → 4 ≤ M2 →
        0 ≤ Ten.level r1 ∧ 0 ≤ Ten.level r2 := by
      intro M2 x hv_eq hnrm h4
      have hno_neg : ∀ p q : Fin 10 → ℤ, v = p + q → Ten.nrm p = 2 → Ten.nrm q = 2 →
          Ten.level p + Ten.level q = 2 → 0 ≤ Ten.level p := by
        intro p q hpq hp2 hq2 hpl
        by_contra hlt
        let k : ℤ := -Ten.level p
        have hk : 1 ≤ k := by omega
        have hLp : Ten.level p = -k := by ring
        have hLq : Ten.level q = 2 + k := by omega
        rw [hv_eq] at hnrm hpq
        have hbd := opposite_level_split_bound hnrm hpq hp2 hq2 hk hLp hLq
        have hm := mul_le_mul_of_nonneg_left (by omega : 8 ≤ M2 + 4) (by nlinarith : 0 ≤ k * (2 + k))
        nlinarith
      exact ⟨hno_neg r1 r2 hsum h1 h2 hLsum,
        hno_neg r2 r1 (by rw [hsum, add_comm]) h2 h1 (by omega)⟩
    have hnn : 0 ≤ Ten.level r1 ∧ 0 ≤ Ten.level r2 := by
      rcases List.mem_cons.mp hv with rfl | hv'
      · exact hn_le rfl nrm_ofWeb_xh2_2_2 (by norm_num)
      · rcases List.mem_cons.mp hv' with rfl | hv''
        · exact hn_le rfl nrm_ofWeb_th_2_2 (by norm_num)
        · simp at hv''
    omega
  · have h280 : (e8Norm4List.filter fun y => decide (WebMotion.pair8 x_h2 y = 2)).length = 280 := by
      have hu280 := e8Norm4UList_cry272_counts_chk.1
      rw [List.countP_eq_length_filter] at hu280
      simp only [e8Norm4List, list_filter_map, List.length_map]
      have hflt :
          (e8Norm4UList.filter fun u =>
            decide (WebMotion.pair8 x_h2 (fun i => (R_2Z_adj *ᵥ u) i / 4) = 2)) =
          (e8Norm4UList.filter fun u => decide (u ⬝ᵥ w_h2_u = 8)) := by
        refine List.filter_congr fun u hu => ?_
        have hd := (cry272_dot_equiv u hu).1
        simp only [decide_eq_decide]
        exact ⟨fun h => by omega, fun h => by omega⟩
      rw [hflt, hu280]
    have h576 : (e8Norm4List.filter fun y => decide (WebMotion.pair8 Physics.E8.Storeys.θ y = 1)).length = 576 := by
      have hu576 := e8Norm4UList_cry272_counts_chk.2.1
      rw [List.countP_eq_length_filter] at hu576
      simp only [e8Norm4List, list_filter_map, List.length_map]
      have hflt :
          (e8Norm4UList.filter fun u =>
            decide (WebMotion.pair8 Physics.E8.Storeys.θ (fun i => (R_2Z_adj *ᵥ u) i / 4) = 1)) =
          (e8Norm4UList.filter fun u => decide (u ⬝ᵥ w_th_u = 4)) := by
        refine List.filter_congr fun u hu => ?_
        have hd := (cry272_dot_equiv u hu).2
        simp only [decide_eq_decide]
        exact ⟨fun h => by omega, fun h => by omega⟩
      rw [hflt, hu576]
    exact ⟨⟨cry272_x_h2_orth_chk.2.1, cry272_x_h2_orth_chk.2.2.1, h280⟩,
      ⟨cry272_x_h2_orth_chk.2.2.2.2.1, cry272_x_h2_orth_chk.2.2.2.2.2, h576⟩⟩

/-! ### §A8. `CRY-275`: Storey-by-Storey Mirrors, `D_6`/`E_7` Branching, Glue Buckets, and Discriminants -/

private def gst3 : Matrix (Fin 3) (Fin 3) ℤ := !![4, 0, 2; 0, 3, 0; 2, 0, 4]
private def gam3 : Matrix (Fin 5) (Fin 5) ℤ := !![5, 4, 3, 2, 1; 4, 8, 6, 4, 2; 3, 6, 9, 6, 3; 2, 4, 6, 8, 4; 1, 2, 3, 4, 5]
private def gst4 : Matrix (Fin 4) (Fin 4) ℤ := !![4, 1, 3, 2; 1, 4, 2, 3; 3, 2, 6, 4; 2, 3, 4, 6]
private def gam4 : Matrix (Fin 4) (Fin 4) ℤ := !![4, 3, 2, 1; 3, 6, 4, 2; 2, 4, 6, 3; 1, 2, 3, 4]
private def gst5 : Matrix (Fin 5) (Fin 5) ℤ := !![4, 2, 4, 4, 2; 2, 5, 4, 6, 3; 4, 4, 8, 8, 4; 4, 6, 8, 12, 6; 2, 3, 4, 6, 5]
private def gam5 : Matrix (Fin 3) (Fin 3) ℤ := !![3, 2, 1; 2, 4, 2; 1, 2, 3]
private def gst6 : Matrix (Fin 6) (Fin 6) ℤ := !![4, 3, 5, 6, 4, 2; 3, 6, 6, 9, 6, 3; 5, 6, 10, 12, 8, 4; 6, 9, 12, 18, 12, 6; 4, 6, 8, 12, 10, 5; 2, 3, 4, 6, 5, 4]
private def gam6 : Matrix (Fin 2) (Fin 2) ℤ := !![2, 1; 1, 2]
private def gst7 : Matrix (Fin 7) (Fin 7) ℤ := !![4, 4, 6, 8, 6, 4, 2; 4, 7, 8, 12, 9, 6, 3; 6, 8, 12, 16, 12, 8, 4; 8, 12, 16, 24, 18, 12, 6; 6, 9, 12, 18, 15, 10, 5; 4, 6, 8, 12, 10, 8, 4; 2, 3, 4, 6, 5, 4, 3]
private def gam7 : Matrix (Fin 1) (Fin 1) ℤ := !![1]

private def projStoreyInt {n : ℕ} (gst : Matrix (Fin n) (Fin n) ℤ) (r : Fin 8 → ℤ)
    (hn : n ≤ 8 := by decide) : Fin 8 → ℤ :=
  let p : Fin n → ℤ := fun a =>
    have := a.isLt
    WebMotion.pair8 (Roof.node ⟨a.val, by omega⟩) r
  let c : Fin n → ℤ := gst *ᵥ p
  ∑ a : Fin n,
    have := a.isLt
    c a • Roof.node ⟨a.val, by omega⟩

private def projAmInt {n m : ℕ} (hn : n + m = 8) (gam : Matrix (Fin m) (Fin m) ℤ)
    (r : Fin 8 → ℤ) : Fin 8 → ℤ :=
  let ch : Fin m → (Fin 8 → ℤ) := fun a =>
    have := a.isLt
    if h : a.val + 1 < m then Roof.node ⟨n + 1 + a.val, by omega⟩ else Roof.closing
  let p : Fin m → ℤ := fun a => WebMotion.pair8 (ch a) r
  let c : Fin m → ℤ := gam *ᵥ p
  ∑ a : Fin m, c a • ch a

private lemma blind_chains_and_branch_chk :
    (let ch3 := Roof.chainOf 3
     let ch4 := Roof.chainOf 4
     let ch5 := Roof.chainOf 5
     let ch6 := Roof.chainOf 6
     let ch7 := Roof.chainOf 7
     ch3.length = 5 ∧ ch4.length = 4 ∧ ch5.length = 3 ∧ ch6.length = 2 ∧ ch7.length = 1 ∧
     ((List.finRange 5).all fun i => (List.finRange 5).all fun j =>
       decide (WebMotion.pair8 (ch3.getD i.val 0) (ch3.getD j.val 0) = CartanMatrix.A 5 i j)) = true ∧
     ((List.finRange 4).all fun i => (List.finRange 4).all fun j =>
       decide (WebMotion.pair8 (ch4.getD i.val 0) (ch4.getD j.val 0) = CartanMatrix.A 4 i j)) = true ∧
     ((List.finRange 3).all fun i => (List.finRange 3).all fun j =>
       decide (WebMotion.pair8 (ch5.getD i.val 0) (ch5.getD j.val 0) = CartanMatrix.A 3 i j)) = true ∧
     ((List.finRange 2).all fun i => (List.finRange 2).all fun j =>
       decide (WebMotion.pair8 (ch6.getD i.val 0) (ch6.getD j.val 0) = CartanMatrix.A 2 i j)) = true ∧
     ((List.finRange 1).all fun i => (List.finRange 1).all fun j =>
       decide (WebMotion.pair8 (ch7.getD i.val 0) (ch7.getD j.val 0) = CartanMatrix.A 1 i j)) = true) ∧
    (([3, 4, 5, 6, 7] : List ℕ).all fun n =>
      Physics.Particles.StandardModelBase.e8Roots.all fun r =>
        !(decide (0 < ∑ i : Fin 8, r i) &&
          ((List.finRange 8).all fun j => !(decide (j.val < n)) ||
            decide (WebMotion.pair8 r (Roof.node j) = 0))) ||
        decide (r 0 = 0 ∨ r 0 = 2)) = true ∧
    (Ten.q8 ![1, 1, 2, 2, 1, 0, 0, 0] = 2 ∧
     WebMotion.pair8 ![1, 1, 2, 2, 1, 0, 0, 0] (Roof.node 0) = 0 ∧
     WebMotion.pair8 ![1, 1, 2, 2, 1, 0, 0, 0] (Roof.node 1) = 0) := by
  decide +kernel

private def key8T8 (t : T8) : ℤ :=
  (((((((t.1 + 16) * 32 + (t.2.1 + 16)) * 32 + (t.2.2.1 + 16)) * 32 +
    (t.2.2.2.1 + 16)) * 32 + (t.2.2.2.2.1 + 16)) * 32 + (t.2.2.2.2.2.1 + 16)) * 32 +
    (t.2.2.2.2.2.2.1 + 16)) * 32 + (t.2.2.2.2.2.2.2 + 16)

private def e8RootsT8 : List T8 := Physics.Particles.StandardModelBase.e8Roots.map toT8

private lemma e8RootsT8_map : e8RootsT8.map t8ToFun = Physics.Particles.StandardModelBase.e8Roots := by
  simp [e8RootsT8, List.map_map, Function.comp_def, t8ToFun_toT8]

private lemma glue_buckets_5hist_chk :
    (([0, 1] : List ℤ).map (fun k => e8RootsT8.countP fun t => t.2.2.2.2.2.2.2 % 2 = k) = [128, 112]) ∧
    (([0, 1, 2] : List ℤ).map (fun k => e8RootsT8.countP fun t => t.2.2.2.2.2.2.1 % 3 = k) = [78, 81, 81]) ∧
    (([0, 1, 2, 3] : List ℤ).map (fun k => e8RootsT8.countP fun t => t.2.2.2.2.2.1 % 4 = k) = [52, 64, 60, 64]) ∧
    (([0, 1, 2, 3, 4] : List ℤ).map (fun k => e8RootsT8.countP fun t => t.2.2.2.2.1 % 5 = k) = [40, 50, 50, 50, 50]) ∧
    (([0, 1, 2, 3, 4, 5] : List ℤ).map (fun k => e8RootsT8.countP fun t => t.2.2.2.1 % 6 = k) = [38, 36, 45, 40, 45, 36]) := by
  decide +kernel

private lemma glue_buckets_keys_bounded_chk :
    (GaugeAnomaliesAndChirality.d5RootsList ++ E10126AndE11E12GravityLine.a3Roots12).all isBounded16 = true ∧
    Physics.Particles.StandardModelBase.copyList4.all isBounded16 = true ∧
    GaugeAnomaliesAndChirality.tens60.all isBounded16 = true ∧
    (Physics.Particles.StandardModelBase.copyList4.map Neg.neg).all isBounded16 = true ∧
    (Physics.Particles.Z5Z6OrbifoldAndNelsonBarrCP.coltrip36 ++ Physics.Particles.Z5Z6OrbifoldAndNelsonBarrCP.higgs24Pos ++
      Physics.Particles.Z5Z6OrbifoldAndNelsonBarrCP.higgs24Neg).all isBounded16 = true := by
  decide +kernel

private lemma glue_buckets_keys_chk :
    (let kD5A3 := (GaugeAnomaliesAndChirality.d5RootsList ++ E10126AndE11E12GravityLine.a3Roots12).map key8
     let kCopy4 := Physics.Particles.StandardModelBase.copyList4.map key8
     let kTens := GaugeAnomaliesAndChirality.tens60.map key8
     let kCopy4Neg := (Physics.Particles.StandardModelBase.copyList4.map Neg.neg).map key8
     let kSplit := (Physics.Particles.Z5Z6OrbifoldAndNelsonBarrCP.coltrip36 ++ Physics.Particles.Z5Z6OrbifoldAndNelsonBarrCP.higgs24Pos ++
       Physics.Particles.Z5Z6OrbifoldAndNelsonBarrCP.higgs24Neg).map key8
     e8RootsT8.all (fun t =>
       let r5m4 := t.2.2.2.2.2.1 % 4
       let kr := key8T8 t
       decide ((r5m4 = 0 ↔ kr ∈ kD5A3) ∧ (r5m4 = 1 ↔ kr ∈ kCopy4) ∧
         (r5m4 = 2 ↔ kr ∈ kTens) ∧ (r5m4 = 3 ↔ kr ∈ kCopy4Neg))) = true ∧
     e8RootsT8.all (fun t =>
       let kr := key8T8 t
       decide (kr ∈ kTens ↔ kr ∈ kSplit)) = true) := by
  decide +kernel

private lemma glue_buckets_chk :
    (([0, 1] : List ℤ).map (fun k => Physics.Particles.StandardModelBase.e8Roots.countP fun r => r 7 % 2 = k) = [128, 112]) ∧
    (([0, 1, 2] : List ℤ).map (fun k => Physics.Particles.StandardModelBase.e8Roots.countP fun r => r 6 % 3 = k) = [78, 81, 81]) ∧
    (([0, 1, 2, 3] : List ℤ).map (fun k => Physics.Particles.StandardModelBase.e8Roots.countP fun r => r 5 % 4 = k) = [52, 64, 60, 64]) ∧
    (([0, 1, 2, 3, 4] : List ℤ).map (fun k => Physics.Particles.StandardModelBase.e8Roots.countP fun r => r 4 % 5 = k) = [40, 50, 50, 50, 50]) ∧
    (([0, 1, 2, 3, 4, 5] : List ℤ).map (fun k => Physics.Particles.StandardModelBase.e8Roots.countP fun r => r 3 % 6 = k) = [38, 36, 45, 40, 45, 36]) ∧
    Physics.Particles.StandardModelBase.e8Roots.all (fun r =>
      decide ((r 5 % 4 = 0 ↔ r ∈ GaugeAnomaliesAndChirality.d5RootsList ++ E10126AndE11E12GravityLine.a3Roots12) ∧
        (r 5 % 4 = 1 ↔ r ∈ Physics.Particles.StandardModelBase.copyList4) ∧
        (r 5 % 4 = 2 ↔ r ∈ GaugeAnomaliesAndChirality.tens60) ∧
        (r 5 % 4 = 3 ↔ r ∈ Physics.Particles.StandardModelBase.copyList4.map Neg.neg))) = true ∧
    Physics.Particles.StandardModelBase.e8Roots.all (fun r =>
      decide ((r ∈ GaugeAnomaliesAndChirality.tens60 ↔
        r ∈ Physics.Particles.Z5Z6OrbifoldAndNelsonBarrCP.coltrip36 ++ Physics.Particles.Z5Z6OrbifoldAndNelsonBarrCP.higgs24Pos ++
          Physics.Particles.Z5Z6OrbifoldAndNelsonBarrCP.higgs24Neg))) = true := by
  have hh := glue_buckets_5hist_chk
  have hbd := glue_buckets_keys_bounded_chk
  have hk := glue_buckets_keys_chk
  dsimp only at hk
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hh.1]; refine List.map_congr_left fun k _ => ?_; rw [← e8RootsT8_map, List.countP_map]
    exact congrArg (fun p => e8RootsT8.countP p)
      (funext fun t => by simp [t8ToFun]; exact decide_eq_decide.mpr Iff.rfl)
  · rw [← hh.2.1]; refine List.map_congr_left fun k _ => ?_; rw [← e8RootsT8_map, List.countP_map]
    exact congrArg (fun p => e8RootsT8.countP p)
      (funext fun t => by simp [t8ToFun]; exact decide_eq_decide.mpr Iff.rfl)
  · rw [← hh.2.2.1]; refine List.map_congr_left fun k _ => ?_; rw [← e8RootsT8_map, List.countP_map]
    exact congrArg (fun p => e8RootsT8.countP p)
      (funext fun t => by simp [t8ToFun]; exact decide_eq_decide.mpr Iff.rfl)
  · rw [← hh.2.2.2.1]; refine List.map_congr_left fun k _ => ?_; rw [← e8RootsT8_map, List.countP_map]
    exact congrArg (fun p => e8RootsT8.countP p)
      (funext fun t => by simp [t8ToFun]; exact decide_eq_decide.mpr Iff.rfl)
  · rw [← hh.2.2.2.2]; refine List.map_congr_left fun k _ => ?_; rw [← e8RootsT8_map, List.countP_map]
    exact congrArg (fun p => e8RootsT8.countP p)
      (funext fun t => by simp [t8ToFun]; exact decide_eq_decide.mpr Iff.rfl)
  · rw [List.all_eq_true]
    intro r hr
    have hbr := List.all_eq_true.mp e8Roots_bounded16 r hr
    have ht : toT8 r ∈ e8RootsT8 := List.mem_map.mpr ⟨r, hr, rfl⟩
    have hkt := List.all_eq_true.mp hk.1 (toT8 r) ht
    simp only [decide_eq_true_eq] at hkt ⊢
    have hm1 := mem_list_iff_key hbd.1 hbr
    have hm2 := mem_list_iff_key hbd.2.1 hbr
    have hm3 := mem_list_iff_key hbd.2.2.1 hbr
    have hm4 := mem_list_iff_key hbd.2.2.2.1 hbr
    simp only [decide_eq_true_eq] at hm1 hm2 hm3 hm4
    have kr_eq : key8T8 (toT8 r) = key8 r := rfl
    have r5_eq : (toT8 r).2.2.2.2.2.1 = r 5 := rfl
    rw [kr_eq, r5_eq] at hkt
    exact ⟨hkt.1.trans hm1.symm, hkt.2.1.trans hm2.symm,
      hkt.2.2.1.trans hm3.symm, hkt.2.2.2.trans hm4.symm⟩
  · rw [List.all_eq_true]
    intro r hr
    have hbr := List.all_eq_true.mp e8Roots_bounded16 r hr
    have ht : toT8 r ∈ e8RootsT8 := List.mem_map.mpr ⟨r, hr, rfl⟩
    have hkt := List.all_eq_true.mp hk.2 (toT8 r) ht
    simp only [decide_eq_true_eq] at hkt ⊢
    have hm3 := mem_list_iff_key hbd.2.2.1 hbr
    have hm5 := mem_list_iff_key hbd.2.2.2.2 hbr
    simp only [decide_eq_true_eq] at hm3 hm5
    have kr_eq : key8T8 (toT8 r) = key8 r := rfl
    rw [kr_eq] at hkt
    exact hm3.trans (hkt.trans hm5.symm)

private lemma glue_ortho_34567_chk :
    (Physics.Particles.StandardModelBase.e8Roots.filter (fun r => decide (r 3 = 1))).all (fun r =>
      let ust := projStoreyInt gst3 r
      let uam := projAmInt (n := 3) (m := 5) rfl gam3 r
      decide (ust + uam = (6 : ℤ) • r ∧ WebMotion.pair8 ust uam = 0 ∧
        Ten.q8 ust = 42 ∧ Ten.q8 uam = 30)) = true ∧
    (Physics.Particles.StandardModelBase.e8Roots.filter (fun r => decide (r 4 = 1))).all (fun r =>
      let ust := projStoreyInt gst4 r
      let uam := projAmInt (n := 4) (m := 4) rfl gam4 r
      decide (ust + uam = (5 : ℤ) • r ∧ WebMotion.pair8 ust uam = 0 ∧
        Ten.q8 ust = 30 ∧ Ten.q8 uam = 20)) = true ∧
    (Physics.Particles.StandardModelBase.e8Roots.filter (fun r => decide (r 5 = 1))).all (fun r =>
      let ust := projStoreyInt gst5 r
      let uam := projAmInt (n := 5) (m := 3) rfl gam5 r
      decide (ust + uam = (4 : ℤ) • r ∧ WebMotion.pair8 ust uam = 0 ∧
        Ten.q8 ust = 20 ∧ Ten.q8 uam = 12)) = true ∧
    (Physics.Particles.StandardModelBase.e8Roots.filter (fun r => decide (r 6 = 1))).all (fun r =>
      let ust := projStoreyInt gst6 r
      let uam := projAmInt (n := 6) (m := 2) rfl gam6 r
      decide (ust + uam = (3 : ℤ) • r ∧ WebMotion.pair8 ust uam = 0 ∧
        Ten.q8 ust = 12 ∧ Ten.q8 uam = 6)) = true ∧
    (Physics.Particles.StandardModelBase.e8Roots.filter (fun r => decide (r 7 = 1))).all (fun r =>
      let ust := projStoreyInt gst7 r
      let uam := projAmInt (n := 7) (m := 1) rfl gam7 r
      decide (ust + uam = (2 : ℤ) • r ∧ WebMotion.pair8 ust uam = 0 ∧
        Ten.q8 ust = 6 ∧ Ten.q8 uam = 2)) = true := by
  decide +kernel

/-- Rational `E_8` quadratic form `vᵀ * E8lit * v` on `Fin 8 → ℚ`. -/
def q8Q (v : Fin 8 → ℚ) : ℚ :=
  ∑ i : Fin 8, ∑ j : Fin 8, v i * (Ten.E8lit i j : ℚ) * v j

private lemma q8Q_div_int (u : Fin 8 → ℤ) (d : ℤ) (_hd : d ≠ 0) :
    q8Q (fun i => (u i : ℚ) / (d : ℚ)) = (Ten.q8 u : ℚ) / ((d : ℚ) ^ 2) := by
  unfold q8Q Ten.q8
  simp only [Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **CRY-275 (Storey-by-storey mirrors, `D_6`/`E_7` branching, glue buckets, and orthogonal projections):**
1. Wires `Roof.blind_card` (`[126, 60, 30, 20, 12, 6, 2]` for `n = 1..7`).
2. For `n = 3..7`, `Roof.chainOf n` realizes the exact `A_{8-n}` Cartan matrix, every positive root
   satisfying `Roof.BlindCond n r` has `r 0 ∈ {0, 2}`, whereas `beta := ![1,1,2,2,1,0,0,0]` (`r 0 = 1`)
   satisfies `Roof.BlindCond 2`.
3. `r n % (9 - n)` splits `e8Roots` into `[128,112]`, `[78,81,81]`, `[52,64,60,64]`, `[40,50,50,50,50]`,
   `[38,36,45,40,45,36]`, with exact `n = 5` match to `d5RootsList ++ a3Roots12`, `copyList4`,
   `coltrip36 ++ higgs24Pos ++ higgs24Neg`, and `-copyList4`.
4. For `n = 3..7` (`m = 8 - n`), every root with `r n = 1` splits as `r = v_st + v_Am`
   with `q8Q v_st = (m + 2) / (m + 1)` and `q8Q v_Am = m / (m + 1)` (`q8Q v_st + q8Q v_Am = 2`,
   discriminant match; `pair8` orthogonality of the integer numerators `ust, uam` is checked in `glue_ortho_34567_chk`). -/
theorem CRY275_storey_mirrors_and_glue :
    (∀ n : ℕ, 1 ≤ n → n ≤ 7 →
      (Roof.Blind n).ncard = [240, 126, 60, 30, 20, 12, 6, 2, 0].getD n 0) ∧
    ((∀ i j : Fin 5, WebMotion.pair8 ((Roof.chainOf 3).getD i.val 0) ((Roof.chainOf 3).getD j.val 0) = CartanMatrix.A 5 i j) ∧
     (∀ i j : Fin 4, WebMotion.pair8 ((Roof.chainOf 4).getD i.val 0) ((Roof.chainOf 4).getD j.val 0) = CartanMatrix.A 4 i j) ∧
     (∀ i j : Fin 3, WebMotion.pair8 ((Roof.chainOf 5).getD i.val 0) ((Roof.chainOf 5).getD j.val 0) = CartanMatrix.A 3 i j) ∧
     (∀ i j : Fin 2, WebMotion.pair8 ((Roof.chainOf 6).getD i.val 0) ((Roof.chainOf 6).getD j.val 0) = CartanMatrix.A 2 i j) ∧
     (∀ i j : Fin 1, WebMotion.pair8 ((Roof.chainOf 7).getD i.val 0) ((Roof.chainOf 7).getD j.val 0) = CartanMatrix.A 1 i j)) ∧
    (∀ n ∈ ([3, 4, 5, 6, 7] : List ℕ), ∀ r ∈ Physics.Particles.StandardModelBase.e8Roots,
      0 < ∑ i : Fin 8, r i → Roof.BlindCond n r → r 0 = 0 ∨ r 0 = 2) ∧
    (IsRoot E8 ![1, 1, 2, 2, 1, 0, 0, 0] ∧ Roof.BlindCond 2 ![1, 1, 2, 2, 1, 0, 0, 0]) ∧
    ((([0, 1] : List ℤ).map (fun k => Physics.Particles.StandardModelBase.e8Roots.countP fun r => r 7 % 2 = k) = [128, 112]) ∧
     (([0, 1, 2] : List ℤ).map (fun k => Physics.Particles.StandardModelBase.e8Roots.countP fun r => r 6 % 3 = k) = [78, 81, 81]) ∧
     (([0, 1, 2, 3] : List ℤ).map (fun k => Physics.Particles.StandardModelBase.e8Roots.countP fun r => r 5 % 4 = k) = [52, 64, 60, 64]) ∧
     (([0, 1, 2, 3, 4] : List ℤ).map (fun k => Physics.Particles.StandardModelBase.e8Roots.countP fun r => r 4 % 5 = k) = [40, 50, 50, 50, 50]) ∧
     (([0, 1, 2, 3, 4, 5] : List ℤ).map (fun k => Physics.Particles.StandardModelBase.e8Roots.countP fun r => r 3 % 6 = k) = [38, 36, 45, 40, 45, 36])) ∧
    (∀ r ∈ Physics.Particles.StandardModelBase.e8Roots,
      (r 5 % 4 = 0 ↔ r ∈ GaugeAnomaliesAndChirality.d5RootsList ++ E10126AndE11E12GravityLine.a3Roots12) ∧
      (r 5 % 4 = 1 ↔ r ∈ Physics.Particles.StandardModelBase.copyList4) ∧
      (r 5 % 4 = 2 ↔ r ∈ Physics.Particles.Z5Z6OrbifoldAndNelsonBarrCP.coltrip36 ++ Physics.Particles.Z5Z6OrbifoldAndNelsonBarrCP.higgs24Pos ++ Physics.Particles.Z5Z6OrbifoldAndNelsonBarrCP.higgs24Neg) ∧
      (r 5 % 4 = 3 ↔ r ∈ Physics.Particles.StandardModelBase.copyList4.map Neg.neg)) ∧
    ((∀ r ∈ Physics.Particles.StandardModelBase.e8Roots, r 3 = 1 →
        let vst : Fin 8 → ℚ := fun i => ((projStoreyInt gst3 r) i : ℚ) / 6
        let vam : Fin 8 → ℚ := fun i => (projAmInt (n := 3) (m := 5) rfl gam3 r i : ℚ) / 6
        (∀ i, vst i + vam i = (r i : ℚ)) ∧ q8Q vst = 7 / 6 ∧ q8Q vam = 5 / 6) ∧
     (∀ r ∈ Physics.Particles.StandardModelBase.e8Roots, r 4 = 1 →
        let vst : Fin 8 → ℚ := fun i => ((projStoreyInt gst4 r) i : ℚ) / 5
        let vam : Fin 8 → ℚ := fun i => (projAmInt (n := 4) (m := 4) rfl gam4 r i : ℚ) / 5
        (∀ i, vst i + vam i = (r i : ℚ)) ∧ q8Q vst = 6 / 5 ∧ q8Q vam = 4 / 5) ∧
     (∀ r ∈ Physics.Particles.StandardModelBase.e8Roots, r 5 = 1 →
        let vst : Fin 8 → ℚ := fun i => ((projStoreyInt gst5 r) i : ℚ) / 4
        let vam : Fin 8 → ℚ := fun i => (projAmInt (n := 5) (m := 3) rfl gam5 r i : ℚ) / 4
        (∀ i, vst i + vam i = (r i : ℚ)) ∧ q8Q vst = 5 / 4 ∧ q8Q vam = 3 / 4) ∧
     (∀ r ∈ Physics.Particles.StandardModelBase.e8Roots, r 6 = 1 →
        let vst : Fin 8 → ℚ := fun i => ((projStoreyInt gst6 r) i : ℚ) / 3
        let vam : Fin 8 → ℚ := fun i => (projAmInt (n := 6) (m := 2) rfl gam6 r i : ℚ) / 3
        (∀ i, vst i + vam i = (r i : ℚ)) ∧ q8Q vst = 4 / 3 ∧ q8Q vam = 2 / 3) ∧
     (∀ r ∈ Physics.Particles.StandardModelBase.e8Roots, r 7 = 1 →
        let vst : Fin 8 → ℚ := fun i => ((projStoreyInt gst7 r) i : ℚ) / 2
        let vam : Fin 8 → ℚ := fun i => (projAmInt (n := 7) (m := 1) rfl gam7 r i : ℚ) / 2
        (∀ i, vst i + vam i = (r i : ℚ)) ∧ q8Q vst = 3 / 2 ∧ q8Q vam = 1 / 2)) := by
  have hb := blind_chains_and_branch_chk
  have hg := glue_buckets_chk
  have ho := glue_ortho_34567_chk
  have hch :
      (∀ i j : Fin 5, WebMotion.pair8 ((Roof.chainOf 3).getD i.val 0) ((Roof.chainOf 3).getD j.val 0) = CartanMatrix.A 5 i j) ∧
      (∀ i j : Fin 4, WebMotion.pair8 ((Roof.chainOf 4).getD i.val 0) ((Roof.chainOf 4).getD j.val 0) = CartanMatrix.A 4 i j) ∧
      (∀ i j : Fin 3, WebMotion.pair8 ((Roof.chainOf 5).getD i.val 0) ((Roof.chainOf 5).getD j.val 0) = CartanMatrix.A 3 i j) ∧
      (∀ i j : Fin 2, WebMotion.pair8 ((Roof.chainOf 6).getD i.val 0) ((Roof.chainOf 6).getD j.val 0) = CartanMatrix.A 2 i j) ∧
      (∀ i j : Fin 1, WebMotion.pair8 ((Roof.chainOf 7).getD i.val 0) ((Roof.chainOf 7).getD j.val 0) = CartanMatrix.A 1 i j) := by
    rcases hb.1 with ⟨_, _, _, _, _, h3, h4, h5, h6, h7⟩
    refine ⟨fun i j => ?_, fun i j => ?_, fun i j => ?_, fun i j => ?_, fun i j => ?_⟩
    · exact decide_eq_true_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp h3 i (List.mem_finRange i)) j (List.mem_finRange j))
    · exact decide_eq_true_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp h4 i (List.mem_finRange i)) j (List.mem_finRange j))
    · exact decide_eq_true_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp h5 i (List.mem_finRange i)) j (List.mem_finRange j))
    · exact decide_eq_true_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp h6 i (List.mem_finRange i)) j (List.mem_finRange j))
    · exact decide_eq_true_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp h7 i (List.mem_finRange i)) j (List.mem_finRange j))
  refine ⟨fun n _ hn => Roof.blind_card n (by omega), hch, ?_, ?_,
    ⟨hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.1, hg.2.2.2.2.1⟩, ?_, ?_⟩
  · intro n hn r hr hpos hbc
    have hall := List.all_eq_true.mp (List.all_eq_true.mp hb.2.1 n hn) r hr
    have hall_j : ((List.finRange 8).all fun j => !(decide (j.val < n)) ||
        decide (WebMotion.pair8 r (Roof.node j) = 0)) = true := by
      rw [List.all_eq_true]
      intro j _
      by_cases hjn : j.val < n
      · have hp0 : WebMotion.pair8 r (Roof.node j) = 0 := by
          have := hbc j hjn; rwa [pair8_eq_placePair]
        simp [hjn, hp0]
      · simp [hjn]
    simpa [hpos, hall_j] using hall
  · refine ⟨(Physics.Particles.StandardModelBase.mem_e8Roots_iff_isRoot _).1 ((mem_e8Roots_iff_q8_eq_two _).2 hb.2.2.1), fun j hj => ?_⟩
    rw [← pair8_eq_placePair]
    have hj01 : j = 0 ∨ j = 1 := by
      have : j.val < 2 := hj
      rcases (by omega : j.val = 0 ∨ j.val = 1) with h0 | h1
      · left; exact Fin.ext h0
      · right; exact Fin.ext h1
    rcases hj01 with rfl | rfl
    · exact hb.2.2.2.1
    · exact hb.2.2.2.2
  · intro r hr
    have h1 := List.all_eq_true.mp hg.2.2.2.2.2.1 r hr
    have h2 := List.all_eq_true.mp hg.2.2.2.2.2.2 r hr
    simp only [decide_eq_true_eq] at h1 h2
    exact ⟨h1.1, h1.2.1, h1.2.2.1.trans h2, h1.2.2.2⟩
  · have hstep : ∀ {d : ℤ} (hd : d ≠ 0) (u1 u2 r : Fin 8 → ℤ) (a b : ℚ),
        u1 + u2 = d • r → (Ten.q8 u1 : ℚ) / ((d : ℚ) ^ 2) = a →
        (Ten.q8 u2 : ℚ) / ((d : ℚ) ^ 2) = b →
        (∀ i, (u1 i : ℚ) / d + (u2 i : ℚ) / d = r i) ∧
          q8Q (fun i => (u1 i : ℚ) / d) = a ∧ q8Q (fun i => (u2 i : ℚ) / d) = b := by
      intro d hd u1 u2 r a b hadd ha hb
      refine ⟨fun i => ?_, ?_, ?_⟩
      · have hi := congrFun hadd i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi
        have hQ : (u1 i : ℚ) + (u2 i : ℚ) = (d : ℚ) * (r i : ℚ) := by exact_mod_cast hi
        have hdQ : (d : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hd
        field_simp [hdQ]; linarith
      · rw [q8Q_div_int u1 d hd]; exact ha
      · rw [q8Q_div_int u2 d hd]; exact hb
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro r hr hrn
      have hc := List.all_eq_true.mp ho.1 r (List.mem_filter.mpr ⟨hr, by simpa using hrn⟩)
      simp only [decide_eq_true_eq] at hc
      exact hstep (by norm_num) _ _ r (7/6) (5/6) hc.1 (by rw [hc.2.2.1]; norm_num) (by rw [hc.2.2.2]; norm_num)
    · intro r hr hrn
      have hc := List.all_eq_true.mp ho.2.1 r (List.mem_filter.mpr ⟨hr, by simpa using hrn⟩)
      simp only [decide_eq_true_eq] at hc
      exact hstep (by norm_num) _ _ r (6/5) (4/5) hc.1 (by rw [hc.2.2.1]; norm_num) (by rw [hc.2.2.2]; norm_num)
    · intro r hr hrn
      have hc := List.all_eq_true.mp ho.2.2.1 r (List.mem_filter.mpr ⟨hr, by simpa using hrn⟩)
      simp only [decide_eq_true_eq] at hc
      exact hstep (by norm_num) _ _ r (5/4) (3/4) hc.1 (by rw [hc.2.2.1]; norm_num) (by rw [hc.2.2.2]; norm_num)
    · intro r hr hrn
      have hc := List.all_eq_true.mp ho.2.2.2.1 r (List.mem_filter.mpr ⟨hr, by simpa using hrn⟩)
      simp only [decide_eq_true_eq] at hc
      exact hstep (by norm_num) _ _ r (4/3) (2/3) hc.1 (by rw [hc.2.2.1]; norm_num) (by rw [hc.2.2.2]; norm_num)
    · intro r hr hrn
      have hc := List.all_eq_true.mp ho.2.2.2.2 r (List.mem_filter.mpr ⟨hr, by simpa using hrn⟩)
      simp only [decide_eq_true_eq] at hc
      exact hstep (by norm_num) _ _ r (3/2) (1/2) hc.1 (by rw [hc.2.2.1]; norm_num) (by rw [hc.2.2.2]; norm_num)

/-! ### §A9. `CRY-276`: Twelve Nodes (`6/12`, Classes of `3`, and `m_web = 1` Exclusion) -/

/-- Exact embedding of `(y, k)` (`Fin 10 → ℤ`, `Fin 2 → ℤ`) into `Fin 12 → ℤ`
satisfying `nrmE 12 (toE12 y k) = nrmExt 2 y k`. -/
def toE12 (y : Fin 10 → ℤ) (k : Fin 2 → ℤ) : Fin 12 → ℤ :=
  let v10 := WebMotion.ofWeb (Ten.xpart y) (Ten.level y) (Ten.frame y - k 0)
  fun i => if h : i.val < 10 then v10 ⟨i.val, h⟩ else if i.val = 10 then k 0 else k 1

/-- Mod-`3` class `(k 0 + k 1 : ZMod 3)` of the `A_2` tail of `E_12`. -/
def qClass3 (k : Fin 2 → ℤ) : ZMod 3 := ((k 0 + k 1 : ℤ) : ZMod 3)

/-- Scaled dual fundamental weights `3 * w_11`, `3 * w_12` for `C_12`. -/
def dualWeight12_11_num : Fin 12 → ℤ := ![-4, -6, -8, -12, -10, -8, -6, -4, -2, 0, 2, 1]
def dualWeight12_12_num : Fin 12 → ℤ := ![-2, -3, -4, -6, -5, -4, -3, -2, -1, 0, 1, 2]

private lemma cartanE12_row11 :
    ∀ j : Fin 12, E10126AndE11E12GravityLine.cartanE 12 11 j =
      if j = 10 then -1 else if j = 11 then 2 else 0 := by
  decide +kernel

private lemma cartanE12_row10 :
    ∀ j : Fin 12, E10126AndE11E12GravityLine.cartanE 12 10 j =
      if j = 9 then -1 else if j = 10 then 2 else if j = 11 then -1 else 0 := by
  decide +kernel

private lemma cartanE12_block10_chk :
    Physics.SpaceTime.Core.matEqBool ((E10126AndE11E12GravityLine.cartanE 12).submatrix
      (Fin.castLE (by omega)) (Fin.castLE (by omega))) Ten.C10 = true := by
  decide +kernel

private lemma cartanE12_block10 :
    ∀ i j : Fin 10,
      E10126AndE11E12GravityLine.cartanE 12 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ = Ten.C10 i j :=
  fun i j => congrFun (congrFun (Physics.SpaceTime.Core.mat_eq_of_bool cartanE12_block10_chk) i) j

private lemma cartanE12_tail_col10 :
    ∀ i : Fin 10, E10126AndE11E12GravityLine.cartanE 12 ⟨i.val, by omega⟩ 10 =
      if i = 9 then -1 else 0 := by
  decide +kernel

private lemma cartanE12_tail_col11 :
    ∀ i : Fin 10, E10126AndE11E12GravityLine.cartanE 12 ⟨i.val, by omega⟩ 11 = 0 := by
  decide +kernel

private lemma sum_univ12_split (f : Fin 12 → ℤ) :
    (∑ i : Fin 12, f i) =
      (∑ i : Fin 10, f ⟨i.val, by omega⟩) + f 10 + f 11 := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  rfl

private lemma toE12_lt10 (y : Fin 10 → ℤ) (k : Fin 2 → ℤ) (i : Fin 10) :
    toE12 y k ⟨i.val, by omega⟩ =
      WebMotion.ofWeb (Ten.xpart y) (Ten.level y) (Ten.frame y - k 0) i := by
  simp [toE12, i.isLt]

private lemma toE12_10 (y : Fin 10 → ℤ) (k : Fin 2 → ℤ) : toE12 y k 10 = k 0 := by
  simp [toE12]

private lemma toE12_11 (y : Fin 10 → ℤ) (k : Fin 2 → ℤ) : toE12 y k 11 = k 1 := by
  simp [toE12]

private lemma mulVec_cartanE12_toE12_11 (y : Fin 10 → ℤ) (k : Fin 2 → ℤ) :
    (E10126AndE11E12GravityLine.cartanE 12 *ᵥ toE12 y k) 11 = -k 0 + 2 * k 1 := by
  simp only [Matrix.mulVec, dotProduct, sum_univ12_split, cartanE12_row11, toE12_10, toE12_11]
  have hsum0 : (∑ i : Fin 10,
      (if (⟨i.val, by omega⟩ : Fin 12) = 10 then (-1 : ℤ)
       else if (⟨i.val, by omega⟩ : Fin 12) = 11 then 2 else 0) *
      toE12 y k ⟨i.val, by omega⟩) = 0 :=
    Finset.sum_eq_zero fun i _ => by
      have hne10 : (⟨i.val, by omega⟩ : Fin 12) ≠ 10 :=
        Fin.ne_of_val_ne (by change i.val ≠ 10; omega)
      have hne11 : (⟨i.val, by omega⟩ : Fin 12) ≠ 11 :=
        Fin.ne_of_val_ne (by change i.val ≠ 11; omega)
      simp [hne10, hne11]
  rw [hsum0]
  simp

private lemma mulVec_cartanE12_toE12_10 (y : Fin 10 → ℤ) (k : Fin 2 → ℤ) :
    (E10126AndE11E12GravityLine.cartanE 12 *ᵥ toE12 y k) 10 = MirrorLadder.pair11 y k := by
  simp only [Matrix.mulVec, dotProduct, sum_univ12_split, cartanE12_row10, toE12_10, toE12_11]
  have hsum9 : (∑ i : Fin 10,
      (if (⟨i.val, by omega⟩ : Fin 12) = 9 then (-1 : ℤ)
       else if (⟨i.val, by omega⟩ : Fin 12) = 10 then 2
       else if (⟨i.val, by omega⟩ : Fin 12) = 11 then -1 else 0) *
      toE12 y k ⟨i.val, by omega⟩) = -Ten.level y := by
    rw [Finset.sum_eq_single 9]
    · rw [toE12_lt10]
      have h9 : (WebMotion.ofWeb (Ten.xpart y) (Ten.level y) (Ten.frame y - k 0)) 9 = Ten.level y := rfl
      simp [h9]
    · intro i _ hi9
      have hne9 : (⟨i.val, by omega⟩ : Fin 12) ≠ 9 :=
        Fin.ne_of_val_ne (by change i.val ≠ 9; intro h; exact hi9 (Fin.ext h))
      have hne10 : (⟨i.val, by omega⟩ : Fin 12) ≠ 10 :=
        Fin.ne_of_val_ne (by change i.val ≠ 10; omega)
      have hne11 : (⟨i.val, by omega⟩ : Fin 12) ≠ 11 :=
        Fin.ne_of_val_ne (by change i.val ≠ 11; omega)
      simp [hne9, hne10, hne11]
    · intro hmem; exact absurd (Finset.mem_univ (9 : Fin 10)) hmem
  rw [hsum9]
  simp [MirrorLadder.pair11, MirrorLadder.kSecond]
  ring

private lemma c12_dual_weights_chk :
    E10126AndE11E12GravityLine.cartanE 12 *ᵥ dualWeight12_11_num = Pi.single 10 (3 : ℤ) ∧
    E10126AndE11E12GravityLine.cartanE 12 *ᵥ dualWeight12_12_num = Pi.single 11 (3 : ℤ) ∧
    E10126AndE11E12GravityLine.nrmE 12 dualWeight12_11_num = 6 ∧
    E10126AndE11E12GravityLine.nrmE 12 dualWeight12_12_num = 6 ∧
    E10126AndE11E12GravityLine.pairE 12 dualWeight12_11_num dualWeight12_12_num = 3 := by
  decide +kernel

/-- **CRY-276 (Twelve nodes: `det(C_12) = -3`, `qA 2 k ≠ 4` exclusion, `((0,1,3), 2)` step-1 fail,
exact `s_12` tail action, mod-`3` class transformation, and dual weights `w11^2 = w12^2 = 2/3, pair = 1/3`):** -/
theorem CRY276_twelve_nodes :
    (PocketLadder.cartanCN 12).det = -3 ∧
    (∀ k : Fin 2 → ℤ, MirrorLadder.qA 2 k ≠ 4) ∧
    (MirrorLadder.s11Y (WebMotion.ofWeb 0 1 3) ![2] = WebMotion.ofWeb 0 1 0 ∧
      MirrorLadder.s11K (WebMotion.ofWeb 0 1 3) ![2] = ![-1] ∧
      MirrorLadder.nrmExt 1 (WebMotion.ofWeb 0 1 3) ![2] = 2) ∧
    (∀ y : Fin 10 → ℤ, ∀ k : Fin 2 → ℤ,
      E10126AndE11E12GravityLine.nrmE 12 (toE12 y k) = MirrorLadder.nrmExt 2 y k ∧
      E10126AndE11E12GravityLine.sE 12 11 (toE12 y k) = toE12 y ![k 0, k 0 - k 1] ∧
      E10126AndE11E12GravityLine.sE 12 10 (toE12 y k) =
        toE12 (MirrorLadder.s11Y y k) (MirrorLadder.s11K y k) ∧
      qClass3 ![k 0, k 0 - k 1] = -qClass3 k ∧
      qClass3 (MirrorLadder.s11K y k) = (Ten.level y : ZMod 3) - qClass3 k) ∧
    (E10126AndE11E12GravityLine.sE 12 11 (toE12 0 ![1, 0]) = toE12 0 ![1, 1] ∧
     E10126AndE11E12GravityLine.sE 12 11 (toE12 0 ![2, 1]) = toE12 0 ![2, 1] ∧
     E10126AndE11E12GravityLine.sE 12 11 (toE12 0 ![1, 2]) = toE12 0 ![1, -1] ∧
     E10126AndE11E12GravityLine.sE 12 11 (toE12 0 ![2, 0]) = toE12 0 ![2, 2]) ∧
    (E10126AndE11E12GravityLine.cartanE 12 *ᵥ dualWeight12_11_num = Pi.single 10 (3 : ℤ) ∧
     E10126AndE11E12GravityLine.cartanE 12 *ᵥ dualWeight12_12_num = Pi.single 11 (3 : ℤ) ∧
     (E10126AndE11E12GravityLine.nrmE 12 dualWeight12_11_num : ℚ) / 9 = 2 / 3 ∧
     (E10126AndE11E12GravityLine.nrmE 12 dualWeight12_12_num : ℚ) / 9 = 2 / 3 ∧
     (E10126AndE11E12GravityLine.pairE 12 dualWeight12_11_num dualWeight12_12_num : ℚ) / 9 = 1 / 3) := by
  have hdet12 : (PocketLadder.cartanCN 12).det = -3 := by
    have h := RecurrenceAndLadder.cartanCN_det_eq_neg_succ 2
    simpa using h
  have hpair : ∀ y : Fin 10 → ℤ, ∀ k : Fin 2 → ℤ,
      E10126AndE11E12GravityLine.nrmE 12 (toE12 y k) = MirrorLadder.nrmExt 2 y k ∧
      E10126AndE11E12GravityLine.sE 12 11 (toE12 y k) = toE12 y ![k 0, k 0 - k 1] ∧
      E10126AndE11E12GravityLine.sE 12 10 (toE12 y k) =
        toE12 (MirrorLadder.s11Y y k) (MirrorLadder.s11K y k) ∧
      qClass3 ![k 0, k 0 - k 1] = -qClass3 k ∧
      qClass3 (MirrorLadder.s11K y k) = (Ten.level y : ZMod 3) - qClass3 k := by
    intro y k
    let v10 : Fin 10 → ℤ := WebMotion.ofWeb (Ten.xpart y) (Ten.level y) (Ten.frame y - k 0)
    have hnrm : E10126AndE11E12GravityLine.nrmE 12 (toE12 y k) = MirrorLadder.nrmExt 2 y k := by
      unfold E10126AndE11E12GravityLine.nrmE E10126AndE11E12GravityLine.pairE MirrorLadder.nrmExt
      rw [MirrorLadder.qA_two]
      have hdot : toE12 y k ⬝ᵥ (E10126AndE11E12GravityLine.cartanE 12 *ᵥ toE12 y k) =
          (∑ i : Fin 10, v10 i * ((E10126AndE11E12GravityLine.cartanE 12 *ᵥ toE12 y k) ⟨i.val, by omega⟩)) +
          k 0 * (E10126AndE11E12GravityLine.cartanE 12 *ᵥ toE12 y k) 10 +
          k 1 * (E10126AndE11E12GravityLine.cartanE 12 *ᵥ toE12 y k) 11 := by
        simp only [dotProduct, sum_univ12_split, toE12_lt10, toE12_10, toE12_11]
        rfl
      have hrow10 : ∀ i : Fin 10,
          (E10126AndE11E12GravityLine.cartanE 12 *ᵥ toE12 y k) ⟨i.val, by omega⟩ =
            (Ten.C10 *ᵥ v10) i + (if i = 9 then -1 else 0) * k 0 := by
        intro i
        simp only [Matrix.mulVec, dotProduct, sum_univ12_split, cartanE12_block10,
          cartanE12_tail_col10, cartanE12_tail_col11, toE12_lt10, toE12_10, toE12_11,
          zero_mul, add_zero]
        rfl
      have hblock : (∑ i : Fin 10, v10 i * ((E10126AndE11E12GravityLine.cartanE 12 *ᵥ toE12 y k) ⟨i.val, by omega⟩)) =
          Ten.nrm v10 - Ten.level y * k 0 := by
        simp_rw [hrow10, mul_add, Finset.sum_add_distrib]
        have h9 : (∑ i : Fin 10, v10 i * ((if i = 9 then (-1 : ℤ) else 0) * k 0)) = -Ten.level y * k 0 := by
          rw [Finset.sum_eq_single 9]
          · have hv9 : v10 9 = Ten.level y := rfl
            simp [hv9]
          · intro b _ hb; simp [hb]
          · intro hm; exact absurd (Finset.mem_univ (9 : Fin 10)) hm
        rw [h9]
        change Ten.nrm v10 + (-Ten.level y * k 0) = Ten.nrm v10 - Ten.level y * k 0
        ring
      rw [hdot, hblock, mulVec_cartanE12_toE12_10, mulVec_cartanE12_toE12_11]
      have hv10_nrm : Ten.nrm v10 = Ten.q8 (Ten.xpart y) - 2 * Ten.level y * (Ten.frame y - k 0) := by
        rw [Ten.form_eq]
        simp [v10, WebMotion.xpart_ofWeb, WebMotion.level_ofWeb, WebMotion.frame_ofWeb]
      have hy_nrm : Ten.nrm y = Ten.q8 (Ten.xpart y) - 2 * Ten.level y * Ten.frame y := Ten.form_eq y
      rw [hv10_nrm, hy_nrm]
      simp [MirrorLadder.pair11, MirrorLadder.kSecond]
      ring
    have hs12 : E10126AndE11E12GravityLine.sE 12 11 (toE12 y k) = toE12 y ![k 0, k 0 - k 1] := by
      unfold E10126AndE11E12GravityLine.sE
      rw [E10126AndE11E12GravityLine.pairE_eVec_right, mulVec_cartanE12_toE12_11]
      unfold E10126AndE11E12GravityLine.eVec
      ext i
      rcases lt_trichotomy i.val 10 with hi10 | hi_eq10 | hi_gt10
      · have hne : i ≠ 11 := by simp [Fin.ext_iff]; omega
        simp [Pi.single_eq_of_ne hne, toE12, hi10]
      · have hne : i ≠ 11 := by simp [Fin.ext_iff]; omega
        simp [Pi.single_eq_of_ne hne, toE12, hi_eq10]
      · have hi11 : i = 11 := Fin.ext (by omega)
        subst hi11
        simp [Pi.single_eq_same, toE12]
        ring
    have hs11 : E10126AndE11E12GravityLine.sE 12 10 (toE12 y k) =
        toE12 (MirrorLadder.s11Y y k) (MirrorLadder.s11K y k) := by
      unfold E10126AndE11E12GravityLine.sE
      rw [E10126AndE11E12GravityLine.pairE_eVec_right, mulVec_cartanE12_toE12_10]
      unfold E10126AndE11E12GravityLine.eVec
      have hv_eq : WebMotion.ofWeb (Ten.xpart (MirrorLadder.s11Y y k)) (Ten.level (MirrorLadder.s11Y y k))
          (Ten.frame (MirrorLadder.s11Y y k) - MirrorLadder.s11K y k 0) = v10 := by
        simp [v10, MirrorLadder.s11Y, MirrorLadder.s11K, WebMotion.xpart_ofWeb,
          WebMotion.level_ofWeb, WebMotion.frame_ofWeb]
      ext i
      rcases lt_trichotomy i.val 10 with hi10 | hi_eq10 | hi_gt10
      · have hne : i ≠ 10 := by simp [Fin.ext_iff]; omega
        simp [Pi.single_eq_of_ne hne, toE12, hi10, hv_eq, v10]
      · have hi10 : i = 10 := Fin.ext hi_eq10
        subst hi10
        simp [Pi.single_eq_same, toE12, MirrorLadder.s11K]
      · have hi11 : i = 11 := Fin.ext (by omega)
        subst hi11
        simp [toE12, MirrorLadder.s11K]
    have hq12 : qClass3 ![k 0, k 0 - k 1] = -qClass3 k := by
      unfold qClass3
      change ((k 0 + (k 0 - k 1) : ℤ) : ZMod 3) = -((k 0 + k 1 : ℤ) : ZMod 3)
      have h3 : (3 : ZMod 3) = 0 := by decide
      push_cast
      linear_combination (k 0 : ZMod 3) * h3
    have hq11 : qClass3 (MirrorLadder.s11K y k) = (Ten.level y : ZMod 3) - qClass3 k := by
      unfold qClass3
      have hk0 : MirrorLadder.s11K y k 0 = Ten.level y - k 0 + k 1 := by
        simp [MirrorLadder.s11K, MirrorLadder.pair11, MirrorLadder.kSecond]; ring
      have hk1 : MirrorLadder.s11K y k 1 = k 1 := by simp [MirrorLadder.s11K]
      rw [hk0, hk1]
      have h3 : (3 : ZMod 3) = 0 := by decide
      push_cast
      linear_combination (k 1 : ZMod 3) * h3
    exact ⟨hnrm, hs12, hs11, hq12, hq11⟩
  refine ⟨hdet12, ?_, ⟨by decide, by decide, by decide⟩, hpair, ?_, ?_⟩
  · intro k hq4
    rw [MirrorLadder.qA_two] at hq4
    have hmod : ((2 * k 0 ^ 2 - 2 * k 0 * k 1 + 2 * k 1 ^ 2 : ℤ) : ZMod 3) = ((4 : ℤ) : ZMod 3) :=
      congrArg (Int.cast : ℤ → ZMod 3) hq4
    have hfac : ((2 * k 0 ^ 2 - 2 * k 0 * k 1 + 2 * k 1 ^ 2 : ℤ) : ZMod 3) =
        2 * ((k 0 + k 1 : ℤ) : ZMod 3) ^ 2 := by
      have hsub : (3 : ZMod 3) = 0 := by decide
      push_cast
      linear_combination -(2 * (k 0 : ZMod 3) * (k 1 : ZMod 3)) * hsub
    rw [hfac] at hmod
    set z : ZMod 3 := ((k 0 + k 1 : ℤ) : ZMod 3)
    have hz3 : ∀ x : ZMod 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
    rcases hz3 z with hz | hz | hz <;> rw [hz] at hmod <;> exact absurd hmod (by decide)
  · have hs12' := fun k => (hpair 0 k).2.1
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      · rw [hs12']
        exact congrArg (toE12 0) (by decide)
  · refine ⟨c12_dual_weights_chk.1, c12_dual_weights_chk.2.1, ?_, ?_, ?_⟩
    · rw [c12_dual_weights_chk.2.2.1]; norm_num
    · rw [c12_dual_weights_chk.2.2.2.1]; norm_num
    · rw [c12_dual_weights_chk.2.2.2.2]; norm_num

/-! ### §A10. `CRY-277`: `T11`, `D10`, `s_11` Level-`L` Bijection, Coset Preservation, and `CRY-262` -/

/-- `E_11` bipartite odd/even reflection half-steps and Coxeter matrix `M_T11 = M_G11 * M_F11`. -/
def M_F11 : Matrix (Fin 11) (Fin 11) ℤ :=
  !![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     1, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, -1, 1, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1, -1, 1, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, -1, 1, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1]

def M_G11 : Matrix (Fin 11) (Fin 11) ℤ :=
  !![-1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
      0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0; 0, 1, 1, -1, 1, 0, 0, 0, 0, 0, 0;
      0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 1, -1, 1, 0, 0, 0, 0;
      0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 1, -1, 1, 0, 0;
      0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 1;
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]

def M_T11 : Matrix (Fin 11) (Fin 11) ℤ :=
  !![0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0; 0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     1, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0; 1, -1, -1, 2, -1, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 1, -1, 1, 0, 0, 0, 0, 0; 0, 0, 0, 1, -1, 1, -1, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 1, -1, 1, 0, 0, 0; 0, 0, 0, 0, 0, 1, -1, 1, -1, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 1, -1, 1, 0; 0, 0, 0, 0, 0, 0, 0, 1, -1, 1, -1;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1]

def M_T11_inv : Matrix (Fin 11) (Fin 11) ℤ :=
  !![-1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 1, -1, 1, 0, 0, 0, 0, 0, 0;
     -1, 1, 1, -1, 1, 0, 0, 0, 0, 0, 0; 0, 1, 1, -1, 1, 0, 0, 0, 0, 0, 0;
     0, 1, 1, -1, 1, -1, 1, 0, 0, 0, 0; 0, 0, 0, 0, 1, -1, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 1, -1, 1, -1, 1, 0, 0; 0, 0, 0, 0, 0, 0, 1, -1, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 1, -1, 1, -1, 1; 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 1;
     0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0]

/-- Spectral stretch polynomial `P11 t = t^10 - t^7 - t^5 - t^3 + 1` of `E_11`. -/
def P11_char (t : ℝ) : ℝ := t ^ 10 - t ^ 7 - t ^ 5 - t ^ 3 + 1

/-- Unique `-1`-eigenvector `w11` of `M_T11` (`nrmE 11 w11 = 10`). -/
def w11_E11 : Fin 11 → ℤ := ![0, 1, 0, 0, -1, 0, 1, 0, -1, 0, 1]

/-- Coset generator `v11` preserved mod `2` by `M_T11`. -/
def v11_coset : Fin 11 → ℤ := ![-2, -3, -4, -6, -5, -4, -3, -2, -1, 0, 1]

/-- `C10` simple reflection matrix at node `i : Fin 10`. -/
def reflMat10 (i : Fin 10) : Matrix (Fin 10) (Fin 10) ℤ :=
  Matrix.of fun a b => (if a = b then 1 else 0) - if a = i then Ten.C10 i b else 0

/-- Exact `E_10` day-30 settling matrix `D10 = s_10 * M_day30`. -/
def D10 : Matrix (Fin 10) (Fin 10) ℤ := reflMat10 9 * WebMotion.M_day30

private def M_T11_2lit : Matrix (Fin 11) (Fin 11) ℤ :=
  !![0, -1, 0, 1, -1, 1, 0, 0, 0, 0, 0; 1, 0, -1, 1, -1, 1, 0, 0, 0, 0, 0; 0, -1, -1, 2, -1, 1, 0, 0, 0, 0, 0; 1, -1, -2, 3, -2, 2, -1, 1, 0, 0, 0; 1, -1, -1, 2, -1, 1, -1, 1, 0, 0, 0; 1, -1, -1, 2, -1, 1, -1, 1, -1, 1, 0; 0, 0, 0, 1, -1, 1, -1, 1, -1, 1, 0; 0, 0, 0, 1, -1, 1, -1, 1, -1, 1, -1; 0, 0, 0, 0, 0, 1, -1, 1, -1, 1, -1; 0, 0, 0, 0, 0, 1, -1, 1, -1, 0, 0; 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0]
private def M_T11_3lit : Matrix (Fin 11) (Fin 11) ℤ :=
  !![1, 0, -1, 1, -1, 1, -1, 1, 0, 0, 0; 0, -1, -1, 2, -1, 1, -1, 1, 0, 0, 0; 1, -1, -1, 2, -2, 2, -1, 1, 0, 0, 0; 1, -2, -2, 4, -3, 3, -2, 2, -1, 1, 0; 1, -1, -2, 3, -2, 2, -1, 1, -1, 1, 0; 1, -1, -2, 3, -2, 2, -1, 1, -1, 1, -1; 1, -1, -1, 2, -1, 1, -1, 1, -1, 1, -1; 1, -1, -1, 2, -1, 1, -1, 1, -1, 0, 0; 0, 0, 0, 1, -1, 1, -1, 1, -1, 0, 0; 0, 0, 0, 1, -1, 1, -1, 0, 0, 0, 0; 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0]
private def M_T11_4lit : Matrix (Fin 11) (Fin 11) ℤ :=
  !![0, -1, -1, 2, -1, 1, -1, 1, -1, 1, 0; 1, -1, -1, 2, -2, 2, -1, 1, -1, 1, 0; 1, -1, -2, 3, -2, 2, -2, 2, -1, 1, 0; 2, -2, -3, 5, -4, 4, -3, 3, -2, 2, -1; 1, -2, -2, 4, -3, 3, -2, 2, -1, 1, -1; 1, -2, -2, 4, -3, 3, -2, 2, -1, 0, 0; 1, -1, -2, 3, -2, 2, -1, 1, -1, 0, 0; 1, -1, -2, 3, -2, 2, -1, 0, 0, 0, 0; 1, -1, -1, 2, -1, 1, -1, 0, 0, 0, 0; 1, -1, -1, 2, -1, 0, 0, 0, 0, 0, 0; 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0]
private def M_T11_5lit : Matrix (Fin 11) (Fin 11) ℤ :=
  !![1, -1, -1, 2, -2, 2, -1, 1, -1, 1, -1; 1, -1, -2, 3, -2, 2, -2, 2, -1, 1, -1; 1, -2, -2, 4, -3, 3, -2, 2, -2, 2, -1; 2, -3, -4, 7, -5, 5, -4, 4, -3, 2, -1; 2, -2, -3, 5, -4, 4, -3, 3, -2, 1, 0; 2, -2, -3, 5, -4, 4, -3, 2, -1, 1, 0; 1, -2, -2, 4, -3, 3, -2, 1, 0, 0, 0; 1, -2, -2, 4, -3, 2, -1, 1, 0, 0, 0; 1, -1, -2, 3, -2, 1, 0, 0, 0, 0, 0; 1, -1, -2, 2, -1, 1, 0, 0, 0, 0, 0; 1, -1, -1, 1, 0, 0, 0, 0, 0, 0, 0]
private def M_T11_6lit : Matrix (Fin 11) (Fin 11) ℤ :=
  !![1, -1, -2, 3, -2, 2, -2, 2, -1, 0, 0; 1, -2, -2, 4, -3, 3, -2, 2, -2, 1, 0; 2, -2, -3, 5, -4, 4, -3, 3, -2, 1, -1; 3, -4, -5, 9, -7, 7, -5, 4, -3, 2, -1; 2, -3, -4, 7, -5, 5, -4, 3, -2, 2, -1; 2, -3, -4, 7, -5, 4, -3, 3, -2, 2, -1; 2, -2, -3, 5, -4, 3, -2, 2, -1, 1, 0; 2, -2, -3, 4, -3, 3, -2, 2, -1, 1, 0; 1, -2, -2, 3, -2, 2, -1, 1, 0, 0, 0; 0, -1, -1, 2, -2, 2, -1, 1, 0, 0, 0; 0, 0, -1, 1, -1, 1, 0, 0, 0, 0, 0]
private def M_T11_7lit : Matrix (Fin 11) (Fin 11) ℤ :=
  !![1, -2, -2, 4, -3, 3, -2, 1, -1, 1, 0; 2, -2, -3, 5, -4, 4, -3, 2, -1, 1, -1; 2, -3, -4, 7, -5, 5, -4, 3, -2, 1, 0; 4, -5, -7, 12, -9, 8, -6, 5, -3, 2, -1; 3, -4, -5, 9, -7, 6, -4, 4, -3, 2, -1; 3, -4, -5, 8, -6, 6, -4, 4, -3, 2, -1; 2, -3, -4, 6, -4, 4, -3, 3, -2, 2, -1; 1, -2, -3, 5, -4, 4, -3, 3, -2, 2, -1; 1, -1, -2, 3, -3, 3, -2, 2, -1, 1, 0; 1, -1, -1, 2, -2, 2, -2, 2, -1, 1, 0; 0, -1, 0, 1, -1, 1, -1, 1, 0, 0, 0]
private def M_T11_8lit : Matrix (Fin 11) (Fin 11) ℤ :=
  !![2, -2, -3, 5, -4, 3, -2, 2, -1, 1, -1; 2, -3, -4, 7, -5, 4, -3, 3, -2, 1, 0; 3, -4, -5, 9, -7, 6, -4, 3, -2, 2, -1; 5, -7, -9, 15, -11, 10, -7, 6, -4, 3, -1; 4, -5, -7, 11, -8, 8, -6, 5, -3, 2, -1; 3, -4, -6, 10, -8, 8, -6, 5, -3, 2, -1; 2, -3, -4, 7, -6, 6, -4, 4, -3, 2, -1; 2, -3, -3, 6, -5, 5, -4, 4, -3, 2, -1; 1, -2, -2, 4, -3, 3, -3, 3, -2, 2, -1; 1, -1, -2, 3, -2, 2, -2, 2, -2, 2, -1; 1, 0, -1, 1, -1, 1, -1, 1, -1, 1, 0]
private def M_T11_9lit : Matrix (Fin 11) (Fin 11) ℤ :=
  !![2, -3, -4, 6, -4, 4, -3, 3, -2, 1, 0; 3, -4, -5, 8, -6, 6, -4, 3, -2, 2, -1; 4, -5, -7, 11, -8, 7, -5, 5, -3, 2, -1; 6, -8, -11, 18, -14, 13, -9, 8, -5, 4, -2; 4, -6, -8, 14, -11, 10, -7, 6, -4, 3, -1; 4, -6, -7, 13, -10, 9, -7, 6, -4, 3, -1; 3, -4, -5, 9, -7, 7, -6, 5, -3, 2, -1; 3, -3, -5, 8, -6, 6, -5, 4, -3, 2, -1; 2, -2, -3, 5, -4, 4, -3, 3, -3, 2, -1; 1, -2, -2, 4, -3, 3, -2, 2, -2, 1, -1; 0, -1, -1, 2, -1, 1, -1, 1, -1, 1, -1]
private def M_T11_10lit : Matrix (Fin 11) (Fin 11) ℤ :=
  !![2, -3, -4, 7, -6, 6, -4, 3, -2, 2, -1; 3, -4, -6, 10, -8, 7, -5, 5, -3, 2, -1; 4, -6, -8, 13, -10, 10, -7, 6, -4, 3, -1; 7, -10, -13, 22, -17, 16, -12, 11, -7, 5, -2; 6, -8, -10, 17, -13, 12, -9, 8, -5, 4, -2; 6, -7, -10, 16, -12, 11, -8, 7, -5, 4, -2; 4, -5, -7, 12, -9, 8, -6, 5, -4, 3, -1; 3, -5, -6, 11, -8, 7, -5, 4, -3, 2, -1; 2, -3, -4, 7, -5, 5, -4, 3, -2, 1, -1; 2, -2, -3, 5, -4, 4, -3, 2, -1, 0, 0; 1, -1, -1, 2, -2, 2, -1, 1, -1, 0, 0]
private def M_T11_11lit : Matrix (Fin 11) (Fin 11) ℤ :=
  !![3, -4, -5, 9, -7, 6, -5, 5, -3, 2, -1; 4, -6, -7, 12, -9, 9, -7, 6, -4, 3, -1; 5, -7, -9, 16, -13, 12, -9, 8, -5, 4, -2; 9, -12, -16, 27, -21, 20, -15, 13, -9, 7, -3; 7, -9, -13, 21, -16, 15, -11, 10, -7, 5, -2; 6, -9, -12, 20, -15, 14, -10, 9, -6, 4, -2; 5, -7, -9, 15, -11, 10, -7, 6, -4, 3, -2; 5, -6, -8, 13, -10, 9, -6, 5, -3, 2, -1; 3, -4, -5, 9, -7, 6, -4, 3, -2, 1, 0; 2, -3, -4, 7, -5, 4, -3, 2, -1, 1, 0; 1, -1, -2, 3, -2, 2, -2, 1, 0, 0, 0]
private def M_T11_inv_2lit : Matrix (Fin 11) (Fin 11) ℤ :=
  !![0, 1, 0, -1, 1, 0, 0, 0, 0, 0, 0; -1, 1, 1, -1, 1, -1, 1, 0, 0, 0, 0; 0, 1, 1, -2, 2, -1, 1, 0, 0, 0, 0; -1, 1, 2, -2, 2, -1, 1, 0, 0, 0, 0; -1, 1, 2, -2, 2, -1, 1, -1, 1, 0, 0; 0, 1, 1, -1, 1, -1, 1, -1, 1, 0, 0; 0, 1, 1, -1, 1, -1, 1, -1, 1, -1, 1; 0, 0, 0, 0, 1, -1, 1, -1, 1, -1, 1; 0, 0, 0, 0, 1, -1, 1, -1, 1, -1, 0; 0, 0, 0, 0, 0, 0, 1, -1, 1, -1, 0; 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0]
private def M_T11_inv_5lit : Matrix (Fin 11) (Fin 11) ℤ :=
  !![0, 1, 1, -2, 2, -1, 1, -1, 1, -1, 1; -1, 2, 2, -3, 3, -2, 2, -2, 2, -1, 0; -1, 2, 3, -4, 4, -3, 3, -2, 2, -2, 1; -2, 3, 4, -5, 5, -4, 4, -3, 3, -2, 1; -2, 3, 4, -5, 5, -4, 4, -3, 2, -1, 1; -1, 2, 3, -4, 4, -3, 3, -2, 1, 0, 0; -1, 2, 3, -4, 4, -3, 2, -1, 1, 0, 0; -1, 2, 2, -3, 3, -2, 1, 0, 0, 0, 0; -1, 2, 2, -3, 2, -1, 1, 0, 0, 0, 0; -1, 1, 2, -2, 1, 0, 0, 0, 0, 0, 0; -1, 0, 1, -1, 1, 0, 0, 0, 0, 0, 0]
private def M_T11_inv_10lit : Matrix (Fin 11) (Fin 11) ℤ :=
  !![-2, 3, 4, -6, 6, -4, 4, -3, 2, -1, 1; -3, 6, 7, -10, 9, -7, 7, -5, 4, -2, 1; -4, 7, 9, -13, 13, -10, 9, -6, 5, -3, 2; -6, 10, 13, -18, 17, -13, 12, -8, 7, -4, 2; -6, 9, 13, -17, 16, -12, 11, -8, 7, -4, 2; -4, 7, 10, -13, 12, -9, 8, -6, 5, -3, 2; -4, 7, 9, -12, 11, -8, 7, -5, 4, -3, 2; -3, 5, 6, -8, 8, -6, 5, -4, 3, -2, 1; -2, 4, 5, -7, 7, -5, 4, -3, 2, -1, 0; -1, 2, 3, -4, 4, -3, 3, -2, 1, -1, 0; -1, 1, 2, -2, 2, -2, 2, -1, 0, 0, 0]

private def P11_cyc : Matrix (Fin 11) (Fin 11) ℤ :=
  !![0, 0, -1, -1, -1, -2, -2, -3, -4, -4, -6; 0, 0, -1, -1, -2, -2, -3, -4, -5, -6, -8; 0, 0, -1, -2, -2, -3, -4, -5, -7, -8, -10; 0, -1, -2, -3, -4, -5, -7, -9, -11, -14, -17; 1, -1, -1, -2, -3, -4, -5, -7, -8, -11, -13; 0, -1, -1, -2, -3, -4, -5, -6, -8, -10, -12; 0, 0, -1, -1, -2, -3, -4, -4, -6, -7, -9; 0, 0, -1, -1, -2, -3, -3, -4, -5, -6, -8; 0, 0, 0, -1, -1, -2, -2, -3, -3, -4, -5; 0, 0, 0, -1, -1, -1, -2, -2, -2, -3, -4; 0, 0, 0, 0, -1, 0, -1, -1, -1, -1, -2]

private def Q11_cyc : Matrix (Fin 11) (Fin 11) ℤ :=
  !![0, -2, 1, 0, 1, -1, 0, 1, -1, 0, 1; -1, 0, 1, 0, 0, -1, 0, 1, 0, 0, 0; 0, 1, 0, -1, 0, 1, 0, -1, 1, 0, 0; 0, 1, -1, 0, 0, 0, 1, -1, 1, -1, 0; 1, 1, -1, 0, 0, 0, 1, -2, 1, 0, -1; 0, 1, 0, 0, 0, 0, 0, -1, 0, 0, 0; 0, 2, 0, -1, 0, 1, -1, 0, 0, 0, -1; 0, 1, 0, -1, 0, 1, 0, 0, -1, 1, -1; 0, 1, -1, 0, 0, 0, 0, 0, 0, 1, -1; 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1; -1, -2, 1, 1, 0, -1, 0, 1, 0, -1, 1]

private def Tp1_sub_inv : Matrix (Fin 10) (Fin 10) ℤ :=
  !![0, -1, 1, 0, 0, 0, 0, 0, 0, 0; 1, 2, 0, -1, -1, 1, 1, -1, -1, 1; -1, 0, 1, 0, 0, 0, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0, 0, 0, 0, 0; 0, -1, 0, 0, 2, -1, -1, 1, 1, -1; 0, -1, 0, 0, 1, 0, 0, 0, 0, 0; 0, 1, 0, 0, -1, 0, 2, -1, -1, 1; 0, 1, 0, 0, -1, 0, 1, 0, 0, 0; 0, -1, 0, 0, 1, 0, -1, 0, 2, -1; 0, -1, 0, 0, 1, 0, -1, 0, 1, 0]

/-- Explicit `10 x 10` eigenbasis matrix of `D10` (`7` `+1`-eigenvectors, `-1`-eigenvector, and hyperbolic `2 x 2` block). -/
def B10 : Matrix (Fin 10) (Fin 10) ℤ :=
  !![3, 2, -3, 5, -2, 3, -1, -1, 2, 587; 2, 0, 0, 0, 0, 0, 0, 0, 0, 855; 0, 1, 0, 0, 0, 0, 0, 0, 0, 1140; 0, 0, 1, 0, 0, 0, 0, -3, 6, 1761; 0, 0, 0, 2, 0, 0, 0, 0, 0, 1425; 0, 0, 0, 0, 1, 0, 0, -2, 4, 1174; 0, 0, 0, 0, 0, 2, 0, 0, 0, 855; 0, 0, 0, 0, 0, 0, 1, -1, 2, 587; 0, 0, 0, 0, 0, 0, 0, 0, 0, 285; 0, 0, 0, 0, 0, 0, 0, 2, 15, 270]

private def B10_adj : Matrix (Fin 10) (Fin 10) ℤ :=
  !![0, 285, 0, 0, 0, 0, 0, 0, -855, 0; 0, 0, 570, 0, 0, 0, 0, 0, -2280, 0; -114, 171, 228, 228, 285, -228, 171, -114, -3363, 0; 0, 0, 0, 0, 285, 0, 0, 0, -1425, 0; -76, 114, 152, -228, 190, 418, 114, -76, -2242, 0; 0, 0, 0, 0, 0, 0, 285, 0, -855, 0; -38, 57, 76, -114, 95, -76, 57, 532, -1121, 0; -30, 45, 60, -90, 75, -60, 45, -30, -15, 60; 4, -6, -8, 12, -10, 8, -6, 4, -34, 30; 0, 0, 0, 0, 0, 0, 0, 0, 2, 0]

private noncomputable def p11Z : Polynomial ℤ :=
  X ^ 11 + X ^ 10 - X ^ 8 - X ^ 7 - X ^ 6 - X ^ 5 - X ^ 4 - X ^ 3 + X + 1

private lemma T11_mat_checks :
    Physics.SpaceTime.Core.matEqBool (M_F11 * M_F11) 1 = true ∧
    Physics.SpaceTime.Core.matEqBool (M_G11 * M_G11) 1 = true ∧
    Physics.SpaceTime.Core.matEqBool (M_G11 * M_F11) M_T11 = true ∧
    Physics.SpaceTime.Core.matEqBool (M_T11 * M_T11_inv) 1 = true ∧
    Physics.SpaceTime.Core.matEqBool (M_T11ᵀ * E10126AndE11E12GravityLine.cartanE 11 * M_T11)
      (E10126AndE11E12GravityLine.cartanE 11) = true ∧
    Physics.SpaceTime.Core.matEqBool (Q11_cyc * P11_cyc) 1 = true ∧
    Physics.SpaceTime.Core.matEqBool (M_T11_11lit + M_T11_10lit - M_T11_8lit - M_T11_7lit - M_T11_6lit -
      M_T11_5lit - M_T11_4lit - M_T11_3lit + M_T11 + 1) 0 = true ∧
    Physics.SpaceTime.Core.matEqBool (((M_T11 + 1).submatrix Fin.castSucc Fin.castSucc) * Tp1_sub_inv) 1 = true := by
  decide +kernel

private lemma T11_pows_chain_chk :
    Physics.SpaceTime.Core.matEqBool (M_T11 * M_T11) M_T11_2lit = true ∧
    Physics.SpaceTime.Core.matEqBool (M_T11_2lit * M_T11) M_T11_3lit = true ∧
    Physics.SpaceTime.Core.matEqBool (M_T11_3lit * M_T11) M_T11_4lit = true ∧
    Physics.SpaceTime.Core.matEqBool (M_T11_4lit * M_T11) M_T11_5lit = true ∧
    Physics.SpaceTime.Core.matEqBool (M_T11_5lit * M_T11) M_T11_6lit = true ∧
    Physics.SpaceTime.Core.matEqBool (M_T11_6lit * M_T11) M_T11_7lit = true ∧
    Physics.SpaceTime.Core.matEqBool (M_T11_7lit * M_T11) M_T11_8lit = true ∧
    Physics.SpaceTime.Core.matEqBool (M_T11_8lit * M_T11) M_T11_9lit = true ∧
    Physics.SpaceTime.Core.matEqBool (M_T11_9lit * M_T11) M_T11_10lit = true ∧
    Physics.SpaceTime.Core.matEqBool (M_T11_10lit * M_T11) M_T11_11lit = true ∧
    Physics.SpaceTime.Core.matEqBool (M_T11_inv * M_T11_inv) M_T11_inv_2lit = true ∧
    Physics.SpaceTime.Core.matEqBool (M_T11_inv_2lit * M_T11_inv_2lit * M_T11_inv) M_T11_inv_5lit = true ∧
    Physics.SpaceTime.Core.matEqBool (M_T11_inv_5lit * M_T11_inv_5lit) M_T11_inv_10lit = true := by
  decide +kernel

private lemma T11_vec_checks :
    M_T11 *ᵥ w11_E11 = -w11_E11 ∧
    E10126AndE11E12GravityLine.nrmE 11 w11_E11 = 10 ∧
    (∀ i : Fin 11, ((M_T11 - 1) *ᵥ v11_coset) i % 2 = 0) := by
  decide +kernel

private lemma T11_cyc_step_chk :
    (fun i => P11_cyc i 0) = (Pi.single 4 (1 : ℤ) : Fin 11 → ℤ) ∧
    M_T11 *ᵥ (fun i => P11_cyc i 0) = (fun i => P11_cyc i 1) ∧
    M_T11 *ᵥ (fun i => P11_cyc i 1) = (fun i => P11_cyc i 2) ∧
    M_T11 *ᵥ (fun i => P11_cyc i 2) = (fun i => P11_cyc i 3) ∧
    M_T11 *ᵥ (fun i => P11_cyc i 3) = (fun i => P11_cyc i 4) ∧
    M_T11 *ᵥ (fun i => P11_cyc i 4) = (fun i => P11_cyc i 5) ∧
    M_T11 *ᵥ (fun i => P11_cyc i 5) = (fun i => P11_cyc i 6) ∧
    M_T11 *ᵥ (fun i => P11_cyc i 6) = (fun i => P11_cyc i 7) ∧
    M_T11 *ᵥ (fun i => P11_cyc i 7) = (fun i => P11_cyc i 8) ∧
    M_T11 *ᵥ (fun i => P11_cyc i 8) = (fun i => P11_cyc i 9) ∧
    M_T11 *ᵥ (fun i => P11_cyc i 9) = (fun i => P11_cyc i 10) := by
  decide +kernel

private lemma T11_cyc_cols (j : Fin 11) :
    (M_T11 ^ j.val) *ᵥ (Pi.single 4 (1 : ℤ) : Fin 11 → ℤ) = fun i => P11_cyc i j := by
  rcases T11_cyc_step_chk with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  let v : Fin 11 → ℤ := (Pi.single 4 (1 : ℤ) : Fin 11 → ℤ)
  have c0 : (M_T11 ^ 0) *ᵥ v = fun i => P11_cyc i 0 := by rw [pow_zero, Matrix.one_mulVec, h0]
  have c1 : (M_T11 ^ 1) *ᵥ v = fun i => P11_cyc i 1 := by
    rw [pow_one]; dsimp only [v]; rw [← h0, h1]
  have c2 : (M_T11 ^ 2) *ᵥ v = fun i => P11_cyc i 2 := by rw [pow_succ', ← Matrix.mulVec_mulVec, c1, h2]
  have c3 : (M_T11 ^ 3) *ᵥ v = fun i => P11_cyc i 3 := by rw [pow_succ', ← Matrix.mulVec_mulVec, c2, h3]
  have c4 : (M_T11 ^ 4) *ᵥ v = fun i => P11_cyc i 4 := by rw [pow_succ', ← Matrix.mulVec_mulVec, c3, h4]
  have c5 : (M_T11 ^ 5) *ᵥ v = fun i => P11_cyc i 5 := by rw [pow_succ', ← Matrix.mulVec_mulVec, c4, h5]
  have c6 : (M_T11 ^ 6) *ᵥ v = fun i => P11_cyc i 6 := by rw [pow_succ', ← Matrix.mulVec_mulVec, c5, h6]
  have c7 : (M_T11 ^ 7) *ᵥ v = fun i => P11_cyc i 7 := by rw [pow_succ', ← Matrix.mulVec_mulVec, c6, h7]
  have c8 : (M_T11 ^ 8) *ᵥ v = fun i => P11_cyc i 8 := by rw [pow_succ', ← Matrix.mulVec_mulVec, c7, h8]
  have c9 : (M_T11 ^ 9) *ᵥ v = fun i => P11_cyc i 9 := by rw [pow_succ', ← Matrix.mulVec_mulVec, c8, h9]
  have c10 : (M_T11 ^ 10) *ᵥ v = fun i => P11_cyc i 10 := by rw [pow_succ', ← Matrix.mulVec_mulVec, c9, h10]
  fin_cases j
  · exact c0
  · exact c1
  · exact c2
  · exact c3
  · exact c4
  · exact c5
  · exact c6
  · exact c7
  · exact c8
  · exact c9
  · exact c10

private lemma T11_charpoly_eq : M_T11.charpoly = p11Z := by
  let q11 : Polynomial ℤ :=
    X ^ 10 - X ^ 8 - X ^ 7 - X ^ 6 - X ^ 5 - X ^ 4 - X ^ 3 + X + 1
  have hp_eq : p11Z = X ^ 11 + q11 := by simp [p11Z, q11]; ring
  have hq_deg : q11.degree < ((11 : ℕ) : WithBot ℕ) := by
    have d0 : (1 : Polynomial ℤ).degree ≤ ((10 : ℕ) : WithBot ℕ) :=
      le_trans Polynomial.degree_one_le (WithBot.coe_le_coe.mpr (by omega))
    have d1 : (X : Polynomial ℤ).degree ≤ ((10 : ℕ) : WithBot ℕ) := by compute_degree!
    have d3 : (X ^ 3 : Polynomial ℤ).degree ≤ ((10 : ℕ) : WithBot ℕ) := by compute_degree!
    have d4 : (X ^ 4 : Polynomial ℤ).degree ≤ ((10 : ℕ) : WithBot ℕ) := by compute_degree!
    have d5 : (X ^ 5 : Polynomial ℤ).degree ≤ ((10 : ℕ) : WithBot ℕ) := by compute_degree!
    have d6 : (X ^ 6 : Polynomial ℤ).degree ≤ ((10 : ℕ) : WithBot ℕ) := by compute_degree!
    have d7 : (X ^ 7 : Polynomial ℤ).degree ≤ ((10 : ℕ) : WithBot ℕ) := by compute_degree!
    have d8 : (X ^ 8 : Polynomial ℤ).degree ≤ ((10 : ℕ) : WithBot ℕ) := by compute_degree!
    have d10 : (X ^ 10 : Polynomial ℤ).degree ≤ ((10 : ℕ) : WithBot ℕ) := by compute_degree!
    have hle : q11.degree ≤ ((10 : ℕ) : WithBot ℕ) :=
      le_trans (Polynomial.degree_add_le _ _) (max_le
        (le_trans (Polynomial.degree_add_le _ _) (max_le
          (le_trans (Polynomial.degree_sub_le _ _) (max_le
            (le_trans (Polynomial.degree_sub_le _ _) (max_le
              (le_trans (Polynomial.degree_sub_le _ _) (max_le
                (le_trans (Polynomial.degree_sub_le _ _) (max_le
                  (le_trans (Polynomial.degree_sub_le _ _) (max_le
                    (le_trans (Polynomial.degree_sub_le _ _) (max_le d10 d8)) d7)) d6)) d5)) d4)) d3)) d1)) d0)
    have hlt1011 : ((10 : ℕ) : WithBot ℕ) < ((11 : ℕ) : WithBot ℕ) := WithBot.coe_lt_coe.mpr (by omega)
    exact lt_of_le_of_lt hle hlt1011
  have hp_monic : p11Z.Monic := by
    rw [hp_eq]
    exact Polynomial.monic_X_pow_add (by simpa [Polynomial.degree_X_pow] using hq_deg)
  have hp_deg : p11Z.natDegree = 11 := by
    rw [hp_eq]
    have hdl : q11.degree < (X ^ 11 : Polynomial ℤ).degree := by
      simpa [Polynomial.degree_X_pow] using hq_deg
    have := Polynomial.natDegree_add_eq_left_of_degree_lt hdl
    simpa [Polynomial.natDegree_X_pow] using this
  have hQP : Q11_cyc * P11_cyc = 1 := Physics.SpaceTime.Core.mat_eq_of_bool T11_mat_checks.2.2.2.2.2.1
  have hc := T11_pows_chain_chk
  have p2 : M_T11 ^ 2 = M_T11_2lit := by rw [sq]; exact Physics.SpaceTime.Core.mat_eq_of_bool hc.1
  have p3 : M_T11 ^ 3 = M_T11_3lit := by rw [pow_succ, p2]; exact Physics.SpaceTime.Core.mat_eq_of_bool hc.2.1
  have p4 : M_T11 ^ 4 = M_T11_4lit := by rw [pow_succ, p3]; exact Physics.SpaceTime.Core.mat_eq_of_bool hc.2.2.1
  have p5 : M_T11 ^ 5 = M_T11_5lit := by rw [pow_succ, p4]; exact Physics.SpaceTime.Core.mat_eq_of_bool hc.2.2.2.1
  have p6 : M_T11 ^ 6 = M_T11_6lit := by rw [pow_succ, p5]; exact Physics.SpaceTime.Core.mat_eq_of_bool hc.2.2.2.2.1
  have p7 : M_T11 ^ 7 = M_T11_7lit := by rw [pow_succ, p6]; exact Physics.SpaceTime.Core.mat_eq_of_bool hc.2.2.2.2.2.1
  have p8 : M_T11 ^ 8 = M_T11_8lit := by rw [pow_succ, p7]; exact Physics.SpaceTime.Core.mat_eq_of_bool hc.2.2.2.2.2.2.1
  have p9 : M_T11 ^ 9 = M_T11_9lit := by rw [pow_succ, p8]; exact Physics.SpaceTime.Core.mat_eq_of_bool hc.2.2.2.2.2.2.2.1
  have p10 : M_T11 ^ 10 = M_T11_10lit := by rw [pow_succ, p9]; exact Physics.SpaceTime.Core.mat_eq_of_bool hc.2.2.2.2.2.2.2.2.1
  have p11 : M_T11 ^ 11 = M_T11_11lit := by rw [pow_succ, p10]; exact Physics.SpaceTime.Core.mat_eq_of_bool hc.2.2.2.2.2.2.2.2.2.1
  have hZ : M_T11 ^ 11 + M_T11 ^ 10 - M_T11 ^ 8 - M_T11 ^ 7 - M_T11 ^ 6 -
      M_T11 ^ 5 - M_T11 ^ 4 - M_T11 ^ 3 + M_T11 + 1 = 0 := by
    rw [p11, p10, p8, p7, p6, p5, p4, p3]
    exact Physics.SpaceTime.Core.mat_eq_of_bool T11_mat_checks.2.2.2.2.2.2.1
  let f : ℤ →+* ℚ := Int.castRingHom ℚ
  have hCH : Polynomial.aeval (M_T11.map f) (p11Z.map f) = 0 := by
    have hmap_mul : ∀ A B : Matrix (Fin 11) (Fin 11) ℤ, (A * B).map f = A.map f * B.map f := fun A B => by
      ext i j; simp [Matrix.mul_apply, map_sum, map_mul]
    have hmap_one : (1 : Matrix (Fin 11) (Fin 11) ℤ).map f = 1 := by
      ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    have hpow : ∀ k : ℕ, (M_T11.map f) ^ k = (M_T11 ^ k).map f := fun k => by
      induction k with
      | zero => simp [hmap_one]
      | succ k ih => rw [pow_succ, pow_succ, ih, ← hmap_mul]
    have hZ' := congrArg (Matrix.map · f) hZ
    have hmap_add : ∀ A B : Matrix (Fin 11) (Fin 11) ℤ, (A + B).map f = A.map f + B.map f := fun A B => by
      ext i j; simp [map_add]
    have hmap_sub : ∀ A B : Matrix (Fin 11) (Fin 11) ℤ, (A - B).map f = A.map f - B.map f := fun A B => by
      ext i j; simp [map_sub]
    have hmap_zero : (0 : Matrix (Fin 11) (Fin 11) ℤ).map f = 0 := by ext i j; simp
    simp only [hmap_add, hmap_sub, hmap_one, hmap_zero] at hZ'
    simp only [p11Z, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_one, map_add, map_sub, map_pow, map_one, Polynomial.aeval_X]
    rw [hpow 11, hpow 10, hpow 8, hpow 7, hpow 6, hpow 5, hpow 4, hpow 3]
    exact hZ'
  exact charpoly_of_cyclic_unimodular (by omega) M_T11 P11_cyc Q11_cyc (Pi.single 4 (1 : ℤ)) p11Z
    hp_monic hp_deg hQP T11_cyc_cols hCH

private lemma Tp1_sub_inv_left_eq :
    Tp1_sub_inv * ((M_T11 + 1).submatrix Fin.castSucc Fin.castSucc) = 1 :=
  Physics.SpaceTime.Core.mat_eq_of_bool (by decide +kernel)

private lemma D10_eigvecs_chk :
    (∀ j : Fin 7, D10 *ᵥ (fun i => B10 i (j.castAdd 3)) = (fun i => B10 i (j.castAdd 3))) ∧
    D10 *ᵥ (fun i => B10 i 7) = -(fun i => B10 i 7) := by
  decide +kernel

private def D10_m1p1_lit : Matrix (Fin 10) (Fin 10) ℤ :=
  !![70, -105, -140, 210, -175, 140, -105, 70, -4, 525;
     102, -153, -204, 306, -255, 204, -153, 102, -6, 765;
     136, -204, -272, 408, -340, 272, -204, 136, -8, 1020;
     210, -315, -420, 630, -525, 420, -315, 210, -12, 1575;
     170, -255, -340, 510, -425, 340, -255, 170, -10, 1275;
     140, -210, -280, 420, -350, 280, -210, 140, -8, 1050;
     102, -153, -204, 306, -255, 204, -153, 102, -6, 765;
     70, -105, -140, 210, -175, 140, -105, 70, -4, 525;
     34, -51, -68, 102, -85, 68, -51, 34, -2, 255;
     32, -48, -64, 96, -80, 64, -48, 32, -1, 240]

private def D10_quad_lit : Matrix (Fin 10) (Fin 10) ℤ :=
  !![-13, -3, -4, 6, -5, 4, -3, 2, 30, -2;
     0, -15, 0, 0, 0, 0, 0, 0, 45, 0;
     0, 0, -15, 0, 0, 0, 0, 0, 60, 0;
     6, -9, -12, 3, -15, 12, -9, 6, 90, -6;
     0, 0, 0, 0, -15, 0, 0, 0, 75, 0;
     4, -6, -8, 12, -10, -7, -6, 4, 60, -4;
     0, 0, 0, 0, 0, 0, -15, 0, 45, 0;
     2, -3, -4, 6, -5, 4, -3, -13, 30, -2;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -2, 3, 4, -6, 5, -4, 3, -2, -1, 4]

private def D10_blk10_lit : Matrix (Fin 10) (Fin 10) ℤ :=
  !![1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, -1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, -1;
     0, 0, 0, 0, 0, 0, 0, 0, 1, 17]

private lemma D10_m1p1_eq : (D10 - 1) * (D10 + 1) = D10_m1p1_lit :=
  Physics.SpaceTime.Core.mat_eq_of_bool (by decide +kernel)

private lemma D10_quad_eq : D10 * D10 - 17 • D10 + 1 = D10_quad_lit :=
  Physics.SpaceTime.Core.mat_eq_of_bool (by decide +kernel)

private lemma D10_minpoly_zero : D10_m1p1_lit * D10_quad_lit = 0 :=
  Physics.SpaceTime.Core.mat_eq_of_bool (by decide +kernel)

private lemma D10_B10_adj_eq : B10 * B10_adj = (570 : ℤ) • 1 :=
  Physics.SpaceTime.Core.mat_eq_of_bool (by decide +kernel)

private lemma D10_blk10_eq :
    Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (Matrix.diagonal ![1, 1, 1, 1, 1, 1, 1, -1]) 0 0 !![0, -1; 1, 17]) =
    D10_blk10_lit :=
  Physics.SpaceTime.Core.mat_eq_of_bool (by decide +kernel)

private lemma D10_conj_lit_eq : D10 * B10 = B10 * D10_blk10_lit :=
  Physics.SpaceTime.Core.mat_eq_of_bool (by decide +kernel)

private lemma D10_minpoly_and_conj_chk :
    ((D10 - 1) * (D10 + 1) * (D10 * D10 - 17 • D10 + 1) = 0) ∧
    (B10 * B10_adj = (570 : ℤ) • (1 : Matrix (Fin 10) (Fin 10) ℤ)) ∧
    (D10 * B10 = B10 * Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (Matrix.diagonal ![1, 1, 1, 1, 1, 1, 1, -1]) 0 0 !![0, -1; 1, 17])) := by
  refine ⟨?_, D10_B10_adj_eq, ?_⟩
  · rw [D10_m1p1_eq, D10_quad_eq, D10_minpoly_zero]
  · rw [D10_conj_lit_eq, D10_blk10_eq]

private def row10DotT8 (A : Matrix (Fin 11) (Fin 11) ℤ) (r : Fin 8 → ℤ) : ℤ :=
  A 10 0 * r 0 + A 10 1 * r 1 + A 10 2 * r 2 + A 10 3 * r 3 +
  A 10 4 * r 4 + A 10 5 * r 5 + A 10 6 * r 6 + A 10 7 * r 7

private lemma mulVec11_row10_emb8 (A : Matrix (Fin 11) (Fin 11) ℤ) (r : Fin 8 → ℤ) :
    (A *ᵥ (fun i : Fin 11 => if h : i.val < 8 then r ⟨i.val, h⟩ else 0)) 10 =
      row10DotT8 A r := by
  simp only [Matrix.mulVec, dotProduct, row10DotT8]
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_eight]
  simp

private lemma T11_quadrants_fold_chk :
    (let a0 := M_T11_10lit 10 0; let a1 := M_T11_10lit 10 1; let a2 := M_T11_10lit 10 2; let a3 := M_T11_10lit 10 3
     let a4 := M_T11_10lit 10 4; let a5 := M_T11_10lit 10 5; let a6 := M_T11_10lit 10 6; let a7 := M_T11_10lit 10 7
     let b0 := M_T11_inv_10lit 10 0; let b1 := M_T11_inv_10lit 10 1; let b2 := M_T11_inv_10lit 10 2; let b3 := M_T11_inv_10lit 10 3
     let b4 := M_T11_inv_10lit 10 4; let b5 := M_T11_inv_10lit 10 5; let b6 := M_T11_inv_10lit 10 6; let b7 := M_T11_inv_10lit 10 7
     Physics.Particles.StandardModelBase.e8Roots.foldl (fun (acc : ℕ × ℕ × ℕ × ℕ) r =>
       let r0 := r 0; let r1 := r 1; let r2 := r 2; let r3 := r 3
       let r4 := r 4; let r5 := r 5; let r6 := r 6; let r7 := r 7
       let x := a0 * r0 + a1 * r1 + a2 * r2 + a3 * r3 + a4 * r4 + a5 * r5 + a6 * r6 + a7 * r7
       let y := b0 * r0 + b1 * r1 + b2 * r2 + b3 * r3 + b4 * r4 + b5 * r5 + b6 * r6 + b7 * r7
       (acc.1 + if 0 < x && 0 < y then 1 else 0,
        acc.2.1 + if 0 < x && y < 0 then 1 else 0,
        acc.2.2.1 + if x < 0 && 0 < y then 1 else 0,
        acc.2.2.2 + if x < 0 && y < 0 then 1 else 0)) (0, 0, 0, 0)) = (50, 28, 28, 50) := by
  decide +kernel

private lemma bool_if_countP {α : Type*} (p : α → Bool) (x : α) (xs : List α) (n : ℕ) :
    n + (if p x then 1 else 0) + xs.countP p = n + (x :: xs).countP p := by
  rw [List.countP_cons]
  cases p x
  · simp
  · simp; omega

private lemma T11_quadrants_chk :
    (Physics.Particles.StandardModelBase.e8Roots.countP fun r =>
      let r11 : Fin 11 → ℤ := fun i => if h : i.val < 8 then r ⟨i.val, h⟩ else 0
      decide (0 < (M_T11_10lit *ᵥ r11) 10 ∧ 0 < (M_T11_inv_10lit *ᵥ r11) 10)) = 50 ∧
    (Physics.Particles.StandardModelBase.e8Roots.countP fun r =>
      let r11 : Fin 11 → ℤ := fun i => if h : i.val < 8 then r ⟨i.val, h⟩ else 0
      decide (0 < (M_T11_10lit *ᵥ r11) 10 ∧ (M_T11_inv_10lit *ᵥ r11) 10 < 0)) = 28 ∧
    (Physics.Particles.StandardModelBase.e8Roots.countP fun r =>
      let r11 : Fin 11 → ℤ := fun i => if h : i.val < 8 then r ⟨i.val, h⟩ else 0
      decide ((M_T11_10lit *ᵥ r11) 10 < 0 ∧ 0 < (M_T11_inv_10lit *ᵥ r11) 10)) = 28 ∧
    (Physics.Particles.StandardModelBase.e8Roots.countP fun r =>
      let r11 : Fin 11 → ℤ := fun i => if h : i.val < 8 then r ⟨i.val, h⟩ else 0
      decide ((M_T11_10lit *ᵥ r11) 10 < 0 ∧ (M_T11_inv_10lit *ᵥ r11) 10 < 0)) = 50 := by
  have hfold : ∀ (L : List (Fin 8 → ℤ)) (n1 n2 n3 n4 : ℕ),
      L.foldl (fun (acc : ℕ × ℕ × ℕ × ℕ) r =>
        let r0 := r 0; let r1 := r 1; let r2 := r 2; let r3 := r 3
        let r4 := r 4; let r5 := r 5; let r6 := r 6; let r7 := r 7
        let x := M_T11_10lit 10 0 * r0 + M_T11_10lit 10 1 * r1 + M_T11_10lit 10 2 * r2 +
          M_T11_10lit 10 3 * r3 + M_T11_10lit 10 4 * r4 + M_T11_10lit 10 5 * r5 +
          M_T11_10lit 10 6 * r6 + M_T11_10lit 10 7 * r7
        let y := M_T11_inv_10lit 10 0 * r0 + M_T11_inv_10lit 10 1 * r1 + M_T11_inv_10lit 10 2 * r2 +
          M_T11_inv_10lit 10 3 * r3 + M_T11_inv_10lit 10 4 * r4 + M_T11_inv_10lit 10 5 * r5 +
          M_T11_inv_10lit 10 6 * r6 + M_T11_inv_10lit 10 7 * r7
        (acc.1 + if 0 < x && 0 < y then 1 else 0,
         acc.2.1 + if 0 < x && y < 0 then 1 else 0,
         acc.2.2.1 + if x < 0 && 0 < y then 1 else 0,
         acc.2.2.2 + if x < 0 && y < 0 then 1 else 0)) (n1, n2, n3, n4) =
      (n1 + L.countP (fun r => decide (0 < row10DotT8 M_T11_10lit r) && decide (0 < row10DotT8 M_T11_inv_10lit r)),
       n2 + L.countP (fun r => decide (0 < row10DotT8 M_T11_10lit r) && decide (row10DotT8 M_T11_inv_10lit r < 0)),
       n3 + L.countP (fun r => decide (row10DotT8 M_T11_10lit r < 0) && decide (0 < row10DotT8 M_T11_inv_10lit r)),
       n4 + L.countP (fun r => decide (row10DotT8 M_T11_10lit r < 0) && decide (row10DotT8 M_T11_inv_10lit r < 0))) := by
    intro L n1 n2 n3 n4
    induction L generalizing n1 n2 n3 n4 with
    | nil => simp
    | cons r rs ih =>
      rw [List.foldl_cons, ih]
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
      · dsimp only
        exact bool_if_countP
          (fun t => decide (0 < row10DotT8 M_T11_10lit t) && decide (0 < row10DotT8 M_T11_inv_10lit t))
          r rs n1
      · dsimp only
        exact bool_if_countP
          (fun t => decide (0 < row10DotT8 M_T11_10lit t) && decide (row10DotT8 M_T11_inv_10lit t < 0))
          r rs n2
      · dsimp only
        exact bool_if_countP
          (fun t => decide (row10DotT8 M_T11_10lit t < 0) && decide (0 < row10DotT8 M_T11_inv_10lit t))
          r rs n3
      · dsimp only
        exact bool_if_countP
          (fun t => decide (row10DotT8 M_T11_10lit t < 0) && decide (row10DotT8 M_T11_inv_10lit t < 0))
          r rs n4
  have hres :
      (Physics.Particles.StandardModelBase.e8Roots.countP (fun r => decide (0 < row10DotT8 M_T11_10lit r) && decide (0 < row10DotT8 M_T11_inv_10lit r)),
       Physics.Particles.StandardModelBase.e8Roots.countP (fun r => decide (0 < row10DotT8 M_T11_10lit r) && decide (row10DotT8 M_T11_inv_10lit r < 0)),
       Physics.Particles.StandardModelBase.e8Roots.countP (fun r => decide (row10DotT8 M_T11_10lit r < 0) && decide (0 < row10DotT8 M_T11_inv_10lit r)),
       Physics.Particles.StandardModelBase.e8Roots.countP (fun r => decide (row10DotT8 M_T11_10lit r < 0) && decide (row10DotT8 M_T11_inv_10lit r < 0))) =
      (50, 28, 28, 50) := by
    have h := (hfold Physics.Particles.StandardModelBase.e8Roots 0 0 0 0).symm.trans T11_quadrants_fold_chk
    simpa only [zero_add] using h
  have hq12 := Prod.mk.inj hres
  have hq23 := Prod.mk.inj hq12.2
  have hq34 := Prod.mk.inj hq23.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show (fun r : Fin 8 → ℤ =>
        let r11 : Fin 11 → ℤ := fun i => if h : i.val < 8 then r ⟨i.val, h⟩ else 0
        decide (0 < (M_T11_10lit *ᵥ r11) 10 ∧ 0 < (M_T11_inv_10lit *ᵥ r11) 10)) =
      (fun r => decide (0 < row10DotT8 M_T11_10lit r) && decide (0 < row10DotT8 M_T11_inv_10lit r)) from
        funext fun r => by dsimp only; rw [mulVec11_row10_emb8, mulVec11_row10_emb8, Bool.decide_and]]
    exact hq12.1
  · rw [show (fun r : Fin 8 → ℤ =>
        let r11 : Fin 11 → ℤ := fun i => if h : i.val < 8 then r ⟨i.val, h⟩ else 0
        decide (0 < (M_T11_10lit *ᵥ r11) 10 ∧ (M_T11_inv_10lit *ᵥ r11) 10 < 0)) =
      (fun r => decide (0 < row10DotT8 M_T11_10lit r) && decide (row10DotT8 M_T11_inv_10lit r < 0)) from
        funext fun r => by dsimp only; rw [mulVec11_row10_emb8, mulVec11_row10_emb8, Bool.decide_and]]
    exact hq23.1
  · rw [show (fun r : Fin 8 → ℤ =>
        let r11 : Fin 11 → ℤ := fun i => if h : i.val < 8 then r ⟨i.val, h⟩ else 0
        decide ((M_T11_10lit *ᵥ r11) 10 < 0 ∧ 0 < (M_T11_inv_10lit *ᵥ r11) 10)) =
      (fun r => decide (row10DotT8 M_T11_10lit r < 0) && decide (0 < row10DotT8 M_T11_inv_10lit r)) from
        funext fun r => by dsimp only; rw [mulVec11_row10_emb8, mulVec11_row10_emb8, Bool.decide_and]]
    exact hq34.1
  · rw [show (fun r : Fin 8 → ℤ =>
        let r11 : Fin 11 → ℤ := fun i => if h : i.val < 8 then r ⟨i.val, h⟩ else 0
        decide ((M_T11_10lit *ᵥ r11) 10 < 0 ∧ (M_T11_inv_10lit *ᵥ r11) 10 < 0)) =
      (fun r => decide (row10DotT8 M_T11_10lit r < 0) && decide (row10DotT8 M_T11_inv_10lit r < 0)) from
        funext fun r => by dsimp only; rw [mulVec11_row10_emb8, mulVec11_row10_emb8, Bool.decide_and]]
    exact hq34.2

/-- **CRY-277 (`T11` charpoly & `1.2304` stretch, `D10` settling, `s_11` bijection, coset preservation, and `CRY-262`):**
1. `M_F11^2 = 1`, `M_G11^2 = 1`, `M_T11ᵀ * cartanE 11 * M_T11 = cartanE 11`,
   `M_T11.charpoly = (X + 1) * (X^10 - X^7 - X^5 - X^3 + 1)`, `M_T11.det = -1`, `(M_T11 - 1).det = 2`,
   unique `-1` eigenspace spanned by `w11_E11` (`nrmE 11 = 10`, rank `10` minor inverse `Tp1_sub_inv`),
   and `P11_char` has an IVT root `lam11 ∈ (1.23039, 1.23040)`.
2. `D10` satisfies the annihilating quartic `(D10 - 1)(D10 + 1)(D10^2 - 17 D10 + 1) = 0` alongside `D10.charpoly`,
   with `D10.charpoly = (X - 1)^7 * (X + 1) * (X^2 - 17 X + 1)`, explicit `7`-dimensional `+1` eigenspace
   and `-1` eigenvector, and quadratic root `lamD10 = (17 + sqrt 285)/2` satisfying `30 / (lamD10 - 1)^2 = 2 / lamD10`.
3. `s11` maps every level-`L` norm-`2` web vector `(x, L, f)` preserving `nrmExt 1 = 2` into `{k 0 = L}` vectors.
4. `(M_T11 - 1) *ᵥ v11_coset` has all even entries, so `M_T11^n` preserves `ℤ^11 + v11/2`.
5. `-1` commutes with all simple reflections `sE 11 k` and `M_T11`, and `(M_T11^10, M_T11_inv^10)` populates
   all `4` strict `(k_+, k_-)` quadrants `(50, 28, 28, 50)` across `240` `e8Roots`. -/
theorem CRY277_T11_D10_and_CRY262 :
    (M_F11 * M_F11 = 1 ∧ M_G11 * M_G11 = 1 ∧ M_G11 * M_F11 = M_T11 ∧
     M_T11ᵀ * E10126AndE11E12GravityLine.cartanE 11 * M_T11 = E10126AndE11E12GravityLine.cartanE 11 ∧
     M_T11.charpoly = (X + 1) * (X ^ 10 - X ^ 7 - X ^ 5 - X ^ 3 + 1) ∧
     M_T11.det = -1 ∧ (M_T11 - 1).det = 2 ∧
     M_T11 *ᵥ w11_E11 = -w11_E11 ∧ E10126AndE11E12GravityLine.nrmE 11 w11_E11 = 10 ∧
     (∀ v : Fin 11 → ℚ, (M_T11.map (Int.castRingHom ℚ)) *ᵥ v = -v →
       v = (v 10) • (fun i => (w11_E11 i : ℚ))) ∧
     P11_char ((123039 : ℝ) / 100000) < 0 ∧ 0 < P11_char ((123040 : ℝ) / 100000) ∧
     ∃ lam11 : ℝ, (123039 : ℝ) / 100000 < lam11 ∧ lam11 < (123040 : ℝ) / 100000 ∧
       P11_char lam11 = 0) ∧
    ((D10 - 1) * (D10 + 1) * (D10 * D10 - 17 • D10 + 1) = 0 ∧
     D10.charpoly = (X - 1) ^ 7 * (X + 1) * (X ^ 2 - C 17 * X + 1) ∧
     (∀ j : Fin 7, D10 *ᵥ (fun i => B10 i (j.castAdd 3)) = (fun i => B10 i (j.castAdd 3))) ∧
     D10 *ᵥ (fun i => B10 i 7) = -(fun i => B10 i 7) ∧
     (let lamD10 : ℝ := (17 + Real.sqrt 285) / 2
      (16.9409 : ℝ) < lamD10 ∧ lamD10 < 16.9410 ∧
      lamD10 ^ 2 - 17 * lamD10 + 1 = 0 ∧ 30 / (lamD10 - 1) ^ 2 = 2 / lamD10)) ∧
    (∀ x : Fin 8 → ℤ, ∀ L f : ℤ,
      Ten.nrm (WebMotion.ofWeb x L f) = 2 →
      MirrorLadder.s11Y (WebMotion.ofWeb x L f) ![0] = WebMotion.ofWeb x L (f + L) ∧
      MirrorLadder.s11K (WebMotion.ofWeb x L f) ![0] = ![L] ∧
      MirrorLadder.nrmExt 1 (WebMotion.ofWeb x L (f + L)) ![L] = 2) ∧
    (∀ n : ℕ, ∃ z : Fin 11 → ℤ, (M_T11 ^ n) *ᵥ v11_coset = v11_coset + 2 • z) ∧
    ((∀ (k : Fin 11) (v : Fin 11 → ℤ),
        E10126AndE11E12GravityLine.sE 11 k (-v) = -E10126AndE11E12GravityLine.sE 11 k v) ∧
     (Physics.Particles.StandardModelBase.e8Roots.countP (fun r =>
        let r11 : Fin 11 → ℤ := fun i => if h : i.val < 8 then r ⟨i.val, h⟩ else 0
        decide (0 < ((M_T11 ^ 10) *ᵥ r11) 10 ∧ 0 < ((M_T11_inv ^ 10) *ᵥ r11) 10)) = 50 ∧
      Physics.Particles.StandardModelBase.e8Roots.countP (fun r =>
        let r11 : Fin 11 → ℤ := fun i => if h : i.val < 8 then r ⟨i.val, h⟩ else 0
        decide (0 < ((M_T11 ^ 10) *ᵥ r11) 10 ∧ ((M_T11_inv ^ 10) *ᵥ r11) 10 < 0)) = 28 ∧
      Physics.Particles.StandardModelBase.e8Roots.countP (fun r =>
        let r11 : Fin 11 → ℤ := fun i => if h : i.val < 8 then r ⟨i.val, h⟩ else 0
        decide (((M_T11 ^ 10) *ᵥ r11) 10 < 0 ∧ 0 < ((M_T11_inv ^ 10) *ᵥ r11) 10)) = 28 ∧
      Physics.Particles.StandardModelBase.e8Roots.countP (fun r =>
        let r11 : Fin 11 → ℤ := fun i => if h : i.val < 8 then r ⟨i.val, h⟩ else 0
        decide (((M_T11 ^ 10) *ᵥ r11) 10 < 0 ∧ ((M_T11_inv ^ 10) *ᵥ r11) 10 < 0)) = 50)) := by
  have hm := T11_mat_checks
  have hfac11 : p11Z = (X + 1) * (X ^ 10 - X ^ 7 - X ^ 5 - X ^ 3 + 1) := by
    simp [p11Z]; ring
  have hdet_T11 : M_T11.det = -1 := by
    rw [Matrix.det_eq_sign_charpoly_coeff, T11_charpoly_eq]
    simp [p11Z]
  have hdet_Tm1 : (M_T11 - 1).det = 2 := by
    have h1m : (1 - M_T11).det = -2 := by
      have hsc : (1 - M_T11 : Matrix (Fin 11) (Fin 11) ℤ) = Matrix.scalar (Fin 11) (1 : ℤ) - M_T11 := by
        ext i j; simp [Matrix.one_apply]
      rw [hsc, ← Matrix.eval_charpoly, T11_charpoly_eq]
      simp [p11Z]
    have hneg : M_T11 - 1 = -(1 - M_T11) := by abel
    rw [hneg, Matrix.det_neg, Fintype.card_fin, h1m]
    norm_num
  have hker_dim1 : ∀ v : Fin 11 → ℚ, (M_T11.map (Int.castRingHom ℚ)) *ᵥ v = -v →
      v = (v 10) • (fun i => (w11_E11 i : ℚ)) := by
    intro v hv
    let f : ℤ →+* ℚ := Int.castRingHom ℚ
    have hwQ : (M_T11.map f) *ᵥ (fun i => (w11_E11 i : ℚ)) = -(fun i => (w11_E11 i : ℚ)) := by
      ext i
      have hmap_mv : (M_T11.map f) *ᵥ (fun j => f (w11_E11 j)) = fun j => f ((M_T11 *ᵥ w11_E11) j) := by
        ext j; simp [Matrix.mulVec, dotProduct, map_sum, map_mul]
      rw [show (fun i => (w11_E11 i : ℚ)) = fun j => f (w11_E11 j) from rfl, hmap_mv, T11_vec_checks.1]
      simp [f]
    have hv' : (M_T11.map f) *ᵥ v = -v := hv
    let d : Fin 11 → ℚ := v - (v 10) • (fun i => (w11_E11 i : ℚ))
    have hd10 : d 10 = 0 := by simp [d, w11_E11]
    have hd_eig : ((M_T11 + 1).map f) *ᵥ d = 0 := by
      have h1 : (M_T11.map f) *ᵥ d = -d := by
        simp only [d, Matrix.mulVec_sub, Matrix.mulVec_smul, hv', hwQ]
        ext i; simp; ring
      have hadd : ((M_T11 + 1).map f) = M_T11.map f + 1 := by
        ext i j; simp [Matrix.one_apply]
      rw [hadd, Matrix.add_mulVec, h1, Matrix.one_mulVec, neg_add_cancel]
    let d10 : Fin 10 → ℚ := fun j => d j.castSucc
    have hd10_zero : d10 = 0 := by
      have hmv : (((M_T11 + 1).submatrix Fin.castSucc Fin.castSucc).map f) *ᵥ d10 = 0 := by
        ext i
        have hi := congrFun hd_eig i.castSucc
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.submatrix_apply, d10,
          Pi.zero_apply] at hi ⊢
        have hlast : d (Fin.last 10) = 0 := hd10
        rw [← hi]
        conv_rhs => rw [Fin.sum_univ_castSucc]
        rw [hlast, mul_zero, add_zero]
      have hinv_left : Tp1_sub_inv * ((M_T11 + 1).submatrix Fin.castSucc Fin.castSucc) = 1 :=
        Tp1_sub_inv_left_eq
      have h_idL : (Tp1_sub_inv.map f) * (((M_T11 + 1).submatrix Fin.castSucc Fin.castSucc).map f) = 1 := by
        ext i j
        have hij := congrFun (congrFun hinv_left i) j
        have : ((Tp1_sub_inv * (M_T11 + 1).submatrix Fin.castSucc Fin.castSucc).map f) i j =
            (1 : Matrix (Fin 10) (Fin 10) ℚ) i j := by
          rw [Matrix.map_apply, hij]
          by_cases h : i = j
          · subst h; simp [f]
          · simp [h]
        simpa [Matrix.mul_apply, map_sum, map_mul] using this
      calc d10 = (1 : Matrix (Fin 10) (Fin 10) ℚ) *ᵥ d10 := (Matrix.one_mulVec _).symm
        _ = ((Tp1_sub_inv.map f) * (((M_T11 + 1).submatrix Fin.castSucc Fin.castSucc).map f)) *ᵥ d10 := by
              rw [h_idL]
        _ = (Tp1_sub_inv.map f) *ᵥ ((((M_T11 + 1).submatrix Fin.castSucc Fin.castSucc).map f) *ᵥ d10) :=
              (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hmv, Matrix.mulVec_zero]
    ext i
    have hdi : d i = 0 := by
      by_cases hi10 : i = 10
      · rw [hi10, hd10]
      · have hlt : i.val < 10 := by
          have := i.isLt
          have hne : i.val ≠ 10 := fun h => hi10 (Fin.ext h)
          omega
        exact congrFun hd10_zero ⟨i.val, hlt⟩
    have hsub0 : v i - (v 10) * (w11_E11 i : ℚ) = 0 := by simpa [d] using hdi
    simp only [Pi.smul_apply, smul_eq_mul]
    linarith
  have hP11_ivt : P11_char ((123039 : ℝ) / 100000) < 0 ∧ 0 < P11_char ((123040 : ℝ) / 100000) ∧
      ∃ lam11 : ℝ, (123039 : ℝ) / 100000 < lam11 ∧ lam11 < (123040 : ℝ) / 100000 ∧ P11_char lam11 = 0 := by
    have h0 : P11_char ((123039 : ℝ) / 100000) < 0 := by unfold P11_char; norm_num
    have h1 : 0 < P11_char ((123040 : ℝ) / 100000) := by unfold P11_char; norm_num
    have hcont : Continuous P11_char := by
      unfold P11_char
      exact (((((continuous_pow 10).sub (continuous_pow 7)).sub (continuous_pow 5)).sub
        (continuous_pow 3)).add continuous_const)
    obtain ⟨lam, ⟨hl0, hl1⟩, hr⟩ :=
      intermediate_value_Icc (by norm_num : (123039 : ℝ) / 100000 ≤ 123040 / 100000)
        hcont.continuousOn ⟨h0.le, h1.le⟩
    refine ⟨h0, h1, lam, lt_of_le_of_ne hl0 (fun h => by rw [← h] at hr; linarith),
      lt_of_le_of_ne hl1 (fun h => by rw [h] at hr; linarith), hr⟩
  have hD10_chk := D10_minpoly_and_conj_chk
  have hD10_char : D10.charpoly = (X - 1) ^ 7 * (X + 1) * (X ^ 2 - C 17 * X + 1) := by
    let diag8 : Matrix (Fin 8) (Fin 8) ℤ := Matrix.diagonal ![1, 1, 1, 1, 1, 1, 1, -1]
    let blk2 : Matrix (Fin 2) (Fin 2) ℤ := !![0, -1; 1, 17]
    let blk10 : Matrix (Fin 10) (Fin 10) ℤ :=
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks diag8 0 0 blk2)
    have hB_inv : B10 * B10_adj = (570 : ℤ) • (1 : Matrix (Fin 10) (Fin 10) ℤ) :=
      hD10_chk.2.1
    have hB_det : B10.det ≠ 0 := by
      intro hz
      have hd := congrArg Matrix.det hB_inv
      rw [Matrix.det_mul, hz, zero_mul, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one] at hd
      norm_num at hd
    have hDB : D10 * B10 = B10 * blk10 := hD10_chk.2.2
    rw [Matrix.charpoly_eq_of_mul_eq_mul hB_det hDB]
    change (Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks diag8 0 0 blk2)).charpoly = _
    rw [Matrix.charpoly_reindex, Matrix.charpoly_fromBlocks_zero₁₂]
    have hd8 : diag8.charpoly = (X - 1) ^ 7 * (X + 1) := by
      simp only [diag8, Matrix.charpoly_diagonal, Fin.prod_univ_eight]
      change (X - C (1 : ℤ)) * (X - C 1) * (X - C 1) * (X - C 1) * (X - C 1) *
        (X - C 1) * (X - C 1) * (X - C (-1)) = _
      simp only [map_one, map_neg]
      ring
    have hb2 : blk2.charpoly = X ^ 2 - C 17 * X + 1 := by
      rw [Matrix.charpoly, Matrix.det_fin_two]
      simp [blk2, Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne]
      ring
    rw [hd8, hb2]
  have hD10_vecs :
      (∀ j : Fin 7, D10 *ᵥ (fun i => B10 i (j.castAdd 3)) = (fun i => B10 i (j.castAdd 3))) ∧
      D10 *ᵥ (fun i => B10 i 7) = -(fun i => B10 i 7) :=
    D10_eigvecs_chk
  have hD10_lam :
      let lamD10 : ℝ := (17 + Real.sqrt 285) / 2
      (16.9409 : ℝ) < lamD10 ∧ lamD10 < 16.9410 ∧
      lamD10 ^ 2 - 17 * lamD10 + 1 = 0 ∧ 30 / (lamD10 - 1) ^ 2 = 2 / lamD10 := by
    dsimp only
    have hsq : Real.sqrt 285 ^ 2 = 285 := Real.sq_sqrt (by norm_num)
    have hlo : (16.8818 : ℝ) < Real.sqrt 285 := Real.lt_sqrt_of_sq_lt (by norm_num)
    have hhi : Real.sqrt 285 < (16.8820 : ℝ) :=
      (sq_lt_sq₀ (Real.sqrt_nonneg 285) (by norm_num)).mp (by rw [hsq]; norm_num)
    have hquad : ((17 + Real.sqrt 285) / 2) ^ 2 - 17 * ((17 + Real.sqrt 285) / 2) + 1 = 0 := by
      calc ((17 + Real.sqrt 285) / 2) ^ 2 - 17 * ((17 + Real.sqrt 285) / 2) + 1
          = (Real.sqrt 285 ^ 2 - 285) / 4 := by ring
        _ = 0 := by rw [hsq]; norm_num
    have hl_pos : (0 : ℝ) < (17 + Real.sqrt 285) / 2 := by linarith
    have hl_m1 : (17 + Real.sqrt 285) / 2 - 1 ≠ 0 := by linarith
    refine ⟨by linarith, by linarith, hquad, ?_⟩
    have hquad' : ((17 + Real.sqrt 285) / 2 - 1) ^ 2 = 15 * ((17 + Real.sqrt 285) / 2) := by
      have hexp : ((17 + Real.sqrt 285) / 2 - 1) ^ 2 =
          (((17 + Real.sqrt 285) / 2) ^ 2 - 17 * ((17 + Real.sqrt 285) / 2) + 1) +
            15 * ((17 + Real.sqrt 285) / 2) := by ring
      rw [hexp, hquad, zero_add]
    rw [div_eq_div_iff (pow_ne_zero 2 hl_m1) hl_pos.ne', hquad']
    ring
  have hs11_bij : ∀ x : Fin 8 → ℤ, ∀ L f : ℤ,
      Ten.nrm (WebMotion.ofWeb x L f) = 2 →
      MirrorLadder.s11Y (WebMotion.ofWeb x L f) ![0] = WebMotion.ofWeb x L (f + L) ∧
      MirrorLadder.s11K (WebMotion.ofWeb x L f) ![0] = ![L] ∧
      MirrorLadder.nrmExt 1 (WebMotion.ofWeb x L (f + L)) ![L] = 2 := by
    intro x L f hnrm
    have hy : MirrorLadder.s11Y (WebMotion.ofWeb x L f) ![0] = WebMotion.ofWeb x L (f + L) := by
      simp only [MirrorLadder.s11Y, MirrorLadder.pair11, MirrorLadder.kSecond,
        WebMotion.xpart_ofWeb, WebMotion.level_ofWeb, WebMotion.frame_ofWeb]
      apply congrArg (WebMotion.ofWeb x L)
      simp
    have hk : MirrorLadder.s11K (WebMotion.ofWeb x L f) ![0] = ![L] := by
      ext i
      have hi : i = 0 := Fin.ext (by have := i.isLt; omega)
      subst hi
      simp [MirrorLadder.s11K, MirrorLadder.pair11, MirrorLadder.kSecond, WebMotion.level_ofWeb]
    have hn : MirrorLadder.nrmExt 1 (WebMotion.ofWeb x L (f + L)) ![L] = 2 := by
      have hp := MirrorLadder.s11_preserves_nrm (m := 0) (WebMotion.ofWeb x L f) ![0]
      rw [hy, hk] at hp
      rw [hp]
      simp [MirrorLadder.nrmExt, MirrorLadder.qA_one, hnrm]
    exact ⟨hy, hk, hn⟩
  have hcoset : ∀ n : ℕ, ∃ z : Fin 11 → ℤ, (M_T11 ^ n) *ᵥ v11_coset = v11_coset + 2 • z := by
    let zstep : Fin 11 → ℤ := fun i => ((M_T11 - 1) *ᵥ v11_coset) i / 2
    have hstep : M_T11 *ᵥ v11_coset = v11_coset + 2 • zstep := by
      ext i
      have hdiv : 2 ∣ ((M_T11 - 1) *ᵥ v11_coset) i := Int.dvd_of_emod_eq_zero (T11_vec_checks.2.2 i)
      have hmul : 2 * zstep i = ((M_T11 - 1) *ᵥ v11_coset) i := Int.mul_ediv_cancel' hdiv
      have hsub : ((M_T11 - 1) *ᵥ v11_coset) i = (M_T11 *ᵥ v11_coset) i - v11_coset i := by
        simp [Matrix.sub_mulVec, Matrix.one_mulVec]
      rw [two_smul]
      simp only [Pi.add_apply]
      linarith
    intro n
    induction n with
    | zero =>
      refine ⟨0, ?_⟩
      simp
    | succ n ih =>
      rcases ih with ⟨z, hz⟩
      refine ⟨zstep + M_T11 *ᵥ z, ?_⟩
      rw [pow_succ', ← Matrix.mulVec_mulVec, hz, two_smul, two_smul,
        Matrix.mulVec_add, Matrix.mulVec_add, hstep]
      ext i
      simp only [Pi.add_apply, Pi.smul_apply]
      ring
  have hneg_comm : ∀ (k : Fin 11) (v : Fin 11 → ℤ),
      E10126AndE11E12GravityLine.sE 11 k (-v) = -E10126AndE11E12GravityLine.sE 11 k v := by
    intro k v
    ext i
    simp only [E10126AndE11E12GravityLine.sE, E10126AndE11E12GravityLine.pairE,
      Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, dotProduct, neg_mul,
      Finset.sum_neg_distrib]
    ring
  have hp10_quads :
      (Physics.Particles.StandardModelBase.e8Roots.countP (fun r =>
        let r11 : Fin 11 → ℤ := fun i => if h : i.val < 8 then r ⟨i.val, h⟩ else 0
        decide (0 < ((M_T11 ^ 10) *ᵥ r11) 10 ∧ 0 < ((M_T11_inv ^ 10) *ᵥ r11) 10)) = 50 ∧
      Physics.Particles.StandardModelBase.e8Roots.countP (fun r =>
        let r11 : Fin 11 → ℤ := fun i => if h : i.val < 8 then r ⟨i.val, h⟩ else 0
        decide (0 < ((M_T11 ^ 10) *ᵥ r11) 10 ∧ ((M_T11_inv ^ 10) *ᵥ r11) 10 < 0)) = 28 ∧
      Physics.Particles.StandardModelBase.e8Roots.countP (fun r =>
        let r11 : Fin 11 → ℤ := fun i => if h : i.val < 8 then r ⟨i.val, h⟩ else 0
        decide (((M_T11 ^ 10) *ᵥ r11) 10 < 0 ∧ 0 < ((M_T11_inv ^ 10) *ᵥ r11) 10)) = 28 ∧
      Physics.Particles.StandardModelBase.e8Roots.countP (fun r =>
        let r11 : Fin 11 → ℤ := fun i => if h : i.val < 8 then r ⟨i.val, h⟩ else 0
        decide (((M_T11 ^ 10) *ᵥ r11) 10 < 0 ∧ ((M_T11_inv ^ 10) *ᵥ r11) 10 < 0)) = 50) := by
    rcases T11_pows_chain_chk with ⟨hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, _hc11, hi2, hi5, hi10⟩
    have p2 : M_T11 ^ 2 = M_T11_2lit := by rw [sq]; exact Physics.SpaceTime.Core.mat_eq_of_bool hc2
    have p3 : M_T11 ^ 3 = M_T11_3lit := by rw [pow_succ, p2]; exact Physics.SpaceTime.Core.mat_eq_of_bool hc3
    have p4 : M_T11 ^ 4 = M_T11_4lit := by rw [pow_succ, p3]; exact Physics.SpaceTime.Core.mat_eq_of_bool hc4
    have p5 : M_T11 ^ 5 = M_T11_5lit := by rw [pow_succ, p4]; exact Physics.SpaceTime.Core.mat_eq_of_bool hc5
    have p6 : M_T11 ^ 6 = M_T11_6lit := by rw [pow_succ, p5]; exact Physics.SpaceTime.Core.mat_eq_of_bool hc6
    have p7 : M_T11 ^ 7 = M_T11_7lit := by rw [pow_succ, p6]; exact Physics.SpaceTime.Core.mat_eq_of_bool hc7
    have p8 : M_T11 ^ 8 = M_T11_8lit := by rw [pow_succ, p7]; exact Physics.SpaceTime.Core.mat_eq_of_bool hc8
    have p9 : M_T11 ^ 9 = M_T11_9lit := by rw [pow_succ, p8]; exact Physics.SpaceTime.Core.mat_eq_of_bool hc9
    have p10 : M_T11 ^ 10 = M_T11_10lit := by rw [pow_succ, p9]; exact Physics.SpaceTime.Core.mat_eq_of_bool hc10
    have q2 : M_T11_inv ^ 2 = M_T11_inv_2lit := by rw [sq]; exact Physics.SpaceTime.Core.mat_eq_of_bool hi2
    have h5_split : M_T11_inv ^ 5 = M_T11_inv ^ 2 * M_T11_inv ^ 2 * M_T11_inv := by
      rw [show (5 : ℕ) = 2 + 2 + 1 by decide, pow_add, pow_add, pow_one]
    have q5 : M_T11_inv ^ 5 = M_T11_inv_5lit := by
      rw [h5_split, q2]
      exact Physics.SpaceTime.Core.mat_eq_of_bool hi5
    have h10_split : M_T11_inv ^ 10 = M_T11_inv ^ 5 * M_T11_inv ^ 5 := by
      rw [show (10 : ℕ) = 5 + 5 by decide, pow_add]
    have q10 : M_T11_inv ^ 10 = M_T11_inv_10lit := by
      rw [h10_split, q5]
      exact Physics.SpaceTime.Core.mat_eq_of_bool hi10
    have hq := T11_quadrants_chk
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [p10, q10]; exact hq.1
    · rw [p10, q10]; exact hq.2.1
    · rw [p10, q10]; exact hq.2.2.1
    · rw [p10, q10]; exact hq.2.2.2
  refine ⟨⟨Physics.SpaceTime.Core.mat_eq_of_bool hm.1, Physics.SpaceTime.Core.mat_eq_of_bool hm.2.1, Physics.SpaceTime.Core.mat_eq_of_bool hm.2.2.1,
      Physics.SpaceTime.Core.mat_eq_of_bool hm.2.2.2.2.1, T11_charpoly_eq.trans hfac11,
      hdet_T11, hdet_Tm1, T11_vec_checks.1, T11_vec_checks.2.1,
      hker_dim1, hP11_ivt.1, hP11_ivt.2.1, hP11_ivt.2.2⟩,
    ⟨hD10_chk.1, hD10_char, hD10_vecs.1, hD10_vecs.2, hD10_lam⟩,
    hs11_bij, hcoset, ⟨hneg_comm, hp10_quads⟩⟩


/-! ## Part B: `CRY-355` (`theta_QCD` Lattice Vafa-Witten & `W(SU(5)')` Nelson-Barr No-Go, Keeping `CRY-355` OPEN) -/

/-! ### §B.1 Discrete Lattice Vafa-Witten Partition Theorem -/

/-- Discrete Vafa-Witten partition sum `Z(theta) = sum_i w_i cos(theta * Q_i)`. -/
noncomputable def discVafaWittenZ {N : ℕ} (w : Fin N → ℝ) (Q : Fin N → ℤ) (θ : ℝ) : ℝ :=
  ∑ i : Fin N, w i * Real.cos (θ * (Q i : ℝ))

private lemma finset_gcd_bezout {N : ℕ} (S : Finset (Fin N)) (Q : Fin N → ℤ) :
    ∃ c : Fin N → ℤ, (∑ i ∈ S, c i * Q i : ℤ) = ((S.gcd (fun i => (Q i).natAbs) : ℕ) : ℤ) := by
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨0, by simp⟩
  | insert a s ha ih =>
    rcases ih with ⟨c0, hc0⟩
    let g0 : ℕ := s.gcd (fun i => (Q i).natAbs)
    have hg0 : (∑ i ∈ s, c0 i * Q i : ℤ) = (g0 : ℤ) := hc0
    let A : ℤ := Int.gcdA (Q a) (g0 : ℤ)
    let B : ℤ := Int.gcdB (Q a) (g0 : ℤ)
    refine ⟨fun i => if i = a then A else B * c0 i, ?_⟩
    rw [Finset.sum_insert ha]
    simp only [↓reduceIte]
    have hs : ∑ i ∈ s, (if i = a then A else B * c0 i) * Q i = B * (g0 : ℤ) := by
      rw [← hg0, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hne : i ≠ a := fun h => ha (h ▸ hi)
      simp only [hne, ↓reduceIte]
      ring
    rw [hs]
    have hbez : (Int.gcd (Q a) (g0 : ℤ) : ℤ) = Q a * A + (g0 : ℤ) * B :=
      Int.gcd_eq_gcd_ab (Q a) (g0 : ℤ)
    have hgcd_eq : (((insert a s).gcd (fun i => (Q i).natAbs) : ℕ) : ℤ) =
        (Int.gcd (Q a) (g0 : ℤ) : ℤ) := by
      rw [Finset.gcd_insert, gcd_eq_nat_gcd]
      change (Nat.gcd (Q a).natAbs g0 : ℤ) = (Nat.gcd (Q a).natAbs (g0 : ℤ).natAbs : ℤ)
      rw [Int.natAbs_natCast]
    rw [hgcd_eq, hbez]
    ring

/-- **Discrete Lattice Vafa-Witten Partition Theorem (`CRY-355`, `shape, not a result`):**
For ANY finite non-negative weight distribution `w : Fin N → ℝ` and integer charges `Q : Fin N → ℤ`:
1. `Z θ ≤ Z 0` for all `θ : ℝ`;
2. `Z θ < Z 0 ↔ ∃ i : Fin N, 0 < w i ∧ Real.cos (θ * (Q i : ℝ)) < 1`;
3. If the positive-weight charges have `gcd = 1`, then for ALL `θ ∈ (-π, π]` with `θ ≠ 0`,
   `Z θ < Z 0` strictly (and whenever `0 < Z θ`, `-log (Z 0) < -log (Z θ)`);
4. Whenever an explicit unit charge `0 < w i ∧ (Q i).natAbs = 1` exists, `gcd = 1` holds automatically.
Note: `CRY-355` itself remains honestly OPEN pending dynamical/continuum selection of `(w, Q)`. -/
theorem discrete_vafa_witten_unique_theta_zero
    {N : ℕ} (w : Fin N → ℝ) (Q : Fin N → ℤ)
    (hw : ∀ i, 0 ≤ w i) :
    let Z : ℝ → ℝ := discVafaWittenZ w Q
    (∀ θ : ℝ, Z θ ≤ Z 0) ∧
    (∀ θ : ℝ, Z θ < Z 0 ↔ ∃ i : Fin N, 0 < w i ∧ Real.cos (θ * (Q i : ℝ)) < 1) ∧
    ((Finset.univ.filter (fun i => 0 < w i)).gcd (fun i => (Q i).natAbs) = 1 →
      ∀ θ ∈ Set.Ioc (-Real.pi) Real.pi, θ ≠ 0 →
        Z θ < Z 0 ∧ (0 < Z θ → -Real.log (Z 0) < -Real.log (Z θ))) ∧
    ((∃ i : Fin N, 0 < w i ∧ (Q i).natAbs = 1) →
      (Finset.univ.filter (fun i => 0 < w i)).gcd (fun i => (Q i).natAbs) = 1) := by
  dsimp only
  have hle : ∀ θ : ℝ, discVafaWittenZ w Q θ ≤ discVafaWittenZ w Q 0 := by
    intro θ
    unfold discVafaWittenZ
    refine Finset.sum_le_sum fun i _ => ?_
    have hcos : Real.cos (θ * (Q i : ℝ)) ≤ Real.cos ((0 : ℝ) * (Q i : ℝ)) := by
      simpa using Real.cos_le_one (θ * (Q i : ℝ))
    exact mul_le_mul_of_nonneg_left hcos (hw i)
  have hiff : ∀ θ : ℝ,
      discVafaWittenZ w Q θ < discVafaWittenZ w Q 0 ↔
        ∃ i : Fin N, 0 < w i ∧ Real.cos (θ * (Q i : ℝ)) < 1 := by
    intro θ
    let f : Fin N → ℝ := fun i => w i * (1 - Real.cos (θ * (Q i : ℝ)))
    have hdiff : discVafaWittenZ w Q 0 - discVafaWittenZ w Q θ = ∑ i : Fin N, f i := by
      simp only [discVafaWittenZ, zero_mul, Real.cos_zero, mul_one, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [f]
      ring
    have hf_nn : ∀ i : Fin N, 0 ≤ f i := fun i =>
      mul_nonneg (hw i) (sub_nonneg.mpr (Real.cos_le_one _))
    constructor
    · intro hlt
      by_contra hno
      push Not at hno
      have hzero : ∀ i : Fin N, f i = 0 := fun i => by
        by_cases hwi : w i = 0
        · simp [f, hwi]
        · have hpos : 0 < w i := lt_of_le_of_ne (hw i) (Ne.symm hwi)
          have heq : Real.cos (θ * (Q i : ℝ)) = 1 :=
            le_antisymm (Real.cos_le_one _) (hno i hpos)
          simp [f, heq]
      have hsum0 : ∑ i : Fin N, f i = 0 := Finset.sum_eq_zero fun i _ => hzero i
      linarith
    · rintro ⟨i, hwi, hci⟩
      have hfi : 0 < f i := mul_pos hwi (sub_pos.mpr hci)
      have hsplit : ∑ j : Fin N, f j = f i + ∑ j ∈ Finset.univ.erase i, f j :=
        (Finset.add_sum_erase Finset.univ f (Finset.mem_univ i)).symm
      have hrest : 0 ≤ ∑ j ∈ Finset.univ.erase i, f j :=
        Finset.sum_nonneg fun j _ => hf_nn j
      linarith
  have hunit : (∃ i : Fin N, 0 < w i ∧ (Q i).natAbs = 1) →
      (Finset.univ.filter (fun i => 0 < w i)).gcd (fun i => (Q i).natAbs) = 1 := by
    rintro ⟨i, hwi, hQi⟩
    exact Nat.dvd_one.mp (by rw [← hQi]; exact Finset.gcd_dvd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hwi⟩))
  have huniq : (Finset.univ.filter (fun i => 0 < w i)).gcd (fun i => (Q i).natAbs) = 1 →
      ∀ θ ∈ Set.Ioc (-Real.pi) Real.pi, θ ≠ 0 →
        discVafaWittenZ w Q θ < discVafaWittenZ w Q 0 ∧
          (0 < discVafaWittenZ w Q θ → -Real.log (discVafaWittenZ w Q 0) < -Real.log (discVafaWittenZ w Q θ)) := by
    intro hgcd θ hθ hne
    have hlt : discVafaWittenZ w Q θ < discVafaWittenZ w Q 0 := by
      by_contra hnot
      have heq : discVafaWittenZ w Q θ = discVafaWittenZ w Q 0 := le_antisymm (hle θ) (not_lt.mp hnot)
      let S : Finset (Fin N) := Finset.univ.filter (fun i => 0 < w i)
      have hgcdS : S.gcd (fun i => (Q i).natAbs) = 1 := by convert hgcd
      have hcos_one : ∀ i ∈ S, Real.cos (θ * (Q i : ℝ)) = 1 := by
        intro i hi
        have hwi : 0 < w i := (Finset.mem_filter.mp hi).2
        have hnotlt : ¬ Real.cos (θ * (Q i : ℝ)) < 1 := by
          intro hci
          have := (hiff θ).mpr ⟨i, hwi, hci⟩
          linarith
        exact le_antisymm (Real.cos_le_one _) (not_lt.mp hnotlt)
      have hk_ex : ∀ i ∈ S, ∃ k : ℤ, (k : ℝ) * (2 * Real.pi) = θ * (Q i : ℝ) :=
        fun i hi => (Real.cos_eq_one_iff _).mp (hcos_one i hi)
      let k : Fin N → ℤ := fun i => if hi : i ∈ S then Classical.choose (hk_ex i hi) else 0
      have hk_spec : ∀ i ∈ S, (k i : ℝ) * (2 * Real.pi) = θ * (Q i : ℝ) := by
        intro i hi
        dsimp only [k]
        simp only [hi, ↓reduceDIte]
        exact Classical.choose_spec (hk_ex i hi)
      obtain ⟨c, hc⟩ := finset_gcd_bezout S Q
      have hc1 : (∑ i ∈ S, c i * Q i : ℤ) = 1 := by
        rw [hc, hgcdS]
        norm_num
      let K : ℤ := ∑ i ∈ S, c i * k i
      have hθK : θ = (K : ℝ) * (2 * Real.pi) := by
        calc θ = θ * ((∑ i ∈ S, c i * Q i : ℤ) : ℝ) := by rw [hc1]; simp
          _ = ∑ i ∈ S, (c i : ℝ) * (θ * (Q i : ℝ)) := by
                push_cast
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ => by ring
          _ = ∑ i ∈ S, (c i : ℝ) * ((k i : ℝ) * (2 * Real.pi)) := by
                refine Finset.sum_congr rfl fun i hi => ?_
                rw [hk_spec i hi]
          _ = (K : ℝ) * (2 * Real.pi) := by
                simp only [K]
                push_cast
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun i _ => by ring
      have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
      have hK_neg : -(1 : ℤ) < K := by
        by_contra hK
        have hK1 : (K : ℝ) ≤ -1 := by exact_mod_cast (by omega : K ≤ -1)
        have hle2 : (K : ℝ) * (2 * Real.pi) ≤ -(2 * Real.pi) := by nlinarith
        linarith [hθ.1]
      have hK_pos : K < 1 := by
        by_contra hK
        have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : 1 ≤ K)
        have hge2 : 2 * Real.pi ≤ (K : ℝ) * (2 * Real.pi) := by nlinarith
        linarith [hθ.2]
      have hK0 : K = 0 := by omega
      apply hne
      rw [hθK, hK0]
      simp
    refine ⟨hlt, fun hpos => ?_⟩
    have hlog := Real.log_lt_log hpos hlt
    linarith
  exact ⟨hle, hiff, huniq, hunit⟩


/-! ### §B.2 Wilson-Dirac Determinant Positivity & `FCC12` Parity Involution -/

/-- **Wilson-Dirac Determinant Positivity (`CRY-355`, `shape, not a result`):**
For ANY dimension `n : ℕ` and ANY `n x n` complex matrix `D` with `Gamma5`-Hermiticity
(`Gamma5 * Gamma5 = 1`, `Gamma5 * D * Gamma5 = Dᴴ`) and nonnegative Hermitian part
(`(D + Dᴴ) >= 0`), EVERY positive mass shift `m > 0` forces `det (D + m I)` to be strictly
real positive (`im = 0` and `0 < re`). -/
theorem wilson_dirac_det_pos {n : ℕ} (D Gamma5 : Matrix (Fin n) (Fin n) ℂ)
    (hG5_sq : Gamma5 * Gamma5 = 1)
    (h_herm5 : Gamma5 * D * Gamma5 = Dᴴ)
    (hD_psd : ∀ v : Fin n → ℂ, 0 ≤ (star v ⬝ᵥ ((D + Dᴴ) *ᵥ v)).re)
    {m : ℝ} (hm : 0 < m) :
    (D + (m : ℂ) • 1).det.im = 0 ∧ 0 < (D + (m : ℂ) • 1).det.re := by
  cases n with
  | zero =>
    have hdet : (D + (m : ℂ) • (1 : Matrix (Fin 0) (Fin 0) ℂ)).det = 1 := Matrix.det_isEmpty
    rw [hdet]
    simp
  | succ n' =>
    let M : ℝ → Matrix (Fin (n' + 1)) (Fin (n' + 1)) ℂ := fun t => D + (t : ℂ) • 1
    have hreal : ∀ t : ℝ, (M t).det.im = 0 := by
      intro t
      have hconjM : (M t)ᴴ = Gamma5 * M t * Gamma5 := by
        have h1 : (M t)ᴴ = Dᴴ + (t : ℂ) • 1 := by
          simp only [M, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
            Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal]
        have h2 : Gamma5 * M t * Gamma5 = Dᴴ + (t : ℂ) • 1 := by
          calc Gamma5 * (D + (t : ℂ) • 1) * Gamma5
              = Gamma5 * D * Gamma5 + (t : ℂ) • (Gamma5 * Gamma5) := by
                  simp [Matrix.mul_add, Matrix.add_mul]
            _ = Dᴴ + (t : ℂ) • 1 := by rw [h_herm5, hG5_sq]
        rw [h1, h2]
      have hdet_star : star (M t).det = (M t).det := by
        calc star (M t).det = ((M t)ᴴ).det := (Matrix.det_conjTranspose (M t)).symm
          _ = (Gamma5 * M t * Gamma5).det := by rw [hconjM]
          _ = Gamma5.det * (M t).det * Gamma5.det := by rw [Matrix.det_mul, Matrix.det_mul]
          _ = (Gamma5 * Gamma5).det * (M t).det := by rw [Matrix.det_mul]; ring
          _ = (M t).det := by rw [hG5_sq, Matrix.det_one, one_mul]
      have him := congrArg Complex.im hdet_star
      simp only [Complex.star_def, Complex.conj_im] at him
      linarith
    have hne_zero : ∀ t : ℝ, 0 < t → (M t).det ≠ 0 := by
      intro t ht hdet0
      obtain ⟨v, hv_ne, hv0⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := M t)).mpr hdet0
      have hDv : D *ᵥ v = -(t : ℂ) • v := by
        have hadd : D *ᵥ v + (t : ℂ) • v = 0 := by
          simpa [M, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] using hv0
        exact (eq_neg_of_add_eq_zero_left hadd).trans (neg_smul (t : ℂ) v).symm
      have hdot_norm : 0 < (star v ⬝ᵥ v).re := by
        have hsum : (star v ⬝ᵥ v).re = ∑ j : Fin (n' + 1), ((v j).re ^ 2 + (v j).im ^ 2) := by
          simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.mul_re,
            Complex.conj_re, Complex.conj_im, Complex.re_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        have hex : ∃ i : Fin (n' + 1), v i ≠ 0 := by
          by_contra hno
          push Not at hno
          apply hv_ne
          ext i
          exact hno i
        rcases hex with ⟨i, hi⟩
        have hterm_pos : 0 < (v i).re ^ 2 + (v i).im ^ 2 := by
          have hnn : 0 ≤ (v i).re ^ 2 + (v i).im ^ 2 := by positivity
          by_contra hle
          have hz : (v i).re ^ 2 + (v i).im ^ 2 = 0 := by linarith
          have hr0 : (v i).re = 0 := by nlinarith [sq_nonneg (v i).im]
          have hi0 : (v i).im = 0 := by nlinarith [sq_nonneg (v i).re]
          exact hi (Complex.ext hr0 hi0)
        have hrest : 0 ≤ ∑ j ∈ Finset.univ.erase i, ((v j).re ^ 2 + (v j).im ^ 2) :=
          Finset.sum_nonneg fun j _ => by positivity
        have hsplit := Finset.add_sum_erase Finset.univ
          (fun j : Fin (n' + 1) => (v j).re ^ 2 + (v j).im ^ 2) (Finset.mem_univ i)
        linarith
      have hHerm : star v ⬝ᵥ (Dᴴ *ᵥ v) = star (star v ⬝ᵥ (D *ᵥ v)) := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.conjTranspose_apply,
          Complex.star_def, map_sum, map_mul, starRingEnd_self_apply]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
        ring
      have hpsd := hD_psd v
      have hcalc : (star v ⬝ᵥ ((D + Dᴴ) *ᵥ v)).re = -2 * t * (star v ⬝ᵥ v).re := by
        rw [Matrix.add_mulVec, dotProduct_add, Complex.add_re, hHerm,
          Complex.star_def, Complex.conj_re, hDv, neg_smul, dotProduct_neg, dotProduct_smul,
          smul_eq_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
        ring
      rw [hcalc] at hpsd
      have : -2 * t * (star v ⬝ᵥ v).re < 0 := by nlinarith
      linarith
    let p : Polynomial ℂ := D.charpoly
    have hdeg_eq : p.degree = ((n' + 1 : ℕ) : WithBot ℕ) := by
      rw [Matrix.charpoly_degree_eq_dim D, Fintype.card_fin]
    have hnat_deg : p.natDegree = n' + 1 := Polynomial.natDegree_eq_of_degree_eq_some hdeg_eq
    have hmonic : p.Monic := Matrix.charpoly_monic D
    have hlead : p.coeff (n' + 1) = 1 := by
      rw [← hnat_deg]
      exact hmonic.leadingCoeff
    have hp_sum : p = (∑ k ∈ Finset.range (n' + 1), C (p.coeff k) * X ^ k) + X ^ (n' + 1) := by
      have h := Polynomial.as_sum_range_C_mul_X_pow p
      rw [hnat_deg, Finset.sum_range_succ, hlead, map_one, one_mul] at h
      exact h
    let B : ℝ := ∑ k ∈ Finset.range (n' + 1), ‖p.coeff k‖
    have hB_nn : 0 ≤ B := Finset.sum_nonneg fun k _ => norm_nonneg _
    let R : ℝ := max m (B + 1)
    have hmR : m ≤ R := le_max_left _ _
    have hBR : B + 1 ≤ R := le_max_right _ _
    have hR1 : (1 : ℝ) ≤ R := by linarith
    have hR_pos : 0 < (M R).det.re := by
      have hM_neg : M R = -(Matrix.scalar (Fin (n' + 1)) (-R : ℂ) - D) := by
        rw [Matrix.scalar_apply]
        ext i j
        by_cases hij : i = j
        · subst hij; simp [M]
        · simp [M, hij]
      have hdet_eval : (M R).det = (-1 : ℂ) ^ (n' + 1) * p.eval (-R : ℂ) := by
        rw [hM_neg, Matrix.det_neg, Fintype.card_fin, ← Matrix.eval_charpoly]
      have heval_sum : p.eval (-R : ℂ) =
          (∑ k ∈ Finset.range (n' + 1), p.coeff k * (-R : ℂ) ^ k) + (-R : ℂ) ^ (n' + 1) := by
        conv_lhs => rw [hp_sum]
        simp [Polynomial.eval_add, Polynomial.eval_finsetSum]
      have hpow_neg : (-1 : ℂ) ^ (n' + 1) * (-R : ℂ) ^ (n' + 1) = (R : ℂ) ^ (n' + 1) := by
        rw [← mul_pow]
        simp
      let err : ℂ := (-1 : ℂ) ^ (n' + 1) * ∑ k ∈ Finset.range (n' + 1), p.coeff k * (-R : ℂ) ^ k
      have hM_split : (M R).det = (R : ℂ) ^ (n' + 1) + err := by
        rw [hdet_eval, heval_sum, mul_add, hpow_neg]
        dsimp only [err]
        ring
      have herr_norm : ‖err‖ ≤ B * R ^ n' := by
        calc ‖err‖
            = ‖(-1 : ℂ) ^ (n' + 1)‖ * ‖∑ k ∈ Finset.range (n' + 1), p.coeff k * (-R : ℂ) ^ k‖ :=
                norm_mul _ _
          _ = ‖∑ k ∈ Finset.range (n' + 1), p.coeff k * (-R : ℂ) ^ k‖ := by
                simp
          _ ≤ ∑ k ∈ Finset.range (n' + 1), ‖p.coeff k * (-R : ℂ) ^ k‖ :=
                norm_sum_le _ _
          _ = ∑ k ∈ Finset.range (n' + 1), ‖p.coeff k‖ * R ^ k := by
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [norm_mul, norm_pow, norm_neg, Complex.norm_real,
                  Real.norm_of_nonneg (by linarith)]
          _ ≤ ∑ k ∈ Finset.range (n' + 1), ‖p.coeff k‖ * R ^ n' := by
                refine Finset.sum_le_sum fun k hk => ?_
                have hk_le : k ≤ n' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
                exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR1 hk_le) (norm_nonneg _)
          _ = B * R ^ n' := by rw [← Finset.sum_mul]
      have hRn_pos : (0 : ℝ) < R ^ n' := pow_pos (by linarith) _
      have herr_lt : ‖err‖ < R ^ (n' + 1) := by
        calc ‖err‖ ≤ B * R ^ n' := herr_norm
          _ < R * R ^ n' := mul_lt_mul_of_pos_right (by linarith) hRn_pos
          _ = R ^ (n' + 1) := (pow_succ' R n').symm
      have hre_bound : -‖err‖ ≤ err.re := by
        have habs := Complex.abs_re_le_norm err
        linarith [neg_abs_le err.re]
      have hM_re : (M R).det.re = R ^ (n' + 1) + err.re := by
        rw [hM_split, Complex.add_re, ← Complex.ofReal_pow, Complex.ofReal_re]
      linarith
    have hcont : Continuous (fun t : ℝ => (M t).det.re) :=
      Complex.continuous_re.comp
        (Continuous.matrix_det (continuous_const.add (Complex.continuous_ofReal.smul continuous_const)))
    have hm_pos : 0 < (M m).det.re := by
      by_contra hle
      have hm_le : (M m).det.re ≤ 0 := not_lt.mp hle
      obtain ⟨t, ht_icc, ht0⟩ := intermediate_value_Icc hmR hcont.continuousOn ⟨hm_le, hR_pos.le⟩
      have ht_pos : 0 < t := lt_of_lt_of_le hm ht_icc.1
      exact hne_zero t ht_pos (Complex.ext ht0 (hreal t))
    exact ⟨hreal m, hm_pos⟩

/-- Opposite-link parity permutation on `FCC12` (`e <-> (e + 6) mod 12`, i.e., `fccOpp12`). -/
def fccParity12 : Fin 12 → Fin 12 := E12ParityAndS1WaveBridge.fccOpp12

/-- Primitive `3 x 3` basis matrix of the integer `FCC12` lattice (`det = -2`). -/
def fccBasis3D : Matrix (Fin 3) (Fin 3) ℤ := !![1, 1, 0; 1, -1, 0; 1, 0, 1]

private lemma fccParity_chk :
    (∀ e : Fin 12, fccParity12 (fccParity12 e) = e) ∧
    (∀ e : Fin 12, ∀ i : Fin 3, (E12ParityAndS1WaveBridge.fccShiftVec (fccParity12 e)).1 i =
      -((E12ParityAndS1WaveBridge.fccShiftVec e).1 i)) ∧
    (∀ e : Fin 12, ∀ i : Fin 3, Physics.SpaceTime.Core.fccShiftsZ (fccParity12 e) i = -(Physics.SpaceTime.Core.fccShiftsZ e) i) ∧
    (∀ p ∈ ({(1, 1, 0), (1, -1, 0), (1, 0, 1), (1, 0, -1), (0, 1, 1), (0, 1, -1),
       (-1, -1, 0), (-1, 1, 0), (-1, 0, -1), (-1, 0, 1), (0, -1, -1), (0, -1, 1)} : Finset (ℤ × ℤ × ℤ)),
      (-p.1, -p.2.1, -p.2.2) ∈ ({(1, 1, 0), (1, -1, 0), (1, 0, 1), (1, 0, -1), (0, 1, 1), (0, 1, -1),
       (-1, -1, 0), (-1, 1, 0), (-1, 0, -1), (-1, 0, 1), (0, -1, -1), (0, -1, 1)} : Finset (ℤ × ℤ × ℤ))) := by
  decide

private lemma fccBasis3D_det_eq : fccBasis3D.det = -2 := by
  rw [Matrix.det_fin_three]
  decide

/-- **`FCC12` Spatial Parity Involution (`CRY-355`, `shape, not a result`):**
`fccParity12` is an involution reversing all `12` `FCC12` links in both `ZMod 12` (`fccShiftVec`)
and `ℤ^3` (`Core.fccShiftsZ`), preserving the `12` unit `FCC` shifts, while spatial inversion `-I_3` flips
lattice orientation `det = -2` to `det = +2`. -/
theorem fcc12_parity_involution :
    (∀ e : Fin 12, fccParity12 (fccParity12 e) = e) ∧
    (∀ e : Fin 12, E12ParityAndS1WaveBridge.fccShiftVec (fccParity12 e) =
      -E12ParityAndS1WaveBridge.fccShiftVec e) ∧
    (∀ e : Fin 12, Physics.SpaceTime.Core.fccShiftsZ (fccParity12 e) = -Physics.SpaceTime.Core.fccShiftsZ e) ∧
    (∀ p ∈ ({(1, 1, 0), (1, -1, 0), (1, 0, 1), (1, 0, -1), (0, 1, 1), (0, 1, -1),
       (-1, -1, 0), (-1, 1, 0), (-1, 0, -1), (-1, 0, 1), (0, -1, -1), (0, -1, 1)} : Finset (ℤ × ℤ × ℤ)),
      (-p.1, -p.2.1, -p.2.2) ∈ ({(1, 1, 0), (1, -1, 0), (1, 0, 1), (1, 0, -1), (0, 1, 1), (0, 1, -1),
       (-1, -1, 0), (-1, 1, 0), (-1, 0, -1), (-1, 0, 1), (0, -1, -1), (0, -1, 1)} : Finset (ℤ × ℤ × ℤ))) ∧
    fccBasis3D.det = -2 ∧ (-fccBasis3D).det = 2 := by
  have hc := fccParity_chk
  have hshift : ∀ e : Fin 12, E12ParityAndS1WaveBridge.fccShiftVec (fccParity12 e) =
      -E12ParityAndS1WaveBridge.fccShiftVec e := fun e => Subtype.ext (funext (hc.2.1 e))
  have hshiftZ : ∀ e : Fin 12, Physics.SpaceTime.Core.fccShiftsZ (fccParity12 e) = -Physics.SpaceTime.Core.fccShiftsZ e :=
    fun e => funext (hc.2.2.1 e)
  have hdet2 : (-fccBasis3D).det = 2 := by
    rw [Matrix.det_neg, Fintype.card_fin, fccBasis3D_det_eq]
    norm_num
  exact ⟨hc.1, hshift, hshiftZ, hc.2.2.2, fccBasis3D_det_eq, hdet2⟩


/-! ### §B.3 Exhaustive `W(SU(5)')` (`120`) and `W(G_SM) x W(SU(5)')` (`1,440`) Nelson-Barr No-Go -/

/-- Simple root generators of `W(G_SM) = W(SU(3)_c) x W(SU(2)_L)` at nodes `0, 1, 2`. -/
def wGSM_gens : Fin 3 → Fin 8 → ℤ
  | 0 => Roof.node 0
  | 1 => Roof.node 1
  | 2 => Roof.node 2

/-- `8 x 8` integer matrix of a word `w : List (Fin 3)` in `W(G_SM)`. -/
def evalGSMWord (w : List (Fin 3)) : Matrix (Fin 8) (Fin 8) ℤ :=
  w.foldr (fun k M => reflMat8 (wGSM_gens k) * M) 1

/-- Canonical `12` reduced words of `W(G_SM) ~= S_3 x S_2`. -/
def wGSM_words12 : List (List (Fin 3)) :=
  ([[], [0], [2], [0, 2], [2, 0], [0, 2, 0]] : List (List (Fin 3))).flatMap fun wa =>
    ([[], [1]] : List (List (Fin 3))).map fun wb => wa ++ wb

/-- Explicit `12`-element matrix list of `W(G_SM)`. -/
def wGSM_12 : List (Matrix (Fin 8) (Fin 8) ℤ) :=
  wGSM_words12.map evalGSMWord

private def copy3Keys48 : List ℤ := Physics.Particles.StandardModelBase.copyList3.map key8

private def copy3BoundedB : Bool := Physics.Particles.StandardModelBase.copyList3.all isBounded16

private lemma copy3Bounded_eq : copy3BoundedB = true := by decide +kernel

private lemma mem_copyList3_iff_key {u : Fin 8 → ℤ} (hu : isBounded16 u = true) :
    u ∈ Physics.Particles.StandardModelBase.copyList3 ↔ decide (key8 u ∈ copy3Keys48) = true :=
  mem_list_iff_key copy3Bounded_eq hu

private def copy3T8 : List T8 := Physics.Particles.StandardModelBase.copyList3.map toT8

private def copy3HeadT8 : T8 :=
  match copy3T8 with
  | t :: _ => t
  | [] => (0, 0, 0, 0, 0, 0, 0, 0)

private lemma copy3HeadT8_mem : copy3HeadT8 ∈ copy3T8 := by
  cases h : copy3T8 with
  | nil =>
    have hlen : copy3T8.length = 48 := by simp [copy3T8, Physics.Particles.StandardModelBase.copyList3_length]
    rw [h] at hlen
    simp at hlen
  | cons t ts =>
    simp [copy3HeadT8, h]

private def applyMat8T8 (M : Matrix (Fin 8) (Fin 8) ℤ) (t : T8) : T8 :=
  let (r0, r1, r2, r3, r4, r5, r6, r7) := t
  (M 0 0 * r0 + M 0 1 * r1 + M 0 2 * r2 + M 0 3 * r3 + M 0 4 * r4 + M 0 5 * r5 + M 0 6 * r6 + M 0 7 * r7,
   M 1 0 * r0 + M 1 1 * r1 + M 1 2 * r2 + M 1 3 * r3 + M 1 4 * r4 + M 1 5 * r5 + M 1 6 * r6 + M 1 7 * r7,
   M 2 0 * r0 + M 2 1 * r1 + M 2 2 * r2 + M 2 3 * r3 + M 2 4 * r4 + M 2 5 * r5 + M 2 6 * r6 + M 2 7 * r7,
   M 3 0 * r0 + M 3 1 * r1 + M 3 2 * r2 + M 3 3 * r3 + M 3 4 * r4 + M 3 5 * r5 + M 3 6 * r6 + M 3 7 * r7,
   M 4 0 * r0 + M 4 1 * r1 + M 4 2 * r2 + M 4 3 * r3 + M 4 4 * r4 + M 4 5 * r5 + M 4 6 * r6 + M 4 7 * r7,
   M 5 0 * r0 + M 5 1 * r1 + M 5 2 * r2 + M 5 3 * r3 + M 5 4 * r4 + M 5 5 * r5 + M 5 6 * r6 + M 5 7 * r7,
   M 6 0 * r0 + M 6 1 * r1 + M 6 2 * r2 + M 6 3 * r3 + M 6 4 * r4 + M 6 5 * r5 + M 6 6 * r6 + M 6 7 * r7,
   M 7 0 * r0 + M 7 1 * r1 + M 7 2 * r2 + M 7 3 * r3 + M 7 4 * r4 + M 7 5 * r5 + M 7 6 * r6 + M 7 7 * r7)

private lemma t8ToFun_applyMat8T8 (M : Matrix (Fin 8) (Fin 8) ℤ) (t : T8) :
    t8ToFun (applyMat8T8 M t) = M *ᵥ t8ToFun t := by
  ext i
  fin_cases i <;>
    simp [t8ToFun, applyMat8T8, Matrix.mulVec, dotProduct, Fin.sum_univ_eight]

private def z6GradeT8 (t : T8) : ℤ := t.2.2.2.2.2.1 % 6

private def wZ7GradeT8 (t : T8) : ℤ :=
  (t.2.2.2.1 + t.2.2.2.2.1 + 6 * t.2.2.2.2.2.2.1 + 3 * t.2.2.2.2.2.2.2) % 7

private def vecEq8T8B (a b : T8) : Bool :=
  a.1 == b.1 && a.2.1 == b.2.1 && a.2.2.1 == b.2.2.1 && a.2.2.2.1 == b.2.2.2.1 &&
  a.2.2.2.2.1 == b.2.2.2.2.1 && a.2.2.2.2.2.1 == b.2.2.2.2.2.1 &&
  a.2.2.2.2.2.2.1 == b.2.2.2.2.2.2.1 && a.2.2.2.2.2.2.2 == b.2.2.2.2.2.2.2

private lemma toT8_t8ToFun (t : T8) : toT8 (t8ToFun t) = t := by
  rcases t with ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩
  rfl

private lemma vecEq8T8B_iff {a b : T8} :
    vecEq8T8B a b = true ↔ t8ToFun a = t8ToFun b := by
  have h1 : vecEq8T8B a b = true ↔ a = b := by
    rcases a with ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩
    rcases b with ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩
    simp [vecEq8T8B, Bool.and_eq_true, beq_iff_eq, and_assoc]
  rw [h1]
  exact ⟨fun h => congrArg t8ToFun h, fun h => by rw [← toT8_t8ToFun a, ← toT8_t8ToFun b, h]⟩

private def wGSM_gen0T8 : T8 := toT8 (wGSM_gens 0)
private def wGSM_gen1T8 : T8 := toT8 (wGSM_gens 1)
private def wGSM_gen2T8 : T8 := toT8 (wGSM_gens 2)

private def wA4_presCopy3T8B (keys : List ℤ) (M : Matrix (Fin 8) (Fin 8) ℤ) : Bool :=
  copy3T8.all fun t => decide (key8T8 (applyMat8T8 M t) ∈ keys)

private def wA4_z6PresT8B (M : Matrix (Fin 8) (Fin 8) ℤ) : Bool :=
  copy3T8.all fun t => z6GradeT8 (applyMat8T8 M t) == z6GradeT8 t

private def wA4_z6NegT8B (M : Matrix (Fin 8) (Fin 8) ℤ) : Bool :=
  copy3T8.all fun t => z6GradeT8 (applyMat8T8 M t) == (-z6GradeT8 t) % 6

private def wA4_wz7NegFastT8B (M : Matrix (Fin 8) (Fin 8) ℤ) : Bool :=
  let cNeg : ℤ := (wZ7GradeT8 (applyMat8T8 M copy3HeadT8) + wZ7GradeT8 copy3HeadT8) % 7
  copy3T8.all fun t => wZ7GradeT8 (applyMat8T8 M t) == (-wZ7GradeT8 t + cNeg) % 7

private def wA4_wz7AffT8B (M : Matrix (Fin 8) (Fin 8) ℤ) : Bool :=
  ([1, -1] : List ℤ).any fun a =>
    (List.finRange 7).any fun c =>
      copy3T8.all fun t =>
        wZ7GradeT8 (applyMat8T8 M t) == (a * wZ7GradeT8 t + (c.val : ℤ)) % 7

private def wA4_nb_step (keys : List ℤ) (acc : Bool × ℕ) (M : Matrix (Fin 8) (Fin 8) ℤ) :
    Bool × ℕ :=
  let bPres := wA4_presCopy3T8B keys M
  let bNoZ6Neg := !(wA4_z6NegT8B M)
  let bNoWz7Neg := !(wA4_wz7NegFastT8B M)
  let bUniq := !(!Physics.SpaceTime.Core.matEqBool M 1 && bPres && (wA4_z6PresT8B M || wA4_z6NegT8B M) &&
    wA4_wz7AffT8B M)
  let bFixGsm :=
    vecEq8T8B (applyMat8T8 M wGSM_gen0T8) wGSM_gen0T8 &&
    vecEq8T8B (applyMat8T8 M wGSM_gen1T8) wGSM_gen1T8 &&
    vecEq8T8B (applyMat8T8 M wGSM_gen2T8) wGSM_gen2T8
  (acc.1 && bNoZ6Neg && bNoWz7Neg && bUniq && bFixGsm,
   acc.2 + if bPres then 1 else 0)

private lemma wA4_foldl_fst (keys : List ℤ) (L : List (Matrix (Fin 8) (Fin 8) ℤ))
    (b : Bool) (n : ℕ)
    (h : (L.foldl (wA4_nb_step keys) (b, n)).1 = true) :
    b = true ∧
    ∀ M ∈ L,
      wA4_z6NegT8B M = false ∧
      wA4_wz7NegFastT8B M = false ∧
      ((!Physics.SpaceTime.Core.matEqBool M 1 && wA4_presCopy3T8B keys M &&
        (wA4_z6PresT8B M || wA4_z6NegT8B M) && wA4_wz7AffT8B M) = false) ∧
      vecEq8T8B (applyMat8T8 M wGSM_gen0T8) wGSM_gen0T8 = true ∧
      vecEq8T8B (applyMat8T8 M wGSM_gen1T8) wGSM_gen1T8 = true ∧
      vecEq8T8B (applyMat8T8 M wGSM_gen2T8) wGSM_gen2T8 = true := by
  induction L generalizing b n with
  | nil =>
    simp only [List.foldl_nil] at h
    exact ⟨h, fun _ hm => nomatch hm⟩
  | cons x xs ih =>
    simp only [List.foldl_cons] at h
    have hih := ih _ _ h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hih
    rcases hih with ⟨⟨⟨⟨⟨hb, hz6⟩, hw7⟩, huniq⟩, ⟨⟨hg0, hg1⟩, hg2⟩⟩, hxs⟩
    refine ⟨hb, fun M hM => ?_⟩
    rcases List.mem_cons.mp hM with rfl | hM'
    · exact ⟨hz6, hw7, huniq, hg0, hg1, hg2⟩
    · exact hxs M hM'

private lemma wA4_foldl_snd (keys : List ℤ) (L : List (Matrix (Fin 8) (Fin 8) ℤ))
    (b : Bool) (n : ℕ) :
    (L.foldl (wA4_nb_step keys) (b, n)).2 =
      n + (L.filter (wA4_presCopy3T8B keys)).length := by
  induction L generalizing b n with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, wA4_nb_step, ih, List.filter_cons]
    cases wA4_presCopy3T8B keys x
    · simp
    · simp; omega

private lemma wA4_nb_chk :
    wA4_120.foldl
      (wA4_nb_step copy3Keys48) (true, 0) = (true, 6) := by
  decide +kernel

private lemma wA4_nb_fst_chk :
    (wA4_120.foldl
      (wA4_nb_step copy3Keys48) (true, 0)).1 = true := by
  rw [wA4_nb_chk]

private lemma wA4_nb_snd_chk :
    (wA4_120.filter
      (wA4_presCopy3T8B copy3Keys48)).length = 6 := by
  have hsnd :=
    wA4_foldl_snd copy3Keys48 wA4_120 true 0
  have heq : (wA4_120.foldl
      (wA4_nb_step copy3Keys48) (true, 0)).2 = 6 := by
    rw [wA4_nb_chk]
  omega

private lemma wGSM_12_chk :
    wGSM_12.length = 12 ∧
    (wGSM_12.map fun g =>
      (key8 (applyMat8 g (wGSM_gens 0)),
       key8 (applyMat8 g (wGSM_gens 1)),
       key8 (applyMat8 g (wGSM_gens 2)))).Nodup ∧
    (wGSM_12.all fun g => wGSM_12.any fun g' => Physics.SpaceTime.Core.matEqBool (g' * g) 1) = true ∧
    (wA4_120.any fun M => Physics.SpaceTime.Core.matEqBool M 1) = true := by
  decide +kernel

private lemma e8lit_eq_E8_loc : Ten.E8lit = E8 := by decide
private lemma e8lit_symm_loc : Ten.E8litᵀ = Ten.E8lit := by decide

private lemma reflMat8_node_eq_refl (m : Fin 8) (r : Fin 8 → ℤ) :
    reflMat8 (Roof.node m) *ᵥ r =
      Physics.E8.Storeys.refl E8 m r := by
  rw [reflMat8_mulVec]
  have hp : WebMotion.pair8 (Roof.node m) r = (E8 *ᵥ r) m := by
    simp only [WebMotion.pair8, Roof.node, dotProduct, e8lit_eq_E8_loc]
    rw [Finset.sum_eq_single m]
    · simp
    · intro b _ hb; simp [hb]
    · intro hm; exact absurd (Finset.mem_univ m) hm
  rw [HalfDayWeakpair.reflRoot8, hp, Physics.E8.Storeys.refl, Roof.node]

private lemma eq_of_nodup_map {α β : Type*} {L : List α} {f : α → β}
    (hnd : (L.map f).Nodup) {x y : α} (hx : x ∈ L) (hy : y ∈ L) (heq : f x = f y) : x = y := by
  induction L with
  | nil => cases hx
  | cons a as ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
    · rfl
    · exact False.elim (hnd.1 ⟨y, hy', heq.symm⟩)
    · exact False.elim (hnd.1 ⟨x, hx', heq⟩)
    · exact ih hnd.2 hx' hy'

/-- **`W(SU(5)')` & `W(G_SM) x W(SU(5)')` vs `Z_6 x Z_7` Nelson-Barr No-Go (`CRY-355`, `shape, not a result`):**
Across ALL `120` elements `M ∈ wA4_120` (`W(SU(5)')`) and ALL `1,440` distinct elements `g * M` of
`W(G_SM) x W(SU(5)')` (`12 * 120`):
1. `wA4_120` has length `120`, `Nodup`, `1 ∈ wA4_120`, and exactly `6` elements preserve `copyList3`;
2. ZERO elements of `wA4_120` negate `z6Grade` on `copyList3` (or `e8Roots`), and ZERO elements of
   `wA4_120` reverse `wZ7Grade` up to ANY `ℤ`-shift `c` on `copyList3`;
3. Across ALL `120` elements `M ∈ wA4_120`, the ONLY element preserving `copyList3`, preserving or
   reversing `z6Grade`, AND affinely transforming (`a ∈ {1, -1}`, shift `c`) `wZ7Grade` on
   `copyList3` is `M = 1` (hence ZERO non-identity involutions `M^2 = 1` exist);
4. Every word `w : List (Fin 3)` in `W(G_SM)` fixes coordinates `3..7` pointwise, hence fixes
   `z6Grade` and `wZ7Grade` pointwise and maps each `copy1, copy2, copy3, copy4, copyList3` to
   itself;
5. `wGSM_12 x wA4_120` injects into `Mat_8(ℤ)` with `1,440` distinct products `g * M`, and ANY
   pair `(g, M)` preserving `copyList3`, preserving-or-negating `z6Grade`, and affinely
   preserving-or-reversing `wZ7Grade` on `copyList3` forces `M = 1` (pure gauge fixing each
   copy, ZERO flavor/CP involutions). -/
theorem W_SU5p_no_Z6xZ7_nelson_barr_involution :
    (wA4_120.length = 120 ∧
     wA4_120.Nodup ∧
     (1 : Matrix (Fin 8) (Fin 8) ℤ) ∈ wA4_120 ∧
     ∃ pres : List (Matrix (Fin 8) (Fin 8) ℤ),
       pres.length = 6 ∧ pres.Nodup ∧
       (∀ M ∈ pres, M ∈ wA4_120) ∧
       (∀ M ∈ wA4_120,
         M ∈ pres ↔ ∀ r ∈ Physics.Particles.StandardModelBase.copyList3, M *ᵥ r ∈ Physics.Particles.StandardModelBase.copyList3)) ∧
    (∀ M ∈ wA4_120,
      (¬ ∀ r ∈ Physics.Particles.StandardModelBase.copyList3,
        Physics.Particles.Z5Z6OrbifoldAndNelsonBarrCP.z6Grade (M *ᵥ r) =
          (-Physics.Particles.Z5Z6OrbifoldAndNelsonBarrCP.z6Grade r) % 6) ∧
      (¬ ∀ r ∈ Physics.Particles.StandardModelBase.e8Roots,
        Physics.Particles.Z5Z6OrbifoldAndNelsonBarrCP.z6Grade (M *ᵥ r) =
          (-Physics.Particles.Z5Z6OrbifoldAndNelsonBarrCP.z6Grade r) % 6) ∧
      (∀ c : ℤ, ¬ ∀ r ∈ Physics.Particles.StandardModelBase.copyList3,
        wZ7Grade (M *ᵥ r) =
          (-wZ7Grade r + c) % 7)) ∧
    (∀ M ∈ wA4_120,
      (∀ r ∈ Physics.Particles.StandardModelBase.copyList3, M *ᵥ r ∈ Physics.Particles.StandardModelBase.copyList3) →
      ((∀ r ∈ Physics.Particles.StandardModelBase.copyList3,
          Physics.Particles.Z5Z6OrbifoldAndNelsonBarrCP.z6Grade (M *ᵥ r) = Physics.Particles.Z5Z6OrbifoldAndNelsonBarrCP.z6Grade r) ∨
       (∀ r ∈ Physics.Particles.StandardModelBase.copyList3,
          Physics.Particles.Z5Z6OrbifoldAndNelsonBarrCP.z6Grade (M *ᵥ r) =
            (-Physics.Particles.Z5Z6OrbifoldAndNelsonBarrCP.z6Grade r) % 6)) →
      (∃ a ∈ ([1, -1] : List ℤ), ∃ c : ℤ, ∀ r ∈ Physics.Particles.StandardModelBase.copyList3,
        wZ7Grade (M *ᵥ r) =
          (a * wZ7Grade r + c) % 7) →
      M = 1) ∧
    (∀ (w : List (Fin 3)) (v : Fin 8 → ℤ),
      (∀ i : Fin 8, 3 ≤ i.val → (evalGSMWord w *ᵥ v) i = v i) ∧
      Physics.Particles.Z5Z6OrbifoldAndNelsonBarrCP.z6Grade (evalGSMWord w *ᵥ v) =
        Physics.Particles.Z5Z6OrbifoldAndNelsonBarrCP.z6Grade v ∧
      wZ7Grade (evalGSMWord w *ᵥ v) =
        wZ7Grade v ∧
      (v ∈ EdgeAxes.copy1 → evalGSMWord w *ᵥ v ∈ EdgeAxes.copy1) ∧
      (v ∈ EdgeAxes.copy2 → evalGSMWord w *ᵥ v ∈ EdgeAxes.copy2) ∧
      (v ∈ EdgeAxes.copy3 → evalGSMWord w *ᵥ v ∈ EdgeAxes.copy3) ∧
      (v ∈ EdgeAxes.copy4 → evalGSMWord w *ᵥ v ∈ EdgeAxes.copy4) ∧
      (v ∈ Physics.Particles.StandardModelBase.copyList3 → evalGSMWord w *ᵥ v ∈ Physics.Particles.StandardModelBase.copyList3)) ∧
    (wGSM_12.length = 12 ∧ wGSM_12.Nodup ∧
     (∀ g₁ ∈ wGSM_12, ∀ M₁ ∈ wA4_120,
       ∀ g₂ ∈ wGSM_12, ∀ M₂ ∈ wA4_120,
         g₁ * M₁ = g₂ * M₂ → g₁ = g₂ ∧ M₁ = M₂) ∧
     (∀ g ∈ wGSM_12, ∀ M ∈ wA4_120,
       (∀ r ∈ Physics.Particles.StandardModelBase.copyList3, (g * M) *ᵥ r ∈ Physics.Particles.StandardModelBase.copyList3) →
       ((∀ r ∈ Physics.Particles.StandardModelBase.copyList3,
           Physics.Particles.Z5Z6OrbifoldAndNelsonBarrCP.z6Grade ((g * M) *ᵥ r) =
             Physics.Particles.Z5Z6OrbifoldAndNelsonBarrCP.z6Grade r) ∨
        (∀ r ∈ Physics.Particles.StandardModelBase.copyList3,
           Physics.Particles.Z5Z6OrbifoldAndNelsonBarrCP.z6Grade ((g * M) *ᵥ r) =
             (-Physics.Particles.Z5Z6OrbifoldAndNelsonBarrCP.z6Grade r) % 6)) →
       (∃ a ∈ ([1, -1] : List ℤ), ∃ c : ℤ, ∀ r ∈ Physics.Particles.StandardModelBase.copyList3,
         wZ7Grade ((g * M) *ᵥ r) =
           (a * wZ7Grade r + c) % 7) →
       M = 1)) := by
  have hlen : wA4_120.length = 120 := wA4_120_len
  have hnd_A4 : wA4_120.Nodup := wA4_120_nodup
  rcases wGSM_12_chk with ⟨hgsm_len, hgsm_nd, hgsm_inv, h1_mem⟩
  have h1_in_A4 : (1 : Matrix (Fin 8) (Fin 8) ℤ) ∈ wA4_120 := by
    obtain ⟨M, hM, hMeq⟩ := List.any_eq_true.mp h1_mem
    rw [← Physics.SpaceTime.Core.mat_eq_of_bool hMeq]
    exact hM
  have hfst := (wA4_foldl_fst copy3Keys48 wA4_120 true 0 wA4_nb_fst_chk).2
  have hpres6 :
      (wA4_120.filter
        (wA4_presCopy3T8B copy3Keys48)).length = 6 :=
    wA4_nb_snd_chk
  have hmem_e8_of_copy3 : ∀ {r : Fin 8 → ℤ},
      r ∈ Physics.Particles.StandardModelBase.copyList3 → r ∈ Physics.Particles.StandardModelBase.e8Roots := by
    intro r hr
    have hcr : ∀ {a b c : ℤ}, r ∈ EdgeAxes.copyRoots a b c → IsRoot E8 r := by
      intro a b c hrc
      simp only [EdgeAxes.copyRoots, List.mem_filter, ← cert8.mem_rootList] at hrc
      exact hrc.1
    simp only [Physics.Particles.StandardModelBase.copyList3, List.mem_append] at hr
    rcases hr with (h | h) | h
    · exact (Physics.Particles.StandardModelBase.mem_e8Roots_iff_isRoot r).mpr (hcr h)
    · exact (Physics.Particles.StandardModelBase.mem_e8Roots_iff_isRoot r).mpr (hcr h)
    · exact (Physics.Particles.StandardModelBase.mem_e8Roots_iff_isRoot r).mpr (hcr h)
  have hpres_iff : ∀ M ∈ wA4_120,
      wA4_presCopy3T8B copy3Keys48 M = true ↔
        ∀ r ∈ Physics.Particles.StandardModelBase.copyList3, M *ᵥ r ∈ Physics.Particles.StandardModelBase.copyList3 := by
    intro M hM
    have hM_bd : ∀ r ∈ Physics.Particles.StandardModelBase.copyList3, isBounded16 (M *ᵥ r) = true := by
      intro r hr
      have hMr : M *ᵥ r ∈ Physics.Particles.StandardModelBase.e8Roots :=
        wA4_120_isom_e8Roots hM (hmem_e8_of_copy3 hr)
      exact List.all_eq_true.mp e8Roots_bounded16 (M *ᵥ r) hMr
    unfold wA4_presCopy3T8B
    rw [List.all_eq_true]
    have hstep : ∀ t : T8,
        decide (key8T8 (applyMat8T8 M t) ∈ copy3Keys48) =
          decide (key8 (M *ᵥ t8ToFun t) ∈ copy3Keys48) := fun t => by
      have hk : key8T8 (applyMat8T8 M t) = key8 (t8ToFun (applyMat8T8 M t)) := rfl
      rw [hk, t8ToFun_applyMat8T8]
    simp_rw [hstep, copy3T8, List.mem_map]
    constructor
    · intro h r hr
      have hr' := h (toT8 r) ⟨r, hr, rfl⟩
      rw [t8ToFun_toT8] at hr'
      exact (mem_copyList3_iff_key (hM_bd r hr)).mpr hr'
    · rintro h t ⟨r, hr, rfl⟩
      rw [t8ToFun_toT8]
      exact (mem_copyList3_iff_key (hM_bd r hr)).mp (h r hr)
  have hneg_all : ∀ M ∈ wA4_120,
      (¬ ∀ r ∈ Physics.Particles.StandardModelBase.copyList3,
        Physics.Particles.Z5Z6OrbifoldAndNelsonBarrCP.z6Grade (M *ᵥ r) =
          (-Physics.Particles.Z5Z6OrbifoldAndNelsonBarrCP.z6Grade r) % 6) ∧
      (¬ ∀ r ∈ Physics.Particles.StandardModelBase.e8Roots,
        Physics.Particles.Z5Z6OrbifoldAndNelsonBarrCP.z6Grade (M *ᵥ r) =
          (-Physics.Particles.Z5Z6OrbifoldAndNelsonBarrCP.z6Grade r) % 6) ∧
      (∀ c : ℤ, ¬ ∀ r ∈ Physics.Particles.StandardModelBase.copyList3,
        wZ7Grade (M *ᵥ r) =
          (-wZ7Grade r + c) % 7) := by
    intro M hM
    rcases hfst M hM with ⟨hz6c, hw7, _, _, _, _⟩
    have hz6_copy : ¬ ∀ r ∈ Physics.Particles.StandardModelBase.copyList3,
        Physics.Particles.Z5Z6OrbifoldAndNelsonBarrCP.z6Grade (M *ᵥ r) =
          (-Physics.Particles.Z5Z6OrbifoldAndNelsonBarrCP.z6Grade r) % 6 := by
      intro h
      have htrue : wA4_z6NegT8B M = true := by
        unfold wA4_z6NegT8B
        rw [List.all_eq_true]
        intro t ht
        simp only [copy3T8, List.mem_map] at ht
        rcases ht with ⟨r, hr, rfl⟩
        have hl : z6GradeT8 (applyMat8T8 M (toT8 r)) =
            Physics.Particles.Z5Z6OrbifoldAndNelsonBarrCP.z6Grade (M *ᵥ r) := by
          change Physics.Particles.Z5Z6OrbifoldAndNelsonBarrCP.z6Grade (t8ToFun (applyMat8T8 M (toT8 r))) = _
          rw [t8ToFun_applyMat8T8, t8ToFun_toT8]
        have hr_eq : z6GradeT8 (toT8 r) = Physics.Particles.Z5Z6OrbifoldAndNelsonBarrCP.z6Grade r := by
          change Physics.Particles.Z5Z6OrbifoldAndNelsonBarrCP.z6Grade (t8ToFun (toT8 r)) = _
          rw [t8ToFun_toT8]
        rw [hl, hr_eq]
        exact beq_iff_eq.mpr (h r hr)
      rw [htrue] at hz6c
      cases hz6c
    refine ⟨hz6_copy, fun h => hz6_copy fun r hr => h r (hmem_e8_of_copy3 hr), ?_⟩
    intro c h
    have hr0 : t8ToFun copy3HeadT8 ∈ Physics.Particles.StandardModelBase.copyList3 := by
      have hm := copy3HeadT8_mem
      simp only [copy3T8, List.mem_map] at hm
      rcases hm with ⟨u0, hu0, hu0_eq⟩
      rw [← hu0_eq, t8ToFun_toT8]
      exact hu0
    have hw0 : wZ7GradeT8 (applyMat8T8 M copy3HeadT8) =
        wZ7Grade (M *ᵥ t8ToFun copy3HeadT8) := by
      change wZ7Grade
        (t8ToFun (applyMat8T8 M copy3HeadT8)) = _
      rw [t8ToFun_applyMat8T8]
    have hw0_rhs : wZ7GradeT8 copy3HeadT8 =
        wZ7Grade (t8ToFun copy3HeadT8) := rfl
    have hc_eq : (wZ7GradeT8 (applyMat8T8 M copy3HeadT8) + wZ7GradeT8 copy3HeadT8) % 7 = c % 7 := by
      rw [hw0, hw0_rhs, h (t8ToFun copy3HeadT8) hr0]
      rw [Int.add_emod ((-wZ7Grade (t8ToFun copy3HeadT8) + c) % 7)
          (wZ7Grade (t8ToFun copy3HeadT8)) 7,
        Int.emod_emod, ← Int.add_emod]
      have hlin : -wZ7Grade (t8ToFun copy3HeadT8) + c +
          wZ7Grade (t8ToFun copy3HeadT8) = c := by
        ring
      rw [hlin]
    have htrue : wA4_wz7NegFastT8B M = true := by
      unfold wA4_wz7NegFastT8B
      dsimp only
      rw [hc_eq, List.all_eq_true]
      intro t ht
      simp only [copy3T8, List.mem_map] at ht
      rcases ht with ⟨r, hr, rfl⟩
      have hw_lhs : wZ7GradeT8 (applyMat8T8 M (toT8 r)) =
          wZ7Grade (M *ᵥ r) := by
        change wZ7Grade
          (t8ToFun (applyMat8T8 M (toT8 r))) = _
        rw [t8ToFun_applyMat8T8, t8ToFun_toT8]
      have hw_r : wZ7GradeT8 (toT8 r) = wZ7Grade r := by
        change wZ7Grade (t8ToFun (toT8 r)) = _
        rw [t8ToFun_toT8]
      rw [hw_lhs, hw_r]
      apply beq_iff_eq.mpr
      rw [h r hr]
      conv_rhs =>
        rw [Int.add_emod (-wZ7Grade r) (c % 7) 7,
          Int.emod_emod, ← Int.add_emod]
    rw [htrue] at hw7
    cases hw7
  have hA4_only_id : ∀ M ∈ wA4_120,
      (∀ r ∈ Physics.Particles.StandardModelBase.copyList3, M *ᵥ r ∈ Physics.Particles.StandardModelBase.copyList3) →
      ((∀ r ∈ Physics.Particles.StandardModelBase.copyList3,
          Physics.Particles.Z5Z6OrbifoldAndNelsonBarrCP.z6Grade (M *ᵥ r) = Physics.Particles.Z5Z6OrbifoldAndNelsonBarrCP.z6Grade r) ∨
       (∀ r ∈ Physics.Particles.StandardModelBase.copyList3,
          Physics.Particles.Z5Z6OrbifoldAndNelsonBarrCP.z6Grade (M *ᵥ r) =
            (-Physics.Particles.Z5Z6OrbifoldAndNelsonBarrCP.z6Grade r) % 6)) →
      (∃ a ∈ ([1, -1] : List ℤ), ∃ c : ℤ, ∀ r ∈ Physics.Particles.StandardModelBase.copyList3,
        wZ7Grade (M *ᵥ r) =
          (a * wZ7Grade r + c) % 7) →
      M = 1 := by
    intro M hM hpres hz6 ⟨a, ha, c, hw7⟩
    have hpc : wA4_presCopy3T8B copy3Keys48 M = true := (hpres_iff M hM).mpr hpres
    have hz6b : (wA4_z6PresT8B M || wA4_z6NegT8B M) = true := by
      rw [Bool.or_eq_true]
      rcases hz6 with h | h
      · left
        unfold wA4_z6PresT8B
        rw [List.all_eq_true]
        intro t ht
        simp only [copy3T8, List.mem_map] at ht
        rcases ht with ⟨r, hr, rfl⟩
        have hl : z6GradeT8 (applyMat8T8 M (toT8 r)) =
            Physics.Particles.Z5Z6OrbifoldAndNelsonBarrCP.z6Grade (M *ᵥ r) := by
          change Physics.Particles.Z5Z6OrbifoldAndNelsonBarrCP.z6Grade (t8ToFun (applyMat8T8 M (toT8 r))) = _
          rw [t8ToFun_applyMat8T8, t8ToFun_toT8]
        have hr_eq : z6GradeT8 (toT8 r) = Physics.Particles.Z5Z6OrbifoldAndNelsonBarrCP.z6Grade r := by
          change Physics.Particles.Z5Z6OrbifoldAndNelsonBarrCP.z6Grade (t8ToFun (toT8 r)) = _
          rw [t8ToFun_toT8]
        rw [hl, hr_eq]
        exact beq_iff_eq.mpr (h r hr)
      · right
        unfold wA4_z6NegT8B
        rw [List.all_eq_true]
        intro t ht
        simp only [copy3T8, List.mem_map] at ht
        rcases ht with ⟨r, hr, rfl⟩
        have hl : z6GradeT8 (applyMat8T8 M (toT8 r)) =
            Physics.Particles.Z5Z6OrbifoldAndNelsonBarrCP.z6Grade (M *ᵥ r) := by
          change Physics.Particles.Z5Z6OrbifoldAndNelsonBarrCP.z6Grade (t8ToFun (applyMat8T8 M (toT8 r))) = _
          rw [t8ToFun_applyMat8T8, t8ToFun_toT8]
        have hr_eq : z6GradeT8 (toT8 r) = Physics.Particles.Z5Z6OrbifoldAndNelsonBarrCP.z6Grade r := by
          change Physics.Particles.Z5Z6OrbifoldAndNelsonBarrCP.z6Grade (t8ToFun (toT8 r)) = _
          rw [t8ToFun_toT8]
        rw [hl, hr_eq]
        exact beq_iff_eq.mpr (h r hr)
    have hw7b : wA4_wz7AffT8B M = true := by
      let cm : Fin 7 := ⟨(c % 7).toNat, by omega⟩
      have hcm : (cm.val : ℤ) = c % 7 := by
        simpa [cm] using Int.emod_nonneg c (by norm_num)
      unfold wA4_wz7AffT8B
      rw [List.any_eq_true]
      refine ⟨a, ha, ?_⟩
      rw [List.any_eq_true]
      refine ⟨cm, List.mem_finRange cm, ?_⟩
      rw [List.all_eq_true]
      intro t ht
      simp only [copy3T8, List.mem_map] at ht
      rcases ht with ⟨r, hr, rfl⟩
      have hw_lhs : wZ7GradeT8 (applyMat8T8 M (toT8 r)) =
          wZ7Grade (M *ᵥ r) := by
        change wZ7Grade
          (t8ToFun (applyMat8T8 M (toT8 r))) = _
        rw [t8ToFun_applyMat8T8, t8ToFun_toT8]
      have hw_r : wZ7GradeT8 (toT8 r) = wZ7Grade r := by
        change wZ7Grade (t8ToFun (toT8 r)) = _
        rw [t8ToFun_toT8]
      rw [hw_lhs, hw_r]
      apply beq_iff_eq.mpr
      rw [hw7 r hr, hcm]
      conv_rhs =>
        rw [Int.add_emod (a * wZ7Grade r) (c % 7) 7,
          Int.emod_emod, ← Int.add_emod]
    have hchk := (hfst M hM).2.2.1
    rw [hpc, hz6b, hw7b] at hchk
    cases hm : Physics.SpaceTime.Core.matEqBool M 1
    · rw [hm] at hchk
      exact absurd hchk (by decide)
    · exact Physics.SpaceTime.Core.mat_eq_of_bool hm
  have hgsm_tail : ∀ (w : List (Fin 3)) (v : Fin 8 → ℤ) (i : Fin 8), 3 ≤ i.val →
      (evalGSMWord w *ᵥ v) i = v i := by
    intro w v
    induction w with
    | nil =>
      intro i _
      simp [evalGSMWord]
    | cons k ks ih =>
      intro i hi
      change ((reflMat8 (wGSM_gens k) *
        evalGSMWord ks) *ᵥ v) i = v i
      rw [← Matrix.mulVec_mulVec]
      have hzero : wGSM_gens k i = 0 := by
        fin_cases k <;> simp only [wGSM_gens, Roof.node, Pi.single_apply, ite_eq_right_iff] <;>
          intro h <;> subst h <;> omega
      have hstep : ∀ u : Fin 8 → ℤ,
          (reflMat8 (wGSM_gens k) *ᵥ u) i = u i := by
        intro u
        rw [reflMat8_mulVec]
        simp [HalfDayWeakpair.reflRoot8, hzero]
      rw [hstep, ih i hi]
  have hgsm_root : ∀ (w : List (Fin 3)) {r : Fin 8 → ℤ},
      IsRoot E8 r → IsRoot E8 (evalGSMWord w *ᵥ r) := by
    intro w
    induction w with
    | nil =>
      intro r hr
      simpa [evalGSMWord] using hr
    | cons k ks ih =>
      intro r hr
      change IsRoot E8 ((reflMat8 (wGSM_gens k) *
        evalGSMWord ks) *ᵥ r)
      rw [← Matrix.mulVec_mulVec]
      have hih := ih hr
      fin_cases k
      · change IsRoot E8 (reflMat8 (Roof.node 0) *ᵥ _)
        rw [reflMat8_node_eq_refl 0]
        exact IsRoot.refl 0 hih
      · change IsRoot E8 (reflMat8 (Roof.node 1) *ᵥ _)
        rw [reflMat8_node_eq_refl 1]
        exact IsRoot.refl 1 hih
      · change IsRoot E8 (reflMat8 (Roof.node 2) *ᵥ _)
        rw [reflMat8_node_eq_refl 2]
        exact IsRoot.refl 2 hih
  have hmem_copyRoots : ∀ {a b c : ℤ} {r : Fin 8 → ℤ},
      r ∈ EdgeAxes.copyRoots a b c ↔ IsRoot E8 r ∧ r 5 = a ∧ r 6 = b ∧ r 7 = c := by
    intro a b c r
    simp only [EdgeAxes.copyRoots, List.mem_filter, cert8.mem_rootList, decide_eq_true_eq]
  have hgsm_all : ∀ (w : List (Fin 3)) (v : Fin 8 → ℤ),
      (∀ i : Fin 8, 3 ≤ i.val → (evalGSMWord w *ᵥ v) i = v i) ∧
      Physics.Particles.Z5Z6OrbifoldAndNelsonBarrCP.z6Grade (evalGSMWord w *ᵥ v) =
        Physics.Particles.Z5Z6OrbifoldAndNelsonBarrCP.z6Grade v ∧
      wZ7Grade (evalGSMWord w *ᵥ v) =
        wZ7Grade v ∧
      (v ∈ EdgeAxes.copy1 → evalGSMWord w *ᵥ v ∈ EdgeAxes.copy1) ∧
      (v ∈ EdgeAxes.copy2 → evalGSMWord w *ᵥ v ∈ EdgeAxes.copy2) ∧
      (v ∈ EdgeAxes.copy3 → evalGSMWord w *ᵥ v ∈ EdgeAxes.copy3) ∧
      (v ∈ EdgeAxes.copy4 → evalGSMWord w *ᵥ v ∈ EdgeAxes.copy4) ∧
      (v ∈ Physics.Particles.StandardModelBase.copyList3 → evalGSMWord w *ᵥ v ∈ Physics.Particles.StandardModelBase.copyList3) := by
    intro w v
    have ht := hgsm_tail w v
    have h3 := ht 3 (by decide)
    have h4 := ht 4 (by decide)
    have h5 := ht 5 (by decide)
    have h6 := ht 6 (by decide)
    have h7 := ht 7 (by decide)
    have hz6 : Physics.Particles.Z5Z6OrbifoldAndNelsonBarrCP.z6Grade (evalGSMWord w *ᵥ v) =
        Physics.Particles.Z5Z6OrbifoldAndNelsonBarrCP.z6Grade v := by
      simp [Physics.Particles.Z5Z6OrbifoldAndNelsonBarrCP.z6Grade, h5]
    have hw7 : wZ7Grade (evalGSMWord w *ᵥ v) =
        wZ7Grade v := by
      simp [wZ7Grade, h3, h4, h6, h7]
    have hcp : ∀ {a b c : ℤ}, v ∈ EdgeAxes.copyRoots a b c →
        evalGSMWord w *ᵥ v ∈ EdgeAxes.copyRoots a b c := by
      intro a b c hv
      obtain ⟨hr, hr5, hr6, hr7⟩ := hmem_copyRoots.mp hv
      exact hmem_copyRoots.mpr ⟨hgsm_root w hr, by rw [h5, hr5], by rw [h6, hr6], by rw [h7, hr7]⟩
    have hc1 : v ∈ EdgeAxes.copy1 → evalGSMWord w *ᵥ v ∈ EdgeAxes.copy1 := hcp
    have hc2 : v ∈ EdgeAxes.copy2 → evalGSMWord w *ᵥ v ∈ EdgeAxes.copy2 := hcp
    have hc3 : v ∈ EdgeAxes.copy3 → evalGSMWord w *ᵥ v ∈ EdgeAxes.copy3 := hcp
    have hc4 : v ∈ EdgeAxes.copy4 → evalGSMWord w *ᵥ v ∈ EdgeAxes.copy4 := hcp
    have hc13 : v ∈ Physics.Particles.StandardModelBase.copyList3 → evalGSMWord w *ᵥ v ∈ Physics.Particles.StandardModelBase.copyList3 := by
      intro hv
      simp only [Physics.Particles.StandardModelBase.copyList3, List.mem_append] at hv ⊢
      rcases hv with (h | h) | h
      · exact Or.inl (Or.inl (hc1 h))
      · exact Or.inl (Or.inr (hc2 h))
      · exact Or.inr (hc3 h)
    exact ⟨ht, hz6, hw7, hc1, hc2, hc3, hc4, hc13⟩
  have hgsm_nd_self : wGSM_12.Nodup := List.Nodup.of_map _ hgsm_nd
  have hinj1440 : ∀ g₁ ∈ wGSM_12, ∀ M₁ ∈ wA4_120,
      ∀ g₂ ∈ wGSM_12, ∀ M₂ ∈ wA4_120,
        g₁ * M₁ = g₂ * M₂ → g₁ = g₂ ∧ M₁ = M₂ := by
    intro g₁ hg1 M₁ hM1 g₂ hg2 M₂ hM2 hmul
    have hfix1 : ∀ k : Fin 3, M₁ *ᵥ wGSM_gens k = wGSM_gens k := fun k => by
      rcases hfst M₁ hM1 with ⟨_, _, _, hg0, hg1, hg2⟩
      fin_cases k
      · have h := vecEq8T8B_iff.mp hg0
        simp only [wGSM_gen0T8, t8ToFun_applyMat8T8, t8ToFun_toT8] at h
        exact h
      · have h := vecEq8T8B_iff.mp hg1
        simp only [wGSM_gen1T8, t8ToFun_applyMat8T8, t8ToFun_toT8] at h
        exact h
      · have h := vecEq8T8B_iff.mp hg2
        simp only [wGSM_gen2T8, t8ToFun_applyMat8T8, t8ToFun_toT8] at h
        exact h
    have hfix2 : ∀ k : Fin 3, M₂ *ᵥ wGSM_gens k = wGSM_gens k := fun k => by
      rcases hfst M₂ hM2 with ⟨_, _, _, hg0, hg1, hg2⟩
      fin_cases k
      · have h := vecEq8T8B_iff.mp hg0
        simp only [wGSM_gen0T8, t8ToFun_applyMat8T8, t8ToFun_toT8] at h
        exact h
      · have h := vecEq8T8B_iff.mp hg1
        simp only [wGSM_gen1T8, t8ToFun_applyMat8T8, t8ToFun_toT8] at h
        exact h
      · have h := vecEq8T8B_iff.mp hg2
        simp only [wGSM_gen2T8, t8ToFun_applyMat8T8, t8ToFun_toT8] at h
        exact h
    have himg : ∀ k : Fin 3, g₁ *ᵥ wGSM_gens k = g₂ *ᵥ wGSM_gens k := fun k => by
      calc g₁ *ᵥ wGSM_gens k = g₁ *ᵥ (M₁ *ᵥ wGSM_gens k) := by rw [hfix1 k]
        _ = (g₁ * M₁) *ᵥ wGSM_gens k := Matrix.mulVec_mulVec _ _ _
        _ = (g₂ * M₂) *ᵥ wGSM_gens k := by rw [hmul]
        _ = g₂ *ᵥ (M₂ *ᵥ wGSM_gens k) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = g₂ *ᵥ wGSM_gens k := by rw [hfix2 k]
    have hf_eq :
        (key8 (applyMat8 g₁ (wGSM_gens 0)),
         key8 (applyMat8 g₁ (wGSM_gens 1)),
         key8 (applyMat8 g₁ (wGSM_gens 2))) =
        (key8 (applyMat8 g₂ (wGSM_gens 0)),
         key8 (applyMat8 g₂ (wGSM_gens 1)),
         key8 (applyMat8 g₂ (wGSM_gens 2))) := by
      simp only [applyMat8_eq_mulVec, himg 0, himg 1, himg 2]
    have hg_eq : g₁ = g₂ := eq_of_nodup_map hgsm_nd hg1 hg2 hf_eq
    subst hg_eq
    obtain ⟨g', _, hg'inv⟩ := List.any_eq_true.mp (List.all_eq_true.mp hgsm_inv g₁ hg1)
    have hg'_mul : g' * g₁ = 1 := Physics.SpaceTime.Core.mat_eq_of_bool hg'inv
    have hM_eq : M₁ = M₂ := by
      calc M₁ = 1 * M₁ := (Matrix.one_mul _).symm
        _ = (g' * g₁) * M₁ := by rw [hg'_mul]
        _ = g' * (g₁ * M₁) := Matrix.mul_assoc _ _ _
        _ = g' * (g₁ * M₂) := by rw [hmul]
        _ = (g' * g₁) * M₂ := (Matrix.mul_assoc _ _ _).symm
        _ = M₂ := by rw [hg'_mul, Matrix.one_mul]
    exact ⟨rfl, hM_eq⟩
  have h1440_nogo :
      ∀ g ∈ wGSM_12, ∀ M ∈ wA4_120,
        (∀ r ∈ Physics.Particles.StandardModelBase.copyList3, (g * M) *ᵥ r ∈ Physics.Particles.StandardModelBase.copyList3) →
        ((∀ r ∈ Physics.Particles.StandardModelBase.copyList3,
            Physics.Particles.Z5Z6OrbifoldAndNelsonBarrCP.z6Grade ((g * M) *ᵥ r) =
              Physics.Particles.Z5Z6OrbifoldAndNelsonBarrCP.z6Grade r) ∨
         (∀ r ∈ Physics.Particles.StandardModelBase.copyList3,
            Physics.Particles.Z5Z6OrbifoldAndNelsonBarrCP.z6Grade ((g * M) *ᵥ r) =
              (-Physics.Particles.Z5Z6OrbifoldAndNelsonBarrCP.z6Grade r) % 6)) →
        (∃ a ∈ ([1, -1] : List ℤ), ∃ c : ℤ, ∀ r ∈ Physics.Particles.StandardModelBase.copyList3,
          wZ7Grade ((g * M) *ᵥ r) =
            (a * wZ7Grade r + c) % 7) →
        M = 1 := by
    intro g hg M hM hpres hz6 hw7
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hg
    have hg' := hgsm_inv
    obtain ⟨g', hg'_mem, hg'inv⟩ := List.any_eq_true.mp (List.all_eq_true.mp hg' (evalGSMWord w) hg)
    obtain ⟨w', _, rfl⟩ := List.mem_map.mp hg'_mem
    have hg'_mul : evalGSMWord w' * evalGSMWord w = 1 := Physics.SpaceTime.Core.mat_eq_of_bool hg'inv
    have hpresM : ∀ r ∈ Physics.Particles.StandardModelBase.copyList3, M *ᵥ r ∈ Physics.Particles.StandardModelBase.copyList3 := by
      intro r hr
      have hr' := hpres r hr
      have hc := (hgsm_all w' ((evalGSMWord w * M) *ᵥ r)).2.2.2.2.2.2.2 hr'
      rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hg'_mul, Matrix.one_mul] at hc
      exact hc
    have hz6M :
        (∀ r ∈ Physics.Particles.StandardModelBase.copyList3,
          Physics.Particles.Z5Z6OrbifoldAndNelsonBarrCP.z6Grade (M *ᵥ r) = Physics.Particles.Z5Z6OrbifoldAndNelsonBarrCP.z6Grade r) ∨
        (∀ r ∈ Physics.Particles.StandardModelBase.copyList3,
          Physics.Particles.Z5Z6OrbifoldAndNelsonBarrCP.z6Grade (M *ᵥ r) =
            (-Physics.Particles.Z5Z6OrbifoldAndNelsonBarrCP.z6Grade r) % 6) := by
      rcases hz6 with h | h
      · left; intro r hr
        have := h r hr
        rwa [← Matrix.mulVec_mulVec, (hgsm_all w (M *ᵥ r)).2.1] at this
      · right; intro r hr
        have := h r hr
        rwa [← Matrix.mulVec_mulVec, (hgsm_all w (M *ᵥ r)).2.1] at this
    have hw7M : ∃ a ∈ ([1, -1] : List ℤ), ∃ c : ℤ, ∀ r ∈ Physics.Particles.StandardModelBase.copyList3,
        wZ7Grade (M *ᵥ r) =
          (a * wZ7Grade r + c) % 7 := by
      rcases hw7 with ⟨a, ha, c, hc⟩
      refine ⟨a, ha, c, fun r hr => ?_⟩
      have := hc r hr
      rwa [← Matrix.mulVec_mulVec, (hgsm_all w (M *ᵥ r)).2.2.1] at this
    exact hA4_only_id M hM hpresM hz6M hw7M
  have hpres_ex : ∃ pres : List (Matrix (Fin 8) (Fin 8) ℤ),
      pres.length = 6 ∧ pres.Nodup ∧
      (∀ M ∈ pres, M ∈ wA4_120) ∧
      (∀ M ∈ wA4_120,
        M ∈ pres ↔ ∀ r ∈ Physics.Particles.StandardModelBase.copyList3, M *ᵥ r ∈ Physics.Particles.StandardModelBase.copyList3) := by
    refine ⟨wA4_120.filter (wA4_presCopy3T8B copy3Keys48),
      hpres6, hnd_A4.filter _, fun _ h => (List.mem_filter.mp h).1, fun M hM => ?_⟩
    simp only [List.mem_filter, hM, true_and]
    exact hpres_iff M hM
  exact ⟨⟨hlen, hnd_A4, h1_in_A4, hpres_ex⟩, hneg_all, hA4_only_id, hgsm_all,
    ⟨hgsm_len, hgsm_nd_self, hinj1440, h1440_nogo⟩⟩


/-! ## Part C: Irreducibility Confirmations (`CRY-026`, `CRY-205`, Remaining `put-in`, Zero Upgrades) -/

private def rowSumE8 (i : Fin 8) : ℤ := ∑ j : Fin 8, Ten.E8lit i j

private lemma aut_E8_deg_chk :
    ((List.finRange 8).all fun x => rowSumE8 x != -1 || x == 3) = true ∧
    ((List.finRange 8).all fun x =>
      Ten.E8lit 3 x != -1 || rowSumE8 x != 1 || x == 1) = true ∧
    ((List.finRange 8).all fun x => (List.finRange 8).all fun y =>
      Ten.E8lit 3 x != -1 || rowSumE8 x != 0 || Ten.E8lit x y != -1 || rowSumE8 y != 1 ||
        (x == 2 && y == 0)) = true ∧
    ((List.finRange 8).all fun x =>
      Ten.E8lit 3 x != -1 || x == 1 || x == 2 || x == 4) = true ∧
    ((List.finRange 8).all fun x =>
      Ten.E8lit 4 x != -1 || x == 3 || x == 5) = true ∧
    ((List.finRange 8).all fun x =>
      Ten.E8lit 5 x != -1 || x == 4 || x == 6) = true ∧
    ((List.finRange 8).all fun x =>
      Ten.E8lit 6 x != -1 || x == 5 || x == 7) = true := by
  decide +kernel

/-- **`|Aut(E_8 diagram)| = 1` (`CRY-026`, `put-in` irreducibility confirmation):**
Every permutation `p : Equiv.Perm (Fin 8)` preserving `E_8 = Ten.E8lit` is the identity `1`,
so `Aut(E_8)` is subsingleton (diagram automorphisms are trivial; `CRY-026` stays `put-in`). -/
theorem E8_diagram_aut_trivial :
    (∀ p : Equiv.Perm (Fin 8), (∀ i j : Fin 8, Ten.E8lit (p i) (p j) = Ten.E8lit i j) → p = 1) ∧
    Subsingleton {p : Equiv.Perm (Fin 8) // ∀ i j : Fin 8, E8 (p i) (p j) = E8 i j} := by
  have hmain : ∀ p : Equiv.Perm (Fin 8),
      (∀ i j : Fin 8, Ten.E8lit (p i) (p j) = Ten.E8lit i j) → p = 1 := by
    intro p hp
    have hrow : ∀ i : Fin 8, rowSumE8 (p i) = rowSumE8 i := by
      intro i
      unfold rowSumE8
      calc ∑ j : Fin 8, Ten.E8lit (p i) j
          = ∑ j : Fin 8, Ten.E8lit (p i) (p j) := (Equiv.sum_comp p fun j => Ten.E8lit (p i) j).symm
        _ = ∑ j : Fin 8, Ten.E8lit i j := Finset.sum_congr rfl fun j _ => hp i j
    rcases aut_E8_deg_chk with ⟨h3, h1, h20, h4, h5, h6, h7⟩
    have hp3 : p 3 = 3 := by
      have hc := List.all_eq_true.mp h3 (p 3) (List.mem_finRange _)
      have hs : rowSumE8 (p 3) = -1 := by rw [hrow 3]; decide
      simp only [Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at hc
      exact hc.resolve_left (fun h => h hs)
    have hp1 : p 1 = 1 := by
      have hc := List.all_eq_true.mp h1 (p 1) (List.mem_finRange _)
      have he : Ten.E8lit 3 (p 1) = -1 := by rw [← hp3, hp 3 1]; decide
      have hs : rowSumE8 (p 1) = 1 := by rw [hrow 1]; decide
      simp only [Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at hc
      rcases hc with (h | h) | h
      · exact False.elim (h he)
      · exact False.elim (h hs)
      · exact h
    have hp20 : p 2 = 2 ∧ p 0 = 0 := by
      have hc := List.all_eq_true.mp
        (List.all_eq_true.mp h20 (p 2) (List.mem_finRange _)) (p 0) (List.mem_finRange _)
      have he32 : Ten.E8lit 3 (p 2) = -1 := by rw [← hp3, hp 3 2]; decide
      have hs2 : rowSumE8 (p 2) = 0 := by rw [hrow 2]; decide
      have he20 : Ten.E8lit (p 2) (p 0) = -1 := by rw [hp 2 0]; decide
      have hs0 : rowSumE8 (p 0) = 1 := by rw [hrow 0]; decide
      simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hc
      rcases hc with (((h | h) | h) | h) | h
      · exact False.elim (h he32)
      · exact False.elim (h hs2)
      · exact False.elim (h he20)
      · exact False.elim (h hs0)
      · exact h
    have hp4 : p 4 = 4 := by
      have hc := List.all_eq_true.mp h4 (p 4) (List.mem_finRange _)
      have he : Ten.E8lit 3 (p 4) = -1 := by rw [← hp3, hp 3 4]; decide
      have hne1 : p 4 ≠ 1 := fun h => by
        rw [← hp1] at h; exact (by decide : (4 : Fin 8) ≠ 1) (p.injective h)
      have hne2 : p 4 ≠ 2 := fun h => by
        rw [← hp20.1] at h; exact (by decide : (4 : Fin 8) ≠ 2) (p.injective h)
      simp only [Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at hc
      rcases hc with ((h | h) | h) | h
      · exact False.elim (h he)
      · exact False.elim (hne1 h)
      · exact False.elim (hne2 h)
      · exact h
    have hp5 : p 5 = 5 := by
      have hc := List.all_eq_true.mp h5 (p 5) (List.mem_finRange _)
      have he : Ten.E8lit 4 (p 5) = -1 := by rw [← hp4, hp 4 5]; decide
      have hne3 : p 5 ≠ 3 := fun h => by
        rw [← hp3] at h; exact (by decide : (5 : Fin 8) ≠ 3) (p.injective h)
      simp only [Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at hc
      rcases hc with (h | h) | h
      · exact False.elim (h he)
      · exact False.elim (hne3 h)
      · exact h
    have hp6 : p 6 = 6 := by
      have hc := List.all_eq_true.mp h6 (p 6) (List.mem_finRange _)
      have he : Ten.E8lit 5 (p 6) = -1 := by rw [← hp5, hp 5 6]; decide
      have hne4 : p 6 ≠ 4 := fun h => by
        rw [← hp4] at h; exact (by decide : (6 : Fin 8) ≠ 4) (p.injective h)
      simp only [Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at hc
      rcases hc with (h | h) | h
      · exact False.elim (h he)
      · exact False.elim (hne4 h)
      · exact h
    have hp7 : p 7 = 7 := by
      have hc := List.all_eq_true.mp h7 (p 7) (List.mem_finRange _)
      have he : Ten.E8lit 6 (p 7) = -1 := by rw [← hp6, hp 6 7]; decide
      have hne5 : p 7 ≠ 5 := fun h => by
        rw [← hp5] at h; exact (by decide : (7 : Fin 8) ≠ 5) (p.injective h)
      simp only [Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at hc
      rcases hc with (h | h) | h
      · exact False.elim (h he)
      · exact False.elim (hne5 h)
      · exact h
    apply Equiv.Perm.ext
    intro i
    fin_cases i <;> simp only [Equiv.Perm.coe_one, id_eq]
    · exact hp20.2
    · exact hp1
    · exact hp20.1
    · exact hp3
    · exact hp4
    · exact hp5
    · exact hp6
    · exact hp7
  refine ⟨hmain, ⟨fun a b => ?_⟩⟩
  have ha : a.1 = 1 := hmain a.1 fun i j => by
    simpa [e8lit_eq_E8_loc] using a.2 i j
  have hb : b.1 = 1 := hmain b.1 fun i j => by
    simpa [e8lit_eq_E8_loc] using b.2 i j
  exact Subtype.ext (ha.trans hb.symm)

/-- **`Turn.Mt^15 = -I_8` Left-Handed vs Right-Handed `Z_2` Symmetry (`CRY-205`, `put-in`):**
The `15`th Coxeter half-turn `Turn.Mt ^ 15 = -1` (`Turn.Mt ^ 30 = 1`) negates every `E_8` vector
while preserving all `pair8` Cartan inner products, swapping `EdgeAxes.copy1` (`16`) bijectively
with `EdgeAxes.copyRoots (-1) 0 0` (`-16`); `CRY-205` stays `put-in`. -/
theorem E8_LH_RH_Z2_symmetry :
    Turn.Mt ^ 15 = -1 ∧ Turn.Mt ^ 30 = 1 ∧ orderOf Turn.Mt = 30 ∧
    (∀ v : Fin 8 → ℤ, (Turn.Mt ^ 15) *ᵥ v = -v ∧ Turn.step^[15] v = -v) ∧
    (∀ a b : Fin 8 → ℤ, WebMotion.pair8 (-a) (-b) = WebMotion.pair8 a b) ∧
    (∀ r ∈ EdgeAxes.copy1,
      (Turn.Mt ^ 15) *ᵥ r ∈ EdgeAxes.copyRoots (-1) 0 0 ∧
      (Turn.Mt ^ 15) *ᵥ r ∉ EdgeAxes.copy1) ∧
    (∀ r ∈ EdgeAxes.copyRoots (-1) 0 0, (Turn.Mt ^ 15) *ᵥ r ∈ EdgeAxes.copy1) := by
  have hpow15 : Turn.Mt ^ 15 = -1 := Turn.Mt_pow.2.2.2.2.2.1
  have hact : ∀ v : Fin 8 → ℤ, (Turn.Mt ^ 15) *ᵥ v = -v ∧ Turn.step^[15] v = -v := by
    intro v
    rw [Turn.iter_eq, hpow15, Matrix.neg_mulVec, Matrix.one_mulVec]
    exact ⟨rfl, rfl⟩
  have hpair : ∀ a b : Fin 8 → ℤ, WebMotion.pair8 (-a) (-b) = WebMotion.pair8 a b := by
    intro a b
    simp [WebMotion.pair8, Matrix.mulVec_neg]
  have hmem_copyRoots : ∀ {a b c : ℤ} {r : Fin 8 → ℤ},
      r ∈ EdgeAxes.copyRoots a b c ↔ IsRoot E8 r ∧ r 5 = a ∧ r 6 = b ∧ r 7 = c := by
    intro a b c r
    simp only [EdgeAxes.copyRoots, List.mem_filter, cert8.mem_rootList, decide_eq_true_eq]
  have he8_diag : ∀ i : Fin 8, E8 i i = 2 := by
    rw [← e8lit_eq_E8_loc]
    decide
  refine ⟨hpow15, Turn.Mt_pow.2.2.2.2.2.2, Turn.order_thirty, hact, hpair, ?_, ?_⟩
  · intro r hr
    rw [(hact r).1]
    obtain ⟨hroot, hr5, hr6, hr7⟩ := hmem_copyRoots.mp hr
    refine ⟨hmem_copyRoots.mpr ⟨IsRoot.neg he8_diag hroot, by simp [hr5], by simp [hr6], by simp [hr7]⟩,
      fun hbad => ?_⟩
    obtain ⟨_, h5_1, _, _⟩ := hmem_copyRoots.mp hbad
    simp [hr5] at h5_1
  · intro r hr
    rw [(hact r).1]
    obtain ⟨hroot, hr5, hr6, hr7⟩ := hmem_copyRoots.mp hr
    exact hmem_copyRoots.mpr ⟨IsRoot.neg he8_diag hroot, by simp [hr5], by simp [hr6], by simp [hr7]⟩


/-! ## Master Bundled Theorem & Axiom Verification -/

/-- **Gem #28 Master Theorem (`AtlasE8ToE12FormsAndThetaQCDNoGo_master`):**
Bundles all 10 `computed -> proven` Atlas `E_8`-to-`E_{12}` records (Part A: `CRY-265..268, 270..272,
275..277` + `CRY-262`), the `CRY-355` `theta_QCD` no-go pillars (Part B: discrete Vafa-Witten
uniqueness, Wilson-Dirac determinant positivity, `FCC12` parity involution, and `W(SU(5)')` /
`W(G_SM) x W(SU(5)')` Nelson-Barr no-go, keeping `CRY-355` honestly OPEN), and the two `put-in`
irreducibility confirmations (Part C: `CRY-026` diagram rigidity and `CRY-205` `Z_2` chirality swap). -/
theorem AtlasE8ToE12FormsAndThetaQCDNoGo_master :
    -- Part A1 (`CRY-265`): M10 frame-0 counts, Lehmer tight bracket, W8 radii & 15 root kinds
    (((Physics.Particles.StandardModelBase.e8Roots.map (fun r => Ten.level ((WebMotion.M10 ^ 1) *ᵥ WebMotion.ofWeb r 0 0))).countP (· = 0) = 126 ∧
      (Physics.Particles.StandardModelBase.e8Roots.map (fun r => Ten.level ((WebMotion.M10 ^ 30) *ᵥ WebMotion.ofWeb r 0 0))).countP (· = 0) = 0) ∧
     (∃ lam : ℝ, (117628 : ℝ) / 100000 < lam ∧ lam < (117629 : ℝ) / 100000 ∧
       Physics.Gravity.E10KasnerBilliard.P_Lehmer lam = 0) ∧
     ((Physics.Particles.StandardModelBase.e8Roots.map kindTuple15).dedup.length = 15 ∧
      ∀ v : Fin 10 → ℤ, Ten.level v = 0 →
        projSharesW8 (Ten.xpart ((WebMotion.M_dayStep ^ 30) *ᵥ v)) = projSharesW8 (Ten.xpart v))) ∧
    -- Part A2 (`CRY-266`): webSpeedSq trichotomy, 240 splits, equal-mass floor, Fibonacci boost, M2=8 3-family invariant separation
    ((∀ u v : Fin 10 → ℤ, Ten.nrm u < 0 → Ten.form u v ≠ 0 →
        (IsRoot Ten.C10 v → 1 < webSpeedSq u v) ∧
        (Ten.nrm v = 0 → webSpeedSq u v = 1) ∧
        (Ten.nrm v < 0 → webSpeedSq u v < 1)) ∧
     (∀ a ∈ Physics.Particles.StandardModelBase.e8Roots,
       WebMotion.ofWeb 0 1 1 = WebMotion.ofWeb a 0 1 + WebMotion.ofWeb (-a) 1 0 ∧
       IsRoot Ten.C10 (WebMotion.ofWeb a 0 1) ∧ IsRoot Ten.C10 (WebMotion.ofWeb (-a) 1 0)) ∧
     (∀ (u v : Fin 10 → ℤ) (M2 : ℤ),
       0 < M2 → Ten.nrm u = -M2 → Ten.nrm v = -M2 → 0 < Ten.level u → 0 < Ten.level v → u ≠ v →
       M2 + 1 ≤ -Ten.form u v) ∧
     (let r1 := WebMotion.ofWeb Physics.E8.Storeys.θ 0 1
      let r2 := WebMotion.ofWeb (-Physics.E8.Storeys.θ) 1 0
      let step := fun v => refl10 r1 (refl10 r2 v)
      ([0, 1, 2, 3, 4] : List ℕ).map (fun k =>
        let vk := step^[k] (WebMotion.ofWeb 0 1 1)
        (Ten.level vk, Ten.frame vk)) = [(1, 1), (2, 5), (13, 34), (89, 233), (610, 1597)]) ∧
     (gcdCoords10 (WebMotion.ofWeb 0 1 4) = 1 ∧ gcdCoords10 (WebMotion.ofWeb x_h2 2 3) = 1 ∧
      gcdCoords10 (WebMotion.ofWeb 0 2 2) = 2 ∧
      (orthNorm2Set (WebMotion.ofWeb 0 1 4)).ncard = 240 ∧
      (orthNorm2Set (WebMotion.ofWeb x_h2 2 3)).ncard = 112 ∧
      (orthNorm2Set (WebMotion.ofWeb 0 2 2)).ncard = 242)) ∧
    -- Part A3 & A4 (`CRY-267`, `CRY-268`): round a place, 10th mirror swap, leave-one-out dets, blind counts
    ((∀ x : Fin 8 → ℤ, Ten.mirror 9 (PlaceIsARoot.place x) = WebMotion.ofWeb x (Ten.q8 x / 2 - 1) 1) ∧
     (∀ x y : Fin 8 → ℤ, Ten.nrm (PlaceIsARoot.place x - PlaceIsARoot.place y) = Ten.q8 (x - y)) ∧
     (∀ skip : Fin 10, (Ten.C10.submatrix skip.succAbove skip.succAbove).det =
       (![4, 10, 18, 42, 30, 20, 12, 6, 2, 0] : Fin 10 → ℤ) skip) ∧
     (∀ n : ℕ, n ≤ 8 → (Roof.Blind n).ncard = [240, 126, 60, 30, 20, 12, 6, 2, 0].getD n 0)) ∧
    -- Part A5 & A6 (`CRY-270`, `CRY-271`): levels 2/3 & W8 quantum projectors / 30-step energy
    (((Physics.Particles.StandardModelBase.e8Roots.filter fun r => decide (r 7 = 1)).length = 56 ∧
      (∀ i : Fin 9, Ten.q8 (level3Nine i) = 8) ∧ (∑ i : Fin 9, level3Nine i) = 0 ∧
      ∀ r ∈ Physics.Particles.StandardModelBase.e8Roots, WebMotion.pair8 r TitsShift.kMatter % 2 = r 5 % 2) ∧
     (W8 ^ 30 = 1 ∧ W8.charpoly = (X - 1) * (X + 1) * (X ^ 2 + X + 1) * (X ^ 4 + X ^ 3 + X ^ 2 + X + 1) ∧
      ∀ r ∈ Physics.Particles.StandardModelBase.e8Roots,
        let sh := projSharesW8 r
        ((∑ t : Fin 30, ((((W8 ^ t.val) *ᵥ r) 7 : ℤ) : ℚ) ^ 2) =
          2 * sh.1 + 30 * sh.2.1 + 20 * sh.2.2.1 + 12 * sh.2.2.2))) ∧
    -- Part A7 (`CRY-272`): 2,160 norm-4 E8 vectors & M2 = 4, 6 orthogonal counts
    (e8Norm4List.length = 2160 ∧ (∀ y : Fin 8 → ℤ, Ten.q8 y = 4 ↔ y ∈ e8Norm4List) ∧
     (orthNorm2Set (WebMotion.ofWeb 0 1 2)).ncard = 240 ∧
     (orthNorm2Set (WebMotion.ofWeb x_h2 2 2)).ncard = 144 ∧
     (orthNorm2Set (WebMotion.ofWeb 0 1 3)).ncard = 240 ∧
     (orthNorm2Set (WebMotion.ofWeb Physics.E8.Storeys.θ 2 2)).ncard = 132) ∧
    -- Part A8, A9, A10 (`CRY-275`, `CRY-276`, `CRY-277`, `CRY-262`)
    (((∀ n ∈ ([3, 4, 5, 6, 7] : List ℕ), ∀ r ∈ Physics.Particles.StandardModelBase.e8Roots,
        0 < ∑ i : Fin 8, r i → Roof.BlindCond n r → r 0 = 0 ∨ r 0 = 2) ∧
      IsRoot E8 ![1, 1, 2, 2, 1, 0, 0, 0] ∧
      (([0, 1, 2, 3] : List ℤ).map (fun k => Physics.Particles.StandardModelBase.e8Roots.countP fun r => r 5 % 4 = k) =
        [52, 64, 60, 64])) ∧
     ((PocketLadder.cartanCN 12).det = -3 ∧ (∀ k : Fin 2 → ℤ, MirrorLadder.qA 2 k ≠ 4) ∧
      ∀ y : Fin 10 → ℤ, ∀ k : Fin 2 → ℤ,
        E10126AndE11E12GravityLine.nrmE 12 (toE12 y k) = MirrorLadder.nrmExt 2 y k) ∧
     (M_T11.charpoly = (X + 1) * (X ^ 10 - X ^ 7 - X ^ 5 - X ^ 3 + 1) ∧
      (∃ lam11 : ℝ, (123039 : ℝ) / 100000 < lam11 ∧ lam11 < (123040 : ℝ) / 100000 ∧
        P11_char lam11 = 0) ∧
      D10.charpoly = (X - 1) ^ 7 * (X + 1) * (X ^ 2 - C 17 * X + 1) ∧
      (∀ n : ℕ, ∃ z : Fin 11 → ℤ, (M_T11 ^ n) *ᵥ v11_coset = v11_coset + 2 • z) ∧
      (∀ (k : Fin 11) (v : Fin 11 → ℤ),
        E10126AndE11E12GravityLine.sE 11 k (-v) = -E10126AndE11E12GravityLine.sE 11 k v))) ∧
    -- Part B (`CRY-355`, OPEN): Vafa-Witten uniqueness, Wilson-Dirac det > 0, FCC12 parity, W(SU(5)') & W(G_SM)xW(SU(5)') no-go
    ((∀ {N : ℕ} (w : Fin N → ℝ) (Q : Fin N → ℤ), (∀ i, 0 ≤ w i) →
        (Finset.univ.filter (fun i => 0 < w i)).gcd (fun i => (Q i).natAbs) = 1 →
        ∀ θ ∈ Set.Ioc (-Real.pi) Real.pi, θ ≠ 0 →
          discVafaWittenZ w Q θ < discVafaWittenZ w Q 0) ∧
     (∀ {n : ℕ} (D Gamma5 : Matrix (Fin n) (Fin n) ℂ),
        Gamma5 * Gamma5 = 1 → Gamma5 * D * Gamma5 = Dᴴ →
        (∀ v : Fin n → ℂ, 0 ≤ (star v ⬝ᵥ ((D + Dᴴ) *ᵥ v)).re) →
        ∀ {m : ℝ}, 0 < m → (D + (m : ℂ) • 1).det.im = 0 ∧ 0 < (D + (m : ℂ) • 1).det.re) ∧
     (fccBasis3D.det = -2 ∧ (-fccBasis3D).det = 2 ∧
      ∀ e : Fin 12, fccParity12 (fccParity12 e) = e) ∧
     (∃ pres : List (Matrix (Fin 8) (Fin 8) ℤ), pres.length = 6 ∧ pres.Nodup ∧
        (∀ M ∈ pres, M ∈ wA4_120) ∧
        (∀ M ∈ wA4_120,
          M ∈ pres ↔ ∀ r ∈ Physics.Particles.StandardModelBase.copyList3, M *ᵥ r ∈ Physics.Particles.StandardModelBase.copyList3)) ∧
     (wGSM_12.length = 12 ∧ wGSM_12.Nodup ∧
      ∀ g ∈ wGSM_12, ∀ M ∈ wA4_120,
        (∀ r ∈ Physics.Particles.StandardModelBase.copyList3, (g * M) *ᵥ r ∈ Physics.Particles.StandardModelBase.copyList3) →
        ((∀ r ∈ Physics.Particles.StandardModelBase.copyList3,
            Physics.Particles.Z5Z6OrbifoldAndNelsonBarrCP.z6Grade ((g * M) *ᵥ r) =
              Physics.Particles.Z5Z6OrbifoldAndNelsonBarrCP.z6Grade r) ∨
         (∀ r ∈ Physics.Particles.StandardModelBase.copyList3,
            Physics.Particles.Z5Z6OrbifoldAndNelsonBarrCP.z6Grade ((g * M) *ᵥ r) =
              (-Physics.Particles.Z5Z6OrbifoldAndNelsonBarrCP.z6Grade r) % 6)) →
        (∃ a ∈ ([1, -1] : List ℤ), ∃ c : ℤ, ∀ r ∈ Physics.Particles.StandardModelBase.copyList3,
          wZ7Grade ((g * M) *ᵥ r) =
            (a * wZ7Grade r + c) % 7) →
        M = 1)) ∧
    -- Part C (`CRY-026`, `CRY-205`, remaining `put-in`, zero upgrades)
    ((∀ p : Equiv.Perm (Fin 8), (∀ i j : Fin 8, Ten.E8lit (p i) (p j) = Ten.E8lit i j) → p = 1) ∧
     Turn.Mt ^ 15 = -1 ∧ Turn.Mt ^ 30 = 1 ∧ orderOf Turn.Mt = 30) := by
  rcases M10_frame0_level_counts with ⟨_, ⟨_, hM10_1, _⟩, _, _, _, ⟨_, hM10_30, _⟩⟩
  rcases E10_lehmer_tight_bracket with ⟨_, _, hLehmer⟩
  rcases CRY265_W8_radii_and_15_kinds with ⟨_, hW8_sh, hW8_15⟩
  rcases shift_stretch_and_fibonacci_boost with ⟨_, _, _, _, hFib⟩
  rcases M2_8_three_families with ⟨_, _, _, hg1, hg2, hg3, ho1, ho2, ho3, _⟩
  rcases CRY267_round_a_place with ⟨_, hplace_diff, _, hplace_mir, _, _⟩
  rcases CRY268_tenth_mirror_stack_and_focus with ⟨_, hC10_sub, _, hBlind⟩
  rcases CRY270_levels_two_and_three with ⟨_, _, _, h56, _, hkm, ⟨h9q, h9s, _⟩⟩
  rcases CRY271_quantum_side_W8_projectors with ⟨_, _, ⟨_, _, hW8_30, _, hW8_char, _⟩, _, hW8_en⟩
  rcases e8Norm4List_complete with ⟨hn4_len, _, hn4_iff⟩
  rcases CRY272_inside_vectors with ⟨_, _, ⟨h240a, h144, h240b, h132⟩, _, _⟩
  rcases CRY275_storey_mirrors_and_glue with ⟨_, _, hbr, ⟨hbeta, _⟩, ⟨_, _, h4b, _, _⟩, _⟩
  rcases CRY276_twelve_nodes with ⟨h12_det, hq4, _, hs12, _⟩
  rcases CRY277_T11_D10_and_CRY262 with
    ⟨⟨_, _, _, _, hT11c, _, _, _, _, _, _, _, hlam11⟩, ⟨_, hD10c, _, _, _⟩, _, hcoset, ⟨hneg_sE, _⟩⟩
  rcases fcc12_parity_involution with ⟨hfcc_inv, _, _, _, hfcc_d1, hfcc_d2⟩
  rcases W_SU5p_no_Z6xZ7_nelson_barr_involution with ⟨⟨_, _, _, hpres⟩, _, _, _, ⟨hgsm_len, hgsm_nd, _, h1440⟩⟩
  refine ⟨⟨⟨hM10_1, hM10_30⟩, hLehmer, ⟨hW8_15, hW8_sh⟩⟩,
    ⟨fun u v hu hf => webSpeedSq_trichotomy u v hu hf,
     smallest_body_240_splits.1,
     fun u v M2 hM hu hv hLu hLv hne => (equal_mass_least_speed_floor.1 u v M2 hM hu hv hLu hLv hne).1,
     hFib, ⟨hg1, hg2, hg3, ho1, ho2, ho3⟩⟩,
    ⟨hplace_mir, fun x y => (hplace_diff x y).1, hC10_sub, fun n hn => (hBlind n hn).1⟩,
    ⟨⟨h56, h9q, h9s, hkm⟩, ⟨hW8_30, hW8_char, hW8_en⟩⟩,
    ⟨hn4_len, hn4_iff, h240a, h144, h240b, h132⟩,
    ⟨⟨hbr, hbeta, h4b⟩, ⟨h12_det, hq4, fun y k => (hs12 y k).1⟩,
     ⟨hT11c, hlam11, hD10c, hcoset, hneg_sE⟩⟩,
    ⟨fun {N} w Q hw hgcd θ hθ hne => ((discrete_vafa_witten_unique_theta_zero w Q hw).2.2.1 hgcd θ hθ hne).1,
     fun {n} D Gamma5 hsq hh hpsd {m} hm => wilson_dirac_det_pos D Gamma5 hsq hh hpsd hm,
     ⟨hfcc_d1, hfcc_d2, hfcc_inv⟩, hpres, ⟨hgsm_len, hgsm_nd, h1440⟩⟩,
    ⟨E8_diagram_aut_trivial.1, E8_LH_RH_Z2_symmetry.1, E8_LH_RH_Z2_symmetry.2.1,
      E8_LH_RH_Z2_symmetry.2.2.1⟩⟩


/-! ## Axiom Verification -/

#print axioms M10_frame0_level_counts
#print axioms E10_lehmer_tight_bracket
#print axioms CRY265_W8_radii_and_15_kinds
#print axioms webSpeedSq_trichotomy
#print axioms smallest_body_240_splits
#print axioms equal_mass_least_speed_floor
#print axioms shift_stretch_and_fibonacci_boost
#print axioms M2_8_three_families
#print axioms CRY267_round_a_place
#print axioms CRY268_tenth_mirror_stack_and_focus
#print axioms CRY270_levels_two_and_three
#print axioms CRY271_quantum_side_W8_projectors
#print axioms e8Norm4List_complete
#print axioms CRY272_inside_vectors
#print axioms CRY275_storey_mirrors_and_glue
#print axioms CRY276_twelve_nodes
#print axioms CRY277_T11_D10_and_CRY262
#print axioms discrete_vafa_witten_unique_theta_zero
#print axioms wilson_dirac_det_pos
#print axioms fcc12_parity_involution
#print axioms W_SU5p_no_Z6xZ7_nelson_barr_involution
#print axioms E8_diagram_aut_trivial
#print axioms E8_LH_RH_Z2_symmetry
#print axioms AtlasE8ToE12FormsAndThetaQCDNoGo_master

end Physics.Billiard.AtlasE8ToE12FormsAndThetaQCDNoGo
