import Physics.Billiard.Spinor32AndEuler
import Mathlib

/-!
# Exact `16D` `Cl(8)` inside `<Weil16.hatT 0..7>` (`Gamma_0...Gamma_7 = PF16`), `32D` `E_{10}` chiral walk order-`31` / order-`24` & irrational Dirac slopes `(+-1 +- 4*sqrt(2))/31`, rigid `O(9, 1)` zero-tidal `D_{10}` theorem, and exact rational DeWitt-Kasner isometry

**Records:** CRY-381, CRY-387, CRY-392
**Shows:**
- §1 Exact `16D` `Cl(8)` inside `<hatT 0..7>` with `prod = PF16` (`CRY-386`): `gamma8_symm_clifford_and_PF16`.
- §2 Exact `32D` `E_{10}` sole mixers, bipartite half-step orders, universal order-`31` chiral gradings, exact `Q0` Dirac slopes, and exact order-`24` `U5c(pi/4)` (`CRY-385`): `E10_sole_mixers_Z32_PF32_ZP32`, `UF10_UG10_UD10_halfsteps_exact_orders`, `UD10_chiral_gradings_exact_order_31`, `UD10_Q0_dirac_slopes_exact`,.
- §3 Exact `E_{10}` bare `D_{10}` zero-tidal isometry, `D_{10}(e_f) = e_L`, and exact rational DeWitt-Kasner + Lehmer identity (`run 1579`): `MD10_exact_isometry_no_tidal_and_ef_eq_eL`, `E10_DeWitt_Kasner_isometry_and_lehmer_poly`.
**Does not show:**
- Textbook vs model's own.**
- Textbook: `Cl(8)` symmetric Clifford algebra, orthogonal isometry preservation of inner products, finite-order unitary projectors `Q_0 = (1/31) sum U^m`, and `10+1` DeWitt metric `G_{AB} = delta_{AB} - 1`.
- model's own: explicit integer monomials `gamma8 0..7` inside `<Weil16.hatT 0..7>` with `gamma8 0 * ...
**Rests on:** none (mathematics only)
-/

namespace Physics.Billiard.ChiralCliffordAndKasner

open Matrix Physics.Billiard.PocketLadder Physics.Stack.Weil16 Physics.Billiard.Spinor32AndEuler

/-! ## §1 Exact `16D` `Cl(8)` Monomials Inside `<Weil16.hatT 0..7>` (`CRY-386`) -/

/-- The `8` explicit symmetric `16 x 16` integer Clifford matrices `Gamma_0..Gamma_7` built directly
as monomials in `Weil16.hatT 0..7` (`sims/run1578`). -/
def gamma8 : Fin 8 → Matrix (Fin 16) (Fin 16) ℤ
  | ⟨0, _⟩ => hatT 0 * hatT 5
  | ⟨1, _⟩ => hatT 2 * hatT 5
  | ⟨2, _⟩ => hatT 0 * hatT 2 * hatT 5
  | ⟨3, _⟩ => hatT 1 * hatT 5 * hatT 6
  | ⟨4, _⟩ => hatT 4 * hatT 5 * hatT 7
  | ⟨5, _⟩ => hatT 0 * hatT 3 * hatT 4 * hatT 5
  | ⟨6, _⟩ => hatT 1 * hatT 5 * hatT 6 * hatT 7
  | ⟨7, _⟩ => hatT 0 * hatT 0 * hatT 0 * hatT 1 * hatT 3 * hatT 5 * hatT 4

private def dotRow : List ℤ → List ℤ → ℤ
  | a :: as, b :: bs => a * b + dotRow as bs
  | _, _ => 0

private def transposeN (n : ℕ) (B : List (List ℤ)) : List (List ℤ) :=
  (List.finRange n).map fun j => (List.finRange n).map fun i => (B.getD i.val []).getD j.val 0

private def mulListFast (n : ℕ) (A B : List (List ℤ)) : List (List ℤ) :=
  let BT := transposeN n B
  A.map fun rowA => BT.map fun colB => dotRow rowA colB

private def toMat16Z (L : List (List ℤ)) : Matrix (Fin 16) (Fin 16) ℤ :=
  Matrix.of fun i j => (L.getD i.val []).getD j.val 0

private def mat16ToList (M : Matrix (Fin 16) (Fin 16) ℤ) : List (List ℤ) :=
  (List.finRange 16).map fun i => (List.finRange 16).map fun j => M i j

private lemma dotRow_eq_sum {n : ℕ} (r c : List ℤ) (hr : r.length = n) (hc : c.length = n) :
    dotRow r c = ∑ k : Fin n, r.getD k.val 0 * c.getD k.val 0 := by
  induction n generalizing r c with
  | zero =>
      cases r with
      | nil => cases c with
        | nil => simp [dotRow]
        | cons _ _ => simp at hc
      | cons _ _ => simp at hr
  | succ m ih =>
      cases r with
      | nil => simp at hr
      | cons a as =>
          cases c with
          | nil => simp at hc
          | cons b bs =>
              simp only [List.length_cons, Nat.succ.injEq] at hr hc
              rw [dotRow, ih as bs hr hc, Fin.sum_univ_succ]
              simp [List.getD_eq_getElem?_getD]

private lemma toMat16Z_mat16ToList (M : Matrix (Fin 16) (Fin 16) ℤ) :
    toMat16Z (mat16ToList M) = M := by
  ext i j
  simp [toMat16Z, mat16ToList, List.getD_eq_getElem?_getD]

private lemma toMat16Z_mulListFast (A B : List (List ℤ))
    (hAlen : A.length = 16) (hArows : ∀ r ∈ A, r.length = 16) :
    toMat16Z (mulListFast 16 A B) = toMat16Z A * toMat16Z B := by
  ext i j
  have hiA : i.val < A.length := by omega
  have hjFR : j.val < (List.finRange 16).length := by simp
  have hrowLen : (A[i.val]'hiA).length = 16 := hArows _ (List.getElem_mem hiA)
  have hcolLen : ((transposeN 16 B)[j.val]'(by simp [transposeN])).length = 16 := by simp [transposeN]
  have hrow : ((mulListFast 16 A B).getD i.val []).getD j.val 0 =
      dotRow (A[i.val]'hiA) ((transposeN 16 B)[j.val]'(by simp [transposeN])) := by
    simp only [mulListFast, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hiA, Option.map_some, Option.getD_some,
      List.getElem?_eq_getElem (show j.val < (transposeN 16 B).length by simp [transposeN])]
  rw [toMat16Z, Matrix.of_apply, hrow, dotRow_eq_sum _ _ hrowLen hcolLen]
  simp only [Matrix.mul_apply, toMat16Z, Matrix.of_apply, transposeN,
    List.getElem_map, List.getElem_finRange]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiA]

private def hatT16L (k : Fin 9) : List (List ℤ) := hatTL k

private def gamma8L : Fin 8 → List (List ℤ)
  | ⟨0, _⟩ => mulListFast 16 (hatT16L 0) (hatT16L 5)
  | ⟨1, _⟩ => mulListFast 16 (hatT16L 2) (hatT16L 5)
  | ⟨2, _⟩ => mulListFast 16 (mulListFast 16 (hatT16L 0) (hatT16L 2)) (hatT16L 5)
  | ⟨3, _⟩ => mulListFast 16 (mulListFast 16 (hatT16L 1) (hatT16L 5)) (hatT16L 6)
  | ⟨4, _⟩ => mulListFast 16 (mulListFast 16 (hatT16L 4) (hatT16L 5)) (hatT16L 7)
  | ⟨5, _⟩ => mulListFast 16 (mulListFast 16 (mulListFast 16 (hatT16L 0) (hatT16L 3)) (hatT16L 4)) (hatT16L 5)
  | ⟨6, _⟩ => mulListFast 16 (mulListFast 16 (mulListFast 16 (hatT16L 1) (hatT16L 5)) (hatT16L 6)) (hatT16L 7)
  | ⟨7, _⟩ => mulListFast 16 (mulListFast 16 (mulListFast 16 (mulListFast 16 (mulListFast 16 (mulListFast 16 (hatT16L 0) (hatT16L 0)) (hatT16L 0)) (hatT16L 1)) (hatT16L 3)) (hatT16L 5)) (hatT16L 4)

private lemma mulListFast16_shape (A B : List (List ℤ)) (hA : A.length = 16) :
    (mulListFast 16 A B).length = 16 ∧ ∀ r ∈ mulListFast 16 A B, r.length = 16 := by
  constructor
  · simp [mulListFast, hA]
  · intro r hr
    simp only [mulListFast, List.mem_map] at hr
    rcases hr with ⟨_, _, rfl⟩
    simp [transposeN]

private lemma hatT16L_shape (k : Fin 9) :
    (hatT16L k).length = 16 ∧ ∀ r ∈ hatT16L k, r.length = 16 := by
  have hall : (List.finRange 9).all (fun m => ((hatTL m).length == 16) && (hatTL m).all (fun r => r.length == 16)) = true := by
    decide +kernel
  rw [List.all_eq_true] at hall
  have hk := hall k (List.mem_finRange k)
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hk
  exact hk

private lemma toMat16Z_hatTL (k : Fin 9) : toMat16Z (hatT16L k) = hatT k := by
  have h : toMat16 (hatTL k) = hatT k := toMat16_hatTL k
  rw [← h]
  ext i j
  simp [toMat16Z, toMat16, hatT16L]

private lemma toMat16Z_gamma8L (a : Fin 8) : toMat16Z (gamma8L a) = gamma8 a := by
  have h0 := hatT16L_shape
  have hm := mulListFast16_shape
  have ht : ∀ k : Fin 9, toMat16Z (hatT16L k) = hatT k := toMat16Z_hatTL
  fin_cases a
  · simp only [gamma8L, gamma8]; rw [toMat16Z_mulListFast _ _ (h0 0).1 (h0 0).2]; simp only [ht]
  · simp only [gamma8L, gamma8]; rw [toMat16Z_mulListFast _ _ (h0 2).1 (h0 2).2]; simp only [ht]
  · simp only [gamma8L, gamma8]
    have s1 := hm _ (hatT16L 2) (h0 0).1
    rw [toMat16Z_mulListFast _ _ s1.1 s1.2, toMat16Z_mulListFast _ _ (h0 0).1 (h0 0).2]; simp only [ht]
  · simp only [gamma8L, gamma8]
    have s1 := hm _ (hatT16L 5) (h0 1).1
    rw [toMat16Z_mulListFast _ _ s1.1 s1.2, toMat16Z_mulListFast _ _ (h0 1).1 (h0 1).2]; simp only [ht]
  · simp only [gamma8L, gamma8]
    have s1 := hm _ (hatT16L 5) (h0 4).1
    rw [toMat16Z_mulListFast _ _ s1.1 s1.2, toMat16Z_mulListFast _ _ (h0 4).1 (h0 4).2]; simp only [ht]
  · simp only [gamma8L, gamma8]
    have s1 := hm _ (hatT16L 3) (h0 0).1
    have s2 := hm _ (hatT16L 4) s1.1
    rw [toMat16Z_mulListFast _ _ s2.1 s2.2, toMat16Z_mulListFast _ _ s1.1 s1.2,
        toMat16Z_mulListFast _ _ (h0 0).1 (h0 0).2]; simp only [ht]
  · simp only [gamma8L, gamma8]
    have s1 := hm _ (hatT16L 5) (h0 1).1
    have s2 := hm _ (hatT16L 6) s1.1
    rw [toMat16Z_mulListFast _ _ s2.1 s2.2, toMat16Z_mulListFast _ _ s1.1 s1.2,
        toMat16Z_mulListFast _ _ (h0 1).1 (h0 1).2]; simp only [ht]
  · simp only [gamma8L, gamma8]
    have s1 := hm _ (hatT16L 0) (h0 0).1
    have s2 := hm _ (hatT16L 0) s1.1
    have s3 := hm _ (hatT16L 1) s2.1
    have s4 := hm _ (hatT16L 3) s3.1
    have s5 := hm _ (hatT16L 5) s4.1
    rw [toMat16Z_mulListFast _ _ s5.1 s5.2, toMat16Z_mulListFast _ _ s4.1 s4.2,
        toMat16Z_mulListFast _ _ s3.1 s3.2, toMat16Z_mulListFast _ _ s2.1 s2.2,
        toMat16Z_mulListFast _ _ s1.1 s1.2, toMat16Z_mulListFast _ _ (h0 0).1 (h0 0).2]; simp only [ht]

private def g8Lit0 : List (List ℤ) := [
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1],
    [0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0],
    [0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0],
    [0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0],
    [0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0],
    [0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0],
    [0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0],
    [1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  ]
private def g8Lit1 : List (List ℤ) := [
    [0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0],
    [0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0]
  ]
private def g8Lit2 : List (List ℤ) := [
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  ]
private def g8Lit3 : List (List ℤ) := [
    [0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0],
    [0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1],
    [0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0],
    [0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0],
    [-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0],
    [0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0]
  ]
private def g8Lit4 : List (List ℤ) := [
    [0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0],
    [0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0]
  ]
private def g8Lit5 : List (List ℤ) := [
    [0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0],
    [0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0],
    [0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0],
    [0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0]
  ]
private def g8Lit6 : List (List ℤ) := [
    [0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1],
    [1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0]
  ]
private def g8Lit7 : List (List ℤ) := [
    [0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1],
    [0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0],
    [0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0],
    [-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0]
  ]

private def g8Lit : Fin 8 → List (List ℤ)
  | ⟨0, _⟩ => g8Lit0 | ⟨1, _⟩ => g8Lit1 | ⟨2, _⟩ => g8Lit2 | ⟨3, _⟩ => g8Lit3
  | ⟨4, _⟩ => g8Lit4 | ⟨5, _⟩ => g8Lit5 | ⟨6, _⟩ => g8Lit6 | ⟨7, _⟩ => g8Lit7

private def PF16L : List (List ℤ) :=
  (List.finRange 16).map fun i => (List.finRange 16).map fun j => if i = j then (if i.val < 8 then 1 else -1) else 0

private def addList16 (A B : List (List ℤ)) : List (List ℤ) :=
  List.zipWith (List.zipWith (· + ·)) A B

private def negList16 (A : List (List ℤ)) : List (List ℤ) :=
  A.map fun row => row.map fun x => -x

private def matId16Z2 : List (List ℤ) :=
  (List.finRange 16).map fun i => (List.finRange 16).map fun j => if i = j then 2 else 0

private def zeroMat16 : List (List ℤ) :=
  (List.finRange 16).map fun _ => (List.finRange 16).map fun _ => (0 : ℤ)

private lemma gamma8L_eq_g8Lit (a : Fin 8) : gamma8L a = g8Lit a := by
  fin_cases a <;> decide +kernel

private lemma toMat16Z_g8Lit (a : Fin 8) : toMat16Z (g8Lit a) = gamma8 a := by
  rw [← gamma8L_eq_g8Lit a, toMat16Z_gamma8L a]

private lemma g8Lit_shape (a : Fin 8) :
    (g8Lit a).length = 16 ∧ ∀ r ∈ g8Lit a, r.length = 16 := by
  have hall : (List.finRange 8).all (fun k => ((g8Lit k).length == 16) && (g8Lit k).all (fun r => r.length == 16)) = true := by
    decide +kernel
  rw [List.all_eq_true] at hall
  have hk := hall a (List.mem_finRange a)
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hk
  exact hk

private lemma toMat16Z_PF16L : toMat16Z PF16L = PF16 := by
  have hchk : PF16L = mat16ToList PF16 := by decide +kernel
  rw [hchk, toMat16Z_mat16ToList]

private lemma PF16L_shape : PF16L.length = 16 ∧ ∀ r ∈ PF16L, r.length = 16 := by
  constructor
  · simp [PF16L]
  · intro r hr; simp only [PF16L, List.mem_map] at hr; rcases hr with ⟨_, _, rfl⟩; simp

private lemma toMat16Z_transposeN (A : List (List ℤ)) :
    toMat16Z (transposeN 16 A) = (toMat16Z A)ᵀ := by
  ext i j
  simp [toMat16Z, transposeN, List.getD_eq_getElem?_getD]

private lemma toMat16Z_addList16 (A B : List (List ℤ))
    (hAl : A.length = 16) (hAr : ∀ r ∈ A, r.length = 16)
    (hBl : B.length = 16) (hBr : ∀ r ∈ B, r.length = 16) :
    toMat16Z (addList16 A B) = toMat16Z A + toMat16Z B := by
  ext i j
  have hiA : i.val < A.length := by omega
  have hiB : i.val < B.length := by omega
  have hiZ : i.val < (addList16 A B).length := by simp [addList16, hAl, hBl]
  have hjA : j.val < (A[i.val]'hiA).length := by have := hAr _ (List.getElem_mem hiA); omega
  have hjB : j.val < (B[i.val]'hiB).length := by have := hBr _ (List.getElem_mem hiB); omega
  have hrow : (addList16 A B)[i.val]'hiZ = List.zipWith (· + ·) (A[i.val]'hiA) (B[i.val]'hiB) := by
    simp [addList16]
  have hjZ : j.val < ((addList16 A B)[i.val]'hiZ).length := by rw [hrow]; simp; omega
  simp only [toMat16Z, Matrix.of_apply, Matrix.add_apply, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hiZ, List.getElem?_eq_getElem hjZ, Option.getD_some,
    List.getElem?_eq_getElem hiA, List.getElem?_eq_getElem hiB,
    List.getElem?_eq_getElem hjA, List.getElem?_eq_getElem hjB]
  simp [hrow]

private lemma toMat16Z_negList16 (A : List (List ℤ))
    (hAl : A.length = 16) (hAr : ∀ r ∈ A, r.length = 16) :
    toMat16Z (negList16 A) = -(toMat16Z A) := by
  ext i j
  have hiA : i.val < A.length := by omega
  have hjA : j.val < (A[i.val]'hiA).length := by have := hAr _ (List.getElem_mem hiA); omega
  simp [toMat16Z, negList16, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiA,
    List.getElem?_eq_getElem hjA]

set_option maxHeartbeats 800000 in
/-- **Exact `16D` `Cl(8)` and `Gamma_9 = PF16` theorem (`CRY-386`, `run 1578`):**
all `8` monomials `gamma8 0..7` inside `<Weil16.hatT 0..7>` are symmetric involutions satisfying the
exact Clifford relations `gamma8 a * gamma8 b + gamma8 b * gamma8 a = 2 delta_{ab} I_{16}`,
anti-commute with `Weil16.PF16`, and satisfy `gamma8 0 * ... * gamma8 7 = Weil16.PF16` identically! -/
theorem gamma8_symm_clifford_and_PF16 :
    (∀ a : Fin 8, (gamma8 a)ᵀ = gamma8 a) ∧
    (∀ a b : Fin 8, gamma8 a * gamma8 b + gamma8 b * gamma8 a =
      (if a = b then (2 : ℤ) else 0) • (1 : Matrix (Fin 16) (Fin 16) ℤ)) ∧
    gamma8 0 * gamma8 1 * gamma8 2 * gamma8 3 * gamma8 4 * gamma8 5 * gamma8 6 * gamma8 7 = PF16 ∧
    (∀ a : Fin 8, gamma8 a * PF16 = -(PF16 * gamma8 a)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a
    rw [← toMat16Z_g8Lit a, ← toMat16Z_transposeN]
    have hEq : transposeN 16 (g8Lit a) = g8Lit a := by fin_cases a <;> decide +kernel
    rw [hEq]
  · intro a b
    have sa := g8Lit_shape a
    have sb := g8Lit_shape b
    have sab := mulListFast16_shape (g8Lit a) (g8Lit b) sa.1
    have sba := mulListFast16_shape (g8Lit b) (g8Lit a) sb.1
    rw [← toMat16Z_g8Lit a, ← toMat16Z_g8Lit b,
        ← toMat16Z_mulListFast _ _ sa.1 sa.2,
        ← toMat16Z_mulListFast _ _ sb.1 sb.2,
        ← toMat16Z_addList16 _ _ sab.1 sab.2 sba.1 sba.2]
    have hEq : addList16 (mulListFast 16 (g8Lit a) (g8Lit b)) (mulListFast 16 (g8Lit b) (g8Lit a)) =
        (if a = b then matId16Z2 else zeroMat16) := by
      fin_cases a <;> fin_cases b <;> decide +kernel
    rw [hEq]
    split_ifs with hab
    · ext i j
      simp [toMat16Z, matId16Z2, Matrix.one_apply, List.getD_eq_getElem?_getD]
    · ext i j
      fin_cases i <;> fin_cases j <;> rfl
  · rw [← toMat16Z_g8Lit 0, ← toMat16Z_g8Lit 1, ← toMat16Z_g8Lit 2, ← toMat16Z_g8Lit 3,
        ← toMat16Z_g8Lit 4, ← toMat16Z_g8Lit 5, ← toMat16Z_g8Lit 6, ← toMat16Z_g8Lit 7, ← toMat16Z_PF16L]
    have hm := mulListFast16_shape
    have s0 := g8Lit_shape 0
    have s1 := hm _ (g8Lit 1) s0.1
    have s2 := hm _ (g8Lit 2) s1.1
    have s3 := hm _ (g8Lit 3) s2.1
    have s4 := hm _ (g8Lit 4) s3.1
    have s5 := hm _ (g8Lit 5) s4.1
    have s6 := hm _ (g8Lit 6) s5.1
    rw [← toMat16Z_mulListFast _ _ s0.1 s0.2, ← toMat16Z_mulListFast _ _ s1.1 s1.2,
        ← toMat16Z_mulListFast _ _ s2.1 s2.2, ← toMat16Z_mulListFast _ _ s3.1 s3.2,
        ← toMat16Z_mulListFast _ _ s4.1 s4.2, ← toMat16Z_mulListFast _ _ s5.1 s5.2,
        ← toMat16Z_mulListFast _ _ s6.1 s6.2]
    have hEq : mulListFast 16 (mulListFast 16 (mulListFast 16 (mulListFast 16 (mulListFast 16 (mulListFast 16 (mulListFast 16 (g8Lit 0) (g8Lit 1)) (g8Lit 2)) (g8Lit 3)) (g8Lit 4)) (g8Lit 5)) (g8Lit 6)) (g8Lit 7) = PF16L := by
      decide +kernel
    rw [hEq]
  · intro a
    have sa := g8Lit_shape a
    have sp := PF16L_shape
    have spa := mulListFast16_shape PF16L (g8Lit a) sp.1
    rw [← toMat16Z_g8Lit a, ← toMat16Z_PF16L,
        ← toMat16Z_mulListFast _ _ sa.1 sa.2,
        ← toMat16Z_mulListFast _ _ sp.1 sp.2,
        ← toMat16Z_negList16 _ spa.1 spa.2]
    have hEq : mulListFast 16 (g8Lit a) PF16L = negList16 (mulListFast 16 PF16L (g8Lit a)) := by
      fin_cases a <;> decide +kernel
    rw [hEq]

/-! ## §2 `32D` `E_{10}` Sole Mixers, Bipartite Half-Steps, Order-`31` Gradings, `Q0` Slopes & Order-`24` (`CRY-385`) -/

/-- `32D` matter parity `P_{F32} = PF16 ⊗ I_2` (diagonal `+1` on `0..15`, `-1` on `16..31`). -/
def PF32 : Matrix (Fin 32) (Fin 32) ℤ :=
  Matrix.of fun a b => if a = b then (if a.val < 16 then 1 else -1) else 0

/-- Product grading `ZP32 = Z32 * PF32` (diagonal `+1` iff `(a % 2 = 0) ↔ (a < 16)`). -/
def ZP32 : Matrix (Fin 32) (Fin 32) ℤ :=
  Matrix.of fun a b => if a = b then (if (a.val % 2 = 0) ↔ (a.val < 16) then 1 else -1) else 0

private lemma T32_mul_diag (k : Fin 10) (d : Fin 32 → ℤ) :
    T32 k * Matrix.diagonal d =
      Matrix.of fun a b => if b.val = a.val ^^^ T32Mask k then (if T32Sgn k a then -1 else 1) * d b else 0 := by
  ext a b; simp [T32, signedPerm32, Matrix.mul_diagonal]

private lemma diag_mul_T32 (k : Fin 10) (d : Fin 32 → ℤ) :
    Matrix.diagonal d * T32 k =
      Matrix.of fun a b => if b.val = a.val ^^^ T32Mask k then d a * (if T32Sgn k a then -1 else 1) else 0 := by
  ext a b; simp [T32, signedPerm32, Matrix.diagonal_mul]

/-- **Exact `32D` sole-mixer theorem (`CRY-385`, `run 1577`):**
`PF32 = kron16x2 PF16 matI2 = T32 1 * T32 4`, `ZP32 = Z32 * PF32`, both square to `1`, and among
all `10` `E_{10}` generators `T32 0..9`:
* `T32 9` (Bourbaki `10`) is the SOLE anti-commuter with `Z32`;
* `T32 5` (Bourbaki `6`) is the SOLE anti-commuter with `PF32`;
* `{T32 5, T32 9}` are the exact two anti-commuters with `ZP32`. -/
theorem E10_sole_mixers_Z32_PF32_ZP32 :
    PF32 = kron16x2 PF16 matI2 ∧
    PF32 = T32 1 * T32 4 ∧
    ZP32 = Z32 * PF32 ∧
    PF32 * PF32 = 1 ∧
    ZP32 * ZP32 = 1 ∧
    (∀ k : Fin 10, T32 k * Z32 = (if k.val = 9 then (-1 : ℤ) else 1) • (Z32 * T32 k)) ∧
    (∀ k : Fin 10, T32 k * PF32 = (if k.val = 5 then (-1 : ℤ) else 1) • (PF32 * T32 k)) ∧
    (∀ k : Fin 10, T32 k * ZP32 = (if k.val = 5 ∨ k.val = 9 then (-1 : ℤ) else 1) • (ZP32 * T32 k)) := by
  have hZdiag : Z32 = Matrix.diagonal (fun a : Fin 32 => if a.val % 2 = 0 then (1 : ℤ) else -1) := by
    ext a b; simp [Z32, Matrix.diagonal]
  have hPdiag : PF32 = Matrix.diagonal (fun a : Fin 32 => if a.val < 16 then (1 : ℤ) else -1) := by
    ext a b; simp [PF32, Matrix.diagonal]
  have hZPdiag : ZP32 = Matrix.diagonal (fun a : Fin 32 => if (a.val % 2 = 0) ↔ (a.val < 16) then (1 : ℤ) else -1) := by
    ext a b; simp [ZP32, Matrix.diagonal]
  have hdiag_sign : ∀ (d : Fin 32 → ℤ) (s : Fin 10 → ℤ),
      (∀ k : Fin 10, ∀ a : Fin 32, d ⟨a.val ^^^ T32Mask k, Nat.xor_lt_two_pow (n := 5) a.isLt (by fin_cases k <;> decide)⟩ = s k * d a) →
      ∀ k : Fin 10, T32 k * Matrix.diagonal d = s k • (Matrix.diagonal d * T32 k) := by
    intro d s h k
    rw [T32_mul_diag, diag_mul_T32]
    ext a b
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases hb : b.val = a.val ^^^ T32Mask k
    · have hb' : b = ⟨a.val ^^^ T32Mask k, Nat.xor_lt_two_pow (n := 5) a.isLt (by fin_cases k <;> decide)⟩ := Fin.ext hb
      simp only [↓reduceIte, hb', h k a]; ring
    · simp only [hb, ↓reduceIte]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hchk : (List.finRange 32).all (fun a => (List.finRange 32).all fun b =>
        PF32 a b == kron16x2 PF16 matI2 a b) = true := by decide +kernel
    ext a b
    rw [List.all_eq_true] at hchk
    have h1 := hchk a (List.mem_finRange a)
    rw [List.all_eq_true] at h1
    exact beq_iff_eq.mp (h1 b (List.mem_finRange b))
  · have hT14 : T32 1 * T32 4 = Matrix.of fun a b =>
        if b.val = (a.val ^^^ T32Mask 1) ^^^ T32Mask 4 then
          (if T32Sgn 1 a then (-1 : ℤ) else 1) *
          (if T32Sgn 4 ⟨a.val ^^^ T32Mask 1, Nat.xor_lt_two_pow (n := 5) a.isLt (by decide)⟩ then -1 else 1)
        else 0 := by
      ext a b
      simp only [Matrix.mul_apply, T32, signedPerm32, Matrix.of_apply]
      rw [Finset.sum_eq_single ⟨a.val ^^^ T32Mask 1, Nat.xor_lt_two_pow (n := 5) a.isLt (by decide)⟩]
      · by_cases hb : b.val = (a.val ^^^ T32Mask 1) ^^^ T32Mask 4
        · simp [hb]
        · simp [hb]
      · intro c _ hne
        have : c.val ≠ a.val ^^^ T32Mask 1 := fun h => hne (Fin.ext h)
        simp [this]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hT14]
    have hchk : (List.finRange 32).all (fun a => (List.finRange 32).all fun b =>
        PF32 a b == (if b.val = (a.val ^^^ T32Mask 1) ^^^ T32Mask 4 then
          (if T32Sgn 1 a then (-1 : ℤ) else 1) *
          (if T32Sgn 4 ⟨a.val ^^^ T32Mask 1, Nat.xor_lt_two_pow (n := 5) a.isLt (by decide)⟩ then -1 else 1)
        else 0)) = true := by decide +kernel
    ext a b
    rw [List.all_eq_true] at hchk
    have h1 := hchk a (List.mem_finRange a)
    rw [List.all_eq_true] at h1
    exact beq_iff_eq.mp (h1 b (List.mem_finRange b))
  · rw [hZdiag, hPdiag, hZPdiag, Matrix.diagonal_mul_diagonal]
    congr 1; funext a; split_ifs <;> simp_all
  · rw [hPdiag, Matrix.diagonal_mul_diagonal]
    ext a b; simp only [Matrix.diagonal, Matrix.one_apply]; split_ifs <;> simp_all
  · rw [hZPdiag, Matrix.diagonal_mul_diagonal]
    ext a b; simp only [Matrix.diagonal, Matrix.one_apply]; split_ifs <;> simp_all
  · rw [hZdiag]; exact hdiag_sign _ _ (by decide +kernel)
  · rw [hPdiag]; exact hdiag_sign _ _ (by decide +kernel)
  · rw [hZPdiag]; exact hdiag_sign _ _ (by decide +kernel)

/-- Real casts of the three built-in `32D` `Z_2` gradings. -/
noncomputable def Z32_R : Matrix (Fin 32) (Fin 32) ℝ := Z32.map Int.cast
noncomputable def PF32_R : Matrix (Fin 32) (Fin 32) ℝ := PF32.map Int.cast
noncomputable def ZP32_R : Matrix (Fin 32) (Fin 32) ℝ := ZP32.map Int.cast

/-- Machine's own `32D` `E_{10}` bipartite five-half `U_{F10}`, second five-half `U_{G10}`,
and full bipartite tick `U_{D10} = U_{G10} * U_{F10}` over `ℝ`. -/
noncomputable def UF10_R : Matrix (Fin 32) (Fin 32) ℝ :=
  U32 1 * U32 2 * U32 4 * U32 6 * U32 8

noncomputable def UG10_R : Matrix (Fin 32) (Fin 32) ℝ :=
  U32 0 * U32 3 * U32 5 * U32 7 * U32 9

noncomputable def UD10_R : Matrix (Fin 32) (Fin 32) ℝ :=
  UG10_R * UF10_R

/-! ### Fast `O(32^3)` lockstep `List (List ℤ)` depth-1 matrix certificate helpers -/

private def toMat32Z (L : List (List ℤ)) : Matrix (Fin 32) (Fin 32) ℤ :=
  Matrix.of fun i j => (L.getD i.val []).getD j.val 0

private def matId32Z1 : List (List ℤ) :=
  (List.finRange 32).map fun i => (List.finRange 32).map fun j => if i = j then 1 else 0

private def matId32Z4 : List (List ℤ) :=
  (List.finRange 32).map fun i => (List.finRange 32).map fun j => if i = j then 4 else 0

private def matId32Z8 : List (List ℤ) :=
  (List.finRange 32).map fun i => (List.finRange 32).map fun j => if i = j then 8 else 0

private def zeroMat32 : List (List ℤ) :=
  (List.finRange 32).map fun _ => (List.finRange 32).map fun _ => (0 : ℤ)

private def mulList32 (A B : List (List ℤ)) : List (List ℤ) :=
  mulListFast 32 A B

private def scaleList32 (c : ℤ) (A : List (List ℤ)) : List (List ℤ) :=
  A.map fun row => row.map fun x => c * x

private def addList32 (A B : List (List ℤ)) : List (List ℤ) :=
  List.zipWith (List.zipWith (· + ·)) A B

private def subList32 (A B : List (List ℤ)) : List (List ℤ) :=
  List.zipWith (List.zipWith (· - ·)) A B

private def checkMulEqScale (A B : List (List ℤ)) (c : ℤ) (C : List (List ℤ)) : Bool :=
  mulList32 A B == scaleList32 c C

private def traceList32 (M : List (List ℤ)) : ℤ :=
  (List.finRange 32).foldl (fun acc i => acc + (M.getD i.val []).getD i.val 0) 0

private def traceSqList32 (M : List (List ℤ)) : ℤ :=
  let MT := transposeN 32 M
  (List.zipWith dotRow M MT).foldl (· + ·) 0

private def T32ColZ (k : Fin 10) (a : Fin 32) : Fin 32 :=
  ⟨a.val ^^^ T32Mask k, Nat.xor_lt_two_pow (n := 5) a.isLt (by fin_cases k <;> decide)⟩

private def mulLeftIAddT32Z (k : Fin 10) (A : List (List ℤ)) : List (List ℤ) :=
  (List.finRange 32).map fun a =>
    let rowA := A.getD a.val []
    let rowB := A.getD (T32ColZ k a).val []
    let s : ℤ := if T32Sgn k a then -1 else 1
    (List.finRange 32).map fun b =>
      rowA.getD b.val 0 + s * rowB.getD b.val 0

private def mulRightDiagL (A : List (List ℤ)) (d : Fin 32 → ℤ) : List (List ℤ) :=
  A.map fun row => (List.finRange 32).map fun j => row.getD j.val 0 * d j

private def SD10_32L : List (List ℤ) :=
  mulLeftIAddT32Z 0 (mulLeftIAddT32Z 3 (mulLeftIAddT32Z 5 (mulLeftIAddT32Z 7 (mulLeftIAddT32Z 9
    (mulLeftIAddT32Z 1 (mulLeftIAddT32Z 2 (mulLeftIAddT32Z 4 (mulLeftIAddT32Z 6 (mulLeftIAddT32Z 8 matId32Z1)))))))))

private def D4L : List (List ℤ) := [
    [1, 1, -1, 1, 0, 0, 0, 0, 1, -1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 1, -1, 0, 0, 0, 0, -1, 1, -1, -1],
    [1, -1, -1, -1, 0, 0, 0, 0, 1, 1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 1, 1, 0, 0, 0, 0, -1, -1, -1, 1],
    [0, 0, 0, 0, 1, 1, -1, 1, 0, 0, 0, 0, -1, 1, -1, -1, -1, -1, 1, -1, 0, 0, 0, 0, 1, -1, 1, 1, 0, 0, 0, 0],
    [0, 0, 0, 0, 1, -1, -1, -1, 0, 0, 0, 0, -1, -1, -1, 1, -1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, -1, 0, 0, 0, 0],
    [0, 0, 0, 0, 1, -1, 1, 1, 0, 0, 0, 0, 1, 1, -1, 1, -1, 1, -1, -1, 0, 0, 0, 0, -1, -1, 1, -1, 0, 0, 0, 0],
    [0, 0, 0, 0, 1, 1, 1, -1, 0, 0, 0, 0, 1, -1, -1, -1, -1, -1, -1, 1, 0, 0, 0, 0, -1, 1, 1, 1, 0, 0, 0, 0],
    [1, -1, 1, 1, 0, 0, 0, 0, -1, -1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, -1, -1, 0, 0, 0, 0, 1, 1, -1, 1],
    [1, 1, 1, -1, 0, 0, 0, 0, -1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 1, 0, 0, 0, 0, 1, -1, -1, -1],
    [-1, -1, 1, -1, 0, 0, 0, 0, 1, -1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, -1, 1, 0, 0, 0, 0, -1, 1, -1, -1],
    [-1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, -1, -1, 0, 0, 0, 0, -1, -1, -1, 1],
    [0, 0, 0, 0, -1, -1, 1, -1, 0, 0, 0, 0, -1, 1, -1, -1, 1, 1, -1, 1, 0, 0, 0, 0, 1, -1, 1, 1, 0, 0, 0, 0],
    [0, 0, 0, 0, -1, 1, 1, 1, 0, 0, 0, 0, -1, -1, -1, 1, 1, -1, -1, -1, 0, 0, 0, 0, 1, 1, 1, -1, 0, 0, 0, 0],
    [0, 0, 0, 0, -1, 1, -1, -1, 0, 0, 0, 0, 1, 1, -1, 1, 1, -1, 1, 1, 0, 0, 0, 0, -1, -1, 1, -1, 0, 0, 0, 0],
    [0, 0, 0, 0, -1, -1, -1, 1, 0, 0, 0, 0, 1, -1, -1, -1, 1, 1, 1, -1, 0, 0, 0, 0, -1, 1, 1, 1, 0, 0, 0, 0],
    [-1, 1, -1, -1, 0, 0, 0, 0, -1, -1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 1, 1, 0, 0, 0, 0, 1, 1, -1, 1],
    [-1, -1, -1, 1, 0, 0, 0, 0, -1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, -1, 0, 0, 0, 0, 1, -1, -1, -1],
    [0, 0, 0, 0, 1, -1, 1, 1, 0, 0, 0, 0, 1, 1, -1, 1, 1, -1, 1, 1, 0, 0, 0, 0, 1, 1, -1, 1, 0, 0, 0, 0],
    [0, 0, 0, 0, 1, 1, 1, -1, 0, 0, 0, 0, 1, -1, -1, -1, 1, 1, 1, -1, 0, 0, 0, 0, 1, -1, -1, -1, 0, 0, 0, 0],
    [1, -1, 1, 1, 0, 0, 0, 0, -1, -1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 1, 1, 0, 0, 0, 0, -1, -1, 1, -1],
    [1, 1, 1, -1, 0, 0, 0, 0, -1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, -1, 0, 0, 0, 0, -1, 1, 1, 1],
    [-1, -1, 1, -1, 0, 0, 0, 0, -1, 1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 1, -1, 0, 0, 0, 0, -1, 1, -1, -1],
    [-1, 1, 1, 1, 0, 0, 0, 0, -1, -1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 1, 1, 0, 0, 0, 0, -1, -1, -1, 1],
    [0, 0, 0, 0, -1, -1, 1, -1, 0, 0, 0, 0, 1, -1, 1, 1, -1, -1, 1, -1, 0, 0, 0, 0, 1, -1, 1, 1, 0, 0, 0, 0],
    [0, 0, 0, 0, -1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, -1, -1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, -1, 0, 0, 0, 0],
    [0, 0, 0, 0, -1, 1, -1, -1, 0, 0, 0, 0, 1, 1, -1, 1, -1, 1, -1, -1, 0, 0, 0, 0, 1, 1, -1, 1, 0, 0, 0, 0],
    [0, 0, 0, 0, -1, -1, -1, 1, 0, 0, 0, 0, 1, -1, -1, -1, -1, -1, -1, 1, 0, 0, 0, 0, 1, -1, -1, -1, 0, 0, 0, 0],
    [-1, 1, -1, -1, 0, 0, 0, 0, -1, -1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, -1, -1, 0, 0, 0, 0, -1, -1, 1, -1],
    [-1, -1, -1, 1, 0, 0, 0, 0, -1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 1, 0, 0, 0, 0, -1, 1, 1, 1],
    [1, 1, -1, 1, 0, 0, 0, 0, -1, 1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, -1, 1, 0, 0, 0, 0, -1, 1, -1, -1],
    [1, -1, -1, -1, 0, 0, 0, 0, -1, -1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, -1, -1, 0, 0, 0, 0, -1, -1, -1, 1],
    [0, 0, 0, 0, 1, 1, -1, 1, 0, 0, 0, 0, 1, -1, 1, 1, 1, 1, -1, 1, 0, 0, 0, 0, 1, -1, 1, 1, 0, 0, 0, 0],
    [0, 0, 0, 0, 1, -1, -1, -1, 0, 0, 0, 0, 1, 1, 1, -1, 1, -1, -1, -1, 0, 0, 0, 0, 1, 1, 1, -1, 0, 0, 0, 0]
  ]
private def DZ4L : List (List ℤ) := [
    [1, -1, -1, -1, 0, 0, 0, 0, 1, 1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 1, 1, 0, 0, 0, 0, -1, -1, -1, 1],
    [1, 1, -1, 1, 0, 0, 0, 0, 1, -1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 1, -1, 0, 0, 0, 0, -1, 1, -1, -1],
    [0, 0, 0, 0, 1, -1, -1, -1, 0, 0, 0, 0, -1, -1, -1, 1, -1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, -1, 0, 0, 0, 0],
    [0, 0, 0, 0, 1, 1, -1, 1, 0, 0, 0, 0, -1, 1, -1, -1, -1, -1, 1, -1, 0, 0, 0, 0, 1, -1, 1, 1, 0, 0, 0, 0],
    [0, 0, 0, 0, 1, 1, 1, -1, 0, 0, 0, 0, 1, -1, -1, -1, -1, -1, -1, 1, 0, 0, 0, 0, -1, 1, 1, 1, 0, 0, 0, 0],
    [0, 0, 0, 0, 1, -1, 1, 1, 0, 0, 0, 0, 1, 1, -1, 1, -1, 1, -1, -1, 0, 0, 0, 0, -1, -1, 1, -1, 0, 0, 0, 0],
    [1, 1, 1, -1, 0, 0, 0, 0, -1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 1, 0, 0, 0, 0, 1, -1, -1, -1],
    [1, -1, 1, 1, 0, 0, 0, 0, -1, -1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, -1, -1, 0, 0, 0, 0, 1, 1, -1, 1],
    [-1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, -1, -1, 0, 0, 0, 0, -1, -1, -1, 1],
    [-1, -1, 1, -1, 0, 0, 0, 0, 1, -1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, -1, 1, 0, 0, 0, 0, -1, 1, -1, -1],
    [0, 0, 0, 0, -1, 1, 1, 1, 0, 0, 0, 0, -1, -1, -1, 1, 1, -1, -1, -1, 0, 0, 0, 0, 1, 1, 1, -1, 0, 0, 0, 0],
    [0, 0, 0, 0, -1, -1, 1, -1, 0, 0, 0, 0, -1, 1, -1, -1, 1, 1, -1, 1, 0, 0, 0, 0, 1, -1, 1, 1, 0, 0, 0, 0],
    [0, 0, 0, 0, -1, -1, -1, 1, 0, 0, 0, 0, 1, -1, -1, -1, 1, 1, 1, -1, 0, 0, 0, 0, -1, 1, 1, 1, 0, 0, 0, 0],
    [0, 0, 0, 0, -1, 1, -1, -1, 0, 0, 0, 0, 1, 1, -1, 1, 1, -1, 1, 1, 0, 0, 0, 0, -1, -1, 1, -1, 0, 0, 0, 0],
    [-1, -1, -1, 1, 0, 0, 0, 0, -1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, -1, 0, 0, 0, 0, 1, -1, -1, -1],
    [-1, 1, -1, -1, 0, 0, 0, 0, -1, -1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 1, 1, 0, 0, 0, 0, 1, 1, -1, 1],
    [0, 0, 0, 0, 1, 1, 1, -1, 0, 0, 0, 0, 1, -1, -1, -1, 1, 1, 1, -1, 0, 0, 0, 0, 1, -1, -1, -1, 0, 0, 0, 0],
    [0, 0, 0, 0, 1, -1, 1, 1, 0, 0, 0, 0, 1, 1, -1, 1, 1, -1, 1, 1, 0, 0, 0, 0, 1, 1, -1, 1, 0, 0, 0, 0],
    [1, 1, 1, -1, 0, 0, 0, 0, -1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, -1, 0, 0, 0, 0, -1, 1, 1, 1],
    [1, -1, 1, 1, 0, 0, 0, 0, -1, -1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 1, 1, 0, 0, 0, 0, -1, -1, 1, -1],
    [-1, 1, 1, 1, 0, 0, 0, 0, -1, -1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 1, 1, 0, 0, 0, 0, -1, -1, -1, 1],
    [-1, -1, 1, -1, 0, 0, 0, 0, -1, 1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 1, -1, 0, 0, 0, 0, -1, 1, -1, -1],
    [0, 0, 0, 0, -1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, -1, -1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, -1, 0, 0, 0, 0],
    [0, 0, 0, 0, -1, -1, 1, -1, 0, 0, 0, 0, 1, -1, 1, 1, -1, -1, 1, -1, 0, 0, 0, 0, 1, -1, 1, 1, 0, 0, 0, 0],
    [0, 0, 0, 0, -1, -1, -1, 1, 0, 0, 0, 0, 1, -1, -1, -1, -1, -1, -1, 1, 0, 0, 0, 0, 1, -1, -1, -1, 0, 0, 0, 0],
    [0, 0, 0, 0, -1, 1, -1, -1, 0, 0, 0, 0, 1, 1, -1, 1, -1, 1, -1, -1, 0, 0, 0, 0, 1, 1, -1, 1, 0, 0, 0, 0],
    [-1, -1, -1, 1, 0, 0, 0, 0, -1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 1, 0, 0, 0, 0, -1, 1, 1, 1],
    [-1, 1, -1, -1, 0, 0, 0, 0, -1, -1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, -1, -1, 0, 0, 0, 0, -1, -1, 1, -1],
    [1, -1, -1, -1, 0, 0, 0, 0, -1, -1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, -1, -1, 0, 0, 0, 0, -1, -1, -1, 1],
    [1, 1, -1, 1, 0, 0, 0, 0, -1, 1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, -1, 1, 0, 0, 0, 0, -1, 1, -1, -1],
    [0, 0, 0, 0, 1, -1, -1, -1, 0, 0, 0, 0, 1, 1, 1, -1, 1, -1, -1, -1, 0, 0, 0, 0, 1, 1, 1, -1, 0, 0, 0, 0],
    [0, 0, 0, 0, 1, 1, -1, 1, 0, 0, 0, 0, 1, -1, 1, 1, 1, 1, -1, 1, 0, 0, 0, 0, 1, -1, 1, 1, 0, 0, 0, 0]
  ]
private def DP4L : List (List ℤ) := [
    [1, 1, -1, 1, 0, 0, 0, 0, 1, -1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, -1, 1, 0, 0, 0, 0, 1, -1, 1, 1],
    [1, -1, -1, -1, 0, 0, 0, 0, 1, 1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, -1, -1, 0, 0, 0, 0, 1, 1, 1, -1],
    [0, 0, 0, 0, 1, 1, -1, 1, 0, 0, 0, 0, -1, 1, -1, -1, 1, 1, -1, 1, 0, 0, 0, 0, -1, 1, -1, -1, 0, 0, 0, 0],
    [0, 0, 0, 0, 1, -1, -1, -1, 0, 0, 0, 0, -1, -1, -1, 1, 1, -1, -1, -1, 0, 0, 0, 0, -1, -1, -1, 1, 0, 0, 0, 0],
    [0, 0, 0, 0, 1, -1, 1, 1, 0, 0, 0, 0, 1, 1, -1, 1, 1, -1, 1, 1, 0, 0, 0, 0, 1, 1, -1, 1, 0, 0, 0, 0],
    [0, 0, 0, 0, 1, 1, 1, -1, 0, 0, 0, 0, 1, -1, -1, -1, 1, 1, 1, -1, 0, 0, 0, 0, 1, -1, -1, -1, 0, 0, 0, 0],
    [1, -1, 1, 1, 0, 0, 0, 0, -1, -1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 1, 1, 0, 0, 0, 0, -1, -1, 1, -1],
    [1, 1, 1, -1, 0, 0, 0, 0, -1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, -1, 0, 0, 0, 0, -1, 1, 1, 1],
    [-1, -1, 1, -1, 0, 0, 0, 0, 1, -1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 1, -1, 0, 0, 0, 0, 1, -1, 1, 1],
    [-1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, -1],
    [0, 0, 0, 0, -1, -1, 1, -1, 0, 0, 0, 0, -1, 1, -1, -1, -1, -1, 1, -1, 0, 0, 0, 0, -1, 1, -1, -1, 0, 0, 0, 0],
    [0, 0, 0, 0, -1, 1, 1, 1, 0, 0, 0, 0, -1, -1, -1, 1, -1, 1, 1, 1, 0, 0, 0, 0, -1, -1, -1, 1, 0, 0, 0, 0],
    [0, 0, 0, 0, -1, 1, -1, -1, 0, 0, 0, 0, 1, 1, -1, 1, -1, 1, -1, -1, 0, 0, 0, 0, 1, 1, -1, 1, 0, 0, 0, 0],
    [0, 0, 0, 0, -1, -1, -1, 1, 0, 0, 0, 0, 1, -1, -1, -1, -1, -1, -1, 1, 0, 0, 0, 0, 1, -1, -1, -1, 0, 0, 0, 0],
    [-1, 1, -1, -1, 0, 0, 0, 0, -1, -1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, -1, -1, 0, 0, 0, 0, -1, -1, 1, -1],
    [-1, -1, -1, 1, 0, 0, 0, 0, -1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 1, 0, 0, 0, 0, -1, 1, 1, 1],
    [0, 0, 0, 0, 1, -1, 1, 1, 0, 0, 0, 0, 1, 1, -1, 1, -1, 1, -1, -1, 0, 0, 0, 0, -1, -1, 1, -1, 0, 0, 0, 0],
    [0, 0, 0, 0, 1, 1, 1, -1, 0, 0, 0, 0, 1, -1, -1, -1, -1, -1, -1, 1, 0, 0, 0, 0, -1, 1, 1, 1, 0, 0, 0, 0],
    [1, -1, 1, 1, 0, 0, 0, 0, -1, -1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, -1, -1, 0, 0, 0, 0, 1, 1, -1, 1],
    [1, 1, 1, -1, 0, 0, 0, 0, -1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 1, 0, 0, 0, 0, 1, -1, -1, -1],
    [-1, -1, 1, -1, 0, 0, 0, 0, -1, 1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, -1, 1, 0, 0, 0, 0, 1, -1, 1, 1],
    [-1, 1, 1, 1, 0, 0, 0, 0, -1, -1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, -1, -1, 0, 0, 0, 0, 1, 1, 1, -1],
    [0, 0, 0, 0, -1, -1, 1, -1, 0, 0, 0, 0, 1, -1, 1, 1, 1, 1, -1, 1, 0, 0, 0, 0, -1, 1, -1, -1, 0, 0, 0, 0],
    [0, 0, 0, 0, -1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, -1, 1, -1, -1, -1, 0, 0, 0, 0, -1, -1, -1, 1, 0, 0, 0, 0],
    [0, 0, 0, 0, -1, 1, -1, -1, 0, 0, 0, 0, 1, 1, -1, 1, 1, -1, 1, 1, 0, 0, 0, 0, -1, -1, 1, -1, 0, 0, 0, 0],
    [0, 0, 0, 0, -1, -1, -1, 1, 0, 0, 0, 0, 1, -1, -1, -1, 1, 1, 1, -1, 0, 0, 0, 0, -1, 1, 1, 1, 0, 0, 0, 0],
    [-1, 1, -1, -1, 0, 0, 0, 0, -1, -1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 1, 1, 0, 0, 0, 0, 1, 1, -1, 1],
    [-1, -1, -1, 1, 0, 0, 0, 0, -1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, -1, 0, 0, 0, 0, 1, -1, -1, -1],
    [1, 1, -1, 1, 0, 0, 0, 0, -1, 1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 1, -1, 0, 0, 0, 0, 1, -1, 1, 1],
    [1, -1, -1, -1, 0, 0, 0, 0, -1, -1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, -1],
    [0, 0, 0, 0, 1, 1, -1, 1, 0, 0, 0, 0, 1, -1, 1, 1, -1, -1, 1, -1, 0, 0, 0, 0, -1, 1, -1, -1, 0, 0, 0, 0],
    [0, 0, 0, 0, 1, -1, -1, -1, 0, 0, 0, 0, 1, 1, 1, -1, -1, 1, 1, 1, 0, 0, 0, 0, -1, -1, -1, 1, 0, 0, 0, 0]
  ]
private def DZP4L : List (List ℤ) := [
    [1, -1, -1, -1, 0, 0, 0, 0, 1, 1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, -1, -1, 0, 0, 0, 0, 1, 1, 1, -1],
    [1, 1, -1, 1, 0, 0, 0, 0, 1, -1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, -1, 1, 0, 0, 0, 0, 1, -1, 1, 1],
    [0, 0, 0, 0, 1, -1, -1, -1, 0, 0, 0, 0, -1, -1, -1, 1, 1, -1, -1, -1, 0, 0, 0, 0, -1, -1, -1, 1, 0, 0, 0, 0],
    [0, 0, 0, 0, 1, 1, -1, 1, 0, 0, 0, 0, -1, 1, -1, -1, 1, 1, -1, 1, 0, 0, 0, 0, -1, 1, -1, -1, 0, 0, 0, 0],
    [0, 0, 0, 0, 1, 1, 1, -1, 0, 0, 0, 0, 1, -1, -1, -1, 1, 1, 1, -1, 0, 0, 0, 0, 1, -1, -1, -1, 0, 0, 0, 0],
    [0, 0, 0, 0, 1, -1, 1, 1, 0, 0, 0, 0, 1, 1, -1, 1, 1, -1, 1, 1, 0, 0, 0, 0, 1, 1, -1, 1, 0, 0, 0, 0],
    [1, 1, 1, -1, 0, 0, 0, 0, -1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, -1, 0, 0, 0, 0, -1, 1, 1, 1],
    [1, -1, 1, 1, 0, 0, 0, 0, -1, -1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 1, 1, 0, 0, 0, 0, -1, -1, 1, -1],
    [-1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, -1],
    [-1, -1, 1, -1, 0, 0, 0, 0, 1, -1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 1, -1, 0, 0, 0, 0, 1, -1, 1, 1],
    [0, 0, 0, 0, -1, 1, 1, 1, 0, 0, 0, 0, -1, -1, -1, 1, -1, 1, 1, 1, 0, 0, 0, 0, -1, -1, -1, 1, 0, 0, 0, 0],
    [0, 0, 0, 0, -1, -1, 1, -1, 0, 0, 0, 0, -1, 1, -1, -1, -1, -1, 1, -1, 0, 0, 0, 0, -1, 1, -1, -1, 0, 0, 0, 0],
    [0, 0, 0, 0, -1, -1, -1, 1, 0, 0, 0, 0, 1, -1, -1, -1, -1, -1, -1, 1, 0, 0, 0, 0, 1, -1, -1, -1, 0, 0, 0, 0],
    [0, 0, 0, 0, -1, 1, -1, -1, 0, 0, 0, 0, 1, 1, -1, 1, -1, 1, -1, -1, 0, 0, 0, 0, 1, 1, -1, 1, 0, 0, 0, 0],
    [-1, -1, -1, 1, 0, 0, 0, 0, -1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 1, 0, 0, 0, 0, -1, 1, 1, 1],
    [-1, 1, -1, -1, 0, 0, 0, 0, -1, -1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, -1, -1, 0, 0, 0, 0, -1, -1, 1, -1],
    [0, 0, 0, 0, 1, 1, 1, -1, 0, 0, 0, 0, 1, -1, -1, -1, -1, -1, -1, 1, 0, 0, 0, 0, -1, 1, 1, 1, 0, 0, 0, 0],
    [0, 0, 0, 0, 1, -1, 1, 1, 0, 0, 0, 0, 1, 1, -1, 1, -1, 1, -1, -1, 0, 0, 0, 0, -1, -1, 1, -1, 0, 0, 0, 0],
    [1, 1, 1, -1, 0, 0, 0, 0, -1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 1, 0, 0, 0, 0, 1, -1, -1, -1],
    [1, -1, 1, 1, 0, 0, 0, 0, -1, -1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, -1, -1, 0, 0, 0, 0, 1, 1, -1, 1],
    [-1, 1, 1, 1, 0, 0, 0, 0, -1, -1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, -1, -1, 0, 0, 0, 0, 1, 1, 1, -1],
    [-1, -1, 1, -1, 0, 0, 0, 0, -1, 1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, -1, 1, 0, 0, 0, 0, 1, -1, 1, 1],
    [0, 0, 0, 0, -1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, -1, 1, -1, -1, -1, 0, 0, 0, 0, -1, -1, -1, 1, 0, 0, 0, 0],
    [0, 0, 0, 0, -1, -1, 1, -1, 0, 0, 0, 0, 1, -1, 1, 1, 1, 1, -1, 1, 0, 0, 0, 0, -1, 1, -1, -1, 0, 0, 0, 0],
    [0, 0, 0, 0, -1, -1, -1, 1, 0, 0, 0, 0, 1, -1, -1, -1, 1, 1, 1, -1, 0, 0, 0, 0, -1, 1, 1, 1, 0, 0, 0, 0],
    [0, 0, 0, 0, -1, 1, -1, -1, 0, 0, 0, 0, 1, 1, -1, 1, 1, -1, 1, 1, 0, 0, 0, 0, -1, -1, 1, -1, 0, 0, 0, 0],
    [-1, -1, -1, 1, 0, 0, 0, 0, -1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, -1, 0, 0, 0, 0, 1, -1, -1, -1],
    [-1, 1, -1, -1, 0, 0, 0, 0, -1, -1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 1, 1, 0, 0, 0, 0, 1, 1, -1, 1],
    [1, -1, -1, -1, 0, 0, 0, 0, -1, -1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, -1],
    [1, 1, -1, 1, 0, 0, 0, 0, -1, 1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 1, -1, 0, 0, 0, 0, 1, -1, 1, 1],
    [0, 0, 0, 0, 1, -1, -1, -1, 0, 0, 0, 0, 1, 1, 1, -1, -1, 1, 1, 1, 0, 0, 0, 0, -1, -1, -1, 1, 0, 0, 0, 0],
    [0, 0, 0, 0, 1, 1, -1, 1, 0, 0, 0, 0, 1, -1, 1, 1, -1, -1, 1, -1, 0, 0, 0, 0, -1, 1, -1, -1, 0, 0, 0, 0]
  ]

private def is32x32 (A : List (List ℤ)) : Bool :=
  (A.length == 32) && A.all (fun r => r.length == 32)

private lemma is32x32_spec (A : List (List ℤ)) (h : is32x32 A = true) :
    A.length = 32 ∧ ∀ r ∈ A, r.length = 32 := by
  unfold is32x32 at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  exact h

private lemma toMat32Z_mulLeftIAddT32Z (k : Fin 10) (A : List (List ℤ)) :
    toMat32Z (mulLeftIAddT32Z k A) = (1 + T32 k) * toMat32Z A := by
  ext a b
  have hrow : ((mulLeftIAddT32Z k A).getD a.val []).getD b.val 0 =
      (A.getD a.val []).getD b.val 0 +
        (if T32Sgn k a then (-1 : ℤ) else 1) * (A.getD (T32ColZ k a).val []).getD b.val 0 := by
    simp [mulLeftIAddT32Z, List.getD_eq_getElem?_getD]
  simp only [toMat32Z, Matrix.of_apply, hrow, Matrix.mul_apply, Matrix.add_apply, Matrix.one_apply,
    T32, signedPerm32, add_mul]
  rw [Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_eq_single a]
    · simp
    · intro c _ hca; simp [Ne.symm hca]
    · intro h; exact (h (Finset.mem_univ a)).elim
  · rw [Finset.sum_eq_single (T32ColZ k a)]
    · simp [T32ColZ]
    · intro c _ hne
      have hval : c.val ≠ a.val ^^^ T32Mask k := fun h => hne (Fin.ext h)
      simp [hval]
    · intro h; exact (h (Finset.mem_univ _)).elim

private lemma toMat32Z_matId32Z1 : toMat32Z matId32Z1 = 1 := by
  ext i j
  simp [toMat32Z, matId32Z1, Matrix.one_apply, List.getD_eq_getElem?_getD]

private lemma toMat32Z_matId32Z4 : toMat32Z matId32Z4 = (4 : ℤ) • (1 : Matrix (Fin 32) (Fin 32) ℤ) := by
  ext i j
  simp [toMat32Z, matId32Z4, Matrix.one_apply, List.getD_eq_getElem?_getD]

private lemma toMat32Z_scaleList32 (c : ℤ) (A : List (List ℤ)) (hA : is32x32 A = true) :
    toMat32Z (scaleList32 c A) = c • toMat32Z A := by
  have ⟨hAl, hAr⟩ := is32x32_spec A hA
  ext i j
  have hi : i.val < A.length := by omega
  have hj : j.val < (A[i.val]'hi).length := by have := hAr _ (List.getElem_mem hi); omega
  simp [toMat32Z, scaleList32, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem hj]

private lemma toMat32Z_mulList32 (A B : List (List ℤ)) (hA : is32x32 A = true) :
    toMat32Z (mulList32 A B) = toMat32Z A * toMat32Z B := by
  have ⟨hAl, hAr⟩ := is32x32_spec A hA
  ext i j
  have hiA : i.val < A.length := by omega
  have hrowLen : (A[i.val]'hiA).length = 32 := hAr _ (List.getElem_mem hiA)
  have hcolLen : ((transposeN 32 B)[j.val]'(by simp [transposeN])).length = 32 := by simp [transposeN]
  have hrow : ((mulList32 A B).getD i.val []).getD j.val 0 =
      dotRow (A[i.val]'hiA) ((transposeN 32 B)[j.val]'(by simp [transposeN])) := by
    simp only [mulList32, mulListFast, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hiA, Option.map_some, Option.getD_some,
      List.getElem?_eq_getElem (show j.val < (transposeN 32 B).length by simp [transposeN])]
  rw [toMat32Z, Matrix.of_apply, hrow, dotRow_eq_sum _ _ hrowLen hcolLen]
  simp only [Matrix.mul_apply, toMat32Z, Matrix.of_apply, transposeN,
    List.getElem_map, List.getElem_finRange]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiA]

private lemma mulList32_is32x32 (A B : List (List ℤ)) (hA : is32x32 A = true) :
    is32x32 (mulList32 A B) = true := by
  have ⟨hAl, _⟩ := is32x32_spec A hA
  unfold is32x32
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
  refine ⟨by simp [mulList32, mulListFast, hAl], fun r hr => ?_⟩
  simp only [mulList32, mulListFast, List.mem_map] at hr
  rcases hr with ⟨_, _, rfl⟩
  simp [transposeN]

private lemma toMat32Z_addList32 (A B : List (List ℤ)) (hA : is32x32 A = true) (hB : is32x32 B = true) :
    toMat32Z (addList32 A B) = toMat32Z A + toMat32Z B := by
  have ⟨hAl, hAr⟩ := is32x32_spec A hA
  have ⟨hBl, hBr⟩ := is32x32_spec B hB
  ext i j
  have hiA : i.val < A.length := by omega
  have hiB : i.val < B.length := by omega
  have hiZ : i.val < (addList32 A B).length := by simp [addList32, hAl, hBl]
  have hjA : j.val < (A[i.val]'hiA).length := by have := hAr _ (List.getElem_mem hiA); omega
  have hjB : j.val < (B[i.val]'hiB).length := by have := hBr _ (List.getElem_mem hiB); omega
  have hrow : (addList32 A B)[i.val]'hiZ = List.zipWith (· + ·) (A[i.val]'hiA) (B[i.val]'hiB) := by
    simp [addList32]
  have hjZ : j.val < ((addList32 A B)[i.val]'hiZ).length := by rw [hrow]; simp; omega
  simp only [toMat32Z, Matrix.of_apply, Matrix.add_apply, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hiZ, List.getElem?_eq_getElem hjZ, Option.getD_some,
    List.getElem?_eq_getElem hiA, List.getElem?_eq_getElem hiB,
    List.getElem?_eq_getElem hjA, List.getElem?_eq_getElem hjB]
  simp [hrow]

private lemma toMat32Z_subList32 (A B : List (List ℤ)) (hA : is32x32 A = true) (hB : is32x32 B = true) :
    toMat32Z (subList32 A B) = toMat32Z A - toMat32Z B := by
  have ⟨hAl, hAr⟩ := is32x32_spec A hA
  have ⟨hBl, hBr⟩ := is32x32_spec B hB
  ext i j
  have hiA : i.val < A.length := by omega
  have hiB : i.val < B.length := by omega
  have hiZ : i.val < (subList32 A B).length := by simp [subList32, hAl, hBl]
  have hjA : j.val < (A[i.val]'hiA).length := by have := hAr _ (List.getElem_mem hiA); omega
  have hjB : j.val < (B[i.val]'hiB).length := by have := hBr _ (List.getElem_mem hiB); omega
  have hrow : (subList32 A B)[i.val]'hiZ = List.zipWith (· - ·) (A[i.val]'hiA) (B[i.val]'hiB) := by
    simp [subList32]
  have hjZ : j.val < ((subList32 A B)[i.val]'hiZ).length := by rw [hrow]; simp; omega
  simp only [toMat32Z, Matrix.of_apply, Matrix.sub_apply, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hiZ, List.getElem?_eq_getElem hjZ, Option.getD_some,
    List.getElem?_eq_getElem hiA, List.getElem?_eq_getElem hiB,
    List.getElem?_eq_getElem hjA, List.getElem?_eq_getElem hjB]
  simp [hrow]

private lemma mul_eq_scale_of_check (A B C : List (List ℤ)) (c : ℤ)
    (hA : is32x32 A = true) (hC : is32x32 C = true) (h : checkMulEqScale A B c C = true) :
    toMat32Z A * toMat32Z B = c • toMat32Z C := by
  have heq : mulList32 A B = scaleList32 c C := beq_iff_eq.mp h
  rw [← toMat32Z_mulList32 A B hA, heq, toMat32Z_scaleList32 c C hC]

private lemma mulRightDiag_len (M : List (List ℤ)) (hM : M.length = 32) (d : Fin 32 → ℤ)
    (P : Matrix (Fin 32) (Fin 32) ℤ) (hP : ∀ i j, P i j = if i = j then d j else 0) :
    toMat32Z (mulRightDiagL M d) = toMat32Z M * P := by
  ext i j
  have hi : i.val < M.length := by omega
  have hj : j.val < (List.finRange 32).length := by simp
  have hfr : (List.finRange 32)[j.val]'hj = j := Fin.ext (by simp)
  have hrow : (mulRightDiagL M d).getD i.val [] =
      (List.finRange 32).map fun j' => (M.getD i.val []).getD j'.val 0 * d j' := by
    simp [mulRightDiagL, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rw [toMat32Z, Matrix.of_apply, hrow]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem hj, hfr, Option.map_some, Option.getD_some,
    Matrix.mul_apply, toMat32Z, Matrix.of_apply, hP]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hkj; simp [hkj]
  · intro hm; exact (hm (Finset.mem_univ j)).elim

private lemma trace_toMat32Z_eq_foldl (M : List (List ℤ)) :
    (toMat32Z M).trace = traceList32 M := by
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_def, traceList32]
  have hf : ∀ (l : List (Fin 32)) (acc : ℤ),
      l.foldl (fun a i => a + (M.getD i.val []).getD i.val 0) acc =
      acc + (l.map fun i => toMat32Z M i i).sum := by
    intro l; induction l with
    | nil => intro acc; simp
    | cons a as ih =>
        intro acc
        simp only [List.foldl_cons, List.map_cons, List.sum_cons]
        rw [ih]; simp [toMat32Z]; ring
  rw [hf, zero_add]

private lemma trace_sq_toMat32Z_eq_fast (M : List (List ℤ)) (hM : is32x32 M = true) :
    ((toMat32Z M) ^ 2).trace = traceSqList32 M := by
  have ⟨hMl, hMr⟩ := is32x32_spec M hM
  have hfold : ∀ (l : List ℤ) (acc : ℤ), l.foldl (· + ·) acc = acc + l.sum := by
    intro l; induction l with
    | nil => intro acc; simp
    | cons a as ih => intro acc; simp only [List.foldl_cons, List.sum_cons]; rw [ih]; ring
  have hMTlen : (transposeN 32 M).length = 32 := by simp [transposeN]
  have hZlen : (List.zipWith dotRow M (transposeN 32 M)).length = 32 := by simp [hMl, hMTlen]
  have hsumL : (List.zipWith dotRow M (transposeN 32 M)).sum =
      ∑ i : Fin 32, dotRow (M[i.val]'(by omega)) ((transposeN 32 M)[i.val]'(by omega)) := by
    rw [Fin.sum_univ_def]
    have hmap : (List.finRange 32).map (fun i : Fin 32 => dotRow (M[i.val]'(by omega)) ((transposeN 32 M)[i.val]'(by omega))) =
        List.zipWith dotRow M (transposeN 32 M) := by
      refine List.ext_getElem (by simp [hZlen]) fun idx h1 h2 => ?_
      simp
    rw [hmap]
  rw [traceSqList32, hfold, zero_add, hsumL]
  simp only [pow_two, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : i.val < M.length := by omega
  have hrl : (M[i.val]'hi).length = 32 := hMr _ (List.getElem_mem hi)
  have hcl : ((transposeN 32 M)[i.val]'(by simp [transposeN])).length = 32 := by simp [transposeN]
  rw [dotRow_eq_sum _ _ hrl hcl]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [toMat32Z, transposeN, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

private lemma mapR_mul32 (A B : Matrix (Fin 32) (Fin 32) ℤ) :
    A.map (Int.cast : ℤ → ℝ) * B.map Int.cast = (A * B).map Int.cast := by
  ext i j; simp [Matrix.mul_apply]

private lemma mapR_smul32 (c : ℤ) (A : Matrix (Fin 32) (Fin 32) ℤ) :
    (c • A).map (Int.cast : ℤ → ℝ) = (c : ℝ) • A.map Int.cast := by
  ext i j
  rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.map_apply,
      smul_eq_mul, smul_eq_mul, Int.cast_mul]

private lemma mapR_one32 : (1 : Matrix (Fin 32) (Fin 32) ℤ).map (Int.cast : ℤ → ℝ) = 1 := by
  ext i j; simp [Matrix.one_apply]

private lemma UD10_R_eq_quarter_D4 :
    UD10_R = ((1 / 4 : ℝ)) • (toMat32Z D4L).map (Int.cast : ℤ → ℝ) := by
  have hS32 : toMat32Z SD10_32L =
      (1 + T32 0) * (1 + T32 3) * (1 + T32 5) * (1 + T32 7) * (1 + T32 9) *
      (1 + T32 1) * (1 + T32 2) * (1 + T32 4) * (1 + T32 6) * (1 + T32 8) := by
    unfold SD10_32L
    simp only [toMat32Z_mulLeftIAddT32Z, toMat32Z_matId32Z1, mul_one, mul_assoc]
  have hdiv8 : toMat32Z SD10_32L = (8 : ℤ) • toMat32Z D4L := by
    have hchk : SD10_32L = scaleList32 8 D4L := by decide +kernel
    rw [hchk, toMat32Z_scaleList32 8 D4L (by decide)]
  have hsq10 : ((1 / Real.sqrt 2 : ℝ)) ^ 10 = 1 / 32 := by
    have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h10 : (Real.sqrt 2) ^ 10 = 32 := by
      calc (Real.sqrt 2) ^ 10 = ((Real.sqrt 2) ^ 2) ^ 5 := by ring
        _ = 2 ^ 5 := by rw [h2]
        _ = 32 := by norm_num
    rw [div_pow, one_pow, h10]
  have h10 : UD10_R = ((1 / 32 : ℝ)) • (toMat32Z SD10_32L).map (Int.cast : ℤ → ℝ) := by
    rw [hS32]
    unfold UD10_R UG10_R UF10_R U32 T32R
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hmap : ∀ k : Fin 10, (1 : Matrix (Fin 32) (Fin 32) ℝ) + (T32 k).map (Int.cast : ℤ → ℝ) =
        ((1 : Matrix (Fin 32) (Fin 32) ℤ) + T32 k).map Int.cast := by
      intro k; ext i j; simp [Matrix.one_apply]
    simp only [hmap, mapR_mul32, mul_assoc]
    congr 1
    calc (1 / Real.sqrt 2 : ℝ) * ((1 / Real.sqrt 2) * ((1 / Real.sqrt 2) * ((1 / Real.sqrt 2) *
          ((1 / Real.sqrt 2) * ((1 / Real.sqrt 2) * ((1 / Real.sqrt 2) * ((1 / Real.sqrt 2) *
          ((1 / Real.sqrt 2) * (1 / Real.sqrt 2)))))))))
        = (1 / Real.sqrt 2 : ℝ) ^ 10 := by ring
      _ = 1 / 32 := hsq10
  rw [h10, hdiv8, mapR_smul32, smul_smul]
  norm_num

private lemma order31_from_chain (U : Matrix (Fin 32) (Fin 32) ℝ)
    (M M2 M4 M8 M16 M3 M7 M15 : List (List ℤ))
    (hU : U = (1 / 4 : ℝ) • (toMat32Z M).map (Int.cast : ℤ → ℝ))
    (hSh : is32x32 M = true ∧ is32x32 M2 = true ∧ is32x32 M4 = true ∧ is32x32 M8 = true ∧
           is32x32 M16 = true ∧ is32x32 M3 = true ∧ is32x32 M7 = true ∧ is32x32 M15 = true)
    (h1 : checkMulEqScale M M 4 M2 = true)
    (h2 : checkMulEqScale M2 M2 4 M4 = true)
    (h3 : checkMulEqScale M4 M4 4 M8 = true)
    (h4 : checkMulEqScale M8 M8 4 M16 = true)
    (h5 : checkMulEqScale M2 M 4 M3 = true)
    (h6 : checkMulEqScale M4 M3 4 M7 = true)
    (h7 : checkMulEqScale M8 M7 4 M15 = true)
    (h8 : checkMulEqScale M16 M15 4 matId32Z4 = true)
    (htr : traceList32 M = 4) :
    U ^ 31 = 1 ∧ U ≠ 1 ∧ orderOf U = 31 ∧ U.trace = 1 := by
  rcases hSh with ⟨hMs, h2s, h4s, h8s, h16s, h3s, h7s, h15s⟩
  have hI4s : is32x32 matId32Z4 = true := by decide
  have hstep : ∀ (A B C : List (List ℤ)), is32x32 A = true → is32x32 C = true → checkMulEqScale A B 4 C = true →
      ((1 / 4 : ℝ) • (toMat32Z A).map (Int.cast : ℤ → ℝ)) *
        ((1 / 4 : ℝ) • (toMat32Z B).map (Int.cast : ℤ → ℝ)) =
      (1 / 4 : ℝ) • (toMat32Z C).map (Int.cast : ℤ → ℝ) := by
    intro A B C hAs hCs hchk
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mapR_mul32, mul_eq_scale_of_check A B C 4 hAs hCs hchk,
        mapR_smul32, smul_smul]
    norm_num
  have hU2 : U ^ 2 = (1 / 4 : ℝ) • (toMat32Z M2).map (Int.cast : ℤ → ℝ) := by
    rw [pow_two, hU]; exact hstep M M M2 hMs h2s h1
  have hU4 : U ^ 4 = (1 / 4 : ℝ) • (toMat32Z M4).map (Int.cast : ℤ → ℝ) := by
    rw [show U ^ 4 = U ^ 2 * U ^ 2 from pow_add U 2 2, hU2]; exact hstep M2 M2 M4 h2s h4s h2
  have hU8 : U ^ 8 = (1 / 4 : ℝ) • (toMat32Z M8).map (Int.cast : ℤ → ℝ) := by
    rw [show U ^ 8 = U ^ 4 * U ^ 4 from pow_add U 4 4, hU4]; exact hstep M4 M4 M8 h4s h8s h3
  have hU16 : U ^ 16 = (1 / 4 : ℝ) • (toMat32Z M16).map (Int.cast : ℤ → ℝ) := by
    rw [show U ^ 16 = U ^ 8 * U ^ 8 from pow_add U 8 8, hU8]; exact hstep M8 M8 M16 h8s h16s h4
  have hU3 : U ^ 3 = (1 / 4 : ℝ) • (toMat32Z M3).map (Int.cast : ℤ → ℝ) := by
    rw [pow_succ, hU2, hU]; exact hstep M2 M M3 h2s h3s h5
  have hU7 : U ^ 7 = (1 / 4 : ℝ) • (toMat32Z M7).map (Int.cast : ℤ → ℝ) := by
    rw [show U ^ 7 = U ^ 4 * U ^ 3 from pow_add U 4 3, hU4, hU3]; exact hstep M4 M3 M7 h4s h7s h6
  have hU15 : U ^ 15 = (1 / 4 : ℝ) • (toMat32Z M15).map (Int.cast : ℤ → ℝ) := by
    rw [show U ^ 15 = U ^ 8 * U ^ 7 from pow_add U 8 7, hU8, hU7]; exact hstep M8 M7 M15 h8s h15s h7
  have hU31 : U ^ 31 = 1 := by
    rw [show U ^ 31 = U ^ 16 * U ^ 15 from pow_add U 16 15, hU16, hU15, hstep M16 M15 matId32Z4 h16s hI4s h8,
        toMat32Z_matId32Z4, mapR_smul32, smul_smul, mapR_one32]
    norm_num
  have htrace : U.trace = 1 := by
    rw [hU, Matrix.trace_smul]
    have htrZ : ((toMat32Z M).map (Int.cast : ℤ → ℝ)).trace = 4 := by
      have : ((toMat32Z M).map (Int.cast : ℤ → ℝ)).trace = ((toMat32Z M).trace : ℝ) := by
        simp [Matrix.trace, Matrix.diag]
      rw [this, trace_toMat32Z_eq_foldl, htr]; norm_num
    rw [htrZ]; norm_num
  have hUne1 : U ≠ 1 := by
    intro hEq
    have htr32 : (1 : Matrix (Fin 32) (Fin 32) ℝ).trace = 32 := by simp [Matrix.trace, Matrix.diag]
    rw [hEq, htr32] at htrace
    norm_num at htrace
  have hord : orderOf U = 31 := by
    have hdvd : orderOf U ∣ 31 := orderOf_dvd_of_pow_eq_one hU31
    have hp : Nat.Prime 31 := by decide
    rcases hp.eq_one_or_self_of_dvd _ hdvd with h1o | h31o
    · exact (hUne1 (orderOf_eq_one_iff.mp h1o)).elim
    · exact h31o
  exact ⟨hU31, hUne1, hord, htrace⟩

private def D_M2 : List (List ℤ) := [
    [1, -1, -1, -1, -1, -1, 1, -1, 1, -1, 1, 1, -1, -1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [-1, 1, 1, 1, -1, -1, 1, -1, 1, -1, 1, 1, 1, 1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, -1, -1, -1, -1, -1, 1, -1, 1, 1, 1, -1, -1, 1, -1],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, -1, -1, 1, 1, 1, -1, 1, -1, -1, -1, -1, -1, 1, -1],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, -1, -1, 1, -1, -1, -1, -1, 1, -1, 1, -1, -1, -1],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 1, -1, 1, -1, -1, -1, -1, 1, -1, -1, 1, 1, 1],
    [1, 1, -1, 1, 1, -1, -1, -1, -1, -1, -1, 1, -1, 1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, 1, -1, 1, -1, 1, 1, 1, 1, 1, 1, -1, -1, 1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [-1, -1, 1, -1, -1, 1, 1, 1, -1, -1, -1, 1, -1, 1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [-1, -1, 1, -1, 1, -1, -1, -1, 1, 1, 1, -1, -1, 1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, -1, -1, 1, -1, -1, 1, 1, -1, 1, -1, 1, 1, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 1, -1, 1, -1, -1, 1, 1, -1, 1, 1, -1, -1, -1],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 1, 1, 1, 1, 1, -1, -1, 1, 1, 1, -1, -1, 1, -1],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 1, 1, -1, -1, -1, 1, 1, -1, -1, -1, -1, -1, 1, -1],
    [1, -1, -1, -1, -1, -1, 1, -1, -1, 1, -1, -1, 1, 1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [-1, 1, 1, 1, -1, -1, 1, -1, -1, 1, -1, -1, -1, -1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, -1, 1, 1, -1, -1, -1, 1, -1, 1, 1, 1, 1, 1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, -1, 1, 1, 1, 1, 1, -1, 1, -1, -1, -1, 1, 1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 1, 1, -1, -1, 1, -1, 1, -1, 1, 1, 1, 1, 1, -1],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, -1, -1, -1, -1, 1, -1, 1, -1, 1, 1, -1, -1, -1, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 1, -1, 1, -1, -1, -1, -1, -1, -1, 1, 1, -1, 1, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 1, -1, -1, 1, 1, 1, 1, 1, 1, -1, 1, -1, 1, 1],
    [-1, -1, -1, 1, -1, 1, -1, -1, -1, -1, 1, -1, -1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, 1, 1, -1, -1, 1, -1, -1, -1, -1, 1, -1, 1, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [-1, -1, -1, 1, -1, 1, -1, -1, 1, 1, -1, 1, 1, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, 1, 1, -1, -1, 1, -1, -1, 1, 1, -1, 1, -1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, -1, 1, -1, 1, 1, 1, -1, -1, -1, 1, 1, -1, 1, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, -1, 1, 1, -1, -1, -1, 1, 1, 1, -1, 1, -1, 1, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 1, 1, -1, -1, 1, -1, -1, 1, -1, -1, -1, -1, -1, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, -1, -1, -1, -1, 1, -1, -1, 1, -1, -1, 1, 1, 1, -1],
    [-1, 1, -1, -1, 1, 1, 1, -1, -1, 1, 1, 1, 1, 1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [-1, 1, -1, -1, -1, -1, -1, 1, 1, -1, -1, -1, 1, 1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  ]
private def D_M4 : List (List ℤ) := [
    [0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 1, -1, -1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, -1, 1, 1, 1, -1, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 1, 1, 1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, -1, 1, -1, -1, 1, -1],
    [1, 1, 1, -1, 1, 1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, -1, 1, 1, 1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    [-1, -1, -1, 1, 1, 1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 1, -1, 1, 1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, -1, 1, 1, 1, -1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 1, 1, -1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    [-1, 1, -1, -1, 1, -1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, -1, -1, -1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 1, 1, 1, -1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, -1, -1, 1, -1, -1, -1],
    [0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 1, 1, -1, 1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, -1, -1, -1, 1, 1, 1],
    [1, 1, -1, 1, 1, 1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 1, -1, -1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    [-1, -1, 1, -1, 1, 1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, -1, -1, -1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, -1, 1, 1, 1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, -1, 1, 1, 1, -1],
    [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, -1, 1, -1, -1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, -1, -1, -1, -1, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 1, 1, -1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 1, 1, 1, -1, 1, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 1, 1, 1, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 1, 1, -1, 1, -1, -1],
    [1, -1, -1, -1, 1, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 1, 1, 1, -1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    [-1, 1, 1, 1, 1, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, -1, -1, 1, -1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, -1, -1, -1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, -1, 1, -1, -1, 1, -1],
    [0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 1, -1, -1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 1, -1, -1, -1, 1, -1],
    [-1, -1, -1, 1, 1, 1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, -1, 1, -1, -1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0],
    [-1, -1, -1, 1, -1, -1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, -1, 1, 1, 1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    [-1, 1, -1, -1, 1, -1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 1, 1, 1, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0],
    [-1, 1, -1, -1, -1, 1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 1, 1, -1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, -1, 1, -1, -1, 1, -1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, -1, -1, -1, 1, 1, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 1, 1, 1, -1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 1, 1, -1, 1, 1, 1],
    [-1, -1, 1, -1, 1, 1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 1, 1, 1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0],
    [-1, -1, 1, -1, -1, -1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 1, -1, -1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 1, -1, 1, 1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, -1, -1, -1, -1, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, -1, 1, 1, 1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 1, -1, -1, -1, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 1, -1, -1, -1, -1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 1, 1, -1, 1, -1, -1],
    [0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 1, 1, -1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, -1, -1, -1, 1, -1, -1],
    [-1, 1, 1, 1, 1, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 1, 1, -1, 1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0],
    [-1, 1, 1, 1, -1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 1, 1, 1, -1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0]
  ]
private def D_M8 : List (List ℤ) := [
    [-1, 0, 1, 0, -1, 0, 1, 0, 1, 0, -1, 0, -1, 0, 1, 0, -1, 0, -1, 0, 1, 0, 1, 0, -1, 0, -1, 0, -1, 0, -1, 0],
    [0, -1, 0, -1, 0, -1, 0, -1, 0, 1, 0, 1, 0, -1, 0, -1, 0, -1, 0, 1, 0, 1, 0, -1, 0, -1, 0, 1, 0, -1, 0, 1],
    [0, 1, 0, -1, 0, -1, 0, 1, 0, -1, 0, 1, 0, -1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, -1, 0, -1],
    [-1, 0, -1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, -1, 0, 1, 0, -1, 0, 1, 0, -1, 0, 1, 0, 1, 0, -1, 0],
    [0, -1, 0, 1, 0, 1, 0, -1, 0, -1, 0, 1, 0, -1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, -1, 0, -1, 0, 1, 0, 1],
    [1, 0, 1, 0, -1, 0, -1, 0, 1, 0, 1, 0, 1, 0, 1, 0, -1, 0, 1, 0, -1, 0, 1, 0, 1, 0, -1, 0, -1, 0, 1, 0],
    [1, 0, -1, 0, 1, 0, -1, 0, 1, 0, -1, 0, -1, 0, 1, 0, -1, 0, -1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0],
    [0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, -1, 0, -1, 0, -1, 0, 1, 0, 1, 0, -1, 0, 1, 0, -1, 0, 1, 0, -1],
    [0, -1, 0, 1, 0, -1, 0, 1, 0, -1, 0, 1, 0, 1, 0, -1, 0, -1, 0, -1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1],
    [1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, -1, 0, -1, 0, 1, 0, -1, 0, -1, 0, 1, 0, -1, 0, 1, 0, -1, 0, 1, 0],
    [-1, 0, 1, 0, 1, 0, -1, 0, -1, 0, 1, 0, -1, 0, 1, 0, -1, 0, -1, 0, -1, 0, -1, 0, 1, 0, 1, 0, -1, 0, -1, 0],
    [0, -1, 0, -1, 0, 1, 0, 1, 0, -1, 0, -1, 0, -1, 0, -1, 0, -1, 0, 1, 0, -1, 0, 1, 0, 1, 0, -1, 0, -1, 0, 1],
    [-1, 0, 1, 0, 1, 0, -1, 0, 1, 0, -1, 0, 1, 0, -1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, -1, 0, -1, 0],
    [0, -1, 0, -1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, -1, 0, 1, 0, -1, 0, 1, 0, -1, 0, -1, 0, 1],
    [0, -1, 0, 1, 0, -1, 0, 1, 0, 1, 0, -1, 0, -1, 0, 1, 0, 1, 0, 1, 0, -1, 0, -1, 0, 1, 0, 1, 0, 1, 0, 1],
    [1, 0, 1, 0, 1, 0, 1, 0, -1, 0, -1, 0, 1, 0, 1, 0, -1, 0, 1, 0, 1, 0, -1, 0, -1, 0, 1, 0, -1, 0, 1, 0],
    [-1, 0, 1, 0, 1, 0, -1, 0, 1, 0, -1, 0, 1, 0, -1, 0, -1, 0, -1, 0, -1, 0, -1, 0, -1, 0, -1, 0, 1, 0, 1, 0],
    [0, 1, 0, 1, 0, -1, 0, -1, 0, -1, 0, -1, 0, -1, 0, -1, 0, 1, 0, -1, 0, 1, 0, -1, 0, 1, 0, -1, 0, -1, 0, 1],
    [0, -1, 0, 1, 0, -1, 0, 1, 0, 1, 0, -1, 0, -1, 0, 1, 0, -1, 0, -1, 0, 1, 0, 1, 0, -1, 0, -1, 0, -1, 0, -1],
    [-1, 0, -1, 0, -1, 0, -1, 0, 1, 0, 1, 0, -1, 0, -1, 0, -1, 0, 1, 0, 1, 0, -1, 0, -1, 0, 1, 0, -1, 0, 1, 0],
    [0, -1, 0, 1, 0, -1, 0, 1, 0, -1, 0, 1, 0, 1, 0, -1, 0, 1, 0, 1, 0, -1, 0, -1, 0, -1, 0, -1, 0, -1, 0, -1],
    [-1, 0, -1, 0, -1, 0, -1, 0, -1, 0, -1, 0, 1, 0, 1, 0, 1, 0, -1, 0, -1, 0, 1, 0, -1, 0, 1, 0, -1, 0, 1, 0],
    [-1, 0, 1, 0, 1, 0, -1, 0, -1, 0, 1, 0, -1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, -1, 0, -1, 0, 1, 0, 1, 0],
    [0, 1, 0, 1, 0, -1, 0, -1, 0, 1, 0, 1, 0, 1, 0, 1, 0, -1, 0, 1, 0, -1, 0, 1, 0, 1, 0, -1, 0, -1, 0, 1],
    [0, 1, 0, -1, 0, -1, 0, 1, 0, 1, 0, -1, 0, 1, 0, -1, 0, 1, 0, 1, 0, 1, 0, 1, 0, -1, 0, -1, 0, 1, 0, 1],
    [1, 0, 1, 0, -1, 0, -1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, -1, 0, 1, 0, -1, 0, -1, 0, 1, 0, 1, 0, -1, 0],
    [-1, 0, 1, 0, -1, 0, 1, 0, -1, 0, 1, 0, 1, 0, -1, 0, -1, 0, -1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0],
    [0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, -1, 0, -1, 0, 1, 0, -1, 0, -1, 0, 1, 0, -1, 0, 1, 0, -1, 0, 1],
    [1, 0, -1, 0, 1, 0, -1, 0, -1, 0, 1, 0, 1, 0, -1, 0, -1, 0, -1, 0, 1, 0, 1, 0, -1, 0, -1, 0, -1, 0, -1, 0],
    [0, -1, 0, -1, 0, -1, 0, -1, 0, 1, 0, 1, 0, -1, 0, -1, 0, 1, 0, -1, 0, -1, 0, 1, 0, 1, 0, -1, 0, 1, 0, -1],
    [0, -1, 0, 1, 0, 1, 0, -1, 0, 1, 0, -1, 0, 1, 0, -1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, -1, 0, -1],
    [-1, 0, -1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, -1, 0, 1, 0, -1, 0, 1, 0, -1, 0, -1, 0, 1, 0]
  ]
private def D_M16 : List (List ℤ) := [
    [1, 0, -1, 0, 0, -1, 0, 1, 0, -1, 0, 1, -1, 0, 1, 0, 1, 0, 1, 0, 0, -1, 0, -1, 0, 1, 0, 1, 1, 0, 1, 0],
    [-1, 0, -1, 0, 0, 1, 0, 1, 0, -1, 0, -1, -1, 0, -1, 0, 1, 0, -1, 0, 0, -1, 0, 1, 0, -1, 0, 1, -1, 0, 1, 0],
    [0, 1, 0, 1, -1, 0, -1, 0, -1, 0, -1, 0, 0, -1, 0, -1, 0, -1, 0, 1, 1, 0, -1, 0, -1, 0, 1, 0, 0, -1, 0, 1],
    [0, -1, 0, 1, 1, 0, -1, 0, -1, 0, 1, 0, 0, -1, 0, 1, 0, -1, 0, -1, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1],
    [-1, 0, -1, 0, 0, -1, 0, -1, 0, -1, 0, -1, 1, 0, 1, 0, -1, 0, 1, 0, 0, -1, 0, 1, 0, 1, 0, -1, -1, 0, 1, 0],
    [-1, 0, 1, 0, 0, -1, 0, 1, 0, 1, 0, -1, -1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, -1, 0, -1, 0],
    [0, -1, 0, 1, -1, 0, 1, 0, -1, 0, 1, 0, 0, 1, 0, -1, 0, 1, 0, 1, 1, 0, 1, 0, -1, 0, -1, 0, 0, 1, 0, 1],
    [0, -1, 0, -1, -1, 0, -1, 0, 1, 0, 1, 0, 0, -1, 0, -1, 0, -1, 0, 1, -1, 0, 1, 0, -1, 0, 1, 0, 0, 1, 0, -1],
    [-1, 0, -1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0, -1, 0, 0, -1, 0, 1, 0, 1, 0, -1, 1, 0, -1, 0],
    [-1, 0, 1, 0, 0, 1, 0, -1, 0, -1, 0, 1, -1, 0, 1, 0, -1, 0, -1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0],
    [0, 1, 0, -1, -1, 0, 1, 0, -1, 0, 1, 0, 0, -1, 0, 1, 0, 1, 0, 1, -1, 0, -1, 0, 1, 0, 1, 0, 0, 1, 0, 1],
    [0, 1, 0, 1, -1, 0, -1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, -1, 0, 1, 1, 0, -1, 0, 1, 0, -1, 0, 0, 1, 0, -1],
    [-1, 0, 1, 0, 0, -1, 0, 1, 0, -1, 0, 1, 1, 0, -1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, -1, 0, -1, 1, 0, 1, 0],
    [1, 0, 1, 0, 0, 1, 0, 1, 0, -1, 0, -1, 1, 0, 1, 0, 1, 0, -1, 0, 0, 1, 0, -1, 0, 1, 0, -1, -1, 0, 1, 0],
    [0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 0, -1, 0, -1, 0, 1, 0, -1, 1, 0, -1, 0, -1, 0, 1, 0, 0, 1, 0, -1],
    [0, -1, 0, 1, -1, 0, 1, 0, 1, 0, -1, 0, 0, -1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 0, -1, 0, -1],
    [1, 0, -1, 0, 0, 1, 0, -1, 0, -1, 0, 1, 1, 0, -1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, -1, 0, -1, 0],
    [-1, 0, -1, 0, 0, -1, 0, -1, 0, -1, 0, -1, 1, 0, 1, 0, 1, 0, -1, 0, 0, 1, 0, -1, 0, -1, 0, 1, 1, 0, -1, 0],
    [0, 1, 0, 1, 1, 0, 1, 0, -1, 0, -1, 0, 0, 1, 0, 1, 0, -1, 0, 1, -1, 0, 1, 0, -1, 0, 1, 0, 0, 1, 0, -1],
    [0, -1, 0, 1, -1, 0, 1, 0, -1, 0, 1, 0, 0, 1, 0, -1, 0, -1, 0, -1, -1, 0, -1, 0, 1, 0, 1, 0, 0, -1, 0, -1],
    [-1, 0, -1, 0, 0, 1, 0, 1, 0, -1, 0, -1, -1, 0, -1, 0, -1, 0, 1, 0, 0, 1, 0, -1, 0, 1, 0, -1, 1, 0, -1, 0],
    [-1, 0, 1, 0, 0, 1, 0, -1, 0, 1, 0, -1, 1, 0, -1, 0, 1, 0, 1, 0, 0, -1, 0, -1, 0, 1, 0, 1, 1, 0, 1, 0],
    [0, -1, 0, 1, 1, 0, -1, 0, -1, 0, 1, 0, 0, -1, 0, 1, 0, 1, 0, 1, -1, 0, -1, 0, -1, 0, -1, 0, 0, -1, 0, -1],
    [0, -1, 0, -1, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, -1, 0, 1, 1, 0, -1, 0, -1, 0, 1, 0, 0, -1, 0, 1],
    [-1, 0, -1, 0, 0, -1, 0, -1, 0, 1, 0, 1, -1, 0, -1, 0, 1, 0, -1, 0, 0, 1, 0, -1, 0, 1, 0, -1, -1, 0, 1, 0],
    [-1, 0, 1, 0, 0, -1, 0, 1, 0, -1, 0, 1, 1, 0, -1, 0, -1, 0, -1, 0, 0, -1, 0, -1, 0, 1, 0, 1, -1, 0, -1, 0],
    [0, 1, 0, -1, 1, 0, -1, 0, -1, 0, 1, 0, 0, 1, 0, -1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 0, -1, 0, -1],
    [0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 0, -1, 0, -1, 0, -1, 0, 1, -1, 0, 1, 0, 1, 0, -1, 0, 0, -1, 0, 1],
    [-1, 0, 1, 0, 0, 1, 0, -1, 0, -1, 0, 1, -1, 0, 1, 0, 1, 0, 1, 0, 0, -1, 0, -1, 0, -1, 0, -1, -1, 0, -1, 0],
    [1, 0, 1, 0, 0, -1, 0, -1, 0, -1, 0, -1, -1, 0, -1, 0, 1, 0, -1, 0, 0, -1, 0, 1, 0, 1, 0, -1, 1, 0, -1, 0],
    [0, 1, 0, 1, -1, 0, -1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, -1, -1, 0, 1, 0, -1, 0, 1, 0, 0, -1, 0, 1],
    [0, -1, 0, 1, 1, 0, -1, 0, 1, 0, -1, 0, 0, 1, 0, -1, 0, 1, 0, 1, -1, 0, -1, 0, 1, 0, 1, 0, 0, 1, 0, 1]
  ]
private def D_M3 : List (List ℤ) := [
    [0, -1, 0, 1, -1, 0, 1, 0, 0, -1, 0, 1, -1, 0, 1, 0, 1, 0, -1, 0, 0, 1, 0, -1, 1, 0, -1, 0, 0, 1, 0, -1],
    [0, -1, 0, -1, -1, 0, -1, 0, 0, -1, 0, -1, -1, 0, -1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1],
    [-1, 0, -1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, -1, 0, -1, 0, 1, 0, 1, -1, 0, -1, 0, 0, -1, 0, -1, 1, 0, 1, 0],
    [-1, 0, 1, 0, 0, 1, 0, -1, 1, 0, -1, 0, 0, -1, 0, 1, 0, 1, 0, -1, -1, 0, 1, 0, 0, -1, 0, 1, 1, 0, -1, 0],
    [0, 1, 0, 1, 1, 0, 1, 0, 0, -1, 0, -1, -1, 0, -1, 0, 1, 0, 1, 0, 0, 1, 0, 1, -1, 0, -1, 0, 0, -1, 0, -1],
    [0, 1, 0, -1, 1, 0, -1, 0, 0, -1, 0, 1, -1, 0, 1, 0, 1, 0, -1, 0, 0, 1, 0, -1, -1, 0, 1, 0, 0, -1, 0, 1],
    [1, 0, -1, 0, 0, -1, 0, 1, 1, 0, -1, 0, 0, -1, 0, 1, 0, 1, 0, -1, -1, 0, 1, 0, 0, 1, 0, -1, -1, 0, 1, 0],
    [1, 0, 1, 0, 0, -1, 0, -1, 1, 0, 1, 0, 0, -1, 0, -1, 0, 1, 0, 1, -1, 0, -1, 0, 0, 1, 0, 1, -1, 0, -1, 0],
    [1, 0, 1, 0, 0, 1, 0, 1, -1, 0, -1, 0, 0, -1, 0, -1, 0, -1, 0, -1, -1, 0, -1, 0, 0, 1, 0, 1, 1, 0, 1, 0],
    [-1, 0, 1, 0, 0, -1, 0, 1, 1, 0, -1, 0, 0, 1, 0, -1, 0, 1, 0, -1, 1, 0, -1, 0, 0, -1, 0, 1, -1, 0, 1, 0],
    [0, -1, 0, 1, 1, 0, -1, 0, 0, -1, 0, 1, 1, 0, -1, 0, 1, 0, -1, 0, 0, -1, 0, 1, 1, 0, -1, 0, 0, -1, 0, 1],
    [0, 1, 0, 1, -1, 0, -1, 0, 0, 1, 0, 1, -1, 0, -1, 0, -1, 0, -1, 0, 0, 1, 0, 1, -1, 0, -1, 0, 0, 1, 0, 1],
    [-1, 0, 1, 0, 0, -1, 0, 1, -1, 0, 1, 0, 0, -1, 0, 1, 0, -1, 0, 1, -1, 0, 1, 0, 0, -1, 0, 1, -1, 0, 1, 0],
    [1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0],
    [0, 1, 0, 1, -1, 0, -1, 0, 0, -1, 0, -1, 1, 0, 1, 0, 1, 0, 1, 0, 0, -1, 0, -1, -1, 0, -1, 0, 0, 1, 0, 1],
    [0, -1, 0, 1, 1, 0, -1, 0, 0, 1, 0, -1, -1, 0, 1, 0, -1, 0, 1, 0, 0, 1, 0, -1, 1, 0, -1, 0, 0, -1, 0, 1],
    [0, 1, 0, 1, -1, 0, -1, 0, 0, 1, 0, 1, -1, 0, -1, 0, 1, 0, 1, 0, 0, -1, 0, -1, 1, 0, 1, 0, 0, -1, 0, -1],
    [0, -1, 0, 1, 1, 0, -1, 0, 0, -1, 0, 1, 1, 0, -1, 0, -1, 0, 1, 0, 0, 1, 0, -1, -1, 0, 1, 0, 0, 1, 0, -1],
    [1, 0, -1, 0, 0, 1, 0, -1, -1, 0, 1, 0, 0, -1, 0, 1, 0, 1, 0, -1, 1, 0, -1, 0, 0, -1, 0, 1, -1, 0, 1, 0],
    [-1, 0, -1, 0, 0, -1, 0, -1, 1, 0, 1, 0, 0, 1, 0, 1, 0, -1, 0, -1, -1, 0, -1, 0, 0, 1, 0, 1, 1, 0, 1, 0],
    [0, -1, 0, 1, 1, 0, -1, 0, 0, 1, 0, -1, -1, 0, 1, 0, 1, 0, -1, 0, 0, -1, 0, 1, -1, 0, 1, 0, 0, 1, 0, -1],
    [0, 1, 0, 1, -1, 0, -1, 0, 0, -1, 0, -1, 1, 0, 1, 0, -1, 0, -1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, -1, 0, -1],
    [-1, 0, -1, 0, 0, -1, 0, -1, -1, 0, -1, 0, 0, -1, 0, -1, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0],
    [1, 0, -1, 0, 0, 1, 0, -1, 1, 0, -1, 0, 0, 1, 0, -1, 0, -1, 0, 1, -1, 0, 1, 0, 0, -1, 0, 1, -1, 0, 1, 0],
    [-1, 0, 1, 0, 0, 1, 0, -1, 1, 0, -1, 0, 0, -1, 0, 1, 0, -1, 0, 1, 1, 0, -1, 0, 0, 1, 0, -1, -1, 0, 1, 0],
    [-1, 0, -1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, -1, 0, -1, 0, -1, 0, -1, 1, 0, 1, 0, 0, 1, 0, 1, -1, 0, -1, 0],
    [0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1],
    [0, 1, 0, -1, 1, 0, -1, 0, 0, 1, 0, -1, 1, 0, -1, 0, 1, 0, -1, 0, 0, 1, 0, -1, 1, 0, -1, 0, 0, 1, 0, -1],
    [1, 0, 1, 0, 0, -1, 0, -1, 1, 0, 1, 0, 0, -1, 0, -1, 0, -1, 0, -1, 1, 0, 1, 0, 0, -1, 0, -1, 1, 0, 1, 0],
    [1, 0, -1, 0, 0, -1, 0, 1, 1, 0, -1, 0, 0, -1, 0, 1, 0, -1, 0, 1, 1, 0, -1, 0, 0, -1, 0, 1, 1, 0, -1, 0],
    [0, -1, 0, 1, -1, 0, 1, 0, 0, 1, 0, -1, 1, 0, -1, 0, 1, 0, -1, 0, 0, 1, 0, -1, -1, 0, 1, 0, 0, -1, 0, 1],
    [0, -1, 0, -1, -1, 0, -1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, -1, 0, -1, 0, 0, -1, 0, -1]
  ]
private def D_M7 : List (List ℤ) := [
    [0, 0, -1, -1, 0, 0, -1, -1, 1, 1, 0, 0, -1, -1, 0, 0, -1, -1, 0, 0, 1, 1, 0, 0, 0, 0, -1, -1, 0, 0, -1, -1],
    [-1, 1, 0, 0, -1, 1, 0, 0, 0, 0, 1, -1, 0, 0, -1, 1, 0, 0, -1, 1, 0, 0, 1, -1, -1, 1, 0, 0, -1, 1, 0, 0],
    [0, 0, -1, 1, 0, 0, -1, 1, 1, -1, 0, 0, -1, 1, 0, 0, 1, -1, 0, 0, -1, 1, 0, 0, 0, 0, 1, -1, 0, 0, 1, -1],
    [1, 1, 0, 0, 1, 1, 0, 0, 0, 0, -1, -1, 0, 0, 1, 1, 0, 0, -1, -1, 0, 0, 1, 1, -1, -1, 0, 0, -1, -1, 0, 0],
    [0, 0, -1, 1, 0, 0, 1, -1, 1, -1, 0, 0, 1, -1, 0, 0, -1, 1, 0, 0, -1, 1, 0, 0, 0, 0, -1, 1, 0, 0, 1, -1],
    [1, 1, 0, 0, -1, -1, 0, 0, 0, 0, -1, -1, 0, 0, -1, -1, 0, 0, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, -1, -1, 0, 0],
    [0, 0, 1, 1, 0, 0, -1, -1, -1, -1, 0, 0, -1, -1, 0, 0, -1, -1, 0, 0, -1, -1, 0, 0, 0, 0, -1, -1, 0, 0, 1, 1],
    [1, -1, 0, 0, -1, 1, 0, 0, 0, 0, -1, 1, 0, 0, -1, 1, 0, 0, -1, 1, 0, 0, -1, 1, -1, 1, 0, 0, 1, -1, 0, 0],
    [0, 0, 1, -1, 0, 0, 1, -1, 1, -1, 0, 0, -1, 1, 0, 0, 1, -1, 0, 0, -1, 1, 0, 0, 0, 0, -1, 1, 0, 0, -1, 1],
    [1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, -1, -1, 0, 0, 1, 1, 0, 0, -1, -1, -1, -1, 0, 0, -1, -1, 0, 0],
    [0, 0, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, -1, -1, 0, 0, -1, -1, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1],
    [-1, 1, 0, 0, -1, 1, 0, 0, 0, 0, -1, 1, 0, 0, 1, -1, 0, 0, 1, -1, 0, 0, -1, 1, -1, 1, 0, 0, -1, 1, 0, 0],
    [0, 0, 1, 1, 0, 0, -1, -1, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, -1, -1, 0, 0, 1, 1],
    [-1, 1, 0, 0, 1, -1, 0, 0, 0, 0, -1, 1, 0, 0, -1, 1, 0, 0, -1, 1, 0, 0, -1, 1, 1, -1, 0, 0, -1, 1, 0, 0],
    [0, 0, -1, 1, 0, 0, 1, -1, -1, 1, 0, 0, -1, 1, 0, 0, 1, -1, 0, 0, 1, -1, 0, 0, 0, 0, -1, 1, 0, 0, 1, -1],
    [-1, -1, 0, 0, 1, 1, 0, 0, 0, 0, -1, -1, 0, 0, -1, -1, 0, 0, 1, 1, 0, 0, 1, 1, -1, -1, 0, 0, 1, 1, 0, 0],
    [-1, -1, 0, 0, 1, 1, 0, 0, 0, 0, -1, -1, 0, 0, -1, -1, 0, 0, -1, -1, 0, 0, -1, -1, 1, 1, 0, 0, -1, -1, 0, 0],
    [0, 0, -1, 1, 0, 0, 1, -1, -1, 1, 0, 0, -1, 1, 0, 0, -1, 1, 0, 0, -1, 1, 0, 0, 0, 0, 1, -1, 0, 0, -1, 1],
    [-1, 1, 0, 0, 1, -1, 0, 0, 0, 0, -1, 1, 0, 0, -1, 1, 0, 0, 1, -1, 0, 0, 1, -1, -1, 1, 0, 0, 1, -1, 0, 0],
    [0, 0, 1, 1, 0, 0, -1, -1, 1, 1, 0, 0, 1, 1, 0, 0, -1, -1, 0, 0, -1, -1, 0, 0, 0, 0, 1, 1, 0, 0, -1, -1],
    [1, -1, 0, 0, 1, -1, 0, 0, 0, 0, 1, -1, 0, 0, -1, 1, 0, 0, 1, -1, 0, 0, -1, 1, -1, 1, 0, 0, -1, 1, 0, 0],
    [0, 0, -1, -1, 0, 0, -1, -1, -1, -1, 0, 0, 1, 1, 0, 0, -1, -1, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1],
    [-1, -1, 0, 0, -1, -1, 0, 0, 0, 0, -1, -1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, -1, -1, -1, -1, 0, 0, -1, -1, 0, 0],
    [0, 0, -1, 1, 0, 0, -1, 1, -1, 1, 0, 0, 1, -1, 0, 0, 1, -1, 0, 0, -1, 1, 0, 0, 0, 0, -1, 1, 0, 0, -1, 1],
    [-1, 1, 0, 0, 1, -1, 0, 0, 0, 0, 1, -1, 0, 0, 1, -1, 0, 0, -1, 1, 0, 0, -1, 1, -1, 1, 0, 0, 1, -1, 0, 0],
    [0, 0, -1, -1, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 0, 0, -1, -1, 0, 0, -1, -1, 0, 0, 0, 0, -1, -1, 0, 0, 1, 1],
    [-1, -1, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, -1, -1, 0, 0],
    [0, 0, 1, -1, 0, 0, -1, 1, -1, 1, 0, 0, -1, 1, 0, 0, -1, 1, 0, 0, -1, 1, 0, 0, 0, 0, -1, 1, 0, 0, 1, -1],
    [1, 1, 0, 0, 1, 1, 0, 0, 0, 0, -1, -1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, -1, -1, 1, 1, 0, 0, 1, 1, 0, 0],
    [0, 0, -1, 1, 0, 0, -1, 1, 1, -1, 0, 0, -1, 1, 0, 0, -1, 1, 0, 0, 1, -1, 0, 0, 0, 0, -1, 1, 0, 0, -1, 1],
    [-1, 1, 0, 0, -1, 1, 0, 0, 0, 0, 1, -1, 0, 0, -1, 1, 0, 0, 1, -1, 0, 0, -1, 1, 1, -1, 0, 0, 1, -1, 0, 0],
    [0, 0, -1, -1, 0, 0, -1, -1, 1, 1, 0, 0, -1, -1, 0, 0, 1, 1, 0, 0, -1, -1, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1]
  ]
private def D_M15 : List (List ℤ) := [
    [1, -1, 0, 0, -1, -1, 0, 0, -1, -1, 0, 0, -1, 1, 0, 0, 1, -1, 0, 0, -1, -1, 0, 0, -1, -1, 0, 0, -1, 1, 0, 0],
    [0, 0, 1, -1, 0, 0, -1, -1, 0, 0, 1, 1, 0, 0, 1, -1, 0, 0, 1, -1, 0, 0, -1, -1, 0, 0, 1, 1, 0, 0, 1, -1],
    [-1, -1, 0, 0, -1, 1, 0, 0, -1, 1, 0, 0, 1, 1, 0, 0, -1, -1, 0, 0, -1, 1, 0, 0, -1, 1, 0, 0, 1, 1, 0, 0],
    [0, 0, 1, 1, 0, 0, 1, -1, 0, 0, -1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, -1, 0, 0, -1, 1, 0, 0, 1, 1],
    [0, 0, -1, 1, 0, 0, -1, -1, 0, 0, -1, -1, 0, 0, 1, -1, 0, 0, 1, -1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, -1, 1],
    [-1, 1, 0, 0, -1, -1, 0, 0, 1, 1, 0, 0, -1, 1, 0, 0, 1, -1, 0, 0, 1, 1, 0, 0, -1, -1, 0, 0, 1, -1, 0, 0],
    [0, 0, -1, -1, 0, 0, 1, -1, 0, 0, 1, -1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, -1, 1, 0, 0, -1, 1, 0, 0, -1, -1],
    [1, 1, 0, 0, -1, 1, 0, 0, 1, -1, 0, 0, 1, 1, 0, 0, -1, -1, 0, 0, 1, -1, 0, 0, -1, 1, 0, 0, -1, -1, 0, 0],
    [0, 0, -1, -1, 0, 0, -1, 1, 0, 0, -1, 1, 0, 0, 1, 1, 0, 0, -1, -1, 0, 0, -1, 1, 0, 0, -1, 1, 0, 0, 1, 1],
    [-1, -1, 0, 0, -1, 1, 0, 0, 1, -1, 0, 0, -1, -1, 0, 0, -1, -1, 0, 0, -1, 1, 0, 0, 1, -1, 0, 0, -1, -1, 0, 0],
    [0, 0, -1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, -1, 0, 0, -1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, -1],
    [1, -1, 0, 0, -1, -1, 0, 0, 1, 1, 0, 0, 1, -1, 0, 0, 1, -1, 0, 0, -1, -1, 0, 0, 1, 1, 0, 0, 1, -1, 0, 0],
    [-1, -1, 0, 0, 1, -1, 0, 0, 1, -1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, -1, 1, 0, 0, -1, 1, 0, 0, -1, -1, 0, 0],
    [0, 0, -1, -1, 0, 0, 1, -1, 0, 0, -1, 1, 0, 0, -1, -1, 0, 0, 1, 1, 0, 0, -1, 1, 0, 0, 1, -1, 0, 0, 1, 1],
    [1, -1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, -1, 1, 0, 0, -1, 1, 0, 0, -1, -1, 0, 0, -1, -1, 0, 0, 1, -1, 0, 0],
    [0, 0, -1, 1, 0, 0, -1, -1, 0, 0, 1, 1, 0, 0, -1, 1, 0, 0, 1, -1, 0, 0, 1, 1, 0, 0, -1, -1, 0, 0, 1, -1],
    [1, 1, 0, 0, -1, 1, 0, 0, 1, -1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, -1, 1, 0, 0, 1, -1, 0, 0, 1, 1, 0, 0],
    [0, 0, -1, -1, 0, 0, 1, -1, 0, 0, 1, -1, 0, 0, 1, 1, 0, 0, -1, -1, 0, 0, 1, -1, 0, 0, 1, -1, 0, 0, 1, 1],
    [1, -1, 0, 0, 1, 1, 0, 0, -1, -1, 0, 0, 1, -1, 0, 0, 1, -1, 0, 0, 1, 1, 0, 0, -1, -1, 0, 0, 1, -1, 0, 0],
    [0, 0, 1, -1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, -1, 1, 0, 0, 1, -1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, -1, 1],
    [0, 0, 1, 1, 0, 0, 1, -1, 0, 0, -1, 1, 0, 0, 1, 1, 0, 0, -1, -1, 0, 0, -1, 1, 0, 0, 1, -1, 0, 0, -1, -1],
    [-1, -1, 0, 0, -1, 1, 0, 0, -1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, -1, 0, 0, 1, -1, 0, 0, -1, -1, 0, 0],
    [0, 0, -1, 1, 0, 0, 1, 1, 0, 0, -1, -1, 0, 0, -1, 1, 0, 0, 1, -1, 0, 0, -1, -1, 0, 0, 1, 1, 0, 0, 1, -1],
    [-1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, -1, 0, 0, 1, -1, 0, 0, -1, -1, 0, 0, -1, -1, 0, 0, -1, 1, 0, 0],
    [0, 0, -1, 1, 0, 0, -1, -1, 0, 0, 1, 1, 0, 0, -1, 1, 0, 0, -1, 1, 0, 0, -1, -1, 0, 0, 1, 1, 0, 0, -1, 1],
    [1, -1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, -1, 1, 0, 0, 1, -1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, -1, 1, 0, 0],
    [0, 0, 1, 1, 0, 0, -1, 1, 0, 0, 1, -1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, -1, 1, 0, 0, 1, -1, 0, 0, 1, 1],
    [1, 1, 0, 0, -1, 1, 0, 0, -1, 1, 0, 0, -1, -1, 0, 0, 1, 1, 0, 0, -1, 1, 0, 0, -1, 1, 0, 0, -1, -1, 0, 0],
    [1, -1, 0, 0, -1, -1, 0, 0, 1, 1, 0, 0, 1, -1, 0, 0, -1, 1, 0, 0, 1, 1, 0, 0, -1, -1, 0, 0, -1, 1, 0, 0],
    [0, 0, -1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, -1, 0, 0, 1, -1, 0, 0, -1, -1, 0, 0, -1, -1, 0, 0, -1, 1],
    [1, 1, 0, 0, 1, -1, 0, 0, -1, 1, 0, 0, 1, 1, 0, 0, -1, -1, 0, 0, -1, 1, 0, 0, 1, -1, 0, 0, -1, -1, 0, 0],
    [0, 0, 1, 1, 0, 0, 1, -1, 0, 0, 1, -1, 0, 0, -1, -1, 0, 0, -1, -1, 0, 0, -1, 1, 0, 0, -1, 1, 0, 0, 1, 1]
  ]

private def DZ_M2 : List (List ℤ) := [
    [-1, -1, 1, -1, -1, 1, 1, 1, 1, 1, 1, -1, 1, -1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, 1, -1, 1, -1, 1, 1, 1, 1, 1, 1, -1, -1, 1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 1, 1, -1, 1, 1, 1, 1, -1, 1, -1, 1, 1, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 1, -1, 1, -1, -1, -1, -1, 1, -1, -1, 1, 1, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, -1, -1, -1, -1, -1, 1, -1, 1, 1, 1, -1, -1, 1, -1],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 1, 1, -1, -1, -1, 1, -1, 1, 1, 1, 1, 1, -1, 1],
    [1, -1, -1, -1, -1, -1, 1, -1, 1, -1, 1, 1, -1, -1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, -1, -1, -1, 1, 1, -1, 1, -1, 1, -1, -1, -1, -1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [-1, 1, 1, 1, 1, 1, -1, 1, 1, -1, 1, 1, -1, -1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [-1, 1, 1, 1, -1, -1, 1, -1, -1, 1, -1, -1, -1, -1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, -1, -1, -1, -1, -1, 1, 1, -1, -1, -1, 1, 1, -1, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 1, 1, -1, -1, -1, 1, 1, -1, -1, -1, -1, -1, 1, -1],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, -1, -1, 1, -1, -1, 1, 1, -1, 1, -1, 1, 1, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, -1, 1, -1, 1, 1, -1, -1, 1, -1, -1, 1, 1, 1],
    [-1, -1, 1, -1, -1, 1, 1, 1, -1, -1, -1, 1, -1, 1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, 1, -1, 1, -1, 1, 1, 1, -1, -1, -1, 1, 1, -1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, 1, 1, -1, 1, -1, 1, 1, 1, 1, -1, 1, 1, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, 1, 1, -1, -1, 1, -1, -1, -1, -1, 1, -1, 1, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, -1, 1, -1, 1, 1, 1, 1, 1, 1, -1, -1, 1, -1, -1],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 1, -1, -1, 1, 1, 1, 1, 1, 1, -1, 1, -1, 1, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 1, 1, -1, -1, 1, -1, 1, -1, 1, 1, 1, 1, 1, -1],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 1, 1, 1, 1, -1, 1, -1, 1, -1, -1, 1, 1, 1, -1],
    [1, -1, 1, 1, -1, -1, -1, 1, -1, 1, 1, 1, 1, 1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [-1, 1, -1, -1, -1, -1, -1, 1, -1, 1, 1, 1, -1, -1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, -1, 1, 1, -1, -1, -1, 1, 1, -1, -1, -1, -1, -1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [-1, 1, -1, -1, -1, -1, -1, 1, 1, -1, -1, -1, 1, 1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, -1, -1, 1, 1, -1, 1, 1, -1, 1, 1, 1, 1, 1, -1],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, -1, -1, -1, -1, 1, -1, -1, 1, -1, -1, 1, 1, 1, -1],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, -1, 1, -1, 1, 1, 1, -1, -1, -1, 1, 1, -1, 1, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 1, -1, -1, 1, 1, 1, -1, -1, -1, 1, -1, 1, -1, -1],
    [-1, -1, -1, 1, -1, 1, -1, -1, 1, 1, -1, 1, 1, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [-1, -1, -1, 1, 1, -1, 1, 1, -1, -1, 1, -1, 1, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  ]
private def DZ_M4 : List (List ℤ) := [
    [0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 1, -1, -1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, -1, 1, 1, 1, -1, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, -1, -1, -1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 1, -1, 1, 1, -1, 1],
    [-1, -1, -1, 1, -1, -1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 1, -1, -1, -1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0],
    [-1, -1, -1, 1, 1, 1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 1, -1, 1, 1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    [-1, 1, -1, -1, -1, 1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, -1, -1, 1, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0],
    [-1, 1, -1, -1, 1, -1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, -1, -1, -1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 1, 1, 1, -1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, -1, -1, 1, -1, -1, -1],
    [0, 0, 0, 0, 0, 0, 0, 0, -1, 1, -1, -1, 1, -1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 1, 1, 1, -1, -1, -1],
    [1, 1, -1, 1, 1, 1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 1, -1, -1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, 1, -1, 1, -1, -1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 1, 1, 1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 1, -1, -1, -1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 1, -1, -1, -1, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, -1, 1, -1, -1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, -1, -1, -1, -1, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 1, -1, -1, -1, 1, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, -1, -1, -1, 1, -1, -1],
    [0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 1, 1, 1, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 1, 1, -1, 1, -1, -1],
    [1, -1, -1, -1, 1, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 1, 1, 1, -1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, -1, -1, -1, -1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 1, 1, -1, 1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, -1, -1, -1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, -1, 1, -1, -1, 1, -1],
    [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, -1, 1, 1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, -1, 1, 1, 1, -1, 1],
    [1, 1, 1, -1, -1, -1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 1, -1, 1, 1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    [-1, -1, -1, 1, -1, -1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, -1, 1, 1, 1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, -1, 1, 1, -1, 1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, -1, -1, -1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    [-1, 1, -1, -1, -1, 1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 1, 1, -1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, -1, 1, -1, -1, 1, -1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, -1, -1, -1, 1, 1, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, -1, 1, -1, -1, -1, 1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, -1, -1, 1, -1, -1, -1],
    [-1, -1, 1, -1, 1, 1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 1, 1, 1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, 1, -1, 1, 1, 1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, -1, 1, 1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, -1, 1, -1, -1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 1, 1, 1, 1, -1],
    [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, -1, 1, 1, 1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 1, -1, -1, -1, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 1, 1, 1, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, -1, -1, 1, -1, 1, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 1, 1, -1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, -1, -1, -1, 1, -1, -1],
    [-1, 1, 1, 1, 1, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 1, 1, -1, 1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, -1, -1, -1, 1, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, -1, -1, -1, 1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0]
  ]
private def DZ_M8 : List (List ℤ) := [
    [0, -1, 0, -1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, -1, 0, 1, 0, -1, 0, 1, 0, -1, 0, -1, 0, 1],
    [1, 0, -1, 0, -1, 0, 1, 0, -1, 0, 1, 0, -1, 0, 1, 0, -1, 0, -1, 0, -1, 0, -1, 0, -1, 0, -1, 0, 1, 0, 1, 0],
    [1, 0, 1, 0, 1, 0, 1, 0, -1, 0, -1, 0, 1, 0, 1, 0, -1, 0, 1, 0, 1, 0, -1, 0, -1, 0, 1, 0, -1, 0, 1, 0],
    [0, 1, 0, -1, 0, 1, 0, -1, 0, -1, 0, 1, 0, 1, 0, -1, 0, -1, 0, -1, 0, 1, 0, 1, 0, -1, 0, -1, 0, -1, 0, -1],
    [1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, -1, 0, -1, 0, 1, 0, -1, 0, -1, 0, 1, 0, -1, 0, 1, 0, -1, 0, 1, 0],
    [0, 1, 0, -1, 0, 1, 0, -1, 0, 1, 0, -1, 0, -1, 0, 1, 0, 1, 0, 1, 0, -1, 0, -1, 0, -1, 0, -1, 0, -1, 0, -1],
    [0, -1, 0, -1, 0, 1, 0, 1, 0, -1, 0, -1, 0, -1, 0, -1, 0, -1, 0, 1, 0, -1, 0, 1, 0, 1, 0, -1, 0, -1, 0, 1],
    [1, 0, -1, 0, -1, 0, 1, 0, 1, 0, -1, 0, 1, 0, -1, 0, 1, 0, 1, 0, 1, 0, 1, 0, -1, 0, -1, 0, 1, 0, 1, 0],
    [-1, 0, -1, 0, 1, 0, 1, 0, -1, 0, -1, 0, -1, 0, -1, 0, 1, 0, -1, 0, 1, 0, -1, 0, -1, 0, 1, 0, 1, 0, -1, 0],
    [0, -1, 0, 1, 0, 1, 0, -1, 0, -1, 0, 1, 0, -1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, -1, 0, -1, 0, 1, 0, 1],
    [0, -1, 0, -1, 0, -1, 0, -1, 0, -1, 0, -1, 0, 1, 0, 1, 0, 1, 0, -1, 0, -1, 0, 1, 0, -1, 0, 1, 0, -1, 0, 1],
    [1, 0, -1, 0, 1, 0, -1, 0, 1, 0, -1, 0, -1, 0, 1, 0, -1, 0, -1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0],
    [0, 1, 0, 1, 0, 1, 0, 1, 0, -1, 0, -1, 0, 1, 0, 1, 0, 1, 0, -1, 0, -1, 0, 1, 0, 1, 0, -1, 0, 1, 0, -1],
    [-1, 0, 1, 0, -1, 0, 1, 0, 1, 0, -1, 0, -1, 0, 1, 0, -1, 0, -1, 0, 1, 0, 1, 0, -1, 0, -1, 0, -1, 0, -1, 0],
    [1, 0, 1, 0, -1, 0, -1, 0, -1, 0, -1, 0, -1, 0, -1, 0, 1, 0, -1, 0, 1, 0, -1, 0, 1, 0, -1, 0, -1, 0, 1, 0],
    [0, 1, 0, -1, 0, -1, 0, 1, 0, -1, 0, 1, 0, -1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, -1, 0, -1],
    [0, 1, 0, 1, 0, 1, 0, 1, 0, -1, 0, -1, 0, 1, 0, 1, 0, -1, 0, 1, 0, 1, 0, -1, 0, -1, 0, 1, 0, -1, 0, 1],
    [1, 0, -1, 0, 1, 0, -1, 0, -1, 0, 1, 0, 1, 0, -1, 0, -1, 0, -1, 0, 1, 0, 1, 0, -1, 0, -1, 0, -1, 0, -1, 0],
    [1, 0, 1, 0, -1, 0, -1, 0, -1, 0, -1, 0, -1, 0, -1, 0, -1, 0, 1, 0, -1, 0, 1, 0, -1, 0, 1, 0, 1, 0, -1, 0],
    [0, -1, 0, 1, 0, 1, 0, -1, 0, 1, 0, -1, 0, 1, 0, -1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, -1, 0, -1],
    [-1, 0, -1, 0, 1, 0, 1, 0, -1, 0, -1, 0, -1, 0, -1, 0, -1, 0, 1, 0, -1, 0, 1, 0, 1, 0, -1, 0, -1, 0, 1, 0],
    [0, 1, 0, -1, 0, -1, 0, 1, 0, 1, 0, -1, 0, 1, 0, -1, 0, 1, 0, 1, 0, 1, 0, 1, 0, -1, 0, -1, 0, 1, 0, 1],
    [0, -1, 0, -1, 0, -1, 0, -1, 0, -1, 0, -1, 0, 1, 0, 1, 0, -1, 0, 1, 0, 1, 0, -1, 0, 1, 0, -1, 0, 1, 0, -1],
    [-1, 0, 1, 0, -1, 0, 1, 0, -1, 0, 1, 0, 1, 0, -1, 0, -1, 0, -1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0],
    [-1, 0, -1, 0, -1, 0, -1, 0, -1, 0, -1, 0, 1, 0, 1, 0, 1, 0, -1, 0, -1, 0, 1, 0, -1, 0, 1, 0, -1, 0, 1, 0],
    [0, 1, 0, -1, 0, 1, 0, -1, 0, 1, 0, -1, 0, -1, 0, 1, 0, -1, 0, -1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1],
    [0, 1, 0, 1, 0, -1, 0, -1, 0, 1, 0, 1, 0, 1, 0, 1, 0, -1, 0, 1, 0, -1, 0, 1, 0, 1, 0, -1, 0, -1, 0, 1],
    [1, 0, -1, 0, -1, 0, 1, 0, 1, 0, -1, 0, 1, 0, -1, 0, -1, 0, -1, 0, -1, 0, -1, 0, 1, 0, 1, 0, -1, 0, -1, 0],
    [0, 1, 0, 1, 0, -1, 0, -1, 0, -1, 0, -1, 0, -1, 0, -1, 0, 1, 0, -1, 0, 1, 0, -1, 0, 1, 0, -1, 0, -1, 0, 1],
    [1, 0, -1, 0, -1, 0, 1, 0, -1, 0, 1, 0, -1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, -1, 0, -1, 0],
    [-1, 0, -1, 0, -1, 0, -1, 0, 1, 0, 1, 0, -1, 0, -1, 0, -1, 0, 1, 0, 1, 0, -1, 0, -1, 0, 1, 0, -1, 0, 1, 0],
    [0, 1, 0, -1, 0, 1, 0, -1, 0, -1, 0, 1, 0, 1, 0, -1, 0, 1, 0, 1, 0, -1, 0, -1, 0, 1, 0, 1, 0, 1, 0, 1]
  ]
private def DZ_M16 : List (List ℤ) := [
    [0, 1, 0, -1, 1, 0, -1, 0, 1, 0, -1, 0, 0, -1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, -1, 0, -1, 0, 0, 1, 0, 1],
    [0, -1, 0, -1, -1, 0, -1, 0, 1, 0, 1, 0, 0, -1, 0, -1, 0, 1, 0, -1, 1, 0, -1, 0, 1, 0, -1, 0, 0, -1, 0, 1],
    [1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, -1, 0, -1, 0, -1, 0, 1, 0, 0, -1, 0, 1, 0, 1, 0, -1, -1, 0, 1, 0],
    [-1, 0, 1, 0, 0, -1, 0, 1, 0, 1, 0, -1, -1, 0, 1, 0, -1, 0, -1, 0, 0, -1, 0, -1, 0, -1, 0, -1, 1, 0, 1, 0],
    [0, -1, 0, -1, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, -1, 0, 1, 1, 0, -1, 0, -1, 0, 1, 0, 0, -1, 0, 1],
    [0, -1, 0, 1, 1, 0, -1, 0, -1, 0, 1, 0, 0, -1, 0, 1, 0, 1, 0, 1, -1, 0, -1, 0, -1, 0, -1, 0, 0, -1, 0, -1],
    [-1, 0, 1, 0, 0, 1, 0, -1, 0, 1, 0, -1, 1, 0, -1, 0, 1, 0, 1, 0, 0, -1, 0, -1, 0, 1, 0, 1, 1, 0, 1, 0],
    [-1, 0, -1, 0, 0, 1, 0, 1, 0, -1, 0, -1, -1, 0, -1, 0, -1, 0, 1, 0, 0, 1, 0, -1, 0, 1, 0, -1, 1, 0, -1, 0],
    [0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 0, -1, 0, -1, 0, -1, 0, 1, -1, 0, 1, 0, 1, 0, -1, 0, 0, -1, 0, 1],
    [0, 1, 0, -1, 1, 0, -1, 0, -1, 0, 1, 0, 0, 1, 0, -1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 0, -1, 0, -1],
    [-1, 0, 1, 0, 0, -1, 0, 1, 0, -1, 0, 1, 1, 0, -1, 0, -1, 0, -1, 0, 0, -1, 0, -1, 0, 1, 0, 1, -1, 0, -1, 0],
    [-1, 0, -1, 0, 0, -1, 0, -1, 0, 1, 0, 1, -1, 0, -1, 0, 1, 0, -1, 0, 0, 1, 0, -1, 0, 1, 0, -1, -1, 0, 1, 0],
    [0, 1, 0, -1, -1, 0, 1, 0, -1, 0, 1, 0, 0, -1, 0, 1, 0, -1, 0, -1, 1, 0, 1, 0, -1, 0, -1, 0, 0, -1, 0, -1],
    [0, -1, 0, -1, 1, 0, 1, 0, -1, 0, -1, 0, 0, -1, 0, -1, 0, -1, 0, 1, 1, 0, -1, 0, 1, 0, -1, 0, 0, 1, 0, -1],
    [-1, 0, -1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, -1, 0, 1, 0, 0, 1, 0, -1, 0, -1, 0, 1, -1, 0, 1, 0],
    [1, 0, -1, 0, 0, -1, 0, 1, 0, 1, 0, -1, 1, 0, -1, 0, -1, 0, -1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0],
    [0, 1, 0, -1, -1, 0, 1, 0, 1, 0, -1, 0, 0, 1, 0, -1, 0, 1, 0, 1, -1, 0, -1, 0, -1, 0, -1, 0, 0, -1, 0, -1],
    [0, -1, 0, -1, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, -1, -1, 0, 1, 0, 1, 0, -1, 0, 0, 1, 0, -1],
    [1, 0, 1, 0, 0, -1, 0, -1, 0, 1, 0, 1, 1, 0, 1, 0, -1, 0, 1, 0, 0, 1, 0, -1, 0, 1, 0, -1, 1, 0, -1, 0],
    [-1, 0, 1, 0, 0, 1, 0, -1, 0, 1, 0, -1, 1, 0, -1, 0, -1, 0, -1, 0, 0, 1, 0, 1, 0, -1, 0, -1, -1, 0, -1, 0],
    [0, -1, 0, -1, -1, 0, -1, 0, 1, 0, 1, 0, 0, -1, 0, -1, 0, -1, 0, 1, -1, 0, 1, 0, -1, 0, 1, 0, 0, 1, 0, -1],
    [0, -1, 0, 1, -1, 0, 1, 0, -1, 0, 1, 0, 0, 1, 0, -1, 0, 1, 0, 1, 1, 0, 1, 0, -1, 0, -1, 0, 0, 1, 0, 1],
    [-1, 0, 1, 0, 0, -1, 0, 1, 0, 1, 0, -1, -1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, -1, 0, -1, 0],
    [-1, 0, -1, 0, 0, -1, 0, -1, 0, -1, 0, -1, 1, 0, 1, 0, -1, 0, 1, 0, 0, -1, 0, 1, 0, 1, 0, -1, -1, 0, 1, 0],
    [0, 1, 0, 1, -1, 0, -1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, -1, 0, 1, 1, 0, -1, 0, 1, 0, -1, 0, 0, 1, 0, -1],
    [0, 1, 0, -1, -1, 0, 1, 0, -1, 0, 1, 0, 0, -1, 0, 1, 0, 1, 0, 1, -1, 0, -1, 0, 1, 0, 1, 0, 0, 1, 0, 1],
    [-1, 0, 1, 0, 0, 1, 0, -1, 0, -1, 0, 1, -1, 0, 1, 0, -1, 0, -1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0],
    [-1, 0, -1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0, -1, 0, 0, -1, 0, 1, 0, 1, 0, -1, 1, 0, -1, 0],
    [0, 1, 0, -1, 1, 0, -1, 0, -1, 0, 1, 0, 0, 1, 0, -1, 0, -1, 0, -1, -1, 0, -1, 0, -1, 0, -1, 0, 0, 1, 0, 1],
    [0, -1, 0, -1, -1, 0, -1, 0, -1, 0, -1, 0, 0, 1, 0, 1, 0, -1, 0, 1, -1, 0, 1, 0, 1, 0, -1, 0, 0, -1, 0, 1],
    [-1, 0, -1, 0, 0, -1, 0, -1, 0, 1, 0, 1, -1, 0, -1, 0, -1, 0, 1, 0, 0, -1, 0, 1, 0, -1, 0, 1, 1, 0, -1, 0],
    [1, 0, -1, 0, 0, 1, 0, -1, 0, 1, 0, -1, -1, 0, 1, 0, -1, 0, -1, 0, 0, -1, 0, -1, 0, 1, 0, 1, -1, 0, -1, 0]
  ]
private def DZ_M3 : List (List ℤ) := [
    [-1, 0, 1, 0, 0, -1, 0, 1, -1, 0, 1, 0, 0, -1, 0, 1, 0, 1, 0, -1, 1, 0, -1, 0, 0, 1, 0, -1, 1, 0, -1, 0],
    [1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 0, -1, 0, -1, -1, 0, -1, 0, 0, -1, 0, -1, -1, 0, -1, 0],
    [0, 1, 0, 1, -1, 0, -1, 0, 0, -1, 0, -1, 1, 0, 1, 0, -1, 0, -1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, -1, 0, -1],
    [0, -1, 0, 1, 1, 0, -1, 0, 0, 1, 0, -1, -1, 0, 1, 0, 1, 0, -1, 0, 0, -1, 0, 1, -1, 0, 1, 0, 0, 1, 0, -1],
    [-1, 0, -1, 0, 0, -1, 0, -1, 1, 0, 1, 0, 0, 1, 0, 1, 0, -1, 0, -1, -1, 0, -1, 0, 0, 1, 0, 1, 1, 0, 1, 0],
    [1, 0, -1, 0, 0, 1, 0, -1, -1, 0, 1, 0, 0, -1, 0, 1, 0, 1, 0, -1, 1, 0, -1, 0, 0, -1, 0, 1, -1, 0, 1, 0],
    [0, 1, 0, -1, -1, 0, 1, 0, 0, 1, 0, -1, -1, 0, 1, 0, 1, 0, -1, 0, 0, -1, 0, 1, 1, 0, -1, 0, 0, -1, 0, 1],
    [0, -1, 0, -1, 1, 0, 1, 0, 0, -1, 0, -1, 1, 0, 1, 0, -1, 0, -1, 0, 0, 1, 0, 1, -1, 0, -1, 0, 0, 1, 0, 1],
    [0, 1, 0, 1, 1, 0, 1, 0, 0, -1, 0, -1, -1, 0, -1, 0, -1, 0, -1, 0, 0, -1, 0, -1, 1, 0, 1, 0, 0, 1, 0, 1],
    [0, 1, 0, -1, 1, 0, -1, 0, 0, -1, 0, 1, -1, 0, 1, 0, -1, 0, 1, 0, 0, -1, 0, 1, 1, 0, -1, 0, 0, 1, 0, -1],
    [1, 0, -1, 0, 0, -1, 0, 1, 1, 0, -1, 0, 0, -1, 0, 1, 0, -1, 0, 1, 1, 0, -1, 0, 0, -1, 0, 1, 1, 0, -1, 0],
    [1, 0, 1, 0, 0, -1, 0, -1, 1, 0, 1, 0, 0, -1, 0, -1, 0, -1, 0, -1, 1, 0, 1, 0, 0, -1, 0, -1, 1, 0, 1, 0],
    [0, 1, 0, -1, 1, 0, -1, 0, 0, 1, 0, -1, 1, 0, -1, 0, 1, 0, -1, 0, 0, 1, 0, -1, 1, 0, -1, 0, 0, 1, 0, -1],
    [0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1],
    [1, 0, 1, 0, 0, -1, 0, -1, -1, 0, -1, 0, 0, 1, 0, 1, 0, 1, 0, 1, -1, 0, -1, 0, 0, -1, 0, -1, 1, 0, 1, 0],
    [1, 0, -1, 0, 0, -1, 0, 1, -1, 0, 1, 0, 0, 1, 0, -1, 0, 1, 0, -1, -1, 0, 1, 0, 0, -1, 0, 1, 1, 0, -1, 0],
    [1, 0, 1, 0, 0, -1, 0, -1, 1, 0, 1, 0, 0, -1, 0, -1, 0, 1, 0, 1, -1, 0, -1, 0, 0, 1, 0, 1, -1, 0, -1, 0],
    [1, 0, -1, 0, 0, -1, 0, 1, 1, 0, -1, 0, 0, -1, 0, 1, 0, 1, 0, -1, -1, 0, 1, 0, 0, 1, 0, -1, -1, 0, 1, 0],
    [0, -1, 0, 1, -1, 0, 1, 0, 0, 1, 0, -1, 1, 0, -1, 0, -1, 0, 1, 0, 0, -1, 0, 1, 1, 0, -1, 0, 0, 1, 0, -1],
    [0, -1, 0, -1, -1, 0, -1, 0, 0, 1, 0, 1, 1, 0, 1, 0, -1, 0, -1, 0, 0, -1, 0, -1, 1, 0, 1, 0, 0, 1, 0, 1],
    [1, 0, -1, 0, 0, -1, 0, 1, -1, 0, 1, 0, 0, 1, 0, -1, 0, -1, 0, 1, 1, 0, -1, 0, 0, 1, 0, -1, -1, 0, 1, 0],
    [1, 0, 1, 0, 0, -1, 0, -1, -1, 0, -1, 0, 0, 1, 0, 1, 0, -1, 0, -1, 1, 0, 1, 0, 0, 1, 0, 1, -1, 0, -1, 0],
    [0, -1, 0, -1, -1, 0, -1, 0, 0, -1, 0, -1, -1, 0, -1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1],
    [0, -1, 0, 1, -1, 0, 1, 0, 0, -1, 0, 1, -1, 0, 1, 0, 1, 0, -1, 0, 0, 1, 0, -1, 1, 0, -1, 0, 0, 1, 0, -1],
    [0, -1, 0, 1, 1, 0, -1, 0, 0, 1, 0, -1, -1, 0, 1, 0, -1, 0, 1, 0, 0, 1, 0, -1, 1, 0, -1, 0, 0, -1, 0, 1],
    [0, 1, 0, 1, -1, 0, -1, 0, 0, -1, 0, -1, 1, 0, 1, 0, 1, 0, 1, 0, 0, -1, 0, -1, -1, 0, -1, 0, 0, 1, 0, 1],
    [-1, 0, -1, 0, 0, -1, 0, -1, -1, 0, -1, 0, 0, -1, 0, -1, 0, -1, 0, -1, -1, 0, -1, 0, 0, -1, 0, -1, -1, 0, -1, 0],
    [1, 0, -1, 0, 0, 1, 0, -1, 1, 0, -1, 0, 0, 1, 0, -1, 0, 1, 0, -1, 1, 0, -1, 0, 0, 1, 0, -1, 1, 0, -1, 0],
    [0, -1, 0, -1, 1, 0, 1, 0, 0, -1, 0, -1, 1, 0, 1, 0, 1, 0, 1, 0, 0, -1, 0, -1, 1, 0, 1, 0, 0, -1, 0, -1],
    [0, 1, 0, -1, -1, 0, 1, 0, 0, 1, 0, -1, -1, 0, 1, 0, -1, 0, 1, 0, 0, 1, 0, -1, -1, 0, 1, 0, 0, 1, 0, -1],
    [-1, 0, 1, 0, 0, -1, 0, 1, 1, 0, -1, 0, 0, 1, 0, -1, 0, 1, 0, -1, 1, 0, -1, 0, 0, -1, 0, 1, -1, 0, 1, 0],
    [1, 0, 1, 0, 0, 1, 0, 1, -1, 0, -1, 0, 0, -1, 0, -1, 0, -1, 0, -1, -1, 0, -1, 0, 0, 1, 0, 1, 1, 0, 1, 0]
  ]
private def DZ_M7 : List (List ℤ) := [
    [1, -1, 0, 0, -1, 1, 0, 0, 0, 0, 1, -1, 0, 0, 1, -1, 0, 0, 1, -1, 0, 0, 1, -1, -1, 1, 0, 0, 1, -1, 0, 0],
    [0, 0, -1, -1, 0, 0, 1, 1, -1, -1, 0, 0, -1, -1, 0, 0, -1, -1, 0, 0, -1, -1, 0, 0, 0, 0, 1, 1, 0, 0, -1, -1],
    [-1, -1, 0, 0, 1, 1, 0, 0, 0, 0, -1, -1, 0, 0, -1, -1, 0, 0, 1, 1, 0, 0, 1, 1, -1, -1, 0, 0, 1, 1, 0, 0],
    [0, 0, -1, 1, 0, 0, 1, -1, -1, 1, 0, 0, -1, 1, 0, 0, 1, -1, 0, 0, 1, -1, 0, 0, 0, 0, -1, 1, 0, 0, 1, -1],
    [1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, -1, -1, 0, 0, 1, 1, 0, 0, -1, -1, -1, -1, 0, 0, -1, -1, 0, 0],
    [0, 0, 1, -1, 0, 0, 1, -1, 1, -1, 0, 0, -1, 1, 0, 0, 1, -1, 0, 0, -1, 1, 0, 0, 0, 0, -1, 1, 0, 0, -1, 1],
    [1, -1, 0, 0, 1, -1, 0, 0, 0, 0, 1, -1, 0, 0, -1, 1, 0, 0, -1, 1, 0, 0, 1, -1, 1, -1, 0, 0, 1, -1, 0, 0],
    [0, 0, -1, -1, 0, 0, -1, -1, -1, -1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, -1, -1, 0, 0, 0, 0, -1, -1, 0, 0, -1, -1],
    [-1, -1, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, -1, -1, 0, 0, -1, -1, -1, -1, 0, 0, 1, 1, 0, 0],
    [0, 0, 1, -1, 0, 0, -1, 1, -1, 1, 0, 0, -1, 1, 0, 0, 1, -1, 0, 0, 1, -1, 0, 0, 0, 0, 1, -1, 0, 0, -1, 1],
    [1, -1, 0, 0, -1, 1, 0, 0, 0, 0, -1, 1, 0, 0, -1, 1, 0, 0, -1, 1, 0, 0, -1, 1, -1, 1, 0, 0, 1, -1, 0, 0],
    [0, 0, 1, 1, 0, 0, -1, -1, -1, -1, 0, 0, -1, -1, 0, 0, -1, -1, 0, 0, -1, -1, 0, 0, 0, 0, -1, -1, 0, 0, 1, 1],
    [-1, 1, 0, 0, -1, 1, 0, 0, 0, 0, 1, -1, 0, 0, -1, 1, 0, 0, -1, 1, 0, 0, 1, -1, -1, 1, 0, 0, -1, 1, 0, 0],
    [0, 0, -1, -1, 0, 0, -1, -1, 1, 1, 0, 0, -1, -1, 0, 0, -1, -1, 0, 0, 1, 1, 0, 0, 0, 0, -1, -1, 0, 0, -1, -1],
    [-1, -1, 0, 0, -1, -1, 0, 0, 0, 0, 1, 1, 0, 0, -1, -1, 0, 0, 1, 1, 0, 0, -1, -1, 1, 1, 0, 0, 1, 1, 0, 0],
    [0, 0, 1, -1, 0, 0, 1, -1, -1, 1, 0, 0, 1, -1, 0, 0, -1, 1, 0, 0, 1, -1, 0, 0, 0, 0, -1, 1, 0, 0, -1, 1],
    [0, 0, -1, 1, 0, 0, -1, 1, 1, -1, 0, 0, -1, 1, 0, 0, -1, 1, 0, 0, 1, -1, 0, 0, 0, 0, -1, 1, 0, 0, -1, 1],
    [1, 1, 0, 0, 1, 1, 0, 0, 0, 0, -1, -1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, -1, -1, 1, 1, 0, 0, 1, 1, 0, 0],
    [0, 0, 1, 1, 0, 0, 1, 1, -1, -1, 0, 0, 1, 1, 0, 0, -1, -1, 0, 0, 1, 1, 0, 0, 0, 0, -1, -1, 0, 0, -1, -1],
    [1, -1, 0, 0, 1, -1, 0, 0, 0, 0, -1, 1, 0, 0, 1, -1, 0, 0, -1, 1, 0, 0, 1, -1, -1, 1, 0, 0, -1, 1, 0, 0],
    [0, 0, 1, 1, 0, 0, -1, -1, -1, -1, 0, 0, -1, -1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, -1, -1],
    [1, -1, 0, 0, -1, 1, 0, 0, 0, 0, -1, 1, 0, 0, -1, 1, 0, 0, 1, -1, 0, 0, 1, -1, 1, -1, 0, 0, -1, 1, 0, 0],
    [0, 0, 1, -1, 0, 0, -1, 1, -1, 1, 0, 0, -1, 1, 0, 0, -1, 1, 0, 0, -1, 1, 0, 0, 0, 0, -1, 1, 0, 0, 1, -1],
    [-1, -1, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, -1, -1, 0, 0],
    [0, 0, -1, -1, 0, 0, -1, -1, -1, -1, 0, 0, 1, 1, 0, 0, -1, -1, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1],
    [1, -1, 0, 0, 1, -1, 0, 0, 0, 0, 1, -1, 0, 0, -1, 1, 0, 0, 1, -1, 0, 0, -1, 1, -1, 1, 0, 0, -1, 1, 0, 0],
    [0, 0, 1, -1, 0, 0, 1, -1, 1, -1, 0, 0, -1, 1, 0, 0, -1, 1, 0, 0, 1, -1, 0, 0, 0, 0, 1, -1, 0, 0, 1, -1],
    [1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, -1, -1, 0, 0, -1, -1, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 0, 0],
    [0, 0, 1, -1, 0, 0, -1, 1, 1, -1, 0, 0, 1, -1, 0, 0, 1, -1, 0, 0, 1, -1, 0, 0, 0, 0, -1, 1, 0, 0, 1, -1],
    [1, 1, 0, 0, -1, -1, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, -1, -1, 0, 0, 1, 1, 0, 0],
    [0, 0, 1, 1, 0, 0, -1, -1, 1, 1, 0, 0, 1, 1, 0, 0, -1, -1, 0, 0, -1, -1, 0, 0, 0, 0, 1, 1, 0, 0, -1, -1],
    [-1, 1, 0, 0, 1, -1, 0, 0, 0, 0, -1, 1, 0, 0, -1, 1, 0, 0, 1, -1, 0, 0, 1, -1, -1, 1, 0, 0, 1, -1, 0, 0]
  ]
private def DZ_M15 : List (List ℤ) := [
    [0, 0, 1, -1, 0, 0, -1, -1, 0, 0, -1, -1, 0, 0, -1, 1, 0, 0, 1, -1, 0, 0, -1, -1, 0, 0, -1, -1, 0, 0, -1, 1],
    [1, -1, 0, 0, -1, -1, 0, 0, 1, 1, 0, 0, 1, -1, 0, 0, 1, -1, 0, 0, -1, -1, 0, 0, 1, 1, 0, 0, 1, -1, 0, 0],
    [0, 0, 1, 1, 0, 0, 1, -1, 0, 0, 1, -1, 0, 0, -1, -1, 0, 0, 1, 1, 0, 0, 1, -1, 0, 0, 1, -1, 0, 0, -1, -1],
    [-1, -1, 0, 0, -1, 1, 0, 0, 1, -1, 0, 0, -1, -1, 0, 0, -1, -1, 0, 0, -1, 1, 0, 0, 1, -1, 0, 0, -1, -1, 0, 0],
    [1, -1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, -1, 1, 0, 0, -1, 1, 0, 0, -1, -1, 0, 0, -1, -1, 0, 0, 1, -1, 0, 0],
    [0, 0, 1, -1, 0, 0, 1, 1, 0, 0, -1, -1, 0, 0, 1, -1, 0, 0, -1, 1, 0, 0, -1, -1, 0, 0, 1, 1, 0, 0, -1, 1],
    [-1, -1, 0, 0, 1, -1, 0, 0, 1, -1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, -1, 1, 0, 0, -1, 1, 0, 0, -1, -1, 0, 0],
    [0, 0, 1, 1, 0, 0, -1, 1, 0, 0, 1, -1, 0, 0, 1, 1, 0, 0, -1, -1, 0, 0, 1, -1, 0, 0, -1, 1, 0, 0, -1, -1],
    [1, 1, 0, 0, 1, -1, 0, 0, 1, -1, 0, 0, -1, -1, 0, 0, 1, 1, 0, 0, 1, -1, 0, 0, 1, -1, 0, 0, -1, -1, 0, 0],
    [0, 0, 1, 1, 0, 0, 1, -1, 0, 0, -1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, -1, 0, 0, -1, 1, 0, 0, 1, 1],
    [-1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, -1, 0, 0, -1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, -1, 0, 0],
    [0, 0, 1, -1, 0, 0, -1, -1, 0, 0, 1, 1, 0, 0, 1, -1, 0, 0, 1, -1, 0, 0, -1, -1, 0, 0, 1, 1, 0, 0, 1, -1],
    [0, 0, -1, -1, 0, 0, 1, -1, 0, 0, 1, -1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, -1, 1, 0, 0, -1, 1, 0, 0, -1, -1],
    [-1, -1, 0, 0, 1, -1, 0, 0, -1, 1, 0, 0, -1, -1, 0, 0, 1, 1, 0, 0, -1, 1, 0, 0, 1, -1, 0, 0, 1, 1, 0, 0],
    [0, 0, -1, 1, 0, 0, -1, -1, 0, 0, -1, -1, 0, 0, 1, -1, 0, 0, 1, -1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, -1, 1],
    [1, -1, 0, 0, 1, 1, 0, 0, -1, -1, 0, 0, 1, -1, 0, 0, -1, 1, 0, 0, -1, -1, 0, 0, 1, 1, 0, 0, -1, 1, 0, 0],
    [0, 0, -1, -1, 0, 0, 1, -1, 0, 0, -1, 1, 0, 0, -1, -1, 0, 0, -1, -1, 0, 0, 1, -1, 0, 0, -1, 1, 0, 0, -1, -1],
    [1, 1, 0, 0, -1, 1, 0, 0, -1, 1, 0, 0, -1, -1, 0, 0, 1, 1, 0, 0, -1, 1, 0, 0, -1, 1, 0, 0, -1, -1, 0, 0],
    [0, 0, 1, -1, 0, 0, 1, 1, 0, 0, -1, -1, 0, 0, 1, -1, 0, 0, 1, -1, 0, 0, 1, 1, 0, 0, -1, -1, 0, 0, 1, -1],
    [1, -1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, -1, 1, 0, 0, 1, -1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, -1, 1, 0, 0],
    [1, 1, 0, 0, 1, -1, 0, 0, -1, 1, 0, 0, 1, 1, 0, 0, -1, -1, 0, 0, -1, 1, 0, 0, 1, -1, 0, 0, -1, -1, 0, 0],
    [0, 0, -1, -1, 0, 0, -1, 1, 0, 0, -1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, -1, 0, 0, 1, -1, 0, 0, -1, -1],
    [1, -1, 0, 0, -1, -1, 0, 0, 1, 1, 0, 0, 1, -1, 0, 0, -1, 1, 0, 0, 1, 1, 0, 0, -1, -1, 0, 0, -1, 1, 0, 0],
    [0, 0, 1, -1, 0, 0, -1, -1, 0, 0, -1, -1, 0, 0, -1, 1, 0, 0, -1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, -1],
    [-1, 1, 0, 0, -1, -1, 0, 0, 1, 1, 0, 0, -1, 1, 0, 0, -1, 1, 0, 0, -1, -1, 0, 0, 1, 1, 0, 0, -1, 1, 0, 0],
    [0, 0, 1, -1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, -1, 1, 0, 0, 1, -1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, -1, 1],
    [-1, -1, 0, 0, 1, -1, 0, 0, -1, 1, 0, 0, -1, -1, 0, 0, -1, -1, 0, 0, 1, -1, 0, 0, -1, 1, 0, 0, -1, -1, 0, 0],
    [0, 0, -1, -1, 0, 0, 1, -1, 0, 0, 1, -1, 0, 0, 1, 1, 0, 0, -1, -1, 0, 0, 1, -1, 0, 0, 1, -1, 0, 0, 1, 1],
    [0, 0, -1, 1, 0, 0, 1, 1, 0, 0, -1, -1, 0, 0, -1, 1, 0, 0, 1, -1, 0, 0, -1, -1, 0, 0, 1, 1, 0, 0, 1, -1],
    [1, -1, 0, 0, -1, -1, 0, 0, -1, -1, 0, 0, -1, 1, 0, 0, -1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, -1, 0, 0],
    [0, 0, 1, 1, 0, 0, 1, -1, 0, 0, -1, 1, 0, 0, 1, 1, 0, 0, -1, -1, 0, 0, -1, 1, 0, 0, 1, -1, 0, 0, -1, -1],
    [1, 1, 0, 0, 1, -1, 0, 0, 1, -1, 0, 0, -1, -1, 0, 0, -1, -1, 0, 0, -1, 1, 0, 0, -1, 1, 0, 0, 1, 1, 0, 0]
  ]

private def DP_M2 : List (List ℤ) := [
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 1, -1, 1, -1, -1, -1, -1, -1, -1, 1, 1, -1, 1, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 1, -1, -1, 1, 1, 1, 1, 1, 1, -1, 1, -1, 1, 1],
    [1, 1, 1, -1, 1, -1, 1, 1, 1, 1, -1, 1, 1, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [-1, -1, -1, 1, 1, -1, 1, 1, 1, 1, -1, 1, -1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, -1, 1, 1, -1, -1, -1, 1, -1, 1, 1, 1, 1, 1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, -1, 1, 1, 1, 1, 1, -1, 1, -1, -1, -1, 1, 1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, -1, -1, 1, 1, -1, 1, -1, 1, -1, -1, -1, -1, -1, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 1, 1, 1, 1, -1, 1, -1, 1, -1, -1, 1, 1, 1, -1],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 1, 1, -1, -1, 1, -1, -1, 1, -1, -1, -1, -1, -1, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, -1, -1, -1, -1, 1, -1, -1, 1, -1, -1, 1, 1, 1, -1],
    [1, -1, 1, 1, -1, -1, -1, 1, 1, -1, -1, -1, -1, -1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, -1, 1, 1, 1, 1, 1, -1, -1, 1, 1, 1, -1, -1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [-1, -1, -1, 1, -1, 1, -1, -1, 1, 1, -1, 1, 1, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, 1, 1, -1, -1, 1, -1, -1, 1, 1, -1, 1, -1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 1, -1, 1, -1, -1, -1, 1, 1, 1, -1, -1, 1, -1, -1],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 1, -1, -1, 1, 1, 1, -1, -1, -1, 1, -1, 1, -1, -1],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 1, 1, -1, 1, 1, 1, 1, -1, 1, -1, 1, 1, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, -1, 1, -1, 1, 1, 1, 1, -1, 1, 1, -1, -1, -1],
    [1, 1, -1, 1, 1, -1, -1, -1, -1, -1, -1, 1, -1, 1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, 1, -1, 1, -1, 1, 1, 1, 1, 1, 1, -1, -1, 1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [-1, 1, 1, 1, 1, 1, -1, 1, -1, 1, -1, -1, 1, 1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, -1, -1, -1, 1, 1, -1, 1, -1, 1, -1, -1, -1, -1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, -1, -1, -1, -1, -1, 1, -1, 1, 1, 1, -1, -1, 1, -1],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, -1, -1, 1, 1, 1, -1, 1, -1, -1, -1, -1, -1, 1, -1],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, -1, -1, -1, -1, -1, 1, 1, -1, -1, -1, 1, 1, -1, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, -1, -1, 1, 1, 1, -1, -1, 1, 1, 1, 1, 1, -1, 1],
    [1, -1, -1, -1, -1, -1, 1, -1, -1, 1, -1, -1, 1, 1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [-1, 1, 1, 1, -1, -1, 1, -1, -1, 1, -1, -1, -1, -1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, 1, -1, 1, 1, -1, -1, -1, 1, 1, 1, -1, 1, -1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, 1, -1, 1, -1, 1, 1, 1, -1, -1, -1, 1, 1, -1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, -1, -1, 1, -1, -1, 1, 1, -1, 1, -1, 1, 1, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 1, -1, 1, -1, -1, 1, 1, -1, 1, 1, -1, -1, -1]
  ]
private def DP_M4 : List (List ℤ) := [
    [-1, 1, 1, 1, 1, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 1, 1, -1, 1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, -1, -1, -1, 1, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, -1, -1, -1, 1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 1, 1, 1, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, -1, -1, 1, -1, 1, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 1, 1, -1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, -1, -1, -1, 1, -1, -1],
    [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, -1, 1, -1, -1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 1, 1, 1, 1, -1],
    [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, -1, 1, 1, 1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 1, -1, -1, -1, 1],
    [-1, -1, 1, -1, 1, 1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 1, 1, 1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, 1, -1, 1, 1, 1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, -1, 1, 1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 1, 1, -1, 1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 1, 1, 1, -1, -1, -1],
    [0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 1, 1, 1, -1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 1, 1, -1, 1, 1, 1],
    [-1, 1, -1, -1, 1, -1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 1, 1, 1, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, -1, 1, 1, 1, -1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, -1, -1, 1, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0],
    [-1, -1, -1, 1, 1, 1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, -1, 1, -1, -1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, 1, 1, -1, 1, 1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 1, -1, -1, -1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 1, 1, 1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 1, -1, 1, 1, -1, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 1, -1, -1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 1, -1, -1, -1, 1, -1],
    [-1, 1, 1, 1, -1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, -1, -1, -1, 1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0],
    [-1, 1, 1, 1, 1, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, -1, -1, 1, -1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 1, 1, -1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 1, 1, 1, -1, 1, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 1, -1, -1, -1, -1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, -1, -1, 1, -1, 1, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, -1, 1, 1, 1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, -1, 1, 1, 1, -1],
    [0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 1, -1, 1, 1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 1, 1, 1, 1, -1],
    [-1, -1, 1, -1, -1, -1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, -1, 1, 1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0],
    [-1, -1, 1, -1, 1, 1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, -1, -1, -1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 1, 1, 1, -1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, -1, -1, 1, -1, -1, -1],
    [0, 0, 0, 0, 0, 0, 0, 0, -1, 1, -1, -1, 1, -1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 1, 1, 1, -1, -1, -1],
    [-1, 1, -1, -1, -1, 1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, -1, -1, 1, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0],
    [-1, 1, -1, -1, 1, -1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, -1, -1, -1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    [-1, -1, -1, 1, -1, -1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 1, -1, -1, -1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0],
    [-1, -1, -1, 1, 1, 1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 1, -1, 1, 1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 1, -1, -1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, -1, 1, 1, 1, -1, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, -1, -1, -1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 1, -1, 1, 1, -1, 1]
  ]
private def DP_M8 : List (List ℤ) := [
    [1, 0, -1, 0, -1, 0, 1, 0, -1, 0, 1, 0, -1, 0, 1, 0, -1, 0, -1, 0, -1, 0, -1, 0, -1, 0, -1, 0, 1, 0, 1, 0],
    [0, 1, 0, 1, 0, -1, 0, -1, 0, -1, 0, -1, 0, -1, 0, -1, 0, -1, 0, 1, 0, -1, 0, 1, 0, -1, 0, 1, 0, 1, 0, -1],
    [0, -1, 0, 1, 0, -1, 0, 1, 0, 1, 0, -1, 0, -1, 0, 1, 0, 1, 0, 1, 0, -1, 0, -1, 0, 1, 0, 1, 0, 1, 0, 1],
    [1, 0, 1, 0, 1, 0, 1, 0, -1, 0, -1, 0, 1, 0, 1, 0, -1, 0, 1, 0, 1, 0, -1, 0, -1, 0, 1, 0, -1, 0, 1, 0],
    [0, -1, 0, 1, 0, -1, 0, 1, 0, -1, 0, 1, 0, 1, 0, -1, 0, -1, 0, -1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1],
    [1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, -1, 0, -1, 0, 1, 0, -1, 0, -1, 0, 1, 0, -1, 0, 1, 0, -1, 0, 1, 0],
    [1, 0, -1, 0, -1, 0, 1, 0, 1, 0, -1, 0, 1, 0, -1, 0, 1, 0, 1, 0, 1, 0, 1, 0, -1, 0, -1, 0, 1, 0, 1, 0],
    [0, 1, 0, 1, 0, -1, 0, -1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, -1, 0, 1, 0, -1, 0, -1, 0, 1, 0, 1, 0, -1],
    [0, 1, 0, -1, 0, -1, 0, 1, 0, 1, 0, -1, 0, 1, 0, -1, 0, -1, 0, -1, 0, -1, 0, -1, 0, 1, 0, 1, 0, -1, 0, -1],
    [-1, 0, -1, 0, 1, 0, 1, 0, -1, 0, -1, 0, -1, 0, -1, 0, 1, 0, -1, 0, 1, 0, -1, 0, -1, 0, 1, 0, 1, 0, -1, 0],
    [1, 0, -1, 0, 1, 0, -1, 0, 1, 0, -1, 0, -1, 0, 1, 0, -1, 0, -1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0],
    [0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, -1, 0, -1, 0, -1, 0, 1, 0, 1, 0, -1, 0, 1, 0, -1, 0, 1, 0, -1],
    [-1, 0, 1, 0, -1, 0, 1, 0, 1, 0, -1, 0, -1, 0, 1, 0, -1, 0, -1, 0, 1, 0, 1, 0, -1, 0, -1, 0, -1, 0, -1, 0],
    [0, -1, 0, -1, 0, -1, 0, -1, 0, 1, 0, 1, 0, -1, 0, -1, 0, -1, 0, 1, 0, 1, 0, -1, 0, -1, 0, 1, 0, -1, 0, 1],
    [0, -1, 0, 1, 0, 1, 0, -1, 0, 1, 0, -1, 0, 1, 0, -1, 0, -1, 0, -1, 0, -1, 0, -1, 0, -1, 0, -1, 0, 1, 0, 1],
    [1, 0, 1, 0, -1, 0, -1, 0, -1, 0, -1, 0, -1, 0, -1, 0, 1, 0, -1, 0, 1, 0, -1, 0, 1, 0, -1, 0, -1, 0, 1, 0],
    [1, 0, -1, 0, 1, 0, -1, 0, -1, 0, 1, 0, 1, 0, -1, 0, -1, 0, -1, 0, 1, 0, 1, 0, -1, 0, -1, 0, -1, 0, -1, 0],
    [0, -1, 0, -1, 0, -1, 0, -1, 0, 1, 0, 1, 0, -1, 0, -1, 0, 1, 0, -1, 0, -1, 0, 1, 0, 1, 0, -1, 0, 1, 0, -1],
    [0, 1, 0, -1, 0, -1, 0, 1, 0, -1, 0, 1, 0, -1, 0, 1, 0, -1, 0, -1, 0, -1, 0, -1, 0, -1, 0, -1, 0, 1, 0, 1],
    [1, 0, 1, 0, -1, 0, -1, 0, -1, 0, -1, 0, -1, 0, -1, 0, -1, 0, 1, 0, -1, 0, 1, 0, -1, 0, 1, 0, 1, 0, -1, 0],
    [0, -1, 0, 1, 0, 1, 0, -1, 0, -1, 0, 1, 0, -1, 0, 1, 0, -1, 0, -1, 0, -1, 0, -1, 0, 1, 0, 1, 0, -1, 0, -1],
    [-1, 0, -1, 0, 1, 0, 1, 0, -1, 0, -1, 0, -1, 0, -1, 0, -1, 0, 1, 0, -1, 0, 1, 0, 1, 0, -1, 0, -1, 0, 1, 0],
    [-1, 0, 1, 0, -1, 0, 1, 0, -1, 0, 1, 0, 1, 0, -1, 0, -1, 0, -1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0],
    [0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, -1, 0, -1, 0, 1, 0, -1, 0, -1, 0, 1, 0, -1, 0, 1, 0, -1, 0, 1],
    [0, -1, 0, 1, 0, -1, 0, 1, 0, -1, 0, 1, 0, 1, 0, -1, 0, 1, 0, 1, 0, -1, 0, -1, 0, -1, 0, -1, 0, -1, 0, -1],
    [-1, 0, -1, 0, -1, 0, -1, 0, -1, 0, -1, 0, 1, 0, 1, 0, 1, 0, -1, 0, -1, 0, 1, 0, -1, 0, 1, 0, -1, 0, 1, 0],
    [1, 0, -1, 0, -1, 0, 1, 0, 1, 0, -1, 0, 1, 0, -1, 0, -1, 0, -1, 0, -1, 0, -1, 0, 1, 0, 1, 0, -1, 0, -1, 0],
    [0, -1, 0, -1, 0, 1, 0, 1, 0, -1, 0, -1, 0, -1, 0, -1, 0, 1, 0, -1, 0, 1, 0, -1, 0, -1, 0, 1, 0, 1, 0, -1],
    [1, 0, -1, 0, -1, 0, 1, 0, -1, 0, 1, 0, -1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, -1, 0, -1, 0],
    [0, -1, 0, -1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, -1, 0, 1, 0, -1, 0, 1, 0, -1, 0, 1, 0, 1, 0, -1],
    [0, -1, 0, 1, 0, -1, 0, 1, 0, 1, 0, -1, 0, -1, 0, 1, 0, -1, 0, -1, 0, 1, 0, 1, 0, -1, 0, -1, 0, -1, 0, -1],
    [-1, 0, -1, 0, -1, 0, -1, 0, 1, 0, 1, 0, -1, 0, -1, 0, -1, 0, 1, 0, 1, 0, -1, 0, -1, 0, 1, 0, -1, 0, 1, 0]
  ]
private def DP_M16 : List (List ℤ) := [
    [1, 0, -1, 0, 0, 1, 0, -1, 0, 1, 0, -1, -1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, -1, 0, -1, 1, 0, 1, 0],
    [1, 0, 1, 0, 0, 1, 0, 1, 0, -1, 0, -1, 1, 0, 1, 0, -1, 0, 1, 0, 0, -1, 0, 1, 0, -1, 0, 1, 1, 0, -1, 0],
    [0, -1, 0, -1, -1, 0, -1, 0, -1, 0, -1, 0, 0, 1, 0, 1, 0, 1, 0, -1, 1, 0, -1, 0, -1, 0, 1, 0, 0, 1, 0, -1],
    [0, -1, 0, 1, -1, 0, 1, 0, 1, 0, -1, 0, 0, -1, 0, 1, 0, -1, 0, -1, -1, 0, -1, 0, -1, 0, -1, 0, 0, 1, 0, 1],
    [-1, 0, -1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, -1, 0, 1, 0, 0, 1, 0, -1, 0, -1, 0, 1, -1, 0, 1, 0],
    [1, 0, -1, 0, 0, -1, 0, 1, 0, 1, 0, -1, 1, 0, -1, 0, -1, 0, -1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0],
    [0, 1, 0, -1, -1, 0, 1, 0, -1, 0, 1, 0, 0, -1, 0, 1, 0, -1, 0, -1, 1, 0, 1, 0, -1, 0, -1, 0, 0, -1, 0, -1],
    [0, -1, 0, -1, 1, 0, 1, 0, -1, 0, -1, 0, 0, -1, 0, -1, 0, -1, 0, 1, 1, 0, -1, 0, 1, 0, -1, 0, 0, 1, 0, -1],
    [-1, 0, -1, 0, 0, -1, 0, -1, 0, -1, 0, -1, 1, 0, 1, 0, 1, 0, -1, 0, 0, 1, 0, -1, 0, -1, 0, 1, 1, 0, -1, 0],
    [1, 0, -1, 0, 0, 1, 0, -1, 0, -1, 0, 1, 1, 0, -1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, -1, 0, -1, 0],
    [0, -1, 0, 1, -1, 0, 1, 0, -1, 0, 1, 0, 0, 1, 0, -1, 0, -1, 0, -1, -1, 0, -1, 0, 1, 0, 1, 0, 0, -1, 0, -1],
    [0, 1, 0, 1, 1, 0, 1, 0, -1, 0, -1, 0, 0, 1, 0, 1, 0, -1, 0, 1, -1, 0, 1, 0, -1, 0, 1, 0, 0, 1, 0, -1],
    [-1, 0, 1, 0, 0, 1, 0, -1, 0, 1, 0, -1, 1, 0, -1, 0, 1, 0, 1, 0, 0, -1, 0, -1, 0, 1, 0, 1, 1, 0, 1, 0],
    [-1, 0, -1, 0, 0, 1, 0, 1, 0, -1, 0, -1, -1, 0, -1, 0, -1, 0, 1, 0, 0, 1, 0, -1, 0, 1, 0, -1, 1, 0, -1, 0],
    [0, -1, 0, -1, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, -1, 0, 1, 1, 0, -1, 0, -1, 0, 1, 0, 0, -1, 0, 1],
    [0, -1, 0, 1, 1, 0, -1, 0, -1, 0, 1, 0, 0, -1, 0, 1, 0, 1, 0, 1, -1, 0, -1, 0, -1, 0, -1, 0, 0, -1, 0, -1],
    [-1, 0, 1, 0, 0, 1, 0, -1, 0, -1, 0, 1, -1, 0, 1, 0, -1, 0, -1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0],
    [-1, 0, -1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0, -1, 0, 0, -1, 0, 1, 0, 1, 0, -1, 1, 0, -1, 0],
    [0, 1, 0, 1, -1, 0, -1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, -1, 0, 1, 1, 0, -1, 0, 1, 0, -1, 0, 0, 1, 0, -1],
    [0, 1, 0, -1, -1, 0, 1, 0, -1, 0, 1, 0, 0, -1, 0, 1, 0, 1, 0, 1, -1, 0, -1, 0, 1, 0, 1, 0, 0, 1, 0, 1],
    [1, 0, 1, 0, 0, 1, 0, 1, 0, -1, 0, -1, 1, 0, 1, 0, 1, 0, -1, 0, 0, 1, 0, -1, 0, 1, 0, -1, -1, 0, 1, 0],
    [-1, 0, 1, 0, 0, -1, 0, 1, 0, -1, 0, 1, 1, 0, -1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, -1, 0, -1, 1, 0, 1, 0],
    [0, -1, 0, 1, -1, 0, 1, 0, 1, 0, -1, 0, 0, -1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 0, -1, 0, -1],
    [0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 0, -1, 0, -1, 0, 1, 0, -1, 1, 0, -1, 0, -1, 0, 1, 0, 0, 1, 0, -1],
    [1, 0, 1, 0, 0, -1, 0, -1, 0, 1, 0, 1, 1, 0, 1, 0, -1, 0, 1, 0, 0, 1, 0, -1, 0, 1, 0, -1, 1, 0, -1, 0],
    [-1, 0, 1, 0, 0, 1, 0, -1, 0, 1, 0, -1, 1, 0, -1, 0, -1, 0, -1, 0, 0, 1, 0, 1, 0, -1, 0, -1, -1, 0, -1, 0],
    [0, 1, 0, -1, -1, 0, 1, 0, 1, 0, -1, 0, 0, 1, 0, -1, 0, 1, 0, 1, -1, 0, -1, 0, -1, 0, -1, 0, 0, -1, 0, -1],
    [0, -1, 0, -1, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, -1, -1, 0, 1, 0, 1, 0, -1, 0, 0, 1, 0, -1],
    [1, 0, -1, 0, 0, 1, 0, -1, 0, -1, 0, 1, 1, 0, -1, 0, -1, 0, -1, 0, 0, -1, 0, -1, 0, -1, 0, -1, 1, 0, 1, 0],
    [1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, -1, 0, -1, 0, 1, 0, -1, 0, 0, 1, 0, -1, 0, -1, 0, 1, 1, 0, -1, 0],
    [0, 1, 0, 1, 1, 0, 1, 0, -1, 0, -1, 0, 0, 1, 0, 1, 0, 1, 0, -1, 1, 0, -1, 0, 1, 0, -1, 0, 0, -1, 0, 1],
    [0, 1, 0, -1, 1, 0, -1, 0, 1, 0, -1, 0, 0, -1, 0, 1, 0, -1, 0, -1, -1, 0, -1, 0, 1, 0, 1, 0, 0, -1, 0, -1]
  ]
private def DP_M3 : List (List ℤ) := [
    [0, -1, 0, 1, 1, 0, -1, 0, 0, 1, 0, -1, -1, 0, 1, 0, -1, 0, 1, 0, 0, 1, 0, -1, 1, 0, -1, 0, 0, -1, 0, 1],
    [0, 1, 0, 1, -1, 0, -1, 0, 0, -1, 0, -1, 1, 0, 1, 0, 1, 0, 1, 0, 0, -1, 0, -1, -1, 0, -1, 0, 0, 1, 0, 1],
    [1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0],
    [-1, 0, 1, 0, 0, -1, 0, 1, -1, 0, 1, 0, 0, -1, 0, 1, 0, -1, 0, 1, -1, 0, 1, 0, 0, -1, 0, 1, -1, 0, 1, 0],
    [0, 1, 0, 1, -1, 0, -1, 0, 0, 1, 0, 1, -1, 0, -1, 0, -1, 0, -1, 0, 0, 1, 0, 1, -1, 0, -1, 0, 0, 1, 0, 1],
    [0, -1, 0, 1, 1, 0, -1, 0, 0, -1, 0, 1, 1, 0, -1, 0, 1, 0, -1, 0, 0, -1, 0, 1, 1, 0, -1, 0, 0, -1, 0, 1],
    [-1, 0, 1, 0, 0, -1, 0, 1, 1, 0, -1, 0, 0, 1, 0, -1, 0, 1, 0, -1, 1, 0, -1, 0, 0, -1, 0, 1, -1, 0, 1, 0],
    [1, 0, 1, 0, 0, 1, 0, 1, -1, 0, -1, 0, 0, -1, 0, -1, 0, -1, 0, -1, -1, 0, -1, 0, 0, 1, 0, 1, 1, 0, 1, 0],
    [1, 0, 1, 0, 0, -1, 0, -1, 1, 0, 1, 0, 0, -1, 0, -1, 0, 1, 0, 1, -1, 0, -1, 0, 0, 1, 0, 1, -1, 0, -1, 0],
    [1, 0, -1, 0, 0, -1, 0, 1, 1, 0, -1, 0, 0, -1, 0, 1, 0, 1, 0, -1, -1, 0, 1, 0, 0, 1, 0, -1, -1, 0, 1, 0],
    [0, 1, 0, -1, 1, 0, -1, 0, 0, -1, 0, 1, -1, 0, 1, 0, 1, 0, -1, 0, 0, 1, 0, -1, -1, 0, 1, 0, 0, -1, 0, 1],
    [0, 1, 0, 1, 1, 0, 1, 0, 0, -1, 0, -1, -1, 0, -1, 0, 1, 0, 1, 0, 0, 1, 0, 1, -1, 0, -1, 0, 0, -1, 0, -1],
    [-1, 0, 1, 0, 0, 1, 0, -1, 1, 0, -1, 0, 0, -1, 0, 1, 0, 1, 0, -1, -1, 0, 1, 0, 0, -1, 0, 1, 1, 0, -1, 0],
    [-1, 0, -1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, -1, 0, -1, 0, 1, 0, 1, -1, 0, -1, 0, 0, -1, 0, -1, 1, 0, 1, 0],
    [0, -1, 0, -1, -1, 0, -1, 0, 0, -1, 0, -1, -1, 0, -1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1],
    [0, -1, 0, 1, -1, 0, 1, 0, 0, -1, 0, 1, -1, 0, 1, 0, 1, 0, -1, 0, 0, 1, 0, -1, 1, 0, -1, 0, 0, 1, 0, -1],
    [0, -1, 0, -1, -1, 0, -1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, -1, 0, -1, 0, 0, -1, 0, -1],
    [0, -1, 0, 1, -1, 0, 1, 0, 0, 1, 0, -1, 1, 0, -1, 0, 1, 0, -1, 0, 0, 1, 0, -1, -1, 0, 1, 0, 0, -1, 0, 1],
    [1, 0, -1, 0, 0, -1, 0, 1, 1, 0, -1, 0, 0, -1, 0, 1, 0, -1, 0, 1, 1, 0, -1, 0, 0, -1, 0, 1, 1, 0, -1, 0],
    [1, 0, 1, 0, 0, -1, 0, -1, 1, 0, 1, 0, 0, -1, 0, -1, 0, -1, 0, -1, 1, 0, 1, 0, 0, -1, 0, -1, 1, 0, 1, 0],
    [0, 1, 0, -1, 1, 0, -1, 0, 0, 1, 0, -1, 1, 0, -1, 0, 1, 0, -1, 0, 0, 1, 0, -1, 1, 0, -1, 0, 0, 1, 0, -1],
    [0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1],
    [-1, 0, -1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, -1, 0, -1, 0, -1, 0, -1, 1, 0, 1, 0, 0, 1, 0, 1, -1, 0, -1, 0],
    [-1, 0, 1, 0, 0, 1, 0, -1, 1, 0, -1, 0, 0, -1, 0, 1, 0, -1, 0, 1, 1, 0, -1, 0, 0, 1, 0, -1, -1, 0, 1, 0],
    [1, 0, -1, 0, 0, 1, 0, -1, 1, 0, -1, 0, 0, 1, 0, -1, 0, -1, 0, 1, -1, 0, 1, 0, 0, -1, 0, 1, -1, 0, 1, 0],
    [-1, 0, -1, 0, 0, -1, 0, -1, -1, 0, -1, 0, 0, -1, 0, -1, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0],
    [0, 1, 0, 1, -1, 0, -1, 0, 0, -1, 0, -1, 1, 0, 1, 0, -1, 0, -1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, -1, 0, -1],
    [0, -1, 0, 1, 1, 0, -1, 0, 0, 1, 0, -1, -1, 0, 1, 0, 1, 0, -1, 0, 0, -1, 0, 1, -1, 0, 1, 0, 0, 1, 0, -1],
    [-1, 0, -1, 0, 0, -1, 0, -1, 1, 0, 1, 0, 0, 1, 0, 1, 0, -1, 0, -1, -1, 0, -1, 0, 0, 1, 0, 1, 1, 0, 1, 0],
    [1, 0, -1, 0, 0, 1, 0, -1, -1, 0, 1, 0, 0, -1, 0, 1, 0, 1, 0, -1, 1, 0, -1, 0, 0, -1, 0, 1, -1, 0, 1, 0],
    [0, -1, 0, 1, 1, 0, -1, 0, 0, -1, 0, 1, 1, 0, -1, 0, -1, 0, 1, 0, 0, 1, 0, -1, -1, 0, 1, 0, 0, 1, 0, -1],
    [0, 1, 0, 1, -1, 0, -1, 0, 0, 1, 0, 1, -1, 0, -1, 0, 1, 0, 1, 0, 0, -1, 0, -1, 1, 0, 1, 0, 0, -1, 0, -1]
  ]
private def DP_M7 : List (List ℤ) := [
    [1, 1, 0, 0, -1, -1, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, -1, -1, 0, 0, 1, 1, 0, 0],
    [0, 0, -1, 1, 0, 0, 1, -1, -1, 1, 0, 0, -1, 1, 0, 0, -1, 1, 0, 0, -1, 1, 0, 0, 0, 0, 1, -1, 0, 0, -1, 1],
    [-1, 1, 0, 0, 1, -1, 0, 0, 0, 0, -1, 1, 0, 0, -1, 1, 0, 0, 1, -1, 0, 0, 1, -1, -1, 1, 0, 0, 1, -1, 0, 0],
    [0, 0, -1, -1, 0, 0, 1, 1, -1, -1, 0, 0, -1, -1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, -1, -1, 0, 0, 1, 1],
    [1, -1, 0, 0, 1, -1, 0, 0, 0, 0, 1, -1, 0, 0, -1, 1, 0, 0, 1, -1, 0, 0, -1, 1, -1, 1, 0, 0, -1, 1, 0, 0],
    [0, 0, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, -1, -1, 0, 0, 1, 1, 0, 0, -1, -1, 0, 0, 0, 0, -1, -1, 0, 0, -1, -1],
    [1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, -1, -1, 0, 0, -1, -1, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 0, 0],
    [0, 0, -1, 1, 0, 0, -1, 1, -1, 1, 0, 0, 1, -1, 0, 0, 1, -1, 0, 0, -1, 1, 0, 0, 0, 0, -1, 1, 0, 0, -1, 1],
    [-1, 1, 0, 0, 1, -1, 0, 0, 0, 0, 1, -1, 0, 0, 1, -1, 0, 0, -1, 1, 0, 0, -1, 1, -1, 1, 0, 0, 1, -1, 0, 0],
    [0, 0, 1, 1, 0, 0, -1, -1, -1, -1, 0, 0, -1, -1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, -1, -1],
    [1, 1, 0, 0, -1, -1, 0, 0, 0, 0, -1, -1, 0, 0, -1, -1, 0, 0, -1, -1, 0, 0, -1, -1, -1, -1, 0, 0, 1, 1, 0, 0],
    [0, 0, 1, -1, 0, 0, -1, 1, -1, 1, 0, 0, -1, 1, 0, 0, -1, 1, 0, 0, -1, 1, 0, 0, 0, 0, -1, 1, 0, 0, 1, -1],
    [-1, -1, 0, 0, -1, -1, 0, 0, 0, 0, 1, 1, 0, 0, -1, -1, 0, 0, -1, -1, 0, 0, 1, 1, -1, -1, 0, 0, -1, -1, 0, 0],
    [0, 0, -1, 1, 0, 0, -1, 1, 1, -1, 0, 0, -1, 1, 0, 0, -1, 1, 0, 0, 1, -1, 0, 0, 0, 0, -1, 1, 0, 0, -1, 1],
    [-1, 1, 0, 0, -1, 1, 0, 0, 0, 0, 1, -1, 0, 0, -1, 1, 0, 0, 1, -1, 0, 0, -1, 1, 1, -1, 0, 0, 1, -1, 0, 0],
    [0, 0, 1, 1, 0, 0, 1, 1, -1, -1, 0, 0, 1, 1, 0, 0, -1, -1, 0, 0, 1, 1, 0, 0, 0, 0, -1, -1, 0, 0, -1, -1],
    [0, 0, 1, 1, 0, 0, 1, 1, -1, -1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, -1, -1, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1],
    [-1, 1, 0, 0, -1, 1, 0, 0, 0, 0, 1, -1, 0, 0, -1, 1, 0, 0, -1, 1, 0, 0, 1, -1, -1, 1, 0, 0, -1, 1, 0, 0],
    [0, 0, -1, 1, 0, 0, -1, 1, 1, -1, 0, 0, -1, 1, 0, 0, 1, -1, 0, 0, -1, 1, 0, 0, 0, 0, 1, -1, 0, 0, 1, -1],
    [-1, -1, 0, 0, -1, -1, 0, 0, 0, 0, 1, 1, 0, 0, -1, -1, 0, 0, 1, 1, 0, 0, -1, -1, 1, 1, 0, 0, 1, 1, 0, 0],
    [0, 0, -1, 1, 0, 0, 1, -1, 1, -1, 0, 0, 1, -1, 0, 0, -1, 1, 0, 0, -1, 1, 0, 0, 0, 0, -1, 1, 0, 0, 1, -1],
    [-1, -1, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, -1, -1, 0, 0, -1, -1, -1, -1, 0, 0, 1, 1, 0, 0],
    [0, 0, -1, -1, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, -1, -1],
    [1, -1, 0, 0, -1, 1, 0, 0, 0, 0, -1, 1, 0, 0, -1, 1, 0, 0, -1, 1, 0, 0, -1, 1, -1, 1, 0, 0, 1, -1, 0, 0],
    [0, 0, 1, -1, 0, 0, 1, -1, 1, -1, 0, 0, -1, 1, 0, 0, 1, -1, 0, 0, -1, 1, 0, 0, 0, 0, -1, 1, 0, 0, -1, 1],
    [-1, -1, 0, 0, -1, -1, 0, 0, 0, 0, -1, -1, 0, 0, 1, 1, 0, 0, -1, -1, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 0, 0],
    [0, 0, -1, -1, 0, 0, -1, -1, -1, -1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, -1, -1, 0, 0, 0, 0, -1, -1, 0, 0, -1, -1],
    [-1, 1, 0, 0, -1, 1, 0, 0, 0, 0, -1, 1, 0, 0, 1, -1, 0, 0, 1, -1, 0, 0, -1, 1, -1, 1, 0, 0, -1, 1, 0, 0],
    [0, 0, -1, -1, 0, 0, 1, 1, -1, -1, 0, 0, -1, -1, 0, 0, -1, -1, 0, 0, -1, -1, 0, 0, 0, 0, 1, 1, 0, 0, -1, -1],
    [-1, 1, 0, 0, 1, -1, 0, 0, 0, 0, -1, 1, 0, 0, -1, 1, 0, 0, -1, 1, 0, 0, -1, 1, 1, -1, 0, 0, -1, 1, 0, 0],
    [0, 0, -1, 1, 0, 0, 1, -1, -1, 1, 0, 0, -1, 1, 0, 0, 1, -1, 0, 0, 1, -1, 0, 0, 0, 0, -1, 1, 0, 0, 1, -1],
    [1, 1, 0, 0, -1, -1, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, -1, -1, 0, 0, -1, -1, 1, 1, 0, 0, -1, -1, 0, 0]
  ]
private def DP_M15 : List (List ℤ) := [
    [1, 1, 0, 0, -1, 1, 0, 0, -1, 1, 0, 0, -1, -1, 0, 0, -1, -1, 0, 0, 1, -1, 0, 0, 1, -1, 0, 0, 1, 1, 0, 0],
    [0, 0, -1, -1, 0, 0, 1, -1, 0, 0, -1, 1, 0, 0, -1, -1, 0, 0, 1, 1, 0, 0, -1, 1, 0, 0, 1, -1, 0, 0, 1, 1],
    [-1, 1, 0, 0, -1, -1, 0, 0, -1, -1, 0, 0, 1, -1, 0, 0, 1, -1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, -1, 1, 0, 0],
    [0, 0, -1, 1, 0, 0, -1, -1, 0, 0, 1, 1, 0, 0, -1, 1, 0, 0, 1, -1, 0, 0, 1, 1, 0, 0, -1, -1, 0, 0, 1, -1],
    [0, 0, -1, -1, 0, 0, -1, 1, 0, 0, -1, 1, 0, 0, 1, 1, 0, 0, -1, -1, 0, 0, -1, 1, 0, 0, -1, 1, 0, 0, 1, 1],
    [1, 1, 0, 0, 1, -1, 0, 0, -1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, -1, 0, 0, -1, 1, 0, 0, 1, 1, 0, 0],
    [0, 0, -1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, -1, 0, 0, -1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, -1],
    [-1, 1, 0, 0, 1, 1, 0, 0, -1, -1, 0, 0, -1, 1, 0, 0, -1, 1, 0, 0, 1, 1, 0, 0, -1, -1, 0, 0, -1, 1, 0, 0],
    [0, 0, -1, 1, 0, 0, -1, -1, 0, 0, -1, -1, 0, 0, 1, -1, 0, 0, 1, -1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, -1, 1],
    [1, -1, 0, 0, 1, 1, 0, 0, -1, -1, 0, 0, 1, -1, 0, 0, -1, 1, 0, 0, -1, -1, 0, 0, 1, 1, 0, 0, -1, 1, 0, 0],
    [0, 0, -1, -1, 0, 0, 1, -1, 0, 0, 1, -1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, -1, 1, 0, 0, -1, 1, 0, 0, -1, -1],
    [-1, -1, 0, 0, 1, -1, 0, 0, -1, 1, 0, 0, -1, -1, 0, 0, 1, 1, 0, 0, -1, 1, 0, 0, 1, -1, 0, 0, 1, 1, 0, 0],
    [-1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, -1, 0, 0, -1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, -1, 0, 0],
    [0, 0, 1, -1, 0, 0, -1, -1, 0, 0, 1, 1, 0, 0, 1, -1, 0, 0, 1, -1, 0, 0, -1, -1, 0, 0, 1, 1, 0, 0, 1, -1],
    [1, 1, 0, 0, 1, -1, 0, 0, 1, -1, 0, 0, -1, -1, 0, 0, 1, 1, 0, 0, 1, -1, 0, 0, 1, -1, 0, 0, -1, -1, 0, 0],
    [0, 0, 1, 1, 0, 0, 1, -1, 0, 0, -1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, -1, 0, 0, -1, 1, 0, 0, 1, 1],
    [1, -1, 0, 0, -1, -1, 0, 0, 1, 1, 0, 0, 1, -1, 0, 0, -1, 1, 0, 0, 1, 1, 0, 0, -1, -1, 0, 0, -1, 1, 0, 0],
    [0, 0, 1, -1, 0, 0, -1, -1, 0, 0, -1, -1, 0, 0, -1, 1, 0, 0, -1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, -1],
    [1, 1, 0, 0, 1, -1, 0, 0, -1, 1, 0, 0, 1, 1, 0, 0, -1, -1, 0, 0, -1, 1, 0, 0, 1, -1, 0, 0, -1, -1, 0, 0],
    [0, 0, -1, -1, 0, 0, -1, 1, 0, 0, -1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, -1, 0, 0, 1, -1, 0, 0, -1, -1],
    [0, 0, 1, -1, 0, 0, 1, 1, 0, 0, -1, -1, 0, 0, 1, -1, 0, 0, 1, -1, 0, 0, 1, 1, 0, 0, -1, -1, 0, 0, 1, -1],
    [1, -1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, -1, 1, 0, 0, 1, -1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, -1, 1, 0, 0],
    [0, 0, -1, -1, 0, 0, 1, -1, 0, 0, -1, 1, 0, 0, -1, -1, 0, 0, -1, -1, 0, 0, 1, -1, 0, 0, -1, 1, 0, 0, -1, -1],
    [1, 1, 0, 0, -1, 1, 0, 0, -1, 1, 0, 0, -1, -1, 0, 0, 1, 1, 0, 0, -1, 1, 0, 0, -1, 1, 0, 0, -1, -1, 0, 0],
    [0, 0, -1, -1, 0, 0, -1, 1, 0, 0, 1, -1, 0, 0, -1, -1, 0, 0, 1, 1, 0, 0, 1, -1, 0, 0, -1, 1, 0, 0, 1, 1],
    [-1, -1, 0, 0, -1, 1, 0, 0, -1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, -1, 0, 0, 1, -1, 0, 0, -1, -1, 0, 0],
    [0, 0, 1, -1, 0, 0, -1, -1, 0, 0, 1, 1, 0, 0, 1, -1, 0, 0, -1, 1, 0, 0, 1, 1, 0, 0, -1, -1, 0, 0, -1, 1],
    [-1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, -1, 0, 0, 1, -1, 0, 0, -1, -1, 0, 0, -1, -1, 0, 0, -1, 1, 0, 0],
    [1, 1, 0, 0, -1, 1, 0, 0, 1, -1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, -1, 1, 0, 0, 1, -1, 0, 0, 1, 1, 0, 0],
    [0, 0, 1, 1, 0, 0, -1, 1, 0, 0, -1, 1, 0, 0, -1, -1, 0, 0, 1, 1, 0, 0, -1, 1, 0, 0, -1, 1, 0, 0, -1, -1],
    [1, -1, 0, 0, 1, 1, 0, 0, -1, -1, 0, 0, 1, -1, 0, 0, 1, -1, 0, 0, 1, 1, 0, 0, -1, -1, 0, 0, 1, -1, 0, 0],
    [0, 0, -1, 1, 0, 0, -1, -1, 0, 0, -1, -1, 0, 0, 1, -1, 0, 0, -1, 1, 0, 0, -1, -1, 0, 0, -1, -1, 0, 0, 1, -1]
  ]

private def DZP_M2 : List (List ℤ) := [
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 1, 1, -1, -1, 1, -1, 1, -1, 1, 1, 1, 1, 1, -1],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 1, 1, 1, 1, -1, 1, -1, 1, -1, -1, 1, 1, 1, -1],
    [-1, 1, -1, -1, 1, 1, 1, -1, 1, -1, -1, -1, -1, -1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, -1, 1, 1, 1, 1, 1, -1, 1, -1, -1, -1, 1, 1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, 1, 1, -1, 1, -1, 1, 1, 1, 1, -1, 1, 1, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, 1, 1, -1, -1, 1, -1, -1, -1, -1, 1, -1, 1, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 1, -1, 1, -1, -1, -1, -1, -1, -1, 1, 1, -1, 1, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, -1, 1, 1, -1, -1, -1, -1, -1, -1, 1, -1, 1, -1, -1],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, -1, 1, -1, 1, 1, 1, -1, -1, -1, 1, 1, -1, 1, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 1, -1, -1, 1, 1, 1, -1, -1, -1, 1, -1, 1, -1, -1],
    [1, 1, 1, -1, 1, -1, 1, 1, -1, -1, 1, -1, -1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, 1, 1, -1, -1, 1, -1, -1, 1, 1, -1, 1, -1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, -1, 1, 1, -1, -1, -1, 1, 1, -1, -1, -1, -1, -1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [-1, 1, -1, -1, -1, -1, -1, 1, 1, -1, -1, -1, 1, 1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 1, 1, -1, -1, 1, -1, -1, 1, -1, -1, -1, -1, -1, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 1, 1, 1, 1, -1, 1, 1, -1, 1, 1, -1, -1, -1, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 1, 1, 1, 1, 1, -1, 1, -1, -1, -1, 1, 1, -1, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, -1, -1, 1, 1, 1, -1, 1, -1, -1, -1, -1, -1, 1, -1],
    [1, -1, -1, -1, -1, -1, 1, -1, 1, -1, 1, 1, -1, -1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, -1, -1, -1, 1, 1, -1, 1, -1, 1, -1, -1, -1, -1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, 1, -1, 1, 1, -1, -1, -1, -1, -1, -1, 1, -1, 1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [-1, -1, 1, -1, 1, -1, -1, -1, -1, -1, -1, 1, 1, -1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 1, 1, -1, 1, 1, 1, 1, -1, 1, -1, 1, 1, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 1, -1, 1, -1, -1, -1, -1, 1, -1, -1, 1, 1, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 1, 1, -1, 1, 1, -1, -1, 1, -1, 1, -1, -1, -1],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 1, -1, 1, -1, -1, 1, 1, -1, 1, 1, -1, -1, -1],
    [-1, -1, 1, -1, -1, 1, 1, 1, -1, -1, -1, 1, -1, 1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, 1, -1, 1, -1, 1, 1, 1, -1, -1, -1, 1, 1, -1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, -1, -1, -1, -1, -1, 1, -1, -1, 1, -1, -1, 1, 1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, -1, -1, -1, 1, 1, -1, 1, 1, -1, 1, 1, 1, 1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, -1, -1, -1, -1, -1, 1, 1, -1, -1, -1, 1, 1, -1, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 1, 1, -1, -1, -1, 1, 1, -1, -1, -1, -1, -1, 1, -1]
  ]
private def DZP_M4 : List (List ℤ) := [
    [1, -1, -1, -1, -1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, -1, -1, 1, -1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, -1, -1, -1, 1, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, -1, -1, -1, 1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 1, 1, 1, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, -1, -1, 1, -1, 1, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 1, -1, -1, -1, 1, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 1, 1, 1, -1, 1, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, -1, 1, -1, -1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 1, 1, 1, 1, -1],
    [0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 1, -1, -1, -1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, -1, 1, 1, 1, -1],
    [1, 1, -1, 1, -1, -1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, -1, -1, -1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, 1, -1, 1, 1, 1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, -1, 1, 1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, -1, 1, -1, -1, 1, -1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, -1, -1, -1, 1, 1, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 1, 1, 1, -1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 1, 1, -1, 1, 1, 1],
    [-1, 1, -1, -1, 1, -1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 1, 1, 1, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0],
    [-1, 1, -1, -1, -1, 1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 1, 1, -1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    [-1, -1, -1, 1, 1, 1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, -1, 1, -1, -1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0],
    [-1, -1, -1, 1, -1, -1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, -1, 1, 1, 1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, -1, -1, -1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, -1, 1, -1, -1, 1, -1],
    [0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 1, -1, -1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 1, -1, -1, -1, 1, -1],
    [1, -1, -1, -1, 1, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 1, 1, 1, -1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    [-1, 1, 1, 1, 1, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, -1, -1, 1, -1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 1, 1, -1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 1, 1, 1, -1, 1, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 1, 1, 1, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 1, 1, -1, 1, -1, -1],
    [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, -1, 1, 1, 1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, -1, 1, 1, 1, -1],
    [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, -1, 1, -1, -1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, -1, -1, -1, -1, 1],
    [1, 1, -1, 1, 1, 1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 1, -1, -1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    [-1, -1, 1, -1, 1, 1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, -1, -1, -1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, -1, 1, -1, -1, -1, 1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 1, 1, -1, 1, 1, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, -1, 1, -1, -1, 1, -1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 1, 1, 1, -1, -1, -1],
    [-1, 1, -1, -1, -1, 1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, -1, -1, 1, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, -1, 1, 1, -1, 1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 1, 1, 1, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0],
    [-1, -1, -1, 1, -1, -1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 1, -1, -1, -1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, 1, 1, -1, -1, -1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, -1, 1, -1, -1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, -1, 1, 1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 1, -1, -1, -1, 1, -1],
    [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, -1, -1, -1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 1, -1, 1, 1, -1, 1]
  ]
private def DZP_M8 : List (List ℤ) := [
    [0, 1, 0, 1, 0, 1, 0, 1, 0, -1, 0, -1, 0, 1, 0, 1, 0, 1, 0, -1, 0, -1, 0, 1, 0, 1, 0, -1, 0, 1, 0, -1],
    [-1, 0, 1, 0, -1, 0, 1, 0, 1, 0, -1, 0, -1, 0, 1, 0, -1, 0, -1, 0, 1, 0, 1, 0, -1, 0, -1, 0, -1, 0, -1, 0],
    [-1, 0, -1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, -1, 0, 1, 0, -1, 0, 1, 0, -1, 0, 1, 0, 1, 0, -1, 0],
    [0, -1, 0, 1, 0, 1, 0, -1, 0, 1, 0, -1, 0, 1, 0, -1, 0, -1, 0, -1, 0, -1, 0, -1, 0, -1, 0, -1, 0, 1, 0, 1],
    [1, 0, 1, 0, -1, 0, -1, 0, 1, 0, 1, 0, 1, 0, 1, 0, -1, 0, 1, 0, -1, 0, 1, 0, 1, 0, -1, 0, -1, 0, 1, 0],
    [0, 1, 0, -1, 0, -1, 0, 1, 0, 1, 0, -1, 0, 1, 0, -1, 0, -1, 0, -1, 0, -1, 0, -1, 0, 1, 0, 1, 0, -1, 0, -1],
    [0, -1, 0, -1, 0, -1, 0, -1, 0, -1, 0, -1, 0, 1, 0, 1, 0, 1, 0, -1, 0, -1, 0, 1, 0, -1, 0, 1, 0, -1, 0, 1],
    [1, 0, -1, 0, 1, 0, -1, 0, 1, 0, -1, 0, -1, 0, 1, 0, -1, 0, -1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0],
    [1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, -1, 0, -1, 0, 1, 0, -1, 0, -1, 0, 1, 0, -1, 0, 1, 0, -1, 0, 1, 0],
    [0, 1, 0, -1, 0, 1, 0, -1, 0, 1, 0, -1, 0, -1, 0, 1, 0, 1, 0, 1, 0, -1, 0, -1, 0, -1, 0, -1, 0, -1, 0, -1],
    [0, 1, 0, 1, 0, -1, 0, -1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, -1, 0, 1, 0, -1, 0, -1, 0, 1, 0, 1, 0, -1],
    [-1, 0, 1, 0, 1, 0, -1, 0, -1, 0, 1, 0, -1, 0, 1, 0, -1, 0, -1, 0, -1, 0, -1, 0, 1, 0, 1, 0, -1, 0, -1, 0],
    [0, 1, 0, 1, 0, -1, 0, -1, 0, -1, 0, -1, 0, -1, 0, -1, 0, -1, 0, 1, 0, -1, 0, 1, 0, -1, 0, 1, 0, 1, 0, -1],
    [-1, 0, 1, 0, 1, 0, -1, 0, 1, 0, -1, 0, 1, 0, -1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, -1, 0, -1, 0],
    [1, 0, 1, 0, 1, 0, 1, 0, -1, 0, -1, 0, 1, 0, 1, 0, -1, 0, 1, 0, 1, 0, -1, 0, -1, 0, 1, 0, -1, 0, 1, 0],
    [0, 1, 0, -1, 0, 1, 0, -1, 0, -1, 0, 1, 0, 1, 0, -1, 0, -1, 0, -1, 0, 1, 0, 1, 0, -1, 0, -1, 0, -1, 0, -1],
    [0, -1, 0, -1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, -1, 0, 1, 0, -1, 0, 1, 0, -1, 0, 1, 0, 1, 0, -1],
    [-1, 0, 1, 0, 1, 0, -1, 0, 1, 0, -1, 0, 1, 0, -1, 0, -1, 0, -1, 0, -1, 0, -1, 0, -1, 0, -1, 0, 1, 0, 1, 0],
    [-1, 0, -1, 0, -1, 0, -1, 0, 1, 0, 1, 0, -1, 0, -1, 0, -1, 0, 1, 0, 1, 0, -1, 0, -1, 0, 1, 0, -1, 0, 1, 0],
    [0, 1, 0, -1, 0, 1, 0, -1, 0, -1, 0, 1, 0, 1, 0, -1, 0, 1, 0, 1, 0, -1, 0, -1, 0, 1, 0, 1, 0, 1, 0, 1],
    [-1, 0, -1, 0, -1, 0, -1, 0, -1, 0, -1, 0, 1, 0, 1, 0, 1, 0, -1, 0, -1, 0, 1, 0, -1, 0, 1, 0, -1, 0, 1, 0],
    [0, 1, 0, -1, 0, 1, 0, -1, 0, 1, 0, -1, 0, -1, 0, 1, 0, -1, 0, -1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1],
    [0, -1, 0, -1, 0, 1, 0, 1, 0, -1, 0, -1, 0, -1, 0, -1, 0, 1, 0, -1, 0, 1, 0, -1, 0, -1, 0, 1, 0, 1, 0, -1],
    [-1, 0, 1, 0, 1, 0, -1, 0, -1, 0, 1, 0, -1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, -1, 0, -1, 0, 1, 0, 1, 0],
    [1, 0, 1, 0, -1, 0, -1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, -1, 0, 1, 0, -1, 0, -1, 0, 1, 0, 1, 0, -1, 0],
    [0, -1, 0, 1, 0, 1, 0, -1, 0, -1, 0, 1, 0, -1, 0, 1, 0, -1, 0, -1, 0, -1, 0, -1, 0, 1, 0, 1, 0, -1, 0, -1],
    [0, -1, 0, -1, 0, -1, 0, -1, 0, -1, 0, -1, 0, 1, 0, 1, 0, -1, 0, 1, 0, 1, 0, -1, 0, 1, 0, -1, 0, 1, 0, -1],
    [-1, 0, 1, 0, -1, 0, 1, 0, -1, 0, 1, 0, 1, 0, -1, 0, -1, 0, -1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0],
    [0, 1, 0, 1, 0, 1, 0, 1, 0, -1, 0, -1, 0, 1, 0, 1, 0, -1, 0, 1, 0, 1, 0, -1, 0, -1, 0, 1, 0, -1, 0, 1],
    [1, 0, -1, 0, 1, 0, -1, 0, -1, 0, 1, 0, 1, 0, -1, 0, -1, 0, -1, 0, 1, 0, 1, 0, -1, 0, -1, 0, -1, 0, -1, 0],
    [-1, 0, -1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, -1, 0, 1, 0, -1, 0, 1, 0, -1, 0, -1, 0, 1, 0],
    [0, 1, 0, -1, 0, -1, 0, 1, 0, -1, 0, 1, 0, -1, 0, 1, 0, -1, 0, -1, 0, -1, 0, -1, 0, -1, 0, -1, 0, 1, 0, 1]
  ]
private def DZP_M16 : List (List ℤ) := [
    [0, -1, 0, 1, 1, 0, -1, 0, 1, 0, -1, 0, 0, 1, 0, -1, 0, -1, 0, -1, 1, 0, 1, 0, -1, 0, -1, 0, 0, -1, 0, -1],
    [0, -1, 0, -1, 1, 0, 1, 0, -1, 0, -1, 0, 0, -1, 0, -1, 0, 1, 0, -1, -1, 0, 1, 0, -1, 0, 1, 0, 0, -1, 0, 1],
    [1, 0, 1, 0, 0, -1, 0, -1, 0, -1, 0, -1, -1, 0, -1, 0, -1, 0, 1, 0, 0, 1, 0, -1, 0, -1, 0, 1, -1, 0, 1, 0],
    [1, 0, -1, 0, 0, -1, 0, 1, 0, 1, 0, -1, 1, 0, -1, 0, 1, 0, 1, 0, 0, -1, 0, -1, 0, -1, 0, -1, -1, 0, -1, 0],
    [0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 0, -1, 0, -1, 0, 1, 0, -1, 1, 0, -1, 0, -1, 0, 1, 0, 0, 1, 0, -1],
    [0, -1, 0, 1, -1, 0, 1, 0, 1, 0, -1, 0, 0, -1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 0, -1, 0, -1],
    [-1, 0, 1, 0, 0, -1, 0, 1, 0, -1, 0, 1, 1, 0, -1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, -1, 0, -1, 1, 0, 1, 0],
    [1, 0, 1, 0, 0, 1, 0, 1, 0, -1, 0, -1, 1, 0, 1, 0, 1, 0, -1, 0, 0, 1, 0, -1, 0, 1, 0, -1, -1, 0, 1, 0],
    [0, -1, 0, -1, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, -1, -1, 0, 1, 0, 1, 0, -1, 0, 0, 1, 0, -1],
    [0, 1, 0, -1, -1, 0, 1, 0, 1, 0, -1, 0, 0, 1, 0, -1, 0, 1, 0, 1, -1, 0, -1, 0, -1, 0, -1, 0, 0, -1, 0, -1],
    [-1, 0, 1, 0, 0, 1, 0, -1, 0, 1, 0, -1, 1, 0, -1, 0, -1, 0, -1, 0, 0, 1, 0, 1, 0, -1, 0, -1, -1, 0, -1, 0],
    [1, 0, 1, 0, 0, -1, 0, -1, 0, 1, 0, 1, 1, 0, 1, 0, -1, 0, 1, 0, 0, 1, 0, -1, 0, 1, 0, -1, 1, 0, -1, 0],
    [0, -1, 0, 1, -1, 0, 1, 0, -1, 0, 1, 0, 0, 1, 0, -1, 0, 1, 0, 1, 1, 0, 1, 0, -1, 0, -1, 0, 0, 1, 0, 1],
    [0, -1, 0, -1, -1, 0, -1, 0, 1, 0, 1, 0, 0, -1, 0, -1, 0, -1, 0, 1, -1, 0, 1, 0, -1, 0, 1, 0, 0, 1, 0, -1],
    [-1, 0, -1, 0, 0, -1, 0, -1, 0, -1, 0, -1, 1, 0, 1, 0, -1, 0, 1, 0, 0, -1, 0, 1, 0, 1, 0, -1, -1, 0, 1, 0],
    [-1, 0, 1, 0, 0, -1, 0, 1, 0, 1, 0, -1, -1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, -1, 0, -1, 0],
    [0, 1, 0, -1, 1, 0, -1, 0, -1, 0, 1, 0, 0, 1, 0, -1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 0, -1, 0, -1],
    [0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 0, -1, 0, -1, 0, -1, 0, 1, -1, 0, 1, 0, 1, 0, -1, 0, 0, -1, 0, 1],
    [-1, 0, -1, 0, 0, -1, 0, -1, 0, 1, 0, 1, -1, 0, -1, 0, 1, 0, -1, 0, 0, 1, 0, -1, 0, 1, 0, -1, -1, 0, 1, 0],
    [-1, 0, 1, 0, 0, -1, 0, 1, 0, -1, 0, 1, 1, 0, -1, 0, -1, 0, -1, 0, 0, -1, 0, -1, 0, 1, 0, 1, -1, 0, -1, 0],
    [0, -1, 0, -1, 1, 0, 1, 0, -1, 0, -1, 0, 0, -1, 0, -1, 0, -1, 0, 1, 1, 0, -1, 0, 1, 0, -1, 0, 0, 1, 0, -1],
    [0, 1, 0, -1, -1, 0, 1, 0, -1, 0, 1, 0, 0, -1, 0, 1, 0, -1, 0, -1, 1, 0, 1, 0, -1, 0, -1, 0, 0, -1, 0, -1],
    [1, 0, -1, 0, 0, -1, 0, 1, 0, 1, 0, -1, 1, 0, -1, 0, -1, 0, -1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0],
    [-1, 0, -1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, -1, 0, 1, 0, 0, 1, 0, -1, 0, -1, 0, 1, -1, 0, 1, 0],
    [0, 1, 0, 1, 1, 0, 1, 0, -1, 0, -1, 0, 0, 1, 0, 1, 0, -1, 0, 1, -1, 0, 1, 0, -1, 0, 1, 0, 0, 1, 0, -1],
    [0, -1, 0, 1, -1, 0, 1, 0, -1, 0, 1, 0, 0, 1, 0, -1, 0, -1, 0, -1, -1, 0, -1, 0, 1, 0, 1, 0, 0, -1, 0, -1],
    [1, 0, -1, 0, 0, 1, 0, -1, 0, -1, 0, 1, 1, 0, -1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, -1, 0, -1, 0],
    [-1, 0, -1, 0, 0, -1, 0, -1, 0, -1, 0, -1, 1, 0, 1, 0, 1, 0, -1, 0, 0, 1, 0, -1, 0, -1, 0, 1, 1, 0, -1, 0],
    [0, 1, 0, -1, -1, 0, 1, 0, 1, 0, -1, 0, 0, 1, 0, -1, 0, -1, 0, -1, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1],
    [0, 1, 0, 1, -1, 0, -1, 0, -1, 0, -1, 0, 0, -1, 0, -1, 0, 1, 0, -1, -1, 0, 1, 0, 1, 0, -1, 0, 0, 1, 0, -1],
    [1, 0, 1, 0, 0, -1, 0, -1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0, -1, 0, 0, -1, 0, 1, 0, -1, 0, 1, -1, 0, 1, 0],
    [1, 0, -1, 0, 0, -1, 0, 1, 0, -1, 0, 1, -1, 0, 1, 0, -1, 0, -1, 0, 0, 1, 0, 1, 0, -1, 0, -1, -1, 0, -1, 0]
  ]
private def DZP_M3 : List (List ℤ) := [
    [1, 0, -1, 0, 0, -1, 0, 1, -1, 0, 1, 0, 0, 1, 0, -1, 0, 1, 0, -1, -1, 0, 1, 0, 0, -1, 0, 1, 1, 0, -1, 0],
    [1, 0, 1, 0, 0, -1, 0, -1, -1, 0, -1, 0, 0, 1, 0, 1, 0, 1, 0, 1, -1, 0, -1, 0, 0, -1, 0, -1, 1, 0, 1, 0],
    [0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1],
    [0, 1, 0, -1, 1, 0, -1, 0, 0, 1, 0, -1, 1, 0, -1, 0, 1, 0, -1, 0, 0, 1, 0, -1, 1, 0, -1, 0, 0, 1, 0, -1],
    [1, 0, 1, 0, 0, -1, 0, -1, 1, 0, 1, 0, 0, -1, 0, -1, 0, -1, 0, -1, 1, 0, 1, 0, 0, -1, 0, -1, 1, 0, 1, 0],
    [1, 0, -1, 0, 0, -1, 0, 1, 1, 0, -1, 0, 0, -1, 0, 1, 0, -1, 0, 1, 1, 0, -1, 0, 0, -1, 0, 1, 1, 0, -1, 0],
    [0, 1, 0, -1, 1, 0, -1, 0, 0, -1, 0, 1, -1, 0, 1, 0, -1, 0, 1, 0, 0, -1, 0, 1, 1, 0, -1, 0, 0, 1, 0, -1],
    [0, 1, 0, 1, 1, 0, 1, 0, 0, -1, 0, -1, -1, 0, -1, 0, -1, 0, -1, 0, 0, -1, 0, -1, 1, 0, 1, 0, 0, 1, 0, 1],
    [0, -1, 0, -1, 1, 0, 1, 0, 0, -1, 0, -1, 1, 0, 1, 0, -1, 0, -1, 0, 0, 1, 0, 1, -1, 0, -1, 0, 0, 1, 0, 1],
    [0, 1, 0, -1, -1, 0, 1, 0, 0, 1, 0, -1, -1, 0, 1, 0, 1, 0, -1, 0, 0, -1, 0, 1, 1, 0, -1, 0, 0, -1, 0, 1],
    [1, 0, -1, 0, 0, 1, 0, -1, -1, 0, 1, 0, 0, -1, 0, 1, 0, 1, 0, -1, 1, 0, -1, 0, 0, -1, 0, 1, -1, 0, 1, 0],
    [-1, 0, -1, 0, 0, -1, 0, -1, 1, 0, 1, 0, 0, 1, 0, 1, 0, -1, 0, -1, -1, 0, -1, 0, 0, 1, 0, 1, 1, 0, 1, 0],
    [0, -1, 0, 1, 1, 0, -1, 0, 0, 1, 0, -1, -1, 0, 1, 0, 1, 0, -1, 0, 0, -1, 0, 1, -1, 0, 1, 0, 0, 1, 0, -1],
    [0, 1, 0, 1, -1, 0, -1, 0, 0, -1, 0, -1, 1, 0, 1, 0, -1, 0, -1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, -1, 0, -1],
    [1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 0, -1, 0, -1, -1, 0, -1, 0, 0, -1, 0, -1, -1, 0, -1, 0],
    [-1, 0, 1, 0, 0, -1, 0, 1, -1, 0, 1, 0, 0, -1, 0, 1, 0, 1, 0, -1, 1, 0, -1, 0, 0, 1, 0, -1, 1, 0, -1, 0],
    [1, 0, 1, 0, 0, 1, 0, 1, -1, 0, -1, 0, 0, -1, 0, -1, 0, -1, 0, -1, -1, 0, -1, 0, 0, 1, 0, 1, 1, 0, 1, 0],
    [-1, 0, 1, 0, 0, -1, 0, 1, 1, 0, -1, 0, 0, 1, 0, -1, 0, 1, 0, -1, 1, 0, -1, 0, 0, -1, 0, 1, -1, 0, 1, 0],
    [0, 1, 0, -1, -1, 0, 1, 0, 0, 1, 0, -1, -1, 0, 1, 0, -1, 0, 1, 0, 0, 1, 0, -1, -1, 0, 1, 0, 0, 1, 0, -1],
    [0, -1, 0, -1, 1, 0, 1, 0, 0, -1, 0, -1, 1, 0, 1, 0, 1, 0, 1, 0, 0, -1, 0, -1, 1, 0, 1, 0, 0, -1, 0, -1],
    [1, 0, -1, 0, 0, 1, 0, -1, 1, 0, -1, 0, 0, 1, 0, -1, 0, 1, 0, -1, 1, 0, -1, 0, 0, 1, 0, -1, 1, 0, -1, 0],
    [-1, 0, -1, 0, 0, -1, 0, -1, -1, 0, -1, 0, 0, -1, 0, -1, 0, -1, 0, -1, -1, 0, -1, 0, 0, -1, 0, -1, -1, 0, -1, 0],
    [0, 1, 0, 1, -1, 0, -1, 0, 0, -1, 0, -1, 1, 0, 1, 0, 1, 0, 1, 0, 0, -1, 0, -1, -1, 0, -1, 0, 0, 1, 0, 1],
    [0, -1, 0, 1, 1, 0, -1, 0, 0, 1, 0, -1, -1, 0, 1, 0, -1, 0, 1, 0, 0, 1, 0, -1, 1, 0, -1, 0, 0, -1, 0, 1],
    [0, -1, 0, 1, -1, 0, 1, 0, 0, -1, 0, 1, -1, 0, 1, 0, 1, 0, -1, 0, 0, 1, 0, -1, 1, 0, -1, 0, 0, 1, 0, -1],
    [0, -1, 0, -1, -1, 0, -1, 0, 0, -1, 0, -1, -1, 0, -1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1],
    [1, 0, 1, 0, 0, -1, 0, -1, -1, 0, -1, 0, 0, 1, 0, 1, 0, -1, 0, -1, 1, 0, 1, 0, 0, 1, 0, 1, -1, 0, -1, 0],
    [1, 0, -1, 0, 0, -1, 0, 1, -1, 0, 1, 0, 0, 1, 0, -1, 0, -1, 0, 1, 1, 0, -1, 0, 0, 1, 0, -1, -1, 0, 1, 0],
    [0, -1, 0, -1, -1, 0, -1, 0, 0, 1, 0, 1, 1, 0, 1, 0, -1, 0, -1, 0, 0, -1, 0, -1, 1, 0, 1, 0, 0, 1, 0, 1],
    [0, -1, 0, 1, -1, 0, 1, 0, 0, 1, 0, -1, 1, 0, -1, 0, -1, 0, 1, 0, 0, -1, 0, 1, 1, 0, -1, 0, 0, 1, 0, -1],
    [1, 0, -1, 0, 0, -1, 0, 1, 1, 0, -1, 0, 0, -1, 0, 1, 0, 1, 0, -1, -1, 0, 1, 0, 0, 1, 0, -1, -1, 0, 1, 0],
    [1, 0, 1, 0, 0, -1, 0, -1, 1, 0, 1, 0, 0, -1, 0, -1, 0, 1, 0, 1, -1, 0, -1, 0, 0, 1, 0, 1, -1, 0, -1, 0]
  ]
private def DZP_M7 : List (List ℤ) := [
    [0, 0, -1, 1, 0, 0, -1, 1, 1, -1, 0, 0, -1, 1, 0, 0, -1, 1, 0, 0, 1, -1, 0, 0, 0, 0, -1, 1, 0, 0, -1, 1],
    [-1, -1, 0, 0, -1, -1, 0, 0, 0, 0, 1, 1, 0, 0, -1, -1, 0, 0, -1, -1, 0, 0, 1, 1, -1, -1, 0, 0, -1, -1, 0, 0],
    [0, 0, -1, -1, 0, 0, -1, -1, 1, 1, 0, 0, -1, -1, 0, 0, 1, 1, 0, 0, -1, -1, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1],
    [1, -1, 0, 0, 1, -1, 0, 0, 0, 0, -1, 1, 0, 0, 1, -1, 0, 0, -1, 1, 0, 0, 1, -1, -1, 1, 0, 0, -1, 1, 0, 0],
    [0, 0, -1, -1, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 0, 0, -1, -1, 0, 0, -1, -1, 0, 0, 0, 0, -1, -1, 0, 0, 1, 1],
    [1, -1, 0, 0, -1, 1, 0, 0, 0, 0, -1, 1, 0, 0, -1, 1, 0, 0, 1, -1, 0, 0, 1, -1, 1, -1, 0, 0, -1, 1, 0, 0],
    [0, 0, 1, -1, 0, 0, -1, 1, -1, 1, 0, 0, -1, 1, 0, 0, -1, 1, 0, 0, -1, 1, 0, 0, 0, 0, -1, 1, 0, 0, 1, -1],
    [1, 1, 0, 0, -1, -1, 0, 0, 0, 0, -1, -1, 0, 0, -1, -1, 0, 0, -1, -1, 0, 0, -1, -1, -1, -1, 0, 0, 1, 1, 0, 0],
    [0, 0, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, -1, -1, 0, 0, 1, 1, 0, 0, -1, -1, 0, 0, 0, 0, -1, -1, 0, 0, -1, -1],
    [1, -1, 0, 0, 1, -1, 0, 0, 0, 0, 1, -1, 0, 0, -1, 1, 0, 0, 1, -1, 0, 0, -1, 1, -1, 1, 0, 0, -1, 1, 0, 0],
    [0, 0, 1, -1, 0, 0, 1, -1, 1, -1, 0, 0, -1, 1, 0, 0, -1, 1, 0, 0, 1, -1, 0, 0, 0, 0, 1, -1, 0, 0, 1, -1],
    [-1, -1, 0, 0, -1, -1, 0, 0, 0, 0, -1, -1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, -1, -1, -1, -1, 0, 0, -1, -1, 0, 0],
    [0, 0, 1, -1, 0, 0, -1, 1, 1, -1, 0, 0, 1, -1, 0, 0, 1, -1, 0, 0, 1, -1, 0, 0, 0, 0, -1, 1, 0, 0, 1, -1],
    [-1, -1, 0, 0, 1, 1, 0, 0, 0, 0, -1, -1, 0, 0, -1, -1, 0, 0, -1, -1, 0, 0, -1, -1, 1, 1, 0, 0, -1, -1, 0, 0],
    [0, 0, -1, -1, 0, 0, 1, 1, -1, -1, 0, 0, -1, -1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, -1, -1, 0, 0, 1, 1],
    [-1, 1, 0, 0, 1, -1, 0, 0, 0, 0, -1, 1, 0, 0, -1, 1, 0, 0, 1, -1, 0, 0, 1, -1, -1, 1, 0, 0, 1, -1, 0, 0],
    [1, -1, 0, 0, -1, 1, 0, 0, 0, 0, 1, -1, 0, 0, 1, -1, 0, 0, 1, -1, 0, 0, 1, -1, -1, 1, 0, 0, 1, -1, 0, 0],
    [0, 0, 1, 1, 0, 0, -1, -1, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, -1, -1, 0, 0, 1, 1],
    [1, 1, 0, 0, -1, -1, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, -1, -1, 0, 0, -1, -1, 1, 1, 0, 0, -1, -1, 0, 0],
    [0, 0, -1, 1, 0, 0, 1, -1, -1, 1, 0, 0, -1, 1, 0, 0, 1, -1, 0, 0, 1, -1, 0, 0, 0, 0, -1, 1, 0, 0, 1, -1],
    [-1, -1, 0, 0, -1, -1, 0, 0, 0, 0, -1, -1, 0, 0, 1, 1, 0, 0, -1, -1, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 0, 0],
    [0, 0, 1, -1, 0, 0, 1, -1, 1, -1, 0, 0, -1, 1, 0, 0, 1, -1, 0, 0, -1, 1, 0, 0, 0, 0, -1, 1, 0, 0, -1, 1],
    [1, -1, 0, 0, 1, -1, 0, 0, 0, 0, 1, -1, 0, 0, -1, 1, 0, 0, -1, 1, 0, 0, 1, -1, 1, -1, 0, 0, 1, -1, 0, 0],
    [0, 0, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, -1, -1, 0, 0, -1, -1, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1],
    [1, 1, 0, 0, -1, -1, 0, 0, 0, 0, -1, -1, 0, 0, -1, -1, 0, 0, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, -1, -1, 0, 0],
    [0, 0, 1, -1, 0, 0, -1, 1, -1, 1, 0, 0, -1, 1, 0, 0, 1, -1, 0, 0, 1, -1, 0, 0, 0, 0, 1, -1, 0, 0, -1, 1],
    [1, -1, 0, 0, -1, 1, 0, 0, 0, 0, -1, 1, 0, 0, -1, 1, 0, 0, -1, 1, 0, 0, -1, 1, -1, 1, 0, 0, 1, -1, 0, 0],
    [0, 0, -1, -1, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, -1, -1],
    [-1, 1, 0, 0, -1, 1, 0, 0, 0, 0, 1, -1, 0, 0, -1, 1, 0, 0, -1, 1, 0, 0, 1, -1, -1, 1, 0, 0, -1, 1, 0, 0],
    [0, 0, 1, 1, 0, 0, 1, 1, -1, -1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, -1, -1, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1],
    [1, 1, 0, 0, 1, 1, 0, 0, 0, 0, -1, -1, 0, 0, 1, 1, 0, 0, -1, -1, 0, 0, 1, 1, -1, -1, 0, 0, -1, -1, 0, 0],
    [0, 0, 1, -1, 0, 0, 1, -1, -1, 1, 0, 0, 1, -1, 0, 0, -1, 1, 0, 0, 1, -1, 0, 0, 0, 0, -1, 1, 0, 0, -1, 1]
  ]
private def DZP_M15 : List (List ℤ) := [
    [0, 0, 1, 1, 0, 0, -1, 1, 0, 0, -1, 1, 0, 0, -1, -1, 0, 0, -1, -1, 0, 0, 1, -1, 0, 0, 1, -1, 0, 0, 1, 1],
    [-1, -1, 0, 0, 1, -1, 0, 0, -1, 1, 0, 0, -1, -1, 0, 0, 1, 1, 0, 0, -1, 1, 0, 0, 1, -1, 0, 0, 1, 1, 0, 0],
    [0, 0, 1, -1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, -1, 1, 0, 0, -1, 1, 0, 0, -1, -1, 0, 0, -1, -1, 0, 0, 1, -1],
    [1, -1, 0, 0, 1, 1, 0, 0, -1, -1, 0, 0, 1, -1, 0, 0, -1, 1, 0, 0, -1, -1, 0, 0, 1, 1, 0, 0, -1, 1, 0, 0],
    [1, 1, 0, 0, 1, -1, 0, 0, 1, -1, 0, 0, -1, -1, 0, 0, 1, 1, 0, 0, 1, -1, 0, 0, 1, -1, 0, 0, -1, -1, 0, 0],
    [0, 0, -1, -1, 0, 0, -1, 1, 0, 0, 1, -1, 0, 0, -1, -1, 0, 0, -1, -1, 0, 0, -1, 1, 0, 0, 1, -1, 0, 0, -1, -1],
    [-1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, -1, 0, 0, -1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, -1, 0, 0],
    [0, 0, -1, 1, 0, 0, 1, 1, 0, 0, -1, -1, 0, 0, -1, 1, 0, 0, -1, 1, 0, 0, 1, 1, 0, 0, -1, -1, 0, 0, -1, 1],
    [1, -1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, -1, 1, 0, 0, -1, 1, 0, 0, -1, -1, 0, 0, -1, -1, 0, 0, 1, -1, 0, 0],
    [0, 0, -1, 1, 0, 0, -1, -1, 0, 0, 1, 1, 0, 0, -1, 1, 0, 0, 1, -1, 0, 0, 1, 1, 0, 0, -1, -1, 0, 0, 1, -1],
    [-1, -1, 0, 0, 1, -1, 0, 0, 1, -1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, -1, 1, 0, 0, -1, 1, 0, 0, -1, -1, 0, 0],
    [0, 0, -1, -1, 0, 0, 1, -1, 0, 0, -1, 1, 0, 0, -1, -1, 0, 0, 1, 1, 0, 0, -1, 1, 0, 0, 1, -1, 0, 0, 1, 1],
    [0, 0, -1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, -1, 0, 0, -1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, -1],
    [1, -1, 0, 0, -1, -1, 0, 0, 1, 1, 0, 0, 1, -1, 0, 0, 1, -1, 0, 0, -1, -1, 0, 0, 1, 1, 0, 0, 1, -1, 0, 0],
    [0, 0, -1, -1, 0, 0, -1, 1, 0, 0, -1, 1, 0, 0, 1, 1, 0, 0, -1, -1, 0, 0, -1, 1, 0, 0, -1, 1, 0, 0, 1, 1],
    [-1, -1, 0, 0, -1, 1, 0, 0, 1, -1, 0, 0, -1, -1, 0, 0, -1, -1, 0, 0, -1, 1, 0, 0, 1, -1, 0, 0, -1, -1, 0, 0],
    [0, 0, -1, 1, 0, 0, 1, 1, 0, 0, -1, -1, 0, 0, -1, 1, 0, 0, 1, -1, 0, 0, -1, -1, 0, 0, 1, 1, 0, 0, 1, -1],
    [-1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, -1, 0, 0, 1, -1, 0, 0, -1, -1, 0, 0, -1, -1, 0, 0, -1, 1, 0, 0],
    [0, 0, 1, 1, 0, 0, 1, -1, 0, 0, -1, 1, 0, 0, 1, 1, 0, 0, -1, -1, 0, 0, -1, 1, 0, 0, 1, -1, 0, 0, -1, -1],
    [-1, -1, 0, 0, -1, 1, 0, 0, -1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, -1, 0, 0, 1, -1, 0, 0, -1, -1, 0, 0],
    [1, -1, 0, 0, 1, 1, 0, 0, -1, -1, 0, 0, 1, -1, 0, 0, 1, -1, 0, 0, 1, 1, 0, 0, -1, -1, 0, 0, 1, -1, 0, 0],
    [0, 0, 1, -1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, -1, 1, 0, 0, 1, -1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, -1, 1],
    [1, 1, 0, 0, -1, 1, 0, 0, 1, -1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, -1, 1, 0, 0, 1, -1, 0, 0, 1, 1, 0, 0],
    [0, 0, -1, -1, 0, 0, 1, -1, 0, 0, 1, -1, 0, 0, 1, 1, 0, 0, -1, -1, 0, 0, 1, -1, 0, 0, 1, -1, 0, 0, 1, 1],
    [-1, -1, 0, 0, -1, 1, 0, 0, 1, -1, 0, 0, -1, -1, 0, 0, 1, 1, 0, 0, 1, -1, 0, 0, -1, 1, 0, 0, 1, 1, 0, 0],
    [0, 0, -1, -1, 0, 0, -1, 1, 0, 0, -1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, -1, 0, 0, 1, -1, 0, 0, -1, -1],
    [-1, 1, 0, 0, 1, 1, 0, 0, -1, -1, 0, 0, -1, 1, 0, 0, 1, -1, 0, 0, -1, -1, 0, 0, 1, 1, 0, 0, 1, -1, 0, 0],
    [0, 0, 1, -1, 0, 0, -1, -1, 0, 0, -1, -1, 0, 0, -1, 1, 0, 0, -1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, -1],
    [0, 0, -1, -1, 0, 0, 1, -1, 0, 0, -1, 1, 0, 0, -1, -1, 0, 0, -1, -1, 0, 0, 1, -1, 0, 0, -1, 1, 0, 0, -1, -1],
    [-1, -1, 0, 0, 1, -1, 0, 0, 1, -1, 0, 0, 1, 1, 0, 0, -1, -1, 0, 0, 1, -1, 0, 0, 1, -1, 0, 0, 1, 1, 0, 0],
    [0, 0, 1, -1, 0, 0, 1, 1, 0, 0, -1, -1, 0, 0, 1, -1, 0, 0, 1, -1, 0, 0, 1, 1, 0, 0, -1, -1, 0, 0, 1, -1],
    [-1, 1, 0, 0, -1, -1, 0, 0, -1, -1, 0, 0, 1, -1, 0, 0, -1, 1, 0, 0, -1, -1, 0, 0, -1, -1, 0, 0, 1, -1, 0, 0]
  ]


/-- **Exact `32D` `E_{10}` bipartite half-step orders (`CRY-381`, `CRY-385`, `runs 1574, 1577`):**
`UF10_R ^ 4 = -1`, `UG10_R ^ 4 = -1`, AND the machine's own bipartite full tick `UD10_R = UG10_R * UF10_R`
satisfies `UD10_R ^ 31 = 1`, `orderOf UD10_R = 31`, and `UD10_R.trace = 1`! -/
theorem UF10_UG10_UD10_halfsteps_exact_orders :
    UF10_R ^ 4 = -1 ∧
    UG10_R ^ 4 = -1 ∧
    UD10_R ^ 31 = 1 ∧
    UD10_R ≠ 1 ∧
    orderOf UD10_R = 31 ∧
    UD10_R.trace = 1 := by
  have hcomm : ∀ i j : Fin 10, adjCN i.val j.val = false → U32 i * U32 j = U32 j * U32 i :=
    fun i j h => U32_SO32_braid_and_comm.2.2 i j h
  have hpow4 : ∀ k : Fin 10, U32 k ^ 4 = -1 := fun k => (U32_SO32_braid_and_comm.1 k).2.2
  have hcomm5 : ∀ (A B C D E : Matrix (Fin 32) (Fin 32) ℝ),
      A * B = B * A → A * C = C * A → A * D = D * A → A * E = E * A →
      B * C = C * B → B * D = D * B → B * E = E * B →
      C * D = D * C → C * E = E * C → D * E = E * D →
      (A * B * C * D * E) ^ 4 = A ^ 4 * B ^ 4 * C ^ 4 * D ^ 4 * E ^ 4 := by
    intro A B C D E hAB hAC hAD hAE hBC hBD hBE hCD hCE hDE
    have c1 : Commute A B := hAB
    have c2 : Commute (A * B) C := Commute.mul_left hAC hBC
    have c3 : Commute (A * B * C) D := Commute.mul_left (Commute.mul_left hAD hBD) hCD
    have c4 : Commute (A * B * C * D) E :=
      Commute.mul_left (Commute.mul_left (Commute.mul_left hAE hBE) hCE) hDE
    rw [c4.mul_pow, c3.mul_pow, c2.mul_pow, c1.mul_pow]
  have hF4 : UF10_R ^ 4 = -1 := by
    unfold UF10_R
    rw [hcomm5 (U32 1) (U32 2) (U32 4) (U32 6) (U32 8)
      (hcomm 1 2 (by decide)) (hcomm 1 4 (by decide)) (hcomm 1 6 (by decide)) (hcomm 1 8 (by decide))
      (hcomm 2 4 (by decide)) (hcomm 2 6 (by decide)) (hcomm 2 8 (by decide))
      (hcomm 4 6 (by decide)) (hcomm 4 8 (by decide)) (hcomm 6 8 (by decide))]
    simp only [hpow4]; norm_num
  have hG4 : UG10_R ^ 4 = -1 := by
    unfold UG10_R
    rw [hcomm5 (U32 0) (U32 3) (U32 5) (U32 7) (U32 9)
      (hcomm 0 3 (by decide)) (hcomm 0 5 (by decide)) (hcomm 0 7 (by decide)) (hcomm 0 9 (by decide))
      (hcomm 3 5 (by decide)) (hcomm 3 7 (by decide)) (hcomm 3 9 (by decide))
      (hcomm 5 7 (by decide)) (hcomm 5 9 (by decide)) (hcomm 7 9 (by decide))]
    simp only [hpow4]; norm_num
  have hD := order31_from_chain UD10_R D4L D_M2 D_M4 D_M8 D_M16 D_M3 D_M7 D_M15
    UD10_R_eq_quarter_D4 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨hF4, hG4, hD.1, hD.2.1, hD.2.2.1, hD.2.2.2⟩

set_option maxHeartbeats 800000 in
/-- **Universal order-`31` chiral grading theorem (`CRY-385`, `run 1577`, Hostile Read U):**
for ALL THREE built-in `Z_2` gradings `P ∈ {Z32_R, PF32_R, ZP32_R}`, `UD10_R * P` STILL has exact
finite order **`31`** and trace **`1`**, forcing exact `31`-fold `k = +-pi/2` crossings in the `32`-band
`E_{10}` chiral geodesic walk! -/
theorem UD10_chiral_gradings_exact_order_31 :
    ((UD10_R * Z32_R) ^ 31 = 1 ∧ orderOf (UD10_R * Z32_R) = 31 ∧ (UD10_R * Z32_R).trace = 1) ∧
    ((UD10_R * PF32_R) ^ 31 = 1 ∧ orderOf (UD10_R * PF32_R) = 31 ∧ (UD10_R * PF32_R).trace = 1) ∧
    ((UD10_R * ZP32_R) ^ 31 = 1 ∧ orderOf (UD10_R * ZP32_R) = 31 ∧ (UD10_R * ZP32_R).trace = 1) := by
  have hDlen : D4L.length = 32 := by decide +kernel
  have hDZeq : DZ4L = mulRightDiagL D4L (fun j => if j.val % 2 = 0 then 1 else -1) := by decide +kernel
  have hDPeq : DP4L = mulRightDiagL D4L (fun j => if j.val < 16 then 1 else -1) := by decide +kernel
  have hDZPeq : DZP4L = mulRightDiagL D4L (fun j => if (j.val % 2 = 0) ↔ (j.val < 16) then 1 else -1) := by decide +kernel
  have hZ : UD10_R * Z32_R = (1 / 4 : ℝ) • (toMat32Z DZ4L).map (Int.cast : ℤ → ℝ) := by
    rw [UD10_R_eq_quarter_D4, Z32_R, Matrix.smul_mul, mapR_mul32, hDZeq,
        mulRightDiag_len D4L hDlen _ Z32 (fun i j => by unfold Z32; simp only [Matrix.of_apply]; split_ifs <;> simp_all)]
  have hP : UD10_R * PF32_R = (1 / 4 : ℝ) • (toMat32Z DP4L).map (Int.cast : ℤ → ℝ) := by
    rw [UD10_R_eq_quarter_D4, PF32_R, Matrix.smul_mul, mapR_mul32, hDPeq,
        mulRightDiag_len D4L hDlen _ PF32 (fun i j => by unfold PF32; simp only [Matrix.of_apply]; split_ifs <;> simp_all)]
  have hZP : UD10_R * ZP32_R = (1 / 4 : ℝ) • (toMat32Z DZP4L).map (Int.cast : ℤ → ℝ) := by
    rw [UD10_R_eq_quarter_D4, ZP32_R, Matrix.smul_mul, mapR_mul32, hDZPeq,
        mulRightDiag_len D4L hDlen _ ZP32 (fun i j => by unfold ZP32; simp only [Matrix.of_apply]; split_ifs <;> simp_all)]
  have rZ := order31_from_chain (UD10_R * Z32_R) DZ4L DZ_M2 DZ_M4 DZ_M8 DZ_M16 DZ_M3 DZ_M7 DZ_M15
    hZ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have rP := order31_from_chain (UD10_R * PF32_R) DP4L DP_M2 DP_M4 DP_M8 DP_M16 DP_M3 DP_M7 DP_M15
    hP (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have rZP := order31_from_chain (UD10_R * ZP32_R) DZP4L DZP_M2 DZP_M4 DZP_M8 DZP_M16 DZP_M3 DZP_M7 DZP_M15
    hZP (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨⟨rZ.1, rZ.2.2.1, rZ.2.2.2⟩, ⟨rP.1, rP.2.2.1, rP.2.2.2⟩, ⟨rZP.1, rZP.2.2.1, rZP.2.2.2⟩⟩

/-- Exact `k = 0, omega = 0` eigenspace projector `Q0_R = (1/31) * sum_{m=0}^{30} UD10_R^m`. -/
noncomputable def Q0_R : Matrix (Fin 32) (Fin 32) ℝ :=
  (1 / 31 : ℝ) • ∑ m : Fin 31, UD10_R ^ m.val

private def SD_IntL : List (List ℤ) := [
    [14, -5, -5, -4, -4, -5, 5, 4, 4, -5, -5, 4, -14, -5, 5, -4, -5, -4, -4, -5, 5, -14, -4, -5, -5, 4, -14, -5, 5, 14, -14, -5],
    [-5, 4, 4, -3, -3, 4, -4, 3, 3, 4, 4, 3, 5, 4, -4, -3, 4, -3, -3, 4, -4, 5, -3, 4, 4, 3, 5, 4, -4, -5, 5, 4],
    [-5, 4, 4, -3, -3, 4, -4, 3, 3, 4, 4, 3, 5, 4, -4, -3, 4, -3, -3, 4, -4, 5, -3, 4, 4, 3, 5, 4, -4, -5, 5, 4],
    [-4, -3, -3, 10, 10, -3, 3, -10, -10, -3, -3, -10, 4, -3, 3, 10, -3, 10, 10, -3, 3, 4, 10, -3, -3, -10, 4, -3, 3, -4, 4, -3],
    [-4, -3, -3, 10, 10, -3, 3, -10, -10, -3, -3, -10, 4, -3, 3, 10, -3, 10, 10, -3, 3, 4, 10, -3, -3, -10, 4, -3, 3, -4, 4, -3],
    [-5, 4, 4, -3, -3, 4, -4, 3, 3, 4, 4, 3, 5, 4, -4, -3, 4, -3, -3, 4, -4, 5, -3, 4, 4, 3, 5, 4, -4, -5, 5, 4],
    [5, -4, -4, 3, 3, -4, 4, -3, -3, -4, -4, -3, -5, -4, 4, 3, -4, 3, 3, -4, 4, -5, 3, -4, -4, -3, -5, -4, 4, 5, -5, -4],
    [4, 3, 3, -10, -10, 3, -3, 10, 10, 3, 3, 10, -4, 3, -3, -10, 3, -10, -10, 3, -3, -4, -10, 3, 3, 10, -4, 3, -3, 4, -4, 3],
    [4, 3, 3, -10, -10, 3, -3, 10, 10, 3, 3, 10, -4, 3, -3, -10, 3, -10, -10, 3, -3, -4, -10, 3, 3, 10, -4, 3, -3, 4, -4, 3],
    [-5, 4, 4, -3, -3, 4, -4, 3, 3, 4, 4, 3, 5, 4, -4, -3, 4, -3, -3, 4, -4, 5, -3, 4, 4, 3, 5, 4, -4, -5, 5, 4],
    [-5, 4, 4, -3, -3, 4, -4, 3, 3, 4, 4, 3, 5, 4, -4, -3, 4, -3, -3, 4, -4, 5, -3, 4, 4, 3, 5, 4, -4, -5, 5, 4],
    [4, 3, 3, -10, -10, 3, -3, 10, 10, 3, 3, 10, -4, 3, -3, -10, 3, -10, -10, 3, -3, -4, -10, 3, 3, 10, -4, 3, -3, 4, -4, 3],
    [-14, 5, 5, 4, 4, 5, -5, -4, -4, 5, 5, -4, 14, 5, -5, 4, 5, 4, 4, 5, -5, 14, 4, 5, 5, -4, 14, 5, -5, -14, 14, 5],
    [-5, 4, 4, -3, -3, 4, -4, 3, 3, 4, 4, 3, 5, 4, -4, -3, 4, -3, -3, 4, -4, 5, -3, 4, 4, 3, 5, 4, -4, -5, 5, 4],
    [5, -4, -4, 3, 3, -4, 4, -3, -3, -4, -4, -3, -5, -4, 4, 3, -4, 3, 3, -4, 4, -5, 3, -4, -4, -3, -5, -4, 4, 5, -5, -4],
    [-4, -3, -3, 10, 10, -3, 3, -10, -10, -3, -3, -10, 4, -3, 3, 10, -3, 10, 10, -3, 3, 4, 10, -3, -3, -10, 4, -3, 3, -4, 4, -3],
    [-5, 4, 4, -3, -3, 4, -4, 3, 3, 4, 4, 3, 5, 4, -4, -3, 4, -3, -3, 4, -4, 5, -3, 4, 4, 3, 5, 4, -4, -5, 5, 4],
    [-4, -3, -3, 10, 10, -3, 3, -10, -10, -3, -3, -10, 4, -3, 3, 10, -3, 10, 10, -3, 3, 4, 10, -3, -3, -10, 4, -3, 3, -4, 4, -3],
    [-4, -3, -3, 10, 10, -3, 3, -10, -10, -3, -3, -10, 4, -3, 3, 10, -3, 10, 10, -3, 3, 4, 10, -3, -3, -10, 4, -3, 3, -4, 4, -3],
    [-5, 4, 4, -3, -3, 4, -4, 3, 3, 4, 4, 3, 5, 4, -4, -3, 4, -3, -3, 4, -4, 5, -3, 4, 4, 3, 5, 4, -4, -5, 5, 4],
    [5, -4, -4, 3, 3, -4, 4, -3, -3, -4, -4, -3, -5, -4, 4, 3, -4, 3, 3, -4, 4, -5, 3, -4, -4, -3, -5, -4, 4, 5, -5, -4],
    [-14, 5, 5, 4, 4, 5, -5, -4, -4, 5, 5, -4, 14, 5, -5, 4, 5, 4, 4, 5, -5, 14, 4, 5, 5, -4, 14, 5, -5, -14, 14, 5],
    [-4, -3, -3, 10, 10, -3, 3, -10, -10, -3, -3, -10, 4, -3, 3, 10, -3, 10, 10, -3, 3, 4, 10, -3, -3, -10, 4, -3, 3, -4, 4, -3],
    [-5, 4, 4, -3, -3, 4, -4, 3, 3, 4, 4, 3, 5, 4, -4, -3, 4, -3, -3, 4, -4, 5, -3, 4, 4, 3, 5, 4, -4, -5, 5, 4],
    [-5, 4, 4, -3, -3, 4, -4, 3, 3, 4, 4, 3, 5, 4, -4, -3, 4, -3, -3, 4, -4, 5, -3, 4, 4, 3, 5, 4, -4, -5, 5, 4],
    [4, 3, 3, -10, -10, 3, -3, 10, 10, 3, 3, 10, -4, 3, -3, -10, 3, -10, -10, 3, -3, -4, -10, 3, 3, 10, -4, 3, -3, 4, -4, 3],
    [-14, 5, 5, 4, 4, 5, -5, -4, -4, 5, 5, -4, 14, 5, -5, 4, 5, 4, 4, 5, -5, 14, 4, 5, 5, -4, 14, 5, -5, -14, 14, 5],
    [-5, 4, 4, -3, -3, 4, -4, 3, 3, 4, 4, 3, 5, 4, -4, -3, 4, -3, -3, 4, -4, 5, -3, 4, 4, 3, 5, 4, -4, -5, 5, 4],
    [5, -4, -4, 3, 3, -4, 4, -3, -3, -4, -4, -3, -5, -4, 4, 3, -4, 3, 3, -4, 4, -5, 3, -4, -4, -3, -5, -4, 4, 5, -5, -4],
    [14, -5, -5, -4, -4, -5, 5, 4, 4, -5, -5, 4, -14, -5, 5, -4, -5, -4, -4, -5, 5, -14, -4, -5, -5, 4, -14, -5, 5, 14, -14, -5],
    [-14, 5, 5, 4, 4, 5, -5, -4, -4, 5, 5, -4, 14, 5, -5, 4, 5, 4, 4, 5, -5, 14, 4, 5, 5, -4, 14, 5, -5, -14, 14, 5],
    [-5, 4, 4, -3, -3, 4, -4, 3, 3, 4, 4, 3, 5, 4, -4, -3, 4, -3, -3, 4, -4, 5, -3, 4, 4, 3, 5, 4, -4, -5, 5, 4]
  ]
private def RD_IntL : List (List ℤ) := [
    [265, -74, -123, -26, -127, -78, 49, -10, 71, -92, -69, 112, -207, -112, 87, 6, -87, -98, -95, -66, 71, -164, 9, -102, -7, 90, -209, -60, 51, 210, -211, -60],
    [-71, 120, 29, -62, -99, 24, -69, 4, 57, 60, 85, 18, 99, 76, -25, -38, 87, -54, -13, 64, -37, 46, 3, 68, 85, 48, 51, 84, -83, -58, 65, 84],
    [-22, 87, 120, -45, -20, 115, -36, 49, 40, -35, 52, 63, 50, 43, -54, -83, -8, -37, -58, 31, -128, 121, -42, 97, 52, 31, 126, 51, -50, -71, 78, 51],
    [-90, -25, -42, 207, 134, -15, 10, -179, -118, -73, -84, -143, 38, -85, 70, 127, -132, 139, 116, -45, 48, 101, 166, -17, -22, -119, 74, -91, 36, -61, 48, -29],
    [11, 12, -67, 156, 207, -40, 97, -128, -129, -160, -47, -92, 61, -48, 33, 138, -95, 150, 127, -70, -51, 186, 177, 20, -47, -130, 97, -116, 61, -84, 9, -54],
    [-67, 92, 1, -72, -47, 120, -41, 14, 5, 32, 57, 28, 95, 48, 3, -48, 59, -126, -85, 98, -71, 104, -7, 40, -5, 58, 109, 56, -55, -54, 61, 118],
    [96, -47, -80, 77, -10, -75, 120, -81, -72, -111, -74, -33, -62, -65, 76, 53, -76, 7, 28, -53, 26, -9, 74, -57, -12, -1, -76, -73, 72, 83, -90, -11],
    [126, 83, 38, -111, -162, 73, -6, 207, 146, 7, 80, 171, -74, 19, -66, -155, 4, -105, -144, 41, -106, -13, -132, 75, 80, 147, -48, 25, -32, 35, -84, 25],
    [45, 30, 47, -172, -161, 82, -15, 144, 207, -46, 27, 170, -55, 28, -13, -154, 13, -166, -143, 50, -53, 6, -131, 84, 27, 146, -29, 34, -41, 78, -65, 34],
    [-53, 56, 151, -14, 73, 84, -5, 80, 133, 120, 83, 32, 19, 74, -147, -114, 23, 56, -27, 0, -97, 90, -135, 66, 21, 0, 95, 20, -81, -102, 47, 20],
    [-76, 31, 64, -3, -40, 59, -42, 7, 60, 33, 120, 83, 42, 49, -122, -41, 60, 5, -78, 37, -72, 113, -62, 41, 120, 51, 56, 57, -56, -63, 70, 57],
    [4, 69, 24, -147, -198, 59, -54, 119, 120, 55, 4, 207, -76, 5, 10, -129, -10, -203, -180, 27, -30, -15, -106, 61, 66, 183, -50, 11, -18, 37, -86, 73],
    [-199, 46, 95, 78, 55, 50, -83, -42, -61, 126, 103, -40, 265, 84, -121, 108, 121, 26, 85, 100, -43, 160, 43, 12, 41, -80, 205, 94, -85, -206, 207, 32],
    [-33, 40, 73, -2, -39, 68, -51, 68, 59, 42, 67, 82, 61, 120, -131, -40, 69, 6, -15, 46, -81, 70, -61, 50, 67, 50, 75, 66, -65, -82, 89, 4],
    [58, -91, -62, 17, 54, -119, 40, -21, -74, 31, 6, -97, -24, 15, 120, 55, 66, 71, 92, -35, 132, -219, 14, -101, -56, -65, -100, 7, 54, 107, -52, -55],
    [-122, -49, -4, 163, 152, -39, 34, -135, -136, 27, -46, -161, 8, -47, 32, 207, -94, 157, 134, -69, 72, 71, 122, -41, -46, -137, 44, -53, 60, -93, 18, -53],
    [-58, 29, 124, 45, 8, 57, -40, 83, 74, 93, 56, 97, 24, 47, -182, 7, 120, -9, -30, 35, -70, 95, -76, 39, 118, 65, 38, 55, -54, -107, 52, -7],
    [-18, -33, -50, 151, 140, 39, 80, -185, -124, -143, -92, -87, 90, -93, 16, 133, -78, 207, 122, -53, -6, 153, 172, -25, -30, -125, 64, -99, 44, -51, 38, -37],
    [-21, -74, -29, 174, 163, -2, 59, -146, -147, -60, -9, -110, 31, -72, -5, 156, -57, 168, 207, -32, 35, 32, 133, -66, -9, -148, 67, -16, 23, -54, 103, -78],
    [-79, 52, 85, -42, -17, 18, -63, 46, 37, 116, 79, 60, 45, 70, -81, -18, 81, -34, -55, 120, -31, 54, -39, 0, 79, 28, 59, 78, -77, -66, 73, 78],
    [74, -79, 12, 39, 138, -45, 90, 19, -34, -19, -44, -57, -102, -35, -16, 15, -46, 93, 52, -85, 120, -111, -26, -89, -106, -87, -54, -43, 42, 61, -68, -105],
    [-242, 99, 24, 15, -70, 41, -136, -103, -122, 55, 32, -101, 246, 75, 74, 45, 50, -37, 84, 91, -34, 265, 166, 127, 94, -17, 186, 85, -76, -187, 188, 147],
    [-125, -90, -45, 124, 113, -80, 13, -158, -159, 48, -25, -184, 73, -26, 73, 168, -11, 118, 157, -48, 113, -50, 207, -82, -25, -160, 47, 30, 39, -34, 83, -32],
    [-43, 48, 19, -70, -107, 76, -59, 12, 3, 50, 75, 26, 133, 66, -15, -46, 77, -62, -21, 116, -27, 18, -5, 120, 75, 56, 85, 74, -73, -30, 99, 74],
    [-138, 31, 64, -65, -40, 121, -104, 7, 60, 95, -4, 21, 104, 49, -60, -41, -2, -57, -78, 37, -10, 51, -62, 41, 120, 51, 56, 57, -56, -63, 70, 57],
    [26, 39, 56, -171, -160, 29, -86, 143, 144, 87, 36, 107, -36, 37, -22, -153, 22, -165, -142, 59, 0, -99, -130, 31, 36, 207, -72, 43, -50, 59, -46, 43],
    [-197, 94, 19, 42, 19, 36, -69, -68, -87, 50, 89, -66, 201, 70, -45, 72, 107, 52, 49, 86, -91, 220, 69, 60, 89, -44, 265, 80, -71, -204, 205, 80],
    [-85, 32, 65, 4, 29, 60, -43, 62, 53, 96, 59, 76, 51, 50, -123, -34, 61, 12, -71, 38, -73, 60, -117, 42, 59, 44, 65, 120, -57, -72, 79, 58],
    [94, -33, -66, 51, 26, -61, 44, -55, -46, -35, -60, -69, -60, -51, 62, 27, -62, 43, 64, -39, 74, -69, 48, -43, -60, -37, -74, -59, 120, 81, -88, -59],
    [196, -87, -74, -55, -32, -91, 62, 81, 38, -43, -82, 79, -200, -63, 38, -23, -38, -65, -62, -79, 84, -219, -82, -115, -82, 57, -202, -73, 64, 265, -204, -73],
    [-195, 80, 67, 68, 107, 84, -55, -32, -51, 98, 75, -30, 199, 56, -93, 98, 93, 78, 13, 72, -77, 218, 33, 46, 75, -70, 201, 66, -57, -202, 265, 66],
    [-85, 32, 65, -58, -33, -2, -105, 62, 53, 96, 59, 14, 113, 112, -61, -34, 123, -50, -9, 38, -11, -2, -55, 42, 59, 44, 65, 58, -57, -72, 79, 120]
  ]
private def I4MinusDL : List (List ℤ) := [
    [3, -1, 1, -1, 0, 0, 0, 0, -1, 1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, -1, 1, 0, 0, 0, 0, 1, -1, 1, 1],
    [-1, 5, 1, 1, 0, 0, 0, 0, -1, -1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, -1, -1, 0, 0, 0, 0, 1, 1, 1, -1],
    [0, 0, 4, 0, -1, -1, 1, -1, 0, 0, 0, 0, 1, -1, 1, 1, 1, 1, -1, 1, 0, 0, 0, 0, -1, 1, -1, -1, 0, 0, 0, 0],
    [0, 0, 0, 4, -1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, -1, 1, -1, -1, -1, 0, 0, 0, 0, -1, -1, -1, 1, 0, 0, 0, 0],
    [0, 0, 0, 0, 3, 1, -1, -1, 0, 0, 0, 0, -1, -1, 1, -1, 1, -1, 1, 1, 0, 0, 0, 0, 1, 1, -1, 1, 0, 0, 0, 0],
    [0, 0, 0, 0, -1, 3, -1, 1, 0, 0, 0, 0, -1, 1, 1, 1, 1, 1, 1, -1, 0, 0, 0, 0, 1, -1, -1, -1, 0, 0, 0, 0],
    [-1, 1, -1, -1, 0, 0, 4, 0, 1, 1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 1, 1, 0, 0, 0, 0, -1, -1, 1, -1],
    [-1, -1, -1, 1, 0, 0, 0, 4, 1, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, -1, 0, 0, 0, 0, -1, 1, 1, 1],
    [1, 1, -1, 1, 0, 0, 0, 0, 3, 1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 1, -1, 0, 0, 0, 0, 1, -1, 1, 1],
    [1, -1, -1, -1, 0, 0, 0, 0, -1, 3, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, -1],
    [0, 0, 0, 0, 1, 1, -1, 1, 0, 0, 4, 0, 1, -1, 1, 1, -1, -1, 1, -1, 0, 0, 0, 0, -1, 1, -1, -1, 0, 0, 0, 0],
    [0, 0, 0, 0, 1, -1, -1, -1, 0, 0, 0, 4, 1, 1, 1, -1, -1, 1, 1, 1, 0, 0, 0, 0, -1, -1, -1, 1, 0, 0, 0, 0],
    [0, 0, 0, 0, 1, -1, 1, 1, 0, 0, 0, 0, 3, -1, 1, -1, -1, 1, -1, -1, 0, 0, 0, 0, 1, 1, -1, 1, 0, 0, 0, 0],
    [0, 0, 0, 0, 1, 1, 1, -1, 0, 0, 0, 0, -1, 5, 1, 1, -1, -1, -1, 1, 0, 0, 0, 0, 1, -1, -1, -1, 0, 0, 0, 0],
    [1, -1, 1, 1, 0, 0, 0, 0, 1, 1, -1, 1, 0, 0, 4, 0, 0, 0, 0, 0, -1, 1, -1, -1, 0, 0, 0, 0, -1, -1, 1, -1],
    [1, 1, 1, -1, 0, 0, 0, 0, 1, -1, -1, -1, 0, 0, 0, 4, 0, 0, 0, 0, -1, -1, -1, 1, 0, 0, 0, 0, -1, 1, 1, 1],
    [0, 0, 0, 0, -1, 1, -1, -1, 0, 0, 0, 0, -1, -1, 1, -1, 3, 1, -1, -1, 0, 0, 0, 0, -1, -1, 1, -1, 0, 0, 0, 0],
    [0, 0, 0, 0, -1, -1, -1, 1, 0, 0, 0, 0, -1, 1, 1, 1, -1, 3, -1, 1, 0, 0, 0, 0, -1, 1, 1, 1, 0, 0, 0, 0],
    [-1, 1, -1, -1, 0, 0, 0, 0, 1, 1, -1, 1, 0, 0, 0, 0, 0, 0, 4, 0, -1, 1, -1, -1, 0, 0, 0, 0, 1, 1, -1, 1],
    [-1, -1, -1, 1, 0, 0, 0, 0, 1, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 4, -1, -1, -1, 1, 0, 0, 0, 0, 1, -1, -1, -1],
    [1, 1, -1, 1, 0, 0, 0, 0, 1, -1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 5, 1, -1, 1, 0, 0, 0, 0, 1, -1, 1, 1],
    [1, -1, -1, -1, 0, 0, 0, 0, 1, 1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, -1, -1, 0, 0, 0, 0, 1, 1, 1, -1],
    [0, 0, 0, 0, 1, 1, -1, 1, 0, 0, 0, 0, -1, 1, -1, -1, 1, 1, -1, 1, 0, 0, 4, 0, -1, 1, -1, -1, 0, 0, 0, 0],
    [0, 0, 0, 0, 1, -1, -1, -1, 0, 0, 0, 0, -1, -1, -1, 1, 1, -1, -1, -1, 0, 0, 0, 4, -1, -1, -1, 1, 0, 0, 0, 0],
    [0, 0, 0, 0, 1, -1, 1, 1, 0, 0, 0, 0, -1, -1, 1, -1, 1, -1, 1, 1, 0, 0, 0, 0, 3, -1, 1, -1, 0, 0, 0, 0],
    [0, 0, 0, 0, 1, 1, 1, -1, 0, 0, 0, 0, -1, 1, 1, 1, 1, 1, 1, -1, 0, 0, 0, 0, -1, 5, 1, 1, 0, 0, 0, 0],
    [1, -1, 1, 1, 0, 0, 0, 0, 1, 1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 1, 1, 0, 0, 4, 0, 1, 1, -1, 1],
    [1, 1, 1, -1, 0, 0, 0, 0, 1, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, -1, 0, 0, 0, 4, 1, -1, -1, -1],
    [-1, -1, 1, -1, 0, 0, 0, 0, 1, -1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 1, -1, 0, 0, 0, 0, 5, -1, 1, 1],
    [-1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 1, 1, 0, 0, 0, 0, 1, 5, 1, -1],
    [0, 0, 0, 0, -1, -1, 1, -1, 0, 0, 0, 0, -1, 1, -1, -1, -1, -1, 1, -1, 0, 0, 0, 0, -1, 1, -1, -1, 0, 0, 4, 0],
    [0, 0, 0, 0, -1, 1, 1, 1, 0, 0, 0, 0, -1, -1, -1, 1, -1, 1, 1, 1, 0, 0, 0, 0, -1, -1, -1, 1, 0, 0, 0, 4]
  ]
private def RHSResL : List (List ℤ) := [
    [440, 20, 20, 16, 16, 20, -20, -16, -16, 20, 20, -16, 56, 20, -20, 16, 20, 16, 16, 20, -20, 56, 16, 20, 20, -16, 56, 20, -20, -56, 56, 20],
    [20, 480, -16, 12, 12, -16, 16, -12, -12, -16, -16, -12, -20, -16, 16, 12, -16, 12, 12, -16, 16, -20, 12, -16, -16, -12, -20, -16, 16, 20, -20, -16],
    [20, -16, 480, 12, 12, -16, 16, -12, -12, -16, -16, -12, -20, -16, 16, 12, -16, 12, 12, -16, 16, -20, 12, -16, -16, -12, -20, -16, 16, 20, -20, -16],
    [16, 12, 12, 456, -40, 12, -12, 40, 40, 12, 12, 40, -16, 12, -12, -40, 12, -40, -40, 12, -12, -16, -40, 12, 12, 40, -16, 12, -12, 16, -16, 12],
    [16, 12, 12, -40, 456, 12, -12, 40, 40, 12, 12, 40, -16, 12, -12, -40, 12, -40, -40, 12, -12, -16, -40, 12, 12, 40, -16, 12, -12, 16, -16, 12],
    [20, -16, -16, 12, 12, 480, 16, -12, -12, -16, -16, -12, -20, -16, 16, 12, -16, 12, 12, -16, 16, -20, 12, -16, -16, -12, -20, -16, 16, 20, -20, -16],
    [-20, 16, 16, -12, -12, 16, 480, 12, 12, 16, 16, 12, 20, 16, -16, -12, 16, -12, -12, 16, -16, 20, -12, 16, 16, 12, 20, 16, -16, -20, 20, 16],
    [-16, -12, -12, 40, 40, -12, 12, 456, -40, -12, -12, -40, 16, -12, 12, 40, -12, 40, 40, -12, 12, 16, 40, -12, -12, -40, 16, -12, 12, -16, 16, -12],
    [-16, -12, -12, 40, 40, -12, 12, -40, 456, -12, -12, -40, 16, -12, 12, 40, -12, 40, 40, -12, 12, 16, 40, -12, -12, -40, 16, -12, 12, -16, 16, -12],
    [20, -16, -16, 12, 12, -16, 16, -12, -12, 480, -16, -12, -20, -16, 16, 12, -16, 12, 12, -16, 16, -20, 12, -16, -16, -12, -20, -16, 16, 20, -20, -16],
    [20, -16, -16, 12, 12, -16, 16, -12, -12, -16, 480, -12, -20, -16, 16, 12, -16, 12, 12, -16, 16, -20, 12, -16, -16, -12, -20, -16, 16, 20, -20, -16],
    [-16, -12, -12, 40, 40, -12, 12, -40, -40, -12, -12, 456, 16, -12, 12, 40, -12, 40, 40, -12, 12, 16, 40, -12, -12, -40, 16, -12, 12, -16, 16, -12],
    [56, -20, -20, -16, -16, -20, 20, 16, 16, -20, -20, 16, 440, -20, 20, -16, -20, -16, -16, -20, 20, -56, -16, -20, -20, 16, -56, -20, 20, 56, -56, -20],
    [20, -16, -16, 12, 12, -16, 16, -12, -12, -16, -16, -12, -20, 480, 16, 12, -16, 12, 12, -16, 16, -20, 12, -16, -16, -12, -20, -16, 16, 20, -20, -16],
    [-20, 16, 16, -12, -12, 16, -16, 12, 12, 16, 16, 12, 20, 16, 480, -12, 16, -12, -12, 16, -16, 20, -12, 16, 16, 12, 20, 16, -16, -20, 20, 16],
    [16, 12, 12, -40, -40, 12, -12, 40, 40, 12, 12, 40, -16, 12, -12, 456, 12, -40, -40, 12, -12, -16, -40, 12, 12, 40, -16, 12, -12, 16, -16, 12],
    [20, -16, -16, 12, 12, -16, 16, -12, -12, -16, -16, -12, -20, -16, 16, 12, 480, 12, 12, -16, 16, -20, 12, -16, -16, -12, -20, -16, 16, 20, -20, -16],
    [16, 12, 12, -40, -40, 12, -12, 40, 40, 12, 12, 40, -16, 12, -12, -40, 12, 456, -40, 12, -12, -16, -40, 12, 12, 40, -16, 12, -12, 16, -16, 12],
    [16, 12, 12, -40, -40, 12, -12, 40, 40, 12, 12, 40, -16, 12, -12, -40, 12, -40, 456, 12, -12, -16, -40, 12, 12, 40, -16, 12, -12, 16, -16, 12],
    [20, -16, -16, 12, 12, -16, 16, -12, -12, -16, -16, -12, -20, -16, 16, 12, -16, 12, 12, 480, 16, -20, 12, -16, -16, -12, -20, -16, 16, 20, -20, -16],
    [-20, 16, 16, -12, -12, 16, -16, 12, 12, 16, 16, 12, 20, 16, -16, -12, 16, -12, -12, 16, 480, 20, -12, 16, 16, 12, 20, 16, -16, -20, 20, 16],
    [56, -20, -20, -16, -16, -20, 20, 16, 16, -20, -20, 16, -56, -20, 20, -16, -20, -16, -16, -20, 20, 440, -16, -20, -20, 16, -56, -20, 20, 56, -56, -20],
    [16, 12, 12, -40, -40, 12, -12, 40, 40, 12, 12, 40, -16, 12, -12, -40, 12, -40, -40, 12, -12, -16, 456, 12, 12, 40, -16, 12, -12, 16, -16, 12],
    [20, -16, -16, 12, 12, -16, 16, -12, -12, -16, -16, -12, -20, -16, 16, 12, -16, 12, 12, -16, 16, -20, 12, 480, -16, -12, -20, -16, 16, 20, -20, -16],
    [20, -16, -16, 12, 12, -16, 16, -12, -12, -16, -16, -12, -20, -16, 16, 12, -16, 12, 12, -16, 16, -20, 12, -16, 480, -12, -20, -16, 16, 20, -20, -16],
    [-16, -12, -12, 40, 40, -12, 12, -40, -40, -12, -12, -40, 16, -12, 12, 40, -12, 40, 40, -12, 12, 16, 40, -12, -12, 456, 16, -12, 12, -16, 16, -12],
    [56, -20, -20, -16, -16, -20, 20, 16, 16, -20, -20, 16, -56, -20, 20, -16, -20, -16, -16, -20, 20, -56, -16, -20, -20, 16, 440, -20, 20, 56, -56, -20],
    [20, -16, -16, 12, 12, -16, 16, -12, -12, -16, -16, -12, -20, -16, 16, 12, -16, 12, 12, -16, 16, -20, 12, -16, -16, -12, -20, 480, 16, 20, -20, -16],
    [-20, 16, 16, -12, -12, 16, -16, 12, 12, 16, 16, 12, 20, 16, -16, -12, 16, -12, -12, 16, -16, 20, -12, 16, 16, 12, 20, 16, 480, -20, 20, 16],
    [-56, 20, 20, 16, 16, 20, -20, -16, -16, 20, 20, -16, 56, 20, -20, 16, 20, 16, 16, 20, -20, 56, 16, 20, 20, -16, 56, 20, -20, 440, 56, 20],
    [56, -20, -20, -16, -16, -20, 20, 16, 16, -20, -20, 16, -56, -20, 20, -16, -20, -16, -16, -20, 20, -56, -16, -20, -20, 16, -56, -20, 20, 56, 440, -20],
    [20, -16, -16, 12, 12, -16, 16, -12, -12, -16, -16, -12, -20, -16, 16, 12, -16, 12, 12, -16, 16, -20, 12, -16, -16, -12, -20, -16, 16, 20, -20, 480]
  ]
private def BZ_L : List (List ℤ) := [
    [360, -164, -164, -32, -32, -164, 164, 32, 32, -164, -164, 32, -360, -164, 164, -32, -164, -32, -32, -164, 164, -360, -32, -164, -164, 32, -360, -164, 164, 360, -360, -164],
    [-164, 32, 32, 100, 100, 32, -32, -100, -100, 32, 32, -100, 164, 32, -32, 100, 32, 100, 100, 32, -32, 164, 100, 32, 32, -100, 164, 32, -32, -164, 164, 32],
    [-164, 32, 32, 100, 100, 32, -32, -100, -100, 32, 32, -100, 164, 32, -32, 100, 32, 100, 100, 32, -32, 164, 100, 32, 32, -100, 164, 32, -32, -164, 164, 32],
    [-32, 100, 100, -168, -168, 100, -100, 168, 168, 100, 100, 168, 32, 100, -100, -168, 100, -168, -168, 100, -100, 32, -168, 100, 100, 168, 32, 100, -100, -32, 32, 100],
    [-32, 100, 100, -168, -168, 100, -100, 168, 168, 100, 100, 168, 32, 100, -100, -168, 100, -168, -168, 100, -100, 32, -168, 100, 100, 168, 32, 100, -100, -32, 32, 100],
    [-164, 32, 32, 100, 100, 32, -32, -100, -100, 32, 32, -100, 164, 32, -32, 100, 32, 100, 100, 32, -32, 164, 100, 32, 32, -100, 164, 32, -32, -164, 164, 32],
    [164, -32, -32, -100, -100, -32, 32, 100, 100, -32, -32, 100, -164, -32, 32, -100, -32, -100, -100, -32, 32, -164, -100, -32, -32, 100, -164, -32, 32, 164, -164, -32],
    [32, -100, -100, 168, 168, -100, 100, -168, -168, -100, -100, -168, -32, -100, 100, 168, -100, 168, 168, -100, 100, -32, 168, -100, -100, -168, -32, -100, 100, 32, -32, -100],
    [32, -100, -100, 168, 168, -100, 100, -168, -168, -100, -100, -168, -32, -100, 100, 168, -100, 168, 168, -100, 100, -32, 168, -100, -100, -168, -32, -100, 100, 32, -32, -100],
    [-164, 32, 32, 100, 100, 32, -32, -100, -100, 32, 32, -100, 164, 32, -32, 100, 32, 100, 100, 32, -32, 164, 100, 32, 32, -100, 164, 32, -32, -164, 164, 32],
    [-164, 32, 32, 100, 100, 32, -32, -100, -100, 32, 32, -100, 164, 32, -32, 100, 32, 100, 100, 32, -32, 164, 100, 32, 32, -100, 164, 32, -32, -164, 164, 32],
    [32, -100, -100, 168, 168, -100, 100, -168, -168, -100, -100, -168, -32, -100, 100, 168, -100, 168, 168, -100, 100, -32, 168, -100, -100, -168, -32, -100, 100, 32, -32, -100],
    [-360, 164, 164, 32, 32, 164, -164, -32, -32, 164, 164, -32, 360, 164, -164, 32, 164, 32, 32, 164, -164, 360, 32, 164, 164, -32, 360, 164, -164, -360, 360, 164],
    [-164, 32, 32, 100, 100, 32, -32, -100, -100, 32, 32, -100, 164, 32, -32, 100, 32, 100, 100, 32, -32, 164, 100, 32, 32, -100, 164, 32, -32, -164, 164, 32],
    [164, -32, -32, -100, -100, -32, 32, 100, 100, -32, -32, 100, -164, -32, 32, -100, -32, -100, -100, -32, 32, -164, -100, -32, -32, 100, -164, -32, 32, 164, -164, -32],
    [-32, 100, 100, -168, -168, 100, -100, 168, 168, 100, 100, 168, 32, 100, -100, -168, 100, -168, -168, 100, -100, 32, -168, 100, 100, 168, 32, 100, -100, -32, 32, 100],
    [-164, 32, 32, 100, 100, 32, -32, -100, -100, 32, 32, -100, 164, 32, -32, 100, 32, 100, 100, 32, -32, 164, 100, 32, 32, -100, 164, 32, -32, -164, 164, 32],
    [-32, 100, 100, -168, -168, 100, -100, 168, 168, 100, 100, 168, 32, 100, -100, -168, 100, -168, -168, 100, -100, 32, -168, 100, 100, 168, 32, 100, -100, -32, 32, 100],
    [-32, 100, 100, -168, -168, 100, -100, 168, 168, 100, 100, 168, 32, 100, -100, -168, 100, -168, -168, 100, -100, 32, -168, 100, 100, 168, 32, 100, -100, -32, 32, 100],
    [-164, 32, 32, 100, 100, 32, -32, -100, -100, 32, 32, -100, 164, 32, -32, 100, 32, 100, 100, 32, -32, 164, 100, 32, 32, -100, 164, 32, -32, -164, 164, 32],
    [164, -32, -32, -100, -100, -32, 32, 100, 100, -32, -32, 100, -164, -32, 32, -100, -32, -100, -100, -32, 32, -164, -100, -32, -32, 100, -164, -32, 32, 164, -164, -32],
    [-360, 164, 164, 32, 32, 164, -164, -32, -32, 164, 164, -32, 360, 164, -164, 32, 164, 32, 32, 164, -164, 360, 32, 164, 164, -32, 360, 164, -164, -360, 360, 164],
    [-32, 100, 100, -168, -168, 100, -100, 168, 168, 100, 100, 168, 32, 100, -100, -168, 100, -168, -168, 100, -100, 32, -168, 100, 100, 168, 32, 100, -100, -32, 32, 100],
    [-164, 32, 32, 100, 100, 32, -32, -100, -100, 32, 32, -100, 164, 32, -32, 100, 32, 100, 100, 32, -32, 164, 100, 32, 32, -100, 164, 32, -32, -164, 164, 32],
    [-164, 32, 32, 100, 100, 32, -32, -100, -100, 32, 32, -100, 164, 32, -32, 100, 32, 100, 100, 32, -32, 164, 100, 32, 32, -100, 164, 32, -32, -164, 164, 32],
    [32, -100, -100, 168, 168, -100, 100, -168, -168, -100, -100, -168, -32, -100, 100, 168, -100, 168, 168, -100, 100, -32, 168, -100, -100, -168, -32, -100, 100, 32, -32, -100],
    [-360, 164, 164, 32, 32, 164, -164, -32, -32, 164, 164, -32, 360, 164, -164, 32, 164, 32, 32, 164, -164, 360, 32, 164, 164, -32, 360, 164, -164, -360, 360, 164],
    [-164, 32, 32, 100, 100, 32, -32, -100, -100, 32, 32, -100, 164, 32, -32, 100, 32, 100, 100, 32, -32, 164, 100, 32, 32, -100, 164, 32, -32, -164, 164, 32],
    [164, -32, -32, -100, -100, -32, 32, 100, 100, -32, -32, 100, -164, -32, 32, -100, -32, -100, -100, -32, 32, -164, -100, -32, -32, 100, -164, -32, 32, 164, -164, -32],
    [360, -164, -164, -32, -32, -164, 164, 32, 32, -164, -164, 32, -360, -164, 164, -32, -164, -32, -32, -164, 164, -360, -32, -164, -164, 32, -360, -164, 164, 360, -360, -164],
    [-360, 164, 164, 32, 32, 164, -164, -32, -32, 164, 164, -32, 360, 164, -164, 32, 164, 32, 32, 164, -164, 360, 32, 164, 164, -32, 360, 164, -164, -360, 360, 164],
    [-164, 32, 32, 100, 100, 32, -32, -100, -100, 32, 32, -100, 164, 32, -32, 100, 32, 100, 100, 32, -32, 164, 100, 32, 32, -100, 164, 32, -32, -164, 164, 32]
  ]
private def BP_L : List (List ℤ) := [
    [-360, 164, 164, 32, 32, 164, -164, -32, -32, 164, 164, -32, 360, 164, -164, 32, 164, 32, 32, 164, -164, 360, 32, 164, 164, -32, 360, 164, -164, -360, 360, 164],
    [164, -32, -32, -100, -100, -32, 32, 100, 100, -32, -32, 100, -164, -32, 32, -100, -32, -100, -100, -32, 32, -164, -100, -32, -32, 100, -164, -32, 32, 164, -164, -32],
    [164, -32, -32, -100, -100, -32, 32, 100, 100, -32, -32, 100, -164, -32, 32, -100, -32, -100, -100, -32, 32, -164, -100, -32, -32, 100, -164, -32, 32, 164, -164, -32],
    [32, -100, -100, 168, 168, -100, 100, -168, -168, -100, -100, -168, -32, -100, 100, 168, -100, 168, 168, -100, 100, -32, 168, -100, -100, -168, -32, -100, 100, 32, -32, -100],
    [32, -100, -100, 168, 168, -100, 100, -168, -168, -100, -100, -168, -32, -100, 100, 168, -100, 168, 168, -100, 100, -32, 168, -100, -100, -168, -32, -100, 100, 32, -32, -100],
    [164, -32, -32, -100, -100, -32, 32, 100, 100, -32, -32, 100, -164, -32, 32, -100, -32, -100, -100, -32, 32, -164, -100, -32, -32, 100, -164, -32, 32, 164, -164, -32],
    [-164, 32, 32, 100, 100, 32, -32, -100, -100, 32, 32, -100, 164, 32, -32, 100, 32, 100, 100, 32, -32, 164, 100, 32, 32, -100, 164, 32, -32, -164, 164, 32],
    [-32, 100, 100, -168, -168, 100, -100, 168, 168, 100, 100, 168, 32, 100, -100, -168, 100, -168, -168, 100, -100, 32, -168, 100, 100, 168, 32, 100, -100, -32, 32, 100],
    [-32, 100, 100, -168, -168, 100, -100, 168, 168, 100, 100, 168, 32, 100, -100, -168, 100, -168, -168, 100, -100, 32, -168, 100, 100, 168, 32, 100, -100, -32, 32, 100],
    [164, -32, -32, -100, -100, -32, 32, 100, 100, -32, -32, 100, -164, -32, 32, -100, -32, -100, -100, -32, 32, -164, -100, -32, -32, 100, -164, -32, 32, 164, -164, -32],
    [164, -32, -32, -100, -100, -32, 32, 100, 100, -32, -32, 100, -164, -32, 32, -100, -32, -100, -100, -32, 32, -164, -100, -32, -32, 100, -164, -32, 32, 164, -164, -32],
    [-32, 100, 100, -168, -168, 100, -100, 168, 168, 100, 100, 168, 32, 100, -100, -168, 100, -168, -168, 100, -100, 32, -168, 100, 100, 168, 32, 100, -100, -32, 32, 100],
    [360, -164, -164, -32, -32, -164, 164, 32, 32, -164, -164, 32, -360, -164, 164, -32, -164, -32, -32, -164, 164, -360, -32, -164, -164, 32, -360, -164, 164, 360, -360, -164],
    [164, -32, -32, -100, -100, -32, 32, 100, 100, -32, -32, 100, -164, -32, 32, -100, -32, -100, -100, -32, 32, -164, -100, -32, -32, 100, -164, -32, 32, 164, -164, -32],
    [-164, 32, 32, 100, 100, 32, -32, -100, -100, 32, 32, -100, 164, 32, -32, 100, 32, 100, 100, 32, -32, 164, 100, 32, 32, -100, 164, 32, -32, -164, 164, 32],
    [32, -100, -100, 168, 168, -100, 100, -168, -168, -100, -100, -168, -32, -100, 100, 168, -100, 168, 168, -100, 100, -32, 168, -100, -100, -168, -32, -100, 100, 32, -32, -100],
    [164, -32, -32, -100, -100, -32, 32, 100, 100, -32, -32, 100, -164, -32, 32, -100, -32, -100, -100, -32, 32, -164, -100, -32, -32, 100, -164, -32, 32, 164, -164, -32],
    [32, -100, -100, 168, 168, -100, 100, -168, -168, -100, -100, -168, -32, -100, 100, 168, -100, 168, 168, -100, 100, -32, 168, -100, -100, -168, -32, -100, 100, 32, -32, -100],
    [32, -100, -100, 168, 168, -100, 100, -168, -168, -100, -100, -168, -32, -100, 100, 168, -100, 168, 168, -100, 100, -32, 168, -100, -100, -168, -32, -100, 100, 32, -32, -100],
    [164, -32, -32, -100, -100, -32, 32, 100, 100, -32, -32, 100, -164, -32, 32, -100, -32, -100, -100, -32, 32, -164, -100, -32, -32, 100, -164, -32, 32, 164, -164, -32],
    [-164, 32, 32, 100, 100, 32, -32, -100, -100, 32, 32, -100, 164, 32, -32, 100, 32, 100, 100, 32, -32, 164, 100, 32, 32, -100, 164, 32, -32, -164, 164, 32],
    [360, -164, -164, -32, -32, -164, 164, 32, 32, -164, -164, 32, -360, -164, 164, -32, -164, -32, -32, -164, 164, -360, -32, -164, -164, 32, -360, -164, 164, 360, -360, -164],
    [32, -100, -100, 168, 168, -100, 100, -168, -168, -100, -100, -168, -32, -100, 100, 168, -100, 168, 168, -100, 100, -32, 168, -100, -100, -168, -32, -100, 100, 32, -32, -100],
    [164, -32, -32, -100, -100, -32, 32, 100, 100, -32, -32, 100, -164, -32, 32, -100, -32, -100, -100, -32, 32, -164, -100, -32, -32, 100, -164, -32, 32, 164, -164, -32],
    [164, -32, -32, -100, -100, -32, 32, 100, 100, -32, -32, 100, -164, -32, 32, -100, -32, -100, -100, -32, 32, -164, -100, -32, -32, 100, -164, -32, 32, 164, -164, -32],
    [-32, 100, 100, -168, -168, 100, -100, 168, 168, 100, 100, 168, 32, 100, -100, -168, 100, -168, -168, 100, -100, 32, -168, 100, 100, 168, 32, 100, -100, -32, 32, 100],
    [360, -164, -164, -32, -32, -164, 164, 32, 32, -164, -164, 32, -360, -164, 164, -32, -164, -32, -32, -164, 164, -360, -32, -164, -164, 32, -360, -164, 164, 360, -360, -164],
    [164, -32, -32, -100, -100, -32, 32, 100, 100, -32, -32, 100, -164, -32, 32, -100, -32, -100, -100, -32, 32, -164, -100, -32, -32, 100, -164, -32, 32, 164, -164, -32],
    [-164, 32, 32, 100, 100, 32, -32, -100, -100, 32, 32, -100, 164, 32, -32, 100, 32, 100, 100, 32, -32, 164, 100, 32, 32, -100, 164, 32, -32, -164, 164, 32],
    [-360, 164, 164, 32, 32, 164, -164, -32, -32, 164, 164, -32, 360, 164, -164, 32, 164, 32, 32, 164, -164, 360, 32, 164, 164, -32, 360, 164, -164, -360, 360, 164],
    [360, -164, -164, -32, -32, -164, 164, 32, 32, -164, -164, 32, -360, -164, 164, -32, -164, -32, -32, -164, 164, -360, -32, -164, -164, 32, -360, -164, 164, 360, -360, -164],
    [164, -32, -32, -100, -100, -32, 32, 100, 100, -32, -32, 100, -164, -32, 32, -100, -32, -100, -100, -32, 32, -164, -100, -32, -32, 100, -164, -32, 32, 164, -164, -32]
  ]
private def BZP_L : List (List ℤ) := [
    [360, -164, -164, -32, -32, -164, 164, 32, 32, -164, -164, 32, -360, -164, 164, -32, -164, -32, -32, -164, 164, -360, -32, -164, -164, 32, -360, -164, 164, 360, -360, -164],
    [-164, 32, 32, 100, 100, 32, -32, -100, -100, 32, 32, -100, 164, 32, -32, 100, 32, 100, 100, 32, -32, 164, 100, 32, 32, -100, 164, 32, -32, -164, 164, 32],
    [-164, 32, 32, 100, 100, 32, -32, -100, -100, 32, 32, -100, 164, 32, -32, 100, 32, 100, 100, 32, -32, 164, 100, 32, 32, -100, 164, 32, -32, -164, 164, 32],
    [-32, 100, 100, -168, -168, 100, -100, 168, 168, 100, 100, 168, 32, 100, -100, -168, 100, -168, -168, 100, -100, 32, -168, 100, 100, 168, 32, 100, -100, -32, 32, 100],
    [-32, 100, 100, -168, -168, 100, -100, 168, 168, 100, 100, 168, 32, 100, -100, -168, 100, -168, -168, 100, -100, 32, -168, 100, 100, 168, 32, 100, -100, -32, 32, 100],
    [-164, 32, 32, 100, 100, 32, -32, -100, -100, 32, 32, -100, 164, 32, -32, 100, 32, 100, 100, 32, -32, 164, 100, 32, 32, -100, 164, 32, -32, -164, 164, 32],
    [164, -32, -32, -100, -100, -32, 32, 100, 100, -32, -32, 100, -164, -32, 32, -100, -32, -100, -100, -32, 32, -164, -100, -32, -32, 100, -164, -32, 32, 164, -164, -32],
    [32, -100, -100, 168, 168, -100, 100, -168, -168, -100, -100, -168, -32, -100, 100, 168, -100, 168, 168, -100, 100, -32, 168, -100, -100, -168, -32, -100, 100, 32, -32, -100],
    [32, -100, -100, 168, 168, -100, 100, -168, -168, -100, -100, -168, -32, -100, 100, 168, -100, 168, 168, -100, 100, -32, 168, -100, -100, -168, -32, -100, 100, 32, -32, -100],
    [-164, 32, 32, 100, 100, 32, -32, -100, -100, 32, 32, -100, 164, 32, -32, 100, 32, 100, 100, 32, -32, 164, 100, 32, 32, -100, 164, 32, -32, -164, 164, 32],
    [-164, 32, 32, 100, 100, 32, -32, -100, -100, 32, 32, -100, 164, 32, -32, 100, 32, 100, 100, 32, -32, 164, 100, 32, 32, -100, 164, 32, -32, -164, 164, 32],
    [32, -100, -100, 168, 168, -100, 100, -168, -168, -100, -100, -168, -32, -100, 100, 168, -100, 168, 168, -100, 100, -32, 168, -100, -100, -168, -32, -100, 100, 32, -32, -100],
    [-360, 164, 164, 32, 32, 164, -164, -32, -32, 164, 164, -32, 360, 164, -164, 32, 164, 32, 32, 164, -164, 360, 32, 164, 164, -32, 360, 164, -164, -360, 360, 164],
    [-164, 32, 32, 100, 100, 32, -32, -100, -100, 32, 32, -100, 164, 32, -32, 100, 32, 100, 100, 32, -32, 164, 100, 32, 32, -100, 164, 32, -32, -164, 164, 32],
    [164, -32, -32, -100, -100, -32, 32, 100, 100, -32, -32, 100, -164, -32, 32, -100, -32, -100, -100, -32, 32, -164, -100, -32, -32, 100, -164, -32, 32, 164, -164, -32],
    [-32, 100, 100, -168, -168, 100, -100, 168, 168, 100, 100, 168, 32, 100, -100, -168, 100, -168, -168, 100, -100, 32, -168, 100, 100, 168, 32, 100, -100, -32, 32, 100],
    [-164, 32, 32, 100, 100, 32, -32, -100, -100, 32, 32, -100, 164, 32, -32, 100, 32, 100, 100, 32, -32, 164, 100, 32, 32, -100, 164, 32, -32, -164, 164, 32],
    [-32, 100, 100, -168, -168, 100, -100, 168, 168, 100, 100, 168, 32, 100, -100, -168, 100, -168, -168, 100, -100, 32, -168, 100, 100, 168, 32, 100, -100, -32, 32, 100],
    [-32, 100, 100, -168, -168, 100, -100, 168, 168, 100, 100, 168, 32, 100, -100, -168, 100, -168, -168, 100, -100, 32, -168, 100, 100, 168, 32, 100, -100, -32, 32, 100],
    [-164, 32, 32, 100, 100, 32, -32, -100, -100, 32, 32, -100, 164, 32, -32, 100, 32, 100, 100, 32, -32, 164, 100, 32, 32, -100, 164, 32, -32, -164, 164, 32],
    [164, -32, -32, -100, -100, -32, 32, 100, 100, -32, -32, 100, -164, -32, 32, -100, -32, -100, -100, -32, 32, -164, -100, -32, -32, 100, -164, -32, 32, 164, -164, -32],
    [-360, 164, 164, 32, 32, 164, -164, -32, -32, 164, 164, -32, 360, 164, -164, 32, 164, 32, 32, 164, -164, 360, 32, 164, 164, -32, 360, 164, -164, -360, 360, 164],
    [-32, 100, 100, -168, -168, 100, -100, 168, 168, 100, 100, 168, 32, 100, -100, -168, 100, -168, -168, 100, -100, 32, -168, 100, 100, 168, 32, 100, -100, -32, 32, 100],
    [-164, 32, 32, 100, 100, 32, -32, -100, -100, 32, 32, -100, 164, 32, -32, 100, 32, 100, 100, 32, -32, 164, 100, 32, 32, -100, 164, 32, -32, -164, 164, 32],
    [-164, 32, 32, 100, 100, 32, -32, -100, -100, 32, 32, -100, 164, 32, -32, 100, 32, 100, 100, 32, -32, 164, 100, 32, 32, -100, 164, 32, -32, -164, 164, 32],
    [32, -100, -100, 168, 168, -100, 100, -168, -168, -100, -100, -168, -32, -100, 100, 168, -100, 168, 168, -100, 100, -32, 168, -100, -100, -168, -32, -100, 100, 32, -32, -100],
    [-360, 164, 164, 32, 32, 164, -164, -32, -32, 164, 164, -32, 360, 164, -164, 32, 164, 32, 32, 164, -164, 360, 32, 164, 164, -32, 360, 164, -164, -360, 360, 164],
    [-164, 32, 32, 100, 100, 32, -32, -100, -100, 32, 32, -100, 164, 32, -32, 100, 32, 100, 100, 32, -32, 164, 100, 32, 32, -100, 164, 32, -32, -164, 164, 32],
    [164, -32, -32, -100, -100, -32, 32, 100, 100, -32, -32, 100, -164, -32, 32, -100, -32, -100, -100, -32, 32, -164, -100, -32, -32, 100, -164, -32, 32, 164, -164, -32],
    [360, -164, -164, -32, -32, -164, 164, 32, 32, -164, -164, 32, -360, -164, 164, -32, -164, -32, -32, -164, 164, -360, -32, -164, -164, 32, -360, -164, 164, 360, -360, -164],
    [-360, 164, 164, 32, 32, 164, -164, -32, -32, 164, 164, -32, 360, 164, -164, 32, 164, 32, 32, 164, -164, 360, 32, 164, 164, -32, 360, 164, -164, -360, 360, 164],
    [-164, 32, 32, 100, 100, 32, -32, -100, -100, 32, 32, -100, 164, 32, -32, 100, 32, 100, 100, 32, -32, 164, 100, 32, 32, -100, 164, 32, -32, -164, 164, 32]
  ]

/-- Proves `Q0_R = (1/124) • SD_IntL` in ONLY TWO depth-1 integer matrix multiplications via the
exact reduced resolvent `(1 - UD10_R) * R = 1 - P` and `UD10_R * P = P`! -/
private lemma Q0_R_eq_scaled_SD :
    Q0_R = (1 / 124 : ℝ) • (toMat32Z SD_IntL).map (Int.cast : ℤ → ℝ) := by
  set P : Matrix (Fin 32) (Fin 32) ℝ := (1 / 124 : ℝ) • (toMat32Z SD_IntL).map (Int.cast : ℤ → ℝ)
  set R : Matrix (Fin 32) (Fin 32) ℝ := (1 / 124 : ℝ) • (toMat32Z RD_IntL).map (Int.cast : ℤ → ℝ)
  have hUP : UD10_R * P = P := by
    have hDS : toMat32Z D4L * toMat32Z SD_IntL = (4 : ℤ) • toMat32Z SD_IntL :=
      mul_eq_scale_of_check D4L SD_IntL SD_IntL 4 (by decide) (by decide) (by decide +kernel)
    change UD10_R * ((1 / 124 : ℝ) • (toMat32Z SD_IntL).map (Int.cast : ℤ → ℝ)) = P
    rw [UD10_R_eq_quarter_D4, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mapR_mul32, hDS,
        mapR_smul32, smul_smul]
    norm_num; rfl
  have hRes : (1 - UD10_R) * R = 1 - P := by
    have hI4D : toMat32Z I4MinusDL = (4 : ℤ) • (1 : Matrix (Fin 32) (Fin 32) ℤ) - toMat32Z D4L := by
      have hchk : (List.finRange 32).all (fun i => (List.finRange 32).all fun j =>
          (I4MinusDL.getD i.val []).getD j.val 0 ==
          (if i = j then (4 : ℤ) else 0) - (D4L.getD i.val []).getD j.val 0) = true := by decide +kernel
      ext i j
      rw [List.all_eq_true] at hchk
      have h1 := hchk i (List.mem_finRange i)
      rw [List.all_eq_true] at h1
      have h2 := beq_iff_eq.mp (h1 j (List.mem_finRange j))
      simp only [toMat32Z, Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
      rw [h2]; split_ifs <;> ring
    have hRHS : toMat32Z RHSResL = (4 : ℤ) • ((124 : ℤ) • (1 : Matrix (Fin 32) (Fin 32) ℤ) - toMat32Z SD_IntL) := by
      have hchk : (List.finRange 32).all (fun i => (List.finRange 32).all fun j =>
          (RHSResL.getD i.val []).getD j.val 0 ==
          4 * ((if i = j then (124 : ℤ) else 0) - (SD_IntL.getD i.val []).getD j.val 0)) = true := by decide +kernel
      ext i j
      rw [List.all_eq_true] at hchk
      have h1 := hchk i (List.mem_finRange i)
      rw [List.all_eq_true] at h1
      have h2 := beq_iff_eq.mp (h1 j (List.mem_finRange j))
      simp only [toMat32Z, Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
      rw [h2]; split_ifs <;> ring
    have hMul : toMat32Z I4MinusDL * toMat32Z RD_IntL = toMat32Z RHSResL := by
      have hchk : mulList32 I4MinusDL RD_IntL = RHSResL := by decide +kernel
      rw [← toMat32Z_mulList32 I4MinusDL RD_IntL (by decide), hchk]
    have h1mU : (1 : Matrix (Fin 32) (Fin 32) ℝ) - UD10_R =
        (1 / 4 : ℝ) • (toMat32Z I4MinusDL).map (Int.cast : ℤ → ℝ) := by
      rw [hI4D, UD10_R_eq_quarter_D4]
      ext i j
      simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply,
        Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
      split_ifs <;> ring
    change (1 - UD10_R) * ((1 / 124 : ℝ) • (toMat32Z RD_IntL).map (Int.cast : ℤ → ℝ)) =
      1 - (1 / 124 : ℝ) • (toMat32Z SD_IntL).map (Int.cast : ℤ → ℝ)
    rw [h1mU, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mapR_mul32, hMul, hRHS]
    ext i j
    simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply,
      Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
    split_ifs <;> ring
  have hQ0_ann : Q0_R * (1 - UD10_R) = 0 := by
    have hU31 : UD10_R ^ 31 = 1 := UF10_UG10_UD10_halfsteps_exact_orders.2.2.1
    unfold Q0_R
    rw [Matrix.smul_mul]
    have hsum : (∑ m : Fin 31, UD10_R ^ m.val) * (1 - UD10_R) = 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun m => UD10_R ^ m) 31, Finset.sum_mul]
      have hsub : ∀ m : ℕ, UD10_R ^ m * (1 - UD10_R) = UD10_R ^ m - UD10_R ^ (m + 1) := by
        intro m; rw [mul_sub, mul_one, pow_succ]
      simp_rw [hsub]
      rw [Finset.sum_range_sub' (fun m => UD10_R ^ m) 31, pow_zero, hU31, sub_self]
    rw [hsum, smul_zero]
  have hQ0P : Q0_R * P = P := by
    have hpow : ∀ m : ℕ, UD10_R ^ m * P = P := by
      intro m; induction m with
      | zero => simp
      | succ k ih => rw [pow_succ', Matrix.mul_assoc, ih, hUP]
    unfold Q0_R
    rw [Matrix.smul_mul, Finset.sum_mul]
    simp_rw [hpow, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℝ 31 P, smul_smul]
    norm_num
  have h0 : Q0_R - P = 0 := by
    calc Q0_R - P = Q0_R * 1 - Q0_R * P := by rw [mul_one, hQ0P]
      _ = Q0_R * (1 - P) := by rw [mul_sub]
      _ = Q0_R * ((1 - UD10_R) * R) := by rw [hRes]
      _ = (Q0_R * (1 - UD10_R)) * R := by rw [Matrix.mul_assoc]
      _ = 0 * R := by rw [hQ0_ann]
      _ = 0 := Matrix.zero_mul R
  exact sub_eq_zero.mp h0

/-- **Exact rational `Q0` Dirac-slope theorem (`CRY-385`, `run 1577`, Hostile Read U):**
the `k = 0, omega = 0` eigenspace projector `Q0_R = (1/31) * sum_{m=0}^{30} UD10_R^m` satisfies:
* `Q0_R^2 = Q0_R` and `trace(Q0_R) = 2` (exact 2D gapless Dirac subspace);
* `trace(Q0_R * Z32_R * Q0_R) = +2/31`, `trace(Q0_R * PF32_R * Q0_R) = -2/31`,
  `trace(Q0_R * ZP32_R * Q0_R) = +2/31`;
* `trace((Q0_R * P * Q0_R)^2) = 66/961` for all three gradings `P ∈ {Z32_R, PF32_R, ZP32_R}`;
* For any `s ∈ {1, -1}` and any `lam1 lam2 : ℝ` with `lam1 + lam2 = 2*s/31` and
  `lam1^2 + lam2^2 = 66/961`, `{lam1, lam2} = {(s + 4*sqrt(2))/31, (s - 4*sqrt(2))/31}`! -/
theorem UD10_Q0_dirac_slopes_exact :
    Q0_R * Q0_R = Q0_R ∧
    Q0_R.trace = 2 ∧
    (Q0_R * Z32_R * Q0_R).trace = 2 / 31 ∧
    ((Q0_R * Z32_R * Q0_R) ^ 2).trace = 66 / 961 ∧
    (Q0_R * PF32_R * Q0_R).trace = -2 / 31 ∧
    ((Q0_R * PF32_R * Q0_R) ^ 2).trace = 66 / 961 ∧
    (Q0_R * ZP32_R * Q0_R).trace = 2 / 31 ∧
    ((Q0_R * ZP32_R * Q0_R) ^ 2).trace = 66 / 961 ∧
    (∀ (s : ℝ), (s = 1 ∨ s = -1) → ∀ lam1 lam2 : ℝ,
      lam1 + lam2 = 2 * s / 31 → lam1 ^ 2 + lam2 ^ 2 = 66 / 961 →
      (lam1 = (s + 4 * Real.sqrt 2) / 31 ∧ lam2 = (s - 4 * Real.sqrt 2) / 31) ∨
      (lam1 = (s - 4 * Real.sqrt 2) / 31 ∧ lam2 = (s + 4 * Real.sqrt 2) / 31)) := by
  have hSDsh : is32x32 SD_IntL = true := by decide
  have hSDlen : SD_IntL.length = 32 := (is32x32_spec SD_IntL hSDsh).1
  have hSDsq : toMat32Z SD_IntL * toMat32Z SD_IntL = (124 : ℤ) • toMat32Z SD_IntL :=
    mul_eq_scale_of_check SD_IntL SD_IntL SD_IntL 124 hSDsh hSDsh (by decide +kernel)
  have hSDtr : (toMat32Z SD_IntL).trace = 248 := by
    rw [trace_toMat32Z_eq_foldl]; decide
  have hfastPair : ∀ (d : Fin 32 → ℤ) (P : Matrix (Fin 32) (Fin 32) ℤ) (BL : List (List ℤ)) (t1 : ℤ),
      (∀ i j, P i j = if i = j then d j else 0) →
      is32x32 BL = true →
      mulList32 (mulRightDiagL SD_IntL d) SD_IntL = BL →
      traceList32 BL = t1 →
      traceSqList32 BL = 16237056 →
      (toMat32Z SD_IntL * P * toMat32Z SD_IntL).trace = t1 ∧
      ((toMat32Z SD_IntL * P * toMat32Z SD_IntL) ^ 2).trace = 16237056 := by
    intro d P BL t1 hP hBLsh hBLeq ht1 ht2
    have hsh1 : is32x32 (mulRightDiagL SD_IntL d) = true := by
      unfold is32x32
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
      refine ⟨by simp [mulRightDiagL, hSDlen], fun r hr => ?_⟩
      simp only [mulRightDiagL, List.mem_map] at hr
      rcases hr with ⟨_, _, rfl⟩; simp
    have hB : toMat32Z SD_IntL * P * toMat32Z SD_IntL = toMat32Z BL := by
      rw [← mulRightDiag_len SD_IntL hSDlen d P hP, ← toMat32Z_mulList32 _ SD_IntL hsh1, hBLeq]
    constructor
    · rw [hB, trace_toMat32Z_eq_foldl]; exact ht1
    · rw [hB, trace_sq_toMat32Z_eq_fast BL hBLsh]; exact ht2
  have hZ := hfastPair (fun j => if j.val % 2 = 0 then 1 else -1) Z32 BZ_L 992
    (fun i j => by unfold Z32; simp only [Matrix.of_apply]; split_ifs <;> simp_all)
    (by decide) (by decide +kernel) (by decide) (by decide +kernel)
  have hP := hfastPair (fun j => if j.val < 16 then 1 else -1) PF32 BP_L (-992)
    (fun i j => by unfold PF32; simp only [Matrix.of_apply]; split_ifs <;> simp_all)
    (by decide) (by decide +kernel) (by decide) (by decide +kernel)
  have hZP := hfastPair (fun j => if (j.val % 2 = 0) ↔ (j.val < 16) then 1 else -1) ZP32 BZP_L 992
    (fun i j => by unfold ZP32; simp only [Matrix.of_apply]; split_ifs <;> simp_all)
    (by decide) (by decide +kernel) (by decide) (by decide +kernel)
  have htr_map : ∀ A : Matrix (Fin 32) (Fin 32) ℤ, (A.map (Int.cast : ℤ → ℝ)).trace = (A.trace : ℝ) := by
    intro A; simp [Matrix.trace, Matrix.diag]
  have hQsq : Q0_R * Q0_R = Q0_R := by
    rw [Q0_R_eq_scaled_SD, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mapR_mul32, hSDsq,
        mapR_smul32, smul_smul]
    norm_num
  have hQtr : Q0_R.trace = 2 := by
    rw [Q0_R_eq_scaled_SD, Matrix.trace_smul, htr_map, hSDtr]; norm_num
  have hpair : ∀ (P : Matrix (Fin 32) (Fin 32) ℤ) (t1 : ℤ),
      (toMat32Z SD_IntL * P * toMat32Z SD_IntL).trace = t1 →
      ((toMat32Z SD_IntL * P * toMat32Z SD_IntL) ^ 2).trace = 16237056 →
      (Q0_R * P.map (Int.cast : ℤ → ℝ) * Q0_R).trace = (t1 : ℝ) / 15376 ∧
      ((Q0_R * P.map (Int.cast : ℤ → ℝ) * Q0_R) ^ 2).trace = 66 / 961 := by
    intro P t1 ht1 ht2
    set B := toMat32Z SD_IntL * P * toMat32Z SD_IntL
    have hB : Q0_R * P.map (Int.cast : ℤ → ℝ) * Q0_R =
        (1 / 15376 : ℝ) • B.map (Int.cast : ℤ → ℝ) := by
      rw [Q0_R_eq_scaled_SD, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
          mapR_mul32, mapR_mul32]
      norm_num; rfl
    constructor
    · rw [hB, Matrix.trace_smul, htr_map, ht1]; ring
    · rw [hB, pow_two, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mapR_mul32,
          show B * B = B ^ 2 from (pow_two B).symm, Matrix.trace_smul, htr_map, ht2]
      norm_num
  have rZ := hpair Z32 992 hZ.1 hZ.2
  have rP := hpair PF32 (-992) hP.1 hP.2
  have rZP := hpair ZP32 992 hZP.1 hZP.2
  refine ⟨hQsq, hQtr, ?_, rZ.2, ?_, rP.2, ?_, rZP.2, ?_⟩
  · change (Q0_R * Z32.map (Int.cast : ℤ → ℝ) * Q0_R).trace = 2 / 31; rw [rZ.1]; norm_num
  · change (Q0_R * PF32.map (Int.cast : ℤ → ℝ) * Q0_R).trace = -2 / 31; rw [rP.1]; norm_num
  · change (Q0_R * ZP32.map (Int.cast : ℤ → ℝ) * Q0_R).trace = 2 / 31; rw [rZP.1]; norm_num
  · intro s hs lam1 lam2 hsum hsq
    have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hdiff2 : (lam1 - lam2) ^ 2 = (8 * Real.sqrt 2 / 31) ^ 2 := by
      have h1 : (lam1 - lam2) ^ 2 = 2 * (lam1 ^ 2 + lam2 ^ 2) - (lam1 + lam2) ^ 2 := by ring
      rw [h1, hsum, hsq]
      rcases hs with rfl | rfl
      · calc 2 * (66 / 961 : ℝ) - (2 * 1 / 31) ^ 2 = 64 * 2 / 961 := by norm_num
          _ = 64 * (Real.sqrt 2) ^ 2 / 961 := by rw [hsq2]
          _ = (8 * Real.sqrt 2 / 31) ^ 2 := by ring
      · calc 2 * (66 / 961 : ℝ) - (2 * (-1) / 31) ^ 2 = 64 * 2 / 961 := by norm_num
          _ = 64 * (Real.sqrt 2) ^ 2 / 961 := by rw [hsq2]
          _ = (8 * Real.sqrt 2 / 31) ^ 2 := by ring
    have hdiff : lam1 - lam2 = 8 * Real.sqrt 2 / 31 ∨ lam1 - lam2 = -(8 * Real.sqrt 2 / 31) :=
      sq_eq_sq_iff_eq_or_eq_neg.mp hdiff2
    rcases hdiff with hd | hd
    · left; constructor <;> linarith
    · right; constructor <;> linarith

/-- Complex Bloch matrix `U5c(pi/4)` at `k = pi/4` for the product grading `ZP32`. -/
noncomputable def U5c_pi4 : Matrix (Fin 32) (Fin 32) ℂ :=
  ((UD10_R).map Complex.ofReal) *
    Matrix.diagonal fun a : Fin 32 =>
      ((1 / Real.sqrt 2 : ℝ) : ℂ) * (1 + (if (a.val % 2 = 0) ↔ (a.val < 16) then (1 : ℂ) else -1) * Complex.I)

/-- Depth-1 exact Gaussian-integer certificate chain `A_k = 8 * U5c_pi4^(2k)` (`k = 1, 2, 3, 4, 6`). -/
private def A1_reL : List (List ℤ) := [
    [1, -1, -1, -1, -1, -1, 1, -1, 1, -1, 1, 1, -1, -1, -1, 1, 1, -1, -1, -1, 1, 1, -1, 1, -1, 1, -1, -1, -1, -1, -1, 1],
    [-1, 1, 1, 1, -1, -1, 1, -1, 1, -1, 1, 1, 1, 1, 1, -1, 1, -1, -1, -1, -1, -1, 1, -1, 1, -1, 1, 1, -1, -1, -1, 1],
    [1, -1, 1, 1, -1, -1, -1, 1, -1, 1, 1, 1, 1, 1, -1, 1, -1, 1, -1, -1, -1, -1, -1, 1, -1, 1, 1, 1, -1, -1, 1, -1],
    [-1, 1, -1, -1, -1, -1, -1, 1, -1, 1, 1, 1, -1, -1, 1, -1, -1, 1, -1, -1, 1, 1, 1, -1, 1, -1, -1, -1, -1, -1, 1, -1],
    [-1, -1, -1, 1, -1, 1, -1, -1, -1, -1, 1, -1, -1, 1, 1, 1, 1, 1, 1, -1, -1, 1, -1, -1, -1, -1, 1, -1, 1, -1, -1, -1],
    [-1, -1, -1, 1, 1, -1, 1, 1, 1, 1, -1, 1, -1, 1, 1, 1, -1, -1, -1, 1, -1, 1, -1, -1, -1, -1, 1, -1, -1, 1, 1, 1],
    [1, 1, -1, 1, 1, -1, -1, -1, -1, -1, -1, 1, -1, 1, -1, -1, 1, 1, -1, 1, -1, 1, 1, 1, 1, 1, 1, -1, -1, 1, -1, -1],
    [1, 1, -1, 1, -1, 1, 1, 1, 1, 1, 1, -1, -1, 1, -1, -1, -1, -1, 1, -1, -1, 1, 1, 1, 1, 1, 1, -1, 1, -1, 1, 1],
    [-1, -1, 1, -1, -1, 1, 1, 1, -1, -1, -1, 1, -1, 1, -1, -1, -1, -1, 1, -1, 1, -1, -1, -1, 1, 1, 1, -1, -1, 1, -1, -1],
    [-1, -1, 1, -1, 1, -1, -1, -1, 1, 1, 1, -1, -1, 1, -1, -1, 1, 1, -1, 1, 1, -1, -1, -1, 1, 1, 1, -1, 1, -1, 1, 1],
    [-1, -1, -1, 1, -1, 1, -1, -1, 1, 1, -1, 1, 1, -1, -1, -1, 1, 1, 1, -1, -1, 1, -1, -1, 1, 1, -1, 1, -1, 1, 1, 1],
    [-1, -1, -1, 1, 1, -1, 1, 1, -1, -1, 1, -1, 1, -1, -1, -1, -1, -1, -1, 1, -1, 1, -1, -1, 1, 1, -1, 1, 1, -1, -1, -1],
    [-1, 1, -1, -1, 1, 1, 1, -1, -1, 1, 1, 1, 1, 1, -1, 1, 1, -1, 1, 1, 1, 1, 1, -1, -1, 1, 1, 1, -1, -1, 1, -1],
    [1, -1, 1, 1, 1, 1, 1, -1, -1, 1, 1, 1, -1, -1, 1, -1, 1, -1, 1, 1, -1, -1, -1, 1, 1, -1, -1, -1, -1, -1, 1, -1],
    [1, -1, -1, -1, -1, -1, 1, -1, -1, 1, -1, -1, 1, 1, 1, -1, 1, -1, -1, -1, 1, 1, -1, 1, 1, -1, 1, 1, 1, 1, 1, -1],
    [-1, 1, 1, 1, -1, -1, 1, -1, -1, 1, -1, -1, -1, -1, -1, 1, 1, -1, -1, -1, -1, -1, 1, -1, -1, 1, -1, -1, 1, 1, 1, -1],
    [1, -1, 1, 1, -1, -1, -1, 1, -1, 1, 1, 1, 1, 1, -1, 1, -1, 1, -1, -1, -1, -1, -1, 1, -1, 1, 1, 1, -1, -1, 1, -1],
    [1, -1, 1, 1, 1, 1, 1, -1, 1, -1, -1, -1, 1, 1, -1, 1, 1, -1, 1, 1, -1, -1, -1, 1, -1, 1, 1, 1, 1, 1, -1, 1],
    [-1, 1, 1, 1, 1, 1, -1, 1, -1, 1, -1, -1, 1, 1, 1, -1, -1, 1, 1, 1, -1, -1, 1, -1, 1, -1, 1, 1, 1, 1, 1, -1],
    [-1, 1, 1, 1, -1, -1, 1, -1, 1, -1, 1, 1, 1, 1, 1, -1, 1, -1, -1, -1, -1, -1, 1, -1, 1, -1, 1, 1, -1, -1, -1, 1],
    [-1, -1, 1, -1, -1, 1, 1, 1, 1, 1, 1, -1, 1, -1, 1, 1, -1, -1, 1, -1, 1, -1, -1, -1, -1, -1, -1, 1, 1, -1, 1, 1],
    [1, 1, -1, 1, -1, 1, 1, 1, 1, 1, 1, -1, -1, 1, -1, -1, -1, -1, 1, -1, -1, 1, 1, 1, 1, 1, 1, -1, 1, -1, 1, 1],
    [-1, -1, -1, 1, -1, 1, -1, -1, -1, -1, 1, -1, -1, 1, 1, 1, 1, 1, 1, -1, -1, 1, -1, -1, -1, -1, 1, -1, 1, -1, -1, -1],
    [1, 1, 1, -1, -1, 1, -1, -1, -1, -1, 1, -1, 1, -1, -1, -1, 1, 1, 1, -1, 1, -1, 1, 1, 1, 1, -1, 1, 1, -1, -1, -1],
    [-1, -1, -1, 1, -1, 1, -1, -1, 1, 1, -1, 1, 1, -1, -1, -1, 1, 1, 1, -1, -1, 1, -1, -1, 1, 1, -1, 1, -1, 1, 1, 1],
    [1, 1, 1, -1, -1, 1, -1, -1, 1, 1, -1, 1, -1, 1, 1, 1, 1, 1, 1, -1, 1, -1, 1, 1, -1, -1, 1, -1, -1, 1, 1, 1],
    [1, 1, -1, 1, 1, -1, -1, -1, 1, 1, 1, -1, 1, -1, 1, 1, 1, 1, -1, 1, -1, 1, 1, 1, -1, -1, -1, 1, 1, -1, 1, 1],
    [-1, -1, 1, -1, 1, -1, -1, -1, 1, 1, 1, -1, -1, 1, -1, -1, 1, 1, -1, 1, 1, -1, -1, -1, 1, 1, 1, -1, 1, -1, 1, 1],
    [-1, 1, 1, 1, 1, 1, -1, 1, 1, -1, 1, 1, -1, -1, -1, 1, -1, 1, 1, 1, -1, -1, 1, -1, -1, 1, -1, -1, -1, -1, -1, 1],
    [-1, 1, 1, 1, -1, -1, 1, -1, -1, 1, -1, -1, -1, -1, -1, 1, 1, -1, -1, -1, -1, -1, 1, -1, -1, 1, -1, -1, 1, 1, 1, -1],
    [-1, 1, -1, -1, 1, 1, 1, -1, -1, 1, 1, 1, 1, 1, -1, 1, 1, -1, 1, 1, 1, 1, 1, -1, -1, 1, 1, 1, -1, -1, 1, -1],
    [-1, 1, -1, -1, -1, -1, -1, 1, 1, -1, -1, -1, 1, 1, -1, 1, -1, 1, -1, -1, 1, 1, 1, -1, -1, 1, 1, 1, 1, 1, -1, 1]
  ]
private def A1_imL : List (List ℤ) := [
    [1, 1, -1, 1, -1, 1, 1, 1, 1, 1, 1, -1, -1, 1, -1, -1, 1, 1, -1, 1, 1, -1, -1, -1, -1, -1, -1, 1, -1, 1, -1, -1],
    [-1, -1, 1, -1, -1, 1, 1, 1, 1, 1, 1, -1, 1, -1, 1, 1, 1, 1, -1, 1, -1, 1, 1, 1, 1, 1, 1, -1, -1, 1, -1, -1],
    [-1, -1, -1, 1, 1, -1, 1, 1, 1, 1, -1, 1, -1, 1, 1, 1, 1, 1, 1, -1, 1, -1, 1, 1, 1, 1, -1, 1, 1, -1, -1, -1],
    [1, 1, 1, -1, 1, -1, 1, 1, 1, 1, -1, 1, 1, -1, -1, -1, 1, 1, 1, -1, -1, 1, -1, -1, -1, -1, 1, -1, 1, -1, -1, -1],
    [1, -1, 1, 1, 1, 1, 1, -1, 1, -1, -1, -1, 1, 1, -1, 1, -1, 1, -1, -1, 1, 1, 1, -1, 1, -1, -1, -1, -1, -1, 1, -1],
    [1, -1, 1, 1, -1, -1, -1, 1, -1, 1, 1, 1, 1, 1, -1, 1, 1, -1, 1, 1, 1, 1, 1, -1, 1, -1, -1, -1, 1, 1, -1, 1],
    [1, -1, -1, -1, 1, 1, -1, 1, -1, 1, -1, -1, -1, -1, -1, 1, 1, -1, -1, -1, -1, -1, 1, -1, 1, -1, 1, 1, -1, -1, -1, 1],
    [1, -1, -1, -1, -1, -1, 1, -1, 1, -1, 1, 1, -1, -1, -1, 1, -1, 1, 1, 1, -1, -1, 1, -1, 1, -1, 1, 1, 1, 1, 1, -1],
    [-1, 1, 1, 1, -1, -1, 1, -1, -1, 1, -1, -1, -1, -1, -1, 1, -1, 1, 1, 1, 1, 1, -1, 1, 1, -1, 1, 1, -1, -1, -1, 1],
    [-1, 1, 1, 1, 1, 1, -1, 1, 1, -1, 1, 1, -1, -1, -1, 1, 1, -1, -1, -1, 1, 1, -1, 1, 1, -1, 1, 1, 1, 1, 1, -1],
    [1, -1, 1, 1, 1, 1, 1, -1, -1, 1, 1, 1, -1, -1, 1, -1, -1, 1, -1, -1, 1, 1, 1, -1, -1, 1, 1, 1, 1, 1, -1, 1],
    [1, -1, 1, 1, -1, -1, -1, 1, 1, -1, -1, -1, -1, -1, 1, -1, 1, -1, 1, 1, 1, 1, 1, -1, -1, 1, 1, 1, -1, -1, 1, -1],
    [1, 1, 1, -1, -1, 1, -1, -1, 1, 1, -1, 1, -1, 1, 1, 1, -1, -1, -1, 1, -1, 1, -1, -1, 1, 1, -1, 1, 1, -1, -1, -1],
    [-1, -1, -1, 1, -1, 1, -1, -1, 1, 1, -1, 1, 1, -1, -1, -1, -1, -1, -1, 1, 1, -1, 1, 1, -1, -1, 1, -1, 1, -1, -1, -1],
    [1, 1, -1, 1, -1, 1, 1, 1, -1, -1, -1, 1, 1, -1, 1, 1, 1, 1, -1, 1, 1, -1, -1, -1, 1, 1, 1, -1, 1, -1, 1, 1],
    [-1, -1, 1, -1, -1, 1, 1, 1, -1, -1, -1, 1, -1, 1, -1, -1, 1, 1, -1, 1, -1, 1, 1, 1, -1, -1, -1, 1, 1, -1, 1, 1],
    [1, 1, 1, -1, -1, 1, -1, -1, -1, -1, 1, -1, 1, -1, -1, -1, -1, -1, -1, 1, -1, 1, -1, -1, -1, -1, 1, -1, -1, 1, 1, 1],
    [1, 1, 1, -1, 1, -1, 1, 1, 1, 1, -1, 1, 1, -1, -1, -1, 1, 1, 1, -1, -1, 1, -1, -1, -1, -1, 1, -1, 1, -1, -1, -1],
    [1, 1, -1, 1, -1, 1, 1, 1, 1, 1, 1, -1, -1, 1, -1, -1, 1, 1, -1, 1, 1, -1, -1, -1, -1, -1, -1, 1, -1, 1, -1, -1],
    [1, 1, -1, 1, 1, -1, -1, -1, -1, -1, -1, 1, -1, 1, -1, -1, -1, -1, 1, -1, 1, -1, -1, -1, -1, -1, -1, 1, 1, -1, 1, 1],
    [1, -1, -1, -1, 1, 1, -1, 1, -1, 1, -1, -1, -1, -1, -1, 1, 1, -1, -1, -1, -1, -1, 1, -1, 1, -1, 1, 1, -1, -1, -1, 1],
    [-1, 1, 1, 1, 1, 1, -1, 1, -1, 1, -1, -1, 1, 1, 1, -1, 1, -1, -1, -1, 1, 1, -1, 1, -1, 1, -1, -1, -1, -1, -1, 1],
    [-1, 1, -1, -1, -1, -1, -1, 1, -1, 1, 1, 1, -1, -1, 1, -1, 1, -1, 1, 1, -1, -1, -1, 1, -1, 1, 1, 1, 1, 1, -1, 1],
    [1, -1, 1, 1, -1, -1, -1, 1, -1, 1, 1, 1, 1, 1, -1, 1, 1, -1, 1, 1, 1, 1, 1, -1, 1, -1, -1, -1, 1, 1, -1, 1],
    [-1, 1, -1, -1, -1, -1, -1, 1, 1, -1, -1, -1, 1, 1, -1, 1, 1, -1, 1, 1, -1, -1, -1, 1, 1, -1, -1, -1, -1, -1, 1, -1],
    [1, -1, 1, 1, -1, -1, -1, 1, 1, -1, -1, -1, -1, -1, 1, -1, 1, -1, 1, 1, 1, 1, 1, -1, -1, 1, 1, 1, -1, -1, 1, -1],
    [-1, 1, 1, 1, -1, -1, 1, -1, -1, 1, -1, -1, -1, -1, -1, 1, -1, 1, 1, 1, 1, 1, -1, 1, 1, -1, 1, 1, -1, -1, -1, 1],
    [1, -1, -1, -1, -1, -1, 1, -1, -1, 1, -1, -1, 1, 1, 1, -1, -1, 1, 1, 1, -1, -1, 1, -1, -1, 1, -1, -1, -1, -1, -1, 1],
    [1, 1, -1, 1, -1, 1, 1, 1, -1, -1, -1, 1, 1, -1, 1, 1, 1, 1, -1, 1, 1, -1, -1, -1, 1, 1, 1, -1, 1, -1, 1, 1],
    [1, 1, -1, 1, 1, -1, -1, -1, 1, 1, 1, -1, 1, -1, 1, 1, -1, -1, 1, -1, 1, -1, -1, -1, 1, 1, 1, -1, -1, 1, -1, -1],
    [-1, -1, -1, 1, 1, -1, 1, 1, -1, -1, 1, -1, 1, -1, -1, -1, 1, 1, 1, -1, 1, -1, 1, 1, -1, -1, 1, -1, -1, 1, 1, 1],
    [-1, -1, -1, 1, -1, 1, -1, -1, 1, 1, -1, 1, 1, -1, -1, -1, -1, -1, -1, 1, 1, -1, 1, 1, -1, -1, 1, -1, 1, -1, -1, -1]
  ]
private def A2_reL : List (List ℤ) := [
    [0, 0, 0, 0, -2, 0, 0, 2, 0, -2, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 2, 0, 2, -2, 0, 0, 0, 0, 0],
    [0, -2, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, -2, 0, 2, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, -2],
    [0, 0, 0, 0, 2, 0, 0, -2, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 2, 0, 2, -2, 0, 0, 0, 0, 0],
    [0, -2, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, -2, 0, -2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 2],
    [2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 2, 0, -2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0],
    [0, 0, 0, 0, 0, -2, 2, 0, -2, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 2, 0, 0, -2, 0, 0, 0, 0],
    [2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 2, 0, 2, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, -2, 0],
    [0, 0, 0, 0, 0, 2, -2, 0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 2, 0, 0, -2, 0, 0, 0, 0],
    [2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 2, 0, -2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0],
    [0, 0, 0, 0, 0, 2, -2, 0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, -2, 0, -2, 0, 0, 2, 0, 0, 0, 0],
    [-2, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -2, 0, -2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0],
    [0, 0, 0, 0, 0, 2, -2, 0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 2, 0, 0, -2, 0, 0, 0, 0],
    [0, 0, 0, 0, 2, 0, 0, -2, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, -2, 0, -2, 2, 0, 0, 0, 0, 0],
    [0, -2, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, -2, 0, 2, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, -2],
    [0, 0, 0, 0, 2, 0, 0, -2, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 2, 0, 2, -2, 0, 0, 0, 0, 0],
    [0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 2, 0, 2, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, -2],
    [2, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, -2, 0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 2, 0],
    [0, 0, 0, 0, 0, -2, -2, 0, -2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 2, 0, -2, 0, 0, -2, 0, 0, 0, 0],
    [-2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 2, 0],
    [0, 0, 0, 0, 0, -2, -2, 0, -2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -2, 0, 2, 0, 0, 2, 0, 0, 0, 0],
    [0, 0, 0, 0, 2, 0, 0, 2, 0, 2, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, -2, 0, 2, 2, 0, 0, 0, 0, 0],
    [0, 2, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, -2, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 2],
    [0, 0, 0, 0, 2, 0, 0, 2, 0, 2, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 2, 0, -2, -2, 0, 0, 0, 0, 0],
    [0, -2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 2, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 2],
    [0, 0, 0, 0, 2, 0, 0, 2, 0, 2, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, -2, 0, 2, 2, 0, 0, 0, 0, 0],
    [0, -2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 2, 0, -2, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, -2],
    [0, 0, 0, 0, -2, 0, 0, -2, 0, -2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, -2, 0, 2, 2, 0, 0, 0, 0, 0],
    [0, -2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 2, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 2],
    [-2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, -2, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -2, 0],
    [0, 0, 0, 0, 0, -2, -2, 0, -2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 2, 0, -2, 0, 0, -2, 0, 0, 0, 0],
    [-2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 2, 0],
    [0, 0, 0, 0, 0, 2, 2, 0, 2, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 2, 0, -2, 0, 0, -2, 0, 0, 0, 0]
  ]
private def A2_imL : List (List ℤ) := [
    [0, -2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, -2, 0, -2, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 2],
    [0, 0, 0, 0, -2, 0, 0, -2, 0, 2, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 2, 0, 2, 2, 0, 0, 0, 0, 0],
    [0, -2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, -2, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, -2],
    [0, 0, 0, 0, 2, 0, 0, 2, 0, -2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 2, 0, 2, 2, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 2, 2, 0, -2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -2, 0, -2, 0, 0, -2, 0, 0, 0, 0],
    [-2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, -2, 0, -2, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 2, 0],
    [0, 0, 0, 0, 0, -2, -2, 0, 2, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -2, 0, -2, 0, 0, -2, 0, 0, 0, 0],
    [-2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, -2, 0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -2, 0],
    [0, 0, 0, 0, 0, -2, -2, 0, 2, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 2, 0, 2, 0, 0, 2, 0, 0, 0, 0],
    [-2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, -2, 0, -2, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 2, 0],
    [0, 0, 0, 0, 0, -2, -2, 0, 2, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -2, 0, -2, 0, 0, -2, 0, 0, 0, 0],
    [2, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, -2, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 2, 0],
    [0, -2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, -2, 0, -2, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 2],
    [0, 0, 0, 0, 2, 0, 0, 2, 0, -2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, -2, 0, -2, -2, 0, 0, 0, 0, 0],
    [0, 2, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 2, 0, -2, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 2],
    [0, 0, 0, 0, 2, 0, 0, 2, 0, -2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 2, 0, 2, 2, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, -2, 2, 0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, -2, 0, 0, 2, 0, 0, 0, 0],
    [2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -2, 0, -2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, -2, 0],
    [0, 0, 0, 0, 0, -2, 2, 0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, -2, 0, 2, 0, 0, -2, 0, 0, 0, 0],
    [-2, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 2, 0, -2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, -2, 0],
    [0, -2, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 2, 0, 2, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 2],
    [0, 0, 0, 0, -2, 0, 0, 2, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 2, 0, -2, 2, 0, 0, 0, 0, 0],
    [0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, -2, 0, 2, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 2],
    [0, 0, 0, 0, -2, 0, 0, 2, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, -2, 0, 2, -2, 0, 0, 0, 0, 0],
    [0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, -2, 0, -2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, -2],
    [0, 0, 0, 0, -2, 0, 0, 2, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 2, 0, -2, 2, 0, 0, 0, 0, 0],
    [0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, -2, 0, 2, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 2],
    [0, 0, 0, 0, 2, 0, 0, -2, 0, -2, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 2, 0, -2, 2, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, -2, 2, 0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, -2, 0, 0, 2, 0, 0, 0, 0],
    [-2, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 2, 0, 2, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0],
    [0, 0, 0, 0, 0, 2, -2, 0, -2, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, -2, 0, 0, 2, 0, 0, 0, 0],
    [-2, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 2, 0, -2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, -2, 0]
  ]
private def A3_reL : List (List ℤ) := [
    [2, 2, 2, -2, -2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [2, -2, -2, -2, 2, 2, 2, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [-2, -2, 2, -2, -2, 2, -2, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [-2, 2, -2, -2, 2, 2, -2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [-2, 2, -2, -2, -2, -2, 2, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [2, 2, -2, 2, -2, 2, -2, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [2, -2, -2, -2, -2, -2, -2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [-2, -2, -2, 2, -2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -2, -2, -2, 2, 2, 2, -2, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, -2, -2, 2, 2, -2, -2, -2, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -2, 2, 2, -2, -2, 2, -2, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, -2, 2, -2, -2, 2, -2, -2, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, -2, 2, -2, 2, -2, -2, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -2, 2, 2, 2, 2, -2, 2, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, -2, 2, -2, -2, -2, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -2, -2, -2, -2, -2, -2, 2, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 2, -2, 2, 2, 2, 2, -2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, -2, -2, 2, -2, 2, -2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, -2, 2, 2, 2, 2, 2, 2, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, -2, 2, -2, -2, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, -2, -2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 2, -2, -2, -2, 2, 2, 2, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, -2, -2, 2, -2, -2, 2, -2, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, -2, 2, -2, -2, 2, 2, -2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, -2, 2, -2, 2, -2, 2, 2],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 2, -2, -2, -2, -2, 2, -2],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, -2, -2, 2, -2, 2, 2, 2],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 2, 2, 2, 2, 2, 2, -2],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -2, -2, -2, 2, 2, 2, -2],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, -2, -2, 2, 2, -2, -2, -2],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -2, 2, 2, -2, -2, 2, -2],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, -2, 2, -2, -2, 2, -2, -2]
  ]
private def A3_imL : List (List ℤ) := [
    [2, -2, -2, -2, -2, -2, -2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [2, 2, 2, -2, 2, -2, -2, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [2, -2, 2, 2, 2, 2, -2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [2, 2, -2, 2, -2, 2, -2, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [2, 2, -2, 2, 2, -2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [-2, 2, -2, -2, 2, 2, -2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [2, 2, 2, -2, -2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [-2, 2, 2, 2, -2, -2, -2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, -2, 2, -2, -2, -2, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 2, 2, 2, 2, 2, 2, -2, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, -2, 2, -2, 2, -2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -2, 2, 2, 2, 2, -2, 2, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 2, -2, -2, 2, 2, -2, 2, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, -2, 2, -2, -2, 2, -2, -2, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -2, -2, -2, 2, 2, 2, -2, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, -2, -2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, -2, -2, 2, -2, -2, 2, -2, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 2, -2, 2, 2, -2, -2, 2, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, -2, -2, -2, 2, 2, -2, -2, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 2, -2, -2, -2, 2, 2, 2, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 2, -2, -2, -2, -2, -2, -2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, -2, 2, -2, -2, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 2, -2, 2, 2, 2, 2, -2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 2, 2, -2, 2, -2, 2, -2, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -2, 2, 2, -2, -2, 2, -2],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, -2, 2, 2, -2, 2, 2],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 2, 2, 2, -2, -2, -2, 2],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, -2, -2, 2, 2, -2, -2, -2],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, -2, 2, -2, -2, -2],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 2, 2, 2, 2, 2, 2, -2],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, -2, 2, -2, 2, -2, 2, 2],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -2, 2, 2, 2, 2, -2, 2]
  ]
private def A4_reL : List (List ℤ) := [
    [1, -1, 1, 1, 1, -1, 1, 1, 1, 1, -1, 1, 1, 1, -1, 1, 1, -1, -1, -1, -1, 1, 1, 1, 1, 1, 1, -1, -1, -1, -1, 1],
    [1, -1, -1, -1, 1, -1, -1, -1, -1, -1, -1, 1, -1, -1, -1, 1, 1, -1, 1, 1, -1, 1, -1, -1, -1, -1, 1, -1, 1, 1, -1, 1],
    [-1, -1, 1, -1, 1, 1, -1, 1, -1, 1, -1, -1, 1, -1, 1, 1, -1, -1, -1, 1, -1, -1, -1, 1, -1, 1, 1, 1, -1, 1, 1, 1],
    [-1, -1, -1, 1, 1, 1, 1, -1, 1, -1, -1, -1, -1, 1, 1, 1, -1, -1, 1, -1, -1, -1, 1, -1, 1, -1, 1, 1, 1, -1, 1, 1],
    [-1, 1, 1, 1, 1, -1, -1, -1, -1, -1, -1, 1, 1, 1, 1, -1, 1, -1, 1, 1, 1, -1, 1, 1, 1, 1, -1, 1, 1, 1, -1, 1],
    [-1, 1, -1, -1, 1, -1, 1, 1, 1, 1, -1, 1, -1, -1, 1, -1, 1, -1, -1, -1, 1, -1, -1, -1, -1, -1, -1, 1, -1, -1, -1, 1],
    [1, 1, 1, -1, 1, 1, 1, -1, 1, -1, -1, -1, 1, -1, -1, -1, -1, -1, 1, -1, 1, 1, -1, 1, -1, 1, -1, -1, 1, -1, 1, 1],
    [1, 1, -1, 1, 1, 1, -1, 1, -1, 1, -1, -1, -1, 1, -1, -1, -1, -1, -1, 1, 1, 1, 1, -1, 1, -1, -1, -1, -1, 1, 1, 1],
    [-1, -1, -1, 1, -1, -1, -1, 1, -1, 1, 1, 1, -1, 1, 1, 1, -1, -1, 1, -1, 1, 1, -1, 1, -1, 1, -1, -1, 1, -1, 1, 1],
    [-1, -1, 1, -1, -1, -1, 1, -1, 1, -1, 1, 1, 1, -1, 1, 1, -1, -1, -1, 1, 1, 1, 1, -1, 1, -1, -1, -1, -1, 1, 1, 1],
    [-1, 1, 1, 1, 1, -1, -1, -1, -1, -1, -1, 1, 1, 1, 1, -1, -1, 1, -1, -1, -1, 1, -1, -1, -1, -1, 1, -1, -1, -1, 1, -1],
    [-1, 1, -1, -1, 1, -1, 1, 1, 1, 1, -1, 1, -1, -1, 1, -1, -1, 1, 1, 1, -1, 1, 1, 1, 1, 1, 1, -1, 1, 1, 1, -1],
    [1, 1, -1, 1, -1, -1, 1, -1, 1, -1, 1, 1, -1, 1, -1, -1, -1, -1, -1, 1, -1, -1, -1, 1, -1, 1, 1, 1, -1, 1, 1, 1],
    [1, 1, 1, -1, -1, -1, -1, 1, -1, 1, 1, 1, 1, -1, -1, -1, -1, -1, 1, -1, -1, -1, 1, -1, 1, -1, 1, 1, 1, -1, 1, 1],
    [1, -1, 1, 1, 1, -1, 1, 1, 1, 1, -1, 1, 1, 1, -1, 1, -1, 1, 1, 1, 1, -1, -1, -1, -1, -1, -1, 1, 1, 1, 1, -1],
    [1, -1, -1, -1, 1, -1, -1, -1, -1, -1, -1, 1, -1, -1, -1, 1, -1, 1, -1, -1, 1, -1, 1, 1, 1, 1, -1, 1, -1, -1, 1, -1],
    [-1, 1, 1, 1, -1, 1, 1, 1, -1, -1, -1, 1, -1, -1, -1, 1, 1, -1, 1, 1, -1, 1, -1, -1, 1, 1, -1, 1, -1, -1, 1, -1],
    [-1, 1, -1, -1, -1, 1, -1, -1, 1, 1, -1, 1, 1, 1, -1, 1, 1, -1, -1, -1, -1, 1, 1, 1, -1, -1, -1, 1, 1, 1, 1, -1],
    [-1, -1, -1, 1, 1, 1, 1, -1, -1, 1, 1, 1, 1, -1, -1, -1, 1, 1, -1, 1, 1, 1, -1, 1, 1, -1, 1, 1, 1, -1, 1, 1],
    [-1, -1, 1, -1, 1, 1, -1, 1, 1, -1, 1, 1, -1, 1, -1, -1, 1, 1, 1, -1, 1, 1, 1, -1, -1, 1, 1, 1, -1, 1, 1, 1],
    [1, -1, 1, 1, -1, 1, -1, -1, 1, 1, -1, 1, -1, -1, 1, -1, 1, -1, -1, -1, 1, -1, -1, -1, 1, 1, 1, -1, 1, 1, 1, -1],
    [1, -1, -1, -1, -1, 1, 1, 1, -1, -1, -1, 1, 1, 1, 1, -1, 1, -1, 1, 1, 1, -1, 1, 1, -1, -1, 1, -1, -1, -1, 1, -1],
    [1, 1, -1, 1, 1, 1, -1, 1, 1, -1, 1, 1, 1, -1, 1, 1, 1, 1, 1, -1, -1, -1, -1, 1, 1, -1, -1, -1, -1, 1, 1, 1],
    [1, 1, 1, -1, 1, 1, 1, -1, -1, 1, 1, 1, -1, 1, 1, 1, 1, 1, -1, 1, -1, -1, 1, -1, -1, 1, -1, -1, 1, -1, 1, 1],
    [1, 1, -1, 1, 1, 1, -1, 1, 1, -1, 1, 1, 1, -1, 1, 1, -1, -1, -1, 1, 1, 1, 1, -1, -1, 1, 1, 1, 1, -1, -1, -1],
    [1, 1, 1, -1, 1, 1, 1, -1, -1, 1, 1, 1, -1, 1, 1, 1, -1, -1, 1, -1, 1, 1, -1, 1, 1, -1, 1, 1, -1, 1, -1, -1],
    [-1, 1, -1, -1, 1, -1, 1, 1, -1, -1, 1, -1, 1, 1, -1, 1, 1, -1, -1, -1, 1, -1, -1, -1, 1, 1, 1, -1, 1, 1, 1, -1],
    [-1, 1, 1, 1, 1, -1, -1, -1, 1, 1, 1, -1, -1, -1, -1, 1, 1, -1, 1, 1, 1, -1, 1, 1, -1, -1, 1, -1, -1, -1, 1, -1],
    [-1, -1, -1, 1, 1, 1, 1, -1, -1, 1, 1, 1, 1, -1, -1, -1, -1, -1, 1, -1, -1, -1, 1, -1, -1, 1, -1, -1, -1, 1, -1, -1],
    [-1, -1, 1, -1, 1, 1, -1, 1, 1, -1, 1, 1, -1, 1, -1, -1, -1, -1, -1, 1, -1, -1, -1, 1, 1, -1, -1, -1, 1, -1, -1, -1],
    [1, -1, -1, -1, 1, -1, -1, -1, 1, 1, 1, -1, 1, 1, 1, -1, 1, -1, 1, 1, -1, 1, -1, -1, 1, 1, -1, 1, -1, -1, 1, -1],
    [1, -1, 1, 1, 1, -1, 1, 1, -1, -1, 1, -1, -1, -1, 1, -1, 1, -1, -1, -1, -1, 1, 1, 1, -1, -1, -1, 1, 1, 1, 1, -1]
  ]
private def A4_imL : List (List ℤ) := [
    [1, -1, -1, -1, -1, 1, 1, 1, 1, 1, 1, -1, -1, -1, -1, 1, 1, -1, 1, 1, 1, -1, 1, 1, 1, 1, -1, 1, 1, 1, -1, 1],
    [1, -1, 1, 1, -1, 1, -1, -1, -1, -1, 1, -1, 1, 1, -1, 1, 1, -1, -1, -1, 1, -1, -1, -1, -1, -1, -1, 1, -1, -1, -1, 1],
    [-1, -1, -1, 1, -1, -1, -1, 1, -1, 1, 1, 1, -1, 1, 1, 1, -1, -1, 1, -1, 1, 1, -1, 1, -1, 1, -1, -1, 1, -1, 1, 1],
    [-1, -1, 1, -1, -1, -1, 1, -1, 1, -1, 1, 1, 1, -1, 1, 1, -1, -1, -1, 1, 1, 1, 1, -1, 1, -1, -1, -1, -1, 1, 1, 1],
    [-1, 1, -1, -1, -1, 1, -1, -1, -1, -1, 1, -1, -1, -1, 1, -1, 1, -1, -1, -1, -1, 1, 1, 1, 1, 1, 1, -1, -1, -1, -1, 1],
    [-1, 1, 1, 1, -1, 1, 1, 1, 1, 1, 1, -1, 1, 1, 1, -1, 1, -1, 1, 1, -1, 1, -1, -1, -1, -1, 1, -1, 1, 1, -1, 1],
    [1, 1, -1, 1, -1, -1, 1, -1, 1, -1, 1, 1, -1, 1, -1, -1, -1, -1, -1, 1, -1, -1, -1, 1, -1, 1, 1, 1, -1, 1, 1, 1],
    [1, 1, 1, -1, -1, -1, -1, 1, -1, 1, 1, 1, 1, -1, -1, -1, -1, -1, 1, -1, -1, -1, 1, -1, 1, -1, 1, 1, 1, -1, 1, 1],
    [-1, -1, 1, -1, 1, 1, -1, 1, -1, 1, -1, -1, 1, -1, 1, 1, -1, -1, -1, 1, -1, -1, -1, 1, -1, 1, 1, 1, -1, 1, 1, 1],
    [-1, -1, -1, 1, 1, 1, 1, -1, 1, -1, -1, -1, -1, 1, 1, 1, -1, -1, 1, -1, -1, -1, 1, -1, 1, -1, 1, 1, 1, -1, 1, 1],
    [-1, 1, -1, -1, -1, 1, -1, -1, -1, -1, 1, -1, -1, -1, 1, -1, -1, 1, 1, 1, 1, -1, -1, -1, -1, -1, -1, 1, 1, 1, 1, -1],
    [-1, 1, 1, 1, -1, 1, 1, 1, 1, 1, 1, -1, 1, 1, 1, -1, -1, 1, -1, -1, 1, -1, 1, 1, 1, 1, -1, 1, -1, -1, 1, -1],
    [1, 1, 1, -1, 1, 1, 1, -1, 1, -1, -1, -1, 1, -1, -1, -1, -1, -1, 1, -1, 1, 1, -1, 1, -1, 1, -1, -1, 1, -1, 1, 1],
    [1, 1, -1, 1, 1, 1, -1, 1, -1, 1, -1, -1, -1, 1, -1, -1, -1, -1, -1, 1, 1, 1, 1, -1, 1, -1, -1, -1, -1, 1, 1, 1],
    [1, -1, -1, -1, -1, 1, 1, 1, 1, 1, 1, -1, -1, -1, -1, 1, -1, 1, -1, -1, -1, 1, -1, -1, -1, -1, 1, -1, -1, -1, 1, -1],
    [1, -1, 1, 1, -1, 1, -1, -1, -1, -1, 1, -1, 1, 1, -1, 1, -1, 1, 1, 1, -1, 1, 1, 1, 1, 1, 1, -1, 1, 1, 1, -1],
    [1, -1, 1, 1, -1, 1, -1, -1, 1, 1, -1, 1, -1, -1, 1, -1, -1, 1, 1, 1, -1, 1, 1, 1, -1, -1, -1, 1, -1, -1, -1, 1],
    [1, -1, -1, -1, -1, 1, 1, 1, -1, -1, -1, 1, 1, 1, 1, -1, -1, 1, -1, -1, -1, 1, -1, -1, 1, 1, -1, 1, 1, 1, -1, 1],
    [1, 1, -1, 1, 1, 1, -1, 1, 1, -1, 1, 1, 1, -1, 1, 1, -1, -1, -1, 1, 1, 1, 1, -1, -1, 1, 1, 1, 1, -1, -1, -1],
    [1, 1, 1, -1, 1, 1, 1, -1, -1, 1, 1, 1, -1, 1, 1, 1, -1, -1, 1, -1, 1, 1, -1, 1, 1, -1, 1, 1, -1, 1, -1, -1],
    [-1, 1, 1, 1, -1, 1, 1, 1, -1, -1, -1, 1, -1, -1, -1, 1, -1, 1, -1, -1, 1, -1, 1, 1, -1, -1, 1, -1, 1, 1, -1, 1],
    [-1, 1, -1, -1, -1, 1, -1, -1, 1, 1, -1, 1, 1, 1, -1, 1, -1, 1, 1, 1, 1, -1, -1, -1, 1, 1, 1, -1, -1, -1, -1, 1],
    [-1, -1, -1, 1, 1, 1, 1, -1, -1, 1, 1, 1, 1, -1, -1, -1, -1, -1, 1, -1, -1, -1, 1, -1, -1, 1, -1, -1, -1, 1, -1, -1],
    [-1, -1, 1, -1, 1, 1, -1, 1, 1, -1, 1, 1, -1, 1, -1, -1, -1, -1, -1, 1, -1, -1, -1, 1, 1, -1, -1, -1, 1, -1, -1, -1],
    [-1, -1, -1, 1, 1, 1, 1, -1, -1, 1, 1, 1, 1, -1, -1, -1, 1, 1, -1, 1, 1, 1, -1, 1, 1, -1, 1, 1, 1, -1, 1, 1],
    [-1, -1, 1, -1, 1, 1, -1, 1, 1, -1, 1, 1, -1, 1, -1, -1, 1, 1, 1, -1, 1, 1, 1, -1, -1, 1, 1, 1, -1, 1, 1, 1],
    [1, -1, -1, -1, 1, -1, -1, -1, 1, 1, 1, -1, 1, 1, 1, -1, -1, 1, -1, -1, 1, -1, 1, 1, -1, -1, 1, -1, 1, 1, -1, 1],
    [1, -1, 1, 1, 1, -1, 1, 1, -1, -1, 1, -1, -1, -1, 1, -1, -1, 1, 1, 1, 1, -1, -1, -1, 1, 1, 1, -1, -1, -1, -1, 1],
    [1, 1, -1, 1, 1, 1, -1, 1, 1, -1, 1, 1, 1, -1, 1, 1, 1, 1, 1, -1, -1, -1, -1, 1, 1, -1, -1, -1, -1, 1, 1, 1],
    [1, 1, 1, -1, 1, 1, 1, -1, -1, 1, 1, 1, -1, 1, 1, 1, 1, 1, -1, 1, -1, -1, 1, -1, -1, 1, -1, -1, 1, -1, 1, 1],
    [-1, 1, -1, -1, 1, -1, 1, 1, -1, -1, 1, -1, 1, 1, -1, 1, -1, 1, 1, 1, -1, 1, 1, 1, -1, -1, -1, 1, -1, -1, -1, 1],
    [-1, 1, 1, 1, 1, -1, -1, -1, 1, 1, 1, -1, -1, -1, -1, 1, -1, 1, -1, -1, -1, 1, -1, -1, 1, 1, -1, 1, 1, 1, -1, 1]
  ]
private def A6_reL : List (List ℤ) := [
    [4, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 4, 0, 0, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 4, 0, 0, 0, 0, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 4, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, -4, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [4, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 4, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, -4, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, -4, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, -4, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 4, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, -4, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, -4],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 4, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, 0, 0, 4, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 4, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 4, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0, 4]
  ]
private def A6_imL : List (List ℤ) := [
    [0, 0, 4, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, -4, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [-4, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 4, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, -4, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, -4, 0, 0, 0, 0, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, -4, 0, 0, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [-4, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, -4, 0, 0, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0, -4, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, 0, 0, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 4],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, 0, 0, 4, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0, 4, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 4, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, 0, 0, 4, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0, -4],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, 0, 0, -4, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0, 4, 0, 0]
  ]

/-- Evaluates each of the `4` `mulList32` products EXACTLY ONCE (no `1024x` loop re-evaluation!). -/
private def checkCMulScale (Ar Ai Br Bi Cr Ci : List (List ℤ)) (c : ℤ) : Bool :=
  (subList32 (mulList32 Ar Br) (mulList32 Ai Bi) == scaleList32 c Cr) &&
  (addList32 (mulList32 Ar Bi) (mulList32 Ai Br) == scaleList32 c Ci)

private def toMat32C (Ar Ai : List (List ℤ)) : Matrix (Fin 32) (Fin 32) ℂ :=
  Matrix.of fun i j => ((Ar.getD i.val []).getD j.val 0 : ℂ) + ((Ai.getD i.val []).getD j.val 0 : ℂ) * Complex.I

private lemma toMat32C_mul_of_check (Ar Ai Br Bi Cr Ci : List (List ℤ)) (c : ℤ)
    (hAr : is32x32 Ar = true) (hAi : is32x32 Ai = true)
    (hCr : is32x32 Cr = true) (hCi : is32x32 Ci = true)
    (hchk : checkCMulScale Ar Ai Br Bi Cr Ci c = true) :
    toMat32C Ar Ai * toMat32C Br Bi = (c : ℂ) • toMat32C Cr Ci := by
  unfold checkCMulScale at hchk
  simp only [Bool.and_eq_true, beq_iff_eq] at hchk
  rcases hchk with ⟨hreEq, himEq⟩
  have hReM : toMat32Z Ar * toMat32Z Br - toMat32Z Ai * toMat32Z Bi = c • toMat32Z Cr := by
    rw [← toMat32Z_mulList32 Ar Br hAr, ← toMat32Z_mulList32 Ai Bi hAi,
        ← toMat32Z_subList32 _ _ (mulList32_is32x32 Ar Br hAr) (mulList32_is32x32 Ai Bi hAi),
        hreEq, toMat32Z_scaleList32 c Cr hCr]
  have hImM : toMat32Z Ar * toMat32Z Bi + toMat32Z Ai * toMat32Z Br = c • toMat32Z Ci := by
    rw [← toMat32Z_mulList32 Ar Bi hAr, ← toMat32Z_mulList32 Ai Br hAi,
        ← toMat32Z_addList32 _ _ (mulList32_is32x32 Ar Bi hAr) (mulList32_is32x32 Ai Br hAi),
        himEq, toMat32Z_scaleList32 c Ci hCi]
  ext i j
  have hreij := congrArg (Int.cast (R := ℂ)) (congrFun (congrFun hReM i) j)
  have himij := congrArg (Int.cast (R := ℂ)) (congrFun (congrFun hImM i) j)
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
    toMat32Z, Matrix.of_apply, Int.cast_sub, Int.cast_add, Int.cast_sum, Int.cast_mul] at hreij himij
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, toMat32C, Matrix.of_apply]
  have hsplit : ∑ k : Fin 32,
      (((Ar.getD i.val []).getD k.val 0 : ℂ) + ((Ai.getD i.val []).getD k.val 0 : ℂ) * Complex.I) *
      (((Br.getD k.val []).getD j.val 0 : ℂ) + ((Bi.getD k.val []).getD j.val 0 : ℂ) * Complex.I) =
      (∑ k : Fin 32, ((Ar.getD i.val []).getD k.val 0 : ℂ) * ((Br.getD k.val []).getD j.val 0 : ℂ) -
       ∑ k : Fin 32, ((Ai.getD i.val []).getD k.val 0 : ℂ) * ((Bi.getD k.val []).getD j.val 0 : ℂ)) +
      (∑ k : Fin 32, ((Ar.getD i.val []).getD k.val 0 : ℂ) * ((Bi.getD k.val []).getD j.val 0 : ℂ) +
       ∑ k : Fin 32, ((Ai.getD i.val []).getD k.val 0 : ℂ) * ((Br.getD k.val []).getD j.val 0 : ℂ)) * Complex.I := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring_nf; simp [Complex.I_sq]; ring
  rw [hsplit, hreij, himij]
  ring

private lemma toMat32C_step8 (Ar Ai Br Bi Cr Ci : List (List ℤ))
    (hAr : is32x32 Ar = true) (hAi : is32x32 Ai = true)
    (hCr : is32x32 Cr = true) (hCi : is32x32 Ci = true)
    (hchk : checkCMulScale Ar Ai Br Bi Cr Ci 8 = true) :
    ((1 / 8 : ℂ) • toMat32C Ar Ai) * ((1 / 8 : ℂ) • toMat32C Br Bi) =
      (1 / 8 : ℂ) • toMat32C Cr Ci := by
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      toMat32C_mul_of_check Ar Ai Br Bi Cr Ci 8 hAr hAi hCr hCi hchk, smul_smul]
  norm_num

set_option maxHeartbeats 800000 in
/-- **Exact order-`24` theorem for `U5c(pi/4)` over `ℂ` (`CRY-385`, `run 1577`, Hostile Read U):**
`U5c_pi4 ^ 24 = 1`, `U5c_pi4 ^ 12 ≠ 1`, `U5c_pi4 ^ 8 ≠ 1`, and **`orderOf U5c_pi4 = 24`**! -/
theorem U5c_pi_over_4_exact_order_24 :
    U5c_pi4 ^ 24 = 1 ∧ U5c_pi4 ^ 12 ≠ 1 ∧ U5c_pi4 ^ 8 ≠ 1 ∧ orderOf U5c_pi4 = 24 := by
  have hDZPeq : DZP4L = mulRightDiagL D4L (fun j => if (j.val % 2 = 0) ↔ (j.val < 16) then 1 else -1) := by decide +kernel
  have hsq : U5c_pi4 ^ 2 = (1 / 8 : ℂ) • toMat32C A1_reL A1_imL := by
    have hDlen : D4L.length = 32 := by decide +kernel
    have hU1 : U5c_pi4 = ((1 / (4 * Real.sqrt 2) : ℝ) : ℂ) • toMat32C D4L DZP4L := by
      unfold U5c_pi4
      rw [UD10_R_eq_quarter_D4, hDZPeq]
      ext i j
      have hi : i.val < D4L.length := by omega
      have hj : j.val < (List.finRange 32).length := by simp
      have hfr : (List.finRange 32)[j.val]'hj = j := Fin.ext (by simp)
      simp only [Matrix.mul_diagonal, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
        toMat32C, toMat32Z, Matrix.of_apply, mulRightDiagL,
        List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi,
        Option.map_some, Option.getD_some, List.getElem?_eq_getElem hj, hfr]
      push_cast
      split_ifs <;> ring
    have hsq2 : (((1 / (4 * Real.sqrt 2) : ℝ) : ℂ) * ((1 / (4 * Real.sqrt 2) : ℝ) : ℂ)) = (1 / 32 : ℂ) := by
      have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hreal : (1 / (4 * Real.sqrt 2) : ℝ) * (1 / (4 * Real.sqrt 2) : ℝ) = 1 / 32 := by
        field_simp; nlinarith [h2]
      rw [← Complex.ofReal_mul, hreal]; norm_num
    rw [pow_two, hU1, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq2,
        toMat32C_mul_of_check D4L DZP4L D4L DZP4L A1_reL A1_imL 4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
        smul_smul]
    norm_num
  have hU4 : U5c_pi4 ^ 4 = (1 / 8 : ℂ) • toMat32C A2_reL A2_imL := by
    rw [show U5c_pi4 ^ 4 = U5c_pi4 ^ 2 * U5c_pi4 ^ 2 from pow_add U5c_pi4 2 2, hsq]
    exact toMat32C_step8 A1_reL A1_imL A1_reL A1_imL A2_reL A2_imL (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hU6 : U5c_pi4 ^ 6 = (1 / 8 : ℂ) • toMat32C A3_reL A3_imL := by
    rw [show U5c_pi4 ^ 6 = U5c_pi4 ^ 4 * U5c_pi4 ^ 2 from pow_add U5c_pi4 4 2, hU4, hsq]
    exact toMat32C_step8 A2_reL A2_imL A1_reL A1_imL A3_reL A3_imL (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hU8 : U5c_pi4 ^ 8 = (1 / 8 : ℂ) • toMat32C A4_reL A4_imL := by
    rw [show U5c_pi4 ^ 8 = U5c_pi4 ^ 4 * U5c_pi4 ^ 4 from pow_add U5c_pi4 4 4, hU4]
    exact toMat32C_step8 A2_reL A2_imL A2_reL A2_imL A4_reL A4_imL (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hU12 : U5c_pi4 ^ 12 = (1 / 8 : ℂ) • toMat32C A6_reL A6_imL := by
    rw [show U5c_pi4 ^ 12 = U5c_pi4 ^ 6 * U5c_pi4 ^ 6 from pow_add U5c_pi4 6 6, hU6]
    exact toMat32C_step8 A3_reL A3_imL A3_reL A3_imL A6_reL A6_imL (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hU24 : U5c_pi4 ^ 24 = 1 := by
    rw [show U5c_pi4 ^ 24 = U5c_pi4 ^ 12 * U5c_pi4 ^ 12 from pow_add U5c_pi4 12 12, hU12,
        toMat32C_step8 A6_reL A6_imL A6_reL A6_imL matId32Z8 zeroMat32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)]
    ext i j
    have hi : i.val < (List.finRange 32).length := by simp
    have hj : j.val < (List.finRange 32).length := by simp
    have hfi : (List.finRange 32)[i.val]'hi = i := Fin.ext (by simp)
    have hfj : (List.finRange 32)[j.val]'hj = j := Fin.ext (by simp)
    have h1 : (matId32Z8.getD i.val []).getD j.val 0 = if i = j then 8 else 0 := by
      simp only [matId32Z8, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, hfi, hfj,
        Option.map_some, Option.getD_some]
    have h2 : (zeroMat32.getD i.val []).getD j.val 0 = 0 := by
      simp only [zeroMat32, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj,
        Option.map_some, Option.getD_some]
    simp only [Matrix.smul_apply, smul_eq_mul, toMat32C, Matrix.of_apply, h1, h2, Matrix.one_apply]
    split_ifs <;> norm_num
  have hne12 : U5c_pi4 ^ 12 ≠ 1 := by
    intro hEq
    have hne0 : (A6_reL.getD 0 []).getD 0 0 ≠ 8 ∨ (A6_imL.getD 0 []).getD 0 0 ≠ 0 := by decide +kernel
    have h00 := congrFun (congrFun hEq 0) 0
    rw [hU12] at h00
    simp only [Matrix.smul_apply, smul_eq_mul, toMat32C, Matrix.of_apply, Matrix.one_apply_eq, Fin.val_zero] at h00
    have hre := congrArg Complex.re h00
    have him := congrArg Complex.im h00
    simp at hre him
    rcases hne0 with h | h
    · simp only [List.getD_eq_getElem?_getD] at h
      exact h (Int.cast_injective (α := ℝ) (by push_cast; linarith))
    · simp only [List.getD_eq_getElem?_getD] at h
      exact h him
  have hne8 : U5c_pi4 ^ 8 ≠ 1 := by
    intro hEq
    have hne0 : (A4_reL.getD 0 []).getD 0 0 ≠ 8 ∨ (A4_imL.getD 0 []).getD 0 0 ≠ 0 := by decide +kernel
    have h00 := congrFun (congrFun hEq 0) 0
    rw [hU8] at h00
    simp only [Matrix.smul_apply, smul_eq_mul, toMat32C, Matrix.of_apply, Matrix.one_apply_eq, Fin.val_zero] at h00
    have hre := congrArg Complex.re h00
    have him := congrArg Complex.im h00
    simp at hre him
    rcases hne0 with h | h
    · simp only [List.getD_eq_getElem?_getD] at h
      exact h (Int.cast_injective (α := ℝ) (by push_cast; linarith))
    · simp only [List.getD_eq_getElem?_getD] at h
      exact h him
  have hord24 : orderOf U5c_pi4 = 24 := by
    have hdvd : orderOf U5c_pi4 ∣ 24 := orderOf_dvd_of_pow_eq_one hU24
    have hpos : 0 < orderOf U5c_pi4 := orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨24, by omega, hU24⟩)
    have hle : orderOf U5c_pi4 ≤ 24 := Nat.le_of_dvd (by omega) hdvd
    have hnd12 : ¬ (orderOf U5c_pi4 ∣ 12) := fun h => hne12 (orderOf_dvd_iff_pow_eq_one.mp h)
    have hnd8 : ¬ (orderOf U5c_pi4 ∣ 8) := fun h => hne8 (orderOf_dvd_iff_pow_eq_one.mp h)
    have hcase : ∀ d : ℕ, 0 < d → d ≤ 24 → d ∣ 24 → ¬ (d ∣ 12) → ¬ (d ∣ 8) → d = 24 := by
      intro d hd1 hd2 h1 h2 h3
      interval_cases d <;> omega
    exact hcase _ hpos hle hdvd hnd12 hnd8
  exact ⟨hU24, hne12, hne8, hord24⟩

/-! ## §3 Bare `E_{10}` `D_{10}` Rigid `O(9, 1)` Isometry, `D_{10}(e_f) = e_L`, DeWitt-Kasner & Lehmer (`run 1579`) -/

/-- Simple reflection matrix `s_k` of `cartanCN 10` on `Fin 10 → ℤ`. -/
def refl10 (k : Fin 10) : Matrix (Fin 10) (Fin 10) ℤ :=
  Matrix.of fun i j => (if i = j then 1 else 0) - if i = k then cartanCN 10 k j else 0

/-- Bipartite half-steps `F_{10} = {1,2,4,6,8}`, `G_{10} = {0,3,5,7,9}`, and full tick `D_{10} = G_{10} F_{10}`. -/
def F10Mat : Matrix (Fin 10) (Fin 10) ℤ :=
  refl10 1 * refl10 2 * refl10 4 * refl10 6 * refl10 8

def G10Mat : Matrix (Fin 10) (Fin 10) ℤ :=
  refl10 0 * refl10 3 * refl10 5 * refl10 7 * refl10 9

def MD10 : Matrix (Fin 10) (Fin 10) ℤ := G10Mat * F10Mat

/-- Null basis vectors `e_f = delta_9` and `e_L = delta_9 + alpha_{10}` in `E_{10}` root coordinates. -/
def efVec : Fin 10 → ℤ := ![2, 3, 4, 6, 5, 4, 3, 2, 1, 0]
def eLVec : Fin 10 → ℤ := ![2, 3, 4, 6, 5, 4, 3, 2, 1, 1]

/-- **Universal rigid `O(9, 1)` zero-tidal-divergence & `D_{10}(e_f) = e_L` theorem (`run 1579`, Trial #7):**
1. `MD10` is an exact `cartanCN 10` isometry (`MD10ᵀ * C_{10} * MD10 = C_{10}`);
2. For EVERY tick `t : ℕ` and EVERY pair of vectors `v1 v2 : Fin 10 → ℚ`, the Lorentzian inner product
   `pair10 (MD10^t *ᵥ v1) (MD10^t *ᵥ v2) = pair10 v1 v2` is strictly invariant (`0` tidal divergence,
   `0` gravitational focusing);
3. `MD10 *ᵥ efVec = eLVec` identically (fixing the asymptotic `s_{p(0)}` clock ratio to `lambda_Lehmer`). -/
theorem MD10_exact_isometry_no_tidal_and_ef_eq_eL :
    MD10ᵀ * cartanCN 10 * MD10 = cartanCN 10 ∧
    (∀ (t : ℕ) (v1 v2 : Fin 10 → ℚ),
      dotProduct ((MD10.map (Int.cast : ℤ → ℚ) ^ t) *ᵥ v1)
        ((cartanCN 10).map (Int.cast : ℤ → ℚ) *ᵥ ((MD10.map (Int.cast : ℤ → ℚ) ^ t) *ᵥ v2)) =
      dotProduct v1 ((cartanCN 10).map (Int.cast : ℤ → ℚ) *ᵥ v2)) ∧
    MD10 *ᵥ efVec = eLVec := by
  have hiso : MD10ᵀ * cartanCN 10 * MD10 = cartanCN 10 := by decide +kernel
  have hef : MD10 *ᵥ efVec = eLVec := by decide +kernel
  set M := MD10.map (Int.cast : ℤ → ℚ)
  set C := (cartanCN 10).map (Int.cast : ℤ → ℚ)
  have hisoQ : Mᵀ * C * M = C := by
    have hmap : ∀ A B : Matrix (Fin 10) (Fin 10) ℤ,
        A.map (Int.cast : ℤ → ℚ) * B.map Int.cast = (A * B).map Int.cast := by
      intro A B; ext i j; simp [Matrix.mul_apply]
    have htr : Mᵀ = MD10ᵀ.map Int.cast := by ext i j; rfl
    rw [htr, hmap, hmap, hiso]
  have hstep : ∀ v1 v2 : Fin 10 → ℚ,
      dotProduct (M *ᵥ v1) (C *ᵥ (M *ᵥ v2)) = dotProduct v1 (C *ᵥ v2) := by
    intro v1 v2
    calc dotProduct (M *ᵥ v1) (C *ᵥ (M *ᵥ v2))
        = dotProduct (v1 ᵥ* Mᵀ) (C *ᵥ (M *ᵥ v2)) := by rw [Matrix.vecMul_transpose]
      _ = dotProduct v1 (Mᵀ *ᵥ (C *ᵥ (M *ᵥ v2))) := by rw [← Matrix.dotProduct_mulVec]
      _ = dotProduct v1 ((Mᵀ * C * M) *ᵥ v2) := by
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = dotProduct v1 (C *ᵥ v2) := by rw [hisoQ]
  refine ⟨hiso, ?_, hef⟩
  intro t
  induction t with
  | zero => intro v1 v2; simp
  | succ k ih =>
      intro v1 v2
      rw [pow_succ', ← Matrix.mulVec_mulVec v1 M (M ^ k), ← Matrix.mulVec_mulVec v2 M (M ^ k), hstep, ih]

/-- `3 * Phi_DW`: exact integer matrix mapping `E_{10}` node coordinates to `3`-scaled `D = 11`
DeWitt coordinates (`beta^1..beta^{10}`). -/
def threePhiDW : Matrix (Fin 10) (Fin 10) ℤ :=
  Matrix.of fun a j =>
    if j.val = 0 then (if a.val = 0 then -3 else if a.val = 1 then 3 else 0)
    else if j.val = 1 then (if a.val < 3 then 2 else -1)
    else (if a.val + 1 = j.val then -3 else if a.val = j.val then 3 else 0)

/-- `D = 11` DeWitt metric `G_{AB} = delta_{AB} - 1` on `Fin 10`. -/
def GDeWitt : Matrix (Fin 10) (Fin 10) ℤ :=
  Matrix.of fun a b => (if a = b then 1 else 0) - 1

/-- Rational DeWitt map `Phi_DW = (1/3) * threePhiDW`. -/
def PhiDW_Q : Matrix (Fin 10) (Fin 10) ℚ :=
  (1 / 3 : ℚ) • threePhiDW.map (Int.cast : ℤ → ℚ)

/-- **Exact `E_{10}` DeWitt-Kasner isometry & Lehmer Cayley-Hamilton theorem (`run 1579`, Trial #7):**
1. Over `ℤ`, `threePhiDWᵀ * GDeWitt * threePhiDW = 9 • cartanCN 10`;
2. Over `ℚ`, `PhiDW_Qᵀ * GDeWitt_Q * PhiDW_Q = (cartanCN 10)_Q` identically;
3. `MD10` satisfies Lehmer's exact degree-`10` Salem polynomial
   `MD10^10 + MD10^9 - MD10^7 - MD10^6 - MD10^5 - MD10^4 - MD10^3 + MD10 + 1 = 0`! -/
theorem E10_DeWitt_Kasner_isometry_and_lehmer_poly :
    threePhiDWᵀ * GDeWitt * threePhiDW = (9 : ℤ) • cartanCN 10 ∧
    PhiDW_Qᵀ * GDeWitt.map (Int.cast : ℤ → ℚ) * PhiDW_Q = (cartanCN 10).map (Int.cast : ℤ → ℚ) ∧
    MD10 ^ 10 + MD10 ^ 9 - MD10 ^ 7 - MD10 ^ 6 - MD10 ^ 5 - MD10 ^ 4 - MD10 ^ 3 + MD10 + 1 = 0 := by
  have hZ : threePhiDWᵀ * GDeWitt * threePhiDW = (9 : ℤ) • cartanCN 10 := by decide +kernel
  have hLeh : MD10 ^ 10 + MD10 ^ 9 - MD10 ^ 7 - MD10 ^ 6 - MD10 ^ 5 - MD10 ^ 4 - MD10 ^ 3 + MD10 + 1 = 0 := by
    decide +kernel
  have hQ : PhiDW_Qᵀ * GDeWitt.map (Int.cast : ℤ → ℚ) * PhiDW_Q = (cartanCN 10).map (Int.cast : ℤ → ℚ) := by
    unfold PhiDW_Q
    have hmap : ∀ A B : Matrix (Fin 10) (Fin 10) ℤ,
        A.map (Int.cast : ℤ → ℚ) * B.map Int.cast = (A * B).map Int.cast := by
      intro A B; ext i j; simp [Matrix.mul_apply]
    have hsmul : ∀ (c : ℤ) (A : Matrix (Fin 10) (Fin 10) ℤ),
        (c • A).map (Int.cast : ℤ → ℚ) = (c : ℚ) • A.map Int.cast := by
      intro c A; ext i j
      rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.map_apply,
          smul_eq_mul, smul_eq_mul, Int.cast_mul]
    have htr : (threePhiDW.map (Int.cast : ℤ → ℚ))ᵀ = threePhiDWᵀ.map Int.cast := by ext i j; rfl
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
        htr, hmap, hmap, hZ, hsmul, smul_smul]
    norm_num
  exact ⟨hZ, hQ, hLeh⟩

#print axioms gamma8_symm_clifford_and_PF16
#print axioms E10_sole_mixers_Z32_PF32_ZP32
#print axioms UF10_UG10_UD10_halfsteps_exact_orders
#print axioms UD10_chiral_gradings_exact_order_31
#print axioms UD10_Q0_dirac_slopes_exact
#print axioms U5c_pi_over_4_exact_order_24
#print axioms MD10_exact_isometry_no_tidal_and_ef_eq_eL
#print axioms E10_DeWitt_Kasner_isometry_and_lehmer_poly

end Physics.Billiard.ChiralCliffordAndKasner
