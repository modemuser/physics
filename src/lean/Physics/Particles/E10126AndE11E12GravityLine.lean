import Physics.Particles.GaugeAnomaliesAndChirality
import Mathlib

/-!
# Clean-lattice `E_{10}` `126 + 126bar` Real Roots, `2`-Step `B2_u` Yukawa Breaking, `L_{240}` Doubler Corners, `E_8..E_{13}` Lorentzian Signatures & `E_{12}` `E_8^perp`, `E_{11}` Dual Graviton `RHO`/`2*THETA`, `D = 4` Trace-Reversal, `curl_{A3}` Minimal Polynomial, and `delta_9` Parity `SO(1,3)` Bridge (Lean Milestone 19)

**Records:** CRY-075, CRY-108, CRY-411
**Shows:**
- Proves the main results (cartanE_eq_mathlib, cartanE_symm, cartanE_diag, pairE_symm, pairE_eVec_right, sE_eq_refl, nrmE_sE, sE_invol) on the module's objects.
**Does not show:**
- 1 Dec 2026: audit (.md): a textbook statement proven on hand-written objects (a hypercube corner count and a hand-projected Laplacian, with no walk shown to have the doublers); kept as a top-down target, not earned on the E8 construction.
**Rests on:** none (mathematics only)
-/

namespace Physics.Particles.E10126AndE11E12GravityLine

open Matrix BigOperators
open Physics.E8.Storeys
open Physics.E8.Ground
open Physics.E8.Roof
open Physics.Billiard.Ten
open Physics.Billiard.WebMotion
open Physics.SpaceTime.TitsShift
open Physics.Particles.EdgeAxes
open Physics.Tick.HalfDayWeakpair
open Physics.Stack.Weil16
open Physics.Billiard.Spinor32AndEuler
open Physics.E8.BooleanH8AndObstruction
open Physics.Particles.GaugeAnomaliesAndChirality

/-! ## §0 Universal `cartanE` Chain, Pairings, and Fast `reflL` Descent Bridge -/

/-- Clean-crystal Bourbaki `E_n` Cartan matrix extending `E8lit` along the tail `7..n-1`. -/
def cartanE (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j =>
    if h : i.val < 8 ∧ j.val < 8 then E8lit ⟨i.val, h.1⟩ ⟨j.val, h.2⟩
    else if i = j then 2
    else if (7 ≤ i.val ∧ i.val + 1 = j.val) ∨ (7 ≤ j.val ∧ j.val + 1 = i.val) then -1
    else 0

theorem cartanE_eq_mathlib (n : ℕ) : cartanE n = CartanMatrix.E n := by
  have hE8 : E8lit = CartanMatrix.E 8 := by decide +kernel
  ext i j
  simp only [cartanE, CartanMatrix.E, Matrix.of_apply]
  by_cases h8 : i.val < 8 ∧ j.val < 8
  · rw [dite_eq_left_of_eq_true (eq_true h8)]
    have hE : E8lit ⟨i.val, h8.1⟩ ⟨j.val, h8.2⟩ = CartanMatrix.E 8 ⟨i.val, h8.1⟩ ⟨j.val, h8.2⟩ := by
      rw [hE8]
    rw [hE]
    simp only [CartanMatrix.E, Matrix.of_apply, Fin.ext_iff]
  · rw [dite_eq_right_of_eq_false (eq_false h8)]
    by_cases hij : i = j
    · subst hij; simp
    · simp only [hij, ↓reduceIte]
      have hne_val : i.val ≠ j.val := fun h => hij (Fin.ext h)
      have hcond :
          ((7 ≤ i.val ∧ i.val + 1 = j.val) ∨ (7 ≤ j.val ∧ j.val + 1 = i.val)) ↔
          ((i.val = 0 ∧ j.val = 2) ∨ (j.val = 0 ∧ i.val = 2) ∨
           (i.val = 1 ∧ j.val = 3) ∨ (j.val = 1 ∧ i.val = 3) ∨
           (2 ≤ i.val ∧ i.val + 1 = j.val) ∨ (2 ≤ j.val ∧ j.val + 1 = i.val)) := by
        omega
      by_cases hc : (7 ≤ i.val ∧ i.val + 1 = j.val) ∨ (7 ≤ j.val ∧ j.val + 1 = i.val)
      · simp [hc, hcond.mp hc]
      · simp [hc, mt hcond.mpr hc]

theorem cartanE_symm (n : ℕ) : (cartanE n)ᵀ = cartanE n := by
  rw [cartanE_eq_mathlib, CartanMatrix.E_transpose]

theorem cartanE_diag (n : ℕ) (i : Fin n) : cartanE n i i = 2 := by
  rw [cartanE_eq_mathlib, CartanMatrix.E_diag]

/-- Bilinear pairing `uᵀ (cartanE n) v` on `Fin n → ℤ`. -/
def pairE (n : ℕ) (u v : Fin n → ℤ) : ℤ := u ⬝ᵥ (cartanE n *ᵥ v)

/-- Squared norm `vᵀ (cartanE n) v` on `Fin n → ℤ`. -/
def nrmE (n : ℕ) (v : Fin n → ℤ) : ℤ := pairE n v v

/-- Simple root `e_k` in `Fin n → ℤ`. -/
def eVec (n : ℕ) (k : Fin n) : Fin n → ℤ := Pi.single k 1

/-- Simple Weyl reflection `s_k(v) = v - <v, e_k> e_k` on `Fin n → ℤ`. -/
def sE (n : ℕ) (k : Fin n) (v : Fin n → ℤ) : Fin n → ℤ :=
  v - (pairE n v (eVec n k)) • eVec n k

theorem pairE_symm (n : ℕ) (u v : Fin n → ℤ) : pairE n u v = pairE n v u := by
  unfold pairE
  rw [dotProduct_mulVec, ← vecMul_transpose, cartanE_symm, dotProduct_comm]

theorem pairE_eVec_right (n : ℕ) (v : Fin n → ℤ) (k : Fin n) :
    pairE n v (eVec n k) = (cartanE n *ᵥ v) k := by
  rw [pairE_symm]
  simp [pairE, eVec, single_dotProduct]

theorem sE_eq_refl (n : ℕ) (k : Fin n) (v : Fin n → ℤ) :
    sE n k v = Physics.E8.Storeys.refl (cartanE n) k v := by
  unfold sE Physics.E8.Storeys.refl
  rw [pairE_eVec_right]
  rfl

theorem nrmE_sE (n : ℕ) (k : Fin n) (v : Fin n → ℤ) : nrmE n (sE n k v) = nrmE n v := by
  rw [sE_eq_refl]
  exact Physics.Billiard.Ten.refl_form (cartanE n) (cartanE_symm n) (cartanE_diag n) k v v

theorem sE_invol (n : ℕ) (k : Fin n) (v : Fin n → ℤ) : sE n k (sE n k v) = v := by
  rw [sE_eq_refl, sE_eq_refl]
  exact Physics.Billiard.Ten.refl_refl (cartanE n) (cartanE_diag n) k v

private lemma foldl_sE_toFun (n : ℕ) :
    ∀ (steps : List (Fin n)) (l : List ℤ),
      steps.foldl (fun u k => sE n k u) (toFun (k := n) l) =
        toFun (k := n) (steps.foldl (fun acc k => reflL (cartanE n) k acc) l)
  | [], _ => rfl
  | k :: ks, l => by
      simp only [List.foldl_cons]
      rw [sE_eq_refl, ← toFun_reflL (cartanE n) k l]
      exact foldl_sE_toFun n ks (reflL (cartanE n) k l)

private lemma isRoot_of_foldl_refl (n : ℕ) :
    ∀ (steps : List (Fin n)) (v : Fin n → ℤ) (t : Fin n),
      steps.foldl (fun u k => Physics.E8.Storeys.refl (cartanE n) k u) v = Pi.single t 1 →
      IsRoot (cartanE n) v
  | [], v, t, h => by
      simp only [List.foldl_nil] at h
      rw [h]
      exact IsRoot.simple t
  | k :: ks, v, t, h => by
      simp only [List.foldl_cons] at h
      have ih := isRoot_of_foldl_refl n ks (Physics.E8.Storeys.refl (cartanE n) k v) t h
      have hrefl := IsRoot.refl (M := cartanE n) k ih
      rwa [Physics.Billiard.Ten.refl_refl (cartanE n) (cartanE_diag n) k v] at hrefl

private theorem isRoot_of_reflL_descent (n : ℕ) (v : Fin n → ℤ) (vl : List ℤ)
    (hvl : toFun (k := n) vl = v) (steps : List (Fin n)) (t : Fin n)
    (hdesc : steps.foldl (fun l k => reflL (cartanE n) k l) vl = unitL n t) :
    IsRoot (cartanE n) v ∧ steps.foldl (fun u k => sE n k u) v = eVec n t := by
  have hfold : steps.foldl (fun u k => sE n k u) v = eVec n t := by
    rw [← hvl, foldl_sE_toFun, hdesc, toFun_unitL]
    rfl
  have hfold_refl : steps.foldl (fun u k => Physics.E8.Storeys.refl (cartanE n) k u) v = Pi.single t 1 := by
    have hfun : (fun u k => sE n k u) = (fun u k => Physics.E8.Storeys.refl (cartanE n) k u) := by
      funext u k; exact sE_eq_refl n k u
    rwa [← hfun]
  exact ⟨isRoot_of_foldl_refl n steps v t hfold_refl, hfold⟩

/-! ## §1 `E_{10}` `126 + 126bar` Real-Root Weyl Descent & `E_9` Zero-`126` Bound (`CRY-406`, Read AL) -/

/-- Explicit `10 x 10` `E_{10}` Cartan matrix matching `tower/stack.py` `C10`. -/
def C10lit : Matrix (Fin 10) (Fin 10) ℤ :=
  !![ 2,  0, -1,  0,  0,  0,  0,  0,  0,  0;
      0,  2,  0, -1,  0,  0,  0,  0,  0,  0;
     -1,  0,  2, -1,  0,  0,  0,  0,  0,  0;
      0, -1, -1,  2, -1,  0,  0,  0,  0,  0;
      0,  0,  0, -1,  2, -1,  0,  0,  0,  0;
      0,  0,  0,  0, -1,  2, -1,  0,  0,  0;
      0,  0,  0,  0,  0, -1,  2, -1,  0,  0;
      0,  0,  0,  0,  0,  0, -1,  2, -1,  0;
      0,  0,  0,  0,  0,  0,  0, -1,  2, -1;
      0,  0,  0,  0,  0,  0,  0,  0, -1,  2]

theorem C10lit_eq_Ten : C10lit = Physics.Billiard.Ten.C10 := by decide +kernel
theorem C10lit_eq_cartanE10 : C10lit = cartanE 10 := by decide +kernel

abbrev e10 (k : Fin 10) : Fin 10 → ℤ := eVec 10 k
def pair10 (u v : Fin 10 → ℤ) : ℤ := u ⬝ᵥ (C10lit *ᵥ v)
def nrm10 (v : Fin 10 → ℤ) : ℤ := pair10 v v
def s10 (k : Fin 10) (v : Fin 10 → ℤ) : Fin 10 → ℤ := v - (pair10 v (e10 k)) • e10 k

theorem pair10_eq_pairE10 (u v : Fin 10 → ℤ) : pair10 u v = pairE 10 u v := by
  simp [pair10, pairE, C10lit_eq_cartanE10]

theorem nrm10_eq_nrmE10 (v : Fin 10 → ℤ) : nrm10 v = nrmE 10 v :=
  pair10_eq_pairE10 v v

theorem s10_eq_sE10 (k : Fin 10) (v : Fin 10 → ℤ) : s10 k v = sE 10 k v := by
  simp [s10, sE, e10, pair10_eq_pairE10]

theorem nrm10_s10 (k : Fin 10) (v : Fin 10 → ℤ) : nrm10 (s10 k v) = nrm10 v := by
  rw [nrm10_eq_nrmE10, s10_eq_sE10, nrmE_sE, ← nrm10_eq_nrmE10]

def v_web12 : Fin 10 → ℤ := ![6, 9, 12, 18, 15, 14, 10, 6, 3, 1]
def v_web21 : Fin 10 → ℤ := ![6, 9, 12, 18, 15, 14, 10, 6, 3, 2]
def v_l10_126 : Fin 10 → ℤ := ![6, 10, 12, 18, 14, 10, 9, 7, 5, 3]
def v_l10_126bar : Fin 10 → ℤ := ![6, 9, 12, 18, 15, 10, 9, 7, 5, 3]

def steps_web12 : List (Fin 10) :=
  [5, 6, 7, 4, 3, 1, 2, 0, 3, 2, 4, 5, 3, 4, 1, 3, 2, 0, 1, 3, 2, 4, 3, 1, 5, 6, 4, 5, 3, 4,
   2, 3, 1, 2, 0, 3, 2, 4, 3, 5, 4, 6, 5, 7, 8, 6, 7, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5,
   4, 3, 2, 0, 6, 5, 4, 3, 1, 2, 3, 4, 5, 6, 7, 8]

def steps_web21 : List (Fin 10) :=
  [5, 6, 7, 4, 3, 1, 2, 0, 3, 2, 4, 5, 3, 4, 1, 3, 2, 0, 1, 3, 2, 4, 3, 1, 5, 6, 4, 5, 3, 4,
   2, 3, 1, 2, 0, 3, 2, 4, 3, 5, 4, 6, 5, 7, 6, 8, 9, 7, 8, 7, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4,
   3, 1, 5, 4, 3, 2, 0, 6, 5, 4, 3, 1, 2, 3, 4, 5, 6]

def steps_l10_126 : List (Fin 10) :=
  [1, 3, 2, 0, 4, 3, 1, 2, 3, 4, 5, 6, 7, 8, 9, 5, 6, 7, 8, 7, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4,
   3, 1, 5, 4, 3, 2, 0, 6, 5, 4, 3, 1, 2, 3, 4, 5, 6, 7, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1,
   5, 4, 3, 2, 0, 6, 5, 4, 3, 1, 2, 3, 4, 5, 6, 7]

def steps_l10_126bar : List (Fin 10) :=
  [4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 6, 5, 4, 3, 2, 0, 7, 6, 5, 4, 3, 2, 8, 9, 7, 8, 6, 7, 5, 6,
   4, 5, 3, 4, 1, 3, 2, 0, 1, 3, 2, 4, 3, 1, 5, 4, 3, 2, 6, 5, 4, 3, 1, 7, 6, 5, 4, 3, 2, 0,
   8, 7, 6, 5, 4, 3, 1, 2, 3, 4, 5, 6, 7, 8]

def d5Labels10 (v : Fin 10 → ℤ) : Fin 5 → ℤ :=
  fun i => pair10 v (e10 ⟨i.val, by omega⟩)

def a4Labels10 (v : Fin 10 → ℤ) : Fin 4 → ℤ :=
  fun i => pair10 v (e10 ⟨i.val + 6, by omega⟩)

/-- `W(D_5)` simple reflection on Bourbaki `D_5` Dynkin weights `Fin 5 → ℤ`. -/
def d5WeightRefl (k : Fin 5) (w : Fin 5 → ℤ) : Fin 5 → ℤ :=
  fun j => w j - w k * E8lit ⟨k.val, by omega⟩ ⟨j.val, by omega⟩

/-- `E_9` pairing and `D_5` projection norm (`4 * ||w_{D_5}||^2`). -/
def C9lit : Matrix (Fin 9) (Fin 9) ℤ := cartanE 9
def pair9 (u v : Fin 9 → ℤ) : ℤ := u ⬝ᵥ (C9lit *ᵥ v)
def nrm9 (v : Fin 9 → ℤ) : ℤ := pair9 v v
def d5Labels9 (v : Fin 9 → ℤ) : Fin 5 → ℤ :=
  fun i => pair9 v (eVec 9 ⟨i.val, by omega⟩)
def d5Norm4 (p : Fin 5 → ℤ) : ℤ := p ⬝ᵥ (G5Inv4 *ᵥ p)

private lemma C9lit_eq_Nine : C9lit = Physics.Stack.Nine.C9 := by decide +kernel

private lemma d5Norm4_eq_v5_sq (w : Fin 8 → ℤ) :
    d5Norm4 (fun i : Fin 5 => pair8 w (Physics.E8.Roof.node ⟨i.val, by omega⟩)) = v5_2 w ⬝ᵥ v5_2 w := by
  simp [d5Norm4, G5Inv4, v5_2, pair8, E8lit, Physics.E8.Roof.node, Matrix.mulVec, dotProduct,
    Fin.sum_univ_eight, Fin.sum_univ_five]
  ring

private lemma d5Labels9_eq_wOf (v : Fin 9 → ℤ) :
    d5Labels9 v = fun i : Fin 5 => pair8 (Physics.Stack.Nine.wOf v) (Physics.E8.Roof.node ⟨i.val, by omega⟩) := by
  ext i
  fin_cases i <;>
    simp [d5Labels9, pair9, C9lit, cartanE_eq_mathlib, CartanMatrix.E, eVec, E8lit, Physics.Stack.Nine.wOf,
      pair8, Physics.E8.Roof.node, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;>
    ring

private lemma four_nrm9_eq (v : Fin 9 → ℤ) :
    4 * nrm9 v = d5Norm4 (d5Labels9 v) + v3_2 (Physics.Stack.Nine.wOf v) ⬝ᵥ v3_2 (Physics.Stack.Nine.wOf v) := by
  have hn9 : nrm9 v = Physics.Stack.Nine.form9 v := by
    simp [nrm9, pair9, Physics.Stack.Nine.form9, C9lit_eq_Nine]
  have hf9 : Physics.Stack.Nine.form9 v = Physics.Billiard.Ten.q8 (Physics.Stack.Nine.wOf v) := by
    rw [Physics.Stack.Nine.form9_eq]
    exact (Physics.Billiard.Ten.q8_eq_E8 (Physics.Stack.Nine.wOf v)).symm
  obtain ⟨hs, ho, _, _, hq3, hq5, _, _⟩ := proj_split_universal (Physics.Stack.Nine.wOf v)
  have h16 : 16 * Physics.Billiard.Ten.q8 (Physics.Stack.Nine.wOf v) =
      Physics.Billiard.Ten.q8 (projA3_4 (Physics.Stack.Nine.wOf v)) + Physics.Billiard.Ten.q8 (projD5_4 (Physics.Stack.Nine.wOf v)) := by
    have hadd := Physics.Billiard.WebMotion.q8_add (projA3_4 (Physics.Stack.Nine.wOf v)) (projD5_4 (Physics.Stack.Nine.wOf v))
    have hsm : Physics.Billiard.Ten.q8 ((4 : ℤ) • Physics.Stack.Nine.wOf v) = 16 * Physics.Billiard.Ten.q8 (Physics.Stack.Nine.wOf v) := by
      simpa using Physics.Billiard.WebMotion.q8_add_smul 4 0 (Physics.Stack.Nine.wOf v) (Physics.Stack.Nine.wOf v)
    rw [hs] at hadd
    rw [hadd, ho, mul_zero, add_zero] at hsm
    exact hsm.symm
  rw [hn9, hf9, d5Labels9_eq_wOf, d5Norm4_eq_v5_sq]
  rw [hq3, hq5] at h16
  linarith

private lemma web12_desc_check :
    steps_web12.foldl (fun l k => reflL (cartanE 10) k l) [6, 9, 12, 18, 15, 14, 10, 6, 3, 1] =
      unitL 10 9 := by decide +kernel

private lemma web21_desc_check :
    steps_web21.foldl (fun l k => reflL (cartanE 10) k l) [6, 9, 12, 18, 15, 14, 10, 6, 3, 2] =
      unitL 10 7 := by decide +kernel

private lemma l10_126_desc_check :
    steps_l10_126.foldl (fun l k => reflL (cartanE 10) k l) [6, 10, 12, 18, 14, 10, 9, 7, 5, 3] =
      unitL 10 8 := by decide +kernel

private lemma l10_126bar_desc_check :
    steps_l10_126bar.foldl (fun l k => reflL (cartanE 10) k l) [6, 9, 12, 18, 15, 10, 9, 7, 5, 3] =
      unitL 10 9 := by decide +kernel

/-- **Theorem 1 (`E10_RealRoot_SO10_126_WeylDescent`, `CRY-406`, Read AL, `shape, not a result`):**
1. Universal `E_{10}` norm invariance `nrm10 (s10 k v) = nrm10 v`.
2. Explicit finite Weyl-descent reflection proofs showing `v_web12`, `v_web21` (web `(1,2)` and `(2,1)`),
   `v_l10_126`, and `v_l10_126bar` (`D_5 x A_4` `l = 10` `(126, 24)` and `(126bar, 24)`) all have
   `nrm10 = 2`, descend to simple roots of `E_{10}` (`IsRoot C10lit`), and carry exact `D_5`
   (`126 = ![0, 2, 0, 0, 0]`, lowest weight `![0, 0, 0, 0, -2]`, `126bar = ![0, 0, 0, 0, 2]`)
   and `A_4` (`![1, 0, 0, 1]`) Dynkin labels.
3. Exact `E_9` zero-`126` obstruction: every `v : Fin 9 → ℤ` with `nrm9 v ≤ 2` has `D_5` norm4 `≤ 8 < 20`,
   excluding `126` and `126bar` (`d5Norm4 = 20`, i.e., `||w_{126}||^2 = 5`) at every `E_9` level. -/
theorem E10_RealRoot_SO10_126_WeylDescent :
    C10lit = Physics.Billiard.Ten.C10 ∧
    (∀ (k : Fin 10) (v : Fin 10 → ℤ), nrm10 (s10 k v) = nrm10 v) ∧
    (nrm10 v_web12 = 2 ∧ IsRoot C10lit v_web12 ∧
      steps_web12.foldl (fun u k => s10 k u) v_web12 = e10 9 ∧
      d5Labels10 v_web12 = ![0, 0, 0, 0, -2] ∧ d5Labels10 (-v_web12) = ![0, 0, 0, 0, 2] ∧
      ([4, 3, 1, 2, 0, 3, 2, 4, 3, 1] : List (Fin 5)).foldl
        (fun w k => d5WeightRefl k w) ![0, 0, 0, 0, -2] = ![0, 2, 0, 0, 0]) ∧
    (nrm10 v_web21 = 2 ∧ IsRoot C10lit v_web21 ∧
      steps_web21.foldl (fun u k => s10 k u) v_web21 = e10 7 ∧
      d5Labels10 v_web21 = ![0, 0, 0, 0, -2]) ∧
    (nrm10 v_l10_126 = 2 ∧ IsRoot C10lit v_l10_126 ∧
      steps_l10_126.foldl (fun u k => s10 k u) v_l10_126 = e10 8 ∧
      d5Labels10 v_l10_126 = ![0, 2, 0, 0, 0] ∧ a4Labels10 v_l10_126 = ![1, 0, 0, 1]) ∧
    (nrm10 v_l10_126bar = 2 ∧ IsRoot C10lit v_l10_126bar ∧
      steps_l10_126bar.foldl (fun u k => s10 k u) v_l10_126bar = e10 9 ∧
      d5Labels10 v_l10_126bar = ![0, 0, 0, 0, 2] ∧ a4Labels10 v_l10_126bar = ![1, 0, 0, 1]) ∧
    (d5Norm4 ![0, 2, 0, 0, 0] = 20 ∧ d5Norm4 ![0, 0, 0, 0, 2] = 20 ∧
      d5Norm4 ![0, 0, 0, 0, -2] = 20 ∧
      ∀ v : Fin 9 → ℤ, nrm9 v ≤ 2 →
        d5Norm4 (d5Labels9 v) ≤ 8 ∧
        d5Labels9 v ≠ ![0, 2, 0, 0, 0] ∧
        d5Labels9 v ≠ ![0, 0, 0, 0, 2] ∧
        d5Labels9 v ≠ ![0, 0, 0, 0, -2]) := by
  have h1 := isRoot_of_reflL_descent 10 v_web12 [6, 9, 12, 18, 15, 14, 10, 6, 3, 1]
    (by decide) steps_web12 9 web12_desc_check
  have h2 := isRoot_of_reflL_descent 10 v_web21 [6, 9, 12, 18, 15, 14, 10, 6, 3, 2]
    (by decide) steps_web21 7 web21_desc_check
  have h3 := isRoot_of_reflL_descent 10 v_l10_126 [6, 10, 12, 18, 14, 10, 9, 7, 5, 3]
    (by decide) steps_l10_126 8 l10_126_desc_check
  have h4 := isRoot_of_reflL_descent 10 v_l10_126bar [6, 9, 12, 18, 15, 10, 9, 7, 5, 3]
    (by decide) steps_l10_126bar 9 l10_126bar_desc_check
  have hs10 : (fun u k => s10 k u) = (fun u k => sE 10 k u) := by
    funext u k; exact s10_eq_sE10 k u
  have hd_conj : ([4, 3, 1, 2, 0, 3, 2, 4, 3, 1] : List (Fin 5)).foldl
      (fun w k => d5WeightRefl k w) ![0, 0, 0, 0, -2] = ![0, 2, 0, 0, 0] := by decide +kernel
  have he9_20 : d5Norm4 ![0, 2, 0, 0, 0] = 20 ∧ d5Norm4 ![0, 0, 0, 0, 2] = 20 ∧
      d5Norm4 ![0, 0, 0, 0, -2] = 20 := by decide +kernel
  have he9_bnd : ∀ v : Fin 9 → ℤ, nrm9 v ≤ 2 →
      d5Norm4 (d5Labels9 v) ≤ 8 ∧ d5Labels9 v ≠ ![0, 2, 0, 0, 0] ∧
      d5Labels9 v ≠ ![0, 0, 0, 0, 2] ∧ d5Labels9 v ≠ ![0, 0, 0, 0, -2] := by
    intro v hv
    have h4v := four_nrm9_eq v
    have hnn : 0 ≤ v3_2 (Physics.Stack.Nine.wOf v) ⬝ᵥ v3_2 (Physics.Stack.Nine.wOf v) := by
      simp only [dotProduct, Fin.sum_univ_three]
      nlinarith
    have hle8 : d5Norm4 (d5Labels9 v) ≤ 8 := by linarith
    refine ⟨hle8, ?_, ?_, ?_⟩ <;> intro heq <;> rw [heq] at hle8
    · rw [he9_20.1] at hle8; omega
    · rw [he9_20.2.1] at hle8; omega
    · rw [he9_20.2.2] at hle8; omega
  refine ⟨C10lit_eq_Ten, nrm10_s10, ?_, ?_, ?_, ?_,
    ⟨he9_20.1, he9_20.2.1, he9_20.2.2, he9_bnd⟩⟩
  · refine ⟨by decide +kernel, ?_, ?_, by decide +kernel, by decide +kernel, hd_conj⟩
    · rw [C10lit_eq_cartanE10]; exact h1.1
    · rw [hs10]; exact h1.2
  · refine ⟨by decide +kernel, ?_, ?_, by decide +kernel⟩
    · rw [C10lit_eq_cartanE10]; exact h2.1
    · rw [hs10]; exact h2.2
  · refine ⟨by decide +kernel, ?_, ?_, by decide +kernel, by decide +kernel⟩
    · rw [C10lit_eq_cartanE10]; exact h3.1
    · rw [hs10]; exact h3.2
  · refine ⟨by decide +kernel, ?_, ?_, by decide +kernel, by decide +kernel⟩
    · rw [C10lit_eq_cartanE10]; exact h4.1
    · rw [hs10]; exact h4.2

/-! ## §2 `E_8` `(10, 6)^2` `Z_4` Obstruction & `2`-Step Rank-3 `B2_u` (`CRY-406`, Read AL) -/

/-- The `12` roots of `A_3 = (1, 15)` (`e8.blind(5)`), pairing to `0` with `D_5 = nodes 0..4`. -/
def a3Roots12 : List (Fin 8 → ℤ) :=
  (rootList (k := 8) P8).filter fun r =>
    decide (pair8 r (Physics.E8.Roof.node 0) = 0 ∧ pair8 r (Physics.E8.Roof.node 1) = 0 ∧
      pair8 r (Physics.E8.Roof.node 2) = 0 ∧ pair8 r (Physics.E8.Roof.node 3) = 0 ∧ pair8 r (Physics.E8.Roof.node 4) = 0)

/-- Invariant Killing normalization `c_a = B(E_a, E_{-a}) = (-1)^{1 + sum a_i}` (`= (-1)^{1 + g_tri(a) + g_tri(-a)}`). -/
def cRoot8 (a : Fin 8 → ℤ) : ℤ :=
  if (∑ i : Fin 8, a i) % 2 = 0 then -1 else 1

theorem cRoot8_eq_tri (a : Fin 8 → ℤ) :
    cRoot8 a = if (g_tri a + g_tri (-a)) % 2 = 0 then -1 else 1 := by
  have hsum : ((g_tri a + g_tri (-a) : ℤ) : ZMod 2) = ((∑ i : Fin 8, a i : ℤ) : ZMod 2) := by
    simp only [g_tri, Pi.neg_apply, ← Finset.sum_add_distrib, Int.cast_sum, tri_add_tri_neg_zmod]
  have hiff : (∑ i : Fin 8, a i) % 2 = 0 ↔ (g_tri a + g_tri (-a)) % 2 = 0 := by
    have hz : ∀ z : ℤ, z % 2 = 0 ↔ (z : ZMod 2) = 0 := fun z => by
      have hm : (z : ZMod 2) = ((z % 2 : ℤ) : ZMod 2) := zmod2_eq_of_dvd_sub ⟨z / 2, by omega⟩
      rw [hm]
      rcases Int.emod_two_eq_zero_or_one z with h0 | h1
      · rw [h0]; simp
      · rw [h1]; simp
    rw [hz, hz, hsum]
  unfold cRoot8
  simp only [hiff]

/-- `SU(3)_c`-aligned colour sign (`+1` on colour `(1,0)`, `-1` on `(-1,1)` and `(0,-1)`). -/
def colFix (r : Fin 8 → ℤ) : ℤ :=
  if c1 r = 1 ∧ c2 r = 0 then 1 else -1

/-- Exact `2`-step Chevalley bracket coefficient `B(E_{r2}, [E_{h2}, [E_{h1}, E_{r1}]])`
when `h1 + r1` is a root (and `h1 != -r1`, `h2 != -(h1 + r1)`). -/
def twoStepCoeffRoot (h2 h1 r1 r2 : Fin 8 → ℤ) : ℤ :=
  if h2 + (h1 + r1) = -r2 then
    if h1 + r1 ∈ rootList (k := 8) P8 then
      epsTits h1 r1 * epsTits h2 (h1 + r1) * cRoot8 r2
    else 0
  else 0

private def twoStepCoeffKey (h2 h1 r1 r2 : Fin 8 → ℤ) : ℤ :=
  if h2 + (h1 + r1) = -r2 then
    if rootKey32 (h1 + r1) ∈ rootKeys240 then
      epsTits h1 r1 * epsTits h2 (h1 + r1) * cRoot8 r2
    else 0
  else 0

private def uCopy3 (i : Fin 3) : List (Fin 8 → ℤ) :=
  (copyAt i.castSucc).filter (isSpecies 4)

private def ucCopy3 (j : Fin 3) : List (Fin 8 → ℤ) :=
  (copyAt j.castSucc).filter (isSpecies 5)

private def nuCopy3 (i : Fin 3) : List (Fin 8 → ℤ) :=
  (copyAt i.castSucc).filter (isSpecies 0)

private def nucCopy3 (j : Fin 3) : List (Fin 8 → ℤ) :=
  (copyAt j.castSucc).filter (isSpecies 1)

def twoStepChevalleyU : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j =>
    ((uCopy3 i).map fun r1 =>
      ((ucCopy3 j).map fun r2 =>
        (hNeutralU.map fun h =>
          (a3Roots12.map fun a =>
            colFix r1 * (twoStepCoeffRoot h a r1 r2 + twoStepCoeffRoot a h r1 r2)).sum).sum).sum).sum

def twoStepChevalleyNu : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j =>
    ((nuCopy3 i).map fun r1 =>
      ((nucCopy3 j).map fun r2 =>
        (hNeutralU.map fun h =>
          (a3Roots12.map fun a =>
            twoStepCoeffRoot h a r1 r2 + twoStepCoeffRoot a h r1 r2).sum).sum).sum).sum

private def twoStepChevalleyU_fast : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j =>
    ((uCopy3 i).map fun r1 =>
      ((ucCopy3 j).map fun r2 =>
        (hNeutralU.map fun h =>
          (a3Roots12.map fun a =>
            colFix r1 * (twoStepCoeffKey h a r1 r2 + twoStepCoeffKey a h r1 r2)).sum).sum).sum).sum

private def twoStepChevalleyNu_fast : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j =>
    ((nuCopy3 i).map fun r1 =>
      ((nucCopy3 j).map fun r2 =>
        (hNeutralU.map fun h =>
          (a3Roots12.map fun a =>
            twoStepCoeffKey h a r1 r2 + twoStepCoeffKey a h r1 r2).sum).sum).sum).sum

def B2_u : Matrix (Fin 3) (Fin 3) ℤ := ![![3, 6, -6], ![6, 9, -6], ![-6, -6, 3]]
def B2_nu : Matrix (Fin 3) (Fin 3) ℤ := ![![-1, -2, 2], ![-2, -3, 2], ![2, 2, -1]]

private lemma twoStepCoeffKey_eq_root {h2 h1 r1 r2 : Fin 8 → ℤ}
    (hh1 : h1 ∈ rootList (k := 8) P8) (hr1 : r1 ∈ rootList (k := 8) P8) :
    twoStepCoeffKey h2 h1 r1 r2 = twoStepCoeffRoot h2 h1 r1 r2 := by
  have hb1 := rootList_bounds h1 hh1
  have hbr1 := rootList_bounds r1 hr1
  have hbd : ∀ m, -16 ≤ (h1 + r1) m ∧ (h1 + r1) m < 16 := fun m => by
    have := hb1 m; have := hbr1 m; simp; omega
  simp only [twoStepCoeffKey, twoStepCoeffRoot, mem_rootList_iff_key hbd]

private lemma copyAt_mem_rootList (i : Fin 4) {r : Fin 8 → ℤ} (hr : r ∈ copyAt i) :
    r ∈ rootList (k := 8) P8 := by
  fin_cases i <;>
    · dsimp [copyAt, copy1, copy2, copy3, copy4, copyRoots] at hr
      exact (List.mem_filter.mp hr).1

private lemma hNeutralU_mem_rootList {h : Fin 8 → ℤ} (hh : h ∈ hNeutralU) :
    h ∈ rootList (k := 8) P8 := by
  dsimp [hNeutralU, tens60] at hh
  exact (List.mem_filter.mp (List.mem_filter.mp hh).1).1

private lemma a3Roots12_mem_rootList {a : Fin 8 → ℤ} (ha : a ∈ a3Roots12) :
    a ∈ rootList (k := 8) P8 := by
  dsimp [a3Roots12] at ha
  exact (List.mem_filter.mp ha).1

private lemma twoStepChevalleyU_eq_fast : twoStepChevalleyU_fast = twoStepChevalleyU := by
  ext i j
  simp only [twoStepChevalleyU_fast, twoStepChevalleyU, Matrix.of_apply]
  congr 1; refine List.map_congr_left fun r1 hr1 => ?_
  have hr1_mem : r1 ∈ rootList (k := 8) P8 := copyAt_mem_rootList i.castSucc (List.mem_filter.mp hr1).1
  congr 1; refine List.map_congr_left fun r2 _ => ?_
  congr 1; refine List.map_congr_left fun h hh => ?_
  have hh_mem := hNeutralU_mem_rootList hh
  congr 1; refine List.map_congr_left fun a ha => ?_
  have ha_mem := a3Roots12_mem_rootList ha
  rw [twoStepCoeffKey_eq_root ha_mem hr1_mem, twoStepCoeffKey_eq_root hh_mem hr1_mem]

private lemma twoStepChevalleyNu_eq_fast : twoStepChevalleyNu_fast = twoStepChevalleyNu := by
  ext i j
  simp only [twoStepChevalleyNu_fast, twoStepChevalleyNu, Matrix.of_apply]
  congr 1; refine List.map_congr_left fun r1 hr1 => ?_
  have hr1_mem : r1 ∈ rootList (k := 8) P8 := copyAt_mem_rootList i.castSucc (List.mem_filter.mp hr1).1
  congr 1; refine List.map_congr_left fun r2 _ => ?_
  congr 1; refine List.map_congr_left fun h hh => ?_
  have hh_mem := hNeutralU_mem_rootList hh
  congr 1; refine List.map_congr_left fun a ha => ?_
  have ha_mem := a3Roots12_mem_rootList ha
  rw [twoStepCoeffKey_eq_root ha_mem hr1_mem, twoStepCoeffKey_eq_root hh_mem hr1_mem]

/-- **Theorem 2 (`E8_TwoStep_PathObstruction_And_Rank3_SymmetryBreaking`, `CRY-406`, Read AL, `shape, not a result`):**
1. Exact `Z_4` coset obstruction for `(10, 6) x (10, 6)`: for all `r1, r2 ∈ matter64` and
   `h1, h2 ∈ tens60`, `r1 + r2 + h1 + h2 ≠ 0` (`1 + 1 + 2 + 2 ≡ 2 ≢ 0 (mod 4)`).
2. Exact `2`-step Chevalley bracket sum over `(10, 6)_{neutral} x (1, 15)_{A_3}` equals `B2_u`
   (`(2 : ℤ) • B2_u = twoStepChevalleyU`, `(2 : ℤ) • B2_nu = twoStepChevalleyNu`), where
   `B2_u = ![![3, 6, -6], ![6, 9, -6], ![-6, -6, 3]]` satisfies `B2_uᵀ = B2_u`, `B2_u.det = -27 ≠ 0`
   (rank `3`), and `B2_u 0 0 = 3 ≠ 0` (nonzero diagonal breaking `(0, M, M)`). -/
theorem E8_TwoStep_PathObstruction_And_Rank3_SymmetryBreaking :
    (∀ r1 ∈ matter64, ∀ r2 ∈ matter64, ∀ h1 ∈ tens60, ∀ h2 ∈ tens60,
      r1 + r2 + h1 + h2 ≠ 0) ∧
    a3Roots12.length = 12 ∧
    (2 : ℤ) • B2_u = twoStepChevalleyU ∧
    (2 : ℤ) • B2_nu = twoStepChevalleyNu ∧
    B2_u = (-3 : ℤ) • B2_nu ∧
    B2_uᵀ = B2_u ∧ B2_u.det = -27 ∧ B2_u.det ≠ 0 ∧
    (B2_u.map (Int.cast : ℤ → ℚ)).det ≠ 0 ∧
    (B2_u 0 0 ≠ 0 ∧ ∀ i : Fin 3, B2_u i i ≠ 0) := by
  have hm_mod : ∀ r ∈ matter64, r 5 % 4 = 1 := by decide +kernel
  have ht_mod : ∀ h ∈ tens60, h 5 % 4 = 2 := by decide +kernel
  have hobs : ∀ r1 ∈ matter64, ∀ r2 ∈ matter64, ∀ h1 ∈ tens60, ∀ h2 ∈ tens60,
      r1 + r2 + h1 + h2 ≠ 0 := by
    intro r1 hr1 r2 hr2 h1 hh1 h2 hh2 heq
    have hc := congrFun heq 5
    simp only [Pi.add_apply, Pi.zero_apply] at hc
    have h1m := hm_mod r1 hr1
    have h2m := hm_mod r2 hr2
    have h3t := ht_mod h1 hh1
    have h4t := ht_mod h2 hh2
    omega
  have ha3 : a3Roots12.length = 12 := by decide +kernel
  have hu_fast : (2 : ℤ) • B2_u = twoStepChevalleyU_fast := by decide +kernel
  have hnu_fast : (2 : ℤ) • B2_nu = twoStepChevalleyNu_fast := by decide +kernel
  have hu : (2 : ℤ) • B2_u = twoStepChevalleyU := by rw [hu_fast, twoStepChevalleyU_eq_fast]
  have hnu : (2 : ℤ) • B2_nu = twoStepChevalleyNu := by rw [hnu_fast, twoStepChevalleyNu_eq_fast]
  have hdetZ : B2_u.det = -27 := by decide
  have hdetQ : (B2_u.map (Int.cast : ℤ → ℚ)).det ≠ 0 := by
    rw [← Int.cast_det, hdetZ]; norm_num
  exact ⟨hobs, ha3, hu, hnu, by decide, by decide, hdetZ, by decide, hdetQ,
    ⟨by decide, by decide⟩⟩

/-! ## §3 `v[5]` Mirror Partition & `L_{240}` Brillouin-Zone Corners (`CRY-406`, Read AL) -/

/-- Exact cosine factor `cos((pi / 2) * (b0*u_0 + b1*u_1 + b2*u_2))` on `u = v3_2 r = 2 * v_3(r)`. -/
def cornerCos (b0 b1 b2 : Bool) (u : Fin 3 → ℤ) : ℤ :=
  let m := ((if b0 then u 0 else 0) + (if b1 then u 1 else 0) + (if b2 then u 2 else 0)) % 4
  if m = 0 then 1 else if m = 2 then -1 else 0

def L240_cornerZ (b0 b1 b2 : Bool) : ℤ :=
  ((rootList (k := 8) P8).map fun r => 1 - cornerCos b0 b1 b2 (v3_2 r)).sum

def L240_corner (b0 b1 b2 : Bool) : ℚ :=
  (1 / 240 : ℚ) * ((rootList (k := 8) P8).map fun r => (1 : ℚ) - (cornerCos b0 b1 b2 (v3_2 r) : ℚ)).sum

private lemma L240_corner_eq_div (b0 b1 b2 : Bool) :
    L240_corner b0 b1 b2 = (L240_cornerZ b0 b1 b2 : ℚ) / 240 := by
  unfold L240_corner L240_cornerZ
  have hsum : ((rootList (k := 8) P8).map fun r => (1 : ℚ) - (cornerCos b0 b1 b2 (v3_2 r) : ℚ)).sum =
      (((rootList (k := 8) P8).map fun r => 1 - cornerCos b0 b1 b2 (v3_2 r)).sum : ℚ) := by
    induction (rootList (k := 8) P8) with
    | nil => simp
    | cons x xs ih =>
        simp only [List.map_cons, List.sum_cons, Int.cast_add, Int.cast_sub, Int.cast_one, ih]
  rw [hsum]; ring

/-- **Theorem 3 (`E8_V5_Partition_And_L240_DoublerCorners`, `CRY-406`, Read AL, `shape, not a result`):**
1. Clean-crystal `v[5]` partition: `+1` on `copy1..copy3`, `-3` on `copy4`, and opposite signs on `-copy1..-copy4`.
2. Exact `L = 1` `240`-root `A_3^*` Wilson Laplacian at all `8` Brillouin-zone corners `{0, pi}^3`:
   `0` at `(0,0,0)`, `23/30` at the `3` `1`-pi corners, `14/15` at the `3` `2`-pi corners, and `31/30` at `(pi,pi,pi)` (`> 0` on all `7` doublers). -/
theorem E8_V5_Partition_And_L240_DoublerCorners :
    (∀ r ∈ copy1 ++ copy2 ++ copy3, r 5 = 1) ∧
    (∀ r ∈ copy4, r 5 = -3) ∧
    (∀ r ∈ (copy1 ++ copy2 ++ copy3).map Neg.neg, r 5 = -1) ∧
    (∀ r ∈ copy4.map Neg.neg, r 5 = 3) ∧
    L240_corner false false false = 0 ∧
    L240_corner true false false = 23 / 30 ∧
    L240_corner false true false = 23 / 30 ∧
    L240_corner false false true = 23 / 30 ∧
    L240_corner true true false = 14 / 15 ∧
    L240_corner true false true = 14 / 15 ∧
    L240_corner false true true = 14 / 15 ∧
    L240_corner true true true = 31 / 30 ∧
    (∀ b0 b1 b2 : Bool, (b0 || b1 || b2) = true → 0 < L240_corner b0 b1 b2) := by
  have hv1 : ∀ r ∈ copy1 ++ copy2 ++ copy3, r 5 = 1 := by decide +kernel
  have hv4 : ∀ r ∈ copy4, r 5 = -3 := by decide +kernel
  have hvn1 : ∀ r ∈ (copy1 ++ copy2 ++ copy3).map Neg.neg, r 5 = -1 := by decide +kernel
  have hvn4 : ∀ r ∈ copy4.map Neg.neg, r 5 = 3 := by decide +kernel
  have hz000 : L240_cornerZ false false false = 0 := by decide +kernel
  have hz100 : L240_cornerZ true false false = 184 := by decide +kernel
  have hz010 : L240_cornerZ false true false = 184 := by decide +kernel
  have hz001 : L240_cornerZ false false true = 184 := by decide +kernel
  have hz110 : L240_cornerZ true true false = 224 := by decide +kernel
  have hz101 : L240_cornerZ true false true = 224 := by decide +kernel
  have hz011 : L240_cornerZ false true true = 224 := by decide +kernel
  have hz111 : L240_cornerZ true true true = 248 := by decide +kernel
  have hc000 : L240_corner false false false = 0 := by rw [L240_corner_eq_div, hz000]; norm_num
  have hc100 : L240_corner true false false = 23 / 30 := by rw [L240_corner_eq_div, hz100]; norm_num
  have hc010 : L240_corner false true false = 23 / 30 := by rw [L240_corner_eq_div, hz010]; norm_num
  have hc001 : L240_corner false false true = 23 / 30 := by rw [L240_corner_eq_div, hz001]; norm_num
  have hc110 : L240_corner true true false = 14 / 15 := by rw [L240_corner_eq_div, hz110]; norm_num
  have hc101 : L240_corner true false true = 14 / 15 := by rw [L240_corner_eq_div, hz101]; norm_num
  have hc011 : L240_corner false true true = 14 / 15 := by rw [L240_corner_eq_div, hz011]; norm_num
  have hc111 : L240_corner true true true = 31 / 30 := by rw [L240_corner_eq_div, hz111]; norm_num
  refine ⟨hv1, hv4, hvn1, hvn4, hc000, hc100, hc010, hc001, hc110, hc101, hc011, hc111, ?_⟩
  intro b0 b1 b2 hb
  cases b0 <;> cases b1 <;> cases b2 <;> simp at hb
  all_goals norm_num [hc100, hc010, hc001, hc110, hc101, hc011, hc111]

/-! ## §4 `E_8..E_{13}` Determinants, Lorentzian Congruence, Gravity-Line Cuts, and `E_{12}` `E_8^perp` (`CRY-407`, Read AM) -/

private def permTailFun (n : ℕ) (i : Fin n) : Fin n :=
  if _ : i.val < 8 then i
  else if _ : i.val = 8 then ⟨n - 1, by omega⟩
  else ⟨n + 7 - i.val, by omega⟩

private lemma permTailFun_invol (n : ℕ) (i : Fin n) :
    permTailFun n (permTailFun n i) = i := by
  unfold permTailFun
  by_cases h1 : i.val < 8
  · simp [h1]
  · by_cases h2 : i.val = 8
    · by_cases h9 : n = 9
      · subst h9; simp [h2, Fin.ext_iff]
      · have hn10 : 10 ≤ n := by omega
        have ha : ¬ n - 1 < 8 := by omega
        have hb : n - 1 ≠ 8 := by omega
        simp [h2, ha, hb, Fin.ext_iff]; omega
    · have hn10 : 10 ≤ n := by omega
      by_cases hlast : i.val = n - 1
      · have hb : n + 7 - i.val = 8 := by omega
        simp [h1, h2, hb, Fin.ext_iff]; omega
      · have ha : ¬ n + 7 - i.val < 8 := by omega
        have hb : n + 7 - i.val ≠ 8 := by omega
        simp [h1, h2, ha, hb, Fin.ext_iff]; omega

/-- Involution permutation fixing `0..7` and reversing `8..n-1` (`id` for `n ≤ 9`). -/
def permEn (n : ℕ) : Equiv.Perm (Fin n) where
  toFun := permTailFun n
  invFun := permTailFun n
  left_inv := permTailFun_invol n
  right_inv := permTailFun_invol n

private lemma permEn_inv (n : ℕ) : (permEn n)⁻¹ = permEn n := rfl

def u8Entry (i j : Fin 8) : ℤ :=
  (![![1, 0, 1, 2, 2, 2, 2, 2],
     ![0, 1, 0, 3, 3, 3, 3, 3],
     ![0, 0, 2, 4, 4, 4, 4, 4],
     ![0, 0, 0, 6, 6, 6, 6, 6],
     ![0, 0, 0, 0, 5, 5, 5, 5],
     ![0, 0, 0, 0, 0, 4, 4, 4],
     ![0, 0, 0, 0, 0, 0, 3, 3],
     ![0, 0, 0, 0, 0, 0, 0, 2]] : Matrix (Fin 8) (Fin 8) ℤ) i j

/-- Cleared integer upper-triangular congruence matrix on `(cartanE n).submatrix (permEn n) (permEn n)`. -/
def uInt (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j =>
    if _ : j.val < i.val then 0
    else if hj8 : j.val < 8 then u8Entry ⟨i.val, by omega⟩ ⟨j.val, hj8⟩
    else if j.val + 1 < n then (if 8 ≤ i.val then (i.val : ℤ) - 7 else 0)
    else if n = 9 then (if hi8 : i.val < 8 then θ ⟨i.val, hi8⟩ else 1)
    else if hi8 : i.val < 8 then ((n : ℤ) - 8) * θ ⟨i.val, hi8⟩
    else (i.val : ℤ) - 7

def d8Int : Fin 8 → ℤ := ![2, 2, 6, 30, 20, 12, 6, 2]

def dInt (n : ℕ) (i : Fin n) : ℤ :=
  if hi8 : i.val < 8 then d8Int ⟨i.val, hi8⟩
  else if n = 9 then 0
  else if i.val + 1 < n then ((i.val : ℤ) - 7) * ((i.val : ℤ) - 6)
  else -((n : ℤ) - 9) * ((n : ℤ) - 8)

def dRat (n : ℕ) (i : Fin n) : ℚ :=
  (dInt n i : ℚ) / ((uInt n i i : ℤ) : ℚ) ^ 2

noncomputable def bCongRat (n : ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  (permEn n).permMatrix ℚ *
    ((uInt n).map (Int.cast : ℤ → ℚ) * Matrix.diagonal (fun j => ((uInt n j j : ℤ) : ℚ)⁻¹))

private lemma uInt_isUpper (n : ℕ) : (uInt n).IsUpperTriangular := by
  intro i j hij
  have hlt : j.val < i.val := hij
  unfold uInt
  simp only [Matrix.of_apply, hlt, ↓reduceDIte]

private lemma uInt_diag_pos (n : ℕ) (i : Fin n) : 0 < uInt n i i := by
  have hn : ¬ i.val < i.val := lt_irrefl _
  have hu8 : ∀ k : Fin 8, 0 < u8Entry k k := by decide
  simp only [uInt, Matrix.of_apply, hn, ↓reduceDIte]
  by_cases hi8 : i.val < 8
  · simp only [hi8, ↓reduceDIte]
    exact hu8 ⟨i.val, hi8⟩
  · simp only [hi8, ↓reduceDIte]
    by_cases hj : i.val + 1 < n
    · simp only [hj, ↓reduceIte]
      split_ifs <;> omega
    · simp only [hj, ↓reduceIte]
      by_cases h9 : n = 9
      · simp only [h9, ↓reduceIte]
        norm_num
      · simp only [h9, ↓reduceIte]
        omega

private lemma intCast_matrix_mul {m p q : ℕ}
    (A : Matrix (Fin m) (Fin p) ℤ) (B : Matrix (Fin p) (Fin q) ℤ) :
    (A * B).map (Int.cast : ℤ → ℚ) = A.map (Int.cast : ℤ → ℚ) * B.map (Int.cast : ℤ → ℚ) := by
  ext i j
  simp [Matrix.mul_apply, Int.cast_sum, Int.cast_mul]

private lemma intCast_matrix_transpose {m p : ℕ} (A : Matrix (Fin m) (Fin p) ℤ) :
    Aᵀ.map (Int.cast : ℤ → ℚ) = (A.map (Int.cast : ℤ → ℚ))ᵀ := by
  ext i j; simp

private lemma intCast_matrix_neg {m p : ℕ} (A : Matrix (Fin m) (Fin p) ℤ) :
    (-A).map (Int.cast : ℤ → ℚ) = -(A.map (Int.cast : ℤ → ℚ)) := by
  ext i j; simp

private lemma intCast_matrix_sub {m p : ℕ} (A B : Matrix (Fin m) (Fin p) ℤ) :
    (A - B).map (Int.cast : ℤ → ℚ) = A.map (Int.cast : ℤ → ℚ) - B.map (Int.cast : ℤ → ℚ) := by
  ext i j; simp

private lemma intCast_matrix_smul {m p : ℕ} (c : ℤ) (A : Matrix (Fin m) (Fin p) ℤ) :
    (c • A).map (Int.cast : ℤ → ℚ) = (c : ℚ) • A.map (Int.cast : ℤ → ℚ) := by
  ext i j; simp

private lemma intCast_matrix_sum {ι : Type*} [Fintype ι] {m p : ℕ}
    (f : ι → Matrix (Fin m) (Fin p) ℤ) :
    (∑ s : ι, f s).map (Int.cast : ℤ → ℚ) = ∑ s : ι, (f s).map (Int.cast : ℤ → ℚ) := by
  ext i j; simp [Matrix.sum_apply, Int.cast_sum]

private lemma permMatrix_conj_eq_submatrix (n : ℕ) (R : Type*) [CommRing R]
    (M : Matrix (Fin n) (Fin n) R) :
    ((permEn n).permMatrix R)ᵀ * M * (permEn n).permMatrix R =
      M.submatrix (permEn n) (permEn n) := by
  rw [Matrix.transpose_permMatrix, permEn_inv]
  change (permEn n).toPEquiv.toMatrix * M * (permEn n).symm.toPEquiv.toMatrix = _
  rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv, Matrix.submatrix_submatrix,
    Equiv.symm_symm]
  rfl

private lemma en_congruence_cert (n : ℕ)
    (hcong : (uInt n)ᵀ * ((cartanE n).submatrix (permEn n) (permEn n)) * (uInt n) =
      Matrix.diagonal (dInt n)) :
    (bCongRat n).det ≠ 0 ∧
    (bCongRat n)ᵀ * (cartanE n).map (Int.cast : ℤ → ℚ) * (bCongRat n) = Matrix.diagonal (dRat n) := by
  let UQ : Matrix (Fin n) (Fin n) ℚ := (uInt n).map (Int.cast : ℤ → ℚ)
  let S : Matrix (Fin n) (Fin n) ℚ := Matrix.diagonal (fun j => ((uInt n j j : ℤ) : ℚ)⁻¹)
  let P : Matrix (Fin n) (Fin n) ℚ := (permEn n).permMatrix ℚ
  have hne : ∀ j : Fin n, ((uInt n j j : ℤ) : ℚ) ≠ 0 := fun j =>
    Int.cast_ne_zero.mpr (ne_of_gt (uInt_diag_pos n j))
  have hU_det : UQ.det = ∏ j : Fin n, ((uInt n j j : ℤ) : ℚ) := by
    have hut : UQ.IsUpperTriangular := fun i j hij => by
      simp [UQ, uInt_isUpper n hij]
    rw [Matrix.det_of_isUpperTriangular hut]
    rfl
  have hS_det : S.det = ∏ j : Fin n, ((uInt n j j : ℤ) : ℚ)⁻¹ := by
    simp [S, Matrix.det_diagonal]
  have hB_det : (bCongRat n).det = ((Equiv.Perm.sign (permEn n) : ℤ) : ℚ) := by
    change (P * (UQ * S)).det = _
    rw [Matrix.det_mul, Matrix.det_mul, hU_det, hS_det, ← Finset.prod_mul_distrib]
    have hp1 : (∏ x : Fin n, ((uInt n x x : ℤ) : ℚ) * ((uInt n x x : ℤ) : ℚ)⁻¹) = 1 :=
      Finset.prod_eq_one fun x _ => mul_inv_cancel₀ (hne x)
    rw [hp1, mul_one]
    simp [P, Matrix.det_permutation]
  have hdet_ne : (bCongRat n).det ≠ 0 := by
    rw [hB_det]
    rcases Int.units_eq_one_or (Equiv.Perm.sign (permEn n)) with hs | hs <;> simp [hs]
  have hcongQ : UQᵀ * ((cartanE n).map (Int.cast : ℤ → ℚ)).submatrix (permEn n) (permEn n) * UQ =
      Matrix.diagonal (fun j => (dInt n j : ℚ)) := by
    have hmap := congrArg (Matrix.map · (Int.cast : ℤ → ℚ)) hcong
    rw [intCast_matrix_mul, intCast_matrix_mul, intCast_matrix_transpose,
      ← Matrix.submatrix_map] at hmap
    refine hmap.trans ?_
    ext i j
    simp [Matrix.diagonal_apply]
  have hconj : Pᵀ * (cartanE n).map (Int.cast : ℤ → ℚ) * P =
      ((cartanE n).map (Int.cast : ℤ → ℚ)).submatrix (permEn n) (permEn n) :=
    permMatrix_conj_eq_submatrix n ℚ _
  have hB_cong : (bCongRat n)ᵀ * (cartanE n).map (Int.cast : ℤ → ℚ) * (bCongRat n) =
      Matrix.diagonal (dRat n) := by
    change (P * (UQ * S))ᵀ * (cartanE n).map Int.cast * (P * (UQ * S)) = _
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose]
    calc S * UQᵀ * Pᵀ * (cartanE n).map Int.cast * (P * (UQ * S))
        = S * (UQᵀ * (Pᵀ * (cartanE n).map Int.cast * P) * UQ) * S := by
            simp only [Matrix.mul_assoc]
      _ = S * Matrix.diagonal (fun j => (dInt n j : ℚ)) * S := by
            rw [hconj, hcongQ]
      _ = Matrix.diagonal (dRat n) := by
            simp only [S, Matrix.diagonal_mul_diagonal]
            congr 1; ext j; simp only [dRat]; ring
  exact ⟨hdet_ne, hB_cong⟩

private lemma en_det_of_cong (n : ℕ)
    (hcong : (uInt n)ᵀ * ((cartanE n).submatrix (permEn n) (permEn n)) * (uInt n) =
      Matrix.diagonal (dInt n))
    (hprod : (∏ i : Fin n, dInt n i) = (9 - (n : ℤ)) * (∏ i : Fin n, uInt n i i) ^ 2) :
    (cartanE n).det = 9 - (n : ℤ) := by
  have hd := congrArg Matrix.det hcong
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    Matrix.det_submatrix_equiv_self (permEn n) (cartanE n),
    Matrix.det_of_isUpperTriangular (uInt_isUpper n), Matrix.det_diagonal] at hd
  have hnz : (∏ i : Fin n, uInt n i i) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (Finset.prod_ne_zero_iff.mpr fun i _ => ne_of_gt (uInt_diag_pos n i))
  apply mul_left_cancel₀ hnz
  nlinarith

private lemma cert8_cong :
    (uInt 8)ᵀ * ((cartanE 8).submatrix (permEn 8) (permEn 8)) * (uInt 8) = Matrix.diagonal (dInt 8) := by
  decide +kernel
private lemma cert9_cong :
    (uInt 9)ᵀ * ((cartanE 9).submatrix (permEn 9) (permEn 9)) * (uInt 9) = Matrix.diagonal (dInt 9) := by
  decide +kernel
private lemma cert10_cong :
    (uInt 10)ᵀ * ((cartanE 10).submatrix (permEn 10) (permEn 10)) * (uInt 10) = Matrix.diagonal (dInt 10) := by
  decide +kernel
private lemma cert11_cong :
    (uInt 11)ᵀ * ((cartanE 11).submatrix (permEn 11) (permEn 11)) * (uInt 11) = Matrix.diagonal (dInt 11) := by
  decide +kernel
private lemma cert12_cong :
    (uInt 12)ᵀ * ((cartanE 12).submatrix (permEn 12) (permEn 12)) * (uInt 12) = Matrix.diagonal (dInt 12) := by
  decide +kernel
private lemma cert13_cong :
    (uInt 13)ᵀ * ((cartanE 13).submatrix (permEn 13) (permEn 13)) * (uInt 13) = Matrix.diagonal (dInt 13) := by
  decide +kernel

private lemma sig_filter_counts (n : ℕ) (hp : (Finset.univ.filter fun i : Fin n => 0 < dInt n i).card = n - 1)
    (hn : (Finset.univ.filter fun i : Fin n => dInt n i < 0).card = 1) :
    (Finset.univ.filter fun i : Fin n => 0 < dRat n i).card = n - 1 ∧
    (Finset.univ.filter fun i : Fin n => dRat n i < 0).card = 1 := by
  have hpos_iff : ∀ i : Fin n, 0 < dRat n i ↔ 0 < dInt n i := fun i => by
    have hsq : 0 < ((uInt n i i : ℤ) : ℚ) ^ 2 := by
      have : (0 : ℚ) < ((uInt n i i : ℤ) : ℚ) := Int.cast_pos.mpr (uInt_diag_pos n i)
      positivity
    simp only [dRat, div_pos_iff_of_pos_right hsq, Int.cast_pos]
  have hneg_iff : ∀ i : Fin n, dRat n i < 0 ↔ dInt n i < 0 := fun i => by
    have hsq : 0 < ((uInt n i i : ℤ) : ℚ) ^ 2 := by
      have : (0 : ℚ) < ((uInt n i i : ℤ) : ℚ) := Int.cast_pos.mpr (uInt_diag_pos n i)
      positivity
    simp only [dRat, div_neg_iff]
    constructor
    · rintro (⟨_, h2⟩ | ⟨h1, _⟩)
      · linarith
      · exact Int.cast_lt_zero.mp h1
    · intro h; right; exact ⟨Int.cast_lt_zero.mpr h, hsq⟩
  simp_rw [hpos_iff, hneg_iff]
  exact ⟨hp, hn⟩

-- Gravity-line index maps
def idxE11_E7 : Fin 7 → Fin 11 := ![0, 1, 2, 3, 4, 5, 6]
def idxE11_A3 : Fin 3 → Fin 11 := ![8, 9, 10]
def idxE12_E8 : Fin 8 → Fin 12 := ![0, 1, 2, 3, 4, 5, 6, 7]
def idxE12_A3 : Fin 3 → Fin 12 := ![9, 10, 11]
def idxE11_E6 : Fin 6 → Fin 11 := ![0, 1, 2, 3, 4, 5]
def idxE11_A4 : Fin 4 → Fin 11 := ![7, 8, 9, 10]
def idxE11_A10 : Fin 10 → Fin 11 := ![0, 2, 3, 4, 5, 6, 7, 8, 9, 10]

-- `E_{12}` `E_8^perp` and `w_time`
def delta9_12 : Fin 12 → ℤ := ![2, 3, 4, 6, 5, 4, 3, 2, 1, 0, 0, 0]
def e8PerpBasis : Fin 4 → (Fin 12 → ℤ) := ![delta9_12, eVec 12 9, eVec 12 10, eVec 12 11]
def e8PerpBasisLor : Fin 4 → (Fin 12 → ℤ) := ![eVec 12 9, eVec 12 10, eVec 12 11, delta9_12]
def G_E8perp : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of fun a b => pairE 12 (e8PerpBasis a) (e8PerpBasis b)
def G_E8perpLor : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of fun a b => pairE 12 (e8PerpBasisLor a) (e8PerpBasisLor b)
def w_time : Fin 12 → ℤ := 4 • delta9_12 + 3 • eVec 12 9 + 2 • eVec 12 10 + eVec 12 11

/-- **Theorem 4 (`E8_To_E13_CartanDet_Signature_And_GravityLineCuts`, `CRY-407`, Read AM + `E_{12}` `E_8^perp`, `shape, not a result`):**
1. Exact integer congruences proving `det(cartanE n) = 9 - n` (`+1, 0, -1, -2, -3, -4`) for `n = 8..13`
   and exact Lorentzian `(n - 1, 0, 1)` rational diagonal congruence for `n = 10, 11, 12, 13`.
2. Exact regular gravity-line cuts with zero cross-terms:
   `E_{11}` del `8 -> E_7 x A_3`, `E_{12}` del `9 -> E_8 x A_3`, `E_{11}` del `7 -> E_6 x A_4`,
   and `E_{11}` del `2 -> A_{10}`.
3. Inside `E_{12}`, `E_8^perp = span(delta_9, alpha_{10}, alpha_{11}, alpha_{12})` is orthogonal to
   all `8` nodes of `E_8`, has Gram matrix `![![0,-1,0,0], ![-1,2,-1,0], ![0,-1,2,-1], ![0,0,-1,2]]`
   and leading principal minors `(2, 3, 4, -3)` in `[alpha_{10}, alpha_{11}, alpha_{12}, delta_9]` order
   (exact `(3, 0, 1)` Lorentzian signature), and the unique `E_8 x A_3`-orthogonal vector
   `w_time = 4*delta_9 + 3*a_{10} + 2*a_{11} + a_{12}` satisfies `nrmE 12 w_time = -12 < 0`. -/
theorem E8_To_E13_CartanDet_Signature_And_GravityLineCuts :
    ((cartanE 8).det = 1 ∧ (cartanE 9).det = 0 ∧ (cartanE 10).det = -1 ∧
      (cartanE 11).det = -2 ∧ (cartanE 12).det = -3 ∧ (cartanE 13).det = -4) ∧
    (∀ n ∈ ([10, 11, 12, 13] : List ℕ),
      (bCongRat n).det ≠ 0 ∧
      (bCongRat n)ᵀ * (cartanE n).map (Int.cast : ℤ → ℚ) * (bCongRat n) = Matrix.diagonal (dRat n) ∧
      (Finset.univ.filter fun i : Fin n => 0 < dRat n i).card = n - 1 ∧
      (Finset.univ.filter fun i : Fin n => dRat n i < 0).card = 1) ∧
    ((cartanE 11).submatrix idxE11_E7 idxE11_E7 = CartanMatrix.E 7 ∧
      (cartanE 11).submatrix idxE11_A3 idxE11_A3 = CartanMatrix.A 3 ∧
      (cartanE 11).submatrix idxE11_E7 idxE11_A3 = 0) ∧
    ((cartanE 12).submatrix idxE12_E8 idxE12_E8 = CartanMatrix.E 8 ∧
      (cartanE 12).submatrix idxE12_A3 idxE12_A3 = CartanMatrix.A 3 ∧
      (cartanE 12).submatrix idxE12_E8 idxE12_A3 = 0) ∧
    ((cartanE 11).submatrix idxE11_E6 idxE11_E6 = CartanMatrix.E 6 ∧
      (cartanE 11).submatrix idxE11_A4 idxE11_A4 = CartanMatrix.A 4 ∧
      (cartanE 11).submatrix idxE11_E6 idxE11_A4 = 0) ∧
    ((cartanE 11).submatrix idxE11_A10 idxE11_A10 = CartanMatrix.A 10) ∧
    (∀ a : Fin 4, ∀ i : Fin 8, pairE 12 (e8PerpBasis a) (eVec 12 ⟨i.val, by omega⟩) = 0) ∧
    G_E8perp = ![![0, -1, 0, 0], ![-1, 2, -1, 0], ![0, -1, 2, -1], ![0, 0, -1, 2]] ∧
    ((G_E8perpLor.submatrix (Fin.castLE (by omega) : Fin 1 → Fin 4) (Fin.castLE (by omega))).det = 2 ∧
      (G_E8perpLor.submatrix (Fin.castLE (by omega) : Fin 2 → Fin 4) (Fin.castLE (by omega))).det = 3 ∧
      (G_E8perpLor.submatrix (Fin.castLE (by omega) : Fin 3 → Fin 4) (Fin.castLE (by omega))).det = 4 ∧
      G_E8perpLor.det = -3) ∧
    (w_time = ![8, 12, 16, 24, 20, 16, 12, 8, 4, 3, 2, 1] ∧
      (∀ i : Fin 12, i ≠ 8 → pairE 12 w_time (eVec 12 i) = 0) ∧
      pairE 12 w_time (eVec 12 8) = -3 ∧
      nrmE 12 w_time = -12 ∧
      ∀ c : Fin 4 → ℚ,
        (∀ j ∈ ([1, 2, 3] : List (Fin 4)),
          ∑ a : Fin 4, c a * ((G_E8perp a j : ℤ) : ℚ) = 0) →
        c = fun a => c 0 * (![1, 3/4, 1/2, 1/4] : Fin 4 → ℚ) a) := by
  have hd8 := en_det_of_cong 8 cert8_cong (by decide +kernel)
  have hd9 := en_det_of_cong 9 cert9_cong (by decide +kernel)
  have hd10 := en_det_of_cong 10 cert10_cong (by decide +kernel)
  have hd11 := en_det_of_cong 11 cert11_cong (by decide +kernel)
  have hd12 := en_det_of_cong 12 cert12_cong (by decide +kernel)
  have hd13 := en_det_of_cong 13 cert13_cong (by decide +kernel)
  have hs10 := en_congruence_cert 10 cert10_cong
  have hs11 := en_congruence_cert 11 cert11_cong
  have hs12 := en_congruence_cert 12 cert12_cong
  have hs13 := en_congruence_cert 13 cert13_cong
  have hf10 := sig_filter_counts 10 (by decide +kernel) (by decide +kernel)
  have hf11 := sig_filter_counts 11 (by decide +kernel) (by decide +kernel)
  have hf12 := sig_filter_counts 12 (by decide +kernel) (by decide +kernel)
  have hf13 := sig_filter_counts 13 (by decide +kernel) (by decide +kernel)
  have hsig_all : ∀ n ∈ ([10, 11, 12, 13] : List ℕ),
      (bCongRat n).det ≠ 0 ∧
      (bCongRat n)ᵀ * (cartanE n).map (Int.cast : ℤ → ℚ) * (bCongRat n) = Matrix.diagonal (dRat n) ∧
      (Finset.univ.filter fun i : Fin n => 0 < dRat n i).card = n - 1 ∧
      (Finset.univ.filter fun i : Fin n => dRat n i < 0).card = 1 := by
    intro n hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl
    · exact ⟨hs10.1, hs10.2, hf10.1, hf10.2⟩
    · exact ⟨hs11.1, hs11.2, hf11.1, hf11.2⟩
    · exact ⟨hs12.1, hs12.2, hf12.1, hf12.2⟩
    · exact ⟨hs13.1, hs13.2, hf13.1, hf13.2⟩
  have hcut11_4d : (cartanE 11).submatrix idxE11_E7 idxE11_E7 = CartanMatrix.E 7 ∧
      (cartanE 11).submatrix idxE11_A3 idxE11_A3 = CartanMatrix.A 3 ∧
      (cartanE 11).submatrix idxE11_E7 idxE11_A3 = 0 :=
    ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  have hcut12_4d : (cartanE 12).submatrix idxE12_E8 idxE12_E8 = CartanMatrix.E 8 ∧
      (cartanE 12).submatrix idxE12_A3 idxE12_A3 = CartanMatrix.A 3 ∧
      (cartanE 12).submatrix idxE12_E8 idxE12_A3 = 0 :=
    ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  have hcut11_5d : (cartanE 11).submatrix idxE11_E6 idxE11_E6 = CartanMatrix.E 6 ∧
      (cartanE 11).submatrix idxE11_A4 idxE11_A4 = CartanMatrix.A 4 ∧
      (cartanE 11).submatrix idxE11_E6 idxE11_A4 = 0 :=
    ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  have hcut11_11d : (cartanE 11).submatrix idxE11_A10 idxE11_A10 = CartanMatrix.A 10 := by
    decide +kernel
  have hGperp_lit : G_E8perp = ![![0, -1, 0, 0], ![-1, 2, -1, 0], ![0, -1, 2, -1], ![0, 0, -1, 2]] := by
    ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
  have hminors :
      (G_E8perpLor.submatrix (Fin.castLE (by omega) : Fin 1 → Fin 4) (Fin.castLE (by omega))).det = 2 ∧
      (G_E8perpLor.submatrix (Fin.castLE (by omega) : Fin 2 → Fin 4) (Fin.castLE (by omega))).det = 3 ∧
      (G_E8perpLor.submatrix (Fin.castLE (by omega) : Fin 3 → Fin 4) (Fin.castLE (by omega))).det = 4 ∧
      G_E8perpLor.det = -3 :=
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  have hw_uniq : ∀ c : Fin 4 → ℚ,
      (∀ j ∈ ([1, 2, 3] : List (Fin 4)), ∑ a : Fin 4, c a * ((G_E8perp a j : ℤ) : ℚ) = 0) →
      c = fun a => c 0 * (![1, 3/4, 1/2, 1/4] : Fin 4 → ℚ) a := by
    intro c hc
    have h1 := hc 1 (by simp)
    have h2 := hc 2 (by simp)
    have h3 := hc 3 (by simp)
    have hg1 : G_E8perp 0 1 = -1 ∧ G_E8perp 1 1 = 2 ∧ G_E8perp 2 1 = -1 ∧ G_E8perp 3 1 = 0 := by decide
    have hg2 : G_E8perp 0 2 = 0 ∧ G_E8perp 1 2 = -1 ∧ G_E8perp 2 2 = 2 ∧ G_E8perp 3 2 = -1 := by decide
    have hg3 : G_E8perp 0 3 = 0 ∧ G_E8perp 1 3 = 0 ∧ G_E8perp 2 3 = -1 ∧ G_E8perp 3 3 = 2 := by decide
    simp only [Fin.sum_univ_four] at h1 h2 h3
    rw [hg1.1, hg1.2.1, hg1.2.2.1, hg1.2.2.2] at h1
    rw [hg2.1, hg2.2.1, hg2.2.2.1, hg2.2.2.2] at h2
    rw [hg3.1, hg3.2.1, hg3.2.2.1, hg3.2.2.2] at h3
    norm_num at h1 h2 h3
    ext a
    fin_cases a
    · change c 0 = c 0 * 1; linarith
    · change c 1 = c 0 * (3 / 4); linarith
    · change c 2 = c 0 * (1 / 2); linarith
    · change c 3 = c 0 * (1 / 4); linarith
  exact ⟨⟨hd8, hd9, hd10, hd11, hd12, hd13⟩, hsig_all, hcut11_4d, hcut12_4d, hcut11_5d,
    hcut11_11d, by decide +kernel, hGperp_lit, hminors,
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, hw_uniq⟩⟩

/-! ## §5 `E_{11}` Dual-Graviton Root Bridges `rho11` and `v_1_15` (`CRY-407`, Read AM) -/

def rho11 : Fin 11 → ℤ := ![1, 3, 3, 5, 4, 3, 2, 1, 0, 0, 0]
def v_1_15 : Fin 11 → ℤ := ![4, 6, 8, 12, 10, 8, 6, 4, 2, 1, 0]

def steps_rho11 : List (Fin 11) :=
  [1, 3, 2, 4, 3, 1, 5, 4, 3, 2, 0, 6, 5, 4, 3, 1, 2, 3, 4, 5, 6]

def a10LowLabels11 (v : Fin 11 → ℤ) : Fin 10 → ℤ :=
  fun k => -pairE 11 v (eVec 11 (idxE11_A10 k))

def e7LowLabels11 (v : Fin 11 → ℤ) : Fin 7 → ℤ :=
  fun k => -pairE 11 v (eVec 11 (idxE11_E7 k))

def a3LowLabels11 (v : Fin 11 → ℤ) : Fin 3 → ℤ :=
  fun k => -pairE 11 v (eVec 11 (idxE11_A3 k))

private lemma rho11_desc_check :
    steps_rho11.foldl (fun l k => reflL (cartanE 11) k l) [1, 3, 3, 5, 4, 3, 2, 1, 0, 0, 0] =
      unitL 11 7 := by decide +kernel

/-- **Theorem 5 (`E11_DualGraviton_RootBridges_RHO_And_TwoTheta`, `CRY-407`, Read AM, `shape, not a result`):**
1. `rho11 = ![1, 3, 3, 5, 4, 3, 2, 1, 0, 0, 0]` (`e8.RHO + (0, 0, 0)`) satisfies `nrmE 11 rho11 = 2`,
   descends in `21` simple Weyl reflections to `alpha_8` (`eVec 11 7`), proving `IsRoot (cartanE 11) rho11`,
   and has exact `A_{10}` lowest-weight labels `![1, 0, 0, 0, 0, 0, 0, 1, 0, 0]`.
2. `v_1_15 = ![4, 6, 8, 12, 10, 8, 6, 4, 2, 1, 0]` (`2 * θ` on `0..7` + `(2, 1, 0)`) satisfies
   `nrmE 11 v_1_15 = -2`, `E_7` lowest-weight labels `![0, 0, 0, 0, 0, 0, 0]`, and `A_3` labels `![1, 0, 1]`. -/
theorem E11_DualGraviton_RootBridges_RHO_And_TwoTheta :
    (∀ i : Fin 8, rho11 ⟨i.val, by omega⟩ = (![1, 3, 3, 5, 4, 3, 2, 1] : Fin 8 → ℤ) i) ∧
    nrmE 11 rho11 = 2 ∧
    IsRoot (cartanE 11) rho11 ∧
    steps_rho11.foldl (fun u k => sE 11 k u) rho11 = eVec 11 7 ∧
    a10LowLabels11 rho11 = ![1, 0, 0, 0, 0, 0, 0, 1, 0, 0] ∧
    (∀ i : Fin 8, v_1_15 ⟨i.val, by omega⟩ = 2 * θ i) ∧
    nrmE 11 v_1_15 = -2 ∧
    e7LowLabels11 v_1_15 = ![0, 0, 0, 0, 0, 0, 0] ∧
    a3LowLabels11 v_1_15 = ![1, 0, 1] := by
  have hr := isRoot_of_reflL_descent 11 rho11 [1, 3, 3, 5, 4, 3, 2, 1, 0, 0, 0]
    (by decide) steps_rho11 7 rho11_desc_check
  exact ⟨by decide, by decide +kernel, hr.1, hr.2, by decide +kernel,
    by decide, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-! ## §6 `D`-Dimensional Trace-Reversal Uniqueness `r_split = 2 ↔ D = 4` (`CRY-407`, Read AM) -/

def h00 (D : ℚ) : ℚ := 1 - (1 / (D - 2)) * (-1) * (-1)
def hsp (D : ℚ) : ℚ := 0 - (1 / (D - 2)) * 1 * (-1)
def rSplit (D : ℚ) : ℚ := (h00 D + hsp D) / h00 D

/-- **Theorem 6 (`Dim_TraceReversal_Unique_D4_RSplit2`, `CRY-407`, Read AM, `shape, not a result`):**
Under `D`-dimensional Minkowski trace-reversal of static `hbar_{00} = 1, hbar_{0i} = hbar_{ij} = 0`:
`h00 D = (D - 3) / (D - 2)`, `hsp D = 1 / (D - 2)`, `hsp D / h00 D = 1 / (D - 3)`, and
`rSplit D = (D - 2) / (D - 3)`, with `rSplit D = 2 ↔ D = 4` (and `hsp D / h00 D = 1 ↔ D = 4`). -/
theorem Dim_TraceReversal_Unique_D4_RSplit2 :
    (∀ D : ℚ, D ≠ 2 → h00 D = (D - 3) / (D - 2) ∧ hsp D = 1 / (D - 2)) ∧
    (∀ D : ℚ, D ≠ 2 → D ≠ 3 →
      hsp D / h00 D = 1 / (D - 3) ∧
      rSplit D = (D - 2) / (D - 3) ∧
      (hsp D / h00 D = 1 ↔ D = 4) ∧
      (rSplit D = 2 ↔ D = 4)) ∧
    (∀ D : ℕ, 4 ≤ D →
      rSplit (D : ℚ) = ((D : ℚ) - 2) / ((D : ℚ) - 3) ∧
      (rSplit (D : ℚ) = 2 ↔ D = 4)) ∧
    (h00 3 = 0 ∧ hsp 3 = 1 ∧
      h00 4 = 1 / 2 ∧ hsp 4 = 1 / 2 ∧ rSplit 4 = 2 ∧
      rSplit 5 = 3 / 2 ∧ rSplit 11 = 9 / 8) := by
  have h1 : ∀ D : ℚ, D ≠ 2 → h00 D = (D - 3) / (D - 2) ∧ hsp D = 1 / (D - 2) := by
    intro D hD2
    have hsub : D - 2 ≠ 0 := sub_ne_zero.mpr hD2
    constructor
    · unfold h00; field_simp [hsub]; ring
    · unfold hsp; field_simp [hsub]; ring
  have h2 : ∀ D : ℚ, D ≠ 2 → D ≠ 3 →
      hsp D / h00 D = 1 / (D - 3) ∧ rSplit D = (D - 2) / (D - 3) ∧
      (hsp D / h00 D = 1 ↔ D = 4) ∧ (rSplit D = 2 ↔ D = 4) := by
    intro D hD2 hD3
    obtain ⟨hh0, hhs⟩ := h1 D hD2
    have hsub2 : D - 2 ≠ 0 := sub_ne_zero.mpr hD2
    have hsub3 : D - 3 ≠ 0 := sub_ne_zero.mpr hD3
    have hrat : hsp D / h00 D = 1 / (D - 3) := by
      rw [hhs, hh0]; field_simp [hsub2, hsub3]
    have hrs : rSplit D = (D - 2) / (D - 3) := by
      unfold rSplit; rw [hh0, hhs]; field_simp [hsub2, hsub3]; ring
    refine ⟨hrat, hrs, ?_, ?_⟩
    · rw [hrat]
      constructor
      · intro heq; field_simp [hsub3] at heq; linarith
      · rintro rfl; norm_num
    · rw [hrs]
      constructor
      · intro heq; field_simp [hsub3] at heq; linarith
      · rintro rfl; norm_num
  have h3 : ∀ D : ℕ, 4 ≤ D →
      rSplit (D : ℚ) = ((D : ℚ) - 2) / ((D : ℚ) - 3) ∧ (rSplit (D : ℚ) = 2 ↔ D = 4) := by
    intro D hD
    have hD2 : (D : ℚ) ≠ 2 := by exact_mod_cast (by omega : D ≠ 2)
    have hD3 : (D : ℚ) ≠ 3 := by exact_mod_cast (by omega : D ≠ 3)
    obtain ⟨_, hrs, _, hiff⟩ := h2 (D : ℚ) hD2 hD3
    refine ⟨hrs, hiff.trans ?_⟩
    exact_mod_cast Iff.rfl
  have htab : h00 3 = 0 ∧ hsp 3 = 1 ∧ h00 4 = 1 / 2 ∧ hsp 4 = 1 / 2 ∧ rSplit 4 = 2 ∧
      rSplit 5 = 3 / 2 ∧ rSplit 11 = 9 / 8 := by
    norm_num [h00, hsp, rSplit]
  exact ⟨h1, h2, h3, htab⟩

/-! ## §7 `curl_{A_3}` Minimal Polynomial & `delta_9` Parity `SO(1,3)` Involution (`CRY-407` + `E_{12}`/`E_{13}`) -/

/-- Rational basis isomorphism `(Fin 5 → ℚ) ≃ Sym_0(ℚ^3)`:
`(E_{00}-E_{11}, E_{01}+E_{10}, E_{02}+E_{20}, E_{12}+E_{21}, -E_{00}-E_{11}+2 E_{22})`. -/
def sym0Of (v : Fin 5 → ℚ) : Matrix (Fin 3) (Fin 3) ℚ :=
  !![v 0 - v 4, v 1, v 2;
     v 1, -v 0 - v 4, v 3;
     v 2, v 3, 2 * v 4]

private def levi3 (i j k : Fin 3) : ℚ :=
  if (i = 0 ∧ j = 1 ∧ k = 2) ∨ (i = 1 ∧ j = 2 ∧ k = 0) ∨ (i = 2 ∧ j = 0 ∧ k = 1) then 1
  else if (i = 0 ∧ j = 2 ∧ k = 1) ∨ (i = 2 ∧ j = 1 ∧ k = 0) ∨ (i = 1 ∧ j = 0 ∧ k = 2) then -1
  else 0

/-- Symmetrized Fourier curl `(curlSym0 K M)_{ij} = (1/2) ∑_k K_k (ε_{ikl} M_{lj} + ε_{jkl} M_{li})`. -/
def curlSym0 (K1 K2 K3 : ℚ) (M : Matrix (Fin 3) (Fin 3) ℚ) : Matrix (Fin 3) (Fin 3) ℚ :=
  let K : Fin 3 → ℚ := ![K1, K2, K3]
  Matrix.of fun i j =>
    (1 / 2 : ℚ) * ∑ k : Fin 3, K k *
      ∑ l : Fin 3, (levi3 i k l * M l j + levi3 j k l * M l i)

def curlA3Mat (K1 K2 K3 : ℚ) : Matrix (Fin 5) (Fin 5) ℚ :=
  !![       0,      -K3,  K2 / 2,  K1 / 2,          0;
           K3,        0, -K1 / 2,  K2 / 2,          0;
      -K2 / 2,   K1 / 2,       0, -K3 / 2, 3 * K2 / 2;
      -K1 / 2,  -K2 / 2,  K3 / 2,       0,-3 * K1 / 2;
            0,        0, -K2 / 2,  K1 / 2,          0]

def curlA3Int {R : Type*} [CommRing R] (K1 K2 K3 : R) : Matrix (Fin 5) (Fin 5) R :=
  !![  0, -2 * K3,  K2,  K1,      0;
     2 * K3,   0, -K1,  K2,      0;
       -K2,   K1,   0, -K3,  3 * K2;
       -K1,  -K2,  K3,   0, -3 * K1;
         0,    0, -K2,  K1,      0]

private def curlM2Lit {R : Type*} [CommRing R] (K1 K2 K3 : R) : Matrix (Fin 5) (Fin 5) R :=
  !![-4 * K3 ^ 2 - K2 ^ 2 - K1 ^ 2, 0, 3 * K1 * K3, -3 * K2 * K3, 3 * K2 ^ 2 - 3 * K1 ^ 2;
     0, -4 * K3 ^ 2 - K2 ^ 2 - K1 ^ 2, 3 * K2 * K3, 3 * K1 * K3, -6 * K1 * K2;
     3 * K1 * K3, 3 * K2 * K3, -K3 ^ 2 - 4 * K2 ^ 2 - K1 ^ 2, 3 * K1 * K2, 3 * K1 * K3;
     -3 * K2 * K3, 3 * K1 * K3, 3 * K1 * K2, -K3 ^ 2 - K2 ^ 2 - 4 * K1 ^ 2, 3 * K2 * K3;
     K2 ^ 2 - K1 ^ 2, -2 * K1 * K2, K1 * K3, K2 * K3, -3 * K2 ^ 2 - 3 * K1 ^ 2]

private def curlMF1Lit {R : Type*} [CommRing R] (K1 K2 K3 : R) : Matrix (Fin 5) (Fin 5) R :=
  !![0, -3 * K2 ^ 2 * K3 - 3 * K1 ^ 2 * K3, -3 * K2 * K3 ^ 2 + 6 * K1 ^ 2 * K2,
       -3 * K1 * K3 ^ 2 + 6 * K1 * K2 ^ 2, 18 * K1 * K2 * K3;
     3 * K2 ^ 2 * K3 + 3 * K1 ^ 2 * K3, 0, 3 * K1 * K3 ^ 2 + 3 * K1 * K2 ^ 2 - 3 * K1 ^ 3,
       -3 * K2 * K3 ^ 2 + 3 * K2 ^ 3 - 3 * K1 ^ 2 * K2, 9 * K2 ^ 2 * K3 - 9 * K1 ^ 2 * K3;
     3 * K2 * K3 ^ 2 - 6 * K1 ^ 2 * K2, -3 * K1 * K3 ^ 2 - 3 * K1 * K2 ^ 2 + 3 * K1 ^ 3, 0,
       -3 * K3 ^ 3 + 3 * K2 ^ 2 * K3 + 3 * K1 ^ 2 * K3, 9 * K2 * K3 ^ 2;
     3 * K1 * K3 ^ 2 - 6 * K1 * K2 ^ 2, 3 * K2 * K3 ^ 2 - 3 * K2 ^ 3 + 3 * K1 ^ 2 * K2,
       3 * K3 ^ 3 - 3 * K2 ^ 2 * K3 - 3 * K1 ^ 2 * K3, 0, -9 * K1 * K3 ^ 2;
     -6 * K1 * K2 * K3, -3 * K2 ^ 2 * K3 + 3 * K1 ^ 2 * K3, -3 * K2 * K3 ^ 2, 3 * K1 * K3 ^ 2, 0]

private lemma curlA3Int_minpoly {R : Type*} [CommRing R] (K1 K2 K3 : R) :
    let M := curlA3Int K1 K2 K3
    let Ksq := K1 ^ 2 + K2 ^ 2 + K3 ^ 2
    M * (M ^ 2 + (4 * Ksq) • (1 : Matrix (Fin 5) (Fin 5) R)) *
      (M ^ 2 + Ksq • (1 : Matrix (Fin 5) (Fin 5) R)) = 0 := by
  intro M Ksq
  have hM2 : M ^ 2 = curlM2Lit K1 K2 K3 := by
    rw [pow_two]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, curlA3Int, curlM2Lit, Matrix.mul_apply, Fin.sum_univ_five] <;> ring
  have hMF1 : M * (M ^ 2 + (4 * Ksq) • 1) = curlMF1Lit K1 K2 K3 := by
    rw [hM2]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, Ksq, curlA3Int, curlM2Lit, curlMF1Lit, Matrix.mul_apply, Fin.sum_univ_five] <;> ring
  rw [hMF1, hM2]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Ksq, curlMF1Lit, curlM2Lit, Matrix.mul_apply, Fin.sum_univ_five] <;> ring

private lemma curlA3Mat_eq_curlSym0 (K1 K2 K3 : ℚ) (v : Fin 5 → ℚ) :
    sym0Of (curlA3Mat K1 K2 K3 *ᵥ v) = curlSym0 K1 K2 K3 (sym0Of v) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sym0Of, curlSym0, curlA3Mat, levi3, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, Fin.sum_univ_five] <;> ring

-- `sl_4(ℚ)` involutions, `delta_9` parity bridge, and Killing matrices
def invChev (X : Matrix (Fin 4) (Fin 4) ℚ) : Matrix (Fin 4) (Fin 4) ℚ := -Xᵀ
def etaLorZ : Matrix (Fin 4) (Fin 4) ℤ := Matrix.diagonal ![-1, 1, 1, 1]
def etaLor : Matrix (Fin 4) (Fin 4) ℚ := Matrix.diagonal ![-1, 1, 1, 1]
def invDelta9 (X : Matrix (Fin 4) (Fin 4) ℚ) : Matrix (Fin 4) (Fin 4) ℚ := -(etaLor * Xᵀ * etaLor)

def a3PosRoots12 : Fin 6 → (Fin 12 → ℤ) :=
  ![eVec 12 9,
    eVec 12 9 + eVec 12 10,
    eVec 12 9 + eVec 12 10 + eVec 12 11,
    eVec 12 10,
    eVec 12 10 + eVec 12 11,
    eVec 12 11]

def a3PairIdx : Fin 6 → Fin 4 × Fin 4 :=
  ![(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

def eMat4Z (r c : Fin 4) : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of fun i j => if i = r ∧ j = c then 1 else 0

def so4GenZ (p : Fin 6) : Matrix (Fin 4) (Fin 4) ℤ :=
  let (a, b) := a3PairIdx p
  eMat4Z a b - eMat4Z b a

def so13GenZ (p : Fin 6) : Matrix (Fin 4) (Fin 4) ℤ :=
  let (a, b) := a3PairIdx p
  let sgn : ℤ := if a = 0 then 1 else -1
  eMat4Z a b + sgn • eMat4Z b a

def so4Gen (p : Fin 6) : Matrix (Fin 4) (Fin 4) ℚ := (so4GenZ p).map Int.cast
def so13Gen (p : Fin 6) : Matrix (Fin 4) (Fin 4) ℚ := (so13GenZ p).map Int.cast

def adMatOfZ (gens : Fin 6 → Matrix (Fin 4) (Fin 4) ℤ) (p : Fin 6) : Matrix (Fin 6) (Fin 6) ℤ :=
  Matrix.of fun s r =>
    let C := gens p * gens r - gens r * gens p
    C (a3PairIdx s).1 (a3PairIdx s).2

def killingOfZ (gens : Fin 6 → Matrix (Fin 4) (Fin 4) ℤ) : Matrix (Fin 6) (Fin 6) ℤ :=
  Matrix.of fun p q => (adMatOfZ gens p * adMatOfZ gens q).trace

def adMatOfQ (gens : Fin 6 → Matrix (Fin 4) (Fin 4) ℚ) (p : Fin 6) : Matrix (Fin 6) (Fin 6) ℚ :=
  Matrix.of fun s r =>
    let C := gens p * gens r - gens r * gens p
    C (a3PairIdx s).1 (a3PairIdx s).2

def killingOfQ (gens : Fin 6 → Matrix (Fin 4) (Fin 4) ℚ) : Matrix (Fin 6) (Fin 6) ℚ :=
  Matrix.of fun p q => (adMatOfQ gens p * adMatOfQ gens q).trace

-- `l_1(E_{12})` `4bar` coordinates `P_0..P_3` inside `E_{13}`
def delta9_13 : Fin 13 → ℤ := ![2, 3, 4, 6, 5, 4, 3, 2, 1, 0, 0, 0, 0]

def P_coords : Fin 4 → (Fin 13 → ℤ) :=
  ![eVec 13 12,
    eVec 13 11 + eVec 13 12,
    eVec 13 10 + eVec 13 11 + eVec 13 12,
    eVec 13 9 + eVec 13 10 + eVec 13 11 + eVec 13 12]

private lemma invChev_props (X Y : Matrix (Fin 4) (Fin 4) ℚ) :
    invChev (invChev X) = X ∧
    invChev (X * Y - Y * X) = invChev X * invChev Y - invChev Y * invChev X ∧
    (invChev X).trace = -X.trace := by
  refine ⟨?_, ?_, ?_⟩
  · simp [invChev]
  · simp [invChev, Matrix.transpose_mul]
  · simp [invChev, Matrix.trace_neg, Matrix.trace_transpose]

private lemma etaLor_sq : etaLor * etaLor = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [etaLor]

private lemma etaLor_T : etaLorᵀ = etaLor := by
  simp [etaLor]

private lemma invDelta9_props (X Y : Matrix (Fin 4) (Fin 4) ℚ) :
    invDelta9 (invDelta9 X) = X ∧
    invDelta9 (X * Y - Y * X) = invDelta9 X * invDelta9 Y - invDelta9 Y * invDelta9 X ∧
    (invDelta9 X).trace = -X.trace := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [invDelta9, Matrix.transpose_neg, Matrix.transpose_mul, etaLor_T,
      Matrix.transpose_transpose, Matrix.mul_neg, Matrix.neg_mul, neg_neg]
    calc etaLor * (etaLor * (X * etaLor)) * etaLor
        = (etaLor * etaLor) * X * (etaLor * etaLor) := by simp only [Matrix.mul_assoc]
      _ = X := by rw [etaLor_sq, Matrix.one_mul, Matrix.mul_one]
  · simp only [invDelta9, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.mul_sub,
      Matrix.sub_mul, neg_sub]
    have h1 : etaLor * (Yᵀ * Xᵀ) * etaLor = (etaLor * Yᵀ * etaLor) * (etaLor * Xᵀ * etaLor) := by
      calc etaLor * (Yᵀ * Xᵀ) * etaLor
          = etaLor * Yᵀ * (etaLor * etaLor) * Xᵀ * etaLor := by
              rw [etaLor_sq, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = (etaLor * Yᵀ * etaLor) * (etaLor * Xᵀ * etaLor) := by simp only [Matrix.mul_assoc]
    have h2 : etaLor * (Xᵀ * Yᵀ) * etaLor = (etaLor * Xᵀ * etaLor) * (etaLor * Yᵀ * etaLor) := by
      calc etaLor * (Xᵀ * Yᵀ) * etaLor
          = etaLor * Xᵀ * (etaLor * etaLor) * Yᵀ * etaLor := by
              rw [etaLor_sq, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = (etaLor * Xᵀ * etaLor) * (etaLor * Yᵀ * etaLor) := by simp only [Matrix.mul_assoc]
    rw [h1, h2]
    simp only [mul_neg, neg_mul, neg_neg, sub_eq_add_neg]
  · simp only [invDelta9, Matrix.trace_neg]
    congr 1
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, etaLor_sq, Matrix.one_mul, Matrix.trace_transpose]

private lemma lin_indep_of_diag_entries (gens : Fin 6 → Matrix (Fin 4) (Fin 4) ℚ)
    (hdiag : ∀ s r : Fin 6, gens r (a3PairIdx s).1 (a3PairIdx s).2 = if r = s then 1 else 0) :
    LinearIndependent ℚ gens := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hij := congrFun (congrFun hc (a3PairIdx i).1) (a3PairIdx i).2
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply, hdiag,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hij
  exact hij

private lemma adMatOfQ_eq_cast (gensZ : Fin 6 → Matrix (Fin 4) (Fin 4) ℤ) (p : Fin 6) :
    adMatOfQ (fun q => (gensZ q).map Int.cast) p = (adMatOfZ gensZ p).map Int.cast := by
  ext s r
  simp [adMatOfQ, adMatOfZ, Matrix.mul_apply, Int.cast_sum, Int.cast_mul, Int.cast_sub]

private lemma killingQ_eq_cast (gensZ : Fin 6 → Matrix (Fin 4) (Fin 4) ℤ) :
    killingOfQ (fun p => (gensZ p).map Int.cast) = (killingOfZ gensZ).map Int.cast := by
  ext p q
  simp only [killingOfQ, killingOfZ, Matrix.of_apply, adMatOfQ_eq_cast, ← intCast_matrix_mul,
    Matrix.map_apply]
  simp [Matrix.trace, Matrix.diag, Int.cast_sum]

/-- **Theorem 7 (`CurlA3_MinPoly_And_Delta9_Parity_SO13_Involution`, `CRY-407`, Read AM + `delta_9` parity, `shape, not a result`):**
1. Over `ℚ`, `curlA3Mat K1 K2 K3` represents `curlSym0` on `Sym_0(ℚ^3)` and identically satisfies
   `A * (A^2 + (K1^2 + K2^2 + K3^2) • 1) * (A^2 + ((K1^2 + K2^2 + K3^2) / 4) • 1) = 0`.
2. On `sl_4(ℚ)`, standard Chevalley `invChev` fixes `so(4)` with `killing = -4 • 1` (`Tr(X_i^2) = -2`),
   whereas `delta_9`-parity-twisted `invDelta9` (`(-1)^{<delta_9, r>} = (-1)^{r_9}` on `A_3` in `E_{12}`,
   matching `eta = diag(-1, 1, 1, 1)`) fixes `so(1, 3)` with `killing = diagonal ![4, 4, 4, -4, -4, -4]`
   (`Tr(X_i^2) = +2` for the `3` `n_{10}`-odd boost roots and `-2` for the `3` `n_{10}`-even rotation roots).
3. In `E_{13}`, the `4` `l_1(E_{12})` roots `P_0..P_3` are `E_{13}` real roots orthogonal to `E_8` with
   `fun k => pairE 13 delta9_13 (P_coords k) = ![0, 0, 0, -1]` (`3 + 1` coordinate split). -/
theorem CurlA3_MinPoly_And_Delta9_Parity_SO13_Involution :
    (∀ K1 K2 K3 : ℚ, ∀ v : Fin 5 → ℚ,
      sym0Of (curlA3Mat K1 K2 K3 *ᵥ v) = curlSym0 K1 K2 K3 (sym0Of v)) ∧
    (∀ K1 K2 K3 : ℚ,
      let A := curlA3Mat K1 K2 K3
      let Ksq := K1 ^ 2 + K2 ^ 2 + K3 ^ 2
      A * (A ^ 2 + Ksq • (1 : Matrix (Fin 5) (Fin 5) ℚ)) *
        (A ^ 2 + (Ksq / 4) • (1 : Matrix (Fin 5) (Fin 5) ℚ)) = 0) ∧
    (∀ X Y : Matrix (Fin 4) (Fin 4) ℚ,
      (invChev (invChev X) = X ∧
        invChev (X * Y - Y * X) = invChev X * invChev Y - invChev Y * invChev X ∧
        (invChev X).trace = -X.trace) ∧
      (invDelta9 (invDelta9 X) = X ∧
        invDelta9 (X * Y - Y * X) = invDelta9 X * invDelta9 Y - invDelta9 Y * invDelta9 X ∧
        (invDelta9 X).trace = -X.trace)) ∧
    (∀ p : Fin 6,
      (-1 : ℚ) ^ (pairE 12 delta9_12 (a3PosRoots12 p)).natAbs =
        etaLor (a3PairIdx p).1 (a3PairIdx p).1 * etaLor (a3PairIdx p).2 (a3PairIdx p).2 ∧
      pairE 12 delta9_12 (a3PosRoots12 p) = -(a3PosRoots12 p) 9 ∧
      (p.val < 3 ↔ (a3PosRoots12 p) 9 = 1)) ∧
    (LinearIndependent ℚ so4Gen ∧
      (∀ i : Fin 6, (so4Gen i).trace = 0 ∧ invChev (so4Gen i) = so4Gen i ∧
        (so4Gen i * so4Gen i).trace = -2) ∧
      (∀ p r : Fin 6, so4Gen p * so4Gen r - so4Gen r * so4Gen p =
        ∑ s : Fin 6, (adMatOfQ so4Gen p s r) • so4Gen s) ∧
      killingOfQ so4Gen = (-4 : ℚ) • 1) ∧
    (LinearIndependent ℚ so13Gen ∧
      (∀ i : Fin 6, (so13Gen i).trace = 0 ∧ invDelta9 (so13Gen i) = so13Gen i ∧
        (so13Gen i * so13Gen i).trace = if i.val < 3 then 2 else -2) ∧
      (∀ p r : Fin 6, so13Gen p * so13Gen r - so13Gen r * so13Gen p =
        ∑ s : Fin 6, (adMatOfQ so13Gen p s r) • so13Gen s) ∧
      killingOfQ so13Gen = Matrix.diagonal ![4, 4, 4, -4, -4, -4]) ∧
    ((∀ k : Fin 4, IsRoot (cartanE 13) (P_coords k) ∧ nrmE 13 (P_coords k) = 2 ∧
        (P_coords k) 12 = 1 ∧ (P_coords k) 8 = 0 ∧
        ∀ i : Fin 8, pairE 13 (P_coords k) (eVec 13 ⟨i.val, by omega⟩) = 0) ∧
      (fun k : Fin 4 => pairE 13 delta9_13 (P_coords k)) = ![0, 0, 0, -1]) := by
  have hpoly : ∀ K1 K2 K3 : ℚ,
      let A := curlA3Mat K1 K2 K3
      let Ksq := K1 ^ 2 + K2 ^ 2 + K3 ^ 2
      A * (A ^ 2 + Ksq • (1 : Matrix (Fin 5) (Fin 5) ℚ)) *
        (A ^ 2 + (Ksq / 4) • (1 : Matrix (Fin 5) (Fin 5) ℚ)) = 0 := by
    intro K1 K2 K3 A Ksq
    let M : Matrix (Fin 5) (Fin 5) ℚ := curlA3Int K1 K2 K3
    have hA : A = (1 / 2 : ℚ) • M := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A, M, curlA3Mat, curlA3Int] <;> ring
    have h4 : A ^ 2 + Ksq • (1 : Matrix (Fin 5) (Fin 5) ℚ) =
        (1 / 4 : ℚ) • (M ^ 2 + (4 * Ksq) • 1) := by
      rw [hA, pow_two, pow_two, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      split_ifs <;> ring
    have h1 : A ^ 2 + (Ksq / 4) • (1 : Matrix (Fin 5) (Fin 5) ℚ) =
        (1 / 4 : ℚ) • (M ^ 2 + Ksq • 1) := by
      rw [hA, pow_two, pow_two, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      split_ifs <;> ring
    calc A * (A ^ 2 + Ksq • (1 : Matrix (Fin 5) (Fin 5) ℚ)) *
            (A ^ 2 + (Ksq / 4) • (1 : Matrix (Fin 5) (Fin 5) ℚ))
        = ((1 / 2 : ℚ) • M) * ((1 / 4 : ℚ) • (M ^ 2 + (4 * Ksq) • 1)) *
            ((1 / 4 : ℚ) • (M ^ 2 + Ksq • 1)) := by
            rw [← hA, ← h4, ← h1]
      _ = 0 := by
            simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
            rw [show M * (M ^ 2 + (4 * Ksq) • 1) * (M ^ 2 + Ksq • 1) = 0 from
              curlA3Int_minpoly (R := ℚ) K1 K2 K3, smul_zero]
  have hbridge_z : ∀ p : Fin 6,
      (-1 : ℤ) ^ (pairE 12 delta9_12 (a3PosRoots12 p)).natAbs =
        (![-1, -1, -1, 1, 1, 1] : Fin 6 → ℤ) p ∧
      pairE 12 delta9_12 (a3PosRoots12 p) = -(a3PosRoots12 p) 9 ∧
      (p.val < 3 ↔ (a3PosRoots12 p) 9 = 1) := by decide +kernel
  have hbridge : ∀ p : Fin 6,
      (-1 : ℚ) ^ (pairE 12 delta9_12 (a3PosRoots12 p)).natAbs =
        etaLor (a3PairIdx p).1 (a3PairIdx p).1 * etaLor (a3PairIdx p).2 (a3PairIdx p).2 ∧
      pairE 12 delta9_12 (a3PosRoots12 p) = -(a3PosRoots12 p) 9 ∧
      (p.val < 3 ↔ (a3PosRoots12 p) 9 = 1) := by
    intro p
    obtain ⟨hpw, hpeq, hplt⟩ := hbridge_z p
    refine ⟨?_, hpeq, hplt⟩
    have hq : (-1 : ℚ) ^ (pairE 12 delta9_12 (a3PosRoots12 p)).natAbs =
        ((![-1, -1, -1, 1, 1, 1] : Fin 6 → ℤ) p : ℚ) := by
      exact_mod_cast hpw
    rw [hq]
    fin_cases p <;> simp [etaLor, a3PairIdx]
  have hso4_diag : ∀ s r : Fin 6, so4GenZ r (a3PairIdx s).1 (a3PairIdx s).2 = if r = s then 1 else 0 := by
    decide +kernel
  have hso13_diag : ∀ s r : Fin 6, so13GenZ r (a3PairIdx s).1 (a3PairIdx s).2 = if r = s then 1 else 0 := by
    decide +kernel
  have hso4_li : LinearIndependent ℚ so4Gen := by
    apply lin_indep_of_diag_entries so4Gen
    intro s r
    simp only [so4Gen, Matrix.map_apply, hso4_diag s r]
    split_ifs <;> simp
  have hso13_li : LinearIndependent ℚ so13Gen := by
    apply lin_indep_of_diag_entries so13Gen
    intro s r
    simp only [so13Gen, Matrix.map_apply, hso13_diag s r]
    split_ifs <;> simp
  have hso4_tr0 : ∀ i : Fin 6, (so4GenZ i).trace = 0 := by decide +kernel
  have hso4_inv_z : ∀ i : Fin 6, -(so4GenZ i)ᵀ = so4GenZ i := by decide +kernel
  have hso4_sq : ∀ i : Fin 6, (so4GenZ i * so4GenZ i).trace = -2 := by decide +kernel
  have hso4_ad : ∀ p r : Fin 6, so4GenZ p * so4GenZ r - so4GenZ r * so4GenZ p =
      ∑ s : Fin 6, (adMatOfZ so4GenZ p s r) • so4GenZ s := by decide +kernel
  have hso4_kill : killingOfZ so4GenZ = (-4 : ℤ) • 1 := by decide +kernel
  have hso13_tr0 : ∀ i : Fin 6, (so13GenZ i).trace = 0 := by decide +kernel
  have hso13_inv_z : ∀ i : Fin 6, -(etaLorZ * (so13GenZ i)ᵀ * etaLorZ) = so13GenZ i := by
    decide +kernel
  have hso13_sq : ∀ i : Fin 6, (so13GenZ i * so13GenZ i).trace = if i.val < 3 then 2 else -2 := by
    decide +kernel
  have hso13_ad : ∀ p r : Fin 6, so13GenZ p * so13GenZ r - so13GenZ r * so13GenZ p =
      ∑ s : Fin 6, (adMatOfZ so13GenZ p s r) • so13GenZ s := by decide +kernel
  have hso13_kill : killingOfZ so13GenZ = Matrix.diagonal ![4, 4, 4, -4, -4, -4] := by decide +kernel
  have heta_cast : etaLor = etaLorZ.map (Int.cast : ℤ → ℚ) := by
    ext i j
    by_cases hij : i = j
    · subst hij; fin_cases i <;> simp [etaLor, etaLorZ]
    · simp [etaLor, etaLorZ, hij]
  have hso4_props : (∀ i : Fin 6, (so4Gen i).trace = 0 ∧ invChev (so4Gen i) = so4Gen i ∧
      (so4Gen i * so4Gen i).trace = -2) := by
    intro i
    refine ⟨?_, ?_, ?_⟩
    · have h := hso4_tr0 i
      simp only [so4Gen, Matrix.trace, Matrix.diag, Matrix.map_apply] at h ⊢
      rw [← Int.cast_sum]
      exact_mod_cast h
    · have h := congrArg (Matrix.map · (Int.cast : ℤ → ℚ)) (hso4_inv_z i)
      rw [intCast_matrix_neg, intCast_matrix_transpose] at h
      simpa [invChev, so4Gen] using h
    · have h := hso4_sq i
      simp only [so4Gen, ← intCast_matrix_mul, Matrix.trace, Matrix.diag, Matrix.map_apply] at h ⊢
      rw [← Int.cast_sum]
      exact_mod_cast h
  have hso13_props : (∀ i : Fin 6, (so13Gen i).trace = 0 ∧ invDelta9 (so13Gen i) = so13Gen i ∧
      (so13Gen i * so13Gen i).trace = if i.val < 3 then 2 else -2) := by
    intro i
    refine ⟨?_, ?_, ?_⟩
    · have h := hso13_tr0 i
      simp only [so13Gen, Matrix.trace, Matrix.diag, Matrix.map_apply] at h ⊢
      rw [← Int.cast_sum]
      exact_mod_cast h
    · have h := congrArg (Matrix.map · (Int.cast : ℤ → ℚ)) (hso13_inv_z i)
      rw [intCast_matrix_neg, intCast_matrix_mul, intCast_matrix_mul,
        intCast_matrix_transpose, ← heta_cast] at h
      simpa [invDelta9, so13Gen] using h
    · have h := hso13_sq i
      simp only [so13Gen, ← intCast_matrix_mul, Matrix.trace, Matrix.diag, Matrix.map_apply] at h ⊢
      rw [← Int.cast_sum]
      split_ifs at h ⊢ <;> exact_mod_cast h
  have hso4_adQ : ∀ p r : Fin 6, so4Gen p * so4Gen r - so4Gen r * so4Gen p =
      ∑ s : Fin 6, (adMatOfQ so4Gen p s r) • so4Gen s := by
    intro p r
    have hq := congrArg (Matrix.map · (Int.cast : ℤ → ℚ)) (hso4_ad p r)
    rw [intCast_matrix_sub, intCast_matrix_mul, intCast_matrix_mul, intCast_matrix_sum] at hq
    simp_rw [intCast_matrix_smul] at hq
    have had : ∀ s : Fin 6, adMatOfQ so4Gen p s r = (adMatOfZ so4GenZ p s r : ℚ) := fun s => by
      change adMatOfQ (fun q => (so4GenZ q).map Int.cast) p s r = _
      rw [adMatOfQ_eq_cast, Matrix.map_apply]
    simpa [so4Gen, had] using hq
  have hso13_adQ : ∀ p r : Fin 6, so13Gen p * so13Gen r - so13Gen r * so13Gen p =
      ∑ s : Fin 6, (adMatOfQ so13Gen p s r) • so13Gen s := by
    intro p r
    have hq := congrArg (Matrix.map · (Int.cast : ℤ → ℚ)) (hso13_ad p r)
    rw [intCast_matrix_sub, intCast_matrix_mul, intCast_matrix_mul, intCast_matrix_sum] at hq
    simp_rw [intCast_matrix_smul] at hq
    have had : ∀ s : Fin 6, adMatOfQ so13Gen p s r = (adMatOfZ so13GenZ p s r : ℚ) := fun s => by
      change adMatOfQ (fun q => (so13GenZ q).map Int.cast) p s r = _
      rw [adMatOfQ_eq_cast, Matrix.map_apply]
    simpa [so13Gen, had] using hq
  have hso4_killQ : killingOfQ so4Gen = (-4 : ℚ) • 1 := by
    change killingOfQ (fun p => (so4GenZ p).map Int.cast) = _
    rw [killingQ_eq_cast, hso4_kill, intCast_matrix_smul]
    ext p q; simp [Matrix.one_apply]
  have hso13_killQ : killingOfQ so13Gen = Matrix.diagonal ![4, 4, 4, -4, -4, -4] := by
    change killingOfQ (fun p => (so13GenZ p).map Int.cast) = _
    rw [killingQ_eq_cast, hso13_kill]
    ext p q
    by_cases hpq : p = q
    · subst hpq; fin_cases p <;> simp
    · simp [hpq]
  have hP0_r : IsRoot (cartanE 13) (P_coords 0) := by
    simpa [P_coords, eVec] using (IsRoot.simple (M := cartanE 13) 12)
  have hP1_eq : Physics.E8.Storeys.refl (cartanE 13) 11 (P_coords 0) = P_coords 1 := by decide +kernel
  have hP1_r : IsRoot (cartanE 13) (P_coords 1) := by
    rw [← hP1_eq]; exact IsRoot.refl 11 hP0_r
  have hP2_eq : Physics.E8.Storeys.refl (cartanE 13) 10 (P_coords 1) = P_coords 2 := by decide +kernel
  have hP2_r : IsRoot (cartanE 13) (P_coords 2) := by
    rw [← hP2_eq]; exact IsRoot.refl 10 hP1_r
  have hP3_eq : Physics.E8.Storeys.refl (cartanE 13) 9 (P_coords 2) = P_coords 3 := by decide +kernel
  have hP3_r : IsRoot (cartanE 13) (P_coords 3) := by
    rw [← hP3_eq]; exact IsRoot.refl 9 hP2_r
  have hP_roots : ∀ k : Fin 4, IsRoot (cartanE 13) (P_coords k) := fun k => by
    fin_cases k
    · exact hP0_r
    · exact hP1_r
    · exact hP2_r
    · exact hP3_r
  have hP_checks : ∀ k : Fin 4, nrmE 13 (P_coords k) = 2 ∧
      (P_coords k) 12 = 1 ∧ (P_coords k) 8 = 0 ∧
      ∀ i : Fin 8, pairE 13 (P_coords k) (eVec 13 ⟨i.val, by omega⟩) = 0 := by decide +kernel
  have hP_props : (∀ k : Fin 4, IsRoot (cartanE 13) (P_coords k) ∧ nrmE 13 (P_coords k) = 2 ∧
        (P_coords k) 12 = 1 ∧ (P_coords k) 8 = 0 ∧
        ∀ i : Fin 8, pairE 13 (P_coords k) (eVec 13 ⟨i.val, by omega⟩) = 0) ∧
      (fun k : Fin 4 => pairE 13 delta9_13 (P_coords k)) = ![0, 0, 0, -1] :=
    ⟨fun k => ⟨hP_roots k, hP_checks k⟩, by decide +kernel⟩
  refine ⟨curlA3Mat_eq_curlSym0, hpoly, fun X Y => ⟨invChev_props X Y, invDelta9_props X Y⟩,
    hbridge, ⟨hso4_li, hso4_props, hso4_adQ, hso4_killQ⟩,
    ⟨hso13_li, hso13_props, hso13_adQ, hso13_killQ⟩, hP_props⟩

/-! ## Axiom check on all 7 headline theorems -/

#print axioms E10_RealRoot_SO10_126_WeylDescent
#print axioms E8_TwoStep_PathObstruction_And_Rank3_SymmetryBreaking
#print axioms E8_V5_Partition_And_L240_DoublerCorners
#print axioms E8_To_E13_CartanDet_Signature_And_GravityLineCuts
#print axioms E11_DualGraviton_RootBridges_RHO_And_TwoTheta
#print axioms Dim_TraceReversal_Unique_D4_RSplit2
#print axioms CurlA3_MinPoly_And_Delta9_Parity_SO13_Involution

end Physics.Particles.E10126AndE11E12GravityLine
