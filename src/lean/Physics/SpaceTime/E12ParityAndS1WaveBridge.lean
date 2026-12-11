import Physics.Particles.E10126AndE11E12GravityLine
import Mathlib

/-!
# Clean-lattice `16D 3+5 -> 8D` Block `S_inv` Parity, Universal `(S1)` Wave Bridge, `E_{12}` `Z_2` Ghost Fix, `l = 3` `126` Weyl Descents, and Bipartite `D_{12}` (Lean Milestone 20)

**Records:** CRY-064, CRY-088, CRY-413
**Shows:**
- Proves the main results (foldl_sE_toFun, isRoot_of_foldl_refl, isRoot_of_reflL_descent, intCast_matrix_mul, intCast_matrix_transpose, intCast_matrix_add, intCast_matrix_sub, intCast_matrix_neg) on the module's objects.
**Does not show:**
- Mathematical results on the module's stated definitions and hypotheses; does not derive external physical identifications or unstated continuum limits.
**Rests on:** Delta9CartanTwist
-/

namespace Physics.SpaceTime.E12ParityAndS1WaveBridge

open Matrix BigOperators
open Physics.E8.Storeys
open Physics.E8.Ground
open Physics.E8.Roof
open Physics.Billiard.Ten
open Physics.Stack.Weil16
open Physics.E8.Hamming8ToE8
open Physics.Particles.GaugeAnomaliesAndChirality
open Physics.Particles.E10126AndE11E12GravityLine

/-! ## §0 Local Root-Descent & Ring-Hom Matrix Helpers -/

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

private lemma intCast_matrix_mul {R : Type*} [Ring R] {m p q : ℕ}
    (A : Matrix (Fin m) (Fin p) ℤ) (B : Matrix (Fin p) (Fin q) ℤ) :
    (A * B).map (Int.cast : ℤ → R) = A.map (Int.cast : ℤ → R) * B.map (Int.cast : ℤ → R) := by
  ext i j
  simp [Matrix.mul_apply, Int.cast_sum, Int.cast_mul]

private lemma intCast_matrix_transpose {R : Type*} [Ring R] {m p : ℕ}
    (A : Matrix (Fin m) (Fin p) ℤ) :
    Aᵀ.map (Int.cast : ℤ → R) = (A.map (Int.cast : ℤ → R))ᵀ := by
  ext i j; simp

private lemma intCast_matrix_add {R : Type*} [Ring R] {m p : ℕ}
    (A B : Matrix (Fin m) (Fin p) ℤ) :
    (A + B).map (Int.cast : ℤ → R) = A.map (Int.cast : ℤ → R) + B.map (Int.cast : ℤ → R) := by
  ext i j; simp

private lemma intCast_matrix_sub {R : Type*} [Ring R] {m p : ℕ}
    (A B : Matrix (Fin m) (Fin p) ℤ) :
    (A - B).map (Int.cast : ℤ → R) = A.map (Int.cast : ℤ → R) - B.map (Int.cast : ℤ → R) := by
  ext i j; simp

private lemma intCast_matrix_neg {R : Type*} [Ring R] {m p : ℕ}
    (A : Matrix (Fin m) (Fin p) ℤ) :
    (-A).map (Int.cast : ℤ → R) = -(A.map (Int.cast : ℤ → R)) := by
  ext i j; simp

private lemma intCast_matrix_smul {R : Type*} [Ring R] {m p : ℕ}
    (c : ℤ) (A : Matrix (Fin m) (Fin p) ℤ) :
    (c • A).map (Int.cast : ℤ → R) = (c : R) • A.map (Int.cast : ℤ → R) := by
  ext i j; simp

private lemma intCast_matrix_one {R : Type*} [Ring R] (m : ℕ) :
    (1 : Matrix (Fin m) (Fin m) ℤ).map (Int.cast : ℤ → R) = 1 := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

private lemma intCast_matrix_zero {R : Type*} [Ring R] {m p : ℕ} :
    (0 : Matrix (Fin m) (Fin p) ℤ).map (Int.cast : ℤ → R) = 0 := by
  ext i j; simp

private def matEqBool {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℤ) : Bool :=
  (List.finRange m).all fun i => (List.finRange n).all fun j => A i j == B i j

private lemma mat_eq_of_bool {m n : ℕ} {A B : Matrix (Fin m) (Fin n) ℤ}
    (h : matEqBool A B = true) : A = B := by
  ext i j
  unfold matEqBool at h
  simp only [List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq] at h
  exact h i j

private lemma intCast_matrix_sum {R : Type*} [Ring R] {ι : Type*} [Fintype ι] {m p : ℕ}
    (f : ι → Matrix (Fin m) (Fin p) ℤ) :
    (∑ s : ι, f s).map (Int.cast : ℤ → R) = ∑ s : ι, (f s).map (Int.cast : ℤ → R) := by
  ext i j; simp [Matrix.sum_apply, Int.cast_sum]

private lemma intCast_matrix_mulVec {R : Type*} [Ring R] {m p : ℕ}
    (A : Matrix (Fin m) (Fin p) ℤ) (v : Fin p → ℤ) :
    (fun i => ((A *ᵥ v) i : R)) = A.map (Int.cast : ℤ → R) *ᵥ (fun j => (v j : R)) := by
  ext i
  simp [Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul]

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
    adMatOfQ (fun q => (gensZ q).map (Int.cast : ℤ → ℚ)) p =
      (adMatOfZ gensZ p).map (Int.cast : ℤ → ℚ) := by
  ext s r
  simp [adMatOfQ, adMatOfZ, Matrix.mul_apply, Int.cast_sum, Int.cast_mul, Int.cast_sub]

private lemma killingQ_eq_cast (gensZ : Fin 6 → Matrix (Fin 4) (Fin 4) ℤ) :
    killingOfQ (fun p => (gensZ p).map (Int.cast : ℤ → ℚ)) =
      (killingOfZ gensZ).map (Int.cast : ℤ → ℚ) := by
  ext p q
  simp only [killingOfQ, killingOfZ, Matrix.of_apply, adMatOfQ_eq_cast, ← intCast_matrix_mul,
    Matrix.map_apply]
  simp [Matrix.trace, Matrix.diag, Int.cast_sum]

/-! ## §1 `16D 3+5 -> 8D` Invariant Block Isomorphism & `S_inv` Parity (`CRY-409`, Read AO) -/

/-- The `16 x 16` `3 + 5` operators of `sims/run1589` & `sims/run1595` built directly from
`cl35Basis` and `PF16` (`<hatT 0..7>` plus `PF16`). -/
def cl3_16 (i : Fin 3) : Matrix (Fin 16) (Fin 16) ℤ := cl35Basis ⟨i.val, by omega⟩
def M16_mass : Matrix (Fin 16) (Fin 16) ℤ := cl35Basis 3
def G16_dwell : Matrix (Fin 16) (Fin 16) ℤ := cl35Basis 4 * cl35Basis 5 * cl35Basis 6
def P16_par : Matrix (Fin 16) (Fin 16) ℤ :=
  cl35Basis 0 * cl35Basis 1 * cl35Basis 2 * cl35Basis 3 * cl35Basis 7

def op16ByIdx : Fin 7 → Matrix (Fin 16) (Fin 16) ℤ
  | ⟨0, _⟩ => cl3_16 0
  | ⟨1, _⟩ => cl3_16 1
  | ⟨2, _⟩ => cl3_16 2
  | ⟨3, _⟩ => M16_mass
  | ⟨4, _⟩ => G16_dwell
  | ⟨5, _⟩ => P16_par
  | ⟨6, _⟩ => PF16

private def evalWord16L (w : List (Fin 9)) : Mat16L :=
  w.foldl (fun acc k => matMulL acc (hatTL k)) oneL

private def op16L : Fin 7 → Mat16L
  | ⟨0, _⟩ => evalWord16L [0, 3, 4, 5]
  | ⟨1, _⟩ => evalWord16L [0, 3, 1, 5, 7]
  | ⟨2, _⟩ => evalWord16L [0, 3, 4, 6, 5]
  | ⟨3, _⟩ => evalWord16L [0, 1]
  | ⟨4, _⟩ => evalWord16L [0, 0, 0, 3, 1, 2, 1, 2, 0]
  | ⟨5, _⟩ => evalWord16L [0, 3, 4, 5, 0, 3, 1, 5, 7, 0, 3, 4, 6, 5, 0, 1, 0, 4, 3]
  | ⟨6, _⟩ => pf16L

private lemma toMat16_foldl_hatT :
    ∀ (w : List (Fin 9)) (acc : Mat16L),
      toMat16 (w.foldl (fun a k => matMulL a (hatTL k)) acc) =
        w.foldl (fun a k => a * hatT k) (toMat16 acc)
  | [], _ => rfl
  | k :: ks, acc => by
      simp only [List.foldl_cons]
      rw [toMat16_foldl_hatT ks (matMulL acc (hatTL k)), toMat16_mul, toMat16_hatTL]

private lemma toMat16_evalWord16L (w : List (Fin 9)) :
    toMat16 (evalWord16L w) = w.foldl (fun a k => a * hatT k) 1 := by
  unfold evalWord16L
  rw [toMat16_foldl_hatT, toMat16_oneL]

private lemma toMat16_op16L (k : Fin 7) : toMat16 (op16L k) = op16ByIdx k := by
  fin_cases k
  · simp [op16L, op16ByIdx, cl3_16, cl35Basis, toMat16_evalWord16L]
  · simp [op16L, op16ByIdx, cl3_16, cl35Basis, toMat16_evalWord16L, mul_assoc]
  · simp [op16L, op16ByIdx, cl3_16, cl35Basis, toMat16_evalWord16L, mul_assoc]
  · simp [op16L, op16ByIdx, M16_mass, cl35Basis, toMat16_evalWord16L]
  · simp [op16L, op16ByIdx, G16_dwell, cl35Basis, toMat16_evalWord16L, mul_assoc]
  · simp [op16L, op16ByIdx, P16_par, cl35Basis, toMat16_evalWord16L, mul_assoc]
  · simp [op16L, op16ByIdx, toMat16_pf16L]

/-- Real and imaginary integer parts of `V8_Z = V8_re + i * V8_im` (`V8 = (1/sqrt 2) * V8_Z`),
matching `sims/run1595/run.py` `build_8d_ops`. -/
def V8_reL : List (List ℤ) :=
  [ [1,0,0,0,0,0,0,0], [0,1,0,0,0,0,0,0], [0,0,0,0,0,0,0,0], [0,0,0,0,0,0,0,0],
    [0,0,1,0,0,0,0,0], [0,0,0,1,0,0,0,0], [0,0,0,0,0,0,0,0], [0,0,0,0,0,0,0,0],
    [0,0,0,0,1,0,0,0], [0,0,0,0,0,1,0,0], [0,0,0,0,0,0,0,0], [0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,1,0], [0,0,0,0,0,0,0,1], [0,0,0,0,0,0,0,0], [0,0,0,0,0,0,0,0] ]

def V8_imL : List (List ℤ) :=
  [ [0,0,0,0,0,0,0,0], [0,0,0,0,0,0,0,0], [-1,0,0,0,0,0,0,0], [0,-1,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0], [0,0,0,0,0,0,0,0], [0,0,1,0,0,0,0,0], [0,0,0,1,0,0,0,0],
    [0,0,0,0,0,0,0,0], [0,0,0,0,0,0,0,0], [0,0,0,0,-1,0,0,0], [0,0,0,0,0,-1,0,0],
    [0,0,0,0,0,0,0,0], [0,0,0,0,0,0,0,0], [0,0,0,0,0,0,1,0], [0,0,0,0,0,0,0,1] ]

def V8_re : Matrix (Fin 16) (Fin 8) ℤ :=
  Matrix.of fun i j => (V8_reL.getD i.val []).getD j.val 0

def V8_im : Matrix (Fin 16) (Fin 8) ℤ :=
  Matrix.of fun i j => (V8_imL.getD i.val []).getD j.val 0

noncomputable def V8_C : Matrix (Fin 16) (Fin 8) ℂ :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) • (V8_re.map (Int.cast : ℤ → ℂ) + Complex.I • V8_im.map (Int.cast : ℤ → ℂ))

noncomputable def V8_orth_C : Matrix (Fin 16) (Fin 8) ℂ :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) • (V8_re.map (Int.cast : ℤ → ℂ) - Complex.I • V8_im.map (Int.cast : ℤ → ℂ))

/-- Exact `8 x 8` integer real/imaginary cores of the `7` projected operators plus `S_inv`. -/
def G0_Z : Matrix (Fin 8) (Fin 8) ℤ :=
  ![ ![0, 0, 0, 0, 0, 0, 0, 1],
     ![0, 0, 0, 0, 0, 0, -1, 0],
     ![0, 0, 0, 0, 0, -1, 0, 0],
     ![0, 0, 0, 0, 1, 0, 0, 0],
     ![0, 0, 0, 1, 0, 0, 0, 0],
     ![0, 0, -1, 0, 0, 0, 0, 0],
     ![0, -1, 0, 0, 0, 0, 0, 0],
     ![1, 0, 0, 0, 0, 0, 0, 0] ]

def G1_imZ : Matrix (Fin 8) (Fin 8) ℤ :=
  ![ ![0, 0, 0, 0, 0, 0, 0, 1],
     ![0, 0, 0, 0, 0, 0, 1, 0],
     ![0, 0, 0, 0, 0, 1, 0, 0],
     ![0, 0, 0, 0, 1, 0, 0, 0],
     ![0, 0, 0, -1, 0, 0, 0, 0],
     ![0, 0, -1, 0, 0, 0, 0, 0],
     ![0, -1, 0, 0, 0, 0, 0, 0],
     ![-1, 0, 0, 0, 0, 0, 0, 0] ]

def G2_Z : Matrix (Fin 8) (Fin 8) ℤ :=
  ![ ![0, 0, 0, 0, 0, 0, 1, 0],
     ![0, 0, 0, 0, 0, 0, 0, 1],
     ![0, 0, 0, 0, -1, 0, 0, 0],
     ![0, 0, 0, 0, 0, -1, 0, 0],
     ![0, 0, -1, 0, 0, 0, 0, 0],
     ![0, 0, 0, -1, 0, 0, 0, 0],
     ![1, 0, 0, 0, 0, 0, 0, 0],
     ![0, 1, 0, 0, 0, 0, 0, 0] ]

def M8_Z : Matrix (Fin 8) (Fin 8) ℤ :=
  ![ ![0, 0, 0, 1, 0, 0, 0, 0],
     ![0, 0, -1, 0, 0, 0, 0, 0],
     ![0, -1, 0, 0, 0, 0, 0, 0],
     ![1, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, -1],
     ![0, 0, 0, 0, 0, 0, 1, 0],
     ![0, 0, 0, 0, 0, 1, 0, 0],
     ![0, 0, 0, 0, -1, 0, 0, 0] ]

def Gd8_imZ : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.diagonal ![1, 1, -1, -1, 1, 1, -1, -1]

def P8_Z : Matrix (Fin 8) (Fin 8) ℤ :=
  ![ ![0, 0, 0, 0, 0, 0, -1, 0],
     ![0, 0, 0, 0, 0, 0, 0, 1],
     ![0, 0, 0, 0, 1, 0, 0, 0],
     ![0, 0, 0, 0, 0, -1, 0, 0],
     ![0, 0, 1, 0, 0, 0, 0, 0],
     ![0, 0, 0, -1, 0, 0, 0, 0],
     ![-1, 0, 0, 0, 0, 0, 0, 0],
     ![0, 1, 0, 0, 0, 0, 0, 0] ]

def PF8_Z : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.diagonal ![1, 1, 1, 1, -1, -1, -1, -1]

def S_inv_Z : Matrix (Fin 8) (Fin 8) ℤ := M8_Z * P8_Z

def G0_C : Matrix (Fin 8) (Fin 8) ℂ := G0_Z.map (Int.cast : ℤ → ℂ)
def G1_C : Matrix (Fin 8) (Fin 8) ℂ := Complex.I • G1_imZ.map (Int.cast : ℤ → ℂ)
def G2_C : Matrix (Fin 8) (Fin 8) ℂ := G2_Z.map (Int.cast : ℤ → ℂ)
def M8_C : Matrix (Fin 8) (Fin 8) ℂ := M8_Z.map (Int.cast : ℤ → ℂ)
def Gd8_C : Matrix (Fin 8) (Fin 8) ℂ := Complex.I • Gd8_imZ.map (Int.cast : ℤ → ℂ)
def P8_C : Matrix (Fin 8) (Fin 8) ℂ := P8_Z.map (Int.cast : ℤ → ℂ)
def PF8_C : Matrix (Fin 8) (Fin 8) ℂ := PF8_Z.map (Int.cast : ℤ → ℂ)
def S_inv_C : Matrix (Fin 8) (Fin 8) ℂ := M8_C * P8_C

def op8ByIdx_reZ : Fin 7 → Matrix (Fin 8) (Fin 8) ℤ
  | ⟨0, _⟩ => G0_Z
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => G2_Z
  | ⟨3, _⟩ => M8_Z
  | ⟨4, _⟩ => 0
  | ⟨5, _⟩ => P8_Z
  | ⟨6, _⟩ => PF8_Z

def op8ByIdx_imZ : Fin 7 → Matrix (Fin 8) (Fin 8) ℤ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => G1_imZ
  | ⟨2, _⟩ => 0
  | ⟨3, _⟩ => 0
  | ⟨4, _⟩ => Gd8_imZ
  | ⟨5, _⟩ => 0
  | ⟨6, _⟩ => 0

def op8ByIdx_C : Fin 7 → Matrix (Fin 8) (Fin 8) ℂ
  | ⟨0, _⟩ => G0_C
  | ⟨1, _⟩ => G1_C
  | ⟨2, _⟩ => G2_C
  | ⟨3, _⟩ => M8_C
  | ⟨4, _⟩ => Gd8_C
  | ⟨5, _⟩ => P8_C
  | ⟨6, _⟩ => PF8_C

-- Pad `16 x 8` matrices into `Mat16L` to reuse `Weil16.toMat16_mul` with zero boilerplate.
private def pad16x8L (L : List (List ℤ)) : Mat16L :=
  L.map fun row => row ++ List.replicate 8 0

private def matEq8L (A : Mat16L) (T : Matrix (Fin 8) (Fin 8) ℤ) : Bool :=
  (List.finRange 8).all fun i =>
    (List.finRange 8).all fun j =>
      (A.getD i.val []).getD j.val 0 == T i j

private lemma toMat16_of_matEq8L {A : Mat16L} {T : Matrix (Fin 8) (Fin 8) ℤ}
    (h : matEq8L A T = true) (i j : Fin 8) :
    toMat16 A ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ = T i j := by
  unfold matEq8L at h
  simp only [List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq] at h
  exact h i j

private def V8_rePadL : Mat16L := pad16x8L V8_reL
private def V8_imPadL : Mat16L := pad16x8L V8_imL

private def checkPad16x8L (L : List (List ℤ)) (M : Matrix (Fin 16) (Fin 8) ℤ) : Bool :=
  (List.finRange 16).all fun a =>
    (List.finRange 16).all fun b =>
      toMat16 (pad16x8L L) a b == (if hb : b.val < 8 then M a ⟨b.val, hb⟩ else 0)

private lemma of_checkPad16x8L {L : List (List ℤ)} {M : Matrix (Fin 16) (Fin 8) ℤ}
    (h : checkPad16x8L L M = true) (i j : Fin 16) :
    toMat16 (pad16x8L L) i j = if hj : j.val < 8 then M i ⟨j.val, hj⟩ else 0 := by
  unfold checkPad16x8L at h
  simp only [List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq] at h
  exact h i j

private lemma toMat16_V8_rePadL (i j : Fin 16) :
    toMat16 V8_rePadL i j = if hj : j.val < 8 then V8_re i ⟨j.val, hj⟩ else 0 :=
  of_checkPad16x8L (by decide +kernel) i j

private lemma toMat16_V8_imPadL (i j : Fin 16) :
    toMat16 V8_imPadL i j = if hj : j.val < 8 then V8_im i ⟨j.val, hj⟩ else 0 :=
  of_checkPad16x8L (by decide +kernel) i j

private lemma pad_quad_mul (AL BL : List (List ℤ))
    (VA VB : Matrix (Fin 16) (Fin 8) ℤ)
    (hA : ∀ i j : Fin 16, toMat16 (pad16x8L AL) i j = if hj : j.val < 8 then VA i ⟨j.val, hj⟩ else 0)
    (hB : ∀ i j : Fin 16, toMat16 (pad16x8L BL) i j = if hj : j.val < 8 then VB i ⟨j.val, hj⟩ else 0)
    (M : Mat16L) (i j : Fin 8) :
    toMat16 (matMulL (matTransL (pad16x8L AL)) (matMulL M (pad16x8L BL)))
      ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ =
      (VAᵀ * toMat16 M * VB) i j := by
  rw [toMat16_mul, toMat16_trans, toMat16_mul, ← Matrix.mul_assoc]
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [hB p ⟨j.val, by omega⟩]
  simp only [j.isLt, ↓reduceDIte]
  congr 1
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [hA q ⟨i.val, by omega⟩]
  simp only [i.isLt, ↓reduceDIte]

private def checkOp7L (k : Fin 7) : Bool :=
  let M := op16L k
  let MR := matMulL M V8_rePadL
  let MJ := matMulL M V8_imPadL
  let RMR := matMulL (matTransL V8_rePadL) MR
  let JMJ := matMulL (matTransL V8_imPadL) MJ
  let RMJ := matMulL (matTransL V8_rePadL) MJ
  let JMR := matMulL (matTransL V8_imPadL) MR
  matEq8L RMR (op8ByIdx_reZ k) &&
  matEq8L JMJ (op8ByIdx_reZ k) &&
  matEq8L RMJ (op8ByIdx_imZ k) &&
  matEq8L JMR (-(op8ByIdx_imZ k))

private lemma v8_iso_Z :
    V8_reᵀ * V8_re = 1 ∧ V8_imᵀ * V8_im = 1 ∧ V8_reᵀ * V8_im = 0 ∧
      V8_re * V8_reᵀ + V8_im * V8_imᵀ = 1 :=
  ⟨mat_eq_of_bool (by decide +kernel), mat_eq_of_bool (by decide +kernel),
   mat_eq_of_bool (by decide +kernel), mat_eq_of_bool (by decide +kernel)⟩

private lemma pad_quad_eq_M {AL BL : List (List ℤ)}
    {VA VB : Matrix (Fin 16) (Fin 8) ℤ}
    (hA : ∀ i j : Fin 16, toMat16 (pad16x8L AL) i j = if hj : j.val < 8 then VA i ⟨j.val, hj⟩ else 0)
    (hB : ∀ i j : Fin 16, toMat16 (pad16x8L BL) i j = if hj : j.val < 8 then VB i ⟨j.val, hj⟩ else 0)
    (M : Mat16L) (T : Matrix (Fin 8) (Fin 8) ℤ)
    (heq : matEq8L (matMulL (matTransL (pad16x8L AL)) (matMulL M (pad16x8L BL))) T = true) :
    VAᵀ * toMat16 M * VB = T := by
  ext i j
  rw [← pad_quad_mul AL BL VA VB hA hB M i j, toMat16_of_matEq8L heq i j]

private lemma op7_blocks_Z (k : Fin 7) :
    V8_reᵀ * op16ByIdx k * V8_re = op8ByIdx_reZ k ∧
    V8_imᵀ * op16ByIdx k * V8_im = op8ByIdx_reZ k ∧
    V8_reᵀ * op16ByIdx k * V8_im = op8ByIdx_imZ k ∧
    V8_imᵀ * op16ByIdx k * V8_re = -(op8ByIdx_imZ k) := by
  have hchk : checkOp7L k = true := by fin_cases k <;> decide +kernel
  unfold checkOp7L at hchk
  simp only [Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
  rw [← toMat16_op16L k]
  refine ⟨pad_quad_eq_M toMat16_V8_rePadL toMat16_V8_rePadL (op16L k) _ h1,
          pad_quad_eq_M toMat16_V8_imPadL toMat16_V8_imPadL (op16L k) _ h2,
          pad_quad_eq_M toMat16_V8_rePadL toMat16_V8_imPadL (op16L k) _ h3,
          pad_quad_eq_M toMat16_V8_imPadL toMat16_V8_rePadL (op16L k) _ h4⟩

private lemma op8_algebra_Z :
    (G0_Z * G0_Z = 1 ∧ G1_imZ * G1_imZ = -1 ∧ G2_Z * G2_Z = 1 ∧
      G0_Z * G1_imZ + G1_imZ * G0_Z = 0 ∧ G0_Z * G2_Z + G2_Z * G0_Z = 0 ∧
      G1_imZ * G2_Z + G2_Z * G1_imZ = 0) ∧
    (M8_Z * M8_Z = 1 ∧ Gd8_imZ * Gd8_imZ = 1 ∧ P8_Z * P8_Z = 1 ∧ PF8_Z * PF8_Z = 1) ∧
    (Gd8_imZ * G0_Z + G0_Z * Gd8_imZ = 0 ∧ Gd8_imZ * G1_imZ + G1_imZ * Gd8_imZ = 0 ∧
      Gd8_imZ * G2_Z + G2_Z * Gd8_imZ = 0 ∧ Gd8_imZ * M8_Z + M8_Z * Gd8_imZ = 0 ∧
      Gd8_imZ * P8_Z + P8_Z * Gd8_imZ = 0) ∧
    (M8_Z * G0_Z + G0_Z * M8_Z = 0 ∧ M8_Z * G1_imZ + G1_imZ * M8_Z = 0 ∧
      M8_Z * G2_Z + G2_Z * M8_Z = 0 ∧ M8_Z * P8_Z = P8_Z * M8_Z) ∧
    (P8_Z * G0_Z = G0_Z * P8_Z ∧ P8_Z * G1_imZ = G1_imZ * P8_Z ∧ P8_Z * G2_Z = G2_Z * P8_Z) ∧
    (S_inv_Z * S_inv_Z = 1 ∧
      S_inv_Z * G0_Z + G0_Z * S_inv_Z = 0 ∧ S_inv_Z * G1_imZ + G1_imZ * S_inv_Z = 0 ∧
      S_inv_Z * G2_Z + G2_Z * S_inv_Z = 0 ∧ S_inv_Z * M8_Z = M8_Z * S_inv_Z ∧
      S_inv_Z * Gd8_imZ = Gd8_imZ * S_inv_Z ∧ S_inv_Z * P8_Z = P8_Z * S_inv_Z ∧
      S_inv_Z * PF8_Z + PF8_Z * S_inv_Z = 0) :=
  ⟨⟨mat_eq_of_bool (by decide +kernel), mat_eq_of_bool (by decide +kernel),
    mat_eq_of_bool (by decide +kernel), mat_eq_of_bool (by decide +kernel),
    mat_eq_of_bool (by decide +kernel), mat_eq_of_bool (by decide +kernel)⟩,
   ⟨mat_eq_of_bool (by decide +kernel), mat_eq_of_bool (by decide +kernel),
    mat_eq_of_bool (by decide +kernel), mat_eq_of_bool (by decide +kernel)⟩,
   ⟨mat_eq_of_bool (by decide +kernel), mat_eq_of_bool (by decide +kernel),
    mat_eq_of_bool (by decide +kernel), mat_eq_of_bool (by decide +kernel),
    mat_eq_of_bool (by decide +kernel)⟩,
   ⟨mat_eq_of_bool (by decide +kernel), mat_eq_of_bool (by decide +kernel),
    mat_eq_of_bool (by decide +kernel), mat_eq_of_bool (by decide +kernel)⟩,
   ⟨mat_eq_of_bool (by decide +kernel), mat_eq_of_bool (by decide +kernel),
    mat_eq_of_bool (by decide +kernel)⟩,
   ⟨mat_eq_of_bool (by decide +kernel), mat_eq_of_bool (by decide +kernel),
    mat_eq_of_bool (by decide +kernel), mat_eq_of_bool (by decide +kernel),
    mat_eq_of_bool (by decide +kernel), mat_eq_of_bool (by decide +kernel),
    mat_eq_of_bool (by decide +kernel), mat_eq_of_bool (by decide +kernel)⟩⟩

private lemma inv_sqrt2_sq_C :
    (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) = (1 / 2 : ℂ) := by
  rw [← Complex.ofReal_mul, one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
  norm_num

private lemma star_inv_sqrt2_C :
    star (((1 / Real.sqrt 2 : ℝ) : ℂ)) = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.conj_ofReal]

private lemma complex_cast_matrix_conjTranspose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    (A.map (Int.cast : ℤ → ℂ))ᴴ = Aᵀ.map (Int.cast : ℤ → ℂ) := by
  ext i j
  simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]

private lemma V8_C_conjTranspose :
    V8_Cᴴ = ((1 / Real.sqrt 2 : ℝ) : ℂ) • (V8_reᵀ.map (Int.cast : ℤ → ℂ) - Complex.I • V8_imᵀ.map (Int.cast : ℤ → ℂ)) := by
  dsimp only [V8_C]
  rw [Matrix.conjTranspose_smul, star_inv_sqrt2_C, Matrix.conjTranspose_add,
    Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_I,
    complex_cast_matrix_conjTranspose, complex_cast_matrix_conjTranspose]
  simp only [neg_smul, sub_eq_add_neg]

private lemma V8_orth_C_conjTranspose :
    V8_orth_Cᴴ = ((1 / Real.sqrt 2 : ℝ) : ℂ) • (V8_reᵀ.map (Int.cast : ℤ → ℂ) + Complex.I • V8_imᵀ.map (Int.cast : ℤ → ℂ)) := by
  dsimp only [V8_orth_C]
  rw [Matrix.conjTranspose_smul, star_inv_sqrt2_C, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_I,
    complex_cast_matrix_conjTranspose, complex_cast_matrix_conjTranspose]
  simp only [neg_smul, sub_neg_eq_add]

/-- **Theorem 1 (`Cl3_16D_To_8D_InvariantBlock_And_SInv_Parity`, `CRY-409`, Read AO, `shape, not a result`):**
1. The `16 x 8` complex columns `V8_C` and `V8_orth_C` built directly from `V8_re, V8_im` are
   exact unitary complement frames (`V8_Cᴴ * V8_C = 1`, `V8_orth_Cᴴ * V8_orth_C = 1`,
   `V8_orth_Cᴴ * V8_C = 0`, `V8_C * V8_Cᴴ + V8_orth_C * V8_orth_Cᴴ = 1`).
2. All `7` `16D` operators (`cl3_16 0..2`, `M16_mass`, `G16_dwell`, `P16_par`, `PF16`) have zero
   off-block leakage `V8_orth_Cᴴ * op_C * V8_C = 0` and exact `8 x 8` projected blocks `op8ByIdx_C k`.
3. On `8D`, `{G_i, G_j} = 2 delta_{ij} I_8`, `M8_C^2 = 1`, `Gd8_C^2 = -1`, `P8_C^2 = 1`,
   `{Gd8_C, G_i} = 0`, `{Gd8_C, M8_C} = 0`, and the exact mirror-parity operator `S_inv_C = M8_C * P8_C`
   satisfies `S_inv_C^2 = 1`, `{S_inv_C, G_i} = 0` (`i = 0, 1, 2`), and
   `[S_inv_C, M8_C] = [S_inv_C, Gd8_C] = [S_inv_C, P8_C] = 0` (plus `{S_inv_C, PF8_C} = 0`). -/
theorem Cl3_16D_To_8D_InvariantBlock_And_SInv_Parity :
    (V8_Cᴴ * V8_C = 1 ∧ V8_orth_Cᴴ * V8_orth_C = 1 ∧ V8_orth_Cᴴ * V8_C = 0 ∧
      V8_C * V8_Cᴴ + V8_orth_C * V8_orth_Cᴴ = 1) ∧
    (∀ k : Fin 7,
      V8_orth_Cᴴ * (op16ByIdx k).map (Int.cast : ℤ → ℂ) * V8_C = 0 ∧
      V8_Cᴴ * (op16ByIdx k).map (Int.cast : ℤ → ℂ) * V8_C = op8ByIdx_C k) ∧
    ((∀ i j : Fin 3,
        let Gi : Matrix (Fin 8) (Fin 8) ℂ := ![G0_C, G1_C, G2_C] i
        let Gj : Matrix (Fin 8) (Fin 8) ℂ := ![G0_C, G1_C, G2_C] j
        Gi * Gj + Gj * Gi = (if i = j then (2 : ℂ) else 0) • 1) ∧
      M8_C ^ 2 = 1 ∧ Gd8_C ^ 2 = -1 ∧ P8_C ^ 2 = 1 ∧ PF8_C ^ 2 = 1 ∧
      (∀ i : Fin 3,
        let Gi : Matrix (Fin 8) (Fin 8) ℂ := ![G0_C, G1_C, G2_C] i
        Gd8_C * Gi + Gi * Gd8_C = 0) ∧
      Gd8_C * M8_C + M8_C * Gd8_C = 0) ∧
    (S_inv_C ^ 2 = 1 ∧
      (∀ i : Fin 3,
        let Gi : Matrix (Fin 8) (Fin 8) ℂ := ![G0_C, G1_C, G2_C] i
        S_inv_C * Gi + Gi * S_inv_C = 0) ∧
      S_inv_C * M8_C = M8_C * S_inv_C ∧
      S_inv_C * Gd8_C = Gd8_C * S_inv_C ∧
      S_inv_C * P8_C = P8_C * S_inv_C ∧
      S_inv_C * PF8_C + PF8_C * S_inv_C = 0) := by
  obtain ⟨hRR, hJJ, hRJ, hcomp⟩ := v8_iso_Z
  have hJR : V8_imᵀ * V8_re = 0 := by
    have ht := congrArg Matrix.transpose hRJ
    simpa [Matrix.transpose_mul, Matrix.transpose_zero] using ht
  have hscale : (1 / 2 : ℂ) • (2 : ℂ) • (1 : Matrix (Fin 8) (Fin 8) ℂ) = 1 := by
    rw [smul_smul]; norm_num
  have hV8_unit : V8_Cᴴ * V8_C = 1 := by
    rw [V8_C_conjTranspose, V8_C, Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_sqrt2_sq_C]
    have hmul : (V8_reᵀ.map (Int.cast : ℤ → ℂ) - Complex.I • V8_imᵀ.map (Int.cast : ℤ → ℂ)) *
        (V8_re.map (Int.cast : ℤ → ℂ) + Complex.I • V8_im.map (Int.cast : ℤ → ℂ)) = (2 : ℂ) • 1 := by
      simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_sub, smul_smul]
      rw [← intCast_matrix_mul, ← intCast_matrix_mul, ← intCast_matrix_mul, ← intCast_matrix_mul,
        hRR, hJJ, hRJ, hJR, intCast_matrix_one, intCast_matrix_zero, Complex.I_mul_I]
      ext i j; simp; ring
    rw [hmul, hscale]
  have hV8o_unit : V8_orth_Cᴴ * V8_orth_C = 1 := by
    rw [V8_orth_C_conjTranspose, V8_orth_C, Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_sqrt2_sq_C]
    have hmul : (V8_reᵀ.map (Int.cast : ℤ → ℂ) + Complex.I • V8_imᵀ.map (Int.cast : ℤ → ℂ)) *
        (V8_re.map (Int.cast : ℤ → ℂ) - Complex.I • V8_im.map (Int.cast : ℤ → ℂ)) = (2 : ℂ) • 1 := by
      simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul]
      rw [← intCast_matrix_mul, ← intCast_matrix_mul, ← intCast_matrix_mul, ← intCast_matrix_mul,
        hRR, hJJ, hRJ, hJR, intCast_matrix_one, intCast_matrix_zero, Complex.I_mul_I]
      ext i j; simp; ring
    rw [hmul, hscale]
  have hV8o_orth : V8_orth_Cᴴ * V8_C = 0 := by
    rw [V8_orth_C_conjTranspose, V8_C, Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_sqrt2_sq_C]
    have hmul : (V8_reᵀ.map (Int.cast : ℤ → ℂ) + Complex.I • V8_imᵀ.map (Int.cast : ℤ → ℂ)) *
        (V8_re.map (Int.cast : ℤ → ℂ) + Complex.I • V8_im.map (Int.cast : ℤ → ℂ)) = 0 := by
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul]
      rw [← intCast_matrix_mul, ← intCast_matrix_mul, ← intCast_matrix_mul, ← intCast_matrix_mul,
        hRR, hJJ, hRJ, hJR, intCast_matrix_one, intCast_matrix_zero, Complex.I_mul_I]
      ext i j; simp
    rw [hmul, smul_zero]
  have hcomp_C : V8_C * V8_Cᴴ + V8_orth_C * V8_orth_Cᴴ = 1 := by
    rw [V8_C_conjTranspose, V8_orth_C_conjTranspose, V8_C, V8_orth_C,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_sqrt2_sq_C, ← smul_add]
    have hsum : (V8_re.map (Int.cast : ℤ → ℂ) + Complex.I • V8_im.map (Int.cast : ℤ → ℂ)) *
          (V8_reᵀ.map (Int.cast : ℤ → ℂ) - Complex.I • V8_imᵀ.map (Int.cast : ℤ → ℂ)) +
        (V8_re.map (Int.cast : ℤ → ℂ) - Complex.I • V8_im.map (Int.cast : ℤ → ℂ)) *
          (V8_reᵀ.map (Int.cast : ℤ → ℂ) + Complex.I • V8_imᵀ.map (Int.cast : ℤ → ℂ)) =
        (2 : ℂ) • 1 := by
      have hc : (V8_re * V8_reᵀ + V8_im * V8_imᵀ).map (Int.cast : ℤ → ℂ) = 1 := by
        rw [hcomp, intCast_matrix_one]
      rw [intCast_matrix_add, intCast_matrix_mul, intCast_matrix_mul] at hc
      simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub,
        Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_sub, smul_smul, Complex.I_mul_I]
      ext i j
      have hcij := congrFun (congrFun hc i) j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply] at hcij ⊢
      linear_combination (2 : ℂ) * hcij
    rw [hsum, smul_smul]
    norm_num
  have hblk : ∀ k : Fin 7,
      V8_orth_Cᴴ * (op16ByIdx k).map (Int.cast : ℤ → ℂ) * V8_C = 0 ∧
      V8_Cᴴ * (op16ByIdx k).map (Int.cast : ℤ → ℂ) * V8_C = op8ByIdx_C k := by
    intro k
    obtain ⟨h1, h2, h3, h4⟩ := op7_blocks_Z k
    have h1c := congrArg (Matrix.map · (Int.cast : ℤ → ℂ)) h1
    have h2c := congrArg (Matrix.map · (Int.cast : ℤ → ℂ)) h2
    have h3c := congrArg (Matrix.map · (Int.cast : ℤ → ℂ)) h3
    have h4c := congrArg (Matrix.map · (Int.cast : ℤ → ℂ)) h4
    rw [intCast_matrix_mul, intCast_matrix_mul, intCast_matrix_transpose] at h1c h2c h3c h4c
    rw [intCast_matrix_neg] at h4c
    set MC := (op16ByIdx k).map (Int.cast : ℤ → ℂ)
    set RC := V8_re.map (Int.cast : ℤ → ℂ)
    set JC := V8_im.map (Int.cast : ℤ → ℂ)
    have hzero : V8_orth_Cᴴ * MC * V8_C = 0 := by
      rw [V8_orth_C_conjTranspose, V8_C, intCast_matrix_transpose, intCast_matrix_transpose,
        Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_sqrt2_sq_C]
      have hz : (RCᵀ + Complex.I • JCᵀ) * MC * (RC + Complex.I • JC) = 0 := by
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul]
        rw [h1c, h3c, h4c, h2c, Complex.I_mul_I]
        ext i j; simp
      rw [hz, smul_zero]
    have hproj : V8_Cᴴ * MC * V8_C = op8ByIdx_C k := by
      rw [V8_C_conjTranspose, V8_C, intCast_matrix_transpose, intCast_matrix_transpose,
        Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_sqrt2_sq_C]
      have hp : (RCᵀ - Complex.I • JCᵀ) * MC * (RC + Complex.I • JC) =
          (2 : ℂ) • op8ByIdx_C k := by
        simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_sub, smul_smul]
        rw [h1c, h3c, h4c, h2c, Complex.I_mul_I]
        fin_cases k
        all_goals
          · simp [op8ByIdx_C, op8ByIdx_reZ, op8ByIdx_imZ, G0_C, G1_C, G2_C, M8_C, Gd8_C, P8_C, PF8_C]
            ext i j; simp; ring
      rw [hp, smul_smul]
      norm_num
    exact ⟨hzero, hproj⟩
  obtain ⟨⟨hG0sq, hG1sq, hG2sq, hG01, hG02, hG12⟩,
    ⟨hMsq, hGdsq, hPsq, hPFsq⟩,
    ⟨hGdG0, hGdG1, hGdG2, hGdM, hGdP⟩,
    ⟨hMG0, hMG1, hMG2, hMP⟩,
    ⟨hPG0, hPG1, hPG2⟩,
    ⟨hSsq, hSG0, hSG1, hSG2, hSM, hSGd, hSP, hSPF⟩⟩ := op8_algebra_Z
  have hG_cl3 : ∀ i j : Fin 3,
      let Gi : Matrix (Fin 8) (Fin 8) ℂ := ![G0_C, G1_C, G2_C] i
      let Gj : Matrix (Fin 8) (Fin 8) ℂ := ![G0_C, G1_C, G2_C] j
      Gi * Gj + Gj * Gi = (if i = j then (2 : ℂ) else 0) • 1 := by
    intro i j
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ =>
      change G0_C * G0_C + G0_C * G0_C = (2 : ℂ) • 1
      rw [G0_C, ← intCast_matrix_mul, ← intCast_matrix_add,
        show G0_Z * G0_Z + G0_Z * G0_Z = (2 : ℤ) • 1 from by rw [hG0sq, two_smul],
        intCast_matrix_smul, intCast_matrix_one]; simp
    | ⟨0, _⟩, ⟨1, _⟩ =>
      change G0_C * G1_C + G1_C * G0_C = (0 : ℂ) • 1
      rw [G0_C, G1_C, Matrix.mul_smul, Matrix.smul_mul, ← smul_add,
        ← intCast_matrix_mul, ← intCast_matrix_mul, ← intCast_matrix_add, hG01,
        intCast_matrix_zero, smul_zero, zero_smul]
    | ⟨0, _⟩, ⟨2, _⟩ =>
      change G0_C * G2_C + G2_C * G0_C = (0 : ℂ) • 1
      rw [G0_C, G2_C, ← intCast_matrix_mul, ← intCast_matrix_mul, ← intCast_matrix_add, hG02,
        intCast_matrix_zero, zero_smul]
    | ⟨1, _⟩, ⟨0, _⟩ =>
      change G1_C * G0_C + G0_C * G1_C = (0 : ℂ) • 1
      rw [G0_C, G1_C, Matrix.mul_smul, Matrix.smul_mul, ← smul_add,
        ← intCast_matrix_mul, ← intCast_matrix_mul, ← intCast_matrix_add,
        show G1_imZ * G0_Z + G0_Z * G1_imZ = 0 from by rw [add_comm, hG01],
        intCast_matrix_zero, smul_zero, zero_smul]
    | ⟨1, _⟩, ⟨1, _⟩ =>
      change G1_C * G1_C + G1_C * G1_C = (2 : ℂ) • 1
      rw [G1_C, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I,
        ← intCast_matrix_mul, hG1sq, intCast_matrix_neg, intCast_matrix_one]
      ext a b; by_cases hab : a = b <;> simp [hab]; ring
    | ⟨1, _⟩, ⟨2, _⟩ =>
      change G1_C * G2_C + G2_C * G1_C = (0 : ℂ) • 1
      rw [G1_C, G2_C, Matrix.mul_smul, Matrix.smul_mul, ← smul_add,
        ← intCast_matrix_mul, ← intCast_matrix_mul, ← intCast_matrix_add, hG12,
        intCast_matrix_zero, smul_zero, zero_smul]
    | ⟨2, _⟩, ⟨0, _⟩ =>
      change G2_C * G0_C + G0_C * G2_C = (0 : ℂ) • 1
      rw [G0_C, G2_C, ← intCast_matrix_mul, ← intCast_matrix_mul, ← intCast_matrix_add,
        show G2_Z * G0_Z + G0_Z * G2_Z = 0 from by rw [add_comm, hG02],
        intCast_matrix_zero, zero_smul]
    | ⟨2, _⟩, ⟨1, _⟩ =>
      change G2_C * G1_C + G1_C * G2_C = (0 : ℂ) • 1
      rw [G1_C, G2_C, Matrix.mul_smul, Matrix.smul_mul, ← smul_add,
        ← intCast_matrix_mul, ← intCast_matrix_mul, ← intCast_matrix_add,
        show G2_Z * G1_imZ + G1_imZ * G2_Z = 0 from by rw [add_comm, hG12],
        intCast_matrix_zero, smul_zero, zero_smul]
    | ⟨2, _⟩, ⟨2, _⟩ =>
      change G2_C * G2_C + G2_C * G2_C = (2 : ℂ) • 1
      rw [G2_C, ← intCast_matrix_mul, ← intCast_matrix_add,
        show G2_Z * G2_Z + G2_Z * G2_Z = (2 : ℤ) • 1 from by rw [hG2sq, two_smul],
        intCast_matrix_smul, intCast_matrix_one]; simp
  have hM_sq : M8_C ^ 2 = 1 := by
    rw [pow_two, M8_C, ← intCast_matrix_mul, hMsq, intCast_matrix_one]
  have hGd_sq : Gd8_C ^ 2 = -1 := by
    rw [pow_two, Gd8_C, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I,
      ← intCast_matrix_mul, hGdsq, intCast_matrix_one, neg_one_smul]
  have hP_sq : P8_C ^ 2 = 1 := by
    rw [pow_two, P8_C, ← intCast_matrix_mul, hPsq, intCast_matrix_one]
  have hPF_sq : PF8_C ^ 2 = 1 := by
    rw [pow_two, PF8_C, ← intCast_matrix_mul, hPFsq, intCast_matrix_one]
  have hGd_G : ∀ i : Fin 3,
      let Gi : Matrix (Fin 8) (Fin 8) ℂ := ![G0_C, G1_C, G2_C] i
      Gd8_C * Gi + Gi * Gd8_C = 0 := by
    intro i
    match i with
    | ⟨0, _⟩ =>
      change Gd8_C * G0_C + G0_C * Gd8_C = 0
      rw [Gd8_C, G0_C, Matrix.smul_mul, Matrix.mul_smul, ← smul_add,
        ← intCast_matrix_mul, ← intCast_matrix_mul, ← intCast_matrix_add, hGdG0,
        intCast_matrix_zero, smul_zero]
    | ⟨1, _⟩ =>
      change Gd8_C * G1_C + G1_C * Gd8_C = 0
      rw [Gd8_C, G1_C, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← smul_add,
        ← intCast_matrix_mul, ← intCast_matrix_mul, ← intCast_matrix_add, hGdG1,
        intCast_matrix_zero, smul_zero]
    | ⟨2, _⟩ =>
      change Gd8_C * G2_C + G2_C * Gd8_C = 0
      rw [Gd8_C, G2_C, Matrix.smul_mul, Matrix.mul_smul, ← smul_add,
        ← intCast_matrix_mul, ← intCast_matrix_mul, ← intCast_matrix_add, hGdG2,
        intCast_matrix_zero, smul_zero]
  have hGd_M : Gd8_C * M8_C + M8_C * Gd8_C = 0 := by
    rw [Gd8_C, M8_C, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, ← intCast_matrix_mul,
      ← intCast_matrix_mul, ← intCast_matrix_add, hGdM, intCast_matrix_zero, smul_zero]
  have hS_C_eq : S_inv_C = S_inv_Z.map (Int.cast : ℤ → ℂ) := by
    rw [S_inv_C, S_inv_Z, M8_C, P8_C, intCast_matrix_mul]
  have hS_sq : S_inv_C ^ 2 = 1 := by
    rw [pow_two, hS_C_eq, ← intCast_matrix_mul, hSsq, intCast_matrix_one]
  have hS_G : ∀ i : Fin 3,
      let Gi : Matrix (Fin 8) (Fin 8) ℂ := ![G0_C, G1_C, G2_C] i
      S_inv_C * Gi + Gi * S_inv_C = 0 := by
    intro i
    match i with
    | ⟨0, _⟩ =>
      change S_inv_C * G0_C + G0_C * S_inv_C = 0
      rw [hS_C_eq, G0_C, ← intCast_matrix_mul, ← intCast_matrix_mul, ← intCast_matrix_add, hSG0,
        intCast_matrix_zero]
    | ⟨1, _⟩ =>
      change S_inv_C * G1_C + G1_C * S_inv_C = 0
      rw [hS_C_eq, G1_C, Matrix.mul_smul, Matrix.smul_mul, ← smul_add,
        ← intCast_matrix_mul, ← intCast_matrix_mul, ← intCast_matrix_add, hSG1,
        intCast_matrix_zero, smul_zero]
    | ⟨2, _⟩ =>
      change S_inv_C * G2_C + G2_C * S_inv_C = 0
      rw [hS_C_eq, G2_C, ← intCast_matrix_mul, ← intCast_matrix_mul, ← intCast_matrix_add, hSG2,
        intCast_matrix_zero]
  have hS_comm :
      S_inv_C * M8_C = M8_C * S_inv_C ∧
      S_inv_C * Gd8_C = Gd8_C * S_inv_C ∧
      S_inv_C * P8_C = P8_C * S_inv_C ∧
      S_inv_C * PF8_C + PF8_C * S_inv_C = 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [hS_C_eq, M8_C, ← intCast_matrix_mul, hSM]
    · simp only [hS_C_eq, Gd8_C, Matrix.smul_mul, Matrix.mul_smul, ← intCast_matrix_mul, hSGd]
    · simp only [hS_C_eq, P8_C, ← intCast_matrix_mul, hSP]
    · rw [hS_C_eq, PF8_C, ← intCast_matrix_mul, ← intCast_matrix_mul, ← intCast_matrix_add, hSPF,
        intCast_matrix_zero]
  exact ⟨⟨hV8_unit, hV8o_unit, hV8o_orth, hcomp_C⟩, hblk,
    ⟨hG_cl3, hM_sq, hGd_sq, hP_sq, hPF_sq, hGd_G, hGd_M⟩,
    ⟨hS_sq, hS_G, hS_comm.1, hS_comm.2.1, hS_comm.2.2.1, hS_comm.2.2.2⟩⟩

/-! ## §2 Universal `(S1)` Householder-to-2-Step Wave Equivalence & `A_3` / `BCC` Instantiations (`CRY-409`, Read AO) -/

/-- General symmetric finite multigraph `(V, E, srcE, dstE, rev, ew)` over `[CommRing R]`:
unifies simple symmetric-weight graphs (`E = V × V`, `ew (x, y) = w x y`) and the `200`-edge
`240`-root `Q(E_8)/Q(D_5) = A_3^*` `BCC` multigraph simultaneously. -/
structure SymMultigraph (V E R : Type*) [CommRing R] where
  srcE : E → V
  dstE : E → V
  rev : E → E
  rev_invol : ∀ e, rev (rev e) = e
  src_rev : ∀ e, srcE (rev e) = dstE e
  ew : E → R
  ew_rev : ∀ e, ew (rev e) = ew e

lemma SymMultigraph.dst_rev {V E R : Type*} [CommRing R] (G : SymMultigraph V E R) (e : E) :
    G.dstE (G.rev e) = G.srcE e := by
  simpa [G.rev_invol e] using (G.src_rev (G.rev e)).symm

def rEdgeS1 {V E R : Type*} [Fintype E] [DecidableEq V] [CommRing R]
    (G : SymMultigraph V E R) (k : R) (b : E → R) (h : V → R) (x : V) : R :=
  (∑ e : E, if G.srcE e = x then G.ew e * b e else 0) + k * h x

def stepEdgeS1 {V E R : Type*} [Fintype E] [DecidableEq V] [CommRing R]
    (G : SymMultigraph V E R) (k : R) (δ : V → R) (st : (E → R) × (V → R)) :
    (E → R) × (V → R) :=
  let r := rEdgeS1 G k st.1 st.2
  (fun e => 2 * r (G.dstE e) - st.1 (G.rev e), fun x => 2 * r x - st.2 x + δ x)

def trajEdgeS1 {V E R : Type*} [Fintype E] [DecidableEq V] [CommRing R]
    (G : SymMultigraph V E R) (k : R) (δ : ℕ → V → R) : ℕ → (E → R) × (V → R)
  | 0 => (0, 0)
  | t + 1 => stepEdgeS1 G k (δ t) (trajEdgeS1 G k δ t)

def rTrajEdgeS1 {V E R : Type*} [Fintype E] [DecidableEq V] [CommRing R]
    (G : SymMultigraph V E R) (k : R) (δ : ℕ → V → R) (t : ℕ) : V → R :=
  let st := trajEdgeS1 G k δ t
  rEdgeS1 G k st.1 st.2

def ufTrajEdgeS1 {V E R : Type*} [Fintype E] [DecidableEq V] [CommRing R]
    (G : SymMultigraph V E R) (k : R) (δ : ℕ → V → R) : ℕ → V → R
  | 0 => 0
  | t + 1 => fun x => ufTrajEdgeS1 G k δ t x + rTrajEdgeS1 G k δ t x

def energyEdgeS1 {V E R : Type*} [Fintype V] [Fintype E] [CommRing R]
    (G : SymMultigraph V E R) (k : R) (b : E → R) (h : V → R) : R :=
  (∑ e : E, G.ew e * (b e) ^ 2) + k * ∑ x : V, (h x) ^ 2

def waveEdgeU {V E R : Type*} [Fintype E] [DecidableEq V] [CommRing R]
    (G : SymMultigraph V E R) (k : R) (src : ℕ → V → R) : ℕ → V → R
  | 0 => 0
  | 1 => 0
  | t + 2 => fun x =>
      2 * (∑ e : E, if G.srcE e = x then G.ew e * waveEdgeU G k src (t + 1) (G.dstE e) else 0) +
        2 * k * waveEdgeU G k src (t + 1) x - waveEdgeU G k src t x + src t x

/-- Build a `SymMultigraph` from symmetric node weights `w : V → V → R`. -/
def symWeightedGraph {V R : Type*} [CommRing R]
    (w : V → V → R) (hsymm : ∀ x y, w x y = w y x) : SymMultigraph V (V × V) R where
  srcE := Prod.fst
  dstE := Prod.snd
  rev := Prod.swap
  rev_invol := fun ⟨_, _⟩ => rfl
  src_rev := fun ⟨_, _⟩ => rfl
  ew := fun ⟨x, y⟩ => w x y
  ew_rev := fun ⟨x, y⟩ => (hsymm x y).symm

def rWeightedS1 {V R : Type*} [Fintype V] [CommRing R]
    (w : V → V → R) (k : R) (b : V × V → R) (h : V → R) (x : V) : R :=
  (∑ y : V, w x y * b (x, y)) + k * h x

def stepWeightedS1 {V R : Type*} [Fintype V] [CommRing R]
    (w : V → V → R) (k : R) (δ : V → R) (st : (V × V → R) × (V → R)) :
    (V × V → R) × (V → R) :=
  let r := rWeightedS1 w k st.1 st.2
  (fun (x, y) => 2 * r y - st.1 (y, x), fun x => 2 * r x - st.2 x + δ x)

def trajWeightedS1 {V R : Type*} [Fintype V] [CommRing R]
    (w : V → V → R) (k : R) (δ : ℕ → V → R) : ℕ → (V × V → R) × (V → R)
  | 0 => (0, 0)
  | t + 1 => stepWeightedS1 w k (δ t) (trajWeightedS1 w k δ t)

def ufWeightedS1 {V R : Type*} [Fintype V] [CommRing R]
    (w : V → V → R) (k : R) (δ : ℕ → V → R) : ℕ → V → R
  | 0 => 0
  | t + 1 => fun x => ufWeightedS1 w k δ t x +
      let st := trajWeightedS1 w k δ t
      rWeightedS1 w k st.1 st.2 x

def waveWeightedU {V R : Type*} [Fintype V] [CommRing R]
    (w : V → V → R) (k : R) (src : ℕ → V → R) : ℕ → V → R
  | 0 => 0
  | 1 => 0
  | t + 2 => fun x =>
      2 * (∑ y : V, w x y * waveWeightedU w k src (t + 1) y) +
        2 * k * waveWeightedU w k src (t + 1) x - waveWeightedU w k src t x + src t x

def energyWeightedS1 {V R : Type*} [Fintype V] [CommRing R]
    (w : V → V → R) (k : R) (b : V × V → R) (h : V → R) : R :=
  (∑ x : V, ∑ y : V, w x y * (b (x, y)) ^ 2) + k * ∑ x : V, (h x) ^ 2

private lemma rEdge_eq_rWeighted {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    (w : V → V → R) (hsymm : ∀ x y, w x y = w y x) (k : R) (b : V × V → R) (h : V → R) (x : V) :
    rEdgeS1 (symWeightedGraph w hsymm) k b h x = rWeightedS1 w k b h x := by
  unfold rEdgeS1 rWeightedS1 symWeightedGraph
  congr 1
  rw [Fintype.sum_prod_type]
  refine (Finset.sum_eq_single x ?_ ?_).trans ?_
  · intro x' _ hx'
    refine Finset.sum_eq_zero fun y _ => ?_
    simp only [hx', ↓reduceIte]
  · intro hx; exact (hx (Finset.mem_univ x)).elim
  · refine Finset.sum_congr rfl fun y _ => ?_
    simp only [↓reduceIte]

private lemma trajEdge_eq_trajWeighted {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    (w : V → V → R) (hsymm : ∀ x y, w x y = w y x) (k : R) (δ : ℕ → V → R) (t : ℕ) :
    trajEdgeS1 (symWeightedGraph w hsymm) k δ t = trajWeightedS1 w k δ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
      simp only [trajEdgeS1, trajWeightedS1, ih, stepEdgeS1, stepWeightedS1]
      have hr : rEdgeS1 (symWeightedGraph w hsymm) k (trajWeightedS1 w k δ t).1 (trajWeightedS1 w k δ t).2 =
          rWeightedS1 w k (trajWeightedS1 w k δ t).1 (trajWeightedS1 w k δ t).2 := by
        funext x; exact rEdge_eq_rWeighted w hsymm k _ _ x
      rw [hr]
      rfl

private lemma ufEdge_eq_ufWeighted {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    (w : V → V → R) (hsymm : ∀ x y, w x y = w y x) (k : R) (δ : ℕ → V → R) (t : ℕ) :
    ufTrajEdgeS1 (symWeightedGraph w hsymm) k δ t = ufWeightedS1 w k δ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
      simp only [ufTrajEdgeS1, ufWeightedS1, ih, rTrajEdgeS1, trajEdge_eq_trajWeighted, rEdge_eq_rWeighted]

private lemma waveEdge_eq_waveWeighted {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    (w : V → V → R) (hsymm : ∀ x y, w x y = w y x) (k : R) (src : ℕ → V → R) (t : ℕ) :
    waveEdgeU (symWeightedGraph w hsymm) k src t = waveWeightedU w k src t := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
      rcases t with _ | _ | t
      · rfl
      · rfl
      · have ih1 := ih (t + 1) (by omega)
        have ih0 := ih t (by omega)
        funext x
        dsimp only [waveEdgeU, waveWeightedU]
        rw [ih1, ih0]
        have hsum_eq :
            (∑ e : V × V, if (symWeightedGraph w hsymm).srcE e = x then
                (symWeightedGraph w hsymm).ew e * waveWeightedU w k src (t + 1) ((symWeightedGraph w hsymm).dstE e)
              else 0) =
              ∑ y : V, w x y * waveWeightedU w k src (t + 1) y := by
          dsimp only [symWeightedGraph]
          rw [Fintype.sum_prod_type]
          refine (Finset.sum_eq_single x (fun x' _ hx' => Finset.sum_eq_zero fun y _ => by simp [hx'])
            (fun hx => (hx (Finset.mem_univ x)).elim)).trans ?_
          exact Finset.sum_congr rfl fun y _ => by simp
        rw [hsum_eq]

private lemma edge_r_two_step_recurrence {V E R : Type*} [Fintype E] [DecidableEq V] [CommRing R]
    (G : SymMultigraph V E R) (k : R) (hsum : ∀ x : V, (∑ e : E, if G.srcE e = x then G.ew e else 0) = 1 - k)
    (δ0 δ1 : V → R) (b0 : E → R) (h0 : V → R) (x : V) :
    let st1 := stepEdgeS1 G k δ0 (b0, h0)
    let st2 := stepEdgeS1 G k δ1 st1
    let r0 := rEdgeS1 G k b0 h0
    let r1 := rEdgeS1 G k st1.1 st1.2
    let r2 := rEdgeS1 G k st2.1 st2.2
    r2 x + r0 x = 2 * (∑ e : E, if G.srcE e = x then G.ew e * r1 (G.dstE e) else 0) +
      2 * k * r1 x + k * (δ1 x - δ0 x) := by
  intro st1 st2 r0 r1 r2
  have hb2 : ∀ e : E, st2.1 e = 2 * r1 (G.dstE e) - 2 * r0 (G.srcE e) + b0 e := fun e => by
    dsimp only [st2, st1, stepEdgeS1, r1, r0]
    rw [G.dst_rev e, G.rev_invol e]
    ring
  have hsum_b2 : (∑ e : E, if G.srcE e = x then G.ew e * st2.1 e else 0) =
      2 * (∑ e : E, if G.srcE e = x then G.ew e * r1 (G.dstE e) else 0) -
        2 * (1 - k) * r0 x + (∑ e : E, if G.srcE e = x then G.ew e * b0 e else 0) := by
    have hsplit : ∀ e : E,
        (if G.srcE e = x then G.ew e * st2.1 e else 0) =
          (if G.srcE e = x then 2 * (G.ew e * r1 (G.dstE e)) else 0) -
            (if G.srcE e = x then G.ew e * (2 * r0 x) else 0) +
              (if G.srcE e = x then G.ew e * b0 e else 0) := fun e => by
      by_cases he : G.srcE e = x
      · simp only [he, ↓reduceIte, hb2 e]; ring
      · simp only [he, ↓reduceIte]; ring
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h1 : (∑ e : E, if G.srcE e = x then 2 * (G.ew e * r1 (G.dstE e)) else 0) =
        2 * (∑ e : E, if G.srcE e = x then G.ew e * r1 (G.dstE e) else 0) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun e _ => by split_ifs <;> ring
    have h2 : (∑ e : E, if G.srcE e = x then G.ew e * (2 * r0 x) else 0) =
        2 * (1 - k) * r0 x := by
      calc (∑ e : E, if G.srcE e = x then G.ew e * (2 * r0 x) else 0)
          = ∑ e : E, (if G.srcE e = x then G.ew e else 0) * (2 * r0 x) := by
              exact Finset.sum_congr rfl fun e _ => by split_ifs <;> ring
        _ = (∑ e : E, if G.srcE e = x then G.ew e else 0) * (2 * r0 x) := by
              rw [← Finset.sum_mul]
        _ = (1 - k) * (2 * r0 x) := by rw [hsum x]
        _ = 2 * (1 - k) * r0 x := by ring
    rw [h1, h2]
  have hh2 : st2.2 x = 2 * r1 x - 2 * r0 x + h0 x + (δ1 x - δ0 x) := by
    dsimp only [st2, st1, stepEdgeS1, r1, r0]
    ring
  dsimp only [r2, rEdgeS1]
  rw [hsum_b2, hh2]
  dsimp only [r0, rEdgeS1]
  ring

private lemma edge_energy_step {V E R : Type*} [Fintype V] [Fintype E] [DecidableEq V] [CommRing R]
    (G : SymMultigraph V E R) (k : R) (hsum : ∀ x : V, (∑ e : E, if G.srcE e = x then G.ew e else 0) = 1 - k)
    (b : E → R) (h : V → R) :
    let st := stepEdgeS1 G k 0 (b, h)
    energyEdgeS1 G k st.1 st.2 = energyEdgeS1 G k b h := by
  intro st
  let hrev_equiv : E ≃ E := ⟨G.rev, G.rev, G.rev_invol, G.rev_invol⟩
  have he_sum : (∑ e : E, G.ew e * (st.1 e) ^ 2) =
      ∑ x : V, ∑ e : E, if G.srcE e = x then G.ew e * (2 * rEdgeS1 G k b h x - b e) ^ 2 else 0 := by
    calc (∑ e : E, G.ew e * (st.1 e) ^ 2)
        = ∑ e : E, G.ew (G.rev e) * (st.1 (G.rev e)) ^ 2 :=
            (Equiv.sum_comp hrev_equiv (fun e : E => G.ew e * (st.1 e) ^ 2)).symm
      _ = ∑ e : E, G.ew e * (2 * rEdgeS1 G k b h (G.srcE e) - b e) ^ 2 := by
            refine Finset.sum_congr rfl fun e _ => ?_
            dsimp only [st, stepEdgeS1]
            rw [G.ew_rev e, G.dst_rev e, G.rev_invol e]
      _ = ∑ e : E, ∑ x : V, if G.srcE e = x then G.ew e * (2 * rEdgeS1 G k b h x - b e) ^ 2 else 0 := by
            refine Finset.sum_congr rfl fun e _ => ?_
            rw [Finset.sum_ite_eq Finset.univ (G.srcE e) (fun x => G.ew e * (2 * rEdgeS1 G k b h x - b e) ^ 2)]
            simp
      _ = ∑ x : V, ∑ e : E, if G.srcE e = x then G.ew e * (2 * rEdgeS1 G k b h x - b e) ^ 2 else 0 :=
            Finset.sum_comm
  have hb_sum : (∑ e : E, G.ew e * (b e) ^ 2) =
      ∑ x : V, ∑ e : E, if G.srcE e = x then G.ew e * (b e) ^ 2 else 0 := by
    calc (∑ e : E, G.ew e * (b e) ^ 2)
        = ∑ e : E, ∑ x : V, if G.srcE e = x then G.ew e * (b e) ^ 2 else 0 := by
            refine Finset.sum_congr rfl fun e _ => ?_
            rw [Finset.sum_ite_eq Finset.univ (G.srcE e) (fun _ => G.ew e * (b e) ^ 2)]
            simp
      _ = _ := Finset.sum_comm
  dsimp only [energyEdgeS1]
  rw [he_sum, hb_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  set rx := rEdgeS1 G k b h x
  have hsq : ∀ e : E,
      (if G.srcE e = x then G.ew e * (2 * rx - b e) ^ 2 else 0) =
        (if G.srcE e = x then G.ew e else 0) * (4 * rx ^ 2) -
          4 * rx * (if G.srcE e = x then G.ew e * b e else 0) +
            (if G.srcE e = x then G.ew e * (b e) ^ 2 else 0) := fun e => by
    by_cases he : G.srcE e = x <;> simp only [he, ↓reduceIte] <;> ring
  simp_rw [hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hsum x]
  have hstub : st.2 x = 2 * rx - h x := by dsimp only [st, stepEdgeS1, rx]; simp
  rw [hstub]
  have hrdef : (∑ e : E, if G.srcE e = x then G.ew e * b e else 0) = rx - k * h x := by
    dsimp only [rx, rEdgeS1]; ring
  rw [hrdef]
  ring

private lemma edge_telescope_wave {V E R : Type*} [Fintype E] [DecidableEq V] [CommRing R]
    (G : SymMultigraph V E R) (k : R) (hsum : ∀ x : V, (∑ e : E, if G.srcE e = x then G.ew e else 0) = 1 - k)
    (δ : ℕ → V → R) :
    ∀ (t : ℕ) (x : V),
      ufTrajEdgeS1 G k δ (t + 2) x + ufTrajEdgeS1 G k δ t x =
        2 * (∑ e : E, if G.srcE e = x then G.ew e * ufTrajEdgeS1 G k δ (t + 1) (G.dstE e) else 0) +
          2 * k * ufTrajEdgeS1 G k δ (t + 1) x + k * δ t x
  | 0, x => by
      have hr0 : ∀ y, rTrajEdgeS1 G k δ 0 y = 0 := fun y => by
        simp [rTrajEdgeS1, trajEdgeS1, rEdgeS1]
      have h1 : trajEdgeS1 G k δ 1 = (0, δ 0) := by
        simp only [trajEdgeS1, stepEdgeS1]
        have hr0f : rEdgeS1 G k (0 : E → R) 0 = 0 := by
          funext y; simp [rEdgeS1]
        refine Prod.ext (funext fun e => ?_) (funext fun y => ?_) <;> simp [hr0f]
      have hr1 : rTrajEdgeS1 G k δ 1 x = k * δ 0 x := by
        simp [rTrajEdgeS1, h1, rEdgeS1]
      simp [ufTrajEdgeS1, hr0, hr1]
  | t + 1, x => by
      have ih := edge_telescope_wave G k hsum δ t x
      have hrec := edge_r_two_step_recurrence G k hsum (δ t) (δ (t + 1))
        (trajEdgeS1 G k δ t).1 (trajEdgeS1 G k δ t).2 x
      have hsplit_e : (∑ e : E, if G.srcE e = x then G.ew e * ufTrajEdgeS1 G k δ (t + 2) (G.dstE e) else 0) =
          (∑ e : E, if G.srcE e = x then G.ew e * ufTrajEdgeS1 G k δ (t + 1) (G.dstE e) else 0) +
            (∑ e : E, if G.srcE e = x then G.ew e * rTrajEdgeS1 G k δ (t + 1) (G.dstE e) else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun e _ => ?_
        by_cases he : G.srcE e = x
        · simp only [he, ↓reduceIte, ufTrajEdgeS1]; ring
        · simp only [he, ↓reduceIte, zero_add]
      rw [hsplit_e]
      have hL1 : ufTrajEdgeS1 G k δ (t + 3) x = ufTrajEdgeS1 G k δ (t + 2) x + rTrajEdgeS1 G k δ (t + 2) x := rfl
      have hL2 : ufTrajEdgeS1 G k δ (t + 1) x = ufTrajEdgeS1 G k δ t x + rTrajEdgeS1 G k δ t x := rfl
      have hR1 : ufTrajEdgeS1 G k δ (t + 2) x = ufTrajEdgeS1 G k δ (t + 1) x + rTrajEdgeS1 G k δ (t + 1) x := rfl
      have hr_t2 : rTrajEdgeS1 G k δ (t + 2) x =
          rEdgeS1 G k (stepEdgeS1 G k (δ (t + 1)) (stepEdgeS1 G k (δ t) (trajEdgeS1 G k δ t))).1
            (stepEdgeS1 G k (δ (t + 1)) (stepEdgeS1 G k (δ t) (trajEdgeS1 G k δ t))).2 x := rfl
      have hr_t1 : rTrajEdgeS1 G k δ (t + 1) =
          rEdgeS1 G k (stepEdgeS1 G k (δ t) (trajEdgeS1 G k δ t)).1
            (stepEdgeS1 G k (δ t) (trajEdgeS1 G k δ t)).2 := rfl
      have hr_t0 : rTrajEdgeS1 G k δ t x =
          rEdgeS1 G k (trajEdgeS1 G k δ t).1 (trajEdgeS1 G k δ t).2 x := rfl
      dsimp only at hrec
      rw [← hr_t2, ← hr_t1, ← hr_t0] at hrec
      linear_combination ih + hrec + hL1 + hL2 - 2 * k * hR1

private lemma ufEdge_eq_waveEdge {V E R : Type*} [Fintype E] [DecidableEq V] [CommRing R]
    (G : SymMultigraph V E R) (k : R) (hsum : ∀ x : V, (∑ e : E, if G.srcE e = x then G.ew e else 0) = 1 - k)
    (δ src : ℕ → V → R) (hsrc : ∀ t x, k * δ t x = src t x) :
    ∀ t x, ufTrajEdgeS1 G k δ t x = waveEdgeU G k src t x := by
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
      intro x
      rcases t with _ | _ | t
      · rfl
      · simp [ufTrajEdgeS1, rTrajEdgeS1, trajEdgeS1, rEdgeS1, waveEdgeU]
      · have ih1 : ∀ y, ufTrajEdgeS1 G k δ (t + 1) y = waveEdgeU G k src (t + 1) y :=
          fun y => ih (t + 1) (by omega) y
        have ih0 := ih t (by omega) x
        have htel := edge_telescope_wave G k hsum δ t x
        rw [hsrc t x] at htel
        have hwave : waveEdgeU G k src (t + 2) x =
            2 * (∑ e : E, if G.srcE e = x then G.ew e * waveEdgeU G k src (t + 1) (G.dstE e) else 0) +
              2 * k * waveEdgeU G k src (t + 1) x - waveEdgeU G k src t x + src t x := rfl
        simp_rw [ih1] at htel
        rw [ih0] at htel
        linear_combination htel - hwave

-- Explicit clean-crystal graph instantiations: 3D A_3 FCC (`12` neighbors) and L=1 A_3^* BCC (`26` distinct shifts / `200` E_8 root edges)

abbrev Grid12 := Fin 3 → ZMod 12

def halfMod12 (x : ZMod 12) : ZMod 2 := ZMod.castHom (by decide : 2 ∣ 12) (ZMod 2) x

def fccSumHom : Grid12 →+ ZMod 2 where
  toFun p := halfMod12 (p 0 + p 1 + p 2)
  map_zero' := by simp [halfMod12]
  map_add' a b := by
    simp only [halfMod12, Pi.add_apply, map_add]
    ring

def bccDiffHom : Grid12 →+ ZMod 2 × ZMod 2 where
  toFun p := (halfMod12 (p 0 - p 1), halfMod12 (p 1 - p 2))
  map_zero' := by simp [halfMod12]
  map_add' a b := by
    simp only [halfMod12, Pi.add_apply, Prod.mk_add_mk, Prod.ext_iff]
    constructor <;> simp only [map_add, map_sub] <;> ring

abbrev FCC12 := fccSumHom.ker
abbrev BCC12 := bccDiffHom.ker

def fccShifts12 : Fin 12 → Grid12 :=
  ![ ![1, 1, 0], ![1, -1, 0], ![1, 0, 1], ![1, 0, -1], ![0, 1, 1], ![0, 1, -1],
     ![-1, -1, 0], ![-1, 1, 0], ![-1, 0, -1], ![-1, 0, 1], ![0, -1, -1], ![0, -1, 1] ]

def fccOpp12 : Fin 12 → Fin 12 := ![6, 7, 8, 9, 10, 11, 0, 1, 2, 3, 4, 5]

private lemma fccShifts_mem_FCC12 (e : Fin 12) : fccShifts12 e ∈ fccSumHom.ker := by
  fin_cases e <;> decide

def fccShiftVec (e : Fin 12) : FCC12 := ⟨fccShifts12 e, fccShifts_mem_FCC12 e⟩

private lemma fccShiftVec_inj : Function.Injective fccShiftVec := by
  intro a b h
  have h1 : fccShifts12 a = fccShifts12 b := congrArg Subtype.val h
  fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h1 (by decide)

private lemma fccShiftVec_opp (e : Fin 12) :
    fccShiftVec (fccOpp12 e) = -fccShiftVec e := by
  ext i
  fin_cases e <;> fin_cases i <;> decide

def bccShifts26 : Fin 26 → Grid12 :=
  ![ ![-2, -2, 0], ![-2, 0, -2], ![-2, 0, 0], ![-2, 0, 2], ![-2, 2, 0],
     ![-1, -1, -1], ![-1, -1, 1], ![-1, 1, -1], ![-1, 1, 1],
     ![0, -2, -2], ![0, -2, 0], ![0, -2, 2], ![0, 0, -2], ![0, 0, 2], ![0, 2, -2], ![0, 2, 0], ![0, 2, 2],
     ![1, -1, -1], ![1, -1, 1], ![1, 1, -1], ![1, 1, 1],
     ![2, -2, 0], ![2, 0, -2], ![2, 0, 0], ![2, 0, 2], ![2, 2, 0] ]

def bccMults26 : Fin 26 → ℕ :=
  ![ 1, 1, 10, 1, 1,
     16, 16, 16, 16,
     1, 10, 1, 10, 10, 1, 10, 1,
     16, 16, 16, 16,
     1, 1, 10, 1, 1 ]

def bccOpp26 : Fin 26 → Fin 26 :=
  ![ 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0 ]

private lemma bccShifts_mem_BCC12 (e : Fin 26) : bccShifts26 e ∈ bccDiffHom.ker := by
  fin_cases e <;> decide

def bccShiftVec (e : Fin 26) : BCC12 := ⟨bccShifts26 e, bccShifts_mem_BCC12 e⟩

private lemma bccShiftVec_inj : Function.Injective bccShiftVec := by
  intro a b h
  have h1 : bccShifts26 a = bccShifts26 b := congrArg Subtype.val h
  fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h1 (by decide)

private lemma bccShiftVec_opp (e : Fin 26) :
    bccShiftVec (bccOpp26 e) = -bccShiftVec e := by
  ext i
  fin_cases e <;> fin_cases i <;> decide

private lemma bccOpp_invol (e : Fin 26) : bccOpp26 (bccOpp26 e) = e := by
  fin_cases e <;> rfl

private lemma bccMults_opp (e : Fin 26) : bccMults26 (bccOpp26 e) = bccMults26 e := by
  fin_cases e <;> rfl

def shiftWeights {G R : Type*} [AddCommGroup G] [DecidableEq G] [CommRing R] {z : ℕ}
    (s : Fin z → G) (c : Fin z → R) (x y : G) : R :=
  ∑ e : Fin z, if y = x + s e then c e else 0

private lemma shiftWeights_symm_and_sum {G R : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [CommRing R]
    {z : ℕ} (s : Fin z → G) (c : Fin z → R) (opp : Fin z → Fin z)
    (hopp : ∀ e, opp (opp e) = e) (hs : ∀ e, s (opp e) = -s e) (hc : ∀ e, c (opp e) = c e)
    (k : R) (htot : ∑ e : Fin z, c e = 1 - k) :
    (∀ x y : G, shiftWeights s c x y = shiftWeights s c y x) ∧
    (∀ x : G, ∑ y : G, shiftWeights s c x y = 1 - k) := by
  let hopp_e : Fin z ≃ Fin z := ⟨opp, opp, hopp, hopp⟩
  constructor
  · intro x y
    unfold shiftWeights
    rw [← Equiv.sum_comp hopp_e (fun e => if y = x + s e then c e else 0)]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [hopp_e, Equiv.coe_fn_mk, hs e, hc e]
    have hiff : y = x + (-s e) ↔ x = y + s e := by
      constructor <;> intro h <;> simp [h]
    simp only [hiff]
  · intro x
    unfold shiftWeights
    rw [Finset.sum_comm]
    calc ∑ e : Fin z, ∑ y : G, (if y = x + s e then c e else 0)
        = ∑ e : Fin z, c e := by
            refine Finset.sum_congr rfl fun e _ => ?_
            rw [Finset.sum_ite_eq']
            simp
      _ = 1 - k := htot

def fccWeights (k : ℚ) : FCC12 → FCC12 → ℚ :=
  shiftWeights fccShiftVec (fun _ => (1 - k) / 12)

def bccWeights26 : BCC12 → BCC12 → ℚ :=
  shiftWeights bccShiftVec (fun e => (bccMults26 e : ℚ) / 240)

/-- The `200` nonzero `v3_2`-projected `E_8` roots and `40` self-loop roots (`k_bcc = 40/240 = 1/6`). -/
def bccZeroRoots40 : List (Fin 8 → ℤ) :=
  (rootList (k := 8) P8).filter fun r => decide (v3_2 r = 0)

def bccEdgeRoots200 : List (Fin 8 → ℤ) :=
  (rootList (k := 8) P8).filter fun r => decide (v3_2 r ≠ 0)

def v3_2_mod12 (r : Fin 8 → ℤ) : Grid12 := fun i => (v3_2 r i : ZMod 12)

private lemma v3_2_mod12_in_BCC (r : Fin 8 → ℤ) (hr : r ∈ rootList (k := 8) P8) :
    v3_2_mod12 r ∈ bccDiffHom.ker := by
  have hall : ∀ x ∈ rootList (k := 8) P8,
      halfMod12 (v3_2_mod12 x 0 - v3_2_mod12 x 1) = 0 ∧
      halfMod12 (v3_2_mod12 x 1 - v3_2_mod12 x 2) = 0 := by decide +kernel
  exact Prod.ext (hall r hr).1 (hall r hr).2

private lemma bcc_240_split_counts :
    bccZeroRoots40.length = 40 ∧
    bccEdgeRoots200.length = 200 ∧
    (∀ e : Fin 26,
      (bccEdgeRoots200.filter fun r => decide (v3_2_mod12 r = bccShifts26 e)).length = bccMults26 e) ∧
    (∀ r ∈ bccEdgeRoots200, ∃ e : Fin 26, v3_2_mod12 r = bccShifts26 e) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_, by decide +kernel⟩
  intro e; fin_cases e <;> decide +kernel

/-- Explicit `200`-root directed multigraph on `BCC12` matching `sims/run1595/run.py` lines 166-223. -/
def bccRoot200 (i : Fin 200) : Fin 8 → ℤ :=
  bccEdgeRoots200[i.val]'(by rw [bcc_240_split_counts.2.1]; exact i.isLt)

def bccNegIdx200 (i : Fin 200) : Fin 200 :=
  ⟨(bccEdgeRoots200.idxOf (-bccRoot200 i)) % 200, Nat.mod_lt _ (by decide)⟩

private lemma bccRoot200_mem_rootList (i : Fin 200) : bccRoot200 i ∈ rootList (k := 8) P8 := by
  have hall : ∀ j : Fin 200, bccRoot200 j ∈ rootList (k := 8) P8 := by decide +kernel
  exact hall i

private lemma bccNegIdx200_props (i : Fin 200) :
    bccRoot200 (bccNegIdx200 i) = -bccRoot200 i ∧ bccNegIdx200 (bccNegIdx200 i) = i := by
  have hmem_neg : ∀ r ∈ bccEdgeRoots200, -r ∈ bccEdgeRoots200 := by
    intro r hr
    simp only [bccEdgeRoots200, List.mem_filter, decide_eq_true_eq] at hr ⊢
    refine ⟨?_, ?_⟩
    · rcases (by simpa [rootList] using hr.1) with ⟨l, hl, rfl⟩ | ⟨l, hl, rfl⟩
      · exact List.mem_append_right _ (List.mem_map.mpr ⟨l, hl, rfl⟩)
      · rw [neg_neg]; exact List.mem_append_left _ (List.mem_map.mpr ⟨l, hl, rfl⟩)
    · intro h0
      apply hr.2
      ext j
      have hj := congrFun h0 j
      fin_cases j <;> simp [v3_2] at hj ⊢ <;> omega
  have h1 : ∀ j : Fin 200, bccRoot200 (bccNegIdx200 j) = -bccRoot200 j := fun j => by
    have hj_mem : -bccRoot200 j ∈ bccEdgeRoots200 := hmem_neg (bccRoot200 j) (List.getElem_mem _)
    have hj_lt : bccEdgeRoots200.idxOf (-bccRoot200 j) < 200 := by
      rw [← bcc_240_split_counts.2.1]
      exact List.idxOf_lt_length_iff.mpr hj_mem
    have hmod : (bccEdgeRoots200.idxOf (-bccRoot200 j)) % 200 = bccEdgeRoots200.idxOf (-bccRoot200 j) :=
      Nat.mod_eq_of_lt hj_lt
    calc bccRoot200 (bccNegIdx200 j)
        = bccEdgeRoots200[(bccEdgeRoots200.idxOf (-bccRoot200 j)) % 200]'(by rw [bcc_240_split_counts.2.1]; exact Nat.mod_lt _ (by decide)) := rfl
      _ = bccEdgeRoots200[bccEdgeRoots200.idxOf (-bccRoot200 j)]'(by rw [bcc_240_split_counts.2.1]; exact hj_lt) := by
          simp only [hmod]
      _ = -bccRoot200 j := by simp
  have hnd : bccEdgeRoots200.Nodup := cert8.nodup_rootList.filter _
  refine ⟨h1 i, ?_⟩
  have hval : bccRoot200 (bccNegIdx200 (bccNegIdx200 i)) = bccRoot200 i := by
    rw [h1, h1, neg_neg]
  unfold bccRoot200 at hval
  exact Fin.ext ((hnd.getElem_inj_iff).mp hval)

def bccMultigraph200 : SymMultigraph BCC12 (BCC12 × Fin 200) ℚ where
  srcE := fun p => p.1
  dstE := fun p => p.1 + ⟨v3_2_mod12 (bccRoot200 p.2), v3_2_mod12_in_BCC (bccRoot200 p.2) (bccRoot200_mem_rootList p.2)⟩
  rev := fun p =>
    (p.1 + ⟨v3_2_mod12 (bccRoot200 p.2), v3_2_mod12_in_BCC (bccRoot200 p.2) (bccRoot200_mem_rootList p.2)⟩,
      bccNegIdx200 p.2)
  rev_invol := fun p => by
    refine Prod.ext (Subtype.ext ?_) (bccNegIdx200_props p.2).2
    have hvneg : v3_2_mod12 (bccRoot200 (bccNegIdx200 p.2)) = -v3_2_mod12 (bccRoot200 p.2) := by
      rw [(bccNegIdx200_props p.2).1]
      ext j; fin_cases j <;> simp [v3_2_mod12, v3_2] <;> ring
    simp [hvneg]
  src_rev := fun p => rfl
  ew := fun _ => (1 / 240 : ℚ)
  ew_rev := fun _ => rfl

private lemma s1_weighted_universal {R : Type*} [CommRing R] {V : Type*} [Fintype V] [DecidableEq V]
    (w : V → V → R) (hsymm : ∀ x y, w x y = w y x)
    (k : R) (hsum : ∀ x, ∑ y, w x y = 1 - k)
    (δ src : ℕ → V → R) (hsrc : ∀ t x, k * δ t x = src t x) :
    (∀ t x, ufWeightedS1 w k δ (t + 2) x + ufWeightedS1 w k δ t x =
      2 * (∑ y, w x y * ufWeightedS1 w k δ (t + 1) y) +
        2 * k * ufWeightedS1 w k δ (t + 1) x + k * δ t x) ∧
    (∀ t x, ufWeightedS1 w k δ t x = waveWeightedU w k src t x) ∧
    (∀ b h, let st := stepWeightedS1 w k 0 (b, h)
      energyWeightedS1 w k st.1 st.2 = energyWeightedS1 w k b h) := by
  let G := symWeightedGraph w hsymm
  have hsumG : ∀ x : V, (∑ e : V × V, if G.srcE e = x then G.ew e else 0) = 1 - k := by
    intro x
    dsimp only [G, symWeightedGraph]
    rw [Fintype.sum_prod_type]
    refine (Finset.sum_eq_single x (fun x' _ hx' => Finset.sum_eq_zero fun y _ => by simp [hx'])
      (fun hx => (hx (Finset.mem_univ x)).elim)).trans ?_
    simp [hsum x]
  refine ⟨?_, ?_, ?_⟩
  · intro t x
    have htel := edge_telescope_wave G k hsumG δ t x
    dsimp only [G] at htel
    simp_rw [ufEdge_eq_ufWeighted] at htel
    have hsum_eq :
        (∑ e : V × V, if (symWeightedGraph w hsymm).srcE e = x then
            (symWeightedGraph w hsymm).ew e * ufWeightedS1 w k δ (t + 1) ((symWeightedGraph w hsymm).dstE e)
          else 0) =
          ∑ y : V, w x y * ufWeightedS1 w k δ (t + 1) y := by
      dsimp only [symWeightedGraph]
      rw [Fintype.sum_prod_type]
      refine (Finset.sum_eq_single x (fun x' _ hx' => Finset.sum_eq_zero fun y _ => by simp [hx'])
        (fun hx => (hx (Finset.mem_univ x)).elim)).trans ?_
      exact Finset.sum_congr rfl fun y _ => by simp
    rw [hsum_eq] at htel
    exact htel
  · intro t x
    rw [← ufEdge_eq_ufWeighted, ← waveEdge_eq_waveWeighted]
    exact ufEdge_eq_waveEdge G k hsumG δ src hsrc t x
  · intro b h
    have he := edge_energy_step G k hsumG b h
    have hst : stepEdgeS1 G k 0 (b, h) = stepWeightedS1 w k 0 (b, h) := by
      have hr : rEdgeS1 (symWeightedGraph w hsymm) k b h = rWeightedS1 w k b h := by
        funext x; exact rEdge_eq_rWeighted w hsymm k b h x
      simp only [stepEdgeS1, stepWeightedS1, G, hr]
      rfl
    have heeq : ∀ b' h', energyEdgeS1 G k b' h' = energyWeightedS1 w k b' h' := fun b' h' => by
      simp [energyEdgeS1, energyWeightedS1, G, symWeightedGraph, Fintype.sum_prod_type]
    simpa only [hst, heeq] using he

/-- **Theorem 2 (`S1_Householder_To_TwoStep_Wave_Equivalence`, `CRY-409`, Read AO, `shape, not a result`):**
1. Over ANY `CommRing R` and ANY finite `[Fintype V] [DecidableEq V]` with symmetric weights
   `w : V → V → R` (`w x y = w y x`, `∑ y, w x y = 1 - k`) and laziness `k : R`:
   the zero-initialized `(S1)` Householder edge-and-stub trajectory `Uf_t = ufWeightedS1 w k δ t`
   satisfies the exact 2-step discrete wave equation
   `Uf_{t+2}(x) + Uf_t(x) = 2 * ∑ y, w x y * Uf_{t+1}(y) + 2 * k * Uf_{t+1}(x) + k * δ_t(x)`,
   matching `waveWeightedU w k src t x` identically whenever `k * δ_t x = src_t x`, and
   conserving cleared quadratic energy `energyWeightedS1 w k b h` when `δ = 0`.
2. Instantiated explicitly on BOTH clean-crystal graphs:
   (a) `3D A_3` FCC (`FCC12`, `12` distinct neighbors, weight `(1 - k)/12`, arbitrary `k : ℚ`), and
   (b) `L = 1` `Q(E_8)/Q(D_5) = A_3^*` BCC (`BCC12`, `40` zero-shift roots giving `k_bcc = 40/240 = 1/6`
       and `200` nonzero roots across `26` distinct shifts totaling `5/6 = 1 - 1/6`), on BOTH the
       `26`-shift weighted graph and the `200`-edge multigraph `bccMultigraph200`. -/
theorem S1_Householder_To_TwoStep_Wave_Equivalence :
    (∀ {R : Type*} [CommRing R] {V : Type*} [Fintype V] [DecidableEq V]
        (w : V → V → R), (∀ x y, w x y = w y x) →
        ∀ (k : R), (∀ x, ∑ y, w x y = 1 - k) →
        ∀ (δ src : ℕ → V → R), (∀ t x, k * δ t x = src t x) →
      (∀ t x, ufWeightedS1 w k δ (t + 2) x + ufWeightedS1 w k δ t x =
        2 * (∑ y, w x y * ufWeightedS1 w k δ (t + 1) y) +
          2 * k * ufWeightedS1 w k δ (t + 1) x + k * δ t x) ∧
      (∀ t x, ufWeightedS1 w k δ t x = waveWeightedU w k src t x) ∧
      (∀ b h, let st := stepWeightedS1 w k 0 (b, h)
        energyWeightedS1 w k st.1 st.2 = energyWeightedS1 w k b h)) ∧
    (∀ (k : ℚ) (δ src : ℕ → FCC12 → ℚ), (∀ t x, k * δ t x = src t x) →
      Function.Injective fccShiftVec ∧
      (∀ x y, fccWeights k x y = fccWeights k y x) ∧
      (∀ x, ∑ y, fccWeights k x y = 1 - k) ∧
      (∀ x e, fccWeights k x (x + fccShiftVec e) = (1 - k) / 12) ∧
      (∀ t x, ufWeightedS1 (fccWeights k) k δ t x = waveWeightedU (fccWeights k) k src t x)) ∧
    (bccZeroRoots40.length = 40 ∧ bccEdgeRoots200.length = 200 ∧
      ((bccZeroRoots40.length : ℚ) / 240 = 1 / 6) ∧
      ((bccEdgeRoots200.length : ℚ) / 240 = 5 / 6) ∧
      Function.Injective bccShiftVec ∧
      (∀ x y, bccWeights26 x y = bccWeights26 y x) ∧
      (∀ x, ∑ y, bccWeights26 x y = 1 - (1 / 6 : ℚ)) ∧
      (∀ x e, bccWeights26 x (x + bccShiftVec e) = (bccMults26 e : ℚ) / 240) ∧
      (∀ (δ src : ℕ → BCC12 → ℚ), (∀ t x, (1 / 6 : ℚ) * δ t x = src t x) →
        (∀ t x, ufWeightedS1 bccWeights26 (1 / 6 : ℚ) δ t x =
          waveWeightedU bccWeights26 (1 / 6 : ℚ) src t x) ∧
        (∀ t x, ufTrajEdgeS1 bccMultigraph200 (1 / 6 : ℚ) δ t x =
          waveEdgeU bccMultigraph200 (1 / 6 : ℚ) src t x))) := by
  have hfcc_opp_invol : ∀ e : Fin 12, fccOpp12 (fccOpp12 e) = e := by intro e; fin_cases e <;> rfl
  have hfcc_ws : ∀ k : ℚ,
      (∀ x y, fccWeights k x y = fccWeights k y x) ∧ (∀ x, ∑ y, fccWeights k x y = 1 - k) := fun k => by
    refine shiftWeights_symm_and_sum fccShiftVec (fun _ => (1 - k) / 12) fccOpp12
      hfcc_opp_invol fccShiftVec_opp (fun _ => rfl) k ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hfcc_val : ∀ (k : ℚ) (x : FCC12) (e : Fin 12),
      fccWeights k x (x + fccShiftVec e) = (1 - k) / 12 := by
    intro k x e
    unfold fccWeights shiftWeights
    rw [Finset.sum_eq_single e]
    · simp
    · intro e' _ he'
      have hne : x + fccShiftVec e ≠ x + fccShiftVec e' := fun h =>
        he' (fccShiftVec_inj (add_left_cancel h)).symm
      simp [hne]
    · intro he; exact (he (Finset.mem_univ e)).elim
  have hbcc_tot : ∑ e : Fin 26, ((bccMults26 e : ℚ) / 240) = 1 - (1 / 6 : ℚ) := by
    have hs : ∑ e : Fin 26, bccMults26 e = 200 := by decide +kernel
    rw [← Finset.sum_div]
    have hq : ((∑ e : Fin 26, bccMults26 e : ℕ) : ℚ) = 200 := by exact_mod_cast hs
    rw [← Nat.cast_sum, hq]
    norm_num
  have hbcc_ws : (∀ x y, bccWeights26 x y = bccWeights26 y x) ∧
      (∀ x, ∑ y, bccWeights26 x y = 1 - (1 / 6 : ℚ)) :=
    shiftWeights_symm_and_sum bccShiftVec (fun e => (bccMults26 e : ℚ) / 240) bccOpp26
      bccOpp_invol bccShiftVec_opp (fun e => by simp [bccMults_opp e]) (1 / 6 : ℚ) hbcc_tot
  have hbcc_val : ∀ (x : BCC12) (e : Fin 26),
      bccWeights26 x (x + bccShiftVec e) = (bccMults26 e : ℚ) / 240 := by
    intro x e
    unfold bccWeights26 shiftWeights
    rw [Finset.sum_eq_single e]
    · simp
    · intro e' _ he'
      have hne : x + bccShiftVec e ≠ x + bccShiftVec e' := fun h =>
        he' (bccShiftVec_inj (add_left_cancel h)).symm
      simp [hne]
    · intro he; exact (he (Finset.mem_univ e)).elim
  have hbcc200_sum : ∀ x : BCC12,
      (∑ e : BCC12 × Fin 200, if bccMultigraph200.srcE e = x then bccMultigraph200.ew e else 0) =
        1 - (1 / 6 : ℚ) := by
    intro x
    dsimp only [bccMultigraph200]
    rw [Fintype.sum_prod_type]
    refine (Finset.sum_eq_single x (fun x' _ hx' => Finset.sum_eq_zero fun _ _ => by simp [hx'])
      (fun hx => (hx (Finset.mem_univ x)).elim)).trans ?_
    simp only [↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  refine ⟨fun {R} _ {V} _ _ w hs k hsum δ src hsrc => s1_weighted_universal w hs k hsum δ src hsrc, ?_, ?_⟩
  · intro k δ src hsrc
    exact ⟨fccShiftVec_inj, (hfcc_ws k).1, (hfcc_ws k).2, hfcc_val k,
      (s1_weighted_universal (fccWeights k) (hfcc_ws k).1 k (hfcc_ws k).2 δ src hsrc).2.1⟩
  · refine ⟨bcc_240_split_counts.1, bcc_240_split_counts.2.1, ?_, ?_, bccShiftVec_inj,
      hbcc_ws.1, hbcc_ws.2, hbcc_val, ?_⟩
    · rw [bcc_240_split_counts.1]; norm_num
    · rw [bcc_240_split_counts.2.1]; norm_num
    · intro δ src hsrc
      exact ⟨(s1_weighted_universal bccWeights26 hbcc_ws.1 (1 / 6 : ℚ) hbcc_ws.2 δ src hsrc).2.1,
        ufEdge_eq_waveEdge bccMultigraph200 (1 / 6 : ℚ) hbcc200_sum δ src hsrc⟩

/-! ## §3 `E_{12}` `E_8^perp` vs `E_{10}` `E_6^perp` Gram Isometry (`CRY-410`, Read AQ) -/

def DELTA10_10 : Fin 10 → ℤ := Physics.Billiard.Ten.deltaV

def e6PerpBasisLor : Fin 4 → (Fin 10 → ℤ) :=
  ![eVec 10 9, eVec 10 8, eVec 10 7, DELTA10_10]

def G_E6perpLor : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of fun a b => pairE 10 (e6PerpBasisLor a) (e6PerpBasisLor b)

def L_E8perp : Matrix (Fin 4) (Fin 4) ℚ :=
  ![ ![1, 0, 0, 0],
     ![-1 / 2, 1, 0, 0],
     ![0, -2 / 3, 1, 0],
     ![-1 / 2, -1 / 3, -1 / 4, 1] ]

def D_E8perp : Fin 4 → ℚ := ![2, 3 / 2, 4 / 3, -3 / 4]

def w_time_10 : Fin 10 → ℤ :=
  4 • DELTA10_10 + 3 • eVec 10 9 + 2 • eVec 10 8 + eVec 10 7

/-- **Theorem 3 (`E12_E8Perp_Equals_E6Perp_Gram_Isometry`, `CRY-410`, Read AQ, `shape, not a result`):**
1. Inside `cartanE 10` (`E_{10}`), `DELTA10_10 = ![2, 3, 4, 6, 5, 4, 3, 2, 1, 0]` is null
   (`nrmE 10 DELTA10_10 = 0`), and all `4` vectors of `e6PerpBasisLor = ![e_9, e_8, e_7, DELTA10_10]`
   are orthogonal (`pairE 10 = 0`) to Bourbaki `E_6 = {0..5}`.
2. `G_E6perpLor` equals `G_E8perpLor` in `E_{12}` entry-for-entry identically
   (`![![2,-1,0,-1], ![-1,2,-1,0], ![0,-1,2,0], ![-1,0,0,0]]`), with principal minors `(2, 3, 4, -3)`
   and rational congruence `L_E8perp * diag(2, 3/2, 4/3, -3/4) * L_E8perpᵀ`.
3. `w_time_10 = 4*DELTA10_10 + 3*e_9 + 2*e_8 + e_7 = ![8, 12, 16, 24, 20, 16, 12, 9, 6, 3]`
   is orthogonal to `E_6` and `{e_7, e_8, e_9}`, has `nrmE 10 w_time_10 = -12`,
   `pairE 10 w_time_10 DELTA10_10 = -3`, and is unique up to scalar in the
   `{e_9, e_8, e_7}`-orthogonal complement inside `span(e6PerpBasisLor)`. -/
theorem E12_E8Perp_Equals_E6Perp_Gram_Isometry :
    DELTA10_10 = ![2, 3, 4, 6, 5, 4, 3, 2, 1, 0] ∧
    nrmE 10 DELTA10_10 = 0 ∧
    (∀ a : Fin 4, ∀ k : Fin 6, pairE 10 (e6PerpBasisLor a) (eVec 10 ⟨k.val, by omega⟩) = 0) ∧
    G_E6perpLor = G_E8perpLor ∧
    G_E6perpLor = ![![2, -1, 0, -1], ![-1, 2, -1, 0], ![0, -1, 2, 0], ![-1, 0, 0, 0]] ∧
    ((G_E6perpLor.submatrix (Fin.castLE (by omega) : Fin 1 → Fin 4) (Fin.castLE (by omega))).det = 2 ∧
      (G_E6perpLor.submatrix (Fin.castLE (by omega) : Fin 2 → Fin 4) (Fin.castLE (by omega))).det = 3 ∧
      (G_E6perpLor.submatrix (Fin.castLE (by omega) : Fin 3 → Fin 4) (Fin.castLE (by omega))).det = 4 ∧
      G_E6perpLor.det = -3) ∧
    (L_E8perp * Matrix.diagonal D_E8perp * L_E8perpᵀ = G_E6perpLor.map (Int.cast : ℤ → ℚ) ∧
      0 < D_E8perp 0 ∧ 0 < D_E8perp 1 ∧ 0 < D_E8perp 2 ∧ D_E8perp 3 < 0) ∧
    (w_time_10 = ![8, 12, 16, 24, 20, 16, 12, 9, 6, 3] ∧
      (∀ k ∈ ([0, 1, 2, 3, 4, 5, 7, 8, 9] : List (Fin 10)), pairE 10 w_time_10 (eVec 10 k) = 0) ∧
      pairE 10 w_time_10 (eVec 10 6) = -1 ∧
      nrmE 10 w_time_10 = -12 ∧
      pairE 10 w_time_10 DELTA10_10 = -3 ∧
      ∀ c : Fin 4 → ℚ,
        (∀ j ∈ ([0, 1, 2] : List (Fin 4)), ∑ a : Fin 4, c a * ((G_E6perpLor a j : ℤ) : ℚ) = 0) →
        c = fun a => c 3 * (![3 / 4, 1 / 2, 1 / 4, 1] : Fin 4 → ℚ) a) := by
  have hGeq : G_E6perpLor = G_E8perpLor := by
    ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
  have hGlit : G_E6perpLor = ![![2, -1, 0, -1], ![-1, 2, -1, 0], ![0, -1, 2, 0], ![-1, 0, 0, 0]] := by
    ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
  have hcong : L_E8perp * Matrix.diagonal D_E8perp * L_E8perpᵀ = G_E6perpLor.map (Int.cast : ℤ → ℚ) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, Matrix.map_apply,
      Fin.sum_univ_four]
    rw [hGlit]
    fin_cases i <;> fin_cases j <;> norm_num [L_E8perp, D_E8perp]
  have hw_uniq : ∀ c : Fin 4 → ℚ,
      (∀ j ∈ ([0, 1, 2] : List (Fin 4)), ∑ a : Fin 4, c a * ((G_E6perpLor a j : ℤ) : ℚ) = 0) →
      c = fun a => c 3 * (![3 / 4, 1 / 2, 1 / 4, 1] : Fin 4 → ℚ) a := by
    intro c hc
    have h0 := hc 0 (by simp)
    have h1 := hc 1 (by simp)
    have h2 := hc 2 (by simp)
    rw [hGlit] at h0 h1 h2
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three] at h0 h1 h2
    norm_num at h0 h1 h2
    ext a
    fin_cases a
    · change c 0 = c 3 * (3 / 4); linarith
    · change c 1 = c 3 * (1 / 2); linarith
    · change c 2 = c 3 * (1 / 4); linarith
    · change c 3 = c 3 * 1; ring
  exact ⟨by decide, by decide +kernel, by decide +kernel, hGeq, hGlit,
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩,
    ⟨hcong, by norm_num [D_E8perp], by norm_num [D_E8perp], by norm_num [D_E8perp], by norm_num [D_E8perp]⟩,
    ⟨by decide, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, hw_uniq⟩⟩

/-! ## §4 Unique `E_8` Identity `Z_2` Twist & `s_9 = ±1` Ghost Fix (`CRY-410`, Read AQ) -/

def twistExp {n : ℕ} (s : Fin n → Bool) (v : Fin n → ℤ) : ℤ :=
  ∑ i : Fin n, if s i then v i else 0

def twistSign {n : ℕ} (s : Fin n → Bool) (v : Fin n → ℤ) : ℤ :=
  if twistExp s v % 2 = 0 then 1 else -1

def etaSignBool (b : Bool) : ℤ := if b then -1 else 1

def etaOfTail (s10 s11 s12 : Bool) : Fin 4 → ℤ :=
  let s1 := etaSignBool s10
  let s2 := s1 * etaSignBool s11
  let s3 := s2 * etaSignBool s12
  ![1, s1, s2, s3]

def tailGen4Z (s10 s11 s12 : Bool) (p : Fin 6) : Matrix (Fin 4) (Fin 4) ℤ :=
  let r := (a3PairIdx p).1
  let c := (a3PairIdx p).2
  let eta := etaOfTail s10 s11 s12
  eMat4Z r c - (eta r * eta c) • eMat4Z c r

def tailEtaMat4Z (s10 s11 s12 : Bool) : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.diagonal (etaOfTail s10 s11 s12)

def invOfTwistZ (s10 s11 s12 : Bool) (X : Matrix (Fin 4) (Fin 4) ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
  -(tailEtaMat4Z s10 s11 s12 * Xᵀ * tailEtaMat4Z s10 s11 s12)

/-- Diagonal of `killingOfZ (tailGen4Z s10 s11 s12)` (`= ±4` on all `6` generators). -/
def tailKillDiag (s10 s11 s12 : Bool) : Fin 6 → ℤ :=
  let eta := etaOfTail s10 s11 s12
  fun p => -4 * eta (a3PairIdx p).1 * eta (a3PairIdx p).2

def tailPosCount (t : Fin 4 → Bool) : ℕ :=
  (Finset.univ.filter fun p : Fin 6 => 0 < tailKillDiag (t 1) (t 2) (t 3) p).card

def tailNegCount (t : Fin 4 → Bool) : ℕ :=
  (Finset.univ.filter fun p : Fin 6 => tailKillDiag (t 1) (t 2) (t 3) p < 0).card

def twist4_delta9 : Fin 4 → Bool := ![false, true, false, false]
def twist4_ghostfree : Fin 4 → Bool := ![true, true, false, false]
def twist12_delta9 : Fin 12 → Bool :=
  ![false, false, false, false, false, false, false, false, false, true, false, false]
def twist12_ghostfree : Fin 12 → Bool :=
  ![false, false, false, false, false, false, false, false, true, true, false, false]

def u_delta9_12 : Fin 12 → ℤ := delta9_12
def u_ghostfree_12 : Fin 12 → ℤ := delta9_12 + eVec 12 9 + eVec 12 11
def r_A0_12 : Fin 12 → ℤ := eVec 12 8
def r_A1_12 : Fin 12 → ℤ := eVec 12 8 + eVec 12 9

private lemma eVec8_mem_rootList (i : Fin 8) : eVec 8 i ∈ rootList (k := 8) P8 := by
  have hbd : ∀ j : Fin 8, -16 ≤ eVec 8 i j ∧ eVec 8 i j < 16 := fun j => by
    by_cases hij : j = i <;> simp [eVec, hij]
  rw [mem_rootList_iff_key hbd]
  fin_cases i <;> decide +kernel

private lemma twistSign_eVec {n : ℕ} (s : Fin n → Bool) (i : Fin n) :
    twistSign s (eVec n i) = if s i then -1 else 1 := by
  unfold twistSign twistExp
  rw [Finset.sum_eq_single i]
  · by_cases hsi : s i
    · simp [eVec, hsi]
    · simp [hsi]
  · intro j _ hj
    simp [eVec, hj]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

private lemma twistExp_add {n : ℕ} (s : Fin n → Bool) (u v : Fin n → ℤ) :
    twistExp s (u + v) = twistExp s u + twistExp s v := by
  unfold twistExp
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases s i <;> simp [Pi.add_apply]

private lemma twistSign_mul_add {n : ℕ} (s : Fin n → Bool) (u v : Fin n → ℤ) :
    twistSign s (u + v) = twistSign s u * twistSign s v := by
  unfold twistSign
  rw [twistExp_add]
  rcases Int.emod_two_eq_zero_or_one (twistExp s u) with hu | hu <;>
    rcases Int.emod_two_eq_zero_or_one (twistExp s v) with hv | hv <;>
    simp [Int.add_emod, hu, hv]

private lemma tailKill_check (s10 s11 s12 : Bool) :
    (∀ i : Fin 6, (tailGen4Z s10 s11 s12 i).trace = 0 ∧
      invOfTwistZ s10 s11 s12 (tailGen4Z s10 s11 s12 i) = tailGen4Z s10 s11 s12 i) ∧
    (∀ p r : Fin 6,
      tailGen4Z s10 s11 s12 p * tailGen4Z s10 s11 s12 r -
        tailGen4Z s10 s11 s12 r * tailGen4Z s10 s11 s12 p =
      ∑ s : Fin 6, (adMatOfZ (tailGen4Z s10 s11 s12) p s r) • tailGen4Z s10 s11 s12 s) ∧
    killingOfZ (tailGen4Z s10 s11 s12) = Matrix.diagonal (tailKillDiag s10 s11 s12) := by
  cases s10 <;> cases s11 <;> cases s12 <;> refine ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private lemma tail_census_exact :
    (Finset.univ.filter fun t : Fin 4 → Bool => tailPosCount t = 3 ∧ tailNegCount t = 3).card = 8 ∧
    (Finset.univ.filter fun t : Fin 4 → Bool => tailPosCount t = 4 ∧ tailNegCount t = 2).card = 6 ∧
    (Finset.univ.filter fun t : Fin 4 → Bool => tailPosCount t = 0 ∧ tailNegCount t = 6).card = 2 ∧
    (∀ t : Fin 4 → Bool,
      (tailPosCount t = 3 ∧ tailNegCount t = 3 ∧ t 2 = false ∧ t 3 = false) ↔
        (t = twist4_delta9 ∨ t = twist4_ghostfree)) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro t
  have hall : ∀ (a b c d : Bool),
      (let f : Fin 4 → Bool := ![a, b, c, d]
       (tailPosCount f = 3 ∧ tailNegCount f = 3 ∧ f 2 = false ∧ f 3 = false) ↔
         (f = twist4_delta9 ∨ f = twist4_ghostfree)) := by decide +kernel
  have ht : t = ![t 0, t 1, t 2, t 3] := by ext i; fin_cases i <;> rfl
  rw [ht]
  exact hall (t 0) (t 1) (t 2) (t 3)

/-- **Theorem 4 (`E12_Unique_E8Identity_Z2Twist_And_LevelParity_GhostFix`, `CRY-410`, Read AQ, `shape, not a result`):**
1. Over ALL `256` `Z_2` Cartan parity twists `s : Fin 8 → Bool`, `fun _ => false` (`(+1)^8`) is the
   UNIQUE twist evaluating to `+1` on all `240` `E_8` roots (`rootList (k := 8) P8`).
2. Over ALL `16` tail twists `t : Fin 4 → Bool`, the induced `sl(4)` Killing-form census on the `6`
   fixed generators gives **`8` `SO(1,3)` (`3` pos, `3` neg), `6` `SO(2,2)` (`4` pos, `2` neg),
   `2` `SO(4)` (`0` pos, `6` neg)**, and **exactly `2`** `SO(1,3)` twists preserve `A_2 = {11, 12}`
   (`t 2 = false ∧ t 3 = false`): `twist4_delta9` (`s_9 = +1`) and `twist4_ghostfree` (`s_9 = -1`).
3. Universally for ALL `u v : Fin 12 → ℤ`, `twistSign s (u + v) = twistSign s u * twistSign s v`,
   and `twistSign twist12_ghostfree v = (if v 8 % 2 = 0 then 1 else -1) * twistSign twist12_delta9 v`
   (agreeing on all even `n_9` `l = 0, 2` and flipping all odd `n_9` `l = 1, 3`).
4. Concrete `l = 1` real roots `r_A0 = eVec 12 8` (`alpha_9`) and `r_A1 = eVec 12 8 + eVec 12 9`
   (`alpha_9 + alpha_{10}`) satisfy `nrmE 12 = 2`, `IsRoot (cartanE 12)`, signs `(+1, -1)` under
   `twist12_delta9` vs `(-1, +1)` under `twist12_ghostfree` (matching `+1` on `eVec 12 10` and
   `eVec 12 11`), realized by mod-2 dual vectors `u_delta9_12` and `u_ghostfree_12`. -/
theorem E12_Unique_E8Identity_Z2Twist_And_LevelParity_GhostFix :
    (∀ s : Fin 8 → Bool, (∀ r ∈ rootList (k := 8) P8, twistSign s r = 1) ↔ s = fun _ => false) ∧
    ((∀ s10 s11 s12 : Bool,
        (∀ i : Fin 6, (tailGen4Z s10 s11 s12 i).trace = 0 ∧
          invOfTwistZ s10 s11 s12 (tailGen4Z s10 s11 s12 i) = tailGen4Z s10 s11 s12 i) ∧
        killingOfZ (tailGen4Z s10 s11 s12) = Matrix.diagonal (tailKillDiag s10 s11 s12)) ∧
      (Finset.univ.filter fun t : Fin 4 → Bool => tailPosCount t = 3 ∧ tailNegCount t = 3).card = 8 ∧
      (Finset.univ.filter fun t : Fin 4 → Bool => tailPosCount t = 4 ∧ tailNegCount t = 2).card = 6 ∧
      (Finset.univ.filter fun t : Fin 4 → Bool => tailPosCount t = 0 ∧ tailNegCount t = 6).card = 2 ∧
      (∀ t : Fin 4 → Bool,
        (tailPosCount t = 3 ∧ tailNegCount t = 3 ∧ t 2 = false ∧ t 3 = false) ↔
          (t = twist4_delta9 ∨ t = twist4_ghostfree))) ∧
    (∀ (s : Fin 12 → Bool) (u v : Fin 12 → ℤ),
      twistSign s (u + v) = twistSign s u * twistSign s v) ∧
    (∀ v : Fin 12 → ℤ,
      twistSign twist12_ghostfree v =
        (if v 8 % 2 = 0 then 1 else -1) * twistSign twist12_delta9 v ∧
      twistSign twist12_delta9 v =
        (if pairE 12 u_delta9_12 v % 2 = 0 then 1 else -1) ∧
      twistSign twist12_ghostfree v =
        (if pairE 12 u_ghostfree_12 v % 2 = 0 then 1 else -1)) ∧
    ((fun i : Fin 12 => (cartanE 12 *ᵥ u_delta9_12) i % 2) = ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0] ∧
      (fun i : Fin 12 => (cartanE 12 *ᵥ u_ghostfree_12) i % 2) = ![0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0] ∧
      (IsRoot (cartanE 12) r_A0_12 ∧ nrmE 12 r_A0_12 = 2) ∧
      (IsRoot (cartanE 12) r_A1_12 ∧ nrmE 12 r_A1_12 = 2) ∧
      (twistSign twist12_delta9 r_A0_12 = 1 ∧ twistSign twist12_delta9 r_A1_12 = -1 ∧
        twistSign twist12_delta9 (eVec 12 10) = 1 ∧ twistSign twist12_delta9 (eVec 12 11) = 1) ∧
      (twistSign twist12_ghostfree r_A0_12 = -1 ∧ twistSign twist12_ghostfree r_A1_12 = 1 ∧
        twistSign twist12_ghostfree (eVec 12 10) = 1 ∧ twistSign twist12_ghostfree (eVec 12 11) = 1)) := by
  have huniq8 : ∀ s : Fin 8 → Bool,
      (∀ r ∈ rootList (k := 8) P8, twistSign s r = 1) ↔ s = fun _ => false := by
    intro s
    constructor
    · intro h
      ext i
      have hi := h (eVec 8 i) (eVec8_mem_rootList i)
      rw [twistSign_eVec] at hi
      by_cases hsi : s i
      · simp [hsi] at hi
      · simp [hsi]
    · intro hs r _
      subst hs
      simp [twistSign, twistExp]
  have hrA0 : IsRoot (cartanE 12) r_A0_12 := by
    change IsRoot (cartanE 12) (Pi.single 8 1)
    exact IsRoot.simple 8
  have hA1_desc : ([8] : List (Fin 12)).foldl (fun l k => reflL (cartanE 12) k l)
      [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0] = unitL 12 9 := by decide +kernel
  have hrA1 := (isRoot_of_reflL_descent 12 r_A1_12 [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0]
    (by decide) [8] 9 hA1_desc).1
  have hflip : ∀ v : Fin 12 → ℤ,
      twistSign twist12_ghostfree v =
        (if v 8 % 2 = 0 then 1 else -1) * twistSign twist12_delta9 v ∧
      twistSign twist12_delta9 v =
        (if pairE 12 u_delta9_12 v % 2 = 0 then 1 else -1) ∧
      twistSign twist12_ghostfree v =
        (if pairE 12 u_ghostfree_12 v % 2 = 0 then 1 else -1) := by
    intro v
    have hd9_e : twistExp twist12_delta9 v = v 9 := by
      simp [twistExp, twist12_delta9, Fin.sum_univ_succ]
    have hgf_e : twistExp twist12_ghostfree v = v 8 + v 9 := by
      simp [twistExp, twist12_ghostfree, Fin.sum_univ_succ]
    have hp_d9 : pairE 12 u_delta9_12 v = -v 9 := by
      simp [pairE, u_delta9_12, delta9_12, cartanE, E8lit, Matrix.mulVec, dotProduct,
        Fin.sum_univ_succ]; ring
    have hp_gf : pairE 12 u_ghostfree_12 v = -v 8 + v 9 - 2 * v 10 + 2 * v 11 := by
      have hugf : u_ghostfree_12 = ![2, 3, 4, 6, 5, 4, 3, 2, 1, 1, 0, 1] := by decide +kernel
      rw [hugf]
      simp [pairE, cartanE, E8lit, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]; ring
    refine ⟨?_, ?_, ?_⟩
    · unfold twistSign; rw [hd9_e, hgf_e]
      rcases Int.emod_two_eq_zero_or_one (v 8) with h8 | h8 <;>
        rcases Int.emod_two_eq_zero_or_one (v 9) with h9 | h9 <;>
        simp [Int.add_emod, h8, h9]
    · unfold twistSign; rw [hd9_e, hp_d9]
      rcases Int.emod_two_eq_zero_or_one (v 9) with h9 | h9 <;>
        simp [Int.neg_emod, h9]
    · unfold twistSign; rw [hgf_e, hp_gf]
      have hm : (-v 8 + v 9 - 2 * v 10 + 2 * v 11) % 2 = (v 8 + v 9) % 2 := by omega
      rw [hm]
  refine ⟨huniq8, ⟨fun s10 s11 s12 => ⟨(tailKill_check s10 s11 s12).1, (tailKill_check s10 s11 s12).2.2⟩,
    tail_census_exact.1, tail_census_exact.2.1, tail_census_exact.2.2.1, tail_census_exact.2.2.2⟩,
    twistSign_mul_add, hflip,
    ⟨by decide +kernel, by decide +kernel, ⟨hrA0, by decide +kernel⟩, ⟨hrA1, by decide +kernel⟩,
      by decide +kernel, by decide +kernel⟩⟩

/-! ## §5 `A_3^{fam} x A_3^{space}` Decoupling & `l = 3` `126 + 126bar` Real-Root Weyl Descents (`CRY-410`, Read AQ) -/

def embed8to12 (r : Fin 8 → ℤ) : Fin 12 → ℤ :=
  fun i => if h : i.val < 8 then r ⟨i.val, h⟩ else 0

def a3SpaceRoots12 : List (Fin 12 → ℤ) :=
  [ ![0,0,0,0,0,0,0,0,0, 1, 0, 0], ![0,0,0,0,0,0,0,0,0,-1, 0, 0],
    ![0,0,0,0,0,0,0,0,0, 0, 1, 0], ![0,0,0,0,0,0,0,0,0, 0,-1, 0],
    ![0,0,0,0,0,0,0,0,0, 0, 0, 1], ![0,0,0,0,0,0,0,0,0, 0, 0,-1],
    ![0,0,0,0,0,0,0,0,0, 1, 1, 0], ![0,0,0,0,0,0,0,0,0,-1,-1, 0],
    ![0,0,0,0,0,0,0,0,0, 0, 1, 1], ![0,0,0,0,0,0,0,0,0, 0,-1,-1],
    ![0,0,0,0,0,0,0,0,0, 1, 1, 1], ![0,0,0,0,0,0,0,0,0,-1,-1,-1] ]

def a3FamSimple12 : Fin 3 → (Fin 12 → ℤ) :=
  ![eVec 12 6, eVec 12 7, embed8to12 (-θ)]

def d5Labels12 (v : Fin 12 → ℤ) : Fin 5 → ℤ :=
  fun i => pairE 12 v (eVec 12 ⟨i.val, by omega⟩)

def a3FamLabels12 (v : Fin 12 → ℤ) : Fin 3 → ℤ :=
  fun i => pairE 12 v (a3FamSimple12 i)

def a3SpaceLowLabels12 (v : Fin 12 → ℤ) : Fin 3 → ℤ :=
  fun i => -pairE 12 v (eVec 12 ⟨i.val + 9, by omega⟩)

def v_l3_30380_20 : Fin 12 → ℤ := ![2, 3, 4, 6, 5, 4, 3, 3, 3, 1, 0, 0]
def v_l3_147250_4bar : Fin 12 → ℤ := ![1, 1, 2, 3, 3, 3, 3, 3, 3, 2, 1, 0]
def v_l3_30380_126_6 : Fin 12 → ℤ := ![6, 10, 12, 18, 14, 10, 8, 6, 3, 1, 0, 0]
def v_l3_30380_126bar_6 : Fin 12 → ℤ := ![6, 9, 12, 18, 15, 10, 8, 6, 3, 1, 0, 0]
def v_l3_147250_126_10 : Fin 12 → ℤ := ![6, 10, 12, 18, 14, 10, 9, 6, 3, 2, 1, 0]
def v_l3_147250_126bar_10bar : Fin 12 → ℤ := ![4, 6, 8, 12, 10, 6, 5, 4, 3, 2, 1, 0]

def steps_l3_30380_20 : List (Fin 12) :=
  [8, 7, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4, 3, 2, 0, 6, 5, 4, 3, 1, 2, 3, 4, 5, 6, 7, 8]
def steps_l3_147250_4bar : List (Fin 12) :=
  [8, 7, 6, 5, 4, 3, 2, 0, 9, 8, 7, 6, 5, 4, 3, 1, 2, 3, 4, 5, 6, 7, 8, 9]
def steps_l3_30380_126_6 : List (Fin 12) :=
  [1, 3, 2, 0, 4, 3, 1, 2, 3, 4, 5, 6, 7, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4, 3, 2, 0, 6, 5, 4, 3,
   1, 2, 3, 4, 5, 6, 8, 7, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4, 3, 2, 0, 6, 5, 4, 3, 1, 2, 3, 4, 5, 6, 7, 8]
def steps_l3_30380_126bar_6 : List (Fin 12) :=
  [4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4, 3, 2, 0, 6, 5, 4, 3, 2, 7, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 5, 4,
   6, 5, 7, 6, 8, 7, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4, 3, 2, 0, 6, 5, 4, 3, 1, 2, 3, 4, 5, 6, 7, 8]
def steps_l3_147250_126_10 : List (Fin 12) :=
  [1, 3, 2, 0, 4, 3, 1, 2, 3, 4, 5, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 7, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4,
   3, 1, 5, 4, 3, 2, 6, 5, 4, 3, 1, 8, 7, 6, 5, 4, 3, 2, 0, 9, 8, 7, 6, 5, 4, 3, 1, 2, 3, 4, 5, 6, 7, 8, 9]
def steps_l3_147250_126bar_10bar : List (Fin 12) :=
  [4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4, 3, 2, 0, 6, 5, 4, 3, 2, 7, 6, 5, 4, 3, 1, 8, 7, 6, 5, 4, 3, 2, 0,
   9, 8, 7, 6, 5, 4, 3, 1, 2, 3, 4, 5, 6, 7, 8, 9]

private lemma l3_desc1 : steps_l3_30380_20.foldl (fun l k => reflL (cartanE 12) k l)
    [2, 3, 4, 6, 5, 4, 3, 3, 3, 1, 0, 0] = unitL 12 9 := by decide +kernel
private lemma l3_desc2 : steps_l3_147250_4bar.foldl (fun l k => reflL (cartanE 12) k l)
    [1, 1, 2, 3, 3, 3, 3, 3, 3, 2, 1, 0] = unitL 12 10 := by decide +kernel
private lemma l3_desc3 : steps_l3_30380_126_6.foldl (fun l k => reflL (cartanE 12) k l)
    [6, 10, 12, 18, 14, 10, 8, 6, 3, 1, 0, 0] = unitL 12 9 := by decide +kernel
private lemma l3_desc4 : steps_l3_30380_126bar_6.foldl (fun l k => reflL (cartanE 12) k l)
    [6, 9, 12, 18, 15, 10, 8, 6, 3, 1, 0, 0] = unitL 12 9 := by decide +kernel
private lemma l3_desc5 : steps_l3_147250_126_10.foldl (fun l k => reflL (cartanE 12) k l)
    [6, 10, 12, 18, 14, 10, 9, 6, 3, 2, 1, 0] = unitL 12 10 := by decide +kernel
private lemma l3_desc6 : steps_l3_147250_126bar_10bar.foldl (fun l k => reflL (cartanE 12) k l)
    [4, 6, 8, 12, 10, 6, 5, 4, 3, 2, 1, 0] = unitL 12 10 := by decide +kernel

/-- **Theorem 5 (`E12_A3Fam_A3Space_Commute_And_L3_126_RealRoot_WeylDescents`, `CRY-410`, Read AQ, `shape, not a result`):**
1. All `12` roots of `A_3^{fam} = a3Roots12` and all `40` roots of `D_5 = d5RootsList` have identically
   zero `pairE 12` with all `12` roots of `A_3^{space} = a3SpaceRoots12` (`144 + 480` exact zeros).
2. All `6` `E_{12}` `l = 3` (`v 8 = 3`) real-root witnesses have `nrmE 12 = 2` and `IsRoot (cartanE 12)`
   via verified finite `W(E_{12})` Weyl descents (`31, 24, 71, 69, 69, 50` steps -> `alpha_{10}` /
   `alpha_{11}`), realizing `(126, 6)`, `(126bar, 6)` inside `(30380, 20)` and `(126, 10)`,
   `(126bar, 10bar)` inside `(147250, 4bar)` with exact `D_5`, `A_3^{fam}`, and `A_3^{space}` labels. -/
theorem E12_A3Fam_A3Space_Commute_And_L3_126_RealRoot_WeylDescents :
    (a3Roots12.length = 12 ∧ d5RootsList.length = 40 ∧ a3SpaceRoots12.length = 12) ∧
    (∀ r ∈ a3Roots12, ∀ s ∈ a3SpaceRoots12, pairE 12 (embed8to12 r) s = 0) ∧
    (∀ r ∈ d5RootsList, ∀ s ∈ a3SpaceRoots12, pairE 12 (embed8to12 r) s = 0) ∧
    (IsRoot (cartanE 12) v_l3_30380_20 ∧ nrmE 12 v_l3_30380_20 = 2 ∧ v_l3_30380_20 8 = 3 ∧
      d5Labels12 v_l3_30380_20 = ![0, 0, 0, 0, 0] ∧ a3FamLabels12 v_l3_30380_20 = ![-1, 0, 3] ∧
      a3SpaceLowLabels12 v_l3_30380_20 = ![1, 1, 0]) ∧
    (IsRoot (cartanE 12) v_l3_147250_4bar ∧ nrmE 12 v_l3_147250_4bar = 2 ∧ v_l3_147250_4bar 8 = 3 ∧
      d5Labels12 v_l3_147250_4bar = ![0, -1, 0, 0, 0] ∧ a3FamLabels12 v_l3_147250_4bar = ![0, 0, 3] ∧
      a3SpaceLowLabels12 v_l3_147250_4bar = ![0, 0, 1]) ∧
    (IsRoot (cartanE 12) v_l3_30380_126_6 ∧ nrmE 12 v_l3_30380_126_6 = 2 ∧ v_l3_30380_126_6 8 = 3 ∧
      d5Labels12 v_l3_30380_126_6 = ![0, 2, 0, 0, 0] ∧ a3FamLabels12 v_l3_30380_126_6 = ![0, 1, 0] ∧
      a3SpaceLowLabels12 v_l3_30380_126_6 = ![1, 1, 0]) ∧
    (IsRoot (cartanE 12) v_l3_30380_126bar_6 ∧ nrmE 12 v_l3_30380_126bar_6 = 2 ∧ v_l3_30380_126bar_6 8 = 3 ∧
      d5Labels12 v_l3_30380_126bar_6 = ![0, 0, 0, 0, 2] ∧ a3FamLabels12 v_l3_30380_126bar_6 = ![0, 1, 0] ∧
      a3SpaceLowLabels12 v_l3_30380_126bar_6 = ![1, 1, 0]) ∧
    (IsRoot (cartanE 12) v_l3_147250_126_10 ∧ nrmE 12 v_l3_147250_126_10 = 2 ∧ v_l3_147250_126_10 8 = 3 ∧
      d5Labels12 v_l3_147250_126_10 = ![0, 2, 0, 0, 0] ∧ a3FamLabels12 v_l3_147250_126_10 = ![2, 0, 0] ∧
      a3SpaceLowLabels12 v_l3_147250_126_10 = ![0, 0, 1]) ∧
    (IsRoot (cartanE 12) v_l3_147250_126bar_10bar ∧ nrmE 12 v_l3_147250_126bar_10bar = 2 ∧ v_l3_147250_126bar_10bar 8 = 3 ∧
      d5Labels12 v_l3_147250_126bar_10bar = ![0, 0, 0, 0, 2] ∧ a3FamLabels12 v_l3_147250_126bar_10bar = ![0, 0, 2] ∧
      a3SpaceLowLabels12 v_l3_147250_126bar_10bar = ![0, 0, 1]) := by
  have h1 := (isRoot_of_reflL_descent 12 v_l3_30380_20 [2, 3, 4, 6, 5, 4, 3, 3, 3, 1, 0, 0]
    (by decide) steps_l3_30380_20 9 l3_desc1).1
  have h2 := (isRoot_of_reflL_descent 12 v_l3_147250_4bar [1, 1, 2, 3, 3, 3, 3, 3, 3, 2, 1, 0]
    (by decide) steps_l3_147250_4bar 10 l3_desc2).1
  have h3 := (isRoot_of_reflL_descent 12 v_l3_30380_126_6 [6, 10, 12, 18, 14, 10, 8, 6, 3, 1, 0, 0]
    (by decide) steps_l3_30380_126_6 9 l3_desc3).1
  have h4 := (isRoot_of_reflL_descent 12 v_l3_30380_126bar_6 [6, 9, 12, 18, 15, 10, 8, 6, 3, 1, 0, 0]
    (by decide) steps_l3_30380_126bar_6 9 l3_desc4).1
  have h5 := (isRoot_of_reflL_descent 12 v_l3_147250_126_10 [6, 10, 12, 18, 14, 10, 9, 6, 3, 2, 1, 0]
    (by decide) steps_l3_147250_126_10 10 l3_desc5).1
  have h6 := (isRoot_of_reflL_descent 12 v_l3_147250_126bar_10bar [4, 6, 8, 12, 10, 6, 5, 4, 3, 2, 1, 0]
    (by decide) steps_l3_147250_126bar_10bar 10 l3_desc6).1
  have horth_any : ∀ (r : Fin 8 → ℤ), ∀ s ∈ a3SpaceRoots12, pairE 12 (embed8to12 r) s = 0 := by
    intro r s hs
    have hall : ∀ x ∈ a3SpaceRoots12, ∀ i : Fin 8, (cartanE 12 *ᵥ x) ⟨i.val, by omega⟩ = 0 := by
      decide +kernel
    unfold pairE dotProduct
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : j.val < 8
    · simp only [embed8to12, hj, ↓reduceDIte, hall s hs ⟨j.val, hj⟩, mul_zero]
    · simp only [embed8to12, hj, ↓reduceDIte, zero_mul]
  have horth_a3 : ∀ r ∈ a3Roots12, ∀ s ∈ a3SpaceRoots12, pairE 12 (embed8to12 r) s = 0 :=
    fun r _ s hs => horth_any r s hs
  have horth_d5 : ∀ r ∈ d5RootsList, ∀ s ∈ a3SpaceRoots12, pairE 12 (embed8to12 r) s = 0 :=
    fun r _ s hs => horth_any r s hs
  exact ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel⟩, horth_a3, horth_d5,
    ⟨h1, by decide +kernel, by decide, by decide +kernel, by decide +kernel, by decide +kernel⟩,
    ⟨h2, by decide +kernel, by decide, by decide +kernel, by decide +kernel, by decide +kernel⟩,
    ⟨h3, by decide +kernel, by decide, by decide +kernel, by decide +kernel, by decide +kernel⟩,
    ⟨h4, by decide +kernel, by decide, by decide +kernel, by decide +kernel, by decide +kernel⟩,
    ⟨h5, by decide +kernel, by decide, by decide +kernel, by decide +kernel, by decide +kernel⟩,
    ⟨h6, by decide +kernel, by decide, by decide +kernel, by decide +kernel, by decide +kernel⟩⟩

/-! ## §6 Bipartite Coxeter Half-Steps `F_{12}`, `G_{12}`, `D_{12}`, Exact CharPoly, and `E_8` Root Preservation (`CRY-410`, Read AQ) -/

def F12lit : Matrix (Fin 12) (Fin 12) ℤ :=
  ![ ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
     ![1, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 1, -1, 1, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 1, -1, 1, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 1, -1, 1, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 1],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] ]

def G12lit : Matrix (Fin 12) (Fin 12) ℤ :=
  ![ ![-1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 1, 1, -1, 1, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 1, -1, 1, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 1, -1, 1, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 1, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1] ]

def D12lit : Matrix (Fin 12) (Fin 12) ℤ :=
  ![ ![0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
     ![1, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
     ![1, -1, -1, 2, -1, 1, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 1, -1, 1, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 1, -1, 1, -1, 1, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 1, -1, 1, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 1, -1, 1, -1, 1, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 1, -1, 1, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 1, -1, 1, -1, 1],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 1],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0] ]

def K12_mat : Matrix (Fin 12) (Fin 12) ℤ :=
  ![ ![1, 0, 0, 1, 0, 1, 1, 1, 2, 2, 3, 3],
     ![0, 0, 1, 0, 1, 1, 1, 2, 2, 3, 4, 4],
     ![0, 1, 0, 1, 1, 1, 2, 2, 3, 4, 5, 6],
     ![0, 1, 1, 1, 2, 2, 3, 4, 5, 7, 8, 10],
     ![0, 0, 1, 1, 1, 2, 2, 3, 4, 5, 6, 8],
     ![0, 0, 1, 1, 1, 2, 2, 3, 4, 4, 6, 8],
     ![0, 0, 0, 1, 1, 1, 2, 2, 3, 3, 4, 6],
     ![0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 4, 5],
     ![0, 0, 0, 0, 1, 1, 1, 2, 1, 2, 3, 3],
     ![0, 0, 0, 0, 1, 1, 1, 1, 1, 2, 2, 3],
     ![0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1, 2],
     ![0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 1] ]

def K12_inv_mat : Matrix (Fin 12) (Fin 12) ℤ :=
  ![ ![1, 0, 0, 0, -1, 1, 0, -1, 0, 1, 0, -1],
     ![0, -1, 0, 1, -1, 1, -1, 0, 0, 0, 0, 0],
     ![0, 0, -1, 1, -1, 1, -1, 1, -1, 0, 0, 0],
     ![0, -1, -1, 1, 0, 0, -1, 2, -1, 0, -1, 1],
     ![0, 0, -1, 1, -1, 0, 0, 1, -1, 1, -1, 1],
     ![0, -1, -1, 1, 0, 0, -1, 1, 0, 0, 0, 1],
     ![0, 0, -1, 1, -1, 0, 0, 1, 0, -1, 1, 0],
     ![0, -1, -1, 1, 0, 0, 0, 0, 1, -1, 0, 0],
     ![0, 0, -1, 1, 0, -1, 1, 0, 0, -1, 0, 1],
     ![0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0],
     ![0, 1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 1, -1, 0, 1, 0, -1, 0, 1, 0, -1] ]

noncomputable def q12Z : Polynomial ℤ :=
  Polynomial.X ^ 11 - Polynomial.X ^ 9 - Polynomial.X ^ 8 - Polynomial.X ^ 7 -
    Polynomial.X ^ 6 - Polynomial.X ^ 5 - Polynomial.X ^ 4 - Polynomial.X ^ 3 +
    Polynomial.X + 1

noncomputable def p12Z : Polynomial ℤ := Polynomial.X ^ 12 + q12Z

def proj12to8 (v : Fin 12 → ℤ) : Fin 8 → ℤ := fun i => v ⟨i.val, by omega⟩

private def D12_2 : Matrix (Fin 12) (Fin 12) ℤ :=
  ![ ![0, -1, 0, 1, -1, 1, 0, 0, 0, 0, 0, 0],
     ![1, 0, -1, 1, -1, 1, 0, 0, 0, 0, 0, 0],
     ![0, -1, -1, 2, -1, 1, 0, 0, 0, 0, 0, 0],
     ![1, -1, -2, 3, -2, 2, -1, 1, 0, 0, 0, 0],
     ![1, -1, -1, 2, -1, 1, -1, 1, 0, 0, 0, 0],
     ![1, -1, -1, 2, -1, 1, -1, 1, -1, 1, 0, 0],
     ![0, 0, 0, 1, -1, 1, -1, 1, -1, 1, 0, 0],
     ![0, 0, 0, 1, -1, 1, -1, 1, -1, 1, -1, 1],
     ![0, 0, 0, 0, 0, 1, -1, 1, -1, 1, -1, 1],
     ![0, 0, 0, 0, 0, 1, -1, 1, -1, 1, -1, 0],
     ![0, 0, 0, 0, 0, 0, 0, 1, -1, 1, -1, 0],
     ![0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0] ]

private def D12_3 : Matrix (Fin 12) (Fin 12) ℤ :=
  ![ ![1, 0, -1, 1, -1, 1, -1, 1, 0, 0, 0, 0],
     ![0, -1, -1, 2, -1, 1, -1, 1, 0, 0, 0, 0],
     ![1, -1, -1, 2, -2, 2, -1, 1, 0, 0, 0, 0],
     ![1, -2, -2, 4, -3, 3, -2, 2, -1, 1, 0, 0],
     ![1, -1, -2, 3, -2, 2, -1, 1, -1, 1, 0, 0],
     ![1, -1, -2, 3, -2, 2, -1, 1, -1, 1, -1, 1],
     ![1, -1, -1, 2, -1, 1, -1, 1, -1, 1, -1, 1],
     ![1, -1, -1, 2, -1, 1, -1, 1, -1, 1, -1, 0],
     ![0, 0, 0, 1, -1, 1, -1, 1, -1, 1, -1, 0],
     ![0, 0, 0, 1, -1, 1, -1, 1, -1, 0, 0, 0],
     ![0, 0, 0, 0, 0, 1, -1, 1, -1, 0, 0, 0],
     ![0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0] ]

private def D12_4 : Matrix (Fin 12) (Fin 12) ℤ :=
  ![ ![0, -1, -1, 2, -1, 1, -1, 1, -1, 1, 0, 0],
     ![1, -1, -1, 2, -2, 2, -1, 1, -1, 1, 0, 0],
     ![1, -1, -2, 3, -2, 2, -2, 2, -1, 1, 0, 0],
     ![2, -2, -3, 5, -4, 4, -3, 3, -2, 2, -1, 1],
     ![1, -2, -2, 4, -3, 3, -2, 2, -1, 1, -1, 1],
     ![1, -2, -2, 4, -3, 3, -2, 2, -1, 1, -1, 0],
     ![1, -1, -2, 3, -2, 2, -1, 1, -1, 1, -1, 0],
     ![1, -1, -2, 3, -2, 2, -1, 1, -1, 0, 0, 0],
     ![1, -1, -1, 2, -1, 1, -1, 1, -1, 0, 0, 0],
     ![1, -1, -1, 2, -1, 1, -1, 0, 0, 0, 0, 0],
     ![0, 0, 0, 1, -1, 1, -1, 0, 0, 0, 0, 0],
     ![0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0] ]

private def D12_5 : Matrix (Fin 12) (Fin 12) ℤ :=
  ![ ![1, -1, -1, 2, -2, 2, -1, 1, -1, 1, -1, 1],
     ![1, -1, -2, 3, -2, 2, -2, 2, -1, 1, -1, 1],
     ![1, -2, -2, 4, -3, 3, -2, 2, -2, 2, -1, 1],
     ![2, -3, -4, 7, -5, 5, -4, 4, -3, 3, -2, 1],
     ![2, -2, -3, 5, -4, 4, -3, 3, -2, 2, -1, 0],
     ![2, -2, -3, 5, -4, 4, -3, 3, -2, 1, 0, 0],
     ![1, -2, -2, 4, -3, 3, -2, 2, -1, 0, 0, 0],
     ![1, -2, -2, 4, -3, 3, -2, 1, 0, 0, 0, 0],
     ![1, -1, -2, 3, -2, 2, -1, 0, 0, 0, 0, 0],
     ![1, -1, -2, 3, -2, 1, 0, 0, 0, 0, 0, 0],
     ![1, -1, -1, 2, -1, 0, 0, 0, 0, 0, 0, 0],
     ![1, -1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0] ]

private def D12_6 : Matrix (Fin 12) (Fin 12) ℤ :=
  ![ ![1, -1, -2, 3, -2, 2, -2, 2, -1, 1, -1, 0],
     ![1, -2, -2, 4, -3, 3, -2, 2, -2, 2, -1, 0],
     ![2, -2, -3, 5, -4, 4, -3, 3, -2, 2, -2, 1],
     ![3, -4, -5, 9, -7, 7, -5, 5, -4, 3, -2, 1],
     ![2, -3, -4, 7, -5, 5, -4, 4, -3, 2, -1, 1],
     ![2, -3, -4, 7, -5, 5, -4, 3, -2, 2, -1, 1],
     ![2, -2, -3, 5, -4, 4, -3, 2, -1, 1, 0, 0],
     ![2, -2, -3, 5, -4, 3, -2, 2, -1, 1, 0, 0],
     ![1, -2, -2, 4, -3, 2, -1, 1, 0, 0, 0, 0],
     ![1, -2, -2, 3, -2, 2, -1, 1, 0, 0, 0, 0],
     ![1, -1, -2, 2, -1, 1, 0, 0, 0, 0, 0, 0],
     ![0, 0, -1, 1, -1, 1, 0, 0, 0, 0, 0, 0] ]

private def D12_7 : Matrix (Fin 12) (Fin 12) ℤ :=
  ![ ![1, -2, -2, 4, -3, 3, -2, 2, -2, 1, 0, 0],
     ![2, -2, -3, 5, -4, 4, -3, 3, -2, 1, -1, 1],
     ![2, -3, -4, 7, -5, 5, -4, 4, -3, 2, -1, 0],
     ![4, -5, -7, 12, -9, 9, -7, 6, -4, 3, -2, 1],
     ![3, -4, -5, 9, -7, 7, -5, 4, -3, 3, -2, 1],
     ![3, -4, -5, 9, -7, 6, -4, 4, -3, 3, -2, 1],
     ![2, -3, -4, 7, -5, 4, -3, 3, -2, 2, -1, 1],
     ![2, -3, -4, 6, -4, 4, -3, 3, -2, 2, -1, 1],
     ![2, -2, -3, 4, -3, 3, -2, 2, -1, 1, 0, 0],
     ![1, -1, -2, 3, -3, 3, -2, 2, -1, 1, 0, 0],
     ![0, -1, -1, 2, -2, 2, -1, 1, 0, 0, 0, 0],
     ![0, -1, 0, 1, -1, 1, -1, 1, 0, 0, 0, 0] ]

private def D12_8 : Matrix (Fin 12) (Fin 12) ℤ :=
  ![ ![2, -2, -3, 5, -4, 4, -3, 2, -1, 1, -1, 1],
     ![2, -3, -4, 7, -5, 5, -4, 3, -2, 2, -1, 0],
     ![3, -4, -5, 9, -7, 7, -5, 4, -3, 2, -1, 1],
     ![5, -7, -9, 16, -12, 11, -8, 7, -5, 4, -2, 1],
     ![4, -5, -7, 12, -9, 8, -6, 6, -4, 3, -2, 1],
     ![4, -5, -7, 11, -8, 8, -6, 6, -4, 3, -2, 1],
     ![3, -4, -5, 8, -6, 6, -4, 4, -3, 3, -2, 1],
     ![2, -3, -4, 7, -6, 6, -4, 4, -3, 3, -2, 1],
     ![1, -2, -3, 5, -4, 4, -3, 3, -2, 2, -1, 1],
     ![1, -2, -2, 4, -3, 3, -3, 3, -2, 2, -1, 1],
     ![1, -1, -1, 2, -2, 2, -2, 2, -1, 1, 0, 0],
     ![1, 0, -1, 1, -1, 1, -1, 1, -1, 1, 0, 0] ]

private def D12_9 : Matrix (Fin 12) (Fin 12) ℤ :=
  ![ ![2, -3, -4, 7, -5, 4, -3, 3, -2, 2, -1, 0],
     ![3, -4, -5, 9, -7, 6, -4, 4, -3, 2, -1, 1],
     ![4, -5, -7, 12, -9, 8, -6, 5, -3, 3, -2, 1],
     ![7, -9, -12, 20, -15, 14, -10, 9, -6, 5, -3, 2],
     ![5, -7, -9, 15, -11, 11, -8, 7, -5, 4, -2, 1],
     ![4, -6, -8, 14, -11, 11, -8, 7, -5, 4, -2, 1],
     ![3, -4, -6, 10, -8, 8, -6, 6, -4, 3, -2, 1],
     ![3, -4, -5, 9, -7, 7, -6, 6, -4, 3, -2, 1],
     ![2, -3, -3, 6, -5, 5, -4, 4, -3, 3, -2, 1],
     ![2, -2, -3, 5, -4, 4, -3, 3, -3, 3, -2, 1],
     ![1, -1, -2, 3, -2, 2, -2, 2, -2, 2, -1, 1],
     ![0, -1, -1, 2, -1, 1, -1, 1, -1, 1, -1, 1] ]

private def D12_10 : Matrix (Fin 12) (Fin 12) ℤ :=
  ![ ![3, -4, -5, 8, -6, 6, -4, 4, -3, 2, -1, 1],
     ![4, -5, -7, 11, -8, 8, -6, 5, -3, 3, -2, 1],
     ![5, -7, -9, 15, -11, 10, -7, 7, -5, 4, -2, 1],
     ![8, -11, -15, 25, -19, 18, -13, 12, -8, 7, -4, 2],
     ![6, -8, -11, 19, -15, 14, -10, 9, -6, 5, -3, 2],
     ![6, -8, -10, 18, -14, 13, -10, 9, -6, 5, -3, 2],
     ![4, -6, -7, 13, -10, 10, -8, 7, -5, 4, -2, 1],
     ![4, -5, -7, 12, -9, 9, -7, 6, -5, 4, -2, 1],
     ![3, -3, -5, 8, -6, 6, -5, 5, -4, 3, -2, 1],
     ![2, -3, -4, 7, -5, 5, -4, 4, -3, 2, -2, 1],
     ![1, -2, -2, 4, -3, 3, -2, 2, -2, 2, -2, 1],
     ![1, -1, -1, 2, -2, 2, -1, 1, -1, 1, -1, 0] ]

private def D12_11 : Matrix (Fin 12) (Fin 12) ℤ :=
  ![ ![3, -4, -6, 10, -8, 8, -6, 5, -3, 3, -2, 1],
     ![4, -6, -8, 14, -11, 10, -7, 7, -5, 4, -2, 1],
     ![6, -8, -11, 18, -14, 14, -10, 9, -6, 5, -3, 2],
     ![10, -14, -18, 31, -24, 23, -17, 16, -11, 9, -5, 3],
     ![8, -11, -14, 24, -18, 17, -13, 12, -8, 7, -4, 2],
     ![8, -10, -14, 23, -17, 16, -12, 11, -8, 7, -4, 2],
     ![6, -7, -10, 17, -13, 12, -9, 8, -6, 5, -3, 2],
     ![5, -7, -9, 16, -12, 11, -8, 7, -5, 4, -3, 2],
     ![3, -5, -6, 11, -8, 8, -6, 5, -4, 3, -2, 1],
     ![3, -4, -5, 9, -7, 7, -5, 4, -3, 2, -1, 0],
     ![2, -2, -3, 5, -4, 4, -3, 3, -2, 1, -1, 0],
     ![1, -1, -2, 3, -2, 2, -2, 2, -1, 0, 0, 0] ]

private def D12_12 : Matrix (Fin 12) (Fin 12) ℤ :=
  ![ ![4, -6, -7, 13, -10, 9, -7, 7, -5, 4, -2, 1],
     ![6, -8, -10, 17, -13, 13, -10, 9, -6, 5, -3, 2],
     ![7, -10, -13, 23, -18, 17, -13, 12, -8, 7, -4, 2],
     ![13, -17, -23, 39, -30, 29, -22, 20, -14, 12, -7, 4],
     ![10, -13, -18, 30, -23, 22, -16, 15, -11, 9, -5, 3],
     ![9, -13, -17, 29, -22, 21, -15, 14, -10, 8, -5, 3],
     ![7, -10, -13, 22, -16, 15, -11, 10, -7, 6, -4, 2],
     ![7, -9, -12, 20, -15, 14, -10, 9, -6, 5, -3, 1],
     ![5, -6, -8, 14, -11, 10, -7, 6, -4, 3, -2, 1],
     ![4, -5, -7, 12, -9, 8, -6, 5, -3, 2, -1, 1],
     ![2, -3, -4, 7, -5, 5, -4, 3, -2, 1, 0, 0],
     ![1, -2, -2, 4, -3, 3, -2, 1, -1, 1, 0, 0] ]

private def sEMat12 (k : Fin 12) : Matrix (Fin 12) (Fin 12) ℤ :=
  Matrix.of fun i j => (if i = j then 1 else 0) - if i = k then cartanE 12 k j else 0

private lemma sEMat12_mulVec (k : Fin 12) (v : Fin 12 → ℤ) :
    sEMat12 k *ᵥ v = sE 12 k v := by
  ext i
  unfold sEMat12 sE
  rw [pairE_eVec_right]
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, sub_mul, ite_mul, one_mul, zero_mul,
    Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul]
  by_cases hik : i = k
  · subst hik; simp [eVec]
  · simp [eVec, hik]

private lemma foldl_sE12_eq_mat (L : List (Fin 12)) (A : Matrix (Fin 12) (Fin 12) ℤ)
    (hcol : ∀ j : Fin 12, A *ᵥ eVec 12 j = L.foldl (fun u k => sE 12 k u) (eVec 12 j))
    (v : Fin 12 → ℤ) :
    A *ᵥ v = L.foldl (fun u k => sE 12 k u) v := by
  have hfold_mat : ∀ L' : List (Fin 12), ∃ M : Matrix (Fin 12) (Fin 12) ℤ,
      ∀ w : Fin 12 → ℤ, M *ᵥ w = L'.foldl (fun u k => sE 12 k u) w := by
    intro L'
    induction L' with
    | nil => exact ⟨1, fun w => by simp⟩
    | cons k ks ih =>
        obtain ⟨M, hM⟩ := ih
        exact ⟨M * sEMat12 k, fun w => by rw [← Matrix.mulVec_mulVec, sEMat12_mulVec, hM]; rfl⟩
  obtain ⟨M, hM⟩ := hfold_mat L
  have hAM : A = M := by
    ext i j
    have hj := congrFun ((hcol j).trans (hM (eVec 12 j)).symm) i
    simp only [Matrix.mulVec, dotProduct, eVec, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hj
    exact hj
  rw [hAM, hM]

private lemma f12_g12_d12_basic :
    (∀ v : Fin 12 → ℤ, F12lit *ᵥ v = ([1, 2, 4, 6, 8, 10] : List (Fin 12)).foldl (fun u k => sE 12 k u) v) ∧
    (∀ v : Fin 12 → ℤ, G12lit *ᵥ v = ([0, 3, 5, 7, 9, 11] : List (Fin 12)).foldl (fun u k => sE 12 k u) v) ∧
    F12lit * F12lit = 1 ∧ G12lit * G12lit = 1 ∧ G12lit * F12lit = D12lit ∧
    F12litᵀ * cartanE 12 * F12lit = cartanE 12 ∧
    G12litᵀ * cartanE 12 * G12lit = cartanE 12 ∧
    D12litᵀ * cartanE 12 * D12lit = cartanE 12 := by
  have hF_col : ∀ j : Fin 12,
      F12lit *ᵥ eVec 12 j = ([1, 2, 4, 6, 8, 10] : List (Fin 12)).foldl (fun u k => sE 12 k u) (eVec 12 j) := by
    intro j; fin_cases j <;> decide +kernel
  have hG_col : ∀ j : Fin 12,
      G12lit *ᵥ eVec 12 j = ([0, 3, 5, 7, 9, 11] : List (Fin 12)).foldl (fun u k => sE 12 k u) (eVec 12 j) := by
    intro j; fin_cases j <;> decide +kernel
  exact ⟨foldl_sE12_eq_mat _ _ hF_col, foldl_sE12_eq_mat _ _ hG_col,
    mat_eq_of_bool (by decide +kernel), mat_eq_of_bool (by decide +kernel),
    mat_eq_of_bool (by decide +kernel), mat_eq_of_bool (by decide +kernel),
    mat_eq_of_bool (by decide +kernel), mat_eq_of_bool (by decide +kernel)⟩

private lemma k12_inv_mul : K12_inv_mat * K12_mat = 1 :=
  mat_eq_of_bool (by decide +kernel)

private lemma d12_pow_chain :
    D12lit ^ 2 = D12_2 ∧ D12lit ^ 3 = D12_3 ∧ D12lit ^ 4 = D12_4 ∧ D12lit ^ 5 = D12_5 ∧
    D12lit ^ 6 = D12_6 ∧ D12lit ^ 7 = D12_7 ∧ D12lit ^ 8 = D12_8 ∧ D12lit ^ 9 = D12_9 ∧
    D12lit ^ 10 = D12_10 ∧ D12lit ^ 11 = D12_11 ∧ D12lit ^ 12 = D12_12 := by
  have p2 : D12lit ^ 2 = D12_2 := by rw [pow_two]; exact mat_eq_of_bool (by decide +kernel)
  have p3 : D12lit ^ 3 = D12_3 := by rw [pow_succ, p2]; exact mat_eq_of_bool (by decide +kernel)
  have p4 : D12lit ^ 4 = D12_4 := by rw [pow_succ, p3]; exact mat_eq_of_bool (by decide +kernel)
  have p5 : D12lit ^ 5 = D12_5 := by rw [pow_succ, p4]; exact mat_eq_of_bool (by decide +kernel)
  have p6 : D12lit ^ 6 = D12_6 := by rw [pow_succ, p5]; exact mat_eq_of_bool (by decide +kernel)
  have p7 : D12lit ^ 7 = D12_7 := by rw [pow_succ, p6]; exact mat_eq_of_bool (by decide +kernel)
  have p8 : D12lit ^ 8 = D12_8 := by rw [pow_succ, p7]; exact mat_eq_of_bool (by decide +kernel)
  have p9 : D12lit ^ 9 = D12_9 := by rw [pow_succ, p8]; exact mat_eq_of_bool (by decide +kernel)
  have p10 : D12lit ^ 10 = D12_10 := by rw [pow_succ, p9]; exact mat_eq_of_bool (by decide +kernel)
  have p11 : D12lit ^ 11 = D12_11 := by rw [pow_succ, p10]; exact mat_eq_of_bool (by decide +kernel)
  have p12 : D12lit ^ 12 = D12_12 := by rw [pow_succ, p11]; exact mat_eq_of_bool (by decide +kernel)
  exact ⟨p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12⟩

private lemma k12_cols (j : Fin 12) :
    (D12lit ^ j.val) *ᵥ eVec 12 0 = fun i => K12_mat i j := by
  obtain ⟨p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, _⟩ := d12_pow_chain
  fin_cases j
  · decide +kernel
  · decide +kernel
  · simpa [p2] using (by decide +kernel : D12_2 *ᵥ eVec 12 0 = fun i => K12_mat i 2)
  · simpa [p3] using (by decide +kernel : D12_3 *ᵥ eVec 12 0 = fun i => K12_mat i 3)
  · simpa [p4] using (by decide +kernel : D12_4 *ᵥ eVec 12 0 = fun i => K12_mat i 4)
  · simpa [p5] using (by decide +kernel : D12_5 *ᵥ eVec 12 0 = fun i => K12_mat i 5)
  · simpa [p6] using (by decide +kernel : D12_6 *ᵥ eVec 12 0 = fun i => K12_mat i 6)
  · simpa [p7] using (by decide +kernel : D12_7 *ᵥ eVec 12 0 = fun i => K12_mat i 7)
  · simpa [p8] using (by decide +kernel : D12_8 *ᵥ eVec 12 0 = fun i => K12_mat i 8)
  · simpa [p9] using (by decide +kernel : D12_9 *ᵥ eVec 12 0 = fun i => K12_mat i 9)
  · simpa [p10] using (by decide +kernel : D12_10 *ᵥ eVec 12 0 = fun i => K12_mat i 10)
  · simpa [p11] using (by decide +kernel : D12_11 *ᵥ eVec 12 0 = fun i => K12_mat i 11)

private lemma d12_cayley_hamilton_Z :
    D12lit ^ 12 + D12lit ^ 11 - D12lit ^ 9 - D12lit ^ 8 - D12lit ^ 7 -
      D12lit ^ 6 - D12lit ^ 5 - D12lit ^ 4 - D12lit ^ 3 + D12lit + 1 = 0 := by
  obtain ⟨_, p3, p4, p5, p6, p7, p8, p9, _, p11, p12⟩ := d12_pow_chain
  rw [p12, p11, p9, p8, p7, p6, p5, p4, p3]
  exact mat_eq_of_bool (by decide +kernel)

private lemma q12Q_deg_lt : (q12Z.map (Int.castRingHom ℚ)).degree < (12 : ℕ) := by
  unfold q12Z
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_X]
  have d11 : (Polynomial.X ^ 11 : Polynomial ℚ).degree ≤ (11 : ℕ) := Polynomial.degree_X_pow_le 11
  have d9 : (Polynomial.X ^ 9 : Polynomial ℚ).degree ≤ (11 : ℕ) :=
    le_trans (Polynomial.degree_X_pow_le 9) (WithBot.coe_le_coe.mpr (by omega))
  have d8 : (Polynomial.X ^ 8 : Polynomial ℚ).degree ≤ (11 : ℕ) :=
    le_trans (Polynomial.degree_X_pow_le 8) (WithBot.coe_le_coe.mpr (by omega))
  have d7 : (Polynomial.X ^ 7 : Polynomial ℚ).degree ≤ (11 : ℕ) :=
    le_trans (Polynomial.degree_X_pow_le 7) (WithBot.coe_le_coe.mpr (by omega))
  have d6 : (Polynomial.X ^ 6 : Polynomial ℚ).degree ≤ (11 : ℕ) :=
    le_trans (Polynomial.degree_X_pow_le 6) (WithBot.coe_le_coe.mpr (by omega))
  have d5 : (Polynomial.X ^ 5 : Polynomial ℚ).degree ≤ (11 : ℕ) :=
    le_trans (Polynomial.degree_X_pow_le 5) (WithBot.coe_le_coe.mpr (by omega))
  have d4 : (Polynomial.X ^ 4 : Polynomial ℚ).degree ≤ (11 : ℕ) :=
    le_trans (Polynomial.degree_X_pow_le 4) (WithBot.coe_le_coe.mpr (by omega))
  have d3 : (Polynomial.X ^ 3 : Polynomial ℚ).degree ≤ (11 : ℕ) :=
    le_trans (Polynomial.degree_X_pow_le 3) (WithBot.coe_le_coe.mpr (by omega))
  have d1 : (Polynomial.X : Polynomial ℚ).degree ≤ (11 : ℕ) :=
    le_trans Polynomial.degree_X_le (WithBot.coe_le_coe.mpr (by omega))
  have d0 : (1 : Polynomial ℚ).degree ≤ (11 : ℕ) :=
    le_trans Polynomial.degree_one_le (WithBot.coe_le_coe.mpr (by omega))
  have hle : (Polynomial.X ^ 11 - Polynomial.X ^ 9 - Polynomial.X ^ 8 - Polynomial.X ^ 7 -
      Polynomial.X ^ 6 - Polynomial.X ^ 5 - Polynomial.X ^ 4 - Polynomial.X ^ 3 +
      Polynomial.X + (1 : Polynomial ℚ)).degree ≤ ((11 : ℕ) : WithBot ℕ) :=
    le_trans (Polynomial.degree_add_le _ _) <| max_le
      (le_trans (Polynomial.degree_add_le _ _) <| max_le
        (le_trans (Polynomial.degree_sub_le _ _) <| max_le
          (le_trans (Polynomial.degree_sub_le _ _) <| max_le
            (le_trans (Polynomial.degree_sub_le _ _) <| max_le
              (le_trans (Polynomial.degree_sub_le _ _) <| max_le
                (le_trans (Polynomial.degree_sub_le _ _) <| max_le
                  (le_trans (Polynomial.degree_sub_le _ _) <| max_le
                    (le_trans (Polynomial.degree_sub_le _ _) (max_le d11 d9)) d8) d7) d6) d5) d4) d3) d1) d0
  exact lt_of_le_of_lt hle (WithBot.coe_lt_coe.mpr (by omega))

private lemma d12_charpoly_eq : D12lit.charpoly = p12Z := by
  let f : ℤ →+* ℚ := Int.castRingHom ℚ
  let D12Q : Matrix (Fin 12) (Fin 12) ℚ := D12lit.map f
  let p12Q : Polynomial ℚ := p12Z.map f
  have hmap_mul : ∀ A B : Matrix (Fin 12) (Fin 12) ℤ, (A * B).map f = A.map f * B.map f := fun A B => by
    ext i j; simp [Matrix.mul_apply, map_sum, map_mul]
  have hmap_add : ∀ A B : Matrix (Fin 12) (Fin 12) ℤ, (A + B).map f = A.map f + B.map f := fun A B => by
    ext i j; simp
  have hmap_sub : ∀ A B : Matrix (Fin 12) (Fin 12) ℤ, (A - B).map f = A.map f - B.map f := fun A B => by
    ext i j; simp
  have hmap_one : (1 : Matrix (Fin 12) (Fin 12) ℤ).map f = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have hmap_zero : (0 : Matrix (Fin 12) (Fin 12) ℤ).map f = 0 := by
    ext i j; simp
  have hmap_mv : ∀ (A : Matrix (Fin 12) (Fin 12) ℤ) (v : Fin 12 → ℤ),
      (fun i => f ((A *ᵥ v) i)) = A.map f *ᵥ (fun j => f (v j)) := fun A v => by
    ext i; simp [Matrix.mulVec, dotProduct, map_sum, map_mul]
  have hpow : ∀ k : ℕ, D12Q ^ k = (D12lit ^ k).map f := fun k => by
    induction k with
    | zero => simp [D12Q, hmap_one]
    | succ k ih => rw [pow_succ, pow_succ, ih, ← hmap_mul]
  have hp12_eq : p12Q = Polynomial.X ^ 12 + q12Z.map f := by
    simp [p12Q, p12Z, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X]
  have hp12_monic : p12Q.Monic := by
    rw [hp12_eq]
    exact Polynomial.monic_X_pow_add q12Q_deg_lt
  have hp12_deg : p12Q.degree = (12 : ℕ) := by
    rw [hp12_eq, Polynomial.degree_add_eq_left_of_degree_lt (by simpa [Polynomial.degree_X_pow] using q12Q_deg_lt),
      Polynomial.degree_X_pow]
  have haeval_p12 : Polynomial.aeval D12Q p12Q = 0 := by
    have hch := congrArg (Matrix.map · f) d12_cayley_hamilton_Z
    simp only [hmap_add, hmap_sub, hmap_one, hmap_zero] at hch
    simp only [p12Q, p12Z, q12Z, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
      Polynomial.map_one, Polynomial.map_X, map_add, map_sub, map_pow, map_one,
      Polynomial.aeval_X]
    rw [hpow 12, hpow 11, hpow 9, hpow 8, hpow 7, hpow 6, hpow 5, hpow 4, hpow 3]
    dsimp only [D12Q]
    rw [← hch]
    abel
  have hmin_gt : ∀ q : Polynomial ℚ, q.degree < p12Q.degree → q = 0 ∨ Polynomial.aeval D12Q q ≠ 0 := by
    intro q hdeg
    by_cases hq0 : q = 0
    · exact Or.inl hq0
    · right
      intro haev
      have hndeg : q.natDegree < 12 := by
        rw [hp12_deg] at hdeg
        exact (Polynomial.natDegree_lt_iff_degree_lt hq0).mpr hdeg
      have hsum : q = ∑ j ∈ Finset.range 12, Polynomial.C (q.coeff j) * Polynomial.X ^ j :=
        Polynomial.as_sum_range_C_mul_X_pow' q hndeg
      have hsum_fin : q = ∑ j : Fin 12, Polynomial.C (q.coeff j.val) * Polynomial.X ^ j.val := by
        rw [Fin.sum_univ_eq_sum_range (fun j => Polynomial.C (q.coeff j) * Polynomial.X ^ j) 12]
        exact hsum
      let e0Q : Fin 12 → ℚ := fun i => f (eVec 12 0 i)
      have hmv : (Polynomial.aeval D12Q q) *ᵥ e0Q = 0 := by rw [haev, Matrix.zero_mulVec]
      rw [hsum_fin, map_sum] at hmv
      simp only [map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow, Algebra.algebraMap_eq_smul_one,
        smul_mul_assoc, one_mul, Matrix.sum_mulVec, Matrix.smul_mulVec] at hmv
      have hk_Q : ∀ j : Fin 12, (D12Q ^ j.val) *ᵥ e0Q = fun i => (K12_mat.map f) i j := fun j => by
        rw [hpow j.val]
        change (D12lit ^ j.val).map f *ᵥ (fun k => f (eVec 12 0 k)) = _
        rw [← hmap_mv]
        ext i
        simp [k12_cols j]
      simp_rw [hk_Q] at hmv
      have hK_mv : (K12_mat.map f) *ᵥ (fun j : Fin 12 => q.coeff j.val) = 0 := by
        ext i
        simpa [Matrix.mulVec, dotProduct, mul_comm, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
          congrFun hmv i
      have hc0 : (fun j : Fin 12 => q.coeff j.val) = 0 := by
        calc (fun j : Fin 12 => q.coeff j.val)
            = (1 : Matrix (Fin 12) (Fin 12) ℚ) *ᵥ (fun j : Fin 12 => q.coeff j.val) := by rw [Matrix.one_mulVec]
          _ = ((K12_inv_mat.map f) * (K12_mat.map f)) *ᵥ (fun j : Fin 12 => q.coeff j.val) := by
                rw [← hmap_mul, k12_inv_mul, hmap_one]
          _ = (K12_inv_mat.map f) *ᵥ ((K12_mat.map f) *ᵥ (fun j : Fin 12 => q.coeff j.val)) := by
                rw [Matrix.mulVec_mulVec]
          _ = 0 := by rw [hK_mv, Matrix.mulVec_zero]
      have hq_zero : q = 0 := by
        rw [hsum_fin]
        exact Finset.sum_eq_zero fun j _ => by simp [congrFun hc0 j]
      exact hq0 hq_zero
  have hp12_eq_min : p12Q = minpoly ℚ D12Q :=
    minpoly.unique' ℚ D12Q hp12_monic haeval_p12 hmin_gt
  have hchar_eq_min : D12Q.charpoly = minpoly ℚ D12Q := by
    refine minpoly.unique' ℚ D12Q D12Q.charpoly_monic (Matrix.aeval_self_charpoly D12Q) ?_
    intro q hdeg
    have hcd : D12Q.charpoly.degree = (12 : ℕ) := by simp [Matrix.charpoly_degree_eq_dim]
    rw [hcd, ← hp12_deg] at hdeg
    exact hmin_gt q hdeg
  have hcharQ : D12Q.charpoly = p12Q := hchar_eq_min.trans hp12_eq_min.symm
  rw [show D12Q = D12lit.map f from rfl, Matrix.charpoly_map] at hcharQ
  exact Polynomial.map_injective f (by exact Int.cast_injective) hcharQ

private lemma f12_g12_d12_e8_action (r : Fin 8 → ℤ) :
    ((∀ i : Fin 12, 8 ≤ i.val → (F12lit *ᵥ embed8to12 r) i = 0) ↔ r 7 = 0) ∧
    (∀ i : Fin 12, 8 ≤ i.val → (G12lit *ᵥ embed8to12 r) i = 0) ∧
    ((∀ i : Fin 12, 8 ≤ i.val → (D12lit *ᵥ embed8to12 r) i = 0) ↔ r 7 = 0) := by
  have hF8 : (F12lit *ᵥ embed8to12 r) 8 = r 7 ∧ (F12lit *ᵥ embed8to12 r) 9 = 0 ∧
      (F12lit *ᵥ embed8to12 r) 10 = 0 ∧ (F12lit *ᵥ embed8to12 r) 11 = 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      (simp [F12lit, embed8to12, Matrix.mulVec, dotProduct, Fin.sum_univ_succ])
  have hG8 : (G12lit *ᵥ embed8to12 r) 8 = 0 ∧ (G12lit *ᵥ embed8to12 r) 9 = 0 ∧
      (G12lit *ᵥ embed8to12 r) 10 = 0 ∧ (G12lit *ᵥ embed8to12 r) 11 = 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      (simp [G12lit, embed8to12, Matrix.mulVec, dotProduct, Fin.sum_univ_succ])
  have hD8 : (D12lit *ᵥ embed8to12 r) 8 = r 7 ∧ (D12lit *ᵥ embed8to12 r) 9 = r 7 ∧
      (D12lit *ᵥ embed8to12 r) 10 = 0 ∧ (D12lit *ᵥ embed8to12 r) 11 = 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      (simp [D12lit, embed8to12, Matrix.mulVec, dotProduct, Fin.sum_univ_succ])
  refine ⟨⟨fun h => by simpa [hF8.1] using h 8 (by decide), fun hr7 i hi => ?_⟩,
    fun i hi => ?_, ⟨fun h => by simpa [hD8.1] using h 8 (by decide), fun hr7 i hi => ?_⟩⟩
  · fin_cases i <;> first | exact absurd hi (by decide) | simp [hF8, hr7]
  · fin_cases i <;> first | exact absurd hi (by decide) | simp [hG8]
  · fin_cases i <;> first | exact absurd hi (by decide) | simp [hD8, hr7]

private def F8sub : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of fun i j => F12lit ⟨i.val, by omega⟩ ⟨j.val, by omega⟩

private def G8sub : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of fun i j => G12lit ⟨i.val, by omega⟩ ⟨j.val, by omega⟩

private def D8sub : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of fun i j => D12lit ⟨i.val, by omega⟩ ⟨j.val, by omega⟩

private lemma proj12to8_sub_eq (r : Fin 8 → ℤ) :
    proj12to8 (F12lit *ᵥ embed8to12 r) = F8sub *ᵥ r ∧
    proj12to8 (G12lit *ᵥ embed8to12 r) = G8sub *ᵥ r ∧
    proj12to8 (D12lit *ᵥ embed8to12 r) = D8sub *ᵥ r := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (ext i; fin_cases i <;>
      simp [proj12to8, F8sub, G8sub, D8sub, F12lit, G12lit, D12lit, embed8to12,
        Matrix.mulVec, dotProduct, Fin.sum_univ_succ])

private def inBounds16 (v : Fin 8 → ℤ) : Bool :=
  (List.finRange 8).all fun i => decide (-16 ≤ v i ∧ v i < 16)

private def keyIn240 (v : Fin 8 → ℤ) : Bool :=
  inBounds16 v && decide (rootKey32 v ∈ rootKeys240)

private lemma mem_rootList_of_keyIn240 {v : Fin 8 → ℤ} (h : keyIn240 v = true) :
    v ∈ rootList (k := 8) P8 := by
  unfold keyIn240 inBounds16 at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    decide_eq_true_eq] at h
  exact (mem_rootList_iff_key h.1).mpr h.2

private lemma e8_kept_subroots :
    (∀ r ∈ rootList (k := 8) P8, r 7 = 0 → proj12to8 (F12lit *ᵥ embed8to12 r) ∈ rootList (k := 8) P8) ∧
    (∀ r ∈ rootList (k := 8) P8, proj12to8 (G12lit *ᵥ embed8to12 r) ∈ rootList (k := 8) P8) ∧
    (∀ r ∈ rootList (k := 8) P8, r 7 = 0 → proj12to8 (D12lit *ᵥ embed8to12 r) ∈ rootList (k := 8) P8) ∧
    ((rootList (k := 8) P8).filter fun r => decide (r 7 = 0)).length = 126 ∧
    (rootList (k := 8) P8).length = 240 := by
  have hF_bd : ∀ r ∈ rootList (k := 8) P8, r 7 = 0 → keyIn240 (F8sub *ᵥ r) = true := by decide +kernel
  have hG_bd : ∀ r ∈ rootList (k := 8) P8, keyIn240 (G8sub *ᵥ r) = true := by decide +kernel
  have hD_bd : ∀ r ∈ rootList (k := 8) P8, r 7 = 0 → keyIn240 (D8sub *ᵥ r) = true := by decide +kernel
  refine ⟨fun r hr hr7 => by rw [(proj12to8_sub_eq r).1]; exact mem_rootList_of_keyIn240 (hF_bd r hr hr7),
    fun r hr => by rw [(proj12to8_sub_eq r).2.1]; exact mem_rootList_of_keyIn240 (hG_bd r hr),
    fun r hr hr7 => by rw [(proj12to8_sub_eq r).2.2]; exact mem_rootList_of_keyIn240 (hD_bd r hr hr7),
    by decide +kernel, by decide +kernel⟩

/-- **Theorem 6 (`E12_Bipartite_HalfSteps_F12_G12_CharPoly_And_E8_RootCount`, `CRY-410`, Read AQ, `shape, not a result`):**
1. Exact bipartite half-steps `F12lit` (`{1,2,4,6,8,10}`) and `G12lit` (`{0,3,5,7,9,11}`), and
   bipartite Coxeter element `D12lit = G12lit * F12lit`:
   `F12lit * F12lit = 1`, `G12lit * G12lit = 1`, `D12litᵀ * cartanE 12 * D12lit = cartanE 12`.
2. Exact Cayley-Hamilton identity and exact characteristic polynomial:
   `D12lit.charpoly = X^12 + X^11 - X^9 - X^8 - X^7 - X^6 - X^5 - X^4 - X^3 + X + 1`,
   `D12lit.det = 1`, `D12lit.trace = -1`.
3. Action on closing null root `delta9_12`:
   `F12lit *ᵥ delta9_12 = delta9_12` and `D12lit *ᵥ delta9_12 = G12lit *ᵥ delta9_12 = delta9_12 + eVec 12 9`.
4. Exact root preservation counts over ALL `240` `E_8` roots (`rootList (k := 8) P8` embedded via
   `embed8to12`) and ALL `12` `A_3^{space}` roots (`a3SpaceRoots12`):
   `(F12lit, G12lit, D12lit)` preserve **`(126, 240, 126)` of `240` `E_8` roots** inside `E_8`,
   and **`(6, 12, 6)` of `12` `A_3^{space}` roots** inside `A_3^{space}`! -/
theorem E12_Bipartite_HalfSteps_F12_G12_CharPoly_And_E8_RootCount :
    ((∀ v : Fin 12 → ℤ, F12lit *ᵥ v = ([1, 2, 4, 6, 8, 10] : List (Fin 12)).foldl (fun u k => sE 12 k u) v) ∧
      (∀ v : Fin 12 → ℤ, G12lit *ᵥ v = ([0, 3, 5, 7, 9, 11] : List (Fin 12)).foldl (fun u k => sE 12 k u) v) ∧
      F12lit * F12lit = 1 ∧ G12lit * G12lit = 1 ∧ G12lit * F12lit = D12lit ∧
      F12litᵀ * cartanE 12 * F12lit = cartanE 12 ∧
      G12litᵀ * cartanE 12 * G12lit = cartanE 12 ∧
      D12litᵀ * cartanE 12 * D12lit = cartanE 12) ∧
    (D12lit ^ 12 + D12lit ^ 11 - D12lit ^ 9 - D12lit ^ 8 - D12lit ^ 7 -
      D12lit ^ 6 - D12lit ^ 5 - D12lit ^ 4 - D12lit ^ 3 + D12lit + 1 = 0 ∧
      D12lit.charpoly = p12Z ∧ D12lit.det = 1 ∧ D12lit.trace = -1) ∧
    (F12lit *ᵥ delta9_12 = delta9_12 ∧
      G12lit *ᵥ delta9_12 = delta9_12 + eVec 12 9 ∧
      D12lit *ᵥ delta9_12 = delta9_12 + eVec 12 9) ∧
    (((rootList (k := 8) P8).filter fun r =>
        decide ((∀ i : Fin 12, 8 ≤ i.val → (F12lit *ᵥ embed8to12 r) i = 0))).length = 126 ∧
      (∀ r ∈ rootList (k := 8) P8, r 7 = 0 →
        proj12to8 (F12lit *ᵥ embed8to12 r) ∈ rootList (k := 8) P8) ∧
      ((rootList (k := 8) P8).filter fun r =>
        decide ((∀ i : Fin 12, 8 ≤ i.val → (G12lit *ᵥ embed8to12 r) i = 0))).length = 240 ∧
      (∀ r ∈ rootList (k := 8) P8,
        proj12to8 (G12lit *ᵥ embed8to12 r) ∈ rootList (k := 8) P8) ∧
      ((rootList (k := 8) P8).filter fun r =>
        decide ((∀ i : Fin 12, 8 ≤ i.val → (D12lit *ᵥ embed8to12 r) i = 0))).length = 126 ∧
      (∀ r ∈ rootList (k := 8) P8, r 7 = 0 →
        proj12to8 (D12lit *ᵥ embed8to12 r) ∈ rootList (k := 8) P8)) ∧
    ((a3SpaceRoots12.filter fun r => decide (F12lit *ᵥ r ∈ a3SpaceRoots12)).length = 6 ∧
      (a3SpaceRoots12.filter fun r => decide (G12lit *ᵥ r ∈ a3SpaceRoots12)).length = 12 ∧
      (a3SpaceRoots12.filter fun r => decide (D12lit *ᵥ r ∈ a3SpaceRoots12)).length = 6) := by
  have hdet : D12lit.det = 1 := by
    rw [Matrix.det_eq_sign_charpoly_coeff, d12_charpoly_eq]
    simp [p12Z, q12Z, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]
  have htr : D12lit.trace = -1 := by decide +kernel
  have hF_cnt : ((rootList (k := 8) P8).filter fun r =>
      decide ((∀ i : Fin 12, 8 ≤ i.val → (F12lit *ᵥ embed8to12 r) i = 0))).length = 126 := by
    have hcongr : ((rootList (k := 8) P8).filter fun r =>
        decide ((∀ i : Fin 12, 8 ≤ i.val → (F12lit *ᵥ embed8to12 r) i = 0))) =
        ((rootList (k := 8) P8).filter fun r => decide (r 7 = 0)) := by
      refine List.filter_congr fun r _ => ?_
      by_cases hr7 : r 7 = 0
      · have hL : ∀ i : Fin 12, 8 ≤ i.val → (F12lit *ᵥ embed8to12 r) i = 0 :=
          (f12_g12_d12_e8_action r).1.mpr hr7
        rw [decide_eq_true hL, decide_eq_true hr7]
      · have hL : ¬ ∀ i : Fin 12, 8 ≤ i.val → (F12lit *ᵥ embed8to12 r) i = 0 :=
          mt (f12_g12_d12_e8_action r).1.mp hr7
        rw [decide_eq_false hL, decide_eq_false hr7]
    rw [hcongr, e8_kept_subroots.2.2.2.1]
  have hG_cnt : ((rootList (k := 8) P8).filter fun r =>
      decide ((∀ i : Fin 12, 8 ≤ i.val → (G12lit *ᵥ embed8to12 r) i = 0))).length = 240 := by
    have hcongr : ((rootList (k := 8) P8).filter fun r =>
        decide ((∀ i : Fin 12, 8 ≤ i.val → (G12lit *ᵥ embed8to12 r) i = 0))) =
        rootList (k := 8) P8 := by
      rw [List.filter_eq_self]
      intro r _
      exact decide_eq_true (f12_g12_d12_e8_action r).2.1
    rw [hcongr, e8_kept_subroots.2.2.2.2]
  have hD_cnt : ((rootList (k := 8) P8).filter fun r =>
      decide ((∀ i : Fin 12, 8 ≤ i.val → (D12lit *ᵥ embed8to12 r) i = 0))).length = 126 := by
    have hcongr : ((rootList (k := 8) P8).filter fun r =>
        decide ((∀ i : Fin 12, 8 ≤ i.val → (D12lit *ᵥ embed8to12 r) i = 0))) =
        ((rootList (k := 8) P8).filter fun r => decide (r 7 = 0)) := by
      refine List.filter_congr fun r _ => ?_
      by_cases hr7 : r 7 = 0
      · have hL : ∀ i : Fin 12, 8 ≤ i.val → (D12lit *ᵥ embed8to12 r) i = 0 :=
          (f12_g12_d12_e8_action r).2.2.mpr hr7
        rw [decide_eq_true hL, decide_eq_true hr7]
      · have hL : ¬ ∀ i : Fin 12, 8 ≤ i.val → (D12lit *ᵥ embed8to12 r) i = 0 :=
          mt (f12_g12_d12_e8_action r).2.2.mp hr7
        rw [decide_eq_false hL, decide_eq_false hr7]
    rw [hcongr, e8_kept_subroots.2.2.2.1]
  refine ⟨f12_g12_d12_basic,
    ⟨d12_cayley_hamilton_Z, d12_charpoly_eq, hdet, htr⟩,
    ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩,
    ⟨hF_cnt, e8_kept_subroots.1, hG_cnt, e8_kept_subroots.2.1, hD_cnt, e8_kept_subroots.2.2.1⟩,
    ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩

/-! ## Axiom check on all 6 headline theorems -/

#print axioms Cl3_16D_To_8D_InvariantBlock_And_SInv_Parity
#print axioms S1_Householder_To_TwoStep_Wave_Equivalence
#print axioms E12_E8Perp_Equals_E6Perp_Gram_Isometry
#print axioms E12_Unique_E8Identity_Z2Twist_And_LevelParity_GhostFix
#print axioms E12_A3Fam_A3Space_Commute_And_L3_126_RealRoot_WeylDescents
#print axioms E12_Bipartite_HalfSteps_F12_G12_CharPoly_And_E8_RootCount

end Physics.SpaceTime.E12ParityAndS1WaveBridge
