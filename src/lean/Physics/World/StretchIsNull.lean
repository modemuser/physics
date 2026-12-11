import Mathlib
import Physics.Particles.ThreeAndFamilies
import Physics.Tick.TickIsThreeClocks

/-!
# The stretch is null

**Records:** CRY-1242
**Shows:**
- `C10_isometry`, `C11_isometry`, `C12_isometry`, `C13_isometry`: `C_nᵀ * G_n * C_n = G_n`.
- `isometry_eigenvector_null`: `Mᵀ G M = G → M *ᵥ v = ρ • v → ρ^2 ≠ 1 → v ⬝ᵥ (G *ᵥ v) = 0`.
- `split null opposite norms`: for `G = blockDiag G_E G_L`, `v ⬝ᵥ (G *ᵥ v) = 0 → v_E ⬝ᵥ (G_E *ᵥ v_E) = -(v_L ⬝ᵥ (G_L *ᵥ v_L))`.
- `link_part_geometric_10` .. `link_part_geometric_13`: in the `E_8 ⊕ L` split basis, `C_n v = ρ v` implies `a_{j+1} = ρ * a_j` for all `j + 1 < n - 8`.
- `A1234_charpoly`: `(A_1 * A_2 * A_3 * A_4).charpoly = (X - 1)^6 * (X^2 + X + 1) * (X^4 + X^3 + X^2 + X + 1)` over `ℤ[X]`.
**Does not show:**
- Explicit Cartan matrices `cartanMat n`, outward turns `C_n` (`n = 10..13`), `E_8 ⊕ L` split basis `splitP n`, and `E_12` matrices `A_1..A_4` (`A_j = K T_j`).
- Rational block-diagonalising basis `B_par` (`det = -108000`) for `P = A_1 * A_2 * A_3 * A_4`.
- Existence/irrationality of the Salem eigenvalue `ρ_n > 1` for `n = 11, 12, 13` (see `earlier stage/OneCubicAboveTheStack` for `n = 10` and `P_n`).
- Linear growth rate of `(A_1 A_2 A_3 A_4)^k` (though the `3 × 3` Jordan block at `1` is explicit in `D_par`).
**Rests on:** none (mathematics only)
-/

namespace Physics.World.StretchIsNull

open Matrix Polynomial
open Physics.Tick.TickIsThreeClocks (theta c8)

set_option maxHeartbeats 8000000

def cartanMat (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j =>
    let a := i.1 + 1
    let b := j.1 + 1
    if a = b then 2
    else if (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1) ∨
            (a = 3 ∧ b = 4) ∨ (a = 4 ∧ b = 3) ∨
            (a = 2 ∧ b = 4) ∨ (a = 4 ∧ b = 2) ∨
            (4 ≤ a ∧ a + 1 = b) ∨ (4 ≤ b ∧ b + 1 = a) then -1
    else 0

def reflSimpleN {n : ℕ} (C : Matrix (Fin n) (Fin n) ℤ) (k : Fin n) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => (if i = j then 1 else 0) - (if i = k then C k j else 0)

def wordMat {n : ℕ} (C : Matrix (Fin n) (Fin n) ℤ) : List (Fin n) → Matrix (Fin n) (Fin n) ℤ
  | [] => 1
  | k :: rest => wordMat C rest * reflSimpleN C k

def outwardOrder (n : ℕ) : List (Fin n) :=
  let head : List ℕ := [3, 1, 2, 4, 0]
  let tail : List ℕ := (List.range n).drop 5
  (head ++ tail).filterMap fun k => if h : k < n then some ⟨k, h⟩ else none

def Cturn (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  wordMat (cartanMat n) (outwardOrder n)

/-! ## §1 Isometry `C_nᵀ * G_n * C_n = G_n` for `n = 10..13` -/

theorem C10_isometry : (Cturn 10)ᵀ * cartanMat 10 * Cturn 10 = cartanMat 10 := by decide +kernel
theorem C11_isometry : (Cturn 11)ᵀ * cartanMat 11 * Cturn 11 = cartanMat 11 := by decide +kernel
theorem C12_isometry : (Cturn 12)ᵀ * cartanMat 12 * Cturn 12 = cartanMat 12 := by decide +kernel
theorem C13_isometry : (Cturn 13)ᵀ * cartanMat 13 * Cturn 13 = cartanMat 13 := by decide +kernel

/-! ## §2 Null eigenvector and opposite-length splitting -/

theorem isometry_eigenvector_null {n : ℕ} {K : Type*} [Field K]
    (M G : Matrix (Fin n) (Fin n) K) (v : Fin n → K) (ρ : K)
    (hIso : Mᵀ * G * M = G) (hEig : M *ᵥ v = ρ • v) (hRho : ρ ^ 2 ≠ 1) :
    v ⬝ᵥ (G *ᵥ v) = 0 := by
  have h1 : (M *ᵥ v) ⬝ᵥ (G *ᵥ (M *ᵥ v)) = v ⬝ᵥ (G *ᵥ v) := by
    conv_rhs =>
      rw [← hIso, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have h2 : (M *ᵥ v) ⬝ᵥ (G *ᵥ (M *ᵥ v)) = ρ ^ 2 * (v ⬝ᵥ (G *ᵥ v)) := by
    rw [hEig, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    ring
  have hdiff : (ρ ^ 2 - 1) * (v ⬝ᵥ (G *ᵥ v)) = 0 := by
    rw [h1] at h2
    calc
      (ρ ^ 2 - 1) * (v ⬝ᵥ (G *ᵥ v)) = ρ ^ 2 * (v ⬝ᵥ (G *ᵥ v)) - v ⬝ᵥ (G *ᵥ v) := by ring
      _ = 0 := sub_eq_zero.mpr h2.symm
  exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hRho)

theorem split_null_opposite_norms {a b : ℕ} {K : Type*} [CommRing K]
    (GE : Matrix (Fin a) (Fin a) K) (GLm : Matrix (Fin b) (Fin b) K)
    (vE : Fin a → K) (vL : Fin b → K)
    (hNull : Sum.elim vE vL ⬝ᵥ (Matrix.fromBlocks GE 0 0 GLm *ᵥ Sum.elim vE vL) = 0) :
    vE ⬝ᵥ (GE *ᵥ vE) = -(vL ⬝ᵥ (GLm *ᵥ vL)) := by
  have hmul : Matrix.fromBlocks GE (0 : Matrix (Fin a) (Fin b) K) 0 GLm *ᵥ Sum.elim vE vL =
      Sum.elim (GE *ᵥ vE) (GLm *ᵥ vL) := by
    rw [Matrix.fromBlocks_mulVec]
    simp
  rw [hmul] at hNull
  simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] at hNull
  change vE ⬝ᵥ (GE *ᵥ vE) + vL ⬝ᵥ (GLm *ᵥ vL) = 0 at hNull
  exact eq_neg_of_add_eq_zero_left hNull

/-! ## §3 Geometric link progression `a_{j+1} = ρ a_j` in `E_8 ⊕ L` -/

def thetaN (n : ℕ) (i : Fin n) : ℤ :=
  if h : i.1 < 8 then theta ⟨i.1, h⟩ else 0

def nullLinkZ (n : ℕ) (k : Fin (n - 8)) (i : Fin n) : ℤ :=
  if i.1 < 8 then -thetaN n i
  else if i.1 < 8 + (k.1 + 1) then -1 else 0

/-- Change-of-basis matrix `P` from `(E_8, n_1..n_{n-8})` split coordinates to simple-root coords. -/
def splitP (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j =>
    if hj : j.1 < 8 then (if i = j then 1 else 0)
    else nullLinkZ n ⟨j.1 - 8, by omega⟩ i

/-- Inverse change-of-basis matrix `P⁻¹` (exact over `ℤ`, verified by `splitP_inv`). -/
def splitPinv (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j =>
    if hi : i.1 < 8 then
      if j.1 < 8 then (if i = j then 1 else 0)
      else if j.1 = 8 then -(theta ⟨i.1, hi⟩)
      else 0
    else
      if j.1 = i.1 then -1
      else if i.1 + 1 = j.1 then 1
      else 0

def Csplit (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  splitPinv n * Cturn n * splitP n

theorem splitP_inv_10 : splitPinv 10 * splitP 10 = 1 := by decide +kernel
theorem splitP_inv_11 : splitPinv 11 * splitP 11 = 1 := by decide +kernel
theorem splitP_inv_12 : splitPinv 12 * splitP 12 = 1 := by decide +kernel
theorem splitP_inv_13 : splitPinv 13 * splitP 13 = 1 := by decide +kernel

private lemma link_rows_10 :
    ∀ k : Fin 1, ∀ m : Fin 10, (Csplit 10) ⟨8 + k.1, by omega⟩ m = if m.1 = 9 + k.1 then 1 else 0 := by
  decide +kernel
private lemma link_rows_11 :
    ∀ k : Fin 2, ∀ m : Fin 11, (Csplit 11) ⟨8 + k.1, by omega⟩ m = if m.1 = 9 + k.1 then 1 else 0 := by
  decide +kernel
private lemma link_rows_12 :
    ∀ k : Fin 3, ∀ m : Fin 12, (Csplit 12) ⟨8 + k.1, by omega⟩ m = if m.1 = 9 + k.1 then 1 else 0 := by
  decide +kernel
private lemma link_rows_13 :
    ∀ k : Fin 4, ∀ m : Fin 13, (Csplit 13) ⟨8 + k.1, by omega⟩ m = if m.1 = 9 + k.1 then 1 else 0 := by
  decide +kernel

private lemma link_geom_of_row {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) (ρ : ℝ)
    (hEig : M *ᵥ v = ρ • v) (r c : Fin n) (hrow : ∀ m : Fin n, M r m = if m = c then 1 else 0) :
    v c = ρ * v r := by
  have h1 : (M *ᵥ v) r = ρ * v r := by rw [hEig]; rfl
  have h2 : (M *ᵥ v) r = v c := by
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single c]
    · simp [hrow c]
    · intro m _ hmc; simp [hrow m, hmc]
    · intro hm; exact absurd (Finset.mem_univ c) hm
  exact h2.symm.trans h1

theorem link_part_geometric_10 (v : Fin 10 → ℝ) (ρ : ℝ)
    (hEig : (Csplit 10).map (Int.cast : ℤ → ℝ) *ᵥ v = ρ • v) :
    v ⟨9, by omega⟩ = ρ * v ⟨8, by omega⟩ := by
  refine link_geom_of_row _ v ρ hEig ⟨8, by omega⟩ ⟨9, by omega⟩ fun m => ?_
  have h : (Csplit 10) ⟨8, by omega⟩ m = if m.1 = 9 then 1 else 0 := link_rows_10 ⟨0, by omega⟩ m
  simp only [Matrix.map_apply, h, Fin.ext_iff]
  split_ifs <;> simp

theorem link_part_geometric_11 (v : Fin 11 → ℝ) (ρ : ℝ)
    (hEig : (Csplit 11).map (Int.cast : ℤ → ℝ) *ᵥ v = ρ • v)
    (k : Fin 2) :
    v ⟨9 + k.1, by omega⟩ = ρ * v ⟨8 + k.1, by omega⟩ := by
  refine link_geom_of_row _ v ρ hEig ⟨8 + k.1, by omega⟩ ⟨9 + k.1, by omega⟩ fun m => ?_
  have h := link_rows_11 k m
  simp only [Matrix.map_apply, h, Fin.ext_iff]
  split_ifs <;> simp

theorem link_part_geometric_12 (v : Fin 12 → ℝ) (ρ : ℝ)
    (hEig : (Csplit 12).map (Int.cast : ℤ → ℝ) *ᵥ v = ρ • v)
    (k : Fin 3) :
    v ⟨9 + k.1, by omega⟩ = ρ * v ⟨8 + k.1, by omega⟩ := by
  refine link_geom_of_row _ v ρ hEig ⟨8 + k.1, by omega⟩ ⟨9 + k.1, by omega⟩ fun m => ?_
  have h := link_rows_12 k m
  simp only [Matrix.map_apply, h, Fin.ext_iff]
  split_ifs <;> simp

theorem link_part_geometric_13 (v : Fin 13 → ℝ) (ρ : ℝ)
    (hEig : (Csplit 13).map (Int.cast : ℤ → ℝ) *ᵥ v = ρ • v)
    (k : Fin 4) :
    v ⟨9 + k.1, by omega⟩ = ρ * v ⟨8 + k.1, by omega⟩ := by
  refine link_geom_of_row _ v ρ hEig ⟨8 + k.1, by omega⟩ ⟨9 + k.1, by omega⟩ fun m => ?_
  have h := link_rows_13 k m
  simp only [Matrix.map_apply, h, Fin.ext_iff]
  split_ifs <;> simp

/-! ## §4 `A_1 A_2 A_3 A_4` at `E_12` has charpoly `(X - 1)^6 Φ_3 Φ_5` -/

def reflRoot12 (r : Fin 12 → ℤ) : Matrix (Fin 12) (Fin 12) ℤ :=
  Matrix.of fun i j => (if i = j then 1 else 0) - r i * (cartanMat 12 *ᵥ r) j

def beta12 (j : Fin 4) : Fin 12 → ℤ :=
  -nullLinkZ 12 j - thetaN 12

def c8_12 : Matrix (Fin 12) (Fin 12) ℤ :=
  wordMat (cartanMat 12) [3, 1, 2, 4, 0, 5, 6, 7]

def T12 (j : Fin 4) : Matrix (Fin 12) (Fin 12) ℤ := reflRoot12 (beta12 j) * c8_12

def K12 : Matrix (Fin 12) (Fin 12) ℤ :=
  wordMat (cartanMat 12) [9, 10, 11]

def A12 (j : Fin 4) : Matrix (Fin 12) (Fin 12) ℤ := K12 * T12 j

def A1234 : Matrix (Fin 12) (Fin 12) ℤ := A12 0 * A12 1 * A12 2 * A12 3

def Bpar : Matrix (Fin 12) (Fin 12) ℤ :=
  !![16,  6,  -9, 1, 0, 0,  0,  1,  1, -1,  0,  1;
     24,  6, -20, 2, 0, 0,  0,  0, -1,  1, -1,  1;
     32,  8, -17, 2, 0, 0, -1,  1,  0, -1,  1,  0;
     48,  6, -23, 3, 0, 0,  0,  0,  0,  0,  0,  1;
     40, 10, -12, 2, 0, 0,  1, -1,  0,  0,  0,  0;
     32, 12, -14, 2, 0, 0,  0, -1,  1,  0,  0,  0;
     24, 12,   0, 1, 0, 0,  0,  0,  0,  1,  0,  0;
     16, 10,   0, 1, 0, 0,  1, -1,  0,  0,  1,  0;
      8,  6,  15, 0, 0, 0,  0, -1,  0,  0,  0,  1;
      8,  6,   0, 0, 1, 0,  0, -1,  0,  0,  0,  1;
      8,  6,   0, 0, 0, 1,  0, -1,  0,  0,  0,  1;
      8,  6,   0, 0, 0, 0,  0, -1,  0,  0,  0,  1]

def BparAdj : Matrix (Fin 12) (Fin 12) ℤ :=
  !![   900,   4050,     0,  -2700,  -4050,   3150,  -3150,   4050,   1500,       0,       0,  -3750;
      -3600,  -5400, -3600,  10800,  -1800,  -1800,  -1800,  -1800,      0,       0,       0,  -1800;
          0,      0,     0,      0,      0,      0,      0,      0,  -7200,       0,       0,   7200;
          0, -54000,     0,      0,  54000, -54000,  54000, -54000, -79200,       0,       0, 133200;
          0,      0,     0,      0,      0,      0,      0,      0,      0, -108000,       0, 108000;
          0,      0,     0,      0,      0,      0,      0,      0,      0,       0, -108000, 108000;
     -36000,      0, 36000,      0, -36000,  36000,      0, -36000,  24000,       0,       0,  12000;
     -36000,      0,     0,      0,      0,  36000, -36000,      0,  12000,       0,       0,  24000;
     -21600,  43200, 43200, -43200,  43200, -43200, -21600,      0,  21600,       0,       0,      0;
      21600,  21600, 43200, -64800,  64800,      0, -64800, -21600,  43200,       0,       0, -21600;
      21600,  43200,     0, -64800,  64800,  21600, -21600, -64800,  43200,       0,       0, -43200;
     -21600,      0, 21600, -43200,  43200,  21600,      0, -21600,      0,       0,       0, -43200]

def Dpar : Matrix (Fin 12) (Fin 12) ℤ :=
  !![1, 1, 0, 0, 0, 0, 0,  0, 0, 0, 0,  0;
     0, 1, 1, 0, 0, 0, 0,  0, 0, 0, 0,  0;
     0, 0, 1, 0, 0, 0, 0,  0, 0, 0, 0,  0;
     0, 0, 0, 1, 0, 0, 0,  0, 0, 0, 0,  0;
     0, 0, 0, 0, 1, 0, 0,  0, 0, 0, 0,  0;
     0, 0, 0, 0, 0, 1, 0,  0, 0, 0, 0,  0;
     0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0,  0;
     0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0,  0;
     0, 0, 0, 0, 0, 0, 0,  0, 0, 0, 0, -1;
     0, 0, 0, 0, 0, 0, 0,  0, 1, 0, 0, -1;
     0, 0, 0, 0, 0, 0, 0,  0, 0, 1, 0, -1;
     0, 0, 0, 0, 0, 0, 0,  0, 0, 0, 1, -1]

private lemma Bpar_inv_Z : Bpar * BparAdj = (-108000 : ℤ) • 1 := by
  decide +kernel

private def c8_val : Matrix (Fin 12) (Fin 12) ℤ :=
  !![  0,   1,   0,  -1,   1,   0,   0,   0,   0,   0,   0,   0;
       0,   0,   1,  -1,   1,   0,   0,   0,   0,   0,   0,   0;
       1,   1,   0,  -1,   1,   0,   0,   0,   0,   0,   0,   0;
       0,   1,   1,  -1,   1,   0,   0,   0,   0,   0,   0,   0;
       0,   1,   1,  -1,   0,   1,   0,   0,   0,   0,   0,   0;
       0,   1,   1,  -1,   0,   0,   1,   0,   0,   0,   0,   0;
       0,   1,   1,  -1,   0,   0,   0,   1,   0,   0,   0,   0;
       0,   1,   1,  -1,   0,   0,   0,   0,   1,   0,   0,   0;
       0,   0,   0,   0,   0,   0,   0,   0,   1,   0,   0,   0;
       0,   0,   0,   0,   0,   0,   0,   0,   0,   1,   0,   0;
       0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   1,   0;
       0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   1]

private def K12_val : Matrix (Fin 12) (Fin 12) ℤ :=
  !![  1,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0;
       0,   1,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0;
       0,   0,   1,   0,   0,   0,   0,   0,   0,   0,   0,   0;
       0,   0,   0,   1,   0,   0,   0,   0,   0,   0,   0,   0;
       0,   0,   0,   0,   1,   0,   0,   0,   0,   0,   0,   0;
       0,   0,   0,   0,   0,   1,   0,   0,   0,   0,   0,   0;
       0,   0,   0,   0,   0,   0,   1,   0,   0,   0,   0,   0;
       0,   0,   0,   0,   0,   0,   0,   1,   0,   0,   0,   0;
       0,   0,   0,   0,   0,   0,   0,   0,   1,   0,   0,   0;
       0,   0,   0,   0,   0,   0,   0,   0,   1,  -1,   1,   0;
       0,   0,   0,   0,   0,   0,   0,   0,   1,  -1,   0,   1;
       0,   0,   0,   0,   0,   0,   0,   0,   1,  -1,   0,   0]

private def T0_val : Matrix (Fin 12) (Fin 12) ℤ :=
  !![  0,   1,   0,  -1,   1,   0,   0,   0,   0,   0,   0,   0;
       0,   0,   1,  -1,   1,   0,   0,   0,   0,   0,   0,   0;
       1,   1,   0,  -1,   1,   0,   0,   0,   0,   0,   0,   0;
       0,   1,   1,  -1,   1,   0,   0,   0,   0,   0,   0,   0;
       0,   1,   1,  -1,   0,   1,   0,   0,   0,   0,   0,   0;
       0,   1,   1,  -1,   0,   0,   1,   0,   0,   0,   0,   0;
       0,   1,   1,  -1,   0,   0,   0,   1,   0,   0,   0,   0;
       0,   1,   1,  -1,   0,   0,   0,   0,   1,   0,   0,   0;
       0,   1,   1,  -1,   0,   0,   0,   0,   0,   1,   0,   0;
       0,   0,   0,   0,   0,   0,   0,   0,   0,   1,   0,   0;
       0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   1,   0;
       0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   1]

private def T1_val : Matrix (Fin 12) (Fin 12) ℤ :=
  !![  0,   1,   0,  -1,   1,   0,   0,   0,   0,   0,   0,   0;
       0,   0,   1,  -1,   1,   0,   0,   0,   0,   0,   0,   0;
       1,   1,   0,  -1,   1,   0,   0,   0,   0,   0,   0,   0;
       0,   1,   1,  -1,   1,   0,   0,   0,   0,   0,   0,   0;
       0,   1,   1,  -1,   0,   1,   0,   0,   0,   0,   0,   0;
       0,   1,   1,  -1,   0,   0,   1,   0,   0,   0,   0,   0;
       0,   1,   1,  -1,   0,   0,   0,   1,   0,   0,   0,   0;
       0,   1,   1,  -1,   0,   0,   0,   0,   1,   0,   0,   0;
       0,   1,   1,  -1,   0,   0,   0,   0,   1,  -1,   1,   0;
       0,   1,   1,  -1,   0,   0,   0,   0,   0,   0,   1,   0;
       0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   1,   0;
       0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   1]

private def T2_val : Matrix (Fin 12) (Fin 12) ℤ :=
  !![  0,   1,   0,  -1,   1,   0,   0,   0,   0,   0,   0,   0;
       0,   0,   1,  -1,   1,   0,   0,   0,   0,   0,   0,   0;
       1,   1,   0,  -1,   1,   0,   0,   0,   0,   0,   0,   0;
       0,   1,   1,  -1,   1,   0,   0,   0,   0,   0,   0,   0;
       0,   1,   1,  -1,   0,   1,   0,   0,   0,   0,   0,   0;
       0,   1,   1,  -1,   0,   0,   1,   0,   0,   0,   0,   0;
       0,   1,   1,  -1,   0,   0,   0,   1,   0,   0,   0,   0;
       0,   1,   1,  -1,   0,   0,   0,   0,   1,   0,   0,   0;
       0,   1,   1,  -1,   0,   0,   0,   0,   1,   0,  -1,   1;
       0,   1,   1,  -1,   0,   0,   0,   0,   0,   1,  -1,   1;
       0,   1,   1,  -1,   0,   0,   0,   0,   0,   0,   0,   1;
       0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   1]

private def T3_val : Matrix (Fin 12) (Fin 12) ℤ :=
  !![  0,   1,   0,  -1,   1,   0,   0,   0,   0,   0,   0,   0;
       0,   0,   1,  -1,   1,   0,   0,   0,   0,   0,   0,   0;
       1,   1,   0,  -1,   1,   0,   0,   0,   0,   0,   0,   0;
       0,   1,   1,  -1,   1,   0,   0,   0,   0,   0,   0,   0;
       0,   1,   1,  -1,   0,   1,   0,   0,   0,   0,   0,   0;
       0,   1,   1,  -1,   0,   0,   1,   0,   0,   0,   0,   0;
       0,   1,   1,  -1,   0,   0,   0,   1,   0,   0,   0,   0;
       0,   1,   1,  -1,   0,   0,   0,   0,   1,   0,   0,   0;
       0,   1,   1,  -1,   0,   0,   0,   0,   1,   0,   0,  -1;
       0,   1,   1,  -1,   0,   0,   0,   0,   0,   1,   0,  -1;
       0,   1,   1,  -1,   0,   0,   0,   0,   0,   0,   1,  -1;
       0,   1,   1,  -1,   0,   0,   0,   0,   0,   0,   0,   0]

private def A0_val : Matrix (Fin 12) (Fin 12) ℤ :=
  !![  0,   1,   0,  -1,   1,   0,   0,   0,   0,   0,   0,   0;
       0,   0,   1,  -1,   1,   0,   0,   0,   0,   0,   0,   0;
       1,   1,   0,  -1,   1,   0,   0,   0,   0,   0,   0,   0;
       0,   1,   1,  -1,   1,   0,   0,   0,   0,   0,   0,   0;
       0,   1,   1,  -1,   0,   1,   0,   0,   0,   0,   0,   0;
       0,   1,   1,  -1,   0,   0,   1,   0,   0,   0,   0,   0;
       0,   1,   1,  -1,   0,   0,   0,   1,   0,   0,   0,   0;
       0,   1,   1,  -1,   0,   0,   0,   0,   1,   0,   0,   0;
       0,   1,   1,  -1,   0,   0,   0,   0,   0,   1,   0,   0;
       0,   1,   1,  -1,   0,   0,   0,   0,   0,   0,   1,   0;
       0,   1,   1,  -1,   0,   0,   0,   0,   0,   0,   0,   1;
       0,   1,   1,  -1,   0,   0,   0,   0,   0,   0,   0,   0]

private def A1_val : Matrix (Fin 12) (Fin 12) ℤ :=
  !![  0,   1,   0,  -1,   1,   0,   0,   0,   0,   0,   0,   0;
       0,   0,   1,  -1,   1,   0,   0,   0,   0,   0,   0,   0;
       1,   1,   0,  -1,   1,   0,   0,   0,   0,   0,   0,   0;
       0,   1,   1,  -1,   1,   0,   0,   0,   0,   0,   0,   0;
       0,   1,   1,  -1,   0,   1,   0,   0,   0,   0,   0,   0;
       0,   1,   1,  -1,   0,   0,   1,   0,   0,   0,   0,   0;
       0,   1,   1,  -1,   0,   0,   0,   1,   0,   0,   0,   0;
       0,   1,   1,  -1,   0,   0,   0,   0,   1,   0,   0,   0;
       0,   1,   1,  -1,   0,   0,   0,   0,   1,  -1,   1,   0;
       0,   0,   0,   0,   0,   0,   0,   0,   1,  -1,   1,   0;
       0,   0,   0,   0,   0,   0,   0,   0,   1,  -1,   0,   1;
       0,   0,   0,   0,   0,   0,   0,   0,   1,  -1,   0,   0]

private def A2_val : Matrix (Fin 12) (Fin 12) ℤ :=
  !![  0,   1,   0,  -1,   1,   0,   0,   0,   0,   0,   0,   0;
       0,   0,   1,  -1,   1,   0,   0,   0,   0,   0,   0,   0;
       1,   1,   0,  -1,   1,   0,   0,   0,   0,   0,   0,   0;
       0,   1,   1,  -1,   1,   0,   0,   0,   0,   0,   0,   0;
       0,   1,   1,  -1,   0,   1,   0,   0,   0,   0,   0,   0;
       0,   1,   1,  -1,   0,   0,   1,   0,   0,   0,   0,   0;
       0,   1,   1,  -1,   0,   0,   0,   1,   0,   0,   0,   0;
       0,   1,   1,  -1,   0,   0,   0,   0,   1,   0,   0,   0;
       0,   1,   1,  -1,   0,   0,   0,   0,   1,   0,  -1,   1;
       0,   1,   1,  -1,   0,   0,   0,   0,   1,  -1,   0,   1;
       0,   0,   0,   0,   0,   0,   0,   0,   1,  -1,   0,   1;
       0,   0,   0,   0,   0,   0,   0,   0,   1,  -1,   0,   0]

private def A3_val : Matrix (Fin 12) (Fin 12) ℤ :=
  !![  0,   1,   0,  -1,   1,   0,   0,   0,   0,   0,   0,   0;
       0,   0,   1,  -1,   1,   0,   0,   0,   0,   0,   0,   0;
       1,   1,   0,  -1,   1,   0,   0,   0,   0,   0,   0,   0;
       0,   1,   1,  -1,   1,   0,   0,   0,   0,   0,   0,   0;
       0,   1,   1,  -1,   0,   1,   0,   0,   0,   0,   0,   0;
       0,   1,   1,  -1,   0,   0,   1,   0,   0,   0,   0,   0;
       0,   1,   1,  -1,   0,   0,   0,   1,   0,   0,   0,   0;
       0,   1,   1,  -1,   0,   0,   0,   0,   1,   0,   0,   0;
       0,   1,   1,  -1,   0,   0,   0,   0,   1,   0,   0,  -1;
       0,   1,   1,  -1,   0,   0,   0,   0,   1,  -1,   1,  -1;
       0,   1,   1,  -1,   0,   0,   0,   0,   1,  -1,   0,   0;
       0,   0,   0,   0,   0,   0,   0,   0,   1,  -1,   0,   0]

private def A01_val : Matrix (Fin 12) (Fin 12) ℤ :=
  !![  0,   0,   1,  -1,   0,   1,   0,   0,   0,   0,   0,   0;
       1,   1,   0,  -1,   0,   1,   0,   0,   0,   0,   0,   0;
       0,   1,   1,  -2,   1,   1,   0,   0,   0,   0,   0,   0;
       1,   1,   1,  -2,   1,   1,   0,   0,   0,   0,   0,   0;
       1,   1,   1,  -2,   1,   0,   1,   0,   0,   0,   0,   0;
       1,   1,   1,  -2,   1,   0,   0,   1,   0,   0,   0,   0;
       1,   1,   1,  -2,   1,   0,   0,   0,   1,   0,   0,   0;
       1,   1,   1,  -2,   1,   0,   0,   0,   1,  -1,   1,   0;
       1,   0,   0,  -1,   1,   0,   0,   0,   1,  -1,   1,   0;
       1,   0,   0,  -1,   1,   0,   0,   0,   1,  -1,   0,   1;
       1,   0,   0,  -1,   1,   0,   0,   0,   1,  -1,   0,   0;
       1,   0,   0,  -1,   1,   0,   0,   0,   0,   0,   0,   0]

private def A23_val : Matrix (Fin 12) (Fin 12) ℤ :=
  !![  0,   0,   1,  -1,   0,   1,   0,   0,   0,   0,   0,   0;
       1,   1,   0,  -1,   0,   1,   0,   0,   0,   0,   0,   0;
       0,   1,   1,  -2,   1,   1,   0,   0,   0,   0,   0,   0;
       1,   1,   1,  -2,   1,   1,   0,   0,   0,   0,   0,   0;
       1,   1,   1,  -2,   1,   0,   1,   0,   0,   0,   0,   0;
       1,   1,   1,  -2,   1,   0,   0,   1,   0,   0,   0,   0;
       1,   1,   1,  -2,   1,   0,   0,   0,   1,   0,   0,   0;
       1,   1,   1,  -2,   1,   0,   0,   0,   1,   0,   0,  -1;
       1,   0,   0,  -1,   1,   0,   0,   0,   1,   0,   0,  -1;
       1,   0,   0,  -1,   1,   0,   0,   0,   1,   0,  -1,   0;
       0,   0,   0,   0,   0,   0,   0,   0,   1,   0,  -1,   0;
       0,   0,   0,   0,   0,   0,   0,   0,   0,   1,  -1,   0]

private def A1234_val : Matrix (Fin 12) (Fin 12) ℤ :=
  !![  0,   1,   1,  -2,   1,   0,   0,   1,   0,   0,   0,   0;
       1,   1,   1,  -2,   0,   1,   0,   1,   0,   0,   0,   0;
       1,   2,   1,  -3,   1,   0,   1,   1,   0,   0,   0,   0;
       1,   2,   2,  -4,   1,   1,   1,   1,   0,   0,   0,   0;
       1,   2,   2,  -4,   1,   1,   1,   0,   1,   0,   0,   0;
       1,   2,   2,  -4,   1,   1,   1,   0,   1,   0,   0,  -1;
       1,   1,   1,  -3,   1,   1,   1,   0,   1,   0,   0,  -1;
       0,   1,   1,  -2,   0,   1,   1,   0,   1,   0,   0,  -1;
       0,   0,   1,  -1,   0,   0,   1,   0,   1,   0,   0,  -1;
       0,   0,   1,  -1,   0,   0,   1,   0,   0,   1,   0,  -1;
       0,   0,   1,  -1,   0,   0,   1,   0,   0,   0,   1,  -1;
       0,   0,   1,  -1,   0,   0,   1,   0,   0,   0,   0,   0]

private lemma c8_12_eq : c8_12 = c8_val := by decide +kernel
private lemma K12_eq : K12 = K12_val := by decide +kernel
private lemma T0_eq : T12 0 = T0_val := by dsimp [T12]; rw [c8_12_eq]; decide +kernel
private lemma T1_eq : T12 1 = T1_val := by dsimp [T12]; rw [c8_12_eq]; decide +kernel
private lemma T2_eq : T12 2 = T2_val := by dsimp [T12]; rw [c8_12_eq]; decide +kernel
private lemma T3_eq : T12 3 = T3_val := by dsimp [T12]; rw [c8_12_eq]; decide +kernel
private lemma A0_eq : A12 0 = A0_val := by dsimp [A12]; rw [K12_eq, T0_eq]; decide +kernel
private lemma A1_eq : A12 1 = A1_val := by dsimp [A12]; rw [K12_eq, T1_eq]; decide +kernel
private lemma A2_eq : A12 2 = A2_val := by dsimp [A12]; rw [K12_eq, T2_eq]; decide +kernel
private lemma A3_eq : A12 3 = A3_val := by dsimp [A12]; rw [K12_eq, T3_eq]; decide +kernel
private lemma A01_eq : A0_val * A1_val = A01_val := by decide +kernel
private lemma A23_eq : A2_val * A3_val = A23_val := by decide +kernel
private lemma A1234_eq : A1234 = A1234_val := by
  dsimp [A1234]
  rw [A0_eq, A1_eq, A2_eq, A3_eq, A01_eq, Matrix.mul_assoc A01_val, A23_eq]
  decide +kernel

private lemma A1234_conj_Z : A1234 * Bpar = Bpar * Dpar := by
  rw [A1234_eq]
  decide +kernel

private def D6Z : Matrix (Fin 6) (Fin 6) ℤ :=
  !![1, 1, 0, 0, 0, 0;
     0, 1, 1, 0, 0, 0;
     0, 0, 1, 0, 0, 0;
     0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 1]

private def D2Z : Matrix (Fin 2) (Fin 2) ℤ :=
  !![0, -1; 1, -1]

private def D4Z : Matrix (Fin 4) (Fin 4) ℤ :=
  !![0, 0, 0, -1;
     1, 0, 0, -1;
     0, 1, 0, -1;
     0, 0, 1, -1]

private lemma D6Z_charpoly : D6Z.charpoly = (X - 1) ^ 6 := by
  have htri : D6Z.IsUpperTriangular := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [D6Z]
  rw [Matrix.charpoly_of_isUpperTriangular D6Z htri]
  have hdiag : ∀ i : Fin 6, D6Z i i = 1 := by
    intro i; fin_cases i <;> decide
  simp [hdiag, pow_succ]

private lemma D2Z_charpoly : D2Z.charpoly = X ^ 2 + X + 1 := by
  rw [Matrix.charpoly_fin_two]
  have htr : D2Z.trace = -1 := by
    simp [Matrix.trace, Fin.sum_univ_two, D2Z]
  have hdt : D2Z.det = 1 := by
    rw [Matrix.det_fin_two]
    simp [D2Z]
  rw [htr, hdt]
  simp

private lemma det_fin_four {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) :
    M.det =
      M 0 0 * (M.submatrix Fin.succ (0 : Fin 4).succAbove).det -
      M 0 1 * (M.submatrix Fin.succ (1 : Fin 4).succAbove).det +
      M 0 2 * (M.submatrix Fin.succ (2 : Fin 4).succAbove).det -
      M 0 3 * (M.submatrix Fin.succ (3 : Fin 4).succAbove).det := by
  rw [Matrix.det_succ_row_zero M, Fin.sum_univ_four]
  simp
  ring

private lemma D4Z_charpoly : D4Z.charpoly = X ^ 4 + X ^ 3 + X ^ 2 + X + 1 := by
  rw [Matrix.charpoly, det_fin_four]
  have h00 : (charmatrix D4Z) 0 0 = X := by simp [charmatrix, D4Z]
  have h01 : (charmatrix D4Z) 0 1 = 0 := by simp [charmatrix, D4Z]
  have h02 : (charmatrix D4Z) 0 2 = 0 := by simp [charmatrix, D4Z]
  have h03 : (charmatrix D4Z) 0 3 = 1 := by simp [charmatrix, D4Z]
  have hm0 : (charmatrix D4Z).submatrix Fin.succ (0 : Fin 4).succAbove =
      !![X, 0, 1; -1, X, 1; 0, -1, X + 1] := by
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [charmatrix, D4Z, Fin.succAbove]
  have hm3 : (charmatrix D4Z).submatrix Fin.succ (3 : Fin 4).succAbove =
      !![-1, X, 0; 0, -1, X; 0, 0, -1] := by
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [charmatrix, D4Z, Fin.succAbove]
  rw [h00, h01, h02, h03, hm0, hm3]
  simp [Matrix.det_fin_three]
  ring

private lemma charpoly_eq_of_conj_Z {n : ℕ} (A B B_adj D : Matrix (Fin n) (Fin n) ℤ)
    (c : ℤ) (hc : c ≠ 0) (hinv : B * B_adj = c • (1 : Matrix (Fin n) (Fin n) ℤ))
    (hconj : A * B = B * D) :
    A.charpoly = D.charpoly := by
  have hBdet : B.det ≠ 0 := by
    intro hd
    have h1 : (B * B_adj).det = 0 := by rw [Matrix.det_mul, hd, zero_mul]
    have h2 : (B * B_adj).det = c ^ n := by
      rw [hinv, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
    exact pow_ne_zero n hc (h2.symm.trans h1)
  have hscalar : Matrix.scalar (Fin n) (X : Polynomial ℤ) * B.map Polynomial.C =
      B.map Polynomial.C * Matrix.scalar (Fin n) (X : Polynomial ℤ) := by
    ext i j
    simp [Matrix.mul_apply, Matrix.scalar_apply, Matrix.diagonal_apply, mul_comm]
  have hmap_mul : ∀ M N : Matrix (Fin n) (Fin n) ℤ,
      (M * N).map Polynomial.C = M.map Polynomial.C * N.map Polynomial.C := by
    intro M N; ext i j; simp [Matrix.mul_apply]
  have hcm : Matrix.charmatrix A * B.map Polynomial.C =
      B.map Polynomial.C * Matrix.charmatrix D := by
    change (Matrix.scalar (Fin n) (X : Polynomial ℤ) - A.map Polynomial.C) * B.map Polynomial.C =
      B.map Polynomial.C * (Matrix.scalar (Fin n) (X : Polynomial ℤ) - D.map Polynomial.C)
    rw [Matrix.sub_mul, Matrix.mul_sub, hscalar, ← hmap_mul, hconj, hmap_mul]
  have hdet := congrArg Matrix.det hcm
  have hBd : (B.map Polynomial.C).det = Polynomial.C B.det := by
    simpa [RingHom.mapMatrix_apply] using (RingHom.map_det Polynomial.C B).symm
  rw [Matrix.det_mul, Matrix.det_mul, hBd] at hdet
  change A.charpoly * Polynomial.C B.det = Polynomial.C B.det * D.charpoly at hdet
  rw [mul_comm (Polynomial.C B.det) D.charpoly] at hdet
  exact mul_right_cancel₀ (Polynomial.C_ne_zero.mpr hBdet) hdet

-- Simpler: skip double reindex by using `Equiv.Perm` / `Matrix.charpoly_reindex` directly via one Equiv `Fin 6 ⊕ (Fin 2 ⊕ Fin 4) ≃ Fin 12`!
private def e12 : Fin 6 ⊕ (Fin 2 ⊕ Fin 4) ≃ Fin 12 where
  toFun
    | .inl i => ⟨i.1, by omega⟩
    | .inr (.inl j) => ⟨6 + j.1, by omega⟩
    | .inr (.inr k) => ⟨8 + k.1, by omega⟩
  invFun i :=
    if h1 : i.1 < 6 then .inl ⟨i.1, h1⟩
    else if h2 : i.1 < 8 then .inr (.inl ⟨i.1 - 6, by omega⟩)
    else .inr (.inr ⟨i.1 - 8, by omega⟩)
  left_inv x := by
    rcases x with i | (j | k)
    · simp [i.isLt]
    · have : ¬(6 + j.1 < 6) := by omega
      have : 6 + j.1 < 8 := by omega
      simp_all
    · have : ¬(8 + k.1 < 6) := by omega
      have : ¬(8 + k.1 < 8) := by omega
      simp_all
  right_inv i := by
    by_cases h1 : i.1 < 6
    · simp [h1]
    · by_cases h2 : i.1 < 8
      · simp [h1, h2]; exact Fin.ext (by dsimp; omega)
      · simp [h1, h2]; exact Fin.ext (by dsimp; omega)

private lemma Dpar_reidx_Z :
    Dpar.reindex e12.symm e12.symm = Matrix.fromBlocks D6Z 0 0 (Matrix.fromBlocks D2Z 0 0 D4Z) := by
  decide +kernel

theorem A1234_charpoly :
    A1234.charpoly = (X - 1) ^ 6 * (X ^ 2 + X + 1) * (X ^ 4 + X ^ 3 + X ^ 2 + X + 1) := by
  rw [charpoly_eq_of_conj_Z A1234 Bpar BparAdj Dpar (-108000) (by norm_num) Bpar_inv_Z A1234_conj_Z]
  rw [← Matrix.charpoly_reindex e12.symm Dpar, Dpar_reidx_Z,
    Matrix.charpoly_fromBlocks_zero₂₁, Matrix.charpoly_fromBlocks_zero₂₁,
    D6Z_charpoly, D2Z_charpoly, D4Z_charpoly]
  ring

end Physics.World.StretchIsNull

#print axioms Physics.World.StretchIsNull.C10_isometry
#print axioms Physics.World.StretchIsNull.C11_isometry
#print axioms Physics.World.StretchIsNull.C12_isometry
#print axioms Physics.World.StretchIsNull.C13_isometry
#print axioms Physics.World.StretchIsNull.isometry_eigenvector_null
#print axioms Physics.World.StretchIsNull.split_null_opposite_norms
#print axioms Physics.World.StretchIsNull.link_part_geometric_10
#print axioms Physics.World.StretchIsNull.link_part_geometric_11
#print axioms Physics.World.StretchIsNull.link_part_geometric_12
#print axioms Physics.World.StretchIsNull.link_part_geometric_13
#print axioms Physics.World.StretchIsNull.A1234_charpoly
