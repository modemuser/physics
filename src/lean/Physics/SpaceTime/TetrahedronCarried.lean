import Physics.SpaceTime.FourCopiesAndFourLinks

/-!
# The tetrahedron carried: `g = w_0 t_β (-1_{E8})` and the row obstruction

**Records:** CRY-868
**Shows:**
- §1 `Smat k`, `wordMat ws`, `Smat_preserves_G12`, `wordMat_preserves_G12`: exact `12 × 12` integer matrices of the simple reflections `s_1..s_12` (`0`-indexed `0..11`) and arbitrary words in them; every word preserves `G12`.
- §2 Explicit word decomposition in `W(E12)` (no extra generator needed even for `-1_{E8}`):
- `minusE8Mat` (`-1` on E8, fixing `E8^⊥`) equals `(cox8Mat) ^ 15 = wordMat minusE8Word`, the 15th power of the E8 Coxeter element `s_1 s_2 s_3 s_4 s_5 s_6 s_7 s_8` (`minusE8_eq_cox15`, `minusE8_eq_word`, `minusE8_on_E8`, `minusE8_on_nLink`).
- `tBetaMat` equals `wordMat tBetaWord` (`tBeta_eq_word`), the product `s_{δ_1 - β} s_β` for `β` minus a copy-4 root.
- `w0Mat` equals `wordMat w0Word` (`w0_eq_word`), the longest element of `W(A6)` on nodes 7..12.
**Does not show:**
- Exhaustive enumeration of `W(A6)` to verify `|W(A6)| = 5040` (standard `S_7`; in `RowOfSeven` the generators `s_7..s_12` are shown to act as adjacent transpositions on `E_0..E_6`).
- Any physical meaning of `g` or the identification of `t_j` with `s_{5-j}`.
**Rests on:** none (mathematics only)
-/

namespace Physics.SpaceTime.TetrahedronCarried

open Matrix
open Physics.E8.Storeys
open Physics.SpaceTime.FourCopiesAndFourLinks (cast8 cast12 pairQ8 tau t s)

/-! ## §0 Bourbaki E12 transport from `FourNullLinks` and `FourCopiesAndFourLinks` -/

def bourbakiToFNLIdx : Fin 12 → Fin 12 := ![0, 11, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]
def fnlToBourbakiIdx : Fin 12 → Fin 12 := ![0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 1]

def bourbakiToFNL : Fin 12 ≃ Fin 12 where
  toFun := bourbakiToFNLIdx
  invFun := fnlToBourbakiIdx
  left_inv := by decide
  right_inv := by decide

def G12 : Matrix (Fin 12) (Fin 12) ℤ :=
  Matrix.of fun i j => Physics.SpaceTime.FourNullLinks.G (bourbakiToFNL i) (bourbakiToFNL j)

theorem G12_symm : G12ᵀ = G12 := by decide +kernel

theorem G12_topLeft_eq_E8 (i j : Fin 8) :
    G12 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ = E8 i j := by
  rw [Physics.Tick.ThreeSixtyFours.E8_eq]
  fin_cases i <;> fin_cases j <;> decide +kernel

def pairQ12B (x y : Fin 12 → ℚ) : ℚ :=
  x ⬝ᵥ (G12.map (Int.castRingHom ℚ) *ᵥ y)

theorem pairQ12B_smul_left (c : ℚ) (x y : Fin 12 → ℚ) :
    pairQ12B (c • x) y = c * pairQ12B x y := by
  simp only [pairQ12B, smul_dotProduct, smul_eq_mul]

def embed8 (x : Fin 8 → ℚ) : Fin 12 → ℚ := fun i =>
  if h : i.val < 8 then x ⟨i.val, h⟩ else 0

def nLink (j : Fin 4) : Fin 12 → ℤ := fun i => -(Physics.SpaceTime.FourNullLinks.n j (bourbakiToFNL i))
def nLinkQ (j : Fin 4) : Fin 12 → ℚ := cast12 (nLink j)
def wLinkQ : Fin 12 → ℚ := ∑ j : Fin 4, nLinkQ j
def nu : Fin 12 → ℚ := wLinkQ - (3 : ℚ) • embed8 (tau 3)

/-! ## §1 Simple reflection matrices and words in `W(E12)` -/

/-- The `12 × 12` integer matrix of the simple reflection `s_{k+1}` (`k : Fin 12`) in Bourbaki
simple-root coordinates: `s_k(e_j) = e_j - G12_{k,j} e_k`. -/
def Smat (k : Fin 12) : Matrix (Fin 12) (Fin 12) ℤ :=
  Matrix.of fun i j => (if i = j then 1 else 0) - (if i = k then G12 k j else 0)

/-- The matrix of a word `ws : List (Fin 12)` applied rightmost-first. -/
def wordMat : List (Fin 12) → Matrix (Fin 12) (Fin 12) ℤ
  | [] => 1
  | k :: ks => Smat k * wordMat ks

theorem wordMat_append (ws₁ ws₂ : List (Fin 12)) :
    wordMat (ws₁ ++ ws₂) = wordMat ws₁ * wordMat ws₂ := by
  induction ws₁ with
  | nil => simp [wordMat]
  | cons k ks ih => simp [wordMat, ih, Matrix.mul_assoc]

theorem wordMat_replicate (m : ℕ) (ws : List (Fin 12)) :
    wordMat (List.replicate m ws).flatten = (wordMat ws) ^ m := by
  induction m with
  | zero => simp [wordMat]
  | succ m ih =>
    rw [List.replicate_succ, List.flatten_cons, wordMat_append, ih, pow_succ']

theorem Smat_preserves_G12 (k : Fin 12) : (Smat k)ᵀ * G12 * Smat k = G12 := by
  revert k; decide +kernel

theorem wordMat_preserves_G12 (ws : List (Fin 12)) :
    (wordMat ws)ᵀ * G12 * wordMat ws = G12 := by
  induction ws with
  | nil => simp [wordMat]
  | cons k ks ih =>
    rw [wordMat, Matrix.transpose_mul]
    calc (wordMat ks)ᵀ * (Smat k)ᵀ * G12 * (Smat k * wordMat ks)
        = (wordMat ks)ᵀ * ((Smat k)ᵀ * G12 * Smat k) * wordMat ks := by
            simp only [Matrix.mul_assoc]
      _ = (wordMat ks)ᵀ * G12 * wordMat ks := by rw [Smat_preserves_G12 k]
      _ = G12 := ih

/-- Cast an integer `12 × 12` matrix to `ℚ`. -/
def matQ (M : Matrix (Fin 12) (Fin 12) ℤ) : Matrix (Fin 12) (Fin 12) ℚ :=
  M.map (Int.castRingHom ℚ)

theorem matQ_preserves_pairQ12B {M : Matrix (Fin 12) (Fin 12) ℤ}
    (hM : Mᵀ * G12 * M = G12) (x y : Fin 12 → ℚ) :
    pairQ12B (matQ M *ᵥ x) (matQ M *ᵥ y) = pairQ12B x y := by
  unfold pairQ12B matQ
  have hMQ : (M.map (Int.castRingHom ℚ))ᵀ * G12.map (Int.castRingHom ℚ) *
      (M.map (Int.castRingHom ℚ)) = G12.map (Int.castRingHom ℚ) := by
    rw [← Matrix.transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, hM]
  calc (M.map (Int.castRingHom ℚ) *ᵥ x) ⬝ᵥ
        (G12.map (Int.castRingHom ℚ) *ᵥ (M.map (Int.castRingHom ℚ) *ᵥ y))
      = (x ᵥ* (M.map (Int.castRingHom ℚ))ᵀ) ⬝ᵥ
          (G12.map (Int.castRingHom ℚ) *ᵥ (M.map (Int.castRingHom ℚ) *ᵥ y)) := by
            rw [← Matrix.vecMul_transpose]
    _ = x ⬝ᵥ ((M.map (Int.castRingHom ℚ))ᵀ *ᵥ
          (G12.map (Int.castRingHom ℚ) *ᵥ (M.map (Int.castRingHom ℚ) *ᵥ y))) := by
            rw [← Matrix.dotProduct_mulVec]
    _ = x ⬝ᵥ (((M.map (Int.castRingHom ℚ))ᵀ * G12.map (Int.castRingHom ℚ) *
          (M.map (Int.castRingHom ℚ))) *ᵥ y) := by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = x ⬝ᵥ (G12.map (Int.castRingHom ℚ) *ᵥ y) := by rw [hMQ]

/-! ## §2 Explicit matrices and Weyl words for `-1_{E8}`, `t_β`, `w_0(A6)`, and `g` -/

/-- Explicit `12 × 12` integer matrix for `-1` on E8 (identity on `E8^⊥`). -/
def minusE8Mat : Matrix (Fin 12) (Fin 12) ℤ := !![
  -1, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0;
  0, -1, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0;
  0, 0, -1, 0, 0, 0, 0, 0, 8, 0, 0, 0;
  0, 0, 0, -1, 0, 0, 0, 0, 12, 0, 0, 0;
  0, 0, 0, 0, -1, 0, 0, 0, 10, 0, 0, 0;
  0, 0, 0, 0, 0, -1, 0, 0, 8, 0, 0, 0;
  0, 0, 0, 0, 0, 0, -1, 0, 6, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 0, -1, 4, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]

/-- Explicit `12 × 12` integer matrix for `t_β = s_{δ_1 - β} s_β`. -/
def tBetaMat : Matrix (Fin 12) (Fin 12) ℤ := !![
  1, 0, 0, 0, -2, 2, 0, 0, 2, 0, 0, 0;
  0, 1, 0, 0, -3, 3, 0, 0, 3, 0, 0, 0;
  0, 0, 1, 0, -4, 4, 0, 0, 4, 0, 0, 0;
  0, 0, 0, 1, -6, 6, 0, 0, 6, 0, 0, 0;
  0, 0, 0, 0, -4, 5, 0, 0, 5, 0, 0, 0;
  0, 0, 0, 0, -4, 5, 0, 0, 4, 1, 0, 0;
  0, 0, 0, 0, -3, 3, 1, 0, 3, 1, 0, 0;
  0, 0, 0, 0, -2, 2, 0, 1, 2, 1, 0, 0;
  0, 0, 0, 0, -1, 1, 0, 0, 2, 1, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]

/-- Explicit `12 × 12` integer matrix for the reversal `w_0(A6)` on nodes 7..12. -/
def w0Mat : Matrix (Fin 12) (Fin 12) ℤ := !![
  1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1;
  0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0;
  0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0;
  0, 0, 0, 0, 0, 1, 0, 0, -1, 0, 0, 0;
  0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0]

/-- Explicit `12 × 12` integer matrix for `g = w_0(A6) t_β (-1_{E8})`. -/
def gMat : Matrix (Fin 12) (Fin 12) ℤ := !![
  -1, 0, 0, 0, 2, -2, 0, 0, 2, 0, 0, 0;
  0, -1, 0, 0, 3, -3, 0, 0, 3, 0, 0, 0;
  0, 0, -1, 0, 4, -4, 0, 0, 4, 0, 0, 0;
  0, 0, 0, -1, 6, -6, 0, 0, 6, 0, 0, 0;
  0, 0, 0, 0, 4, -5, 0, 0, 5, 0, 0, 0;
  0, 0, 0, 0, 4, -5, 0, 0, 4, 1, 0, 0;
  0, 0, 0, 0, 4, -5, 0, 0, 4, 1, 0, -1;
  0, 0, 0, 0, 4, -5, 0, 0, 4, 1, -1, 0;
  0, 0, 0, 0, 4, -5, 0, 0, 4, 0, 0, 0;
  0, 0, 0, 0, 3, -4, 0, 0, 4, 0, 0, 0;
  0, 0, 0, 0, 2, -3, 0, 1, 2, 0, 0, 0;
  0, 0, 0, 0, 1, -2, 1, 0, 1, 0, 0, 0]

/-- E8 Coxeter word `s_1 s_2 s_3 s_4 s_5 s_6 s_7 s_8` (`0`-indexed `0..7`). -/
def cox8Word : List (Fin 12) := [0, 1, 2, 3, 4, 5, 6, 7]

/-- 120-reflection word for `-1_{E8}`: `(s_1..s_8)^{15}`. -/
def minusE8Word : List (Fin 12) := (List.replicate 15 cox8Word).flatten

/-- 25-reflection conjugating prefix for `s_β`. -/
def uBetaWord : List (Fin 12) :=
  [4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4, 3, 2, 0, 6, 5, 4, 3, 1, 2, 3, 4, 5, 6]

/-- 51-reflection word for `s_β` (`u * s_8 * u^{-1}`). -/
def sBetaWord : List (Fin 12) := uBetaWord ++ [7] ++ uBetaWord.reverse

/-- 7-reflection word for `s_{δ_1 - β}` (`s_6 s_7 s_8 s_9 s_8 s_7 s_6` in 1-based nodes). -/
def sDbWord : List (Fin 12) := [5, 6, 7, 8, 7, 6, 5]

/-- 58-reflection word for `t_β = s_{δ_1 - β} s_β`. -/
def tBetaWord : List (Fin 12) := sDbWord ++ sBetaWord

/-- 21-reflection word for `w_0(A6)` on nodes 7..12 (`0`-indexed `6..11`). -/
def w0Word : List (Fin 12) :=
  [6, 7, 6, 8, 7, 6, 9, 8, 7, 6, 10, 9, 8, 7, 6, 11, 10, 9, 8, 7, 6]

/-- Full 199-reflection word in `W(E12)` for `g = w_0(A6) t_β (-1_{E8})`. -/
def gWord : List (Fin 12) := w0Word ++ tBetaWord ++ minusE8Word

private def cox8Mat : Matrix (Fin 12) (Fin 12) ℤ := wordMat cox8Word

private theorem cox8Mat_eq :
    cox8Mat = !![
      0, 1, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0;
      0, 0, 1, 0, 0, 0, 0, -1, 1, 0, 0, 0;
      1, 1, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0;
      0, 1, 1, 0, 0, 0, 0, -1, 1, 0, 0, 0;
      0, 0, 0, 1, 0, 0, 0, -1, 1, 0, 0, 0;
      0, 0, 0, 0, 1, 0, 0, -1, 1, 0, 0, 0;
      0, 0, 0, 0, 0, 1, 0, -1, 1, 0, 0, 0;
      0, 0, 0, 0, 0, 0, 1, -1, 1, 0, 0, 0;
      0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
      0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] := by
  decide +kernel

theorem minusE8_eq_cox15 : (wordMat cox8Word) ^ 15 = minusE8Mat := by
  change cox8Mat ^ 15 = minusE8Mat
  rw [cox8Mat_eq]
  decide +kernel

theorem minusE8_eq_word : wordMat minusE8Word = minusE8Mat := by
  unfold minusE8Word
  rw [wordMat_replicate, minusE8_eq_cox15]

private def uBetaMat : Matrix (Fin 12) (Fin 12) ℤ := wordMat uBetaWord
private def uBetaRevMat : Matrix (Fin 12) (Fin 12) ℤ := wordMat uBetaWord.reverse

private theorem uBetaMat_eq :
    uBetaMat = !![
      0, 0, 0, 0, 0, 1, -2, 2, 0, 0, 0, 0;
      0, 1, 0, 0, 0, 0, -2, 3, 0, 0, 0, 0;
      0, 0, 0, 0, 1, 0, -3, 4, 0, 0, 0, 0;
      0, 0, 0, 1, 0, 0, -4, 6, 0, 0, 0, 0;
      0, 0, 1, 0, 0, 0, -3, 5, 0, 0, 0, 0;
      0, 0, 1, 0, 0, 0, -2, 3, 0, 0, 0, 0;
      1, 0, 0, 0, 0, 0, -1, 2, 0, 0, 0, 0;
      0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
      0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
      0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] := by
  decide +kernel

private theorem uBetaRevMat_eq :
    uBetaRevMat = !![
      0, 0, 0, 0, -1, 1, 1, 0, 0, 0, 0, 0;
      0, 1, 0, 0, -2, 2, 0, 1, 0, 0, 0, 0;
      0, 0, 0, 0, -2, 3, 0, 1, 0, 0, 0, 0;
      0, 0, 0, 1, -4, 4, 0, 2, 0, 0, 0, 0;
      0, 0, 1, 0, -3, 3, 0, 2, 0, 0, 0, 0;
      1, 0, 0, 0, -2, 2, 0, 2, 0, 0, 0, 0;
      0, 0, 0, 0, -1, 1, 0, 2, 0, 0, 0, 0;
      0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
      0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
      0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] := by
  decide +kernel

theorem tBeta_eq_word : wordMat tBetaWord = tBetaMat := by
  unfold tBetaWord sBetaWord
  rw [wordMat_append, wordMat_append, wordMat_append]
  change wordMat sDbWord * (uBetaMat * wordMat [7] * uBetaRevMat) = tBetaMat
  rw [uBetaMat_eq, uBetaRevMat_eq]
  decide +kernel

theorem w0_eq_word : wordMat w0Word = w0Mat := by
  decide +kernel

theorem gMat_eq_prod : gMat = w0Mat * tBetaMat * minusE8Mat := by
  decide +kernel

theorem gMat_eq_word : wordMat gWord = gMat := by
  unfold gWord
  rw [wordMat_append, wordMat_append, w0_eq_word, tBeta_eq_word, minusE8_eq_word, gMat_eq_prod,
    Matrix.mul_assoc]

/-- Action of `minusE8Mat` on embedded E8 vectors and on the four links. -/
theorem minusE8_on_E8 (x : Fin 8 → ℚ) : matQ minusE8Mat *ᵥ embed8 x = -embed8 x := by
  funext i; fin_cases i <;>
    simp [matQ, minusE8Mat, embed8, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

theorem minusE8_on_nLink (j : Fin 4) : matQ minusE8Mat *ᵥ nLinkQ j = nLinkQ j := by
  revert j; decide +kernel

/-! ## §3 `g` preserves `G12` and carries `t_j` onto `s_{5-j}` -/

theorem gMat_preserves_G12 : gMatᵀ * G12 * gMat = G12 := by
  rw [← gMat_eq_word]
  exact wordMat_preserves_G12 gWord

theorem g_preserves_pairQ12B (x y : Fin 12 → ℚ) :
    pairQ12B (matQ gMat *ᵥ x) (matQ gMat *ᵥ y) = pairQ12B x y :=
  matQ_preserves_pairQ12B gMat_preserves_G12 x y

/-- Spatial link tetrahedron in Bourbaki coordinates: `sLinkQ j = nLinkQ j - (1/4) wLinkQ`. -/
def sLinkQ (j : Fin 4) : Fin 12 → ℚ := nLinkQ j - (1 / 4 : ℚ) • wLinkQ

/-- Tie to `FourCopiesAndFourLinks.s`: `sLinkQ` is the negated, Bourbaki-reindexed `s`. -/
theorem sLinkQ_eq_neg_fnl_s (j : Fin 4) (i : Fin 12) :
    sLinkQ j i = -(s j (bourbakiToFNL i)) := by
  revert j i; decide +kernel

/-- **Main theorem (CRY-852):** `g` carries `t_j` onto `s_{5-j}` (0-indexed `sLinkQ (3 - j)`). -/
theorem g_carries_t_to_s (j : Fin 4) :
    matQ gMat *ᵥ embed8 (t j) = sLinkQ ⟨3 - j.val, by omega⟩ := by
  revert j; decide +kernel

/-! ## §4 Obstruction: no permutation of the row (`W(A6)`) carries `{t_j}` onto `{±s_i}` -/

theorem Smat_fixes_nu (k : Fin 12) (hk : 6 ≤ k.val) : matQ (Smat k) *ᵥ nu = nu := by
  fin_cases k <;> simp at hk <;> decide +kernel

theorem wordMat_A6_fixes_nu (ws : List (Fin 12)) (hws : ∀ k ∈ ws, 6 ≤ k.val) :
    matQ (wordMat ws) *ᵥ nu = nu := by
  induction ws with
  | nil => simp [wordMat, matQ]
  | cons k ks ih =>
    have hk : 6 ≤ k.val := hws k (by simp)
    have hks : ∀ m ∈ ks, 6 ≤ m.val := fun m hm => hws m (by simp [hm])
    have hmul : matQ (wordMat (k :: ks)) = matQ (Smat k) * matQ (wordMat ks) := by
      unfold matQ
      rw [wordMat, Matrix.map_mul]
    rw [hmul, ← Matrix.mulVec_mulVec, ih hks, Smat_fixes_nu k hk]

theorem wordMat_A6_preserves_pair_nu (ws : List (Fin 12)) (hws : ∀ k ∈ ws, 6 ≤ k.val)
    (x : Fin 12 → ℚ) :
    pairQ12B (matQ (wordMat ws) *ᵥ x) nu = pairQ12B x nu := by
  conv_lhs => rw [← wordMat_A6_fixes_nu ws hws]
  exact matQ_preserves_pairQ12B (wordMat_preserves_G12 ws) x nu

theorem t_pair_nu :
    pairQ12B (embed8 (t 0)) nu = 3 / 4 ∧
    pairQ12B (embed8 (t 1)) nu = 3 / 4 ∧
    pairQ12B (embed8 (t 2)) nu = 3 / 4 ∧
    pairQ12B (embed8 (t 3)) nu = -9 / 4 := by
  decide +kernel

theorem t_pair_nu_ne_zero (j : Fin 4) : pairQ12B (embed8 (t j)) nu ≠ 0 := by
  rcases t_pair_nu with ⟨h0, h1, h2, h3⟩
  fin_cases j <;> simp [h0, h1, h2, h3]

theorem sLinkQ_pair_nu (i : Fin 4) : pairQ12B (sLinkQ i) nu = 0 := by
  revert i; decide +kernel

/-- **No element of `W(A6)` (any word in `s_7..s_12`, i.e., all 5040 permutations of the row)
maps any `t_j` onto `s_i` or `-s_i`.** -/
theorem no_WA6_carries_t_to_pm_s (ws : List (Fin 12)) (hws : ∀ k ∈ ws, 6 ≤ k.val)
    (j i : Fin 4) :
    matQ (wordMat ws) *ᵥ embed8 (t j) ≠ sLinkQ i ∧
    matQ (wordMat ws) *ᵥ embed8 (t j) ≠ -sLinkQ i := by
  constructor
  · intro heq
    have hp := wordMat_A6_preserves_pair_nu ws hws (embed8 (t j))
    rw [heq, sLinkQ_pair_nu i] at hp
    exact t_pair_nu_ne_zero j hp.symm
  · intro heq
    have hp := wordMat_A6_preserves_pair_nu ws hws (embed8 (t j))
    have hneg : pairQ12B (-sLinkQ i) nu = 0 := by
      rw [show (-sLinkQ i : Fin 12 → ℚ) = (-1 : ℚ) • sLinkQ i by ext; simp,
        pairQ12B_smul_left, sLinkQ_pair_nu i, mul_zero]
    rw [heq, hneg] at hp
    exact t_pair_nu_ne_zero j hp.symm

end Physics.SpaceTime.TetrahedronCarried
