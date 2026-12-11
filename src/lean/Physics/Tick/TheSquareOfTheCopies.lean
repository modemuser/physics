import Mathlib
import Physics.Particles.FourSeats
import Physics.Stack.TheLatchTurnsInFour

/-!
# The Square of the Copies (`TheSquareOfTheCopies`)

**Records:** CRY-1521
**Shows:**
- §1 Bridges to `FourSeats`: `pairD_eq_pair`, `theta_eq_FourSeats`, `n7_eq_node6`, `n8_eq_node7`, `sThetaMat_mulVec_eq_mir`, `C4_mulVec_eq_mir`.
- §2 Core matrix properties: `C4_pow_4`, `C4_sq_ne_one`, `C4_preserves_E8`, `C4_pair`, `C4_not_commute_W`.
- §3 Spectrum and eigenspaces: `C4_fixes_nodes_0_to_4`, `C4_eigenbasis_relations`, `C4_charpoly_Q`, `C4_charpoly_Z`.
- §4 Root action and orbits on `rl`: `C4_fixes_40_roots`, `C4_orbits_split`, `C4_sq_eq_commuting_refls`.
- §5 Fixed-vector frame and circulant Gram: `c4 Fixed Vecs norm`, `c4FixedVecs_gram`, `c4Gram_det`, `c4_distinct_frames`.
**Does not show:**
- Bourbaki E8 and nodes `7, 8` (`node 6, node 7`), highest root `theta`, outward tick `W`, and `dayVec = -TickIsThreeClocks.b`.
- The other `255` reflection orders (handled in `S6` and `P2`).
- Identification of the `128` ladder roots without particle labels (handled in `S2`).
**Rests on:** none (mathematics only)
-/

namespace Physics.Tick.TheSquareOfTheCopies

open Matrix Physics.E8.Storeys Polynomial
open Physics.E8.Roof (pair node)
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Tick.ThreeSixtyFours (V pairD)
open Physics.Stack.LineOfSix (mir n7 n8)
open Physics.Particles.FourSeats (w6 seat s7 s8 sc)
open Physics.Tick.TickIsThreeClocks (W theta sTheta)
open Physics.Stack.TheStoreysWeylGroups (Vec8 Mat8 mulVec8 mulVec8_eq mulMat8 mulMat8_eq sMat pair8 pair_eq_pair8 E8_eq_E8Tab E8Tab)
open Physics.Stack.TheLatchTurnsInFour (dayVec dayVec_norm daySum daySum_eq_pair_dayVec)

set_option maxHeartbeats 4000000

/-! ## §1 Bridges to `FourSeats` and definition of `C4` -/

theorem pairD_eq_pair (u v : Vec8) : pairD u v = pair u v := by
  rw [pair_eq_pair8]
  simp [pairD, pair8, E8Tab, Fin.sum_univ_eight]
  ring

theorem theta_eq_FourSeats : theta = Physics.E8.Storeys.θ := by decide

theorem n7_eq_node6 : n7 = node 6 := by decide

theorem n8_eq_node7 : n8 = node 7 := by decide

/-- Reflection matrix `sMatVec r` in any E8 root `r`: `v ↦ v - ⟨v, r⟩ r`. -/
def sMatVec (r : Vec8) : Mat8 :=
  Matrix.of fun i j => (if i = j then 1 else 0) - r i * (E8 *ᵥ r) j

theorem sMatVec_mulVec_eq_mir (r v : Vec8) : sMatVec r *ᵥ v = mir r v := by
  ext i
  fin_cases i <;>
    simp [sMatVec, mir, pairD, Matrix.mulVec, dotProduct, E8_eq_E8Tab, E8Tab, Fin.sum_univ_eight] <;>
    ring

abbrev sThetaMat : Mat8 := sTheta

theorem sThetaMat_eq_sMatVec : sThetaMat = sMatVec theta := rfl

theorem sThetaMat_mulVec_eq_mir (v : Vec8) : sThetaMat *ᵥ v = mir Physics.E8.Storeys.θ v := by
  rw [sThetaMat_eq_sMatVec, sMatVec_mulVec_eq_mir, theta_eq_FourSeats]

/-- `C4 = s_theta s_8 s_7` (`sThetaMat * sMat 7 * sMat 6` in 0-based indices), as a literal table. -/
def C4 : Mat8 :=
  !![1, 0, 0, 0, 0, -2, 2, 0;
     0, 1, 0, 0, 0, -3, 3, 0;
     0, 0, 1, 0, 0, -4, 4, 0;
     0, 0, 0, 1, 0, -6, 6, 0;
     0, 0, 0, 0, 1, -5, 5, 0;
     0, 0, 0, 0, 0, -3, 4, 0;
     0, 0, 0, 0, 0, -2, 2, 1;
     0, 0, 0, 0, 0, -1, 1, 0]

def C4_2 : Mat8 :=
  !![1, 0, 0, 0, 0, 0, -2, 2;
     0, 1, 0, 0, 0, 0, -3, 3;
     0, 0, 1, 0, 0, 0, -4, 4;
     0, 0, 0, 1, 0, 0, -6, 6;
     0, 0, 0, 0, 1, 0, -5, 5;
     0, 0, 0, 0, 0, 1, -4, 4;
     0, 0, 0, 0, 0, 1, -3, 2;
     0, 0, 0, 0, 0, 1, -2, 1]

def C4inv : Mat8 :=
  !![1, 0, 0, 0, 0, 0, 0, -2;
     0, 1, 0, 0, 0, 0, 0, -3;
     0, 0, 1, 0, 0, 0, 0, -4;
     0, 0, 0, 1, 0, 0, 0, -6;
     0, 0, 0, 0, 1, 0, 0, -5;
     0, 0, 0, 0, 0, 1, 0, -4;
     0, 0, 0, 0, 0, 1, 0, -3;
     0, 0, 0, 0, 0, 0, 1, -2]

private def sThetaTab : Mat8 :=
  !![1, 0, 0, 0, 0, 0, 0, -2;
     0, 1, 0, 0, 0, 0, 0, -3;
     0, 0, 1, 0, 0, 0, 0, -4;
     0, 0, 0, 1, 0, 0, 0, -6;
     0, 0, 0, 0, 1, 0, 0, -5;
     0, 0, 0, 0, 0, 1, 0, -4;
     0, 0, 0, 0, 0, 0, 1, -3;
     0, 0, 0, 0, 0, 0, 0, -1]

private lemma sThetaTab_eq : sThetaMat = sThetaTab := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

theorem C4_eq_mul : C4 = sThetaMat * sMat 7 * sMat 6 := by
  rw [sThetaTab_eq, mulMat8_eq, mulMat8_eq]
  decide

theorem C4_2_eq_sq : C4_2 = C4 * C4 := by
  rw [mulMat8_eq]; decide

theorem C4inv_eq_cube : C4inv = C4 * C4 * C4 := by
  rw [mulMat8_eq, mulMat8_eq]; decide

theorem C4_mulVec_eq_mir (v : Vec8) : C4 *ᵥ v = mir Physics.E8.Storeys.θ (mir n8 (mir n7 v)) := by
  rw [C4_eq_mul, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have h6 : sMat 6 *ᵥ v = mir n7 v := by
    rw [← sMatVec_mulVec_eq_mir]
    have hM : sMat 6 = sMatVec n7 := by decide
    rw [hM]
  have h7 : ∀ u, sMat 7 *ᵥ u = mir n8 u := by
    intro u
    rw [← sMatVec_mulVec_eq_mir]
    have hM : sMat 7 = sMatVec n8 := by decide
    rw [hM]
  rw [h6, h7, sThetaMat_mulVec_eq_mir]

/-! ## §2 Core matrix properties -/

theorem C4_pow_4 : C4 ^ 4 = 1 := by
  rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, pow_two, ← C4_2_eq_sq, mulMat8_eq]
  decide

theorem C4_sq_ne_one : C4 ^ 2 ≠ 1 := by
  rw [pow_two, ← C4_2_eq_sq]
  decide

theorem C4_mul_C4inv : C4 * C4inv = 1 ∧ C4inv * C4 = 1 := by
  refine ⟨?_, ?_⟩ <;> (rw [mulMat8_eq]; decide)

theorem C4_preserves_E8 : C4ᵀ * E8 * C4 = E8 := by
  rw [E8_eq_E8Tab, mulMat8_eq, mulMat8_eq]
  decide

theorem C4_pair (u v : Vec8) : pair (C4 *ᵥ u) (C4 *ᵥ v) = pair u v := by
  have hT : (C4 *ᵥ u) ⬝ᵥ (E8 *ᵥ (C4 *ᵥ v)) = u ⬝ᵥ ((C4ᵀ * E8 * C4) *ᵥ v) := by
    calc (C4 *ᵥ u) ⬝ᵥ (E8 *ᵥ (C4 *ᵥ v))
        = (u ᵥ* C4ᵀ) ⬝ᵥ (E8 *ᵥ (C4 *ᵥ v)) := by
            congr 1; ext j
            simp [Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.transpose_apply, mul_comm]
      _ = u ⬝ᵥ (C4ᵀ *ᵥ (E8 *ᵥ (C4 *ᵥ v))) := by rw [← Matrix.dotProduct_mulVec]
      _ = u ⬝ᵥ ((C4ᵀ * E8 * C4) *ᵥ v) := by simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  simp only [pair]
  rw [hT, C4_preserves_E8]

theorem C4_not_commute_W : C4 * W ≠ W * C4 := by
  rw [mulMat8_eq, mulMat8_eq]
  decide

/-! ## §3 Characteristic polynomial and 5-dimensional fixed space -/

theorem C4_fixes_nodes_0_to_4 (i : Fin 8) (hi : i.1 < 5) : C4 *ᵥ node i = node i := by
  rw [mulVec8_eq]
  fin_cases i
  · decide
  · decide
  · decide
  · decide
  · decide
  all_goals (exfalso; dsimp at hi; omega)

/-- Basis matrix `P` whose columns are: `node 0..4` (`+1`), `node 6 - theta` (`-1`),
`node 6 + node 7`, and `-node 7 + theta` (rotation plane). -/
def eigenBasisP : Mat8 :=
  Matrix.of fun r c => match c with
    | 0 => node 0 r
    | 1 => node 1 r
    | 2 => node 2 r
    | 3 => node 3 r
    | 4 => node 4 r
    | 5 => node 6 r - theta r
    | 6 => node 6 r + node 7 r
    | 7 => -(node 7 r) + theta r

/-- Block-diagonal target matrix `diag(1, 1, 1, 1, 1, -1, [[0,-1],[1,0]])`. -/
def blockC4 : Mat8 :=
  !![1, 0, 0, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, -1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, -1;
     0, 0, 0, 0, 0, 0, 1, 0]

/-- `8 * P⁻¹` over `ℤ`, certifying `det P ≠ 0` without `8!`-permutation expansion. -/
def eigenBasisPInv8 : Mat8 :=
  !![8, 0, 0, 0, 0,  -4,  0,  0;
     0, 8, 0, 0, 0,  -6,  0,  0;
     0, 0, 8, 0, 0,  -8,  0,  0;
     0, 0, 0, 8, 0, -12,  0,  0;
     0, 0, 0, 0, 8, -10,  0,  0;
     0, 0, 0, 0, 0,  -2,  4, -4;
     0, 0, 0, 0, 0,  -4,  4,  4;
     0, 0, 0, 0, 0,   0,  4, -4]

private def eigenBasisPTab : Mat8 :=
  !![1, 0, 0, 0, 0, -2, 0, 2;
     0, 1, 0, 0, 0, -3, 0, 3;
     0, 0, 1, 0, 0, -4, 0, 4;
     0, 0, 0, 1, 0, -6, 0, 6;
     0, 0, 0, 0, 1, -5, 0, 5;
     0, 0, 0, 0, 0, -4, 0, 4;
     0, 0, 0, 0, 0, -2, 1, 3;
     0, 0, 0, 0, 0, -2, 1, 1]

private lemma eigenBasisP_eq_tab : eigenBasisP = eigenBasisPTab := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

private lemma eightI_eq :
    (8 : ℤ) • (1 : Mat8) =
      !![8,0,0,0,0,0,0,0; 0,8,0,0,0,0,0,0; 0,0,8,0,0,0,0,0; 0,0,0,8,0,0,0,0;
         0,0,0,0,8,0,0,0; 0,0,0,0,0,8,0,0; 0,0,0,0,0,0,8,0; 0,0,0,0,0,0,0,8] := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

theorem C4_eigenbasis_relations :
    C4 * eigenBasisP = eigenBasisP * blockC4 ∧
    eigenBasisP * eigenBasisPInv8 = (8 : ℤ) • (1 : Mat8) ∧
    eigenBasisPInv8 * eigenBasisP = (8 : ℤ) • (1 : Mat8) := by
  rw [eigenBasisP_eq_tab, eightI_eq]
  refine ⟨?_, ?_, ?_⟩
  · rw [mulMat8_eq, mulMat8_eq]; decide
  · rw [mulMat8_eq]; decide
  · rw [mulMat8_eq]; decide

private def blockC4_6 : Matrix (Fin 6) (Fin 6) ℚ :=
  Matrix.diagonal ![1, 1, 1, 1, 1, -1]

private def blockC4_2 : Matrix (Fin 2) (Fin 2) ℚ :=
  !![0, -1; 1, 0]

private def splitEquiv : Fin 8 ≃ Fin 6 ⊕ Fin 2 where
  toFun
    | 0 => Sum.inl 0 | 1 => Sum.inl 1 | 2 => Sum.inl 2 | 3 => Sum.inl 3
    | 4 => Sum.inl 4 | 5 => Sum.inl 5 | 6 => Sum.inr 0 | 7 => Sum.inr 1
  invFun
    | Sum.inl 0 => 0 | Sum.inl 1 => 1 | Sum.inl 2 => 2 | Sum.inl 3 => 3
    | Sum.inl 4 => 4 | Sum.inl 5 => 5 | Sum.inr 0 => 6 | Sum.inr 1 => 7
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by
    rintro (i | j)
    · fin_cases i <;> rfl
    · fin_cases j <;> rfl

theorem C4_charpoly_Q :
    (C4.map (Int.castRingHom ℚ)).charpoly =
      (X - 1 : ℚ[X]) ^ 5 * (X + 1) * (X ^ 2 + 1) := by
  let hCast := Int.castRingHom ℚ
  let C4Q : Matrix (Fin 8) (Fin 8) ℚ := C4.map hCast
  let PQ : Matrix (Fin 8) (Fin 8) ℚ := eigenBasisP.map hCast
  let PInvQ : Matrix (Fin 8) (Fin 8) ℚ := (1 / 8 : ℚ) • eigenBasisPInv8.map hCast
  let BQ : Matrix (Fin 8) (Fin 8) ℚ := blockC4.map hCast
  have hRel := C4_eigenbasis_relations
  have h8map : Matrix.map ((8 : ℤ) • (1 : Mat8)) hCast = (8 : ℚ) • (1 : Matrix (Fin 8) (Fin 8) ℚ) := by
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, hCast]
    split_ifs <;> norm_num
  have hInvR : PQ * PInvQ = 1 := by
    have h1 := congrArg (Matrix.map · hCast) hRel.2.1
    simp only [Matrix.map_mul] at h1
    rw [Matrix.mul_smul, h1, h8map, smul_smul]
    have h8 : (1 / 8 : ℚ) * 8 = 1 := by norm_num
    rw [h8, one_smul]
  have hInvL : PInvQ * PQ = 1 := by
    have h1 := congrArg (Matrix.map · hCast) hRel.2.2
    simp only [Matrix.map_mul] at h1
    rw [Matrix.smul_mul, h1, h8map, smul_smul]
    have h8 : (1 / 8 : ℚ) * 8 = 1 := by norm_num
    rw [h8, one_smul]
  have hSim : PInvQ * C4Q * PQ = BQ := by
    have h1 := congrArg (Matrix.map · hCast) hRel.1
    simp only [Matrix.map_mul] at h1
    calc PInvQ * C4Q * PQ = PInvQ * (C4Q * PQ) := by rw [Matrix.mul_assoc]
      _ = PInvQ * (PQ * BQ) := by rw [h1]
      _ = (PInvQ * PQ) * BQ := by rw [← Matrix.mul_assoc]
      _ = BQ := by rw [hInvL, Matrix.one_mul]
  have hCharSim : C4Q.charpoly = BQ.charpoly := by
    rw [← hSim, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hInvR, Matrix.one_mul]
  -- Reindex BQ via splitEquiv to Matrix.fromBlocks blockC4_6 0 0 blockC4_2
  have hReidxZ : blockC4.reindex splitEquiv splitEquiv =
      Matrix.fromBlocks (Matrix.diagonal ![1, 1, 1, 1, 1, (-1 : ℤ)]) 0 0 !![0, -1; 1, 0] := by
    ext x y
    rcases x with i | i <;> rcases y with j | j <;> fin_cases i <;> fin_cases j <;> rfl
  have hReidx : BQ.reindex splitEquiv splitEquiv = Matrix.fromBlocks blockC4_6 0 0 blockC4_2 := by
    ext x y
    change hCast ((blockC4.reindex splitEquiv splitEquiv) x y) =
      (Matrix.fromBlocks blockC4_6 0 0 blockC4_2) x y
    rw [hReidxZ]
    rcases x with i | i <;> rcases y with j | j
    · simp only [Matrix.fromBlocks_apply₁₁, Matrix.diagonal_apply]
      by_cases h : i = j
      · subst h; fin_cases i <;> simp [blockC4_6, hCast]
      · simp [blockC4_6, h, hCast]
    · simp [hCast]
    · simp [hCast]
    · simp only [Matrix.fromBlocks_apply₂₂]
      fin_cases i <;> fin_cases j <;> norm_num [blockC4_2, hCast]
  have hCharB : BQ.charpoly = (Matrix.fromBlocks blockC4_6 0 0 blockC4_2).charpoly := by
    rw [← hReidx, Matrix.charpoly_reindex]
  have hBlocks : (Matrix.fromBlocks blockC4_6 (0 : Matrix (Fin 6) (Fin 2) ℚ) 0 blockC4_2).charpoly =
      blockC4_6.charpoly * blockC4_2.charpoly := Matrix.charpoly_fromBlocks_zero₁₂ blockC4_6 0 blockC4_2
  have h6 : blockC4_6.charpoly = (X - 1 : ℚ[X]) ^ 5 * (X + 1) := by
    rw [blockC4_6, Matrix.charpoly_diagonal]
    simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Fin.isValue, map_one, map_neg, mul_one]
    ring
  have h2 : blockC4_2.charpoly = (X ^ 2 + 1 : ℚ[X]) := by
    rw [Matrix.charpoly_fin_two]
    have htr : Matrix.trace blockC4_2 = 0 := by simp [Matrix.trace, blockC4_2]
    have hdet : Matrix.det blockC4_2 = 1 := by
      rw [Matrix.det_fin_two]
      simp [blockC4_2]
    rw [htr, hdet]
    simp
  rw [hCharSim, hCharB, hBlocks, h6, h2]

theorem C4_charpoly_Z :
    C4.charpoly = (X - 1 : ℤ[X]) ^ 5 * (X + 1) * (X ^ 2 + 1) := by
  apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  rw [← Matrix.charpoly_map, C4_charpoly_Q]
  simp [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_add,
    Polynomial.map_X, Polynomial.map_one]

/-! ## §4 Root action, fixed roots, orbits, and `C4^2` -/

private lemma mulVec8_C4_eq_self_iff (v : Vec8) :
    mulVec8 C4 v = v ↔ v 5 = 0 ∧ v 6 = 0 ∧ v 7 = 0 := by
  constructor
  · intro h
    have h5 : (mulVec8 C4 v) 5 = v 5 := congrFun h 5
    have h6 : (mulVec8 C4 v) 6 = v 6 := congrFun h 6
    have h7 : (mulVec8 C4 v) 7 = v 7 := congrFun h 7
    simp [mulVec8, C4, Fin.sum_univ_eight] at h5 h6 h7
    omega
  · rintro ⟨h5, h6, h7⟩
    ext i
    fin_cases i <;> simp [mulVec8, C4, Fin.sum_univ_eight, h5, h6, h7]

private lemma mulVec8_C4_2_eq_self_iff (v : Vec8) :
    mulVec8 C4_2 v = v ↔ v 5 = 2 * v 6 ∧ v 6 = v 7 := by
  constructor
  · intro h
    have h5 : (mulVec8 C4_2 v) 5 = v 5 := congrFun h 5
    have h6 : (mulVec8 C4_2 v) 6 = v 6 := congrFun h 6
    simp [mulVec8, C4_2, Fin.sum_univ_eight] at h5 h6
    omega
  · rintro ⟨h5, h6⟩
    ext i
    fin_cases i <;> simp [mulVec8, C4_2, Fin.sum_univ_eight, h5, h6] <;> ring

def c4OrbitSize (v : Vec8) : ℕ :=
  if mulVec8 C4 v = v then 1
  else if mulVec8 C4_2 v = v then 2
  else 4

def c4OrbitSizeFast (v : Vec8) : ℕ :=
  if v 5 = 0 ∧ v 6 = 0 ∧ v 7 = 0 then 1
  else if v 5 = 2 * v 6 ∧ v 6 = v 7 then 2
  else 4

lemma c4OrbitSize_eq_fast (v : Vec8) : c4OrbitSize v = c4OrbitSizeFast v := by
  simp only [c4OrbitSize, c4OrbitSizeFast, mulVec8_C4_eq_self_iff, mulVec8_C4_2_eq_self_iff]

theorem C4_fixes_40_roots :
    (rl.filter fun v => decide (mulVec8 C4 v = v)).length = 40 := by
  have hf : (fun v => decide (mulVec8 C4 v = v)) = (fun v => decide (v 5 = 0 ∧ v 6 = 0 ∧ v 7 = 0)) := by
    funext v; simp [mulVec8_C4_eq_self_iff]
  rw [hf]
  decide +kernel

theorem C4_orbits_split :
    (rl.filter fun v => decide (c4OrbitSize v = 1)).length = 40 ∧
    (rl.filter fun v => decide (c4OrbitSize v = 2)).length = 20 ∧
    (rl.filter fun v => decide (c4OrbitSize v = 4)).length = 180 := by
  have hs : ∀ v, c4OrbitSize v = c4OrbitSizeFast v := c4OrbitSize_eq_fast
  simp only [hs]
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

def rSq1 : Vec8 := ![0, 0, 0, 0, 0, 0, 1, 1]
def rSq2 : Vec8 := ![2, 3, 4, 6, 5, 4, 3, 1]

private def rSq1MatTab : Mat8 :=
  !![1, 0, 0, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 1, 0, -1;
     0, 0, 0, 0, 0, 1, -1, 0]

private def rSq2MatTab : Mat8 :=
  !![1, 0, 0, 0, 0, 0, -2, 2;
     0, 1, 0, 0, 0, 0, -3, 3;
     0, 0, 1, 0, 0, 0, -4, 4;
     0, 0, 0, 1, 0, 0, -6, 6;
     0, 0, 0, 0, 1, 0, -5, 5;
     0, 0, 0, 0, 0, 1, -4, 4;
     0, 0, 0, 0, 0, 0, -2, 3;
     0, 0, 0, 0, 0, 0, -1, 2]

private lemma sMatVec_rSq1_eq : sMatVec rSq1 = rSq1MatTab := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

private lemma sMatVec_rSq2_eq : sMatVec rSq2 = rSq2MatTab := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

theorem C4_sq_eq_commuting_refls :
    rSq1 ∈ rl ∧ rSq2 ∈ rl ∧
    pair rSq1 rSq2 = 0 ∧
    sMatVec rSq1 * sMatVec rSq2 = sMatVec rSq2 * sMatVec rSq1 ∧
    C4 * C4 = sMatVec rSq1 * sMatVec rSq2 := by
  refine ⟨by decide +kernel, by decide +kernel, by rw [pair_eq_pair8]; decide, ?_, ?_⟩
  · rw [sMatVec_rSq1_eq, sMatVec_rSq2_eq, mulMat8_eq, mulMat8_eq]; decide
  · rw [sMatVec_rSq1_eq, sMatVec_rSq2_eq, ← C4_2_eq_sq, mulMat8_eq]; decide

/-! ## §5 Four fixed vectors, circulant Gram, rank 4, and 147 frames -/

def b0Vec : Vec8 := ![3, 6, 8, 15, 10, 6, 3, 1]
def b1Vec : Vec8 := ![1, 3, 4, 9, 5, 2, 3, 1]
def b2Vec : Vec8 := ![-1, 0, 0, 3, 0, -2, -1, 1]
def b3Vec : Vec8 := ![-3, -3, -4, -3, -5, -6, -5, -3]

private lemma bVecs_eq :
    b0Vec = dayVec ∧
    b1Vec = mulVec8 C4inv dayVec ∧
    b2Vec = mulVec8 C4_2 dayVec ∧
    b3Vec = mulVec8 C4 dayVec := by
  refine ⟨by decide, by decide +kernel, by decide +kernel, by decide +kernel⟩

def c4FixedVecs : Fin 4 → Vec8
  | 0 => b0Vec
  | 1 => b1Vec
  | 2 => b2Vec
  | 3 => b3Vec

theorem c4FixedVecs_eq_C4inv_pow (i : Fin 4) :
    c4FixedVecs i = (C4inv ^ i.1) *ᵥ dayVec := by
  have h2 : C4_2 = C4inv * C4inv := by rw [mulMat8_eq]; decide +kernel
  have h3 : C4 = C4inv * C4inv * C4inv := by rw [mulMat8_eq, mulMat8_eq]; decide +kernel
  obtain ⟨hb0, hb1, hb2, hb3⟩ := bVecs_eq
  fin_cases i
  · simp [c4FixedVecs, hb0]
  · simp [c4FixedVecs, hb1, mulVec8_eq]
  · simp [c4FixedVecs, hb2, mulVec8_eq, pow_two, h2]
  · simp [c4FixedVecs, hb3, mulVec8_eq, pow_three, h3, Matrix.mul_assoc]

theorem c4FixedVecs_norm (i : Fin 4) : pair (c4FixedVecs i) (c4FixedVecs i) = 30 := by
  rw [pair_eq_pair8]
  fin_cases i <;> decide

def c4GramExpected : Matrix (Fin 4) (Fin 4) ℤ :=
  !![30, 24, 22, 24;
     24, 30, 24, 22;
     22, 24, 30, 24;
     24, 22, 24, 30]

theorem c4FixedVecs_gram :
    (Matrix.of fun i j : Fin 4 => pair (c4FixedVecs i) (c4FixedVecs j)) = c4GramExpected := by
  ext i j
  rw [Matrix.of_apply, pair_eq_pair8]
  fin_cases i <;> fin_cases j <;> decide

theorem c4Gram_det : c4GramExpected.det = 25600 := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_four, Matrix.det_fin_three, c4GramExpected, Fin.succAbove]

def f08 (v : Vec8) : ℤ := -2 * v 0 - 3 * v 1 - 2 * v 2 + 6 * v 3 - v 4 - v 5 - v 6 - v 7
def f18 (v : Vec8) : ℤ := -2 * v 0 - 3 * v 1 - 2 * v 2 + 6 * v 3 - v 4 - 4 * v 5 + 3 * v 6 - v 7
def f28 (v : Vec8) : ℤ := -2 * v 0 - 3 * v 1 - 2 * v 2 + 6 * v 3 - v 4 - 3 * v 5 - v 6 + 3 * v 7
def f38 (v : Vec8) : ℤ := -2 * v 0 - 3 * v 1 - 2 * v 2 + 6 * v 3 - v 4 - 2 * v 5 - v 6 - v 7

lemma pair8_b0_eq (v : Vec8) : pair8 v b0Vec = f08 v := by
  simp [pair8, f08, b0Vec, E8Tab, Fin.sum_univ_eight]; ring
lemma pair8_b1_eq (v : Vec8) : pair8 v b1Vec = f18 v := by
  simp [pair8, f18, b1Vec, E8Tab, Fin.sum_univ_eight]; ring
lemma pair8_b2_eq (v : Vec8) : pair8 v b2Vec = f28 v := by
  simp [pair8, f28, b2Vec, E8Tab, Fin.sum_univ_eight]; ring
lemma pair8_b3_eq (v : Vec8) : pair8 v b3Vec = f38 v := by
  simp [pair8, f38, b3Vec, E8Tab, Fin.sum_univ_eight]; ring

def c4Frame (v : Vec8) : List ℤ :=
  [pair v (c4FixedVecs 0), pair v (c4FixedVecs 1), pair v (c4FixedVecs 2), pair v (c4FixedVecs 3)]

def c4Frame8 (v : Vec8) : List ℤ :=
  [f08 v, f18 v, f28 v, f38 v]

def c4FrameKey (v : Vec8) : ℤ :=
  let f0 := f08 v
  let f1 := f18 v
  let f2 := f28 v
  let f3 := f38 v
  (f0 + 32) + 64 * ((f1 + 32) + 64 * ((f2 + 32) + 64 * (f3 + 32)))

private lemma c4Frame8_eq (v : Vec8) : c4Frame8 v = c4Frame v := by
  simp only [c4Frame8, c4Frame, c4FixedVecs, pair_eq_pair8,
    pair8_b0_eq, pair8_b1_eq, pair8_b2_eq, pair8_b3_eq]

private def inRange64 (x : ℤ) : Bool := -32 < x && x < 32

private lemma inRange64_bounds {x : ℤ} (h : inRange64 x = true) : -32 < x ∧ x < 32 := by
  simp only [inRange64, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h

private lemma c4Frame_bounds_bool :
    rl.all (fun v => inRange64 (f08 v) && inRange64 (f18 v) && inRange64 (f28 v) && inRange64 (f38 v)) = true := by
  decide +kernel

private lemma c4Frame_bounds :
    ∀ v ∈ rl,
      (-32 < f08 v ∧ f08 v < 32) ∧
      (-32 < f18 v ∧ f18 v < 32) ∧
      (-32 < f28 v ∧ f28 v < 32) ∧
      (-32 < f38 v ∧ f38 v < 32) := by
  intro v hv
  have h := List.all_eq_true.mp c4Frame_bounds_bool v hv
  simp only [Bool.and_eq_true] at h
  exact ⟨inRange64_bounds h.1.1.1, inRange64_bounds h.1.1.2, inRange64_bounds h.1.2, inRange64_bounds h.2⟩

private lemma c4FrameKey_inj_on_rl :
    ∀ u ∈ rl, ∀ v ∈ rl, c4FrameKey u = c4FrameKey v → c4Frame8 u = c4Frame8 v := by
  intro u hu v hv hk
  obtain ⟨h0u, h1u, h2u, h3u⟩ := c4Frame_bounds u hu
  obtain ⟨h0v, h1v, h2v, h3v⟩ := c4Frame_bounds v hv
  simp only [c4FrameKey] at hk
  have e0 : f08 u = f08 v := by omega
  have e1 : f18 u = f18 v := by omega
  have e2 : f28 u = f28 v := by omega
  have e3 : f38 u = f38 v := by omega
  simp [c4Frame8, e0, e1, e2, e3]

theorem c4Frame_eq_C4_pow_daySum (v : Vec8) :
    c4Frame v = [daySum v, daySum (C4 *ᵥ v), daySum ((C4 * C4) *ᵥ v), daySum ((C4 * C4 * C4) *ᵥ v)] := by
  simp only [c4Frame, daySum_eq_pair_dayVec]
  obtain ⟨hb0, -, -, -⟩ := bVecs_eq
  have h0 : pair v (c4FixedVecs 0) = pair v dayVec := by simp [c4FixedVecs, hb0]
  have h1 : pair v (c4FixedVecs 1) = pair (C4 *ᵥ v) dayVec := by
    have hInv : C4 *ᵥ (c4FixedVecs 1) = dayVec := by
      rw [mulVec8_eq]; decide
    have hSym := C4_pair v (c4FixedVecs 1)
    rw [hInv] at hSym
    exact hSym.symm
  have h2 : pair v (c4FixedVecs 2) = pair ((C4 * C4) *ᵥ v) dayVec := by
    have hInv2 : (C4 * C4) *ᵥ (c4FixedVecs 2) = dayVec := by
      rw [← C4_2_eq_sq, mulVec8_eq]; decide
    have hSym : pair ((C4 * C4) *ᵥ v) ((C4 * C4) *ᵥ c4FixedVecs 2) = pair v (c4FixedVecs 2) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, C4_pair, C4_pair]
    rw [hInv2] at hSym
    exact hSym.symm
  have h3 : pair v (c4FixedVecs 3) = pair ((C4 * C4 * C4) *ᵥ v) dayVec := by
    have hInv3 : (C4 * C4 * C4) *ᵥ (c4FixedVecs 3) = dayVec := by
      rw [← C4inv_eq_cube, mulVec8_eq]; decide
    have hSym : pair ((C4 * C4 * C4) *ᵥ v) ((C4 * C4 * C4) *ᵥ c4FixedVecs 3) = pair v (c4FixedVecs 3) := by
      simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, C4_pair]
    rw [hInv3] at hSym
    exact hSym.symm
  rw [h0, h1, h2, h3]

private def countDistinctFrames (l : List Vec8) : ℕ :=
  (l.map c4FrameKey).dedup.length

theorem c4_distinct_frames :
    (rl.map c4Frame).dedup.length = 147 := by
  have h1 : (rl.map c4Frame).dedup.length = (rl.map c4Frame8).dedup.length := by
    have hmap : rl.map c4Frame = rl.map c4Frame8 := List.map_congr_left fun v _ => (c4Frame8_eq v).symm
    rw [hmap]
  have h2 : (rl.map c4Frame8).dedup.length = (rl.map c4FrameKey).dedup.length := by
    have hgen : ∀ l : List Vec8, (∀ x ∈ l, x ∈ rl) →
        (l.map c4Frame8).dedup.length = (l.map c4FrameKey).dedup.length := by
      intro l hl
      induction l with
      | nil => simp
      | cons a t ih =>
        have ha : a ∈ rl := hl a (by simp)
        have ht : ∀ x ∈ t, x ∈ rl := fun x hx => hl x (by simp [hx])
        simp only [List.map_cons]
        have hmem : (c4Frame8 a ∈ t.map c4Frame8) ↔ (c4FrameKey a ∈ t.map c4FrameKey) := by
          simp only [List.mem_map]
          constructor
          · rintro ⟨x, hx, hfx⟩
            refine ⟨x, hx, ?_⟩
            simp only [c4Frame8, List.cons.injEq, and_true] at hfx
            simp [c4FrameKey, hfx.1, hfx.2.1, hfx.2.2.1, hfx.2.2.2]
          · rintro ⟨x, hx, hkx⟩
            exact ⟨x, hx, c4FrameKey_inj_on_rl x (ht x hx) a ha hkx⟩
        by_cases h : c4FrameKey a ∈ t.map c4FrameKey
        · have h' : c4Frame8 a ∈ t.map c4Frame8 := hmem.mpr h
          rw [List.dedup_cons_of_mem h, List.dedup_cons_of_mem h']
          exact ih ht
        · have h' : c4Frame8 a ∉ t.map c4Frame8 := fun c => h (hmem.mp c)
          rw [List.dedup_cons_of_notMem h, List.dedup_cons_of_notMem h']
          simp [ih ht]
    exact hgen rl fun x hx => hx
  rw [h1, h2]
  change countDistinctFrames rl = 147
  decide +kernel

end Physics.Tick.TheSquareOfTheCopies
