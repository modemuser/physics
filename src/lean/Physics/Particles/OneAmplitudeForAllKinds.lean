import Mathlib
import Physics.Particles.ThreeAndFamilies

/-!
# One amplitude and phase for all kinds

**Records:** CRY-1180, CRY-1219
**Shows:**
- `w74_fixed_and_turned_plane`: `W74 ^ 3 = 1`, `B_invQ * B_matQ = 1`, `B_matQ * B_invQ = 1`, `B_invQ * W74Q * B_matQ = diagW74`, and `B_invQ * (W74Q ^ 2 + W74Q + 1) * B_matQ = diagSum3`.
- `matter_roots_turned_length_split`: all `100` roots lie in `rl`; exact `75` have `pair (P3 *ᵥ r) (P3 *ᵥ r) = 6` (`2 / 3` after `/ 9`) and `25` have `P3 *ᵥ r = 0` (`pair = 0`).
- `turned_quadratic_form_kind_independent`: across all `7` matter kinds, the rank-1 matrix sum `Σ_{q=0}^2 (P3 *ᵥ a_q) ⊗ (P3 *ᵥ a_q)` equals `universalTurnOuter`, so for all `c : Fin 8 → ℚ`, `9 * ((f a0 - c0)^2 + (f a1 - c0)^2 + (f a2 - c0)^2) = (E8Q *ᵥ c) ⬝ᵥ (universalTurnOuterQ *ᵥ (E8Q *ᵥ c))` with `c0 = (f a0 + f a1 +.
**Does not show:**
- `E8Storeys.E8`, `ThreeAndFamilies.rl`.
- Explicit integer matrix `W74` (`W_7^4`), basis witness `B_mat`, `100` Reading A matter roots `mat100`, and `7` kind representatives `repQu, repQd, repUc, repDc, repLe, repLnu, repEc` from `run1874`.
- Outward `W_7` reflection order only; does not derive particle masses without choosing `c`.
**Rests on:** none (mathematics only)
-/

namespace Physics.Particles.OneAmplitudeForAllKinds

open Matrix Physics.E8.Storeys
open Physics.E8.Roof (pair)
open Physics.Particles.ThreeAndFamilies (rl)

set_option maxHeartbeats 8000000

abbrev Vec8 := Fin 8 → ℤ
abbrev Mat8 := Matrix (Fin 8) (Fin 8) ℤ
abbrev Vec8Q := Fin 8 → ℚ
abbrev Mat8Q := Matrix (Fin 8) (Fin 8) ℚ

def W74 : Mat8 := ![
  ![1, 0, -1, 1, -1, 0, 1, 0],
  ![1, 0, -1, 1, -1, 1, 0, 0],
  ![1, -1, -1, 2, -2, 1, 1, 0],
  ![1, -1, -2, 3, -2, 1, 1, 0],
  ![1, -1, -2, 2, -1, 1, 1, 0],
  ![0, 0, -1, 1, -1, 1, 1, 0],
  ![0, 0, 0, 0, 0, 0, 1, 0],
  ![0, 0, 0, 0, 0, 0, 0, 1]
]

def W74_2 : Mat8 := W74 * W74
def P3 : Mat8 := (2 : ℤ) • 1 - W74 - W74_2

def B_mat : Mat8 := ![
  ![1, 0, 0, -1, 1, 0, 1, 1],
  ![1, 0, 0, 0, 0, 0, -1, 2],
  ![0, 1, -1, 0, 1, 0, 0, 3],
  ![0, 1, 0, 0, 0, 0, 0, 3],
  ![0, 0, 1, 0, 0, 0, 0, 3],
  ![0, 0, 0, 1, 0, 0, 1, 1],
  ![0, 0, 0, 0, 1, 0, 0, 0],
  ![0, 0, 0, 0, 0, 1, 0, 0]
]

def W74Q : Mat8Q := W74.map (Int.castRingHom ℚ)
def B_matQ : Mat8Q := B_mat.map (Int.castRingHom ℚ)
def B_invQ : Mat8Q := ![
  ![(1 : ℚ) / 3, (2 : ℚ) / 3, (-2 : ℚ) / 3, (2 : ℚ) / 3, (-2 : ℚ) / 3, (1 : ℚ) / 3, (1 : ℚ) / 3, (0 : ℚ)],
  ![(0 : ℚ), (0 : ℚ), (-1 : ℚ), (2 : ℚ), (-1 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)],
  ![(0 : ℚ), (0 : ℚ), (-1 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)],
  ![(-1 : ℚ) / 3, (1 : ℚ) / 3, (-1 : ℚ) / 3, (1 : ℚ) / 3, (-1 : ℚ) / 3, (2 : ℚ) / 3, (2 : ℚ) / 3, (0 : ℚ)],
  ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)],
  ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)],
  ![(1 : ℚ) / 3, (-1 : ℚ) / 3, (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ) / 3, (-1 : ℚ) / 3, (0 : ℚ)],
  ![(0 : ℚ), (0 : ℚ), (1 : ℚ) / 3, (-1 : ℚ) / 3, (1 : ℚ) / 3, (0 : ℚ), (-1 : ℚ) / 3, (0 : ℚ)]
]
def B_inv3 : Mat8 := ![
  ![1, 2, -2, 2, -2, 1, 1, 0],
  ![0, 0, -3, 6, -3, 0, 3, 0],
  ![0, 0, -3, 3, 0, 0, 3, 0],
  ![-1, 1, -1, 1, -1, 2, 2, 0],
  ![0, 0, 0, 0, 0, 0, 3, 0],
  ![0, 0, 0, 0, 0, 0, 0, 3],
  ![1, -1, 0, 0, 0, 1, -1, 0],
  ![0, 0, 1, -1, 1, 0, -1, 0]
]

def diagW74 : Mat8Q :=
  ![![1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1, 0, 0, 0, 0, 0, 0],
    ![0, 0, 1, 0, 0, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 1, 0, 0, 0],
    ![0, 0, 0, 0, 0, 1, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, -1],
    ![0, 0, 0, 0, 0, 0, 1, -1]]

def diagSum3 : Mat8 :=
  ![![3, 0, 0, 0, 0, 0, 0, 0],
    ![0, 3, 0, 0, 0, 0, 0, 0],
    ![0, 0, 3, 0, 0, 0, 0, 0],
    ![0, 0, 0, 3, 0, 0, 0, 0],
    ![0, 0, 0, 0, 3, 0, 0, 0],
    ![0, 0, 0, 0, 0, 3, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0]]

private lemma mat_map_mul {m n p : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (B : Matrix (Fin n) (Fin p) ℤ) :
    (A * B).map (Int.castRingHom ℚ) = A.map (Int.castRingHom ℚ) * B.map (Int.castRingHom ℚ) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.map_apply, Int.coe_castRingHom, Int.cast_sum, Int.cast_mul]

private lemma mat_map_add {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℤ) :
    (A + B).map (Int.castRingHom ℚ) = A.map (Int.castRingHom ℚ) + B.map (Int.castRingHom ℚ) := by
  ext i j
  simp only [Matrix.add_apply, Matrix.map_apply, Int.coe_castRingHom, Int.cast_add]

private def diagW74Z : Mat8 :=
  ![![1,0,0,0,0,0,0,0],![0,1,0,0,0,0,0,0],![0,0,1,0,0,0,0,0],![0,0,0,1,0,0,0,0],
    ![0,0,0,0,1,0,0,0],![0,0,0,0,0,1,0,0],![0,0,0,0,0,0,0,-1],![0,0,0,0,0,0,1,-1]]

theorem w74_fixed_and_turned_plane :
    W74 ^ 3 = 1 ∧
    B_invQ * B_matQ = 1 ∧
    B_matQ * B_invQ = 1 ∧
    B_invQ * W74Q * B_matQ = diagW74 ∧
    B_invQ * (W74Q ^ 2 + W74Q + 1) * B_matQ = diagSum3.map (Int.castRingHom ℚ) := by
  have hpow : W74 ^ 3 = 1 := by
    rw [pow_succ, pow_succ, pow_one]; decide +kernel
  have hB1 : B_inv3 * B_mat = (3 : ℤ) • 1 := by decide +kernel
  have hB2 : B_mat * B_inv3 = (3 : ℤ) • 1 := by decide +kernel
  have hsum : B_inv3 * (W74 * W74 + W74 + 1) * B_mat = (3 : ℤ) • diagSum3 := by decide +kernel
  have hW : B_inv3 * W74 * B_mat = (3 : ℤ) • diagW74Z := by decide +kernel
  have h3inv : (B_inv3.map (Int.castRingHom ℚ)) = (3 : ℚ) • B_invQ := by
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Int.coe_castRingHom]
    fin_cases i <;> fin_cases j <;> (dsimp [B_inv3, B_invQ]; norm_num)
  have h1Q : (1 : Mat8).map (Int.castRingHom ℚ) = (1 : Mat8Q) := by
    ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, Int.coe_castRingHom, h]
  have h3mul : ∀ A B : Mat8Q, (3 : ℚ) • A = (3 : ℚ) • B → A = B := by
    intro A B h; ext i j
    have hij := congrArg (fun M : Mat8Q => M i j) h
    simp only [Matrix.smul_apply, smul_eq_mul] at hij
    linarith
  have hcast_smul : ∀ (c : ℤ) (A B : Mat8), A = c • B →
      A.map (Int.castRingHom ℚ) = (c : ℚ) • B.map (Int.castRingHom ℚ) := by
    intro c A B h; ext i j
    have hij := congrArg (fun M : Mat8 => (M i j : ℚ)) h
    simpa [Matrix.map_apply, Int.coe_castRingHom, Matrix.smul_apply, smul_eq_mul] using hij
  refine ⟨hpow, ?_, ?_, ?_, ?_⟩
  · apply h3mul
    calc (3 : ℚ) • (B_invQ * B_matQ)
        = ((3 : ℚ) • B_invQ) * B_matQ := (Matrix.smul_mul _ _ _).symm
      _ = (B_inv3.map (Int.castRingHom ℚ)) * B_mat.map (Int.castRingHom ℚ) := by rw [← h3inv]; rfl
      _ = (B_inv3 * B_mat).map (Int.castRingHom ℚ) := (mat_map_mul _ _).symm
      _ = ((3 : ℤ) • (1 : Mat8)).map (Int.castRingHom ℚ) := by rw [hB1]
      _ = (3 : ℚ) • (1 : Mat8Q) := by rw [hcast_smul _ _ _ rfl, h1Q]; norm_num
  · apply h3mul
    calc (3 : ℚ) • (B_matQ * B_invQ)
        = B_matQ * ((3 : ℚ) • B_invQ) := (Matrix.mul_smul _ _ _).symm
      _ = B_mat.map (Int.castRingHom ℚ) * B_inv3.map (Int.castRingHom ℚ) := by rw [← h3inv]; rfl
      _ = (B_mat * B_inv3).map (Int.castRingHom ℚ) := (mat_map_mul _ _).symm
      _ = ((3 : ℤ) • (1 : Mat8)).map (Int.castRingHom ℚ) := by rw [hB2]
      _ = (3 : ℚ) • (1 : Mat8Q) := by rw [hcast_smul _ _ _ rfl, h1Q]; norm_num
  · apply h3mul
    have hdiag : (diagW74 : Mat8Q) = diagW74Z.map (Int.castRingHom ℚ) := by
      ext i j
      simp only [Matrix.map_apply, Int.coe_castRingHom]
      fin_cases i <;> fin_cases j
      all_goals dsimp [diagW74, diagW74Z]
      all_goals try rfl
    have hL : (B_inv3.map (Int.castRingHom ℚ) * W74.map (Int.castRingHom ℚ)) * B_mat.map (Int.castRingHom ℚ) =
        (3 : ℚ) • (B_invQ * W74Q * B_matQ) := by
      rw [h3inv]; change (((3 : ℚ) • B_invQ) * W74Q) * B_matQ = _; simp only [Matrix.smul_mul]
    rw [← hL, ← mat_map_mul, ← mat_map_mul, hW, hcast_smul _ _ _ rfl, hdiag]; norm_num
  · apply h3mul
    have hpow2 : (W74 * W74 + W74 + 1).map (Int.castRingHom ℚ) = W74Q ^ 2 + W74Q + 1 := by
      rw [mat_map_add, mat_map_add, mat_map_mul, h1Q, sq]; rfl
    have hL : (B_inv3.map (Int.castRingHom ℚ) * (W74 * W74 + W74 + 1).map (Int.castRingHom ℚ)) * B_mat.map (Int.castRingHom ℚ) =
        (3 : ℚ) • (B_invQ * (W74Q ^ 2 + W74Q + 1) * B_matQ) := by
      rw [h3inv, hpow2]; change (((3 : ℚ) • B_invQ) * (W74Q ^ 2 + W74Q + 1)) * B_matQ = _; simp only [Matrix.smul_mul]
    rw [← hL, ← mat_map_mul, ← mat_map_mul, hsum, hcast_smul _ _ _ rfl]; norm_num

def mat100 : List Vec8 := [
  ![1, 0, 0, 0, 0, 0, 0, 0],
  ![0, -1, 0, 0, 0, 0, 0, 0],
  ![-1, 0, -1, 0, 0, 0, 0, 0],
  ![0, 0, 1, 0, 0, 0, 0, 0],
  ![-1, 0, -1, -1, 0, 0, 0, 0],
  ![0, -1, -1, -1, 0, 0, 0, 0],
  ![0, 0, 0, -1, 0, 0, 0, 0],
  ![0, 0, 1, 1, 0, 0, 0, 0],
  ![0, 1, 0, 1, 0, 0, 0, 0],
  ![1, 1, 1, 1, 0, 0, 0, 0],
  ![-1, -1, -2, -2, -1, 0, 0, 0],
  ![-1, 0, -1, -1, -1, 0, 0, 0],
  ![0, -1, -1, -2, -1, 0, 0, 0],
  ![0, -1, 0, -1, -1, 0, 0, 0],
  ![0, 0, 0, 0, 1, 0, 0, 0],
  ![0, 0, 1, 1, 1, 0, 0, 0],
  ![1, 1, 1, 1, 1, 0, 0, 0],
  ![1, 1, 1, 2, 1, 0, 0, 0],
  ![-1, -1, -2, -3, -2, -1, 0, 0],
  ![-1, -1, -2, -2, -1, -1, 0, 0],
  ![-1, -1, -1, -2, -2, -1, 0, 0],
  ![-1, -1, -1, -1, -1, -1, 0, 0],
  ![0, -1, 0, -1, -1, -1, 0, 0],
  ![0, 0, -1, -1, -1, -1, 0, 0],
  ![0, 0, 0, 0, 0, 1, 0, 0],
  ![0, 0, 0, 0, 1, 1, 0, 0],
  ![0, 0, 0, 1, 1, 1, 0, 0],
  ![0, 1, 1, 1, 1, 1, 0, 0],
  ![0, 1, 1, 2, 2, 1, 0, 0],
  ![1, 1, 1, 2, 1, 1, 0, 0],
  ![1, 2, 2, 3, 2, 1, 0, 0],
  ![-2, -2, -3, -4, -3, -2, -1, 0],
  ![-1, -2, -2, -4, -3, -2, -1, 0],
  ![-1, -2, -2, -3, -2, -2, -1, 0],
  ![-1, -2, -2, -3, -2, -1, -1, 0],
  ![-1, -1, -1, -2, -2, -1, -1, 0],
  ![-1, -1, -1, -2, -1, -1, -1, 0],
  ![-1, -1, -1, -1, -1, -1, -1, 0],
  ![0, -1, -1, -2, -2, -2, -1, 0],
  ![0, 0, -1, -1, -1, -1, -1, 0],
  ![0, 0, 0, 0, -1, -1, -1, 0],
  ![0, 0, 0, 0, 0, 0, 1, 0],
  ![0, 0, 0, 0, 0, 1, 1, 0],
  ![0, 0, 0, 1, 1, 1, 1, 0],
  ![0, 1, 1, 1, 1, 1, 1, 0],
  ![0, 1, 1, 2, 1, 1, 1, 0],
  ![0, 1, 1, 2, 2, 1, 1, 0],
  ![1, 0, 1, 1, 1, 1, 1, 0],
  ![1, 1, 2, 2, 2, 1, 1, 0],
  ![1, 1, 2, 2, 2, 2, 1, 0],
  ![1, 1, 2, 3, 2, 2, 1, 0],
  ![1, 1, 2, 3, 3, 2, 1, 0],
  ![1, 2, 3, 4, 3, 2, 1, 0],
  ![-2, -3, -4, -6, -5, -4, -3, -2],
  ![-2, -3, -4, -6, -5, -4, -3, -1],
  ![-2, -3, -3, -5, -4, -3, -2, -1],
  ![-2, -2, -4, -5, -4, -3, -2, -1],
  ![-2, -2, -3, -4, -3, -2, -1, -1],
  ![-1, -2, -3, -5, -4, -3, -2, -1],
  ![-1, -2, -3, -4, -3, -3, -2, -1],
  ![-1, -2, -3, -4, -3, -2, -2, -1],
  ![-1, -2, -2, -4, -4, -3, -2, -1],
  ![-1, -2, -2, -3, -3, -3, -2, -1],
  ![-1, -2, -2, -3, -2, -1, -1, -1],
  ![-1, -1, -2, -3, -3, -2, -2, -1],
  ![-1, -1, -2, -3, -3, -2, -1, -1],
  ![-1, -1, -2, -3, -2, -2, -2, -1],
  ![-1, -1, -2, -2, -2, -2, -2, -1],
  ![-1, -1, -2, -2, -2, -2, -1, -1],
  ![-1, -1, -1, -2, -1, -1, -1, -1],
  ![0, -1, -1, -2, -2, -2, -1, -1],
  ![0, -1, -1, -2, -2, -1, -1, -1],
  ![0, -1, -1, -1, -1, -1, -1, -1],
  ![0, 0, 0, -1, -1, -1, -1, -1],
  ![0, 0, 0, 0, -1, -1, -1, -1],
  ![0, 0, 0, 0, 0, -1, -1, -1],
  ![0, 0, 0, 0, 0, 0, 0, 1],
  ![0, 0, 0, 0, 0, 0, 1, 1],
  ![0, 1, 0, 1, 1, 1, 1, 1],
  ![0, 1, 1, 2, 1, 1, 1, 1],
  ![1, 0, 1, 1, 1, 1, 1, 1],
  ![1, 1, 1, 2, 2, 2, 1, 1],
  ![1, 1, 1, 2, 2, 2, 2, 1],
  ![1, 1, 2, 2, 1, 1, 1, 1],
  ![1, 1, 2, 2, 2, 1, 1, 1],
  ![1, 1, 2, 3, 2, 1, 1, 1],
  ![1, 1, 2, 3, 2, 2, 1, 1],
  ![1, 2, 2, 3, 2, 2, 2, 1],
  ![1, 2, 2, 3, 3, 2, 1, 1],
  ![1, 2, 2, 3, 3, 2, 2, 1],
  ![1, 2, 2, 4, 3, 2, 2, 1],
  ![1, 2, 2, 4, 3, 3, 2, 1],
  ![1, 2, 3, 4, 3, 2, 1, 1],
  ![1, 3, 3, 5, 4, 3, 2, 1],
  ![2, 2, 3, 4, 3, 3, 2, 1],
  ![2, 2, 3, 4, 4, 3, 2, 1],
  ![2, 2, 3, 5, 4, 3, 2, 1],
  ![2, 3, 4, 5, 4, 3, 2, 1],
  ![2, 3, 4, 6, 5, 3, 2, 1],
  ![2, 3, 4, 6, 5, 4, 2, 1]
]

def mulVec8 (M : Mat8) (v : Vec8) : Vec8
  | r => M r 0 * v 0 + M r 1 * v 1 + M r 2 * v 2 + M r 3 * v 3 +
         M r 4 * v 4 + M r 5 * v 5 + M r 6 * v 6 + M r 7 * v 7

def pair8 (u v : Vec8) : ℤ := u ⬝ᵥ mulVec8 E8 v

private lemma mulVec8_eq (M : Mat8) (v : Vec8) : M *ᵥ v = mulVec8 M v := by
  ext r; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, mulVec8]; ring

private lemma pair_eq_pair8 (u v : Vec8) : pair u v = pair8 u v := by
  dsimp [pair, pair8]; rw [mulVec8_eq]

private lemma mat100_checks :
    mat100.length = 100 ∧
    mat100.Nodup ∧
    mat100.all (fun r => rl.contains r) = true ∧
    (mat100.filter (fun r => pair8 (mulVec8 P3 r) (mulVec8 P3 r) == 6)).length = 75 ∧
    (mat100.filter (fun r => mulVec8 P3 r == 0)).length = 25 ∧
    mat100.all (fun r =>
      let pr := mulVec8 P3 r
      pair8 pr pr == 6 || pr == 0) = true := by
  refine ⟨by decide, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem matter_roots_turned_length_split :
    mat100.length = 100 ∧
    mat100.Nodup ∧
    (∀ r ∈ mat100, r ∈ rl) ∧
    (mat100.filter (fun r => pair (P3 *ᵥ r) (P3 *ᵥ r) == 6)).length = 75 ∧
    (mat100.filter (fun r => P3 *ᵥ r == 0)).length = 25 ∧
    (∀ r ∈ mat100, pair (P3 *ᵥ r) (P3 *ᵥ r) = 6 ∨ (P3 *ᵥ r = 0 ∧ pair (P3 *ᵥ r) (P3 *ᵥ r) = 0)) := by
  have h1 := mat100_checks.1
  have h2 := mat100_checks.2.1
  have h3 : ∀ r ∈ mat100, r ∈ rl := fun r hr =>
    List.contains_iff_mem.mp (List.all_eq_true.mp mat100_checks.2.2.1 r hr)
  have h4 : (mat100.filter (fun r => pair (P3 *ᵥ r) (P3 *ᵥ r) == 6)).length = 75 := by
    have heq : (fun r => pair (P3 *ᵥ r) (P3 *ᵥ r) == 6) = (fun r => pair8 (mulVec8 P3 r) (mulVec8 P3 r) == 6) := by
      ext r; simp [mulVec8_eq, pair_eq_pair8]
    rw [heq]; exact mat100_checks.2.2.2.1
  have h5 : (mat100.filter (fun r => P3 *ᵥ r == 0)).length = 25 := by
    have heq : (fun r => P3 *ᵥ r == 0) = (fun r => mulVec8 P3 r == 0) := by
      ext r; simp [mulVec8_eq]
    rw [heq]; exact mat100_checks.2.2.2.2.1
  refine ⟨h1, h2, h3, h4, h5, fun r hr => ?_⟩
  have ha := List.all_eq_true.mp mat100_checks.2.2.2.2.2 r hr
  dsimp only at ha
  rw [Bool.or_eq_true, beq_iff_eq, beq_iff_eq] at ha
  rcases ha with hp | hz
  · left; rwa [pair_eq_pair8, mulVec8_eq]
  · right
    have hp0 : P3 *ᵥ r = 0 := by rwa [mulVec8_eq]
    refine ⟨hp0, ?_⟩
    simp [hp0, pair]

def repQu  : Vec8 := ![-1, 0, -1, -1, -1, 0, 0, 0]
def repQd  : Vec8 := ![-1, -1, -2, -2, -1, -1, 0, 0]
def repUc  : Vec8 := ![-1, 0, -1, 0, 0, 0, 0, 0]
def repDc  : Vec8 := ![0, 0, 0, 0, 1, 1, 0, 0]
def repLe  : Vec8 := ![1, 1, 2, 3, 3, 2, 1, 0]
def repLnu : Vec8 := ![2, 3, 4, 6, 5, 4, 2, 1]
def repEc  : Vec8 := ![-1, -1, -2, -3, -2, -1, 0, 0]

def E8Q : Mat8Q := E8.map (Int.castRingHom ℚ)
def pairQ (u v : Vec8Q) : ℚ := u ⬝ᵥ (E8Q *ᵥ v)
def toQ (v : Vec8) : Vec8Q := fun k => (v k : ℚ)

def turnOuter (r : Vec8) : Mat8 :=
  let r0 := mulVec8 P3 r
  let r1 := mulVec8 P3 (mulVec8 W74 r)
  let r2 := mulVec8 P3 (mulVec8 W74_2 r)
  Matrix.of fun i j => r0 i * r0 j + r1 i * r1 j + r2 i * r2 j

def universalTurnOuter : Mat8 := ![
  ![6, 3, 9, 9, 9, 6, 0, 0],
  ![3, 6, 9, 9, 9, 3, 0, 0],
  ![9, 9, 18, 18, 18, 9, 0, 0],
  ![9, 9, 18, 18, 18, 9, 0, 0],
  ![9, 9, 18, 18, 18, 9, 0, 0],
  ![6, 3, 9, 9, 9, 6, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0]
]
def universalTurnOuterQ : Mat8Q := universalTurnOuter.map (Int.castRingHom ℚ)

private lemma turnOuter_all_eq :
    turnOuter repQu = universalTurnOuter ∧
    turnOuter repQd = universalTurnOuter ∧
    turnOuter repUc = universalTurnOuter ∧
    turnOuter repDc = universalTurnOuter ∧
    turnOuter repLe = universalTurnOuter ∧
    turnOuter repLnu = universalTurnOuter ∧
    turnOuter repEc = universalTurnOuter := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel⟩

private lemma turned_form_of_turnOuter (r : Vec8) (ht : turnOuter r = universalTurnOuter)
    (c : Vec8Q) :
    let a0 := r
    let a1 := W74 *ᵥ r
    let a2 := W74_2 *ᵥ r
    let f := fun x : Vec8 => pairQ (toQ x) c
    let c0 := (f a0 + f a1 + f a2) / 3
    9 * ((f a0 - c0)^2 + (f a1 - c0)^2 + (f a2 - c0)^2) =
      (E8Q *ᵥ c) ⬝ᵥ (universalTurnOuterQ *ᵥ (E8Q *ᵥ c)) := by
  intro a0 a1 a2 f c0
  have hW3 : W74 * W74_2 = 1 := by
    change W74 * (W74 * W74) = 1
    rw [← mul_assoc]
    calc (W74 * W74) * W74 = W74 ^ 3 := by rw [pow_succ, pow_succ, pow_one]
      _ = 1 := w74_fixed_and_turned_plane.1
  have hp0 : (P3 *ᵥ a0) = (2 : ℤ) • a0 - a1 - a2 := by
    simp [P3, a0, a1, a2, sub_mulVec]
  have hp1 : (P3 *ᵥ a1) = (2 : ℤ) • a1 - a2 - a0 := by
    have ha : W74 *ᵥ a1 = a2 := by dsimp [a1, a2, W74_2]; rw [mulVec_mulVec]
    have hb : W74_2 *ᵥ a1 = a0 := by
      dsimp [a1, a0]; rw [mulVec_mulVec]
      have hcomm : W74_2 * W74 = 1 := by
        change (W74 * W74) * W74 = 1
        calc (W74 * W74) * W74 = W74 ^ 3 := by rw [pow_succ, pow_succ, pow_one]
          _ = 1 := w74_fixed_and_turned_plane.1
      rw [hcomm, one_mulVec]
    simp [P3, sub_mulVec, ha, hb]
  have hp2 : (P3 *ᵥ a2) = (2 : ℤ) • a2 - a0 - a1 := by
    have ha : W74 *ᵥ a2 = a0 := by dsimp [a2, a0]; rw [mulVec_mulVec, hW3, one_mulVec]
    have hb : W74_2 *ᵥ a2 = a1 := by
      dsimp [a2, a1, W74_2]; rw [mulVec_mulVec]
      have h4 : (W74 * W74) * (W74 * W74) = W74 := by
        calc (W74 * W74) * (W74 * W74) = ((W74 * W74) * W74) * W74 := by simp [mul_assoc]
          _ = (W74 ^ 3) * W74 := by rw [pow_succ, pow_succ, pow_one]
          _ = 1 * W74 := by rw [w74_fixed_and_turned_plane.1]
          _ = W74 := one_mul _
      rw [h4]
    simp [P3, sub_mulVec, ha, hb]
  have hlin2 : ∀ x y z : Vec8, pairQ (toQ ((2 : ℤ) • x - y - z)) c = 2 * f x - f y - f z := fun x y z => by
    have hm : toQ ((2 : ℤ) • x - y - z) = (2 : ℚ) • toQ x - toQ y - toQ z := by
      ext k; simp [toQ]
    dsimp [f, pairQ]
    rw [hm]
    simp only [sub_dotProduct, smul_dotProduct, smul_eq_mul]
  have hd0 : 3 * (f a0 - c0) = pairQ (toQ (P3 *ᵥ a0)) c := by rw [hp0, hlin2]; dsimp [c0]; ring
  have hd1 : 3 * (f a1 - c0) = pairQ (toQ (P3 *ᵥ a1)) c := by rw [hp1, hlin2]; dsimp [c0]; ring
  have hd2 : 3 * (f a2 - c0) = pairQ (toQ (P3 *ᵥ a2)) c := by rw [hp2, hlin2]; dsimp [c0]; ring
  have hLHS : 9 * ((f a0 - c0)^2 + (f a1 - c0)^2 + (f a2 - c0)^2) =
      (pairQ (toQ (P3 *ᵥ a0)) c)^2 + (pairQ (toQ (P3 *ᵥ a1)) c)^2 + (pairQ (toQ (P3 *ᵥ a2)) c)^2 := by
    calc 9 * ((f a0 - c0)^2 + (f a1 - c0)^2 + (f a2 - c0)^2)
        = (3 * (f a0 - c0))^2 + (3 * (f a1 - c0))^2 + (3 * (f a2 - c0))^2 := by ring
      _ = _ := by rw [hd0, hd1, hd2]
  rw [hLHS]
  set v : Vec8Q := E8Q *ᵥ c
  set p0 : Vec8 := mulVec8 P3 r
  set p1 : Vec8 := mulVec8 P3 (mulVec8 W74 r)
  set p2 : Vec8 := mulVec8 P3 (mulVec8 W74_2 r)
  have hq0 : pairQ (toQ (P3 *ᵥ a0)) c = ∑ i : Fin 8, (p0 i : ℚ) * v i := by
    simp [pairQ, toQ, p0, a0, mulVec8_eq, dotProduct, v]
  have hq1 : pairQ (toQ (P3 *ᵥ a1)) c = ∑ i : Fin 8, (p1 i : ℚ) * v i := by
    simp [pairQ, toQ, p1, a1, mulVec8_eq, dotProduct, v]
  have hq2 : pairQ (toQ (P3 *ᵥ a2)) c = ∑ i : Fin 8, (p2 i : ℚ) * v i := by
    simp [pairQ, toQ, p2, a2, mulVec8_eq, dotProduct, v]
  rw [hq0, hq1, hq2]
  have hrhs : v ⬝ᵥ (universalTurnOuterQ *ᵥ v) =
      ∑ i : Fin 8, ∑ j : Fin 8, ((universalTurnOuter i j : ℚ)) * v i * v j := by
    simp only [dotProduct, Matrix.mulVec, universalTurnOuterQ, Matrix.map_apply, Int.coe_castRingHom,
               Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hrhs]
  have hcoef : ∀ i j : Fin 8,
      (p0 i : ℚ) * (p0 j : ℚ) + (p1 i : ℚ) * (p1 j : ℚ) + (p2 i : ℚ) * (p2 j : ℚ) =
        (universalTurnOuter i j : ℚ) := fun i j => by
    have hij := congrArg (fun M : Mat8 => (M i j : ℚ)) ht
    simpa [turnOuter, p0, p1, p2] using hij
  calc (∑ i : Fin 8, (p0 i : ℚ) * v i)^2 + (∑ i : Fin 8, (p1 i : ℚ) * v i)^2 + (∑ i : Fin 8, (p2 i : ℚ) * v i)^2
      = ∑ i : Fin 8, ∑ j : Fin 8,
          ((p0 i : ℚ) * (p0 j : ℚ) + (p1 i : ℚ) * (p1 j : ℚ) + (p2 i : ℚ) * (p2 j : ℚ)) * v i * v j := by
        simp only [sq, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        ring
    _ = ∑ i : Fin 8, ∑ j : Fin 8, (universalTurnOuter i j : ℚ) * v i * v j := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hcoef i j]

theorem turned_quadratic_form_kind_independent (c : Vec8Q) :
    let qform := fun r : Vec8 =>
      let f := fun x : Vec8 => pairQ (toQ x) c
      let c0 := (f r + f (W74 *ᵥ r) + f (W74_2 *ᵥ r)) / 3
      9 * ((f r - c0)^2 + (f (W74 *ᵥ r) - c0)^2 + (f (W74_2 *ᵥ r) - c0)^2)
    let univ := (E8Q *ᵥ c) ⬝ᵥ (universalTurnOuterQ *ᵥ (E8Q *ᵥ c))
    qform repQu = univ ∧ qform repQd = univ ∧ qform repUc = univ ∧
    qform repDc = univ ∧ qform repLe = univ ∧ qform repLnu = univ ∧ qform repEc = univ := by
  exact ⟨turned_form_of_turnOuter repQu turnOuter_all_eq.1 c,
         turned_form_of_turnOuter repQd turnOuter_all_eq.2.1 c,
         turned_form_of_turnOuter repUc turnOuter_all_eq.2.2.1 c,
         turned_form_of_turnOuter repDc turnOuter_all_eq.2.2.2.1 c,
         turned_form_of_turnOuter repLe turnOuter_all_eq.2.2.2.2.1 c,
         turned_form_of_turnOuter repLnu turnOuter_all_eq.2.2.2.2.2.1 c,
         turned_form_of_turnOuter repEc turnOuter_all_eq.2.2.2.2.2.2 c⟩

#print axioms w74_fixed_and_turned_plane
#print axioms matter_roots_turned_length_split
#print axioms turned_quadratic_form_kind_independent

end Physics.Particles.OneAmplitudeForAllKinds
