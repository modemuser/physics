import Mathlib
import Physics.Particles.ThreeAndFamilies
import Physics.Tick.TickIsThreeClocks

/-!
# The eight cuts of E8 from the affine diagram

**Records:** CRY-1074
**Shows:**
- `S_gram_eq`: for `k = 0..8`, `Smat k * E8 * (Smat k)ᵀ = cartanTarget k`, matching `E8, D8, A8, A7+A1, A5+A2+A1, A4+A4, D5+A3, E6+A2, E7+A1`.
- `S_abs_det_eq_mark`: for `k = 0..8`, `|(Smat k).det| = mark k` (`1, 2, 3, 4, 6, 5, 4, 3, 2`).
- `S_adjT_mul`, `S_rat_inv`: `adjT k * (Smat k)ᵀ = mark k • 1`, and over `ℚ`, `((mark k : ℚ)⁻¹ • (adjT k).map (Int.castRingHom ℚ)) * ((Smat k).map (Int.castRingHom ℚ))ᵀ = 1`, so `r ∈ span_ℤ(rows (Smat k))` iff every entry of `adjT k *ᵥ r` is divisible by `mark k`.
- `cut_root_counts`: the number of roots `r ∈ rl` lying in `span_ℤ(rows (Smat k))` is `240, 112, 72, 58, 38, 40, 52, 78, 128` for `k = 0..8`.
- `cut_root_count_sums`: these counts equal the sums of root counts of the Dynkin components (`240, 112, 72, 56+2, 30+6+2, 20+20, 40+12, 72+6, 126+2`).
**Does not show:**
- `E8Storeys.E8`, `ThreeAndFamilies.rl` (`240` E8 roots), `TickIsThreeClocks.theta`.
- Transcribed cut matrices `Smat k`, target Cartan matrices `cartanTarget k`, and scaled inverse transposes `adjT k` from `sims/run1851/run.py` (via `sims/earlier stage/DataDump/dump.py`); Lean checks them directly, not trusting Python.
- Neutral frame (E8 lattice only; no particle labels, no reflection order dependence).
- Orbit counts of copies in E8 (`1, 135, 960, 4320, 40320, 12096, 7560, 1120, 120`; computed by W(E8)-BFS in `sims/run1851/run.py`, `RES["cuts"]`).
**Rests on:** none (mathematics only)
-/

namespace Physics.Tick.TheEightCuts

set_option maxHeartbeats 2000000

open Matrix Physics.E8.Storeys
open Physics.Particles.ThreeAndFamilies (rl)

def mark : Fin 9 → ℤ := ![1, 2, 3, 4, 6, 5, 4, 3, 2]

def Smat : Fin 9 → Matrix (Fin 8) (Fin 8) ℤ
  | 0 =>
  !![1, 0, 0, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 1]
  | 1 =>
  !![-2, -3, -4, -6, -5, -4, -3, -2;
     0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 1]
  | 2 =>
  !![-2, -3, -4, -6, -5, -4, -3, -2;
     1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 1]
  | 3 =>
  !![-2, -3, -4, -6, -5, -4, -3, -2;
     1, 0, 0, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 1]
  | 4 =>
  !![-2, -3, -4, -6, -5, -4, -3, -2;
     1, 0, 0, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 1]
  | 5 =>
  !![-2, -3, -4, -6, -5, -4, -3, -2;
     1, 0, 0, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 1]
  | 6 =>
  !![-2, -3, -4, -6, -5, -4, -3, -2;
     1, 0, 0, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 1]
  | 7 =>
  !![-2, -3, -4, -6, -5, -4, -3, -2;
     1, 0, 0, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1]
  | 8 =>
  !![-2, -3, -4, -6, -5, -4, -3, -2;
     1, 0, 0, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0]

def adjT : Fin 9 → Matrix (Fin 8) (Fin 8) ℤ
  | 0 =>
  !![1, 0, 0, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 1]
  | 1 =>
  !![-1, 0, 0, 0, 0, 0, 0, 0;
     -3, 2, 0, 0, 0, 0, 0, 0;
     -4, 0, 2, 0, 0, 0, 0, 0;
     -6, 0, 0, 2, 0, 0, 0, 0;
     -5, 0, 0, 0, 2, 0, 0, 0;
     -4, 0, 0, 0, 0, 2, 0, 0;
     -3, 0, 0, 0, 0, 0, 2, 0;
     -2, 0, 0, 0, 0, 0, 0, 2]
  | 2 =>
  !![0, -1, 0, 0, 0, 0, 0, 0;
     3, -2, 0, 0, 0, 0, 0, 0;
     0, -4, 3, 0, 0, 0, 0, 0;
     0, -6, 0, 3, 0, 0, 0, 0;
     0, -5, 0, 0, 3, 0, 0, 0;
     0, -4, 0, 0, 0, 3, 0, 0;
     0, -3, 0, 0, 0, 0, 3, 0;
     0, -2, 0, 0, 0, 0, 0, 3]
  | 3 =>
  !![0, 0, -1, 0, 0, 0, 0, 0;
     4, 0, -2, 0, 0, 0, 0, 0;
     0, 4, -3, 0, 0, 0, 0, 0;
     0, 0, -6, 4, 0, 0, 0, 0;
     0, 0, -5, 0, 4, 0, 0, 0;
     0, 0, -4, 0, 0, 4, 0, 0;
     0, 0, -3, 0, 0, 0, 4, 0;
     0, 0, -2, 0, 0, 0, 0, 4]
  | 4 =>
  !![0, 0, 0, -1, 0, 0, 0, 0;
     6, 0, 0, -2, 0, 0, 0, 0;
     0, 6, 0, -3, 0, 0, 0, 0;
     0, 0, 6, -4, 0, 0, 0, 0;
     0, 0, 0, -5, 6, 0, 0, 0;
     0, 0, 0, -4, 0, 6, 0, 0;
     0, 0, 0, -3, 0, 0, 6, 0;
     0, 0, 0, -2, 0, 0, 0, 6]
  | 5 =>
  !![0, 0, 0, 0, -1, 0, 0, 0;
     5, 0, 0, 0, -2, 0, 0, 0;
     0, 5, 0, 0, -3, 0, 0, 0;
     0, 0, 5, 0, -4, 0, 0, 0;
     0, 0, 0, 5, -6, 0, 0, 0;
     0, 0, 0, 0, -4, 5, 0, 0;
     0, 0, 0, 0, -3, 0, 5, 0;
     0, 0, 0, 0, -2, 0, 0, 5]
  | 6 =>
  !![0, 0, 0, 0, 0, -1, 0, 0;
     4, 0, 0, 0, 0, -2, 0, 0;
     0, 4, 0, 0, 0, -3, 0, 0;
     0, 0, 4, 0, 0, -4, 0, 0;
     0, 0, 0, 4, 0, -6, 0, 0;
     0, 0, 0, 0, 4, -5, 0, 0;
     0, 0, 0, 0, 0, -3, 4, 0;
     0, 0, 0, 0, 0, -2, 0, 4]
  | 7 =>
  !![0, 0, 0, 0, 0, 0, -1, 0;
     3, 0, 0, 0, 0, 0, -2, 0;
     0, 3, 0, 0, 0, 0, -3, 0;
     0, 0, 3, 0, 0, 0, -4, 0;
     0, 0, 0, 3, 0, 0, -6, 0;
     0, 0, 0, 0, 3, 0, -5, 0;
     0, 0, 0, 0, 0, 3, -4, 0;
     0, 0, 0, 0, 0, 0, -2, 3]
  | 8 =>
  !![0, 0, 0, 0, 0, 0, 0, -1;
     2, 0, 0, 0, 0, 0, 0, -2;
     0, 2, 0, 0, 0, 0, 0, -3;
     0, 0, 2, 0, 0, 0, 0, -4;
     0, 0, 0, 2, 0, 0, 0, -6;
     0, 0, 0, 0, 2, 0, 0, -5;
     0, 0, 0, 0, 0, 2, 0, -4;
     0, 0, 0, 0, 0, 0, 2, -3]

def cartanTarget : Fin 9 → Matrix (Fin 8) (Fin 8) ℤ
  | 0 =>
  !![2, 0, -1, 0, 0, 0, 0, 0;
     0, 2, 0, -1, 0, 0, 0, 0;
     -1, 0, 2, -1, 0, 0, 0, 0;
     0, -1, -1, 2, -1, 0, 0, 0;
     0, 0, 0, -1, 2, -1, 0, 0;
     0, 0, 0, 0, -1, 2, -1, 0;
     0, 0, 0, 0, 0, -1, 2, -1;
     0, 0, 0, 0, 0, 0, -1, 2]
  | 1 =>
  !![2, 0, 0, 0, 0, 0, 0, -1;
     0, 2, 0, -1, 0, 0, 0, 0;
     0, 0, 2, -1, 0, 0, 0, 0;
     0, -1, -1, 2, -1, 0, 0, 0;
     0, 0, 0, -1, 2, -1, 0, 0;
     0, 0, 0, 0, -1, 2, -1, 0;
     0, 0, 0, 0, 0, -1, 2, -1;
     -1, 0, 0, 0, 0, 0, -1, 2]
  | 2 =>
  !![2, 0, 0, 0, 0, 0, 0, -1;
     0, 2, -1, 0, 0, 0, 0, 0;
     0, -1, 2, -1, 0, 0, 0, 0;
     0, 0, -1, 2, -1, 0, 0, 0;
     0, 0, 0, -1, 2, -1, 0, 0;
     0, 0, 0, 0, -1, 2, -1, 0;
     0, 0, 0, 0, 0, -1, 2, -1;
     -1, 0, 0, 0, 0, 0, -1, 2]
  | 3 =>
  !![2, 0, 0, 0, 0, 0, 0, -1;
     0, 2, 0, 0, 0, 0, 0, 0;
     0, 0, 2, -1, 0, 0, 0, 0;
     0, 0, -1, 2, -1, 0, 0, 0;
     0, 0, 0, -1, 2, -1, 0, 0;
     0, 0, 0, 0, -1, 2, -1, 0;
     0, 0, 0, 0, 0, -1, 2, -1;
     -1, 0, 0, 0, 0, 0, -1, 2]
  | 4 =>
  !![2, 0, 0, 0, 0, 0, 0, -1;
     0, 2, 0, -1, 0, 0, 0, 0;
     0, 0, 2, 0, 0, 0, 0, 0;
     0, -1, 0, 2, 0, 0, 0, 0;
     0, 0, 0, 0, 2, -1, 0, 0;
     0, 0, 0, 0, -1, 2, -1, 0;
     0, 0, 0, 0, 0, -1, 2, -1;
     -1, 0, 0, 0, 0, 0, -1, 2]
  | 5 =>
  !![2, 0, 0, 0, 0, 0, 0, -1;
     0, 2, 0, -1, 0, 0, 0, 0;
     0, 0, 2, 0, -1, 0, 0, 0;
     0, -1, 0, 2, -1, 0, 0, 0;
     0, 0, -1, -1, 2, 0, 0, 0;
     0, 0, 0, 0, 0, 2, -1, 0;
     0, 0, 0, 0, 0, -1, 2, -1;
     -1, 0, 0, 0, 0, 0, -1, 2]
  | 6 =>
  !![2, 0, 0, 0, 0, 0, 0, -1;
     0, 2, 0, -1, 0, 0, 0, 0;
     0, 0, 2, 0, -1, 0, 0, 0;
     0, -1, 0, 2, -1, 0, 0, 0;
     0, 0, -1, -1, 2, -1, 0, 0;
     0, 0, 0, 0, -1, 2, 0, 0;
     0, 0, 0, 0, 0, 0, 2, -1;
     -1, 0, 0, 0, 0, 0, -1, 2]
  | 7 =>
  !![2, 0, 0, 0, 0, 0, 0, -1;
     0, 2, 0, -1, 0, 0, 0, 0;
     0, 0, 2, 0, -1, 0, 0, 0;
     0, -1, 0, 2, -1, 0, 0, 0;
     0, 0, -1, -1, 2, -1, 0, 0;
     0, 0, 0, 0, -1, 2, -1, 0;
     0, 0, 0, 0, 0, -1, 2, 0;
     -1, 0, 0, 0, 0, 0, 0, 2]
  | 8 =>
  !![2, 0, 0, 0, 0, 0, 0, 0;
     0, 2, 0, -1, 0, 0, 0, 0;
     0, 0, 2, 0, -1, 0, 0, 0;
     0, -1, 0, 2, -1, 0, 0, 0;
     0, 0, -1, -1, 2, -1, 0, 0;
     0, 0, 0, 0, -1, 2, -1, 0;
     0, 0, 0, 0, 0, -1, 2, -1;
     0, 0, 0, 0, 0, 0, -1, 2]

theorem S_gram_eq (k : Fin 9) : Smat k * E8 * (Smat k)ᵀ = cartanTarget k := by
  fin_cases k <;> decide +kernel

theorem S_adjT_mul (k : Fin 9) : adjT k * (Smat k)ᵀ = mark k • (1 : Matrix (Fin 8) (Fin 8) ℤ) := by
  fin_cases k <;> decide +kernel

theorem S_rat_inv (k : Fin 9) :
    ((mark k : ℚ)⁻¹ • (adjT k).map (Int.castRingHom ℚ)) * ((Smat k).map (Int.castRingHom ℚ))ᵀ = 1 := by
  fin_cases k <;> decide +kernel

private def th : Fin 8 → ℤ := ![2, 3, 4, 6, 5, 4, 3, 2]

private def Lfac (r : Fin 8) : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of fun i j => if i = j then 1 else if i = r ∧ j < r then -th j else 0

private def Ufac (r : Fin 8) : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of fun i j => if i = j then (if i = r then -th r else 1) else if i = r ∧ r < j then -th j else 0

private def permList : Fin 8 → List (Fin 8 × Fin 8)
  | 0 => []
  | 1 => [(0, 1)]
  | 2 => [(0, 1), (1, 2)]
  | 3 => [(0, 1), (1, 2), (2, 3)]
  | 4 => [(0, 1), (1, 2), (2, 3), (3, 4)]
  | 5 => [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5)]
  | 6 => [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6)]
  | 7 => [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7)]

private def rowPerm (r : Fin 8) : Equiv.Perm (Fin 8) :=
  (permList r).foldl (fun p ab => p * Equiv.swap ab.1 ab.2) 1

private lemma Lfac_det (r : Fin 8) : (Lfac r).det = 1 := by
  have htri : (Lfac r).IsLowerTriangular := by
    intro i j hij
    have hlt : i.1 < j.1 := hij
    simp only [Lfac, Matrix.of_apply]
    split_ifs <;> simp_all [Fin.ext_iff] <;> omega
  rw [Matrix.det_of_isLowerTriangular (Lfac r) htri]
  simp [Lfac]

private lemma Ufac_det (r : Fin 8) : (Ufac r).det = -th r := by
  have htri : (Ufac r).IsUpperTriangular := by
    intro i j hij
    have hgt : j.1 < i.1 := hij
    simp only [Ufac, Matrix.of_apply]
    split_ifs <;> simp_all [Fin.ext_iff] <;> omega
  rw [Matrix.det_of_isUpperTriangular htri]
  rw [Finset.prod_eq_single r]
  · simp [Ufac]
  · intro i _ hi; simp [Ufac, hi]
  · intro hr; exact (hr (Finset.mem_univ r)).elim

private lemma S_submatrix_eq (r : Fin 8) :
    (Smat ⟨r.1 + 1, by omega⟩).submatrix (rowPerm r) id = Lfac r * Ufac r := by
  fin_cases r <;> decide +kernel

private lemma S_abs_det_succ (r : Fin 8) :
    |(Smat ⟨r.1 + 1, by omega⟩).det| = mark ⟨r.1 + 1, by omega⟩ := by
  have hsub := S_submatrix_eq r
  have hdet : ((Smat ⟨r.1 + 1, by omega⟩).submatrix (rowPerm r) id).det =
      (Equiv.Perm.sign (rowPerm r) : ℤ) * (Smat ⟨r.1 + 1, by omega⟩).det := by
    simpa using Matrix.det_permute (rowPerm r) (Smat ⟨r.1 + 1, by omega⟩)
  rw [hsub, Matrix.det_mul, Lfac_det, Ufac_det, one_mul] at hdet
  have hth : th r = mark ⟨r.1 + 1, by omega⟩ := by fin_cases r <;> decide
  have hm : 0 ≤ mark ⟨r.1 + 1, by omega⟩ := by fin_cases r <;> decide
  rcases Int.units_eq_one_or (Equiv.Perm.sign (rowPerm r)) with hs | hs
  · rw [hs, Units.val_one, one_mul] at hdet
    rw [← hdet, abs_neg, abs_of_nonneg (hth ▸ hm), hth]
  · rw [hs, Units.val_neg, Units.val_one, neg_one_mul] at hdet
    have hdet' : (Smat ⟨r.1 + 1, by omega⟩).det = th r := by linarith
    rw [hdet', abs_of_nonneg (hth ▸ hm), hth]

theorem S_abs_det_eq_mark (k : Fin 9) : |(Smat k).det| = mark k := by
  fin_cases k
  · have h0 : Smat 0 = 1 := by decide
    change |(Smat 0).det| = mark 0
    rw [h0, Matrix.det_one]; decide
  · exact S_abs_det_succ 0
  · exact S_abs_det_succ 1
  · exact S_abs_det_succ 2
  · exact S_abs_det_succ 3
  · exact S_abs_det_succ 4
  · exact S_abs_det_succ 5
  · exact S_abs_det_succ 6
  · exact S_abs_det_succ 7

def inCutSpan (k : Fin 9) (r : Fin 8 → ℤ) : Bool :=
  let v := adjT k *ᵥ r
  let m := mark k
  Fin.foldl 8 (fun acc i => acc && (v i % m == 0)) true

def expectedCount : Fin 9 → Nat := ![240, 112, 72, 58, 38, 40, 52, 78, 128]

theorem cut_root_counts (k : Fin 9) :
    (rl.filter (inCutSpan k)).length = expectedCount k := by
  fin_cases k <;> decide +kernel

theorem cut_root_count_sums :
    expectedCount 0 = 240 ∧
    expectedCount 1 = 112 ∧
    expectedCount 2 = 72 ∧
    expectedCount 3 = 56 + 2 ∧
    expectedCount 4 = 30 + 6 + 2 ∧
    expectedCount 5 = 20 + 20 ∧
    expectedCount 6 = 40 + 12 ∧
    expectedCount 7 = 72 + 6 ∧
    expectedCount 8 = 126 + 2 := by
  decide

#print axioms S_gram_eq
#print axioms S_adjT_mul
#print axioms S_rat_inv
#print axioms S_abs_det_eq_mark
#print axioms cut_root_counts
#print axioms cut_root_count_sums

end Physics.Tick.TheEightCuts