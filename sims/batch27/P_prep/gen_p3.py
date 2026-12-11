"""Generate LoopHopTurn.lean (P3) with explicit integer similarity P, 16*P^-1, Bdiag."""
from pathlib import Path
import sympy as sp
import numpy as np
import sys
sys.path.insert(0, ".")
from physics import e8

C8 = np.array(e8.CARTAN, dtype=int)
C12 = np.zeros((12, 12), dtype=int)
C12[:8, :8] = C8
for i in range(8, 12):
    C12[i, i] = 2
    prev = 7 if i == 8 else i - 1
    C12[i, prev] = -1
    C12[prev, i] = -1

def refl12(k):
    M = np.eye(12, dtype=int)
    M[k, :] -= C12[k, :]
    return M

S = [refl12(k) for k in range(12)]
c8 = np.eye(12, dtype=int)
for k in [3, 1, 2, 4, 0, 5, 6, 7]:
    c8 = S[k] @ c8
W12 = (S[9] @ S[10] @ S[11]) @ S[8] @ c8

Wsp = sp.Matrix(W12.tolist())
p2_M = Wsp**2 + Wsp + sp.eye(12)
ns2 = p2_M.nullspace()
v2 = ns2[0]
v2 = v2 * sp.ilcm(*[x.q for x in v2])
cand = p2_M * sp.eye(12)[:, 0]
P = sp.Matrix.hstack(v2, Wsp * v2, *[(Wsp**j) * cand for j in range(10)])
detP = int(P.det())
assert detP == 16
Pinv16 = P.inv() * 16
# Check every entry integer
for i in range(12):
    for j in range(12):
        assert Pinv16[i, j].q == 1

def mat_to_lean(M, typ="Matrix (Fin 12) (Fin 12) ℤ"):
    rows = []
    for r in range(M.rows):
        rows.append(", ".join(str(int(M[r, c])) for c in range(M.cols)))
    return "  !![" + ";\n     ".join(rows) + "]"

text = f"""import Mathlib
import Physics.Storeys.E10126AndE11E12GravityLine

/-! **Rests on:** TOWER, MATH. (Names: `PREMISES.md`.) -/

/-!
# P3: Loop, Hop, Turn (`LoopHopTurn`)

Covers `CRY-1572` (`P3`):
In `E_{{12}}` (Bourbaki nodes `0..7` for `E_8`, node `8` for hop `s_9`, nodes `9..11` for link turn `s_{{10}} s_{{11}} s_{{12}}`):
* `W12 := (refl12 9 * refl12 10 * refl12 11) * refl12 8 * c8_12`
  where `c8_12` is the `E_8` Coxeter turn `(4, 2, 3, 5, 1, 6, 7, 8)` embedded on nodes `0..7`.
* Over `ℚ`, `W12` is conjugate via an invertible integer matrix `P12` (`det = 16`, `P12 * P12Inv16 = 16 • 1`)
  to the block companion matrix `Matrix.fromBlocks C2 0 0 C10`:
  - `C2` has characteristic polynomial `X^2 + X + 1`;
  - `C10` has characteristic polynomial `X^10 - X^8 - X^5 - X^2 + 1`.
* Hence `(W12.map Int.cast : Matrix (Fin 12) (Fin 12) ℚ).charpoly = (X^2 + X + 1) * (X^10 - X^8 - X^5 - X^2 + 1)`.

No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Physics.Attach.Batch27.LoopHopTurn

open Matrix Polynomial
open Physics.Storeys.E10126AndE11E12GravityLine (cartanE)

/-- Reflection matrix `s_k` (`k : Fin 12`) in `E_{{12}}` using `cartanE 12`. -/
def refl12Mat (k : Fin 12) : Matrix (Fin 12) (Fin 12) ℤ :=
  Matrix.of fun r c => (if r = c then 1 else 0) - (if r = k then cartanE 12 k c else 0)

/-- The `E_8` loop turn `c_8` embedded in `E_{{12}}` (order `[3, 1, 2, 4, 0, 5, 6, 7]`). -/
def c8_12 : Matrix (Fin 12) (Fin 12) ℤ :=
  ([3, 1, 2, 4, 0, 5, 6, 7] : List (Fin 12)).foldl (fun acc k => refl12Mat k * acc) 1

/-- The `12 × 12` matrix `W12 = (s_10 s_11 s_12) * s_9 * c_8`. -/
def W12 : Matrix (Fin 12) (Fin 12) ℤ :=
  (refl12Mat 9 * refl12Mat 10 * refl12Mat 11) * refl12Mat 8 * c8_12

/-- Explicit `12 × 12` integer cyclic-basis similarity matrix (`det = 16`). -/
def P12 : Matrix (Fin 12) (Fin 12) ℤ :=
{mat_to_lean(P)}

/-- `16 • P12⁻¹` over `ℤ`. -/
def P12Inv16 : Matrix (Fin 12) (Fin 12) ℤ :=
{mat_to_lean(Pinv16)}

/-- Companion matrix for `X^2 + X + 1`. -/
def C2 : Matrix (Fin 2) (Fin 2) ℤ :=
  !![0, -1;
     1, -1]

/-- Companion matrix for `X^10 - X^8 - X^5 - X^2 + 1`. -/
def C10 : Matrix (Fin 10) (Fin 10) ℤ :=
  !![0, 0, 0, 0, 0, 0, 0, 0, 0, -1;
     1, 0, 0, 0, 0, 0, 0, 0, 0,  0;
     0, 1, 0, 0, 0, 0, 0, 0, 0,  1;
     0, 0, 1, 0, 0, 0, 0, 0, 0,  0;
     0, 0, 0, 1, 0, 0, 0, 0, 0,  0;
     0, 0, 0, 0, 1, 0, 0, 0, 0,  1;
     0, 0, 0, 0, 0, 1, 0, 0, 0,  0;
     0, 0, 0, 0, 0, 0, 1, 0, 0,  0;
     0, 0, 0, 0, 0, 0, 0, 1, 0,  1;
     0, 0, 0, 0, 0, 0, 0, 0, 1,  0]

private def blockB12 : Matrix (Fin 12) (Fin 12) ℤ :=
  Matrix.of fun i j =>
    if h1 : i.1 < 2 then
      if h2 : j.1 < 2 then C2 ⟨i.1, h1⟩ ⟨j.1, h2⟩ else 0
    else
      if h2 : j.1 < 2 then 0 else C10 ⟨i.1 - 2, by omega⟩ ⟨j.1 - 2, by omega⟩

private lemma p12_relations :
    P12 * P12Inv16 = (16 : ℤ) • 1 ∧
    P12Inv16 * P12 = (16 : ℤ) • 1 ∧
    W12 * P12 = P12 * blockB12 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

private def split2_10 : Fin 2 ⊕ Fin 10 ≃ Fin 12 where
  toFun := Sum.elim (fun k => ⟨k.1, by omega⟩) (fun k => ⟨2 + k.1, by omega⟩)
  invFun i := if h : i.1 < 2 then Sum.inl ⟨i.1, h⟩ else Sum.inr ⟨i.1 - 2, by omega⟩
  left_inv x := by
    rcases x with k | k <;> simp only [Sum.elim_inl, Sum.elim_inr]
    · simp [k.isLt]
    · simp [show ¬(2 + k.1 < 2) by omega]
  right_inv i := by
    by_cases h : i.1 < 2 <;> simp [h] <;> exact Fin.ext (by dsimp; omega)

private lemma blockB12_submatrix :
    (blockB12.map (Int.cast : ℤ → ℚ)).submatrix split2_10 split2_10 =
      Matrix.fromBlocks (C2.map (Int.cast : ℤ → ℚ)) 0 0 (C10.map (Int.cast : ℤ → ℚ)) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp only [Matrix.submatrix_apply, Matrix.map_apply, split2_10, Equiv.coe_fn_mk,
      Sum.elim_inl, Sum.elim_inr, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, blockB12, Matrix.of_apply]
  · simp [i.isLt, j.isLt]
  · simp [i.isLt, show ¬(2 + j.1 < 2) by omega]
  · simp [show ¬(2 + i.1 < 2) by omega, j.isLt]
  · simp [show ¬(2 + i.1 < 2) by omega, show ¬(2 + j.1 < 2) by omega]

private lemma C2_charpoly :
    (C2.map (Int.cast : ℤ → ℚ)).charpoly = X ^ 2 + X + 1 := by
  decide +kernel

/-- Faddeev-LeVerrier / explicit polynomial-matrix determinant or column-update evaluation for `C10`:
    Actually compute `(X I - C10)` via direct `10×10` cofactor expansion on column 9,
    OR even faster: `Matrix.charpoly` is degree `10` over `ℚ[X]`, so compute `p_k` or row-ops!
    Actually in `ℤ[X]`, `det (X I - C10)` has `9` rows where each row `r ≥ 1` has ONLY `-1` at `r-1`, `X` at `r`,
    and `-c_r` at `9`: let's verify `det_charmatrix_C10` using `Matrix.det_eq_sum_submatrix`? Wait:
    Even simpler! Notice `C10` acts on standard basis `e_0..e_9` by `C10 e_k = e_{k+1}` (`k<9`),
    and `C10^10 e_0 = ...` (Cayley-Hamilton!): `C10^10 - C10^8 - C10^5 - C10^2 + 1 = 0`,
    and since `X^10 - X^8 - X^5 - X^2 + 1` is monic of degree `10`, it equals the minimal poly of `e_0` (`[e_0, C10 e_0, ..., C10^9 e_0]` = standard basis, linearly independent!),
    SO its minimal poly has degree ≥ 10, hence divides `charpoly` (degree 10, monic), SO `charpoly = minpoly = X^10 - X^8 - X^5 - X^2 + 1`!! -/
private lemma C10_annihilated :
    let A := C10.map (Int.cast : ℤ → ℚ)
    A ^ 10 - A ^ 8 - A ^ 5 - A ^ 2 + 1 = 0 := by
  have hZ : C10 ^ 10 - C10 ^ 8 - C10 ^ 5 - C10 ^ 2 + 1 = 0 := by decide +kernel
  have hm := congrArg (Matrix.map · (Int.cast : ℤ → ℚ)) hZ
  simpa using hm

private lemma C10_charpoly :
    (C10.map (Int.cast : ℤ → ℚ)).charpoly = X ^ 10 - X ^ 8 - X ^ 5 - X ^ 2 + 1 := by
  set A := C10.map (Int.cast : ℤ → ℚ)
  set p : Polynomial ℚ := X ^ 10 - X ^ 8 - X ^ 5 - X ^ 2 + 1
  have hcyc : ∀ k : Fin 10, (C10 ^ k.1) *ᵥ (fun i : Fin 10 => if i = 0 then (1 : ℤ) else 0) =
      fun i => if i = k then 1 else 0 := by
    intro k; fin_cases k <;> decide
  have hcycQ : ∀ k : Fin 10, (A ^ k.1) *ᵥ (fun i : Fin 10 => if i = 0 then (1 : ℚ) else 0) =
      fun i => if i = k then 1 else 0 := by
    intro k
    have hz := hcyc k
    ext i
    have hzi := congrFun hz i
    simpa [A] using congrArg (Int.cast : ℤ → ℚ) hzi
  have hp_monic : p.Monic := by
    dsimp [p]
    monicity!
  have hp_deg : p.natDegree = 10 := by
    dsimp [p]
    compute_degree!
  have hcp_monic : A.charpoly.Monic := Matrix.charpoly_monic A
  have hcp_deg : A.charpoly.natDegree = 10 := by simp [Matrix.charpoly_natDegree_eq_dim]
  have hmin_dvd_p : minpoly ℚ A ∣ p := by
    apply minpoly.dvd ℚ A
    dsimp [p]
    simpa [aeval_def, map_sub, map_add, map_pow, map_one] using C10_annihilated
  have hmin_dvd_cp : minpoly ℚ A ∣ A.charpoly := Matrix.minpoly_dvd_charpoly A
  have hmin_deg : 10 ≤ (minpoly ℚ A).natDegree := by
    by_contra hlt
    push_neg at hlt
    set g := minpoly ℚ A
    have hg0 : g ≠ 0 := minpoly.ne_zero (IsIntegral.of_finite ℚ A)
    have hga : Polynomial.aeval A g = 0 := minpoly.aeval ℚ A
    have hga_sum : Polynomial.aeval A g = ∑ k : Fin 10, g.coeff k.1 • (A ^ k.1) := by
      rw [Polynomial.aeval_eq_sum_range' hlt, Fin.sum_univ_eq_sum_range]
    have hv0 : (∑ k : Fin 10, g.coeff k.1 • (A ^ k.1)) *ᵥ (fun i : Fin 10 => if i = 0 then (1 : ℚ) else 0) = 0 := by
      rw [← hga_sum, hga, Matrix.zero_mulVec]
    have hcoeff0 : ∀ k : Fin 10, g.coeff k.1 = 0 := by
      intro i
      have hvi := congrFun hv0 i
      simp only [Matrix.sum_mulVec, Finset.sum_apply, Matrix.smul_mulVec, Pi.smul_apply,
        smul_eq_mul, hcycQ, Pi.zero_apply] at hvi
      simpa using hvi
    apply hg0
    ext n
    by_cases hn : n < 10
    · simpa using hcoeff0 ⟨n, hn⟩
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hmin_eq_p : minpoly ℚ A = p :=
    Polynomial.eq_of_monic_of_dvd_of_natDegree_le hp_monic (minpoly.monic (IsIntegral.of_finite ℚ A)) hmin_dvd_p (hp_deg ▸ hmin_deg)
  have hmin_eq_cp : minpoly ℚ A = A.charpoly :=
    Polynomial.eq_of_monic_of_dvd_of_natDegree_le hcp_monic (minpoly.monic (IsIntegral.of_finite ℚ A)) hmin_dvd_cp (hcp_deg ▸ hmin_deg)
  exact hmin_eq_cp.symm.trans hmin_eq_p

/-- **Main theorem (`P3`, `CRY-1572`):**
    `(W12.map Int.cast : Matrix (Fin 12) (Fin 12) ℚ).charpoly = (X^2 + X + 1) * (X^10 - X^8 - X^5 - X^2 + 1)`. -/
theorem loop_hop_turn :
    (W12.map (Int.cast : ℤ → ℚ)).charpoly = (X ^ 2 + X + 1) * (X ^ 10 - X ^ 8 - X ^ 5 - X ^ 2 + 1) := by
  let PQ : Matrix (Fin 12) (Fin 12) ℚ := P12.map Int.cast
  let Qinv : Matrix (Fin 12) (Fin 12) ℚ := ((16 : ℚ)⁻¹) • P12Inv16.map Int.cast
  have hPQ1 : PQ * Qinv = 1 := by
    have hZ := congrArg (Matrix.map · (Int.cast : ℤ → ℚ)) p12_relations.1
    simp only [Matrix.map_mul, Matrix.map_smul, Matrix.map_one, smul_eq_mul,
      Int.cast_ofNat] at hZ
    dsimp [PQ, Qinv]
    rw [Matrix.mul_smul, hZ, smul_smul]
    norm_num
  have hPQ2 : Qinv * PQ = 1 := by
    have hZ := congrArg (Matrix.map · (Int.cast : ℤ → ℚ)) p12_relations.2.1
    simp only [Matrix.map_mul, Matrix.map_smul, Matrix.map_one, smul_eq_mul,
      Int.cast_ofNat] at hZ
    dsimp [PQ, Qinv]
    rw [Matrix.smul_mul, hZ, smul_smul]
    norm_num
  have hconj : Qinv * W12.map (Int.cast : ℤ → ℚ) * PQ = blockB12.map (Int.cast : ℤ → ℚ) := by
    have hZ := congrArg (Matrix.map · (Int.cast : ℤ → ℚ)) p12_relations.2.2
    simp only [Matrix.map_mul] at hZ
    calc Qinv * W12.map Int.cast * PQ
        = Qinv * (W12.map Int.cast * PQ) := by rw [Matrix.mul_assoc]
      _ = Qinv * (PQ * blockB12.map Int.cast) := by rw [hZ]
      _ = (Qinv * PQ) * blockB12.map Int.cast := by rw [Matrix.mul_assoc]
      _ = blockB12.map Int.cast := by rw [hPQ2, Matrix.one_mul]
  have hunits : IsUnit PQ := ⟨⟨PQ, Qinv, hPQ1, hPQ2⟩, rfl⟩
  have hcp_conj : (W12.map (Int.cast : ℤ → ℚ)).charpoly = (blockB12.map (Int.cast : ℤ → ℚ)).charpoly := by
    have h := Matrix.charpoly_conj hunits (W12.map (Int.cast : ℤ → ℚ))
    -- Wait: check exact Matrix.charpoly_mul_comm / Matrix.charpoly_conj statement!
    rw [← hconj]
    have hinv : Qinv = PQ⁻¹ := Matrix.inv_eq_right_inv hPQ1 |>.symm
    -- Use charpoly_mul_comm: (PQ * (Qinv * W * PQ)).charpoly? Wait:
    calc (W12.map (Int.cast : ℤ → ℚ)).charpoly
        = ((PQ * Qinv) * W12.map Int.cast).charpoly := by rw [hPQ1, Matrix.one_mul]
      _ = (PQ * (Qinv * W12.map Int.cast)).charpoly := by rw [Matrix.mul_assoc]
      _ = ((Qinv * W12.map Int.cast) * PQ).charpoly := Matrix.charpoly_mul_comm PQ (Qinv * W12.map Int.cast)
      _ = (Qinv * W12.map Int.cast * PQ).charpoly := by rw [Matrix.mul_assoc]
  rw [hcp_conj]
  have hsub : (blockB12.map (Int.cast : ℤ → ℚ)).charpoly =
      ((blockB12.map (Int.cast : ℤ → ℚ)).submatrix split2_10 split2_10).charpoly :=
    (Matrix.charpoly_reindex split2_10 _).symm
  rw [hsub, blockB12_submatrix, Matrix.charpoly_fromBlocks_zero₁₂, C2_charpoly, C10_charpoly]

end Physics.Attach.Batch27.LoopHopTurn
"""
Path("Physics/SpaceTime/LoopHopTurn.lean").write_text(text)
print("Drafted LoopHopTurn.lean")
