import Mathlib
import Mathlib.Algebra.MvPolynomial.Equiv
import Physics.E8.Basic

/-!
# The detuned coin dispersion

**Records:** CRY-1101
**Shows:**
- `det_smul_one_add_replicateCol_mul_replicateRow`: universal `8 × 8` rank-1 perturbation formula `det (a • 1 + col w * row v) = a ^ 7 * (a + v ⬝ᵥ w)` over any commutative ring.
- `det_rev_diag_add_X`: `det (X • 1 + (Rev * D).map C) = (X ^ 2 - 1) ^ 4` via `Fin 2 × Fin 4` block-diagonalisation.
- `detunedCoin_charpoly_poly`: `det (X • 1 - (Rev * D * C_chi).map C) = (X ^ 2 - 1) ^ 3 * (X ^ 2 - C ((c - 1) * G) * X - C c)` over `Polynomial R` (proved by multiplying by `(X • 1 + (Rev * D).map C)` and cancelling the monic factor `(X ^ 2 - 1) ^ 4`).
- `detunedCoin_det`: specialization to any `t : R`, `det (t • 1 - Rev * D * C_chi) = (t ^ 2 - 1) ^ 3 * (t ^ 2 - (c - 1) * G * t - c)`.
- `detunedCoin_det_grover_and_free`: corollaries at `c = -1` (`(t^2 - 1)^3 * (t^2 + 2 * G * t + 1)`) and `c = 1` (`(t^2 - 1)^4`).
**Does not show:**
- Any commutative ring `R`, `inv8 c t : R` (`8 * inv8 = 1`), and `z zInv : Fin 4 → R` (`∀ j, z j * zInv j = 1`).
- The 8-link forward-and-back reversal `Rev`, diagonal hop matrix `D = diag(z_0..z_3, zInv_0..zInv_3)`, detuned coin `C_chi = 1 + ((c - 1) / 8) • J_8`, and spatial average `G = (1/8) ∑ j, (z_j + zInv_j)`.
- Explicit real/complex root extraction or numerical group velocities (which follow from solving the quadratic factor).
**Rests on:** none (mathematics only)
-/

namespace Physics.SpaceTime.TheDetunedCoinDispersion

open Matrix Polynomial

section UniversalRank1

private lemma repCol_mul_repRow {α : Type*} [CommSemiring α] (w v : Fin 8 → α) (i j : Fin 8) :
    (replicateCol Unit w * replicateRow Unit v) i j = w i * v j := by
  simp [Matrix.mul_apply, Matrix.replicateCol_apply, Matrix.replicateRow_apply]

private lemma mat_smul_add_rank1_factor {K : Type*} [Field K] (a : K) (ha : a ≠ 0)
    (w v : Fin 8 → K) :
    a • (1 : Matrix (Fin 8) (Fin 8) K) + replicateCol Unit w * replicateRow Unit v =
      (a • (1 : Matrix (Fin 8) (Fin 8) K)) *
        (1 + replicateCol Unit (fun i => a⁻¹ * w i) * replicateRow Unit v) := by
  ext i j
  have h1 := repCol_mul_repRow w v i j
  have h2 := repCol_mul_repRow (fun k => a⁻¹ * w k) v i j
  have h3 : ∀ M : Matrix (Fin 8) (Fin 8) K,
      ((a • (1 : Matrix (Fin 8) (Fin 8) K)) * M) i j = a * M i j := by
    intro M
    simp [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, h1, h3,
    Matrix.add_apply, Matrix.one_apply, h2]
  have hinv : a * (a⁻¹ * w i * v j) = w i * v j := by
    calc a * (a⁻¹ * w i * v j) = (a * a⁻¹) * (w i * v j) := by ring
      _ = 1 * (w i * v j) := by rw [mul_inv_cancel₀ ha]
      _ = w i * v j := one_mul _
  split_ifs
  · rw [mul_add, mul_one, hinv]
  · rw [mul_add, mul_zero, zero_add, hinv, zero_add]

theorem det_smul_one_add_replicateCol_mul_replicateRow {S : Type*} [CommRing S]
    (a : S) (w v : Fin 8 → S) :
    (a • (1 : Matrix (Fin 8) (Fin 8) S) + replicateCol Unit w * replicateRow Unit v).det =
      a ^ 7 * (a + v ⬝ᵥ w) := by
  let A := MvPolynomial (Fin 17) ℤ
  let K := FractionRing A
  let xA : Fin 17 → A := fun k => MvPolynomial.X k
  let aA : A := xA 0
  let wA : Fin 8 → A := fun i => xA ⟨1 + i.1, by omega⟩
  let vA : Fin 8 → A := fun i => xA ⟨9 + i.1, by omega⟩
  let aK : K := algebraMap A K aA
  let wK : Fin 8 → K := fun i => algebraMap A K (wA i)
  let vK : Fin 8 → K := fun i => algebraMap A K (vA i)
  have ha0 : aK ≠ 0 := by
    intro h
    have h0 : aA = 0 := IsFractionRing.injective A K (by simpa [aK] using h)
    have hev1 : MvPolynomial.eval (fun _ => (1 : ℤ)) aA = 0 := by rw [h0]; simp
    simp [aA, xA] at hev1
  have hK :
      (aK • (1 : Matrix (Fin 8) (Fin 8) K) + replicateCol Unit wK * replicateRow Unit vK).det =
        aK ^ 7 * (aK + vK ⬝ᵥ wK) := by
    rw [mat_smul_add_rank1_factor aK ha0 wK vK, Matrix.det_mul, Matrix.det_smul,
      Fintype.card_fin, Matrix.det_one, mul_one, Matrix.det_one_add_replicateCol_mul_replicateRow]
    have hdot : vK ⬝ᵥ (fun i => aK⁻¹ * wK i) = aK⁻¹ * (vK ⬝ᵥ wK) := by
      calc vK ⬝ᵥ (fun i => aK⁻¹ * wK i)
          = ∑ i : Fin 8, aK⁻¹ * (vK i * wK i) := by
            refine Finset.sum_congr rfl fun i _ => ?_; ring
        _ = aK⁻¹ * (vK ⬝ᵥ wK) := by rw [← Finset.mul_sum]; rfl
    rw [hdot]
    calc aK ^ 8 * (1 + aK⁻¹ * (vK ⬝ᵥ wK))
        = aK ^ 8 + aK ^ 7 * ((aK * aK⁻¹) * (vK ⬝ᵥ wK)) := by ring
      _ = aK ^ 8 + aK ^ 7 * (vK ⬝ᵥ wK) := by rw [mul_inv_cancel₀ ha0, one_mul]
      _ = aK ^ 7 * (aK + vK ⬝ᵥ wK) := by ring
  have hA :
      (aA • (1 : Matrix (Fin 8) (Fin 8) A) + replicateCol Unit wA * replicateRow Unit vA).det =
        aA ^ 7 * (aA + vA ⬝ᵥ wA) := by
    apply IsFractionRing.injective A K
    have hm :
        (algebraMap A K).mapMatrix
            (aA • (1 : Matrix (Fin 8) (Fin 8) A) + replicateCol Unit wA * replicateRow Unit vA) =
          aK • (1 : Matrix (Fin 8) (Fin 8) K) + replicateCol Unit wK * replicateRow Unit vK := by
      ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul, Matrix.one_apply, repCol_mul_repRow, map_add, map_mul]
      split_ifs <;> simp [aK, wK, vK]
    have hmap := (algebraMap A K).map_det
      (aA • (1 : Matrix (Fin 8) (Fin 8) A) + replicateCol Unit wA * replicateRow Unit vA)
    rw [hm, hK] at hmap
    have hrhs :
        (algebraMap A K) (aA ^ 7 * (aA + vA ⬝ᵥ wA)) = aK ^ 7 * (aK + vK ⬝ᵥ wK) := by
      simp only [map_mul, map_pow, map_add, dotProduct, map_sum]
      rfl
    exact hmap.trans hrhs.symm
  let φ : Fin 17 → S := fun k =>
    if hk0 : k.1 = 0 then a
    else if hk9 : k.1 < 9 then w ⟨k.1 - 1, by omega⟩
    else v ⟨k.1 - 9, by omega⟩
  let evS : A →+* S := MvPolynomial.eval₂Hom (Int.castRingHom S) φ
  have hφa : evS aA = a := by
    change MvPolynomial.eval₂ (Int.castRingHom S) φ (MvPolynomial.X 0) = a
    rw [MvPolynomial.eval₂_X]
    simp [φ]
  have hφw : ∀ i : Fin 8, evS (wA i) = w i := by
    intro i
    change MvPolynomial.eval₂ (Int.castRingHom S) φ (MvPolynomial.X ⟨1 + i.1, by omega⟩) = w i
    rw [MvPolynomial.eval₂_X]
    simp only [φ]
    split_ifs with h0 h9
    · omega
    · congr 1; exact Fin.ext (Nat.add_sub_cancel_left 1 i.1)
    · omega
  have hφv : ∀ i : Fin 8, evS (vA i) = v i := by
    intro i
    change MvPolynomial.eval₂ (Int.castRingHom S) φ (MvPolynomial.X ⟨9 + i.1, by omega⟩) = v i
    rw [MvPolynomial.eval₂_X]
    simp [φ]
  have hmatS :
      evS.mapMatrix
          (aA • (1 : Matrix (Fin 8) (Fin 8) A) + replicateCol Unit wA * replicateRow Unit vA) =
        a • (1 : Matrix (Fin 8) (Fin 8) S) + replicateCol Unit w * replicateRow Unit v := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.one_apply, repCol_mul_repRow, map_add, map_mul]
    split_ifs <;> simp [hφa, hφw, hφv]
  have hev := evS.map_det
    (aA • (1 : Matrix (Fin 8) (Fin 8) A) + replicateCol Unit wA * replicateRow Unit vA)
  rw [hmatS, hA] at hev
  have hrhsS :
      evS (aA ^ 7 * (aA + vA ⬝ᵥ wA)) = a ^ 7 * (a + v ⬝ᵥ w) := by
    simp only [map_mul, map_pow, map_add, dotProduct, map_sum, hφa, hφw, hφv]
  exact hev.symm.trans hrhsS

end UniversalRank1

section DetunedWalk

variable {R : Type*} [CommRing R]

def revIdx (i : Fin 8) : Fin 8 := ⟨(i.1 + 4) % 8, Nat.mod_lt _ (by omega)⟩

def revMat (R : Type*) [CommRing R] : Matrix (Fin 8) (Fin 8) R :=
  Matrix.of fun i j => if revIdx i = j then 1 else 0

def phaseVec (z zInv : Fin 4 → R) (i : Fin 8) : R :=
  if h : i.1 < 4 then z ⟨i.1, h⟩ else zInv ⟨i.1 - 4, by omega⟩

def phaseDiag (z zInv : Fin 4 → R) : Matrix (Fin 8) (Fin 8) R :=
  Matrix.diagonal (phaseVec z zInv)

def onesMat (R : Type*) [CommRing R] : Matrix (Fin 8) (Fin 8) R :=
  Matrix.of fun _ _ => 1

def coinMat (inv8 c : R) : Matrix (Fin 8) (Fin 8) R :=
  1 + ((c - 1) * inv8) • onesMat R

def spatialAvg (inv8 : R) (z zInv : Fin 4 → R) : R :=
  inv8 * ∑ j : Fin 4, (z j + zInv j)

private lemma revIdx_revIdx (i : Fin 8) : revIdx (revIdx i) = i := by
  fin_cases i <;> decide

private lemma phaseVec_revIdx_mul (z zInv : Fin 4 → R) (hz : ∀ j, z j * zInv j = 1) (i : Fin 8) :
    phaseVec z zInv (revIdx i) * phaseVec z zInv i = 1 := by
  fin_cases i
  all_goals simp [phaseVec, revIdx, hz 0, hz 1, hz 2, hz 3, mul_comm]

private lemma rev_mul_phase_entry (z zInv : Fin 4 → R) (i j : Fin 8) :
    (revMat R * phaseDiag z zInv) i j = if revIdx i = j then phaseVec z zInv j else 0 := by
  simp only [revMat, phaseDiag, Matrix.mul_apply, Matrix.of_apply, Matrix.diagonal_apply]
  rw [Finset.sum_eq_single (revIdx i)]
  · by_cases h : revIdx i = j
    · subst h; simp
    · simp [h]
  · intro k _ hk; simp [Ne.symm hk]
  · intro hk; exact (hk (Finset.mem_univ _)).elim

private lemma rev_mul_phase_sq (z zInv : Fin 4 → R) (hz : ∀ j, z j * zInv j = 1) :
    (revMat R * phaseDiag z zInv) * (revMat R * phaseDiag z zInv) = 1 := by
  ext i j
  rw [Matrix.mul_apply]
  have h1 : ∀ k : Fin 8, (revMat R * phaseDiag z zInv) i k * (revMat R * phaseDiag z zInv) k j =
      if k = revIdx i then phaseVec z zInv k * (revMat R * phaseDiag z zInv) k j else 0 := by
    intro k
    rw [rev_mul_phase_entry]
    by_cases hk : k = revIdx i
    · subst hk; simp
    · simp [hk, Ne.symm hk]
  simp_rw [h1]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte, rev_mul_phase_entry, revIdx_revIdx, Matrix.one_apply]
  split_ifs with hij
  · subst hij; exact phaseVec_revIdx_mul z zInv hz i
  · exact mul_zero _

private def splitEquiv : Fin 2 × Fin 4 ≃ Fin 8 where
  toFun p := if p.1 = 0 then ⟨p.2.1, by omega⟩ else ⟨p.2.1 + 4, by omega⟩
  invFun i := if h : i.1 < 4 then (0, ⟨i.1, h⟩) else (1, ⟨i.1 - 4, by omega⟩)
  left_inv p := by rcases p with ⟨k, j⟩; fin_cases k <;> fin_cases j <;> decide
  right_inv i := by fin_cases i <;> decide

theorem det_rev_diag_add_X (z zInv : Fin 4 → R) (hz : ∀ j, z j * zInv j = 1) :
    ((Polynomial.X : R[X]) • (1 : Matrix (Fin 8) (Fin 8) R[X]) +
        (revMat R * phaseDiag z zInv).map Polynomial.C).det =
      ((Polynomial.X : R[X]) ^ 2 - 1) ^ 4 := by
  let A : Matrix (Fin 8) (Fin 8) R[X] :=
    (Polynomial.X : R[X]) • 1 + (revMat R * phaseDiag z zInv).map Polynomial.C
  let B : Fin 4 → Matrix (Fin 2) (Fin 2) R[X] := fun j =>
    !![Polynomial.X, Polynomial.C (zInv j); Polynomial.C (z j), Polynomial.X]
  let eBlock : (Fin 2 × Fin 4) ≃ Fin 8 := splitEquiv
  have hreindex : A.submatrix eBlock eBlock = Matrix.blockDiagonal B := by
    ext ⟨k1, j1⟩ ⟨k2, j2⟩
    simp only [A, Matrix.submatrix_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, Matrix.map_apply, rev_mul_phase_entry, Matrix.blockDiagonal_apply]
    fin_cases k1 <;> fin_cases k2 <;> fin_cases j1 <;> fin_cases j2 <;>
      simp [B, eBlock, splitEquiv, revIdx, phaseVec]
  have hdet_eq : A.det = (Matrix.blockDiagonal B).det := by
    rw [← Matrix.det_reindex_self eBlock.symm A]
    rw [Matrix.reindex_apply, Equiv.symm_symm, hreindex]
  rw [hdet_eq, Matrix.det_blockDiagonal]
  have h2x2 : ∀ j : Fin 4, (B j).det = (Polynomial.X : R[X]) ^ 2 - 1 := by
    intro j
    simp only [B, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← Polynomial.C_mul, mul_comm (zInv j), hz j, Polynomial.C_1]
    ring
  simp [h2x2, Finset.prod_const]

private lemma poly_prod_eq_rank1 {R : Type*} [CommRing R] (M : Matrix (Fin 8) (Fin 8) R)
    (hM2 : M * M = 1) (inv8 c : R) :
    ((Polynomial.X : R[X]) • (1 : Matrix (Fin 8) (Fin 8) R[X]) + M.map Polynomial.C) *
        ((Polynomial.X : R[X]) • (1 : Matrix (Fin 8) (Fin 8) R[X]) -
          (M * coinMat inv8 c).map Polynomial.C) =
      ((Polynomial.X : R[X]) ^ 2 - 1) • (1 : Matrix (Fin 8) (Fin 8) R[X]) +
        replicateCol Unit (fun i => Polynomial.X * Polynomial.C ((M *ᵥ (fun _ => 1)) i) + 1) *
          replicateRow Unit (fun _ => -Polynomial.C ((c - 1) * inv8)) := by
  let k : R := (c - 1) * inv8
  let Mp : Matrix (Fin 8) (Fin 8) R[X] := M.map Polynomial.C
  let J : Matrix (Fin 8) (Fin 8) R[X] := onesMat R[X]
  let mcol : Fin 8 → R := M *ᵥ (fun _ => 1)
  have hMp2 : Mp * Mp = 1 := by
    have hm := congrArg Polynomial.C.mapMatrix hM2
    simpa [Mp, RingHom.mapMatrix_apply, Matrix.map_mul] using hm
  have hmul : (M * coinMat inv8 c).map Polynomial.C = Mp * (1 + Polynomial.C k • J) := by
    refine Matrix.ext fun r s => ?_
    simp only [coinMat, k, onesMat, J, Mp, Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply,
      Matrix.one_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, map_sum, map_mul,
      map_add, apply_ite, map_one, map_zero]
  have hMpJ : ∀ i j : Fin 8, (Mp * J) i j = Polynomial.C (mcol i) := by
    intro i j
    simp only [Mp, J, onesMat, mcol, Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply,
      Matrix.mulVec, dotProduct, mul_one, map_sum]
  rw [hmul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, sub_add_eq_sub_sub, Matrix.mul_sub]
  have h1 : ((Polynomial.X : R[X]) • 1 + Mp) * ((Polynomial.X : R[X]) • 1 - Mp) =
      ((Polynomial.X : R[X]) ^ 2 - 1) • (1 : Matrix (Fin 8) (Fin 8) R[X]) := by
    calc ((Polynomial.X : R[X]) • 1 + Mp) * ((Polynomial.X : R[X]) • 1 - Mp)
        = (Polynomial.X : R[X]) • ((Polynomial.X : R[X]) • 1 - Mp) +
            Mp * ((Polynomial.X : R[X]) • 1 - Mp) := by
          rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul]
      _ = ((Polynomial.X : R[X]) ^ 2 • 1 - (Polynomial.X : R[X]) • Mp) +
            ((Polynomial.X : R[X]) • Mp - Mp * Mp) := by
          rw [smul_sub, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, smul_smul, sq]
      _ = (Polynomial.X : R[X]) ^ 2 • 1 - 1 := by rw [hMp2]; abel
      _ = ((Polynomial.X : R[X]) ^ 2 - 1) • 1 := by rw [sub_smul, one_smul]
  have h2 : ((Polynomial.X : R[X]) • 1 + Mp) * (Polynomial.C k • (Mp * J)) =
      Polynomial.C k • ((Polynomial.X : R[X]) • (Mp * J) + J) := by
    rw [Matrix.mul_smul]
    refine congrArg (Polynomial.C k • ·) ?_
    calc ((Polynomial.X : R[X]) • 1 + Mp) * (Mp * J)
        = (Polynomial.X : R[X]) • (Mp * J) + Mp * (Mp * J) := by
          rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul]
      _ = (Polynomial.X : R[X]) • (Mp * J) + J := by rw [← Matrix.mul_assoc, hMp2, Matrix.one_mul]
  rw [h1, h2]
  refine Matrix.ext fun i j => ?_
  rw [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    hMpJ i j, show J i j = 1 from rfl, repCol_mul_repRow]
  ring

private lemma charpoly_sum_mcol {R : Type*} [CommRing R] (z zInv : Fin 4 → R) :
    ∑ i : Fin 8, ((revMat R * phaseDiag z zInv) *ᵥ (fun _ => 1)) i = ∑ j : Fin 4, (z j + zInv j) := by
  have hmcol_eq : ∀ i : Fin 8,
      ((revMat R * phaseDiag z zInv) *ᵥ (fun _ => 1)) i = phaseVec z zInv (revIdx i) := by
    intro i
    simp only [Matrix.mulVec, dotProduct, mul_one, rev_mul_phase_entry]
    rw [Finset.sum_eq_single (revIdx i)]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · intro hb; exact (hb (Finset.mem_univ _)).elim
  simp_rw [hmcol_eq]
  rw [Fin.sum_univ_eight, Fin.sum_univ_four]
  simp [phaseVec, revIdx]
  ring

private lemma det_cancel_gen {S : Type*} [CommRing S] (A B : Matrix (Fin 8) (Fin 8) S)
    (a c s : S) (w v : Fin 8 → S)
    (hA : A.det = a ^ 4)
    (hprod : A * B = a • 1 + replicateCol Unit w * replicateRow Unit v)
    (hsmul : (a • 1 + replicateCol Unit w * replicateRow Unit v).det = a ^ 7 * (a + v ⬝ᵥ w))
    (hdot : v ⬝ᵥ w = s)
    (hlast : a + s = c)
    (hreg : IsLeftRegular (a ^ 4)) :
    B.det = a ^ 3 * c := by
  have hdet_prod : a ^ 4 * B.det = a ^ 4 * (a ^ 3 * c) := by
    calc a ^ 4 * B.det
        = A.det * B.det := by rw [hA]
      _ = (A * B).det := (Matrix.det_mul A B).symm
      _ = (a • 1 + replicateCol Unit w * replicateRow Unit v).det := congrArg Matrix.det hprod
      _ = a ^ 7 * (a + s) := by rw [hsmul, hdot]
      _ = a ^ 4 * (a ^ 3 * c) := by rw [hlast, ← mul_assoc, ← pow_add]
  exact hreg hdet_prod

private lemma det_cancel_poly_via_mv {R : Type*} [CommRing R] (A B : Matrix (Fin 8) (Fin 8) R[X])
    (a c s : R[X]) (w v : Fin 8 → R[X])
    (hA : A.det = a ^ 4)
    (hprod : A * B = a • 1 + replicateCol Unit w * replicateRow Unit v)
    (hdot : v ⬝ᵥ w = s)
    (hlast : a + s = c)
    (hmonic : Polynomial.Monic (a ^ 4)) :
    B.det = a ^ 3 * c := by
  let e : R[X] ≃+* MvPolynomial Unit R := (MvPolynomial.uniqueAlgEquiv R Unit).symm.toRingEquiv
  let f : R[X] →+* MvPolynomial Unit R := e.toRingHom
  have hfinj : Function.Injective f := e.injective
  apply hfinj
  rw [RingHom.map_det f, map_mul, map_pow]
  refine det_cancel_gen (f.mapMatrix A) (f.mapMatrix B) (f a) (f c) (f s)
    (fun i => f (w i)) (fun i => f (v i)) ?_ ?_
    (det_smul_one_add_replicateCol_mul_replicateRow _ _ _) ?_ ?_ ?_
  · rw [← RingHom.map_det f, hA, map_pow]
  · refine Matrix.ext fun i j => ?_
    have hij := congrFun (congrFun hprod i) j
    have hm : (f.mapMatrix A * f.mapMatrix B) i j = f ((A * B) i j) := by
      simp [RingHom.mapMatrix_apply, Matrix.mul_apply, map_mul]
    rw [hm, hij]
    simp [Matrix.one_apply, Matrix.mul_apply, Matrix.replicateCol_apply, Matrix.replicateRow_apply, apply_ite]
  · rw [← hdot]; simp [dotProduct, map_sum, map_mul]
  · rw [← map_add, hlast]
  · intro x y hxy
    apply e.symm.injective
    have hxy' := congrArg e.symm hxy
    have hfe : ∀ t : R[X], e.symm (f t) = t := fun t => e.symm_apply_apply t
    simp only [map_mul, map_pow, hfe] at hxy'
    exact hmonic.isRegular.left hxy'

theorem detunedCoin_charpoly_poly (inv8 c : R) (h8 : 8 * inv8 = 1)
    (z zInv : Fin 4 → R) (hz : ∀ j, z j * zInv j = 1) :
    ((Polynomial.X : R[X]) • (1 : Matrix (Fin 8) (Fin 8) R[X]) -
        (revMat R * phaseDiag z zInv * coinMat inv8 c).map Polynomial.C).det =
      ((Polynomial.X : R[X]) ^ 2 - 1) ^ 3 *
        ((Polynomial.X : R[X]) ^ 2 - Polynomial.C ((c - 1) * spatialAvg inv8 z zInv) * Polynomial.X -
          Polynomial.C c) := by
  have hprod := poly_prod_eq_rank1 (revMat R * phaseDiag z zInv) (rev_mul_phase_sq z zInv hz) inv8 c
  have hsum_mcol := charpoly_sum_mcol z zInv
  have hdot :
      (fun _ : Fin 8 => -Polynomial.C ((c - 1) * inv8)) ⬝ᵥ
          (fun i : Fin 8 =>
            Polynomial.X * Polynomial.C (((revMat R * phaseDiag z zInv) *ᵥ (fun _ => 1)) i) + 1) =
        -Polynomial.C ((c - 1) * spatialAvg inv8 z zInv) * Polynomial.X - Polynomial.C (c - 1) := by
    simp only [dotProduct, neg_mul, mul_add, Finset.sum_neg_distrib, Finset.sum_add_distrib]
    have hsum1 :
        (∑ i : Fin 8, Polynomial.C ((c - 1) * inv8) *
            (Polynomial.X * Polynomial.C (((revMat R * phaseDiag z zInv) *ᵥ (fun _ => 1)) i))) =
          Polynomial.C ((c - 1) * spatialAvg inv8 z zInv) * Polynomial.X := by
      calc ∑ i : Fin 8, Polynomial.C ((c - 1) * inv8) *
              (Polynomial.X * Polynomial.C (((revMat R * phaseDiag z zInv) *ᵥ (fun _ => 1)) i))
          = ∑ i : Fin 8, (Polynomial.C ((c - 1) * inv8) *
              Polynomial.C (((revMat R * phaseDiag z zInv) *ᵥ (fun _ => 1)) i)) * Polynomial.X := by
            refine Finset.sum_congr rfl fun i _ => by ring
        _ = (Polynomial.C ((c - 1) * inv8) *
              ∑ i : Fin 8, Polynomial.C (((revMat R * phaseDiag z zInv) *ᵥ (fun _ => 1)) i)) *
              Polynomial.X := by
            rw [← Finset.sum_mul, ← Finset.mul_sum]
        _ = Polynomial.C ((c - 1) * inv8 *
              ∑ i : Fin 8, ((revMat R * phaseDiag z zInv) *ᵥ (fun _ => 1)) i) * Polynomial.X := by
            rw [← map_sum Polynomial.C, ← Polynomial.C_mul]
        _ = Polynomial.C ((c - 1) * spatialAvg inv8 z zInv) * Polynomial.X := by
            rw [hsum_mcol]; congr 1; simp [spatialAvg, mul_assoc]
    have hsum2 : (∑ _i : Fin 8, Polynomial.C ((c - 1) * inv8) * (1 : R[X])) = Polynomial.C (c - 1) := by
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      have h8c : ((8 : ℕ) : R[X]) = Polynomial.C (8 : R) := by
        rw [Nat.cast_ofNat, ← map_ofNat Polynomial.C 8]
      have hk8 : (8 : R) * ((c - 1) * inv8) = c - 1 := by
        rw [mul_comm (c - 1) inv8, ← mul_assoc, h8, one_mul]
      rw [h8c, mul_one, ← Polynomial.C_mul, hk8]
    rw [hsum1, hsum2, ← neg_mul, ← sub_eq_add_neg]
  have hlast : ((Polynomial.X : R[X]) ^ 2 - 1) +
      (-Polynomial.C ((c - 1) * spatialAvg inv8 z zInv) * Polynomial.X - Polynomial.C (c - 1)) =
      (Polynomial.X : R[X]) ^ 2 - Polynomial.C ((c - 1) * spatialAvg inv8 z zInv) * Polynomial.X -
        Polynomial.C c := by
    rw [map_sub, map_one]; ring
  have hmonic : Polynomial.Monic (((Polynomial.X : R[X]) ^ 2 - 1) ^ 4) :=
    (Polynomial.monic_X_pow_sub_C 1 (by norm_num)).pow 4
  exact det_cancel_poly_via_mv
    ((Polynomial.X : R[X]) • 1 + (revMat R * phaseDiag z zInv).map Polynomial.C)
    ((Polynomial.X : R[X]) • 1 - (revMat R * phaseDiag z zInv * coinMat inv8 c).map Polynomial.C)
    ((Polynomial.X : R[X]) ^ 2 - 1)
    ((Polynomial.X : R[X]) ^ 2 - Polynomial.C ((c - 1) * spatialAvg inv8 z zInv) * Polynomial.X -
      Polynomial.C c)
    (-Polynomial.C ((c - 1) * spatialAvg inv8 z zInv) * Polynomial.X - Polynomial.C (c - 1))
    (fun i => Polynomial.X * Polynomial.C (((revMat R * phaseDiag z zInv) *ᵥ (fun _ => 1)) i) + 1)
    (fun _ => -Polynomial.C ((c - 1) * inv8))
    (det_rev_diag_add_X z zInv hz)
    hprod hdot hlast hmonic

theorem detunedCoin_det (inv8 c t : R) (h8 : 8 * inv8 = 1)
    (z zInv : Fin 4 → R) (hz : ∀ j, z j * zInv j = 1) :
    (t • (1 : Matrix (Fin 8) (Fin 8) R) - revMat R * phaseDiag z zInv * coinMat inv8 c).det =
      (t ^ 2 - 1) ^ 3 * (t ^ 2 - (c - 1) * spatialAvg inv8 z zInv * t - c) := by
  have hev := (Polynomial.evalRingHom t).map_det
    ((Polynomial.X : R[X]) • (1 : Matrix (Fin 8) (Fin 8) R[X]) -
      (revMat R * phaseDiag z zInv * coinMat inv8 c).map Polynomial.C)
  have hlhs :
      (Polynomial.evalRingHom t).mapMatrix
          ((Polynomial.X : R[X]) • (1 : Matrix (Fin 8) (Fin 8) R[X]) -
            (revMat R * phaseDiag z zInv * coinMat inv8 c).map Polynomial.C) =
        t • (1 : Matrix (Fin 8) (Fin 8) R) - revMat R * phaseDiag z zInv * coinMat inv8 c := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.one_apply, map_sub, Polynomial.coe_evalRingHom, Polynomial.eval_C]
    split_ifs <;> simp [Polynomial.eval_X]
  rw [hlhs, detunedCoin_charpoly_poly inv8 c h8 z zInv hz] at hev
  simpa [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one] using hev.symm

theorem detunedCoin_det_grover_and_free (inv8 t : R) (h8 : 8 * inv8 = 1)
    (z zInv : Fin 4 → R) (hz : ∀ j, z j * zInv j = 1) :
    (t • (1 : Matrix (Fin 8) (Fin 8) R) - revMat R * phaseDiag z zInv * coinMat inv8 (-1)).det =
        (t ^ 2 - 1) ^ 3 * (t ^ 2 + 2 * spatialAvg inv8 z zInv * t + 1) ∧
    (t • (1 : Matrix (Fin 8) (Fin 8) R) - revMat R * phaseDiag z zInv * coinMat inv8 1).det =
        (t ^ 2 - 1) ^ 4 := by
  refine ⟨?_, ?_⟩
  · rw [detunedCoin_det inv8 (-1) t h8 z zInv hz]; ring
  · rw [detunedCoin_det inv8 1 t h8 z zInv hz]; ring

end DetunedWalk

#print axioms det_smul_one_add_replicateCol_mul_replicateRow
#print axioms det_rev_diag_add_X
#print axioms detunedCoin_charpoly_poly
#print axioms detunedCoin_det
#print axioms detunedCoin_det_grover_and_free

end Physics.SpaceTime.TheDetunedCoinDispersion
