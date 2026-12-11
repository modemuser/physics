import Mathlib
import Physics.Masses.IslandFromTodaMasses

/-!
# The affine E8 Toda mass matrix `M_toda` and the E38 island matrix `IslandFromTodaMasses.M`

**Records:** CRY-890
**Shows:**
- `marks9`, `sTheta`, `s9`, `M_toda`: `M_toda = 30 • 1 - ∑ i : Fin 9, marks9 i • s9 i`, `sTheta_mulVec` (`sTheta *ᵥ x = x - ⟨θ, x⟩ θ`), `s9_sq` (`(s9 i)^2 = 1`), `M_toda_eq`, `M_toda_eq_sum_outer` (`M_toda = (diag(2,3,4,6,5,4,3,2) + θ θᵀ) * C`), `M_toda_self_adjoint`, `M_island_self_adjoint`, `M_toda_ne_M_island`, and.
- `charpoly_of_cyclic`: general `ℚ`-minimal-polynomial lemma for integer matrices with a cyclic vector whose Krylov matrix `K` satisfies `Q * K = d • 1` (`d ≠ 0`).
- `charpoly_M_toda`: via an explicit invertible integer conjugation `M_toda * P_toda = P_toda * diag(A1, A2)` (`Q_toda * P_toda = 30 • 1`) into two `4 × 4` blocks `A1`, `A2` with cyclic bases (`d = 24`), `M_toda.charpoly = p1 * p2`, `det_M_toda : M_toda.det = 720 ^ 2`, `det_one_add_M_toda : (1 + M_toda).det = 1711 *.
- `charpoly_M_island`: via the bipartite node split `{0, 3, 5, 7} ⊔ {1, 2, 4, 6}` (`G ⊔ F`), `IslandFromTodaMasses.M = reindex eGF eGF (fromBlocks MG 0 0 MF)` where both `4 × 4` blocks `MG`, `MF` have cyclic bases (`d = 24`) and characteristic polynomial `p1`, yielding `IslandFromTodaMasses.M.charpoly = p1 ^ 2`,.
**Does not show:**
- The numerical/trigonometric identification of the roots of `p1` and `p2` with `60 * PF_a^2` (the Perron-Frobenius vector of the E8 Cartan matrix `C`).
- The `E12` extension `K = ∑_{i=1}^9 n_i s_i` on `E8 ⊕ M` (`CRY-571`).
- Any coupling to the walk or physical mass interpretation.
**Rests on:** none (mathematics only)
-/

namespace Physics.Stack.EightMassesTodaMatrix

open Matrix Physics.Particles.FamilyHelix Physics.Masses.IslandFromTodaMasses

/-! ## §1 Definition of `M_toda`, outer-product identity, and contrast with `IslandFromTodaMasses.M` -/

/-- Null marks of affine `E_8`: `(2, 3, 4, 6, 5, 4, 3, 2; 1)`, summing to `30`. -/
def marks9 : Fin 9 → ℤ := ![2, 3, 4, 6, 5, 4, 3, 2, 1]

theorem marks9_sum : ∑ i : Fin 9, marks9 i = 30 := by
  decide +kernel

/-- Reflection in the affine simple root `α_0 = -θ` acting on `E_8` root coordinates:
`x ↦ x - ⟨-θ, x⟩ (-θ) = x - ⟨θ, x⟩ θ`. -/
def sTheta : Matrix (Fin 8) (Fin 8) ℤ :=
  1 - Matrix.vecMulVec theta theta * C

theorem sTheta_mulVec (x : Fin 8 → ℤ) :
    sTheta *ᵥ x = x - pair theta x • theta := by
  rw [sTheta, Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
  funext i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, Matrix.vecMulVec_apply,
    dotProduct, pair]
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum]
  ring

theorem sTheta_sq : sTheta * sTheta = 1 := by
  decide +kernel

/-- The nine affine `E_8` simple reflections projected to `E_8`:
`mirror 0..7` for Bourbaki nodes `1..8`, and `sTheta` for `α_0 = -θ`. -/
def s9 (i : Fin 9) : Matrix (Fin 8) (Fin 8) ℤ :=
  if h : i.val < 8 then mirror ⟨i.val, h⟩ else sTheta

theorem s9_sq (i : Fin 9) : s9 i * s9 i = 1 := by
  revert i
  decide +kernel

/-- The affine Toda mass matrix `M_toda := 30 • 1 - ∑ i : Fin 9, n_i • s_i` (`CRY-568`). -/
def M_toda : Matrix (Fin 8) (Fin 8) ℤ :=
  30 • (1 : Matrix (Fin 8) (Fin 8) ℤ) - ∑ i : Fin 9, marks9 i • s9 i

theorem M_toda_eq : M_toda = !![
    4, 0, -2, 0, 0, 0, 0, 2;
    0, 6, 0, -3, 0, 0, 0, 3;
    -4, 0, 8, -4, 0, 0, 0, 4;
    0, -6, -6, 12, -6, 0, 0, 6;
    0, 0, 0, -5, 10, -5, 0, 5;
    0, 0, 0, 0, -4, 8, -4, 4;
    0, 0, 0, 0, 0, -3, 6, 0;
    0, 0, 0, 0, 0, 0, -2, 6] := by
  decide +kernel

/-- Exact outer-product form `M_toda = (diag(2, 3, 4, 6, 5, 4, 3, 2) + θ θᵀ) C` (`CRY-568`). -/
theorem M_toda_eq_sum_outer :
    M_toda =
      (∑ i : Fin 8, theta i • Matrix.vecMulVec (Pi.single i 1) (Pi.single i 1) +
        Matrix.vecMulVec theta theta) * C := by
  rw [M_toda_eq]
  decide +kernel

/-- Both `M_toda` and `IslandFromTodaMasses.M` are self-adjoint for the `E_8` Cartan form `C`. -/
theorem M_toda_self_adjoint : C * M_toda = M_todaᵀ * C := by
  rw [M_toda_eq]
  decide +kernel

theorem M_island_self_adjoint :
    C * Physics.Masses.IslandFromTodaMasses.M = Physics.Masses.IslandFromTodaMasses.Mᵀ * C := by
  rw [Physics.Masses.IslandFromTodaMasses.M_eq]
  decide +kernel

/-- `M_toda` and `IslandFromTodaMasses.M` are distinct `8 × 8` matrices (already at entry `(0, 2)`). -/
theorem M_toda_ne_M_island : M_toda ≠ Physics.Masses.IslandFromTodaMasses.M := by
  intro h
  have h02 := congrArg (fun A : Matrix (Fin 8) (Fin 8) ℤ => A 0 2) h
  rw [M_toda_eq, Physics.Masses.IslandFromTodaMasses.M_eq] at h02
  revert h02
  decide

theorem trace_M_toda : M_toda.trace = 60 := by
  rw [M_toda_eq]
  decide +kernel

/-! ## §2 The two Toda quartics and cyclic-Krylov `charpoly` helper -/

/-- First Toda quartic `p1(X) = X^4 - 30 X^3 + 240 X^2 - 720 X + 720` (nodes `{1, 2, 4, 7}`). -/
noncomputable def p1 : Polynomial ℤ :=
  Polynomial.X ^ 4 - Polynomial.C 30 * Polynomial.X ^ 3 +
    Polynomial.C 240 * Polynomial.X ^ 2 - Polynomial.C 720 * Polynomial.X + Polynomial.C 720

/-- Second Toda quartic `p2(X) = X^4 - 30 X^3 + 300 X^2 - 1080 X + 720` (nodes `{3, 5, 6, 8}`). -/
noncomputable def p2 : Polynomial ℤ :=
  Polynomial.X ^ 4 - Polynomial.C 30 * Polynomial.X ^ 3 +
    Polynomial.C 300 * Polynomial.X ^ 2 - Polynomial.C 1080 * Polynomial.X + Polynomial.C 720

private lemma monic_quartic (c3 c2 c1 c0 : ℤ) :
    let p : Polynomial ℤ :=
      Polynomial.X ^ 4 - Polynomial.C c3 * Polynomial.X ^ 3 +
        Polynomial.C c2 * Polynomial.X ^ 2 - Polynomial.C c1 * Polynomial.X + Polynomial.C c0
    p.Monic ∧ p.natDegree = 4 := by
  intro p
  let q : Polynomial ℤ :=
    -(Polynomial.C c3 * Polynomial.X ^ 3) + Polynomial.C c2 * Polynomial.X ^ 2 -
      Polynomial.C c1 * Polynomial.X + Polynomial.C c0
  have hp : p = Polynomial.X ^ 4 + q := by
    simp only [p, q]
    ring
  have hq_deg : q.degree < ((4 : ℕ) : WithBot ℕ) := by
    have d3 : (-(Polynomial.C c3 * Polynomial.X ^ 3) : Polynomial ℤ).degree ≤ ((3 : ℕ) : WithBot ℕ) := by
      rw [Polynomial.degree_neg]
      exact Polynomial.degree_C_mul_X_pow_le 3 c3
    have d2 : (Polynomial.C c2 * Polynomial.X ^ 2 : Polynomial ℤ).degree ≤ ((3 : ℕ) : WithBot ℕ) :=
      le_trans (Polynomial.degree_C_mul_X_pow_le 2 c2) (WithBot.coe_le_coe.mpr (by omega))
    have d1 : (Polynomial.C c1 * Polynomial.X : Polynomial ℤ).degree ≤ ((3 : ℕ) : WithBot ℕ) :=
      le_trans (Polynomial.degree_C_mul_X_le c1) (WithBot.coe_le_coe.mpr (by omega))
    have d0 : (Polynomial.C c0 : Polynomial ℤ).degree ≤ ((3 : ℕ) : WithBot ℕ) :=
      le_trans Polynomial.degree_C_le (WithBot.coe_le_coe.mpr (by omega))
    have hle : q.degree ≤ ((3 : ℕ) : WithBot ℕ) :=
      le_trans (Polynomial.degree_add_le _ _) (max_le
        (le_trans (Polynomial.degree_sub_le _ _) (max_le
          (le_trans (Polynomial.degree_add_le _ _) (max_le d3 d2)) d1)) d0)
    exact lt_of_le_of_lt hle (WithBot.coe_lt_coe.mpr (by omega))
  have hdl : q.degree < (Polynomial.X ^ 4 : Polynomial ℤ).degree := by
    simpa [Polynomial.degree_X_pow] using hq_deg
  refine ⟨?_, ?_⟩
  · rw [hp]
    exact Polynomial.monic_X_pow_add hq_deg
  · rw [hp]
    have := Polynomial.natDegree_add_eq_left_of_degree_lt hdl
    simpa [Polynomial.natDegree_X_pow] using this

private lemma aeval_quartic_eq_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (c3 c2 c1 c0 : ℕ)
    (hZ : A ^ 4 - (c3 : Matrix (Fin n) (Fin n) ℤ) * A ^ 3 +
      (c2 : Matrix (Fin n) (Fin n) ℤ) * A ^ 2 - (c1 : Matrix (Fin n) (Fin n) ℤ) * A +
      (c0 : Matrix (Fin n) (Fin n) ℤ) = 0) :
    Polynomial.aeval (A.map (Int.castRingHom ℚ))
      ((Polynomial.X ^ 4 - Polynomial.C (c3 : ℤ) * Polynomial.X ^ 3 +
        Polynomial.C (c2 : ℤ) * Polynomial.X ^ 2 - Polynomial.C (c1 : ℤ) * Polynomial.X +
        Polynomial.C (c0 : ℤ)).map (Int.castRingHom ℚ)) = 0 := by
  let f : ℤ →+* ℚ := Int.castRingHom ℚ
  let φ : Matrix (Fin n) (Fin n) ℤ →+* Matrix (Fin n) (Fin n) ℚ := f.mapMatrix
  have hZ' := congrArg φ hZ
  simp only [map_add, map_sub, map_mul, map_pow, map_natCast, map_zero] at hZ'
  change (φ A) ^ 4 - (c3 : Matrix (Fin n) (Fin n) ℚ) * (φ A) ^ 3 +
    (c2 : Matrix (Fin n) (Fin n) ℚ) * (φ A) ^ 2 - (c1 : Matrix (Fin n) (Fin n) ℚ) * (φ A) +
    (c0 : Matrix (Fin n) (Fin n) ℚ) = 0 at hZ'
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C, map_add, map_sub, map_mul, map_pow,
    Polynomial.aeval_X, Polynomial.aeval_C]
  have hC : ∀ k : ℕ, algebraMap ℚ (Matrix (Fin n) (Fin n) ℚ) (f (k : ℤ)) =
      (k : Matrix (Fin n) (Fin n) ℚ) := fun k => by
    have hf : f (k : ℤ) = (k : ℚ) := map_natCast f k
    rw [hf, map_natCast]
  change (φ A) ^ 4 - algebraMap ℚ (Matrix (Fin n) (Fin n) ℚ) (f (c3 : ℤ)) * (φ A) ^ 3 +
    algebraMap ℚ (Matrix (Fin n) (Fin n) ℚ) (f (c2 : ℤ)) * (φ A) ^ 2 -
    algebraMap ℚ (Matrix (Fin n) (Fin n) ℚ) (f (c1 : ℤ)) * (φ A) +
    algebraMap ℚ (Matrix (Fin n) (Fin n) ℚ) (f (c0 : ℤ)) = 0
  rw [hC c3, hC c2, hC c1, hC c0]
  exact hZ'

/-- If `p` is monic of degree `n`, annihilates `A` over `ℚ`, and `v0` generates a Krylov matrix `K`
with `Q * K = d • 1` (`d ≠ 0`), then `A.charpoly = p` (`minpoly = charpoly` over `ℚ`). -/
private lemma charpoly_of_cyclic {n : ℕ}
    (A K Q : Matrix (Fin n) (Fin n) ℤ) (v0 : Fin n → ℤ) (p : Polynomial ℤ)
    (d : ℤ) (hd : d ≠ 0)
    (hp_monic : p.Monic) (hp_deg : p.natDegree = n)
    (hQK : Q * K = d • (1 : Matrix (Fin n) (Fin n) ℤ))
    (hcols : ∀ j : Fin n, (A ^ j.val) *ᵥ v0 = fun i => K i j)
    (hCH : Polynomial.aeval (A.map (Int.castRingHom ℚ)) (p.map (Int.castRingHom ℚ)) = 0) :
    A.charpoly = p := by
  let f : ℤ →+* ℚ := Int.castRingHom ℚ
  let AQ : Matrix (Fin n) (Fin n) ℚ := A.map f
  let pQ : Polynomial ℚ := p.map f
  have hmap_mul : ∀ X Y : Matrix (Fin n) (Fin n) ℤ, (X * Y).map f = X.map f * Y.map f := by
    intro X Y; ext i j; simp [Matrix.mul_apply, map_sum, map_mul]
  have hmap_one : (1 : Matrix (Fin n) (Fin n) ℤ).map f = 1 := by
    ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  have hmap_smul_one : (d • (1 : Matrix (Fin n) (Fin n) ℤ)).map f =
      (f d) • (1 : Matrix (Fin n) (Fin n) ℚ) := by
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul]
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  have hmap_mv : ∀ (X : Matrix (Fin n) (Fin n) ℤ) (v : Fin n → ℤ),
      (fun i => f ((X *ᵥ v) i)) = X.map f *ᵥ (fun j => f (v j)) := by
    intro X v; ext i; simp [Matrix.mulVec, dotProduct, map_sum, map_mul]
  have hpow : ∀ k : ℕ, AQ ^ k = (A ^ k).map f := fun k => by
    induction k with
    | zero => simp [AQ, hmap_one]
    | succ k ih => rw [pow_succ, pow_succ, ih, ← hmap_mul]
  have hpQ_monic : pQ.Monic := hp_monic.map f
  have hpQ_deg : pQ.degree = (n : ℕ) := by
    rw [Polynomial.degree_eq_natDegree hpQ_monic.ne_zero, hp_monic.natDegree_map f, hp_deg]
  have hmin_gt : ∀ q : Polynomial ℚ, q.degree < pQ.degree → q = 0 ∨ Polynomial.aeval AQ q ≠ 0 := by
    intro q hdeg
    by_cases hq0 : q = 0
    · exact Or.inl hq0
    · right
      intro haev
      have hndeg : q.natDegree < n := by
        rw [hpQ_deg] at hdeg
        exact (Polynomial.natDegree_lt_iff_degree_lt hq0).mpr hdeg
      have hsum : q = ∑ j ∈ Finset.range n, Polynomial.C (q.coeff j) * Polynomial.X ^ j :=
        Polynomial.as_sum_range_C_mul_X_pow' q hndeg
      have hsum_fin : q = ∑ j : Fin n, Polynomial.C (q.coeff j.val) * Polynomial.X ^ j.val := by
        rw [Fin.sum_univ_eq_sum_range (fun j => Polynomial.C (q.coeff j) * Polynomial.X ^ j) n]
        exact hsum
      let v0Q : Fin n → ℚ := fun i => f (v0 i)
      have hmv : (Polynomial.aeval AQ q) *ᵥ v0Q = 0 := by rw [haev, Matrix.zero_mulVec]
      rw [hsum_fin, map_sum] at hmv
      simp only [map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow, Algebra.algebraMap_eq_smul_one,
        smul_mul_assoc, one_mul, Matrix.sum_mulVec, Matrix.smul_mulVec] at hmv
      have hk_Q : ∀ j : Fin n, (AQ ^ j.val) *ᵥ v0Q = fun i => (K.map f) i j := fun j => by
        rw [hpow j.val]
        change (A ^ j.val).map f *ᵥ (fun k => f (v0 k)) = _
        rw [← hmap_mv]
        ext i
        simp [hcols j]
      simp_rw [hk_Q] at hmv
      have hP_mv : (K.map f) *ᵥ (fun j : Fin n => q.coeff j.val) = 0 := by
        ext i
        simpa [Matrix.mulVec, dotProduct, mul_comm, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
          congrFun hmv i
      have hdq : f d ≠ 0 := by
        dsimp [f]
        exact Int.cast_ne_zero.mpr hd
      have hsmul : (f d) • (fun j : Fin n => q.coeff j.val) = 0 := by
        calc (f d) • (fun j : Fin n => q.coeff j.val)
            = ((f d) • (1 : Matrix (Fin n) (Fin n) ℚ)) *ᵥ (fun j : Fin n => q.coeff j.val) := by
                rw [Matrix.smul_mulVec, Matrix.one_mulVec]
          _ = ((Q.map f) * (K.map f)) *ᵥ (fun j : Fin n => q.coeff j.val) := by
                rw [← hmap_mul, hQK, hmap_smul_one]
          _ = (Q.map f) *ᵥ ((K.map f) *ᵥ (fun j : Fin n => q.coeff j.val)) := by
                rw [Matrix.mulVec_mulVec]
          _ = 0 := by rw [hP_mv, Matrix.mulVec_zero]
      have hc0 : (fun j : Fin n => q.coeff j.val) = 0 := by
        ext j
        have hj := congrFun hsmul j
        simp only [Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hj
        exact (mul_eq_zero.mp hj).resolve_left hdq
      have hq_zero : q = 0 := by
        rw [hsum_fin]
        exact Finset.sum_eq_zero fun j _ => by simp [congrFun hc0 j]
      exact hq0 hq_zero
  have hpQ_eq_min : pQ = minpoly ℚ AQ :=
    minpoly.unique' ℚ AQ hpQ_monic hCH hmin_gt
  have hchar_eq_min : AQ.charpoly = minpoly ℚ AQ := by
    refine minpoly.unique' ℚ AQ AQ.charpoly_monic (Matrix.aeval_self_charpoly AQ) ?_
    intro q hdeg
    have hcd : AQ.charpoly.degree = (n : ℕ) := by simp [Matrix.charpoly_degree_eq_dim]
    rw [hcd, ← hpQ_deg] at hdeg
    exact hmin_gt q hdeg
  have hcharQ : AQ.charpoly = pQ := hchar_eq_min.trans hpQ_eq_min.symm
  rw [show AQ = A.map f from rfl, Matrix.charpoly_map] at hcharQ
  exact Polynomial.map_injective f Int.cast_injective hcharQ

/-! ## §3 Characteristic polynomial and determinant of `M_toda` (`CRY-568`) -/

private def A1 : Matrix (Fin 4) (Fin 4) ℤ := !![
    10, -40, 20, -10;
    -2, 8, -2, 2;
    0, -6, 6, 0;
    0, 0, -2, 6]

private def K1 : Matrix (Fin 4) (Fin 4) ℤ := !![
    1, 10, 180, 3480;
    0, -2, -36, -672;
    0, 0, 12, 288;
    0, 0, 0, -24]

private def Q1 : Matrix (Fin 4) (Fin 4) ℤ := !![
    24, 120, 0, 120;
    0, -12, -36, -96;
    0, 0, 2, 24;
    0, 0, 0, -1]

private def A2 : Matrix (Fin 4) (Fin 4) ℤ := !![
    10, -10, -10, -10;
    -2, 8, -2, 2;
    0, -6, 6, 0;
    0, 0, -2, 6]

private def K2 : Matrix (Fin 4) (Fin 4) ℤ := !![
    1, 10, 120, 1440;
    0, -2, -36, -552;
    0, 0, 12, 288;
    0, 0, 0, -24]

private def Q2 : Matrix (Fin 4) (Fin 4) ℤ := !![
    24, 120, 120, 120;
    0, -12, -36, -156;
    0, 0, 2, 24;
    0, 0, 0, -1]

private def P_toda : Matrix (Fin 8) (Fin 8) ℤ := !![
    -1, -3, 4, -1, 1, 1, -1, -3;
    1, 2, -3, 2, 1, 2, -1, -4;
    0, -2, 2, 0, -2, 0, 4, 8;
    0, 6, -4, 3, 0, 0, 2, 3;
    1, 0, 0, 0, 1, 0, 0, 0;
    0, 2, 0, 0, 0, 2, 0, 0;
    0, 0, 1, 0, 0, 0, 1, 0;
    0, 0, 0, 1, 0, 0, 0, 1]

private def Q_toda : Matrix (Fin 8) (Fin 8) ℤ := !![
    -20, 0, -5, -15, 10, 10, 30, 25;
    -6, -6, -6, -1, 0, 9, 14, 9;
    -6, -6, -6, -6, 0, 9, 24, 24;
    -2, 3, -2, -2, -5, -2, 13, 28;
    20, 0, 5, 15, 20, -10, -30, -25;
    6, 6, 6, 1, 0, 6, -14, -9;
    6, 6, 6, 6, 0, -9, 6, -24;
    2, -3, 2, 2, 5, 2, -13, 2]

private lemma Q_mul_P_toda :
    Q_toda * P_toda = (30 : ℤ) • (1 : Matrix (Fin 8) (Fin 8) ℤ) := by
  decide +kernel

private lemma M_toda_conj :
    M_toda * P_toda =
      P_toda * Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A1 0 0 A2) := by
  rw [M_toda_eq]
  decide +kernel

private lemma charpoly_A1 : A1.charpoly = p1 := by
  have hm := monic_quartic 30 240 720 720
  have hQK : Q1 * K1 = (24 : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ) := by decide +kernel
  have hcols : ∀ j : Fin 4, (A1 ^ j.val) *ᵥ ![1, 0, 0, 0] = fun i => K1 i j := by
    intro j; fin_cases j <;> decide +kernel
  have hA : A1 ^ 4 - (30 : Matrix (Fin 4) (Fin 4) ℤ) * A1 ^ 3 +
      (240 : Matrix (Fin 4) (Fin 4) ℤ) * A1 ^ 2 - (720 : Matrix (Fin 4) (Fin 4) ℤ) * A1 +
      (720 : Matrix (Fin 4) (Fin 4) ℤ) = 0 := by
    decide +kernel
  have hCH := aeval_quartic_eq_zero A1 30 240 720 720 hA
  exact charpoly_of_cyclic A1 K1 Q1 ![1, 0, 0, 0] p1 24 (by norm_num) hm.1 hm.2 hQK hcols hCH

private lemma charpoly_A2 : A2.charpoly = p2 := by
  have hm := monic_quartic 30 300 1080 720
  have hQK : Q2 * K2 = (24 : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ) := by decide +kernel
  have hcols : ∀ j : Fin 4, (A2 ^ j.val) *ᵥ ![1, 0, 0, 0] = fun i => K2 i j := by
    intro j; fin_cases j <;> decide +kernel
  have hA : A2 ^ 4 - (30 : Matrix (Fin 4) (Fin 4) ℤ) * A2 ^ 3 +
      (300 : Matrix (Fin 4) (Fin 4) ℤ) * A2 ^ 2 - (1080 : Matrix (Fin 4) (Fin 4) ℤ) * A2 +
      (720 : Matrix (Fin 4) (Fin 4) ℤ) = 0 := by
    decide +kernel
  have hCH := aeval_quartic_eq_zero A2 30 300 1080 720 hA
  exact charpoly_of_cyclic A2 K2 Q2 ![1, 0, 0, 0] p2 24 (by norm_num) hm.1 hm.2 hQK hcols hCH

/-- Exact characteristic polynomial of `M_toda`: `p1 * p2`. -/
theorem charpoly_M_toda : M_toda.charpoly = p1 * p2 := by
  have hP_det : P_toda.det ≠ 0 := by
    intro hz
    have hd := congrArg Matrix.det Q_mul_P_toda
    rw [Matrix.det_mul, hz, mul_zero, Matrix.det_smul, Fintype.card_fin,
      Matrix.det_one, mul_one] at hd
    norm_num at hd
  rw [Matrix.charpoly_eq_of_mul_eq_mul hP_det M_toda_conj, Matrix.charpoly_reindex,
    Matrix.charpoly_fromBlocks_zero₁₂, charpoly_A1, charpoly_A2]

/-- Exact determinant of `M_toda`: `720^2 = 518400`. -/
theorem det_M_toda : M_toda.det = 720 ^ 2 := by
  rw [Matrix.det_eq_sign_charpoly_coeff, charpoly_M_toda, Fintype.card_fin,
    Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_mul]
  simp [p1, p2]

/-- Exact determinant of `1 + M_toda`: `p1(-1) * p2(-1) = 1711 * 2131 = 3646141`. -/
theorem det_one_add_M_toda : (1 + M_toda).det = 1711 * 2131 := by
  have h_eq : (1 + M_toda : Matrix (Fin 8) (Fin 8) ℤ) =
      -(Matrix.scalar (Fin 8) (-1) - M_toda) := by
    ext i j
    by_cases hij : i = j
    · simp [hij]; ring
    · simp [hij]
  rw [h_eq, Matrix.det_neg, Fintype.card_fin, ← Matrix.eval_charpoly, charpoly_M_toda,
    Polynomial.eval_mul]
  simp [p1, p2]

/-- Unlike `IslandFromTodaMasses.M`, `M_toda` is annihilated by neither `p1` nor `p2` alone,
only by their product `p1 * p2`. -/
theorem p1_M_toda_ne_zero :
    M_toda ^ 4 - 30 * M_toda ^ 3 + 240 * M_toda ^ 2 - 720 * M_toda + 720 ≠ 0 := by
  rw [M_toda_eq]
  decide +kernel

theorem p2_M_toda_ne_zero :
    M_toda ^ 4 - 30 * M_toda ^ 3 + 300 * M_toda ^ 2 - 1080 * M_toda + 720 ≠ 0 := by
  rw [M_toda_eq]
  decide +kernel

theorem p1_mul_p2_M_toda_zero :
    (M_toda ^ 4 - 30 * M_toda ^ 3 + 240 * M_toda ^ 2 - 720 * M_toda + 720) *
      (M_toda ^ 4 - 30 * M_toda ^ 3 + 300 * M_toda ^ 2 - 1080 * M_toda + 720) = 0 := by
  rw [M_toda_eq]
  decide +kernel

/-! ## §4 Characteristic polynomial and determinant of `IslandFromTodaMasses.M` (`CRY-689`) -/

private def MG : Matrix (Fin 4) (Fin 4) ℤ := !![
    4, 4, 2, 0;
    4, 14, 6, 2;
    2, 6, 8, 2;
    0, 2, 2, 4]

private def KG : Matrix (Fin 4) (Fin 4) ℤ := !![
    1, 4, 36, 576;
    0, 4, 84, 1632;
    0, 2, 48, 984;
    0, 0, 12, 312]

private def QG : Matrix (Fin 4) (Fin 4) ℤ := !![
    24, 168, -384, 288;
    0, -132, 276, -180;
    0, 26, -52, 28;
    0, -1, 2, -1]

private def MF : Matrix (Fin 4) (Fin 4) ℤ := !![
    6, 4, 4, 2;
    4, 8, 6, 2;
    4, 6, 10, 4;
    2, 2, 4, 6]

private def KF : Matrix (Fin 4) (Fin 4) ℤ := !![
    1, 6, 72, 1248;
    0, 4, 84, 1632;
    0, 4, 96, 1944;
    0, 2, 48, 984]

private def QF : Matrix (Fin 4) (Fin 4) ℤ := !![
    24, -144, 312, -408;
    0, 48, -180, 276;
    0, -2, 28, -52;
    0, 0, -1, 2]

private def toGF : Fin 4 ⊕ Fin 4 → Fin 8
  | Sum.inl 0 => 0
  | Sum.inl 1 => 3
  | Sum.inl 2 => 5
  | Sum.inl 3 => 7
  | Sum.inr 0 => 1
  | Sum.inr 1 => 2
  | Sum.inr 2 => 4
  | Sum.inr 3 => 6

private def ofGF : Fin 8 → Fin 4 ⊕ Fin 4
  | 0 => Sum.inl 0
  | 1 => Sum.inr 0
  | 2 => Sum.inr 1
  | 3 => Sum.inl 1
  | 4 => Sum.inr 2
  | 5 => Sum.inl 2
  | 6 => Sum.inr 3
  | 7 => Sum.inl 3

/-- Bipartite coordinate split `{0, 3, 5, 7} ⊔ {1, 2, 4, 6}` (`G ⊔ F`) of `E_8`. -/
private def eGF : Fin 4 ⊕ Fin 4 ≃ Fin 8 where
  toFun := toGF
  invFun := ofGF
  left_inv := by decide
  right_inv := by decide

private lemma M_island_eq_reindex_blocks :
    Physics.Masses.IslandFromTodaMasses.M = Matrix.reindex eGF eGF (Matrix.fromBlocks MG 0 0 MF) := by
  rw [Physics.Masses.IslandFromTodaMasses.M_eq]
  decide +kernel

private lemma charpoly_MG : MG.charpoly = p1 := by
  have hm := monic_quartic 30 240 720 720
  have hQK : QG * KG = (24 : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ) := by decide +kernel
  have hcols : ∀ j : Fin 4, (MG ^ j.val) *ᵥ ![1, 0, 0, 0] = fun i => KG i j := by
    intro j; fin_cases j <;> decide +kernel
  have hA : MG ^ 4 - (30 : Matrix (Fin 4) (Fin 4) ℤ) * MG ^ 3 +
      (240 : Matrix (Fin 4) (Fin 4) ℤ) * MG ^ 2 - (720 : Matrix (Fin 4) (Fin 4) ℤ) * MG +
      (720 : Matrix (Fin 4) (Fin 4) ℤ) = 0 := by
    decide +kernel
  have hCH := aeval_quartic_eq_zero MG 30 240 720 720 hA
  exact charpoly_of_cyclic MG KG QG ![1, 0, 0, 0] p1 24 (by norm_num) hm.1 hm.2 hQK hcols hCH

private lemma charpoly_MF : MF.charpoly = p1 := by
  have hm := monic_quartic 30 240 720 720
  have hQK : QF * KF = (24 : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ) := by decide +kernel
  have hcols : ∀ j : Fin 4, (MF ^ j.val) *ᵥ ![1, 0, 0, 0] = fun i => KF i j := by
    intro j; fin_cases j <;> decide +kernel
  have hA : MF ^ 4 - (30 : Matrix (Fin 4) (Fin 4) ℤ) * MF ^ 3 +
      (240 : Matrix (Fin 4) (Fin 4) ℤ) * MF ^ 2 - (720 : Matrix (Fin 4) (Fin 4) ℤ) * MF +
      (720 : Matrix (Fin 4) (Fin 4) ℤ) = 0 := by
    decide +kernel
  have hCH := aeval_quartic_eq_zero MF 30 240 720 720 hA
  exact charpoly_of_cyclic MF KF QF ![1, 0, 0, 0] p1 24 (by norm_num) hm.1 hm.2 hQK hcols hCH

/-- Exact characteristic polynomial of `IslandFromTodaMasses.M`: `p1^2` (closing `Storeys/IslandFromTodaMasses`). -/
theorem charpoly_M_island : Physics.Masses.IslandFromTodaMasses.M.charpoly = p1 ^ 2 := by
  rw [M_island_eq_reindex_blocks, Matrix.charpoly_reindex, Matrix.charpoly_fromBlocks_zero₁₂,
    charpoly_MG, charpoly_MF, sq]

/-- Exact determinant of `IslandFromTodaMasses.M`: `720^2 = 518400`. -/
theorem det_M_island : Physics.Masses.IslandFromTodaMasses.M.det = 720 ^ 2 := by
  rw [Matrix.det_eq_sign_charpoly_coeff, charpoly_M_island, Fintype.card_fin,
    Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow]
  simp [p1]

/-- Exact determinant of the `E38` pocket form `1 + IslandFromTodaMasses.M`: `1711^2 = 2927521`. -/
theorem det_one_add_M_island : (1 + Physics.Masses.IslandFromTodaMasses.M).det = 1711 ^ 2 := by
  have h_eq : (1 + Physics.Masses.IslandFromTodaMasses.M : Matrix (Fin 8) (Fin 8) ℤ) =
      -(Matrix.scalar (Fin 8) (-1) - Physics.Masses.IslandFromTodaMasses.M) := by
    ext i j
    by_cases hij : i = j
    · simp [hij]; ring
    · simp [hij]
  rw [h_eq, Matrix.det_neg, Fintype.card_fin, ← Matrix.eval_charpoly, charpoly_M_island,
    Polynomial.eval_pow]
  simp [p1]

end Physics.Stack.EightMassesTodaMatrix
