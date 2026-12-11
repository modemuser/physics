import Mathlib
import Physics.SpaceTime.DiracOnThePair
import Physics.Particles.Sixteen

/-!
# Antiparticle same mass and opposite charge on the model's pair

**Records:** CRY-760
**Shows:**
- **Equal characteristic polynomials and spectra of `V*` and `V_R` at the same momentum**: From `RH.parity_Vs` / `RH.VsR_eq` (`V_R(c, s) = T2 V*(c, -s) T2ᵀ`) and `CT.Vs_neg_eq` (`V*(c, -s) = S8 V*(c, s)ᵀ S8`), or directly by transposing `RH.backward_Vs_one` (`T1 V*(c, s) T1ᵀ = V_R(c, s)ᵀ`), the right-hand tick satisfies.
- `charpoly (VsR c s) = charpoly (Vs c (-s))`
- `charpoly (VsR c s) = charpoly (Vs c s)` (at the SAME momentum!)
- `charpoly (Vs c s + (Vs c s)ᵀ) = charpoly (VsR c s + (VsR c s)ᵀ)` (same `cos φ` spectrum).
- **Same mass shell in the 16×16 pair**: In `W_R = Wtick m c s` coupling `Vs` and `VsR` via `Kp = pairK T1`, every eigenstate `v ≠ 0` with `W_R v = e^{iω} v` and `(U + Uᵀ) v = 2 cos φ v` obeys `cos ω = cos m cos φ` (`RM.chain real shell`), and its conjugate branch `star v` obeys `W_R (star v) = e^{-iω} (star v)` with.
**Does not show:**
- Dynamical pair creation/annihilation, second quantization, an explicit Dirac charge-conjugation matrix acting simultaneously on `E8` weights and spacetime spinors (the `E8` charge pairing in `Sixteen` and the two-hand tick in `DiracOnThePair` are proved on their respective model objects, not unified into a single.
**Rests on:** none (mathematics only)
-/

namespace Physics.SpaceTime.AntiparticleSameMassOnThePair

open Matrix
open Physics.SpaceTime.CombinedTick
open Physics.Matter.RightHandIsBackward
open Physics.Matter.RealMeeting
open Physics.SpaceTime.DiracOnThePair
open Physics.Particles.Sixteen

noncomputable section

private theorem norm_one {cx sx cy sy cz sz : ℝ}
    (hx : cx ^ 2 + sx ^ 2 = 1) (hy : cy ^ 2 + sy ^ 2 = 1) (hz : cz ^ 2 + sz ^ 2 = 1) :
    (cx ^ 2 + sx ^ 2) * (cy ^ 2 + sy ^ 2) * (cz ^ 2 + sz ^ 2) = 1 := by
  rw [hx, hy, hz]; norm_num

/-- Conjugation by matrices `P, Q` with `Q * P = 1` preserves `Matrix.charpoly`. -/
theorem charpoly_conj_eq {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (P M Q : Matrix n n R) (hQP : Q * P = 1) :
    Matrix.charpoly (P * M * Q) = Matrix.charpoly M := by
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hQP, Matrix.one_mul]

/-- `VsR(c, s) = T1 * Vs(c, s)ᵀ * T1ᵀ` when `c_a² + s_a² = 1`. -/
theorem VsR_eq_T1_conj_transpose {cx sx cy sy cz sz : ℝ}
    (hx : cx ^ 2 + sx ^ 2 = 1) (hy : cy ^ 2 + sy ^ 2 = 1) (hz : cz ^ 2 + sz ^ 2 = 1) :
    VsR cx sx cy sy cz sz = T1 * (Vs cx sx cy sy cz sz)ᵀ * T1ᵀ := by
  have h := congrArg Matrix.transpose (backward_Vs_one cx sx cy sy cz sz (norm_one hx hy hz))
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc] at h
  simpa only [Matrix.mul_assoc] using h.symm

/-- `Vs(c, s) = T1ᵀ * VsR(c, s)ᵀ * T1` when `c_a² + s_a² = 1`. -/
theorem Vs_eq_T1t_conj_transpose {cx sx cy sy cz sz : ℝ}
    (hx : cx ^ 2 + sx ^ 2 = 1) (hy : cy ^ 2 + sy ^ 2 = 1) (hz : cz ^ 2 + sz ^ 2 = 1) :
    Vs cx sx cy sy cz sz = T1ᵀ * (VsR cx sx cy sy cz sz)ᵀ * T1 := by
  obtain ⟨t1, t2⟩ := T1_orth
  have h := backward_Vs_one cx sx cy sy cz sz (norm_one hx hy hz)
  calc Vs cx sx cy sy cz sz
      = (T1ᵀ * T1) * Vs cx sx cy sy cz sz * (T1ᵀ * T1) := by rw [t2, Matrix.one_mul, Matrix.mul_one]
    _ = T1ᵀ * (T1 * Vs cx sx cy sy cz sz * T1ᵀ) * T1 := by simp only [Matrix.mul_assoc]
    _ = T1ᵀ * (VsR cx sx cy sy cz sz)ᵀ * T1 := by rw [h]

/-- Characteristic polynomials of `VsR(c, s)` and `Vs(c, -s)` coincide (orthogonal similarity via `T2`). -/
theorem charpoly_VsR_eq_Vs_neg (cx sx cy sy cz sz : ℝ) :
    Matrix.charpoly (VsR cx sx cy sy cz sz) =
      Matrix.charpoly (Vs cx (-sx) cy (-sy) cz (-sz)) := by
  rw [VsR_eq]
  exact charpoly_conj_eq T2 _ T2ᵀ T2_orth.2

/-- Characteristic polynomials of `VsR(c, s)` and `Vs(c, s)` coincide at the SAME momentum. -/
theorem charpoly_VsR_eq_Vs {cx sx cy sy cz sz : ℝ}
    (hx : cx ^ 2 + sx ^ 2 = 1) (hy : cy ^ 2 + sy ^ 2 = 1) (hz : cz ^ 2 + sz ^ 2 = 1) :
    Matrix.charpoly (VsR cx sx cy sy cz sz) =
      Matrix.charpoly (Vs cx sx cy sy cz sz) := by
  rw [VsR_eq_T1_conj_transpose hx hy hz]
  rw [charpoly_conj_eq T1 _ T1ᵀ T1_orth.2, Matrix.charpoly_transpose]

/-- Characteristic polynomials of `Vs + Vsᵀ` and `VsR + VsRᵀ` coincide (shared `cos φ` spectrum). -/
theorem charpoly_sym_Vs_eq_VsR {cx sx cy sy cz sz : ℝ}
    (hx : cx ^ 2 + sx ^ 2 = 1) (hy : cy ^ 2 + sy ^ 2 = 1) (hz : cz ^ 2 + sz ^ 2 = 1) :
    Matrix.charpoly (Vs cx sx cy sy cz sz + (Vs cx sx cy sy cz sz)ᵀ) =
      Matrix.charpoly (VsR cx sx cy sy cz sz + (VsR cx sx cy sy cz sz)ᵀ) := by
  have h1 := VsR_eq_T1_conj_transpose hx hy hz
  have h2 := backward_Vs_one cx sx cy sy cz sz (norm_one hx hy hz)
  have hsum : VsR cx sx cy sy cz sz + (VsR cx sx cy sy cz sz)ᵀ =
      T1 * (Vs cx sx cy sy cz sz + (Vs cx sx cy sy cz sz)ᵀ) * T1ᵀ := by
    rw [Matrix.mul_add, Matrix.add_mul, ← h1, ← h2, add_comm]
  rw [hsum]
  exact (charpoly_conj_eq T1 _ T1ᵀ T1_orth.2).symm

/-- Entrywise complex conjugation commutes with multiplying by `cR M`. -/
private theorem star_cR_mulVec (M : Matrix W8 W8 ℝ) (v : W8 → ℂ) :
    star (cR M *ᵥ v) = cR M *ᵥ (star v) := by
  ext i
  simp [cR, Matrix.mulVec, dotProduct, Complex.conj_ofReal]

/-- Entrywise complex conjugation commutes with multiplying by `cM M`. -/
private theorem star_cM_mulVec {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (v : n → ℂ) :
    star (cM M *ᵥ v) = cM M *ᵥ (star v) := by
  ext i
  simp [cM, Matrix.mulVec, dotProduct, Complex.conj_ofReal]

/-- `l : ℂ` is an eigenvalue of `A : Matrix n n ℂ` iff `A.charpoly.eval l = 0`. -/
private theorem exists_eigenvector_iff_charpoly {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (l : ℂ) :
    (∃ v : n → ℂ, v ≠ 0 ∧ A *ᵥ v = l • v) ↔ A.charpoly.eval l = 0 := by
  rw [Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff]
  have hs : ∀ v : n → ℂ, Matrix.scalar n l *ᵥ v = l • v := fun v => by
    ext i; simp [Matrix.scalar_apply]
  constructor
  · rintro ⟨v, hv0, hv⟩
    exact ⟨v, hv0, by rw [Matrix.sub_mulVec, hs, hv, sub_self]⟩
  · rintro ⟨v, hv0, hv⟩
    refine ⟨v, hv0, ?_⟩
    rw [Matrix.sub_mulVec, hs, sub_eq_zero] at hv
    exact hv.symm

/-- Full complex eigenvalue coincidence of `Vs` and `VsR`. -/
theorem eigenvalues_Vs_iff_VsR {cx sx cy sy cz sz : ℝ}
    (hx : cx ^ 2 + sx ^ 2 = 1) (hy : cy ^ 2 + sy ^ 2 = 1) (hz : cz ^ 2 + sz ^ 2 = 1)
    (l : ℂ) :
    (∃ v : W8 → ℂ, v ≠ 0 ∧ cR (Vs cx sx cy sy cz sz) *ᵥ v = l • v) ↔
    (∃ w : W8 → ℂ, w ≠ 0 ∧ cR (VsR cx sx cy sy cz sz) *ᵥ w = l • w) := by
  rw [exists_eigenvector_iff_charpoly, exists_eigenvector_iff_charpoly]
  have hc : (cR (VsR cx sx cy sy cz sz)).charpoly = (cR (Vs cx sx cy sy cz sz)).charpoly := by
    unfold cR
    rw [Matrix.charpoly_map, Matrix.charpoly_map, charpoly_VsR_eq_Vs hx hy hz]
  rw [hc]

/-- Constructive eigenphase map: `w ↦ cR T1ᵀ *ᵥ star w` sends `e^{iφ}`-eigenvectors of `VsR`
to `e^{iφ}`-eigenvectors of `Vs`. -/
theorem VsR_eigenvector_to_Vs {cx sx cy sy cz sz φ : ℝ}
    (hx : cx ^ 2 + sx ^ 2 = 1) (hy : cy ^ 2 + sy ^ 2 = 1) (hz : cz ^ 2 + sz ^ 2 = 1)
    (w : W8 → ℂ) (hw : w ≠ 0)
    (hVR : cR (VsR cx sx cy sy cz sz) *ᵥ w = Complex.exp (φ * Complex.I) • w) :
    let v := cR T1ᵀ *ᵥ (star w)
    v ≠ 0 ∧ cR (Vs cx sx cy sy cz sz) *ᵥ v = Complex.exp (φ * Complex.I) • v := by
  intro v
  have hv0 : v ≠ 0 := by
    intro hvz
    have h1 : cR T1 *ᵥ v = star w := by
      change cR T1 *ᵥ (cR T1ᵀ *ᵥ star w) = star w
      rw [Matrix.mulVec_mulVec, ← cR_mul, T1_orth.1, cR_one, Matrix.one_mulVec]
    rw [hvz, Matrix.mulVec_zero] at h1
    apply hw
    have : w = star (star w) := (star_star w).symm
    rw [this, ← h1, star_zero]
  refine ⟨hv0, ?_⟩
  -- First show `cR (VsRᵀ) *ᵥ w = exp (-φ * I) • w`.
  have hVR_orth : VsR cx sx cy sy cz sz * (VsR cx sx cy sy cz sz)ᵀ = 1 ∧
      (VsR cx sx cy sy cz sz)ᵀ * VsR cx sx cy sy cz sz = 1 := by
    have ho := VsR_orth cx sx cy sy cz sz
    rwa [norm_one hx hy hz, one_smul] at ho
  have hVRt : cR (VsR cx sx cy sy cz sz)ᵀ *ᵥ w = Complex.exp (-(φ * Complex.I)) • w := by
    have h1 : cR (VsR cx sx cy sy cz sz)ᵀ *ᵥ (cR (VsR cx sx cy sy cz sz) *ᵥ w) = w := by
      rw [Matrix.mulVec_mulVec, ← cR_mul, hVR_orth.2, cR_one, Matrix.one_mulVec]
    rw [hVR, Matrix.mulVec_smul] at h1
    have he : Complex.exp (-(φ * Complex.I)) * Complex.exp (φ * Complex.I) = 1 := by
      rw [← Complex.exp_add]; simp
    calc cR (VsR cx sx cy sy cz sz)ᵀ *ᵥ w
        = (Complex.exp (-(φ * Complex.I)) * Complex.exp (φ * Complex.I)) •
            (cR (VsR cx sx cy sy cz sz)ᵀ *ᵥ w) := by rw [he, one_smul]
      _ = Complex.exp (-(φ * Complex.I)) •
            (Complex.exp (φ * Complex.I) • (cR (VsR cx sx cy sy cz sz)ᵀ *ᵥ w)) := by rw [smul_smul]
      _ = Complex.exp (-(φ * Complex.I)) • w := by rw [h1]
  -- Conjugate to get `cR (VsRᵀ) *ᵥ star w = exp (φ * I) • star w`.
  have hconj : cR (VsR cx sx cy sy cz sz)ᵀ *ᵥ (star w) = Complex.exp (φ * Complex.I) • (star w) := by
    have hs := congrArg star hVRt
    have hstar_exp : star (Complex.exp (-(φ * Complex.I))) = Complex.exp (φ * Complex.I) := by
      rw [Complex.star_def, ← Complex.exp_conj]
      congr 1
      simp [Complex.conj_ofReal]
    rw [star_cR_mulVec, star_smul, hstar_exp] at hs
    exact hs
  -- Apply `Vs = T1ᵀ * VsRᵀ * T1`.
  have hV : Vs cx sx cy sy cz sz = T1ᵀ * (VsR cx sx cy sy cz sz)ᵀ * T1 :=
    Vs_eq_T1t_conj_transpose hx hy hz
  calc cR (Vs cx sx cy sy cz sz) *ᵥ v
      = (cR (T1ᵀ * (VsR cx sx cy sy cz sz)ᵀ * T1) * cR T1ᵀ) *ᵥ star w := by
        rw [hV, Matrix.mulVec_mulVec]
    _ = cR T1ᵀ *ᵥ (cR (VsR cx sx cy sy cz sz)ᵀ *ᵥ star w) := by
        rw [← cR_mul, Matrix.mul_assoc _ T1 T1ᵀ, T1_orth.1, Matrix.mul_one, cR_mul,
          Matrix.mulVec_mulVec]
    _ = cR T1ᵀ *ᵥ (Complex.exp (φ * Complex.I) • star w) := by rw [hconj]
    _ = Complex.exp (φ * Complex.I) • v := by rw [Matrix.mulVec_smul]

/-- Hence `VsR` satisfies the exact same band law as `Vs` (`DP.band_law`). -/
theorem VsR_band_law {cx sx cy sy cz sz : ℝ}
    (hx : cx ^ 2 + sx ^ 2 = 1) (hy : cy ^ 2 + sy ^ 2 = 1) (hz : cz ^ 2 + sz ^ 2 = 1)
    (φ : ℝ) (w : W8 → ℂ) (hw : w ≠ 0)
    (hVR : cR (VsR cx sx cy sy cz sz) *ᵥ w = Complex.exp (φ * Complex.I) • w) :
    Complex.exp (2 * φ * Complex.I) = 1 ∨ Real.cos φ = cc cx cy cz ∨
      Real.cos (2 * φ) = pp cx sx cy sy cz sz := by
  obtain ⟨hv0, hv⟩ := VsR_eigenvector_to_Vs hx hy hz w hw hVR
  exact band_law hx hy hz φ _ hv0 hv

/-- Conjugating `Wtick m` by `pairZ = diag(1, -1)` negates the mass angle `m`, preserving `charpoly`. -/
theorem pairZ_conj_Wtick (m cx sx cy sy cz sz : ℝ) :
    (pairZ : Matrix P16 P16 ℝ) * Wtick m cx sx cy sy cz sz * pairZ =
      Wtick (-m) cx sx cy sy cz sz ∧
    Matrix.charpoly (Wtick m cx sx cy sy cz sz) =
      Matrix.charpoly (Wtick (-m) cx sx cy sy cz sz) := by
  have hZZ : (pairZ : Matrix P16 P16 ℝ) * pairZ = 1 := by
    simp [pairZ, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
  have hZKZ : (pairZ : Matrix P16 P16 ℝ) * Kp * pairZ = -Kp := by
    simp [pairZ, Kp, pairK, Matrix.fromBlocks_multiply, Matrix.fromBlocks_neg]
  have hZUZ : (pairZ : Matrix P16 P16 ℝ) * Utick cx sx cy sy cz sz * pairZ =
      Utick cx sx cy sy cz sz := by
    simp [pairZ, Utick, pairU, Matrix.fromBlocks_multiply]
  have hconj : (pairZ : Matrix P16 P16 ℝ) * Wtick m cx sx cy sy cz sz * pairZ =
      Wtick (-m) cx sx cy sy cz sz := by
    unfold Wtick Wt
    calc (pairZ : Matrix P16 P16 ℝ) * ((Real.cos m • (1 : Matrix P16 P16 ℝ) - Real.sin m • Kp) *
          Utick cx sx cy sy cz sz) * pairZ
        = ((pairZ : Matrix P16 P16 ℝ) * (Real.cos m • (1 : Matrix P16 P16 ℝ) - Real.sin m • Kp) *
            (pairZ * pairZ)) * Utick cx sx cy sy cz sz * pairZ := by
          rw [hZZ, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (pairZ * (Real.cos m • (1 : Matrix P16 P16 ℝ) - Real.sin m • Kp) * pairZ) *
            (pairZ * Utick cx sx cy sy cz sz * pairZ) := by
          simp only [Matrix.mul_assoc]
      _ = (Real.cos m • (1 : Matrix P16 P16 ℝ) - Real.sin m • (-Kp)) * Utick cx sx cy sy cz sz := by
          rw [hZUZ, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
            hZZ, Matrix.mul_smul, Matrix.smul_mul, hZKZ]
      _ = (Real.cos (-m) • (1 : Matrix P16 P16 ℝ) - Real.sin (-m) • Kp) *
            Utick cx sx cy sy cz sz := by
          rw [Real.cos_neg, Real.sin_neg, smul_neg, neg_smul]
  refine ⟨hconj, ?_⟩
  rw [← hconj]
  exact (charpoly_conj_eq pairZ _ pairZ hZZ).symm

/-- Conjugate branch of `Wtick` satisfies the opposite eigenphase `-ω` with the same `cos ω = cos m cos φ`. -/
theorem pair_conjugate_branch {cx sx cy sy cz sz : ℝ}
    (hx : cx ^ 2 + sx ^ 2 = 1) (hy : cy ^ 2 + sy ^ 2 = 1) (hz : cz ^ 2 + sz ^ 2 = 1)
    (m ω φ : ℝ) (v : P16 → ℂ) (hv0 : v ≠ 0)
    (hW : cM (Wtick m cx sx cy sy cz sz) *ᵥ v = Complex.exp (ω * Complex.I) • v)
    (hU : cM (Utick cx sx cy sy cz sz + (Utick cx sx cy sy cz sz)ᵀ) *ᵥ v =
      (2 * (Real.cos φ : ℂ)) • v) :
    Real.cos ω = Real.cos m * Real.cos φ ∧
    cM (Wtick m cx sx cy sy cz sz) *ᵥ (star v) = Complex.exp ((-ω) * Complex.I) • (star v) ∧
    Real.cos (-ω) = Real.cos m * Real.cos φ := by
  have h1 : Real.cos ω = Real.cos m * Real.cos φ :=
    tower_real_shell cx sx cy sy cz sz m ω φ hx hy hz v hv0 hW hU
  have hWstar : cM (Wtick m cx sx cy sy cz sz) *ᵥ (star v) =
      Complex.exp ((-ω) * Complex.I) • (star v) := by
    have hs := congrArg star hW
    have hstar_exp : star (Complex.exp (ω * Complex.I)) = Complex.exp ((-ω) * Complex.I) := by
      rw [Complex.star_def, ← Complex.exp_conj]
      congr 1
      simp [Complex.conj_ofReal]
    rw [star_cM_mulVec, star_smul, hstar_exp] at hs
    exact hs
  refine ⟨h1, hWstar, ?_⟩
  rw [Real.cos_neg]
  exact h1

/-- Linear charge `q3` negates on `-v`. -/
theorem q3_neg (v : Fin 8 → ℤ) : q3 (-v) = -q3 v := by
  unfold q3 Physics.E8.Ground.ceiling
  simp only [Pi.neg_apply]
  ring

/-- **Collecting theorem (`antiparticle_same_mass`).**
On the tower's own pair `(Vs, VsR)` (`CombinedTick`, `RightHandIsBackward`, `RealMeeting`,
`DiracOnThePair`) and `E8` sixteen (`Sixteen`):
1. `VsR(c, s)` has the same characteristic polynomial as BOTH `Vs(c, -s)` and `Vs(c, s)`, and
   `Vs + Vsᵀ` has the same characteristic polynomial as `VsR + VsRᵀ`.
2. `Vs` and `VsR` have the exact same complex eigenvalues, and `VsR` satisfies the exact same
   band law as `Vs`.
3. In the coupled 16×16 pair `W_R = Wtick m`, any eigenstate on a `2 cos φ`-eigenspace of
   `U + Uᵀ` satisfies `cos ω = cos m cos φ` together with its conjugate branch `star v` at `-ω`,
   and `pairZ` conjugates `Wtick m` to `Wtick (-m)` preserving `charpoly`.
4. On `Sixteen`, `Up` bijects with `evens`; every `v ∈ Up` has mirror `-v ∈ Down` with
   complementary odd plus set and opposite charge `q3 (-v) = -q3 v` (and `massPair v ∈ Up`
   with `q3 (massPair v) = -q3 v`), with symmetric charge counts `charge_counts`. -/
theorem antiparticle_same_mass (cx sx cy sy cz sz : ℝ)
    (hx : cx ^ 2 + sx ^ 2 = 1) (hy : cy ^ 2 + sy ^ 2 = 1) (hz : cz ^ 2 + sz ^ 2 = 1) :
    Matrix.charpoly (VsR cx sx cy sy cz sz) =
      Matrix.charpoly (Vs cx (-sx) cy (-sy) cz (-sz)) ∧
    Matrix.charpoly (VsR cx sx cy sy cz sz) =
      Matrix.charpoly (Vs cx sx cy sy cz sz) ∧
    Matrix.charpoly (Vs cx sx cy sy cz sz + (Vs cx sx cy sy cz sz)ᵀ) =
      Matrix.charpoly (VsR cx sx cy sy cz sz + (VsR cx sx cy sy cz sz)ᵀ) ∧
    (∀ l : ℂ,
      (∃ v : W8 → ℂ, v ≠ 0 ∧ cR (Vs cx sx cy sy cz sz) *ᵥ v = l • v) ↔
      (∃ w : W8 → ℂ, w ≠ 0 ∧ cR (VsR cx sx cy sy cz sz) *ᵥ w = l • w)) ∧
    (∀ (φ : ℝ) (w : W8 → ℂ), w ≠ 0 →
      cR (VsR cx sx cy sy cz sz) *ᵥ w = Complex.exp (φ * Complex.I) • w →
      Complex.exp (2 * φ * Complex.I) = 1 ∨ Real.cos φ = cc cx cy cz ∨
        Real.cos (2 * φ) = pp cx sx cy sy cz sz) ∧
    (∀ (m ω φ : ℝ) (v : P16 → ℂ), v ≠ 0 →
      cM (Wtick m cx sx cy sy cz sz) *ᵥ v = Complex.exp (ω * Complex.I) • v →
      cM (Utick cx sx cy sy cz sz + (Utick cx sx cy sy cz sz)ᵀ) *ᵥ v =
        (2 * (Real.cos φ : ℂ)) • v →
      Real.cos ω = Real.cos m * Real.cos φ ∧
      cM (Wtick m cx sx cy sy cz sz) *ᵥ (star v) = Complex.exp ((-ω) * Complex.I) • (star v) ∧
      Real.cos (-ω) = Real.cos m * Real.cos φ) ∧
    (∀ m : ℝ,
      (pairZ : Matrix P16 P16 ℝ) * Wtick m cx sx cy sy cz sz * pairZ =
        Wtick (-m) cx sx cy sy cz sz ∧
      Matrix.charpoly (Wtick m cx sx cy sy cz sz) =
        Matrix.charpoly (Wtick (-m) cx sx cy sy cz sz)) ∧
    (Set.BijOn plusSet Up (↑evens : Set (Finset (Fin 5))) ∧
      (∀ v ∈ Up, -v ∈ Down ∧ plusSet (-v) = (plusSet v)ᶜ ∧
        (plusSet (-v)).card % 2 = 1 ∧ q3 (-v) = -q3 v ∧
        q3 v = charge (plusSet v) ∧
        massPair v ∈ Up ∧ q3 (massPair v) = -q3 v) ∧
      ((evens.filter (fun s => charge s = 0)).card = 2 ∧
       (evens.filter (fun s => charge s = -2)).card = 3 ∧
       (evens.filter (fun s => charge s = 2)).card = 3 ∧
       (evens.filter (fun s => charge s = -1)).card = 3 ∧
       (evens.filter (fun s => charge s = 1)).card = 3 ∧
       (evens.filter (fun s => charge s = 3)).card = 1 ∧
       (evens.filter (fun s => charge s = -3)).card = 1)) := by
  refine ⟨charpoly_VsR_eq_Vs_neg cx sx cy sy cz sz,
    charpoly_VsR_eq_Vs hx hy hz,
    charpoly_sym_Vs_eq_VsR hx hy hz,
    eigenvalues_Vs_iff_VsR hx hy hz,
    VsR_band_law hx hy hz,
    fun m ω φ v hv0 hW hU => pair_conjugate_branch hx hy hz m ω φ v hv0 hW hU,
    fun m => pairZ_conj_Wtick m cx sx cy sy cz sz,
    up_bijOn, fun v hv => ?_, charge_counts⟩
  obtain ⟨hd1, hd2, hd3⟩ := down_is_odd hv
  obtain ⟨_, _, hqc⟩ := up_even_charge hv
  obtain ⟨hm1, _, hmq, _⟩ := massPair_on_up hv
  exact ⟨hd1, hd2, hd3, q3_neg v, hqc, hm1, hmq⟩

end

end Physics.SpaceTime.AntiparticleSameMassOnThePair

#print axioms Physics.SpaceTime.AntiparticleSameMassOnThePair.antiparticle_same_mass
