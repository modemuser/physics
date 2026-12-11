import Physics.SpaceTime.FourCopiesAndFourLinks

/-!
# The four copies as Hurwitz quaternions and the family cycle as conjugation

**Records:** CRY-869
**Shows:**
- **Shown (exact rational/integer arithmetic and finite checks over `rl`; no `sorry`, no axiom, no `native_decide`).**
- §0 Quaternion basis `qBasis` (`u, t 0 + t 1, t 0 + t 2, t 0 + t 3`), `quatToE8` / `e8ToQuat`, `quatToE8_isometry` (`pairQ8 (quatToE8 p) (quatToE8 q) = (p * star q).re`), `quatToE8_one` (`u`), `quatToE8_t` (`t j`), `quatToE8_tau` (`tau j`), `tQuat_even_minus`, and explicit `4 × 4` matrix representations `leftMat`,.
- §1 `roots_in_span_tau_eq_24` and D4 structure (`d4_mir_closed`, `d4_orth_six`, `d4Simple_cartan`, `d4Simple_span`, `d4Simple_linIndep`): the 24 roots of E8 in `span(tau)` are exactly `±(tau j + tau k)` and `±(tau j - tau k)` (`j < k`), closed under `ThreeSixtyFours.mir`, each orthogonal to 6 others, spanning the.
- §2 `tau_diff_are_carriers`: the twelve differences `tau j - tau k` (`j ≠ k`) are exactly the twelve carriers of `ThreeAndTheFourth.carryTab`.
- §3 `family_cycle_eq_conj_tau4`: exact `4 × 4` matrix and `Quaternion ℚ` identities for `s_8 ∘ s_7` (`conjTau4Mat`, `x ↦ tauQuat 3 * x * (tauQuat 3)⁻¹`) and `s_7 ∘ s_8` (`conjTau4InvMat`, `x ↦ (tauQuat 3)⁻¹ * x * tauQuat 3`), together with `Families.turn7`.
**Does not show:**
- Conjugation action of `s_8 ∘ s_7` outside `span(tau)` (the full 8-dimensional E8 automorphism extended by identity on `span(tau)^⊥` is computed in `quat.py`, not proved on all 240 roots here).
- Any physical identification of the Hurwitz units or the family cycle with particle masses or mixing.
**Rests on:** none (mathematics only)
-/

namespace Physics.SpaceTime.CopiesAsQuaternions

open Matrix Quaternion
open Physics.E8.Storeys
open Physics.Tick.ThreeSixtyFours (V pairD mir mir_single pairD_eq pair_single)
open Physics.Particles.Families (mem_rl α7 α8 actR turn7)
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Particles.ThreeAndTheFourth (carryTab)
open Physics.SpaceTime.FourCopiesAndFourLinks
  (cast8 pairQ8 pairQ8_eq_D pairQ8_cast pairQ8_symm pairQ8_add_left pairQ8_add_right
    pairQ8_sub_left pairQ8_sub_right pairQ8_smul_left pairQ8_smul_right pairQ8_neg_left
    twoTau tau tau_explicit tau_orthonormal pairs6 rPlusInt cast8_rPlusInt twelveRoots
    twelve_neutral_higgs u t u_explicit u_norm tau_pair_u t_orth_u t_gram t_sum_zero)

/-! ## §0 Quaternion identification and isometry -/

/-- The pure imaginary quaternion unit `i`. -/
def qi : Quaternion ℚ := ⟨0, 1, 0, 0⟩

/-- The pure imaginary quaternion unit `j`. -/
def qj : Quaternion ℚ := ⟨0, 0, 1, 0⟩

/-- The pure imaginary quaternion unit `k`. -/
def qk : Quaternion ℚ := ⟨0, 0, 0, 1⟩

/-- The standard quaternion basis `(1, i, j, k)`. -/
def qUnit : Fin 4 → Quaternion ℚ := ![1, qi, qj, qk]

/-- The orthonormal quaternion basis `(1, i, j, k)` inside `E8 ⊗ ℚ`:
`1 ↦ u`, `i ↦ t 0 + t 1`, `j ↦ t 0 + t 2`, `k ↦ t 0 + t 3`. -/
def qBasis : Fin 4 → (Fin 8 → ℚ) := ![u, t 0 + t 1, t 0 + t 2, t 0 + t 3]

private theorem u_orth_t (j : Fin 4) : pairQ8 u (t j) = 0 := by
  rw [pairQ8_symm, t_orth_u]

theorem qBasis_orthonormal (a b : Fin 4) :
    pairQ8 (qBasis a) (qBasis b) = if a = b then 1 else 0 := by
  fin_cases a <;> fin_cases b <;>
    simp [qBasis, pairQ8_add_left, pairQ8_add_right, u_norm, t_orth_u, u_orth_t, t_gram] <;>
    norm_num

/-- Components `(re, imI, imJ, imK)` of a rational quaternion as a `Fin 4 → ℚ` vector. -/
def quatToVec (q : Quaternion ℚ) : Fin 4 → ℚ := ![q.re, q.imI, q.imJ, q.imK]

/-- Reconstruct a rational quaternion from a `Fin 4 → ℚ` coordinate vector. -/
def vecToQuat (x : Fin 4 → ℚ) : Quaternion ℚ := ⟨x 0, x 1, x 2, x 3⟩

theorem vecToQuat_quatToVec (q : Quaternion ℚ) : vecToQuat (quatToVec q) = q := by
  ext <;> simp [vecToQuat, quatToVec]

theorem quatToVec_vecToQuat (x : Fin 4 → ℚ) : quatToVec (vecToQuat x) = x := by
  funext i; fin_cases i <;> simp [quatToVec, vecToQuat]

/-- Isometric embedding of `Quaternion ℚ` into `E8 ⊗ ℚ` sending `(1, i, j, k)` to `qBasis`. -/
def quatToE8 (q : Quaternion ℚ) : Fin 8 → ℚ :=
  q.re • qBasis 0 + q.imI • qBasis 1 + q.imJ • qBasis 2 + q.imK • qBasis 3

/-- Orthogonal projection of `E8 ⊗ ℚ` onto `Quaternion ℚ` along `qBasis`. -/
def e8ToQuat (x : Fin 8 → ℚ) : Quaternion ℚ :=
  ⟨pairQ8 x (qBasis 0), pairQ8 x (qBasis 1), pairQ8 x (qBasis 2), pairQ8 x (qBasis 3)⟩

theorem quatToE8_zero : quatToE8 0 = 0 := by
  funext a; simp [quatToE8]

theorem quatToE8_add (p q : Quaternion ℚ) :
    quatToE8 (p + q) = quatToE8 p + quatToE8 q := by
  funext a; simp [quatToE8]; ring

theorem quatToE8_sub (p q : Quaternion ℚ) :
    quatToE8 (p - q) = quatToE8 p - quatToE8 q := by
  funext a; simp [quatToE8]; ring

theorem quatToE8_neg (q : Quaternion ℚ) :
    quatToE8 (-q) = -quatToE8 q := by
  funext a; simp [quatToE8]; ring

theorem quatToE8_smul (c : ℚ) (q : Quaternion ℚ) :
    quatToE8 (c • q) = c • quatToE8 q := by
  funext a
  simp [quatToE8, smul_eq_mul]
  ring

theorem e8ToQuat_zero : e8ToQuat 0 = 0 := by
  ext <;> simp [e8ToQuat, pairQ8_eq_D]

theorem e8ToQuat_add (x y : Fin 8 → ℚ) :
    e8ToQuat (x + y) = e8ToQuat x + e8ToQuat y := by
  ext <;> simp [e8ToQuat, pairQ8_add_left]

theorem e8ToQuat_sub (x y : Fin 8 → ℚ) :
    e8ToQuat (x - y) = e8ToQuat x - e8ToQuat y := by
  ext <;> simp [e8ToQuat, pairQ8_sub_left]

theorem e8ToQuat_neg (x : Fin 8 → ℚ) :
    e8ToQuat (-x) = -e8ToQuat x := by
  ext <;> simp [e8ToQuat, pairQ8_neg_left]

theorem e8ToQuat_smul (c : ℚ) (x : Fin 8 → ℚ) :
    e8ToQuat (c • x) = c • e8ToQuat x := by
  ext <;> simp [e8ToQuat, pairQ8_smul_left, smul_eq_mul]

theorem e8ToQuat_quatToE8 (q : Quaternion ℚ) : e8ToQuat (quatToE8 q) = q := by
  ext <;> simp [e8ToQuat, quatToE8, pairQ8_add_left, pairQ8_smul_left, qBasis_orthonormal]

theorem quatToE8_injective : Function.Injective quatToE8 := by
  intro p q h
  have := congrArg e8ToQuat h
  simpa [e8ToQuat_quatToE8] using this

/-- **Isometry:** `quatToE8` preserves the Euclidean / quaternion inner product
`<p, q> = Re(p * star q) = p.re*q.re + p.imI*q.imI + p.imJ*q.imJ + p.imK*q.imK`. -/
theorem quatToE8_isometry_coords (p q : Quaternion ℚ) :
    pairQ8 (quatToE8 p) (quatToE8 q) =
      p.re * q.re + p.imI * q.imI + p.imJ * q.imJ + p.imK * q.imK := by
  simp only [quatToE8, pairQ8_add_left, pairQ8_add_right, pairQ8_smul_left, pairQ8_smul_right,
    qBasis_orthonormal]
  norm_num
  ring

theorem quatToE8_isometry (p q : Quaternion ℚ) :
    pairQ8 (quatToE8 p) (quatToE8 q) = (p * star q).re := by
  rw [quatToE8_isometry_coords]
  simp only [Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
    Quaternion.imK_star]
  ring

theorem quatToE8_normSq (q : Quaternion ℚ) :
    pairQ8 (quatToE8 q) (quatToE8 q) = q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 := by
  rw [quatToE8_isometry_coords]
  ring

/-- The four tetrahedral vectors `t 0 .. t 3` as pure imaginary half-integer quaternions
`(1/2)(±i ± j ± k)` with an even number of minus signs. -/
def tQuat : Fin 4 → Quaternion ℚ :=
  ![⟨0, 1 / 2, 1 / 2, 1 / 2⟩,
    ⟨0, 1 / 2, -1 / 2, -1 / 2⟩,
    ⟨0, -1 / 2, 1 / 2, -1 / 2⟩,
    ⟨0, -1 / 2, -1 / 2, 1 / 2⟩]

/-- The four copy vectors `tau 0 .. tau 3` as Hurwitz units `(1/2)(1 ± i ± j ± k)` with an even
number of minus signs. -/
def tauQuat : Fin 4 → Quaternion ℚ :=
  ![⟨1 / 2, 1 / 2, 1 / 2, 1 / 2⟩,
    ⟨1 / 2, 1 / 2, -1 / 2, -1 / 2⟩,
    ⟨1 / 2, -1 / 2, 1 / 2, -1 / 2⟩,
    ⟨1 / 2, -1 / 2, -1 / 2, 1 / 2⟩]

theorem tQuat_even_minus (j : Fin 4) :
    (tQuat j).re = 0 ∧
    ((tQuat j).imI = 1 / 2 ∨ (tQuat j).imI = -1 / 2) ∧
    ((tQuat j).imJ = 1 / 2 ∨ (tQuat j).imJ = -1 / 2) ∧
    ((tQuat j).imK = 1 / 2 ∨ (tQuat j).imK = -1 / 2) ∧
    (tQuat j).imI * (tQuat j).imJ * (tQuat j).imK = 1 / 8 := by
  fin_cases j <;> simp [tQuat] <;> norm_num

theorem tauQuat_eq_half_one_add_tQuat (j : Fin 4) :
    tauQuat j = (1 / 2 : ℚ) • (1 : Quaternion ℚ) + tQuat j := by
  fin_cases j <;> ext <;> simp [tauQuat, tQuat]

theorem quatToE8_one : quatToE8 1 = u := by
  funext a; simp [quatToE8, qBasis]

theorem quatToE8_units :
    quatToE8 1 = u ∧ quatToE8 qi = t 0 + t 1 ∧ quatToE8 qj = t 0 + t 2 ∧
      quatToE8 qk = t 0 + t 3 := by
  refine ⟨quatToE8_one, ?_, ?_, ?_⟩ <;> funext a <;> simp [quatToE8, qi, qj, qk, qBasis]

theorem quatToE8_t (j : Fin 4) : quatToE8 (tQuat j) = t j := by
  have ⟨ht0, ht1, ht2, ht3⟩ := tau_explicit
  fin_cases j <;> funext a <;> fin_cases a <;>
    simp [quatToE8, tQuat, qBasis, t, ht0, ht1, ht2, ht3, u_explicit] <;> norm_num

theorem quatToE8_tau (j : Fin 4) : quatToE8 (tauQuat j) = tau j := by
  have ⟨ht0, ht1, ht2, ht3⟩ := tau_explicit
  fin_cases j <;> funext a <;> fin_cases a <;>
    simp [quatToE8, tauQuat, qBasis, t, ht0, ht1, ht2, ht3, u_explicit] <;> norm_num

theorem e8ToQuat_u : e8ToQuat u = 1 := by
  rw [← quatToE8_one, e8ToQuat_quatToE8]

theorem e8ToQuat_t (j : Fin 4) : e8ToQuat (t j) = tQuat j := by
  rw [← quatToE8_t j, e8ToQuat_quatToE8]

theorem e8ToQuat_tau (j : Fin 4) : e8ToQuat (tau j) = tauQuat j := by
  rw [← quatToE8_tau j, e8ToQuat_quatToE8]

/-- Explicit `4 × 4` matrix of left multiplication `x ↦ q * x` in the `(1, i, j, k)` basis. -/
def leftMat (q : Quaternion ℚ) : Matrix (Fin 4) (Fin 4) ℚ :=
  !![q.re, -q.imI, -q.imJ, -q.imK;
     q.imI, q.re, -q.imK, q.imJ;
     q.imJ, q.imK, q.re, -q.imI;
     q.imK, -q.imJ, q.imI, q.re]

theorem leftMat_mulVec (q x : Quaternion ℚ) :
    leftMat q *ᵥ quatToVec x = quatToVec (q * x) := by
  funext a
  fin_cases a <;>
    simp [leftMat, quatToVec, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;>
    ring

/-- Explicit `4 × 4` matrix of right multiplication `x ↦ x * q` in the `(1, i, j, k)` basis. -/
def rightMat (q : Quaternion ℚ) : Matrix (Fin 4) (Fin 4) ℚ :=
  !![q.re, -q.imI, -q.imJ, -q.imK;
     q.imI, q.re, q.imK, -q.imJ;
     q.imJ, -q.imK, q.re, q.imI;
     q.imK, q.imJ, -q.imI, q.re]

theorem rightMat_mulVec (q x : Quaternion ℚ) :
    rightMat q *ᵥ quatToVec x = quatToVec (x * q) := by
  funext a
  fin_cases a <;>
    simp [rightMat, quatToVec, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;>
    ring

/-- Explicit `4 × 4` matrix of conjugation `x ↦ q * x * star q` in the `(1, i, j, k)` basis. -/
def conjStarMat (q : Quaternion ℚ) : Matrix (Fin 4) (Fin 4) ℚ :=
  leftMat q * rightMat (star q)

theorem conjStarMat_mulVec (q x : Quaternion ℚ) :
    conjStarMat q *ᵥ quatToVec x = quatToVec (q * x * star q) := by
  unfold conjStarMat
  rw [← Matrix.mulVec_mulVec, rightMat_mulVec, leftMat_mulVec, mul_assoc]

/-! ## §1 The 24 roots of E8 in `span(tau)` form D4 -/

/-- Membership in `span(tau)` expressed as equality with the orthogonal projection `quatToE8 (e8ToQuat x)`. -/
def InSpanTau (x : Fin 8 → ℚ) : Prop := quatToE8 (e8ToQuat x) = x

private theorem qBasis_in_span_tau (a : Fin 4) :
    ∃ c : Fin 4 → ℚ, qBasis a = ∑ j : Fin 4, c j • tau j := by
  fin_cases a
  · refine ⟨![1 / 2, 1 / 2, 1 / 2, 1 / 2], ?_⟩
    funext i; have ⟨ht0, ht1, ht2, ht3⟩ := tau_explicit; fin_cases i <;>
      simp [qBasis, u_explicit, ht0, ht1, ht2, ht3, Fin.sum_univ_four] <;> norm_num
  · refine ⟨![1 / 2, 1 / 2, -1 / 2, -1 / 2], ?_⟩
    funext i; have ⟨ht0, ht1, ht2, ht3⟩ := tau_explicit; fin_cases i <;>
      simp [qBasis, t, u_explicit, ht0, ht1, ht2, ht3, Fin.sum_univ_four] <;> norm_num
  · refine ⟨![1 / 2, -1 / 2, 1 / 2, -1 / 2], ?_⟩
    funext i; have ⟨ht0, ht1, ht2, ht3⟩ := tau_explicit; fin_cases i <;>
      simp [qBasis, t, u_explicit, ht0, ht1, ht2, ht3, Fin.sum_univ_four] <;> norm_num
  · refine ⟨![1 / 2, -1 / 2, -1 / 2, 1 / 2], ?_⟩
    funext i; have ⟨ht0, ht1, ht2, ht3⟩ := tau_explicit; fin_cases i <;>
      simp [qBasis, t, u_explicit, ht0, ht1, ht2, ht3, Fin.sum_univ_four] <;> norm_num

theorem inSpanTau_iff_mem_span (x : Fin 8 → ℚ) :
    InSpanTau x ↔ ∃ c : Fin 4 → ℚ, x = ∑ j : Fin 4, c j • tau j := by
  constructor
  · intro hx
    have hc : ∀ a : Fin 4, ∃ c : Fin 4 → ℚ, qBasis a = ∑ j : Fin 4, c j • tau j :=
      qBasis_in_span_tau
    obtain ⟨c0, h0⟩ := hc 0
    obtain ⟨c1, h1⟩ := hc 1
    obtain ⟨c2, h2⟩ := hc 2
    obtain ⟨c3, h3⟩ := hc 3
    let q := e8ToQuat x
    refine ⟨fun j => q.re * c0 j + q.imI * c1 j + q.imJ * c2 j + q.imK * c3 j, ?_⟩
    calc x = quatToE8 q := hx.symm
      _ = q.re • qBasis 0 + q.imI • qBasis 1 + q.imJ • qBasis 2 + q.imK • qBasis 3 := rfl
      _ = q.re • (∑ j, c0 j • tau j) + q.imI • (∑ j, c1 j • tau j) +
            q.imJ • (∑ j, c2 j • tau j) + q.imK • (∑ j, c3 j • tau j) := by
          rw [h0, h1, h2, h3]
      _ = ∑ j : Fin 4, (q.re * c0 j + q.imI * c1 j + q.imJ * c2 j + q.imK * c3 j) • tau j := by
          funext a
          simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Fin.sum_univ_four]
          ring
  · rintro ⟨c, rfl⟩
    unfold InSpanTau
    have hsum : ∑ j : Fin 4, c j • tau j = quatToE8 (∑ j : Fin 4, c j • tauQuat j) := by
      simp only [Fin.sum_univ_four, quatToE8_add, quatToE8_smul, quatToE8_tau]
    rw [hsum, e8ToQuat_quatToE8]

theorem proj_eq_sum_tau (x : Fin 8 → ℚ) :
    quatToE8 (e8ToQuat x) = ∑ j : Fin 4, pairQ8 x (tau j) • tau j := by
  have htau0 : tau 0 = (1/2 : ℚ) • qBasis 0 + (1/2 : ℚ) • qBasis 1 + (1/2 : ℚ) • qBasis 2 + (1/2 : ℚ) • qBasis 3 := by
    rw [← quatToE8_tau 0]; simp [quatToE8, tauQuat]
  have htau1 : tau 1 = (1/2 : ℚ) • qBasis 0 + (1/2 : ℚ) • qBasis 1 + (-1/2 : ℚ) • qBasis 2 + (-1/2 : ℚ) • qBasis 3 := by
    rw [← quatToE8_tau 1]; simp [quatToE8, tauQuat]
  have htau2 : tau 2 = (1/2 : ℚ) • qBasis 0 + (-1/2 : ℚ) • qBasis 1 + (1/2 : ℚ) • qBasis 2 + (-1/2 : ℚ) • qBasis 3 := by
    rw [← quatToE8_tau 2]; simp [quatToE8, tauQuat]
  have htau3 : tau 3 = (1/2 : ℚ) • qBasis 0 + (-1/2 : ℚ) • qBasis 1 + (-1/2 : ℚ) • qBasis 2 + (1/2 : ℚ) • qBasis 3 := by
    rw [← quatToE8_tau 3]; simp [quatToE8, tauQuat]
  funext a
  simp only [quatToE8, e8ToQuat, Fin.sum_univ_four, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [htau0, htau1, htau2, htau3]
  simp only [pairQ8_add_right, pairQ8_smul_right, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private theorem pairQ8_cast_tau (v : V) (j : Fin 4) :
    pairQ8 (cast8 v) (tau j) = (pairD v (twoTau j) : ℚ) / 2 := by
  unfold tau
  rw [pairQ8_smul_right, pairQ8_cast]
  ring

theorem inSpanTau_cast8_iff (v : V) :
    InSpanTau (cast8 v) ↔ (4 : ℤ) • v = ∑ j : Fin 4, pairD v (twoTau j) • twoTau j := by
  unfold InSpanTau
  rw [proj_eq_sum_tau]
  have hcast : (∑ j : Fin 4, pairQ8 (cast8 v) (tau j) • tau j) =
      (1 / 4 : ℚ) • cast8 (∑ j : Fin 4, pairD v (twoTau j) • twoTau j) := by
    rw [Fin.sum_univ_four, pairQ8_cast_tau, pairQ8_cast_tau, pairQ8_cast_tau, pairQ8_cast_tau]
    funext a
    simp only [Fin.sum_univ_four, tau, cast8, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    push_cast
    ring
  rw [hcast]
  constructor
  · intro h
    funext a
    have ha := congrFun h a
    simp only [Pi.smul_apply, smul_eq_mul, cast8, Finset.sum_apply, Fin.sum_univ_four,
      Pi.add_apply] at ha ⊢
    have hq : ((4 * v a : ℤ) : ℚ) =
        (((pairD v (twoTau 0) • twoTau 0 + pairD v (twoTau 1) • twoTau 1 +
          pairD v (twoTau 2) • twoTau 2 + pairD v (twoTau 3) • twoTau 3) a : ℤ) : ℚ) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      push_cast at ha ⊢
      linarith
    exact_mod_cast hq
  · intro h
    funext a
    have ha := congrFun h a
    simp only [Pi.smul_apply, smul_eq_mul, cast8] at ha ⊢
    have hq : ((4 * v a : ℤ) : ℚ) = (((∑ j : Fin 4, pairD v (twoTau j) • twoTau j) a : ℤ) : ℚ) := by
      exact_mod_cast ha
    push_cast at hq
    linarith

/-- The 24 roots of `span(tau)`: the 12 neutral Higgs-shaped roots `±(tau j + tau k)`
(`twelveRoots`) together with the 12 carriers `tau j - tau k` (`carryTab`). -/
def d4Roots : List V :=
  twelveRoots ++ carryTab.map (fun p => p.2.2)

private theorem d4Roots_len_nodup_check : d4Roots.length = 24 ∧ d4Roots.Nodup := by
  decide +kernel

private theorem d4Roots_mem_rl_check : ∀ r ∈ d4Roots, r ∈ rl := by
  decide +kernel

private theorem rl_inSpanTau_check :
    ∀ v ∈ rl, ((4 : ℤ) • v = ∑ j : Fin 4, pairD v (twoTau j) • twoTau j) ↔ v ∈ d4Roots := by
  decide +kernel

/-- **(1a) Exactly 24 roots of E8 lie in `span(tau)`, and they are `±(tau j + tau k)` and
`±(tau j - tau k)` (`twelveRoots ++ carryTab.map (·.2.2)`).** -/
theorem roots_in_span_tau_eq_24 :
    d4Roots.length = 24 ∧
    d4Roots.Nodup ∧
    (∀ v : V, IsRoot E8 v ∧ InSpanTau (cast8 v) ↔ v ∈ d4Roots) := by
  refine ⟨d4Roots_len_nodup_check.1, d4Roots_len_nodup_check.2, fun v => ?_⟩
  rw [mem_rl, inSpanTau_cast8_iff]
  constructor
  · rintro ⟨hv, hsp⟩
    exact (rl_inSpanTau_check v hv).1 hsp
  · intro hmem
    have hv := d4Roots_mem_rl_check v hmem
    exact ⟨hv, (rl_inSpanTau_check v hv).2 hmem⟩

/-- **(1b) Closure of the 24 roots under their own reflections `ThreeSixtyFours.mir`.** -/
theorem d4_mir_closed : ∀ r ∈ d4Roots, ∀ v ∈ d4Roots, mir r v ∈ d4Roots := by
  decide +kernel

/-- **(1c) Each root in `d4Roots` is orthogonal to 6 others.** -/
theorem d4_orth_six :
    ∀ r ∈ d4Roots, (d4Roots.filter fun v => decide (pairD r v = 0)).length = 6 := by
  decide +kernel

/-- Explicit 4 simple roots of D4 in `span(tau)`:
`(-α7, -α8, θ, rPlusInt 2 3) = (tau 0 - tau 1, tau 1 - tau 2, tau 2 - tau 3, tau 2 + tau 3)`. -/
def d4Simple : Fin 4 → V :=
  ![-α7, -α8, Physics.E8.Storeys.θ, rPlusInt 2 3]

/-- Standard D4 Cartan matrix (with node `1` as the central branch node). -/
def d4Cartan : Matrix (Fin 4) (Fin 4) ℤ :=
  !![2, -1, 0, 0;
     -1, 2, -1, -1;
     0, -1, 2, 0;
     0, -1, 0, 2]

theorem d4Simple_mem : ∀ i : Fin 4, d4Simple i ∈ d4Roots := by
  decide +kernel

theorem d4Simple_cartan : ∀ i j : Fin 4, pairD (d4Simple i) (d4Simple j) = d4Cartan i j := by
  intro i j; fin_cases i <;> fin_cases j <;> decide +kernel

private theorem two_d4Simple_eq :
    (2 : ℤ) • d4Simple 0 = twoTau 0 - twoTau 1 ∧
    (2 : ℤ) • d4Simple 1 = twoTau 1 - twoTau 2 ∧
    (2 : ℤ) • d4Simple 2 = twoTau 2 - twoTau 3 ∧
    (2 : ℤ) • d4Simple 3 = twoTau 2 + twoTau 3 := by
  decide +kernel

theorem d4Simple_eq_tau :
    cast8 (d4Simple 0) = tau 0 - tau 1 ∧
    cast8 (d4Simple 1) = tau 1 - tau 2 ∧
    cast8 (d4Simple 2) = tau 2 - tau 3 ∧
    cast8 (d4Simple 3) = tau 2 + tau 3 := by
  have ⟨h0, h1, h2, h3⟩ := two_d4Simple_eq
  refine ⟨?_, ?_, ?_, ?_⟩ <;> funext a <;>
    simp only [cast8, tau, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  · have ha : (2 * d4Simple 0 a : ℚ) = (twoTau 0 a - twoTau 1 a : ℤ) := by
      exact_mod_cast congrFun h0 a
    push_cast at ha; linarith
  · have ha : (2 * d4Simple 1 a : ℚ) = (twoTau 1 a - twoTau 2 a : ℤ) := by
      exact_mod_cast congrFun h1 a
    push_cast at ha; linarith
  · have ha : (2 * d4Simple 2 a : ℚ) = (twoTau 2 a - twoTau 3 a : ℤ) := by
      exact_mod_cast congrFun h2 a
    push_cast at ha; linarith
  · have ha : (2 * d4Simple 3 a : ℚ) = (twoTau 2 a + twoTau 3 a : ℤ) := by
      exact_mod_cast congrFun h3 a
    push_cast at ha; linarith

/-- Every `tau j` is a rational linear combination of `d4Simple 0..3` (and vice versa), so the
4 simple roots span `span(tau)` and have rank 4. -/
theorem d4Simple_span_tau (j : Fin 4) :
    ∃ c : Fin 4 → ℚ, tau j = ∑ i : Fin 4, c i • cast8 (d4Simple i) := by
  have ⟨h0, h1, h2, h3⟩ := d4Simple_eq_tau
  fin_cases j
  · refine ⟨![1, 1, 1 / 2, 1 / 2], ?_⟩
    funext a
    have ha0 := congrFun h0 a; have ha1 := congrFun h1 a
    have ha2 := congrFun h2 a; have ha3 := congrFun h3 a
    simp only [Pi.sub_apply, Pi.add_apply] at ha0 ha1 ha2 ha3
    simp [Fin.sum_univ_four, ha0, ha1, ha2, ha3]
    ring
  · refine ⟨![0, 1, 1 / 2, 1 / 2], ?_⟩
    funext a
    have ha1 := congrFun h1 a; have ha2 := congrFun h2 a; have ha3 := congrFun h3 a
    simp only [Pi.sub_apply, Pi.add_apply] at ha1 ha2 ha3
    simp [Fin.sum_univ_four, ha1, ha2, ha3]
    ring
  · refine ⟨![0, 0, 1 / 2, 1 / 2], ?_⟩
    funext a
    have ha2 := congrFun h2 a; have ha3 := congrFun h3 a
    simp only [Pi.sub_apply, Pi.add_apply] at ha2 ha3
    simp [Fin.sum_univ_four, ha2, ha3]
    ring
  · refine ⟨![0, 0, -1 / 2, 1 / 2], ?_⟩
    funext a
    have ha2 := congrFun h2 a; have ha3 := congrFun h3 a
    simp only [Pi.sub_apply, Pi.add_apply] at ha2 ha3
    simp [Fin.sum_univ_four, ha2, ha3]
    ring

theorem d4Simple_linIndep (c : Fin 4 → ℚ) :
    (∑ i : Fin 4, c i • cast8 (d4Simple i)) = 0 → c = 0 := by
  intro h
  have hp : ∀ k : Fin 4, pairQ8 (∑ i : Fin 4, c i • cast8 (d4Simple i)) (cast8 (d4Simple k)) = 0 := by
    intro k; rw [h]; simp [pairQ8_eq_D]
  have hc : ∀ k : Fin 4, ∑ i : Fin 4, c i * (d4Cartan i k : ℚ) = 0 := by
    intro k
    have hpk := hp k
    simp only [Fin.sum_univ_four, pairQ8_add_left, pairQ8_smul_left, pairQ8_cast] at hpk
    simp_rw [d4Simple_cartan] at hpk
    rw [Fin.sum_univ_four]
    exact hpk
  have h0 := hc 0
  have h1 := hc 1
  have h2 := hc 2
  have h3 := hc 3
  norm_num [d4Cartan, Fin.sum_univ_four] at h0 h1 h2 h3
  funext i; fin_cases i <;> dsimp <;> linarith

/-- Every root in `d4Roots` is an integer linear combination of `d4Simple 0..3`. -/
private theorem d4Roots_int_span_check :
    ∀ r ∈ d4Roots,
      ∃ a0 ∈ ([-2, -1, 0, 1, 2] : List ℤ),
      ∃ a1 ∈ ([-2, -1, 0, 1, 2] : List ℤ),
      ∃ a2 ∈ ([-2, -1, 0, 1, 2] : List ℤ),
      ∃ a3 ∈ ([-2, -1, 0, 1, 2] : List ℤ),
      r = a0 • d4Simple 0 + a1 • d4Simple 1 + a2 • d4Simple 2 + a3 • d4Simple 3 := by
  decide +kernel

theorem d4Roots_int_span (r : V) (hr : r ∈ d4Roots) :
    ∃ a : Fin 4 → ℤ, r = ∑ i : Fin 4, a i • d4Simple i := by
  obtain ⟨a0, _, a1, _, a2, _, a3, _, heq⟩ := d4Roots_int_span_check r hr
  refine ⟨![a0, a1, a2, a3], ?_⟩
  rw [heq]
  simp only [Fin.sum_univ_four]
  rfl

/-! ## §2 `tau j - tau k` (`j ≠ k`) are the twelve carriers of `ThreeAndTheFourth.carryTab` -/

private theorem carryTab_twoTau_check :
    ∀ p ∈ carryTab, p.1 ≠ p.2.1 ∧ (2 : ℤ) • p.2.2 = twoTau p.2.1 - twoTau p.1 := by
  decide +kernel

private theorem diff_in_carryTab_check :
    ∀ j k : Fin 4, j ≠ k → ∃ p ∈ carryTab, p.1 = k ∧ p.2.1 = j := by
  decide +kernel

private theorem twoTau_diff_eq_cast (j k : Fin 4) (d : V)
    (hd : (2 : ℤ) • d = twoTau j - twoTau k) :
    cast8 d = tau j - tau k := by
  funext a
  have ha : (2 * d a : ℚ) = (twoTau j a - twoTau k a : ℤ) := by
    exact_mod_cast congrFun hd a
  push_cast at ha
  simp only [cast8, tau, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  linarith

/-- **(2) The twelve differences `tau j - tau k` (`j ≠ k`) are the twelve carriers of
`ThreeAndTheFourth.carryTab`.** Specifically:
- every entry `(k, j, d) ∈ carryTab` satisfies `k ≠ j` and `cast8 d = tau j - tau k` (carrying
  copy `k` onto copy `j`);
- conversely, for every `j ≠ k`, `tau j - tau k` equals `cast8 d` for the unique `(k, j, d)` entry
  of `carryTab`. -/
theorem tau_diff_are_carriers :
    (carryTab.length = 12 ∧ (carryTab.map fun p => p.2.2).Nodup) ∧
    (∀ p ∈ carryTab, p.1 ≠ p.2.1 ∧ cast8 p.2.2 = tau p.2.1 - tau p.1) ∧
    (∀ j k : Fin 4, j ≠ k → ∃ d : V, (k, j, d) ∈ carryTab ∧ cast8 d = tau j - tau k) := by
  refine ⟨⟨by decide, by decide +kernel⟩, ?_, ?_⟩
  · intro p hp
    obtain ⟨hne, htwo⟩ := carryTab_twoTau_check p hp
    exact ⟨hne, twoTau_diff_eq_cast p.2.1 p.1 p.2.2 htwo⟩
  · intro j k hne
    obtain ⟨p, hp, hk, hj⟩ := diff_in_carryTab_check j k hne
    obtain ⟨_, htwo⟩ := carryTab_twoTau_check p hp
    rcases p with ⟨p1, p2, d⟩
    dsimp only at hk hj htwo
    rw [hk, hj] at hp htwo
    exact ⟨d, hp, twoTau_diff_eq_cast j k d htwo⟩

/-! ## §3 The family cycle `s_8 ∘ s_7` (and `s_7 ∘ s_8`) equals conjugation by `tau_4` / `tau_4⁻¹` -/

/-- Rational simple reflection in Bourbaki node `k + 1` (`k : Fin 8`). -/
def reflQ (k : Fin 8) (x : Fin 8 → ℚ) : Fin 8 → ℚ :=
  x - pairQ8 x (cast8 (Pi.single k 1)) • cast8 (Pi.single k 1)

theorem reflQ_add (k : Fin 8) (x y : Fin 8 → ℚ) :
    reflQ k (x + y) = reflQ k x + reflQ k y := by
  funext i
  simp only [reflQ, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, pairQ8_add_left]
  ring

theorem reflQ_sub (k : Fin 8) (x y : Fin 8 → ℚ) :
    reflQ k (x - y) = reflQ k x - reflQ k y := by
  funext i
  simp only [reflQ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, pairQ8_sub_left]
  ring

theorem reflQ_smul (k : Fin 8) (c : ℚ) (x : Fin 8 → ℚ) :
    reflQ k (c • x) = c • reflQ k x := by
  funext i
  simp only [reflQ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, pairQ8_smul_left]
  ring

theorem reflQ_cast (k : Fin 8) (v : V) :
    reflQ k (cast8 v) = cast8 (Physics.E8.Storeys.refl E8 k v) := by
  funext i
  have hp : pairQ8 (cast8 v) (cast8 (Pi.single k 1)) = ((E8 *ᵥ v) k : ℚ) := by
    rw [pairQ8_cast, pairD_eq, pair_single]
  simp only [reflQ, Physics.E8.Storeys.refl, cast8, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hp]
  push_cast
  rfl

/-- `s_8 ∘ s_7` on `E8 ⊗ ℚ`: reflect in node 7 (index 6), then in node 8 (index 7). -/
def s8s7Q (x : Fin 8 → ℚ) : Fin 8 → ℚ := reflQ 7 (reflQ 6 x)

/-- `s_7 ∘ s_8` on `E8 ⊗ ℚ` (`Families.turn7` extended to `ℚ`): reflect in node 8, then in node 7. -/
def s7s8Q (x : Fin 8 → ℚ) : Fin 8 → ℚ := reflQ 6 (reflQ 7 x)

theorem s8s7Q_add (x y : Fin 8 → ℚ) : s8s7Q (x + y) = s8s7Q x + s8s7Q y := by
  unfold s8s7Q; rw [reflQ_add, reflQ_add]

theorem s8s7Q_sub (x y : Fin 8 → ℚ) : s8s7Q (x - y) = s8s7Q x - s8s7Q y := by
  unfold s8s7Q; rw [reflQ_sub, reflQ_sub]

theorem s8s7Q_smul (c : ℚ) (x : Fin 8 → ℚ) : s8s7Q (c • x) = c • s8s7Q x := by
  unfold s8s7Q; rw [reflQ_smul, reflQ_smul]

theorem s7s8Q_add (x y : Fin 8 → ℚ) : s7s8Q (x + y) = s7s8Q x + s7s8Q y := by
  unfold s7s8Q; rw [reflQ_add, reflQ_add]

theorem s7s8Q_sub (x y : Fin 8 → ℚ) : s7s8Q (x - y) = s7s8Q x - s7s8Q y := by
  unfold s7s8Q; rw [reflQ_sub, reflQ_sub]

theorem s7s8Q_smul (c : ℚ) (x : Fin 8 → ℚ) : s7s8Q (c • x) = c • s7s8Q x := by
  unfold s7s8Q; rw [reflQ_smul, reflQ_smul]

private theorem S_zero (w : V) : Physics.Particles.Families.S 0 w = Physics.E8.Storeys.refl E8 6 w := by
  unfold Physics.Particles.Families.S
  rw [ite_eq_left_iff]; intro h; contradiction

private theorem S_one (w : V) : Physics.Particles.Families.S 1 w = Physics.E8.Storeys.refl E8 7 w := by
  unfold Physics.Particles.Families.S
  simp

theorem s7s8Q_cast (v : V) : s7s8Q (cast8 v) = cast8 (turn7 v) := by
  unfold s7s8Q turn7
  simp only [actR]
  rw [S_zero, S_one, reflQ_cast, reflQ_cast]

theorem s8s7Q_cast (v : V) : s8s7Q (cast8 v) = cast8 (actR [1, 0] v) := by
  unfold s8s7Q
  simp only [actR]
  rw [S_one, S_zero, reflQ_cast, reflQ_cast]

private theorem s8s7_twoTau_check :
    actR [1, 0] (twoTau 0) = twoTau 2 ∧
    actR [1, 0] (twoTau 1) = twoTau 0 ∧
    actR [1, 0] (twoTau 2) = twoTau 1 ∧
    actR [1, 0] (twoTau 3) = twoTau 3 := by
  decide +kernel

private theorem s7s8_twoTau_check :
    turn7 (twoTau 0) = twoTau 1 ∧
    turn7 (twoTau 1) = twoTau 2 ∧
    turn7 (twoTau 2) = twoTau 0 ∧
    turn7 (twoTau 3) = twoTau 3 := by
  decide +kernel

theorem s8s7Q_tau :
    s8s7Q (tau 0) = tau 2 ∧ s8s7Q (tau 1) = tau 0 ∧
    s8s7Q (tau 2) = tau 1 ∧ s8s7Q (tau 3) = tau 3 := by
  have ⟨h0, h1, h2, h3⟩ := s8s7_twoTau_check
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [tau, s8s7Q_smul, s8s7Q_cast]
  · rw [h0]
  · rw [h1]
  · rw [h2]
  · rw [h3]

theorem s7s8Q_tau :
    s7s8Q (tau 0) = tau 1 ∧ s7s8Q (tau 1) = tau 2 ∧
    s7s8Q (tau 2) = tau 0 ∧ s7s8Q (tau 3) = tau 3 := by
  have ⟨h0, h1, h2, h3⟩ := s7s8_twoTau_check
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [tau, s7s8Q_smul, s7s8Q_cast]
  · rw [h0]
  · rw [h1]
  · rw [h2]
  · rw [h3]

/-- Action of `s_8 ∘ s_7` on the quaternion basis `(1, i, j, k)`:
`1 ↦ 1`, `i ↦ j`, `j ↦ -k`, `k ↦ -i`. -/
theorem s8s7Q_qBasis :
    s8s7Q (qBasis 0) = qBasis 0 ∧ s8s7Q (qBasis 1) = qBasis 2 ∧
    s8s7Q (qBasis 2) = -qBasis 3 ∧ s8s7Q (qBasis 3) = -qBasis 1 := by
  have ⟨hs0, hs1, hs2, hs3⟩ := s8s7Q_tau
  have hu : u = (1 / 2 : ℚ) • (tau 0 + tau 1 + tau 2 + tau 3) := by
    funext a; simp [u, Fin.sum_univ_four]
  have hsu : s8s7Q u = u := by
    rw [hu, s8s7Q_smul, s8s7Q_add, s8s7Q_add, s8s7Q_add, hs0, hs1, hs2, hs3]
    funext a; simp [Pi.add_apply]; ring
  have hsum : t 0 + t 1 + t 2 + t 3 = 0 := by
    simpa [Fin.sum_univ_four] using t_sum_zero
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [qBasis] using hsu
  · change s8s7Q (t 0 + t 1) = t 0 + t 2
    simp only [FourCopiesAndFourLinks.t, s8s7Q_add, s8s7Q_sub, s8s7Q_smul, hs0, hs1, hsu]
    funext a; simp; ring
  · change s8s7Q (t 0 + t 2) = -(t 0 + t 3)
    simp only [FourCopiesAndFourLinks.t, s8s7Q_add, s8s7Q_sub, s8s7Q_smul, hs0, hs2, hsu]
    funext a
    have ha := congrFun hsum a
    simp [FourCopiesAndFourLinks.t] at ha ⊢
    linarith
  · change s8s7Q (t 0 + t 3) = -(t 0 + t 1)
    simp only [FourCopiesAndFourLinks.t, s8s7Q_add, s8s7Q_sub, s8s7Q_smul, hs0, hs3, hsu]
    funext a
    have ha := congrFun hsum a
    simp [FourCopiesAndFourLinks.t] at ha ⊢
    linarith

/-- Action of `s_7 ∘ s_8` (`turn7`) on the quaternion basis `(1, i, j, k)`:
`1 ↦ 1`, `i ↦ -k`, `j ↦ i`, `k ↦ -j`. -/
theorem s7s8Q_qBasis :
    s7s8Q (qBasis 0) = qBasis 0 ∧ s7s8Q (qBasis 1) = -qBasis 3 ∧
    s7s8Q (qBasis 2) = qBasis 1 ∧ s7s8Q (qBasis 3) = -qBasis 2 := by
  have ⟨hs0, hs1, hs2, hs3⟩ := s7s8Q_tau
  have hu : u = (1 / 2 : ℚ) • (tau 0 + tau 1 + tau 2 + tau 3) := by
    funext a; simp [u, Fin.sum_univ_four]
  have hsu : s7s8Q u = u := by
    rw [hu, s7s8Q_smul, s7s8Q_add, s7s8Q_add, s7s8Q_add, hs0, hs1, hs2, hs3]
    funext a; simp [Pi.add_apply]; ring
  have hsum : t 0 + t 1 + t 2 + t 3 = 0 := by
    simpa [Fin.sum_univ_four] using t_sum_zero
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [qBasis] using hsu
  · change s7s8Q (t 0 + t 1) = -(t 0 + t 3)
    simp only [FourCopiesAndFourLinks.t, s7s8Q_add, s7s8Q_sub, s7s8Q_smul, hs0, hs1, hsu]
    funext a
    have ha := congrFun hsum a
    simp [FourCopiesAndFourLinks.t] at ha ⊢
    linarith
  · change s7s8Q (t 0 + t 2) = t 0 + t 1
    simp only [FourCopiesAndFourLinks.t, s7s8Q_add, s7s8Q_sub, s7s8Q_smul, hs0, hs2, hsu]
    funext a; simp; ring
  · change s7s8Q (t 0 + t 3) = -(t 0 + t 2)
    simp only [FourCopiesAndFourLinks.t, s7s8Q_add, s7s8Q_sub, s7s8Q_smul, hs0, hs3, hsu]
    funext a
    have ha := congrFun hsum a
    simp [FourCopiesAndFourLinks.t] at ha ⊢
    linarith

/-- Explicit `4 × 4` matrix of conjugation `x ↦ tauQuat 3 * x * (tauQuat 3)⁻¹` in `(1, i, j, k)`. -/
def conjTau4Mat : Matrix (Fin 4) (Fin 4) ℚ :=
  !![1, 0, 0, 0;
     0, 0, 0, -1;
     0, 1, 0, 0;
     0, 0, -1, 0]

/-- Explicit `4 × 4` matrix of inverse conjugation `x ↦ (tauQuat 3)⁻¹ * x * tauQuat 3` in `(1, i, j, k)`. -/
def conjTau4InvMat : Matrix (Fin 4) (Fin 4) ℚ :=
  !![1, 0, 0, 0;
     0, 0, 1, 0;
     0, 0, 0, -1;
     0, -1, 0, 0]

/-- The `4 × 4` matrix of a linear operator `f : (Fin 8 → ℚ) → (Fin 8 → ℚ)` restricted to
`span(tau)` in the quaternion basis `qBasis`. -/
def restrictMat (f : (Fin 8 → ℚ) → (Fin 8 → ℚ)) : Matrix (Fin 4) (Fin 4) ℚ :=
  Matrix.of fun a b => pairQ8 (f (qBasis b)) (qBasis a)

theorem tauQuat_mul_star (j : Fin 4) : tauQuat j * star (tauQuat j) = 1 := by
  fin_cases j <;> ext <;> simp [tauQuat] <;> norm_num

theorem star_mul_tauQuat (j : Fin 4) : star (tauQuat j) * tauQuat j = 1 := by
  fin_cases j <;> ext <;> simp [tauQuat] <;> norm_num

theorem tauQuat_ne_zero (j : Fin 4) : tauQuat j ≠ 0 := by
  intro h
  have hr := congrArg (fun q : Quaternion ℚ => q.re) h
  revert hr
  fin_cases j <;> simp [tauQuat]

/-- In `Quaternion ℚ`, `(tauQuat j)⁻¹ = star (tauQuat j)`. -/
theorem tauQuat_inv (j : Fin 4) : (tauQuat j)⁻¹ = star (tauQuat j) := by
  calc (tauQuat j)⁻¹ = (tauQuat j)⁻¹ * 1 := (mul_one _).symm
    _ = (tauQuat j)⁻¹ * (tauQuat j * star (tauQuat j)) := by rw [tauQuat_mul_star j]
    _ = ((tauQuat j)⁻¹ * tauQuat j) * star (tauQuat j) := by rw [mul_assoc]
    _ = 1 * star (tauQuat j) := by rw [inv_mul_cancel₀ (tauQuat_ne_zero j)]
    _ = star (tauQuat j) := one_mul _

theorem restrictMat_s8s7Q : restrictMat s8s7Q = conjTau4Mat := by
  have ⟨h0, h1, h2, h3⟩ := s8s7Q_qBasis
  ext a b
  fin_cases b <;> fin_cases a <;>
    simp [restrictMat, conjTau4Mat, h0, h1, h2, h3, pairQ8_neg_left, qBasis_orthonormal]

theorem restrictMat_s7s8Q : restrictMat s7s8Q = conjTau4InvMat := by
  have ⟨h0, h1, h2, h3⟩ := s7s8Q_qBasis
  ext a b
  fin_cases b <;> fin_cases a <;>
    simp [restrictMat, conjTau4InvMat, h0, h1, h2, h3, pairQ8_neg_left, qBasis_orthonormal]

theorem conjStarMat_tau4 : conjStarMat (tauQuat 3) = conjTau4Mat := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [conjStarMat, leftMat, rightMat, conjTau4Mat, tauQuat, Matrix.mul_apply,
      Fin.sum_univ_four] <;>
    norm_num

theorem conjStarMat_tau4_inv : conjStarMat (star (tauQuat 3)) = conjTau4InvMat := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [conjStarMat, leftMat, rightMat, conjTau4InvMat, tauQuat, Matrix.mul_apply,
      Fin.sum_univ_four] <;>
    norm_num

/-- **(3) The family cycle `s_8 ∘ s_7` (and `s_7 ∘ s_8`) equals conjugation by `tau_4` (and `tau_4⁻¹`),
both as `4 × 4` matrices on `span(tau)` and directly on `Quaternion ℚ` via `quatToE8`.** -/
theorem family_cycle_eq_conj_tau4 :
    (restrictMat s8s7Q = conjTau4Mat ∧ conjStarMat (tauQuat 3) = conjTau4Mat) ∧
    (restrictMat s7s8Q = conjTau4InvMat ∧ conjStarMat (star (tauQuat 3)) = conjTau4InvMat) ∧
    (∀ q : Quaternion ℚ,
      s8s7Q (quatToE8 q) = quatToE8 (tauQuat 3 * q * (tauQuat 3)⁻¹) ∧
      quatToVec (e8ToQuat (s8s7Q (quatToE8 q))) = conjTau4Mat *ᵥ quatToVec q) ∧
    (∀ q : Quaternion ℚ,
      s7s8Q (quatToE8 q) = quatToE8 ((tauQuat 3)⁻¹ * q * tauQuat 3) ∧
      quatToVec (e8ToQuat (s7s8Q (quatToE8 q))) = conjTau4InvMat *ᵥ quatToVec q) := by
  refine ⟨⟨restrictMat_s8s7Q, conjStarMat_tau4⟩, ⟨restrictMat_s7s8Q, conjStarMat_tau4_inv⟩, ?_, ?_⟩
  · intro q
    have hconj : s8s7Q (quatToE8 q) = quatToE8 (tauQuat 3 * q * (tauQuat 3)⁻¹) := by
      have ⟨h0, h1, h2, h3⟩ := s8s7Q_qBasis
      rw [tauQuat_inv 3]
      have hq : tauQuat 3 * q * star (tauQuat 3) =
          ⟨q.re, -q.imK, q.imI, -q.imJ⟩ := by
        ext <;> simp [tauQuat] <;> ring
      rw [hq]
      simp only [quatToE8]
      rw [s8s7Q_add, s8s7Q_add, s8s7Q_add, s8s7Q_smul, s8s7Q_smul, s8s7Q_smul, s8s7Q_smul,
        h0, h1, h2, h3]
      funext a
      simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
      ring
    refine ⟨hconj, ?_⟩
    rw [hconj, e8ToQuat_quatToE8, tauQuat_inv 3, ← conjStarMat_mulVec, conjStarMat_tau4]
  · intro q
    have hconj : s7s8Q (quatToE8 q) = quatToE8 ((tauQuat 3)⁻¹ * q * tauQuat 3) := by
      have ⟨h0, h1, h2, h3⟩ := s7s8Q_qBasis
      rw [tauQuat_inv 3]
      have hq : star (tauQuat 3) * q * tauQuat 3 =
          ⟨q.re, q.imJ, -q.imK, -q.imI⟩ := by
        ext <;> simp [tauQuat] <;> ring
      rw [hq]
      simp only [quatToE8]
      rw [s7s8Q_add, s7s8Q_add, s7s8Q_add, s7s8Q_smul, s7s8Q_smul, s7s8Q_smul, s7s8Q_smul,
        h0, h1, h2, h3]
      funext a
      simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
      ring
    refine ⟨hconj, ?_⟩
    rw [hconj, e8ToQuat_quatToE8, tauQuat_inv 3,
      show star (tauQuat 3) * q * tauQuat 3 = star (tauQuat 3) * q * star (star (tauQuat 3)) by
        rw [star_star],
      ← conjStarMat_mulVec, conjStarMat_tau4_inv]

/-! ## §4 `(tauQuat j) ^ 3 = -1` in `Quaternion ℚ` -/

theorem tauQuat_sq (j : Fin 4) : (tauQuat j) ^ 2 = tauQuat j - 1 := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, pow_add, pow_one]
  fin_cases j <;> ext <;> simp [tauQuat] <;> norm_num

/-- **(4) Each copy Hurwitz unit `tauQuat j` satisfies `(tauQuat j) ^ 3 = -1` in `Quaternion ℚ`
(a third of a turn in 3-space, sixth root of unity in `ℍ`). -/
theorem tauQuat_cube (j : Fin 4) : (tauQuat j) ^ 3 = -1 := by
  rw [show (3 : ℕ) = 1 + 1 + 1 from rfl, pow_add, pow_add, pow_one]
  fin_cases j <;> ext <;> simp [tauQuat] <;> norm_num

end Physics.SpaceTime.CopiesAsQuaternions
