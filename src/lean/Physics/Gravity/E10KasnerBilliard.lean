import Mathlib
import Physics.Stack.RecurrenceAndLadder
import Physics.Billiard.ChiralCliffordAndKasner
import Physics.Particles.E10126AndE11E12GravityLine

/-!
# `E_{10}` / `D = 11` Kasner Billiard, `3 + 1` BKL Gauss Map, and `E_8 / E_9 / E_{10}` Reversible Non-Recurrence & Loschmidt Dichotomy

**Records:** CRY-131, CRY-142, CRY-265, CRY-387, CRY-454
**Shows:**
- **`E10DeWitt_UniqueD10_And_WallEmbedding` (§1):**
- Exact `d`-dimensional DeWitt superspace metric `dewittG d` and inverse `dewittGInv d` with `dewittG d * dewittGInv d = 1` and `dewittGInv d * dewittG d = 1` for every `d >= 2`.
- Exact `3`-form electric wall norm squared `alphaEl d ⬝ᵥ (dewittGInv d *ᵥ alphaEl d) = 3 - 9 / (d - 1)` for every `d >= 3`, forcing **`d = 10` (`D = 11`) uniqueness** (`3 - 9 / (d - 1) = 2 <-> d = 10`, with `d = 9` giving `15 / 8 != 2`).
- Direct link to `ChiralCliffordAndKasner.PhiDW_Q` and `E10126AndE11E12GravityLine.cartanE 10`: `PhiDW_Qᵀ * dewittG 10 * PhiDW_Q = (cartanE 10).map Int.cast`, `(dewittG 10 * PhiDW_Q) *ᵥ e_1 = alphaEl 10`, and the `D = 11` gravitational curvature root `gravRoot10 = ![1, 3, 4, 7, 6, 5, 4, 3, 2, 1]` satisfies `nrmE 10.
- **`E10KasnerSphere_WeylReflections_And_Cusp` (§2):**
**Does not show:**
- Demoted back to open (30 Nov 2026 honest audit): the verified Lean proof in [Physics/Gravity/E10KasnerBilliard, Reached/BigBangHeatDeathCMBAndArrowOfTime, Reached/RiemannBigBangBounceThomsonCMBAndKacEnsembleArrow] is a top-down target specification (continuum.
- Demoted back to open (30 Nov 2026 honest audit): the verified Lean proof in [Physics/Gravity/E10KasnerBilliard, Reached/BigBangHeatDeathCMBAndArrowOfTime, Reached/CasiniBekensteinSecondLawAndHolography,.
**Rests on:** none (mathematics only)
-/

namespace Physics.Gravity.E10KasnerBilliard

open Matrix BigOperators Filter Topology Set
open scoped Topology
open Physics.E8.Storeys Physics.SpaceTime Physics.Tick Physics.Billiard Physics.E8 Physics.Particles Physics.Stack
open Physics.Stack.RecurrenceAndLadder
open Physics.Billiard.ChiralCliffordAndKasner
open Physics.Particles.E10126AndE11E12GravityLine

/-! ## §1 Exact `d = 10` (`D = 11`) DeWitt Metric Uniqueness & `E_{10}` Wall Embedding -/

/-- `d`-dimensional DeWitt superspace metric `G_{AB} = delta_{AB} - 1` on `Fin d`. -/
def dewittG (d : ℕ) : Matrix (Fin d) (Fin d) ℚ :=
  Matrix.of fun i j => (if i = j then 1 else 0) - 1

/-- Inverse `d`-dimensional DeWitt superspace metric `G^{AB} = delta_{AB} - 1 / (d - 1)`. -/
def dewittGInv (d : ℕ) : Matrix (Fin d) (Fin d) ℚ :=
  Matrix.of fun i j => (if i = j then 1 else 0) - 1 / ((d : ℚ) - 1)

/-- `3`-form electric wall covector `alpha_el = (1, 1, 1, 0, ..., 0)` in `Fin d → ℚ`. -/
def alphaEl (d : ℕ) : Fin d → ℚ :=
  fun i => if i.val < 3 then 1 else 0

/-- `D = 11` gravitational curvature root `[1, 3, 4, 7, 6, 5, 4, 3, 2, 1]` in `E_{10}` simple-root
coordinates. -/
def gravRoot10 : Fin 10 → ℤ := ![1, 3, 4, 7, 6, 5, 4, 3, 2, 1]

/-- `D = 11` gravitational curvature wall covector `(2, 0, 0, 1, 1, 1, 1, 1, 1, 1)` in DeWitt
coordinates. -/
def alphaGrav10 : Fin 10 → ℚ := ![2, 0, 0, 1, 1, 1, 1, 1, 1, 1]

private lemma dewittG_symm (d : ℕ) : (dewittG d)ᵀ = dewittG d := by
  ext i j
  simp [dewittG, eq_comm]

private lemma dewittGInv_symm (d : ℕ) : (dewittGInv d)ᵀ = dewittGInv d := by
  ext i j
  simp [dewittGInv, eq_comm]

theorem dewittG_mul_dewittGInv {d : ℕ} (hd : 2 ≤ d) :
    dewittG d * dewittGInv d = 1 := by
  have hd1 : ((d : ℚ) - 1) ≠ 0 := by
    have : (2 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
    linarith
  ext i j
  simp only [Matrix.mul_apply, dewittG, dewittGInv, Matrix.of_apply, Matrix.one_apply]
  have hterm : ∀ k : Fin d,
      ((if i = k then (1 : ℚ) else 0) - 1) * ((if k = j then (1 : ℚ) else 0) - 1 / ((d : ℚ) - 1)) =
      (if k = i then (if k = j then (1 : ℚ) else 0) else 0) -
      (if k = i then (1 : ℚ) / ((d : ℚ) - 1) else 0) -
      (if k = j then (1 : ℚ) else 0) + 1 / ((d : ℚ) - 1) := by
    intro k
    by_cases hki : k = i <;> by_cases hkj : k = j
    · subst hki; subst hkj; simp <;> ring
    · subst hki; simp [hkj, Ne.symm hkj] <;> ring
    · subst hkj; simp [hki, Ne.symm hki] <;> ring
    · simp [hki, hkj, Ne.symm hki] <;> ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  by_cases hij : i = j
  · subst hij; simp; field_simp [hd1]; ring
  · simp [hij]; field_simp [hd1]; ring

theorem dewittGInv_mul_dewittG {d : ℕ} (hd : 2 ≤ d) :
    dewittGInv d * dewittG d = 1 := by
  have h := congrArg Matrix.transpose (dewittG_mul_dewittGInv hd)
  rw [Matrix.transpose_mul, dewittGInv_symm, dewittG_symm, Matrix.transpose_one] at h
  exact h

private lemma sum_lt3_eq {d : ℕ} (hd : 3 ≤ d) (f : Fin d → ℚ) :
    (∑ j : Fin d, if j.val < 3 then f j else 0) =
      f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ := by
  let S : Finset (Fin d) := Finset.univ.filter fun j : Fin d => j.val < 3
  have hS : S = {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} := by
    ext x
    simp [S, Fin.ext_iff]
    omega
  have h01 : (⟨0, by omega⟩ : Fin d) ∉ ({⟨1, by omega⟩, ⟨2, by omega⟩} : Finset (Fin d)) := by
    simp [Fin.ext_iff]
  have h12 : (⟨1, by omega⟩ : Fin d) ∉ ({⟨2, by omega⟩} : Finset (Fin d)) := by
    simp [Fin.ext_iff]
  calc (∑ j : Fin d, if j.val < 3 then f j else 0)
      = ∑ j ∈ S, f j := by simp [S, Finset.sum_filter]
    _ = f ⟨0, by omega⟩ + (f ⟨1, by omega⟩ + f ⟨2, by omega⟩) := by
        rw [hS, Finset.sum_insert h01, Finset.sum_insert h12, Finset.sum_singleton]
    _ = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ := by ring

theorem alphaEl_norm_sq {d : ℕ} (hd : 3 ≤ d) :
    alphaEl d ⬝ᵥ (dewittGInv d *ᵥ alphaEl d) = 3 - 9 / ((d : ℚ) - 1) := by
  have hsum : (∑ j : Fin d, alphaEl d j) = 3 := by
    unfold alphaEl
    rw [sum_lt3_eq hd (fun _ => (1 : ℚ))]
    norm_num
  have hmv : ∀ i : Fin d, (dewittGInv d *ᵥ alphaEl d) i = alphaEl d i - 3 / ((d : ℚ) - 1) := by
    intro i
    simp only [Matrix.mulVec, dotProduct, dewittGInv, Matrix.of_apply]
    have hterm : ∀ j : Fin d,
        ((if i = j then (1 : ℚ) else 0) - 1 / ((d : ℚ) - 1)) * alphaEl d j =
        (if j = i then alphaEl d j else 0) - (1 / ((d : ℚ) - 1)) * alphaEl d j := by
      intro j
      by_cases hji : j = i
      · subst hji; simp; try ring
      · have hij : i ≠ j := fun h => hji h.symm
        simp [hji, hij]; try ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      ← Finset.mul_sum, hsum]
    ring
  simp only [dotProduct, alphaEl, ite_mul, one_mul, zero_mul, sum_lt3_eq hd (fun i => (dewittGInv d *ᵥ alphaEl d) i)]
  rw [hmv ⟨0, by omega⟩, hmv ⟨1, by omega⟩, hmv ⟨2, by omega⟩]
  simp only [alphaEl]
  norm_num
  ring

private lemma cartanCN10_eq_cartanE10 : PocketLadder.cartanCN 10 = cartanE 10 := by
  decide +kernel

private lemma gravRoot10_nrm_check : nrmE 10 gravRoot10 = 2 := by
  decide +kernel

private lemma threePhiDW_mulVec_gravRoot10 :
    threePhiDW *ᵥ gravRoot10 = ![3, -3, -3, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

private lemma GDeWitt_mulVec_phiGrav :
    GDeWitt *ᵥ (![1, -1, -1, 0, 0, 0, 0, 0, 0, 0] : Fin 10 → ℤ) = ![2, 0, 0, 1, 1, 1, 1, 1, 1, 1] := by
  decide +kernel

private lemma GDeWitt_threePhiDW_e1 :
    GDeWitt *ᵥ (threePhiDW *ᵥ eVec 10 1) = ![3, 3, 3, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

private lemma alphaGrav10_norm_check :
    alphaGrav10 ⬝ᵥ (dewittGInv 10 *ᵥ alphaGrav10) = 2 := by
  simp only [alphaGrav10, dewittGInv, Matrix.mulVec, dotProduct, Matrix.of_apply,
    Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num

private lemma dewittG10_eq_map :
    dewittG 10 = GDeWitt.map (Int.cast : ℤ → ℚ) := by
  ext i j
  simp [dewittG, GDeWitt]

private lemma mulVec_intCast_rat {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) (v : Fin n → ℤ) :
    M.map (Int.cast : ℤ → ℚ) *ᵥ (fun i => (v i : ℚ)) = fun i => ((M *ᵥ v) i : ℚ) := by
  ext i
  simp [Matrix.mulVec, dotProduct]

/-- **Theorem 1 (`E10DeWitt_UniqueD10_And_WallEmbedding`, `shape, not a result`):**
1. General DeWitt inverse identity `dewittG d * dewittGInv d = 1 = dewittGInv d * dewittG d` (`2 ≤ d`).
2. `3`-form electric wall norm squared `3 - 9 / (d - 1)` (`3 ≤ d`), uniquely selecting
   `d = 10` (`D = 11`, norm^2 `= 2`) and ruling out `d = 9` (`15 / 8 ≠ 2`).
3. Exact isometry `PhiDW_Qᵀ * dewittG 10 * PhiDW_Q = (cartanE 10).map Int.cast`, identification of
   `alphaEl 10` as `(dewittG 10 * PhiDW_Q) *ᵥ e_1`, and exact embedding of the `D = 11`
   gravitational curvature root `gravRoot10 = ![1, 3, 4, 7, 6, 5, 4, 3, 2, 1]` (`nrmE 10 = 2`,
   DeWitt vector `![1, -1, -1, 0, ..., 0]`, wall covector `alphaGrav10 = ![2, 0, 0, 1, ..., 1]`
   with norm^2 `= 2`). -/
theorem E10DeWitt_UniqueD10_And_WallEmbedding :
    (∀ d : ℕ, 2 ≤ d → dewittG d * dewittGInv d = 1 ∧ dewittGInv d * dewittG d = 1) ∧
    (∀ d : ℕ, 3 ≤ d →
      alphaEl d ⬝ᵥ (dewittGInv d *ᵥ alphaEl d) = 3 - 9 / ((d : ℚ) - 1) ∧
      (alphaEl d ⬝ᵥ (dewittGInv d *ᵥ alphaEl d) = 2 ↔ d = 10)) ∧
    (alphaEl 9 ⬝ᵥ (dewittGInv 9 *ᵥ alphaEl 9) = 15 / 8 ∧ (15 / 8 : ℚ) ≠ 2) ∧
    PhiDW_Qᵀ * dewittG 10 * PhiDW_Q = (cartanE 10).map (Int.cast : ℤ → ℚ) ∧
    (dewittG 10 * PhiDW_Q) *ᵥ (fun i => (eVec 10 1 i : ℚ)) = alphaEl 10 ∧
    nrmE 10 gravRoot10 = 2 ∧
    PhiDW_Q *ᵥ (fun i => (gravRoot10 i : ℚ)) = ![1, -1, -1, 0, 0, 0, 0, 0, 0, 0] ∧
    dewittG 10 *ᵥ (PhiDW_Q *ᵥ (fun i => (gravRoot10 i : ℚ))) = alphaGrav10 ∧
    alphaGrav10 ⬝ᵥ (dewittGInv 10 *ᵥ alphaGrav10) = 2 := by
  have huniq : ∀ d : ℕ, 3 ≤ d →
      alphaEl d ⬝ᵥ (dewittGInv d *ᵥ alphaEl d) = 3 - 9 / ((d : ℚ) - 1) ∧
      (alphaEl d ⬝ᵥ (dewittGInv d *ᵥ alphaEl d) = 2 ↔ d = 10) := by
    intro d hd
    have hnrm := alphaEl_norm_sq hd
    have hd1 : ((d : ℚ) - 1) ≠ 0 := by
      have : (3 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
      linarith
    refine ⟨hnrm, ?_⟩
    rw [hnrm]
    constructor
    · intro heq
      have hdiv : 9 / ((d : ℚ) - 1) = 1 := by linarith
      field_simp [hd1] at hdiv
      have hdq : (d : ℚ) = 10 := by linarith
      exact_mod_cast hdq
    · rintro rfl; norm_num
  have h9 : alphaEl 9 ⬝ᵥ (dewittGInv 9 *ᵥ alphaEl 9) = 15 / 8 ∧ (15 / 8 : ℚ) ≠ 2 := by
    have := alphaEl_norm_sq (d := 9) (by omega)
    constructor
    · rw [this]; norm_num
    · norm_num
  have hiso : PhiDW_Qᵀ * dewittG 10 * PhiDW_Q = (cartanE 10).map (Int.cast : ℤ → ℚ) := by
    have h := E10_DeWitt_Kasner_isometry_and_lehmer_poly.2.1
    rw [dewittG10_eq_map, h, cartanCN10_eq_cartanE10]
  have hel1 : (dewittG 10 * PhiDW_Q) *ᵥ (fun i => (eVec 10 1 i : ℚ)) = alphaEl 10 := by
    rw [← Matrix.mulVec_mulVec, dewittG10_eq_map]
    unfold PhiDW_Q
    rw [Matrix.smul_mulVec, mulVec_intCast_rat, Matrix.mulVec_smul, mulVec_intCast_rat,
      GDeWitt_threePhiDW_e1]
    ext i
    fin_cases i <;> simp [alphaEl] <;> norm_num
  have hphiGrav : PhiDW_Q *ᵥ (fun i => (gravRoot10 i : ℚ)) = ![1, -1, -1, 0, 0, 0, 0, 0, 0, 0] := by
    unfold PhiDW_Q
    rw [Matrix.smul_mulVec, mulVec_intCast_rat, threePhiDW_mulVec_gravRoot10]
    ext i
    fin_cases i <;> norm_num
  have halphaGrav : dewittG 10 *ᵥ (PhiDW_Q *ᵥ (fun i => (gravRoot10 i : ℚ))) = alphaGrav10 := by
    rw [hphiGrav, dewittG10_eq_map]
    have hcast : (![1, -1, -1, 0, 0, 0, 0, 0, 0, 0] : Fin 10 → ℚ) =
        fun i => ((![1, -1, -1, 0, 0, 0, 0, 0, 0, 0] : Fin 10 → ℤ) i : ℚ) := by
      ext i; fin_cases i <;> norm_num
    rw [hcast, mulVec_intCast_rat, GDeWitt_mulVec_phiGrav]
    ext i; fin_cases i <;> simp [alphaGrav10]
  exact ⟨fun d hd => ⟨dewittG_mul_dewittGInv hd, dewittGInv_mul_dewittG hd⟩,
    huniq, h9, hiso, hel1, gravRoot10_nrm_check, hphiGrav, halphaGrav, alphaGrav10_norm_check⟩

/-! ## §2 Exact `10D` `E_{10}` Kasner Sphere & Exact Weyl Wall Reflections -/

/-- General `d`-dimensional vacuum Kasner conditions: `sum p_i = 1` and `sum p_i^2 = 1`. -/
def IsKasner (d : ℕ) (p : Fin d → ℝ) : Prop :=
  (∑ i : Fin d, p i = 1) ∧ (∑ i : Fin d, p i ^ 2 = 1)

/-- `10D` `E_{10}` Kasner sphere `S^8`: `sum p_i = 1` and `sum p_i^2 = 1`. -/
abbrev IsKasner10 (p : Fin 10 → ℝ) : Prop := IsKasner 10 p

/-- Real DeWitt quadratic form `G_DW(v, v) = sum v_i^2 - (sum v_i)^2` on `Fin 10 → ℝ`. -/
def dewittForm10 (v : Fin 10 → ℝ) : ℝ :=
  (∑ i : Fin 10, v i ^ 2) - (∑ i : Fin 10, v i) ^ 2

/-- `A_9` symmetry wall reflection swapping exponents `p a` and `p b`. -/
def swapKasner10 (a b : Fin 10) (p : Fin 10 → ℝ) : Fin 10 → ℝ :=
  fun i => p (Equiv.swap a b i)

/-- Unnormalized `s_1` electric wall reflection on `Fin 10 → ℝ`:
`v_i - (2/3) s_{123}` for `i < 3` and `v_i + (1/3) s_{123}` for `i >= 3`, where
`s_{123} = v_0 + v_1 + v_2`. -/
noncomputable def electricReflectVec (v : Fin 10 → ℝ) : Fin 10 → ℝ :=
  let s123 := v 0 + v 1 + v 2
  fun i => if i.val < 3 then v i - (2 / 3 : ℝ) * s123 else v i + (1 / 3 : ℝ) * s123

/-- Normalized electric wall reflection on the `10D` Kasner sphere. -/
noncomputable def electricReflectKasner (p : Fin 10 → ℝ) : Fin 10 → ℝ :=
  fun i => electricReflectVec p i / (1 + (p 0 + p 1 + p 2) / 3)

/-- `E_9` cusp Kasner vector `![0, 0, 0, 0, 0, 0, 0, 0, 0, 1]`. -/
def pCusp10 : Fin 10 → ℝ := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1]

/-- Integer coordinate-swap permutation matrix exchanging coordinates `a` and `b` in `Fin 10`. -/
def swapMatZ (a b : Fin 10) : Matrix (Fin 10) (Fin 10) ℤ :=
  Matrix.of fun i j => if j = Equiv.swap a b i then 1 else 0

/-- `3`-scaled integer electric-wall reflection matrix on `Fin 10 → ℤ`. -/
def threeElectricMat : Matrix (Fin 10) (Fin 10) ℤ :=
  Matrix.of fun i j =>
    (if i = j then 3 else 0) + (if j.val < 3 then (if i.val < 3 then -2 else 1) else 0)

private lemma threePhiDW_s0_swap :
    threePhiDW * refl10 0 = swapMatZ 0 1 * threePhiDW := by decide +kernel

private lemma threePhiDW_s2_9_swap_check :
    ((List.finRange 10).all fun k =>
      if hk : 2 ≤ k.val then threePhiDW * refl10 k == swapMatZ ⟨k.val - 1, by omega⟩ k * threePhiDW
      else true) = true := by decide +kernel

private lemma threePhiDW_s2_9_swap (k : Fin 10) (hk : 2 ≤ k.val) :
    threePhiDW * refl10 k = swapMatZ ⟨k.val - 1, by omega⟩ k * threePhiDW := by
  have h := List.all_eq_true.mp threePhiDW_s2_9_swap_check k (List.mem_finRange k)
  simp only [hk, dite_true, beq_iff_eq] at h
  exact h

private lemma threePhiDW_s1_electric :
    (3 : ℤ) • (threePhiDW * refl10 1) = threeElectricMat * threePhiDW := by decide +kernel

private lemma sum_fin10 (f : Fin 10 → ℝ) :
    (∑ i : Fin 10, f i) =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
  simp [Fin.sum_univ_succ]; ring

theorem dewittForm10_eq_matrix (v : Fin 10 → ℝ) :
    v ⬝ᵥ ((dewittG 10).map (algebraMap ℚ ℝ) *ᵥ v) = dewittForm10 v := by
  simp only [dewittG, Matrix.map_apply, Matrix.of_apply, Matrix.mulVec, dotProduct]
  have h1 : ∀ i : Fin 10,
      (∑ j : Fin 10, algebraMap ℚ ℝ ((if i = j then (1 : ℚ) else 0) - 1) * v j) =
      v i - ∑ j : Fin 10, v j := by
    intro i
    have hterm : ∀ j : Fin 10,
        algebraMap ℚ ℝ ((if i = j then (1 : ℚ) else 0) - 1) * v j =
        (if j = i then v j else 0) - v j := by
      intro j
      by_cases hji : j = i
      · subst hji; simp
      · have hij : i ≠ j := fun h => hji h.symm
        simp [hji, hij]
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp_rw [h1, mul_sub, Finset.sum_sub_distrib, ← sq, ← Finset.sum_mul, ← sq, dewittForm10]

theorem isKasner10_iff_null (p : Fin 10 → ℝ) :
    IsKasner10 p ↔ (∑ i : Fin 10, p i = 1) ∧ dewittForm10 p = 0 := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rw [dewittForm10, h1, h2]
    ring
  · rintro ⟨h1, hnull⟩
    refine ⟨h1, ?_⟩
    rw [dewittForm10, h1] at hnull
    linarith

theorem no_isotropic_kasner {d : ℕ} (hd : 2 ≤ d) (p : Fin d → ℝ) (c : ℝ)
    (hconst : ∀ i : Fin d, p i = c) : ¬ IsKasner d p := by
  rintro ⟨h1, h2⟩
  have hc1 : (d : ℝ) * c = 1 := by
    have : (∑ _i : Fin d, c) = 1 := by simpa [hconst] using h1
    simpa [Finset.sum_const, nsmul_eq_mul] using this
  have hc2 : (d : ℝ) * c ^ 2 = 1 := by
    have : (∑ _i : Fin d, c ^ 2) = 1 := by simpa [hconst] using h2
    simpa [Finset.sum_const, nsmul_eq_mul] using this
  have hd_eq : (d : ℝ) = 1 := by
    calc (d : ℝ) = (d : ℝ) * 1 := by ring
      _ = (d : ℝ) * ((d : ℝ) * c ^ 2) := by rw [hc2]
      _ = ((d : ℝ) * c) ^ 2 := by ring
      _ = 1 ^ 2 := by rw [hc1]
      _ = 1 := by norm_num
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  linarith

theorem swapKasner10_invol (a b : Fin 10) (p : Fin 10 → ℝ) :
    swapKasner10 a b (swapKasner10 a b p) = p := by
  funext i
  simp [swapKasner10]

theorem swapKasner10_preserves_kasner (a b : Fin 10) (p : Fin 10 → ℝ) (hp : IsKasner10 p) :
    IsKasner10 (swapKasner10 a b p) := by
  refine ⟨?_, ?_⟩
  · unfold swapKasner10
    rw [Equiv.sum_comp (Equiv.swap a b) p]
    exact hp.1
  · unfold swapKasner10
    rw [Equiv.sum_comp (Equiv.swap a b) (fun i => p i ^ 2)]
    exact hp.2

theorem electricReflectVec_invol (v : Fin 10 → ℝ) :
    electricReflectVec (electricReflectVec v) = v := by
  ext i
  fin_cases i <;> simp [electricReflectVec] <;> ring

theorem electricReflectVec_sum_and_form (v : Fin 10 → ℝ) :
    (∑ i : Fin 10, electricReflectVec v i) = (∑ i : Fin 10, v i) + (v 0 + v 1 + v 2) / 3 ∧
    dewittForm10 (electricReflectVec v) = dewittForm10 v := by
  constructor
  · simp [sum_fin10, electricReflectVec]
    ring
  · unfold dewittForm10
    simp [sum_fin10, electricReflectVec]
    ring

theorem kasner10_s123_bounds {p : Fin 10 → ℝ} (hp : IsKasner10 p) :
    (p 0 + p 1 + p 2) ^ 2 ≤ 3 ∧
    -3 < p 0 + p 1 + p 2 ∧ p 0 + p 1 + p 2 < 3 ∧
    0 < 1 + (p 0 + p 1 + p 2) / 3 := by
  have hcs : (p 0 + p 1 + p 2) ^ 2 ≤ 3 * (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2) := by
    nlinarith [sq_nonneg (p 0 - p 1), sq_nonneg (p 1 - p 2), sq_nonneg (p 0 - p 2)]
  have hsub : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 ≤ 1 := by
    have h2 := hp.2
    rw [sum_fin10] at h2
    nlinarith [sq_nonneg (p 3), sq_nonneg (p 4), sq_nonneg (p 5), sq_nonneg (p 6),
      sq_nonneg (p 7), sq_nonneg (p 8), sq_nonneg (p 9)]
  have hsq3 : (p 0 + p 1 + p 2) ^ 2 ≤ 3 := by linarith
  have hgt : -3 < p 0 + p 1 + p 2 := by nlinarith
  have hlt : p 0 + p 1 + p 2 < 3 := by nlinarith
  exact ⟨hsq3, hgt, hlt, by linarith⟩

theorem electricReflectKasner_preserves {p : Fin 10 → ℝ} (hp : IsKasner10 p) :
    IsKasner10 (electricReflectKasner p) := by
  set d : ℝ := 1 + (p 0 + p 1 + p 2) / 3
  have hd : 0 < d := (kasner10_s123_bounds hp).2.2.2
  obtain ⟨hsum_vec, hform_vec⟩ := electricReflectVec_sum_and_form p
  have hsum_eq : (∑ i : Fin 10, electricReflectVec p i) = d := by
    rw [hsum_vec, hp.1]
  have hsq_eq : (∑ i : Fin 10, electricReflectVec p i ^ 2) = d ^ 2 := by
    have hpnull : dewittForm10 p = 0 := (isKasner10_iff_null p).mp hp |>.2
    rw [hpnull] at hform_vec
    unfold dewittForm10 at hform_vec
    rw [hsum_eq] at hform_vec
    linarith
  refine ⟨?_, ?_⟩
  · unfold electricReflectKasner
    simp_rw [← Finset.sum_div]
    rw [hsum_eq, div_self hd.ne']
  · unfold electricReflectKasner
    simp_rw [div_pow, ← Finset.sum_div]
    rw [hsq_eq, div_self (pow_ne_zero 2 hd.ne')]

theorem electricReflectKasner_invol {p : Fin 10 → ℝ} (hp : IsKasner10 p) :
    electricReflectKasner (electricReflectKasner p) = p := by
  set d1 : ℝ := 1 + (p 0 + p 1 + p 2) / 3
  have hd1 : 0 < d1 := (kasner10_s123_bounds hp).2.2.2
  have hs_refl :
      electricReflectKasner p 0 + electricReflectKasner p 1 + electricReflectKasner p 2 =
        -(p 0 + p 1 + p 2) / d1 := by
    have hd3 : 3 + p 0 + p 1 + p 2 ≠ 0 := by
      dsimp only [d1] at hd1
      linarith
    have hd1' : 1 + (p 0 + p 1 + p 2) / 3 ≠ 0 := by
      dsimp only [d1] at hd1
      exact hd1.ne'
    simp [electricReflectKasner, electricReflectVec]
    dsimp only [d1]
    field_simp [hd1', hd3]
    ring
  have hd2 : 1 + (electricReflectKasner p 0 + electricReflectKasner p 1 + electricReflectKasner p 2) / 3 =
      1 / d1 := by
    rw [hs_refl]
    field_simp [hd1.ne']
    dsimp [d1]
    ring
  have hlin : ∀ i : Fin 10,
      electricReflectVec (electricReflectKasner p) i =
        electricReflectVec (electricReflectVec p) i / d1 := by
    intro i
    change electricReflectVec (fun j => electricReflectVec p j / d1) i = _
    fin_cases i <;> simp [electricReflectVec] <;> field_simp [hd1.ne'] <;> ring
  ext i
  rw [electricReflectKasner, hd2, hlin i, electricReflectVec_invol p]
  field_simp [hd1.ne']

/-- **Theorem 2 (`E10KasnerSphere_WeylReflections_And_Cusp`, `shape, not a result`):**
1. `dewittForm10_eq_matrix` identifies `v ⬝ᵥ (dewittG 10 *ᵥ v)` with `dewittForm10 v`, and
   `IsKasner10 p` is equivalent to `sum p_i = 1` on the DeWitt null cone `dewittForm10 p = 0`.
2. No isotropic `d`-dimensional vacuum Kasner solution exists for any `d >= 2`.
3. `swapKasner10` is an exact involution preserving `IsKasner10`; `electricReflectVec` is an exact
   involution preserving `dewittForm10` and shifting `sum v_i` by `(v 0 + v 1 + v 2) / 3`; and
   under `threePhiDW`, `refl10 0`, `refl10 k` (`k >= 2`), and `3 • refl10 1` conjugate to
   `swapMatZ 0 1`, `swapMatZ ⟨k - 1, _⟩ k`, and `threeElectricMat` respectively.
4. For every `IsKasner10 p`, Cauchy-Schwarz guarantees `0 < 1 + (p 0 + p 1 + p 2) / 3`, so
   `electricReflectKasner` preserves `IsKasner10`, is an exact involution on `IsKasner10`, and
   fixes the `E_9` cusp `pCusp10 = ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1]`. -/
theorem E10KasnerSphere_WeylReflections_And_Cusp :
    (∀ v : Fin 10 → ℝ, v ⬝ᵥ ((dewittG 10).map (algebraMap ℚ ℝ) *ᵥ v) = dewittForm10 v) ∧
    (∀ p : Fin 10 → ℝ, IsKasner10 p ↔ (∑ i : Fin 10, p i = 1) ∧ dewittForm10 p = 0) ∧
    (∀ (d : ℕ), 2 ≤ d → ∀ (p : Fin d → ℝ) (c : ℝ), (∀ i, p i = c) → ¬ IsKasner d p) ∧
    (∀ a b : Fin 10, ∀ p : Fin 10 → ℝ,
      swapKasner10 a b (swapKasner10 a b p) = p ∧
      (IsKasner10 p → IsKasner10 (swapKasner10 a b p))) ∧
    (threePhiDW * refl10 0 = swapMatZ 0 1 * threePhiDW ∧
      (∀ k : Fin 10, 2 ≤ k.val → threePhiDW * refl10 k = swapMatZ ⟨k.val - 1, by omega⟩ k * threePhiDW) ∧
      (3 : ℤ) • (threePhiDW * refl10 1) = threeElectricMat * threePhiDW) ∧
    (∀ v : Fin 10 → ℝ,
      electricReflectVec (electricReflectVec v) = v ∧
      (∑ i : Fin 10, electricReflectVec v i) = (∑ i : Fin 10, v i) + (v 0 + v 1 + v 2) / 3 ∧
      dewittForm10 (electricReflectVec v) = dewittForm10 v) ∧
    (∀ p : Fin 10 → ℝ, IsKasner10 p →
      (p 0 + p 1 + p 2) ^ 2 ≤ 3 ∧
      -3 < p 0 + p 1 + p 2 ∧ p 0 + p 1 + p 2 < 3 ∧
      0 < 1 + (p 0 + p 1 + p 2) / 3 ∧
      IsKasner10 (electricReflectKasner p) ∧
      electricReflectKasner (electricReflectKasner p) = p) ∧
    (IsKasner10 pCusp10 ∧ electricReflectKasner pCusp10 = pCusp10) := by
  have hcusp : IsKasner10 pCusp10 := by
    refine ⟨?_, ?_⟩ <;> simp [sum_fin10, pCusp10]
  have hcusp_fix : electricReflectKasner pCusp10 = pCusp10 := by
    ext i
    fin_cases i <;> simp [electricReflectKasner, electricReflectVec, pCusp10]
  exact ⟨dewittForm10_eq_matrix, isKasner10_iff_null, fun d => @no_isotropic_kasner d,
    fun a b p => ⟨swapKasner10_invol a b p, swapKasner10_preserves_kasner a b p⟩,
    ⟨threePhiDW_s0_swap, threePhiDW_s2_9_swap, threePhiDW_s1_electric⟩,
    fun v => ⟨electricReflectVec_invol v, electricReflectVec_sum_and_form v⟩,
    fun p hp =>
      let hb := kasner10_s123_bounds hp
      ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2,
        electricReflectKasner_preserves hp, electricReflectKasner_invol hp⟩,
    ⟨hcusp, hcusp_fix⟩⟩

/-! ## §3 Exact `3 + 1` (`D = 4`) BKL Kasner Parameterization, Gauss Map, & Volume Law -/

/-- Standard `3 + 1` (`D = 4`) BKL Kasner exponents parameterized by `u : ℝ`. -/
noncomputable def pKasner4 (u : ℝ) : Fin 3 → ℝ :=
  ![-u / (1 + u + u ^ 2), (1 + u) / (1 + u + u ^ 2), u * (1 + u) / (1 + u + u ^ 2)]

/-- `3 + 1` BKL gravitational-wall bounce map (`p_0 < 0` flips positive and shifts `p_1, p_2`). -/
noncomputable def bklReflect4 (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![-p 0 / (1 + 2 * p 0), (p 1 + 2 * p 0) / (1 + 2 * p 0), (p 2 + 2 * p 0) / (1 + 2 * p 0)]

/-- `3D` gravitational curvature wall covector `(2, 0, 0)` (truncation of `alphaGrav10` to `Fin 3`). -/
def alphaGrav3 : Fin 3 → ℚ := ![2, 0, 0]

/-- `3 + 1` Kasner spatial volume `V(t) = t^{p_0} t^{p_1} t^{p_2}` for `t > 0`. -/
noncomputable def V_Kasner4 (u t : ℝ) : ℝ :=
  t ^ (pKasner4 u 0) * t ^ (pKasner4 u 1) * t ^ (pKasner4 u 2)

private lemma poly_pos_1_u_u2 (u : ℝ) : 0 < 1 + u + u ^ 2 := by
  nlinarith [sq_nonneg (u + 1 / 2)]

private lemma poly_pos_1_sub_u_u2 (u : ℝ) : 0 < 1 - u + u ^ 2 := by
  nlinarith [sq_nonneg (u - 1 / 2)]

theorem pKasner4_constraints_and_order {u : ℝ} (hu : 1 ≤ u) :
    pKasner4 u 0 + pKasner4 u 1 + pKasner4 u 2 = 1 ∧
    pKasner4 u 0 ^ 2 + pKasner4 u 1 ^ 2 + pKasner4 u 2 ^ 2 = 1 ∧
    pKasner4 u 0 < 0 ∧ 0 < pKasner4 u 1 ∧ pKasner4 u 1 ≤ pKasner4 u 2 ∧
    (1 < u → pKasner4 u 1 < pKasner4 u 2) := by
  have hD : 0 < 1 + u + u ^ 2 := poly_pos_1_u_u2 u
  have hsum : pKasner4 u 0 + pKasner4 u 1 + pKasner4 u 2 = 1 := by
    simp only [pKasner4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    field_simp [hD.ne']
    ring
  have hsq : pKasner4 u 0 ^ 2 + pKasner4 u 1 ^ 2 + pKasner4 u 2 ^ 2 = 1 := by
    simp only [pKasner4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    field_simp [hD.ne']
    ring
  have hp0 : pKasner4 u 0 < 0 := by
    simp only [pKasner4, Matrix.cons_val_zero]
    exact div_neg_of_neg_of_pos (by linarith) hD
  have hp1 : 0 < pKasner4 u 1 := by
    simp only [pKasner4, Matrix.cons_val_one, Matrix.head_cons]
    exact div_pos (by linarith) hD
  have hp12 : pKasner4 u 1 ≤ pKasner4 u 2 := by
    simp only [pKasner4, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    exact div_le_div_of_nonneg_right (by nlinarith) hD.le
  have hp12_strict : 1 < u → pKasner4 u 1 < pKasner4 u 2 := by
    intro hu1
    simp only [pKasner4, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    exact div_lt_div_of_pos_right (by nlinarith) hD
  exact ⟨hsum, hsq, hp0, hp1, hp12, hp12_strict⟩

theorem bklReflect4_denom_and_gauss_map (u : ℝ) :
    1 + 2 * pKasner4 u 0 = (1 - u + u ^ 2) / (1 + u + u ^ 2) ∧
    0 < 1 + 2 * pKasner4 u 0 ∧
    (2 ≤ u →
      bklReflect4 (pKasner4 u) 1 = pKasner4 (u - 1) 0 ∧
      bklReflect4 (pKasner4 u) 0 = pKasner4 (u - 1) 1 ∧
      bklReflect4 (pKasner4 u) 2 = pKasner4 (u - 1) 2) ∧
    (1 < u → u < 2 →
      bklReflect4 (pKasner4 u) 1 = pKasner4 (1 / (u - 1)) 0 ∧
      bklReflect4 (pKasner4 u) 2 = pKasner4 (1 / (u - 1)) 1 ∧
      bklReflect4 (pKasner4 u) 0 = pKasner4 (1 / (u - 1)) 2) := by
  have hD : 0 < 1 + u + u ^ 2 := poly_pos_1_u_u2 u
  have hN : 0 < 1 - u + u ^ 2 := poly_pos_1_sub_u_u2 u
  have hden : 1 + 2 * pKasner4 u 0 = (1 - u + u ^ 2) / (1 + u + u ^ 2) := by
    simp only [pKasner4, Matrix.cons_val_zero]
    field_simp [hD.ne']
    ring
  have hb : 1 + 2 * (-u / (1 + u + u ^ 2)) = (1 - u + u ^ 2) / (1 + u + u ^ 2) := by
    simpa [pKasner4] using hden
  have hden_pos : 0 < 1 + 2 * pKasner4 u 0 := by
    rw [hden]
    exact div_pos hN hD
  have hera : 2 ≤ u →
      bklReflect4 (pKasner4 u) 1 = pKasner4 (u - 1) 0 ∧
      bklReflect4 (pKasner4 u) 0 = pKasner4 (u - 1) 1 ∧
      bklReflect4 (pKasner4 u) 2 = pKasner4 (u - 1) 2 := by
    intro _hu2
    have hD1 : 0 < 1 + (u - 1) + (u - 1) ^ 2 := poly_pos_1_u_u2 (u - 1)
    simp only [bklReflect4, pKasner4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    rw [hb]
    refine ⟨?_, ?_, ?_⟩ <;> field_simp [hD.ne', hN.ne', hD1.ne'] <;> ring
  have hgauss : 1 < u → u < 2 →
      bklReflect4 (pKasner4 u) 1 = pKasner4 (1 / (u - 1)) 0 ∧
      bklReflect4 (pKasner4 u) 2 = pKasner4 (1 / (u - 1)) 1 ∧
      bklReflect4 (pKasner4 u) 0 = pKasner4 (1 / (u - 1)) 2 := by
    intro hu1 _hu2
    have hum1 : u - 1 ≠ 0 := by linarith
    have hDg : 0 < 1 + 1 / (u - 1) + (1 / (u - 1)) ^ 2 := poly_pos_1_u_u2 (1 / (u - 1))
    simp only [bklReflect4, pKasner4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    rw [hb]
    refine ⟨?_, ?_, ?_⟩ <;> field_simp [hD.ne', hN.ne', hum1, hDg.ne'] <;> ring
  exact ⟨hden, hden_pos, hera, hgauss⟩

theorem V_Kasner4_eq_self (u : ℝ) {t : ℝ} (ht : 0 < t) :
    V_Kasner4 u t = t := by
  have hD : 0 < 1 + u + u ^ 2 := poly_pos_1_u_u2 u
  have hsum : pKasner4 u 0 + pKasner4 u 1 + pKasner4 u 2 = 1 := by
    simp only [pKasner4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    field_simp [hD.ne']
    ring
  unfold V_Kasner4
  rw [← Real.rpow_add ht, ← Real.rpow_add ht, hsum, Real.rpow_one]

private lemma alphaGrav3_checks :
    dewittGInv 3 *ᵥ alphaGrav3 = ![1, -1, -1] ∧
    alphaGrav3 ⬝ᵥ (dewittGInv 3 *ᵥ alphaGrav3) = 2 := by
  constructor
  · ext i; fin_cases i <;> simp [alphaGrav3, dewittGInv, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num
  · simp [alphaGrav3, dewittGInv, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; norm_num

/-- Normalized `3D` curvature-wall reflection along `alphaGrav3` equals `bklReflect4 p`. -/
theorem bklReflect4_eq_normalized_wall_refl (p : Fin 3 → ℝ) :
    (fun i => (p - (2 * p 0) • (![1, -1, -1] : Fin 3 → ℝ)) i / (1 + 2 * p 0)) =
      bklReflect4 p := by
  ext i
  fin_cases i <;> simp [bklReflect4] <;> ring

/-- **Theorem 3 (`D4BKL_KasnerParam_GaussMap_And_VolumeLaw`, `shape, not a result`):**
1. For all `u >= 1`, `pKasner4 u` satisfies `IsKasner 3 (pKasner4 u)` and `p_0 < 0 < p_1 <= p_2`
   (strict `p_1 < p_2` for `u > 1`), while no isotropic `3D` vacuum Kasner exists.
2. The `3D` curvature wall `alphaGrav3 = ![2, 0, 0]` satisfies `dewittGInv 3 *ᵥ alphaGrav3 = ![1, -1, -1]`
   and `norm^2 = 2`, alongside the normalized `bklReflect4` formula (see
   `bklReflect4_eq_normalized_wall_refl`) with positive denominator
   `1 + 2 p_0 = (1 - u + u^2) / (1 + u + u^2) > 0`.
3. Exact BKL Gauss map: `u -> u - 1` (`u >= 2`) and `u -> 1 / (u - 1)` (`1 < u < 2`).
4. Exact Kasner volume law: `V_Kasner4 u t = t` for all `t > 0`, `HasDerivAt (V_Kasner4 u) 1 t`,
   and `Tendsto (V_Kasner4 u) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)`. -/
theorem D4BKL_KasnerParam_GaussMap_And_VolumeLaw :
    (∀ u : ℝ, 1 ≤ u →
      IsKasner 3 (pKasner4 u) ∧
      pKasner4 u 0 < 0 ∧ 0 < pKasner4 u 1 ∧ pKasner4 u 1 ≤ pKasner4 u 2 ∧
      (1 < u → pKasner4 u 1 < pKasner4 u 2)) ∧
    (∀ (p : Fin 3 → ℝ) (c : ℝ), (∀ i, p i = c) → ¬ IsKasner 3 p) ∧
    (dewittGInv 3 *ᵥ alphaGrav3 = ![1, -1, -1] ∧
      alphaGrav3 ⬝ᵥ (dewittGInv 3 *ᵥ alphaGrav3) = 2) ∧
    (∀ u : ℝ,
      1 + 2 * pKasner4 u 0 = (1 - u + u ^ 2) / (1 + u + u ^ 2) ∧
      0 < 1 + 2 * pKasner4 u 0 ∧
      (2 ≤ u →
        (bklReflect4 (pKasner4 u) 1, bklReflect4 (pKasner4 u) 0, bklReflect4 (pKasner4 u) 2) =
          (pKasner4 (u - 1) 0, pKasner4 (u - 1) 1, pKasner4 (u - 1) 2)) ∧
      (1 < u → u < 2 →
        (bklReflect4 (pKasner4 u) 1, bklReflect4 (pKasner4 u) 2, bklReflect4 (pKasner4 u) 0) =
          (pKasner4 (1 / (u - 1)) 0, pKasner4 (1 / (u - 1)) 1, pKasner4 (1 / (u - 1)) 2))) ∧
    (∀ u : ℝ,
      (∀ t : ℝ, 0 < t → V_Kasner4 u t = t) ∧
      (∀ t : ℝ, 0 < t → HasDerivAt (V_Kasner4 u) 1 t) ∧
      Tendsto (V_Kasner4 u) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) := by
  refine ⟨?_, no_isotropic_kasner (d := 3) (by omega), alphaGrav3_checks, ?_, ?_⟩
  · intro u hu
    obtain ⟨hs1, hs2, hp0, hp1, hp12, hp12s⟩ := pKasner4_constraints_and_order hu
    have hk : IsKasner 3 (pKasner4 u) := by
      refine ⟨?_, ?_⟩ <;> simp only [Fin.sum_univ_three]
      · linarith
      · linarith
    exact ⟨hk, hp0, hp1, hp12, hp12s⟩
  · intro u
    obtain ⟨hden, hpos, hera, hgauss⟩ := bklReflect4_denom_and_gauss_map u
    refine ⟨hden, hpos, fun hu2 => ?_, fun hu1 hu2 => ?_⟩
    · obtain ⟨e1, e0, e2⟩ := hera hu2
      exact Prod.ext e1 (Prod.ext e0 e2)
    · obtain ⟨e1, e2, e0⟩ := hgauss hu1 hu2
      exact Prod.ext e1 (Prod.ext e2 e0)
  · intro u
    refine ⟨fun t ht => V_Kasner4_eq_self u ht, ?_, ?_⟩
    · intro t ht
      refine (hasDerivAt_id t).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioi.mem_nhds ht] with x hx
      exact V_Kasner4_eq_self u hx
    · have hid : Tendsto (fun t : ℝ => t) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      refine hid.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      exact (V_Kasner4_eq_self u ht).symm

/-! ## §4 Exact `E_8 / E_9 / E_{10}` Reversible Non-Recurrence & Loschmidt Dichotomy (`CRY-080`) -/

/-- **Poincare finite-state recurrence (pigeonhole on `Fin (Fintype.card α + 1)`):**
every injective self-map on a finite type returns every point `x` in finitely many positive steps. -/
theorem poincare_finite_injective_returns {α : Type*} [Fintype α] (f : α → α)
    (hf : Function.Injective f) (x : α) :
    ∃ n : ℕ, 0 < n ∧ f^[n] x = x := by
  have hlt : Fintype.card α < Fintype.card (Fin (Fintype.card α + 1)) := by
    rw [Fintype.card_fin]; omega
  obtain ⟨i, j, hij, heq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (Fintype.card α + 1) => f^[k.val] x) hlt
  have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
  rcases lt_or_gt_of_ne hne with hlt_val | hgt_val
  · refine ⟨j.val - i.val, by omega, ?_⟩
    have hj : j.val = i.val + (j.val - i.val) := by omega
    rw [hj, Function.iterate_add_apply] at heq
    exact (hf.iterate i.val) heq.symm
  · refine ⟨i.val - j.val, by omega, ?_⟩
    have hi : i.val = j.val + (i.val - j.val) := by omega
    rw [hi, Function.iterate_add_apply] at heq
    exact (hf.iterate j.val) heq

/-- **Abstract Loschmidt time-reversal involution theorem:**
for any monoid generators `F, G` with `F * F = 1` and `G * G = 1`, `D := G * F` has exact
two-sided inverse `F * G` and satisfies `F * D^n * F = (F * G)^n` and
`F * D^n * F * D^n = 1 = D^n * (F * D^n * F)` for every `n : ℕ`. -/
theorem abstract_loschmidt_involution {M : Type*} [Monoid M] (F G : M)
    (hF : F * F = 1) (hG : G * G = 1) :
    let D := G * F
    D * (F * G) = 1 ∧ (F * G) * D = 1 ∧
    (∀ n : ℕ, F * D ^ n * F = (F * G) ^ n) ∧
    (∀ n : ℕ, F * D ^ n * F * D ^ n = 1 ∧ D ^ n * (F * D ^ n * F) = 1) := by
  intro D
  have hDFG : D * (F * G) = 1 := by
    calc (G * F) * (F * G) = G * (F * F) * G := by simp only [mul_assoc]
      _ = G * G := by rw [hF, mul_one]
      _ = 1 := hG
  have hFGD : (F * G) * D = 1 := by
    calc (F * G) * (G * F) = F * (G * G) * F := by simp only [mul_assoc]
      _ = F * F := by rw [hG, mul_one]
      _ = 1 := hF
  have hconj : ∀ n : ℕ, F * D ^ n * F = (F * G) ^ n := by
    intro n
    induction n with
    | zero => simp [hF]
    | succ k ih =>
        calc F * D ^ (k + 1) * F = F * (D * D ^ k) * F := by rw [pow_succ']
          _ = (F * G) * (F * D ^ k * F) := by dsimp [D]; simp only [mul_assoc]
          _ = (F * G) * (F * G) ^ k := by rw [ih]
          _ = (F * G) ^ (k + 1) := by rw [← pow_succ']
  have hinv_left : ∀ n : ℕ, (F * G) ^ n * D ^ n = 1 := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
        calc (F * G) ^ (k + 1) * D ^ (k + 1)
            = ((F * G) ^ k * (F * G)) * (D * D ^ k) := by rw [pow_succ, pow_succ']
          _ = (F * G) ^ k * ((F * G) * D) * D ^ k := by simp only [mul_assoc]
          _ = (F * G) ^ k * D ^ k := by rw [hFGD, mul_one]
          _ = 1 := ih
  have hinv_right : ∀ n : ℕ, D ^ n * (F * G) ^ n = 1 := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
        calc D ^ (k + 1) * (F * G) ^ (k + 1)
            = (D ^ k * D) * ((F * G) * (F * G) ^ k) := by rw [pow_succ, pow_succ']
          _ = D ^ k * (D * (F * G)) * (F * G) ^ k := by simp only [mul_assoc]
          _ = D ^ k * (F * G) ^ k := by rw [hDFG, mul_one]
          _ = 1 := ih
  refine ⟨hDFG, hFGD, hconj, fun n => ?_⟩
  rw [hconj n]
  exact ⟨hinv_left n, hinv_right n⟩

/-- General helper: every rank-`1` reflection matrix `I - e_k R^T` with `R k = 2` has determinant `-1`. -/
private lemma unitMinusRow_det {n : ℕ} (k : Fin (n + 1)) (R : Fin (n + 1) → ℤ) (hRk : R k = 2) :
    (Matrix.of fun i j : Fin (n + 1) => (if i = j then 1 else 0) - (if i = k then R j else 0)).det = -1 := by
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
    Matrix.of fun i j => (if i = j then 1 else 0) - (if i = k then R j else 0)
  let σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap (0 : Fin (n + 1)) k
  let M' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ := M.submatrix σ σ
  have hut : M'.BlockTriangular id := by
    intro i j hij
    change j < i at hij
    have hi0 : i ≠ 0 := by
      intro h0; subst h0
      exact not_lt_zero' hij
    have hsi_ne_k : σ i ≠ k := by
      have h0 : σ 0 = k := Equiv.swap_apply_left 0 k
      intro heq
      apply hi0
      exact σ.injective (heq.trans h0.symm)
    have hij_ne : σ i ≠ σ j := fun h => (ne_of_gt hij) (σ.injective h)
    simp [M', M, hij_ne, hsi_ne_k]
  have hdet_eq : M'.det = M.det := Matrix.det_submatrix_equiv_self σ M
  rw [← hdet_eq, Matrix.det_of_isUpperTriangular hut, Fin.prod_univ_succ]
  have h00 : M' 0 0 = -1 := by
    have h0 : σ 0 = k := Equiv.swap_apply_left 0 k
    simp [M', M, h0, hRk]
  have hrest : (∏ i : Fin n, M' i.succ i.succ) = 1 := by
    refine Finset.prod_eq_one fun i _ => ?_
    have hi0 : i.succ ≠ 0 := Fin.succ_ne_zero i
    have hsi_ne_k : σ i.succ ≠ k := by
      have h0 : σ 0 = k := Equiv.swap_apply_left 0 k
      intro heq
      apply hi0
      exact σ.injective (heq.trans h0.symm)
    simp [M', M, hsi_ne_k]
  rw [h00, hrest, mul_one]

private lemma E8_diag_two (k : Fin 8) : E8 k k = 2 := by
  fin_cases k <;> decide

private lemma smat_det_neg_one (k : Fin 8) : (Turn.smat k).det = -1 := by
  unfold Turn.smat
  exact unitMinusRow_det k (E8 k) (E8_diag_two k)

private lemma Mt_det_one : Turn.Mt.det = 1 := by
  rw [← Turn.Mt_eq]
  simp only [Matrix.det_mul, smat_det_neg_one]
  norm_num

private lemma C9_diag_two (k : Fin 9) : Nine.C9 k k = 2 := by
  fin_cases k <;> decide

private lemma smat9_det_neg_one (k : Fin 9) : (Turn.smat9 k).det = -1 := by
  unfold Turn.smat9
  exact unitMinusRow_det k (Nine.C9 k) (C9_diag_two k)

private lemma M9_det_neg_one : Turn.M9.det = -1 := by
  rw [← Turn.M9_eq]
  simp only [Matrix.det_mul, smat9_det_neg_one]
  norm_num

private def M9RevLit : Matrix (Fin 9) (Fin 9) ℤ :=
  !![0, 1, 0, 0, 0, 0, 0, 0, -1;
     0, 0, 1, 0, 0, 0, 0, 0, -1;
     1, 1, 0, 0, 0, 0, 0, 0, -1;
     0, 1, 1, 0, 0, 0, 0, 0, -1;
     0, 0, 0, 1, 0, 0, 0, 0, -1;
     0, 0, 0, 0, 1, 0, 0, 0, -1;
     0, 0, 0, 0, 0, 1, 0, 0, -1;
     0, 0, 0, 0, 0, 0, 1, 0, -1;
     0, 0, 0, 0, 0, 0, 0, 1, -1]

private lemma M9_mul_M9Rev : Turn.M9 * M9RevLit = 1 := by decide +kernel
private lemma M9Rev_mul_M9 : M9RevLit * Turn.M9 = 1 := by decide +kernel

theorem step9_bijective : Function.Bijective Turn.step9 := by
  refine ⟨?_, ?_⟩
  · intro x y hxy
    have hx := congrArg (fun v => M9RevLit *ᵥ v) hxy
    simpa [Turn.step9, Matrix.mulVec_mulVec, M9Rev_mul_M9] using hx
  · intro y
    refine ⟨M9RevLit *ᵥ y, ?_⟩
    simp [Turn.step9, Matrix.mulVec_mulVec, M9_mul_M9Rev]

private lemma cartanCN10_diag_two (k : Fin 10) : PocketLadder.cartanCN 10 k k = 2 :=
  (PocketLadder.cartanCN_symm_diag 10).2 k

private lemma refl10_det_neg_one (k : Fin 10) : (refl10 k).det = -1 := by
  unfold refl10
  exact unitMinusRow_det k (PocketLadder.cartanCN 10 k) (cartanCN10_diag_two k)

private lemma F10Mat_sq : F10Mat * F10Mat = 1 := by decide +kernel
private lemma G10Mat_sq : G10Mat * G10Mat = 1 := by decide +kernel

private lemma MD10_det_one : MD10.det = 1 := by
  have hF : F10Mat.det = -1 := by
    unfold F10Mat
    simp only [Matrix.det_mul, refl10_det_neg_one]
    norm_num
  have hG : G10Mat.det = -1 := by
    unfold G10Mat
    simp only [Matrix.det_mul, refl10_det_neg_one]
    norm_num
  unfold MD10
  rw [Matrix.det_mul, hG, hF]
  norm_num

private def MD10Lit : Matrix (Fin 10) (Fin 10) ℤ :=
  !![0,  0, -1, 1,  0, 0,  0, 0,  0, 0;
     0, -1,  0, 1,  0, 0,  0, 0,  0, 0;
     1,  0, -1, 1,  0, 0,  0, 0,  0, 0;
     1, -1, -1, 2, -1, 1,  0, 0,  0, 0;
     0,  0,  0, 1, -1, 1,  0, 0,  0, 0;
     0,  0,  0, 1, -1, 1, -1, 1,  0, 0;
     0,  0,  0, 0,  0, 1, -1, 1,  0, 0;
     0,  0,  0, 0,  0, 1, -1, 1, -1, 1;
     0,  0,  0, 0,  0, 0,  0, 1, -1, 1;
     0,  0,  0, 0,  0, 0,  0, 1, -1, 0]

private lemma MD10_eq_lit : MD10 = MD10Lit := by decide +kernel

/-- Lehmer's degree-`10` Salem characteristic polynomial
`P(x) = x^10 + x^9 - x^7 - x^6 - x^5 - x^4 - x^3 + x + 1`. -/
def P_Lehmer (x : ℝ) : ℝ :=
  x ^ 10 + x ^ 9 - x ^ 7 - x ^ 6 - x ^ 5 - x ^ 4 - x ^ 3 + x + 1

/-- Explicit column-`0` adjugate polynomial vector `v_L(x)` of `x * I - MD10`, satisfying
`MD10 *ᵥ v_L(x) - x • v_L(x) = (-P_Lehmer x) • e_0` identically for all `x : ℝ`. -/
def vLehmer (x : ℝ) : Fin 10 → ℝ :=
  ![x ^ 9 + x ^ 8 + x + 1,
    x ^ 7 + x ^ 6 + x ^ 5 + x ^ 4 + x ^ 3 + x ^ 2 + x,
    x ^ 8 + x ^ 7 + x ^ 6 + x ^ 5 + x ^ 4 + x ^ 3 + x ^ 2 + x + 1,
    x ^ 8 + 2 * x ^ 7 + 2 * x ^ 6 + 2 * x ^ 5 + 2 * x ^ 4 + 2 * x ^ 3 + 2 * x ^ 2 + x,
    x ^ 7 + 2 * x ^ 6 + 2 * x ^ 5 + 2 * x ^ 4 + 2 * x ^ 3 + 2 * x ^ 2 + x,
    x ^ 7 + 2 * x ^ 6 + 2 * x ^ 5 + 2 * x ^ 4 + 2 * x ^ 3 + x ^ 2,
    x ^ 6 + 2 * x ^ 5 + 2 * x ^ 4 + 2 * x ^ 3 + x ^ 2,
    x ^ 6 + 2 * x ^ 5 + 2 * x ^ 4 + x ^ 3,
    x ^ 5 + 2 * x ^ 4 + x ^ 3,
    x ^ 5 + x ^ 4]

private lemma MD10_mulVec_vLehmer (x : ℝ) (i : Fin 10) :
    (MD10.map (Int.cast : ℤ → ℝ) *ᵥ vLehmer x) i - x * vLehmer x i =
      if i = 0 then -P_Lehmer x else 0 := by
  rw [MD10_eq_lit]
  fin_cases i <;>
    simp [MD10Lit, vLehmer, P_Lehmer, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;>
    ring

private lemma exists_lehmer_eigenvalue :
    ∃ lam : ℝ, 1 < lam ∧ lam < 2 ∧ P_Lehmer lam = 0 := by
  have hcont : Continuous P_Lehmer := by unfold P_Lehmer; fun_prop
  have h1 : P_Lehmer 1 = -1 := by norm_num [P_Lehmer]
  have h2 : P_Lehmer 2 = 1291 := by norm_num [P_Lehmer]
  have hmem : (0 : ℝ) ∈ Set.Icc (P_Lehmer 1) (P_Lehmer 2) := by rw [h1, h2]; norm_num
  obtain ⟨lam, hlam_Icc, hlam_eq⟩ :=
    intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 2) hcont.continuousOn hmem
  have hne1 : lam ≠ 1 := by
    intro heq; rw [heq, h1] at hlam_eq; norm_num at hlam_eq
  have hne2 : lam ≠ 2 := by
    intro heq; rw [heq, h2] at hlam_eq; norm_num at hlam_eq
  exact ⟨lam, lt_of_le_of_ne hlam_Icc.1 hne1.symm, lt_of_le_of_ne hlam_Icc.2 hne2, hlam_eq⟩

private lemma bernoulli_pow_ge {x : ℝ} (hx : 1 ≤ x) (n : ℕ) :
    1 + (n : ℝ) * (x - 1) ≤ x ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
      have hk : 0 ≤ (k : ℝ) * (x - 1) := by positivity
      have hdx : 0 ≤ x - 1 := by linarith
      calc 1 + ((k + 1 : ℕ) : ℝ) * (x - 1)
          = (1 + (k : ℝ) * (x - 1)) + (x - 1) := by push_cast; ring
        _ ≤ (1 + (k : ℝ) * (x - 1)) * x := by nlinarith
        _ ≤ x ^ k * x := mul_le_mul_of_nonneg_right ih (by linarith)
        _ = x ^ (k + 1) := by rw [← pow_succ]

private lemma tendsto_pow_mul_pos_atTop {lam v0 : ℝ} (hlam : 1 < lam) (hv0 : 0 < v0) :
    Tendsto (fun n : ℕ => lam ^ n * v0) atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro B
  have hdiff : 0 < lam - 1 := sub_pos.mpr hlam
  obtain ⟨N, hN⟩ := exists_nat_ge ((B / v0 - 1) / (lam - 1))
  refine ⟨N, fun n hn => ?_⟩
  have hNn : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h1 : (B / v0 - 1) / (lam - 1) ≤ (n : ℝ) := le_trans hN hNn
  have h2 : B / v0 ≤ 1 + (n : ℝ) * (lam - 1) := by
    have hmul := mul_le_mul_of_nonneg_right h1 hdiff.le
    rw [div_mul_cancel₀ _ hdiff.ne'] at hmul
    linarith
  have h3 : B / v0 ≤ lam ^ n := le_trans h2 (bernoulli_pow_ge hlam.le n)
  have h4 := mul_le_mul_of_nonneg_right h3 hv0.le
  rwa [div_mul_cancel₀ _ hv0.ne'] at h4

private lemma mat_intCast_mul_R {m p q : ℕ} (A : Matrix (Fin m) (Fin p) ℤ) (B : Matrix (Fin p) (Fin q) ℤ) :
    (A * B).map (Int.cast : ℤ → ℝ) = A.map (Int.cast : ℤ → ℝ) * B.map (Int.cast : ℤ → ℝ) := by
  ext i j; simp [Matrix.mul_apply, Int.cast_sum, Int.cast_mul]

private lemma mat_intCast_pow_R {m : ℕ} (A : Matrix (Fin m) (Fin m) ℤ) (n : ℕ) :
    (A ^ n).map (Int.cast : ℤ → ℝ) = (A.map (Int.cast : ℤ → ℝ)) ^ n := by
  induction n with
  | zero => ext i j; simp [Matrix.one_apply]
  | succ k ih => rw [pow_succ, pow_succ, mat_intCast_mul_R, ih]

private lemma mat_intCast_one_R {m : ℕ} :
    (1 : Matrix (Fin m) (Fin m) ℤ).map (Int.cast : ℤ → ℝ) = 1 := by
  ext i j; simp [Matrix.one_apply]

/-- **Theorem 4 (`RecurrenceAndLoschmidt_E8E9E10_Dichotomy`, `CRY-080`, `shape, not a result`):**
1. Finite-state Poincare recurrence (`poincare_finite_injective_returns`) and abstract Loschmidt
   time-reversal involution (`abstract_loschmidt_involution`).
2. **`E_8` (finite recurrence):** `Turn.turn^[30] v = v`, `orderOf Turn.Mt = 30`,
   `orderOf TurnIsArms.Eh = 30`, `Turn.Mt.det = 1`, `Turn.Mt * Turn.MtRev = 1`.
3. **`E_9` (reversible affine non-return):** `Turn.step9` is bijective with `Turn.M9.det = -1`, yet
   shifts `212 / 240` `E_8` roots forever without returning (`k > 0`).
4. **`E_{10}` (hyperbolic reversible Loschmidt involution & Lehmer exponential escape):**
   `F10Mat^2 = 1`, `G10Mat^2 = 1`, `MD10.det = 1`, exact Loschmidt time-reversal
   `F10Mat * MD10^n * F10Mat * MD10^n = 1` for all `n : ℕ`, Lehmer degree-`10` Cayley-Hamilton
   identity, and explicit real Lehmer eigenvector `vLehmer lam` (`1 < lam < 2`, `P_Lehmer lam = 0`)
   growing exponentially to `+infty` (`MD10^n ≠ 1` for all `n > 0`) while reversed identically back
   to `vLehmer lam` by `F10Mat * MD10^n * F10Mat` for every `n : ℕ`. -/
theorem RecurrenceAndLoschmidt_E8E9E10_Dichotomy :
    (∀ {α : Type} [Fintype α] (f : α → α), Function.Injective f →
      ∀ x : α, ∃ n : ℕ, 0 < n ∧ f^[n] x = x) ∧
    (∀ {M : Type} [Monoid M] (F G : M), F * F = 1 → G * G = 1 →
      (G * F) * (F * G) = 1 ∧ (F * G) * (G * F) = 1 ∧
      (∀ n : ℕ, F * (G * F) ^ n * F = (F * G) ^ n) ∧
      (∀ n : ℕ, F * (G * F) ^ n * F * (G * F) ^ n = 1)) ∧
    ((∀ v : Fin 8 → ℤ, Turn.turn^[30] v = v) ∧
      orderOf Turn.Mt = 30 ∧ orderOf TurnIsArms.Eh = 30 ∧
      Turn.Mt.det = 1 ∧ Turn.Mt * Turn.MtRev = 1) ∧
    ((∀ (α : Fin 8 → ℤ) (n : ℤ), Roof.pair α Turn.beta ≠ 0 →
        ∀ k : ℕ, 0 < k → Turn.step9^[k] (Nine.ofPair α n) ≠ Nine.ofPair α n) ∧
      ((rootList (k := 8) P8).filter (fun α => decide (Roof.pair α Turn.beta ≠ 0))).length = 212 ∧
      Function.Bijective Turn.step9 ∧ Turn.M9.det = -1) ∧
    (F10Mat * F10Mat = 1 ∧ G10Mat * G10Mat = 1 ∧ MD10.det = 1 ∧
      (∀ n : ℕ, F10Mat * MD10 ^ n * F10Mat = (F10Mat * G10Mat) ^ n ∧
        F10Mat * MD10 ^ n * F10Mat * MD10 ^ n = 1) ∧
      MD10 ^ 10 + MD10 ^ 9 - MD10 ^ 7 - MD10 ^ 6 - MD10 ^ 5 - MD10 ^ 4 - MD10 ^ 3 + MD10 + 1 = 0 ∧
      ∃ lam : ℝ, 1 < lam ∧ lam < 2 ∧ P_Lehmer lam = 0 ∧
        vLehmer lam ≠ 0 ∧ 0 < vLehmer lam 0 ∧
        (MD10.map (Int.cast : ℤ → ℝ)) *ᵥ vLehmer lam = lam • vLehmer lam ∧
        (∀ n : ℕ, (MD10.map (Int.cast : ℤ → ℝ) ^ n) *ᵥ vLehmer lam = (lam ^ n) • vLehmer lam) ∧
        (∀ n : ℕ, 0 < n → MD10 ^ n ≠ 1) ∧
        Tendsto (fun n : ℕ => ((MD10.map (Int.cast : ℤ → ℝ) ^ n) *ᵥ vLehmer lam) 0) atTop atTop ∧
        (∀ n : ℕ, ((F10Mat * MD10 ^ n * F10Mat).map (Int.cast : ℤ → ℝ)) *ᵥ
          ((MD10.map (Int.cast : ℤ → ℝ) ^ n) *ᵥ vLehmer lam) = vLehmer lam)) := by
  have hE8 := E8_turn_returns_exact_30
  have hE9 := E9_step9_all_step_never_returns
  have hL := abstract_loschmidt_involution F10Mat G10Mat F10Mat_sq G10Mat_sq
  have hLehPoly := E10_DeWitt_Kasner_isometry_and_lehmer_poly.2.2
  obtain ⟨lam, hlam1, hlam2, hlamP⟩ := exists_lehmer_eigenvalue
  set MD10_R : Matrix (Fin 10) (Fin 10) ℝ := MD10.map (Int.cast : ℤ → ℝ)
  have heig : MD10_R *ᵥ vLehmer lam = lam • vLehmer lam := by
    ext i
    have hi := MD10_mulVec_vLehmer lam i
    rw [hlamP, neg_zero, ite_self] at hi
    exact sub_eq_zero.mp hi
  have hv0_pos : 0 < vLehmer lam 0 := by
    simp only [vLehmer, Matrix.cons_val_zero]
    have h8 : 0 < lam ^ 8 := pow_pos (by linarith) 8
    have h9 : 0 < lam ^ 9 := pow_pos (by linarith) 9
    linarith
  have hv_ne : vLehmer lam ≠ 0 := fun h => by
    have h0 := congrFun h 0
    simp only [Pi.zero_apply] at h0
    linarith
  have heig_pow : ∀ n : ℕ, (MD10_R ^ n) *ᵥ vLehmer lam = (lam ^ n) • vLehmer lam := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, heig, smul_smul,
          ← pow_succ]
  have hinf_ord : ∀ n : ℕ, 0 < n → MD10 ^ n ≠ 1 := by
    intro n hn hpow1
    have hR1 : MD10_R ^ n = 1 := by
      calc MD10_R ^ n = (MD10 ^ n).map (Int.cast : ℤ → ℝ) := (mat_intCast_pow_R MD10 n).symm
        _ = (1 : Matrix (Fin 10) (Fin 10) ℤ).map (Int.cast : ℤ → ℝ) := by rw [hpow1]
        _ = 1 := mat_intCast_one_R
    have h0 : lam ^ n * vLehmer lam 0 = vLehmer lam 0 := by
      have hv := congrFun (heig_pow n) 0
      rw [hR1, Matrix.one_mulVec] at hv
      simpa [Pi.smul_apply, smul_eq_mul] using hv.symm
    have hlam_pow_gt : 1 < lam ^ n := one_lt_pow₀ hlam1 (Nat.ne_of_gt hn)
    nlinarith
  have htend : Tendsto (fun n : ℕ => ((MD10_R ^ n) *ᵥ vLehmer lam) 0) atTop atTop := by
    have hfun : (fun n : ℕ => ((MD10_R ^ n) *ᵥ vLehmer lam) 0) =
        (fun n : ℕ => lam ^ n * vLehmer lam 0) := by
      funext n
      rw [heig_pow n]
      rfl
    rw [hfun]
    exact tendsto_pow_mul_pos_atTop hlam1 hv0_pos
  have hrev_traj : ∀ n : ℕ, ((F10Mat * MD10 ^ n * F10Mat).map (Int.cast : ℤ → ℝ)) *ᵥ
      ((MD10_R ^ n) *ᵥ vLehmer lam) = vLehmer lam := by
    intro n
    have hinv : F10Mat * MD10 ^ n * F10Mat * MD10 ^ n = 1 := by
      unfold MD10
      exact (hL.2.2.2 n).1
    rw [Matrix.mulVec_mulVec, ← mat_intCast_pow_R, ← mat_intCast_mul_R,
      hinv, mat_intCast_one_R, Matrix.one_mulVec]
  refine ⟨fun f hf x => poincare_finite_injective_returns f hf x,
    fun F G hF hG =>
      let hA := abstract_loschmidt_involution F G hF hG
      ⟨hA.1, hA.2.1, hA.2.2.1, fun n => (hA.2.2.2 n).1⟩,
    ⟨hE8.1, hE8.2.1, hE8.2.2, Mt_det_one, Turn.rev_matrix.1⟩,
    ⟨hE9.1, hE9.2, step9_bijective, M9_det_neg_one⟩,
    ⟨F10Mat_sq, G10Mat_sq, MD10_det_one,
      fun n => ⟨hL.2.2.1 n, (hL.2.2.2 n).1⟩,
      hLehPoly, lam, hlam1, hlam2, hlamP, hv_ne, hv0_pos, heig, heig_pow, hinf_ord, htend,
      hrev_traj⟩⟩

/-! ## §5 Headline Theorem & Axiom Verification -/

/-- **Headline Theorem (`E10KasnerBilliard_DeWittD10_BKLGaussMap_And_E8E9E10LoschmidtDichotomy`, `CRY-080`, `shape, not a result`):**
Bundles the core statements of Theorems 1-4:
1. §1: `dewittG d * dewittGInv d = 1` (`2 <= d`), `alphaEl` norm^2 uniqueness `d = 10`, `PhiDW_Q`
   isometry to `cartanE 10`, and `gravRoot10` (`nrmE 10 = 2`, `dewittG 10 *ᵥ (PhiDW_Q *ᵥ gravRoot10) = alphaGrav10`).
2. §2: no isotropic vacuum Kasner for `d >= 2`, `1 + s_{123}/3 > 0` and `electricReflectKasner`
   preservation/involution on `IsKasner10`, and `E_9` cusp fixed point `pCusp10` (while
   `dewittForm10_eq_matrix`, `isKasner10_iff_null`, `swapKasner10`, `threePhiDW` conjugacy, and
   `electricReflectVec` are proved in Theorem 2 right above).
3. §3: `pKasner4 u` (`u >= 1`), BKL Gauss map `u -> u - 1` (`u >= 2`) / `1 / (u - 1)` (`1 < u < 2`),
   and Kasner volume law `V_Kasner4 u t = t`, `HasDerivAt (V_Kasner4 u) 1 t`, and `V_Kasner4 u -> 0+`.
4. §4: Poincare finite-state recurrence (`poincare_finite_injective_returns`), `E_8` exact
   period-`30` return (`Mt.det = 1`), `E_9` bijective `M9.det = -1` all-step non-return on `212`
   roots, and `E_{10}` (`MD10.det = 1`, `F10Mat * MD10^n * F10Mat * MD10^n = 1`, Lehmer eigenvalue
   `lam in (1, 2)` with `P_Lehmer lam = 0`, exponential eigenvector power growth, `MD10^n != 1` for
   `n > 0`, and `atTop` divergence; while `abstract_loschmidt_involution` over `[Monoid M]`,
   `vLehmer lam != 0`, and `hrev_traj` are proved in Theorem 4 right above). -/
theorem E10KasnerBilliard_DeWittD10_BKLGaussMap_And_E8E9E10LoschmidtDichotomy :
    ((∀ d : ℕ, 2 ≤ d → dewittG d * dewittGInv d = 1) ∧
      (∀ d : ℕ, 3 ≤ d →
        alphaEl d ⬝ᵥ (dewittGInv d *ᵥ alphaEl d) = 3 - 9 / ((d : ℚ) - 1) ∧
        (alphaEl d ⬝ᵥ (dewittGInv d *ᵥ alphaEl d) = 2 ↔ d = 10)) ∧
      PhiDW_Qᵀ * dewittG 10 * PhiDW_Q = (cartanE 10).map (Int.cast : ℤ → ℚ) ∧
      nrmE 10 gravRoot10 = 2 ∧
      dewittG 10 *ᵥ (PhiDW_Q *ᵥ (fun i => (gravRoot10 i : ℚ))) = alphaGrav10) ∧
    ((∀ (d : ℕ), 2 ≤ d → ∀ (p : Fin d → ℝ) (c : ℝ), (∀ i, p i = c) → ¬ IsKasner d p) ∧
      (∀ p : Fin 10 → ℝ, IsKasner10 p →
        0 < 1 + (p 0 + p 1 + p 2) / 3 ∧
        IsKasner10 (electricReflectKasner p) ∧
        electricReflectKasner (electricReflectKasner p) = p) ∧
      (IsKasner10 pCusp10 ∧ electricReflectKasner pCusp10 = pCusp10)) ∧
    ((∀ u : ℝ, 1 ≤ u → IsKasner 3 (pKasner4 u) ∧ pKasner4 u 0 < 0 ∧ 0 < pKasner4 u 1) ∧
      (∀ u : ℝ, 2 ≤ u →
        (bklReflect4 (pKasner4 u) 1, bklReflect4 (pKasner4 u) 0, bklReflect4 (pKasner4 u) 2) =
          (pKasner4 (u - 1) 0, pKasner4 (u - 1) 1, pKasner4 (u - 1) 2)) ∧
      (∀ u : ℝ, 1 < u → u < 2 →
        (bklReflect4 (pKasner4 u) 1, bklReflect4 (pKasner4 u) 2, bklReflect4 (pKasner4 u) 0) =
          (pKasner4 (1 / (u - 1)) 0, pKasner4 (1 / (u - 1)) 1, pKasner4 (1 / (u - 1)) 2)) ∧
      (∀ u : ℝ, (∀ t : ℝ, 0 < t → V_Kasner4 u t = t ∧ HasDerivAt (V_Kasner4 u) 1 t) ∧
        Tendsto (V_Kasner4 u) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))) ∧
    ((∀ {α : Type} [Fintype α] (f : α → α), Function.Injective f →
        ∀ x : α, ∃ n : ℕ, 0 < n ∧ f^[n] x = x) ∧
      ((∀ v : Fin 8 → ℤ, Turn.turn^[30] v = v) ∧ orderOf Turn.Mt = 30 ∧ Turn.Mt.det = 1) ∧
      ((∀ (α : Fin 8 → ℤ) (n : ℤ), Roof.pair α Turn.beta ≠ 0 →
          ∀ k : ℕ, 0 < k → Turn.step9^[k] (Nine.ofPair α n) ≠ Nine.ofPair α n) ∧
        ((rootList (k := 8) P8).filter (fun α => decide (Roof.pair α Turn.beta ≠ 0))).length = 212 ∧
        Function.Bijective Turn.step9 ∧ Turn.M9.det = -1) ∧
      (MD10.det = 1 ∧ (∀ n : ℕ, F10Mat * MD10 ^ n * F10Mat * MD10 ^ n = 1) ∧
        ∃ lam : ℝ, 1 < lam ∧ lam < 2 ∧ P_Lehmer lam = 0 ∧
          (∀ n : ℕ, (MD10.map (Int.cast : ℤ → ℝ) ^ n) *ᵥ vLehmer lam = (lam ^ n) • vLehmer lam) ∧
          (∀ n : ℕ, 0 < n → MD10 ^ n ≠ 1) ∧
          Tendsto (fun n : ℕ => ((MD10.map (Int.cast : ℤ → ℝ) ^ n) *ᵥ vLehmer lam) 0) atTop atTop)) := by
  have h1 := E10DeWitt_UniqueD10_And_WallEmbedding
  have h2 := E10KasnerSphere_WeylReflections_And_Cusp
  have h3 := D4BKL_KasnerParam_GaussMap_And_VolumeLaw
  have h4 := RecurrenceAndLoschmidt_E8E9E10_Dichotomy
  rcases h2 with ⟨_, _, h2_noiso, _, _, _, h2_elec, h2_cusp⟩
  refine ⟨⟨fun d hd => (h1.1 d hd).1, h1.2.1, h1.2.2.2.1, h1.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.1⟩,
    ⟨h2_noiso, fun p hp => by
      rcases h2_elec p hp with ⟨_, _, _, hpos, hpres, hinv⟩
      exact ⟨hpos, hpres, hinv⟩,
      h2_cusp⟩,
    ⟨fun u hu =>
      let hk := h3.1 u hu
      ⟨hk.1, hk.2.1, hk.2.2.1⟩,
      fun u hu => (h3.2.2.2.1 u).2.2.1 hu,
      fun u hu1 hu2 => (h3.2.2.2.1 u).2.2.2 hu1 hu2,
      fun u =>
        let hv := h3.2.2.2.2 u
        ⟨fun t ht => ⟨hv.1 t ht, hv.2.1 t ht⟩, hv.2.2⟩⟩,
    ⟨h4.1, ⟨h4.2.2.1.1, h4.2.2.1.2.1, h4.2.2.1.2.2.2.1⟩, h4.2.2.2.1, ?_⟩⟩
  rcases h4.2.2.2.2 with ⟨_, _, hdet, hrev, _, lam, hlam1, hlam2, hlamP, _, _, _, heigpow, hinf, htend, _⟩
  exact ⟨hdet, fun n => (hrev n).2, lam, hlam1, hlam2, hlamP, heigpow, hinf, htend⟩

#print axioms E10DeWitt_UniqueD10_And_WallEmbedding
#print axioms E10KasnerSphere_WeylReflections_And_Cusp
#print axioms D4BKL_KasnerParam_GaussMap_And_VolumeLaw
#print axioms RecurrenceAndLoschmidt_E8E9E10_Dichotomy
#print axioms E10KasnerBilliard_DeWittD10_BKLGaussMap_And_E8E9E10LoschmidtDichotomy

end Physics.Gravity.E10KasnerBilliard
