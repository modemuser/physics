import Mathlib
import Physics.SpaceTime.TwoTimes
import Physics.SpaceTime.NullLinksAllStoreys
import Physics.SpaceTime.FourNullLinks

/-!
# Lorentzian (3, 1) signature of E12's four null links

**Records:** CRY-130, CRY-761
**Shows:**
- For the four null links of E12's complement (`FourNullLinks.n`, Gram matrix `FourNullLinks.linkGram = 1 - J`, `TwoTimes.GE = 1 - J`, `NullLinksAllStoreys.N ℝ = 1 - J`) and the quadratic form `TwoTimes.QE`:
- `QE_eq_linkGram`, `QE_eq_N`: `TwoTimes.QE a = a ⬝ᵥ (FourNullLinks.linkGram.map (Int.castRingHom ℝ) *ᵥ a) = a ⬝ᵥ (NullLinksAllStoreys.N ℝ *ᵥ a)`.
- `spaceSubmodule`: the spatial subspace `{a : Fin 4 → ℝ | ∑ i, a i = 0}` has dimension `3`, is complementary to the time line `ℝ ∙ NullLinksAllStoreys.w ℝ` (`direct_sum_space_time`), and `TwoTimes.QE` is strictly positive definite on it (`space_posDef`).
- `w_time_neg`: `TwoTimes.QE (NullLinksAllStoreys.w ℝ) = -12 < 0`.
- `no_2d_negative_subspace` (maximality of the positive subspace / uniqueness of the negative direction): EVERY 2-dimensional subspace `s ⊆ ℝ⁴` meets `spaceSubmodule` nontrivially, so contains a nonzero vector `a` with `0 < TwoTimes.QE a` (hence no 2-dimensional negative, or even nonpositive, subspace exists for.
**Does not show:**
- That the four null links `FourNullLinks.n` span or generate all of `E₈^⊥` inside `E₁₂` (only orthogonality to `E₈`, `linkGram = 1 - J`, and `det G = det linkGram = -3` are shown in `FourNullLinks`).
- Why the E8 construction stops at `n = 12` (`n = 12` is put in as the E12 complement).
- Any dynamical claim about `T` as proper time or `1/2` / `√3/2` as physical speeds (`TwoTimes`). No extra hypotheses beyond `n = 12` as the E12 complement (already fixed inside `FourNullLinks` and `TwoTimes`); the collecting theorem `signature_of_the_links` takes no hypotheses.
**Rests on:** none (mathematics only)
-/

namespace Physics.SpaceTime.LorentzianSignatureOfTheLinks

open Matrix Finset Physics.SpaceTime

/-! ### 1. Matching `TwoTimes.QE`, `NullLinksAllStoreys.N`, and `FourNullLinks.linkGram` -/

lemma GE_eq_N : TwoTimes.GE = NullLinksAllStoreys.N ℝ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [TwoTimes.GE, TwoTimes.J, NullLinksAllStoreys.N, NullLinksAllStoreys.J]

lemma linkGram_cast_eq_GE : FourNullLinks.linkGram.map (Int.castRingHom ℝ) = TwoTimes.GE := by
  rw [FourNullLinks.linkGram_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [TwoTimes.GE, TwoTimes.J]

theorem QE_eq_linkGram (a : Fin 4 → ℝ) :
    TwoTimes.QE a = a ⬝ᵥ ((FourNullLinks.linkGram.map (Int.castRingHom ℝ)) *ᵥ a) := by
  rw [linkGram_cast_eq_GE, TwoTimes.QE_gram]

theorem QE_eq_N (a : Fin 4 → ℝ) :
    TwoTimes.QE a = a ⬝ᵥ (NullLinksAllStoreys.N ℝ *ᵥ a) := by
  rw [← GE_eq_N, TwoTimes.QE_gram]

/-! ### 2. The spatial hyperplane `∑ a_i = 0`, direct sum `ℝ⁴ = spaceSubmodule ⊕ ℝ w`, and maximality -/

/-- The coordinate-sum linear functional `a ↦ ∑ i, a i` on `Fin 4 → ℝ`. -/
def sumLin : (Fin 4 → ℝ) →ₗ[ℝ] ℝ where
  toFun a := ∑ i, a i
  map_add' _ _ := Finset.sum_add_distrib
  map_smul' c a := by simp [Finset.mul_sum]

/-- The 3-dimensional spatial subspace `{a : Fin 4 → ℝ | ∑ i, a i = 0}` (kernel of `T`). -/
def spaceSubmodule : Submodule ℝ (Fin 4 → ℝ) := LinearMap.ker sumLin

lemma mem_spaceSubmodule_iff (a : Fin 4 → ℝ) : a ∈ spaceSubmodule ↔ ∑ i, a i = 0 := by
  simp [spaceSubmodule, sumLin]

lemma sumLin_surjective : Function.Surjective sumLin := by
  intro r
  refine ⟨Pi.single 0 r, ?_⟩
  simp [sumLin]

theorem finrank_spaceSubmodule : Module.finrank ℝ spaceSubmodule = 3 := by
  have hrank := LinearMap.finrank_range_add_finrank_ker sumLin
  have hrange : LinearMap.range sumLin = ⊤ := LinearMap.range_eq_top.mpr sumLin_surjective
  rw [hrange, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hrank
  change 1 + Module.finrank ℝ spaceSubmodule = 4 at hrank
  omega

theorem space_posDef : ∀ a ∈ spaceSubmodule, a ≠ 0 → 0 < TwoTimes.QE a := by
  intro a ha hne
  rw [mem_spaceSubmodule_iff] at ha
  have hsp := NullLinksAllStoreys.space_pos a ha
  rw [← QE_eq_N] at hsp
  exact lt_of_le_of_ne hsp.1 (fun h0 => hne (hsp.2.mp h0.symm))

theorem w_time_neg : TwoTimes.QE (NullLinksAllStoreys.w ℝ) < 0 := by
  rw [QE_eq_N]
  exact NullLinksAllStoreys.time_neg (by simp)

theorem direct_sum_space_time :
    IsCompl spaceSubmodule (Submodule.span ℝ {NullLinksAllStoreys.w ℝ}) := by
  rw [isCompl_iff]
  constructor
  · rw [disjoint_iff_inf_le]
    intro a ha
    rcases ha with ⟨haS, haW⟩
    change a ∈ spaceSubmodule at haS
    change a ∈ Submodule.span ℝ {NullLinksAllStoreys.w ℝ} at haW
    rw [mem_spaceSubmodule_iff] at haS
    rw [Submodule.mem_span_singleton] at haW
    obtain ⟨c, rfl⟩ := haW
    have hc : ∑ i : Fin 4, (c • NullLinksAllStoreys.w ℝ) i = 4 * c := by
      simp [NullLinksAllStoreys.w]
    rw [hc] at haS
    have hc0 : c = 0 := by linarith
    simp [hc0]
  · rw [codisjoint_iff_le_sup]
    intro a _
    let c : ℝ := (∑ i, a i) / 4
    have hu : a - c • NullLinksAllStoreys.w ℝ ∈ spaceSubmodule := by
      rw [mem_spaceSubmodule_iff]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, NullLinksAllStoreys.w, mul_one,
        Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      dsimp [c]
      ring
    have hv : c • (NullLinksAllStoreys.w ℝ : Fin 4 → ℝ) ∈
        Submodule.span ℝ {(NullLinksAllStoreys.w ℝ : Fin 4 → ℝ)} :=
      Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton _))
    have hsum : (a - c • NullLinksAllStoreys.w ℝ) + c • NullLinksAllStoreys.w ℝ = a :=
      sub_add_cancel a (c • NullLinksAllStoreys.w ℝ)
    rw [← hsum]
    exact Submodule.add_mem_sup hu hv

/-- Maximality of the negative direction: any 2-dimensional subspace of `ℝ⁴` intersects the
3-dimensional positive-definite subspace `spaceSubmodule` nontrivially, hence contains a
nonzero vector with `0 < TwoTimes.QE a` (so no 2-dimensional negative subspace exists). -/
theorem no_2d_negative_subspace (s : Submodule ℝ (Fin 4 → ℝ)) (hs : Module.finrank ℝ s = 2) :
    ∃ a ∈ s, a ≠ 0 ∧ 0 < TwoTimes.QE a := by
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq s spaceSubmodule
  have hle : Module.finrank ℝ (s ⊔ spaceSubmodule : Submodule ℝ (Fin 4 → ℝ)) ≤ 4 := by
    calc Module.finrank ℝ (s ⊔ spaceSubmodule : Submodule ℝ (Fin 4 → ℝ))
        ≤ Module.finrank ℝ (Fin 4 → ℝ) := Submodule.finrank_le _
      _ = 4 := Module.finrank_fin_fun ℝ
  rw [hs, finrank_spaceSubmodule] at hdim
  have hinf_pos : 0 < Module.finrank ℝ (s ⊓ spaceSubmodule : Submodule ℝ (Fin 4 → ℝ)) := by omega
  have hne_bot : (s ⊓ spaceSubmodule : Submodule ℝ (Fin 4 → ℝ)) ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hinf_pos
    omega
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  exact ⟨a, ha.1, ha0, space_posDef a ha.2 ha0⟩

/-- Maximality of the positive subspace: any 4-dimensional subspace is all of `ℝ⁴`, hence
contains `w` with `TwoTimes.QE w < 0`. -/
theorem no_4d_positive_subspace (s : Submodule ℝ (Fin 4 → ℝ)) (hs : Module.finrank ℝ s = 4) :
    ∃ a ∈ s, a ≠ 0 ∧ TwoTimes.QE a < 0 := by
  have htop : s = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [hs, Module.finrank_fin_fun]
  rw [htop]
  refine ⟨NullLinksAllStoreys.w ℝ, Submodule.mem_top, ?_, w_time_neg⟩
  intro h0
  have : (NullLinksAllStoreys.w ℝ) 0 = 0 := congrFun h0 0
  simp [NullLinksAllStoreys.w] at this

/-! ### 3. `QE_form` as a `QuadraticForm`, explicit Sylvester diagonalization, and `sigPos`/`sigNeg` -/

/-- The quadratic form `TwoTimes.QE` packaged as a `QuadraticForm ℝ (Fin 4 → ℝ)`. -/
noncomputable def QE_form : QuadraticForm ℝ (Fin 4 → ℝ) where
  toFun := TwoTimes.QE
  toFun_smul c a := by
    simp only [TwoTimes.QE, TwoTimes.S2, TwoTimes.T, Pi.smul_apply, smul_eq_mul, mul_pow,
      ← Finset.mul_sum]
    ring
  exists_companion' := by
    refine ⟨{
      toFun := fun a => {
        toFun := fun b => 2 * (a ⬝ᵥ (TwoTimes.GE *ᵥ b))
        map_add' := fun b₁ b₂ => by rw [Matrix.mulVec_add, dotProduct_add]; ring
        map_smul' := fun c b => by rw [Matrix.mulVec_smul, dotProduct_smul]; simp; ring
      }
      map_add' := fun a₁ a₂ => LinearMap.ext fun b => by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, add_dotProduct]; ring
      map_smul' := fun c a => LinearMap.ext fun b => by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
          smul_eq_mul, smul_dotProduct]; ring
    }, fun a b => ?_⟩
    simp only [LinearMap.coe_mk, AddHom.coe_mk, TwoTimes.QE, TwoTimes.S2, TwoTimes.T,
      TwoTimes.GE, TwoTimes.J, dotProduct, Matrix.mulVec, Fin.sum_univ_four]
    simp
    ring

@[simp] lemma QE_form_apply (a : Fin 4 → ℝ) : QE_form a = TwoTimes.QE a := rfl

/-- Explicit Hadamard-time linear equivalence `a ↦ (x₀(a), x₁(a), x₂(a), (√3/2) T(a))`
diagonalizing `TwoTimes.QE` to `y₀² + y₁² + y₂² - y₃²`. -/
noncomputable def hadamardEquiv : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ) where
  toFun a := ![TwoTimes.x a 0, TwoTimes.x a 1, TwoTimes.x a 2, (Real.sqrt 3 / 2) * TwoTimes.T a]
  invFun y i := (∑ k : Fin 3, y k.castSucc * TwoTimes.sv i k) + y 3 / (2 * Real.sqrt 3)
  map_add' a b := by
    ext k
    fin_cases k <;> (simp [TwoTimes.x, TwoTimes.T, Finset.sum_add_distrib, add_mul]; try ring)
  map_smul' c a := by
    ext k
    fin_cases k <;> (simp [TwoTimes.x, TwoTimes.T, ← Finset.mul_sum, mul_assoc]; try ring)
  left_inv a := by
    have hsqrt : Real.sqrt 3 ≠ 0 := by positivity
    ext i
    have h3 : (Real.sqrt 3 / 2 * TwoTimes.T a) / (2 * Real.sqrt 3) = TwoTimes.T a / 4 := by
      field_simp; ring
    have h0 : (![TwoTimes.x a 0, TwoTimes.x a 1, TwoTimes.x a 2,
        Real.sqrt 3 / 2 * TwoTimes.T a] : Fin 4 → ℝ) (Fin.castSucc 0) = TwoTimes.x a 0 := rfl
    have h1 : (![TwoTimes.x a 0, TwoTimes.x a 1, TwoTimes.x a 2,
        Real.sqrt 3 / 2 * TwoTimes.T a] : Fin 4 → ℝ) (Fin.castSucc 1) = TwoTimes.x a 1 := rfl
    have h2 : (![TwoTimes.x a 0, TwoTimes.x a 1, TwoTimes.x a 2,
        Real.sqrt 3 / 2 * TwoTimes.T a] : Fin 4 → ℝ) (Fin.castSucc 2) = TwoTimes.x a 2 := rfl
    have h3' : (![TwoTimes.x a 0, TwoTimes.x a 1, TwoTimes.x a 2,
        Real.sqrt 3 / 2 * TwoTimes.T a] : Fin 4 → ℝ) 3 = Real.sqrt 3 / 2 * TwoTimes.T a := rfl
    fin_cases i <;>
      simp only [Fin.sum_univ_three, h0, h1, h2, h3', h3] <;>
      simp [TwoTimes.x, TwoTimes.T, TwoTimes.sv, Fin.sum_univ_four] <;>
      ring
  right_inv y := by
    have hsqrt : Real.sqrt 3 ≠ 0 := by positivity
    ext k
    fin_cases k
    · simp [TwoTimes.x, TwoTimes.sv, Fin.sum_univ_three, Fin.sum_univ_four]; ring
    · simp [TwoTimes.x, TwoTimes.sv, Fin.sum_univ_three, Fin.sum_univ_four]; ring
    · simp [TwoTimes.x, TwoTimes.sv, Fin.sum_univ_three, Fin.sum_univ_four]; ring
    · change (Real.sqrt 3 / 2) *
          TwoTimes.T (fun i => (∑ k : Fin 3, y k.castSucc * TwoTimes.sv i k) + y 3 / (2 * Real.sqrt 3)) =
        y 3
      simp only [TwoTimes.T, Fin.sum_univ_four, Fin.sum_univ_three, TwoTimes.sv]
      simp
      field_simp; ring

/-- The Minkowski weights `(1, 1, 1, -1)` on `Fin 4 → ℝ`. -/
def minkowskiWeights : Fin 4 → ℝ := ![1, 1, 1, -1]

/-- Explicit `QuadraticForm.IsometryEquiv` between `QE_form` and `weightedSumSquares ℝ ![1, 1, 1, -1]`. -/
noncomputable def QE_isometry :
    QE_form.IsometryEquiv (QuadraticMap.weightedSumSquares ℝ minkowskiWeights) where
  toLinearEquiv := hadamardEquiv
  map_app' a := by
    rw [QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_four]
    dsimp [hadamardEquiv, minkowskiWeights, QE_form]
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hxx : TwoTimes.xx a = TwoTimes.x a 0 ^ 2 + TwoTimes.x a 1 ^ 2 + TwoTimes.x a 2 ^ 2 := by
      simp [TwoTimes.xx, Fin.sum_univ_three]
    rw [TwoTimes.QE_eq, hxx]
    nlinarith [hsq3]

theorem QE_equiv_minkowski :
    QuadraticMap.Equivalent QE_form (QuadraticMap.weightedSumSquares ℝ minkowskiWeights) :=
  ⟨QE_isometry⟩

theorem QE_sigPos : sigPos QE_form = 3 := by
  rw [QuadraticForm.sigPos_of_equiv_weightedSumSquares QE_equiv_minkowski]
  have hset : {i : Fin 4 | 0 < minkowskiWeights i} = ({0, 1, 2} : Set (Fin 4)) := by
    ext i
    fin_cases i <;> simp [minkowskiWeights]
  rw [hset]
  norm_num

theorem QE_sigNeg : sigNeg QE_form = 1 := by
  rw [QuadraticForm.sigNeg_of_equiv_weightedSumSquares QE_equiv_minkowski]
  have hset : {i : Fin 4 | minkowskiWeights i < 0} = ({3} : Set (Fin 4)) := by
    ext i
    fin_cases i <;> simp [minkowskiWeights]
  rw [hset]
  norm_num

/-! ### 4. Collecting theorem -/

/-- **Lorentzian `(3, 1)` signature of E12's four null links (`TwoTimes.QE`, `FourNullLinks.linkGram`):**
1. There is a 3-dimensional spatial subspace `{a | ∑ a_i = 0}` on which `TwoTimes.QE` is positive definite.
2. There is a time vector (`w = (1, 1, 1, 1)`) on which `TwoTimes.QE` is negative.
3. Maximality: no 2-dimensional negative subspace exists for `TwoTimes.QE` (every 2-dimensional subspace
   contains a nonzero vector with `0 ≤ TwoTimes.QE a`, in fact `0 < TwoTimes.QE a`).
4. `QE_form` (`TwoTimes.QE`) is equivalent to `QuadraticMap.weightedSumSquares ℝ ![1, 1, 1, -1]`.
5. `sigPos QE_form = 3` and `sigNeg QE_form = 1`.
6. `TwoTimes.QE` is the quadratic form of E12's four null links `FourNullLinks.linkGram`. -/
theorem signature_of_the_links :
    (∃ s : Submodule ℝ (Fin 4 → ℝ), Module.finrank ℝ s = 3 ∧ ∀ a ∈ s, a ≠ 0 → 0 < TwoTimes.QE a) ∧
    (∃ a, TwoTimes.QE a < 0) ∧
    (∀ s : Submodule ℝ (Fin 4 → ℝ), Module.finrank ℝ s = 2 → ∃ a ∈ s, a ≠ 0 ∧ 0 ≤ TwoTimes.QE a) ∧
    QuadraticMap.Equivalent QE_form (QuadraticMap.weightedSumSquares ℝ minkowskiWeights) ∧
    (sigPos QE_form = 3 ∧ sigNeg QE_form = 1) ∧
    (∀ a : Fin 4 → ℝ, TwoTimes.QE a = a ⬝ᵥ ((FourNullLinks.linkGram.map (Int.castRingHom ℝ)) *ᵥ a)) := by
  refine ⟨⟨spaceSubmodule, finrank_spaceSubmodule, space_posDef⟩,
    ⟨NullLinksAllStoreys.w ℝ, w_time_neg⟩, ?_, QE_equiv_minkowski, ⟨QE_sigPos, QE_sigNeg⟩,
    QE_eq_linkGram⟩
  intro s hs
  obtain ⟨a, has, ha0, hpos⟩ := no_2d_negative_subspace s hs
  exact ⟨a, has, ha0, hpos.le⟩

end Physics.SpaceTime.LorentzianSignatureOfTheLinks

#print axioms Physics.SpaceTime.LorentzianSignatureOfTheLinks.signature_of_the_links
