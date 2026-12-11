import Mathlib
import Physics.SpaceTime.Core
import Physics.Particles.Copy1GaugeAlgebra
import Physics.Particles.SpinorAndDirac
import Physics.SpaceTime.WebBoostAndDwell
import Reached.LightConeAndLocality

/-!
# Clean-lattice Quantum Foundations: No-Cloning, Superposition, Sorkin `I_3`, No-Signalling & Noether Conservation

**Records:** CRY-093, CRY-102, CRY-423
**Shows:**
- `Clean lattice No Cloning Superposition Sorkin I3 And Reversibility` (`CRY-102`, `CRY-169`, `CRY-161`, `CRY-115`): Wootters-Zurek no-cloning on `ℂ^2`, linear superposition, exact Sorkin `I_3 = 0` for `W_8d`, `U64`, and `U_D8`, and bijective reversibility of unitary steps and `(S1)` walks on `FCC12` and `BCC12`.
- `Clean lattice No Signalling And Unitary Noether Conservation` (`CRY-098`, `CRY-093`): Exact causal-cone no-signalling for `localStep` on `FCC12`, `BCC12`, and `(S1)`, plus discrete unitary Noether conservation across `W_8d`, `E_8` `copy1` gauge unitaries (`U_su2_0`, `U_su3_0`), and `E_{12}` `U64` commuting sectors.
**Does not show:**
- All physics labels (`no-cloning`, `superposition`, `Sorkin I_3`, `no-signalling`, `Noether conservation`) denote shape, not a result. Zero comparisons with measured physical constants appear anywhere in this file.
**Rests on:** none (mathematics only)
-/

namespace Reached.QuantumFoundations

open Matrix BigOperators
open scoped Kronecker
open Physics.SpaceTime Physics.Tick Physics.Billiard Physics.E8 Physics.Particles Physics.Stack
open Physics.E8.Storeys Physics.E8.Ground Physics.E8.Roof Physics.Billiard.Ten
  Physics.Stack.Weil16 Physics.E8.Hamming8ToE8
  Physics.Particles.GaugeAnomaliesAndChirality
  Physics.Particles.E10126AndE11E12GravityLine
  Physics.SpaceTime.E12ParityAndS1WaveBridge
  Physics.SpaceTime.Core Physics.Particles.Copy1GaugeAlgebra
  Physics.Particles.SpinorAndDirac Physics.SpaceTime.WebBoostAndDwell
  Reached.LightConeAndLocality

/-! ## §1 No-Cloning, Superposition, Sorkin `I_3`, and Reversibility (`CRY-102`, `CRY-169`, `CRY-161`, `CRY-115`) -/

/-- Sorkin's three-slit interference functional `I_3` for `ψ₁, ψ₂, ψ₃` evolved by `U`. -/
noncomputable def sorkinI3 {n : Type*} [Fintype n] (U : Matrix n n ℂ) (ψ₁ ψ₂ ψ₃ : n → ℂ) : ℝ :=
  cNormSq (U *ᵥ (ψ₁ + ψ₂ + ψ₃)) - cNormSq (U *ᵥ (ψ₁ + ψ₂)) -
    cNormSq (U *ᵥ (ψ₁ + ψ₃)) - cNormSq (U *ᵥ (ψ₂ + ψ₃)) +
    cNormSq (U *ᵥ ψ₁) + cNormSq (U *ᵥ ψ₂) + cNormSq (U *ᵥ ψ₃)

/-- Edge-reversal involution on `(S1)` Householder states `(b, h)`. -/
def revState {V R : Type*} (s : (V × V → R) × (V → R)) : (V × V → R) × (V → R) :=
  (fun p => s.1 (p.2, p.1), s.2)

private lemma localStep_add {V M : Type*} [Fintype V] [AddCommMonoid M]
    (adj : V → V → Prop) (A0 : V → M →+ M) (A1 : V → V → M →+ M) (ψ₁ ψ₂ : V → M) :
    localStep adj A0 A1 (ψ₁ + ψ₂) = localStep adj A0 A1 ψ₁ + localStep adj A0 A1 ψ₂ := by
  classical
  funext x
  simp only [localStep, Pi.add_apply, map_add]
  have hsum : (∑ y : V, if adj x y then A1 x y (ψ₁ y) + A1 x y (ψ₂ y) else 0) =
      (∑ y : V, if adj x y then A1 x y (ψ₁ y) else 0) +
      (∑ y : V, if adj x y then A1 x y (ψ₂ y) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : adj x y <;> simp [hy]
  rw [hsum]
  abel_nf

private lemma localStep_iterate_add {V M : Type*} [Fintype V] [AddCommMonoid M]
    (adj : V → V → Prop) (A0 : V → M →+ M) (A1 : V → V → M →+ M) :
    ∀ (t : ℕ) (ψ₁ ψ₂ : V → M),
      (localStep adj A0 A1)^[t] (ψ₁ + ψ₂) =
        (localStep adj A0 A1)^[t] ψ₁ + (localStep adj A0 A1)^[t] ψ₂
  | 0, _, _ => rfl
  | t + 1, ψ₁, ψ₂ => by
      simp only [Function.iterate_succ_apply']
      rw [localStep_iterate_add adj A0 A1 t ψ₁ ψ₂, localStep_add]

private lemma sorkinI3_eq_zero {n : Type*} [Fintype n]
    (U : Matrix n n ℂ) (ψ₁ ψ₂ ψ₃ : n → ℂ) : sorkinI3 U ψ₁ ψ₂ ψ₃ = 0 := by
  unfold sorkinI3 cNormSq
  simp only [Matrix.mulVec_add, Pi.add_apply]
  have hcomb : ∀ i : n,
      ‖(U *ᵥ ψ₁) i + (U *ᵥ ψ₂) i + (U *ᵥ ψ₃) i‖ ^ 2 -
        ‖(U *ᵥ ψ₁) i + (U *ᵥ ψ₂) i‖ ^ 2 -
        ‖(U *ᵥ ψ₁) i + (U *ᵥ ψ₃) i‖ ^ 2 -
        ‖(U *ᵥ ψ₂) i + (U *ᵥ ψ₃) i‖ ^ 2 +
        ‖(U *ᵥ ψ₁) i‖ ^ 2 + ‖(U *ᵥ ψ₂) i‖ ^ 2 + ‖(U *ᵥ ψ₃) i‖ ^ 2 = 0 :=
    fun i => sorkin_pointwise _ _ _
  calc ∑ i : n, ‖(U *ᵥ ψ₁) i + (U *ᵥ ψ₂) i + (U *ᵥ ψ₃) i‖ ^ 2 -
        ∑ i : n, ‖(U *ᵥ ψ₁) i + (U *ᵥ ψ₂) i‖ ^ 2 -
        ∑ i : n, ‖(U *ᵥ ψ₁) i + (U *ᵥ ψ₃) i‖ ^ 2 -
        ∑ i : n, ‖(U *ᵥ ψ₂) i + (U *ᵥ ψ₃) i‖ ^ 2 +
        ∑ i : n, ‖(U *ᵥ ψ₁) i‖ ^ 2 + ∑ i : n, ‖(U *ᵥ ψ₂) i‖ ^ 2 +
        ∑ i : n, ‖(U *ᵥ ψ₃) i‖ ^ 2
      = ∑ i : n, (‖(U *ᵥ ψ₁) i + (U *ᵥ ψ₂) i + (U *ᵥ ψ₃) i‖ ^ 2 -
          ‖(U *ᵥ ψ₁) i + (U *ᵥ ψ₂) i‖ ^ 2 -
          ‖(U *ᵥ ψ₁) i + (U *ᵥ ψ₃) i‖ ^ 2 -
          ‖(U *ᵥ ψ₂) i + (U *ᵥ ψ₃) i‖ ^ 2 +
          ‖(U *ᵥ ψ₁) i‖ ^ 2 + ‖(U *ᵥ ψ₂) i‖ ^ 2 + ‖(U *ᵥ ψ₃) i‖ ^ 2) := by
          simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    _ = ∑ _i : n, (0 : ℝ) := Finset.sum_congr rfl fun i _ => hcomb i
    _ = 0 := Finset.sum_const_zero

private lemma unitary_no_cloning {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix (n × n) (n × n) ℂ) (hU : Uᴴ * U = 1)
    (e₀ ψ φ : n → ℂ) (he₀ : cNormSq e₀ = 1)
    (hψ : U *ᵥ vecKron ψ e₀ = vecKron ψ ψ)
    (hφ : U *ᵥ vecKron φ e₀ = vecKron φ φ) :
    cInner ψ φ = 0 ∨ cInner ψ φ = 1 := by
  have he1 : cInner e₀ e₀ = 1 := by rw [cInner_self_eq, he₀, Complex.ofReal_one]
  have h1 : cInner (vecKron ψ e₀) (vecKron φ e₀) = cInner ψ φ := by
    rw [cInner_vecKron, he1, mul_one]
  have h2 : cInner (U *ᵥ vecKron ψ e₀) (U *ᵥ vecKron φ e₀) = cInner ψ φ * cInner ψ φ := by
    rw [hψ, hφ, cInner_vecKron]
  have h3 : cInner (U *ᵥ vecKron ψ e₀) (U *ᵥ vecKron φ e₀) = cInner (vecKron ψ e₀) (vecKron φ e₀) :=
    cInner_unitary U hU _ _
  have h12 : cInner ψ φ * cInner ψ φ = cInner ψ φ := h2.symm.trans (h3.trans h1)
  have heq : cInner ψ φ * (cInner ψ φ - 1) = 0 := by
    linear_combination h12
  rcases mul_eq_zero.mp heq with hz | hz1
  · exact Or.inl hz
  · exact Or.inr (sub_eq_zero.mp hz1)

private lemma stepWeightedS1_revState_invol {V R : Type*} [Fintype V] [CommRing R]
    (w : V → V → R) (k : R) (hsum : ∀ x : V, ∑ y : V, w x y = 1 - k)
    (s : (V × V → R) × (V → R)) :
    revState (stepWeightedS1 w k (fun _ => 0)
      (revState (stepWeightedS1 w k (fun _ => 0) s))) = s := by
  rcases s with ⟨b, h⟩
  let r0 := rWeightedS1 w k b h
  have hst1 : revState (stepWeightedS1 w k (fun _ => 0) (b, h)) =
      (fun p => 2 * r0 p.1 - b p, fun x => 2 * r0 x - h x) := by
    refine Prod.ext (funext fun ⟨x, y⟩ => ?_) (funext fun x => ?_) <;>
      simp [revState, stepWeightedS1, r0]
  have hr1 : rWeightedS1 w k (fun p => 2 * r0 p.1 - b p) (fun x => 2 * r0 x - h x) = r0 := by
    funext x
    simp only [rWeightedS1]
    have hsplit : (∑ y : V, w x y * (2 * r0 x - b (x, y))) =
        2 * r0 x * (∑ y : V, w x y) - ∑ y : V, w x y * b (x, y) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ => by ring
    rw [hsplit, hsum x]
    dsimp [r0, rWeightedS1]
    ring
  rw [hst1]
  refine Prod.ext (funext fun ⟨x, y⟩ => ?_) (funext fun x => ?_) <;>
    · dsimp only [revState, stepWeightedS1]
      rw [hr1]
      ring

/-- **Headline Theorem 1 (`CleanCrystal_NoCloning_Superposition_SorkinI3_And_Reversibility`, `CRY-102`, `CRY-169`, `CRY-161`, `CRY-115`, `shape, not a result`):**
1. **Superposition (`CRY-169`):** `W_8d k μ θs θm` is exact linear and satisfies exact double-slit
   cross-interference (pointwise on every `i : Fin 8` and summed in `cNormSq`); `localStep` iterates
   additively on `FCC12` (`fccAdj`) and `BCC12` (`bccAdj`) for all `t : ℕ`.
2. **Sorkin's Three-Slit Identity (`CRY-161`):** `sorkinI3 = 0` identically (total and pointwise)
   for `W_8d k μ θs θm` on `ℂ^8` and for `U64 a` (and any `M`) on `E_{12}` `ℂ^{64}`.
3. **Unitary No-Cloning (`CRY-102`):** Any unitary cloning machine forces `cInner ψ φ ∈ {0, 1}`,
   instantiated on `ℂ^8`, `ℂ^{16}`, and `ℂ^{64}`, plus explicit unit `ψ₀, φ₀ : Fin 8 → ℂ` with
   `cInner ψ₀ φ₀ = 1 / √2 ∉ {0, 1}` proving impossibility of unitary cloning.
4. **Reversibility (`CRY-115`):** `W_8d` has two-sided inverse `W_8dᴴ`, `F12lit^2 = 1`, `G12lit^2 = 1`,
   `U_D8 * U_D8^14 = 1 = U_D8^14 * U_D8`, and `stepWeightedS1` with `δ = 0` is an exact involution under
   edge-reversal `revState` for any `(w, k)` with row sum `1 - k`, instantiated on `FCC12` and `BCC12`. -/
theorem CleanCrystal_NoCloning_Superposition_SorkinI3_And_Reversibility :
    ((∀ (k μ θs θm : ℝ) (a b : ℂ) (ψ₁ ψ₂ : Fin 8 → ℂ),
        W_8d k μ θs θm *ᵥ (a • ψ₁ + b • ψ₂) =
          a • (W_8d k μ θs θm *ᵥ ψ₁) + b • (W_8d k μ θs θm *ᵥ ψ₂)) ∧
      (∀ (k μ θs θm : ℝ) (ψ₁ ψ₂ : Fin 8 → ℂ) (i : Fin 8),
        ‖(W_8d k μ θs θm *ᵥ (ψ₁ + ψ₂)) i‖ ^ 2 =
          ‖(W_8d k μ θs θm *ᵥ ψ₁) i‖ ^ 2 + ‖(W_8d k μ θs θm *ᵥ ψ₂) i‖ ^ 2 +
            2 * (star ((W_8d k μ θs θm *ᵥ ψ₁) i) * (W_8d k μ θs θm *ᵥ ψ₂) i).re) ∧
      (∀ (k μ θs θm : ℝ) (ψ₁ ψ₂ : Fin 8 → ℂ),
        cNormSq (W_8d k μ θs θm *ᵥ (ψ₁ + ψ₂)) =
          cNormSq (W_8d k μ θs θm *ᵥ ψ₁) + cNormSq (W_8d k μ θs θm *ᵥ ψ₂) +
            2 * (cInner (W_8d k μ θs θm *ᵥ ψ₁) (W_8d k μ θs θm *ᵥ ψ₂)).re) ∧
      (∀ {M : Type} [AddCommMonoid M] (A0 : FCC12 → M →+ M) (A1 : FCC12 → FCC12 → M →+ M)
          (t : ℕ) (ψ₁ ψ₂ : FCC12 → M),
        (localStep fccAdj A0 A1)^[t] (ψ₁ + ψ₂) =
          (localStep fccAdj A0 A1)^[t] ψ₁ + (localStep fccAdj A0 A1)^[t] ψ₂) ∧
      (∀ {M : Type} [AddCommMonoid M] (A0 : BCC12 → M →+ M) (A1 : BCC12 → BCC12 → M →+ M)
          (t : ℕ) (ψ₁ ψ₂ : BCC12 → M),
        (localStep bccAdj A0 A1)^[t] (ψ₁ + ψ₂) =
          (localStep bccAdj A0 A1)^[t] ψ₁ + (localStep bccAdj A0 A1)^[t] ψ₂)) ∧
    ((∀ (k μ θs θm : ℝ) (ψ₁ ψ₂ ψ₃ : Fin 8 → ℂ),
        sorkinI3 (W_8d k μ θs θm) ψ₁ ψ₂ ψ₃ = 0) ∧
      (∀ (k μ θs θm : ℝ) (ψ₁ ψ₂ ψ₃ : Fin 8 → ℂ) (i : Fin 8),
        ‖(W_8d k μ θs θm *ᵥ (ψ₁ + ψ₂ + ψ₃)) i‖ ^ 2 -
          ‖(W_8d k μ θs θm *ᵥ (ψ₁ + ψ₂)) i‖ ^ 2 -
          ‖(W_8d k μ θs θm *ᵥ (ψ₁ + ψ₃)) i‖ ^ 2 -
          ‖(W_8d k μ θs θm *ᵥ (ψ₂ + ψ₃)) i‖ ^ 2 +
          ‖(W_8d k μ θs θm *ᵥ ψ₁) i‖ ^ 2 + ‖(W_8d k μ θs θm *ᵥ ψ₂) i‖ ^ 2 +
          ‖(W_8d k μ θs θm *ᵥ ψ₃) i‖ ^ 2 = 0) ∧
      (∀ (M : Matrix (Fin 2 × Fin 16 × Fin 2) (Fin 2 × Fin 16 × Fin 2) ℂ)
          (ψ₁ ψ₂ ψ₃ : Fin 2 × Fin 16 × Fin 2 → ℂ),
        sorkinI3 M ψ₁ ψ₂ ψ₃ = 0) ∧
      (∀ (a : Fin 13) (ψ₁ ψ₂ ψ₃ : Fin 2 × Fin 16 × Fin 2 → ℂ),
        sorkinI3 (U64 a) ψ₁ ψ₂ ψ₃ = 0)) ∧
    ((∀ (U : Matrix (Fin 8 × Fin 8) (Fin 8 × Fin 8) ℂ), Uᴴ * U = 1 →
        ∀ (e₀ ψ φ : Fin 8 → ℂ), cNormSq e₀ = 1 →
          U *ᵥ vecKron ψ e₀ = vecKron ψ ψ → U *ᵥ vecKron φ e₀ = vecKron φ φ →
          cInner ψ φ = 0 ∨ cInner ψ φ = 1) ∧
      (∀ (U : Matrix (Fin 16 × Fin 16) (Fin 16 × Fin 16) ℂ), Uᴴ * U = 1 →
        ∀ (e₀ ψ φ : Fin 16 → ℂ), cNormSq e₀ = 1 →
          U *ᵥ vecKron ψ e₀ = vecKron ψ ψ → U *ᵥ vecKron φ e₀ = vecKron φ φ →
          cInner ψ φ = 0 ∨ cInner ψ φ = 1) ∧
      (∀ (U : Matrix ((Fin 2 × Fin 16 × Fin 2) × (Fin 2 × Fin 16 × Fin 2))
            ((Fin 2 × Fin 16 × Fin 2) × (Fin 2 × Fin 16 × Fin 2)) ℂ),
        Uᴴ * U = 1 →
        ∀ (e₀ ψ φ : Fin 2 × Fin 16 × Fin 2 → ℂ), cNormSq e₀ = 1 →
          U *ᵥ vecKron ψ e₀ = vecKron ψ ψ → U *ᵥ vecKron φ e₀ = vecKron φ φ →
          cInner ψ φ = 0 ∨ cInner ψ φ = 1) ∧
      (∃ ψ₀ φ₀ : Fin 8 → ℂ,
        cNormSq ψ₀ = 1 ∧ cNormSq φ₀ = 1 ∧
        cInner ψ₀ φ₀ = ((1 / Real.sqrt 2 : ℝ) : ℂ) ∧
        cInner ψ₀ φ₀ ≠ 0 ∧ cInner ψ₀ φ₀ ≠ 1 ∧
        ¬ ∃ (U : Matrix (Fin 8 × Fin 8) (Fin 8 × Fin 8) ℂ) (e₀ : Fin 8 → ℂ),
            Uᴴ * U = 1 ∧ cNormSq e₀ = 1 ∧
            U *ᵥ vecKron ψ₀ e₀ = vecKron ψ₀ ψ₀ ∧
            U *ᵥ vecKron φ₀ e₀ = vecKron φ₀ φ₀)) ∧
    ((∀ (k μ θs θm : ℝ) (ψ : Fin 8 → ℂ),
        (W_8d k μ θs θm)ᴴ *ᵥ (W_8d k μ θs θm *ᵥ ψ) = ψ ∧
        W_8d k μ θs θm *ᵥ ((W_8d k μ θs θm)ᴴ *ᵥ ψ) = ψ) ∧
      (F12lit * F12lit = 1 ∧ G12lit * G12lit = 1) ∧
      (U_D8 * U_D8 ^ 14 = 1 ∧ U_D8 ^ 14 * U_D8 = 1) ∧
      (∀ {V R : Type} [Fintype V] [CommRing R] (w : V → V → R) (k : R),
        (∀ x, ∑ y, w x y = 1 - k) →
        ∀ s, revState (stepWeightedS1 w k (fun _ => 0)
          (revState (stepWeightedS1 w k (fun _ => 0) s))) = s) ∧
      (∀ (k : ℚ) (s : (FCC12 × FCC12 → ℚ) × (FCC12 → ℚ)),
        revState (stepWeightedS1 (fccWeights k) k (fun _ => 0)
          (revState (stepWeightedS1 (fccWeights k) k (fun _ => 0) s))) = s) ∧
      (∀ (s : (BCC12 × BCC12 → ℚ) × (BCC12 → ℚ)),
        revState (stepWeightedS1 bccWeights26 (1 / 6 : ℚ) (fun _ => 0)
          (revState (stepWeightedS1 bccWeights26 (1 / 6 : ℚ) (fun _ => 0) s))) = s)) := by
  have hD8 := DwellFlip_8D_Unitarity_DiracKleinGordon_Dispersion_And_ChargeConjugation
  have hE12 := E12_SU64_Factorization_T9Bridge_SpinHalf_And_Spin13_Dirac
  have hBip := E12_Bipartite_HalfSteps_F12_G12_CharPoly_And_E8_RootCount
  have hS1 := S1_Householder_To_TwoStep_Wave_Equivalence.{0, 0}
  refine ⟨⟨?_, ?_, ?_, fun A0 A1 => localStep_iterate_add fccAdj A0 A1,
      fun A0 A1 => localStep_iterate_add bccAdj A0 A1⟩,
    ⟨fun k μ θs θm => sorkinI3_eq_zero (W_8d k μ θs θm), ?_,
      fun M => sorkinI3_eq_zero M, fun a => sorkinI3_eq_zero (U64 a)⟩,
    ⟨fun U hU => unitary_no_cloning U hU, fun U hU => unitary_no_cloning U hU,
      fun U hU => unitary_no_cloning U hU, ?_⟩,
    ⟨?_, ⟨hBip.1.2.2.1, hBip.1.2.2.2.1⟩, ?_,
      fun w k hsum => stepWeightedS1_revState_invol w k hsum, ?_, ?_⟩⟩
  · intro k μ θs θm a b ψ₁ ψ₂
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
  · intro k μ θs θm ψ₁ ψ₂ i
    rw [Matrix.mulVec_add, Pi.add_apply, complex_norm_sq_add]
  · intro k μ θs θm ψ₁ ψ₂
    rw [Matrix.mulVec_add, cNormSq_add]
  · intro k μ θs θm ψ₁ ψ₂ ψ₃ i
    simp only [Matrix.mulVec_add, Pi.add_apply]
    exact sorkin_pointwise _ _ _
  · let ψ₀ : Fin 8 → ℂ := Pi.single 0 1
    let φ₀ : Fin 8 → ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ) • (Pi.single 0 1 + Pi.single 1 1)
    have hsqrt2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hψ_in : cInner ψ₀ ψ₀ = 1 := by
      simp [ψ₀, cInner, Fin.sum_univ_eight]
    have hψ_norm : cNormSq ψ₀ = 1 := by
      apply Complex.ofReal_injective
      rw [← cInner_self_eq, hψ_in, Complex.ofReal_one]
    have hφ_in : cInner φ₀ φ₀ = 1 := by
      have hsum : cInner (Pi.single (0 : Fin 8) (1 : ℂ) + Pi.single 1 1)
          (Pi.single (0 : Fin 8) (1 : ℂ) + Pi.single 1 1) = 2 := by
        simp [cInner, Fin.sum_univ_eight]; norm_num
      rw [cInner_smul_left, cInner_smul_right, hsum, Complex.star_def, Complex.conj_ofReal]
      rw [← mul_assoc, ← Complex.ofReal_mul, ← sq, div_pow, one_pow, hsqrt2]
      push_cast; norm_num
    have hφ_norm : cNormSq φ₀ = 1 := by
      apply Complex.ofReal_injective
      rw [← cInner_self_eq, hφ_in, Complex.ofReal_one]
    have hov : cInner ψ₀ φ₀ = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
      have h0 : cInner ψ₀ (Pi.single (0 : Fin 8) (1 : ℂ) + Pi.single 1 1) = 1 := by
        simp [ψ₀, cInner, Fin.sum_univ_eight]
      rw [cInner_smul_right, h0, mul_one]
    have hne0 : cInner ψ₀ φ₀ ≠ 0 := by
      rw [hov, ne_eq, ← Complex.ofReal_zero, Complex.ofReal_inj]
      exact div_ne_zero one_ne_zero hsqrt2_pos.ne'
    have hne1 : cInner ψ₀ φ₀ ≠ 1 := by
      rw [hov, ne_eq, ← Complex.ofReal_one, Complex.ofReal_inj]
      intro h
      have hs : Real.sqrt 2 = 1 := by
        have h' := congrArg (fun t => t * Real.sqrt 2) h
        simpa [hsqrt2_pos.ne'] using h'.symm
      have hsq : Real.sqrt 2 ^ 2 = 1 ^ 2 := congrArg (· ^ 2) hs
      rw [hsqrt2] at hsq
      norm_num at hsq
    refine ⟨ψ₀, φ₀, hψ_norm, hφ_norm, hov, hne0, hne1, ?_⟩
    rintro ⟨U, e₀, hU, he₀, hUψ, hUφ⟩
    rcases unitary_no_cloning U hU e₀ ψ₀ φ₀ he₀ hUψ hUφ with h0 | h1
    · exact hne0 h0
    · exact hne1 h1
  · intro k μ θs θm ψ
    have hu := hD8.2 k μ θs θm
    refine ⟨?_, ?_⟩
    · rw [Matrix.mulVec_mulVec, hu.1, Matrix.one_mulVec]
    · rw [Matrix.mulVec_mulVec, hu.2.1, Matrix.one_mulVec]
  · rcases hE12 with ⟨_, _, _, _, ⟨_, hUD8_15, _⟩, _⟩
    refine ⟨?_, ?_⟩
    · calc U_D8 * U_D8 ^ 14 = U_D8 ^ 1 * U_D8 ^ 14 := by rw [pow_one]
        _ = U_D8 ^ (1 + 14) := (pow_add U_D8 1 14).symm
        _ = 1 := hUD8_15
    · calc U_D8 ^ 14 * U_D8 = U_D8 ^ 14 * U_D8 ^ 1 := by rw [pow_one]
        _ = U_D8 ^ (14 + 1) := (pow_add U_D8 14 1).symm
        _ = 1 := hUD8_15
  · intro k s
    have hfcc := hS1.2.1 k (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => by ring)
    exact stepWeightedS1_revState_invol (fccWeights k) k hfcc.2.2.1 s
  · intro s
    rcases hS1.2.2 with ⟨_, _, _, _, _, _, hbcc_sum, _⟩
    exact stepWeightedS1_revState_invol bccWeights26 (1 / 6 : ℚ) hbcc_sum s

/-! ## §2 Exact No-Signalling and Unitary Noether Conservation (`CRY-098`, `CRY-093`) -/

private lemma localStep_noSignalling {V M : Type*} [Fintype V] [AddCommMonoid M]
    (adj : V → V → Prop) (A0 : V → M →+ M) (A1 : V → V → M →+ M) (ψ₁ ψ₂ : V → M) :
    ∀ (t : ℕ) (x : V), (∀ y, ReachableWithin adj t x y → ψ₁ y = ψ₂ y) →
      (localStep adj A0 A1)^[t] ψ₁ x = (localStep adj A0 A1)^[t] ψ₂ x
  | 0, x, h => h x rfl
  | t + 1, x, h => by
      classical
      simp only [Function.iterate_succ_apply', localStep]
      have hx : (localStep adj A0 A1)^[t] ψ₁ x = (localStep adj A0 A1)^[t] ψ₂ x :=
        localStep_noSignalling adj A0 A1 ψ₁ ψ₂ t x fun z hz => h z ⟨x, Or.inl rfl, hz⟩
      rw [hx]
      congr 1
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hy : adj x y
      · simp only [hy, ↓reduceIte]
        have hy_eq : (localStep adj A0 A1)^[t] ψ₁ y = (localStep adj A0 A1)^[t] ψ₂ y :=
          localStep_noSignalling adj A0 A1 ψ₁ ψ₂ t y fun z hz => h z ⟨y, Or.inr hy, hz⟩
        rw [hy_eq]
      · simp only [hy, ↓reduceIte]

private lemma rWeightedS1_sub {V R : Type*} [Fintype V] [CommRing R]
    (w : V → V → R) (k : R) (b₁ b₂ : V × V → R) (h₁ h₂ : V → R) (x : V) :
    rWeightedS1 w k (fun p => b₁ p - b₂ p) (fun y => h₁ y - h₂ y) x =
      rWeightedS1 w k b₁ h₁ x - rWeightedS1 w k b₂ h₂ x := by
  simp only [rWeightedS1, mul_sub, Finset.sum_sub_distrib]
  ring

private lemma trajWeightedS1_sub {V R : Type*} [Fintype V] [CommRing R]
    (w : V → V → R) (k : R) (δ₁ δ₂ : ℕ → V → R) :
    ∀ t : ℕ, trajWeightedS1 w k (fun s x => δ₁ s x - δ₂ s x) t =
      (fun p => (trajWeightedS1 w k δ₁ t).1 p - (trajWeightedS1 w k δ₂ t).1 p,
       fun x => (trajWeightedS1 w k δ₁ t).2 x - (trajWeightedS1 w k δ₂ t).2 x)
  | 0 => Prod.ext (funext fun _ => by simp [trajWeightedS1]) (funext fun _ => by simp [trajWeightedS1])
  | t + 1 => by
      have ih := trajWeightedS1_sub w k δ₁ δ₂ t
      simp only [trajWeightedS1, ih, stepWeightedS1]
      have hr : rWeightedS1 w k
          (fun p => (trajWeightedS1 w k δ₁ t).1 p - (trajWeightedS1 w k δ₂ t).1 p)
          (fun x => (trajWeightedS1 w k δ₁ t).2 x - (trajWeightedS1 w k δ₂ t).2 x) =
          fun x => rWeightedS1 w k (trajWeightedS1 w k δ₁ t).1 (trajWeightedS1 w k δ₁ t).2 x -
            rWeightedS1 w k (trajWeightedS1 w k δ₂ t).1 (trajWeightedS1 w k δ₂ t).2 x :=
        funext fun x => rWeightedS1_sub w k _ _ _ _ x
      refine Prod.ext (funext fun ⟨x, y⟩ => ?_) (funext fun x => ?_)
      · dsimp only; rw [hr]; ring
      · dsimp only; rw [hr]; ring

private lemma ufWeightedS1_sub {V R : Type*} [Fintype V] [CommRing R]
    (w : V → V → R) (k : R) (δ₁ δ₂ : ℕ → V → R) :
    ∀ t x, ufWeightedS1 w k (fun s y => δ₁ s y - δ₂ s y) t x =
      ufWeightedS1 w k δ₁ t x - ufWeightedS1 w k δ₂ t x
  | 0, x => by simp [ufWeightedS1]
  | t + 1, x => by
      have ih := ufWeightedS1_sub w k δ₁ δ₂ t x
      simp only [ufWeightedS1, ih, trajWeightedS1_sub, rWeightedS1_sub]
      ring

private lemma waveWeightedU_sub {V R : Type*} [Fintype V] [CommRing R]
    (w : V → V → R) (k : R) (src₁ src₂ : ℕ → V → R) :
    ∀ t x, waveWeightedU w k (fun s y => src₁ s y - src₂ s y) t x =
      waveWeightedU w k src₁ t x - waveWeightedU w k src₂ t x := by
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
      intro x
      rcases t with _ | _ | t
      · simp [waveWeightedU]
      · simp [waveWeightedU]
      · have ih1 : ∀ y, waveWeightedU w k (fun s z => src₁ s z - src₂ s z) (t + 1) y =
            waveWeightedU w k src₁ (t + 1) y - waveWeightedU w k src₂ (t + 1) y :=
          fun y => ih (t + 1) (by omega) y
        have ih0 := ih t (by omega) x
        simp only [waveWeightedU, ih1, ih0, mul_sub, Finset.sum_sub_distrib]
        ring

private lemma unitary_pow_and_comm {n : Type*} [Fintype n] [DecidableEq n]
    (U Q : Matrix n n ℂ) (hU : Uᴴ * U = 1) (hcomm : U * Q = Q * U) :
    ∀ t : ℕ, (U ^ t)ᴴ * (U ^ t) = 1 ∧ U ^ t * Q = Q * U ^ t
  | 0 => by simp
  | t + 1 => by
      obtain ⟨hu, hc⟩ := unitary_pow_and_comm U Q hU hcomm t
      refine ⟨?_, ?_⟩
      · calc (U ^ (t + 1))ᴴ * (U ^ (t + 1))
            = (U ^ t * U)ᴴ * (U ^ t * U) := by rw [pow_succ]
          _ = Uᴴ * ((U ^ t)ᴴ * U ^ t) * U := by
              rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
          _ = Uᴴ * 1 * U := by rw [hu]
          _ = 1 := by rw [Matrix.mul_one, hU]
      · calc U ^ (t + 1) * Q = (U ^ t * U) * Q := by rw [pow_succ]
          _ = U ^ t * (U * Q) := Matrix.mul_assoc _ _ _
          _ = U ^ t * (Q * U) := by rw [hcomm]
          _ = (U ^ t * Q) * U := (Matrix.mul_assoc _ _ _).symm
          _ = (Q * U ^ t) * U := by rw [hc]
          _ = Q * U ^ (t + 1) := by rw [Matrix.mul_assoc, ← pow_succ]

private lemma unitary_noether_step {n : Type*} [Fintype n] [DecidableEq n]
    (U Q : Matrix n n ℂ) (hU : Uᴴ * U = 1) (hcomm : U * Q = Q * U) (ψ : n → ℂ) :
    cInner (U *ᵥ ψ) (Q *ᵥ (U *ᵥ ψ)) = cInner ψ (Q *ᵥ ψ) := by
  rw [Matrix.mulVec_mulVec, ← hcomm, ← Matrix.mulVec_mulVec, cInner_unitary U hU]

private lemma unitary_noether_pow {n : Type*} [Fintype n] [DecidableEq n]
    (U Q : Matrix n n ℂ) (hU : Uᴴ * U = 1) (hcomm : U * Q = Q * U) (t : ℕ) (ψ : n → ℂ) :
    cInner (U ^ t *ᵥ ψ) (Q *ᵥ (U ^ t *ᵥ ψ)) = cInner ψ (Q *ᵥ ψ) := by
  obtain ⟨hut, hct⟩ := unitary_pow_and_comm U Q hU hcomm t
  exact unitary_noether_step (U ^ t) Q hut hct ψ

/-- `SU(2)_L` Casimir operator on `E_8` `copy1` (`16 x 16`). -/
noncomputable def T_su2_casimir : Matrix (Fin 16) (Fin 16) ℂ :=
  T_su2 0 * T_su2 0 + T_su2 1 * T_su2 1 + T_su2 2 * T_su2 2

/-- `SU(3)_c` Casimir operator on `E_8` `copy1` (`16 x 16`). -/
noncomputable def L_su3_casimir : Matrix (Fin 16) (Fin 16) ℂ :=
  ∑ a : Fin 8, L_su3 a * L_su3 a

private def T1_Z_16 : Matrix (Fin 16) (Fin 16) ℤ :=
  chev16 (Roof.node 1) + (chev16 (Roof.node 1))ᵀ

private def T1_lit_16 : Matrix (Fin 16) (Fin 16) ℤ :=
  Matrix.of fun i j =>
    if (i.val = 4 ∧ j.val = 2) ∨ (i.val = 2 ∧ j.val = 4) ∨
       (i.val = 5 ∧ j.val = 3) ∨ (i.val = 3 ∧ j.val = 5) ∨
       (i.val = 8 ∧ j.val = 6) ∨ (i.val = 6 ∧ j.val = 8) ∨
       (i.val = 15 ∧ j.val = 14) ∨ (i.val = 14 ∧ j.val = 15) then -1 else 0

private def L1_Z_16 : Matrix (Fin 16) (Fin 16) ℤ :=
  chev16 (Roof.node 0) + (chev16 (Roof.node 0))ᵀ

private def L1_lit_16 : Matrix (Fin 16) (Fin 16) ℤ :=
  Matrix.of fun i j =>
    if (i.val = 6 ∧ j.val = 3) ∨ (i.val = 3 ∧ j.val = 6) ∨
       (i.val = 8 ∧ j.val = 5) ∨ (i.val = 5 ∧ j.val = 8) ∨
       (i.val = 10 ∧ j.val = 7) ∨ (i.val = 7 ∧ j.val = 10) ∨
       (i.val = 11 ∧ j.val = 9) ∨ (i.val = 9 ∧ j.val = 11) then -1 else 0

private lemma T1_Z_cube : T1_Z_16 * T1_Z_16 * T1_Z_16 = T1_Z_16 := by
  have heq : T1_Z_16 = T1_lit_16 := mat_eq_of_bool16 (by decide +kernel)
  rw [heq]
  exact mat_eq_of_bool16 (by decide +kernel)

private lemma L1_Z_cube : L1_Z_16 * L1_Z_16 * L1_Z_16 = L1_Z_16 := by
  have heq : L1_Z_16 = L1_lit_16 := mat_eq_of_bool16 (by decide +kernel)
  rw [heq]
  exact mat_eq_of_bool16 (by decide +kernel)

/-- `16D` Hermitian involution built from `T_su2 0`: `I - 4 * T_0^2 + 2 * T_0`. -/
noncomputable def H_su2_0 : Matrix (Fin 16) (Fin 16) ℂ :=
  (1 - (4 : ℂ) • (T_su2 0 * T_su2 0)) + (2 : ℂ) • T_su2 0

/-- `16D` unitary built from `T_su2 0`: `cos θ • I + i sin θ • H_su2_0`. -/
noncomputable def U_su2_0 (θ : ℝ) : Matrix (Fin 16) (Fin 16) ℂ :=
  (Real.cos θ : ℂ) • 1 + (Complex.I * (Real.sin θ : ℂ)) • H_su2_0

/-- `16D` Hermitian involution built from `L_su3 0`: `I - 4 * L_0^2 + 2 * L_0`. -/
noncomputable def H_su3_0 : Matrix (Fin 16) (Fin 16) ℂ :=
  (1 - (4 : ℂ) • (L_su3 0 * L_su3 0)) + (2 : ℂ) • L_su3 0

/-- `16D` unitary built from `L_su3 0`: `cos θ • I + i sin θ • H_su3_0`. -/
noncomputable def U_su3_0 (θ : ℝ) : Matrix (Fin 16) (Fin 16) ℂ :=
  (Real.cos θ : ℂ) • 1 + (Complex.I * (Real.sin θ : ℂ)) • H_su3_0

lemma copy1_involution_unitaries (θ : ℝ) :
    (H_su2_0ᴴ = H_su2_0 ∧ H_su2_0 * H_su2_0 = 1 ∧ (U_su2_0 θ)ᴴ * U_su2_0 θ = 1) ∧
    (H_su3_0ᴴ = H_su3_0 ∧ H_su3_0 * H_su3_0 = 1 ∧ (U_su3_0 θ)ᴴ * U_su3_0 θ = 1) := by
  rcases E8_Copy1_SU2L_Chiral_And_SU3C_Color_Algebras with
    ⟨⟨hT0_chev, hL0_chev, _, _⟩, hT_herm, _, _, _, _, hL_herm, _, _, _, _⟩
  have hT0h : (T_su2 0)ᴴ = T_su2 0 := hT_herm 0
  have hL0h : (L_su3 0)ᴴ = L_su3 0 := hL_herm 0
  have hT0eq : (2 : ℂ) • T_su2 0 = T1_Z_16.map (Int.cast : ℤ → ℂ) := by
    rw [hT0_chev, smul_smul]; norm_num; rfl
  have hL0eq : (2 : ℂ) • L_su3 0 = L1_Z_16.map (Int.cast : ℤ → ℂ) := by
    rw [hL0_chev, smul_smul]; norm_num; rfl
  have hT0_cube : ((2 : ℂ) • T_su2 0) * ((2 : ℂ) • T_su2 0) * ((2 : ℂ) • T_su2 0) =
      (2 : ℂ) • T_su2 0 := by
    rw [hT0eq, ← intCast_mat_mul, ← intCast_mat_mul, T1_Z_cube]
  have hL0_cube : ((2 : ℂ) • L_su3 0) * ((2 : ℂ) • L_su3 0) * ((2 : ℂ) • L_su3 0) =
      (2 : ℂ) • L_su3 0 := by
    rw [hL0eq, ← intCast_mat_mul, ← intCast_mat_mul, L1_Z_cube]
  have herm_unit_of_cube : ∀ (X : Matrix (Fin 16) (Fin 16) ℂ),
      Xᴴ = X →
      ((2 : ℂ) • X) * ((2 : ℂ) • X) * ((2 : ℂ) • X) = (2 : ℂ) • X →
      let H := (1 - (4 : ℂ) • (X * X)) + (2 : ℂ) • X
      let U := (Real.cos θ : ℂ) • 1 + (Complex.I * (Real.sin θ : ℂ)) • H
      Hᴴ = H ∧ H * H = 1 ∧ Uᴴ * U = 1 := by
    intro X hXh hcube H U
    have hP_eq : (4 : ℂ) • (X * X) = ((2 : ℂ) • X) * ((2 : ℂ) • X) := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; norm_num
    have hH_h : Hᴴ = H := by
      dsimp only [H]
      simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
        Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hXh, Complex.star_def,
        Complex.conj_ofNat]
    have hX4 : ((2 : ℂ) • X) * ((2 : ℂ) • X) * (((2 : ℂ) • X) * ((2 : ℂ) • X)) =
        ((2 : ℂ) • X) * ((2 : ℂ) • X) := by
      calc _ = (((2 : ℂ) • X) * ((2 : ℂ) • X) * ((2 : ℂ) • X)) * ((2 : ℂ) • X) :=
            (Matrix.mul_assoc _ _ _).symm
        _ = ((2 : ℂ) • X) * ((2 : ℂ) • X) := by rw [hcube]
    have hH2 : H * H = 1 := by
      dsimp only [H]
      rw [hP_eq]
      set A := (2 : ℂ) • X
      set P := A * A
      have hPA : P * A = A := hcube
      have hAP : A * P = A := by dsimp [P]; rw [← Matrix.mul_assoc, hcube]
      have hPP : P * P = P := hX4
      calc ((1 - P) + A) * ((1 - P) + A)
          = (1 - P) * (1 - P) + (1 - P) * A + A * (1 - P) + A * A := by
              simp [Matrix.add_mul, Matrix.mul_add]; abel
        _ = (1 - P - P + P * P) + (A - P * A) + (A - A * P) + P := by
              simp [Matrix.sub_mul, Matrix.mul_sub]; abel
        _ = (1 - P - P + P) + (A - A) + (A - A) + P := by rw [hPP, hPA, hAP]
        _ = 1 := by abel
    have hU : Uᴴ * U = 1 := by
      dsimp only [U]
      have hUdag : ((Real.cos θ : ℂ) • 1 + (Complex.I * (Real.sin θ : ℂ)) • H)ᴴ =
          (Real.cos θ : ℂ) • 1 - (Complex.I * (Real.sin θ : ℂ)) • H := by
        simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
          hH_h, Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul, neg_smul,
          ← sub_eq_add_neg]
      rw [hUdag]
      have hi : (Complex.I * (Real.sin θ : ℂ)) * (Complex.I * (Real.sin θ : ℂ)) =
          -((Real.sin θ : ℂ) * (Real.sin θ : ℂ)) := by
        calc _ = (Complex.I * Complex.I) * ((Real.sin θ : ℂ) * (Real.sin θ : ℂ)) := by ring
          _ = _ := by rw [Complex.I_mul_I]; ring
      have hcs : (Real.cos θ : ℂ) * (Real.cos θ : ℂ) +
          (Real.sin θ : ℂ) * (Real.sin θ : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← sq, ← sq,
          Real.cos_sq_add_sin_sq, Complex.ofReal_one]
      simp only [sub_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, one_mul, mul_one,
        hH2, hi, mul_comm (Real.cos θ : ℂ) (Complex.I * (Real.sin θ : ℂ)), neg_smul, smul_neg]
      calc _ = ((Real.cos θ : ℂ) * (Real.cos θ : ℂ)) • (1 : Matrix (Fin 16) (Fin 16) ℂ) +
            ((Real.sin θ : ℂ) * (Real.sin θ : ℂ)) • 1 := by abel
        _ = ((Real.cos θ : ℂ) * (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * (Real.sin θ : ℂ)) • 1 :=
            (add_smul _ _ _).symm
        _ = 1 := by rw [hcs, one_smul]
    exact ⟨hH_h, hH2, hU⟩
  exact ⟨herm_unit_of_cube (T_su2 0) hT0h hT0_cube, herm_unit_of_cube (L_su3 0) hL0h hL0_cube⟩

lemma herm_right_unitary {n : Type*} [Fintype n] [DecidableEq n]
    (H : Matrix n n ℂ) (hHh : Hᴴ = H) (hH2 : H * H = 1) (θ : ℝ) :
    let U := (Real.cos θ : ℂ) • 1 + (Complex.I * (Real.sin θ : ℂ)) • H
    U * Uᴴ = 1 := by
  intro U
  have hUdag : Uᴴ = (Real.cos θ : ℂ) • 1 - (Complex.I * (Real.sin θ : ℂ)) • H := by
    dsimp only [U]
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      hHh, Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul, neg_smul,
      ← sub_eq_add_neg]
  rw [hUdag]
  have hi : (Complex.I * (Real.sin θ : ℂ)) * (Complex.I * (Real.sin θ : ℂ)) =
      -((Real.sin θ : ℂ) * (Real.sin θ : ℂ)) := by
    calc _ = (Complex.I * Complex.I) * ((Real.sin θ : ℂ) * (Real.sin θ : ℂ)) := by ring
      _ = _ := by rw [Complex.I_mul_I]; ring
  have hcs : (Real.cos θ : ℂ) * (Real.cos θ : ℂ) +
      (Real.sin θ : ℂ) * (Real.sin θ : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← sq, ← sq,
      Real.cos_sq_add_sin_sq, Complex.ofReal_one]
  dsimp only [U]
  simp only [add_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_smul, one_mul, mul_one,
    hH2, hi, mul_comm (Real.cos θ : ℂ) (Complex.I * (Real.sin θ : ℂ)), neg_smul, smul_neg]
  calc _ = ((Real.cos θ : ℂ) * (Real.cos θ : ℂ)) • (1 : Matrix n n ℂ) +
        ((Real.sin θ : ℂ) * (Real.sin θ : ℂ)) • 1 := by abel
    _ = ((Real.cos θ : ℂ) * (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * (Real.sin θ : ℂ)) • 1 :=
        (add_smul _ _ _).symm
    _ = 1 := by rw [hcs, one_smul]

lemma copy1_poly_unitary_comm (X Q : Matrix (Fin 16) (Fin 16) ℂ)
    (hXQ : X * Q = Q * X) (θ : ℝ) :
    let H := (1 - (4 : ℂ) • (X * X)) + (2 : ℂ) • X
    let U := (Real.cos θ : ℂ) • 1 + (Complex.I * (Real.sin θ : ℂ)) • H
    H * Q = Q * H ∧ U * Q = Q * U := by
  intro H U
  have hX2Q : (X * X) * Q = Q * (X * X) := by
    calc (X * X) * Q = X * (X * Q) := Matrix.mul_assoc _ _ _
      _ = X * (Q * X) := by rw [hXQ]
      _ = (X * Q) * X := (Matrix.mul_assoc _ _ _).symm
      _ = (Q * X) * X := by rw [hXQ]
      _ = Q * (X * X) := Matrix.mul_assoc _ _ _
  have hHQ : H * Q = Q * H := by
    dsimp only [H]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, hX2Q, hXQ]
  refine ⟨hHQ, ?_⟩
  dsimp only [U]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul, hHQ]

lemma W_8d_comm_Hsin_8d (k μ θs θm : ℝ) :
    W_8d k μ θs θm * Hsin_8d k μ θs θm = Hsin_8d k μ θs θm * W_8d k μ θs θm := by
  have hu := DwellFlip_8D_Unitarity_DiracKleinGordon_Dispersion_And_ChargeConjugation.2 k μ θs θm
  have hgen : ∀ (W : Matrix (Fin 8) (Fin 8) ℂ) (c : ℂ), Wᴴ * W = 1 → W * Wᴴ = 1 →
      W * (c • (W - Wᴴ)) = (c • (W - Wᴴ)) * W := fun W c h1 h2 => by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, h1, h2]
  exact hgen (W_8d k μ θs θm) (1 / (2 * Complex.I)) hu.1 hu.2.1

lemma W_8d_comm_Hsin_8d_sq (k μ θs θm : ℝ) :
    W_8d k μ θs θm * Hsin_8d k μ θs θm ^ 2 = Hsin_8d k μ θs θm ^ 2 * W_8d k μ θs θm := by
  have hc := W_8d_comm_Hsin_8d k μ θs θm
  calc W_8d k μ θs θm * Hsin_8d k μ θs θm ^ 2
      = W_8d k μ θs θm * (Hsin_8d k μ θs θm * Hsin_8d k μ θs θm) := by rw [sq]
    _ = (W_8d k μ θs θm * Hsin_8d k μ θs θm) * Hsin_8d k μ θs θm := (Matrix.mul_assoc _ _ _).symm
    _ = (Hsin_8d k μ θs θm * W_8d k μ θs θm) * Hsin_8d k μ θs θm := by rw [hc]
    _ = Hsin_8d k μ θs θm * (W_8d k μ θs θm * Hsin_8d k μ θs θm) := Matrix.mul_assoc _ _ _
    _ = Hsin_8d k μ θs θm * (Hsin_8d k μ θs θm * W_8d k μ θs θm) := by rw [hc]
    _ = Hsin_8d k μ θs θm ^ 2 * W_8d k μ θs θm := by rw [← Matrix.mul_assoc, ← sq]

private lemma U64_unitary (k : Fin 13) : (U64 k)ᴴ * U64 k = 1 := by
  have hT := E12_SU64_Factorization_T9Bridge_SpinHalf_And_Spin13_Dirac.1 k
  have hdag : (U64 k)ᴴ = ((1 / Real.sqrt 2 : ℝ) : ℂ) • (1 - T64 k) := by
    unfold U64
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_one, hT.1,
      Complex.star_def, Complex.conj_ofReal, ← sub_eq_add_neg]
  have hsq : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_mul, ← sq, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [hdag, U64, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq]
  have hprod : (1 - T64 k) * (1 + T64 k) = (2 : ℂ) • 1 := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one, hT.2, two_smul]
    abel
  rw [hprod, smul_smul]
  norm_num

private lemma T64_0_7_comm_9_12 (k : Fin 8) (m : Fin 4) :
    T64 ⟨k.val, by omega⟩ * T64 ⟨m.val + 9, by omega⟩ =
      T64 ⟨m.val + 9, by omega⟩ * T64 ⟨k.val, by omega⟩ := by
  rcases E12_SU64_Factorization_T9Bridge_SpinHalf_And_Spin13_Dirac with
    ⟨_, _, ⟨h07, _, h9, h10, h11, h12, _, _⟩, _⟩
  have hinj := (Matrix.reindexAlgEquiv ℂ ℂ permB).injective
  apply hinj
  simp only [Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply]
  change Matrix.reindex permB permB (T64 ⟨k.val, by omega⟩ * T64 ⟨m.val + 9, by omega⟩) =
    Matrix.reindex permB permB (T64 ⟨m.val + 9, by omega⟩ * T64 ⟨k.val, by omega⟩)
  have hmul : ∀ X Y : Matrix (Fin 2 × Fin 16 × Fin 2) (Fin 2 × Fin 16 × Fin 2) ℂ,
      Matrix.reindex permB permB (X * Y) =
        Matrix.reindex permB permB X * Matrix.reindex permB permB Y := by
    intro X Y
    exact (Matrix.reindexAlgEquiv ℂ ℂ permB).map_mul X Y
  rw [hmul, hmul, h07 k]
  fin_cases m
  · change (_ ⊗ₖ (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)) *
        Matrix.reindex permB permB (T64 9) =
      Matrix.reindex permB permB (T64 9) * (_ ⊗ₖ 1)
    rw [h9, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]
  · change (_ ⊗ₖ (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)) *
        Matrix.reindex permB permB (T64 10) =
      Matrix.reindex permB permB (T64 10) * (_ ⊗ₖ 1)
    rw [h10, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]
  · change (_ ⊗ₖ (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)) *
        Matrix.reindex permB permB (T64 11) =
      Matrix.reindex permB permB (T64 11) * (_ ⊗ₖ 1)
    rw [h11, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]
  · change (_ ⊗ₖ (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)) *
        Matrix.reindex permB permB (T64 12) =
      Matrix.reindex permB permB (T64 12) * (_ ⊗ₖ 1)
    rw [h12, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]

/-- **Headline Theorem 2 (`CleanCrystal_NoSignalling_And_UnitaryNoether_Conservation`, `CRY-098`, `CRY-093`, `shape, not a result`):**
Directly from `CleanCrystal_S1_And_Walk_Strict_LightCone_LiebRobinson`, `DwellFlip_8D`,
`E8_Copy1_SU2L_Chiral_And_SU3C_Color_Algebras`, and `E12_SU64_Factorization_T9Bridge_SpinHalf_And_Spin13_Dirac`:
1. **Exact no-signalling (`CRY-098`):** Both `localStep` walks and `(S1)` / 2-step wave evolutions
   (`ufWeightedS1`, `waveWeightedU`) agree identically at `x` whenever inputs/sources agree on the
   causal past cone `ReachableWithin adj t x`, instantiated on `FCC12` (`fccWeights`) and `BCC12` (`bccWeights26`).
2. **Exact unitary Noether conservation (`CRY-093`):** If `Uᴴ * U = 1` and `U * Q = Q * U`, then
   `cInner (U^t *ᵥ ψ) (Q *ᵥ (U^t *ᵥ ψ)) = cInner ψ (Q *ᵥ ψ)` for all `t : ℕ`; instantiated for
   `W_8d^t` conserving `Hsin_8d` and `Hsin_8d^2`, `E_8` `copy1` unitaries `(U_su2_0 θ)^t` and
   `(U_su3_0 θ)^t` conserving the commuting `SU(3)_c`/`SU(2)_L`/`Y` charges and Casimirs, and
   `E_{12}` `64D` `U64 9..12` conserving `T64 0..7` (`U64 0..7` conserving `T64 9..12`). -/
theorem CleanCrystal_NoSignalling_And_UnitaryNoether_Conservation :
    ((∀ {V M : Type} [Fintype V] [AddCommMonoid M]
        (adj : V → V → Prop) (A0 : V → M →+ M) (A1 : V → V → M →+ M)
        (ψ₁ ψ₂ : V → M) (t : ℕ) (x : V),
      (∀ y, ReachableWithin adj t x y → ψ₁ y = ψ₂ y) →
      (localStep adj A0 A1)^[t] ψ₁ x = (localStep adj A0 A1)^[t] ψ₂ x) ∧
      (∀ {M : Type} [AddCommMonoid M] (A0 : FCC12 → M →+ M) (A1 : FCC12 → FCC12 → M →+ M)
          (ψ₁ ψ₂ : FCC12 → M) (t : ℕ) (x : FCC12),
        (∀ y, ReachableWithin fccAdj t x y → ψ₁ y = ψ₂ y) →
        (localStep fccAdj A0 A1)^[t] ψ₁ x = (localStep fccAdj A0 A1)^[t] ψ₂ x) ∧
      (∀ {M : Type} [AddCommMonoid M] (A0 : BCC12 → M →+ M) (A1 : BCC12 → BCC12 → M →+ M)
          (ψ₁ ψ₂ : BCC12 → M) (t : ℕ) (x : BCC12),
        (∀ y, ReachableWithin bccAdj t x y → ψ₁ y = ψ₂ y) →
        (localStep bccAdj A0 A1)^[t] ψ₁ x = (localStep bccAdj A0 A1)^[t] ψ₂ x) ∧
      (∀ (k : ℚ) (δ₁ δ₂ src₁ src₂ : ℕ → FCC12 → ℚ) (T : ℕ) (x : FCC12),
        (∀ s y, ReachableWithin fccAdj T x y → δ₁ s y = δ₂ s y) →
        (∀ s y, ReachableWithin fccAdj T x y → src₁ s y = src₂ s y) →
        (∀ t ≤ T + 1, ufWeightedS1 (fccWeights k) k δ₁ t x = ufWeightedS1 (fccWeights k) k δ₂ t x) ∧
        (∀ t ≤ T + 2, waveWeightedU (fccWeights k) k src₁ t x = waveWeightedU (fccWeights k) k src₂ t x)) ∧
      (∀ (δ₁ δ₂ src₁ src₂ : ℕ → BCC12 → ℚ) (T : ℕ) (x : BCC12),
        (∀ s y, ReachableWithin bccAdj T x y → δ₁ s y = δ₂ s y) →
        (∀ s y, ReachableWithin bccAdj T x y → src₁ s y = src₂ s y) →
        (∀ t ≤ T + 1, ufWeightedS1 bccWeights26 (1 / 6 : ℚ) δ₁ t x =
          ufWeightedS1 bccWeights26 (1 / 6 : ℚ) δ₂ t x) ∧
        (∀ t ≤ T + 2, waveWeightedU bccWeights26 (1 / 6 : ℚ) src₁ t x =
          waveWeightedU bccWeights26 (1 / 6 : ℚ) src₂ t x))) ∧
    ((∀ {n : Type} [Fintype n] [DecidableEq n] (U Q : Matrix n n ℂ),
        Uᴴ * U = 1 → U * Q = Q * U →
        ∀ (t : ℕ) (ψ : n → ℂ), cInner (U ^ t *ᵥ ψ) (Q *ᵥ (U ^ t *ᵥ ψ)) = cInner ψ (Q *ᵥ ψ)) ∧
      (∀ (k μ θs θm : ℝ) (t : ℕ) (ψ : Fin 8 → ℂ),
        cInner (W_8d k μ θs θm ^ t *ᵥ ψ) (Hsin_8d k μ θs θm *ᵥ (W_8d k μ θs θm ^ t *ᵥ ψ)) =
          cInner ψ (Hsin_8d k μ θs θm *ᵥ ψ) ∧
        cInner (W_8d k μ θs θm ^ t *ᵥ ψ) ((Hsin_8d k μ θs θm ^ 2) *ᵥ (W_8d k μ θs θm ^ t *ᵥ ψ)) =
          cInner ψ ((Hsin_8d k μ θs θm ^ 2) *ᵥ ψ)) ∧
      ((∀ (a : Fin 8) (b : Fin 3), L_su3 a * T_su2 b = T_su2 b * L_su3 a) ∧
        (∀ (b : Fin 3), T_su2 b * Y_diag16 = Y_diag16 * T_su2 b) ∧
        (∀ (a : Fin 8), L_su3 a * Y_diag16 = Y_diag16 * L_su3 a) ∧
        (∀ (a : Fin 8), L_su3 a * T_su2_casimir = T_su2_casimir * L_su3 a) ∧
        (∀ (b : Fin 3), T_su2 b * L_su3_casimir = L_su3_casimir * T_su2 b) ∧
        (∀ (θ : ℝ) (t : ℕ) (ψ : Fin 16 → ℂ),
          (∀ a : Fin 8, cInner (U_su2_0 θ ^ t *ᵥ ψ) (L_su3 a *ᵥ (U_su2_0 θ ^ t *ᵥ ψ)) =
            cInner ψ (L_su3 a *ᵥ ψ)) ∧
          cInner (U_su2_0 θ ^ t *ᵥ ψ) (Y_diag16 *ᵥ (U_su2_0 θ ^ t *ᵥ ψ)) =
            cInner ψ (Y_diag16 *ᵥ ψ) ∧
          cInner (U_su2_0 θ ^ t *ᵥ ψ) (L_su3_casimir *ᵥ (U_su2_0 θ ^ t *ᵥ ψ)) =
            cInner ψ (L_su3_casimir *ᵥ ψ)) ∧
        (∀ (θ : ℝ) (t : ℕ) (ψ : Fin 16 → ℂ),
          (∀ b : Fin 3, cInner (U_su3_0 θ ^ t *ᵥ ψ) (T_su2 b *ᵥ (U_su3_0 θ ^ t *ᵥ ψ)) =
            cInner ψ (T_su2 b *ᵥ ψ)) ∧
          cInner (U_su3_0 θ ^ t *ᵥ ψ) (Y_diag16 *ᵥ (U_su3_0 θ ^ t *ᵥ ψ)) =
            cInner ψ (Y_diag16 *ᵥ ψ) ∧
          cInner (U_su3_0 θ ^ t *ᵥ ψ) (T_su2_casimir *ᵥ (U_su3_0 θ ^ t *ᵥ ψ)) =
            cInner ψ (T_su2_casimir *ᵥ ψ))) ∧
      ((∀ (k : Fin 8) (m : Fin 4),
          T64 ⟨k.val, by omega⟩ * T64 ⟨m.val + 9, by omega⟩ =
            T64 ⟨m.val + 9, by omega⟩ * T64 ⟨k.val, by omega⟩) ∧
        (∀ (k : Fin 8) (m : Fin 4) (t : ℕ) (ψ : Fin 2 × Fin 16 × Fin 2 → ℂ),
          cInner (U64 ⟨m.val + 9, by omega⟩ ^ t *ᵥ ψ)
              (T64 ⟨k.val, by omega⟩ *ᵥ (U64 ⟨m.val + 9, by omega⟩ ^ t *ᵥ ψ)) =
            cInner ψ (T64 ⟨k.val, by omega⟩ *ᵥ ψ) ∧
          cInner (U64 ⟨k.val, by omega⟩ ^ t *ᵥ ψ)
              (T64 ⟨m.val + 9, by omega⟩ *ᵥ (U64 ⟨k.val, by omega⟩ ^ t *ᵥ ψ)) =
            cInner ψ (T64 ⟨m.val + 9, by omega⟩ *ᵥ ψ)))) := by
  rcases CleanCrystal_S1_And_Walk_Strict_LightCone_LiebRobinson.{0, 0, 0, 0, 0, 0, 0, 0, 0} with
    ⟨_, _, _, _, ⟨_, hLC_fcc, _⟩, ⟨_, hLC_bcc_w, _, _⟩⟩
  rcases E8_Copy1_SU2L_Chiral_And_SU3C_Color_Algebras with
    ⟨_, _, _, hTY, _, _, _, _, hLT, hLY, _⟩
  refine ⟨⟨localStep_noSignalling, fun A0 A1 => localStep_noSignalling fccAdj A0 A1,
      fun A0 A1 => localStep_noSignalling bccAdj A0 A1, ?_, ?_⟩,
    ⟨fun U Q => unitary_noether_pow U Q, ?_, ⟨hLT, hTY, hLY, ?_, ?_, ?_, ?_⟩,
      ⟨T64_0_7_comm_9_12, ?_⟩⟩⟩
  · intro k δ₁ δ₂ src₁ src₂ T x hδ hsrc
    have hcone := hLC_fcc k (fun s y => δ₁ s y - δ₂ s y) (fun s y => src₁ s y - src₂ s y) T x
      (fun s y hy => sub_eq_zero.mpr (hδ s y hy)) (fun s y hy => sub_eq_zero.mpr (hsrc s y hy))
    refine ⟨fun t ht => ?_, fun t ht => ?_⟩
    · have h0 := hcone.1 t ht
      rw [ufWeightedS1_sub] at h0
      exact sub_eq_zero.mp h0
    · have h0 := hcone.2 t ht
      rw [waveWeightedU_sub] at h0
      exact sub_eq_zero.mp h0
  · intro δ₁ δ₂ src₁ src₂ T x hδ hsrc
    have hcone := hLC_bcc_w (1 / 6 : ℚ) (fun s y => δ₁ s y - δ₂ s y)
      (fun s y => src₁ s y - src₂ s y) T x
      (fun s y hy => sub_eq_zero.mpr (hδ s y hy)) (fun s y hy => sub_eq_zero.mpr (hsrc s y hy))
    refine ⟨fun t ht => ?_, fun t ht => ?_⟩
    · have h0 := hcone.1 t ht
      rw [ufWeightedS1_sub] at h0
      exact sub_eq_zero.mp h0
    · have h0 := hcone.2 t ht
      rw [waveWeightedU_sub] at h0
      exact sub_eq_zero.mp h0
  · intro k μ θs θm t ψ
    have hWu := (DwellFlip_8D_Unitarity_DiracKleinGordon_Dispersion_And_ChargeConjugation.2 k μ θs θm).1
    exact ⟨unitary_noether_pow _ _ hWu (W_8d_comm_Hsin_8d k μ θs θm) t ψ,
      unitary_noether_pow _ _ hWu (W_8d_comm_Hsin_8d_sq k μ θs θm) t ψ⟩
  · intro a
    simp only [T_su2_casimir, Matrix.mul_add, Matrix.add_mul]
    have hsq : ∀ b : Fin 3, L_su3 a * (T_su2 b * T_su2 b) = (T_su2 b * T_su2 b) * L_su3 a := by
      intro b
      calc L_su3 a * (T_su2 b * T_su2 b) = (L_su3 a * T_su2 b) * T_su2 b := (Matrix.mul_assoc _ _ _).symm
        _ = (T_su2 b * L_su3 a) * T_su2 b := by rw [hLT a b]
        _ = T_su2 b * (L_su3 a * T_su2 b) := Matrix.mul_assoc _ _ _
        _ = T_su2 b * (T_su2 b * L_su3 a) := by rw [hLT a b]
        _ = (T_su2 b * T_su2 b) * L_su3 a := (Matrix.mul_assoc _ _ _).symm
    rw [hsq 0, hsq 1, hsq 2]
  · intro b
    simp only [L_su3_casimir, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    calc T_su2 b * (L_su3 a * L_su3 a) = (T_su2 b * L_su3 a) * L_su3 a := (Matrix.mul_assoc _ _ _).symm
      _ = (L_su3 a * T_su2 b) * L_su3 a := by rw [← hLT a b]
      _ = L_su3 a * (T_su2 b * L_su3 a) := Matrix.mul_assoc _ _ _
      _ = L_su3 a * (L_su3 a * T_su2 b) := by rw [← hLT a b]
      _ = (L_su3 a * L_su3 a) * T_su2 b := (Matrix.mul_assoc _ _ _).symm
  · intro θ t ψ
    have hu := (copy1_involution_unitaries θ).1.2.2
    have hLcas : T_su2 0 * L_su3_casimir = L_su3_casimir * T_su2 0 := by
      simp only [L_su3_casimir, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      calc T_su2 0 * (L_su3 a * L_su3 a) = (T_su2 0 * L_su3 a) * L_su3 a := (Matrix.mul_assoc _ _ _).symm
        _ = (L_su3 a * T_su2 0) * L_su3 a := by rw [← hLT a 0]
        _ = L_su3 a * (T_su2 0 * L_su3 a) := Matrix.mul_assoc _ _ _
        _ = L_su3 a * (L_su3 a * T_su2 0) := by rw [← hLT a 0]
        _ = (L_su3 a * L_su3 a) * T_su2 0 := (Matrix.mul_assoc _ _ _).symm
    refine ⟨fun a => ?_, ?_, ?_⟩
    · exact unitary_noether_pow _ _ hu
        (copy1_poly_unitary_comm (T_su2 0) (L_su3 a) (hLT a 0).symm θ).2 t ψ
    · exact unitary_noether_pow _ _ hu
        (copy1_poly_unitary_comm (T_su2 0) Y_diag16 (hTY 0) θ).2 t ψ
    · exact unitary_noether_pow _ _ hu
        (copy1_poly_unitary_comm (T_su2 0) L_su3_casimir hLcas θ).2 t ψ
  · intro θ t ψ
    have hu := (copy1_involution_unitaries θ).2.2.2
    have hTcas : L_su3 0 * T_su2_casimir = T_su2_casimir * L_su3 0 := by
      simp only [T_su2_casimir, Matrix.mul_add, Matrix.add_mul]
      have hsq : ∀ b : Fin 3, L_su3 0 * (T_su2 b * T_su2 b) = (T_su2 b * T_su2 b) * L_su3 0 := by
        intro b
        calc L_su3 0 * (T_su2 b * T_su2 b) = (L_su3 0 * T_su2 b) * T_su2 b := (Matrix.mul_assoc _ _ _).symm
          _ = (T_su2 b * L_su3 0) * T_su2 b := by rw [hLT 0 b]
          _ = T_su2 b * (L_su3 0 * T_su2 b) := Matrix.mul_assoc _ _ _
          _ = T_su2 b * (T_su2 b * L_su3 0) := by rw [hLT 0 b]
          _ = (T_su2 b * T_su2 b) * L_su3 0 := (Matrix.mul_assoc _ _ _).symm
      rw [hsq 0, hsq 1, hsq 2]
    refine ⟨fun b => ?_, ?_, ?_⟩
    · exact unitary_noether_pow _ _ hu
        (copy1_poly_unitary_comm (L_su3 0) (T_su2 b) (hLT 0 b) θ).2 t ψ
    · exact unitary_noether_pow _ _ hu
        (copy1_poly_unitary_comm (L_su3 0) Y_diag16 (hLY 0) θ).2 t ψ
    · exact unitary_noether_pow _ _ hu
        (copy1_poly_unitary_comm (L_su3 0) T_su2_casimir hTcas θ).2 t ψ
  · intro k m t ψ
    have hcomm : T64 ⟨k.val, by omega⟩ * T64 ⟨m.val + 9, by omega⟩ =
        T64 ⟨m.val + 9, by omega⟩ * T64 ⟨k.val, by omega⟩ := T64_0_7_comm_9_12 k m
    have hUmT : U64 ⟨m.val + 9, by omega⟩ * T64 ⟨k.val, by omega⟩ =
        T64 ⟨k.val, by omega⟩ * U64 ⟨m.val + 9, by omega⟩ := by
      unfold U64
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
        Matrix.one_mul, Matrix.mul_one, hcomm]
    have hUkT : U64 ⟨k.val, by omega⟩ * T64 ⟨m.val + 9, by omega⟩ =
        T64 ⟨m.val + 9, by omega⟩ * U64 ⟨k.val, by omega⟩ := by
      unfold U64
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
        Matrix.one_mul, Matrix.mul_one, hcomm]
    exact ⟨unitary_noether_pow _ _ (U64_unitary ⟨m.val + 9, by omega⟩) hUmT t ψ,
      unitary_noether_pow _ _ (U64_unitary ⟨k.val, by omega⟩) hUkT t ψ⟩

/-! ## Axiom check on headline theorems -/

#print axioms CleanCrystal_NoCloning_Superposition_SorkinI3_And_Reversibility
#print axioms CleanCrystal_NoSignalling_And_UnitaryNoether_Conservation

end Reached.QuantumFoundations
