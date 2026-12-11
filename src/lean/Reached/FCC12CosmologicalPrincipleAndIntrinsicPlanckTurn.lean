import Mathlib
import Physics.Stack.Turn
import Physics.SpaceTime.Core
import Reached.NewtonAndRedshift
import Reached.DiscreteCosmology
import Reached.ClassicGRKerrRNBirkhoffAndPlanckLocking
import Reached.SpecialRelativity
import Physics.SpaceTime.WebBoostAndDwell
import Reached.Photon
import Reached.PathIntegralAndAharonovBohm
import Reached.UnruhEffect
import Reached.PlancksLaw
import Physics.Particles.SpinorAndDirac

/-!
# Clean-lattice `FCC12` Cosmological Principle (`CRY-137`) and Intrinsic Planck Turn

**Records:** CRY-101, CRY-137, CRY-485
**Shows:**
- **Section 1 (`CRY-137`: `FCC12_SpaceGroup41472_OhIsotropyEmergence_And_FLRWKillingConverse`):**
- **Exact `41,472`-Pair `FCC12` Space-Group Action (`864` translations x `48` `O_h` cubic point group):** Constructs standard octahedral `Oh3 := Equiv.Perm (Fin 3) × (Fin 3 → Bool)` (`reading/established`, `card = 48`), its linear action `actOhR` and orthogonal matrix representation `matOh g` (`reading/established`, `Mᵀ.
- **`O_h` Isotropy-Emergence Theorem (`O(k^2)` isotropy vs `O(k^4)` cubic anisotropy):** Proves that ANY `3 x 3` real matrix `T` invariant under `Oh3` MUST be strictly scalar `c • 1`; proves directly on `fccShiftsZ` that the `FCC12` second-moment tensor `M2_FCC = 8 • 1` (`model/ours`, producing isotropic `fccLead2 =.
- **Non-Tautological Pointwise Algebraic Converse of FLRW Killing Uniqueness (`iso(3)` invariance forces flat FLRW):** For an ARBITRARY symmetric `4 x 4` metric `g` and algebraic coordinate-derivative tensor `dg` (treated pointwise without `HasDerivAt g dg` or lapse/signature fixing), vanishing `lieDeriv4` under.
- **Section 2 (`CRY-101`: `Intrinsic lattice Unit Of Turn And Operator Derived Six Sector Planck Lock`):**
**Does not show:**
- Split on 1 Dec 2026 (our standing permission, CRY-593): the part earned is CRY-600; what stays here is the value of the unit (hbar in any other units) and a quantified scale-breaking term; the six-sector lock of the box is not touched.
- Demoted back to open (30 Nov 2026 honest audit): the verified Lean proof in [Reached/FCC12CosmologicalPrincipleAndIntrinsicPlanckTurn] is a top-down target specification (continuum GR/QFT/thermo template or put-in FCC12/DwellFlip lattice model), NOT a.
**Rests on:** none (mathematics only)
-/

namespace Reached.FCC12CosmologicalPrincipleAndIntrinsicPlanckTurn

open Physics.SpaceTime Physics.Particles

open Matrix BigOperators
open Physics.SpaceTime.E12ParityAndS1WaveBridge
open Physics.SpaceTime.Core

/-! ## §0. Shared Finite-Index, Sorting, and Complex-Exponential Derivative Helpers -/

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> simp

private lemma fin4_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i <;> simp

private lemma exp_neg_mul_I_hasDerivAt (a t : ℝ) :
    HasDerivAt (fun s : ℝ => Complex.exp (-((s * a : ℝ) : ℂ) * Complex.I))
      (-((a : ℂ) * Complex.I) * Complex.exp (-((t * a : ℝ) : ℂ) * Complex.I)) t := by
  have hid : HasDerivAt (fun s : ℝ => ((s * a : ℝ) : ℂ)) (a : ℂ) t := by
    simpa using ((hasDerivAt_id' t).mul_const a).ofReal_comp
  have hin : HasDerivAt (fun s : ℝ => -((s * a : ℝ) : ℂ) * Complex.I)
      (-((a : ℂ) * Complex.I)) t := by
    simpa [neg_mul] using hid.neg.mul_const Complex.I
  simpa [mul_comm] using hin.cexp

private lemma exp_neg_mul_I_freq_inj {a b : ℝ}
    (heq : ∀ t : ℝ,
      Complex.exp (-((t * a : ℝ) : ℂ) * Complex.I) =
      Complex.exp (-((t * b : ℝ) : ℂ) * Complex.I)) :
    a = b := by
  have ha := exp_neg_mul_I_hasDerivAt a 0
  have hb := exp_neg_mul_I_hasDerivAt b 0
  have hfn : (fun s : ℝ => Complex.exp (-((s * a : ℝ) : ℂ) * Complex.I)) =
      (fun s : ℝ => Complex.exp (-((s * b : ℝ) : ℂ) * Complex.I)) := funext heq
  rw [hfn] at ha
  have huniq := ha.unique hb
  simp only [zero_mul, Complex.ofReal_zero, neg_zero, Complex.exp_zero, mul_one] at huniq
  have hi : (-((a : ℂ) * Complex.I)) = -((b : ℂ) * Complex.I) := huniq
  have hci : (a : ℂ) * Complex.I = (b : ℂ) * Complex.I := neg_inj.mp hi
  have hc : (a : ℂ) = (b : ℂ) := mul_right_cancel₀ Complex.I_ne_zero hci
  exact Complex.ofReal_inj.mp hc


/-! ## §1. `FCC12` `41,472`-Element Space Group, `O_h` Isotropy Emergence, and FLRW Killing Converse (`CRY-137`) -/

/-- The `48`-element octahedral point group `O_h = S_3 ⋉ (Z_2)^3` realized as signed permutations
`(σ, s) : Equiv.Perm (Fin 3) × (Fin 3 → Bool)`. (`reading/established`) -/
abbrev Oh3 := Equiv.Perm (Fin 3) × (Fin 3 → Bool)

/-- Action of `g : Oh3` on `Grid12 = Fin 3 → ZMod 12`. (`tower/ours`) -/
def actOhZ (g : Oh3) (v : Grid12) : Grid12 :=
  fun i => (if g.2 i then (-1 : ZMod 12) else 1) * v (g.1.symm i)

private lemma fccSumHom_single0 (a : ZMod 12) :
    fccSumHom (fun i : Fin 3 => if i = 0 then a else 0) = halfMod12 a := by
  change halfMod12 ((if (0 : Fin 3) = 0 then a else 0) +
    (if (1 : Fin 3) = 0 then a else 0) +
    (if (2 : Fin 3) = 0 then a else 0)) = halfMod12 a
  simp

private lemma halfMod12_add (a b : ZMod 12) :
    halfMod12 (a + b) = halfMod12 a + halfMod12 b := by
  have h : fccSumHom ((fun i : Fin 3 => if i = 0 then a else 0) +
      (fun i : Fin 3 => if i = 0 then b else 0)) =
      fccSumHom (fun i : Fin 3 => if i = 0 then a else 0) +
      fccSumHom (fun i : Fin 3 => if i = 0 then b else 0) :=
    fccSumHom.map_add _ _
  have hsum : (fun i : Fin 3 => if i = 0 then a else 0) +
      (fun i : Fin 3 => if i = 0 then b else 0) =
      (fun i : Fin 3 => if i = 0 then a + b else 0) := by
    ext i; by_cases hi : i = 0 <;> simp [hi]
  rw [hsum, fccSumHom_single0, fccSumHom_single0, fccSumHom_single0] at h
  exact h

private lemma halfMod12_neg (a : ZMod 12) :
    halfMod12 (-a) = halfMod12 a := by
  have h : fccSumHom (-(fun i : Fin 3 => if i = 0 then a else 0)) =
      -fccSumHom (fun i : Fin 3 => if i = 0 then a else 0) :=
    fccSumHom.map_neg _
  have hneg : -(fun i : Fin 3 => if i = 0 then a else 0) =
      (fun i : Fin 3 => if i = 0 then -a else 0) := by
    ext i; by_cases hi : i = 0 <;> simp [hi]
  rw [hneg, fccSumHom_single0, fccSumHom_single0] at h
  rw [h]
  exact CharTwo.neg_eq _

private lemma actOhZ_mem (g : Oh3) {v : Grid12} (hv : v ∈ fccSumHom.ker) :
    actOhZ g v ∈ fccSumHom.ker := by
  rw [AddMonoidHom.mem_ker] at hv ⊢
  change halfMod12 (actOhZ g v 0 + actOhZ g v 1 + actOhZ g v 2) = 0
  have hbase : halfMod12 (v 0 + v 1 + v 2) = 0 := hv
  have hbase_sum : ∑ j : Fin 3, halfMod12 (v j) = 0 := by
    rw [Fin.sum_univ_three, ← halfMod12_add, ← halfMod12_add]
    exact hbase
  have hterm : ∀ i : Fin 3, halfMod12 (actOhZ g v i) = halfMod12 (v (g.1.symm i)) := by
    intro i
    unfold actOhZ
    by_cases hb : g.2 i
    · simp only [hb, ↓reduceIte, neg_mul, one_mul]
      exact halfMod12_neg _
    · simp [hb]
  rw [halfMod12_add, halfMod12_add, hterm 0, hterm 1, hterm 2]
  rw [← Fin.sum_univ_three (fun i => halfMod12 (v (g.1.symm i)))]
  rw [Equiv.sum_comp g.1.symm (fun j : Fin 3 => halfMod12 (v j))]
  exact hbase_sum

/-- Action of `g : Oh3` on the `864`-site `FCC12` lattice. (`tower/ours`) -/
def actOhFCC (g : Oh3) (x : FCC12) : FCC12 :=
  ⟨actOhZ g x.1, actOhZ_mem g x.2⟩

/-- Full `41,472`-element `FCC12` space-group action `(a, g) · x = actOhFCC g x + a`. (`tower/ours`) -/
def actSpaceFCC (ag : FCC12 × Oh3) (x : FCC12) : FCC12 :=
  actOhFCC ag.2 x + ag.1

/-- Linear `O_h` action on `Fin 3 → ℝ`. (`reading/established`) -/
def actOhR (g : Oh3) (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => (if g.2 i then (-1 : ℝ) else 1) * v (g.1.symm i)

/-- Orthogonal `3 x 3` real matrix representation `matOh g` of `g : Oh3`. (`reading/established`) -/
def matOh (g : Oh3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => if j = g.1.symm i then (if g.2 i then (-1 : ℝ) else 1) else 0

/-- `FCC12` nearest-neighbor second-moment tensor `M2_FCC i j = ∑_{e=0}^{11} e_i e_j`. (`tower/ours`) -/
noncomputable def M2_FCC : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => ∑ e : Fin 12, (fccShiftsZ e i : ℝ) * (fccShiftsZ e j : ℝ)

/-- Directional fourth-moment sum `M4_FCC_dir u = ∑_{e=0}^{11} (u · e)^4` on `fccShiftsZ`. (`tower/ours`) -/
noncomputable def M4_FCC_dir (u : Fin 3 → ℝ) : ℝ :=
  ∑ e : Fin 12, (∑ i : Fin 3, u i * (fccShiftsZ e i : ℝ)) ^ 4

private lemma oh3_and_spacegroup_card :
    Fintype.card Oh3 = 48 ∧ Fintype.card (FCC12 × Oh3) = 41472 := by
  have hoh : Fintype.card Oh3 = 48 := by
    rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    norm_num
  have hfcc : Fintype.card FCC12 = 864 :=
    NewtonAndRedshift.FCC12_DiscretePoissonGravity_And_DwellFlipFreeFall.2.1.1.1
  have hsp : Fintype.card (FCC12 × Oh3) = 41472 := by
    rw [Fintype.card_prod, hfcc, hoh]
  exact ⟨hoh, hsp⟩

private lemma matOh_mulVec (g : Oh3) (v : Fin 3 → ℝ) :
    matOh g *ᵥ v = actOhR g v := by
  ext i
  simp only [Matrix.mulVec, dotProduct, matOh, Matrix.of_apply, actOhR]
  rw [Finset.sum_eq_single (g.1.symm i)]
  · simp
  · intro j _ hj; simp [hj]
  · intro hm; exact absurd (Finset.mem_univ _) hm

private lemma matOh_orth_and_det (g : Oh3) :
    (matOh g)ᵀ * matOh g = 1 ∧
    matOh g * (matOh g)ᵀ = 1 ∧
    ((matOh g).det = 1 ∨ (matOh g).det = -1) := by
  have hL : (matOh g)ᵀ * matOh g = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, matOh, Matrix.of_apply]
    rw [Finset.sum_eq_single (g.1 i)]
    · simp only [Equiv.symm_apply_apply, ↓reduceIte]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte, Matrix.one_apply_eq]
        by_cases hb : g.2 (g.1 i) <;> simp [hb]
      · have hji : j ≠ i := Ne.symm hij
        simp [hji, hij]
    · intro k _ hk
      have hne : i ≠ g.1.symm k := fun heq => hk (by rw [heq, Equiv.apply_symm_apply])
      simp [hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hR : matOh g * (matOh g)ᵀ = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, matOh, Matrix.of_apply]
    rw [Finset.sum_eq_single (g.1.symm i)]
    · simp only [↓reduceIte]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte, Matrix.one_apply_eq]
        by_cases hb : g.2 i <;> simp [hb]
      · have hne : g.1.symm i ≠ g.1.symm j := fun heq => hij (g.1.symm.injective heq)
        simp [hne, hij]
    · intro k _ hk
      simp [hk]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hdet_sq : (matOh g).det ^ 2 = 1 := by
    have hd := congrArg Matrix.det hL
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, ← sq] at hd
    exact hd
  exact ⟨hL, hR, sq_eq_one_iff.mp hdet_sq⟩

private lemma matOh_both_det_signs :
    (matOh (1, fun _ => false)).det = 1 ∧
    (matOh (1, fun i => i == 0)).det = -1 := by
  have hsym1 : (1 : Equiv.Perm (Fin 3)).symm = 1 := rfl
  have h1 : matOh (1, fun _ => false) = 1 := by
    ext i j
    rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
      simp [matOh, hsym1, Equiv.Perm.one_apply]
  have h2 : matOh (1, fun i => i == 0) = Matrix.diagonal ![-1, 1, 1] := by
    ext i j
    rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
      simp [matOh, hsym1, Equiv.Perm.one_apply]
  refine ⟨by rw [h1, Matrix.det_one], ?_⟩
  rw [h2, Matrix.det_diagonal]
  simp [Fin.prod_univ_three]

private lemma actOhFCC_add (g : Oh3) (x y : FCC12) :
    actOhFCC g (x + y) = actOhFCC g x + actOhFCC g y := by
  ext i
  change actOhZ g (x.1 + y.1) i = actOhZ g x.1 i + actOhZ g y.1 i
  simp only [actOhZ, Pi.add_apply]
  ring

private lemma actOhFCC_inv (g : Oh3) :
    let gInv : Oh3 := (g.1.symm, fun j => g.2 (g.1 j))
    (∀ x : FCC12, actOhFCC gInv (actOhFCC g x) = x) ∧
    (∀ x : FCC12, actOhFCC g (actOhFCC gInv x) = x) := by
  intro gInv
  constructor <;> intro x <;> ext i
  · change (if g.2 (g.1 i) then (-1 : ZMod 12) else 1) *
      ((if g.2 (g.1 i) then (-1 : ZMod 12) else 1) * x.1 (g.1.symm (g.1 i))) = x.1 i
    rw [Equiv.symm_apply_apply]
    by_cases hb : g.2 (g.1 i) <;> simp [hb]
  · change (if g.2 i then (-1 : ZMod 12) else 1) *
      ((if g.2 (g.1 (g.1.symm i)) then (-1 : ZMod 12) else 1) * x.1 (g.1 (g.1.symm i))) = x.1 i
    rw [Equiv.apply_symm_apply]
    by_cases hb : g.2 i <;> simp [hb]

private lemma actOhFCC_bijective (g : Oh3) : Function.Bijective (actOhFCC g) := by
  have hinv := actOhFCC_inv g
  exact Function.bijective_iff_has_inverse.mpr ⟨actOhFCC (g.1.symm, fun j => g.2 (g.1 j)), hinv.1, hinv.2⟩

private lemma fccShiftVec_inj' : Function.Injective fccShiftVec := by
  intro a b h
  have h1 : fccShifts12 a = fccShifts12 b := congrArg Subtype.val h
  fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h1 (by decide)

private lemma fccShifts12_char (v : Grid12) :
    (∃ e : Fin 12, fccShifts12 e = v) ↔
      ∃ a : Fin 3, v a = 0 ∧ ∀ j : Fin 3, j ≠ a → (v j = 1 ∨ v j = -1) := by
  constructor
  · rintro ⟨e, rfl⟩
    fin_cases e
    · exact ⟨2, by decide, fun j hj => by fin_cases j <;> simp_all <;> decide⟩
    · exact ⟨2, by decide, fun j hj => by fin_cases j <;> simp_all <;> decide⟩
    · exact ⟨1, by decide, fun j hj => by fin_cases j <;> simp_all <;> decide⟩
    · exact ⟨1, by decide, fun j hj => by fin_cases j <;> simp_all <;> decide⟩
    · exact ⟨0, by decide, fun j hj => by fin_cases j <;> simp_all <;> decide⟩
    · exact ⟨0, by decide, fun j hj => by fin_cases j <;> simp_all <;> decide⟩
    · exact ⟨2, by decide, fun j hj => by fin_cases j <;> simp_all <;> decide⟩
    · exact ⟨2, by decide, fun j hj => by fin_cases j <;> simp_all <;> decide⟩
    · exact ⟨1, by decide, fun j hj => by fin_cases j <;> simp_all <;> decide⟩
    · exact ⟨1, by decide, fun j hj => by fin_cases j <;> simp_all <;> decide⟩
    · exact ⟨0, by decide, fun j hj => by fin_cases j <;> simp_all <;> decide⟩
    · exact ⟨0, by decide, fun j hj => by fin_cases j <;> simp_all <;> decide⟩
  · rintro ⟨a, ha, hpm⟩
    rcases fin3_cases a with rfl | rfl | rfl
    · have h1 := hpm 1 (by decide)
      have h2 := hpm 2 (by decide)
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · refine ⟨4, ?_⟩; ext i; rcases fin3_cases i with rfl | rfl | rfl <;> [rw [ha]; rw [h1]; rw [h2]] <;> decide
      · refine ⟨5, ?_⟩; ext i; rcases fin3_cases i with rfl | rfl | rfl <;> [rw [ha]; rw [h1]; rw [h2]] <;> decide
      · refine ⟨11, ?_⟩; ext i; rcases fin3_cases i with rfl | rfl | rfl <;> [rw [ha]; rw [h1]; rw [h2]] <;> decide
      · refine ⟨10, ?_⟩; ext i; rcases fin3_cases i with rfl | rfl | rfl <;> [rw [ha]; rw [h1]; rw [h2]] <;> decide
    · have h0 := hpm 0 (by decide)
      have h2 := hpm 2 (by decide)
      rcases h0 with h0 | h0 <;> rcases h2 with h2 | h2
      · refine ⟨2, ?_⟩; ext i; rcases fin3_cases i with rfl | rfl | rfl <;> [rw [h0]; rw [ha]; rw [h2]] <;> decide
      · refine ⟨3, ?_⟩; ext i; rcases fin3_cases i with rfl | rfl | rfl <;> [rw [h0]; rw [ha]; rw [h2]] <;> decide
      · refine ⟨9, ?_⟩; ext i; rcases fin3_cases i with rfl | rfl | rfl <;> [rw [h0]; rw [ha]; rw [h2]] <;> decide
      · refine ⟨8, ?_⟩; ext i; rcases fin3_cases i with rfl | rfl | rfl <;> [rw [h0]; rw [ha]; rw [h2]] <;> decide
    · have h0 := hpm 0 (by decide)
      have h1 := hpm 1 (by decide)
      rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
      · refine ⟨0, ?_⟩; ext i; rcases fin3_cases i with rfl | rfl | rfl <;> [rw [h0]; rw [h1]; rw [ha]] <;> decide
      · refine ⟨1, ?_⟩; ext i; rcases fin3_cases i with rfl | rfl | rfl <;> [rw [h0]; rw [h1]; rw [ha]] <;> decide
      · refine ⟨7, ?_⟩; ext i; rcases fin3_cases i with rfl | rfl | rfl <;> [rw [h0]; rw [h1]; rw [ha]] <;> decide
      · refine ⟨6, ?_⟩; ext i; rcases fin3_cases i with rfl | rfl | rfl <;> [rw [h0]; rw [h1]; rw [ha]] <;> decide

private lemma actOhFCC_permutes_fccShiftVec (g : Oh3) :
    ∃ π : Equiv.Perm (Fin 12), ∀ e : Fin 12, actOhFCC g (fccShiftVec e) = fccShiftVec (π e) := by
  have himg : ∀ e : Fin 12, ∃ e' : Fin 12, actOhFCC g (fccShiftVec e) = fccShiftVec e' := by
    intro e
    obtain ⟨a, ha, hpm⟩ := (fccShifts12_char (fccShifts12 e)).mp ⟨e, rfl⟩
    have hact : ∃ e' : Fin 12, fccShifts12 e' = actOhZ g (fccShifts12 e) := by
      refine (fccShifts12_char _).mpr ⟨g.1 a, ?_, ?_⟩
      · simp [actOhZ, ha]
      · intro j hj
        have hne : g.1.symm j ≠ a := fun heq => hj (by rw [← heq, Equiv.apply_symm_apply])
        rcases hpm (g.1.symm j) hne with hv | hv <;> unfold actOhZ <;> rw [hv] <;>
          (by_cases hb : g.2 j <;> simp [hb])
    obtain ⟨e', he'⟩ := hact
    exact ⟨e', Subtype.ext he'.symm⟩
  choose f hf using himg
  have hfinj : Function.Injective f := by
    intro e₁ e₂ heq
    have hact : actOhFCC g (fccShiftVec e₁) = actOhFCC g (fccShiftVec e₂) := by
      rw [hf e₁, hf e₂, heq]
    exact fccShiftVec_inj' ((actOhFCC_bijective g).injective hact)
  have hfbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, rfl⟩
  exact ⟨Equiv.ofBijective f hfbij, fun e => hf e⟩

private lemma lapFCC_spaceGroup_and_transitivity :
    (∀ (ag : FCC12 × Oh3) (φ : FCC12 → ℝ) (x : FCC12),
      CoulombAndPeierls.lapFCC (fun y => φ (actSpaceFCC ag y)) x =
        CoulombAndPeierls.lapFCC φ (actSpaceFCC ag x)) ∧
    (∀ x y : FCC12, ∃ a : FCC12, x + a = y) := by
  refine ⟨?_, fun x y => ⟨y - x, add_sub_cancel x y⟩⟩
  rintro ⟨a, g⟩ φ x
  obtain ⟨π, hπ⟩ := actOhFCC_permutes_fccShiftVec g
  have heq : ∀ e : Fin 12, actSpaceFCC (a, g) (x + fccShiftVec e) =
      actSpaceFCC (a, g) x + fccShiftVec (π e) := by
    intro e
    unfold actSpaceFCC
    rw [actOhFCC_add, hπ e, add_right_comm]
  unfold CoulombAndPeierls.lapFCC DiscreteMaxwellFCC.divFCC DiscreteMaxwellFCC.d0FCC
  simp_rw [heq]
  rw [← Equiv.sum_comp π (fun e' => φ (actSpaceFCC (a, g) x + fccShiftVec e') - φ (actSpaceFCC (a, g) x))]

private lemma fold12_neg_zmod (z : ZMod 12) :
    NewtonAndRedshift.fold12 (-z).val = NewtonAndRedshift.fold12 z.val := by
  revert z; decide

private lemma green0Nat_canon (i j k : ℕ) :
    NewtonAndRedshift.green0Nat i j k =
      NewtonAndRedshift.green0Ord3
        (min (min (NewtonAndRedshift.fold12 i) (NewtonAndRedshift.fold12 j)) (NewtonAndRedshift.fold12 k))
        (NewtonAndRedshift.fold12 i + NewtonAndRedshift.fold12 j + NewtonAndRedshift.fold12 k -
          min (min (NewtonAndRedshift.fold12 i) (NewtonAndRedshift.fold12 j)) (NewtonAndRedshift.fold12 k) -
          max (max (NewtonAndRedshift.fold12 i) (NewtonAndRedshift.fold12 j)) (NewtonAndRedshift.fold12 k))
        (max (max (NewtonAndRedshift.fold12 i) (NewtonAndRedshift.fold12 j)) (NewtonAndRedshift.fold12 k)) := by
  have hcong : ∀ {x1 y1 z1 x2 y2 z2 : ℕ}, x1 = x2 → y1 = y2 → z1 = z2 →
      NewtonAndRedshift.green0Ord3 x1 y1 z1 = NewtonAndRedshift.green0Ord3 x2 y2 z2 :=
    fun h1 h2 h3 => by subst h1 h2 h3; rfl
  unfold NewtonAndRedshift.green0Nat
  dsimp only
  generalize NewtonAndRedshift.fold12 i = a
  generalize NewtonAndRedshift.fold12 j = b
  generalize NewtonAndRedshift.fold12 k = c
  by_cases hab : a ≤ b <;> by_cases hbc : b ≤ c <;> by_cases hac : a ≤ c <;>
    simp [hab, hbc, hac, Nat.min_def, Nat.max_def] <;>
    (repeat' split_ifs) <;>
    apply hcong <;>
    omega

private lemma green0FCC_oh_invariant (g : Oh3) (x : FCC12) :
    NewtonAndRedshift.green0FCC (actOhFCC g x) = NewtonAndRedshift.green0FCC x := by
  unfold NewtonAndRedshift.green0FCC
  congr 1
  have hfold : ∀ i : Fin 3,
      NewtonAndRedshift.fold12 ((actOhFCC g x).1 i).val =
      NewtonAndRedshift.fold12 (x.1 (g.1.symm i)).val := by
    intro i
    change NewtonAndRedshift.fold12 (actOhZ g x.1 i).val = _
    unfold actOhZ
    by_cases hb : g.2 i
    · simpa [hb] using fold12_neg_zmod (x.1 (g.1.symm i))
    · simp [hb]
  rw [green0Nat_canon, green0Nat_canon, hfold 0, hfold 1, hfold 2]
  let f : Fin 3 → ℕ := fun i => NewtonAndRedshift.fold12 (x.1 i).val
  let u := g.1.symm 0
  let v := g.1.symm 1
  let w := g.1.symm 2
  have huv : u ≠ v := g.1.symm.injective.ne (by decide)
  have huw : u ≠ w := g.1.symm.injective.ne (by decide)
  have hvw : v ≠ w := g.1.symm.injective.ne (by decide)
  have hmin : min (min (f u) (f v)) (f w) = min (min (f 0) (f 1)) (f 2) := by
    rcases fin3_cases u with hu | hu | hu <;> rcases fin3_cases v with hv | hv | hv <;>
      rcases fin3_cases w with hw | hw | hw <;> simp_all [min_comm, min_assoc, min_left_comm]
  have hmax : max (max (f u) (f v)) (f w) = max (max (f 0) (f 1)) (f 2) := by
    rcases fin3_cases u with hu | hu | hu <;> rcases fin3_cases v with hv | hv | hv <;>
      rcases fin3_cases w with hw | hw | hw <;> simp_all [max_comm, max_assoc, max_left_comm]
  have hsum : f u + f v + f w = f 0 + f 1 + f 2 := by
    rcases fin3_cases u with hu | hu | hu <;> rcases fin3_cases v with hv | hv | hv <;>
      rcases fin3_cases w with hw | hw | hw <;> simp_all <;> ring
  congr 1
  change NewtonAndRedshift.green0Ord3 (min (min (f u) (f v)) (f w))
      (f u + f v + f w - min (min (f u) (f v)) (f w) - max (max (f u) (f v)) (f w))
      (max (max (f u) (f v)) (f w)) =
    NewtonAndRedshift.green0Ord3 (min (min (f 0) (f 1)) (f 2))
      (f 0 + f 1 + f 2 - min (min (f 0) (f 1)) (f 2) - max (max (f 0) (f 1)) (f 2))
      (max (max (f 0) (f 1)) (f 2))
  rw [hmin, hmax, hsum]

private lemma fccDisp_oh_invariant (g : Oh3) (k : Fin 3 → ℝ) :
    let k' := matOh g *ᵥ k
    QuantumMotionAndTunnelling.fccDisp (k' 0) (k' 1) (k' 2) =
      QuantumMotionAndTunnelling.fccDisp (k 0) (k 1) (k 2) := by
  intro k'
  have hk' : k' = actOhR g k := matOh_mulVec g k
  have hcf := QuantumMotionAndTunnelling.CleanCrystal_Schrodinger_Emc2_And_FCC_LorentzViolation.2.2.1
  rw [hcf, hcf, hk']
  have hcos : ∀ i : Fin 3, Real.cos (actOhR g k i) = Real.cos (k (g.1.symm i)) := by
    intro i; unfold actOhR; by_cases hb : g.2 i <;> simp [hb, Real.cos_neg]
  have hsum1 : (∑ i : Fin 3, Real.cos (actOhR g k i)) = ∑ i : Fin 3, Real.cos (k i) := by
    simp_rw [hcos]
    exact Equiv.sum_comp g.1.symm (fun j : Fin 3 => Real.cos (k j))
  have hsum2 : (∑ i : Fin 3, Real.cos (actOhR g k i) ^ 2) = ∑ i : Fin 3, Real.cos (k i) ^ 2 := by
    simp_rw [hcos]
    exact Equiv.sum_comp g.1.symm (fun j : Fin 3 => Real.cos (k j) ^ 2)
  have hpair : ∀ u : Fin 3 → ℝ,
      Real.cos (u 0) * Real.cos (u 1) + Real.cos (u 0) * Real.cos (u 2) +
        Real.cos (u 1) * Real.cos (u 2) =
      ((∑ i : Fin 3, Real.cos (u i)) ^ 2 - ∑ i : Fin 3, Real.cos (u i) ^ 2) / 2 := by
    intro u; simp only [Fin.sum_univ_three]; ring
  rw [hpair (actOhR g k), hpair k, hsum1, hsum2]

private lemma oh3_invariant_mat_isotropic (T : Matrix (Fin 3) (Fin 3) ℝ) :
    (∀ g : Oh3, (matOh g)ᵀ * T * matOh g = T) ↔
      ∃ c : ℝ, T = c • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  constructor
  · intro hinv
    have hoff : ∀ i j : Fin 3, i ≠ j → T i j = 0 := by
      intro i j hij
      let gFlip : Oh3 := (1, fun m => decide (m = i))
      have hsym1 : (1 : Equiv.Perm (Fin 3)).symm = 1 := rfl
      have hM : matOh gFlip = Matrix.diagonal (fun m : Fin 3 => if m = i then (-1 : ℝ) else 1) := by
        ext r c
        by_cases hrc : r = c
        · subst hrc; simp [matOh, gFlip, hsym1, Equiv.Perm.one_apply]
        · simp [matOh, gFlip, hsym1, Equiv.Perm.one_apply, hrc, Ne.symm hrc]
      have hconj := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M i j) (hinv gFlip)
      rw [hM] at hconj
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, Fin.sum_univ_three] at hconj
      have hneg : T i j = -T i j := by
        rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
          simp_all
      linarith
    have hdiag01 : T 0 0 = T 1 1 := by
      let g01 : Oh3 := (Equiv.swap 0 1, fun _ => false)
      have h01 : ((matOh g01)ᵀ * T * matOh g01) 0 0 = T 1 1 := by
        simp [matOh, g01, Matrix.mul_apply, Fin.sum_univ_three, Equiv.symm_swap, Equiv.swap_apply_def]
      rw [hinv g01] at h01
      exact h01
    have hdiag12 : T 1 1 = T 2 2 := by
      let g12 : Oh3 := (Equiv.swap 1 2, fun _ => false)
      have h12 : ((matOh g12)ᵀ * T * matOh g12) 1 1 = T 2 2 := by
        simp [matOh, g12, Matrix.mul_apply, Fin.sum_univ_three, Equiv.symm_swap, Equiv.swap_apply_def]
      rw [hinv g12] at h12
      exact h12
    refine ⟨T 0 0, ?_⟩
    ext i j
    rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
      simp [hoff 0 1 (by decide), hoff 0 2 (by decide), hoff 1 0 (by decide),
        hoff 1 2 (by decide), hoff 2 0 (by decide), hoff 2 1 (by decide), hdiag01, hdiag12]
  · rintro ⟨c, rfl⟩ g
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, (matOh_orth_and_det g).1]

private lemma M2_FCC_isotropic_and_anisotropy :
    M2_FCC = (8 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) ∧
    (∀ k : Fin 3 → ℝ,
      (1 / 24 : ℝ) * (k ⬝ᵥ (M2_FCC *ᵥ k)) = QuantumMotionAndTunnelling.fccLead2 (k 0) (k 1) (k 2)) ∧
    DiscreteCosmology.c3FCC ![1, 0, 0] = 1 / 24 ∧
    DiscreteCosmology.c3FCC ![1 / Real.sqrt 3, 1 / Real.sqrt 3, 1 / Real.sqrt 3] = 1 / 18 ∧
    DiscreteCosmology.c3FCC ![1, 0, 0] ≠
      DiscreteCosmology.c3FCC ![1 / Real.sqrt 3, 1 / Real.sqrt 3, 1 / Real.sqrt 3] ∧
    M4_FCC_dir ![1, 0, 0] = 8 ∧
    M4_FCC_dir ![1 / Real.sqrt 3, 1 / Real.sqrt 3, 1 / Real.sqrt 3] = 32 / 3 := by
  have hz : ∀ i j : Fin 3, (∑ e : Fin 12, fccShiftsZ e i * fccShiftsZ e j) = if i = j then (8 : ℤ) else 0 := by
    decide
  have hM2 : M2_FCC = (8 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    ext i j
    unfold M2_FCC
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    have hcast : (∑ e : Fin 12, (fccShiftsZ e i : ℝ) * (fccShiftsZ e j : ℝ)) =
        (((∑ e : Fin 12, fccShiftsZ e i * fccShiftsZ e j : ℤ) : ℤ) : ℝ) := by
      push_cast; rfl
    rw [hcast, hz i j]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have hlead : ∀ k : Fin 3 → ℝ,
      (1 / 24 : ℝ) * (k ⬝ᵥ (M2_FCC *ᵥ k)) = QuantumMotionAndTunnelling.fccLead2 (k 0) (k 1) (k 2) := by
    intro k
    rw [hM2, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    simp only [dotProduct, Fin.sum_univ_three, QuantumMotionAndTunnelling.fccLead2]
    ring
  have hc3 := DiscreteCosmology.MicrowaveBackground_AdiabaticPlanck_FCC12Bath_And_O3Distortion.2.2.2.2.1.1
  have hm4_100 : M4_FCC_dir ![1, 0, 0] = 8 := by
    have h4 : (∑ e : Fin 12, fccShiftsZ e 0 ^ 4) = 8 := by decide
    unfold M4_FCC_dir
    have hterm : ∀ e : Fin 12,
        (∑ i : Fin 3, (![(1 : ℝ), 0, 0] i) * (fccShiftsZ e i : ℝ)) ^ 4 =
          ((fccShiftsZ e 0 ^ 4 : ℤ) : ℝ) := by
      intro e
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, one_mul, zero_mul, add_zero]
      push_cast; rfl
    simp_rw [hterm]
    rw [← Int.cast_sum, h4]
    norm_num
  have hm4_111 : M4_FCC_dir ![1 / Real.sqrt 3, 1 / Real.sqrt 3, 1 / Real.sqrt 3] = 32 / 3 := by
    have hsum4 : (∑ e : Fin 12, (fccShiftsZ e 0 + fccShiftsZ e 1 + fccShiftsZ e 2) ^ 4) = 96 := by
      decide
    unfold M4_FCC_dir
    have hs3 : Real.sqrt 3 ^ 4 = 9 := by
      have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      calc Real.sqrt 3 ^ 4 = (Real.sqrt 3 ^ 2) ^ 2 := by ring
        _ = 3 ^ 2 := by rw [hsq]
        _ = 9 := by norm_num
    have hterm : ∀ e : Fin 12,
        (∑ i : Fin 3, (![1 / Real.sqrt 3, 1 / Real.sqrt 3, 1 / Real.sqrt 3] i) * (fccShiftsZ e i : ℝ)) ^ 4 =
          ((fccShiftsZ e 0 + fccShiftsZ e 1 + fccShiftsZ e 2 : ℤ) : ℝ) ^ 4 / 9 := by
      intro e
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      have hfac : 1 / Real.sqrt 3 * (fccShiftsZ e 0 : ℝ) +
          1 / Real.sqrt 3 * (fccShiftsZ e 1 : ℝ) +
          1 / Real.sqrt 3 * (fccShiftsZ e 2 : ℝ) =
          ((fccShiftsZ e 0 + fccShiftsZ e 1 + fccShiftsZ e 2 : ℤ) : ℝ) / Real.sqrt 3 := by
        push_cast; ring
      rw [hfac, div_pow, hs3]
    simp_rw [hterm, ← Finset.sum_div]
    have hcast : (∑ e : Fin 12, ((fccShiftsZ e 0 + fccShiftsZ e 1 + fccShiftsZ e 2 : ℤ) : ℝ) ^ 4) =
        ((∑ e : Fin 12, (fccShiftsZ e 0 + fccShiftsZ e 1 + fccShiftsZ e 2) ^ 4 : ℤ) : ℝ) := by
      push_cast; rfl
    rw [hcast, hsum4]
    norm_num
  refine ⟨hM2, hlead, hc3.1, hc3.2.2.1, ?_, hm4_100, hm4_111⟩
  rw [hc3.1, hc3.2.2.1]
  norm_num

private lemma flrw_killing_converse
    (g : Matrix (Fin 4) (Fin 4) ℝ) (dg : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ)
    (hsym : gᵀ = g) (x : Fin 4 → ℝ) :
    ((∀ (i : Fin 3) (mu nu : Fin 4),
        ClassicGRKerrRNBirkhoffAndPlanckLocking.lieDeriv4 g dg
          (ClassicGRKerrRNBirkhoffAndPlanckLocking.kTransFLRW i) 0 mu nu = 0) ∧
      (∀ (i : Fin 3) (mu nu : Fin 4),
        ClassicGRKerrRNBirkhoffAndPlanckLocking.lieDeriv4 g dg
          (ClassicGRKerrRNBirkhoffAndPlanckLocking.kRotFLRW i x)
          (ClassicGRKerrRNBirkhoffAndPlanckLocking.dkRotFLRW i) mu nu = 0)) ↔
    ((∀ i : Fin 3, dg i.succ = 0) ∧
      g 0 1 = 0 ∧ g 0 2 = 0 ∧ g 0 3 = 0 ∧
      g 1 2 = 0 ∧ g 1 3 = 0 ∧ g 2 3 = 0 ∧
      g 1 1 = g 2 2 ∧ g 2 2 = g 3 3 ∧
      g = Matrix.diagonal ![g 0 0, g 1 1, g 1 1, g 1 1]) := by
  have htr_eq : ∀ (i : Fin 3) (mu nu : Fin 4),
      ClassicGRKerrRNBirkhoffAndPlanckLocking.lieDeriv4 g dg
        (ClassicGRKerrRNBirkhoffAndPlanckLocking.kTransFLRW i) 0 mu nu = dg i.succ mu nu := by
    intro i mu nu
    fin_cases i <;>
      simp [ClassicGRKerrRNBirkhoffAndPlanckLocking.lieDeriv4,
        ClassicGRKerrRNBirkhoffAndPlanckLocking.kTransFLRW, Fin.sum_univ_four]
  constructor
  · rintro ⟨htr, hrot⟩
    have hdg : ∀ i : Fin 3, dg i.succ = 0 := by
      intro i; ext mu nu; rw [← htr_eq i mu nu]; exact htr i mu nu
    have hdg_comp : ∀ mu nu : Fin 4, dg 1 mu nu = 0 ∧ dg 2 mu nu = 0 ∧ dg 3 mu nu = 0 := fun mu nu =>
      ⟨congrFun (congrFun (hdg 0) mu) nu,
       congrFun (congrFun (hdg 1) mu) nu,
       congrFun (congrFun (hdg 2) mu) nu⟩
    have hsym_ij : ∀ a b : Fin 4, g a b = g b a := fun a b =>
      congrFun (congrFun hsym b) a
    have hg03 : g 0 3 = 0 := by
      have h := hrot 0 0 2
      simp only [ClassicGRKerrRNBirkhoffAndPlanckLocking.lieDeriv4,
        ClassicGRKerrRNBirkhoffAndPlanckLocking.kRotFLRW,
        ClassicGRKerrRNBirkhoffAndPlanckLocking.dkRotFLRW, Fin.sum_univ_four] at h
      simp [(hdg_comp 0 2).1, (hdg_comp 0 2).2.1, (hdg_comp 0 2).2.2] at h
      exact h
    have hg02 : g 0 2 = 0 := by
      have h := hrot 0 0 3
      simp only [ClassicGRKerrRNBirkhoffAndPlanckLocking.lieDeriv4,
        ClassicGRKerrRNBirkhoffAndPlanckLocking.kRotFLRW,
        ClassicGRKerrRNBirkhoffAndPlanckLocking.dkRotFLRW, Fin.sum_univ_four] at h
      simp [(hdg_comp 0 3).1, (hdg_comp 0 3).2.1, (hdg_comp 0 3).2.2] at h
      linarith
    have hg01 : g 0 1 = 0 := by
      have h := hrot 1 0 3
      simp only [ClassicGRKerrRNBirkhoffAndPlanckLocking.lieDeriv4,
        ClassicGRKerrRNBirkhoffAndPlanckLocking.kRotFLRW,
        ClassicGRKerrRNBirkhoffAndPlanckLocking.dkRotFLRW, Fin.sum_univ_four] at h
      simp [(hdg_comp 0 3).1, (hdg_comp 0 3).2.1, (hdg_comp 0 3).2.2] at h
      linarith
    have hg23 : g 2 3 = 0 := by
      have h := hrot 0 2 2
      simp only [ClassicGRKerrRNBirkhoffAndPlanckLocking.lieDeriv4,
        ClassicGRKerrRNBirkhoffAndPlanckLocking.kRotFLRW,
        ClassicGRKerrRNBirkhoffAndPlanckLocking.dkRotFLRW, Fin.sum_univ_four] at h
      simp [(hdg_comp 2 2).1, (hdg_comp 2 2).2.1, (hdg_comp 2 2).2.2, hsym_ij 3 2] at h
      linarith
    have hg13 : g 1 3 = 0 := by
      have h := hrot 1 1 1
      simp only [ClassicGRKerrRNBirkhoffAndPlanckLocking.lieDeriv4,
        ClassicGRKerrRNBirkhoffAndPlanckLocking.kRotFLRW,
        ClassicGRKerrRNBirkhoffAndPlanckLocking.dkRotFLRW, Fin.sum_univ_four] at h
      simp [(hdg_comp 1 1).1, (hdg_comp 1 1).2.1, (hdg_comp 1 1).2.2, hsym_ij 3 1] at h
      linarith
    have hg12 : g 1 2 = 0 := by
      have h := hrot 2 1 1
      simp only [ClassicGRKerrRNBirkhoffAndPlanckLocking.lieDeriv4,
        ClassicGRKerrRNBirkhoffAndPlanckLocking.kRotFLRW,
        ClassicGRKerrRNBirkhoffAndPlanckLocking.dkRotFLRW, Fin.sum_univ_four] at h
      simp [(hdg_comp 1 1).1, (hdg_comp 1 1).2.1, (hdg_comp 1 1).2.2, hsym_ij 2 1] at h
      linarith
    have hg23_diag : g 2 2 = g 3 3 := by
      have h := hrot 0 2 3
      simp only [ClassicGRKerrRNBirkhoffAndPlanckLocking.lieDeriv4,
        ClassicGRKerrRNBirkhoffAndPlanckLocking.kRotFLRW,
        ClassicGRKerrRNBirkhoffAndPlanckLocking.dkRotFLRW, Fin.sum_univ_four] at h
      simp [(hdg_comp 2 3).1, (hdg_comp 2 3).2.1, (hdg_comp 2 3).2.2] at h
      linarith
    have hg12_diag : g 1 1 = g 2 2 := by
      have h := hrot 2 1 2
      simp only [ClassicGRKerrRNBirkhoffAndPlanckLocking.lieDeriv4,
        ClassicGRKerrRNBirkhoffAndPlanckLocking.kRotFLRW,
        ClassicGRKerrRNBirkhoffAndPlanckLocking.dkRotFLRW, Fin.sum_univ_four] at h
      simp [(hdg_comp 1 2).1, (hdg_comp 1 2).2.1, (hdg_comp 1 2).2.2] at h
      linarith
    have hgdiag : g = Matrix.diagonal ![g 0 0, g 1 1, g 1 1, g 1 1] := by
      ext mu nu
      fin_cases mu <;> fin_cases nu <;>
        simp [hg01, hg02, hg03, hg12, hg13, hg23, hg12_diag, hg23_diag,
          hsym_ij 1 0, hsym_ij 2 0, hsym_ij 3 0, hsym_ij 2 1, hsym_ij 3 1, hsym_ij 3 2]
    exact ⟨hdg, hg01, hg02, hg03, hg12, hg13, hg23, hg12_diag, hg23_diag, hgdiag⟩
  · rintro ⟨hdg, _, _, _, _, _, _, _, _, hgdiag⟩
    have hdg_comp : ∀ mu nu : Fin 4, dg 1 mu nu = 0 ∧ dg 2 mu nu = 0 ∧ dg 3 mu nu = 0 := fun mu nu =>
      ⟨congrFun (congrFun (hdg 0) mu) nu,
       congrFun (congrFun (hdg 1) mu) nu,
       congrFun (congrFun (hdg 2) mu) nu⟩
    refine ⟨?_, ?_⟩
    · intro i mu nu
      rw [htr_eq i mu nu]
      exact congrFun (congrFun (hdg i) mu) nu
    · intro i mu nu
      rw [hgdiag]
      fin_cases i <;> fin_cases mu <;> fin_cases nu <;>
        simp [ClassicGRKerrRNBirkhoffAndPlanckLocking.lieDeriv4,
          ClassicGRKerrRNBirkhoffAndPlanckLocking.kRotFLRW,
          ClassicGRKerrRNBirkhoffAndPlanckLocking.dkRotFLRW, Fin.sum_univ_four,
          (hdg_comp _ _).1, (hdg_comp _ _).2.1, (hdg_comp _ _).2.2]

private lemma flrw_boost_completeness (a a' : ℝ) (x : Fin 4 → ℝ) :
    ClassicGRKerrRNBirkhoffAndPlanckLocking.lieDeriv4
      (DiscreteCosmology.gFLRW4 a) (DiscreteCosmology.dgFLRW4 a a')
      (ClassicGRKerrRNBirkhoffAndPlanckLocking.kBoost1FLRW x)
      ClassicGRKerrRNBirkhoffAndPlanckLocking.dkBoost1FLRW 0 1 = a ^ 2 - 1 ∧
    ClassicGRKerrRNBirkhoffAndPlanckLocking.lieDeriv4
      (DiscreteCosmology.gFLRW4 a) (DiscreteCosmology.dgFLRW4 a a')
      (ClassicGRKerrRNBirkhoffAndPlanckLocking.kBoost1FLRW x)
      ClassicGRKerrRNBirkhoffAndPlanckLocking.dkBoost1FLRW 1 1 = 2 * a * a' * x 1 ∧
    ClassicGRKerrRNBirkhoffAndPlanckLocking.lieDeriv4
      (DiscreteCosmology.gFLRW4 a) (DiscreteCosmology.dgFLRW4 a a')
      (ClassicGRKerrRNBirkhoffAndPlanckLocking.kBoost1FLRW x)
      ClassicGRKerrRNBirkhoffAndPlanckLocking.dkBoost1FLRW 2 2 = 2 * a * a' * x 1 ∧
    ClassicGRKerrRNBirkhoffAndPlanckLocking.lieDeriv4
      (DiscreteCosmology.gFLRW4 a) (DiscreteCosmology.dgFLRW4 a a')
      (ClassicGRKerrRNBirkhoffAndPlanckLocking.kBoost1FLRW x)
      ClassicGRKerrRNBirkhoffAndPlanckLocking.dkBoost1FLRW 3 3 = 2 * a * a' * x 1 ∧
    ((∀ (y : Fin 4 → ℝ) (mu nu : Fin 4),
        ClassicGRKerrRNBirkhoffAndPlanckLocking.lieDeriv4
          (DiscreteCosmology.gFLRW4 a) (DiscreteCosmology.dgFLRW4 a a')
          (ClassicGRKerrRNBirkhoffAndPlanckLocking.kBoost1FLRW y)
          ClassicGRKerrRNBirkhoffAndPlanckLocking.dkBoost1FLRW mu nu = 0) ↔
      a ^ 2 = 1 ∧ a * a' = 0) := by
  have h01_all : ∀ y : Fin 4 → ℝ, ClassicGRKerrRNBirkhoffAndPlanckLocking.lieDeriv4
      (DiscreteCosmology.gFLRW4 a) (DiscreteCosmology.dgFLRW4 a a')
      (ClassicGRKerrRNBirkhoffAndPlanckLocking.kBoost1FLRW y)
      ClassicGRKerrRNBirkhoffAndPlanckLocking.dkBoost1FLRW 0 1 = a ^ 2 - 1 := by
    intro y
    simp [ClassicGRKerrRNBirkhoffAndPlanckLocking.lieDeriv4,
      DiscreteCosmology.gFLRW4, DiscreteCosmology.dgFLRW4,
      ClassicGRKerrRNBirkhoffAndPlanckLocking.kBoost1FLRW,
      ClassicGRKerrRNBirkhoffAndPlanckLocking.dkBoost1FLRW, Fin.sum_univ_four]
    ring
  have h11_all : ∀ y : Fin 4 → ℝ, ClassicGRKerrRNBirkhoffAndPlanckLocking.lieDeriv4
      (DiscreteCosmology.gFLRW4 a) (DiscreteCosmology.dgFLRW4 a a')
      (ClassicGRKerrRNBirkhoffAndPlanckLocking.kBoost1FLRW y)
      ClassicGRKerrRNBirkhoffAndPlanckLocking.dkBoost1FLRW 1 1 = 2 * a * a' * y 1 := by
    intro y
    simp [ClassicGRKerrRNBirkhoffAndPlanckLocking.lieDeriv4,
      DiscreteCosmology.gFLRW4, DiscreteCosmology.dgFLRW4,
      ClassicGRKerrRNBirkhoffAndPlanckLocking.kBoost1FLRW,
      ClassicGRKerrRNBirkhoffAndPlanckLocking.dkBoost1FLRW, Fin.sum_univ_four]
    ring
  have h22 : ClassicGRKerrRNBirkhoffAndPlanckLocking.lieDeriv4
      (DiscreteCosmology.gFLRW4 a) (DiscreteCosmology.dgFLRW4 a a')
      (ClassicGRKerrRNBirkhoffAndPlanckLocking.kBoost1FLRW x)
      ClassicGRKerrRNBirkhoffAndPlanckLocking.dkBoost1FLRW 2 2 = 2 * a * a' * x 1 := by
    simp [ClassicGRKerrRNBirkhoffAndPlanckLocking.lieDeriv4,
      DiscreteCosmology.gFLRW4, DiscreteCosmology.dgFLRW4,
      ClassicGRKerrRNBirkhoffAndPlanckLocking.kBoost1FLRW,
      ClassicGRKerrRNBirkhoffAndPlanckLocking.dkBoost1FLRW, Fin.sum_univ_four]
    ring
  have h33 : ClassicGRKerrRNBirkhoffAndPlanckLocking.lieDeriv4
      (DiscreteCosmology.gFLRW4 a) (DiscreteCosmology.dgFLRW4 a a')
      (ClassicGRKerrRNBirkhoffAndPlanckLocking.kBoost1FLRW x)
      ClassicGRKerrRNBirkhoffAndPlanckLocking.dkBoost1FLRW 3 3 = 2 * a * a' * x 1 := by
    simp [ClassicGRKerrRNBirkhoffAndPlanckLocking.lieDeriv4,
      DiscreteCosmology.gFLRW4, DiscreteCosmology.dgFLRW4,
      ClassicGRKerrRNBirkhoffAndPlanckLocking.kBoost1FLRW,
      ClassicGRKerrRNBirkhoffAndPlanckLocking.dkBoost1FLRW, Fin.sum_univ_four]
    ring
  refine ⟨h01_all x, h11_all x, h22, h33, ?_⟩
  constructor
  · intro hall
    have hA := (h01_all 0).symm.trans (hall 0 0 1)
    have hB := (h11_all ![0, 1, 0, 0]).symm.trans (hall ![0, 1, 0, 0] 1 1)
    have h1 : (![0, 1, 0, 0] : Fin 4 → ℝ) 1 = 1 := rfl
    rw [h1, mul_one] at hB
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨ha2, haa⟩ y mu nu
    rcases mul_eq_zero.mp haa with rfl | rfl
    · norm_num at ha2
    · rcases fin4_cases mu with rfl | rfl | rfl | rfl <;>
        rcases fin4_cases nu with rfl | rfl | rfl | rfl <;>
        simp [ClassicGRKerrRNBirkhoffAndPlanckLocking.lieDeriv4,
          DiscreteCosmology.gFLRW4, DiscreteCosmology.dgFLRW4,
          ClassicGRKerrRNBirkhoffAndPlanckLocking.kBoost1FLRW,
          ClassicGRKerrRNBirkhoffAndPlanckLocking.dkBoost1FLRW, Fin.sum_univ_four] <;>
        linarith

/-- **Headline Theorem 1 (`FCC12_SpaceGroup41472_OhIsotropyEmergence_And_FLRWKillingConverse`, `CRY-137`, `open_class: limit`):**
Complete clean-crystal closure of The Cosmological Principle (`shape, not a result`):
1. **Exact `41,472`-Pair `FCC12` Space-Group Action (`864` x `48` `O_h`):**
   `Oh3` has `48` elements (`matOh` orthogonal with `Mᵀ M = 1 = M Mᵀ`, `det = ±1`, both signs
   witnessed), `FCC12 × Oh3` has `41,472` pairs acting by `actSpaceFCC`, every `g : Oh3`
   bijectively permutes `fccShiftVec`, commutes with `lapFCC` alongside transitive `FCC12`
   translations, preserves `green0FCC` across all `864` sites, and preserves `fccDisp`
   (exhibited as a set action without a `Group (FCC12 ⋊ Oh3)` instance or faithfulness lemma).
2. **`O_h` Isotropy-Emergence Theorem:**
   Every `Oh3`-invariant `3 x 3` real matrix MUST be scalar `c • 1`; directly on `fccShiftsZ`,
   `M2_FCC = 8 • 1` yields isotropic `O(k^2)` `fccLead2`, contrasting with `O(k^4)` cubic anisotropy
   (`c3FCC ![1, 0, 0] = 1/24 ≠ 1/18 = c3FCC ![1/√3, 1/√3, 1/√3]` and `M4_FCC_dir`: `8 ≠ 32/3`).
3. **Non-Tautological Pointwise Algebraic FLRW Killing Converse & Boost Completeness:**
   For ANY symmetric `4 x 4` metric `g` and algebraic coordinate-derivative tensor `dg` (pointwise,
   without `HasDerivAt g dg` or lapse/signature fixing), `iso(3)` Killing invariance
   (`kTransFLRW` and `kRotFLRW`) holds **if and only if** `dg i.succ = 0`, `g_{0i} = 0`, `g_{ij} = 0`
   (`i ≠ j`), `g_{11} = g_{22} = g_{33}`, and `g = diag(g_{00}, g_{11}, g_{11}, g_{11})`;
   `kBoost1FLRW` on `gFLRW4` has `(0, 1) = a^2 - 1` and `(1, 1) = (2, 2) = (3, 3) = 2 a a' x_1`
   (vanishing everywhere iff `a^2 = 1 ∧ a * a' = 0`).
*Limit disclosure:* `actSpaceFCC` is a set action without a `Group` semidirect-product instance or
faithfulness lemma; `flrw_killing_converse` is pointwise algebraic (`(g, dg)` without `HasDerivAt`);
dynamical isotropization from `E_{10}` Kasner (`S_{10}` symmetry) remains open. -/
theorem FCC12_SpaceGroup41472_OhIsotropyEmergence_And_FLRWKillingConverse :
    ((Fintype.card Oh3 = 48 ∧ Fintype.card (FCC12 × Oh3) = 41472) ∧
      (∀ g : Oh3,
        (matOh g)ᵀ * matOh g = 1 ∧ matOh g * (matOh g)ᵀ = 1 ∧
        ((matOh g).det = 1 ∨ (matOh g).det = -1) ∧
        Function.Bijective (actOhFCC g) ∧
        (∃ π : Equiv.Perm (Fin 12), ∀ e : Fin 12, actOhFCC g (fccShiftVec e) = fccShiftVec (π e)) ∧
        (∀ x : FCC12, NewtonAndRedshift.green0FCC (actOhFCC g x) = NewtonAndRedshift.green0FCC x) ∧
        (∀ k : Fin 3 → ℝ,
          let k' := matOh g *ᵥ k
          QuantumMotionAndTunnelling.fccDisp (k' 0) (k' 1) (k' 2) =
            QuantumMotionAndTunnelling.fccDisp (k 0) (k 1) (k 2))) ∧
      ((matOh (1, fun _ => false)).det = 1 ∧ (matOh (1, fun i => i == 0)).det = -1) ∧
      (∀ (ag : FCC12 × Oh3) (φ : FCC12 → ℝ) (x : FCC12),
        CoulombAndPeierls.lapFCC (fun y => φ (actSpaceFCC ag y)) x =
          CoulombAndPeierls.lapFCC φ (actSpaceFCC ag x)) ∧
      (∀ x y : FCC12, ∃ a : FCC12, x + a = y)) ∧
    ((∀ T : Matrix (Fin 3) (Fin 3) ℝ,
        (∀ g : Oh3, (matOh g)ᵀ * T * matOh g = T) ↔
          ∃ c : ℝ, T = c • (1 : Matrix (Fin 3) (Fin 3) ℝ)) ∧
      M2_FCC = (8 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) ∧
      (∀ k : Fin 3 → ℝ,
        (1 / 24 : ℝ) * (k ⬝ᵥ (M2_FCC *ᵥ k)) = QuantumMotionAndTunnelling.fccLead2 (k 0) (k 1) (k 2)) ∧
      DiscreteCosmology.c3FCC ![1, 0, 0] = 1 / 24 ∧
      DiscreteCosmology.c3FCC ![1 / Real.sqrt 3, 1 / Real.sqrt 3, 1 / Real.sqrt 3] = 1 / 18 ∧
      DiscreteCosmology.c3FCC ![1, 0, 0] ≠
        DiscreteCosmology.c3FCC ![1 / Real.sqrt 3, 1 / Real.sqrt 3, 1 / Real.sqrt 3] ∧
      M4_FCC_dir ![1, 0, 0] = 8 ∧
      M4_FCC_dir ![1 / Real.sqrt 3, 1 / Real.sqrt 3, 1 / Real.sqrt 3] = 32 / 3) ∧
    ((∀ (g : Matrix (Fin 4) (Fin 4) ℝ) (dg : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ) (x : Fin 4 → ℝ),
        gᵀ = g →
        (((∀ (i : Fin 3) (mu nu : Fin 4),
            ClassicGRKerrRNBirkhoffAndPlanckLocking.lieDeriv4 g dg
              (ClassicGRKerrRNBirkhoffAndPlanckLocking.kTransFLRW i) 0 mu nu = 0) ∧
          (∀ (i : Fin 3) (mu nu : Fin 4),
            ClassicGRKerrRNBirkhoffAndPlanckLocking.lieDeriv4 g dg
              (ClassicGRKerrRNBirkhoffAndPlanckLocking.kRotFLRW i x)
              (ClassicGRKerrRNBirkhoffAndPlanckLocking.dkRotFLRW i) mu nu = 0)) ↔
         ((∀ i : Fin 3, dg i.succ = 0) ∧
           g 0 1 = 0 ∧ g 0 2 = 0 ∧ g 0 3 = 0 ∧
           g 1 2 = 0 ∧ g 1 3 = 0 ∧ g 2 3 = 0 ∧
           g 1 1 = g 2 2 ∧ g 2 2 = g 3 3 ∧
           g = Matrix.diagonal ![g 0 0, g 1 1, g 1 1, g 1 1]))) ∧
      (∀ (a a' : ℝ) (x : Fin 4 → ℝ),
        ClassicGRKerrRNBirkhoffAndPlanckLocking.lieDeriv4
          (DiscreteCosmology.gFLRW4 a) (DiscreteCosmology.dgFLRW4 a a')
          (ClassicGRKerrRNBirkhoffAndPlanckLocking.kBoost1FLRW x)
          ClassicGRKerrRNBirkhoffAndPlanckLocking.dkBoost1FLRW 0 1 = a ^ 2 - 1 ∧
        ClassicGRKerrRNBirkhoffAndPlanckLocking.lieDeriv4
          (DiscreteCosmology.gFLRW4 a) (DiscreteCosmology.dgFLRW4 a a')
          (ClassicGRKerrRNBirkhoffAndPlanckLocking.kBoost1FLRW x)
          ClassicGRKerrRNBirkhoffAndPlanckLocking.dkBoost1FLRW 1 1 = 2 * a * a' * x 1 ∧
        ClassicGRKerrRNBirkhoffAndPlanckLocking.lieDeriv4
          (DiscreteCosmology.gFLRW4 a) (DiscreteCosmology.dgFLRW4 a a')
          (ClassicGRKerrRNBirkhoffAndPlanckLocking.kBoost1FLRW x)
          ClassicGRKerrRNBirkhoffAndPlanckLocking.dkBoost1FLRW 2 2 = 2 * a * a' * x 1 ∧
        ClassicGRKerrRNBirkhoffAndPlanckLocking.lieDeriv4
          (DiscreteCosmology.gFLRW4 a) (DiscreteCosmology.dgFLRW4 a a')
          (ClassicGRKerrRNBirkhoffAndPlanckLocking.kBoost1FLRW x)
          ClassicGRKerrRNBirkhoffAndPlanckLocking.dkBoost1FLRW 3 3 = 2 * a * a' * x 1 ∧
        ((∀ (y : Fin 4 → ℝ) (mu nu : Fin 4),
            ClassicGRKerrRNBirkhoffAndPlanckLocking.lieDeriv4
              (DiscreteCosmology.gFLRW4 a) (DiscreteCosmology.dgFLRW4 a a')
              (ClassicGRKerrRNBirkhoffAndPlanckLocking.kBoost1FLRW y)
              ClassicGRKerrRNBirkhoffAndPlanckLocking.dkBoost1FLRW mu nu = 0) ↔
          a ^ 2 = 1 ∧ a * a' = 0))) := by
  refine ⟨⟨oh3_and_spacegroup_card, fun g => ?_, matOh_both_det_signs,
      lapFCC_spaceGroup_and_transitivity.1, lapFCC_spaceGroup_and_transitivity.2⟩,
    ⟨oh3_invariant_mat_isotropic, M2_FCC_isotropic_and_anisotropy⟩,
    ⟨fun g dg x hsym => flrw_killing_converse g dg hsym x, flrw_boost_completeness⟩⟩
  obtain ⟨hL, hR, hdet⟩ := matOh_orth_and_det g
  exact ⟨hL, hR, hdet, actOhFCC_bijective g, actOhFCC_permutes_fccShiftVec g,
    green0FCC_oh_invariant g, fccDisp_oh_invariant g⟩


/-! ## §2. Intrinsic Crystal Unit of Turn (`QUA-132`) and Operator-Derived 6-Sector Planck Locking (`CRY-101`) -/

/-! ### §2A. `QUA-132` Continuum Rescaling Freedom vs Discrete `DwellFlip_8D` / `FCC12` Scale Breaking -/

private lemma one_sub_cos_taylor4_bound' (x : ℝ) :
    |(1 - Real.cos x) - (x ^ 2 / 2 - x ^ 4 / 24)| ≤ x ^ 6 / 720 := by
  have hcos_lt : ∀ y : ℝ, 0 < y → Real.cos y < 1 - y ^ 2 / 2 + y ^ 4 / 24 := by
    intro y hy
    let f : ℝ → ℝ := fun t => 1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t
    have hf : ∀ t : ℝ, HasDerivAt f (Real.sin t - (t - t ^ 3 / 6)) t := by
      intro t
      have h1 : HasDerivAt (fun s : ℝ => 1 - s ^ 2 / 2 + s ^ 4 / 24) (-(2 * t / 2) + 4 * t ^ 3 / 24) t := by
        have hsq := ((hasDerivAt_id' t).pow 2).div_const 2
        have hq := ((hasDerivAt_id' t).pow 4).div_const 24
        exact (((hasDerivAt_const t (1 : ℝ)).fun_sub hsq).fun_add hq).congr_deriv (by norm_num)
      exact (h1.fun_sub (hasDerivAt_id' t).cos).congr_deriv (by ring)
    have hmono : StrictMonoOn f (Set.Ici 0) := by
      apply strictMonoOn_of_deriv_pos (convex_Ici 0) (by unfold f; fun_prop)
      intro t ht
      rw [interior_Ici] at ht
      rw [(hf t).deriv]
      exact sub_pos.mpr (Real.sin_gt_sub_cube ht)
    have h0 : f 0 < f y := hmono (by simp) hy.le hy
    simp only [f, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      sub_zero, add_zero, Real.cos_zero] at h0
    linarith
  have hsin_lt : ∀ y : ℝ, 0 < y → Real.sin y < y - y ^ 3 / 6 + y ^ 5 / 120 := by
    intro y hy
    let g : ℝ → ℝ := fun t => (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t
    have hg : ∀ t : ℝ, HasDerivAt g ((1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t) t := by
      intro t
      have h1 : HasDerivAt (fun s : ℝ => s - s ^ 3 / 6 + s ^ 5 / 120) (1 - 3 * t ^ 2 / 6 + 5 * t ^ 4 / 120) t := by
        have h3 := ((hasDerivAt_id' t).pow 3).div_const 6
        have h5 := ((hasDerivAt_id' t).pow 5).div_const 120
        exact (((hasDerivAt_id' t).fun_sub h3).fun_add h5).congr_deriv (by norm_num)
      exact (h1.fun_sub (hasDerivAt_id' t).sin).congr_deriv (by ring)
    have hmono : StrictMonoOn g (Set.Ici 0) := by
      apply strictMonoOn_of_deriv_pos (convex_Ici 0) (by unfold g; fun_prop)
      intro t ht
      rw [interior_Ici] at ht
      rw [(hg t).deriv]
      exact sub_pos.mpr (hcos_lt t ht)
    have h0 : g 0 < g y := hmono (by simp) hy.le hy
    simp only [g, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      sub_zero, add_zero, Real.sin_zero] at h0
    linarith
  have hcos_gt : ∀ y : ℝ, 0 < y → 1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720 < Real.cos y := by
    intro y hy
    let h : ℝ → ℝ := fun t => Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720)
    have hh : ∀ t : ℝ, HasDerivAt h ((t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t) t := by
      intro t
      have h1 : HasDerivAt (fun s : ℝ => 1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720)
          (-(2 * t / 2) + 4 * t ^ 3 / 24 - 6 * t ^ 5 / 720) t := by
        have h2 := ((hasDerivAt_id' t).pow 2).div_const 2
        have h4 := ((hasDerivAt_id' t).pow 4).div_const 24
        have h6 := ((hasDerivAt_id' t).pow 6).div_const 720
        exact ((((hasDerivAt_const t (1 : ℝ)).fun_sub h2).fun_add h4).fun_sub h6).congr_deriv
          (by norm_num)
      exact ((hasDerivAt_id' t).cos.fun_sub h1).congr_deriv (by ring)
    have hmono : StrictMonoOn h (Set.Ici 0) := by
      apply strictMonoOn_of_deriv_pos (convex_Ici 0) (by unfold h; fun_prop)
      intro t ht
      rw [interior_Ici] at ht
      rw [(hh t).deriv]
      exact sub_pos.mpr (hsin_lt t ht)
    have h0 : h 0 < h y := hmono (by simp) hy.le hy
    simp only [h, Real.cos_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_div, sub_zero, add_zero] at h0
    linarith
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hlt := hcos_lt (-x) (neg_pos.mpr hx)
    have hgt := hcos_gt (-x) (neg_pos.mpr hx)
    have hx6 : 0 ≤ (-x) ^ 6 := pow_nonneg (neg_pos.mpr hx).le 6
    have hpos : |(1 - Real.cos (-x)) - ((-x) ^ 2 / 2 - (-x) ^ 4 / 24)| ≤ (-x) ^ 6 / 720 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    have h4 : (-x) ^ 4 = x ^ 4 := by ring
    have h6 : (-x) ^ 6 = x ^ 6 := by ring
    simpa [Real.cos_neg, h4, h6] using hpos
  · simp [Real.cos_zero]
  · have hlt := hcos_lt x hx
    have hgt := hcos_gt x hx
    have hx6 : 0 ≤ x ^ 6 := pow_nonneg hx.le 6
    exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma dwellFlip_E_lat_link (k μ : ℝ) :
    Real.cos (SpecialRelativity.E_lat μ k) = Real.cos μ * Real.cos k ∧
    (WebBoostAndDwell.Hsin_8d k μ 0 0) ^ 2 =
      ((Real.sin (SpecialRelativity.E_lat μ k) ^ 2 : ℝ) : ℂ) • 1 := by
  have hcm : |Real.cos μ| ≤ 1 := Real.abs_cos_le_one μ
  have hck : |Real.cos k| ≤ 1 := Real.abs_cos_le_one k
  have habs : |Real.cos μ * Real.cos k| ≤ 1 := by
    rw [abs_mul]
    calc |Real.cos μ| * |Real.cos k| ≤ 1 * 1 :=
          mul_le_mul hcm hck (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have ⟨hlo, hhi⟩ := abs_le.mp habs
  have hcos : Real.cos (SpecialRelativity.E_lat μ k) = Real.cos μ * Real.cos k := by
    unfold SpecialRelativity.E_lat
    exact Real.cos_arccos hlo hhi
  have hsin : Real.sin (SpecialRelativity.E_lat μ k) ^ 2 = dispSq k μ := by
    unfold dispSq
    have h1 := Real.sin_sq_add_cos_sq (SpecialRelativity.E_lat μ k)
    have h2 := Real.sin_sq_add_cos_sq k
    have h3 := Real.sin_sq_add_cos_sq μ
    rw [hcos] at h1
    nlinarith
  have hD8 := WebBoostAndDwell.DwellFlip_8D_Unitarity_DiracKleinGordon_Dispersion_And_ChargeConjugation.2 k μ 0 0
  have hsq : (WebBoostAndDwell.Hsin_8d k μ 0 0) ^ 2 = (dispSq k μ : ℂ) • 1 := by
    have h4 := hD8.2.2.2.1
    simp only [Real.cos_zero, one_mul] at h4
    exact h4
  exact ⟨hcos, by rw [hsq, hsin]⟩

private lemma E_lat_diag_bounds {t : ℝ} (ht0 : 0 < t) (ht12 : t ≤ 1 / 2) :
    let E := SpecialRelativity.E_lat t t
    0 ≤ E ∧ E ≤ 2 * t ∧
    |E ^ 2 - (2 * t ^ 2 - t ^ 4 / 3)| ≤ (46 / 45 : ℝ) * t ^ 6 ∧
    |E ^ 4 - 4 * t ^ 4| ≤ 4 * t ^ 6 := by
  intro E
  have hE0 : 0 ≤ E := Real.arccos_nonneg _
  have h2t_pi : 2 * t ≤ Real.pi := by linarith [Real.two_le_pi]
  have hcos2t_le : Real.cos (2 * t) ≤ Real.cos t ^ 2 := by
    rw [Real.cos_two_mul]
    nlinarith [sq_nonneg (Real.cos t), Real.abs_cos_le_one t, (abs_le.mp (Real.abs_cos_le_one t)).1,
      (abs_le.mp (Real.abs_cos_le_one t)).2]
  have hE_le : E ≤ 2 * t := by
    unfold E SpecialRelativity.E_lat
    calc Real.arccos (Real.cos t * Real.cos t)
        = Real.arccos (Real.cos t ^ 2) := by rw [sq]
      _ ≤ Real.arccos (Real.cos (2 * t)) := Real.arccos_le_arccos hcos2t_le
      _ = 2 * t := Real.arccos_cos (by linarith) h2t_pi
  have hE_cos : Real.cos E = Real.cos t ^ 2 := by
    simpa [E, sq] using (dwellFlip_E_lat_link t t).1
  have h1E : 1 - Real.cos E = (1 - Real.cos (2 * t)) / 2 := by
    rw [hE_cos, Real.cos_two_mul]
    ring
  have hbE := one_sub_cos_taylor4_bound' E
  have hb2t := one_sub_cos_taylor4_bound' (2 * t)
  have hE6_le : E ^ 6 / 720 ≤ (4 / 45 : ℝ) * t ^ 6 := by
    have hp : E ^ 6 ≤ (2 * t) ^ 6 := pow_le_pow_left₀ hE0 hE_le 6
    nlinarith
  have h2t_div : |(1 - Real.cos (2 * t)) / 2 - (t ^ 2 - t ^ 4 / 3)| ≤ (2 / 45 : ℝ) * t ^ 6 := by
    have hdiv : ((1 - Real.cos (2 * t)) / 2) - (t ^ 2 - t ^ 4 / 3) =
        (((1 - Real.cos (2 * t)) - ((2 * t) ^ 2 / 2 - (2 * t) ^ 4 / 24))) / 2 := by ring
    rw [hdiv, abs_div, show |(2 : ℝ)| = 2 by norm_num]
    have hb2' : |(1 - Real.cos (2 * t)) - ((2 * t) ^ 2 / 2 - (2 * t) ^ 4 / 24)| ≤ (4 / 45 : ℝ) * t ^ 6 := by
      calc |(1 - Real.cos (2 * t)) - ((2 * t) ^ 2 / 2 - (2 * t) ^ 4 / 24)|
          ≤ (2 * t) ^ 6 / 720 := hb2t
        _ = (4 / 45 : ℝ) * t ^ 6 := by ring
    linarith
  set u : ℝ := 2 * t ^ 2 - t ^ 4 / 3
  have hu_nn : 0 ≤ u := by
    have ht2 : t ^ 2 ≤ 1 / 4 := by nlinarith
    dsimp [u]; nlinarith
  have hu_le : u ≤ 2 * t ^ 2 := by
    dsimp [u]; linarith [pow_nonneg ht0.le 4]
  have hu_poly : |(u / 2 - u ^ 2 / 24) - (t ^ 2 - t ^ 4 / 3)| ≤ (1 / 18 : ℝ) * t ^ 6 := by
    have hid : (u / 2 - u ^ 2 / 24) - (t ^ 2 - t ^ 4 / 3) = t ^ 6 / 18 - t ^ 8 / 216 := by
      dsimp [u]; ring
    have ht2 : t ^ 2 ≤ 1 / 4 := by nlinarith
    have ht8_le : t ^ 8 ≤ t ^ 6 / 4 := by nlinarith [pow_nonneg ht0.le 6]
    have ht6_nn : 0 ≤ t ^ 6 := by positivity
    rw [hid, abs_of_nonneg (by linarith)]
    linarith [pow_nonneg ht0.le 8]
  have hpoly_diff : |(E ^ 2 / 2 - E ^ 4 / 24) - (u / 2 - u ^ 2 / 24)| ≤ (23 / 90 : ℝ) * t ^ 6 := by
    have hsplit : (E ^ 2 / 2 - E ^ 4 / 24) - (u / 2 - u ^ 2 / 24) =
        ((E ^ 2 / 2 - E ^ 4 / 24) - (1 - Real.cos E)) +
        (((1 - Real.cos (2 * t)) / 2 - (t ^ 2 - t ^ 4 / 3)) -
          ((u / 2 - u ^ 2 / 24) - (t ^ 2 - t ^ 4 / 3))) := by
      rw [h1E]; ring
    have ht1 := abs_add_le ((E ^ 2 / 2 - E ^ 4 / 24) - (1 - Real.cos E))
      (((1 - Real.cos (2 * t)) / 2 - (t ^ 2 - t ^ 4 / 3)) -
        ((u / 2 - u ^ 2 / 24) - (t ^ 2 - t ^ 4 / 3)))
    have ht2 := abs_sub ((1 - Real.cos (2 * t)) / 2 - (t ^ 2 - t ^ 4 / 3))
      ((u / 2 - u ^ 2 / 24) - (t ^ 2 - t ^ 4 / 3))
    have hbE' : |(E ^ 2 / 2 - E ^ 4 / 24) - (1 - Real.cos E)| ≤ (4 / 45 : ℝ) * t ^ 6 := by
      rw [abs_sub_comm]; exact le_trans hbE hE6_le
    rw [hsplit]
    linarith [pow_nonneg ht0.le 6]
  have hfac : (E ^ 2 / 2 - E ^ 4 / 24) - (u / 2 - u ^ 2 / 24) =
      (E ^ 2 - u) * ((1 - (E ^ 2 + u) / 12) / 2) := by ring
  have hden_ge : (1 / 4 : ℝ) ≤ (1 - (E ^ 2 + u) / 12) / 2 := by
    have hE2 : E ^ 2 ≤ 4 * t ^ 2 := by nlinarith
    have ht2 : t ^ 2 ≤ 1 / 4 := by nlinarith
    linarith
  have hEu : |E ^ 2 - u| ≤ (46 / 45 : ℝ) * t ^ 6 := by
    rw [hfac, abs_mul, abs_of_nonneg (show 0 ≤ (1 - (E ^ 2 + u) / 12) / 2 by linarith)] at hpoly_diff
    have hmul : |E ^ 2 - u| * (1 / 4 : ℝ) ≤ |E ^ 2 - u| * ((1 - (E ^ 2 + u) / 12) / 2) :=
      mul_le_mul_of_nonneg_left hden_ge (abs_nonneg _)
    linarith
  have hE4 : |E ^ 4 - 4 * t ^ 4| ≤ 4 * t ^ 6 := by
    have hE2_diff : |E ^ 2 - 2 * t ^ 2| ≤ (2 / 3 : ℝ) * t ^ 4 := by
      have hid : E ^ 2 - 2 * t ^ 2 = (E ^ 2 - u) - t ^ 4 / 3 := by dsimp [u]; ring
      have ht2 : t ^ 2 ≤ 1 / 4 := by nlinarith
      have ht6_le : t ^ 6 ≤ t ^ 4 / 4 := by nlinarith [pow_nonneg ht0.le 4]
      rw [hid]
      calc |(E ^ 2 - u) - t ^ 4 / 3| ≤ |E ^ 2 - u| + |t ^ 4 / 3| := abs_sub _ _
        _ ≤ (46 / 45 : ℝ) * t ^ 6 + t ^ 4 / 3 := by
              rw [abs_of_nonneg (show 0 ≤ t ^ 4 / 3 by positivity)]
              linarith
        _ ≤ (46 / 45 : ℝ) * (t ^ 4 / 4) + t ^ 4 / 3 := by linarith
        _ ≤ (2 / 3 : ℝ) * t ^ 4 := by linarith [pow_nonneg ht0.le 4]
    have hE2_sum : 0 ≤ E ^ 2 + 2 * t ^ 2 ∧ E ^ 2 + 2 * t ^ 2 ≤ 6 * t ^ 2 := by
      have hE2 : E ^ 2 ≤ 4 * t ^ 2 := by nlinarith
      exact ⟨by positivity, by linarith⟩
    rw [show E ^ 4 - 4 * t ^ 4 = (E ^ 2 - 2 * t ^ 2) * (E ^ 2 + 2 * t ^ 2) by ring,
      abs_mul, abs_of_nonneg hE2_sum.1]
    calc |E ^ 2 - 2 * t ^ 2| * (E ^ 2 + 2 * t ^ 2)
        ≤ ((2 / 3 : ℝ) * t ^ 4) * (6 * t ^ 2) :=
          mul_le_mul hE2_diff hE2_sum.2 hE2_sum.1 (by positivity)
      _ = 4 * t ^ 6 := by ring
  exact ⟨hE0, hE_le, hEu, hE4⟩

private lemma dwellFlip_rescaled_quartic_err {lam t : ℝ} (hlam : 0 < lam) (ht0 : 0 < t) (ht12 : t ≤ 1 / 2) :
    |(Real.cos (lam * SpecialRelativity.E_lat t t) - Real.cos (lam * t) ^ 2) -
      (lam ^ 2 * (1 - lam ^ 2) / 6) * t ^ 4| ≤ (lam ^ 2 + lam ^ 4 + lam ^ 6) * t ^ 6 := by
  set E : ℝ := SpecialRelativity.E_lat t t
  obtain ⟨hE0, hE_le, hEu, hE4⟩ := E_lat_diag_bounds ht0 ht12
  have hb1 := one_sub_cos_taylor4_bound' (lam * E)
  have hb2 := one_sub_cos_taylor4_bound' (2 * lam * t)
  have h1c : (1 - Real.cos (lam * t) ^ 2) = (1 - Real.cos (2 * lam * t)) / 2 := by
    rw [show 2 * lam * t = 2 * (lam * t) by ring, Real.cos_two_mul]
    ring
  have hr1 : |(1 - Real.cos (lam * E)) - ((lam * E) ^ 2 / 2 - (lam * E) ^ 4 / 24)| ≤
      (4 / 45 : ℝ) * lam ^ 6 * t ^ 6 := by
    have hlamE : lam * E ≤ 2 * lam * t := by
      have := mul_le_mul_of_nonneg_left hE_le hlam.le
      linarith
    have hE6 : (lam * E) ^ 6 ≤ (2 * lam * t) ^ 6 :=
      pow_le_pow_left₀ (mul_nonneg hlam.le hE0) hlamE 6
    calc |(1 - Real.cos (lam * E)) - ((lam * E) ^ 2 / 2 - (lam * E) ^ 4 / 24)|
        ≤ (lam * E) ^ 6 / 720 := hb1
      _ ≤ (2 * lam * t) ^ 6 / 720 := div_le_div_of_nonneg_right hE6 (by norm_num)
      _ = (4 / 45 : ℝ) * lam ^ 6 * t ^ 6 := by ring
  have hr2 : |(1 - Real.cos (lam * t) ^ 2) - (lam ^ 2 * t ^ 2 - lam ^ 4 * t ^ 4 / 3)| ≤
      (2 / 45 : ℝ) * lam ^ 6 * t ^ 6 := by
    rw [h1c]
    have hdiv : (1 - Real.cos (2 * lam * t)) / 2 - (lam ^ 2 * t ^ 2 - lam ^ 4 * t ^ 4 / 3) =
        ((1 - Real.cos (2 * lam * t)) - ((2 * lam * t) ^ 2 / 2 - (2 * lam * t) ^ 4 / 24)) / 2 := by
      ring
    rw [hdiv, abs_div, show |(2 : ℝ)| = 2 by norm_num]
    calc |(1 - Real.cos (2 * lam * t)) - ((2 * lam * t) ^ 2 / 2 - (2 * lam * t) ^ 4 / 24)| / 2
        ≤ ((2 * lam * t) ^ 6 / 720) / 2 := div_le_div_of_nonneg_right hb2 (by norm_num)
      _ = (2 / 45 : ℝ) * lam ^ 6 * t ^ 6 := by ring
  have hid : (Real.cos (lam * E) - Real.cos (lam * t) ^ 2) - (lam ^ 2 * (1 - lam ^ 2) / 6) * t ^ 4 =
      ((1 - Real.cos (lam * t) ^ 2) - (lam ^ 2 * t ^ 2 - lam ^ 4 * t ^ 4 / 3)) -
      ((1 - Real.cos (lam * E)) - ((lam * E) ^ 2 / 2 - (lam * E) ^ 4 / 24)) -
      (lam ^ 2 / 2) * (E ^ 2 - (2 * t ^ 2 - t ^ 4 / 3)) +
      (lam ^ 4 / 24) * (E ^ 4 - 4 * t ^ 4) := by
    ring
  rw [hid]
  have hterm3 : |(lam ^ 2 / 2) * (E ^ 2 - (2 * t ^ 2 - t ^ 4 / 3))| ≤ (23 / 45 : ℝ) * lam ^ 2 * t ^ 6 := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc (lam ^ 2 / 2) * |E ^ 2 - (2 * t ^ 2 - t ^ 4 / 3)|
        ≤ (lam ^ 2 / 2) * ((46 / 45 : ℝ) * t ^ 6) := mul_le_mul_of_nonneg_left hEu (by positivity)
      _ = (23 / 45 : ℝ) * lam ^ 2 * t ^ 6 := by ring
  have hterm4 : |(lam ^ 4 / 24) * (E ^ 4 - 4 * t ^ 4)| ≤ (1 / 6 : ℝ) * lam ^ 4 * t ^ 6 := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc (lam ^ 4 / 24) * |E ^ 4 - 4 * t ^ 4|
        ≤ (lam ^ 4 / 24) * (4 * t ^ 6) := mul_le_mul_of_nonneg_left hE4 (by positivity)
      _ = (1 / 6 : ℝ) * lam ^ 4 * t ^ 6 := by ring
  have htA := abs_add_le (((1 - Real.cos (lam * t) ^ 2) - (lam ^ 2 * t ^ 2 - lam ^ 4 * t ^ 4 / 3)) -
      ((1 - Real.cos (lam * E)) - ((lam * E) ^ 2 / 2 - (lam * E) ^ 4 / 24)) -
      (lam ^ 2 / 2) * (E ^ 2 - (2 * t ^ 2 - t ^ 4 / 3)))
      ((lam ^ 4 / 24) * (E ^ 4 - 4 * t ^ 4))
  have htB := abs_sub (((1 - Real.cos (lam * t) ^ 2) - (lam ^ 2 * t ^ 2 - lam ^ 4 * t ^ 4 / 3)) -
      ((1 - Real.cos (lam * E)) - ((lam * E) ^ 2 / 2 - (lam * E) ^ 4 / 24)))
      ((lam ^ 2 / 2) * (E ^ 2 - (2 * t ^ 2 - t ^ 4 / 3)))
  have htC := abs_sub ((1 - Real.cos (lam * t) ^ 2) - (lam ^ 2 * t ^ 2 - lam ^ 4 * t ^ 4 / 3))
      ((1 - Real.cos (lam * E)) - ((lam * E) ^ 2 / 2 - (lam * E) ^ 4 / 24))
  have hl2 : 0 ≤ lam ^ 2 * t ^ 6 := by positivity
  have hl4 : 0 ≤ lam ^ 4 * t ^ 6 := by positivity
  have hl6 : 0 ≤ lam ^ 6 * t ^ 6 := by positivity
  linarith

private lemma dwellFlip_scale_breaking {lam δ : ℝ} (hlam : 0 < lam) (hδ : 0 < δ) :
    (∀ t : ℝ, 0 < t → t < δ →
      Real.cos (lam * SpecialRelativity.E_lat t t) = Real.cos (lam * t) ^ 2) ↔
    lam = 1 := by
  constructor
  · intro hall
    by_contra hne
    have hcoeff_ne : lam ^ 2 * (1 - lam ^ 2) / 6 ≠ 0 := by
      intro h0
      have hfac : lam ^ 2 * (1 - lam ^ 2) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with hl0 | h1l
      · exact hlam.ne' (sq_eq_zero_iff.mp hl0)
      · have hl1 : lam ^ 2 = 1 := by linarith
        rcases sq_eq_one_iff.mp hl1 with rfl | hneg
        · exact hne rfl
        · linarith
    set c : ℝ := |lam ^ 2 * (1 - lam ^ 2) / 6|
    have hc_pos : 0 < c := abs_pos.mpr hcoeff_ne
    set B : ℝ := lam ^ 2 + lam ^ 4 + lam ^ 6
    have hB_pos : 0 < B := by positivity
    set t : ℝ := min (1 / 2) (min (δ / 2) (Real.sqrt (c / (2 * B))))
    have ht_pos : 0 < t := lt_min (by norm_num) (lt_min (by linarith) (Real.sqrt_pos.mpr (by positivity)))
    have ht12 : t ≤ 1 / 2 := min_le_left _ _
    have ht_lt_δ : t < δ := lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_left _ _)) (by linarith)
    have ht_le_sq : t ≤ Real.sqrt (c / (2 * B)) := le_trans (min_le_right _ _) (min_le_right _ _)
    have ht2_le : t ^ 2 ≤ c / (2 * B) := by
      calc t ^ 2 ≤ Real.sqrt (c / (2 * B)) ^ 2 := pow_le_pow_left₀ ht_pos.le ht_le_sq 2
        _ = c / (2 * B) := Real.sq_sqrt (by positivity)
    have herr := dwellFlip_rescaled_quartic_err hlam ht_pos ht12
    rw [hall t ht_pos ht_lt_δ, sub_self, zero_sub, abs_neg, abs_mul,
      abs_of_nonneg (pow_nonneg ht_pos.le 4)] at herr
    have hBt2 : B * t ^ 2 ≤ c / 2 := by
      calc B * t ^ 2 ≤ B * (c / (2 * B)) := mul_le_mul_of_nonneg_left ht2_le hB_pos.le
        _ = c / 2 := by field_simp [hB_pos.ne']
    have hB6 : B * t ^ 6 ≤ (c / 2) * t ^ 4 := by
      calc B * t ^ 6 = (B * t ^ 2) * t ^ 4 := by ring
        _ ≤ (c / 2) * t ^ 4 := mul_le_mul_of_nonneg_right hBt2 (pow_nonneg ht_pos.le 4)
    have hct4 : c * t ^ 4 ≤ (c / 2) * t ^ 4 := le_trans herr hB6
    have ht4_pos : 0 < t ^ 4 := pow_pos ht_pos 4
    nlinarith
  · rintro rfl t _ _
    simpa [one_mul, sq] using (dwellFlip_E_lat_link t t).1

private lemma fccDisp_scale_breaking {lam δ : ℝ} (hlam : 0 < lam) (hδ : 0 < δ) :
    (∀ r : ℝ, 0 < r → r < δ →
      DiscreteCosmology.omegaFCCNorm (lam * r) 0 0 =
        lam * DiscreteCosmology.omegaFCCNorm r 0 0) ↔
    lam = 1 := by
  constructor
  · intro hall
    by_contra hne
    have hcoeff_ne : (lam ^ 3 - lam) / 48 ≠ 0 := by
      intro h0
      have hfac : lam * (lam - 1) * (lam + 1) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with h1 | h2
      · rcases mul_eq_zero.mp h1 with rfl | h11
        · exact hlam.ne' rfl
        · exact hne (sub_eq_zero.mp h11)
      · linarith
    set c : ℝ := |(lam ^ 3 - lam) / 48|
    have hc_pos : 0 < c := abs_pos.mpr hcoeff_ne
    set B : ℝ := (lam ^ 5 + lam) / 3840
    have hB_pos : 0 < B := by positivity
    set r : ℝ := min 1 (min (1 / lam) (min (δ / 2) (Real.sqrt (c / (2 * B)))))
    have hr_pos : 0 < r :=
      lt_min one_pos (lt_min (one_div_pos.mpr hlam) (lt_min (by linarith) (Real.sqrt_pos.mpr (by positivity))))
    have hr_le1 : r ≤ 1 := min_le_left _ _
    have hlam_r_le1 : lam * r ≤ 1 := by
      have hr_lam : r ≤ 1 / lam := le_trans (min_le_right _ _) (min_le_left _ _)
      calc lam * r ≤ lam * (1 / lam) := mul_le_mul_of_nonneg_left hr_lam hlam.le
        _ = 1 := by field_simp [hlam.ne']
    have hr_lt_δ : r < δ :=
      lt_of_le_of_lt (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))) (by linarith)
    have hr_le_sq : r ≤ Real.sqrt (c / (2 * B)) :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
    have hr2_le : r ^ 2 ≤ c / (2 * B) := by
      calc r ^ 2 ≤ Real.sqrt (c / (2 * B)) ^ 2 := pow_le_pow_left₀ hr_pos.le hr_le_sq 2
        _ = c / (2 * B) := Real.sq_sqrt (by positivity)
    have hcmb := DiscreteCosmology.MicrowaveBackground_AdiabaticPlanck_FCC12Bath_And_O3Distortion.2.2.2.2.2.1
    have hpi1 : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
    have hom1 : DiscreteCosmology.omegaFCCNorm r 0 0 = 2 * Real.sin (r / 2) :=
      (hcmb r).2.2.1 hr_pos.le (hr_le1.trans hpi1)
    have hom2 : DiscreteCosmology.omegaFCCNorm (lam * r) 0 0 = 2 * Real.sin (lam * r / 2) :=
      (hcmb (lam * r)).2.2.1 (mul_pos hlam hr_pos).le (hlam_r_le1.trans hpi1)
    have hsin_bd : ∀ y : ℝ, 0 < y → |Real.sin y - (y - y ^ 3 / 6)| ≤ y ^ 5 / 120 := by
      intro y hy
      have hlo : y - y ^ 3 / 6 < Real.sin y := Real.sin_gt_sub_cube hy
      have hhi : Real.sin y < y - y ^ 3 / 6 + y ^ 5 / 120 := by
        let f : ℝ → ℝ := fun t => (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t
        have hcos_lt : ∀ u : ℝ, 0 < u → Real.cos u < 1 - u ^ 2 / 2 + u ^ 4 / 24 := by
          intro u hu
          have hb := one_sub_cos_taylor4_bound' u
          let g : ℝ → ℝ := fun s => 1 - s ^ 2 / 2 + s ^ 4 / 24 - Real.cos s
          have hg : ∀ s : ℝ, HasDerivAt g (Real.sin s - (s - s ^ 3 / 6)) s := by
            intro s
            have h1 : HasDerivAt (fun x : ℝ => 1 - x ^ 2 / 2 + x ^ 4 / 24) (-(2 * s / 2) + 4 * s ^ 3 / 24) s := by
              have h2 := ((hasDerivAt_id' s).pow 2).div_const 2
              have h4 := ((hasDerivAt_id' s).pow 4).div_const 24
              exact (((hasDerivAt_const s (1 : ℝ)).fun_sub h2).fun_add h4).congr_deriv (by norm_num)
            exact (h1.fun_sub (hasDerivAt_id' s).cos).congr_deriv (by ring)
          have hmono : StrictMonoOn g (Set.Ici 0) := by
            apply strictMonoOn_of_deriv_pos (convex_Ici 0) (by unfold g; fun_prop)
            intro s hs; rw [interior_Ici] at hs; rw [(hg s).deriv]; exact sub_pos.mpr (Real.sin_gt_sub_cube hs)
          have h0 : g 0 < g u := hmono (by simp) hu.le hu
          simp only [g, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
            sub_zero, add_zero, Real.cos_zero] at h0
          linarith
        have hf : ∀ s : ℝ, HasDerivAt f ((1 - s ^ 2 / 2 + s ^ 4 / 24) - Real.cos s) s := by
          intro s
          have h1 : HasDerivAt (fun x : ℝ => x - x ^ 3 / 6 + x ^ 5 / 120) (1 - 3 * s ^ 2 / 6 + 5 * s ^ 4 / 120) s := by
            have h3 := ((hasDerivAt_id' s).pow 3).div_const 6
            have h5 := ((hasDerivAt_id' s).pow 5).div_const 120
            exact (((hasDerivAt_id' s).fun_sub h3).fun_add h5).congr_deriv (by norm_num)
          exact (h1.fun_sub (hasDerivAt_id' s).sin).congr_deriv (by ring)
        have hmono : StrictMonoOn f (Set.Ici 0) := by
          apply strictMonoOn_of_deriv_pos (convex_Ici 0) (by unfold f; fun_prop)
          intro s hs; rw [interior_Ici] at hs; rw [(hf s).deriv]; exact sub_pos.mpr (hcos_lt s hs)
        have h0 : f 0 < f y := hmono (by simp) hy.le hy
        simp only [f, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
          sub_zero, add_zero, Real.sin_zero] at h0
        linarith
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hs1 := hsin_bd (r / 2) (by positivity)
    have hs2 := hsin_bd (lam * r / 2) (by positivity)
    have heq : 2 * Real.sin (lam * r / 2) = lam * (2 * Real.sin (r / 2)) := by
      rw [← hom2, ← hom1]; exact hall r hr_pos hr_lt_δ
    have hdiff : ((lam ^ 3 - lam) / 48) * r ^ 3 =
        (Real.sin (lam * r / 2) - (lam * r / 2 - (lam * r / 2) ^ 3 / 6)) -
        lam * (Real.sin (r / 2) - (r / 2 - (r / 2) ^ 3 / 6)) := by
      have heq' : Real.sin (lam * r / 2) = lam * Real.sin (r / 2) := by linarith
      rw [heq']; ring
    have hbd : c * r ^ 3 ≤ B * r ^ 5 := by
      calc c * r ^ 3 = |((lam ^ 3 - lam) / 48) * r ^ 3| := by
              rw [abs_mul, abs_of_nonneg (pow_nonneg hr_pos.le 3)]
        _ = |(Real.sin (lam * r / 2) - (lam * r / 2 - (lam * r / 2) ^ 3 / 6)) -
              lam * (Real.sin (r / 2) - (r / 2 - (r / 2) ^ 3 / 6))| := by rw [hdiff]
        _ ≤ |Real.sin (lam * r / 2) - (lam * r / 2 - (lam * r / 2) ^ 3 / 6)| +
              |lam * (Real.sin (r / 2) - (r / 2 - (r / 2) ^ 3 / 6))| := abs_sub _ _
        _ ≤ (lam * r / 2) ^ 5 / 120 + lam * ((r / 2) ^ 5 / 120) := by
              rw [abs_mul, abs_of_nonneg hlam.le]
              exact add_le_add hs2 (mul_le_mul_of_nonneg_left hs1 hlam.le)
        _ = B * r ^ 5 := by dsimp [B]; ring
    have hBr2 : B * r ^ 2 ≤ c / 2 := by
      calc B * r ^ 2 ≤ B * (c / (2 * B)) := mul_le_mul_of_nonneg_left hr2_le hB_pos.le
        _ = c / 2 := by field_simp [hB_pos.ne']
    have hBr5 : B * r ^ 5 ≤ (c / 2) * r ^ 3 := by
      calc B * r ^ 5 = (B * r ^ 2) * r ^ 3 := by ring
        _ ≤ (c / 2) * r ^ 3 := mul_le_mul_of_nonneg_right hBr2 (pow_nonneg hr_pos.le 3)
    have hr3_pos : 0 < r ^ 3 := pow_pos hr_pos 3
    nlinarith
  · rintro rfl r _ _; simp


/-! ### §2B. Operator-Derived 6-Sector Planck Locking (`Photon.H_JC`, `covHop`, `wightmanDenom`, `nBose`, `spinOpE12`) -/

/-- Off-resonant single-excitation `2 x 2` Jaynes-Cummings Hamiltonian block `H_JC_sector`
on `span{|1, 0⟩, |0, 1⟩}` with unsealed photon quantum `h_EM` and spin quantum `h_spin`. (`reading/established`) -/
noncomputable def H_JC_sector (h_EM h_spin ω g_c : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![((h_EM * ω : ℝ) : ℂ), (g_c : ℂ); (g_c : ℂ), ((h_spin * ω : ℝ) : ℂ)]

/-- Generalized Rabi splitting frequency `Ω = √(((h_EM - h_spin) ω)^2 + 4 g_c^2)`. (`reading/established`) -/
noncomputable def rabiOmega (h_EM h_spin ω g_c : ℝ) : ℝ :=
  Real.sqrt (((h_EM - h_spin) * ω) ^ 2 + 4 * g_c ^ 2)

/-- Exact unitary time-evolution propagator `U_JC_sector = exp(-i t H_JC_sector / h_JC)` for the
off-resonant `2 x 2` Jaynes-Cummings sector. (`reading/established`) -/
noncomputable def U_JC_sector (h_JC h_EM h_spin ω g_c t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let eAvg : ℝ := ((h_EM + h_spin) * ω) / 2
  let delta : ℝ := (h_EM - h_spin) * ω
  let om : ℝ := rabiOmega h_EM h_spin ω g_c
  let ph : ℂ := Complex.exp (-((t * (eAvg / h_JC) : ℝ) : ℂ) * Complex.I)
  let ang : ℝ := om * t / (2 * h_JC)
  let c : ℂ := (Real.cos ang : ℂ)
  let s : ℝ := Real.sin ang
  let dz : ℂ := ((delta / om * s : ℝ) : ℂ)
  let dx : ℂ := ((2 * g_c / om * s : ℝ) : ℂ)
  ph • !![c - Complex.I * dz, -Complex.I * dx; -Complex.I * dx, c + Complex.I * dz]

private lemma H_spin_E12_explicit' (E0 : ℝ) :
    BellAndSpeedLimit.H_spin_E12 E0 = !![(0 : ℂ), 0; 0, (E0 : ℂ)] := by
  obtain ⟨_, _, _, hp0, _, _⟩ :=
    BellAndSpeedLimit.CleanCrystal_BellCHSH_LocalBound_Tsirelson_And_E12Spin_2Sqrt2.2.2.1
  have hp00 : BellAndSpeedLimit.weylPauli2 0 0 0 = 1 := by rw [hp0]; simp
  have hp01 : BellAndSpeedLimit.weylPauli2 0 0 1 = 0 := by rw [hp0]; simp
  have hp10 : BellAndSpeedLimit.weylPauli2 0 1 0 = 0 := by rw [hp0]; simp
  have hp11 : BellAndSpeedLimit.weylPauli2 0 1 1 = -1 := by rw [hp0]; simp
  ext i j
  rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
    simp only [BellAndSpeedLimit.H_spin_E12, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul,
      hp00, hp01, hp10, hp11] <;>
    push_cast <;> ring

private lemma H_JC_sector_matches_H_JC (h_EM h_spin ω g_c : ℝ) :
    Photon.H_JC (h_EM * ω) (h_spin * ω) g_c (Photon.jcKet 1 0) =
      (H_JC_sector h_EM h_spin ω g_c 0 0) • Photon.jcKet 1 0 +
      (H_JC_sector h_EM h_spin ω g_c 1 0) • Photon.jcKet 0 1 ∧
    Photon.H_JC (h_EM * ω) (h_spin * ω) g_c (Photon.jcKet 0 1) =
      (H_JC_sector h_EM h_spin ω g_c 0 1) • Photon.jcKet 1 0 +
      (H_JC_sector h_EM h_spin ω g_c 1 1) • Photon.jcKet 0 1 ∧
    H_JC_sector 1 1 ω g_c = Photon.H_JC_block 0 ω g_c ∧
    (∀ t : ℝ, U_JC_sector 1 1 1 ω g_c t = Photon.U_JC_block 0 ω g_c t) := by
  have happly0 : ∀ (ψ : Photon.JCState) (n : ℕ),
      Photon.H_JC (h_EM * ω) (h_spin * ω) g_c ψ n 0 =
        ((h_EM * ω : ℝ) : ℂ) * (n : ℂ) * ψ n 0 +
          (g_c : ℂ) * (match n with | 0 => 0 | k + 1 => (Real.sqrt ((k + 1 : ℕ) : ℝ) : ℂ) * ψ k 1) := by
    intro ψ n
    simp only [Photon.H_JC, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Photon.numJC,
      Photon.H_spin_action, H_spin_E12_explicit', Photon.aJC, PauliAndOscillator.aOp,
      Photon.aDagJC, PauliAndOscillator.aDagOp, Photon.sigmaPlusJC, Photon.sigmaMinusJC,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    cases n <;> simp [mul_assoc]
  have happly1 : ∀ (ψ : Photon.JCState) (n : ℕ),
      Photon.H_JC (h_EM * ω) (h_spin * ω) g_c ψ n 1 =
        ((h_EM * ω : ℝ) : ℂ) * (n : ℂ) * ψ n 1 + ((h_spin * ω : ℝ) : ℂ) * ψ n 1 +
          (g_c : ℂ) * ((Real.sqrt ((n + 1 : ℕ) : ℝ) : ℂ) * ψ (n + 1) 0) := by
    intro ψ n
    simp only [Photon.H_JC, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Photon.numJC,
      Photon.H_spin_action, H_spin_E12_explicit', Photon.aJC, PauliAndOscillator.aOp,
      Photon.aDagJC, PauliAndOscillator.aDagOp, Photon.sigmaPlusJC, Photon.sigmaMinusJC,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    cases n <;> simp [mul_assoc]
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext m s
    rcases fin2_cases s with rfl | rfl
    · rw [happly0]
      cases m with
      | zero => simp [Photon.jcKet, H_JC_sector]
      | succ k =>
        by_cases hk : k = 0
        · subst hk; simp [Photon.jcKet, H_JC_sector]
        · simp [Photon.jcKet, H_JC_sector, hk]
    · rw [happly1]
      by_cases hm : m = 0
      · subst hm; simp [Photon.jcKet, H_JC_sector]
      · simp [Photon.jcKet, H_JC_sector, hm]
  · ext m s
    rcases fin2_cases s with rfl | rfl
    · rw [happly0]
      cases m with
      | zero => simp [Photon.jcKet, H_JC_sector]
      | succ k =>
        by_cases hk : k = 0
        · subst hk; simp [Photon.jcKet, H_JC_sector]
        · simp [Photon.jcKet, H_JC_sector, hk]
    · rw [happly1]
      by_cases hm : m = 0
      · subst hm; simp [Photon.jcKet, H_JC_sector]
      · simp [Photon.jcKet, H_JC_sector, hm]
  · ext i j
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      simp [H_JC_sector, Photon.H_JC_block]
  · intro t
    have hom_eq : rabiOmega 1 1 ω g_c = 2 * |g_c| := by
      unfold rabiOmega
      rw [show ((1 - 1 : ℝ) * ω) ^ 2 + 4 * g_c ^ 2 = (2 * |g_c|) ^ 2 by
        rw [sub_self, zero_mul, zero_pow (by norm_num), zero_add, mul_pow, sq_abs]; ring]
      exact Real.sqrt_sq (by positivity)
    have hsin_eq : (2 * g_c / rabiOmega 1 1 ω g_c) * Real.sin (rabiOmega 1 1 ω g_c * t / (2 * 1)) =
        Real.sin (g_c * t) := by
      rw [hom_eq]
      rcases lt_trichotomy g_c 0 with hg | rfl | hg
      · rw [abs_of_neg hg]
        have harg : 2 * (-g_c) * t / (2 * 1) = -(g_c * t) := by ring
        have hfac : 2 * g_c / (2 * (-g_c)) = -1 := by field_simp [hg.ne]
        rw [harg, Real.sin_neg, hfac]; ring
      · simp
      · rw [abs_of_pos hg]
        have harg : 2 * g_c * t / (2 * 1) = g_c * t := by ring
        have hfac : 2 * g_c / (2 * g_c) = 1 := by field_simp [hg.ne']
        rw [harg, hfac, one_mul]
    have hcos_eq : Real.cos (rabiOmega 1 1 ω g_c * t / (2 * 1)) = Real.cos (g_c * t) := by
      rw [hom_eq]
      rcases lt_trichotomy g_c 0 with hg | rfl | hg
      · rw [abs_of_neg hg]
        rw [show 2 * (-g_c) * t / (2 * 1) = -(g_c * t) by ring, Real.cos_neg]
      · simp
      · rw [abs_of_pos hg, show 2 * g_c * t / (2 * 1) = g_c * t by ring]
    have hph : Complex.exp (-((t * (((1 + 1 : ℝ) * ω) / 2 / 1) : ℝ) : ℂ) * Complex.I) =
        Complex.exp (-((t * (ω * ((0 + 1 : ℕ) : ℝ)) : ℝ) : ℂ) * Complex.I) := by
      congr 1; push_cast; ring
    have hsqrt0 : g_c * Real.sqrt ((0 + 1 : ℕ) : ℝ) * t = g_c * t := by simp
    ext i j
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      simp only [U_JC_sector, Photon.U_JC_block, Matrix.smul_apply, smul_eq_mul,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hcos_eq, hsin_eq, hsqrt0,
        sub_self, zero_mul, zero_div, Complex.ofReal_zero, mul_zero, sub_zero, add_zero] <;>
      rw [hph]

private lemma su2_mat_entry_00 (ph : ℂ) (c dz dx : ℝ)
    (hph : (starRingEnd ℂ) ph * ph = 1) (hcs : c ^ 2 + dz ^ 2 + dx ^ 2 = 1) :
    (starRingEnd ℂ) (ph * ((c : ℂ) - Complex.I * (dz : ℂ))) * (ph * ((c : ℂ) - Complex.I * (dz : ℂ))) +
      (starRingEnd ℂ) (ph * (-Complex.I * (dx : ℂ))) * (ph * (-Complex.I * (dx : ℂ))) = 1 := by
  have hc : (starRingEnd ℂ) (ph * ((c : ℂ) - Complex.I * (dz : ℂ))) =
      (starRingEnd ℂ) ph * ((c : ℂ) + Complex.I * (dz : ℂ)) := by
    simp only [map_mul, map_sub, Complex.conj_I, Complex.conj_ofReal]; ring
  have hx : (starRingEnd ℂ) (ph * (-Complex.I * (dx : ℂ))) =
      (starRingEnd ℂ) ph * (Complex.I * (dx : ℂ)) := by
    simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]; ring
  have h1 : ((c : ℂ) + Complex.I * (dz : ℂ)) * ((c : ℂ) - Complex.I * (dz : ℂ)) +
      (Complex.I * (dx : ℂ)) * (-Complex.I * (dx : ℂ)) = ((c ^ 2 + dz ^ 2 + dx ^ 2 : ℝ) : ℂ) := by
    push_cast
    linear_combination -((dz : ℂ) ^ 2 + (dx : ℂ) ^ 2) * Complex.I_mul_I
  rw [hc, hx]
  calc _ = ((starRingEnd ℂ) ph * ph) *
          (((c : ℂ) + Complex.I * (dz : ℂ)) * ((c : ℂ) - Complex.I * (dz : ℂ)) +
            (Complex.I * (dx : ℂ)) * (-Complex.I * (dx : ℂ))) := by ring
    _ = 1 * ((c ^ 2 + dz ^ 2 + dx ^ 2 : ℝ) : ℂ) := by rw [hph, h1]
    _ = 1 := by rw [one_mul, hcs, Complex.ofReal_one]

private lemma su2_mat_entry_01 (ph : ℂ) (c dz dx : ℝ) :
    (starRingEnd ℂ) (ph * ((c : ℂ) - Complex.I * (dz : ℂ))) * (ph * (-Complex.I * (dx : ℂ))) +
      (starRingEnd ℂ) (ph * (-Complex.I * (dx : ℂ))) * (ph * ((c : ℂ) + Complex.I * (dz : ℂ))) = 0 := by
  have hc : (starRingEnd ℂ) (ph * ((c : ℂ) - Complex.I * (dz : ℂ))) =
      (starRingEnd ℂ) ph * ((c : ℂ) + Complex.I * (dz : ℂ)) := by
    simp only [map_mul, map_sub, Complex.conj_I, Complex.conj_ofReal]; ring
  have hx : (starRingEnd ℂ) (ph * (-Complex.I * (dx : ℂ))) =
      (starRingEnd ℂ) ph * (Complex.I * (dx : ℂ)) := by
    simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]; ring
  rw [hc, hx]
  ring

private lemma su2_mat_entry_10 (ph : ℂ) (c dz dx : ℝ) :
    (starRingEnd ℂ) (ph * (-Complex.I * (dx : ℂ))) * (ph * ((c : ℂ) - Complex.I * (dz : ℂ))) +
      (starRingEnd ℂ) (ph * ((c : ℂ) + Complex.I * (dz : ℂ))) * (ph * (-Complex.I * (dx : ℂ))) = 0 := by
  have hc : (starRingEnd ℂ) (ph * ((c : ℂ) + Complex.I * (dz : ℂ))) =
      (starRingEnd ℂ) ph * ((c : ℂ) - Complex.I * (dz : ℂ)) := by
    simp only [map_mul, map_add, Complex.conj_I, Complex.conj_ofReal]; ring
  have hx : (starRingEnd ℂ) (ph * (-Complex.I * (dx : ℂ))) =
      (starRingEnd ℂ) ph * (Complex.I * (dx : ℂ)) := by
    simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]; ring
  rw [hc, hx]
  ring

private lemma su2_mat_entry_11 (ph : ℂ) (c dz dx : ℝ)
    (hph : (starRingEnd ℂ) ph * ph = 1) (hcs : c ^ 2 + dz ^ 2 + dx ^ 2 = 1) :
    (starRingEnd ℂ) (ph * (-Complex.I * (dx : ℂ))) * (ph * (-Complex.I * (dx : ℂ))) +
      (starRingEnd ℂ) (ph * ((c : ℂ) + Complex.I * (dz : ℂ))) * (ph * ((c : ℂ) + Complex.I * (dz : ℂ))) = 1 := by
  have hc : (starRingEnd ℂ) (ph * ((c : ℂ) + Complex.I * (dz : ℂ))) =
      (starRingEnd ℂ) ph * ((c : ℂ) - Complex.I * (dz : ℂ)) := by
    simp only [map_mul, map_add, Complex.conj_I, Complex.conj_ofReal]; ring
  have hx : (starRingEnd ℂ) (ph * (-Complex.I * (dx : ℂ))) =
      (starRingEnd ℂ) ph * (Complex.I * (dx : ℂ)) := by
    simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]; ring
  have h1 : (Complex.I * (dx : ℂ)) * (-Complex.I * (dx : ℂ)) +
      ((c : ℂ) - Complex.I * (dz : ℂ)) * ((c : ℂ) + Complex.I * (dz : ℂ)) = ((c ^ 2 + dz ^ 2 + dx ^ 2 : ℝ) : ℂ) := by
    push_cast
    linear_combination -((dz : ℂ) ^ 2 + (dx : ℂ) ^ 2) * Complex.I_mul_I
  rw [hc, hx]
  calc _ = ((starRingEnd ℂ) ph * ph) *
          ((Complex.I * (dx : ℂ)) * (-Complex.I * (dx : ℂ)) +
            ((c : ℂ) - Complex.I * (dz : ℂ)) * ((c : ℂ) + Complex.I * (dz : ℂ))) := by ring
    _ = 1 * ((c ^ 2 + dz ^ 2 + dx ^ 2 : ℝ) : ℂ) := by rw [hph, h1]
    _ = 1 := by rw [one_mul, hcs, Complex.ofReal_one]

private lemma su2_mat_unitary_mul (ph : ℂ) (c dz dx : ℝ)
    (hph : (starRingEnd ℂ) ph * ph = 1) (hcs : c ^ 2 + dz ^ 2 + dx ^ 2 = 1) :
    let U : Matrix (Fin 2) (Fin 2) ℂ :=
      ph • !![(c : ℂ) - Complex.I * (dz : ℂ), -Complex.I * (dx : ℂ);
              -Complex.I * (dx : ℂ), (c : ℂ) + Complex.I * (dz : ℂ)]
    Uᴴ * U = 1 := by
  intro U
  ext i j
  rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
    simp only [U, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.star_def]
  · simp only [Matrix.one_apply_eq]
    exact su2_mat_entry_00 ph c dz dx hph hcs
  · simp only [Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1)]
    exact su2_mat_entry_01 ph c dz dx
  · simp only [Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)]
    exact su2_mat_entry_10 ph c dz dx
  · simp only [Matrix.one_apply_eq]
    exact su2_mat_entry_11 ph c dz dx hph hcs

private lemma U_JC_sector_unitary_and_ode {h_JC h_EM h_spin ω g_c t : ℝ} (hh : h_JC ≠ 0) :
    (H_JC_sector h_EM h_spin ω g_c)ᴴ = H_JC_sector h_EM h_spin ω g_c ∧
    (U_JC_sector h_JC h_EM h_spin ω g_c t)ᴴ * U_JC_sector h_JC h_EM h_spin ω g_c t = 1 ∧
    U_JC_sector h_JC h_EM h_spin ω g_c t * (U_JC_sector h_JC h_EM h_spin ω g_c t)ᴴ = 1 ∧
    U_JC_sector h_JC h_EM h_spin ω g_c 0 = 1 ∧
    HasDerivAt (fun s => U_JC_sector h_JC h_EM h_spin ω g_c s)
      ((-Complex.I / (h_JC : ℂ)) • (H_JC_sector h_EM h_spin ω g_c * U_JC_sector h_JC h_EM h_spin ω g_c t)) t := by
  set eAvg : ℝ := ((h_EM + h_spin) * ω) / 2
  set delta : ℝ := (h_EM - h_spin) * ω
  set om : ℝ := rabiOmega h_EM h_spin ω g_c
  have hH_herm : (H_JC_sector h_EM h_spin ω g_c)ᴴ = H_JC_sector h_EM h_spin ω g_c := by
    ext i j
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;> simp [H_JC_sector]
  have hU0 : U_JC_sector h_JC h_EM h_spin ω g_c 0 = 1 := by
    ext i j
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;> simp [U_JC_sector]
  have hom_sq : om ^ 2 = delta ^ 2 + 4 * g_c ^ 2 := by
    dsimp [om, rabiOmega, delta]
    exact Real.sq_sqrt (by positivity)
  have hcs_real : ∀ s : ℝ,
      Real.cos (om * s / (2 * h_JC)) ^ 2 +
      (delta / om * Real.sin (om * s / (2 * h_JC))) ^ 2 +
      (2 * g_c / om * Real.sin (om * s / (2 * h_JC))) ^ 2 = 1 := by
    intro s
    by_cases hom0 : om = 0
    · have h0 : delta ^ 2 + 4 * g_c ^ 2 = 0 := by rw [← hom_sq, hom0]; norm_num
      have hd0 : delta = 0 := by nlinarith [sq_nonneg delta, sq_nonneg g_c]
      have hg0 : g_c = 0 := by nlinarith [sq_nonneg delta, sq_nonneg g_c]
      simp [hom0, hd0, hg0]
    · have h1 : (delta / om) ^ 2 + (2 * g_c / om) ^ 2 = 1 := by
        have hom2 : om ^ 2 ≠ 0 := pow_ne_zero 2 hom0
        calc (delta / om) ^ 2 + (2 * g_c / om) ^ 2
            = (delta ^ 2 + 4 * g_c ^ 2) / om ^ 2 := by ring
          _ = om ^ 2 / om ^ 2 := by rw [hom_sq]
          _ = 1 := div_self hom2
      calc Real.cos (om * s / (2 * h_JC)) ^ 2 +
            (delta / om * Real.sin (om * s / (2 * h_JC))) ^ 2 +
            (2 * g_c / om * Real.sin (om * s / (2 * h_JC))) ^ 2
          = Real.cos (om * s / (2 * h_JC)) ^ 2 +
              ((delta / om) ^ 2 + (2 * g_c / om) ^ 2) * Real.sin (om * s / (2 * h_JC)) ^ 2 := by ring
        _ = Real.cos (om * s / (2 * h_JC)) ^ 2 + Real.sin (om * s / (2 * h_JC)) ^ 2 := by rw [h1, one_mul]
        _ = 1 := Real.cos_sq_add_sin_sq _
  have hph_unit : ∀ a : ℝ, (starRingEnd ℂ) (Complex.exp (-((a : ℝ) : ℂ) * Complex.I)) *
      Complex.exp (-((a : ℝ) : ℂ) * Complex.I) = 1 := by
    intro a
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
      show -((a : ℝ) : ℂ) * Complex.I = ((-a : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
    norm_num
  have hUl : (U_JC_sector h_JC h_EM h_spin ω g_c t)ᴴ * U_JC_sector h_JC h_EM h_spin ω g_c t = 1 := by
    unfold U_JC_sector
    exact su2_mat_unitary_mul _ _ _ _ (hph_unit (t * (eAvg / h_JC))) (hcs_real t)
  have hUr : U_JC_sector h_JC h_EM h_spin ω g_c t * (U_JC_sector h_JC h_EM h_spin ω g_c t)ᴴ = 1 :=
    mul_eq_one_comm.mp hUl
  have hode : HasDerivAt (fun s => U_JC_sector h_JC h_EM h_spin ω g_c s)
      ((-Complex.I / (h_JC : ℂ)) • (H_JC_sector h_EM h_spin ω g_c * U_JC_sector h_JC h_EM h_spin ω g_c t)) t := by
    have hph := exp_neg_mul_I_hasDerivAt (eAvg / h_JC) t
    have hchc : (h_JC : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
    have hc : HasDerivAt (fun s : ℝ => (Real.cos (om * s / (2 * h_JC)) : ℂ))
        (-(((om / (2 * h_JC) * Real.sin (om * t / (2 * h_JC))) : ℝ) : ℂ)) t := by
      have hr : HasDerivAt (fun s : ℝ => Real.cos (om / (2 * h_JC) * s))
          (-Real.sin (om / (2 * h_JC) * t) * (om / (2 * h_JC))) t := by
        simpa [mul_one] using ((hasDerivAt_id' t).const_mul (om / (2 * h_JC))).cos
      have hr' : HasDerivAt (fun s : ℝ => Real.cos (om * s / (2 * h_JC)))
          (-Real.sin (om * t / (2 * h_JC)) * (om / (2 * h_JC))) t := by
        rw [show (fun s : ℝ => Real.cos (om * s / (2 * h_JC))) =
              (fun s : ℝ => Real.cos (om / (2 * h_JC) * s)) by funext s; congr 1; ring,
          show om * t / (2 * h_JC) = om / (2 * h_JC) * t by ring]
        exact hr
      convert hr'.ofReal_comp using 1
      push_cast; ring
    have hs_sin : HasDerivAt (fun s : ℝ => Real.sin (om * s / (2 * h_JC)))
        (Real.cos (om * t / (2 * h_JC)) * (om / (2 * h_JC))) t := by
      have hr : HasDerivAt (fun s : ℝ => Real.sin (om / (2 * h_JC) * s))
          (Real.cos (om / (2 * h_JC) * t) * (om / (2 * h_JC))) t := by
        simpa [mul_one] using ((hasDerivAt_id' t).const_mul (om / (2 * h_JC))).sin
      rw [show (fun s : ℝ => Real.sin (om * s / (2 * h_JC))) =
            (fun s : ℝ => Real.sin (om / (2 * h_JC) * s)) by funext s; congr 1; ring,
        show om * t / (2 * h_JC) = om / (2 * h_JC) * t by ring]
      exact hr
    by_cases hom0 : om = 0
    · have h0 : delta ^ 2 + 4 * g_c ^ 2 = 0 := by rw [← hom_sq, hom0]; norm_num
      have hd0 : delta = 0 := by nlinarith [sq_nonneg delta, sq_nonneg g_c]
      have hg0 : g_c = 0 := by nlinarith [sq_nonneg delta, sq_nonneg g_c]
      have hEmSp : h_EM * ω = eAvg := by dsimp [eAvg]; linarith [show h_EM * ω - h_spin * ω = 0 by dsimp [delta] at hd0; linarith]
      have hSpEm : h_spin * ω = eAvg := by linarith
      have hcomp : ∀ i j : Fin 2, HasDerivAt (fun s => U_JC_sector h_JC h_EM h_spin ω g_c s i j)
          (((-Complex.I / (h_JC : ℂ)) • (H_JC_sector h_EM h_spin ω g_c * U_JC_sector h_JC h_EM h_spin ω g_c t)) i j) t := by
        intro i j
        rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
        · have hfn : (fun s => U_JC_sector h_JC h_EM h_spin ω g_c s 0 0) =
              (fun s => Complex.exp (-((s * (eAvg / h_JC) : ℝ) : ℂ) * Complex.I)) := by
            funext s
            unfold U_JC_sector
            change Complex.exp (-((s * (eAvg / h_JC) : ℝ) : ℂ) * Complex.I) *
                ((Real.cos (om * s / (2 * h_JC)) : ℂ) -
                  Complex.I * ((delta / om * Real.sin (om * s / (2 * h_JC)) : ℝ) : ℂ)) =
              Complex.exp (-((s * (eAvg / h_JC) : ℝ) : ℂ) * Complex.I)
            rw [hom0, hd0]
            simp [Real.cos_zero, Real.sin_zero]
          rw [hfn]
          refine hph.congr_deriv ?_
          have hu00 : U_JC_sector h_JC h_EM h_spin ω g_c t 0 0 =
              Complex.exp (-((t * (eAvg / h_JC) : ℝ) : ℂ) * Complex.I) := congrFun hfn t
          have hu10 : U_JC_sector h_JC h_EM h_spin ω g_c t 1 0 = 0 := by
            simp [U_JC_sector, hg0]
          rw [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two, hu00, hu10]
          simp only [H_JC_sector, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            hEmSp, hg0, Complex.ofReal_zero, zero_mul, add_zero]
          push_cast; ring
        · have hfn : (fun s => U_JC_sector h_JC h_EM h_spin ω g_c s 0 1) = fun _ => 0 := by
            funext s; simp [U_JC_sector, hg0]
          rw [hfn]
          convert hasDerivAt_const t (0 : ℂ) using 1
          simp [U_JC_sector, H_JC_sector, hg0]
        · have hfn : (fun s => U_JC_sector h_JC h_EM h_spin ω g_c s 1 0) = fun _ => 0 := by
            funext s; simp [U_JC_sector, hg0]
          rw [hfn]
          convert hasDerivAt_const t (0 : ℂ) using 1
          simp [U_JC_sector, H_JC_sector, hg0]
        · have hfn : (fun s => U_JC_sector h_JC h_EM h_spin ω g_c s 1 1) =
              (fun s => Complex.exp (-((s * (eAvg / h_JC) : ℝ) : ℂ) * Complex.I)) := by
            funext s
            unfold U_JC_sector
            change Complex.exp (-((s * (eAvg / h_JC) : ℝ) : ℂ) * Complex.I) *
                ((Real.cos (om * s / (2 * h_JC)) : ℂ) +
                  Complex.I * ((delta / om * Real.sin (om * s / (2 * h_JC)) : ℝ) : ℂ)) =
              Complex.exp (-((s * (eAvg / h_JC) : ℝ) : ℂ) * Complex.I)
            rw [hom0, hd0]
            simp [Real.cos_zero, Real.sin_zero]
          rw [hfn]
          refine hph.congr_deriv ?_
          have hu01 : U_JC_sector h_JC h_EM h_spin ω g_c t 0 1 = 0 := by
            simp [U_JC_sector, hg0]
          have hu11 : U_JC_sector h_JC h_EM h_spin ω g_c t 1 1 =
              Complex.exp (-((t * (eAvg / h_JC) : ℝ) : ℂ) * Complex.I) := congrFun hfn t
          rw [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two, hu01, hu11]
          simp only [H_JC_sector, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            hSpEm, hg0, Complex.ofReal_zero, zero_mul, zero_add]
          push_cast; ring
      exact hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => hcomp i j
    · have hdz : HasDerivAt (fun s : ℝ => ((delta / om * Real.sin (om * s / (2 * h_JC)) : ℝ) : ℂ))
          (((delta / (2 * h_JC) * Real.cos (om * t / (2 * h_JC)) : ℝ) : ℂ)) t := by
        have hr := (hs_sin.const_mul (delta / om)).ofReal_comp
        convert hr using 1
        congr 1; field_simp [hom0, hh]
      have hdx : HasDerivAt (fun s : ℝ => ((2 * g_c / om * Real.sin (om * s / (2 * h_JC)) : ℝ) : ℂ))
          (((g_c / h_JC * Real.cos (om * t / (2 * h_JC)) : ℝ) : ℂ)) t := by
        have hr := (hs_sin.const_mul (2 * g_c / om)).ofReal_comp
        convert hr using 1
        congr 1; field_simp [hom0, hh]
      have hph_c := hph
      have hmul_c := hc.fun_sub (hdz.const_mul Complex.I)
      have hmul_p := hc.fun_add (hdz.const_mul Complex.I)
      have hmul_x := hdx.const_mul (-Complex.I)
      have hcs : (om : ℂ) ^ 2 = (delta : ℂ) ^ 2 + 4 * (g_c : ℂ) ^ 2 := by
        exact_mod_cast hom_sq
      have hcom : (om : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hom0
      have h00_alg : ∀ (ph : ℂ) (c s : ℝ),
          (-(eAvg / h_JC : ℝ) : ℂ) * Complex.I * ph *
              ((c : ℂ) - Complex.I * ((delta / om * s : ℝ) : ℂ)) +
            ph * ((-((om / (2 * h_JC) * s : ℝ) : ℂ)) -
              Complex.I * ((delta / (2 * h_JC) * c : ℝ) : ℂ)) =
          (-Complex.I / (h_JC : ℂ)) *
            (((h_EM * ω : ℝ) : ℂ) * (ph * ((c : ℂ) - Complex.I * ((delta / om * s : ℝ) : ℂ))) +
              (g_c : ℂ) * (ph * (-Complex.I * ((2 * g_c / om * s : ℝ) : ℂ)))) := by
        intro ph c s
        have hEm : h_EM * ω = eAvg + delta / 2 := by dsimp [eAvg, delta]; ring
        have hinner :
            (-(eAvg / h_JC : ℝ) : ℂ) * Complex.I * ((c : ℂ) - Complex.I * ((delta / om * s : ℝ) : ℂ)) +
              ((-((om / (2 * h_JC) * s : ℝ) : ℂ)) - Complex.I * ((delta / (2 * h_JC) * c : ℝ) : ℂ)) =
            (-Complex.I / (h_JC : ℂ)) *
              (((h_EM * ω : ℝ) : ℂ) * ((c : ℂ) - Complex.I * ((delta / om * s : ℝ) : ℂ)) +
                (g_c : ℂ) * (-Complex.I * ((2 * g_c / om * s : ℝ) : ℂ))) := by
          rw [hEm]
          push_cast
          field_simp [hchc, hcom]
          rw [← sub_eq_zero]
          ring_nf
          simp only [Complex.I_sq]
          ring_nf
          rw [hcs]
          ring
        calc _ = ph * ((-(eAvg / h_JC : ℝ) : ℂ) * Complex.I *
              ((c : ℂ) - Complex.I * ((delta / om * s : ℝ) : ℂ)) +
              ((-((om / (2 * h_JC) * s : ℝ) : ℂ)) - Complex.I * ((delta / (2 * h_JC) * c : ℝ) : ℂ))) := by
                ring
          _ = ph * ((-Complex.I / (h_JC : ℂ)) *
              (((h_EM * ω : ℝ) : ℂ) * ((c : ℂ) - Complex.I * ((delta / om * s : ℝ) : ℂ)) +
                (g_c : ℂ) * (-Complex.I * ((2 * g_c / om * s : ℝ) : ℂ)))) := by rw [hinner]
          _ = _ := by ring
      have h01_alg : ∀ (ph : ℂ) (c s : ℝ),
          (-(eAvg / h_JC : ℝ) : ℂ) * Complex.I * ph *
              (-Complex.I * ((2 * g_c / om * s : ℝ) : ℂ)) +
            ph * (-Complex.I * ((g_c / h_JC * c : ℝ) : ℂ)) =
          (-Complex.I / (h_JC : ℂ)) *
            (((h_EM * ω : ℝ) : ℂ) * (ph * (-Complex.I * ((2 * g_c / om * s : ℝ) : ℂ))) +
              (g_c : ℂ) * (ph * ((c : ℂ) + Complex.I * ((delta / om * s : ℝ) : ℂ)))) := by
        intro ph c s
        have hEm : h_EM * ω = eAvg + delta / 2 := by dsimp [eAvg, delta]; ring
        have hinner :
            (-(eAvg / h_JC : ℝ) : ℂ) * Complex.I * (-Complex.I * ((2 * g_c / om * s : ℝ) : ℂ)) +
              (-Complex.I * ((g_c / h_JC * c : ℝ) : ℂ)) =
            (-Complex.I / (h_JC : ℂ)) *
              (((h_EM * ω : ℝ) : ℂ) * (-Complex.I * ((2 * g_c / om * s : ℝ) : ℂ)) +
                (g_c : ℂ) * ((c : ℂ) + Complex.I * ((delta / om * s : ℝ) : ℂ))) := by
          rw [hEm]
          apply Complex.ext
          · simp [Complex.div_re, Complex.div_im, Complex.normSq_apply]
            field_simp [hh, hom0]; ring
          · simp [Complex.div_re, Complex.div_im, Complex.normSq_apply]
            ring
        calc _ = ph * ((-(eAvg / h_JC : ℝ) : ℂ) * Complex.I *
              (-Complex.I * ((2 * g_c / om * s : ℝ) : ℂ)) +
              (-Complex.I * ((g_c / h_JC * c : ℝ) : ℂ))) := by ring
          _ = ph * ((-Complex.I / (h_JC : ℂ)) *
              (((h_EM * ω : ℝ) : ℂ) * (-Complex.I * ((2 * g_c / om * s : ℝ) : ℂ)) +
                (g_c : ℂ) * ((c : ℂ) + Complex.I * ((delta / om * s : ℝ) : ℂ)))) := by rw [hinner]
          _ = _ := by ring
      have h10_alg : ∀ (ph : ℂ) (c s : ℝ),
          (-(eAvg / h_JC : ℝ) : ℂ) * Complex.I * ph *
              (-Complex.I * ((2 * g_c / om * s : ℝ) : ℂ)) +
            ph * (-Complex.I * ((g_c / h_JC * c : ℝ) : ℂ)) =
          (-Complex.I / (h_JC : ℂ)) *
            ((g_c : ℂ) * (ph * ((c : ℂ) - Complex.I * ((delta / om * s : ℝ) : ℂ))) +
              ((h_spin * ω : ℝ) : ℂ) * (ph * (-Complex.I * ((2 * g_c / om * s : ℝ) : ℂ)))) := by
        intro ph c s
        have hSp : h_spin * ω = eAvg - delta / 2 := by dsimp [eAvg, delta]; ring
        have hinner :
            (-(eAvg / h_JC : ℝ) : ℂ) * Complex.I * (-Complex.I * ((2 * g_c / om * s : ℝ) : ℂ)) +
              (-Complex.I * ((g_c / h_JC * c : ℝ) : ℂ)) =
            (-Complex.I / (h_JC : ℂ)) *
              ((g_c : ℂ) * ((c : ℂ) - Complex.I * ((delta / om * s : ℝ) : ℂ)) +
                ((h_spin * ω : ℝ) : ℂ) * (-Complex.I * ((2 * g_c / om * s : ℝ) : ℂ))) := by
          rw [hSp]
          apply Complex.ext
          · simp [Complex.div_re, Complex.div_im, Complex.normSq_apply]
            field_simp [hh, hom0]; ring
          · simp [Complex.div_re, Complex.div_im, Complex.normSq_apply]
            ring
        calc _ = ph * ((-(eAvg / h_JC : ℝ) : ℂ) * Complex.I *
              (-Complex.I * ((2 * g_c / om * s : ℝ) : ℂ)) +
              (-Complex.I * ((g_c / h_JC * c : ℝ) : ℂ))) := by ring
          _ = ph * ((-Complex.I / (h_JC : ℂ)) *
              ((g_c : ℂ) * ((c : ℂ) - Complex.I * ((delta / om * s : ℝ) : ℂ)) +
                ((h_spin * ω : ℝ) : ℂ) * (-Complex.I * ((2 * g_c / om * s : ℝ) : ℂ)))) := by rw [hinner]
          _ = _ := by ring
      have h11_alg : ∀ (ph : ℂ) (c s : ℝ),
          (-(eAvg / h_JC : ℝ) : ℂ) * Complex.I * ph *
              ((c : ℂ) + Complex.I * ((delta / om * s : ℝ) : ℂ)) +
            ph * ((-((om / (2 * h_JC) * s : ℝ) : ℂ)) +
              Complex.I * ((delta / (2 * h_JC) * c : ℝ) : ℂ)) =
          (-Complex.I / (h_JC : ℂ)) *
            ((g_c : ℂ) * (ph * (-Complex.I * ((2 * g_c / om * s : ℝ) : ℂ))) +
              ((h_spin * ω : ℝ) : ℂ) * (ph * ((c : ℂ) + Complex.I * ((delta / om * s : ℝ) : ℂ)))) := by
        intro ph c s
        have hSp : h_spin * ω = eAvg - delta / 2 := by dsimp [eAvg, delta]; ring
        have hinner :
            (-(eAvg / h_JC : ℝ) : ℂ) * Complex.I * ((c : ℂ) + Complex.I * ((delta / om * s : ℝ) : ℂ)) +
              ((-((om / (2 * h_JC) * s : ℝ) : ℂ)) + Complex.I * ((delta / (2 * h_JC) * c : ℝ) : ℂ)) =
            (-Complex.I / (h_JC : ℂ)) *
              ((g_c : ℂ) * (-Complex.I * ((2 * g_c / om * s : ℝ) : ℂ)) +
                ((h_spin * ω : ℝ) : ℂ) * ((c : ℂ) + Complex.I * ((delta / om * s : ℝ) : ℂ))) := by
          rw [hSp]
          push_cast
          field_simp [hchc, hcom]
          rw [← sub_eq_zero]
          ring_nf
          simp only [Complex.I_sq]
          ring_nf
          rw [hcs]
          ring
        calc _ = ph * ((-(eAvg / h_JC : ℝ) : ℂ) * Complex.I *
              ((c : ℂ) + Complex.I * ((delta / om * s : ℝ) : ℂ)) +
              ((-((om / (2 * h_JC) * s : ℝ) : ℂ)) + Complex.I * ((delta / (2 * h_JC) * c : ℝ) : ℂ))) := by
                ring
          _ = ph * ((-Complex.I / (h_JC : ℂ)) *
              ((g_c : ℂ) * (-Complex.I * ((2 * g_c / om * s : ℝ) : ℂ)) +
                ((h_spin * ω : ℝ) : ℂ) * ((c : ℂ) + Complex.I * ((delta / om * s : ℝ) : ℂ)))) := by rw [hinner]
          _ = _ := by ring
      have hcomp : ∀ i j : Fin 2, HasDerivAt (fun s => U_JC_sector h_JC h_EM h_spin ω g_c s i j)
          (((-Complex.I / (h_JC : ℂ)) • (H_JC_sector h_EM h_spin ω g_c * U_JC_sector h_JC h_EM h_spin ω g_c t)) i j) t := by
        intro i j
        rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
        · have hfn : (fun s => U_JC_sector h_JC h_EM h_spin ω g_c s 0 0) =
              (fun s => Complex.exp (-((s * (eAvg / h_JC) : ℝ) : ℂ) * Complex.I) *
                ((Real.cos (om * s / (2 * h_JC)) : ℂ) -
                  Complex.I * ((delta / om * Real.sin (om * s / (2 * h_JC)) : ℝ) : ℂ))) :=
            funext fun s => by simp [U_JC_sector, eAvg, delta, om]
          rw [hfn]
          refine (hph_c.fun_mul hmul_c).congr_deriv ?_
          simp only [U_JC_sector, H_JC_sector, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two,
            smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
          have halg := h00_alg (Complex.exp (-((t * (eAvg / h_JC) : ℝ) : ℂ) * Complex.I))
            (Real.cos (om * t / (2 * h_JC))) (Real.sin (om * t / (2 * h_JC)))
          dsimp only [eAvg, delta, om] at halg ⊢
          push_cast at halg ⊢
          linear_combination halg
        · have hfn : (fun s => U_JC_sector h_JC h_EM h_spin ω g_c s 0 1) =
              (fun s => Complex.exp (-((s * (eAvg / h_JC) : ℝ) : ℂ) * Complex.I) *
                (-Complex.I * ((2 * g_c / om * Real.sin (om * s / (2 * h_JC)) : ℝ) : ℂ))) :=
            funext fun s => by simp [U_JC_sector, eAvg, om]
          rw [hfn]
          refine (hph_c.fun_mul hmul_x).congr_deriv ?_
          simp only [U_JC_sector, H_JC_sector, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two,
            smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
          have halg := h01_alg (Complex.exp (-((t * (eAvg / h_JC) : ℝ) : ℂ) * Complex.I))
            (Real.cos (om * t / (2 * h_JC))) (Real.sin (om * t / (2 * h_JC)))
          dsimp only [eAvg, delta, om] at halg ⊢
          push_cast at halg ⊢
          linear_combination halg
        · have hfn : (fun s => U_JC_sector h_JC h_EM h_spin ω g_c s 1 0) =
              (fun s => Complex.exp (-((s * (eAvg / h_JC) : ℝ) : ℂ) * Complex.I) *
                (-Complex.I * ((2 * g_c / om * Real.sin (om * s / (2 * h_JC)) : ℝ) : ℂ))) :=
            funext fun s => by simp [U_JC_sector, eAvg, om]
          rw [hfn]
          refine (hph_c.fun_mul hmul_x).congr_deriv ?_
          simp only [U_JC_sector, H_JC_sector, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two,
            smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
          have halg := h10_alg (Complex.exp (-((t * (eAvg / h_JC) : ℝ) : ℂ) * Complex.I))
            (Real.cos (om * t / (2 * h_JC))) (Real.sin (om * t / (2 * h_JC)))
          dsimp only [eAvg, delta, om] at halg ⊢
          push_cast at halg ⊢
          linear_combination halg
        · have hfn : (fun s => U_JC_sector h_JC h_EM h_spin ω g_c s 1 1) =
              (fun s => Complex.exp (-((s * (eAvg / h_JC) : ℝ) : ℂ) * Complex.I) *
                ((Real.cos (om * s / (2 * h_JC)) : ℂ) +
                  Complex.I * ((delta / om * Real.sin (om * s / (2 * h_JC)) : ℝ) : ℂ))) :=
            funext fun s => by simp [U_JC_sector, eAvg, delta, om]
          rw [hfn]
          refine (hph_c.fun_mul hmul_p).congr_deriv ?_
          simp only [U_JC_sector, H_JC_sector, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two,
            smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
          have halg := h11_alg (Complex.exp (-((t * (eAvg / h_JC) : ℝ) : ℂ) * Complex.I))
            (Real.cos (om * t / (2 * h_JC))) (Real.sin (om * t / (2 * h_JC)))
          dsimp only [eAvg, delta, om] at halg ⊢
          push_cast at halg ⊢
          linear_combination halg
      exact hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => hcomp i j
  exact ⟨hH_herm, hUl, hUr, hU0, hode⟩

private lemma U_JC_sector_rabi_and_heisenberg_locks
    {h_JC h_EM h_spin ω g_c : ℝ} (hh : 0 < h_JC) (hω : 0 < ω) :
    (g_c ≠ 0 →
      (∀ t : ℝ, ‖U_JC_sector h_JC h_EM h_spin ω g_c t 1 0‖ ^ 2 =
        (4 * g_c ^ 2 / (((h_EM - h_spin) * ω) ^ 2 + 4 * g_c ^ 2)) *
          Real.sin (rabiOmega h_EM h_spin ω g_c * t / (2 * h_JC)) ^ 2) ∧
      ((∃ t : ℝ, ‖U_JC_sector h_JC h_EM h_spin ω g_c t 1 0‖ ^ 2 = 1) ↔ h_spin = h_EM)) ∧
    ((∀ t : ℝ, U_JC_sector h_JC h_EM h_spin ω 0 t 0 0 =
        Complex.exp (-((ω * t : ℝ) : ℂ) * Complex.I)) ↔ h_JC = h_EM) := by
  have hprob : g_c ≠ 0 → ∀ t : ℝ, ‖U_JC_sector h_JC h_EM h_spin ω g_c t 1 0‖ ^ 2 =
      (4 * g_c ^ 2 / (((h_EM - h_spin) * ω) ^ 2 + 4 * g_c ^ 2)) *
        Real.sin (rabiOmega h_EM h_spin ω g_c * t / (2 * h_JC)) ^ 2 := by
    intro hg t
    set eAvg : ℝ := ((h_EM + h_spin) * ω) / 2
    set om : ℝ := rabiOmega h_EM h_spin ω g_c
    have hom_pos : 0 < om := Real.sqrt_pos.mpr (by positivity)
    have hom_sq : om ^ 2 = ((h_EM - h_spin) * ω) ^ 2 + 4 * g_c ^ 2 := Real.sq_sqrt (by positivity)
    have hnorm : ‖U_JC_sector h_JC h_EM h_spin ω g_c t 1 0‖ =
        |2 * g_c / om * Real.sin (om * t / (2 * h_JC))| := by
      simp only [U_JC_sector, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_one,
        Matrix.cons_val_zero, norm_mul, norm_neg, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs]
      have hph : ‖Complex.exp (-((t * (eAvg / h_JC) : ℝ) : ℂ) * Complex.I)‖ = 1 := by
        rw [show -((t * (eAvg / h_JC) : ℝ) : ℂ) * Complex.I =
            ((-(t * (eAvg / h_JC)) : ℝ) : ℂ) * Complex.I by push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      rw [hph, one_mul, ← abs_mul]
    rw [hnorm, sq_abs]
    rw [← hom_sq]
    ring
  have hrabi : g_c ≠ 0 → ((∃ t : ℝ, ‖U_JC_sector h_JC h_EM h_spin ω g_c t 1 0‖ ^ 2 = 1) ↔ h_spin = h_EM) := by
    intro hg
    have hg2 : 0 < 4 * g_c ^ 2 := by positivity
    constructor
    · rintro ⟨t, ht⟩
      rw [hprob hg t] at ht
      have hden : 0 < ((h_EM - h_spin) * ω) ^ 2 + 4 * g_c ^ 2 := by positivity
      have hsin1 : Real.sin (rabiOmega h_EM h_spin ω g_c * t / (2 * h_JC)) ^ 2 ≤ 1 :=
        Real.sin_sq_le_one _
      have hrat_le : 4 * g_c ^ 2 / (((h_EM - h_spin) * ω) ^ 2 + 4 * g_c ^ 2) ≤ 1 :=
        div_le_one_of_le₀ (by linarith [sq_nonneg ((h_EM - h_spin) * ω)]) hden.le
      have hge1 : 1 ≤ 4 * g_c ^ 2 / (((h_EM - h_spin) * ω) ^ 2 + 4 * g_c ^ 2) := by
        have hmul : (4 * g_c ^ 2 / (((h_EM - h_spin) * ω) ^ 2 + 4 * g_c ^ 2)) *
            Real.sin (rabiOmega h_EM h_spin ω g_c * t / (2 * h_JC)) ^ 2 ≤
            (4 * g_c ^ 2 / (((h_EM - h_spin) * ω) ^ 2 + 4 * g_c ^ 2)) * 1 :=
          mul_le_mul_of_nonneg_left hsin1 (by positivity)
        linarith
      have hrat1 : 4 * g_c ^ 2 / (((h_EM - h_spin) * ω) ^ 2 + 4 * g_c ^ 2) = 1 :=
        le_antisymm hrat_le hge1
      rw [div_eq_one_iff_eq hden.ne'] at hrat1
      have hsq0 : ((h_EM - h_spin) * ω) ^ 2 = 0 := by linarith
      have hlin : (h_EM - h_spin) * ω = 0 := sq_eq_zero_iff.mp hsq0
      have hdiff : h_EM - h_spin = 0 := (mul_eq_zero.mp hlin).resolve_right hω.ne'
      linarith
    · rintro rfl
      refine ⟨Real.pi * h_JC / (2 * |g_c|), ?_⟩
      rw [hprob hg]
      have hom : rabiOmega h_spin h_spin ω g_c = 2 * |g_c| := by
        unfold rabiOmega
        rw [show ((h_spin - h_spin) * ω) ^ 2 + 4 * g_c ^ 2 = (2 * |g_c|) ^ 2 by
          rw [sub_self, zero_mul, zero_pow (by norm_num), zero_add, mul_pow, sq_abs]; ring]
        exact Real.sqrt_sq (by positivity)
      have habs : |g_c| ≠ 0 := abs_ne_zero.mpr hg
      have harg : rabiOmega h_spin h_spin ω g_c * (Real.pi * h_JC / (2 * |g_c|)) / (2 * h_JC) =
          Real.pi / 2 := by
        rw [hom]; field_simp [habs, hh.ne']
      rw [harg, Real.sin_pi_div_two, one_pow, mul_one]
      have hden : ((h_spin - h_spin) * ω) ^ 2 + 4 * g_c ^ 2 = 4 * g_c ^ 2 := by ring
      rw [hden, div_self hg2.ne']
  have hfree_eq : ∀ t : ℝ, U_JC_sector h_JC h_EM h_spin ω 0 t 0 0 =
      Complex.exp (-((t * (h_EM * ω / h_JC) : ℝ) : ℂ) * Complex.I) := by
    intro t
    set eAvg : ℝ := ((h_EM + h_spin) * ω) / 2
    set delta : ℝ := (h_EM - h_spin) * ω
    set om : ℝ := rabiOmega h_EM h_spin ω 0
    have hom_eq : om = |delta| := by
      dsimp [om, rabiOmega, delta]
      simp [Real.sqrt_sq_eq_abs]
    have h00_form : U_JC_sector h_JC h_EM h_spin ω 0 t 0 0 =
        Complex.exp (-((t * (eAvg / h_JC) : ℝ) : ℂ) * Complex.I) *
          Complex.exp (-((t * (delta / (2 * h_JC)) : ℝ) : ℂ) * Complex.I) := by
      simp only [U_JC_sector, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero]
      congr 1
      have hfac : ((Real.cos (om * t / (2 * h_JC)) : ℂ) -
          Complex.I * ((delta / om * Real.sin (om * t / (2 * h_JC)) : ℝ) : ℂ)) =
          Complex.exp (-((t * (delta / (2 * h_JC)) : ℝ) : ℂ) * Complex.I) := by
        rw [show -((t * (delta / (2 * h_JC)) : ℝ) : ℂ) * Complex.I =
            ((-(t * (delta / (2 * h_JC))) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
        rcases lt_trichotomy delta 0 with hd | hd0 | hd
        · have habs : |delta| = -delta := abs_of_neg hd
          have hrat : delta / |delta| = -1 := by rw [habs]; field_simp [hd.ne]
          rw [hom_eq, hrat, habs]
          rw [show -delta * t / (2 * h_JC) = -(t * (delta / (2 * h_JC))) by ring,
            Real.cos_neg, Real.sin_neg]
          push_cast; ring
        · rw [hom_eq, hd0]; simp [Real.cos_zero, Real.sin_zero]
        · have habs : |delta| = delta := abs_of_pos hd
          have hrat : delta / |delta| = 1 := by rw [habs]; field_simp [hd.ne']
          rw [hom_eq, hrat, habs]
          rw [show delta * t / (2 * h_JC) = t * (delta / (2 * h_JC)) by ring]
          push_cast; ring
      exact hfac
    rw [h00_form, ← Complex.exp_add]
    congr 1
    have hsum : eAvg / h_JC + delta / (2 * h_JC) = h_EM * ω / h_JC := by
      dsimp [eAvg, delta]; ring
    rw [show -((t * (eAvg / h_JC) : ℝ) : ℂ) * Complex.I +
        -((t * (delta / (2 * h_JC)) : ℝ) : ℂ) * Complex.I =
        -((t * (eAvg / h_JC + delta / (2 * h_JC)) : ℝ) : ℂ) * Complex.I by push_cast; ring, hsum]
  have hfree : (∀ t : ℝ, U_JC_sector h_JC h_EM h_spin ω 0 t 0 0 =
      Complex.exp (-((ω * t : ℝ) : ℂ) * Complex.I)) ↔ h_JC = h_EM := by
    constructor
    · intro hall
      have heq_exp : ∀ t : ℝ,
          Complex.exp (-((t * (h_EM * ω / h_JC) : ℝ) : ℂ) * Complex.I) =
          Complex.exp (-((t * ω : ℝ) : ℂ) * Complex.I) := by
        intro t
        rw [← hfree_eq t, hall t, mul_comm ω t]
      have hfreq := exp_neg_mul_I_freq_inj heq_exp
      have hdiv : h_EM / h_JC = 1 := by
        apply mul_right_cancel₀ hω.ne'
        calc (h_EM / h_JC) * ω = h_EM * ω / h_JC := by ring
          _ = ω := hfreq
          _ = 1 * ω := by ring
      exact ((div_eq_one_iff_eq hh.ne').mp hdiv).symm
    · rintro rfl t
      rw [hfree_eq t, mul_div_cancel_left₀ ω hh.ne', mul_comm t ω]
  exact ⟨fun hg => ⟨hprob hg, hrabi hg⟩, hfree⟩

private lemma covHop_converse_gauge_lock {h_walk h_EM : ℝ} (_hw : 0 < h_walk) (he : 0 < h_EM) :
    (∀ (q : ℝ) (U : FCC12 → Fin 12 → ℂ) (ψ : FCC12 → ℂ) (x : FCC12),
      q ≠ 0 → PathIntegralAndAharonovBohm.covHop U ψ x ≠ 0 →
      ((∀ Λ : FCC12 → ℝ,
        PathIntegralAndAharonovBohm.covHop
          (ClassicGRKerrRNBirkhoffAndPlanckLocking.peierlsLink h_EM q Λ U)
          (fun y => ClassicGRKerrRNBirkhoffAndPlanckLocking.walkGaugePhase h_walk q Λ y * ψ y) x =
        ClassicGRKerrRNBirkhoffAndPlanckLocking.walkGaugePhase h_walk q Λ x *
          PathIntegralAndAharonovBohm.covHop U ψ x) ↔ h_walk = h_EM)) ∧
    ((∀ (q : ℝ) (Λ : FCC12 → ℝ) (U : FCC12 → Fin 12 → ℂ) (ψ : FCC12 → ℂ) (x : FCC12),
      PathIntegralAndAharonovBohm.covHop
        (ClassicGRKerrRNBirkhoffAndPlanckLocking.peierlsLink h_EM q Λ U)
        (fun y => ClassicGRKerrRNBirkhoffAndPlanckLocking.walkGaugePhase h_walk q Λ y * ψ y) x =
      ClassicGRKerrRNBirkhoffAndPlanckLocking.walkGaugePhase h_walk q Λ x *
        PathIntegralAndAharonovBohm.covHop U ψ x) ↔ h_walk = h_EM) := by
  have hsh_nz : ∀ e : Fin 12, fccShiftVec e ≠ 0 := by
    have h12 : ∀ e : Fin 12, fccShifts12 e ≠ 0 := by decide
    intro e h
    exact h12 e (congrArg Subtype.val h)
  have hfwd : h_walk = h_EM →
      ∀ (q : ℝ) (Λ : FCC12 → ℝ) (U : FCC12 → Fin 12 → ℂ) (ψ : FCC12 → ℂ) (x : FCC12),
        PathIntegralAndAharonovBohm.covHop
          (ClassicGRKerrRNBirkhoffAndPlanckLocking.peierlsLink h_EM q Λ U)
          (fun y => ClassicGRKerrRNBirkhoffAndPlanckLocking.walkGaugePhase h_walk q Λ y * ψ y) x =
        ClassicGRKerrRNBirkhoffAndPlanckLocking.walkGaugePhase h_walk q Λ x *
          PathIntegralAndAharonovBohm.covHop U ψ x := by
    rintro rfl q Λ U ψ x
    unfold PathIntegralAndAharonovBohm.covHop
      ClassicGRKerrRNBirkhoffAndPlanckLocking.peierlsLink PathIntegralAndAharonovBohm.gaugeAct
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    have hnorm : ‖ClassicGRKerrRNBirkhoffAndPlanckLocking.walkGaugePhase h_walk q Λ
        (x + fccShiftVec e)‖ = 1 := by
      simpa [ClassicGRKerrRNBirkhoffAndPlanckLocking.walkGaugePhase, mul_comm] using
        Complex.norm_exp_ofReal_mul_I (q * Λ (x + fccShiftVec e) / h_walk)
    have hmul : star (ClassicGRKerrRNBirkhoffAndPlanckLocking.walkGaugePhase h_walk q Λ
        (x + fccShiftVec e)) *
        ClassicGRKerrRNBirkhoffAndPlanckLocking.walkGaugePhase h_walk q Λ (x + fccShiftVec e) = 1 := by
      rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
        hnorm, one_pow, Complex.ofReal_one]
    calc (ClassicGRKerrRNBirkhoffAndPlanckLocking.walkGaugePhase h_walk q Λ x * U x e *
            star (ClassicGRKerrRNBirkhoffAndPlanckLocking.walkGaugePhase h_walk q Λ (x + fccShiftVec e))) *
          (ClassicGRKerrRNBirkhoffAndPlanckLocking.walkGaugePhase h_walk q Λ (x + fccShiftVec e) *
            ψ (x + fccShiftVec e))
        = ClassicGRKerrRNBirkhoffAndPlanckLocking.walkGaugePhase h_walk q Λ x * U x e *
            (star (ClassicGRKerrRNBirkhoffAndPlanckLocking.walkGaugePhase h_walk q Λ (x + fccShiftVec e)) *
              ClassicGRKerrRNBirkhoffAndPlanckLocking.walkGaugePhase h_walk q Λ (x + fccShiftVec e)) *
            ψ (x + fccShiftVec e) := by ring
      _ = ClassicGRKerrRNBirkhoffAndPlanckLocking.walkGaugePhase h_walk q Λ x *
            (U x e * ψ (x + fccShiftVec e)) := by rw [hmul, mul_one]; ring
  have hpoint : ∀ (q : ℝ) (U : FCC12 → Fin 12 → ℂ) (ψ : FCC12 → ℂ) (x : FCC12),
      q ≠ 0 → PathIntegralAndAharonovBohm.covHop U ψ x ≠ 0 →
      (∀ Λ : FCC12 → ℝ,
        PathIntegralAndAharonovBohm.covHop
          (ClassicGRKerrRNBirkhoffAndPlanckLocking.peierlsLink h_EM q Λ U)
          (fun y => ClassicGRKerrRNBirkhoffAndPlanckLocking.walkGaugePhase h_walk q Λ y * ψ y) x =
        ClassicGRKerrRNBirkhoffAndPlanckLocking.walkGaugePhase h_walk q Λ x *
          PathIntegralAndAharonovBohm.covHop U ψ x) →
      h_walk = h_EM := by
    intro q U ψ x hq hcov hall
    have heq_phase : ∀ s : ℝ,
        Complex.exp (-((s * (-(q / h_EM)) : ℝ) : ℂ) * Complex.I) =
        Complex.exp (-((s * (-(q / h_walk)) : ℝ) : ℂ) * Complex.I) := by
      intro s
      let Λs : FCC12 → ℝ := fun z => if z = x then s else 0
      have hs := hall Λs
      have hne_nb : ∀ e : Fin 12, x + fccShiftVec e ≠ x := fun e heq =>
        hsh_nz e (add_left_cancel (heq.trans (add_zero x).symm))
      have hnb1 : ∀ (h : ℝ) (e : Fin 12),
          ClassicGRKerrRNBirkhoffAndPlanckLocking.walkGaugePhase h q Λs (x + fccShiftVec e) = 1 := by
        intro h e
        simp [ClassicGRKerrRNBirkhoffAndPlanckLocking.walkGaugePhase, Λs, hne_nb e]
      have hlhs : PathIntegralAndAharonovBohm.covHop
          (ClassicGRKerrRNBirkhoffAndPlanckLocking.peierlsLink h_EM q Λs U)
          (fun y => ClassicGRKerrRNBirkhoffAndPlanckLocking.walkGaugePhase h_walk q Λs y * ψ y) x =
          ClassicGRKerrRNBirkhoffAndPlanckLocking.walkGaugePhase h_EM q Λs x *
            PathIntegralAndAharonovBohm.covHop U ψ x := by
        unfold PathIntegralAndAharonovBohm.covHop
          ClassicGRKerrRNBirkhoffAndPlanckLocking.peierlsLink PathIntegralAndAharonovBohm.gaugeAct
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        dsimp only
        rw [hnb1 h_EM e, hnb1 h_walk e, star_one, mul_one, one_mul, mul_assoc]
      rw [hlhs] at hs
      have hph : ClassicGRKerrRNBirkhoffAndPlanckLocking.walkGaugePhase h_EM q Λs x =
          ClassicGRKerrRNBirkhoffAndPlanckLocking.walkGaugePhase h_walk q Λs x :=
        mul_right_cancel₀ hcov hs
      have heq_arg : ∀ h : ℝ,
          ClassicGRKerrRNBirkhoffAndPlanckLocking.walkGaugePhase h q Λs x =
            Complex.exp (-((s * (-(q / h)) : ℝ) : ℂ) * Complex.I) := by
        intro h
        simp [ClassicGRKerrRNBirkhoffAndPlanckLocking.walkGaugePhase, Λs]
        congr 1; ring
      rw [← heq_arg h_EM, ← heq_arg h_walk]
      exact hph
    have hfreq := exp_neg_mul_I_freq_inj heq_phase
    have hinv : h_EM⁻¹ = h_walk⁻¹ := by
      apply mul_left_cancel₀ hq
      calc q * h_EM⁻¹ = -(-(q / h_EM)) := by ring
        _ = -(-(q / h_walk)) := by rw [hfreq]
        _ = q * h_walk⁻¹ := by ring
    exact (inv_inj.mp hinv).symm
  refine ⟨fun q U ψ x hq hcov => ⟨hpoint q U ψ x hq hcov, fun h _ => hfwd h q _ U ψ x⟩, ?_⟩
  constructor
  · intro hall
    let U0 : FCC12 → Fin 12 → ℂ := fun _ _ => 1
    let ψ0 : FCC12 → ℂ := fun _ => 1
    have hcov0 : PathIntegralAndAharonovBohm.covHop U0 ψ0 0 = 12 := by
      simp [PathIntegralAndAharonovBohm.covHop, U0, ψ0, Finset.sum_const, Finset.card_univ]
    have hcov_ne : PathIntegralAndAharonovBohm.covHop U0 ψ0 0 ≠ 0 := by
      rw [hcov0]; norm_num
    exact hpoint 1 U0 ψ0 0 one_ne_zero hcov_ne fun Λ => hall 1 Λ U0 ψ0 0
  · exact hfwd

private lemma unruh_planck_detector_locks {a ω h_spin h_rad h_hor : ℝ}
    (ha : 0 < a) (hω : 0 < ω) (hs : 0 < h_spin) (hr : 0 < h_rad) (hh : 0 < h_hor) :
    ((∀ τ : ℝ,
        UnruhEffect.wightmanDenom a ((τ : ℂ) - Complex.I * ((2 * Real.pi / a : ℝ) : ℂ)) =
          UnruhEffect.wightmanDenom a (τ : ℂ)) ∧
      (∀ β : ℝ, 0 < β → β < UnruhEffect.betaUnruh a →
        UnruhEffect.wightmanDenom a ((β : ℂ) * Complex.I) ≠ UnruhEffect.wightmanDenom a 0)) ∧
    (∀ β : ℝ, 0 < β →
      (PlancksLaw.nBose (β * h_rad) ω / (1 + PlancksLaw.nBose (β * h_rad) ω) =
        Real.exp (-β * h_rad * ω)) ∧
      ((PlancksLaw.nBose (β * h_rad) ω / (1 + PlancksLaw.nBose (β * h_rad) ω) =
        Real.exp (-β * h_spin * ω)) ↔ h_spin = h_rad)) ∧
    (let β_H : ℝ := 1 / (h_hor * UnruhEffect.tempUnruh a)
     (BellAndSpeedLimit.H_spin_E12 (h_spin * ω) *ᵥ ![0, 1] =
        ((UnruhEffect.detectorSpec (h_spin * ω) 1 : ℝ) : ℂ) • ![0, 1]) ∧
     (ThermodynamicsAndBoltzmann.gibbsDist (UnruhEffect.detectorSpec (h_spin * ω)) β_H 1 /
        ThermodynamicsAndBoltzmann.gibbsDist (UnruhEffect.detectorSpec (h_spin * ω)) β_H 0 =
        Real.exp (-(h_spin * ω) / (h_hor * UnruhEffect.tempUnruh a))) ∧
     ((ThermodynamicsAndBoltzmann.gibbsDist (UnruhEffect.detectorSpec (h_spin * ω)) β_H 1 /
        ThermodynamicsAndBoltzmann.gibbsDist (UnruhEffect.detectorSpec (h_spin * ω)) β_H 0 =
        Real.exp (-UnruhEffect.betaUnruh a * ω)) ↔ h_hor = h_spin) ∧
     ((PlancksLaw.nBose β_H (h_rad * ω) / (1 + PlancksLaw.nBose β_H (h_rad * ω)) =
        ThermodynamicsAndBoltzmann.gibbsDist (UnruhEffect.detectorSpec (h_spin * ω)) β_H 1 /
          ThermodynamicsAndBoltzmann.gibbsDist (UnruhEffect.detectorSpec (h_spin * ω)) β_H 0) ↔
        h_rad = h_spin)) := by
  obtain ⟨_, _, _, ⟨_, hKMS_per, hKMS_min, ⟨hBU_pos, hTU_pos, hBU_TU, _⟩⟩⟩ :=
    UnruhEffect.RindlerWorldline_BoostIsometry_KMSPeriodicity_And_UnruhTemperature a ha
  have hKMS : ∀ τ : ℝ,
      UnruhEffect.wightmanDenom a ((τ : ℂ) - Complex.I * ((2 * Real.pi / a : ℝ) : ℂ)) =
        UnruhEffect.wightmanDenom a (τ : ℂ) := by
    intro τ
    have hper := (hKMS_per ((τ : ℂ) - Complex.I * ((2 * Real.pi / a : ℝ) : ℂ))).1
    simpa [UnruhEffect.betaUnruh, sub_add_cancel, mul_comm] using hper.symm
  have hbose_ratio : ∀ (β u : ℝ), 0 < β → 0 < u →
      PlancksLaw.nBose β u / (1 + PlancksLaw.nBose β u) = Real.exp (-β * u) := by
    intro β u hβ hu
    have hB := (PlancksLaw.BoseEinstein_SingleMode_And_TwoPol_Partition β u hβ hu).2.2.2.1
    have hexp_gt : 1 < Real.exp (β * u) := Real.one_lt_exp_iff.mpr (mul_pos hβ hu)
    have hden_ne : Real.exp (β * u) - 1 ≠ 0 := by linarith
    have hexp_pos : 0 < Real.exp (β * u) := Real.exp_pos _
    have h1_ne : 1 + 1 / (Real.exp (β * u) - 1) ≠ 0 := by positivity
    rw [hB, show Real.exp (-β * u) = (Real.exp (β * u))⁻¹ by rw [← Real.exp_neg]; congr 1; ring]
    field_simp [hden_ne, hexp_pos.ne', h1_ne]; ring
  have hbose_lock : ∀ β : ℝ, 0 < β →
      (PlancksLaw.nBose (β * h_rad) ω / (1 + PlancksLaw.nBose (β * h_rad) ω) =
        Real.exp (-β * h_rad * ω)) ∧
      ((PlancksLaw.nBose (β * h_rad) ω / (1 + PlancksLaw.nBose (β * h_rad) ω) =
        Real.exp (-β * h_spin * ω)) ↔ h_spin = h_rad) := by
    intro β hβ
    have hrat : PlancksLaw.nBose (β * h_rad) ω / (1 + PlancksLaw.nBose (β * h_rad) ω) =
        Real.exp (-β * h_rad * ω) := by
      simpa [mul_assoc] using hbose_ratio (β * h_rad) ω (mul_pos hβ hr) hω
    refine ⟨hrat, ?_⟩
    rw [hrat]
    constructor
    · intro heq
      have harg := Real.exp_injective heq
      have hc : h_rad = h_spin := by
        apply mul_left_cancel₀ (mul_pos hβ hω).ne'
        linarith
      exact hc.symm
    · rintro rfl; rfl
  set β_H : ℝ := 1 / (h_hor * UnruhEffect.tempUnruh a)
  have hβH_pos : 0 < β_H := one_div_pos.mpr (mul_pos hh hTU_pos)
  have hHsp : BellAndSpeedLimit.H_spin_E12 (h_spin * ω) *ᵥ ![0, 1] =
      ((UnruhEffect.detectorSpec (h_spin * ω) 1 : ℝ) : ℂ) • ![0, 1] := by
    have hML := BellAndSpeedLimit.CleanCrystal_MargolusLevitin_Bound_And_E12Spin_Saturation.2.2.1
      (h_spin * ω) (mul_pos hs hω)
    simpa [UnruhEffect.detectorSpec] using hML.2.2.1
  have hdet_ratio :
      ThermodynamicsAndBoltzmann.gibbsDist (UnruhEffect.detectorSpec (h_spin * ω)) β_H 1 /
        ThermodynamicsAndBoltzmann.gibbsDist (UnruhEffect.detectorSpec (h_spin * ω)) β_H 0 =
        Real.exp (-(h_spin * ω) / (h_hor * UnruhEffect.tempUnruh a)) := by
    have hTh := (ThermodynamicsAndBoltzmann.CleanCrystal_BoltzmannDistribution_MaxEntropy_And_LawsOfThermodynamics.1.2.2
      (h_spin * ω) 0 0 β_H).1
    have hZ : ThermodynamicsAndBoltzmann.Z_part (UnruhEffect.detectorSpec (h_spin * ω)) β_H =
        1 + Real.exp (-β_H * (h_spin * ω)) := hTh.1
    have hZ_pos : 0 < 1 + Real.exp (-β_H * (h_spin * ω)) := by positivity
    have hg0 : ThermodynamicsAndBoltzmann.gibbsDist (UnruhEffect.detectorSpec (h_spin * ω)) β_H 0 =
        1 / (1 + Real.exp (-β_H * (h_spin * ω))) := by
      unfold ThermodynamicsAndBoltzmann.gibbsDist; rw [hZ]; simp [UnruhEffect.detectorSpec]
    have hg1 : ThermodynamicsAndBoltzmann.gibbsDist (UnruhEffect.detectorSpec (h_spin * ω)) β_H 1 =
        Real.exp (-β_H * (h_spin * ω)) / (1 + Real.exp (-β_H * (h_spin * ω))) := by
      unfold ThermodynamicsAndBoltzmann.gibbsDist; rw [hZ]; simp [UnruhEffect.detectorSpec]
    rw [hg1, hg0, div_div_div_cancel_right₀ hZ_pos.ne', div_one]
    congr 1; dsimp [β_H]; ring
  have hhor_lock :
      (ThermodynamicsAndBoltzmann.gibbsDist (UnruhEffect.detectorSpec (h_spin * ω)) β_H 1 /
        ThermodynamicsAndBoltzmann.gibbsDist (UnruhEffect.detectorSpec (h_spin * ω)) β_H 0 =
        Real.exp (-UnruhEffect.betaUnruh a * ω)) ↔ h_hor = h_spin := by
    rw [hdet_ratio]
    constructor
    · intro heq
      have harg := Real.exp_injective heq
      have h1 : (h_spin * ω) / (h_hor * UnruhEffect.tempUnruh a) = UnruhEffect.betaUnruh a * ω := by
        calc (h_spin * ω) / (h_hor * UnruhEffect.tempUnruh a)
            = -(-(h_spin * ω) / (h_hor * UnruhEffect.tempUnruh a)) := by ring
          _ = -(-UnruhEffect.betaUnruh a * ω) := by rw [harg]
          _ = UnruhEffect.betaUnruh a * ω := by ring
      have h2 : h_spin / (h_hor * UnruhEffect.tempUnruh a) = UnruhEffect.betaUnruh a := by
        apply mul_right_cancel₀ hω.ne'
        calc h_spin / (h_hor * UnruhEffect.tempUnruh a) * ω
            = (h_spin * ω) / (h_hor * UnruhEffect.tempUnruh a) := by ring
          _ = UnruhEffect.betaUnruh a * ω := h1
      have h3 : h_spin = h_hor * (UnruhEffect.betaUnruh a * UnruhEffect.tempUnruh a) := by
        have hden : h_hor * UnruhEffect.tempUnruh a ≠ 0 := (mul_pos hh hTU_pos).ne'
        calc h_spin = (h_spin / (h_hor * UnruhEffect.tempUnruh a)) * (h_hor * UnruhEffect.tempUnruh a) := by
                field_simp [hden]
          _ = UnruhEffect.betaUnruh a * (h_hor * UnruhEffect.tempUnruh a) := by rw [h2]
          _ = h_hor * (UnruhEffect.betaUnruh a * UnruhEffect.tempUnruh a) := by ring
      rw [hBU_TU, mul_one] at h3
      exact h3.symm
    · rintro rfl
      congr 1
      calc -(h_hor * ω) / (h_hor * UnruhEffect.tempUnruh a)
          = -(ω / UnruhEffect.tempUnruh a) := by field_simp [hh.ne', hTU_pos.ne']
        _ = -((UnruhEffect.betaUnruh a * UnruhEffect.tempUnruh a) * ω / UnruhEffect.tempUnruh a) := by
              rw [hBU_TU, one_mul]
        _ = -UnruhEffect.betaUnruh a * ω := by field_simp [hTU_pos.ne']
  have hrad_spin_lock :
      (PlancksLaw.nBose β_H (h_rad * ω) / (1 + PlancksLaw.nBose β_H (h_rad * ω)) =
        ThermodynamicsAndBoltzmann.gibbsDist (UnruhEffect.detectorSpec (h_spin * ω)) β_H 1 /
          ThermodynamicsAndBoltzmann.gibbsDist (UnruhEffect.detectorSpec (h_spin * ω)) β_H 0) ↔
      h_rad = h_spin := by
    rw [hbose_ratio β_H (h_rad * ω) hβH_pos (mul_pos hr hω), hdet_ratio]
    have hexp_eq : Real.exp (-(h_spin * ω) / (h_hor * UnruhEffect.tempUnruh a)) =
        Real.exp (-β_H * (h_spin * ω)) := by
      congr 1; dsimp [β_H]; ring
    rw [hexp_eq]
    constructor
    · intro heq
      have harg := Real.exp_injective heq
      apply mul_left_cancel₀ (mul_pos hβH_pos hω).ne'
      linarith
    · rintro rfl; rfl
  exact ⟨⟨hKMS, hKMS_min⟩, hbose_lock, hHsp, hdet_ratio, hhor_lock, hrad_spin_lock⟩

private lemma spinOpE12_commutator_and_Hspin (hbar ω : ℝ) :
    ClassicGRKerrRNBirkhoffAndPlanckLocking.spinOpE12 hbar 1 *
        ClassicGRKerrRNBirkhoffAndPlanckLocking.spinOpE12 hbar 2 -
      ClassicGRKerrRNBirkhoffAndPlanckLocking.spinOpE12 hbar 2 *
        ClassicGRKerrRNBirkhoffAndPlanckLocking.spinOpE12 hbar 1 =
      (Complex.I * (hbar : ℂ)) • ClassicGRKerrRNBirkhoffAndPlanckLocking.spinOpE12 hbar 0 ∧
    (0 < hbar →
      ClassicGRKerrRNBirkhoffAndPlanckLocking.spinOpE12 hbar 1 *
          ClassicGRKerrRNBirkhoffAndPlanckLocking.spinOpE12 hbar 2 -
        ClassicGRKerrRNBirkhoffAndPlanckLocking.spinOpE12 hbar 2 *
          ClassicGRKerrRNBirkhoffAndPlanckLocking.spinOpE12 hbar 1 ≠ 0) ∧
    BellAndSpeedLimit.H_spin_E12 (hbar * ω) =
      (ω : ℂ) • (((hbar / 2 : ℝ) : ℂ) • 1 - ClassicGRKerrRNBirkhoffAndPlanckLocking.spinOpE12 hbar 0) := by
  obtain ⟨_, _, _, hp0, hp1, hp2⟩ :=
    BellAndSpeedLimit.CleanCrystal_BellCHSH_LocalBound_Tsirelson_And_E12Spin_2Sqrt2.2.2.1
  have hp0_00 : BellAndSpeedLimit.weylPauli2 0 0 0 = 1 := by rw [hp0]; simp
  have hp0_01 : BellAndSpeedLimit.weylPauli2 0 0 1 = 0 := by rw [hp0]; simp
  have hp0_10 : BellAndSpeedLimit.weylPauli2 0 1 0 = 0 := by rw [hp0]; simp
  have hp0_11 : BellAndSpeedLimit.weylPauli2 0 1 1 = -1 := by rw [hp0]; simp
  have hp1_00 : BellAndSpeedLimit.weylPauli2 1 0 0 = 0 := by rw [hp1]; simp
  have hp1_01 : BellAndSpeedLimit.weylPauli2 1 0 1 = 1 := by rw [hp1]; simp
  have hp1_10 : BellAndSpeedLimit.weylPauli2 1 1 0 = 1 := by rw [hp1]; simp
  have hp1_11 : BellAndSpeedLimit.weylPauli2 1 1 1 = 0 := by rw [hp1]; simp
  have hp2_00 : BellAndSpeedLimit.weylPauli2 2 0 0 = 0 := by rw [hp2]; simp
  have hp2_01 : BellAndSpeedLimit.weylPauli2 2 0 1 = -Complex.I := by rw [hp2]; simp
  have hp2_10 : BellAndSpeedLimit.weylPauli2 2 1 0 = Complex.I := by rw [hp2]; simp
  have hp2_11 : BellAndSpeedLimit.weylPauli2 2 1 1 = 0 := by rw [hp2]; simp
  have hcomm : ClassicGRKerrRNBirkhoffAndPlanckLocking.spinOpE12 hbar 1 *
      ClassicGRKerrRNBirkhoffAndPlanckLocking.spinOpE12 hbar 2 -
      ClassicGRKerrRNBirkhoffAndPlanckLocking.spinOpE12 hbar 2 *
      ClassicGRKerrRNBirkhoffAndPlanckLocking.spinOpE12 hbar 1 =
      (Complex.I * (hbar : ℂ)) • ClassicGRKerrRNBirkhoffAndPlanckLocking.spinOpE12 hbar 0 := by
    ext i j
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      simp only [ClassicGRKerrRNBirkhoffAndPlanckLocking.spinOpE12, Matrix.sub_apply,
        Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two,
        hp0_00, hp0_01, hp0_10, hp0_11, hp1_00, hp1_01, hp1_10, hp1_11,
        hp2_00, hp2_01, hp2_10, hp2_11] <;>
      push_cast <;> ring
  have hnz : 0 < hbar →
      ClassicGRKerrRNBirkhoffAndPlanckLocking.spinOpE12 hbar 1 *
          ClassicGRKerrRNBirkhoffAndPlanckLocking.spinOpE12 hbar 2 -
        ClassicGRKerrRNBirkhoffAndPlanckLocking.spinOpE12 hbar 2 *
          ClassicGRKerrRNBirkhoffAndPlanckLocking.spinOpE12 hbar 1 ≠ 0 := by
    intro hpos heq
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M 0 0).im) heq
    rw [hcomm] at h00
    simp only [Matrix.zero_apply, Complex.zero_im,
      ClassicGRKerrRNBirkhoffAndPlanckLocking.spinOpE12, Matrix.smul_apply,
      smul_eq_mul, hp0_00, mul_one, Complex.mul_im, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, one_mul, mul_zero, zero_add, sub_zero] at h00
    exact (mul_pos hpos (half_pos hpos)).ne' h00
  have hHsp : BellAndSpeedLimit.H_spin_E12 (hbar * ω) =
      (ω : ℂ) • (((hbar / 2 : ℝ) : ℂ) • 1 - ClassicGRKerrRNBirkhoffAndPlanckLocking.spinOpE12 hbar 0) := by
    ext i j
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      simp only [H_spin_E12_explicit', ClassicGRKerrRNBirkhoffAndPlanckLocking.spinOpE12,
        Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply_eq,
        Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
        Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0),
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul,
        hp0_00, hp0_01, hp0_10, hp0_11] <;>
      push_cast <;> ring
  exact ⟨hcomm, hnz, hHsp⟩

/-- **Headline Theorem 2 (`IntrinsicCrystalUnitOfTurn_And_OperatorDerivedSixSectorPlanckLock`, `CRY-101`, `QUA-132`, `open_class: limit`):**
Complete clean-crystal closure of Planck's constant (`shape, not a result`):
1. **Part 2A (`QUA-132` Intrinsic Unit-of-Turn Scale Breaking):**
   - Continuum relativistic mass-shell `E^2 = m^2 + |k|^2` (`SpecialRelativity.E_rel`) is invariant
     under ANY nonzero uniform rescaling `λ`, leaving the action quantum unfixed.
   - Clean-crystal `DwellFlip_8D` dispersion `(Hsin_8d k μ 0 0)^2 = (sin(E_lat μ k)^2) • 1`
     (`cos(E_lat μ k) = cos μ * cos k`) breaks ALL `λ ≠ 1` rescalings (`λ = 1` uniquely!),
     as does `FCC12` `omegaFCCNorm`, paired with `E_8`'s `30`-tick turn `Turn.Mt ^ 30 = 1`.
2. **Part 2B (Operator-Derived 6-Sector Planck Locking):**
   - `Photon.H_JC` / `U_JC_sector` (`Uᴴ U = 1`, Schrödinger `HasDerivAt` ODE) forces `h_spin = h_EM`
     via Rabi swap resonance and `h_JC = h_EM` via free-photon phase;
   - `PathIntegralAndAharonovBohm.covHop` converse gauge covariance (`U ≠ 0, ψ ≠ 0`) forces `h_walk = h_EM`;
   - `UnruhEffect.wightmanDenom` KMS periodicity (`betaUnruh a = 2 π / a`) + `PlancksLaw.nBose` +
     `H_spin_E12` detector `gibbsDist` detailed balance force `h_spin = h_rad` and `h_hor = h_spin`;
   - All `6` positive sectors lock to one common `hbar > 0`, on which `spinOpE12 hbar` satisfies
     `[S_1, S_2] = i hbar S_0 ≠ 0`, `H_spin_E12 (hbar * ω) = ω • ((hbar/2) • 1 - spinOpE12 hbar 0)`,
     and `(SpinorAndDirac.U64 10 * SpinorAndDirac.U64 11)^3 = -1`.
*Limit disclosure:* physical unit conversion (`hbar` numerical value in SI) is not compared (`shape, not a result`). -/
theorem IntrinsicCrystalUnitOfTurn_And_OperatorDerivedSixSectorPlanckLock :
    ((∀ (lam E m : ℝ) (k : Fin 3 → ℝ),
        ((lam * E) ^ 2 = (lam * m) ^ 2 + ((lam * k 0) ^ 2 + (lam * k 1) ^ 2 + (lam * k 2) ^ 2) ↔
          lam = 0 ∨ E ^ 2 = m ^ 2 + (k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2))) ∧
      (∀ (lam m c : ℝ) (k : Fin 3 → ℝ), 0 ≤ lam → 0 < c →
        SpecialRelativity.E_rel (lam * m) c (fun i => lam * k i) =
          lam * SpecialRelativity.E_rel m c k) ∧
      (∀ k μ : ℝ,
        Real.cos (SpecialRelativity.E_lat μ k) = Real.cos μ * Real.cos k ∧
        (WebBoostAndDwell.Hsin_8d k μ 0 0) ^ 2 =
          ((Real.sin (SpecialRelativity.E_lat μ k) ^ 2 : ℝ) : ℂ) • 1) ∧
      (∀ lam δ : ℝ, 0 < lam → 0 < δ →
        ((∀ t : ℝ, 0 < t → t < δ →
          Real.cos (lam * SpecialRelativity.E_lat t t) = Real.cos (lam * t) ^ 2) ↔ lam = 1) ∧
        ((∀ μ k : ℝ, 0 < μ → μ < δ → 0 < k → k < δ →
          Real.cos (lam * SpecialRelativity.E_lat μ k) =
            Real.cos (lam * μ) * Real.cos (lam * k)) ↔ lam = 1) ∧
        ((∀ r : ℝ, 0 < r → r < δ →
          DiscreteCosmology.omegaFCCNorm (lam * r) 0 0 =
            lam * DiscreteCosmology.omegaFCCNorm r 0 0) ↔ lam = 1)) ∧
      (orderOf Physics.Stack.Turn.Mt = 30 ∧
        Physics.Stack.Turn.Mt ^ 15 = -1 ∧
        Physics.Stack.Turn.Mt ^ 30 = 1)) ∧
    ((∀ h_EM h_spin ω g_c : ℝ,
        Photon.H_JC (h_EM * ω) (h_spin * ω) g_c (Photon.jcKet 1 0) =
          (H_JC_sector h_EM h_spin ω g_c 0 0) • Photon.jcKet 1 0 +
          (H_JC_sector h_EM h_spin ω g_c 1 0) • Photon.jcKet 0 1 ∧
        Photon.H_JC (h_EM * ω) (h_spin * ω) g_c (Photon.jcKet 0 1) =
          (H_JC_sector h_EM h_spin ω g_c 0 1) • Photon.jcKet 1 0 +
          (H_JC_sector h_EM h_spin ω g_c 1 1) • Photon.jcKet 0 1 ∧
        H_JC_sector 1 1 ω g_c = Photon.H_JC_block 0 ω g_c ∧
        (∀ t : ℝ, U_JC_sector 1 1 1 ω g_c t = Photon.U_JC_block 0 ω g_c t)) ∧
      (∀ h_JC h_EM h_spin ω g_c t : ℝ, h_JC ≠ 0 →
        (H_JC_sector h_EM h_spin ω g_c)ᴴ = H_JC_sector h_EM h_spin ω g_c ∧
        (U_JC_sector h_JC h_EM h_spin ω g_c t)ᴴ * U_JC_sector h_JC h_EM h_spin ω g_c t = 1 ∧
        U_JC_sector h_JC h_EM h_spin ω g_c t * (U_JC_sector h_JC h_EM h_spin ω g_c t)ᴴ = 1 ∧
        U_JC_sector h_JC h_EM h_spin ω g_c 0 = 1 ∧
        HasDerivAt (fun s => U_JC_sector h_JC h_EM h_spin ω g_c s)
          ((-Complex.I / (h_JC : ℂ)) •
            (H_JC_sector h_EM h_spin ω g_c * U_JC_sector h_JC h_EM h_spin ω g_c t)) t) ∧
      (∀ h_JC h_EM h_spin ω g_c : ℝ, 0 < h_JC → 0 < ω →
        (g_c ≠ 0 →
          (∀ t : ℝ, ‖U_JC_sector h_JC h_EM h_spin ω g_c t 1 0‖ ^ 2 =
            (4 * g_c ^ 2 / (((h_EM - h_spin) * ω) ^ 2 + 4 * g_c ^ 2)) *
              Real.sin (rabiOmega h_EM h_spin ω g_c * t / (2 * h_JC)) ^ 2) ∧
          ((∃ t : ℝ, ‖U_JC_sector h_JC h_EM h_spin ω g_c t 1 0‖ ^ 2 = 1) ↔ h_spin = h_EM)) ∧
        ((∀ t : ℝ, U_JC_sector h_JC h_EM h_spin ω 0 t 0 0 =
          Complex.exp (-((ω * t : ℝ) : ℂ) * Complex.I)) ↔ h_JC = h_EM))) ∧
    ((∀ h_walk h_EM : ℝ, 0 < h_walk → 0 < h_EM →
        (∀ (q : ℝ) (U : FCC12 → Fin 12 → ℂ) (ψ : FCC12 → ℂ) (x : FCC12),
          q ≠ 0 → PathIntegralAndAharonovBohm.covHop U ψ x ≠ 0 →
          ((∀ Λ : FCC12 → ℝ,
            PathIntegralAndAharonovBohm.covHop
              (ClassicGRKerrRNBirkhoffAndPlanckLocking.peierlsLink h_EM q Λ U)
              (fun y => ClassicGRKerrRNBirkhoffAndPlanckLocking.walkGaugePhase h_walk q Λ y * ψ y) x =
            ClassicGRKerrRNBirkhoffAndPlanckLocking.walkGaugePhase h_walk q Λ x *
              PathIntegralAndAharonovBohm.covHop U ψ x) ↔ h_walk = h_EM)) ∧
        ((∀ (q : ℝ) (Λ : FCC12 → ℝ) (U : FCC12 → Fin 12 → ℂ) (ψ : FCC12 → ℂ) (x : FCC12),
          PathIntegralAndAharonovBohm.covHop
            (ClassicGRKerrRNBirkhoffAndPlanckLocking.peierlsLink h_EM q Λ U)
            (fun y => ClassicGRKerrRNBirkhoffAndPlanckLocking.walkGaugePhase h_walk q Λ y * ψ y) x =
          ClassicGRKerrRNBirkhoffAndPlanckLocking.walkGaugePhase h_walk q Λ x *
            PathIntegralAndAharonovBohm.covHop U ψ x) ↔ h_walk = h_EM)) ∧
      (∀ a ω h_spin h_rad h_hor : ℝ,
        0 < a → 0 < ω → 0 < h_spin → 0 < h_rad → 0 < h_hor →
        ((∀ τ : ℝ,
            UnruhEffect.wightmanDenom a ((τ : ℂ) - Complex.I * ((2 * Real.pi / a : ℝ) : ℂ)) =
              UnruhEffect.wightmanDenom a (τ : ℂ)) ∧
          (∀ β : ℝ, 0 < β → β < UnruhEffect.betaUnruh a →
            UnruhEffect.wightmanDenom a ((β : ℂ) * Complex.I) ≠ UnruhEffect.wightmanDenom a 0)) ∧
        (∀ β : ℝ, 0 < β →
          (PlancksLaw.nBose (β * h_rad) ω / (1 + PlancksLaw.nBose (β * h_rad) ω) =
            Real.exp (-β * h_rad * ω)) ∧
          ((PlancksLaw.nBose (β * h_rad) ω / (1 + PlancksLaw.nBose (β * h_rad) ω) =
            Real.exp (-β * h_spin * ω)) ↔ h_spin = h_rad)) ∧
        (let β_H : ℝ := 1 / (h_hor * UnruhEffect.tempUnruh a)
         (BellAndSpeedLimit.H_spin_E12 (h_spin * ω) *ᵥ ![0, 1] =
            ((UnruhEffect.detectorSpec (h_spin * ω) 1 : ℝ) : ℂ) • ![0, 1]) ∧
         (ThermodynamicsAndBoltzmann.gibbsDist (UnruhEffect.detectorSpec (h_spin * ω)) β_H 1 /
            ThermodynamicsAndBoltzmann.gibbsDist (UnruhEffect.detectorSpec (h_spin * ω)) β_H 0 =
            Real.exp (-(h_spin * ω) / (h_hor * UnruhEffect.tempUnruh a))) ∧
         ((ThermodynamicsAndBoltzmann.gibbsDist (UnruhEffect.detectorSpec (h_spin * ω)) β_H 1 /
            ThermodynamicsAndBoltzmann.gibbsDist (UnruhEffect.detectorSpec (h_spin * ω)) β_H 0 =
            Real.exp (-UnruhEffect.betaUnruh a * ω)) ↔ h_hor = h_spin) ∧
         ((PlancksLaw.nBose β_H (h_rad * ω) / (1 + PlancksLaw.nBose β_H (h_rad * ω)) =
            ThermodynamicsAndBoltzmann.gibbsDist (UnruhEffect.detectorSpec (h_spin * ω)) β_H 1 /
              ThermodynamicsAndBoltzmann.gibbsDist (UnruhEffect.detectorSpec (h_spin * ω)) β_H 0) ↔
            h_rad = h_spin)))) ∧
    (∀ h_walk h_EM h_spin h_JC h_rad h_hor : ℝ,
      0 < h_walk → 0 < h_EM → 0 < h_spin → 0 < h_JC → 0 < h_rad → 0 < h_hor →
      (∃ ω g_c : ℝ, 0 < ω ∧ g_c ≠ 0 ∧
        (∃ t : ℝ, ‖U_JC_sector h_JC h_EM h_spin ω g_c t 1 0‖ ^ 2 = 1) ∧
        (∀ t : ℝ, U_JC_sector h_JC h_EM h_spin ω 0 t 0 0 =
          Complex.exp (-((ω * t : ℝ) : ℂ) * Complex.I))) →
      (∃ (q : ℝ) (U : FCC12 → Fin 12 → ℂ) (ψ : FCC12 → ℂ) (x : FCC12),
        q ≠ 0 ∧ PathIntegralAndAharonovBohm.covHop U ψ x ≠ 0 ∧
        (∀ Λ : FCC12 → ℝ,
          PathIntegralAndAharonovBohm.covHop
            (ClassicGRKerrRNBirkhoffAndPlanckLocking.peierlsLink h_EM q Λ U)
            (fun y => ClassicGRKerrRNBirkhoffAndPlanckLocking.walkGaugePhase h_walk q Λ y * ψ y) x =
          ClassicGRKerrRNBirkhoffAndPlanckLocking.walkGaugePhase h_walk q Λ x *
            PathIntegralAndAharonovBohm.covHop U ψ x)) →
      (∃ a ω : ℝ, 0 < a ∧ 0 < ω ∧
        let β_H : ℝ := 1 / (h_hor * UnruhEffect.tempUnruh a)
        ThermodynamicsAndBoltzmann.gibbsDist (UnruhEffect.detectorSpec (h_spin * ω)) β_H 1 /
          ThermodynamicsAndBoltzmann.gibbsDist (UnruhEffect.detectorSpec (h_spin * ω)) β_H 0 =
          Real.exp (-UnruhEffect.betaUnruh a * ω) ∧
        PlancksLaw.nBose β_H (h_rad * ω) / (1 + PlancksLaw.nBose β_H (h_rad * ω)) =
          ThermodynamicsAndBoltzmann.gibbsDist (UnruhEffect.detectorSpec (h_spin * ω)) β_H 1 /
            ThermodynamicsAndBoltzmann.gibbsDist (UnruhEffect.detectorSpec (h_spin * ω)) β_H 0) →
      ∃ hbar : ℝ, 0 < hbar ∧
        h_walk = hbar ∧ h_EM = hbar ∧ h_spin = hbar ∧ h_JC = hbar ∧ h_rad = hbar ∧ h_hor = hbar ∧
        ClassicGRKerrRNBirkhoffAndPlanckLocking.spinOpE12 hbar 1 *
            ClassicGRKerrRNBirkhoffAndPlanckLocking.spinOpE12 hbar 2 -
          ClassicGRKerrRNBirkhoffAndPlanckLocking.spinOpE12 hbar 2 *
            ClassicGRKerrRNBirkhoffAndPlanckLocking.spinOpE12 hbar 1 =
          (Complex.I * (hbar : ℂ)) • ClassicGRKerrRNBirkhoffAndPlanckLocking.spinOpE12 hbar 0 ∧
        ClassicGRKerrRNBirkhoffAndPlanckLocking.spinOpE12 hbar 1 *
            ClassicGRKerrRNBirkhoffAndPlanckLocking.spinOpE12 hbar 2 -
          ClassicGRKerrRNBirkhoffAndPlanckLocking.spinOpE12 hbar 2 *
            ClassicGRKerrRNBirkhoffAndPlanckLocking.spinOpE12 hbar 1 ≠ 0 ∧
        (∀ ω : ℝ, BellAndSpeedLimit.H_spin_E12 (hbar * ω) =
          (ω : ℂ) • (((hbar / 2 : ℝ) : ℂ) • 1 -
            ClassicGRKerrRNBirkhoffAndPlanckLocking.spinOpE12 hbar 0)) ∧
        (SpinorAndDirac.U64 10 * SpinorAndDirac.U64 11) ^ 3 = -1) := by
  refine ⟨⟨?_, ?_, dwellFlip_E_lat_link, ?_, ?_⟩,
    ⟨H_JC_sector_matches_H_JC, fun _ _ _ _ _ _ hh => U_JC_sector_unitary_and_ode hh,
      fun _ _ _ _ _ hh hω => U_JC_sector_rabi_and_heisenberg_locks hh hω⟩,
    ⟨fun _ _ hw he => covHop_converse_gauge_lock hw he,
      fun _ _ _ _ _ ha hω hs hr hh => unruh_planck_detector_locks ha hω hs hr hh⟩,
    ?_⟩
  · intro lam E m k
    have hid : (lam * E) ^ 2 - ((lam * m) ^ 2 + ((lam * k 0) ^ 2 + (lam * k 1) ^ 2 + (lam * k 2) ^ 2)) =
        lam ^ 2 * (E ^ 2 - (m ^ 2 + (k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2))) := by ring
    constructor
    · intro h
      have h0 : lam ^ 2 * (E ^ 2 - (m ^ 2 + (k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2))) = 0 := by linarith
      rcases mul_eq_zero.mp h0 with hl0 | he0
      · exact Or.inl (sq_eq_zero_iff.mp hl0)
      · exact Or.inr (sub_eq_zero.mp he0)
    · rintro (rfl | h)
      · ring
      · linear_combination lam ^ 2 * h
  · intro lam m c k hlam hc
    unfold SpecialRelativity.E_rel
    have hnn : 0 ≤ m ^ 2 * c ^ 4 + (k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2) * c ^ 2 := by positivity
    rw [show (lam * m) ^ 2 * c ^ 4 + ((lam * k 0) ^ 2 + (lam * k 1) ^ 2 + (lam * k 2) ^ 2) * c ^ 2 =
        lam ^ 2 * (m ^ 2 * c ^ 4 + (k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2) * c ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg lam), Real.sqrt_sq hlam]
  · intro lam δ hlam hδ
    refine ⟨dwellFlip_scale_breaking hlam hδ, ?_, fccDisp_scale_breaking hlam hδ⟩
    constructor
    · intro hall
      exact (dwellFlip_scale_breaking hlam hδ).mp fun t ht0 htδ => by
        simpa [sq] using hall t t ht0 htδ ht0 htδ
    · rintro rfl μ k _ _ _ _
      simpa [one_mul] using (dwellFlip_E_lat_link k μ).1
  · exact ⟨Physics.Stack.Turn.order_thirty,
      Physics.Stack.Turn.Mt_pow.2.2.2.2.2.1,
      Physics.Stack.Turn.Mt_pow.2.2.2.2.2.2⟩
  · intro h_walk h_EM h_spin h_JC h_rad h_hor hw he hs hj hr hh hJC hAB hUn
    obtain ⟨ω1, g1, hω1, hg1, hrabi1, hfree1⟩ := hJC
    have hsp_em : h_spin = h_EM :=
      ((U_JC_sector_rabi_and_heisenberg_locks hj hω1).1 hg1).2.mp hrabi1
    have hjc_em : h_JC = h_EM :=
      (U_JC_sector_rabi_and_heisenberg_locks (g_c := g1) hj hω1).2.mp hfree1
    obtain ⟨q2, U2, ψ2, x2, hq2, hcov2, hall2⟩ := hAB
    have hw_em : h_walk = h_EM :=
      ((covHop_converse_gauge_lock hw he).1 q2 U2 ψ2 x2 hq2 hcov2).mp hall2
    obtain ⟨a3, ω3, ha3, hω3, hhor3, hrad3⟩ := hUn
    have hUn3 := (unruh_planck_detector_locks ha3 hω3 hs hr hh).2.2
    have hh_sp : h_hor = h_spin := hUn3.2.2.1.mp hhor3
    have hr_sp : h_rad = h_spin := hUn3.2.2.2.mp hrad3
    obtain ⟨hcomm, hnz, hHsp⟩ := spinOpE12_commutator_and_Hspin h_EM 0
    have hU64 : (SpinorAndDirac.U64 10 * SpinorAndDirac.U64 11) ^ 3 = -1 :=
      SpinorAndDirac.E12_SU64_Factorization_T9Bridge_SpinHalf_And_Spin13_Dirac.2.2.2.2.1.1
    refine ⟨h_EM, he, hw_em, rfl, hsp_em, hjc_em, by rw [hr_sp, hsp_em], by rw [hh_sp, hsp_em],
      hcomm, hnz he, fun ω => (spinOpE12_commutator_and_Hspin h_EM ω).2.2, hU64⟩


/-! ## §3. Master Bundle Theorem & Standard-Axiom Audits -/

/-- **Master Headline Theorem (`FCC12CosmologicalPrinciple_And_IntrinsicPlanckTurn_master`):**
Bundles both clean-crystal closures (`shape, not a result`):
1. `FCC12_SpaceGroup41472_OhIsotropyEmergence_And_FLRWKillingConverse` (`CRY-137`, `open_class: limit`)
2. `IntrinsicCrystalUnitOfTurn_And_OperatorDerivedSixSectorPlanckLock` (`CRY-101` / `QUA-132`, `open_class: limit`). -/
theorem FCC12CosmologicalPrinciple_And_IntrinsicPlanckTurn_master :
    (Fintype.card Oh3 = 48 ∧ Fintype.card (FCC12 × Oh3) = 41472 ∧
      (∀ g : Oh3, (matOh g)ᵀ * matOh g = 1 ∧
        (∀ x : FCC12, NewtonAndRedshift.green0FCC (actOhFCC g x) = NewtonAndRedshift.green0FCC x)) ∧
      (∀ T : Matrix (Fin 3) (Fin 3) ℝ,
        (∀ g : Oh3, (matOh g)ᵀ * T * matOh g = T) ↔
          ∃ c : ℝ, T = c • (1 : Matrix (Fin 3) (Fin 3) ℝ)) ∧
      M2_FCC = (8 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) ∧
      DiscreteCosmology.c3FCC ![1, 0, 0] ≠
        DiscreteCosmology.c3FCC ![1 / Real.sqrt 3, 1 / Real.sqrt 3, 1 / Real.sqrt 3] ∧
      (∀ (g : Matrix (Fin 4) (Fin 4) ℝ) (dg : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ) (x : Fin 4 → ℝ),
        gᵀ = g →
        (((∀ (i : Fin 3) (mu nu : Fin 4),
            ClassicGRKerrRNBirkhoffAndPlanckLocking.lieDeriv4 g dg
              (ClassicGRKerrRNBirkhoffAndPlanckLocking.kTransFLRW i) 0 mu nu = 0) ∧
          (∀ (i : Fin 3) (mu nu : Fin 4),
            ClassicGRKerrRNBirkhoffAndPlanckLocking.lieDeriv4 g dg
              (ClassicGRKerrRNBirkhoffAndPlanckLocking.kRotFLRW i x)
              (ClassicGRKerrRNBirkhoffAndPlanckLocking.dkRotFLRW i) mu nu = 0)) ↔
         ((∀ i : Fin 3, dg i.succ = 0) ∧
           g = Matrix.diagonal ![g 0 0, g 1 1, g 1 1, g 1 1])))) ∧
    ((∀ lam δ : ℝ, 0 < lam → 0 < δ →
        ((∀ t : ℝ, 0 < t → t < δ →
          Real.cos (lam * SpecialRelativity.E_lat t t) = Real.cos (lam * t) ^ 2) ↔ lam = 1)) ∧
      orderOf Physics.Stack.Turn.Mt = 30 ∧
      (∀ h_walk h_EM h_spin h_JC h_rad h_hor : ℝ,
        0 < h_walk → 0 < h_EM → 0 < h_spin → 0 < h_JC → 0 < h_rad → 0 < h_hor →
        (∃ ω g_c : ℝ, 0 < ω ∧ g_c ≠ 0 ∧
          (∃ t : ℝ, ‖U_JC_sector h_JC h_EM h_spin ω g_c t 1 0‖ ^ 2 = 1) ∧
          (∀ t : ℝ, U_JC_sector h_JC h_EM h_spin ω 0 t 0 0 =
            Complex.exp (-((ω * t : ℝ) : ℂ) * Complex.I))) →
        (∃ (q : ℝ) (U : FCC12 → Fin 12 → ℂ) (ψ : FCC12 → ℂ) (x : FCC12),
          q ≠ 0 ∧ PathIntegralAndAharonovBohm.covHop U ψ x ≠ 0 ∧
          (∀ Λ : FCC12 → ℝ,
            PathIntegralAndAharonovBohm.covHop
              (ClassicGRKerrRNBirkhoffAndPlanckLocking.peierlsLink h_EM q Λ U)
              (fun y => ClassicGRKerrRNBirkhoffAndPlanckLocking.walkGaugePhase h_walk q Λ y * ψ y) x =
            ClassicGRKerrRNBirkhoffAndPlanckLocking.walkGaugePhase h_walk q Λ x *
              PathIntegralAndAharonovBohm.covHop U ψ x)) →
        (∃ a ω : ℝ, 0 < a ∧ 0 < ω ∧
          let β_H : ℝ := 1 / (h_hor * UnruhEffect.tempUnruh a)
          ThermodynamicsAndBoltzmann.gibbsDist (UnruhEffect.detectorSpec (h_spin * ω)) β_H 1 /
            ThermodynamicsAndBoltzmann.gibbsDist (UnruhEffect.detectorSpec (h_spin * ω)) β_H 0 =
            Real.exp (-UnruhEffect.betaUnruh a * ω) ∧
          PlancksLaw.nBose β_H (h_rad * ω) / (1 + PlancksLaw.nBose β_H (h_rad * ω)) =
            ThermodynamicsAndBoltzmann.gibbsDist (UnruhEffect.detectorSpec (h_spin * ω)) β_H 1 /
              ThermodynamicsAndBoltzmann.gibbsDist (UnruhEffect.detectorSpec (h_spin * ω)) β_H 0) →
        ∃ hbar : ℝ, 0 < hbar ∧
          h_walk = hbar ∧ h_EM = hbar ∧ h_spin = hbar ∧ h_JC = hbar ∧ h_rad = hbar ∧ h_hor = hbar ∧
          ClassicGRKerrRNBirkhoffAndPlanckLocking.spinOpE12 hbar 1 *
              ClassicGRKerrRNBirkhoffAndPlanckLocking.spinOpE12 hbar 2 -
            ClassicGRKerrRNBirkhoffAndPlanckLocking.spinOpE12 hbar 2 *
              ClassicGRKerrRNBirkhoffAndPlanckLocking.spinOpE12 hbar 1 ≠ 0 ∧
          (SpinorAndDirac.U64 10 * SpinorAndDirac.U64 11) ^ 3 = -1)) := by
  obtain ⟨⟨⟨hcard48, hcard41472⟩, hg_all, _, _, _⟩,
      ⟨hiso, hM2, _, _, _, hc3_ne, _, _⟩, ⟨hkill_conv, _⟩⟩ :=
    FCC12_SpaceGroup41472_OhIsotropyEmergence_And_FLRWKillingConverse
  obtain ⟨⟨_, _, _, hscale, ⟨hord30, _, _⟩⟩, _, _, hlock⟩ :=
    IntrinsicCrystalUnitOfTurn_And_OperatorDerivedSixSectorPlanckLock
  refine ⟨⟨hcard48, hcard41472, fun g => ⟨(hg_all g).1, (hg_all g).2.2.2.2.2.1⟩,
      hiso, hM2, hc3_ne, fun g dg x hsym => ?_⟩,
    ⟨fun lam δ hl hd => (hscale lam δ hl hd).1, hord30, ?_⟩⟩
  · constructor
    · intro htr
      have hres := (hkill_conv g dg x hsym).mp htr
      exact ⟨hres.1, hres.2.2.2.2.2.2.2.2.2⟩
    · rintro ⟨hdg, hgdiag⟩
      have h01 : g 0 1 = 0 := by rw [hgdiag]; simp
      have h02 : g 0 2 = 0 := by rw [hgdiag]; simp
      have h03 : g 0 3 = 0 := by rw [hgdiag]; simp
      have h12 : g 1 2 = 0 := by rw [hgdiag]; simp
      have h13 : g 1 3 = 0 := by rw [hgdiag]; simp
      have h23 : g 2 3 = 0 := by rw [hgdiag]; simp
      have h1122 : g 1 1 = g 2 2 := by rw [hgdiag]; simp
      have h2233 : g 2 2 = g 3 3 := by rw [hgdiag]; simp
      exact (hkill_conv g dg x hsym).mpr ⟨hdg, h01, h02, h03, h12, h13, h23, h1122, h2233, hgdiag⟩
  · intro h_walk h_EM h_spin h_JC h_rad h_hor hw he hs hj hr hh hJC hAB hUn
    obtain ⟨hbar, hpos, h1l, h2l, h3l, h4l, h5l, h6l, _, hnz, _, hU64⟩ :=
      hlock h_walk h_EM h_spin h_JC h_rad h_hor hw he hs hj hr hh hJC hAB hUn
    exact ⟨hbar, hpos, h1l, h2l, h3l, h4l, h5l, h6l, hnz, hU64⟩

#print axioms FCC12_SpaceGroup41472_OhIsotropyEmergence_And_FLRWKillingConverse
#print axioms IntrinsicCrystalUnitOfTurn_And_OperatorDerivedSixSectorPlanckLock
#print axioms FCC12CosmologicalPrinciple_And_IntrinsicPlanckTurn_master

end Reached.FCC12CosmologicalPrincipleAndIntrinsicPlanckTurn
