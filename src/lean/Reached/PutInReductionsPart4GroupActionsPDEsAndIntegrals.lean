import Mathlib
import Physics.Billiard.Ten
import Physics.Billiard.WebMotion
import Physics.Tick.HalfDayWeakpair
import Physics.SpaceTime.E12ParityAndS1WaveBridge
import Physics.SpaceTime.Core
import Reached.QuaternionicE1GravityAndHorizonWalk
import Reached.Why3Plus1SpinStatisticsAndEverettLoopholes
import Reached.EquivalencePrincipleTurnRulesAndSpinStatistics
import Reached.FCC12CosmologicalPrincipleAndIntrinsicPlanckTurn
import Reached.E10Symmetric126YukawaAndPetersonSupertrace
import Reached.FCC12JeansDeuteronNucleusAndModuliInflation
import Reached.QuantumCompletionAndModuliInflation
import Reached.DeepPutInReductionsAndE1SpinSelection
import Reached.BigBangHeatDeathCMBAndArrowOfTime
import Reached.ClassicGRKerrRNBirkhoffAndPlanckLocking
import Reached.PlancksLaw
import Reached.RiemannBigBangBounceThomsonCMBAndKacEnsembleArrow
import Reached.SchwarzschildAndEinstein
import Reached.HorizonInversionAndLatticeTurnaround
import Reached.Photon
import Reached.UnruhEffect
import Reached.Z5AnarchyDW45EscapeAndBlochHorizonNoGo

/-!
# Put-In Reductions Part 4: Group Actions, Wightman/Maxwell PDEs, Closed-Form Integrals, and All-Orders Algebra

**Records:** CRY-527
**Shows:**
- **Block 1A (`CRY-486`):** `oh3_action_laws` and `fcc12_moments_from_shifts` proving the semidirect group law for `actOhZ`/`actSpaceFCC`/`matOh`, orthogonality `(matOh g)ᵀ * matOh g = 1`, exact second-moment isotropy `M2_FCC = 8 • 1`, and cubic fourth-moment formula `M4_FCC_dir u = 12 * (u 0^2 + u 1^2 + u 2^2)^2 - 4 *.
- **Block 1B (`CRY-487`):** `oh3_faithful_on_fcc12` and `aut_fccShiftsZ_eq_oh3` proving exact faithfulness of `Oh3` on `FCC12` and that every `3 x 3` real orthogonal matrix preserving `fccShiftFinsetZ` is `matOh g` for a unique `g : Oh3`.
- **Block 2 (`CRY-466`):** `phiSeries_odd_even_factor`, `z1_strSeries_eq_oddProdPow8`, `z1_strSeries_matches_prodOddMinus8`, and `z1_strSeries_all_orders_alternating_sign` proving the all-orders formal `q`-series identities for all `N : ℕ` and extending alternating signs to `Z1_strSeries N`.
- **Block 3 (`CRY-493`):** `ellipSurfFactor_prolate`, `ellipSurfFactor_oblate`, `ellipCoulFactor_prolate`, `ellipCoulFactor_oblate` evaluating both `intervalIntegral` deformation factors in closed `arcsin` / `arsinh` form via `HasDerivAt` and FTC.
- **Block 4 (`CRY-475`):** `so3OfQuat_surjective_and_kernel` constructing the 4-branch Shepperd inverse `quatOfSO3` and proving full `S^3 -> SO(3)` surjectivity and exact `ZMod 2` fiber.
**Does not show:**
- Physical dictionary readings inside the 14 `CRY-xxx` records (spacetime/cosmological/quantum-optics identifications, continuum modular/analytic continuation beyond formal `q`-series and spacelike charts, detector/renormalization physics, and comparisons with measured physical constants) remain open put-in readings.
**Rests on:** none (mathematics only)
-/

namespace Reached.PutInReductionsPart4GroupActionsPDEsAndIntegrals

open Physics.Particles Physics.SpaceTime Physics.Gravity

open Matrix BigOperators Filter Topology MeasureTheory Set
open scoped Kronecker Topology

/-! ## §0 Shared Finite-Index Helpers -/

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp
private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
private lemma fin4_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
private lemma fin5_cases (i : Fin 5) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
  fin_cases i <;> simp

/-! ## §1A (`CRY-486`): `FCC12` `Oh3` Semidirect Group Action & Moment Tensor Derivations -/

open Physics.SpaceTime.E12ParityAndS1WaveBridge
open Physics.SpaceTime.Core
open Reached.FCC12CosmologicalPrincipleAndIntrinsicPlanckTurn

/-- Semidirect product group multiplication on `Oh3 = Equiv.Perm (Fin 3) × (Fin 3 → Bool)`. (`reading/established`) -/
def mulOh3 (g h : Oh3) : Oh3 :=
  (g.1 * h.1, fun i => xor (g.2 i) (h.2 (g.1.symm i)))

private lemma bool_sign_mul (a b : Bool) :
    (if a then (-1 : ZMod 12) else 1) * (if b then (-1 : ZMod 12) else 1) =
      if xor a b then (-1 : ZMod 12) else 1 := by
  cases a <;> cases b <;> decide

private lemma bool_sign_mul_real (a b : Bool) :
    (if a then (-1 : ℝ) else 1) * (if b then (-1 : ℝ) else 1) =
      if xor a b then (-1 : ℝ) else 1 := by
  cases a <;> cases b <;> norm_num

private lemma actOhFCC_add_loc (g : Oh3) (x y : FCC12) :
    actOhFCC g (x + y) = actOhFCC g x + actOhFCC g y := by
  ext i
  change actOhZ g (x.1 + y.1) i = actOhZ g x.1 i + actOhZ g y.1 i
  simp only [actOhZ, Pi.add_apply]
  ring

private lemma matOh_mulVec_loc (g : Oh3) (u : Fin 3 → ℝ) :
    matOh g *ᵥ u = actOhR g u := by
  ext i
  simp only [Matrix.mulVec, dotProduct, matOh, Matrix.of_apply, actOhR]
  rw [Finset.sum_eq_single (g.1.symm i)]
  · simp
  · intro j _ hj; simp [hj]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- **Block 1A (`CRY-486`, Part 1):** Semidirect product homomorphism laws for `actOhZ`,
`actSpaceFCC`, `actOhR`, and `matOh`, plus orthogonality `(matOh g)ᵀ * matOh g = 1`. -/
theorem oh3_action_laws (g h : Oh3) (v : Grid12) (x a b : FCC12) :
    actOhZ (1, fun _ => false) v = v ∧
    actOhZ (mulOh3 g h) v = actOhZ g (actOhZ h v) ∧
    actSpaceFCC (a + actOhFCC g b, mulOh3 g h) x =
      actSpaceFCC (a, g) (actSpaceFCC (b, h) x) ∧
    (∀ u : Fin 3 → ℝ, actOhR g u = matOh g *ᵥ u) ∧
    matOh (mulOh3 g h) = matOh g * matOh h ∧
    (matOh g)ᵀ * matOh g = 1 := by
  have hId : actOhZ (1, fun _ => false) v = v := by
    ext i
    simp [actOhZ, show (1 : Equiv.Perm (Fin 3)).symm i = i from rfl]
  have hCompZ : actOhZ (mulOh3 g h) v = actOhZ g (actOhZ h v) := by
    ext i
    simp only [actOhZ, mulOh3, Equiv.Perm.mul_def, Equiv.symm_trans_apply]
    change (if xor (g.2 i) (h.2 (g.1.symm i)) then (-1 : ZMod 12) else 1) *
        v (h.1.symm (g.1.symm i)) =
      (if g.2 i then (-1 : ZMod 12) else 1) *
        ((if h.2 (g.1.symm i) then (-1 : ZMod 12) else 1) * v (h.1.symm (g.1.symm i)))
    rw [← mul_assoc, bool_sign_mul]
  have hCompFCC : actOhFCC (mulOh3 g h) x = actOhFCC g (actOhFCC h x) := by
    ext i
    exact congrFun (congrArg (fun f => f) (show actOhZ (mulOh3 g h) x.1 = actOhZ g (actOhZ h x.1) from by
      ext j
      simp only [actOhZ, mulOh3, Equiv.Perm.mul_def, Equiv.symm_trans_apply]
      change (if xor (g.2 j) (h.2 (g.1.symm j)) then (-1 : ZMod 12) else 1) *
          x.1 (h.1.symm (g.1.symm j)) =
        (if g.2 j then (-1 : ZMod 12) else 1) *
          ((if h.2 (g.1.symm j) then (-1 : ZMod 12) else 1) * x.1 (h.1.symm (g.1.symm j)))
      rw [← mul_assoc, bool_sign_mul])) i
  have hSpace : actSpaceFCC (a + actOhFCC g b, mulOh3 g h) x =
      actSpaceFCC (a, g) (actSpaceFCC (b, h) x) := by
    unfold actSpaceFCC
    rw [hCompFCC, actOhFCC_add_loc]
    dsimp only
    rw [add_comm a (actOhFCC g b), ← add_assoc]
  have hMatMul : matOh (mulOh3 g h) = matOh g * matOh h := by
    ext i j
    simp only [matOh, mulOh3, Matrix.mul_apply, Matrix.of_apply, Equiv.Perm.mul_def,
      Equiv.symm_trans_apply]
    rw [Finset.sum_eq_single (g.1.symm i)]
    · simp only [↓reduceIte]
      by_cases hj : j = h.1.symm (g.1.symm i)
      · subst hj
        simp only [↓reduceIte]
        exact (bool_sign_mul_real (g.2 i) (h.2 (g.1.symm i))).symm
      · simp [hj]
    · intro k _ hk
      simp [hk]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hOrth : (matOh g)ᵀ * matOh g = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, matOh, Matrix.of_apply]
    rw [Finset.sum_eq_single (g.1 i)]
    · simp only [Equiv.symm_apply_apply, ↓reduceIte]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte, Matrix.one_apply_eq]
        cases g.2 (g.1 i) <;> norm_num
      · simp [hij, Ne.symm hij]
    · intro k _ hk
      have hne : i ≠ g.1.symm k := fun heq => hk (by rw [heq, Equiv.apply_symm_apply])
      simp [hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  exact ⟨hId, hCompZ, hSpace, fun u => (matOh_mulVec_loc g u).symm, hMatMul, hOrth⟩

private lemma fccShiftsZ_entries :
    fccShiftsZ 0 = ![1, 1, 0] ∧ fccShiftsZ 1 = ![1, -1, 0] ∧
    fccShiftsZ 2 = ![1, 0, 1] ∧ fccShiftsZ 3 = ![1, 0, -1] ∧
    fccShiftsZ 4 = ![0, 1, 1] ∧ fccShiftsZ 5 = ![0, 1, -1] ∧
    fccShiftsZ 6 = ![-1, -1, 0] ∧ fccShiftsZ 7 = ![-1, 1, 0] ∧
    fccShiftsZ 8 = ![-1, 0, -1] ∧ fccShiftsZ 9 = ![-1, 0, 1] ∧
    fccShiftsZ 10 = ![0, -1, -1] ∧ fccShiftsZ 11 = ![0, -1, 1] := by
  decide

/-- **Block 1A (`CRY-486`, Part 2):** Exact derivation of `M2_FCC = 8 • 1` and the exact fourth-moment
cubic polynomial `M4_FCC_dir u = 12 (u · u)^2 - 4 sum u_i^4`, plus `Oh3`-invariance of `M4_FCC_dir`. -/
theorem fcc12_moments_from_shifts :
    M2_FCC = (8 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) ∧
    (∀ u : Fin 3 → ℝ,
      M4_FCC_dir u = 12 * (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) ^ 2 -
        4 * (u 0 ^ 4 + u 1 ^ 4 + u 2 ^ 4)) ∧
    (∀ (g : Oh3) (u : Fin 3 → ℝ), M4_FCC_dir (actOhR g u) = M4_FCC_dir u) := by
  have hz : ∀ i j : Fin 3, (∑ e : Fin 12, fccShiftsZ e i * fccShiftsZ e j) =
      if i = j then (8 : ℤ) else 0 := by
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
  have hM4 : ∀ u : Fin 3 → ℝ,
      M4_FCC_dir u = 12 * (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) ^ 2 -
        4 * (u 0 ^ 4 + u 1 ^ 4 + u 2 ^ 4) := by
    intro u
    obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11⟩ := fccShiftsZ_entries
    unfold M4_FCC_dir
    rw [Core.sum_univ_12]
    simp only [Fin.sum_univ_three, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11,
      Matrix.cons_val]
    push_cast
    ring
  have hM4_inv : ∀ (g : Oh3) (u : Fin 3 → ℝ), M4_FCC_dir (actOhR g u) = M4_FCC_dir u := by
    intro g u
    rw [hM4 (actOhR g u), hM4 u]
    have hsq : ∀ i : Fin 3, (actOhR g u i) ^ 2 = (u (g.1.symm i)) ^ 2 := by
      intro i; unfold actOhR; cases g.2 i <;> simp
    have hpow4 : ∀ i : Fin 3, (actOhR g u i) ^ 4 = (u (g.1.symm i)) ^ 4 := by
      intro i; unfold actOhR
      cases g.2 i
      · simp
      · simp; ring
    have hs2 : actOhR g u 0 ^ 2 + actOhR g u 1 ^ 2 + actOhR g u 2 ^ 2 =
        u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
      rw [← Fin.sum_univ_three (fun i => (actOhR g u i) ^ 2),
        ← Fin.sum_univ_three (fun i => u i ^ 2)]
      simp_rw [hsq]
      exact Equiv.sum_comp g.1.symm (fun j : Fin 3 => u j ^ 2)
    have hs4 : actOhR g u 0 ^ 4 + actOhR g u 1 ^ 4 + actOhR g u 2 ^ 4 =
        u 0 ^ 4 + u 1 ^ 4 + u 2 ^ 4 := by
      rw [← Fin.sum_univ_three (fun i => (actOhR g u i) ^ 4),
        ← Fin.sum_univ_three (fun i => u i ^ 4)]
      simp_rw [hpow4]
      exact Equiv.sum_comp g.1.symm (fun j : Fin 3 => u j ^ 4)
    rw [hs2, hs4]
  exact ⟨hM2, hM4, hM4_inv⟩

/-! ## §1B (`CRY-487`): `Oh3` Faithfulness on `FCC12` & Uniqueness as `Aut(fccShiftsZ)` -/

/-- The `12`-element `Finset (Fin 3 → ℝ)` of `Core.fccShiftsZ` shift vectors. (`tower/ours`) -/
noncomputable def fccShiftFinsetZ : Finset (Fin 3 → ℝ) :=
  Finset.univ.image (fun e : Fin 12 => fun i : Fin 3 => (Core.fccShiftsZ e i : ℝ))

private lemma zmod12_neg_one_ne_one : (-1 : ZMod 12) ≠ (1 : ZMod 12) := by decide
private lemma zmod12_one_ne_zero : (1 : ZMod 12) ≠ (0 : ZMod 12) := by decide
private lemma zmod12_neg_one_ne_zero : (-1 : ZMod 12) ≠ (0 : ZMod 12) := by decide

/-- **Block 1B (`CRY-487`, Part 1):** `Oh3` acts faithfully on the `864`-site `FCC12` lattice. -/
theorem oh3_faithful_on_fcc12 (g : Oh3) :
    (∀ x : FCC12, actOhFCC g x = x) ↔ g = (1, fun _ => false) := by
  constructor
  · intro hfix
    have h0 : actOhZ g (fccShifts12 0) = fccShifts12 0 :=
      congrArg Subtype.val (hfix (fccShiftVec 0))
    have h2 : actOhZ g (fccShifts12 2) = fccShifts12 2 :=
      congrArg Subtype.val (hfix (fccShiftVec 2))
    have h4 : actOhZ g (fccShifts12 4) = fccShifts12 4 :=
      congrArg Subtype.val (hfix (fccShiftVec 4))
    have hs2 : g.1.symm 2 = 2 := by
      have hz := congrFun h0 2
      simp only [actOhZ] at hz
      rcases fin3_cases (g.1.symm 2) with h | h | h
      · rw [h] at hz; exfalso; revert hz; cases g.2 2 <;> decide
      · rw [h] at hz; exfalso; revert hz; cases g.2 2 <;> decide
      · exact h
    have hs1 : g.1.symm 1 = 1 := by
      have hz := congrFun h2 1
      simp only [actOhZ] at hz
      rcases fin3_cases (g.1.symm 1) with h | h | h
      · rw [h] at hz; exfalso; revert hz; cases g.2 1 <;> decide
      · exact h
      · rw [h] at hz; exfalso; revert hz; cases g.2 1 <;> decide
    have hs0 : g.1.symm 0 = 0 := by
      have hz := congrFun h4 0
      simp only [actOhZ] at hz
      rcases fin3_cases (g.1.symm 0) with h | h | h
      · exact h
      · rw [h] at hz; exfalso; revert hz; cases g.2 0 <;> decide
      · rw [h] at hz; exfalso; revert hz; cases g.2 0 <;> decide
    have hperm : g.1 = 1 := by
      rw [← Equiv.symm_symm g.1]
      have hsymm : g.1.symm = 1 := by
        ext i; rcases fin3_cases i with rfl | rfl | rfl <;> simp [hs0, hs1, hs2]
      rw [hsymm]; rfl
    have hb0 : g.2 0 = false := by
      have hz := congrFun h0 0
      simp only [actOhZ, hs0] at hz
      cases hb : g.2 0
      · rfl
      · exfalso; revert hz; simp only [hb]; decide
    have hb1 : g.2 1 = false := by
      have hz := congrFun h0 1
      simp only [actOhZ, hs1] at hz
      cases hb : g.2 1
      · rfl
      · exfalso; revert hz; simp only [hb]; decide
    have hb2 : g.2 2 = false := by
      have hz := congrFun h2 2
      simp only [actOhZ, hs2] at hz
      cases hb : g.2 2
      · rfl
      · exfalso; revert hz; simp only [hb]; decide
    apply Prod.ext
    · exact hperm
    · funext i; rcases fin3_cases i with rfl | rfl | rfl <;> simp [hb0, hb1, hb2]
  · rintro rfl x
    ext i
    exact congrFun (oh3_action_laws (1, fun _ => false) (1, fun _ => false) x.1 x x x).1 i

private lemma fccShiftsZ_orth_sum_eq_axes :
    ∀ a b : Fin 12,
      (∑ i : Fin 3, fccShiftsZ a i * fccShiftsZ b i) = 0 →
      (∑ i : Fin 3, (fccShiftsZ a i + fccShiftsZ b i) ^ 2) = 4 →
      ∃ (k : Fin 3) (s : Bool),
        (fun i : Fin 3 => fccShiftsZ a i + fccShiftsZ b i) =
          fun i => if i = k then (if s then -2 else 2) else 0 := by
  decide

private lemma orth_shift_pair_to_signed_axis (M : Matrix (Fin 3) (Fin 3) ℝ)
    (hO : Mᵀ * M = 1)
    (hPerm : ∀ e : Fin 12, (M *ᵥ fun i => (Core.fccShiftsZ e i : ℝ)) ∈ fccShiftFinsetZ)
    (a₀ b₀ : Fin 12) (k₀ : Fin 3)
    (hsum2 : ∀ i : Fin 3, fccShiftsZ a₀ i + fccShiftsZ b₀ i = if i = k₀ then 2 else 0)
    (hdot0 : (∑ i : Fin 3, fccShiftsZ a₀ i * fccShiftsZ b₀ i) = 0) :
    ∃ (k : Fin 3) (s : Bool),
      M *ᵥ (Pi.single k₀ (1 : ℝ) : Fin 3 → ℝ) =
        (Pi.single k (if s then (-1 : ℝ) else 1) : Fin 3 → ℝ) := by
  let u : Fin 3 → ℝ := fun i => (fccShiftsZ a₀ i : ℝ)
  let v : Fin 3 → ℝ := fun i => (fccShiftsZ b₀ i : ℝ)
  obtain ⟨a, _, ha⟩ := Finset.mem_image.mp (hPerm a₀)
  obtain ⟨b, _, hb⟩ := Finset.mem_image.mp (hPerm b₀)
  have hMdot : ∀ x y : Fin 3 → ℝ, (M *ᵥ x) ⬝ᵥ (M *ᵥ y) = x ⬝ᵥ y := by
    intro x y
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hO,
      Matrix.one_mulVec]
  have hdot_ab : (∑ i : Fin 3, fccShiftsZ a i * fccShiftsZ b i) = 0 := by
    have hR : (∑ i : Fin 3, (fccShiftsZ a i : ℝ) * (fccShiftsZ b i : ℝ)) = 0 := by
      change (fun i => (fccShiftsZ a i : ℝ)) ⬝ᵥ (fun i => (fccShiftsZ b i : ℝ)) = 0
      rw [ha, hb, hMdot u v]
      have hcast : u ⬝ᵥ v = (((∑ i : Fin 3, fccShiftsZ a₀ i * fccShiftsZ b₀ i : ℤ) : ℤ) : ℝ) := by
        simp only [dotProduct, u, v]; push_cast; rfl
      rw [hcast, hdot0, Int.cast_zero]
    exact Int.cast_injective (α := ℝ) (by simpa using hR)
  have hnorm_ab : (∑ i : Fin 3, (fccShiftsZ a i + fccShiftsZ b i) ^ 2) = 4 := by
    have hnorm_uv : (u + v) ⬝ᵥ (u + v) = 4 := by
      have huv : u + v = (Pi.single k₀ (2 : ℝ) : Fin 3 → ℝ) := by
        ext i
        simp only [Pi.add_apply, u, v, Pi.single_apply]
        have hc := congrArg (Int.cast : ℤ → ℝ) (hsum2 i)
        push_cast at hc
        rw [hc]
      rw [huv]
      simp only [dotProduct, Pi.single_apply]
      rcases fin3_cases k₀ with rfl | rfl | rfl <;> simp <;> norm_num
    have hR : (∑ i : Fin 3, ((fccShiftsZ a i + fccShiftsZ b i : ℤ) : ℝ) ^ 2) = 4 := by
      have hsum_eq : (fun i => ((fccShiftsZ a i + fccShiftsZ b i : ℤ) : ℝ)) =
          (fun i => (fccShiftsZ a i : ℝ)) + (fun i => (fccShiftsZ b i : ℝ)) := by
        ext i; simp [Pi.add_apply]
      calc (∑ i : Fin 3, ((fccShiftsZ a i + fccShiftsZ b i : ℤ) : ℝ) ^ 2)
          = (fun i => ((fccShiftsZ a i + fccShiftsZ b i : ℤ) : ℝ)) ⬝ᵥ
              (fun i => ((fccShiftsZ a i + fccShiftsZ b i : ℤ) : ℝ)) := by
              simp only [dotProduct, sq]
        _ = (M *ᵥ (u + v)) ⬝ᵥ (M *ᵥ (u + v)) := by
              rw [hsum_eq, ha, hb, Matrix.mulVec_add]
        _ = (u + v) ⬝ᵥ (u + v) := hMdot (u + v) (u + v)
        _ = 4 := hnorm_uv
    exact Int.cast_injective (α := ℝ) (by simpa using hR)
  obtain ⟨k, s, hks⟩ := fccShiftsZ_orth_sum_eq_axes a b hdot_ab hnorm_ab
  refine ⟨k, s, ?_⟩
  have huv2 : u + v = (2 : ℝ) • (Pi.single k₀ (1 : ℝ) : Fin 3 → ℝ) := by
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, u, v, Pi.single_apply]
    have hc := congrArg (Int.cast : ℤ → ℝ) (hsum2 i)
    push_cast at hc
    rw [hc]
    split_ifs <;> norm_num
  have hRHS : (fun i => (fccShiftsZ a i : ℝ)) + (fun i => (fccShiftsZ b i : ℝ)) =
      (2 : ℝ) • (Pi.single k (if s then (-1 : ℝ) else 1) : Fin 3 → ℝ) := by
    ext i
    have hci := congrArg (Int.cast : ℤ → ℝ) (congrFun hks i)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    push_cast at hci
    rw [hci]
    by_cases hik : i = k
    · subst hik; cases s <;> norm_num
    · simp [hik]
  have h2eq : (2 : ℝ) • (M *ᵥ (Pi.single k₀ (1 : ℝ) : Fin 3 → ℝ)) =
      (2 : ℝ) • (Pi.single k (if s then (-1 : ℝ) else 1) : Fin 3 → ℝ) := by
    rw [← Matrix.mulVec_smul, ← huv2, Matrix.mulVec_add, ← ha, ← hb, hRHS]
  exact smul_right_injective (Fin 3 → ℝ) (by norm_num : (2 : ℝ) ≠ 0) h2eq

/-- **Block 1B (`CRY-487`, Part 2):** Every `3 x 3` real orthogonal matrix permuting `fccShiftFinsetZ`
is `matOh g` for a UNIQUE `g : Oh3`. -/
theorem aut_fccShiftsZ_eq_oh3 (M : Matrix (Fin 3) (Fin 3) ℝ)
    (hO : Mᵀ * M = 1)
    (hPerm : ∀ e : Fin 12, (M *ᵥ fun i => (Core.fccShiftsZ e i : ℝ)) ∈ fccShiftFinsetZ) :
    ∃! g : Oh3, matOh g = M := by
  have he0 : ∃ (k : Fin 3) (s : Bool), M *ᵥ (Pi.single 0 (1 : ℝ) : Fin 3 → ℝ) =
      (Pi.single k (if s then (-1 : ℝ) else 1) : Fin 3 → ℝ) :=
    orth_shift_pair_to_signed_axis M hO hPerm 0 1 0 (by decide) (by decide)
  have he1 : ∃ (k : Fin 3) (s : Bool), M *ᵥ (Pi.single 1 (1 : ℝ) : Fin 3 → ℝ) =
      (Pi.single k (if s then (-1 : ℝ) else 1) : Fin 3 → ℝ) :=
    orth_shift_pair_to_signed_axis M hO hPerm 0 7 1 (by decide) (by decide)
  have he2 : ∃ (k : Fin 3) (s : Bool), M *ᵥ (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ) =
      (Pi.single k (if s then (-1 : ℝ) else 1) : Fin 3 → ℝ) :=
    orth_shift_pair_to_signed_axis M hO hPerm 2 9 2 (by decide) (by decide)
  rcases he0 with ⟨k0, s0, hk0⟩
  rcases he1 with ⟨k1, s1, hk1⟩
  rcases he2 with ⟨k2, s2, hk2⟩
  let f : Fin 3 → Fin 3 := ![k0, k1, k2]
  let sgn : Fin 3 → Bool := ![s0, s1, s2]
  have hMcol : ∀ j : Fin 3, M *ᵥ (Pi.single j (1 : ℝ) : Fin 3 → ℝ) =
      (Pi.single (f j) (if sgn j then (-1 : ℝ) else 1) : Fin 3 → ℝ) := by
    intro j; rcases fin3_cases j with rfl | rfl | rfl <;> [exact hk0; exact hk1; exact hk2]
  have hfinj : Function.Injective f := by
    intro a b hab
    by_contra hne
    have hdot : (M *ᵥ (Pi.single a (1 : ℝ) : Fin 3 → ℝ)) ⬝ᵥ
        (M *ᵥ (Pi.single b (1 : ℝ) : Fin 3 → ℝ)) = 0 := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hO,
        Matrix.one_mulVec]
      simp only [dotProduct, Pi.single_apply]
      rw [Finset.sum_eq_single a]
      · simp [hne]
      · intro x _ hxa; simp [hxa]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hMcol a, hMcol b, hab] at hdot
    simp only [dotProduct, Pi.single_apply] at hdot
    rw [Finset.sum_eq_single (f b)] at hdot
    · cases h1 : sgn a <;> cases h2 : sgn b <;> simp [h1, h2] at hdot
    · intro x _ hxb; simp [hxb]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hfbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, rfl⟩
  let σ : Equiv.Perm (Fin 3) := Equiv.ofBijective f hfbij
  let g : Oh3 := (σ, fun i => sgn (σ.symm i))
  refine ⟨g, ?_, ?_⟩
  · ext i j
    have hj := congrFun (hMcol j) i
    have hcolM : (M *ᵥ (Pi.single j (1 : ℝ) : Fin 3 → ℝ)) i = M i j := by
      rw [Matrix.mulVec_single_one]; rfl
    rw [hcolM] at hj
    simp only [matOh, Matrix.of_apply, g, Pi.single_apply] at hj ⊢
    have hσ : f j = σ j := rfl
    rw [hσ] at hj
    by_cases hji : j = σ.symm i
    · have hij : i = σ j := by rw [hji, Equiv.apply_symm_apply]
      subst hij
      simp only [Equiv.symm_apply_apply, ↓reduceIte] at hj ⊢
      exact hj.symm
    · have hij : i ≠ σ j := fun h => hji (by rw [h, Equiv.symm_apply_apply])
      simp [hji, hij] at hj ⊢
      exact hj.symm
  · intro g' hg'
    have hmat_eq : matOh g' = matOh g := hg'.trans (by
      symm
      ext i j
      have hj := congrFun (hMcol j) i
      have hcolM : (M *ᵥ (Pi.single j (1 : ℝ) : Fin 3 → ℝ)) i = M i j := by
        rw [Matrix.mulVec_single_one]; rfl
      rw [hcolM] at hj
      simp only [matOh, Matrix.of_apply, g, Pi.single_apply] at hj ⊢
      have hσ : f j = σ j := rfl
      rw [hσ] at hj
      by_cases hji : j = σ.symm i
      · have hij : i = σ j := by rw [hji, Equiv.apply_symm_apply]
        subst hij
        simp only [Equiv.symm_apply_apply, ↓reduceIte] at hj ⊢
        exact hj.symm
      · have hij : i ≠ σ j := fun h => hji (by rw [h, Equiv.symm_apply_apply])
        simp [hji, hij] at hj ⊢
        exact hj.symm)
    have hact_eq : ∀ u : Fin 3 → ℝ, actOhR g' u = actOhR g u := fun u => by
      rw [← matOh_mulVec_loc g' u, ← matOh_mulVec_loc g u, hmat_eq]
    have hperm_eq : g'.1 = g.1 := by
      apply Equiv.ext
      intro j
      have heq := congrFun (hact_eq (Pi.single j (1 : ℝ) : Fin 3 → ℝ)) (g.1 j)
      simp only [actOhR, Equiv.symm_apply_apply, Pi.single_apply, ↓reduceIte, mul_one] at heq
      by_cases hne : j = g'.1.symm (g.1 j)
      · rw [← Equiv.apply_symm_apply g'.1 (g.1 j), ← hne]
      · have hne' : g'.1.symm (g.1 j) ≠ j := Ne.symm hne
        simp only [hne', ↓reduceIte, mul_zero] at heq
        split_ifs at heq <;> norm_num at heq
    apply Prod.ext
    · exact hperm_eq
    · funext i
      have heq := congrFun (hact_eq (Pi.single (g.1.symm i) (1 : ℝ) : Fin 3 → ℝ)) i
      simp only [actOhR, hperm_eq, Pi.single_apply, ↓reduceIte, mul_one] at heq
      cases hb1 : g'.2 i <;> cases hb2 : g.2 i <;> simp [hb1, hb2] at heq ⊢ <;> norm_num at heq

/-! ## §2 (`CRY-466`): All-Orders Formal `q`-Series Factorization & `Z1_strSeries` Sign Alternation -/

open Reached.E10Symmetric126YukawaAndPetersonSupertrace

private noncomputable def toPoly (N : ℕ) (a : List ℤ) : Polynomial ℤ :=
  ∑ k ∈ Finset.range N, Polynomial.C (coeffAt a k) * Polynomial.X ^ k

private lemma coeff_toPoly_lt {N : ℕ} (a : List ℤ) {k : ℕ} (hk : k < N) :
    (toPoly N a).coeff k = coeffAt a k := by
  unfold toPoly
  rw [Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp [hk]

private lemma coeffAt_drop (a : List ℤ) (j : ℕ) :
    coeffAt (a.drop 1) j = coeffAt a (j + 1) := by
  cases a with
  | nil => simp [coeffAt]
  | cons x xs => rfl

private lemma coeffAt_append_left {u v : List ℤ} {k : ℕ} (hk : k < u.length) :
    coeffAt (u ++ v) k = coeffAt u k := by
  induction u generalizing k with
  | nil => simp at hk
  | cons x xs ih =>
    cases k with
    | zero => rfl
    | succ m => exact ih (by simpa using hk)

private lemma coeffAt_append_singleton (u : List ℤ) (y : ℤ) :
    coeffAt (u ++ [y]) u.length = y := by
  induction u with
  | nil => rfl
  | cons x xs ih => exact ih

private lemma coeffAt_eq_getElem {l : List ℤ} {k : ℕ} (hk : k < l.length) :
    coeffAt l k = l[k] := by
  induction l generalizing k with
  | nil => simp at hk
  | cons x xs ih =>
    cases k with
    | zero => rfl
    | succ m => exact ih (by simpa using hk)

private lemma coeffAt_listSub (a b : List ℤ) (k : ℕ) :
    coeffAt (listSub a b) k = coeffAt a k - coeffAt b k := by
  unfold listSub
  have hadd : ∀ (x y : List ℤ) (m : ℕ), coeffAt (listAdd x y) m = coeffAt x m + coeffAt y m := by
    intro x
    induction x with
    | nil => intro y m; simp [listAdd, coeffAt]
    | cons u us ih =>
      intro y m
      cases y with
      | nil => simp [listAdd, coeffAt]
      | cons v vs =>
        cases m with
        | zero => rfl
        | succ m' => exact ih vs m'
  have hneg : ∀ (y : List ℤ) (m : ℕ), coeffAt (y.map Neg.neg) m = -coeffAt y m := by
    intro y
    induction y with
    | nil => intro m; simp [coeffAt]
    | cons v vs ih =>
      intro m
      cases m with
      | zero => rfl
      | succ m' => exact ih m'
  rw [hadd, hneg, sub_eq_add_neg]

private lemma coeffAt_take_loc (n : ℕ) (l : List ℤ) (k : ℕ) (hk : k < n) :
    coeffAt (l.take n) k = coeffAt l k := by
  induction n generalizing l k with
  | zero => omega
  | succ n ih =>
    cases l with
    | nil => simp [coeffAt]
    | cons x xs =>
      cases k with
      | zero => rfl
      | succ m =>
        simp only [List.take_succ_cons]
        exact ih xs m (by omega)

private lemma coeffAt_replicate_zero_append (m : ℕ) (a : List ℤ) (k : ℕ) :
    coeffAt (List.replicate m 0 ++ a) k = if m ≤ k then coeffAt a (k - m) else 0 := by
  induction m generalizing k with
  | zero => simp
  | succ m ih =>
    cases k with
    | zero => simp [coeffAt]
    | succ k' =>
      simp only [List.replicate_succ, List.cons_append]
      change coeffAt (List.replicate m 0 ++ a) k' = _
      rw [ih k']
      split_ifs with h1 h2 h3 <;> try omega
      · congr 1; omega

private lemma coeffAt_phiStep (m N : ℕ) (a : List ℤ) {k : ℕ} (hk : k < N) :
    coeffAt (phiStep m N a) k =
      coeffAt a k - (if m ≤ k then coeffAt a (k - m) else 0) := by
  unfold phiStep
  rw [coeffAt_listSub, coeffAt_take_loc N a k hk, coeffAt_take_loc N _ k hk,
    coeffAt_replicate_zero_append]

private lemma coeffAt_phiStep_poly {m N : ℕ} {a : List ℤ} {p : Polynomial ℤ}
    (ha : ∀ k < N, coeffAt a k = p.coeff k) {k : ℕ} (hk : k < N) :
    coeffAt (phiStep m N a) k = (p * (1 - Polynomial.X ^ m)).coeff k := by
  rw [coeffAt_phiStep m N a hk, mul_sub, mul_one, Polynomial.coeff_sub, Polynomial.coeff_mul_X_pow']
  rw [ha k hk]
  split_ifs with hmk
  · rw [ha (k - m) (by omega)]
  · rfl

private lemma coeffAt_phiSeries (N : ℕ) :
    ∀ k < N, coeffAt (phiSeries N) k =
      (∏ i ∈ Finset.range (N - 1), (1 - (Polynomial.X : Polynomial ℤ) ^ (i + 1))).coeff k := by
  have hgen : ∀ r : ℕ, ∀ k < N,
      coeffAt ((List.range r).foldl (fun acc i => phiStep (i + 1) N acc) [1]) k =
        (∏ i ∈ Finset.range r, (1 - (Polynomial.X : Polynomial ℤ) ^ (i + 1))).coeff k := by
    intro r
    induction r with
    | zero =>
      intro k hk
      simp only [List.range_zero, List.foldl_nil, Finset.range_zero, Finset.prod_empty]
      cases k with
      | zero => simp [coeffAt, Polynomial.coeff_one_zero]
      | succ m => simp [coeffAt, Polynomial.coeff_one]
    | succ r ih =>
      intro k hk
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        Finset.prod_range_succ]
      exact coeffAt_phiStep_poly ih hk
  exact hgen (N - 1)

private lemma coeffAt_oddProdSeries (N : ℕ) :
    ∀ k < N, coeffAt (oddProdSeries N) k =
      (∏ m ∈ Finset.range N,
        if 2 * m + 1 < N then (1 - (Polynomial.X : Polynomial ℤ) ^ (2 * m + 1)) else 1).coeff k := by
  have hgen : ∀ r : ℕ, ∀ k < N,
      coeffAt ((List.range r).foldl (fun acc m => if 2 * m + 1 < N then phiStep (2 * m + 1) N acc else acc) [1]) k =
        (∏ m ∈ Finset.range r,
          if 2 * m + 1 < N then (1 - (Polynomial.X : Polynomial ℤ) ^ (2 * m + 1)) else 1).coeff k := by
    intro r
    induction r with
    | zero =>
      intro k hk
      simp only [List.range_zero, List.foldl_nil, Finset.range_zero, Finset.prod_empty]
      cases k with
      | zero => simp [coeffAt, Polynomial.coeff_one_zero]
      | succ m => simp [coeffAt, Polynomial.coeff_one]
    | succ r ih =>
      intro k hk
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Finset.prod_range_succ]
      by_cases hlt : 2 * r + 1 < N
      · simp only [hlt, ↓reduceIte]
        exact coeffAt_phiStep_poly ih hk
      · simp only [hlt, ↓reduceIte, mul_one]
        exact ih k hk
  exact hgen N

private lemma coeffAt_listMulTrunc_loc :
    ∀ (N : ℕ) (a b : List ℤ) (k : ℕ), k < N →
      coeffAt (listMulTrunc N a b) k = ∑ j ∈ Finset.range (k + 1), coeffAt a j * coeffAt b (k - j)
  | 0, _, _, _, hk => by omega
  | _ + 1, [], b, k, _ => by simp [listMulTrunc, coeffAt]
  | n + 1, c :: cs, b, k, hk => by
    have hadd : ∀ (x y : List ℤ) (m : ℕ), coeffAt (listAdd x y) m = coeffAt x m + coeffAt y m := by
      intro x
      induction x with
      | nil => intro y m; simp [listAdd, coeffAt]
      | cons u us ih =>
        intro y m
        cases y with
        | nil => simp [listAdd, coeffAt]
        | cons v vs =>
          cases m with
          | zero => rfl
          | succ m' => exact ih vs m'
    have hscale : ∀ (s : ℤ) (y : List ℤ) (m : ℕ), coeffAt (listScale s y) m = s * coeffAt y m := by
      intro s y m
      by_cases hs : s = 0
      · subst hs; simp [listScale, coeffAt]
      · simp only [listScale, hs, ite_false]
        induction y generalizing m with
        | nil => simp [coeffAt]
        | cons v vs ih => cases m with | zero => rfl | succ m' => exact ih m'
    simp only [listMulTrunc]
    rw [coeffAt_take_loc (n + 1) _ k hk, hadd, coeffAt_take_loc (n + 1) _ k hk, hscale]
    cases k with
    | zero => simp [coeffAt]
    | succ m =>
      change c * coeffAt b (m + 1) + coeffAt (listMulTrunc n cs b) m = _
      rw [coeffAt_listMulTrunc_loc n cs b m (by omega)]
      conv_rhs => rw [Finset.sum_range_succ', Nat.sub_zero]
      have hc0 : coeffAt (c :: cs) 0 = c := rfl
      rw [hc0]
      have hshift : ∑ j ∈ Finset.range (m + 1), coeffAt cs j * coeffAt b (m - j) =
          ∑ j ∈ Finset.range (m + 1), coeffAt (c :: cs) (j + 1) * coeffAt b (m + 1 - (j + 1)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Nat.succ_sub_succ_eq_sub]
        rfl
      rw [hshift]
      ring

private lemma coeffAt_listMulTrunc_poly_loc {N : ℕ} {a b : List ℤ} {p q : Polynomial ℤ}
    (ha : ∀ k < N, coeffAt a k = p.coeff k) (hb : ∀ k < N, coeffAt b k = q.coeff k)
    {k : ℕ} (hk : k < N) :
    coeffAt (listMulTrunc N a b) k = (p * q).coeff k := by
  rw [coeffAt_listMulTrunc_loc N a b k hk, Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y => p.coeff x * q.coeff y) k,
    Nat.succ_eq_add_one]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj_lt : j < N := by rw [Finset.mem_range] at hj; omega
  rw [ha j hj_lt, hb (k - j) (by omega)]

private lemma coeffAt_listPow8_poly {N : ℕ} {a : List ℤ} {p : Polynomial ℤ}
    (ha : ∀ k < N, coeffAt a k = p.coeff k) {k : ℕ} (hk : k < N) :
    coeffAt (listPow8Trunc N a) k = (p ^ 8).coeff k := by
  have h2 : ∀ j < N, coeffAt (listSqTrunc N a) j = (p ^ 2).coeff j := fun j hj => by
    rw [pow_two]; exact coeffAt_listMulTrunc_poly_loc ha ha hj
  have h4 : ∀ j < N, coeffAt (listSqTrunc N (listSqTrunc N a)) j = (p ^ 4).coeff j := fun j hj => by
    rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add]; exact coeffAt_listMulTrunc_poly_loc h2 h2 hj
  unfold listPow8Trunc
  rw [show (8 : ℕ) = 4 + 4 by rfl, pow_add]
  exact coeffAt_listMulTrunc_poly_loc h4 h4 hk

private lemma coeffAt_dilateSeries2 (N : ℕ) (a : List ℤ) {k : ℕ} (hk : k < N) :
    coeffAt (dilateSeries 2 N a) k = ((toPoly N a).comp (Polynomial.X ^ 2)).coeff k := by
  have hdil : coeffAt (dilateSeries 2 N a) k = if k % 2 = 0 then coeffAt a (k / 2) else 0 := by
    have hk_len : k < (dilateSeries 2 N a).length := by simpa [dilateSeries] using hk
    rw [coeffAt_eq_getElem hk_len]
    simp [dilateSeries]
  rw [hdil]
  unfold toPoly
  rw [Polynomial.sum_comp, Polynomial.finsetSum_coeff]
  have hterm : ∀ j ∈ Finset.range N,
      ((Polynomial.C (coeffAt a j) * Polynomial.X ^ j).comp (Polynomial.X ^ 2)).coeff k =
        if 2 * j = k then coeffAt a j else 0 := by
    intro j _
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
      ← pow_mul, Polynomial.coeff_C_mul_X_pow]
    split_ifs with h1 h2 <;> try omega
  rw [Finset.sum_congr rfl hterm]
  by_cases hmod : k % 2 = 0
  · simp only [hmod, ↓reduceIte]
    have hkd : k / 2 ∈ Finset.range N := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single (k / 2)]
    · have h2 : 2 * (k / 2) = k := by omega
      simp [h2]
    · intro j _ hj
      have hne : 2 * j ≠ k := by omega
      simp [hne]
    · intro hm; exact absurd hkd hm
  · simp only [hmod, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun j _ => ?_
    have hne : 2 * j ≠ k := by omega
    simp [hne]

private lemma toPoly_comp_X2_prod {N : ℕ} {a : List ℤ} {p : Polynomial ℤ}
    (hp : ∀ k < N, (toPoly N a).coeff k = p.coeff k) {k : ℕ} (hk : k < N) :
    ((toPoly N a).comp (Polynomial.X ^ 2)).coeff k = (p.comp (Polynomial.X ^ 2)).coeff k := by
  have hsub : ∀ q : Polynomial ℤ, (q.comp (Polynomial.X ^ 2)).coeff k =
      if k % 2 = 0 then q.coeff (k / 2) else 0 := by
    intro q
    induction q using Polynomial.induction_on' with
    | add p1 p2 ih1 ih2 =>
      rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.coeff_add, ih1, ih2]
      split_ifs <;> ring
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
        Polynomial.pow_comp, Polynomial.X_comp, ← pow_mul,
        Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow]
      split_ifs with h1 h2 h3 <;> try omega
  rw [hsub (toPoly N a), hsub p]
  split_ifs with hmod
  · exact hp (k / 2) (by omega)
  · rfl

private lemma coeff_mul_one_sub_Xpow_gt (p : Polynomial ℤ) {d k : ℕ} (hdk : k < d) :
    (p * (1 - Polynomial.X ^ d)).coeff k = p.coeff k := by
  rw [mul_sub, mul_one, Polynomial.coeff_sub, Polynomial.coeff_mul_X_pow']
  have hnd : ¬ d ≤ k := by omega
  simp [hnd]

private lemma coeff_prod_filter_lt (S : Finset ℕ) (f : ℕ → ℕ) (k : ℕ) :
    (∏ i ∈ S, (1 - (Polynomial.X : Polynomial ℤ) ^ (f i))).coeff k =
      (∏ i ∈ S.filter (fun i => f i ≤ k), (1 - (Polynomial.X : Polynomial ℤ) ^ (f i))).coeff k := by
  have hsplit : (∏ i ∈ S, (1 - (Polynomial.X : Polynomial ℤ) ^ f i)) =
      (∏ i ∈ S.filter (fun i => f i ≤ k), (1 - (Polynomial.X : Polynomial ℤ) ^ f i)) *
        (∏ i ∈ S.filter (fun i => ¬ f i ≤ k), (1 - (Polynomial.X : Polynomial ℤ) ^ f i)) :=
    (Finset.prod_filter_mul_prod_filter_not S (fun i => f i ≤ k)
      (fun i => 1 - (Polynomial.X : Polynomial ℤ) ^ f i)).symm
  rw [hsplit]
  clear hsplit
  have hhi : ∀ T : Finset ℕ, (∀ i ∈ T, k < f i) →
      ∀ (q : Polynomial ℤ), (q * ∏ i ∈ T, (1 - (Polynomial.X : Polynomial ℤ) ^ f i)).coeff k = q.coeff k := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _ q; simp
    | insert a T ha ih =>
      intro hgt q
      rw [Finset.prod_insert ha, ← mul_assoc, ih (fun i hi => hgt i (Finset.mem_insert_of_mem hi))]
      exact coeff_mul_one_sub_Xpow_gt q (hgt a (Finset.mem_insert_self a T))
  exact hhi _ (fun i hi => by
    have hnot := (Finset.mem_filter.mp hi).2
    omega) _

private lemma listInvAux_spec (a : List ℤ) (ha0 : coeffAt a 0 = 1) :
    ∀ (m : ℕ) (accRev : List ℤ),
      accRev ≠ [] →
      (∀ k < accRev.length,
        (∑ j ∈ Finset.range (k + 1), coeffAt a j * coeffAt accRev.reverse (k - j)) =
          if k = 0 then 1 else 0) →
      (listInvAux (a.drop 1) m accRev).length = accRev.length + m ∧
      (∀ k < accRev.length + m,
        (∑ j ∈ Finset.range (k + 1), coeffAt a j * coeffAt (listInvAux (a.drop 1) m accRev) (k - j)) =
          if k = 0 then 1 else 0) := by
  intro m
  induction m with
  | zero =>
    intro accRev _ hinv
    refine ⟨by simp [listInvAux], fun k hk => ?_⟩
    simp only [listInvAux]
    exact hinv k (by simpa using hk)
  | succ m ih =>
    intro accRev hne hinv
    let nxt : ℤ := -((List.zipWith (· * ·) (a.drop 1) accRev).sum)
    let L : ℕ := accRev.length
    have hL_pos : 0 < L := List.length_pos_of_ne_nil hne
    have hrev_len : accRev.reverse.length = L := List.length_reverse
    have hzip_sum : (List.zipWith (· * ·) (a.drop 1) accRev).sum =
        ∑ j ∈ Finset.range L, coeffAt a (j + 1) * coeffAt accRev.reverse (L - 1 - j) := by
      have hgeneral : ∀ (u v : List ℤ),
          (List.zipWith (· * ·) u v).sum =
            ∑ j ∈ Finset.range v.length, coeffAt u j * coeffAt v.reverse (v.length - 1 - j) := by
        intro u
        induction u with
        | nil =>
          intro v; simp [coeffAt]
        | cons x xs ihu =>
          intro v
          cases v with
          | nil => simp
          | cons y ys =>
            simp only [List.zipWith_cons_cons, List.sum_cons, List.length_cons,
              Finset.sum_range_succ', Nat.sub_zero, List.reverse_cons]
            rw [ihu ys]
            have hc0 : coeffAt (x :: xs) 0 = x := rfl
            have hlast : coeffAt (ys.reverse ++ [y]) ys.length = y := by
              have hlen : ys.reverse.length = ys.length := List.length_reverse
              rw [← hlen, coeffAt_append_singleton]
            have hsub1 : ys.length + 1 - 1 = ys.length := by omega
            rw [hc0, hsub1, hlast]
            have hsum_congr : ∑ j ∈ Finset.range ys.length,
                coeffAt (x :: xs) (j + 1) * coeffAt (ys.reverse ++ [y]) (ys.length - (j + 1)) =
                ∑ j ∈ Finset.range ys.length, coeffAt xs j * coeffAt ys.reverse (ys.length - 1 - j) := by
              refine Finset.sum_congr rfl fun j hj => ?_
              have hj_lt : j < ys.length := Finset.mem_range.mp hj
              have hidx_lt : ys.length - 1 - j < ys.reverse.length := by
                rw [List.length_reverse]; omega
              have hc1 : coeffAt (x :: xs) (j + 1) = coeffAt xs j := rfl
              have hc2 : coeffAt (ys.reverse ++ [y]) (ys.length - (j + 1)) =
                  coeffAt ys.reverse (ys.length - 1 - j) := by
                rw [show ys.length - (j + 1) = ys.length - 1 - j by omega]
                exact coeffAt_append_left hidx_lt
              rw [hc1, hc2]
            rw [hsum_congr]; ring
      rw [hgeneral (a.drop 1) accRev]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [coeffAt_drop]
    have hnew : ∀ k < (nxt :: accRev).length,
        (∑ j ∈ Finset.range (k + 1), coeffAt a j * coeffAt (nxt :: accRev).reverse (k - j)) =
          if k = 0 then 1 else 0 := by
      intro k hk
      have hkL : k < L + 1 := by simpa [L] using hk
      rw [List.reverse_cons]
      by_cases hk_lt : k < L
      · have hcongr : ∑ j ∈ Finset.range (k + 1), coeffAt a j * coeffAt (accRev.reverse ++ [nxt]) (k - j) =
            ∑ j ∈ Finset.range (k + 1), coeffAt a j * coeffAt accRev.reverse (k - j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          have hlt : k - j < accRev.reverse.length := by rw [hrev_len]; omega
          rw [coeffAt_append_left hlt]
        rw [hcongr]
        exact hinv k hk_lt
      · have hk_eq : k = L := by omega
        subst hk_eq
        have hne0 : L ≠ 0 := hL_pos.ne'
        simp only [hne0, ↓reduceIte]
        rw [Finset.sum_range_succ', Nat.sub_zero]
        have hlast : coeffAt (accRev.reverse ++ [nxt]) L = nxt := by
          rw [← hrev_len]; exact coeffAt_append_singleton accRev.reverse nxt
        rw [ha0, hlast, one_mul]
        have hcongr : ∑ j ∈ Finset.range L,
            coeffAt a (j + 1) * coeffAt (accRev.reverse ++ [nxt]) (L - (j + 1)) =
            ∑ j ∈ Finset.range L, coeffAt a (j + 1) * coeffAt accRev.reverse (L - 1 - j) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hj_lt : j < L := Finset.mem_range.mp hj
          have hlt : L - 1 - j < accRev.reverse.length := by rw [hrev_len]; omega
          rw [show L - (j + 1) = L - 1 - j by omega, coeffAt_append_left hlt]
        rw [hcongr, ← hzip_sum]
        dsimp only [nxt]
        ring
    have hres := ih (nxt :: accRev) (List.cons_ne_nil _ _) hnew
    refine ⟨?_, ?_⟩
    · simp only [listInvAux]
      rw [hres.1, List.length_cons]
      omega
    · intro k hk
      simp only [listInvAux]
      have hk' : k < (nxt :: accRev).length + m := by
        simp only [List.length_cons]
        omega
      exact hres.2 k hk'

private lemma listInvTrunc_spec (N : ℕ) (a : List ℤ) (ha0 : coeffAt a 0 = 1) :
    (listInvTrunc N a).length = N ∧
    (∀ k < N, coeffAt (listMulTrunc N a (listInvTrunc N a)) k = if k = 0 then 1 else 0) := by
  cases N with
  | zero =>
    simp [listInvTrunc]
  | succ n =>
    have h0 : ∀ k < ([1] : List ℤ).length,
        (∑ j ∈ Finset.range (k + 1), coeffAt a j * coeffAt ([1] : List ℤ).reverse (k - j)) =
          if k = 0 then 1 else 0 := by
      intro k hk
      simp only [List.length_singleton] at hk
      have hk0 : k = 0 := by omega
      subst hk0
      rw [Finset.sum_range_one, Nat.sub_zero, ha0]
      rfl
    have haux := listInvAux_spec a ha0 n [1] (List.cons_ne_nil _ _) h0
    simp only [List.length_singleton, Nat.add_comm 1 n] at haux
    refine ⟨?_, ?_⟩
    · simpa [listInvTrunc] using haux.1
    · intro k hk
      rw [coeffAt_listMulTrunc_loc (n + 1) a (listInvTrunc (n + 1) a) k hk]
      simpa [listInvTrunc] using haux.2 k hk

private lemma listAdd_length (a b : List ℤ) :
    (listAdd a b).length = max a.length b.length := by
  induction a generalizing b with
  | nil => simp [listAdd]
  | cons x xs ih =>
    cases b with
    | nil => simp [listAdd]
    | cons y ys =>
      simp only [listAdd, List.length_cons, ih ys]
      omega

private lemma listMulTrunc_length_of_head_one (N : ℕ) (a b : List ℤ)
    (ha0 : coeffAt a 0 = 1) (hb : N ≤ b.length) :
    (listMulTrunc N a b).length = N := by
  cases N with
  | zero => simp [listMulTrunc]
  | succ n =>
    cases a with
    | nil => simp [coeffAt] at ha0
    | cons c cs =>
      have hc1 : c = 1 := ha0
      subst hc1
      simp only [listMulTrunc]
      have hscale1 : listScale 1 b = b := by
        unfold listScale; simp
      have htake : (List.take (n + 1) b).length = n + 1 := List.length_take_of_le hb
      rw [hscale1, List.length_take, listAdd_length, htake]
      omega

private lemma listAdd_head_one (a b : List ℤ) (ha : coeffAt a 0 = 1) (hb : coeffAt b 0 = 0) :
    coeffAt (listAdd a b) 0 = 1 := by
  cases a with
  | nil => simp [coeffAt] at ha
  | cons x xs =>
    cases b with
    | nil => exact ha
    | cons y ys =>
      change x + y = 1
      change x = 1 at ha
      change y = 0 at hb
      linarith

private lemma listMulTrunc_head_one (N : ℕ) (hN : 1 ≤ N) (a b : List ℤ)
    (ha : coeffAt a 0 = 1) (hb : coeffAt b 0 = 1) :
    coeffAt (listMulTrunc N a b) 0 = 1 := by
  rw [coeffAt_listMulTrunc_loc N a b 0 hN]
  simp [ha, hb]

private lemma phiStep_head_one (m N : ℕ) (hm : 1 ≤ m) (hN : 1 ≤ N) (a : List ℤ)
    (ha : coeffAt a 0 = 1) :
    coeffAt (phiStep m N a) 0 = 1 := by
  rw [coeffAt_phiStep m N a hN]
  have hm0 : ¬ m ≤ 0 := by omega
  simp [hm0, ha]

private lemma phiSeries_head_one (N : ℕ) (hN : 1 ≤ N) :
    coeffAt (phiSeries N) 0 = 1 := by
  have hgen : ∀ r : ℕ, coeffAt ((List.range r).foldl (fun acc i => phiStep (i + 1) N acc) [1]) 0 = 1 := by
    intro r
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact phiStep_head_one (r + 1) N (by omega) hN _ ih
  exact hgen (N - 1)

private lemma oddProdSeries_head_one (N : ℕ) (hN : 1 ≤ N) :
    coeffAt (oddProdSeries N) 0 = 1 := by
  have hgen : ∀ r : ℕ,
      coeffAt ((List.range r).foldl (fun acc m => if 2 * m + 1 < N then phiStep (2 * m + 1) N acc else acc) [1]) 0 = 1 := by
    intro r
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      split_ifs
      · exact phiStep_head_one (2 * r + 1) N (by omega) hN _ ih
      · exact ih
  exact hgen N

private lemma phiSeries_length_ge (N : ℕ) (hN : 1 ≤ N) : N ≤ (phiSeries N).length := by
  have hgen : ∀ r : ℕ, r < N → r + 1 ≤ ((List.range r).foldl (fun acc i => phiStep (i + 1) N acc) [1]).length := by
    intro r
    induction r with
    | zero => intro _; simp
    | succ r ih =>
      intro hrN
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      unfold phiStep listSub
      rw [listAdd_length]
      have hlen_app : r + 2 ≤ r + 1 + ((List.range r).foldl (fun acc i => phiStep (i + 1) N acc) [1]).length := by
        have ih' := ih (by omega)
        omega
      have hlen_take : r + 2 ≤ ((List.replicate (r + 1) 0 ++
          (List.range r).foldl (fun acc i => phiStep (i + 1) N acc) [1]).take N).length := by
        rw [List.length_take, List.length_append, List.length_replicate]
        omega
      have hlen_map : r + 2 ≤ (((List.replicate (r + 1) 0 ++
          (List.range r).foldl (fun acc i => phiStep (i + 1) N acc) [1]).take N).map Neg.neg).length := by
        simpa [List.length_map] using hlen_take
      exact le_trans hlen_map (le_max_right _ _)
  cases N with
  | zero => omega
  | succ n => exact hgen n (Nat.lt_succ_self n)

private lemma dilateSeries_length (d N : ℕ) (a : List ℤ) :
    (dilateSeries d N a).length = N := by
  simp [dilateSeries]

private lemma list_eq_of_length_and_coeffAt {N : ℕ} {a b : List ℤ}
    (ha : a.length = N) (hb : b.length = N) (hc : ∀ k < N, coeffAt a k = coeffAt b k) :
    a = b := by
  apply List.ext_getElem (ha.trans hb.symm)
  intro k hka hkb
  have hkN : k < N := by omega
  rw [← coeffAt_eq_getElem hka, ← coeffAt_eq_getElem hkb]
  exact hc k hkN

private lemma coeffAt_prod_odd_even_eq_phi (N : ℕ) :
    ∀ k < N, coeffAt (listMulTrunc N (oddProdSeries N) (dilateSeries 2 N (phiSeries N))) k =
      coeffAt (phiSeries N) k := by
  intro k hk
  let oddP : Polynomial ℤ :=
    ∏ m ∈ Finset.range N, if 2 * m + 1 < N then (1 - (Polynomial.X : Polynomial ℤ) ^ (2 * m + 1)) else 1
  let phiP : Polynomial ℤ := ∏ i ∈ Finset.range (N - 1), (1 - (Polynomial.X : Polynomial ℤ) ^ (i + 1))
  let dilP : Polynomial ℤ := (toPoly N (phiSeries N)).comp (Polynomial.X ^ 2)
  have hmul := coeffAt_listMulTrunc_poly_loc (N := N) (a := oddProdSeries N)
    (b := dilateSeries 2 N (phiSeries N)) (p := oddP) (q := dilP)
    (coeffAt_oddProdSeries N) (fun j hj => coeffAt_dilateSeries2 N (phiSeries N) hj) hk
  rw [hmul]
  have hcomp_eq : ∀ j < N, dilP.coeff j = (phiP.comp (Polynomial.X ^ 2)).coeff j := fun j hj =>
    toPoly_comp_X2_prod (fun r hr => by rw [coeff_toPoly_lt _ hr, coeffAt_phiSeries N r hr]) hj
  have hdil_replace : (oddP * dilP).coeff k = (oddP * phiP.comp (Polynomial.X ^ 2)).coeff k := by
    rw [Polynomial.coeff_mul, Polynomial.coeff_mul]
    refine Finset.sum_congr rfl fun xy hxy => ?_
    have hy_lt : xy.2 < N := by
      have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hxy
      omega
    rw [hcomp_eq xy.2 hy_lt]
  rw [hdil_replace, coeffAt_phiSeries N k hk]
  have hphi_comp : phiP.comp (Polynomial.X ^ 2) =
      ∏ i ∈ Finset.range (N - 1), (1 - (Polynomial.X : Polynomial ℤ) ^ (2 * (i + 1))) := by
    dsimp [phiP]
    rw [Polynomial.prod_comp]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Polynomial.sub_comp, Polynomial.one_comp, Polynomial.pow_comp, Polynomial.X_comp,
      ← pow_mul]
  rw [hphi_comp]
  have hodd_filter : oddP =
      ∏ m ∈ (Finset.range N).filter (fun m => 2 * m + 1 < N),
        (1 - (Polynomial.X : Polynomial ℤ) ^ (2 * m + 1)) := by
    dsimp [oddP]
    rw [← Finset.prod_filter_mul_prod_filter_not (Finset.range N) (fun m => 2 * m + 1 < N)]
    have h1 : (∏ m ∈ (Finset.range N).filter (fun m => ¬ 2 * m + 1 < N),
        if 2 * m + 1 < N then (1 - (Polynomial.X : Polynomial ℤ) ^ (2 * m + 1)) else 1) = 1 :=
      Finset.prod_eq_one fun m hm => by simp [(Finset.mem_filter.mp hm).2]
    have h2 : (∏ m ∈ (Finset.range N).filter (fun m => 2 * m + 1 < N),
        if 2 * m + 1 < N then (1 - (Polynomial.X : Polynomial ℤ) ^ (2 * m + 1)) else 1) =
        ∏ m ∈ (Finset.range N).filter (fun m => 2 * m + 1 < N),
          (1 - (Polynomial.X : Polynomial ℤ) ^ (2 * m + 1)) :=
      Finset.prod_congr rfl fun m hm => by simp [(Finset.mem_filter.mp hm).2]
    rw [h1, mul_one, h2]
  rw [hodd_filter]
  have hodd_img : (∏ m ∈ (Finset.range N).filter (fun m => 2 * m + 1 < N),
      (1 - (Polynomial.X : Polynomial ℤ) ^ (2 * m + 1))) =
      ∏ r ∈ (Finset.Icc 1 (N - 1)).filter (fun r => r % 2 = 1),
        (1 - (Polynomial.X : Polynomial ℤ) ^ r) := by
    refine Finset.prod_bij (fun m _ => 2 * m + 1) ?_ ?_ ?_ ?_
    · intro m hm
      have hm' := (Finset.mem_filter.mp hm).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro m1 _ m2 _ h; omega
    · intro r hr
      rcases Finset.mem_filter.mp hr with ⟨hrI, hrO⟩
      rcases Finset.mem_Icc.mp hrI with ⟨hr1, hrN⟩
      exact ⟨r / 2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, by omega⟩
    · intro _ _; rfl
  have heven_filt : ((∏ i ∈ Finset.range (N - 1),
        (1 - (Polynomial.X : Polynomial ℤ) ^ (2 * (i + 1)))) : Polynomial ℤ) =
      ((∏ i ∈ (Finset.range (N - 1)).filter (fun i => 2 * (i + 1) ≤ k),
          (1 - (Polynomial.X : Polynomial ℤ) ^ (2 * (i + 1)))) *
        (∏ i ∈ (Finset.range (N - 1)).filter (fun i => ¬ 2 * (i + 1) ≤ k),
          (1 - (Polynomial.X : Polynomial ℤ) ^ (2 * (i + 1))))) :=
    (Finset.prod_filter_mul_prod_filter_not _ (fun i => 2 * (i + 1) ≤ k) _).symm
  have hdrop_big : ∀ (q : Polynomial ℤ) (T : Finset ℕ), (∀ i ∈ T, k < 2 * (i + 1)) →
      (q * ∏ i ∈ T, (1 - (Polynomial.X : Polynomial ℤ) ^ (2 * (i + 1)))).coeff k = q.coeff k := by
    intro q T
    induction T using Finset.induction_on generalizing q with
    | empty => intro _; simp
    | insert a T ha ih =>
      intro hgt
      rw [Finset.prod_insert ha, ← mul_assoc, ih _ (fun i hi => hgt i (Finset.mem_insert_of_mem hi))]
      exact coeff_mul_one_sub_Xpow_gt _ (hgt a (Finset.mem_insert_self a T))
  rw [hodd_img, heven_filt, ← mul_assoc, hdrop_big _ _ (fun i hi => by
    have hnot := (Finset.mem_filter.mp hi).2; omega)]
  have heven_img : (∏ i ∈ (Finset.range (N - 1)).filter (fun i => 2 * (i + 1) ≤ k),
      (1 - (Polynomial.X : Polynomial ℤ) ^ (2 * (i + 1)))) =
      ∏ r ∈ ((Finset.Icc 1 (N - 1)).filter (fun r => r % 2 = 0)).filter (fun r => r ≤ k),
        (1 - (Polynomial.X : Polynomial ℤ) ^ r) := by
    refine Finset.prod_bij (fun i _ => 2 * (i + 1)) ?_ ?_ ?_ ?_
    · intro i hi
      rcases Finset.mem_filter.mp hi with ⟨_, hik⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩, hik⟩
    · intro i1 _ i2 _ h; omega
    · intro r hr
      rcases Finset.mem_filter.mp hr with ⟨hrE, hrk⟩
      rcases Finset.mem_filter.mp hrE with ⟨hrI, hr0⟩
      rcases Finset.mem_Icc.mp hrI with ⟨hr1, hrN⟩
      exact ⟨r / 2 - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, by omega⟩
    · intro _ _; rfl
  rw [heven_img]
  have hodd_filt2 : ((∏ r ∈ (Finset.Icc 1 (N - 1)).filter (fun r => r % 2 = 1),
        (1 - (Polynomial.X : Polynomial ℤ) ^ r)) *
      (∏ r ∈ ((Finset.Icc 1 (N - 1)).filter (fun r => r % 2 = 0)).filter (fun r => r ≤ k),
        (1 - (Polynomial.X : Polynomial ℤ) ^ r))).coeff k =
      ((∏ r ∈ ((Finset.Icc 1 (N - 1)).filter (fun r => r % 2 = 1)).filter (fun r => r ≤ k),
        (1 - (Polynomial.X : Polynomial ℤ) ^ r)) *
      (∏ r ∈ ((Finset.Icc 1 (N - 1)).filter (fun r => r % 2 = 0)).filter (fun r => r ≤ k),
        (1 - (Polynomial.X : Polynomial ℤ) ^ r))).coeff k := by
    have hsplit_o : (∏ r ∈ (Finset.Icc 1 (N - 1)).filter (fun r => r % 2 = 1),
          (1 - (Polynomial.X : Polynomial ℤ) ^ r)) =
        (∏ r ∈ ((Finset.Icc 1 (N - 1)).filter (fun r => r % 2 = 1)).filter (fun r => r ≤ k),
          (1 - (Polynomial.X : Polynomial ℤ) ^ r)) *
        (∏ r ∈ ((Finset.Icc 1 (N - 1)).filter (fun r => r % 2 = 1)).filter (fun r => ¬ r ≤ k),
          (1 - (Polynomial.X : Polynomial ℤ) ^ r)) :=
      (Finset.prod_filter_mul_prod_filter_not _ (fun r => r ≤ k) _).symm
    rw [hsplit_o, mul_right_comm]
    have hdrop_o : ∀ (q : Polynomial ℤ) (T : Finset ℕ), (∀ r ∈ T, k < r) →
        (q * ∏ r ∈ T, (1 - (Polynomial.X : Polynomial ℤ) ^ r)).coeff k = q.coeff k := by
      intro q T
      induction T using Finset.induction_on generalizing q with
      | empty => intro _; simp
      | insert a T ha ih =>
        intro hgt
        rw [Finset.prod_insert ha, ← mul_assoc, ih _ (fun r hr => hgt r (Finset.mem_insert_of_mem hr))]
        exact coeff_mul_one_sub_Xpow_gt _ (hgt a (Finset.mem_insert_self a T))
    exact hdrop_o _ _ (fun r hr => by have hnot := (Finset.mem_filter.mp hr).2; omega)
  rw [hodd_filt2]
  have hmerge : (∏ r ∈ ((Finset.Icc 1 (N - 1)).filter (fun r => r % 2 = 1)).filter (fun r => r ≤ k),
        (1 - (Polynomial.X : Polynomial ℤ) ^ r)) *
      (∏ r ∈ ((Finset.Icc 1 (N - 1)).filter (fun r => r % 2 = 0)).filter (fun r => r ≤ k),
        (1 - (Polynomial.X : Polynomial ℤ) ^ r)) =
      ∏ r ∈ (Finset.Icc 1 (N - 1)).filter (fun r => r ≤ k),
        (1 - (Polynomial.X : Polynomial ℤ) ^ r) := by
    rw [Finset.filter_comm (p := fun r => r % 2 = 1) (q := fun r => r ≤ k),
      Finset.filter_comm (p := fun r => r % 2 = 0) (q := fun r => r ≤ k)]
    have hnot0 : ∀ r, r % 2 = 0 ↔ ¬ r % 2 = 1 := fun r => by omega
    simp_rw [hnot0]
    exact Finset.prod_filter_mul_prod_filter_not ((Finset.Icc 1 (N - 1)).filter (fun r => r ≤ k))
      (fun r => r % 2 = 1) (fun r => 1 - (Polynomial.X : Polynomial ℤ) ^ r)
  rw [hmerge]
  have hphi_split : phiP =
      (∏ r ∈ (Finset.Icc 1 (N - 1)).filter (fun r => r ≤ k),
        (1 - (Polynomial.X : Polynomial ℤ) ^ r)) *
      (∏ r ∈ (Finset.Icc 1 (N - 1)).filter (fun r => ¬ r ≤ k),
        (1 - (Polynomial.X : Polynomial ℤ) ^ r)) := by
    have hbi : phiP = ∏ r ∈ Finset.Icc 1 (N - 1), (1 - (Polynomial.X : Polynomial ℤ) ^ r) := by
      dsimp [phiP]
      refine Finset.prod_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
      · intro i hi; rw [Finset.mem_range] at hi; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro a _ b _ h; omega
      · intro r hr; rw [Finset.mem_Icc] at hr; exact ⟨r - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro _ _; rfl
    rw [hbi]
    exact (Finset.prod_filter_mul_prod_filter_not (Finset.Icc 1 (N - 1)) (fun r => r ≤ k) _).symm
  change (∏ r ∈ (Finset.Icc 1 (N - 1)).filter (fun r => r ≤ k),
      (1 - (Polynomial.X : Polynomial ℤ) ^ r)).coeff k = phiP.coeff k
  rw [hphi_split]
  have hdrop_phi : ∀ (q : Polynomial ℤ) (T : Finset ℕ), (∀ r ∈ T, k < r) →
      (q * ∏ r ∈ T, (1 - (Polynomial.X : Polynomial ℤ) ^ r)).coeff k = q.coeff k := by
    intro q T
    induction T using Finset.induction_on generalizing q with
    | empty => intro _; simp
    | insert a T ha ih =>
      intro hgt
      rw [Finset.prod_insert ha, ← mul_assoc, ih _ (fun r hr => hgt r (Finset.mem_insert_of_mem hr))]
      exact coeff_mul_one_sub_Xpow_gt _ (hgt a (Finset.mem_insert_self a T))
  exact (hdrop_phi _ _ (fun r hr => by have hnot := (Finset.mem_filter.mp hr).2; omega)).symm

/-- **Block 2 (`CRY-466`, Part 1):** All-orders Euler odd-even `q`-series product identity
`oddProdSeries N * phi(q^2) = phi(q)` truncated to `N`, for ALL `N : ℕ`. -/
theorem phiSeries_odd_even_factor (N : ℕ) :
    listMulTrunc N (oddProdSeries N) (dilateSeries 2 N (phiSeries N)) =
      (phiSeries N).take N := by
  cases N with
  | zero => simp [listMulTrunc]
  | succ n =>
    have hlenL : (listMulTrunc (n + 1) (oddProdSeries (n + 1))
        (dilateSeries 2 (n + 1) (phiSeries (n + 1)))).length = n + 1 :=
      listMulTrunc_length_of_head_one (n + 1) _ _
        (oddProdSeries_head_one (n + 1) (by omega)) (dilateSeries_length 2 (n + 1) _).ge
    have hlenR : ((phiSeries (n + 1)).take (n + 1)).length = n + 1 := by
      rw [List.length_take]
      exact min_eq_left (phiSeries_length_ge (n + 1) (by omega))
    apply list_eq_of_length_and_coeffAt hlenL hlenR
    intro k hk
    rw [coeffAt_take_loc (n + 1) _ k hk]
    exact coeffAt_prod_odd_even_eq_phi (n + 1) k hk

private lemma oddProdSeries_pow2_len (N : ℕ) :
    (listSqTrunc N (oddProdSeries N)).length = N := by
  cases N with
  | zero => simp [listSqTrunc, listMulTrunc]
  | succ n =>
    cases n with
    | zero =>
      simp [listSqTrunc, oddProdSeries, listMulTrunc, listAdd, listScale]
    | succ m =>
      have hod : 2 * 0 + 1 < m + 2 := by omega
      have hfold_len : ∀ (r s : ℕ), s < r → (2 * s + 1 < m + 2 →
          2 * s + 2 ≤ ((List.range r).foldl (fun acc t =>
            if 2 * t + 1 < m + 2 then phiStep (2 * t + 1) (m + 2) acc else acc) [1]).length) := by
        intro r
        induction r with
        | zero => intro s hs _; omega
        | succ r ihr =>
          intro s hs hlt
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
          by_cases hlt_r : 2 * r + 1 < m + 2
          · simp only [hlt_r, ↓reduceIte]
            have hne : ((List.range r).foldl (fun acc t =>
                if 2 * t + 1 < m + 2 then phiStep (2 * t + 1) (m + 2) acc else acc) [1]) ≠ [] := by
              intro he
              have hhd : ∀ t, coeffAt ((List.range t).foldl (fun acc u =>
                  if 2 * u + 1 < m + 2 then phiStep (2 * u + 1) (m + 2) acc else acc) [1]) 0 = 1 := by
                intro t
                induction t with
                | zero => rfl
                | succ t iht =>
                  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
                  split_ifs
                  · exact phiStep_head_one (2 * t + 1) (m + 2) (by omega) (by omega) _ iht
                  · exact iht
              have h0 := hhd r
              rw [he] at h0
              simp [coeffAt] at h0
            by_cases hsr : s = r
            · subst hsr
              have hlen_pos : 1 ≤ ((List.range s).foldl (fun acc t =>
                  if 2 * t + 1 < m + 2 then phiStep (2 * t + 1) (m + 2) acc else acc) [1]).length :=
                List.length_pos_of_ne_nil hne
              have hlen_take : 2 * s + 2 ≤ ((List.replicate (2 * s + 1) 0 ++
                  (List.range s).foldl (fun acc t =>
                    if 2 * t + 1 < m + 2 then phiStep (2 * t + 1) (m + 2) acc else acc) [1]).take (m + 2)).length := by
                rw [List.length_take, List.length_append, List.length_replicate]
                omega
              have hlen_map : 2 * s + 2 ≤ (((List.replicate (2 * s + 1) 0 ++
                  (List.range s).foldl (fun acc t =>
                    if 2 * t + 1 < m + 2 then phiStep (2 * t + 1) (m + 2) acc else acc) [1]).take (m + 2)).map Neg.neg).length := by
                simpa [List.length_map] using hlen_take
              unfold phiStep listSub
              rw [listAdd_length]
              exact le_trans hlen_map (le_max_right _ _)
            · have hlen_mono : ∀ (a : List ℤ) (d : ℕ), a.length ≤ (phiStep d (m + 2) a).length ∨
                  (m + 2) ≤ (phiStep d (m + 2) a).length := by
                intro a d
                by_cases ha : a.length ≤ m + 2
                · left; unfold phiStep listSub; rw [listAdd_length, List.length_take]; omega
                · right; unfold phiStep listSub; rw [listAdd_length, List.length_take]; omega
              have hprev := ihr s (by omega) hlt
              rcases hlen_mono ((List.range r).foldl (fun acc t =>
                  if 2 * t + 1 < m + 2 then phiStep (2 * t + 1) (m + 2) acc else acc) [1]) (2 * r + 1) with hle | hge
              · omega
              · omega
          · simp only [hlt_r, ↓reduceIte]
            have hne : s ≠ r := fun h => hlt_r (h ▸ hlt)
            exact ihr s (by omega) hlt
      have hlen_ge : m + 1 ≤ (oddProdSeries (m + 2)).length := by
        have hb := hfold_len (m + 2) (m / 2) (by omega) (by omega)
        change 2 * (m / 2) + 2 ≤ (oddProdSeries (m + 2)).length at hb
        omega
      have hlen2 : 2 ≤ (oddProdSeries (m + 2)).length := by
        have hb0 := hfold_len (m + 2) 0 (by omega) hod
        change 2 ≤ (oddProdSeries (m + 2)).length at hb0
        exact hb0
      have hhead : oddProdSeries (m + 2) = 1 :: (oddProdSeries (m + 2)).drop 1 := by
        have h1 := oddProdSeries_head_one (m + 2) (by omega)
        cases h : oddProdSeries (m + 2) with
        | nil => rw [h] at h1; simp [coeffAt] at h1
        | cons x xs =>
          rw [h] at h1
          have hx : x = 1 := h1
          subst hx
          rfl
      have h2nd : coeffAt (oddProdSeries (m + 2)) 1 ≠ 0 := by
        rw [coeffAt_oddProdSeries (m + 2) 1 (by omega)]
        have hprod : (∏ t ∈ Finset.range (m + 2),
            if 2 * t + 1 < m + 2 then (1 - (Polynomial.X : Polynomial ℤ) ^ (2 * t + 1)) else 1) =
            (1 - Polynomial.X) *
            ∏ t ∈ (Finset.range (m + 2)).erase 0,
              if 2 * t + 1 < m + 2 then (1 - (Polynomial.X : Polynomial ℤ) ^ (2 * t + 1)) else 1 := by
          have h0mem : (0 : ℕ) ∈ Finset.range (m + 2) := Finset.mem_range.mpr (by omega)
          rw [← Finset.mul_prod_erase (Finset.range (m + 2)) _ h0mem]
          simp [hod]
        rw [hprod]
        have htail : ∀ T : Finset ℕ, (∀ t ∈ T, t ≠ 0) →
            ∀ (q : Polynomial ℤ), (q * ∏ t ∈ T,
              if 2 * t + 1 < m + 2 then (1 - (Polynomial.X : Polynomial ℤ) ^ (2 * t + 1)) else 1).coeff 1 = q.coeff 1 := by
          intro T
          induction T using Finset.induction_on with
          | empty => intro _ q; simp
          | insert a T ha ih =>
            intro hne q
            rw [Finset.prod_insert ha, ← mul_assoc, ih (fun t ht => hne t (Finset.mem_insert_of_mem ht))]
            have ha0 : a ≠ 0 := hne a (Finset.mem_insert_self a T)
            split_ifs
            · exact coeff_mul_one_sub_Xpow_gt _ (by omega)
            · simp
        rw [htail _ (fun t ht => (Finset.mem_erase.mp ht).1) (1 - Polynomial.X)]
        simp [Polynomial.coeff_one]
      have hdrop_ne0 : ∃ c cs, (oddProdSeries (m + 2)).drop 1 = c :: cs ∧ c ≠ 0 := by
        cases hd : (oddProdSeries (m + 2)).drop 1 with
        | nil =>
          exfalso
          have hlen1 : (oddProdSeries (m + 2)).length ≤ 1 := by
            rw [hhead, hd]; simp
          omega
        | cons c cs =>
          refine ⟨c, cs, rfl, ?_⟩
          have hc1 : coeffAt (oddProdSeries (m + 2)) 1 = c := by
            rw [hhead, hd]; rfl
          rw [← hc1]; exact h2nd
      rcases hdrop_ne0 with ⟨c, cs, hdrop, hc0⟩
      unfold listSqTrunc
      conv_lhs => rw [hhead, hdrop]
      have houter : listMulTrunc (m + 2) (1 :: c :: cs) (1 :: c :: cs) =
          List.take (m + 2) (listAdd (List.take (m + 2) (listScale 1 (1 :: c :: cs)))
            (0 :: listMulTrunc (m + 1) (c :: cs) (1 :: c :: cs))) := rfl
      have hlen1cc : m + 1 ≤ (1 :: c :: cs).length := by
        rw [← hdrop, ← hhead]; exact hlen_ge
      have htail_len : m + 1 ≤ (listMulTrunc (m + 1) (c :: cs) (1 :: c :: cs)).length := by
        have hinner : listMulTrunc (m + 1) (c :: cs) (1 :: c :: cs) =
            List.take (m + 1) (listAdd (List.take (m + 1) (listScale c (1 :: c :: cs)))
              (0 :: listMulTrunc m cs (1 :: c :: cs))) := rfl
        rw [hinner, List.length_take, listAdd_length, List.length_take]
        have hsc : (listScale c (1 :: c :: cs)).length = (1 :: c :: cs).length := by
          simp [listScale, hc0]
        rw [hsc]
        exact Nat.le_min.mpr ⟨le_rfl, le_trans (Nat.le_min.mpr ⟨le_rfl, hlen1cc⟩) (le_max_left _ _)⟩
      rw [houter, List.length_take, listAdd_length, List.length_cons]
      exact min_eq_left (le_trans (Nat.succ_le_succ htail_len) (le_max_right _ _))

private lemma poly_mod_mul_congr {N : ℕ} {p₁ p₂ q₁ q₂ : Polynomial ℤ}
    (hp : ∀ k < N, p₁.coeff k = p₂.coeff k)
    (hq : ∀ k < N, q₁.coeff k = q₂.coeff k) :
    ∀ k < N, (p₁ * q₁).coeff k = (p₂ * q₂).coeff k := by
  intro k hk
  rw [Polynomial.coeff_mul, Polynomial.coeff_mul]
  refine Finset.sum_congr rfl fun xy hxy => ?_
  have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hxy
  rw [hp xy.1 (by omega), hq xy.2 (by omega)]

private lemma poly_mod_pow_congr {N : ℕ} {p₁ p₂ : Polynomial ℤ}
    (hp : ∀ k < N, p₁.coeff k = p₂.coeff k) (m : ℕ) :
    ∀ k < N, (p₁ ^ m).coeff k = (p₂ ^ m).coeff k := by
  induction m with
  | zero => intro k _; simp
  | succ m ih =>
    rw [pow_succ, pow_succ]
    exact poly_mod_mul_congr ih hp

/-- **Block 2 (`CRY-466`, Part 2):** All-orders identity `Z1_strSeries N = listPow8Trunc N (oddProdSeries N)`
for ALL `N : ℕ` (extending `Z1_L2_series_check` beyond `N = 12`). -/
theorem z1_strSeries_eq_oddProdPow8 (N : ℕ) :
    Z1_strSeries N = listPow8Trunc N (oddProdSeries N) := by
  cases N with
  | zero =>
    simp [Z1_strSeries, listPow8Trunc, listSqTrunc, listMulTrunc]
  | succ n =>
    let N := n + 1
    have hN1 : 1 ≤ N := by omega
    have hphi_hd : coeffAt (phiSeries N) 0 = 1 := phiSeries_head_one N hN1
    have hodd_hd : coeffAt (oddProdSeries N) 0 = 1 := oddProdSeries_head_one N hN1
    have hp2_hd : coeffAt (dilateSeries 2 N (phiSeries N)) 0 = 1 := by
      rw [coeffAt_dilateSeries2 N _ hN1]
      have hsub : ∀ q : Polynomial ℤ, (q.comp (Polynomial.X ^ 2)).coeff 0 = q.coeff 0 := by
        intro q
        induction q using Polynomial.induction_on' with
        | add p1 p2 ih1 ih2 => simp [Polynomial.add_comp, ih1, ih2]
        | monomial m c =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
            Polynomial.pow_comp, Polynomial.X_comp, ← pow_mul, Polynomial.coeff_C_mul_X_pow,
            Polynomial.coeff_C_mul_X_pow]
          split_ifs with h1 h2 <;> omega
      rw [hsub, coeff_toPoly_lt _ hN1, hphi_hd]
    have hinv_phi := listInvTrunc_spec N (phiSeries N) hphi_hd
    have hinv_p2 := listInvTrunc_spec N (dilateSeries 2 N (phiSeries N)) hp2_hd
    have hphi_sq_len : (listSqTrunc N (phiSeries N)).length = N :=
      listMulTrunc_length_of_head_one N _ _ hphi_hd (phiSeries_length_ge N hN1)
    have hphi_sq_hd : coeffAt (listSqTrunc N (phiSeries N)) 0 = 1 :=
      listMulTrunc_head_one N hN1 _ _ hphi_hd hphi_hd
    have hth4_len : (theta4FromPhi N).length = N :=
      listMulTrunc_length_of_head_one N _ _ hphi_sq_hd hinv_p2.1.ge
    have hinv_p2_hd : coeffAt (listInvTrunc N (dilateSeries 2 N (phiSeries N))) 0 = 1 := by
      have h0 := hinv_p2.2 0 hN1
      rw [coeffAt_listMulTrunc_loc N _ _ 0 hN1] at h0
      simp only [Nat.zero_add, Finset.sum_range_one, Nat.sub_zero, hp2_hd, one_mul, ↓reduceIte] at h0
      exact h0
    have hinv_phi_hd : coeffAt (listInvTrunc N (phiSeries N)) 0 = 1 := by
      have h0 := hinv_phi.2 0 hN1
      rw [coeffAt_listMulTrunc_loc N _ _ 0 hN1] at h0
      simp only [Nat.zero_add, Finset.sum_range_one, Nat.sub_zero, hphi_hd, one_mul, ↓reduceIte] at h0
      exact h0
    have hth4_hd : coeffAt (theta4FromPhi N) 0 = 1 :=
      listMulTrunc_head_one N hN1 _ _ hphi_sq_hd hinv_p2_hd
    have hpow8_len_hd : ∀ (a : List ℤ), a.length = N → coeffAt a 0 = 1 →
        (listPow8Trunc N a).length = N ∧ coeffAt (listPow8Trunc N a) 0 = 1 := by
      intro a ha_len ha_hd
      have ha2_len : (listSqTrunc N a).length = N :=
        listMulTrunc_length_of_head_one N a a ha_hd ha_len.ge
      have ha2_hd : coeffAt (listSqTrunc N a) 0 = 1 :=
        listMulTrunc_head_one N hN1 a a ha_hd ha_hd
      have ha4_len : (listSqTrunc N (listSqTrunc N a)).length = N :=
        listMulTrunc_length_of_head_one N _ _ ha2_hd ha2_len.ge
      have ha4_hd : coeffAt (listSqTrunc N (listSqTrunc N a)) 0 = 1 :=
        listMulTrunc_head_one N hN1 _ _ ha2_hd ha2_hd
      exact ⟨listMulTrunc_length_of_head_one N _ _ ha4_hd ha4_len.ge,
        listMulTrunc_head_one N hN1 _ _ ha4_hd ha4_hd⟩
    have hPF := hpow8_len_hd (theta4FromPhi N) hth4_len hth4_hd
    have heta := hpow8_len_hd (listInvTrunc N (phiSeries N)) hinv_phi.1 hinv_phi_hd
    have hZ_len : (Z1_strSeries N).length = N :=
      listMulTrunc_length_of_head_one N _ _ hPF.2 heta.1.ge
    have hodd_sq_len : (listSqTrunc N (oddProdSeries N)).length = N := oddProdSeries_pow2_len N
    have hodd_sq_hd : coeffAt (listSqTrunc N (oddProdSeries N)) 0 = 1 :=
      listMulTrunc_head_one N hN1 _ _ hodd_hd hodd_hd
    have hodd4_len : (listSqTrunc N (listSqTrunc N (oddProdSeries N))).length = N :=
      listMulTrunc_length_of_head_one N _ _ hodd_sq_hd hodd_sq_len.ge
    have hodd4_hd : coeffAt (listSqTrunc N (listSqTrunc N (oddProdSeries N))) 0 = 1 :=
      listMulTrunc_head_one N hN1 _ _ hodd_sq_hd hodd_sq_hd
    have hO_len : (listPow8Trunc N (oddProdSeries N)).length = N :=
      listMulTrunc_length_of_head_one N _ _ hodd4_hd hodd4_len.ge
    apply list_eq_of_length_and_coeffAt hZ_len hO_len
    intro k hk
    let P := toPoly N (phiSeries N)
    let P2 := toPoly N (dilateSeries 2 N (phiSeries N))
    let Q := toPoly N (oddProdSeries N)
    let IP := toPoly N (listInvTrunc N (phiSeries N))
    let IP2 := toPoly N (listInvTrunc N (dilateSeries 2 N (phiSeries N)))
    have hP : ∀ j < N, coeffAt (phiSeries N) j = P.coeff j := fun j hj => (coeff_toPoly_lt _ hj).symm
    have hP2 : ∀ j < N, coeffAt (dilateSeries 2 N (phiSeries N)) j = P2.coeff j := fun j hj => (coeff_toPoly_lt _ hj).symm
    have hQ : ∀ j < N, coeffAt (oddProdSeries N) j = Q.coeff j := fun j hj => (coeff_toPoly_lt _ hj).symm
    have hIP : ∀ j < N, coeffAt (listInvTrunc N (phiSeries N)) j = IP.coeff j := fun j hj => (coeff_toPoly_lt _ hj).symm
    have hIP2 : ∀ j < N, coeffAt (listInvTrunc N (dilateSeries 2 N (phiSeries N))) j = IP2.coeff j :=
      fun j hj => (coeff_toPoly_lt _ hj).symm
    have hth4_c : ∀ j < N, coeffAt (theta4FromPhi N) j = (P ^ 2 * IP2).coeff j := by
      intro j hj
      unfold theta4FromPhi
      refine coeffAt_listMulTrunc_poly_loc (fun r hr => ?_) hIP2 hj
      rw [pow_two]
      exact coeffAt_listMulTrunc_poly_loc hP hP hr
    have hPF_c : ∀ j < N, coeffAt (thetaPFSeries N) j = ((P ^ 2 * IP2) ^ 8).coeff j :=
      fun j hj => coeffAt_listPow8_poly hth4_c hj
    have heta_c : ∀ j < N, coeffAt (etaInv8Series N) j = (IP ^ 8).coeff j :=
      fun j hj => coeffAt_listPow8_poly hIP hj
    have hZ_c : coeffAt (Z1_strSeries N) k = (((P ^ 2 * IP2) ^ 8) * (IP ^ 8)).coeff k := by
      unfold Z1_strSeries
      exact coeffAt_listMulTrunc_poly_loc hPF_c heta_c hk
    have hO_c : coeffAt (listPow8Trunc N (oddProdSeries N)) k = (Q ^ 8).coeff k :=
      coeffAt_listPow8_poly hQ hk
    have hQP2_eq_P : ∀ j < N, (Q * P2).coeff j = P.coeff j := by
      intro j hj
      rw [← coeffAt_listMulTrunc_poly_loc hQ hP2 hj, coeffAt_prod_odd_even_eq_phi N j hj, hP j hj]
    have hPIP_eq_1 : ∀ j < N, (P * IP).coeff j = (1 : Polynomial ℤ).coeff j := by
      intro j hj
      rw [← coeffAt_listMulTrunc_poly_loc hP hIP hj, hinv_phi.2 j hj]
      cases j with
      | zero => simp
      | succ m => simp [Polynomial.coeff_one]
    have hP2IP2_eq_1 : ∀ j < N, (P2 * IP2).coeff j = (1 : Polynomial ℤ).coeff j := by
      intro j hj
      rw [← coeffAt_listMulTrunc_poly_loc hP2 hIP2 hj, hinv_p2.2 j hj]
      cases j with
      | zero => simp
      | succ m => simp [Polynomial.coeff_one]
    have hPIP2_eq_Q : ∀ j < N, (P * IP2).coeff j = Q.coeff j := by
      intro j hj
      have h1 : ((Q * P2) * IP2).coeff j = (P * IP2).coeff j :=
        poly_mod_mul_congr hQP2_eq_P (fun _ _ => rfl) j hj
      have h2 : (Q * (P2 * IP2)).coeff j = (Q * 1).coeff j :=
        poly_mod_mul_congr (fun _ _ => rfl) hP2IP2_eq_1 j hj
      rw [mul_assoc] at h1
      rw [h1, mul_one] at h2
      exact h2
    have hbase_eq : ∀ j < N, (P ^ 2 * IP2 * IP).coeff j = Q.coeff j := by
      intro j hj
      have hring : P ^ 2 * IP2 * IP = (P * IP) * (P * IP2) := by ring
      rw [hring]
      have h1 : ((P * IP) * (P * IP2)).coeff j = (1 * (P * IP2)).coeff j :=
        poly_mod_mul_congr hPIP_eq_1 (fun _ _ => rfl) j hj
      rw [h1, one_mul, hPIP2_eq_Q j hj]
    have hpow8_eq := poly_mod_pow_congr hbase_eq 8 k hk
    rw [hZ_c, hO_c, ← mul_pow, hpow8_eq]

/-- **Block 2 (`CRY-466`, Part 3):** Uniform coefficient match between `Z1_strSeries N` and
`(prodOddMinus8 M)` for ALL `M, N, k` with `k < N` and `k ≤ 2 * M + 2`. -/
theorem z1_strSeries_matches_prodOddMinus8 (M N k : ℕ)
    (hkN : k < N) (hkM : k ≤ 2 * M + 2) :
    coeffAt (Z1_strSeries N) k = (prodOddMinus8 M).coeff k := by
  rw [z1_strSeries_eq_oddProdPow8 N]
  let P_oddN : Polynomial ℤ :=
    ∏ m ∈ Finset.range N, if 2 * m + 1 < N then (1 - (Polynomial.X : Polynomial ℤ) ^ (2 * m + 1)) else 1
  let P_oddM : Polynomial ℤ :=
    ∏ m ∈ Finset.range (M + 1), (1 - (Polynomial.X : Polynomial ℤ) ^ (2 * m + 1))
  have hpow8_N : coeffAt (listPow8Trunc N (oddProdSeries N)) k = (P_oddN ^ 8).coeff k :=
    coeffAt_listPow8_poly (coeffAt_oddProdSeries N) hkN
  have hprodM : prodOddMinus8 M = P_oddM ^ 8 := by
    have hbase : ∀ m : ℕ, prodOddMinus8 m =
        (∏ j ∈ Finset.range (m + 1), (1 - (Polynomial.X : Polynomial ℤ) ^ (2 * j + 1))) ^ 8 := by
      intro m
      induction m with
      | zero => simp [prodOddMinus8]
      | succ m ih =>
        rw [prodOddMinus8, ih, show 2 * m + 3 = 2 * (m + 1) + 1 by omega, ← mul_pow]
        conv_rhs => rw [Finset.prod_range_succ]
    exact hbase M
  rw [hpow8_N, hprodM]
  have hbase_k : ∀ r ≤ k, P_oddN.coeff r = P_oddM.coeff r := by
    intro r hrk
    let T_r : Polynomial ℤ := ∏ m ∈ (Finset.range (k + 1)).filter (fun m => 2 * m + 1 ≤ r),
      (1 - (Polynomial.X : Polynomial ℤ) ^ (2 * m + 1))
    have hsplitN : P_oddN =
        T_r * ∏ m ∈ (Finset.range N).filter (fun m => ¬ 2 * m + 1 ≤ r),
          (if 2 * m + 1 < N then (1 - (Polynomial.X : Polynomial ℤ) ^ (2 * m + 1)) else 1) := by
      dsimp [P_oddN, T_r]
      have h1 : (∏ m ∈ Finset.range N, if 2 * m + 1 < N then (1 - (Polynomial.X : Polynomial ℤ) ^ (2 * m + 1)) else 1) =
          (∏ m ∈ (Finset.range N).filter (fun m => 2 * m + 1 ≤ r),
            if 2 * m + 1 < N then (1 - (Polynomial.X : Polynomial ℤ) ^ (2 * m + 1)) else 1) *
          (∏ m ∈ (Finset.range N).filter (fun m => ¬ 2 * m + 1 ≤ r),
            if 2 * m + 1 < N then (1 - (Polynomial.X : Polynomial ℤ) ^ (2 * m + 1)) else 1) :=
        (Finset.prod_filter_mul_prod_filter_not _ (fun m => 2 * m + 1 ≤ r) _).symm
      rw [h1]
      congr 1
      have hf1 : (Finset.range (k + 1)).filter (fun m => 2 * m + 1 ≤ r) =
          (Finset.range N).filter (fun m => 2 * m + 1 ≤ r) := by
        ext m; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hf1]
      refine Finset.prod_congr rfl fun m hm => ?_
      have hm_le : 2 * m + 1 ≤ r := (Finset.mem_filter.mp hm).2
      have hm_ltN : 2 * m + 1 < N := by omega
      simp [hm_ltN]
    have hsplitM : P_oddM =
        T_r * ∏ m ∈ (Finset.range (M + 1)).filter (fun m => ¬ 2 * m + 1 ≤ r),
          (1 - (Polynomial.X : Polynomial ℤ) ^ (2 * m + 1)) := by
      dsimp [P_oddM, T_r]
      have h1 := (Finset.prod_filter_mul_prod_filter_not (Finset.range (M + 1))
        (fun m => 2 * m + 1 ≤ r) (fun m => 1 - (Polynomial.X : Polynomial ℤ) ^ (2 * m + 1))).symm
      rw [h1]
      have hf2 : (Finset.range (k + 1)).filter (fun m => 2 * m + 1 ≤ r) =
          (Finset.range (M + 1)).filter (fun m => 2 * m + 1 ≤ r) := by
        ext m; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hf2]
    have hdropN : ∀ (S : Finset ℕ) (q : Polynomial ℤ), (∀ m ∈ S, r < 2 * m + 1) →
        (q * ∏ m ∈ S, (if 2 * m + 1 < N then (1 - (Polynomial.X : Polynomial ℤ) ^ (2 * m + 1)) else 1)).coeff r = q.coeff r := by
      intro S q
      induction S using Finset.induction_on generalizing q with
      | empty => intro _; simp
      | insert a S ha ih =>
        intro hgt
        rw [Finset.prod_insert ha, ← mul_assoc, ih _ (fun m hm => hgt m (Finset.mem_insert_of_mem hm))]
        split_ifs
        · exact coeff_mul_one_sub_Xpow_gt _ (hgt a (Finset.mem_insert_self a S))
        · simp
    have hdropM : ∀ (S : Finset ℕ) (q : Polynomial ℤ), (∀ m ∈ S, r < 2 * m + 1) →
        (q * ∏ m ∈ S, (1 - (Polynomial.X : Polynomial ℤ) ^ (2 * m + 1))).coeff r = q.coeff r := by
      intro S q
      induction S using Finset.induction_on generalizing q with
      | empty => intro _; simp
      | insert a S ha ih =>
        intro hgt
        rw [Finset.prod_insert ha, ← mul_assoc, ih _ (fun m hm => hgt m (Finset.mem_insert_of_mem hm))]
        exact coeff_mul_one_sub_Xpow_gt _ (hgt a (Finset.mem_insert_self a S))
    rw [hsplitN, hdropN _ _ (fun m hm => by have h := (Finset.mem_filter.mp hm).2; omega),
      hsplitM, hdropM _ _ (fun m hm => by have h := (Finset.mem_filter.mp hm).2; omega)]
  exact poly_mod_pow_congr (fun r hr => hbase_k r (by omega)) 8 k (Nat.lt_succ_self k)

/-- **Block 2 (`CRY-466`, Part 4):** All-orders strict `(-1)^k` sign alternation transferred to
`Z1_strSeries N` for EVERY `N : ℕ` and EVERY `k < N`. -/
theorem z1_strSeries_all_orders_alternating_sign (N k : ℕ) (hk : k < N) :
    0 < (-1 : ℤ) ^ k * coeffAt (Z1_strSeries N) k := by
  rw [z1_strSeries_matches_prodOddMinus8 k N k hk (by omega)]
  exact ((L1_all_orders_alternating_sign k).2.2 k (by omega)).2


/-! ## §3 (`CRY-493`): Closed-Form Elliptic Surface & Coulomb Integral Evaluation -/

open Reached.FCC12JeansDeuteronNucleusAndModuliInflation

private lemma one_add_eps_pow3_gt_one {ε : ℝ} (hε : 0 < ε) :
    (1 : ℝ) < (1 + ε) ^ 3 := by
  have h1 : (1 : ℝ) < 1 + ε := by linarith
  have h2 : (1 : ℝ) < (1 + ε) ^ 2 := by nlinarith
  nlinarith

private lemma one_add_eps_rpow_neg3_bounds_pro {ε : ℝ} (hε : 0 < ε) :
    0 < (1 + ε) ^ (-(3 : ℝ)) ∧ (1 + ε) ^ (-(3 : ℝ)) < 1 ∧
    (1 + ε) ^ (-(3 : ℝ)) = 1 / (1 + ε) ^ 3 := by
  have h1p : 0 < 1 + ε := by linarith
  have h3gt : (1 : ℝ) < (1 + ε) ^ 3 := one_add_eps_pow3_gt_one hε
  have hrp : (1 + ε) ^ (-(3 : ℝ)) = 1 / (1 + ε) ^ 3 := by
    rw [Real.rpow_neg h1p.le, show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast, one_div]
  refine ⟨by rw [hrp]; positivity, ?_, hrp⟩
  rw [hrp, div_lt_one (by positivity)]
  exact h3gt

private lemma one_add_eps_rpow_neg3_bounds_obl {ε : ℝ} (hlo : -1 < ε) (hhi : ε < 0) :
    1 < (1 + ε) ^ (-(3 : ℝ)) ∧ (1 + ε) ^ (-(3 : ℝ)) = 1 / (1 + ε) ^ 3 := by
  have h1p : 0 < 1 + ε := by linarith
  have h1lt : 1 + ε < 1 := by linarith
  have h3pos : 0 < (1 + ε) ^ 3 := by positivity
  have h2lt : (1 + ε) ^ 2 < 1 := by nlinarith
  have h3lt : (1 + ε) ^ 3 < 1 := by nlinarith
  have hrp : (1 + ε) ^ (-(3 : ℝ)) = 1 / (1 + ε) ^ 3 := by
    rw [Real.rpow_neg h1p.le, show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast, one_div]
  refine ⟨?_, hrp⟩
  rw [hrp, one_lt_div h3pos]
  exact h3lt

private noncomputable def F_surf_pro (ε b x : ℝ) : ℝ :=
  (1 / 4 : ℝ) * Real.sqrt (1 + ε) * (x * Real.sqrt (1 - b ^ 2 * x ^ 2) + Real.arcsin (b * x) / b)

private noncomputable def F_surf_obl (ε c x : ℝ) : ℝ :=
  (1 / 4 : ℝ) * Real.sqrt (1 + ε) * (x * Real.sqrt (1 + c ^ 2 * x ^ 2) + Real.arsinh (c * x) / c)

private noncomputable def F_coul_pro (ε k t : ℝ) : ℝ :=
  Real.sqrt (1 + ε) * Real.arsinh (k * t) / k

private noncomputable def F_coul_obl (ε m t : ℝ) : ℝ :=
  Real.sqrt (1 + ε) * Real.arcsin (m * t) / m

/-- **Block 3 (`CRY-493`, Part 1):** Closed-form `arcsin` evaluation of `ellipSurfFactor ε`
for prolate spheroids `ε > 0`. -/
theorem ellipSurfFactor_prolate {ε : ℝ} (hε : 0 < ε) :
    let b := Real.sqrt (1 - (1 + ε) ^ (-(3 : ℝ)))
    ellipSurfFactor ε = 1 / (2 * (1 + ε)) + (1 / 2) * Real.sqrt (1 + ε) * Real.arcsin b / b := by
  intro b
  obtain ⟨hrp_pos, hrp_lt1, hrp_eq⟩ := one_add_eps_rpow_neg3_bounds_pro hε
  have h1p_pos : 0 < 1 + ε := by linarith
  have hb2_pos : 0 < 1 - (1 + ε) ^ (-(3 : ℝ)) := sub_pos.mpr hrp_lt1
  have hb2_lt1 : 1 - (1 + ε) ^ (-(3 : ℝ)) < 1 := by linarith
  have hb_pos : 0 < b := Real.sqrt_pos.mpr hb2_pos
  have hb_sq : b ^ 2 = 1 - (1 + ε) ^ (-(3 : ℝ)) := Real.sq_sqrt hb2_pos.le
  have hb_lt1 : b < 1 := by
    have : b ^ 2 < 1 ^ 2 := by rw [hb_sq, one_pow]; exact hb2_lt1
    nlinarith [hb_pos]
  have hderiv : ∀ x ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt (F_surf_pro ε b) (ellipSurfIntegrand ε x) x := by
    intro x hx
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
    have hx_sq : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
    have hbx_abs : |b * x| ≤ b := by
      rw [abs_mul, abs_of_pos hb_pos]
      have hxabs : |x| ≤ 1 := abs_le.mpr hx
      nlinarith [hb_pos]
    have hbx_lt1 : |b * x| < 1 := lt_of_le_of_lt hbx_abs hb_lt1
    have hbx_bounds : -1 < b * x ∧ b * x < 1 := abs_lt.mp hbx_lt1
    have hrad_pos : 0 < 1 - b ^ 2 * x ^ 2 := by
      have hbx2 : (b * x) ^ 2 < 1 := by nlinarith [hbx_bounds.1, hbx_bounds.2]
      linarith [show b ^ 2 * x ^ 2 = (b * x) ^ 2 by ring]
    have hrad_der : HasDerivAt (fun t : ℝ => 1 - b ^ 2 * t ^ 2) (-2 * b ^ 2 * x) x := by
      have hp := ((hasDerivAt_pow 2 x).const_mul (b ^ 2)).const_sub 1
      refine hp.congr_deriv ?_
      ring
    have hsqrt_der : HasDerivAt (fun t : ℝ => Real.sqrt (1 - b ^ 2 * t ^ 2))
        ((-2 * b ^ 2 * x) / (2 * Real.sqrt (1 - b ^ 2 * x ^ 2))) x :=
      hrad_der.sqrt hrad_pos.ne'
    have hxsqrt_der : HasDerivAt (fun t : ℝ => t * Real.sqrt (1 - b ^ 2 * t ^ 2))
        (1 * Real.sqrt (1 - b ^ 2 * x ^ 2) +
          x * ((-2 * b ^ 2 * x) / (2 * Real.sqrt (1 - b ^ 2 * x ^ 2)))) x :=
      (hasDerivAt_id x).mul hsqrt_der
    have hlin : HasDerivAt (fun t : ℝ => b * t) b x := by
      simpa using (hasDerivAt_id x).const_mul b
    have harc_base : HasDerivAt Real.arcsin (1 / Real.sqrt (1 - (b * x) ^ 2)) (b * x) :=
      Real.hasDerivAt_arcsin hbx_bounds.1.ne' hbx_bounds.2.ne
    have harc_der : HasDerivAt (fun t : ℝ => Real.arcsin (b * t))
        (b / Real.sqrt (1 - b ^ 2 * x ^ 2)) x := by
      have hs := harc_base.scomp x hlin
      change HasDerivAt (fun t : ℝ => Real.arcsin (b * t))
        (b * (1 / Real.sqrt (1 - (b * x) ^ 2))) x at hs
      refine hs.congr_deriv ?_
      rw [show (b * x) ^ 2 = b ^ 2 * x ^ 2 by ring]
      ring
    have harc_div : HasDerivAt (fun t : ℝ => Real.arcsin (b * t) / b)
        ((b / Real.sqrt (1 - b ^ 2 * x ^ 2)) / b) x :=
      harc_der.div_const b
    have hfull := (hxsqrt_der.add harc_div).const_mul ((1 / 4 : ℝ) * Real.sqrt (1 + ε))
    change HasDerivAt (F_surf_pro ε b) _ x at hfull
    refine hfull.congr_deriv ?_
    have hs_rad_pos : 0 < Real.sqrt (1 - b ^ 2 * x ^ 2) := Real.sqrt_pos.mpr hrad_pos
    have hs_rad_sq : Real.sqrt (1 - b ^ 2 * x ^ 2) ^ 2 = 1 - b ^ 2 * x ^ 2 := Real.sq_sqrt hrad_pos.le
    have hrad_id : (1 + ε) * (1 - b ^ 2 * x ^ 2) =
        (1 + ε) * (1 - x ^ 2) + (1 / (1 + ε) ^ 2) * x ^ 2 := by
      rw [hb_sq, hrp_eq]
      field_simp [h1p_pos.ne']
      ring
    have hsqrt_id : Real.sqrt (1 + ε) * Real.sqrt (1 - b ^ 2 * x ^ 2) =
        Real.sqrt ((1 + ε) * (1 - x ^ 2) + (1 / (1 + ε) ^ 2) * x ^ 2) := by
      rw [← Real.sqrt_mul h1p_pos.le, hrad_id]
    unfold ellipSurfIntegrand
    rw [← hsqrt_id]
    have hinner : 1 * Real.sqrt (1 - b ^ 2 * x ^ 2) +
        x * (-2 * b ^ 2 * x / (2 * Real.sqrt (1 - b ^ 2 * x ^ 2))) +
        b / Real.sqrt (1 - b ^ 2 * x ^ 2) / b = 2 * Real.sqrt (1 - b ^ 2 * x ^ 2) := by
      field_simp [hb_pos.ne', hs_rad_pos.ne']
      rw [hs_rad_sq]
      ring
    rw [hinner]
    ring
  have hcont : Continuous (ellipSurfIntegrand ε) := by
    unfold ellipSurfIntegrand
    fun_prop
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable (-1) 1)
  change ellipSurfFactor ε = F_surf_pro ε b 1 - F_surf_pro ε b (-1) at hint
  rw [hint]
  have h1mb2 : 1 - b ^ 2 = 1 / (1 + ε) ^ 3 := by rw [hb_sq, hrp_eq]; ring
  have hs_end : Real.sqrt (1 + ε) * Real.sqrt (1 - b ^ 2) = 1 / (1 + ε) := by
    have hpos1 : 0 < Real.sqrt (1 + ε) := Real.sqrt_pos.mpr h1p_pos
    have hpos2 : 0 < Real.sqrt (1 - b ^ 2) := Real.sqrt_pos.mpr (by rw [h1mb2]; positivity)
    have hsq : (Real.sqrt (1 + ε) * Real.sqrt (1 - b ^ 2)) ^ 2 = (1 / (1 + ε)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt h1p_pos.le, Real.sq_sqrt (by rw [h1mb2]; positivity), h1mb2]
      field_simp [h1p_pos.ne']
    exact (sq_eq_sq₀ (mul_pos hpos1 hpos2).le (by positivity)).mp hsq
  unfold F_surf_pro
  rw [mul_one, one_pow, mul_one, show b * (-1) = -b by ring, show (-1 : ℝ) ^ 2 = 1 by norm_num,
    mul_one, Real.arcsin_neg]
  calc (1 / 4 : ℝ) * Real.sqrt (1 + ε) * (1 * Real.sqrt (1 - b ^ 2) + Real.arcsin b / b) -
        (1 / 4 : ℝ) * Real.sqrt (1 + ε) * ((-1) * Real.sqrt (1 - b ^ 2) + -Real.arcsin b / b)
      = (1 / 2 : ℝ) * (Real.sqrt (1 + ε) * Real.sqrt (1 - b ^ 2)) +
          (1 / 2 : ℝ) * Real.sqrt (1 + ε) * Real.arcsin b / b := by ring
    _ = 1 / (2 * (1 + ε)) + (1 / 2) * Real.sqrt (1 + ε) * Real.arcsin b / b := by
        rw [hs_end, show (1 / 2 : ℝ) * (1 / (1 + ε)) = 1 / (2 * (1 + ε)) by
          field_simp [h1p_pos.ne']]

/-- **Block 3 (`CRY-493`, Part 2):** Closed-form `arsinh` evaluation of `ellipSurfFactor ε`
for oblate spheroids `-1 < ε < 0`. -/
theorem ellipSurfFactor_oblate {ε : ℝ} (hlo : -1 < ε) (hhi : ε < 0) :
    let c := Real.sqrt ((1 + ε) ^ (-(3 : ℝ)) - 1)
    ellipSurfFactor ε = 1 / (2 * (1 + ε)) + (1 / 2) * Real.sqrt (1 + ε) * Real.arsinh c / c := by
  intro c
  obtain ⟨hrp_gt1, hrp_eq⟩ := one_add_eps_rpow_neg3_bounds_obl hlo hhi
  have h1p_pos : 0 < 1 + ε := by linarith
  have hc2_pos : 0 < (1 + ε) ^ (-(3 : ℝ)) - 1 := sub_pos.mpr hrp_gt1
  have hc_pos : 0 < c := Real.sqrt_pos.mpr hc2_pos
  have hc_sq : c ^ 2 = (1 + ε) ^ (-(3 : ℝ)) - 1 := Real.sq_sqrt hc2_pos.le
  have hderiv : ∀ x ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt (F_surf_obl ε c) (ellipSurfIntegrand ε x) x := by
    intro x _
    have hrad_pos : 0 < 1 + c ^ 2 * x ^ 2 := by positivity
    have hrad_der : HasDerivAt (fun t : ℝ => 1 + c ^ 2 * t ^ 2) (2 * c ^ 2 * x) x := by
      have hp := ((hasDerivAt_pow 2 x).const_mul (c ^ 2)).const_add 1
      refine hp.congr_deriv ?_; ring
    have hsqrt_der : HasDerivAt (fun t : ℝ => Real.sqrt (1 + c ^ 2 * t ^ 2))
        ((2 * c ^ 2 * x) / (2 * Real.sqrt (1 + c ^ 2 * x ^ 2))) x :=
      hrad_der.sqrt hrad_pos.ne'
    have hxsqrt_der : HasDerivAt (fun t : ℝ => t * Real.sqrt (1 + c ^ 2 * t ^ 2))
        (1 * Real.sqrt (1 + c ^ 2 * x ^ 2) +
          x * ((2 * c ^ 2 * x) / (2 * Real.sqrt (1 + c ^ 2 * x ^ 2)))) x :=
      (hasDerivAt_id x).mul hsqrt_der
    have hlin : HasDerivAt (fun t : ℝ => c * t) c x := by
      simpa using (hasDerivAt_id x).const_mul c
    have hars_der : HasDerivAt (fun t : ℝ => Real.arsinh (c * t))
        (c * (Real.sqrt (1 + (c * x) ^ 2))⁻¹) x :=
      hlin.arsinh.congr_deriv (by rw [smul_eq_mul, mul_comm])
    have hars_div : HasDerivAt (fun t : ℝ => Real.arsinh (c * t) / c)
        ((c * (Real.sqrt (1 + (c * x) ^ 2))⁻¹) / c) x :=
      hars_der.div_const c
    have hfull := (hxsqrt_der.add hars_div).const_mul ((1 / 4 : ℝ) * Real.sqrt (1 + ε))
    change HasDerivAt (F_surf_obl ε c) _ x at hfull
    refine hfull.congr_deriv ?_
    have hs_rad_pos : 0 < Real.sqrt (1 + c ^ 2 * x ^ 2) := Real.sqrt_pos.mpr hrad_pos
    have hs_rad_sq : Real.sqrt (1 + c ^ 2 * x ^ 2) ^ 2 = 1 + c ^ 2 * x ^ 2 := Real.sq_sqrt hrad_pos.le
    have hrad_id : (1 + ε) * (1 + c ^ 2 * x ^ 2) =
        (1 + ε) * (1 - x ^ 2) + (1 / (1 + ε) ^ 2) * x ^ 2 := by
      rw [hc_sq, hrp_eq]
      field_simp [h1p_pos.ne']
      ring
    have hsqrt_id : Real.sqrt (1 + ε) * Real.sqrt (1 + c ^ 2 * x ^ 2) =
        Real.sqrt ((1 + ε) * (1 - x ^ 2) + (1 / (1 + ε) ^ 2) * x ^ 2) := by
      rw [← Real.sqrt_mul h1p_pos.le, hrad_id]
    unfold ellipSurfIntegrand
    rw [← hsqrt_id, show (c * x) ^ 2 = c ^ 2 * x ^ 2 by ring]
    have hinner : 1 * Real.sqrt (1 + c ^ 2 * x ^ 2) +
        x * (2 * c ^ 2 * x / (2 * Real.sqrt (1 + c ^ 2 * x ^ 2))) +
        c * (Real.sqrt (1 + c ^ 2 * x ^ 2))⁻¹ / c = 2 * Real.sqrt (1 + c ^ 2 * x ^ 2) := by
      field_simp [hc_pos.ne', hs_rad_pos.ne']
      rw [hs_rad_sq]
      ring
    rw [hinner]
    ring
  have hcont : Continuous (ellipSurfIntegrand ε) := by
    unfold ellipSurfIntegrand
    fun_prop
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable (-1) 1)
  change ellipSurfFactor ε = F_surf_obl ε c 1 - F_surf_obl ε c (-1) at hint
  rw [hint]
  have h1pc2 : 1 + c ^ 2 = 1 / (1 + ε) ^ 3 := by rw [hc_sq, hrp_eq]; ring
  have hs_end : Real.sqrt (1 + ε) * Real.sqrt (1 + c ^ 2) = 1 / (1 + ε) := by
    have hpos1 : 0 < Real.sqrt (1 + ε) := Real.sqrt_pos.mpr h1p_pos
    have hpos2 : 0 < Real.sqrt (1 + c ^ 2) := Real.sqrt_pos.mpr (by rw [h1pc2]; positivity)
    have hsq : (Real.sqrt (1 + ε) * Real.sqrt (1 + c ^ 2)) ^ 2 = (1 / (1 + ε)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt h1p_pos.le, Real.sq_sqrt (by rw [h1pc2]; positivity), h1pc2]
      field_simp [h1p_pos.ne']
    exact (sq_eq_sq₀ (mul_pos hpos1 hpos2).le (by positivity)).mp hsq
  unfold F_surf_obl
  rw [mul_one, one_pow, mul_one, show c * (-1) = -c by ring, show (-1 : ℝ) ^ 2 = 1 by norm_num,
    mul_one, Real.arsinh_neg]
  calc (1 / 4 : ℝ) * Real.sqrt (1 + ε) * (1 * Real.sqrt (1 + c ^ 2) + Real.arsinh c / c) -
        (1 / 4 : ℝ) * Real.sqrt (1 + ε) * ((-1) * Real.sqrt (1 + c ^ 2) + -Real.arsinh c / c)
      = (1 / 2 : ℝ) * (Real.sqrt (1 + ε) * Real.sqrt (1 + c ^ 2)) +
          (1 / 2 : ℝ) * Real.sqrt (1 + ε) * Real.arsinh c / c := by ring
    _ = 1 / (2 * (1 + ε)) + (1 / 2) * Real.sqrt (1 + ε) * Real.arsinh c / c := by
        rw [hs_end, show (1 / 2 : ℝ) * (1 / (1 + ε)) = 1 / (2 * (1 + ε)) by
          field_simp [h1p_pos.ne']]

/-- **Block 3 (`CRY-493`, Part 3):** Closed-form `arsinh` evaluation of `ellipCoulFactor ε`
for prolate spheroids `ε > 0`. -/
theorem ellipCoulFactor_prolate {ε : ℝ} (hε : 0 < ε) :
    let k := Real.sqrt ((1 + ε) ^ 3 - 1)
    ellipCoulFactor ε = Real.sqrt (1 + ε) * Real.arsinh k / k := by
  intro k
  have h1p_pos : 0 < 1 + ε := by linarith
  have hk2_pos : 0 < (1 + ε) ^ 3 - 1 := sub_pos.mpr (one_add_eps_pow3_gt_one hε)
  have hk_pos : 0 < k := Real.sqrt_pos.mpr hk2_pos
  have hk_sq : k ^ 2 = (1 + ε) ^ 3 - 1 := Real.sq_sqrt hk2_pos.le
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (F_coul_pro ε k) (ellipCoulIntegrand ε t) t := by
    intro t _
    have hlin : HasDerivAt (fun s : ℝ => k * s) k t := by
      simpa using (hasDerivAt_id t).const_mul k
    have hfull := ((hlin.arsinh).const_mul (Real.sqrt (1 + ε))).div_const k
    change HasDerivAt (F_coul_pro ε k) _ t at hfull
    refine hfull.congr_deriv ?_
    have hrad_id : (1 + (k * t) ^ 2) / (1 + ε) =
        (1 + ε) ^ 2 * t ^ 2 + 1 / (1 + ε) * (1 - t ^ 2) := by
      rw [show (k * t) ^ 2 = k ^ 2 * t ^ 2 by ring, hk_sq]
      field_simp [h1p_pos.ne']
      ring
    have hden_pos : 0 < (1 + (k * t) ^ 2) / (1 + ε) := by positivity
    have hsqrt_id : Real.sqrt (1 + (k * t) ^ 2) / Real.sqrt (1 + ε) =
        Real.sqrt ((1 + ε) ^ 2 * t ^ 2 + 1 / (1 + ε) * (1 - t ^ 2)) := by
      rw [← Real.sqrt_div (by positivity), hrad_id]
    unfold ellipCoulIntegrand
    rw [← hsqrt_id, smul_eq_mul]
    have hs1 : 0 < Real.sqrt (1 + ε) := Real.sqrt_pos.mpr h1p_pos
    have hs2 : 0 < Real.sqrt (1 + (k * t) ^ 2) := Real.sqrt_pos.mpr (by positivity)
    field_simp [hk_pos.ne', hs1.ne', hs2.ne']
  have hcont : ContinuousOn (ellipCoulIntegrand ε) (Set.uIcc 0 1) := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    have hrad : 0 < (1 + ε) ^ 2 * t ^ 2 + 1 / (1 + ε) * (1 - t ^ 2) := by
      have h1mt : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      have hsub1 : (1 + ε) ^ 2 * t ^ 2 + 1 / (1 + ε) * (1 - t ^ 2) =
          (1 + (k * t) ^ 2) / (1 + ε) := by
        rw [show (k * t) ^ 2 = k ^ 2 * t ^ 2 by ring, hk_sq]
        field_simp [h1p_pos.ne']; ring
      rw [hsub1]
      positivity
    unfold ellipCoulIntegrand
    refine ContinuousAt.continuousWithinAt ?_
    refine continuousAt_const.div (ContinuousAt.sqrt ?_) (Real.sqrt_pos.mpr hrad).ne'
    fun_prop
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  change ellipCoulFactor ε = F_coul_pro ε k 1 - F_coul_pro ε k 0 at hint
  rw [hint]
  simp [F_coul_pro, Real.arsinh_zero]

/-- **Block 3 (`CRY-493`, Part 4):** Closed-form `arcsin` evaluation of `ellipCoulFactor ε`
for oblate spheroids `-1 < ε < 0`. -/
theorem ellipCoulFactor_oblate {ε : ℝ} (hlo : -1 < ε) (hhi : ε < 0) :
    let m := Real.sqrt (1 - (1 + ε) ^ 3)
    ellipCoulFactor ε = Real.sqrt (1 + ε) * Real.arcsin m / m := by
  intro m
  have h1p_pos : 0 < 1 + ε := by linarith
  have h1p_lt1 : 1 + ε < 1 := by linarith
  have h2_lt1 : (1 + ε) ^ 2 < 1 := by nlinarith
  have h3_lt1 : (1 + ε) ^ 3 < 1 := by nlinarith
  have hm2_pos : 0 < 1 - (1 + ε) ^ 3 := sub_pos.mpr h3_lt1
  have hm_pos : 0 < m := Real.sqrt_pos.mpr hm2_pos
  have hm_sq : m ^ 2 = 1 - (1 + ε) ^ 3 := Real.sq_sqrt hm2_pos.le
  have hm_lt1 : m < 1 := by
    have h3_pos : 0 < (1 + ε) ^ 3 := by positivity
    have : m ^ 2 < 1 ^ 2 := by rw [hm_sq, one_pow]; linarith
    nlinarith [hm_pos]
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (F_coul_obl ε m) (ellipCoulIntegrand ε t) t := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    have hmt_nn : 0 ≤ m * t := mul_nonneg hm_pos.le ht.1
    have hmt_lt1 : m * t < 1 := by nlinarith [hm_pos, ht.2]
    have hlin : HasDerivAt (fun s : ℝ => m * s) m t := by
      simpa using (hasDerivAt_id t).const_mul m
    have harc_base : HasDerivAt Real.arcsin (1 / Real.sqrt (1 - (m * t) ^ 2)) (m * t) :=
      Real.hasDerivAt_arcsin (by linarith) hmt_lt1.ne
    have harc_der : HasDerivAt (fun s : ℝ => Real.arcsin (m * s))
        (m / Real.sqrt (1 - (m * t) ^ 2)) t := by
      have hs := harc_base.scomp t hlin
      change HasDerivAt (fun s : ℝ => Real.arcsin (m * s))
        (m * (1 / Real.sqrt (1 - (m * t) ^ 2))) t at hs
      refine hs.congr_deriv ?_; ring
    have hfull := (harc_der.const_mul (Real.sqrt (1 + ε))).div_const m
    change HasDerivAt (F_coul_obl ε m) _ t at hfull
    refine hfull.congr_deriv ?_
    have hrad_id : (1 - (m * t) ^ 2) / (1 + ε) =
        (1 + ε) ^ 2 * t ^ 2 + 1 / (1 + ε) * (1 - t ^ 2) := by
      rw [show (m * t) ^ 2 = m ^ 2 * t ^ 2 by ring, hm_sq]
      field_simp [h1p_pos.ne']
      ring
    have hmt2_lt1 : (m * t) ^ 2 < 1 := by nlinarith
    have hs1 : 0 < Real.sqrt (1 + ε) := Real.sqrt_pos.mpr h1p_pos
    have hs2 : 0 < Real.sqrt (1 - (m * t) ^ 2) := Real.sqrt_pos.mpr (sub_pos.mpr hmt2_lt1)
    have hsqrt_id : Real.sqrt (1 - (m * t) ^ 2) / Real.sqrt (1 + ε) =
        Real.sqrt ((1 + ε) ^ 2 * t ^ 2 + 1 / (1 + ε) * (1 - t ^ 2)) := by
      rw [← Real.sqrt_div (sub_pos.mpr hmt2_lt1).le, hrad_id]
    unfold ellipCoulIntegrand
    rw [← hsqrt_id]
    field_simp [hm_pos.ne', hs1.ne', hs2.ne']
  have hcont : ContinuousOn (ellipCoulIntegrand ε) (Set.uIcc 0 1) := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    have hmt_nn : 0 ≤ m * t := mul_nonneg hm_pos.le ht.1
    have hmt_lt1 : m * t < 1 := by nlinarith [hm_pos, hm_lt1, ht.2]
    have hmt2_lt1 : (m * t) ^ 2 < 1 := by nlinarith
    have hrad : 0 < (1 + ε) ^ 2 * t ^ 2 + 1 / (1 + ε) * (1 - t ^ 2) := by
      have hsub1 : (1 + ε) ^ 2 * t ^ 2 + 1 / (1 + ε) * (1 - t ^ 2) =
          (1 - (m * t) ^ 2) / (1 + ε) := by
        rw [show (m * t) ^ 2 = m ^ 2 * t ^ 2 by ring, hm_sq]
        field_simp [h1p_pos.ne']; ring
      rw [hsub1]
      exact div_pos (sub_pos.mpr hmt2_lt1) h1p_pos
    unfold ellipCoulIntegrand
    refine ContinuousAt.continuousWithinAt ?_
    refine continuousAt_const.div (ContinuousAt.sqrt ?_) (Real.sqrt_pos.mpr hrad).ne'
    fun_prop
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  change ellipCoulFactor ε = F_coul_obl ε m 1 - F_coul_obl ε m 0 at hint
  rw [hint]
  simp [F_coul_obl, Real.arcsin_zero]

/-! ## §4 (`CRY-475`): Full `S^3 -> SO(3)` Double-Cover Surjectivity via Shepperd Inverse & `ZMod 2` Kernel -/

open Reached.QuaternionicE1GravityAndHorizonWalk
open Reached.Why3Plus1SpinStatisticsAndEverettLoopholes

/-- Shepperd 4-branch continuous/piecewise right inverse `SO(3) → S^3` of `so3OfQuat`. (`reading/established`) -/
noncomputable def quatOfSO3 (R : Matrix (Fin 3) (Fin 3) ℝ) : Fin 4 → ℝ :=
  let tr := R 0 0 + R 1 1 + R 2 2
  if 0 < tr then
    let s := 2 * Real.sqrt (1 + tr)
    ![s / 4, (R 2 1 - R 1 2) / s, (R 0 2 - R 2 0) / s, (R 1 0 - R 0 1) / s]
  else if R 1 1 ≤ R 0 0 ∧ R 2 2 ≤ R 0 0 then
    let s := 2 * Real.sqrt (1 + R 0 0 - R 1 1 - R 2 2)
    ![(R 2 1 - R 1 2) / s, s / 4, (R 0 1 + R 1 0) / s, (R 0 2 + R 2 0) / s]
  else if R 2 2 ≤ R 1 1 then
    let s := 2 * Real.sqrt (1 + R 1 1 - R 0 0 - R 2 2)
    ![(R 0 2 - R 2 0) / s, (R 0 1 + R 1 0) / s, s / 4, (R 1 2 + R 2 1) / s]
  else
    let s := 2 * Real.sqrt (1 + R 2 2 - R 0 0 - R 1 1)
    ![(R 1 0 - R 0 1) / s, (R 0 2 + R 2 0) / s, (R 1 2 + R 2 1) / s, s / 4]

private lemma so3_shepperd_rank1 (R : Matrix (Fin 3) (Fin 3) ℝ)
    (hO : Rᵀ * R = 1) (hDet : R.det = 1) :
    let W := 1 + R 0 0 + R 1 1 + R 2 2
    let X := 1 + R 0 0 - R 1 1 - R 2 2
    let Y := 1 - R 0 0 + R 1 1 - R 2 2
    let Z := 1 - R 0 0 - R 1 1 + R 2 2
    let d01 := R 2 1 - R 1 2
    let d02 := R 0 2 - R 2 0
    let d03 := R 1 0 - R 0 1
    let s12 := R 0 1 + R 1 0
    let s13 := R 0 2 + R 2 0
    let s23 := R 1 2 + R 2 1
    (d01 ^ 2 = W * X ∧ d02 ^ 2 = W * Y ∧ d03 ^ 2 = W * Z ∧
     s12 ^ 2 = X * Y ∧ s13 ^ 2 = X * Z ∧ s23 ^ 2 = Y * Z) ∧
    (d01 * d02 = W * s12 ∧ d01 * d03 = W * s13 ∧ d02 * d03 = W * s23) ∧
    (s12 * s13 = X * s23 ∧ s12 * d01 = X * d02 ∧ s13 * d01 = X * d03) ∧
    (s12 * s23 = Y * s13 ∧ s12 * d02 = Y * d01 ∧ s23 * d02 = Y * d03) ∧
    (s13 * s23 = Z * s12 ∧ s13 * d03 = Z * d01 ∧ s23 * d03 = Z * d02) := by
  have hOR : R * Rᵀ = 1 := mul_eq_one_comm.mp hO
  have hadj : Rᵀ = R.adjugate := by
    calc Rᵀ = Rᵀ * 1 := (Matrix.mul_one _).symm
      _ = Rᵀ * (R * R.adjugate) := by rw [Matrix.mul_adjugate, hDet, one_smul]
      _ = (Rᵀ * R) * R.adjugate := (Matrix.mul_assoc _ _ _).symm
      _ = R.adjugate := by rw [hO, Matrix.one_mul]
  rw [Matrix.adjugate_fin_three] at hadj
  have hcol : ∀ i j : Fin 3, (Rᵀ * R) i j = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := fun i j =>
    congrFun (congrFun hO i) j
  have hrow : ∀ i j : Fin 3, (R * Rᵀ) i j = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := fun i j =>
    congrFun (congrFun hOR i) j
  have ha_fn : ∀ i j : Fin 3, Rᵀ i j =
      (!![R 1 1 * R 2 2 - R 1 2 * R 2 1, -(R 0 1 * R 2 2) + R 0 2 * R 2 1, R 0 1 * R 1 2 - R 0 2 * R 1 1;
         -(R 1 0 * R 2 2) + R 1 2 * R 2 0, R 0 0 * R 2 2 - R 0 2 * R 2 0, -(R 0 0 * R 1 2) + R 0 2 * R 1 0;
         R 1 0 * R 2 1 - R 1 1 * R 2 0, -(R 0 0 * R 2 1) + R 0 1 * R 2 0, R 0 0 * R 1 1 - R 0 1 * R 1 0] :
        Matrix (Fin 3) (Fin 3) ℝ) i j := fun i j => congrFun (congrFun hadj i) j
  have hc00 := hcol 0 0; have hc11 := hcol 1 1; have hc22 := hcol 2 2
  have hc01 := hcol 0 1; have hc02 := hcol 0 2; have hc12 := hcol 1 2
  have hr00 := hrow 0 0; have hr11 := hrow 1 1; have hr22 := hrow 2 2
  have hr01 := hrow 0 1; have hr02 := hrow 0 2; have hr12 := hrow 1 2
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
    at hc00 hc11 hc22 hc01 hc02 hc12 hr00 hr11 hr22 hr01 hr02 hr12
  rw [Matrix.one_apply_eq] at hc00 hc11 hc22 hr00 hr11 hr22
  rw [Matrix.one_apply_ne (by decide)] at hc01 hr01
  rw [Matrix.one_apply_ne (by decide)] at hc02 hr02
  rw [Matrix.one_apply_ne (by decide)] at hc12 hr12
  have a00 := ha_fn 0 0; have a01 := ha_fn 0 1; have a02 := ha_fn 0 2
  have a10 := ha_fn 1 0; have a11 := ha_fn 1 1; have a12 := ha_fn 1 2
  have a20 := ha_fn 2 0; have a21 := ha_fn 2 1; have a22 := ha_fn 2 2
  simp only [Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val]
    at a00 a01 a02 a10 a11 a12 a20 a21 a22
  dsimp only
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · linear_combination -hr00 + hc11 + hc22 - 2 * a00
  · linear_combination -hr11 + hc00 + hc22 - 2 * a11
  · linear_combination -hr22 + hc00 + hc11 - 2 * a22
  · linear_combination -hc22 + hr00 + hr11 + 2 * a22
  · linear_combination -hc11 + hr00 + hr22 + 2 * a11
  · linear_combination -hc00 + hr11 + hr22 + 2 * a00
  · linear_combination -(a10 + a01 + hc01 + hr01)
  · linear_combination -(a02 + a20 + hc02 + hr02)
  · linear_combination -(a21 + a12 + hc12 + hr12)
  · linear_combination -(a12 + a21 - hc12 - hr12)
  · linear_combination a02 - a20 - hc02 + hr02
  · linear_combination -a01 + a10 + hc01 - hr01
  · linear_combination -a02 - a20 + hc02 + hr02
  · linear_combination -a12 + a21 + hc12 - hr12
  · linear_combination -a01 + a10 - hc01 + hr01
  · linear_combination -a01 - a10 + hc01 + hr01
  · linear_combination -(a12 - a21 + hc12 - hr12)
  · linear_combination a02 - a20 + hc02 - hr02

private lemma so3OfQuat_branch_reconstruct
    (q0 q1 q2 q3 W X Y Z d01 d02 d03 s12 s13 s23 : ℝ)
    (hq_diag : q0 ^ 2 = W / 4 ∧ q1 ^ 2 = X / 4 ∧ q2 ^ 2 = Y / 4 ∧ q3 ^ 2 = Z / 4)
    (hq_off : q0 * q1 = d01 / 4 ∧ q0 * q2 = d02 / 4 ∧ q0 * q3 = d03 / 4 ∧
      q1 * q2 = s12 / 4 ∧ q1 * q3 = s13 / 4 ∧ q2 * q3 = s23 / 4) :
    so3OfQuat ![q0, q1, q2, q3] =
      !![(W + X - Y - Z) / 4, (s12 - d03) / 2, (s13 + d02) / 2;
         (s12 + d03) / 2, (W - X + Y - Z) / 4, (s23 - d01) / 2;
         (s13 - d02) / 2, (s23 + d01) / 2, (W - X - Y + Z) / 4] := by
  ext i j
  rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
    simp only [so3OfQuat, Matrix.of_apply, Matrix.cons_val]
  · rw [hq_diag.1, hq_diag.2.1, hq_diag.2.2.1, hq_diag.2.2.2]; ring
  · rw [hq_off.2.2.2.1, hq_off.2.2.1]; ring
  · rw [hq_off.2.2.2.2.1, hq_off.2.1]; ring
  · rw [hq_off.2.2.2.1, hq_off.2.2.1]; ring
  · rw [hq_diag.1, hq_diag.2.1, hq_diag.2.2.1, hq_diag.2.2.2]; ring
  · rw [hq_off.2.2.2.2.2, hq_off.1]; ring
  · rw [hq_off.2.2.2.2.1, hq_off.2.1]; ring
  · rw [hq_off.2.2.2.2.2, hq_off.1]; ring
  · rw [hq_diag.1, hq_diag.2.1, hq_diag.2.2.1, hq_diag.2.2.2]; ring

/-- **Block 4 (`CRY-475`):** Full `S^3 → SO(3)` surjectivity via explicit 4-branch Shepperd inverse
`quatOfSO3` and exact `ZMod 2` fiber characterization (`so3OfQuat p = so3OfQuat q ↔ p = q ∨ p = -q`). -/
theorem so3OfQuat_surjective_and_kernel :
    (∀ R : Matrix (Fin 3) (Fin 3) ℝ, Rᵀ * R = 1 → R.det = 1 →
      qnormSqR (quatOfSO3 R) = 1 ∧ so3OfQuat (quatOfSO3 R) = R) ∧
    (∀ p q : Fin 4 → ℝ, qnormSqR p = 1 → qnormSqR q = 1 →
      (so3OfQuat p = so3OfQuat q ↔ p = q ∨ p = -q)) := by
  constructor
  · intro R hO hDet
    have hrk := so3_shepperd_rank1 R hO hDet
    set W := 1 + R 0 0 + R 1 1 + R 2 2
    set X := 1 + R 0 0 - R 1 1 - R 2 2
    set Y := 1 - R 0 0 + R 1 1 - R 2 2
    set Z := 1 - R 0 0 - R 1 1 + R 2 2
    set d01 := R 2 1 - R 1 2
    set d02 := R 0 2 - R 2 0
    set d03 := R 1 0 - R 0 1
    set s12 := R 0 1 + R 1 0
    set s13 := R 0 2 + R 2 0
    set s23 := R 1 2 + R 2 1
    rcases hrk with ⟨⟨hd01, hd02, hd03, hs12, hs13, hs23⟩,
      ⟨h012, h013, h023⟩, ⟨h123, h120, h130⟩, ⟨h213, h210, h230⟩, ⟨h312, h310, h320⟩⟩
    have hsum4 : W + X + Y + Z = 4 := by dsimp [W, X, Y, Z]; ring
    have hRmat : R = !![(W + X - Y - Z) / 4, (s12 - d03) / 2, (s13 + d02) / 2;
                        (s12 + d03) / 2, (W - X + Y - Z) / 4, (s23 - d01) / 2;
                        (s13 - d02) / 2, (s23 + d01) / 2, (W - X - Y + Z) / 4] := by
      ext i j
      rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
        simp only [Matrix.of_apply, Matrix.cons_val] <;>
        dsimp only [W, X, Y, Z, d01, d02, d03, s12, s13, s23] <;> ring
    by_cases htr : 0 < R 0 0 + R 1 1 + R 2 2
    · have hW_pos : 0 < W := by dsimp [W]; linarith
      set s := 2 * Real.sqrt W
      have hs_pos : 0 < s := by positivity
      have hs2 : s ^ 2 = 4 * W := by dsimp [s]; rw [mul_pow, Real.sq_sqrt hW_pos.le]; ring
      have hq_eq : quatOfSO3 R = ![s / 4, d01 / s, d02 / s, d03 / s] := by
        unfold quatOfSO3
        dsimp only
        simp only [htr, ↓reduceIte]
        rw [show 1 + (R 0 0 + R 1 1 + R 2 2) = W by dsimp only [W]; ring]
      rw [hq_eq]
      have hq_diag : (s / 4) ^ 2 = W / 4 ∧ (d01 / s) ^ 2 = X / 4 ∧
          (d02 / s) ^ 2 = Y / 4 ∧ (d03 / s) ^ 2 = Z / 4 := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [div_pow, hs2]; ring
        · rw [div_pow, hd01, hs2]; field_simp [hW_pos.ne']
        · rw [div_pow, hd02, hs2]; field_simp [hW_pos.ne']
        · rw [div_pow, hd03, hs2]; field_simp [hW_pos.ne']
      have hnrm : qnormSqR ![s / 4, d01 / s, d02 / s, d03 / s] = 1 := by
        unfold qnormSqR
        simp only [Matrix.cons_val]
        rw [hq_diag.1, hq_diag.2.1, hq_diag.2.2.1, hq_diag.2.2.2]
        linarith [hsum4]
      have hq_off : (s / 4) * (d01 / s) = d01 / 4 ∧ (s / 4) * (d02 / s) = d02 / 4 ∧
          (s / 4) * (d03 / s) = d03 / 4 ∧ (d01 / s) * (d02 / s) = s12 / 4 ∧
          (d01 / s) * (d03 / s) = s13 / 4 ∧ (d02 / s) * (d03 / s) = s23 / 4 := by
        refine ⟨by field_simp [hs_pos.ne'], by field_simp [hs_pos.ne'],
          by field_simp [hs_pos.ne'], ?_, ?_, ?_⟩
        · calc (d01 / s) * (d02 / s) = (d01 * d02) / s ^ 2 := by ring
            _ = (W * s12) / (4 * W) := by rw [h012, hs2]
            _ = s12 / 4 := by field_simp [hW_pos.ne']
        · calc (d01 / s) * (d03 / s) = (d01 * d03) / s ^ 2 := by ring
            _ = (W * s13) / (4 * W) := by rw [h013, hs2]
            _ = s13 / 4 := by field_simp [hW_pos.ne']
        · calc (d02 / s) * (d03 / s) = (d02 * d03) / s ^ 2 := by ring
            _ = (W * s23) / (4 * W) := by rw [h023, hs2]
            _ = s23 / 4 := by field_simp [hW_pos.ne']
      refine ⟨hnrm, ?_⟩
      rw [hRmat]
      exact so3OfQuat_branch_reconstruct (s / 4) (d01 / s) (d02 / s) (d03 / s)
        W X Y Z d01 d02 d03 s12 s13 s23 hq_diag hq_off
    · by_cases hR0 : R 1 1 ≤ R 0 0 ∧ R 2 2 ≤ R 0 0
      · have hX_pos : 0 < X := by
          have hW_le1 : W ≤ 1 := by dsimp [W]; linarith
          have hYX : Y ≤ X := by dsimp [X, Y]; linarith [hR0.1]
          have hZX : Z ≤ X := by dsimp [X, Z]; linarith [hR0.2]
          linarith [hsum4]
        set s := 2 * Real.sqrt X
        have hs_pos : 0 < s := by positivity
        have hs2 : s ^ 2 = 4 * X := by dsimp [s]; rw [mul_pow, Real.sq_sqrt hX_pos.le]; ring
        have hq_eq : quatOfSO3 R = ![d01 / s, s / 4, s12 / s, s13 / s] := by
          unfold quatOfSO3
          dsimp only
          simp only [htr, hR0, ↓reduceIte]
          rfl
        rw [hq_eq]
        have hq_diag : (d01 / s) ^ 2 = W / 4 ∧ (s / 4) ^ 2 = X / 4 ∧
            (s12 / s) ^ 2 = Y / 4 ∧ (s13 / s) ^ 2 = Z / 4 := by
          refine ⟨?_, ?_, ?_, ?_⟩
          · rw [div_pow, hd01, hs2]; field_simp [hX_pos.ne']
          · rw [div_pow, hs2]; ring
          · rw [div_pow, hs12, hs2]; field_simp [hX_pos.ne']
          · rw [div_pow, hs13, hs2]; field_simp [hX_pos.ne']
        have hnrm : qnormSqR ![d01 / s, s / 4, s12 / s, s13 / s] = 1 := by
          unfold qnormSqR
          simp only [Matrix.cons_val]
          rw [hq_diag.1, hq_diag.2.1, hq_diag.2.2.1, hq_diag.2.2.2]
          linarith [hsum4]
        have hq_off : (d01 / s) * (s / 4) = d01 / 4 ∧ (d01 / s) * (s12 / s) = d02 / 4 ∧
            (d01 / s) * (s13 / s) = d03 / 4 ∧ (s / 4) * (s12 / s) = s12 / 4 ∧
            (s / 4) * (s13 / s) = s13 / 4 ∧ (s12 / s) * (s13 / s) = s23 / 4 := by
          refine ⟨by field_simp [hs_pos.ne'], ?_, ?_,
            by field_simp [hs_pos.ne'], by field_simp [hs_pos.ne'], ?_⟩
          · calc (d01 / s) * (s12 / s) = (s12 * d01) / s ^ 2 := by ring
              _ = (X * d02) / (4 * X) := by rw [h120, hs2]
              _ = d02 / 4 := by field_simp [hX_pos.ne']
          · calc (d01 / s) * (s13 / s) = (s13 * d01) / s ^ 2 := by ring
              _ = (X * d03) / (4 * X) := by rw [h130, hs2]
              _ = d03 / 4 := by field_simp [hX_pos.ne']
          · calc (s12 / s) * (s13 / s) = (s12 * s13) / s ^ 2 := by ring
              _ = (X * s23) / (4 * X) := by rw [h123, hs2]
              _ = s23 / 4 := by field_simp [hX_pos.ne']
        refine ⟨hnrm, ?_⟩
        rw [hRmat]
        exact so3OfQuat_branch_reconstruct (d01 / s) (s / 4) (s12 / s) (s13 / s)
          W X Y Z d01 d02 d03 s12 s13 s23 hq_diag hq_off
      · by_cases hR1 : R 2 2 ≤ R 1 1
        · have hR01 : R 0 0 < R 1 1 := by
            by_contra hle; push Not at hle
            exact hR0 ⟨hle, le_trans hR1 hle⟩
          have hY_pos : 0 < Y := by
            have hW_le1 : W ≤ 1 := by dsimp [W]; linarith
            have hXY : X ≤ Y := by dsimp [X, Y]; linarith [hR01]
            have hZY : Z ≤ Y := by dsimp [Y, Z]; linarith [hR1]
            linarith [hsum4]
          set s := 2 * Real.sqrt Y
          have hs_pos : 0 < s := by positivity
          have hs2 : s ^ 2 = 4 * Y := by dsimp [s]; rw [mul_pow, Real.sq_sqrt hY_pos.le]; ring
          have hq_eq : quatOfSO3 R = ![d02 / s, s12 / s, s / 4, s23 / s] := by
            unfold quatOfSO3
            dsimp only
            simp only [htr, hR0, hR1, ↓reduceIte]
            rw [show 1 + R 1 1 - R 0 0 - R 2 2 = Y by dsimp only [Y]; ring]
          rw [hq_eq]
          have hq_diag : (d02 / s) ^ 2 = W / 4 ∧ (s12 / s) ^ 2 = X / 4 ∧
              (s / 4) ^ 2 = Y / 4 ∧ (s23 / s) ^ 2 = Z / 4 := by
            refine ⟨?_, ?_, ?_, ?_⟩
            · rw [div_pow, hd02, hs2]; field_simp [hY_pos.ne']
            · rw [div_pow, hs12, hs2]; field_simp [hY_pos.ne']
            · rw [div_pow, hs2]; ring
            · rw [div_pow, hs23, hs2]; field_simp [hY_pos.ne']
          have hnrm : qnormSqR ![d02 / s, s12 / s, s / 4, s23 / s] = 1 := by
            unfold qnormSqR
            simp only [Matrix.cons_val]
            rw [hq_diag.1, hq_diag.2.1, hq_diag.2.2.1, hq_diag.2.2.2]
            linarith [hsum4]
          have hq_off : (d02 / s) * (s12 / s) = d01 / 4 ∧ (d02 / s) * (s / 4) = d02 / 4 ∧
              (d02 / s) * (s23 / s) = d03 / 4 ∧ (s12 / s) * (s / 4) = s12 / 4 ∧
              (s12 / s) * (s23 / s) = s13 / 4 ∧ (s / 4) * (s23 / s) = s23 / 4 := by
            refine ⟨?_, by field_simp [hs_pos.ne'], ?_,
              by field_simp [hs_pos.ne'], ?_, by field_simp [hs_pos.ne']⟩
            · calc (d02 / s) * (s12 / s) = (s12 * d02) / s ^ 2 := by ring
                _ = (Y * d01) / (4 * Y) := by rw [h210, hs2]
                _ = d01 / 4 := by field_simp [hY_pos.ne']
            · calc (d02 / s) * (s23 / s) = (s23 * d02) / s ^ 2 := by ring
                _ = (Y * d03) / (4 * Y) := by rw [h230, hs2]
                _ = d03 / 4 := by field_simp [hY_pos.ne']
            · calc (s12 / s) * (s23 / s) = (s12 * s23) / s ^ 2 := by ring
                _ = (Y * s13) / (4 * Y) := by rw [h213, hs2]
                _ = s13 / 4 := by field_simp [hY_pos.ne']
          refine ⟨hnrm, ?_⟩
          rw [hRmat]
          exact so3OfQuat_branch_reconstruct (d02 / s) (s12 / s) (s / 4) (s23 / s)
            W X Y Z d01 d02 d03 s12 s13 s23 hq_diag hq_off
        · have hR12 : R 1 1 < R 2 2 := lt_of_not_ge hR1
          have hR02 : R 0 0 < R 2 2 := by
            by_contra hle; push Not at hle
            exact hR0 ⟨le_trans hR12.le hle, hle⟩
          have hZ_pos : 0 < Z := by
            have hW_le1 : W ≤ 1 := by dsimp [W]; linarith
            have hXZ : X ≤ Z := by dsimp [X, Z]; linarith [hR02]
            have hYZ : Y ≤ Z := by dsimp [Y, Z]; linarith [hR12]
            linarith [hsum4]
          set s := 2 * Real.sqrt Z
          have hs_pos : 0 < s := by positivity
          have hs2 : s ^ 2 = 4 * Z := by dsimp [s]; rw [mul_pow, Real.sq_sqrt hZ_pos.le]; ring
          have hq_eq : quatOfSO3 R = ![d03 / s, s13 / s, s23 / s, s / 4] := by
            unfold quatOfSO3
            dsimp only
            simp only [htr, hR0, hR1, ↓reduceIte]
            rw [show 1 + R 2 2 - R 0 0 - R 1 1 = Z by dsimp only [Z]; ring]
          rw [hq_eq]
          have hq_diag : (d03 / s) ^ 2 = W / 4 ∧ (s13 / s) ^ 2 = X / 4 ∧
              (s23 / s) ^ 2 = Y / 4 ∧ (s / 4) ^ 2 = Z / 4 := by
            refine ⟨?_, ?_, ?_, ?_⟩
            · rw [div_pow, hd03, hs2]; field_simp [hZ_pos.ne']
            · rw [div_pow, hs13, hs2]; field_simp [hZ_pos.ne']
            · rw [div_pow, hs23, hs2]; field_simp [hZ_pos.ne']
            · rw [div_pow, hs2]; ring
          have hnrm : qnormSqR ![d03 / s, s13 / s, s23 / s, s / 4] = 1 := by
            unfold qnormSqR
            simp only [Matrix.cons_val]
            rw [hq_diag.1, hq_diag.2.1, hq_diag.2.2.1, hq_diag.2.2.2]
            linarith [hsum4]
          have hq_off : (d03 / s) * (s13 / s) = d01 / 4 ∧ (d03 / s) * (s23 / s) = d02 / 4 ∧
              (d03 / s) * (s / 4) = d03 / 4 ∧ (s13 / s) * (s23 / s) = s12 / 4 ∧
              (s13 / s) * (s / 4) = s13 / 4 ∧ (s23 / s) * (s / 4) = s23 / 4 := by
            refine ⟨?_, ?_, by field_simp [hs_pos.ne'], ?_,
              by field_simp [hs_pos.ne'], by field_simp [hs_pos.ne']⟩
            · calc (d03 / s) * (s13 / s) = (s13 * d03) / s ^ 2 := by ring
                _ = (Z * d01) / (4 * Z) := by rw [h310, hs2]
                _ = d01 / 4 := by field_simp [hZ_pos.ne']
            · calc (d03 / s) * (s23 / s) = (s23 * d03) / s ^ 2 := by ring
                _ = (Z * d02) / (4 * Z) := by rw [h320, hs2]
                _ = d02 / 4 := by field_simp [hZ_pos.ne']
            · calc (s13 / s) * (s23 / s) = (s13 * s23) / s ^ 2 := by ring
                _ = (Z * s12) / (4 * Z) := by rw [h312, hs2]
                _ = s12 / 4 := by field_simp [hZ_pos.ne']
          refine ⟨hnrm, ?_⟩
          rw [hRmat]
          exact so3OfQuat_branch_reconstruct (d03 / s) (s13 / s) (s23 / s) (s / 4)
            W X Y Z d01 d02 d03 s12 s13 s23 hq_diag hq_off
  · intro p q hp hq
    have hmul_hom : ∀ a b : Fin 4 → ℝ, so3OfQuat (qmulR a b) = so3OfQuat a * so3OfQuat b := by
      intro a b
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [so3OfQuat, qmulR, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
    have horth : ∀ a : Fin 4 → ℝ, (so3OfQuat a)ᵀ * so3OfQuat a = (qnormSqR a ^ 2) • 1 := by
      intro a
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [so3OfQuat, qnormSqR, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three] <;> ring
    have hconj_orth : ∀ a : Fin 4 → ℝ, so3OfQuat (qconjR a) = (so3OfQuat a)ᵀ := by
      intro a
      ext i j; fin_cases i <;> fin_cases j <;> simp [so3OfQuat, qconjR] <;> ring
    have hneg_so3 : ∀ a : Fin 4 → ℝ, so3OfQuat (-a) = so3OfQuat a := by
      intro a; ext i j; fin_cases i <;> fin_cases j <;> simp [so3OfQuat]
    have hnorm_mul : ∀ a b : Fin 4 → ℝ, qnormSqR (qmulR a b) = qnormSqR a * qnormSqR b := by
      intro a b; simp [qnormSqR, qmulR]; ring
    have hnorm_conj : ∀ a : Fin 4 → ℝ, qnormSqR (qconjR a) = qnormSqR a := by
      intro a; simp [qnormSqR, qconjR]
    have hker1 : ∀ r : Fin 4 → ℝ, qnormSqR r = 1 →
        (so3OfQuat r = 1 ↔ r = ![1, 0, 0, 0] ∨ r = ![-1, 0, 0, 0]) := by
      intro r hr
      constructor
      · intro h1
        have h00 := congrFun (congrFun h1 0) 0
        have h11 := congrFun (congrFun h1 1) 1
        have h22 := congrFun (congrFun h1 2) 2
        simp only [so3OfQuat, Matrix.of_apply, Matrix.one_apply_eq, Matrix.cons_val] at h00 h11 h22
        unfold qnormSqR at hr
        have hr1 : r 1 = 0 := sq_eq_zero_iff.mp (by nlinarith)
        have hr2 : r 2 = 0 := sq_eq_zero_iff.mp (by nlinarith)
        have hr3 : r 3 = 0 := sq_eq_zero_iff.mp (by nlinarith)
        have hr0 : r 0 = 1 ∨ r 0 = -1 := sq_eq_one_iff.mp (by nlinarith [hr, hr1, hr2, hr3])
        rcases hr0 with h | h
        · left; ext i; fin_cases i
          · simp [h]
          · simp [hr1]
          · simp [hr2]
          · simp [hr3]
        · right; ext i; fin_cases i
          · simp [h]
          · simp [hr1]
          · simp [hr2]
          · simp [hr3]
      · rintro (rfl | rfl) <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [so3OfQuat]
    have hmul_assoc_conj : ∀ a b : Fin 4 → ℝ, qnormSqR a = 1 → qmulR a (qmulR (qconjR a) b) = b := by
      intro a b ha
      unfold qnormSqR at ha
      ext i; rcases fin4_cases i with rfl | rfl | rfl | rfl
      · simp only [qmulR, qconjR, Matrix.cons_val]; linear_combination (b 0) * ha
      · simp only [qmulR, qconjR, Matrix.cons_val]; linear_combination (b 1) * ha
      · simp only [qmulR, qconjR, Matrix.cons_val]; linear_combination (b 2) * ha
      · simp only [qmulR, qconjR, Matrix.cons_val]; linear_combination (b 3) * ha
    constructor
    · intro hpeq
      let r := qmulR (qconjR q) p
      have hrn : qnormSqR r = 1 := by rw [hnorm_mul, hnorm_conj, hq, hp, mul_one]
      have hr1 : so3OfQuat r = 1 := by
        rw [hmul_hom, hconj_orth, hpeq, horth q, hq, one_pow, one_smul]
      rcases (hker1 r hrn).mp hr1 with h1 | hm1
      · left
        have hid : qmulR q r = p := hmul_assoc_conj q p hq
        rw [← hid, h1]
        ext i; fin_cases i <;> simp [qmulR]
      · right
        have hid : qmulR q r = p := hmul_assoc_conj q p hq
        have hqm1 : qmulR q ![-1, 0, 0, 0] = -q := by
          ext i; fin_cases i <;> simp [qmulR]
        rw [← hid, hm1, hqm1]
    · rintro (rfl | rfl)
      · rfl
      · exact hneg_so3 q

/-! ## §5 (`CRY-511`): Spacelike `HasDerivAt` / `deriv` Wightman PDEs -/

open Reached.EquivalencePrincipleTurnRulesAndSpinStatistics
open Reached.QuantumCompletionAndModuliInflation

/-- `(-, +, +, +)` 4D real Minkowski inner product. (`reading/established`) -/
def minkDot4R (u v : Fin 4 → ℝ) : ℝ :=
  -(u 0 * v 0) + u 1 * v 1 + u 2 * v 2 + u 3 * v 3

/-- `(-, +, +, +)` Minkowski signature weights `diag(-1, 1, 1, 1)`. (`reading/established`) -/
def etaMink4 (μ : Fin 4) : ℝ :=
  if μ = 0 then -1 else 1

/-- Standard `2 x 2` Pauli matrix basis `(I, sigma_1, sigma_2, sigma_3)` matching `hermMinkC`. (`reading/established`) -/
noncomputable def pauli4 : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => !![1, 0; 0, 1]
  | 1 => !![0, 1; 1, 0]
  | 2 => !![0, -Complex.I; Complex.I, 0]
  | 3 => !![1, 0; 0, -1]

/-- Coordinate partial derivative along `μ : Fin 4` of a function `(Fin 4 → ℝ) → ℂ`. (`reading/established`) -/
noncomputable def partialR (f : (Fin 4 → ℝ) → ℂ) (μ : Fin 4) (x : Fin 4 → ℝ) : ℂ :=
  deriv (fun t : ℝ => f (Function.update x μ t)) (x μ)

/-- Minkowski d'Alembertian `□ f = ∑ μ, etaMink4 μ * ∂_μ ∂_μ f`. (`reading/established`) -/
noncomputable def boxR (f : (Fin 4 → ℝ) → ℂ) (x : Fin 4 → ℝ) : ℂ :=
  ∑ μ : Fin 4, (etaMink4 μ : ℂ) * partialR (partialR f μ) μ x

private noncomputable def hermMinkR4 (x : Fin 4 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  hermMinkC (x 0 : ℂ) (x 1 : ℂ) (x 2 : ℂ) (x 3 : ℂ)

private lemma neg_det_hermMinkR4 (x : Fin 4 → ℝ) :
    -(hermMinkR4 x).det = (minkDot4R x x : ℂ) := by
  simp only [hermMinkR4, hermMinkC, Matrix.det_fin_two_of, minkDot4R]
  push_cast
  linear_combination -(x 2 : ℂ) ^ 2 * Complex.I_sq

private lemma pairEps_hermMinkR4 (u v : Fin 4 → ℝ) :
    pairEps (hermMinkR4 u) (hermMinkR4 v) = -2 * (minkDot4R u v : ℂ) := by
  simp only [pairEps, sl2cEps2, hermMinkR4, hermMinkC, Matrix.trace, Matrix.diag,
    Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, minkDot4R]
  simp only [Matrix.of_apply, Matrix.cons_val]
  push_cast
  linear_combination 2 * (u 2 : ℂ) * (v 2 : ℂ) * Complex.I_sq

private lemma minkDot4R_update (x : Fin 4 → ℝ) (μ : Fin 4) (t : ℝ) :
    minkDot4R (Function.update x μ t) (Function.update x μ t) =
      minkDot4R x x + etaMink4 μ * (t ^ 2 - x μ ^ 2) := by
  fin_cases μ <;> simp [minkDot4R, etaMink4] <;> ring

private lemma minkDot4R_update_linear (u x : Fin 4 → ℝ) (μ : Fin 4) (t : ℝ) :
    minkDot4R u (Function.update x μ t) =
      minkDot4R u x + etaMink4 μ * u μ * (t - x μ) := by
  fin_cases μ <;> simp [minkDot4R, etaMink4] <;> ring

private lemma minkDot4R_ne_zero_eventually (x : Fin 4 → ℝ) (hx : minkDot4R x x ≠ 0) (μ : Fin 4) :
    ∀ᶠ t in 𝓝 (x μ), minkDot4R (Function.update x μ t) (Function.update x μ t) ≠ 0 := by
  have hcont : Continuous (fun t : ℝ => minkDot4R (Function.update x μ t) (Function.update x μ t)) := by
    simp_rw [minkDot4R_update]
    fun_prop
  have hval : minkDot4R (Function.update x μ (x μ)) (Function.update x μ (x μ)) ≠ 0 := by
    simpa [Function.update_eq_self] using hx
  exact hcont.continuousAt.eventually_ne hval

private lemma hasDerivAt_ofReal_comp {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t : ℝ => (f t : ℂ)) (f' : ℂ) x := by
  simpa using hf.ofReal_comp

private lemma hasDerivAt_minkDot_self (x : Fin 4 → ℝ) (μ : Fin 4) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (minkDot4R (Function.update x μ s) (Function.update x μ s) : ℂ))
      (2 * (etaMink4 μ : ℂ) * ((Function.update x μ t μ : ℝ) : ℂ)) t := by
  have hr : HasDerivAt (fun s : ℝ => minkDot4R x x + etaMink4 μ * (s ^ 2 - x μ ^ 2))
      (etaMink4 μ * (2 * t)) t := by
    have h1 := ((hasDerivAt_pow 2 t).sub_const (x μ ^ 2)).const_mul (etaMink4 μ)
    simpa using h1.const_add (minkDot4R x x)
  simp_rw [minkDot4R_update]
  refine (hasDerivAt_ofReal_comp hr).congr_deriv ?_
  simp only [Function.update_self]
  push_cast
  ring

private lemma hasDerivAt_sInv (x : Fin 4 → ℝ) (hx : minkDot4R x x ≠ 0) (μ : Fin 4) :
    HasDerivAt (fun t : ℝ => (minkDot4R (Function.update x μ t) (Function.update x μ t) : ℂ)⁻¹)
      (-2 * (etaMink4 μ : ℂ) * (x μ : ℂ) / (minkDot4R x x : ℂ) ^ 2) (x μ) := by
  have hs := hasDerivAt_minkDot_self x μ (x μ)
  have hne : (minkDot4R (Function.update x μ (x μ)) (Function.update x μ (x μ)) : ℂ) ≠ 0 := by
    rw [Function.update_eq_self]; exact Complex.ofReal_ne_zero.mpr hx
  have hinv := hs.inv hne
  refine hinv.congr_deriv ?_
  simp only [Function.update_eq_self, Function.update_self]
  ring

private lemma hasDerivAt_sInv2 (x : Fin 4 → ℝ) (hx : minkDot4R x x ≠ 0) (μ : Fin 4) :
    HasDerivAt (fun t : ℝ => ((minkDot4R (Function.update x μ t) (Function.update x μ t) : ℂ) ^ 2)⁻¹)
      (-4 * (etaMink4 μ : ℂ) * (x μ : ℂ) / (minkDot4R x x : ℂ) ^ 3) (x μ) := by
  have hs := (hasDerivAt_minkDot_self x μ (x μ)).pow 2
  have hne : (minkDot4R (Function.update x μ (x μ)) (Function.update x μ (x μ)) : ℂ) ^ 2 ≠ 0 := by
    rw [Function.update_eq_self]; exact pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hx)
  have hinv := hs.inv hne
  refine hinv.congr_deriv ?_
  simp only [Pi.pow_apply, Function.update_eq_self, Function.update_self]
  have hcx : (minkDot4R x x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
  rw [div_eq_div_iff (pow_ne_zero 2 (pow_ne_zero 2 hcx)) (pow_ne_zero 3 hcx)]
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

private lemma partialR_sInv_eq (y : Fin 4 → ℝ) (hy : minkDot4R y y ≠ 0) (μ : Fin 4) :
    partialR (fun z => (minkDot4R z z : ℂ)⁻¹) μ y =
      -2 * (etaMink4 μ : ℂ) * (y μ : ℂ) / (minkDot4R y y : ℂ) ^ 2 :=
  (hasDerivAt_sInv y hy μ).deriv

private lemma hasDerivAt_partialR_sInv (x : Fin 4 → ℝ) (hx : minkDot4R x x ≠ 0) (ν μ : Fin 4) :
    HasDerivAt (fun t : ℝ => partialR (fun z => (minkDot4R z z : ℂ)⁻¹) μ (Function.update x ν t))
      ((-2 * (etaMink4 μ : ℂ) * (if μ = ν then (1 : ℂ) else 0) * (minkDot4R x x : ℂ) +
        8 * (etaMink4 μ : ℂ) * (etaMink4 ν : ℂ) * (x μ : ℂ) * (x ν : ℂ)) /
        (minkDot4R x x : ℂ) ^ 3) (x ν) := by
  have hev : (fun t : ℝ => partialR (fun z => (minkDot4R z z : ℂ)⁻¹) μ (Function.update x ν t)) =ᶠ[𝓝 (x ν)]
      (fun t : ℝ => -2 * (etaMink4 μ : ℂ) * ((Function.update x ν t μ : ℝ) : ℂ) /
        (minkDot4R (Function.update x ν t) (Function.update x ν t) : ℂ) ^ 2) := by
    filter_upwards [minkDot4R_ne_zero_eventually x hx ν] with t ht
    exact partialR_sInv_eq (Function.update x ν t) ht μ
  have hnum : HasDerivAt (fun t : ℝ => -2 * (etaMink4 μ : ℂ) * ((Function.update x ν t μ : ℝ) : ℂ))
      (-2 * (etaMink4 μ : ℂ) * (if μ = ν then (1 : ℂ) else 0)) (x ν) := by
    by_cases hμν : μ = ν
    · subst hμν
      have hfn : (fun t : ℝ => -2 * (etaMink4 μ : ℂ) * ((Function.update x μ t μ : ℝ) : ℂ)) =
          (fun t : ℝ => -2 * (etaMink4 μ : ℂ) * (t : ℂ)) := by
        ext t; simp [Function.update_self]
      rw [hfn]
      simpa using ((hasDerivAt_ofReal_comp (hasDerivAt_id (x μ))).const_mul (-2 * (etaMink4 μ : ℂ)))
    · have hfn : (fun t : ℝ => -2 * (etaMink4 μ : ℂ) * ((Function.update x ν t μ : ℝ) : ℂ)) =
          (fun _ : ℝ => -2 * (etaMink4 μ : ℂ) * (x μ : ℂ)) := by
        ext t; simp [Function.update_of_ne hμν]
      rw [hfn]
      simpa [hμν] using hasDerivAt_const (x ν) (-2 * (etaMink4 μ : ℂ) * (x μ : ℂ))
  have hden : HasDerivAt (fun t : ℝ => (minkDot4R (Function.update x ν t) (Function.update x ν t) : ℂ) ^ 2)
      (4 * (etaMink4 ν : ℂ) * (x ν : ℂ) * (minkDot4R x x : ℂ)) (x ν) := by
    have hp := (hasDerivAt_minkDot_self x ν (x ν)).pow 2
    refine hp.congr_deriv ?_
    simp only [Function.update_eq_self, Function.update_self]
    ring
  have hq := (hnum.div hden (by rw [Function.update_eq_self]; exact pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hx))).congr_of_eventuallyEq hev
  refine hq.congr_deriv ?_
  simp only [Function.update_eq_self]
  have hcx : (minkDot4R x x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
  field_simp [hcx]
  ring

private lemma etaMink4_sq (μ : Fin 4) : etaMink4 μ ^ 2 = 1 := by
  fin_cases μ <;> norm_num [etaMink4]

private lemma sum_etaMink4_sq_x_sq (x : Fin 4 → ℝ) :
    ∑ μ : Fin 4, (etaMink4 μ : ℂ) * (etaMink4 μ : ℂ) ^ 2 * (x μ : ℂ) ^ 2 = (minkDot4R x x : ℂ) := by
  simp only [Fin.sum_univ_four, etaMink4, minkDot4R]
  push_cast
  ring

private lemma sum_etaMink4_self : ∑ μ : Fin 4, etaMink4 μ = 2 := by
  simp [Fin.sum_univ_four, etaMink4]
  norm_num

private lemma wightmanVec11_closed (x u v : Fin 4 → ℝ) :
    let U : SpinorTensor 1 1 := fun idx => hermMinkR4 u (idx.1 0) (idx.2 0)
    let V : SpinorTensor 1 1 := fun idx => hermMinkR4 v (idx.1 0) (idx.2 0)
    wightmanVec11 (hermMinkR4 x) U V =
      (minkDot4R u v : ℂ) / (minkDot4R x x : ℂ) +
        ((minkDot4R u x : ℂ) * (minkDot4R v x : ℂ)) / (minkDot4R x x : ℂ) ^ 2 := by
  intro U V
  unfold wightmanVec11
  dsimp only
  have hUmat : (Matrix.of fun a b => U (fun _ => a, fun _ => b)) = hermMinkR4 u := by
    ext a b; rfl
  have hVmat : (Matrix.of fun a b => V (fun _ => a, fun _ => b)) = hermMinkR4 v := by
    ext a b; rfl
  rw [hUmat, hVmat, neg_det_hermMinkR4, pairEps_hermMinkR4 u v,
    pairEps_hermMinkR4 u x, pairEps_hermMinkR4 x v]
  have hsym : minkDot4R x v = minkDot4R v x := by
    simp only [minkDot4R]; ring
  rw [hsym]
  ring

private lemma wightmanWeylL_matrix_entry (x : Fin 4 → ℝ) (a b : Fin 2) :
    let eL := fun c : Fin 2 => (fun idx : (Fin 1 → Fin 2) × (Fin 0 → Fin 2) =>
      if idx.1 0 = c then (1 : ℂ) else 0)
    let eR := fun c : Fin 2 => (fun idx : (Fin 0 → Fin 2) × (Fin 1 → Fin 2) =>
      if idx.2 0 = c then (1 : ℂ) else 0)
    wightmanWeylL (hermMinkR4 x) (eL a) (eR b) =
      (sl2cEps2ᵀ * hermMinkR4 x * sl2cEps2) a b / (minkDot4R x x : ℂ) ^ 2 := by
  intro eL eR
  unfold wightmanWeylL
  rw [neg_det_hermMinkR4]
  congr 1
  fin_cases a <;> fin_cases b <;>
    simp [eL, eR, sl2cEps2, hermMinkR4, hermMinkC, Matrix.mulVec, dotProduct, Matrix.mul_apply,
      Matrix.transpose_apply, Fin.sum_univ_two]

private lemma wightmanWeylR_matrix_entry (x : Fin 4 → ℝ) (a b : Fin 2) :
    let eL := fun c : Fin 2 => (fun idx : (Fin 1 → Fin 2) × (Fin 0 → Fin 2) =>
      if idx.1 0 = c then (1 : ℂ) else 0)
    let eR := fun c : Fin 2 => (fun idx : (Fin 0 → Fin 2) × (Fin 1 → Fin 2) =>
      if idx.2 0 = c then (1 : ℂ) else 0)
    wightmanWeylR (hermMinkR4 x) (eR a) (eL b) =
      (sl2cEps2ᵀ * (hermMinkR4 x)ᵀ * sl2cEps2) a b / (minkDot4R x x : ℂ) ^ 2 := by
  intro eL eR
  unfold wightmanWeylR
  rw [neg_det_hermMinkR4]
  congr 1
  fin_cases a <;> fin_cases b <;>
    simp [eL, eR, sl2cEps2, hermMinkR4, hermMinkC, Matrix.mulVec, dotProduct, Matrix.mul_apply,
      Matrix.transpose_apply, Fin.sum_univ_two]

private lemma hermMinkR4_update (x : Fin 4 → ℝ) (μ : Fin 4) (t : ℝ) :
    hermMinkR4 (Function.update x μ t) =
      hermMinkR4 x + ((t - x μ : ℝ) : ℂ) • pauli4 μ := by
  ext i j
  fin_cases μ <;> fin_cases i <;> fin_cases j <;>
    simp [hermMinkR4, hermMinkC, pauli4] <;> ring

private lemma pauli_weylL_sum_id :
    ∑ μ : Fin 4, (etaMink4 μ : ℂ) • ((pauli4 μ)ᵀ * (sl2cEps2ᵀ * pauli4 μ * sl2cEps2)) =
      (-4 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  simp only [Fin.sum_univ_four, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, etaMink4, pauli4, sl2cEps2,
    Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp <;> norm_num

private lemma pauli_weylL_x_id (x : Fin 4 → ℝ) :
    (hermMinkR4 x)ᵀ * (sl2cEps2ᵀ * hermMinkR4 x * sl2cEps2) =
      (-(minkDot4R x x : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, hermMinkR4, hermMinkC,
    sl2cEps2, minkDot4R, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp <;> ring

private lemma pauli_weylR_sum_id :
    ∑ μ : Fin 4, (etaMink4 μ : ℂ) • (pauli4 μ * (sl2cEps2ᵀ * (pauli4 μ)ᵀ * sl2cEps2)) =
      (-4 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  simp only [Fin.sum_univ_four, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, etaMink4, pauli4, sl2cEps2,
    Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp <;> norm_num

private lemma pauli_weylR_x_id (x : Fin 4 → ℝ) :
    hermMinkR4 x * (sl2cEps2ᵀ * (hermMinkR4 x)ᵀ * sl2cEps2) =
      (-(minkDot4R x x : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, hermMinkR4, hermMinkC,
    sl2cEps2, minkDot4R, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp <;> ring

private lemma hasDerivAt_weylL_entry (x : Fin 4 → ℝ) (hx : minkDot4R x x ≠ 0)
    (μ : Fin 4) (a b : Fin 2) :
    let eL := fun c : Fin 2 => (fun idx : (Fin 1 → Fin 2) × (Fin 0 → Fin 2) =>
      if idx.1 0 = c then (1 : ℂ) else 0)
    let eR := fun c : Fin 2 => (fun idx : (Fin 0 → Fin 2) × (Fin 1 → Fin 2) =>
      if idx.2 0 = c then (1 : ℂ) else 0)
    HasDerivAt (fun t : ℝ => wightmanWeylL (hermMinkR4 (Function.update x μ t)) (eL a) (eR b))
      ((sl2cEps2ᵀ * pauli4 μ * sl2cEps2) a b / (minkDot4R x x : ℂ) ^ 2 -
        4 * (etaMink4 μ : ℂ) * (x μ : ℂ) * (sl2cEps2ᵀ * hermMinkR4 x * sl2cEps2) a b /
          (minkDot4R x x : ℂ) ^ 3) (x μ) := by
  intro eL eR
  have hfn : (fun t : ℝ => wightmanWeylL (hermMinkR4 (Function.update x μ t)) (eL a) (eR b)) =
      (fun t : ℝ => ((sl2cEps2ᵀ * hermMinkR4 x * sl2cEps2) a b +
        ((t - x μ : ℝ) : ℂ) * (sl2cEps2ᵀ * pauli4 μ * sl2cEps2) a b) *
        ((minkDot4R (Function.update x μ t) (Function.update x μ t) : ℂ) ^ 2)⁻¹) := by
    ext t
    rw [wightmanWeylL_matrix_entry (Function.update x μ t) a b, hermMinkR4_update,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, div_eq_mul_inv]
  rw [hfn]
  have hnum : HasDerivAt (fun t : ℝ => (sl2cEps2ᵀ * hermMinkR4 x * sl2cEps2) a b +
      ((t - x μ : ℝ) : ℂ) * (sl2cEps2ᵀ * pauli4 μ * sl2cEps2) a b)
      ((sl2cEps2ᵀ * pauli4 μ * sl2cEps2) a b) (x μ) := by
    have h1 := ((hasDerivAt_ofReal_comp ((hasDerivAt_id (x μ)).sub_const (x μ))).mul_const
      ((sl2cEps2ᵀ * pauli4 μ * sl2cEps2) a b)).const_add ((sl2cEps2ᵀ * hermMinkR4 x * sl2cEps2) a b)
    refine h1.congr_deriv ?_; simp
  have hmul := hnum.mul (hasDerivAt_sInv2 x hx μ)
  refine hmul.congr_deriv ?_
  simp only [Function.update_eq_self, sub_self, Complex.ofReal_zero, zero_mul, add_zero]
  have hcx : (minkDot4R x x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
  field_simp [hcx]
  ring

private lemma hasDerivAt_weylR_entry (x : Fin 4 → ℝ) (hx : minkDot4R x x ≠ 0)
    (μ : Fin 4) (a b : Fin 2) :
    let eL := fun c : Fin 2 => (fun idx : (Fin 1 → Fin 2) × (Fin 0 → Fin 2) =>
      if idx.1 0 = c then (1 : ℂ) else 0)
    let eR := fun c : Fin 2 => (fun idx : (Fin 0 → Fin 2) × (Fin 1 → Fin 2) =>
      if idx.2 0 = c then (1 : ℂ) else 0)
    HasDerivAt (fun t : ℝ => wightmanWeylR (hermMinkR4 (Function.update x μ t)) (eR a) (eL b))
      ((sl2cEps2ᵀ * (pauli4 μ)ᵀ * sl2cEps2) a b / (minkDot4R x x : ℂ) ^ 2 -
        4 * (etaMink4 μ : ℂ) * (x μ : ℂ) * (sl2cEps2ᵀ * (hermMinkR4 x)ᵀ * sl2cEps2) a b /
          (minkDot4R x x : ℂ) ^ 3) (x μ) := by
  intro eL eR
  have hfn : (fun t : ℝ => wightmanWeylR (hermMinkR4 (Function.update x μ t)) (eR a) (eL b)) =
      (fun t : ℝ => ((sl2cEps2ᵀ * (hermMinkR4 x)ᵀ * sl2cEps2) a b +
        ((t - x μ : ℝ) : ℂ) * (sl2cEps2ᵀ * (pauli4 μ)ᵀ * sl2cEps2) a b) *
        ((minkDot4R (Function.update x μ t) (Function.update x μ t) : ℂ) ^ 2)⁻¹) := by
    ext t
    rw [wightmanWeylR_matrix_entry (Function.update x μ t) a b, hermMinkR4_update,
      Matrix.transpose_add, Matrix.transpose_smul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, div_eq_mul_inv]
  rw [hfn]
  have hnum : HasDerivAt (fun t : ℝ => (sl2cEps2ᵀ * (hermMinkR4 x)ᵀ * sl2cEps2) a b +
      ((t - x μ : ℝ) : ℂ) * (sl2cEps2ᵀ * (pauli4 μ)ᵀ * sl2cEps2) a b)
      ((sl2cEps2ᵀ * (pauli4 μ)ᵀ * sl2cEps2) a b) (x μ) := by
    have h1 := ((hasDerivAt_ofReal_comp ((hasDerivAt_id (x μ)).sub_const (x μ))).mul_const
      ((sl2cEps2ᵀ * (pauli4 μ)ᵀ * sl2cEps2) a b)).const_add
      ((sl2cEps2ᵀ * (hermMinkR4 x)ᵀ * sl2cEps2) a b)
    refine h1.congr_deriv ?_; simp
  have hmul := hnum.mul (hasDerivAt_sInv2 x hx μ)
  refine hmul.congr_deriv ?_
  simp only [Function.update_eq_self, sub_self, Complex.ofReal_zero, zero_mul, add_zero]
  have hcx : (minkDot4R x x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
  field_simp [hcx]
  ring

private lemma hasDerivAt_w11_comp (x : Fin 4 → ℝ) (hx : minkDot4R x x ≠ 0) (μ α β : Fin 4) :
    let hermSpinor : (Fin 4 → ℝ) → SpinorTensor 1 1 := fun u idx => hermMinkR4 u (idx.1 0) (idx.2 0)
    let eα : Fin 4 → ℝ := Pi.single α (1 : ℝ)
    let eβ : Fin 4 → ℝ := Pi.single β (1 : ℝ)
    HasDerivAt (fun t : ℝ => wightmanVec11 (hermMinkR4 (Function.update x μ t))
        (hermSpinor eα) (hermSpinor eβ))
      ((-2 * (etaMink4 μ : ℂ) * (minkDot4R eα eβ : ℂ) * (x μ : ℂ) +
        ((etaMink4 α : ℂ) * (if α = μ then (1 : ℂ) else 0) * (minkDot4R eβ x : ℂ) +
         (etaMink4 β : ℂ) * (if β = μ then (1 : ℂ) else 0) * (minkDot4R eα x : ℂ))) /
        (minkDot4R x x : ℂ) ^ 2 -
        4 * (etaMink4 μ : ℂ) * (x μ : ℂ) * (minkDot4R eα x : ℂ) * (minkDot4R eβ x : ℂ) /
          (minkDot4R x x : ℂ) ^ 3) (x μ) := by
  intro hermSpinor eα eβ
  have hfn : (fun t : ℝ => wightmanVec11 (hermMinkR4 (Function.update x μ t))
        (hermSpinor eα) (hermSpinor eβ)) =
      (fun t : ℝ => (minkDot4R eα eβ : ℂ) *
        (minkDot4R (Function.update x μ t) (Function.update x μ t) : ℂ)⁻¹ +
        ((minkDot4R eα (Function.update x μ t) : ℂ) *
         (minkDot4R eβ (Function.update x μ t) : ℂ)) *
        ((minkDot4R (Function.update x μ t) (Function.update x μ t) : ℂ) ^ 2)⁻¹) := by
    ext t
    rw [wightmanVec11_closed (Function.update x μ t) eα eβ]
    simp [div_eq_mul_inv]
  rw [hfn]
  have h1 := (hasDerivAt_sInv x hx μ).const_mul (minkDot4R eα eβ : ℂ)
  have heα : HasDerivAt (fun t : ℝ => (minkDot4R eα (Function.update x μ t) : ℂ))
      ((etaMink4 α : ℂ) * (if α = μ then (1 : ℂ) else 0)) (x μ) := by
    have hlin : (fun t : ℝ => (minkDot4R eα (Function.update x μ t) : ℂ)) =
        (fun t : ℝ => (minkDot4R eα x : ℂ) + (etaMink4 μ : ℂ) * (eα μ : ℂ) * ((t - x μ : ℝ) : ℂ)) := by
      ext t; rw [minkDot4R_update_linear]; push_cast; ring
    rw [hlin]
    have hd := ((hasDerivAt_ofReal_comp ((hasDerivAt_id (x μ)).sub_const (x μ))).const_mul
      ((etaMink4 μ : ℂ) * (eα μ : ℂ))).const_add (minkDot4R eα x : ℂ)
    refine hd.congr_deriv ?_
    dsimp [eα]
    by_cases hαμ : α = μ
    · subst hαμ; simp
    · simp [hαμ, Ne.symm hαμ]
  have heβ : HasDerivAt (fun t : ℝ => (minkDot4R eβ (Function.update x μ t) : ℂ))
      ((etaMink4 β : ℂ) * (if β = μ then (1 : ℂ) else 0)) (x μ) := by
    have hlin : (fun t : ℝ => (minkDot4R eβ (Function.update x μ t) : ℂ)) =
        (fun t : ℝ => (minkDot4R eβ x : ℂ) + (etaMink4 μ : ℂ) * (eβ μ : ℂ) * ((t - x μ : ℝ) : ℂ)) := by
      ext t; rw [minkDot4R_update_linear]; push_cast; ring
    rw [hlin]
    have hd := ((hasDerivAt_ofReal_comp ((hasDerivAt_id (x μ)).sub_const (x μ))).const_mul
      ((etaMink4 μ : ℂ) * (eβ μ : ℂ))).const_add (minkDot4R eβ x : ℂ)
    refine hd.congr_deriv ?_
    dsimp [eβ]
    by_cases hβμ : β = μ
    · subst hβμ; simp
    · simp [hβμ, Ne.symm hβμ]
  have h2 := ((heα.mul heβ).mul (hasDerivAt_sInv2 x hx μ))
  have hsum := h1.add h2
  refine hsum.congr_deriv ?_
  simp only [Pi.mul_apply, Function.update_eq_self]
  have hcx : (minkDot4R x x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
  field_simp [hcx]
  ring

private lemma minkDot4R_basis_x (α : Fin 4) (x : Fin 4 → ℝ) :
    minkDot4R (Pi.single α (1 : ℝ)) x = etaMink4 α * x α := by
  fin_cases α <;> simp [minkDot4R, etaMink4]

private lemma minkDot4R_basis_basis (α β : Fin 4) :
    minkDot4R (Pi.single α (1 : ℝ)) (Pi.single β (1 : ℝ)) =
      if α = β then etaMink4 α else 0 := by
  fin_cases α <;> fin_cases β <;> simp [minkDot4R, etaMink4]

private lemma hasDerivAt_sInv3 (x : Fin 4 → ℝ) (hx : minkDot4R x x ≠ 0) (μ : Fin 4) :
    HasDerivAt (fun t : ℝ => ((minkDot4R (Function.update x μ t) (Function.update x μ t) : ℂ) ^ 3)⁻¹)
      (-6 * (etaMink4 μ : ℂ) * (x μ : ℂ) / (minkDot4R x x : ℂ) ^ 4) (x μ) := by
  have hs := (hasDerivAt_minkDot_self x μ (x μ)).pow 3
  have hne : (minkDot4R (Function.update x μ (x μ)) (Function.update x μ (x μ)) : ℂ) ^ 3 ≠ 0 := by
    rw [Function.update_eq_self]; exact pow_ne_zero 3 (Complex.ofReal_ne_zero.mpr hx)
  have hinv := hs.inv hne
  refine hinv.congr_deriv ?_
  simp only [Pi.pow_apply, Function.update_eq_self, Function.update_self]
  have hcx : (minkDot4R x x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
  rw [div_eq_div_iff (pow_ne_zero 2 (pow_ne_zero 3 hcx)) (pow_ne_zero 4 hcx)]
  simp only [Nat.cast_ofNat, Nat.reduceSub]
  ring

private lemma hasDerivAt_coord_C (x : Fin 4 → ℝ) (α μ : Fin 4) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ((Function.update x μ s α : ℝ) : ℂ))
      (if α = μ then (1 : ℂ) else 0) t := by
  by_cases hαμ : α = μ
  · subst hαμ
    have hfn : (fun s : ℝ => ((Function.update x α s α : ℝ) : ℂ)) = fun s : ℝ => (s : ℂ) := by
      ext s; simp [Function.update_self]
    rw [hfn]
    simpa using hasDerivAt_ofReal_comp (hasDerivAt_id t)
  · have hfn : (fun s : ℝ => ((Function.update x μ s α : ℝ) : ℂ)) = fun _ : ℝ => (x α : ℂ) := by
      ext s; simp [Function.update_of_ne hαμ]
    rw [hfn]
    simpa [hαμ] using hasDerivAt_const t (x α : ℂ)

private lemma partialR_w11_formula (y : Fin 4 → ℝ) (hy : minkDot4R y y ≠ 0) (μ α β : Fin 4) :
    let hermSpinor : (Fin 4 → ℝ) → SpinorTensor 1 1 := fun u idx => hermMinkR4 u (idx.1 0) (idx.2 0)
    let W11_fn : (Fin 4 → ℝ) → ℂ := fun z => wightmanVec11 (hermMinkR4 z)
      (hermSpinor (Pi.single α (1 : ℝ))) (hermSpinor (Pi.single β (1 : ℝ)))
    partialR W11_fn μ y =
      -2 * (etaMink4 μ : ℂ) * (minkDot4R (Pi.single α (1 : ℝ)) (Pi.single β (1 : ℝ)) : ℂ) *
        (y μ : ℂ) * ((minkDot4R y y : ℂ) ^ 2)⁻¹ +
      (etaMink4 α : ℂ) * (etaMink4 β : ℂ) *
        (((if α = μ then (1 : ℂ) else 0) * (y β : ℂ) +
          (if β = μ then (1 : ℂ) else 0) * (y α : ℂ)) * ((minkDot4R y y : ℂ) ^ 2)⁻¹ -
          4 * (etaMink4 μ : ℂ) * ((y μ : ℂ) * (y α : ℂ) * (y β : ℂ)) * ((minkDot4R y y : ℂ) ^ 3)⁻¹) := by
  intro hermSpinor W11_fn
  have hd := (hasDerivAt_w11_comp y hy μ α β).deriv
  change partialR W11_fn μ y = _ at hd
  rw [hd, minkDot4R_basis_x α y, minkDot4R_basis_x β y]
  have hcy : (minkDot4R y y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy
  push_cast
  field_simp [hcy]
  ring

private lemma divW11_eq_half_dW0 (x : Fin 4 → ℝ) (hx : minkDot4R x x ≠ 0) (ν : Fin 4) :
    let hermSpinor : (Fin 4 → ℝ) → SpinorTensor 1 1 := fun u idx => hermMinkR4 u (idx.1 0) (idx.2 0)
    let W11_comp : Fin 4 → Fin 4 → (Fin 4 → ℝ) → ℂ := fun a b y =>
      wightmanVec11 (hermMinkR4 y) (hermSpinor (Pi.single a (1 : ℝ))) (hermSpinor (Pi.single b (1 : ℝ)))
    (∑ μ : Fin 4, (etaMink4 μ : ℂ) * partialR (W11_comp μ ν) μ x) =
      (1 / 2 : ℂ) * partialR (fun y => (minkDot4R y y : ℂ)⁻¹) ν x := by
  intro hermSpinor W11_comp
  simp only [Fin.sum_univ_four]
  rw [partialR_w11_formula x hx 0 0 ν, partialR_w11_formula x hx 1 1 ν,
    partialR_w11_formula x hx 2 2 ν, partialR_w11_formula x hx 3 3 ν, partialR_sInv_eq x hx ν]
  have hcx : (minkDot4R x x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
  fin_cases ν <;> simp [etaMink4, minkDot4R_basis_basis] <;>
    · field_simp [hcx]
      simp only [minkDot4R]
      push_cast; ring

private lemma hasDerivAt_partialR_w11_diag (x : Fin 4 → ℝ) (hx : minkDot4R x x ≠ 0) (μ α β : Fin 4) :
    let hermSpinor : (Fin 4 → ℝ) → SpinorTensor 1 1 := fun u idx => hermMinkR4 u (idx.1 0) (idx.2 0)
    let W11_fn : (Fin 4 → ℝ) → ℂ := fun z => wightmanVec11 (hermMinkR4 z)
      (hermSpinor (Pi.single α (1 : ℝ))) (hermSpinor (Pi.single β (1 : ℝ)))
    let cαβ : ℂ := (minkDot4R (Pi.single α (1 : ℝ)) (Pi.single β (1 : ℝ)) : ℂ)
    let δ : Fin 4 → Fin 4 → ℂ := fun a b => if a = b then 1 else 0
    HasDerivAt (fun t : ℝ => partialR W11_fn μ (Function.update x μ t))
      ((-2 * (etaMink4 μ : ℂ) * cαβ / (minkDot4R x x : ℂ) ^ 2 +
        8 * (etaMink4 μ : ℂ) ^ 2 * cαβ * (x μ : ℂ) ^ 2 / (minkDot4R x x : ℂ) ^ 3) +
       (etaMink4 α : ℂ) * (etaMink4 β : ℂ) *
        (2 * δ α μ * δ β μ / (minkDot4R x x : ℂ) ^ 2 -
          (8 * (etaMink4 μ : ℂ) * (x μ : ℂ) * (δ α μ * (x β : ℂ) + δ β μ * (x α : ℂ)) +
            4 * (etaMink4 μ : ℂ) * ((x α : ℂ) * (x β : ℂ))) / (minkDot4R x x : ℂ) ^ 3 +
          24 * (etaMink4 μ : ℂ) ^ 2 * (x μ : ℂ) ^ 2 * (x α : ℂ) * (x β : ℂ) /
            (minkDot4R x x : ℂ) ^ 4)) (x μ) := by
  intro hermSpinor W11_fn cαβ δ
  have hev : (fun t : ℝ => partialR W11_fn μ (Function.update x μ t)) =ᶠ[𝓝 (x μ)]
      (fun t : ℝ =>
        let y := Function.update x μ t;
        -2 * (etaMink4 μ : ℂ) * cαβ * (y μ : ℂ) * ((minkDot4R y y : ℂ) ^ 2)⁻¹ +
        (etaMink4 α : ℂ) * (etaMink4 β : ℂ) *
          ((δ α μ * (y β : ℂ) + δ β μ * (y α : ℂ)) * ((minkDot4R y y : ℂ) ^ 2)⁻¹ -
            4 * (etaMink4 μ : ℂ) * ((y μ : ℂ) * (y α : ℂ) * (y β : ℂ)) * ((minkDot4R y y : ℂ) ^ 3)⁻¹)) := by
    filter_upwards [minkDot4R_ne_zero_eventually x hx μ] with t ht
    exact partialR_w11_formula (Function.update x μ t) ht μ α β
  have hyμ := hasDerivAt_coord_C x μ μ (x μ)
  simp at hyμ
  have hyα := hasDerivAt_coord_C x α μ (x μ)
  have hyβ := hasDerivAt_coord_C x β μ (x μ)
  have hs2 := hasDerivAt_sInv2 x hx μ
  have hs3 := hasDerivAt_sInv3 x hx μ
  have ht1 : HasDerivAt
      (fun t : ℝ => -2 * (etaMink4 μ : ℂ) * cαβ * ((Function.update x μ t μ : ℝ) : ℂ) *
        ((minkDot4R (Function.update x μ t) (Function.update x μ t) : ℂ) ^ 2)⁻¹)
      (-2 * (etaMink4 μ : ℂ) * cαβ / (minkDot4R x x : ℂ) ^ 2 +
        8 * (etaMink4 μ : ℂ) ^ 2 * cαβ * (x μ : ℂ) ^ 2 / (minkDot4R x x : ℂ) ^ 3) (x μ) := by
    have hmul := ((hyμ.const_mul (-2 * (etaMink4 μ : ℂ) * cαβ)).mul hs2)
    have hmul' : HasDerivAt
        (fun t : ℝ => -2 * (etaMink4 μ : ℂ) * cαβ * ((Function.update x μ t μ : ℝ) : ℂ) *
          ((minkDot4R (Function.update x μ t) (Function.update x μ t) : ℂ) ^ 2)⁻¹)
        _ (x μ) :=
      hmul.congr_of_eventuallyEq (EventuallyEq.of_eq (by
        ext t; simp only [Pi.mul_apply, Function.update_self]))
    refine hmul'.congr_deriv ?_
    simp only [Function.update_eq_self]
    have hcx : (minkDot4R x x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
    field_simp [hcx]; ring
  have ht2 : HasDerivAt
      (fun t : ℝ => (δ α μ * ((Function.update x μ t β : ℝ) : ℂ) +
        δ β μ * ((Function.update x μ t α : ℝ) : ℂ)) *
        ((minkDot4R (Function.update x μ t) (Function.update x μ t) : ℂ) ^ 2)⁻¹)
      (2 * δ α μ * δ β μ / (minkDot4R x x : ℂ) ^ 2 -
        4 * (etaMink4 μ : ℂ) * (x μ : ℂ) * (δ α μ * (x β : ℂ) + δ β μ * (x α : ℂ)) /
          (minkDot4R x x : ℂ) ^ 3) (x μ) := by
    have hnum := (hyβ.const_mul (δ α μ)).add (hyα.const_mul (δ β μ))
    have hmul := hnum.mul hs2
    refine hmul.congr_deriv ?_
    dsimp [δ]
    simp only [Function.update_eq_self]
    have hcx : (minkDot4R x x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
    field_simp [hcx]; ring
  have ht3 : HasDerivAt
      (fun t : ℝ => 4 * (etaMink4 μ : ℂ) *
        (((Function.update x μ t μ : ℝ) : ℂ) * ((Function.update x μ t α : ℝ) : ℂ) *
         ((Function.update x μ t β : ℝ) : ℂ)) *
        ((minkDot4R (Function.update x μ t) (Function.update x μ t) : ℂ) ^ 3)⁻¹)
      ((4 * (etaMink4 μ : ℂ) * (x μ : ℂ) * (δ α μ * (x β : ℂ) + δ β μ * (x α : ℂ)) +
          4 * (etaMink4 μ : ℂ) * ((x α : ℂ) * (x β : ℂ))) / (minkDot4R x x : ℂ) ^ 3 -
        24 * (etaMink4 μ : ℂ) ^ 2 * (x μ : ℂ) ^ 2 * (x α : ℂ) * (x β : ℂ) /
          (minkDot4R x x : ℂ) ^ 4) (x μ) := by
    have hprod := (((hyμ.mul hyα).mul hyβ).const_mul (4 * (etaMink4 μ : ℂ))).mul hs3
    have hprod' : HasDerivAt
        (fun t : ℝ => 4 * (etaMink4 μ : ℂ) *
          (((Function.update x μ t μ : ℝ) : ℂ) * ((Function.update x μ t α : ℝ) : ℂ) *
           ((Function.update x μ t β : ℝ) : ℂ)) *
          ((minkDot4R (Function.update x μ t) (Function.update x μ t) : ℂ) ^ 3)⁻¹)
        _ (x μ) :=
      hprod.congr_of_eventuallyEq (EventuallyEq.of_eq (by
        ext t; simp only [Pi.mul_apply, Function.update_self]))
    refine hprod'.congr_deriv ?_
    dsimp [δ]
    simp only [Function.update_eq_self]
    have hcx : (minkDot4R x x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
    field_simp [hcx]; ring
  have hcomb := (ht1.add ((ht2.sub ht3).const_mul ((etaMink4 α : ℂ) * (etaMink4 β : ℂ)))).congr_of_eventuallyEq hev
  refine hcomb.congr_deriv ?_
  have hcx : (minkDot4R x x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
  field_simp [hcx]; ring

/-- **Block 5 (`CRY-511`):** Exact spacelike Minkowski PDEs for `wightmanScalar0`,
`wightmanWeylL`, `wightmanWeylR`, and `wightmanVec11` via Mathlib `HasDerivAt` and `deriv`:
1. Scalar wave equation `□ W_0 = 0`;
2. Massless left/right Weyl equations `∑ μ, eta_μ σ_μ^T ∂_μ W_L = 0` and `∑ μ, eta_μ σ_μ ∂_μ W_R = 0`;
3. Closed-form vector kernel `wightmanVec11(hermMinkC x, u, v) = (u·v)/s + (u·x)(v·x)/s^2`;
4. Conformal-gauge vector divergence identity `∂^μ W_{11, μν} = +(1/2) ∂_ν W_0`, `□ (∂^μ W_{11, μν}) = 0`,
   and Maxwell-type conformal wave identity `□ W_{11, νρ} + 2 ∂_ν (∂^μ W_{11, μρ}) = 0`. -/
theorem wightman_spacelike_pdes (x : Fin 4 → ℝ) (hx : minkDot4R x x ≠ 0) :
    let hermSpinor : (Fin 4 → ℝ) → SpinorTensor 1 1 := fun u idx =>
      hermMinkC (u 0 : ℂ) (u 1 : ℂ) (u 2 : ℂ) (u 3 : ℂ) (idx.1 0) (idx.2 0)
    let eL := fun c : Fin 2 => (fun idx : (Fin 1 → Fin 2) × (Fin 0 → Fin 2) =>
      if idx.1 0 = c then (1 : ℂ) else 0)
    let eR := fun c : Fin 2 => (fun idx : (Fin 0 → Fin 2) × (Fin 1 → Fin 2) =>
      if idx.2 0 = c then (1 : ℂ) else 0)
    let W0_fn : (Fin 4 → ℝ) → ℂ := fun y =>
      wightmanScalar0 (hermMinkC (y 0) (y 1) (y 2) (y 3)) (fun _ => 1) (fun _ => 1)
    let W11_comp : Fin 4 → Fin 4 → (Fin 4 → ℝ) → ℂ := fun α β y =>
      wightmanVec11 (hermMinkC (y 0) (y 1) (y 2) (y 3))
        (hermSpinor (Pi.single α (1 : ℝ))) (hermSpinor (Pi.single β (1 : ℝ)))
    let divW11 : Fin 4 → (Fin 4 → ℝ) → ℂ := fun ν y =>
      ∑ μ : Fin 4, (etaMink4 μ : ℂ) * partialR (W11_comp μ ν) μ y
    ((∀ μ : Fin 4, DifferentiableAt ℝ (fun t => W0_fn (Function.update x μ t)) (x μ) ∧
      DifferentiableAt ℝ (fun t => partialR W0_fn μ (Function.update x μ t)) (x μ)) ∧
      boxR W0_fn x = 0) ∧
    ((∀ μ a b, DifferentiableAt ℝ (fun t =>
        wightmanWeylL (hermMinkC (Function.update x μ t 0) (Function.update x μ t 1)
          (Function.update x μ t 2) (Function.update x μ t 3)) (eL a) (eR b)) (x μ)) ∧
      (∑ μ : Fin 4, (etaMink4 μ : ℂ) • ((pauli4 μ)ᵀ * Matrix.of fun a b =>
        partialR (fun y => wightmanWeylL (hermMinkC (y 0) (y 1) (y 2) (y 3)) (eL a) (eR b)) μ x)) = 0 ∧
      (∑ μ : Fin 4, (etaMink4 μ : ℂ) • (pauli4 μ * Matrix.of fun a b =>
        partialR (fun y => wightmanWeylR (hermMinkC (y 0) (y 1) (y 2) (y 3)) (eR a) (eL b)) μ x)) = 0) ∧
    (∀ u v : Fin 4 → ℝ,
      wightmanVec11 (hermMinkC (x 0) (x 1) (x 2) (x 3)) (hermSpinor u) (hermSpinor v) =
        (minkDot4R u v : ℂ) / (minkDot4R x x : ℂ) +
          ((minkDot4R u x : ℂ) * (minkDot4R v x : ℂ)) / (minkDot4R x x : ℂ) ^ 2) ∧
    (∀ ν ρ : Fin 4,
      divW11 ν x = (1 / 2 : ℂ) * partialR W0_fn ν x ∧
      boxR (divW11 ν) x = 0 ∧
      boxR (W11_comp ν ρ) x + 2 * partialR (divW11 ρ) ν x = 0) := by
  intro hermSpinor eL eR W0_fn W11_comp divW11
  have hcx : (minkDot4R x x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
  have hW0_eq : ∀ y : Fin 4 → ℝ, W0_fn y = (minkDot4R y y : ℂ)⁻¹ := by
    intro y; dsimp [W0_fn]; unfold wightmanScalar0
    change (1 * 1) / -(hermMinkR4 y).det = _
    rw [neg_det_hermMinkR4, one_mul, one_div]
  have hW0_fun : W0_fn = fun y => (minkDot4R y y : ℂ)⁻¹ := funext hW0_eq
  have hBox0 : boxR (fun y => (minkDot4R y y : ℂ)⁻¹) x = 0 := by
    unfold boxR
    have hd2' : ∀ μ : Fin 4,
        partialR (partialR (fun y => (minkDot4R y y : ℂ)⁻¹) μ) μ x =
          (-2 * (etaMink4 μ : ℂ) * (minkDot4R x x : ℂ) +
            8 * (etaMink4 μ : ℂ) ^ 2 * (x μ : ℂ) ^ 2) / (minkDot4R x x : ℂ) ^ 3 := fun μ => by
      change deriv (fun t => partialR (fun y => (minkDot4R y y : ℂ)⁻¹) μ (Function.update x μ t)) (x μ) = _
      rw [(hasDerivAt_partialR_sInv x hx μ μ).deriv]
      simp; ring
    simp_rw [hd2']
    simp [Fin.sum_univ_four, etaMink4]
    simp only [minkDot4R] at hcx ⊢
    push_cast at hcx ⊢
    field_simp [hcx]; ring
  have hW0_part : (∀ μ : Fin 4, DifferentiableAt ℝ (fun t => W0_fn (Function.update x μ t)) (x μ) ∧
      DifferentiableAt ℝ (fun t => partialR W0_fn μ (Function.update x μ t)) (x μ)) ∧
      boxR W0_fn x = 0 := by
    rw [hW0_fun]
    refine ⟨fun μ => ⟨(hasDerivAt_sInv x hx μ).differentiableAt,
      (hasDerivAt_partialR_sInv x hx μ μ).differentiableAt⟩, hBox0⟩
  have hWeylL_diff : ∀ μ a b, DifferentiableAt ℝ (fun t =>
      wightmanWeylL (hermMinkC (Function.update x μ t 0) (Function.update x μ t 1)
        (Function.update x μ t 2) (Function.update x μ t 3)) (eL a) (eR b)) (x μ) :=
    fun μ a b => (hasDerivAt_weylL_entry x hx μ a b).differentiableAt
  have hWeylL_pde : (∑ μ : Fin 4, (etaMink4 μ : ℂ) • ((pauli4 μ)ᵀ * Matrix.of fun a b =>
      partialR (fun y => wightmanWeylL (hermMinkC (y 0) (y 1) (y 2) (y 3)) (eL a) (eR b)) μ x)) = 0 := by
    have hentry : ∀ μ a b,
        partialR (fun y => wightmanWeylL (hermMinkC (y 0) (y 1) (y 2) (y 3)) (eL a) (eR b)) μ x =
          (sl2cEps2ᵀ * pauli4 μ * sl2cEps2) a b / (minkDot4R x x : ℂ) ^ 2 -
            4 * (etaMink4 μ : ℂ) * (x μ : ℂ) * (sl2cEps2ᵀ * hermMinkR4 x * sl2cEps2) a b /
              (minkDot4R x x : ℂ) ^ 3 := fun μ a b =>
      (hasDerivAt_weylL_entry x hx μ a b).deriv
    have hmat : ∀ μ : Fin 4,
        (Matrix.of fun a b =>
          partialR (fun y => wightmanWeylL (hermMinkC (y 0) (y 1) (y 2) (y 3)) (eL a) (eR b)) μ x) =
          ((minkDot4R x x : ℂ) ^ 2)⁻¹ • (sl2cEps2ᵀ * pauli4 μ * sl2cEps2) -
          (4 * (etaMink4 μ : ℂ) * (x μ : ℂ) * ((minkDot4R x x : ℂ) ^ 3)⁻¹) •
            (sl2cEps2ᵀ * hermMinkR4 x * sl2cEps2) := by
      intro μ; ext a b
      simp only [Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      rw [hentry μ a b]; simp only [div_eq_mul_inv]; ring
    simp_rw [hmat, Matrix.mul_sub, Matrix.mul_smul, smul_sub, smul_smul, Finset.sum_sub_distrib]
    have hsum1 : (∑ μ : Fin 4, ((etaMink4 μ : ℂ) * ((minkDot4R x x : ℂ) ^ 2)⁻¹) •
        ((pauli4 μ)ᵀ * (sl2cEps2ᵀ * pauli4 μ * sl2cEps2))) =
        (-4 * ((minkDot4R x x : ℂ) ^ 2)⁻¹) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      have hpull : (∑ μ : Fin 4, ((etaMink4 μ : ℂ) * ((minkDot4R x x : ℂ) ^ 2)⁻¹) •
          ((pauli4 μ)ᵀ * (sl2cEps2ᵀ * pauli4 μ * sl2cEps2))) =
          ((minkDot4R x x : ℂ) ^ 2)⁻¹ • ∑ μ : Fin 4, (etaMink4 μ : ℂ) •
            ((pauli4 μ)ᵀ * (sl2cEps2ᵀ * pauli4 μ * sl2cEps2)) := by
        rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun μ _ => by rw [smul_smul, mul_comm]
      rw [hpull, pauli_weylL_sum_id, smul_smul]; congr 1; ring
    have hsum2 : (∑ μ : Fin 4, ((etaMink4 μ : ℂ) * (4 * (etaMink4 μ : ℂ) * (x μ : ℂ) *
        ((minkDot4R x x : ℂ) ^ 3)⁻¹)) • ((pauli4 μ)ᵀ * (sl2cEps2ᵀ * hermMinkR4 x * sl2cEps2))) =
        (-4 * ((minkDot4R x x : ℂ) ^ 2)⁻¹) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      have hherm : (∑ μ : Fin 4, ((etaMink4 μ : ℂ) ^ 2 * (x μ : ℂ)) • (pauli4 μ)ᵀ) =
          (hermMinkR4 x)ᵀ := by
        ext a b
        fin_cases a <;> fin_cases b <;>
          simp [Fin.sum_univ_four, etaMink4, pauli4, hermMinkR4, hermMinkC] <;> ring
      have hpull : (∑ μ : Fin 4, ((etaMink4 μ : ℂ) * (4 * (etaMink4 μ : ℂ) * (x μ : ℂ) *
          ((minkDot4R x x : ℂ) ^ 3)⁻¹)) • ((pauli4 μ)ᵀ * (sl2cEps2ᵀ * hermMinkR4 x * sl2cEps2))) =
          (4 * ((minkDot4R x x : ℂ) ^ 3)⁻¹) •
            ((∑ μ : Fin 4, ((etaMink4 μ : ℂ) ^ 2 * (x μ : ℂ)) • (pauli4 μ)ᵀ) *
              (sl2cEps2ᵀ * hermMinkR4 x * sl2cEps2)) := by
        rw [Finset.sum_mul, Finset.smul_sum]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [Matrix.smul_mul, smul_smul]; congr 1; ring
      rw [hpull, hherm, pauli_weylL_x_id, smul_smul]
      congr 1
      field_simp [hcx]
    rw [hsum1, hsum2, sub_self]
  have hWeylR_pde : (∑ μ : Fin 4, (etaMink4 μ : ℂ) • (pauli4 μ * Matrix.of fun a b =>
      partialR (fun y => wightmanWeylR (hermMinkC (y 0) (y 1) (y 2) (y 3)) (eR a) (eL b)) μ x)) = 0 := by
    have hentry : ∀ μ a b,
        partialR (fun y => wightmanWeylR (hermMinkC (y 0) (y 1) (y 2) (y 3)) (eR a) (eL b)) μ x =
          (sl2cEps2ᵀ * (pauli4 μ)ᵀ * sl2cEps2) a b / (minkDot4R x x : ℂ) ^ 2 -
            4 * (etaMink4 μ : ℂ) * (x μ : ℂ) * (sl2cEps2ᵀ * (hermMinkR4 x)ᵀ * sl2cEps2) a b /
              (minkDot4R x x : ℂ) ^ 3 := fun μ a b =>
      (hasDerivAt_weylR_entry x hx μ a b).deriv
    have hmat : ∀ μ : Fin 4,
        (Matrix.of fun a b =>
          partialR (fun y => wightmanWeylR (hermMinkC (y 0) (y 1) (y 2) (y 3)) (eR a) (eL b)) μ x) =
          ((minkDot4R x x : ℂ) ^ 2)⁻¹ • (sl2cEps2ᵀ * (pauli4 μ)ᵀ * sl2cEps2) -
          (4 * (etaMink4 μ : ℂ) * (x μ : ℂ) * ((minkDot4R x x : ℂ) ^ 3)⁻¹) •
            (sl2cEps2ᵀ * (hermMinkR4 x)ᵀ * sl2cEps2) := by
      intro μ; ext a b
      simp only [Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      rw [hentry μ a b]; simp only [div_eq_mul_inv]; ring
    simp_rw [hmat, Matrix.mul_sub, Matrix.mul_smul, smul_sub, smul_smul, Finset.sum_sub_distrib]
    have hsum1 : (∑ μ : Fin 4, ((etaMink4 μ : ℂ) * ((minkDot4R x x : ℂ) ^ 2)⁻¹) •
        (pauli4 μ * (sl2cEps2ᵀ * (pauli4 μ)ᵀ * sl2cEps2))) =
        (-4 * ((minkDot4R x x : ℂ) ^ 2)⁻¹) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      have hpull : (∑ μ : Fin 4, ((etaMink4 μ : ℂ) * ((minkDot4R x x : ℂ) ^ 2)⁻¹) •
          (pauli4 μ * (sl2cEps2ᵀ * (pauli4 μ)ᵀ * sl2cEps2))) =
          ((minkDot4R x x : ℂ) ^ 2)⁻¹ • ∑ μ : Fin 4, (etaMink4 μ : ℂ) •
            (pauli4 μ * (sl2cEps2ᵀ * (pauli4 μ)ᵀ * sl2cEps2)) := by
        rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun μ _ => by rw [smul_smul, mul_comm]
      rw [hpull, pauli_weylR_sum_id, smul_smul]; congr 1; ring
    have hsum2 : (∑ μ : Fin 4, ((etaMink4 μ : ℂ) * (4 * (etaMink4 μ : ℂ) * (x μ : ℂ) *
        ((minkDot4R x x : ℂ) ^ 3)⁻¹)) • (pauli4 μ * (sl2cEps2ᵀ * (hermMinkR4 x)ᵀ * sl2cEps2))) =
        (-4 * ((minkDot4R x x : ℂ) ^ 2)⁻¹) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      have hherm : (∑ μ : Fin 4, ((etaMink4 μ : ℂ) ^ 2 * (x μ : ℂ)) • pauli4 μ) =
          hermMinkR4 x := by
        ext a b
        fin_cases a <;> fin_cases b <;>
          simp [Fin.sum_univ_four, etaMink4, pauli4, hermMinkR4, hermMinkC] <;> ring
      have hpull : (∑ μ : Fin 4, ((etaMink4 μ : ℂ) * (4 * (etaMink4 μ : ℂ) * (x μ : ℂ) *
          ((minkDot4R x x : ℂ) ^ 3)⁻¹)) • (pauli4 μ * (sl2cEps2ᵀ * (hermMinkR4 x)ᵀ * sl2cEps2))) =
          (4 * ((minkDot4R x x : ℂ) ^ 3)⁻¹) •
            ((∑ μ : Fin 4, ((etaMink4 μ : ℂ) ^ 2 * (x μ : ℂ)) • pauli4 μ) *
              (sl2cEps2ᵀ * (hermMinkR4 x)ᵀ * sl2cEps2)) := by
        rw [Finset.sum_mul, Finset.smul_sum]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [Matrix.smul_mul, smul_smul]; congr 1; ring
      rw [hpull, hherm, pauli_weylR_x_id, smul_smul]
      congr 1
      field_simp [hcx]
    rw [hsum1, hsum2, sub_self]
  have hvec_closed : ∀ u v : Fin 4 → ℝ,
      wightmanVec11 (hermMinkC (x 0) (x 1) (x 2) (x 3)) (hermSpinor u) (hermSpinor v) =
        (minkDot4R u v : ℂ) / (minkDot4R x x : ℂ) +
          ((minkDot4R u x : ℂ) * (minkDot4R v x : ℂ)) / (minkDot4R x x : ℂ) ^ 2 :=
    fun u v => wightmanVec11_closed x u v
  refine ⟨hW0_part, ⟨hWeylL_diff, hWeylL_pde, hWeylR_pde⟩, hvec_closed, ?_⟩
  intro ν ρ
  have hdiv_eq : divW11 ν x = (1 / 2 : ℂ) * partialR W0_fn ν x := by
    rw [hW0_fun]
    exact divW11_eq_half_dW0 x hx ν
  have hdiv_part_gen : ∀ (y : Fin 4 → ℝ) (hy : minkDot4R y y ≠ 0) (a μ : Fin 4),
      partialR (divW11 a) μ y =
        (-(etaMink4 a : ℂ) * (if a = μ then (1 : ℂ) else 0) * (minkDot4R y y : ℂ) +
          4 * (etaMink4 a : ℂ) * (etaMink4 μ : ℂ) * (y a : ℂ) * (y μ : ℂ)) /
          (minkDot4R y y : ℂ) ^ 3 := by
    intro y hy a μ
    have hev_y : (fun t : ℝ => divW11 a (Function.update y μ t)) =ᶠ[𝓝 (y μ)]
        (fun t : ℝ => (1 / 2 : ℂ) * partialR (fun z => (minkDot4R z z : ℂ)⁻¹) a (Function.update y μ t)) := by
      filter_upwards [minkDot4R_ne_zero_eventually y hy μ] with t ht
      exact divW11_eq_half_dW0 (Function.update y μ t) ht a
    have hd := ((hasDerivAt_partialR_sInv y hy μ a).const_mul (1 / 2 : ℂ)).congr_of_eventuallyEq hev_y
    change partialR (divW11 a) μ y = _
    rw [partialR, hd.deriv]
    have hcy : (minkDot4R y y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy
    field_simp [hcy]; ring
  have hbox_div : boxR (divW11 ν) x = 0 := by
    have h2 : ∀ μ : Fin 4,
        partialR (partialR (divW11 ν) μ) μ x =
          (4 * (etaMink4 ν : ℂ) * (etaMink4 μ : ℂ) *
            ((if ν = μ then (1 : ℂ) else 0) * (x μ : ℂ) + (x ν : ℂ)) * (minkDot4R x x : ℂ) +
           4 * (etaMink4 ν : ℂ) * (etaMink4 μ : ℂ) * (if ν = μ then (1 : ℂ) else 0) * (x μ : ℂ) *
            (minkDot4R x x : ℂ) -
           24 * (etaMink4 ν : ℂ) * (etaMink4 μ : ℂ) ^ 2 * (x μ : ℂ) ^ 2 * (x ν : ℂ)) /
            (minkDot4R x x : ℂ) ^ 4 := by
      intro μ
      have hev : (fun t : ℝ => partialR (divW11 ν) μ (Function.update x μ t)) =ᶠ[𝓝 (x μ)]
          (fun t : ℝ =>
            let y := Function.update x μ t;
            (-(etaMink4 ν : ℂ) * (if ν = μ then (1 : ℂ) else 0)) * ((minkDot4R y y : ℂ) ^ 2)⁻¹ +
            4 * (etaMink4 ν : ℂ) * (etaMink4 μ : ℂ) * ((y ν : ℂ) * (y μ : ℂ)) *
              ((minkDot4R y y : ℂ) ^ 3)⁻¹) := by
        filter_upwards [minkDot4R_ne_zero_eventually x hx μ] with t ht
        rw [hdiv_part_gen (Function.update x μ t) ht ν μ]
        have hct : (minkDot4R (Function.update x μ t) (Function.update x μ t) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr ht
        field_simp [hct]
      have hyμ := hasDerivAt_coord_C x μ μ (x μ)
      simp at hyμ
      have hyν := hasDerivAt_coord_C x ν μ (x μ)
      have ht1 := (hasDerivAt_sInv2 x hx μ).const_mul (-(etaMink4 ν : ℂ) * (if ν = μ then (1 : ℂ) else 0))
      have ht2 := ((hyν.mul hyμ).const_mul (4 * (etaMink4 ν : ℂ) * (etaMink4 μ : ℂ))).mul
        (hasDerivAt_sInv3 x hx μ)
      have hev' : (fun t : ℝ => partialR (divW11 ν) μ (Function.update x μ t)) =ᶠ[𝓝 (x μ)]
          ((fun t : ℝ =>
              (-(etaMink4 ν : ℂ) * (if ν = μ then (1 : ℂ) else 0)) *
                ((minkDot4R (Function.update x μ t) (Function.update x μ t) : ℂ) ^ 2)⁻¹) +
            (fun y : ℝ => 4 * (etaMink4 ν : ℂ) * (etaMink4 μ : ℂ) *
              (((fun s : ℝ => ((Function.update x μ s ν : ℝ) : ℂ)) * (fun s : ℝ => (s : ℂ))) y)) *
              (fun t : ℝ => ((minkDot4R (Function.update x μ t) (Function.update x μ t) : ℂ) ^ 3)⁻¹)) :=
        hev.trans (EventuallyEq.of_eq (by
          ext t; dsimp; simp only [Function.update_self]))
      have hd := (ht1.add ht2).congr_of_eventuallyEq hev'
      change partialR (partialR (divW11 ν) μ) μ x = _
      rw [partialR, hd.deriv]
      simp only [Pi.mul_apply, Function.update_eq_self]
      field_simp [hcx]; ring
    unfold boxR
    simp_rw [h2]
    simp only [Fin.sum_univ_four]
    fin_cases ν <;> simp [etaMink4] <;>
      · field_simp [hcx]
        simp only [minkDot4R]
        push_cast; ring
  have hwave11 : boxR (W11_comp ν ρ) x + 2 * partialR (divW11 ρ) ν x = 0 := by
    have hw2 : ∀ μ : Fin 4,
        partialR (partialR (W11_comp ν ρ) μ) μ x =
          ((-2 * (etaMink4 μ : ℂ) * (minkDot4R (Pi.single ν (1 : ℝ)) (Pi.single ρ (1 : ℝ)) : ℂ) /
              (minkDot4R x x : ℂ) ^ 2 +
            8 * (etaMink4 μ : ℂ) ^ 2 * (minkDot4R (Pi.single ν (1 : ℝ)) (Pi.single ρ (1 : ℝ)) : ℂ) *
              (x μ : ℂ) ^ 2 / (minkDot4R x x : ℂ) ^ 3) +
           (etaMink4 ν : ℂ) * (etaMink4 ρ : ℂ) *
            (2 * (if ν = μ then (1 : ℂ) else 0) * (if ρ = μ then (1 : ℂ) else 0) / (minkDot4R x x : ℂ) ^ 2 -
              (8 * (etaMink4 μ : ℂ) * (x μ : ℂ) * ((if ν = μ then (1 : ℂ) else 0) * (x ρ : ℂ) +
                (if ρ = μ then (1 : ℂ) else 0) * (x ν : ℂ)) +
                4 * (etaMink4 μ : ℂ) * ((x ν : ℂ) * (x ρ : ℂ))) / (minkDot4R x x : ℂ) ^ 3 +
              24 * (etaMink4 μ : ℂ) ^ 2 * (x μ : ℂ) ^ 2 * (x ν : ℂ) * (x ρ : ℂ) /
                (minkDot4R x x : ℂ) ^ 4)) := fun μ =>
      (hasDerivAt_partialR_w11_diag x hx μ ν ρ).deriv
    unfold boxR
    simp_rw [hw2, hdiv_part_gen x hx ρ ν]
    simp only [Fin.sum_univ_four]
    fin_cases ν <;> fin_cases ρ <;> simp [etaMink4, minkDot4R_basis_basis] <;>
      · field_simp [hcx]
        simp only [minkDot4R]
        push_cast; ring
  exact ⟨hdiv_eq, hbox_div, hwave11⟩


/-! ## §6 (`CRY-517`): Lie-Algebra Bracket Closure & Isomorphisms `sl(2, C) ≃ₗ⁅ℝ⁆ so(1, 3)` and `su(2) ≃ₗ⁅ℝ⁆ so(3)` -/

open Reached.DeepPutInReductionsAndE1SpinSelection

section Block6Lie

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Spatial rotation Lie algebra `so(d) = {A in M_d(R) | A^T = -A}` as a `LieSubalgebra ℝ`. (`reading/established`) -/
def soLieSubalgebra (d : ℕ) : LieSubalgebra ℝ (Matrix (Fin d) (Fin d) ℝ) where
  toSubmodule := soMat d
  lie_mem' {A B} hA hB := by
    change (A * B - B * A)ᵀ = -(A * B - B * A)
    have hAT : Aᵀ = -A := hA
    have hBT : Bᵀ = -B := hB
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, hAT, hBT]
    simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    abel

/-- Lorentz Lie algebra `so(1, d) = {X | X^T eta + eta X = 0}` as a `LieSubalgebra ℝ`. (`reading/established`) -/
def soLorentzLieSubalgebra (d : ℕ) : LieSubalgebra ℝ (Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) where
  toSubmodule := soLorentzMat d
  lie_mem' {X Y} hX hY := by
    let η := etaD (d + 1)
    have hXT : Xᵀ * η = -(η * X) := eq_neg_of_add_eq_zero_left hX
    have hYT : Yᵀ * η = -(η * Y) := eq_neg_of_add_eq_zero_left hY
    change (X * Y - Y * X)ᵀ * η + η * (X * Y - Y * X) = 0
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_assoc, Matrix.mul_assoc, hXT, hYT, Matrix.mul_neg, Matrix.mul_neg,
      ← Matrix.mul_assoc Yᵀ η X, ← Matrix.mul_assoc Xᵀ η Y, hYT, hXT]
    simp only [Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
    abel

/-- Real Lie algebra `su(2) = {A in M_2(C) | Aᴴ = -A ∧ Tr A = 0}` as a `LieSubalgebra ℝ`. (`reading/established`) -/
def su2LieSubalgebra : LieSubalgebra ℝ (Matrix (Fin 2) (Fin 2) ℂ) where
  toSubmodule := su2Mat
  lie_mem' {A B} hA hB := by
    refine ⟨?_, ?_⟩
    · change (A * B - B * A)ᴴ = -(A * B - B * A)
      have hAH : Aᴴ = -A := hA.1
      have hBH : Bᴴ = -B := hB.1
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hAH, hBH]
      simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg]
      abel
    · change Matrix.trace (A * B - B * A) = 0
      rw [Matrix.trace_sub, Matrix.trace_mul_comm A B, sub_self]

/-- Real Lie algebra `sl(2, C) = {A in M_2(C) | Tr A = 0}` as a `LieSubalgebra ℝ`. (`reading/established`) -/
def sl2CLieSubalgebra : LieSubalgebra ℝ (Matrix (Fin 2) (Fin 2) ℂ) where
  toSubmodule := sl2CMat
  lie_mem' {A B} _ _ := by
    change Matrix.trace (A * B - B * A) = 0
    rw [Matrix.trace_sub, Matrix.trace_mul_comm A B, sub_self]

private noncomputable def invHermR (H : Matrix (Fin 2) (Fin 2) ℂ) : Fin 4 → ℝ :=
  ![((H 0 0 + H 1 1) / 2).re,
    ((H 0 1 + H 1 0) / 2).re,
    ((H 0 1 - H 1 0) * Complex.I / 2).re,
    ((H 0 0 - H 1 1) / 2).re]

private lemma invHermR_hermMinkR4 (v : Fin 4 → ℝ) :
    invHermR (hermMinkR4 v) = v := by
  ext i
  fin_cases i <;> simp [invHermR, hermMinkR4, hermMinkC]

private lemma hermMinkR4_invHermR {H : Matrix (Fin 2) (Fin 2) ℂ} (hH : Hᴴ = H) :
    hermMinkR4 (invHermR H) = H := by
  have h00im : (H 0 0).im = 0 := by
    have h := congrArg Complex.im (congrFun (congrFun hH 0) 0)
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at h
    linarith
  have h11im : (H 1 1).im = 0 := by
    have h := congrArg Complex.im (congrFun (congrFun hH 1) 1)
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at h
    linarith
  have h01_re : (H 0 1).re = (H 1 0).re := by
    have h := congrArg Complex.re (congrFun (congrFun hH 1) 0)
    simpa [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_re] using h
  have h01_im : (H 0 1).im = -(H 1 0).im := by
    have h := congrArg Complex.im (congrFun (congrFun hH 1) 0)
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at h
    linarith
  ext i j
  fin_cases i <;> fin_cases j
  · apply Complex.ext
    · simp [hermMinkR4, hermMinkC, invHermR]; ring
    · simp [hermMinkR4, hermMinkC, h00im]
  · apply Complex.ext
    · simp [hermMinkR4, hermMinkC, invHermR, h01_re]
    · simp [hermMinkR4, hermMinkC, invHermR, h01_im]
  · apply Complex.ext
    · simp [hermMinkR4, hermMinkC, invHermR, h01_re]
    · simp [hermMinkR4, hermMinkC, invHermR, h01_im]
  · apply Complex.ext
    · simp [hermMinkR4, hermMinkC, invHermR]; ring
    · simp [hermMinkR4, hermMinkC, h11im]

private lemma spinor_inf_herm (A : Matrix (Fin 2) (Fin 2) ℂ) (v : Fin 4 → ℝ) :
    (A * hermMinkR4 v + hermMinkR4 v * Aᴴ)ᴴ = A * hermMinkR4 v + hermMinkR4 v * Aᴴ := by
  have hXH : (hermMinkR4 v)ᴴ = hermMinkR4 v := by
    ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [hermMinkR4, hermMinkC, Matrix.conjTranspose_apply]
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hXH, add_comm]

/-- `4 x 4` real matrix of the infinitesimal `sl(2, C)` action `X ↦ A * X + X * Aᴴ` on
`hermMink` Minkowski coordinates. (`reading/established`) -/
noncomputable def sl2CActionMat (A : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => invHermR (A * hermMinkR4 (Pi.single j (1 : ℝ)) +
    hermMinkR4 (Pi.single j (1 : ℝ)) * Aᴴ) i

private lemma sl2CActionMat_mulVec (A : Matrix (Fin 2) (Fin 2) ℂ) (v : Fin 4 → ℝ) :
    hermMinkR4 (sl2CActionMat A *ᵥ v) = A * hermMinkR4 v + hermMinkR4 v * Aᴴ := by
  have hlin : sl2CActionMat A *ᵥ v =
      invHermR (A * hermMinkR4 v + hermMinkR4 v * Aᴴ) := by
    have hv : v = ∑ j : Fin 4, v j • (Pi.single j (1 : ℝ) : Fin 4 → ℝ) := by
      ext i
      rw [Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [hj.symm]
      · simp
    have hH_decomp : hermMinkR4 v = ∑ j : Fin 4, (v j : ℂ) • hermMinkR4 (Pi.single j (1 : ℝ)) := by
      conv_lhs => rw [hv]
      ext a b
      fin_cases a <;> fin_cases b <;>
        simp [hermMinkR4, hermMinkC, Fin.sum_univ_four] <;> ring
    have hInv_add : ∀ H₁ H₂ : Matrix (Fin 2) (Fin 2) ℂ, invHermR (H₁ + H₂) = invHermR H₁ + invHermR H₂ := by
      intro H₁ H₂; ext i; fin_cases i <;> simp [invHermR] <;> ring
    have hInv_smul : ∀ (c : ℝ) (H : Matrix (Fin 2) (Fin 2) ℂ),
        invHermR ((c : ℂ) • H) = c • invHermR H := by
      intro c H; ext i; fin_cases i <;>
        simp [invHermR] <;> ring
    have hAct_sum : A * hermMinkR4 v + hermMinkR4 v * Aᴴ =
        ∑ j : Fin 4, (v j : ℂ) • (A * hermMinkR4 (Pi.single j (1 : ℝ)) +
          hermMinkR4 (Pi.single j (1 : ℝ)) * Aᴴ) := by
      rw [hH_decomp, Matrix.mul_sum, Matrix.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add]
    rw [hAct_sum]
    have hInv_sum : ∀ (s : Finset (Fin 4)) (g : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ),
        invHermR (∑ j ∈ s, g j) = ∑ j ∈ s, invHermR (g j) := by
      intro s g
      induction s using Finset.induction_on with
      | empty => ext i; fin_cases i <;> simp [invHermR]
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hInv_add, ih]
    rw [hInv_sum]
    ext i
    simp only [Matrix.mulVec, dotProduct, sl2CActionMat, Matrix.of_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hInv_smul]
    simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_comm _ _
  rw [hlin, hermMinkR4_invHermR (spinor_inf_herm A v)]

private lemma sl2CActionMat_explicit (A : Matrix (Fin 2) (Fin 2) ℂ) (hTr : Matrix.trace A = 0) :
    sl2CActionMat A =
      !![0, (A 0 1).re + (A 1 0).re, (A 1 0).im - (A 0 1).im, 2 * (A 0 0).re;
         (A 0 1).re + (A 1 0).re, 0, 2 * (A 0 0).im, (A 1 0).re - (A 0 1).re;
         (A 1 0).im - (A 0 1).im, -(2 * (A 0 0).im), 0, (A 0 1).im + (A 1 0).im;
         2 * (A 0 0).re, (A 0 1).re - (A 1 0).re, -((A 0 1).im + (A 1 0).im), 0] := by
  have h11 : A 1 1 = -A 0 0 := by
    have htr' : A 0 0 + A 1 1 = 0 := by simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using hTr
    exact eq_neg_of_add_eq_zero_right htr'
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sl2CActionMat, invHermR, hermMinkR4, hermMinkC, Matrix.mul_apply,
      Matrix.vecMul, dotProduct, Fin.sum_univ_two, h11] <;>
    ring

private lemma sl2CActionMat_mem_soLorentz (A : Matrix (Fin 2) (Fin 2) ℂ) (hTr : Matrix.trace A = 0) :
    sl2CActionMat A ∈ soLorentzMat 3 := by
  rw [sl2CActionMat_explicit A hTr]
  change _ᵀ * etaD 4 + etaD 4 * _ = 0
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [etaD, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four]

private lemma sl2CActionMat_add (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    sl2CActionMat (A + B) = sl2CActionMat A + sl2CActionMat B := by
  ext i j
  have hadd : ∀ X Y : Matrix (Fin 2) (Fin 2) ℂ, invHermR (X + Y) = invHermR X + invHermR Y := by
    intro X Y; ext a; fin_cases a <;> simp [invHermR] <;> ring
  simp only [sl2CActionMat, Matrix.of_apply, Matrix.add_apply, Matrix.conjTranspose_add,
    Matrix.add_mul, Matrix.mul_add]
  rw [show A * hermMinkR4 (Pi.single j (1 : ℝ)) + B * hermMinkR4 (Pi.single j (1 : ℝ)) +
      (hermMinkR4 (Pi.single j (1 : ℝ)) * Aᴴ + hermMinkR4 (Pi.single j (1 : ℝ)) * Bᴴ) =
      (A * hermMinkR4 (Pi.single j (1 : ℝ)) + hermMinkR4 (Pi.single j (1 : ℝ)) * Aᴴ) +
      (B * hermMinkR4 (Pi.single j (1 : ℝ)) + hermMinkR4 (Pi.single j (1 : ℝ)) * Bᴴ) by abel,
    hadd]
  rfl

private lemma sl2CActionMat_smul (c : ℝ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    sl2CActionMat (c • A) = c • sl2CActionMat A := by
  ext i j
  have hsm : ∀ (r : ℝ) (X : Matrix (Fin 2) (Fin 2) ℂ), invHermR ((r : ℂ) • X) = r • invHermR X := by
    intro r X; ext a; fin_cases a <;> simp [invHermR] <;> ring
  have hconj : (c • A)ᴴ = (c : ℂ) • Aᴴ := by
    ext a b; simp [Matrix.conjTranspose_apply, Complex.real_smul, Complex.conj_ofReal]
  simp only [sl2CActionMat, Matrix.of_apply, Matrix.smul_apply, hconj]
  change invHermR ((c : ℂ) • A * hermMinkR4 (Pi.single j (1 : ℝ)) +
      hermMinkR4 (Pi.single j (1 : ℝ)) * ((c : ℂ) • Aᴴ)) i = _
  rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_add, hsm]
  rfl

private lemma sl2CActionMat_bracket (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    sl2CActionMat (A * B - B * A) =
      sl2CActionMat A * sl2CActionMat B - sl2CActionMat B * sl2CActionMat A := by
  have hvec : ∀ v : Fin 4 → ℝ,
      (sl2CActionMat (A * B - B * A)) *ᵥ v =
        (sl2CActionMat A * sl2CActionMat B - sl2CActionMat B * sl2CActionMat A) *ᵥ v := by
    intro v
    have hinj : Function.Injective hermMinkR4 := fun u₁ u₂ h => by
      rw [← invHermR_hermMinkR4 u₁, ← invHermR_hermMinkR4 u₂, h]
    have hH_sub : ∀ u₁ u₂ : Fin 4 → ℝ,
        hermMinkR4 (u₁ - u₂) = hermMinkR4 u₁ - hermMinkR4 u₂ := fun u₁ u₂ => by
      ext a b; fin_cases a <;> fin_cases b <;> simp [hermMinkR4, hermMinkC] <;> ring
    apply hinj
    rw [sl2CActionMat_mulVec, Matrix.sub_mulVec, hH_sub, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hAB : hermMinkR4 (sl2CActionMat A *ᵥ (sl2CActionMat B *ᵥ v)) =
        A * (B * hermMinkR4 v + hermMinkR4 v * Bᴴ) +
        (B * hermMinkR4 v + hermMinkR4 v * Bᴴ) * Aᴴ := by
      rw [sl2CActionMat_mulVec, sl2CActionMat_mulVec]
    have hBA : hermMinkR4 (sl2CActionMat B *ᵥ (sl2CActionMat A *ᵥ v)) =
        B * (A * hermMinkR4 v + hermMinkR4 v * Aᴴ) +
        (A * hermMinkR4 v + hermMinkR4 v * Aᴴ) * Bᴴ := by
      rw [sl2CActionMat_mulVec, sl2CActionMat_mulVec]
    rw [hAB, hBA, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
    abel
  ext i j
  have hj := congrFun (hvec (Pi.single j (1 : ℝ))) i
  rw [Matrix.mulVec_single_one, Matrix.mulVec_single_one] at hj
  exact hj

private noncomputable def so13ToSl2CMat (M : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![((M 0 3 / 2 : ℝ) : ℂ) + Complex.I * ((M 1 2 / 2 : ℝ) : ℂ),
     (((M 0 1 + M 3 1) / 2 : ℝ) : ℂ) + Complex.I * (((M 2 3 - M 0 2) / 2 : ℝ) : ℂ);
     (((M 0 1 - M 3 1) / 2 : ℝ) : ℂ) + Complex.I * (((M 2 3 + M 0 2) / 2 : ℝ) : ℂ),
     -(((M 0 3 / 2 : ℝ) : ℂ) + Complex.I * ((M 1 2 / 2 : ℝ) : ℂ))]

/-- Explicit Lie algebra isomorphism `sl(2, C) ≃ₗ⁅ℝ⁆ so(1, 3)` realized via `sl2CActionMat`. (`reading/established`) -/
noncomputable def sl2C_iso_so13 :
    sl2CLieSubalgebra ≃ₗ⁅ℝ⁆ soLorentzLieSubalgebra 3 where
  toFun A := ⟨sl2CActionMat A.1, sl2CActionMat_mem_soLorentz A.1 A.2⟩
  invFun M := ⟨so13ToSl2CMat M.1, by
    change Matrix.trace (so13ToSl2CMat M.1) = 0
    simp [so13ToSl2CMat, Matrix.trace, Matrix.diag, Fin.sum_univ_two]⟩
  map_add' A B := Subtype.ext (sl2CActionMat_add A.1 B.1)
  map_smul' c A := Subtype.ext (sl2CActionMat_smul c A.1)
  map_lie' {A B} := Subtype.ext (sl2CActionMat_bracket A.1 B.1)
  left_inv A := by
    apply Subtype.ext
    have hAtr : Matrix.trace A.1 = 0 := A.2
    have htr : A.1 0 0 + A.1 1 1 = 0 := by
      simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using hAtr
    have h11 : A.1 1 1 = -A.1 0 0 := eq_neg_of_add_eq_zero_right htr
    change so13ToSl2CMat (sl2CActionMat A.1) = A.1
    rw [sl2CActionMat_explicit A.1 hAtr]
    ext i j
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
    · apply Complex.ext <;> simp [so13ToSl2CMat]
    · apply Complex.ext
      · simp [so13ToSl2CMat]
      · simp [so13ToSl2CMat]; ring
    · apply Complex.ext
      · simp [so13ToSl2CMat]
      · simp [so13ToSl2CMat]; ring
    · rw [h11]; apply Complex.ext <;> simp [so13ToSl2CMat]
  right_inv M := by
    apply Subtype.ext
    have hLor : M.1ᵀ * etaD 4 + etaD 4 * M.1 = 0 := M.2
    have hent : ∀ i j : Fin 4, (M.1ᵀ * etaD 4 + etaD 4 * M.1) i j = 0 := fun i j =>
      congrFun (congrFun hLor i) j
    have h00 := hent 0 0; have h11 := hent 1 1; have h22 := hent 2 2; have h33 := hent 3 3
    have h01 := hent 0 1; have h02 := hent 0 2; have h03 := hent 0 3
    have h12 := hent 1 2; have h13 := hent 1 3; have h23 := hent 2 3
    simp only [etaD, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.diagonal_apply] at h00 h11 h22 h33 h01 h02 h03 h12 h13 h23
    simp at h00 h11 h22 h33 h01 h02 h03 h12 h13 h23
    have htr0 : Matrix.trace (so13ToSl2CMat M.1) = 0 := by
      simp [so13ToSl2CMat, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
    change sl2CActionMat (so13ToSl2CMat M.1) = M.1
    rw [sl2CActionMat_explicit (so13ToSl2CMat M.1) htr0]
    simp [so13ToSl2CMat]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> linarith

private noncomputable def so3ToSu2Mat (K : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.I * ((K 0 1 / 2 : ℝ) : ℂ),
     -(((K 0 2 / 2 : ℝ) : ℂ)) + Complex.I * ((K 1 2 / 2 : ℝ) : ℂ);
     ((K 0 2 / 2 : ℝ) : ℂ) + Complex.I * ((K 1 2 / 2 : ℝ) : ℂ),
     -(Complex.I * ((K 0 1 / 2 : ℝ) : ℂ))]

private lemma sl2CActionMat_su2_zero_time {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A ∈ su2Mat) :
    (∀ j : Fin 4, sl2CActionMat A 0 j = 0) ∧ (∀ i : Fin 4, sl2CActionMat A i 0 = 0) := by
  rcases hA with ⟨hAH, hTr⟩
  have h10 : A 1 0 = -star (A 0 1) := by
    have h := congrFun (congrFun hAH 1) 0
    simp only [Matrix.conjTranspose_apply, Matrix.neg_apply] at h
    exact neg_eq_iff_eq_neg.mp h.symm
  have h00 : (A 0 0).re = 0 := by
    have h := congrArg Complex.re (congrFun (congrFun hAH 0) 0)
    simp only [Matrix.conjTranspose_apply, Matrix.neg_apply, Complex.star_def,
      Complex.conj_re, Complex.neg_re] at h
    linarith
  have hre : (A 0 1).re + (A 1 0).re = 0 := by
    have h := congrArg Complex.re h10; simp at h; linarith
  have him : (A 1 0).im - (A 0 1).im = 0 := by
    have h := congrArg Complex.im h10; simp at h; linarith
  rw [sl2CActionMat_explicit A hTr]
  constructor
  · intro j; fin_cases j <;> simp <;> linarith
  · intro i; fin_cases i <;> simp <;> linarith

/-- Explicit Lie algebra isomorphism `su(2) ≃ₗ⁅ℝ⁆ so(3)` obtained by restricting `sl2CActionMat`
to spatial indices `1..3`. (`reading/established`) -/
noncomputable def su2_iso_so3 :
    su2LieSubalgebra ≃ₗ⁅ℝ⁆ soLieSubalgebra 3 where
  toFun A := ⟨Matrix.of fun i j => sl2CActionMat A.1 i.succ j.succ, by
    change (Matrix.of fun i j : Fin 3 => sl2CActionMat A.1 i.succ j.succ)ᵀ =
      -(Matrix.of fun i j : Fin 3 => sl2CActionMat A.1 i.succ j.succ)
    have hLor := sl2CActionMat_mem_soLorentz A.1 A.2.2
    change (sl2CActionMat A.1)ᵀ * etaD 4 + etaD 4 * sl2CActionMat A.1 = 0 at hLor
    ext i j
    have hij := congrFun (congrFun hLor i.succ) j.succ
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, etaD,
      Matrix.diagonal_apply, Fin.sum_univ_four] at hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith⟩
  invFun K := ⟨so3ToSu2Mat K.1, by
    refine ⟨?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
        simp [so3ToSu2Mat, Matrix.conjTranspose_apply]
    · simp [so3ToSu2Mat, Matrix.trace, Matrix.diag, Fin.sum_univ_two]⟩
  map_add' A B := by
    apply Subtype.ext
    ext i j
    simp [sl2CActionMat_add]
  map_smul' c A := by
    apply Subtype.ext
    ext i j
    simp [sl2CActionMat_smul]
  map_lie' {A B} := by
    apply Subtype.ext
    change (Matrix.of fun i j : Fin 3 => sl2CActionMat (A.1 * B.1 - B.1 * A.1) i.succ j.succ) =
      (Matrix.of fun i j : Fin 3 => sl2CActionMat A.1 i.succ j.succ) *
        (Matrix.of fun i j : Fin 3 => sl2CActionMat B.1 i.succ j.succ) -
      (Matrix.of fun i j : Fin 3 => sl2CActionMat B.1 i.succ j.succ) *
        (Matrix.of fun i j : Fin 3 => sl2CActionMat A.1 i.succ j.succ)
    rw [sl2CActionMat_bracket]
    have hA0 := (sl2CActionMat_su2_zero_time A.2).2
    have hB0c := (sl2CActionMat_su2_zero_time B.2).2
    have hsum4 : ∀ f : Fin 4 → ℝ, ∑ k : Fin 4, f k = f 0 + ∑ k : Fin 3, f k.succ :=
      fun _ => Fin.sum_univ_succ _
    ext i j
    simp only [Matrix.of_apply, Matrix.sub_apply, Matrix.mul_apply, hsum4, hA0, hB0c,
      zero_mul, zero_add]
  left_inv A := by
    apply Subtype.ext
    rcases A with ⟨A, hAH, hTr⟩
    have h00re : (A 0 0).re = 0 := by
      have h := congrArg Complex.re (congrFun (congrFun hAH 0) 0)
      simp only [Matrix.conjTranspose_apply, Matrix.neg_apply, Complex.star_def,
        Complex.conj_re, Complex.neg_re] at h
      linarith
    have h11 : A 1 1 = -A 0 0 := by
      have htr' : A 0 0 + A 1 1 = 0 := by simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using hTr
      exact eq_neg_of_add_eq_zero_right htr'
    have h10 : A 1 0 = -star (A 0 1) := by
      have h := congrFun (congrFun hAH 1) 0
      simp only [Matrix.conjTranspose_apply, Matrix.neg_apply] at h
      exact neg_eq_iff_eq_neg.mp h.symm
    change so3ToSu2Mat (Matrix.of fun i j : Fin 3 => sl2CActionMat A i.succ j.succ) = A
    rw [sl2CActionMat_explicit A hTr]
    ext i j
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
    · apply Complex.ext
      · simp [so3ToSu2Mat, h00re]
      · simp [so3ToSu2Mat]
    · rw [h10]
      apply Complex.ext
      · simp [so3ToSu2Mat]; ring
      · simp [so3ToSu2Mat]
    · rw [h10]
      apply Complex.ext
      · simp [so3ToSu2Mat]; ring
      · simp [so3ToSu2Mat]
    · rw [h11]
      apply Complex.ext
      · simp [so3ToSu2Mat, h00re]
      · simp [so3ToSu2Mat]
  right_inv K := by
    apply Subtype.ext
    have hKT : K.1ᵀ = -K.1 := K.2
    have h00 : K.1 0 0 = 0 := by
      have h := congrFun (congrFun hKT 0) 0; simp at h; linarith
    have h11 : K.1 1 1 = 0 := by
      have h := congrFun (congrFun hKT 1) 1; simp at h; linarith
    have h22 : K.1 2 2 = 0 := by
      have h := congrFun (congrFun hKT 2) 2; simp at h; linarith
    have h10 : K.1 1 0 = -K.1 0 1 := by
      have h := congrFun (congrFun hKT 0) 1; simpa using h
    have h20 : K.1 2 0 = -K.1 0 2 := by
      have h := congrFun (congrFun hKT 0) 2; simpa using h
    have h21 : K.1 2 1 = -K.1 1 2 := by
      have h := congrFun (congrFun hKT 1) 2; simpa using h
    have htr0 : Matrix.trace (so3ToSu2Mat K.1) = 0 := by
      simp [so3ToSu2Mat, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
    change (Matrix.of fun i j : Fin 3 => sl2CActionMat (so3ToSu2Mat K.1) i.succ j.succ) = K.1
    rw [sl2CActionMat_explicit (so3ToSu2Mat K.1) htr0]
    simp [so3ToSu2Mat]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> linarith

/-- **Block 6 (`CRY-517`):** Commutator bracket closure for `soMat d`, `soLorentzMat d`,
`su2Mat`, and `sl2CMat`, plus exact bracket-preserving Lie-algebra isomorphisms
`sl(2, C) ≃ₗ⁅ℝ⁆ so(1, 3)` and `su(2) ≃ₗ⁅ℝ⁆ so(3)`. -/
theorem lie_algebras_and_isomorphisms :
    (∀ (d : ℕ) (A B : Matrix (Fin d) (Fin d) ℝ), A ∈ soMat d → B ∈ soMat d →
      A * B - B * A ∈ soMat d) ∧
    (∀ (d : ℕ) (X Y : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ),
      X ∈ soLorentzMat d → Y ∈ soLorentzMat d → X * Y - Y * X ∈ soLorentzMat d) ∧
    (∀ A B : Matrix (Fin 2) (Fin 2) ℂ, A ∈ su2Mat → B ∈ su2Mat → A * B - B * A ∈ su2Mat) ∧
    (∀ A B : Matrix (Fin 2) (Fin 2) ℂ, A ∈ sl2CMat → B ∈ sl2CMat → A * B - B * A ∈ sl2CMat) ∧
    (∀ A B : sl2CLieSubalgebra,
      sl2C_iso_so13 ⁅A, B⁆ = ⁅sl2C_iso_so13 A, sl2C_iso_so13 B⁆) ∧
    (∀ A B : su2LieSubalgebra,
      su2_iso_so3 ⁅A, B⁆ = ⁅su2_iso_so3 A, su2_iso_so3 B⁆) ∧
    (∀ A : sl2CLieSubalgebra, (sl2C_iso_so13 A).1 = sl2CActionMat A.1) :=
  ⟨fun d _ _ hA hB => (soLieSubalgebra d).lie_mem hA hB,
   fun d _ _ hX hY => (soLorentzLieSubalgebra d).lie_mem hX hY,
   fun _ _ hA hB => su2LieSubalgebra.lie_mem hA hB,
   fun _ _ hA hB => sl2CLieSubalgebra.lie_mem hA hB,
   fun A B => sl2C_iso_so13.map_lie A B,
   fun A B => su2_iso_so3.map_lie A B,
   fun _ => rfl⟩

end Block6Lie

/-! ## §7 (`CRY-484`) & §8 (`CRY-478`): Static Spherical Metric `HasDerivAt`, Dust-`Lambda` Inflection, & RN Maxwell PDEs -/

open Reached.BigBangHeatDeathCMBAndArrowOfTime
open Reached.ClassicGRKerrRNBirkhoffAndPlanckLocking

private lemma gSphTD4_radial_hasDerivAt_all
    (f f' f'' : ℝ → ℝ) (r θ : ℝ)
    (hf_der : HasDerivAt f (f' r) r) (hf'_der : HasDerivAt f' (f'' r) r)
    (hf : f r ≠ 0) (hr : r ≠ 0) :
    let ar := f' r / (2 * f r)
    let arr := (f'' r * f r - (f' r) ^ 2) / (2 * (f r) ^ 2)
    (∀ i j : Fin 4, HasDerivAt (fun r' => gSphTD4 (f r') (f r')⁻¹ r' θ i j)
      (dgSphTD4 (f r) (f r)⁻¹ 0 ar 0 (-ar) r θ 1 i j) r) ∧
    (∀ i j : Fin 4, HasDerivAt (fun θ' => gSphTD4 (f r) (f r)⁻¹ r θ' i j)
      (dgSphTD4 (f r) (f r)⁻¹ 0 ar 0 (-ar) r θ 2 i j) θ) ∧
    (∀ lam i j : Fin 4, HasDerivAt
      (fun r' => gammaSphTD4 (f r') (f r')⁻¹ 0 (f' r' / (2 * f r')) 0 (-(f' r' / (2 * f r'))) r' θ lam i j)
      (dgammaSphTD4 (f r) (f r)⁻¹ 0 ar 0 (-ar) 0 0 arr 0 0 (-arr) r θ 1 lam i j) r) ∧
    (Real.sin θ ≠ 0 → ∀ lam i j : Fin 4, HasDerivAt
      (fun θ' => gammaSphTD4 (f r) (f r)⁻¹ 0 ar 0 (-ar) r θ' lam i j)
      (dgammaSphTD4 (f r) (f r)⁻¹ 0 ar 0 (-ar) 0 0 arr 0 0 (-arr) r θ 2 lam i j) θ) := by
  intro ar arr
  have hfinv : HasDerivAt (fun r' => (f r')⁻¹) (-f' r / (f r) ^ 2) r := by
    refine (hf_der.inv hf).congr_deriv ?_; ring
  have har_der : HasDerivAt (fun r' => f' r' / (2 * f r')) arr r := by
    have h2f : HasDerivAt (fun r' => 2 * f r') (2 * f' r) r := hf_der.const_mul 2
    refine (hf'_der.div h2f (mul_ne_zero two_ne_zero hf)).congr_deriv ?_
    dsimp [arr]; field_simp [hf]
  have hr_id : HasDerivAt (fun r' : ℝ => r') 1 r := hasDerivAt_id r
  have hr2 : HasDerivAt (fun r' : ℝ => r' ^ 2) (2 * r) r := by
    simpa using hasDerivAt_pow 2 r
  have hrinv : HasDerivAt (fun r' : ℝ => 1 / r') (-(1 / r ^ 2)) r := by
    have h1 := (hasDerivAt_const r (1 : ℝ)).div hr_id hr
    refine h1.congr_deriv ?_; ring
  have hsin_sq : HasDerivAt (fun θ' => Real.sin θ' ^ 2) (2 * Real.sin θ * Real.cos θ) θ := by
    have h1 := (Real.hasDerivAt_sin θ).pow 2
    refine h1.congr_deriv ?_; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j
    by_cases hij : i = j
    · subst hij
      rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
        simp only [gSphTD4, dgSphTD4, Matrix.diagonal_apply_eq, Matrix.cons_val]
      · exact (hf_der.neg).congr_deriv (by dsimp [ar]; field_simp [hf])
      · exact hfinv.congr_deriv (by dsimp [ar]; field_simp [hf])
      · exact hr2
      · exact (hr2.mul_const (Real.sin θ ^ 2)).congr_deriv (by ring)
    · simp only [gSphTD4, dgSphTD4, Matrix.diagonal_apply_ne _ hij]
      exact hasDerivAt_const r _
  · intro i j
    by_cases hij : i = j
    · subst hij
      rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
        simp only [gSphTD4, dgSphTD4, Matrix.diagonal_apply_eq, Matrix.cons_val]
      · exact hasDerivAt_const θ _
      · exact hasDerivAt_const θ _
      · exact hasDerivAt_const θ _
      · exact (hsin_sq.const_mul (r ^ 2)).congr_deriv (by ring)
    · simp only [gSphTD4, dgSphTD4, Matrix.diagonal_apply_ne _ hij]
      exact hasDerivAt_const θ _
  · intro lam i j
    have h_ar_f2 : HasDerivAt (fun r' => (f' r' / (2 * f r')) * f r' / (f r')⁻¹)
        ((f r / (f r)⁻¹) * (arr + 2 * ar * (ar - (-ar)))) r := by
      have h1 := (har_der.mul hf_der).div hfinv (inv_ne_zero hf)
      refine h1.congr_deriv ?_
      dsimp [ar, arr]
      field_simp [hf]
      ring
    have h_neg_rf : HasDerivAt (fun r' => -r' / (f r')⁻¹)
        ((2 * (-ar) * r - 1) / (f r)⁻¹) r := by
      have h1 := hr_id.neg.div hfinv (inv_ne_zero hf)
      refine h1.congr_deriv ?_
      dsimp [ar]
      field_simp [hf]
      ring
    have h_neg_rsf : HasDerivAt (fun r' => -r' * Real.sin θ ^ 2 / (f r')⁻¹)
        ((2 * (-ar) * r - 1) * Real.sin θ ^ 2 / (f r)⁻¹) r := by
      have h1 := (hr_id.neg.mul_const (Real.sin θ ^ 2)).div hfinv (inv_ne_zero hf)
      refine h1.congr_deriv ?_
      dsimp [ar]
      field_simp [hf]
      ring
    rcases fin4_cases lam with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
      dsimp [gammaSphTD4, dgammaSphTD4] <;>
      simp only [Matrix.of_apply, Matrix.cons_val] <;>
      first
      | exact hasDerivAt_const r _
      | exact har_der
      | exact har_der.neg
      | exact h_ar_f2
      | exact h_neg_rf
      | exact h_neg_rsf
      | exact hrinv
      | exact ((hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq
          (EventuallyEq.of_eq (by ext r'; ring))).congr_deriv (by ring)
  · intro hs lam i j
    have h_cot : HasDerivAt (fun θ' => Real.cos θ' / Real.sin θ') (-(1 / Real.sin θ ^ 2)) θ := by
      have h1 := (Real.hasDerivAt_cos θ).div (Real.hasDerivAt_sin θ) hs
      refine h1.congr_deriv ?_
      have hid := Real.sin_sq_add_cos_sq θ
      field_simp [hs]
      linear_combination -hid
    have h_sc : HasDerivAt (fun θ' => -Real.sin θ' * Real.cos θ')
        (Real.sin θ ^ 2 - Real.cos θ ^ 2) θ := by
      have h1 := ((Real.hasDerivAt_sin θ).neg).mul (Real.hasDerivAt_cos θ)
      refine h1.congr_deriv ?_; simp only [Pi.neg_apply]; ring
    rcases fin4_cases lam with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
      dsimp [gammaSphTD4, dgammaSphTD4] <;>
      simp only [Matrix.of_apply, Matrix.cons_val] <;>
      first
      | exact hasDerivAt_const θ _
      | exact ((hsin_sq.const_mul (-r)).div_const _).congr_deriv (by ring)
      | exact h_sc
      | exact h_cot

/-- **Block 7 (`CRY-484`, Part 1):** Exact all-component `HasDerivAt` matching of `gStaticDS4`
and `gammaSphTD4` against `dgSphTD4` and `dgammaSphTD4` along `r` and `θ`. -/
theorem gStaticDS4_hasDerivAt_all (H_dS r θ : ℝ)
    (hf : f_dS H_dS r ≠ 0) (hr : r ≠ 0) :
    let ar := f_dS' H_dS r / (2 * f_dS H_dS r)
    let arr := (f_dS'' H_dS * f_dS H_dS r - (f_dS' H_dS r) ^ 2) / (2 * (f_dS H_dS r) ^ 2)
    (∀ i j : Fin 4, HasDerivAt (fun r' => gStaticDS4 H_dS r' θ i j)
      (dgSphTD4 (f_dS H_dS r) (f_dS H_dS r)⁻¹ 0 ar 0 (-ar) r θ 1 i j) r) ∧
    (∀ i j : Fin 4, HasDerivAt (fun θ' => gStaticDS4 H_dS r θ' i j)
      (dgSphTD4 (f_dS H_dS r) (f_dS H_dS r)⁻¹ 0 ar 0 (-ar) r θ 2 i j) θ) ∧
    (∀ lam i j : Fin 4, HasDerivAt
      (fun r' => gammaSphTD4 (f_dS H_dS r') (f_dS H_dS r')⁻¹
        0 (f_dS' H_dS r' / (2 * f_dS H_dS r')) 0 (-(f_dS' H_dS r' / (2 * f_dS H_dS r'))) r' θ lam i j)
      (dgammaSphTD4 (f_dS H_dS r) (f_dS H_dS r)⁻¹ 0 ar 0 (-ar)
        0 0 arr 0 0 (-arr) r θ 1 lam i j) r) ∧
    (Real.sin θ ≠ 0 → ∀ lam i j : Fin 4, HasDerivAt
      (fun θ' => gammaSphTD4 (f_dS H_dS r) (f_dS H_dS r)⁻¹ 0 ar 0 (-ar) r θ' lam i j)
      (dgammaSphTD4 (f_dS H_dS r) (f_dS H_dS r)⁻¹ 0 ar 0 (-ar)
        0 0 arr 0 0 (-arr) r θ 2 lam i j) θ) := by
  have hd1 : HasDerivAt (f_dS H_dS) (f_dS' H_dS r) r := by
    have h1 := ((hasDerivAt_pow 2 r).const_mul (H_dS ^ 2)).const_sub 1
    refine h1.congr_deriv ?_; unfold f_dS'; ring
  have hd2 : HasDerivAt (f_dS' H_dS) (f_dS'' H_dS) r := by
    have h1 := ((hasDerivAt_id r).const_mul (2 * H_dS ^ 2)).neg
    refine h1.congr_deriv ?_; unfold f_dS''; ring
  exact gSphTD4_radial_hasDerivAt_all (f_dS H_dS) (f_dS' H_dS) (fun _ => f_dS'' H_dS) r θ hd1 hd2 hf hr

/-- **Block 7 (`CRY-484`, Part 2):** Exact dust-`Lambda` cosmic deceleration-to-acceleration
inflection equivalence `0 < a''(t) ↔ 1 / sqrt 2 < sinh((3/2) H_dS t)` (plus `HasDerivAt` of `a'`). -/
theorem dustLambda_acceleration_transition (c H_dS t : ℝ)
    (hc : 0 < c) (hH : 0 < H_dS) (ht : 0 < t) :
    HasDerivAt (a_dustLambda' c H_dS) (a_dustLambda'' c H_dS t) t ∧
    (0 < a_dustLambda'' c H_dS t ↔ 1 / Real.sqrt 2 < Real.sinh ((3 / 2 : ℝ) * H_dS * t)) ∧
    (a_dustLambda'' c H_dS t = 0 ↔ Real.sinh ((3 / 2 : ℝ) * H_dS * t) = 1 / Real.sqrt 2) ∧
    (a_dustLambda'' c H_dS t < 0 ↔ Real.sinh ((3 / 2 : ℝ) * H_dS * t) < 1 / Real.sqrt 2) := by
  let x : ℝ := (3 / 2 : ℝ) * H_dS * t
  have hx_pos : 0 < x := by positivity
  have hs_pos : 0 < Real.sinh x := Real.sinh_pos_iff.mpr hx_pos
  have ha_pos : 0 < a_dustLambda c H_dS t := by
    unfold a_dustLambda; exact mul_pos hc (Real.rpow_pos_of_pos hs_pos _)
  have hlin : HasDerivAt (fun s : ℝ => (3 / 2 : ℝ) * H_dS * s) ((3 / 2 : ℝ) * H_dS) t := by
    simpa using (hasDerivAt_id' t).const_mul ((3 / 2 : ℝ) * H_dS)
  have hsinh : HasDerivAt (fun s : ℝ => Real.sinh ((3 / 2 : ℝ) * H_dS * s))
      (Real.cosh x * ((3 / 2 : ℝ) * H_dS)) t := hlin.sinh
  have hcosh : HasDerivAt (fun s : ℝ => Real.cosh ((3 / 2 : ℝ) * H_dS * s))
      (Real.sinh x * ((3 / 2 : ℝ) * H_dS)) t := hlin.cosh
  have hca3 : (c / a_dustLambda c H_dS t) ^ 3 = (Real.sinh x ^ (2 : ℝ))⁻¹ := by
    unfold a_dustLambda
    calc (c / (c * Real.sinh x ^ ((2 : ℝ) / 3))) ^ 3
        = ((Real.sinh x ^ ((2 : ℝ) / 3))⁻¹) ^ (3 : ℕ) := by
            rw [div_mul_eq_div_div, div_self hc.ne', one_div]
      _ = (Real.sinh x ^ (-((2 : ℝ) / 3))) ^ (3 : ℝ) := by
            rw [Real.rpow_neg hs_pos.le, show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
      _ = Real.sinh x ^ (-((2 : ℝ) / 3) * 3) := (Real.rpow_mul hs_pos.le _ _).symm
      _ = (Real.sinh x ^ (2 : ℝ))⁻¹ := by
            rw [show -((2 : ℝ) / 3) * 3 = -(2 : ℝ) by norm_num, Real.rpow_neg hs_pos.le]
  have hd2 : HasDerivAt (a_dustLambda' c H_dS) (a_dustLambda'' c H_dS t) t := by
    have hrp : HasDerivAt (fun s => Real.sinh ((3 / 2 : ℝ) * H_dS * s) ^ (-(1 : ℝ) / 3))
        (-(1 / 2 : ℝ) * H_dS * Real.cosh x * Real.sinh x ^ (-(4 : ℝ) / 3)) t := by
      refine (hsinh.rpow_const (p := -(1 : ℝ) / 3) (Or.inl hs_pos.ne')).congr_deriv ?_
      rw [show -(1 : ℝ) / 3 - 1 = -(4 : ℝ) / 3 by norm_num]; ring
    have hprod := (hcosh.const_mul (c * H_dS)).mul hrp
    change HasDerivAt (a_dustLambda' c H_dS) _ t at hprod
    refine hprod.congr_deriv ?_
    have hcosh_sq : Real.cosh x ^ 2 = 1 + Real.sinh x ^ 2 := by
      linarith [Real.cosh_sq_sub_sinh_sq x]
    have hs_pow_m13 : Real.sinh x ^ ((2 : ℝ) / 3) = Real.sinh x * Real.sinh x ^ (-(1 : ℝ) / 3) := by
      calc Real.sinh x ^ ((2 : ℝ) / 3)
          = Real.sinh x ^ ((1 : ℝ) + (-(1 : ℝ) / 3)) := by norm_num
        _ = Real.sinh x ^ (1 : ℝ) * Real.sinh x ^ (-(1 : ℝ) / 3) := Real.rpow_add hs_pos _ _
        _ = Real.sinh x * Real.sinh x ^ (-(1 : ℝ) / 3) := by rw [Real.rpow_one]
    have hs_pow_m43 : Real.sinh x ^ (-(4 : ℝ) / 3) = Real.sinh x ^ ((2 : ℝ) / 3) * (c / a_dustLambda c H_dS t) ^ 3 := by
      rw [hca3, ← Real.rpow_neg hs_pos.le, ← Real.rpow_add hs_pos]
      norm_num
    unfold a_dustLambda''
    calc c * H_dS * (Real.sinh x * ((3 / 2 : ℝ) * H_dS)) * Real.sinh x ^ (-(1 : ℝ) / 3) +
          c * H_dS * Real.cosh x * (-(1 / 2 : ℝ) * H_dS * Real.cosh x * Real.sinh x ^ (-(4 : ℝ) / 3))
        = c * H_dS ^ 2 * ((3 / 2 : ℝ) * (Real.sinh x * Real.sinh x ^ (-(1 : ℝ) / 3)) -
            (1 / 2 : ℝ) * (1 + Real.sinh x ^ 2) * Real.sinh x ^ (-(4 : ℝ) / 3)) := by
            rw [← hcosh_sq]; ring
      _ = c * H_dS ^ 2 * ((3 / 2 : ℝ) * Real.sinh x ^ ((2 : ℝ) / 3) -
            (1 / 2 : ℝ) * Real.sinh x ^ (-(4 : ℝ) / 3) -
            (1 / 2 : ℝ) * (Real.sinh x ^ 2 * Real.sinh x ^ (-(4 : ℝ) / 3))) := by
            rw [← hs_pow_m13]; ring
      _ = c * H_dS ^ 2 * ((3 / 2 : ℝ) * Real.sinh x ^ ((2 : ℝ) / 3) -
            (1 / 2 : ℝ) * (Real.sinh x ^ ((2 : ℝ) / 3) * (c / a_dustLambda c H_dS t) ^ 3) -
            (1 / 2 : ℝ) * Real.sinh x ^ ((2 : ℝ) / 3)) := by
            have hm43_2 : Real.sinh x ^ 2 * Real.sinh x ^ (-(4 : ℝ) / 3) = Real.sinh x ^ ((2 : ℝ) / 3) := by
              rw [show Real.sinh x ^ 2 = Real.sinh x ^ (2 : ℝ) from (Real.rpow_natCast _ 2).symm,
                ← Real.rpow_add hs_pos]
              norm_num
            rw [hm43_2, hs_pow_m43]
      _ = (c * Real.sinh x ^ ((2 : ℝ) / 3)) * H_dS ^ 2 * (1 - (1 / 2 : ℝ) * (c / a_dustLambda c H_dS t) ^ 3) := by
            ring
      _ = a_dustLambda c H_dS t * H_dS ^ 2 * (1 - (1 / 2 : ℝ) * (c / a_dustLambda c H_dS t) ^ 3) := rfl
  have hfac_pos : 0 < a_dustLambda c H_dS t * H_dS ^ 2 := by positivity
  have hform : a_dustLambda'' c H_dS t =
      (a_dustLambda c H_dS t * H_dS ^ 2) * ((2 * Real.sinh x ^ 2 - 1) / (2 * Real.sinh x ^ 2)) := by
    unfold a_dustLambda''
    rw [hca3, show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
    field_simp [hs_pos.ne']
  have hinv_sqrt2 : 0 < (1 / Real.sqrt 2 : ℝ) := by positivity
  have hsq_half : (1 / Real.sqrt 2 : ℝ) ^ 2 = 1 / 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hpos_iff : 0 < a_dustLambda'' c H_dS t ↔ 1 / Real.sqrt 2 < Real.sinh x := by
    rw [hform, mul_pos_iff_of_pos_left hfac_pos, div_pos_iff_of_pos_right (by positivity)]
    constructor
    · intro h
      have hsq : (1 / Real.sqrt 2) ^ 2 < Real.sinh x ^ 2 := by linarith
      nlinarith [hs_pos, hinv_sqrt2]
    · intro h
      have hsq : (1 / Real.sqrt 2) ^ 2 < Real.sinh x ^ 2 := by nlinarith [hs_pos, hinv_sqrt2]
      linarith
  have heq_iff : a_dustLambda'' c H_dS t = 0 ↔ Real.sinh x = 1 / Real.sqrt 2 := by
    rw [hform, mul_eq_zero, or_iff_right hfac_pos.ne', div_eq_zero_iff, or_iff_left (by positivity)]
    constructor
    · intro h
      have hsq : Real.sinh x ^ 2 = (1 / Real.sqrt 2) ^ 2 := by linarith
      nlinarith [hs_pos, hinv_sqrt2]
    · intro h
      have hsq : Real.sinh x ^ 2 = (1 / Real.sqrt 2) ^ 2 := by rw [h]
      linarith
  have hneg_iff : a_dustLambda'' c H_dS t < 0 ↔ Real.sinh x < 1 / Real.sqrt 2 := by
    constructor
    · intro h
      rcases lt_trichotomy (Real.sinh x) (1 / Real.sqrt 2) with hlt | heq | hgt
      · exact hlt
      · exfalso; linarith [heq_iff.mpr heq]
      · exfalso; linarith [hpos_iff.mpr hgt]
    · intro h
      rcases lt_trichotomy (a_dustLambda'' c H_dS t) 0 with hlt | heq | hgt
      · exact hlt
      · exfalso; linarith [heq_iff.mp heq]
      · exfalso; linarith [hpos_iff.mp hgt]
  exact ⟨hd2, hpos_iff, heq_iff, hneg_iff⟩

/-- **Block 8 (`CRY-478`, Part 1):** Exact all-component `HasDerivAt` matching of `gRN4`
and `gammaSphTD4` against `dgSphTD4` and `dgammaSphTD4` along `r` and `θ`. -/
theorem gRN4_hasDerivAt_all (G M Q r θ : ℝ)
    (hf : fRN G M Q r ≠ 0) (hr : r ≠ 0) :
    let ar := fRN' G M Q r / (2 * fRN G M Q r)
    let arr := (fRN'' G M Q r * fRN G M Q r - (fRN' G M Q r) ^ 2) / (2 * (fRN G M Q r) ^ 2)
    (∀ i j : Fin 4, HasDerivAt (fun r' => gRN4 G M Q r' θ i j)
      (dgSphTD4 (fRN G M Q r) (fRN G M Q r)⁻¹ 0 ar 0 (-ar) r θ 1 i j) r) ∧
    (∀ i j : Fin 4, HasDerivAt (fun θ' => gRN4 G M Q r θ' i j)
      (dgSphTD4 (fRN G M Q r) (fRN G M Q r)⁻¹ 0 ar 0 (-ar) r θ 2 i j) θ) ∧
    (∀ lam i j : Fin 4, HasDerivAt
      (fun r' => gammaSphTD4 (fRN G M Q r') (fRN G M Q r')⁻¹
        0 (fRN' G M Q r' / (2 * fRN G M Q r')) 0 (-(fRN' G M Q r' / (2 * fRN G M Q r'))) r' θ lam i j)
      (dgammaSphTD4 (fRN G M Q r) (fRN G M Q r)⁻¹ 0 ar 0 (-ar)
        0 0 arr 0 0 (-arr) r θ 1 lam i j) r) ∧
    (Real.sin θ ≠ 0 → ∀ lam i j : Fin 4, HasDerivAt
      (fun θ' => gammaSphTD4 (fRN G M Q r) (fRN G M Q r)⁻¹ 0 ar 0 (-ar) r θ' lam i j)
      (dgammaSphTD4 (fRN G M Q r) (fRN G M Q r)⁻¹ 0 ar 0 (-ar)
        0 0 arr 0 0 (-arr) r θ 2 lam i j) θ) := by
  have hd1 : HasDerivAt (fRN G M Q) (fRN' G M Q r) r := by
    have hr1 : HasDerivAt (fun r' : ℝ => 1 / r') (-(1 / r ^ 2)) r := by
      have h1 := (hasDerivAt_const r (1 : ℝ)).div (hasDerivAt_id r) hr
      refine h1.congr_deriv ?_; simp only [id_eq]; ring
    have hr2 : HasDerivAt (fun r' : ℝ => 1 / r' ^ 2) (-(2 / r ^ 3)) r := by
      have h1 := (hasDerivAt_const r (1 : ℝ)).div (hasDerivAt_pow 2 r) (pow_ne_zero 2 hr)
      refine h1.congr_deriv ?_
      rw [← neg_div, div_eq_div_iff (pow_ne_zero 2 (pow_ne_zero 2 hr)) (pow_ne_zero 3 hr)]
      simp; ring
    have hsum := ((hr1.const_mul (2 * G * M)).const_sub 1).add (hr2.const_mul (G * Q ^ 2))
    have hsum' : HasDerivAt (fRN G M Q)
        (-(2 * G * M * -(1 / r ^ 2)) + G * Q ^ 2 * -(2 / r ^ 3)) r :=
      hsum.congr_of_eventuallyEq (EventuallyEq.of_eq (by
        ext r'; unfold fRN; simp only [Pi.add_apply]; ring))
    refine hsum'.congr_deriv ?_; unfold fRN'; ring
  have hd2 : HasDerivAt (fRN' G M Q) (fRN'' G M Q r) r := by
    have hr2 : HasDerivAt (fun r' : ℝ => 1 / r' ^ 2) (-(2 / r ^ 3)) r := by
      have h1 := (hasDerivAt_const r (1 : ℝ)).div (hasDerivAt_pow 2 r) (pow_ne_zero 2 hr)
      refine h1.congr_deriv ?_
      rw [← neg_div, div_eq_div_iff (pow_ne_zero 2 (pow_ne_zero 2 hr)) (pow_ne_zero 3 hr)]
      simp; ring
    have hr3 : HasDerivAt (fun r' : ℝ => 1 / r' ^ 3) (-(3 / r ^ 4)) r := by
      have h1 := (hasDerivAt_const r (1 : ℝ)).div (hasDerivAt_pow 3 r) (pow_ne_zero 3 hr)
      refine h1.congr_deriv ?_
      rw [← neg_div, div_eq_div_iff (pow_ne_zero 2 (pow_ne_zero 3 hr)) (pow_ne_zero 4 hr)]
      simp; ring
    have hsub := (hr2.const_mul (2 * G * M)).sub (hr3.const_mul (2 * G * Q ^ 2))
    have hsub' : HasDerivAt (fRN' G M Q)
        (2 * G * M * -(2 / r ^ 3) - 2 * G * Q ^ 2 * -(3 / r ^ 4)) r :=
      hsub.congr_of_eventuallyEq (EventuallyEq.of_eq (by
        ext r'; unfold fRN'; simp only [Pi.sub_apply]; ring))
    refine hsub'.congr_deriv ?_; unfold fRN''; ring
  exact gSphTD4_radial_hasDerivAt_all (fRN G M Q) (fRN' G M Q) (fRN'' G M Q) r θ hd1 hd2 hf hr

private noncomputable def b8_F_up (G M Q r' θ' : ℝ) (mu nu : Fin 4) : ℝ :=
  ∑ a : Fin 4, ∑ b : Fin 4,
    gRN4Inv G M Q r' θ' mu a * gRN4Inv G M Q r' θ' nu b * F_RN Q r' a b

private lemma b8_F_up_eval (G M Q r' θ' : ℝ) (hf' : fRN G M Q r' ≠ 0) :
    b8_F_up G M Q r' θ' 0 1 = -(Q / r' ^ 2) ∧
    b8_F_up G M Q r' θ' 1 0 = Q / r' ^ 2 ∧
    (∀ mu nu : Fin 4, ¬ (mu = 0 ∧ nu = 1) → ¬ (mu = 1 ∧ nu = 0) →
      b8_F_up G M Q r' θ' mu nu = 0) := by
  have h01 : b8_F_up G M Q r' θ' 0 1 = -(Q / r' ^ 2) := by
    unfold b8_F_up gRN4Inv gSphTD4Inv F_RN
    simp [Fin.sum_univ_four]
    calc _ = ((fRN G M Q r')⁻¹ * fRN G M Q r') * (Q / r' ^ 2) := by ring
      _ = 1 * (Q / r' ^ 2) := by rw [inv_mul_cancel₀ hf']
      _ = Q / r' ^ 2 := one_mul _
  have h10 : b8_F_up G M Q r' θ' 1 0 = Q / r' ^ 2 := by
    unfold b8_F_up gRN4Inv gSphTD4Inv F_RN
    simp [Fin.sum_univ_four]
    calc _ = ((fRN G M Q r') * (fRN G M Q r')⁻¹) * (Q / r' ^ 2) := by ring
      _ = 1 * (Q / r' ^ 2) := by rw [mul_inv_cancel₀ hf']
      _ = Q / r' ^ 2 := one_mul _
  have hoth : ∀ mu nu : Fin 4, ¬ (mu = 0 ∧ nu = 1) → ¬ (mu = 1 ∧ nu = 0) →
      b8_F_up G M Q r' θ' mu nu = 0 := by
    intro mu nu h1 h2
    unfold b8_F_up gRN4Inv gSphTD4Inv F_RN
    rcases fin4_cases mu with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases nu with rfl | rfl | rfl | rfl
    · simp [Fin.sum_univ_four]
    · exact absurd ⟨rfl, rfl⟩ h1
    · simp [Fin.sum_univ_four]
    · simp [Fin.sum_univ_four]
    · exact absurd ⟨rfl, rfl⟩ h2
    · simp [Fin.sum_univ_four]
    · simp [Fin.sum_univ_four]
    · simp [Fin.sum_univ_four]
    · simp [Fin.sum_univ_four]
    · simp [Fin.sum_univ_four]
    · simp [Fin.sum_univ_four]
    · simp [Fin.sum_univ_four]
    · simp [Fin.sum_univ_four]
    · simp [Fin.sum_univ_four]
    · simp [Fin.sum_univ_four]
    · simp [Fin.sum_univ_four]
  exact ⟨h01, h10, hoth⟩

/-- **Block 8 (`CRY-478`, Part 2):** Exact Maxwell Bianchi identity `d_lam F_{mu nu} + cyc = 0`,
contravariant `F_up^{0 1} = -Q / r^2` (`F_up^{1 0} = Q / r^2`), `HasDerivAt` radial derivative,
and curved-spacetime covariant divergence `nabla_mu F^{mu nu} = 0` for `F_RN` in `gRN4`. -/
theorem maxwell_RN_bianchi_and_divFree (G M Q r θ : ℝ)
    (hr : r ≠ 0) (_hs : Real.sin θ ≠ 0) (hf : fRN G M Q r ≠ 0) :
    let x0 : Fin 4 → ℝ := ![0, r, θ, 0]
    let dF_RN : Fin 4 → Fin 4 → Fin 4 → ℝ := fun alpha mu nu =>
      deriv (fun s : ℝ => F_RN Q (Function.update x0 alpha s 1) mu nu) (x0 alpha)
    let F_up : ℝ → ℝ → Fin 4 → Fin 4 → ℝ := fun r' θ' mu nu =>
      ∑ a : Fin 4, ∑ b : Fin 4, gRN4Inv G M Q r' θ' mu a * gRN4Inv G M Q r' θ' nu b * F_RN Q r' a b
    let dF_up : Fin 4 → Fin 4 → Fin 4 → ℝ := fun alpha mu nu =>
      deriv (fun s : ℝ => F_up (Function.update x0 alpha s 1) (Function.update x0 alpha s 2) mu nu) (x0 alpha)
    let ar := fRN' G M Q r / (2 * fRN G M Q r)
    let Gam := gammaSphTD4 (fRN G M Q r) (fRN G M Q r)⁻¹ 0 ar 0 (-ar) r θ
    (∀ lam mu nu : Fin 4, dF_RN lam mu nu + dF_RN mu nu lam + dF_RN nu lam mu = 0) ∧
    (F_up r θ 0 1 = -(Q / r ^ 2) ∧ F_up r θ 1 0 = Q / r ^ 2 ∧
      (∀ mu nu : Fin 4, ¬ (mu = 0 ∧ nu = 1) → ¬ (mu = 1 ∧ nu = 0) → F_up r θ mu nu = 0)) ∧
    HasDerivAt (fun r' => F_up r' θ 0 1) (2 * Q / r ^ 3) r ∧
    HasDerivAt (fun r' => F_up r' θ 1 0) (-(2 * Q / r ^ 3)) r ∧
    (∀ nu : Fin 4,
      (∑ mu : Fin 4, (dF_up mu mu nu +
        ∑ rho : Fin 4, (Gam mu mu rho * F_up r θ rho nu + Gam nu mu rho * F_up r θ mu rho))) = 0) := by
  intro x0 dF_RN F_up dF_up ar Gam
  have hQinv : HasDerivAt (fun r' : ℝ => Q / r' ^ 2) (-(2 * Q / r ^ 3)) r := by
    have h1 := (hasDerivAt_const r Q).div (hasDerivAt_pow 2 r) (pow_ne_zero 2 hr)
    refine h1.congr_deriv ?_
    rw [← neg_div, div_eq_div_iff (pow_ne_zero 2 (pow_ne_zero 2 hr)) (pow_ne_zero 3 hr)]
    simp; ring
  have hdF_val : ∀ alpha mu nu : Fin 4, dF_RN alpha mu nu =
      if alpha = 1 then
        (if mu = 0 ∧ nu = 1 then -(2 * Q / r ^ 3)
         else if mu = 1 ∧ nu = 0 then 2 * Q / r ^ 3 else 0)
      else 0 := by
    intro alpha mu nu
    by_cases ha1 : alpha = 1
    · subst ha1
      have hf_eq : (fun s : ℝ => F_RN Q (Function.update x0 1 s 1) mu nu) = fun s => F_RN Q s mu nu := by
        ext s; rw [Function.update_self]
      dsimp [dF_RN]
      rw [hf_eq]
      rcases fin4_cases mu with rfl | rfl | rfl | rfl <;>
        rcases fin4_cases nu with rfl | rfl | rfl | rfl <;> simp [F_RN]
      · exact hQinv.deriv
      · rw [show x0 1 = r from rfl, hQinv.deriv]
        ring
    · have hf_eq : (fun s : ℝ => F_RN Q (Function.update x0 alpha s 1) mu nu) = fun _ => F_RN Q r mu nu := by
        ext s; simp [Function.update_of_ne (Ne.symm ha1), x0]
      dsimp [dF_RN]
      rw [hf_eq]
      simp only [deriv_const, ha1, ↓reduceIte]
  have hbianchi : ∀ lam mu nu : Fin 4, dF_RN lam mu nu + dF_RN mu nu lam + dF_RN nu lam mu = 0 := by
    intro lam mu nu
    rw [hdF_val lam mu nu, hdF_val mu nu lam, hdF_val nu lam mu]
    fin_cases lam <;> fin_cases mu <;> fin_cases nu <;> simp
  have hFup_eval : ∀ (r' θ' : ℝ), fRN G M Q r' ≠ 0 →
      F_up r' θ' 0 1 = -(Q / r' ^ 2) ∧ F_up r' θ' 1 0 = Q / r' ^ 2 ∧
      (∀ mu nu : Fin 4, ¬ (mu = 0 ∧ nu = 1) → ¬ (mu = 1 ∧ nu = 0) → F_up r' θ' mu nu = 0) :=
    fun r' θ' hf' => b8_F_up_eval G M Q r' θ' hf'
  have hf_ev : ∀ᶠ r' in 𝓝 r, fRN G M Q r' ≠ 0 := by
    have hf_cont : ContinuousAt (fRN G M Q) r := by
      have h1 : HasDerivAt (fRN G M Q) (fRN' G M Q r) r := by
        have hr1 : HasDerivAt (fun r' : ℝ => 1 / r') (-(1 / r ^ 2)) r := by
          have ha := (hasDerivAt_const r (1 : ℝ)).div (hasDerivAt_id r) hr
          refine ha.congr_deriv ?_; simp only [id_eq]; ring
        have hr2 : HasDerivAt (fun r' : ℝ => 1 / r' ^ 2) (-(2 / r ^ 3)) r := by
          have ha := (hasDerivAt_const r (1 : ℝ)).div (hasDerivAt_pow 2 r) (pow_ne_zero 2 hr)
          refine ha.congr_deriv ?_
          rw [← neg_div, div_eq_div_iff (pow_ne_zero 2 (pow_ne_zero 2 hr)) (pow_ne_zero 3 hr)]
          simp; ring
        have hsum := ((hr1.const_mul (2 * G * M)).const_sub 1).add (hr2.const_mul (G * Q ^ 2))
        have hsum' : HasDerivAt (fRN G M Q)
            (-(2 * G * M * -(1 / r ^ 2)) + G * Q ^ 2 * -(2 / r ^ 3)) r :=
          hsum.congr_of_eventuallyEq (EventuallyEq.of_eq (by
            ext r'; unfold fRN; simp only [Pi.add_apply]; ring))
        refine hsum'.congr_deriv ?_; unfold fRN'; ring
      exact h1.continuousAt
    exact hf_cont.eventually_ne hf
  have hder01 : HasDerivAt (fun r' => F_up r' θ 0 1) (2 * Q / r ^ 3) r := by
    have hev : (fun r' => F_up r' θ 0 1) =ᶠ[𝓝 r] (fun r' => -(Q / r' ^ 2)) := by
      filter_upwards [hf_ev] with r' hr'
      exact (hFup_eval r' θ hr').1
    exact (hQinv.neg.congr_deriv (by ring)).congr_of_eventuallyEq hev
  have hder10 : HasDerivAt (fun r' => F_up r' θ 1 0) (-(2 * Q / r ^ 3)) r := by
    have hev : (fun r' => F_up r' θ 1 0) =ᶠ[𝓝 r] (fun r' => Q / r' ^ 2) := by
      filter_upwards [hf_ev] with r' hr'
      exact (hFup_eval r' θ hr').2.1
    exact hQinv.congr_of_eventuallyEq hev
  have hdFup_val : ∀ alpha mu nu : Fin 4, dF_up alpha mu nu =
      if alpha = 1 then
        (if mu = 0 ∧ nu = 1 then 2 * Q / r ^ 3
         else if mu = 1 ∧ nu = 0 then -(2 * Q / r ^ 3) else 0)
      else 0 := by
    intro alpha mu nu
    by_cases ha1 : alpha = 1
    · subst ha1
      have hf_eq : (fun s : ℝ => F_up (Function.update x0 1 s 1) (Function.update x0 1 s 2) mu nu) =
          fun s => F_up s θ mu nu := by
        ext s; rw [Function.update_self]; simp [x0]
      have hzero_deriv : ∀ a b : Fin 4, ¬ (a = 0 ∧ b = 1) → ¬ (a = 1 ∧ b = 0) →
          deriv (fun s => F_up s θ a b) r = 0 := fun a b h1 h2 => by
        have hev : (fun s => F_up s θ a b) =ᶠ[𝓝 r] (fun _ => 0) := by
          filter_upwards [hf_ev] with s hs
          exact (hFup_eval s θ hs).2.2 a b h1 h2
        exact ((hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq hev).deriv
      have hx01 : x0 1 = r := rfl
      dsimp [dF_up]
      rw [hf_eq, hx01]
      by_cases h01 : mu = 0 ∧ nu = 1
      · rcases h01 with ⟨rfl, rfl⟩; simpa using hder01.deriv
      · by_cases h10 : mu = 1 ∧ nu = 0
        · rcases h10 with ⟨rfl, rfl⟩; simpa using hder10.deriv
        · simp [h01, h10, hzero_deriv mu nu h01 h10]
    · have hf_eq : (fun s : ℝ => F_up (Function.update x0 alpha s 1) (Function.update x0 alpha s 2) mu nu) =
          fun _ => F_up r θ mu nu := by
        ext s
        have h1 : Function.update x0 alpha s 1 = r := by
          simp [Function.update_of_ne (Ne.symm ha1), x0]
        rw [h1]
        rcases hFup_eval r (Function.update x0 alpha s 2) hf with ⟨ha, hb, hc⟩
        rcases hFup_eval r θ hf with ⟨ha', hb', hc'⟩
        by_cases h01 : mu = 0 ∧ nu = 1
        · rcases h01 with ⟨rfl, rfl⟩; exact ha.trans ha'.symm
        · by_cases h10 : mu = 1 ∧ nu = 0
          · rcases h10 with ⟨rfl, rfl⟩; exact hb.trans hb'.symm
          · exact (hc mu nu h01 h10).trans (hc' mu nu h01 h10).symm
      dsimp [dF_up]
      rw [hf_eq]
      simp only [deriv_const, ha1, ↓reduceIte]
  have hF_rth := hFup_eval r θ hf
  have hF_tab : ∀ mu nu : Fin 4, F_up r θ mu nu =
      if mu = 0 ∧ nu = 1 then -(Q / r ^ 2)
      else if mu = 1 ∧ nu = 0 then Q / r ^ 2 else 0 := by
    intro mu nu
    by_cases h01 : mu = 0 ∧ nu = 1
    · rcases h01 with ⟨rfl, rfl⟩; simpa using hF_rth.1
    · by_cases h10 : mu = 1 ∧ nu = 0
      · rcases h10 with ⟨rfl, rfl⟩; simpa using hF_rth.2.1
      · simp [h01, h10, hF_rth.2.2 mu nu h01 h10]
  have hdiv : ∀ nu : Fin 4,
      (∑ mu : Fin 4, (dF_up mu mu nu +
        ∑ rho : Fin 4, (Gam mu mu rho * F_up r θ rho nu + Gam nu mu rho * F_up r θ mu rho))) = 0 := by
    intro nu
    simp only [Fin.sum_univ_four]
    rw [hdFup_val 0 0 nu, hdFup_val 1 1 nu, hdFup_val 2 2 nu, hdFup_val 3 3 nu]
    simp_rw [hF_tab]
    rcases fin4_cases nu with rfl | rfl | rfl | rfl
    · simp [Gam, gammaSphTD4]; field_simp [hr]; ring
    · simp [Gam, gammaSphTD4]
    · simp [Gam, gammaSphTD4]
    · simp [Gam, gammaSphTD4]
  exact ⟨hbianchi, hF_rth, hder01, hder10, hdiv⟩


/-! ## §9 (`CRY-513` & `CRY-514`): `FCC12` Brillouin Homomorphism, Spectral Extremal Modes, & `tau_CMB` FTC -/

section Block9

open Reached.PlancksLaw
open Reached.RiemannBigBangBounceThomsonCMBAndKacEnsembleArrow

private lemma b9_zmod12_val_add_mod (a b : ZMod 12) :
    ∃ q : ℤ, ((a + b).val : ℤ) = (a.val : ℤ) + (b.val : ℤ) + 12 * q := by
  have hz : (((((a + b).val : ℤ) - (a.val : ℤ) - (b.val : ℤ)) : ℤ) : ZMod 12) = 0 := by
    calc (((((a + b).val : ℤ) - (a.val : ℤ) - (b.val : ℤ)) : ℤ) : ZMod 12)
        = ((a + b).val : ZMod 12) - (a.val : ZMod 12) - (b.val : ZMod 12) := by push_cast; rfl
      _ = (a + b) - a - b := by simp only [ZMod.natCast_zmod_val]
      _ = 0 := by ring
  obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 12).mp hz
  refine ⟨q, ?_⟩
  change ((a + b).val : ℤ) - (a.val : ℤ) - (b.val : ℤ) = 12 * q at hq
  linarith

private noncomputable def b9_cos12Val (m : Fin 12) : ℝ :=
  Real.cos (2 * Real.pi * (m.val : ℝ) / 12)

private noncomputable def b9_cos6Val (m : Fin 6) : ℝ :=
  Real.cos (2 * Real.pi * (m.val : ℝ) / 12)

private lemma b9_cos12_exact (m : Fin 12) :
    b9_cos12Val m =
      match m with
      | 0 => 1
      | 1 => Real.sqrt 3 / 2
      | 2 => 1 / 2
      | 3 => 0
      | 4 => -(1 / 2)
      | 5 => -(Real.sqrt 3 / 2)
      | 6 => -1
      | 7 => -(Real.sqrt 3 / 2)
      | 8 => -(1 / 2)
      | 9 => 0
      | 10 => 1 / 2
      | 11 => Real.sqrt 3 / 2 := by
  have hpi6 : Real.cos (Real.pi / 6) = Real.sqrt 3 / 2 := Real.cos_pi_div_six
  have hpi3 : Real.cos (Real.pi / 3) = 1 / 2 := Real.cos_pi_div_three
  have hpi2 : Real.cos (Real.pi / 2) = 0 := Real.cos_pi_div_two
  unfold b9_cos12Val
  fin_cases m
  · simp
  · rw [show 2 * Real.pi * ((1 : ℕ) : ℝ) / 12 = Real.pi / 6 by ring, hpi6]
  · rw [show 2 * Real.pi * ((2 : ℕ) : ℝ) / 12 = Real.pi / 3 by ring, hpi3]
  · rw [show 2 * Real.pi * ((3 : ℕ) : ℝ) / 12 = Real.pi / 2 by ring, hpi2]
  · rw [show 2 * Real.pi * ((4 : ℕ) : ℝ) / 12 = Real.pi - Real.pi / 3 by ring,
      Real.cos_pi_sub, hpi3]
  · rw [show 2 * Real.pi * ((5 : ℕ) : ℝ) / 12 = Real.pi - Real.pi / 6 by ring,
      Real.cos_pi_sub, hpi6]
  · rw [show 2 * Real.pi * ((6 : ℕ) : ℝ) / 12 = Real.pi by ring, Real.cos_pi]
  · rw [show 2 * Real.pi * ((7 : ℕ) : ℝ) / 12 = 2 * Real.pi - (Real.pi - Real.pi / 6) by ring,
      Real.cos_two_pi_sub, Real.cos_pi_sub, hpi6]
  · rw [show 2 * Real.pi * ((8 : ℕ) : ℝ) / 12 = 2 * Real.pi - (Real.pi - Real.pi / 3) by ring,
      Real.cos_two_pi_sub, Real.cos_pi_sub, hpi3]
  · rw [show 2 * Real.pi * ((9 : ℕ) : ℝ) / 12 = 2 * Real.pi - Real.pi / 2 by ring,
      Real.cos_two_pi_sub, hpi2]
  · rw [show 2 * Real.pi * ((10 : ℕ) : ℝ) / 12 = 2 * Real.pi - Real.pi / 3 by ring,
      Real.cos_two_pi_sub, hpi3]
  · rw [show 2 * Real.pi * ((11 : ℕ) : ℝ) / 12 = 2 * Real.pi - Real.pi / 6 by ring,
      Real.cos_two_pi_sub, hpi6]

private lemma b9_cos6_eq_cos12 (m : Fin 6) :
    b9_cos6Val m = b9_cos12Val ⟨m.val, by omega⟩ := rfl

private lemma b9_sqrt3_bounds : (1 : ℝ) < Real.sqrt 3 ∧ Real.sqrt 3 < 2 := by
  constructor
  · rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)

private lemma b9_cos12_eq_one_iff (m : Fin 12) : b9_cos12Val m = 1 ↔ m = 0 := by
  have ⟨h1, h2⟩ := b9_sqrt3_bounds
  rw [b9_cos12_exact m]
  fin_cases m <;> simp <;> linarith

private lemma b9_cos12_eq_neg_one_iff (m : Fin 12) : b9_cos12Val m = -1 ↔ m = 6 := by
  have ⟨h1, h2⟩ := b9_sqrt3_bounds
  rw [b9_cos12_exact m]
  fin_cases m <;> simp <;> linarith

private lemma b9_cos12_le_sqrt3_div2 {m : Fin 12} (hm : m ≠ 0) :
    b9_cos12Val m ≤ Real.sqrt 3 / 2 := by
  have ⟨h1, h2⟩ := b9_sqrt3_bounds
  rw [b9_cos12_exact m]
  fin_cases m <;> simp_all <;> linarith

private lemma b9_cos12_eq_sqrt3_div2_iff (m : Fin 12) :
    b9_cos12Val m = Real.sqrt 3 / 2 ↔ m = 1 ∨ m = 11 := by
  have ⟨h1, h2⟩ := b9_sqrt3_bounds
  rw [b9_cos12_exact m]
  fin_cases m <;> simp <;> linarith

private lemma b9_cos6_abs_le_sqrt3_div2 {m : Fin 6} (hm : m ≠ 0) :
    |b9_cos6Val m| ≤ Real.sqrt 3 / 2 := by
  have ⟨h1, h2⟩ := b9_sqrt3_bounds
  rw [b9_cos6_eq_cos12 m, b9_cos12_exact]
  fin_cases m
  · exact absurd rfl hm
  all_goals (dsimp; rw [abs_le]; constructor <;> linarith)

private lemma b9_cos6_eq_sqrt3_div2_iff (m : Fin 6) :
    b9_cos6Val m = Real.sqrt 3 / 2 ↔ m = 1 := by
  have ⟨h1, h2⟩ := b9_sqrt3_bounds
  rw [b9_cos6_eq_cos12 m, b9_cos12_exact]
  fin_cases m <;> simp <;> linarith

private lemma b9_cos6_eq_neg_sqrt3_div2_iff (m : Fin 6) :
    b9_cos6Val m = -(Real.sqrt 3 / 2) ↔ m = 5 := by
  have ⟨h1, h2⟩ := b9_sqrt3_bounds
  rw [b9_cos6_eq_cos12 m, b9_cos12_exact]
  fin_cases m <;> simp <;> linarith

private lemma b9_cos6_eq_one_iff (m : Fin 6) : b9_cos6Val m = 1 ↔ m = 0 := by
  have h12 := b9_cos12_eq_one_iff ⟨m.val, by omega⟩
  rw [b9_cos6_eq_cos12 m, h12]
  constructor
  · intro h; exact Fin.ext (congrArg (@Fin.val 12) h)
  · intro h; subst h; rfl

private lemma b9_prod_one_from_unit {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hab : a * b = 1) :
    (a = 1 ∧ b = 1) ∨ (a = -1 ∧ b = -1) := by
  have ⟨ha1, ha2⟩ := abs_le.mp ha
  have ⟨hb1, hb2⟩ := abs_le.mp hb
  have hsq : (a - b) ^ 2 ≤ 0 := by nlinarith
  have hdiff : a - b = 0 := by nlinarith
  have heq : a = b := sub_eq_zero.mp hdiff
  subst heq
  have hprod : (a - 1) * (a + 1) = 0 := by nlinarith
  rcases mul_eq_zero.mp hprod with h1 | h1
  · left; exact ⟨sub_eq_zero.mp h1, sub_eq_zero.mp h1⟩
  · right; exact ⟨by linarith, by linarith⟩

theorem fccExp_hom_and_extremal_modes :
    (∀ (k : FCCBrillouin864) (x y : FCC12),
      fccExp k (x + y) = fccExp k x * fccExp k y) ∧
    (∀ k : FCCBrillouin864, k ≠ 0 → (fccWalkEig k = rhoFCC_gap ↔
      k ∈ ({(0, 0, 1), (0, 1, 0), (0, 11, 0), (1, 0, 0), (6, 6, 5), (11, 0, 0)} :
        Finset FCCBrillouin864))) ∧
    (∀ k : FCCBrillouin864, -(1 / 3 : ℝ) ≤ fccWalkEig k) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k x y
    obtain ⟨q0, hq0⟩ := b9_zmod12_val_add_mod (x.1 0) (y.1 0)
    obtain ⟨q1, hq1⟩ := b9_zmod12_val_add_mod (x.1 1) (y.1 1)
    obtain ⟨q2, hq2⟩ := b9_zmod12_val_add_mod (x.1 2) (y.1 2)
    have hadd_val : ∀ j : Fin 3, ((x + y).1 j) = x.1 j + y.1 j := fun _ => rfl
    unfold fccExp
    rw [← Complex.exp_add]
    have hshift :
        2 * Real.pi * Complex.I *
          (((k.1.val : ℂ) * (((x + y).1 0).val : ℂ) + (k.2.1.val : ℂ) * (((x + y).1 1).val : ℂ) +
            (k.2.2.val : ℂ) * (((x + y).1 2).val : ℂ)) / 12) =
        (2 * Real.pi * Complex.I *
          (((k.1.val : ℂ) * ((x.1 0).val : ℂ) + (k.2.1.val : ℂ) * ((x.1 1).val : ℂ) +
            (k.2.2.val : ℂ) * ((x.1 2).val : ℂ)) / 12) +
          2 * Real.pi * Complex.I *
          (((k.1.val : ℂ) * ((y.1 0).val : ℂ) + (k.2.1.val : ℂ) * ((y.1 1).val : ℂ) +
            (k.2.2.val : ℂ) * ((y.1 2).val : ℂ)) / 12)) +
        (((k.1.val : ℤ) * q0 + (k.2.1.val : ℤ) * q1 + (k.2.2.val : ℤ) * q2 : ℤ) : ℂ) *
          (2 * Real.pi * Complex.I) := by
      rw [hadd_val 0, hadd_val 1, hadd_val 2]
      have hc0 : (((x.1 0 + y.1 0).val : ℤ) : ℂ) = ((x.1 0).val : ℂ) + ((y.1 0).val : ℂ) + 12 * (q0 : ℂ) := by
        exact_mod_cast hq0
      have hc1 : (((x.1 1 + y.1 1).val : ℤ) : ℂ) = ((x.1 1).val : ℂ) + ((y.1 1).val : ℂ) + 12 * (q1 : ℂ) := by
        exact_mod_cast hq1
      have hc2 : (((x.1 2 + y.1 2).val : ℤ) : ℂ) = ((x.1 2).val : ℂ) + ((y.1 2).val : ℂ) + 12 * (q2 : ℂ) := by
        exact_mod_cast hq2
      push_cast
      rw [show (((x.1 0 + y.1 0).val : ℕ) : ℂ) = (((x.1 0 + y.1 0).val : ℤ) : ℂ) by rfl,
        show (((x.1 1 + y.1 1).val : ℕ) : ℂ) = (((x.1 1 + y.1 1).val : ℤ) : ℂ) by rfl,
        show (((x.1 2 + y.1 2).val : ℕ) : ℂ) = (((x.1 2 + y.1 2).val : ℤ) : ℂ) by rfl,
        hc0, hc1, hc2]
      ring
    rw [hshift, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  · intro k hk_ne
    let c1 : ℝ := b9_cos12Val k.1
    let c2 : ℝ := b9_cos12Val k.2.1
    let c3 : ℝ := b9_cos6Val k.2.2
    let r : ℝ := Real.sqrt 3 / 2
    have hsqrt_pos : 0 < Real.sqrt 3 := by linarith [b9_sqrt3_bounds.1]
    have hr_pos : 0 < r := by dsimp [r]; positivity
    have hc1 : |c1| ≤ 1 := Real.abs_cos_le_one _
    have hc2 : |c2| ≤ 1 := Real.abs_cos_le_one _
    have hc3 : |c3| ≤ 1 := Real.abs_cos_le_one _
    have hc1_bd := abs_le.mp hc1
    have hc2_bd := abs_le.mp hc2
    have hc3_bd := abs_le.mp hc3
    have heig_iff : fccWalkEig k = rhoFCC_gap ↔ c1 * c2 + c1 * c3 + c2 * c3 = 1 + Real.sqrt 3 := by
      unfold fccWalkEig rhoFCC_gap
      change (1 / 3 : ℝ) * (c1 * c2 + c1 * c3 + c2 * c3) = (Real.sqrt 3 + 1) / 3 ↔
        c1 * c2 + c1 * c3 + c2 * c3 = 1 + Real.sqrt 3
      constructor <;> intro h <;> linarith
    constructor
    · intro heig
      have hsum_eq : c1 * c2 + c1 * c3 + c2 * c3 = 1 + Real.sqrt 3 := heig_iff.mp heig
      by_cases hk3 : k.2.2 = 0
      · have hc3_eq1 : c3 = 1 := (b9_cos6_eq_one_iff k.2.2).mpr hk3
        have hk12 : k.1 ≠ 0 ∨ k.2.1 ≠ 0 := by
          by_contra hboth
          rw [not_or, not_ne_iff, not_ne_iff] at hboth
          exact hk_ne (Prod.ext hboth.1 (Prod.ext hboth.2 hk3))
        rcases hk12 with hk1 | hk2
        · have hc1_le : c1 ≤ r := b9_cos12_le_sqrt3_div2 hk1
          have hmain : c1 * (c2 + 1) + c2 = 1 + Real.sqrt 3 := by
            rw [hc3_eq1] at hsum_eq; linarith
          have hbd : 1 + Real.sqrt 3 ≤ r + (r + 1) * c2 := by
            calc 1 + Real.sqrt 3 = c1 * (c2 + 1) + c2 := hmain.symm
              _ ≤ r * (c2 + 1) + c2 := by nlinarith
              _ = r + (r + 1) * c2 := by ring
          have hc2_ge1 : 1 ≤ c2 := by
            by_contra hlt
            push Not at hlt
            have : r + (r + 1) * c2 < r + (r + 1) * 1 := by nlinarith
            have hrhs : r + (r + 1) * 1 = 1 + Real.sqrt 3 := by dsimp [r]; ring
            linarith
          have hc2_eq1 : c2 = 1 := le_antisymm hc2_bd.2 hc2_ge1
          have hk2_eq : k.2.1 = 0 := (b9_cos12_eq_one_iff k.2.1).mp hc2_eq1
          have hc1_eq : c1 = r := by
            have : 2 * c1 + 1 = 1 + Real.sqrt 3 := by rw [hc2_eq1] at hmain; linarith
            dsimp [r]; linarith
          rcases (b9_cos12_eq_sqrt3_div2_iff k.1).mp hc1_eq with hk1_val | hk1_val
          · have hk_eq : k = (1, 0, 0) := Prod.ext hk1_val (Prod.ext hk2_eq hk3)
            rw [hk_eq]; simp
          · have hk_eq : k = (11, 0, 0) := Prod.ext hk1_val (Prod.ext hk2_eq hk3)
            rw [hk_eq]; simp
        · have hc2_le : c2 ≤ r := b9_cos12_le_sqrt3_div2 hk2
          have hmain : c2 * (c1 + 1) + c1 = 1 + Real.sqrt 3 := by
            rw [hc3_eq1] at hsum_eq; linarith
          have hbd : 1 + Real.sqrt 3 ≤ r + (r + 1) * c1 := by
            calc 1 + Real.sqrt 3 = c2 * (c1 + 1) + c1 := hmain.symm
              _ ≤ r * (c1 + 1) + c1 := by nlinarith
              _ = r + (r + 1) * c1 := by ring
          have hc1_ge1 : 1 ≤ c1 := by
            by_contra hlt
            push Not at hlt
            have : r + (r + 1) * c1 < r + (r + 1) * 1 := by nlinarith
            have hrhs : r + (r + 1) * 1 = 1 + Real.sqrt 3 := by dsimp [r]; ring
            linarith
          have hc1_eq1 : c1 = 1 := le_antisymm hc1_bd.2 hc1_ge1
          have hk1_eq : k.1 = 0 := (b9_cos12_eq_one_iff k.1).mp hc1_eq1
          have hc2_eq : c2 = r := by
            have : 2 * c2 + 1 = 1 + Real.sqrt 3 := by rw [hc1_eq1] at hmain; linarith
            dsimp [r]; linarith
          rcases (b9_cos12_eq_sqrt3_div2_iff k.2.1).mp hc2_eq with hk2_val | hk2_val
          · have hk_eq : k = (0, 1, 0) := Prod.ext hk1_eq (Prod.ext hk2_val hk3)
            rw [hk_eq]; simp
          · have hk_eq : k = (0, 11, 0) := Prod.ext hk1_eq (Prod.ext hk2_val hk3)
            rw [hk_eq]; simp
      · have hc3_abs : |c3| ≤ r := b9_cos6_abs_le_sqrt3_div2 hk3
        have habs12 : |c1 + c2| ≤ 1 + c1 * c2 := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
        have hmul_c3 : c3 * (c1 + c2) ≤ r * (1 + c1 * c2) := by
          calc c3 * (c1 + c2) ≤ |c3 * (c1 + c2)| := le_abs_self _
            _ = |c3| * |c1 + c2| := abs_mul _ _
            _ ≤ r * (1 + c1 * c2) := mul_le_mul hc3_abs habs12 (abs_nonneg _) hr_pos.le
        have h1c1c2 : c1 * c2 ≤ 1 := by nlinarith
        have hchain : 1 + Real.sqrt 3 ≤ r + (1 + r) * (c1 * c2) := by
          calc 1 + Real.sqrt 3 = c1 * c2 + c1 * c3 + c2 * c3 := hsum_eq.symm
            _ = c1 * c2 + c3 * (c1 + c2) := by ring
            _ ≤ c1 * c2 + r * (1 + c1 * c2) := by linarith [hmul_c3]
            _ = r + (1 + r) * (c1 * c2) := by ring
        have hc12_eq : c1 * c2 = 1 := by
          have hge : 1 ≤ c1 * c2 := by
            by_contra hlt
            push Not at hlt
            have : r + (1 + r) * (c1 * c2) < r + (1 + r) * 1 := by nlinarith
            have hrhs : r + (1 + r) * 1 = 1 + Real.sqrt 3 := by dsimp [r]; ring
            linarith
          exact le_antisymm h1c1c2 hge
        rcases b9_prod_one_from_unit hc1 hc2 hc12_eq with ⟨hc1_1, hc2_1⟩ | ⟨hc1_m1, hc2_m1⟩
        · have hk1_eq : k.1 = 0 := (b9_cos12_eq_one_iff k.1).mp hc1_1
          have hk2_eq : k.2.1 = 0 := (b9_cos12_eq_one_iff k.2.1).mp hc2_1
          have hc3_eq : c3 = r := by
            rw [hc1_1, hc2_1] at hsum_eq
            dsimp [r]; linarith
          have hk3_eq : k.2.2 = 1 := (b9_cos6_eq_sqrt3_div2_iff k.2.2).mp hc3_eq
          have hk_eq : k = (0, 0, 1) := Prod.ext hk1_eq (Prod.ext hk2_eq hk3_eq)
          rw [hk_eq]; simp
        · have hk1_eq : k.1 = 6 := (b9_cos12_eq_neg_one_iff k.1).mp hc1_m1
          have hk2_eq : k.2.1 = 6 := (b9_cos12_eq_neg_one_iff k.2.1).mp hc2_m1
          have hc3_eq : c3 = -r := by
            rw [hc1_m1, hc2_m1] at hsum_eq
            dsimp [r]; linarith
          have hk3_eq : k.2.2 = 5 := (b9_cos6_eq_neg_sqrt3_div2_iff k.2.2).mp hc3_eq
          have hk_eq : k = (6, 6, 5) := Prod.ext hk1_eq (Prod.ext hk2_eq hk3_eq)
          rw [hk_eq]; simp
    · intro hmem
      apply heig_iff.mpr
      have h12_0 : b9_cos12Val (0 : Fin 12) = 1 := by rw [b9_cos12_exact]
      have h12_1 : b9_cos12Val (1 : Fin 12) = Real.sqrt 3 / 2 := by rw [b9_cos12_exact]
      have h12_6 : b9_cos12Val (6 : Fin 12) = -1 := by rw [b9_cos12_exact]
      have h12_11 : b9_cos12Val (11 : Fin 12) = Real.sqrt 3 / 2 := by rw [b9_cos12_exact]
      have h6_0 : b9_cos6Val (0 : Fin 6) = 1 := by rw [b9_cos6_eq_cos12, b9_cos12_exact]
      have h6_1 : b9_cos6Val (1 : Fin 6) = Real.sqrt 3 / 2 := by rw [b9_cos6_eq_cos12, b9_cos12_exact]
      have h6_5 : b9_cos6Val (5 : Fin 6) = -(Real.sqrt 3 / 2) := by
        rw [b9_cos6_eq_cos12, b9_cos12_exact]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
      · dsimp [c1, c2, c3]; rw [h12_0, h6_1]; ring
      · dsimp [c1, c2, c3]; rw [h12_0, h12_1, h6_0]; ring
      · dsimp [c1, c2, c3]; rw [h12_0, h12_11, h6_0]; ring
      · dsimp [c1, c2, c3]; rw [h12_1, h12_0, h6_0]; ring
      · dsimp [c1, c2, c3]; rw [h12_6, h6_5]; ring
      · dsimp [c1, c2, c3]; rw [h12_11, h12_0, h6_0]; ring
  · intro k
    let c1 := Real.cos (2 * Real.pi * (k.1.val : ℝ) / 12)
    let c2 := Real.cos (2 * Real.pi * (k.2.1.val : ℝ) / 12)
    let c3 := Real.cos (2 * Real.pi * (k.2.2.val : ℝ) / 12)
    have hc1_bd := abs_le.mp (Real.abs_cos_le_one (2 * Real.pi * (k.1.val : ℝ) / 12))
    have hc2_bd := abs_le.mp (Real.abs_cos_le_one (2 * Real.pi * (k.2.1.val : ℝ) / 12))
    have hc3_bd := abs_le.mp (Real.abs_cos_le_one (2 * Real.pi * (k.2.2.val : ℝ) / 12))
    have hid : 2 * (1 + c1 * c2 + c1 * c3 + c2 * c3) =
        (1 + c1) * (1 + c2) * (1 + c3) + (1 - c1) * (1 - c2) * (1 - c3) := by ring
    have hp1 : 0 ≤ (1 + c1) * (1 + c2) * (1 + c3) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    have hp2 : 0 ≤ (1 - c1) * (1 - c2) * (1 - c3) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    have hge_neg1 : -1 ≤ c1 * c2 + c1 * c3 + c2 * c3 := by linarith
    unfold fccWalkEig
    dsimp [c1, c2, c3] at hge_neg1 ⊢
    linarith

private lemma b9_sahaFactorCosmo_pos {A t : ℝ} (hA : 0 < A) (ht : 0 < t) :
    0 < sahaFactorCosmo A t := by
  unfold sahaFactorCosmo
  positivity

private lemma b9_gammaThomson_pos {sigma_T c_n A_saha t : ℝ}
    (hsig : 0 < sigma_T) (hcn : 0 < c_n) (hA : 0 < A_saha) (ht : 0 < t) :
    0 < gammaThomson sigma_T c_n A_saha t := by
  have hs_pos : 0 < sahaFactorCosmo A_saha t := b9_sahaFactorCosmo_pos hA ht
  have hden_pos : 0 < 1 + Real.sqrt (1 + 4 / sahaFactorCosmo A_saha t) := by
    have hsq : 0 ≤ Real.sqrt (1 + 4 / sahaFactorCosmo A_saha t) := Real.sqrt_nonneg _
    linarith
  have hxe_pos : 0 < xeSaha (sahaFactorCosmo A_saha t) := by
    unfold xeSaha
    exact div_pos (by norm_num) hden_pos
  unfold gammaThomson
  positivity

private lemma b9_gammaThomson_contOn {sigma_T c_n A_saha : ℝ} (hA : 0 < A_saha) :
    ContinuousOn (gammaThomson sigma_T c_n A_saha) (Set.Ioi (0 : ℝ)) := by
  have hs_cont : ContinuousOn (sahaFactorCosmo A_saha) (Set.Ioi (0 : ℝ)) := by
    unfold sahaFactorCosmo
    have h1 : ContinuousOn (fun t : ℝ => t ^ (-(3 : ℝ) / 2)) (Set.Ioi (0 : ℝ)) :=
      continuousOn_id.rpow_const fun t ht => Or.inl (ne_of_gt ht)
    have h2 : ContinuousOn (fun t : ℝ => Real.exp (-1 / t)) (Set.Ioi (0 : ℝ)) :=
      (continuousOn_const.div continuousOn_id fun t ht => ne_of_gt ht).rexp
    exact (continuousOn_const.mul h1).mul h2
  have hs_pos : ∀ t ∈ Set.Ioi (0 : ℝ), 0 < sahaFactorCosmo A_saha t := fun t ht =>
    b9_sahaFactorCosmo_pos hA ht
  have hinner : ContinuousOn (fun t : ℝ => 1 + 4 / sahaFactorCosmo A_saha t) (Set.Ioi (0 : ℝ)) :=
    continuousOn_const.add (continuousOn_const.div hs_cont fun t ht => (hs_pos t ht).ne')
  have hden : ContinuousOn (fun t : ℝ => 1 + Real.sqrt (1 + 4 / sahaFactorCosmo A_saha t))
      (Set.Ioi (0 : ℝ)) :=
    continuousOn_const.add (Real.continuous_sqrt.comp_continuousOn hinner)
  have hxe : ContinuousOn (fun t : ℝ => xeSaha (sahaFactorCosmo A_saha t)) (Set.Ioi (0 : ℝ)) := by
    unfold xeSaha
    exact continuousOn_const.div hden fun t ht => by
      have : 0 ≤ Real.sqrt (1 + 4 / sahaFactorCosmo A_saha t) := Real.sqrt_nonneg _
      linarith
  unfold gammaThomson
  exact (continuousOn_const.mul (continuousOn_id.pow 3)).mul hxe

/-- **Block 9 (`CRY-514`):** Exact `HasDerivAt` FTC `d/dt tau_CMB = gammaThomson` and strict
monotonicity of `tau_CMB` for `0 < sigma_T, c_n, A_saha, t_start` and `t_start ≤ t₁ < t₂`
(complementing upstream non-strict monotonicity with the FTC derivative). -/
theorem tau_CMB_hasDerivAt_and_mono
    (sigma_T c_n A_saha t_start : ℝ)
    (hsig : 0 < sigma_T) (hcn : 0 < c_n) (hA : 0 < A_saha) (ht0 : 0 < t_start) :
    (∀ t : ℝ, t_start ≤ t →
      HasDerivAt (fun u => tau_CMB sigma_T c_n A_saha t_start u)
        (gammaThomson sigma_T c_n A_saha t) t) ∧
    (∀ t₁ t₂ : ℝ, t_start ≤ t₁ → t₁ < t₂ →
      tau_CMB sigma_T c_n A_saha t_start t₁ < tau_CMB sigma_T c_n A_saha t_start t₂) := by
  have hcont := b9_gammaThomson_contOn (sigma_T := sigma_T) (c_n := c_n) hA
  refine ⟨?_, ?_⟩
  · intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le ht0 ht
    have hint : IntervalIntegrable (gammaThomson sigma_T c_n A_saha) volume t_start t := by
      refine (hcont.mono ?_).intervalIntegrable
      intro x hx
      rw [Set.uIcc_of_le ht] at hx
      exact lt_of_lt_of_le ht0 hx.1
    have hmeas : StronglyMeasurableAtFilter (gammaThomson sigma_T c_n A_saha) (𝓝 t) :=
      ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi hcont t ht_pos
    have hc_at : ContinuousAt (gammaThomson sigma_T c_n A_saha) t :=
      hcont.continuousAt (isOpen_Ioi.mem_nhds ht_pos)
    exact intervalIntegral.integral_hasDerivAt_right hint hmeas hc_at
  · intro t1 t2 hle hlt
    have hint12 : IntervalIntegrable (gammaThomson sigma_T c_n A_saha) volume t1 t2 := by
      refine (hcont.mono ?_).intervalIntegrable
      intro t ht
      rw [Set.uIcc_of_le hlt.le] at ht
      exact lt_of_lt_of_le (lt_of_lt_of_le ht0 hle) ht.1
    have hint01 : IntervalIntegrable (gammaThomson sigma_T c_n A_saha) volume t_start t1 := by
      refine (hcont.mono ?_).intervalIntegrable
      intro t ht
      rw [Set.uIcc_of_le hle] at ht
      exact lt_of_lt_of_le ht0 ht.1
    have hpos_on : ∀ t ∈ Set.Ioo t1 t2, 0 < gammaThomson sigma_T c_n A_saha t := fun t ht =>
      b9_gammaThomson_pos hsig hcn hA (lt_of_lt_of_le (lt_of_lt_of_le ht0 hle) ht.1.le)
    have htau12 : 0 < tau_CMB sigma_T c_n A_saha t1 t2 :=
      intervalIntegral.intervalIntegral_pos_of_pos_on hint12 hpos_on hlt
    have hadd := intervalIntegral.integral_add_adjacent_intervals hint01 hint12
    change tau_CMB sigma_T c_n A_saha t_start t1 + tau_CMB sigma_T c_n A_saha t1 t2 =
      tau_CMB sigma_T c_n A_saha t_start t2 at hadd
    linarith

end Block9

/-! ## §10 (`CRY-453`): Isotropic Einstein Linearization Derivative & `U_walk3` Bloch Group Velocity -/

section Block10

open Reached.SchwarzschildAndEinstein
open Reached.HorizonInversionAndLatticeTurnaround

/-- **Block 10 (`CRY-453`, Part 1):** Proves `einsteinTT_lin 1 U' U'' r` at `N = 1` is the exact
`ε = 0` Fréchet derivative of `einsteinTT_iso (1 - ε U) (-ε U') (-ε U'') (1 + ε U) (ε U') (ε U'') r`. -/
theorem einsteinTT_lin_is_frechet_deriv (U U' U'' r : ℝ) (hr : r ≠ 0) :
    HasDerivAt
      (fun ε : ℝ => einsteinTT_iso (1 - ε * U) (-ε * U') (-ε * U'')
        (1 + ε * U) (ε * U') (ε * U'') r)
      (einsteinTT_lin 1 U' U'' r) 0 := by
  let g1 : ℝ → ℝ := fun ε => -((1 - ε * U) ^ 2 / (1 + ε * U) ^ 4)
  let g2 : ℝ → ℝ := fun ε =>
    2 * (1 + ε * U) * (ε * U'') - (ε * U') ^ 2 + (4 / r) * (1 + ε * U) * (ε * U')
  have hN : HasDerivAt (fun ε : ℝ => 1 - ε * U) (-U) 0 := by
    have h := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub ((hasDerivAt_id (0 : ℝ)).mul_const U)
    exact h.congr_deriv (by ring)
  have hB : HasDerivAt (fun ε : ℝ => 1 + ε * U) U 0 := by
    have h := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).add ((hasDerivAt_id (0 : ℝ)).mul_const U)
    exact h.congr_deriv (by ring)
  have hg1_raw := ((hN.pow 2).div (hB.pow 4) (by norm_num)).neg
  have hB' : HasDerivAt (fun ε : ℝ => ε * U') U' 0 := by
    have h := (hasDerivAt_id (0 : ℝ)).mul_const U'
    exact h.congr_deriv (by ring)
  have hB'' : HasDerivAt (fun ε : ℝ => ε * U'') U'' 0 := by
    have h := (hasDerivAt_id (0 : ℝ)).mul_const U''
    exact h.congr_deriv (by ring)
  have ht1 := (hB.const_mul 2).mul hB''
  have ht2 := hB'.pow 2
  have ht3 := (hB.const_mul (4 / r)).mul hB'
  have hg2 : HasDerivAt g2 (2 * U'' + (4 / r) * U') 0 := by
    have h := (ht1.sub ht2).add ht3
    exact h.congr_deriv (by simp)
  have hprod : HasDerivAt (fun ε => g1 ε * g2 ε) (einsteinTT_lin 1 U' U'' r) 0 := by
    change HasDerivAt (fun ε => -((1 - ε * U) ^ 2 / (1 + ε * U) ^ 4) * g2 ε)
      (einsteinTT_lin 1 U' U'' r) 0
    refine (hg1_raw.mul hg2).congr_deriv ?_
    dsimp [g2]
    unfold einsteinTT_lin lap3Radial
    simp; ring
  have hN_ev : ∀ᶠ ε in 𝓝 (0 : ℝ), 1 - ε * U ≠ 0 :=
    hN.continuousAt.eventually_ne (by norm_num)
  have hB_ev : ∀ᶠ ε in 𝓝 (0 : ℝ), 1 + ε * U ≠ 0 :=
    hB.continuousAt.eventually_ne (by norm_num)
  have hev : (fun ε : ℝ => einsteinTT_iso (1 - ε * U) (-ε * U') (-ε * U'')
        (1 + ε * U) (ε * U') (ε * U'') r) =ᶠ[𝓝 (0 : ℝ)] (fun ε => g1 ε * g2 ε) := by
    filter_upwards [hN_ev, hB_ev] with ε hN0 hB0
    unfold einsteinTT_iso ricciScalar_iso ricciTT_iso ricciRR_iso ricciThTh_iso
    dsimp [g1, g2]
    field_simp [hN0, hB0, hr]
    ring
  exact hprod.congr_of_eventuallyEq hev

theorem u_walk3_charpoly_and_group_velocity (N k : ℝ) (hN : |N| ≤ 1) :
    (∀ z : ℂ,
      Matrix.det (z • (1 : Matrix (Fin 3) (Fin 3) ℂ) - U_walk3 N k) =
        (z + 1) * (z ^ 2 - 2 * ((1 - 2 * N ^ 2 * Real.sin (k / 2) ^ 2 : ℝ) : ℂ) * z + 1)) ∧
    Matrix.det
        (Complex.exp (Complex.I * ((2 * Real.arcsin (N * Real.sin (k / 2)) : ℝ) : ℂ)) •
          (1 : Matrix (Fin 3) (Fin 3) ℂ) - U_walk3 N k) = 0 ∧
    (|N| < 1 →
      HasDerivAt (fun k' : ℝ => 2 * Real.arcsin (N * Real.sin (k' / 2)))
        (N * Real.cos (k / 2) / Real.sqrt (1 - N ^ 2 * Real.sin (k / 2) ^ 2)) k) := by
  have hW := E1Walk3_Unitarity_BlochDispersion_And_HorizonTurnaround.2.1 N k
  have hcos_k : 1 - Real.cos k = 2 * Real.sin (k / 2) ^ 2 := by
    have hk2 : k = 2 * (k / 2) := by ring
    conv_lhs => rw [hk2, Real.cos_two_mul]
    rw [show (1 : ℝ) = Real.sin (k / 2) ^ 2 + Real.cos (k / 2) ^ 2 from
      (Real.sin_sq_add_cos_sq (k / 2)).symm]
    ring
  refine ⟨?_, ?_, ?_⟩
  · intro z
    have hcp := (hW 0 hN).1 z
    have hdet_neg :
        Matrix.det (z • (1 : Matrix (Fin 3) (Fin 3) ℂ) - U_walk3 N k) =
          -Matrix.det (U_walk3 N k - z • (1 : Matrix (Fin 3) (Fin 3) ℂ)) := by
      have hneg := Matrix.det_neg (U_walk3 N k - z • (1 : Matrix (Fin 3) (Fin 3) ℂ))
      rw [Fintype.card_fin] at hneg
      have hmat : -(U_walk3 N k - z • (1 : Matrix (Fin 3) (Fin 3) ℂ)) =
          z • (1 : Matrix (Fin 3) (Fin 3) ℂ) - U_walk3 N k := by abel
      rw [hmat] at hneg
      rw [hneg]
      norm_num
    rw [hdet_neg, hcp, hcos_k]
    push_cast
    ring
  · let E : ℝ := 2 * Real.arcsin (N * Real.sin (k / 2))
    have hu_abs : |N * Real.sin (k / 2)| ≤ 1 := by
      rw [abs_mul]
      calc |N| * |Real.sin (k / 2)| ≤ 1 * 1 :=
            mul_le_mul hN (Real.abs_sin_le_one _) (abs_nonneg _) (by norm_num)
        _ = 1 := mul_one 1
    have hu_bd := abs_le.mp hu_abs
    have hsinE : Real.sin (E / 2) ^ 2 = N ^ 2 * Real.sin (k / 2) ^ 2 := by
      dsimp [E]
      rw [show 2 * Real.arcsin (N * Real.sin (k / 2)) / 2 = Real.arcsin (N * Real.sin (k / 2)) by ring,
        Real.sin_arcsin hu_bd.1 hu_bd.2]
      ring
    have hiff := (hW E hN).2
    have hdet0 : Matrix.det (U_walk3 N k - Complex.exp (Complex.I * (E : ℂ)) • 1) = 0 := by
      rw [hiff.1]
      right
      exact hiff.2.1.mpr hsinE
    have hneg := Matrix.det_neg (U_walk3 N k - Complex.exp (Complex.I * (E : ℂ)) • 1)
    rw [Fintype.card_fin] at hneg
    have hmat : -(U_walk3 N k - Complex.exp (Complex.I * (E : ℂ)) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) =
        Complex.exp (Complex.I * (E : ℂ)) • 1 - U_walk3 N k := by abel
    rw [hmat, hdet0] at hneg
    simpa [E] using hneg
  · intro hNlt
    have hk_half : HasDerivAt (fun k' : ℝ => k' / 2) (1 / 2) k := (hasDerivAt_id k).div_const 2
    have hsin : HasDerivAt (fun k' : ℝ => Real.sin (k' / 2)) (Real.cos (k / 2) * (1 / 2)) k :=
      hk_half.sin
    have hNsin : HasDerivAt (fun k' : ℝ => N * Real.sin (k' / 2)) (N * (Real.cos (k / 2) * (1 / 2))) k :=
      hsin.const_mul N
    have hu_lt1 : |N * Real.sin (k / 2)| < 1 := by
      rw [abs_mul]
      calc |N| * |Real.sin (k / 2)| ≤ |N| * 1 :=
            mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)
        _ < 1 := by linarith
    have hu_bd := abs_lt.mp hu_lt1
    have harc0 := (Real.hasDerivAt_arcsin hu_bd.1.ne' hu_bd.2.ne).scomp k hNsin
    change HasDerivAt (fun k' : ℝ => Real.arcsin (N * Real.sin (k' / 2)))
      ((N * (Real.cos (k / 2) * (1 / 2))) * (1 / Real.sqrt (1 - (N * Real.sin (k / 2)) ^ 2))) k at harc0
    refine (harc0.const_mul 2).congr_deriv ?_
    rw [show (N * Real.sin (k / 2)) ^ 2 = N ^ 2 * Real.sin (k / 2) ^ 2 by ring]
    ring

end Block10

/-! ## §11 (`CRY-446`): Full-Space Two-Mode Squeezed Vacuum (`tmsVacTT`) & Planck Weights -/

section Block11

open Reached.Photon
open Reached.UnruhEffect

/-- Exact two-mode squeezed Minkowski vacuum state on `TTPhotonFock`:
`tmsVacTT r n1 n2 = delta_{n1, n2} (cosh r)^(-1) (-tanh r)^n1`. (`reading/established`) -/
noncomputable def tmsVacTT (r : ℝ) : TTPhotonFock :=
  fun n1 n2 => if n1 = n2 then (((Real.cosh r)⁻¹ * (-Real.tanh r) ^ n1 : ℝ) : ℂ) else 0

theorem tmsVacTT_annihilated_norm_and_planck :
    (∀ r : ℝ, bogoRightTT r (tmsVacTT r) = 0 ∧ bogoLeftTT r (tmsVacTT r) = 0) ∧
    (∀ (r : ℝ) (M : ℕ),
      fockTTInner M (tmsVacTT r) (tmsVacTT r) =
        ((1 - (Real.tanh r) ^ (2 * (M + 1)) : ℝ) : ℂ)) ∧
    (∀ (a ω : ℝ), 0 < a → 0 < ω → ∀ (n : ℕ),
      let r := unruhSqueezeParam a ω
      let x := Real.exp (-2 * Real.pi * ω / a)
      ‖tmsVacTT r n n‖ ^ 2 = (1 - x) * x ^ n) := by
  refine ⟨?_, ?_, ?_⟩
  · intro r
    have hch_ne : Real.cosh r ≠ 0 := (Real.cosh_pos r).ne'
    have htanh_rel : Real.sinh r * (Real.cosh r)⁻¹ = Real.tanh r := by
      rw [Real.tanh_eq_sinh_div_cosh]; ring
    constructor
    · funext n1 n2
      change (Real.cosh r : ℂ) * aTT 0 (tmsVacTT r) n1 n2 +
          (Real.sinh r : ℂ) * aDagTT 1 (tmsVacTT r) n1 n2 = 0
      cases n2 with
      | zero =>
        simp [aTT, aDagTT, tmsVacTT]
      | succ k =>
        by_cases hk : k = n1
        · subst hk
          simp only [aTT, aDagTT, tmsVacTT, ↓reduceIte]
          have hreal : Real.cosh r * (Real.sqrt ((k + 1 : ℕ) : ℝ) *
                ((Real.cosh r)⁻¹ * (-Real.tanh r) ^ (k + 1))) +
              Real.sinh r * (Real.sqrt ((k + 1 : ℕ) : ℝ) *
                ((Real.cosh r)⁻¹ * (-Real.tanh r) ^ k)) = 0 := by
            calc Real.cosh r * (Real.sqrt ((k + 1 : ℕ) : ℝ) *
                    ((Real.cosh r)⁻¹ * (-Real.tanh r) ^ (k + 1))) +
                  Real.sinh r * (Real.sqrt ((k + 1 : ℕ) : ℝ) *
                    ((Real.cosh r)⁻¹ * (-Real.tanh r) ^ k))
                = Real.sqrt ((k + 1 : ℕ) : ℝ) * (-Real.tanh r) ^ k *
                    ((Real.cosh r * (Real.cosh r)⁻¹) * (-Real.tanh r) +
                      Real.sinh r * (Real.cosh r)⁻¹) := by rw [pow_succ]; ring
              _ = Real.sqrt ((k + 1 : ℕ) : ℝ) * (-Real.tanh r) ^ k *
                    (1 * (-Real.tanh r) + Real.tanh r) := by
                    rw [mul_inv_cancel₀ hch_ne, htanh_rel]
              _ = 0 := by ring
          exact_mod_cast hreal
        · have h2 : n1 ≠ k := fun h => hk h.symm
          simp [aTT, aDagTT, tmsVacTT, h2]
    · funext n1 n2
      change (Real.cosh r : ℂ) * aTT 1 (tmsVacTT r) n1 n2 +
          (Real.sinh r : ℂ) * aDagTT 0 (tmsVacTT r) n1 n2 = 0
      cases n1 with
      | zero =>
        simp [aTT, aDagTT, tmsVacTT]
      | succ k =>
        by_cases hk : k = n2
        · subst hk
          simp only [aTT, aDagTT, tmsVacTT, ↓reduceIte]
          have hreal : Real.cosh r * (Real.sqrt ((k + 1 : ℕ) : ℝ) *
                ((Real.cosh r)⁻¹ * (-Real.tanh r) ^ (k + 1))) +
              Real.sinh r * (Real.sqrt ((k + 1 : ℕ) : ℝ) *
                ((Real.cosh r)⁻¹ * (-Real.tanh r) ^ k)) = 0 := by
            calc Real.cosh r * (Real.sqrt ((k + 1 : ℕ) : ℝ) *
                    ((Real.cosh r)⁻¹ * (-Real.tanh r) ^ (k + 1))) +
                  Real.sinh r * (Real.sqrt ((k + 1 : ℕ) : ℝ) *
                    ((Real.cosh r)⁻¹ * (-Real.tanh r) ^ k))
                = Real.sqrt ((k + 1 : ℕ) : ℝ) * (-Real.tanh r) ^ k *
                    ((Real.cosh r * (Real.cosh r)⁻¹) * (-Real.tanh r) +
                      Real.sinh r * (Real.cosh r)⁻¹) := by rw [pow_succ]; ring
              _ = Real.sqrt ((k + 1 : ℕ) : ℝ) * (-Real.tanh r) ^ k *
                    (1 * (-Real.tanh r) + Real.tanh r) := by
                    rw [mul_inv_cancel₀ hch_ne, htanh_rel]
              _ = 0 := by ring
          exact_mod_cast hreal
        · have h2 : k ≠ n2 := hk
          simp [aTT, aDagTT, tmsVacTT, h2]
  · intro r M
    have hch_ne : Real.cosh r ≠ 0 := (Real.cosh_pos r).ne'
    have hch2_sub : Real.cosh r ^ 2 - Real.sinh r ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq r
    have h_one_sub : 1 - Real.tanh r ^ 2 = (Real.cosh r)⁻¹ ^ 2 := by
      rw [Real.tanh_eq_sinh_div_cosh]
      field_simp [hch_ne]
      linear_combination hch2_sub
    have htanh_sq_ne1 : Real.tanh r ^ 2 ≠ 1 := by
      intro heq
      have h0 : (Real.cosh r)⁻¹ ^ 2 = 0 := by linarith
      exact (pow_ne_zero 2 (inv_ne_zero hch_ne)) h0
    have hdiag : ∀ n1 n2 : ℕ, star (tmsVacTT r n1 n2) * tmsVacTT r n1 n2 =
        if n1 = n2 then (((Real.cosh r)⁻¹ ^ 2 * (Real.tanh r ^ 2) ^ n1 : ℝ) : ℂ) else 0 := by
      intro n1 n2
      by_cases h : n1 = n2
      · subst h
        have hreal : ((Real.cosh r)⁻¹ * (-Real.tanh r) ^ n1) *
              ((Real.cosh r)⁻¹ * (-Real.tanh r) ^ n1) =
            (Real.cosh r)⁻¹ ^ 2 * (Real.tanh r ^ 2) ^ n1 := by
          calc ((Real.cosh r)⁻¹ * (-Real.tanh r) ^ n1) *
                ((Real.cosh r)⁻¹ * (-Real.tanh r) ^ n1)
              = ((Real.cosh r)⁻¹) ^ 2 * ((-Real.tanh r) * (-Real.tanh r)) ^ n1 := by
                  rw [mul_pow]; ring
            _ = (Real.cosh r)⁻¹ ^ 2 * (Real.tanh r ^ 2) ^ n1 := by
                  rw [show (-Real.tanh r) * (-Real.tanh r) = Real.tanh r ^ 2 by ring]
        simp only [tmsVacTT, ↓reduceIte, Complex.star_def, Complex.conj_ofReal]
        exact_mod_cast hreal
      · simp [tmsVacTT, h]
    unfold fockTTInner
    simp_rw [hdiag]
    have hinner : ∀ n1 ∈ Finset.range (M + 1),
        (∑ n2 ∈ Finset.range (M + 1),
          (if n1 = n2 then (((Real.cosh r)⁻¹ ^ 2 * (Real.tanh r ^ 2) ^ n1 : ℝ) : ℂ) else 0)) =
        (((Real.cosh r)⁻¹ ^ 2 * (Real.tanh r ^ 2) ^ n1 : ℝ) : ℂ) := by
      intro n1 hn1
      rw [Finset.sum_ite_eq]
      simp only [hn1, ↓reduceIte]
    rw [Finset.sum_congr rfl hinner]
    have hreal_sum : ∑ n1 ∈ Finset.range (M + 1), (Real.cosh r)⁻¹ ^ 2 * (Real.tanh r ^ 2) ^ n1 =
        1 - Real.tanh r ^ (2 * (M + 1)) := by
      rw [← Finset.mul_sum, geom_sum_eq htanh_sq_ne1 (M + 1), ← pow_mul]
      have hden : Real.tanh r ^ 2 - 1 = -((Real.cosh r)⁻¹ ^ 2) := by linarith
      have hch_inv2_ne : (Real.cosh r)⁻¹ ^ 2 ≠ 0 := pow_ne_zero 2 (inv_ne_zero hch_ne)
      rw [hden, div_neg, mul_neg, mul_div_cancel₀ _ hch_inv2_ne]
      ring
    exact_mod_cast hreal_sum
  · intro a ω ha hω n
    dsimp only
    let y : ℝ := Real.exp (-Real.pi * ω / a)
    have hy_pos : 0 < y := Real.exp_pos _
    have hy_lt1 : y < 1 := Real.exp_lt_one_iff.mpr (by
      have hpos : 0 < Real.pi * ω / a := by positivity
      linarith [show -Real.pi * ω / a = -(Real.pi * ω / a) by ring])
    have hy_Ioo : y ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith, hy_lt1⟩
    have hy2 : y ^ 2 = Real.exp (-2 * Real.pi * ω / a) := by
      dsimp only [y]; rw [sq, ← Real.exp_add]; congr 1; ring
    have htanh : Real.tanh (unruhSqueezeParam a ω) = y := Real.tanh_artanh hy_Ioo
    have hch : Real.cosh (unruhSqueezeParam a ω) = 1 / Real.sqrt (1 - y ^ 2) :=
      Real.cosh_artanh hy_Ioo
    have h1y2 : 0 < 1 - y ^ 2 := by nlinarith
    have hch_inv : (Real.cosh (unruhSqueezeParam a ω))⁻¹ = Real.sqrt (1 - y ^ 2) := by
      rw [hch, one_div, inv_inv]
    have hnorm : ‖tmsVacTT (unruhSqueezeParam a ω) n n‖ ^ 2 =
        ((Real.cosh (unruhSqueezeParam a ω))⁻¹ * (-Real.tanh (unruhSqueezeParam a ω)) ^ n) ^ 2 := by
      simp only [tmsVacTT, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [hnorm, mul_pow, hch_inv, Real.sq_sqrt h1y2.le, htanh,
      show ((-y) ^ n) ^ 2 = (y ^ 2) ^ n by
        rw [← pow_mul, mul_comm n 2, pow_mul, neg_sq]]
    rw [hy2]

end Block11


/-! ## §12 (`CRY-471`): Fast (No 120-Word Matrix `decide`) `W(A_4) ≃* Equiv.Perm (Fin 5)` Isomorphism via `fiveW5` -/

section Block12

open Physics.Billiard.Ten
open Physics.Billiard.WebMotion
open Physics.Tick.HalfDayWeakpair
open Reached.Z5AnarchyDW45EscapeAndBlochHorizonNoGo

/-- Five canonical `A_4` weights in `ℤ^8` satisfying `fiveW5 k.castSucc - fiveW5 k.succ = a4Simple k`. (`tower/ours`) -/
def fiveW5 : Fin 5 → (Fin 8 → ℤ)
  | 0 => ![2, 3, 4, 6, 4, 3, 2, 1]
  | 1 => ![0, 0, 0, 0, -1, 0, 0, 0]
  | 2 => ![0, 0, 0, 0, -1, -1, 0, 0]
  | 3 => ![0, 0, 0, 0, -1, -1, -1, 0]
  | 4 => ![0, 0, 0, 0, -1, -1, -1, -1]

/-- Adjacent transposition `s_k = Equiv.swap k (k + 1)` on `Fin 5`. (`reading/established`) -/
def s5Gen (k : Fin 4) : Equiv.Perm (Fin 5) :=
  Equiv.swap k.castSucc k.succ

/-- Homomorphism `List (Fin 4) → Equiv.Perm (Fin 5)` sending Coxeter words to permutations. (`reading/established`) -/
def permOfWordA4 (w : List (Fin 4)) : Equiv.Perm (Fin 5) :=
  w.foldr (fun k p => s5Gen k * p) 1

/-- Submonoid `W(A_4) <= GL_8(ℤ)` generated by the four simple `A_4` reflections. (`tower/ours`) -/
def wA4Submonoid : Submonoid (Matrix (Fin 8) (Fin 8) ℤ) :=
  Submonoid.closure (Set.range fun k : Fin 4 => reflMat8 (a4Simple k))

private lemma b12_fiveW5_inj : Function.Injective fiveW5 := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; revert hij; decide)

private lemma b12_reflMat8_fiveW5 (k : Fin 4) (j : Fin 5) :
    reflMat8 (a4Simple k) *ᵥ fiveW5 j = fiveW5 (s5Gen k j) := by
  rw [reflMat8_mulVec]
  fin_cases k <;> fin_cases j <;> simp only [s5Gen, Equiv.swap_apply_def] <;> decide

private lemma b12_fiveW5_sub (k : Fin 4) :
    fiveW5 k.castSucc - fiveW5 k.succ = a4Simple k := by
  fin_cases k <;> decide

private lemma b12_pair8_add_right (x y z : Fin 8 → ℤ) :
    pair8 x (y + z) = pair8 x y + pair8 x z := by
  simp only [pair8, Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_eight]
  ring

private lemma b12_pair8_sub_right (x y z : Fin 8 → ℤ) :
    pair8 x (y - z) = pair8 x y - pair8 x z := by
  simp only [pair8, Pi.sub_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_eight]
  ring

private lemma b12_pair8_smul_right (c : ℤ) (x y : Fin 8 → ℤ) :
    pair8 x (c • y) = c * pair8 x y := by
  simp only [pair8, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_eight]
  ring

private lemma b12_a4_cartan (i j : Fin 4) :
    pair8 (a4Simple i) (a4Simple j) =
      (![![2, -1, 0, 0], ![-1, 2, -1, 0], ![0, -1, 2, -1], ![0, 0, -1, 2]] :
        Fin 4 → Fin 4 → ℤ) i j := by
  fin_cases i <;> fin_cases j <;> decide

private lemma b12_a4_cartan_split (v : Fin 8 → ℤ) :
    ∃ (c : Fin 4 → ℤ) (u : Fin 8 → ℤ),
      (∀ k : Fin 4, pair8 (a4Simple k) u = 0) ∧
      (5 : ℤ) • v = u + c 0 • a4Simple 0 + c 1 • a4Simple 1 + c 2 • a4Simple 2 + c 3 • a4Simple 3 := by
  let b : Fin 4 → ℤ := fun k => pair8 (a4Simple k) v
  let c : Fin 4 → ℤ :=
    ![4 * b 0 + 3 * b 1 + 2 * b 2 + b 3,
      3 * b 0 + 6 * b 1 + 4 * b 2 + 2 * b 3,
      2 * b 0 + 4 * b 1 + 6 * b 2 + 3 * b 3,
      b 0 + 2 * b 1 + 3 * b 2 + 4 * b 3]
  let u : Fin 8 → ℤ :=
    (5 : ℤ) • v - (c 0 • a4Simple 0 + c 1 • a4Simple 1 + c 2 • a4Simple 2 + c 3 • a4Simple 3)
  refine ⟨c, u, ?_, ?_⟩
  · intro k
    dsimp [u]
    rw [b12_pair8_sub_right, b12_pair8_smul_right,
      b12_pair8_add_right, b12_pair8_add_right, b12_pair8_add_right,
      b12_pair8_smul_right, b12_pair8_smul_right, b12_pair8_smul_right, b12_pair8_smul_right]
    rw [b12_a4_cartan k 0, b12_a4_cartan k 1, b12_a4_cartan k 2, b12_a4_cartan k 3]
    dsimp [c, b]
    fin_cases k <;> simp <;> ring
  · ext i
    simp [u]
    ring

private lemma b12_wA4Submonoid_fixes_orth {M : Matrix (Fin 8) (Fin 8) ℤ}
    (hM : M ∈ wA4Submonoid) (u : Fin 8 → ℤ) (hu : ∀ k : Fin 4, pair8 (a4Simple k) u = 0) :
    M *ᵥ u = u := by
  induction hM using Submonoid.closure_induction with
  | mem _ hk =>
    rcases hk with ⟨k, rfl⟩
    rw [reflMat8_mulVec]
    unfold reflRoot8
    rw [hu k, zero_smul, sub_zero]
  | one => simp
  | mul A B _ _ ha hb => rw [← Matrix.mulVec_mulVec, hb, ha]

private lemma b12_evalWordMatA4_append (w₁ w₂ : List (Fin 4)) :
    evalWordMatA4 (w₁ ++ w₂) = evalWordMatA4 w₁ * evalWordMatA4 w₂ := by
  induction w₁ with
  | nil => simp [evalWordMatA4]
  | cons k ks ih =>
    change mulMat8 (reflMat8 (a4Simple k)) (evalWordMatA4 (ks ++ w₂)) =
      mulMat8 (reflMat8 (a4Simple k)) (evalWordMatA4 ks) * evalWordMatA4 w₂
    rw [mulMat8_eq_mul, mulMat8_eq_mul, ih, mul_assoc]

private lemma b12_permOfWordA4_append (w₁ w₂ : List (Fin 4)) :
    permOfWordA4 (w₁ ++ w₂) = permOfWordA4 w₁ * permOfWordA4 w₂ := by
  induction w₁ with
  | nil => simp [permOfWordA4]
  | cons k ks ih =>
    change s5Gen k * permOfWordA4 (ks ++ w₂) = (s5Gen k * permOfWordA4 ks) * permOfWordA4 w₂
    rw [ih, mul_assoc]

private lemma b12_mem_wA4Submonoid_iff_exists_word (M : Matrix (Fin 8) (Fin 8) ℤ) :
    M ∈ wA4Submonoid ↔ ∃ w : List (Fin 4), evalWordMatA4 w = M := by
  constructor
  · intro hM
    induction hM using Submonoid.closure_induction with
    | mem _ hk =>
      rcases hk with ⟨k, rfl⟩
      refine ⟨[k], ?_⟩
      simp [evalWordMatA4, mulMat8_eq_mul]
    | one => exact ⟨[], rfl⟩
    | mul A B _ _ ha hb =>
      rcases ha with ⟨w1, rfl⟩
      rcases hb with ⟨w2, rfl⟩
      exact ⟨w1 ++ w2, b12_evalWordMatA4_append w1 w2⟩
  · rintro ⟨w, rfl⟩
    induction w with
    | nil => exact wA4Submonoid.one_mem
    | cons k ks ih =>
      change mulMat8 (reflMat8 (a4Simple k)) (evalWordMatA4 ks) ∈ wA4Submonoid
      rw [mulMat8_eq_mul]
      exact wA4Submonoid.mul_mem (Submonoid.subset_closure ⟨k, rfl⟩) ih

private lemma b12_evalWordMatA4_fiveW5 (w : List (Fin 4)) (j : Fin 5) :
    evalWordMatA4 w *ᵥ fiveW5 j = fiveW5 (permOfWordA4 w j) := by
  induction w with
  | nil => simp [evalWordMatA4, permOfWordA4]
  | cons k ks ih =>
    change (mulMat8 (reflMat8 (a4Simple k)) (evalWordMatA4 ks)) *ᵥ fiveW5 j =
      fiveW5 ((s5Gen k * permOfWordA4 ks) j)
    rw [mulMat8_eq_mul, ← Matrix.mulVec_mulVec, ih, b12_reflMat8_fiveW5, Equiv.Perm.mul_apply]

private lemma b12_wA4Submonoid_exists_perm {M : Matrix (Fin 8) (Fin 8) ℤ} (hM : M ∈ wA4Submonoid) :
    ∃! p : Equiv.Perm (Fin 5), ∀ j : Fin 5, M *ᵥ fiveW5 j = fiveW5 (p j) := by
  obtain ⟨w, rfl⟩ := (b12_mem_wA4Submonoid_iff_exists_word M).mp hM
  refine ⟨permOfWordA4 w, fun j => b12_evalWordMatA4_fiveW5 w j, ?_⟩
  intro q hq
  refine Equiv.ext fun j => b12_fiveW5_inj ?_
  rw [← hq j, b12_evalWordMatA4_fiveW5]

private lemma b12_wA4Submonoid_ext_fiveW5 {M₁ M₂ : Matrix (Fin 8) (Fin 8) ℤ}
    (hM₁ : M₁ ∈ wA4Submonoid) (hM₂ : M₂ ∈ wA4Submonoid)
    (hfive : ∀ j : Fin 5, M₁ *ᵥ fiveW5 j = M₂ *ᵥ fiveW5 j) : M₁ = M₂ := by
  have ha4 : ∀ k : Fin 4, M₁ *ᵥ a4Simple k = M₂ *ᵥ a4Simple k := fun k => by
    rw [← b12_fiveW5_sub k, Matrix.mulVec_sub, Matrix.mulVec_sub,
      hfive k.castSucc, hfive k.succ]
  have hmulVec : ∀ v : Fin 8 → ℤ, M₁ *ᵥ v = M₂ *ᵥ v := fun v => by
    obtain ⟨c, u, hu, hsplit⟩ := b12_a4_cartan_split v
    have hu1 : M₁ *ᵥ u = u := b12_wA4Submonoid_fixes_orth hM₁ u hu
    have hu2 : M₂ *ᵥ u = u := b12_wA4Submonoid_fixes_orth hM₂ u hu
    have h5eq : (5 : ℤ) • (M₁ *ᵥ v) = (5 : ℤ) • (M₂ *ᵥ v) := by
      calc (5 : ℤ) • (M₁ *ᵥ v) = M₁ *ᵥ ((5 : ℤ) • v) := (Matrix.mulVec_smul M₁ 5 v).symm
        _ = M₁ *ᵥ (u + c 0 • a4Simple 0 + c 1 • a4Simple 1 + c 2 • a4Simple 2 + c 3 • a4Simple 3) := by
            rw [hsplit]
        _ = M₁ *ᵥ u + c 0 • (M₁ *ᵥ a4Simple 0) + c 1 • (M₁ *ᵥ a4Simple 1) +
            c 2 • (M₁ *ᵥ a4Simple 2) + c 3 • (M₁ *ᵥ a4Simple 3) := by
            simp only [Matrix.mulVec_add, Matrix.mulVec_smul]
        _ = M₂ *ᵥ u + c 0 • (M₂ *ᵥ a4Simple 0) + c 1 • (M₂ *ᵥ a4Simple 1) +
            c 2 • (M₂ *ᵥ a4Simple 2) + c 3 • (M₂ *ᵥ a4Simple 3) := by
            rw [hu1, hu2, ha4 0, ha4 1, ha4 2, ha4 3]
        _ = M₂ *ᵥ (u + c 0 • a4Simple 0 + c 1 • a4Simple 1 + c 2 • a4Simple 2 + c 3 • a4Simple 3) := by
            simp only [Matrix.mulVec_add, Matrix.mulVec_smul]
        _ = M₂ *ᵥ ((5 : ℤ) • v) := by rw [← hsplit]
        _ = (5 : ℤ) • (M₂ *ᵥ v) := Matrix.mulVec_smul M₂ 5 v
    ext i
    have hi := congrFun h5eq i
    change (5 : ℤ) * (M₁ *ᵥ v) i = (5 : ℤ) * (M₂ *ᵥ v) i at hi
    omega
  ext i j
  have hi := congrFun (hmulVec (Pi.single j (1 : ℤ))) i
  rw [Matrix.mulVec_single_one, Matrix.mulVec_single_one] at hi
  exact hi

private def b12_L0 : List (List (Fin 4)) := [[ ], [0]]
private def b12_L1 : List (List (Fin 4)) := [[ ], [1], [1, 0]]
private def b12_L2 : List (List (Fin 4)) := [[ ], [2], [2, 1], [2, 1, 0]]
private def b12_L3 : List (List (Fin 4)) := [[ ], [3], [3, 2], [3, 2, 1], [3, 2, 1, 0]]

private lemma b12_L0_fix {w : List (Fin 4)} (hw : w ∈ b12_L0) :
    permOfWordA4 w 2 = 2 ∧ permOfWordA4 w 3 = 3 ∧ permOfWordA4 w 4 = 4 := by
  simp only [b12_L0, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl <;> decide

private lemma b12_L1_fix {w : List (Fin 4)} (hw : w ∈ b12_L1) :
    permOfWordA4 w 3 = 3 ∧ permOfWordA4 w 4 = 4 := by
  simp only [b12_L1, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl <;> decide

private lemma b12_L2_fix {w : List (Fin 4)} (hw : w ∈ b12_L2) :
    permOfWordA4 w 4 = 4 := by
  simp only [b12_L2, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl <;> decide

private lemma b12_L3_hit (x : Fin 5) : ∃ w ∈ b12_L3, permOfWordA4 w x = 4 := by
  rcases fin5_cases x with rfl | rfl | rfl | rfl | rfl
  · exact ⟨[3, 2, 1, 0], by simp [b12_L3], by decide⟩
  · exact ⟨[3, 2, 1], by simp [b12_L3], by decide⟩
  · exact ⟨[3, 2], by simp [b12_L3], by decide⟩
  · exact ⟨[3], by simp [b12_L3], by decide⟩
  · exact ⟨[], by simp [b12_L3], by decide⟩

private lemma b12_L2_hit {x : Fin 5} (hx4 : x ≠ 4) : ∃ w ∈ b12_L2, permOfWordA4 w x = 3 := by
  rcases fin5_cases x with rfl | rfl | rfl | rfl | rfl
  · exact ⟨[2, 1, 0], by simp [b12_L2], by decide⟩
  · exact ⟨[2, 1], by simp [b12_L2], by decide⟩
  · exact ⟨[2], by simp [b12_L2], by decide⟩
  · exact ⟨[], by simp [b12_L2], by decide⟩
  · exact absurd rfl hx4

private lemma b12_L1_hit {x : Fin 5} (hx3 : x ≠ 3) (hx4 : x ≠ 4) :
    ∃ w ∈ b12_L1, permOfWordA4 w x = 2 := by
  rcases fin5_cases x with rfl | rfl | rfl | rfl | rfl
  · exact ⟨[1, 0], by simp [b12_L1], by decide⟩
  · exact ⟨[1], by simp [b12_L1], by decide⟩
  · exact ⟨[], by simp [b12_L1], by decide⟩
  · exact absurd rfl hx3
  · exact absurd rfl hx4

private lemma b12_L0_hit {x : Fin 5} (hx2 : x ≠ 2) (hx3 : x ≠ 3) (hx4 : x ≠ 4) :
    ∃ w ∈ b12_L0, permOfWordA4 w x = 1 := by
  rcases fin5_cases x with rfl | rfl | rfl | rfl | rfl
  · exact ⟨[0], by simp [b12_L0], by decide⟩
  · exact ⟨[], by simp [b12_L0], by decide⟩
  · exact absurd rfl hx2
  · exact absurd rfl hx3
  · exact absurd rfl hx4

private lemma b12_perm_apply_inv (q : Equiv.Perm (Fin 5)) (x : Fin 5) : q (q⁻¹ x) = x := by
  rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]

private lemma b12_mul_inv_hit {q u : Equiv.Perm (Fin 5)} {a : Fin 5} (hu : u (q⁻¹ a) = a) :
    (q * u⁻¹) a = a := by
  have hinv : u⁻¹ a = q⁻¹ a := by
    change u.symm a = q⁻¹ a
    exact u.symm_apply_eq.mpr hu.symm
  rw [Equiv.Perm.mul_apply, hinv, b12_perm_apply_inv]

private lemma b12_mul_inv_keep {q u : Equiv.Perm (Fin 5)} {y : Fin 5}
    (hq : q y = y) (hu : u y = y) : (q * u⁻¹) y = y := by
  have hinv : u⁻¹ y = y := by
    change u.symm y = y
    exact u.symm_apply_eq.mpr hu.symm
  rw [Equiv.Perm.mul_apply, hinv, hq]

private lemma b12_inv_ne {q : Equiv.Perm (Fin 5)} {a b : Fin 5}
    (hq : q b = b) (hab : a ≠ b) : q⁻¹ a ≠ b := fun h => by
  apply hab
  calc a = q (q⁻¹ a) := (b12_perm_apply_inv q a).symm
    _ = q b := by rw [h]
    _ = b := hq

private lemma b12_permOfWordA4_surjective (p : Equiv.Perm (Fin 5)) :
    ∃ w ∈ wA4_words120, permOfWordA4 w = p := by
  obtain ⟨w3, hw3, hpw3⟩ := b12_L3_hit (p⁻¹ 4)
  let q3 : Equiv.Perm (Fin 5) := p * (permOfWordA4 w3)⁻¹
  have hq3_4 : q3 4 = 4 := b12_mul_inv_hit hpw3
  obtain ⟨w2, hw2, hpw2⟩ := b12_L2_hit (b12_inv_ne hq3_4 (by decide : (3 : Fin 5) ≠ 4))
  let q2 : Equiv.Perm (Fin 5) := q3 * (permOfWordA4 w2)⁻¹
  have hq2_4 : q2 4 = 4 := b12_mul_inv_keep hq3_4 (b12_L2_fix hw2)
  have hq2_3 : q2 3 = 3 := b12_mul_inv_hit hpw2
  obtain ⟨w1, hw1, hpw1⟩ := b12_L1_hit
    (b12_inv_ne hq2_3 (by decide : (2 : Fin 5) ≠ 3))
    (b12_inv_ne hq2_4 (by decide : (2 : Fin 5) ≠ 4))
  let q1 : Equiv.Perm (Fin 5) := q2 * (permOfWordA4 w1)⁻¹
  have hq1_4 : q1 4 = 4 := b12_mul_inv_keep hq2_4 (b12_L1_fix hw1).2
  have hq1_3 : q1 3 = 3 := b12_mul_inv_keep hq2_3 (b12_L1_fix hw1).1
  have hq1_2 : q1 2 = 2 := b12_mul_inv_hit hpw1
  obtain ⟨w0, hw0, hpw0⟩ := b12_L0_hit
    (b12_inv_ne hq1_2 (by decide : (1 : Fin 5) ≠ 2))
    (b12_inv_ne hq1_3 (by decide : (1 : Fin 5) ≠ 3))
    (b12_inv_ne hq1_4 (by decide : (1 : Fin 5) ≠ 4))
  let q0 : Equiv.Perm (Fin 5) := q1 * (permOfWordA4 w0)⁻¹
  have hq0_4 : q0 4 = 4 := b12_mul_inv_keep hq1_4 (b12_L0_fix hw0).2.2
  have hq0_3 : q0 3 = 3 := b12_mul_inv_keep hq1_3 (b12_L0_fix hw0).2.1
  have hq0_2 : q0 2 = 2 := b12_mul_inv_keep hq1_2 (b12_L0_fix hw0).1
  have hq0_1 : q0 1 = 1 := b12_mul_inv_hit hpw0
  have hq0_0 : q0 0 = 0 := by
    rcases fin5_cases (q0 0) with h | h | h | h | h
    · exact h
    · exact absurd (q0.injective (h.trans hq0_1.symm)) (by decide)
    · exact absurd (q0.injective (h.trans hq0_2.symm)) (by decide)
    · exact absurd (q0.injective (h.trans hq0_3.symm)) (by decide)
    · exact absurd (q0.injective (h.trans hq0_4.symm)) (by decide)
  have hq0_id : q0 = 1 := by
    ext j
    rcases fin5_cases j with rfl | rfl | rfl | rfl | rfl
    · simp [hq0_0]
    · simp [hq0_1]
    · simp [hq0_2]
    · simp [hq0_3]
    · simp [hq0_4]
  have hp_prod : permOfWordA4 (w0 ++ w1 ++ w2 ++ w3) = p := by
    rw [b12_permOfWordA4_append, b12_permOfWordA4_append, b12_permOfWordA4_append]
    have h1 : q1 = permOfWordA4 w0 := by
      calc q1 = q1 * (permOfWordA4 w0)⁻¹ * permOfWordA4 w0 := by rw [mul_assoc, inv_mul_cancel, mul_one]
        _ = q0 * permOfWordA4 w0 := rfl
        _ = permOfWordA4 w0 := by rw [hq0_id, one_mul]
    have h2 : q2 = permOfWordA4 w0 * permOfWordA4 w1 := by
      calc q2 = q2 * (permOfWordA4 w1)⁻¹ * permOfWordA4 w1 := by rw [mul_assoc, inv_mul_cancel, mul_one]
        _ = q1 * permOfWordA4 w1 := rfl
        _ = permOfWordA4 w0 * permOfWordA4 w1 := by rw [h1]
    have h3 : q3 = permOfWordA4 w0 * permOfWordA4 w1 * permOfWordA4 w2 := by
      calc q3 = q3 * (permOfWordA4 w2)⁻¹ * permOfWordA4 w2 := by rw [mul_assoc, inv_mul_cancel, mul_one]
        _ = q2 * permOfWordA4 w2 := rfl
        _ = permOfWordA4 w0 * permOfWordA4 w1 * permOfWordA4 w2 := by rw [h2]
    calc permOfWordA4 w0 * permOfWordA4 w1 * permOfWordA4 w2 * permOfWordA4 w3
        = q3 * permOfWordA4 w3 := by rw [← h3]
      _ = p * (permOfWordA4 w3)⁻¹ * permOfWordA4 w3 := rfl
      _ = p := by rw [mul_assoc, inv_mul_cancel, mul_one]
  refine ⟨w0 ++ w1 ++ w2 ++ w3, ?_, hp_prod⟩
  change w0 ++ w1 ++ w2 ++ w3 ∈
    b12_L0.flatMap fun u0 => b12_L1.flatMap fun u1 =>
      b12_L2.flatMap fun u2 => b12_L3.map fun u3 => u0 ++ u1 ++ u2 ++ u3
  exact List.mem_flatMap.mpr ⟨w0, hw0,
    List.mem_flatMap.mpr ⟨w1, hw1,
      List.mem_flatMap.mpr ⟨w2, hw2, List.mem_map.mpr ⟨w3, hw3, rfl⟩⟩⟩⟩

/-- Explicit group/monoid isomorphism `W(A_4) ≃* Equiv.Perm (Fin 5)` via the 5-weight action `fiveW5`. (`tower/ours`) -/
noncomputable def wA4GroupEquivS5 : wA4Submonoid ≃* Equiv.Perm (Fin 5) where
  toFun M := Classical.choose (b12_wA4Submonoid_exists_perm M.2).exists
  invFun p :=
    let w := Classical.choose (b12_permOfWordA4_surjective p)
    ⟨evalWordMatA4 w, (b12_mem_wA4Submonoid_iff_exists_word (evalWordMatA4 w)).mpr ⟨w, rfl⟩⟩
  left_inv M := by
    apply Subtype.ext
    let p := Classical.choose (b12_wA4Submonoid_exists_perm M.2).exists
    have hp := Classical.choose_spec (b12_wA4Submonoid_exists_perm M.2).exists
    let w := Classical.choose (b12_permOfWordA4_surjective p)
    have hw := Classical.choose_spec (b12_permOfWordA4_surjective p)
    exact b12_wA4Submonoid_ext_fiveW5
      ((b12_mem_wA4Submonoid_iff_exists_word (evalWordMatA4 w)).mpr ⟨w, rfl⟩)
      M.2
      fun j => by
        change evalWordMatA4 w *ᵥ fiveW5 j = M.1 *ᵥ fiveW5 j
        rw [b12_evalWordMatA4_fiveW5, hw.2, ← hp j]
  right_inv p := by
    let w := Classical.choose (b12_permOfWordA4_surjective p)
    have hw := Classical.choose_spec (b12_permOfWordA4_surjective p)
    let M : wA4Submonoid :=
      ⟨evalWordMatA4 w, (b12_mem_wA4Submonoid_iff_exists_word (evalWordMatA4 w)).mpr ⟨w, rfl⟩⟩
    have hpM := Classical.choose_spec (b12_wA4Submonoid_exists_perm M.2).exists
    refine Equiv.ext fun j => b12_fiveW5_inj ?_
    rw [← hpM j]
    change evalWordMatA4 w *ᵥ fiveW5 j = fiveW5 (p j)
    rw [b12_evalWordMatA4_fiveW5, hw.2]
  map_mul' M₁ M₂ := by
    have h₁ := Classical.choose_spec (b12_wA4Submonoid_exists_perm M₁.2).exists
    have h₂ := Classical.choose_spec (b12_wA4Submonoid_exists_perm M₂.2).exists
    have h₁₂ := Classical.choose_spec (b12_wA4Submonoid_exists_perm (M₁ * M₂).2).exists
    refine Equiv.ext fun j => b12_fiveW5_inj ?_
    rw [← h₁₂ j]
    change (M₁.1 * M₂.1) *ᵥ fiveW5 j =
      fiveW5 ((Classical.choose (b12_wA4Submonoid_exists_perm M₁.2).exists *
        Classical.choose (b12_wA4Submonoid_exists_perm M₂.2).exists) j)
    rw [← Matrix.mulVec_mulVec, h₂ j, h₁ _, Equiv.Perm.mul_apply]

theorem wA4_isomorphic_S5 :
    (∀ (k : Fin 4) (j : Fin 5),
      reflMat8 (a4Simple k) *ᵥ fiveW5 j = fiveW5 (s5Gen k j)) ∧
    (∀ (w : List (Fin 4)) (j : Fin 5),
      evalWordMatA4 w *ᵥ fiveW5 j = fiveW5 (permOfWordA4 w j)) ∧
    (∀ w₁ w₂ : List (Fin 4),
      evalWordMatA4 w₁ = evalWordMatA4 w₂ ↔ permOfWordA4 w₁ = permOfWordA4 w₂) ∧
    (wA4_words120.map permOfWordA4).Nodup ∧
    (∀ p : Equiv.Perm (Fin 5), p ∈ wA4_words120.map permOfWordA4) ∧
    (∀ (M : wA4Submonoid) (j : Fin 5),
      M.1 *ᵥ fiveW5 j = fiveW5 (wA4GroupEquivS5 M j)) ∧
    (∀ k : Fin 4,
      wA4GroupEquivS5 ⟨reflMat8 (a4Simple k), Submonoid.subset_closure ⟨k, rfl⟩⟩ = s5Gen k) := by
  refine ⟨b12_reflMat8_fiveW5, b12_evalWordMatA4_fiveW5, ?_, ?_, ?_, ?_, ?_⟩
  · intro w1 w2
    have h1 : evalWordMatA4 w1 ∈ wA4Submonoid :=
      (b12_mem_wA4Submonoid_iff_exists_word _).mpr ⟨w1, rfl⟩
    have h2 : evalWordMatA4 w2 ∈ wA4Submonoid :=
      (b12_mem_wA4Submonoid_iff_exists_word _).mpr ⟨w2, rfl⟩
    constructor
    · intro hmat
      refine Equiv.ext fun j => b12_fiveW5_inj ?_
      rw [← b12_evalWordMatA4_fiveW5 w1 j, ← b12_evalWordMatA4_fiveW5 w2 j, hmat]
    · intro hperm
      apply b12_wA4Submonoid_ext_fiveW5 h1 h2
      intro j
      rw [b12_evalWordMatA4_fiveW5, b12_evalWordMatA4_fiveW5, hperm]
  · let L : List (Equiv.Perm (Fin 5)) := wA4_words120.map permOfWordA4
    have hlen_words : wA4_words120.length = 120 := by
      change (b12_L0.flatMap fun w0 => b12_L1.flatMap fun w1 =>
        b12_L2.flatMap fun w2 => b12_L3.map fun w3 => w0 ++ w1 ++ w2 ++ w3).length = 120
      simp only [List.length_flatMap, b12_L0, b12_L1, b12_L2, b12_L3,
        List.map_cons, List.map_nil, List.length_cons, List.length_nil, List.sum_cons, List.sum_nil]
      norm_num
    have hlen : L.length = 120 := by
      dsimp [L]; rw [List.length_map, hlen_words]
    have hcover : ∀ p : Equiv.Perm (Fin 5), p ∈ L := fun p => by
      obtain ⟨w, hw, hpw⟩ := b12_permOfWordA4_surjective p
      exact List.mem_map.mpr ⟨w, hw, hpw⟩
    have hcard_univ : (Finset.univ : Finset (Equiv.Perm (Fin 5))).card ≤ L.toFinset.card :=
      Finset.card_le_card fun p _ => List.mem_toFinset.mpr (hcover p)
    have hcard_perm : (Finset.univ : Finset (Equiv.Perm (Fin 5))).card = 120 := by
      rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
      norm_num
    have hdedup_ge : 120 ≤ L.dedup.length := by
      rw [← hcard_perm, ← List.card_toFinset]
      exact hcard_univ
    have hdedup_le : L.dedup.length ≤ L.length := (List.dedup_sublist L).length_le
    have heq_len : L.dedup.length = L.length := le_antisymm hdedup_le (by linarith)
    have heq : L.dedup = L := (List.dedup_sublist L).eq_of_length heq_len
    change L.Nodup
    rw [← heq]
    exact List.nodup_dedup L
  · intro p
    obtain ⟨w, hw, hpw⟩ := b12_permOfWordA4_surjective p
    exact List.mem_map.mpr ⟨w, hw, hpw⟩
  · intro M j
    have hp := Classical.choose_spec (b12_wA4Submonoid_exists_perm M.2).exists
    exact hp j
  · intro k
    let M : wA4Submonoid := ⟨reflMat8 (a4Simple k), Submonoid.subset_closure ⟨k, rfl⟩⟩
    have hp := Classical.choose_spec (b12_wA4Submonoid_exists_perm M.2).exists
    refine Equiv.ext fun j => b12_fiveW5_inj ?_
    change fiveW5 ((Classical.choose (b12_wA4Submonoid_exists_perm M.2).exists) j) = fiveW5 (s5Gen k j)
    rw [← hp j]
    exact b12_reflMat8_fiveW5 k j

end Block12

/-! ## Master Bundle & Axiom Audit (`13` Theorem Blocks, `14` Narrowed `CRY-xxx` Records) -/

theorem PutInReductionsPart4_GroupActionsPDEsAndIntegrals_master :
    (∀ (g h : Reached.FCC12CosmologicalPrincipleAndIntrinsicPlanckTurn.Oh3)
      (v : Physics.SpaceTime.E12ParityAndS1WaveBridge.Grid12)
      (_x _a _b : Physics.SpaceTime.E12ParityAndS1WaveBridge.FCC12),
      Reached.FCC12CosmologicalPrincipleAndIntrinsicPlanckTurn.actOhZ (mulOh3 g h) v =
        Reached.FCC12CosmologicalPrincipleAndIntrinsicPlanckTurn.actOhZ g
          (Reached.FCC12CosmologicalPrincipleAndIntrinsicPlanckTurn.actOhZ h v)) ∧
    (∀ g : Reached.FCC12CosmologicalPrincipleAndIntrinsicPlanckTurn.Oh3,
      (∀ x : Physics.SpaceTime.E12ParityAndS1WaveBridge.FCC12,
        Reached.FCC12CosmologicalPrincipleAndIntrinsicPlanckTurn.actOhFCC g x = x) ↔
        g = (1, fun _ => false)) ∧
    (∀ N : ℕ, listMulTrunc N (oddProdSeries N) (dilateSeries 2 N (phiSeries N)) =
      (phiSeries N).take N) ∧
    (∀ {ε : ℝ}, 0 < ε →
      let b := Real.sqrt (1 - (1 + ε) ^ (-(3 : ℝ)))
      ellipSurfFactor ε = 1 / (2 * (1 + ε)) + (1 / 2) * Real.sqrt (1 + ε) * Real.arcsin b / b) ∧
    (∀ R : Matrix (Fin 3) (Fin 3) ℝ, Rᵀ * R = 1 → R.det = 1 →
      so3OfQuat (quatOfSO3 R) = R ∧ qnormSqR (quatOfSO3 R) = 1) ∧
    (∀ x : Fin 4 → ℝ, minkDot4R x x ≠ 0 →
      boxR (fun y => wightmanScalar0 (hermMinkC (y 0) (y 1) (y 2) (y 3)) (fun _ => 1) (fun _ => 1)) x = 0) ∧
    ((∀ A B : sl2CLieSubalgebra,
        sl2C_iso_so13 ⁅A, B⁆ = ⁅sl2C_iso_so13 A, sl2C_iso_so13 B⁆) ∧
      (∀ A B : su2LieSubalgebra,
        su2_iso_so3 ⁅A, B⁆ = ⁅su2_iso_so3 A, su2_iso_so3 B⁆)) ∧
    (∀ H_dS r θ : ℝ, f_dS H_dS r ≠ 0 → r ≠ 0 →
      let ar := f_dS' H_dS r / (2 * f_dS H_dS r)
      HasDerivAt (fun r' => gStaticDS4 H_dS r' θ 0 0)
        (Reached.ClassicGRKerrRNBirkhoffAndPlanckLocking.dgSphTD4
          (f_dS H_dS r) (f_dS H_dS r)⁻¹ 0 ar 0 (-ar) r θ 1 0 0) r) ∧
    (∀ G M Q r θ : ℝ, r ≠ 0 → Real.sin θ ≠ 0 →
      Reached.ClassicGRKerrRNBirkhoffAndPlanckLocking.fRN G M Q r ≠ 0 →
      let x0 : Fin 4 → ℝ := ![0, r, θ, 0]
      let dF_RN : Fin 4 → Fin 4 → Fin 4 → ℝ := fun alpha mu nu =>
        deriv (fun s : ℝ =>
          Reached.ClassicGRKerrRNBirkhoffAndPlanckLocking.F_RN Q (Function.update x0 alpha s 1) mu nu)
          (x0 alpha)
      ∀ lam mu nu : Fin 4, dF_RN lam mu nu + dF_RN mu nu lam + dF_RN nu lam mu = 0) ∧
    (∀ k : Reached.PlancksLaw.FCCBrillouin864,
      -(1 / 3 : ℝ) ≤ Reached.RiemannBigBangBounceThomsonCMBAndKacEnsembleArrow.fccWalkEig k) ∧
    (∀ (sigma_T c_n A_saha t_start : ℝ),
      0 < sigma_T → 0 < c_n → 0 < A_saha → 0 < t_start →
      ∀ t₁ t₂ : ℝ, t_start ≤ t₁ → t₁ < t₂ →
        Reached.RiemannBigBangBounceThomsonCMBAndKacEnsembleArrow.tau_CMB
          sigma_T c_n A_saha t_start t₁ <
        Reached.RiemannBigBangBounceThomsonCMBAndKacEnsembleArrow.tau_CMB
          sigma_T c_n A_saha t_start t₂) ∧
    (∀ U U' U'' r : ℝ, r ≠ 0 →
      HasDerivAt
        (fun ε : ℝ =>
          Reached.SchwarzschildAndEinstein.einsteinTT_iso
            (1 - ε * U) (-ε * U') (-ε * U'') (1 + ε * U) (ε * U') (ε * U'') r)
        (Reached.SchwarzschildAndEinstein.einsteinTT_lin 1 U' U'' r) 0) ∧
    (∀ r : ℝ,
      Reached.UnruhEffect.bogoRightTT r (tmsVacTT r) = 0 ∧
      Reached.UnruhEffect.bogoLeftTT r (tmsVacTT r) = 0) ∧
    (∀ p : Equiv.Perm (Fin 5),
      p ∈ Reached.Z5AnarchyDW45EscapeAndBlochHorizonNoGo.wA4_words120.map permOfWordA4) :=
  ⟨fun g h v x a b => (oh3_action_laws g h v x a b).2.1,
   oh3_faithful_on_fcc12,
   phiSeries_odd_even_factor,
   fun hε => ellipSurfFactor_prolate hε,
   fun R hO hdet =>
     ⟨(so3OfQuat_surjective_and_kernel.1 R hO hdet).2,
      (so3OfQuat_surjective_and_kernel.1 R hO hdet).1⟩,
   fun x hx => (wightman_spacelike_pdes x hx).1.2,
   ⟨lie_algebras_and_isomorphisms.2.2.2.2.1,
    lie_algebras_and_isomorphisms.2.2.2.2.2.1⟩,
   fun H_dS r θ hf hr => (gStaticDS4_hasDerivAt_all H_dS r θ hf hr).1 0 0,
   fun G M Q r θ hr hs hf lam mu nu =>
     (maxwell_RN_bianchi_and_divFree G M Q r θ hr hs hf).1 lam mu nu,
   fccExp_hom_and_extremal_modes.2.2,
   fun sigma_T c_n A_saha t_start hsig hcn hA ht0 =>
     (tau_CMB_hasDerivAt_and_mono sigma_T c_n A_saha t_start hsig hcn hA ht0).2,
   einsteinTT_lin_is_frechet_deriv,
   tmsVacTT_annihilated_norm_and_planck.1,
   wA4_isomorphic_S5.2.2.2.2.1⟩

#print axioms oh3_action_laws
#print axioms fcc12_moments_from_shifts
#print axioms oh3_faithful_on_fcc12
#print axioms aut_fccShiftsZ_eq_oh3
#print axioms phiSeries_odd_even_factor
#print axioms z1_strSeries_eq_oddProdPow8
#print axioms z1_strSeries_matches_prodOddMinus8
#print axioms z1_strSeries_all_orders_alternating_sign
#print axioms ellipSurfFactor_prolate
#print axioms ellipSurfFactor_oblate
#print axioms ellipCoulFactor_prolate
#print axioms ellipCoulFactor_oblate
#print axioms so3OfQuat_surjective_and_kernel
#print axioms wightman_spacelike_pdes
#print axioms lie_algebras_and_isomorphisms
#print axioms gStaticDS4_hasDerivAt_all
#print axioms dustLambda_acceleration_transition
#print axioms gRN4_hasDerivAt_all
#print axioms maxwell_RN_bianchi_and_divFree
#print axioms fccExp_hom_and_extremal_modes
#print axioms tau_CMB_hasDerivAt_and_mono
#print axioms einsteinTT_lin_is_frechet_deriv
#print axioms u_walk3_charpoly_and_group_velocity
#print axioms tmsVacTT_annihilated_norm_and_planck
#print axioms wA4_isomorphic_S5
#print axioms PutInReductionsPart4_GroupActionsPDEsAndIntegrals_master

end Reached.PutInReductionsPart4GroupActionsPDEsAndIntegrals
