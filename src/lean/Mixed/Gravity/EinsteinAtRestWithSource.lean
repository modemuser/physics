import Mathlib
import Physics.Gravity.TwoRulesGiveSchwarzschild
import Mixed.Gravity.EinsteinAtRestFromTheShares

/-!
# Einstein's equations at rest with a source, for a general excess `U`

**Records:** CRY-069, CRY-770
**Shows:**
- `scalarCurv3_psi`: `R⁽³⁾[ψ⁴δ] = -8 Δψ/ψ⁵ = -4 ΔU/ψ⁵` for general `U`.
- `hamiltonian_iff_poisson`: for an arbitrary function `ρ`, `R⁽³⁾ = 16 π ρ ↔ ΔU = -4 π ρ ψ⁵` (equivalently `Δψ = -2 π ρ ψ⁵`): Poisson's equation for the model's excess, source dressed by `ψ⁵`. Neither side is assumed.
- `einstein4_00`: for the static metric `diag(-N², ψ⁴δ)`, `G₀₀ = N² R⁽³⁾/2` and so `G₀₀ = 8π ρ N² ↔ ΔU = -4π ρ ψ⁵` (`einstein00_iff_poisson`); `G₀ᵢ = Gᵢ₀ = 0`.
- `einstein4_ij`: the spatial components, with `N = 2/ψ - 1` (not assumed zero): `G_ij = 2 [ U (U_ij - δ_ij ΔU) - 3 U_i U_j + δ_ij |∇U|² ] / (4 - U²)`. Trace `Σ_i G_ii = -4 U ΔU/(4 - U²)` (`einstein4_trace`).
**Does not show:**
- That the shares come from a `U` solving anything: `U` is arbitrary (smooth, `|U|<2`).
- The stress tensor `T_ij` of the source: `G_ij/8π` is computed, not matched to a matter model.
- Existence of solutions of the dressed Poisson equation; dynamics; the momentum constraint beyond the static `G₀ᵢ = 0`; the Bianchi identity/conservation of `T` (the divergence of `G_ij` is not checked here).
- Second-derivative symmetry of `ddU` is a hypothesis at the point (it holds for `C²` fields).
**Rests on:** none (mathematics only)
-/

namespace Mixed.Gravity.EinsteinAtRestWithSource

open Real Filter Topology Finset
open Physics.Gravity.TwoRulesGiveSchwarzschild
open Mixed.Gravity.EinsteinAtRestFromTheShares

/-- Hypotheses on an excess `U` with derivative witnesses on an open set `W`, shares in range. -/
structure Excess (Uf : (Fin 3 → ℝ) → ℝ) (dU : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (ddU : (Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ) (W : Set (Fin 3 → ℝ)) : Prop where
  isOpen : IsOpen W
  range : ∀ y ∈ W, -2 < Uf y ∧ Uf y < 2
  d1 : ∀ y ∈ W, ∀ a : Fin 3, HasDerivAt (fun s => Uf (update3 y a s)) (dU y a) (y a)
  d2 : ∀ y ∈ W, ∀ a b : Fin 3, HasDerivAt (fun s => dU (update3 y a s) b) (ddU y a b) (y a)

/-- The tower's ruler as a field. -/
noncomputable def psiF (Uf : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : ℝ := psi (Uf x)
/-- The tower's clock as a field. -/
noncomputable def NF (Uf : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : ℝ := N (Uf x)

/-- `∂_a N` for `N = 2/ψ - 1`. -/
noncomputable def dNF (Uf : (Fin 3 → ℝ) → ℝ) (dU : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (x : Fin 3 → ℝ) (a : Fin 3) : ℝ := -2 * (dU x a / 2) / psi (Uf x) ^ 2
/-- `∂_a ∂_b N` for `N = 2/ψ - 1`. -/
noncomputable def ddNF (Uf : (Fin 3 → ℝ) → ℝ) (dU : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (ddU : (Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ) (x : Fin 3 → ℝ) (a b : Fin 3) : ℝ :=
  -2 * (ddU x a b / 2) / psi (Uf x) ^ 2 + 4 * (dU x a / 2) * (dU x b / 2) / psi (Uf x) ^ 3

/-- Laplacian of `U` from the second-derivative witness. -/
noncomputable def lapU (ddU : (Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ) (x : Fin 3 → ℝ) : ℝ :=
  ddU x 0 0 + ddU x 1 1 + ddU x 2 2

/-- `|∇U|²`. -/
noncomputable def gradSqU (dU : (Fin 3 → ℝ) → Fin 3 → ℝ) (x : Fin 3 → ℝ) : ℝ :=
  dU x 0 ^ 2 + dU x 1 ^ 2 + dU x 2 ^ 2

section
variable {Uf : (Fin 3 → ℝ) → ℝ} {dU : (Fin 3 → ℝ) → Fin 3 → ℝ}
  {ddU : (Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ} {W : Set (Fin 3 → ℝ)}

lemma psi_pos_of {u : ℝ} (h : -2 < u) : 0 < psi u := by
  rw [psi_form]; linarith

lemma Ex_psiF_ne (hE : Excess Uf dU ddU W) : ∀ y ∈ W, psiF Uf y ≠ 0 :=
  fun y hy => (psi_pos_of (hE.range y hy).1).ne'

lemma Ex_NF_ne (hE : Excess Uf dU ddU W) : ∀ y ∈ W, NF Uf y ≠ 0 := by
  intro y hy
  have h := hE.range y hy
  unfold NF
  rw [N_form h.1]
  have : 0 < 2 - Uf y := by linarith
  have : 0 < 2 + Uf y := by linarith
  positivity

lemma Ex_N_eq (hE : Excess Uf dU ddU W) {y : Fin 3 → ℝ} (hy : y ∈ W) :
    N (Uf y) = 2 / psi (Uf y) - 1 := N_eq_two_div_psi_sub_one (hE.range y hy).1

lemma Ex_psi1 (hE : Excess Uf dU ddU W) : ∀ y ∈ W, ∀ a : Fin 3,
    HasDerivAt (fun s => psiF Uf (update3 y a s)) (dU y a / 2) (y a) := by
  intro y hy a
  have hfun : (fun s => psiF Uf (update3 y a s)) = fun s => 1 + Uf (update3 y a s) / 2 := by
    ext s; simp only [psiF]; rw [psi_form]
  rw [hfun]
  exact ((hE.d1 y hy a).div_const 2).const_add 1

lemma Ex_psi2 (hE : Excess Uf dU ddU W) : ∀ y ∈ W, ∀ a b : Fin 3,
    HasDerivAt (fun s => dU (update3 y a s) b / 2) (ddU y a b / 2) (y a) :=
  fun y hy a b => (hE.d2 y hy a b).div_const 2

lemma Ex_N1 (hE : Excess Uf dU ddU W) : ∀ y ∈ W, ∀ a : Fin 3,
    HasDerivAt (fun s => NF Uf (update3 y a s)) (dNF Uf dU y a) (y a) := by
  intro y hy a
  have hev : (fun s => NF Uf (update3 y a s)) =ᶠ[𝓝 (y a)]
      (fun s => 2 / psiF Uf (update3 y a s) - 1) := by
    have hmem : ∀ᶠ s in 𝓝 (y a), update3 y a s ∈ W :=
      (continuous_update3 y a).continuousAt.preimage_mem_nhds
        (hE.isOpen.mem_nhds (by simpa [update3_eq_self] using hy))
    filter_upwards [hmem] with s hs
    exact Ex_N_eq hE hs
  have hder := ((hasDerivAt_const (y a) (2 : ℝ)).fun_div (Ex_psi1 hE y hy a)
    (by simpa [update3_eq_self] using Ex_psiF_ne hE y hy)).sub_const 1
  refine (hder.congr_of_eventuallyEq hev).congr_deriv ?_
  have hp := Ex_psiF_ne hE y hy
  simp only [update3_eq_self, dNF, psiF] at hp ⊢
  field_simp [hp]
  ring

lemma Ex_N2 (hE : Excess Uf dU ddU W) : ∀ y ∈ W, ∀ a b : Fin 3,
    HasDerivAt (fun s => dNF Uf dU (update3 y a s) b) (ddNF Uf dU ddU y a b) (y a) := by
  intro y hy a b
  have hfun : (fun s => dNF Uf dU (update3 y a s) b) =
      fun s => -2 * (dU (update3 y a s) b / 2) / psiF Uf (update3 y a s) ^ 2 := rfl
  rw [hfun]
  have hnum := (Ex_psi2 hE y hy a b).const_mul (-2)
  have hden := (Ex_psi1 hE y hy a).fun_pow 2
  have hq := hnum.fun_div hden (by simpa [update3_eq_self] using pow_ne_zero 2 (Ex_psiF_ne hE y hy))
  refine hq.congr_deriv ?_
  have hp := Ex_psiF_ne hE y hy
  simp only [update3_eq_self, ddNF, psiF] at hp ⊢
  field_simp [hp]
  ring

/-! ## 1. The 3-curvature of `ψ⁴ δ` for a general excess -/

/-- **(1)** `R⁽³⁾[ψ⁴δ] = -8 Δψ/ψ⁵ = -4 ΔU/ψ⁵`. -/
theorem scalarCurv3_psi (hE : Excess Uf dU ddU W) {x : Fin 3 → ℝ} (hx : x ∈ W)
    (hsym : ∀ a b : Fin 3, ddU x a b = ddU x b a) :
    scalarCurv3 (conf3 (psiF Uf)) (conf3Inv (psiF Uf)) x =
      -8 * (ddU x 0 0 / 2 + ddU x 1 1 / 2 + ddU x 2 2 / 2) / psi (Uf x) ^ 5 ∧
    scalarCurv3 (conf3 (psiF Uf)) (conf3Inv (psiF Uf)) x =
      -4 * lapU ddU x / psi (Uf x) ^ 5 := by
  have h := scalarCurv3_conf3 (φ := psiF Uf) (dφ := fun y a => dU y a / 2)
    (ddφ := fun y a b => ddU y a b / 2) hE.isOpen hx (Ex_psiF_ne hE) (Ex_psi1 hE)
    (Ex_psi2 hE) (fun a b => by simp only [hsym a b])
  refine ⟨h, ?_⟩
  rw [h]
  unfold lapU psiF
  ring

/-- **(2)** The Hamiltonian constraint with a source: `R⁽³⁾ = 16πρ ↔ ΔU = -4πρψ⁵`. -/
theorem hamiltonian_iff_poisson (hE : Excess Uf dU ddU W) {x : Fin 3 → ℝ} (hx : x ∈ W)
    (hsym : ∀ a b : Fin 3, ddU x a b = ddU x b a) (ρ : ℝ) :
    scalarCurv3 (conf3 (psiF Uf)) (conf3Inv (psiF Uf)) x = 16 * π * ρ ↔
      lapU ddU x = -4 * π * ρ * psi (Uf x) ^ 5 := by
  rw [(scalarCurv3_psi hE hx hsym).2]
  have hp : 0 < psi (Uf x) ^ 5 := pow_pos (psi_pos_of (hE.range x hx).1) 5
  rw [div_eq_iff hp.ne']
  constructor <;> intro h <;> linarith

/-- The same in `ψ`: `Δψ = -2πρψ⁵`. -/
theorem hamiltonian_iff_poisson_psi (hE : Excess Uf dU ddU W) {x : Fin 3 → ℝ} (hx : x ∈ W)
    (hsym : ∀ a b : Fin 3, ddU x a b = ddU x b a) (ρ : ℝ) :
    scalarCurv3 (conf3 (psiF Uf)) (conf3Inv (psiF Uf)) x = 16 * π * ρ ↔
      (ddU x 0 0 / 2 + ddU x 1 1 / 2 + ddU x 2 2 / 2) = -2 * π * ρ * psi (Uf x) ^ 5 := by
  rw [hamiltonian_iff_poisson hE hx hsym ρ]
  unfold lapU
  constructor <;> intro h <;> linarith

/-! ## 2. The static 4-metric `diag(-N², ψ⁴δ)` -/

/-- The 4D static metric of the tower's shares for the excess `Uf`. -/
noncomputable abbrev g4 (Uf : (Fin 3 → ℝ) → ℝ) := static4 (NF Uf) (psiF Uf)
/-- Its inverse. -/
noncomputable abbrev g4i (Uf : (Fin 3 → ℝ) → ℝ) := static4Inv (NF Uf) (psiF Uf)

private lemma ricci_all (hE : Excess Uf dU ddU W) {X : Fin 4 → ℝ} (hx : space4 X ∈ W)
    (hsym : ∀ a b : Fin 3, ddU (space4 X) a b = ddU (space4 X) b a) :
    ricci4 (g4 Uf) (g4i Uf) X 0 0 =
      (NF Uf (space4 X) / psiF Uf (space4 X) ^ 5) *
        (psiF Uf (space4 X) * (ddNF Uf dU ddU (space4 X) 0 0 + ddNF Uf dU ddU (space4 X) 1 1 +
            ddNF Uf dU ddU (space4 X) 2 2) +
          2 * (dNF Uf dU (space4 X) 0 * (dU (space4 X) 0 / 2) +
            dNF Uf dU (space4 X) 1 * (dU (space4 X) 1 / 2) +
            dNF Uf dU (space4 X) 2 * (dU (space4 X) 2 / 2))) ∧
    (∀ j : Fin 3, ricci4 (g4 Uf) (g4i Uf) X 0 j.succ = 0) ∧
    (∀ i : Fin 3, ricci4 (g4 Uf) (g4i Uf) X i.succ 0 = 0) ∧
    (∀ i j : Fin 3, ricci4 (g4 Uf) (g4i Uf) X i.succ j.succ =
      (-ddNF Uf dU ddU (space4 X) i j / NF Uf (space4 X) +
        2 * (dNF Uf dU (space4 X) i * (dU (space4 X) j / 2) +
          dNF Uf dU (space4 X) j * (dU (space4 X) i / 2)) /
          (NF Uf (space4 X) * psiF Uf (space4 X)) -
        2 * (ddU (space4 X) i j / 2) / psiF Uf (space4 X) +
        6 * (dU (space4 X) i / 2) * (dU (space4 X) j / 2) / psiF Uf (space4 X) ^ 2) -
      (if i = j then
        2 * (dNF Uf dU (space4 X) 0 * (dU (space4 X) 0 / 2) +
          dNF Uf dU (space4 X) 1 * (dU (space4 X) 1 / 2) +
          dNF Uf dU (space4 X) 2 * (dU (space4 X) 2 / 2)) /
          (NF Uf (space4 X) * psiF Uf (space4 X)) +
        2 * (ddU (space4 X) 0 0 / 2 + ddU (space4 X) 1 1 / 2 + ddU (space4 X) 2 2 / 2) /
          psiF Uf (space4 X) +
        2 * ((dU (space4 X) 0 / 2) ^ 2 + (dU (space4 X) 1 / 2) ^ 2 + (dU (space4 X) 2 / 2) ^ 2) /
          psiF Uf (space4 X) ^ 2
      else 0)) := by
  have hsN : ∀ a b : Fin 3, ddNF Uf dU ddU (space4 X) a b = ddNF Uf dU ddU (space4 X) b a := by
    intro a b; unfold ddNF; rw [hsym a b]; ring
  have hsψ : ∀ a b : Fin 3, ddU (space4 X) a b / 2 = ddU (space4 X) b a / 2 := by
    intro a b; rw [hsym a b]
  have key := fun μ ν => ricci4_static4 (Nfn := NF Uf) (ψfn := psiF Uf)
    (dN := dNF Uf dU) (dψ := fun y a => dU y a / 2) (ddN := ddNF Uf dU ddU)
    (ddψ := fun y a b => ddU y a b / 2) hE.isOpen hx (Ex_NF_ne hE) (Ex_psiF_ne hE)
    (Ex_N1 hE) (Ex_psi1 hE) (Ex_N2 hE) (Ex_psi2 hE) hsN hsψ μ ν
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := key 0 0
    simpa only [Fin.cases_zero] using this
  · intro j; have := key 0 j.succ
    simpa only [Fin.cases_zero, Fin.cases_succ] using this
  · intro i; have := key i.succ 0
    simpa only [Fin.cases_zero, Fin.cases_succ] using this
  · intro i j; have := key i.succ j.succ
    simpa only [Fin.cases_zero, Fin.cases_succ] using this

private lemma sum4 (f : Fin 4 → ℝ) : (∑ x : Fin 4, f x) = f 0 + ∑ i : Fin 3, f i.succ :=
  Fin.sum_univ_succ f

private lemma shares_facts (hE : Excess Uf dU ddU W) {x : Fin 3 → ℝ} (hx : x ∈ W) :
    psi (Uf x) ≠ 0 ∧ N (Uf x) = 2 / psi (Uf x) - 1 ∧ 2 - psi (Uf x) ≠ 0 ∧
      N (Uf x) ≠ 0 ∧ 4 - Uf x ^ 2 ≠ 0 := by
  have hr := hE.range _ hx
  have hp : psi (Uf x) ≠ 0 := Ex_psiF_ne hE _ hx
  have hN : N (Uf x) ≠ 0 := Ex_NF_ne hE _ hx
  have hNv : N (Uf x) = 2 / psi (Uf x) - 1 := Ex_N_eq hE hx
  refine ⟨hp, hNv, ?_, hN, by nlinarith [hr.1, hr.2]⟩
  intro h0; apply hN; rw [hNv]
  have : psi (Uf x) = 2 := by linarith
  rw [this]; norm_num

private lemma g4i_zero_zero (X : Fin 4 → ℝ) :
    g4i Uf X 0 0 = -(NF Uf (space4 X) ^ 2)⁻¹ := by simp [g4i, static4Inv]

private lemma g4i_zero_succ (X : Fin 4 → ℝ) (j : Fin 3) : g4i Uf X 0 j.succ = 0 := by
  fin_cases j <;> simp [g4i, static4Inv]

private lemma g4i_succ_zero (X : Fin 4 → ℝ) (i : Fin 3) : g4i Uf X i.succ 0 = 0 := by
  fin_cases i <;> simp [g4i, static4Inv]

private lemma g4i_succ_succ (X : Fin 4 → ℝ) (i j : Fin 3) :
    g4i Uf X i.succ j.succ = if i = j then (psiF Uf (space4 X) ^ 4)⁻¹ else 0 := by
  fin_cases i <;> fin_cases j <;> simp [g4i, static4Inv]

private lemma g4_zero_zero (X : Fin 4 → ℝ) : g4 Uf X 0 0 = -(NF Uf (space4 X) ^ 2) := by
  simp [g4, static4]

private lemma g4_zero_succ (X : Fin 4 → ℝ) (j : Fin 3) : g4 Uf X 0 j.succ = 0 := by
  fin_cases j <;> simp [g4, static4]

private lemma g4_succ_zero (X : Fin 4 → ℝ) (i : Fin 3) : g4 Uf X i.succ 0 = 0 := by
  fin_cases i <;> simp [g4, static4]

private lemma g4_succ_succ (X : Fin 4 → ℝ) (i j : Fin 3) :
    g4 Uf X i.succ j.succ = if i = j then psiF Uf (space4 X) ^ 4 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [g4, static4]

/-- The 4D scalar curvature of the shares' static metric, in the excess:
`R⁽⁴⁾ = 2 ΔU (2ψ - 3) / (ψ⁵ (2 - ψ))`. -/
theorem scalarCurv4_static (hE : Excess Uf dU ddU W) {X : Fin 4 → ℝ} (hx : space4 X ∈ W)
    (hsym : ∀ a b : Fin 3, ddU (space4 X) a b = ddU (space4 X) b a) :
    scalarCurv4 (g4 Uf) (g4i Uf) X =
      2 * lapU ddU (space4 X) * (2 * psi (Uf (space4 X)) - 3) /
        (psi (Uf (space4 X)) ^ 5 * (2 - psi (Uf (space4 X)))) := by
  obtain ⟨h00, h0j, hi0, hij⟩ := ricci_all hE hx hsym
  obtain ⟨hp, hNv, h2, hN, -⟩ := shares_facts hE hx
  unfold scalarCurv4
  simp only [sum4, g4i_zero_zero, g4i_zero_succ, g4i_succ_zero, g4i_succ_succ, h00, h0j, hi0, hij,
    zero_mul, mul_zero, Finset.sum_const_zero, add_zero, ite_mul, zero_add, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  simp only [Fin.sum_univ_three, dNF, ddNF, lapU, psiF, NF]
  rw [hNv]
  field_simp
  ring

/-- **(3a)** `G₀₀ = N² R⁽³⁾ / 2` for the static metric of the shares, any `U`. -/
theorem einstein4_00 (hE : Excess Uf dU ddU W) {X : Fin 4 → ℝ} (hx : space4 X ∈ W)
    (hsym : ∀ a b : Fin 3, ddU (space4 X) a b = ddU (space4 X) b a) :
    einstein4 (g4 Uf) (g4i Uf) X 0 0 =
      NF Uf (space4 X) ^ 2 *
        scalarCurv3 (conf3 (psiF Uf)) (conf3Inv (psiF Uf)) (space4 X) / 2 := by
  obtain ⟨h00, -, -, -⟩ := ricci_all hE hx hsym
  rw [(scalarCurv3_psi hE hx hsym).2]
  unfold einstein4
  rw [h00, scalarCurv4_static hE hx hsym, g4_zero_zero]
  obtain ⟨hp, hNv, h2, hN, -⟩ := shares_facts hE hx
  simp only [dNF, ddNF, lapU, psiF, NF]
  rw [hNv]
  field_simp
  ring

/-- **(3b)** `G₀₀ = 8πρN² ↔ ΔU = -4πρψ⁵`: Einstein's time-time equation at rest is the dressed
Poisson equation. -/
theorem einstein00_iff_poisson (hE : Excess Uf dU ddU W) {X : Fin 4 → ℝ} (hx : space4 X ∈ W)
    (hsym : ∀ a b : Fin 3, ddU (space4 X) a b = ddU (space4 X) b a) (ρ : ℝ) :
    einstein4 (g4 Uf) (g4i Uf) X 0 0 = 8 * π * ρ * NF Uf (space4 X) ^ 2 ↔
      lapU ddU (space4 X) = -4 * π * ρ * psi (Uf (space4 X)) ^ 5 := by
  rw [← hamiltonian_iff_poisson hE hx hsym ρ, einstein4_00 hE hx hsym]
  have hN : NF Uf (space4 X) ^ 2 ≠ 0 := pow_ne_zero 2 (Ex_NF_ne hE _ hx)
  constructor
  · intro h
    have : NF Uf (space4 X) ^ 2 * (scalarCurv3 (conf3 (psiF Uf)) (conf3Inv (psiF Uf)) (space4 X)
        - 16 * π * ρ) = 0 := by linarith
    rcases mul_eq_zero.1 this with h0 | h0
    · exact absurd h0 hN
    · linarith
  · intro h; rw [h]; ring

/-- **(3c)** `G₀ᵢ = Gᵢ₀ = 0`. -/
theorem einstein4_0i (hE : Excess Uf dU ddU W) {X : Fin 4 → ℝ} (hx : space4 X ∈ W)
    (hsym : ∀ a b : Fin 3, ddU (space4 X) a b = ddU (space4 X) b a) (j : Fin 3) :
    einstein4 (g4 Uf) (g4i Uf) X 0 j.succ = 0 ∧ einstein4 (g4 Uf) (g4i Uf) X j.succ 0 = 0 := by
  obtain ⟨-, h0j, hi0, -⟩ := ricci_all hE hx hsym
  unfold einstein4
  rw [h0j, hi0, g4_zero_succ, g4_succ_zero]
  simp

/-- **(4)** The spatial Einstein tensor of the shares' static metric, `N = 2/ψ - 1`,
for a general excess (not assumed zero):
`G_ij = 2 [ U (U_ij - δ_ij ΔU) - 3 U_i U_j + δ_ij |∇U|² ] / (4 - U²)`. -/
theorem einstein4_ij (hE : Excess Uf dU ddU W) {X : Fin 4 → ℝ} (hx : space4 X ∈ W)
    (hsym : ∀ a b : Fin 3, ddU (space4 X) a b = ddU (space4 X) b a) (i j : Fin 3) :
    einstein4 (g4 Uf) (g4i Uf) X i.succ j.succ =
      2 * (Uf (space4 X) * (ddU (space4 X) i j - (if i = j then lapU ddU (space4 X) else 0)) -
        3 * dU (space4 X) i * dU (space4 X) j +
        (if i = j then gradSqU dU (space4 X) else 0)) / (4 - Uf (space4 X) ^ 2) := by
  obtain ⟨-, -, -, hij⟩ := ricci_all hE hx hsym
  unfold einstein4
  rw [hij, scalarCurv4_static hE hx hsym, g4_succ_succ]
  obtain ⟨hp, hNv, h2, hN, h4⟩ := shares_facts hE hx
  have hr := hE.range _ hx
  simp only [dNF, ddNF, lapU, gradSqU, psiF, NF]
  rw [N_form' hr.1]
  simp only [psi_form] at hp h2 ⊢
  have h2e : (2:ℝ) - (1 + Uf (space4 X) / 2) = 1 - Uf (space4 X) / 2 := by ring
  rw [h2e] at h2 ⊢
  have hA : 1 - Uf (space4 X) / 2 ≠ 0 := h2
  have hA' : 2 - Uf (space4 X) ≠ 0 := by intro h; linarith [hr.2]
  have hB : 2 + Uf (space4 X) ≠ 0 := by intro h; linarith [hr.1]
  have hB' : 1 + Uf (space4 X) / 2 ≠ 0 := hp
  by_cases hij' : i = j
  · subst hij'
    simp only [ite_true]
    field_simp
    ring
  · simp only [hij', ite_false]
    field_simp
    ring

/-- The trace `Σ_i G_ii = -4 U ΔU / (4 - U²)`. -/
theorem einstein4_trace (hE : Excess Uf dU ddU W) {X : Fin 4 → ℝ} (hx : space4 X ∈ W)
    (hsym : ∀ a b : Fin 3, ddU (space4 X) a b = ddU (space4 X) b a) :
    einstein4 (g4 Uf) (g4i Uf) X (0 : Fin 3).succ (0 : Fin 3).succ +
      einstein4 (g4 Uf) (g4i Uf) X (1 : Fin 3).succ (1 : Fin 3).succ +
      einstein4 (g4 Uf) (g4i Uf) X (2 : Fin 3).succ (2 : Fin 3).succ =
      -4 * Uf (space4 X) * lapU ddU (space4 X) / (4 - Uf (space4 X) ^ 2) := by
  have hr := hE.range _ hx
  have h4 : 4 - Uf (space4 X) ^ 2 ≠ 0 := by nlinarith [hr.1, hr.2]
  rw [einstein4_ij hE hx hsym, einstein4_ij hE hx hsym, einstein4_ij hE hx hsym]
  simp only [lapU, gradSqU, ite_true]
  field_simp
  ring

/-- Static dust is not a solution: if all spatial `G_ij` vanish at a point of the region
(no pressure), then `U ΔU = 0` there; with `ΔU = -4πρψ⁵` this is `U ρ = 0`. -/
theorem no_static_dust (hE : Excess Uf dU ddU W) {X : Fin 4 → ℝ} (hx : space4 X ∈ W)
    (hsym : ∀ a b : Fin 3, ddU (space4 X) a b = ddU (space4 X) b a)
    (hG : ∀ i j : Fin 3, einstein4 (g4 Uf) (g4i Uf) X i.succ j.succ = 0) :
    Uf (space4 X) * lapU ddU (space4 X) = 0 := by
  have hr := hE.range _ hx
  have h4 : 4 - Uf (space4 X) ^ 2 ≠ 0 := by nlinarith [hr.1, hr.2]
  have := einstein4_trace hE hx hsym
  rw [hG, hG, hG] at this
  have h0 : -4 * Uf (space4 X) * lapU ddU (space4 X) / (4 - Uf (space4 X) ^ 2) = 0 := by
    linarith
  rw [div_eq_zero_iff] at h0
  rcases h0 with h0 | h0
  · linarith
  · exact absurd h0 h4

/-- **Collecting theorem.** For a general excess `U` with `|U| < 2` on an open set, the shares'
static metric satisfies `G₀₀ = 8πρN²` iff `ΔU = -4πρψ⁵`, `G₀ᵢ = 0`, and `G_ij` is the explicit
stress above (a conclusion about `TR.psi`, `TR.N`; nothing assumed about the law). -/
theorem einstein_at_rest_with_source (hE : Excess Uf dU ddU W) {X : Fin 4 → ℝ}
    (hx : space4 X ∈ W) (hsym : ∀ a b : Fin 3, ddU (space4 X) a b = ddU (space4 X) b a) (ρ : ℝ) :
    (scalarCurv3 (conf3 (psiF Uf)) (conf3Inv (psiF Uf)) (space4 X) = 16 * π * ρ ↔
        lapU ddU (space4 X) = -4 * π * ρ * psi (Uf (space4 X)) ^ 5) ∧
    (einstein4 (g4 Uf) (g4i Uf) X 0 0 = 8 * π * ρ * NF Uf (space4 X) ^ 2 ↔
        lapU ddU (space4 X) = -4 * π * ρ * psi (Uf (space4 X)) ^ 5) ∧
    (∀ j : Fin 3, einstein4 (g4 Uf) (g4i Uf) X 0 j.succ = 0 ∧
        einstein4 (g4 Uf) (g4i Uf) X j.succ 0 = 0) ∧
    (∀ i j : Fin 3, einstein4 (g4 Uf) (g4i Uf) X i.succ j.succ =
      2 * (Uf (space4 X) * (ddU (space4 X) i j - (if i = j then lapU ddU (space4 X) else 0)) -
        3 * dU (space4 X) i * dU (space4 X) j +
        (if i = j then gradSqU dU (space4 X) else 0)) / (4 - Uf (space4 X) ^ 2)) :=
  ⟨hamiltonian_iff_poisson hE hx hsym ρ, einstein00_iff_poisson hE hx hsym ρ,
    einstein4_0i hE hx hsym, einstein4_ij hE hx hsym⟩

end

end Mixed.Gravity.EinsteinAtRestWithSource

#print axioms Mixed.Gravity.EinsteinAtRestWithSource.einstein_at_rest_with_source
