import Mathlib
import Physics.Gravity.TwoRulesGiveSchwarzschild
import Physics.Gravity.GravityTests

/-!
# Einstein's equations at first order from the model's shares

**Records:** CRY-759
**Shows:**
- **First-order metric perturbation read off the model's shares (`TR.N_sq_bound`, `TR.psi_four_bound`, `GT.ppn_beta_gamma_one`):**
- For the static isotropic model metric `gShares U X = diag(-N(U(x))², ψ(U(x))⁴, ψ(U(x))⁴, ψ(U(x))⁴)` (`x = space4 X`) and flat Minkowski metric `eta4 = diag(-1, 1, 1, 1)`, the first-order perturbation `hShares U X = diag(2 U(x), 2 U(x), 2 U(x), 2 U(x))` (`h₀₀ = 2U`, `hᵢⱼ = 2U δᵢⱼ`, `γ = 1`) matches `gShares U X - eta4`.
- At `ε = 0`, `HasDerivAt (fun ε => gShares (fun x => ε * U x) X μ ν) (hShares U X μ ν) 0` (`gShares_hasDerivAt_eps`), and `γ = 1` is uniquely forced (`GT.ppn_beta_gamma_one`).
- **General linearized GR from coordinate `deriv` (`partial4`, `partialS4`):**
- Trace `linTrace`, trace-reversed perturbation `hbar = h - ½ η (tr h)`, harmonic-gauge divergence `divHbar h X ν = ∂^μ h̄_{μν}`, linearized Christoffel symbols `linChristoffel`, linearized Ricci tensor from Christoffel derivatives `linRicciFromChristoffel`, explicit second-derivative formula `linRicci h X μ ν = ½ (∂_σ.
**Does not show:**
- Derivation of the two working rules (`N = α/ω`, `ψ = 2ω`) or of the harmonic share profile `U = M / ρ` on the discrete net (`RadialHarmonicOnTheShares`, `MeanValueToLaplaceOnTheNet`).
- Time-dependent sources and the dynamical field law `□ Ψ_{μν} = -κ T_{μν}` (`FLOW` in a working note of the archive is not derived from the model's discrete net).
- Second-order and higher nonlinear Einstein terms (`O(U²)` and beyond; see `EinsteinAtRestFromTheShares` for the exact static vacuum equations).
- `hU : ContDiff ℝ 2 U`: twice continuously differentiable spatial potential `U : (Fin 3 → ℝ) → ℝ` (Poisson's equation is NOT assumed; it is derived as equivalent to `G^{(1)}_{00} = 8π ρ`).
**Rests on:** ClockAndRulerRules, HamiltonianMotion, HarmonicShares, RadialHarmonicExcess
-/

namespace Physics.Gravity.EinsteinFirstOrderFromTheShares

open Real Filter Topology Finset
open scoped ContDiff
open Physics.Gravity.TwoRulesGiveSchwarzschild
open Physics.Gravity.GravityTests

/-! ## §1. Coordinate updates, Minkowski metric, and the tower's perturbation `hShares` -/

/-- Update coordinate `a` of `x : Fin 3 → ℝ` to `s`. -/
def update3 (x : Fin 3 → ℝ) (a : Fin 3) (s : ℝ) : Fin 3 → ℝ :=
  fun j => if j = a then s else x j

@[simp] lemma update3_self (x : Fin 3 → ℝ) (a : Fin 3) (s : ℝ) : update3 x a s a = s := by
  simp [update3]

@[simp] lemma update3_of_ne (x : Fin 3 → ℝ) {a j : Fin 3} (h : j ≠ a) (s : ℝ) :
    update3 x a s j = x j := by
  simp [update3, h]

@[simp] lemma update3_eq_self (x : Fin 3 → ℝ) (a : Fin 3) : update3 x a (x a) = x := by
  ext j; by_cases h : j = a <;> simp [update3, h]

lemma update3_eq_add_smul (x : Fin 3 → ℝ) (a : Fin 3) (s : ℝ) :
    update3 x a s = x + (s - x a) • Pi.single a (1 : ℝ) := by
  ext j
  by_cases h : j = a
  · subst h; simp [update3]
  · simp [update3, h]

lemma continuous_update3 (x : Fin 3 → ℝ) (a : Fin 3) : Continuous (fun s => update3 x a s) := by
  refine continuous_pi fun j => ?_
  by_cases h : j = a
  · simpa [update3, h] using continuous_id'
  · simpa [update3, h] using continuous_const

/-- Update coordinate `a` of `X : Fin 4 → ℝ` to `s`. -/
def update4 (X : Fin 4 → ℝ) (a : Fin 4) (s : ℝ) : Fin 4 → ℝ :=
  fun j => if j = a then s else X j

@[simp] lemma update4_self (X : Fin 4 → ℝ) (a : Fin 4) (s : ℝ) : update4 X a s a = s := by
  simp [update4]

@[simp] lemma update4_of_ne (X : Fin 4 → ℝ) {a j : Fin 4} (h : j ≠ a) (s : ℝ) :
    update4 X a s j = X j := by
  simp [update4, h]

@[simp] lemma update4_eq_self (X : Fin 4 → ℝ) (a : Fin 4) : update4 X a (X a) = X := by
  ext j; by_cases h : j = a <;> simp [update4, h]

lemma update4_eq_add_smul (X : Fin 4 → ℝ) (a : Fin 4) (s : ℝ) :
    update4 X a s = X + (s - X a) • Pi.single a (1 : ℝ) := by
  ext j
  by_cases h : j = a
  · subst h; simp [update4]
  · simp [update4, h]

lemma continuous_update4 (X : Fin 4 → ℝ) (a : Fin 4) : Continuous (fun s => update4 X a s) := by
  refine continuous_pi fun j => ?_
  by_cases h : j = a
  · simpa [update4, h] using continuous_id'
  · simpa [update4, h] using continuous_const

/-- Spatial projection `X ↦ (X 1, X 2, X 3)` of `X : Fin 4 → ℝ`. -/
def space4 (X : Fin 4 → ℝ) : Fin 3 → ℝ := fun i => X i.succ

@[simp] lemma space4_update4_zero (X : Fin 4 → ℝ) (s : ℝ) :
    space4 (update4 X 0 s) = space4 X := by
  ext i; simp [space4, update4]

@[simp] lemma space4_update4_succ (X : Fin 4 → ℝ) (a : Fin 3) (s : ℝ) :
    space4 (update4 X a.succ s) = update3 (space4 X) a s := by
  ext i
  by_cases h : i = a
  · subst h; simp [space4, update4, update3]
  · simp [space4, update4, update3, h, Fin.succ_inj]

lemma continuous_space4 : Continuous space4 := by
  refine continuous_pi fun i => continuous_apply i.succ

lemma contDiff_space4 : ContDiff ℝ 2 space4 := by
  refine contDiff_pi.2 fun i => ?_
  change ContDiff ℝ 2 (fun x : Fin 4 → ℝ => x i.succ)
  fun_prop

/-- Flat Minkowski metric `η = diag(-1, 1, 1, 1)`. -/
def eta4 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![-1, 1, 1, 1]

@[simp] lemma eta4_zero_zero : eta4 0 0 = -1 := by simp [eta4]

@[simp] lemma eta4_succ_succ (i j : Fin 3) :
    eta4 i.succ j.succ = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [eta4]

@[simp] lemma eta4_zero_succ (j : Fin 3) : eta4 0 j.succ = 0 := by
  fin_cases j <;> simp [eta4]

@[simp] lemma eta4_succ_zero (i : Fin 3) : eta4 i.succ 0 = 0 := by
  fin_cases i <;> simp [eta4]

lemma eta4_symm (μ ν : Fin 4) : eta4 μ ν = eta4 ν μ := by
  fin_cases μ <;> fin_cases ν <;> simp [eta4]

lemma eta4_eq_zero_of_ne {μ ν : Fin 4} (h : μ ≠ ν) : eta4 μ ν = 0 := by
  simp [eta4, Matrix.diagonal_apply_ne _ h]

lemma eta4_sq (μ : Fin 4) : eta4 μ μ * eta4 μ μ = 1 := by
  fin_cases μ <;> simp [eta4]

/-- Exact static isotropic 4D metric of the tower's shares `TR.N` and `TR.psi`. -/
noncomputable def gShares (U : (Fin 3 → ℝ) → ℝ) (X : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let u := U (space4 X)
  Matrix.diagonal ![-(N u ^ 2), psi u ^ 4, psi u ^ 4, psi u ^ 4]

/-- First-order metric perturbation `h_{00} = 2 U`, `h_{ij} = 2 U δ_{ij}` read off `TR.N_sq_bound`
and `TR.psi_four_bound`. -/
noncomputable def hShares (U : (Fin 3 → ℝ) → ℝ) (X : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let u := U (space4 X)
  Matrix.diagonal ![2 * u, 2 * u, 2 * u, 2 * u]

lemma hShares_symm (U : (Fin 3 → ℝ) → ℝ) (X : Fin 4 → ℝ) (μ ν : Fin 4) :
    hShares U X μ ν = hShares U X ν μ := by
  fin_cases μ <;> fin_cases ν <;> simp [hShares]

@[simp] lemma hShares_zero_zero (U : (Fin 3 → ℝ) → ℝ) (X : Fin 4 → ℝ) :
    hShares U X 0 0 = 2 * U (space4 X) := by
  simp [hShares]

@[simp] lemma hShares_succ_succ (U : (Fin 3 → ℝ) → ℝ) (X : Fin 4 → ℝ) (i j : Fin 3) :
    hShares U X i.succ j.succ = if i = j then 2 * U (space4 X) else 0 := by
  fin_cases i <;> fin_cases j <;> simp [hShares]

@[simp] lemma hShares_zero_succ (U : (Fin 3 → ℝ) → ℝ) (X : Fin 4 → ℝ) (j : Fin 3) :
    hShares U X 0 j.succ = 0 := by
  fin_cases j <;> simp [hShares]

@[simp] lemma hShares_succ_zero (U : (Fin 3 → ℝ) → ℝ) (X : Fin 4 → ℝ) (i : Fin 3) :
    hShares U X i.succ 0 = 0 := by
  fin_cases i <;> simp [hShares]

/-- **First-order metric perturbation from `TR.N_sq_bound` and `TR.psi_four_bound`.**
On `0 ≤ U(x) ≤ 1`, `gShares U X` equals `eta4 + hShares U X` up to explicit `O(U²)` remainders
(and `O(U³)` once the `β = 1`, `γ = 1` quadratic terms are included). -/
theorem gShares_first_order_bound (U : (Fin 3 → ℝ) → ℝ) (X : Fin 4 → ℝ)
    (h0 : 0 ≤ U (space4 X)) (h1 : U (space4 X) ≤ 1) :
    let u := U (space4 X)
    |gShares U X 0 0 - (eta4 0 0 + hShares U X 0 0 - 2 * u ^ 2)| ≤ 2 * u ^ 3 ∧
    |gShares U X 0 0 - (eta4 0 0 + hShares U X 0 0)| ≤ 4 * u ^ 2 ∧
    (∀ i j : Fin 3,
      |gShares U X i.succ j.succ - (eta4 i.succ j.succ + hShares U X i.succ j.succ)| ≤ 3 * u ^ 2) ∧
    (∀ i : Fin 3,
      |gShares U X i.succ i.succ - (eta4 i.succ i.succ + hShares U X i.succ i.succ + 3 / 2 * u ^ 2)| ≤
        9 / 16 * u ^ 3) ∧
    (∀ j : Fin 3, gShares U X 0 j.succ = 0 ∧ eta4 0 j.succ + hShares U X 0 j.succ = 0) ∧
    (∀ i : Fin 3, gShares U X i.succ 0 = 0 ∧ eta4 i.succ 0 + hShares U X i.succ 0 = 0) := by
  intro u
  have hN := N_sq_bound h0 h1
  have hP := psi_four_bound h0 h1
  have hP1 : |psi u ^ 4 - (1 + 2 * 1 * u)| ≤ 3 * u ^ 2 := ppn_beta_gamma_one.2.1 u h0 h1
  have hg00 : gShares U X 0 0 - (eta4 0 0 + hShares U X 0 0 - 2 * u ^ 2) =
      -(N u ^ 2 - (1 - 2 * u + 2 * u ^ 2)) := by
    simp [gShares, eta4, hShares]; ring
  have hg00_lin : |gShares U X 0 0 - (eta4 0 0 + hShares U X 0 0)| ≤ 4 * u ^ 2 := by
    have hsplit : gShares U X 0 0 - (eta4 0 0 + hShares U X 0 0) =
        -(N u ^ 2 - (1 - 2 * u + 2 * u ^ 2)) - 2 * u ^ 2 := by
      simp [gShares, eta4, hShares]; ring
    rw [hsplit]
    have htri := abs_sub (-(N u ^ 2 - (1 - 2 * u + 2 * u ^ 2))) (2 * u ^ 2)
    rw [abs_neg, abs_of_nonneg (by positivity : 0 ≤ 2 * u ^ 2)] at htri
    have hcu : 2 * u ^ 3 ≤ 2 * u ^ 2 := by nlinarith [sq_nonneg u]
    linarith
  refine ⟨?_, hg00_lin, ?_, ?_, ?_, ?_⟩
  · rw [hg00, abs_neg]; exact hN
  · intro i j
    by_cases hij : i = j
    · subst hij
      have hdiag : gShares U X i.succ i.succ - (eta4 i.succ i.succ + hShares U X i.succ i.succ) =
          psi u ^ 4 - (1 + 2 * 1 * u) := by
        fin_cases i <;> simp [gShares, eta4, hShares] <;> ring
      rw [hdiag]; exact hP1
    · fin_cases i <;> fin_cases j <;> simp_all [gShares, eta4, hShares] <;> positivity
  · intro i
    have hdiag : gShares U X i.succ i.succ -
        (eta4 i.succ i.succ + hShares U X i.succ i.succ + 3 / 2 * u ^ 2) =
        psi u ^ 4 - (1 + 2 * u + 3 / 2 * u ^ 2) := by
      fin_cases i <;> simp [gShares, eta4, hShares] <;> ring
    rw [hdiag]; exact hP
  · intro j; fin_cases j <;> simp [gShares, eta4, hShares]
  · intro i; fin_cases i <;> simp [gShares, eta4, hShares]

/-- **Exact `ε = 0` linearization of the tower's metric `gShares (ε U)`.** -/
theorem gShares_hasDerivAt_eps (U : (Fin 3 → ℝ) → ℝ) (X : Fin 4 → ℝ) (μ ν : Fin 4) :
    HasDerivAt (fun ε => gShares (fun x => ε * U x) X μ ν) (hShares U X μ ν) 0 := by
  set u := U (space4 X)
  have hN : HasDerivAt (fun ε => -(N (ε * u) ^ 2)) (2 * u) 0 := by
    have hev : (fun ε => -(N (ε * u) ^ 2)) =ᶠ[𝓝 (0 : ℝ)]
        (fun ε => -((2 - ε * u) ^ 2 / (2 + ε * u) ^ 2)) := by
      have hcont : Continuous (fun ε : ℝ => ε * u) := continuous_id.mul continuous_const
      have hmem : ∀ᶠ ε in 𝓝 (0 : ℝ), -2 < ε * u :=
        hcont.continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds (by norm_num))
      filter_upwards [hmem] with ε hε
      rw [N_form hε, div_pow]
    have hnum : HasDerivAt (fun ε : ℝ => (2 - ε * u) ^ 2) (-4 * u) 0 := by
      have h1 : HasDerivAt (fun ε : ℝ => 2 - ε * u) (-u) 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) 2).fun_sub ((hasDerivAt_id' (0 : ℝ)).mul_const u)
      refine (h1.fun_pow 2).congr_deriv ?_
      ring
    have hden : HasDerivAt (fun ε : ℝ => (2 + ε * u) ^ 2) (4 * u) 0 := by
      have h1 : HasDerivAt (fun ε : ℝ => 2 + ε * u) u 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) 2).fun_add ((hasDerivAt_id' (0 : ℝ)).mul_const u)
      refine (h1.fun_pow 2).congr_deriv ?_
      ring
    have hq := (hnum.fun_div hden (by norm_num)).fun_neg
    have hq' : HasDerivAt (fun ε : ℝ => -((2 - ε * u) ^ 2 / (2 + ε * u) ^ 2)) (2 * u) 0 := by
      refine hq.congr_deriv ?_
      norm_num; ring
    exact hq'.congr_of_eventuallyEq hev
  have hP : HasDerivAt (fun ε => psi (ε * u) ^ 4) (2 * u) 0 := by
    have hfun : (fun ε : ℝ => psi (ε * u) ^ 4) = fun ε => (1 + ε * u / 2) ^ 4 := by
      ext ε; rw [psi_form]
    rw [hfun]
    have h1 : HasDerivAt (fun ε : ℝ => 1 + ε * u / 2) (u / 2) 0 := by
      have h := (((hasDerivAt_id' (0 : ℝ)).mul_const u).div_const 2).const_add 1
      refine h.congr_deriv ?_; ring
    refine (h1.fun_pow 4).congr_deriv ?_
    ring
  fin_cases μ <;> fin_cases ν <;>
    simp only [gShares, hShares, Matrix.diagonal_apply_eq]
  · exact hN
  · exact hasDerivAt_const 0 0
  · exact hasDerivAt_const 0 0
  · exact hasDerivAt_const 0 0
  · exact hasDerivAt_const 0 0
  · exact hP
  · exact hasDerivAt_const 0 0
  · exact hasDerivAt_const 0 0
  · exact hasDerivAt_const 0 0
  · exact hasDerivAt_const 0 0
  · exact hP
  · exact hasDerivAt_const 0 0
  · exact hasDerivAt_const 0 0
  · exact hasDerivAt_const 0 0
  · exact hasDerivAt_const 0 0
  · exact hP

/-! ## §2. Partial derivatives, `ContDiffAt` symmetry, Laplacian, and d'Alembertian -/

/-- Coordinate partial derivative `∂_a f` of a 3D scalar field `f : (Fin 3 → ℝ) → ℝ`. -/
noncomputable def partialS3 (f : (Fin 3 → ℝ) → ℝ) (a : Fin 3) (x : Fin 3 → ℝ) : ℝ :=
  deriv (fun s => f (update3 x a s)) (x a)

/-- Coordinate partial derivative `∂_a f` of a 4D scalar field `f : (Fin 4 → ℝ) → ℝ`. -/
noncomputable def partialS4 (f : (Fin 4 → ℝ) → ℝ) (a : Fin 4) (X : Fin 4 → ℝ) : ℝ :=
  deriv (fun s => f (update4 X a s)) (X a)

/-- Coordinate partial derivative `∂_a (h_{μν})` at `X : Fin 4 → ℝ`. -/
noncomputable def partial4 (h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (a : Fin 4) (X : Fin 4 → ℝ) (μ ν : Fin 4) : ℝ :=
  deriv (fun s => h (update4 X a s) μ ν) (X a)

/-- 3D Cartesian Laplacian `ΔU = ∂₀² U + ∂₁² U + ∂₂² U`. -/
noncomputable def laplacian3 (U : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : ℝ :=
  ∑ a : Fin 3, partialS3 (fun y => partialS3 U a y) a x

/-- 4D Minkowski d'Alembertian `□ f = η^{αβ} ∂_α ∂_β f = -∂₀² f + ∂₁² f + ∂₂² f + ∂₃² f`. -/
noncomputable def box4 (f : (Fin 4 → ℝ) → ℝ) (X : Fin 4 → ℝ) : ℝ :=
  ∑ α : Fin 4, eta4 α α * partialS4 (fun Y => partialS4 f α Y) α X

private lemma hasDerivAt_update3 (x : Fin 3 → ℝ) (a : Fin 3) :
    HasDerivAt (fun s => update3 x a s) (Pi.single a (1 : ℝ)) (x a) := by
  have hfun : (fun s => update3 x a s) = fun s => x + (s - x a) • Pi.single a (1 : ℝ) := by
    ext s j; exact congrFun (update3_eq_add_smul x a s) j
  rw [hfun]
  have hs : HasDerivAt (fun s : ℝ => s - x a) 1 (x a) := by
    simpa using (hasDerivAt_id' (x a)).sub_const (x a)
  have hsm := (hs.smul_const (Pi.single a (1 : ℝ))).const_add x
  simpa using hsm

private lemma hasDerivAt_update4 (X : Fin 4 → ℝ) (a : Fin 4) :
    HasDerivAt (fun s => update4 X a s) (Pi.single a (1 : ℝ)) (X a) := by
  have hfun : (fun s => update4 X a s) = fun s => X + (s - X a) • Pi.single a (1 : ℝ) := by
    ext s j; exact congrFun (update4_eq_add_smul X a s) j
  rw [hfun]
  have hs : HasDerivAt (fun s : ℝ => s - X a) 1 (X a) := by
    simpa using (hasDerivAt_id' (X a)).sub_const (X a)
  have hsm := (hs.smul_const (Pi.single a (1 : ℝ))).const_add X
  simpa using hsm

lemma partialS3_eq_fderiv {f : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ} (hf : DifferentiableAt ℝ f x)
    (a : Fin 3) :
    partialS3 f a x = fderiv ℝ f x (Pi.single a 1) := by
  unfold partialS3
  have hf' : HasFDerivAt f (fderiv ℝ f x) (update3 x a (x a)) := by
    simpa [update3_eq_self] using hf.hasFDerivAt
  exact (hf'.comp_hasDerivAt (x a) (hasDerivAt_update3 x a)).deriv

lemma partialS4_eq_fderiv {f : (Fin 4 → ℝ) → ℝ} {X : Fin 4 → ℝ} (hf : DifferentiableAt ℝ f X)
    (a : Fin 4) :
    partialS4 f a X = fderiv ℝ f X (Pi.single a 1) := by
  unfold partialS4
  have hf' : HasFDerivAt f (fderiv ℝ f X) (update4 X a (X a)) := by
    simpa [update4_eq_self] using hf.hasFDerivAt
  exact (hf'.comp_hasDerivAt (X a) (hasDerivAt_update4 X a)).deriv

lemma partialS3_snd_eq_fderiv {f : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ} (hf : ContDiffAt ℝ 2 f x)
    (a b : Fin 3) :
    partialS3 (fun y => partialS3 f a y) b x =
      fderiv ℝ (fderiv ℝ f) x (Pi.single b 1) (Pi.single a 1) := by
  obtain ⟨u, hu, h'u⟩ :=
    (hf.of_le le_rfl).contDiffOn (m := 2) (by simp) (by simp)
  rcases mem_nhds_iff.1 hu with ⟨v, vu, v_open, xv⟩
  have hev : (fun s => partialS3 f a (update3 x b s)) =ᶠ[𝓝 (x b)]
      (fun s => fderiv ℝ f (update3 x b s) (Pi.single a 1)) := by
    have hmem : ∀ᶠ s in 𝓝 (x b), update3 x b s ∈ v :=
      (continuous_update3 x b).continuousAt.preimage_mem_nhds
        (v_open.mem_nhds (by simpa [update3_eq_self] using xv))
    filter_upwards [hmem] with s hs
    have hd : DifferentiableAt ℝ f (update3 x b s) :=
      ((h'u.mono vu (update3 x b s) hs).contDiffAt (v_open.mem_nhds hs)).differentiableAt
        two_ne_zero
    exact partialS3_eq_fderiv hd a
  rw [show partialS3 (fun y => partialS3 f a y) b x =
      deriv (fun s => partialS3 f a (update3 x b s)) (x b) from rfl]
  rw [Filter.EventuallyEq.deriv_eq hev]
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt one_ne_zero
  have hclm := hdf.hasFDerivAt.clm_apply (hasFDerivAt_const (Pi.single a (1 : ℝ)) x)
  rw [← update3_eq_self x b] at hclm
  have hcomp := hclm.comp_hasDerivAt (x b) (hasDerivAt_update3 x b)
  simpa [Function.comp_def] using hcomp.deriv

lemma partialS3_comm {f : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ} (hf : ContDiffAt ℝ 2 f x)
    (a b : Fin 3) :
    partialS3 (fun y => partialS3 f a y) b x = partialS3 (fun y => partialS3 f b y) a x := by
  rw [partialS3_snd_eq_fderiv hf a b, partialS3_snd_eq_fderiv hf b a]
  exact (hf.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField]))
    (Pi.single b 1) (Pi.single a 1)

lemma partialS4_snd_eq_fderiv {f : (Fin 4 → ℝ) → ℝ} {X : Fin 4 → ℝ} (hf : ContDiffAt ℝ 2 f X)
    (a b : Fin 4) :
    partialS4 (fun Y => partialS4 f a Y) b X =
      fderiv ℝ (fderiv ℝ f) X (Pi.single b 1) (Pi.single a 1) := by
  obtain ⟨u, hu, h'u⟩ :=
    (hf.of_le le_rfl).contDiffOn (m := 2) (by simp) (by simp)
  rcases mem_nhds_iff.1 hu with ⟨v, vu, v_open, Xv⟩
  have hev : (fun s => partialS4 f a (update4 X b s)) =ᶠ[𝓝 (X b)]
      (fun s => fderiv ℝ f (update4 X b s) (Pi.single a 1)) := by
    have hmem : ∀ᶠ s in 𝓝 (X b), update4 X b s ∈ v :=
      (continuous_update4 X b).continuousAt.preimage_mem_nhds
        (v_open.mem_nhds (by simpa [update4_eq_self] using Xv))
    filter_upwards [hmem] with s hs
    have hd : DifferentiableAt ℝ f (update4 X b s) :=
      ((h'u.mono vu (update4 X b s) hs).contDiffAt (v_open.mem_nhds hs)).differentiableAt
        two_ne_zero
    exact partialS4_eq_fderiv hd a
  rw [show partialS4 (fun Y => partialS4 f a Y) b X =
      deriv (fun s => partialS4 f a (update4 X b s)) (X b) from rfl]
  rw [Filter.EventuallyEq.deriv_eq hev]
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) X :=
    (hf.fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt one_ne_zero
  have hclm := hdf.hasFDerivAt.clm_apply (hasFDerivAt_const (Pi.single a (1 : ℝ)) X)
  rw [← update4_eq_self X b] at hclm
  have hcomp := hclm.comp_hasDerivAt (X b) (hasDerivAt_update4 X b)
  simpa [Function.comp_def] using hcomp.deriv

lemma partialS4_comm {f : (Fin 4 → ℝ) → ℝ} {X : Fin 4 → ℝ} (hf : ContDiffAt ℝ 2 f X)
    (a b : Fin 4) :
    partialS4 (fun Y => partialS4 f a Y) b X = partialS4 (fun Y => partialS4 f b Y) a X := by
  rw [partialS4_snd_eq_fderiv hf a b, partialS4_snd_eq_fderiv hf b a]
  exact (hf.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField]))
    (Pi.single b 1) (Pi.single a 1)

lemma partialS4_linear {f g : (Fin 4 → ℝ) → ℝ} {X : Fin 4 → ℝ}
    (hf : DifferentiableAt ℝ f X) (hg : DifferentiableAt ℝ g X) (c d : ℝ) (a : Fin 4) :
    partialS4 (fun Y => c * f Y + d * g Y) a X = c * partialS4 f a X + d * partialS4 g a X := by
  rw [partialS4_eq_fderiv ((hf.const_mul c).fun_add (hg.const_mul d)) a,
    partialS4_eq_fderiv hf a, partialS4_eq_fderiv hg a]
  have hadd := ((hf.hasFDerivAt.const_mul c).fun_add (hg.hasFDerivAt.const_mul d)).fderiv
  rw [hadd]
  simp

lemma partialS4_add {f g : (Fin 4 → ℝ) → ℝ} {X : Fin 4 → ℝ}
    (hf : DifferentiableAt ℝ f X) (hg : DifferentiableAt ℝ g X) (a : Fin 4) :
    partialS4 (fun Y => f Y + g Y) a X = partialS4 f a X + partialS4 g a X := by
  simpa using partialS4_linear hf hg 1 1 a

lemma partialS4_sub {f g : (Fin 4 → ℝ) → ℝ} {X : Fin 4 → ℝ}
    (hf : DifferentiableAt ℝ f X) (hg : DifferentiableAt ℝ g X) (a : Fin 4) :
    partialS4 (fun Y => f Y - g Y) a X = partialS4 f a X - partialS4 g a X := by
  have h := partialS4_linear hf hg 1 (-1) a
  simpa [sub_eq_add_neg] using h

lemma partialS4_const_mul {f : (Fin 4 → ℝ) → ℝ} {X : Fin 4 → ℝ}
    (hf : DifferentiableAt ℝ f X) (c : ℝ) (a : Fin 4) :
    partialS4 (fun Y => c * f Y) a X = c * partialS4 f a X := by
  simpa using partialS4_linear hf (differentiableAt_const (0 : ℝ)) c 0 a

lemma partialS4_sum {ι : Type*} (s : Finset ι) (F : ι → (Fin 4 → ℝ) → ℝ) {X : Fin 4 → ℝ}
    (hF : ∀ i ∈ s, DifferentiableAt ℝ (F i) X) (a : Fin 4) :
    partialS4 (fun Y => ∑ i ∈ s, F i Y) a X = ∑ i ∈ s, partialS4 (F i) a X := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [partialS4, deriv_const]
  | insert i s hi ih =>
    have hFi : DifferentiableAt ℝ (F i) X := hF i (Finset.mem_insert_self i s)
    have hFs : DifferentiableAt ℝ (fun Y => ∑ j ∈ s, F j Y) X :=
      DifferentiableAt.fun_sum fun j hj => hF j (Finset.mem_insert_of_mem hj)
    have hfun : (fun Y => ∑ j ∈ insert i s, F j Y) = fun Y => F i Y + ∑ j ∈ s, F j Y := by
      ext Y; exact Finset.sum_insert hi
    rw [hfun, partialS4_add hFi hFs a, Finset.sum_insert hi,
      ih (fun j hj => hF j (Finset.mem_insert_of_mem hj))]

private lemma partialS4_contDiffAt_one {f : (Fin 4 → ℝ) → ℝ} {X : Fin 4 → ℝ}
    (hf : ContDiffAt ℝ 2 f X) (a : Fin 4) :
    DifferentiableAt ℝ (fun Y => partialS4 f a Y) X := by
  obtain ⟨u, hu, h'u⟩ :=
    (hf.of_le le_rfl).contDiffOn (m := 2) (by simp) (by simp)
  rcases mem_nhds_iff.1 hu with ⟨v, vu, v_open, Xv⟩
  have hev : (fun Y => partialS4 f a Y) =ᶠ[𝓝 X] fun Y => fderiv ℝ f Y (Pi.single a 1) := by
    filter_upwards [v_open.mem_nhds Xv] with Y hY
    have hd : DifferentiableAt ℝ f Y :=
      ((h'u.mono vu Y hY).contDiffAt (v_open.mem_nhds hY)).differentiableAt two_ne_zero
    exact partialS4_eq_fderiv hd a
  have hdf : DifferentiableAt ℝ (fun Y => fderiv ℝ f Y (Pi.single a 1)) X :=
    ((hf.fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt
      one_ne_zero).clm_apply (differentiableAt_const _)
  exact hdf.congr_of_eventuallyEq hev

lemma box4_linear {f g : (Fin 4 → ℝ) → ℝ} {X : Fin 4 → ℝ}
    (hf : ContDiffAt ℝ 2 f X) (hg : ContDiffAt ℝ 2 g X) (c d : ℝ) :
    box4 (fun Y => c * f Y + d * g Y) X = c * box4 f X + d * box4 g X := by
  obtain ⟨u₁, hu₁, h'u₁⟩ :=
    (hf.of_le le_rfl).contDiffOn (m := 2) (by simp) (by simp)
  obtain ⟨u₂, hu₂, h'u₂⟩ :=
    (hg.of_le le_rfl).contDiffOn (m := 2) (by simp) (by simp)
  rcases mem_nhds_iff.1 (Filter.inter_mem hu₁ hu₂) with ⟨v, hv, v_open, Xv⟩
  have hpf : ∀ α : Fin 4, DifferentiableAt ℝ (fun Y => partialS4 f α Y) X :=
    fun α => partialS4_contDiffAt_one hf α
  have hpg : ∀ α : Fin 4, DifferentiableAt ℝ (fun Y => partialS4 g α Y) X :=
    fun α => partialS4_contDiffAt_one hg α
  unfold box4
  have hterm : ∀ α : Fin 4,
      partialS4 (fun Y => partialS4 (fun Z => c * f Z + d * g Z) α Y) α X =
      c * partialS4 (fun Y => partialS4 f α Y) α X +
        d * partialS4 (fun Y => partialS4 g α Y) α X := by
    intro α
    have hev_s : (fun s => partialS4 (fun Z => c * f Z + d * g Z) α (update4 X α s)) =ᶠ[𝓝 (X α)]
        (fun s => c * partialS4 f α (update4 X α s) + d * partialS4 g α (update4 X α s)) := by
      have hmem : ∀ᶠ s in 𝓝 (X α), update4 X α s ∈ v :=
        (continuous_update4 X α).continuousAt.preimage_mem_nhds
          (v_open.mem_nhds (by simpa [update4_eq_self] using Xv))
      filter_upwards [hmem] with s hs
      have hdf : DifferentiableAt ℝ f (update4 X α s) :=
        ((h'u₁.mono (fun y hy => (hv hy).1) _ hs).contDiffAt (v_open.mem_nhds hs)).differentiableAt
          two_ne_zero
      have hdg : DifferentiableAt ℝ g (update4 X α s) :=
        ((h'u₂.mono (fun y hy => (hv hy).2) _ hs).contDiffAt (v_open.mem_nhds hs)).differentiableAt
          two_ne_zero
      exact partialS4_linear hdf hdg c d α
    rw [show partialS4 (fun Y => partialS4 (fun Z => c * f Z + d * g Z) α Y) α X =
        deriv (fun s => partialS4 (fun Z => c * f Z + d * g Z) α (update4 X α s)) (X α) from rfl]
    rw [Filter.EventuallyEq.deriv_eq hev_s]
    exact partialS4_linear (hpf α) (hpg α) c d α
  simp_rw [hterm, mul_add, Finset.sum_add_distrib]
  congr 1 <;> rw [Finset.mul_sum] <;> refine Finset.sum_congr rfl fun α _ => ?_ <;> ring

/-! ## §3. Linearized Christoffel, Ricci, Einstein tensors and harmonic gauge -/

/-- Trace `h = η^{μν} h_{μν}` of a metric perturbation `h`. -/
noncomputable def linTrace (h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (X : Fin 4 → ℝ) : ℝ :=
  ∑ μ : Fin 4, ∑ ν : Fin 4, eta4 μ ν * h X μ ν

lemma linTrace_eq (h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (X : Fin 4 → ℝ) :
    linTrace h X = ∑ μ : Fin 4, eta4 μ μ * h X μ μ := by
  unfold linTrace
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Finset.sum_eq_single μ]
  · intro ν _ hν; rw [eta4_eq_zero_of_ne hν.symm, zero_mul]
  · intro hmem; exact absurd (Finset.mem_univ μ) hmem

/-- Trace-reversed perturbation `h̄_{μν} = h_{μν} - ½ η_{μν} h`. -/
noncomputable def hbar (h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (X : Fin 4 → ℝ) (μ ν : Fin 4) : ℝ :=
  h X μ ν - (1 / 2) * eta4 μ ν * linTrace h X

/-- Harmonic (Lorenz/de Donder) gauge divergence `∂^μ h̄_{μν}`. -/
noncomputable def divHbar (h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (X : Fin 4 → ℝ) (ν : Fin 4) : ℝ :=
  ∑ μ : Fin 4, eta4 μ μ * partialS4 (fun Y => hbar h Y μ ν) μ X

/-- First-order Christoffel symbols `Γ^{(1)κ}_{μν} = ½ ∑_λ η^{κλ} (∂_μ h_{νλ} + ∂_ν h_{μλ} - ∂_λ h_{μν})`. -/
noncomputable def linChristoffel (h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (X : Fin 4 → ℝ) (κ μ ν : Fin 4) : ℝ :=
  (1 / 2) * ∑ lam : Fin 4, eta4 κ lam *
    (partial4 h μ X ν lam + partial4 h ν X μ lam - partial4 h lam X μ ν)

/-- Linearized Ricci tensor computed directly from linearized Christoffel symbols:
`R^{(1)}_{μν} = ∑_κ (∂_κ Γ^{(1)κ}_{μν} - ∂_ν Γ^{(1)κ}_{μκ})`. -/
noncomputable def linRicciFromChristoffel (h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (X : Fin 4 → ℝ) (μ ν : Fin 4) : ℝ :=
  ∑ κ : Fin 4,
    (partialS4 (fun Y => linChristoffel h Y κ μ ν) κ X -
      partialS4 (fun Y => linChristoffel h Y κ μ κ) ν X)

/-- Textbook second-derivative linearized Ricci tensor:
`R^{(1)}_{μν} = ½ (∂_σ ∂_μ h^σ_ν + ∂_σ ∂_ν h^σ_μ - □ h_{μν} - ∂_μ ∂_ν h)`. -/
noncomputable def linRicci (h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (X : Fin 4 → ℝ) (μ ν : Fin 4) : ℝ :=
  (1 / 2) *
    (∑ σ : Fin 4, eta4 σ σ *
        (partialS4 (fun Y => partial4 h μ Y σ ν) σ X +
          partialS4 (fun Y => partial4 h ν Y σ μ) σ X -
          partialS4 (fun Y => partial4 h σ Y μ ν) σ X) -
      partialS4 (fun Y => partialS4 (linTrace h) ν Y) μ X)

/-- Linearized Ricci scalar `R^{(1)} = η^{μν} R^{(1)}_{μν}`. -/
noncomputable def linScalarCurv (h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (X : Fin 4 → ℝ) : ℝ :=
  ∑ μ : Fin 4, ∑ ν : Fin 4, eta4 μ ν * linRicci h X μ ν

/-- Linearized Einstein tensor `G^{(1)}_{μν} = R^{(1)}_{μν} - ½ η_{μν} R^{(1)}`. -/
noncomputable def linEinstein (h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (X : Fin 4 → ℝ) (μ ν : Fin 4) : ℝ :=
  linRicci h X μ ν - (1 / 2) * eta4 μ ν * linScalarCurv h X

private lemma linTrace_contDiffAt {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ} {X : Fin 4 → ℝ}
    (hh : ∀ μ ν : Fin 4, ContDiffAt ℝ 2 (fun Y => h Y μ ν) X) :
    ContDiffAt ℝ 2 (linTrace h) X := by
  have hfun : linTrace h = fun Y => ∑ μ : Fin 4, ∑ ν : Fin 4, eta4 μ ν * h Y μ ν := rfl
  rw [hfun]
  exact ContDiffAt.sum fun μ _ => ContDiffAt.sum fun ν _ => contDiffAt_const.mul (hh μ ν)

private lemma hbar_contDiffAt {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ} {X : Fin 4 → ℝ}
    (hh : ∀ μ ν : Fin 4, ContDiffAt ℝ 2 (fun Y => h Y μ ν) X) (μ ν : Fin 4) :
    ContDiffAt ℝ 2 (fun Y => hbar h Y μ ν) X :=
  (hh μ ν).sub (contDiffAt_const.mul (linTrace_contDiffAt hh))

/-- On a neighbourhood of `X`, `h` is differentiable at all entries. -/
private lemma nhds_differentiable_of_contDiffAt
    {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ} {X : Fin 4 → ℝ}
    (hh : ∀ a b : Fin 4, ContDiffAt ℝ 2 (fun Y => h Y a b) X) :
    ∀ᶠ Y in 𝓝 X, ∀ a b : Fin 4, DifferentiableAt ℝ (fun Z => h Z a b) Y := by
  have hsingle : ∀ p : Fin 4 × Fin 4,
      ∀ᶠ Y in 𝓝 X, DifferentiableAt ℝ (fun Z => h Z p.1 p.2) Y := by
    intro p
    obtain ⟨u, hu, h'u⟩ := ((hh p.1 p.2).of_le le_rfl).contDiffOn (m := 2) (by simp) (by simp)
    rcases mem_nhds_iff.1 hu with ⟨v, vu, v_open, Xv⟩
    filter_upwards [v_open.mem_nhds Xv] with Y hY
    exact ((h'u.mono vu Y hY).contDiffAt (v_open.mem_nhds hY)).differentiableAt two_ne_zero
  rw [Filter.eventually_all]
  intro a
  rw [Filter.eventually_all]
  intro b
  exact hsingle (a, b)

/-- **Equivalence of linearized Christoffel-symbol Ricci tensor and the explicit second-derivative
formula `linRicci`** for any `C²` symmetric metric perturbation `h`. -/
theorem linRicciFromChristoffel_eq_linRicci
    {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ} {X : Fin 4 → ℝ}
    (hh : ∀ a b : Fin 4, ContDiffAt ℝ 2 (fun Y => h Y a b) X)
    (hsym : ∀ Y a b, h Y a b = h Y b a) (μ ν : Fin 4) :
    linRicciFromChristoffel h X μ ν = linRicci h X μ ν := by
  have hd1 : ∀ a b c : Fin 4, DifferentiableAt ℝ (fun Y => partial4 h a Y b c) X :=
    fun a b c => partialS4_contDiffAt_one (hh b c) a
  have hΓ_eq : ∀ (Y : Fin 4 → ℝ) (κ a b : Fin 4),
      linChristoffel h Y κ a b =
        (1 / 2) * eta4 κ κ * (partial4 h a Y b κ + partial4 h b Y a κ - partial4 h κ Y a b) := by
    intro Y κ a b
    unfold linChristoffel
    rw [Finset.sum_eq_single κ]
    · ring
    · intro lam _ hlam; rw [eta4_eq_zero_of_ne hlam.symm, zero_mul]
    · intro hmem; exact absurd (Finset.mem_univ κ) hmem
  have hder1 : ∀ κ : Fin 4,
      partialS4 (fun Y => linChristoffel h Y κ μ ν) κ X =
        (1 / 2) * eta4 κ κ *
          (partialS4 (fun Y => partial4 h μ Y κ ν) κ X +
            partialS4 (fun Y => partial4 h ν Y κ μ) κ X -
            partialS4 (fun Y => partial4 h κ Y μ ν) κ X) := by
    intro κ
    have hfun : (fun Y => linChristoffel h Y κ μ ν) =
        fun Y => (1 / 2 * eta4 κ κ) *
          (partial4 h μ Y κ ν + partial4 h ν Y κ μ - partial4 h κ Y μ ν) := by
      ext Y
      rw [hΓ_eq Y κ μ ν]
      have h1 : partial4 h μ Y ν κ = partial4 h μ Y κ ν := by
        unfold partial4; simp_rw [hsym _ ν κ]
      have h2 : partial4 h ν Y μ κ = partial4 h ν Y κ μ := by
        unfold partial4; simp_rw [hsym _ μ κ]
      rw [h1, h2]
    rw [hfun]
    rw [partialS4_const_mul (((hd1 μ κ ν).fun_add (hd1 ν κ μ)).fun_sub (hd1 κ μ ν))
      (1 / 2 * eta4 κ κ) κ]
    rw [partialS4_sub ((hd1 μ κ ν).fun_add (hd1 ν κ μ)) (hd1 κ μ ν) κ,
      partialS4_add (hd1 μ κ ν) (hd1 ν κ μ) κ]
  have hder2 : ∀ κ : Fin 4,
      partialS4 (fun Y => linChristoffel h Y κ μ κ) ν X =
        (1 / 2) * eta4 κ κ * partialS4 (fun Y => partial4 h μ Y κ κ) ν X := by
    intro κ
    have hfun : (fun Y => linChristoffel h Y κ μ κ) =
        fun Y => (1 / 2 * eta4 κ κ) * partial4 h μ Y κ κ := by
      ext Y
      rw [hΓ_eq Y κ μ κ]
      have hsym_der : partial4 h κ Y μ κ = partial4 h κ Y κ μ := by
        unfold partial4; simp_rw [hsym _ μ κ]
      rw [hsym_der]
      ring
    rw [hfun, partialS4_const_mul (hd1 μ κ κ) (1 / 2 * eta4 κ κ) ν]
  have htr_der :
      partialS4 (fun Y => partialS4 (linTrace h) ν Y) μ X =
        ∑ κ : Fin 4, eta4 κ κ * partialS4 (fun Y => partial4 h μ Y κ κ) ν X := by
    have hnhds := nhds_differentiable_of_contDiffAt hh
    have hev_s : (fun s => partialS4 (linTrace h) ν (update4 X μ s)) =ᶠ[𝓝 (X μ)]
        (fun s => ∑ κ : Fin 4, eta4 κ κ * partial4 h ν (update4 X μ s) κ κ) := by
      have hcont : ContinuousAt (update4 X μ) (X μ) := (continuous_update4 X μ).continuousAt
      have hmem : ∀ᶠ s in 𝓝 (X μ),
          ∀ a b : Fin 4, DifferentiableAt ℝ (fun Z => h Z a b) (update4 X μ s) :=
        (by simpa [update4_eq_self] using hcont.tendsto : Tendsto (update4 X μ) (𝓝 (X μ)) (𝓝 X)).eventually hnhds
      filter_upwards [hmem] with s hs
      have hfun_tr : linTrace h = fun Z => ∑ κ : Fin 4, eta4 κ κ * h Z κ κ := by
        ext Z; exact linTrace_eq h Z
      rw [hfun_tr]
      rw [partialS4_sum Finset.univ (fun κ Z => eta4 κ κ * h Z κ κ)
        (fun κ _ => (hs κ κ).const_mul (eta4 κ κ)) ν]
      refine Finset.sum_congr rfl fun κ _ => ?_
      exact partialS4_const_mul (hs κ κ) (eta4 κ κ) ν
    rw [show partialS4 (fun Y => partialS4 (linTrace h) ν Y) μ X =
        deriv (fun s => partialS4 (linTrace h) ν (update4 X μ s)) (X μ) from rfl]
    rw [Filter.EventuallyEq.deriv_eq hev_s]
    change partialS4 (fun Y => ∑ κ : Fin 4, eta4 κ κ * partial4 h ν Y κ κ) μ X = _
    rw [partialS4_sum Finset.univ (fun κ Y => eta4 κ κ * partial4 h ν Y κ κ)
      (fun κ _ => (hd1 ν κ κ).const_mul (eta4 κ κ)) μ]
    refine Finset.sum_congr rfl fun κ _ => ?_
    rw [partialS4_const_mul (hd1 ν κ κ) (eta4 κ κ) μ]
    congr 1
    exact partialS4_comm (hh κ κ) ν μ
  unfold linRicciFromChristoffel linRicci
  simp_rw [hder1, hder2]
  rw [Finset.sum_sub_distrib, htr_der]
  have hs1 : (∑ x : Fin 4, 1 / 2 * eta4 x x * partialS4 (fun Y => partial4 h μ Y x ν) x X) =
      (1 / 2) * ∑ x : Fin 4, eta4 x x * partialS4 (fun Y => partial4 h μ Y x ν) x X := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
  have hs2 : (∑ x : Fin 4, 1 / 2 * eta4 x x * partialS4 (fun Y => partial4 h ν Y x μ) x X) =
      (1 / 2) * ∑ x : Fin 4, eta4 x x * partialS4 (fun Y => partial4 h ν Y x μ) x X := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
  have hsum_split :
      (∑ x : Fin 4, 1 / 2 * eta4 x x *
        (partialS4 (fun Y => partial4 h μ Y x ν) x X +
          partialS4 (fun Y => partial4 h ν Y x μ) x X -
          partialS4 (fun Y => partial4 h x Y μ ν) x X)) =
      (1 / 2) * ∑ x : Fin 4, eta4 x x *
        (partialS4 (fun Y => partial4 h μ Y x ν) x X +
          partialS4 (fun Y => partial4 h ν Y x μ) x X -
          partialS4 (fun Y => partial4 h x Y μ ν) x X) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
  have hterm_add :
      (∑ x : Fin 4, (1 / 2 * eta4 x x *
        (partialS4 (fun Y => partial4 h μ Y x ν) x X +
          partialS4 (fun Y => partial4 h ν Y x μ) x X -
          partialS4 (fun Y => partial4 h x Y μ ν) x X))) =
      (1 / 2) * ∑ x : Fin 4, eta4 x x *
        (partialS4 (fun Y => partial4 h μ Y x ν) x X +
          partialS4 (fun Y => partial4 h ν Y x μ) x X -
          partialS4 (fun Y => partial4 h x Y μ ν) x X) := hsum_split
  have hsum2 :
      (∑ x : Fin 4, 1 / 2 * eta4 x x * partialS4 (fun Y => partial4 h μ Y x x) ν X) =
      (1 / 2) * ∑ x : Fin 4, eta4 x x * partialS4 (fun Y => partial4 h μ Y x x) ν X := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
  rw [hterm_add, hsum2]
  ring

/-- **Harmonic gauge identity for linearized Einstein equations:**
for any `C²` symmetric perturbation `h` satisfying `divHbar h Y ν = 0` near `X`,
`linRicci h X μ ν = -½ □ h_{μν}` and `linEinstein h X μ ν = -½ □ h̄_{μν}`. -/
theorem linEinstein_harmonic_gauge
    {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ} {X : Fin 4 → ℝ}
    (hh : ∀ a b : Fin 4, ContDiffAt ℝ 2 (fun Y => h Y a b) X)
    (hg : ∀ᶠ Y in 𝓝 X, ∀ ν : Fin 4, divHbar h Y ν = 0) (μ ν : Fin 4) :
    linRicci h X μ ν = -(1 / 2) * box4 (fun Y => h Y μ ν) X ∧
    linEinstein h X μ ν = -(1 / 2) * box4 (fun Y => hbar h Y μ ν) X := by
  have hnhds := nhds_differentiable_of_contDiffAt hh
  have htr_c2 : ContDiffAt ℝ 2 (linTrace h) X := linTrace_contDiffAt hh
  have hdiv_eq : ∀ᶠ Y in 𝓝 X, ∀ β : Fin 4,
      (∑ σ : Fin 4, eta4 σ σ * partial4 h σ Y σ β) =
        (1 / 2) * partialS4 (linTrace h) β Y := by
    filter_upwards [hg, hnhds] with Y hYg hYd
    intro β
    have htr_diff : DifferentiableAt ℝ (linTrace h) Y :=
      DifferentiableAt.fun_sum fun a _ =>
        DifferentiableAt.fun_sum fun b _ => (hYd a b).const_mul (eta4 a b)
    have h0 := hYg β
    unfold divHbar at h0
    have hterm : ∀ σ : Fin 4,
        eta4 σ σ * partialS4 (fun Z => hbar h Z σ β) σ Y =
          eta4 σ σ * partial4 h σ Y σ β -
            (1 / 2) * (eta4 σ σ * eta4 σ β) * partialS4 (linTrace h) σ Y := by
      intro σ
      have hfun : (fun Z => hbar h Z σ β) =
          fun Z => h Z σ β - ((1 / 2) * eta4 σ β) * linTrace h Z := by
        ext Z; unfold hbar; ring
      rw [hfun, partialS4_sub (hYd σ β) (htr_diff.const_mul _),
        partialS4_const_mul htr_diff]
      change eta4 σ σ * (partial4 h σ Y σ β - 1 / 2 * eta4 σ β * partialS4 (linTrace h) σ Y) = _
      ring
    simp_rw [hterm, Finset.sum_sub_distrib] at h0
    have hsum_tr : (∑ σ : Fin 4, (1 / 2) * (eta4 σ σ * eta4 σ β) * partialS4 (linTrace h) σ Y) =
        (1 / 2) * partialS4 (linTrace h) β Y := by
      rw [Finset.sum_eq_single β]
      · rw [eta4_sq β]; ring
      · intro σ _ hσ
        rw [eta4_eq_zero_of_ne hσ]
        ring
      · intro hmem; exact absurd (Finset.mem_univ β) hmem
    rw [hsum_tr] at h0
    linarith
  have hder_div : ∀ α β : Fin 4,
      (∑ σ : Fin 4, eta4 σ σ * partialS4 (fun Y => partial4 h α Y σ β) σ X) =
        (1 / 2) * partialS4 (fun Y => partialS4 (linTrace h) β Y) α X := by
    intro α β
    have hev_s :
        (fun s => ∑ σ : Fin 4, eta4 σ σ * partial4 h σ (update4 X α s) σ β) =ᶠ[𝓝 (X α)]
        (fun s => (1 / 2) * partialS4 (linTrace h) β (update4 X α s)) := by
      have hcont : ContinuousAt (update4 X α) (X α) := (continuous_update4 X α).continuousAt
      have hmem : ∀ᶠ s in 𝓝 (X α),
          (∑ σ : Fin 4, eta4 σ σ * partial4 h σ (update4 X α s) σ β) =
            (1 / 2) * partialS4 (linTrace h) β (update4 X α s) :=
        (by simpa [update4_eq_self] using hcont.tendsto : Tendsto (update4 X α) (𝓝 (X α)) (𝓝 X)).eventually
          (by filter_upwards [hdiv_eq] with Y hY; exact hY β)
      exact hmem
    have hlhs :
        partialS4 (fun Y => ∑ σ : Fin 4, eta4 σ σ * partial4 h σ Y σ β) α X =
          partialS4 (fun Y => (1 / 2) * partialS4 (linTrace h) β Y) α X := by
      unfold partialS4
      exact Filter.EventuallyEq.deriv_eq hev_s
    have hd1 : ∀ σ : Fin 4, DifferentiableAt ℝ (fun Y => partial4 h σ Y σ β) X :=
      fun σ => partialS4_contDiffAt_one (hh σ β) σ
    rw [partialS4_sum Finset.univ (fun σ Y => eta4 σ σ * partial4 h σ Y σ β)
      (fun σ _ => (hd1 σ).const_mul (eta4 σ σ)) α] at hlhs
    rw [partialS4_const_mul (partialS4_contDiffAt_one htr_c2 β) (1 / 2) α] at hlhs
    have hswap :
        (∑ σ : Fin 4, partialS4 (fun Y => eta4 σ σ * partial4 h σ Y σ β) α X) =
          ∑ σ : Fin 4, eta4 σ σ * partialS4 (fun Y => partial4 h α Y σ β) σ X := by
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [partialS4_const_mul (hd1 σ) (eta4 σ σ) α]
      congr 1
      exact partialS4_comm (hh σ β) σ α
    rw [hswap] at hlhs
    exact hlhs
  have hricci : ∀ a b : Fin 4, linRicci h X a b = -(1 / 2) * box4 (fun Y => h Y a b) X := by
    intro a b
    unfold linRicci box4
    have h1 := hder_div a b
    have h2 := hder_div b a
    have hsym_tr : partialS4 (fun Y => partialS4 (linTrace h) a Y) b X =
        partialS4 (fun Y => partialS4 (linTrace h) b Y) a X :=
      partialS4_comm htr_c2 a b
    have hsplit :
        (∑ σ : Fin 4, eta4 σ σ *
          (partialS4 (fun Y => partial4 h a Y σ b) σ X +
            partialS4 (fun Y => partial4 h b Y σ a) σ X -
            partialS4 (fun Y => partial4 h σ Y a b) σ X)) =
        (∑ σ : Fin 4, eta4 σ σ * partialS4 (fun Y => partial4 h a Y σ b) σ X) +
        (∑ σ : Fin 4, eta4 σ σ * partialS4 (fun Y => partial4 h b Y σ a) σ X) -
        (∑ σ : Fin 4, eta4 σ σ * partialS4 (fun Y => partial4 h σ Y a b) σ X) := by
      simp only [Fin.sum_univ_four]
      ring
    have hbox_def :
        (∑ σ : Fin 4, eta4 σ σ * partialS4 (fun Y => partial4 h σ Y a b) σ X) =
          ∑ α : Fin 4, eta4 α α * partialS4 (fun Y => partialS4 (fun Z => h Z a b) α Y) α X := rfl
    rw [hsplit, h1, h2, hsym_tr, hbox_def]
    ring
  refine ⟨hricci μ ν, ?_⟩
  have hsc : linScalarCurv h X = -(1 / 2) * box4 (linTrace h) X := by
    have hbox_sum : ∀ (s : Finset (Fin 4)) (F : Fin 4 → (Fin 4 → ℝ) → ℝ),
        (∀ a ∈ s, ContDiffAt ℝ 2 (F a) X) →
        box4 (fun Y => ∑ a ∈ s, F a Y) X = ∑ a ∈ s, box4 (F a) X := by
      classical
      intro s
      induction s using Finset.induction_on with
      | empty => intro F _; simp [box4, partialS4, deriv_const]
      | insert a s ha ih =>
        intro F hF
        have hFa : ContDiffAt ℝ 2 (F a) X := hF a (Finset.mem_insert_self a s)
        have hFs : ContDiffAt ℝ 2 (fun Y => ∑ b ∈ s, F b Y) X :=
          ContDiffAt.sum fun b hb => hF b (Finset.mem_insert_of_mem hb)
        have hfun : (fun Y => ∑ b ∈ insert a s, F b Y) = fun Y => 1 * F a Y + 1 * ∑ b ∈ s, F b Y := by
          ext Y; rw [Finset.sum_insert ha]; ring
        rw [hfun, box4_linear hFa hFs 1 1, Finset.sum_insert ha,
          ih F (fun b hb => hF b (Finset.mem_insert_of_mem hb))]
        ring
    have htr_box : box4 (linTrace h) X =
        ∑ a : Fin 4, eta4 a a * box4 (fun Y => h Y a a) X := by
      have hfun : linTrace h = fun Y => ∑ a : Fin 4, eta4 a a * h Y a a := by
        ext Y; exact linTrace_eq h Y
      rw [hfun, hbox_sum Finset.univ (fun a Y => eta4 a a * h Y a a)
        (fun a _ => contDiffAt_const.mul (hh a a))]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hconst := box4_linear (hh a a) (contDiffAt_const (c := (0 : ℝ))) (eta4 a a) 0
      simpa using hconst
    unfold linScalarCurv
    have hdiag : (∑ a : Fin 4, ∑ b : Fin 4, eta4 a b * linRicci h X a b) =
        ∑ a : Fin 4, eta4 a a * linRicci h X a a := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single a]
      · intro b _ hb; rw [eta4_eq_zero_of_ne hb.symm, zero_mul]
      · intro hmem; exact absurd (Finset.mem_univ a) hmem
    rw [hdiag]
    simp_rw [hricci]
    rw [htr_box, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  unfold linEinstein
  rw [hricci μ ν, hsc]
  have hbox_bar : box4 (fun Y => hbar h Y μ ν) X =
      box4 (fun Y => h Y μ ν) X - (1 / 2) * eta4 μ ν * box4 (linTrace h) X := by
    have hfun : (fun Y => hbar h Y μ ν) =
        fun Y => 1 * h Y μ ν + (-(1 / 2) * eta4 μ ν) * linTrace h Y := by
      ext Y; unfold hbar; ring
    rw [hfun, box4_linear (hh μ ν) htr_c2 1 (-(1 / 2) * eta4 μ ν)]
    ring
  rw [hbox_bar]
  ring

/-! ## §4. Linearized curvature and Einstein equations of the tower's `hShares U` -/

private lemma hShares_contDiffAt {U : (Fin 3 → ℝ) → ℝ} {X : Fin 4 → ℝ}
    (hU : ContDiffAt ℝ 2 U (space4 X)) (μ ν : Fin 4) :
    ContDiffAt ℝ 2 (fun Y => hShares U Y μ ν) X := by
  have hcomp : ContDiffAt ℝ 2 (fun Y => U (space4 Y)) X :=
    hU.comp X contDiff_space4.contDiffAt
  fin_cases μ <;> fin_cases ν <;> simp only [hShares, Matrix.diagonal_apply_eq]
  · exact contDiffAt_const.mul hcomp
  · exact contDiffAt_const
  · exact contDiffAt_const
  · exact contDiffAt_const
  · exact contDiffAt_const
  · exact contDiffAt_const.mul hcomp
  · exact contDiffAt_const
  · exact contDiffAt_const
  · exact contDiffAt_const
  · exact contDiffAt_const
  · exact contDiffAt_const.mul hcomp
  · exact contDiffAt_const
  · exact contDiffAt_const
  · exact contDiffAt_const
  · exact contDiffAt_const
  · exact contDiffAt_const.mul hcomp

lemma linTrace_hShares (U : (Fin 3 → ℝ) → ℝ) (X : Fin 4 → ℝ) :
    linTrace (hShares U) X = 4 * U (space4 X) := by
  rw [linTrace_eq, Fin.sum_univ_four]
  have hη0 : eta4 0 0 = -1 := eta4_zero_zero
  have hη1 : eta4 1 1 = 1 := eta4_succ_succ 0 0
  have hη2 : eta4 2 2 = 1 := eta4_succ_succ 1 1
  have hη3 : eta4 3 3 = 1 := eta4_succ_succ 2 2
  have hh0 : hShares U X 0 0 = 2 * U (space4 X) := hShares_zero_zero U X
  have hh1 : hShares U X 1 1 = 2 * U (space4 X) := by simpa using hShares_succ_succ U X 0 0
  have hh2 : hShares U X 2 2 = 2 * U (space4 X) := by simpa using hShares_succ_succ U X 1 1
  have hh3 : hShares U X 3 3 = 2 * U (space4 X) := by simpa using hShares_succ_succ U X 2 2
  rw [hη0, hη1, hη2, hη3, hh0, hh1, hh2, hh3]
  ring

lemma hbar_hShares_zero_zero (U : (Fin 3 → ℝ) → ℝ) (X : Fin 4 → ℝ) :
    hbar (hShares U) X 0 0 = 4 * U (space4 X) := by
  unfold hbar
  rw [linTrace_hShares]
  simp [eta4_zero_zero, hShares_zero_zero]
  ring

lemma hbar_hShares_ne {U : (Fin 3 → ℝ) → ℝ} {X : Fin 4 → ℝ} {μ ν : Fin 4}
    (h : (μ, ν) ≠ (0, 0)) :
    hbar (hShares U) X μ ν = 0 := by
  unfold hbar
  rw [linTrace_hShares]
  fin_cases μ <;> fin_cases ν <;> simp [hShares, eta4] at h ⊢ <;> ring

lemma divHbar_hShares (U : (Fin 3 → ℝ) → ℝ) (X : Fin 4 → ℝ) (ν : Fin 4) :
    divHbar (hShares U) X ν = 0 := by
  unfold divHbar
  induction ν using Fin.cases with
  | zero =>
    rw [Fin.sum_univ_four]
    have h0 : partialS4 (fun Y => hbar (hShares U) Y 0 0) 0 X = 0 := by
      unfold partialS4
      have hfun : (fun s => hbar (hShares U) (update4 X 0 s) 0 0) =
          fun _ => 4 * U (space4 X) := by
        ext s; rw [hbar_hShares_zero_zero, space4_update4_zero]
      rw [hfun, deriv_const]
    have h1 : partialS4 (fun Y => hbar (hShares U) Y 1 0) 1 X = 0 := by
      unfold partialS4
      have hfun : (fun s => hbar (hShares U) (update4 X 1 s) 1 0) = fun _ => 0 := by
        ext s; exact hbar_hShares_ne (by decide)
      rw [hfun, deriv_const]
    have h2 : partialS4 (fun Y => hbar (hShares U) Y 2 0) 2 X = 0 := by
      unfold partialS4
      have hfun : (fun s => hbar (hShares U) (update4 X 2 s) 2 0) = fun _ => 0 := by
        ext s; exact hbar_hShares_ne (by decide)
      rw [hfun, deriv_const]
    have h3 : partialS4 (fun Y => hbar (hShares U) Y 3 0) 3 X = 0 := by
      unfold partialS4
      have hfun : (fun s => hbar (hShares U) (update4 X 3 s) 3 0) = fun _ => 0 := by
        ext s; exact hbar_hShares_ne (by decide)
      rw [hfun, deriv_const]
    rw [h0, h1, h2, h3]
    simp
  | succ j =>
    refine Finset.sum_eq_zero fun μ _ => ?_
    have hne : (μ, j.succ) ≠ (0, 0) := by
      intro h
      have h' := congrArg Prod.snd h
      exact Fin.succ_ne_zero j h'
    have hfun : (fun s => hbar (hShares U) (update4 X μ s) μ j.succ) = fun _ => 0 := by
      ext s; exact hbar_hShares_ne hne
    unfold partialS4
    rw [hfun, deriv_const, mul_zero]

private lemma partialS4_space4_zero (f : (Fin 3 → ℝ) → ℝ) (X : Fin 4 → ℝ) :
    partialS4 (fun Y => f (space4 Y)) 0 X = 0 := by
  unfold partialS4
  simp [space4_update4_zero, deriv_const]

private lemma partialS4_space4_succ (f : (Fin 3 → ℝ) → ℝ) (a : Fin 3) (X : Fin 4 → ℝ) :
    partialS4 (fun Y => f (space4 Y)) a.succ X = partialS3 f a (space4 X) := by
  unfold partialS4 partialS3
  simp [space4_update4_succ]
  rfl

private lemma box4_space4 (f : (Fin 3 → ℝ) → ℝ) (X : Fin 4 → ℝ) :
    box4 (fun Y => f (space4 Y)) X = laplacian3 f (space4 X) := by
  unfold box4 laplacian3
  rw [Fin.sum_univ_four]
  have h0 : partialS4 (fun Y => partialS4 (fun Z => f (space4 Z)) 0 Y) 0 X = 0 := by
    have hfun : (fun s => partialS4 (fun Z => f (space4 Z)) 0 (update4 X 0 s)) = fun _ => 0 := by
      ext s; exact partialS4_space4_zero f (update4 X 0 s)
    rw [show partialS4 (fun Y => partialS4 (fun Z => f (space4 Z)) 0 Y) 0 X =
        deriv (fun s => partialS4 (fun Z => f (space4 Z)) 0 (update4 X 0 s)) (X 0) from rfl]
    rw [hfun, deriv_const]
  have hs : ∀ a : Fin 3,
      partialS4 (fun Y => partialS4 (fun Z => f (space4 Z)) a.succ Y) a.succ X =
        partialS3 (fun y => partialS3 f a y) a (space4 X) := by
    intro a
    have hfun : (fun Y => partialS4 (fun Z => f (space4 Z)) a.succ Y) =
        fun Y => partialS3 f a (space4 Y) := by
      ext Y; exact partialS4_space4_succ f a Y
    rw [hfun]
    exact partialS4_space4_succ (fun y => partialS3 f a y) a X
  rw [h0, mul_zero, zero_add]
  rw [Fin.sum_univ_three]
  have hη1 : eta4 1 1 = 1 := eta4_succ_succ 0 0
  have hη2 : eta4 2 2 = 1 := eta4_succ_succ 1 1
  have hη3 : eta4 3 3 = 1 := eta4_succ_succ 2 2
  rw [hη1, hη2, hη3, one_mul, one_mul, one_mul]
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (hs 0) (hs 1)) (hs 2)

/-- **Explicit linearized Ricci, Ricci scalar, Einstein tensor, and `□ h̄` for `hShares U`**
computed directly from `linRicciFromChristoffel` / `linRicci` / `linEinstein` for any `C²` `U`. -/
theorem einstein_hShares_components {U : (Fin 3 → ℝ) → ℝ} {X : Fin 4 → ℝ}
    (hU : ContDiffAt ℝ 2 U (space4 X)) :
    (∀ μ ν : Fin 4, linRicciFromChristoffel (hShares U) X μ ν = linRicci (hShares U) X μ ν) ∧
    linRicci (hShares U) X 0 0 = -laplacian3 U (space4 X) ∧
    (∀ i j : Fin 3,
      linRicci (hShares U) X i.succ j.succ = if i = j then -laplacian3 U (space4 X) else 0) ∧
    (∀ j : Fin 3, linRicci (hShares U) X 0 j.succ = 0 ∧ linRicci (hShares U) X j.succ 0 = 0) ∧
    linScalarCurv (hShares U) X = -2 * laplacian3 U (space4 X) ∧
    linEinstein (hShares U) X 0 0 = -2 * laplacian3 U (space4 X) ∧
    linEinstein (hShares U) X 0 0 = 2 * laplacian3 (fun x => -U x) (space4 X) ∧
    (∀ μ ν : Fin 4, (μ, ν) ≠ (0, 0) → linEinstein (hShares U) X μ ν = 0) ∧
    box4 (fun Y => hbar (hShares U) Y 0 0) X = 4 * laplacian3 U (space4 X) ∧
    (∀ μ ν : Fin 4, (μ, ν) ≠ (0, 0) → box4 (fun Y => hbar (hShares U) Y μ ν) X = 0) := by
  have hh : ∀ a b : Fin 4, ContDiffAt ℝ 2 (fun Y => hShares U Y a b) X :=
    fun a b => hShares_contDiffAt hU a b
  have hg : ∀ᶠ Y in 𝓝 X, ∀ ν : Fin 4, divHbar (hShares U) Y ν = 0 :=
    Filter.Eventually.of_forall fun Y ν => divHbar_hShares U Y ν
  have hrc : ∀ μ ν : Fin 4,
      linRicci (hShares U) X μ ν = -(1 / 2) * box4 (fun Y => hShares U Y μ ν) X :=
    fun μ ν => (linEinstein_harmonic_gauge hh hg μ ν).1
  have hec : ∀ μ ν : Fin 4,
      linEinstein (hShares U) X μ ν = -(1 / 2) * box4 (fun Y => hbar (hShares U) Y μ ν) X :=
    fun μ ν => (linEinstein_harmonic_gauge hh hg μ ν).2
  have hbox_2U : box4 (fun Y => 2 * U (space4 Y)) X = 2 * laplacian3 U (space4 X) := by
    have hfun : (fun Y => 2 * U (space4 Y)) = fun Y => 2 * (fun Z => U (space4 Z)) Y + 0 * 0 := by
      ext Y; ring
    have hc : ContDiffAt ℝ 2 (fun Z => U (space4 Z)) X := hU.comp X contDiff_space4.contDiffAt
    rw [hfun, box4_linear hc contDiffAt_const 2 0, box4_space4]
    ring
  have hbox_4U : box4 (fun Y => 4 * U (space4 Y)) X = 4 * laplacian3 U (space4 X) := by
    have hfun : (fun Y => 4 * U (space4 Y)) = fun Y => 4 * (fun Z => U (space4 Z)) Y + 0 * 0 := by
      ext Y; ring
    have hc : ContDiffAt ℝ 2 (fun Z => U (space4 Z)) X := hU.comp X contDiff_space4.contDiffAt
    rw [hfun, box4_linear hc contDiffAt_const 4 0, box4_space4]
    ring
  have hbox_zero : box4 (fun _ : Fin 4 → ℝ => (0 : ℝ)) X = 0 := by
    simp [box4, partialS4, deriv_const]
  have hR00 : linRicci (hShares U) X 0 0 = -laplacian3 U (space4 X) := by
    rw [hrc 0 0]
    have hfun : (fun Y => hShares U Y 0 0) = fun Y => 2 * U (space4 Y) := by
      ext Y; exact hShares_zero_zero U Y
    rw [hfun, hbox_2U]; ring
  have hRij : ∀ i j : Fin 3,
      linRicci (hShares U) X i.succ j.succ = if i = j then -laplacian3 U (space4 X) else 0 := by
    intro i j
    rw [hrc i.succ j.succ]
    by_cases hij : i = j
    · subst hij
      have hfun : (fun Y => hShares U Y i.succ i.succ) = fun Y => 2 * U (space4 Y) := by
        ext Y; simp
      rw [hfun, hbox_2U]; simp
    · have hfun : (fun Y => hShares U Y i.succ j.succ) = fun _ => 0 := by
        ext Y; simp [hij]
      rw [hfun, hbox_zero]; simp [hij]
  have hR0j : ∀ j : Fin 3,
      linRicci (hShares U) X 0 j.succ = 0 ∧ linRicci (hShares U) X j.succ 0 = 0 := by
    intro j
    constructor
    · rw [hrc 0 j.succ]
      have hfun : (fun Y => hShares U Y 0 j.succ) = fun _ => 0 := by ext Y; simp
      rw [hfun, hbox_zero]; ring
    · rw [hrc j.succ 0]
      have hfun : (fun Y => hShares U Y j.succ 0) = fun _ => 0 := by ext Y; simp
      rw [hfun, hbox_zero]; ring
  have hSc : linScalarCurv (hShares U) X = -2 * laplacian3 U (space4 X) := by
    unfold linScalarCurv
    have hdiag : (∑ μ : Fin 4, ∑ ν : Fin 4, eta4 μ ν * linRicci (hShares U) X μ ν) =
        ∑ μ : Fin 4, eta4 μ μ * linRicci (hShares U) X μ μ := by
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [Finset.sum_eq_single μ]
      · intro ν _ hν; rw [eta4_eq_zero_of_ne hν.symm, zero_mul]
      · intro hmem; exact absurd (Finset.mem_univ μ) hmem
    rw [hdiag, Fin.sum_univ_four]
    have hη0 : eta4 0 0 = -1 := eta4_zero_zero
    have hη1 : eta4 1 1 = 1 := eta4_succ_succ 0 0
    have hη2 : eta4 2 2 = 1 := eta4_succ_succ 1 1
    have hη3 : eta4 3 3 = 1 := eta4_succ_succ 2 2
    have hR1 : linRicci (hShares U) X 1 1 = -laplacian3 U (space4 X) := by
      simpa using hRij 0 0
    have hR2 : linRicci (hShares U) X 2 2 = -laplacian3 U (space4 X) := by
      simpa using hRij 1 1
    have hR3 : linRicci (hShares U) X 3 3 = -laplacian3 U (space4 X) := by
      simpa using hRij 2 2
    rw [hη0, hη1, hη2, hη3, hR00, hR1, hR2, hR3]
    ring
  have hG00 : linEinstein (hShares U) X 0 0 = -2 * laplacian3 U (space4 X) := by
    unfold linEinstein
    rw [hR00, hSc, eta4_zero_zero]
    ring
  have hlap_neg : laplacian3 (fun x => -U x) (space4 X) = -laplacian3 U (space4 X) := by
    have hfun : (fun Y => -(U (space4 Y))) = fun Y => (-1) * (fun Z => U (space4 Z)) Y + 0 * 0 := by
      ext Y; ring
    have hc : ContDiffAt ℝ 2 (fun Z => U (space4 Z)) X := hU.comp X contDiff_space4.contDiffAt
    have hb := box4_linear hc (contDiffAt_const (c := (0 : ℝ))) (-1) 0
    rw [← box4_space4 (fun x => -U x) X, ← box4_space4 U X]
    change box4 (fun Y => -(U (space4 Y))) X = -box4 (fun Y => U (space4 Y)) X
    rw [hfun, hb]
    ring
  have hG00_neg : linEinstein (hShares U) X 0 0 = 2 * laplacian3 (fun x => -U x) (space4 X) := by
    rw [hG00, hlap_neg]; ring
  have hbox_hbar00 : box4 (fun Y => hbar (hShares U) Y 0 0) X = 4 * laplacian3 U (space4 X) := by
    have hfun : (fun Y => hbar (hShares U) Y 0 0) = fun Y => 4 * U (space4 Y) := by
      ext Y; exact hbar_hShares_zero_zero U Y
    rw [hfun, hbox_4U]
  have hbox_hbar_ne : ∀ μ ν : Fin 4, (μ, ν) ≠ (0, 0) →
      box4 (fun Y => hbar (hShares U) Y μ ν) X = 0 := by
    intro μ ν hne
    have hfun : (fun Y => hbar (hShares U) Y μ ν) = fun _ => 0 := by
      ext Y; exact hbar_hShares_ne hne
    rw [hfun, hbox_zero]
  refine ⟨?_, hR00, hRij, hR0j, hSc, hG00, hG00_neg, ?_, hbox_hbar00, hbox_hbar_ne⟩
  · intro μ ν; exact linRicciFromChristoffel_eq_linRicci hh (hShares_symm U) μ ν
  · intro μ ν hne; rw [hec μ ν, hbox_hbar_ne μ ν hne]; ring

/-- **Poisson's equation derived from `G^{(1)}_{00} = 8π T_{00}` (NOT assumed).** -/
theorem poisson_iff_einstein_hShares {U : (Fin 3 → ℝ) → ℝ} {X : Fin 4 → ℝ}
    (hU : ContDiffAt ℝ 2 U (space4 X)) (ρ : ℝ) :
    (linEinstein (hShares U) X 0 0 = 8 * Real.pi * ρ ↔
      laplacian3 (fun x => -U x) (space4 X) = 4 * Real.pi * ρ) ∧
    (linEinstein (hShares U) X 0 0 = 8 * Real.pi * ρ ↔
      laplacian3 U (space4 X) = -4 * Real.pi * ρ) ∧
    (box4 (fun Y => hbar (hShares U) Y 0 0) X = -16 * Real.pi * ρ ↔
      laplacian3 (fun x => -U x) (space4 X) = 4 * Real.pi * ρ) ∧
    ((∀ μ ν : Fin 4,
        linEinstein (hShares U) X μ ν =
          8 * Real.pi * (Matrix.diagonal ![ρ, 0, 0, 0] μ ν)) ↔
      laplacian3 (fun x => -U x) (space4 X) = 4 * Real.pi * ρ) := by
  have hc := einstein_hShares_components hU
  have hG00 := hc.2.2.2.2.2.1
  have hG00_neg := hc.2.2.2.2.2.2.1
  have hGne := hc.2.2.2.2.2.2.2.1
  have hbox00 := hc.2.2.2.2.2.2.2.2.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hG00_neg]; constructor <;> intro h <;> linarith
  · rw [hG00]; constructor <;> intro h <;> linarith
  · rw [hbox00, (by have h := hc.2.2.2.2.2.1; have h' := hc.2.2.2.2.2.2.1; linarith :
      laplacian3 (fun x => -U x) (space4 X) = -laplacian3 U (space4 X))]
    constructor <;> intro h <;> linarith
  · constructor
    · intro h
      have h0 := h 0 0
      simp only [Matrix.diagonal_apply_eq, Matrix.cons_val_zero] at h0
      rw [hG00_neg] at h0
      linarith
    · intro h μ ν
      induction μ using Fin.cases with
      | zero =>
        induction ν using Fin.cases with
        | zero =>
          simp only [Matrix.diagonal_apply_eq, Matrix.cons_val_zero]
          rw [hG00_neg]; linarith
        | succ j =>
          have hne : ((0 : Fin 4), j.succ) ≠ (0, 0) := by
            intro h'; exact Fin.succ_ne_zero j (congrArg Prod.snd h')
          simp only [Matrix.diagonal_apply_ne _ (Fin.succ_ne_zero j).symm, mul_zero]
          exact hGne _ _ hne
      | succ i =>
        induction ν using Fin.cases with
        | zero =>
          have hne : (i.succ, (0 : Fin 4)) ≠ (0, 0) := by
            intro h'; exact Fin.succ_ne_zero i (congrArg Prod.fst h')
          simp only [Matrix.diagonal_apply_ne _ (Fin.succ_ne_zero i), mul_zero]
          exact hGne _ _ hne
        | succ j =>
          have hne : (i.succ, j.succ) ≠ (0, 0) := by
            intro h'; exact Fin.succ_ne_zero i (congrArg Prod.fst h')
          by_cases hij : i = j
          · subst hij
            have hdiag0 : ![ρ, 0, 0, 0] i.succ = 0 := by fin_cases i <;> rfl
            rw [Matrix.diagonal_apply_eq, hdiag0, mul_zero]
            exact hGne _ _ hne
          · simp only [Matrix.diagonal_apply_ne _ (fun h' => hij (Fin.succ_inj.1 h')), mul_zero]
            exact hGne _ _ hne

/-! ## §5. Vacuum point-mass profile `U(x) = M / ‖x‖` on `ℝ³ \ {0}` -/

/-- Euclidean 3-radius `r3 x = √(x₀² + x₁² + x₂²)`. -/
noncomputable def r3 (x : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)

lemma r3_pos {x : Fin 3 → ℝ} (hx : x ≠ 0) : 0 < r3 x := by
  unfold r3
  refine Real.sqrt_pos.2 ?_
  refine lt_of_le_of_ne (by positivity) ?_
  intro h0
  apply hx
  ext i
  have hx0 : x 0 = 0 := sq_eq_zero_iff.1 (by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)])
  have hx1 : x 1 = 0 := sq_eq_zero_iff.1 (by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)])
  have hx2 : x 2 = 0 := sq_eq_zero_iff.1 (by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)])
  fin_cases i <;> assumption

lemma r3_sq {x : Fin 3 → ℝ} : r3 x ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  unfold r3; exact Real.sq_sqrt (by positivity)

lemma contDiffAt_r3 {x : Fin 3 → ℝ} (hx : x ≠ 0) : ContDiffAt ℝ 2 r3 x := by
  have hsq : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≠ 0 := by
    rw [← r3_sq]
    exact pow_ne_zero 2 (r3_pos hx).ne'
  have hpoly : ContDiff ℝ 2 (fun y : Fin 3 → ℝ => y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) := by
    fun_prop
  exact hpoly.contDiffAt.sqrt hsq

lemma contDiffAt_invR (M : ℝ) {x : Fin 3 → ℝ} (hx : x ≠ 0) :
    ContDiffAt ℝ 2 (fun y => M / r3 y) x :=
  contDiffAt_const.div (contDiffAt_r3 hx) (r3_pos hx).ne'

private lemma hasDerivAt_r3 {x : Fin 3 → ℝ} (hx : x ≠ 0) (a : Fin 3) :
    HasDerivAt (fun s => r3 (update3 x a s)) (x a / r3 x) (x a) := by
  have hrpos : 0 < r3 x := r3_pos hx
  have hsqpos : 0 < x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by rw [← r3_sq]; positivity
  have hsum : HasDerivAt (fun s => update3 x a s 0 ^ 2 + update3 x a s 1 ^ 2 + update3 x a s 2 ^ 2)
      (2 * x a) (x a) := by
    fin_cases a
    · have h0 : HasDerivAt (fun s : ℝ => s ^ 2 + x 1 ^ 2 + x 2 ^ 2) (2 * x 0) (x 0) := by
        simpa using ((hasDerivAt_pow 2 (x 0)).add_const (x 1 ^ 2)).add_const (x 2 ^ 2)
      simpa [update3] using h0
    · have h1 : HasDerivAt (fun s : ℝ => x 0 ^ 2 + s ^ 2 + x 2 ^ 2) (2 * x 1) (x 1) := by
        simpa using ((hasDerivAt_pow 2 (x 1)).const_add (x 0 ^ 2)).add_const (x 2 ^ 2)
      simpa [update3] using h1
    · have h2 : HasDerivAt (fun s : ℝ => x 0 ^ 2 + x 1 ^ 2 + s ^ 2) (2 * x 2) (x 2) := by
        simpa using (hasDerivAt_pow 2 (x 2)).const_add (x 0 ^ 2 + x 1 ^ 2)
      simpa [update3, add_assoc] using h2
  have hsqrt := hsum.sqrt (by simpa [update3_eq_self] using hsqpos.ne')
  refine hsqrt.congr_deriv ?_
  simp only [update3_eq_self]
  change 2 * x a / (2 * r3 x) = x a / r3 x
  field_simp [hrpos.ne']

/-- **Point-mass vacuum shares `U(x) = M / r3 x` on `ℝ³ \ {0}`:**
`ΔU = 0`, all linearized Ricci components vanish, and all linearized Einstein components vanish. -/
theorem vacuum_point_mass_hShares (M : ℝ) {X : Fin 4 → ℝ} (hx : space4 X ≠ 0) :
    laplacian3 (fun x => M / r3 x) (space4 X) = 0 ∧
    (∀ μ ν : Fin 4,
      linRicci (hShares (fun x => M / r3 x)) X μ ν = 0 ∧
      linEinstein (hShares (fun x => M / r3 x)) X μ ν = 0) := by
  have hU : ContDiffAt ℝ 2 (fun x => M / r3 x) (space4 X) := contDiffAt_invR M hx
  have h1 : ∀ y : Fin 3 → ℝ, y ≠ 0 → ∀ a : Fin 3,
      partialS3 (fun z => M / r3 z) a y = -(M * y a) / r3 y ^ 3 := by
    intro y hy a
    have hr : 0 < r3 y := r3_pos hy
    have hdiv := (hasDerivAt_const (y a) M).fun_div (hasDerivAt_r3 hy a)
      (by simpa [update3_eq_self] using hr.ne')
    unfold partialS3
    rw [hdiv.deriv]
    simp only [update3_eq_self]
    field_simp [hr.ne']
    ring
  have h2 : ∀ a : Fin 3,
      partialS3 (fun y => partialS3 (fun z => M / r3 z) a y) a (space4 X) =
        M * (3 * (space4 X a) ^ 2 - r3 (space4 X) ^ 2) / r3 (space4 X) ^ 5 := by
    intro a
    set x := space4 X
    have hr : 0 < r3 x := r3_pos hx
    have hev : (fun s => partialS3 (fun z => M / r3 z) a (update3 x a s)) =ᶠ[𝓝 (x a)]
        (fun s => -(M * s) / r3 (update3 x a s) ^ 3) := by
      have hmem : ∀ᶠ s in 𝓝 (x a), update3 x a s ≠ 0 :=
        (continuous_update3 x a).continuousAt.eventually_ne (by simpa [update3_eq_self] using hx)
      filter_upwards [hmem] with s hs
      rw [h1 (update3 x a s) hs a, update3_self]
    rw [show partialS3 (fun y => partialS3 (fun z => M / r3 z) a y) a (space4 X) =
        deriv (fun s => partialS3 (fun z => M / r3 z) a (update3 x a s)) (x a) from rfl]
    rw [Filter.EventuallyEq.deriv_eq hev]
    have hnum : HasDerivAt (fun s : ℝ => -(M * s)) (-M) (x a) := by
      simpa using ((hasDerivAt_id' (x a)).const_mul M).fun_neg
    have hden : HasDerivAt (fun s => r3 (update3 x a s) ^ 3)
        (3 * r3 x ^ 2 * (x a / r3 x)) (x a) := by
      have h := (hasDerivAt_r3 hx a).fun_pow 3
      refine h.congr_deriv ?_
      simp [update3_eq_self]
    have hq := hnum.fun_div hden (by simpa [update3_eq_self] using pow_ne_zero 3 hr.ne')
    rw [hq.deriv]
    simp only [update3_eq_self]
    field_simp [hr.ne']
    ring
  have hlap : laplacian3 (fun x => M / r3 x) (space4 X) = 0 := by
    unfold laplacian3
    rw [Fin.sum_univ_three, h2 0, h2 1, h2 2]
    have hr : r3 (space4 X) ≠ 0 := (r3_pos hx).ne'
    have hsq : space4 X 0 ^ 2 + space4 X 1 ^ 2 + space4 X 2 ^ 2 = r3 (space4 X) ^ 2 := r3_sq.symm
    have hid :
        M * (3 * space4 X 0 ^ 2 - r3 (space4 X) ^ 2) / r3 (space4 X) ^ 5 +
        M * (3 * space4 X 1 ^ 2 - r3 (space4 X) ^ 2) / r3 (space4 X) ^ 5 +
        M * (3 * space4 X 2 ^ 2 - r3 (space4 X) ^ 2) / r3 (space4 X) ^ 5 =
        3 * M * (space4 X 0 ^ 2 + space4 X 1 ^ 2 + space4 X 2 ^ 2 - r3 (space4 X) ^ 2) /
          r3 (space4 X) ^ 5 := by ring
    rw [hid, hsq]
    ring
  have hc := einstein_hShares_components hU
  refine ⟨hlap, fun μ ν => ⟨?_, ?_⟩⟩
  · induction μ using Fin.cases with
    | zero =>
      induction ν using Fin.cases with
      | zero => rw [hc.2.1, hlap]; ring
      | succ j => exact (hc.2.2.2.1 j).1
    | succ i =>
      induction ν using Fin.cases with
      | zero => exact (hc.2.2.2.1 i).2
      | succ j =>
        rw [hc.2.2.1 i j, hlap]
        split_ifs <;> ring
  · by_cases h0 : (μ, ν) = (0, 0)
    · cases h0
      rw [hc.2.2.2.2.2.1, hlap]; ring
    · exact hc.2.2.2.2.2.2.2.1 μ ν h0

/-! ## §6. Collecting theorem -/

/-- **Einstein's equations at first order from the tower's shares (`CRY-070`).**
For any `C²` potential `U : (Fin 3 → ℝ) → ℝ` feeding the tower's clock `TR.N` and ruler `TR.psi`
(`gShares U = diag(-N(U)², ψ(U)⁴, ψ(U)⁴, ψ(U)⁴)`):
1. **First-order metric perturbation (`TR.N_sq_bound`, `TR.psi_four_bound`, `GT.ppn_beta_gamma_one`):**
   `hShares U` (`h₀₀ = 2U`, `hᵢⱼ = 2U δᵢⱼ`, `γ = 1`) is both the exact `ε = 0` derivative of
   `gShares (ε U)` and the linear part of `gShares U - eta4` with explicit `O(U²)` bounds on
   `0 ≤ U(x) ≤ 1`.
2. **Trace-reversed perturbation and harmonic gauge:**
   `linTrace (hShares U) X = 4 U(x)`, `h̄₀₀ = 4 U(x)`, `h̄_{μν} = 0` off `(0, 0)`, and the
   harmonic gauge condition `divHbar (hShares U) X ν = ∂^μ h̄_{μν} = 0` holds identically.
3. **Linearized Ricci & Einstein computed from second derivatives of `h`:**
   `linRicciFromChristoffel = linRicci`, `R^{(1)}_{00} = -ΔU`, `R^{(1)}_{ij} = -ΔU δ_{ij}`,
   `G^{(1)}_{00} = -2 ΔU = 2 Δ(-U)`, `G^{(1)}_{μν} = 0` for all `(μ, ν) ≠ (0, 0)` (in
   particular `G^{(1)}_{ij} = 0`, and `R^{(1)}_{ij} = 0` when `ΔU = 0`), and `G^{(1)}_{μν} = -½ □ h̄_{μν}`.
4. **Poisson's equation NOT assumed, derived from `G^{(1)}_{00} = 8π ρ`:**
   for any density `ρ`, `G^{(1)}_{00} = 8π ρ` (and `□ h̄_{00} = -16π ρ`) holds iff
   `Δ(-U)(x) = 4π ρ` (`ΔU(x) = -4π ρ`).
5. **Vacuum point mass `U(x) = M / r3 x` on `ℝ³ \ {0}`:**
   `ΔU = 0`, `R^{(1)}_{μν} = 0`, and `G^{(1)}_{μν} = 0` for all `μ, ν`. -/
theorem einstein_first_order_from_the_shares (U : (Fin 3 → ℝ) → ℝ) (hU : ContDiff ℝ 2 U) :
    (∀ X : Fin 4 → ℝ, ∀ μ ν : Fin 4,
      HasDerivAt (fun ε => gShares (fun x => ε * U x) X μ ν) (hShares U X μ ν) 0) ∧
    (∀ X : Fin 4 → ℝ, 0 ≤ U (space4 X) → U (space4 X) ≤ 1 →
      let u := U (space4 X)
      |gShares U X 0 0 - (eta4 0 0 + hShares U X 0 0)| ≤ 4 * u ^ 2 ∧
      ∀ i j : Fin 3,
        |gShares U X i.succ j.succ - (eta4 i.succ j.succ + hShares U X i.succ j.succ)| ≤ 3 * u ^ 2) ∧
    (∀ X : Fin 4 → ℝ,
      linTrace (hShares U) X = 4 * U (space4 X) ∧
      hbar (hShares U) X 0 0 = 4 * U (space4 X) ∧
      (∀ μ ν : Fin 4, (μ, ν) ≠ (0, 0) → hbar (hShares U) X μ ν = 0) ∧
      (∀ ν : Fin 4, divHbar (hShares U) X ν = 0) ∧
      (∀ μ ν : Fin 4, linRicciFromChristoffel (hShares U) X μ ν = linRicci (hShares U) X μ ν) ∧
      linRicci (hShares U) X 0 0 = -laplacian3 U (space4 X) ∧
      (∀ i j : Fin 3,
        linRicci (hShares U) X i.succ j.succ = if i = j then -laplacian3 U (space4 X) else 0) ∧
      (∀ j : Fin 3, linRicci (hShares U) X 0 j.succ = 0 ∧ linRicci (hShares U) X j.succ 0 = 0) ∧
      linEinstein (hShares U) X 0 0 = -2 * laplacian3 U (space4 X) ∧
      linEinstein (hShares U) X 0 0 = 2 * laplacian3 (fun x => -U x) (space4 X) ∧
      (∀ μ ν : Fin 4, (μ, ν) ≠ (0, 0) → linEinstein (hShares U) X μ ν = 0) ∧
      (∀ μ ν : Fin 4,
        linEinstein (hShares U) X μ ν = -(1 / 2) * box4 (fun Y => hbar (hShares U) Y μ ν) X) ∧
      (∀ ρ : ℝ,
        (linEinstein (hShares U) X 0 0 = 8 * Real.pi * ρ ↔
          laplacian3 (fun x => -U x) (space4 X) = 4 * Real.pi * ρ) ∧
        (box4 (fun Y => hbar (hShares U) Y 0 0) X = -16 * Real.pi * ρ ↔
          laplacian3 (fun x => -U x) (space4 X) = 4 * Real.pi * ρ))) ∧
    (∀ M : ℝ, ∀ X : Fin 4 → ℝ, space4 X ≠ 0 →
      laplacian3 (fun x => M / r3 x) (space4 X) = 0 ∧
      ∀ μ ν : Fin 4,
        linRicci (hShares (fun x => M / r3 x)) X μ ν = 0 ∧
        linEinstein (hShares (fun x => M / r3 x)) X μ ν = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X μ ν; exact gShares_hasDerivAt_eps U X μ ν
  · intro X h0 h1
    have hb := gShares_first_order_bound U X h0 h1
    exact ⟨hb.2.1, hb.2.2.1⟩
  · intro X
    have hUX : ContDiffAt ℝ 2 U (space4 X) := hU.contDiffAt
    have hc := einstein_hShares_components hUX
    have hh : ∀ a b : Fin 4, ContDiffAt ℝ 2 (fun Y => hShares U Y a b) X :=
      fun a b => hShares_contDiffAt hUX a b
    have hg : ∀ᶠ Y in 𝓝 X, ∀ ν : Fin 4, divHbar (hShares U) Y ν = 0 :=
      Filter.Eventually.of_forall fun Y ν => divHbar_hShares U Y ν
    refine ⟨linTrace_hShares U X, hbar_hShares_zero_zero U X, fun μ ν h => hbar_hShares_ne h,
      fun ν => divHbar_hShares U X ν, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1,
      hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.1,
      fun μ ν => (linEinstein_harmonic_gauge hh hg μ ν).2, fun ρ => ?_⟩
    have hp := poisson_iff_einstein_hShares hUX ρ
    exact ⟨hp.1, hp.2.2.1⟩
  · intro M X hx; exact vacuum_point_mass_hShares M hx

#print axioms einstein_first_order_from_the_shares

end Physics.Gravity.EinsteinFirstOrderFromTheShares
