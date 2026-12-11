import Mathlib
import Physics.Gravity.TwoRulesGiveSchwarzschild
import Mixed.Gravity.EinsteinAtRestFromTheShares
import Physics.Gravity.GeodesicFromTheShares

/-!
# The 3+1 geodesic equation and Hamilton equivalence from the model's shares

**Records:** CRY-788
**Shows:**
- For the model's full 3+1 static isotropic metric `gShares4 M X = diag(-N(M/|x|)², ψ(M/|x|)⁴, ψ(M/|x|)⁴, ψ(M/|x|)⁴)` (`X : Fin 4 → ℝ`, `x = space4 X = (X 1, X 2, X 3)`, `|x| = r3 x`) built from the tick share `α(U)` and bit share `ω(U)` (`TwoRulesGiveSchwarzschild.N`, `TwoRulesGiveSchwarzschild.psi`) outside the.
- **All 4D Christoffel symbols from `christoffel4` (`christoffel4_gShares4`):** evaluated directly from `stage.Einstein At Rest From The Shares.christoffel4` (using `partial4` / Mathlib `deriv` of `gShares4 M` and `gShares4Inv M`, not rewritten by hand):
- `Γ⁰_{0, j+1} = Γ⁰_{j+1, 0} = dNShares M x j / N (M / r3 x)`, all other `Γ⁰_{μν} = 0`;
- `Γ^{k+1}_{0, 0} = N (M / r3 x) * dNShares M x k / ψ(M / r3 x)⁴`;
- `Γ^{k+1}_{i+1, j+1} = (2 / ψ(M / r3 x)) * (δ_{jk} ∂_i ψ + δ_{ik} ∂_j ψ - δ_{ij} ∂_k ψ)`, and `Γ^{k+1}_{0, j+1} = Γ^{k+1}_{i+1, 0} = 0`. On the radial slice `X = ![t, ρ, 0, 0]` (`ρ > 0`), these reduce to `Gamma_t_tr`, `Gamma_r_tt`, and `Gamma_r_rr` of `stage.Geodesic From The Shares` (`radial_christoffel4_eq_Gamma`).
**Does not show:**
- Derivation of the two working rules (`N = α/ω`, `ψ = 2ω`) or of the harmonic share profile `U = M/|x|`.
- That a discrete lattice wavepacket on `Place n` follows the continuum Hamilton / geodesic ODEs.
- Explicit orbital integration in spherical coordinates `(ρ, θ, φ)` (e.g. perihelion precession).
- `hM : 0 ≤ M`: nonnegative mass parameter.
**Rests on:** ClockAndRulerRules, HamiltonianMotion, HarmonicShares, RadialHarmonicExcess
-/

namespace Mixed.Gravity.GeodesicWithAngles

open Real Filter Topology Finset
open Physics.Gravity.TwoRulesGiveSchwarzschild
open Mixed.Gravity.EinsteinAtRestFromTheShares
open Physics.Gravity.GeodesicFromTheShares

/-! ## §1. 4D Christoffel symbols of `gShares4 M` from `christoffel4` -/

private lemma sum_univ_four_zero_succ {A : Type*} [AddCommMonoid A] (f : Fin 4 → A) :
    (∑ x : Fin 4, f x) = f 0 + ∑ i : Fin 3, f i.succ := by
  rw [Fin.sum_univ_four, Fin.sum_univ_three]
  simp only [add_assoc]
  rfl

private lemma static4_diag_succ (Nfn ψfn : (Fin 3 → ℝ) → ℝ) (X : Fin 4 → ℝ) (i j : Fin 3) :
    static4 Nfn ψfn X i.succ j.succ = if i = j then ψfn (space4 X) ^ 4 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [static4]

private lemma static4Inv_diag_succ (Nfn ψfn : (Fin 3 → ℝ) → ℝ) (X : Fin 4 → ℝ) (i j : Fin 3) :
    static4Inv Nfn ψfn X i.succ j.succ = if i = j then (ψfn (space4 X) ^ 4)⁻¹ else 0 := by
  fin_cases i <;> fin_cases j <;> simp [static4Inv]

private lemma partial4_static4_zero (Nfn ψfn : (Fin 3 → ℝ) → ℝ) (X : Fin 4 → ℝ) (μ ν : Fin 4) :
    partial4 (static4 Nfn ψfn) 0 X μ ν = 0 := by
  unfold partial4 static4
  simp [space4_update4_zero, deriv_const]

private lemma partial4_static4_succ {Nfn ψfn : (Fin 3 → ℝ) → ℝ}
    {dN dψ : (Fin 3 → ℝ) → Fin 3 → ℝ} {y : Fin 3 → ℝ}
    (hN : ∀ a : Fin 3, HasDerivAt (fun s => Nfn (update3 y a s)) (dN y a) (y a))
    (hψ : ∀ a : Fin 3, HasDerivAt (fun s => ψfn (update3 y a s)) (dψ y a) (y a))
    {X : Fin 4 → ℝ} (hX : space4 X = y) (a : Fin 3) (μ ν : Fin 4) :
    partial4 (static4 Nfn ψfn) a.succ X μ ν =
      Fin.cases
        (Fin.cases (-(2 * Nfn y * dN y a)) (fun _ => 0) ν)
        (fun i => Fin.cases 0 (fun j => if i = j then 4 * ψfn y ^ 3 * dψ y a else 0) ν)
        μ := by
  unfold partial4
  induction μ using Fin.cases with
  | zero =>
    induction ν using Fin.cases with
    | zero =>
      have hfun : (fun s => static4 Nfn ψfn (update4 X a.succ s) 0 0) =
          (fun s => -(Nfn (update3 y a s) ^ 2)) := by
        ext s; simp [static4, space4_update4_succ, hX]
      rw [hfun]
      have hder : HasDerivAt (fun s => -(Nfn (update3 y a s) ^ 2))
          (-(2 * Nfn y * dN y a)) (X a.succ) := by
        have h : X a.succ = y a := by rw [← hX]; rfl
        rw [h]
        have h2 := ((hN a).fun_pow 2).fun_neg
        refine h2.congr_deriv ?_
        simp [update3_eq_self]
      exact hder.deriv
    | succ j =>
      have hfun : (fun s => static4 Nfn ψfn (update4 X a.succ s) 0 j.succ) = fun _ => 0 := by
        ext s; fin_cases j <;> simp [static4]
      rw [hfun, deriv_const]; rfl
  | succ i =>
    induction ν using Fin.cases with
    | zero =>
      have hfun : (fun s => static4 Nfn ψfn (update4 X a.succ s) i.succ 0) = fun _ => 0 := by
        ext s; fin_cases i <;> simp [static4]
      rw [hfun, deriv_const]; rfl
    | succ j =>
      have hfun : (fun s => static4 Nfn ψfn (update4 X a.succ s) i.succ j.succ) =
          fun s => if i = j then ψfn (update3 y a s) ^ 4 else 0 := by
        ext s; simp [static4_diag_succ, space4_update4_succ, hX]
      rw [hfun]
      by_cases hij : i = j
      · subst hij
        have h : X a.succ = y a := by rw [← hX]; rfl
        rw [h]
        have hder : HasDerivAt (fun s => ψfn (update3 y a s) ^ 4)
            (4 * ψfn y ^ 3 * dψ y a) (y a) := by
          have h4 := (hψ a).fun_pow 4
          refine h4.congr_deriv ?_
          simp [update3_eq_self]
        simpa using hder.deriv
      · simp [hij, deriv_const]

/-- Exact formula for `christoffel4` of any static isotropic-type 4D metric `static4 Nfn ψfn`. -/
theorem christoffel4_static4_eq {Nfn ψfn : (Fin 3 → ℝ) → ℝ}
    {dN dψ : (Fin 3 → ℝ) → Fin 3 → ℝ} {y : Fin 3 → ℝ}
    (hNy : Nfn y ≠ 0) (hψy : ψfn y ≠ 0)
    (hN : ∀ a : Fin 3, HasDerivAt (fun s => Nfn (update3 y a s)) (dN y a) (y a))
    (hψ : ∀ a : Fin 3, HasDerivAt (fun s => ψfn (update3 y a s)) (dψ y a) (y a))
    {X : Fin 4 → ℝ} (hX : space4 X = y) (κ μ ν : Fin 4) :
    christoffel4 (static4 Nfn ψfn) (static4Inv Nfn ψfn) X κ μ ν =
      Fin.cases
        (Fin.cases (Fin.cases 0 (fun j => dN y j / Nfn y) ν)
          (fun i => Fin.cases (dN y i / Nfn y) (fun _ => 0) ν) μ)
        (fun k => Fin.cases (Fin.cases (Nfn y * dN y k / ψfn y ^ 4) (fun _ => 0) ν)
          (fun i => Fin.cases 0 (fun j =>
            (2 / ψfn y) * ((if j = k then dψ y i else 0) +
              (if i = k then dψ y j else 0) - (if i = j then dψ y k else 0))) ν) μ)
        κ := by
  unfold christoffel4
  rw [sum_univ_four_zero_succ]
  induction κ using Fin.cases with
  | zero =>
    have hz : static4Inv Nfn ψfn X 0 0 = -(Nfn y ^ 2)⁻¹ := by simp [static4Inv, hX]
    have hsucc : ∀ l : Fin 3, static4Inv Nfn ψfn X 0 l.succ = 0 := by
      intro l; fin_cases l <;> simp [static4Inv]
    simp_rw [hsucc, zero_mul, Finset.sum_const_zero, add_zero, hz]
    induction μ using Fin.cases <;> induction ν using Fin.cases <;>
      (simp [partial4_static4_zero, partial4_static4_succ hN hψ hX];
        try field_simp [hNy])
  | succ k =>
    have hz : static4Inv Nfn ψfn X k.succ 0 = 0 := by
      fin_cases k <;> simp [static4Inv]
    have hsucc : ∀ l : Fin 3, static4Inv Nfn ψfn X k.succ l.succ =
        if k = l then (ψfn y ^ 4)⁻¹ else 0 := by
      intro l; simp [static4Inv_diag_succ, hX]
    simp_rw [hz, zero_mul, zero_add, hsucc]
    induction μ using Fin.cases with
    | zero =>
      induction ν using Fin.cases with
      | zero =>
        have hs : (∑ l : Fin 3, (if k = l then (ψfn y ^ 4)⁻¹ else 0) *
            (partial4 (static4 Nfn ψfn) 0 X 0 l.succ +
             partial4 (static4 Nfn ψfn) 0 X 0 l.succ -
             partial4 (static4 Nfn ψfn) l.succ X 0 0)) =
            (ψfn y ^ 4)⁻¹ * (2 * Nfn y * dN y k) := by
          have hterm : ∀ l : Fin 3, (if k = l then (ψfn y ^ 4)⁻¹ else 0) *
              (partial4 (static4 Nfn ψfn) 0 X 0 l.succ +
               partial4 (static4 Nfn ψfn) 0 X 0 l.succ -
               partial4 (static4 Nfn ψfn) l.succ X 0 0) =
              if l = k then (ψfn y ^ 4)⁻¹ * (2 * Nfn y * dN y k) else 0 := by
            intro l
            rw [partial4_static4_zero, partial4_static4_succ hN hψ hX]
            by_cases hlk : l = k
            · subst hlk; simp
            · have hkl : k ≠ l := Ne.symm hlk
              simp [hkl, hlk]
          simp_rw [hterm, Finset.sum_ite_eq']
          simp
        rw [hs]
        simp only [Fin.cases_succ, Fin.cases_zero]
        ring
      | succ j =>
        have hs : (∑ l : Fin 3, (if k = l then (ψfn y ^ 4)⁻¹ else 0) *
            (partial4 (static4 Nfn ψfn) 0 X j.succ l.succ +
             partial4 (static4 Nfn ψfn) j.succ X 0 l.succ -
             partial4 (static4 Nfn ψfn) l.succ X 0 j.succ)) = 0 := by
          apply Finset.sum_eq_zero; intro l _
          rw [partial4_static4_zero, partial4_static4_succ hN hψ hX,
            partial4_static4_succ hN hψ hX]
          simp
        rw [hs]
        simp
    | succ i =>
      induction ν using Fin.cases with
      | zero =>
        have hs : (∑ l : Fin 3, (if k = l then (ψfn y ^ 4)⁻¹ else 0) *
            (partial4 (static4 Nfn ψfn) i.succ X 0 l.succ +
             partial4 (static4 Nfn ψfn) 0 X i.succ l.succ -
             partial4 (static4 Nfn ψfn) l.succ X i.succ 0)) = 0 := by
          apply Finset.sum_eq_zero; intro l _
          rw [partial4_static4_zero, partial4_static4_succ hN hψ hX,
            partial4_static4_succ hN hψ hX]
          simp
        rw [hs]
        simp
      | succ j =>
        have hs : (∑ l : Fin 3, (if k = l then (ψfn y ^ 4)⁻¹ else 0) *
            (partial4 (static4 Nfn ψfn) i.succ X j.succ l.succ +
             partial4 (static4 Nfn ψfn) j.succ X i.succ l.succ -
             partial4 (static4 Nfn ψfn) l.succ X i.succ j.succ)) =
            (ψfn y ^ 4)⁻¹ * (4 * ψfn y ^ 3 *
              ((if j = k then dψ y i else 0) + (if i = k then dψ y j else 0) -
                (if i = j then dψ y k else 0))) := by
          have hterm : ∀ l : Fin 3, (if k = l then (ψfn y ^ 4)⁻¹ else 0) *
              (partial4 (static4 Nfn ψfn) i.succ X j.succ l.succ +
               partial4 (static4 Nfn ψfn) j.succ X i.succ l.succ -
               partial4 (static4 Nfn ψfn) l.succ X i.succ j.succ) =
              if l = k then (ψfn y ^ 4)⁻¹ * (4 * ψfn y ^ 3 *
                ((if j = k then dψ y i else 0) + (if i = k then dψ y j else 0) -
                  (if i = j then dψ y k else 0))) else 0 := by
            intro l
            rw [partial4_static4_succ hN hψ hX, partial4_static4_succ hN hψ hX,
              partial4_static4_succ hN hψ hX]
            by_cases hlk : l = k
            · subst hlk
              simp only [Fin.cases_succ, ite_true]
              by_cases hjk : j = l <;> by_cases hik : i = l <;> by_cases hij : i = j <;>
                simp [hjk, hik, hij, eq_comm]
            · have hkl : k ≠ l := Ne.symm hlk
              simp [hkl, hlk]
          simp_rw [hterm, Finset.sum_ite_eq']
          simp
        rw [hs]
        simp only [Fin.cases_succ]
        by_cases hjk : j = k <;> by_cases hik : i = k <;> by_cases hij : i = j <;>
          simp only [hjk, hik, hij, ite_true, ite_false] <;>
          (try field_simp [hψy]; try norm_num)

lemma space_ne_zero_of_outside {M : ℝ} (hM : 0 ≤ M) {x : Fin 3 → ℝ} (hMr : M < 2 * r3 x) :
    x ≠ 0 := by
  intro h0
  have hr0 : r3 x = 0 := by simp [r3, h0]
  linarith

lemma hasDerivAt_NShares {M : ℝ} (hM : 0 ≤ M) {x : Fin 3 → ℝ} (hMr : M < 2 * r3 x) (a : Fin 3) :
    HasDerivAt (fun s => N (M / r3 (update3 x a s))) (dNShares M x a) (x a) := by
  let U : Set (Fin 3 → ℝ) := {y : Fin 3 → ℝ | M < 2 * r3 y}
  have hU : IsOpen U := isOpen_lt continuous_const (continuous_const.mul continuous_r3)
  have hx : x ∈ U := hMr
  have hx0 : x ≠ 0 := space_ne_zero_of_outside hM hMr
  have hψ0 : psi (M / r3 x) ≠ 0 := (psiShares_pos hM hx0).ne'
  have hN_eq : ∀ y ∈ U, N (M / r3 y) = 2 / psi (M / r3 y) - 1 := by
    intro y hy
    have hr : 0 < r3 y := r3_pos (space_ne_zero_of_outside hM hy)
    have hnonneg : 0 ≤ M / r3 y := by positivity
    exact N_eq_two_div_psi_sub_one (by linarith)
  have hev : (fun s => N (M / r3 (update3 x a s))) =ᶠ[𝓝 (x a)]
      (fun s => 2 / psi (M / r3 (update3 x a s)) - 1) := by
    have hmem : ∀ᶠ s in 𝓝 (x a), update3 x a s ∈ U :=
      (continuous_update3 x a).continuousAt.preimage_mem_nhds
        (hU.mem_nhds (by simpa [update3_eq_self] using hx))
    filter_upwards [hmem] with s hs
    exact hN_eq _ hs
  have hψ1 := hasDerivAt_psiShares M hx0 a
  have hder := ((hasDerivAt_const (x a) (2 : ℝ)).fun_div hψ1
    (by simpa [update3_eq_self] using hψ0)).sub_const 1
  refine (hder.congr_of_eventuallyEq hev).congr_deriv ?_
  simp only [update3_eq_self, dNShares]
  field_simp [hψ0]
  ring

/-- **All 4D Christoffel symbols of `gShares4 M` computed directly from `christoffel4`
(`EinsteinAtRestFromTheShares`).** -/
theorem christoffel4_gShares4 {M : ℝ} (hM : 0 ≤ M) {X : Fin 4 → ℝ}
    (hMr : M < 2 * r3 (space4 X)) (κ μ ν : Fin 4) :
    let x := space4 X
    christoffel4 (gShares4 M) (gShares4Inv M) X κ μ ν =
      Fin.cases
        (Fin.cases (Fin.cases 0 (fun j => dNShares M x j / N (M / r3 x)) ν)
          (fun i => Fin.cases (dNShares M x i / N (M / r3 x)) (fun _ => 0) ν) μ)
        (fun k => Fin.cases
          (Fin.cases (N (M / r3 x) * dNShares M x k / psi (M / r3 x) ^ 4) (fun _ => 0) ν)
          (fun i => Fin.cases 0 (fun j =>
            (2 / psi (M / r3 x)) * ((if j = k then dpsiShares M x i else 0) +
              (if i = k then dpsiShares M x j else 0) -
              (if i = j then dpsiShares M x k else 0))) ν) μ)
        κ := by
  set x := space4 X
  have hx0 : x ≠ 0 := space_ne_zero_of_outside hM hMr
  have hN0 : N (M / r3 x) ≠ 0 := (NShares_pos hM hMr).ne'
  have hψ0 : psi (M / r3 x) ≠ 0 := (psiShares_pos hM hx0).ne'
  unfold gShares4 gShares4Inv
  exact christoffel4_static4_eq hN0 hψ0
    (fun a => hasDerivAt_NShares hM hMr a)
    (fun a => hasDerivAt_psiShares M hx0 a) rfl κ μ ν

/-- Consistency with `GeodesicFromTheShares`: on the radial slice `X = ![t, ρ, 0, 0]` (`ρ > 0`,
`M < 2ρ`), the radial/time components of `christoffel4 (gShares4 M) (gShares4Inv M)` equal
`Gamma_t_tr M ρ`, `Gamma_r_tt M ρ`, and `Gamma_r_rr M ρ`. -/
theorem radial_christoffel4_eq_Gamma {M t ρ : ℝ} (hM : 0 ≤ M) (hρ : 0 < ρ) (hMr : M < 2 * ρ) :
    let X : Fin 4 → ℝ := ![t, ρ, 0, 0]
    christoffel4 (gShares4 M) (gShares4Inv M) X 0 0 1 = Gamma_t_tr M ρ ∧
    christoffel4 (gShares4 M) (gShares4Inv M) X 1 0 0 = Gamma_r_tt M ρ ∧
    christoffel4 (gShares4 M) (gShares4Inv M) X 1 1 1 = Gamma_r_rr M ρ := by
  intro X
  have hx : space4 X = ![ρ, 0, 0] := by
    ext i; fin_cases i <;> rfl
  have hr3 : r3 (space4 X) = ρ := by
    unfold r3
    rw [hx]
    simp [Real.sqrt_sq hρ.le]
  have hMr' : M < 2 * r3 (space4 X) := by simpa [hr3] using hMr
  have hdpsi : dpsiShares M (space4 X) 0 = psi_share' M ρ := by
    unfold dpsiShares psi_share'
    rw [hr3, show space4 X 0 = ρ by rw [hx]; rfl]
    field_simp [hρ.ne']
  have hdN : dNShares M (space4 X) 0 = N_share' M ρ := by
    unfold dNShares N_share'
    rw [hr3, hdpsi, psi_isotropic]
    unfold psi_share'
    have h2rM : 2 * ρ + M ≠ 0 := by positivity
    field_simp [hρ.ne', h2rM]
    ring
  have hGt := (Gamma_t_tr_eq hM hρ hMr).1
  have hGtt := Gamma_r_tt_eq hM hρ
  have hGrr := (Gamma_r_rr_eq hM hρ).1
  refine ⟨?_, ?_, ?_⟩
  · change christoffel4 (gShares4 M) (gShares4Inv M) X 0 0 (Fin.succ 0) = Gamma_t_tr M ρ
    rw [christoffel4_gShares4 hM hMr' 0 0 (Fin.succ 0)]
    simp only [Fin.cases_zero, Fin.cases_succ, hr3, hdN, hGt]
  · change christoffel4 (gShares4 M) (gShares4Inv M) X (Fin.succ 0) 0 0 = Gamma_r_tt M ρ
    rw [christoffel4_gShares4 hM hMr' (Fin.succ 0) 0 0]
    simp only [Fin.cases_zero, Fin.cases_succ, hr3, hdN, hGtt]
  · change christoffel4 (gShares4 M) (gShares4Inv M) X (Fin.succ 0) (Fin.succ 0) (Fin.succ 0) =
      Gamma_r_rr M ρ
    rw [christoffel4_gShares4 hM hMr' (Fin.succ 0) (Fin.succ 0) (Fin.succ 0)]
    simp only [Fin.cases_succ, hr3, hdpsi, hGrr]
    simp only [ite_true]
    ring

/-! ## §2. 3+1 relativistic dispersion Hamiltonian `H_ray3` and `HasDerivAt` partials -/

/-- Squared Euclidean norm `|v|² = v₀² + v₁² + v₂²` on `Fin 3 → ℝ`. -/
def normSq3 (v : Fin 3 → ℝ) : ℝ := v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2

lemma normSq3_eq_sum (v : Fin 3 → ℝ) : normSq3 v = ∑ i : Fin 3, v i ^ 2 := by
  unfold normSq3
  rw [Fin.sum_univ_three]

/-- 3+1 relativistic dispersion Hamiltonian `H = N(M/|x|) √(m² + |p|² / ψ(M/|x|)⁴)`. -/
noncomputable def H_ray3 (M m : ℝ) (x p : Fin 3 → ℝ) : ℝ :=
  N (M / r3 x) * Real.sqrt (m ^ 2 + normSq3 p / psi (M / r3 x) ^ 4)

/-- Momentum partial derivative `∂H_ray3/∂p_i = N(M/|x|) (p_i / ψ⁴) / √(m² + |p|²/ψ⁴)`. -/
noncomputable def dH_ray3_dp (M m : ℝ) (x p : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  N (M / r3 x) * (p i / psi (M / r3 x) ^ 4) /
    Real.sqrt (m ^ 2 + normSq3 p / psi (M / r3 x) ^ 4)

/-- Spatial partial derivative `∂H_ray3/∂x^i`. -/
noncomputable def dH_ray3_dx (M m : ℝ) (x p : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  dNShares M x i * Real.sqrt (m ^ 2 + normSq3 p / psi (M / r3 x) ^ 4) -
    N (M / r3 x) * (2 * normSq3 p * dpsiShares M x i / psi (M / r3 x) ^ 5) /
      Real.sqrt (m ^ 2 + normSq3 p / psi (M / r3 x) ^ 4)

lemma hasDerivAt_normSq3 (v : Fin 3 → ℝ) (i : Fin 3) :
    HasDerivAt (fun s => normSq3 (update3 v i s)) (2 * v i) (v i) := by
  fin_cases i <;> dsimp
  · have h : (fun s => normSq3 (update3 v 0 s)) = fun s => s ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
      ext s; simp [normSq3, update3]
    rw [h]
    simpa using ((hasDerivAt_pow 2 (v 0)).add_const (v 1 ^ 2)).add_const (v 2 ^ 2)
  · have h : (fun s => normSq3 (update3 v 1 s)) = fun s => v 0 ^ 2 + s ^ 2 + v 2 ^ 2 := by
      ext s; simp [normSq3, update3]
    rw [h]
    simpa using ((hasDerivAt_pow 2 (v 1)).const_add (v 0 ^ 2)).add_const (v 2 ^ 2)
  · have h : (fun s => normSq3 (update3 v 2 s)) = fun s => v 0 ^ 2 + v 1 ^ 2 + s ^ 2 := by
      ext s; simp [normSq3, update3]
    rw [h]
    simpa [add_assoc] using (hasDerivAt_pow 2 (v 2)).const_add (v 0 ^ 2 + v 1 ^ 2)

lemma hasDerivAt_H_ray3_dp {M m : ℝ} (hM : 0 ≤ M) {x p : Fin 3 → ℝ}
    (hMr : M < 2 * r3 x)
    (hsq : 0 < m ^ 2 + normSq3 p / psi (M / r3 x) ^ 4) (i : Fin 3) :
    HasDerivAt (fun s => H_ray3 M m x (update3 p i s)) (dH_ray3_dp M m x p i) (p i) := by
  have hx0 : x ≠ 0 := space_ne_zero_of_outside hM hMr
  have hψ0 : psi (M / r3 x) ≠ 0 := (psiShares_pos hM hx0).ne'
  have hs0 : 0 < Real.sqrt (m ^ 2 + normSq3 p / psi (M / r3 x) ^ 4) := Real.sqrt_pos.mpr hsq
  have harg : HasDerivAt (fun s => m ^ 2 + normSq3 (update3 p i s) / psi (M / r3 x) ^ 4)
      ((2 * p i) / psi (M / r3 x) ^ 4) (p i) :=
    ((hasDerivAt_normSq3 p i).div_const (psi (M / r3 x) ^ 4)).const_add (m ^ 2)
  have hmul := (harg.sqrt (by simpa [update3_eq_self] using hsq.ne')).const_mul (N (M / r3 x))
  have hfun : (fun s => N (M / r3 x) *
      Real.sqrt (m ^ 2 + normSq3 (update3 p i s) / psi (M / r3 x) ^ 4)) =
      fun s => H_ray3 M m x (update3 p i s) := rfl
  rw [hfun] at hmul
  refine hmul.congr_deriv ?_
  simp only [update3_eq_self, dH_ray3_dp]
  field_simp [hψ0, hs0.ne']

lemma hasDerivAt_H_ray3_dx {M m : ℝ} (hM : 0 ≤ M) {x p : Fin 3 → ℝ}
    (hMr : M < 2 * r3 x)
    (hsq : 0 < m ^ 2 + normSq3 p / psi (M / r3 x) ^ 4) (i : Fin 3) :
    HasDerivAt (fun s => H_ray3 M m (update3 x i s) p) (dH_ray3_dx M m x p i) (x i) := by
  have hx0 : x ≠ 0 := space_ne_zero_of_outside hM hMr
  have hψ0 : psi (M / r3 x) ≠ 0 := (psiShares_pos hM hx0).ne'
  have hs0 : 0 < Real.sqrt (m ^ 2 + normSq3 p / psi (M / r3 x) ^ 4) := Real.sqrt_pos.mpr hsq
  have hψ1 := hasDerivAt_psiShares M hx0 i
  have hN1 := hasDerivAt_NShares hM hMr i
  have hψ4 : HasDerivAt (fun s => psi (M / r3 (update3 x i s)) ^ 4)
      (4 * psi (M / r3 x) ^ 3 * dpsiShares M x i) (x i) := by
    have h := hψ1.fun_pow 4
    refine h.congr_deriv ?_
    simp [update3_eq_self]
  have hdiv : HasDerivAt (fun s => normSq3 p / psi (M / r3 (update3 x i s)) ^ 4)
      ((0 * psi (M / r3 x) ^ 4 -
        normSq3 p * (4 * psi (M / r3 x) ^ 3 * dpsiShares M x i)) /
        (psi (M / r3 x) ^ 4) ^ 2) (x i) := by
    simpa [update3_eq_self] using (hasDerivAt_const (x i) (normSq3 p)).fun_div hψ4
      (by simpa [update3_eq_self] using pow_ne_zero 4 hψ0)
  have harg := hdiv.const_add (m ^ 2)
  have hmul := hN1.fun_mul (harg.sqrt (by simpa [update3_eq_self] using hsq.ne'))
  have hfun : (fun s => N (M / r3 (update3 x i s)) *
      Real.sqrt (m ^ 2 + normSq3 p / psi (M / r3 (update3 x i s)) ^ 4)) =
      fun s => H_ray3 M m (update3 x i s) p := rfl
  rw [hfun] at hmul
  refine hmul.congr_deriv ?_
  simp only [update3_eq_self, dH_ray3_dx]
  field_simp [hψ0, hs0.ne']
  ring

/-! ## §3. Curve derivatives along `τ ↦ x τ` -/

private lemma hasDerivAt_r3_curve {x x' : ℝ → Fin 3 → ℝ} {τ : ℝ}
    (hx0 : x τ ≠ 0) (hx : ∀ i : Fin 3, HasDerivAt (fun s => x s i) (x' τ i) τ) :
    HasDerivAt (fun s => r3 (x s))
      ((x τ 0 * x' τ 0 + x τ 1 * x' τ 1 + x τ 2 * x' τ 2) / r3 (x τ)) τ := by
  have hrpos : 0 < r3 (x τ) := r3_pos hx0
  have hsqpos : 0 < x τ 0 ^ 2 + x τ 1 ^ 2 + x τ 2 ^ 2 := by
    rw [← r3_sq]; positivity
  have hsum : HasDerivAt (fun s => x s 0 ^ 2 + x s 1 ^ 2 + x s 2 ^ 2)
      (2 * x τ 0 * x' τ 0 + 2 * x τ 1 * x' τ 1 + 2 * x τ 2 * x' τ 2) τ := by
    have h0 := (hx 0).fun_pow 2
    have h1 := (hx 1).fun_pow 2
    have h2 := (hx 2).fun_pow 2
    have h012 := (h0.fun_add h1).fun_add h2
    refine h012.congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  have hsqrt := hsum.sqrt hsqpos.ne'
  have hfun : (fun s => Real.sqrt (x s 0 ^ 2 + x s 1 ^ 2 + x s 2 ^ 2)) = fun s => r3 (x s) := rfl
  rw [hfun] at hsqrt
  refine hsqrt.congr_deriv ?_
  change (2 * x τ 0 * x' τ 0 + 2 * x τ 1 * x' τ 1 + 2 * x τ 2 * x' τ 2) / (2 * r3 (x τ)) =
    (x τ 0 * x' τ 0 + x τ 1 * x' τ 1 + x τ 2 * x' τ 2) / r3 (x τ)
  field_simp [hrpos.ne']

private lemma hasDerivAt_psiShares_curve {M : ℝ} (hM : 0 ≤ M) {x x' : ℝ → Fin 3 → ℝ} {τ : ℝ}
    (hMr : M < 2 * r3 (x τ)) (hx : ∀ i : Fin 3, HasDerivAt (fun s => x s i) (x' τ i) τ) :
    HasDerivAt (fun s => psi (M / r3 (x s))) (∑ i : Fin 3, dpsiShares M (x τ) i * x' τ i) τ := by
  have hx0 : x τ ≠ 0 := space_ne_zero_of_outside hM hMr
  have hrpos : 0 < r3 (x τ) := r3_pos hx0
  have hfun : (fun s => psi (M / r3 (x s))) = fun s => 1 + (M / r3 (x s)) / 2 := by
    ext s; rw [psi_form]
  rw [hfun]
  have hdiv := ((hasDerivAt_const τ M).fun_div (hasDerivAt_r3_curve hx0 hx) hrpos.ne')
  have hadd := (hdiv.div_const 2).const_add 1
  refine hadd.congr_deriv ?_
  rw [Fin.sum_univ_three]
  unfold dpsiShares
  field_simp [hrpos.ne']
  ring

private lemma hasDerivAt_NShares_curve {M : ℝ} (hM : 0 ≤ M) {x x' : ℝ → Fin 3 → ℝ}
    (hMr : ∀ s, M < 2 * r3 (x s)) {τ : ℝ}
    (hx : ∀ i : Fin 3, HasDerivAt (fun s => x s i) (x' τ i) τ) :
    HasDerivAt (fun s => N (M / r3 (x s))) (∑ i : Fin 3, dNShares M (x τ) i * x' τ i) τ := by
  have hx0 : x τ ≠ 0 := space_ne_zero_of_outside hM (hMr τ)
  have hψ0 : psi (M / r3 (x τ)) ≠ 0 := (psiShares_pos hM hx0).ne'
  have hfun : (fun s => N (M / r3 (x s))) = fun s => 2 / psi (M / r3 (x s)) - 1 := by
    ext s
    have hr : 0 < r3 (x s) := r3_pos (space_ne_zero_of_outside hM (hMr s))
    have hnonneg : 0 ≤ M / r3 (x s) := by positivity
    exact N_eq_two_div_psi_sub_one (by linarith)
  rw [hfun]
  have hψ := hasDerivAt_psiShares_curve hM (hMr τ) hx
  have hder := ((hasDerivAt_const τ (2 : ℝ)).fun_div hψ hψ0).sub_const 1
  refine hder.congr_deriv ?_
  simp only [Fin.sum_univ_three, dNShares]
  field_simp [hψ0]
  ring

private lemma hasDerivAt_H_ray3_curve {M m : ℝ} (hM : 0 ≤ M)
    {x x' p p' : ℝ → Fin 3 → ℝ} (hMr : ∀ s, M < 2 * r3 (x s)) {τ : ℝ}
    (hx : ∀ i : Fin 3, HasDerivAt (fun s => x s i) (x' τ i) τ)
    (hp : ∀ i : Fin 3, HasDerivAt (fun s => p s i) (p' τ i) τ)
    (hsq : 0 < m ^ 2 + normSq3 (p τ) / psi (M / r3 (x τ)) ^ 4) :
    HasDerivAt (fun s => H_ray3 M m (x s) (p s))
      (∑ i : Fin 3,
        (dH_ray3_dx M m (x τ) (p τ) i * x' τ i + dH_ray3_dp M m (x τ) (p τ) i * p' τ i)) τ := by
  have hx0 : x τ ≠ 0 := space_ne_zero_of_outside hM (hMr τ)
  have hψ0 : psi (M / r3 (x τ)) ≠ 0 := (psiShares_pos hM hx0).ne'
  have hs0 : 0 < Real.sqrt (m ^ 2 + normSq3 (p τ) / psi (M / r3 (x τ)) ^ 4) :=
    Real.sqrt_pos.mpr hsq
  have hN := hasDerivAt_NShares_curve hM hMr hx
  have hψ := hasDerivAt_psiShares_curve hM (hMr τ) hx
  have hψ4 := hψ.fun_pow 4
  have hp2 : HasDerivAt (fun s => normSq3 (p s))
      (2 * (p τ 0 * p' τ 0 + p τ 1 * p' τ 1 + p τ 2 * p' τ 2)) τ := by
    have h0 := (hp 0).fun_pow 2
    have h1 := (hp 1).fun_pow 2
    have h2 := (hp 2).fun_pow 2
    have hsum := (h0.fun_add h1).fun_add h2
    have hfun : (fun s => p s 0 ^ 2 + p s 1 ^ 2 + p s 2 ^ 2) = fun s => normSq3 (p s) := rfl
    rw [hfun] at hsum
    refine hsum.congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    ring
  have hdiv := hp2.fun_div hψ4 (pow_ne_zero 4 hψ0)
  have harg := hdiv.const_add (m ^ 2)
  have hmul := hN.fun_mul (harg.sqrt hsq.ne')
  have hfun : (fun s => N (M / r3 (x s)) *
      Real.sqrt (m ^ 2 + normSq3 (p s) / psi (M / r3 (x s)) ^ 4)) =
      fun s => H_ray3 M m (x s) (p s) := rfl
  rw [hfun] at hmul
  refine hmul.congr_deriv ?_
  simp only [Fin.sum_univ_three, dH_ray3_dx, dH_ray3_dp, dNShares, dpsiShares,
    Nat.cast_ofNat, Nat.add_one_sub_one]
  field_simp [hψ0, hs0.ne']
  ring

private lemma hasDerivAt_psiShares_space4 {M : ℝ} (hM : 0 ≤ M) {X X' : ℝ → Fin 4 → ℝ} {τ : ℝ}
    (hMr : M < 2 * r3 (space4 (X τ)))
    (hder : ∀ μ : Fin 4, HasDerivAt (fun s => X s μ) (X' τ μ) τ) :
    HasDerivAt (fun s => psi (M / r3 (space4 (X s))))
      (∑ i : Fin 3, dpsiShares M (space4 (X τ)) i * X' τ i.succ) τ :=
  hasDerivAt_psiShares_curve hM (x := fun s => space4 (X s)) (x' := fun s => space4 (X' s))
    hMr (fun i => hder i.succ)

private lemma hasDerivAt_NShares_space4 {M : ℝ} (hM : 0 ≤ M) {X X' : ℝ → Fin 4 → ℝ}
    (hMr : ∀ s, M < 2 * r3 (space4 (X s))) {τ : ℝ}
    (hder : ∀ μ : Fin 4, HasDerivAt (fun s => X s μ) (X' τ μ) τ) :
    HasDerivAt (fun s => N (M / r3 (space4 (X s))))
      (∑ i : Fin 3, dNShares M (space4 (X τ)) i * X' τ i.succ) τ :=
  hasDerivAt_NShares_curve hM (x := fun s => space4 (X s)) (x' := fun s => space4 (X' s))
    hMr (fun i => hder i.succ)

private lemma hasDerivAt_H_ray3_space4 {M m : ℝ} (hM : 0 ≤ M)
    {X X' : ℝ → Fin 4 → ℝ} {p p' : ℝ → Fin 3 → ℝ}
    (hMr : ∀ s, M < 2 * r3 (space4 (X s))) {τ : ℝ}
    (hder : ∀ μ : Fin 4, HasDerivAt (fun s => X s μ) (X' τ μ) τ)
    (hp : ∀ i : Fin 3, HasDerivAt (fun s => p s i) (p' τ i) τ)
    (hsq : 0 < m ^ 2 + normSq3 (p τ) / psi (M / r3 (space4 (X τ))) ^ 4) :
    HasDerivAt (fun s => H_ray3 M m (space4 (X s)) (p s))
      (∑ i : Fin 3,
        (dH_ray3_dx M m (space4 (X τ)) (p τ) i * X' τ i.succ +
          dH_ray3_dp M m (space4 (X τ)) (p τ) i * p' τ i)) τ :=
  hasDerivAt_H_ray3_curve hM (x := fun s => space4 (X s)) (x' := fun s => space4 (X' s))
    hMr (fun i => hder i.succ) hp hsq

/-! ## §4. The 4D geodesic equation (`christoffel4`) and conservation laws -/

/-- The `κ`-th component (`κ : Fin 4`) of the 4D geodesic equation for `gShares4 M` using
`Night.EinsteinAtRestFromTheShares.christoffel4`. -/
def geodesicEq4 (M : ℝ) (X X' X'' : ℝ → Fin 4 → ℝ) (τ : ℝ) (κ : Fin 4) : Prop :=
  X'' τ κ +
    ∑ μ : Fin 4, ∑ ν : Fin 4,
      christoffel4 (gShares4 M) (gShares4Inv M) (X τ) κ μ ν * X' τ μ * X' τ ν = 0

/-- Killing energy `E_K = N(M/|x|)² X'₀` along a 4D trajectory. -/
noncomputable def E_killing4 (M : ℝ) (X X' : ℝ → Fin 4 → ℝ) (τ : ℝ) : ℝ :=
  N (M / r3 (space4 (X τ))) ^ 2 * X' τ 0

/-- 4D metric norm `g_{μν} V^μ V^ν = -N² V₀² + ψ⁴ |V_space|²`. -/
noncomputable def metricNorm4 (M : ℝ) (X V : Fin 4 → ℝ) : ℝ :=
  -(N (M / r3 (space4 X)) ^ 2) * V 0 ^ 2 + psi (M / r3 (space4 X)) ^ 4 * normSq3 (space4 V)

lemma metricNorm4_eq_quadForm (M : ℝ) (X V : Fin 4 → ℝ) :
    metricNorm4 M X V = ∑ μ : Fin 4, ∑ ν : Fin 4, gShares4 M X μ ν * V μ * V ν := by
  unfold metricNorm4 normSq3 gShares4 static4 space4
  rw [Fin.sum_univ_four]
  simp only [Fin.sum_univ_four, Matrix.diagonal_apply]
  simp
  ring

/-- 3D spatial angular momentum `L_{ij} = ψ(M/|x|)⁴ (x_i x'_j - x_j x'_i)`. -/
noncomputable def angMom4 (M : ℝ) (X V : Fin 4 → ℝ) (i j : Fin 3) : ℝ :=
  psi (M / r3 (space4 X)) ^ 4 * (space4 X i * space4 V j - space4 X j * space4 V i)

/-- Explicit expansion of all 4 components of `geodesicEq4` from `christoffel4`. -/
theorem geodesicEq4_iff {M : ℝ} (hM : 0 ≤ M) {X X' X'' : ℝ → Fin 4 → ℝ} {τ : ℝ}
    (hMr : M < 2 * r3 (space4 (X τ))) :
    (∀ κ : Fin 4, geodesicEq4 M X X' X'' τ κ) ↔
      (X'' τ 0 +
        2 * (∑ i : Fin 3, dNShares M (space4 (X τ)) i * X' τ i.succ) /
          N (M / r3 (space4 (X τ))) * X' τ 0 = 0 ∧
      ∀ k : Fin 3,
        X'' τ k.succ +
          (N (M / r3 (space4 (X τ))) * dNShares M (space4 (X τ)) k /
            psi (M / r3 (space4 (X τ))) ^ 4) * X' τ 0 ^ 2 +
          (4 / psi (M / r3 (space4 (X τ)))) *
            (∑ i : Fin 3, dpsiShares M (space4 (X τ)) i * X' τ i.succ) * X' τ k.succ -
          (2 / psi (M / r3 (space4 (X τ)))) * dpsiShares M (space4 (X τ)) k *
            normSq3 (space4 (X' τ)) = 0) := by
  set x := space4 (X τ)
  set x' := space4 (X' τ)
  have hx0 : x ≠ 0 := space_ne_zero_of_outside hM hMr
  have hN0 : N (M / r3 x) ≠ 0 := (NShares_pos hM hMr).ne'
  have hψ0 : psi (M / r3 x) ≠ 0 := (psiShares_pos hM hx0).ne'
  have hzero :
      geodesicEq4 M X X' X'' τ 0 ↔
        X'' τ 0 +
          2 * (∑ i : Fin 3, dNShares M x i * X' τ i.succ) / N (M / r3 x) * X' τ 0 = 0 := by
    unfold geodesicEq4
    have hsum :
        (∑ μ : Fin 4, ∑ ν : Fin 4,
          christoffel4 (gShares4 M) (gShares4Inv M) (X τ) 0 μ ν * X' τ μ * X' τ ν) =
        2 * (∑ i : Fin 3, dNShares M x i * X' τ i.succ) / N (M / r3 x) * X' τ 0 := by
      rw [sum_univ_four_zero_succ]
      simp_rw [sum_univ_four_zero_succ]
      simp_rw [christoffel4_gShares4 hM hMr 0]
      simp only [Fin.cases_zero, Fin.cases_succ, zero_mul, add_zero, Finset.sum_const_zero]
      rw [zero_add, ← Finset.sum_add_distrib]
      have hterm : ∀ i : Fin 3,
          dNShares M (space4 (X τ)) i / N (M / r3 (space4 (X τ))) * X' τ 0 * X' τ i.succ +
          dNShares M (space4 (X τ)) i / N (M / r3 (space4 (X τ))) * X' τ i.succ * X' τ 0 =
          (2 * X' τ 0 / N (M / r3 (space4 (X τ)))) *
            (dNShares M (space4 (X τ)) i * X' τ i.succ) := by
        intro i; ring
      simp_rw [hterm, ← Finset.mul_sum]
      change (2 * X' τ 0 / N (M / r3 x)) * (∑ i : Fin 3, dNShares M x i * X' τ i.succ) = _
      ring
    rw [hsum]
  have hsucc : ∀ k : Fin 3,
      geodesicEq4 M X X' X'' τ k.succ ↔
        X'' τ k.succ +
          (N (M / r3 x) * dNShares M x k / psi (M / r3 x) ^ 4) * X' τ 0 ^ 2 +
          (4 / psi (M / r3 x)) * (∑ i : Fin 3, dpsiShares M x i * X' τ i.succ) * X' τ k.succ -
          (2 / psi (M / r3 x)) * dpsiShares M x k * normSq3 x' = 0 := by
    intro k
    unfold geodesicEq4
    have hsum :
        (∑ μ : Fin 4, ∑ ν : Fin 4,
          christoffel4 (gShares4 M) (gShares4Inv M) (X τ) k.succ μ ν * X' τ μ * X' τ ν) =
        (N (M / r3 x) * dNShares M x k / psi (M / r3 x) ^ 4) * X' τ 0 ^ 2 +
          (4 / psi (M / r3 x)) * (∑ i : Fin 3, dpsiShares M x i * X' τ i.succ) * X' τ k.succ -
          (2 / psi (M / r3 x)) * dpsiShares M x k * normSq3 x' := by
      rw [sum_univ_four_zero_succ]
      simp_rw [sum_univ_four_zero_succ]
      simp_rw [christoffel4_gShares4 hM hMr k.succ]
      simp only [Fin.cases_zero, Fin.cases_succ, zero_mul, add_zero, zero_add,
        Finset.sum_const_zero]
      have hss :
          (∑ i : Fin 3, ∑ j : Fin 3,
            2 / psi (M / r3 x) *
              ((if j = k then dpsiShares M x i else 0) +
                (if i = k then dpsiShares M x j else 0) -
                (if i = j then dpsiShares M x k else 0)) *
              X' τ i.succ * X' τ j.succ) =
          (4 / psi (M / r3 x)) * (∑ i : Fin 3, dpsiShares M x i * X' τ i.succ) * X' τ k.succ -
            (2 / psi (M / r3 x)) * dpsiShares M x k * normSq3 x' := by
        fin_cases k <;> simp [Fin.sum_univ_three, normSq3, x', space4] <;> ring
      rw [hss]
      ring
    rw [hsum]
    constructor <;> intro h <;> linarith
  constructor
  · intro hAll
    exact ⟨hzero.mp (hAll 0), fun k => (hsucc k).mp (hAll k.succ)⟩
  · rintro ⟨h0, hk⟩ κ
    induction κ using Fin.cases with
    | zero => exact hzero.mpr h0
    | succ k => exact (hsucc k).mpr (hk k)

private lemma const_of_hasDerivAt_zero {f : ℝ → ℝ} (hf : ∀ τ, HasDerivAt f 0 τ) (τ τ₀ : ℝ) :
    f τ = f τ₀ := by
  have hcont : Continuous f := continuous_iff_continuousAt.mpr fun s => (hf s).continuousAt
  rcases le_total τ₀ τ with hle | hle
  · exact constant_of_has_deriv_right_zero hcont.continuousOn
      (fun s _ => (hf s).hasDerivWithinAt) τ ⟨hle, le_rfl⟩
  · exact (constant_of_has_deriv_right_zero hcont.continuousOn
      (fun s _ => (hf s).hasDerivWithinAt) τ₀ ⟨hle, le_rfl⟩).symm

/-- **Conservation laws along any 4D geodesic of `gShares4 M`:**
Killing energy `E_killing4`, metric norm `metricNorm4`, and 3D angular momentum `angMom4 i j`
have zero derivative everywhere and remain equal to their values at `τ = 0`. -/
theorem geodesic4_conserved {M : ℝ} (hM : 0 ≤ M)
    (X X' X'' : ℝ → Fin 4 → ℝ)
    (hMr : ∀ τ, M < 2 * r3 (space4 (X τ)))
    (hder : ∀ τ μ, HasDerivAt (fun s => X s μ) (X' τ μ) τ ∧
      HasDerivAt (fun s => X' s μ) (X'' τ μ) τ)
    (hgeo : ∀ τ κ, geodesicEq4 M X X' X'' τ κ) :
    ∀ τ,
      HasDerivAt (E_killing4 M X X') 0 τ ∧ E_killing4 M X X' τ = E_killing4 M X X' 0 ∧
      HasDerivAt (fun s => metricNorm4 M (X s) (X' s)) 0 τ ∧
        metricNorm4 M (X τ) (X' τ) = metricNorm4 M (X 0) (X' 0) ∧
      ∀ i j : Fin 3,
        HasDerivAt (fun s => angMom4 M (X s) (X' s) i j) 0 τ ∧
          angMom4 M (X τ) (X' τ) i j = angMom4 M (X 0) (X' 0) i j := by
  have hEK : ∀ τ, HasDerivAt (E_killing4 M X X') 0 τ := fun τ => by
    have hge := (geodesicEq4_iff hM (hMr τ)).mp (hgeo τ)
    have hN := hasDerivAt_NShares_space4 hM (fun s => hMr s) (fun μ => (hder τ μ).1)
    have hmul := (hN.fun_pow 2).fun_mul (hder τ 0).2
    have hfun : (fun s => N (M / r3 (space4 (X s))) ^ 2 * X' s 0) = E_killing4 M X X' := rfl
    rw [hfun] at hmul
    refine hmul.congr_deriv ?_
    have hN0 : N (M / r3 (space4 (X τ))) ≠ 0 := (NShares_pos hM (hMr τ)).ne'
    have ht'' : X'' τ 0 =
        -(2 * (∑ i : Fin 3, dNShares M (space4 (X τ)) i * X' τ i.succ) /
          N (M / r3 (space4 (X τ))) * X' τ 0) := by linarith [hge.1]
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, ht'']
    change (2 * N (M / r3 (space4 (X τ))) *
        ∑ i : Fin 3, dNShares M (space4 (X τ)) i * X' τ i.succ) * X' τ 0 +
      N (M / r3 (space4 (X τ))) ^ 2 *
        -(2 * (∑ i : Fin 3, dNShares M (space4 (X τ)) i * X' τ i.succ) /
          N (M / r3 (space4 (X τ))) * X' τ 0) = 0
    field_simp [hN0]
    ring
  have hMN : ∀ τ, HasDerivAt (fun s => metricNorm4 M (X s) (X' s)) 0 τ := fun τ => by
    have hge := (geodesicEq4_iff hM (hMr τ)).mp (hgeo τ)
    have hN := hasDerivAt_NShares_space4 hM (fun s => hMr s) (fun μ => (hder τ μ).1)
    have hψ := hasDerivAt_psiShares_space4 hM (hMr τ) (fun μ => (hder τ μ).1)
    have hx'2 : HasDerivAt (fun s => normSq3 (space4 (X' s)))
        (2 * (X' τ 1 * X'' τ 1 + X' τ 2 * X'' τ 2 + X' τ 3 * X'' τ 3)) τ := by
      have h1 := (hder τ 1).2.fun_pow 2
      have h2 := (hder τ 2).2.fun_pow 2
      have h3 := (hder τ 3).2.fun_pow 2
      have hsum := (h1.fun_add h2).fun_add h3
      have hfun : (fun s => X' s 1 ^ 2 + X' s 2 ^ 2 + X' s 3 ^ 2) =
          fun s => normSq3 (space4 (X' s)) := by
        ext s; simp [normSq3, space4]
      rw [hfun] at hsum
      refine hsum.congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      ring
    have hterm1 := ((hN.fun_pow 2).fun_neg).fun_mul ((hder τ 0).2.fun_pow 2)
    have hterm2 := (hψ.fun_pow 4).fun_mul hx'2
    have hsum := hterm1.fun_add hterm2
    have hfun : (fun s => -(N (M / r3 (space4 (X s))) ^ 2) * X' s 0 ^ 2 +
        psi (M / r3 (space4 (X s))) ^ 4 * normSq3 (space4 (X' s))) =
        fun s => metricNorm4 M (X s) (X' s) := rfl
    rw [hfun] at hsum
    refine hsum.congr_deriv ?_
    have hx0 : space4 (X τ) ≠ 0 := space_ne_zero_of_outside hM (hMr τ)
    have hN0 : N (M / r3 (space4 (X τ))) ≠ 0 := (NShares_pos hM (hMr τ)).ne'
    have hψ0 : psi (M / r3 (space4 (X τ))) ≠ 0 := (psiShares_pos hM hx0).ne'
    have ht'' : X'' τ 0 =
        -(2 * (∑ i : Fin 3, dNShares M (space4 (X τ)) i * X' τ i.succ) /
          N (M / r3 (space4 (X τ))) * X' τ 0) := by linarith [hge.1]
    have hx''_eq : ∀ k : Fin 3, X'' τ k.succ =
        -(N (M / r3 (space4 (X τ))) * dNShares M (space4 (X τ)) k /
            psi (M / r3 (space4 (X τ))) ^ 4 * X' τ 0 ^ 2) -
          4 / psi (M / r3 (space4 (X τ))) *
            (∑ i : Fin 3, dpsiShares M (space4 (X τ)) i * X' τ i.succ) * X' τ k.succ +
          2 / psi (M / r3 (space4 (X τ))) * dpsiShares M (space4 (X τ)) k *
            normSq3 (space4 (X' τ)) := fun k => by linarith [hge.2 k]
    have hx'1 : X' τ 1 = X' τ (0 : Fin 3).succ := rfl
    have hx'2 : X' τ 2 = X' τ (1 : Fin 3).succ := rfl
    have hx'3 : X' τ 3 = X' τ (2 : Fin 3).succ := rfl
    have hx''1 : X'' τ 1 = X'' τ (0 : Fin 3).succ := rfl
    have hx''2 : X'' τ 2 = X'' τ (1 : Fin 3).succ := rfl
    have hx''3 : X'' τ 3 = X'' τ (2 : Fin 3).succ := rfl
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    rw [ht'', hx''1, hx''2, hx''3, hx''_eq 0, hx''_eq 1, hx''_eq 2, hx'1, hx'2, hx'3]
    simp only [Fin.sum_univ_three, normSq3, space4]
    change _ = (0 : ℝ)
    field_simp [hN0, hψ0]
    ring
  have hAM : ∀ i j : Fin 3, ∀ τ, HasDerivAt (fun s => angMom4 M (X s) (X' s) i j) 0 τ :=
      fun i j τ => by
    have hge := (geodesicEq4_iff hM (hMr τ)).mp (hgeo τ)
    have hψ := hasDerivAt_psiShares_space4 hM (hMr τ) (fun μ => (hder τ μ).1)
    have hcross : HasDerivAt (fun s => X s i.succ * X' s j.succ - X s j.succ * X' s i.succ)
        ((X' τ i.succ * X' τ j.succ + X τ i.succ * X'' τ j.succ) -
          (X' τ j.succ * X' τ i.succ + X τ j.succ * X'' τ i.succ)) τ :=
      (((hder τ i.succ).1.fun_mul (hder τ j.succ).2).fun_sub
        ((hder τ j.succ).1.fun_mul (hder τ i.succ).2))
    have hmul := (hψ.fun_pow 4).fun_mul hcross
    have hfun : (fun s => psi (M / r3 (space4 (X s))) ^ 4 *
        (X s i.succ * X' s j.succ - X s j.succ * X' s i.succ)) =
        fun s => angMom4 M (X s) (X' s) i j := rfl
    rw [hfun] at hmul
    refine hmul.congr_deriv ?_
    have hx''_eq : ∀ k : Fin 3, X'' τ k.succ =
        -(N (M / r3 (space4 (X τ))) * dNShares M (space4 (X τ)) k /
            psi (M / r3 (space4 (X τ))) ^ 4 * X' τ 0 ^ 2) -
          4 / psi (M / r3 (space4 (X τ))) *
            (∑ l : Fin 3, dpsiShares M (space4 (X τ)) l * X' τ l.succ) * X' τ k.succ +
          2 / psi (M / r3 (space4 (X τ))) * dpsiShares M (space4 (X τ)) k *
            normSq3 (space4 (X' τ)) := fun k => by linarith [hge.2 k]
    have hradial_psi : X τ i.succ * dpsiShares M (space4 (X τ)) j -
        X τ j.succ * dpsiShares M (space4 (X τ)) i = 0 := by
      unfold dpsiShares space4
      ring
    have hradial_N : X τ i.succ * dNShares M (space4 (X τ)) j -
        X τ j.succ * dNShares M (space4 (X τ)) i = 0 := by
      unfold dNShares dpsiShares space4
      ring
    have hx0 : space4 (X τ) ≠ 0 := space_ne_zero_of_outside hM (hMr τ)
    have hψ0 : psi (M / r3 (space4 (X τ))) ≠ 0 := (psiShares_pos hM hx0).ne'
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, hx''_eq i, hx''_eq j]
    have hid :
        4 * psi (M / r3 (space4 (X τ))) ^ 3 *
            (∑ l : Fin 3, dpsiShares M (space4 (X τ)) l * X' τ l.succ) *
            (X τ i.succ * X' τ j.succ - X τ j.succ * X' τ i.succ) +
          psi (M / r3 (space4 (X τ))) ^ 4 *
            (X' τ i.succ * X' τ j.succ +
              X τ i.succ *
                (-(N (M / r3 (space4 (X τ))) * dNShares M (space4 (X τ)) j /
                    psi (M / r3 (space4 (X τ))) ^ 4 * X' τ 0 ^ 2) -
                  4 / psi (M / r3 (space4 (X τ))) *
                    (∑ l : Fin 3, dpsiShares M (space4 (X τ)) l * X' τ l.succ) * X' τ j.succ +
                  2 / psi (M / r3 (space4 (X τ))) * dpsiShares M (space4 (X τ)) j *
                    normSq3 (space4 (X' τ))) -
              (X' τ j.succ * X' τ i.succ +
                X τ j.succ *
                  (-(N (M / r3 (space4 (X τ))) * dNShares M (space4 (X τ)) i /
                      psi (M / r3 (space4 (X τ))) ^ 4 * X' τ 0 ^ 2) -
                    4 / psi (M / r3 (space4 (X τ))) *
                      (∑ l : Fin 3, dpsiShares M (space4 (X τ)) l * X' τ l.succ) * X' τ i.succ +
                    2 / psi (M / r3 (space4 (X τ))) * dpsiShares M (space4 (X τ)) i *
                      normSq3 (space4 (X' τ))))) =
        -(N (M / r3 (space4 (X τ))) * X' τ 0 ^ 2) *
            (X τ i.succ * dNShares M (space4 (X τ)) j -
              X τ j.succ * dNShares M (space4 (X τ)) i) +
          2 * psi (M / r3 (space4 (X τ))) ^ 3 * normSq3 (space4 (X' τ)) *
            (X τ i.succ * dpsiShares M (space4 (X τ)) j -
              X τ j.succ * dpsiShares M (space4 (X τ)) i) := by
      field_simp [hψ0]
      ring
    rw [hid, hradial_N, hradial_psi]
    ring
  intro τ
  refine ⟨hEK τ, const_of_hasDerivAt_zero hEK τ 0, hMN τ, const_of_hasDerivAt_zero hMN τ 0,
    fun i j => ⟨hAM i j τ, const_of_hasDerivAt_zero (hAM i j) τ 0⟩⟩

/-! ## §5. Both-ways equivalence: `H_ray3` Hamilton's equations ↔ 4D `christoffel4` geodesic -/

/-- **Both-ways equivalence between Hamilton's equations for `H_ray3` and all 4 components of
the `christoffel4` geodesic equation**, for any `C²` spacetime trajectory `(X, X', X'')` outside the
horizon and any `C¹` spatial momentum `(p, p')` (`m : ℝ`, `α > 0`). No metric-norm or momentum
identity is assumed in advance. -/
theorem hamilton_ray3_iff_geodesic4_with_momentum {M m α : ℝ} (hM : 0 ≤ M) (hα : 0 < α)
    (X X' X'' : ℝ → Fin 4 → ℝ) (p p' : ℝ → Fin 3 → ℝ)
    (hMr : ∀ τ, M < 2 * r3 (space4 (X τ)))
    (hder : ∀ τ μ, HasDerivAt (fun s => X s μ) (X' τ μ) τ ∧
      HasDerivAt (fun s => X' s μ) (X'' τ μ) τ)
    (hp_der : ∀ τ i, HasDerivAt (fun s => p s i) (p' τ i) τ) :
    (∀ τ,
      0 < m ^ 2 + normSq3 (p τ) / psi (M / r3 (space4 (X τ))) ^ 4 ∧
      X' τ 0 = H_ray3 M m (space4 (X τ)) (p τ) / (α * N (M / r3 (space4 (X τ))) ^ 2) ∧
      (∀ i : Fin 3, X' τ i.succ = dH_ray3_dp M m (space4 (X τ)) (p τ) i * X' τ 0) ∧
      (∀ i : Fin 3, p' τ i = -dH_ray3_dx M m (space4 (X τ)) (p τ) i * X' τ 0)) ↔
    ((∀ τ κ, geodesicEq4 M X X' X'' τ κ) ∧
      (∀ τ, 0 < X' τ 0 ∧
        metricNorm4 M (X τ) (X' τ) = -(m / α) ^ 2 ∧
        ∀ i : Fin 3, p τ i = α * psi (M / r3 (space4 (X τ))) ^ 4 * X' τ i.succ)) := by
  constructor
  · intro hHam
    have hx_simp : ∀ τ (i : Fin 3),
        X' τ i.succ = p τ i / (α * psi (M / r3 (space4 (X τ))) ^ 4) := by
      intro τ i
      obtain ⟨hsq, ht_eq, hx_eq, _⟩ := hHam τ
      have hx0 : space4 (X τ) ≠ 0 := space_ne_zero_of_outside hM (hMr τ)
      have hN0 : N (M / r3 (space4 (X τ))) ≠ 0 := (NShares_pos hM (hMr τ)).ne'
      have hψ0 : psi (M / r3 (space4 (X τ))) ≠ 0 := (psiShares_pos hM hx0).ne'
      set S := Real.sqrt (m ^ 2 + normSq3 (p τ) / psi (M / r3 (space4 (X τ))) ^ 4)
      have hs0 : S ≠ 0 := (Real.sqrt_pos.mpr hsq).ne'
      rw [hx_eq i, ht_eq]
      unfold dH_ray3_dp H_ray3
      change N (M / r3 (space4 (X τ))) * (p τ i / psi (M / r3 (space4 (X τ))) ^ 4) / S *
        (N (M / r3 (space4 (X τ))) * S / (α * N (M / r3 (space4 (X τ))) ^ 2)) =
        p τ i / (α * psi (M / r3 (space4 (X τ))) ^ 4)
      field_simp [hN0, hψ0, hα.ne', hs0]
    have hp_eq_vel : ∀ τ (i : Fin 3),
        p τ i = α * psi (M / r3 (space4 (X τ))) ^ 4 * X' τ i.succ := by
      intro τ i
      have hx0 : space4 (X τ) ≠ 0 := space_ne_zero_of_outside hM (hMr τ)
      have hψ0 : psi (M / r3 (space4 (X τ))) ≠ 0 := (psiShares_pos hM hx0).ne'
      rw [hx_simp τ i]
      field_simp [hψ0, hα.ne']
    have ht_pos : ∀ τ, 0 < X' τ 0 := by
      intro τ
      obtain ⟨hsq, ht_eq, _, _⟩ := hHam τ
      have hNpos : 0 < N (M / r3 (space4 (X τ))) := NShares_pos hM (hMr τ)
      have hspos : 0 < Real.sqrt (m ^ 2 + normSq3 (p τ) / psi (M / r3 (space4 (X τ))) ^ 4) :=
        Real.sqrt_pos.mpr hsq
      rw [ht_eq]
      unfold H_ray3
      positivity
    have hnorm : ∀ τ, metricNorm4 M (X τ) (X' τ) = -(m / α) ^ 2 := by
      intro τ
      obtain ⟨hsq, ht_eq, _, _⟩ := hHam τ
      have hx0 : space4 (X τ) ≠ 0 := space_ne_zero_of_outside hM (hMr τ)
      have hN0 : N (M / r3 (space4 (X τ))) ≠ 0 := (NShares_pos hM (hMr τ)).ne'
      have hψ0 : psi (M / r3 (space4 (X τ))) ≠ 0 := (psiShares_pos hM hx0).ne'
      have hsq2 : Real.sqrt (m ^ 2 + normSq3 (p τ) / psi (M / r3 (space4 (X τ))) ^ 4) ^ 2 =
          m ^ 2 + normSq3 (p τ) / psi (M / r3 (space4 (X τ))) ^ 4 := Real.sq_sqrt hsq.le
      unfold metricNorm4
      have hx'sq : normSq3 (space4 (X' τ)) =
          normSq3 (p τ) / (α * psi (M / r3 (space4 (X τ))) ^ 4) ^ 2 := by
        unfold normSq3
        change X' τ 1 ^ 2 + X' τ 2 ^ 2 + X' τ 3 ^ 2 =
          (p τ 0 ^ 2 + p τ 1 ^ 2 + p τ 2 ^ 2) / (α * psi (M / r3 (space4 (X τ))) ^ 4) ^ 2
        rw [show X' τ 1 = X' τ (0 : Fin 3).succ by rfl,
          show X' τ 2 = X' τ (1 : Fin 3).succ by rfl,
          show X' τ 3 = X' τ (2 : Fin 3).succ by rfl,
          hx_simp τ 0, hx_simp τ 1, hx_simp τ 2]
        ring
      rw [ht_eq, hx'sq]
      unfold H_ray3
      calc -(N (M / r3 (space4 (X τ))) ^ 2) *
            (N (M / r3 (space4 (X τ))) *
              Real.sqrt (m ^ 2 + normSq3 (p τ) / psi (M / r3 (space4 (X τ))) ^ 4) /
              (α * N (M / r3 (space4 (X τ))) ^ 2)) ^ 2 +
            psi (M / r3 (space4 (X τ))) ^ 4 *
              (normSq3 (p τ) / (α * psi (M / r3 (space4 (X τ))) ^ 4) ^ 2)
          = -(Real.sqrt (m ^ 2 + normSq3 (p τ) / psi (M / r3 (space4 (X τ))) ^ 4) ^ 2) / α ^ 2 +
              (normSq3 (p τ) / psi (M / r3 (space4 (X τ))) ^ 4) / α ^ 2 := by
              field_simp [hN0, hψ0, hα.ne']
        _ = -(m / α) ^ 2 := by
              rw [hsq2]; field_simp [hα.ne']; ring
    have hH_zero : ∀ τ, HasDerivAt (fun s => H_ray3 M m (space4 (X s)) (p s)) 0 τ := by
      intro τ
      obtain ⟨hsq, _, hx_eq, hp_eq⟩ := hHam τ
      have hH := hasDerivAt_H_ray3_space4 hM (fun s => hMr s)
        (fun μ => (hder τ μ).1) (fun i => hp_der τ i) hsq
      refine hH.congr_deriv ?_
      have hsum : (∑ i : Fin 3,
          (dH_ray3_dx M m (space4 (X τ)) (p τ) i * X' τ i.succ +
            dH_ray3_dp M m (space4 (X τ)) (p τ) i * p' τ i)) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [hx_eq i, hp_eq i]
        ring
      exact hsum
    have hgeo : ∀ τ κ, geodesicEq4 M X X' X'' τ κ := by
      intro τ
      apply (geodesicEq4_iff hM (hMr τ)).mpr
      obtain ⟨hsq, ht_eq, _, hp_eq⟩ := hHam τ
      have hx0 : space4 (X τ) ≠ 0 := space_ne_zero_of_outside hM (hMr τ)
      have hN0 : N (M / r3 (space4 (X τ))) ≠ 0 := (NShares_pos hM (hMr τ)).ne'
      have hψ0 : psi (M / r3 (space4 (X τ))) ≠ 0 := (psiShares_pos hM hx0).ne'
      have hrt : Real.sqrt (m ^ 2 + normSq3 (p τ) / psi (M / r3 (space4 (X τ))) ^ 4) =
          α * N (M / r3 (space4 (X τ))) * X' τ 0 := by
        have ht := ht_eq
        unfold H_ray3 at ht
        rw [ht]
        field_simp [hN0, hα.ne']
      have hN_curve := hasDerivAt_NShares_space4 hM (fun s => hMr s) (fun μ => (hder τ μ).1)
      have haN2 := (hN_curve.fun_pow 2).const_mul α
      have ht'_comp := ((hH_zero τ).fun_div haN2
        (mul_ne_zero hα.ne' (pow_ne_zero 2 hN0))).congr_of_eventuallyEq
        (show (fun s => X' s 0) =ᶠ[𝓝 τ] _ from
          Filter.Eventually.of_forall fun s => (hHam s).2.1)
      have ht''_val := ((hder τ 0).2.unique ht'_comp)
      refine ⟨?_, ?_⟩
      · rw [ht''_val]
        have ht := ht_eq
        simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
        calc (0 * (α * N (M / r3 (space4 (X τ))) ^ 2) -
              H_ray3 M m (space4 (X τ)) (p τ) *
                (α * (2 * N (M / r3 (space4 (X τ))) *
                  ∑ i : Fin 3, dNShares M (space4 (X τ)) i * X' τ i.succ))) /
              (α * N (M / r3 (space4 (X τ))) ^ 2) ^ 2 +
            2 * (∑ i : Fin 3, dNShares M (space4 (X τ)) i * X' τ i.succ) /
              N (M / r3 (space4 (X τ))) * X' τ 0
            = -(H_ray3 M m (space4 (X τ)) (p τ) / (α * N (M / r3 (space4 (X τ))) ^ 2)) *
                (2 * (∑ i : Fin 3, dNShares M (space4 (X τ)) i * X' τ i.succ) /
                  N (M / r3 (space4 (X τ)))) +
              2 * (∑ i : Fin 3, dNShares M (space4 (X τ)) i * X' τ i.succ) /
                N (M / r3 (space4 (X τ))) * X' τ 0 := by
              field_simp [hN0, hα.ne']; ring
          _ = 0 := by rw [← ht]; ring
      · intro k
        have hψ_curve := hasDerivAt_psiShares_space4 hM (hMr τ) (fun μ => (hder τ μ).1)
        have haψ4 := (hψ_curve.fun_pow 4).const_mul α
        have hx'_comp := ((hp_der τ k).fun_div haψ4
          (mul_ne_zero hα.ne' (pow_ne_zero 4 hψ0))).congr_of_eventuallyEq
          (show (fun s => X' s k.succ) =ᶠ[𝓝 τ] _ from
            Filter.Eventually.of_forall fun s => hx_simp s k)
        have hx''_val := (hder τ k.succ).2.unique hx'_comp
        rw [hx''_val, hp_eq k]
        unfold dH_ray3_dx
        rw [hrt]
        have hpnorm : normSq3 (p τ) =
            α ^ 2 * psi (M / r3 (space4 (X τ))) ^ 8 * normSq3 (space4 (X' τ)) := by
          unfold normSq3
          change p τ 0 ^ 2 + p τ 1 ^ 2 + p τ 2 ^ 2 =
            α ^ 2 * psi (M / r3 (space4 (X τ))) ^ 8 *
              (X' τ (0 : Fin 3).succ ^ 2 + X' τ (1 : Fin 3).succ ^ 2 + X' τ (2 : Fin 3).succ ^ 2)
          rw [hp_eq_vel τ 0, hp_eq_vel τ 1, hp_eq_vel τ 2]
          ring
        rw [hp_eq_vel τ k, hpnorm]
        simp only [Nat.cast_ofNat, Nat.add_one_sub_one]
        have htne : X' τ 0 ≠ 0 := (ht_pos τ).ne'
        field_simp [hN0, hψ0, hα.ne', htne]
        ring
    exact ⟨hgeo, fun τ => ⟨ht_pos τ, hnorm τ, hp_eq_vel τ⟩⟩
  · rintro ⟨hgeo, hdata⟩ τ
    obtain ⟨ht_pos, hnorm, hp_vel⟩ := hdata τ
    have hx0 : space4 (X τ) ≠ 0 := space_ne_zero_of_outside hM (hMr τ)
    have hN0 : N (M / r3 (space4 (X τ))) ≠ 0 := (NShares_pos hM (hMr τ)).ne'
    have hψ0 : psi (M / r3 (space4 (X τ))) ≠ 0 := (psiShares_pos hM hx0).ne'
    have harg_eq : m ^ 2 + normSq3 (p τ) / psi (M / r3 (space4 (X τ))) ^ 4 =
        (α * N (M / r3 (space4 (X τ))) * X' τ 0) ^ 2 := by
      have hn := hnorm
      unfold metricNorm4 at hn
      have hpnorm : normSq3 (p τ) / psi (M / r3 (space4 (X τ))) ^ 4 =
          α ^ 2 * (psi (M / r3 (space4 (X τ))) ^ 4 * normSq3 (space4 (X' τ))) := by
        unfold normSq3
        change (p τ 0 ^ 2 + p τ 1 ^ 2 + p τ 2 ^ 2) / psi (M / r3 (space4 (X τ))) ^ 4 =
          α ^ 2 * (psi (M / r3 (space4 (X τ))) ^ 4 *
            (X' τ (0 : Fin 3).succ ^ 2 + X' τ (1 : Fin 3).succ ^ 2 + X' τ (2 : Fin 3).succ ^ 2))
        rw [hp_vel 0, hp_vel 1, hp_vel 2]
        field_simp [hψ0]
      have h2 : psi (M / r3 (space4 (X τ))) ^ 4 * normSq3 (space4 (X' τ)) =
          N (M / r3 (space4 (X τ))) ^ 2 * X' τ 0 ^ 2 - (m / α) ^ 2 := by linarith
      rw [hpnorm, h2]
      field_simp [hα.ne']
      ring
    have haNt_pos : 0 < α * N (M / r3 (space4 (X τ))) * X' τ 0 :=
      mul_pos (mul_pos hα (NShares_pos hM (hMr τ))) ht_pos
    have hsq_pos : 0 < m ^ 2 + normSq3 (p τ) / psi (M / r3 (space4 (X τ))) ^ 4 := by
      rw [harg_eq]; exact sq_pos_of_pos haNt_pos
    have hrt_eq : Real.sqrt (m ^ 2 + normSq3 (p τ) / psi (M / r3 (space4 (X τ))) ^ 4) =
        α * N (M / r3 (space4 (X τ))) * X' τ 0 := by
      rw [harg_eq, Real.sqrt_sq haNt_pos.le]
    refine ⟨hsq_pos, ?_, ?_, ?_⟩
    · unfold H_ray3
      rw [hrt_eq]
      field_simp [hN0, hα.ne']
    · intro i
      unfold dH_ray3_dp
      rw [hrt_eq, hp_vel i]
      field_simp [hN0, hψ0, hα.ne', ht_pos.ne']
    · intro k
      have hge := (geodesicEq4_iff hM (hMr τ)).mp (hgeo τ)
      have hψ_curve := hasDerivAt_psiShares_space4 hM (hMr τ) (fun μ => (hder τ μ).1)
      have hp_calc := (((hψ_curve.fun_pow 4).const_mul α).fun_mul (hder τ k.succ).2).congr_of_eventuallyEq
        (show (fun s => p s k) =ᶠ[𝓝 τ] _ from
          Filter.Eventually.of_forall fun s => (hdata s).2.2 k)
      have hp'_eq : p' τ k =
          α * (4 * psi (M / r3 (space4 (X τ))) ^ 3 *
            (∑ i : Fin 3, dpsiShares M (space4 (X τ)) i * X' τ i.succ) * X' τ k.succ +
            psi (M / r3 (space4 (X τ))) ^ 4 * X'' τ k.succ) := by
        have h := (hp_der τ k).unique hp_calc
        simp only [Nat.cast_ofNat, Nat.add_one_sub_one] at h
        linarith
      have hx''_eq : X'' τ k.succ =
          -(N (M / r3 (space4 (X τ))) * dNShares M (space4 (X τ)) k /
              psi (M / r3 (space4 (X τ))) ^ 4 * X' τ 0 ^ 2) -
            4 / psi (M / r3 (space4 (X τ))) *
              (∑ i : Fin 3, dpsiShares M (space4 (X τ)) i * X' τ i.succ) * X' τ k.succ +
            2 / psi (M / r3 (space4 (X τ))) * dpsiShares M (space4 (X τ)) k *
              normSq3 (space4 (X' τ)) := by linarith [hge.2 k]
      rw [hp'_eq, hx''_eq]
      unfold dH_ray3_dx
      rw [hrt_eq]
      have hpnorm : normSq3 (p τ) =
          α ^ 2 * psi (M / r3 (space4 (X τ))) ^ 8 * normSq3 (space4 (X' τ)) := by
        unfold normSq3
        change p τ 0 ^ 2 + p τ 1 ^ 2 + p τ 2 ^ 2 =
          α ^ 2 * psi (M / r3 (space4 (X τ))) ^ 8 *
            (X' τ (0 : Fin 3).succ ^ 2 + X' τ (1 : Fin 3).succ ^ 2 + X' τ (2 : Fin 3).succ ^ 2)
        rw [hp_vel 0, hp_vel 1, hp_vel 2]
        ring
      rw [hpnorm]
      field_simp [hN0, hψ0, hα.ne', ht_pos.ne']
      ring

/-- **Existential both-ways equivalence between Hamilton's equations for `H_ray3` and all 4
components of the `christoffel4` geodesic equation** (only initial `0 < X' 0 0` and initial
`metricNorm4 M (X 0) (X' 0) = -(m / α)²` are needed on the geodesic side; conservation propagates
both to all `τ`). -/
theorem hamilton_ray3_iff_geodesic4 {M m α : ℝ} (hM : 0 ≤ M) (hα : 0 < α)
    (X X' X'' : ℝ → Fin 4 → ℝ)
    (hMr : ∀ τ, M < 2 * r3 (space4 (X τ)))
    (hder : ∀ τ μ, HasDerivAt (fun s => X s μ) (X' τ μ) τ ∧
      HasDerivAt (fun s => X' s μ) (X'' τ μ) τ) :
    (∃ p p' : ℝ → Fin 3 → ℝ,
      (∀ τ i, HasDerivAt (fun s => p s i) (p' τ i) τ) ∧
      (∀ τ,
        0 < m ^ 2 + normSq3 (p τ) / psi (M / r3 (space4 (X τ))) ^ 4 ∧
        X' τ 0 = H_ray3 M m (space4 (X τ)) (p τ) / (α * N (M / r3 (space4 (X τ))) ^ 2) ∧
        (∀ i : Fin 3, X' τ i.succ = dH_ray3_dp M m (space4 (X τ)) (p τ) i * X' τ 0) ∧
        (∀ i : Fin 3, p' τ i = -dH_ray3_dx M m (space4 (X τ)) (p τ) i * X' τ 0))) ↔
    ((∀ τ κ, geodesicEq4 M X X' X'' τ κ) ∧
      0 < X' 0 0 ∧ metricNorm4 M (X 0) (X' 0) = -(m / α) ^ 2) := by
  constructor
  · rintro ⟨p, p', hp_der, hHam⟩
    obtain ⟨hgeo, hdata⟩ :=
      (hamilton_ray3_iff_geodesic4_with_momentum hM hα X X' X'' p p' hMr hder hp_der).mp hHam
    exact ⟨hgeo, (hdata 0).1, (hdata 0).2.1⟩
  · rintro ⟨hgeo, ht0_pos, hnorm0⟩
    have hcons := geodesic4_conserved hM X X' X'' hMr hder hgeo
    have ht_pos : ∀ τ, 0 < X' τ 0 := fun τ => by
      have hEK := (hcons τ).2.1
      unfold E_killing4 at hEK
      have hN0_pos : 0 < N (M / r3 (space4 (X 0))) := NShares_pos hM (hMr 0)
      have hN_pos : 0 < N (M / r3 (space4 (X τ))) := NShares_pos hM (hMr τ)
      have hprod : 0 < N (M / r3 (space4 (X τ))) ^ 2 * X' τ 0 := by
        rw [hEK]
        exact mul_pos (sq_pos_of_pos hN0_pos) ht0_pos
      have hsq_pos : 0 < N (M / r3 (space4 (X τ))) ^ 2 := sq_pos_of_pos hN_pos
      nlinarith
    have hnorm : ∀ τ, metricNorm4 M (X τ) (X' τ) = -(m / α) ^ 2 := fun τ => by
      rw [(hcons τ).2.2.2.1, hnorm0]
    let p : ℝ → Fin 3 → ℝ := fun τ i => α * psi (M / r3 (space4 (X τ))) ^ 4 * X' τ i.succ
    let p' : ℝ → Fin 3 → ℝ := fun τ i =>
      α * (4 * psi (M / r3 (space4 (X τ))) ^ 3 *
        (∑ j : Fin 3, dpsiShares M (space4 (X τ)) j * X' τ j.succ) * X' τ i.succ +
        psi (M / r3 (space4 (X τ))) ^ 4 * X'' τ i.succ)
    have hp_der : ∀ τ i, HasDerivAt (fun s => p s i) (p' τ i) τ := fun τ i => by
      have hψ_curve := hasDerivAt_psiShares_space4 hM (hMr τ) (fun μ => (hder τ μ).1)
      have hmul := ((hψ_curve.fun_pow 4).const_mul α).fun_mul (hder τ i.succ).2
      have hfun : (fun s => α * psi (M / r3 (space4 (X s))) ^ 4 * X' s i.succ) =
          fun s => p s i := rfl
      rw [hfun] at hmul
      refine hmul.congr_deriv ?_
      simp only [p', Nat.cast_ofNat, Nat.add_one_sub_one]
      ring
    refine ⟨p, p', hp_der, ?_⟩
    exact (hamilton_ray3_iff_geodesic4_with_momentum hM hα X X' X'' p p' hMr hder hp_der).mpr
      ⟨hgeo, fun τ => ⟨ht_pos τ, hnorm τ, fun _ => rfl⟩⟩

/-! ## §6. Unconditional 4D covariant Hamiltonian equivalence (`H_cov4`) -/

/-- 4D covariant geodesic Hamiltonian `H_cov4 = ½ ∑_{μ,ν} g^{μν}(X) P_μ P_ν`. -/
noncomputable def H_cov4 (M : ℝ) (X P : Fin 4 → ℝ) : ℝ :=
  (1 / 2) * ∑ μ : Fin 4, ∑ ν : Fin 4, gShares4Inv M X μ ν * P μ * P ν

lemma H_cov4_eq (M : ℝ) (X P : Fin 4 → ℝ) :
    H_cov4 M X P =
      (-(P 0 ^ 2) / N (M / r3 (space4 X)) ^ 2 +
        normSq3 (space4 P) / psi (M / r3 (space4 X)) ^ 4) / 2 := by
  unfold H_cov4 gShares4Inv static4Inv normSq3 space4
  rw [Fin.sum_univ_four]
  simp only [Fin.sum_univ_four, Matrix.diagonal_apply]
  simp [div_eq_mul_inv]
  ring

/-- Canonical 4-momentum `P_μ = ∑_ν g_{μν}(X) X'^ν`. -/
noncomputable def P_of4 (M : ℝ) (X X' : ℝ → Fin 4 → ℝ) (τ : ℝ) (μ : Fin 4) : ℝ :=
  ∑ ν : Fin 4, gShares4 M (X τ) μ ν * X' τ ν

lemma P_of4_zero (M : ℝ) (X X' : ℝ → Fin 4 → ℝ) (τ : ℝ) :
    P_of4 M X X' τ 0 = -(N (M / r3 (space4 (X τ))) ^ 2 * X' τ 0) := by
  unfold P_of4 gShares4 static4
  rw [Fin.sum_univ_four]
  simp

lemma P_of4_succ (M : ℝ) (X X' : ℝ → Fin 4 → ℝ) (τ : ℝ) (i : Fin 3) :
    P_of4 M X X' τ i.succ = psi (M / r3 (space4 (X τ))) ^ 4 * X' τ i.succ := by
  unfold P_of4 gShares4 static4
  fin_cases i <;> simp [Fin.sum_univ_four]

/-- Momentum partial derivative `∂H_cov4/∂P_μ`. -/
noncomputable def dH_cov4_dP (M : ℝ) (X P : Fin 4 → ℝ) (μ : Fin 4) : ℝ :=
  ∑ ν : Fin 4, gShares4Inv M X μ ν * P ν

/-- Spacetime coordinate partial derivative `∂H_cov4/∂X^μ`. -/
noncomputable def dH_cov4_dX (M : ℝ) (X P : Fin 4 → ℝ) (μ : Fin 4) : ℝ :=
  Fin.cases 0
    (fun i => P 0 ^ 2 * dNShares M (space4 X) i / N (M / r3 (space4 X)) ^ 3 -
      2 * normSq3 (space4 P) * dpsiShares M (space4 X) i / psi (M / r3 (space4 X)) ^ 5)
    μ

lemma hasDerivAt_H_cov4_dP {M : ℝ} (X P : Fin 4 → ℝ) (μ : Fin 4) :
    HasDerivAt (fun s => H_cov4 M X (update4 P μ s)) (dH_cov4_dP M X P μ) (P μ) := by
  have hfun : (fun s => H_cov4 M X (update4 P μ s)) =
      fun s => (-(update4 P μ s 0 ^ 2) / N (M / r3 (space4 X)) ^ 2 +
        normSq3 (space4 (update4 P μ s)) / psi (M / r3 (space4 X)) ^ 4) / 2 := by
    ext s; exact H_cov4_eq M X (update4 P μ s)
  rw [hfun]
  induction μ using Fin.cases with
  | zero =>
    have hconst : ∀ s, normSq3 (space4 (update4 P 0 s)) = normSq3 (space4 P) := by
      intro s; simp [space4_update4_zero]
    have hfun0 : (fun s => (-(update4 P 0 s 0 ^ 2) / N (M / r3 (space4 X)) ^ 2 +
        normSq3 (space4 (update4 P 0 s)) / psi (M / r3 (space4 X)) ^ 4) / 2) =
        fun s => (-(s ^ 2) / N (M / r3 (space4 X)) ^ 2 +
          normSq3 (space4 P) / psi (M / r3 (space4 X)) ^ 4) / 2 := by
      ext s; rw [hconst]; simp
    rw [hfun0]
    have hsq := (((hasDerivAt_pow 2 (P 0)).fun_neg).div_const (N (M / r3 (space4 X)) ^ 2)).add_const
      (normSq3 (space4 P) / psi (M / r3 (space4 X)) ^ 4)
    refine (hsq.div_const 2).congr_deriv ?_
    unfold dH_cov4_dP gShares4Inv static4Inv
    rw [Fin.sum_univ_four]
    simp [div_eq_mul_inv]
    ring
  | succ i =>
    have h0 : ∀ s, update4 P i.succ s 0 = P 0 := fun s =>
      update4_of_ne P (Fin.succ_ne_zero i).symm s
    have hsp : ∀ s, space4 (update4 P i.succ s) = update3 (space4 P) i s :=
      fun s => space4_update4_succ P i s
    have hfun_i : (fun s => (-(update4 P i.succ s 0 ^ 2) / N (M / r3 (space4 X)) ^ 2 +
        normSq3 (space4 (update4 P i.succ s)) / psi (M / r3 (space4 X)) ^ 4) / 2) =
        fun s => (-(P 0 ^ 2) / N (M / r3 (space4 X)) ^ 2 +
          normSq3 (update3 (space4 P) i s) / psi (M / r3 (space4 X)) ^ 4) / 2 := by
      ext s; rw [h0, hsp]
    rw [hfun_i]
    have hder := ((hasDerivAt_normSq3 (space4 P) i).div_const
      (psi (M / r3 (space4 X)) ^ 4)).const_add (-(P 0 ^ 2) / N (M / r3 (space4 X)) ^ 2)
    refine (hder.div_const 2).congr_deriv ?_
    unfold dH_cov4_dP gShares4Inv static4Inv
    fin_cases i <;> simp [Fin.sum_univ_four, space4, div_eq_mul_inv] <;> ring

lemma hasDerivAt_H_cov4_dX {M : ℝ} (hM : 0 ≤ M) {X P : Fin 4 → ℝ}
    (hMr : M < 2 * r3 (space4 X)) (μ : Fin 4) :
    HasDerivAt (fun s => H_cov4 M (update4 X μ s) P) (dH_cov4_dX M X P μ) (X μ) := by
  have hfun : (fun s => H_cov4 M (update4 X μ s) P) =
      fun s => (-(P 0 ^ 2) / N (M / r3 (space4 (update4 X μ s))) ^ 2 +
        normSq3 (space4 P) / psi (M / r3 (space4 (update4 X μ s))) ^ 4) / 2 := by
    ext s; exact H_cov4_eq M (update4 X μ s) P
  rw [hfun]
  induction μ using Fin.cases with
  | zero =>
    have hconst : (fun s => (-(P 0 ^ 2) / N (M / r3 (space4 (update4 X 0 s))) ^ 2 +
        normSq3 (space4 P) / psi (M / r3 (space4 (update4 X 0 s))) ^ 4) / 2) =
        fun _ => (-(P 0 ^ 2) / N (M / r3 (space4 X)) ^ 2 +
          normSq3 (space4 P) / psi (M / r3 (space4 X)) ^ 4) / 2 := by
      ext s; simp [space4_update4_zero]
    rw [hconst]
    simpa [dH_cov4_dX] using hasDerivAt_const (X 0) _
  | succ i =>
    have hx0 : space4 X ≠ 0 := space_ne_zero_of_outside hM hMr
    have hN0 : N (M / r3 (space4 X)) ≠ 0 := (NShares_pos hM hMr).ne'
    have hψ0 : psi (M / r3 (space4 X)) ≠ 0 := (psiShares_pos hM hx0).ne'
    have hfun_i : (fun s => (-(P 0 ^ 2) / N (M / r3 (space4 (update4 X i.succ s))) ^ 2 +
        normSq3 (space4 P) / psi (M / r3 (space4 (update4 X i.succ s))) ^ 4) / 2) =
        fun s => (-(P 0 ^ 2) / N (M / r3 (update3 (space4 X) i s)) ^ 2 +
          normSq3 (space4 P) / psi (M / r3 (update3 (space4 X) i s)) ^ 4) / 2 := by
      ext s; simp [space4_update4_succ]
    rw [hfun_i]
    have hXi : space4 X i = X i.succ := rfl
    have hN2 : HasDerivAt (fun s => N (M / r3 (update3 (space4 X) i s)) ^ 2)
        (2 * N (M / r3 (space4 X)) * dNShares M (space4 X) i) (X i.succ) := by
      have h := (hasDerivAt_NShares hM hMr i).fun_pow 2
      simp only [update3_eq_self] at h
      rw [hXi] at h
      exact h.congr_deriv (by simp)
    have hψ4 : HasDerivAt (fun s => psi (M / r3 (update3 (space4 X) i s)) ^ 4)
        (4 * psi (M / r3 (space4 X)) ^ 3 * dpsiShares M (space4 X) i) (X i.succ) := by
      have h := (hasDerivAt_psiShares M hx0 i).fun_pow 4
      simp only [update3_eq_self] at h
      rw [hXi] at h
      exact h.congr_deriv (by simp)
    have hA : HasDerivAt (fun s => -(P 0 ^ 2) / N (M / r3 (update3 (space4 X) i s)) ^ 2)
        ((0 * N (M / r3 (space4 X)) ^ 2 -
          (-(P 0 ^ 2)) * (2 * N (M / r3 (space4 X)) * dNShares M (space4 X) i)) /
          (N (M / r3 (space4 X)) ^ 2) ^ 2) (X i.succ) := by
      have h := (hasDerivAt_const (X i.succ) (-(P 0 ^ 2))).fun_div hN2
        (by rw [← hXi, update3_eq_self]; exact pow_ne_zero 2 hN0)
      rw [← hXi, update3_eq_self] at h
      exact h
    have hB : HasDerivAt (fun s => normSq3 (space4 P) / psi (M / r3 (update3 (space4 X) i s)) ^ 4)
        ((0 * psi (M / r3 (space4 X)) ^ 4 -
          normSq3 (space4 P) * (4 * psi (M / r3 (space4 X)) ^ 3 * dpsiShares M (space4 X) i)) /
          (psi (M / r3 (space4 X)) ^ 4) ^ 2) (X i.succ) := by
      have h := (hasDerivAt_const (X i.succ) (normSq3 (space4 P))).fun_div hψ4
        (by rw [← hXi, update3_eq_self]; exact pow_ne_zero 4 hψ0)
      rw [← hXi, update3_eq_self] at h
      exact h
    have hC := (hA.fun_add hB).div_const 2
    refine hC.congr_deriv ?_
    simp only [dH_cov4_dX, Fin.cases_succ]
    field_simp [hN0, hψ0]
    ring

/-- **Unconditional both-ways equivalence between 4D covariant Hamilton's equations for `H_cov4`
and all 4 components of the `christoffel4` geodesic equation** (no mass, `α`, time-orientation,
or norm constraint). -/
theorem covariant4_hamilton_iff_geodesic4 {M : ℝ} (hM : 0 ≤ M)
    (X X' X'' : ℝ → Fin 4 → ℝ)
    (hMr : ∀ τ, M < 2 * r3 (space4 (X τ)))
    (hder : ∀ τ μ, HasDerivAt (fun s => X s μ) (X' τ μ) τ ∧
      HasDerivAt (fun s => X' s μ) (X'' τ μ) τ) :
    let P := P_of4 M X X'
    (∀ τ μ,
      X' τ μ = dH_cov4_dP M (X τ) (P τ) μ ∧
      HasDerivAt (fun s => P s μ) (-dH_cov4_dX M (X τ) (P τ) μ) τ) ↔
    (∀ τ κ, geodesicEq4 M X X' X'' τ κ) := by
  intro P
  have hP0_der : ∀ τ, HasDerivAt (fun s => P s 0)
      (-(2 * N (M / r3 (space4 (X τ))) *
          (∑ i : Fin 3, dNShares M (space4 (X τ)) i * X' τ i.succ) * X' τ 0 +
        N (M / r3 (space4 (X τ))) ^ 2 * X'' τ 0)) τ := fun τ => by
    have hN := hasDerivAt_NShares_space4 hM (fun s => hMr s) (fun μ => (hder τ μ).1)
    have hmul := ((hN.fun_pow 2).fun_mul (hder τ 0).2).fun_neg
    have hfun : (fun s => -(N (M / r3 (space4 (X s))) ^ 2 * X' s 0)) = fun s => P s 0 := by
      ext s; exact (P_of4_zero M X X' s).symm
    rw [hfun] at hmul
    refine hmul.congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  have hPi_der : ∀ τ (i : Fin 3), HasDerivAt (fun s => P s i.succ)
      (4 * psi (M / r3 (space4 (X τ))) ^ 3 *
          (∑ j : Fin 3, dpsiShares M (space4 (X τ)) j * X' τ j.succ) * X' τ i.succ +
        psi (M / r3 (space4 (X τ))) ^ 4 * X'' τ i.succ) τ := fun τ i => by
    have hψ := hasDerivAt_psiShares_space4 hM (hMr τ) (fun μ => (hder τ μ).1)
    have hmul := (hψ.fun_pow 4).fun_mul (hder τ i.succ).2
    have hfun : (fun s => psi (M / r3 (space4 (X s))) ^ 4 * X' s i.succ) =
        fun s => P s i.succ := by
      ext s; exact (P_of4_succ M X X' s i).symm
    rw [hfun] at hmul
    refine hmul.congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one]
  constructor
  · intro hHam τ
    apply (geodesicEq4_iff hM (hMr τ)).mpr
    have hx0 : space4 (X τ) ≠ 0 := space_ne_zero_of_outside hM (hMr τ)
    have hN0 : N (M / r3 (space4 (X τ))) ≠ 0 := (NShares_pos hM (hMr τ)).ne'
    have hψ0 : psi (M / r3 (space4 (X τ))) ≠ 0 := (psiShares_pos hM hx0).ne'
    have hP0_eq : -(2 * N (M / r3 (space4 (X τ))) *
        (∑ i : Fin 3, dNShares M (space4 (X τ)) i * X' τ i.succ) * X' τ 0 +
        N (M / r3 (space4 (X τ))) ^ 2 * X'' τ 0) = 0 := by
      have h := (hP0_der τ).unique (hHam τ 0).2
      simpa [dH_cov4_dX] using h
    refine ⟨?_, ?_⟩
    · have hmul : N (M / r3 (space4 (X τ))) ^ 2 * (X'' τ 0 +
          2 * (∑ i : Fin 3, dNShares M (space4 (X τ)) i * X' τ i.succ) /
            N (M / r3 (space4 (X τ))) * X' τ 0) = 0 := by
        calc N (M / r3 (space4 (X τ))) ^ 2 * (X'' τ 0 +
              2 * (∑ i : Fin 3, dNShares M (space4 (X τ)) i * X' τ i.succ) /
                N (M / r3 (space4 (X τ))) * X' τ 0)
            = 2 * N (M / r3 (space4 (X τ))) *
                (∑ i : Fin 3, dNShares M (space4 (X τ)) i * X' τ i.succ) * X' τ 0 +
              N (M / r3 (space4 (X τ))) ^ 2 * X'' τ 0 := by field_simp [hN0]; ring
          _ = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 hN0)
    · intro k
      have hPk_eq := (hPi_der τ k).unique (hHam τ k.succ).2
      simp only [dH_cov4_dX, Fin.cases_succ] at hPk_eq
      have hP0_val : P τ 0 = -(N (M / r3 (space4 (X τ))) ^ 2 * X' τ 0) := P_of4_zero M X X' τ
      have hPnorm : normSq3 (space4 (P τ)) =
          psi (M / r3 (space4 (X τ))) ^ 8 * normSq3 (space4 (X' τ)) := by
        unfold normSq3
        change P τ (0 : Fin 3).succ ^ 2 + P τ (1 : Fin 3).succ ^ 2 + P τ (2 : Fin 3).succ ^ 2 =
          psi (M / r3 (space4 (X τ))) ^ 8 *
            (X' τ (0 : Fin 3).succ ^ 2 + X' τ (1 : Fin 3).succ ^ 2 + X' τ (2 : Fin 3).succ ^ 2)
        dsimp only [P]
        rw [P_of4_succ M X X' τ 0, P_of4_succ M X X' τ 1, P_of4_succ M X X' τ 2]
        ring
      rw [hP0_val, hPnorm] at hPk_eq
      have hmul : psi (M / r3 (space4 (X τ))) ^ 4 * (X'' τ k.succ +
          (N (M / r3 (space4 (X τ))) * dNShares M (space4 (X τ)) k /
            psi (M / r3 (space4 (X τ))) ^ 4) * X' τ 0 ^ 2 +
          (4 / psi (M / r3 (space4 (X τ)))) *
            (∑ i : Fin 3, dpsiShares M (space4 (X τ)) i * X' τ i.succ) * X' τ k.succ -
          (2 / psi (M / r3 (space4 (X τ)))) * dpsiShares M (space4 (X τ)) k *
            normSq3 (space4 (X' τ))) = 0 := by
        have hsub : -(N (M / r3 (space4 (X τ))) ^ 4 * X' τ 0 ^ 2 * dNShares M (space4 (X τ)) k /
              N (M / r3 (space4 (X τ))) ^ 3 -
            2 * (psi (M / r3 (space4 (X τ))) ^ 8 * normSq3 (space4 (X' τ))) *
              dpsiShares M (space4 (X τ)) k / psi (M / r3 (space4 (X τ))) ^ 5) =
            -(N (M / r3 (space4 (X τ))) * dNShares M (space4 (X τ)) k * X' τ 0 ^ 2) +
              2 * psi (M / r3 (space4 (X τ))) ^ 3 * dpsiShares M (space4 (X τ)) k *
                normSq3 (space4 (X' τ)) := by
          field_simp [hN0, hψ0]; ring
        calc psi (M / r3 (space4 (X τ))) ^ 4 * (X'' τ k.succ +
              (N (M / r3 (space4 (X τ))) * dNShares M (space4 (X τ)) k /
                psi (M / r3 (space4 (X τ))) ^ 4) * X' τ 0 ^ 2 +
              (4 / psi (M / r3 (space4 (X τ)))) *
                (∑ i : Fin 3, dpsiShares M (space4 (X τ)) i * X' τ i.succ) * X' τ k.succ -
              (2 / psi (M / r3 (space4 (X τ)))) * dpsiShares M (space4 (X τ)) k *
                normSq3 (space4 (X' τ)))
            = (4 * psi (M / r3 (space4 (X τ))) ^ 3 *
                (∑ i : Fin 3, dpsiShares M (space4 (X τ)) i * X' τ i.succ) * X' τ k.succ +
                psi (M / r3 (space4 (X τ))) ^ 4 * X'' τ k.succ) -
              (-(N (M / r3 (space4 (X τ))) * dNShares M (space4 (X τ)) k * X' τ 0 ^ 2) +
                2 * psi (M / r3 (space4 (X τ))) ^ 3 * dpsiShares M (space4 (X τ)) k *
                  normSq3 (space4 (X' τ))) := by
              field_simp [hψ0]; ring
          _ = 0 := by
              have heq := hPk_eq
              have hsq' : (-(N (M / r3 (space4 (X τ))) ^ 2 * X' τ 0)) ^ 2 =
                  N (M / r3 (space4 (X τ))) ^ 4 * X' τ 0 ^ 2 := by ring
              rw [hsq'] at heq
              linarith [hsub]
      exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 4 hψ0)
  · intro hGeo τ μ
    have hx0 : space4 (X τ) ≠ 0 := space_ne_zero_of_outside hM (hMr τ)
    have hN0 : N (M / r3 (space4 (X τ))) ≠ 0 := (NShares_pos hM (hMr τ)).ne'
    have hψ0 : psi (M / r3 (space4 (X τ))) ≠ 0 := (psiShares_pos hM hx0).ne'
    have hge := (geodesicEq4_iff hM (hMr τ)).mp (hGeo τ)
    refine ⟨?_, ?_⟩
    · unfold dH_cov4_dP gShares4Inv static4Inv
      rw [Fin.sum_univ_four]
      dsimp only [P]
      rw [show (1 : Fin 4) = Fin.succ 0 by rfl,
        show (2 : Fin 4) = Fin.succ 1 by rfl,
        show (3 : Fin 4) = Fin.succ 2 by rfl,
        P_of4_zero M X X' τ, P_of4_succ M X X' τ 0, P_of4_succ M X X' τ 1,
        P_of4_succ M X X' τ 2]
      fin_cases μ <;> simp <;> field_simp [hN0, hψ0]
    · induction μ using Fin.cases with
      | zero =>
        refine (hP0_der τ).congr_deriv ?_
        have ht'' : X'' τ 0 =
            -(2 * (∑ i : Fin 3, dNShares M (space4 (X τ)) i * X' τ i.succ) /
              N (M / r3 (space4 (X τ))) * X' τ 0) := by linarith [hge.1]
        rw [ht'']
        simp only [dH_cov4_dX, Fin.cases_zero]
        field_simp [hN0]
        ring
      | succ k =>
        refine (hPi_der τ k).congr_deriv ?_
        have hx''_eq : X'' τ k.succ =
            -(N (M / r3 (space4 (X τ))) * dNShares M (space4 (X τ)) k /
                psi (M / r3 (space4 (X τ))) ^ 4 * X' τ 0 ^ 2) -
              4 / psi (M / r3 (space4 (X τ))) *
                (∑ i : Fin 3, dpsiShares M (space4 (X τ)) i * X' τ i.succ) * X' τ k.succ +
              2 / psi (M / r3 (space4 (X τ))) * dpsiShares M (space4 (X τ)) k *
                normSq3 (space4 (X' τ)) := by linarith [hge.2 k]
        rw [hx''_eq]
        simp only [dH_cov4_dX, Fin.cases_succ]
        dsimp only [P]
        have hP0_val : P_of4 M X X' τ 0 = -(N (M / r3 (space4 (X τ))) ^ 2 * X' τ 0) :=
          P_of4_zero M X X' τ
        have hPnorm : normSq3 (space4 (P_of4 M X X' τ)) =
            psi (M / r3 (space4 (X τ))) ^ 8 * normSq3 (space4 (X' τ)) := by
          unfold normSq3
          change P_of4 M X X' τ (0 : Fin 3).succ ^ 2 + P_of4 M X X' τ (1 : Fin 3).succ ^ 2 +
              P_of4 M X X' τ (2 : Fin 3).succ ^ 2 =
            psi (M / r3 (space4 (X τ))) ^ 8 *
              (X' τ (0 : Fin 3).succ ^ 2 + X' τ (1 : Fin 3).succ ^ 2 + X' τ (2 : Fin 3).succ ^ 2)
          rw [P_of4_succ M X X' τ 0, P_of4_succ M X X' τ 1, P_of4_succ M X X' τ 2]
          ring
        rw [hP0_val, hPnorm]
        field_simp [hN0, hψ0]
        ring

/-! ## §7. Collecting theorem -/

/-- **All components of the 3+1 geodesic equation from the tower's shares (`CRY-076`).**
For `g = diag(-N(M/|x|)², ψ(M/|x|)⁴ δ_{ij})` (`gShares4 M`, `gShares4Inv M` from
`Night.EinsteinAtRestFromTheShares`, `M ≥ 0`) outside the horizon (`M < 2 r3 (space4 X)`):
1. `gShares4 M X * gShares4Inv M X = 1`, `metricNorm4` equals the 4×4 quadratic form of `gShares4 M`,
   and all 64 components of `christoffel4 (gShares4 M) (gShares4Inv M)` match the derivative-based
   expressions in `dNShares`, `dpsiShares`, `N`, `psi` (reducing on the radial slice `![t, ρ, 0, 0]`
   to `Gamma_t_tr`, `Gamma_r_tt`, `Gamma_r_rr` of `Night.GeodesicFromTheShares`).
2. `HasDerivAt` partial derivatives of `H_ray3 M m x p = N(M/|x|) √(m² + |p|² / ψ(M/|x|)⁴)`
   match `dH_ray3_dp` and `dH_ray3_dx`.
3. Both-ways equivalence `hamilton_ray3_iff_geodesic4_with_momentum` and
   `hamilton_ray3_iff_geodesic4`: Hamilton's equations of `H_ray3` hold IF AND ONLY IF all 4
   components `κ : Fin 4` of the `christoffel4` geodesic equation hold (with `0 < X' 0 0` and
   `metricNorm4 M (X 0) (X' 0) = -(m / α)²` on the geodesic side).
4. Unconditional both-ways equivalence for the 4D covariant Hamiltonian `H_cov4` and the
   `christoffel4` geodesic equation.
5. Every solution of the `christoffel4` geodesic equation conserves Killing energy `E_killing4`,
   metric norm `metricNorm4`, and 3D angular momentum `angMom4 i j`. -/
theorem geodesic_all_components (M : ℝ) (hM : 0 ≤ M)
    (X X' X'' : ℝ → Fin 4 → ℝ)
    (hMr : ∀ τ, M < 2 * r3 (space4 (X τ)))
    (hder : ∀ τ μ, HasDerivAt (fun s => X s μ) (X' τ μ) τ ∧
      HasDerivAt (fun s => X' s μ) (X'' τ μ) τ) :
    (∀ τ,
      gShares4 M (X τ) * gShares4Inv M (X τ) = 1 ∧
      metricNorm4 M (X τ) (X' τ) =
        ∑ μ : Fin 4, ∑ ν : Fin 4, gShares4 M (X τ) μ ν * X' τ μ * X' τ ν ∧
      ∀ κ μ ν : Fin 4,
        let x := space4 (X τ)
        christoffel4 (gShares4 M) (gShares4Inv M) (X τ) κ μ ν =
          Fin.cases
            (Fin.cases (Fin.cases 0 (fun j => dNShares M x j / N (M / r3 x)) ν)
              (fun i => Fin.cases (dNShares M x i / N (M / r3 x)) (fun _ => 0) ν) μ)
            (fun k => Fin.cases
              (Fin.cases (N (M / r3 x) * dNShares M x k / psi (M / r3 x) ^ 4) (fun _ => 0) ν)
              (fun i => Fin.cases 0 (fun j =>
                (2 / psi (M / r3 x)) * ((if j = k then dpsiShares M x i else 0) +
                  (if i = k then dpsiShares M x j else 0) -
                  (if i = j then dpsiShares M x k else 0))) ν) μ)
            κ) ∧
    (∀ t ρ : ℝ, 0 < ρ → M < 2 * ρ →
      christoffel4 (gShares4 M) (gShares4Inv M) ![t, ρ, 0, 0] 0 0 1 = Gamma_t_tr M ρ ∧
      christoffel4 (gShares4 M) (gShares4Inv M) ![t, ρ, 0, 0] 1 0 0 = Gamma_r_tt M ρ ∧
      christoffel4 (gShares4 M) (gShares4Inv M) ![t, ρ, 0, 0] 1 1 1 = Gamma_r_rr M ρ) ∧
    (∀ (m : ℝ) (x p : Fin 3 → ℝ), M < 2 * r3 x →
      0 < m ^ 2 + normSq3 p / psi (M / r3 x) ^ 4 →
      ∀ i : Fin 3,
        HasDerivAt (fun s => H_ray3 M m x (update3 p i s)) (dH_ray3_dp M m x p i) (p i) ∧
        HasDerivAt (fun s => H_ray3 M m (update3 x i s) p) (dH_ray3_dx M m x p i) (x i)) ∧
    (∀ (m α : ℝ), 0 < α → ∀ p p' : ℝ → Fin 3 → ℝ,
      (∀ τ i, HasDerivAt (fun s => p s i) (p' τ i) τ) →
      ((∀ τ,
        0 < m ^ 2 + normSq3 (p τ) / psi (M / r3 (space4 (X τ))) ^ 4 ∧
        X' τ 0 = H_ray3 M m (space4 (X τ)) (p τ) / (α * N (M / r3 (space4 (X τ))) ^ 2) ∧
        (∀ i : Fin 3, X' τ i.succ = dH_ray3_dp M m (space4 (X τ)) (p τ) i * X' τ 0) ∧
        (∀ i : Fin 3, p' τ i = -dH_ray3_dx M m (space4 (X τ)) (p τ) i * X' τ 0)) ↔
      ((∀ τ κ, geodesicEq4 M X X' X'' τ κ) ∧
        (∀ τ, 0 < X' τ 0 ∧
          metricNorm4 M (X τ) (X' τ) = -(m / α) ^ 2 ∧
          ∀ i : Fin 3, p τ i = α * psi (M / r3 (space4 (X τ))) ^ 4 * X' τ i.succ)))) ∧
    (∀ (m α : ℝ), 0 < α →
      ((∃ p p' : ℝ → Fin 3 → ℝ,
        (∀ τ i, HasDerivAt (fun s => p s i) (p' τ i) τ) ∧
        (∀ τ,
          0 < m ^ 2 + normSq3 (p τ) / psi (M / r3 (space4 (X τ))) ^ 4 ∧
          X' τ 0 = H_ray3 M m (space4 (X τ)) (p τ) / (α * N (M / r3 (space4 (X τ))) ^ 2) ∧
          (∀ i : Fin 3, X' τ i.succ = dH_ray3_dp M m (space4 (X τ)) (p τ) i * X' τ 0) ∧
          (∀ i : Fin 3, p' τ i = -dH_ray3_dx M m (space4 (X τ)) (p τ) i * X' τ 0))) ↔
      ((∀ τ κ, geodesicEq4 M X X' X'' τ κ) ∧
        0 < X' 0 0 ∧ metricNorm4 M (X 0) (X' 0) = -(m / α) ^ 2))) ∧
    (let P := P_of4 M X X'
     (∀ τ μ,
       X' τ μ = dH_cov4_dP M (X τ) (P τ) μ ∧
       HasDerivAt (fun s => P s μ) (-dH_cov4_dX M (X τ) (P τ) μ) τ) ↔
     (∀ τ κ, geodesicEq4 M X X' X'' τ κ)) ∧
    ((∀ τ κ, geodesicEq4 M X X' X'' τ κ) →
      ∀ τ,
        HasDerivAt (E_killing4 M X X') 0 τ ∧ E_killing4 M X X' τ = E_killing4 M X X' 0 ∧
        HasDerivAt (fun s => metricNorm4 M (X s) (X' s)) 0 τ ∧
          metricNorm4 M (X τ) (X' τ) = metricNorm4 M (X 0) (X' 0) ∧
        ∀ i j : Fin 3,
          HasDerivAt (fun s => angMom4 M (X s) (X' s) i j) 0 τ ∧
            angMom4 M (X τ) (X' τ) i j = angMom4 M (X 0) (X' 0) i j) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro τ
    have hx0 : space4 (X τ) ≠ 0 := space_ne_zero_of_outside hM (hMr τ)
    have hN0 : N (M / r3 (space4 (X τ))) ≠ 0 := (NShares_pos hM (hMr τ)).ne'
    have hψ0 : psi (M / r3 (space4 (X τ))) ≠ 0 := (psiShares_pos hM hx0).ne'
    refine ⟨static4_mul_inv hN0 hψ0, metricNorm4_eq_quadForm M (X τ) (X' τ), ?_⟩
    exact fun κ μ ν => christoffel4_gShares4 hM (hMr τ) κ μ ν
  · intro t ρ hρ hMr_r
    exact radial_christoffel4_eq_Gamma hM hρ hMr_r
  · intro m x p hMr_x hsq i
    exact ⟨hasDerivAt_H_ray3_dp hM hMr_x hsq i, hasDerivAt_H_ray3_dx hM hMr_x hsq i⟩
  · intro m α hα p p' hp_der
    exact hamilton_ray3_iff_geodesic4_with_momentum hM hα X X' X'' p p' hMr hder hp_der
  · intro m α hα
    exact hamilton_ray3_iff_geodesic4 hM hα X X' X'' hMr hder
  · exact covariant4_hamilton_iff_geodesic4 hM X X' X'' hMr hder
  · intro hgeo
    exact geodesic4_conserved hM X X' X'' hMr hder hgeo

#print axioms geodesic_all_components

end Mixed.Gravity.GeodesicWithAngles
