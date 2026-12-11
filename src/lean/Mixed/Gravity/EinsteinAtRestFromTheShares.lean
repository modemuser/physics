import Mathlib
import Physics.Gravity.TwoRulesGiveSchwarzschild
import Physics.Gravity.GravityTests
import Physics.Gravity.CountsAreWalkers
import Physics.SpaceTime.RuleInTimeOnLinks
import Mixed.Gravity.GravityPremisesOnTheTower

/-!
# Einstein's equations at rest from the model's shares

**Records:** CRY-758
**Shows:**
- **3D Riemannian geometry from metric derivatives (`partial3`, `christoffel3`, `ricci3`, `scalarCurv3`):** defined directly from Mathlib `deriv` of any metric `g : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ` and its inverse `gInv`, without hardcoding `-8 ∇²ψ / ψ⁵`:
- `scalarCurv3_conf3`: for any positive `C²` conformal factor `φ` on an open set `U ⊆ ℝ³` with commuting second coordinate partials, computing `christoffel3`, `ricci3`, and `scalarCurv3` of `conf3 φ = φ⁴ δ` proves `scalarCurv3 (conf3 φ) (conf3Inv φ) x = -8 (Δφ x) / (φ x)⁵`.
- `scalarCurv3_gSpherical3`: for any positive `C²` radial conformal factor `A : ℝ → ℝ` on `(0, ∞)`, computing `christoffel3`, `ricci3`, and `scalarCurv3` of the warped spherical 3-metric `gSpherical3 A (ρ, θ, φ) = diag(A(ρ), A(ρ) ρ², A(ρ) ρ² sin² θ)` proves `scalarCurv3 = (-4 ρ A A'' - 8 A A' + 3 ρ A'²) / (2 ρ A³)`.
- **4D static Lorentzian geometry (`partial4`, `christoffel4`, `ricci4`, `scalarCurv4`, `einstein4`):**
- `ricci4_static4`: computes all 16 components of `ricci4` for a general static isotropic-type metric `diag(-N(x)², ψ(x)⁴, ψ(x)⁴, ψ(x)⁴)` directly from Christoffel symbols and `deriv`.
**Does not show:**
- Derivation of the two working rules (`N = α/ω`, `ψ = 2ω`) or of the harmonic share profile `U = M / ρ` on the discrete net (`RadialHarmonicOnTheShares` derives `a + b/ρ` from the radial ODE; `MeanValueToLaplaceOnTheNet` links `8`-neighbour mean value to `ΔU = 0`).
- Dynamical (non-static) ADM evolution equations or time-dependent 4D Einstein equations.
- Existence of a Green function / dipole source solution on a finite periodic box `Place n` (only the exact algebraic Poisson identity and zero-net-flux constraint are proven).
- `hM : 0 ≤ M`: nonnegative mass parameter (free constant of Schwarzschild/ADM).
**Rests on:** ClockAndRulerRules, HarmonicShares, RadialHarmonicExcess
-/

namespace Mixed.Gravity.EinsteinAtRestFromTheShares

open Real Filter Topology Finset
open Physics.Gravity.TwoRulesGiveSchwarzschild
open Physics.Gravity.GravityTests
open Physics.Gravity.CountsAreWalkers
open Physics.SpaceTime.RuleInTimeOnLinks (Place step)
open Mixed.Gravity.GravityPremisesOnTheTower

/-! ## §1. Coordinate updates and 3D Riemannian curvature from `deriv` -/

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

lemma continuous_update3 (x : Fin 3 → ℝ) (a : Fin 3) : Continuous (fun s => update3 x a s) := by
  refine continuous_pi fun j => ?_
  by_cases h : j = a
  · simp only [update3, h, ite_true]; exact continuous_id
  · simp only [update3, h, ite_false]; exact continuous_const

/-- Coordinate partial derivative `∂_a (g_{ij})` at `x : Fin 3 → ℝ`. -/
noncomputable def partial3 (g : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (a : Fin 3) (x : Fin 3 → ℝ) (i j : Fin 3) : ℝ :=
  deriv (fun s => g (update3 x a s) i j) (x a)

/-- Coordinate partial derivative `∂_a f` of a scalar field `f : (Fin 3 → ℝ) → ℝ`. -/
noncomputable def partialS3 (f : (Fin 3 → ℝ) → ℝ) (a : Fin 3) (x : Fin 3 → ℝ) : ℝ :=
  deriv (fun s => f (update3 x a s)) (x a)

/-- Christoffel symbols `Γ^k_{ij} = ½ ∑_l g^{kl} (∂_i g_{jl} + ∂_j g_{il} - ∂_l g_{ij})`. -/
noncomputable def christoffel3 (g gInv : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (x : Fin 3 → ℝ) (k i j : Fin 3) : ℝ :=
  (1 / 2) * ∑ l : Fin 3, gInv x k l *
    (partial3 g i x j l + partial3 g j x i l - partial3 g l x i j)

/-- Ricci tensor `R_{ij} = ∑_k (∂_k Γ^k_{ij} - ∂_j Γ^k_{ik}) + ∑_{k,l} (Γ^k_{kl} Γ^l_{ij} - Γ^k_{jl} Γ^l_{ik})`. -/
noncomputable def ricci3 (g gInv : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (x : Fin 3 → ℝ) (i j : Fin 3) : ℝ :=
  ∑ k : Fin 3,
    (partialS3 (fun y => christoffel3 g gInv y k i j) k x -
      partialS3 (fun y => christoffel3 g gInv y k i k) j x) +
  ∑ k : Fin 3, ∑ l : Fin 3,
    (christoffel3 g gInv x k k l * christoffel3 g gInv x l i j -
      christoffel3 g gInv x k j l * christoffel3 g gInv x l i k)

/-- Scalar curvature `R = ∑_{i,j} g^{ij} R_{ij}`. -/
noncomputable def scalarCurv3 (g gInv : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (x : Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, gInv x i j * ricci3 g gInv x i j

/-! ## §2. General conformal 3-metric `g_{ij} = φ⁴ δ_{ij}` curvature theorem -/

/-- Conformally flat 3-metric `φ(x)⁴ δ_{ij}`. -/
noncomputable def conf3 (φ : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (φ x ^ 4) • (1 : Matrix (Fin 3) (Fin 3) ℝ)

/-- Inverse conformally flat 3-metric `φ(x)⁻⁴ δ^{ij}`. -/
noncomputable def conf3Inv (φ : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ((φ x ^ 4)⁻¹) • (1 : Matrix (Fin 3) (Fin 3) ℝ)

lemma conf3_mul_inv {φ : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ} (hφ : φ x ≠ 0) :
    conf3 φ x * conf3Inv φ x = 1 := by
  have h4 : φ x ^ 4 ≠ 0 := pow_ne_zero 4 hφ
  simp [conf3, conf3Inv, h4]

private lemma partial3_conf3 {φ : (Fin 3 → ℝ) → ℝ} {dφ : (Fin 3 → ℝ) → Fin 3 → ℝ}
    {y : Fin 3 → ℝ} (h1 : ∀ a : Fin 3, HasDerivAt (fun s => φ (update3 y a s)) (dφ y a) (y a))
    (a i j : Fin 3) :
    partial3 (conf3 φ) a y i j = if i = j then 4 * φ y ^ 3 * dφ y a else 0 := by
  unfold partial3 conf3
  by_cases hij : i = j
  · subst hij
    have hpow : HasDerivAt (fun s => φ (update3 y a s) ^ 4)
        (4 * φ (update3 y a (y a)) ^ 3 * dφ y a) (y a) := by
      have h := (h1 a).fun_pow 4
      refine h.congr_deriv ?_
      ring
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, ite_true]
    simpa [update3_eq_self] using hpow.deriv
  · simp [Matrix.smul_apply, Matrix.one_apply_ne hij, hij]

private lemma christoffel3_conf3 {φ : (Fin 3 → ℝ) → ℝ} {dφ : (Fin 3 → ℝ) → Fin 3 → ℝ}
    {y : Fin 3 → ℝ} (hφ : φ y ≠ 0)
    (h1 : ∀ a : Fin 3, HasDerivAt (fun s => φ (update3 y a s)) (dφ y a) (y a))
    (k i j : Fin 3) :
    christoffel3 (conf3 φ) (conf3Inv φ) y k i j =
      (2 / φ y) * ((if j = k then dφ y i else 0) + (if i = k then dφ y j else 0) -
        (if i = j then dφ y k else 0)) := by
  unfold christoffel3
  have hsum : (∑ l : Fin 3, conf3Inv φ y k l *
      (partial3 (conf3 φ) i y j l + partial3 (conf3 φ) j y i l - partial3 (conf3 φ) l y i j))
      = (φ y ^ 4)⁻¹ * (4 * φ y ^ 3 *
        ((if j = k then dφ y i else 0) + (if i = k then dφ y j else 0) -
          (if i = j then dφ y k else 0))) := by
    have hterm : ∀ l : Fin 3, conf3Inv φ y k l *
        (partial3 (conf3 φ) i y j l + partial3 (conf3 φ) j y i l - partial3 (conf3 φ) l y i j) =
        if l = k then (φ y ^ 4)⁻¹ * (4 * φ y ^ 3 *
          ((if j = k then dφ y i else 0) + (if i = k then dφ y j else 0) -
            (if i = j then dφ y k else 0))) else 0 := by
      intro l
      rw [partial3_conf3 h1 i j l, partial3_conf3 h1 j i l, partial3_conf3 h1 l i j]
      by_cases hlk : l = k
      · subst hlk
        simp only [conf3Inv, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, ite_true]
        by_cases hjl : j = l <;> by_cases hil : i = l <;> by_cases hij : i = j <;>
          simp [hjl, hil, hij, eq_comm]
      · have hkl : k ≠ l := Ne.symm hlk
        simp [conf3Inv, Matrix.smul_apply, Matrix.one_apply_ne hkl, hlk]
    simp_rw [hterm]
    simp [Finset.sum_ite_eq']
  rw [hsum]
  field_simp [hφ]
  ring

private lemma partialS3_christoffel3_conf3 {φ : (Fin 3 → ℝ) → ℝ}
    {dφ : (Fin 3 → ℝ) → Fin 3 → ℝ} {ddφ : (Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ}
    {U : Set (Fin 3 → ℝ)} (hU : IsOpen U) {x : Fin 3 → ℝ} (hx : x ∈ U)
    (hφ : ∀ y ∈ U, φ y ≠ 0)
    (h1 : ∀ y ∈ U, ∀ a : Fin 3, HasDerivAt (fun s => φ (update3 y a s)) (dφ y a) (y a))
    (h2 : ∀ y ∈ U, ∀ a b : Fin 3, HasDerivAt (fun s => dφ (update3 y a s) b) (ddφ y a b) (y a))
    (m k i j : Fin 3) :
    partialS3 (fun y => christoffel3 (conf3 φ) (conf3Inv φ) y k i j) m x =
      (2 / φ x) * ((if j = k then ddφ x m i else 0) + (if i = k then ddφ x m j else 0) -
        (if i = j then ddφ x m k else 0)) -
      (2 * dφ x m / φ x ^ 2) * ((if j = k then dφ x i else 0) + (if i = k then dφ x j else 0) -
        (if i = j then dφ x k else 0)) := by
  unfold partialS3
  have hev : (fun s => christoffel3 (conf3 φ) (conf3Inv φ) (update3 x m s) k i j) =ᶠ[𝓝 (x m)]
      (fun s => (2 / φ (update3 x m s)) * ((if j = k then dφ (update3 x m s) i else 0) +
        (if i = k then dφ (update3 x m s) j else 0) -
        (if i = j then dφ (update3 x m s) k else 0))) := by
    have hmem : ∀ᶠ s in 𝓝 (x m), update3 x m s ∈ U :=
      (continuous_update3 x m).continuousAt.preimage_mem_nhds
        (hU.mem_nhds (by simpa [update3_eq_self] using hx))
    filter_upwards [hmem] with s hs
    exact christoffel3_conf3 (hφ _ hs) (h1 _ hs) k i j
  rw [Filter.EventuallyEq.deriv_eq hev]
  have hf1 : HasDerivAt (fun s => 2 / φ (update3 x m s)) (-(2 * dφ x m / φ x ^ 2)) (x m) := by
    have h := (hasDerivAt_const (x m) (2 : ℝ)).fun_div (h1 x hx m)
      (by simpa [update3_eq_self] using hφ x hx)
    refine h.congr_deriv ?_
    simp [update3_eq_self]
    ring
  have hA : HasDerivAt (fun s => if j = k then dφ (update3 x m s) i else 0)
      (if j = k then ddφ x m i else 0) (x m) := by
    by_cases hb : j = k
    · simpa [hb] using h2 x hx m i
    · simpa [hb] using hasDerivAt_const (x m) (0 : ℝ)
  have hB : HasDerivAt (fun s => if i = k then dφ (update3 x m s) j else 0)
      (if i = k then ddφ x m j else 0) (x m) := by
    by_cases hb : i = k
    · simpa [hb] using h2 x hx m j
    · simpa [hb] using hasDerivAt_const (x m) (0 : ℝ)
  have hC : HasDerivAt (fun s => if i = j then dφ (update3 x m s) k else 0)
      (if i = j then ddφ x m k else 0) (x m) := by
    by_cases hb : i = j
    · simpa [hb] using h2 x hx m k
    · simpa [hb] using hasDerivAt_const (x m) (0 : ℝ)
  have hprod := hf1.fun_mul ((hA.fun_add hB).fun_sub hC)
  refine (hprod.congr_deriv ?_).deriv
  simp only [update3_eq_self]
  ring

theorem ricci3_conf3 {φ : (Fin 3 → ℝ) → ℝ}
    {dφ : (Fin 3 → ℝ) → Fin 3 → ℝ} {ddφ : (Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ}
    {U : Set (Fin 3 → ℝ)} (hU : IsOpen U) {x : Fin 3 → ℝ} (hx : x ∈ U)
    (hφ : ∀ y ∈ U, φ y ≠ 0)
    (h1 : ∀ y ∈ U, ∀ a : Fin 3, HasDerivAt (fun s => φ (update3 y a s)) (dφ y a) (y a))
    (h2 : ∀ y ∈ U, ∀ a b : Fin 3, HasDerivAt (fun s => dφ (update3 y a s) b) (ddφ y a b) (y a))
    (hsym : ∀ a b : Fin 3, ddφ x a b = ddφ x b a) (i j : Fin 3) :
    ricci3 (conf3 φ) (conf3Inv φ) x i j =
      -2 * ddφ x i j / φ x + 6 * dφ x i * dφ x j / φ x ^ 2 -
      (if i = j then
        2 * (ddφ x 0 0 + ddφ x 1 1 + ddφ x 2 2) / φ x +
        2 * (dφ x 0 ^ 2 + dφ x 1 ^ 2 + dφ x 2 ^ 2) / φ x ^ 2
      else 0) := by
  have hφx : φ x ≠ 0 := hφ x hx
  have h10 : ddφ x 1 0 = ddφ x 0 1 := hsym 1 0
  have h20 : ddφ x 2 0 = ddφ x 0 2 := hsym 2 0
  have h21 : ddφ x 2 1 = ddφ x 1 2 := hsym 2 1
  unfold ricci3
  simp_rw [partialS3_christoffel3_conf3 hU hx hφ h1 h2, christoffel3_conf3 hφx (h1 x hx)]
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_three, h10, h20, h21] <;> field_simp [hφx] <;> ring

theorem scalarCurv3_conf3 {φ : (Fin 3 → ℝ) → ℝ}
    {dφ : (Fin 3 → ℝ) → Fin 3 → ℝ} {ddφ : (Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ}
    {U : Set (Fin 3 → ℝ)} (hU : IsOpen U) {x : Fin 3 → ℝ} (hx : x ∈ U)
    (hφ : ∀ y ∈ U, φ y ≠ 0)
    (h1 : ∀ y ∈ U, ∀ a : Fin 3, HasDerivAt (fun s => φ (update3 y a s)) (dφ y a) (y a))
    (h2 : ∀ y ∈ U, ∀ a b : Fin 3, HasDerivAt (fun s => dφ (update3 y a s) b) (ddφ y a b) (y a))
    (hsym : ∀ a b : Fin 3, ddφ x a b = ddφ x b a) :
    scalarCurv3 (conf3 φ) (conf3Inv φ) x =
      -8 * (ddφ x 0 0 + ddφ x 1 1 + ddφ x 2 2) / φ x ^ 5 := by
  have hφx : φ x ≠ 0 := hφ x hx
  unfold scalarCurv3
  simp_rw [ricci3_conf3 hU hx hφ h1 h2 hsym]
  simp only [conf3Inv, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  rw [Fin.sum_univ_three]
  simp
  field_simp [hφx]
  ring

/-! ## §3. Warped spherical 3-metric `dℓ² = A(ρ) (dρ² + ρ² dθ² + ρ² sin²θ dφ²)` -/

/-- Warped spherical 3-metric `diag(A(ρ), A(ρ) ρ², A(ρ) ρ² sin² θ)` in coordinates `(ρ, θ, φ)`. -/
noncomputable def gSpherical3 (A : ℝ → ℝ) (u : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![A (u 0), A (u 0) * u 0 ^ 2, A (u 0) * u 0 ^ 2 * Real.sin (u 1) ^ 2]

/-- Inverse warped spherical 3-metric. -/
noncomputable def gSpherical3Inv (A : ℝ → ℝ) (u : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![(A (u 0))⁻¹, (A (u 0) * u 0 ^ 2)⁻¹,
    (A (u 0) * u 0 ^ 2 * Real.sin (u 1) ^ 2)⁻¹]

lemma gSpherical3_mul_inv {A : ℝ → ℝ} {u : Fin 3 → ℝ}
    (hA : A (u 0) ≠ 0) (hr : u 0 ≠ 0) (hs : Real.sin (u 1) ≠ 0) :
    gSpherical3 A u * gSpherical3Inv A u = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gSpherical3, gSpherical3Inv, Matrix.mul_apply, Fin.sum_univ_three] <;>
    try (field_simp [hA, hr, hs])

private lemma fin3_eq_cases (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  fin_cases x <;> simp

private lemma partial3_gSpherical3 {A A' : ℝ → ℝ} {u : Fin 3 → ℝ}
    (hA : HasDerivAt A (A' (u 0)) (u 0)) (a i j : Fin 3) :
    partial3 (gSpherical3 A) a u i j =
      if i = j then
        match a, i with
        | 0, 0 => A' (u 0)
        | 0, 1 => A' (u 0) * u 0 ^ 2 + A (u 0) * (2 * u 0)
        | 0, 2 => (A' (u 0) * u 0 ^ 2 + A (u 0) * (2 * u 0)) * Real.sin (u 1) ^ 2
        | 1, 2 => A (u 0) * u 0 ^ 2 * (2 * Real.sin (u 1) * Real.cos (u 1))
        | _, _ => 0
      else 0 := by
  unfold partial3 gSpherical3
  by_cases hij : i = j
  · subst hij
    rcases fin3_eq_cases a with rfl | rfl | rfl <;> rcases fin3_eq_cases i with rfl | rfl | rfl
    · have hfun : (fun s => Matrix.diagonal ![A (update3 u 0 s 0), A (update3 u 0 s 0) * update3 u 0 s 0 ^ 2,
          A (update3 u 0 s 0) * update3 u 0 s 0 ^ 2 * Real.sin (update3 u 0 s 1) ^ 2] 0 0) = A := by
        ext s; simp
      rw [hfun]; exact hA.deriv
    · have hfun : (fun s => Matrix.diagonal ![A (update3 u 0 s 0), A (update3 u 0 s 0) * update3 u 0 s 0 ^ 2,
          A (update3 u 0 s 0) * update3 u 0 s 0 ^ 2 * Real.sin (update3 u 0 s 1) ^ 2] 1 1) =
          fun s => A s * s ^ 2 := by
        ext s; simp
      rw [hfun]
      have hsq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * u 0) (u 0) := by
        simpa using hasDerivAt_pow 2 (u 0)
      exact (hA.fun_mul hsq).deriv
    · have hfun : (fun s => Matrix.diagonal ![A (update3 u 0 s 0), A (update3 u 0 s 0) * update3 u 0 s 0 ^ 2,
          A (update3 u 0 s 0) * update3 u 0 s 0 ^ 2 * Real.sin (update3 u 0 s 1) ^ 2] 2 2) =
          fun s => A s * s ^ 2 * Real.sin (u 1) ^ 2 := by
        ext s; simp [update3]
      rw [hfun]
      have hsq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * u 0) (u 0) := by
        simpa using hasDerivAt_pow 2 (u 0)
      exact ((hA.fun_mul hsq).mul_const (Real.sin (u 1) ^ 2)).deriv
    · simp [Matrix.diagonal_apply_eq]
    · simp [Matrix.diagonal_apply_eq]
    · have hfun : (fun s => Matrix.diagonal ![A (update3 u 1 s 0), A (update3 u 1 s 0) * update3 u 1 s 0 ^ 2,
          A (update3 u 1 s 0) * update3 u 1 s 0 ^ 2 * Real.sin (update3 u 1 s 1) ^ 2] 2 2) =
          fun s => A (u 0) * u 0 ^ 2 * Real.sin s ^ 2 := by
        ext s; simp [update3]
      rw [hfun]
      have hsin : HasDerivAt (fun s : ℝ => Real.sin s ^ 2)
          (2 * Real.sin (u 1) * Real.cos (u 1)) (u 1) := by
        have h := (Real.hasDerivAt_sin (u 1)).fun_pow 2
        refine h.congr_deriv ?_; ring
      exact (hsin.const_mul (A (u 0) * u 0 ^ 2)).deriv
    · simp [Matrix.diagonal_apply_eq]
    · simp [Matrix.diagonal_apply_eq]
    · simp [Matrix.diagonal_apply_eq]
  · rcases fin3_eq_cases i with rfl | rfl | rfl <;> rcases fin3_eq_cases j with rfl | rfl | rfl <;>
      first | exact absurd rfl hij | simp [hij]

private lemma christoffel3_gSpherical3 {A A' : ℝ → ℝ} {u : Fin 3 → ℝ}
    (hA0 : A (u 0) ≠ 0) (hr : u 0 ≠ 0) (hs : Real.sin (u 1) ≠ 0)
    (hA : HasDerivAt A (A' (u 0)) (u 0)) (k i j : Fin 3) :
    christoffel3 (gSpherical3 A) (gSpherical3Inv A) u k i j =
      match k, i, j with
      | 0, 0, 0 => A' (u 0) / (2 * A (u 0))
      | 0, 1, 1 => -(u 0 ^ 2 * A' (u 0) / (2 * A (u 0)) + u 0)
      | 0, 2, 2 => -(u 0 ^ 2 * A' (u 0) / (2 * A (u 0)) + u 0) * Real.sin (u 1) ^ 2
      | 1, 0, 1 => A' (u 0) / (2 * A (u 0)) + 1 / u 0
      | 1, 1, 0 => A' (u 0) / (2 * A (u 0)) + 1 / u 0
      | 1, 2, 2 => -Real.sin (u 1) * Real.cos (u 1)
      | 2, 0, 2 => A' (u 0) / (2 * A (u 0)) + 1 / u 0
      | 2, 2, 0 => A' (u 0) / (2 * A (u 0)) + 1 / u 0
      | 2, 1, 2 => Real.cos (u 1) / Real.sin (u 1)
      | 2, 2, 1 => Real.cos (u 1) / Real.sin (u 1)
      | _, _, _ => 0 := by
  unfold christoffel3
  rw [Fin.sum_univ_three]
  rcases fin3_eq_cases k with rfl | rfl | rfl <;>
    rcases fin3_eq_cases i with rfl | rfl | rfl <;>
    rcases fin3_eq_cases j with rfl | rfl | rfl <;>
    (simp [gSpherical3Inv, partial3_gSpherical3 hA]; try field_simp [hA0, hr, hs]; try norm_num)

private lemma partialS3_gSpherical3_0 {A A' A'' : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I)
    {u : Fin 3 → ℝ} (hu0 : u 0 ∈ I) (hpos : ∀ r ∈ I, 0 < r) (hApos : ∀ r ∈ I, A r ≠ 0)
    (hs : Real.sin (u 1) ≠ 0) (h1 : ∀ r ∈ I, HasDerivAt A (A' r) r)
    (h2 : HasDerivAt A' (A'' (u 0)) (u 0)) (k i j : Fin 3) :
    partialS3 (fun y => christoffel3 (gSpherical3 A) (gSpherical3Inv A) y k i j) 0 u =
      match k, i, j with
      | 0, 0, 0 => (A'' (u 0) * A (u 0) - A' (u 0) ^ 2) / (2 * A (u 0) ^ 2)
      | 0, 1, 1 => -(2 * u 0 * A' (u 0) / (2 * A (u 0)) +
          u 0 ^ 2 * (A'' (u 0) * A (u 0) - A' (u 0) ^ 2) / (2 * A (u 0) ^ 2) + 1)
      | 0, 2, 2 => -(2 * u 0 * A' (u 0) / (2 * A (u 0)) +
          u 0 ^ 2 * (A'' (u 0) * A (u 0) - A' (u 0) ^ 2) / (2 * A (u 0) ^ 2) + 1) * Real.sin (u 1) ^ 2
      | 1, 0, 1 => (A'' (u 0) * A (u 0) - A' (u 0) ^ 2) / (2 * A (u 0) ^ 2) - 1 / u 0 ^ 2
      | 1, 1, 0 => (A'' (u 0) * A (u 0) - A' (u 0) ^ 2) / (2 * A (u 0) ^ 2) - 1 / u 0 ^ 2
      | 2, 0, 2 => (A'' (u 0) * A (u 0) - A' (u 0) ^ 2) / (2 * A (u 0) ^ 2) - 1 / u 0 ^ 2
      | 2, 2, 0 => (A'' (u 0) * A (u 0) - A' (u 0) ^ 2) / (2 * A (u 0) ^ 2) - 1 / u 0 ^ 2
      | _, _, _ => 0 := by
  have hr : u 0 ≠ 0 := (hpos (u 0) hu0).ne'
  have hA0 : A (u 0) ≠ 0 := hApos (u 0) hu0
  have hev0 : (fun s => christoffel3 (gSpherical3 A) (gSpherical3Inv A) (update3 u 0 s) k i j) =ᶠ[𝓝 (u 0)]
      (fun s => match k.val, i.val, j.val with
        | 0, 0, 0 => A' s / (2 * A s)
        | 0, 1, 1 => -(s ^ 2 * A' s / (2 * A s) + s)
        | 0, 2, 2 => -(s ^ 2 * A' s / (2 * A s) + s) * Real.sin (u 1) ^ 2
        | 1, 0, 1 => A' s / (2 * A s) + 1 / s
        | 1, 1, 0 => A' s / (2 * A s) + 1 / s
        | 1, 2, 2 => -Real.sin (u 1) * Real.cos (u 1)
        | 2, 0, 2 => A' s / (2 * A s) + 1 / s
        | 2, 2, 0 => A' s / (2 * A s) + 1 / s
        | 2, 1, 2 => Real.cos (u 1) / Real.sin (u 1)
        | 2, 2, 1 => Real.cos (u 1) / Real.sin (u 1)
        | _, _, _ => 0) := by
    filter_upwards [hI.mem_nhds hu0] with s hsI
    have hu00 : update3 u 0 s 0 = s := rfl
    have hu01 : update3 u 0 s 1 = u 1 := rfl
    rw [christoffel3_gSpherical3 (by simpa [hu00] using hApos s hsI)
      (by simpa [hu00] using (hpos s hsI).ne') (by simpa [hu01] using hs)
      (by simpa [hu00] using h1 s hsI) k i j]
    rcases fin3_eq_cases k with rfl | rfl | rfl <;>
      rcases fin3_eq_cases i with rfl | rfl | rfl <;>
      rcases fin3_eq_cases j with rfl | rfl | rfl <;>
      simp
  have hD_ratio : HasDerivAt (fun s => A' s / (2 * A s))
      ((A'' (u 0) * A (u 0) - A' (u 0) ^ 2) / (2 * A (u 0) ^ 2)) (u 0) := by
    have h := h2.fun_div ((h1 (u 0) hu0).const_mul 2) (by positivity [hA0] : 2 * A (u 0) ≠ 0)
    refine h.congr_deriv ?_; field_simp [hA0]
  have hD_invr : HasDerivAt (fun s => 1 / s) (-1 / u 0 ^ 2) (u 0) :=
    ((hasDerivAt_const (u 0) (1 : ℝ)).fun_div (hasDerivAt_id' (u 0)) hr).congr_deriv (by ring)
  have hD_add : HasDerivAt (fun s => A' s / (2 * A s) + 1 / s)
      ((A'' (u 0) * A (u 0) - A' (u 0) ^ 2) / (2 * A (u 0) ^ 2) - 1 / u 0 ^ 2) (u 0) :=
    (hD_ratio.fun_add hD_invr).congr_deriv (by ring)
  have hD_quad : HasDerivAt (fun s => -(s ^ 2 * A' s / (2 * A s) + s))
      (-(2 * u 0 * A' (u 0) / (2 * A (u 0)) +
        u 0 ^ 2 * (A'' (u 0) * A (u 0) - A' (u 0) ^ 2) / (2 * A (u 0) ^ 2) + 1)) (u 0) := by
    have hsq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * u 0) (u 0) := by
      simpa using hasDerivAt_pow 2 (u 0)
    have hneg := ((hsq.fun_mul hD_ratio).fun_add (hasDerivAt_id' (u 0))).fun_neg
    have hfun : (fun s => -(s ^ 2 * (A' s / (2 * A s)) + s)) =
        fun s => -(s ^ 2 * A' s / (2 * A s) + s) := by ext s; ring
    rw [← hfun]
    refine hneg.congr_deriv ?_; field_simp [hA0]
  unfold partialS3
  rw [Filter.EventuallyEq.deriv_eq hev0]
  rcases fin3_eq_cases k with rfl | rfl | rfl <;>
    rcases fin3_eq_cases i with rfl | rfl | rfl <;>
    rcases fin3_eq_cases j with rfl | rfl | rfl <;>
    dsimp <;>
    first
    | exact hD_ratio.deriv
    | exact hD_quad.deriv
    | exact (hD_quad.mul_const _).deriv
    | exact hD_add.deriv
    | exact deriv_const _ _

private lemma partialS3_gSpherical3_1 {A A' : ℝ → ℝ} {u : Fin 3 → ℝ}
    (hA0 : A (u 0) ≠ 0) (hr : u 0 ≠ 0) (hs : Real.sin (u 1) ≠ 0)
    (h1 : HasDerivAt A (A' (u 0)) (u 0)) (k i j : Fin 3) :
    partialS3 (fun y => christoffel3 (gSpherical3 A) (gSpherical3Inv A) y k i j) 1 u =
      match k, i, j with
      | 0, 2, 2 => -(u 0 ^ 2 * A' (u 0) / (2 * A (u 0)) + u 0) * (2 * Real.sin (u 1) * Real.cos (u 1))
      | 1, 2, 2 => -(Real.cos (u 1) ^ 2 - Real.sin (u 1) ^ 2)
      | 2, 1, 2 => -1 / Real.sin (u 1) ^ 2
      | 2, 2, 1 => -1 / Real.sin (u 1) ^ 2
      | _, _, _ => 0 := by
  have hev1 : (fun s => christoffel3 (gSpherical3 A) (gSpherical3Inv A) (update3 u 1 s) k i j) =ᶠ[𝓝 (u 1)]
      (fun s => match k.val, i.val, j.val with
        | 0, 0, 0 => A' (u 0) / (2 * A (u 0))
        | 0, 1, 1 => -(u 0 ^ 2 * A' (u 0) / (2 * A (u 0)) + u 0)
        | 0, 2, 2 => -(u 0 ^ 2 * A' (u 0) / (2 * A (u 0)) + u 0) * Real.sin s ^ 2
        | 1, 0, 1 => A' (u 0) / (2 * A (u 0)) + 1 / u 0
        | 1, 1, 0 => A' (u 0) / (2 * A (u 0)) + 1 / u 0
        | 1, 2, 2 => -Real.sin s * Real.cos s
        | 2, 0, 2 => A' (u 0) / (2 * A (u 0)) + 1 / u 0
        | 2, 2, 0 => A' (u 0) / (2 * A (u 0)) + 1 / u 0
        | 2, 1, 2 => Real.cos s / Real.sin s
        | 2, 2, 1 => Real.cos s / Real.sin s
        | _, _, _ => 0) := by
    filter_upwards [Real.continuous_sin.continuousAt.eventually_ne hs] with s hss
    have hu10 : update3 u 1 s 0 = u 0 := rfl
    have hu11 : update3 u 1 s 1 = s := rfl
    rw [christoffel3_gSpherical3 (by simpa [hu10] using hA0) (by simpa [hu10] using hr)
      (by simpa [hu11] using hss) (by simpa [hu10] using h1) k i j]
    rcases fin3_eq_cases k with rfl | rfl | rfl <;>
      rcases fin3_eq_cases i with rfl | rfl | rfl <;>
      rcases fin3_eq_cases j with rfl | rfl | rfl <;>
      simp
  have hD_sin2 : HasDerivAt (fun s : ℝ => Real.sin s ^ 2)
      (2 * Real.sin (u 1) * Real.cos (u 1)) (u 1) := by
    have h := (Real.hasDerivAt_sin (u 1)).fun_pow 2
    refine h.congr_deriv ?_; ring
  have hD_sc : HasDerivAt (fun s : ℝ => -Real.sin s * Real.cos s)
      (-(Real.cos (u 1) ^ 2 - Real.sin (u 1) ^ 2)) (u 1) := by
    have h := ((Real.hasDerivAt_sin (u 1)).fun_neg).fun_mul (Real.hasDerivAt_cos (u 1))
    refine h.congr_deriv ?_; ring
  have hD_cot : HasDerivAt (fun s : ℝ => Real.cos s / Real.sin s)
      (-1 / Real.sin (u 1) ^ 2) (u 1) := by
    have h := (Real.hasDerivAt_cos (u 1)).fun_div (Real.hasDerivAt_sin (u 1)) hs
    refine h.congr_deriv ?_
    have hsc : Real.sin (u 1) ^ 2 + Real.cos (u 1) ^ 2 = 1 := Real.sin_sq_add_cos_sq (u 1)
    field_simp [hs]; linarith [hsc]
  unfold partialS3
  rw [Filter.EventuallyEq.deriv_eq hev1]
  rcases fin3_eq_cases k with rfl | rfl | rfl <;>
    rcases fin3_eq_cases i with rfl | rfl | rfl <;>
    rcases fin3_eq_cases j with rfl | rfl | rfl <;>
    dsimp <;>
    first
    | exact (hD_sin2.const_mul _).deriv
    | exact hD_sc.deriv
    | exact hD_cot.deriv
    | exact deriv_const _ _

private lemma partialS3_gSpherical3_2 {A A' : ℝ → ℝ} {u : Fin 3 → ℝ}
    (hA0 : A (u 0) ≠ 0) (hr : u 0 ≠ 0) (hs : Real.sin (u 1) ≠ 0)
    (h1 : HasDerivAt A (A' (u 0)) (u 0)) (k i j : Fin 3) :
    partialS3 (fun y => christoffel3 (gSpherical3 A) (gSpherical3Inv A) y k i j) 2 u = 0 := by
  have hconst : (fun s => christoffel3 (gSpherical3 A) (gSpherical3Inv A) (update3 u 2 s) k i j) =
      fun _ => christoffel3 (gSpherical3 A) (gSpherical3Inv A) u k i j := by
    ext s
    have hu20 : update3 u 2 s 0 = u 0 := rfl
    have hu21 : update3 u 2 s 1 = u 1 := rfl
    rw [christoffel3_gSpherical3 (by simpa [hu20] using hA0) (by simpa [hu20] using hr)
      (by simpa [hu21] using hs) (by simpa [hu20] using h1) k i j,
      christoffel3_gSpherical3 hA0 hr hs h1 k i j]
    simp
  unfold partialS3
  rw [hconst, deriv_const]

theorem scalarCurv3_gSpherical3 {A A' A'' : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I)
    {u : Fin 3 → ℝ} (hu0 : u 0 ∈ I) (hpos : ∀ r ∈ I, 0 < r) (hApos : ∀ r ∈ I, A r ≠ 0)
    (hs : Real.sin (u 1) ≠ 0)
    (h1 : ∀ r ∈ I, HasDerivAt A (A' r) r)
    (h2 : HasDerivAt A' (A'' (u 0)) (u 0)) :
    scalarCurv3 (gSpherical3 A) (gSpherical3Inv A) u =
      (-4 * u 0 * A (u 0) * A'' (u 0) - 8 * A (u 0) * A' (u 0) + 3 * u 0 * A' (u 0) ^ 2) /
        (2 * u 0 * A (u 0) ^ 3) := by
  have hr : u 0 ≠ 0 := (hpos (u 0) hu0).ne'
  have hA0 : A (u 0) ≠ 0 := hApos (u 0) hu0
  have h0 := partialS3_gSpherical3_0 hI hu0 hpos hApos hs h1 h2
  have hp1 := partialS3_gSpherical3_1 hA0 hr hs (h1 (u 0) hu0)
  have hp2 := partialS3_gSpherical3_2 hA0 hr hs (h1 (u 0) hu0)
  unfold scalarCurv3 ricci3
  simp only [Fin.sum_univ_three, gSpherical3Inv, Matrix.diagonal_apply, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
    Matrix.vecTail, Fin.reduceEq, ite_true, ite_false]
  simp_rw [h0, hp1, hp2, christoffel3_gSpherical3 hA0 hr hs (h1 (u 0) hu0)]
  dsimp
  have hsc : Real.sin (u 1) ^ 2 + Real.cos (u 1) ^ 2 = 1 := Real.sin_sq_add_cos_sq (u 1)
  have hcos2 : Real.cos (u 1) ^ 2 = 1 - Real.sin (u 1) ^ 2 := by linarith
  field_simp [hA0, hr, hs]
  rw [hcos2]
  ring

/-! ## §4. 4D static spacetime geometry (`partial4`, `christoffel4`, `ricci4`, `einstein4`) -/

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

lemma continuous_update4 (X : Fin 4 → ℝ) (a : Fin 4) : Continuous (fun s => update4 X a s) := by
  refine continuous_pi fun j => ?_
  by_cases h : j = a
  · simp only [update4, h, ite_true]; exact continuous_id
  · simp only [update4, h, ite_false]; exact continuous_const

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

/-- Coordinate partial derivative `∂_a (g_{μν})` at `X : Fin 4 → ℝ`. -/
noncomputable def partial4 (g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (a : Fin 4) (X : Fin 4 → ℝ) (μ ν : Fin 4) : ℝ :=
  deriv (fun s => g (update4 X a s) μ ν) (X a)

/-- Coordinate partial derivative `∂_a f` of a scalar field `f : (Fin 4 → ℝ) → ℝ`. -/
noncomputable def partialS4 (f : (Fin 4 → ℝ) → ℝ) (a : Fin 4) (X : Fin 4 → ℝ) : ℝ :=
  deriv (fun s => f (update4 X a s)) (X a)

/-- 4D Christoffel symbols `Γ^κ_{μν}`. -/
noncomputable def christoffel4 (g gInv : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (X : Fin 4 → ℝ) (κ μ ν : Fin 4) : ℝ :=
  (1 / 2) * ∑ lam : Fin 4, gInv X κ lam *
    (partial4 g μ X ν lam + partial4 g ν X μ lam - partial4 g lam X μ ν)

/-- 4D Ricci tensor `R_{μν}`. -/
noncomputable def ricci4 (g gInv : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (X : Fin 4 → ℝ) (μ ν : Fin 4) : ℝ :=
  ∑ κ : Fin 4,
    (partialS4 (fun Y => christoffel4 g gInv Y κ μ ν) κ X -
      partialS4 (fun Y => christoffel4 g gInv Y κ μ κ) ν X) +
  ∑ κ : Fin 4, ∑ lam : Fin 4,
    (christoffel4 g gInv X κ κ lam * christoffel4 g gInv X lam μ ν -
      christoffel4 g gInv X κ ν lam * christoffel4 g gInv X lam μ κ)

/-- 4D scalar curvature `R = g^{μν} R_{μν}`. -/
noncomputable def scalarCurv4 (g gInv : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (X : Fin 4 → ℝ) : ℝ :=
  ∑ μ : Fin 4, ∑ ν : Fin 4, gInv X μ ν * ricci4 g gInv X μ ν

/-- 4D Einstein tensor `G_{μν} = R_{μν} - ½ R g_{μν}`. -/
noncomputable def einstein4 (g gInv : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (X : Fin 4 → ℝ) (μ ν : Fin 4) : ℝ :=
  ricci4 g gInv X μ ν - (1 / 2) * scalarCurv4 g gInv X * g X μ ν

/-- Static 4D isotropic-type metric `diag(-N(x)², ψ(x)⁴, ψ(x)⁴, ψ(x)⁴)`. -/
noncomputable def static4 (Nfn ψfn : (Fin 3 → ℝ) → ℝ) (X : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let x := space4 X
  Matrix.diagonal ![-(Nfn x ^ 2), ψfn x ^ 4, ψfn x ^ 4, ψfn x ^ 4]

/-- Inverse static 4D isotropic-type metric. -/
noncomputable def static4Inv (Nfn ψfn : (Fin 3 → ℝ) → ℝ) (X : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let x := space4 X
  Matrix.diagonal ![-(Nfn x ^ 2)⁻¹, (ψfn x ^ 4)⁻¹, (ψfn x ^ 4)⁻¹, (ψfn x ^ 4)⁻¹]

lemma static4_mul_inv {Nfn ψfn : (Fin 3 → ℝ) → ℝ} {X : Fin 4 → ℝ}
    (hN : Nfn (space4 X) ≠ 0) (hψ : ψfn (space4 X) ≠ 0) :
    static4 Nfn ψfn X * static4Inv Nfn ψfn X = 1 := by
  ext μ ν
  fin_cases μ <;> fin_cases ν <;>
    simp [static4, static4Inv, Matrix.mul_apply, Fin.sum_univ_four, hN, hψ]

private lemma sum_univ_four_zero_succ {M : Type*} [AddCommMonoid M] (f : Fin 4 → M) :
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

private lemma christoffel4_static4 {Nfn ψfn : (Fin 3 → ℝ) → ℝ}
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

private lemma partialS4_christoffel4_zero {Nfn ψfn : (Fin 3 → ℝ) → ℝ}
    {dN dψ : (Fin 3 → ℝ) → Fin 3 → ℝ} {X : Fin 4 → ℝ}
    (hN0 : Nfn (space4 X) ≠ 0) (hψ0 : ψfn (space4 X) ≠ 0)
    (hN : ∀ a : Fin 3, HasDerivAt (fun s => Nfn (update3 (space4 X) a s)) (dN (space4 X) a) ((space4 X) a))
    (hψ : ∀ a : Fin 3, HasDerivAt (fun s => ψfn (update3 (space4 X) a s)) (dψ (space4 X) a) ((space4 X) a))
    (κ μ ν : Fin 4) :
    partialS4 (fun Y => christoffel4 (static4 Nfn ψfn) (static4Inv Nfn ψfn) Y κ μ ν) 0 X = 0 := by
  unfold partialS4
  have hconst : ∀ s : ℝ,
      christoffel4 (static4 Nfn ψfn) (static4Inv Nfn ψfn) (update4 X 0 s) κ μ ν =
      christoffel4 (static4 Nfn ψfn) (static4Inv Nfn ψfn) X κ μ ν := by
    intro s
    rw [christoffel4_static4 hN0 hψ0 hN hψ (space4_update4_zero X s),
      christoffel4_static4 hN0 hψ0 hN hψ rfl]
  simp_rw [hconst, deriv_const]

theorem ricci4_static4 {Nfn ψfn : (Fin 3 → ℝ) → ℝ}
    {dN dψ : (Fin 3 → ℝ) → Fin 3 → ℝ} {ddN ddψ : (Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ}
    {U : Set (Fin 3 → ℝ)} (hU : IsOpen U) {X : Fin 4 → ℝ} (hx : space4 X ∈ U)
    (hNne : ∀ y ∈ U, Nfn y ≠ 0) (hψne : ∀ y ∈ U, ψfn y ≠ 0)
    (hN1 : ∀ y ∈ U, ∀ a : Fin 3, HasDerivAt (fun s => Nfn (update3 y a s)) (dN y a) (y a))
    (hψ1 : ∀ y ∈ U, ∀ a : Fin 3, HasDerivAt (fun s => ψfn (update3 y a s)) (dψ y a) (y a))
    (hN2 : ∀ y ∈ U, ∀ a b : Fin 3, HasDerivAt (fun s => dN (update3 y a s) b) (ddN y a b) (y a))
    (hψ2 : ∀ y ∈ U, ∀ a b : Fin 3, HasDerivAt (fun s => dψ (update3 y a s) b) (ddψ y a b) (y a))
    (hsymN : ∀ a b : Fin 3, ddN (space4 X) a b = ddN (space4 X) b a)
    (hsymψ : ∀ a b : Fin 3, ddψ (space4 X) a b = ddψ (space4 X) b a)
    (μ ν : Fin 4) :
    let x := space4 X
    ricci4 (static4 Nfn ψfn) (static4Inv Nfn ψfn) X μ ν =
      Fin.cases
        (Fin.cases
          ((Nfn x / ψfn x ^ 5) *
            (ψfn x * (ddN x 0 0 + ddN x 1 1 + ddN x 2 2) +
              2 * (dN x 0 * dψ x 0 + dN x 1 * dψ x 1 + dN x 2 * dψ x 2)))
          (fun _ => 0) ν)
        (fun i => Fin.cases 0 (fun j =>
          (-ddN x i j / Nfn x +
            2 * (dN x i * dψ x j + dN x j * dψ x i) / (Nfn x * ψfn x) -
            2 * ddψ x i j / ψfn x +
            6 * dψ x i * dψ x j / ψfn x ^ 2) -
          (if i = j then
            2 * (dN x 0 * dψ x 0 + dN x 1 * dψ x 1 + dN x 2 * dψ x 2) / (Nfn x * ψfn x) +
            2 * (ddψ x 0 0 + ddψ x 1 1 + ddψ x 2 2) / ψfn x +
            2 * (dψ x 0 ^ 2 + dψ x 1 ^ 2 + dψ x 2 ^ 2) / ψfn x ^ 2
          else 0)) ν)
        μ := by
  set x := space4 X with hx_def
  have hNx : Nfn x ≠ 0 := hNne x hx
  have hψx : ψfn x ≠ 0 := hψne x hx
  have hev : ∀ (m : Fin 3), ∀ᶠ s in 𝓝 (X m.succ), update3 x m s ∈ U := by
    intro m
    have hx' : X m.succ = x m := rfl
    rw [hx']
    exact (continuous_update3 x m).continuousAt.preimage_mem_nhds
      (hU.mem_nhds (by simpa [update3_eq_self] using hx))
  have hS_k00 : ∀ m k : Fin 3,
      partialS4 (fun Y => christoffel4 (static4 Nfn ψfn) (static4Inv Nfn ψfn) Y k.succ 0 0) m.succ X =
        (dN x m * dN x k + Nfn x * ddN x m k) / ψfn x ^ 4 -
        4 * Nfn x * dN x k * dψ x m / ψfn x ^ 5 := by
    intro m k
    unfold partialS4
    have hevm : (fun s => christoffel4 (static4 Nfn ψfn) (static4Inv Nfn ψfn) (update4 X m.succ s) k.succ 0 0) =ᶠ[𝓝 (X m.succ)]
        (fun s => Nfn (update3 x m s) * dN (update3 x m s) k / ψfn (update3 x m s) ^ 4) := by
      filter_upwards [hev m] with s hs
      rw [christoffel4_static4 (hNne _ hs) (hψne _ hs) (hN1 _ hs) (hψ1 _ hs)
        (space4_update4_succ X m s)]
      simp
    rw [Filter.EventuallyEq.deriv_eq hevm]
    have hx' : X m.succ = x m := rfl
    rw [hx']
    have hnum := (hN1 x hx m).fun_mul (hN2 x hx m k)
    have hden := (hψ1 x hx m).fun_pow 4
    have hq := hnum.fun_div hden (by simpa [update3_eq_self] using pow_ne_zero 4 hψx)
    refine (hq.congr_deriv ?_).deriv
    simp only [update3_eq_self]
    field_simp [hψx]
    ring
  have hS_00j : ∀ m j : Fin 3,
      partialS4 (fun Y => christoffel4 (static4 Nfn ψfn) (static4Inv Nfn ψfn) Y 0 0 j.succ) m.succ X =
        (Nfn x * ddN x m j - dN x m * dN x j) / Nfn x ^ 2 := by
    intro m j
    unfold partialS4
    have hevm : (fun s => christoffel4 (static4 Nfn ψfn) (static4Inv Nfn ψfn) (update4 X m.succ s) 0 0 j.succ) =ᶠ[𝓝 (X m.succ)]
        (fun s => dN (update3 x m s) j / Nfn (update3 x m s)) := by
      filter_upwards [hev m] with s hs
      rw [christoffel4_static4 (hNne _ hs) (hψne _ hs) (hN1 _ hs) (hψ1 _ hs)
        (space4_update4_succ X m s)]
      simp
    rw [Filter.EventuallyEq.deriv_eq hevm]
    have hx' : X m.succ = x m := rfl
    rw [hx']
    have hq := (hN2 x hx m j).fun_div (hN1 x hx m) (by simpa [update3_eq_self] using hNx)
    refine (hq.congr_deriv ?_).deriv
    simp only [update3_eq_self]
    field_simp [hNx]
  have hS_0i0 : ∀ m i : Fin 3,
      partialS4 (fun Y => christoffel4 (static4 Nfn ψfn) (static4Inv Nfn ψfn) Y 0 i.succ 0) m.succ X =
        (Nfn x * ddN x m i - dN x m * dN x i) / Nfn x ^ 2 := by
    intro m i
    unfold partialS4
    have hevm : (fun s => christoffel4 (static4 Nfn ψfn) (static4Inv Nfn ψfn) (update4 X m.succ s) 0 i.succ 0) =ᶠ[𝓝 (X m.succ)]
        (fun s => dN (update3 x m s) i / Nfn (update3 x m s)) := by
      filter_upwards [hev m] with s hs
      rw [christoffel4_static4 (hNne _ hs) (hψne _ hs) (hN1 _ hs) (hψ1 _ hs)
        (space4_update4_succ X m s)]
      simp
    rw [Filter.EventuallyEq.deriv_eq hevm]
    have hx' : X m.succ = x m := rfl
    rw [hx']
    have hq := (hN2 x hx m i).fun_div (hN1 x hx m) (by simpa [update3_eq_self] using hNx)
    refine (hq.congr_deriv ?_).deriv
    simp only [update3_eq_self]
    field_simp [hNx]
  have hS_kij : ∀ m k i j : Fin 3,
      partialS4 (fun Y => christoffel4 (static4 Nfn ψfn) (static4Inv Nfn ψfn) Y k.succ i.succ j.succ) m.succ X =
        (2 / ψfn x) * ((if j = k then ddψ x m i else 0) + (if i = k then ddψ x m j else 0) -
          (if i = j then ddψ x m k else 0)) -
        (2 * dψ x m / ψfn x ^ 2) * ((if j = k then dψ x i else 0) + (if i = k then dψ x j else 0) -
          (if i = j then dψ x k else 0)) := by
    intro m k i j
    unfold partialS4
    have hevm : (fun s => christoffel4 (static4 Nfn ψfn) (static4Inv Nfn ψfn) (update4 X m.succ s) k.succ i.succ j.succ) =ᶠ[𝓝 (X m.succ)]
        (fun s => (2 / ψfn (update3 x m s)) * ((if j = k then dψ (update3 x m s) i else 0) +
          (if i = k then dψ (update3 x m s) j else 0) -
          (if i = j then dψ (update3 x m s) k else 0))) := by
      filter_upwards [hev m] with s hs
      rw [christoffel4_static4 (hNne _ hs) (hψne _ hs) (hN1 _ hs) (hψ1 _ hs)
        (space4_update4_succ X m s)]
      simp
    rw [Filter.EventuallyEq.deriv_eq hevm]
    have hx' : X m.succ = x m := rfl
    rw [hx']
    have hf1 : HasDerivAt (fun s => 2 / ψfn (update3 x m s)) (-(2 * dψ x m / ψfn x ^ 2)) (x m) := by
      have h := (hasDerivAt_const (x m) (2 : ℝ)).fun_div (hψ1 x hx m)
        (by simpa [update3_eq_self] using hψx)
      refine h.congr_deriv ?_
      simp [update3_eq_self]; ring
    have hA : HasDerivAt (fun s => if j = k then dψ (update3 x m s) i else 0)
        (if j = k then ddψ x m i else 0) (x m) := by
      by_cases hb : j = k
      · simpa [hb] using hψ2 x hx m i
      · simpa [hb] using hasDerivAt_const (x m) (0 : ℝ)
    have hB : HasDerivAt (fun s => if i = k then dψ (update3 x m s) j else 0)
        (if i = k then ddψ x m j else 0) (x m) := by
      by_cases hb : i = k
      · simpa [hb] using hψ2 x hx m j
      · simpa [hb] using hasDerivAt_const (x m) (0 : ℝ)
    have hC : HasDerivAt (fun s => if i = j then dψ (update3 x m s) k else 0)
        (if i = j then ddψ x m k else 0) (x m) := by
      by_cases hb : i = j
      · simpa [hb] using hψ2 x hx m k
      · simpa [hb] using hasDerivAt_const (x m) (0 : ℝ)
    have hprod := hf1.fun_mul ((hA.fun_add hB).fun_sub hC)
    refine (hprod.congr_deriv ?_).deriv
    simp only [update3_eq_self]
    ring
  have hS_000 : ∀ m : Fin 3,
      partialS4 (fun Y => christoffel4 (static4 Nfn ψfn) (static4Inv Nfn ψfn) Y 0 0 0) m.succ X = 0 := by
    intro m
    unfold partialS4
    have hevm : (fun s => christoffel4 (static4 Nfn ψfn) (static4Inv Nfn ψfn) (update4 X m.succ s) 0 0 0) =ᶠ[𝓝 (X m.succ)]
        (fun _ => (0 : ℝ)) := by
      filter_upwards [hev m] with s hs
      rw [christoffel4_static4 (hNne _ hs) (hψne _ hs) (hN1 _ hs) (hψ1 _ hs)
        (space4_update4_succ X m s)]
      simp
    rw [Filter.EventuallyEq.deriv_eq hevm]
    exact deriv_const _ _
  have hS_k0j : ∀ m k j : Fin 3,
      partialS4 (fun Y => christoffel4 (static4 Nfn ψfn) (static4Inv Nfn ψfn) Y k.succ 0 j.succ) m.succ X = 0 := by
    intro m k j
    unfold partialS4
    have hevm : (fun s => christoffel4 (static4 Nfn ψfn) (static4Inv Nfn ψfn) (update4 X m.succ s) k.succ 0 j.succ) =ᶠ[𝓝 (X m.succ)]
        (fun _ => (0 : ℝ)) := by
      filter_upwards [hev m] with s hs
      rw [christoffel4_static4 (hNne _ hs) (hψne _ hs) (hN1 _ hs) (hψ1 _ hs)
        (space4_update4_succ X m s)]
      simp
    rw [Filter.EventuallyEq.deriv_eq hevm]
    exact deriv_const _ _
  have hS_ki0 : ∀ m k i : Fin 3,
      partialS4 (fun Y => christoffel4 (static4 Nfn ψfn) (static4Inv Nfn ψfn) Y k.succ i.succ 0) m.succ X = 0 := by
    intro m k i
    unfold partialS4
    have hevm : (fun s => christoffel4 (static4 Nfn ψfn) (static4Inv Nfn ψfn) (update4 X m.succ s) k.succ i.succ 0) =ᶠ[𝓝 (X m.succ)]
        (fun _ => (0 : ℝ)) := by
      filter_upwards [hev m] with s hs
      rw [christoffel4_static4 (hNne _ hs) (hψne _ hs) (hN1 _ hs) (hψ1 _ hs)
        (space4_update4_succ X m s)]
      simp
    rw [Filter.EventuallyEq.deriv_eq hevm]
    exact deriv_const _ _
  have hS_0ij : ∀ m i j : Fin 3,
      partialS4 (fun Y => christoffel4 (static4 Nfn ψfn) (static4Inv Nfn ψfn) Y 0 i.succ j.succ) m.succ X = 0 := by
    intro m i j
    unfold partialS4
    have hevm : (fun s => christoffel4 (static4 Nfn ψfn) (static4Inv Nfn ψfn) (update4 X m.succ s) 0 i.succ j.succ) =ᶠ[𝓝 (X m.succ)]
        (fun _ => (0 : ℝ)) := by
      filter_upwards [hev m] with s hs
      rw [christoffel4_static4 (hNne _ hs) (hψne _ hs) (hN1 _ hs) (hψ1 _ hs)
        (space4_update4_succ X m s)]
      simp
    rw [Filter.EventuallyEq.deriv_eq hevm]
    exact deriv_const _ _
  unfold ricci4
  simp_rw [sum_univ_four_zero_succ]
  have hG := christoffel4_static4 hNx hψx (hN1 x hx) (hψ1 x hx) (rfl : space4 X = x)
  have hP0 := partialS4_christoffel4_zero (X := X) hNx hψx (hN1 x hx) (hψ1 x hx)
  induction μ using Fin.cases with
  | zero =>
    induction ν using Fin.cases with
    | zero =>
      simp only [hP0, hS_k00, hG, Fin.cases_zero, Fin.cases_succ, sub_zero, zero_add]
      simp [Fin.sum_univ_three]
      field_simp [hNx, hψx]
      ring
    | succ j =>
      simp only [hP0, hS_k0j, hS_000, hG, Fin.cases_zero, Fin.cases_succ]
      simp
  | succ i =>
    induction ν using Fin.cases with
    | zero =>
      simp only [hP0, hS_ki0, hG, Fin.cases_zero, Fin.cases_succ]
      simp
    | succ j =>
      have h10 : ddψ x 1 0 = ddψ x 0 1 := hsymψ 1 0
      have h20 : ddψ x 2 0 = ddψ x 0 2 := hsymψ 2 0
      have h21 : ddψ x 2 1 = ddψ x 1 2 := hsymψ 2 1
      have hN10 : ddN x 1 0 = ddN x 0 1 := hsymN 1 0
      have hN20 : ddN x 2 0 = ddN x 0 2 := hsymN 2 0
      have hN21 : ddN x 2 1 = ddN x 1 2 := hsymN 2 1
      simp only [hP0, hS_kij, hS_0i0, hG, Fin.cases_zero, Fin.cases_succ]
      fin_cases i <;> fin_cases j <;>
        simp [Fin.sum_univ_three, h10, h20, h21, hN10, hN20, hN21] <;> field_simp [hNx, hψx] <;> ring

/-! ## §5. Tower's harmonic share profile `ψ(M/r)`, `N(M/r)`, ADM flux, and Einstein equations -/

/-- Euclidean 3-radius `r(x) = √(x₀² + x₁² + x₂²)`. -/
noncomputable def r3 (x : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)

lemma r3_pos {x : Fin 3 → ℝ} (hx : x ≠ 0) : 0 < r3 x := by
  unfold r3
  refine Real.sqrt_pos.2 ?_
  have hnn : 0 ≤ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by positivity
  refine lt_of_le_of_ne hnn ?_
  intro h0
  apply hx
  ext i
  have hx0 : x 0 = 0 := sq_eq_zero_iff.1 (by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)])
  have hx1 : x 1 = 0 := sq_eq_zero_iff.1 (by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)])
  have hx2 : x 2 = 0 := sq_eq_zero_iff.1 (by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)])
  fin_cases i <;> assumption

lemma r3_sq {x : Fin 3 → ℝ} : r3 x ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  unfold r3; exact Real.sq_sqrt (by positivity)

lemma continuous_r3 : Continuous r3 := by
  unfold r3
  fun_prop

lemma hasDerivAt_r3 {x : Fin 3 → ℝ} (hx : x ≠ 0) (a : Fin 3) :
    HasDerivAt (fun s => r3 (update3 x a s)) (x a / r3 x) (x a) := by
  have hrpos : 0 < r3 x := r3_pos hx
  have hsqpos : 0 < x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
    rw [← r3_sq]; positivity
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

/-- First partial derivative of `x ↦ psi (M / r3 x)`. -/
noncomputable def dpsiShares (M : ℝ) (x : Fin 3 → ℝ) (a : Fin 3) : ℝ :=
  -(M * x a) / (2 * r3 x ^ 3)

/-- Second partial derivative of `x ↦ psi (M / r3 x)`. -/
noncomputable def ddpsiShares (M : ℝ) (x : Fin 3 → ℝ) (a b : Fin 3) : ℝ :=
  (M / 2) * (3 * x a * x b - (if a = b then r3 x ^ 2 else 0)) / r3 x ^ 5

lemma hasDerivAt_psiShares (M : ℝ) {x : Fin 3 → ℝ} (hx : x ≠ 0) (a : Fin 3) :
    HasDerivAt (fun s => psi (M / r3 (update3 x a s))) (dpsiShares M x a) (x a) := by
  have hrpos : 0 < r3 x := r3_pos hx
  have hfun : (fun s => psi (M / r3 (update3 x a s))) = fun s => 1 + (M / r3 (update3 x a s)) / 2 := by
    ext s; rw [psi_form]
  rw [hfun]
  have hdiv := (hasDerivAt_const (x a) M).fun_div (hasDerivAt_r3 hx a)
    (by simpa [update3_eq_self] using hrpos.ne')
  have hadd := (hdiv.div_const 2).const_add 1
  refine hadd.congr_deriv ?_
  simp only [update3_eq_self, dpsiShares]
  field_simp [hrpos.ne']
  ring

lemma hasDerivAt_dpsiShares (M : ℝ) {x : Fin 3 → ℝ} (hx : x ≠ 0) (a b : Fin 3) :
    HasDerivAt (fun s => dpsiShares M (update3 x a s) b) (ddpsiShares M x a b) (x a) := by
  have hrpos : 0 < r3 x := r3_pos hx
  have hr3_der : HasDerivAt (fun s => r3 (update3 x a s) ^ 3)
      (3 * r3 x ^ 2 * (x a / r3 x)) (x a) := by
    have h := (hasDerivAt_r3 hx a).fun_pow 3
    refine h.congr_deriv ?_
    simp [update3_eq_self]
  have hnum : HasDerivAt (fun s => -(M * update3 x a s b))
      (if b = a then -M else 0) (x a) := by
    by_cases hba : b = a
    · subst hba
      have h : (fun s => -(M * update3 x b s b)) = fun s => -(M * s) := by ext s; simp
      rw [h]
      simpa using ((hasDerivAt_id' (x b)).const_mul M).fun_neg
    · have h : (fun s => -(M * update3 x a s b)) = fun _ => -(M * x b) := by
        ext s; simp [update3_of_ne x hba]
      rw [h]
      simpa [hba] using hasDerivAt_const (x a) (-(M * x b))
  have hfun : (fun s => dpsiShares M (update3 x a s) b) =
      fun s => -(M * update3 x a s b) / (2 * r3 (update3 x a s) ^ 3) := rfl
  have hq2 := hnum.fun_div (hr3_der.const_mul 2)
    (by simpa [update3_eq_self] using (by positivity [hrpos] : 2 * r3 x ^ 3 ≠ 0))
  rw [hfun]
  refine hq2.congr_deriv ?_
  unfold ddpsiShares
  by_cases hab : a = b
  · subst hab
    simp only [ite_true, update3_eq_self]
    field_simp [hrpos.ne']
    ring
  · have hba : b ≠ a := Ne.symm hab
    simp only [hab, hba, ite_false, update3_eq_self]
    field_simp [hrpos.ne']
    ring

/-- Tower's 3D conformally flat spatial metric from `TR.psi (M / r3 x)`. -/
noncomputable def gShares3 (M : ℝ) : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ :=
  conf3 (fun x => psi (M / r3 x))

/-- Inverse of `gShares3 M`. -/
noncomputable def gShares3Inv (M : ℝ) : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ :=
  conf3Inv (fun x => psi (M / r3 x))

/-- Tower's 4D static isotropic spacetime metric from `TR.N (M / r3 x)` and `TR.psi (M / r3 x)`. -/
noncomputable def gShares4 (M : ℝ) : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ :=
  static4 (fun x => N (M / r3 x)) (fun x => psi (M / r3 x))

/-- Inverse of `gShares4 M`. -/
noncomputable def gShares4Inv (M : ℝ) : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ :=
  static4Inv (fun x => N (M / r3 x)) (fun x => psi (M / r3 x))

lemma psiShares_pos {M : ℝ} (hM : 0 ≤ M) {x : Fin 3 → ℝ} (hx : x ≠ 0) :
    0 < psi (M / r3 x) := by
  have hr : 0 < r3 x := r3_pos hx
  rw [psi_isotropic]; positivity

lemma NShares_pos {M : ℝ} (hM : 0 ≤ M) {x : Fin 3 → ℝ} (hMr : M < 2 * r3 x) :
    0 < N (M / r3 x) := by
  have hr : 0 < r3 x := by linarith
  have hU : -2 < M / r3 x := by
    have : 0 ≤ M / r3 x := by positivity
    linarith
  rw [N_isotropic M (r3 x) hU]
  have h1 : 0 < 1 - M / (2 * r3 x) := by
    have : M / (2 * r3 x) < 1 := (div_lt_one (by positivity)).2 hMr
    linarith
  have h2 : 0 < 1 + M / (2 * r3 x) := by positivity
  exact div_pos h1 h2

lemma N_eq_two_div_psi_sub_one {U : ℝ} (h1 : -2 < U) : N U = 2 / psi U - 1 := by
  rw [N_form h1, psi_form]
  have h2 : 2 + U ≠ 0 := by linarith
  have h3 : 1 + U / 2 ≠ 0 := by linarith
  field_simp; ring

lemma laplacian_psiShares (M : ℝ) {x : Fin 3 → ℝ} (hx : x ≠ 0) :
    ddpsiShares M x 0 0 + ddpsiShares M x 1 1 + ddpsiShares M x 2 2 = 0 := by
  have hsq : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = r3 x ^ 2 := r3_sq.symm
  have hid : ddpsiShares M x 0 0 + ddpsiShares M x 1 1 + ddpsiShares M x 2 2 =
      (3 * M / 2) * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 - r3 x ^ 2) / r3 x ^ 5 := by
    unfold ddpsiShares
    simp only [ite_true]
    ring
  rw [hid, hsq]
  ring

/-- Radial Laplace ODE and derivative of `TR.psi (M / ρ)` for `ρ > 0`. -/
theorem psi_radial_harmonic (M ρ : ℝ) (hρ : 0 < ρ) :
    HasDerivAt (fun r => psi (M / r)) (-M / (2 * ρ ^ 2)) ρ ∧
    HasDerivAt (fun r => deriv (fun s => psi (M / s)) r) (M / ρ ^ 3) ρ ∧
    M / ρ ^ 3 + (2 / ρ) * (-M / (2 * ρ ^ 2)) = 0 := by
  have h1 : ∀ r > 0, HasDerivAt (fun s => psi (M / s)) (-M / (2 * r ^ 2)) r := by
    intro r hr
    have hfun : (fun s => psi (M / s)) = fun s => 1 + (M / s) / 2 := by ext s; rw [psi_form]
    rw [hfun]
    have h := ((hasDerivAt_const r M).fun_div (hasDerivAt_id' r) hr.ne').div_const 2 |>.const_add 1
    refine h.congr_deriv ?_
    ring
  have h2 : HasDerivAt (fun r => -M / (2 * r ^ 2)) (M / ρ ^ 3) ρ := by
    have h := (hasDerivAt_const ρ (-M)).fun_div ((hasDerivAt_pow 2 ρ).const_mul 2)
      (by positivity : 2 * ρ ^ 2 ≠ 0)
    refine h.congr_deriv ?_
    field_simp [hρ.ne']; ring
  have hev : ∀ᶠ r in 𝓝 ρ, deriv (fun s => psi (M / s)) r = -M / (2 * r ^ 2) := by
    filter_upwards [Ioi_mem_nhds hρ] with r hr
    exact (h1 r hr).deriv
  have h2' : HasDerivAt (fun r => deriv (fun s => psi (M / s)) r) (M / ρ ^ 3) ρ :=
    h2.congr_of_eventuallyEq hev
  refine ⟨h1 ρ hρ, h2', ?_⟩
  field_simp [hρ.ne']; ring

/-- **3D spatial scalar curvature vanishes** for `gShares3 M` on `ℝ³ \ {0}` (Cartesian). -/
theorem scalarCurv3_gShares3 {M : ℝ} (hM : 0 ≤ M) {x : Fin 3 → ℝ} (hx : x ≠ 0) :
    gShares3 M x * gShares3Inv M x = 1 ∧
    scalarCurv3 (gShares3 M) (gShares3Inv M) x = 0 := by
  have hU : IsOpen {y : Fin 3 → ℝ | y ≠ 0} := isOpen_ne
  have hpos : ∀ y ∈ {y : Fin 3 → ℝ | y ≠ 0}, psi (M / r3 y) ≠ 0 :=
    fun y hy => (psiShares_pos hM hy).ne'
  have h1 : ∀ y ∈ {y : Fin 3 → ℝ | y ≠ 0}, ∀ a,
      HasDerivAt (fun s => psi (M / r3 (update3 y a s))) (dpsiShares M y a) (y a) :=
    fun _ hy a => hasDerivAt_psiShares M hy a
  have h2 : ∀ y ∈ {y : Fin 3 → ℝ | y ≠ 0}, ∀ a b,
      HasDerivAt (fun s => dpsiShares M (update3 y a s) b) (ddpsiShares M y a b) (y a) :=
    fun _ hy a b => hasDerivAt_dpsiShares M hy a b
  have hsym : ∀ a b : Fin 3, ddpsiShares M x a b = ddpsiShares M x b a := by
    intro a b; unfold ddpsiShares; simp only [eq_comm]; ring
  refine ⟨conf3_mul_inv (hpos x hx), ?_⟩
  unfold gShares3 gShares3Inv
  rw [scalarCurv3_conf3 hU hx hpos h1 h2 hsym, laplacian_psiShares M hx]
  ring

/-- **3D spatial scalar curvature vanishes** in warped spherical coordinates `dℓ² = ψ⁴ (dρ² + ρ² dΩ²)`. -/
theorem scalarCurv3_gSharesSpherical {M : ℝ} (hM : 0 ≤ M) {ρ θ φ : ℝ} (hρ : 0 < ρ)
    (hθ : Real.sin θ ≠ 0) :
    let u : Fin 3 → ℝ := ![ρ, θ, φ]
    let A : ℝ → ℝ := fun r => psi (M / r) ^ 4
    gSpherical3 A u * gSpherical3Inv A u = 1 ∧
    scalarCurv3 (gSpherical3 A) (gSpherical3Inv A) u = 0 := by
  set u : Fin 3 → ℝ := ![ρ, θ, φ]
  set A : ℝ → ℝ := fun r => psi (M / r) ^ 4
  set A' : ℝ → ℝ := fun r => 4 * psi (M / r) ^ 3 * (-M / (2 * r ^ 2))
  set A'' : ℝ → ℝ := fun r =>
    12 * psi (M / r) ^ 2 * (-M / (2 * r ^ 2)) ^ 2 + 4 * psi (M / r) ^ 3 * (M / r ^ 3)
  have hApos : ∀ r ∈ Set.Ioi (0 : ℝ), A r ≠ 0 := by
    intro r hr
    have hr' : 0 < r := hr
    have hp : 0 < psi (M / r) := by rw [psi_isotropic]; positivity
    exact pow_ne_zero 4 hp.ne'
  have h1 : ∀ r ∈ Set.Ioi (0 : ℝ), HasDerivAt A (A' r) r := by
    intro r hr
    have hp := (psi_radial_harmonic M r hr).1
    exact hp.fun_pow 4
  have h2 : HasDerivAt A' (A'' ρ) ρ := by
    have hp := (psi_radial_harmonic M ρ hρ).1
    have hp' : HasDerivAt (fun r => -M / (2 * r ^ 2)) (M / ρ ^ 3) ρ := by
      have h := (hasDerivAt_const ρ (-M)).fun_div ((hasDerivAt_pow 2 ρ).const_mul 2)
        (by positivity : 2 * ρ ^ 2 ≠ 0)
      refine h.congr_deriv ?_
      field_simp [hρ.ne']; ring
    have h3 := (hp.fun_pow 3).const_mul 4
    have hmul := h3.fun_mul hp'
    refine hmul.congr_deriv ?_
    dsimp [A'']; ring
  have hu0 : u 0 = ρ := rfl
  have hu1 : u 1 = θ := rfl
  refine ⟨gSpherical3_mul_inv (by simpa [hu0] using hApos ρ hρ) (by simpa [hu0] using hρ.ne')
    (by simpa [hu1] using hθ), ?_⟩
  rw [scalarCurv3_gSpherical3 isOpen_Ioi (u := u) (by simpa [hu0] using hρ)
    (fun r hr => hr) hApos (by simpa [hu1] using hθ) h1 (by simpa [hu0] using h2)]
  simp only [hu0]
  have hψne : psi (M / ρ) ≠ 0 := by rw [psi_isotropic]; positivity
  dsimp [A, A', A'']
  field_simp [hρ.ne', hψne]
  ring

/-- **ADM mass flux** of the shares: `-(1 / (2π)) * (4π ρ²) * ψ'(ρ) = M`. -/
theorem adm_flux_shares (M ρ : ℝ) (hρ : 0 < ρ) :
    -(1 / (2 * Real.pi)) * (4 * Real.pi * ρ ^ 2) * deriv (fun r => psi (M / r)) ρ = M := by
  rw [(psi_radial_harmonic M ρ hρ).1.deriv]
  field_simp [Real.pi_ne_zero, hρ.ne']
  ring

/-- First partial derivative of `x ↦ N (M / r3 x)` via `N = 2/ψ - 1`. -/
noncomputable def dNShares (M : ℝ) (x : Fin 3 → ℝ) (a : Fin 3) : ℝ :=
  -2 * dpsiShares M x a / psi (M / r3 x) ^ 2

/-- Second partial derivative of `x ↦ N (M / r3 x)` via `N = 2/ψ - 1`. -/
noncomputable def ddNShares (M : ℝ) (x : Fin 3 → ℝ) (a b : Fin 3) : ℝ :=
  -2 * ddpsiShares M x a b / psi (M / r3 x) ^ 2 +
    4 * dpsiShares M x a * dpsiShares M x b / psi (M / r3 x) ^ 3

/-- **Full 4D static vacuum Einstein equations** for `(TR.N, TR.psi)` outside the horizon. -/
theorem einstein4_gShares4 {M : ℝ} (hM : 0 ≤ M) {X : Fin 4 → ℝ}
    (hMr : M < 2 * r3 (space4 X)) :
    gShares4 M X * gShares4Inv M X = 1 ∧
    ∀ μ ν : Fin 4,
      ricci4 (gShares4 M) (gShares4Inv M) X μ ν = 0 ∧
      einstein4 (gShares4 M) (gShares4Inv M) X μ ν = 0 := by
  let U : Set (Fin 3 → ℝ) := {y : Fin 3 → ℝ | M < 2 * r3 y}
  have hU : IsOpen U := isOpen_lt continuous_const (continuous_const.mul continuous_r3)
  have hx : space4 X ∈ U := hMr
  have hy_ne : ∀ y ∈ U, y ≠ 0 := by
    intro y hy h0
    have hr0 : r3 y = 0 := by simp [r3, h0]
    have : M < 0 := by simpa [U, hr0] using hy
    linarith
  have hψne : ∀ y ∈ U, psi (M / r3 y) ≠ 0 := fun y hy => (psiShares_pos hM (hy_ne y hy)).ne'
  have hNne : ∀ y ∈ U, N (M / r3 y) ≠ 0 := fun y hy => (NShares_pos hM hy).ne'
  have hN_eq : ∀ y ∈ U, N (M / r3 y) = 2 / psi (M / r3 y) - 1 := by
    intro y hy
    have hr : 0 < r3 y := r3_pos (hy_ne y hy)
    have hnonneg : 0 ≤ M / r3 y := by positivity
    have hU2 : -2 < M / r3 y := by linarith
    exact N_eq_two_div_psi_sub_one hU2
  have hψ1 : ∀ y ∈ U, ∀ a : Fin 3,
      HasDerivAt (fun s => psi (M / r3 (update3 y a s))) (dpsiShares M y a) (y a) :=
    fun y hy a => hasDerivAt_psiShares M (hy_ne y hy) a
  have hψ2 : ∀ y ∈ U, ∀ a b : Fin 3,
      HasDerivAt (fun s => dpsiShares M (update3 y a s) b) (ddpsiShares M y a b) (y a) :=
    fun y hy a b => hasDerivAt_dpsiShares M (hy_ne y hy) a b
  have hN1 : ∀ y ∈ U, ∀ a : Fin 3,
      HasDerivAt (fun s => N (M / r3 (update3 y a s))) (dNShares M y a) (y a) := by
    intro y hy a
    have hev : (fun s => N (M / r3 (update3 y a s))) =ᶠ[𝓝 (y a)]
        (fun s => 2 / psi (M / r3 (update3 y a s)) - 1) := by
      have hmem : ∀ᶠ s in 𝓝 (y a), update3 y a s ∈ U :=
        (continuous_update3 y a).continuousAt.preimage_mem_nhds
          (hU.mem_nhds (by simpa [update3_eq_self] using hy))
      filter_upwards [hmem] with s hs
      exact hN_eq _ hs
    have hder := ((hasDerivAt_const (y a) (2 : ℝ)).fun_div (hψ1 y hy a)
      (by simpa [update3_eq_self] using hψne y hy)).sub_const 1
    refine (hder.congr_of_eventuallyEq hev).congr_deriv ?_
    simp only [update3_eq_self, dNShares]
    field_simp [hψne y hy]; ring
  have hN2 : ∀ y ∈ U, ∀ a b : Fin 3,
      HasDerivAt (fun s => dNShares M (update3 y a s) b) (ddNShares M y a b) (y a) := by
    intro y hy a b
    have hfun : (fun s => dNShares M (update3 y a s) b) =
        fun s => -2 * dpsiShares M (update3 y a s) b / psi (M / r3 (update3 y a s)) ^ 2 := rfl
    rw [hfun]
    have hnum := (hψ2 y hy a b).const_mul (-2)
    have hden := (hψ1 y hy a).fun_pow 2
    have hq := hnum.fun_div hden (by simpa [update3_eq_self] using pow_ne_zero 2 (hψne y hy))
    refine hq.congr_deriv ?_
    simp only [update3_eq_self, ddNShares]
    field_simp [hψne y hy]; ring
  have hsymN : ∀ a b : Fin 3, ddNShares M (space4 X) a b = ddNShares M (space4 X) b a := by
    intro a b
    have hsymψ : ddpsiShares M (space4 X) a b = ddpsiShares M (space4 X) b a := by
      unfold ddpsiShares; simp only [eq_comm]; ring
    unfold ddNShares
    rw [hsymψ]; ring
  have hsymψ : ∀ a b : Fin 3, ddpsiShares M (space4 X) a b = ddpsiShares M (space4 X) b a := by
    intro a b; unfold ddpsiShares; simp only [eq_comm]; ring
  have hricci : ∀ μ ν : Fin 4, ricci4 (gShares4 M) (gShares4Inv M) X μ ν = 0 := by
    intro μ ν
    unfold gShares4 gShares4Inv
    rw [ricci4_static4 hU hx hNne hψne hN1 hψ1 hN2 hψ2 hsymN hsymψ μ ν]
    set x := space4 X
    have hx0 : x ≠ 0 := hy_ne x hx
    have hr : 0 < r3 x := r3_pos hx0
    have hψ : psi (M / r3 x) ≠ 0 := hψne x hx
    have hNval : N (M / r3 x) = 2 / psi (M / r3 x) - 1 := hN_eq x hx
    have hN0 : N (M / r3 x) ≠ 0 := hNne x hx
    have h2mψ_ne : 2 - psi (M / r3 x) ≠ 0 := by
      intro h0
      have hψ2 : psi (M / r3 x) = 2 := by linarith
      have : N (M / r3 x) = 0 := by rw [hNval, hψ2]; norm_num
      exact hN0 this
    have hψm2_ne : psi (M / r3 x) - 2 ≠ 0 := by
      intro h0; exact h2mψ_ne (by linarith)
    have hlap : ddpsiShares M x 0 0 + ddpsiShares M x 1 1 + ddpsiShares M x 2 2 = 0 :=
      laplacian_psiShares M hx0
    have hgrad : dpsiShares M x 0 ^ 2 + dpsiShares M x 1 ^ 2 + dpsiShares M x 2 ^ 2 =
        M ^ 2 / (4 * r3 x ^ 4) := by
      have hsq : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = r3 x ^ 2 := r3_sq.symm
      have hid : dpsiShares M x 0 ^ 2 + dpsiShares M x 1 ^ 2 + dpsiShares M x 2 ^ 2 =
          M ^ 2 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) / (4 * r3 x ^ 6) := by
        unfold dpsiShares; ring
      rw [hid, hsq]
      field_simp [hr.ne']
    have h_off : ∀ i j : Fin 3,
        (psi (M / r3 x) - 1) * ddpsiShares M x i j - 3 * dpsiShares M x i * dpsiShares M x j =
          -(if i = j then M ^ 2 / (4 * r3 x ^ 4) else 0) := by
      intro i j
      have hp1 : psi (M / r3 x) - 1 = M / (2 * r3 x) := by rw [psi_isotropic]; ring
      rw [hp1]
      unfold ddpsiShares dpsiShares
      by_cases hij : i = j
      · subst hij; simp; field_simp [hr.ne']; ring
      · simp [hij]; field_simp [hr.ne']; ring
    have hR_off_simp : ∀ i j : Fin 3,
        (-ddNShares M x i j / N (M / r3 x) +
          2 * (dNShares M x i * dpsiShares M x j + dNShares M x j * dpsiShares M x i) /
            (N (M / r3 x) * psi (M / r3 x)) -
          2 * ddpsiShares M x i j / psi (M / r3 x) +
          6 * dpsiShares M x i * dpsiShares M x j / psi (M / r3 x) ^ 2) =
        -2 * ((psi (M / r3 x) - 1) * ddpsiShares M x i j - 3 * dpsiShares M x i * dpsiShares M x j) /
          (psi (M / r3 x) * (psi (M / r3 x) - 2)) := by
      intro i j
      unfold ddNShares dNShares
      rw [hNval]
      field_simp [hψ, h2mψ_ne, hψm2_ne]
      ring
    have hR_diag_simp :
        2 * (dNShares M x 0 * dpsiShares M x 0 + dNShares M x 1 * dpsiShares M x 1 +
            dNShares M x 2 * dpsiShares M x 2) / (N (M / r3 x) * psi (M / r3 x)) +
          2 * (ddpsiShares M x 0 0 + ddpsiShares M x 1 1 + ddpsiShares M x 2 2) / psi (M / r3 x) +
          2 * (dpsiShares M x 0 ^ 2 + dpsiShares M x 1 ^ 2 + dpsiShares M x 2 ^ 2) /
            psi (M / r3 x) ^ 2 =
        2 * ((dpsiShares M x 0 ^ 2 + dpsiShares M x 1 ^ 2 + dpsiShares M x 2 ^ 2) +
            (psi (M / r3 x) - 2) * (ddpsiShares M x 0 0 + ddpsiShares M x 1 1 + ddpsiShares M x 2 2)) /
          (psi (M / r3 x) * (psi (M / r3 x) - 2)) := by
      unfold dNShares
      rw [hNval]
      field_simp [hψ, h2mψ_ne, hψm2_ne]
      ring
    induction μ using Fin.cases with
    | zero =>
      induction ν using Fin.cases with
      | zero =>
        simp only [Fin.cases_zero]
        unfold ddNShares dNShares
        have hl : ddpsiShares M x 0 0 + ddpsiShares M x 1 1 + ddpsiShares M x 2 2 = 0 := hlap
        field_simp [hψ]
        linear_combination (-2 * N (M / r3 x) * psi (M / r3 x)) * hl
      | succ j => simp
    | succ i =>
      induction ν using Fin.cases with
      | zero => simp
      | succ j =>
        simp only [Fin.cases_succ]
        rw [hR_off_simp i j, h_off i j]
        by_cases heq : i = j
        · subst heq
          simp only [ite_true]
          rw [hR_diag_simp, hgrad, hlap]
          ring
        · simp only [heq, ite_false]
          simp
  refine ⟨static4_mul_inv (hNne (space4 X) hx) (hψne (space4 X) hx), ?_⟩
  intro μ ν
  refine ⟨hricci μ ν, ?_⟩
  unfold einstein4 scalarCurv4
  simp_rw [hricci, mul_zero, Finset.sum_const_zero]
  ring

/-! ## §6. Discrete Poisson equation on the tower's net (`CAW.Balance` with a source) -/

/-- Stationary link counts on an abstract net with an injected link source `σ`. -/
def BalanceWithSource {ι V : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (nb : V → ι → V) (rev : V → ι → ι) (f σ : V → ι → ℝ) : Prop :=
  ∀ x b, f x b = ∑ c, f (nb x b) c * T c (rev x b) + σ x b

lemma balanceWithSource_zero_iff {ι V : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (nb : V → ι → V) (rev : V → ι → ι) (f : V → ι → ℝ) :
    BalanceWithSource nb rev f 0 ↔ Balance nb rev f := by
  simp [BalanceWithSource, Balance]

/-- **Discrete Poisson equation on any net (`q ≥ 3`):**
`q n(x) - ∑_b n(nb x b) = (q² / 4) ∑_b (σ x b + (1 - 4/q) σ(nb x b, rev x b))`. -/
theorem discrete_poisson {ι V : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {nb : V → ι → V} {rev : V → ι → ι}
    (h1 : ∀ x b, nb (nb x b) (rev x b) = x) (h2 : ∀ x b, rev (nb x b) (rev x b) = b)
    (hq : 3 ≤ Fintype.card ι) {f σ : V → ι → ℝ} (hf : BalanceWithSource nb rev f σ) (x : V) :
    qq ι * count f x - ∑ b, count f (nb x b) =
      (qq ι ^ 2 / 4) * ∑ b, (σ x b + (1 - 4 / qq ι) * σ (nb x b) (rev x b)) := by
  have hq3 : (3 : ℝ) ≤ qq ι := by unfold qq; exact_mod_cast hq
  have hq0 : qq ι ≠ 0 := by linarith
  have hq2 : qq ι - 2 ≠ 0 := by linarith
  have hc : (Fintype.card ι : ℝ) = qq ι := rfl
  have hstep : ∀ y b,
      f y b = (1 - 4 / qq ι) * f (nb y b) (rev y b) + 4 / qq ι ^ 2 * count f (nb y b) + σ y b := by
    intro y b
    rw [hf y b]
    simp only [T_apply, mul_add, Finset.sum_add_distrib, count, Finset.mul_sum]
    congr 1
    congr 1
    · simp; ring
    · apply Finset.sum_congr rfl; intro c _; ring
  have hlink : ∀ b, f x b * (8 * (qq ι - 2) / qq ι ^ 2) =
      4 / qq ι ^ 2 * (count f (nb x b) + (1 - 4 / qq ι) * count f x) +
      (σ x b + (1 - 4 / qq ι) * σ (nb x b) (rev x b)) := by
    intro b
    have e1 := hstep x b
    have e2 := hstep (nb x b) (rev x b)
    rw [h1, h2] at e2
    have hcoeff : (1 - (1 - 4 / qq ι) ^ 2) = 8 * (qq ι - 2) / qq ι ^ 2 := by field_simp; ring
    rw [← hcoeff]
    linear_combination e1 + (1 - 4 / qq ι) * e2
  have hsum : count f x * (8 * (qq ι - 2) / qq ι ^ 2) =
      4 / qq ι ^ 2 * (∑ b, count f (nb x b) + qq ι * (1 - 4 / qq ι) * count f x) +
      ∑ b, (σ x b + (1 - 4 / qq ι) * σ (nb x b) (rev x b)) := by
    calc count f x * (8 * (qq ι - 2) / qq ι ^ 2)
        = ∑ b, f x b * (8 * (qq ι - 2) / qq ι ^ 2) := by rw [count, Finset.sum_mul]
      _ = ∑ b, (4 / qq ι ^ 2 * (count f (nb x b) + (1 - 4 / qq ι) * count f x) +
            (σ x b + (1 - 4 / qq ι) * σ (nb x b) (rev x b))) := by
          refine Finset.sum_congr rfl fun b _ => hlink b
      _ = 4 / qq ι ^ 2 * (∑ b, count f (nb x b) + qq ι * (1 - 4 / qq ι) * count f x) +
          ∑ b, (σ x b + (1 - 4 / qq ι) * σ (nb x b) (rev x b)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
            Finset.card_univ, nsmul_eq_mul, hc]
          ring
  have hid : qq ι * count f x - ∑ b, count f (nb x b) =
      (qq ι ^ 2 / 4) * (count f x * (8 * (qq ι - 2) / qq ι ^ 2) -
        4 / qq ι ^ 2 * (∑ b, count f (nb x b) + qq ι * (1 - 4 / qq ι) * count f x)) := by
    field_simp [hq0]
    ring
  rw [hid, hsum]
  ring

/-- **Discrete Poisson equation on the tower's 8-link periodic box (`Place n`, `Dir`):**
`8 n(x) - ∑_c n(nbT n x c) = 16 ∑_c (σ x c + ½ σ(nbT n x c, revT n x c))`,
with total net flux `0` over the closed periodic box `Place n`. -/
theorem tower_discrete_poisson (n : ℕ) [NeZero n] (f σ : Place n → Dir → ℝ)
    (hf : BalanceWithSource (nbT n) (revT n) f σ) :
    (∀ x, 8 * count f x - ∑ c, count f (nbT n x c) =
      16 * ∑ c, (σ x c + (1 / 2) * σ (nbT n x c) (revT n x c))) ∧
    (∑ x : Place n, (8 * count f x - ∑ c, count f (nbT n x c)) = 0) := by
  refine ⟨?_, ?_⟩
  · intro x
    have h := discrete_poisson (nbT_nbT n) (revT_revT n) (by rw [card_dir]; norm_num) hf x
    rw [qq_dir] at h
    norm_num at h ⊢
    exact h
  · rw [Finset.sum_sub_distrib, Finset.sum_comm]
    have hshift : ∀ c : Dir, ∑ x : Place n, count f (nbT n x c) = ∑ x : Place n, count f x := by
      intro c
      exact Equiv.sum_comp (Equiv.addRight (step n c.2 c.1)) (fun y => count f y)
    simp_rw [hshift, Finset.sum_const, Finset.card_univ, card_dir, nsmul_eq_mul, ← Finset.mul_sum]
    ring

/-! ## §7. Collecting theorem -/

/-- **Einstein's equations at rest from the tower's shares (`CRY-069`).**
For the tower's shares `α(U) = (1-U/2)/2`, `ω(U) = (1+U/2)/2`, ruler `ψ = 2ω`, and clock `N = α/ω`
(`TwoRulesGiveSchwarzschild`) at harmonic potential `U = M / ρ` (`M ≥ 0`):
1. `ψ(M/ρ)` solves the radial Laplace equation `ψ'' + (2/ρ)ψ' = 0` on `(0, ∞)`.
2. Computed directly from the metric `gShares3 M x = ψ(M/r(x))⁴ δ_{ij}` via `partial3` →
   `christoffel3` → `ricci3` → `scalarCurv3`, the 3D spatial scalar curvature vanishes everywhere
   on `ℝ³ \ {0}` (the time-symmetric ADM / Lichnerowicz vacuum constraint `R^{(3)} = 0`).
3. Computed directly from the warped spherical 3-metric `ψ(M/ρ)⁴ (dρ² + ρ² dθ² + ρ² sin²θ dφ²)` via
   the same `scalarCurv3`, the 3D scalar curvature vanishes for all `ρ > 0` (`sin θ ≠ 0`).
4. The ADM mass flux is `-(1 / (2π)) * (4π ρ²) * ψ'(ρ) = M` for all `ρ > 0`.
5. `N(M/ρ)² = 1 - 2M / (ρ ψ(M/ρ)²)` (`TR.N_sq_areal`), and the full 4D static isotropic metric
   `diag(-N², ψ⁴, ψ⁴, ψ⁴)` satisfies the 4D vacuum Einstein equations `R^{(4)}_{μν} = 0` and
   `G^{(4)}_{μν} = 0` outside the horizon (`M < 2 r3 x`).
6. On the tower's 8-link box `Place n`, stationary link counts with injected source `σ` satisfy
   the discrete Poisson equation `8 n(x) - ∑_c n(nbT n x c) = 16 ∑_c (σ x c + ½ σ(nb, rev))`
   with zero total net charge over the periodic box. -/
theorem einstein_at_rest_from_the_shares (M : ℝ) (hM : 0 ≤ M) :
    (∀ ρ > 0,
      HasDerivAt (fun r => psi (M / r)) (-M / (2 * ρ ^ 2)) ρ ∧
      HasDerivAt (fun r => deriv (fun s => psi (M / s)) r) (M / ρ ^ 3) ρ ∧
      M / ρ ^ 3 + (2 / ρ) * (-M / (2 * ρ ^ 2)) = 0) ∧
    (∀ x : Fin 3 → ℝ, x ≠ 0 →
      gShares3 M x * gShares3Inv M x = 1 ∧
      scalarCurv3 (gShares3 M) (gShares3Inv M) x = 0) ∧
    (∀ ρ > 0, ∀ θ φ : ℝ, Real.sin θ ≠ 0 →
      let u : Fin 3 → ℝ := ![ρ, θ, φ]
      let A : ℝ → ℝ := fun r => psi (M / r) ^ 4
      gSpherical3 A u * gSpherical3Inv A u = 1 ∧
      scalarCurv3 (gSpherical3 A) (gSpherical3Inv A) u = 0) ∧
    (∀ ρ > 0, -(1 / (2 * Real.pi)) * (4 * Real.pi * ρ ^ 2) * deriv (fun r => psi (M / r)) ρ = M) ∧
    (∀ ρ > 0, N (M / ρ) ^ 2 = 1 - 2 * M / (ρ * psi (M / ρ) ^ 2)) ∧
    (∀ X : Fin 4 → ℝ,
      let x : Fin 3 → ℝ := fun i => X i.succ
      M < 2 * r3 x →
        gShares4 M X * gShares4Inv M X = 1 ∧
        ∀ μ ν : Fin 4,
          ricci4 (gShares4 M) (gShares4Inv M) X μ ν = 0 ∧
          einstein4 (gShares4 M) (gShares4Inv M) X μ ν = 0) ∧
    (∀ (n : ℕ) [NeZero n] (f σ : Place n → Dir → ℝ),
      BalanceWithSource (nbT n) (revT n) f σ →
      (∀ x, 8 * count f x - ∑ c, count f (nbT n x c) =
        16 * ∑ c, (σ x c + (1 / 2) * σ (nbT n x c) (revT n x c))) ∧
      (∑ x : Place n, (8 * count f x - ∑ c, count f (nbT n x c)) = 0)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ρ hρ; exact psi_radial_harmonic M ρ hρ
  · intro x hx; exact scalarCurv3_gShares3 hM hx
  · intro ρ hρ θ φ hθ; exact scalarCurv3_gSharesSpherical hM hρ hθ
  · intro ρ hρ; exact adm_flux_shares M ρ hρ
  · intro ρ hρ; exact N_sq_areal M ρ hρ hM
  · dsimp only; intro X hMr; exact einstein4_gShares4 hM hMr
  · intro n _ f σ hf; exact tower_discrete_poisson n f σ hf

#print axioms einstein_at_rest_from_the_shares

end Mixed.Gravity.EinsteinAtRestFromTheShares
