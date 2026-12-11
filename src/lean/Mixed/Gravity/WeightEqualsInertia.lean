import Mathlib
import Physics.Gravity.TwoRulesGiveSchwarzschild
import Physics.Gravity.GravityTests
import Mixed.Gravity.GravityPremisesOnTheTower
import Mixed.Gravity.EquivalenceEveryPath

/-!
# Passive weight equals inertia from `GP.chain H`

**Records:** CRY-160, CRY-787
**Shows:**
- Both passive gravitational weight and inertial mass are read off from the **same** Hamiltonian `H_m` by its partial derivatives at rest (`p = q = 0`), with their ratio computed:
- **Force at rest (passive weight):** At `(p, q) = (0, 0)` away from the origin (`r = rad x y > 0`, `M ≥ 0`), the Hamiltonian force components `restForceX := -∂H_m/∂x|_{0,0}` and `restForceY := -∂H_m/∂y|_{0,0}` satisfy `restForceX m M x y = m * negGradNX M x y` and `restForceY m M x y = m * negGradNY M x y`, where.
- **Momentum–velocity relation and inertia:** From the velocity derivatives `velX := ∂H_m/∂p` and `velY := ∂H_m/∂q` of the same `H_m`:
- Exact velocity (`velX_eq`, `velY_eq`, for all `p, q`): `velX = (N / (ψ⁴ · S)) · p` where `S = √(m² + (p² + q²) / ψ⁴)`.
- Second momentum derivative at rest (`hasDerivAt_velX_zero`, `hasDerivAt_velY_zero`): `∂²H_m/∂p²|_{0,0} = ∂(velX)/∂p|_{0,0} = N(M/r) / (m · ψ(M/r)⁴)` (and likewise for `q`), so the inertial mass read off from `H_m` outside the horizon (`M < 2r`), `inertialMassX m M x y := (N(M/r) / ψ(M/r)⁴) / (∂²H_m/∂p²|_{0,0})`,.
**Does not show:**
- That a body follows Hamilton's equations of `GP.chain H`, or the relativistic dispersion `E(s) = √(m² + s²)` itself (`EquivalenceEveryPath` and `Gravity Premises On The chain` NOT-shown lists);
- That the shares carry the harmonic profile `U = M/r`, or the two working rules `N = α/ω`, `ψ = 2ω` (`TwoRulesGiveSchwarzschild` NOT-shown list);
- Discrete lattice turn-rule no-go theorems at `k ≠ 0` (`CRY-103` on the lattice walk is not formalized here; this file proves the `GP.chain H` continuum ray statement).
- `hm : 0 < m` (positive particle mass), `hM : 0 < M` (positive source mass, so the rest field `-grad N` is nonzero; the force factorization `restForce = m · (-grad N)`, inertia, and small-`p` expansion are also proved under `0 ≤ M`), `hr : 0 < rad x y`, and `hMr : M < 2 * rad x y` (exterior to the Schwarzschild horizon.
**Rests on:** ClockAndRulerRules, HamiltonianMotion, HarmonicShares
-/

namespace Mixed.Gravity.WeightEqualsInertia

open Real Filter Topology
open Physics.Gravity.TwoRulesGiveSchwarzschild
open Physics.Gravity.GravityTests
open TopDown.Statics.Light.LightBending
open Mixed.Gravity.GravityPremisesOnTheTower
open Mixed.Gravity.EquivalenceEveryPath

noncomputable section

/-! ## Definitions read off from `GP.towerH` and the tower's `N`, `ψ` -/

/-- The x-force on a body held at rest (`p = q = 0`), `-∂(HP m M)/∂x` at `(x, y, 0, 0)`. -/
def restForceX (m M x y : ℝ) : ℝ :=
  -deriv (fun x' => HP m M x' y 0 0) x

/-- The y-force on a body held at rest (`p = q = 0`), `-∂(HP m M)/∂y` at `(x, y, 0, 0)`. -/
def restForceY (m M x y : ℝ) : ℝ :=
  -deriv (fun y' => HP m M x y' 0 0) y

/-- The outward radial force on a body held at rest: `(x/r) F_x + (y/r) F_y`. -/
def restForceRad (m M x y : ℝ) : ℝ :=
  (x / rad x y) * restForceX m M x y + (y / rad x y) * restForceY m M x y

/-- Place-only x-gradient `-∂(N(M/r))/∂x` (independent of particle mass `m`). -/
def negGradNX (M x y : ℝ) : ℝ :=
  -deriv (fun x' => N (M / rad x' y)) x

/-- Place-only y-gradient `-∂(N(M/r))/∂y` (independent of particle mass `m`). -/
def negGradNY (M x y : ℝ) : ℝ :=
  -deriv (fun y' => N (M / rad x y')) y

/-- Place-only outward radial gradient `-∂(N(M/r))/∂r` (independent of particle mass `m`). -/
def negGradNRad (M x y : ℝ) : ℝ :=
  (x / rad x y) * negGradNX M x y + (y / rad x y) * negGradNY M x y

/-- Passive gravitational weight read off from `HP m M`: the radial force at rest divided by the
place-only field `-grad N`. -/
def passiveWeight (m M x y : ℝ) : ℝ :=
  restForceRad m M x y / negGradNRad M x y

/-- Hamiltonian x-velocity `v_x = ∂(HP m M)/∂p`. -/
def velX (m M x y p q : ℝ) : ℝ :=
  deriv (fun p' => HP m M x y p' q) p

/-- Hamiltonian y-velocity `v_y = ∂(HP m M)/∂q`. -/
def velY (m M x y p q : ℝ) : ℝ :=
  deriv (fun q' => HP m M x y p q') q

/-- Inertial mass in the x-direction read off from `HP m M` via `∂²H/∂p²|_{p=0,q=0}`:
`(N(M/r) / ψ(M/r)⁴) / (∂(velX)/∂p|_{0,0})`. -/
def inertialMassX (m M x y : ℝ) : ℝ :=
  (N (M / rad x y) / psi (M / rad x y) ^ 4) /
    deriv (fun p => velX m M x y p 0) 0

/-- Inertial mass in the y-direction read off from `HP m M` via `∂²H/∂q²|_{p=0,q=0}`:
`(N(M/r) / ψ(M/r)⁴) / (∂(velY)/∂q|_{0,0})`. -/
def inertialMassY (m M x y : ℝ) : ℝ :=
  (N (M / rad x y) / psi (M / rad x y) ^ 4) /
    deriv (fun q => velY m M x y 0 q) 0

/-! ## Helper lemmas on `rad`, `psi`, `N`, and `HP` -/

private lemma sq_pos_of_rad_pos {x y : ℝ} (hr : 0 < rad x y) : 0 < x ^ 2 + y ^ 2 := by
  by_contra hcon
  push Not at hcon
  have h0 : rad x y = 0 := by unfold rad; exact Real.sqrt_eq_zero_of_nonpos hcon
  linarith

private lemma rad_sq {x y : ℝ} : x ^ 2 + y ^ 2 = rad x y ^ 2 := by
  unfold rad
  exact (Real.sq_sqrt (by positivity)).symm

private lemma psi_pos_of_nonneg {M r : ℝ} (hM : 0 ≤ M) (hr : 0 < r) : 0 < psi (M / r) := by
  rw [psi_form]
  have : 0 ≤ M / r := by positivity
  linarith

private lemma N_pos_of_lt {M r : ℝ} (hM : 0 ≤ M) (hr : 0 < r) (hMr : M < 2 * r) :
    0 < N (M / r) := by
  have hU : -2 < M / r := by
    have : 0 ≤ M / r := by positivity
    linarith
  rw [N_form hU]
  have h1 : 0 < 2 - M / r := by
    rw [sub_pos, div_lt_iff₀ hr]
    linarith
  have h2 : 0 < 2 + M / r := by linarith
  exact div_pos h1 h2

private lemma HP_eq (m M x y p q : ℝ) :
    HP m M x y p q =
      N (M / rad x y) * √(m ^ 2 + (p ^ 2 + q ^ 2) / psi (M / rad x y) ^ 4) := by
  unfold HP towerH
  dsimp only
  congr 2
  unfold rad
  rw [div_pow, Real.sq_sqrt (by positivity), ← pow_mul]

private lemma HP_rest_eq {m : ℝ} (hm : 0 < m) (M x y : ℝ) :
    HP m M x y 0 0 = m * N (M / rad x y) := by
  rw [HP_eq]
  simp [Real.sqrt_sq hm.le, mul_comm]

private lemma hasDerivAt_rad_left {x y : ℝ} (hr : 0 < rad x y) :
    HasDerivAt (fun x' => rad x' y) (x / rad x y) x := by
  have hxy : 0 < x ^ 2 + y ^ 2 := sq_pos_of_rad_pos hr
  have h1 : HasDerivAt (fun x' : ℝ => x' ^ 2 + y ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).add_const (y ^ 2)
  have h2 := h1.sqrt hxy.ne'
  change HasDerivAt (fun x' => rad x' y) _ x at h2
  refine h2.congr_deriv ?_
  have hr0 : rad x y ≠ 0 := hr.ne'
  unfold rad at hr0 ⊢
  field_simp

private lemma hasDerivAt_rad_right {x y : ℝ} (hr : 0 < rad x y) :
    HasDerivAt (fun y' => rad x y') (y / rad x y) y := by
  have hxy : 0 < x ^ 2 + y ^ 2 := sq_pos_of_rad_pos hr
  have h1 : HasDerivAt (fun y' : ℝ => x ^ 2 + y' ^ 2) (2 * y) y := by
    simpa using (hasDerivAt_pow 2 y).const_add (x ^ 2)
  have h2 := h1.sqrt hxy.ne'
  change HasDerivAt (fun y' => rad x y') _ y at h2
  refine h2.congr_deriv ?_
  have hr0 : rad x y ≠ 0 := hr.ne'
  unfold rad at hr0 ⊢
  field_simp

/-! ## Part 1: Force at rest and passive gravitational weight -/

theorem hasDerivAt_N_rad_left {M x y : ℝ} (hM : 0 ≤ M) (hr : 0 < rad x y) :
    HasDerivAt (fun x' => N (M / rad x' y))
      ((4 * M / (2 * rad x y + M) ^ 2) * (x / rad x y)) x := by
  simpa only [Function.comp_def] using
    (hasDerivAt_N_radial M (rad x y) hM hr).comp x (hasDerivAt_rad_left hr)

theorem hasDerivAt_N_rad_right {M x y : ℝ} (hM : 0 ≤ M) (hr : 0 < rad x y) :
    HasDerivAt (fun y' => N (M / rad x y'))
      ((4 * M / (2 * rad x y + M) ^ 2) * (y / rad x y)) y := by
  simpa only [Function.comp_def] using
    (hasDerivAt_N_radial M (rad x y) hM hr).comp y (hasDerivAt_rad_right hr)

theorem negGradNX_eq {M x y : ℝ} (hM : 0 ≤ M) (hr : 0 < rad x y) :
    negGradNX M x y = -((4 * M / (2 * rad x y + M) ^ 2) * (x / rad x y)) := by
  unfold negGradNX
  rw [(hasDerivAt_N_rad_left hM hr).deriv]

theorem negGradNY_eq {M x y : ℝ} (hM : 0 ≤ M) (hr : 0 < rad x y) :
    negGradNY M x y = -((4 * M / (2 * rad x y + M) ^ 2) * (y / rad x y)) := by
  unfold negGradNY
  rw [(hasDerivAt_N_rad_right hM hr).deriv]

theorem negGradNRad_eq {M x y : ℝ} (hM : 0 ≤ M) (hr : 0 < rad x y) :
    negGradNRad M x y = -(4 * M / (2 * rad x y + M) ^ 2) := by
  unfold negGradNRad
  rw [negGradNX_eq hM hr, negGradNY_eq hM hr]
  have hr0 : rad x y ≠ 0 := hr.ne'
  have hsq : x ^ 2 + y ^ 2 = rad x y ^ 2 := rad_sq
  calc
    (x / rad x y) * -((4 * M / (2 * rad x y + M) ^ 2) * (x / rad x y)) +
        (y / rad x y) * -((4 * M / (2 * rad x y + M) ^ 2) * (y / rad x y))
      = -(4 * M / (2 * rad x y + M) ^ 2) * ((x ^ 2 + y ^ 2) / rad x y ^ 2) := by ring
    _ = -(4 * M / (2 * rad x y + M) ^ 2) * (rad x y ^ 2 / rad x y ^ 2) := by rw [hsq]
    _ = -(4 * M / (2 * rad x y + M) ^ 2) := by field_simp

theorem negGradNRad_eq_neg_deriv {M x y : ℝ} (hM : 0 ≤ M) (hr : 0 < rad x y) :
    negGradNRad M x y = -deriv (fun r => N (M / r)) (rad x y) := by
  rw [negGradNRad_eq hM hr, (hasDerivAt_N_radial M (rad x y) hM hr).deriv]

theorem hasDerivAt_HP_rest_x {m M x y : ℝ} (hm : 0 < m) (hM : 0 ≤ M) (hr : 0 < rad x y) :
    HasDerivAt (fun x' => HP m M x' y 0 0)
      (m * ((4 * M / (2 * rad x y + M) ^ 2) * (x / rad x y))) x := by
  have hfun : (fun x' => HP m M x' y 0 0) = fun x' => m * N (M / rad x' y) := by
    funext x'; exact HP_rest_eq hm M x' y
  rw [hfun]
  exact (hasDerivAt_N_rad_left hM hr).const_mul m

theorem hasDerivAt_HP_rest_y {m M x y : ℝ} (hm : 0 < m) (hM : 0 ≤ M) (hr : 0 < rad x y) :
    HasDerivAt (fun y' => HP m M x y' 0 0)
      (m * ((4 * M / (2 * rad x y + M) ^ 2) * (y / rad x y))) y := by
  have hfun : (fun y' => HP m M x y' 0 0) = fun y' => m * N (M / rad x y') := by
    funext y'; exact HP_rest_eq hm M x y'
  rw [hfun]
  exact (hasDerivAt_N_rad_right hM hr).const_mul m

/-- At rest (`p = q = 0`), the x- and y-forces from `HP m M` are `m` times the place-only
field `-grad N`. -/
theorem restForce_eq_mul_negGradN {m M x y : ℝ} (hm : 0 < m) (hM : 0 ≤ M)
    (hr : 0 < rad x y) :
    restForceX m M x y = m * negGradNX M x y ∧
    restForceY m M x y = m * negGradNY M x y ∧
    restForceRad m M x y = m * negGradNRad M x y := by
  have hx : restForceX m M x y = m * negGradNX M x y := by
    unfold restForceX
    rw [(hasDerivAt_HP_rest_x hm hM hr).deriv, negGradNX_eq hM hr]
    ring
  have hy : restForceY m M x y = m * negGradNY M x y := by
    unfold restForceY
    rw [(hasDerivAt_HP_rest_y hm hM hr).deriv, negGradNY_eq hM hr]
    ring
  refine ⟨hx, hy, ?_⟩
  unfold restForceRad negGradNRad
  rw [hx, hy]
  ring

/-- For `M > 0`, the passive gravitational weight read off from the rest force of `HP m M`
is `m` (radially everywhere, and componentwise on each nonzero coordinate). -/
theorem passiveWeight_eq_mass {m M x y : ℝ} (hm : 0 < m) (hM : 0 < M) (hr : 0 < rad x y) :
    passiveWeight m M x y = m ∧
    (x ≠ 0 → restForceX m M x y / negGradNX M x y = m) ∧
    (y ≠ 0 → restForceY m M x y / negGradNY M x y = m) := by
  obtain ⟨hx, hy, hrad⟩ := restForce_eq_mul_negGradN hm hM.le hr
  have hden : negGradNRad M x y ≠ 0 := by
    rw [negGradNRad_eq hM.le hr]
    have : 0 < 4 * M / (2 * rad x y + M) ^ 2 := by positivity
    linarith
  refine ⟨?_, ?_, ?_⟩
  · unfold passiveWeight
    rw [hrad, mul_div_cancel_right₀ _ hden]
  · intro hx0
    have hdx : negGradNX M x y ≠ 0 := by
      rw [negGradNX_eq hM.le hr]
      have h1 : 4 * M / (2 * rad x y + M) ^ 2 ≠ 0 := by positivity
      have h2 : x / rad x y ≠ 0 := div_ne_zero hx0 hr.ne'
      exact neg_ne_zero.2 (mul_ne_zero h1 h2)
    rw [hx, mul_div_cancel_right₀ _ hdx]
  · intro hy0
    have hdy : negGradNY M x y ≠ 0 := by
      rw [negGradNY_eq hM.le hr]
      have h1 : 4 * M / (2 * rad x y + M) ^ 2 ≠ 0 := by positivity
      have h2 : y / rad x y ≠ 0 := div_ne_zero hy0 hr.ne'
      exact neg_ne_zero.2 (mul_ne_zero h1 h2)
    rw [hy, mul_div_cancel_right₀ _ hdy]

/-! ## Part 2: Momentum–velocity relation and inertia from the same `HP m M` -/

theorem hasDerivAt_HP_p {m M x y p q : ℝ} (hm : 0 < m) (hM : 0 ≤ M) (hr : 0 < rad x y) :
    HasDerivAt (fun p' => HP m M x y p' q)
      ((N (M / rad x y) / (psi (M / rad x y) ^ 4 *
        √(m ^ 2 + (p ^ 2 + q ^ 2) / psi (M / rad x y) ^ 4))) * p) p := by
  have hpsi : psi (M / rad x y) ≠ 0 := (psi_pos_of_nonneg hM hr).ne'
  set ψ4 := psi (M / rad x y) ^ 4
  have hψ4 : 0 < ψ4 := by positivity
  have hg : 0 < m ^ 2 + (p ^ 2 + q ^ 2) / ψ4 := by positivity
  have h1 : HasDerivAt (fun p' : ℝ => m ^ 2 + (p' ^ 2 + q ^ 2) / ψ4) (2 * p / ψ4) p := by
    have hp2 : HasDerivAt (fun p' : ℝ => p' ^ 2) (2 * p) p := by simpa using hasDerivAt_pow 2 p
    exact ((hp2.add_const (q ^ 2)).div_const ψ4).const_add (m ^ 2)
  have h2 := (h1.sqrt hg.ne').const_mul (N (M / rad x y))
  have hfun : (fun p' => HP m M x y p' q) =
      (fun p' => N (M / rad x y) * √(m ^ 2 + (p' ^ 2 + q ^ 2) / ψ4)) := by
    funext p'; exact HP_eq m M x y p' q
  rw [hfun]
  refine h2.congr_deriv ?_
  have hS : √(m ^ 2 + (p ^ 2 + q ^ 2) / ψ4) ≠ 0 := (Real.sqrt_pos.2 hg).ne'
  field_simp

theorem hasDerivAt_HP_q {m M x y p q : ℝ} (hm : 0 < m) (hM : 0 ≤ M) (hr : 0 < rad x y) :
    HasDerivAt (fun q' => HP m M x y p q')
      ((N (M / rad x y) / (psi (M / rad x y) ^ 4 *
        √(m ^ 2 + (p ^ 2 + q ^ 2) / psi (M / rad x y) ^ 4))) * q) q := by
  have hpsi : psi (M / rad x y) ≠ 0 := (psi_pos_of_nonneg hM hr).ne'
  set ψ4 := psi (M / rad x y) ^ 4
  have hψ4 : 0 < ψ4 := by positivity
  have hg : 0 < m ^ 2 + (p ^ 2 + q ^ 2) / ψ4 := by positivity
  have h1 : HasDerivAt (fun q' : ℝ => m ^ 2 + (p ^ 2 + q' ^ 2) / ψ4) (2 * q / ψ4) q := by
    have hq2 : HasDerivAt (fun q' : ℝ => q' ^ 2) (2 * q) q := by simpa using hasDerivAt_pow 2 q
    exact ((hq2.const_add (p ^ 2)).div_const ψ4).const_add (m ^ 2)
  have h2 := (h1.sqrt hg.ne').const_mul (N (M / rad x y))
  have hfun : (fun q' => HP m M x y p q') =
      (fun q' => N (M / rad x y) * √(m ^ 2 + (p ^ 2 + q' ^ 2) / ψ4)) := by
    funext q'; exact HP_eq m M x y p q'
  rw [hfun]
  refine h2.congr_deriv ?_
  have hS : √(m ^ 2 + (p ^ 2 + q ^ 2) / ψ4) ≠ 0 := (Real.sqrt_pos.2 hg).ne'
  field_simp

theorem velX_eq {m M x y : ℝ} (hm : 0 < m) (hM : 0 ≤ M) (hr : 0 < rad x y) (p q : ℝ) :
    velX m M x y p q =
      (N (M / rad x y) / (psi (M / rad x y) ^ 4 *
        √(m ^ 2 + (p ^ 2 + q ^ 2) / psi (M / rad x y) ^ 4))) * p :=
  (hasDerivAt_HP_p hm hM hr).deriv

theorem velY_eq {m M x y : ℝ} (hm : 0 < m) (hM : 0 ≤ M) (hr : 0 < rad x y) (p q : ℝ) :
    velY m M x y p q =
      (N (M / rad x y) / (psi (M / rad x y) ^ 4 *
        √(m ^ 2 + (p ^ 2 + q ^ 2) / psi (M / rad x y) ^ 4))) * q :=
  (hasDerivAt_HP_q hm hM hr).deriv

/-- Second momentum derivative of `HP m M` at rest (`p = q = 0`):
`∂²H_m/∂p²|_{0,0} = N(M/r) / (m · ψ(M/r)⁴)`. -/
theorem hasDerivAt_velX_zero {m M x y : ℝ} (hm : 0 < m) (hM : 0 ≤ M) (hr : 0 < rad x y) :
    HasDerivAt (fun p => velX m M x y p 0) (N (M / rad x y) / (m * psi (M / rad x y) ^ 4)) 0 := by
  have hpsi : 0 < psi (M / rad x y) := psi_pos_of_nonneg hM hr
  set ψ4 := psi (M / rad x y) ^ 4
  have hψ4 : 0 < ψ4 := by positivity
  set S₀ : ℝ → ℝ := fun p => √(m ^ 2 + p ^ 2 / ψ4)
  have h1 : HasDerivAt (fun p : ℝ => m ^ 2 + p ^ 2 / ψ4) (2 * 0 / ψ4) 0 := by
    have hp2 : HasDerivAt (fun p : ℝ => p ^ 2) (2 * 0) 0 := by simpa using hasDerivAt_pow 2 (0 : ℝ)
    exact (hp2.div_const ψ4).const_add (m ^ 2)
  have hS : HasDerivAt S₀ 0 0 := by
    have hsqrt := h1.sqrt (by positivity)
    refine hsqrt.congr_deriv ?_
    simp
  have hS0 : S₀ 0 = m := by simp [S₀, Real.sqrt_sq hm.le]
  have hden0 : ψ4 * S₀ 0 ≠ 0 := by rw [hS0]; positivity
  have hfac : HasDerivAt (fun p => N (M / rad x y) / (ψ4 * S₀ p)) 0 0 := by
    have hmul := hS.const_mul ψ4
    have hdiv := (hasDerivAt_const (0 : ℝ) (N (M / rad x y))).div hmul hden0
    refine hdiv.congr_deriv ?_
    simp
  have hprod := hfac.mul (hasDerivAt_id (0 : ℝ))
  have hfun : (fun p => velX m M x y p 0) =
      fun p => (N (M / rad x y) / (ψ4 * S₀ p)) * p := by
    funext p
    rw [velX_eq hm hM hr p 0]
    simp [S₀, ψ4]
  rw [hfun]
  refine hprod.congr_deriv ?_
  simp only [id_eq, zero_mul, zero_add, hS0]
  ring

/-- Second momentum derivative of `HP m M` at rest (`p = q = 0`):
`∂²H_m/∂q²|_{0,0} = N(M/r) / (m · ψ(M/r)⁴)`. -/
theorem hasDerivAt_velY_zero {m M x y : ℝ} (hm : 0 < m) (hM : 0 ≤ M) (hr : 0 < rad x y) :
    HasDerivAt (fun q => velY m M x y 0 q) (N (M / rad x y) / (m * psi (M / rad x y) ^ 4)) 0 := by
  have hpsi : 0 < psi (M / rad x y) := psi_pos_of_nonneg hM hr
  set ψ4 := psi (M / rad x y) ^ 4
  have hψ4 : 0 < ψ4 := by positivity
  set S₀ : ℝ → ℝ := fun q => √(m ^ 2 + q ^ 2 / ψ4)
  have h1 : HasDerivAt (fun q : ℝ => m ^ 2 + q ^ 2 / ψ4) (2 * 0 / ψ4) 0 := by
    have hq2 : HasDerivAt (fun q : ℝ => q ^ 2) (2 * 0) 0 := by simpa using hasDerivAt_pow 2 (0 : ℝ)
    exact (hq2.div_const ψ4).const_add (m ^ 2)
  have hS : HasDerivAt S₀ 0 0 := by
    have hsqrt := h1.sqrt (by positivity)
    refine hsqrt.congr_deriv ?_
    simp
  have hS0 : S₀ 0 = m := by simp [S₀, Real.sqrt_sq hm.le]
  have hden0 : ψ4 * S₀ 0 ≠ 0 := by rw [hS0]; positivity
  have hfac : HasDerivAt (fun q => N (M / rad x y) / (ψ4 * S₀ q)) 0 0 := by
    have hmul := hS.const_mul ψ4
    have hdiv := (hasDerivAt_const (0 : ℝ) (N (M / rad x y))).div hmul hden0
    refine hdiv.congr_deriv ?_
    simp
  have hprod := hfac.mul (hasDerivAt_id (0 : ℝ))
  have hfun : (fun q => velY m M x y 0 q) =
      fun q => (N (M / rad x y) / (ψ4 * S₀ q)) * q := by
    funext q
    rw [velY_eq hm hM hr 0 q]
    simp [S₀, ψ4]
  rw [hfun]
  refine hprod.congr_deriv ?_
  simp only [id_eq, zero_mul, zero_add, hS0]
  ring

/-- Outside the horizon (`0 ≤ M < 2r`), the inertial masses read off from `∂²H_m/∂p²` and
`∂²H_m/∂q²` at rest both equal `m`. -/
theorem inertialMass_eq_mass {m M x y : ℝ} (hm : 0 < m) (hM : 0 ≤ M) (hr : 0 < rad x y)
    (hMr : M < 2 * rad x y) :
    inertialMassX m M x y = m ∧ inertialMassY m M x y = m := by
  have hN : 0 < N (M / rad x y) := N_pos_of_lt hM hr hMr
  have hpsi : 0 < psi (M / rad x y) := psi_pos_of_nonneg hM hr
  have hN0 : N (M / rad x y) ≠ 0 := hN.ne'
  have hpsi0 : psi (M / rad x y) ≠ 0 := hpsi.ne'
  have hm0 : m ≠ 0 := hm.ne'
  constructor
  · unfold inertialMassX
    rw [(hasDerivAt_velX_zero hm hM hr).deriv]
    field_simp
  · unfold inertialMassY
    rw [(hasDerivAt_velY_zero hm hM hr).deriv]
    field_simp

/-! ## Exact and small-`p` momentum–velocity relation -/

/-- Exact momentum–velocity relation in terms of `(velX, velY)` outside the horizon:
`p = (m ψ⁴ / N) · velX / √(1 - ψ⁴ (velX² + velY²) / N²)` (and likewise for `q`, `velY`). -/
theorem momentum_eq_exact {m M x y : ℝ} (hm : 0 < m) (hM : 0 ≤ M) (hr : 0 < rad x y)
    (hMr : M < 2 * rad x y) (p q : ℝ) :
    let N₀ := N (M / rad x y)
    let ψ := psi (M / rad x y)
    let vx := velX m M x y p q
    let vy := velY m M x y p q
    ψ ^ 4 * (vx ^ 2 + vy ^ 2) / N₀ ^ 2 < 1 ∧
    p = (m * ψ ^ 4 / N₀) * vx / √(1 - ψ ^ 4 * (vx ^ 2 + vy ^ 2) / N₀ ^ 2) ∧
    q = (m * ψ ^ 4 / N₀) * vy / √(1 - ψ ^ 4 * (vx ^ 2 + vy ^ 2) / N₀ ^ 2) := by
  intro N₀ ψ vx vy
  have hN : 0 < N₀ := N_pos_of_lt hM hr hMr
  have hpsi : 0 < ψ := psi_pos_of_nonneg hM hr
  set S := √(m ^ 2 + (p ^ 2 + q ^ 2) / ψ ^ 4)
  have hS_pos : 0 < S := Real.sqrt_pos.2 (by positivity)
  have hS_sq : S ^ 2 = m ^ 2 + (p ^ 2 + q ^ 2) / ψ ^ 4 := Real.sq_sqrt (by positivity)
  have hvx : vx = (N₀ / (ψ ^ 4 * S)) * p := velX_eq hm hM hr p q
  have hvy : vy = (N₀ / (ψ ^ 4 * S)) * q := velY_eq hm hM hr p q
  have hv2 : ψ ^ 4 * (vx ^ 2 + vy ^ 2) / N₀ ^ 2 = ((p ^ 2 + q ^ 2) / ψ ^ 4) / S ^ 2 := by
    rw [hvx, hvy]
    have hN0 : N₀ ≠ 0 := hN.ne'
    have hψ0 : ψ ≠ 0 := hpsi.ne'
    have hS0 : S ≠ 0 := hS_pos.ne'
    field_simp
  have h1v : 1 - ψ ^ 4 * (vx ^ 2 + vy ^ 2) / N₀ ^ 2 = m ^ 2 / S ^ 2 := by
    rw [hv2, hS_sq]
    have hS0 : S ≠ 0 := hS_pos.ne'
    have hψ0 : ψ ≠ 0 := hpsi.ne'
    have hden : m ^ 2 + (p ^ 2 + q ^ 2) / ψ ^ 4 ≠ 0 := by positivity
    field_simp
    ring
  have h1v_pos : 0 < 1 - ψ ^ 4 * (vx ^ 2 + vy ^ 2) / N₀ ^ 2 := by
    rw [h1v]
    positivity
  have hsqrt : √(1 - ψ ^ 4 * (vx ^ 2 + vy ^ 2) / N₀ ^ 2) = m / S := by
    rw [h1v, Real.sqrt_div (by positivity), Real.sqrt_sq hm.le, Real.sqrt_sq hS_pos.le]
  refine ⟨by linarith, ?_, ?_⟩
  · rw [hsqrt, hvx]
    have hN0 : N₀ ≠ 0 := hN.ne'
    have hψ0 : ψ ≠ 0 := hpsi.ne'
    have hS0 : S ≠ 0 := hS_pos.ne'
    have hm0 : m ≠ 0 := hm.ne'
    field_simp
  · rw [hsqrt, hvy]
    have hN0 : N₀ ≠ 0 := hN.ne'
    have hψ0 : ψ ≠ 0 := hpsi.ne'
    have hS0 : S ≠ 0 := hS_pos.ne'
    have hm0 : m ≠ 0 := hm.ne'
    field_simp

/-- Small-`p` momentum–velocity relation `p = m ψ⁴ v / N + O(|p|³)` and forward velocity relation
`v = (N / (m ψ⁴)) p + O(|p|³)`, with exact cubic remainders valid for all `p, q : ℝ`. -/
theorem momentum_velocity_small_p {m M x y : ℝ} (hm : 0 < m) (hM : 0 ≤ M) (hr : 0 < rad x y)
    (hMr : M < 2 * rad x y) (p q : ℝ) :
    let N₀ := N (M / rad x y)
    let ψ := psi (M / rad x y)
    let vx := velX m M x y p q
    let vy := velY m M x y p q
    |p - (m * ψ ^ 4 / N₀) * vx| ≤ |p| * (p ^ 2 + q ^ 2) / (2 * m ^ 2 * ψ ^ 4) ∧
    |q - (m * ψ ^ 4 / N₀) * vy| ≤ |q| * (p ^ 2 + q ^ 2) / (2 * m ^ 2 * ψ ^ 4) ∧
    |vx - (N₀ / (m * ψ ^ 4)) * p| ≤ N₀ * |p| * (p ^ 2 + q ^ 2) / (2 * m ^ 3 * ψ ^ 8) ∧
    |vy - (N₀ / (m * ψ ^ 4)) * q| ≤ N₀ * |q| * (p ^ 2 + q ^ 2) / (2 * m ^ 3 * ψ ^ 8) := by
  intro N₀ ψ vx vy
  have hN : 0 < N₀ := N_pos_of_lt hM hr hMr
  have hpsi : 0 < ψ := psi_pos_of_nonneg hM hr
  set S := √(m ^ 2 + (p ^ 2 + q ^ 2) / ψ ^ 4)
  have hm_le_S : m ≤ S := by
    calc m = √(m ^ 2) := (Real.sqrt_sq hm.le).symm
      _ ≤ S := Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))
  have hS_pos : 0 < S := lt_of_lt_of_le hm hm_le_S
  have hSm_pos : 0 < S + m := by linarith
  have hS_sq : S ^ 2 = m ^ 2 + (p ^ 2 + q ^ 2) / ψ ^ 4 := Real.sq_sqrt (by positivity)
  have hdiff : S - m = (p ^ 2 + q ^ 2) / (ψ ^ 4 * (S + m)) := by
    have h1 : (S - m) * (S + m) = (p ^ 2 + q ^ 2) / ψ ^ 4 := by
      calc (S - m) * (S + m) = S ^ 2 - m ^ 2 := by ring
        _ = (p ^ 2 + q ^ 2) / ψ ^ 4 := by linarith [hS_sq]
    have hψ0 : ψ ≠ 0 := hpsi.ne'
    have hSm0 : S + m ≠ 0 := hSm_pos.ne'
    rw [eq_div_iff (mul_ne_zero (pow_ne_zero 4 hψ0) hSm0)]
    calc (S - m) * (ψ ^ 4 * (S + m)) = ((S - m) * (S + m)) * ψ ^ 4 := by ring
      _ = ((p ^ 2 + q ^ 2) / ψ ^ 4) * ψ ^ 4 := by rw [h1]
      _ = p ^ 2 + q ^ 2 := by field_simp
  have hvx : vx = (N₀ / (ψ ^ 4 * S)) * p := velX_eq hm hM hr p q
  have hvy : vy = (N₀ / (ψ ^ 4 * S)) * q := velY_eq hm hM hr p q
  have hden_p : 2 * m ^ 2 * ψ ^ 4 ≤ ψ ^ 4 * S * (S + m) := by
    have h1 : 2 * m ^ 2 ≤ S * (S + m) := by nlinarith
    have hψ4 : 0 ≤ ψ ^ 4 := by positivity
    nlinarith
  have hden_v : 2 * m ^ 3 * ψ ^ 8 ≤ ψ ^ 8 * m * S * (S + m) := by
    have h1 : 2 * m ^ 2 ≤ S * (S + m) := by nlinarith
    have hmψ8 : 0 ≤ m * ψ ^ 8 := by positivity
    nlinarith
  have hp_rem : p - (m * ψ ^ 4 / N₀) * vx = p * (p ^ 2 + q ^ 2) / (ψ ^ 4 * S * (S + m)) := by
    rw [hvx]
    have hN0 : N₀ ≠ 0 := hN.ne'
    have hψ0 : ψ ≠ 0 := hpsi.ne'
    have hS0 : S ≠ 0 := hS_pos.ne'
    have hSm0 : S + m ≠ 0 := hSm_pos.ne'
    calc p - (m * ψ ^ 4 / N₀) * ((N₀ / (ψ ^ 4 * S)) * p)
        = p * (S - m) / S := by field_simp
      _ = p * ((p ^ 2 + q ^ 2) / (ψ ^ 4 * (S + m))) / S := by rw [hdiff]
      _ = p * (p ^ 2 + q ^ 2) / (ψ ^ 4 * S * (S + m)) := by field_simp
  have hq_rem : q - (m * ψ ^ 4 / N₀) * vy = q * (p ^ 2 + q ^ 2) / (ψ ^ 4 * S * (S + m)) := by
    rw [hvy]
    have hN0 : N₀ ≠ 0 := hN.ne'
    have hψ0 : ψ ≠ 0 := hpsi.ne'
    have hS0 : S ≠ 0 := hS_pos.ne'
    have hSm0 : S + m ≠ 0 := hSm_pos.ne'
    calc q - (m * ψ ^ 4 / N₀) * ((N₀ / (ψ ^ 4 * S)) * q)
        = q * (S - m) / S := by field_simp
      _ = q * ((p ^ 2 + q ^ 2) / (ψ ^ 4 * (S + m))) / S := by rw [hdiff]
      _ = q * (p ^ 2 + q ^ 2) / (ψ ^ 4 * S * (S + m)) := by field_simp
  have hvx_rem : vx - (N₀ / (m * ψ ^ 4)) * p =
      -(N₀ * p * (p ^ 2 + q ^ 2)) / (ψ ^ 8 * m * S * (S + m)) := by
    rw [hvx]
    have hψ0 : ψ ≠ 0 := hpsi.ne'
    have hS0 : S ≠ 0 := hS_pos.ne'
    have hm0 : m ≠ 0 := hm.ne'
    have hSm0 : S + m ≠ 0 := hSm_pos.ne'
    calc (N₀ / (ψ ^ 4 * S)) * p - (N₀ / (m * ψ ^ 4)) * p
        = -(N₀ * p * (S - m)) / (ψ ^ 4 * m * S) := by field_simp; ring
      _ = -(N₀ * p * ((p ^ 2 + q ^ 2) / (ψ ^ 4 * (S + m)))) / (ψ ^ 4 * m * S) := by rw [hdiff]
      _ = -(N₀ * p * (p ^ 2 + q ^ 2)) / (ψ ^ 8 * m * S * (S + m)) := by field_simp
  have hvy_rem : vy - (N₀ / (m * ψ ^ 4)) * q =
      -(N₀ * q * (p ^ 2 + q ^ 2)) / (ψ ^ 8 * m * S * (S + m)) := by
    rw [hvy]
    have hψ0 : ψ ≠ 0 := hpsi.ne'
    have hS0 : S ≠ 0 := hS_pos.ne'
    have hm0 : m ≠ 0 := hm.ne'
    have hSm0 : S + m ≠ 0 := hSm_pos.ne'
    calc (N₀ / (ψ ^ 4 * S)) * q - (N₀ / (m * ψ ^ 4)) * q
        = -(N₀ * q * (S - m)) / (ψ ^ 4 * m * S) := by field_simp; ring
      _ = -(N₀ * q * ((p ^ 2 + q ^ 2) / (ψ ^ 4 * (S + m)))) / (ψ ^ 4 * m * S) := by rw [hdiff]
      _ = -(N₀ * q * (p ^ 2 + q ^ 2)) / (ψ ^ 8 * m * S * (S + m)) := by field_simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hp_rem, abs_div, abs_mul, abs_of_nonneg (by positivity : 0 ≤ p ^ 2 + q ^ 2),
      abs_of_pos (by positivity : 0 < ψ ^ 4 * S * (S + m))]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden_p
  · rw [hq_rem, abs_div, abs_mul, abs_of_nonneg (by positivity : 0 ≤ p ^ 2 + q ^ 2),
      abs_of_pos (by positivity : 0 < ψ ^ 4 * S * (S + m))]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden_p
  · rw [hvx_rem, abs_div, abs_neg, abs_mul, abs_mul, abs_of_pos hN,
      abs_of_nonneg (by positivity : 0 ≤ p ^ 2 + q ^ 2),
      abs_of_pos (by positivity : 0 < ψ ^ 8 * m * S * (S + m))]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden_v
  · rw [hvy_rem, abs_div, abs_neg, abs_mul, abs_mul, abs_of_pos hN,
      abs_of_nonneg (by positivity : 0 ≤ p ^ 2 + q ^ 2),
      abs_of_pos (by positivity : 0 < ψ ^ 8 * m * S * (S + m))]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden_v

/-- Velocity-side small-`v` remainder for `p = m ψ⁴ v / N + O(|v|³)`: whenever the squared local
speed `ψ⁴ (velX² + velY²) / N² ≤ 3/4`,
`|p - (m ψ⁴ / N) · velX| ≤ (4/3) · (m ψ⁸ / N³) · |velX| · (velX² + velY²)` (and likewise for `q`). -/
theorem momentum_velocity_small_v {m M x y : ℝ} (hm : 0 < m) (hM : 0 ≤ M) (hr : 0 < rad x y)
    (hMr : M < 2 * rad x y) (p q : ℝ)
    (hv_small : psi (M / rad x y) ^ 4 * (velX m M x y p q ^ 2 + velY m M x y p q ^ 2) /
      N (M / rad x y) ^ 2 ≤ 3 / 4) :
    let N₀ := N (M / rad x y)
    let ψ := psi (M / rad x y)
    let vx := velX m M x y p q
    let vy := velY m M x y p q
    |p - (m * ψ ^ 4 / N₀) * vx| ≤
      (4 / 3) * (m * ψ ^ 8 / N₀ ^ 3) * |vx| * (vx ^ 2 + vy ^ 2) ∧
    |q - (m * ψ ^ 4 / N₀) * vy| ≤
      (4 / 3) * (m * ψ ^ 8 / N₀ ^ 3) * |vy| * (vx ^ 2 + vy ^ 2) := by
  intro N₀ ψ vx vy
  have hN : 0 < N₀ := N_pos_of_lt hM hr hMr
  have hpsi : 0 < ψ := psi_pos_of_nonneg hM hr
  obtain ⟨hv_lt, hp_ex, hq_ex⟩ := momentum_eq_exact hm hM hr hMr p q
  set vSq := ψ ^ 4 * (vx ^ 2 + vy ^ 2) / N₀ ^ 2
  set w := √(1 - vSq)
  have hw_sq : w ^ 2 = 1 - vSq := Real.sq_sqrt (by linarith)
  have hw_ge : 1 / 2 ≤ w := by
    have : (1 / 2 : ℝ) ^ 2 ≤ 1 - vSq := by linarith [hv_small]
    calc (1 / 2 : ℝ) = √((1 / 2 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ w := Real.sqrt_le_sqrt this
  have hw_pos : 0 < w := by linarith
  have hw_le : w ≤ 1 := by
    have hvSq_nn : 0 ≤ vSq := by positivity
    calc w ≤ √1 := Real.sqrt_le_sqrt (by linarith)
      _ = 1 := Real.sqrt_one
  have hrem_fac : 1 / w - 1 = vSq / (w * (1 + w)) := by
    have h1 : 1 - w ^ 2 = vSq := by linarith [hw_sq]
    have hw0 : w ≠ 0 := hw_pos.ne'
    have hw1 : 1 + w ≠ 0 := by linarith
    rw [eq_div_iff (mul_ne_zero hw0 hw1)]
    calc (1 / w - 1) * (w * (1 + w)) = 1 - w ^ 2 := by field_simp; ring
      _ = vSq := h1
  have hfac_bound : |1 / w - 1| ≤ (4 / 3) * vSq := by
    have hnn : 0 ≤ 1 / w - 1 := by
      rw [hrem_fac]
      exact div_nonneg (by positivity) (by positivity)
    rw [abs_of_nonneg hnn, hrem_fac]
    have hden : (3 / 4 : ℝ) ≤ w * (1 + w) := by nlinarith
    rw [div_le_iff₀ (by positivity)]
    have hvSq_nn : 0 ≤ vSq := by positivity
    nlinarith
  have hp_id : p - (m * ψ ^ 4 / N₀) * vx = (m * ψ ^ 4 / N₀) * vx * (1 / w - 1) := by
    conv_lhs => rw [hp_ex]
    ring
  have hq_id : q - (m * ψ ^ 4 / N₀) * vy = (m * ψ ^ 4 / N₀) * vy * (1 / w - 1) := by
    conv_lhs => rw [hq_ex]
    ring
  have hcoeff_nn : 0 ≤ m * ψ ^ 4 / N₀ := by positivity
  constructor
  · rw [hp_id, abs_mul, abs_mul, abs_of_nonneg hcoeff_nn]
    calc (m * ψ ^ 4 / N₀) * |vx| * |1 / w - 1|
        ≤ (m * ψ ^ 4 / N₀) * |vx| * ((4 / 3) * vSq) :=
          mul_le_mul_of_nonneg_left hfac_bound (by positivity)
      _ = (4 / 3) * (m * ψ ^ 8 / N₀ ^ 3) * |vx| * (vx ^ 2 + vy ^ 2) := by
          dsimp only [vSq]; ring
  · rw [hq_id, abs_mul, abs_mul, abs_of_nonneg hcoeff_nn]
    calc (m * ψ ^ 4 / N₀) * |vy| * |1 / w - 1|
        ≤ (m * ψ ^ 4 / N₀) * |vy| * ((4 / 3) * vSq) :=
          mul_le_mul_of_nonneg_left hfac_bound (by positivity)
      _ = (4 / 3) * (m * ψ ^ 8 / N₀ ^ 3) * |vy| * (vx ^ 2 + vy ^ 2) := by
          dsimp only [vSq]; ring

/-! ## Collecting theorem: `weight_equals_inertia` -/

/-- **Passive weight equals inertia for `GP.towerH` with mass `m` (`CRY-160`, `CRY-103`).**
For `H_m = GP.towerH (fun s => √(m² + s²)) M` (`HP m M`), every positive particle mass `m > 0`,
source mass `M > 0`, and point `(x, y)` outside the horizon (`0 < rad x y`, `M < 2 · rad x y`):
1. The rest force `-∂H_m/∂x, -∂H_m/∂y` at `(p, q) = (0, 0)` equals `m` times the place-only
   field `-grad N`, and `passiveWeight m M x y = m`.
2. From the velocity derivatives `velX = ∂H_m/∂p`, `velY = ∂H_m/∂q` of the same `H_m`,
   `∂²H_m/∂p²|_{0,0} = ∂²H_m/∂q²|_{0,0} = N(M/r) / (m · ψ(M/r)⁴)`, so both
   `inertialMassX m M x y` and `inertialMassY m M x y` equal `m`.
3. For all `(p, q)`, `p = (m ψ⁴ / N) · velX + O(|p|³)` with explicit remainder
   `|p - (m ψ⁴ / N) · velX| ≤ |p| (p² + q²) / (2 m² ψ⁴)` (and likewise for `q`, `velY`).
4. `passiveWeight / inertialMass = 1` for every `m > 0`, and the radial acceleration product
   `restForceRad * (∂²H_m/∂p²|_{0,0}) = -(N(M/r) · (4M / (2r + M)²) / ψ(M/r)⁴)` is
   independent of `m`. -/
theorem weight_equals_inertia {m M x y : ℝ} (hm : 0 < m) (hM : 0 < M)
    (hr : 0 < rad x y) (hMr : M < 2 * rad x y) :
    restForceX m M x y = m * negGradNX M x y ∧
    restForceY m M x y = m * negGradNY M x y ∧
    restForceRad m M x y = m * negGradNRad M x y ∧
    passiveWeight m M x y = m ∧
    HasDerivAt (fun p => velX m M x y p 0) (N (M / rad x y) / (m * psi (M / rad x y) ^ 4)) 0 ∧
    HasDerivAt (fun q => velY m M x y 0 q) (N (M / rad x y) / (m * psi (M / rad x y) ^ 4)) 0 ∧
    inertialMassX m M x y = m ∧
    inertialMassY m M x y = m ∧
    passiveWeight m M x y / inertialMassX m M x y = 1 ∧
    passiveWeight m M x y / inertialMassY m M x y = 1 ∧
    restForceRad m M x y * deriv (fun p => velX m M x y p 0) 0 =
      -(N (M / rad x y) * (4 * M / (2 * rad x y + M) ^ 2) / psi (M / rad x y) ^ 4) ∧
    (∀ p q : ℝ,
      |p - (m * psi (M / rad x y) ^ 4 / N (M / rad x y)) * velX m M x y p q| ≤
        |p| * (p ^ 2 + q ^ 2) / (2 * m ^ 2 * psi (M / rad x y) ^ 4) ∧
      |q - (m * psi (M / rad x y) ^ 4 / N (M / rad x y)) * velY m M x y p q| ≤
        |q| * (p ^ 2 + q ^ 2) / (2 * m ^ 2 * psi (M / rad x y) ^ 4)) := by
  obtain ⟨hfx, hfy, hfr⟩ := restForce_eq_mul_negGradN hm hM.le hr
  obtain ⟨hw, -, -⟩ := passiveWeight_eq_mass hm hM hr
  have hdvx := hasDerivAt_velX_zero hm hM.le hr
  have hdvy := hasDerivAt_velY_zero hm hM.le hr
  obtain ⟨hix, hiy⟩ := inertialMass_eq_mass hm hM.le hr hMr
  refine ⟨hfx, hfy, hfr, hw, hdvx, hdvy, hix, hiy, ?_, ?_, ?_, ?_⟩
  · rw [hw, hix, div_self hm.ne']
  · rw [hw, hiy, div_self hm.ne']
  · rw [hfr, negGradNRad_eq hM.le hr, hdvx.deriv]
    have hm0 : m ≠ 0 := hm.ne'
    have hpsi0 : psi (M / rad x y) ≠ 0 := (psi_pos_of_nonneg hM.le hr).ne'
    field_simp
  · intro p q
    obtain ⟨hp, hq, -, -⟩ := momentum_velocity_small_p hm hM.le hr hMr p q
    exact ⟨hp, hq⟩

end

end Mixed.Gravity.WeightEqualsInertia

#print axioms Mixed.Gravity.WeightEqualsInertia.weight_equals_inertia
