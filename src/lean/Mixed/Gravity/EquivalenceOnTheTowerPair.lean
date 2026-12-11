import Mathlib
import Physics.SpaceTime.DiracOnThePair
import Physics.Masses.ThreeFamiliesOneClock
import Physics.Gravity.GravityTests
import Mixed.Gravity.GravityPremisesOnTheTower

/-!
# The equivalence principle on the model's pair and ray Hamiltonian

**Records:** CRY-745
**Shows:**
- **Part (i) — Universality of the rest-phase response on the model's own 16×16 pair.**
- `Kp_mul_U0`: `DP.Kp * DP.U0 = DP.U0 * DP.Kp` on `Matrix DP.P16 DP.P16 ℝ`, proved from `RH.T2_Rev`, `RH.T2_S8`, `CT.Rev` commuting with `CT.S8` (`Rev_mul_S8`), and `RH.T1 = -(S8 * T2)`. Also `Utick_zero_eq_U0`: `DP.Utick 1 0 1 0 1 0 = DP.U0`.
- Instantiating `TF.three_families_one_clock` with `K j := DP.Kp` and `U₀ j := DP.U0` (the SAME pair matrices for all three sectors `j : Fin 3`, differing only by the mass coupling `m * σ j` rather than abstract commuting copies): for any dealing word `l` with `p = N(Φ) * n` acting ticks, `word DP.Kp DP.U0 (m * σ j) l =.
- **Part (ii) — Weak equivalence principle in free fall from `GP.chain H`.**
- For ANY mass `m' > 0`, source mass `M ≥ 0`, and any trajectory `(X, Y, P, Q)` solving Hamilton's equations for `GP.chain H (fun p => √(m' ^ 2 + p ^ 2)) M` in a neighbourhood of `t₀`, at rest (`P t₀ = 0`, `Q t₀ = 0`) at positive radius `r₀ = rad (X t₀) (Y t₀) > 0`: `dr/dt(t₀) = 0` and `d²r/dt²(t₀) = -(N (M / r₀) *.
**Does not show:**
- In (i): `h1 : -2 < Φ`, `h2 : Φ < 2`, and the dealing hypothesis `hq : (l.count true : ℝ) = N Φ * l.length` (the meeting acts only at advancing events, exact dealing at the clock frequency `N(Φ)` of the two working rules `TR.N`, `TR.alpha`, `TR.omega`).
- In (ii): `hm' : 0 < m'`, `hM : 0 ≤ M`, `hr₀ : 0 < rad (X t₀) (Y t₀)`, at rest `hP₀ : P t₀ = 0`, `hQ₀ : Q t₀ = 0`, and Hamilton's equations `hX, hY, hP, hQ` for `GP.chain H (fun s => √(m' ^ 2 + s ^ 2)) M` near `t₀` (encoding STEP and "the clock is the potential" through `GP.chain H`, `TR.N`, `TR.psi`).
- That the meeting acts only at advancing events, exact dealing, or `q = N(Φ)` (`ThreeFamiliesOneClock` NOT-shown list);
- That a body follows Hamilton's equations of `GP.chain H`, or that the shares carry `U = M / r` (`Gravity Premises On The chain` and `TwoRulesGiveSchwarzschild` NOT-shown lists);
**Rests on:** none (mathematics only)
-/

namespace Mixed.Gravity.EquivalenceOnTheTowerPair

open Matrix Filter Topology Real
open Physics.SpaceTime.CombinedTick
open Physics.Matter.RightHandIsBackward
open Physics.Matter.RealMeeting
open Physics.SpaceTime.DiracOnThePair
open Physics.Gravity.TwoRulesGiveSchwarzschild
open Physics.Masses.ThreeFamiliesOneClock
open Physics.Gravity.GravityTests
open Mixed.Gravity.GravityPremisesOnTheTower
open TopDown.Statics.Light.LightBending

noncomputable section

/-! ### Part (i): Commutation `Kp * U0 = U0 * Kp` and `three_families_one_clock` on the pair -/

theorem Rev_mul_S8 : Rev * S8 = S8 * Rev := by
  have h1 : Rev * S8 = (1 / 4 : ℝ) • (Rev * J8) - Rev := by
    simp [S8, Matrix.mul_sub]
  have h2 : S8 * Rev = (1 / 4 : ℝ) • (J8 * Rev) - Rev := by
    simp [S8, Matrix.sub_mul]
  rw [h1, h2, Rev_J8, J8_Rev]

theorem T1_comm_Rev_S8 : T1 * (Rev * S8) = (Rev * S8) * T1 := by
  rw [T1, Matrix.neg_mul, Matrix.mul_neg]
  congr 1
  calc S8 * T2 * (Rev * S8)
      = S8 * (T2 * Rev) * S8 := by simp only [Matrix.mul_assoc]
    _ = S8 * (Rev * T2) * S8 := by rw [T2_Rev]
    _ = (S8 * Rev) * (T2 * S8) := by simp only [Matrix.mul_assoc]
    _ = (Rev * S8) * (S8 * T2) := by rw [Rev_mul_S8, T2_S8]

theorem Rev_S8_transpose : (Rev * S8)ᵀ = Rev * S8 := by
  rw [Matrix.transpose_mul, S8_symm, Rev_transpose, Rev_mul_S8]

theorem Kp_mul_U0 : Kp * U0 = U0 * Kp := by
  have hconj : T1 * (Rev * S8) * T1ᵀ = (Rev * S8)ᵀ := by
    rw [T1_comm_Rev_S8, Matrix.mul_assoc, T1_orth.1, Matrix.mul_one, Rev_S8_transpose]
  have h := pairK_inverts T1 (Rev * S8) (Rev * S8) T1_orth.2 T1_orth.1 hconj
  have hU0t : (pairU (Rev * S8) (Rev * S8))ᵀ = pairU (Rev * S8) (Rev * S8) := by
    rw [pairU_transpose, Rev_S8_transpose]
  change Kp * U0 = (pairU (Rev * S8) (Rev * S8))ᵀ * Kp at h
  rwa [hU0t] at h

theorem Utick_zero_eq_U0 : Utick 1 0 1 0 1 0 = U0 := by
  have h := (axis_exact 1 0).1
  simpa using h

/-! ### Part (ii): Free fall of `GP.towerH` with `E(p) = √(m² + p²)` at `p = 0` -/

private theorem towerH_rel_eq (m M x y p q : ℝ) :
    towerH (fun s => √(m ^ 2 + s ^ 2)) M x y p q =
      N (M / rad x y) * √(m ^ 2 + (p ^ 2 + q ^ 2) / psi (M / rad x y) ^ 4) := by
  unfold towerH
  dsimp only
  congr 2
  unfold rad
  rw [div_pow, Real.sq_sqrt (by positivity), ← pow_mul]

private theorem psi_pos_of_nonneg {M r : ℝ} (hM : 0 ≤ M) (hr : 0 < r) :
    0 < psi (M / r) := by
  rw [psi_form]
  have : 0 ≤ M / r := by positivity
  linarith

private theorem hasDerivAt_towerH_P {m M x y p q : ℝ} (hm : 0 < m) (hM : 0 ≤ M)
    (hr : 0 < rad x y) :
    HasDerivAt (fun p' => towerH (fun s => √(m ^ 2 + s ^ 2)) M x y p' q)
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
  have hfun : (fun p' => towerH (fun s => √(m ^ 2 + s ^ 2)) M x y p' q) =
      (fun p' => N (M / rad x y) * √(m ^ 2 + (p' ^ 2 + q ^ 2) / ψ4)) := by
    funext p'; exact towerH_rel_eq m M x y p' q
  rw [hfun]
  refine h2.congr_deriv ?_
  have hS : √(m ^ 2 + (p ^ 2 + q ^ 2) / ψ4) ≠ 0 := (Real.sqrt_pos.2 hg).ne'
  field_simp

private theorem hasDerivAt_towerH_Q {m M x y p q : ℝ} (hm : 0 < m) (hM : 0 ≤ M)
    (hr : 0 < rad x y) :
    HasDerivAt (fun q' => towerH (fun s => √(m ^ 2 + s ^ 2)) M x y p q')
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
  have hfun : (fun q' => towerH (fun s => √(m ^ 2 + s ^ 2)) M x y p q') =
      (fun q' => N (M / rad x y) * √(m ^ 2 + (p ^ 2 + q' ^ 2) / ψ4)) := by
    funext q'; exact towerH_rel_eq m M x y p q'
  rw [hfun]
  refine h2.congr_deriv ?_
  have hS : √(m ^ 2 + (p ^ 2 + q ^ 2) / ψ4) ≠ 0 := (Real.sqrt_pos.2 hg).ne'
  field_simp

private theorem hasDerivAt_rad_left {x y : ℝ} (hr : 0 < rad x y) :
    HasDerivAt (fun x' => rad x' y) (x / rad x y) x := by
  have hxy : 0 < x ^ 2 + y ^ 2 := by
    by_contra hcon
    push Not at hcon
    have h0 : rad x y = 0 := by unfold rad; exact Real.sqrt_eq_zero_of_nonpos hcon
    linarith
  have h1 : HasDerivAt (fun x' : ℝ => x' ^ 2 + y ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).add_const (y ^ 2)
  have h2 := h1.sqrt hxy.ne'
  change HasDerivAt (fun x' => rad x' y) _ x at h2
  refine h2.congr_deriv ?_
  have hr0 : rad x y ≠ 0 := hr.ne'
  unfold rad at hr0 ⊢
  field_simp

private theorem hasDerivAt_rad_right {x y : ℝ} (hr : 0 < rad x y) :
    HasDerivAt (fun y' => rad x y') (y / rad x y) y := by
  have hxy : 0 < x ^ 2 + y ^ 2 := by
    by_contra hcon
    push Not at hcon
    have h0 : rad x y = 0 := by unfold rad; exact Real.sqrt_eq_zero_of_nonpos hcon
    linarith
  have h1 : HasDerivAt (fun y' : ℝ => x ^ 2 + y' ^ 2) (2 * y) y := by
    simpa using (hasDerivAt_pow 2 y).const_add (x ^ 2)
  have h2 := h1.sqrt hxy.ne'
  change HasDerivAt (fun y' => rad x y') _ y at h2
  refine h2.congr_deriv ?_
  have hr0 : rad x y ≠ 0 := hr.ne'
  unfold rad at hr0 ⊢
  field_simp

private theorem hasDerivAt_towerH_X_rest {m M x y : ℝ} (hm : 0 < m) (hM : 0 ≤ M)
    (hr : 0 < rad x y) :
    HasDerivAt (fun x' => towerH (fun s => √(m ^ 2 + s ^ 2)) M x' y 0 0)
      (m * (4 * M / (2 * rad x y + M) ^ 2) * (x / rad x y)) x := by
  have hfun : (fun x' => towerH (fun s => √(m ^ 2 + s ^ 2)) M x' y 0 0) =
      (fun x' => N (M / rad x' y) * m) := by
    funext x'
    rw [towerH_rel_eq]
    simp [Real.sqrt_sq hm.le]
  rw [hfun]
  have hN := hasDerivAt_N_radial M (rad x y) hM hr
  have hrad := hasDerivAt_rad_left hr
  have hcomp := (hN.comp x hrad).mul_const m
  refine hcomp.congr_deriv ?_
  ring

private theorem hasDerivAt_towerH_Y_rest {m M x y : ℝ} (hm : 0 < m) (hM : 0 ≤ M)
    (hr : 0 < rad x y) :
    HasDerivAt (fun y' => towerH (fun s => √(m ^ 2 + s ^ 2)) M x y' 0 0)
      (m * (4 * M / (2 * rad x y + M) ^ 2) * (y / rad x y)) y := by
  have hfun : (fun y' => towerH (fun s => √(m ^ 2 + s ^ 2)) M x y' 0 0) =
      (fun y' => N (M / rad x y') * m) := by
    funext y'
    rw [towerH_rel_eq]
    simp [Real.sqrt_sq hm.le]
  rw [hfun]
  have hN := hasDerivAt_N_radial M (rad x y) hM hr
  have hrad := hasDerivAt_rad_right hr
  have hcomp := (hN.comp y hrad).mul_const m
  refine hcomp.congr_deriv ?_
  ring

private theorem rad_pos_of_sq_pos {x y : ℝ} (h : 0 < x ^ 2 + y ^ 2) : 0 < rad x y :=
  Real.sqrt_pos.2 h

private theorem sq_pos_of_rad_pos {x y : ℝ} (h : 0 < rad x y) : 0 < x ^ 2 + y ^ 2 := by
  by_contra hcon
  push Not at hcon
  have h0 : rad x y = 0 := by unfold rad; exact Real.sqrt_eq_zero_of_nonpos hcon
  linarith

private theorem free_fall_on_towerH {m M : ℝ} (hm : 0 < m) (hM : 0 ≤ M)
    (X Y P Q : ℝ → ℝ) (t₀ : ℝ)
    (hr₀ : 0 < rad (X t₀) (Y t₀)) (hP₀ : P t₀ = 0) (hQ₀ : Q t₀ = 0)
    (hX : ∀ᶠ t in 𝓝 t₀, HasDerivAt X
      (deriv (fun p => towerH (fun s => √(m ^ 2 + s ^ 2)) M (X t) (Y t) p (Q t)) (P t)) t)
    (hY : ∀ᶠ t in 𝓝 t₀, HasDerivAt Y
      (deriv (fun q => towerH (fun s => √(m ^ 2 + s ^ 2)) M (X t) (Y t) (P t) q) (Q t)) t)
    (hP : ∀ᶠ t in 𝓝 t₀, HasDerivAt P
      (-deriv (fun x => towerH (fun s => √(m ^ 2 + s ^ 2)) M x (Y t) (P t) (Q t)) (X t)) t)
    (hQ : ∀ᶠ t in 𝓝 t₀, HasDerivAt Q
      (-deriv (fun y => towerH (fun s => √(m ^ 2 + s ^ 2)) M (X t) y (P t) (Q t)) (Y t)) t) :
    let r₀ := rad (X t₀) (Y t₀)
    HasDerivAt (fun t => rad (X t) (Y t)) 0 t₀ ∧
    HasDerivAt (deriv (fun t => rad (X t) (Y t)))
      (-(N (M / r₀) * deriv (fun r => N (M / r)) r₀ / psi (M / r₀) ^ 4)) t₀ ∧
    -(N (M / r₀) * deriv (fun r => N (M / r)) r₀ / psi (M / r₀) ^ 4) =
      -(64 * M * r₀ ^ 4 * (2 * r₀ - M) / (2 * r₀ + M) ^ 7) ∧
    0 ≤ -(N (M / r₀) * deriv (fun r => N (M / r)) r₀ / psi (M / r₀) ^ 4) - (-M / r₀ ^ 2) ∧
    -(N (M / r₀) * deriv (fun r => N (M / r)) r₀ / psi (M / r₀) ^ 4) - (-M / r₀ ^ 2) ≤
      4 * M ^ 2 / r₀ ^ 3 := by
  intro r₀
  have hXt₀ := hX.self_of_nhds
  have hYt₀ := hY.self_of_nhds
  have hPt₀ := hP.self_of_nhds
  have hQt₀ := hQ.self_of_nhds
  have hdiffX : DifferentiableAt ℝ X t₀ := hXt₀.differentiableAt
  have hdiffY : DifferentiableAt ℝ Y t₀ := hYt₀.differentiableAt
  have hdiffP : DifferentiableAt ℝ P t₀ := hPt₀.differentiableAt
  have hdiffQ : DifferentiableAt ℝ Q t₀ := hQt₀.differentiableAt
  -- Positivity of r(t) in a neighbourhood of t₀
  have hr_ev : ∀ᶠ t in 𝓝 t₀, 0 < rad (X t) (Y t) := by
    have hc : ContinuousAt (fun t => X t ^ 2 + Y t ^ 2) t₀ :=
      (hdiffX.continuousAt.pow 2).add (hdiffY.continuousAt.pow 2)
    filter_upwards [hc.eventually (lt_mem_nhds (sq_pos_of_rad_pos hr₀))] with t ht
    exact rad_pos_of_sq_pos ht
  -- Derivatives of P and Q at t₀
  have hPX₀ : HasDerivAt P (-(m * (4 * M / (2 * r₀ + M) ^ 2) * (X t₀ / r₀))) t₀ := by
    have hd := (hasDerivAt_towerH_X_rest (y := Y t₀) hm hM hr₀).deriv
    rw [hP₀, hQ₀] at hPt₀
    rwa [hd] at hPt₀
  have hQY₀ : HasDerivAt Q (-(m * (4 * M / (2 * r₀ + M) ^ 2) * (Y t₀ / r₀))) t₀ := by
    have hd := (hasDerivAt_towerH_Y_rest (x := X t₀) hm hM hr₀).deriv
    rw [hP₀, hQ₀] at hQt₀
    rwa [hd] at hQt₀
  -- Define r(t) and the prefactor f(t)
  let r : ℝ → ℝ := fun t => rad (X t) (Y t)
  let S : ℝ → ℝ := fun t => √(m ^ 2 + (P t ^ 2 + Q t ^ 2) / psi (M / r t) ^ 4)
  let f : ℝ → ℝ := fun t => N (M / r t) / (psi (M / r t) ^ 4 * S t)
  -- Differentiability of r, N(M/r), psi(M/r), S, f at t₀
  have hr_deriv : HasDerivAt r ((X t₀ * deriv X t₀ + Y t₀ * deriv Y t₀) / r₀) t₀ := by
    have hsq : HasDerivAt (fun t => X t ^ 2 + Y t ^ 2)
        (2 * X t₀ * deriv X t₀ + 2 * Y t₀ * deriv Y t₀) t₀ := by
      have hx := hdiffX.hasDerivAt.pow 2
      have hy := hdiffY.hasDerivAt.pow 2
      convert hx.add hy using 1; ring
    have hsqrt := hsq.sqrt (sq_pos_of_rad_pos hr₀).ne'
    change HasDerivAt r _ t₀ at hsqrt
    refine hsqrt.congr_deriv ?_
    have hr₀_ne : r₀ ≠ 0 := hr₀.ne'
    change (2 * X t₀ * deriv X t₀ + 2 * Y t₀ * deriv Y t₀) / (2 * r₀) =
      (X t₀ * deriv X t₀ + Y t₀ * deriv Y t₀) / r₀
    field_simp
  have hdiff_r : DifferentiableAt ℝ r t₀ := hr_deriv.differentiableAt
  have hNr_deriv : HasDerivAt (fun t => N (M / r t))
      ((4 * M / (2 * r₀ + M) ^ 2) * deriv r t₀) t₀ := by
    have hN := hasDerivAt_N_radial M r₀ hM hr₀
    exact hN.comp t₀ hdiff_r.hasDerivAt
  have hdiff_N : DifferentiableAt ℝ (fun t => N (M / r t)) t₀ := hNr_deriv.differentiableAt
  have hdiff_psi : DifferentiableAt ℝ (fun t => psi (M / r t)) t₀ := by
    have : (fun t => psi (M / r t)) = fun t => 1 + M / (2 * r t) := by
      funext t; rw [psi_form]; ring
    rw [this]
    exact (differentiableAt_const 1).add
      ((differentiableAt_const M).div (hdiff_r.const_mul 2) (by positivity))
  have hpsi₀ : psi (M / r₀) ≠ 0 := (psi_pos_of_nonneg hM hr₀).ne'
  have hS_pos : 0 < m ^ 2 + (P t₀ ^ 2 + Q t₀ ^ 2) / psi (M / r₀) ^ 4 := by positivity
  have hdiff_S : DifferentiableAt ℝ S t₀ := by
    have hnum : DifferentiableAt ℝ (fun t => P t ^ 2 + Q t ^ 2) t₀ :=
      (hdiffP.pow 2).add (hdiffQ.pow 2)
    have hden : DifferentiableAt ℝ (fun t => psi (M / r t) ^ 4) t₀ := hdiff_psi.pow 4
    have hquot : DifferentiableAt ℝ (fun t => m ^ 2 + (P t ^ 2 + Q t ^ 2) / psi (M / r t) ^ 4) t₀ :=
      (differentiableAt_const _).add (hnum.div hden (pow_ne_zero 4 hpsi₀))
    exact hquot.sqrt hS_pos.ne'
  have hS₀ : S t₀ = m := by
    simp only [S, r, hP₀, hQ₀]
    have : (0 : ℝ) ^ 2 + 0 ^ 2 = 0 := by norm_num
    rw [this, zero_div, add_zero, Real.sqrt_sq hm.le]
  have hden_f₀ : psi (M / r₀) ^ 4 * S t₀ ≠ 0 := by rw [hS₀]; positivity
  have hdiff_f : DifferentiableAt ℝ f t₀ :=
    hdiff_N.div ((hdiff_psi.pow 4).mul hdiff_S) hden_f₀
  -- deriv X =ᶠ f * P and deriv Y =ᶠ f * Q near t₀
  have hdX_ev : deriv X =ᶠ[𝓝 t₀] (fun t => f t * P t) := by
    filter_upwards [hX, hr_ev] with t ht hrt
    rw [ht.deriv, (hasDerivAt_towerH_P hm hM hrt).deriv]
  have hdY_ev : deriv Y =ᶠ[𝓝 t₀] (fun t => f t * Q t) := by
    filter_upwards [hY, hr_ev] with t ht hrt
    rw [ht.deriv, (hasDerivAt_towerH_Q hm hM hrt).deriv]
  have hdX₀ : deriv X t₀ = 0 := by
    have := hdX_ev.self_of_nhds
    dsimp only at this
    rw [this, hP₀, mul_zero]
  have hdY₀ : deriv Y t₀ = 0 := by
    have := hdY_ev.self_of_nhds
    dsimp only at this
    rw [this, hQ₀, mul_zero]
  -- Second derivatives of X and Y at t₀
  have hddX : HasDerivAt (deriv X)
      (-(N (M / r₀) * (4 * M / (2 * r₀ + M) ^ 2) / psi (M / r₀) ^ 4) * (X t₀ / r₀)) t₀ := by
    have hm_ne : m ≠ 0 := hm.ne'
    have hmul := hdiff_f.hasDerivAt.mul hPX₀
    have hval : deriv f t₀ * P t₀ + f t₀ * -(m * (4 * M / (2 * r₀ + M) ^ 2) * (X t₀ / r₀)) =
        -(N (M / r₀) * (4 * M / (2 * r₀ + M) ^ 2) / psi (M / r₀) ^ 4) * (X t₀ / r₀) := by
      rw [hP₀, mul_zero, zero_add]
      change (N (M / r₀) / (psi (M / r₀) ^ 4 * S t₀)) *
        (-(m * (4 * M / (2 * r₀ + M) ^ 2) * (X t₀ / r₀))) = _
      rw [hS₀]
      field_simp
    rw [hval] at hmul
    exact hmul.congr_of_eventuallyEq hdX_ev
  have hddY : HasDerivAt (deriv Y)
      (-(N (M / r₀) * (4 * M / (2 * r₀ + M) ^ 2) / psi (M / r₀) ^ 4) * (Y t₀ / r₀)) t₀ := by
    have hm_ne : m ≠ 0 := hm.ne'
    have hmul := hdiff_f.hasDerivAt.mul hQY₀
    have hval : deriv f t₀ * Q t₀ + f t₀ * -(m * (4 * M / (2 * r₀ + M) ^ 2) * (Y t₀ / r₀)) =
        -(N (M / r₀) * (4 * M / (2 * r₀ + M) ^ 2) / psi (M / r₀) ^ 4) * (Y t₀ / r₀) := by
      rw [hQ₀, mul_zero, zero_add]
      change (N (M / r₀) / (psi (M / r₀) ^ 4 * S t₀)) *
        (-(m * (4 * M / (2 * r₀ + M) ^ 2) * (Y t₀ / r₀))) = _
      rw [hS₀]
      field_simp
    rw [hval] at hmul
    exact hmul.congr_of_eventuallyEq hdY_ev
  -- First derivative of r at t₀ and near t₀
  have hr₀_deriv : HasDerivAt r 0 t₀ := by
    have hval : (X t₀ * deriv X t₀ + Y t₀ * deriv Y t₀) / r₀ = 0 := by
      rw [hdX₀, hdY₀]; ring
    rwa [hval] at hr_deriv
  have hdr_ev : deriv r =ᶠ[𝓝 t₀] (fun t => (X t * deriv X t + Y t * deriv Y t) / r t) := by
    filter_upwards [hX, hY, hr_ev] with t hxt hyt hrt
    have hsq : HasDerivAt (fun s => X s ^ 2 + Y s ^ 2)
        (2 * X t * deriv X t + 2 * Y t * deriv Y t) t := by
      have hx := (hxt.congr_deriv hxt.deriv.symm).pow 2
      have hy := (hyt.congr_deriv hyt.deriv.symm).pow 2
      convert hx.add hy using 1; ring
    have hsqrt := hsq.sqrt (sq_pos_of_rad_pos hrt).ne'
    change HasDerivAt r _ t at hsqrt
    rw [hsqrt.deriv]
    have hrt_ne : r t ≠ 0 := hrt.ne'
    change (2 * X t * deriv X t + 2 * Y t * deriv Y t) / (2 * r t) =
      (X t * deriv X t + Y t * deriv Y t) / r t
    field_simp
  -- Second derivative of r at t₀
  set C := N (M / r₀) * (4 * M / (2 * r₀ + M) ^ 2) / psi (M / r₀) ^ 4
  have hdd_r : HasDerivAt (deriv r) (-C) t₀ := by
    have hX0 : HasDerivAt X 0 t₀ := by rw [← hdX₀]; exact hdiffX.hasDerivAt
    have hY0 : HasDerivAt Y 0 t₀ := by rw [← hdY₀]; exact hdiffY.hasDerivAt
    have hXdX := hX0.mul hddX
    have hYdY := hY0.mul hddY
    have hnum := hXdX.add hYdY
    have hquot := hnum.div hr₀_deriv hr₀.ne'
    have hnum0 : X t₀ * deriv X t₀ + Y t₀ * deriv Y t₀ = 0 := by rw [hdX₀, hdY₀]; ring
    have hr₀_sq : X t₀ ^ 2 + Y t₀ ^ 2 = r₀ ^ 2 := by
      change X t₀ ^ 2 + Y t₀ ^ 2 = (√(X t₀ ^ 2 + Y t₀ ^ 2)) ^ 2
      exact (Real.sq_sqrt (by positivity)).symm
    refine (hquot.congr_deriv ?_).congr_of_eventuallyEq hdr_ev
    have hr₀_ne : r₀ ≠ 0 := hr₀.ne'
    simp only [Pi.mul_apply, Pi.add_apply]
    change ((0 * deriv X t₀ + X t₀ * (-C * (X t₀ / r₀)) +
        (0 * deriv Y t₀ + Y t₀ * (-C * (Y t₀ / r₀)))) * r₀ -
        (X t₀ * deriv X t₀ + Y t₀ * deriv Y t₀) * 0) / r₀ ^ 2 = -C
    rw [hnum0]
    calc ((0 * deriv X t₀ + X t₀ * (-C * (X t₀ / r₀)) +
          (0 * deriv Y t₀ + Y t₀ * (-C * (Y t₀ / r₀)))) * r₀ - 0 * 0) / r₀ ^ 2
        = (-C * (X t₀ ^ 2 + Y t₀ ^ 2)) / r₀ ^ 2 := by field_simp; ring
      _ = (-C * r₀ ^ 2) / r₀ ^ 2 := by rw [hr₀_sq]
      _ = -C := by field_simp
  -- Rewrite C using GT.hasDerivAt_N_radial
  have hdN_eq : deriv (fun s => N (M / s)) r₀ = 4 * M / (2 * r₀ + M) ^ 2 :=
    (hasDerivAt_N_radial M r₀ hM hr₀).deriv
  have hC_eq : N (M / r₀) * deriv (fun s => N (M / s)) r₀ / psi (M / r₀) ^ 4 = C := by
    rw [hdN_eq]
  -- Closed form of -C and Newtonian bound
  have hN_eq : N (M / r₀) = (2 * r₀ - M) / (2 * r₀ + M) := by
    have hU : -2 < M / r₀ := by
      have : 0 ≤ M / r₀ := by positivity
      linarith
    rw [N_form hU]
    have hr₀_ne : r₀ ≠ 0 := hr₀.ne'
    have hd1 : 2 * r₀ + M ≠ 0 := by positivity
    field_simp
  have hpsi_eq : psi (M / r₀) = (2 * r₀ + M) / (2 * r₀) := by
    rw [psi_form]
    have hr₀_ne : r₀ ≠ 0 := hr₀.ne'
    field_simp
  have hexact : -C = -(64 * M * r₀ ^ 4 * (2 * r₀ - M) / (2 * r₀ + M) ^ 7) := by
    simp only [C]
    rw [hN_eq, hpsi_eq]
    have hr₀_ne : r₀ ≠ 0 := hr₀.ne'
    have hd1 : 2 * r₀ + M ≠ 0 := by positivity
    field_simp
    ring
  have hdiff_newt : -C - (-M / r₀ ^ 2) =
      M ^ 2 * (M ^ 6 + 14 * M ^ 5 * r₀ + 84 * M ^ 4 * r₀ ^ 2 + 280 * M ^ 3 * r₀ ^ 3 +
        560 * M ^ 2 * r₀ ^ 4 + 672 * M * r₀ ^ 5 + 512 * r₀ ^ 6) /
        (r₀ ^ 2 * (M + 2 * r₀) ^ 7) := by
    rw [hexact, show 2 * r₀ + M = M + 2 * r₀ by ring]
    have hr₀_ne : r₀ ≠ 0 := hr₀.ne'
    have hd2 : M + 2 * r₀ ≠ 0 := by positivity
    rw [eq_div_iff (mul_ne_zero (pow_ne_zero 2 hr₀_ne) (pow_ne_zero 7 hd2))]
    have h1 : -(64 * M * r₀ ^ 4 * (2 * r₀ - M) / (M + 2 * r₀) ^ 7) *
        (r₀ ^ 2 * (M + 2 * r₀) ^ 7) = -(64 * M * r₀ ^ 6 * (2 * r₀ - M)) := by
      have hp7 : (M + 2 * r₀) ^ 7 ≠ 0 := pow_ne_zero 7 hd2
      calc -(64 * M * r₀ ^ 4 * (2 * r₀ - M) / (M + 2 * r₀) ^ 7) * (r₀ ^ 2 * (M + 2 * r₀) ^ 7)
          = -((64 * M * r₀ ^ 4 * (2 * r₀ - M) / (M + 2 * r₀) ^ 7 * (M + 2 * r₀) ^ 7) * r₀ ^ 2) := by
            ring
        _ = -(64 * M * r₀ ^ 6 * (2 * r₀ - M)) := by
            rw [div_mul_cancel₀ _ hp7]; ring
    have h2 : (-M / r₀ ^ 2) * (r₀ ^ 2 * (M + 2 * r₀) ^ 7) = -M * (M + 2 * r₀) ^ 7 := by
      have hr2 : r₀ ^ 2 ≠ 0 := pow_ne_zero 2 hr₀_ne
      calc (-M / r₀ ^ 2) * (r₀ ^ 2 * (M + 2 * r₀) ^ 7)
          = ((-M / r₀ ^ 2) * r₀ ^ 2) * (M + 2 * r₀) ^ 7 := by ring
        _ = -M * (M + 2 * r₀) ^ 7 := by rw [div_mul_cancel₀ _ hr2]
    rw [sub_mul, h1, h2]
    ring
  refine ⟨hr₀_deriv, ?_, ?_, ?_, ?_⟩
  · rwa [hC_eq]
  · rw [hC_eq, hexact]
  · rw [hC_eq, hdiff_newt]
    positivity
  · rw [hC_eq, hdiff_newt]
    have hr₀_pos : 0 < r₀ := hr₀
    have hd2 : 0 < r₀ ^ 2 * (M + 2 * r₀) ^ 7 := by positivity
    rw [div_le_div_iff₀ hd2 (by positivity)]
    have hpoly : M ^ 2 * (M ^ 6 + 14 * M ^ 5 * r₀ + 84 * M ^ 4 * r₀ ^ 2 + 280 * M ^ 3 * r₀ ^ 3 +
        560 * M ^ 2 * r₀ ^ 4 + 672 * M * r₀ ^ 5 + 512 * r₀ ^ 6) * r₀ ^ 3 ≤
        4 * M ^ 2 * (r₀ ^ 2 * (M + 2 * r₀) ^ 7) := by
      have h0 : 0 ≤ 4 * M ^ 2 * (r₀ ^ 2 * (M + 2 * r₀) ^ 7) -
          M ^ 2 * (M ^ 6 + 14 * M ^ 5 * r₀ + 84 * M ^ 4 * r₀ ^ 2 + 280 * M ^ 3 * r₀ ^ 3 +
            560 * M ^ 2 * r₀ ^ 4 + 672 * M * r₀ ^ 5 + 512 * r₀ ^ 6) * r₀ ^ 3 := by
        have e : 4 * M ^ 2 * (r₀ ^ 2 * (M + 2 * r₀) ^ 7) -
            M ^ 2 * (M ^ 6 + 14 * M ^ 5 * r₀ + 84 * M ^ 4 * r₀ ^ 2 + 280 * M ^ 3 * r₀ ^ 3 +
              560 * M ^ 2 * r₀ ^ 4 + 672 * M * r₀ ^ 5 + 512 * r₀ ^ 6) * r₀ ^ 3 =
            M ^ 2 * r₀ ^ 2 * (4 * M ^ 7 + 55 * M ^ 6 * r₀ + 322 * M ^ 5 * r₀ ^ 2 +
              1036 * M ^ 4 * r₀ ^ 3 + 1960 * M ^ 3 * r₀ ^ 4 + 2128 * M ^ 2 * r₀ ^ 5 +
              1120 * M * r₀ ^ 6) := by ring
        rw [e]
        positivity
      linarith
    exact hpoly

/-! ### Collecting theorem -/

/-- **Equivalence principle on the tower's own pair and ray Hamiltonian** (`equivalence_on_the_tower_pair`).

Part (i): `DP.Kp` and `DP.U0` (`= DP.Utick 1 0 1 0 1 0`) commute on the tower's 16-dimensional
pair space, so `TF.three_families_one_clock` holds with the SAME `DP.Kp` and `DP.U0` across all
three family sectors (differing only by `m * σ j`).

Part (ii): For any body of mass `m' > 0` following Hamilton's equations of `GP.towerH` with
`E(p) = √(m' ^ 2 + p ^ 2)` in a field of mass `M ≥ 0`, when at rest (`P = Q = 0`) at positive
radius `r₀ = rad (X t₀) (Y t₀) > 0`, its radial acceleration `r̈` equals
`-(N (M / r₀) * ∂_r N (M / r₀) / psi (M / r₀) ^ 4) = -(64 * M * r₀ ^ 4 * (2 * r₀ - M) / (2 * r₀ + M) ^ 7)`,
independent of `m'`, and approaches `-M / r₀ ^ 2` with explicit remainder `≤ 4 * M ^ 2 / r₀ ^ 3`. -/
theorem equivalence_on_the_tower_pair
    (m : ℝ) (σ : Fin 3 → ℝ) (Φ : ℝ) (h1 : -2 < Φ) (h2 : Φ < 2) (l : List Bool)
    (hq : (l.count true : ℝ) = N Φ * l.length) :
    (Kp * U0 = U0 * Kp ∧ Utick 1 0 1 0 1 0 = U0) ∧
    (∀ j, word Kp U0 (m * σ j) l = rot Kp (l.length * restFreq m (σ j) Φ) * U0 ^ l.length) ∧
    (m ≠ 0 → ∀ i j, σ j ≠ 0 → restFreq m (σ i) Φ / restFreq m (σ j) Φ = σ i / σ j) ∧
    (∀ j, m * σ j ≠ 0 →
      HasDerivAt (fun x => Real.log (restFreq m (σ j) x)) (-1 / (4 * alpha Φ * omega Φ)) Φ) ∧
    (∀ j, m * σ j ≠ 0 → HasDerivAt (fun x => Real.log (restFreq m (σ j) x)) (-1) 0) ∧
    (∀ (m' M : ℝ), 0 < m' → 0 ≤ M → ∀ (X Y P Q : ℝ → ℝ) (t₀ : ℝ),
      0 < rad (X t₀) (Y t₀) → P t₀ = 0 → Q t₀ = 0 →
      (∀ᶠ t in 𝓝 t₀, HasDerivAt X
        (deriv (fun p => towerH (fun s => √(m' ^ 2 + s ^ 2)) M (X t) (Y t) p (Q t)) (P t)) t) →
      (∀ᶠ t in 𝓝 t₀, HasDerivAt Y
        (deriv (fun q => towerH (fun s => √(m' ^ 2 + s ^ 2)) M (X t) (Y t) (P t) q) (Q t)) t) →
      (∀ᶠ t in 𝓝 t₀, HasDerivAt P
        (-deriv (fun x => towerH (fun s => √(m' ^ 2 + s ^ 2)) M x (Y t) (P t) (Q t)) (X t)) t) →
      (∀ᶠ t in 𝓝 t₀, HasDerivAt Q
        (-deriv (fun y => towerH (fun s => √(m' ^ 2 + s ^ 2)) M (X t) y (P t) (Q t)) (Y t)) t) →
      let r₀ := rad (X t₀) (Y t₀)
      HasDerivAt (fun t => rad (X t) (Y t)) 0 t₀ ∧
      HasDerivAt (deriv (fun t => rad (X t) (Y t)))
        (-(N (M / r₀) * deriv (fun r => N (M / r)) r₀ / psi (M / r₀) ^ 4)) t₀ ∧
      -(N (M / r₀) * deriv (fun r => N (M / r)) r₀ / psi (M / r₀) ^ 4) =
        -(64 * M * r₀ ^ 4 * (2 * r₀ - M) / (2 * r₀ + M) ^ 7) ∧
      0 ≤ -(N (M / r₀) * deriv (fun r => N (M / r)) r₀ / psi (M / r₀) ^ 4) - (-M / r₀ ^ 2) ∧
      -(N (M / r₀) * deriv (fun r => N (M / r)) r₀ / psi (M / r₀) ^ 4) - (-M / r₀ ^ 2) ≤
        4 * M ^ 2 / r₀ ^ 3) := by
  obtain ⟨hw, hr, hl, hl0⟩ := three_families_one_clock
    (fun _ : Fin 3 => Kp) (fun _ : Fin 3 => U0)
    (fun _ => Kp_sq) (fun _ => Kp_mul_U0)
    m σ Φ h1 h2 l hq
  refine ⟨⟨Kp_mul_U0, Utick_zero_eq_U0⟩, hw, hr, hl, hl0, ?_⟩
  intro m' M hm' hM X Y P Q t₀ hr₀ hP₀ hQ₀ hX hY hP hQ
  exact free_fall_on_towerH hm' hM X Y P Q t₀ hr₀ hP₀ hQ₀ hX hY hP hQ

end

end Mixed.Gravity.EquivalenceOnTheTowerPair

#print axioms Mixed.Gravity.EquivalenceOnTheTowerPair.equivalence_on_the_tower_pair
