import Mathlib
import Mixed.Gravity.EquivalenceEveryPath

/-!
# Uniqueness of free-fall paths across masses from `GP.chain H`

**Records:** CRY-786
**Shows:**
- **Explicit mass-one vector field (`chain VF`) and closed form (`chain VF eq expr`).** For `z = (x, y, u, v) : State` (`ℝ × ℝ × ℝ × ℝ`) with `r = rad x y > 0` and source mass `M ≥ 0`, the mass-one Hamiltonian vector field `chain VF M = (f X M, f Y M, f U M, f V M)` from `EquivalenceEveryPath` (built from `HP 1 M =.
- **Smoothness and Lipschitz property proven (not assumed) on stated regions.**
- `chain VF cont Diff On`: `Cont Diff On ℝ 1 (chain VF M) omega Set` where `omegaSet = { z : State | 0 < rad z.1 z.2.1 }`.
- `chain VF lipschitz On of convex compact`: for any `M ≥ 0` and any convex compact subset `K ⊆ omegaSet`, `∃ L : ℝ≥0, Lipschitz On With L (chain VF M) K` (via `ContDiffOn.exists_lipschitzOnWith`).
- `chain VF lipschitz On closed Ball`: explicitly on the closed ball `Metric.closedBall z₀ δ` for any `z₀ ∈ omegaSet` and `0 ≤ δ` with `2 * δ < rad z₀.1 z₀.2.1`.
**Does not show:**
- Existence of solutions (Picard–Lindelöf existence is not invoked; the theorem compares two given solutions);
- Singularity `rad x y = 0` (solutions are required to stay in `rad x y > 0`);
- That the model's net forces Hamilton's motion of `GP.chain H` or `E(s) = √(m² + s²)`, or that the shares carry `U = M / r`, or a back-reacting source `M` (same scope as `EquivalenceEveryPath`).
- `hm₁ : 0 < m₁`, `hm₂ : 0 < m₂`, `hM : 0 ≤ M`, `ht₀ : t₀ ∈ Ioo a b`;
**Rests on:** none (mathematics only)
-/

namespace Mixed.Gravity.EquivalenceUniquePath

open Filter Topology Real Set Metric
open scoped NNReal
open Physics.Gravity.TwoRulesGiveSchwarzschild
open Physics.Gravity.GravityTests
open TopDown.Statics.Light.LightBending
open Mixed.Gravity.GravityPremisesOnTheTower
open Mixed.Gravity.EquivalenceEveryPath

noncomputable section

/-- Phase-space state `(x, y, u, v)` with position `(x, y)` and momentum per mass `(u, v)`. -/
abbrev State := ℝ × ℝ × ℝ × ℝ

/-- Non-singular spatial region `rad x y > 0`. -/
def omegaSet : Set State := { z | 0 < rad z.1 z.2.1 }

/-- Mass-one Hamiltonian vector field of the tower in `State`, built directly from
`EquivalenceEveryPath`'s `fX, fY, fU, fV`. -/
def towerVF (M : ℝ) (z : State) : State :=
  (fX M z.1 z.2.1 z.2.2.1 z.2.2.2,
   fY M z.1 z.2.1 z.2.2.1 z.2.2.2,
   fU M z.1 z.2.1 z.2.2.1 z.2.2.2,
   fV M z.1 z.2.1 z.2.2.1 z.2.2.2)

/-- Explicit elementary expression equal to `towerVF M` on `omegaSet` for `M ≥ 0`. -/
def towerVFExpr (M : ℝ) (z : State) : State :=
  let x := z.1
  let y := z.2.1
  let u := z.2.2.1
  let v := z.2.2.2
  let r := √(x ^ 2 + y ^ 2)
  let nr := (2 * r - M) / (2 * r + M)
  let psir := 1 + M / (2 * r)
  let s := √(1 + (u ^ 2 + v ^ 2) / psir ^ 4)
  let radialForce := (4 * M / (2 * r + M) ^ 2) * s +
    nr * M * (u ^ 2 + v ^ 2) / (r ^ 2 * psir ^ 5 * s)
  (nr / (psir ^ 4 * s) * u,
   nr / (psir ^ 4 * s) * v,
   -(radialForce * (x / r)),
   -(radialForce * (y / r)))

/-! ### Part 1: Explicit partial derivatives of `HP 1 M` on `omegaSet` -/

private lemma sq_pos_of_rad_pos {x y : ℝ} (hr : 0 < rad x y) : 0 < x ^ 2 + y ^ 2 := by
  by_contra hcon
  push Not at hcon
  have h0 : rad x y = 0 := by unfold rad; exact Real.sqrt_eq_zero_of_nonpos hcon
  linarith

private lemma psi_pos_radial {M r : ℝ} (hM : 0 ≤ M) (hr : 0 < r) : 0 < psi (M / r) := by
  rw [psi_form]
  have : 0 ≤ M / r := by positivity
  linarith

private lemma N_radial_eq {M r : ℝ} (hM : 0 ≤ M) (hr : 0 < r) :
    N (M / r) = (2 * r - M) / (2 * r + M) := by
  have hU : -2 < M / r := by
    have : 0 ≤ M / r := by positivity
    linarith
  have hd : 2 * r + M ≠ 0 := by positivity
  rw [N_form hU]
  field_simp

private lemma HP1_rel_eq (M x y u v : ℝ) :
    HP 1 M x y u v = N (M / rad x y) * √(1 + (u ^ 2 + v ^ 2) / psi (M / rad x y) ^ 4) := by
  unfold HP towerH
  dsimp only
  congr 1
  congr 1
  simp only [one_pow, add_right_inj]
  unfold rad
  rw [div_pow, Real.sq_sqrt (by positivity), ← pow_mul]

private theorem hasDerivAt_HP1_p {M x y u v : ℝ} (hM : 0 ≤ M) (hr : 0 < rad x y) :
    HasDerivAt (fun p' => HP 1 M x y p' v)
      ((N (M / rad x y) / (psi (M / rad x y) ^ 4 *
        √(1 + (u ^ 2 + v ^ 2) / psi (M / rad x y) ^ 4))) * u) u := by
  have hpsi : 0 < psi (M / rad x y) := psi_pos_radial hM hr
  set ψ4 := psi (M / rad x y) ^ 4
  have hψ4 : 0 < ψ4 := by positivity
  have hg : 0 < 1 + (u ^ 2 + v ^ 2) / ψ4 := by positivity
  have h1 : HasDerivAt (fun p' : ℝ => 1 + (p' ^ 2 + v ^ 2) / ψ4) (2 * u / ψ4) u := by
    have hp2 : HasDerivAt (fun p' : ℝ => p' ^ 2) (2 * u) u := by simpa using hasDerivAt_pow 2 u
    exact ((hp2.add_const (v ^ 2)).div_const ψ4).const_add 1
  have h2 := (h1.sqrt hg.ne').const_mul (N (M / rad x y))
  have hfun : (fun p' => HP 1 M x y p' v) =
      (fun p' => N (M / rad x y) * √(1 + (p' ^ 2 + v ^ 2) / ψ4)) := by
    funext p'; exact HP1_rel_eq M x y p' v
  rw [hfun]
  refine h2.congr_deriv ?_
  have hS : √(1 + (u ^ 2 + v ^ 2) / ψ4) ≠ 0 := (Real.sqrt_pos.2 hg).ne'
  field_simp

private theorem hasDerivAt_HP1_q {M x y u v : ℝ} (hM : 0 ≤ M) (hr : 0 < rad x y) :
    HasDerivAt (fun q' => HP 1 M x y u q')
      ((N (M / rad x y) / (psi (M / rad x y) ^ 4 *
        √(1 + (u ^ 2 + v ^ 2) / psi (M / rad x y) ^ 4))) * v) v := by
  have hpsi : 0 < psi (M / rad x y) := psi_pos_radial hM hr
  set ψ4 := psi (M / rad x y) ^ 4
  have hψ4 : 0 < ψ4 := by positivity
  have hg : 0 < 1 + (u ^ 2 + v ^ 2) / ψ4 := by positivity
  have h1 : HasDerivAt (fun q' : ℝ => 1 + (u ^ 2 + q' ^ 2) / ψ4) (2 * v / ψ4) v := by
    have hq2 : HasDerivAt (fun q' : ℝ => q' ^ 2) (2 * v) v := by simpa using hasDerivAt_pow 2 v
    exact ((hq2.const_add (u ^ 2)).div_const ψ4).const_add 1
  have h2 := (h1.sqrt hg.ne').const_mul (N (M / rad x y))
  have hfun : (fun q' => HP 1 M x y u q') =
      (fun q' => N (M / rad x y) * √(1 + (u ^ 2 + q' ^ 2) / ψ4)) := by
    funext q'; exact HP1_rel_eq M x y u q'
  rw [hfun]
  refine h2.congr_deriv ?_
  have hS : √(1 + (u ^ 2 + v ^ 2) / ψ4) ≠ 0 := (Real.sqrt_pos.2 hg).ne'
  field_simp

private theorem hasDerivAt_rad_left {x y : ℝ} (hr : 0 < rad x y) :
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

private theorem hasDerivAt_rad_right {x y : ℝ} (hr : 0 < rad x y) :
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

private theorem hasDerivAt_radial_HP1 {M r u v : ℝ} (hM : 0 ≤ M) (hr : 0 < r) :
    let S := √(1 + (u ^ 2 + v ^ 2) / psi (M / r) ^ 4)
    HasDerivAt (fun ρ => N (M / ρ) * √(1 + (u ^ 2 + v ^ 2) / psi (M / ρ) ^ 4))
      ((4 * M / (2 * r + M) ^ 2) * S +
        N (M / r) * M * (u ^ 2 + v ^ 2) / (r ^ 2 * psi (M / r) ^ 5 * S)) r := by
  intro S
  have hpsi_pos : 0 < psi (M / r) := psi_pos_radial hM hr
  have hpsi_ne : psi (M / r) ≠ 0 := hpsi_pos.ne'
  have hS_pos : 0 < 1 + (u ^ 2 + v ^ 2) / psi (M / r) ^ 4 := by positivity
  have hS_ne : S ≠ 0 := (Real.sqrt_pos.2 hS_pos).ne'
  have hN := hasDerivAt_N_radial M r hM hr
  have hpsi_deriv : HasDerivAt (fun ρ => psi (M / ρ)) (-M / (2 * r ^ 2)) r := by
    have hfun : (fun ρ => psi (M / ρ)) = fun ρ => 1 + (M / ρ) / 2 := by
      funext ρ; rw [psi_form]
    rw [hfun]
    have hdiv : HasDerivAt (fun ρ => M / ρ) (-M / r ^ 2) r := by
      have h := (hasDerivAt_const r M).div (hasDerivAt_id' r) hr.ne'
      refine h.congr_deriv ?_
      ring
    exact ((hdiv.div_const 2).const_add 1).congr_deriv (by ring)
  have hpsi4 : HasDerivAt (fun ρ => psi (M / ρ) ^ 4)
      (4 * psi (M / r) ^ 3 * (-M / (2 * r ^ 2))) r :=
    hpsi_deriv.pow 4
  have hinner : HasDerivAt (fun ρ => 1 + (u ^ 2 + v ^ 2) / psi (M / ρ) ^ 4)
      (2 * M * (u ^ 2 + v ^ 2) / (r ^ 2 * psi (M / r) ^ 5)) r := by
    have hq := ((hasDerivAt_const r (u ^ 2 + v ^ 2)).div hpsi4 (pow_ne_zero 4 hpsi_ne)).const_add 1
    refine hq.congr_deriv ?_
    have hr0 : r ≠ 0 := hr.ne'
    field_simp
    ring
  have hS_deriv : HasDerivAt (fun ρ => √(1 + (u ^ 2 + v ^ 2) / psi (M / ρ) ^ 4))
      (M * (u ^ 2 + v ^ 2) / (r ^ 2 * psi (M / r) ^ 5 * S)) r := by
    have hs := hinner.sqrt hS_pos.ne'
    refine hs.congr_deriv ?_
    have hr0 : r ≠ 0 := hr.ne'
    change (2 * M * (u ^ 2 + v ^ 2) / (r ^ 2 * psi (M / r) ^ 5)) / (2 * S) = _
    field_simp
  have hprod := hN.mul hS_deriv
  refine hprod.congr_deriv ?_
  have hr0 : r ≠ 0 := hr.ne'
  have h2rM : 2 * r + M ≠ 0 := by positivity
  change (4 * M / (2 * r + M) ^ 2) * S +
    N (M / r) * (M * (u ^ 2 + v ^ 2) / (r ^ 2 * psi (M / r) ^ 5 * S)) = _
  field_simp

private theorem hasDerivAt_HP1_x {M x y u v : ℝ} (hM : 0 ≤ M) (hr : 0 < rad x y) :
    let r := rad x y
    let S := √(1 + (u ^ 2 + v ^ 2) / psi (M / r) ^ 4)
    HasDerivAt (fun x' => HP 1 M x' y u v)
      (((4 * M / (2 * r + M) ^ 2) * S +
        N (M / r) * M * (u ^ 2 + v ^ 2) / (r ^ 2 * psi (M / r) ^ 5 * S)) * (x / r)) x := by
  intro r S
  have hfun : (fun x' => HP 1 M x' y u v) =
      (fun ρ => N (M / ρ) * √(1 + (u ^ 2 + v ^ 2) / psi (M / ρ) ^ 4)) ∘ (fun x' => rad x' y) := by
    funext x'; exact HP1_rel_eq M x' y u v
  rw [hfun]
  exact (hasDerivAt_radial_HP1 hM hr).comp x (hasDerivAt_rad_left hr)

private theorem hasDerivAt_HP1_y {M x y u v : ℝ} (hM : 0 ≤ M) (hr : 0 < rad x y) :
    let r := rad x y
    let S := √(1 + (u ^ 2 + v ^ 2) / psi (M / r) ^ 4)
    HasDerivAt (fun y' => HP 1 M x y' u v)
      (((4 * M / (2 * r + M) ^ 2) * S +
        N (M / r) * M * (u ^ 2 + v ^ 2) / (r ^ 2 * psi (M / r) ^ 5 * S)) * (y / r)) y := by
  intro r S
  have hfun : (fun y' => HP 1 M x y' u v) =
      (fun ρ => N (M / ρ) * √(1 + (u ^ 2 + v ^ 2) / psi (M / ρ) ^ 4)) ∘ (fun y' => rad x y') := by
    funext y'; exact HP1_rel_eq M x y' u v
  rw [hfun]
  exact (hasDerivAt_radial_HP1 hM hr).comp y (hasDerivAt_rad_right hr)

theorem towerVF_eq_expr {M : ℝ} (hM : 0 ≤ M) {z : State} (hz : z ∈ omegaSet) :
    towerVF M z = towerVFExpr M z := by
  obtain ⟨x, y, u, v⟩ := z
  change 0 < rad x y at hz
  have hr_eq : √(x ^ 2 + y ^ 2) = rad x y := rfl
  have hN : N (M / rad x y) = (2 * rad x y - M) / (2 * rad x y + M) := N_radial_eq hM hz
  have hpsi : psi (M / rad x y) = 1 + M / (2 * rad x y) := by rw [psi_form]; ring
  have hfx : fX M x y u v = (towerVFExpr M (x, y, u, v)).1 := by
    unfold fX
    rw [(hasDerivAt_HP1_p hM hz).deriv]
    simp only [towerVFExpr, hr_eq, hN, hpsi]
  have hfy : fY M x y u v = (towerVFExpr M (x, y, u, v)).2.1 := by
    unfold fY
    rw [(hasDerivAt_HP1_q hM hz).deriv]
    simp only [towerVFExpr, hr_eq, hN, hpsi]
  have hfu : fU M x y u v = (towerVFExpr M (x, y, u, v)).2.2.1 := by
    unfold fU
    rw [(hasDerivAt_HP1_x hM hz).deriv]
    simp only [towerVFExpr, hr_eq, hN, hpsi]
  have hfv : fV M x y u v = (towerVFExpr M (x, y, u, v)).2.2.2 := by
    unfold fV
    rw [(hasDerivAt_HP1_y hM hz).deriv]
    simp only [towerVFExpr, hr_eq, hN, hpsi]
  simp only [towerVF]
  ext <;> simp [hfx, hfy, hfu, hfv]

/-! ### Part 2: Smoothness (`ContDiffOn`) and Lipschitz property of `towerVF` on stated regions -/

theorem isOpen_omegaSet : IsOpen omegaSet := by
  have hcont : Continuous (fun z : State => z.1 ^ 2 + z.2.1 ^ 2) :=
    ((continuous_fst.pow 2).add (continuous_fst.comp continuous_snd |>.pow 2))
  have heq : omegaSet = (fun z : State => z.1 ^ 2 + z.2.1 ^ 2) ⁻¹' Set.Ioi 0 := by
    ext z
    simp only [omegaSet, Set.mem_ofPred_eq, mem_preimage, mem_Ioi]
    constructor
    · exact sq_pos_of_rad_pos
    · intro h; exact Real.sqrt_pos.2 h
  rw [heq]
  exact isOpen_Ioi.preimage hcont

theorem towerVF_contDiffOn {M : ℝ} (hM : 0 ≤ M) :
    ContDiffOn ℝ 1 (towerVF M) omegaSet := by
  have hx : ContDiffOn ℝ 1 (fun z : State => z.1) omegaSet := contDiffOn_fst
  have hy : ContDiffOn ℝ 1 (fun z : State => z.2.1) omegaSet :=
    contDiff_fst.comp_contDiffOn contDiffOn_snd
  have hu : ContDiffOn ℝ 1 (fun z : State => z.2.2.1) omegaSet :=
    contDiff_fst.comp_contDiffOn (contDiff_snd.comp_contDiffOn contDiffOn_snd)
  have hv : ContDiffOn ℝ 1 (fun z : State => z.2.2.2) omegaSet :=
    contDiff_snd.comp_contDiffOn (contDiff_snd.comp_contDiffOn contDiffOn_snd)
  have hr2_pos : ∀ z ∈ omegaSet, z.1 ^ 2 + z.2.1 ^ 2 ≠ 0 :=
    fun z hz => (sq_pos_of_rad_pos hz).ne'
  have hr_pos : ∀ z ∈ omegaSet, 0 < √(z.1 ^ 2 + z.2.1 ^ 2) :=
    fun z hz => hz
  have hr_ne : ∀ z ∈ omegaSet, √(z.1 ^ 2 + z.2.1 ^ 2) ≠ 0 :=
    fun z hz => (hr_pos z hz).ne'
  have hr : ContDiffOn ℝ 1 (fun z : State => √(z.1 ^ 2 + z.2.1 ^ 2)) omegaSet :=
    ((hx.pow 2).add (hy.pow 2)).sqrt hr2_pos
  have h2rM_pos : ∀ z ∈ omegaSet, 0 < 2 * √(z.1 ^ 2 + z.2.1 ^ 2) + M :=
    fun z hz => by have := hr_pos z hz; positivity
  have h2rM_ne : ∀ z ∈ omegaSet, 2 * √(z.1 ^ 2 + z.2.1 ^ 2) + M ≠ 0 :=
    fun z hz => (h2rM_pos z hz).ne'
  have hnr : ContDiffOn ℝ 1 (fun z : State =>
      (2 * √(z.1 ^ 2 + z.2.1 ^ 2) - M) / (2 * √(z.1 ^ 2 + z.2.1 ^ 2) + M)) omegaSet :=
    (((contDiffOn_const.mul hr).sub contDiffOn_const).div
      ((contDiffOn_const.mul hr).add contDiffOn_const) h2rM_ne)
  have hpsir : ContDiffOn ℝ 1 (fun z : State =>
      1 + M / (2 * √(z.1 ^ 2 + z.2.1 ^ 2))) omegaSet :=
    contDiffOn_const.add (contDiffOn_const.div (contDiffOn_const.mul hr)
      (fun z hz => mul_ne_zero two_ne_zero (hr_ne z hz)))
  have hpsir_pos : ∀ z ∈ omegaSet, 0 < 1 + M / (2 * √(z.1 ^ 2 + z.2.1 ^ 2)) :=
    fun z hz => by have := hr_pos z hz; positivity
  have hpsir_ne : ∀ z ∈ omegaSet, 1 + M / (2 * √(z.1 ^ 2 + z.2.1 ^ 2)) ≠ 0 :=
    fun z hz => (hpsir_pos z hz).ne'
  have hu2v2 : ContDiffOn ℝ 1 (fun z : State => z.2.2.1 ^ 2 + z.2.2.2 ^ 2) omegaSet :=
    (hu.pow 2).add (hv.pow 2)
  have hs_inner : ContDiffOn ℝ 1 (fun z : State =>
      1 + (z.2.2.1 ^ 2 + z.2.2.2 ^ 2) / (1 + M / (2 * √(z.1 ^ 2 + z.2.1 ^ 2))) ^ 4) omegaSet :=
    contDiffOn_const.add (hu2v2.div (hpsir.pow 4) (fun z hz => pow_ne_zero 4 (hpsir_ne z hz)))
  have hs_inner_pos : ∀ z ∈ omegaSet,
      0 < 1 + (z.2.2.1 ^ 2 + z.2.2.2 ^ 2) / (1 + M / (2 * √(z.1 ^ 2 + z.2.1 ^ 2))) ^ 4 :=
    fun z hz => by have := hpsir_pos z hz; positivity
  have hs : ContDiffOn ℝ 1 (fun z : State =>
      √(1 + (z.2.2.1 ^ 2 + z.2.2.2 ^ 2) / (1 + M / (2 * √(z.1 ^ 2 + z.2.1 ^ 2))) ^ 4)) omegaSet :=
    hs_inner.sqrt (fun z hz => (hs_inner_pos z hz).ne')
  have hs_ne : ∀ z ∈ omegaSet,
      √(1 + (z.2.2.1 ^ 2 + z.2.2.2 ^ 2) / (1 + M / (2 * √(z.1 ^ 2 + z.2.1 ^ 2))) ^ 4) ≠ 0 :=
    fun z hz => (Real.sqrt_pos.2 (hs_inner_pos z hz)).ne'
  have hden1_ne : ∀ z ∈ omegaSet,
      (1 + M / (2 * √(z.1 ^ 2 + z.2.1 ^ 2))) ^ 4 *
        √(1 + (z.2.2.1 ^ 2 + z.2.2.2 ^ 2) / (1 + M / (2 * √(z.1 ^ 2 + z.2.1 ^ 2))) ^ 4) ≠ 0 :=
    fun z hz => mul_ne_zero (pow_ne_zero 4 (hpsir_ne z hz)) (hs_ne z hz)
  have hc1 : ContDiffOn ℝ 1 (fun z : State => (towerVFExpr M z).1) omegaSet :=
    (hnr.div ((hpsir.pow 4).mul hs) hden1_ne).mul hu
  have hc2 : ContDiffOn ℝ 1 (fun z : State => (towerVFExpr M z).2.1) omegaSet :=
    (hnr.div ((hpsir.pow 4).mul hs) hden1_ne).mul hv
  have hden2_ne : ∀ z ∈ omegaSet,
      √(z.1 ^ 2 + z.2.1 ^ 2) ^ 2 * (1 + M / (2 * √(z.1 ^ 2 + z.2.1 ^ 2))) ^ 5 *
        √(1 + (z.2.2.1 ^ 2 + z.2.2.2 ^ 2) / (1 + M / (2 * √(z.1 ^ 2 + z.2.1 ^ 2))) ^ 4) ≠ 0 :=
    fun z hz => mul_ne_zero
      (mul_ne_zero (pow_ne_zero 2 (hr_ne z hz)) (pow_ne_zero 5 (hpsir_ne z hz))) (hs_ne z hz)
  have hradialForce : ContDiffOn ℝ 1 (fun z : State =>
      (4 * M / (2 * √(z.1 ^ 2 + z.2.1 ^ 2) + M) ^ 2) *
        √(1 + (z.2.2.1 ^ 2 + z.2.2.2 ^ 2) / (1 + M / (2 * √(z.1 ^ 2 + z.2.1 ^ 2))) ^ 4) +
      ((2 * √(z.1 ^ 2 + z.2.1 ^ 2) - M) / (2 * √(z.1 ^ 2 + z.2.1 ^ 2) + M)) * M *
        (z.2.2.1 ^ 2 + z.2.2.2 ^ 2) /
        (√(z.1 ^ 2 + z.2.1 ^ 2) ^ 2 * (1 + M / (2 * √(z.1 ^ 2 + z.2.1 ^ 2))) ^ 5 *
          √(1 + (z.2.2.1 ^ 2 + z.2.2.2 ^ 2) / (1 + M / (2 * √(z.1 ^ 2 + z.2.1 ^ 2))) ^ 4))) omegaSet :=
    ((contDiffOn_const.div (((contDiffOn_const.mul hr).add contDiffOn_const).pow 2)
      (fun z hz => pow_ne_zero 2 (h2rM_ne z hz))).mul hs).add
      (((hnr.mul contDiffOn_const).mul hu2v2).div (((hr.pow 2).mul (hpsir.pow 5)).mul hs) hden2_ne)
  have hc3' : ContDiffOn ℝ 1 (fun z : State => (towerVFExpr M z).2.2.1) omegaSet :=
    (hradialForce.mul (hx.div hr hr_ne)).neg
  have hc4' : ContDiffOn ℝ 1 (fun z : State => (towerVFExpr M z).2.2.2) omegaSet :=
    (hradialForce.mul (hy.div hr hr_ne)).neg
  have hexpr : ContDiffOn ℝ 1 (towerVFExpr M) omegaSet :=
    hc1.prodMk (hc2.prodMk (hc3'.prodMk hc4'))
  exact hexpr.congr (fun z hz => towerVF_eq_expr hM hz)

/-- **Proven Lipschitz property on any convex compact region in `omegaSet`.** -/
theorem towerVF_lipschitzOn_of_convex_compact {M : ℝ} (hM : 0 ≤ M)
    {K : Set State} (hK_sub : K ⊆ omegaSet) (hK_conv : Convex ℝ K) (hK_comp : IsCompact K) :
    ∃ L : ℝ≥0, LipschitzOnWith L (towerVF M) K :=
  ((towerVF_contDiffOn hM).mono hK_sub).exists_lipschitzOnWith one_ne_zero hK_conv hK_comp

theorem closedBall_subset_omegaSet {z₀ : State} {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : 2 * δ < rad z₀.1 z₀.2.1) :
    Metric.closedBall z₀ δ ⊆ omegaSet := by
  intro z hz
  rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff] at hz
  have hdist_x : |z.1 - z₀.1| ≤ δ := by
    simpa [Real.dist_eq] using hz.1
  have hdist_y : |z.2.1 - z₀.2.1| ≤ δ := by
    rw [Prod.dist_eq, max_le_iff] at hz
    simpa [Real.dist_eq] using hz.2.1
  have hsq_x : (z₀.1 - z.1) ^ 2 ≤ δ ^ 2 := by
    rw [← abs_sub_comm] at hdist_x
    nlinarith [abs_nonneg (z₀.1 - z.1), sq_abs (z₀.1 - z.1)]
  have hsq_y : (z₀.2.1 - z.2.1) ^ 2 ≤ δ ^ 2 := by
    rw [← abs_sub_comm] at hdist_y
    nlinarith [abs_nonneg (z₀.2.1 - z.2.1), sq_abs (z₀.2.1 - z.2.1)]
  have hr₀_sq : (2 * δ) ^ 2 < z₀.1 ^ 2 + z₀.2.1 ^ 2 := by
    have h1 : (2 * δ) ^ 2 < rad z₀.1 z₀.2.1 ^ 2 :=
      pow_lt_pow_left₀ hδ (by positivity) two_ne_zero
    rwa [rad, Real.sq_sqrt (by positivity)] at h1
  have hpos : 0 < z.1 ^ 2 + z.2.1 ^ 2 := by
    nlinarith [sq_nonneg (z₀.1 - 2 * z.1), sq_nonneg (z₀.2.1 - 2 * z.2.1)]
  exact Real.sqrt_pos.2 hpos

/-- **Proven Lipschitz property on an explicit closed ball around any non-singular state.** -/
theorem towerVF_lipschitzOn_closedBall {M : ℝ} (hM : 0 ≤ M) {z₀ : State}
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : 2 * δ < rad z₀.1 z₀.2.1) :
    ∃ L : ℝ≥0, LipschitzOnWith L (towerVF M) (Metric.closedBall z₀ δ) :=
  towerVF_lipschitzOn_of_convex_compact hM (closedBall_subset_omegaSet hδ0 hδ)
    (convex_closedBall z₀ δ) (isCompact_closedBall z₀ δ)

/-! ### Part 3: Rescaled Hamiltonian solutions satisfy `towerVF M` -/

theorem rescaled_hasDerivAt_towerVF {m M : ℝ} (hm : 0 < m) (X Y P Q : ℝ → ℝ) (t₀ : ℝ)
    (hX : ∀ᶠ t in 𝓝 t₀, HasDerivAt X (deriv (fun p => HP m M (X t) (Y t) p (Q t)) (P t)) t)
    (hY : ∀ᶠ t in 𝓝 t₀, HasDerivAt Y (deriv (fun q => HP m M (X t) (Y t) (P t) q) (Q t)) t)
    (hP : ∀ᶠ t in 𝓝 t₀, HasDerivAt P (-deriv (fun x => HP m M x (Y t) (P t) (Q t)) (X t)) t)
    (hQ : ∀ᶠ t in 𝓝 t₀, HasDerivAt Q (-deriv (fun y => HP m M (X t) y (P t) (Q t)) (Y t)) t) :
    ∀ᶠ t in 𝓝 t₀,
      HasDerivAt (fun s => (X s, Y s, P s / m, Q s / m))
        (towerVF M (X t, Y t, P t / m, Q t / m)) t := by
  filter_upwards [motion_independent_of_mass hm X Y P Q t₀ hX hY hP hQ] with t ⟨hx, hy, hu, hv⟩
  exact hx.prodMk (hy.prodMk (hu.prodMk hv))

/-! ### Part 4: Uniqueness of paths across masses -/

/-- **Local interval uniqueness (`same_start_same_path_local`).**
Two bodies of masses `m₁, m₂ > 0` solving Hamilton's equations of `GP.towerH` near `t₀` with the
same position (at `rad > 0`) and same momentum per mass at `t₀` have the exact same path
`(X(t), Y(t))` and momentum per mass `(P(t)/m, Q(t)/m)` on an open interval `Ioo a b` around `t₀`. -/
theorem same_start_same_path_local {m₁ m₂ M : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hM : 0 ≤ M)
    (X₁ Y₁ P₁ Q₁ X₂ Y₂ P₂ Q₂ : ℝ → ℝ) (t₀ : ℝ)
    (hX₁ : ∀ᶠ t in 𝓝 t₀, HasDerivAt X₁ (deriv (fun p => HP m₁ M (X₁ t) (Y₁ t) p (Q₁ t)) (P₁ t)) t)
    (hY₁ : ∀ᶠ t in 𝓝 t₀, HasDerivAt Y₁ (deriv (fun q => HP m₁ M (X₁ t) (Y₁ t) (P₁ t) q) (Q₁ t)) t)
    (hP₁ : ∀ᶠ t in 𝓝 t₀, HasDerivAt P₁ (-deriv (fun x => HP m₁ M x (Y₁ t) (P₁ t) (Q₁ t)) (X₁ t)) t)
    (hQ₁ : ∀ᶠ t in 𝓝 t₀, HasDerivAt Q₁ (-deriv (fun y => HP m₁ M (X₁ t) y (P₁ t) (Q₁ t)) (Y₁ t)) t)
    (hX₂ : ∀ᶠ t in 𝓝 t₀, HasDerivAt X₂ (deriv (fun p => HP m₂ M (X₂ t) (Y₂ t) p (Q₂ t)) (P₂ t)) t)
    (hY₂ : ∀ᶠ t in 𝓝 t₀, HasDerivAt Y₂ (deriv (fun q => HP m₂ M (X₂ t) (Y₂ t) (P₂ t) q) (Q₂ t)) t)
    (hP₂ : ∀ᶠ t in 𝓝 t₀, HasDerivAt P₂ (-deriv (fun x => HP m₂ M x (Y₂ t) (P₂ t) (Q₂ t)) (X₂ t)) t)
    (hQ₂ : ∀ᶠ t in 𝓝 t₀, HasDerivAt Q₂ (-deriv (fun y => HP m₂ M (X₂ t) y (P₂ t) (Q₂ t)) (Y₂ t)) t)
    (hr₀ : 0 < rad (X₁ t₀) (Y₁ t₀))
    (hx : X₁ t₀ = X₂ t₀) (hy : Y₁ t₀ = Y₂ t₀)
    (hp : P₁ t₀ / m₁ = P₂ t₀ / m₂) (hq : Q₁ t₀ / m₁ = Q₂ t₀ / m₂) :
    ∃ a b : ℝ, t₀ ∈ Ioo a b ∧ ∀ t ∈ Ioo a b,
      X₁ t = X₂ t ∧ Y₁ t = Y₂ t ∧ P₁ t / m₁ = P₂ t / m₂ ∧ Q₁ t / m₁ = Q₂ t / m₂ := by
  let γ₁ : ℝ → State := fun t => (X₁ t, Y₁ t, P₁ t / m₁, Q₁ t / m₁)
  let γ₂ : ℝ → State := fun t => (X₂ t, Y₂ t, P₂ t / m₂, Q₂ t / m₂)
  have hγ₁ := rescaled_hasDerivAt_towerVF hm₁ X₁ Y₁ P₁ Q₁ t₀ hX₁ hY₁ hP₁ hQ₁
  have hγ₂ := rescaled_hasDerivAt_towerVF hm₂ X₂ Y₂ P₂ Q₂ t₀ hX₂ hY₂ hP₂ hQ₂
  have heq₀ : γ₁ t₀ = γ₂ t₀ := by
    simp only [γ₁, γ₂, hx, hy, hp, hq]
  set δ := rad (X₁ t₀) (Y₁ t₀) / 3
  have hδ0 : 0 < δ := by positivity
  have hδ : 2 * δ < rad (X₁ t₀) (Y₁ t₀) := by simp only [δ]; linarith
  obtain ⟨L, hLip⟩ := towerVF_lipschitzOn_closedBall hM (z₀ := γ₁ t₀) hδ0.le hδ
  have hcont₁ : ContinuousAt γ₁ t₀ := hγ₁.self_of_nhds.continuousAt
  have hcont₂ : ContinuousAt γ₂ t₀ := hγ₂.self_of_nhds.continuousAt
  have hball₁ : ∀ᶠ t in 𝓝 t₀, γ₁ t ∈ Metric.closedBall (γ₁ t₀) δ :=
    hcont₁.preimage_mem_nhds (Metric.closedBall_mem_nhds _ hδ0)
  have hball₂ : ∀ᶠ t in 𝓝 t₀, γ₂ t ∈ Metric.closedBall (γ₁ t₀) δ := by
    rw [heq₀]
    exact hcont₂.preimage_mem_nhds (Metric.closedBall_mem_nhds _ hδ0)
  have hev : γ₁ =ᶠ[𝓝 t₀] γ₂ :=
    ODE_solution_unique_of_eventually (.of_forall (fun _ => hLip))
      (hγ₁.and hball₁) (hγ₂.and hball₂) heq₀
  obtain ⟨ε, hε, hball_eq⟩ := Metric.eventually_nhds_iff_ball.mp hev
  refine ⟨t₀ - ε, t₀ + ε, ⟨by linarith, by linarith⟩, ?_⟩
  intro t ht
  have hmem : t ∈ Metric.ball t₀ ε := by
    rw [Real.ball_eq_Ioo]
    exact ht
  have hEq := hball_eq t hmem
  exact ⟨congrArg Prod.fst hEq,
    congrArg (fun z : State => z.2.1) hEq,
    congrArg (fun z : State => z.2.2.1) hEq,
    congrArg (fun z : State => z.2.2.2) hEq⟩

/-- Path uniqueness on an open interval `Ioo a b` containing `t₀` (proved from `same_start_same_path_local`
and connectedness of `Ioo a b`). -/
theorem same_start_same_path_Ioo {m₁ m₂ M a b t₀ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hM : 0 ≤ M)
    (ht₀ : t₀ ∈ Ioo a b)
    (X₁ Y₁ P₁ Q₁ X₂ Y₂ P₂ Q₂ : ℝ → ℝ)
    (hX₁ : ∀ t ∈ Ioo a b, HasDerivAt X₁ (deriv (fun p => HP m₁ M (X₁ t) (Y₁ t) p (Q₁ t)) (P₁ t)) t)
    (hY₁ : ∀ t ∈ Ioo a b, HasDerivAt Y₁ (deriv (fun q => HP m₁ M (X₁ t) (Y₁ t) (P₁ t) q) (Q₁ t)) t)
    (hP₁ : ∀ t ∈ Ioo a b, HasDerivAt P₁ (-deriv (fun x => HP m₁ M x (Y₁ t) (P₁ t) (Q₁ t)) (X₁ t)) t)
    (hQ₁ : ∀ t ∈ Ioo a b, HasDerivAt Q₁ (-deriv (fun y => HP m₁ M (X₁ t) y (P₁ t) (Q₁ t)) (Y₁ t)) t)
    (hX₂ : ∀ t ∈ Ioo a b, HasDerivAt X₂ (deriv (fun p => HP m₂ M (X₂ t) (Y₂ t) p (Q₂ t)) (P₂ t)) t)
    (hY₂ : ∀ t ∈ Ioo a b, HasDerivAt Y₂ (deriv (fun q => HP m₂ M (X₂ t) (Y₂ t) (P₂ t) q) (Q₂ t)) t)
    (hP₂ : ∀ t ∈ Ioo a b, HasDerivAt P₂ (-deriv (fun x => HP m₂ M x (Y₂ t) (P₂ t) (Q₂ t)) (X₂ t)) t)
    (hQ₂ : ∀ t ∈ Ioo a b, HasDerivAt Q₂ (-deriv (fun y => HP m₂ M (X₂ t) y (P₂ t) (Q₂ t)) (Y₂ t)) t)
    (hr₁ : ∀ t ∈ Ioo a b, 0 < rad (X₁ t) (Y₁ t))
    (hx : X₁ t₀ = X₂ t₀) (hy : Y₁ t₀ = Y₂ t₀)
    (hp : P₁ t₀ / m₁ = P₂ t₀ / m₂) (hq : Q₁ t₀ / m₁ = Q₂ t₀ / m₂) :
    ∀ t ∈ Ioo a b,
      X₁ t = X₂ t ∧ Y₁ t = Y₂ t ∧ P₁ t / m₁ = P₂ t / m₂ ∧ Q₁ t / m₁ = Q₂ t / m₂ := by
  let γ₁ : ℝ → State := fun t => (X₁ t, Y₁ t, P₁ t / m₁, Q₁ t / m₁)
  let γ₂ : ℝ → State := fun t => (X₂ t, Y₂ t, P₂ t / m₂, Q₂ t / m₂)
  let u : Set ℝ := { t | γ₁ t = γ₂ t } ∩ Ioo a b
  have hγ₁_cont : ∀ t ∈ Ioo a b, ContinuousAt γ₁ t := fun t ht =>
    ((hX₁ t ht).continuousAt).prodMk (((hY₁ t ht).continuousAt).prodMk
      ((((hP₁ t ht).div_const m₁).continuousAt).prodMk (((hQ₁ t ht).div_const m₁).continuousAt)))
  have hγ₂_cont : ∀ t ∈ Ioo a b, ContinuousAt γ₂ t := fun t ht =>
    ((hX₂ t ht).continuousAt).prodMk (((hY₂ t ht).continuousAt).prodMk
      ((((hP₂ t ht).div_const m₂).continuousAt).prodMk (((hQ₂ t ht).div_const m₂).continuousAt)))
  have hu_open : IsOpen u := by
    rw [isOpen_iff_mem_nhds]
    intro t₁ ht₁
    have hmem : Ioo a b ∈ 𝓝 t₁ := Ioo_mem_nhds ht₁.2.1 ht₁.2.2
    have hx₁ : X₁ t₁ = X₂ t₁ := congrArg Prod.fst ht₁.1
    have hy₁ : Y₁ t₁ = Y₂ t₁ := congrArg (fun z : State => z.2.1) ht₁.1
    have hp₁ : P₁ t₁ / m₁ = P₂ t₁ / m₂ := congrArg (fun z : State => z.2.2.1) ht₁.1
    have hq₁ : Q₁ t₁ / m₁ = Q₂ t₁ / m₂ := congrArg (fun z : State => z.2.2.2) ht₁.1
    obtain ⟨c, d, ht₁cd, hcd⟩ := same_start_same_path_local hm₁ hm₂ hM X₁ Y₁ P₁ Q₁ X₂ Y₂ P₂ Q₂ t₁
      (eventually_of_mem hmem hX₁) (eventually_of_mem hmem hY₁)
      (eventually_of_mem hmem hP₁) (eventually_of_mem hmem hQ₁)
      (eventually_of_mem hmem hX₂) (eventually_of_mem hmem hY₂)
      (eventually_of_mem hmem hP₂) (eventually_of_mem hmem hQ₂)
      (hr₁ t₁ ht₁.2) hx₁ hy₁ hp₁ hq₁
    have hcd_nhds : Ioo c d ∈ 𝓝 t₁ := Ioo_mem_nhds ht₁cd.1 ht₁cd.2
    filter_upwards [hcd_nhds, hmem] with t htc htm
    obtain ⟨h1, h2, h3, h4⟩ := hcd t htc
    refine ⟨?_, htm⟩
    show γ₁ t = γ₂ t
    dsimp only [γ₁, γ₂]
    rw [h1, h2, h3, h4]
  have hu_ne : (Ioo a b ∩ u).Nonempty := by
    refine ⟨t₀, ht₀, ?_, ht₀⟩
    show γ₁ t₀ = γ₂ t₀
    dsimp only [γ₁, γ₂]
    rw [hx, hy, hp, hq]
  have hu_closed : closure u ∩ Ioo a b ⊆ u := by
    intro t₁ ⟨ht₁_cl, ht₁_Ioo⟩
    refine ⟨?_, ht₁_Ioo⟩
    have : (𝓝[u] t₁).NeBot := mem_closure_iff_nhdsWithin_neBot.mp ht₁_cl
    have h1 : Tendsto γ₁ (𝓝[u] t₁) (𝓝 (γ₁ t₁)) := (hγ₁_cont t₁ ht₁_Ioo).tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto γ₂ (𝓝[u] t₁) (𝓝 (γ₂ t₁)) := (hγ₂_cont t₁ ht₁_Ioo).tendsto.mono_left nhdsWithin_le_nhds
    have h12 : Tendsto γ₂ (𝓝[u] t₁) (𝓝 (γ₁ t₁)) :=
      h1.congr' (eventually_mem_nhdsWithin.mono (fun _ ht => ht.1))
    exact tendsto_nhds_unique h12 h2
  have hsub : Ioo a b ⊆ u :=
    isPreconnected_Ioo.subset_of_closure_inter_subset hu_open hu_ne hu_closed
  intro t ht
  have hEq : γ₁ t = γ₂ t := (hsub ht).1
  exact ⟨congrArg Prod.fst hEq,
    congrArg (fun z : State => z.2.1) hEq,
    congrArg (fun z : State => z.2.2.1) hEq,
    congrArg (fun z : State => z.2.2.2) hEq⟩

/-- Extension to the closed interval `Icc a b` when both trajectories are continuous up to the
endpoints. -/
theorem same_start_same_path_Icc {m₁ m₂ M a b t₀ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hM : 0 ≤ M)
    (ht₀ : t₀ ∈ Ioo a b)
    (X₁ Y₁ P₁ Q₁ X₂ Y₂ P₂ Q₂ : ℝ → ℝ)
    (hC₁ : ContinuousOn (fun t => (X₁ t, Y₁ t, P₁ t / m₁, Q₁ t / m₁)) (Icc a b))
    (hC₂ : ContinuousOn (fun t => (X₂ t, Y₂ t, P₂ t / m₂, Q₂ t / m₂)) (Icc a b))
    (hX₁ : ∀ t ∈ Ioo a b, HasDerivAt X₁ (deriv (fun p => HP m₁ M (X₁ t) (Y₁ t) p (Q₁ t)) (P₁ t)) t)
    (hY₁ : ∀ t ∈ Ioo a b, HasDerivAt Y₁ (deriv (fun q => HP m₁ M (X₁ t) (Y₁ t) (P₁ t) q) (Q₁ t)) t)
    (hP₁ : ∀ t ∈ Ioo a b, HasDerivAt P₁ (-deriv (fun x => HP m₁ M x (Y₁ t) (P₁ t) (Q₁ t)) (X₁ t)) t)
    (hQ₁ : ∀ t ∈ Ioo a b, HasDerivAt Q₁ (-deriv (fun y => HP m₁ M (X₁ t) y (P₁ t) (Q₁ t)) (Y₁ t)) t)
    (hX₂ : ∀ t ∈ Ioo a b, HasDerivAt X₂ (deriv (fun p => HP m₂ M (X₂ t) (Y₂ t) p (Q₂ t)) (P₂ t)) t)
    (hY₂ : ∀ t ∈ Ioo a b, HasDerivAt Y₂ (deriv (fun q => HP m₂ M (X₂ t) (Y₂ t) (P₂ t) q) (Q₂ t)) t)
    (hP₂ : ∀ t ∈ Ioo a b, HasDerivAt P₂ (-deriv (fun x => HP m₂ M x (Y₂ t) (P₂ t) (Q₂ t)) (X₂ t)) t)
    (hQ₂ : ∀ t ∈ Ioo a b, HasDerivAt Q₂ (-deriv (fun y => HP m₂ M (X₂ t) y (P₂ t) (Q₂ t)) (Y₂ t)) t)
    (hr₁ : ∀ t ∈ Ioo a b, 0 < rad (X₁ t) (Y₁ t))
    (hx : X₁ t₀ = X₂ t₀) (hy : Y₁ t₀ = Y₂ t₀)
    (hp : P₁ t₀ / m₁ = P₂ t₀ / m₂) (hq : Q₁ t₀ / m₁ = Q₂ t₀ / m₂) :
    ∀ t ∈ Icc a b,
      X₁ t = X₂ t ∧ Y₁ t = Y₂ t ∧ P₁ t / m₁ = P₂ t / m₂ ∧ Q₁ t / m₁ = Q₂ t / m₂ := by
  have hIoo := same_start_same_path_Ioo hm₁ hm₂ hM ht₀ X₁ Y₁ P₁ Q₁ X₂ Y₂ P₂ Q₂
    hX₁ hY₁ hP₁ hQ₁ hX₂ hY₂ hP₂ hQ₂ hr₁ hx hy hp hq
  let γ₁ : ℝ → State := fun t => (X₁ t, Y₁ t, P₁ t / m₁, Q₁ t / m₁)
  let γ₂ : ℝ → State := fun t => (X₂ t, Y₂ t, P₂ t / m₂, Q₂ t / m₂)
  have hEqOn : EqOn γ₁ γ₂ (Ioo a b) := fun t ht => by
    obtain ⟨h1, h2, h3, h4⟩ := hIoo t ht
    dsimp only [γ₁, γ₂]
    rw [h1, h2, h3, h4]
  have hab : a < b := ht₀.1.trans ht₀.2
  have hcl : Icc a b ⊆ closure (Ioo a b) := by
    rw [closure_Ioo hab.ne]
  intro t ht
  have hne : (𝓝[Ioo a b] t).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hcl ht)
  have h1 : Tendsto γ₁ (𝓝[Ioo a b] t) (𝓝 (γ₁ t)) :=
    (hC₁ t ht).mono_left (nhdsWithin_mono t Ioo_subset_Icc_self)
  have h2 : Tendsto γ₂ (𝓝[Ioo a b] t) (𝓝 (γ₂ t)) :=
    (hC₂ t ht).mono_left (nhdsWithin_mono t Ioo_subset_Icc_self)
  have h12 : Tendsto γ₂ (𝓝[Ioo a b] t) (𝓝 (γ₁ t)) :=
    h1.congr' (eventually_mem_nhdsWithin.mono (fun _ hs => hEqOn hs))
  have hEq : γ₁ t = γ₂ t := tendsto_nhds_unique h12 h2
  exact ⟨congrArg Prod.fst hEq,
    congrArg (fun z : State => z.2.1) hEq,
    congrArg (fun z : State => z.2.2.1) hEq,
    congrArg (fun z : State => z.2.2.2) hEq⟩

/-- **Main collecting theorem (`same_start_same_path`).**
Two bodies of masses `m₁, m₂ > 0` solving Hamilton's equations of the tower's Hamiltonian `HP m M`
on an open interval `Ioo a b` containing `t₀` (`M ≥ 0`), with the path staying away from the origin
(`0 < rad (X₁ t) (Y₁ t)` on `Ioo a b`), and sharing the same position `(X₁ t₀, Y₁ t₀) = (X₂ t₀, Y₂ t₀)`
and momentum per mass `(P₁ t₀ / m₁, Q₁ t₀ / m₁) = (P₂ t₀ / m₂, Q₂ t₀ / m₂)` at `t₀`, have the exact
same path `X₁ t = X₂ t`, `Y₁ t = Y₂ t` (and `P₁ t / m₁ = P₂ t / m₂`, `Q₁ t / m₁ = Q₂ t / m₂`) for
every `t ∈ Ioo a b`. -/
theorem same_start_same_path {m₁ m₂ M a b t₀ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hM : 0 ≤ M)
    (ht₀ : t₀ ∈ Ioo a b)
    (X₁ Y₁ P₁ Q₁ X₂ Y₂ P₂ Q₂ : ℝ → ℝ)
    (hX₁ : ∀ t ∈ Ioo a b, HasDerivAt X₁ (deriv (fun p => HP m₁ M (X₁ t) (Y₁ t) p (Q₁ t)) (P₁ t)) t)
    (hY₁ : ∀ t ∈ Ioo a b, HasDerivAt Y₁ (deriv (fun q => HP m₁ M (X₁ t) (Y₁ t) (P₁ t) q) (Q₁ t)) t)
    (hP₁ : ∀ t ∈ Ioo a b, HasDerivAt P₁ (-deriv (fun x => HP m₁ M x (Y₁ t) (P₁ t) (Q₁ t)) (X₁ t)) t)
    (hQ₁ : ∀ t ∈ Ioo a b, HasDerivAt Q₁ (-deriv (fun y => HP m₁ M (X₁ t) y (P₁ t) (Q₁ t)) (Y₁ t)) t)
    (hX₂ : ∀ t ∈ Ioo a b, HasDerivAt X₂ (deriv (fun p => HP m₂ M (X₂ t) (Y₂ t) p (Q₂ t)) (P₂ t)) t)
    (hY₂ : ∀ t ∈ Ioo a b, HasDerivAt Y₂ (deriv (fun q => HP m₂ M (X₂ t) (Y₂ t) (P₂ t) q) (Q₂ t)) t)
    (hP₂ : ∀ t ∈ Ioo a b, HasDerivAt P₂ (-deriv (fun x => HP m₂ M x (Y₂ t) (P₂ t) (Q₂ t)) (X₂ t)) t)
    (hQ₂ : ∀ t ∈ Ioo a b, HasDerivAt Q₂ (-deriv (fun y => HP m₂ M (X₂ t) y (P₂ t) (Q₂ t)) (Y₂ t)) t)
    (hr₁ : ∀ t ∈ Ioo a b, 0 < rad (X₁ t) (Y₁ t))
    (hx : X₁ t₀ = X₂ t₀) (hy : Y₁ t₀ = Y₂ t₀)
    (hp : P₁ t₀ / m₁ = P₂ t₀ / m₂) (hq : Q₁ t₀ / m₁ = Q₂ t₀ / m₂) :
    ∀ t ∈ Ioo a b,
      X₁ t = X₂ t ∧ Y₁ t = Y₂ t ∧ P₁ t / m₁ = P₂ t / m₂ ∧ Q₁ t / m₁ = Q₂ t / m₂ :=
  same_start_same_path_Ioo hm₁ hm₂ hM ht₀ X₁ Y₁ P₁ Q₁ X₂ Y₂ P₂ Q₂
    hX₁ hY₁ hP₁ hQ₁ hX₂ hY₂ hP₂ hQ₂ hr₁ hx hy hp hq

end

#print axioms same_start_same_path

end Mixed.Gravity.EquivalenceUniquePath
