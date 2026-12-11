import Mathlib
import Physics.Gravity.TwoRulesGiveSchwarzschild
import Mixed.Gravity.EinsteinAtRestFromTheShares
import Mixed.Gravity.EinsteinAtRestWithSource
import Physics.Gravity.EinsteinFirstOrderFromTheShares

/-!
# Linearized Einstein tensor of `hShares U` as the `ε = 0` derivative of exact `einstein4`

**Records:** CRY-792
**Shows:**
- **Metric identification and inverse at `ε = 0` (`g4_eq_gShares`, `g4_zero_eq_eta4`, `g4_mul_g4i_near_zero`):**
- The exact static metric `g4 U` (`static4 (NF U) (psiF U)`) from `EinsteinAtRestWithSource` coincides pointwise with `gShares U` from `EinsteinFirstOrderFromTheShares`.
- For any `U` that is `C²` at `space4 X` (`ContDiffAt ℝ 2 U (space4 X)`), on an open neighbourhood `W` of `space4 X` and for all `|ε| < 2 / (|U (space4 X)| + 1)`, the rescaled excess `ε • U` stays strictly inside `(-2, 2)`, satisfies `Excess`, and `g4 (ε • U) X * g4i (ε • U) X = 1`.
- **Componentwise `HasDerivAt` of exact `einstein4` at `ε = 0` (`einstein4_hasDerivAt_zero`):**
- `(0, 0)`: `einstein4 (g4 (ε • U)) (g4i (ε • U)) X 0 0 = ε * (-2 * ΔU(x) * N(ε U(x))² / ψ(ε U(x))⁵)` near `ε = 0`, whose derivative at `ε = 0` is `-2 ΔU(x) = linEinstein (hShares U) X 0 0`.
**Does not show:**
- Time-dependent metrics or perturbations beyond the static isotropic model shares `g4` / `gShares`.
- Second-order (`O(ε²)`) and higher Einstein tensor expansions (explicitly, `G_{ij}` starts at `O(ε²)`).
- Derivation of the working rules `N = α/ω`, `ψ = 2ω` or of any matter stress-energy law.
- `hU : ContDiffAt ℝ 2 U (space4 X)` (local `C²` regularity of `U` at `space4 X`; no bound on `|U|`, no smallness of `U`, and no PDE such as `ΔU = 0` or Poisson's equation is assumed).
**Rests on:** none (mathematics only)
-/

namespace Mixed.Gravity.EinsteinFirstOrderTied

open Real Filter Topology Finset
open scoped ContDiff
open Physics.Gravity.TwoRulesGiveSchwarzschild
open Mixed.Gravity.EinsteinAtRestFromTheShares
open Mixed.Gravity.EinsteinAtRestWithSource
open Physics.Gravity.EinsteinFirstOrderFromTheShares
  (gShares hShares linEinstein linRicci linScalarCurv linRicciFromChristoffel laplacian3
    gShares_hasDerivAt_eps partialS3_eq_fderiv partialS3_snd_eq_fderiv partialS3_comm
    einstein_hShares_components)

private lemma update3_eq_add_smul' (x : Fin 3 → ℝ) (a : Fin 3) (s : ℝ) :
    update3 x a s = x + (s - x a) • Pi.single a (1 : ℝ) := by
  ext j
  by_cases h : j = a
  · subst h; simp [update3]
  · simp [update3, h]

private lemma hasDerivAt_update3' (x : Fin 3 → ℝ) (a : Fin 3) :
    HasDerivAt (fun s => update3 x a s) (Pi.single a (1 : ℝ)) (x a) := by
  have hfun : (fun s => update3 x a s) = fun s => x + (s - x a) • Pi.single a (1 : ℝ) := by
    ext s j; exact congrFun (update3_eq_add_smul' x a s) j
  rw [hfun]
  have hs : HasDerivAt (fun s : ℝ => s - x a) 1 (x a) := by
    simpa using (hasDerivAt_id' (x a)).sub_const (x a)
  simpa using (hs.smul_const (Pi.single a (1 : ℝ))).const_add x

private lemma partialS3_hasDerivAt_of_contDiffAt {f : (Fin 3 → ℝ) → ℝ} {y : Fin 3 → ℝ}
    (hf : ContDiffAt ℝ 2 f y) (a : Fin 3) :
    HasDerivAt (fun s => f (update3 y a s)) (partialS3 f a y) (y a) := by
  have hd : DifferentiableAt ℝ f y := hf.differentiableAt two_ne_zero
  have hf' : HasFDerivAt f (fderiv ℝ f y) (update3 y a (y a)) := by
    simpa [update3_eq_self] using hd.hasFDerivAt
  have hcomp := hf'.comp_hasDerivAt (y a) (hasDerivAt_update3' y a)
  have heq : partialS3 f a y = fderiv ℝ f y (Pi.single a 1) :=
    partialS3_eq_fderiv hd a
  rwa [← heq] at hcomp

private lemma partialS3_snd_hasDerivAt_of_contDiffAt {f : (Fin 3 → ℝ) → ℝ} {y : Fin 3 → ℝ}
    (hf : ContDiffAt ℝ 2 f y) (a b : Fin 3) :
    HasDerivAt (fun s => partialS3 f b (update3 y a s))
      (partialS3 (fun z => partialS3 f b z) a y) (y a) := by
  obtain ⟨u, hu, h'u⟩ :=
    (hf.of_le le_rfl).contDiffOn (m := 2) (by simp) (by simp)
  rcases mem_nhds_iff.1 hu with ⟨v, vu, v_open, yv⟩
  have hev : (fun s => partialS3 f b (update3 y a s)) =ᶠ[𝓝 (y a)]
      (fun s => fderiv ℝ f (update3 y a s) (Pi.single b 1)) := by
    have hmem : ∀ᶠ s in 𝓝 (y a), update3 y a s ∈ v :=
      (continuous_update3 y a).continuousAt.preimage_mem_nhds
        (v_open.mem_nhds (by simpa [update3_eq_self] using yv))
    filter_upwards [hmem] with s hs
    have hd : DifferentiableAt ℝ f (update3 y a s) :=
      ((h'u.mono vu (update3 y a s) hs).contDiffAt (v_open.mem_nhds hs)).differentiableAt
        two_ne_zero
    exact partialS3_eq_fderiv hd b
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) y :=
    (hf.fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt one_ne_zero
  have hclm := hdf.hasFDerivAt.clm_apply (hasFDerivAt_const (Pi.single b (1 : ℝ)) y)
  rw [← update3_eq_self y a] at hclm
  have hcomp := hclm.comp_hasDerivAt (y a) (hasDerivAt_update3' y a)
  have hcomp' : HasDerivAt (fun s => fderiv ℝ f (update3 y a s) (Pi.single b 1))
      (fderiv ℝ (fderiv ℝ f) y (Pi.single a 1) (Pi.single b 1)) (y a) := by
    simpa [Function.comp_def] using hcomp
  have hsnd : partialS3 (fun z => partialS3 f b z) a y =
      fderiv ℝ (fderiv ℝ f) y (Pi.single a 1) (Pi.single b 1) :=
    partialS3_snd_eq_fderiv hf b a
  exact (hcomp'.congr_of_eventuallyEq hev).congr_deriv hsnd.symm

/-- `g4 U` from `EinsteinAtRestWithSource` coincides pointwise with `gShares U` from
`EinsteinFirstOrderFromTheShares`. -/
theorem g4_eq_gShares (U : (Fin 3 → ℝ) → ℝ) (X : Fin 4 → ℝ) :
    g4 U X = gShares U X := by
  have hsp : space4 X = Physics.Gravity.EinsteinFirstOrderFromTheShares.space4 X := rfl
  ext μ ν
  fin_cases μ <;> fin_cases ν <;>
    simp [g4, static4, NF, psiF, gShares, hsp]

/-- At `ε = 0`, `g4 (fun x => 0 * U x) X` is flat Minkowski `eta4`. -/
theorem g4_zero_eq_eta4 (U : (Fin 3 → ℝ) → ℝ) (X : Fin 4 → ℝ) :
    g4 (fun x => (0 : ℝ) * U x) X =
      Physics.Gravity.EinsteinFirstOrderFromTheShares.eta4 := by
  have hN0 : N (0 : ℝ) = 1 := by
    rw [N_form (by norm_num : (-2 : ℝ) < 0)]
    norm_num
  have hP0 : psi (0 : ℝ) = 1 := by
    rw [psi_form]
    norm_num
  ext μ ν
  fin_cases μ <;> fin_cases ν <;>
    simp [g4, static4, NF, psiF, hN0, hP0,
      Physics.Gravity.EinsteinFirstOrderFromTheShares.eta4]

private lemma lapU_partialS3_eq_laplacian3 (U : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) :
    lapU (fun y a b => partialS3 (fun z => partialS3 U b z) a y) x = laplacian3 U x := by
  unfold lapU laplacian3
  rw [Fin.sum_univ_three]
  rfl

private lemma exists_excess_nhds {U : (Fin 3 → ℝ) → ℝ} {x₀ : Fin 3 → ℝ}
    (hU : ContDiffAt ℝ 2 U x₀) :
    ∃ W : Set (Fin 3 → ℝ), IsOpen W ∧ x₀ ∈ W ∧
      (∀ y ∈ W, |U y| < |U x₀| + 1) ∧
      (∀ y ∈ W, ∀ a : Fin 3, HasDerivAt (fun s => U (update3 y a s)) (partialS3 U a y) (y a)) ∧
      (∀ y ∈ W, ∀ a b : Fin 3,
        HasDerivAt (fun s => partialS3 U b (update3 y a s))
          (partialS3 (fun z => partialS3 U b z) a y) (y a)) ∧
      (∀ a b : Fin 3,
        partialS3 (fun z => partialS3 U b z) a x₀ =
          partialS3 (fun z => partialS3 U a z) b x₀) := by
  obtain ⟨u, hu, h'u⟩ :=
    (hU.of_le le_rfl).contDiffOn (m := 2) (by simp) (by simp)
  have hbd : ∀ᶠ y in 𝓝 x₀, |U y| < |U x₀| + 1 := by
    have hdist : ∀ᶠ y in 𝓝 x₀, dist (U y) (U x₀) < 1 :=
      Metric.tendsto_nhds.1 hU.continuousAt 1 one_pos
    filter_upwards [hdist] with y hy
    rw [Real.dist_eq] at hy
    linarith [abs_sub_abs_le_abs_sub (U y) (U x₀)]
  rcases mem_nhds_iff.1 (Filter.inter_mem hu hbd) with ⟨W, hW_sub, hW_open, hxW⟩
  refine ⟨W, hW_open, hxW, fun y hy => (hW_sub hy).2, ?_, ?_, ?_⟩
  · intro y hy a
    have hy_cd : ContDiffAt ℝ 2 U y :=
      ((h'u.mono (fun z hz => (hW_sub hz).1) y hy).contDiffAt (hW_open.mem_nhds hy))
    exact partialS3_hasDerivAt_of_contDiffAt hy_cd a
  · intro y hy a b
    have hy_cd : ContDiffAt ℝ 2 U y :=
      ((h'u.mono (fun z hz => (hW_sub hz).1) y hy).contDiffAt (hW_open.mem_nhds hy))
    exact partialS3_snd_hasDerivAt_of_contDiffAt hy_cd a b
  · intro a b
    exact partialS3_comm hU b a

private lemma excess_rescaled {U : (Fin 3 → ℝ) → ℝ} {x₀ : Fin 3 → ℝ}
    {W : Set (Fin 3 → ℝ)} (hW_open : IsOpen W)
    (hW_bd : ∀ y ∈ W, |U y| < |U x₀| + 1)
    (hd1 : ∀ y ∈ W, ∀ a : Fin 3, HasDerivAt (fun s => U (update3 y a s)) (partialS3 U a y) (y a))
    (hd2 : ∀ y ∈ W, ∀ a b : Fin 3,
      HasDerivAt (fun s => partialS3 U b (update3 y a s))
        (partialS3 (fun z => partialS3 U b z) a y) (y a))
    {ε : ℝ} (hε : |ε| < 2 / (|U x₀| + 1)) :
    Excess (fun y => ε * U y)
      (fun y a => ε * partialS3 U a y)
      (fun y a b => ε * partialS3 (fun z => partialS3 U b z) a y) W := by
  have hB : 0 < |U x₀| + 1 := by positivity
  refine ⟨hW_open, ?_, ?_, ?_⟩
  · intro y hy
    have hyB : |U y| < |U x₀| + 1 := hW_bd y hy
    have hmul : |ε * U y| < 2 := by
      rw [abs_mul]
      calc |ε| * |U y| ≤ |ε| * (|U x₀| + 1) := by
              exact mul_le_mul_of_nonneg_left hyB.le (abs_nonneg ε)
        _ < (2 / (|U x₀| + 1)) * (|U x₀| + 1) := by
              exact mul_lt_mul_of_pos_right hε hB
        _ = 2 := by field_simp [hB.ne']
    exact abs_lt.1 hmul
  · intro y hy a
    exact (hd1 y hy a).const_mul ε
  · intro y hy a b
    exact (hd2 y hy a b).const_mul ε

/-- On a neighbourhood of `ε = 0`, `g4 (ε • U) X` and `g4i (ε • U) X` are matrix inverses. -/
theorem g4_mul_g4i_near_zero (U : (Fin 3 → ℝ) → ℝ) (X : Fin 4 → ℝ) :
    ∀ᶠ ε in 𝓝 (0 : ℝ),
      g4 (fun x => ε * U x) X * g4i (fun x => ε * U x) X = 1 := by
  set u := U (space4 X)
  set B : ℝ := |u| + 1
  have hB : 0 < B := by positivity
  have hmem : ∀ᶠ ε in 𝓝 (0 : ℝ), ε ∈ Metric.ball (0 : ℝ) (2 / B) :=
    Metric.ball_mem_nhds 0 (by positivity)
  filter_upwards [hmem] with ε hε
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hε
  have huB : |u| < B := by dsimp [B]; linarith
  have hmul : |ε * u| < 2 := by
    rw [abs_mul]
    calc |ε| * |u| ≤ |ε| * B := mul_le_mul_of_nonneg_left huB.le (abs_nonneg ε)
      _ < (2 / B) * B := mul_lt_mul_of_pos_right hε hB
      _ = 2 := by field_simp [hB.ne']
  have hrange := abs_lt.1 hmul
  have hN : NF (fun x => ε * U x) (space4 X) ≠ 0 := by
    unfold NF
    rw [N_form hrange.1]
    have h1 : 0 < 2 - ε * u := by linarith [hrange.2]
    have h2 : 0 < 2 + ε * u := by linarith [hrange.1]
    change (2 - ε * u) / (2 + ε * u) ≠ 0
    positivity
  have hP : psiF (fun x => ε * U x) (space4 X) ≠ 0 := by
    unfold psiF
    rw [psi_form]
    have h1 : -2 < ε * u := hrange.1
    change 1 + ε * u / 2 ≠ 0
    linarith
  exact static4_mul_inv hN hP

private lemma hasDerivAt_N_eps (u : ℝ) :
    HasDerivAt (fun ε => N (ε * u)) (-u) 0 := by
  have hev : (fun ε => N (ε * u)) =ᶠ[𝓝 (0 : ℝ)]
      (fun ε => (2 - ε * u) / (2 + ε * u)) := by
    have hcont : Continuous (fun ε : ℝ => ε * u) := continuous_id.mul continuous_const
    have hmem : ∀ᶠ ε in 𝓝 (0 : ℝ), -2 < ε * u :=
      hcont.continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds (by norm_num))
    filter_upwards [hmem] with ε hε
    exact N_form hε
  have hnum : HasDerivAt (fun ε : ℝ => 2 - ε * u) (-u) 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) 2).fun_sub ((hasDerivAt_id' (0 : ℝ)).mul_const u)
  have hden : HasDerivAt (fun ε : ℝ => 2 + ε * u) u 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) 2).fun_add ((hasDerivAt_id' (0 : ℝ)).mul_const u)
  have hq := hnum.fun_div hden (by norm_num)
  refine (hq.congr_of_eventuallyEq hev).congr_deriv ?_
  norm_num
  ring

private lemma hasDerivAt_psi_eps (u : ℝ) :
    HasDerivAt (fun ε => psi (ε * u)) (u / 2) 0 := by
  have hfun : (fun ε : ℝ => psi (ε * u)) = fun ε => 1 + ε * u / 2 := by
    ext ε; rw [psi_form]
  rw [hfun]
  have h := (((hasDerivAt_id' (0 : ℝ)).mul_const u).div_const 2).const_add 1
  refine h.congr_deriv ?_
  ring

/-- **Componentwise `HasDerivAt` of exact `einstein4` at `ε = 0` equals `linEinstein (hShares U)`.** -/
theorem einstein4_hasDerivAt_zero {U : (Fin 3 → ℝ) → ℝ} {X : Fin 4 → ℝ}
    (hU : ContDiffAt ℝ 2 U (space4 X)) (μ ν : Fin 4) :
    HasDerivAt
      (fun ε => einstein4 (g4 (fun x => ε * U x)) (g4i (fun x => ε * U x)) X μ ν)
      (linEinstein (hShares U) X μ ν) 0 := by
  set x₀ := space4 X
  set u := U x₀
  set dU : (Fin 3 → ℝ) → Fin 3 → ℝ := fun y a => partialS3 U a y
  set ddU : (Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ :=
    fun y a b => partialS3 (fun z => partialS3 U b z) a y
  obtain ⟨W, hW_open, hxW, hW_bd, hd1, hd2, hsym⟩ := exists_excess_nhds hU
  set B : ℝ := |u| + 1
  have hB : 0 < B := by positivity
  have hball : ∀ᶠ ε in 𝓝 (0 : ℝ), ε ∈ Metric.ball (0 : ℝ) (2 / B) :=
    Metric.ball_mem_nhds 0 (by positivity)
  have hc := einstein_hShares_components hU
  have hN0 : N (0 * u) = 1 := by
    rw [zero_mul, N_form (by norm_num : (-2 : ℝ) < 0)]; norm_num
  have hP0 : psi (0 * u) = 1 := by
    rw [zero_mul, psi_form]; norm_num
  rcases Fin.eq_zero_or_eq_succ μ with rfl | ⟨i, rfl⟩
  · rcases Fin.eq_zero_or_eq_succ ν with rfl | ⟨j, rfl⟩
    · -- `(0, 0)` component
      have hev : (fun ε => einstein4 (g4 (fun x => ε * U x)) (g4i (fun x => ε * U x)) X 0 0)
          =ᶠ[𝓝 (0 : ℝ)]
          (fun ε => ε * (-2 * laplacian3 U x₀ * N (ε * u) ^ 2 / psi (ε * u) ^ 5)) := by
        filter_upwards [hball] with ε hε
        rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hε
        have hE := excess_rescaled hW_open hW_bd hd1 hd2 hε
        have hsymε : ∀ a b : Fin 3, ε * ddU x₀ a b = ε * ddU x₀ b a := fun a b => by
          dsimp only [ddU]; rw [hsym a b]
        rw [einstein4_00 hE hxW hsymε, (scalarCurv3_psi hE hxW hsymε).2]
        have hlap : lapU (fun y a b => ε * ddU y a b) x₀ = ε * laplacian3 U x₀ := by
          have h1 : lapU (fun y a b => ε * ddU y a b) x₀ = ε * lapU ddU x₀ := by
            unfold lapU; ring
          rw [h1, lapU_partialS3_eq_laplacian3 U x₀]
        change (N (ε * u) ^ 2) * (-4 * lapU (fun y a b => ε * ddU y a b) x₀ /
          psi (ε * u) ^ 5) / 2 = _
        rw [hlap]
        ring
      have hfactor : ∃ f' : ℝ,
          HasDerivAt (fun ε => -2 * laplacian3 U x₀ * N (ε * u) ^ 2 / psi (ε * u) ^ 5) f' 0 := by
        have hNsq := (hasDerivAt_N_eps u).fun_pow 2
        have hP5 := (hasDerivAt_psi_eps u).fun_pow 5
        have hnum := hNsq.const_mul (-2 * laplacian3 U x₀)
        have hden0 : psi (0 * u) ^ 5 ≠ 0 := by rw [hP0]; norm_num
        exact ⟨_, hnum.fun_div hP5 hden0⟩
      obtain ⟨f', hf'⟩ := hfactor
      have hprod := (hasDerivAt_id' (0 : ℝ)).fun_mul hf'
      have hval : 1 * (-2 * laplacian3 U x₀ * N (0 * u) ^ 2 / psi (0 * u) ^ 5) + 0 * f' =
          linEinstein (hShares U) X 0 0 := by
        have hlap_eq : laplacian3 U x₀ =
            laplacian3 U (Physics.Gravity.EinsteinFirstOrderFromTheShares.space4 X) := rfl
        rw [hN0, hP0, hc.2.2.2.2.2.1, hlap_eq]
        ring
      exact (hprod.congr_of_eventuallyEq hev).congr_deriv hval
    · -- `(0, j.succ)` component
      have hev : (fun ε => einstein4 (g4 (fun x => ε * U x)) (g4i (fun x => ε * U x)) X 0 j.succ)
          =ᶠ[𝓝 (0 : ℝ)] (fun _ => (0 : ℝ)) := by
        filter_upwards [hball] with ε hε
        rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hε
        have hE := excess_rescaled hW_open hW_bd hd1 hd2 hε
        have hsymε : ∀ a b : Fin 3, ε * ddU x₀ a b = ε * ddU x₀ b a := fun a b => by
          dsimp only [ddU]; rw [hsym a b]
        exact (einstein4_0i hE hxW hsymε j).1
      have hlin0 : linEinstein (hShares U) X 0 j.succ = 0 :=
        hc.2.2.2.2.2.2.2.1 0 j.succ (by simp)
      rw [hlin0]
      exact (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev
  · rcases Fin.eq_zero_or_eq_succ ν with rfl | ⟨j, rfl⟩
    · -- `(i.succ, 0)` component
      have hev : (fun ε => einstein4 (g4 (fun x => ε * U x)) (g4i (fun x => ε * U x)) X i.succ 0)
          =ᶠ[𝓝 (0 : ℝ)] (fun _ => (0 : ℝ)) := by
        filter_upwards [hball] with ε hε
        rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hε
        have hE := excess_rescaled hW_open hW_bd hd1 hd2 hε
        have hsymε : ∀ a b : Fin 3, ε * ddU x₀ a b = ε * ddU x₀ b a := fun a b => by
          dsimp only [ddU]; rw [hsym a b]
        exact (einstein4_0i hE hxW hsymε i).2
      have hlin0 : linEinstein (hShares U) X i.succ 0 = 0 :=
        hc.2.2.2.2.2.2.2.1 i.succ 0 (by simp)
      rw [hlin0]
      exact (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev
    · -- `(i.succ, j.succ)` component
      set C : ℝ := 2 * (u * (ddU x₀ i j - (if i = j then lapU ddU x₀ else 0)) -
        3 * dU x₀ i * dU x₀ j + (if i = j then gradSqU dU x₀ else 0))
      have hev :
          (fun ε => einstein4 (g4 (fun x => ε * U x)) (g4i (fun x => ε * U x)) X i.succ j.succ)
          =ᶠ[𝓝 (0 : ℝ)] (fun ε => ε ^ 2 * C / (4 - (ε * u) ^ 2)) := by
        filter_upwards [hball] with ε hε
        rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hε
        have hE := excess_rescaled hW_open hW_bd hd1 hd2 hε
        have hsymε : ∀ a b : Fin 3, ε * ddU x₀ a b = ε * ddU x₀ b a := fun a b => by
          dsimp only [ddU]; rw [hsym a b]
        rw [einstein4_ij hE hxW hsymε i j]
        have hlap : lapU (fun y a b => ε * ddU y a b) x₀ = ε * lapU ddU x₀ := by
          unfold lapU; ring
        have hgrad : gradSqU (fun y a => ε * dU y a) x₀ = ε ^ 2 * gradSqU dU x₀ := by
          unfold gradSqU; ring
        dsimp only [C]
        rw [hlap, hgrad]
        by_cases hij : i = j <;> simp [hij] <;> ring
      have hsq : HasDerivAt (fun ε : ℝ => ε ^ 2) 0 0 := by
        simpa using (hasDerivAt_pow 2 (0 : ℝ))
      have hden_deriv : HasDerivAt (fun ε : ℝ => 4 - (ε * u) ^ 2) 0 0 := by
        have h1 : HasDerivAt (fun ε : ℝ => (ε * u) ^ 2) 0 0 := by
          have hm : HasDerivAt (fun ε : ℝ => ε * u) u 0 := by
            simpa using (hasDerivAt_id' (0 : ℝ)).mul_const u
          simpa using hm.fun_pow 2
        simpa using (hasDerivAt_const (0 : ℝ) 4).fun_sub h1
      have hq := (hsq.mul_const C).fun_div hden_deriv (by norm_num)
      have hval : (0 * C * (4 - (0 * u) ^ 2) - 0 ^ 2 * C * 0) / (4 - (0 * u) ^ 2) ^ 2 =
          linEinstein (hShares U) X i.succ j.succ := by
        rw [hc.2.2.2.2.2.2.2.1 i.succ j.succ (by simp)]
        ring
      exact (hq.congr_of_eventuallyEq hev).congr_deriv hval

/-- **`HasDerivAt` of exact `scalarCurv4` at `ε = 0` equals `linScalarCurv (hShares U)`.** -/
theorem scalarCurv4_hasDerivAt_zero {U : (Fin 3 → ℝ) → ℝ} {X : Fin 4 → ℝ}
    (hU : ContDiffAt ℝ 2 U (space4 X)) :
    HasDerivAt
      (fun ε => scalarCurv4 (g4 (fun x => ε * U x)) (g4i (fun x => ε * U x)) X)
      (linScalarCurv (hShares U) X) 0 := by
  set x₀ := space4 X
  set u := U x₀
  set ddU : (Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ :=
    fun y a b => partialS3 (fun z => partialS3 U b z) a y
  obtain ⟨W, hW_open, hxW, hW_bd, hd1, hd2, hsym⟩ := exists_excess_nhds hU
  set B : ℝ := |u| + 1
  have hB : 0 < B := by positivity
  have hball : ∀ᶠ ε in 𝓝 (0 : ℝ), ε ∈ Metric.ball (0 : ℝ) (2 / B) :=
    Metric.ball_mem_nhds 0 (by positivity)
  have hc := einstein_hShares_components hU
  have hP0 : psi (0 * u) = 1 := by
    rw [zero_mul, psi_form]; norm_num
  have hev : (fun ε => scalarCurv4 (g4 (fun x => ε * U x)) (g4i (fun x => ε * U x)) X)
      =ᶠ[𝓝 (0 : ℝ)]
      (fun ε => ε * (2 * laplacian3 U x₀ * (2 * psi (ε * u) - 3) /
        (psi (ε * u) ^ 5 * (2 - psi (ε * u))))) := by
    filter_upwards [hball] with ε hε
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hε
    have hE := excess_rescaled hW_open hW_bd hd1 hd2 hε
    have hsymε : ∀ a b : Fin 3, ε * ddU x₀ a b = ε * ddU x₀ b a := fun a b => by
      dsimp only [ddU]; rw [hsym a b]
    rw [scalarCurv4_static hE hxW hsymε]
    have hlap : lapU (fun y a b => ε * ddU y a b) x₀ = ε * laplacian3 U x₀ := by
      have h1 : lapU (fun y a b => ε * ddU y a b) x₀ = ε * lapU ddU x₀ := by
        unfold lapU; ring
      rw [h1, lapU_partialS3_eq_laplacian3 U x₀]
    rw [hlap]
    ring
  have hfactor : ∃ f' : ℝ, HasDerivAt (fun ε =>
      2 * laplacian3 U x₀ * (2 * psi (ε * u) - 3) / (psi (ε * u) ^ 5 * (2 - psi (ε * u)))) f' 0 := by
    have hP := hasDerivAt_psi_eps u
    have hnum := (((hP.const_mul 2).sub_const 3).const_mul (2 * laplacian3 U x₀))
    have hden := (hP.fun_pow 5).fun_mul ((hasDerivAt_const (0 : ℝ) 2).fun_sub hP)
    have hden0 : psi (0 * u) ^ 5 * (2 - psi (0 * u)) ≠ 0 := by rw [hP0]; norm_num
    exact ⟨_, hnum.fun_div hden hden0⟩
  obtain ⟨f', hf'⟩ := hfactor
  have hprod := (hasDerivAt_id' (0 : ℝ)).fun_mul hf'
  have hval : 1 * (2 * laplacian3 U x₀ * (2 * psi (0 * u) - 3) /
      (psi (0 * u) ^ 5 * (2 - psi (0 * u)))) + 0 * f' = linScalarCurv (hShares U) X := by
    have hlap_eq : laplacian3 U x₀ =
        laplacian3 U (Physics.Gravity.EinsteinFirstOrderFromTheShares.space4 X) := rfl
    rw [hP0, hc.2.2.2.2.1, hlap_eq]
    ring
  exact (hprod.congr_of_eventuallyEq hev).congr_deriv hval

/-- **`HasDerivAt` of exact `ricci4` at `ε = 0` equals `linRicci (hShares U)`.** -/
theorem ricci4_hasDerivAt_zero {U : (Fin 3 → ℝ) → ℝ} {X : Fin 4 → ℝ}
    (hU : ContDiffAt ℝ 2 U (space4 X)) (μ ν : Fin 4) :
    HasDerivAt
      (fun ε => ricci4 (g4 (fun x => ε * U x)) (g4i (fun x => ε * U x)) X μ ν)
      (linRicci (hShares U) X μ ν) 0 := by
  have hfun :
      (fun ε => ricci4 (g4 (fun x => ε * U x)) (g4i (fun x => ε * U x)) X μ ν) =
      fun ε =>
        einstein4 (g4 (fun x => ε * U x)) (g4i (fun x => ε * U x)) X μ ν +
        (1 / 2) * scalarCurv4 (g4 (fun x => ε * U x)) (g4i (fun x => ε * U x)) X *
          g4 (fun x => ε * U x) X μ ν := by
    ext ε
    simp [einstein4]
  rw [hfun]
  have hG := einstein4_hasDerivAt_zero hU μ ν
  have hR := scalarCurv4_hasDerivAt_zero hU
  have hg : HasDerivAt (fun ε => g4 (fun x => ε * U x) X μ ν) (hShares U X μ ν) 0 := by
    have heq : (fun ε => g4 (fun x => ε * U x) X μ ν) =
        fun ε => gShares (fun x => ε * U x) X μ ν := by
      ext ε; exact congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M μ ν)
        (g4_eq_gShares (fun x => ε * U x) X)
    rw [heq]
    exact gShares_hasDerivAt_eps U X μ ν
  have hR0 : scalarCurv4 (g4 (fun x => (0 : ℝ) * U x)) (g4i (fun x => (0 : ℝ) * U x)) X = 0 := by
    obtain ⟨W, hW_open, hxW, hW_bd, hd1, hd2, hsym⟩ := exists_excess_nhds hU
    have hE := excess_rescaled hW_open hW_bd hd1 hd2 (ε := (0 : ℝ)) (by norm_num; positivity)
    have hsym0 : ∀ a b : Fin 3, (0 : ℝ) * partialS3 (fun z => partialS3 U b z) a (space4 X) =
        (0 : ℝ) * partialS3 (fun z => partialS3 U a z) b (space4 X) := by
      intro a b; simp
    rw [scalarCurv4_static hE hxW hsym0]
    unfold lapU
    simp
  have hprod := (hR.const_mul (1 / 2)).fun_mul hg
  have hsum := hG.fun_add hprod
  refine hsum.congr_deriv ?_
  have hg0 : g4 (fun x => (0 : ℝ) * U x) X μ ν =
      Physics.Gravity.EinsteinFirstOrderFromTheShares.eta4 μ ν :=
    congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M μ ν) (g4_zero_eq_eta4 U X)
  rw [hR0, hg0]
  unfold linEinstein
  ring

/-- Global `ContDiff ℝ 2 U` corollary: componentwise `HasDerivAt` of `einstein4` at `ε = 0`
for all spacetime points `X` and components `μ, ν`. -/
theorem first_order_is_the_derivative_global (U : (Fin 3 → ℝ) → ℝ) (hU : ContDiff ℝ 2 U) :
    ∀ X : Fin 4 → ℝ, ∀ μ ν : Fin 4,
      HasDerivAt
        (fun ε => einstein4 (g4 (fun x => ε * U x)) (g4i (fun x => ε * U x)) X μ ν)
        (linEinstein (hShares U) X μ ν) 0 := by
  intro X μ ν
  exact einstein4_hasDerivAt_zero hU.contDiffAt μ ν

/-- **Collecting theorem (`CRY-070`): the linearized Einstein tensor `linEinstein (hShares U)`
is the exact `ε = 0` derivative of `einstein4` of the tower's shares metric `g4 (ε • U)`,
component by component, for any general `U` that is `C²` at `space4 X`.** -/
theorem first_order_is_the_derivative (U : (Fin 3 → ℝ) → ℝ) (X : Fin 4 → ℝ)
    (hU : ContDiffAt ℝ 2 U (space4 X)) :
    g4 U X = gShares U X ∧
    (∀ᶠ ε in 𝓝 (0 : ℝ), g4 (fun x => ε * U x) X * g4i (fun x => ε * U x) X = 1) ∧
    (∀ μ ν : Fin 4,
      HasDerivAt (fun ε => g4 (fun x => ε * U x) X μ ν) (hShares U X μ ν) 0) ∧
    (∀ μ ν : Fin 4,
      HasDerivAt
        (fun ε => einstein4 (g4 (fun x => ε * U x)) (g4i (fun x => ε * U x)) X μ ν)
        (linEinstein (hShares U) X μ ν) 0) ∧
    HasDerivAt
      (fun ε => scalarCurv4 (g4 (fun x => ε * U x)) (g4i (fun x => ε * U x)) X)
      (linScalarCurv (hShares U) X) 0 ∧
    (∀ μ ν : Fin 4,
      HasDerivAt
        (fun ε => ricci4 (g4 (fun x => ε * U x)) (g4i (fun x => ε * U x)) X μ ν)
        (linRicci (hShares U) X μ ν) 0 ∧
      linRicci (hShares U) X μ ν = linRicciFromChristoffel (hShares U) X μ ν) := by
  refine ⟨g4_eq_gShares U X, g4_mul_g4i_near_zero U X, ?_, ?_,
    scalarCurv4_hasDerivAt_zero hU, ?_⟩
  · intro μ ν
    have heq : (fun ε => g4 (fun x => ε * U x) X μ ν) =
        fun ε => gShares (fun x => ε * U x) X μ ν := by
      ext ε; exact congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M μ ν)
        (g4_eq_gShares (fun x => ε * U x) X)
    rw [heq]
    exact gShares_hasDerivAt_eps U X μ ν
  · intro μ ν
    exact einstein4_hasDerivAt_zero hU μ ν
  · intro μ ν
    exact ⟨ricci4_hasDerivAt_zero hU μ ν,
      ((einstein_hShares_components hU).1 μ ν).symm⟩

end Mixed.Gravity.EinsteinFirstOrderTied

#print axioms Mixed.Gravity.EinsteinFirstOrderTied.first_order_is_the_derivative
