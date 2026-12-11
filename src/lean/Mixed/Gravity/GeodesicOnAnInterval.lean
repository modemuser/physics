import Mathlib
import Physics.Gravity.TwoRulesGiveSchwarzschild
import Mixed.Gravity.GravityPremisesOnTheTower
import Mixed.Gravity.EinsteinAtRestFromTheShares
import Physics.Gravity.GeodesicFromTheShares
import Mixed.Gravity.GeodesicWithAngles

/-!
# Hamilton ⇔ geodesic on an open interval of proper time, and `H_ray3` is the model's `chain H`

**Records:** CRY-816
**Shows:**
- `geodesic_on_an_interval_with_momentum` and `geodesic_on_an_interval` (the equivalence, both ways, all four components of the geodesic equation, on `(a, b)`).
- `H ray3 restricts to chain H`: for all `M m X Y P Q`, `H ray3 M m ![X, Y, 0] ![P, Q, 0] = chain H (fun k => √(m² + k²)) M X Y P Q`.
**Does not show:**
- No statement about what happens at or beyond `|x| = M/2` (no extension of the curve across the end of the interval). The `p`-free form has the initial conditions given at one point `τ₀ ∈ (a, b)`, not at the ends. Nothing here derives the shares' metric: it is the hypothesis of the imported definitions.
**Rests on:** ClockAndRulerRules, HamiltonianMotion, HarmonicShares, RadialHarmonicExcess
-/

namespace Mixed.Gravity.GeodesicOnAnInterval

open Real Filter Topology Finset
open Physics.Gravity.TwoRulesGiveSchwarzschild
open Mixed.Gravity.EinsteinAtRestFromTheShares
open Physics.Gravity.GeodesicFromTheShares
open Mixed.Gravity.GeodesicWithAngles

/-! ## Local curve derivatives (restated from the Batch2 file, with the outside condition only
near `τ`) -/

lemma hasDerivAt_r3_curve {x x' : ℝ → Fin 3 → ℝ} {τ : ℝ}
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

lemma hasDerivAt_psiShares_curve {M : ℝ} (hM : 0 ≤ M) {x x' : ℝ → Fin 3 → ℝ} {τ : ℝ}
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

/-- The clock's derivative along a curve; the outside condition is only needed near `τ`. -/
lemma hasDerivAt_NShares_curve {M : ℝ} (hM : 0 ≤ M) {x x' : ℝ → Fin 3 → ℝ} {τ : ℝ}
    (hMr : ∀ᶠ s in 𝓝 τ, M < 2 * r3 (x s))
    (hx : ∀ i : Fin 3, HasDerivAt (fun s => x s i) (x' τ i) τ) :
    HasDerivAt (fun s => N (M / r3 (x s))) (∑ i : Fin 3, dNShares M (x τ) i * x' τ i) τ := by
  have hMτ : M < 2 * r3 (x τ) := hMr.self_of_nhds
  have hx0 : x τ ≠ 0 := space_ne_zero_of_outside hM hMτ
  have hψ0 : psi (M / r3 (x τ)) ≠ 0 := (psiShares_pos hM hx0).ne'
  have hev : (fun s => N (M / r3 (x s))) =ᶠ[𝓝 τ] fun s => 2 / psi (M / r3 (x s)) - 1 := by
    filter_upwards [hMr] with s hs
    have hr : 0 < r3 (x s) := r3_pos (space_ne_zero_of_outside hM hs)
    have hnonneg : 0 ≤ M / r3 (x s) := by positivity
    exact N_eq_two_div_psi_sub_one (by linarith)
  have hψ := hasDerivAt_psiShares_curve hM hMτ hx
  have hder := ((hasDerivAt_const τ (2 : ℝ)).fun_div hψ hψ0).sub_const 1
  refine (hder.congr_of_eventuallyEq hev).congr_deriv ?_
  simp only [Fin.sum_univ_three, dNShares]
  field_simp [hψ0]
  ring

lemma hasDerivAt_H_ray3_curve {M m : ℝ} (hM : 0 ≤ M)
    {x x' p p' : ℝ → Fin 3 → ℝ} {τ : ℝ} (hMr : ∀ᶠ s in 𝓝 τ, M < 2 * r3 (x s))
    (hx : ∀ i : Fin 3, HasDerivAt (fun s => x s i) (x' τ i) τ)
    (hp : ∀ i : Fin 3, HasDerivAt (fun s => p s i) (p' τ i) τ)
    (hsq : 0 < m ^ 2 + normSq3 (p τ) / psi (M / r3 (x τ)) ^ 4) :
    HasDerivAt (fun s => H_ray3 M m (x s) (p s))
      (∑ i : Fin 3,
        (dH_ray3_dx M m (x τ) (p τ) i * x' τ i + dH_ray3_dp M m (x τ) (p τ) i * p' τ i)) τ := by
  have hMτ : M < 2 * r3 (x τ) := hMr.self_of_nhds
  have hx0 : x τ ≠ 0 := space_ne_zero_of_outside hM hMτ
  have hψ0 : psi (M / r3 (x τ)) ≠ 0 := (psiShares_pos hM hx0).ne'
  have hs0 : 0 < Real.sqrt (m ^ 2 + normSq3 (p τ) / psi (M / r3 (x τ)) ^ 4) :=
    Real.sqrt_pos.mpr hsq
  have hN := hasDerivAt_NShares_curve hM hMr hx
  have hψ := hasDerivAt_psiShares_curve hM hMτ hx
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

lemma hasDerivAt_psiShares_space4 {M : ℝ} (hM : 0 ≤ M) {X X' : ℝ → Fin 4 → ℝ} {τ : ℝ}
    (hMr : M < 2 * r3 (space4 (X τ)))
    (hder : ∀ μ : Fin 4, HasDerivAt (fun s => X s μ) (X' τ μ) τ) :
    HasDerivAt (fun s => psi (M / r3 (space4 (X s))))
      (∑ i : Fin 3, dpsiShares M (space4 (X τ)) i * X' τ i.succ) τ :=
  hasDerivAt_psiShares_curve hM (x := fun s => space4 (X s)) (x' := fun s => space4 (X' s))
    hMr (fun i => hder i.succ)

lemma hasDerivAt_NShares_space4 {M : ℝ} (hM : 0 ≤ M) {X X' : ℝ → Fin 4 → ℝ} {τ : ℝ}
    (hMr : ∀ᶠ s in 𝓝 τ, M < 2 * r3 (space4 (X s)))
    (hder : ∀ μ : Fin 4, HasDerivAt (fun s => X s μ) (X' τ μ) τ) :
    HasDerivAt (fun s => N (M / r3 (space4 (X s))))
      (∑ i : Fin 3, dNShares M (space4 (X τ)) i * X' τ i.succ) τ :=
  hasDerivAt_NShares_curve hM (x := fun s => space4 (X s)) (x' := fun s => space4 (X' s))
    hMr (fun i => hder i.succ)

lemma hasDerivAt_H_ray3_space4 {M m : ℝ} (hM : 0 ≤ M)
    {X X' : ℝ → Fin 4 → ℝ} {p p' : ℝ → Fin 3 → ℝ} {τ : ℝ}
    (hMr : ∀ᶠ s in 𝓝 τ, M < 2 * r3 (space4 (X s)))
    (hder : ∀ μ : Fin 4, HasDerivAt (fun s => X s μ) (X' τ μ) τ)
    (hp : ∀ i : Fin 3, HasDerivAt (fun s => p s i) (p' τ i) τ)
    (hsq : 0 < m ^ 2 + normSq3 (p τ) / psi (M / r3 (space4 (X τ))) ^ 4) :
    HasDerivAt (fun s => H_ray3 M m (space4 (X s)) (p s))
      (∑ i : Fin 3,
        (dH_ray3_dx M m (space4 (X τ)) (p τ) i * X' τ i.succ +
          dH_ray3_dp M m (space4 (X τ)) (p τ) i * p' τ i)) τ :=
  hasDerivAt_H_ray3_curve hM (x := fun s => space4 (X s)) (x' := fun s => space4 (X' s))
    hMr (fun i => hder i.succ) hp hsq

/-! ## The equivalence on an interval -/

/-- **Hamilton's equations for `H_ray3` ⇔ the four geodesic equations of `gShares4 M`, on the open
interval `(a, b)` of the parameter** (all hypotheses and conclusions only for `τ ∈ (a, b)`).
Hypotheses: `0 ≤ M`, `0 < α`; for every `τ ∈ (a, b)`: `M < 2|x(τ)|`, `X, X'` differentiable with
derivatives `X', X''` in every component, `p` differentiable with derivative `p'`. -/
theorem geodesic_on_an_interval_with_momentum {M m α a b : ℝ} (hM : 0 ≤ M) (hα : 0 < α)
    (X X' X'' : ℝ → Fin 4 → ℝ) (p p' : ℝ → Fin 3 → ℝ)
    (hMr : ∀ τ ∈ Set.Ioo a b, M < 2 * r3 (space4 (X τ)))
    (hder : ∀ τ ∈ Set.Ioo a b, ∀ μ, HasDerivAt (fun s => X s μ) (X' τ μ) τ ∧
      HasDerivAt (fun s => X' s μ) (X'' τ μ) τ)
    (hp_der : ∀ τ ∈ Set.Ioo a b, ∀ i, HasDerivAt (fun s => p s i) (p' τ i) τ) :
    (∀ τ ∈ Set.Ioo a b,
      0 < m ^ 2 + normSq3 (p τ) / psi (M / r3 (space4 (X τ))) ^ 4 ∧
      X' τ 0 = H_ray3 M m (space4 (X τ)) (p τ) / (α * N (M / r3 (space4 (X τ))) ^ 2) ∧
      (∀ i : Fin 3, X' τ i.succ = dH_ray3_dp M m (space4 (X τ)) (p τ) i * X' τ 0) ∧
      (∀ i : Fin 3, p' τ i = -dH_ray3_dx M m (space4 (X τ)) (p τ) i * X' τ 0)) ↔
    ((∀ τ ∈ Set.Ioo a b, ∀ κ, geodesicEq4 M X X' X'' τ κ) ∧
      (∀ τ ∈ Set.Ioo a b, 0 < X' τ 0 ∧
        metricNorm4 M (X τ) (X' τ) = -(m / α) ^ 2 ∧
        ∀ i : Fin 3, p τ i = α * psi (M / r3 (space4 (X τ))) ^ 4 * X' τ i.succ)) := by
  have hnhds : ∀ τ ∈ Set.Ioo a b, ∀ᶠ s in 𝓝 τ, s ∈ Set.Ioo a b :=
    fun τ hτ => Ioo_mem_nhds hτ.1 hτ.2
  have hMrev : ∀ τ ∈ Set.Ioo a b, ∀ᶠ s in 𝓝 τ, M < 2 * r3 (space4 (X s)) :=
    fun τ hτ => (hnhds τ hτ).mono fun s hs => hMr s hs
  constructor
  · intro hHam
    have hx_simp : ∀ τ ∈ Set.Ioo a b, ∀ (i : Fin 3),
        X' τ i.succ = p τ i / (α * psi (M / r3 (space4 (X τ))) ^ 4) := by
      intro τ hτ i
      obtain ⟨hsq, ht_eq, hx_eq, _⟩ := hHam τ hτ
      have hx0 : space4 (X τ) ≠ 0 := space_ne_zero_of_outside hM (hMr τ hτ)
      have hN0 : N (M / r3 (space4 (X τ))) ≠ 0 := (NShares_pos hM (hMr τ hτ)).ne'
      have hψ0 : psi (M / r3 (space4 (X τ))) ≠ 0 := (psiShares_pos hM hx0).ne'
      set S := Real.sqrt (m ^ 2 + normSq3 (p τ) / psi (M / r3 (space4 (X τ))) ^ 4)
      have hs0 : S ≠ 0 := (Real.sqrt_pos.mpr hsq).ne'
      rw [hx_eq i, ht_eq]
      unfold dH_ray3_dp H_ray3
      change N (M / r3 (space4 (X τ))) * (p τ i / psi (M / r3 (space4 (X τ))) ^ 4) / S *
        (N (M / r3 (space4 (X τ))) * S / (α * N (M / r3 (space4 (X τ))) ^ 2)) =
        p τ i / (α * psi (M / r3 (space4 (X τ))) ^ 4)
      field_simp [hN0, hψ0, hα.ne', hs0]
    have hp_eq_vel : ∀ τ ∈ Set.Ioo a b, ∀ (i : Fin 3),
        p τ i = α * psi (M / r3 (space4 (X τ))) ^ 4 * X' τ i.succ := by
      intro τ hτ i
      have hx0 : space4 (X τ) ≠ 0 := space_ne_zero_of_outside hM (hMr τ hτ)
      have hψ0 : psi (M / r3 (space4 (X τ))) ≠ 0 := (psiShares_pos hM hx0).ne'
      rw [hx_simp τ hτ i]
      field_simp [hψ0, hα.ne']
    have ht_pos : ∀ τ ∈ Set.Ioo a b, 0 < X' τ 0 := by
      intro τ hτ
      obtain ⟨hsq, ht_eq, _, _⟩ := hHam τ hτ
      have hNpos : 0 < N (M / r3 (space4 (X τ))) := NShares_pos hM (hMr τ hτ)
      have hspos : 0 < Real.sqrt (m ^ 2 + normSq3 (p τ) / psi (M / r3 (space4 (X τ))) ^ 4) :=
        Real.sqrt_pos.mpr hsq
      rw [ht_eq]
      unfold H_ray3
      positivity
    have hnorm : ∀ τ ∈ Set.Ioo a b, metricNorm4 M (X τ) (X' τ) = -(m / α) ^ 2 := by
      intro τ hτ
      obtain ⟨hsq, ht_eq, _, _⟩ := hHam τ hτ
      have hx0 : space4 (X τ) ≠ 0 := space_ne_zero_of_outside hM (hMr τ hτ)
      have hN0 : N (M / r3 (space4 (X τ))) ≠ 0 := (NShares_pos hM (hMr τ hτ)).ne'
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
          hx_simp τ hτ 0, hx_simp τ hτ 1, hx_simp τ hτ 2]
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
    have hH_zero : ∀ τ ∈ Set.Ioo a b,
        HasDerivAt (fun s => H_ray3 M m (space4 (X s)) (p s)) 0 τ := by
      intro τ hτ
      obtain ⟨hsq, _, hx_eq, hp_eq⟩ := hHam τ hτ
      have hH := hasDerivAt_H_ray3_space4 (m := m) hM (hMrev τ hτ)
        (fun μ => (hder τ hτ μ).1) (fun i => hp_der τ hτ i) hsq
      refine hH.congr_deriv ?_
      have hsum : (∑ i : Fin 3,
          (dH_ray3_dx M m (space4 (X τ)) (p τ) i * X' τ i.succ +
            dH_ray3_dp M m (space4 (X τ)) (p τ) i * p' τ i)) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [hx_eq i, hp_eq i]
        ring
      exact hsum
    have hgeo : ∀ τ ∈ Set.Ioo a b, ∀ κ, geodesicEq4 M X X' X'' τ κ := by
      intro τ hτ
      apply (geodesicEq4_iff hM (hMr τ hτ)).mpr
      obtain ⟨hsq, ht_eq, _, hp_eq⟩ := hHam τ hτ
      have hx0 : space4 (X τ) ≠ 0 := space_ne_zero_of_outside hM (hMr τ hτ)
      have hN0 : N (M / r3 (space4 (X τ))) ≠ 0 := (NShares_pos hM (hMr τ hτ)).ne'
      have hψ0 : psi (M / r3 (space4 (X τ))) ≠ 0 := (psiShares_pos hM hx0).ne'
      have hrt : Real.sqrt (m ^ 2 + normSq3 (p τ) / psi (M / r3 (space4 (X τ))) ^ 4) =
          α * N (M / r3 (space4 (X τ))) * X' τ 0 := by
        have ht := ht_eq
        unfold H_ray3 at ht
        rw [ht]
        field_simp [hN0, hα.ne']
      have hN_curve := hasDerivAt_NShares_space4 hM (hMrev τ hτ) (fun μ => (hder τ hτ μ).1)
      have haN2 := (hN_curve.fun_pow 2).const_mul α
      have ht'_comp := ((hH_zero τ hτ).fun_div haN2
        (mul_ne_zero hα.ne' (pow_ne_zero 2 hN0))).congr_of_eventuallyEq
        (show (fun s => X' s 0) =ᶠ[𝓝 τ] _ from
          (hnhds τ hτ).mono fun s hs => (hHam s hs).2.1)
      have ht''_val := ((hder τ hτ 0).2.unique ht'_comp)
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
        have hψ_curve := hasDerivAt_psiShares_space4 hM (hMr τ hτ) (fun μ => (hder τ hτ μ).1)
        have haψ4 := (hψ_curve.fun_pow 4).const_mul α
        have hx'_comp := ((hp_der τ hτ k).fun_div haψ4
          (mul_ne_zero hα.ne' (pow_ne_zero 4 hψ0))).congr_of_eventuallyEq
          (show (fun s => X' s k.succ) =ᶠ[𝓝 τ] _ from
            (hnhds τ hτ).mono fun s hs => hx_simp s hs k)
        have hx''_val := (hder τ hτ k.succ).2.unique hx'_comp
        rw [hx''_val, hp_eq k]
        unfold dH_ray3_dx
        rw [hrt]
        have hpnorm : normSq3 (p τ) =
            α ^ 2 * psi (M / r3 (space4 (X τ))) ^ 8 * normSq3 (space4 (X' τ)) := by
          unfold normSq3
          change p τ 0 ^ 2 + p τ 1 ^ 2 + p τ 2 ^ 2 =
            α ^ 2 * psi (M / r3 (space4 (X τ))) ^ 8 *
              (X' τ (0 : Fin 3).succ ^ 2 + X' τ (1 : Fin 3).succ ^ 2 + X' τ (2 : Fin 3).succ ^ 2)
          rw [hp_eq_vel τ hτ 0, hp_eq_vel τ hτ 1, hp_eq_vel τ hτ 2]
          ring
        rw [hp_eq_vel τ hτ k, hpnorm]
        simp only [Nat.cast_ofNat, Nat.add_one_sub_one]
        have htne : X' τ 0 ≠ 0 := (ht_pos τ hτ).ne'
        field_simp [hN0, hψ0, hα.ne', htne]
        ring
    exact ⟨hgeo, fun τ hτ => ⟨ht_pos τ hτ, hnorm τ hτ, hp_eq_vel τ hτ⟩⟩
  · rintro ⟨hgeo, hdata⟩ τ hτ
    obtain ⟨ht_pos, hnorm, hp_vel⟩ := hdata τ hτ
    have hx0 : space4 (X τ) ≠ 0 := space_ne_zero_of_outside hM (hMr τ hτ)
    have hN0 : N (M / r3 (space4 (X τ))) ≠ 0 := (NShares_pos hM (hMr τ hτ)).ne'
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
      mul_pos (mul_pos hα (NShares_pos hM (hMr τ hτ))) ht_pos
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
      have hge := (geodesicEq4_iff hM (hMr τ hτ)).mp (hgeo τ hτ)
      have hψ_curve := hasDerivAt_psiShares_space4 hM (hMr τ hτ) (fun μ => (hder τ hτ μ).1)
      have hp_calc := (((hψ_curve.fun_pow 4).const_mul α).fun_mul
          (hder τ hτ k.succ).2).congr_of_eventuallyEq
        (show (fun s => p s k) =ᶠ[𝓝 τ] _ from
          (hnhds τ hτ).mono fun s hs => (hdata s hs).2.2 k)
      have hp'_eq : p' τ k =
          α * (4 * psi (M / r3 (space4 (X τ))) ^ 3 *
            (∑ i : Fin 3, dpsiShares M (space4 (X τ)) i * X' τ i.succ) * X' τ k.succ +
            psi (M / r3 (space4 (X τ))) ^ 4 * X'' τ k.succ) := by
        have h := (hp_der τ hτ k).unique hp_calc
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

/-- **The same equivalence with the momentum `p` eliminated, on `(a, b)`.**
For `0 ≤ M`, `0 < α`, `a < b`, a curve `X : ℝ → Fin 4 → ℝ` with `X', X''` its first and second
derivatives (componentwise, at every `τ ∈ (a, b)`), with `M < 2|x(τ)|` on `(a, b)`, and a point
`τ₀ ∈ (a, b)`: there are `C¹` momenta `p, p'` on `(a, b)` solving Hamilton's equations of `H_ray3`
(with `X' 0 = H/(α N²)`, `X'ⁱ = ∂H/∂pᵢ · X' 0`, `p'ᵢ = -∂H/∂xⁱ · X' 0`) at every `τ ∈ (a, b)`
**iff** all four components of the geodesic equation hold on `(a, b)` and, at `τ₀`,
`0 < X' 0` and `g(X', X') = -(m/α)²`. -/
theorem geodesic_on_an_interval {M m α a b τ₀ : ℝ} (hM : 0 ≤ M) (hα : 0 < α)
    (hτ₀ : τ₀ ∈ Set.Ioo a b)
    (X X' X'' : ℝ → Fin 4 → ℝ)
    (hMr : ∀ τ ∈ Set.Ioo a b, M < 2 * r3 (space4 (X τ)))
    (hder : ∀ τ ∈ Set.Ioo a b, ∀ μ, HasDerivAt (fun s => X s μ) (X' τ μ) τ ∧
      HasDerivAt (fun s => X' s μ) (X'' τ μ) τ) :
    (∃ p p' : ℝ → Fin 3 → ℝ,
      (∀ τ ∈ Set.Ioo a b, ∀ i, HasDerivAt (fun s => p s i) (p' τ i) τ) ∧
      (∀ τ ∈ Set.Ioo a b,
        0 < m ^ 2 + normSq3 (p τ) / psi (M / r3 (space4 (X τ))) ^ 4 ∧
        X' τ 0 = H_ray3 M m (space4 (X τ)) (p τ) / (α * N (M / r3 (space4 (X τ))) ^ 2) ∧
        (∀ i : Fin 3, X' τ i.succ = dH_ray3_dp M m (space4 (X τ)) (p τ) i * X' τ 0) ∧
        (∀ i : Fin 3, p' τ i = -dH_ray3_dx M m (space4 (X τ)) (p τ) i * X' τ 0))) ↔
    ((∀ τ ∈ Set.Ioo a b, ∀ κ, geodesicEq4 M X X' X'' τ κ) ∧
      0 < X' τ₀ 0 ∧ metricNorm4 M (X τ₀) (X' τ₀) = -(m / α) ^ 2) := by
  have hnhds : ∀ τ ∈ Set.Ioo a b, ∀ᶠ s in 𝓝 τ, s ∈ Set.Ioo a b :=
    fun τ hτ => Ioo_mem_nhds hτ.1 hτ.2
  have hMrev : ∀ τ ∈ Set.Ioo a b, ∀ᶠ s in 𝓝 τ, M < 2 * r3 (space4 (X s)) :=
    fun τ hτ => (hnhds τ hτ).mono fun s hs => hMr s hs
  constructor
  · rintro ⟨p, p', hp_der, hHam⟩
    obtain ⟨hgeo, hdata⟩ :=
      (geodesic_on_an_interval_with_momentum hM hα X X' X'' p p' hMr hder hp_der).mp hHam
    exact ⟨hgeo, (hdata τ₀ hτ₀).1, (hdata τ₀ hτ₀).2.1⟩
  · rintro ⟨hgeo, ht0_pos, hnorm0⟩
    have hIo : IsOpen (Set.Ioo a b) := isOpen_Ioo
    have hIc : IsPreconnected (Set.Ioo a b) := isPreconnected_Ioo
    -- Killing energy is constant on the interval
    have hEK : ∀ τ ∈ Set.Ioo a b, HasDerivAt (E_killing4 M X X') 0 τ := fun τ hτ => by
      have hge := (geodesicEq4_iff hM (hMr τ hτ)).mp (hgeo τ hτ)
      have hN := hasDerivAt_NShares_space4 hM (hMrev τ hτ) (fun μ => (hder τ hτ μ).1)
      have hmul := (hN.fun_pow 2).fun_mul (hder τ hτ 0).2
      have hfun : (fun s => N (M / r3 (space4 (X s))) ^ 2 * X' s 0) = E_killing4 M X X' := rfl
      rw [hfun] at hmul
      refine hmul.congr_deriv ?_
      have hN0 : N (M / r3 (space4 (X τ))) ≠ 0 := (NShares_pos hM (hMr τ hτ)).ne'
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
    have hMN : ∀ τ ∈ Set.Ioo a b,
        HasDerivAt (fun s => metricNorm4 M (X s) (X' s)) 0 τ := fun τ hτ => by
      have hge := (geodesicEq4_iff hM (hMr τ hτ)).mp (hgeo τ hτ)
      have hN := hasDerivAt_NShares_space4 hM (hMrev τ hτ) (fun μ => (hder τ hτ μ).1)
      have hψ := hasDerivAt_psiShares_space4 hM (hMr τ hτ) (fun μ => (hder τ hτ μ).1)
      have hx'2 : HasDerivAt (fun s => normSq3 (space4 (X' s)))
          (2 * (X' τ 1 * X'' τ 1 + X' τ 2 * X'' τ 2 + X' τ 3 * X'' τ 3)) τ := by
        have h1 := (hder τ hτ 1).2.fun_pow 2
        have h2 := (hder τ hτ 2).2.fun_pow 2
        have h3 := (hder τ hτ 3).2.fun_pow 2
        have hsum := (h1.fun_add h2).fun_add h3
        have hfun : (fun s => X' s 1 ^ 2 + X' s 2 ^ 2 + X' s 3 ^ 2) =
            fun s => normSq3 (space4 (X' s)) := by
          ext s; simp [normSq3, space4]
        rw [hfun] at hsum
        refine hsum.congr_deriv ?_
        simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
        ring
      have hterm1 := ((hN.fun_pow 2).fun_neg).fun_mul ((hder τ hτ 0).2.fun_pow 2)
      have hterm2 := (hψ.fun_pow 4).fun_mul hx'2
      have hsum := hterm1.fun_add hterm2
      have hfun : (fun s => -(N (M / r3 (space4 (X s))) ^ 2) * X' s 0 ^ 2 +
          psi (M / r3 (space4 (X s))) ^ 4 * normSq3 (space4 (X' s))) =
          fun s => metricNorm4 M (X s) (X' s) := rfl
      rw [hfun] at hsum
      refine hsum.congr_deriv ?_
      have hx0 : space4 (X τ) ≠ 0 := space_ne_zero_of_outside hM (hMr τ hτ)
      have hN0 : N (M / r3 (space4 (X τ))) ≠ 0 := (NShares_pos hM (hMr τ hτ)).ne'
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
      have hx'2' : X' τ 2 = X' τ (1 : Fin 3).succ := rfl
      have hx'3 : X' τ 3 = X' τ (2 : Fin 3).succ := rfl
      have hx''1 : X'' τ 1 = X'' τ (0 : Fin 3).succ := rfl
      have hx''2 : X'' τ 2 = X'' τ (1 : Fin 3).succ := rfl
      have hx''3 : X'' τ 3 = X'' τ (2 : Fin 3).succ := rfl
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      rw [ht'', hx''1, hx''2, hx''3, hx''_eq 0, hx''_eq 1, hx''_eq 2, hx'1, hx'2', hx'3]
      simp only [Fin.sum_univ_three, normSq3, space4]
      change _ = (0 : ℝ)
      field_simp [hN0, hψ0]
      ring
    have hEKc : ∀ τ ∈ Set.Ioo a b, E_killing4 M X X' τ = E_killing4 M X X' τ₀ := fun τ hτ =>
      hIo.is_const_of_deriv_eq_zero hIc
        (fun s hs => (hEK s hs).differentiableAt.differentiableWithinAt)
        (fun s hs => (hEK s hs).deriv) hτ hτ₀
    have hMNc : ∀ τ ∈ Set.Ioo a b,
        metricNorm4 M (X τ) (X' τ) = metricNorm4 M (X τ₀) (X' τ₀) := fun τ hτ =>
      hIo.is_const_of_deriv_eq_zero hIc
        (f := fun s => metricNorm4 M (X s) (X' s))
        (fun s hs => (hMN s hs).differentiableAt.differentiableWithinAt)
        (fun s hs => (hMN s hs).deriv) hτ hτ₀
    have ht_pos : ∀ τ ∈ Set.Ioo a b, 0 < X' τ 0 := fun τ hτ => by
      have hEK' := hEKc τ hτ
      unfold E_killing4 at hEK'
      have hN0_pos : 0 < N (M / r3 (space4 (X τ₀))) := NShares_pos hM (hMr τ₀ hτ₀)
      have hN_pos : 0 < N (M / r3 (space4 (X τ))) := NShares_pos hM (hMr τ hτ)
      have hprod : 0 < N (M / r3 (space4 (X τ))) ^ 2 * X' τ 0 := by
        rw [hEK']
        exact mul_pos (sq_pos_of_pos hN0_pos) ht0_pos
      have hsq_pos : 0 < N (M / r3 (space4 (X τ))) ^ 2 := sq_pos_of_pos hN_pos
      nlinarith
    have hnorm : ∀ τ ∈ Set.Ioo a b, metricNorm4 M (X τ) (X' τ) = -(m / α) ^ 2 :=
      fun τ hτ => by rw [hMNc τ hτ, hnorm0]
    let p : ℝ → Fin 3 → ℝ := fun τ i => α * psi (M / r3 (space4 (X τ))) ^ 4 * X' τ i.succ
    let p' : ℝ → Fin 3 → ℝ := fun τ i =>
      α * (4 * psi (M / r3 (space4 (X τ))) ^ 3 *
        (∑ j : Fin 3, dpsiShares M (space4 (X τ)) j * X' τ j.succ) * X' τ i.succ +
        psi (M / r3 (space4 (X τ))) ^ 4 * X'' τ i.succ)
    have hp_der : ∀ τ ∈ Set.Ioo a b, ∀ i, HasDerivAt (fun s => p s i) (p' τ i) τ :=
      fun τ hτ i => by
      have hψ_curve := hasDerivAt_psiShares_space4 hM (hMr τ hτ) (fun μ => (hder τ hτ μ).1)
      have hmul := ((hψ_curve.fun_pow 4).const_mul α).fun_mul (hder τ hτ i.succ).2
      have hfun : (fun s => α * psi (M / r3 (space4 (X s))) ^ 4 * X' s i.succ) =
          fun s => p s i := rfl
      rw [hfun] at hmul
      refine hmul.congr_deriv ?_
      simp only [p', Nat.cast_ofNat, Nat.add_one_sub_one]
      ring
    refine ⟨p, p', hp_der, ?_⟩
    exact (geodesic_on_an_interval_with_momentum hM hα X X' X'' p p' hMr hder hp_der).mpr
      ⟨hgeo, fun τ hτ => ⟨ht_pos τ hτ, hnorm τ hτ, fun _ => rfl⟩⟩

/-! ## `H_ray3` is the tower's `towerH` on the plane -/

/-- **On the plane (third coordinate and third momentum zero), `H_ray3` is the tower's own
Hamiltonian** `GravityPremisesOnTheTower.towerH` with the body's energy
`E(k) = √(m² + k²)`: for all `M m X Y P Q`,
`H_ray3 M m ![X, Y, 0] ![P, Q, 0] = towerH (fun k => √(m² + k²)) M X Y P Q`, where
`towerH E M X Y P Q = N(M / rad X Y) · E(rad P Q / ψ(M / rad X Y)²)`, `rad u v = √(u² + v²)`. -/
theorem H_ray3_restricts_to_towerH (M m X Y P Q : ℝ) :
    H_ray3 M m ![X, Y, 0] ![P, Q, 0] =
      Mixed.Gravity.GravityPremisesOnTheTower.towerH (fun k => Real.sqrt (m ^ 2 + k ^ 2))
        M X Y P Q := by
  have hr : r3 ![X, Y, 0] = TopDown.Statics.Light.LightBending.rad X Y := by
    unfold r3 TopDown.Statics.Light.LightBending.rad
    simp
  have hp : Real.sqrt (m ^ 2 + normSq3 ![P, Q, 0] / psi (M / r3 ![X, Y, 0]) ^ 4) =
      Real.sqrt (m ^ 2 + (TopDown.Statics.Light.LightBending.rad P Q / psi (M / r3 ![X, Y, 0]) ^ 2) ^ 2) := by
    congr 1
    have h : TopDown.Statics.Light.LightBending.rad P Q ^ 2 = P ^ 2 + Q ^ 2 := by
      unfold TopDown.Statics.Light.LightBending.rad
      exact Real.sq_sqrt (by positivity)
    rw [div_pow, h, ← pow_mul]
    unfold normSq3
    simp
  unfold H_ray3 Mixed.Gravity.GravityPremisesOnTheTower.towerH
  rw [hp, hr]

#print axioms geodesic_on_an_interval
#print axioms geodesic_on_an_interval_with_momentum
#print axioms H_ray3_restricts_to_towerH

end Mixed.Gravity.GeodesicOnAnInterval
