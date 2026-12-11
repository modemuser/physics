import Mathlib
import Physics.SpaceTime.Core
import Physics.Particles.SpinorAndDirac

/-!
# Clean-lattice `3D` `FCC` Dirac Hamiltonian, Quartic-Wilson WEP, Cayley Unitary, and `1`-Hop No-Go

**Records:** CRY-174, CRY-448
**Shows:**
- **`E_{12}` `4 x 4` Dirac algebra and `FCC` Hamiltonian `H_FCC_W4`:** Lifts `diracAlpha 0..2 = (2 : ℂ) • K_boost 0..2` and `diracBeta = gamma0_p` directly from `Spinor And Dirac`, proves exact Hermiticity and Clifford anticommutation, constructs the `O_h`-symmetric quartic-Wilson `FCC` Bloch Hamiltonian `H_FCC_W4 r4 m.
- **Exact rest-limit dispersion and Weak Equivalence Principle (`W4`) vs `O(k^2)` Wilson failure (`W2`):** Proves `fccEnergyW4 r4 m 0 = m`, vanishing first derivative and exact second derivative `1 / m` along every axis `i : Fin 3` for ALL `r4 : ℝ` and ALL finite `m > 0`, yielding exact mass- and `r4`-independent.
- **Bare nodal lines and global first-BZ doubler elimination (`r4 > 0, m ≥ 0`):** Proves that bare `r4 = 0, m = 0` `H_FCC` has `3` exact 1D Fermi nodal lines along `![t, 0, π]`, `![π, t, 0]`, `![0, π, t]` for all `t : ℝ`, whereas quartic Wilson `r4 > 0, m ≥ 0` strictly gaps every `k ≠ 0` in the open `L^1` ball `|k 0| +.
- **Exact `O(k^2)` isotropy (`c_eff = 1`) and `O(k^4)` cubic Lorentz violation:** Proves `fccDispSqW4 r4 0 (ε • k) / ε ^ 2 → dot3R k k` as `ε → 0+` for every direction `k : Fin 3 → ℝ` and proves distinct exact quartic Lorentz-violation coefficients `-1 / 3` along `(1, 0, 0)`, `-5 / 12` along `(1, 1, 0)`, and `-4 / 9`.
- **Exact rational Cayley unitary `W_Cayley_W4`:** Proves `(W_Cayley_W4 r4 m k)ᴴ * W_Cayley_W4 r4 m k = 1 = W_Cayley_W4 r4 m k * (W_Cayley_W4 r4 m k)ᴴ`, the exact Cayley transform equation `W * (1 + (I / 2) • H) = 1 - (I / 2) • H`, and exact norm preservation for all `r4, m, k`.
**Does not show:**
- Establishes the stated target match on the module's objects under its explicit hypotheses; physical identifications and unstated assumptions remain outside the proof.
**Rests on:** none (mathematics only)
-/

namespace Reached.FCCDiracWalk3D

open Matrix BigOperators Filter Topology Set
open scoped Kronecker
open Physics.SpaceTime.Core
open Physics.Particles.SpinorAndDirac

/-! ## §0 `FCC` Geometry, Dispersion Definitions, and Elementary Analytic Helpers -/

/-- The `6` undirected positive `FCC` (`A_3`) nearest-neighbor edge vectors in `ℝ^3`. -/
def fccEdge6 : Fin 6 → Fin 3 → ℝ
  | 0 => ![1, 1, 0]
  | 1 => ![1, -1, 0]
  | 2 => ![1, 0, 1]
  | 3 => ![1, 0, -1]
  | 4 => ![0, 1, 1]
  | 5 => ![0, 1, -1]

/-- `O_h`-symmetric `FCC` sine-momentum vector normalized to exact `c_eff = 1` at small `k`. -/
noncomputable def fccSinVec (k : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => (1 / 4 : ℝ) * ∑ a : Fin 6, Real.sin (dot3R k (fccEdge6 a)) * fccEdge6 a i

/-- Quartic `O(k^4)` `FCC` Wilson mass shift `r4 * (∑_a (1 - cos(k · e_a))) ^ 2`. -/
noncomputable def fccWilson4 (r4 : ℝ) (k : Fin 3 → ℝ) : ℝ :=
  r4 * (∑ a : Fin 6, (1 - Real.cos (dot3R k (fccEdge6 a)))) ^ 2

/-- Squared `3D` `FCC` Dirac dispersion with quartic Wilson mass term. -/
noncomputable def fccDispSqW4 (r4 m : ℝ) (k : Fin 3 → ℝ) : ℝ :=
  (∑ i : Fin 3, (fccSinVec k i) ^ 2) + (m + fccWilson4 r4 k) ^ 2

/-- Positive-branch `3D` `FCC` Dirac energy with quartic Wilson mass term. -/
noncomputable def fccEnergyW4 (r4 m : ℝ) (k : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (fccDispSqW4 r4 m k)

/-- Naive quadratic `O(k^2)` `FCC` Wilson mass shift `r2 * ∑_a (1 - cos(k · e_a))`. -/
noncomputable def fccWilson2 (r2 : ℝ) (k : Fin 3 → ℝ) : ℝ :=
  r2 * ∑ a : Fin 6, (1 - Real.cos (dot3R k (fccEdge6 a)))

/-- Squared `3D` `FCC` Dirac dispersion with naive quadratic Wilson mass term. -/
noncomputable def fccDispSqW2 (r2 m : ℝ) (k : Fin 3 → ℝ) : ℝ :=
  (∑ i : Fin 3, (fccSinVec k i) ^ 2) + (m + fccWilson2 r2 k) ^ 2

/-- Positive-branch `3D` `FCC` Dirac energy with naive quadratic Wilson mass term. -/
noncomputable def fccEnergyW2 (r2 m : ℝ) (k : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (fccDispSqW2 r2 m k)

private lemma sum_univ_6 {α : Type*} [AddCommMonoid α] (f : Fin 6 → α) :
    ∑ a : Fin 6, f a = f 0 + (f 1 + (f 2 + (f 3 + (f 4 + f 5)))) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  rfl

private lemma dot3R_fccEdge6 (k : Fin 3 → ℝ) :
    dot3R k (fccEdge6 0) = k 0 + k 1 ∧
    dot3R k (fccEdge6 1) = k 0 - k 1 ∧
    dot3R k (fccEdge6 2) = k 0 + k 2 ∧
    dot3R k (fccEdge6 3) = k 0 - k 2 ∧
    dot3R k (fccEdge6 4) = k 1 + k 2 ∧
    dot3R k (fccEdge6 5) = k 1 - k 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · simp [dot3R, fccEdge6, Fin.sum_univ_three]
    try ring

private lemma dot3R_smul_left (ε : ℝ) (k v : Fin 3 → ℝ) :
    dot3R (ε • k) v = ε * dot3R k v := by
  simp only [dot3R, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
  ring

private lemma fccSinVec_0 (k : Fin 3 → ℝ) :
    fccSinVec k 0 = (1 / 2 : ℝ) * Real.sin (k 0) * (Real.cos (k 1) + Real.cos (k 2)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := dot3R_fccEdge6 k
  unfold fccSinVec
  rw [sum_univ_6, h0, h1, h2, h3, h4, h5]
  simp only [fccEdge6, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Real.sin_add, Real.sin_sub]
  ring

private lemma fccSinVec_1 (k : Fin 3 → ℝ) :
    fccSinVec k 1 = (1 / 2 : ℝ) * Real.sin (k 1) * (Real.cos (k 0) + Real.cos (k 2)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := dot3R_fccEdge6 k
  unfold fccSinVec
  rw [sum_univ_6, h0, h1, h2, h3, h4, h5]
  simp only [fccEdge6, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Real.sin_add, Real.sin_sub]
  ring

private lemma fccSinVec_2 (k : Fin 3 → ℝ) :
    fccSinVec k 2 = (1 / 2 : ℝ) * Real.sin (k 2) * (Real.cos (k 0) + Real.cos (k 1)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := dot3R_fccEdge6 k
  unfold fccSinVec
  rw [sum_univ_6, h0, h1, h2, h3, h4, h5]
  simp only [fccEdge6, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Real.sin_add, Real.sin_sub]
  ring

lemma fccLap_closed (k : Fin 3 → ℝ) :
    (∑ a : Fin 6, (1 - Real.cos (dot3R k (fccEdge6 a)))) =
      6 - 2 * (Real.cos (k 0) * Real.cos (k 1) + Real.cos (k 0) * Real.cos (k 2) +
        Real.cos (k 1) * Real.cos (k 2)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := dot3R_fccEdge6 k
  rw [sum_univ_6]
  simp only [h0, h1, h2, h3, h4, h5, Real.cos_add, Real.cos_sub]
  ring

lemma fccDispSqW4_nonneg (r4 m : ℝ) (k : Fin 3 → ℝ) : 0 ≤ fccDispSqW4 r4 m k := by
  unfold fccDispSqW4
  exact add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)

lemma fccDispSqW2_nonneg (r2 m : ℝ) (k : Fin 3 → ℝ) : 0 ≤ fccDispSqW2 r2 m k := by
  unfold fccDispSqW2
  exact add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)

private lemma fccSinVec_zero : fccSinVec 0 = 0 := by
  funext i
  fin_cases i
  · change fccSinVec 0 0 = 0; rw [fccSinVec_0]; simp
  · change fccSinVec 0 1 = 0; rw [fccSinVec_1]; simp
  · change fccSinVec 0 2 = 0; rw [fccSinVec_2]; simp

private lemma fccWilson4_zero (r4 : ℝ) : fccWilson4 r4 0 = 0 := by
  unfold fccWilson4
  rw [fccLap_closed]
  simp only [Pi.zero_apply, Real.cos_zero]
  ring

private lemma fccWilson2_zero (r2 : ℝ) : fccWilson2 r2 0 = 0 := by
  unfold fccWilson2
  rw [fccLap_closed]
  simp only [Pi.zero_apply, Real.cos_zero]
  ring

theorem fccEnergyW4_zero (r4 m : ℝ) (hm : 0 ≤ m) : fccEnergyW4 r4 m 0 = m := by
  unfold fccEnergyW4 fccDispSqW4
  rw [fccSinVec_zero, fccWilson4_zero]
  simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero, zero_add, add_zero]
  exact Real.sqrt_sq hm

theorem fccEnergyW2_zero (r2 m : ℝ) (hm : 0 ≤ m) : fccEnergyW2 r2 m 0 = m := by
  unfold fccEnergyW2 fccDispSqW2
  rw [fccSinVec_zero, fccWilson2_zero]
  simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero, zero_add, add_zero]
  exact Real.sqrt_sq hm

private lemma fccSinVec_sq_update_zero (i : Fin 3) (t : ℝ) :
    ∑ j : Fin 3, (fccSinVec (Function.update (0 : Fin 3 → ℝ) i t) j) ^ 2 = Real.sin t ^ 2 := by
  rw [Fin.sum_univ_three, fccSinVec_0, fccSinVec_1, fccSinVec_2]
  fin_cases i <;> simp [Function.update_apply] <;> ring

private lemma fccLap_update_zero (i : Fin 3) (t : ℝ) :
    (∑ a : Fin 6, (1 - Real.cos (dot3R (Function.update (0 : Fin 3 → ℝ) i t) (fccEdge6 a)))) =
      4 * (1 - Real.cos t) := by
  rw [fccLap_closed]
  fin_cases i <;> simp [Function.update_apply] <;> ring

private noncomputable def axisDispSqW4 (r4 m t : ℝ) : ℝ :=
  Real.sin t ^ 2 + (m + 16 * r4 * (1 - Real.cos t) ^ 2) ^ 2

private noncomputable def axisDispSqW2 (r2 m t : ℝ) : ℝ :=
  Real.sin t ^ 2 + (m + 4 * r2 * (1 - Real.cos t)) ^ 2

private lemma fccDispSqW4_update_zero (r4 m : ℝ) (i : Fin 3) (t : ℝ) :
    fccDispSqW4 r4 m (Function.update (0 : Fin 3 → ℝ) i t) = axisDispSqW4 r4 m t := by
  unfold fccDispSqW4 fccWilson4 axisDispSqW4
  rw [fccSinVec_sq_update_zero i t, fccLap_update_zero i t]
  ring

private lemma fccDispSqW2_update_zero (r2 m : ℝ) (i : Fin 3) (t : ℝ) :
    fccDispSqW2 r2 m (Function.update (0 : Fin 3 → ℝ) i t) = axisDispSqW2 r2 m t := by
  unfold fccDispSqW2 fccWilson2 axisDispSqW2
  rw [fccSinVec_sq_update_zero i t, fccLap_update_zero i t]
  ring

private lemma fccSinVec_add_pi_pi_pi (k : Fin 3 → ℝ) :
    fccSinVec (k + ![Real.pi, Real.pi, Real.pi]) = fccSinVec k := by
  funext i
  fin_cases i
  · change fccSinVec (k + ![Real.pi, Real.pi, Real.pi]) 0 = fccSinVec k 0
    rw [fccSinVec_0, fccSinVec_0]
    simp only [Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.sin_add_pi, Real.cos_add_pi]
    ring
  · change fccSinVec (k + ![Real.pi, Real.pi, Real.pi]) 1 = fccSinVec k 1
    rw [fccSinVec_1, fccSinVec_1]
    simp only [Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.sin_add_pi, Real.cos_add_pi]
    ring
  · change fccSinVec (k + ![Real.pi, Real.pi, Real.pi]) 2 = fccSinVec k 2
    rw [fccSinVec_2, fccSinVec_2]
    simp only [Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.sin_add_pi, Real.cos_add_pi]
    ring

private lemma fccWilson4_add_pi_pi_pi (r4 : ℝ) (k : Fin 3 → ℝ) :
    fccWilson4 r4 (k + ![Real.pi, Real.pi, Real.pi]) = fccWilson4 r4 k := by
  unfold fccWilson4
  rw [fccLap_closed, fccLap_closed]
  simp only [Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Real.cos_add_pi]
  ring

private lemma nonneg_of_hasDerivAt_nonneg {f f' : ℝ → ℝ}
    (hf0 : f 0 = 0)
    (hder : ∀ t : ℝ, HasDerivAt f (f' t) t)
    (hnn : ∀ t : ℝ, 0 ≤ t → 0 ≤ f' t) :
    ∀ x : ℝ, 0 ≤ x → 0 ≤ f x := by
  intro x hx
  have hcont : Continuous f := continuous_iff_continuousAt.mpr fun t => (hder t).continuousAt
  have hdiff : Differentiable ℝ f := fun t => (hder t).differentiableAt
  have hmono : MonotoneOn f (Set.Icc 0 x) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 x) hcont.continuousOn hdiff.differentiableOn
      fun t ht => by
        rw [interior_Icc] at ht
        rw [(hder t).deriv]
        exact hnn t ht.1.le
  have h0x := hmono ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx
  linarith

private lemma trig_taylor_bounds_nonneg (x : ℝ) (hx : 0 ≤ x) :
    x - x ^ 3 / 6 ≤ Real.sin x ∧
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 ∧
    1 - x ^ 2 / 2 ≤ Real.cos x ∧
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have h1 : ∀ t : ℝ, 0 ≤ t → 0 ≤ t - Real.sin t :=
    nonneg_of_hasDerivAt_nonneg (by simp [Real.sin_zero])
      (fun t => ((hasDerivAt_id t).fun_sub (hasDerivAt_id t).sin).congr_deriv (by dsimp only [id]))
      (fun t _ => by linarith [Real.cos_le_one t])
  have h2 : ∀ t : ℝ, 0 ≤ t → 0 ≤ Real.cos t - (1 - t ^ 2 / 2) :=
    nonneg_of_hasDerivAt_nonneg (by simp [Real.cos_zero])
      (fun t => (((hasDerivAt_id t).cos).fun_sub
        ((hasDerivAt_const t (1 : ℝ)).fun_sub (((hasDerivAt_id t).fun_pow 2).div_const 2))).congr_deriv
        (by simp; try ring))
      (fun t ht => h1 t ht)
  have h3 : ∀ t : ℝ, 0 ≤ t → 0 ≤ Real.sin t - (t - t ^ 3 / 6) :=
    nonneg_of_hasDerivAt_nonneg (by simp [Real.sin_zero])
      (fun t => (((hasDerivAt_id t).sin).fun_sub
        ((hasDerivAt_id t).fun_sub (((hasDerivAt_id t).fun_pow 3).div_const 6))).congr_deriv
        (by simp; try ring))
      (fun t ht => h2 t ht)
  have h4 : ∀ t : ℝ, 0 ≤ t → 0 ≤ (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t :=
    nonneg_of_hasDerivAt_nonneg (by simp [Real.cos_zero])
      (fun t => ((((hasDerivAt_const t (1 : ℝ)).fun_sub (((hasDerivAt_id t).fun_pow 2).div_const 2)).fun_add
        (((hasDerivAt_id t).fun_pow 4).div_const 24)).fun_sub (hasDerivAt_id t).cos).congr_deriv
        (by simp; try ring))
      (fun t ht => h3 t ht)
  have h5 : ∀ t : ℝ, 0 ≤ t → 0 ≤ (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t :=
    nonneg_of_hasDerivAt_nonneg (by simp [Real.sin_zero])
      (fun t => ((((hasDerivAt_id t).fun_sub (((hasDerivAt_id t).fun_pow 3).div_const 6)).fun_add
        (((hasDerivAt_id t).fun_pow 5).div_const 120)).fun_sub (hasDerivAt_id t).sin).congr_deriv
        (by simp; try ring))
      (fun t ht => h4 t ht)
  exact ⟨by linarith [h3 x hx], by linarith [h5 x hx], by linarith [h2 x hx], by linarith [h4 x hx]⟩

private lemma sin_slope_tendsto (a : ℝ) :
    Tendsto (fun ε : ℝ => Real.sin (ε * a) / ε) (𝓝[>] 0) (𝓝 a) := by
  have hd : HasDerivAt (fun ε : ℝ => Real.sin (ε * a)) a 0 := by
    simpa [zero_mul, Real.cos_zero] using ((hasDerivAt_id (0 : ℝ)).mul_const a).sin
  refine hd.tendsto_slope_zero_right.congr fun ε => ?_
  simp [div_eq_inv_mul]

private lemma one_sub_cos_slope_tendsto (a : ℝ) :
    Tendsto (fun ε : ℝ => (1 - Real.cos (ε * a)) / ε) (𝓝[>] 0) (𝓝 0) := by
  have hd : HasDerivAt (fun ε : ℝ => 1 - Real.cos (ε * a)) 0 0 := by
    simpa [zero_mul, Real.sin_zero] using
      (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub (((hasDerivAt_id (0 : ℝ)).mul_const a).cos)
  refine hd.tendsto_slope_zero_right.congr fun ε => ?_
  simp [div_eq_inv_mul, Real.cos_zero]

private lemma tendsto_sin_sub_div_cube (c : ℝ) (hc : 0 < c) :
    Tendsto (fun t : ℝ => (Real.sin (c * t) - c * t) / (c * t) ^ 3) (𝓝[>] 0) (𝓝 (-1 / 6 : ℝ)) := by
  have hup : Tendsto (fun t : ℝ => (-1 / 6 : ℝ) + (c * t) ^ 2 / 120) (𝓝[>] 0) (𝓝 (-1 / 6 : ℝ)) := by
    have ht0 : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
      continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hq : Tendsto (fun t : ℝ => (-1 / 6 : ℝ) + (c * t) ^ 2 / 120) (𝓝[>] 0)
        (𝓝 ((-1 / 6 : ℝ) + (c * 0) ^ 2 / 120)) :=
      tendsto_const_nhds.add (((tendsto_const_nhds.mul ht0).pow 2).div_const 120)
    simpa using hq
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hct : 0 < c * t := mul_pos hc ht
    have hct3 : 0 < (c * t) ^ 3 := pow_pos hct 3
    have hb := (trig_taylor_bounds_nonneg (c * t) hct.le).1
    rw [le_div_iff₀ hct3]
    linarith
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hct : 0 < c * t := mul_pos hc ht
    have hct3 : 0 < (c * t) ^ 3 := pow_pos hct 3
    have hb := (trig_taylor_bounds_nonneg (c * t) hct.le).2.1
    rw [div_le_iff₀ hct3]
    nlinarith

private lemma tendsto_sin_sq_sub_div_pow4 (c : ℝ) (hc : 0 < c) :
    Tendsto (fun t : ℝ => (Real.sin (c * t) ^ 2 - (c * t) ^ 2) / (c * t) ^ 4)
      (𝓝[>] 0) (𝓝 (-1 / 3 : ℝ)) := by
  have h1 := tendsto_sin_sub_div_cube c hc
  have hsin_c : Tendsto (fun t : ℝ => Real.sin (c * t) / (c * t)) (𝓝[>] 0) (𝓝 1) := by
    have hdiv := (sin_slope_tendsto c).div_const c
    rw [div_self hc.ne'] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [mul_comm c t, div_div]
  have h2 : Tendsto (fun t : ℝ => (Real.sin (c * t) + c * t) / (c * t)) (𝓝[>] 0) (𝓝 2) := by
    have hadd : Tendsto (fun t : ℝ => Real.sin (c * t) / (c * t) + 1) (𝓝[>] 0) (𝓝 (1 + 1)) :=
      hsin_c.add tendsto_const_nhds
    norm_num at hadd
    refine hadd.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hct : c * t ≠ 0 := (mul_pos hc ht).ne'
    field_simp [hct]
  have hprod := h1.mul h2
  rw [show (-1 / 6 : ℝ) * 2 = -1 / 3 by norm_num] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have hct : c * t ≠ 0 := (mul_pos hc ht).ne'
  field_simp [hct]
  try ring

private lemma tendsto_one_sub_cos_div_sq :
    Tendsto (fun t : ℝ => (1 - Real.cos t) / t ^ 2) (𝓝[>] 0) (𝓝 (1 / 2 : ℝ)) := by
  have hlo : Tendsto (fun t : ℝ => (1 / 2 : ℝ) - t ^ 2 / 24) (𝓝[>] 0) (𝓝 (1 / 2 : ℝ)) := by
    have ht0 : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
      continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hq : Tendsto (fun t : ℝ => (1 / 2 : ℝ) - t ^ 2 / 24) (𝓝[>] 0)
        (𝓝 ((1 / 2 : ℝ) - (0 : ℝ) ^ 2 / 24)) :=
      tendsto_const_nhds.sub ((ht0.pow 2).div_const 24)
    simpa using hq
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have ht2 : 0 < t ^ 2 := sq_pos_of_pos ht
    have hb := (trig_taylor_bounds_nonneg t ht.le).2.2.2
    rw [le_div_iff₀ ht2]
    nlinarith
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have ht2 : 0 < t ^ 2 := sq_pos_of_pos ht
    have hb := (trig_taylor_bounds_nonneg t ht.le).2.2.1
    rw [div_le_iff₀ ht2]
    nlinarith


/-! ## §1 `E_{12}` `4 x 4` Dirac Algebra and Quartic-Wilson `FCC` Hamiltonian `H_FCC_W4` -/

/-- `4 x 4` Hermitian Dirac velocity matrices `α_0, α_1, α_2` lifted from `SpinorAndDirac.K_boost`. -/
noncomputable def diracAlpha (a : Fin 3) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (2 : ℂ) • K_boost a

/-- `4 x 4` Hermitian Dirac mass matrix `β = gamma0_p` lifted from `SpinorAndDirac`. -/
def diracBeta : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  gamma0_p

/-- `O_h`-symmetric `3D` `FCC` Dirac Bloch Hamiltonian with quartic Wilson mass term. -/
noncomputable def H_FCC_W4 (r4 m : ℝ) (k : Fin 3 → ℝ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (∑ i : Fin 3, ((fccSinVec k i : ℝ) : ℂ) • diracAlpha i) +
    ((m + fccWilson4 r4 k : ℝ) : ℂ) • diracBeta

private abbrev Mat4Z := Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℤ
private abbrev Gi4Z := Mat4Z × Mat4Z

private def gi4MulZ (a b : Gi4Z) : Gi4Z := (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)
private def gi4AddZ (a b : Gi4Z) : Gi4Z := (a.1 + b.1, a.2 + b.2)
private def gi4DagZ (a : Gi4Z) : Gi4Z := (a.1ᵀ, -a.2ᵀ)
private def gi4IZ (a : Gi4Z) : Gi4Z := (-a.2, a.1)
private def gi4NegIZ (a : Gi4Z) : Gi4Z := (a.2, -a.1)
private def gi4EqBool (a b : Gi4Z) : Bool := matEqBool2x2 a.1 b.1 && matEqBool2x2 a.2 b.2

private lemma giC_eq_of_gi4EqBool {ar ai br bi : Mat4Z}
    (h : gi4EqBool (ar, ai) (br, bi) = true) :
    giC ar ai = giC br bi := by
  have hp : matEqBool2x2 ar br = true ∧ matEqBool2x2 ai bi = true := Bool.and_eq_true_iff.mp h
  rw [mat_eq_of_bool2x2 hp.1, mat_eq_of_bool2x2 hp.2]

private def alphaZ : Fin 3 → Gi4Z
  | 0 => (0, matJ2Z ⊗ₖ matSXZ)
  | 1 => (0, matI2Z ⊗ₖ matJ2Z)
  | 2 => (matSZZ ⊗ₖ matSXZ, 0)

private def betaZ : Gi4Z := (matI2Z ⊗ₖ matSZZ, 0)

private lemma alpha0_gi4_check :
    gi4EqBool (gi4IZ (gi4MulZ (gi4MulZ (matI2Z ⊗ₖ matJ2Z, 0) (0, matSZZ ⊗ₖ matSZZ))
      (0, matSXZ ⊗ₖ matI2Z))) (alphaZ 0) = true := by
  decide +kernel

private lemma alpha2_gi4_check :
    gi4EqBool (gi4NegIZ (gi4MulZ (matI2Z ⊗ₖ matJ2Z, 0) (0, matSZZ ⊗ₖ matSZZ)))
      (alphaZ 2) = true := by
  decide +kernel

private lemma alpha_dag_check :
    ∀ a : Fin 3, gi4EqBool (gi4DagZ (alphaZ a)) (alphaZ a) = true := by
  decide +kernel

private lemma beta_dag_check :
    gi4EqBool (gi4DagZ betaZ) betaZ = true := by
  decide +kernel

private lemma alpha_anticomm_check :
    ∀ a b : Fin 3,
      gi4EqBool (gi4AddZ (gi4MulZ (alphaZ a) (alphaZ b)) (gi4MulZ (alphaZ b) (alphaZ a)))
        (if a = b then ((2 : ℤ) • 1, 0) else (0, 0)) = true := by
  decide +kernel

private lemma alpha_sq_check :
    ∀ a : Fin 3, gi4EqBool (gi4MulZ (alphaZ a) (alphaZ a)) (1, 0) = true := by
  decide +kernel

private lemma alpha_beta_anticomm_check :
    ∀ a : Fin 3,
      gi4EqBool (gi4AddZ (gi4MulZ (alphaZ a) betaZ) (gi4MulZ betaZ (alphaZ a))) (0, 0) = true := by
  decide +kernel

private lemma beta_sq_check :
    gi4EqBool (gi4MulZ betaZ betaZ) (1, 0) = true := by
  decide +kernel

private lemma diracAlpha_eq_giC (a : Fin 3) :
    diracAlpha a = giC (alphaZ a).1 (alphaZ a).2 := by
  have h2h : (2 : ℂ) * (1 / 2 : ℂ) = 1 := by norm_num
  fin_cases a
  · unfold diracAlpha K_boost
    rw [smul_smul, h2h, one_smul]
    unfold t10_4 t11_4 t12_4
    rw [giC_mul, giC_mul, giC_smul_I]
    exact giC_eq_of_gi4EqBool alpha0_gi4_check
  · unfold diracAlpha K_boost
    rw [smul_smul, h2h, one_smul]
    unfold t10_4
    rw [giC_smul_I, neg_zero]
    rfl
  · unfold diracAlpha K_boost
    rw [smul_smul, h2h, one_smul]
    unfold t10_4 t11_4
    rw [giC_mul, giC_smul_neg_I]
    exact giC_eq_of_gi4EqBool alpha2_gi4_check

private lemma diracBeta_eq_giC : diracBeta = giC betaZ.1 betaZ.2 := rfl

lemma diracAlpha_hermitian (a : Fin 3) : (diracAlpha a)ᴴ = diracAlpha a := by
  rw [diracAlpha_eq_giC a, giC_dag]
  exact giC_eq_of_gi4EqBool (alpha_dag_check a)

lemma diracBeta_hermitian : diracBetaᴴ = diracBeta := by
  rw [diracBeta_eq_giC, giC_dag]
  exact giC_eq_of_gi4EqBool beta_dag_check

lemma diracAlpha_sq (a : Fin 3) : diracAlpha a * diracAlpha a = 1 := by
  rw [diracAlpha_eq_giC a, giC_mul, ← giC_one]
  exact giC_eq_of_gi4EqBool (alpha_sq_check a)

lemma diracBeta_sq : diracBeta * diracBeta = 1 := by
  rw [diracBeta_eq_giC, giC_mul, ← giC_one]
  exact giC_eq_of_gi4EqBool beta_sq_check

lemma diracAlpha_anticomm (a b : Fin 3) :
    diracAlpha a * diracAlpha b + diracAlpha b * diracAlpha a =
      (if a = b then (2 : ℂ) else 0) • 1 := by
  rw [diracAlpha_eq_giC a, diracAlpha_eq_giC b, giC_mul, giC_mul, giC_add]
  have h := alpha_anticomm_check a b
  by_cases hab : a = b
  · simp only [hab, ↓reduceIte] at h ⊢
    rw [← giC_one, show (2 : ℂ) = ((2 : ℤ) : ℂ) by norm_num, giC_smul_int 2, smul_zero]
    exact giC_eq_of_gi4EqBool h
  · simp only [hab, ↓reduceIte, zero_smul] at h ⊢
    rw [← giC_zero]
    exact giC_eq_of_gi4EqBool h

lemma diracAlpha_beta_anticomm (a : Fin 3) :
    diracAlpha a * diracBeta + diracBeta * diracAlpha a = 0 := by
  rw [diracAlpha_eq_giC a, diracBeta_eq_giC, giC_mul, giC_mul, giC_add, ← giC_zero]
  exact giC_eq_of_gi4EqBool (alpha_beta_anticomm_check a)

lemma gamma0_p_mul_gamma_p_eq_diracAlpha :
    gamma0_p * gamma_p 1 = diracAlpha 0 ∧
    gamma0_p * gamma_p 2 = diracAlpha 1 ∧
    gamma0_p * gamma_p 3 = diracAlpha 2 := by
  have hb2 : gamma0_p * gamma0_p = 1 := diracBeta_sq
  have hstep : ∀ a : Fin 3,
      gamma0_p * ((2 : ℕ) • (gamma0_p * K_boost a)) = diracAlpha a := by
    intro a
    rw [two_smul, mul_add, ← Matrix.mul_assoc, hb2, Matrix.one_mul, diracAlpha,
      show (2 : ℂ) = 1 + 1 by norm_num, add_smul, one_smul]
  exact ⟨hstep 0, hstep 1, hstep 2⟩

private lemma clifford4_hermitian (v : Fin 3 → ℝ) (μ : ℝ) :
    ((∑ i : Fin 3, ((v i : ℝ) : ℂ) • diracAlpha i) + (μ : ℂ) • diracBeta)ᴴ =
      (∑ i : Fin 3, ((v i : ℝ) : ℂ) • diracAlpha i) + (μ : ℂ) • diracBeta := by
  rw [Fin.sum_univ_three]
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, diracAlpha_hermitian,
    diracBeta_hermitian, Complex.star_def, Complex.conj_ofReal]

private lemma clifford4_sq (v : Fin 3 → ℝ) (μ : ℝ) :
    ((∑ i : Fin 3, ((v i : ℝ) : ℂ) • diracAlpha i) + (μ : ℂ) • diracBeta) *
      ((∑ i : Fin 3, ((v i : ℝ) : ℂ) • diracAlpha i) + (μ : ℂ) • diracBeta) =
      (((∑ i : Fin 3, v i ^ 2) + μ ^ 2 : ℝ) : ℂ) • 1 := by
  have h10 : diracAlpha 1 * diracAlpha 0 = -(diracAlpha 0 * diracAlpha 1) :=
    eq_neg_of_add_eq_zero_right (by simpa using diracAlpha_anticomm 0 1)
  have h20 : diracAlpha 2 * diracAlpha 0 = -(diracAlpha 0 * diracAlpha 2) :=
    eq_neg_of_add_eq_zero_right (by simpa using diracAlpha_anticomm 0 2)
  have h21 : diracAlpha 2 * diracAlpha 1 = -(diracAlpha 1 * diracAlpha 2) :=
    eq_neg_of_add_eq_zero_right (by simpa using diracAlpha_anticomm 1 2)
  have hb0 : diracBeta * diracAlpha 0 = -(diracAlpha 0 * diracBeta) :=
    eq_neg_of_add_eq_zero_right (diracAlpha_beta_anticomm 0)
  have hb1 : diracBeta * diracAlpha 1 = -(diracAlpha 1 * diracBeta) :=
    eq_neg_of_add_eq_zero_right (diracAlpha_beta_anticomm 1)
  have hb2 : diracBeta * diracAlpha 2 = -(diracAlpha 2 * diracBeta) :=
    eq_neg_of_add_eq_zero_right (diracAlpha_beta_anticomm 2)
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    diracAlpha_sq, diracBeta_sq, h10, h20, h21, hb0, hb1, hb2, smul_neg]
  rw [mul_comm (v 1 : ℂ) (v 0 : ℂ), mul_comm (v 2 : ℂ) (v 0 : ℂ), mul_comm (v 2 : ℂ) (v 1 : ℂ),
    mul_comm (μ : ℂ) (v 0 : ℂ), mul_comm (μ : ℂ) (v 1 : ℂ), mul_comm (μ : ℂ) (v 2 : ℂ)]
  have hsum :
      ((v 0 : ℂ) * (v 0 : ℂ)) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) +
        ((v 1 : ℂ) * (v 1 : ℂ)) • 1 + ((v 2 : ℂ) * (v 2 : ℂ)) • 1 + ((μ : ℂ) * (μ : ℂ)) • 1 =
      (((v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) + μ ^ 2 : ℝ) : ℂ) • 1 := by
    rw [← add_smul, ← add_smul, ← add_smul]
    congr 1
    push_cast
    ring
  rw [← hsum]
  abel

theorem H_FCC_W4_eq_edge_sum (r4 m : ℝ) (k : Fin 3 → ℝ) :
    H_FCC_W4 r4 m k =
      ((1 / 4 : ℝ) : ℂ) • (∑ a : Fin 6, ((Real.sin (dot3R k (fccEdge6 a)) : ℝ) : ℂ) •
        (∑ i : Fin 3, ((fccEdge6 a i : ℝ) : ℂ) • diracAlpha i)) +
      ((m + fccWilson4 r4 k : ℝ) : ℂ) • diracBeta := by
  unfold H_FCC_W4
  congr 1
  simp only [Fin.sum_univ_three, sum_univ_6, fccSinVec, Complex.ofReal_mul, Complex.ofReal_add,
    mul_add, add_mul, smul_add, add_smul, smul_smul, mul_assoc]
  abel

theorem H_FCC_W4_hermitian (r4 m : ℝ) (k : Fin 3 → ℝ) :
    (H_FCC_W4 r4 m k)ᴴ = H_FCC_W4 r4 m k :=
  clifford4_hermitian (fccSinVec k) (m + fccWilson4 r4 k)

theorem H_FCC_W4_sq (r4 m : ℝ) (k : Fin 3 → ℝ) :
    H_FCC_W4 r4 m k * H_FCC_W4 r4 m k = ((fccDispSqW4 r4 m k : ℝ) : ℂ) • 1 :=
  clifford4_sq (fccSinVec k) (m + fccWilson4 r4 k)

theorem H_FCC_W4_reciprocal_periodic (r4 m : ℝ) (k : Fin 3 → ℝ) :
    H_FCC_W4 r4 m (k + ![Real.pi, Real.pi, Real.pi]) = H_FCC_W4 r4 m k := by
  unfold H_FCC_W4
  rw [fccSinVec_add_pi_pi_pi, fccWilson4_add_pi_pi_pi]


/-! ## §2 Exact `3D` Rest-Limit WEP (`W4`) vs Naive `O(k^2)` Wilson Failure (`W2`) -/

private lemma axisDispSqW4_hasDerivAt (r4 m t : ℝ) :
    HasDerivAt (axisDispSqW4 r4 m)
      (2 * Real.sin t * Real.cos t +
        2 * (m + 16 * r4 * (1 - Real.cos t) ^ 2) * (32 * r4 * (1 - Real.cos t) * Real.sin t)) t := by
  have hsin := (hasDerivAt_id t).sin
  have h1mc : HasDerivAt (fun u : ℝ => 1 - Real.cos u) (Real.sin t) t :=
    ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t).cos).congr_deriv (by dsimp only [id]; ring)
  have h1mc2 : HasDerivAt (fun u : ℝ => (1 - Real.cos u) ^ 2) (2 * (1 - Real.cos t) * Real.sin t) t :=
    (h1mc.fun_pow 2).congr_deriv (by simp; try ring)
  have hw : HasDerivAt (fun u : ℝ => m + 16 * r4 * (1 - Real.cos u) ^ 2)
      (32 * r4 * (1 - Real.cos t) * Real.sin t) t :=
    ((h1mc2.const_mul (16 * r4)).const_add m).congr_deriv (by ring)
  exact ((hsin.fun_pow 2).fun_add (hw.fun_pow 2)).congr_deriv (by simp; try ring)

theorem fccEnergyW4_first_deriv_at_zero (r4 m : ℝ) (hm : 0 < m) (i : Fin 3) :
    deriv (fun t => fccEnergyW4 r4 m (Function.update 0 i t)) 0 = 0 := by
  have hfun : (fun t => fccEnergyW4 r4 m (Function.update (0 : Fin 3 → ℝ) i t)) =
      fun t => Real.sqrt (axisDispSqW4 r4 m t) := by
    funext t; unfold fccEnergyW4; rw [fccDispSqW4_update_zero]
  rw [hfun]
  have hf0 : axisDispSqW4 r4 m 0 = m ^ 2 := by
    unfold axisDispSqW4; simp [Real.sin_zero, Real.cos_zero]
  have hsq := (axisDispSqW4_hasDerivAt r4 m 0).sqrt (by rw [hf0]; exact (sq_pos_of_pos hm).ne')
  rw [hsq.deriv]
  simp [Real.sin_zero, Real.cos_zero]

theorem fccEnergyW4_second_deriv_at_zero (r4 m : ℝ) (hm : 0 < m) (i : Fin 3) :
    HasDerivAt (fun s => deriv (fun t => fccEnergyW4 r4 m (Function.update 0 i t)) s) (1 / m) 0 := by
  have hfun : (fun t => fccEnergyW4 r4 m (Function.update (0 : Fin 3 → ℝ) i t)) =
      fun t => Real.sqrt (axisDispSqW4 r4 m t) := by
    funext t; unfold fccEnergyW4; rw [fccDispSqW4_update_zero]
  rw [hfun]
  let f : ℝ → ℝ := axisDispSqW4 r4 m
  let f' : ℝ → ℝ := fun t =>
    2 * Real.sin t * Real.cos t +
      2 * (m + 16 * r4 * (1 - Real.cos t) ^ 2) * (32 * r4 * (1 - Real.cos t) * Real.sin t)
  have hf0 : f 0 = m ^ 2 := by
    dsimp only [f, axisDispSqW4]; simp [Real.sin_zero, Real.cos_zero]
  have hf'0_val : f' 0 = 0 := by
    dsimp only [f']; simp [Real.sin_zero, Real.cos_zero]
  have hf_der : ∀ t : ℝ, HasDerivAt f (f' t) t := axisDispSqW4_hasDerivAt r4 m
  have hU_open : IsOpen {s : ℝ | 0 < f s} :=
    isOpen_lt continuous_const (continuous_iff_continuousAt.mpr fun t => (hf_der t).continuousAt)
  have h0U : (0 : ℝ) ∈ {s : ℝ | 0 < f s} := by
    change 0 < f 0; rw [hf0]; positivity
  have hev : (fun s => deriv (fun t => Real.sqrt (f t)) s) =ᶠ[𝓝 0]
      (fun s => f' s / (2 * Real.sqrt (f s))) := by
    refine Filter.eventually_of_mem (hU_open.mem_nhds h0U) fun s hs => ?_
    exact ((hf_der s).sqrt hs.ne').deriv
  have ht1 : HasDerivAt (fun u : ℝ => 2 * Real.sin u * Real.cos u) 2 0 := by
    have h1 := (((hasDerivAt_id (0 : ℝ)).sin).const_mul 2).fun_mul (hasDerivAt_id (0 : ℝ)).cos
    refine h1.congr_deriv ?_
    simp [Real.sin_zero, Real.cos_zero]
  have h1mc0 : HasDerivAt (fun u : ℝ => 1 - Real.cos u) 0 0 := by
    simpa [Real.sin_zero] using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub (hasDerivAt_id (0 : ℝ)).cos
  have ht2 : HasDerivAt
      (fun u : ℝ => 2 * (m + 16 * r4 * (1 - Real.cos u) ^ 2) * (32 * r4 * (1 - Real.cos u) * Real.sin u))
      0 0 := by
    have hL : HasDerivAt (fun u : ℝ => 2 * (m + 16 * r4 * (1 - Real.cos u) ^ 2)) 0 0 := by
      have hsq := ((h1mc0.fun_pow 2).const_mul (16 * r4)).const_add m
      simpa [Real.cos_zero] using hsq.const_mul 2
    have hR : HasDerivAt (fun u : ℝ => 32 * r4 * (1 - Real.cos u) * Real.sin u) 0 0 := by
      have hmR := (h1mc0.const_mul (32 * r4)).fun_mul (hasDerivAt_id (0 : ℝ)).sin
      simpa [Real.sin_zero, Real.cos_zero] using hmR
    simpa [Real.sin_zero, Real.cos_zero] using hL.fun_mul hR
  have hf'_der : HasDerivAt f' 2 0 := by
    simpa [f'] using ht1.fun_add ht2
  have hden_der : HasDerivAt (fun s => 2 * Real.sqrt (f s)) 0 0 := by
    have hsq := (hf_der 0).sqrt (by rw [hf0]; exact (sq_pos_of_pos hm).ne')
    have hmul := hsq.const_mul 2
    refine hmul.congr_deriv ?_
    rw [hf'0_val]; simp
  have hden0 : 2 * Real.sqrt (f 0) = 2 * m := by
    rw [hf0, Real.sqrt_sq hm.le]
  have hquot : HasDerivAt (fun s => f' s / (2 * Real.sqrt (f s))) (1 / m) 0 := by
    have hq := hf'_der.fun_div hden_der (by rw [hden0]; positivity)
    refine hq.congr_deriv ?_
    rw [hden0, hf'0_val]
    field_simp [hm.ne']
    try ring
  exact hquot.congr_of_eventuallyEq hev

/-- Exact gravitational WEP rest-limit relation for arbitrary `Phi x0` with `0 < 1 + 2 * Phi x0`:
mass `m > 0` and quartic Wilson parameter `r4` cancel identically. -/
theorem fccEnergyW4_grav_weq_general (r4 m : ℝ) (Phi : ℝ → ℝ) (x0 gPhi : ℝ)
    (hm : 0 < m) (hPhi : 0 < 1 + 2 * Phi x0) (hPhiD : HasDerivAt Phi gPhi x0) (i : Fin 3) :
    HasDerivAt (fun x => fccEnergyW4 r4 (m * Real.sqrt (1 + 2 * Phi x)) 0)
      (m * gPhi / Real.sqrt (1 + 2 * Phi x0)) x0 ∧
    HasDerivAt (fun s => deriv (fun t => fccEnergyW4 r4 (m * Real.sqrt (1 + 2 * Phi x0))
      (Function.update 0 i t)) s) (1 / (m * Real.sqrt (1 + 2 * Phi x0))) 0 ∧
    -(deriv (fun s => deriv (fun t => fccEnergyW4 r4 (m * Real.sqrt (1 + 2 * Phi x0))
      (Function.update 0 i t)) s) 0) *
      deriv (fun x => fccEnergyW4 r4 (m * Real.sqrt (1 + 2 * Phi x)) 0) x0 =
      -gPhi / (1 + 2 * Phi x0) := by
  have hN_pos : 0 < Real.sqrt (1 + 2 * Phi x0) := Real.sqrt_pos.mpr hPhi
  have hmeff_pos : 0 < m * Real.sqrt (1 + 2 * Phi x0) := mul_pos hm hN_pos
  have hEx_eq : (fun x => fccEnergyW4 r4 (m * Real.sqrt (1 + 2 * Phi x)) 0) =
      fun x => m * Real.sqrt (1 + 2 * Phi x) := by
    funext x
    exact fccEnergyW4_zero r4 (m * Real.sqrt (1 + 2 * Phi x))
      (mul_nonneg hm.le (Real.sqrt_nonneg _))
  have hEx : HasDerivAt (fun x => fccEnergyW4 r4 (m * Real.sqrt (1 + 2 * Phi x)) 0)
      (m * gPhi / Real.sqrt (1 + 2 * Phi x0)) x0 := by
    rw [hEx_eq]
    have h1 : HasDerivAt (fun x => 1 + 2 * Phi x) (2 * gPhi) x0 :=
      (hPhiD.const_mul 2).const_add 1
    have h2 := (h1.sqrt hPhi.ne').const_mul m
    refine h2.congr_deriv ?_
    field_simp [hN_pos.ne']
  have hEk2 := fccEnergyW4_second_deriv_at_zero r4 (m * Real.sqrt (1 + 2 * Phi x0)) hmeff_pos i
  refine ⟨hEx, hEk2, ?_⟩
  rw [hEk2.deriv, hEx.deriv]
  have hsq : Real.sqrt (1 + 2 * Phi x0) ^ 2 = 1 + 2 * Phi x0 := Real.sq_sqrt hPhi.le
  calc -(1 / (m * Real.sqrt (1 + 2 * Phi x0))) * (m * gPhi / Real.sqrt (1 + 2 * Phi x0))
      = -gPhi / Real.sqrt (1 + 2 * Phi x0) ^ 2 := by
          field_simp [hm.ne', hN_pos.ne']
    _ = -gPhi / (1 + 2 * Phi x0) := by rw [hsq]

/-- Exact finite-`m` gravitational WEP at `Phi x0 = 0`: the semi-classical rest-limit acceleration
`-(deriv_k2 E) * (deriv_x E)` equals `-gPhi` identically for ALL finite `m > 0` and ALL `r4 : ℝ`. -/
theorem fccEnergyW4_grav_weq_exact (r4 m : ℝ) (Phi : ℝ → ℝ) (x0 gPhi : ℝ)
    (hm : 0 < m) (hPhi0 : Phi x0 = 0) (hPhiD : HasDerivAt Phi gPhi x0) (i : Fin 3) :
    HasDerivAt (fun x => fccEnergyW4 r4 (m * Real.sqrt (1 + 2 * Phi x)) 0) (m * gPhi) x0 ∧
    HasDerivAt (fun s => deriv (fun t => fccEnergyW4 r4 (m * Real.sqrt (1 + 2 * Phi x0))
      (Function.update 0 i t)) s) (1 / m) 0 ∧
    -(deriv (fun s => deriv (fun t => fccEnergyW4 r4 (m * Real.sqrt (1 + 2 * Phi x0))
      (Function.update 0 i t)) s) 0) *
      deriv (fun x => fccEnergyW4 r4 (m * Real.sqrt (1 + 2 * Phi x)) 0) x0 = -gPhi := by
  have hPhi : 0 < 1 + 2 * Phi x0 := by rw [hPhi0]; norm_num
  have hgen := fccEnergyW4_grav_weq_general r4 m Phi x0 gPhi hm hPhi hPhiD i
  simpa [hPhi0] using hgen

private lemma axisDispSqW2_hasDerivAt (r2 m t : ℝ) :
    HasDerivAt (axisDispSqW2 r2 m)
      (2 * Real.sin t * Real.cos t +
        2 * (m + 4 * r2 * (1 - Real.cos t)) * (4 * r2 * Real.sin t)) t := by
  have hsin := (hasDerivAt_id t).sin
  have h1mc : HasDerivAt (fun u : ℝ => 1 - Real.cos u) (Real.sin t) t :=
    ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t).cos).congr_deriv (by dsimp only [id]; ring)
  have hw : HasDerivAt (fun u : ℝ => m + 4 * r2 * (1 - Real.cos u)) (4 * r2 * Real.sin t) t :=
    ((h1mc.const_mul (4 * r2)).const_add m).congr_deriv (by ring)
  exact ((hsin.fun_pow 2).fun_add (hw.fun_pow 2)).congr_deriv (by simp; try ring)

theorem fccEnergyW2_first_deriv_at_zero (r2 m : ℝ) (hm : 0 < m) (i : Fin 3) :
    deriv (fun t => fccEnergyW2 r2 m (Function.update 0 i t)) 0 = 0 := by
  have hfun : (fun t => fccEnergyW2 r2 m (Function.update (0 : Fin 3 → ℝ) i t)) =
      fun t => Real.sqrt (axisDispSqW2 r2 m t) := by
    funext t; unfold fccEnergyW2; rw [fccDispSqW2_update_zero]
  rw [hfun]
  have hg0 : axisDispSqW2 r2 m 0 = m ^ 2 := by
    unfold axisDispSqW2; simp [Real.sin_zero, Real.cos_zero]
  have hsq := (axisDispSqW2_hasDerivAt r2 m 0).sqrt (by rw [hg0]; exact (sq_pos_of_pos hm).ne')
  rw [hsq.deriv]
  simp [Real.sin_zero, Real.cos_zero]

/-- Naive `O(k^2)` Wilson dispersion shifts the rest-limit inverse inertial mass to
`(1 + 4 * r2 * m) / m`, causing an exact `O(m)` WEP violation for every `r2 > 0, m > 0`. -/
theorem fccEnergyW2_second_deriv_at_zero (r2 m : ℝ) (hm : 0 < m) (i : Fin 3) :
    HasDerivAt (fun s => deriv (fun t => fccEnergyW2 r2 m (Function.update 0 i t)) s)
      ((1 + 4 * r2 * m) / m) 0 := by
  have hfun : (fun t => fccEnergyW2 r2 m (Function.update (0 : Fin 3 → ℝ) i t)) =
      fun t => Real.sqrt (axisDispSqW2 r2 m t) := by
    funext t; unfold fccEnergyW2; rw [fccDispSqW2_update_zero]
  rw [hfun]
  let g : ℝ → ℝ := axisDispSqW2 r2 m
  let g' : ℝ → ℝ := fun t =>
    2 * Real.sin t * Real.cos t + 2 * (m + 4 * r2 * (1 - Real.cos t)) * (4 * r2 * Real.sin t)
  have hg0 : g 0 = m ^ 2 := by
    dsimp only [g, axisDispSqW2]; simp [Real.sin_zero, Real.cos_zero]
  have hg'0_val : g' 0 = 0 := by
    dsimp only [g']; simp [Real.sin_zero, Real.cos_zero]
  have hg_der : ∀ t : ℝ, HasDerivAt g (g' t) t := axisDispSqW2_hasDerivAt r2 m
  have hU_open : IsOpen {s : ℝ | 0 < g s} :=
    isOpen_lt continuous_const (continuous_iff_continuousAt.mpr fun t => (hg_der t).continuousAt)
  have h0U : (0 : ℝ) ∈ {s : ℝ | 0 < g s} := by
    change 0 < g 0; rw [hg0]; positivity
  have hev : (fun s => deriv (fun t => Real.sqrt (g t)) s) =ᶠ[𝓝 0]
      (fun s => g' s / (2 * Real.sqrt (g s))) := by
    refine Filter.eventually_of_mem (hU_open.mem_nhds h0U) fun s hs => ?_
    exact ((hg_der s).sqrt hs.ne').deriv
  have ht1 : HasDerivAt (fun u : ℝ => 2 * Real.sin u * Real.cos u) 2 0 := by
    have h1 := (((hasDerivAt_id (0 : ℝ)).sin).const_mul 2).fun_mul (hasDerivAt_id (0 : ℝ)).cos
    refine h1.congr_deriv ?_
    simp [Real.sin_zero, Real.cos_zero]
  have h1mc0 : HasDerivAt (fun u : ℝ => 1 - Real.cos u) 0 0 := by
    simpa [Real.sin_zero] using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub (hasDerivAt_id (0 : ℝ)).cos
  have ht2 : HasDerivAt
      (fun u : ℝ => 2 * (m + 4 * r2 * (1 - Real.cos u)) * (4 * r2 * Real.sin u))
      (8 * r2 * m) 0 := by
    have hL : HasDerivAt (fun u : ℝ => 2 * (m + 4 * r2 * (1 - Real.cos u))) 0 0 := by
      simpa using (((h1mc0.const_mul (4 * r2)).const_add m).const_mul 2)
    have hR : HasDerivAt (fun u : ℝ => 4 * r2 * Real.sin u) (4 * r2) 0 := by
      simpa [Real.cos_zero] using ((hasDerivAt_id (0 : ℝ)).sin).const_mul (4 * r2)
    refine (hL.fun_mul hR).congr_deriv ?_
    simp [Real.sin_zero, Real.cos_zero]
    try ring
  have hg'_der : HasDerivAt g' (2 + 8 * r2 * m) 0 := by
    simpa [g'] using ht1.fun_add ht2
  have hden_der : HasDerivAt (fun s => 2 * Real.sqrt (g s)) 0 0 := by
    have hsq := (hg_der 0).sqrt (by rw [hg0]; exact (sq_pos_of_pos hm).ne')
    refine (hsq.const_mul 2).congr_deriv ?_
    rw [hg'0_val]; simp
  have hden0 : 2 * Real.sqrt (g 0) = 2 * m := by
    rw [hg0, Real.sqrt_sq hm.le]
  have hquot : HasDerivAt (fun s => g' s / (2 * Real.sqrt (g s))) ((1 + 4 * r2 * m) / m) 0 := by
    have hq := hg'_der.fun_div hden_der (by rw [hden0]; positivity)
    refine hq.congr_deriv ?_
    rw [hden0, hg'0_val]
    field_simp [hm.ne']
    try ring
  exact hquot.congr_of_eventuallyEq hev

theorem fccEnergyW2_weq_violation (r2 m : ℝ) (hr2 : 0 < r2) (hm : 0 < m) (i : Fin 3) :
    fccEnergyW2 r2 m 0 *
      deriv (fun s => deriv (fun t => fccEnergyW2 r2 m (Function.update 0 i t)) s) 0 =
        1 + 4 * r2 * m ∧
    1 < 1 + 4 * r2 * m ∧
    deriv (fun s => deriv (fun t => fccEnergyW2 r2 m (Function.update 0 i t)) s) 0 ≠ 1 / m := by
  have hd2 := (fccEnergyW2_second_deriv_at_zero r2 m hm i).deriv
  have hE0 := fccEnergyW2_zero r2 m hm.le
  refine ⟨?_, by nlinarith, ?_⟩
  · rw [hE0, hd2]
    field_simp [hm.ne']
  · rw [hd2]
    intro heq
    have hmul : (1 + 4 * r2 * m) / m * m = (1 / m) * m := congrArg (· * m) heq
    rw [div_mul_cancel₀ _ hm.ne', one_div_mul_cancel hm.ne'] at hmul
    nlinarith


/-! ## §3 Bare Nodal Lines and Global First-BZ Doubler Elimination (`r4 > 0, m ≥ 0`) -/

/-- Bare (`r4 = 0, m = 0`) `FCC` Dirac dispersion vanishes identically along `3` continuous 1D
Fermi nodal lines along the `X-W` zone edges. -/
theorem fccDispSqW4_nodal_lines_bare (t : ℝ) :
    fccDispSqW4 0 0 ![t, 0, Real.pi] = 0 ∧
    fccDispSqW4 0 0 ![Real.pi, t, 0] = 0 ∧
    fccDispSqW4 0 0 ![0, Real.pi, t] = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · unfold fccDispSqW4 fccWilson4
    rw [Fin.sum_univ_three, fccSinVec_0, fccSinVec_1, fccSinVec_2]
    simp [Real.sin_zero, Real.sin_pi, Real.cos_zero, Real.cos_pi]

private lemma cos_eq_one_of_abs_lt_two_pi {x : ℝ}
    (hx : |x| < 2 * Real.pi) (hcos : Real.cos x = 1) : x = 0 := by
  have hpos_imp : ∀ y : ℝ, 0 < y → y < 2 * Real.pi → Real.cos y < 1 := by
    intro y hy0 hy2
    by_cases hypi : y ≤ Real.pi
    · simpa [Real.cos_zero] using Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hypi hy0
    · have hlt : Real.pi < y := lt_of_not_ge hypi
      have hz0 : 0 < 2 * Real.pi - y := by linarith
      have hzpi : 2 * Real.pi - y ≤ Real.pi := by linarith
      have hc := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hzpi hz0
      rw [Real.cos_two_pi_sub, Real.cos_zero] at hc
      exact hc
  by_contra hne
  rw [abs_lt] at hx
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · have hlt := hpos_imp (-x) (by linarith) (by linarith)
    rw [Real.cos_neg] at hlt
    linarith
  · have hlt := hpos_imp x hpos hx.2
    linarith

/-- Global `FCC` first-BZ doubler-free theorem: for EVERY `r4 > 0`, `m ≥ 0`, and EVERY nonzero
momentum `k ≠ 0` in `|k 0| + |k 1| + |k 2| < 2 π` (strictly containing the entire closed `FCC`
first Brillouin zone `{k | |k_i| ≤ π, |k_0| + |k_1| + |k_2| ≤ 3π/2}`), `m < fccEnergyW4 r4 m k`. -/
theorem fccEnergyW4_gt_mass_on_firstBZ (r4 m : ℝ) (hr4 : 0 < r4) (hm : 0 ≤ m)
    (k : Fin 3 → ℝ) (hk_ne : k ≠ 0) (hk_bz : |k 0| + |k 1| + |k 2| < 2 * Real.pi) :
    m < fccEnergyW4 r4 m k := by
  have hterm_nn : ∀ a : Fin 6, 0 ≤ 1 - Real.cos (dot3R k (fccEdge6 a)) :=
    fun a => by linarith [Real.cos_le_one (dot3R k (fccEdge6 a))]
  have hsum_nn : 0 ≤ ∑ a : Fin 6, (1 - Real.cos (dot3R k (fccEdge6 a))) :=
    Finset.sum_nonneg fun a _ => hterm_nn a
  have hsum_pos : 0 < ∑ a : Fin 6, (1 - Real.cos (dot3R k (fccEdge6 a))) := by
    rcases hsum_nn.eq_or_lt with h0 | hpos
    · exfalso
      have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => hterm_nn a)).mp h0.symm
      obtain ⟨hd0, hd1, hd2, _, _, _⟩ := dot3R_fccEdge6 k
      have hc0 : Real.cos (k 0 + k 1) = 1 := by
        have h := hall 0 (Finset.mem_univ 0); rw [hd0] at h; linarith
      have hc1 : Real.cos (k 0 - k 1) = 1 := by
        have h := hall 1 (Finset.mem_univ 1); rw [hd1] at h; linarith
      have hc2 : Real.cos (k 0 + k 2) = 1 := by
        have h := hall 2 (Finset.mem_univ 2); rw [hd2] at h; linarith
      have ha0 : |k 0 + k 1| < 2 * Real.pi := by
        have h1 : |k 0 + k 1| ≤ |k 0| + |k 1| := abs_add_le _ _
        have h2 : 0 ≤ |k 2| := abs_nonneg _
        linarith
      have ha1 : |k 0 - k 1| < 2 * Real.pi := by
        have h1 : |k 0 - k 1| ≤ |k 0| + |k 1| := by
          simpa [sub_eq_add_neg, abs_neg] using abs_add_le (k 0) (-k 1)
        have h2 : 0 ≤ |k 2| := abs_nonneg _
        linarith
      have ha2 : |k 0 + k 2| < 2 * Real.pi := by
        have h1 : |k 0 + k 2| ≤ |k 0| + |k 2| := abs_add_le _ _
        have h2 : 0 ≤ |k 1| := abs_nonneg _
        linarith
      have e0 := cos_eq_one_of_abs_lt_two_pi ha0 hc0
      have e1 := cos_eq_one_of_abs_lt_two_pi ha1 hc1
      have e2 := cos_eq_one_of_abs_lt_two_pi ha2 hc2
      apply hk_ne
      funext i
      fin_cases i <;> simp <;> linarith
    · exact hpos
  have hw_pos : 0 < fccWilson4 r4 k := by
    unfold fccWilson4
    exact mul_pos hr4 (sq_pos_of_pos hsum_pos)
  have hdisp_gt : m ^ 2 < fccDispSqW4 r4 m k := by
    unfold fccDispSqW4
    have hsin_nn : 0 ≤ ∑ i : Fin 3, (fccSinVec k i) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith
  calc m = Real.sqrt (m ^ 2) := (Real.sqrt_sq hm).symm
    _ < Real.sqrt (fccDispSqW4 r4 m k) := Real.sqrt_lt_sqrt (sq_nonneg m) hdisp_gt

/-- Quartic Wilson (`r4 > 0, m ≥ 0`) gaps all `3` bare nodal lines (`E = m + 64 r4 > m` for all `t`)
and every high-symmetry BZ boundary point (`X`, `L`, `W`, `K`), while `![π, π, π]` is a primitive
`FCC` reciprocal-lattice translation of `Γ = 0` (`E = m`). -/
theorem fccEnergyW4_nodal_lines_and_bz_gapped (r4 m : ℝ) (hr4 : 0 < r4) (hm : 0 ≤ m) :
    (∀ t : ℝ,
      fccEnergyW4 r4 m ![t, 0, Real.pi] = m + 64 * r4 ∧ m < fccEnergyW4 r4 m ![t, 0, Real.pi] ∧
      fccEnergyW4 r4 m ![Real.pi, t, 0] = m + 64 * r4 ∧ m < fccEnergyW4 r4 m ![Real.pi, t, 0] ∧
      fccEnergyW4 r4 m ![0, Real.pi, t] = m + 64 * r4 ∧ m < fccEnergyW4 r4 m ![0, Real.pi, t]) ∧
    (fccEnergyW4 r4 m ![0, 0, Real.pi] = m + 64 * r4 ∧ m < fccEnergyW4 r4 m ![0, 0, Real.pi]) ∧
    (fccEnergyW4 r4 m ![Real.pi / 2, Real.pi / 2, Real.pi / 2] = m + 36 * r4 ∧
      m < fccEnergyW4 r4 m ![Real.pi / 2, Real.pi / 2, Real.pi / 2]) ∧
    (fccEnergyW4 r4 m ![Real.pi / 2, Real.pi, 0] = m + 64 * r4 ∧
      m < fccEnergyW4 r4 m ![Real.pi / 2, Real.pi, 0]) ∧
    ((∑ a : Fin 6, (1 - Real.cos (dot3R ![3 * Real.pi / 4, 3 * Real.pi / 4, 0] (fccEdge6 a)))) =
        5 + 2 * Real.sqrt 2 ∧
      m < fccEnergyW4 r4 m ![3 * Real.pi / 4, 3 * Real.pi / 4, 0]) ∧
    fccEnergyW4 r4 m ![Real.pi, Real.pi, Real.pi] = m := by
  have hnodal : ∀ t : ℝ,
      fccEnergyW4 r4 m ![t, 0, Real.pi] = m + 64 * r4 ∧
      fccEnergyW4 r4 m ![Real.pi, t, 0] = m + 64 * r4 ∧
      fccEnergyW4 r4 m ![0, Real.pi, t] = m + 64 * r4 := by
    intro t
    have hnn : 0 ≤ m + 64 * r4 := by linarith
    refine ⟨?_, ?_, ?_⟩
    · unfold fccEnergyW4 fccDispSqW4 fccWilson4
      rw [Fin.sum_univ_three, fccSinVec_0, fccSinVec_1, fccSinVec_2, fccLap_closed]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, Real.sin_zero, Real.sin_pi, Real.cos_zero, Real.cos_pi]
      rw [show (1 / 2 * Real.sin t * (1 + -1)) ^ 2 + (1 / 2 * 0 * (Real.cos t + -1)) ^ 2 +
            (1 / 2 * 0 * (Real.cos t + 1)) ^ 2 +
            (m + r4 * (6 - 2 * (Real.cos t * 1 + Real.cos t * -1 + 1 * -1)) ^ 2) ^ 2 =
            (m + 64 * r4) ^ 2 by ring]
      exact Real.sqrt_sq hnn
    · unfold fccEnergyW4 fccDispSqW4 fccWilson4
      rw [Fin.sum_univ_three, fccSinVec_0, fccSinVec_1, fccSinVec_2, fccLap_closed]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, Real.sin_zero, Real.sin_pi, Real.cos_zero, Real.cos_pi]
      rw [show (1 / 2 * 0 * (Real.cos t + 1)) ^ 2 + (1 / 2 * Real.sin t * (-1 + 1)) ^ 2 +
            (1 / 2 * 0 * (-1 + Real.cos t)) ^ 2 +
            (m + r4 * (6 - 2 * (-1 * Real.cos t + -1 * 1 + Real.cos t * 1)) ^ 2) ^ 2 =
            (m + 64 * r4) ^ 2 by ring]
      exact Real.sqrt_sq hnn
    · unfold fccEnergyW4 fccDispSqW4 fccWilson4
      rw [Fin.sum_univ_three, fccSinVec_0, fccSinVec_1, fccSinVec_2, fccLap_closed]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, Real.sin_zero, Real.sin_pi, Real.cos_zero, Real.cos_pi]
      rw [show (1 / 2 * 0 * (-1 + Real.cos t)) ^ 2 + (1 / 2 * 0 * (1 + Real.cos t)) ^ 2 +
            (1 / 2 * Real.sin t * (1 + -1)) ^ 2 +
            (m + r4 * (6 - 2 * (1 * -1 + 1 * Real.cos t + -1 * Real.cos t)) ^ 2) ^ 2 =
            (m + 64 * r4) ^ 2 by ring]
      exact Real.sqrt_sq hnn
  have hL : fccEnergyW4 r4 m ![Real.pi / 2, Real.pi / 2, Real.pi / 2] = m + 36 * r4 := by
    unfold fccEnergyW4 fccDispSqW4 fccWilson4
    rw [Fin.sum_univ_three, fccSinVec_0, fccSinVec_1, fccSinVec_2, fccLap_closed]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Real.cos_pi_div_two]
    have harg : (1 / 2 * Real.sin (Real.pi / 2) * (0 + 0)) ^ 2 +
        (1 / 2 * Real.sin (Real.pi / 2) * (0 + 0)) ^ 2 +
        (1 / 2 * Real.sin (Real.pi / 2) * (0 + 0)) ^ 2 +
        (m + r4 * (6 - 2 * (0 * 0 + 0 * 0 + 0 * 0)) ^ 2) ^ 2 = (m + 36 * r4) ^ 2 := by ring
    rw [harg, Real.sqrt_sq (by linarith)]
  have hK_lap :
      (∑ a : Fin 6, (1 - Real.cos (dot3R ![3 * Real.pi / 4, 3 * Real.pi / 4, 0] (fccEdge6 a)))) =
        5 + 2 * Real.sqrt 2 := by
    rw [fccLap_closed]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Real.cos_zero]
    have hc34 : Real.cos (3 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
      rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.cos_sub, Real.cos_pi,
        Real.sin_pi, Real.cos_pi_div_four]
      ring
    rw [hc34]
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    linear_combination -(1 / 2 : ℝ) * hs2
  have hK_gt : m < fccEnergyW4 r4 m ![3 * Real.pi / 4, 3 * Real.pi / 4, 0] := by
    have hne : (![3 * Real.pi / 4, 3 * Real.pi / 4, 0] : Fin 3 → ℝ) ≠ 0 := by
      intro h0
      have h := congrFun h0 0
      simp only [Matrix.cons_val_zero, Pi.zero_apply] at h
      linarith [Real.pi_pos]
    have hbz : |(![3 * Real.pi / 4, 3 * Real.pi / 4, 0] : Fin 3 → ℝ) 0| +
        |(![3 * Real.pi / 4, 3 * Real.pi / 4, 0] : Fin 3 → ℝ) 1| +
        |(![3 * Real.pi / 4, 3 * Real.pi / 4, 0] : Fin 3 → ℝ) 2| < 2 * Real.pi := by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, abs_zero, abs_of_pos (by linarith [Real.pi_pos] : 0 < 3 * Real.pi / 4)]
      linarith [Real.pi_pos]
    exact fccEnergyW4_gt_mass_on_firstBZ r4 m hr4 hm _ hne hbz
  have hPi3 : fccEnergyW4 r4 m ![Real.pi, Real.pi, Real.pi] = m := by
    have hEq : (![Real.pi, Real.pi, Real.pi] : Fin 3 → ℝ) = 0 + ![Real.pi, Real.pi, Real.pi] := by
      funext i; simp
    unfold fccEnergyW4 fccDispSqW4
    rw [hEq, fccSinVec_add_pi_pi_pi, fccWilson4_add_pi_pi_pi]
    change fccEnergyW4 r4 m 0 = m
    exact fccEnergyW4_zero r4 m hm
  refine ⟨fun t => ?_, ?_, ?_, ?_, ⟨hK_lap, hK_gt⟩, hPi3⟩
  · obtain ⟨h1, h2, h3⟩ := hnodal t
    exact ⟨h1, by linarith, h2, by linarith, h3, by linarith⟩
  · have hX := (hnodal 0).1
    exact ⟨hX, by linarith⟩
  · exact ⟨hL, by linarith⟩
  · have hW_eq : fccEnergyW4 r4 m ![Real.pi / 2, Real.pi, 0] = m + 64 * r4 := by
      unfold fccEnergyW4 fccDispSqW4 fccWilson4
      rw [Fin.sum_univ_three, fccSinVec_0, fccSinVec_1, fccSinVec_2, fccLap_closed]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, Real.sin_zero, Real.sin_pi, Real.cos_zero, Real.cos_pi, Real.cos_pi_div_two]
      have harg : (1 / 2 * Real.sin (Real.pi / 2) * (-1 + 1)) ^ 2 + (1 / 2 * 0 * (0 + 1)) ^ 2 +
          (1 / 2 * 0 * (0 + -1)) ^ 2 +
          (m + r4 * (6 - 2 * (0 * -1 + 0 * 1 + -1 * 1)) ^ 2) ^ 2 = (m + 64 * r4) ^ 2 := by ring
      rw [harg, Real.sqrt_sq (by linarith)]
    exact ⟨hW_eq, by linarith⟩


/-! ## §4 Exact `O(k^2)` Isotropy (`c_eff = 1`) and `O(k^4)` Cubic Lorentz Violation -/

private lemma fcc_metric_sum_eq (k : Fin 3 → ℝ) (i : Fin 3) :
    (1 / 4 : ℝ) * ∑ a : Fin 6, dot3R k (fccEdge6 a) * fccEdge6 a i = k i := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := dot3R_fccEdge6 k
  rw [sum_univ_6, h0, h1, h2, h3, h4, h5]
  fin_cases i
  · change (1 / 4 : ℝ) * ((k 0 + k 1) * fccEdge6 0 0 + ((k 0 - k 1) * fccEdge6 1 0 +
        ((k 0 + k 2) * fccEdge6 2 0 + ((k 0 - k 2) * fccEdge6 3 0 +
        ((k 1 + k 2) * fccEdge6 4 0 + (k 1 - k 2) * fccEdge6 5 0))))) = k 0
    simp [fccEdge6]; ring
  · change (1 / 4 : ℝ) * ((k 0 + k 1) * fccEdge6 0 1 + ((k 0 - k 1) * fccEdge6 1 1 +
        ((k 0 + k 2) * fccEdge6 2 1 + ((k 0 - k 2) * fccEdge6 3 1 +
        ((k 1 + k 2) * fccEdge6 4 1 + (k 1 - k 2) * fccEdge6 5 1))))) = k 1
    simp [fccEdge6]; ring
  · change (1 / 4 : ℝ) * ((k 0 + k 1) * fccEdge6 0 2 + ((k 0 - k 1) * fccEdge6 1 2 +
        ((k 0 + k 2) * fccEdge6 2 2 + ((k 0 - k 2) * fccEdge6 3 2 +
        ((k 1 + k 2) * fccEdge6 4 2 + (k 1 - k 2) * fccEdge6 5 2))))) = k 2
    simp [fccEdge6]; ring

/-- Exact `O(k^2)` isotropy with `c_eff = 1` in EVERY direction `k : Fin 3 → ℝ` for ALL `r4 : ℝ`. -/
theorem fccDispSqW4_isotropic_c_eff_one (r4 : ℝ) (k : Fin 3 → ℝ) :
    Tendsto (fun ε : ℝ => fccDispSqW4 r4 0 (ε • k) / ε ^ 2) (𝓝[>] 0) (𝓝 (dot3R k k)) := by
  have hcomp : ∀ i : Fin 3,
      Tendsto (fun ε : ℝ => fccSinVec (ε • k) i / ε) (𝓝[>] 0) (𝓝 (k i)) := by
    intro i
    have hterm : ∀ a : Fin 6,
        Tendsto (fun ε : ℝ => (Real.sin (ε * dot3R k (fccEdge6 a)) / ε) * fccEdge6 a i)
          (𝓝[>] 0) (𝓝 (dot3R k (fccEdge6 a) * fccEdge6 a i)) :=
      fun a => (sin_slope_tendsto (dot3R k (fccEdge6 a))).mul_const (fccEdge6 a i)
    have hsum : Tendsto
        (fun ε : ℝ => (1 / 4 : ℝ) *
          ((Real.sin (ε * dot3R k (fccEdge6 0)) / ε) * fccEdge6 0 i +
          ((Real.sin (ε * dot3R k (fccEdge6 1)) / ε) * fccEdge6 1 i +
          ((Real.sin (ε * dot3R k (fccEdge6 2)) / ε) * fccEdge6 2 i +
          ((Real.sin (ε * dot3R k (fccEdge6 3)) / ε) * fccEdge6 3 i +
          ((Real.sin (ε * dot3R k (fccEdge6 4)) / ε) * fccEdge6 4 i +
           (Real.sin (ε * dot3R k (fccEdge6 5)) / ε) * fccEdge6 5 i))))))
        (𝓝[>] 0) (𝓝 (k i)) := by
      have hlim := ((hterm 0).add ((hterm 1).add ((hterm 2).add ((hterm 3).add
        ((hterm 4).add (hterm 5)))))).const_mul (1 / 4 : ℝ)
      rw [← sum_univ_6 (fun a => dot3R k (fccEdge6 a) * fccEdge6 a i), fcc_metric_sum_eq k i] at hlim
      exact hlim
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    unfold fccSinVec
    rw [sum_univ_6]
    simp only [dot3R_smul_left]
    field_simp [hε.ne']
  have hsin_sq : Tendsto (fun ε : ℝ => (∑ i : Fin 3, (fccSinVec (ε • k) i) ^ 2) / ε ^ 2)
      (𝓝[>] 0) (𝓝 (dot3R k k)) := by
    have hsum := ((hcomp 0).pow 2).add (((hcomp 1).pow 2).add ((hcomp 2).pow 2))
    have hdot : k 0 ^ 2 + (k 1 ^ 2 + k 2 ^ 2) = dot3R k k := by
      unfold dot3R; rw [Fin.sum_univ_three]; ring
    rw [hdot] at hsum
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [Fin.sum_univ_three]
    field_simp [hε.ne']
    try ring
  have hw_div : Tendsto (fun ε : ℝ => fccWilson4 r4 (ε • k) / ε) (𝓝[>] 0) (𝓝 0) := by
    have hcos0 : ∀ a : Fin 6,
        Tendsto (fun ε : ℝ => 1 - Real.cos (ε * dot3R k (fccEdge6 a))) (𝓝[>] 0) (𝓝 0) := by
      intro a
      have hc : Continuous (fun ε : ℝ => 1 - Real.cos (ε * dot3R k (fccEdge6 a))) :=
        continuous_const.sub (Real.continuous_cos.comp (continuous_id.mul continuous_const))
      simpa [zero_mul, Real.cos_zero] using
        (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have hL0 : Tendsto
        (fun ε : ℝ =>
          (1 - Real.cos (ε * dot3R k (fccEdge6 0))) +
          ((1 - Real.cos (ε * dot3R k (fccEdge6 1))) +
          ((1 - Real.cos (ε * dot3R k (fccEdge6 2))) +
          ((1 - Real.cos (ε * dot3R k (fccEdge6 3))) +
          ((1 - Real.cos (ε * dot3R k (fccEdge6 4))) +
           (1 - Real.cos (ε * dot3R k (fccEdge6 5)))))))) (𝓝[>] 0) (𝓝 0) := by
      simpa using (hcos0 0).add ((hcos0 1).add ((hcos0 2).add ((hcos0 3).add ((hcos0 4).add (hcos0 5)))))
    have hLdiv : Tendsto
        (fun ε : ℝ =>
          (1 - Real.cos (ε * dot3R k (fccEdge6 0))) / ε +
          ((1 - Real.cos (ε * dot3R k (fccEdge6 1))) / ε +
          ((1 - Real.cos (ε * dot3R k (fccEdge6 2))) / ε +
          ((1 - Real.cos (ε * dot3R k (fccEdge6 3))) / ε +
          ((1 - Real.cos (ε * dot3R k (fccEdge6 4))) / ε +
           (1 - Real.cos (ε * dot3R k (fccEdge6 5))) / ε))))) (𝓝[>] 0) (𝓝 0) := by
      simpa using (one_sub_cos_slope_tendsto (dot3R k (fccEdge6 0))).add
        ((one_sub_cos_slope_tendsto (dot3R k (fccEdge6 1))).add
        ((one_sub_cos_slope_tendsto (dot3R k (fccEdge6 2))).add
        ((one_sub_cos_slope_tendsto (dot3R k (fccEdge6 3))).add
        ((one_sub_cos_slope_tendsto (dot3R k (fccEdge6 4))).add
         (one_sub_cos_slope_tendsto (dot3R k (fccEdge6 5)))))))
    have hprod := (hL0.const_mul r4).mul hLdiv
    simp only [mul_zero] at hprod
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    unfold fccWilson4
    rw [sum_univ_6]
    simp only [dot3R_smul_left]
    field_simp [hε.ne']
    try ring
  have htot := hsin_sq.add (hw_div.pow 2)
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at htot
  refine htot.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  unfold fccDispSqW4
  simp only [zero_add]
  field_simp [hε.ne']
  try ring

/-- Exact `O(k^4)` cubic Lorentz-violation anisotropy at `m = 0`: the leading quartic coefficient
`(E^2(ε d) - |ε d|^2) / |ε d|^4` converges to `-1 / 3` along `(1, 0, 0)`, `-5 / 12` along
`(1, 1, 0)`, and `-4 / 9` along `(1, 1, 1)` (independent of `r4`, pairwise distinct). -/
theorem fccDispSqW4_quartic_lorentz_violation (r4 : ℝ) :
    Tendsto (fun ε : ℝ => (fccDispSqW4 r4 0 (ε • ![1, 0, 0]) - ε ^ 2) / ε ^ 4)
      (𝓝[>] 0) (𝓝 (-1 / 3 : ℝ)) ∧
    Tendsto (fun ε : ℝ => (fccDispSqW4 r4 0 (ε • ![1, 1, 0]) - 2 * ε ^ 2) / (2 * ε ^ 2) ^ 2)
      (𝓝[>] 0) (𝓝 (-5 / 12 : ℝ)) ∧
    Tendsto (fun ε : ℝ => (fccDispSqW4 r4 0 (ε • ![1, 1, 1]) - 3 * ε ^ 2) / (3 * ε ^ 2) ^ 2)
      (𝓝[>] 0) (𝓝 (-4 / 9 : ℝ)) ∧
    ((-1 / 3 : ℝ) ≠ -5 / 12 ∧ (-1 / 3 : ℝ) ≠ -4 / 9 ∧ (-5 / 12 : ℝ) ≠ -4 / 9) := by
  have hsin1 : Tendsto (fun ε : ℝ => Real.sin ε / ε) (𝓝[>] 0) (𝓝 1) := by
    simpa [mul_one] using sin_slope_tendsto 1
  have hcos1 : Tendsto (fun ε : ℝ => Real.cos ε) (𝓝[>] 0) (𝓝 1) := by
    simpa [Real.cos_zero] using (Real.continuous_cos.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hsin0 : Tendsto (fun ε : ℝ => Real.sin ε) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.sin_zero] using (Real.continuous_sin.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have h1mc_div : Tendsto (fun ε : ℝ => (1 - Real.cos ε) / ε) (𝓝[>] 0) (𝓝 0) := by
    simpa [mul_one] using one_sub_cos_slope_tendsto 1
  have h100 : Tendsto (fun ε : ℝ => (fccDispSqW4 r4 0 (ε • ![1, 0, 0]) - ε ^ 2) / ε ^ 4)
      (𝓝[>] 0) (𝓝 (-1 / 3 : ℝ)) := by
    have hmain : Tendsto (fun ε : ℝ => (Real.sin ε ^ 2 - ε ^ 2) / ε ^ 4)
        (𝓝[>] 0) (𝓝 (-1 / 3 : ℝ)) := by
      simpa [one_mul] using tendsto_sin_sq_sub_div_pow4 1 one_pos
    have hw : Tendsto (fun ε : ℝ => 256 * r4 ^ 2 * ((1 - Real.cos ε) / ε) ^ 4)
        (𝓝[>] 0) (𝓝 0) := by
      simpa using (h1mc_div.pow 4).const_mul (256 * r4 ^ 2)
    have hsum := hmain.add hw
    rw [add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hdisp : fccDispSqW4 r4 0 (ε • ![1, 0, 0]) =
        Real.sin ε ^ 2 + (16 * r4 * (1 - Real.cos ε) ^ 2) ^ 2 := by
      unfold fccDispSqW4 fccWilson4
      rw [Fin.sum_univ_three, fccSinVec_0, fccSinVec_1, fccSinVec_2, fccLap_closed]
      simp [Pi.smul_apply, smul_eq_mul, Real.sin_zero, Real.cos_zero]
      try ring
    rw [hdisp]
    field_simp [hε.ne']
    try ring
  have h110 : Tendsto (fun ε : ℝ => (fccDispSqW4 r4 0 (ε • ![1, 1, 0]) - 2 * ε ^ 2) / (2 * ε ^ 2) ^ 2)
      (𝓝[>] 0) (𝓝 (-5 / 12 : ℝ)) := by
    have h3cos : Tendsto (fun ε : ℝ => 3 + Real.cos ε) (𝓝[>] 0) (𝓝 (3 + 1)) :=
      tendsto_const_nhds.add hcos1
    have ha : Tendsto (fun ε : ℝ =>
        -(1 / 8 : ℝ) * (Real.sin ε / ε) ^ 2 * ((1 - Real.cos ε) / ε ^ 2) * (3 + Real.cos ε))
        (𝓝[>] 0) (𝓝 (-1 / 4 : ℝ)) := by
      have h := ((((hsin1.pow 2).const_mul (-(1 / 8 : ℝ))).mul tendsto_one_sub_cos_div_sq).mul h3cos)
      rw [show -(1 / 8 : ℝ) * 1 ^ 2 * (1 / 2) * (3 + 1) = -1 / 4 by norm_num] at h
      exact h
    have hb : Tendsto (fun ε : ℝ => (1 / 2 : ℝ) * ((Real.sin ε ^ 2 - ε ^ 2) / ε ^ 4))
        (𝓝[>] 0) (𝓝 (-1 / 6 : ℝ)) := by
      have h := (show Tendsto (fun ε : ℝ => (Real.sin ε ^ 2 - ε ^ 2) / ε ^ 4)
        (𝓝[>] 0) (𝓝 (-1 / 3 : ℝ)) by simpa [one_mul] using tendsto_sin_sq_sub_div_pow4 1 one_pos).const_mul (1 / 2 : ℝ)
      rw [show (1 / 2 : ℝ) * (-1 / 3) = -1 / 6 by norm_num] at h
      exact h
    have hc : Tendsto (fun ε : ℝ =>
        4 * r4 ^ 2 * ((1 - Real.cos ε) / ε) ^ 4 * (3 + Real.cos ε) ^ 4) (𝓝[>] 0) (𝓝 0) := by
      have h := ((h1mc_div.pow 4).const_mul (4 * r4 ^ 2)).mul (h3cos.pow 4)
      simpa using h
    have hsum := (ha.add hb).add hc
    rw [show (-1 / 4 : ℝ) + (-1 / 6 : ℝ) + 0 = -5 / 12 by norm_num] at hsum
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hdisp : fccDispSqW4 r4 0 (ε • ![1, 1, 0]) =
        (1 / 2 : ℝ) * Real.sin ε ^ 2 * (1 + Real.cos ε) ^ 2 +
          (r4 * (2 * (1 - Real.cos ε) * (3 + Real.cos ε)) ^ 2) ^ 2 := by
      unfold fccDispSqW4 fccWilson4
      rw [Fin.sum_univ_three, fccSinVec_0, fccSinVec_1, fccSinVec_2, fccLap_closed]
      simp [Pi.smul_apply, smul_eq_mul, Real.sin_zero, Real.cos_zero]
      try ring
    rw [hdisp]
    field_simp [hε.ne']
    try ring
  have h111 : Tendsto (fun ε : ℝ => (fccDispSqW4 r4 0 (ε • ![1, 1, 1]) - 3 * ε ^ 2) / (3 * ε ^ 2) ^ 2)
      (𝓝[>] 0) (𝓝 (-4 / 9 : ℝ)) := by
    have ha : Tendsto (fun ε : ℝ =>
        (4 / 3 : ℝ) * ((Real.sin (2 * ε) ^ 2 - (2 * ε) ^ 2) / (2 * ε) ^ 4))
        (𝓝[>] 0) (𝓝 (-4 / 9 : ℝ)) := by
      have h := (tendsto_sin_sq_sub_div_pow4 2 (by norm_num)).const_mul (4 / 3 : ℝ)
      rw [show (4 / 3 : ℝ) * (-1 / 3) = -4 / 9 by norm_num] at h
      exact h
    have hb : Tendsto (fun ε : ℝ => 144 * r4 ^ 2 * (Real.sin ε / ε) ^ 4 * Real.sin ε ^ 4)
        (𝓝[>] 0) (𝓝 0) := by
      have h := ((hsin1.pow 4).const_mul (144 * r4 ^ 2)).mul (hsin0.pow 4)
      simpa using h
    have hsum := ha.add hb
    rw [add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hdisp : fccDispSqW4 r4 0 (ε • ![1, 1, 1]) =
        (3 / 4 : ℝ) * Real.sin (2 * ε) ^ 2 + (36 * r4 * Real.sin ε ^ 4) ^ 2 := by
      unfold fccDispSqW4 fccWilson4
      rw [Fin.sum_univ_three, fccSinVec_0, fccSinVec_1, fccSinVec_2, fccLap_closed]
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_one, zero_add]
      have hs2 : Real.sin (2 * ε) = 2 * Real.sin ε * Real.cos ε := Real.sin_two_mul ε
      have hc2 : Real.cos ε ^ 2 = 1 - Real.sin ε ^ 2 := by linarith [Real.sin_sq_add_cos_sq ε]
      rw [hs2]
      have hlap : 6 - 2 * (Real.cos ε * Real.cos ε + Real.cos ε * Real.cos ε +
          Real.cos ε * Real.cos ε) = 6 * Real.sin ε ^ 2 := by
        linear_combination -6 * hc2
      rw [hlap]
      ring
    rw [hdisp]
    field_simp [hε.ne']
    try ring
  exact ⟨h100, h110, h111, ⟨by norm_num, by norm_num, by norm_num⟩⟩


/-! ## §5 Exact Rational Cayley Unitary `W_Cayley_W4` -/

/-- Exact rational Cayley unitary `(1 - i H / 2)(1 + i H / 2)^{-1}` of `H_FCC_W4 r4 m k`.
Uses `H^2 = fccDispSqW4 r4 m k • 1` so the matrix inverse reduces to a positive real scalar. -/
noncomputable def W_Cayley_W4 (r4 m : ℝ) (k : Fin 3 → ℝ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (((1 - fccDispSqW4 r4 m k / 4 : ℝ) : ℂ) • 1 - Complex.I • H_FCC_W4 r4 m k) *
    ((((1 + fccDispSqW4 r4 m k / 4 : ℝ) : ℂ)⁻¹) • 1)

private lemma star_ofReal_inv (b : ℝ) : star ((b : ℂ)⁻¹) = (b : ℂ)⁻¹ := by
  rw [← one_div, ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.star_def, Complex.conj_ofReal]

/-- Exact unitarity, Cayley transform equation, and norm preservation of `W_Cayley_W4`
for ALL `r4, m : ℝ` and ALL `k : Fin 3 → ℝ`. -/
theorem W_Cayley_W4_unitary (r4 m : ℝ) (k : Fin 3 → ℝ) :
    (W_Cayley_W4 r4 m k)ᴴ * W_Cayley_W4 r4 m k = 1 ∧
    W_Cayley_W4 r4 m k * (W_Cayley_W4 r4 m k)ᴴ = 1 ∧
    W_Cayley_W4 r4 m k * (1 + (Complex.I / 2 : ℂ) • H_FCC_W4 r4 m k) =
      1 - (Complex.I / 2 : ℂ) • H_FCC_W4 r4 m k ∧
    ∀ ψ : Fin 2 × Fin 2 → ℂ, cNormSq (W_Cayley_W4 r4 m k *ᵥ ψ) = cNormSq ψ := by
  let d : ℝ := fccDispSqW4 r4 m k
  let a : ℝ := 1 - d / 4
  let b : ℝ := 1 + d / 4
  let H := H_FCC_W4 r4 m k
  have hd_nn : 0 ≤ d := fccDispSqW4_nonneg r4 m k
  have hb_pos : 0 < b := by dsimp only [b]; linarith
  have hb_neC : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb_pos.ne'
  have hH_h : Hᴴ = H := H_FCC_W4_hermitian r4 m k
  have hH_sq : H * H = (d : ℂ) • 1 := H_FCC_W4_sq r4 m k
  have hW_eq : W_Cayley_W4 r4 m k = ((b : ℂ)⁻¹) • ((a : ℂ) • 1 - Complex.I • H) := by
    change (((a : ℂ) • 1 - Complex.I • H) * (((b : ℂ)⁻¹) • 1)) = _
    rw [Matrix.mul_smul, Matrix.mul_one]
  have hW_dag : (W_Cayley_W4 r4 m k)ᴴ = ((b : ℂ)⁻¹) • ((a : ℂ) • 1 + Complex.I • H) := by
    rw [hW_eq, Matrix.conjTranspose_smul, star_ofReal_inv, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hH_h,
      Complex.star_def, Complex.conj_ofReal, Complex.conj_I, neg_smul, sub_neg_eq_add]
  have habd : (a : ℂ) * (a : ℂ) + (d : ℂ) = (b : ℂ) * (b : ℂ) := by
    dsimp only [a, b]
    push_cast
    ring
  have hinv_cancel : ((b : ℂ)⁻¹ * (b : ℂ)⁻¹) * ((b : ℂ) * (b : ℂ)) = 1 := by
    field_simp [hb_neC]
  have hIH_IH : (Complex.I • H) * (Complex.I • H) = -((d : ℂ) • 1) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, hH_sq, smul_smul, smul_smul, Complex.I_mul_I]
    simp
  have hIH_I2H : (Complex.I • H) * ((Complex.I / 2 : ℂ) • H) = -(((1 / 2 : ℂ) * (d : ℂ)) • 1) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, hH_sq, smul_smul, smul_smul]
    have hsc : Complex.I * (Complex.I / 2 : ℂ) * (d : ℂ) = -((1 / 2 : ℂ) * (d : ℂ)) := by
      calc Complex.I * (Complex.I / 2 : ℂ) * (d : ℂ)
          = (Complex.I * Complex.I) * ((1 / 2 : ℂ) * (d : ℂ)) := by ring
        _ = -((1 / 2 : ℂ) * (d : ℂ)) := by rw [Complex.I_mul_I]; ring
    rw [hsc, neg_smul]
  have hU_left : (W_Cayley_W4 r4 m k)ᴴ * W_Cayley_W4 r4 m k = 1 := by
    rw [hW_dag, hW_eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hprod : ((a : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) + Complex.I • H) *
        ((a : ℂ) • 1 - Complex.I • H) = ((b : ℂ) * (b : ℂ)) • 1 := by
      rw [add_mul, mul_sub, mul_sub, hIH_IH]
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        Matrix.one_mul, Matrix.mul_one, mul_comm Complex.I (a : ℂ)]
      rw [← habd, add_smul]
      abel
    rw [hprod, smul_smul, hinv_cancel, one_smul]
  have hU_right : W_Cayley_W4 r4 m k * (W_Cayley_W4 r4 m k)ᴴ = 1 := by
    rw [hW_dag, hW_eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hprod : ((a : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) - Complex.I • H) *
        ((a : ℂ) • 1 + Complex.I • H) = ((b : ℂ) * (b : ℂ)) • 1 := by
      rw [sub_mul, mul_add, mul_add, hIH_IH]
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        Matrix.one_mul, Matrix.mul_one, mul_comm Complex.I (a : ℂ)]
      rw [← habd, add_smul]
      abel
    rw [hprod, smul_smul, hinv_cancel, one_smul]
  have hCayley : W_Cayley_W4 r4 m k * (1 + (Complex.I / 2 : ℂ) • H) =
      1 - (Complex.I / 2 : ℂ) • H := by
    rw [hW_eq, Matrix.smul_mul]
    have hc1 : (a : ℂ) + (1 / 2 : ℂ) * (d : ℂ) = (b : ℂ) := by
      dsimp only [a, b]; push_cast; ring
    have hc2 : (b : ℂ) * (Complex.I / 2 : ℂ) = Complex.I - (a : ℂ) * (Complex.I / 2 : ℂ) := by
      dsimp only [a, b]; push_cast; ring
    have hprod : ((a : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) - Complex.I • H) *
        (1 + (Complex.I / 2 : ℂ) • H) = (b : ℂ) • (1 - (Complex.I / 2 : ℂ) • H) := by
      calc ((a : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) - Complex.I • H) *
            (1 + (Complex.I / 2 : ℂ) • H)
          = ((a : ℂ) • 1 + ((a : ℂ) * (Complex.I / 2 : ℂ)) • H) -
            (Complex.I • H + -(((1 / 2 : ℂ) * (d : ℂ)) • 1)) := by
              rw [sub_mul, mul_add, mul_add, hIH_I2H]
              simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
                Matrix.one_mul, Matrix.mul_one]
              rw [mul_comm (Complex.I / 2 : ℂ) (a : ℂ)]
        _ = ((a : ℂ) + (1 / 2 : ℂ) * (d : ℂ)) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) -
            (Complex.I - (a : ℂ) * (Complex.I / 2 : ℂ)) • H := by
              rw [add_smul, sub_smul]
              abel
        _ = (b : ℂ) • 1 - ((b : ℂ) * (Complex.I / 2 : ℂ)) • H := by
              rw [hc1, ← hc2]
        _ = (b : ℂ) • (1 - (Complex.I / 2 : ℂ) • H) := by
              rw [smul_sub, smul_smul]
    rw [hprod, smul_smul, inv_mul_cancel₀ hb_neC, one_smul]
  exact ⟨hU_left, hU_right, hCayley, fun ψ => cNormSq_unitary (W_Cayley_W4 r4 m k) hU_left ψ⟩


/-! ## §6 Exact `1`-Hop `4 x 4` `O_h`-Covariant Projector Walk No-Go Theorem -/

/-- Directional `+` spinor projector `(1 / 2)(I + (1 / √2)(e_a · α))` along `FCC` edge `a`. -/
noncomputable def fccProjPlus (a : Fin 6) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (1 / 2 : ℂ) • (1 + ((1 / Real.sqrt 2 : ℝ) : ℂ) •
    ∑ j : Fin 3, ((fccEdge6 a j : ℝ) : ℂ) • diracAlpha j)

/-- Directional `-` spinor projector `(1 / 2)(I - (1 / √2)(e_a · α))` along `FCC` edge `a`. -/
noncomputable def fccProjMinus (a : Fin 6) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (1 / 2 : ℂ) • (1 - ((1 / Real.sqrt 2 : ℝ) : ℂ) •
    ∑ j : Fin 3, ((fccEdge6 a j : ℝ) : ℂ) • diracAlpha j)

/-- Uniform `1`-hop `4 x 4` `O_h`-covariant projector walk on `FCC`. -/
noncomputable def projWalkFCC (k : Fin 3 → ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (1 / 6 : ℂ) • ∑ a : Fin 6,
    (Complex.exp (Complex.I * (dot3R k (fccEdge6 a) : ℂ)) • fccProjPlus a +
     Complex.exp (-Complex.I * (dot3R k (fccEdge6 a) : ℂ)) • fccProjMinus a)

/-- Arbitrary scalar-weighted `1`-hop `4 x 4` `O_h`-covariant projector walk on `FCC`. -/
noncomputable def projWalkFCC_scaled (c : ℂ) (k : Fin 3 → ℝ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  c • ∑ a : Fin 6,
    (Complex.exp (Complex.I * (dot3R k (fccEdge6 a) : ℂ)) • fccProjPlus a +
     Complex.exp (-Complex.I * (dot3R k (fccEdge6 a) : ℂ)) • fccProjMinus a)

private lemma cexp_I_mul_real (θ : ℝ) :
    Complex.exp (Complex.I * (θ : ℂ)) = (Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ) := by
  rw [mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    mul_comm Complex.I (Real.sin θ : ℂ)]

private lemma cexp_neg_I_mul_real (θ : ℝ) :
    Complex.exp (-Complex.I * (θ : ℂ)) = (Real.cos θ : ℂ) - Complex.I * (Real.sin θ : ℂ) := by
  rw [show -Complex.I * (θ : ℂ) = (((-θ : ℝ) : ℂ) * Complex.I) by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
  ring

private lemma fccEdge6_norm_sq (a : Fin 6) : ∑ j : Fin 3, (fccEdge6 a j) ^ 2 = 2 := by
  fin_cases a <;> simp [fccEdge6, Fin.sum_univ_three] <;> norm_num

lemma fccProj_laws (a : Fin 6) :
    (fccProjPlus a)ᴴ = fccProjPlus a ∧
    (fccProjMinus a)ᴴ = fccProjMinus a ∧
    fccProjPlus a + fccProjMinus a = 1 ∧
    fccProjPlus a * fccProjPlus a = fccProjPlus a ∧
    fccProjMinus a * fccProjMinus a = fccProjMinus a ∧
    fccProjPlus a * fccProjMinus a = 0 := by
  let A := ((1 / Real.sqrt 2 : ℝ) : ℂ) • ∑ j : Fin 3, ((fccEdge6 a j : ℝ) : ℂ) • diracAlpha j
  have hA_h : Aᴴ = A := by
    dsimp only [A]
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
    congr 1
    simpa using clifford4_hermitian (fccEdge6 a) 0
  have hA_sq : A * A = 1 := by
    dsimp only [A]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hsq := clifford4_sq (fccEdge6 a) 0
    simp only [Complex.ofReal_zero, zero_smul, add_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, fccEdge6_norm_sq a] at hsq
    rw [hsq, smul_smul]
    have hs2 : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) * (2 : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
      norm_num
    rw [show ((2 : ℝ) : ℂ) = (2 : ℂ) by norm_num, hs2, one_smul]
  have hP : fccProjPlus a = (1 / 2 : ℂ) • (1 + A) := rfl
  have hM : fccProjMinus a = (1 / 2 : ℂ) • (1 - A) := rfl
  have hhalf : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by norm_num
  have h4 : (1 / 2 : ℂ) * (1 / 2 : ℂ) = (1 / 4 : ℂ) := by norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hP, Matrix.conjTranspose_smul, hhalf, Matrix.conjTranspose_add, Matrix.conjTranspose_one, hA_h]
  · rw [hM, Matrix.conjTranspose_smul, hhalf, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hA_h]
  · rw [hP, hM, ← smul_add]
    have h12 : (1 + A) + (1 - A) = (2 : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := by
      rw [two_smul]; abel
    rw [h12, smul_smul]; norm_num
  · rw [hP, Matrix.smul_mul, Matrix.mul_smul, smul_smul, h4]
    have hmul : (1 + A) * (1 + A) = (2 : ℂ) • (1 + A) := by
      simp only [add_mul, mul_add, Matrix.one_mul, Matrix.mul_one, hA_sq, two_smul]; abel
    rw [hmul, smul_smul]; norm_num
  · rw [hM, Matrix.smul_mul, Matrix.mul_smul, smul_smul, h4]
    have hmul : (1 - A) * (1 - A) = (2 : ℂ) • (1 - A) := by
      simp only [sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, hA_sq, two_smul]; abel
    rw [hmul, smul_smul]; norm_num
  · rw [hP, hM, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hmul : (1 + A) * (1 - A) = 0 := by
      simp only [add_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, hA_sq]; abel
    rw [hmul, smul_zero]

private lemma projWalkFCC_pair_euler (a : Fin 6) (θ : ℝ) :
    Complex.exp (Complex.I * (θ : ℂ)) • fccProjPlus a +
      Complex.exp (-Complex.I * (θ : ℂ)) • fccProjMinus a =
    (Real.cos θ : ℂ) • 1 +
      (Complex.I * (Real.sin θ : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) •
        (∑ j : Fin 3, ((fccEdge6 a j : ℝ) : ℂ) • diracAlpha j) := by
  let S := ∑ j : Fin 3, ((fccEdge6 a j : ℝ) : ℂ) • diracAlpha j
  let s : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
  let cP : ℂ := (Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ)
  let cM : ℂ := (Real.cos θ : ℂ) - Complex.I * (Real.sin θ : ℂ)
  rw [cexp_I_mul_real, cexp_neg_I_mul_real]
  change cP • ((1 / 2 : ℂ) • (1 + s • S)) + cM • ((1 / 2 : ℂ) • (1 - s • S)) =
      (Real.cos θ : ℂ) • 1 + (Complex.I * (Real.sin θ : ℂ) * s) • S
  calc cP • ((1 / 2 : ℂ) • (1 + s • S)) + cM • ((1 / 2 : ℂ) • (1 - s • S))
      = (cP * (1 / 2 : ℂ) + cM * (1 / 2 : ℂ)) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) +
        (cP * ((1 / 2 : ℂ) * s) - cM * ((1 / 2 : ℂ) * s)) • S := by
          simp only [smul_add, smul_sub, smul_smul, add_smul, sub_smul]
          abel
    _ = (Real.cos θ : ℂ) • 1 + (Complex.I * (Real.sin θ : ℂ) * s) • S := by
          congr 1
          · congr 1; dsimp only [cP, cM]; ring
          · congr 1; dsimp only [cP, cM]; ring

private lemma projWalkFCC_at_zero : projWalkFCC 0 = 1 := by
  unfold projWalkFCC
  have hterm : ∀ a : Fin 6,
      Complex.exp (Complex.I * (dot3R 0 (fccEdge6 a) : ℂ)) • fccProjPlus a +
        Complex.exp (-Complex.I * (dot3R 0 (fccEdge6 a) : ℂ)) • fccProjMinus a = 1 := by
    intro a
    have hd : dot3R 0 (fccEdge6 a) = 0 := by simp [dot3R]
    rw [hd, projWalkFCC_pair_euler, Real.cos_zero, Real.sin_zero]
    simp
  rw [sum_univ_6]
  simp only [hterm]
  have h6 : (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) + (1 + (1 + (1 + (1 + 1)))) =
      (6 : ℂ) • 1 := by
    have : (6 : ℂ) = 1 + (1 + (1 + (1 + (1 + 1)))) := by norm_num
    rw [this]; simp only [add_smul, one_smul]
  rw [h6, smul_smul]; norm_num

private lemma projWalkFCC_at_pi_div_two_eq :
    projWalkFCC ![Real.pi / 2, 0, 0] =
      (1 / 3 : ℂ) • 1 + (Complex.I * ((2 / (3 * Real.sqrt 2) : ℝ) : ℂ)) • diracAlpha 0 := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := dot3R_fccEdge6 ![Real.pi / 2, 0, 0]
  have hd0 : dot3R ![Real.pi / 2, 0, 0] (fccEdge6 0) = Real.pi / 2 := by rw [h0]; simp
  have hd1 : dot3R ![Real.pi / 2, 0, 0] (fccEdge6 1) = Real.pi / 2 := by rw [h1]; simp
  have hd2 : dot3R ![Real.pi / 2, 0, 0] (fccEdge6 2) = Real.pi / 2 := by rw [h2]; simp
  have hd3 : dot3R ![Real.pi / 2, 0, 0] (fccEdge6 3) = Real.pi / 2 := by rw [h3]; simp
  have hd4 : dot3R ![Real.pi / 2, 0, 0] (fccEdge6 4) = 0 := by rw [h4]; simp
  have hd5 : dot3R ![Real.pi / 2, 0, 0] (fccEdge6 5) = 0 := by rw [h5]; simp
  unfold projWalkFCC
  rw [sum_univ_6, hd0, hd1, hd2, hd3, hd4, hd5]
  simp only [projWalkFCC_pair_euler]
  simp only [Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_zero,
    Real.sin_zero, Complex.ofReal_zero, Complex.ofReal_one, zero_smul, one_smul, mul_zero,
    zero_mul, mul_one, zero_add, add_zero]
  simp only [Fin.sum_univ_three, fccEdge6, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Complex.ofReal_one,
    Complex.ofReal_zero, Complex.ofReal_neg, one_smul, zero_smul, neg_smul, add_zero, zero_add]
  simp only [smul_add, smul_neg, smul_smul]
  have hs2C : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  have h4c : (1 / 6 : ℂ) * (Complex.I * ((1 / Real.sqrt 2 : ℝ) : ℂ)) +
      (1 / 6 : ℂ) * (Complex.I * ((1 / Real.sqrt 2 : ℝ) : ℂ)) +
      (1 / 6 : ℂ) * (Complex.I * ((1 / Real.sqrt 2 : ℝ) : ℂ)) +
      (1 / 6 : ℂ) * (Complex.I * ((1 / Real.sqrt 2 : ℝ) : ℂ)) =
      Complex.I * ((2 / (3 * Real.sqrt 2) : ℝ) : ℂ) := by
    push_cast
    field_simp [hs2C]
    try ring
  rw [← h4c]
  have h1c' : (1 / 6 : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) + (1 / 6 : ℂ) • 1 =
      (1 / 3 : ℂ) • 1 := by
    rw [← add_smul]; norm_num
  rw [← h1c', add_smul, add_smul, add_smul]
  abel

/-- Exact `1`-hop `4 x 4` `O_h`-covariant projector walk no-go on `FCC`:
at `k = ![π / 2, 0, 0]`, `Wᴴ W = (1 / 3) I_4 ≠ I_4`, and NO scalar normalization `c : ℂ`
makes `projWalkFCC_scaled c` unitary at both `k = 0` and `k = ![π / 2, 0, 0]`. -/
theorem projWalkFCC_one_hop_no_go :
    (projWalkFCC ![Real.pi / 2, 0, 0])ᴴ * projWalkFCC ![Real.pi / 2, 0, 0] = (1 / 3 : ℂ) • 1 ∧
    (projWalkFCC ![Real.pi / 2, 0, 0])ᴴ * projWalkFCC ![Real.pi / 2, 0, 0] ≠ 1 ∧
    ∀ c : ℂ,
      ¬ ((projWalkFCC_scaled c 0)ᴴ * projWalkFCC_scaled c 0 = 1 ∧
         (projWalkFCC_scaled c ![Real.pi / 2, 0, 0])ᴴ *
           projWalkFCC_scaled c ![Real.pi / 2, 0, 0] = 1) := by
  let β : ℝ := 2 / (3 * Real.sqrt 2)
  have hW : projWalkFCC ![Real.pi / 2, 0, 0] =
      (1 / 3 : ℂ) • 1 + (Complex.I * (β : ℂ)) • diracAlpha 0 :=
    projWalkFCC_at_pi_div_two_eq
  have hW_dag : (projWalkFCC ![Real.pi / 2, 0, 0])ᴴ =
      (1 / 3 : ℂ) • 1 - (Complex.I * (β : ℂ)) • diracAlpha 0 := by
    rw [hW, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, diracAlpha_hermitian 0]
    have h13 : star (1 / 3 : ℂ) = (1 / 3 : ℂ) := by norm_num
    have hIb : star (Complex.I * (β : ℂ)) = -(Complex.I * (β : ℂ)) := by
      rw [Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal]; ring
    rw [h13, hIb, neg_smul, sub_eq_add_neg]
  have hWW : (projWalkFCC ![Real.pi / 2, 0, 0])ᴴ * projWalkFCC ![Real.pi / 2, 0, 0] =
      (1 / 3 : ℂ) • 1 := by
    rw [hW_dag, hW]
    have hcoeff : (1 / 3 : ℂ) * (1 / 3 : ℂ) - (Complex.I * (β : ℂ)) * (Complex.I * (β : ℂ)) =
        (1 / 3 : ℂ) := by
      have hβ2 : (β : ℂ) * (β : ℂ) = (2 / 9 : ℂ) := by
        dsimp only [β]
        rw [← Complex.ofReal_mul]
        have hr : (2 / (3 * Real.sqrt 2)) * (2 / (3 * Real.sqrt 2)) = 2 / 9 := by
          have hs2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
          calc (2 / (3 * Real.sqrt 2)) * (2 / (3 * Real.sqrt 2))
              = 4 / (9 * Real.sqrt 2 ^ 2) := by field_simp [hs2]; try ring
            _ = 4 / (9 * 2) := by rw [Real.sq_sqrt (by norm_num)]
            _ = 2 / 9 := by norm_num
        rw [hr]; norm_num
      calc (1 / 3 : ℂ) * (1 / 3 : ℂ) - (Complex.I * (β : ℂ)) * (Complex.I * (β : ℂ))
          = (1 / 9 : ℂ) - (Complex.I * Complex.I) * ((β : ℂ) * (β : ℂ)) := by ring
        _ = (1 / 9 : ℂ) - (-1 : ℂ) * (2 / 9 : ℂ) := by rw [Complex.I_mul_I, hβ2]
        _ = (1 / 3 : ℂ) := by norm_num
    calc ((1 / 3 : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) -
            (Complex.I * (β : ℂ)) • diracAlpha 0) *
          ((1 / 3 : ℂ) • 1 + (Complex.I * (β : ℂ)) • diracAlpha 0)
        = ((1 / 3 : ℂ) * (1 / 3 : ℂ) - (Complex.I * (β : ℂ)) * (Complex.I * (β : ℂ))) • 1 := by
            simp only [sub_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
              Matrix.one_mul, Matrix.mul_one, diracAlpha_sq 0,
              mul_comm (Complex.I * (β : ℂ)) (1 / 3 : ℂ), sub_smul]
            abel
      _ = (1 / 3 : ℂ) • 1 := by rw [hcoeff]
  have hne : (projWalkFCC ![Real.pi / 2, 0, 0])ᴴ * projWalkFCC ![Real.pi / 2, 0, 0] ≠ 1 := by
    rw [hWW]
    intro h
    have h00 := congrFun (congrFun h (0, 0)) (0, 0)
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
    norm_num at h00
  have hscaled : ∀ c : ℂ, ∀ k : Fin 3 → ℝ,
      projWalkFCC_scaled c k = (6 * c) • projWalkFCC k := by
    intro c k
    unfold projWalkFCC_scaled projWalkFCC
    rw [smul_smul]
    congr 1
    ring
  refine ⟨hWW, hne, fun c ⟨h0, hpi⟩ => ?_⟩
  rw [hscaled c 0, projWalkFCC_at_zero, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul] at h0
  have hnorm : star (6 * c) * (6 * c) = 1 := by
    have h00 := congrFun (congrFun h0 (0, 0)) (0, 0)
    simpa [Matrix.smul_apply, Matrix.one_apply_eq] using h00
  rw [hscaled c ![Real.pi / 2, 0, 0], Matrix.conjTranspose_smul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, hnorm, one_smul] at hpi
  exact hne hpi


/-! ## §7 Headline Theorem -/

/-- **Headline Theorem (`FCCDiracWalk3D_QuarticWilson_ExactWEP_DoublerFree_And_OneHopNoGo`,
`shape, not a result`):**
Combines all six pillars of the clean-crystal `3D` `FCC` Dirac walk:
1. `E_{12}` `4 x 4` Dirac Clifford algebra (`diracAlpha`, `diracBeta`, `H_FCC_W4` Hermiticity,
   exact dispersion square `H_FCC_W4^2 = fccDispSqW4 • 1`, and `FCC` reciprocal-lattice
   periodicity `k ↦ k + ![π, π, π]`).
2. Exact rest-limit dispersion and finite-`m` gravitational WEP (`fccEnergyW4 r4 m 0 = m`,
   `deriv_k E = 0`, `deriv_k^2 E = 1 / m`, semi-classical rest-limit acceleration `-gPhi`
   independent of `m > 0` and `r4`), contrasted with exact `O(m)` WEP violation
   `(1 + 4 * r2 * m) / m ≠ 1 / m` for naive `O(k^2)` Wilson (`fccWilson2`).
3. Bare (`r4 = 0, m = 0`) `3` 1D Fermi nodal lines vs global quartic-Wilson (`r4 > 0, m ≥ 0`)
   doubler elimination over every `k ≠ 0` in `|k 0| + |k 1| + |k 2| < 2 π` plus explicit
   gaps on all `3` nodal lines and `X, L, W, K`.
4. Exact `O(k^2)` isotropy (`c_eff = 1`) in every direction `k : Fin 3 → ℝ`, with distinct
   exact `O(k^4)` cubic Lorentz-violation coefficients `-1 / 3` (`100`), `-5 / 12` (`110`),
   and `-4 / 9` (`111`).
5. Exact rational Cayley unitary `W_Cayley_W4` (`Wᴴ W = 1 = W Wᴴ`, exact Cayley equation,
   and exact norm conservation).
6. Exact `1`-hop `4 x 4` `O_h`-covariant projector walk no-go on `FCC`
   (`Wᴴ W = (1 / 3) I_4 ≠ I_4` at `![π / 2, 0, 0]` and impossibility for all scalar weights `c`). -/
theorem FCCDiracWalk3D_QuarticWilson_ExactWEP_DoublerFree_And_OneHopNoGo :
    ((∀ a : Fin 3, (diracAlpha a)ᴴ = diracAlpha a ∧ diracAlpha a * diracAlpha a = 1 ∧
        diracAlpha a * diracBeta + diracBeta * diracAlpha a = 0) ∧
      (∀ a b : Fin 3, diracAlpha a * diracAlpha b + diracAlpha b * diracAlpha a =
        (if a = b then (2 : ℂ) else 0) • 1) ∧
      (diracBetaᴴ = diracBeta ∧ diracBeta * diracBeta = 1) ∧
      (∀ r4 m : ℝ, ∀ k : Fin 3 → ℝ,
        (H_FCC_W4 r4 m k)ᴴ = H_FCC_W4 r4 m k ∧
        H_FCC_W4 r4 m k * H_FCC_W4 r4 m k = ((fccDispSqW4 r4 m k : ℝ) : ℂ) • 1 ∧
        H_FCC_W4 r4 m (k + ![Real.pi, Real.pi, Real.pi]) = H_FCC_W4 r4 m k)) ∧
    ((∀ r4 m : ℝ, 0 ≤ m → fccEnergyW4 r4 m 0 = m) ∧
      (∀ r4 m : ℝ, 0 < m → ∀ i : Fin 3,
        deriv (fun t => fccEnergyW4 r4 m (Function.update 0 i t)) 0 = 0 ∧
        HasDerivAt (fun s => deriv (fun t => fccEnergyW4 r4 m (Function.update 0 i t)) s) (1 / m) 0) ∧
      (∀ (r4 m : ℝ) (Phi : ℝ → ℝ) (x0 gPhi : ℝ),
        0 < m → Phi x0 = 0 → HasDerivAt Phi gPhi x0 → ∀ i : Fin 3,
          HasDerivAt (fun x => fccEnergyW4 r4 (m * Real.sqrt (1 + 2 * Phi x)) 0) (m * gPhi) x0 ∧
          HasDerivAt (fun s => deriv (fun t => fccEnergyW4 r4 (m * Real.sqrt (1 + 2 * Phi x0))
            (Function.update 0 i t)) s) (1 / m) 0 ∧
          -(deriv (fun s => deriv (fun t => fccEnergyW4 r4 (m * Real.sqrt (1 + 2 * Phi x0))
            (Function.update 0 i t)) s) 0) *
            deriv (fun x => fccEnergyW4 r4 (m * Real.sqrt (1 + 2 * Phi x)) 0) x0 = -gPhi) ∧
      (∀ r2 m : ℝ, 0 < r2 → 0 < m → ∀ i : Fin 3,
        HasDerivAt (fun s => deriv (fun t => fccEnergyW2 r2 m (Function.update 0 i t)) s)
          ((1 + 4 * r2 * m) / m) 0 ∧
        fccEnergyW2 r2 m 0 *
          deriv (fun s => deriv (fun t => fccEnergyW2 r2 m (Function.update 0 i t)) s) 0 =
            1 + 4 * r2 * m ∧
        deriv (fun s => deriv (fun t => fccEnergyW2 r2 m (Function.update 0 i t)) s) 0 ≠ 1 / m)) ∧
    ((∀ t : ℝ,
        fccDispSqW4 0 0 ![t, 0, Real.pi] = 0 ∧
        fccDispSqW4 0 0 ![Real.pi, t, 0] = 0 ∧
        fccDispSqW4 0 0 ![0, Real.pi, t] = 0) ∧
      (∀ r4 m : ℝ, 0 < r4 → 0 ≤ m → ∀ k : Fin 3 → ℝ,
        k ≠ 0 → |k 0| + |k 1| + |k 2| < 2 * Real.pi → m < fccEnergyW4 r4 m k) ∧
      (∀ r4 m : ℝ, 0 < r4 → 0 ≤ m →
        (∀ t : ℝ, m < fccEnergyW4 r4 m ![t, 0, Real.pi] ∧
          m < fccEnergyW4 r4 m ![Real.pi, t, 0] ∧
          m < fccEnergyW4 r4 m ![0, Real.pi, t]) ∧
        m < fccEnergyW4 r4 m ![0, 0, Real.pi] ∧
        m < fccEnergyW4 r4 m ![Real.pi / 2, Real.pi / 2, Real.pi / 2] ∧
        m < fccEnergyW4 r4 m ![Real.pi / 2, Real.pi, 0] ∧
        m < fccEnergyW4 r4 m ![3 * Real.pi / 4, 3 * Real.pi / 4, 0] ∧
        fccEnergyW4 r4 m ![Real.pi, Real.pi, Real.pi] = m)) ∧
    ((∀ r4 : ℝ, ∀ k : Fin 3 → ℝ,
        Tendsto (fun ε : ℝ => fccDispSqW4 r4 0 (ε • k) / ε ^ 2) (𝓝[>] 0) (𝓝 (dot3R k k))) ∧
      (∀ r4 : ℝ,
        Tendsto (fun ε : ℝ => (fccDispSqW4 r4 0 (ε • ![1, 0, 0]) - ε ^ 2) / ε ^ 4)
          (𝓝[>] 0) (𝓝 (-1 / 3 : ℝ)) ∧
        Tendsto (fun ε : ℝ => (fccDispSqW4 r4 0 (ε • ![1, 1, 0]) - 2 * ε ^ 2) / (2 * ε ^ 2) ^ 2)
          (𝓝[>] 0) (𝓝 (-5 / 12 : ℝ)) ∧
        Tendsto (fun ε : ℝ => (fccDispSqW4 r4 0 (ε • ![1, 1, 1]) - 3 * ε ^ 2) / (3 * ε ^ 2) ^ 2)
          (𝓝[>] 0) (𝓝 (-4 / 9 : ℝ)) ∧
        ((-1 / 3 : ℝ) ≠ -5 / 12 ∧ (-1 / 3 : ℝ) ≠ -4 / 9 ∧ (-5 / 12 : ℝ) ≠ -4 / 9))) ∧
    (∀ r4 m : ℝ, ∀ k : Fin 3 → ℝ,
      (W_Cayley_W4 r4 m k)ᴴ * W_Cayley_W4 r4 m k = 1 ∧
      W_Cayley_W4 r4 m k * (W_Cayley_W4 r4 m k)ᴴ = 1 ∧
      W_Cayley_W4 r4 m k * (1 + (Complex.I / 2 : ℂ) • H_FCC_W4 r4 m k) =
        1 - (Complex.I / 2 : ℂ) • H_FCC_W4 r4 m k ∧
      ∀ ψ : Fin 2 × Fin 2 → ℂ, cNormSq (W_Cayley_W4 r4 m k *ᵥ ψ) = cNormSq ψ) ∧
    ((projWalkFCC ![Real.pi / 2, 0, 0])ᴴ * projWalkFCC ![Real.pi / 2, 0, 0] = (1 / 3 : ℂ) • 1 ∧
      (projWalkFCC ![Real.pi / 2, 0, 0])ᴴ * projWalkFCC ![Real.pi / 2, 0, 0] ≠ 1 ∧
      ∀ c : ℂ,
        ¬ ((projWalkFCC_scaled c 0)ᴴ * projWalkFCC_scaled c 0 = 1 ∧
           (projWalkFCC_scaled c ![Real.pi / 2, 0, 0])ᴴ *
             projWalkFCC_scaled c ![Real.pi / 2, 0, 0] = 1)) := by
  refine ⟨⟨fun a => ⟨diracAlpha_hermitian a, diracAlpha_sq a, diracAlpha_beta_anticomm a⟩,
      diracAlpha_anticomm, ⟨diracBeta_hermitian, diracBeta_sq⟩,
      fun r4 m k => ⟨H_FCC_W4_hermitian r4 m k, H_FCC_W4_sq r4 m k,
        H_FCC_W4_reciprocal_periodic r4 m k⟩⟩,
    ⟨fccEnergyW4_zero,
      fun r4 m hm i => ⟨fccEnergyW4_first_deriv_at_zero r4 m hm i,
        fccEnergyW4_second_deriv_at_zero r4 m hm i⟩,
      fun r4 m Phi x0 gPhi hm hPhi0 hPhiD i =>
        fccEnergyW4_grav_weq_exact r4 m Phi x0 gPhi hm hPhi0 hPhiD i,
      fun r2 m hr2 hm i =>
        let hv := fccEnergyW2_weq_violation r2 m hr2 hm i
        ⟨fccEnergyW2_second_deriv_at_zero r2 m hm i, hv.1, hv.2.2⟩⟩,
    ⟨fccDispSqW4_nodal_lines_bare, fccEnergyW4_gt_mass_on_firstBZ, fun r4 m hr4 hm =>
      let hg := fccEnergyW4_nodal_lines_and_bz_gapped r4 m hr4 hm
      ⟨fun t => ⟨(hg.1 t).2.1, (hg.1 t).2.2.2.1, (hg.1 t).2.2.2.2.2⟩,
        hg.2.1.2, hg.2.2.1.2, hg.2.2.2.1.2, hg.2.2.2.2.1.2, hg.2.2.2.2.2⟩⟩,
    ⟨fccDispSqW4_isotropic_c_eff_one, fccDispSqW4_quartic_lorentz_violation⟩,
    W_Cayley_W4_unitary,
    projWalkFCC_one_hop_no_go⟩

#print axioms FCCDiracWalk3D_QuarticWilson_ExactWEP_DoublerFree_And_OneHopNoGo

end Reached.FCCDiracWalk3D
