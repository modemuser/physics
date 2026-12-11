import Mathlib
import Physics.Gravity.TwoRulesGiveSchwarzschild
import Mixed.Gravity.EinsteinAtRestFromTheShares
import Mixed.Gravity.EinsteinAtRestWithSource

/-!
# Stress of two bodies at rest in the model's shares

**Records:** CRY-793
**Shows:**
- **Regularity and harmonicity (`isOpen_W2`, `excess_U2`, `lapU_ddU2`, `g4_U2_mul_inv`):**
- `W₂` is open, `U₂` satisfies `Excess` on `W₂` with explicit first and second coordinate derivatives `dU2`, `ddU2` (proved from `hasDerivAt_r3`, not assumed), `ddU2` is symmetric, `ΔU₂ = 0` away from `a, b`, and `g4 U₂ * g4i U₂ = 1` on `W₂`.
- **Time and mixed Einstein components vanish (`einstein4_00_U2`, `einstein4_0i_U2`):**
- `R⁽³⁾ = 0`, `R⁽⁴⁾ = 0`, `G₀₀ = 0`, `G₀ᵢ = Gᵢ₀ = 0`, and `∑ᵢ Gᵢᵢ = 0` on `W₂`.
- **General spatial stress is pure interaction (`einstein4_ij_U2_cross`, `einstein4_U2_M2_zero`):**
**Does not show:**
- Existence of a non-static (time-dependent) two-body solution of Einstein's equations, or equilibrium by adding a physical strut / matter stress tensor matching `Gᵢⱼ / (8π)`.
- Behaviour at the singularities `x = a`, `x = b`, or inside/across the horizon `U₂ ≥ 2`.
- Derivation of `TR.N`, `TR.psi`, or of the harmonic superposition law `U₂ = M₁/|x-a| + M₂/|x-b|`.
- `hM1 : 0 < M1`, `hM2 : 0 < M2`, `hab : a ≠ b`, `hsep : M1 + M2 < r3 (b - a)` (two positive masses at distinct locations, sub-horizon at the midpoint) in the collecting theorem.
**Rests on:** none (mathematics only)
-/

namespace Mixed.Gravity.StressOfTwoBodiesAtRest

open Real Filter Topology Finset
open Physics.Gravity.TwoRulesGiveSchwarzschild
open Mixed.Gravity.EinsteinAtRestFromTheShares
open Mixed.Gravity.EinsteinAtRestWithSource

/-! ## §1. Two-body harmonic excess and its derivatives -/

/-- First partial derivative of `x ↦ M / r3 (x - c)`. -/
noncomputable def du1 (M : ℝ) (c x : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  -(M * (x i - c i)) / r3 (x - c) ^ 3

/-- Second partial derivative of `x ↦ M / r3 (x - c)`. -/
noncomputable def ddu1 (M : ℝ) (c x : Fin 3 → ℝ) (i j : Fin 3) : ℝ :=
  M * (3 * (x i - c i) * (x j - c j) - (if i = j then r3 (x - c) ^ 2 else 0)) /
    r3 (x - c) ^ 5

/-- Two-body harmonic excess `U₂(x) = M₁ / |x - a| + M₂ / |x - b|`. -/
noncomputable def U2 (M1 M2 : ℝ) (a b x : Fin 3 → ℝ) : ℝ :=
  M1 / r3 (x - a) + M2 / r3 (x - b)

/-- First partial derivatives of `U₂`. -/
noncomputable def dU2 (M1 M2 : ℝ) (a b x : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  du1 M1 a x i + du1 M2 b x i

/-- Second partial derivatives of `U₂`. -/
noncomputable def ddU2 (M1 M2 : ℝ) (a b x : Fin 3 → ℝ) (i j : Fin 3) : ℝ :=
  ddu1 M1 a x i j + ddu1 M2 b x i j

/-- Sub-horizon domain away from both point sources: `x ≠ a, x ≠ b, -2 < U₂(x) < 2`. -/
def W2 (M1 M2 : ℝ) (a b : Fin 3 → ℝ) : Set (Fin 3 → ℝ) :=
  {y : Fin 3 → ℝ | y ≠ a ∧ y ≠ b ∧ -2 < U2 M1 M2 a b y ∧ U2 M1 M2 a b y < 2}

/-- Midpoint between `a` and `b`. -/
noncomputable def midpoint3 (a b : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => (a i + b i) / 2

private lemma update3_sub (y c : Fin 3 → ℝ) (k : Fin 3) (s : ℝ) :
    update3 y k s - c = update3 (y - c) k (s - c k) := by
  ext j
  by_cases hj : j = k
  · subst hj; simp [update3]
  · simp [update3, hj]

lemma r3_shift_pos {y c : Fin 3 → ℝ} (hyc : y ≠ c) : 0 < r3 (y - c) :=
  r3_pos (sub_ne_zero.mpr hyc)

lemma continuousAt_U2 {M1 M2 : ℝ} {a b y : Fin 3 → ℝ} (hya : y ≠ a) (hyb : y ≠ b) :
    ContinuousAt (U2 M1 M2 a b) y := by
  have ha : r3 (y - a) ≠ 0 := (r3_shift_pos hya).ne'
  have hb : r3 (y - b) ≠ 0 := (r3_shift_pos hyb).ne'
  have hca : ContinuousAt (fun z : Fin 3 → ℝ => r3 (z - a)) y :=
    (continuous_r3.comp (continuous_id.sub continuous_const)).continuousAt
  have hcb : ContinuousAt (fun z : Fin 3 → ℝ => r3 (z - b)) y :=
    (continuous_r3.comp (continuous_id.sub continuous_const)).continuousAt
  exact (continuousAt_const.div hca ha).add (continuousAt_const.div hcb hb)

lemma isOpen_W2 (M1 M2 : ℝ) (a b : Fin 3 → ℝ) : IsOpen (W2 M1 M2 a b) := by
  rw [isOpen_iff_mem_nhds]
  intro y hy
  rcases hy with ⟨hya, hyb, hlo, hhi⟩
  have h1 : ∀ᶠ z in 𝓝 y, z ≠ a := isOpen_ne.mem_nhds hya
  have h2 : ∀ᶠ z in 𝓝 y, z ≠ b := isOpen_ne.mem_nhds hyb
  have h3 : ∀ᶠ z in 𝓝 y, U2 M1 M2 a b z ∈ Set.Ioo (-2 : ℝ) 2 :=
    (continuousAt_U2 hya hyb).preimage_mem_nhds (isOpen_Ioo.mem_nhds ⟨hlo, hhi⟩)
  filter_upwards [h1, h2, h3] with z hza hzb hzU
  exact ⟨hza, hzb, hzU.1, hzU.2⟩

private lemma hasDerivAt_r3_shift {y c : Fin 3 → ℝ} (hyc : y ≠ c) (k : Fin 3) :
    HasDerivAt (fun s => r3 (update3 y k s - c)) ((y k - c k) / r3 (y - c)) (y k) := by
  have hfun : (fun s => r3 (update3 y k s - c)) = fun s => r3 (update3 (y - c) k (s - c k)) := by
    ext s; rw [update3_sub]
  rw [hfun]
  have h1 := hasDerivAt_r3 (sub_ne_zero.mpr hyc) k
  have h2 : HasDerivAt (fun s : ℝ => s - c k) 1 (y k) := (hasDerivAt_id (y k)).sub_const (c k)
  have hc := h1.comp (y k) h2
  refine hc.congr_deriv ?_
  change ((y - c) k / r3 (y - c)) * 1 = (y k - c k) / r3 (y - c)
  simp [Pi.sub_apply]

private lemma hasDerivAt_u1 {M : ℝ} {c y : Fin 3 → ℝ} (hyc : y ≠ c) (k : Fin 3) :
    HasDerivAt (fun s => M / r3 (update3 y k s - c)) (du1 M c y k) (y k) := by
  have hrpos : 0 < r3 (y - c) := r3_shift_pos hyc
  have hdiv := (hasDerivAt_const (y k) M).fun_div (hasDerivAt_r3_shift hyc k)
    (by simpa [update3_eq_self] using hrpos.ne')
  refine hdiv.congr_deriv ?_
  simp only [update3_eq_self, du1]
  field_simp [hrpos.ne']
  ring

private lemma hasDerivAt_du1 {M : ℝ} {c y : Fin 3 → ℝ} (hyc : y ≠ c) (k l : Fin 3) :
    HasDerivAt (fun s => du1 M c (update3 y k s) l) (ddu1 M c y k l) (y k) := by
  have hrpos : 0 < r3 (y - c) := r3_shift_pos hyc
  have hr3_der : HasDerivAt (fun s => r3 (update3 y k s - c) ^ 3)
      (3 * r3 (y - c) ^ 2 * ((y k - c k) / r3 (y - c))) (y k) := by
    have h := (hasDerivAt_r3_shift hyc k).fun_pow 3
    refine h.congr_deriv ?_
    simp [update3_eq_self]
  have hnum : HasDerivAt (fun s => -(M * (update3 y k s l - c l)))
      (if l = k then -M else 0) (y k) := by
    by_cases hlk : l = k
    · subst hlk
      have h : (fun s => -(M * (update3 y l s l - c l))) = fun s => -(M * (s - c l)) := by
        ext s; simp
      rw [h]
      have hd : HasDerivAt (fun s : ℝ => -(M * (s - c l))) (-M) (y l) := by
        have hlin := ((hasDerivAt_id (y l)).sub_const (c l)).const_mul M |>.neg
        refine hlin.congr_deriv ?_
        ring
      simpa using hd
    · have h : (fun s => -(M * (update3 y k s l - c l))) = fun _ => -(M * (y l - c l)) := by
        ext s; simp [update3_of_ne y hlk]
      rw [h]
      simpa [hlk] using hasDerivAt_const (y k) (-(M * (y l - c l)))
  have hfun : (fun s => du1 M c (update3 y k s) l) =
      fun s => -(M * (update3 y k s l - c l)) / r3 (update3 y k s - c) ^ 3 := rfl
  rw [hfun]
  have hq := hnum.fun_div hr3_der
    (by simpa [update3_eq_self] using (pow_ne_zero 3 hrpos.ne'))
  refine hq.congr_deriv ?_
  unfold ddu1
  by_cases hkl : k = l
  · subst hkl
    simp only [ite_true, update3_eq_self]
    field_simp [hrpos.ne']
    ring
  · have hlk : l ≠ k := Ne.symm hkl
    simp only [hkl, hlk, ite_false, update3_eq_self]
    field_simp [hrpos.ne']
    ring

lemma ddU2_symm (M1 M2 : ℝ) (a b x : Fin 3 → ℝ) (i j : Fin 3) :
    ddU2 M1 M2 a b x i j = ddU2 M1 M2 a b x j i := by
  unfold ddU2 ddu1
  by_cases hij : i = j
  · subst hij; rfl
  · have hji : j ≠ i := Ne.symm hij
    simp only [hij, hji, ite_false]
    ring

lemma excess_U2 (M1 M2 : ℝ) (a b : Fin 3 → ℝ) :
    Excess (U2 M1 M2 a b) (dU2 M1 M2 a b) (ddU2 M1 M2 a b) (W2 M1 M2 a b) where
  isOpen := isOpen_W2 M1 M2 a b
  range := fun _ hy => ⟨hy.2.2.1, hy.2.2.2⟩
  d1 := fun _ hy k => (hasDerivAt_u1 hy.1 k).add (hasDerivAt_u1 hy.2.1 k)
  d2 := fun _ hy k l => (hasDerivAt_du1 hy.1 k l).add (hasDerivAt_du1 hy.2.1 k l)

lemma lap_ddu1 {M : ℝ} {c x : Fin 3 → ℝ} (hxc : x ≠ c) :
    ddu1 M c x 0 0 + ddu1 M c x 1 1 + ddu1 M c x 2 2 = 0 := by
  have hr : r3 (x - c) ≠ 0 := (r3_shift_pos hxc).ne'
  have hsq : (x 0 - c 0) ^ 2 + (x 1 - c 1) ^ 2 + (x 2 - c 2) ^ 2 = r3 (x - c) ^ 2 := by
    simpa [Pi.sub_apply] using (r3_sq (x := x - c)).symm
  unfold ddu1
  simp only [ite_true]
  field_simp [hr]
  linear_combination 3 * M * hsq

/-- `U₂` is harmonic away from `a` and `b`. -/
theorem lapU_ddU2 (M1 M2 : ℝ) (a b : Fin 3 → ℝ) {x : Fin 3 → ℝ} (hxa : x ≠ a) (hxb : x ≠ b) :
    lapU (ddU2 M1 M2 a b) x = 0 := by
  unfold lapU ddU2
  have ha := lap_ddu1 (M := M1) hxa
  have hb := lap_ddu1 (M := M2) hxb
  linarith

lemma g4_U2_mul_inv {M1 M2 : ℝ} {a b : Fin 3 → ℝ} {X : Fin 4 → ℝ}
    (hx : space4 X ∈ W2 M1 M2 a b) :
    g4 (U2 M1 M2 a b) X * g4i (U2 M1 M2 a b) X = 1 :=
  static4_mul_inv (Ex_NF_ne (excess_U2 M1 M2 a b) _ hx)
    (Ex_psiF_ne (excess_U2 M1 M2 a b) _ hx)

/-! ## §2. Vanishing scalar curvatures, `G₀₀`, `G₀ᵢ`, and trace on `W₂` -/

theorem scalarCurv3_U2 {M1 M2 : ℝ} {a b : Fin 3 → ℝ} {x : Fin 3 → ℝ} (hx : x ∈ W2 M1 M2 a b) :
    scalarCurv3 (conf3 (psiF (U2 M1 M2 a b))) (conf3Inv (psiF (U2 M1 M2 a b))) x = 0 := by
  rw [(scalarCurv3_psi (excess_U2 M1 M2 a b) hx (ddU2_symm M1 M2 a b x)).2]
  rw [lapU_ddU2 M1 M2 a b hx.1 hx.2.1]
  simp

theorem scalarCurv4_U2 {M1 M2 : ℝ} {a b : Fin 3 → ℝ} {X : Fin 4 → ℝ}
    (hx : space4 X ∈ W2 M1 M2 a b) :
    scalarCurv4 (g4 (U2 M1 M2 a b)) (g4i (U2 M1 M2 a b)) X = 0 := by
  rw [scalarCurv4_static (excess_U2 M1 M2 a b) hx (ddU2_symm M1 M2 a b (space4 X))]
  rw [lapU_ddU2 M1 M2 a b hx.1 hx.2.1]
  simp

theorem einstein4_00_U2 {M1 M2 : ℝ} {a b : Fin 3 → ℝ} {X : Fin 4 → ℝ}
    (hx : space4 X ∈ W2 M1 M2 a b) :
    einstein4 (g4 (U2 M1 M2 a b)) (g4i (U2 M1 M2 a b)) X 0 0 = 0 := by
  rw [einstein4_00 (excess_U2 M1 M2 a b) hx (ddU2_symm M1 M2 a b (space4 X))]
  rw [scalarCurv3_U2 hx]
  simp

theorem einstein4_0i_U2 {M1 M2 : ℝ} {a b : Fin 3 → ℝ} {X : Fin 4 → ℝ}
    (hx : space4 X ∈ W2 M1 M2 a b) (j : Fin 3) :
    einstein4 (g4 (U2 M1 M2 a b)) (g4i (U2 M1 M2 a b)) X 0 j.succ = 0 ∧
    einstein4 (g4 (U2 M1 M2 a b)) (g4i (U2 M1 M2 a b)) X j.succ 0 = 0 :=
  einstein4_0i (excess_U2 M1 M2 a b) hx (ddU2_symm M1 M2 a b (space4 X)) j

theorem einstein4_trace_U2 {M1 M2 : ℝ} {a b : Fin 3 → ℝ} {X : Fin 4 → ℝ}
    (hx : space4 X ∈ W2 M1 M2 a b) :
    einstein4 (g4 (U2 M1 M2 a b)) (g4i (U2 M1 M2 a b)) X (0 : Fin 3).succ (0 : Fin 3).succ +
      einstein4 (g4 (U2 M1 M2 a b)) (g4i (U2 M1 M2 a b)) X (1 : Fin 3).succ (1 : Fin 3).succ +
      einstein4 (g4 (U2 M1 M2 a b)) (g4i (U2 M1 M2 a b)) X (2 : Fin 3).succ (2 : Fin 3).succ = 0 := by
  rw [einstein4_trace (excess_U2 M1 M2 a b) hx (ddU2_symm M1 M2 a b (space4 X))]
  rw [lapU_ddU2 M1 M2 a b hx.1 hx.2.1]
  simp

/-! ## §3. Single-body cancellation, cross-term formula for `Gᵢⱼ`, and `M₂ = 0` -/

private lemma single_body_stress_zero {M : ℝ} {c y : Fin 3 → ℝ} (hyc : y ≠ c) (i j : Fin 3) :
    (M / r3 (y - c)) * ddu1 M c y i j - 3 * du1 M c y i * du1 M c y j +
      (if i = j then du1 M c y 0 ^ 2 + du1 M c y 1 ^ 2 + du1 M c y 2 ^ 2 else 0) = 0 := by
  have hr : r3 (y - c) ≠ 0 := (r3_shift_pos hyc).ne'
  have hsq : (y 0 - c 0) ^ 2 + (y 1 - c 1) ^ 2 + (y 2 - c 2) ^ 2 = r3 (y - c) ^ 2 := by
    simpa [Pi.sub_apply] using (r3_sq (x := y - c)).symm
  unfold du1 ddu1
  by_cases hij : i = j
  · subst hij
    simp only [ite_true]
    field_simp [hr]
    linear_combination M ^ 2 * hsq
  · simp only [hij, ite_false]
    field_simp [hr]
    ring

/-- Geometric cross-term kernel of `Gᵢⱼ` (independent of `M₁, M₂`). -/
noncomputable def crossKernel (a b x : Fin 3 → ℝ) (i j : Fin 3) : ℝ :=
  let y := x - a
  let z := x - b
  (3 * y i * y j - (if i = j then r3 y ^ 2 else 0)) / (r3 y ^ 5 * r3 z) +
  (3 * z i * z j - (if i = j then r3 z ^ 2 else 0)) / (r3 z ^ 5 * r3 y) -
  3 * (y i * z j + z i * y j) / (r3 y ^ 3 * r3 z ^ 3) +
  2 * (if i = j then y 0 * z 0 + y 1 * z 1 + y 2 * z 2 else 0) / (r3 y ^ 3 * r3 z ^ 3)

/-- At every point `X` with `space4 X ∈ W₂`, the spatial Einstein tensor `Gᵢⱼ` of the two-body
excess is purely bilinear in `M₁ M₂` (the `M₁²` and `M₂²` self-terms cancel identically). -/
theorem einstein4_ij_U2_cross {M1 M2 : ℝ} {a b : Fin 3 → ℝ} {X : Fin 4 → ℝ}
    (hx : space4 X ∈ W2 M1 M2 a b) (i j : Fin 3) :
    einstein4 (g4 (U2 M1 M2 a b)) (g4i (U2 M1 M2 a b)) X i.succ j.succ =
      2 * M1 * M2 * crossKernel a b (space4 X) i j /
        (4 - U2 M1 M2 a b (space4 X) ^ 2) := by
  rw [einstein4_ij (excess_U2 M1 M2 a b) hx (ddU2_symm M1 M2 a b (space4 X)) i j]
  rw [lapU_ddU2 M1 M2 a b hx.1 hx.2.1]
  have h1 := single_body_stress_zero (M := M1) hx.1 i j
  have h2 := single_body_stress_zero (M := M2) hx.2.1 i j
  have hra : r3 (space4 X - a) ≠ 0 := (r3_shift_pos hx.1).ne'
  have hrb : r3 (space4 X - b) ≠ 0 := (r3_shift_pos hx.2.1).ne'
  have hnum :
      U2 M1 M2 a b (space4 X) * (ddU2 M1 M2 a b (space4 X) i j - (if i = j then (0 : ℝ) else 0)) -
        3 * dU2 M1 M2 a b (space4 X) i * dU2 M1 M2 a b (space4 X) j +
        (if i = j then gradSqU (dU2 M1 M2 a b) (space4 X) else 0) =
      M1 * M2 * crossKernel a b (space4 X) i j := by
    simp only [U2, dU2, ddU2, gradSqU]
    by_cases hij : i = j
    · subst hij
      simp only [ite_true, sub_zero] at h1 h2 ⊢
      have hsplit :
          (M1 / r3 (space4 X - a) + M2 / r3 (space4 X - b)) *
              (ddu1 M1 a (space4 X) i i + ddu1 M2 b (space4 X) i i) -
            3 * (du1 M1 a (space4 X) i + du1 M2 b (space4 X) i) *
              (du1 M1 a (space4 X) i + du1 M2 b (space4 X) i) +
            ((du1 M1 a (space4 X) 0 + du1 M2 b (space4 X) 0) ^ 2 +
              (du1 M1 a (space4 X) 1 + du1 M2 b (space4 X) 1) ^ 2 +
              (du1 M1 a (space4 X) 2 + du1 M2 b (space4 X) 2) ^ 2) =
          ((M1 / r3 (space4 X - a)) * ddu1 M1 a (space4 X) i i -
            3 * du1 M1 a (space4 X) i * du1 M1 a (space4 X) i +
            (du1 M1 a (space4 X) 0 ^ 2 + du1 M1 a (space4 X) 1 ^ 2 + du1 M1 a (space4 X) 2 ^ 2)) +
          ((M2 / r3 (space4 X - b)) * ddu1 M2 b (space4 X) i i -
            3 * du1 M2 b (space4 X) i * du1 M2 b (space4 X) i +
            (du1 M2 b (space4 X) 0 ^ 2 + du1 M2 b (space4 X) 1 ^ 2 + du1 M2 b (space4 X) 2 ^ 2)) +
          ((M1 / r3 (space4 X - a)) * ddu1 M2 b (space4 X) i i +
            (M2 / r3 (space4 X - b)) * ddu1 M1 a (space4 X) i i -
            3 * (du1 M1 a (space4 X) i * du1 M2 b (space4 X) i +
              du1 M2 b (space4 X) i * du1 M1 a (space4 X) i) +
            2 * (du1 M1 a (space4 X) 0 * du1 M2 b (space4 X) 0 +
              du1 M1 a (space4 X) 1 * du1 M2 b (space4 X) 1 +
              du1 M1 a (space4 X) 2 * du1 M2 b (space4 X) 2)) := by ring
      rw [hsplit, h1, h2]
      unfold du1 ddu1 crossKernel
      simp only [ite_true, Pi.sub_apply]
      field_simp [hra, hrb]
      ring
    · simp only [hij, ite_false, sub_zero, add_zero] at h1 h2 ⊢
      have hsplit :
          (M1 / r3 (space4 X - a) + M2 / r3 (space4 X - b)) *
              (ddu1 M1 a (space4 X) i j + ddu1 M2 b (space4 X) i j) -
            3 * (du1 M1 a (space4 X) i + du1 M2 b (space4 X) i) *
              (du1 M1 a (space4 X) j + du1 M2 b (space4 X) j) =
          ((M1 / r3 (space4 X - a)) * ddu1 M1 a (space4 X) i j -
            3 * du1 M1 a (space4 X) i * du1 M1 a (space4 X) j) +
          ((M2 / r3 (space4 X - b)) * ddu1 M2 b (space4 X) i j -
            3 * du1 M2 b (space4 X) i * du1 M2 b (space4 X) j) +
          ((M1 / r3 (space4 X - a)) * ddu1 M2 b (space4 X) i j +
            (M2 / r3 (space4 X - b)) * ddu1 M1 a (space4 X) i j -
            3 * (du1 M1 a (space4 X) i * du1 M2 b (space4 X) j +
              du1 M2 b (space4 X) i * du1 M1 a (space4 X) j)) := by ring
      rw [hsplit, h1, h2]
      unfold du1 ddu1 crossKernel
      simp only [hij, ite_false, Pi.sub_apply]
      field_simp [hra, hrb]
      ring
  rw [hnum]
  ring

/-- When `M₂ = 0`, all 16 components of the 4D Einstein tensor vanish everywhere on `W₂`. -/
theorem einstein4_U2_M2_zero {M1 : ℝ} {a b : Fin 3 → ℝ} {X : Fin 4 → ℝ}
    (hx : space4 X ∈ W2 M1 0 a b) (μ ν : Fin 4) :
    einstein4 (g4 (U2 M1 0 a b)) (g4i (U2 M1 0 a b)) X μ ν = 0 := by
  refine Fin.cases ?_ (fun i => ?_) μ <;> refine Fin.cases ?_ (fun j => ?_) ν
  · exact einstein4_00_U2 hx
  · exact (einstein4_0i_U2 hx j).1
  · exact (einstein4_0i_U2 hx i).2
  · rw [einstein4_ij_U2_cross hx i j]; simp

/-- Symmetrically, when `M₁ = 0`, all 16 components vanish everywhere on `W₂`. -/
theorem einstein4_U2_M1_zero {M2 : ℝ} {a b : Fin 3 → ℝ} {X : Fin 4 → ℝ}
    (hx : space4 X ∈ W2 0 M2 a b) (μ ν : Fin 4) :
    einstein4 (g4 (U2 0 M2 a b)) (g4i (U2 0 M2 a b)) X μ ν = 0 := by
  refine Fin.cases ?_ (fun i => ?_) μ <;> refine Fin.cases ?_ (fun j => ?_) ν
  · exact einstein4_00_U2 hx
  · exact (einstein4_0i_U2 hx j).1
  · exact (einstein4_0i_U2 hx i).2
  · rw [einstein4_ij_U2_cross hx i j]; simp

/-! ## §4. Midpoint evaluation, sign, size `O(M₁ M₂ / d⁴)`, and nonzero components -/

private lemma r3_smul_half (v : Fin 3 → ℝ) :
    r3 (fun i => v i / 2) = r3 v / 2 := by
  unfold r3
  have h : (fun i : Fin 3 => v i / 2) 0 ^ 2 + (fun i : Fin 3 => v i / 2) 1 ^ 2 +
      (fun i : Fin 3 => v i / 2) 2 ^ 2 =
      (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) / 4 := by ring
  rw [h, Real.sqrt_div (by positivity)]
  norm_num

private lemma r3_neg_smul_half (v : Fin 3 → ℝ) :
    r3 (fun i => -(v i / 2)) = r3 v / 2 := by
  have h : (fun i : Fin 3 => -(v i / 2)) 0 ^ 2 + (fun i : Fin 3 => -(v i / 2)) 1 ^ 2 +
      (fun i : Fin 3 => -(v i / 2)) 2 ^ 2 =
      (fun i : Fin 3 => v i / 2) 0 ^ 2 + (fun i : Fin 3 => v i / 2) 1 ^ 2 +
      (fun i : Fin 3 => v i / 2) 2 ^ 2 := by ring
  unfold r3
  rw [h]
  exact r3_smul_half v

lemma midpoint3_sub_a (a b : Fin 3 → ℝ) :
    midpoint3 a b - a = fun i => (b i - a i) / 2 := by
  ext i; simp [midpoint3]; ring

lemma midpoint3_sub_b (a b : Fin 3 → ℝ) :
    midpoint3 a b - b = fun i => -((b i - a i) / 2) := by
  ext i; simp [midpoint3]; ring

lemma midpoint3_ne_a {a b : Fin 3 → ℝ} (hab : a ≠ b) : midpoint3 a b ≠ a := by
  intro h
  apply hab
  ext i
  have hi := congr_fun h i
  simp only [midpoint3] at hi
  linarith

lemma midpoint3_ne_b {a b : Fin 3 → ℝ} (hab : a ≠ b) : midpoint3 a b ≠ b := by
  intro h
  apply hab
  ext i
  have hi := congr_fun h i
  simp only [midpoint3] at hi
  linarith

lemma r3_midpoint_a (a b : Fin 3 → ℝ) :
    r3 (midpoint3 a b - a) = r3 (b - a) / 2 := by
  rw [midpoint3_sub_a]
  exact r3_smul_half (b - a)

lemma r3_midpoint_b (a b : Fin 3 → ℝ) :
    r3 (midpoint3 a b - b) = r3 (b - a) / 2 := by
  rw [midpoint3_sub_b]
  exact r3_neg_smul_half (b - a)

lemma U2_midpoint {M1 M2 : ℝ} {a b : Fin 3 → ℝ} (hab : a ≠ b) :
    U2 M1 M2 a b (midpoint3 a b) = 2 * (M1 + M2) / r3 (b - a) := by
  have hd : r3 (b - a) ≠ 0 := (r3_pos (sub_ne_zero.mpr hab.symm)).ne'
  unfold U2
  rw [r3_midpoint_a, r3_midpoint_b]
  field_simp [hd]

lemma midpoint3_mem_W2 {M1 M2 : ℝ} {a b : Fin 3 → ℝ} (hab : a ≠ b)
    (hlo : -(r3 (b - a)) < M1 + M2) (hhi : M1 + M2 < r3 (b - a)) :
    midpoint3 a b ∈ W2 M1 M2 a b := by
  have hdpos : 0 < r3 (b - a) := r3_pos (sub_ne_zero.mpr hab.symm)
  refine ⟨midpoint3_ne_a hab, midpoint3_ne_b hab, ?_, ?_⟩
  · rw [U2_midpoint hab, lt_div_iff₀ hdpos]; linarith
  · rw [U2_midpoint hab, div_lt_iff₀ hdpos]; linarith

/-- Exact spatial Einstein tensor at the midpoint `m = (a + b) / 2`, in terms of the separation
`d = |b - a|`:
`Gᵢⱼ(m) = 32 M₁ M₂ (3 (bᵢ - aᵢ)(bⱼ - aⱼ) - δᵢⱼ d²) / (d⁴ (d² - (M₁ + M₂)²))`. -/
theorem midpoint_einstein4_ij {M1 M2 : ℝ} {a b : Fin 3 → ℝ} (hab : a ≠ b)
    (hlo : -(r3 (b - a)) < M1 + M2) (hhi : M1 + M2 < r3 (b - a))
    {X : Fin 4 → ℝ} (hX : space4 X = midpoint3 a b) (i j : Fin 3) :
    einstein4 (g4 (U2 M1 M2 a b)) (g4i (U2 M1 M2 a b)) X i.succ j.succ =
      32 * M1 * M2 * (3 * (b i - a i) * (b j - a j) - (if i = j then r3 (b - a) ^ 2 else 0)) /
        (r3 (b - a) ^ 4 * (r3 (b - a) ^ 2 - (M1 + M2) ^ 2)) := by
  have hm : space4 X ∈ W2 M1 M2 a b := by rw [hX]; exact midpoint3_mem_W2 hab hlo hhi
  rw [einstein4_ij_U2_cross hm i j, hX, U2_midpoint hab]
  have hdpos : 0 < r3 (b - a) := r3_pos (sub_ne_zero.mpr hab.symm)
  have hd : r3 (b - a) ≠ 0 := hdpos.ne'
  have hdm : r3 (b - a) ^ 2 - (M1 + M2) ^ 2 ≠ 0 := by nlinarith [hlo, hhi]
  have h4eq : 4 - (2 * (M1 + M2) / r3 (b - a)) ^ 2 =
      4 * (r3 (b - a) ^ 2 - (M1 + M2) ^ 2) / r3 (b - a) ^ 2 := by
    field_simp [hd]; ring
  have hsq : (b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2 + (b 2 - a 2) ^ 2 = r3 (b - a) ^ 2 := by
    simpa [Pi.sub_apply] using (r3_sq (x := b - a)).symm
  have hcross : crossKernel a b (midpoint3 a b) i j =
      64 * (3 * (b i - a i) * (b j - a j) - (if i = j then r3 (b - a) ^ 2 else 0)) /
        r3 (b - a) ^ 6 := by
    unfold crossKernel
    dsimp only
    rw [r3_midpoint_a, r3_midpoint_b, midpoint3_sub_a, midpoint3_sub_b]
    by_cases hij : i = j
    · subst hij
      simp only [ite_true]
      field_simp [hd]
      rw [← hsq]
      ring
    · simp only [hij, ite_false]
      field_simp [hd]
      ring
  rw [hcross, h4eq]
  field_simp [hd, hdm]
  ring

/-- Longitudinal stress along the unit separation vector `n = (b - a) / d`:
`∑ i j, n i * n j * Gᵢⱼ(m) = 64 M₁ M₂ / (d² (d² - (M₁ + M₂)²))`. -/
theorem midpoint_longitudinal_stress {M1 M2 : ℝ} {a b : Fin 3 → ℝ} (hab : a ≠ b)
    (hlo : -(r3 (b - a)) < M1 + M2) (hhi : M1 + M2 < r3 (b - a))
    {X : Fin 4 → ℝ} (hX : space4 X = midpoint3 a b) :
    let d := r3 (b - a)
    let n : Fin 3 → ℝ := fun i => (b i - a i) / d
    (∑ i : Fin 3, ∑ j : Fin 3, n i * n j *
        einstein4 (g4 (U2 M1 M2 a b)) (g4i (U2 M1 M2 a b)) X i.succ j.succ) =
      64 * M1 * M2 / (d ^ 2 * (d ^ 2 - (M1 + M2) ^ 2)) := by
  dsimp only
  have hdpos : 0 < r3 (b - a) := r3_pos (sub_ne_zero.mpr hab.symm)
  have hd : r3 (b - a) ≠ 0 := hdpos.ne'
  have hdm : r3 (b - a) ^ 2 - (M1 + M2) ^ 2 ≠ 0 := by nlinarith [hlo, hhi]
  have hsq : (b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2 + (b 2 - a 2) ^ 2 = r3 (b - a) ^ 2 := by
    simpa [Pi.sub_apply] using (r3_sq (x := b - a)).symm
  have hsq4 : r3 (b - a) ^ 4 = ((b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2 + (b 2 - a 2) ^ 2) ^ 2 := by
    rw [hsq]; ring
  simp_rw [midpoint_einstein4_ij hab hlo hhi hX, Fin.sum_univ_three]
  simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false]
  field_simp [hd, hdm]
  rw [hsq4, ← hsq]
  ring

/-- Sign and `O(M₁ M₂ / d⁴)` bounds for the longitudinal stress at the midpoint. -/
theorem midpoint_longitudinal_bounds {M1 M2 : ℝ} (hM1 : 0 < M1) (hM2 : 0 < M2)
    {a b : Fin 3 → ℝ} (hab : a ≠ b) (hsep : M1 + M2 < r3 (b - a))
    {X : Fin 4 → ℝ} (hX : space4 X = midpoint3 a b) :
    let d := r3 (b - a)
    let n : Fin 3 → ℝ := fun i => (b i - a i) / d
    let Gnn := ∑ i : Fin 3, ∑ j : Fin 3, n i * n j *
      einstein4 (g4 (U2 M1 M2 a b)) (g4i (U2 M1 M2 a b)) X i.succ j.succ
    0 < Gnn ∧
    64 * M1 * M2 / d ^ 4 < Gnn ∧
    (M1 + M2 ≤ d / 2 → Gnn ≤ (256 / 3) * M1 * M2 / d ^ 4) := by
  have hdpos : 0 < r3 (b - a) := r3_pos (sub_ne_zero.mpr hab.symm)
  have hlo : -(r3 (b - a)) < M1 + M2 := by linarith
  have hval := midpoint_longitudinal_stress (M1 := M1) (M2 := M2) hab hlo hsep hX
  dsimp only at hval ⊢
  rw [hval]
  have hdm_pos : 0 < r3 (b - a) ^ 2 - (M1 + M2) ^ 2 := by nlinarith
  have hdm_lt : r3 (b - a) ^ 2 - (M1 + M2) ^ 2 < r3 (b - a) ^ 2 := by
    have : 0 < (M1 + M2) ^ 2 := sq_pos_of_pos (by linarith)
    linarith
  refine ⟨by positivity, ?_, ?_⟩
  · have heq : 64 * M1 * M2 / r3 (b - a) ^ 4 =
        64 * M1 * M2 / (r3 (b - a) ^ 2 * r3 (b - a) ^ 2) := by ring
    rw [heq]
    exact div_lt_div_of_pos_left (by positivity) (by positivity)
      (mul_lt_mul_of_pos_left hdm_lt (by positivity))
  · intro hwf
    have hlow : (3 / 4) * r3 (b - a) ^ 2 ≤ r3 (b - a) ^ 2 - (M1 + M2) ^ 2 := by
      have : (M1 + M2) ^ 2 ≤ (r3 (b - a) / 2) ^ 2 :=
        sq_le_sq' (by linarith) hwf
      linarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hpos : 0 < 256 * M1 * M2 * r3 (b - a) ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hlow hpos.le
    linarith

/-- Transverse stress at the midpoint along any unit vector `v ⊥ (b - a)`:
`∑ i j, v i * v j * Gᵢⱼ(m) = -32 M₁ M₂ / (d² (d² - (M₁ + M₂)²)) < 0`. -/
theorem midpoint_transverse_stress {M1 M2 : ℝ} {a b : Fin 3 → ℝ} (hab : a ≠ b)
    (hlo : -(r3 (b - a)) < M1 + M2) (hhi : M1 + M2 < r3 (b - a))
    {X : Fin 4 → ℝ} (hX : space4 X = midpoint3 a b)
    {v : Fin 3 → ℝ} (hv_norm : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1)
    (hv_orth : v 0 * (b 0 - a 0) + v 1 * (b 1 - a 1) + v 2 * (b 2 - a 2) = 0) :
    let d := r3 (b - a)
    (∑ i : Fin 3, ∑ j : Fin 3, v i * v j *
        einstein4 (g4 (U2 M1 M2 a b)) (g4i (U2 M1 M2 a b)) X i.succ j.succ) =
      -32 * M1 * M2 / (d ^ 2 * (d ^ 2 - (M1 + M2) ^ 2)) := by
  dsimp only
  have hdpos : 0 < r3 (b - a) := r3_pos (sub_ne_zero.mpr hab.symm)
  have hd : r3 (b - a) ≠ 0 := hdpos.ne'
  have hdm : r3 (b - a) ^ 2 - (M1 + M2) ^ 2 ≠ 0 := by nlinarith [hlo, hhi]
  have hsum :
      (∑ i : Fin 3, ∑ j : Fin 3, v i * v j *
        (3 * (b i - a i) * (b j - a j) - (if i = j then r3 (b - a) ^ 2 else 0))) =
        -(r3 (b - a) ^ 2) := by
    simp only [Fin.sum_univ_three, Fin.isValue, Fin.reduceEq, ite_true, ite_false]
    have hdot2 : (v 0 * (b 0 - a 0) + v 1 * (b 1 - a 1) + v 2 * (b 2 - a 2)) ^ 2 = 0 := by
      rw [hv_orth]; norm_num
    linear_combination 3 * hdot2 - r3 (b - a) ^ 2 * hv_norm
  simp_rw [midpoint_einstein4_ij hab hlo hhi hX]
  have hfactor :
      (∑ i : Fin 3, ∑ j : Fin 3, v i * v j *
        (32 * M1 * M2 * (3 * (b i - a i) * (b j - a j) - (if i = j then r3 (b - a) ^ 2 else 0)) /
          (r3 (b - a) ^ 4 * (r3 (b - a) ^ 2 - (M1 + M2) ^ 2)))) =
      (32 * M1 * M2 / (r3 (b - a) ^ 4 * (r3 (b - a) ^ 2 - (M1 + M2) ^ 2))) *
        (∑ i : Fin 3, ∑ j : Fin 3, v i * v j *
          (3 * (b i - a i) * (b j - a j) - (if i = j then r3 (b - a) ^ 2 else 0))) := by
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hfactor, hsum]
  field_simp [hd, hdm]

/-- Frobenius norm squared of `Gᵢⱼ(m)` at the midpoint:
`∑ i j, Gᵢⱼ(m)² = 6144 M₁² M₂² / (d⁴ (d² - (M₁ + M₂)²)²)`. -/
theorem midpoint_frobenius_sq {M1 M2 : ℝ} {a b : Fin 3 → ℝ} (hab : a ≠ b)
    (hlo : -(r3 (b - a)) < M1 + M2) (hhi : M1 + M2 < r3 (b - a))
    {X : Fin 4 → ℝ} (hX : space4 X = midpoint3 a b) :
    let d := r3 (b - a)
    (∑ i : Fin 3, ∑ j : Fin 3,
        einstein4 (g4 (U2 M1 M2 a b)) (g4i (U2 M1 M2 a b)) X i.succ j.succ ^ 2) =
      6144 * M1 ^ 2 * M2 ^ 2 / (d ^ 4 * (d ^ 2 - (M1 + M2) ^ 2) ^ 2) := by
  dsimp only
  have hdpos : 0 < r3 (b - a) := r3_pos (sub_ne_zero.mpr hab.symm)
  have hd : r3 (b - a) ≠ 0 := hdpos.ne'
  have hdm : r3 (b - a) ^ 2 - (M1 + M2) ^ 2 ≠ 0 := by nlinarith [hlo, hhi]
  have hsq : (b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2 + (b 2 - a 2) ^ 2 = r3 (b - a) ^ 2 := by
    simpa [Pi.sub_apply] using (r3_sq (x := b - a)).symm
  have hsq4 : r3 (b - a) ^ 4 = ((b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2 + (b 2 - a 2) ^ 2) ^ 2 := by
    rw [hsq]; ring
  simp_rw [midpoint_einstein4_ij hab hlo hhi hX, Fin.sum_univ_three]
  simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false]
  field_simp [hd, hdm]
  rw [hsq4, ← hsq]
  ring

/-- For EVERY orientation `a ≠ b` and nonzero `M₁, M₂`, at least one of the concrete components
`G₀₀(m)`, `G₁₁(m)`, or `G₀₁(m)` is nonzero (hence `∃ i j, Gᵢⱼ(m) ≠ 0`). -/
theorem midpoint_nonzero_component {M1 M2 : ℝ} (hM1 : M1 ≠ 0) (hM2 : M2 ≠ 0)
    {a b : Fin 3 → ℝ} (hab : a ≠ b) (hlo : -(r3 (b - a)) < M1 + M2)
    (hhi : M1 + M2 < r3 (b - a)) {X : Fin 4 → ℝ} (hX : space4 X = midpoint3 a b) :
    einstein4 (g4 (U2 M1 M2 a b)) (g4i (U2 M1 M2 a b)) X (0 : Fin 3).succ (0 : Fin 3).succ ≠ 0 ∨
    einstein4 (g4 (U2 M1 M2 a b)) (g4i (U2 M1 M2 a b)) X (1 : Fin 3).succ (1 : Fin 3).succ ≠ 0 ∨
    einstein4 (g4 (U2 M1 M2 a b)) (g4i (U2 M1 M2 a b)) X (0 : Fin 3).succ (1 : Fin 3).succ ≠ 0 := by
  have hdpos : 0 < r3 (b - a) := r3_pos (sub_ne_zero.mpr hab.symm)
  have hd : r3 (b - a) ≠ 0 := hdpos.ne'
  have hdm : r3 (b - a) ^ 2 - (M1 + M2) ^ 2 ≠ 0 := by nlinarith [hlo, hhi]
  have hden : r3 (b - a) ^ 4 * (r3 (b - a) ^ 2 - (M1 + M2) ^ 2) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 4 hd) hdm
  by_cases h00 : einstein4 (g4 (U2 M1 M2 a b)) (g4i (U2 M1 M2 a b)) X
      (0 : Fin 3).succ (0 : Fin 3).succ = 0
  · by_cases h11 : einstein4 (g4 (U2 M1 M2 a b)) (g4i (U2 M1 M2 a b)) X
        (1 : Fin 3).succ (1 : Fin 3).succ = 0
    · right; right
      rw [midpoint_einstein4_ij hab hlo hhi hX 0 0, div_eq_zero_iff] at h00
      rw [midpoint_einstein4_ij hab hlo hhi hX 1 1, div_eq_zero_iff] at h11
      have h00' : 3 * (b 0 - a 0) * (b 0 - a 0) - r3 (b - a) ^ 2 = 0 := by
        rcases h00 with h00 | h00
        · simp only [ite_true] at h00
          have hm0 : 32 * M1 * M2 ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hM1) hM2
          rcases mul_eq_zero.1 h00 with hbad | hok
          · exact absurd hbad hm0
          · exact hok
        · exact absurd h00 hden
      have h11' : 3 * (b 1 - a 1) * (b 1 - a 1) - r3 (b - a) ^ 2 = 0 := by
        rcases h11 with h11 | h11
        · simp only [ite_true] at h11
          have hm0 : 32 * M1 * M2 ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hM1) hM2
          rcases mul_eq_zero.1 h11 with hbad | hok
          · exact absurd hbad hm0
          · exact hok
        · exact absurd h11 hden
      have hba0 : b 0 - a 0 ≠ 0 := by
        intro hz
        rw [hz] at h00'
        have : r3 (b - a) ^ 2 = 0 := by linarith
        exact hd (sq_eq_zero_iff.1 this)
      have hba1 : b 1 - a 1 ≠ 0 := by
        intro hz
        rw [hz] at h11'
        have : r3 (b - a) ^ 2 = 0 := by linarith
        exact hd (sq_eq_zero_iff.1 this)
      rw [midpoint_einstein4_ij hab hlo hhi hX 0 1]
      simp only [Fin.reduceEq, ite_false, sub_zero]
      exact div_ne_zero (by simp [hM1, hM2, hba0, hba1]) hden
    · right; left; exact h11
  · left; exact h00

/-- Specific components when `a` and `b` are aligned along coordinate axis `k : Fin 3`
(`∀ l ≠ k, a l = b l`): the longitudinal component `Gₖₖ(m)` is strictly positive, the transverse
diagonal components `Gₗₗ(m)` (`l ≠ k`) are strictly negative, and all off-diagonal components
vanish. -/
theorem midpoint_axis_aligned {M1 M2 : ℝ} (hM1 : 0 < M1) (hM2 : 0 < M2)
    {a b : Fin 3 → ℝ} (hab : a ≠ b) (hsep : M1 + M2 < r3 (b - a))
    {X : Fin 4 → ℝ} (hX : space4 X = midpoint3 a b)
    (k : Fin 3) (halign : ∀ l : Fin 3, l ≠ k → a l = b l) :
    let d := r3 (b - a)
    einstein4 (g4 (U2 M1 M2 a b)) (g4i (U2 M1 M2 a b)) X k.succ k.succ =
      64 * M1 * M2 / (d ^ 2 * (d ^ 2 - (M1 + M2) ^ 2)) ∧
    0 < einstein4 (g4 (U2 M1 M2 a b)) (g4i (U2 M1 M2 a b)) X k.succ k.succ ∧
    (∀ l : Fin 3, l ≠ k →
      einstein4 (g4 (U2 M1 M2 a b)) (g4i (U2 M1 M2 a b)) X l.succ l.succ =
        -32 * M1 * M2 / (d ^ 2 * (d ^ 2 - (M1 + M2) ^ 2)) ∧
      einstein4 (g4 (U2 M1 M2 a b)) (g4i (U2 M1 M2 a b)) X l.succ l.succ < 0) ∧
    (∀ i j : Fin 3, i ≠ j →
      einstein4 (g4 (U2 M1 M2 a b)) (g4i (U2 M1 M2 a b)) X i.succ j.succ = 0) := by
  dsimp only
  have hdpos : 0 < r3 (b - a) := r3_pos (sub_ne_zero.mpr hab.symm)
  have hd : r3 (b - a) ≠ 0 := hdpos.ne'
  have hlo : -(r3 (b - a)) < M1 + M2 := by linarith
  have hdm : 0 < r3 (b - a) ^ 2 - (M1 + M2) ^ 2 := by nlinarith
  have hsq : (b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2 + (b 2 - a 2) ^ 2 = r3 (b - a) ^ 2 := by
    simpa [Pi.sub_apply] using (r3_sq (x := b - a)).symm
  have hk_sq : (b k - a k) ^ 2 = r3 (b - a) ^ 2 := by
    fin_cases k
    · have h1 : b 1 - a 1 = 0 := by linarith [halign 1 (by decide)]
      have h2 : b 2 - a 2 = 0 := by linarith [halign 2 (by decide)]
      change (b 0 - a 0) ^ 2 = r3 (b - a) ^ 2
      rw [← hsq, h1, h2]; ring
    · have h0 : b 0 - a 0 = 0 := by linarith [halign 0 (by decide)]
      have h2 : b 2 - a 2 = 0 := by linarith [halign 2 (by decide)]
      change (b 1 - a 1) ^ 2 = r3 (b - a) ^ 2
      rw [← hsq, h0, h2]; ring
    · have h0 : b 0 - a 0 = 0 := by linarith [halign 0 (by decide)]
      have h1 : b 1 - a 1 = 0 := by linarith [halign 1 (by decide)]
      change (b 2 - a 2) ^ 2 = r3 (b - a) ^ 2
      rw [← hsq, h0, h1]; ring
  have hkk : einstein4 (g4 (U2 M1 M2 a b)) (g4i (U2 M1 M2 a b)) X k.succ k.succ =
      64 * M1 * M2 / (r3 (b - a) ^ 2 * (r3 (b - a) ^ 2 - (M1 + M2) ^ 2)) := by
    rw [midpoint_einstein4_ij hab hlo hsep hX k k]
    simp only [ite_true]
    have hmul : 3 * (b k - a k) * (b k - a k) = 3 * r3 (b - a) ^ 2 := by
      rw [show 3 * (b k - a k) * (b k - a k) = 3 * (b k - a k) ^ 2 by ring, hk_sq]
    rw [hmul]
    field_simp [hd, hdm.ne']
    ring
  refine ⟨hkk, by rw [hkk]; positivity, ?_, ?_⟩
  · intro l hlk
    have hl0 : b l - a l = 0 := by linarith [halign l hlk]
    have hll : einstein4 (g4 (U2 M1 M2 a b)) (g4i (U2 M1 M2 a b)) X l.succ l.succ =
        -32 * M1 * M2 / (r3 (b - a) ^ 2 * (r3 (b - a) ^ 2 - (M1 + M2) ^ 2)) := by
      rw [midpoint_einstein4_ij hab hlo hsep hX l l]
      simp only [ite_true, hl0, mul_zero, zero_sub]
      field_simp [hd, hdm.ne']
    refine ⟨hll, ?_⟩
    rw [hll]
    have hpos : 0 < 32 * M1 * M2 / (r3 (b - a) ^ 2 * (r3 (b - a) ^ 2 - (M1 + M2) ^ 2)) := by
      positivity
    linarith [show -32 * M1 * M2 / (r3 (b - a) ^ 2 * (r3 (b - a) ^ 2 - (M1 + M2) ^ 2)) =
        -(32 * M1 * M2 / (r3 (b - a) ^ 2 * (r3 (b - a) ^ 2 - (M1 + M2) ^ 2))) by ring]
  · intro i j hij
    rw [midpoint_einstein4_ij hab hlo hsep hX i j]
    simp only [hij, ite_false, sub_zero]
    by_cases hik : i = k
    · subst hik
      have hjk : j ≠ i := hij.symm
      have hj0 : b j - a j = 0 := by linarith [halign j hjk]
      simp [hj0]
    · have hi0 : b i - a i = 0 := by linarith [halign i hik]
      simp [hi0]

/-! ## §5. Collecting theorem -/

/-- **Collecting theorem.** Two masses `M₁, M₂ > 0` at rest at distinct positions `a ≠ b` with
harmonic excess `U₂(x) = M₁/|x - a| + M₂/|x - b|` in the tower's shares (`TR.N`, `TR.psi`) are
NOT a vacuum Einstein solution (`Gᵢⱼ ≠ 0`), even though `ΔU₂ = 0` and `G₀₀ = G₀ᵢ = 0`.
At the midpoint `m = (a + b) / 2` (separation `d = |b - a| > M₁ + M₂`), the spatial stress tensor
is computed explicitly, has longitudinal positive pressure and transverse negative tension of exact
order `M₁ M₂ / d⁴`, has at least one strictly nonzero component (and `Gₖₖ > 0` for axis-aligned
bodies), and all 16 components vanish everywhere on `W₂` when `M₂ = 0`. -/
theorem two_bodies_at_rest_are_not_a_solution {M1 M2 : ℝ} (hM1 : 0 < M1) (hM2 : 0 < M2)
    {a b : Fin 3 → ℝ} (hab : a ≠ b) (hsep : M1 + M2 < r3 (b - a))
    {X : Fin 4 → ℝ} (hX : space4 X = midpoint3 a b) :
    let d := r3 (b - a)
    let n : Fin 3 → ℝ := fun i => (b i - a i) / d
    let Gnn := ∑ i : Fin 3, ∑ j : Fin 3, n i * n j *
      einstein4 (g4 (U2 M1 M2 a b)) (g4i (U2 M1 M2 a b)) X i.succ j.succ
    -- 1. Harmonicity, Excess, and invertibility on W₂
    (Excess (U2 M1 M2 a b) (dU2 M1 M2 a b) (ddU2 M1 M2 a b) (W2 M1 M2 a b) ∧
      (∀ y, y ≠ a → y ≠ b → lapU (ddU2 M1 M2 a b) y = 0) ∧
      space4 X ∈ W2 M1 M2 a b ∧
      g4 (U2 M1 M2 a b) X * g4i (U2 M1 M2 a b) X = 1) ∧
    -- 2. Vanishing G₀₀ and G₀ᵢ at the midpoint
    (einstein4 (g4 (U2 M1 M2 a b)) (g4i (U2 M1 M2 a b)) X 0 0 = 0 ∧
      (∀ j : Fin 3, einstein4 (g4 (U2 M1 M2 a b)) (g4i (U2 M1 M2 a b)) X 0 j.succ = 0 ∧
        einstein4 (g4 (U2 M1 M2 a b)) (g4i (U2 M1 M2 a b)) X j.succ 0 = 0)) ∧
    -- 3. Exact spatial stress at the midpoint
    (∀ i j : Fin 3, einstein4 (g4 (U2 M1 M2 a b)) (g4i (U2 M1 M2 a b)) X i.succ j.succ =
      32 * M1 * M2 * (3 * (b i - a i) * (b j - a j) - (if i = j then d ^ 2 else 0)) /
        (d ^ 4 * (d ^ 2 - (M1 + M2) ^ 2))) ∧
    -- 4. Nonzero stress, longitudinal sign, and order M₁ M₂ / d⁴ bounds
    ((∃ i j : Fin 3, einstein4 (g4 (U2 M1 M2 a b)) (g4i (U2 M1 M2 a b)) X i.succ j.succ ≠ 0) ∧
      Gnn = 64 * M1 * M2 / (d ^ 2 * (d ^ 2 - (M1 + M2) ^ 2)) ∧
      0 < Gnn ∧
      64 * M1 * M2 / d ^ 4 < Gnn ∧
      (M1 + M2 ≤ d / 2 → Gnn ≤ (256 / 3) * M1 * M2 / d ^ 4)) ∧
    -- 5. Specific nonzero component for axis-aligned bodies
    (∀ k : Fin 3, (∀ l : Fin 3, l ≠ k → a l = b l) →
      einstein4 (g4 (U2 M1 M2 a b)) (g4i (U2 M1 M2 a b)) X k.succ k.succ =
        64 * M1 * M2 / (d ^ 2 * (d ^ 2 - (M1 + M2) ^ 2)) ∧
      0 < einstein4 (g4 (U2 M1 M2 a b)) (g4i (U2 M1 M2 a b)) X k.succ k.succ ∧
      (∀ l : Fin 3, l ≠ k →
        einstein4 (g4 (U2 M1 M2 a b)) (g4i (U2 M1 M2 a b)) X l.succ l.succ =
          -32 * M1 * M2 / (d ^ 2 * (d ^ 2 - (M1 + M2) ^ 2)) ∧
        einstein4 (g4 (U2 M1 M2 a b)) (g4i (U2 M1 M2 a b)) X l.succ l.succ < 0)) ∧
    -- 6. Vanishes everywhere on W₂ when M₂ = 0
    (∀ Y : Fin 4 → ℝ, space4 Y ∈ W2 M1 0 a b → ∀ μ ν : Fin 4,
      einstein4 (g4 (U2 M1 0 a b)) (g4i (U2 M1 0 a b)) Y μ ν = 0) := by
  have hlo : -(r3 (b - a)) < M1 + M2 := by
    have hdpos : 0 < r3 (b - a) := r3_pos (sub_ne_zero.mpr hab.symm)
    linarith
  have hm : space4 X ∈ W2 M1 M2 a b := by
    rw [hX]; exact midpoint3_mem_W2 hab hlo hsep
  refine ⟨⟨excess_U2 M1 M2 a b, fun y hya hyb => lapU_ddU2 M1 M2 a b hya hyb,
      hm, g4_U2_mul_inv hm⟩,
    ⟨einstein4_00_U2 hm, fun j => einstein4_0i_U2 hm j⟩,
    fun i j => midpoint_einstein4_ij hab hlo hsep hX i j,
    ⟨?_, ?_⟩,
    ?_,
    fun Y hY μ ν => einstein4_U2_M2_zero hY μ ν⟩
  · rcases midpoint_nonzero_component hM1.ne' hM2.ne' hab hlo hsep hX with h | h | h
    · exact ⟨0, 0, h⟩
    · exact ⟨1, 1, h⟩
    · exact ⟨0, 1, h⟩
  · have hls := midpoint_longitudinal_stress (M1 := M1) (M2 := M2) hab hlo hsep hX
    have hlb := midpoint_longitudinal_bounds hM1 hM2 hab hsep hX
    exact ⟨hls, hlb.1, hlb.2.1, hlb.2.2⟩
  · intro k halign
    have haa := midpoint_axis_aligned hM1 hM2 hab hsep hX k halign
    exact ⟨haa.1, haa.2.1, haa.2.2.1⟩

end Mixed.Gravity.StressOfTwoBodiesAtRest

#print axioms Mixed.Gravity.StressOfTwoBodiesAtRest.two_bodies_at_rest_are_not_a_solution
