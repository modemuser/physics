/-
Run 959 — motion, ray layer.

A body whose gates run at the local clock and ruler rates follows the rays of
  H(x, p) = A(x) · E(|p| / B(x)),   A = √(1 − 2αU), B = √(1 + 2βU), U = M/r,
with E the body's dispersion. α = β = 1 is the full model; (α, β) = (1, 0) is
"clock only", (0, 1) "ruler only".

Coordinates: the orbit plane, x = (X, Y), p = (P, Q). The unperturbed ray
(M = 0) runs along Y at impact parameter X = b with momentum p = (0, k).

What "first order in M" means here (what is dropped):
* H is replaced by H₀ + M·H₁ with H₁ = ∂H/∂M at M = 0 (computed below from H
  itself); all O(M²) terms of H are dropped.
* The impulse of the first-order force −M ∂H₁/∂X is integrated along the
  unperturbed straight ray x(t) = (b, v t) (Born / impulse approximation);
  the ray's own bending feeds back only at O(M²), and is dropped.
* The angle is Δθ = −Δp_X / |p| (small-angle form, error O(Δθ³)).
* Speeds are coordinate speeds at infinity, where A = B = 1.

Labels: Hamiltonian rays and the GR deflection 4M/b are textbook; the local
clock and ruler rates as the coupling and mass as a flip rate are ours.
-/
import Mathlib

/-!
# Newton: falling alike, at the level of rays (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** STA-035, STA-041
**Shows:**
- Formalises top-down statements including rad_zero_left, H_free, free_no_force, free_velocity, H_hasDerivAt_M, H1_eq.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

open Real MeasureTheory Filter Topology

namespace TopDown.Statics.Light.LightBending

/-! ## The Hamiltonian -/

/-- Euclidean length of a plane vector. -/
noncomputable def rad (X Y : ℝ) : ℝ := √(X ^ 2 + Y ^ 2)

/-- Clock rate A = √(1 − 2αM/r). -/
noncomputable def clock (α M X Y : ℝ) : ℝ := √(1 - 2 * α * M / rad X Y)

/-- Ruler rate B = √(1 + 2βM/r). -/
noncomputable def ruler (β M X Y : ℝ) : ℝ := √(1 + 2 * β * M / rad X Y)

/-- The ray Hamiltonian H = A(x) · E(|p| / B(x)). -/
noncomputable def H (α β : ℝ) (E : ℝ → ℝ) (M X Y P Q : ℝ) : ℝ :=
  clock α M X Y * E (rad P Q / ruler β M X Y)

/-- Phase speed E/k. -/
noncomputable def vPhase (E : ℝ → ℝ) (k : ℝ) : ℝ := E k / k

/-- Group speed E′(k). -/
noncomputable def vGroup (E : ℝ → ℝ) (k : ℝ) : ℝ := deriv E k

lemma rad_zero_left {k : ℝ} (hk : 0 < k) : rad 0 k = k := by
  simp [rad, Real.sqrt_sq hk.le]

/-! ## The free ray (M = 0): straight line at the group speed -/

lemma H_free (α β : ℝ) (E : ℝ → ℝ) (X Y P Q : ℝ) :
    H α β E 0 X Y P Q = E (rad P Q) := by
  simp [H, clock, ruler]

/-- At M = 0 the Hamiltonian does not depend on x: no force, p stays (0, k). -/
theorem free_no_force (α β : ℝ) (E : ℝ → ℝ) (Y P Q X : ℝ) :
    HasDerivAt (fun X => H α β E 0 X Y P Q) 0 X ∧
      HasDerivAt (fun Y => H α β E 0 X Y P Q) 0 Y := by
  simp only [H_free]
  exact ⟨hasDerivAt_const _ _, hasDerivAt_const _ _⟩

/-- Hamilton's dx/dt = ∂H/∂p at M = 0, p = (0, k): velocity (0, v), v = E′(k). -/
theorem free_velocity (α β : ℝ) {E : ℝ → ℝ} {k v : ℝ} (hk : 0 < k)
    (hE : HasDerivAt E v k) (X Y : ℝ) :
    HasDerivAt (fun P => H α β E 0 X Y P k) 0 0 ∧
      HasDerivAt (fun Q => H α β E 0 X Y 0 Q) v k := by
  simp only [H_free]
  constructor
  · have hs : HasDerivAt (fun P : ℝ => P ^ 2 + k ^ 2) (2 * 0) 0 := by
      simpa using (hasDerivAt_pow 2 (0 : ℝ)).add_const (k ^ 2)
    have hpos : (0 : ℝ) ^ 2 + k ^ 2 ≠ 0 := by positivity
    have hr := hs.sqrt hpos
    have hrk : √((0 : ℝ) ^ 2 + k ^ 2) = k := by simp [Real.sqrt_sq hk.le]
    have hE' : HasDerivAt E v (√((0 : ℝ) ^ 2 + k ^ 2)) := by rwa [hrk]
    have := hE'.comp 0 hr
    convert this using 1
    · funext P; simp [rad, Function.comp]
    · simp
  · have heq : (fun Q => E (rad 0 Q)) =ᶠ[𝓝 k] E := by
      filter_upwards [lt_mem_nhds hk] with Q hQ
      rw [rad_zero_left hQ]
    exact hE.congr_of_eventuallyEq heq

/-! ## First-order Hamiltonian H₁ = ∂H/∂M at M = 0 -/

/-- H₁(x, p) = ∂H/∂M at M = 0. -/
noncomputable def H1 (α β : ℝ) (E : ℝ → ℝ) (X Y P Q : ℝ) : ℝ :=
  deriv (fun M => H α β E M X Y P Q) 0

/-- H = E(k) − M (αE(k) + βkE′(k)) / r + O(M²). -/
theorem H_hasDerivAt_M (α β : ℝ) {E : ℝ → ℝ} {X Y P Q v : ℝ}
    (hr : 0 < rad X Y) (hE : HasDerivAt E v (rad P Q)) :
    HasDerivAt (fun M => H α β E M X Y P Q)
      (-(α * E (rad P Q) + β * rad P Q * v) / rad X Y) 0 := by
  set r := rad X Y
  set k := rad P Q
  have hA0 : HasDerivAt (fun M : ℝ => 1 - 2 * α * M / r) (-(2 * α / r)) 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).const_mul (2 * α / r)).const_sub 1
    convert this using 1
    · funext M; simp [id]; ring
    · simp
  have hA := hA0.sqrt (by simp)
  have hB0 : HasDerivAt (fun M : ℝ => 1 + 2 * β * M / r) (2 * β / r) 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).const_mul (2 * β / r)).const_add 1
    convert this using 1
    · funext M; simp [id]; ring
    · simp
  have hB := hB0.sqrt (by simp)
  have hK := (hasDerivAt_const (0 : ℝ) k).div hB (by simp)
  have hk1 : k / √(1 + 2 * β * 0 / r) = k := by simp
  have hE' : HasDerivAt E v (k / √(1 + 2 * β * 0 / r)) := by rwa [hk1]
  have hEK := hE'.comp 0 hK
  have hprod := hA.mul hEK
  have hval : (fun M => H α β E M X Y P Q) =
      (fun M => √(1 - 2 * α * M / r) * (E ∘ fun M => k / √(1 + 2 * β * M / r)) M) := by
    funext M; simp [H, clock, ruler, r, k]
  rw [hval]
  convert hprod using 1
  simp
  field_simp
  ring

lemma H1_eq (α β : ℝ) {E : ℝ → ℝ} {X Y P Q v : ℝ}
    (hr : 0 < rad X Y) (hE : HasDerivAt E v (rad P Q)) :
    H1 α β E X Y P Q = -(α * E (rad P Q) + β * rad P Q * v) / rad X Y :=
  (H_hasDerivAt_M α β hr hE).deriv

/-! ## The kernel integral ∫ b / (b² + v²t²)^{3/2} dt = 2/(b v) -/

/-- s(t) = b² + (v t)². -/
noncomputable def S (b v t : ℝ) : ℝ := b ^ 2 + (v * t) ^ 2

lemma S_pos {b : ℝ} (hb : 0 < b) (v t : ℝ) : 0 < S b v t := by
  unfold S; positivity

/-- Antiderivative t / (b² √s). -/
noncomputable def prim (b v t : ℝ) : ℝ := t / (b ^ 2 * √(S b v t))

lemma prim_hasDerivAt {b : ℝ} (hb : 0 < b) (v t : ℝ) :
    HasDerivAt (prim b v) ((S b v t * √(S b v t))⁻¹) t := by
  have hs : HasDerivAt (S b v) (2 * (v * t) * v) t := by
    have h2 := ((hasDerivAt_pow 2 t).const_mul (v ^ 2)).const_add (b ^ 2)
    have hf : S b v = fun t => b ^ 2 + v ^ 2 * t ^ 2 := by
      funext t; unfold S; ring
    rw [hf]
    convert h2 using 1
    push_cast; ring
  have hsq := hs.sqrt (S_pos hb v t).ne'
  have hden := hsq.const_mul (b ^ 2)
  have hq := (hasDerivAt_id t).div hden (by
    have := Real.sqrt_pos.2 (S_pos hb v t); positivity)
  convert hq using 1
  · funext y; rfl
  have hS := S_pos hb v t
  have hsqrt := Real.sqrt_pos.2 hS
  have hsq2 : √(S b v t) ^ 2 = S b v t := Real.sq_sqrt hS.le
  simp only [id]
  field_simp
  rw [hsq2]
  unfold S
  ring

lemma prim_eq_top {b v t : ℝ} (hv : 0 < v) (ht : 0 < t) :
    prim b v t = (b ^ 2 * √(b ^ 2 * (t⁻¹) ^ 2 + v ^ 2))⁻¹ := by
  have hS : S b v t = t ^ 2 * (b ^ 2 * (t⁻¹) ^ 2 + v ^ 2) := by
    have : t ≠ 0 := ht.ne'
    unfold S; field_simp
  unfold prim
  rw [hS, Real.sqrt_mul (by positivity), Real.sqrt_sq ht.le]
  field_simp

lemma prim_eq_bot {b v t : ℝ} (hv : 0 < v) (ht : t < 0) :
    prim b v t = -(b ^ 2 * √(b ^ 2 * (t⁻¹) ^ 2 + v ^ 2))⁻¹ := by
  have hS : S b v t = (-t) ^ 2 * (b ^ 2 * (t⁻¹) ^ 2 + v ^ 2) := by
    have : t ≠ 0 := ht.ne
    unfold S; field_simp
  unfold prim
  rw [hS, Real.sqrt_mul (by positivity), Real.sqrt_sq (by linarith)]
  have : t ≠ 0 := ht.ne
  field_simp

lemma tendsto_aux {b v : ℝ} (hb : 0 < b) (hv : 0 < v) {l : Filter ℝ}
    (hl : Tendsto (fun t : ℝ => t⁻¹) l (𝓝 0)) :
    Tendsto (fun t : ℝ => (b ^ 2 * √(b ^ 2 * (t⁻¹) ^ 2 + v ^ 2))⁻¹) l
      (𝓝 (b ^ 2 * v)⁻¹) := by
  have h1 : Tendsto (fun t : ℝ => b ^ 2 * (t⁻¹) ^ 2 + v ^ 2) l (𝓝 (b ^ 2 * 0 ^ 2 + v ^ 2)) :=
    ((hl.pow 2).const_mul _).add_const _
  have h2 := (h1.sqrt).const_mul (b ^ 2)
  have hv2 : √(b ^ 2 * 0 ^ 2 + v ^ 2) = v := by simp [Real.sqrt_sq hv.le]
  rw [hv2] at h2
  exact h2.inv₀ (by positivity)

lemma prim_tendsto_top {b v : ℝ} (hb : 0 < b) (hv : 0 < v) :
    Tendsto (prim b v) atTop (𝓝 (b ^ 2 * v)⁻¹) := by
  refine (tendsto_aux hb hv tendsto_inv_atTop_zero).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  exact (prim_eq_top hv ht).symm

lemma prim_tendsto_bot {b v : ℝ} (hb : 0 < b) (hv : 0 < v) :
    Tendsto (prim b v) atBot (𝓝 (-(b ^ 2 * v)⁻¹)) := by
  refine (tendsto_aux hb hv tendsto_inv_atBot_zero).neg.congr' ?_
  filter_upwards [eventually_lt_atBot 0] with t ht
  exact (prim_eq_bot hv ht).symm

lemma kernel_integrable {b v : ℝ} (hb : 0 < b) (hv : 0 < v) :
    Integrable (fun t => (S b v t * √(S b v t))⁻¹) := by
  set m0 := min (b ^ 2) (v ^ 2)
  have hm0 : 0 < m0 := lt_min (by positivity) (by positivity)
  refine (integrable_inv_one_add_sq.const_mul (m0 * b)⁻¹).mono' ?_ ?_
  · have hc : Continuous (fun t => S b v t * √(S b v t)) := by
      unfold S; fun_prop
    exact (hc.inv₀ (fun t => (mul_pos (S_pos hb v t)
      (Real.sqrt_pos.2 (S_pos hb v t))).ne')).aestronglyMeasurable
  · refine Eventually.of_forall (fun t => ?_)
    have hS := S_pos hb v t
    have hsq := Real.sqrt_pos.2 hS
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hlow : m0 * (1 + t ^ 2) ≤ S b v t := by
      unfold S
      have h1 : m0 ≤ b ^ 2 := min_le_left _ _
      have h2 : m0 ≤ v ^ 2 := min_le_right _ _
      nlinarith [sq_nonneg t]
    have hb' : b ≤ √(S b v t) :=
      calc b = √(b ^ 2) := (Real.sqrt_sq hb.le).symm
        _ ≤ √(S b v t) := Real.sqrt_le_sqrt (by unfold S; nlinarith [sq_nonneg (v * t)])
    rw [← mul_inv]
    apply inv_anti₀ (by positivity)
    calc m0 * b * (1 + t ^ 2) = m0 * (1 + t ^ 2) * b := by ring
      _ ≤ S b v t * √(S b v t) := mul_le_mul hlow hb' hb.le hS.le

/-- ∫ dt / (b² + v²t²)^{3/2} = 2 / (b² v). -/
theorem kernel_integral {b v : ℝ} (hb : 0 < b) (hv : 0 < v) :
    ∫ t, (S b v t * √(S b v t))⁻¹ = 2 / (b ^ 2 * v) := by
  rw [integral_of_hasDerivAt_of_tendsto (fun t => prim_hasDerivAt hb v t)
    (kernel_integrable hb hv) (prim_tendsto_bot hb hv) (prim_tendsto_top hb hv)]
  field_simp
  ring

/-! ## Bending to first order in M -/

/-- First-order transverse force on the unperturbed ray at time t:
−∂H₁/∂X at x = (b, v t), p = (0, k), with v = E′(k). (The full first-order
force is M times this.) -/
noncomputable def force1 (α β : ℝ) (E : ℝ → ℝ) (k b t : ℝ) : ℝ :=
  -deriv (fun X => H1 α β E X (vGroup E k * t) 0 k) b

/-- First-order deflection toward the mass: Δθ = −(M ∫ force1 dt) / |p|. -/
noncomputable def deflection1 (α β : ℝ) (E : ℝ → ℝ) (k b M : ℝ) : ℝ :=
  -(M / k) * ∫ t, force1 α β E k b t

lemma force1_eq (α β : ℝ) {E : ℝ → ℝ} {k b v : ℝ} (hk : 0 < k) (hb : 0 < b)
    (hE : HasDerivAt E v k) (t : ℝ) :
    force1 α β E k b t =
      -(α * E k + β * k * v) * b * (S b v t * √(S b v t))⁻¹ := by
  have hv : vGroup E k = v := hE.deriv
  unfold force1
  rw [hv]
  set c := α * E k + β * k * v
  set Y := v * t
  have hE0 : HasDerivAt E v (rad 0 k) := by rwa [rad_zero_left hk]
  -- near X = b, H₁ = −c / √(X² + Y²)
  have heq : (fun X => H1 α β E X Y 0 k) =ᶠ[𝓝 b] (fun X => -c / √(X ^ 2 + Y ^ 2)) := by
    filter_upwards [lt_mem_nhds hb] with X hX
    have hr : 0 < rad X Y := Real.sqrt_pos.2 (by positivity)
    rw [H1_eq α β hr hE0, rad_zero_left hk]
    rfl
  rw [heq.deriv_eq]
  have hs : HasDerivAt (fun X : ℝ => X ^ 2 + Y ^ 2) (2 * b) b := by
    simpa using (hasDerivAt_pow 2 b).add_const (Y ^ 2)
  have hpos : 0 < b ^ 2 + Y ^ 2 := by positivity
  have hsq := hs.sqrt hpos.ne'
  have hd : HasDerivAt (fun X => -c / √(X ^ 2 + Y ^ 2)) _ b :=
    (hasDerivAt_const b (-c)).div hsq (Real.sqrt_pos.2 hpos).ne'
  rw [hd.deriv]
  have hSY : S b v t = b ^ 2 + Y ^ 2 := rfl
  rw [hSY]
  have hq := Real.sqrt_pos.2 hpos
  have hq2 : √(b ^ 2 + Y ^ 2) ^ 2 = b ^ 2 + Y ^ 2 := Real.sq_sqrt hpos.le
  field_simp
  rw [hq2]
  ring

/-- **Theorem 1 (general weights).** To first order in M, along the
unperturbed ray at impact parameter b,
  Δθ = (2M/b) · (α · v_phase / v_group + β). -/
theorem bending_weighted (α β : ℝ) {E : ℝ → ℝ} {k b v M : ℝ} (hk : 0 < k) (hb : 0 < b)
    (hv : 0 < v) (hE : HasDerivAt E v k) :
    deflection1 α β E k b M =
      (2 * M / b) * (α * vPhase E k / vGroup E k + β) := by
  have hvg : vGroup E k = v := hE.deriv
  unfold deflection1
  simp_rw [force1_eq α β hk hb hE]
  rw [integral_const_mul, kernel_integral hb hv, hvg]
  unfold vPhase
  field_simp

/-- **Theorem 1.** Clock and ruler together: Δθ = (2M/b)(1 + v_phase/v_group). -/
theorem bending (E : ℝ → ℝ) {k b v M : ℝ} (hk : 0 < k) (hb : 0 < b)
    (hv : 0 < v) (hE : HasDerivAt E v k) :
    deflection1 1 1 E k b M = (2 * M / b) * (1 + vPhase E k / vGroup E k) := by
  rw [bending_weighted 1 1 hk hb hv hE]
  ring

/-! ## Theorem 2: the relativistic dispersion gives GR's curve -/

/-- E = √(m² + k²). -/
noncomputable def Erel (m : ℝ) (k : ℝ) : ℝ := √(m ^ 2 + k ^ 2)

lemma Erel_hasDerivAt (m : ℝ) {k : ℝ} (hk : 0 < k) :
    HasDerivAt (Erel m) (k / √(m ^ 2 + k ^ 2)) k := by
  have hs : HasDerivAt (fun k : ℝ => m ^ 2 + k ^ 2) (2 * k) k := by
    simpa using (hasDerivAt_pow 2 k).const_add (m ^ 2)
  have hpos : 0 < m ^ 2 + k ^ 2 := by positivity
  have := hs.sqrt hpos.ne'
  convert this using 1
  · funext y; rfl
  · field_simp

lemma Erel_vGroup_pos (m : ℝ) {k : ℝ} (hk : 0 < k) : 0 < k / √(m ^ 2 + k ^ 2) :=
  div_pos hk (Real.sqrt_pos.2 (by positivity))

/-- v_phase · v_group = 1 for E = √(m² + k²). -/
theorem Erel_phase_group (m : ℝ) {k : ℝ} (hk : 0 < k) :
    vPhase (Erel m) k * vGroup (Erel m) k = 1 := by
  unfold vPhase vGroup
  rw [(Erel_hasDerivAt m hk).deriv]
  unfold Erel
  have hpos : 0 < m ^ 2 + k ^ 2 := by positivity
  have hq := Real.sqrt_pos.2 hpos
  field_simp

/-- **Theorem 2.** For E = √(m² + k²): Δθ = (2M/b)(1 + 1/v²), v the group speed. -/
theorem bending_relativistic (m : ℝ) {k b M : ℝ} (hk : 0 < k) (hb : 0 < b) :
    deflection1 1 1 (Erel m) k b M =
      (2 * M / b) * (1 + 1 / vGroup (Erel m) k ^ 2) := by
  have hE := Erel_hasDerivAt m hk
  rw [bending (Erel m) hk hb (Erel_vGroup_pos m hk) hE]
  have hpg := Erel_phase_group m hk
  have hvg : vGroup (Erel m) k ≠ 0 := by
    rw [show vGroup (Erel m) k = _ from hE.deriv]; exact (Erel_vGroup_pos m hk).ne'
  congr 2
  field_simp
  linarith [hpg]

/-- **Theorem 2, light.** m = 0: Δθ = 4M/b. -/
theorem bending_light {k b M : ℝ} (hk : 0 < k) (hb : 0 < b) :
    deflection1 1 1 (Erel 0) k b M = 4 * M / b := by
  rw [bending_relativistic 0 hk hb]
  have hvg : vGroup (Erel 0) k = 1 := by
    rw [show vGroup (Erel 0) k = _ from (Erel_hasDerivAt 0 hk).deriv]
    simp [Real.sqrt_sq hk.le, hk.ne']
  rw [hvg]
  ring

/-! ## Theorem 3: clock and ruler split -/

/-- **Theorem 3, clock alone.** Δθ = (2M/b) · v_phase / v_group. -/
theorem bending_clock_only (E : ℝ → ℝ) {k b v M : ℝ} (hk : 0 < k) (hb : 0 < b)
    (hv : 0 < v) (hE : HasDerivAt E v k) :
    deflection1 1 0 E k b M = (2 * M / b) * (vPhase E k / vGroup E k) := by
  rw [bending_weighted 1 0 hk hb hv hE]; ring

/-- **Theorem 3, ruler alone.** Δθ = 2M/b, for every dispersion. -/
theorem bending_ruler_only (E : ℝ → ℝ) {k b v M : ℝ} (hk : 0 < k) (hb : 0 < b)
    (hv : 0 < v) (hE : HasDerivAt E v k) :
    deflection1 0 1 E k b M = 2 * M / b := by
  rw [bending_weighted 0 1 hk hb hv hE]; ring

/-- The two parts add up to the full first-order bending. -/
theorem bending_split (E : ℝ → ℝ) {k b v M : ℝ} (hk : 0 < k) (hb : 0 < b)
    (hv : 0 < v) (hE : HasDerivAt E v k) :
    deflection1 1 1 E k b M = deflection1 1 0 E k b M + deflection1 0 1 E k b M := by
  rw [bending_weighted 1 1 hk hb hv hE, bending_weighted 1 0 hk hb hv hE,
    bending_weighted 0 1 hk hb hv hE]; ring

lemma Erel_zero_speeds {k : ℝ} (hk : 0 < k) :
    vPhase (Erel 0) k = 1 ∧ vGroup (Erel 0) k = 1 := by
  refine ⟨?_, ?_⟩
  · simp [vPhase, Erel, Real.sqrt_sq hk.le, hk.ne']
  · rw [show vGroup (Erel 0) k = _ from (Erel_hasDerivAt 0 hk).deriv]
    simp [Real.sqrt_sq hk.le, hk.ne']

/-- **Theorem 3, light.** At m = 0 the clock and the ruler each give 2M/b. -/
theorem bending_split_light {k b M : ℝ} (hk : 0 < k) (hb : 0 < b) :
    deflection1 1 0 (Erel 0) k b M = 2 * M / b ∧
      deflection1 0 1 (Erel 0) k b M = 2 * M / b := by
  have hE := Erel_hasDerivAt 0 hk
  have hv := Erel_vGroup_pos 0 hk
  obtain ⟨hph, hg⟩ := Erel_zero_speeds hk
  refine ⟨?_, bending_ruler_only _ hk hb hv hE⟩
  rw [bending_clock_only _ hk hb hv hE, hph, hg]; ring

/-! ## Theorem 4: falling from rest (radial line)

Motion along a radial line: r is the distance to the mass, p the signed radial
momentum, and H = A(r) E(p / B(r)) (E(|p|) = E(p) for an even dispersion).
Hamilton: ṙ = ∂H/∂p, ṗ = −∂H/∂r. The results below are exact in M; first order
in M is read off at the end. -/

/-- Radial clock √(1 − 2M/r). -/
noncomputable def Arad (M r : ℝ) : ℝ := √(1 - 2 * M / r)

/-- Radial ruler √(1 + 2M/r). -/
noncomputable def Brad (M r : ℝ) : ℝ := √(1 + 2 * M / r)

/-- Radial Hamiltonian. -/
noncomputable def Hrad (E : ℝ → ℝ) (M r p : ℝ) : ℝ := Arad M r * E (p / Brad M r)

lemma Arad_hasDerivAt {M r : ℝ} (hM : 0 < M) (hr : 2 * M < r) :
    HasDerivAt (Arad M) (M / (r ^ 2 * Arad M r)) r := by
  have hr0 : 0 < r := by linarith
  have hin : HasDerivAt (fun r : ℝ => 1 - 2 * M / r) (2 * M / r ^ 2) r := by
    have := ((hasDerivAt_inv hr0.ne').const_mul (2 * M)).const_sub 1
    convert this using 1
    · funext r; simp [div_eq_mul_inv]
    · field_simp
  have hpos : 0 < 1 - 2 * M / r := by
    rw [sub_pos, div_lt_one hr0]; exact hr
  have hq := Real.sqrt_pos.2 hpos
  unfold Arad
  convert hin.sqrt hpos.ne' using 1
  field_simp

lemma Brad_pos {M r : ℝ} (hM : 0 ≤ M) (hr : 0 < r) : 0 < Brad M r :=
  Real.sqrt_pos.2 (by positivity)

lemma Brad_sq {M r : ℝ} (hM : 0 ≤ M) (hr : 0 < r) : Brad M r ^ 2 = 1 + 2 * M / r :=
  Real.sq_sqrt (by positivity)

lemma Brad_hasDerivAt {M r : ℝ} (hM : 0 ≤ M) (hr : 0 < r) :
    HasDerivAt (Brad M) (-(M / (r ^ 2 * Brad M r))) r := by
  have hin : HasDerivAt (fun r : ℝ => 1 + 2 * M / r) (-(2 * M / r ^ 2)) r := by
    have := ((hasDerivAt_inv hr.ne').const_mul (2 * M)).const_add 1
    convert this using 1
    · funext r; simp [div_eq_mul_inv]
    · field_simp
  have hpos : 0 < 1 + 2 * M / r := by positivity
  have hq := Real.sqrt_pos.2 hpos
  unfold Brad
  convert hin.sqrt hpos.ne' using 1
  field_simp

/-- ∂H/∂p everywhere. -/
lemma Hrad_dp {E : ℝ → ℝ} (hE : Differentiable ℝ E) (M r p : ℝ) :
    HasDerivAt (fun p => Hrad E M r p)
      (Arad M r * (deriv E (p / Brad M r) * (1 / Brad M r))) p := by
  have h1 : HasDerivAt (fun p : ℝ => p / Brad M r) (1 / Brad M r) p :=
    (hasDerivAt_id p).div_const _
  exact ((hE _).hasDerivAt.comp p h1).const_mul (Arad M r)

/-- ∂H/∂r at rest (p = 0): only the clock acts, A′(r) E(0). -/
lemma Hrad_dr_rest (E : ℝ → ℝ) {M r : ℝ} (hM : 0 < M) (hr : 2 * M < r) :
    HasDerivAt (fun r => Hrad E M r 0) (M / (r ^ 2 * Arad M r) * E 0) r := by
  have : (fun r => Hrad E M r 0) = fun r => Arad M r * E 0 := by
    funext r; simp [Hrad]
  rw [this]
  exact (Arad_hasDerivAt hM hr).mul_const _

/-- **Theorem 4 (any dispersion).** A Hamiltonian ray released at rest
(p(0) = 0) at r₀ = x(0) > 2M, for a dispersion with E′(0) = 0 and E″(0) = e₂:
  force   ṗ(0) = −M E(0) / (r₀² A(r₀)),
  speed   ẋ(0) = 0,
  accel.  ẍ(0) = −M · E(0) e₂ / (r₀² (1 + 2M/r₀)).
Exact in M. The inertia is 1/e₂; equivalence holds iff E(0)·E″(0) = 1. -/
theorem fall (E : ℝ → ℝ) {M e2 : ℝ} {x p : ℝ → ℝ} (hM : 0 < M) (hr : 2 * M < x 0)
    (hE : Differentiable ℝ E) (hE0 : deriv E 0 = 0) (hE2 : HasDerivAt (deriv E) e2 0)
    (hx : ∀ᶠ t in 𝓝 0, HasDerivAt x (deriv (fun q => Hrad E M (x t) q) (p t)) t)
    (hp : HasDerivAt p (-deriv (fun r => Hrad E M r (p 0)) (x 0)) 0)
    (hp0 : p 0 = 0) :
    deriv p 0 = -(M * E 0) / (x 0 ^ 2 * Arad M (x 0)) ∧
      deriv x 0 = 0 ∧
      deriv (deriv x) 0 = -(M * E 0 * e2) / (x 0 ^ 2 * (1 + 2 * M / x 0)) := by
  have hr0 : 0 < (x 0) := by linarith
  have hBpos := Brad_pos hM.le hr0
  have hApos : 0 < Arad M (x 0) := Real.sqrt_pos.2 (by rw [sub_pos, div_lt_one hr0]; exact hr)
  -- the force
  have hF : deriv (fun r => Hrad E M r (p 0)) (x 0) = M / ((x 0) ^ 2 * Arad M (x 0)) * E 0 := by
    rw [hp0]; exact (Hrad_dr_rest E hM hr).deriv
  have hpd : HasDerivAt p (-(M / ((x 0) ^ 2 * Arad M (x 0)) * E 0)) 0 := by rw [← hF]; exact hp
  -- the velocity field along the ray
  have hxv : deriv x =ᶠ[𝓝 0] fun t =>
      Arad M (x t) * (deriv E (p t / Brad M (x t)) * (1 / Brad M (x t))) := by
    filter_upwards [hx] with t ht
    rw [ht.deriv, (Hrad_dp hE M (x t) (p t)).deriv]
  have hx0' : HasDerivAt x 0 0 := by
    have := hx.self_of_nhds
    rw [(Hrad_dp hE M (x 0) (p 0)).deriv, hp0, zero_div, hE0] at this
    simpa using this
  refine ⟨hpd.deriv.trans (by field_simp), hx0'.deriv, ?_⟩
  -- differentiate the velocity field at t = 0
  have hA : HasDerivAt (fun t => Arad M (x t)) (M / ((x 0) ^ 2 * Arad M (x 0)) * 0) 0 :=
    (Arad_hasDerivAt hM hr).comp 0 hx0'
  have hB : HasDerivAt (fun t => Brad M (x t)) (-(M / ((x 0) ^ 2 * Brad M (x 0))) * 0) 0 :=
    (Brad_hasDerivAt hM.le hr0).comp 0 hx0'
  have hu : HasDerivAt (fun t => p t / Brad M (x t))
      ((-(M / ((x 0) ^ 2 * Arad M (x 0)) * E 0) * Brad M (x 0) -
        p 0 * (-(M / ((x 0) ^ 2 * Brad M (x 0))) * 0)) / Brad M (x 0) ^ 2) 0 :=
    hpd.div hB hBpos.ne'
  have hu0 : p 0 / Brad M (x 0) = 0 := by rw [hp0, zero_div]
  have hE2' : HasDerivAt (deriv E) e2 (p 0 / Brad M (x 0)) := by rw [hu0]; exact hE2
  have hEu := hE2'.comp 0 hu
  have hiB : HasDerivAt (fun t => 1 / Brad M (x t))
      ((0 * Brad M (x 0) - 1 * (-(M / ((x 0) ^ 2 * Brad M (x 0))) * 0)) / Brad M (x 0) ^ 2) 0 :=
    (hasDerivAt_const 0 (1 : ℝ)).div hB hBpos.ne'
  have hall : HasDerivAt (fun t =>
      Arad M (x t) * (deriv E (p t / Brad M (x t)) * (1 / Brad M (x t)))) _ 0 :=
    hA.mul (hEu.mul hiB)
  rw [hxv.deriv_eq, hall.deriv]
  simp only [Function.comp_def, hp0, zero_div, hE0]
  rw [← Brad_sq hM.le hr0]
  field_simp
  ring

/-- E = √(m² + k²) has a derivative everywhere when m ≠ 0. -/
lemma Erel_hasDerivAt' {m : ℝ} (hm : m ≠ 0) (k : ℝ) :
    HasDerivAt (Erel m) (k / √(m ^ 2 + k ^ 2)) k := by
  have hs : HasDerivAt (fun k : ℝ => m ^ 2 + k ^ 2) (2 * k) k := by
    simpa using (hasDerivAt_pow 2 k).const_add (m ^ 2)
  have hpos : 0 < m ^ 2 + k ^ 2 := by positivity
  have := hs.sqrt hpos.ne'
  convert this using 1
  · funext y; rfl
  · field_simp

lemma Erel_deriv {m : ℝ} (hm : m ≠ 0) :
    deriv (Erel m) = fun k => k / √(m ^ 2 + k ^ 2) :=
  funext fun k => (Erel_hasDerivAt' hm k).deriv

/-- **Theorem 4, relativistic.** E = √(m² + k²), m > 0: the force at rest is
−mM/(r² A), and the acceleration −M/(r²(1 + 2M/r)) does not depend on m. -/
theorem fall_relativistic {m M : ℝ} {x p : ℝ → ℝ} (hm : 0 < m) (hM : 0 < M)
    (hr : 2 * M < x 0)
    (hx : ∀ᶠ t in 𝓝 0, HasDerivAt x (deriv (fun q => Hrad (Erel m) M (x t) q) (p t)) t)
    (hp : HasDerivAt p (-deriv (fun r => Hrad (Erel m) M r (p 0)) (x 0)) 0)
    (hp0 : p 0 = 0) :
    deriv p 0 = -(m * M) / (x 0 ^ 2 * Arad M (x 0)) ∧
      deriv (deriv x) 0 = -M / (x 0 ^ 2 * (1 + 2 * M / x 0)) := by
  have hdiff : Differentiable ℝ (Erel m) := fun k => (Erel_hasDerivAt' hm.ne' k).differentiableAt
  have hE0 : deriv (Erel m) 0 = 0 := by rw [Erel_deriv hm.ne']; simp
  have hE2 : HasDerivAt (deriv (Erel m)) (1 / m) 0 := by
    rw [Erel_deriv hm.ne']
    have hs : HasDerivAt (fun k : ℝ => m ^ 2 + k ^ 2) (2 * 0) 0 := by
      simpa using (hasDerivAt_pow 2 (0 : ℝ)).const_add (m ^ 2)
    have hq := hs.sqrt (by positivity)
    have := (hasDerivAt_id (0 : ℝ)).div hq (by positivity)
    have hm2 : √(m ^ 2 + 0 ^ 2) = m := by simp [Real.sqrt_sq hm.le]
    convert this using 1
    · funext y; rfl
    · rw [hm2]; simp only [id]; field_simp; simp
  have hEm : Erel m 0 = m := by simp [Erel, Real.sqrt_sq hm.le]
  obtain ⟨h1, -, h2⟩ := fall (Erel m) hM hr hdiff hE0 hE2 hx hp hp0
  rw [hEm] at h1 h2
  refine ⟨by rw [h1]; ring_nf, by rw [h2]; field_simp⟩

/-- First order in M: the relativistic acceleration is −M/r² up to 2M²/r³. -/
theorem fall_first_order {M r : ℝ} (hM : 0 ≤ M) (hr : 0 < r) :
    |-M / (r ^ 2 * (1 + 2 * M / r)) - -(M / r ^ 2)| ≤ 2 * M ^ 2 / r ^ 3 := by
  have h1 : 0 < 1 + 2 * M / r := by positivity
  have heq : -M / (r ^ 2 * (1 + 2 * M / r)) - -(M / r ^ 2) =
      2 * M ^ 2 / (r ^ 3 * (1 + 2 * M / r)) := by
    field_simp; ring
  rw [heq, abs_of_nonneg (by positivity)]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  have : 0 ≤ 2 * M / r := by positivity
  nlinarith [pow_pos hr 3]

/-! ## The Dirac-walk dispersion cos E = cos m · cos k -/

/-- E = arccos(cos m cos k). -/
noncomputable def Ewalk (m k : ℝ) : ℝ := arccos (cos m * cos k)

lemma Ewalk_hasDerivAt {m k : ℝ} (h1 : cos m * cos k ≠ -1) (h2 : cos m * cos k ≠ 1) :
    HasDerivAt (Ewalk m) (cos m * sin k / √(1 - (cos m * cos k) ^ 2)) k := by
  have hin : HasDerivAt (fun k => cos m * cos k) (cos m * -sin k) k :=
    (hasDerivAt_cos k).const_mul _
  have := (hasDerivAt_arccos h1 h2).comp k hin
  convert this using 1
  · rfl
  · ring

/-- sin E = √(1 − cos²m cos²k). -/
lemma sin_Ewalk (m k : ℝ) : sin (Ewalk m k) = √(1 - (cos m * cos k) ^ 2) :=
  Real.sin_arccos _

/-- For 0 < m < π/2 every k is regular: |cos m cos k| ≤ cos m < 1. -/
lemma walk_regular {m : ℝ} (hm0 : 0 < m) (hm : m < π / 2) (k : ℝ) :
    cos m * cos k ≠ -1 ∧ cos m * cos k ≠ 1 := by
  have hc0 : 0 < cos m := cos_pos_of_mem_Ioo ⟨by linarith, hm⟩
  have hc1 : cos m < 1 := by
    rw [← cos_zero]; exact cos_lt_cos_of_nonneg_of_le_pi_div_two le_rfl hm.le hm0
  have hk := abs_cos_le_one k
  have : |cos m * cos k| < 1 := by
    rw [abs_mul, abs_of_pos hc0]
    calc cos m * |cos k| ≤ cos m * 1 := by gcongr
      _ < 1 := by linarith
  constructor <;> intro h <;> rw [h] at this <;> norm_num at this

lemma Ewalk_deriv {m : ℝ} (hm0 : 0 < m) (hm : m < π / 2) :
    deriv (Ewalk m) = fun k => cos m * sin k / √(1 - (cos m * cos k) ^ 2) :=
  funext fun k => (Ewalk_hasDerivAt (walk_regular hm0 hm k).1 (walk_regular hm0 hm k).2).deriv

/-- **Theorem 4, Dirac walk.** E(0)·E″(0) = m cot m: the walk's acceleration
from rest is −(M/r²) · m cot m / (1 + 2M/r). -/
theorem fall_walk {m M : ℝ} {x p : ℝ → ℝ} (hm0 : 0 < m) (hm : m < π / 2) (hM : 0 < M)
    (hr : 2 * M < x 0)
    (hx : ∀ᶠ t in 𝓝 0, HasDerivAt x (deriv (fun q => Hrad (Ewalk m) M (x t) q) (p t)) t)
    (hp : HasDerivAt p (-deriv (fun r => Hrad (Ewalk m) M r (p 0)) (x 0)) 0)
    (hp0 : p 0 = 0) :
    deriv (deriv x) 0 = -(M * (m * cos m / sin m)) / (x 0 ^ 2 * (1 + 2 * M / x 0)) := by
  have hsm : 0 < sin m := sin_pos_of_pos_of_lt_pi hm0 (by linarith [pi_pos])
  have hdiff : Differentiable ℝ (Ewalk m) := fun k =>
    (Ewalk_hasDerivAt (walk_regular hm0 hm k).1 (walk_regular hm0 hm k).2).differentiableAt
  have hE0 : deriv (Ewalk m) 0 = 0 := by rw [Ewalk_deriv hm0 hm]; simp
  have hden : √(1 - (cos m * cos 0) ^ 2) = sin m := by
    rw [cos_zero, mul_one, ← sin_sq, Real.sqrt_sq hsm.le]
  have hE2 : HasDerivAt (deriv (Ewalk m)) (cos m / sin m) 0 := by
    rw [Ewalk_deriv hm0 hm]
    have hnum : HasDerivAt (fun k => cos m * sin k) (cos m * cos 0) 0 :=
      (hasDerivAt_sin 0).const_mul _
    have hin : HasDerivAt (fun k => 1 - (cos m * cos k) ^ 2)
        (-(2 * (cos m * cos 0) * (cos m * -sin 0))) 0 := by
      have := (((hasDerivAt_cos 0).const_mul (cos m)).pow 2).const_sub 1
      convert this using 1; simp
    have hpos : 1 - (cos m * cos 0) ^ 2 ≠ 0 := by
      rw [cos_zero, mul_one, ← sin_sq]; positivity
    have hq := hin.sqrt hpos
    have := hnum.div hq (by rw [hden]; exact hsm.ne')
    convert this using 1
    rw [hden]
    simp
    field_simp
  have hEm : Ewalk m 0 = m := by
    simp [Ewalk, arccos_cos hm0.le (by linarith [pi_pos])]
  obtain ⟨-, -, h2⟩ := fall (Ewalk m) hM hr hdiff hE0 hE2 hx hp hp0
  rw [h2, hEm]
  ring

/-- m cot m < 1 for 0 < m < π/2: the walk falls slower than the continuum body. -/
theorem walk_inertia_lt_one {m : ℝ} (hm0 : 0 < m) (hm : m < π / 2) :
    m * cos m / sin m < 1 := by
  have hsm : 0 < sin m := sin_pos_of_pos_of_lt_pi hm0 (by linarith [pi_pos])
  have hcm : 0 < cos m := cos_pos_of_mem_Ioo ⟨by linarith, hm⟩
  have ht := lt_tan hm0 hm
  rw [tan_eq_sin_div_cos, lt_div_iff₀ hcm] at ht
  rw [div_lt_one hsm]; linarith

/-- m cot m → 1 as m → 0⁺: equivalence returns in the continuum limit. -/
theorem walk_inertia_tendsto :
    Tendsto (fun m => m * cos m / sin m) (𝓝[>] 0) (𝓝 1) := by
  have hc : ContinuousAt (fun m => cos m / sinc m) 0 :=
    continuous_cos.continuousAt.div continuous_sinc.continuousAt (by simp)
  have h := hc.tendsto
  simp only [cos_zero, sinc_zero, div_one] at h
  refine (h.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (show (0 : ℝ) < π by positivity)]
    with m hm hm'
  have hm0 : m ≠ 0 := (Set.mem_Ioi.1 hm).ne'
  have hs : sin m ≠ 0 := (sin_pos_of_pos_of_lt_pi hm'.1 hm'.2).ne'
  rw [sinc_of_ne_zero hm0]
  field_simp

/-! ## Theorem 5: the lattice gap -/

/-- The gap v_phase/v_group − 1/v_group². -/
noncomputable def gap (E : ℝ → ℝ) (k : ℝ) : ℝ :=
  vPhase E k / vGroup E k - 1 / vGroup E k ^ 2

/-- Exact: gap = (v_phase·v_group − 1) / v_group². Zero for √(m² + k²). -/
lemma gap_eq (E : ℝ → ℝ) {k : ℝ} (hv : vGroup E k ≠ 0) :
    gap E k = (vPhase E k * vGroup E k - 1) / vGroup E k ^ 2 := by
  unfold gap; field_simp

theorem gap_relativistic (m : ℝ) {k : ℝ} (hk : 0 < k) : gap (Erel m) k = 0 := by
  have hv : vGroup (Erel m) k ≠ 0 := by
    rw [show vGroup (Erel m) k = _ from (Erel_hasDerivAt m hk).deriv]
    exact (Erel_vGroup_pos m hk).ne'
  rw [gap_eq _ hv, Erel_phase_group m hk]; simp

/-- The walk's regular region: 0 ≤ m < π/2, 0 < k < π/2. -/
lemma walk_regular' {m k : ℝ} (hm0 : 0 ≤ m) (hm : m < π / 2) (hk0 : 0 < k) (hk : k < π / 2) :
    0 < cos m * cos k ∧ cos m * cos k < 1 := by
  have hcm : 0 < cos m := cos_pos_of_mem_Ioo ⟨by linarith, hm⟩
  have hck : 0 < cos k := cos_pos_of_mem_Ioo ⟨by linarith, hk⟩
  have hcm1 : cos m ≤ 1 := cos_le_one m
  have hck1 : cos k < 1 := by
    rw [← cos_zero]; exact cos_lt_cos_of_nonneg_of_le_pi_div_two le_rfl hk.le hk0
  exact ⟨mul_pos hcm hck, by nlinarith⟩

lemma walk_vGroup {m k : ℝ} (hm0 : 0 ≤ m) (hm : m < π / 2) (hk0 : 0 < k) (hk : k < π / 2) :
    vGroup (Ewalk m) k = cos m * sin k / sin (Ewalk m k) := by
  obtain ⟨h0, h1⟩ := walk_regular' hm0 hm hk0 hk
  unfold vGroup
  rw [(Ewalk_hasDerivAt (by linarith) h1.ne).deriv, sin_Ewalk]

lemma sin_Ewalk_pos {m k : ℝ} (hm0 : 0 ≤ m) (hm : m < π / 2) (hk0 : 0 < k) (hk : k < π / 2) :
    0 < sin (Ewalk m k) := by
  obtain ⟨h0, h1⟩ := walk_regular' hm0 hm hk0 hk
  exact sin_pos_of_pos_of_lt_pi (arccos_pos.2 h1) (arccos_lt_pi.2 (by linarith))

lemma walk_vGroup_pos {m k : ℝ} (hm0 : 0 ≤ m) (hm : m < π / 2) (hk0 : 0 < k)
    (hk : k < π / 2) : 0 < vGroup (Ewalk m) k := by
  rw [walk_vGroup hm0 hm hk0 hk]
  have := sin_Ewalk_pos hm0 hm hk0 hk
  have hcm : 0 < cos m := cos_pos_of_mem_Ioo ⟨by linarith, hm⟩
  have hsk : 0 < sin k := sin_pos_of_pos_of_lt_pi hk0 (by linarith [pi_pos])
  positivity

/-- **Theorem 5 (a).** v_phase · v_group = (E / sin E) · cos m · (sin k / k). -/
theorem walk_phase_group {m k : ℝ} (hm0 : 0 ≤ m) (hm : m < π / 2) (hk0 : 0 < k)
    (hk : k < π / 2) :
    vPhase (Ewalk m) k * vGroup (Ewalk m) k =
      Ewalk m k / sin (Ewalk m k) * cos m * (sin k / k) := by
  rw [walk_vGroup hm0 hm hk0 hk]
  have := sin_Ewalk_pos hm0 hm hk0 hk
  unfold vPhase
  field_simp

/-- **Theorem 5 (b).** 1 / v_group² = 1 + tan²m / sin²k (continuum: 1 + m²/k²). -/
theorem walk_inv_vGroup_sq {m k : ℝ} (hm0 : 0 ≤ m) (hm : m < π / 2) (hk0 : 0 < k)
    (hk : k < π / 2) :
    1 / vGroup (Ewalk m) k ^ 2 = 1 + tan m ^ 2 / sin k ^ 2 := by
  rw [walk_vGroup hm0 hm hk0 hk, sin_Ewalk]
  have hcm : 0 < cos m := cos_pos_of_mem_Ioo ⟨by linarith, hm⟩
  have hsk : 0 < sin k := sin_pos_of_pos_of_lt_pi hk0 (by linarith [pi_pos])
  obtain ⟨h0, h1⟩ := walk_regular' hm0 hm hk0 hk
  have hpos : 0 < 1 - (cos m * cos k) ^ 2 := by nlinarith
  rw [div_pow, Real.sq_sqrt hpos.le, tan_eq_sin_div_cos]
  field_simp
  have := sin_sq_add_cos_sq m
  have := sin_sq_add_cos_sq k
  nlinarith [this]

/-- **Theorem 5 (c), the gap explicitly.**
gap = ((E / sin E) cos m (sin k / k) − 1) · (1 + tan²m / sin²k),
with E = arccos(cos m cos k). -/
theorem walk_gap {m k : ℝ} (hm0 : 0 ≤ m) (hm : m < π / 2) (hk0 : 0 < k) (hk : k < π / 2) :
    gap (Ewalk m) k =
      (Ewalk m k / sin (Ewalk m k) * cos m * (sin k / k) - 1) * (1 + tan m ^ 2 / sin k ^ 2) := by
  have hv := walk_vGroup_pos hm0 hm hk0 hk
  rw [gap_eq _ hv.ne', walk_phase_group hm0 hm hk0 hk, ← walk_inv_vGroup_sq hm0 hm hk0 hk]
  field_simp

/-- The product v_phase·v_group written with sinc (no division by zero at the corner). -/
noncomputable def Rsinc (q : ℝ × ℝ) : ℝ :=
  cos q.2 * sinc q.1 / sinc (arccos (cos q.2 * cos q.1))

lemma Rsinc_continuousAt : ContinuousAt Rsinc (0, 0) := by
  have h1 : Continuous fun q : ℝ × ℝ => cos q.2 * sinc q.1 :=
    (continuous_cos.comp continuous_snd).mul (continuous_sinc.comp continuous_fst)
  have h2 : Continuous fun q : ℝ × ℝ => sinc (arccos (cos q.2 * cos q.1)) :=
    continuous_sinc.comp (continuous_arccos.comp
      ((continuous_cos.comp continuous_snd).mul (continuous_cos.comp continuous_fst)))
  exact h1.continuousAt.div h2.continuousAt (by simp [arccos_one])

lemma Rsinc_zero : Rsinc (0, 0) = 1 := by simp [Rsinc, arccos_one]

lemma walk_phase_group_sinc {m k : ℝ} (hm0 : 0 ≤ m) (hm : m < π / 2) (hk0 : 0 < k)
    (hk : k < π / 2) :
    vPhase (Ewalk m) k * vGroup (Ewalk m) k = Rsinc (k, m) := by
  rw [walk_phase_group hm0 hm hk0 hk]
  obtain ⟨h0, h1⟩ := walk_regular' hm0 hm hk0 hk
  have hE : Ewalk m k ≠ 0 := (arccos_pos.2 h1).ne'
  have hs := sin_Ewalk_pos hm0 hm hk0 hk
  have hsk : 0 < sin k := sin_pos_of_pos_of_lt_pi hk0 (by linarith [pi_pos])
  simp only [Rsinc]
  unfold Ewalk at *
  rw [sinc_of_ne_zero hk0.ne', sinc_of_ne_zero hE]
  field_simp

/-- Points (k, m) of the regular quadrant near the corner. -/
lemma walk_eventually {D : Set (ℝ × ℝ)} (hD : D ⊆ {q | 0 < q.1 ∧ 0 ≤ q.2}) :
    ∀ᶠ q in 𝓝[D] ((0 : ℝ), (0 : ℝ)),
      0 < q.1 ∧ 0 ≤ q.2 ∧ q.1 < π / 2 ∧ q.2 < π / 2 := by
  have hk : ∀ᶠ q : ℝ × ℝ in 𝓝 (0, 0), q.1 < π / 2 :=
    continuous_fst.continuousAt.eventually_lt continuousAt_const (by simp [pi_pos])
  have hm : ∀ᶠ q : ℝ × ℝ in 𝓝 (0, 0), q.2 < π / 2 :=
    continuous_snd.continuousAt.eventually_lt continuousAt_const (by simp [pi_pos])
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hk, nhdsWithin_le_nhds hm]
    with q hq h1 h2
  exact ⟨(hD hq).1, (hD hq).2, h1, h2⟩

/-- **Theorem 5 (d).** v_phase · v_group → 1 as (k, m) → (0, 0) jointly. -/
theorem walk_phase_group_tendsto :
    Tendsto (fun q : ℝ × ℝ => vPhase (Ewalk q.2) q.1 * vGroup (Ewalk q.2) q.1)
      (𝓝[{q | 0 < q.1 ∧ 0 ≤ q.2}] (0, 0)) (𝓝 1) := by
  have h := Rsinc_continuousAt.tendsto
  rw [Rsinc_zero] at h
  refine (h.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [walk_eventually subset_rfl] with q hq
  exact (walk_phase_group_sinc hq.2.1 hq.2.2.2 hq.1 hq.2.2.1).symm

/-- **Theorem 5 (e).** The gap → 0 as k, m → 0 with m ≤ C k (group speed bounded
away from 0). -/
theorem walk_gap_tendsto {C : ℝ} (hC : 0 ≤ C) :
    Tendsto (fun q : ℝ × ℝ => gap (Ewalk q.2) q.1)
      (𝓝[{q | 0 < q.1 ∧ 0 ≤ q.2 ∧ q.2 ≤ C * q.1}] (0, 0)) (𝓝 0) := by
  set D := {q : ℝ × ℝ | 0 < q.1 ∧ 0 ≤ q.2 ∧ q.2 ≤ C * q.1}
  have hDsub : D ⊆ {q | 0 < q.1 ∧ 0 ≤ q.2} := fun q hq => ⟨hq.1, hq.2.1⟩
  have hR : Tendsto (fun q : ℝ × ℝ => vPhase (Ewalk q.2) q.1 * vGroup (Ewalk q.2) q.1)
      (𝓝[D] (0, 0)) (𝓝 1) :=
    walk_phase_group_tendsto.mono_left (nhdsWithin_mono _ hDsub)
  set K := (C * π / 2) ^ 2
  have hcos : Tendsto (fun q : ℝ × ℝ => 1 + K / cos q.2 ^ 2) (𝓝[D] (0, 0)) (𝓝 (1 + K)) := by
    have : ContinuousAt (fun q : ℝ × ℝ => 1 + K / cos q.2 ^ 2) (0, 0) :=
      continuousAt_const.add (continuousAt_const.div
        ((continuous_cos.comp continuous_snd).pow 2).continuousAt (by simp))
    simpa using this.tendsto.mono_left nhdsWithin_le_nhds
  have hbound : Tendsto (fun q : ℝ × ℝ =>
      |vPhase (Ewalk q.2) q.1 * vGroup (Ewalk q.2) q.1 - 1| * (1 + K / cos q.2 ^ 2))
      (𝓝[D] (0, 0)) (𝓝 0) := by
    have := ((hR.sub_const 1).abs).mul hcos
    simpa using this
  refine squeeze_zero_norm' ?_ hbound
  filter_upwards [walk_eventually hDsub, self_mem_nhdsWithin] with q hq hqD
  obtain ⟨hk0, hm0, hk, hm⟩ := hq
  have hmC : q.2 ≤ C * q.1 := hqD.2.2
  have hv := walk_vGroup_pos hm0 hm hk0 hk
  rw [Real.norm_eq_abs, gap_eq _ hv.ne', abs_div, abs_of_pos (by positivity : 0 < vGroup (Ewalk q.2) q.1 ^ 2)]
  rw [div_eq_mul_one_div _ (vGroup (Ewalk q.2) q.1 ^ 2), walk_inv_vGroup_sq hm0 hm hk0 hk]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  refine (add_le_add_iff_left 1).2 ?_
  -- tan²m / sin²k ≤ (Cπ/2)² / cos²m
  have hcm : 0 < cos q.2 := cos_pos_of_mem_Ioo ⟨by linarith, hm⟩
  have hsk : 0 < sin q.1 := sin_pos_of_pos_of_lt_pi hk0 (by linarith [pi_pos])
  have hsm0 : 0 ≤ sin q.2 := sin_nonneg_of_nonneg_of_le_pi hm0 (by linarith [pi_pos])
  have hsm : sin q.2 ≤ C * q.1 := (sin_le hm0).trans hmC
  have hjk : 2 / π * q.1 ≤ sin q.1 := mul_le_sin hk0.le hk.le
  have hratio : sin q.2 / sin q.1 ≤ C * π / 2 := by
    rw [div_le_iff₀ hsk]
    calc sin q.2 ≤ C * q.1 := hsm
      _ = C * π / 2 * (2 / π * q.1) := by field_simp
      _ ≤ C * π / 2 * sin q.1 := by gcongr
  rw [tan_eq_sin_div_cos]
  have : (sin q.2 / cos q.2) ^ 2 / sin q.1 ^ 2 = (sin q.2 / sin q.1) ^ 2 / cos q.2 ^ 2 := by
    field_simp
  rw [this]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact pow_le_pow_left₀ (div_nonneg hsm0 hsk.le) hratio 2

/-- **Theorem 5 (f).** The joint limit of the gap fails: at any fixed
0 < m < π/2 the gap → −∞ as k → 0⁺ (v_phase·v_group → m cot m < 1 while
1/v_group² → ∞). So no neighbourhood of (0, 0) bounds the gap. -/
theorem walk_gap_atBot {m : ℝ} (hm0 : 0 < m) (hm : m < π / 2) :
    Tendsto (fun k => gap (Ewalk m) k) (𝓝[>] 0) atBot := by
  have hsm : 0 < sin m := sin_pos_of_pos_of_lt_pi hm0 (by linarith [pi_pos])
  -- v_phase v_group → m cos m / sin m
  have hc : ContinuousAt (fun k : ℝ => Rsinc (k, m)) 0 := by
    have h1 : Continuous fun k : ℝ => cos m * sinc k := continuous_const.mul continuous_sinc
    have h2 : Continuous fun k : ℝ => sinc (arccos (cos m * cos k)) :=
      continuous_sinc.comp (continuous_arccos.comp (continuous_const.mul continuous_cos))
    have hne : sinc (arccos (cos m * cos 0)) ≠ 0 := by
      rw [cos_zero, mul_one, arccos_cos hm0.le (by linarith [pi_pos])]
      exact (sinc_pos (by rw [abs_of_pos hm0]; linarith [pi_pos])).ne'
    exact h1.continuousAt.div h2.continuousAt hne
  have hlim : Rsinc (0, m) = m * cos m / sin m := by
    simp only [Rsinc, sinc_zero, cos_zero, mul_one]
    rw [arccos_cos hm0.le (by linarith [pi_pos]), sinc_of_ne_zero hm0.ne']
    field_simp
  have hR : Tendsto (fun k => vPhase (Ewalk m) k * vGroup (Ewalk m) k - 1) (𝓝[>] 0)
      (𝓝 (m * cos m / sin m - 1)) := by
    have h := hc.tendsto
    rw [hlim] at h
    refine ((h.mono_left nhdsWithin_le_nhds).congr' ?_).sub_const 1
    filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (show (0 : ℝ) < π / 2 by positivity)]
      with k hk hk'
    exact (walk_phase_group_sinc hm0.le hm hk hk'.2).symm
  -- 1 / v_group² → ∞
  have hsin : Tendsto (fun k => sin k ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have hc : Continuous (fun k : ℝ => sin k ^ 2) := by fun_prop
      have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      simpa using this
    · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < π by positivity)] with k hk
      exact Set.mem_Ioi.2 (pow_pos (sin_pos_of_pos_of_lt_pi hk.1 hk.2) 2)
  have htan : 0 < tan m ^ 2 := by
    have := tan_pos_of_pos_of_lt_pi_div_two hm0 hm; positivity
  have hinv : Tendsto (fun k => 1 + tan m ^ 2 / sin k ^ 2) (𝓝[>] 0) atTop := by
    have h := (tendsto_inv_nhdsGT_zero.comp hsin).const_mul_atTop htan
    refine tendsto_atTop_mono (fun k => ?_) h
    simp only [Function.comp_def, div_eq_mul_inv]
    linarith
  have hneg : m * cos m / sin m - 1 < 0 := by linarith [walk_inertia_lt_one hm0 hm]
  refine (hR.neg_mul_atTop hneg hinv).congr' ?_
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (show (0 : ℝ) < π / 2 by positivity)]
    with k hk hk'
  have hv := walk_vGroup_pos hm0.le hm hk hk'.2
  rw [gap_eq _ hv.ne', div_eq_mul_one_div _ (vGroup (Ewalk m) k ^ 2),
    walk_inv_vGroup_sq hm0.le hm hk hk'.2]

/-- The Dirac walk's first-order bending: Δθ = (2M/b)(1 + 1/v² + gap). -/
theorem bending_walk {m k b M : ℝ} (hm0 : 0 ≤ m) (hm : m < π / 2) (hk0 : 0 < k)
    (hk : k < π / 2) (hb : 0 < b) :
    deflection1 1 1 (Ewalk m) k b M =
      (2 * M / b) * (1 + 1 / vGroup (Ewalk m) k ^ 2 + gap (Ewalk m) k) := by
  obtain ⟨h0, h1⟩ := walk_regular' hm0 hm hk0 hk
  have hE := Ewalk_hasDerivAt (m := m) (k := k) (by linarith) h1.ne
  have hv := walk_vGroup_pos hm0 hm hk0 hk
  have hvg : vGroup (Ewalk m) k = _ := hE.deriv
  rw [bending (Ewalk m) hk0 hb (hvg ▸ hv) hE]
  unfold gap
  ring

end TopDown.Statics.Light.LightBending
