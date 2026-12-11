import Mathlib
import Physics.Counts.ThreeCoordinates

/-!
# The Cold Start on the Hinge

**Records:** CRY-1383
**Shows:**
- Algebraic identities and `HasDerivAt` / limit proofs (no `sorry`, no `native_decide`).
**Does not show:**
- `ThreeCoordinates.Hinge`, the logistic rate `c` and origin `t = 0`. Why `c` has any particular value or agrees with measured cosmology (`K8`).
**Rests on:** none (mathematics only)
-/

namespace Physics.World.ColdStart

open Real Filter Topology
open Physics.Counts.ThreeCoordinates

noncomputable def omegaCS (c t : ℝ) : ℝ := 1 / (1 + Real.exp (-c * t))
noncomputable def alphaCS (c t : ℝ) : ℝ := 1 - omegaCS c t

lemma omegaCS_pos (c t : ℝ) : 0 < omegaCS c t := by
  unfold omegaCS; positivity

lemma alphaCS_eq (c t : ℝ) : alphaCS c t = Real.exp (-c * t) / (1 + Real.exp (-c * t)) := by
  unfold alphaCS omegaCS
  have hden : 1 + Real.exp (-c * t) ≠ 0 := by positivity
  field_simp [hden]
  ring

lemma alphaCS_pos (c t : ℝ) : 0 < alphaCS c t := by
  rw [alphaCS_eq]; positivity

lemma alphaCS_add_omegaCS (c t : ℝ) : alphaCS c t + omegaCS c t = 1 := by
  unfold alphaCS; ring

noncomputable def hingeCS (c t : ℝ) : Hinge where
  alpha := alphaCS c t
  omega := omegaCS c t
  alpha_pos := alphaCS_pos c t
  omega_pos := omegaCS_pos c t
  sum_one := alphaCS_add_omegaCS c t

theorem omega_div_alpha_CS (c t : ℝ) :
    (hingeCS c t).omega / (hingeCS c t).alpha = Real.exp (c * t) := by
  change omegaCS c t / alphaCS c t = Real.exp (c * t)
  rw [alphaCS_eq]
  unfold omegaCS
  have hden : 1 + Real.exp (-c * t) ≠ 0 := by positivity
  have hex : Real.exp (-c * t) = (Real.exp (c * t))⁻¹ := by rw [← Real.exp_neg]; ring_nf
  rw [div_div_div_cancel_right₀ hden, one_div, hex, inv_inv]

theorem N_CS_eq (c t : ℝ) : (hingeCS c t).N = Real.exp (-c * t) := by
  change alphaCS c t / omegaCS c t = Real.exp (-c * t)
  rw [alphaCS_eq]
  unfold omegaCS
  have hden : 1 + Real.exp (-c * t) ≠ 0 := by positivity
  field_simp [hden]

theorem phi_CS_eq (c t : ℝ) : (hingeCS c t).phi = c * t / 2 := by
  unfold Hinge.phi
  rw [omega_div_alpha_CS, Real.log_exp]
  ring

theorem u_CS_eq_tanh (c t : ℝ) : (hingeCS c t).u = Real.tanh (c * t / 2) := by
  rw [← (hingeCS c t).tanh_phi, phi_CS_eq]

theorem psi2_CS_eq (c t : ℝ) : (hingeCS c t).psi ^ 2 = (1 + (hingeCS c t).u) ^ 2 := by
  unfold Hinge.psi Hinge.u
  have hs : (hingeCS c t).alpha + (hingeCS c t).omega = 1 := (hingeCS c t).sum_one
  rw [show 1 + ((hingeCS c t).omega - (hingeCS c t).alpha) = 2 * (hingeCS c t).omega by linarith]

theorem hasDerivAt_omegaCS (c t : ℝ) :
    HasDerivAt (omegaCS c) (c * alphaCS c t * omegaCS c t) t := by
  have hexp : HasDerivAt (fun s => 1 + Real.exp (-c * s)) (-c * Real.exp (-c * t)) t := by
    have h1 := ((hasDerivAt_id t).const_mul (-c)).exp
    simpa [mul_comm, Function.comp] using h1.const_add (1 : ℝ)
  have hne : 1 + Real.exp (-c * t) ≠ 0 := by positivity
  have hinv := hexp.inv hne
  have heq : (fun s => 1 / (1 + Real.exp (-c * s))) = fun s => (1 + Real.exp (-c * s))⁻¹ := by
    ext s; rw [one_div]
  change HasDerivAt (fun s => 1 / (1 + Real.exp (-c * s))) _ t
  rw [heq]
  convert hinv using 1
  rw [alphaCS_eq]
  unfold omegaCS
  field_simp [hne]

noncomputable def tauCS (c t : ℝ) : ℝ := (1 - Real.exp (-c * t)) / c

theorem hasDerivAt_tauCS {c : ℝ} (hc : c ≠ 0) (t : ℝ) :
    HasDerivAt (tauCS c) ((hingeCS c t).N) t := by
  have h0 : HasDerivAt (fun s : ℝ => -c * s) (-c) t := by
    simpa using (hasDerivAt_id t).const_mul (-c)
  have hexp : HasDerivAt (fun s : ℝ => 1 - Real.exp (-c * s)) (c * Real.exp (-c * t)) t := by
    have h2 := h0.exp.const_sub (1 : ℝ)
    convert h2 using 1
    ring
  have hdiv := hexp.div_const c
  rw [N_CS_eq]
  convert hdiv using 1
  · ext s; simp [tauCS]
  · field_simp [hc]

theorem tendsto_tauCS_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (tauCS c) atTop (nhds (1 / c)) := by
  have hmul : Tendsto (fun t : ℝ => c * t) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hc tendsto_id
  have hexp : Tendsto (fun t : ℝ => Real.exp (-c * t)) atTop (nhds 0) := by
    have heq : (fun t : ℝ => Real.exp (-c * t)) = (fun x : ℝ => Real.exp (-x)) ∘ (fun t => c * t) := by
      ext t; simp [neg_mul]
    rw [heq]
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp hmul
  have hsub : Tendsto (fun t : ℝ => (1 - Real.exp (-c * t)) / c) atTop (nhds ((1 - 0) / c)) :=
    (tendsto_const_nhds.sub hexp).div_const c
  unfold tauCS
  simpa using hsub

noncomputable def HCS (c t : ℝ) : ℝ := c * (1 + (hingeCS c t).u)

theorem HCS_eq_two_mul_c_omega (c t : ℝ) : HCS c t = 2 * c * omegaCS c t := by
  unfold HCS Hinge.u
  have h1 : 1 + ((hingeCS c t).omega - (hingeCS c t).alpha) = 2 * omegaCS c t := by
    change 1 + (omegaCS c t - alphaCS c t) = 2 * omegaCS c t
    linarith [alphaCS_add_omegaCS c t]
  rw [h1]; ring

theorem hasDerivAt_psi2CS (c t : ℝ) :
    HasDerivAt (fun s => (hingeCS c s).psi ^ 2)
      (HCS c t * (hingeCS c t).N * (hingeCS c t).psi ^ 2) t := by
  have hfn : (fun s => (hingeCS c s).psi ^ 2) = fun s => 4 * (omegaCS c s) ^ 2 := by
    ext s; unfold Hinge.psi; change (2 * omegaCS c s) ^ 2 = _; ring
  rw [hfn]
  have hpow := ((hasDerivAt_omegaCS c t).pow 2).const_mul (4 : ℝ)
  convert hpow using 1
  rw [HCS_eq_two_mul_c_omega, N_CS_eq]
  change 2 * c * omegaCS c t * Real.exp (-c * t) * (2 * omegaCS c t) ^ 2 =
    4 * (↑2 * omegaCS c t ^ (2 - 1) * (c * alphaCS c t * omegaCS c t))
  rw [show Real.exp (-c * t) = alphaCS c t / omegaCS c t by rw [← N_CS_eq]; rfl]
  have ho : omegaCS c t ≠ 0 := (omegaCS_pos c t).ne'
  field_simp [ho]
  ring

theorem hasDerivAt_HCS (c t : ℝ) :
    HasDerivAt (HCS c) ((1 / 2) * (HCS c t) ^ 2 * (hingeCS c t).N) t := by
  have hfn : HCS c = fun s => 2 * c * omegaCS c s := by
    ext s; exact HCS_eq_two_mul_c_omega c s
  rw [hfn]
  have hderiv := (hasDerivAt_omegaCS c t).const_mul (2 * c)
  convert hderiv using 1
  have ho : omegaCS c t ≠ 0 := (omegaCS_pos c t).ne'
  have hN : (hingeCS c t).N = alphaCS c t / omegaCS c t := rfl
  simp only [hN]
  field_simp [ho]

end Physics.World.ColdStart

#print axioms Physics.World.ColdStart.u_CS_eq_tanh
#print axioms Physics.World.ColdStart.hasDerivAt_omegaCS
#print axioms Physics.World.ColdStart.hasDerivAt_tauCS
#print axioms Physics.World.ColdStart.tendsto_tauCS_atTop
#print axioms Physics.World.ColdStart.hasDerivAt_psi2CS
#print axioms Physics.World.ColdStart.hasDerivAt_HCS
