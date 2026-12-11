import Mathlib
import Physics.PutIns
import Physics.SpaceTime.WalkOnLinksLaw
import Physics.SpaceTime.WalkLawRates
import Physics.SpaceTime.DispersionFromRule
import Physics.SpaceTime.WaveEquationOnLinks
import Reached.TargetsAttachFirst
import Reached.TargetsAttachSecond
import Reached.SchrodingerOnTheWalk
import Reached.GalileoSlowLimitOnTheWalk

/-!
# Exact Rule Solutions and Concluded Envelope Velocity under Galilean Boosts

**Records:** CRY-802
**Shows:**
- **Exact rule for unboosted and boosted superpositions (`walkPacket_obeys_rule`, `boosted_walkPacket_obeys_rule`, `walkPacket_eq_re_envelope`, `arccos_F_mem_Icc`):**
- For any finite index type `J`, complex weights `c : J → ℂ`, momenta `(a, b, d)` and frequencies `ω` satisfying the model's walk law `cos (ω j) = F (a j) (b j) (d j) ν`, the real space-time superposition `walkPacket ν c a b d ω t v = Re ∑ j, c j exp(i (k_j · xx v - ν Tt v - ω_j t))` (`k_j = 2 (a_j, b_j, d_j)`) solves.
- Boosting each spatial momentum by `ν u` (`u : Fin 3 → ℝ`), `(a' j, b' j, d' j) = (a j + ν u₀, b j + ν u₁, d j + ν u₂)`, with boosted frequencies `ω' j` obeying `cos (ω' j) = F (a' j) (b' j) (d' j) ν`, produces a boosted superposition `walkPacket ν c a' b' d' ω'` that **also** solves `Rule` **exactly**.
- On `ℕ × (Fin 4 → ℤ)`, `walkPacket` equals `Re (exp(-i ν (Tt v + t)) * envelope ν c a b d ω t (xx v))`, linking the `Rule` solution to `SchrodingerOnTheWalk.envelope`.
- Whenever the link momenta satisfy `|pᵢ| ≤ ε ≤ 9 / 10`, the walk-law branch `ωWalk a b d ν = arccos (F a b d ν)` exists in `[0, 1]` and satisfies `cos ωWalk = F a b d ν`.
**Does not show:**
- Motion outside the slow small-momentum regime `H(ε)` (`|pᵢ| ≤ ε ≤ 1`, `ω ∈ [0, 1]`).
- Boosts when `ω'` leaves `[0, 1]` (near the zone edge).
- General solutions of `DR.Rule` that are not finite superpositions of plane walk waves (Fourier completeness on `ℤ⁴`).
- Derivation of `cos ω = F` from the model's 8×8 scattering matrix (`WalkOnLinksLaw` NOT-shown list).
**Rests on:** WalkDispersion3D
-/

namespace Reached.GalileoOnTheRule

open Real Finset Filter Topology Physics.PutIns
open Physics.SpaceTime.WalkOnLinksLaw
open Physics.SpaceTime.WalkLawRates
open Physics.SpaceTime.DispersionFromRule
open Physics.SpaceTime.WaveEquationOnLinks
open Reached.TargetsAttachFirst
open Reached.TargetsAttachSecond
open Reached.SpecialRelativity
open Reached.SchrodingerOnTheWalk
open Reached.GalileoSlowLimitOnTheWalk

set_option linter.unusedSectionVars false

/-! ### 1. Exact `DispersionFromRule.Rule` for `walkPacket` and Boosted Walk Packets -/

/-- Real space-time superposition of walk waves on `ℤ × (Fin 4 → ℤ)` (same formula as
`SchrodingerOnTheWalk.schrodinger_on_the_walk`). -/
noncomputable def walkPacket {J : Type*} [Fintype J] (ν : ℝ) (c : J → ℂ)
    (a b d ω : J → ℝ) (t : ℤ) (v : Fin 4 → ℤ) : ℝ :=
  (∑ j : J, c j * Complex.exp
    (Complex.I * Complex.ofReal
      (dot ![2 * a j, 2 * b j, 2 * d j] (xx v) - ν * Tt v - ω j * (t : ℝ)))).re

/-- The Galilean gauge phase factor `exp(i (2 ν (u · x) - ½ ν ‖u‖² t))`, matching
`m_eff (v · x) - ½ m_eff ‖v‖² t` with `m_eff = 4 ν` and `v = u / 2`. -/
noncomputable def galileanPhase (ν : ℝ) (u : Fin 3 → ℝ) (t : ℕ) (x : Fin 3 → ℝ) : ℂ :=
  Complex.exp (Complex.I * Complex.ofReal (2 * ν * dot u x - (ν * dot u u / 2) * (t : ℝ)))

private lemma rule_zero_aux : Rule (fun _ _ => (0 : ℝ)) := by
  intro t v
  unfold nbMean
  simp

private lemma rule_sum_aux {J : Type*} (s : Finset J) (f : J → ℤ → (Fin 4 → ℤ) → ℝ)
    (hf : ∀ j ∈ s, Rule (f j)) :
    Rule (fun t v => ∑ j ∈ s, f j t v) := by
  induction s using Finset.cons_induction with
  | empty => simpa using rule_zero_aux
  | cons a s ha ih =>
    simp only [Finset.sum_cons]
    exact Rule_add _ _ (hf a (Finset.mem_cons_self a s))
      (ih (fun j hj => hf j (Finset.mem_cons_of_mem hj)))

private lemma rule_sub_aux {p q : ℤ → (Fin 4 → ℤ) → ℝ} (hp : Rule p) (hq : Rule q) :
    Rule (fun t v => p t v - q t v) := by
  simpa [sub_eq_add_neg] using
    Rule_add p (fun t v => (-1 : ℝ) * q t v) hp (Rule_smul q (-1) hq)

private lemma cw_sub_pi_div_two_aux (P : Fin 4 → ℝ) (v : Fin 4 → ℤ) :
    cw P (-(π / 2)) v = sin (arg P 0 v) := by
  unfold cw arg
  have h : ∑ i : Fin 4, P i * (v i : ℝ) + -(π / 2) =
      (∑ i : Fin 4, P i * (v i : ℝ) + 0) - π / 2 := by ring
  rw [h, Real.cos_sub_pi_div_two]

private lemma mode_re_obeys_rule_aux (c : ℂ) (a b d ν ω : ℝ)
    (hcos : cos ω = F a b d ν) :
    Rule (fun t v =>
      (c * Complex.exp (Complex.I * Complex.ofReal
        (dot ![2 * a, 2 * b, 2 * d] (xx v) - ν * Tt v - ω * (t : ℝ)))).re) := by
  set P := Pw a b d ν
  have hFP : cos ω = FP P := by rw [hcos, FP_Pw]
  have hphase : ∀ v : Fin 4 → ℤ,
      dot ![2 * a, 2 * b, 2 * d] (xx v) - ν * Tt v = arg P 0 v := by
    intro v
    rw [← phase_identity]
    unfold arg P
    simp only [Pw_eq, add_zero]
  have hexp : ∀ (t : ℤ) (v : Fin 4 → ℤ),
      (c * Complex.exp (Complex.I * Complex.ofReal
        (dot ![2 * a, 2 * b, 2 * d] (xx v) - ν * Tt v - ω * (t : ℝ)))).re =
        c.re * (cos (ω * (t : ℝ)) * cw P 0 v + sin (ω * (t : ℝ)) * cw P (-(π / 2)) v) -
        c.im * (cos (ω * (t : ℝ)) * cw P (-(π / 2)) v - sin (ω * (t : ℝ)) * cw P 0 v) := by
    intro t v
    rw [hphase v]
    have hmul : Complex.I * Complex.ofReal (arg P 0 v - ω * (t : ℝ)) =
        Complex.ofReal (arg P 0 v - ω * (t : ℝ)) * Complex.I := by ring
    rw [hmul, Complex.exp_ofReal_mul_I]
    simp only [Complex.mul_re, Complex.add_re, Complex.mul_im, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, sub_zero, add_zero]
    rw [cw_sub_pi_div_two_aux]
    unfold cw
    rw [Real.cos_sub, Real.sin_sub]
    ring
  simp_rw [hexp]
  have hc0 := wave_obeys_rule P 0 ω hFP
  have hs0 := sin_wave_obeys_rule P 0 ω hFP
  have hc1 := wave_obeys_rule P (-(π / 2)) ω hFP
  have hs1 := sin_wave_obeys_rule P (-(π / 2)) ω hFP
  exact rule_sub_aux
    (Rule_smul _ c.re (Rule_add _ _ hc0 hs1))
    (Rule_smul _ c.im (rule_sub_aux hc1 hs0))

/-- Any finite superposition of walk waves obeying `cos (ω j) = F (a j) (b j) (d j) ν`
solves `DispersionFromRule.Rule` exactly. -/
theorem walkPacket_obeys_rule {J : Type*} [Fintype J] (ν : ℝ) (c : J → ℂ)
    (a b d ω : J → ℝ) (hcos : ∀ j, WalkDispersion3D (F (a j) (b j) (d j) ν) (ω j)) :
    Rule (walkPacket ν c a b d ω) := by
  have hre : walkPacket ν c a b d ω =
      fun (t : ℤ) (v : Fin 4 → ℤ) => ∑ j : J, (c j * Complex.exp
        (Complex.I * Complex.ofReal
          (dot ![2 * a j, 2 * b j, 2 * d j] (xx v) - ν * Tt v - ω j * (t : ℝ)))).re := by
    ext t v
    unfold walkPacket
    exact Complex.re_sum _ _
  rw [hre]
  exact rule_sum_aux Finset.univ _ fun j _ =>
    mode_re_obeys_rule_aux (c j) (a j) (b j) (d j) ν (ω j) (hcos j)

/-- Boosting each momentum `(a j, b j, d j)` by `ν u` with frequencies `ω'` obeying the walk law
produces an exact solution of `DispersionFromRule.Rule`. -/
theorem boosted_walkPacket_obeys_rule {J : Type*} [Fintype J] (ν : ℝ) (c : J → ℂ)
    (a b d : J → ℝ) (u : Fin 3 → ℝ) (ω' : J → ℝ)
    (hcos' : ∀ j, WalkDispersion3D (F (a j + ν * u 0) (b j + ν * u 1) (d j + ν * u 2) ν) (ω' j)) :
    Rule (walkPacket ν c (fun j => a j + ν * u 0) (fun j => b j + ν * u 1)
      (fun j => d j + ν * u 2) ω') :=
  walkPacket_obeys_rule ν c _ _ _ ω' hcos'

/-- Exact relation between the `Rule` solution `walkPacket` and `SchrodingerOnTheWalk.envelope` on
`ℕ × (Fin 4 → ℤ)`: factoring out the fast rest-mass phase `exp(-i ν (Tt v + t))` leaves
`envelope` at `x = xx v`. -/
theorem walkPacket_eq_re_envelope {J : Type*} [Fintype J] (ν : ℝ) (c : J → ℂ)
    (a b d ω : J → ℝ) (t : ℕ) (v : Fin 4 → ℤ) :
    walkPacket ν c a b d ω (t : ℤ) v =
      (Complex.exp (-Complex.I * Complex.ofReal (ν * (Tt v + (t : ℝ)))) *
        envelope ν c a b d ω t (xx v)).re := by
  unfold walkPacket envelope
  rw [Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  have hmul : Complex.exp (-Complex.I * Complex.ofReal (ν * (Tt v + (t : ℝ)))) *
      (c j * Complex.exp (Complex.I * Complex.ofReal
        (dot ![2 * a j, 2 * b j, 2 * d j] (xx v) - (ω j - ν) * (t : ℝ)))) =
      c j * Complex.exp (Complex.I * Complex.ofReal
        (dot ![2 * a j, 2 * b j, 2 * d j] (xx v) - ν * Tt v - ω j * (t : ℝ))) := by
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    rw [show -Complex.I * Complex.ofReal (ν * (Tt v + (t : ℝ))) =
        Complex.I * Complex.ofReal (-(ν * (Tt v + (t : ℝ)))) by push_cast; ring,
      ← mul_add, ← Complex.ofReal_add]
    congr 2
    ring
  rw [hmul]
  simp only [Int.cast_natCast]

/-- Existence of the walk-law frequency `ω = arccos (F a b d ν) ∈ [0, 1]` whenever all four link
momenta lie inside `|pᵢ| ≤ ε ≤ 9 / 10`. -/
theorem arccos_F_mem_Icc (a b d ν ε : ℝ) (hε : ε ≤ 9 / 10)
    (h1 : |p1 a b d ν| ≤ ε) (h2 : |p2 a b d ν| ≤ ε)
    (h3 : |p3 a b d ν| ≤ ε) (h4 : |p4 a b d ν| ≤ ε) :
    0 ≤ Real.arccos (F a b d ν) ∧ Real.arccos (F a b d ν) ≤ 1 ∧
      cos (Real.arccos (F a b d ν)) = F a b d ν := by
  have hF_bd : -1 ≤ F a b d ν ∧ F a b d ν ≤ 1 := by
    unfold F
    have hc1 := Real.neg_one_le_cos (p1 a b d ν)
    have hc2 := Real.neg_one_le_cos (p2 a b d ν)
    have hc3 := Real.neg_one_le_cos (p3 a b d ν)
    have hc4 := Real.neg_one_le_cos (p4 a b d ν)
    have hd1 := Real.cos_le_one (p1 a b d ν)
    have hd2 := Real.cos_le_one (p2 a b d ν)
    have hd3 := Real.cos_le_one (p3 a b d ν)
    have hd4 := Real.cos_le_one (p4 a b d ν)
    exact ⟨by linarith, by linarith⟩
  have hcos : cos (Real.arccos (F a b d ν)) = F a b d ν :=
    Real.cos_arccos hF_bd.1 hF_bd.2
  refine ⟨Real.arccos_nonneg _, ?_, hcos⟩
  have hsq : ∀ x : ℝ, |x| ≤ ε → x ^ 2 ≤ (9 / 10 : ℝ) ^ 2 := fun x hx => by
    have hle : |x| ≤ 9 / 10 := le_trans hx hε
    rw [← sq_abs x]
    exact pow_le_pow_left₀ (abs_nonneg x) hle 2
  have hs1 := hsq _ h1
  have hs2 := hsq _ h2
  have hs3 := hsq _ h3
  have hs4 := hsq _ h4
  have hF_low : (119 / 200 : ℝ) ≤ F a b d ν := by
    have h1F := one_sub_F_le a b d ν
    linarith
  have hcos1_ub : cos 1 ≤ (53 / 96 : ℝ) := by
    have hge := Physics.SpaceTime.WalkOnLinksLaw.cos_ge (x := (1 : ℝ)) (by norm_num)
    linarith
  have hcos1_le_F : cos 1 ≤ F a b d ν := by linarith
  by_contra hlt
  push Not at hlt
  have hclt := Real.cos_lt_cos_of_nonneg_of_le_pi (by norm_num) (Real.arccos_le_pi _) hlt
  linarith

/-! ### 2. Concluding the Envelope Velocity `(1 / 2) • u` from the Walk Law -/

/-- On a coordinate line (`b = d = 0`) in `(t, x)` coordinates (`k_x = 2 a`), the tower's walk
law gives spatial group velocity `(1 / 2) * v_g_lat ν a`, whose continuum slow-speed shift under
`a ↦ a + ν u₀` is `u₀ / 2` up to third-order relativistic terms. -/
theorem walk_group_velocity_shift (m p u₀ : ℝ) (hm : 0 < m) :
    (∀ ν a : ℝ, 0 < ν → ν < π / 2 → 0 ≤ a → a < π / 2 →
      HasDerivAt (fun kx : ℝ => ωT ν (kx / 2)) ((1 / 2 : ℝ) * v_g_lat ν a) (2 * a)) ∧
    Tendsto (fun ε : ℝ =>
        (1 / 2 : ℝ) * v_g_lat (ε * m) (ε * (p + m * u₀)) -
        (1 / 2 : ℝ) * v_g_lat (ε * m) (ε * p))
      (𝓝[>] 0)
      (𝓝 ((1 / 2 : ℝ) * ((p + m * u₀) / sqrt (m ^ 2 + (p + m * u₀) ^ 2) -
        p / sqrt (m ^ 2 + p ^ 2)))) ∧
    |(1 / 2 : ℝ) * ((p + m * u₀) / sqrt (m ^ 2 + (p + m * u₀) ^ 2) -
        p / sqrt (m ^ 2 + p ^ 2)) - u₀ / 2|
      ≤ (|(p + m * u₀) / m| ^ 3 + |p / m| ^ 3) / 4 := by
  refine ⟨?_, ?_, ?_⟩
  · intro ν a hν0 hνpi ha0 hapi
    have hderiv := (tower_clock.1 ν a hν0 hνpi ha0 hapi).2.2.2.1
    have hderiv' : HasDerivAt (fun x : ℝ => ωT ν x) (v_g_lat ν a) (2 * a / 2) := by
      simpa [show (2 * a) / 2 = a by ring] using hderiv
    have hhalf : HasDerivAt (fun kx : ℝ => kx / 2) (1 / 2 : ℝ) (2 * a) := by
      simpa using (hasDerivAt_id (2 * a)).div_const (2 : ℝ)
    have hcomp := hderiv'.comp (2 * a) hhalf
    exact hcomp.congr_deriv (by ring)
  · have hlim := (galileo_group_velocity_limit m p u₀ hm).1
    have hlim2 := hlim.const_mul (1 / 2 : ℝ)
    refine hlim2.congr (fun ε => ?_)
    ring
  · have hbd := (galileo_group_velocity_limit m p u₀ hm).2
    have hsplit : (1 / 2 : ℝ) * ((p + m * u₀) / sqrt (m ^ 2 + (p + m * u₀) ^ 2) -
          p / sqrt (m ^ 2 + p ^ 2)) - u₀ / 2 =
        (1 / 2 : ℝ) * (((p + m * u₀) / sqrt (m ^ 2 + (p + m * u₀) ^ 2) -
          p / sqrt (m ^ 2 + p ^ 2)) - u₀) := by
      ring
    rw [hsplit, abs_mul, show |(1 / 2 : ℝ)| = (1 / 2 : ℝ) by norm_num]
    linarith

private lemma quad_shift_3d (a b d ν : ℝ) (u : Fin 3 → ℝ) (hν : ν ≠ 0) :
    ((a + ν * u 0) ^ 2 + (b + ν * u 1) ^ 2 + (d + ν * u 2) ^ 2) / (2 * ν) -
      (a ^ 2 + b ^ 2 + d ^ 2) / (2 * ν) =
      dot ![2 * a, 2 * b, 2 * d] ((1 / 2 : ℝ) • u) + ν * dot u u / 2 := by
  unfold dot
  simp only [Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  field_simp [hν]
  ring

/-- 3D dispersion-derived frequency shift: for unboosted `(a, b, d, ν, ω)` under `H(ε)` and
boosted `(a', b', d', ν, ω') = (a + ν u₀, b + ν u₁, d + ν u₂, ν, ω')` under `H(ε')`, the
frequency difference satisfies `(ω' - ω) = dot k ((1/2) • u) + ν ‖u‖² / 2` up to
`kineticRem + kineticRem'`, and for any candidate velocity `v`, the mismatch with `dot k v`
isolates `dot k ((1/2) • u - v)`. -/
theorem boost_freq_shift_3d (a b d ν ε ε' ω ω' : ℝ) (u : Fin 3 → ℝ)
    (hν : 0 < ν) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hε0' : 0 ≤ ε') (hε1' : ε' ≤ 1)
    (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1) (hcos : WalkDispersion3D (F a b d ν) ω)
    (h1 : |p1 a b d ν| ≤ ε) (h2 : |p2 a b d ν| ≤ ε)
    (h3 : |p3 a b d ν| ≤ ε) (h4 : |p4 a b d ν| ≤ ε)
    (hω0' : 0 ≤ ω') (hω1' : ω' ≤ 1)
    (hcos' : WalkDispersion3D (F (a + ν * u 0) (b + ν * u 1) (d + ν * u 2) ν) ω')
    (h1' : |p1 (a + ν * u 0) (b + ν * u 1) (d + ν * u 2) ν| ≤ ε')
    (h2' : |p2 (a + ν * u 0) (b + ν * u 1) (d + ν * u 2) ν| ≤ ε')
    (h3' : |p3 (a + ν * u 0) (b + ν * u 1) (d + ν * u 2) ν| ≤ ε')
    (h4' : |p4 (a + ν * u 0) (b + ν * u 1) (d + ν * u 2) ν| ≤ ε') :
    |(ω' - ω) - (dot ![2 * a, 2 * b, 2 * d] ((1 / 2 : ℝ) • u) + ν * dot u u / 2)| ≤
      kineticRem ν ε a b d + kineticRem ν ε' (a + ν * u 0) (b + ν * u 1) (d + ν * u 2) ∧
    ∀ v : Fin 3 → ℝ,
      |(ω' - ω) - (dot ![2 * a, 2 * b, 2 * d] v + ν * dot u u / 2)| ≤
        |dot ![2 * a, 2 * b, 2 * d] ((1 / 2 : ℝ) • u - v)| +
          (kineticRem ν ε a b d + kineticRem ν ε' (a + ν * u 0) (b + ν * u 1) (d + ν * u 2)) ∧
      |dot ![2 * a, 2 * b, 2 * d] ((1 / 2 : ℝ) • u - v)| -
          (kineticRem ν ε a b d + kineticRem ν ε' (a + ν * u 0) (b + ν * u 1) (d + ν * u 2)) ≤
        |(ω' - ω) - (dot ![2 * a, 2 * b, 2 * d] v + ν * dot u u / 2)| := by
  have hk := (kinetic_rate_3d a b d ν ε ω hν hε0 hε1 hω0 hω1 hcos h1 h2 h3 h4).2
  have hk' := (kinetic_rate_3d (a + ν * u 0) (b + ν * u 1) (d + ν * u 2) ν ε' ω'
    hν hε0' hε1' hω0' hω1' hcos' h1' h2' h3' h4').2
  have hq := quad_shift_3d a b d ν u hν.ne'
  have hbase : |(ω' - ω) - (dot ![2 * a, 2 * b, 2 * d] ((1 / 2 : ℝ) • u) + ν * dot u u / 2)| ≤
      kineticRem ν ε a b d + kineticRem ν ε' (a + ν * u 0) (b + ν * u 1) (d + ν * u 2) := by
    have hsplit : (ω' - ω) - (dot ![2 * a, 2 * b, 2 * d] ((1 / 2 : ℝ) • u) + ν * dot u u / 2) =
        (ω' - ν - ((a + ν * u 0) ^ 2 + (b + ν * u 1) ^ 2 + (d + ν * u 2) ^ 2) / (2 * ν)) -
          (ω - ν - (a ^ 2 + b ^ 2 + d ^ 2) / (2 * ν)) := by
      linarith [hq]
    rw [hsplit]
    have htri := abs_sub
      (ω' - ν - ((a + ν * u 0) ^ 2 + (b + ν * u 1) ^ 2 + (d + ν * u 2) ^ 2) / (2 * ν))
      (ω - ν - (a ^ 2 + b ^ 2 + d ^ 2) / (2 * ν))
    linarith
  refine ⟨hbase, fun v => ?_⟩
  have hdot : dot ![2 * a, 2 * b, 2 * d] ((1 / 2 : ℝ) • u) - dot ![2 * a, 2 * b, 2 * d] v =
      dot ![2 * a, 2 * b, 2 * d] ((1 / 2 : ℝ) • u - v) := by
    unfold dot
    simp only [Fin.sum_univ_three, Pi.sub_apply]
    ring
  have hrew : (ω' - ω) - (dot ![2 * a, 2 * b, 2 * d] v + ν * dot u u / 2) =
      dot ![2 * a, 2 * b, 2 * d] ((1 / 2 : ℝ) • u - v) +
        ((ω' - ω) - (dot ![2 * a, 2 * b, 2 * d] ((1 / 2 : ℝ) • u) + ν * dot u u / 2)) := by
    linarith [hdot]
  rw [hrew]
  have hadd := abs_add_le (dot ![2 * a, 2 * b, 2 * d] ((1 / 2 : ℝ) • u - v))
    ((ω' - ω) - (dot ![2 * a, 2 * b, 2 * d] ((1 / 2 : ℝ) • u) + ν * dot u u / 2))
  have hrev := abs_add_le
    (dot ![2 * a, 2 * b, 2 * d] ((1 / 2 : ℝ) • u - v) +
      ((ω' - ω) - (dot ![2 * a, 2 * b, 2 * d] ((1 / 2 : ℝ) • u) + ν * dot u u / 2)))
    (-((ω' - ω) - (dot ![2 * a, 2 * b, 2 * d] ((1 / 2 : ℝ) • u) + ν * dot u u / 2)))
  simp only [add_neg_cancel_right, abs_neg] at hrev
  exact ⟨by linarith, by linarith⟩

/-- Uniqueness of the concluded envelope velocity `(1 / 2) • u`: any candidate velocity `v`
that matches the boosted frequency shift `(ω' - ω) - ν ‖u‖² / 2` to within `δ` on three axis
modes `(a₀, 0, 0)`, `(0, b₁, 0)`, `(0, 0, d₂)` must satisfy `|v m - u m / 2| ≤ (δ + rem) / (2 |p_m|)`. -/
theorem envelope_velocity_unique_on_axes (a₀ b₁ d₂ ν ε ε' ω₀ ω₁ ω₂ ω₀' ω₁' ω₂' δ : ℝ)
    (u v : Fin 3 → ℝ)
    (hν : 0 < ν) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hε0' : 0 ≤ ε') (hε1' : ε' ≤ 1)
    (ha₀ : a₀ ≠ 0) (hb₁ : b₁ ≠ 0) (hd₂ : d₂ ≠ 0)
    (h0 : 0 ≤ ω₀ ∧ ω₀ ≤ 1 ∧ cos ω₀ = F a₀ 0 0 ν ∧
          |p1 a₀ 0 0 ν| ≤ ε ∧ |p2 a₀ 0 0 ν| ≤ ε ∧ |p3 a₀ 0 0 ν| ≤ ε ∧ |p4 a₀ 0 0 ν| ≤ ε)
    (h0' : 0 ≤ ω₀' ∧ ω₀' ≤ 1 ∧ cos ω₀' = F (a₀ + ν * u 0) (ν * u 1) (ν * u 2) ν ∧
          |p1 (a₀ + ν * u 0) (ν * u 1) (ν * u 2) ν| ≤ ε' ∧
          |p2 (a₀ + ν * u 0) (ν * u 1) (ν * u 2) ν| ≤ ε' ∧
          |p3 (a₀ + ν * u 0) (ν * u 1) (ν * u 2) ν| ≤ ε' ∧
          |p4 (a₀ + ν * u 0) (ν * u 1) (ν * u 2) ν| ≤ ε')
    (h1 : 0 ≤ ω₁ ∧ ω₁ ≤ 1 ∧ cos ω₁ = F 0 b₁ 0 ν ∧
          |p1 0 b₁ 0 ν| ≤ ε ∧ |p2 0 b₁ 0 ν| ≤ ε ∧ |p3 0 b₁ 0 ν| ≤ ε ∧ |p4 0 b₁ 0 ν| ≤ ε)
    (h1' : 0 ≤ ω₁' ∧ ω₁' ≤ 1 ∧ cos ω₁' = F (ν * u 0) (b₁ + ν * u 1) (ν * u 2) ν ∧
          |p1 (ν * u 0) (b₁ + ν * u 1) (ν * u 2) ν| ≤ ε' ∧
          |p2 (ν * u 0) (b₁ + ν * u 1) (ν * u 2) ν| ≤ ε' ∧
          |p3 (ν * u 0) (b₁ + ν * u 1) (ν * u 2) ν| ≤ ε' ∧
          |p4 (ν * u 0) (b₁ + ν * u 1) (ν * u 2) ν| ≤ ε')
    (h2 : 0 ≤ ω₂ ∧ ω₂ ≤ 1 ∧ cos ω₂ = F 0 0 d₂ ν ∧
          |p1 0 0 d₂ ν| ≤ ε ∧ |p2 0 0 d₂ ν| ≤ ε ∧ |p3 0 0 d₂ ν| ≤ ε ∧ |p4 0 0 d₂ ν| ≤ ε)
    (h2' : 0 ≤ ω₂' ∧ ω₂' ≤ 1 ∧ cos ω₂' = F (ν * u 0) (ν * u 1) (d₂ + ν * u 2) ν ∧
          |p1 (ν * u 0) (ν * u 1) (d₂ + ν * u 2) ν| ≤ ε' ∧
          |p2 (ν * u 0) (ν * u 1) (d₂ + ν * u 2) ν| ≤ ε' ∧
          |p3 (ν * u 0) (ν * u 1) (d₂ + ν * u 2) ν| ≤ ε' ∧
          |p4 (ν * u 0) (ν * u 1) (d₂ + ν * u 2) ν| ≤ ε')
    (hm0 : |(ω₀' - ω₀) - (dot ![2 * a₀, 0, 0] v + ν * dot u u / 2)| ≤ δ)
    (hm1 : |(ω₁' - ω₁) - (dot ![0, 2 * b₁, 0] v + ν * dot u u / 2)| ≤ δ)
    (hm2 : |(ω₂' - ω₂) - (dot ![0, 0, 2 * d₂] v + ν * dot u u / 2)| ≤ δ) :
    |v 0 - u 0 / 2| ≤
        (δ + kineticRem ν ε a₀ 0 0 +
          kineticRem ν ε' (a₀ + ν * u 0) (ν * u 1) (ν * u 2)) / (2 * |a₀|) ∧
    |v 1 - u 1 / 2| ≤
        (δ + kineticRem ν ε 0 b₁ 0 +
          kineticRem ν ε' (ν * u 0) (b₁ + ν * u 1) (ν * u 2)) / (2 * |b₁|) ∧
    |v 2 - u 2 / 2| ≤
        (δ + kineticRem ν ε 0 0 d₂ +
          kineticRem ν ε' (ν * u 0) (ν * u 1) (d₂ + ν * u 2)) / (2 * |d₂|) := by
  have b0 := ((boost_freq_shift_3d a₀ 0 0 ν ε ε' ω₀ ω₀' u hν hε0 hε1 hε0' hε1'
    h0.1 h0.2.1 h0.2.2.1 h0.2.2.2.1 h0.2.2.2.2.1 h0.2.2.2.2.2.1 h0.2.2.2.2.2.2
    h0'.1 h0'.2.1 (by simpa using h0'.2.2.1)
    (by simpa using h0'.2.2.2.1) (by simpa using h0'.2.2.2.2.1)
    (by simpa using h0'.2.2.2.2.2.1) (by simpa using h0'.2.2.2.2.2.2)).2 v).2
  have b1 := ((boost_freq_shift_3d 0 b₁ 0 ν ε ε' ω₁ ω₁' u hν hε0 hε1 hε0' hε1'
    h1.1 h1.2.1 h1.2.2.1 h1.2.2.2.1 h1.2.2.2.2.1 h1.2.2.2.2.2.1 h1.2.2.2.2.2.2
    h1'.1 h1'.2.1 (by simpa using h1'.2.2.1)
    (by simpa using h1'.2.2.2.1) (by simpa using h1'.2.2.2.2.1)
    (by simpa using h1'.2.2.2.2.2.1) (by simpa using h1'.2.2.2.2.2.2)).2 v).2
  have b2 := ((boost_freq_shift_3d 0 0 d₂ ν ε ε' ω₂ ω₂' u hν hε0 hε1 hε0' hε1'
    h2.1 h2.2.1 h2.2.2.1 h2.2.2.2.1 h2.2.2.2.2.1 h2.2.2.2.2.2.1 h2.2.2.2.2.2.2
    h2'.1 h2'.2.1 (by simpa using h2'.2.2.1)
    (by simpa using h2'.2.2.2.1) (by simpa using h2'.2.2.2.2.1)
    (by simpa using h2'.2.2.2.2.2.1) (by simpa using h2'.2.2.2.2.2.2)).2 v).2
  simp only [mul_zero, zero_add] at b0 b1 b2
  have e0 : |dot ![2 * a₀, 0, 0] ((1 / 2 : ℝ) • u - v)| = 2 * |a₀| * |v 0 - u 0 / 2| := by
    have h : dot ![2 * a₀, 0, 0] ((1 / 2 : ℝ) • u - v) = - (2 * a₀ * (v 0 - u 0 / 2)) := by
      unfold dot
      simp [Fin.sum_univ_three]
      ring
    rw [h, abs_neg, abs_mul, abs_mul, show |(2 : ℝ)| = 2 by norm_num]
  have e1 : |dot ![0, 2 * b₁, 0] ((1 / 2 : ℝ) • u - v)| = 2 * |b₁| * |v 1 - u 1 / 2| := by
    have h : dot ![0, 2 * b₁, 0] ((1 / 2 : ℝ) • u - v) = - (2 * b₁ * (v 1 - u 1 / 2)) := by
      unfold dot
      simp [Fin.sum_univ_three]
      ring
    rw [h, abs_neg, abs_mul, abs_mul, show |(2 : ℝ)| = 2 by norm_num]
  have e2 : |dot ![0, 0, 2 * d₂] ((1 / 2 : ℝ) • u - v)| = 2 * |d₂| * |v 2 - u 2 / 2| := by
    have h : dot ![0, 0, 2 * d₂] ((1 / 2 : ℝ) • u - v) = - (2 * d₂ * (v 2 - u 2 / 2)) := by
      unfold dot
      simp [Fin.sum_univ_three]
      ring
    rw [h, abs_neg, abs_mul, abs_mul, show |(2 : ℝ)| = 2 by norm_num]
  refine ⟨?_, ?_, ?_⟩
  · have hpos : 0 < 2 * |a₀| := mul_pos (by norm_num) (abs_pos.mpr ha₀)
    rw [le_div_iff₀ hpos, mul_comm]
    rw [e0] at b0
    linarith
  · have hpos : 0 < 2 * |b₁| := mul_pos (by norm_num) (abs_pos.mpr hb₁)
    rw [le_div_iff₀ hpos, mul_comm]
    rw [e1] at b1
    linarith
  · have hpos : 0 < 2 * |d₂| := mul_pos (by norm_num) (abs_pos.mpr hd₂)
    rw [le_div_iff₀ hpos, mul_comm]
    rw [e2] at b2
    linarith

/-! ### 3. Galilean Envelope Transformation and Exact Remainders -/

private lemma norm_cexp_neg_I_sub_one_sq (θ : ℝ) :
    ‖Complex.exp (-Complex.I * Complex.ofReal θ) - 1‖ ^ 2 = 2 - 2 * cos θ := by
  have hmul : -Complex.I * Complex.ofReal θ = Complex.ofReal (-θ) * Complex.I := by
    push_cast; ring
  rw [hmul, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg,
    Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.add_re, Complex.one_re, Complex.ofReal_re,
    Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im,
    Complex.sub_im, Complex.add_im, Complex.one_im, Complex.mul_im,
    mul_zero, mul_one, sub_zero, add_zero]
  have hpyth := Real.sin_sq_add_cos_sq θ
  nlinarith [hpyth]

private lemma norm_cexp_neg_I_sub_one_le (θ : ℝ) :
    ‖Complex.exp (-Complex.I * Complex.ofReal θ) - 1‖ ≤ |θ| := by
  have hsq : ‖Complex.exp (-Complex.I * Complex.ofReal θ) - 1‖ ^ 2 ≤ |θ| ^ 2 := by
    rw [norm_cexp_neg_I_sub_one_sq, sq_abs]
    linarith [Real.one_sub_sq_div_two_le_cos (x := θ)]
  nlinarith [norm_nonneg (Complex.exp (-Complex.I * Complex.ofReal θ) - 1), abs_nonneg θ]

private lemma norm_cexp_neg_I_sub_one_ge (θ : ℝ) (hθ : |θ| ≤ Real.pi) :
    2 / Real.pi * |θ| ≤ ‖Complex.exp (-Complex.I * Complex.ofReal θ) - 1‖ := by
  have h2sin : ‖Complex.exp (-Complex.I * Complex.ofReal θ) - 1‖ ^ 2 =
      (2 * |sin (θ / 2)|) ^ 2 := by
    rw [norm_cexp_neg_I_sub_one_sq]
    have hcos : cos θ = 1 - 2 * sin (θ / 2) ^ 2 := by
      have := Real.cos_two_mul (θ / 2)
      have hs := Real.sin_sq_add_cos_sq (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at this
      linarith
    rw [hcos, mul_pow, sq_abs]
    ring
  have heq : ‖Complex.exp (-Complex.I * Complex.ofReal θ) - 1‖ = 2 * |sin (θ / 2)| := by
    nlinarith [norm_nonneg (Complex.exp (-Complex.I * Complex.ofReal θ) - 1),
      abs_nonneg (sin (θ / 2))]
  rw [heq]
  have hhalf : |θ / 2| ≤ Real.pi / 2 := by
    rw [abs_div, show |(2 : ℝ)| = 2 by norm_num]
    linarith
  have hms : 2 / Real.pi * |θ / 2| ≤ sin |θ / 2| :=
    Real.mul_le_sin (abs_nonneg _) hhalf
  have hsin_abs : sin |θ / 2| = |sin (θ / 2)| := by
    rcases le_total 0 (θ / 2) with h | h
    · have hle : θ / 2 ≤ Real.pi := by
        have := (abs_le.1 hhalf).2
        linarith [Real.pi_pos]
      rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h hle)]
    · have hneg : |θ / 2| = -(θ / 2) := abs_of_nonpos h
      rw [hneg, Real.sin_neg]
      have hsn : sin (θ / 2) ≤ 0 := by
        have hpos : 0 ≤ -(θ / 2) := by linarith
        have hle : -(θ / 2) ≤ Real.pi := by
          have := (abs_le.1 hhalf).1
          linarith [Real.pi_pos]
        have := Real.sin_nonneg_of_nonneg_of_le_pi hpos hle
        rw [Real.sin_neg] at this
        linarith
      rw [abs_of_nonpos hsn]
  rw [← hsin_abs]
  have hmul : 2 / Real.pi * |θ| = 2 * (2 / Real.pi * |θ / 2|) := by
    rw [abs_div, show |(2 : ℝ)| = 2 by norm_num]
    ring
  linarith

private lemma envelope_galileo_decomp {J : Type*} [Fintype J] (ν : ℝ) (c : J → ℂ)
    (a b d ω ω' : J → ℝ) (u v : Fin 3 → ℝ) (t : ℕ) (x : Fin 3 → ℝ) :
    envelope ν c (fun j => a j + ν * u 0) (fun j => b j + ν * u 1)
        (fun j => d j + ν * u 2) ω' t x -
      galileanPhase ν u t x * envelope ν c a b d ω t (x - (t : ℝ) • v) =
      ∑ j : J, c j * Complex.exp (Complex.I * Complex.ofReal
        (dot ![2 * (a j + ν * u 0), 2 * (b j + ν * u 1), 2 * (d j + ν * u 2)] x -
          (ω j - ν + dot ![2 * a j, 2 * b j, 2 * d j] v + ν * dot u u / 2) * (t : ℝ))) *
        (Complex.exp (-Complex.I * Complex.ofReal
          (((ω' j - ω j) - (dot ![2 * a j, 2 * b j, 2 * d j] v + ν * dot u u / 2)) *
            (t : ℝ))) - 1) := by
  unfold envelope galileanPhase
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have hphase_r :
      (2 * ν * dot u x - (ν * dot u u / 2) * (t : ℝ)) +
        (dot ![2 * a j, 2 * b j, 2 * d j] (x - (t : ℝ) • v) - (ω j - ν) * (t : ℝ)) =
      dot ![2 * (a j + ν * u 0), 2 * (b j + ν * u 1), 2 * (d j + ν * u 2)] x -
        (ω j - ν + dot ![2 * a j, 2 * b j, 2 * d j] v + ν * dot u u / 2) * (t : ℝ) := by
    unfold dot
    simp only [Fin.sum_univ_three, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  have hrhs : Complex.exp (Complex.I * Complex.ofReal (2 * ν * dot u x - (ν * dot u u / 2) * (t : ℝ))) *
      (c j * Complex.exp (Complex.I * Complex.ofReal
        (dot ![2 * a j, 2 * b j, 2 * d j] (x - (t : ℝ) • v) - (ω j - ν) * (t : ℝ)))) =
      c j * Complex.exp (Complex.I * Complex.ofReal
        (dot ![2 * (a j + ν * u 0), 2 * (b j + ν * u 1), 2 * (d j + ν * u 2)] x -
          (ω j - ν + dot ![2 * a j, 2 * b j, 2 * d j] v + ν * dot u u / 2) * (t : ℝ))) := by
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    rw [← mul_add, ← Complex.ofReal_add, hphase_r]
  have hlhs : c j * Complex.exp (Complex.I * Complex.ofReal
      (dot ![2 * (a j + ν * u 0), 2 * (b j + ν * u 1), 2 * (d j + ν * u 2)] x -
        (ω' j - ν) * (t : ℝ))) =
      c j * Complex.exp (Complex.I * Complex.ofReal
        (dot ![2 * (a j + ν * u 0), 2 * (b j + ν * u 1), 2 * (d j + ν * u 2)] x -
          (ω j - ν + dot ![2 * a j, 2 * b j, 2 * d j] v + ν * dot u u / 2) * (t : ℝ))) *
        Complex.exp (-Complex.I * Complex.ofReal
          (((ω' j - ω j) - (dot ![2 * a j, 2 * b j, 2 * d j] v + ν * dot u u / 2)) *
            (t : ℝ))) := by
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [hrhs, hlhs]
  ring

/-- General-velocity Galilean envelope comparison: for ANY velocity `v : Fin 3 → ℝ`, the
discrepancy between the boosted envelope and `galileanPhase ν u t x * envelope(...)(x - t • v)`
is bounded by `t` times the sum of `‖c j‖` times the velocity-mismatch term
`|dot k_j ((1/2) • u - v)|` plus the walk-law kinetic remainders. -/
theorem envelope_galileo_general_v {J : Type*} [Fintype J] (ν ε ε' : ℝ)
    (hν : 0 < ν) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hε0' : 0 ≤ ε') (hε1' : ε' ≤ 1)
    (c : J → ℂ) (a b d ω : J → ℝ) (u : Fin 3 → ℝ) (ω' : J → ℝ)
    (hω0 : ∀ j, 0 ≤ ω j) (hω1 : ∀ j, ω j ≤ 1)
    (hcos : ∀ j, WalkDispersion3D (F (a j) (b j) (d j) ν) (ω j))
    (hH : ∀ j, |p1 (a j) (b j) (d j) ν| ≤ ε ∧ |p2 (a j) (b j) (d j) ν| ≤ ε ∧
               |p3 (a j) (b j) (d j) ν| ≤ ε ∧ |p4 (a j) (b j) (d j) ν| ≤ ε)
    (hω0' : ∀ j, 0 ≤ ω' j) (hω1' : ∀ j, ω' j ≤ 1)
    (hcos' : ∀ j, WalkDispersion3D (F (a j + ν * u 0) (b j + ν * u 1) (d j + ν * u 2) ν) (ω' j))
    (hH' : ∀ j, |p1 (a j + ν * u 0) (b j + ν * u 1) (d j + ν * u 2) ν| ≤ ε' ∧
                |p2 (a j + ν * u 0) (b j + ν * u 1) (d j + ν * u 2) ν| ≤ ε' ∧
                |p3 (a j + ν * u 0) (b j + ν * u 1) (d j + ν * u 2) ν| ≤ ε' ∧
                |p4 (a j + ν * u 0) (b j + ν * u 1) (d j + ν * u 2) ν| ≤ ε')
    (v : Fin 3 → ℝ) (t : ℕ) (x : Fin 3 → ℝ) :
    ‖envelope ν c (fun j => a j + ν * u 0) (fun j => b j + ν * u 1)
        (fun j => d j + ν * u 2) ω' t x -
      galileanPhase ν u t x * envelope ν c a b d ω t (x - (t : ℝ) • v)‖ ≤
      (t : ℝ) * ∑ j : J, ‖c j‖ *
        (|dot ![2 * a j, 2 * b j, 2 * d j] ((1 / 2 : ℝ) • u - v)| +
          kineticRem ν ε (a j) (b j) (d j) +
          kineticRem ν ε' (a j + ν * u 0) (b j + ν * u 1) (d j + ν * u 2)) := by
  rw [envelope_galileo_decomp]
  refine le_trans (norm_sum_le _ _) ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have hphase_norm : ‖Complex.exp (Complex.I * Complex.ofReal
      (dot ![2 * (a j + ν * u 0), 2 * (b j + ν * u 1), 2 * (d j + ν * u 2)] x -
        (ω j - ν + dot ![2 * a j, 2 * b j, 2 * d j] v + ν * dot u u / 2) * (t : ℝ)))‖ = 1 := by
    rw [show Complex.I * Complex.ofReal
        (dot ![2 * (a j + ν * u 0), 2 * (b j + ν * u 1), 2 * (d j + ν * u 2)] x -
          (ω j - ν + dot ![2 * a j, 2 * b j, 2 * d j] v + ν * dot u u / 2) * (t : ℝ)) =
      Complex.ofReal
        (dot ![2 * (a j + ν * u 0), 2 * (b j + ν * u 1), 2 * (d j + ν * u 2)] x -
          (ω j - ν + dot ![2 * a j, 2 * b j, 2 * d j] v + ν * dot u u / 2) * (t : ℝ)) *
        Complex.I by ring]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [norm_mul, norm_mul, hphase_norm, mul_one]
  have hexp := norm_cexp_neg_I_sub_one_le
    (((ω' j - ω j) - (dot ![2 * a j, 2 * b j, 2 * d j] v + ν * dot u u / 2)) * (t : ℝ))
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg t : (0 : ℝ) ≤ (t : ℝ))] at hexp
  obtain ⟨h1, h2, h3, h4⟩ := hH j
  obtain ⟨h1', h2', h3', h4'⟩ := hH' j
  have hshift := ((boost_freq_shift_3d (a j) (b j) (d j) ν ε ε' (ω j) (ω' j) u
    hν hε0 hε1 hε0' hε1' (hω0 j) (hω1 j) (hcos j) h1 h2 h3 h4
    (hω0' j) (hω1' j) (hcos' j) h1' h2' h3' h4').2 v).1
  have hbound : ‖Complex.exp (-Complex.I * Complex.ofReal
      (((ω' j - ω j) - (dot ![2 * a j, 2 * b j, 2 * d j] v + ν * dot u u / 2)) *
        (t : ℝ))) - 1‖ ≤
      (|dot ![2 * a j, 2 * b j, 2 * d j] ((1 / 2 : ℝ) • u - v)| +
        kineticRem ν ε (a j) (b j) (d j) +
        kineticRem ν ε' (a j + ν * u 0) (b j + ν * u 1) (d j + ν * u 2)) * (t : ℝ) := by
    refine le_trans hexp ?_
    exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg t)
  calc ‖c j‖ * ‖Complex.exp (-Complex.I * Complex.ofReal
        (((ω' j - ω j) - (dot ![2 * a j, 2 * b j, 2 * d j] v + ν * dot u u / 2)) *
          (t : ℝ))) - 1‖
      ≤ ‖c j‖ * ((|dot ![2 * a j, 2 * b j, 2 * d j] ((1 / 2 : ℝ) • u - v)| +
          kineticRem ν ε (a j) (b j) (d j) +
          kineticRem ν ε' (a j + ν * u 0) (b j + ν * u 1) (d j + ν * u 2)) * (t : ℝ)) :=
        mul_le_mul_of_nonneg_left hbound (norm_nonneg _)
    _ = (t : ℝ) * (‖c j‖ *
          (|dot ![2 * a j, 2 * b j, 2 * d j] ((1 / 2 : ℝ) • u - v)| +
            kineticRem ν ε (a j) (b j) (d j) +
            kineticRem ν ε' (a j + ν * u 0) (b j + ν * u 1) (d j + ν * u 2))) := by ring

/-- At the concluded velocity `v = (1 / 2 : ℝ) • u`, the `dot k_j ((1 / 2) • u - v)` drift
vanishes identically, leaving only the `O(t * (|p|⁴ / ν³ + ε⁴ / ν + ε⁶ / ν³))` remainder. -/
theorem envelope_galileo_at_concluded_vel {J : Type*} [Fintype J] (ν ε ε' : ℝ)
    (hν : 0 < ν) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hε0' : 0 ≤ ε') (hε1' : ε' ≤ 1)
    (c : J → ℂ) (a b d ω : J → ℝ) (u : Fin 3 → ℝ) (ω' : J → ℝ)
    (hω0 : ∀ j, 0 ≤ ω j) (hω1 : ∀ j, ω j ≤ 1)
    (hcos : ∀ j, WalkDispersion3D (F (a j) (b j) (d j) ν) (ω j))
    (hH : ∀ j, |p1 (a j) (b j) (d j) ν| ≤ ε ∧ |p2 (a j) (b j) (d j) ν| ≤ ε ∧
               |p3 (a j) (b j) (d j) ν| ≤ ε ∧ |p4 (a j) (b j) (d j) ν| ≤ ε)
    (hω0' : ∀ j, 0 ≤ ω' j) (hω1' : ∀ j, ω' j ≤ 1)
    (hcos' : ∀ j, WalkDispersion3D (F (a j + ν * u 0) (b j + ν * u 1) (d j + ν * u 2) ν) (ω' j))
    (hH' : ∀ j, |p1 (a j + ν * u 0) (b j + ν * u 1) (d j + ν * u 2) ν| ≤ ε' ∧
                |p2 (a j + ν * u 0) (b j + ν * u 1) (d j + ν * u 2) ν| ≤ ε' ∧
                |p3 (a j + ν * u 0) (b j + ν * u 1) (d j + ν * u 2) ν| ≤ ε' ∧
                |p4 (a j + ν * u 0) (b j + ν * u 1) (d j + ν * u 2) ν| ≤ ε')
    (t : ℕ) (x : Fin 3 → ℝ) :
    ‖envelope ν c (fun j => a j + ν * u 0) (fun j => b j + ν * u 1)
        (fun j => d j + ν * u 2) ω' t x -
      galileanPhase ν u t x *
        envelope ν c a b d ω t (x - (t : ℝ) • ((1 / 2 : ℝ) • u))‖ ≤
      (t : ℝ) * ∑ j : J, ‖c j‖ *
        (kineticRem ν ε (a j) (b j) (d j) +
          kineticRem ν ε' (a j + ν * u 0) (b j + ν * u 1) (d j + ν * u 2)) := by
  have hg := envelope_galileo_general_v ν ε ε' hν hε0 hε1 hε0' hε1' c a b d ω u ω'
    hω0 hω1 hcos hH hω0' hω1' hcos' hH' ((1 / 2 : ℝ) • u) t x
  simpa [dot] using hg

/-- Single-mode lower bound on the envelope shift: for a single mode at `t = 1` with phase
mismatch in `[-π, π]`, any velocity `v ≠ (1 / 2 : ℝ) • u` incurs a linear error proportional to
`|dot ![2 a₀, 2 b₀, 2 d₀] ((1 / 2) • u - v)|`. -/
theorem envelope_single_mode_velocity_lower_bound (ν ε ε' a₀ b₀ d₀ ω₀ ω₀' : ℝ)
    (c₀ : ℂ) (u v x : Fin 3 → ℝ)
    (hν : 0 < ν) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hε0' : 0 ≤ ε') (hε1' : ε' ≤ 1)
    (hω0 : 0 ≤ ω₀) (hω1 : ω₀ ≤ 1) (hcos : WalkDispersion3D (F a₀ b₀ d₀ ν) ω₀)
    (h1 : |p1 a₀ b₀ d₀ ν| ≤ ε) (h2 : |p2 a₀ b₀ d₀ ν| ≤ ε)
    (h3 : |p3 a₀ b₀ d₀ ν| ≤ ε) (h4 : |p4 a₀ b₀ d₀ ν| ≤ ε)
    (hω0' : 0 ≤ ω₀') (hω1' : ω₀' ≤ 1)
    (hcos' : WalkDispersion3D (F (a₀ + ν * u 0) (b₀ + ν * u 1) (d₀ + ν * u 2) ν) ω₀')
    (h1' : |p1 (a₀ + ν * u 0) (b₀ + ν * u 1) (d₀ + ν * u 2) ν| ≤ ε')
    (h2' : |p2 (a₀ + ν * u 0) (b₀ + ν * u 1) (d₀ + ν * u 2) ν| ≤ ε')
    (h3' : |p3 (a₀ + ν * u 0) (b₀ + ν * u 1) (d₀ + ν * u 2) ν| ≤ ε')
    (h4' : |p4 (a₀ + ν * u 0) (b₀ + ν * u 1) (d₀ + ν * u 2) ν| ≤ ε')
    (hpi : |(ω₀' - ω₀) - (dot ![2 * a₀, 2 * b₀, 2 * d₀] v + ν * dot u u / 2)| ≤ Real.pi) :
    (2 / Real.pi) * ‖c₀‖ *
        (|dot ![2 * a₀, 2 * b₀, 2 * d₀] ((1 / 2 : ℝ) • u - v)| -
          (kineticRem ν ε a₀ b₀ d₀ +
            kineticRem ν ε' (a₀ + ν * u 0) (b₀ + ν * u 1) (d₀ + ν * u 2))) ≤
      ‖envelope ν (fun _ : Unit => c₀) (fun _ => a₀ + ν * u 0)
          (fun _ => b₀ + ν * u 1) (fun _ => d₀ + ν * u 2) (fun _ => ω₀') 1 x -
        galileanPhase ν u 1 x *
          envelope ν (fun _ : Unit => c₀) (fun _ => a₀) (fun _ => b₀)
            (fun _ => d₀) (fun _ => ω₀) 1 (x - (1 : ℝ) • v)‖ := by
  have hdec := envelope_galileo_decomp ν (fun _ : Unit => c₀) (fun _ => a₀) (fun _ => b₀)
    (fun _ => d₀) (fun _ => ω₀) (fun _ => ω₀') u v 1 x
  simp only [Nat.cast_one, mul_one, Finset.univ_unique, PUnit.default_eq_unit,
    Finset.sum_singleton] at hdec ⊢
  rw [hdec]
  have hphase_norm : ‖Complex.exp (Complex.I * Complex.ofReal
      (dot ![2 * (a₀ + ν * u 0), 2 * (b₀ + ν * u 1), 2 * (d₀ + ν * u 2)] x -
        (ω₀ - ν + dot ![2 * a₀, 2 * b₀, 2 * d₀] v + ν * dot u u / 2)))‖ = 1 := by
    rw [show Complex.I * Complex.ofReal
        (dot ![2 * (a₀ + ν * u 0), 2 * (b₀ + ν * u 1), 2 * (d₀ + ν * u 2)] x -
          (ω₀ - ν + dot ![2 * a₀, 2 * b₀, 2 * d₀] v + ν * dot u u / 2)) =
      Complex.ofReal
        (dot ![2 * (a₀ + ν * u 0), 2 * (b₀ + ν * u 1), 2 * (d₀ + ν * u 2)] x -
          (ω₀ - ν + dot ![2 * a₀, 2 * b₀, 2 * d₀] v + ν * dot u u / 2)) * Complex.I by ring]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [norm_mul, norm_mul, hphase_norm, mul_one]
  have hge := norm_cexp_neg_I_sub_one_ge
    ((ω₀' - ω₀) - (dot ![2 * a₀, 2 * b₀, 2 * d₀] v + ν * dot u u / 2)) hpi
  have hlow := ((boost_freq_shift_3d a₀ b₀ d₀ ν ε ε' ω₀ ω₀' u
    hν hε0 hε1 hε0' hε1' hω0 hω1 hcos h1 h2 h3 h4 hω0' hω1' hcos' h1' h2' h3' h4').2 v).2
  have h2pi_pos : 0 ≤ (2 / Real.pi) := by positivity
  calc (2 / Real.pi) * ‖c₀‖ *
        (|dot ![2 * a₀, 2 * b₀, 2 * d₀] ((1 / 2 : ℝ) • u - v)| -
          (kineticRem ν ε a₀ b₀ d₀ +
            kineticRem ν ε' (a₀ + ν * u 0) (b₀ + ν * u 1) (d₀ + ν * u 2)))
      = ‖c₀‖ * (2 / Real.pi *
          (|dot ![2 * a₀, 2 * b₀, 2 * d₀] ((1 / 2 : ℝ) • u - v)| -
            (kineticRem ν ε a₀ b₀ d₀ +
              kineticRem ν ε' (a₀ + ν * u 0) (b₀ + ν * u 1) (d₀ + ν * u 2)))) := by ring
    _ ≤ ‖c₀‖ * (2 / Real.pi * |(ω₀' - ω₀) - (dot ![2 * a₀, 2 * b₀, 2 * d₀] v + ν * dot u u / 2)|) := by
        gcongr
    _ ≤ ‖c₀‖ * ‖Complex.exp (-Complex.I * Complex.ofReal
          ((ω₀' - ω₀) - (dot ![2 * a₀, 2 * b₀, 2 * d₀] v + ν * dot u u / 2))) - 1‖ := by
        gcongr

private lemma abs_p_le_sum_3d (a b d ν : ℝ) :
    |p1 a b d ν| ≤ |a| + |b| + |d| + |ν| ∧
    |p2 a b d ν| ≤ |a| + |b| + |d| + |ν| ∧
    |p3 a b d ν| ≤ |a| + |b| + |d| + |ν| ∧
    |p4 a b d ν| ≤ |a| + |b| + |d| + |ν| := by
  unfold p1 p2 p3 p4
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (rw [abs_le]; constructor <;>
      cases abs_cases a <;> cases abs_cases b <;> cases abs_cases d <;> cases abs_cases ν <;>
      linarith)

/-- Continuum scaling of the Galilean envelope discrepancy at
`(a j, b j, d j, ν) = (ε px j, ε py j, ε pz j, ε m)` and continuum time `τ = ε t`:
separates the relativistic quartic `(|p_j|⁴ + |p'_j|⁴) / (8 m³)` correction from the
`O(ε²)` lattice discretization error. -/
theorem galileo_scaling_envelope {J : Type*} [Fintype J] (m M ε : ℝ)
    (hm : 0 < m) (hM : 0 < M) (hε : 0 < ε) (hεM : ε * M ≤ 1)
    (c : J → ℂ) (px py pz ω ω' : J → ℝ) (u : Fin 3 → ℝ)
    (hS : ∀ j, |px j| + |py j| + |pz j| + |m| ≤ M)
    (hS' : ∀ j, |px j + m * u 0| + |py j + m * u 1| + |pz j + m * u 2| + |m| ≤ M)
    (hω0 : ∀ j, 0 ≤ ω j) (hω1 : ∀ j, ω j ≤ 1)
    (hcos : ∀ j, WalkDispersion3D (F (ε * px j) (ε * py j) (ε * pz j) (ε * m)) (ω j))
    (hω0' : ∀ j, 0 ≤ ω' j) (hω1' : ∀ j, ω' j ≤ 1)
    (hcos' : ∀ j, WalkDispersion3D
      (F (ε * (px j + m * u 0)) (ε * (py j + m * u 1)) (ε * (pz j + m * u 2)) (ε * m)) (ω' j))
    (t : ℕ) (x : Fin 3 → ℝ) :
    ‖envelope (ε * m) c
        (fun j => ε * px j + (ε * m) * u 0)
        (fun j => ε * py j + (ε * m) * u 1)
        (fun j => ε * pz j + (ε * m) * u 2) ω' t x -
      galileanPhase (ε * m) u t x *
        envelope (ε * m) c (fun j => ε * px j) (fun j => ε * py j) (fun j => ε * pz j)
          ω t (x - (t : ℝ) • ((1 / 2 : ℝ) • u))‖ ≤
      (ε * (t : ℝ)) * ∑ j : J, ‖c j‖ *
        ((px j ^ 2 + py j ^ 2 + pz j ^ 2) ^ 2 / (8 * m ^ 3) +
          ((px j + m * u 0) ^ 2 + (py j + m * u 1) ^ 2 + (pz j + m * u 2) ^ 2) ^ 2 /
            (8 * m ^ 3) +
          ε ^ 2 * (2 * M ^ 4 / (5 * m) + M ^ 6 / (10 * m ^ 3))) := by
  have hν0 : 0 < ε * m := mul_pos hε hm
  have hε0 : 0 ≤ ε * M := by positivity
  have hsc : ∀ x y z : ℝ, |x| + |y| + |z| + |m| ≤ M →
      |p1 (ε * x) (ε * y) (ε * z) (ε * m)| ≤ ε * M ∧
      |p2 (ε * x) (ε * y) (ε * z) (ε * m)| ≤ ε * M ∧
      |p3 (ε * x) (ε * y) (ε * z) (ε * m)| ≤ ε * M ∧
      |p4 (ε * x) (ε * y) (ε * z) (ε * m)| ≤ ε * M := by
    intro x y z hxyz
    have hp := abs_p_le_sum_3d x y z m
    have hs1 : p1 (ε * x) (ε * y) (ε * z) (ε * m) = ε * p1 x y z m := by unfold p1; ring
    have hs2 : p2 (ε * x) (ε * y) (ε * z) (ε * m) = ε * p2 x y z m := by unfold p2; ring
    have hs3 : p3 (ε * x) (ε * y) (ε * z) (ε * m) = ε * p3 x y z m := by unfold p3; ring
    have hs4 : p4 (ε * x) (ε * y) (ε * z) (ε * m) = ε * p4 x y z m := by unfold p4; ring
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hs1, abs_mul, abs_of_pos hε]
      exact mul_le_mul_of_nonneg_left (le_trans hp.1 hxyz) hε.le
    · rw [hs2, abs_mul, abs_of_pos hε]
      exact mul_le_mul_of_nonneg_left (le_trans hp.2.1 hxyz) hε.le
    · rw [hs3, abs_mul, abs_of_pos hε]
      exact mul_le_mul_of_nonneg_left (le_trans hp.2.2.1 hxyz) hε.le
    · rw [hs4, abs_mul, abs_of_pos hε]
      exact mul_le_mul_of_nonneg_left (le_trans hp.2.2.2 hxyz) hε.le
  have hH : ∀ j,
      |p1 (ε * px j) (ε * py j) (ε * pz j) (ε * m)| ≤ ε * M ∧
      |p2 (ε * px j) (ε * py j) (ε * pz j) (ε * m)| ≤ ε * M ∧
      |p3 (ε * px j) (ε * py j) (ε * pz j) (ε * m)| ≤ ε * M ∧
      |p4 (ε * px j) (ε * py j) (ε * pz j) (ε * m)| ≤ ε * M :=
    fun j => hsc (px j) (py j) (pz j) (hS j)
  have hshift1 : ∀ j, ε * px j + ε * m * u 0 = ε * (px j + m * u 0) := fun j => by ring
  have hshift2 : ∀ j, ε * py j + ε * m * u 1 = ε * (py j + m * u 1) := fun j => by ring
  have hshift3 : ∀ j, ε * pz j + ε * m * u 2 = ε * (pz j + m * u 2) := fun j => by ring
  have hcos'' : ∀ j, cos (ω' j) =
      F (ε * px j + ε * m * u 0) (ε * py j + ε * m * u 1) (ε * pz j + ε * m * u 2) (ε * m) := by
    intro j
    rw [hshift1, hshift2, hshift3]
    exact hcos' j
  have hH' : ∀ j,
      |p1 (ε * px j + ε * m * u 0) (ε * py j + ε * m * u 1)
          (ε * pz j + ε * m * u 2) (ε * m)| ≤ ε * M ∧
      |p2 (ε * px j + ε * m * u 0) (ε * py j + ε * m * u 1)
          (ε * pz j + ε * m * u 2) (ε * m)| ≤ ε * M ∧
      |p3 (ε * px j + ε * m * u 0) (ε * py j + ε * m * u 1)
          (ε * pz j + ε * m * u 2) (ε * m)| ≤ ε * M ∧
      |p4 (ε * px j + ε * m * u 0) (ε * py j + ε * m * u 1)
          (ε * pz j + ε * m * u 2) (ε * m)| ≤ ε * M := by
    intro j
    rw [hshift1, hshift2, hshift3]
    exact hsc (px j + m * u 0) (py j + m * u 1) (pz j + m * u 2) (hS' j)
  have hg := envelope_galileo_at_concluded_vel (ε * m) (ε * M) (ε * M) hν0 hε0 hεM hε0 hεM
    c (fun j => ε * px j) (fun j => ε * py j) (fun j => ε * pz j) ω u ω'
    hω0 hω1 hcos hH hω0' hω1' hcos'' hH' t x
  refine le_trans hg ?_
  have hrhs : (ε * (t : ℝ)) * ∑ j : J, ‖c j‖ *
        ((px j ^ 2 + py j ^ 2 + pz j ^ 2) ^ 2 / (8 * m ^ 3) +
          ((px j + m * u 0) ^ 2 + (py j + m * u 1) ^ 2 + (pz j + m * u 2) ^ 2) ^ 2 /
            (8 * m ^ 3) +
          ε ^ 2 * (2 * M ^ 4 / (5 * m) + M ^ 6 / (10 * m ^ 3))) =
      (t : ℝ) * ∑ j : J, ‖c j‖ *
        (kineticRem (ε * m) (ε * M) (ε * px j) (ε * py j) (ε * pz j) +
          kineticRem (ε * m) (ε * M) (ε * px j + ε * m * u 0)
            (ε * py j + ε * m * u 1) (ε * pz j + ε * m * u 2)) := by
    rw [show ε * (t : ℝ) = (t : ℝ) * ε by ring, mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [hshift1, hshift2, hshift3]
    unfold kineticRem
    have hm0 : m ≠ 0 := hm.ne'
    have hε0' : ε ≠ 0 := hε.ne'
    have hterm : ε * ((px j ^ 2 + py j ^ 2 + pz j ^ 2) ^ 2 / (8 * m ^ 3) +
          ((px j + m * u 0) ^ 2 + (py j + m * u 1) ^ 2 + (pz j + m * u 2) ^ 2) ^ 2 /
            (8 * m ^ 3) +
          ε ^ 2 * (2 * M ^ 4 / (5 * m) + M ^ 6 / (10 * m ^ 3))) =
        (((ε * px j) ^ 2 + (ε * py j) ^ 2 + (ε * pz j) ^ 2) ^ 2 / (8 * (ε * m) ^ 3) +
          1 / 5 * (ε * M) ^ 4 / (ε * m) + 1 / 20 * (ε * M) ^ 6 / (ε * m) ^ 3) +
        (((ε * (px j + m * u 0)) ^ 2 + (ε * (py j + m * u 1)) ^ 2 +
          (ε * (pz j + m * u 2)) ^ 2) ^ 2 / (8 * (ε * m) ^ 3) +
          1 / 5 * (ε * M) ^ 4 / (ε * m) + 1 / 20 * (ε * M) ^ 6 / (ε * m) ^ 3) := by
      field_simp [hm0, hε0']
      ring
    rw [← hterm]
    ring
  rw [hrhs]

/-! ### 4. Collecting Theorem (`CRY-173`) -/

/-- **CRY-173 (Galileo on the rule):**
For any finite superposition `p = walkPacket ν c a b d ω` of slow walk modes under `H(ε)`
(`cos (ω j) = F (a j) (b j) (d j) ν`, `ω j ∈ [0, 1]`, `|pᵢ| ≤ ε ≤ 1`, `ν > 0`) and any
boosted superposition `p' = walkPacket ν c a' b' d' ω'` with momenta shifted by `ν u`
(`a' j = a j + ν u₀`, `b' j = b j + ν u₁`, `d' j = d j + ν u₂`) and frequencies `ω'` obeying the
walk law under `H(ε')`:
1. Both `p` and `p'` solve `DispersionFromRule.Rule` **exactly**.
2. On `ℕ × (Fin 4 → ℤ)`, both `p` and `p'` equal `Re (exp(-i ν (Tt v + t)) * envelope ... (xx v))`.
3. By `kinetic_rate_3d`, the walk dispersion determines the mode-wise frequency shift
   `ω' j - ω j = dot k_j ((1/2) • u) + ν ‖u‖² / 2` up to `kineticRem ν ε ... + kineticRem ν ε' ...`,
   concluding the envelope velocity `(1 / 2 : ℝ) • u` (half a cube side per tick per unit `u`).
4. For any velocity `v : Fin 3 → ℝ`, the envelope discrepancy is bounded by
   `t * ∑ j, ‖c j‖ * (|dot k_j ((1/2) • u - v)| + kineticRem_j + kineticRem'_j)`.
5. At the concluded velocity `v = (1 / 2 : ℝ) • u`, the boosted envelope equals
   `exp(i (2 ν (u · x) - ½ ν ‖u‖² t)) * ψ(t, x - t • ((1 / 2) • u))` up to the explicit
   `O(t * (|p|⁴ / ν³ + ε⁴ / ν + ε⁶ / ν³))` remainder. -/
theorem galileo_on_the_rule {J : Type*} [Fintype J] (ν ε ε' : ℝ)
    (hν : 0 < ν) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hε0' : 0 ≤ ε') (hε1' : ε' ≤ 1)
    (c : J → ℂ) (a b d ω : J → ℝ) (u : Fin 3 → ℝ) (ω' : J → ℝ)
    (hω0 : ∀ j, 0 ≤ ω j) (hω1 : ∀ j, ω j ≤ 1)
    (hcos : ∀ j, WalkDispersion3D (F (a j) (b j) (d j) ν) (ω j))
    (hH : ∀ j, |p1 (a j) (b j) (d j) ν| ≤ ε ∧ |p2 (a j) (b j) (d j) ν| ≤ ε ∧
               |p3 (a j) (b j) (d j) ν| ≤ ε ∧ |p4 (a j) (b j) (d j) ν| ≤ ε)
    (hω0' : ∀ j, 0 ≤ ω' j) (hω1' : ∀ j, ω' j ≤ 1)
    (hcos' : ∀ j, WalkDispersion3D (F (a j + ν * u 0) (b j + ν * u 1) (d j + ν * u 2) ν) (ω' j))
    (hH' : ∀ j, |p1 (a j + ν * u 0) (b j + ν * u 1) (d j + ν * u 2) ν| ≤ ε' ∧
                |p2 (a j + ν * u 0) (b j + ν * u 1) (d j + ν * u 2) ν| ≤ ε' ∧
                |p3 (a j + ν * u 0) (b j + ν * u 1) (d j + ν * u 2) ν| ≤ ε' ∧
                |p4 (a j + ν * u 0) (b j + ν * u 1) (d j + ν * u 2) ν| ≤ ε') :
    let a' : J → ℝ := fun j => a j + ν * u 0
    let b' : J → ℝ := fun j => b j + ν * u 1
    let d' : J → ℝ := fun j => d j + ν * u 2
    let p := walkPacket ν c a b d ω
    let p' := walkPacket ν c a' b' d' ω'
    let ψ := envelope ν c a b d ω
    let ψ' := envelope ν c a' b' d' ω'
    (Rule p ∧ Rule p') ∧
    ((∀ (t : ℕ) (v : Fin 4 → ℤ),
        p (t : ℤ) v = (Complex.exp (-Complex.I * Complex.ofReal (ν * (Tt v + (t : ℝ)))) *
          ψ t (xx v)).re) ∧
     (∀ (t : ℕ) (v : Fin 4 → ℤ),
        p' (t : ℤ) v = (Complex.exp (-Complex.I * Complex.ofReal (ν * (Tt v + (t : ℝ)))) *
          ψ' t (xx v)).re)) ∧
    (∀ j : J,
      |(ω' j - ω j) - (dot ![2 * a j, 2 * b j, 2 * d j] ((1 / 2 : ℝ) • u) + ν * dot u u / 2)| ≤
        kineticRem ν ε (a j) (b j) (d j) + kineticRem ν ε' (a' j) (b' j) (d' j)) ∧
    (∀ (v : Fin 3 → ℝ) (t : ℕ) (x : Fin 3 → ℝ),
      ‖ψ' t x - galileanPhase ν u t x * ψ t (x - (t : ℝ) • v)‖ ≤
        (t : ℝ) * ∑ j : J, ‖c j‖ *
          (|dot ![2 * a j, 2 * b j, 2 * d j] ((1 / 2 : ℝ) • u - v)| +
            kineticRem ν ε (a j) (b j) (d j) + kineticRem ν ε' (a' j) (b' j) (d' j))) ∧
    (∀ (t : ℕ) (x : Fin 3 → ℝ),
      ‖ψ' t x - galileanPhase ν u t x * ψ t (x - (t : ℝ) • ((1 / 2 : ℝ) • u))‖ ≤
        (t : ℝ) * ∑ j : J, ‖c j‖ *
          (kineticRem ν ε (a j) (b j) (d j) + kineticRem ν ε' (a' j) (b' j) (d' j))) := by
  refine ⟨⟨walkPacket_obeys_rule ν c a b d ω hcos,
      boosted_walkPacket_obeys_rule ν c a b d u ω' hcos'⟩,
    ⟨fun t v => walkPacket_eq_re_envelope ν c a b d ω t v,
      fun t v => walkPacket_eq_re_envelope ν c _ _ _ ω' t v⟩, ?_, ?_, ?_⟩
  · intro j
    obtain ⟨h1, h2, h3, h4⟩ := hH j
    obtain ⟨h1', h2', h3', h4'⟩ := hH' j
    exact (boost_freq_shift_3d (a j) (b j) (d j) ν ε ε' (ω j) (ω' j) u
      hν hε0 hε1 hε0' hε1' (hω0 j) (hω1 j) (hcos j) h1 h2 h3 h4
      (hω0' j) (hω1' j) (hcos' j) h1' h2' h3' h4').1
  · intro v t x
    exact envelope_galileo_general_v ν ε ε' hν hε0 hε1 hε0' hε1' c a b d ω u ω'
      hω0 hω1 hcos hH hω0' hω1' hcos' hH' v t x
  · intro t x
    exact envelope_galileo_at_concluded_vel ν ε ε' hν hε0 hε1 hε0' hε1' c a b d ω u ω'
      hω0 hω1 hcos hH hω0' hω1' hcos' hH' t x

end Reached.GalileoOnTheRule

#print axioms Reached.GalileoOnTheRule.galileo_on_the_rule
