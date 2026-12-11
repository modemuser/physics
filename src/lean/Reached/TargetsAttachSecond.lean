import Mathlib
import Physics.PutIns
import Physics.SpaceTime.WalkOnLinksLaw
import Physics.SpaceTime.WalkLawRates
import Physics.SpaceTime.DispersionFromRule
import Reached.TargetsAttachFirst

/-!
# Second attachment of parked targets to the model's walk law

**Records:** CRY-145, CRY-595, CRY-598, CRY-599, CRY-600, CRY-601
**Shows:**
- Box CRY-145 (`E = mc²`), the missing rates: `energy_rate` (`|ω² - E_rel(ν,1,(a,b,c))²| ≤ (2/5) ε⁴`, the target's notation), `mass_shell_rate` (`|ω² - |k|²/4 - ν²| ≤ (2/5) ε⁴`), `rest_energy` (`ω = ν`, exactly, from `Targets target First`), `scaling_rate_E_rel` / `scaling_tendsto_E_rel` (the continuum limit `ω_ε²/ε² →.
- Box CRY-094 / analogue of CRY-168 (a Lorentz defect on a net), quantified: `boost_invariant` (an `x`-boost with `c = 1/2`, `ω' = ch η ω + sh η a`, `a' = sh η ω + ch η a`, keeps `ω² - a²` exactly), `mass_shell_defect` (two walk states of one mass have mass-shell invariants that differ by at most `(4/5) ε⁴`),.
- Box CRY-101 (Planck's constant), the scale-breaking half: `F_periodic_*` (`F` is `2π`-periodic in each of `a, b, c, ν`), `F_add_pi` (a shift by `π` flips the sign of `F`), `F_period_nu` (a period of `F` in `ν` at rest is a whole multiple of `2π`: the unit of turn is built into the law), `ωT_not_homogeneous` (the walk.
- Box CRY-173 (Galileo's inertia), for waves: `Rule_shift` (time-translation invariance of the rule), `Rule_add`, `Rule_smul` (linearity), `free_wave_keeps_momentum` (the travelling wave with fixed link momenta `P` solves the rule at every tick, and its profile at tick `t + s` is that at tick `t` with the phase advanced.
**Does not show:**
- That the model's walk has this dispersion is now a theorem about the rule in time (`Reached/DispersionFromRule`, `Reached/ChainOnTheBox`); that states with these momenta exist is separate (`PlaneWaveStates`, being written). `ν` as mass and the tick as coordinate time are readings.
**Rests on:** WalkDispersion3D
-/

namespace Reached.TargetsAttachSecond

open Real Filter Topology Physics.PutIns
open Physics.SpaceTime.WalkOnLinksLaw
open Physics.SpaceTime.WalkLawRates
open Reached.SpecialRelativity
open Physics.SpaceTime.DispersionFromRule
open Reached.TargetsAttachFirst
open Physics.SpaceTime.Core

/-! ### CRY-145: rates -/

lemma E_rel_sq (a b c ν : ℝ) :
    E_rel ν 1 ![a, b, c] ^ 2 = ν ^ 2 + (a ^ 2 + b ^ 2 + c ^ 2) := by
  unfold E_rel
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  rw [sq_sqrt (by positivity)]; ring

theorem energy_rate (a b c ν ε ω : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1)
    (hcos : WalkDispersion3D (F a b c ν) ω)
    (h1 : |p1 a b c ν| ≤ ε) (h2 : |p2 a b c ν| ≤ ε) (h3 : |p3 a b c ν| ≤ ε)
    (h4 : |p4 a b c ν| ≤ ε) :
    |ω ^ 2 - E_rel ν 1 ![a, b, c] ^ 2| ≤ 2 / 5 * ε ^ 4 := by
  rw [E_rel_sq]; exact rate a b c ν ε ω hε0 hε1 hω0 hω1 hcos h1 h2 h3 h4

/-- Mass shell: `ω² - |k|²/4 → ν²`, with `k = 2(a,b,c)`. -/
theorem mass_shell_rate (a b c ν ε ω : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hω0 : 0 ≤ ω)
    (hω1 : ω ≤ 1) (hcos : WalkDispersion3D (F a b c ν) ω)
    (h1 : |p1 a b c ν| ≤ ε) (h2 : |p2 a b c ν| ≤ ε) (h3 : |p3 a b c ν| ≤ ε)
    (h4 : |p4 a b c ν| ≤ ε) :
    |(ω ^ 2 - ((2 * a) ^ 2 + (2 * b) ^ 2 + (2 * c) ^ 2) / 4) - ν ^ 2| ≤ 2 / 5 * ε ^ 4 := by
  have r := rate a b c ν ε ω hε0 hε1 hω0 hω1 hcos h1 h2 h3 h4
  have e : (ω ^ 2 - ((2 * a) ^ 2 + (2 * b) ^ 2 + (2 * c) ^ 2) / 4) - ν ^ 2
      = ω ^ 2 - (ν ^ 2 + (a ^ 2 + b ^ 2 + c ^ 2)) := by ring
  rw [e]; exact r

theorem scaling_rate_E_rel (a b c ν M : ℝ) (hM : 0 < M) (hS : |a| + |b| + |c| + |ν| ≤ M)
    (ω : ℝ → ℝ) (hω0 : ∀ ε, 0 < ε → ε ≤ 1 / M → 0 ≤ ω ε)
    (hω1 : ∀ ε, 0 < ε → ε ≤ 1 / M → ω ε ≤ 1)
    (hcos : ∀ ε, 0 < ε → ε ≤ 1 / M → cos (ω ε) = F (ε * a) (ε * b) (ε * c) (ε * ν))
    (ε : ℝ) (hε : 0 < ε) (hεM : ε ≤ 1 / M) :
    |ω ε ^ 2 / ε ^ 2 - E_rel ν 1 ![a, b, c] ^ 2| ≤ 2 / 5 * M ^ 4 * ε ^ 2 := by
  rw [E_rel_sq]; exact scaling_rate a b c ν M hM hS ω hω0 hω1 hcos ε hε hεM

theorem scaling_tendsto_E_rel (a b c ν M : ℝ) (hM : 0 < M) (hS : |a| + |b| + |c| + |ν| ≤ M)
    (ω : ℝ → ℝ) (hω0 : ∀ ε, 0 < ε → ε ≤ 1 / M → 0 ≤ ω ε)
    (hω1 : ∀ ε, 0 < ε → ε ≤ 1 / M → ω ε ≤ 1)
    (hcos : ∀ ε, 0 < ε → ε ≤ 1 / M → cos (ω ε) = F (ε * a) (ε * b) (ε * c) (ε * ν)) :
    Tendsto (fun ε => ω ε ^ 2 / ε ^ 2) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (E_rel ν 1 ![a, b, c] ^ 2)) := by
  rw [E_rel_sq]; exact scaling_tendsto a b c ν M hM hS ω hω0 hω1 hcos

/-! ### CRY-094 / CRY-168: a quantified Lorentz defect -/

/-- The `x`-boost with `c = 1/2` (energy `ω`, momentum half-angle `a`). -/
theorem boost_invariant (η ω a : ℝ) :
    (cosh η * ω + sinh η * a) ^ 2 - (sinh η * ω + cosh η * a) ^ 2 = ω ^ 2 - a ^ 2 := by
  have := cosh_sq η
  nlinarith [this]

theorem mass_shell_defect (a b c a' b' c' ν ε ω ω' : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1) (hcos : WalkDispersion3D (F a b c ν) ω)
    (h1 : |p1 a b c ν| ≤ ε) (h2 : |p2 a b c ν| ≤ ε) (h3 : |p3 a b c ν| ≤ ε)
    (h4 : |p4 a b c ν| ≤ ε)
    (hω0' : 0 ≤ ω') (hω1' : ω' ≤ 1) (hcos' : WalkDispersion3D (F a' b' c' ν) ω')
    (h1' : |p1 a' b' c' ν| ≤ ε) (h2' : |p2 a' b' c' ν| ≤ ε) (h3' : |p3 a' b' c' ν| ≤ ε)
    (h4' : |p4 a' b' c' ν| ≤ ε) :
    |(ω ^ 2 - (a ^ 2 + b ^ 2 + c ^ 2)) - (ω' ^ 2 - (a' ^ 2 + b' ^ 2 + c' ^ 2))|
      ≤ 4 / 5 * ε ^ 4 := by
  have r := rate a b c ν ε ω hε0 hε1 hω0 hω1 hcos h1 h2 h3 h4
  have r' := rate a' b' c' ν ε ω' hε0 hε1 hω0' hω1' hcos' h1' h2' h3' h4'
  rw [abs_le] at *
  constructor <;> linarith [r.1, r.2, r'.1, r'.2]

/-- A state and its `x`-boost (same `b, c`) that are both walk states under `H(ε)`: the masses
squared differ by at most `(4/5) ε⁴`; an exactly Lorentz-invariant law would give 0. -/
theorem boost_defect (a b c ν ν' ε ω ω' η : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1) (hcos : WalkDispersion3D (F a b c ν) ω)
    (h1 : |p1 a b c ν| ≤ ε) (h2 : |p2 a b c ν| ≤ ε) (h3 : |p3 a b c ν| ≤ ε)
    (h4 : |p4 a b c ν| ≤ ε)
    (hω0' : 0 ≤ ω') (hω1' : ω' ≤ 1)
    (hb : ω' = cosh η * ω + sinh η * a)
    (hcos' : WalkDispersion3D (F (sinh η * ω + cosh η * a) b c ν') ω')
    (h1' : |p1 (sinh η * ω + cosh η * a) b c ν'| ≤ ε)
    (h2' : |p2 (sinh η * ω + cosh η * a) b c ν'| ≤ ε)
    (h3' : |p3 (sinh η * ω + cosh η * a) b c ν'| ≤ ε)
    (h4' : |p4 (sinh η * ω + cosh η * a) b c ν'| ≤ ε) :
    |ν' ^ 2 - ν ^ 2| ≤ 4 / 5 * ε ^ 4 := by
  have r := rate a b c ν ε ω hε0 hε1 hω0 hω1 hcos h1 h2 h3 h4
  have r' := rate _ b c ν' ε ω' hε0 hε1 hω0' hω1' hcos' h1' h2' h3' h4'
  have hi := boost_invariant η ω a
  rw [← hb] at hi
  rw [abs_le] at *
  constructor <;> nlinarith [r.1, r.2, r'.1, r'.2]

/-! ### CRY-101: the unit of turn -/

theorem F_periodic_a (a b c ν : ℝ) : F (a + 2 * π) b c ν = F a b c ν := by
  unfold F p1 p2 p3 p4
  have e : ∀ x : ℝ, cos (x + 2 * π) = cos x := fun x => cos_add_two_pi x
  have e' : ∀ x : ℝ, cos (x - 2 * π) = cos x := fun x => cos_sub_two_pi x
  rw [show a + 2 * π + b + c - ν = (a + b + c - ν) + 2 * π by ring,
    show a + 2 * π - b - c - ν = (a - b - c - ν) + 2 * π by ring,
    show -(a + 2 * π) + b - c - ν = (-a + b - c - ν) - 2 * π by ring,
    show -(a + 2 * π) - b + c - ν = (-a - b + c - ν) - 2 * π by ring, e, e, e', e']

theorem F_periodic_b (a b c ν : ℝ) : F a (b + 2 * π) c ν = F a b c ν := by
  unfold F p1 p2 p3 p4
  rw [show a + (b + 2 * π) + c - ν = (a + b + c - ν) + 2 * π by ring,
    show a - (b + 2 * π) - c - ν = (a - b - c - ν) - 2 * π by ring,
    show -a + (b + 2 * π) - c - ν = (-a + b - c - ν) + 2 * π by ring,
    show -a - (b + 2 * π) + c - ν = (-a - b + c - ν) - 2 * π by ring,
    cos_add_two_pi, cos_sub_two_pi, cos_add_two_pi, cos_sub_two_pi]

theorem F_periodic_c (a b c ν : ℝ) : F a b (c + 2 * π) ν = F a b c ν := by
  unfold F p1 p2 p3 p4
  rw [show a + b + (c + 2 * π) - ν = (a + b + c - ν) + 2 * π by ring,
    show a - b - (c + 2 * π) - ν = (a - b - c - ν) - 2 * π by ring,
    show -a + b - (c + 2 * π) - ν = (-a + b - c - ν) - 2 * π by ring,
    show -a - b + (c + 2 * π) - ν = (-a - b + c - ν) + 2 * π by ring,
    cos_add_two_pi, cos_sub_two_pi, cos_sub_two_pi, cos_add_two_pi]

theorem F_periodic_nu (a b c ν : ℝ) : F a b c (ν + 2 * π) = F a b c ν := by
  unfold F p1 p2 p3 p4
  rw [show a + b + c - (ν + 2 * π) = (a + b + c - ν) - 2 * π by ring,
    show a - b - c - (ν + 2 * π) = (a - b - c - ν) - 2 * π by ring,
    show -a + b - c - (ν + 2 * π) = (-a + b - c - ν) - 2 * π by ring,
    show -a - b + c - (ν + 2 * π) = (-a - b + c - ν) - 2 * π by ring,
    cos_sub_two_pi, cos_sub_two_pi, cos_sub_two_pi, cos_sub_two_pi]

/-- A half turn flips the sign of `F`, so `π` is not a period. -/
theorem F_add_pi (a b c ν : ℝ) : F a b c (ν + π) = - F a b c ν := by
  unfold F p1 p2 p3 p4
  rw [show a + b + c - (ν + π) = (a + b + c - ν) - π by ring,
    show a - b - c - (ν + π) = (a - b - c - ν) - π by ring,
    show -a + b - c - (ν + π) = (-a + b - c - ν) - π by ring,
    show -a - b + c - (ν + π) = (-a - b + c - ν) - π by ring,
    cos_sub_pi, cos_sub_pi, cos_sub_pi, cos_sub_pi]
  ring

theorem F_not_period_pi : ¬ ∀ ν : ℝ, F 0 0 0 (ν + π) = F 0 0 0 ν := by
  intro h
  have := h 0
  rw [F_add_pi, rest_F] at this
  simp only [cos_zero] at this
  norm_num at this

/-- At rest, any period of `F` in `ν` is a whole number of full turns. -/
theorem F_period_nu (T : ℝ) (h : ∀ ν : ℝ, F 0 0 0 (ν + T) = F 0 0 0 ν) :
    ∃ n : ℤ, T = n * (2 * π) := by
  have := h 0
  rw [rest_F, rest_F] at this
  simp only [zero_add, cos_zero] at this
  obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff T).1 this
  exact ⟨n, hn.symm⟩

/-- The walk phase is not homogeneous of degree one: the continuum `E_rel` is. -/
theorem ωT_not_homogeneous : ωT 1 1 ≠ 2 * ωT (1 / 2) (1 / 2) := by
  intro h
  have hb : ∀ x y : ℝ, -1 ≤ cos x * cos y ∧ cos x * cos y ≤ 1 := fun x y =>
    ⟨by nlinarith [cos_le_one x, neg_one_le_cos x, cos_le_one y, neg_one_le_cos y],
     by nlinarith [cos_le_one x, neg_one_le_cos x, cos_le_one y, neg_one_le_cos y]⟩
  have hc : ∀ x y : ℝ, cos (ωT x y) = cos x * cos y := fun x y => by
    unfold ωT; rw [F_line]; exact cos_arccos (hb x y).1 (hb x y).2
  have h1 := hc 1 1
  have h2 := hc (1 / 2) (1 / 2)
  rw [h, cos_two_mul, h2] at h1
  have e1 : cos (1 : ℝ) = 2 * cos (1 / 2) ^ 2 - 1 := by
    rw [← cos_two_mul]; norm_num
  rw [e1] at h1
  have hs : sin (1 / 2 : ℝ) ≠ 0 := by
    have : 0 < sin (1 / 2 : ℝ) := sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [pi_gt_three])
    exact this.ne'
  have hs2 := sin_sq_add_cos_sq (1 / 2 : ℝ)
  have : sin (1 / 2 : ℝ) ^ 4 = 0 := by nlinarith [h1]
  exact hs (pow_eq_zero_iff (by norm_num) |>.1 this)

/-! ### CRY-173: inertia for waves -/

theorem Rule_shift (p : ℤ → (Fin 4 → ℤ) → ℝ) (s : ℤ) (h : Rule p) :
    Rule (fun t v => p (t + s) v) := by
  intro t v
  have := h (t + s) v
  have e1 : t + 1 + s = t + s + 1 := by ring
  have e2 : t - 1 + s = t + s - 1 := by ring
  simp only [e1, e2]; exact this

theorem Rule_add (p q : ℤ → (Fin 4 → ℤ) → ℝ) (hp : Rule p) (hq : Rule q) :
    Rule (fun t v => p t v + q t v) := by
  intro t v
  have := hp t v; have := hq t v
  unfold nbMean at *
  have e : ∑ i : Fin 4, ((p t (v + e i) + q t (v + e i)) + (p t (v - e i) + q t (v - e i)))
      = ∑ i : Fin 4, (p t (v + e i) + p t (v - e i)) + ∑ i : Fin 4, (q t (v + e i) + q t (v - e i)) := by
    rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intros; ring
  simp only [] at *
  rw [e]
  linarith

theorem Rule_smul (p : ℤ → (Fin 4 → ℤ) → ℝ) (r : ℝ) (hp : Rule p) :
    Rule (fun t v => r * p t v) := by
  intro t v
  have := hp t v
  unfold nbMean at *
  have e : ∑ i : Fin 4, (r * p t (v + e i) + r * p t (v - e i))
      = r * ∑ i : Fin 4, (p t (v + e i) + p t (v - e i)) := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring
  rw [e]
  linear_combination r * this

/-- A free wave keeps its link momenta `P` and turns at the constant rate `ω`. -/
theorem free_wave_keeps_momentum (P : Fin 4 → ℝ) (ω : ℝ) (h : cos ω = FP P) :
    Rule (fun t v => cos (ω * t - ∑ i : Fin 4, P i * (v i : ℝ))) ∧
    ∀ (s t : ℤ) (v : Fin 4 → ℤ),
      cos (ω * ((t + s : ℤ) : ℝ) - ∑ i : Fin 4, P i * (v i : ℝ))
        = cos ((ω * t - ∑ i : Fin 4, P i * (v i : ℝ)) + ω * s) := by
  refine ⟨travelling_obeys_rule P ω h, fun s t v => ?_⟩
  congr 1; push_cast; ring

/-- The group velocity of the tower's walk (on a coordinate line) is a function of `(ν, a)`
only: nothing in it depends on the tick (restated from `tower_clock`). -/
theorem group_velocity_constant (ν a : ℝ) (h1 : 0 < ν) (h2 : ν < π / 2) (h3 : 0 ≤ a)
    (h4 : a < π / 2) :
    HasDerivAt (fun x => ωT ν x) (v_g_lat ν a) a :=
  (tower_clock.1 ν a h1 h2 h3 h4).2.2.2.1

end Reached.TargetsAttachSecond
