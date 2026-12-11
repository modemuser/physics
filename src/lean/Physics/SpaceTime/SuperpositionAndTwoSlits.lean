import Mathlib
import Physics.PutIns
import Physics.Util.FiniteNet
import Physics.SpaceTime.RuleInTimeOnLinks
import Physics.SpaceTime.DispersionFromRule
import Physics.SpaceTime.WaveEquationOnLinks
import Physics.SpaceTime.ChainOnTheBox
import Physics.SpaceTime.PlaneWaveStates
import Physics.SpaceTime.SumOverPathsOnLinks
import Physics.SpaceTime.WalkOnLinksLaw

/-!
# Superposition and Two-Slit Interference on the model's Walk

**Records:** CRY-797
**Shows:**
- **Linearity of `scatter` and `DispersionFromRule.Rule`:**
- `chain scatter linear`, `chain iterate linear`, `chain p iterate linear`: the model's scattering `scatter (chain Net n hn) 8`, its `t`-tick iterate `(scatter (chain Net n hn) 8)^[t]`, and the resulting place amount `(chain Net n hn).p` are linear over `ℝ`.
- `chain sum over paths split`: for any two disjoint slit link-sets `S₁, S₂ : Finset (Link n)` and any initial state `f` supported on `S₁ ∪ S₂`, the `(m + 1)`-tick kernel evolution `(scatter (chain Net n hn) 8)^[m + 1] f = (K n hn ^ (m + 1)) *ᵥ f` splits additively into the sum of the evolutions from `S₁` and `S₂`.
- `dr_rule_linear` (and `dr_rule_add`, `dr_rule_smul`): `DispersionFromRule.Rule` is linear.
- **Walk waves solve `DR.Rule` under `cos ω = F`:**
**Does not show:**
- That a barrier/wall on `chain Net` blocks paths without looped paths touching two openings (as noted in `Physics.TwoSlits`, on a lattice a path can touch both openings unless the two ways are gated as separate sources or disjoint slit-support states `S₁, S₂` as in `chain sum over paths split`).
- Derivation of Born's rule (`CRY-777`, reading the squared amplitude as intensity `I`) or of the link-scattering premise (`SCATTER`, `LINKS`).
- Continuum / far-field Fraunhofer limit or physical readings of `ν` as mass and `t` as time (`CRY-780`).
- `hA₁ : 0 ≤ A₁`, `hA₂ : 0 ≤ A₂`: non-negative amplitudes of the two waves.
**Rests on:** WalkDispersion3D
-/

namespace Physics.SpaceTime.SuperpositionAndTwoSlits

open Real Complex Finset Matrix Physics.PutIns
open Physics.Util.FiniteNet
open Physics.SpaceTime.RuleInTimeOnLinks
open Physics.SpaceTime.DispersionFromRule
open Physics.SpaceTime.WaveEquationOnLinks
open Physics.SpaceTime.ChainOnTheBox
open Physics.SpaceTime.PlaneWaveStates
open Physics.SpaceTime.SumOverPathsOnLinks
open Physics.SpaceTime.WalkOnLinksLaw

set_option linter.unusedSectionVars false

/-! ### 1. Linearity of `scatter` on `towerNet` and `DispersionFromRule.Rule` -/

section Linearity

variable (n : ℕ) [NeZero n] (hn : 2 ≤ n)

/-- Linearity of one tick of `scatter` on `towerNet`. -/
theorem tower_scatter_linear (c₁ c₂ : ℝ) (f₁ f₂ : Link n → ℝ) :
    scatter (towerNet n hn) 8 (c₁ • f₁ + c₂ • f₂) =
      c₁ • scatter (towerNet n hn) 8 f₁ + c₂ • scatter (towerNet n hn) 8 f₂ :=
  scatter_comb hn c₁ c₂ f₁ f₂

/-- Linearity of `t` ticks of `scatter` on `towerNet`. -/
theorem tower_iterate_linear (t : ℕ) (c₁ c₂ : ℝ) (f₁ f₂ : Link n → ℝ) :
    (scatter (towerNet n hn) 8)^[t] (c₁ • f₁ + c₂ • f₂) =
      c₁ • (scatter (towerNet n hn) 8)^[t] f₁ + c₂ • (scatter (towerNet n hn) 8)^[t] f₂ := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
      ih, tower_scatter_linear]

/-- Linearity of place amounts after `t` ticks of `scatter` on `towerNet`. -/
theorem tower_p_iterate_linear (t : ℕ) (c₁ c₂ : ℝ) (f₁ f₂ : Link n → ℝ) (v : Place n) :
    (towerNet n hn).p ((scatter (towerNet n hn) 8)^[t] (c₁ • f₁ + c₂ • f₂)) v =
      c₁ * (towerNet n hn).p ((scatter (towerNet n hn) 8)^[t] f₁) v +
        c₂ * (towerNet n hn).p ((scatter (towerNet n hn) 8)^[t] f₂) v := by
  rw [tower_iterate_linear, p_comb hn]

/-- Restrict a link state to a finite set of links (e.g. one open slit). -/
def restrictLinks (S : Finset (Link n)) (f : Link n → ℝ) : Link n → ℝ :=
  fun j => if j ∈ S then f j else 0

lemma restrictLinks_split (S₁ S₂ : Finset (Link n)) (hdisj : Disjoint S₁ S₂)
    (f : Link n → ℝ) (hsupp : ∀ j, j ∉ S₁ ∪ S₂ → f j = 0) :
    f = restrictLinks n S₁ f + restrictLinks n S₂ f := by
  funext j
  simp only [Pi.add_apply, restrictLinks]
  by_cases hj1 : j ∈ S₁
  · have hj2 : j ∉ S₂ := Finset.disjoint_left.mp hdisj hj1
    simp [hj1, hj2]
  · by_cases hj2 : j ∈ S₂
    · simp [hj1, hj2]
    · have hjU : j ∉ S₁ ∪ S₂ := by simp [hj1, hj2]
      simp [hj1, hj2, hsupp j hjU]

lemma tower_iterate_restrict_eq_sum (S : Finset (Link n)) (f : Link n → ℝ) (m : ℕ) (i : Link n) :
    ((scatter (towerNet n hn) 8)^[m + 1] (restrictLinks n S f)) i =
      ∑ j ∈ S, (K n hn ^ (m + 1)) i j * f j := by
  rw [tower_iterate_eq_pow n hn (m + 1)]
  simp only [Matrix.mulVec, dotProduct, restrictLinks, mul_ite, mul_zero,
    Finset.sum_ite_mem, Finset.univ_inter]

/-- Sum-over-paths slit splitting on `towerNet`: for an initial state supported on two disjoint
slit link sets `S₁, S₂`, the `(m + 1)`-tick scattered amplitude is the sum of the path-sum
evolutions from `S₁` and `S₂`. -/
theorem tower_sum_over_paths_split (S₁ S₂ : Finset (Link n)) (hdisj : Disjoint S₁ S₂)
    (f : Link n → ℝ) (hsupp : ∀ j, j ∉ S₁ ∪ S₂ → f j = 0) (m : ℕ) (i : Link n) :
    ((scatter (towerNet n hn) 8)^[m + 1] f) i =
      ((scatter (towerNet n hn) 8)^[m + 1] (restrictLinks n S₁ f)) i +
        ((scatter (towerNet n hn) 8)^[m + 1] (restrictLinks n S₂ f)) i ∧
    ((scatter (towerNet n hn) 8)^[m + 1] f) i =
      ∑ j ∈ S₁, (K n hn ^ (m + 1)) i j * f j +
        ∑ j ∈ S₂, (K n hn ^ (m + 1)) i j * f j := by
  have hsplit := restrictLinks_split n S₁ S₂ hdisj f hsupp
  have hlin : (scatter (towerNet n hn) 8)^[m + 1] f =
      (scatter (towerNet n hn) 8)^[m + 1] (restrictLinks n S₁ f) +
        (scatter (towerNet n hn) 8)^[m + 1] (restrictLinks n S₂ f) := by
    conv_lhs => rw [hsplit, ← one_smul ℝ (restrictLinks n S₁ f), ← one_smul ℝ (restrictLinks n S₂ f)]
    rw [tower_iterate_linear]
    simp
  have hi := congrFun hlin i
  simp only [Pi.add_apply] at hi
  refine ⟨hi, ?_⟩
  rw [hi, tower_iterate_restrict_eq_sum, tower_iterate_restrict_eq_sum]

/-- Linearity of `DispersionFromRule.Rule`. -/
theorem dr_rule_linear {p q : ℤ → (Fin 4 → ℤ) → ℝ} (hp : Rule p) (hq : Rule q) (α β : ℝ) :
    Rule (fun t v => α * p t v + β * q t v) :=
  rule_add_smul hp hq α β

theorem dr_rule_zero : Rule (fun _ _ => (0 : ℝ)) := by
  intro t v; unfold nbMean; simp

theorem dr_rule_add {p q : ℤ → (Fin 4 → ℤ) → ℝ} (hp : Rule p) (hq : Rule q) :
    Rule (fun t v => p t v + q t v) := by
  simpa using dr_rule_linear hp hq 1 1

theorem dr_rule_smul {p : ℤ → (Fin 4 → ℤ) → ℝ} (hp : Rule p) (α : ℝ) :
    Rule (fun t v => α * p t v) := by
  simpa using dr_rule_linear hp dr_rule_zero α 0

end Linearity

/-! ### 2. Waves of the walk solving `DR.Rule` from `cos ω = F` -/

section WalkWaves

/-- Spatial phase of a walk wave with momenta `(a, b, c, ν)` emitted from `u` with phase offset `φ`
upon reaching `v`. -/
noncomputable def walkPhase (a b c ν : ℝ) (u : Fin 4 → ℤ) (φ : ℝ) (v : Fin 4 → ℤ) : ℝ :=
  ∑ i : Fin 4, Pw a b c ν i * (((v - u) i : ℤ) : ℝ) - φ

/-- In space-time coordinates `xx`, `Tt`, `dot` (`WaveEquationOnLinks`), the walk phase is
`k · x(v - u) - ν T(v - u) - φ` with `k = (2a, 2b, 2c)`. -/
theorem walkPhase_eq_spacetime (a b c ν : ℝ) (u : Fin 4 → ℤ) (φ : ℝ) (v : Fin 4 → ℤ) :
    walkPhase a b c ν u φ v =
      dot ![2 * a, 2 * b, 2 * c] (xx (v - u)) - ν * Tt (v - u) - φ := by
  unfold walkPhase
  rw [Pw_eq, phase_identity]

/-- When two ways carry the same walk momenta `(a, b, c, ν)` and equal source phase `φ`, their
phase difference is the walk's momenta dotted with the path difference `d₁ - d₂` (`d_k = v - u_k`),
equivalently `k · (x(d₁) - x(d₂)) - ν (T(d₁) - T(d₂))`. -/
theorem walkPhase_diff_same_momentum (a b c ν φ : ℝ) (u₁ u₂ v : Fin 4 → ℤ) :
    walkPhase a b c ν u₁ φ v - walkPhase a b c ν u₂ φ v =
      ∑ i : Fin 4, Pw a b c ν i * (((v - u₁) i - (v - u₂) i : ℤ) : ℝ) ∧
    walkPhase a b c ν u₁ φ v - walkPhase a b c ν u₂ φ v =
      dot ![2 * a, 2 * b, 2 * c] (xx ((v - u₁) - (v - u₂))) - ν * Tt ((v - u₁) - (v - u₂)) := by
  have h1 : walkPhase a b c ν u₁ φ v - walkPhase a b c ν u₂ φ v =
      ∑ i : Fin 4, Pw a b c ν i * (((v - u₁) i - (v - u₂) i : ℤ) : ℝ) := by
    unfold walkPhase
    rw [sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    push_cast; ring
  refine ⟨h1, ?_⟩
  rw [h1]
  have he : ∀ i : Fin 4, (((v - u₁) i - (v - u₂) i : ℤ) : ℝ) = (((v - u₁ - (v - u₂)) i : ℤ) : ℝ) := by
    intro i; simp
  simp_rw [he]
  rw [Pw_eq, phase_identity]

/-- Complex walk wave with amplitude `A`, walk momenta `Pw a b c ν`, origin `u`, source phase `φ`,
and tick frequency `ω`. -/
noncomputable def walkWave (A a b c ν : ℝ) (u : Fin 4 → ℤ) (φ : ℝ) (ω : ℝ)
    (t : ℤ) (v : Fin 4 → ℤ) : ℂ :=
  (A : ℂ) * Complex.exp (Complex.I * ↑(ω * (t : ℝ) - walkPhase a b c ν u φ v))

lemma walkWave_re_eq (A a b c ν : ℝ) (u : Fin 4 → ℤ) (φ : ℝ) (ω : ℝ)
    (t : ℤ) (v : Fin 4 → ℤ) :
    (walkWave A a b c ν u φ ω t v).re = A * Real.cos (ω * (t : ℝ) - walkPhase a b c ν u φ v) := by
  unfold walkWave
  rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I]
  simp only [Complex.mul_re, Complex.add_re, Complex.mul_im, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero]
  ring

lemma walkWave_im_eq (A a b c ν : ℝ) (u : Fin 4 → ℤ) (φ : ℝ) (ω : ℝ)
    (t : ℤ) (v : Fin 4 → ℤ) :
    (walkWave A a b c ν u φ ω t v).im = A * Real.sin (ω * (t : ℝ) - walkPhase a b c ν u φ v) := by
  unfold walkWave
  rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I]
  simp only [Complex.mul_re, Complex.add_re, Complex.mul_im, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero]
  ring

lemma walkWave_normSq (A a b c ν : ℝ) (u : Fin 4 → ℤ) (φ : ℝ) (ω : ℝ)
    (t : ℤ) (v : Fin 4 → ℤ) :
    Complex.normSq (walkWave A a b c ν u φ ω t v) = A ^ 2 := by
  rw [Complex.normSq_apply, walkWave_re_eq, walkWave_im_eq]
  linear_combination A ^ 2 * Real.cos_sq_add_sin_sq (ω * (t : ℝ) - walkPhase a b c ν u φ v)

private lemma walkArg_eq (a b c ν : ℝ) (u : Fin 4 → ℤ) (φ ω : ℝ) (t : ℝ) (v : Fin 4 → ℤ) :
    ω * t - walkPhase a b c ν u φ v =
      DispersionFromRule.arg (fun i => - Pw a b c ν i)
        (ω * t + (∑ i : Fin 4, Pw a b c ν i * (u i : ℝ) + φ)) v := by
  unfold walkPhase DispersionFromRule.arg
  have hsum : ∑ i : Fin 4, Pw a b c ν i * (((v - u) i : ℤ) : ℝ) =
      ∑ i : Fin 4, Pw a b c ν i * (v i : ℝ) - ∑ i : Fin 4, Pw a b c ν i * (u i : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [Pi.sub_apply]
    push_cast
    ring
  have hneg : ∑ i : Fin 4, (- Pw a b c ν i) * (v i : ℝ) = - ∑ i : Fin 4, Pw a b c ν i * (v i : ℝ) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    ring
  rw [hsum, hneg]
  ring

/-- The real part of a walk wave obeys `DispersionFromRule.Rule` whenever `cos ω = F a b c ν`. -/
theorem walkWave_re_obeys_rule (A a b c ν : ℝ) (u : Fin 4 → ℤ) (φ ω : ℝ)
    (hω : WalkDispersion3D (F a b c ν) ω) :
    Rule (fun t v => (walkWave A a b c ν u φ ω t v).re) := by
  simp_rw [walkWave_re_eq]
  apply dr_rule_smul
  set ψ₀ : ℝ := ∑ i : Fin 4, Pw a b c ν i * (u i : ℝ) + φ
  set P : Fin 4 → ℝ := fun i => - Pw a b c ν i
  have hc : FP P = Real.cos ω := by
    have : FP P = FP (Pw a b c ν) := by simp [FP, P]
    rw [this, FP_Pw, hω]
  intro t v
  have hx : ∀ s : ℝ, DispersionFromRule.arg P s v = DispersionFromRule.arg P 0 v + s :=
    fun s => by unfold DispersionFromRule.arg; ring
  have hmean : nbMean (fun v' => Real.cos (ω * (t : ℝ) - walkPhase a b c ν u φ v')) v =
      Real.cos ω * Real.cos (ω * (t : ℝ) - walkPhase a b c ν u φ v) := by
    have hfun : (fun v' => Real.cos (ω * (t : ℝ) - walkPhase a b c ν u φ v')) =
        cw P (ω * (t : ℝ) + ψ₀) := by
      funext v'
      unfold cw
      rw [walkArg_eq]
    rw [hfun, mean_cos_wave, hc]
    unfold cw
    rw [walkArg_eq]
  rw [hmean]
  simp only [walkArg_eq]
  push_cast
  rw [hx (ω * ((t : ℝ) + 1) + ψ₀), hx (ω * ((t : ℝ) - 1) + ψ₀), hx (ω * (t : ℝ) + ψ₀)]
  rw [show DispersionFromRule.arg P 0 v + (ω * ((t : ℝ) + 1) + ψ₀) =
        (DispersionFromRule.arg P 0 v + (ω * (t : ℝ) + ψ₀)) + ω by ring,
      show DispersionFromRule.arg P 0 v + (ω * ((t : ℝ) - 1) + ψ₀) =
        (DispersionFromRule.arg P 0 v + (ω * (t : ℝ) + ψ₀)) - ω by ring,
      Real.cos_add, Real.cos_sub]
  ring

/-- The imaginary part of a walk wave also obeys `DispersionFromRule.Rule` whenever `cos ω = F a b c ν`. -/
theorem walkWave_im_obeys_rule (A a b c ν : ℝ) (u : Fin 4 → ℤ) (φ ω : ℝ)
    (hω : WalkDispersion3D (F a b c ν) ω) :
    Rule (fun t v => (walkWave A a b c ν u φ ω t v).im) := by
  simp_rw [walkWave_im_eq]
  apply dr_rule_smul
  set ψ₀ : ℝ := ∑ i : Fin 4, Pw a b c ν i * (u i : ℝ) + φ
  set P : Fin 4 → ℝ := fun i => - Pw a b c ν i
  have hc : FP P = Real.cos ω := by
    have : FP P = FP (Pw a b c ν) := by simp [FP, P]
    rw [this, FP_Pw, hω]
  intro t v
  have hx : ∀ s : ℝ, DispersionFromRule.arg P s v = DispersionFromRule.arg P 0 v + s :=
    fun s => by unfold DispersionFromRule.arg; ring
  have hmean : nbMean (fun v' => Real.sin (ω * (t : ℝ) - walkPhase a b c ν u φ v')) v =
      Real.cos ω * Real.sin (ω * (t : ℝ) - walkPhase a b c ν u φ v) := by
    have hfun : (fun v' => Real.sin (ω * (t : ℝ) - walkPhase a b c ν u φ v')) =
        sw P (ω * (t : ℝ) + ψ₀) := by
      funext v'
      unfold sw
      rw [walkArg_eq]
    rw [hfun, mean_sin_wave, hc]
    unfold sw
    rw [walkArg_eq]
  rw [hmean]
  simp only [walkArg_eq]
  push_cast
  rw [hx (ω * ((t : ℝ) + 1) + ψ₀), hx (ω * ((t : ℝ) - 1) + ψ₀), hx (ω * (t : ℝ) + ψ₀)]
  rw [show DispersionFromRule.arg P 0 v + (ω * ((t : ℝ) + 1) + ψ₀) =
        (DispersionFromRule.arg P 0 v + (ω * (t : ℝ) + ψ₀)) + ω by ring,
      show DispersionFromRule.arg P 0 v + (ω * ((t : ℝ) - 1) + ψ₀) =
        (DispersionFromRule.arg P 0 v + (ω * (t : ℝ) + ψ₀)) - ω by ring,
      Real.sin_add, Real.sin_sub]
  ring

end WalkWaves

/-! ### 3. Two-way interference and closing one way -/

section Interference

/-- Gated superposition of two waves (`o₁, o₂ : Bool` open/close each way). -/
def superpose (o₁ o₂ : Bool) (w₁ w₂ : ℤ → (Fin 4 → ℤ) → ℂ) (t : ℤ) (v : Fin 4 → ℤ) : ℂ :=
  (if o₁ then w₁ t v else 0) + (if o₂ then w₂ t v else 0)

/-- The gated superposition of two walk waves with the same `ω` solves `DR.Rule` in both real and
imaginary parts, for every slit configuration `(o₁, o₂)`. -/
theorem superpose_obeys_rule (A₁ a₁ b₁ c₁ ν₁ A₂ a₂ b₂ c₂ ν₂ : ℝ)
    (u₁ u₂ : Fin 4 → ℤ) (φ₁ φ₂ ω : ℝ)
    (hω₁ : WalkDispersion3D (F a₁ b₁ c₁ ν₁) ω) (hω₂ : WalkDispersion3D (F a₂ b₂ c₂ ν₂) ω)
    (o₁ o₂ : Bool) :
    Rule (fun t v => (superpose o₁ o₂ (walkWave A₁ a₁ b₁ c₁ ν₁ u₁ φ₁ ω)
      (walkWave A₂ a₂ b₂ c₂ ν₂ u₂ φ₂ ω) t v).re) ∧
    Rule (fun t v => (superpose o₁ o₂ (walkWave A₁ a₁ b₁ c₁ ν₁ u₁ φ₁ ω)
      (walkWave A₂ a₂ b₂ c₂ ν₂ u₂ φ₂ ω) t v).im) := by
  have hr₁ := walkWave_re_obeys_rule A₁ a₁ b₁ c₁ ν₁ u₁ φ₁ ω hω₁
  have hr₂ := walkWave_re_obeys_rule A₂ a₂ b₂ c₂ ν₂ u₂ φ₂ ω hω₂
  have hi₁ := walkWave_im_obeys_rule A₁ a₁ b₁ c₁ ν₁ u₁ φ₁ ω hω₁
  have hi₂ := walkWave_im_obeys_rule A₂ a₂ b₂ c₂ ν₂ u₂ φ₂ ω hω₂
  cases o₁ <;> cases o₂ <;> simp only [superpose, Bool.false_eq_true, ↓reduceIte, Complex.add_re,
    Complex.add_im, Complex.zero_re, Complex.zero_im, add_zero, zero_add]
  · exact ⟨dr_rule_zero, dr_rule_zero⟩
  · exact ⟨hr₂, hi₂⟩
  · exact ⟨hr₁, hi₁⟩
  · exact ⟨dr_rule_add hr₁ hr₂, dr_rule_add hi₁ hi₂⟩

/-- **Square of the sum = `I₁ + I₂ + 2 √(I₁ I₂) cos Δ`** for two walk waves with the same `ω`. -/
theorem two_walkWaves_normSq (A₁ A₂ a₁ b₁ c₁ ν₁ a₂ b₂ c₂ ν₂ : ℝ)
    (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂)
    (u₁ u₂ : Fin 4 → ℤ) (φ₁ φ₂ ω : ℝ) (t : ℤ) (v : Fin 4 → ℤ) :
    let w₁ := walkWave A₁ a₁ b₁ c₁ ν₁ u₁ φ₁ ω
    let w₂ := walkWave A₂ a₂ b₂ c₂ ν₂ u₂ φ₂ ω
    let I₁ := Complex.normSq (w₁ t v)
    let I₂ := Complex.normSq (w₂ t v)
    let Δ := walkPhase a₁ b₁ c₁ ν₁ u₁ φ₁ v - walkPhase a₂ b₂ c₂ ν₂ u₂ φ₂ v
    Complex.normSq (w₁ t v + w₂ t v) = I₁ + I₂ + 2 * Real.sqrt (I₁ * I₂) * Real.cos Δ := by
  intro w₁ w₂ I₁ I₂ Δ
  have hI₁ : I₁ = A₁ ^ 2 := walkWave_normSq A₁ a₁ b₁ c₁ ν₁ u₁ φ₁ ω t v
  have hI₂ : I₂ = A₂ ^ 2 := walkWave_normSq A₂ a₂ b₂ c₂ ν₂ u₂ φ₂ ω t v
  have hsqrt : Real.sqrt (I₁ * I₂) = A₁ * A₂ := by
    rw [hI₁, hI₂, ← mul_pow, Real.sqrt_sq (mul_nonneg hA₁ hA₂)]
  rw [hsqrt, hI₁, hI₂, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, w₁, w₂, walkWave_re_eq, walkWave_im_eq]
  set θ₁ := ω * (t : ℝ) - walkPhase a₁ b₁ c₁ ν₁ u₁ φ₁ v
  set θ₂ := ω * (t : ℝ) - walkPhase a₂ b₂ c₂ ν₂ u₂ φ₂ v
  have hΔ : θ₂ - θ₁ = Δ := by simp only [θ₁, θ₂, Δ]; ring
  have hcos : Real.cos Δ = Real.cos θ₂ * Real.cos θ₁ + Real.sin θ₂ * Real.sin θ₁ := by
    rw [← hΔ, Real.cos_sub]
  linear_combination A₁ ^ 2 * Real.cos_sq_add_sin_sq θ₁ + A₂ ^ 2 * Real.cos_sq_add_sin_sq θ₂ -
    2 * A₁ * A₂ * hcos

/-- Two-tick quadratic intensity of a single real wave of frequency `ω` (`sin ω ≠ 0`):
`p(t, v)² + ((p(t + 1, v) - cos ω · p(t, v)) / sin ω)²`. -/
noncomputable def realIntensity (ω : ℝ) (p : ℤ → (Fin 4 → ℤ) → ℝ) (t : ℤ) (v : Fin 4 → ℤ) : ℝ :=
  p t v ^ 2 + ((p (t + 1) v - Real.cos ω * p t v) / Real.sin ω) ^ 2

/-- For the real part alone of a gated superposition of two walk waves with the same `ω`
(`sin ω ≠ 0`), `realIntensity` at every tick `t` equals `Complex.normSq`. -/
theorem realIntensity_eq_normSq (A₁ a₁ b₁ c₁ ν₁ A₂ a₂ b₂ c₂ ν₂ : ℝ)
    (u₁ u₂ : Fin 4 → ℤ) (φ₁ φ₂ ω : ℝ) (hsin : Real.sin ω ≠ 0)
    (o₁ o₂ : Bool) (t : ℤ) (v : Fin 4 → ℤ) :
    let w := superpose o₁ o₂ (walkWave A₁ a₁ b₁ c₁ ν₁ u₁ φ₁ ω)
      (walkWave A₂ a₂ b₂ c₂ ν₂ u₂ φ₂ ω)
    realIntensity ω (fun s x => (w s x).re) t v = Complex.normSq (w t v) := by
  intro w
  set z₁ : ℂ := if o₁ then walkWave A₁ a₁ b₁ c₁ ν₁ u₁ φ₁ ω t v else 0
  set z₂ : ℂ := if o₂ then walkWave A₂ a₂ b₂ c₂ ν₂ u₂ φ₂ ω t v else 0
  have hre : (w t v).re = z₁.re + z₂.re := by simp [w, superpose, z₁, z₂]
  have him : (w t v).im = z₁.im + z₂.im := by simp [w, superpose, z₁, z₂]
  have step_re : ∀ (A a b c ν : ℝ) (u : Fin 4 → ℤ) (φ : ℝ),
      (walkWave A a b c ν u φ ω (t + 1) v).re -
          Real.cos ω * (walkWave A a b c ν u φ ω t v).re =
        - Real.sin ω * (walkWave A a b c ν u φ ω t v).im := by
    intro A a b c ν u φ
    rw [walkWave_re_eq, walkWave_re_eq, walkWave_im_eq]
    push_cast
    rw [show ω * ((t : ℝ) + 1) - walkPhase a b c ν u φ v =
      (ω * (t : ℝ) - walkPhase a b c ν u φ v) + ω by ring, Real.cos_add]
    ring
  have hw1 : (w (t + 1) v).re - Real.cos ω * (w t v).re =
      - Real.sin ω * (w t v).im := by
    rw [him]
    cases o₁ <;> cases o₂ <;> simp only [w, superpose, Bool.false_eq_true, ↓reduceIte,
      Complex.add_re, Complex.zero_re, add_zero, zero_add, z₁, z₂, Complex.zero_im]
    · ring
    · exact step_re A₂ a₂ b₂ c₂ ν₂ u₂ φ₂
    · exact step_re A₁ a₁ b₁ c₁ ν₁ u₁ φ₁
    · have h1 := step_re A₁ a₁ b₁ c₁ ν₁ u₁ φ₁
      have h2 := step_re A₂ a₂ b₂ c₂ ν₂ u₂ φ₂
      linarith
  rw [realIntensity, hw1]
  have hdiv : (- Real.sin ω * (w t v).im) / Real.sin ω = - (w t v).im := by
    field_simp
  rw [hdiv, neg_sq, Complex.normSq_apply]
  ring

/-- Closing one way removes the cross term; closing both gives `0`. -/
theorem two_walkWaves_close_ways (A₁ a₁ b₁ c₁ ν₁ A₂ a₂ b₂ c₂ ν₂ : ℝ)
    (u₁ u₂ : Fin 4 → ℤ) (φ₁ φ₂ ω : ℝ) (t : ℤ) (v : Fin 4 → ℤ) :
    let w₁ := walkWave A₁ a₁ b₁ c₁ ν₁ u₁ φ₁ ω
    let w₂ := walkWave A₂ a₂ b₂ c₂ ν₂ u₂ φ₂ ω
    Complex.normSq (superpose true false w₁ w₂ t v) = A₁ ^ 2 ∧
    Complex.normSq (superpose false true w₁ w₂ t v) = A₂ ^ 2 ∧
    Complex.normSq (superpose false false w₁ w₂ t v) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [superpose, walkWave_normSq]
  · simp [superpose, walkWave_normSq]
  · simp [superpose]

end Interference

/-! ### 4. Realization on the tower's box `towerNet` under `scatter` -/

section BoxRealization

variable (n : ℕ) [NeZero n] (hn : 2 ≤ n)

/-- Extending `PlaneWaveStates.exists_states` from 3 ticks to all ticks `t : ℕ` via
`tower_rule_in_time`. -/
theorem box_wave_all_ticks (m : Fin 4 → ℤ) (φ A α ω : ℝ) (hω : Real.cos ω = FP (Pm n m)) :
    ∃ f₀ : Link n → ℝ, ∀ (t : ℕ) (v : Place n),
      (towerNet n hn).p ((scatter (towerNet n hn) 8)^[t] f₀) v =
        (A * Real.cos (ω * (t : ℝ) + α)) * boxWave n m φ v := by
  obtain ⟨f₀, f₁, f₂, h₁, _, hp₀, hp₁, _⟩ := exists_states hn m φ A α ω hω
  refine ⟨f₀, fun t => ?_⟩
  have hboth : ∀ k : ℕ,
      (∀ v, (towerNet n hn).p ((scatter (towerNet n hn) 8)^[k] f₀) v =
        (A * Real.cos (ω * (k : ℝ) + α)) * boxWave n m φ v) ∧
      (∀ v, (towerNet n hn).p ((scatter (towerNet n hn) 8)^[k + 1] f₀) v =
        (A * Real.cos (ω * ((k + 1 : ℕ) : ℝ) + α)) * boxWave n m φ v) := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun v => ?_, fun v => ?_⟩
      · simpa using hp₀ v
      · simpa [← h₁] using hp₁ v
    | succ k ih =>
      refine ⟨ih.2, fun v => ?_⟩
      have hr := tower_rule_in_time n hn
        ((scatter (towerNet n hn) 8)^[k] f₀)
        ((scatter (towerNet n hn) 8)^[k + 1] f₀)
        ((scatter (towerNet n hn) 8)^[k + 2] f₀)
        (by rw [Function.iterate_succ_apply'])
        (by rw [Function.iterate_succ_apply']) v
      have hm := box_mean_wave (n := n) m φ v
      have hsum : (1 / 8 : ℝ) * ∑ i : Fin 4,
          ((towerNet n hn).p ((scatter (towerNet n hn) 8)^[k + 1] f₀) (v + ei n i) +
            (towerNet n hn).p ((scatter (towerNet n hn) 8)^[k + 1] f₀) (v - ei n i)) =
          (A * Real.cos (ω * ((k + 1 : ℕ) : ℝ) + α)) * (FP (Pm n m) * boxWave n m φ v) := by
        simp_rw [ih.2]
        rw [← hm, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        ring
      rw [hsum, ih.1 v, ← hω] at hr
      have e2 : Real.cos (ω * ((k + 2 : ℕ) : ℝ) + α) =
          2 * Real.cos ω * Real.cos (ω * ((k + 1 : ℕ) : ℝ) + α) -
            Real.cos (ω * (k : ℝ) + α) := by
        push_cast
        rw [show ω * ((k : ℝ) + 2) + α = (ω * ((k : ℝ) + 1) + α) + ω by ring,
            show ω * (k : ℝ) + α = (ω * ((k : ℝ) + 1) + α) - ω by ring,
            Real.cos_add, Real.cos_sub]
        ring
      rw [e2]
      linarith
  exact (hboth t).1

/-- Box spatial phase at `v` from origin `u`: `∑ i, Pm n m i * ((v i).val - (u i).val) - φ`. -/
noncomputable def boxPhase (m : Fin 4 → ℤ) (u : Place n) (φ : ℝ) (v : Place n) : ℝ :=
  ∑ i : Fin 4, Pm n m i * (((v i).val : ℤ) - ((u i).val : ℤ) : ℝ) - φ

private lemma boxWave_shift_cos (m : Fin 4 → ℤ) (u : Place n) (φ : ℝ) (v : Place n) :
    boxWave n m (-φ - ∑ i : Fin 4, Pm n m i * ((u i).val : ℝ)) v =
      Real.cos (boxPhase n m u φ v) := by
  unfold boxWave cw DispersionFromRule.arg boxPhase
  congr 1
  simp only [Int.cast_natCast]
  rw [show ∑ i : Fin 4, Pm n m i * ((v i).val : ℝ) + (-φ - ∑ i : Fin 4, Pm n m i * ((u i).val : ℝ)) =
      (∑ i : Fin 4, Pm n m i * ((v i).val : ℝ) - ∑ i : Fin 4, Pm n m i * ((u i).val : ℝ)) - φ by ring,
    ← Finset.sum_sub_distrib]
  have hs : ∀ i : Fin 4,
      Pm n m i * ((v i).val : ℝ) - Pm n m i * ((u i).val : ℝ) =
        Pm n m i * (((v i).val : ℤ) - ((u i).val : ℤ) : ℝ) := by
    intro i; push_cast; ring
  simp_rw [hs]
  simp only [Int.cast_natCast]

private lemma boxWave_shift_sin (m : Fin 4 → ℤ) (u : Place n) (φ : ℝ) (v : Place n) :
    boxWave n m ((-φ - ∑ i : Fin 4, Pm n m i * ((u i).val : ℝ)) - π / 2) v =
      Real.sin (boxPhase n m u φ v) := by
  have h := boxWave_shift_cos n m u (φ + π / 2) v
  have harg : - (φ + π / 2) - ∑ i : Fin 4, Pm n m i * ((u i).val : ℝ) =
      (-φ - ∑ i : Fin 4, Pm n m i * ((u i).val : ℝ)) - π / 2 := by ring
  rw [harg] at h
  rw [h]
  unfold boxPhase
  rw [show ∑ i : Fin 4, Pm n m i * (((v i).val : ℤ) - ((u i).val : ℤ) : ℝ) - (φ + π / 2) =
      (∑ i : Fin 4, Pm n m i * (((v i).val : ℤ) - ((u i).val : ℤ) : ℝ) - φ) - π / 2 by ring,
      Real.cos_sub_pi_div_two]

/-- Existence of a pair of link states `(f_re, f_im)` on `towerNet n hn` whose `t`-tick `scatter`
evolutions realize the real and imaginary parts of a travelling box wave for all `t : ℕ`. -/
theorem box_travelling_pair_exists (m : Fin 4 → ℤ) (u : Place n) (φ A ω : ℝ)
    (hω : Real.cos ω = FP (Pm n m)) :
    ∃ f_re f_im : Link n → ℝ, ∀ (t : ℕ) (v : Place n),
      (towerNet n hn).p ((scatter (towerNet n hn) 8)^[t] f_re) v =
        A * Real.cos (ω * (t : ℝ) - boxPhase n m u φ v) ∧
      (towerNet n hn).p ((scatter (towerNet n hn) 8)^[t] f_im) v =
        A * Real.sin (ω * (t : ℝ) - boxPhase n m u φ v) := by
  set φ' : ℝ := -φ - ∑ i : Fin 4, Pm n m i * ((u i).val : ℝ)
  obtain ⟨fc0, hfc0⟩ := box_wave_all_ticks n hn m φ' A 0 ω hω
  obtain ⟨fs0, hfs0⟩ := box_wave_all_ticks n hn m (φ' - π / 2) A (-(π / 2)) ω hω
  obtain ⟨fc1, hfc1⟩ := box_wave_all_ticks n hn m (φ' - π / 2) A 0 ω hω
  obtain ⟨fs1, hfs1⟩ := box_wave_all_ticks n hn m φ' A (-(π / 2)) ω hω
  refine ⟨fc0 + fs0, fs1 - fc1, fun t v => ⟨?_, ?_⟩⟩
  · have hlin : (towerNet n hn).p ((scatter (towerNet n hn) 8)^[t] (fc0 + fs0)) v =
        (towerNet n hn).p ((scatter (towerNet n hn) 8)^[t] fc0) v +
          (towerNet n hn).p ((scatter (towerNet n hn) 8)^[t] fs0) v := by
      have h := tower_p_iterate_linear n hn t 1 1 fc0 fs0 v
      simpa using h
    rw [hlin, hfc0 t v, hfs0 t v, boxWave_shift_cos, boxWave_shift_sin]
    rw [add_zero, show ω * (t : ℝ) + -(π / 2) = ω * (t : ℝ) - π / 2 by ring,
      Real.cos_sub_pi_div_two, Real.cos_sub]
    ring
  · have hlin : (towerNet n hn).p ((scatter (towerNet n hn) 8)^[t] (fs1 - fc1)) v =
        (towerNet n hn).p ((scatter (towerNet n hn) 8)^[t] fs1) v -
          (towerNet n hn).p ((scatter (towerNet n hn) 8)^[t] fc1) v := by
      have h := tower_p_iterate_linear n hn t 1 (-1) fs1 fc1 v
      simpa [sub_eq_add_neg] using h
    rw [hlin, hfs1 t v, hfc1 t v, boxWave_shift_cos, boxWave_shift_sin]
    rw [add_zero, show ω * (t : ℝ) + -(π / 2) = ω * (t : ℝ) - π / 2 by ring,
      Real.cos_sub_pi_div_two, Real.sin_sub]
    ring

/-- **Box two-way interference on `towerNet`**: two quantized box waves sharing `ω` exist as
link states evolving under `scatter (towerNet n hn) 8` for all ticks `t : ℕ`, with gated
superposition producing `I₁ + I₂ + 2 √(I₁ I₂) cos Δ_box` when both are open and `I₁`, `I₂`, `0`
when one or both ways are closed. -/
theorem box_two_ways_interfere (m₁ m₂ : Fin 4 → ℤ) (u₁ u₂ : Place n) (φ₁ φ₂ A₁ A₂ ω : ℝ)
    (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂)
    (hω₁ : Real.cos ω = FP (Pm n m₁)) (hω₂ : Real.cos ω = FP (Pm n m₂)) :
    ∃ f₁_re f₁_im f₂_re f₂_im : Link n → ℝ,
      ∀ (o₁ o₂ : Bool) (t : ℕ) (v : Place n),
        let F_re := (if o₁ then f₁_re else 0) + (if o₂ then f₂_re else 0)
        let F_im := (if o₁ then f₁_im else 0) + (if o₂ then f₂_im else 0)
        let p_re := (towerNet n hn).p ((scatter (towerNet n hn) 8)^[t] F_re) v
        let p_im := (towerNet n hn).p ((scatter (towerNet n hn) 8)^[t] F_im) v
        let I₁ := A₁ ^ 2
        let I₂ := A₂ ^ 2
        let Δ := boxPhase n m₁ u₁ φ₁ v - boxPhase n m₂ u₂ φ₂ v
        (o₁ = true ∧ o₂ = true → p_re ^ 2 + p_im ^ 2 = I₁ + I₂ + 2 * Real.sqrt (I₁ * I₂) * Real.cos Δ) ∧
        (o₁ = true ∧ o₂ = false → p_re ^ 2 + p_im ^ 2 = I₁) ∧
        (o₁ = false ∧ o₂ = true → p_re ^ 2 + p_im ^ 2 = I₂) ∧
        (o₁ = false ∧ o₂ = false → p_re ^ 2 + p_im ^ 2 = 0) := by
  obtain ⟨f₁_re, f₁_im, h₁⟩ := box_travelling_pair_exists n hn m₁ u₁ φ₁ A₁ ω hω₁
  obtain ⟨f₂_re, f₂_im, h₂⟩ := box_travelling_pair_exists n hn m₂ u₂ φ₂ A₂ ω hω₂
  refine ⟨f₁_re, f₁_im, f₂_re, f₂_im, fun o₁ o₂ t v => ?_⟩
  have hz : (scatter (towerNet n hn) 8)^[t] (0 : Link n → ℝ) = 0 := by
    induction t with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply', ih]; funext e; simp [scatter, Net.p]
  have hp0 : (towerNet n hn).p ((scatter (towerNet n hn) 8)^[t] (0 : Link n → ℝ)) v = 0 := by
    rw [hz]; simp [Net.p]
  have hlin_re : (towerNet n hn).p ((scatter (towerNet n hn) 8)^[t]
      ((if o₁ then f₁_re else 0) + (if o₂ then f₂_re else 0))) v =
      (if o₁ then A₁ * Real.cos (ω * (t : ℝ) - boxPhase n m₁ u₁ φ₁ v) else 0) +
        (if o₂ then A₂ * Real.cos (ω * (t : ℝ) - boxPhase n m₂ u₂ φ₂ v) else 0) := by
    have h := tower_p_iterate_linear n hn t 1 1 (if o₁ then f₁_re else 0) (if o₂ then f₂_re else 0) v
    simp only [one_smul, one_mul] at h
    rw [h]
    cases o₁ <;> cases o₂
    · simp [hp0]
    · simp [hp0, (h₂ t v).1]
    · simp [hp0, (h₁ t v).1]
    · simp [(h₁ t v).1, (h₂ t v).1]
  have hlin_im : (towerNet n hn).p ((scatter (towerNet n hn) 8)^[t]
      ((if o₁ then f₁_im else 0) + (if o₂ then f₂_im else 0))) v =
      (if o₁ then A₁ * Real.sin (ω * (t : ℝ) - boxPhase n m₁ u₁ φ₁ v) else 0) +
        (if o₂ then A₂ * Real.sin (ω * (t : ℝ) - boxPhase n m₂ u₂ φ₂ v) else 0) := by
    have h := tower_p_iterate_linear n hn t 1 1 (if o₁ then f₁_im else 0) (if o₂ then f₂_im else 0) v
    simp only [one_smul, one_mul] at h
    rw [h]
    cases o₁ <;> cases o₂
    · simp [hp0]
    · simp [hp0, (h₂ t v).2]
    · simp [hp0, (h₁ t v).2]
    · simp [(h₁ t v).2, (h₂ t v).2]
  dsimp only
  rw [hlin_re, hlin_im]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨rfl, rfl⟩
    simp only [↓reduceIte]
    set θ₁ := ω * (t : ℝ) - boxPhase n m₁ u₁ φ₁ v
    set θ₂ := ω * (t : ℝ) - boxPhase n m₂ u₂ φ₂ v
    have hsqrt : Real.sqrt (A₁ ^ 2 * A₂ ^ 2) = A₁ * A₂ := by
      rw [← mul_pow, Real.sqrt_sq (mul_nonneg hA₁ hA₂)]
    have hΔ : θ₂ - θ₁ = boxPhase n m₁ u₁ φ₁ v - boxPhase n m₂ u₂ φ₂ v := by
      simp only [θ₁, θ₂]; ring
    have hcos : Real.cos (boxPhase n m₁ u₁ φ₁ v - boxPhase n m₂ u₂ φ₂ v) =
        Real.cos θ₂ * Real.cos θ₁ + Real.sin θ₂ * Real.sin θ₁ := by
      rw [← hΔ, Real.cos_sub]
    rw [hsqrt]
    linear_combination A₁ ^ 2 * Real.cos_sq_add_sin_sq θ₁ + A₂ ^ 2 * Real.cos_sq_add_sin_sq θ₂ -
      2 * A₁ * A₂ * hcos
  · rintro ⟨rfl, rfl⟩
    simp only [↓reduceIte, Bool.false_eq_true, add_zero]
    linear_combination A₁ ^ 2 * Real.cos_sq_add_sin_sq (ω * (t : ℝ) - boxPhase n m₁ u₁ φ₁ v)
  · rintro ⟨rfl, rfl⟩
    simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
    linear_combination A₂ ^ 2 * Real.cos_sq_add_sin_sq (ω * (t : ℝ) - boxPhase n m₂ u₂ φ₂ v)
  · rintro ⟨rfl, rfl⟩
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
    ring

end BoxRealization

/-! ### 5. Collecting theorem (`two_ways_interfere`) -/

/-- **Two-slit superposition and interference on the tower's walk (`CRY-169`).**

For any two walk waves `w₁, w₂` with amplitudes `A₁, A₂ ≥ 0`, walk momenta `(a₁, b₁, c₁, ν₁)` and
`(a₂, b₂, c₂, ν₂)` (`Pw`), slit origins `u₁, u₂ : Fin 4 → ℤ`, source phases `φ₁, φ₂`, and the
**same** frequency `ω` obeying the walk law `cos ω = F a₁ b₁ c₁ ν₁` and `cos ω = F a₂ b₂ c₂ ν₂`:
1. **Linearity of `scatter` and `DR.Rule`:** `scatter (towerNet n hn) 8`, its `t`-tick iterate,
   and `DR.Rule` are linear.
2. **Walk waves and their superpositions solve `DR.Rule`:** for every slit state `(o₁, o₂ : Bool)`,
   both the real and imaginary parts of `superpose o₁ o₂ w₁ w₂` obey `DR.Rule`.
3. **Interference formula (`I₁ + I₂ + 2 √(I₁ I₂) cos Δ`):** with `I₁ = A₁²`, `I₂ = A₂²`, and
   `Δ = walkPhase a₁ b₁ c₁ ν₁ u₁ φ₁ v - walkPhase a₂ b₂ c₂ ν₂ u₂ φ₂ v` (independent of `t`),
   `Complex.normSq (w₁ t v + w₂ t v) = I₁ + I₂ + 2 √(I₁ I₂) cos Δ`, and when `sin ω ≠ 0`, the
   two-tick real invariant `realIntensity ω (fun s x => (w₁ s x + w₂ s x).re) t v` equals the
   same `I₁ + I₂ + 2 √(I₁ I₂) cos Δ`.
4. **Closing one way removes the cross term:** `(true, false)` gives `I₁`, `(false, true)` gives
   `I₂`, and `(false, false)` gives `0`.
5. **Phase difference from walk momenta and path difference:** `walkPhase` equals
   `k · x(v - u) - ν T(v - u) - φ`, and when `(a₁, b₁, c₁, ν₁) = (a₂, b₂, c₂, ν₂) = (a, b, c, ν)`
   and `φ₁ = φ₂`, `Δ` reduces to the walk's momenta dotted with the path difference
   `d₁ - d₂ = (v - u₁) - (v - u₂)`.
6. **Realization on `towerNet`:** for any finite box `n ≥ 2` and quantized box momenta `m₁, m₂`
   sharing `ω`, explicit link states exist whose `scatter`-iterated place amounts realize the
   interference and slit-closing laws for all ticks `t : ℕ`. -/
theorem two_ways_interfere
    (A₁ A₂ a₁ b₁ c₁ ν₁ a₂ b₂ c₂ ν₂ : ℝ)
    (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂)
    (u₁ u₂ : Fin 4 → ℤ) (φ₁ φ₂ ω : ℝ)
    (hω₁ : WalkDispersion3D (F a₁ b₁ c₁ ν₁) ω) (hω₂ : WalkDispersion3D (F a₂ b₂ c₂ ν₂) ω) :
    let w₁ := walkWave A₁ a₁ b₁ c₁ ν₁ u₁ φ₁ ω
    let w₂ := walkWave A₂ a₂ b₂ c₂ ν₂ u₂ φ₂ ω
    let I₁ := A₁ ^ 2
    let I₂ := A₂ ^ 2
    let Δ : (Fin 4 → ℤ) → ℝ :=
      fun v => walkPhase a₁ b₁ c₁ ν₁ u₁ φ₁ v - walkPhase a₂ b₂ c₂ ν₂ u₂ φ₂ v
    -- (1) Linearity of `scatter` (and its `t`-tick iterate) and `DR.Rule`
    (∀ (n : ℕ) [NeZero n] (hn : 2 ≤ n) (t : ℕ) (c₁ c₂ : ℝ) (f₁ f₂ : Link n → ℝ),
      (scatter (towerNet n hn) 8)^[t] (c₁ • f₁ + c₂ • f₂) =
        c₁ • (scatter (towerNet n hn) 8)^[t] f₁ + c₂ • (scatter (towerNet n hn) 8)^[t] f₂) ∧
    (∀ (p q : ℤ → (Fin 4 → ℤ) → ℝ), Rule p → Rule q → ∀ (α β : ℝ),
      Rule (fun t v => α * p t v + β * q t v)) ∧
    -- (2) Both waves and every gated superposition obey `DR.Rule`
    (∀ o₁ o₂ : Bool,
      Rule (fun t v => (superpose o₁ o₂ w₁ w₂ t v).re) ∧
      Rule (fun t v => (superpose o₁ o₂ w₁ w₂ t v).im)) ∧
    -- (3) Interference intensity with both ways open (complex normSq and real two-tick invariant)
    (∀ (t : ℤ) (v : Fin 4 → ℤ),
      Complex.normSq (superpose true true w₁ w₂ t v) =
        I₁ + I₂ + 2 * Real.sqrt (I₁ * I₂) * Real.cos (Δ v) ∧
      (Real.sin ω ≠ 0 →
        realIntensity ω (fun s x => (superpose true true w₁ w₂ s x).re) t v =
          I₁ + I₂ + 2 * Real.sqrt (I₁ * I₂) * Real.cos (Δ v))) ∧
    -- (4) Closing one or both ways removes the cross term
    (∀ (t : ℤ) (v : Fin 4 → ℤ),
      Complex.normSq (superpose true false w₁ w₂ t v) = I₁ ∧
      Complex.normSq (superpose false true w₁ w₂ t v) = I₂ ∧
      Complex.normSq (superpose false false w₁ w₂ t v) = 0) ∧
    -- (5) Phase difference expressed by walk momenta and path difference
    ((∀ v : Fin 4 → ℤ,
      Δ v =
        (dot ![2 * a₁, 2 * b₁, 2 * c₁] (xx (v - u₁)) - ν₁ * Tt (v - u₁) - φ₁) -
        (dot ![2 * a₂, 2 * b₂, 2 * c₂] (xx (v - u₂)) - ν₂ * Tt (v - u₂) - φ₂)) ∧
     (a₁ = a₂ → b₁ = b₂ → c₁ = c₂ → ν₁ = ν₂ → φ₁ = φ₂ → ∀ v : Fin 4 → ℤ,
      Δ v = ∑ i : Fin 4, Pw a₁ b₁ c₁ ν₁ i * (((v - u₁) i - (v - u₂) i : ℤ) : ℝ) ∧
      Δ v = dot ![2 * a₁, 2 * b₁, 2 * c₁] (xx ((v - u₁) - (v - u₂))) -
              ν₁ * Tt ((v - u₁) - (v - u₂)))) ∧
    -- (6) Concrete link-state realization on the tower's box `towerNet n hn`
    (∀ (n : ℕ) [NeZero n] (hn : 2 ≤ n) (m₁ m₂ : Fin 4 → ℤ)
      (bu₁ bu₂ : Place n) (ωb : ℝ),
      Real.cos ωb = FP (Pm n m₁) → Real.cos ωb = FP (Pm n m₂) →
      ∃ f₁_re f₁_im f₂_re f₂_im : Link n → ℝ,
        ∀ (o₁ o₂ : Bool) (t : ℕ) (v : Place n),
          let F_re := (if o₁ then f₁_re else 0) + (if o₂ then f₂_re else 0)
          let F_im := (if o₁ then f₁_im else 0) + (if o₂ then f₂_im else 0)
          let p_re := (towerNet n hn).p ((scatter (towerNet n hn) 8)^[t] F_re) v
          let p_im := (towerNet n hn).p ((scatter (towerNet n hn) 8)^[t] F_im) v
          let Δb := boxPhase n m₁ bu₁ φ₁ v - boxPhase n m₂ bu₂ φ₂ v
          (o₁ = true ∧ o₂ = true → p_re ^ 2 + p_im ^ 2 = I₁ + I₂ + 2 * Real.sqrt (I₁ * I₂) * Real.cos Δb) ∧
          (o₁ = true ∧ o₂ = false → p_re ^ 2 + p_im ^ 2 = I₁) ∧
          (o₁ = false ∧ o₂ = true → p_re ^ 2 + p_im ^ 2 = I₂) ∧
          (o₁ = false ∧ o₂ = false → p_re ^ 2 + p_im ^ 2 = 0)) := by
  intro w₁ w₂ I₁ I₂ Δ
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n _ hn t c₁ c₂ f₁ f₂
    exact tower_iterate_linear n hn t c₁ c₂ f₁ f₂
  · intro p q hp hq α β
    exact dr_rule_linear hp hq α β
  · intro o₁ o₂
    exact superpose_obeys_rule A₁ a₁ b₁ c₁ ν₁ A₂ a₂ b₂ c₂ ν₂ u₁ u₂ φ₁ φ₂ ω hω₁ hω₂ o₁ o₂
  · intro t v
    have hnorm := two_walkWaves_normSq A₁ A₂ a₁ b₁ c₁ ν₁ a₂ b₂ c₂ ν₂ hA₁ hA₂ u₁ u₂ φ₁ φ₂ ω t v
    dsimp only at hnorm
    have hI₁ : Complex.normSq (w₁ t v) = I₁ := walkWave_normSq A₁ a₁ b₁ c₁ ν₁ u₁ φ₁ ω t v
    have hI₂ : Complex.normSq (w₂ t v) = I₂ := walkWave_normSq A₂ a₂ b₂ c₂ ν₂ u₂ φ₂ ω t v
    have hsup : superpose true true w₁ w₂ t v = w₁ t v + w₂ t v := by simp [superpose]
    rw [hsup]
    have hmain : Complex.normSq (w₁ t v + w₂ t v) =
        I₁ + I₂ + 2 * Real.sqrt (I₁ * I₂) * Real.cos (Δ v) := by
      dsimp only [w₁, w₂, I₁, I₂, Δ]
      rw [hnorm, hI₁, hI₂]
    refine ⟨hmain, fun hsin => ?_⟩
    have hri := realIntensity_eq_normSq A₁ a₁ b₁ c₁ ν₁ A₂ a₂ b₂ c₂ ν₂ u₁ u₂ φ₁ φ₂ ω hsin
      true true t v
    dsimp only at hri
    change realIntensity ω (fun s x => (superpose true true w₁ w₂ s x).re) t v =
      I₁ + I₂ + 2 * Real.sqrt (I₁ * I₂) * Real.cos (Δ v)
    rw [hri, hsup, hmain]
  · intro t v
    exact two_walkWaves_close_ways A₁ a₁ b₁ c₁ ν₁ A₂ a₂ b₂ c₂ ν₂ u₁ u₂ φ₁ φ₂ ω t v
  · refine ⟨fun v => ?_, fun ha hb hc hν hφ v => ?_⟩
    · simp only [Δ, walkPhase_eq_spacetime]
    · subst ha hb hc hν hφ
      exact walkPhase_diff_same_momentum a₁ b₁ c₁ ν₁ φ₁ u₁ u₂ v
  · intro n _ hn m₁ m₂ bu₁ bu₂ ωb hωb₁ hωb₂
    exact box_two_ways_interfere n hn m₁ m₂ bu₁ bu₂ φ₁ φ₂ A₁ A₂ ωb hA₁ hA₂ hωb₁ hωb₂

#print axioms two_ways_interfere

end Physics.SpaceTime.SuperpositionAndTwoSlits
