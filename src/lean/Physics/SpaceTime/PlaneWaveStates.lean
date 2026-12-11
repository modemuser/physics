import Mathlib
import Physics.SpaceTime.RuleInTimeOnLinks
import Physics.SpaceTime.DispersionFromRule
import Physics.SpaceTime.ChainOnTheBox

/-!
# Plane-wave scattering states on the model's box: the chain is not vacuous

**Records:** CRY-089, CRY-594
**Shows:**
- `chain_on_the_box` (`ChainOnTheBox`) assumes three consecutive scattering states of `chain Net` whose place amounts are `A cos(α)·w`, `A cos(ω+α)·w`, `A cos(2ω+α)·w`, `w` a box plane wave. Here such states are built, in closed form, from two link states made out of one place function `g`:
- `Dst g`: on the link `(i, b, x)` the value `g(x + step b i) / 8` (the wave at the place the link arrives at). Its place amount is `g`; its scattering is `Src g`.
- `Src g`: on the link `(i, b, x)` the value `g(x) / 8` (the wave at the place the link leaves). For `g` with neighbour sum `8 F g` its place amount is `F g`, and the place amount of its scattering is `(2 F² - 1) g`.
- `exists_states`: for `n ≥ 2`, any momenta `m`, phase `φ`, reals `A α ω` with `cos ω = FP (Pm n m)`: there is a link state `f₀` whose place amounts at the three ticks are exactly the three amounts of `chain_on_the_box`. (The case `F² = 1` is done separately, with `y = 0`.) No smallness is needed for existence.
- `exists_states_zero_momentum`: `m = 0`, `ω = 0`, any box, any `A, α`.
**Does not show:**
- The link-level eigenvectors of the step and the six frozen bands; completeness (that every scattering state is a sum of such); that this `f₀` is the state the model's walk carries (it is one example: its link values are `g/8`-type, not a mass-shell eigenvector); the readings of `ν` as mass and of the tick as.
**Rests on:** none (mathematics only)
-/

namespace Physics.SpaceTime.PlaneWaveStates

open Real Finset Physics.SpaceTime.RuleInTimeOnLinks Physics.SpaceTime.DispersionFromRule
  Physics.SpaceTime.ChainOnTheBox Physics.Util.FiniteNet Physics.Util.FiniteNet

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

variable {n : ℕ} [NeZero n]

/-- The link state "the wave at the place the link arrives at, over 8". -/
noncomputable def Dst (n : ℕ) [NeZero n] (g : Place n → ℝ) : Link n → ℝ :=
  fun l => g (l.2.2 + step n l.2.1 l.1) / 8

/-- The link state "the wave at the place the link leaves, over 8". -/
noncomputable def Src (n : ℕ) [NeZero n] (g : Place n → ℝ) : Link n → ℝ :=
  fun l => g l.2.2 / 8

lemma sum_step_add (g : Place n → ℝ) (v : Place n) :
    ∑ c : Fin 4 × Bool, g (v + step n c.2 c.1) = ∑ i : Fin 4, (g (v + ei n i) + g (v - ei n i)) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp [Fintype.sum_bool, step, sub_eq_add_neg]

lemma sum_step_sub (g : Place n → ℝ) (v : Place n) :
    ∑ c : Fin 4 × Bool, g (v - step n c.2 c.1) = ∑ i : Fin 4, (g (v + ei n i) + g (v - ei n i)) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp [Fintype.sum_bool, step, sub_eq_add_neg, add_comm]

variable (hn : 2 ≤ n)

lemma p_Dst (g : Place n → ℝ) (v : Place n) : (towerNet n hn).p (Dst n g) v = g v := by
  unfold Net.p
  rw [sum_in n hn (Dst n g) v]
  simp [Dst]
  ring

lemma p_Src (g : Place n → ℝ) (v : Place n) :
    (towerNet n hn).p (Src n g) v = (1 / 8 : ℝ) * ∑ i : Fin 4, (g (v + ei n i) + g (v - ei n i)) := by
  unfold Net.p
  rw [sum_in n hn (Src n g) v, ← sum_step_sub g v, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  simp [Src]; ring

lemma scatter_Dst (g : Place n → ℝ) :
    scatter (towerNet n hn) 8 (Dst n g) = Src n g := by
  funext e
  obtain ⟨i, b, x⟩ := e
  have hp := p_Dst hn g x
  unfold scatter
  have h1 : (towerNet n hn).src (i, b, x) = x := rfl
  rw [h1, hp]
  simp [Dst, Src, towerNet, step_not]
  ring

/-- Place amount of the scattering of `Src g`, for `g` with neighbour sum `8 F g`. -/
lemma p_scatter_Src (F : ℝ) (g : Place n → ℝ)
    (hg : ∀ v, ∑ i : Fin 4, (g (v + ei n i) + g (v - ei n i)) = 8 * F * g v) (v : Place n) :
    (towerNet n hn).p (scatter (towerNet n hn) 8 (Src n g)) v = (2 * F ^ 2 - 1) * g v := by
  have key : ∀ (u : Place n) (c : Fin 4 × Bool),
      scatter (towerNet n hn) 8 (Src n g) (c.1, c.2, u) = F / 4 * g u - g (u + step n c.2 c.1) / 8 := by
    intro u c
    rw [tower_scatter_cell n hn]
    have hs : ∀ c' : Fin 4 × Bool,
        Src n g ((towerNet n hn).rev (c'.1, c'.2, u)) = g (u + step n c'.2 c'.1) / 8 := fun c' => rfl
    rw [Finset.sum_congr rfl (fun c' _ => hs c'), ← Finset.sum_div, sum_step_add, hg u, hs c]
    ring
  unfold Net.p
  rw [sum_in n hn _ v]
  have : ∀ c : Fin 4 × Bool,
      scatter (towerNet n hn) 8 (Src n g) (c.1, c.2, v - step n c.2 c.1) =
        F / 4 * g (v - step n c.2 c.1) - g v / 8 := by
    intro c
    rw [key]; simp
  rw [Finset.sum_congr rfl (fun c _ => this c), Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_step_sub, hg v]
  simp
  ring

lemma p_comb (x y : ℝ) (a b : Link n → ℝ) (v : Place n) :
    (towerNet n hn).p (x • a + y • b) v = x * (towerNet n hn).p a v + y * (towerNet n hn).p b v := by
  simp [Net.p, Finset.sum_add_distrib, Finset.mul_sum]

lemma scatter_comb (x y : ℝ) (a b : Link n → ℝ) :
    scatter (towerNet n hn) 8 (x • a + y • b) =
      x • scatter (towerNet n hn) 8 a + y • scatter (towerNet n hn) 8 b := by
  funext e
  simp only [scatter, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have := p_comb hn x y a b ((towerNet n hn).src e)
  rw [this]; ring

/-- The two-state family: place amounts of `x • Dst g + y • Src g` and of its scattering. -/
theorem family (F : ℝ) (g : Place n → ℝ)
    (hg : ∀ v, ∑ i : Fin 4, (g (v + ei n i) + g (v - ei n i)) = 8 * F * g v) (x y : ℝ) :
    (∀ v, (towerNet n hn).p (x • Dst n g + y • Src n g) v = (x + y * F) * g v) ∧
    (∀ v, (towerNet n hn).p (scatter (towerNet n hn) 8 (x • Dst n g + y • Src n g)) v =
      (x * F + y * (2 * F ^ 2 - 1)) * g v) := by
  constructor
  · intro v
    rw [p_comb hn, p_Dst hn, p_Src hn, hg v]; ring
  · intro v
    rw [scatter_comb hn, scatter_Dst hn]
    have h2 := p_comb hn x y (Src n g) (scatter (towerNet n hn) 8 (Src n g)) v
    rw [h2, p_Src hn, hg v, p_scatter_Src hn F g hg v]; ring

/-- Any two prescribed amplitudes `T₀, T₁` of a wave with neighbour sum `8 F g` are reached, when
`F² ≠ 1`, or when `T₁ = F T₀`. -/
theorem reach (F : ℝ) (g : Place n → ℝ)
    (hg : ∀ v, ∑ i : Fin 4, (g (v + ei n i) + g (v - ei n i)) = 8 * F * g v) (T₀ T₁ : ℝ)
    (hF : F ^ 2 ≠ 1 ∨ T₁ = F * T₀) :
    ∃ f₀ : Link n → ℝ, (∀ v, (towerNet n hn).p f₀ v = T₀ * g v) ∧
      (∀ v, (towerNet n hn).p (scatter (towerNet n hn) 8 f₀) v = T₁ * g v) := by
  rcases em (F ^ 2 = 1) with h1 | h1
  · have hT : T₁ = F * T₀ := hF.resolve_left (not_not.2 h1)
    obtain ⟨a, b⟩ := family hn F g hg T₀ 0
    refine ⟨T₀ • Dst n g + (0 : ℝ) • Src n g, fun v => by rw [a]; ring, fun v => by rw [b, hT]; ring⟩
  · have hd : F ^ 2 - 1 ≠ 0 := fun h => h1 (by linarith)
    set y := (T₁ - F * T₀) / (F ^ 2 - 1) with hy
    set x := T₀ - y * F with hx
    obtain ⟨a, b⟩ := family hn F g hg x y
    refine ⟨x • Dst n g + y • Src n g, fun v => ?_, fun v => ?_⟩
    · rw [a]; congr 1; rw [hx]; ring
    · rw [b]; congr 1
      have : y * (F ^ 2 - 1) = T₁ - F * T₀ := by rw [hy]; field_simp
      rw [hx]; nlinarith [this]

/-- The box wave has neighbour sum `8 F w`. -/
lemma boxWave_eigen (m : Fin 4 → ℤ) (φ : ℝ) (v : Place n) :
    ∑ i : Fin 4, (boxWave n m φ (v + ei n i) + boxWave n m φ (v - ei n i)) =
      8 * FP (Pm n m) * boxWave n m φ v := by
  have := box_mean_wave (n := n) m φ v
  linarith

/-- **Main theorem.** For every box (`n ≥ 2`), momenta `m`, phase `φ`, and reals `A α ω` with
`cos ω = FP (Pm n m)`, scattering states exist with exactly the place amounts that
`chain_on_the_box` assumes. -/
theorem exists_states (m : Fin 4 → ℤ) (φ A α ω : ℝ) (hω : cos ω = FP (Pm n m)) :
    ∃ f₀ f₁ f₂ : Link n → ℝ,
      f₁ = scatter (towerNet n hn) 8 f₀ ∧ f₂ = scatter (towerNet n hn) 8 f₁ ∧
      (∀ v, (towerNet n hn).p f₀ v = (A * cos α) * boxWave n m φ v) ∧
      (∀ v, (towerNet n hn).p f₁ v = (A * cos (ω + α)) * boxWave n m φ v) ∧
      (∀ v, (towerNet n hn).p f₂ v = (A * cos (2 * ω + α)) * boxWave n m φ v) := by
  set F := FP (Pm n m) with hF
  have hreach : F ^ 2 ≠ 1 ∨ A * cos (ω + α) = F * (A * cos α) := by
    by_cases h : F ^ 2 = 1
    · right
      have hs : sin ω = 0 := by
        have := sin_sq_add_cos_sq ω
        rw [hω, h] at this
        exact pow_eq_zero_iff (two_ne_zero) |>.1 (by linarith)
      rw [cos_add, hs, hω]; ring
    · left; exact h
  obtain ⟨f₀, h0, h1⟩ := reach hn F (boxWave n m φ) (fun v => boxWave_eigen m φ v) (A * cos α)
    (A * cos (ω + α)) hreach
  refine ⟨f₀, scatter (towerNet n hn) 8 f₀, scatter (towerNet n hn) 8 (scatter (towerNet n hn) 8 f₀),
    rfl, rfl, h0, h1, fun v => ?_⟩
  have h := tower_rule_in_time n hn f₀ _ _ rfl rfl v
  rw [h0 v] at h
  have hs : (1 / 8 : ℝ) * ∑ i : Fin 4,
      ((towerNet n hn).p (scatter (towerNet n hn) 8 f₀) (v + ei n i) +
        (towerNet n hn).p (scatter (towerNet n hn) 8 f₀) (v - ei n i)) =
      (A * cos (ω + α)) * (F * boxWave n m φ v) := by
    simp only [h1]
    have := boxWave_eigen (n := n) m φ v
    rw [← hF] at this
    simp_rw [← mul_add]
    rw [← Finset.mul_sum, this]; ring
  rw [hs] at h
  have e2 : cos (2 * ω + α) = 2 * cos ω * cos (ω + α) - cos α := by
    have : 2 * ω + α = (ω + α) + ω := by ring
    rw [this, cos_add]
    have : cos α = cos ((ω + α) - ω) := by ring_nf
    rw [this, cos_sub]; ring
  rw [e2, hω]
  linarith

/-- Zero momentum: the uniform wave, `ω = 0`, states exist for every box and every `A, α`. -/
theorem exists_states_zero_momentum (A α : ℝ) :
    ∃ f₀ f₁ f₂ : Link n → ℝ,
      f₁ = scatter (towerNet n hn) 8 f₀ ∧ f₂ = scatter (towerNet n hn) 8 f₁ ∧
      (∀ v, (towerNet n hn).p f₀ v = (A * cos α) * boxWave n 0 0 v) ∧
      (∀ v, (towerNet n hn).p f₁ v = (A * cos (0 + α)) * boxWave n 0 0 v) ∧
      (∀ v, (towerNet n hn).p f₂ v = (A * cos (2 * 0 + α)) * boxWave n 0 0 v) := by
  refine exists_states hn 0 0 A α 0 ?_
  simp [FP, Pm]

/-- Four link momenta `P` come from `a b c ν`. -/
lemma exists_abc (P : Fin 4 → ℝ) : ∃ a b c ν : ℝ, Pw a b c ν = P := by
  refine ⟨(P 0 + P 1 - P 2 - P 3) / 4, (P 0 + P 2 - P 1 - P 3) / 4,
    (P 0 + P 3 - P 1 - P 2) / 4, -(P 0 + P 1 + P 2 + P 3) / 4, ?_⟩
  funext i
  fin_cases i <;>
  simp [Pw, Physics.SpaceTime.WalkOnLinksLaw.p1, Physics.SpaceTime.WalkOnLinksLaw.p2,
    Physics.SpaceTime.WalkOnLinksLaw.p3, Physics.SpaceTime.WalkOnLinksLaw.p4] <;> ring

/-- The momentum of the instance: one unit of box momentum along direction 0 on a box of side 12. -/
def m₁ : Fin 4 → ℤ := ![1, 0, 0, 0]

lemma Pm_m₁_abs (i : Fin 4) : |Pm 12 m₁ i| ≤ 1 := by
  have hpi := Real.pi_le_four
  have hpi0 := Real.pi_pos
  fin_cases i <;> simp [Pm, m₁]
  rw [abs_of_nonneg (by positivity)]
  linarith

lemma FP_m₁_ge : 3 / 4 ≤ FP (Pm 12 m₁) := by
  unfold FP
  simp only [Fin.sum_univ_four]
  have h0 : 0 ≤ cos (Pm 12 m₁ 0) := by
    apply Real.cos_nonneg_of_mem_Icc
    have hpi := Real.pi_le_four
    have hpi0 := Real.pi_pos
    simp [Pm, m₁]
    constructor <;> linarith
  have : cos (Pm 12 m₁ 1) = 1 := by simp [Pm, m₁]
  have h2 : cos (Pm 12 m₁ 2) = 1 := by simp [Pm, m₁]
  have h3 : cos (Pm 12 m₁ 3) = 1 := by simp [Pm, m₁]
  rw [this, h2, h3]; linarith

lemma FP_m₁_le : FP (Pm 12 m₁) ≤ 1 := by
  unfold FP
  simp only [Fin.sum_univ_four]
  have := Real.cos_le_one (Pm 12 m₁ 0)
  have h1 : cos (Pm 12 m₁ 1) = 1 := by simp [Pm, m₁]
  have h2 : cos (Pm 12 m₁ 2) = 1 := by simp [Pm, m₁]
  have h3 : cos (Pm 12 m₁ 3) = 1 := by simp [Pm, m₁]
  rw [h1, h2, h3]; linarith

/-- A non-trivial instance, all hypotheses of `chain_on_the_box` at once: `n = 12`, one unit of
momentum along direction 0, `A = 1`, `α = 0`, `φ = 0`, `ω = arccos F ∈ [0,1]`, `ε = 1`. The states
exist, and Einstein's relation then holds to `(2/5)·1⁴` by `chain_on_the_box`. -/
theorem chain_instance :
    ∃ (ω : ℝ) (f₀ f₁ f₂ : Link 12 → ℝ) (a b c ν : ℝ),
      0 ≤ ω ∧ ω ≤ 1 ∧ cos ω = FP (Pm 12 m₁) ∧
      f₁ = scatter (towerNet 12 (by norm_num)) 8 f₀ ∧
      f₂ = scatter (towerNet 12 (by norm_num)) 8 f₁ ∧
      (∀ v, (towerNet 12 (by norm_num)).p f₀ v = (1 * cos 0) * boxWave 12 m₁ 0 v) ∧
      (∀ v, (towerNet 12 (by norm_num)).p f₁ v = (1 * cos (ω + 0)) * boxWave 12 m₁ 0 v) ∧
      (∀ v, (towerNet 12 (by norm_num)).p f₂ v = (1 * cos (2 * ω + 0)) * boxWave 12 m₁ 0 v) ∧
      1 * cos (ω + 0) ≠ 0 ∧ (∃ v, boxWave 12 m₁ 0 v ≠ 0) ∧
      (∀ i, Pw a b c ν i = Pm 12 m₁ i) ∧
      |ω ^ 2 - (ν ^ 2 + (a ^ 2 + b ^ 2 + c ^ 2))| ≤ 2 / 5 * (1 : ℝ) ^ 4 := by
  have hn : 2 ≤ 12 := by norm_num
  set F := FP (Pm 12 m₁) with hF
  have hF1 := FP_m₁_le
  have hF0 := FP_m₁_ge
  have hω : cos (arccos F) = F := Real.cos_arccos (by linarith) hF1
  have hω0 : 0 ≤ arccos F := Real.arccos_nonneg F
  have hω1 : arccos F ≤ 1 := by
    by_contra hlt
    replace hlt := not_le.1 hlt
    have hlt' : cos (arccos F) < cos 1 :=
      Real.cos_lt_cos_of_nonneg_of_le_pi (by norm_num) (Real.arccos_le_pi F) hlt
    have hb := Real.cos_bound (x := 1) (by norm_num)
    rw [abs_le] at hb
    norm_num at hb
    linarith [hb.2]
  obtain ⟨f₀, f₁, f₂, h₁, h₂, hp₀, hp₁, hp₂⟩ :=
    exists_states (n := 12) hn m₁ 0 1 0 (arccos F) hω
  obtain ⟨a, b, c, ν, hP⟩ := exists_abc (Pm 12 m₁)
  have hT : (1 : ℝ) * cos (arccos F + 0) ≠ 0 := by
    rw [add_zero, hω]; linarith
  have hnz : ∃ v, boxWave 12 m₁ 0 v ≠ 0 := ⟨0, by rw [boxWave_nonzero]; norm_num⟩
  have hPi : ∀ i, Pw a b c ν i = Pm 12 m₁ i := fun i => congrFun hP i
  have g1 := Pm_m₁_abs 0
  have g2 := Pm_m₁_abs 1
  have g3 := Pm_m₁_abs 2
  have g4 := Pm_m₁_abs 3
  rw [← hPi] at g1 g2 g3 g4
  simp only [Pw, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at g1 g2 g3 g4
  refine ⟨arccos F, f₀, f₁, f₂, a, b, c, ν, hω0, hω1, hω, h₁, h₂, hp₀, hp₁, hp₂, hT, hnz, hPi, ?_⟩
  exact chain_on_the_box hn m₁ 0 f₀ f₁ f₂ h₁ h₂ 1 0 (arccos F) hp₀ hp₁ hp₂ hT hnz a b c ν 1 hPi
    (by norm_num) le_rfl hω0 hω1 g1 g2 g3 g4

end Physics.SpaceTime.PlaneWaveStates
