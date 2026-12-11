import Mathlib
import Physics.SpaceTime.RuleInTimeOnLinks
import Physics.SpaceTime.DispersionFromRule

/-!
# The chain on the box: scattering on the model's net to Einstein's relation

**Records:** CRY-089, CRY-589
**Shows:**
- The seam between `RuleInTimeOnLinks` (CRY-575, periodic box `Fin 4 → ZMod n`) and `DispersionFromRule` (infinite lattice `Fin 4 → ℤ`) is closed on the box.
- `box_mean_wave`: the neighbour mean of the box wave over the eight neighbours `v ± e_i` of `RuleInTimeOnLinks` is `((1/4) Σ cos (2π m_i/n)) · w(v)`.
- `box_amplitude_recurrence`: if three consecutive scattering states of `chain Net` (in the sense of `chain rule in time`) have place amounts `T_t · w`, `w` not identically zero, then `T₂ + T₀ = 2 F T₁`: the earlier formalisation's theorem on the model's net, unchanged.
- `box_phase`: with `T_t = A cos(ω t + α)`, `T₁ ≠ 0`: `cos ω = F`.
- `chain_on_the_box`: the whole chain in one statement, scattering on the model's box to `|ω² - (ν² + a² + b² + c²)| ≤ (2/5) ε⁴` (`WalkLawRates.rate`).
**Does not show:**
- That scattering states whose place amounts are plane waves at all ticks exist for every momentum (the eigenvectors of the link-level step; run 1628 computes them); completeness; the frozen sector; the readings of `ν` as mass and of the tick as coordinate time (CRY-561, CRY-566); `n = 12` (CRY-540).
**Rests on:** none (mathematics only)
-/

namespace Physics.SpaceTime.ChainOnTheBox

open Real Finset Physics.SpaceTime.RuleInTimeOnLinks Physics.SpaceTime.DispersionFromRule

variable {n : ℕ} [NeZero n]

/-- Box momentum `P_i = 2π m_i / n`. -/
noncomputable def Pm (n : ℕ) (m : Fin 4 → ℤ) : Fin 4 → ℝ := fun i => 2 * π * (m i : ℝ) / n

/-- The plane wave on the box: the lattice wave of the lift of the place. -/
noncomputable def boxWave (n : ℕ) [NeZero n] (m : Fin 4 → ℤ) (φ : ℝ) (v : Place n) : ℝ :=
  cw (Pm n m) φ (fun i => ((v i).val : ℤ))

/-- `cw` depends only on the coordinates mod `n`. -/
lemma cw_periodic (m : Fin 4 → ℤ) (φ : ℝ) (z z' : Fin 4 → ℤ)
    (h : ∀ i, ((z i : ℤ) : ZMod n) = ((z' i : ℤ) : ZMod n)) :
    cw (Pm n m) φ z = cw (Pm n m) φ z' := by
  have hk : ∀ i, ∃ k : ℤ, z i - z' i = n * k := by
    intro i
    have := (ZMod.intCast_eq_intCast_iff_dvd_sub (z' i) (z i) n).1 (h i).symm
    obtain ⟨k, hk⟩ := this
    exact ⟨k, hk⟩
  choose k hk using hk
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have harg : arg (Pm n m) φ z = arg (Pm n m) φ z' + ((∑ i, m i * k i : ℤ) : ℝ) * (2 * π) := by
    unfold arg
    have : ∀ i, Pm n m i * (z i : ℝ) = Pm n m i * (z' i : ℝ) + (m i * k i : ℤ) * (2 * π) := by
      intro i
      have h1 : (z i : ℝ) = z' i + n * k i := by
        have := hk i
        have h2 : ((z i - z' i : ℤ) : ℝ) = ((n * k i : ℤ) : ℝ) := by rw [this]
        push_cast at h2; linarith
      unfold Pm
      rw [h1]; push_cast; field_simp
    simp only [Finset.sum_add_distrib, this]
    push_cast
    rw [Finset.sum_mul]; ring
  unfold cw
  rw [harg, Real.cos_add_int_mul_two_pi]

lemma box_shift (m : Fin 4 → ℤ) (φ : ℝ) (v : Place n) (j : Fin 4) :
    boxWave n m φ (v + ei n j) = cw (Pm n m) φ ((fun i => ((v i).val : ℤ)) + e j) ∧
    boxWave n m φ (v - ei n j) = cw (Pm n m) φ ((fun i => ((v i).val : ℤ)) - e j) := by
  constructor
  · unfold boxWave
    apply cw_periodic
    intro i
    by_cases h : i = j <;> simp [ei, e, h]
  · unfold boxWave
    apply cw_periodic
    intro i
    by_cases h : i = j <;> simp [ei, e, h]

/-- 1. The neighbour mean of the box wave. -/
theorem box_mean_wave (m : Fin 4 → ℤ) (φ : ℝ) (v : Place n) :
    (1 / 8 : ℝ) * ∑ i : Fin 4, (boxWave n m φ (v + ei n i) + boxWave n m φ (v - ei n i)) =
      FP (Pm n m) * boxWave n m φ v := by
  have := mean_cos_wave (Pm n m) φ (fun i => ((v i).val : ℤ))
  unfold nbMean at this
  unfold boxWave
  rw [← this]
  congr 1
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have h := box_shift (n := n) m φ v i
  unfold boxWave at h
  rw [h.1, h.2]

/-- 2. The amplitude recurrence from the old crystal's scattering rule on the tower's net. -/
theorem box_amplitude_recurrence (hn : 2 ≤ n) (m : Fin 4 → ℤ) (φ : ℝ)
    (f₀ f₁ f₂ : Link n → ℝ)
    (h₁ : f₁ = Physics.Util.FiniteNet.scatter (towerNet n hn) 8 f₀)
    (h₂ : f₂ = Physics.Util.FiniteNet.scatter (towerNet n hn) 8 f₁)
    (T₀ T₁ T₂ : ℝ)
    (hp₀ : ∀ v, (towerNet n hn).p f₀ v = T₀ * boxWave n m φ v)
    (hp₁ : ∀ v, (towerNet n hn).p f₁ v = T₁ * boxWave n m φ v)
    (hp₂ : ∀ v, (towerNet n hn).p f₂ v = T₂ * boxWave n m φ v)
    (hnz : ∃ v, boxWave n m φ v ≠ 0) :
    T₂ + T₀ = 2 * FP (Pm n m) * T₁ := by
  obtain ⟨v, hv⟩ := hnz
  have h := tower_rule_in_time n hn f₀ f₁ f₂ h₁ h₂ v
  simp only [hp₀, hp₁, hp₂] at h
  have hm := box_mean_wave (n := n) m φ v
  have : (1 / 8 : ℝ) * ∑ i : Fin 4, (T₁ * boxWave n m φ (v + ei n i) + T₁ * boxWave n m φ (v - ei n i))
      = T₁ * (FP (Pm n m) * boxWave n m φ v) := by
    rw [← hm, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_); ring
  rw [this] at h
  apply mul_right_cancel₀ hv
  linarith

/-- 3. The phase per tick. -/
theorem box_phase (F A α ω : ℝ) (hT : A * cos (ω + α) ≠ 0)
    (hrec : A * cos (2 * ω + α) + A * cos α = 2 * F * (A * cos (ω + α))) : cos ω = F := by
  have e1 : cos (2 * ω + α) = cos (ω + α + ω) := by ring_nf
  have e2 : cos α = cos (ω + α - ω) := by ring_nf
  rw [e1, e2, Real.cos_add, Real.cos_sub] at hrec
  apply mul_right_cancel₀ hT
  nlinarith [hrec]

/-- 4. The whole chain: scattering on the tower's box to Einstein's relation, error `(2/5) ε⁴`. -/
theorem chain_on_the_box (hn : 2 ≤ n) (m : Fin 4 → ℤ) (φ : ℝ)
    (f₀ f₁ f₂ : Link n → ℝ)
    (h₁ : f₁ = Physics.Util.FiniteNet.scatter (towerNet n hn) 8 f₀)
    (h₂ : f₂ = Physics.Util.FiniteNet.scatter (towerNet n hn) 8 f₁)
    (A α ω : ℝ)
    (hp₀ : ∀ v, (towerNet n hn).p f₀ v = (A * cos α) * boxWave n m φ v)
    (hp₁ : ∀ v, (towerNet n hn).p f₁ v = (A * cos (ω + α)) * boxWave n m φ v)
    (hp₂ : ∀ v, (towerNet n hn).p f₂ v = (A * cos (2 * ω + α)) * boxWave n m φ v)
    (hT : A * cos (ω + α) ≠ 0)
    (hnz : ∃ v, boxWave n m φ v ≠ 0)
    (a b c ν ε : ℝ)
    (hP : ∀ i, Pw a b c ν i = Pm n m i)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1)
    (g1 : |Physics.SpaceTime.WalkOnLinksLaw.p1 a b c ν| ≤ ε)
    (g2 : |Physics.SpaceTime.WalkOnLinksLaw.p2 a b c ν| ≤ ε)
    (g3 : |Physics.SpaceTime.WalkOnLinksLaw.p3 a b c ν| ≤ ε)
    (g4 : |Physics.SpaceTime.WalkOnLinksLaw.p4 a b c ν| ≤ ε) :
    |ω ^ 2 - (ν ^ 2 + (a ^ 2 + b ^ 2 + c ^ 2))| ≤ 2 / 5 * ε ^ 4 := by
  have hrec := box_amplitude_recurrence hn m φ f₀ f₁ f₂ h₁ h₂ _ _ _ hp₀ hp₁ hp₂ hnz
  have hc : cos ω = FP (Pm n m) := box_phase _ A α ω hT (by linarith)
  have hPw : Pw a b c ν = Pm n m := funext hP
  rw [← hPw, FP_Pw] at hc
  exact Physics.SpaceTime.WalkLawRates.rate a b c ν ε ω hε0 hε1 hω0 hω1 hc g1 g2 g3 g4

/-- 5. Non-vacuity of the wave: `φ = 0` gives `1` at the place `0`. -/
theorem boxWave_nonzero (m : Fin 4 → ℤ) : boxWave n m 0 0 = 1 := by
  simp [boxWave, cw, arg]

end Physics.SpaceTime.ChainOnTheBox
