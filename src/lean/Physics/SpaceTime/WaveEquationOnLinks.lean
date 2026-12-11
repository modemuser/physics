import Mathlib
import Physics.SpaceTime.DispersionFromRule

/-!
# The rule in time on the model's links is a discrete wave equation (mass shell `ω² = ν² + |k|²/4`)

**Records:** CRY-089, CRY-607, CRY-612
**Shows:**
- On `Z^4` (`Fin 4 → ℤ`), with `Rule` and `nbMean` of `DispersionFromRule`:
- `rule_iff_dAlembert`: `Rule p ↔ ∀ t v, δ_t² p t v = (1/4) Σ_i δ_i² (p t) v`, the second difference in the tick equals a quarter of the sum of the four link second differences. `rule_add_smul` (linearity), `rule_time_reverse` (`t ↦ -t`), `rule_space_inversion` (`v ↦ -v`).
- Space-time variables: `T v = Σ vᵢ`, `x v = Σ vᵢ sᵢ` (`sᵢ` the four tetrahedral vectors of `MirrorLinks`). `phase_identity`: `Σ (k·sᵢ - ν) vᵢ = k·x(v) - ν T(v)`; `Pw_eq`: the walk's momenta `p1..p4 a b c ν` are exactly `k·sᵢ - ν` for `k = (2a, 2b, 2c)`.
- `sum_sq_kν`: `Σ (k·sᵢ - ν)² = 4ν² + |k|²`; `sum_lin_kν`: `Σ (k·sᵢ - ν) = -4ν`; `symbol_quarter`: `(1/4) Σ pᵢ² = ν² + |k|²/4` (the small-momentum symbol of the link Laplacian: the lattice time's second derivative plus a quarter of the space Laplacian).
- `wave_iff_shell`: `cos(ω t) · cos(k·x(v) - ν T(v) + φ)` obeys the rule iff `cos ω = (1/4) Σ cos(k·sᵢ - ν)`.
**Does not show:**
- A field equation with a put-in mass term; the Dirac equation; interactions; that `ν` is a body's mass (a reading, CRY-561, CRY-566); general (non plane-wave) solutions in space-time variables; the frozen sector; `n = 12`.
**Rests on:** none (mathematics only)
-/

namespace Physics.SpaceTime.WaveEquationOnLinks

open Real Finset Physics.SpaceTime.DispersionFromRule Physics.SpaceTime.WalkOnLinksLaw

/-- Second difference in time. -/
def dt2 (p : ℤ → (Fin 4 → ℤ) → ℝ) (t : ℤ) (v : Fin 4 → ℤ) : ℝ :=
  p (t + 1) v - 2 * p t v + p (t - 1) v

/-- Second difference along link `i`. -/
def di2 (i : Fin 4) (g : (Fin 4 → ℤ) → ℝ) (v : Fin 4 → ℤ) : ℝ :=
  g (v + e i) - 2 * g v + g (v - e i)

/-- 1. The rule in time is the discrete d'Alembert equation. -/
theorem rule_iff_dAlembert (p : ℤ → (Fin 4 → ℤ) → ℝ) :
    Rule p ↔ ∀ t v, dt2 p t v = (1 / 4) * ∑ i : Fin 4, di2 i (p t) v := by
  have key : ∀ t v, (1 / 4) * ∑ i : Fin 4, di2 i (p t) v = 2 * nbMean (p t) v - 2 * p t v := by
    intro t v
    unfold di2 nbMean
    simp only [Fin.sum_univ_four]
    ring
  unfold Rule
  constructor
  · intro h t v
    rw [key]; unfold dt2; linarith [h t v]
  · intro h t v
    have := h t v
    rw [key] at this; unfold dt2 at this; linarith

lemma nbMean_add (g h : (Fin 4 → ℤ) → ℝ) (v : Fin 4 → ℤ) :
    nbMean (fun u => g u + h u) v = nbMean g v + nbMean h v := by
  unfold nbMean; simp only [Fin.sum_univ_four]; ring

/-- Linearity. -/
theorem rule_add_smul {p q : ℤ → (Fin 4 → ℤ) → ℝ} (hp : Rule p) (hq : Rule q) (α β : ℝ) :
    Rule (fun t v => α * p t v + β * q t v) := by
  intro t v
  have h1 := hp t v
  have h2 := hq t v
  rw [nbMean_add, nbMean_smul, nbMean_smul]
  linear_combination α * h1 + β * h2

/-- Time reversal. -/
theorem rule_time_reverse {p : ℤ → (Fin 4 → ℤ) → ℝ} (hp : Rule p) :
    Rule (fun t v => p (-t) v) := by
  intro t v
  have := hp (-t) v
  have e1 : -(t + 1) = -t - 1 := by ring
  have e2 : -(t - 1) = -t + 1 := by ring
  simp only [e1, e2]
  linarith

lemma nbMean_neg (g : (Fin 4 → ℤ) → ℝ) (v : Fin 4 → ℤ) :
    nbMean (fun u => g (-u)) v = nbMean g (-v) := by
  unfold nbMean
  simp only [Fin.sum_univ_four]
  have h : ∀ i, -(v + e i) = -v - e i ∧ -(v - e i) = -v + e i := by
    intro i; constructor <;> abel
  simp only [(h _).1, (h _).2]
  ring

/-- Space-time inversion `v ↦ -v` (PT). -/
theorem rule_space_inversion {p : ℤ → (Fin 4 → ℤ) → ℝ} (hp : Rule p) :
    Rule (fun t v => p t (-v)) := by
  intro t v
  rw [nbMean_neg (p t) v]
  exact hp t (-v)

/-! ### Space-time variables -/

/-- The four tetrahedral vectors `sᵢ`. -/
noncomputable def s : Fin 4 → Fin 3 → ℝ :=
  ![![1/2, 1/2, 1/2], ![1/2, -1/2, -1/2], ![-1/2, 1/2, -1/2], ![-1/2, -1/2, 1/2]]

/-- Dot product on `ℝ³`. -/
def dot (k u : Fin 3 → ℝ) : ℝ := ∑ j : Fin 3, k j * u j

/-- Lattice time `T(v) = Σ vᵢ`. -/
def Tt (v : Fin 4 → ℤ) : ℝ := ∑ i : Fin 4, (v i : ℝ)

/-- Space position `x(v) = Σ vᵢ sᵢ`. -/
noncomputable def xx (v : Fin 4 → ℤ) : Fin 3 → ℝ := fun j => ∑ i : Fin 4, (v i : ℝ) * s i j

/-- Link momenta of a wave `(k, ν)`. -/
noncomputable def Pk (k : Fin 3 → ℝ) (ν : ℝ) : Fin 4 → ℝ := fun i => dot k (s i) - ν

theorem phase_identity (k : Fin 3 → ℝ) (ν : ℝ) (v : Fin 4 → ℤ) :
    ∑ i : Fin 4, Pk k ν i * (v i : ℝ) = dot k (xx v) - ν * Tt v := by
  unfold Pk dot xx Tt
  simp only [Fin.sum_univ_four, Fin.sum_univ_three, s]
  simp
  ring

/-- The walk's momenta are `k·sᵢ - ν` for `k = (2a, 2b, 2c)`. -/
theorem Pw_eq (a b c ν : ℝ) : Pw a b c ν = Pk ![2 * a, 2 * b, 2 * c] ν := by
  funext i
  unfold Pw Pk dot
  fin_cases i <;> simp [Fin.sum_univ_three, s, p1, p2, p3, p4] <;> ring

theorem sum_sq_kν (k : Fin 3 → ℝ) (ν : ℝ) :
    ∑ i : Fin 4, Pk k ν i ^ 2 = 4 * ν ^ 2 + (k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2) := by
  unfold Pk dot
  simp only [Fin.sum_univ_four, Fin.sum_univ_three, s]
  simp
  ring

theorem sum_lin_kν (k : Fin 3 → ℝ) (ν : ℝ) : ∑ i : Fin 4, Pk k ν i = -4 * ν := by
  unfold Pk dot
  simp only [Fin.sum_univ_four, Fin.sum_univ_three, s]
  simp
  ring

/-- The symbol of the link Laplacian at small momenta. -/
theorem symbol_quarter (k : Fin 3 → ℝ) (ν : ℝ) :
    (1 / 4) * ∑ i : Fin 4, Pk k ν i ^ 2 = ν ^ 2 + (k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2) / 4 := by
  rw [sum_sq_kν]; ring

lemma arg_Pk (k : Fin 3 → ℝ) (ν φ : ℝ) (v : Fin 4 → ℤ) :
    cw (Pk k ν) φ v = cos (dot k (xx v) - ν * Tt v + φ) := by
  unfold cw arg
  rw [phase_identity]

/-- 4. The wave `cos(ω t) cos(k·x - ν T + φ)` obeys the rule iff `cos ω = (1/4) Σ cos(k·sᵢ - ν)`. -/
theorem wave_iff_shell (k : Fin 3 → ℝ) (ν φ ω : ℝ) (hnz : ∃ v, cw (Pk k ν) φ v ≠ 0) :
    Rule (fun t v => cos (ω * t) * cos (dot k (xx v) - ν * Tt v + φ)) ↔
      cos ω = (∑ i : Fin 4, cos (dot k (s i) - ν)) / 4 := by
  have h := dispersion_iff (Pk k ν) φ ω hnz
  simp only [arg_Pk] at h
  unfold FP Pk at h
  exact h

/-- The mass shell to `(2/5) ε⁴`: `ω² = ν² + |k|²/4`. -/
theorem mass_shell (a b c ν ε ω φ : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1)
    (hnz : ∃ v, cos (dot ![2 * a, 2 * b, 2 * c] (xx v) - ν * Tt v + φ) ≠ 0)
    (hr : Rule (fun t v => cos (ω * t) * cos (dot ![2 * a, 2 * b, 2 * c] (xx v) - ν * Tt v + φ)))
    (h1 : |dot ![2 * a, 2 * b, 2 * c] (s 0) - ν| ≤ ε)
    (h2 : |dot ![2 * a, 2 * b, 2 * c] (s 1) - ν| ≤ ε)
    (h3 : |dot ![2 * a, 2 * b, 2 * c] (s 2) - ν| ≤ ε)
    (h4 : |dot ![2 * a, 2 * b, 2 * c] (s 3) - ν| ≤ ε) :
    |ω ^ 2 - (ν ^ 2 + ((2 * a) ^ 2 + (2 * b) ^ 2 + (2 * c) ^ 2) / 4)| ≤ 2 / 5 * ε ^ 4 := by
  have hP : ∀ i, Pw a b c ν i = dot ![2 * a, 2 * b, 2 * c] (s i) - ν := by
    intro i; rw [Pw_eq]; rfl
  have hnz' : ∃ v, cw (Pw a b c ν) φ v ≠ 0 := by
    obtain ⟨v, hv⟩ := hnz
    refine ⟨v, ?_⟩
    rw [Pw_eq, arg_Pk]; exact hv
  have hr' : Rule (fun t v => cos (ω * t) * cw (Pw a b c ν) φ v) := by
    rw [Pw_eq]
    simp only [arg_Pk]
    exact hr
  have := einstein_to_rate a b c ν ε ω φ hε0 hε1 hω0 hω1 hnz' hr'
    (by have e := hP 0; simp only [Pw] at e; simp at e; rw [e]; exact h1)
    (by have e := hP 1; simp only [Pw] at e; simp at e; rw [e]; exact h2)
    (by have e := hP 2; simp only [Pw] at e; simp at e; rw [e]; exact h3)
    (by have e := hP 3; simp only [Pw] at e; simp at e; rw [e]; exact h4)
  have e : (2 * a) ^ 2 + (2 * b) ^ 2 + (2 * c) ^ 2 = 4 * (a ^ 2 + b ^ 2 + c ^ 2) := by ring
  rw [e]
  have e2 : ν ^ 2 + 4 * (a ^ 2 + b ^ 2 + c ^ 2) / 4 = ν ^ 2 + (a ^ 2 + b ^ 2 + c ^ 2) := by ring
  rw [e2]; exact this

/-- Massless case: waves that do not depend on the lattice time. -/
theorem massless_wave_iff (a b c φ ω : ℝ) (hnz : ∃ v, cw (Pw a b c 0) φ v ≠ 0) :
    Rule (fun t v => cos (ω * t) * cw (Pw a b c 0) φ v) ↔
      cos ω = cos a * cos b * cos c := by
  rw [dispersion_iff _ _ _ hnz, FP_Pw, light]

end Physics.SpaceTime.WaveEquationOnLinks
