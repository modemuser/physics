import Mathlib
import Physics.Gravity.TwoRulesGiveSchwarzschild
import Physics.Masses.KoideFromEvents

/-!
# Three families, one clock: the equivalence principle for the rest masses

**Records:** CRY-732
**Shows:**
- `rot_add`: `K K = -1` gives `R(a) R(b) = R(a + b)`; `rot_pow`: `R(m)^p = R(p m)`.
- `word_eq`: for ANY dealing word `l` (any order of the acting and the idle ticks) with `p` acting ticks, the product of the ticks is `R(p m) U₀^n`; so `rest_phase`: with `p = q n` it is `R(n (q m)) U₀^n = R(q m)^n U₀^n`: the rest phase per tick is `q m`.
- `ratio_independent_of_clock`: three sectors with meeting angles `m σ_j` have rest phases `q m σ_j`; `ω_i/ω_j = σ_i/σ_j` for all `q ≠ 0`.
- With `q = N(Φ)` the clock of `TwoRulesGiveSchwarzschild` (`N = α/ω`): `rest_ratio`: `ω_i(Φ)/ω_j(Φ) = σ_i/σ_j` for all `Φ` with `-2 < Φ < 2`; `log_deriv_rest`: `d/dΦ ln ω_j = -1/(4 α ω)` for every `j` (the same number), `= -1` at `Φ = 0`.
- `koide_every_potential`: with `σ_j = 1 + √2 cos(δ + 2πj/3)` (`KoideFromEvents.sig`) and masses `(N m σ_j)²`, Koide's relation `(Σ M)/(Σ √M)² = 2/3` holds at every `Φ ∈ (-2, 2)`.
**Does not show:**
- That the meeting acts ONLY at advancing events, that dealing is exact (Sturmian, `p` of `n`), that the dealing frequency IS the clock `q = N(Φ)`, and that the family step (the flux `δ`) is counted against the body's own events, are the hypotheses (premises put in; run 1742 found that counting the flux against the.
**Rests on:** none (mathematics only)
-/

namespace Physics.Masses.ThreeFamiliesOneClock

open Physics.Gravity.TwoRulesGiveSchwarzschild (N alpha omega)

/-! ### 1. Rotation addition and the dealt word -/

section Rotation

variable {R : Type*} [Ring R] [Algebra ℝ R]

/-- `R(m) = cos m - sin m K`. -/
noncomputable def rot (K : R) (m : ℝ) : R := Real.cos m • (1 : R) - Real.sin m • K

theorem rot_zero (K : R) : rot K 0 = 1 := by simp [rot]

/-- Rotation addition: `R(a) R(b) = R(a + b)` when `K K = -1`. -/
theorem rot_add (K : R) (hK : K * K = -1) (a b : ℝ) : rot K a * rot K b = rot K (a + b) := by
  unfold rot
  rw [Real.cos_add, Real.sin_add]
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hK,
    smul_neg]
  module

/-- `p` meetings of angle `m` make one of angle `p m`. -/
theorem rot_pow (K : R) (hK : K * K = -1) (m : ℝ) (p : ℕ) : rot K m ^ p = rot K (p * m) := by
  induction p with
  | zero => simp [rot_zero]
  | succ p ih =>
    rw [pow_succ, ih, rot_add K hK]
    congr 1; push_cast; ring

/-- Whatever commutes with `K` commutes with `R(x)`. -/
theorem commute_rot (K U : R) (hU : K * U = U * K) (x : ℝ) : Commute U (rot K x) := by
  unfold Commute SemiconjBy rot
  simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
  rw [← hU]

/-- One tick: the meeting `R(m)` acts after `U₀` (`true`), or `U₀` alone (`false`). -/
noncomputable def tick (K U₀ : R) (m : ℝ) (b : Bool) : R := if b then rot K m * U₀ else U₀

/-- The product of a dealt word of ticks (a list of acts / idles). -/
noncomputable def word (K U₀ : R) (m : ℝ) (l : List Bool) : R := (l.map (tick K U₀ m)).prod

theorem word_cons_true (K U₀ : R) (m : ℝ) (l : List Bool) :
    word K U₀ m (true :: l) = (rot K m * U₀) * word K U₀ m l := by simp [word, tick]

theorem word_cons_false (K U₀ : R) (m : ℝ) (l : List Bool) :
    word K U₀ m (false :: l) = U₀ * word K U₀ m l := by simp [word, tick]

/-- A body at rest: for ANY dealing word with `p` acting ticks out of `n`, the product is
`R(p m) U₀^n` (`U₀` commuting with `K`, `K K = -1`). -/
theorem word_eq (K U₀ : R) (hK : K * K = -1) (hU : K * U₀ = U₀ * K) (m : ℝ) (l : List Bool) :
    word K U₀ m l = rot K ((l.count true : ℕ) * m) * U₀ ^ l.length := by
  induction l with
  | nil => simp [word, rot_zero]
  | cons b l ih =>
    have hc := commute_rot K U₀ hU (((l.count true : ℕ) : ℝ) * m)
    cases b
    · have hcnt : (false :: l).count true = l.count true := by simp
      rw [word_cons_false, ih, hcnt, List.length_cons, pow_succ']
      calc U₀ * (rot K (((l.count true : ℕ) : ℝ) * m) * U₀ ^ l.length)
          = (U₀ * rot K (((l.count true : ℕ) : ℝ) * m)) * U₀ ^ l.length := (mul_assoc _ _ _).symm
        _ = (rot K (((l.count true : ℕ) : ℝ) * m) * U₀) * U₀ ^ l.length := by rw [hc.eq]
        _ = _ := mul_assoc _ _ _
    · have hcnt : (true :: l).count true = l.count true + 1 := by simp
      rw [word_cons_true, ih, hcnt, List.length_cons, pow_succ']
      have := rot_add K hK m (((l.count true : ℕ) : ℝ) * m)
      have e : (((l.count true + 1 : ℕ) : ℝ)) * m = m + ((l.count true : ℕ) : ℝ) * m := by
        push_cast; ring
      rw [e, ← this]
      calc rot K m * U₀ * (rot K (((l.count true : ℕ) : ℝ) * m) * U₀ ^ l.length)
          = rot K m * (U₀ * rot K (((l.count true : ℕ) : ℝ) * m)) * U₀ ^ l.length := by
            simp only [mul_assoc]
        _ = rot K m * (rot K (((l.count true : ℕ) : ℝ) * m) * U₀) * U₀ ^ l.length := by
            rw [hc.eq]
        _ = _ := by simp only [mul_assoc]

/-- Rest phase per tick: with exact dealing `p = q n`, the word is `R(n (q m)) U₀^n`, i.e.
`R(q m)^n U₀^n`: the phase per tick is `q m`. -/
theorem rest_phase (K U₀ : R) (hK : K * K = -1) (hU : K * U₀ = U₀ * K) (m q : ℝ)
    (l : List Bool) (hq : (l.count true : ℝ) = q * l.length) :
    word K U₀ m l = rot K (l.length * (q * m)) * U₀ ^ l.length
      ∧ word K U₀ m l = rot K (q * m) ^ l.length * U₀ ^ l.length := by
  have h := word_eq K U₀ hK hU m l
  have e : ((l.count true : ℕ) : ℝ) * m = l.length * (q * m) := by rw [hq]; ring
  rw [e] at h
  refine ⟨h, ?_⟩
  rw [h, rot_pow K hK]

end Rotation

/-! ### 2. Three sectors, one dealing -/

/-- The rest phase per tick of a sector of meeting angle `m σ` at dealing frequency `q`. -/
def restPhase (q m σ : ℝ) : ℝ := q * (m * σ)

/-- The ratios of the rest phases do not depend on the dealing frequency. -/
theorem ratio_independent_of_clock {q m : ℝ} (hq : q ≠ 0) (hm : m ≠ 0) (σi σj : ℝ) (hσ : σj ≠ 0) :
    restPhase q m σi / restPhase q m σj = σi / σj := by
  unfold restPhase
  field_simp

/-- The rest frequency of a family sector at potential `Φ`: `ω_j(Φ) = N(Φ) m σ_j`. -/
noncomputable def restFreq (m σ Φ : ℝ) : ℝ := N Φ * (m * σ)

theorem N_pos {Φ : ℝ} (h1 : -2 < Φ) (h2 : Φ < 2) : 0 < N Φ := by
  unfold N
  exact div_pos (Physics.Gravity.TwoRulesGiveSchwarzschild.alpha_pos h2)
    (Physics.Gravity.TwoRulesGiveSchwarzschild.omega_pos h1)

/-- `ω_i(Φ)/ω_j(Φ) = σ_i/σ_j` at every potential in range: mass ratios do not depend on `Φ`. -/
theorem rest_ratio {Φ : ℝ} (h1 : -2 < Φ) (h2 : Φ < 2) {m : ℝ} (hm : m ≠ 0) (σi σj : ℝ)
    (hσ : σj ≠ 0) : restFreq m σi Φ / restFreq m σj Φ = σi / σj := by
  unfold restFreq
  have := (N_pos h1 h2).ne'
  field_simp

theorem hasDerivAt_N {Φ : ℝ} (h1 : -2 < Φ) :
    HasDerivAt N (-1 / (4 * omega Φ ^ 2)) Φ := by
  have hα : HasDerivAt alpha (-1 / 4) Φ := by
    have := (((hasDerivAt_id' Φ).div_const 2).const_sub 1).div_const 2
    show HasDerivAt (fun x => (1 - x / 2) / 2) (-1 / 4) Φ
    convert this using 1; norm_num
  have hω : HasDerivAt omega (1 / 4) Φ := by
    have := (((hasDerivAt_id' Φ).div_const 2).const_add 1).div_const 2
    show HasDerivAt (fun x => (1 + x / 2) / 2) (1 / 4) Φ
    convert this using 1; norm_num
  have hne : omega Φ ≠ 0 := (Physics.Gravity.TwoRulesGiveSchwarzschild.omega_pos h1).ne'
  have hs := Physics.Gravity.TwoRulesGiveSchwarzschild.shares_add Φ
  have e : (-1 / 4 * omega Φ - alpha Φ * (1 / 4)) / omega Φ ^ 2 = -1 / (4 * omega Φ ^ 2) := by
    have : alpha Φ = 1 - omega Φ := by linarith
    rw [this]; field_simp; ring
  exact (hα.div hω hne).congr_deriv e

/-- `d/dΦ ln ω_j(Φ) = -1/(4 α ω)`: the same for every `j` (every `σ_j` with `m σ_j ≠ 0`). -/
theorem log_deriv_rest {Φ : ℝ} (h1 : -2 < Φ) (h2 : Φ < 2) {m σ : ℝ} (hms : m * σ ≠ 0) :
    HasDerivAt (fun x => Real.log (restFreq m σ x)) (-1 / (4 * alpha Φ * omega Φ)) Φ := by
  have hN := hasDerivAt_N h1
  have hf : HasDerivAt (fun x => N x * (m * σ)) (-1 / (4 * omega Φ ^ 2) * (m * σ)) Φ :=
    hN.mul_const _
  have hne : N Φ * (m * σ) ≠ 0 := mul_ne_zero (N_pos h1 h2).ne' hms
  have := hf.log hne
  unfold restFreq
  convert this using 1
  have ha : alpha Φ ≠ 0 := (Physics.Gravity.TwoRulesGiveSchwarzschild.alpha_pos h2).ne'
  have hw : omega Φ ≠ 0 := (Physics.Gravity.TwoRulesGiveSchwarzschild.omega_pos h1).ne'
  have hm0 : m ≠ 0 := left_ne_zero_of_mul hms
  have hσ0 : σ ≠ 0 := right_ne_zero_of_mul hms
  unfold N
  field_simp

/-- At the vacuum `Φ = 0` the logarithmic derivative is `-1` for every family. -/
theorem log_deriv_rest_vacuum {m σ : ℝ} (hms : m * σ ≠ 0) :
    HasDerivAt (fun x => Real.log (restFreq m σ x)) (-1) 0 := by
  have := log_deriv_rest (Φ := 0) (by norm_num) (by norm_num) hms
  have h0 : -1 / (4 * alpha 0 * omega 0) = -1 := by
    simp [alpha, omega]; norm_num
  rwa [h0] at this

/-- Koide's relation holds at every potential: the masses `(N m σ_j)²` give `2/3`. -/
theorem koide_every_potential {Φ : ℝ} (h1 : -2 < Φ) (h2 : Φ < 2) {m : ℝ} (hm : 0 < m) {δ : ℝ}
    (hδ : |δ| ≤ Real.pi / 12) :
    let M : Fin 3 → ℝ := fun j => restFreq m (Physics.Masses.KoideFromEvents.sig (Real.sqrt 2) δ j) Φ ^ 2
    (M 0 + M 1 + M 2) / (Real.sqrt (M 0) + Real.sqrt (M 1) + Real.sqrt (M 2)) ^ 2 = 2 / 3 := by
  intro M
  have hN := N_pos h1 h2
  have hr : ∀ j, Real.sqrt (M j) = N Φ * m * Physics.Masses.KoideFromEvents.sig (Real.sqrt 2) δ j := by
    intro j
    have hs := Physics.Masses.KoideFromEvents.sig_nonneg hδ j
    simp only [M, restFreq]
    rw [Real.sqrt_sq (mul_nonneg hN.le (mul_nonneg hm.le hs))]; ring
  rw [hr, hr, hr]
  have h1' := Physics.Masses.KoideFromEvents.sum_sig (Real.sqrt 2) δ
  have h2' := Physics.Masses.KoideFromEvents.sum_sig_sq_sqrt2 δ
  simp only [Fin.sum_univ_three] at h1' h2'
  have hc : N Φ * m ≠ 0 := (mul_pos hN hm).ne'
  simp only [M, restFreq]
  set s0 := Physics.Masses.KoideFromEvents.sig (Real.sqrt 2) δ 0
  set s1 := Physics.Masses.KoideFromEvents.sig (Real.sqrt 2) δ 1
  set s2 := Physics.Masses.KoideFromEvents.sig (Real.sqrt 2) δ 2
  have hden : N Φ * m * s0 + N Φ * m * s1 + N Φ * m * s2 = N Φ * m * 3 := by
    rw [← h1']; ring
  rw [hden]
  have hnum : (N Φ * (m * s0)) ^ 2 + (N Φ * (m * s1)) ^ 2 + (N Φ * (m * s2)) ^ 2
      = (N Φ * m) ^ 2 * 6 := by
    rw [← h2']; ring
  rw [hnum]
  field_simp
  norm_num

/-! ### 3. The collecting theorem -/

/-- **Three families, one clock: the equivalence principle for the three families.**

All rest masses are redshifted by the same factor `N`, so mass ratios do not depend on the
gravitational potential.

Assumed (put in, not derived): (i) the mass meeting `R(m σ_j)` of each family sector acts only at
the place's advancing events (the same events for all three); (ii) exact dealing: the word has
`p` acting ticks of `n` and `p = N(Φ) n` (the dealing frequency is the clock `N = α/ω` of the two
working rules); (iii) the body is at rest (`U₀` commutes with `K`, run 1744) and the family step
(the flux `δ`, which fixes `σ_j(δ)`) is counted against the body's own events, so `σ_j` does not
depend on `Φ`.

Conclusions, for every sector `j` and every potential `-2 < Φ < 2`:
(1) the word is `R(n N m σ_j) U₀^n`: the rest phase per tick is `ω_j = N(Φ) m σ_j`;
(2) `ω_i/ω_j = σ_i/σ_j`, independent of `Φ`;
(3) `d ln ω_j/dΦ = -1/(4αω)`, the same for all `j`, and `-1` at `Φ = 0`. -/
theorem three_families_one_clock {R : Type*} [Ring R] [Algebra ℝ R]
    (K U₀ : Fin 3 → R) (hK : ∀ j, K j * K j = -1) (hU : ∀ j, K j * U₀ j = U₀ j * K j)
    (m : ℝ) (σ : Fin 3 → ℝ) (Φ : ℝ) (h1 : -2 < Φ) (h2 : Φ < 2)
    (l : List Bool) (hq : (l.count true : ℝ) = N Φ * l.length) :
    (∀ j, word (K j) (U₀ j) (m * σ j) l
        = rot (K j) (l.length * restFreq m (σ j) Φ) * U₀ j ^ l.length)
    ∧ (m ≠ 0 → ∀ i j, σ j ≠ 0 → restFreq m (σ i) Φ / restFreq m (σ j) Φ = σ i / σ j)
    ∧ (∀ j, m * σ j ≠ 0 →
        HasDerivAt (fun x => Real.log (restFreq m (σ j) x)) (-1 / (4 * alpha Φ * omega Φ)) Φ)
    ∧ (∀ j, m * σ j ≠ 0 → HasDerivAt (fun x => Real.log (restFreq m (σ j) x)) (-1) 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j
    have := (rest_phase (K j) (U₀ j) (hK j) (hU j) (m * σ j) (N Φ) l hq).1
    unfold restFreq
    exact this
  · intro hm i j hj
    exact rest_ratio h1 h2 hm _ _ hj
  · intro j hj
    exact log_deriv_rest h1 h2 hj
  · intro j hj
    exact log_deriv_rest_vacuum hj

end Physics.Masses.ThreeFamiliesOneClock
