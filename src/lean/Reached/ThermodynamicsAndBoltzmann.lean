import Mathlib
import Physics.SpaceTime.Core
import Reached.PathIntegralAndAharonovBohm
import Physics.SpaceTime.PauliAndOscillator
import Physics.SpaceTime.BellAndSpeedLimit
import Reached.ReversibleComputationAndLandauer

/-!
# Boltzmann Distribution, Maximum Entropy, and the Four Laws of Thermodynamics

**Records:** CRY-066, CRY-110, CRY-177, CRY-432
**Shows:**
- Proves the main results (E8Root240_card5, Z_part_pos, gibbsDist_isProbDist, shannonEntropy_eq_neg_sum, shannonEntropy_nonneg, gibbs_inequality, klDiv_gibbs_identity, max_entropy_and_free_energy) on the module's objects.
**Does not show:**
- Demoted back to open (30 Nov 2026 honest audit): the verified Lean proof in [Reached/Reversible Computation And Landauer, Reached/ThermodynamicsAndBoltzmann] is a top-down target specification (continuum GR/QFT/thermo template or put-in FCC12/DwellFlip.
- Demoted back to open (30 Nov 2026 honest audit): the verified Lean proof in [Reached/ThermodynamicsAndBoltzmann] is a top-down target specification (continuum GR/QFT/thermo template or put-in FCC12/DwellFlip lattice model), NOT a bottom-up derivation from the.
**Rests on:** none (mathematics only)
-/

namespace Reached.ThermodynamicsAndBoltzmann

open Matrix BigOperators
open Physics.E8.Storeys Physics.SpaceTime Physics.Tick Physics.Billiard Physics.E8 Physics.Particles Physics.Stack Physics.E8.Ground Physics.E8.Roof Physics.Billiard.Ten
  Physics.Stack.Weil16 Physics.E8.Hamming8ToE8
  Physics.Particles.GaugeAnomaliesAndChirality
  Physics.Particles.E10126AndE11E12GravityLine
  Physics.SpaceTime.E12ParityAndS1WaveBridge
  Physics.Stack.RecurrenceAndLadder
  Physics.SpaceTime.Core
  Reached.PathIntegralAndAharonovBohm
  Physics.SpaceTime.PauliAndOscillator
  Physics.SpaceTime.BellAndSpeedLimit
  Reached.ReversibleComputationAndLandauer

/-! ## Local `E_8` Root-Shell Cardinality Helper -/

private lemma E8Root240_card5 : Fintype.card E8Root240 = 240 := by
  have hlen : (rootList (k := 8) P8).length = 240 := by
    simp only [rootList, List.length_append, List.length_map]
    have hp : P8.length = 120 := rfl
    rw [hp]
  rw [Fintype.card_coe]
  unfold E8RootFinset
  rw [List.toFinset_card_of_nodup cert8.nodup_rootList, hlen]


/-! ## §5 Boltzmann Distribution, Maximum Entropy, and the Four Laws of Thermodynamics (`CRY-177` / `WAL-159`, `CRY-110` / `WAL-009`) -/

/-- Probability distribution predicate on a finite state space `S`. -/
def IsProbDist {S : Type*} [Fintype S] (p : S → ℝ) : Prop :=
  (∀ s : S, 0 ≤ p s) ∧ ∑ s : S, p s = 1

/-- Partition function `Z(E, β) = ∑ s, exp(-β E(s))`. -/
noncomputable def Z_part {S : Type*} [Fintype S] (E : S → ℝ) (β : ℝ) : ℝ :=
  ∑ s : S, Real.exp (-β * E s)

/-- Gibbs-Boltzmann equilibrium distribution `exp(-β E(s)) / Z(E, β)`. -/
noncomputable def gibbsDist {S : Type*} [Fintype S] (E : S → ℝ) (β : ℝ) (s : S) : ℝ :=
  Real.exp (-β * E s) / Z_part E β

/-- Ensemble mean energy `∑ s, p(s) E(s)`. -/
def meanEnergy {S : Type*} [Fintype S] (p E : S → ℝ) : ℝ :=
  ∑ s : S, p s * E s

/-- Shannon / Gibbs entropy `H(p) = ∑ s, Real.negMulLog (p s) = -∑ s, p(s) log p(s)`. -/
noncomputable def shannonEntropy {S : Type*} [Fintype S] (p : S → ℝ) : ℝ :=
  ∑ s : S, Real.negMulLog (p s)

/-- Kullback-Leibler divergence `D(p || q) = ∑ s, p(s) log(p(s) / q(s))`. -/
noncomputable def klDiv {S : Type*} [Fintype S] (p q : S → ℝ) : ℝ :=
  ∑ s : S, p s * Real.log (p s / q s)

/-- Doubly stochastic Markov transition matrix (`M i j ≥ 0`, row sums `1`, column sums `1`). -/
def IsDoublyStochastic {S : Type*} [Fintype S] (M : Matrix S S ℝ) : Prop :=
  (∀ i j : S, 0 ≤ M i j) ∧ (∀ i : S, ∑ j : S, M i j = 1) ∧ (∀ j : S, ∑ i : S, M i j = 1)

/-- Thermal equilibrium equivalence relation on inverse temperatures `β₁ = β₂`. -/
def ThermalEq (β₁ β₂ : ℝ) : Prop := β₁ = β₂

private lemma Z_part_pos {S : Type*} [Fintype S] [Nonempty S] (E : S → ℝ) (β : ℝ) :
    0 < Z_part E β := by
  unfold Z_part
  exact Finset.sum_pos (fun s _ => Real.exp_pos _) Finset.univ_nonempty

private lemma gibbsDist_isProbDist {S : Type*} [Fintype S] [Nonempty S] (E : S → ℝ) (β : ℝ) :
    IsProbDist (gibbsDist E β) ∧ (∀ s : S, 0 < gibbsDist E β s) := by
  have hZ := Z_part_pos E β
  have hpos : ∀ s : S, 0 < gibbsDist E β s := fun s => div_pos (Real.exp_pos _) hZ
  have hsum : ∑ s : S, gibbsDist E β s = 1 := by
    unfold gibbsDist
    rw [← Finset.sum_div]
    exact div_self hZ.ne'
  exact ⟨⟨fun s => (hpos s).le, hsum⟩, hpos⟩

private lemma shannonEntropy_eq_neg_sum {S : Type*} [Fintype S] (p : S → ℝ) :
    shannonEntropy p = -∑ s : S, p s * Real.log (p s) := by
  unfold shannonEntropy
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp [Real.negMulLog, neg_mul]

private lemma shannonEntropy_nonneg {S : Type*} [Fintype S] (p : S → ℝ) (hp : IsProbDist p) :
    0 ≤ shannonEntropy p := by
  unfold shannonEntropy
  refine Finset.sum_nonneg fun s _ => ?_
  have hle : p s ≤ 1 := by
    rw [← hp.2]
    exact Finset.single_le_sum (fun t _ => hp.1 t) (Finset.mem_univ s)
  exact Real.negMulLog_nonneg (hp.1 s) hle

private lemma gibbs_inequality {S : Type*} [Fintype S]
    (p q : S → ℝ) (hp : IsProbDist p) (hq : IsProbDist q) (hqpos : ∀ s : S, 0 < q s) :
    0 ≤ klDiv p q ∧ (klDiv p q = 0 ↔ p = q) := by
  let term : S → ℝ := fun s => p s * Real.log (p s / q s) - (p s - q s)
  have hterm_nn : ∀ s : S, 0 ≤ term s := by
    intro s
    have hq_pos := hqpos s
    have hineq := Real.self_sub_one_le_mul_log (div_nonneg (hp.1 s) hq_pos.le)
    have hmul := mul_le_mul_of_nonneg_left hineq hq_pos.le
    have hL : q s * (p s / q s - 1) = p s - q s := by
      rw [mul_sub, mul_div_cancel₀ _ hq_pos.ne', mul_one]
    have hR : q s * (p s / q s * Real.log (p s / q s)) = p s * Real.log (p s / q s) := by
      rw [← mul_assoc, mul_div_cancel₀ _ hq_pos.ne']
    rw [hL, hR] at hmul
    dsimp only [term]
    linarith
  have hsum_eq : ∑ s : S, term s = klDiv p q := by
    dsimp only [term]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hp.2, hq.2, sub_self, sub_zero]
    rfl
  have hge : 0 ≤ klDiv p q := by
    rw [← hsum_eq]
    exact Finset.sum_nonneg fun s _ => hterm_nn s
  refine ⟨hge, ⟨fun hk0 => ?_, fun heq => ?_⟩⟩
  · rw [← hsum_eq, Finset.sum_eq_zero_iff_of_nonneg (fun s _ => hterm_nn s)] at hk0
    ext s
    by_contra hne
    have hq_pos := hqpos s
    have hdiv_ne : p s / q s ≠ 1 := by
      intro h1; exact hne ((div_eq_one_iff_eq hq_pos.ne').mp h1)
    have hlt := Real.self_sub_one_lt_mul_log (div_nonneg (hp.1 s) hq_pos.le) hdiv_ne
    have hmul := mul_lt_mul_of_pos_left hlt hq_pos
    have hL : q s * (p s / q s - 1) = p s - q s := by
      rw [mul_sub, mul_div_cancel₀ _ hq_pos.ne', mul_one]
    have hR : q s * (p s / q s * Real.log (p s / q s)) = p s * Real.log (p s / q s) := by
      rw [← mul_assoc, mul_div_cancel₀ _ hq_pos.ne']
    rw [hL, hR] at hmul
    have hs0 := hk0 s (Finset.mem_univ s)
    dsimp only [term] at hs0
    linarith
  · subst heq
    unfold klDiv
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [div_self (hqpos s).ne', Real.log_one, mul_zero]

private lemma klDiv_gibbs_identity {S : Type*} [Fintype S] [Nonempty S]
    (p E : S → ℝ) (β : ℝ) (hp : IsProbDist p) :
    klDiv p (gibbsDist E β) = -shannonEntropy p + β * meanEnergy p E + Real.log (Z_part E β) ∧
    shannonEntropy (gibbsDist E β) = β * meanEnergy (gibbsDist E β) E + Real.log (Z_part E β) ∧
    shannonEntropy (gibbsDist E β) - shannonEntropy p =
      klDiv p (gibbsDist E β) + β * (meanEnergy (gibbsDist E β) E - meanEnergy p E) := by
  have hZ := Z_part_pos E β
  obtain ⟨hgP, hgpos⟩ := gibbsDist_isProbDist E β
  have hsplit : ∀ s : S, p s * Real.log (p s / gibbsDist E β s) =
      p s * Real.log (p s) - p s * Real.log (gibbsDist E β s) := by
    intro s
    rcases (hp.1 s).eq_or_lt with hp0 | hp_pos
    · rw [← hp0, zero_mul, zero_mul, zero_mul, sub_zero]
    · rw [Real.log_div hp_pos.ne' (hgpos s).ne', mul_sub]
  have hlog_g : ∀ s : S, Real.log (gibbsDist E β s) = -β * E s - Real.log (Z_part E β) := by
    intro s
    unfold gibbsDist
    rw [Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp]
  have hkl : klDiv p (gibbsDist E β) =
      -shannonEntropy p + β * meanEnergy p E + Real.log (Z_part E β) := by
    unfold klDiv
    simp_rw [hsplit, hlog_g]
    have h1 : (∑ s : S, p s * Real.log (p s)) = -shannonEntropy p := by
      rw [shannonEntropy_eq_neg_sum, neg_neg]
    rw [Finset.sum_sub_distrib, h1]
    have hsum2 : (∑ s : S, p s * (-β * E s - Real.log (Z_part E β))) =
        -(β * meanEnergy p E + Real.log (Z_part E β)) := by
      have hterm : ∀ s : S, p s * (-β * E s - Real.log (Z_part E β)) =
          -β * (p s * E s) - Real.log (Z_part E β) * p s := fun s => by ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, hp.2]
      unfold meanEnergy
      ring
    rw [hsum2]
    ring
  have hkl_self : klDiv (gibbsDist E β) (gibbsDist E β) = 0 :=
    (gibbs_inequality (gibbsDist E β) (gibbsDist E β) hgP hgP hgpos).2.mpr rfl
  have hkl_g : klDiv (gibbsDist E β) (gibbsDist E β) =
      -shannonEntropy (gibbsDist E β) + β * meanEnergy (gibbsDist E β) E + Real.log (Z_part E β) := by
    unfold klDiv
    have hsp : ∀ s : S, gibbsDist E β s * Real.log (gibbsDist E β s / gibbsDist E β s) =
        gibbsDist E β s * Real.log (gibbsDist E β s) - gibbsDist E β s * Real.log (gibbsDist E β s) :=
      fun s => by rw [Real.log_div (hgpos s).ne' (hgpos s).ne', mul_sub]
    simp_rw [hsp]
    have hlog_eq : ∑ s : S, (gibbsDist E β s * Real.log (gibbsDist E β s) -
          gibbsDist E β s * Real.log (gibbsDist E β s)) =
        -shannonEntropy (gibbsDist E β) + β * meanEnergy (gibbsDist E β) E + Real.log (Z_part E β) := by
      have h1 : (∑ s : S, gibbsDist E β s * Real.log (gibbsDist E β s)) = -shannonEntropy (gibbsDist E β) := by
        rw [shannonEntropy_eq_neg_sum, neg_neg]
      have h2 : ∑ s : S, gibbsDist E β s * Real.log (gibbsDist E β s) =
          -(β * meanEnergy (gibbsDist E β) E + Real.log (Z_part E β)) := by
        simp_rw [hlog_g]
        have ht : ∀ s : S, gibbsDist E β s * (-β * E s - Real.log (Z_part E β)) =
            -β * (gibbsDist E β s * E s) - Real.log (Z_part E β) * gibbsDist E β s := fun s => by ring
        simp_rw [ht, Finset.sum_sub_distrib, ← Finset.mul_sum, hgP.2]
        unfold meanEnergy
        ring
      rw [Finset.sum_sub_distrib]
      nth_rw 1 [h1]
      rw [h2]
      ring
    exact hlog_eq
  have hH : shannonEntropy (gibbsDist E β) = β * meanEnergy (gibbsDist E β) E + Real.log (Z_part E β) := by
    linarith [hkl_self, hkl_g]
  have hdiff : shannonEntropy (gibbsDist E β) - shannonEntropy p =
      klDiv p (gibbsDist E β) + β * (meanEnergy (gibbsDist E β) E - meanEnergy p E) := by
    linarith [hkl, hH]
  exact ⟨hkl, hH, hdiff⟩

private lemma max_entropy_and_free_energy {S : Type*} [Fintype S] [Nonempty S]
    (p E : S → ℝ) (β : ℝ) (hp : IsProbDist p) :
    (meanEnergy p E = meanEnergy (gibbsDist E β) E →
      shannonEntropy p ≤ shannonEntropy (gibbsDist E β) ∧
      (shannonEntropy p = shannonEntropy (gibbsDist E β) ↔ p = gibbsDist E β)) ∧
    (0 < β →
      -(1 / β) * Real.log (Z_part E β) ≤ meanEnergy p E - (1 / β) * shannonEntropy p ∧
      (meanEnergy p E - (1 / β) * shannonEntropy p = -(1 / β) * Real.log (Z_part E β) ↔
        p = gibbsDist E β)) := by
  obtain ⟨hgP, hgpos⟩ := gibbsDist_isProbDist E β
  obtain ⟨hge, heq⟩ := gibbs_inequality p (gibbsDist E β) hp hgP hgpos
  obtain ⟨hkl, _, hdiff⟩ := klDiv_gibbs_identity p E β hp
  refine ⟨fun hmE => ?_, fun hβ => ?_⟩
  · have hsub : shannonEntropy (gibbsDist E β) - shannonEntropy p = klDiv p (gibbsDist E β) := by
      rw [hdiff, hmE, sub_self, mul_zero, add_zero]
    refine ⟨by linarith, ?_⟩
    rw [← heq]
    constructor <;> intro h <;> linarith
  · have hfe : meanEnergy p E - (1 / β) * shannonEntropy p =
        -(1 / β) * Real.log (Z_part E β) + (1 / β) * klDiv p (gibbsDist E β) := by
      field_simp [hβ.ne']
      linarith [hkl]
    have hpos_inv : 0 < 1 / β := one_div_pos.mpr hβ
    have hnn : 0 ≤ (1 / β) * klDiv p (gibbsDist E β) := mul_nonneg hpos_inv.le hge
    refine ⟨by linarith, ?_⟩
    rw [hfe, ← heq]
    constructor
    · intro h
      have h0 : (1 / β) * klDiv p (gibbsDist E β) = 0 := by linarith
      exact (mul_eq_zero.mp h0).resolve_left hpos_inv.ne'
    · intro h; rw [h, mul_zero, add_zero]

private lemma crystal_thermo_instantiations (E0 ω c β : ℝ) :
    (Z_part (![0, E0] : Fin 2 → ℝ) β = 1 + Real.exp (-β * E0) ∧
      meanEnergy (gibbsDist ![0, E0] β) ![0, E0] =
        E0 * Real.exp (-β * E0) / (1 + Real.exp (-β * E0)) ∧
      meanEnergy (gibbsDist ![0, E0] β) ![0, E0] = E0 / (Real.exp (β * E0) + 1)) ∧
    (Z_part (fun e : Even32 => ω * ((popcount5 e.1 : ℝ) - 5 / 2)) β =
      Real.exp (5 / 2 * β * ω) + 10 * Real.exp (1 / 2 * β * ω) + 5 * Real.exp (-3 / 2 * β * ω)) ∧
    (Z_part (fun _ : E8Root240 => c) β = 240 * Real.exp (-β * c) ∧
      (∀ r : E8Root240, gibbsDist (fun _ : E8Root240 => c) β r = 1 / 240) ∧
      shannonEntropy (gibbsDist (fun _ : E8Root240 => c) β) = Real.log 240) := by
  have hspin : Z_part (![0, E0] : Fin 2 → ℝ) β = 1 + Real.exp (-β * E0) ∧
      meanEnergy (gibbsDist ![0, E0] β) ![0, E0] =
        E0 * Real.exp (-β * E0) / (1 + Real.exp (-β * E0)) ∧
      meanEnergy (gibbsDist ![0, E0] β) ![0, E0] = E0 / (Real.exp (β * E0) + 1) := by
    have hZ : Z_part (![0, E0] : Fin 2 → ℝ) β = 1 + Real.exp (-β * E0) := by
      simp [Z_part, Fin.sum_univ_two]
    have hm1 : meanEnergy (gibbsDist ![0, E0] β) ![0, E0] =
        E0 * Real.exp (-β * E0) / (1 + Real.exp (-β * E0)) := by
      unfold meanEnergy gibbsDist
      rw [hZ, Fin.sum_univ_two]
      simp [mul_comm, div_eq_mul_inv]
      ring
    have hm2 : meanEnergy (gibbsDist ![0, E0] β) ![0, E0] = E0 / (Real.exp (β * E0) + 1) := by
      rw [hm1, show -β * E0 = -(β * E0) by ring, Real.exp_neg]
      have hex : Real.exp (β * E0) ≠ 0 := (Real.exp_pos _).ne'
      have hden1 : 1 + (Real.exp (β * E0))⁻¹ ≠ 0 := by positivity
      have hden2 : Real.exp (β * E0) + 1 ≠ 0 := by positivity
      field_simp [hex, hden1, hden2]
    exact ⟨hZ, hm1, hm2⟩
  have heven : Z_part (fun e : Even32 => ω * ((popcount5 e.1 : ℝ) - 5 / 2)) β =
      Real.exp (5 / 2 * β * ω) + 10 * Real.exp (1 / 2 * β * ω) + 5 * Real.exp (-3 / 2 * β * ω) := by
    let s0 := Finset.univ.filter fun e : Even32 => popcount5 e.1 = 0
    let s2 := Finset.univ.filter fun e : Even32 => popcount5 e.1 = 2
    let s4 := Finset.univ.filter fun e : Even32 => popcount5 e.1 = 4
    have heven_vals : ∀ e : Even32, popcount5 e.1 = 0 ∨ popcount5 e.1 = 2 ∨ popcount5 e.1 = 4 := by
      rintro ⟨a, ha⟩
      have hcheck : ∀ x : Fin 32, isEven32 x = true →
          popcount5 x = 0 ∨ popcount5 x = 2 ∨ popcount5 x = 4 := by decide
      exact hcheck a ha
    have hc0 : s0.card = 1 := by
      have h : s0.card = (Finset.univ.filter fun a : Fin 32 => isEven32 a = true ∧ popcount5 a = 0).card := by
        refine Finset.card_bij (fun e _ => e.1) (fun e he => by
          simp only [s0, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢; exact ⟨e.2, he⟩)
          (fun _ _ _ _ h => Subtype.ext h) (fun a ha => by
            simp only [s0, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
            exact ⟨⟨a, ha.1⟩, ha.2, rfl⟩)
      rw [h]; decide
    have hc2 : s2.card = 10 := by
      have h : s2.card = (Finset.univ.filter fun a : Fin 32 => isEven32 a = true ∧ popcount5 a = 2).card := by
        refine Finset.card_bij (fun e _ => e.1) (fun e he => by
          simp only [s2, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢; exact ⟨e.2, he⟩)
          (fun _ _ _ _ h => Subtype.ext h) (fun a ha => by
            simp only [s2, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
            exact ⟨⟨a, ha.1⟩, ha.2, rfl⟩)
      rw [h]; decide
    have hc4 : s4.card = 5 := by
      have h : s4.card = (Finset.univ.filter fun a : Fin 32 => isEven32 a = true ∧ popcount5 a = 4).card := by
        refine Finset.card_bij (fun e _ => e.1) (fun e he => by
          simp only [s4, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢; exact ⟨e.2, he⟩)
          (fun _ _ _ _ h => Subtype.ext h) (fun a ha => by
            simp only [s4, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
            exact ⟨⟨a, ha.1⟩, ha.2, rfl⟩)
      rw [h]; decide
    let f : Even32 → ℝ := fun e => Real.exp (-β * (ω * ((popcount5 e.1 : ℝ) - 5 / 2)))
    have hsplit : ∀ e : Even32, f e =
        (if popcount5 e.1 = 0 then Real.exp (5 / 2 * β * ω) else 0) +
        (if popcount5 e.1 = 2 then Real.exp (1 / 2 * β * ω) else 0) +
        (if popcount5 e.1 = 4 then Real.exp (-3 / 2 * β * ω) else 0) := by
      intro e
      rcases heven_vals e with h | h | h <;> simp [f, h] <;> ring_nf
    unfold Z_part
    change ∑ e : Even32, f e = _
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_ite, Finset.sum_ite]
    simp only [Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    change (s0.card : ℝ) * _ + (s2.card : ℝ) * _ + (s4.card : ℝ) * _ = _
    rw [hc0, hc2, hc4]
    norm_num
  have he8 : Z_part (fun _ : E8Root240 => c) β = 240 * Real.exp (-β * c) ∧
      (∀ r : E8Root240, gibbsDist (fun _ : E8Root240 => c) β r = 1 / 240) ∧
      shannonEntropy (gibbsDist (fun _ : E8Root240 => c) β) = Real.log 240 := by
    have hZ : Z_part (fun _ : E8Root240 => c) β = 240 * Real.exp (-β * c) := by
      unfold Z_part
      rw [Finset.sum_const, Finset.card_univ, E8Root240_card5, nsmul_eq_mul]
      norm_num
    have hg : ∀ r : E8Root240, gibbsDist (fun _ : E8Root240 => c) β r = 1 / 240 := fun r => by
      unfold gibbsDist
      rw [hZ, div_eq_mul_inv, mul_inv, mul_comm (240 : ℝ)⁻¹, ← mul_assoc,
        mul_inv_cancel₀ (Real.exp_pos _).ne', one_mul, one_div]
    have hH : shannonEntropy (gibbsDist (fun _ : E8Root240 => c) β) = Real.log 240 := by
      unfold shannonEntropy
      simp_rw [hg]
      rw [Finset.sum_const, Finset.card_univ, E8Root240_card5, nsmul_eq_mul]
      simp only [Real.negMulLog, one_div, Real.log_inv]
      ring
    exact ⟨hZ, hg, hH⟩
  exact ⟨hspin, heven, he8⟩

private lemma second_law_doubly_stochastic {S : Type*} [Fintype S]
    (p : S → ℝ) (M : Matrix S S ℝ) (hp : IsProbDist p) (hM : IsDoublyStochastic M) :
    IsProbDist (M *ᵥ p) ∧ shannonEntropy p ≤ shannonEntropy (M *ᵥ p) := by
  have hnn : ∀ i : S, 0 ≤ (M *ᵥ p) i := fun i =>
    Finset.sum_nonneg fun j _ => mul_nonneg (hM.1 i j) (hp.1 j)
  have hsum : ∑ i : S, (M *ᵥ p) i = 1 := by
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_comm]
    have hcol : ∀ j : S, (∑ i : S, M i j * p j) = p j := fun j => by
      rw [← Finset.sum_mul, hM.2.2 j, one_mul]
    simp_rw [hcol]
    exact hp.2
  have hjen : shannonEntropy p ≤ shannonEntropy (M *ᵥ p) := by
    have hle_i : ∀ i : S, ∑ j : S, M i j * Real.negMulLog (p j) ≤ Real.negMulLog ((M *ᵥ p) i) := by
      intro i
      simpa only [smul_eq_mul, Matrix.mulVec, dotProduct] using
        Real.concaveOn_negMulLog.le_map_sum (fun j _ => hM.1 i j) (hM.2.1 i)
          (fun j _ => Set.mem_Ici.mpr (hp.1 j))
    have hsum_le := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hle_i i
    have hlhs : (∑ i : S, ∑ j : S, M i j * Real.negMulLog (p j)) = shannonEntropy p := by
      rw [Finset.sum_comm]
      unfold shannonEntropy
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_mul, hM.2.2 j, one_mul]
    rw [hlhs] at hsum_le
    exact hsum_le
  exact ⟨⟨hnn, hsum⟩, hjen⟩

private lemma third_law_bounds {S : Type*} [Fintype S] [Nonempty S]
    (E : S → ℝ) (β : ℝ) (hβ : 0 ≤ β) :
    let E_min := Finset.univ.inf' Finset.univ_nonempty E
    let g0 := (Finset.univ.filter fun s => E s = E_min).card
    0 < g0 ∧
    Real.log (g0 : ℝ) ≤ shannonEntropy (gibbsDist E β) ∧
    (∀ [DecidableEq S] (s₀ : S), (∀ s : S, s ≠ s₀ → E s₀ < E s) →
      0 ≤ shannonEntropy (gibbsDist E β) ∧
      shannonEntropy (gibbsDist E β) ≤
        ∑ s ∈ Finset.univ.erase s₀, (β * (E s - E s₀) + 1) * Real.exp (-β * (E s - E s₀))) := by
  intro E_min g0
  obtain ⟨s_min, _, hs_min⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty E
  have hg0_pos : 0 < g0 := Finset.card_pos.mpr ⟨s_min, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs_min.symm⟩⟩
  have hE_ge : ∀ s : S, E_min ≤ E s := fun s => Finset.inf'_le E (Finset.mem_univ s)
  obtain ⟨hgP, _⟩ := gibbsDist_isProbDist E β
  have hH_eq := (klDiv_gibbs_identity (gibbsDist E β) E β hgP).2.1
  have hgap_nn : 0 ≤ meanEnergy (gibbsDist E β) E - E_min := by
    have heq : meanEnergy (gibbsDist E β) E - E_min = ∑ s : S, gibbsDist E β s * (E s - E_min) := by
      have ht : ∀ s : S, gibbsDist E β s * (E s - E_min) = gibbsDist E β s * E s - E_min * gibbsDist E β s :=
        fun s => by ring
      simp_rw [ht, Finset.sum_sub_distrib, ← Finset.mul_sum, hgP.2, mul_one]
      rfl
    rw [heq]
    exact Finset.sum_nonneg fun s _ => mul_nonneg (hgP.1 s) (sub_nonneg.mpr (hE_ge s))
  let Z_shift : ℝ := ∑ s : S, Real.exp (-β * (E s - E_min))
  have hZ_shift_eq : Z_shift = Real.exp (β * E_min) * Z_part E β := by
    unfold Z_part
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Real.exp_add]; congr 1; ring
  have hZ_shift_ge : (g0 : ℝ) ≤ Z_shift := by
    let S0 := Finset.univ.filter fun s : S => E s = E_min
    have hsub : ∑ s ∈ S0, Real.exp (-β * (E s - E_min)) ≤ Z_shift :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => (Real.exp_pos _).le
    have hS0 : ∑ s ∈ S0, Real.exp (-β * (E s - E_min)) = (g0 : ℝ) := by
      have hterm : ∀ s ∈ S0, Real.exp (-β * (E s - E_min)) = 1 := fun s hs => by
        rw [(Finset.mem_filter.mp hs).2, sub_self, mul_zero, Real.exp_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]
    linarith
  have hlog_ge : Real.log (g0 : ℝ) ≤ β * E_min + Real.log (Z_part E β) := by
    have hg0R : (0 : ℝ) < (g0 : ℝ) := by exact_mod_cast hg0_pos
    have hlog := Real.log_le_log hg0R hZ_shift_ge
    rw [hZ_shift_eq, Real.log_mul (Real.exp_pos _).ne' (Z_part_pos E β).ne', Real.log_exp] at hlog
    exact hlog
  have hH_ge : Real.log (g0 : ℝ) ≤ shannonEntropy (gibbsDist E β) := by
    rw [hH_eq]
    have hb := mul_nonneg hβ hgap_nn
    linarith
  refine ⟨hg0_pos, hH_ge, ?_⟩
  intro _ s₀ hs₀
  refine ⟨shannonEntropy_nonneg (gibbsDist E β) hgP, ?_⟩
  let Z0 : ℝ := ∑ s : S, Real.exp (-β * (E s - E s₀))
  have hZ0_eq : Z0 = Real.exp (β * E s₀) * Z_part E β := by
    unfold Z_part
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Real.exp_add]; congr 1; ring
  have hZ0_ge1 : 1 ≤ Z0 := by
    have hterm := Finset.single_le_sum (fun s _ => (Real.exp_pos (-β * (E s - E s₀))).le)
      (Finset.mem_univ s₀)
    simp only [sub_self, mul_zero, Real.exp_zero] at hterm
    exact hterm
  have hH_shift : shannonEntropy (gibbsDist E β) =
      β * (∑ s ∈ Finset.univ.erase s₀, gibbsDist E β s * (E s - E s₀)) + Real.log Z0 := by
    have hsum_d : meanEnergy (gibbsDist E β) E - E s₀ =
        ∑ s ∈ Finset.univ.erase s₀, gibbsDist E β s * (E s - E s₀) := by
      have heq : meanEnergy (gibbsDist E β) E - E s₀ = ∑ s : S, gibbsDist E β s * (E s - E s₀) := by
        have ht : ∀ s : S, gibbsDist E β s * (E s - E s₀) = gibbsDist E β s * E s - E s₀ * gibbsDist E β s :=
          fun s => by ring
        simp_rw [ht, Finset.sum_sub_distrib, ← Finset.mul_sum, hgP.2, mul_one]
        rfl
      rw [heq, ← Finset.add_sum_erase Finset.univ (fun s => gibbsDist E β s * (E s - E s₀)) (Finset.mem_univ s₀)]
      simp
    rw [hH_eq, hZ0_eq, Real.log_mul (Real.exp_pos _).ne' (Z_part_pos E β).ne', Real.log_exp]
    linear_combination β * hsum_d
  have hp_le : ∀ s : S, gibbsDist E β s ≤ Real.exp (-β * (E s - E s₀)) := by
    intro s
    have h1 : gibbsDist E β s = Real.exp (-β * (E s - E s₀)) / Z0 := by
      unfold gibbsDist
      rw [hZ0_eq]
      have hex : Real.exp (-β * (E s - E s₀)) = Real.exp (β * E s₀) * Real.exp (-β * E s) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hex, mul_div_mul_left _ _ (Real.exp_pos _).ne']
    rw [h1]
    exact div_le_self (Real.exp_pos _).le hZ0_ge1
  have hlog_le : Real.log Z0 ≤ ∑ s ∈ Finset.univ.erase s₀, Real.exp (-β * (E s - E s₀)) := by
    have h1 := Real.log_le_sub_one_of_pos (by linarith : 0 < Z0)
    have hZ0_split : Z0 - 1 = ∑ s ∈ Finset.univ.erase s₀, Real.exp (-β * (E s - E s₀)) := by
      dsimp only [Z0]
      rw [← Finset.add_sum_erase Finset.univ (fun s => Real.exp (-β * (E s - E s₀))) (Finset.mem_univ s₀)]
      simp
    linarith
  have hsum1 : ∑ s ∈ Finset.univ.erase s₀, gibbsDist E β s * (E s - E s₀) ≤
      ∑ s ∈ Finset.univ.erase s₀, Real.exp (-β * (E s - E s₀)) * (E s - E s₀) := by
    refine Finset.sum_le_sum fun s hs => ?_
    have hne : s ≠ s₀ := (Finset.mem_erase.mp hs).1
    exact mul_le_mul_of_nonneg_right (hp_le s) (sub_pos.mpr (hs₀ s hne)).le
  rw [hH_shift]
  have hmul_le : β * ∑ s ∈ Finset.univ.erase s₀, gibbsDist E β s * (E s - E s₀) ≤
      β * ∑ s ∈ Finset.univ.erase s₀, Real.exp (-β * (E s - E s₀)) * (E s - E s₀) :=
    mul_le_mul_of_nonneg_left hsum1 hβ
  have hrhs_eq : β * (∑ s ∈ Finset.univ.erase s₀, Real.exp (-β * (E s - E s₀)) * (E s - E s₀)) +
        ∑ s ∈ Finset.univ.erase s₀, Real.exp (-β * (E s - E s₀)) =
      ∑ s ∈ Finset.univ.erase s₀, (β * (E s - E s₀) + 1) * Real.exp (-β * (E s - E s₀)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => by ring
  linarith

/-- Left marginal `p_S(s) = ∑_b ρ(s, b)` of a joint distribution on `S × B`. -/
def marginalL {S B : Type*} [Fintype B] (ρ : S × B → ℝ) (s : S) : ℝ :=
  ∑ b : B, ρ (s, b)

/-- Right marginal `p_B(b) = ∑_s ρ(s, b)` of a joint distribution on `S × B`. -/
def marginalR {S B : Type*} [Fintype S] (ρ : S × B → ℝ) (b : B) : ℝ :=
  ∑ s : S, ρ (s, b)

/-- Permutation matrix `M_σ i j = 1` iff `i = σ j` representing any bijective joint evolution. -/
def permMatrix5 {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) : Matrix α α ℝ :=
  Matrix.of fun i j => if i = σ j then 1 else 0

private lemma marginal_isProbDist {S B : Type*} [Fintype S] [Fintype B]
    (ρ : S × B → ℝ) (hρ : IsProbDist ρ) :
    IsProbDist (marginalL ρ) ∧ IsProbDist (marginalR ρ) := by
  refine ⟨⟨fun s => Finset.sum_nonneg fun b _ => hρ.1 (s, b), ?_⟩,
          ⟨fun b => Finset.sum_nonneg fun s _ => hρ.1 (s, b), ?_⟩⟩
  · simpa [marginalL, ← Fintype.sum_prod_type] using hρ.2
  · rw [show (∑ b : B, marginalR ρ b) = ∑ s : S, ∑ b : B, ρ (s, b) from by
        unfold marginalR; exact Finset.sum_comm]
    simpa [← Fintype.sum_prod_type] using hρ.2

private lemma shannonEntropy_prod5 {S₁ S₂ : Type*} [Fintype S₁] [Fintype S₂]
    (p₁ : S₁ → ℝ) (p₂ : S₂ → ℝ) (hp₁ : IsProbDist p₁) (hp₂ : IsProbDist p₂) :
    shannonEntropy (fun p : S₁ × S₂ => p₁ p.1 * p₂ p.2) =
      shannonEntropy p₁ + shannonEntropy p₂ := by
  unfold shannonEntropy
  rw [Fintype.sum_prod_type]
  have hterm : ∀ s₁ : S₁, (∑ s₂ : S₂, Real.negMulLog (p₁ s₁ * p₂ s₂)) =
      Real.negMulLog (p₁ s₁) + p₁ s₁ * ∑ s₂ : S₂, Real.negMulLog (p₂ s₂) := by
    intro s₁
    have hmul : ∀ s₂ : S₂, Real.negMulLog (p₁ s₁ * p₂ s₂) =
        p₂ s₂ * Real.negMulLog (p₁ s₁) + p₁ s₁ * Real.negMulLog (p₂ s₂) :=
      fun s₂ => Real.negMulLog_mul (p₁ s₁) (p₂ s₂)
    simp_rw [hmul, Finset.sum_add_distrib, ← Finset.sum_mul, hp₂.2, one_mul, ← Finset.mul_sum]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, hp₁.2, one_mul]

private lemma shannonEntropy_uniform5 {S : Type*} [Fintype S] [Nonempty S] :
    IsProbDist (fun _ : S => (1 : ℝ) / Fintype.card S) ∧
    shannonEntropy (fun _ : S => (1 : ℝ) / Fintype.card S) = Real.log (Fintype.card S : ℝ) := by
  have hcpos : (0 : ℝ) < (Fintype.card S : ℝ) := by positivity
  refine ⟨⟨fun _ => by positivity, ?_⟩, ?_⟩
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, one_div, mul_inv_cancel₀ hcpos.ne']
  · unfold shannonEntropy
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp only [Real.negMulLog, one_div, Real.log_inv]
    field_simp [hcpos.ne']

private lemma shannonEntropy_pure5 {S : Type*} [Fintype S] [DecidableEq S] (s₀ : S) :
    shannonEntropy (Pi.single s₀ (1 : ℝ)) = 0 := by
  unfold shannonEntropy
  refine Finset.sum_eq_zero fun s _ => ?_
  by_cases hs : s = s₀
  · subst hs; simp [Pi.single_eq_same, Real.negMulLog]
  · simp [Pi.single_eq_of_ne hs, Real.negMulLog]

private lemma permMatrix5_doublyStochastic {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) :
    IsDoublyStochastic (permMatrix5 σ) := by
  refine ⟨fun i j => ?_, fun i => ?_, fun j => ?_⟩
  · unfold permMatrix5; dsimp only [Matrix.of_apply]; split_ifs <;> norm_num
  · unfold permMatrix5; simp only [Matrix.of_apply]
    rw [Finset.sum_eq_single (σ.symm i)]
    · rw [if_pos (by simp)]
    · intro j _ hj
      have hne : i ≠ σ j := fun h => hj (σ.symm_apply_eq.mpr h).symm
      rw [if_neg hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · unfold permMatrix5; simp only [Matrix.of_apply]
    rw [Finset.sum_eq_single (σ j)]
    · rw [if_pos rfl]
    · intro i _ hi; rw [if_neg hi]
    · intro hm; exact absurd (Finset.mem_univ _) hm

private lemma shannonEntropy_subadditivity {S B : Type*} [Fintype S] [Fintype B]
    (ρ : S × B → ℝ) (hρ : IsProbDist ρ) :
    shannonEntropy ρ ≤ shannonEntropy (marginalL ρ) + shannonEntropy (marginalR ρ) := by
  let pS := marginalL ρ
  let pB := marginalR ρ
  obtain ⟨hpS, hpB⟩ := marginal_isProbDist ρ hρ
  let term : S → B → ℝ := fun s b =>
    ρ (s, b) * (Real.log (ρ (s, b)) - Real.log (pS s) - Real.log (pB b)) -
      (ρ (s, b) - pS s * pB b)
  have hterm_nn : ∀ s b, 0 ≤ term s b := by
    intro s b
    by_cases hr : ρ (s, b) = 0
    · dsimp only [term]
      rw [hr, zero_mul, zero_sub, zero_sub, neg_neg]
      exact mul_nonneg (hpS.1 s) (hpB.1 b)
    · have hr_pos : 0 < ρ (s, b) := lt_of_le_of_ne (hρ.1 (s, b)) (Ne.symm hr)
      have hpS_ge : ρ (s, b) ≤ pS s :=
        Finset.single_le_sum (fun b' _ => hρ.1 (s, b')) (Finset.mem_univ b)
      have hpB_ge : ρ (s, b) ≤ pB b :=
        Finset.single_le_sum (fun s' _ => hρ.1 (s', b)) (Finset.mem_univ s)
      have hpS_pos : 0 < pS s := lt_of_lt_of_le hr_pos hpS_ge
      have hpB_pos : 0 < pB b := lt_of_lt_of_le hr_pos hpB_ge
      have hq_pos : 0 < pS s * pB b := mul_pos hpS_pos hpB_pos
      have hineq := Real.self_sub_one_le_mul_log (div_nonneg hr_pos.le hq_pos.le)
      have hmul := mul_le_mul_of_nonneg_left hineq hq_pos.le
      have hL : (pS s * pB b) * (ρ (s, b) / (pS s * pB b) - 1) = ρ (s, b) - pS s * pB b := by
        rw [mul_sub, mul_div_cancel₀ _ hq_pos.ne', mul_one]
      have hR : (pS s * pB b) * (ρ (s, b) / (pS s * pB b) * Real.log (ρ (s, b) / (pS s * pB b))) =
          ρ (s, b) * (Real.log (ρ (s, b)) - Real.log (pS s) - Real.log (pB b)) := by
        rw [← mul_assoc, mul_div_cancel₀ _ hq_pos.ne',
          Real.log_div hr_pos.ne' hq_pos.ne', Real.log_mul hpS_pos.ne' hpB_pos.ne']
        ring
      rw [hL, hR] at hmul
      dsimp only [term]
      linarith
  have hsum_nn : 0 ≤ ∑ s : S, ∑ b : B, term s b :=
    Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun b _ => hterm_nn s b
  have hdiff0 : (∑ s : S, ∑ b : B, (ρ (s, b) - pS s * pB b)) = 0 := by
    simp_rw [Finset.sum_sub_distrib]
    rw [← Fintype.sum_prod_type, hρ.2]
    have hprod : (∑ s : S, ∑ b : B, pS s * pB b) = 1 := by
      dsimp only [pS, pB]
      simp_rw [← Finset.mul_sum, hpB.2, mul_one]
      exact hpS.2
    rw [hprod, sub_self]
  have hsum_log : (∑ s : S, ∑ b : B,
      ρ (s, b) * (Real.log (ρ (s, b)) - Real.log (pS s) - Real.log (pB b))) =
      shannonEntropy pS + shannonEntropy pB - shannonEntropy ρ := by
    have hpt : ∀ s b, ρ (s, b) * (Real.log (ρ (s, b)) - Real.log (pS s) - Real.log (pB b)) =
        ρ (s, b) * Real.log (ρ (s, b)) - ρ (s, b) * Real.log (pS s) - ρ (s, b) * Real.log (pB b) :=
      fun s b => by ring
    simp_rw [hpt, Finset.sum_sub_distrib]
    have h1 : (∑ s : S, ∑ b : B, ρ (s, b) * Real.log (ρ (s, b))) = -shannonEntropy ρ := by
      rw [← Fintype.sum_prod_type (f := fun p : S × B => ρ p * Real.log (ρ p)),
        shannonEntropy_eq_neg_sum ρ, neg_neg]
    have h2 : (∑ s : S, ∑ b : B, ρ (s, b) * Real.log (pS s)) = -shannonEntropy pS := by
      simp_rw [← Finset.sum_mul]
      change (∑ s : S, pS s * Real.log (pS s)) = -shannonEntropy pS
      rw [shannonEntropy_eq_neg_sum pS, neg_neg]
    have h3 : (∑ s : S, ∑ b : B, ρ (s, b) * Real.log (pB b)) = -shannonEntropy pB := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul]
      have hm : ∀ b : B, (∑ s : S, ρ (s, b)) * Real.log (pB b) = pB b * Real.log (pB b) :=
        fun _ => rfl
      simp_rw [hm]
      rw [shannonEntropy_eq_neg_sum pB, neg_neg]
    rw [h1, h2, h3]
    ring
  have hsum_split : (∑ s : S, ∑ b : B, term s b) =
      (∑ s : S, ∑ b : B, ρ (s, b) * (Real.log (ρ (s, b)) - Real.log (pS s) - Real.log (pB b))) -
      (∑ s : S, ∑ b : B, (ρ (s, b) - pS s * pB b)) := by
    dsimp only [term]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.sum_sub_distrib]
  rw [hsum_split, hsum_log, hdiff0, sub_zero] at hsum_nn
  linarith

private lemma landauer_reeb_wolf {S B : Type*} [Fintype S] [Fintype B] [Nonempty B]
    (pS : S → ℝ) (E_B : B → ℝ) (β : ℝ) (hpS : IsProbDist pS) :
    let ρ₀ : S × B → ℝ := fun p => pS p.1 * gibbsDist E_B β p.2
    IsProbDist ρ₀ ∧
    (∀ ρ' : S × B → ℝ, IsProbDist ρ' → shannonEntropy ρ₀ ≤ shannonEntropy ρ' →
      shannonEntropy pS - shannonEntropy (marginalL ρ') ≤
        β * (meanEnergy (marginalR ρ') E_B - meanEnergy (gibbsDist E_B β) E_B)) ∧
    (∀ M : Matrix (S × B) (S × B) ℝ, IsDoublyStochastic M →
      let ρ' := M *ᵥ ρ₀
      IsProbDist ρ' ∧ shannonEntropy ρ₀ ≤ shannonEntropy ρ' ∧
      shannonEntropy pS - shannonEntropy (marginalL ρ') ≤
        β * (meanEnergy (marginalR ρ') E_B - meanEnergy (gibbsDist E_B β) E_B)) := by
  intro ρ₀
  obtain ⟨hgP, hgpos⟩ := gibbsDist_isProbDist E_B β
  have hρ₀P : IsProbDist ρ₀ := by
    refine ⟨fun p => mul_nonneg (hpS.1 p.1) (hgP.1 p.2), ?_⟩
    rw [Fintype.sum_prod_type]
    dsimp only [ρ₀]
    simp_rw [← Finset.mul_sum, hgP.2, mul_one, hpS.2]
  have hρ₀H : shannonEntropy ρ₀ = shannonEntropy pS + shannonEntropy (gibbsDist E_B β) :=
    shannonEntropy_prod5 pS (gibbsDist E_B β) hpS hgP
  have hgen : ∀ ρ' : S × B → ℝ, IsProbDist ρ' → shannonEntropy ρ₀ ≤ shannonEntropy ρ' →
      shannonEntropy pS - shannonEntropy (marginalL ρ') ≤
        β * (meanEnergy (marginalR ρ') E_B - meanEnergy (gibbsDist E_B β) E_B) := by
    intro ρ' hρ' hH
    obtain ⟨_, hpB'⟩ := marginal_isProbDist ρ' hρ'
    have hsub := shannonEntropy_subadditivity ρ' hρ'
    obtain ⟨_, _, hkl_id⟩ := klDiv_gibbs_identity (marginalR ρ') E_B β hpB'
    have hkl_nn := (gibbs_inequality (marginalR ρ') (gibbsDist E_B β) hpB' hgP hgpos).1
    have hneg : β * (meanEnergy (gibbsDist E_B β) E_B - meanEnergy (marginalR ρ') E_B) =
        -(β * (meanEnergy (marginalR ρ') E_B - meanEnergy (gibbsDist E_B β) E_B)) := by ring
    rw [hneg] at hkl_id
    linarith
  refine ⟨hρ₀P, hgen, fun M hM => ?_⟩
  intro ρ'
  obtain ⟨hρ'P, hρ'H⟩ := second_law_doubly_stochastic ρ₀ M hρ₀P hM
  exact ⟨hρ'P, hρ'H, hgen ρ' hρ'P hρ'H⟩

private lemma landauer_reset_witness_2x4 :
    let E_B : Fin 4 → ℝ := ![0, 4, 4, 4]
    let pS : Fin 2 → ℝ := fun _ => 1 / 2
    let ρ₀ : Fin 2 × Fin 4 → ℝ := fun p => pS p.1 * gibbsDist E_B 1 p.2
    let ρ₁ : Fin 2 × Fin 4 → ℝ := fun p => if p.1 = 0 then (1 / 4 : ℝ) else 0
    IsProbDist pS ∧ IsProbDist ρ₀ ∧ IsProbDist ρ₁ ∧
    marginalL ρ₁ = Pi.single 0 1 ∧
    shannonEntropy ρ₀ ≤ shannonEntropy ρ₁ ∧
    meanEnergy (marginalR ρ₁) E_B - meanEnergy (gibbsDist E_B 1) E_B =
      3 - (12 * Real.exp (-4)) / (1 + 3 * Real.exp (-4)) ∧
    Real.log 2 ≤ meanEnergy (marginalR ρ₁) E_B - meanEnergy (gibbsDist E_B 1) E_B := by
  intro E_B pS ρ₀ ρ₁
  have hpS : IsProbDist pS := ⟨fun _ => by positivity, by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, pS]; norm_num⟩
  obtain ⟨hgP, _⟩ := gibbsDist_isProbDist E_B 1
  obtain ⟨hρ₀P, hgen, _⟩ := landauer_reeb_wolf pS E_B 1 hpS
  have hρ₁P : IsProbDist ρ₁ := by
    refine ⟨fun p => ?_, ?_⟩
    · dsimp only [ρ₁]; split_ifs <;> positivity
    · rw [Fintype.sum_prod_type]
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, ρ₁]
      norm_num
  have hmL : marginalL ρ₁ = Pi.single 0 1 := by
    ext s
    fin_cases s
    · change marginalL ρ₁ 0 = (Pi.single (0 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) 0
      simp only [marginalL, ρ₁, ↓reduceIte, Pi.single_eq_same, Fin.sum_univ_four]
      norm_num
    · change marginalL ρ₁ 1 = (Pi.single (0 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) 1
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [marginalL, ρ₁, if_neg h10, Fin.sum_univ_four, Pi.single_eq_of_ne h10]
      norm_num
  have hS_H : shannonEntropy pS = Real.log 2 := by
    have h := (shannonEntropy_uniform5 (S := Fin 2)).2
    simpa [pS] using h
  have h_rho0_H : shannonEntropy ρ₀ = Real.log 2 + shannonEntropy (gibbsDist E_B 1) := by
    rw [show ρ₀ = fun p : Fin 2 × Fin 4 => pS p.1 * gibbsDist E_B 1 p.2 from rfl,
      shannonEntropy_prod5 pS (gibbsDist E_B 1) hpS hgP, hS_H]
  have h_rho1_H : shannonEntropy ρ₁ = 2 * Real.log 2 := by
    have hnml4 : Real.negMulLog (1 / 4 : ℝ) = (1 / 2 : ℝ) * Real.log 2 := by
      simp only [Real.negMulLog, one_div, Real.log_inv]
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
      norm_num; ring
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    unfold shannonEntropy
    rw [Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, Fin.sum_univ_four, ρ₁, ↓reduceIte, if_neg h10,
      Real.negMulLog_zero]
    rw [hnml4]
    ring
  have hE_eq : ∀ b : Fin 4, E_B b = if b = 0 then 0 else 4 := fun b => by
    fin_cases b <;> rfl
  have htb := (third_law_bounds E_B 1 (by norm_num)).2.2 0 (fun b hb => by
    fin_cases b
    · exact absurd rfl hb
    · change E_B 0 < E_B 1; rw [hE_eq 0, hE_eq 1]; norm_num
    · change E_B 0 < E_B 2; rw [hE_eq 0, hE_eq 2]; norm_num
    · change E_B 0 < E_B 3; rw [hE_eq 0, hE_eq 3]; norm_num)
  have hers : (Finset.univ.erase (0 : Fin 4) : Finset (Fin 4)) = {1, 2, 3} := by decide
  rw [hers, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at htb
  rw [hE_eq 0, hE_eq 1, hE_eq 2, hE_eq 3] at htb
  norm_num at htb
  have hH_B_le : shannonEntropy (gibbsDist E_B 1) ≤ 15 * Real.exp (-4) := by
    have hbd := htb.2
    linarith
  have hexp4_lb : (103 / 3 : ℝ) ≤ Real.exp 4 := by
    have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 4) 5
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hs
    norm_num at hs
    exact hs
  have hexp4_pos : 0 < Real.exp 4 := Real.exp_pos 4
  have hlog2_lb : (2 / 3 : ℝ) ≤ Real.log 2 := by
    have hl := Real.le_log_one_add_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)
    norm_num at hl
    exact hl
  have hexp_bound : 15 * Real.exp (-4) ≤ Real.log 2 := by
    rw [Real.exp_neg, ← div_eq_mul_inv]
    have hdiv : 15 / Real.exp 4 ≤ 15 / (103 / 3 : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hexp4_lb
    linarith
  have hH_mono : shannonEntropy ρ₀ ≤ shannonEntropy ρ₁ := by
    rw [h_rho0_H, h_rho1_H]
    linarith
  have hZ : Z_part E_B 1 = 1 + 3 * Real.exp (-4) := by
    unfold Z_part
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, E_B, Matrix.cons_val_zero,
      Matrix.cons_val_succ]
    norm_num [Real.exp_zero]
    ring
  have hmE_B : meanEnergy (gibbsDist E_B 1) E_B = (12 * Real.exp (-4)) / (1 + 3 * Real.exp (-4)) := by
    unfold meanEnergy gibbsDist
    rw [hZ]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, E_B, Matrix.cons_val_zero,
      Matrix.cons_val_succ]
    norm_num
    ring
  have hmE_R : meanEnergy (marginalR ρ₁) E_B = 3 := by
    have hmRb : ∀ b : Fin 4, marginalR ρ₁ b = 1 / 4 := fun b => by
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [marginalR, Fin.sum_univ_two, ρ₁, ↓reduceIte, if_neg h10, add_zero]
    unfold meanEnergy
    simp_rw [hmRb]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, E_B, Matrix.cons_val_zero,
      Matrix.cons_val_succ]
    norm_num
  have hheat : Real.log 2 ≤ meanEnergy (marginalR ρ₁) E_B - meanEnergy (gibbsDist E_B 1) E_B := by
    have hlrw := hgen ρ₁ hρ₁P hH_mono
    rw [hmL, shannonEntropy_pure5 (0 : Fin 2), hS_H, sub_zero, one_mul] at hlrw
    exact hlrw
  refine ⟨hpS, hρ₀P, hρ₁P, hmL, hH_mono, ?_, hheat⟩
  rw [hmE_R, hmE_B]

/-- **Headline Theorem 5 (`CleanCrystal_BoltzmannDistribution_MaxEntropy_And_LawsOfThermodynamics`, `CRY-177` / `WAL-159`, `CRY-110` / `WAL-009`, plus `CRY-066` thermodynamic heat, `shape, not a result`):**
1. **Gibbs Inequality, Boltzmann Maximum-Entropy Theorem, and Helmholtz Free-Energy Minimum (`CRY-177`):**
   - `0 ≤ klDiv p q` with `klDiv p q = 0 ↔ p = q` for strictly positive `q`.
   - Among ALL distributions `p` sharing the mean energy `meanEnergy p E = meanEnergy (gibbsDist E β) E`,
     `shannonEntropy p ≤ shannonEntropy (gibbsDist E β)` with equality iff `p = gibbsDist E β`.
   - For `β > 0`, Helmholtz free energy `⟨E⟩_p - (1/β) H(p) ≥ -(1/β) log Z(E, β)` with equality iff
     `p = gibbsDist E β`.
   - Direct clean-crystal instantiations on `E_{12}` `H_spin_E12 E0` (`Z = 1 + exp(-β E0)`,
     `⟨E⟩ = E0 / (exp(β E0) + 1)`), `Even32` `copy1` `16`-state `Cl(10)` occupation spectrum
     (`Z = exp(5βω/2) + 10 exp(βω/2) + 5 exp(-3βω/2)`), and `E8Root240` (`log 240`).
2. **The Four Laws of Thermodynamics (`CRY-110`):**
   - **0th Law:** `ThermalEq` (`β₁ = β₂`) is an equivalence relation; product systems `E₁ ⊕ E₂`
     factorize `Z(E₁ ⊕ E₂, β) = Z(E₁, β) Z(E₂, β)`, `gibbsDist = p₁ ⊗ p₂`, and add entropy
     `H(p₁ ⊗ p₂) = H(p₁) + H(p₂)`.
   - **1st Law:** Exact energy differential `⟨E'⟩_{p'} - ⟨E⟩_p = ΔQ + ΔW`, statistical identity
     `HasDerivAt (fun b => Real.log (Z_part E b)) (-⟨E⟩_{p_B}) β`, and Clausius inequality
     `β (⟨E⟩_{p'} - ⟨E⟩_{p_B}) - (H(p') - H(p_B)) = klDiv p' p_B ≥ 0`.
   - **2nd Law:** Every doubly stochastic channel `M` (including ALL unitary measurement channels
     `M i j = ‖U i j‖^2`) preserves probabilities and never decreases Shannon entropy:
     `shannonEntropy p ≤ shannonEntropy (M *ᵥ p)`; all states obey `shannonEntropy p ≤ Real.log |S|`
     (instantiated on `Even32` `log 16`, `E8Root240` `log 240`, `FCC12` `log 864`).
   - **3rd Law (Nernst):** Ground-state degeneracy bound `Real.log g_0 ≤ shannonEntropy (gibbsDist E β)`
     for ALL `β ≥ 0`; unique-ground-state vanishing `H ≤ (β E0 + 1) exp(-β E0)` on `H_spin_E12` (`E0 > 0`)
     with explicit `∀ ε > 0, ∃ B, ∀ β ≥ B, H ≤ ε`.
3. **Thermodynamic Landauer-Reeb-Wolf Heat Bound (`CRY-066` thermodynamic heat, `shape, not a result`):**
   - Proves exact Shannon subadditivity `H(ρ) ≤ H(marginalL ρ) + H(marginalR ρ)` for ALL joint
     distributions `ρ` on `S × B`.
   - For ANY system `S` initially uncorrelated with a thermal bath `(B, E_B, β)` and evolving under
     ANY entropy-non-decreasing joint map (including EVERY doubly stochastic channel `M` and EVERY
     bijective joint permutation `σ : Equiv.Perm (S × B)`), bath heat dissipation satisfies
     `β * (⟨E_B⟩_{p_B'} - ⟨E_B⟩_{p_B}) ≥ H(p_S) - H(p_S')`.
   - Resetting uniform `S` to a pure state dissipates heat `ΔQ_B ≥ (1/β) * Real.log |S|` (`β > 0`),
     instantiated on `Bool` (`(1/β) log 2`), `Even32` (`(1/β) log 16`), `E8Root240` (`(1/β) log 240`),
     and `FCC12` (`(1/β) log 864`), plus an explicit `Fin 2 × Fin 4` (`E_B = ![0,4,4,4], β = 1`) reset
     witness dissipating `3 - 12 exp(-4)/(1 + 3 exp(-4)) ≥ log 2`. -/
theorem CleanCrystal_BoltzmannDistribution_MaxEntropy_And_LawsOfThermodynamics :
    ((∀ {S : Type} [Fintype S] (p q : S → ℝ),
        IsProbDist p → IsProbDist q → (∀ s, 0 < q s) →
        0 ≤ klDiv p q ∧ (klDiv p q = 0 ↔ p = q)) ∧
      (∀ {S : Type} [Fintype S] [Nonempty S] (p E : S → ℝ) (β : ℝ),
        IsProbDist p →
        (meanEnergy p E = meanEnergy (gibbsDist E β) E →
          shannonEntropy p ≤ shannonEntropy (gibbsDist E β) ∧
          (shannonEntropy p = shannonEntropy (gibbsDist E β) ↔ p = gibbsDist E β)) ∧
        (0 < β →
          -(1 / β) * Real.log (Z_part E β) ≤ meanEnergy p E - (1 / β) * shannonEntropy p ∧
          (meanEnergy p E - (1 / β) * shannonEntropy p = -(1 / β) * Real.log (Z_part E β) ↔
            p = gibbsDist E β))) ∧
      (∀ E0 ω c β : ℝ,
        (Z_part (![0, E0] : Fin 2 → ℝ) β = 1 + Real.exp (-β * E0) ∧
          meanEnergy (gibbsDist ![0, E0] β) ![0, E0] = E0 / (Real.exp (β * E0) + 1)) ∧
        (Z_part (fun e : Even32 => ω * ((popcount5 e.1 : ℝ) - 5 / 2)) β =
          Real.exp (5 / 2 * β * ω) + 10 * Real.exp (1 / 2 * β * ω) + 5 * Real.exp (-3 / 2 * β * ω)) ∧
        (Z_part (fun _ : E8Root240 => c) β = 240 * Real.exp (-β * c) ∧
          shannonEntropy (gibbsDist (fun _ : E8Root240 => c) β) = Real.log 240))) ∧
    ((Equivalence ThermalEq ∧
        ∀ {S₁ S₂ : Type} [Fintype S₁] [Fintype S₂] [Nonempty S₁] [Nonempty S₂]
          (E₁ : S₁ → ℝ) (E₂ : S₂ → ℝ) (p₁ : S₁ → ℝ) (p₂ : S₂ → ℝ) (β : ℝ),
          Z_part (fun p : S₁ × S₂ => E₁ p.1 + E₂ p.2) β = Z_part E₁ β * Z_part E₂ β ∧
          (∀ s₁ s₂, gibbsDist (fun p : S₁ × S₂ => E₁ p.1 + E₂ p.2) β (s₁, s₂) =
            gibbsDist E₁ β s₁ * gibbsDist E₂ β s₂) ∧
          (IsProbDist p₁ → IsProbDist p₂ →
            shannonEntropy (fun p : S₁ × S₂ => p₁ p.1 * p₂ p.2) =
              shannonEntropy p₁ + shannonEntropy p₂)) ∧
      (∀ {S : Type} [Fintype S] [Nonempty S] (p p' E E' : S → ℝ) (β : ℝ),
        (meanEnergy p' E' - meanEnergy p E =
          (∑ s : S, (p' s - p s) * E s) + (∑ s : S, p' s * (E' s - E s))) ∧
        HasDerivAt (fun b => Real.log (Z_part E b)) (-meanEnergy (gibbsDist E β) E) β ∧
        (IsProbDist p' →
          β * (meanEnergy p' E - meanEnergy (gibbsDist E β) E) -
            (shannonEntropy p' - shannonEntropy (gibbsDist E β)) = klDiv p' (gibbsDist E β) ∧
          0 ≤ β * (meanEnergy p' E - meanEnergy (gibbsDist E β) E) -
            (shannonEntropy p' - shannonEntropy (gibbsDist E β)))) ∧
      ((∀ {S : Type} [Fintype S] (p : S → ℝ) (M : Matrix S S ℝ),
          IsProbDist p → IsDoublyStochastic M →
          IsProbDist (M *ᵥ p) ∧ shannonEntropy p ≤ shannonEntropy (M *ᵥ p)) ∧
        (∀ {S : Type} [Fintype S] [DecidableEq S] (U : Matrix S S ℂ),
          Uᴴ * U = 1 → U * Uᴴ = 1 →
          IsDoublyStochastic (Matrix.of fun i j : S => ‖U i j‖ ^ 2)) ∧
        (∀ {S : Type} [Fintype S] [Nonempty S] (p : S → ℝ),
          IsProbDist p → shannonEntropy p ≤ Real.log (Fintype.card S : ℝ)) ∧
        (∀ p : Even32 → ℝ, IsProbDist p → shannonEntropy p ≤ Real.log 16) ∧
        (∀ p : E8Root240 → ℝ, IsProbDist p → shannonEntropy p ≤ Real.log 240) ∧
        (∀ p : FCC12 → ℝ, IsProbDist p → shannonEntropy p ≤ Real.log 864)) ∧
      ((∀ {S : Type} [Fintype S] [Nonempty S] (E : S → ℝ) (β : ℝ), 0 ≤ β →
          let E_min := Finset.univ.inf' Finset.univ_nonempty E
          let g0 := (Finset.univ.filter fun s => E s = E_min).card
          0 < g0 ∧ Real.log (g0 : ℝ) ≤ shannonEntropy (gibbsDist E β)) ∧
        (∀ (E0 β : ℝ), 0 < E0 → 0 ≤ β →
          0 ≤ shannonEntropy (gibbsDist (![0, E0] : Fin 2 → ℝ) β) ∧
          shannonEntropy (gibbsDist (![0, E0] : Fin 2 → ℝ) β) ≤ (β * E0 + 1) * Real.exp (-β * E0)) ∧
        (∀ (E0 ε : ℝ), 0 < E0 → 0 < ε → ∃ B : ℝ, 0 ≤ B ∧ ∀ β : ℝ, B ≤ β →
          shannonEntropy (gibbsDist (![0, E0] : Fin 2 → ℝ) β) ≤ ε))) ∧
    ((∀ {S B : Type} [Fintype S] [Fintype B] (ρ : S × B → ℝ),
        IsProbDist ρ → shannonEntropy ρ ≤ shannonEntropy (marginalL ρ) + shannonEntropy (marginalR ρ)) ∧
      (∀ {S B : Type} [Fintype S] [Fintype B] [Nonempty B]
        (pS : S → ℝ) (E_B : B → ℝ) (β : ℝ) (ρ' : S × B → ℝ),
        IsProbDist pS → IsProbDist ρ' →
        shannonEntropy (fun p : S × B => pS p.1 * gibbsDist E_B β p.2) ≤ shannonEntropy ρ' →
        shannonEntropy pS - shannonEntropy (marginalL ρ') ≤
          β * (meanEnergy (marginalR ρ') E_B - meanEnergy (gibbsDist E_B β) E_B)) ∧
      (∀ {S B : Type} [Fintype S] [Fintype B] [Nonempty B]
        (pS : S → ℝ) (E_B : B → ℝ) (β : ℝ) (M : Matrix (S × B) (S × B) ℝ),
        IsProbDist pS → IsDoublyStochastic M →
        let ρ₀ : S × B → ℝ := fun p => pS p.1 * gibbsDist E_B β p.2
        let ρ' := M *ᵥ ρ₀
        IsProbDist ρ' ∧ shannonEntropy ρ₀ ≤ shannonEntropy ρ' ∧
        shannonEntropy pS - shannonEntropy (marginalL ρ') ≤
          β * (meanEnergy (marginalR ρ') E_B - meanEnergy (gibbsDist E_B β) E_B)) ∧
      (∀ {S B : Type} [Fintype S] [Fintype B] [DecidableEq S] [DecidableEq B] [Nonempty B]
        (pS : S → ℝ) (E_B : B → ℝ) (β : ℝ) (σ : Equiv.Perm (S × B)),
        IsProbDist pS →
        let ρ' := permMatrix5 σ *ᵥ (fun p : S × B => pS p.1 * gibbsDist E_B β p.2)
        shannonEntropy pS - shannonEntropy (marginalL ρ') ≤
          β * (meanEnergy (marginalR ρ') E_B - meanEnergy (gibbsDist E_B β) E_B)) ∧
      (∀ {S B : Type} [Fintype S] [Fintype B] [DecidableEq S] [Nonempty S] [Nonempty B]
        (E_B : B → ℝ) (β : ℝ) (s₀ : S) (ρ' : S × B → ℝ),
        IsProbDist ρ' →
        shannonEntropy (fun p : S × B => (1 / (Fintype.card S : ℝ)) * gibbsDist E_B β p.2) ≤
          shannonEntropy ρ' →
        marginalL ρ' = Pi.single s₀ 1 →
        Real.log (Fintype.card S : ℝ) ≤
          β * (meanEnergy (marginalR ρ') E_B - meanEnergy (gibbsDist E_B β) E_B) ∧
        (0 < β → (1 / β) * Real.log (Fintype.card S : ℝ) ≤
          meanEnergy (marginalR ρ') E_B - meanEnergy (gibbsDist E_B β) E_B)) ∧
      (∀ {B : Type} [Fintype B] [Nonempty B] (E_B : B → ℝ) (β : ℝ), 0 < β →
        (∀ (b₀ : Bool) (ρ' : Bool × B → ℝ), IsProbDist ρ' →
          shannonEntropy (fun p : Bool × B => (1 / 2 : ℝ) * gibbsDist E_B β p.2) ≤ shannonEntropy ρ' →
          marginalL ρ' = Pi.single b₀ 1 →
          (1 / β) * Real.log 2 ≤ meanEnergy (marginalR ρ') E_B - meanEnergy (gibbsDist E_B β) E_B) ∧
        (∀ (e₀ : Even32) (ρ' : Even32 × B → ℝ), IsProbDist ρ' →
          shannonEntropy (fun p : Even32 × B => (1 / 16 : ℝ) * gibbsDist E_B β p.2) ≤ shannonEntropy ρ' →
          marginalL ρ' = Pi.single e₀ 1 →
          (1 / β) * Real.log 16 ≤ meanEnergy (marginalR ρ') E_B - meanEnergy (gibbsDist E_B β) E_B) ∧
        (∀ (r₀ : E8Root240) (ρ' : E8Root240 × B → ℝ), IsProbDist ρ' →
          shannonEntropy (fun p : E8Root240 × B => (1 / 240 : ℝ) * gibbsDist E_B β p.2) ≤ shannonEntropy ρ' →
          marginalL ρ' = Pi.single r₀ 1 →
          (1 / β) * Real.log 240 ≤ meanEnergy (marginalR ρ') E_B - meanEnergy (gibbsDist E_B β) E_B) ∧
        (∀ (x₀ : FCC12) (ρ' : FCC12 × B → ℝ), IsProbDist ρ' →
          shannonEntropy (fun p : FCC12 × B => (1 / 864 : ℝ) * gibbsDist E_B β p.2) ≤ shannonEntropy ρ' →
          marginalL ρ' = Pi.single x₀ 1 →
          (1 / β) * Real.log 864 ≤ meanEnergy (marginalR ρ') E_B - meanEnergy (gibbsDist E_B β) E_B)) ∧
      (let E_B : Fin 4 → ℝ := ![0, 4, 4, 4]
       let pS : Fin 2 → ℝ := fun _ => 1 / 2
       let ρ₀ : Fin 2 × Fin 4 → ℝ := fun p => pS p.1 * gibbsDist E_B 1 p.2
       let ρ₁ : Fin 2 × Fin 4 → ℝ := fun p => if p.1 = 0 then (1 / 4 : ℝ) else 0
       IsProbDist pS ∧ IsProbDist ρ₀ ∧ IsProbDist ρ₁ ∧
       marginalL ρ₁ = Pi.single 0 1 ∧
       shannonEntropy ρ₀ ≤ shannonEntropy ρ₁ ∧
       meanEnergy (marginalR ρ₁) E_B - meanEnergy (gibbsDist E_B 1) E_B =
         3 - (12 * Real.exp (-4)) / (1 + 3 * Real.exp (-4)) ∧
       Real.log 2 ≤ meanEnergy (marginalR ρ₁) E_B - meanEnergy (gibbsDist E_B 1) E_B)) := by
  have heq_th : Equivalence ThermalEq := ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩
  have he8_ne : Nonempty E8Root240 := Fintype.card_pos_iff.mp (by rw [E8Root240_card5]; norm_num)
  have hev_ne : Nonempty Even32 := ⟨⟨0, by decide⟩⟩
  have hfcc_ne : Nonempty FCC12 := ⟨0⟩
  have hev_card : Fintype.card Even32 = 16 :=
    CleanCrystal_PauliExclusion_Cl10_CAR_On_Copy1_Spinor.2.2.1.1
  have hfcc_card : Fintype.card FCC12 = 864 :=
    CleanCrystal_Feynman_SumOverPaths_FCC12_And_BCC12.2.2.1.1.1
  refine ⟨⟨fun p q hp hq hqp => gibbs_inequality p q hp hq hqp,
      fun p E β hp => max_entropy_and_free_energy p E β hp,
      fun E0 ω c β => ?_⟩,
    ⟨⟨heq_th, ?_⟩, ?_, ⟨fun p M hp hM => second_law_doubly_stochastic p M hp hM, ?_, ?_, ?_, ?_, ?_⟩,
      ⟨fun E β hβ => ⟨(third_law_bounds E β hβ).1, (third_law_bounds E β hβ).2.1⟩, ?_, ?_⟩⟩,
    ?_⟩
  · have hc := crystal_thermo_instantiations E0 ω c β
    exact ⟨⟨hc.1.1, hc.1.2.2⟩, hc.2.1, ⟨hc.2.2.1, hc.2.2.2.2⟩⟩
  · intro S₁ S₂ _ _ _ _ E₁ E₂ p₁ p₂ β
    have hZ : Z_part (fun p : S₁ × S₂ => E₁ p.1 + E₂ p.2) β = Z_part E₁ β * Z_part E₂ β := by
      unfold Z_part
      rw [Fintype.sum_prod_type]
      have hterm : ∀ s₁ : S₁, (∑ s₂ : S₂, Real.exp (-β * (E₁ s₁ + E₂ s₂))) =
          Real.exp (-β * E₁ s₁) * Z_part E₂ β := fun s₁ => by
        unfold Z_part
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s₂ _ => ?_
        rw [← Real.exp_add]; congr 1; ring
      simp_rw [hterm, ← Finset.sum_mul]
      rfl
    refine ⟨hZ, fun s₁ s₂ => ?_, fun hp₁ hp₂ => ?_⟩
    · unfold gibbsDist
      rw [hZ, show -β * (E₁ s₁ + E₂ s₂) = -β * E₁ s₁ + -β * E₂ s₂ by ring, Real.exp_add]
      ring
    · exact shannonEntropy_prod5 p₁ p₂ hp₁ hp₂
  · intro S _ _ p p' E E' β
    have hdiff : meanEnergy p' E' - meanEnergy p E =
        (∑ s : S, (p' s - p s) * E s) + (∑ s : S, p' s * (E' s - E s)) := by
      unfold meanEnergy
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ => by ring
    have hderiv : HasDerivAt (fun b => Real.log (Z_part E b)) (-meanEnergy (gibbsDist E β) E) β := by
      have hterm : ∀ s : S, HasDerivAt (fun b => Real.exp (-b * E s)) (-E s * Real.exp (-β * E s)) β := by
        intro s
        have hi : HasDerivAt (fun b : ℝ => -b * E s) (-1 * E s) β :=
          (hasDerivAt_id' β).neg.mul_const (E s)
        simpa [mul_comm (-E s)] using hi.exp
      have hZ_deriv : HasDerivAt (Z_part E) (∑ s : S, -E s * Real.exp (-β * E s)) β := by
        unfold Z_part
        exact HasDerivAt.fun_sum fun s _ => hterm s
      have hlog := hZ_deriv.log (Z_part_pos E β).ne'
      have hdiv_eq : (∑ s : S, -E s * Real.exp (-β * E s)) / Z_part E β = -meanEnergy (gibbsDist E β) E := by
        unfold meanEnergy gibbsDist
        rw [← Finset.sum_neg_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun s _ => ?_
        ring
      rwa [hdiv_eq] at hlog
    refine ⟨hdiff, hderiv, fun hp' => ?_⟩
    obtain ⟨_, _, hd⟩ := klDiv_gibbs_identity p' E β hp'
    obtain ⟨hgP, hgpos⟩ := gibbsDist_isProbDist E β
    have hkl := (gibbs_inequality p' (gibbsDist E β) hp' hgP hgpos).1
    have hneg : β * (meanEnergy (gibbsDist E β) E - meanEnergy p' E) =
        -(β * (meanEnergy p' E - meanEnergy (gibbsDist E β) E)) := by ring
    rw [hneg] at hd
    have hcl : β * (meanEnergy p' E - meanEnergy (gibbsDist E β) E) -
        (shannonEntropy p' - shannonEntropy (gibbsDist E β)) = klDiv p' (gibbsDist E β) := by
      linarith [hd]
    exact ⟨hcl, by linarith⟩
  · intro S _ _ U hUl hUr
    refine ⟨fun i j => sq_nonneg _, fun i => ?_, fun j => ?_⟩
    · simp only [Matrix.of_apply]
      have hrr := congrFun (congrFun hUr i) i
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hrr
      have hterm : ∀ k : S, ((‖U i k‖ ^ 2 : ℝ) : ℂ) = U i k * star (U i k) := fun k => by
        rw [Complex.star_def, mul_comm, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
      apply Complex.ofReal_injective
      rw [Complex.ofReal_sum, Complex.ofReal_one]
      simp_rw [hterm]
      exact hrr
    · simp only [Matrix.of_apply]
      have hcc := congrFun (congrFun hUl j) j
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hcc
      have hterm : ∀ k : S, ((‖U k j‖ ^ 2 : ℝ) : ℂ) = star (U k j) * U k j := fun k => by
        rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
      apply Complex.ofReal_injective
      rw [Complex.ofReal_sum, Complex.ofReal_one]
      simp_rw [hterm]
      exact hcc
  · intro S _ _ p hp
    let u : S → ℝ := fun _ => 1 / (Fintype.card S : ℝ)
    have hN : (0 : ℝ) < (Fintype.card S : ℝ) := by exact_mod_cast Fintype.card_pos
    have huP : IsProbDist u := ⟨fun _ => by positivity, by
      dsimp only [u]; rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div_cancel hN.ne']⟩
    have hupos : ∀ s : S, 0 < u s := fun _ => by positivity
    have hkl := (gibbs_inequality p u hp huP hupos).1
    have hkl_eq : klDiv p u = -shannonEntropy p + Real.log (Fintype.card S : ℝ) := by
      unfold klDiv
      have hsp : ∀ s : S, p s * Real.log (p s / u s) = p s * Real.log (p s) - p s * Real.log (u s) := by
        intro s
        rcases (hp.1 s).eq_or_lt with h0 | hpos
        · rw [← h0, zero_mul, zero_mul, zero_mul, sub_zero]
        · rw [Real.log_div hpos.ne' (hupos s).ne', mul_sub]
      have h1 : (∑ s : S, p s * Real.log (p s)) = -shannonEntropy p := by
        rw [shannonEntropy_eq_neg_sum p, neg_neg]
      simp_rw [hsp]
      rw [Finset.sum_sub_distrib, h1]
      have hlu : ∀ s : S, p s * Real.log (u s) = -Real.log (Fintype.card S : ℝ) * p s := fun s => by
        dsimp only [u]; rw [one_div, Real.log_inv]; ring
      simp_rw [hlu, ← Finset.mul_sum, hp.2]
      ring
    linarith
  · intro p hp
    let u : Even32 → ℝ := fun _ => 1 / (Fintype.card Even32 : ℝ)
    have hN : (0 : ℝ) < (Fintype.card Even32 : ℝ) := by rw [hev_card]; norm_num
    have huP : IsProbDist u := ⟨fun _ => by positivity, by
      dsimp only [u]; rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div_cancel hN.ne']⟩
    have hupos : ∀ s : Even32, 0 < u s := fun _ => by positivity
    have hkl := (gibbs_inequality p u hp huP hupos).1
    have hkl_eq : klDiv p u = -shannonEntropy p + Real.log (Fintype.card Even32 : ℝ) := by
      unfold klDiv
      have hsp : ∀ s : Even32, p s * Real.log (p s / u s) = p s * Real.log (p s) - p s * Real.log (u s) := by
        intro s
        rcases (hp.1 s).eq_or_lt with h0 | hpos
        · rw [← h0, zero_mul, zero_mul, zero_mul, sub_zero]
        · rw [Real.log_div hpos.ne' (hupos s).ne', mul_sub]
      have h1 : (∑ s : Even32, p s * Real.log (p s)) = -shannonEntropy p := by
        rw [shannonEntropy_eq_neg_sum p, neg_neg]
      simp_rw [hsp]
      rw [Finset.sum_sub_distrib, h1]
      have hlu : ∀ s : Even32, p s * Real.log (u s) = -Real.log (Fintype.card Even32 : ℝ) * p s := fun s => by
        dsimp only [u]; rw [one_div, Real.log_inv]; ring
      simp_rw [hlu, ← Finset.mul_sum, hp.2]
      ring
    rw [hev_card] at hkl_eq
    norm_num at hkl_eq
    linarith
  · intro p hp
    let u : E8Root240 → ℝ := fun _ => 1 / (Fintype.card E8Root240 : ℝ)
    have hN : (0 : ℝ) < (Fintype.card E8Root240 : ℝ) := by rw [E8Root240_card5]; norm_num
    have huP : IsProbDist u := ⟨fun _ => by positivity, by
      dsimp only [u]; rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div_cancel hN.ne']⟩
    have hupos : ∀ s : E8Root240, 0 < u s := fun _ => by positivity
    have hkl := (gibbs_inequality p u hp huP hupos).1
    have hkl_eq : klDiv p u = -shannonEntropy p + Real.log (Fintype.card E8Root240 : ℝ) := by
      unfold klDiv
      have hsp : ∀ s : E8Root240, p s * Real.log (p s / u s) = p s * Real.log (p s) - p s * Real.log (u s) := by
        intro s
        rcases (hp.1 s).eq_or_lt with h0 | hpos
        · rw [← h0, zero_mul, zero_mul, zero_mul, sub_zero]
        · rw [Real.log_div hpos.ne' (hupos s).ne', mul_sub]
      have h1 : (∑ s : E8Root240, p s * Real.log (p s)) = -shannonEntropy p := by
        rw [shannonEntropy_eq_neg_sum p, neg_neg]
      simp_rw [hsp]
      rw [Finset.sum_sub_distrib, h1]
      have hlu : ∀ s : E8Root240, p s * Real.log (u s) = -Real.log (Fintype.card E8Root240 : ℝ) * p s := fun s => by
        dsimp only [u]; rw [one_div, Real.log_inv]; ring
      simp_rw [hlu, ← Finset.mul_sum, hp.2]
      ring
    rw [E8Root240_card5] at hkl_eq
    norm_num at hkl_eq
    linarith
  · intro p hp
    let u : FCC12 → ℝ := fun _ => 1 / (Fintype.card FCC12 : ℝ)
    have hN : (0 : ℝ) < (Fintype.card FCC12 : ℝ) := by rw [hfcc_card]; norm_num
    have huP : IsProbDist u := ⟨fun _ => by positivity, by
      dsimp only [u]; rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div_cancel hN.ne']⟩
    have hupos : ∀ s : FCC12, 0 < u s := fun _ => by positivity
    have hkl := (gibbs_inequality p u hp huP hupos).1
    have hkl_eq : klDiv p u = -shannonEntropy p + Real.log (Fintype.card FCC12 : ℝ) := by
      unfold klDiv
      have hsp : ∀ s : FCC12, p s * Real.log (p s / u s) = p s * Real.log (p s) - p s * Real.log (u s) := by
        intro s
        rcases (hp.1 s).eq_or_lt with h0 | hpos
        · rw [← h0, zero_mul, zero_mul, zero_mul, sub_zero]
        · rw [Real.log_div hpos.ne' (hupos s).ne', mul_sub]
      have h1 : (∑ s : FCC12, p s * Real.log (p s)) = -shannonEntropy p := by
        rw [shannonEntropy_eq_neg_sum p, neg_neg]
      simp_rw [hsp]
      rw [Finset.sum_sub_distrib, h1]
      have hlu : ∀ s : FCC12, p s * Real.log (u s) = -Real.log (Fintype.card FCC12 : ℝ) * p s := fun s => by
        dsimp only [u]; rw [one_div, Real.log_inv]; ring
      simp_rw [hlu, ← Finset.mul_sum, hp.2]
      ring
    rw [hfcc_card] at hkl_eq
    norm_num at hkl_eq
    linarith
  · intro E0 β hE0 hβ
    have htb := (third_law_bounds (![0, E0] : Fin 2 → ℝ) β hβ).2.2 0 (fun s hs => by
      fin_cases s
      · exact absurd rfl hs
      · simp [hE0])
    have hers : (Finset.univ.erase (0 : Fin 2) : Finset (Fin 2)) = {1} := by decide
    rw [hers, Finset.sum_singleton] at htb
    simpa using htb
  · intro E0 ε hE0 hε
    let B : ℝ := max (2 / E0) (4 / (ε * E0))
    refine ⟨B, le_trans (by positivity) (le_max_left _ _), fun β hβ => ?_⟩
    have hβ_pos : 0 ≤ β := le_trans (le_trans (by positivity) (le_max_left _ _)) hβ
    have htb := (third_law_bounds (![0, E0] : Fin 2 → ℝ) β hβ_pos).2.2 0 (fun s hs => by
      fin_cases s
      · exact absurd rfl hs
      · simp [hE0])
    have hers : (Finset.univ.erase (0 : Fin 2) : Finset (Fin 2)) = {1} := by decide
    rw [hers, Finset.sum_singleton] at htb
    simp only [Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_zero, sub_zero] at htb
    have hB1 : 2 / E0 ≤ β := le_trans (le_max_left _ _) hβ
    have hB2 : 4 / (ε * E0) ≤ β := le_trans (le_max_right _ _) hβ
    have hx2 : 2 ≤ β * E0 := (div_le_iff₀ hE0).mp hB1
    have hx4 : 4 / ε ≤ β * E0 := by
      have h1 : 4 / (ε * E0) * E0 ≤ β * E0 := mul_le_mul_of_nonneg_right hB2 hE0.le
      have h2 : 4 / (ε * E0) * E0 = 4 / ε := by field_simp [hE0.ne']
      linarith
    set x : ℝ := β * E0
    have hexp_lb : 1 + x + x ^ 2 / 2 ≤ Real.exp x := by
      have h3 := Real.sum_le_exp_of_nonneg (by linarith : 0 ≤ x) 3
      simpa [Finset.sum_range_succ, Nat.factorial, div_eq_mul_inv] using h3
    have hxpos : 0 < x := by linarith
    have hexp_pos : 0 < Real.exp x := Real.exp_pos x
    have hsub1 : (x + 1) * Real.exp (-x) ≤ (2 * x) / (x ^ 2 / 2) := by
      rw [Real.exp_neg, ← div_eq_mul_inv]
      have hnum : x + 1 ≤ 2 * x := by linarith
      have hden : x ^ 2 / 2 ≤ Real.exp x := by linarith
      have hdpos : 0 < x ^ 2 / 2 := by positivity
      exact div_le_div₀ (by positivity) hnum hdpos hden
    have hsub2 : (2 * x) / (x ^ 2 / 2) = 4 / x := by
      field_simp [hxpos.ne']
      ring
    have hsub3 : 4 / x ≤ ε := by
      rw [div_le_iff₀ hxpos]
      have hmul : 4 / ε * ε ≤ x * ε := mul_le_mul_of_nonneg_right hx4 hε.le
      have h4 : 4 / ε * ε = 4 := by field_simp [hε.ne']
      linarith
    have hbd : shannonEntropy (gibbsDist (![0, E0] : Fin 2 → ℝ) β) ≤ (x + 1) * Real.exp (-x) := by
      have hneg : -β * E0 = -x := by dsimp only [x]; ring
      have h2 := htb.2
      rw [hneg] at h2
      exact h2
    linarith [hbd, hsub1, hsub2, hsub3]
  · have hreset : ∀ {S B : Type} [Fintype S] [Fintype B] [DecidableEq S] [Nonempty S] [Nonempty B]
        (E_B : B → ℝ) (β : ℝ) (s₀ : S) (ρ' : S × B → ℝ),
        IsProbDist ρ' →
        shannonEntropy (fun p : S × B => (1 / (Fintype.card S : ℝ)) * gibbsDist E_B β p.2) ≤
          shannonEntropy ρ' →
        marginalL ρ' = Pi.single s₀ 1 →
        Real.log (Fintype.card S : ℝ) ≤
          β * (meanEnergy (marginalR ρ') E_B - meanEnergy (gibbsDist E_B β) E_B) ∧
        (0 < β → (1 / β) * Real.log (Fintype.card S : ℝ) ≤
          meanEnergy (marginalR ρ') E_B - meanEnergy (gibbsDist E_B β) E_B) := by
      intro S B _ _ _ _ _ E_B β s₀ ρ' hρ' hH hmL
      obtain ⟨huP, huH⟩ := shannonEntropy_uniform5 (S := S)
      have hlrw := (landauer_reeb_wolf (fun _ : S => (1 : ℝ) / Fintype.card S) E_B β huP).2.1 ρ' hρ' hH
      rw [huH, hmL, shannonEntropy_pure5 s₀, sub_zero] at hlrw
      refine ⟨hlrw, fun hβ => ?_⟩
      calc (1 / β) * Real.log (Fintype.card S : ℝ)
          ≤ (1 / β) * (β * (meanEnergy (marginalR ρ') E_B - meanEnergy (gibbsDist E_B β) E_B)) :=
            mul_le_mul_of_nonneg_left hlrw (one_div_nonneg.mpr hβ.le)
        _ = meanEnergy (marginalR ρ') E_B - meanEnergy (gibbsDist E_B β) E_B := by
            field_simp [hβ.ne']
    refine ⟨fun ρ hρ => shannonEntropy_subadditivity ρ hρ,
        fun pS E_B β ρ' hpS hρ' hH => (landauer_reeb_wolf pS E_B β hpS).2.1 ρ' hρ' hH,
        fun pS E_B β M hpS hM => (landauer_reeb_wolf pS E_B β hpS).2.2 M hM,
        fun pS E_B β σ hpS =>
          ((landauer_reeb_wolf pS E_B β hpS).2.2 (permMatrix5 σ) (permMatrix5_doublyStochastic σ)).2.2,
        hreset, ?_, landauer_reset_witness_2x4⟩
    intro B _ _ E_B β hβ
    refine ⟨fun b₀ ρ' hρ' hH hmL => ?_, fun e₀ ρ' hρ' hH hmL => ?_,
        fun r₀ ρ' hρ' hH hmL => ?_, fun x₀ ρ' hρ' hH hmL => ?_⟩
    · have hb_c : (Fintype.card Bool : ℝ) = 2 := by simp
      have hres := (hreset E_B β b₀ ρ' hρ' (by simpa [hb_c] using hH) hmL).2 hβ
      simpa [hb_c] using hres
    · have hev_c : (Fintype.card Even32 : ℝ) = 16 := by exact_mod_cast hev_card
      have hres := (hreset E_B β e₀ ρ' hρ' (by simpa [hev_c] using hH) hmL).2 hβ
      simpa [hev_c] using hres
    · have he8_c : (Fintype.card E8Root240 : ℝ) = 240 := by exact_mod_cast E8Root240_card5
      have hH' : shannonEntropy (fun p : E8Root240 × B => (1 / (Fintype.card E8Root240 : ℝ)) * gibbsDist E_B β p.2) ≤ shannonEntropy ρ' := by
        rwa [he8_c]
      have hres := (hreset E_B β r₀ ρ' hρ' hH' hmL).2 hβ
      rwa [he8_c] at hres
    · have hfcc_c : (Fintype.card FCC12 : ℝ) = 864 := by exact_mod_cast hfcc_card
      have hH' : shannonEntropy (fun p : FCC12 × B => (1 / (Fintype.card FCC12 : ℝ)) * gibbsDist E_B β p.2) ≤ shannonEntropy ρ' := by
        rwa [hfcc_c]
      have hres := (hreset E_B β x₀ ρ' hρ' hH' hmL).2 hβ
      rwa [hfcc_c] at hres


/-! ## Axiom check -/

#print axioms CleanCrystal_BoltzmannDistribution_MaxEntropy_And_LawsOfThermodynamics

end Reached.ThermodynamicsAndBoltzmann
