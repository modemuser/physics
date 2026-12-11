import TopDown.Statics.Rule.PairEvents

/-!
# Stage 6 (run 222) — deriving PairBridge from the walker dynamics (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** STA-008, STA-009
**Shows:**
- Formalises top-down statements including harmonic_zero, total_uniform, site_bridge, potential_harmonic, poisson_pair_mean, rate_from_pairs.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Statics.Rule.PairBridgeFromWalkers
open TopDown.Statics.Rule.Defs TopDown.Statics.Rule.PairEvents TopDown.Statics.Rule.Schwarzschild

open Real Finset

noncomputable section

variable {ι : Type*} [Fintype ι]

/-- **The walk leaks.** Every nonempty set of cells that hops cannot leave contains a cell
with inflow from the reservoir. Equivalently: from every cell a walker can reach the reservoir. -/
def Leaks (P : ι → ι → ℝ) (b : ι → ℝ) : Prop :=
  ∀ A : Set ι, A.Nonempty → (∀ x ∈ A, ∀ y, 0 < P x y → y ∈ A) → ∃ x ∈ A, 0 < b x

/-- **Discrete maximum principle.** On a leaking lattice, a function equal to the average of
its neighbours (with zero reservoir value) is zero. Textbook. -/
theorem harmonic_zero {P : ι → ι → ℝ} {b : ι → ℝ} (hP : ∀ x y, 0 ≤ P x y) (hb : ∀ x, 0 ≤ b x)
    (hrow : ∀ x, ∑ y, P x y + b x = 1) (hleak : Leaks P b) {d : ι → ℝ}
    (hd : ∀ x, d x = ∑ y, P x y * d y) : ∀ x, d x = 0 := by
  by_contra hne
  push Not at hne
  obtain ⟨x0, hx0⟩ := hne
  obtain ⟨xm, -, hxm⟩ :=
    Finset.exists_max_image Finset.univ (fun x => |d x|) ⟨x0, Finset.mem_univ _⟩
  have hmax : ∀ y, |d y| ≤ |d xm| := fun y => hxm y (Finset.mem_univ _)
  have hm : 0 < |d xm| := lt_of_lt_of_le (abs_pos.mpr hx0) (hmax x0)
  let A : Set ι := {x | |d x| = |d xm|}
  have hclosed : ∀ x ∈ A, b x = 0 ∧ ∀ y, 0 < P x y → y ∈ A := by
    intro x hx
    have hx' : |d x| = |d xm| := hx
    have h1 : |d x| ≤ ∑ y, P x y * |d y| := by
      rw [hd x]
      calc |∑ y, P x y * d y| ≤ ∑ y, |P x y * d y| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ y, P x y * |d y| := by
          refine Finset.sum_congr rfl (fun y _ => ?_)
          rw [abs_mul, abs_of_nonneg (hP x y)]
    have h2 : ∑ y, P x y * |d y| ≤ ∑ y, P x y * |d xm| :=
      Finset.sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left (hmax y) (hP x y))
    have h3 : ∑ y, P x y * |d xm| = (1 - b x) * |d xm| := by
      rw [← Finset.sum_mul]; congr 1; linarith [hrow x]
    have hbx : b x = 0 := by
      have : b x * |d xm| ≤ 0 := by nlinarith
      rcases (hb x).lt_or_eq with hlt | heq
      · nlinarith
      · exact heq.symm
    refine ⟨hbx, fun y hy => ?_⟩
    have hsum : ∑ z, P x z * (|d xm| - |d z|) = 0 := by
      have e : ∑ z, P x z * (|d xm| - |d z|) = ∑ z, P x z * |d xm| - ∑ z, P x z * |d z| := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl (fun z _ => by ring)
      have h3' : ∑ y, P x y * |d xm| = |d xm| := by rw [h3, hbx]; ring
      rw [e, h3']
      linarith [h1, h2, h3', hx']
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun z _ =>
      mul_nonneg (hP x z) (by linarith [hmax z]))).mp hsum y (Finset.mem_univ _)
    have : |d xm| - |d y| = 0 := (mul_eq_zero.mp hterm).resolve_left hy.ne'
    show |d y| = |d xm|
    linarith
  obtain ⟨x, hxA, hbpos⟩ := hleak A ⟨xm, rfl⟩ (fun x hx => (hclosed x hx).2)
  linarith [(hclosed x hxA).1]

/-- **Exact mean steady state of run 205** (equal hop rule for ticks and heat): ticks arrive by
hops and from the reservoir and lose the converted fraction `k`; heat arrives the same way and gains
it. Exact for independent walkers by linearity of expectation. -/
structure MeanSteady (P : ι → ι → ℝ) (b k : ι → ℝ) (lam : ℝ) (τ η : ι → ℝ) : Prop where
  ticks : ∀ x, τ x = (1 - k x) * (∑ y, P x y * τ y + b x * lam)
  heat : ∀ x, η x = (∑ y, P x y * η y + b x * lam) + k x * (∑ y, P x y * τ y + b x * lam)

/-- **One κ.** On a leaking lattice, the mean total density (ticks + heat) equals `2λ` in every
cell, whatever the matter and its conversion probabilities: conversion moves walkers between
kinds without changing their number, and both kinds hop alike. -/
theorem total_uniform {P : ι → ι → ℝ} {b k : ι → ℝ} {lam : ℝ} {τ η : ι → ℝ}
    (hP : ∀ x y, 0 ≤ P x y) (hb : ∀ x, 0 ≤ b x) (hrow : ∀ x, ∑ y, P x y + b x = 1)
    (hleak : Leaks P b) (hs : MeanSteady P b k lam τ η) : ∀ x, τ x + η x = 2 * lam := by
  have hz := harmonic_zero hP hb hrow hleak (d := fun x => τ x + η x - 2 * lam) (fun x => by
    have e1 := hs.ticks x
    have e2 := hs.heat x
    have hsplit : ∑ y, P x y * (τ y + η y - 2 * lam) =
        ∑ y, P x y * τ y + ∑ y, P x y * η y - (∑ y, P x y) * (2 * lam) := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun y _ => by ring)
    have hr : ∑ y, P x y = 1 - b x := by linarith [hrow x]
    show τ x + η x - 2 * lam = ∑ y, P x y * (τ y + η y - 2 * lam)
    rw [hsplit, hr]
    linear_combination e1 + e2)
  intro x
  have := hz x
  linarith

/-- The local potential read off a cell: `U = (heat − ticks)/λ`. -/
def potential (lam : ℝ) (τ η : ι → ℝ) (x : ι) : ℝ := (η x - τ x) / lam

omit [Fintype ι] in
/-- **PairBridge (2) and (3) at every cell.** With total `2λ`, ticks are `λ·T(U)`, heat is
`λ·H(U)`, and the total is `λ·(T(U) + H(U))`, exactly and to all orders in `U`. -/
theorem site_bridge {lam : ℝ} {τ η : ι → ℝ} (hlam : 0 < lam) (htot : ∀ x, τ x + η x = 2 * lam)
    (x : ι) :
    τ x = lam * Tr (potential lam τ η x) ∧ η x = lam * Hr (potential lam τ η x) ∧
      τ x + η x = lam * (Tr (potential lam τ η x) + Hr (potential lam τ η x)) := by
  have h := htot x
  unfold potential Tr Hr
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> linarith

/-- **The potential is harmonic off matter.** In a cell without conversion (`k x = 0`), `U`
equals the hop-weighted average of its neighbours, with value `0` in the reservoir: `U` is the
discrete potential of the source (lattice Green's function; `M/r` for a spherical source). -/
theorem potential_harmonic {P : ι → ι → ℝ} {b k : ι → ℝ} {lam : ℝ} {τ η : ι → ℝ}
    (hs : MeanSteady P b k lam τ η) {x : ι} (hk : k x = 0) :
    potential lam τ η x = ∑ y, P x y * potential lam τ η y := by
  have e1 := hs.ticks x
  have e2 := hs.heat x
  rw [hk] at e1 e2
  unfold potential
  have : ∑ y, P x y * ((η y - τ y) / lam) = (∑ y, P x y * η y - ∑ y, P x y * τ y) / lam := by
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl (fun y _ => by ring)
  rw [this]
  congr 1
  linarith

/-- **Mass action from Poisson occupancy.** If a cell holds a Poisson(`μ`) number of walkers, the
mean number of pairs `C(n, 2)` is `μ²/2`. Textbook. (Run 205's occupancy is exactly Poisson:
independent walkers fed by a Poisson reservoir.) -/
theorem poisson_pair_mean (μ : ℝ) :
    HasSum (fun n : ℕ => ((n : ℝ) * (n - 1) / 2) * (exp (-μ) * μ ^ n / n.factorial))
      (μ ^ 2 / 2) := by
  have hexp : HasSum (fun n : ℕ => exp (-μ) * μ ^ n / n.factorial) 1 := by
    have := (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) μ).mul_left (exp (-μ))
    rw [← Real.exp_eq_exp_ℝ, ← exp_add, neg_add_cancel, exp_zero] at this
    exact this.congr_fun (fun n => by ring)
  have hshift : HasSum (fun n : ℕ => (((n + 2 : ℕ) : ℝ) * ((n + 2 : ℕ) - 1) / 2) *
      (exp (-μ) * μ ^ (n + 2) / (n + 2).factorial)) (μ ^ 2 / 2 * 1) := by
    refine (hexp.mul_left (μ ^ 2 / 2)).congr_fun (fun n => ?_)
    rw [Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    have : (n.factorial : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  rw [mul_one] at hshift
  have := (hasSum_nat_add_iff' (f := fun n : ℕ =>
    ((n : ℝ) * (n - 1) / 2) * (exp (-μ) * μ ^ n / n.factorial)) 2).mp (by
      simpa [Finset.sum_range_succ] using hshift)
  exact this

/-- **Pair rates from the run-205 rule.** Per axis, a heat pair splits a node with probability
`1/3` and any pair merges an existing node with probability `q·n/(3n₀)`. With Poisson pair means
`η²/2`, `σ²/2` and the mean-field merge `E[n·pairs] = E[n]·E[pairs]` (the one approximation,
measured `f = 1 ± 2·10⁻⁴` in run 205), the mean rate is `A·η² − B·σ²·n` with
`A = 1/6` and `B = q/(6n₀)`: the same constants in every cell. -/
theorem rate_from_pairs (q n₀ η σ n : ℝ) (hn₀ : n₀ ≠ 0) :
    (1 / 3) * (η ^ 2 / 2) - q * n / (3 * n₀) * (σ ^ 2 / 2) = rate (1 / 6) (q / (6 * n₀)) η σ n := by
  unfold rate; field_simp; ring

/-- **Run 222 main theorem: the walker steady state satisfies PairBridge and is Schwarzschild.**
On a leaking lattice in the exact mean steady state, with reservoir density `λ > 0`, far-field
node count `n₀ > 0`, merge constant `q = 1/4` and the pair rates of `rate_from_pairs`:
* `PairBridge` holds with `κ = λ`, heat `u ↦ λ·H(u)`, total `u ↦ λ·(T(u) + H(u))`;
* every cell's heat and total are these functions of its potential `U`;
* every cell's clock (ticks/heat) and ruler (steady node count over `n₀`) are the bridge's clock
  and ruler at `U`;
* hence every cell with `0 < U < 2` satisfies both Schwarzschild conditions at `u = U`. -/
theorem meanfield_gives_schwarzschild {P : ι → ι → ℝ} {b k : ι → ℝ} {lam n₀ M : ℝ}
    {τ η : ι → ℝ} (hP : ∀ x y, 0 ≤ P x y) (hb : ∀ x, 0 ≤ b x)
    (hrow : ∀ x, ∑ y, P x y + b x = 1) (hleak : Leaks P b) (hs : MeanSteady P b k lam τ η)
    (hlam : 0 < lam) (hn₀ : 0 < n₀) (hM : 0 < M) :
    PairBridge (1 / 6) ((1 / 4) / (6 * n₀)) lam (fun u => lam * Hr u)
        (fun u => lam * (Tr u + Hr u)) ∧
      (∀ x, η x = lam * Hr (potential lam τ η x) ∧
        τ x + η x = lam * (Tr (potential lam τ η x) + Hr (potential lam τ η x))) ∧
      (∀ x, τ x / η x = bridgeClock (fun u => lam * Hr u) (fun u => lam * (Tr u + Hr u))
          (potential lam τ η x) ∧
        nstar (1 / 6) ((1 / 4) / (6 * n₀)) (η x) (τ x + η x) / n₀ =
          bridgeRuler (1 / 6) ((1 / 4) / (6 * n₀)) (fun u => lam * Hr u)
            (fun u => lam * (Tr u + Hr u)) (potential lam τ η x)) ∧
      (∀ x, 0 < potential lam τ η x → potential lam τ η x < 2 →
        S1 M (bridgeClock (fun u => lam * Hr u) (fun u => lam * (Tr u + Hr u)))
            (bridgeRuler (1 / 6) ((1 / 4) / (6 * n₀)) (fun u => lam * Hr u)
              (fun u => lam * (Tr u + Hr u))) (potential lam τ η x) ∧
          S2 M (bridgeRuler (1 / 6) ((1 / 4) / (6 * n₀)) (fun u => lam * Hr u)
              (fun u => lam * (Tr u + Hr u))) (potential lam τ η x)) := by
  have htot := total_uniform hP hb hrow hleak hs
  have hbr : PairBridge (1 / 6) ((1 / 4) / (6 * n₀)) lam (fun u => lam * Hr u)
      (fun u => lam * (Tr u + Hr u)) :=
    ⟨⟨by norm_num, by positivity⟩, hlam, fun _ => rfl, fun _ => rfl⟩
  have hTH : ∀ u, Tr u + Hr u = 2 := fun u => by unfold Tr Hr; ring
  refine ⟨hbr, fun x => (site_bridge hlam htot x).2, fun x => ⟨?_, ?_⟩,
    fun x h0 h2 => bridge_gives_schwarzschild hbr hM h0 h2⟩
  · obtain ⟨ht, hh, -⟩ := site_bridge hlam htot x
    unfold bridgeClock
    simp only [hTH]
    rw [ht, hh]
    rcases eq_or_ne (Hr (potential lam τ η x)) 0 with h0 | h0
    · simp [h0]
    · have : Tr (potential lam τ η x) = 2 - Hr (potential lam τ η x) := by
        linarith [hTH (potential lam τ η x)]
      rw [this]
      field_simp
  · obtain ⟨-, hh, -⟩ := site_bridge hlam htot x
    unfold bridgeRuler
    simp only [hTH]
    rw [htot x, hh]
    have h0 : Hr 0 = 1 := by unfold Hr; ring
    unfold nstar
    rw [h0]
    field_simp
    ring

end

end TopDown.Statics.Rule.PairBridgeFromWalkers
