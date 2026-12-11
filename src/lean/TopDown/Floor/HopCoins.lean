import TopDown.Floor.ForgettingFloor

/-!
# Hop coins read from the box (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOT-064, BOT-065
**Shows:**
- Formalises top-down statements including card_fib_one, coin_given_N, binE_cH, binE_cH2, hopVar, hopCov.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
- Not proved.
**Rests on:** none (mathematics only)
-/

noncomputable section

namespace TopDown.Floor.HopCoins


open TopDown.Floor.RegionBehindHorizon TopDown.Floor.HorizonCoin TopDown.Floor.HorizonFairness
open TopDown.Floor.ForgettingFloor TopDown.Floor.HorizonCoin TopDown.Floor.HorizonFairness TopDown.Floor.RegionBehindHorizon

open Finset Filter Topology MeasureTheory ProbabilityTheory

section One

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The number of states with `N = k + 1` and cell `p` live is `C(n − 1, k)`. -/
theorem card_fib_one (p : ι) (k : ℕ) :
    (univ.filter fun x : ι → Bool => ones x = k + 1 ∧ x p = true).card =
      (Fintype.card ι - 1).choose k := by
  have hc : ({p}ᶜ : Finset ι).card = Fintype.card ι - 1 := by
    rw [card_compl, card_singleton]
  rw [← hc, ← card_powersetCard]
  refine card_nbij' (fun x => liveSet x \ {p}) (fun s i => decide (i ∈ s ∨ i = p)) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hx
    obtain ⟨h1, h2⟩ := hx
    simp only [mem_coe, mem_powersetCard]
    constructor
    · intro i hi
      simp only [Finset.mem_sdiff] at hi
      exact mem_compl.2 hi.2
    · have hsub : ({p} : Finset ι) ⊆ liveSet x := by
        intro i hi
        simp only [mem_singleton] at hi
        subst hi; simp [liveSet, h2]
      have := card_sdiff_of_subset hsub
      rw [← ones_eq_card, h1, card_singleton] at this
      omega
  · intro s hs
    simp only [mem_coe, mem_powersetCard] at hs
    obtain ⟨hs1, hs2⟩ := hs
    have hp : p ∉ s := fun h => by have := hs1 h; simp at this
    simp only [mem_coe, mem_filter, mem_univ, true_and, decide_eq_true_eq]
    refine ⟨?_, by simp⟩
    rw [ones_eq_card]
    have : liveSet (fun i => decide (i ∈ s ∨ i = p)) = insert p s := by
      ext i; simp [liveSet]; tauto
    rw [this, card_insert_of_notMem hp]
    omega
  · intro x hx
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hx
    funext i
    by_cases hip : i = p
    · subst hip; simp [hx.2]
    · simp [liveSet, hip]
  · intro s hs
    simp only [mem_coe, mem_powersetCard] at hs
    ext i
    have hi : i ∈ s → i ≠ p := by
      intro h; have := mem_compl.1 (hs.1 h); simpa using this
    simp only [liveSet, Finset.mem_sdiff, mem_filter, mem_univ, true_and, decide_eq_true_eq,
      mem_singleton]
    tauto

/-- The hop coin of cell `p`: `+1` if live, `−1` if not. -/
def coin (p : ι) (x : ι → Bool) : ℝ := 2 * boolCoin (x p) - 1

/-- `(2k − n)/n`: the mean of a hop coin given `N = k`. -/
def cH (n k : ℕ) : ℝ := (2 * (k : ℝ) - n) / n

/-- **A cell's coin given the count.** `E[coin | N = k] = (2k − n)/n`. -/
theorem coin_given_N (p : ι) {k : ℕ} (hk : k ≤ Fintype.card ι) :
    cAvg ones (coin p) k = cH (Fintype.card ι) k := by
  have hcoin : ∀ x : ι → Bool, coin p x = 2 * (if x p = true then (1 : ℝ) else 0) - 1 := by
    intro x; unfold coin boolCoin; cases x p <;> simp
  have hsum : ∑ x ∈ fib ones k, coin p x =
      2 * (((fib ones k).filter fun x : ι → Bool => x p = true).card : ℝ) -
        ((fib (ones (ι := ι)) k).card : ℝ) := by
    rw [sum_congr rfl fun x _ => hcoin x, sum_sub_distrib, ← mul_sum, sum_boole, sum_const,
      nsmul_eq_mul, mul_one]
  have hC : ((Fintype.card ι).choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos hk).ne'
  have hpos : 0 < Fintype.card ι := Fintype.card_pos_iff.2 ⟨p⟩
  have hn : ((Fintype.card ι : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hpos.ne'
  unfold cAvg
  rw [hsum, card_fib_ones]
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · have hempty : ((fib ones 0).filter fun x : ι → Bool => x p = true) = ∅ := by
      apply filter_eq_empty_iff.2
      intro x hx h1
      simp only [fib, mem_filter, mem_univ, true_and] at hx
      have hsub : ({p} : Finset ι) ⊆ liveSet x := by
        intro i hi
        simp only [mem_singleton] at hi
        subst hi; simp [liveSet, h1]
      have := card_le_card hsub
      rw [card_singleton, ← ones_eq_card] at this
      omega
    rw [hempty, card_empty]
    unfold cH
    rw [div_eq_div_iff hC hn]
    simp
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hone : ((fib ones (j + 1)).filter fun x : ι → Bool => x p = true) =
        univ.filter fun x : ι → Bool => ones x = j + 1 ∧ x p = true := by
      unfold fib; rw [filter_filter]
    rw [hone, card_fib_one]
    obtain ⟨a, ha⟩ : ∃ a, Fintype.card ι = a + 1 := ⟨Fintype.card ι - 1, by omega⟩
    rw [ha] at hC hn ⊢
    rw [show a + 1 - 1 = a by omega]
    have e1 : ((a + 1).choose (j + 1) : ℝ) * ((j : ℝ) + 1) = ((a : ℝ) + 1) * (a.choose j : ℝ) := by
      have h' : (a + 1) * a.choose j = (a + 1).choose (j + 1) * (j + 1) :=
        Nat.add_one_mul_choose_eq a j
      exact_mod_cast h'.symm
    unfold cH
    rw [div_eq_div_iff hC hn]
    push_cast
    linear_combination (-2 : ℝ) * e1

end One

section HopMoments

lemma binE_cH (n : ℕ) (hn : 2 ≤ n) : binE n (cH n) = 0 := by
  obtain ⟨h0, -⟩ := n_ne n hn
  have h2 : (2 : ℝ) ^ (n - 1) = 2 ^ n / 2 := by
    obtain ⟨a, rfl⟩ : ∃ a, n = a + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ]; ring
  have hs : ∑ k ∈ range (n + 1), (n.choose k : ℝ) * cH n k =
      (2 * ∑ k ∈ range (n + 1), (n.choose k : ℝ) * k - n * ∑ k ∈ range (n + 1), (n.choose k : ℝ)) / n := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib, sum_div]
    refine sum_congr rfl fun k _ => ?_
    unfold cH; field_simp
  unfold binE
  rw [hs, mom1 n (by omega), mom0, h2]
  field_simp; ring

lemma binE_cH2 (n : ℕ) (hn : 2 ≤ n) : binE n (fun k => cH n k * cH n k) = 1 / n := by
  obtain ⟨h0, -⟩ := n_ne n hn
  have h1 : (2 : ℝ) ^ (n - 1) = 2 ^ n / 2 := by
    obtain ⟨a, rfl⟩ : ∃ a, n = a + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ]; ring
  have hs : ∑ k ∈ range (n + 1), (n.choose k : ℝ) * (cH n k * cH n k) =
      (4 * ∑ k ∈ range (n + 1), (n.choose k : ℝ) * F2 k +
        (4 - 4 * (n : ℝ)) * ∑ k ∈ range (n + 1), (n.choose k : ℝ) * k +
        (n : ℝ) ^ 2 * ∑ k ∈ range (n + 1), (n.choose k : ℝ)) / (n : ℝ) ^ 2 := by
    rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib, sum_div]
    refine sum_congr rfl fun k _ => ?_
    unfold cH F2; field_simp; ring
  have hp : (2 : ℝ) ^ n ≠ 0 := by positivity
  unfold binE
  rw [hs, momF n hn, mom1 n (by omega), mom0, pow_sub_two_eq n hn, h1]
  field_simp; ring

/-- **Even lag.** `Var((2N − n)/n) = 1/n` for `N` binomial. -/
theorem hopVar (n : ℕ) (hn : 2 ≤ n) : binCov n (cH n) (cH n) = 1 / n := by
  unfold binCov
  rw [binE_cH2 n hn, binE_cH n hn]; ring

/-- **Odd lag.** `Cov((2N − n)/n, (2(n − N) − n)/n) = −1/n`. -/
theorem hopCov (n : ℕ) (hn : 2 ≤ n) : binCov n (cH n) (fun k => cH n (n - k)) = -(1 / n) := by
  obtain ⟨h0, -⟩ := n_ne n hn
  have hr : ∀ k ≤ n, cH n (n - k) = -cH n k := by
    intro k hk
    unfold cH
    rw [Nat.cast_sub hk]; field_simp; ring
  have e1 : binE n (fun k => cH n k * cH n (n - k)) = -binE n (fun k => cH n k * cH n k) := by
    rw [binE_congr (ψ := fun k => -(cH n k * cH n k)) fun k hk => by rw [hr k hk]; ring]
    unfold binE; rw [← neg_div]; congr 1
    rw [← sum_neg_distrib]; exact sum_congr rfl fun k _ => by ring
  unfold binCov
  rw [e1, binE_reflect n (cH n), binE_cH2 n hn, binE_cH n hn]; ring

end HopMoments

section HopLag

variable (m : ℕ)

/-- The hop coin of cell `p` at time `t`, as a function of the start `x`. -/
def hc (p : Cell m) (t : ℕ) (x : State m) : ℝ := coin p (evolve m critEquiv t x)

/-- `E[coin_t | N] = (2N − n)/n` for even `t` and `(2(n − N) − n)/n` for odd `t`, exactly. -/
theorem condMean_hc (p : Cell m) (t : ℕ) (x : State m) :
    cAvg ones (hc m p t) (ones x) =
      cH (Fintype.card (Cell m)) (par (Fintype.card (Cell m)) t (ones x)) := by
  have hk := ones_le x
  have hp : par (Fintype.card (Cell m)) t (ones x) ≤ Fintype.card (Cell m) := by
    unfold par; split_ifs <;> omega
  rw [show hc m p t = fun y => coin p (evolve m critEquiv t y) from rfl,
    cAvg_evolve m t (ones x) hk, coin_given_N p hp]

/-- What the conserved count carries at lag `j`: `1/n` for even `j`, `−1/n` for odd `j`. -/
def hopFloor (n j : ℕ) : ℝ := if Even j then 1 / (n : ℝ) else -(1 / (n : ℝ))

/-- **The count's part of the covariance of two hop coins** `j` steps apart is `±1/n` by the parity of
`j`, whatever the time and the two cells. -/
theorem cov_condMeans_hc (p p' : Cell m) (t j : ℕ) :
    covA (fun x : State m => cAvg ones (hc m p t) (ones x))
        (fun x : State m => cAvg ones (hc m p' (t + j)) (ones x)) =
      hopFloor (Fintype.card (Cell m)) j := by
  have e : ∀ x : State m, cAvg ones (hc m p t) (ones x) =
      cH (Fintype.card (Cell m)) (par (Fintype.card (Cell m)) t (ones x)) := condMean_hc m p t
  have e' : ∀ x : State m, cAvg ones (hc m p' (t + j)) (ones x) =
      cH (Fintype.card (Cell m)) (par (Fintype.card (Cell m)) (t + j) (ones x)) :=
    condMean_hc m p' (t + j)
  simp only [e, e']
  rw [covA_comp_ones (fun k => cH (Fintype.card (Cell m)) (par (Fintype.card (Cell m)) t k))
    (fun k => cH (Fintype.card (Cell m)) (par (Fintype.card (Cell m)) (t + j) k))]
  have hn : 2 ≤ Fintype.card (Cell m) := by have := four_le_card_cell m; omega
  set n := Fintype.card (Cell m)
  have hV := hopVar n hn
  have hC := hopCov n hn
  unfold binCov at hV hC
  unfold hopFloor
  rcases Nat.even_or_odd t with ht | ht <;> rcases Nat.even_or_odd j with hj | hj
  · have h1 : Even (t + j) := ht.add hj
    simp only [par, ite_eq_left ht, ite_eq_left h1, ite_eq_left hj]
    exact hV
  · have h1 : ¬Even (t + j) := Nat.not_even_iff_odd.2 (ht.add_odd hj)
    have hj' : ¬Even j := Nat.not_even_iff_odd.2 hj
    simp only [par, ite_eq_left ht, ite_eq_right h1, ite_eq_right hj']
    exact hC
  · have ht' : ¬Even t := Nat.not_even_iff_odd.2 ht
    have h1 : ¬Even (t + j) := Nat.not_even_iff_odd.2 (ht.add_even hj)
    simp only [par, ite_eq_right ht', ite_eq_right h1, ite_eq_left hj]
    unfold binCov
    rw [binE_reflect n (fun k => cH n k * cH n k), binE_reflect n (cH n)]
    exact hV
  · have ht' : ¬Even t := Nat.not_even_iff_odd.2 ht
    have h1 : Even (t + j) := ht.add_odd hj
    have hj' : ¬Even j := Nat.not_even_iff_odd.2 hj
    simp only [par, ite_eq_right ht', ite_eq_left h1, ite_eq_right hj']
    unfold binCov
    have : binE n (fun k => cH n (n - k) * cH n k) = binE n (fun k => cH n k * cH n (n - k)) := by
      rw [← binE_reflect n (fun k => cH n k * cH n (n - k))]
      exact binE_congr fun k hk => by simp only [Nat.sub_sub_self hk]
    rw [this, mul_comm (binE n fun k => cH n (n - k))]
    exact hC

/-- **"Mixes within each value of the count", for two cells: a named hypothesis, NOT proved here.** The mean
covariance of the two hop coins inside the sectors of fixed `N` tends to `0` as the lag grows. -/
def MixesCells (p p' : Cell m) (t : ℕ) : Prop :=
  Tendsto (fun j => avg (fun x : State m => cCov ones (hc m p t) (hc m p' (t + j)) (ones x)))
    atTop (𝓝 0)

/-- Exact split of the covariance of two hop coins: the part inside the sectors plus the count's part. -/
theorem cov_split_hc (p p' : Cell m) (t j : ℕ) :
    covA (hc m p t) (hc m p' (t + j)) =
      avg (fun x : State m => cCov ones (hc m p t) (hc m p' (t + j)) (ones x)) +
        hopFloor (Fintype.card (Cell m)) j := by
  rw [total_cov ones, cov_condMeans_hc m p p' t j]

/-- **The hop bridge.** Under `MixesCells`, the covariance of two hop coins far apart in time is what the
conserved count carries and nothing else: `Cov(coin_t, coin'_{t+j}) − (±1/n) → 0`. -/
theorem long_lag_hop (p p' : Cell m) (t : ℕ) (h : MixesCells m p p' t) :
    Tendsto (fun j => covA (hc m p t) (hc m p' (t + j)) - hopFloor (Fintype.card (Cell m)) j)
      atTop (𝓝 0) :=
  Tendsto.congr (fun j => by rw [cov_split_hc m p p' t j]; ring) h

end HopLag

section ThreeCoins

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma coord_prob' (i : ι) (a : Bool) : (unif ι) {x | x i = a} = 2⁻¹ := by
  have h := Measure.pi_map_eval (μ := fun _ : ι => fairCoin) i
  simp only [measure_univ, Finset.prod_const_one, one_smul] at h
  have : {x : ι → Bool | x i = a} =
      (Function.eval i : (ι → Bool) → Bool) ⁻¹' ({a} : Set Bool) := rfl
  rw [this, unif, ← Measure.map_apply (measurable_pi_apply i) (measurableSet_singleton a), h,
    fairCoin_singleton]

/-- **Three cells are three independent fair coins**: every one of the eight outcomes has chance `1/8`. -/
theorem three_coins {p q r : ι} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (a b c : Bool) :
    (unif ι) {x | x p = a ∧ x q = b ∧ x r = c} = 2⁻¹ * (2⁻¹ * 2⁻¹) := by
  have hqr' := (coords_iIndep (ι := ι)).indepFun hqr
  rw [indepFun_iff_measure_inter_preimage_eq_mul] at hqr'
  have h2 := hqr' {b} {c} (measurableSet_singleton _) (measurableSet_singleton _)
  simp only [Set.preimage, Set.mem_singleton_iff] at h2
  have hdisj : Disjoint ({p} : Finset ι) {q, r} := by simp [hpq, hpr]
  have h := (coords_iIndep (ι := ι)).indepFun_finset {p} {q, r} hdisj
    (fun i => measurable_pi_apply i)
  have hp : p ∈ ({p} : Finset ι) := by simp
  have hq : q ∈ ({q, r} : Finset ι) := by simp
  have hr : r ∈ ({q, r} : Finset ι) := by simp
  have h' := h.comp (φ := fun y => decide (y ⟨p, hp⟩ = a))
    (ψ := fun y => decide (y ⟨q, hq⟩ = b) && decide (y ⟨r, hr⟩ = c))
    (measurable_of_countable _) (measurable_of_countable _)
  rw [indepFun_iff_measure_inter_preimage_eq_mul] at h'
  have h3 := h' {true} {true} (measurableSet_singleton _) (measurableSet_singleton _)
  simp only [Set.preimage, Function.comp, Set.mem_singleton_iff, decide_eq_true_eq,
    Bool.and_eq_true] at h3
  have s1 : {x : ι → Bool | x p = a ∧ x q = b ∧ x r = c} =
      {x | x p = a} ∩ {x | x q = b ∧ x r = c} := rfl
  have s2 : {x : ι → Bool | x q = b ∧ x r = c} = {x | x q = b} ∩ {x | x r = c} := rfl
  rw [s1, h3, s2, h2, coord_prob', coord_prob', coord_prob']

/-- **The hop is fair at every step.** Fair start, any bijective block rule. A walker that reads three
different cells as its three axes takes each of the eight hops with chance `1/8`. -/
theorem hop_fair (m : ℕ) (β : Blk ≃ Blk) (n : ℕ) {p q r : Cell m} (hpq : p ≠ q) (hpr : p ≠ r)
    (hqr : q ≠ r) (a b c : Bool) :
    (unif (Cell m)).real
        {x | evolve m β n x p = a ∧ evolve m β n x q = b ∧ evolve m β n x r = c} = 1 / 8 := by
  have h := real_of_preserving (uniform_stays m β n) {x | x p = a ∧ x q = b ∧ x r = c}
  have e : {x : State m | evolve m β n x p = a ∧ evolve m β n x q = b ∧ evolve m β n x r = c} =
      (evolve m β n) ⁻¹' {x | x p = a ∧ x q = b ∧ x r = c} := rfl
  rw [e, h, measureReal_def, three_coins hpq hpr hqr]
  norm_num [ENNReal.toReal_mul, ENNReal.toReal_inv]

end ThreeCoins


end TopDown.Floor.HopCoins
