import TopDown.Floor.HorizonFairness

/-!
# The forgetting floor (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOT-064, BOT-065
**Shows:**
- Formalises top-down statements including blkCompl_blkCompl, critters_live, critC_live, live_le_four, ones_le, ones_cpl_add.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
- Not proved.
**Rests on:** none (mathematics only)
-/

noncomputable section

namespace TopDown.Floor.ForgettingFloor

open TopDown.Floor.HorizonCoin TopDown.Floor.HorizonFairness TopDown.Floor.RegionBehindHorizon

open Finset Filter Topology MeasureTheory

/-! ## 1. Goal 1: Critters flips each block count; complemented Critters keeps it -/

/-- Complement of a block. -/
def blkCompl (x : Blk) : Blk := (!x.1, !x.2.1, !x.2.2.1, !x.2.2.2)

lemma blkCompl_blkCompl (x : Blk) : blkCompl (blkCompl x) = x := by
  rcases x with ⟨a, b, c, d⟩; simp [blkCompl]

/-- Complement as a bijection of blocks. -/
def complEquiv : Blk ≃ Blk := ⟨blkCompl, blkCompl, blkCompl_blkCompl, blkCompl_blkCompl⟩

/-- **The complemented Critters rule**: Critters, then complement the block. -/
def critC : Blk ≃ Blk := critEquiv.trans complEquiv

/-- Critters maps the block count `s` to `4 − s` (finite check on 16 states). -/
theorem critters_live (x : Blk) : (critters x).live = 4 - x.live := by
  rcases x with ⟨a, b, c, d⟩; revert a b c d; decide

/-- **Goal 1 (finite check).** Complemented Critters preserves the number of 1s in every block. -/
theorem critC_live (x : Blk) : (critC x).live = x.live := by
  rcases x with ⟨a, b, c, d⟩; revert a b c d; decide

lemma live_le_four (x : Blk) : x.live ≤ 4 := by
  rcases x with ⟨a, b, c, d⟩; revert a b c d; decide

section Count

variable {ι : Type*} [Fintype ι]

/-- `N`: the number of live cells. -/
def ones (x : ι → Bool) : ℕ := ∑ i, (x i).toNat

lemma ones_le (x : ι → Bool) : ones x ≤ Fintype.card ι := by
  unfold ones
  calc ∑ i, (x i).toNat ≤ ∑ _i : ι, 1 := sum_le_sum fun i _ => by cases x i <;> simp
    _ = Fintype.card ι := by simp

/-- Complement of a whole state. -/
def cpl (x : ι → Bool) : ι → Bool := fun i => !x i

lemma ones_cpl_add (x : ι → Bool) : ones (cpl x) + ones x = Fintype.card ι := by
  unfold ones cpl
  rw [← sum_add_distrib]
  calc ∑ i, ((!x i).toNat + (x i).toNat) = ∑ _i : ι, 1 :=
        sum_congr rfl fun i _ => by cases x i <;> simp
    _ = Fintype.card ι := by simp

end Count

section Box

variable (m : ℕ)

lemma blocks_boxStep (β : Blk ≃ Blk) (o : ℕ) (x : State m) (B : Fin (m + 1) × Fin (m + 1)) :
    blocks m o (boxStep m β o x) B = β (blocks m o x B) := by
  simp only [boxStep, Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.piCongrRight_apply]
  rfl

/-- `N` is the sum of the block counts, for either Margolus offset. -/
lemma ones_eq_sum_live (o : ℕ) (x : State m) : ones x = ∑ B, (blocks m o x B).live := by
  unfold ones
  rw [← Equiv.sum_comp (cellEquiv m o).symm (fun c => (x c).toNat), Fintype.sum_prod_type]
  refine sum_congr rfl fun B _ => ?_
  rw [blocks_apply]
  simp only [Blk.live, blkEquiv, Equiv.coe_fn_mk, Fintype.sum_prod_type, Fin.sum_univ_two]
  ring

lemma ones_boxStep (β : Blk ≃ Blk) (o : ℕ) (x : State m) :
    ones (boxStep m β o x) = ∑ B, (β (blocks m o x B)).live := by
  rw [ones_eq_sum_live m o]; simp only [blocks_boxStep]

lemma card_cell : Fintype.card (Cell m) = ∑ _B : Fin (m + 1) × Fin (m + 1), 4 := by
  simp only [Fintype.card_prod, Fintype.card_fin, sum_const, card_univ, smul_eq_mul]; ring

/-- **Goal 1.** One step of the complemented-Critters box conserves `N`. -/
theorem ones_critC_step (o : ℕ) (x : State m) : ones (boxStep m critC o x) = ones x := by
  rw [ones_boxStep, ones_eq_sum_live m o x]
  exact sum_congr rfl fun B _ => critC_live _

/-- **Goal 1.** One Critters step maps `N` to `n − N`. -/
theorem ones_critters_step (o : ℕ) (x : State m) :
    ones (boxStep m critEquiv o x) + ones x = Fintype.card (Cell m) := by
  rw [ones_boxStep, ones_eq_sum_live m o x, ← sum_add_distrib, card_cell]
  refine sum_congr rfl fun B _ => ?_
  show (critters (blocks m o x B)).live + _ = 4
  rw [critters_live]; have := live_le_four (blocks m o x B); omega

/-- `N` after `t` steps, as a function of the starting `k`: `k` on even steps, `n − k` on odd ones. -/
def par (n t k : ℕ) : ℕ := if Even t then k else n - k

/-- **Goal 1.** Under the Critters box, `N` is conserved on even steps and is `n − N` on odd steps. -/
theorem ones_evolve (t : ℕ) (x : State m) :
    ones (evolve m critEquiv t x) = par (Fintype.card (Cell m)) t (ones x) := by
  induction t with
  | zero => simp [evolve, par]
  | succ t ih =>
    have h := ones_critters_step m (t % 2) (evolve m critEquiv t x)
    have hle := ones_le x
    change ones (boxStep m critEquiv (t % 2) (evolve m critEquiv t x)) = _
    rw [ih] at h
    unfold par at h ⊢
    by_cases ht : Even t
    · rw [ite_eq_left ht] at h
      rw [ite_eq_right (by simp [Nat.even_add_one, ht])]
      omega
    · rw [ite_eq_right ht] at h
      rw [ite_eq_left (by simp [Nat.even_add_one, ht])]
      omega

/-- The box with every other step complemented. -/
def runC (t : ℕ) (x : State m) : State m :=
  if Even t then evolve m critEquiv t x else cpl (evolve m critEquiv t x)

/-- **Goal 1.** With every other step complemented, `N` is conserved at every step. -/
theorem ones_runC (t : ℕ) (x : State m) : ones (runC m t x) = ones x := by
  unfold runC
  have h := ones_evolve m t x
  have hle := ones_le x
  have hc := ones_cpl_add (evolve m critEquiv t x)
  unfold par at h
  split_ifs at h ⊢ with ht
  · exact h
  · omega

end Box

/-! ## 2. Goal 3: finite averages and the law of total covariance -/

section Avg

variable {Ω κ : Type*} [Fintype Ω] [DecidableEq κ]

/-- Expectation under the uniform law on a finite space. -/
def avg (f : Ω → ℝ) : ℝ := (∑ ω, f ω) / Fintype.card Ω

/-- The sector `N = k`. -/
def fib (N : Ω → κ) (k : κ) : Finset Ω := univ.filter fun ω => N ω = k

/-- `E[f | N = k]`: average over the sector (`0` on an empty sector). -/
def cAvg (N : Ω → κ) (f : Ω → ℝ) (k : κ) : ℝ := (∑ ω ∈ fib N k, f ω) / (fib N k).card

/-- Covariance. -/
def covA (f g : Ω → ℝ) : ℝ := avg (fun ω => f ω * g ω) - avg f * avg g

/-- `Cov(f, g | N = k)`. -/
def cCov (N : Ω → κ) (f g : Ω → ℝ) (k : κ) : ℝ :=
  cAvg N (fun ω => f ω * g ω) k - cAvg N f k * cAvg N g k

lemma avg_sub (f g : Ω → ℝ) : avg (fun ω => f ω - g ω) = avg f - avg g := by
  simp only [avg, sum_sub_distrib, sub_div]

/-- Pulling out a function of `N`, then the tower property. -/
theorem sum_mul_cAvg (N : Ω → κ) (φ : κ → ℝ) (f : Ω → ℝ) :
    ∑ ω, φ (N ω) * cAvg N f (N ω) = ∑ ω, φ (N ω) * f ω := by
  have hmaps : ∀ ω ∈ (univ : Finset Ω), N ω ∈ univ.image N :=
    fun ω _ => mem_image_of_mem N (mem_univ ω)
  rw [← sum_fiberwise_of_maps_to hmaps, ← sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl fun k _ => ?_
  have e1 : ∀ ω ∈ univ.filter (fun ω => N ω = k),
      φ (N ω) * cAvg N f (N ω) = φ k * cAvg N f k := by
    intro ω hω; rw [(mem_filter.1 hω).2]
  have e2 : ∀ ω ∈ univ.filter (fun ω => N ω = k), φ (N ω) * f ω = φ k * f ω := by
    intro ω hω; rw [(mem_filter.1 hω).2]
  rw [sum_congr rfl e1, sum_congr rfl e2, sum_const, ← mul_sum, nsmul_eq_mul]
  change ((fib N k).card : ℝ) * (φ k * ((∑ ω ∈ fib N k, f ω) / (fib N k).card)) =
    φ k * ∑ ω ∈ fib N k, f ω
  by_cases h : (fib N k).card = 0
  · rw [card_eq_zero.1 h]; simp
  · have h' : ((fib N k).card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 h
    calc ((fib N k).card : ℝ) * (φ k * ((∑ ω ∈ fib N k, f ω) / (fib N k).card))
        = φ k * (∑ ω ∈ fib N k, f ω) * (((fib N k).card : ℝ) / (fib N k).card) := by ring
      _ = φ k * ∑ ω ∈ fib N k, f ω := by rw [div_self h', mul_one]

/-- **Goal 3: law of total covariance.**
`Cov(f, g) = E[Cov(f, g | N)] + Cov(E[f | N], E[g | N])`. *Textbook.* -/
theorem total_cov (N : Ω → κ) (f g : Ω → ℝ) :
    covA f g = avg (fun ω => cCov N f g (N ω)) +
      covA (fun ω => cAvg N f (N ω)) (fun ω => cAvg N g (N ω)) := by
  have tower : ∀ h : Ω → ℝ, avg (fun ω => cAvg N h (N ω)) = avg h := by
    intro h; unfold avg; congr 1
    simpa using sum_mul_cAvg N (fun _ => 1) h
  unfold covA cCov
  rw [avg_sub, tower, tower f, tower g]
  ring

/-- **Goal 3, for two bits** (`boolCoin` = indicator of `true`). *Textbook.* -/
theorem total_cov_bits (N : Ω → κ) (h h' : Ω → Bool) :
    covA (fun ω => boolCoin (h ω)) (fun ω => boolCoin (h' ω)) =
      avg (fun ω => cCov N (fun ω => boolCoin (h ω)) (fun ω => boolCoin (h' ω)) (N ω)) +
      covA (fun ω => cAvg N (fun ω => boolCoin (h ω)) (N ω))
        (fun ω => cAvg N (fun ω => boolCoin (h' ω)) (N ω)) :=
  total_cov N _ _

end Avg

/-- `avg` is the expectation under the uniform start `unif`. -/
theorem integral_unif {ι : Type*} [Fintype ι] [DecidableEq ι] (f : (ι → Bool) → ℝ) :
    ∫ x, f x ∂(unif ι) = avg f := by
  rw [integral_fintype Integrable.of_finite, avg]
  have hc : ((2⁻¹ : ENNReal) ^ Fintype.card ι).toReal = ((2 : ℝ) ^ Fintype.card ι)⁻¹ := by
    rw [ENNReal.toReal_pow, ENNReal.toReal_inv]; simp
  simp only [measureReal_def, unif_singleton, hc, smul_eq_mul, ← mul_sum, Fintype.card_fun,
    Fintype.card_bool]
  push_cast; ring

/-! ## 3. Goal 2: the binomial law of `N` and `P(heat | N)` -/

section Binomial

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The live cells. -/
def liveSet (x : ι → Bool) : Finset ι := univ.filter fun i => x i = true

omit [DecidableEq ι] in
lemma ones_eq_card (x : ι → Bool) : ones x = (liveSet x).card := by
  rw [ones, liveSet, card_filter]
  exact sum_congr rfl fun i _ => by cases x i <;> simp

/-- The number of states with `N = k` is `C(n, k)`. -/
theorem card_fib_ones (k : ℕ) : (fib (ones (ι := ι)) k).card = (Fintype.card ι).choose k := by
  rw [← card_univ (α := ι), ← card_powersetCard]
  refine card_nbij' liveSet (fun s i => decide (i ∈ s)) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [fib, mem_coe, mem_filter, mem_univ, true_and] at hx
    simp only [mem_coe, mem_powersetCard, subset_univ, true_and]
    rw [← ones_eq_card]; exact hx
  · intro s hs
    simp only [mem_coe, mem_powersetCard, subset_univ, true_and] at hs
    simp only [fib, mem_coe, mem_filter, mem_univ, true_and]
    rw [ones_eq_card]
    have : liveSet (fun i => decide (i ∈ s)) = s := by ext i; simp [liveSet]
    rw [this, hs]
  · intro x _
    funext i; simp [liveSet]
  · intro s _
    ext i; simp [liveSet]

/-- Expectation of a function of `N` under the uniform start: a binomial sum. -/
def binE (n : ℕ) (φ : ℕ → ℝ) : ℝ := (∑ k ∈ range (n + 1), (n.choose k : ℝ) * φ k) / 2 ^ n

theorem avg_comp_ones (φ : ℕ → ℝ) :
    avg (fun x : ι → Bool => φ (ones x)) = binE (Fintype.card ι) φ := by
  unfold avg binE
  rw [Fintype.card_fun, Fintype.card_bool]
  push_cast
  congr 1
  have hmaps : ∀ x ∈ (univ : Finset (ι → Bool)), ones x ∈ range (Fintype.card ι + 1) :=
    fun x _ => mem_range.2 (Nat.lt_succ_of_le (ones_le x))
  rw [← sum_fiberwise_of_maps_to' hmaps]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_const, nsmul_eq_mul]
  have := card_fib_ones (ι := ι) k
  unfold fib at this
  rw [this]

/-- **Goal 2a.** Under the uniform start, `N ~ Binomial(n, 1/2)`. *Textbook.* -/
theorem binomial_law (k : ℕ) :
    (unif ι).real {x | ones x = k} = (Fintype.card ι).choose k / 2 ^ Fintype.card ι := by
  rw [← integral_indicator_one ((Set.to_countable _).measurableSet), integral_unif]
  have hfun : (Set.indicator {x : ι → Bool | ones x = k} 1 : (ι → Bool) → ℝ) =
      fun x => (fun j => if j = k then (1 : ℝ) else 0) (ones x) := by
    funext x; simp [Set.indicator_apply]
  rw [hfun, avg_comp_ones (fun j => if j = k then (1 : ℝ) else 0)]
  unfold binE
  congr 1
  simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_range]
  split_ifs with hk
  · rfl
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]

/-- The number of states with `N = k + 2` and both cells `p, q` live is `C(n − 2, k)`. -/
theorem card_fib_pair {p q : ι} (hpq : p ≠ q) (k : ℕ) :
    (univ.filter fun x : ι → Bool => ones x = k + 2 ∧ x p = true ∧ x q = true).card =
      (Fintype.card ι - 2).choose k := by
  have hc : ({p, q}ᶜ : Finset ι).card = Fintype.card ι - 2 := by
    rw [card_compl, card_pair hpq]
  rw [← hc, ← card_powersetCard]
  refine card_nbij' (fun x => liveSet x \ {p, q}) (fun s i => decide (i ∈ s ∨ i = p ∨ i = q))
    ?_ ?_ ?_ ?_
  · intro x hx
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hx
    obtain ⟨h1, h2, h3⟩ := hx
    simp only [mem_coe, mem_powersetCard]
    constructor
    · intro i hi
      simp only [Finset.mem_sdiff] at hi
      exact mem_compl.2 hi.2
    · have hsub : ({p, q} : Finset ι) ⊆ liveSet x := by
        intro i hi
        simp only [mem_insert, mem_singleton] at hi
        rcases hi with rfl | rfl <;> simp [liveSet, h2, h3]
      have := card_sdiff_of_subset hsub
      rw [← ones_eq_card, h1, card_pair hpq] at this
      omega
  · intro s hs
    simp only [mem_coe, mem_powersetCard] at hs
    obtain ⟨hs1, hs2⟩ := hs
    have hp : p ∉ s := fun h => by have := hs1 h; simp at this
    have hq : q ∉ s := fun h => by have := hs1 h; simp at this
    simp only [mem_coe, mem_filter, mem_univ, true_and, decide_eq_true_eq]
    refine ⟨?_, by simp, by simp⟩
    rw [ones_eq_card]
    have : liveSet (fun i => decide (i ∈ s ∨ i = p ∨ i = q)) = insert p (insert q s) := by
      ext i; simp [liveSet]; tauto
    rw [this, card_insert_of_notMem (by simp [hpq, hp]), card_insert_of_notMem hq]
    omega
  · intro x hx
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hx
    funext i
    by_cases hip : i = p
    · subst hip; simp [hx.2.1]
    · by_cases hiq : i = q
      · subst hiq; simp [hx.2.2]
      · simp [liveSet, hip, hiq]
  · intro s hs
    simp only [mem_coe, mem_powersetCard] at hs
    ext i
    have hi : i ∈ s → i ≠ p ∧ i ≠ q := by
      intro h; have := mem_compl.1 (hs.1 h); simp only [mem_insert, mem_singleton, not_or] at this
      exact this
    simp only [liveSet, Finset.mem_sdiff, mem_filter, mem_univ, true_and, decide_eq_true_eq,
      mem_insert, mem_singleton]
    tauto

/-- The heat bit as a number: `1` if the NAND wall bit of `p, q` is heat. -/
def heat (p q : ι) (x : ι → Bool) : ℝ := boolCoin (nandW p q x)

/-- `g(k) = 1 − k(k − 1)/(n(n − 1))`. -/
def gH (n k : ℕ) : ℝ := 1 - (k : ℝ) * ((k : ℝ) - 1) / ((n : ℝ) * ((n : ℝ) - 1))

/-- **Goal 2b.** `P(heat | N = k) = 1 − k(k − 1)/(n(n − 1))` for a fixed pair `p ≠ q`.
*Textbook (counting).* -/
theorem heat_given_N {p q : ι} (hpq : p ≠ q) {k : ℕ} (hk : k ≤ Fintype.card ι) :
    cAvg ones (heat p q) k = gH (Fintype.card ι) k := by
  have hheat : ∀ x : ι → Bool,
      heat p q x = 1 - if (x p = true ∧ x q = true) then 1 else 0 := by
    intro x; unfold heat nandW boolCoin
    rcases Bool.eq_false_or_eq_true (x p) with h1 | h1 <;>
      rcases Bool.eq_false_or_eq_true (x q) with h2 | h2 <;> simp [h1, h2]
  have hsum : ∑ x ∈ fib ones k, heat p q x = ((fib (ones (ι := ι)) k).card : ℝ) -
      (((fib ones k).filter fun x : ι → Bool => x p = true ∧ x q = true).card : ℝ) := by
    rw [sum_congr rfl fun x _ => hheat x, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one,
      sum_boole]
  have hC : ((Fintype.card ι).choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos hk).ne'
  unfold cAvg
  rw [hsum, card_fib_ones]
  have hsubpair : ∀ x : ι → Bool, x p = true → x q = true → 2 ≤ ones x := by
    intro x h1 h2
    have hsub : ({p, q} : Finset ι) ⊆ liveSet x := by
      intro i hi
      simp only [mem_insert, mem_singleton] at hi
      rcases hi with rfl | rfl <;> simp [liveSet, h1, h2]
    have := card_le_card hsub
    rw [card_pair hpq, ← ones_eq_card] at this
    exact this
  rcases Nat.lt_or_ge k 2 with hk2 | hk2
  · have hempty : ((fib ones k).filter fun x : ι → Bool => x p = true ∧ x q = true) = ∅ := by
      apply filter_eq_empty_iff.2
      rintro x hx ⟨h1, h2⟩
      simp only [fib, mem_filter, mem_univ, true_and] at hx
      have := hsubpair x h1 h2
      omega
    rw [hempty, card_empty, Nat.cast_zero, sub_zero, div_self hC]
    unfold gH
    have : (k : ℝ) * ((k : ℝ) - 1) = 0 := by interval_cases k <;> norm_num
    rw [this, zero_div, sub_zero]
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    have hpairs : ((fib ones (j + 2)).filter fun x : ι → Bool => x p = true ∧ x q = true) =
        univ.filter fun x : ι → Bool => ones x = j + 2 ∧ x p = true ∧ x q = true := by
      unfold fib; rw [filter_filter]
    rw [hpairs, card_fib_pair hpq]
    obtain ⟨a, ha⟩ : ∃ a, Fintype.card ι = a + 2 := ⟨Fintype.card ι - 2, by omega⟩
    rw [ha] at hC ⊢
    rw [show a + 2 - 2 = a by omega]
    have e1 : ((a + 2).choose (j + 2) : ℝ) * ((j : ℝ) + 2) =
        ((a : ℝ) + 2) * ((a + 1).choose (j + 1) : ℝ) := by
      have h' : (a + 2) * (a + 1).choose (j + 1) = (a + 2).choose (j + 2) * (j + 2) :=
        Nat.add_one_mul_choose_eq (a + 1) (j + 1)
      exact_mod_cast h'.symm
    have e2 : ((a + 1).choose (j + 1) : ℝ) * ((j : ℝ) + 1) =
        ((a : ℝ) + 1) * (a.choose j : ℝ) := by
      have h' : (a + 1) * a.choose j = (a + 1).choose (j + 1) * (j + 1) :=
        Nat.add_one_mul_choose_eq a j
      exact_mod_cast h'.symm
    have key : (a.choose j : ℝ) * (((a : ℝ) + 2) * ((a : ℝ) + 1)) =
        ((a + 2).choose (j + 2) : ℝ) * (((j : ℝ) + 2) * ((j : ℝ) + 1)) := by
      linear_combination (-((j : ℝ) + 1)) * e1 + (-((a : ℝ) + 2)) * e2
    have hZ : (((a + 2 : ℕ) : ℝ) * (((a + 2 : ℕ) : ℝ) - 1)) ≠ 0 := by
      push_cast
      have : (0 : ℝ) < ((a : ℝ) + 2) * ((a : ℝ) + 2 - 1) := by
        have : (0 : ℝ) ≤ a := Nat.cast_nonneg a
        nlinarith
      exact this.ne'
    have hYZ : ((j + 2 : ℕ) : ℝ) * (((j + 2 : ℕ) : ℝ) - 1) /
        (((a + 2 : ℕ) : ℝ) * (((a + 2 : ℕ) : ℝ) - 1)) =
        (a.choose j : ℝ) / ((a + 2).choose (j + 2) : ℝ) := by
      rw [div_eq_div_iff hZ hC]
      push_cast
      linear_combination (-1 : ℝ) * key
    unfold gH
    rw [hYZ, sub_div, div_self hC]

end Binomial

/-! ## 4. Goal 4: the floor in closed form -/

section FarFieldMoments

/-- `F(k) = k(k − 1)`. -/
def F2 (k : ℕ) : ℝ := (k : ℝ) * ((k : ℝ) - 1)

/-- `G(k) = (n − k)(n − k − 1)`: `F` read from the other end. -/
def G2 (n k : ℕ) : ℝ := ((n : ℝ) - k) * ((n : ℝ) - k - 1)

/-- `k·C(a+1, k) = (a+1)·C(a, k−1)`, inside a sum. -/
lemma pull (a : ℕ) (f : ℕ → ℝ) :
    ∑ k ∈ range (a + 1 + 1), ((a + 1).choose k : ℝ) * ((k : ℝ) * f k) =
      ((a + 1 : ℕ) : ℝ) * ∑ j ∈ range (a + 1), (a.choose j : ℝ) * f (j + 1) := by
  rw [sum_range_succ', mul_sum]
  simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
  refine sum_congr rfl fun j _ => ?_
  have h' : ((a + 1).choose (j + 1) : ℝ) * ((j : ℝ) + 1) = ((a : ℝ) + 1) * (a.choose j : ℝ) := by
    have h := Nat.add_one_mul_choose_eq a j
    exact_mod_cast h.symm
  push_cast
  linear_combination (f (j + 1)) * h'

lemma mom0 (n : ℕ) : ∑ k ∈ range (n + 1), (n.choose k : ℝ) = 2 ^ n := by
  exact_mod_cast Nat.sum_range_choose n

lemma mom1 (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ range (n + 1), (n.choose k : ℝ) * k = n * 2 ^ (n - 1) := by
  obtain ⟨a, rfl⟩ : ∃ a, n = a + 1 := ⟨n - 1, by omega⟩
  have h : ∑ k ∈ range (a + 1 + 1), ((a + 1).choose k : ℝ) * ((k : ℝ) * 1) =
      ((a + 1 : ℕ) : ℝ) * ∑ j ∈ range (a + 1), (a.choose j : ℝ) * 1 := pull a (fun _ => 1)
  simp only [mul_one] at h
  rw [h, mom0, Nat.add_sub_cancel]

lemma momF (n : ℕ) (hn : 2 ≤ n) :
    ∑ k ∈ range (n + 1), (n.choose k : ℝ) * F2 k = n * (n - 1) * 2 ^ (n - 2) := by
  obtain ⟨a, rfl⟩ : ∃ a, n = a + 1 + 1 := ⟨n - 2, by omega⟩
  have h : ∑ k ∈ range (a + 1 + 1 + 1), ((a + 1 + 1).choose k : ℝ) * ((k : ℝ) * ((k : ℝ) - 1)) =
      ((a + 1 + 1 : ℕ) : ℝ) * ∑ j ∈ range (a + 1 + 1),
        ((a + 1).choose j : ℝ) * (((j + 1 : ℕ) : ℝ) - 1) := pull (a + 1) (fun k => (k : ℝ) - 1)
  have h2 : ∑ j ∈ range (a + 1 + 1), ((a + 1).choose j : ℝ) * (((j + 1 : ℕ) : ℝ) - 1) =
      ∑ j ∈ range (a + 1 + 1), ((a + 1).choose j : ℝ) * j := by
    refine sum_congr rfl fun j _ => ?_; push_cast; ring
  unfold F2
  rw [h, h2, mom1 (a + 1) (by omega), show a + 1 + 1 - 2 = a by omega,
    show a + 1 - 1 = a by omega]
  push_cast; ring

lemma momF2 (n : ℕ) (hn : 4 ≤ n) :
    ∑ k ∈ range (n + 1), (n.choose k : ℝ) * F2 k ^ 2 =
      n * (n - 1) * (n ^ 2 + 3 * n - 2) * 2 ^ (n - 4) := by
  obtain ⟨c, rfl⟩ : ∃ c, n = c + 1 + 1 + 1 + 1 := ⟨n - 4, by omega⟩
  have s1 : ∑ k ∈ range (c + 1 + 1 + 1 + 1 + 1), ((c + 1 + 1 + 1 + 1).choose k : ℝ) * F2 k ^ 2 =
      ∑ k ∈ range (c + 1 + 1 + 1 + 1 + 1),
        ((c + 1 + 1 + 1 + 1).choose k : ℝ) * ((k : ℝ) * (((k : ℝ) - 1) * F2 k)) := by
    refine sum_congr rfl fun k _ => ?_; unfold F2; ring
  have s2 : ∑ k ∈ range (c + 1 + 1 + 1 + 1 + 1),
        ((c + 1 + 1 + 1 + 1).choose k : ℝ) * ((k : ℝ) * (((k : ℝ) - 1) * F2 k)) =
      ((c + 1 + 1 + 1 + 1 : ℕ) : ℝ) * ∑ j ∈ range (c + 1 + 1 + 1 + 1),
        ((c + 1 + 1 + 1).choose j : ℝ) * ((((j + 1 : ℕ) : ℝ) - 1) * F2 (j + 1)) :=
    pull (c + 1 + 1 + 1) (fun k => ((k : ℝ) - 1) * F2 k)
  have s3 : ∑ j ∈ range (c + 1 + 1 + 1 + 1),
        ((c + 1 + 1 + 1).choose j : ℝ) * ((((j + 1 : ℕ) : ℝ) - 1) * F2 (j + 1)) =
      ∑ j ∈ range (c + 1 + 1 + 1 + 1),
        ((c + 1 + 1 + 1).choose j : ℝ) * ((j : ℝ) * (((j : ℝ) + 1) * (j : ℝ))) := by
    refine sum_congr rfl fun j _ => ?_; unfold F2; push_cast; ring
  have s4 : ∑ j ∈ range (c + 1 + 1 + 1 + 1),
        ((c + 1 + 1 + 1).choose j : ℝ) * ((j : ℝ) * (((j : ℝ) + 1) * (j : ℝ))) =
      ((c + 1 + 1 + 1 : ℕ) : ℝ) * ∑ i ∈ range (c + 1 + 1 + 1),
        ((c + 1 + 1).choose i : ℝ) * ((((i + 1 : ℕ) : ℝ) + 1) * ((i + 1 : ℕ) : ℝ)) :=
    pull (c + 1 + 1) (fun j => ((j : ℝ) + 1) * (j : ℝ))
  have s5 : ∑ i ∈ range (c + 1 + 1 + 1),
        ((c + 1 + 1).choose i : ℝ) * ((((i + 1 : ℕ) : ℝ) + 1) * ((i + 1 : ℕ) : ℝ)) =
      ∑ i ∈ range (c + 1 + 1 + 1), ((c + 1 + 1).choose i : ℝ) * F2 i +
        4 * ∑ i ∈ range (c + 1 + 1 + 1), ((c + 1 + 1).choose i : ℝ) * i +
        2 * ∑ i ∈ range (c + 1 + 1 + 1), ((c + 1 + 1).choose i : ℝ) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_; unfold F2; push_cast; ring
  rw [s1, s2, s3, s4, s5, momF _ (by omega), mom1 _ (by omega), mom0,
    show c + 1 + 1 + 1 + 1 - 4 = c by omega, show c + 1 + 1 - 2 = c by omega,
    show c + 1 + 1 - 1 = c + 1 by omega]
  push_cast; ring

/-- Reflection `k ↦ n − k` leaves binomial sums unchanged. -/
lemma sum_reflect (n : ℕ) (φ : ℕ → ℝ) :
    ∑ k ∈ range (n + 1), (n.choose k : ℝ) * φ (n - k) =
      ∑ k ∈ range (n + 1), (n.choose k : ℝ) * φ k := by
  rw [← sum_range_reflect (fun k => (n.choose k : ℝ) * φ k) (n + 1)]
  refine sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hk)
  simp only [Nat.add_sub_cancel]
  rw [Nat.choose_symm hk']

lemma momG (n : ℕ) :
    ∑ k ∈ range (n + 1), (n.choose k : ℝ) * G2 n k =
      ∑ k ∈ range (n + 1), (n.choose k : ℝ) * F2 k := by
  rw [← sum_reflect n F2]
  refine sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hk)
  unfold F2 G2; rw [Nat.cast_sub hk']

lemma momFG (n : ℕ) (hn : 4 ≤ n) :
    ∑ k ∈ range (n + 1), (n.choose k : ℝ) * (F2 k * G2 n k) =
      n * (n - 1) * (n - 2) * (n - 3) * 2 ^ (n - 4) := by
  obtain ⟨c, rfl⟩ : ∃ c, n = c + 1 + 1 + 1 + 1 := ⟨n - 4, by omega⟩
  have s1 : ∑ k ∈ range (c + 1 + 1 + 1 + 1 + 1),
        ((c + 1 + 1 + 1 + 1).choose k : ℝ) * (F2 k * G2 (c + 1 + 1 + 1 + 1) k) =
      ∑ k ∈ range (c + 1 + 1 + 1 + 1 + 1), ((c + 1 + 1 + 1 + 1).choose k : ℝ) *
        ((k : ℝ) * (((k : ℝ) - 1) * G2 (c + 1 + 1 + 1 + 1) k)) := by
    refine sum_congr rfl fun k _ => ?_; unfold F2; ring
  have s2 : ∑ k ∈ range (c + 1 + 1 + 1 + 1 + 1), ((c + 1 + 1 + 1 + 1).choose k : ℝ) *
        ((k : ℝ) * (((k : ℝ) - 1) * G2 (c + 1 + 1 + 1 + 1) k)) =
      ((c + 1 + 1 + 1 + 1 : ℕ) : ℝ) * ∑ j ∈ range (c + 1 + 1 + 1 + 1),
        ((c + 1 + 1 + 1).choose j : ℝ) *
          ((((j + 1 : ℕ) : ℝ) - 1) * G2 (c + 1 + 1 + 1 + 1) (j + 1)) :=
    pull (c + 1 + 1 + 1) (fun k => ((k : ℝ) - 1) * G2 (c + 1 + 1 + 1 + 1) k)
  have s3 : ∑ j ∈ range (c + 1 + 1 + 1 + 1), ((c + 1 + 1 + 1).choose j : ℝ) *
        ((((j + 1 : ℕ) : ℝ) - 1) * G2 (c + 1 + 1 + 1 + 1) (j + 1)) =
      ∑ j ∈ range (c + 1 + 1 + 1 + 1), ((c + 1 + 1 + 1).choose j : ℝ) *
        ((j : ℝ) * G2 (c + 1 + 1 + 1 + 1) (j + 1)) := by
    refine sum_congr rfl fun j _ => ?_; push_cast; ring
  have s4 : ∑ j ∈ range (c + 1 + 1 + 1 + 1), ((c + 1 + 1 + 1).choose j : ℝ) *
        ((j : ℝ) * G2 (c + 1 + 1 + 1 + 1) (j + 1)) =
      ((c + 1 + 1 + 1 : ℕ) : ℝ) * ∑ i ∈ range (c + 1 + 1 + 1),
        ((c + 1 + 1).choose i : ℝ) * G2 (c + 1 + 1 + 1 + 1) (i + 1 + 1) :=
    pull (c + 1 + 1) (fun j => G2 (c + 1 + 1 + 1 + 1) (j + 1))
  have s5 : ∑ i ∈ range (c + 1 + 1 + 1),
        ((c + 1 + 1).choose i : ℝ) * G2 (c + 1 + 1 + 1 + 1) (i + 1 + 1) =
      ∑ i ∈ range (c + 1 + 1 + 1), ((c + 1 + 1).choose i : ℝ) * G2 (c + 1 + 1) i := by
    refine sum_congr rfl fun i _ => ?_; unfold G2; push_cast; ring
  rw [s1, s2, s3, s4, s5, momG, momF _ (by omega), show c + 1 + 1 + 1 + 1 - 4 = c by omega,
    show c + 1 + 1 - 2 = c by omega]
  push_cast; ring

lemma pow_sub_two_eq (n : ℕ) (hn : 2 ≤ n) : (2 : ℝ) ^ (n - 2) = 2 ^ n / 4 := by
  rw [eq_div_iff (by norm_num : (4 : ℝ) ≠ 0)]
  calc (2 : ℝ) ^ (n - 2) * 4 = 2 ^ (n - 2) * 2 ^ 2 := by norm_num
    _ = 2 ^ n := by rw [← pow_add, Nat.sub_add_cancel hn]

lemma pow_sub_four_eq (n : ℕ) (hn : 4 ≤ n) : (2 : ℝ) ^ (n - 4) = 2 ^ n / 16 := by
  rw [eq_div_iff (by norm_num : (16 : ℝ) ≠ 0)]
  calc (2 : ℝ) ^ (n - 4) * 16 = 2 ^ (n - 4) * 2 ^ 4 := by norm_num
    _ = 2 ^ n := by rw [← pow_add, Nat.sub_add_cancel hn]

end FarFieldMoments

section Floor

/-- Covariance of two functions of `N ~ Binomial(n, 1/2)`. -/
def binCov (n : ℕ) (φ ψ : ℕ → ℝ) : ℝ := binE n (fun k => φ k * ψ k) - binE n φ * binE n ψ

/-- The floor at even lag: `Var g(N)`. -/
def floorVar (n : ℕ) : ℝ := binCov n (gH n) (gH n)

/-- The floor at odd lag: `Cov(g(N), g(n − N))`. -/
def floorCov (n : ℕ) : ℝ := binCov n (gH n) (fun k => gH n (n - k))

lemma binE_congr {n : ℕ} {φ ψ : ℕ → ℝ} (h : ∀ k ≤ n, φ k = ψ k) : binE n φ = binE n ψ := by
  unfold binE; congr 1
  exact sum_congr rfl fun k hk => by rw [h k (Nat.lt_succ_iff.1 (mem_range.1 hk))]

lemma binE_reflect (n : ℕ) (φ : ℕ → ℝ) : binE n (fun k => φ (n - k)) = binE n φ := by
  unfold binE; rw [sum_reflect]

lemma decomp1 (n : ℕ) :
    ∑ k ∈ range (n + 1), (n.choose k : ℝ) * gH n k =
      ∑ k ∈ range (n + 1), (n.choose k : ℝ) -
        (∑ k ∈ range (n + 1), (n.choose k : ℝ) * F2 k) / (n * (n - 1)) := by
  rw [sum_div, ← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  unfold gH F2; ring

lemma decomp2 (n : ℕ) :
    ∑ k ∈ range (n + 1), (n.choose k : ℝ) * (gH n k * gH n k) =
      ∑ k ∈ range (n + 1), (n.choose k : ℝ) -
        2 * (∑ k ∈ range (n + 1), (n.choose k : ℝ) * F2 k) / (n * (n - 1)) +
        (∑ k ∈ range (n + 1), (n.choose k : ℝ) * F2 k ^ 2) / (n * (n - 1)) ^ 2 := by
  rw [mul_sum, sum_div, sum_div, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  unfold gH F2; generalize (n : ℝ) * ((n : ℝ) - 1) = A; ring

lemma decomp4 (n : ℕ) :
    ∑ k ∈ range (n + 1), (n.choose k : ℝ) * (gH n k * gH n (n - k)) =
      ∑ k ∈ range (n + 1), (n.choose k : ℝ) -
        (∑ k ∈ range (n + 1), (n.choose k : ℝ) * F2 k) / (n * (n - 1)) -
        (∑ k ∈ range (n + 1), (n.choose k : ℝ) * G2 n k) / (n * (n - 1)) +
        (∑ k ∈ range (n + 1), (n.choose k : ℝ) * (F2 k * G2 n k)) / (n * (n - 1)) ^ 2 := by
  rw [sum_div, sum_div, sum_div, ← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hk)
  unfold gH F2 G2; rw [Nat.cast_sub hk']; generalize (n : ℝ) * ((n : ℝ) - 1) = A; ring

lemma n_ne (n : ℕ) (hn : 2 ≤ n) : (n : ℝ) ≠ 0 ∧ (n : ℝ) - 1 ≠ 0 := by
  have : (2 : ℝ) ≤ n := by exact_mod_cast hn
  constructor <;> intro h <;> linarith

/-- `E[g(N)] = 3/4`: the static heat probability. -/
theorem binE_gH (n : ℕ) (hn : 2 ≤ n) : binE n (gH n) = 3 / 4 := by
  obtain ⟨h0, h1⟩ := n_ne n hn
  show (∑ k ∈ range (n + 1), (n.choose k : ℝ) * gH n k) / 2 ^ n = 3 / 4
  rw [decomp1, mom0, momF n hn, pow_sub_two_eq n hn]
  field_simp
  ring

theorem binE_gHr (n : ℕ) (hn : 2 ≤ n) : binE n (fun k => gH n (n - k)) = 3 / 4 := by
  rw [binE_reflect, binE_gH n hn]

theorem binE_gH2 (n : ℕ) (hn : 4 ≤ n) :
    binE n (fun k => gH n k * gH n k) = 9 / 16 + (2 * n - 1) / (8 * n * (n - 1)) := by
  obtain ⟨h0, h1⟩ := n_ne n (by omega)
  show (∑ k ∈ range (n + 1), (n.choose k : ℝ) * (gH n k * gH n k)) / 2 ^ n = _
  rw [decomp2, mom0, momF n (by omega), momF2 n hn, pow_sub_two_eq n (by omega),
    pow_sub_four_eq n hn]
  field_simp
  ring

theorem binE_gHgHr (n : ℕ) (hn : 4 ≤ n) :
    binE n (fun k => gH n k * gH n (n - k)) = 9 / 16 - (2 * n - 3) / (8 * n * (n - 1)) := by
  obtain ⟨h0, h1⟩ := n_ne n (by omega)
  show (∑ k ∈ range (n + 1), (n.choose k : ℝ) * (gH n k * gH n (n - k))) / 2 ^ n = _
  rw [decomp4, mom0, momG, momF n (by omega), momFG n hn, pow_sub_two_eq n (by omega),
    pow_sub_four_eq n hn]
  field_simp
  ring

/-- **Goal 4.** `Var g(N) = (2n − 1)/(8n(n − 1))`. *New to us (elementary).* -/
theorem floorVar_eq (n : ℕ) (hn : 4 ≤ n) : floorVar n = (2 * n - 1) / (8 * n * (n - 1)) := by
  show binE n (fun k => gH n k * gH n k) - binE n (gH n) * binE n (gH n) = _
  rw [binE_gH2 n hn, binE_gH n (by omega)]; ring

/-- **Goal 4.** `Cov(g(N), g(n − N)) = −(2n − 3)/(8n(n − 1))`. *New to us (elementary).* -/
theorem floorCov_eq (n : ℕ) (hn : 4 ≤ n) :
    floorCov n = -(2 * n - 3) / (8 * n * (n - 1)) := by
  show binE n (fun k => gH n k * gH n (n - k)) -
    binE n (gH n) * binE n (fun k => gH n (n - k)) = _
  rw [binE_gHgHr n hn, binE_gH n (by omega), binE_gHr n (by omega)]; ring

/-- **Goal 4.** Both floors are `±1/(4n)` plus exactly `1/(8n(n − 1))`. -/
theorem floor_expansions (n : ℕ) (hn : 4 ≤ n) :
    floorVar n = 1 / (4 * n) + 1 / (8 * n * (n - 1)) ∧
      floorCov n = -(1 / (4 * n)) + 1 / (8 * n * (n - 1)) := by
  obtain ⟨h0, h1⟩ := n_ne n (by omega)
  rw [floorVar_eq n hn, floorCov_eq n hn]
  constructor <;> (field_simp; ring)

/-- **Goal 4.** `Var g(N) = 1/(4n) + O(1/n²)` (sign +) and `Cov(g(N), g(n − N)) = −1/(4n) + O(1/n²)`
(sign −), with the explicit bound `1/(4n²)` on the remainder. -/
theorem floor_bounds (n : ℕ) (hn : 4 ≤ n) :
    |floorVar n - 1 / (4 * n)| ≤ 1 / (4 * n ^ 2) ∧
      |floorCov n + 1 / (4 * n)| ≤ 1 / (4 * n ^ 2) ∧ 0 < floorVar n ∧ floorCov n < 0 := by
  obtain ⟨hv, hc⟩ := floor_expansions n hn
  have h4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : 0 < 8 * (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
  have hrem : 1 / (8 * (n : ℝ) * ((n : ℝ) - 1)) ≤ 1 / (4 * (n : ℝ) ^ 2) :=
    one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have hrem0 : 0 < 1 / (8 * (n : ℝ) * ((n : ℝ) - 1)) := one_div_pos.2 hpos
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hv, add_sub_cancel_left, abs_of_pos hrem0]; exact hrem
  · rw [hc, neg_add_cancel_comm, abs_of_pos hrem0]; exact hrem
  · rw [floorVar_eq n hn]
    apply div_pos _ hpos
    linarith
  · rw [floorCov_eq n hn]
    apply div_neg_of_neg_of_pos _ hpos
    linarith

/-- Covariance of two functions of `N` under the uniform start. -/
theorem covA_comp_ones {ι : Type*} [Fintype ι] [DecidableEq ι] (φ ψ : ℕ → ℝ) :
    covA (fun x : ι → Bool => φ (ones x)) (fun x => ψ (ones x)) =
      binCov (Fintype.card ι) φ ψ := by
  unfold covA binCov
  rw [avg_comp_ones (fun k => φ k * ψ k), avg_comp_ones φ, avg_comp_ones ψ]

/-- **Goal 4 as random variables.** `Var g(N) = floorVar n`, `Cov(g(N), g(n − N)) = floorCov n`. -/
theorem var_cov_gN {ι : Type*} [Fintype ι] [DecidableEq ι] :
    covA (fun x : ι → Bool => gH (Fintype.card ι) (ones x))
        (fun x => gH (Fintype.card ι) (ones x)) = floorVar (Fintype.card ι) ∧
      covA (fun x : ι → Bool => gH (Fintype.card ι) (ones x))
        (fun x => gH (Fintype.card ι) (Fintype.card ι - ones x)) =
        floorCov (Fintype.card ι) :=
  ⟨covA_comp_ones _ _, covA_comp_ones _ (fun k => gH (Fintype.card ι) (Fintype.card ι - k))⟩

end Floor

/-! ## 5. Goal 5: the floor under "mixes within sectors" -/

section Lag

variable (m : ℕ)

lemma four_le_card_cell : 4 ≤ Fintype.card (Cell m) := by
  simp only [Fintype.card_prod, Fintype.card_fin]; nlinarith

/-- The wall bit (as `0/1`) reading cells `pq` at time `t`, as a function of the start `x`. -/
def wb (pq : Cell m × Cell m) (t : ℕ) (x : State m) : ℝ :=
  heat pq.1 pq.2 (evolve m critEquiv t x)

/-- The Critters box maps the sector `N = k` onto the sector `N = par n t k`. -/
theorem cAvg_evolve (t k : ℕ) (hk : k ≤ Fintype.card (Cell m)) (φ : State m → ℝ) :
    cAvg ones (fun x => φ (evolve m critEquiv t x)) k =
      cAvg ones φ (par (Fintype.card (Cell m)) t k) := by
  have hpar : ∀ y : State m,
      ones y = k ↔ ones (evolve m critEquiv t y) = par (Fintype.card (Cell m)) t k := by
    intro y; rw [ones_evolve]; unfold par; have := ones_le y; split_ifs <;> omega
  have hs : ∑ x ∈ fib ones k, φ (evolve m critEquiv t x) =
      ∑ y ∈ fib ones (par (Fintype.card (Cell m)) t k), φ y := by
    apply sum_nbij' (evolve m critEquiv t) (evolve m critEquiv t).symm
    · intro x hx
      simp only [fib, mem_filter, mem_univ, true_and] at hx ⊢
      exact (hpar x).1 hx
    · intro y hy
      simp only [fib, mem_filter, mem_univ, true_and] at hy ⊢
      rw [hpar, Equiv.apply_symm_apply]; exact hy
    · intro x _; exact Equiv.symm_apply_apply _ _
    · intro y _; exact Equiv.apply_symm_apply _ _
    · intro x _; rfl
  have hc : (fib (ones (ι := Cell m)) k).card =
      (fib (ones (ι := Cell m)) (par (Fintype.card (Cell m)) t k)).card := by
    rw [card_fib_ones, card_fib_ones]
    unfold par; split_ifs
    · rfl
    · exact (Nat.choose_symm hk).symm
  unfold cAvg; rw [hs, hc]

/-- **Goal 5.** `E[h_t | N] = g(N)` for even `t` and `g(n − N)` for odd `t`, exactly. *New to us.* -/
theorem condMean_wb (pq : Cell m × Cell m) (hpq : pq.1 ≠ pq.2) (t : ℕ) (x : State m) :
    cAvg ones (wb m pq t) (ones x) =
      gH (Fintype.card (Cell m)) (par (Fintype.card (Cell m)) t (ones x)) := by
  have hk := ones_le x
  have hp : par (Fintype.card (Cell m)) t (ones x) ≤ Fintype.card (Cell m) := by
    unfold par; split_ifs <;> omega
  rw [show wb m pq t = fun y => heat pq.1 pq.2 (evolve m critEquiv t y) from rfl,
    cAvg_evolve m t (ones x) hk, heat_given_N hpq hp]

/-- The floor at lag `j`: `Var g(N)` for even `j`, `Cov(g(N), g(n − N))` for odd `j`. -/
def floorAt (n j : ℕ) : ℝ := if Even j then floorVar n else floorCov n

/-- **Goal 5.** The covariance of the conditional means of two wall bits `j` steps apart is the
floor of the lag's parity, whatever the time `t` and the two cell pairs. *New to us.* -/
theorem cov_condMeans (pq pq' : Cell m × Cell m) (hpq : pq.1 ≠ pq.2) (hpq' : pq'.1 ≠ pq'.2)
    (t j : ℕ) :
    covA (fun x : State m => cAvg ones (wb m pq t) (ones x))
        (fun x : State m => cAvg ones (wb m pq' (t + j)) (ones x)) =
      floorAt (Fintype.card (Cell m)) j := by
  have e : ∀ x : State m, cAvg ones (wb m pq t) (ones x) =
      gH (Fintype.card (Cell m)) (par (Fintype.card (Cell m)) t (ones x)) :=
    condMean_wb m pq hpq t
  have e' : ∀ x : State m, cAvg ones (wb m pq' (t + j)) (ones x) =
      gH (Fintype.card (Cell m)) (par (Fintype.card (Cell m)) (t + j) (ones x)) :=
    condMean_wb m pq' hpq' (t + j)
  simp only [e, e']
  rw [covA_comp_ones (fun k => gH (Fintype.card (Cell m)) (par (Fintype.card (Cell m)) t k))
    (fun k => gH (Fintype.card (Cell m)) (par (Fintype.card (Cell m)) (t + j) k))]
  set n := Fintype.card (Cell m)
  unfold floorAt floorVar floorCov
  rcases Nat.even_or_odd t with ht | ht <;> rcases Nat.even_or_odd j with hj | hj
  · have h1 : Even (t + j) := ht.add hj
    simp only [par, ite_eq_left ht, ite_eq_left h1, ite_eq_left hj]
  · have h1 : ¬Even (t + j) := Nat.not_even_iff_odd.2 (ht.add_odd hj)
    have hj' : ¬Even j := Nat.not_even_iff_odd.2 hj
    simp only [par, ite_eq_left ht, ite_eq_right h1, ite_eq_right hj']
  · have ht' : ¬Even t := Nat.not_even_iff_odd.2 ht
    have h1 : ¬Even (t + j) := Nat.not_even_iff_odd.2 (ht.add_even hj)
    simp only [par, ite_eq_right ht', ite_eq_right h1, ite_eq_left hj]
    unfold binCov
    rw [binE_reflect n (fun k => gH n k * gH n k), binE_reflect n (gH n)]
  · have ht' : ¬Even t := Nat.not_even_iff_odd.2 ht
    have h1 : Even (t + j) := ht.add_odd hj
    have hj' : ¬Even j := Nat.not_even_iff_odd.2 hj
    simp only [par, ite_eq_right ht', ite_eq_left h1, ite_eq_right hj']
    unfold binCov
    have : binE n (fun k => gH n (n - k) * gH n k) = binE n (fun k => gH n k * gH n (n - k)) := by
      rw [← binE_reflect n (fun k => gH n k * gH n (n - k))]
      exact binE_congr fun k hk => by simp only [Nat.sub_sub_self hk]
    rw [this]; ring

/-- **Goal 5: "mixes within sectors" — a named hypothesis, NOT proved here.** Within each sector of
fixed starting `N`, the box forgets: the mean conditional covariance between the wall bits at
times `t` and `t + j` tends to `0` as the lag `j` grows. -/
def MixesWithinSectors (pq pq' : Cell m × Cell m) (t : ℕ) : Prop :=
  Tendsto (fun j => avg (fun x : State m => cCov ones (wb m pq t) (wb m pq' (t + j)) (ones x)))
    atTop (𝓝 0)

/-- Exact split of the cross-time covariance: in-sector part plus the floor. -/
theorem cov_split (pq pq' : Cell m × Cell m) (hpq : pq.1 ≠ pq.2) (hpq' : pq'.1 ≠ pq'.2)
    (t j : ℕ) :
    covA (wb m pq t) (wb m pq' (t + j)) =
      avg (fun x : State m => cCov ones (wb m pq t) (wb m pq' (t + j)) (ones x)) +
        floorAt (Fintype.card (Cell m)) j := by
  rw [total_cov ones, cov_condMeans m pq pq' hpq hpq' t j]

/-- **Goal 5.** Under `MixesWithinSectors`, the long-lag covariance of two wall bits equals the
floor: `Cov(h_t, h_{t+j}) − floor(j) → 0`. *New to us (conditional on the hypothesis).* -/
theorem long_lag_floor (pq pq' : Cell m × Cell m) (hpq : pq.1 ≠ pq.2) (hpq' : pq'.1 ≠ pq'.2)
    (t : ℕ) (h : MixesWithinSectors m pq pq' t) :
    Tendsto (fun j => covA (wb m pq t) (wb m pq' (t + j)) - floorAt (Fintype.card (Cell m)) j)
      atTop (𝓝 0) :=
  Tendsto.congr (fun j => by rw [cov_split m pq pq' hpq hpq' t j]; ring) h

lemma tendsto_two_mul : Tendsto (fun i : ℕ => 2 * i) atTop atTop :=
  tendsto_atTop_atTop.2 fun b => ⟨b, fun i hi => by omega⟩

lemma tendsto_two_mul_add_one : Tendsto (fun i : ℕ => 2 * i + 1) atTop atTop :=
  tendsto_atTop_atTop.2 fun b => ⟨b, fun i hi => by omega⟩

/-- **Goal 5.** Even lags: `Cov(h_t, h_{t+2i}) → Var g(N) = 1/(4n) + O(1/n²)`. -/
theorem long_lag_even (pq pq' : Cell m × Cell m) (hpq : pq.1 ≠ pq.2) (hpq' : pq'.1 ≠ pq'.2)
    (t : ℕ) (h : MixesWithinSectors m pq pq' t) :
    Tendsto (fun i => covA (wb m pq t) (wb m pq' (t + 2 * i))) atTop
      (𝓝 (floorVar (Fintype.card (Cell m)))) := by
  have := ((long_lag_floor m pq pq' hpq hpq' t h).comp tendsto_two_mul).add_const
    (floorVar (Fintype.card (Cell m)))
  rw [zero_add] at this
  refine this.congr fun i => ?_
  simp only [Function.comp_apply, floorAt, ite_eq_left (even_two_mul i)]
  ring

/-- **Goal 5.** Odd lags: `Cov(h_t, h_{t+2i+1}) → Cov(g(N), g(n − N)) = −1/(4n) + O(1/n²)`. -/
theorem long_lag_odd (pq pq' : Cell m × Cell m) (hpq : pq.1 ≠ pq.2) (hpq' : pq'.1 ≠ pq'.2)
    (t : ℕ) (h : MixesWithinSectors m pq pq' t) :
    Tendsto (fun i => covA (wb m pq t) (wb m pq' (t + (2 * i + 1)))) atTop
      (𝓝 (floorCov (Fintype.card (Cell m)))) := by
  have := ((long_lag_floor m pq pq' hpq hpq' t h).comp tendsto_two_mul_add_one).add_const
    (floorCov (Fintype.card (Cell m)))
  rw [zero_add] at this
  have hodd : ∀ i : ℕ, ¬Even (2 * i + 1) := fun i => by
    rw [Nat.even_add_one]; simp
  refine this.congr fun i => ?_
  simp only [Function.comp_apply, floorAt, ite_eq_right (hodd i)]
  ring

end Lag


end TopDown.Floor.ForgettingFloor

/-! ## Axioms check -/

#print axioms TopDown.Floor.ForgettingFloor.critters_live
#print axioms TopDown.Floor.ForgettingFloor.critC_live
#print axioms TopDown.Floor.ForgettingFloor.ones_critC_step
#print axioms TopDown.Floor.ForgettingFloor.ones_critters_step
#print axioms TopDown.Floor.ForgettingFloor.ones_evolve
#print axioms TopDown.Floor.ForgettingFloor.ones_runC
#print axioms TopDown.Floor.ForgettingFloor.total_cov
#print axioms TopDown.Floor.ForgettingFloor.total_cov_bits
#print axioms TopDown.Floor.ForgettingFloor.integral_unif
#print axioms TopDown.Floor.ForgettingFloor.binomial_law
#print axioms TopDown.Floor.ForgettingFloor.heat_given_N
#print axioms TopDown.Floor.ForgettingFloor.floorVar_eq
#print axioms TopDown.Floor.ForgettingFloor.floorCov_eq
#print axioms TopDown.Floor.ForgettingFloor.floor_expansions
#print axioms TopDown.Floor.ForgettingFloor.floor_bounds
#print axioms TopDown.Floor.ForgettingFloor.var_cov_gN
#print axioms TopDown.Floor.ForgettingFloor.condMean_wb
#print axioms TopDown.Floor.ForgettingFloor.cov_condMeans
#print axioms TopDown.Floor.ForgettingFloor.cov_split
#print axioms TopDown.Floor.ForgettingFloor.long_lag_floor
#print axioms TopDown.Floor.ForgettingFloor.long_lag_even
#print axioms TopDown.Floor.ForgettingFloor.long_lag_odd
