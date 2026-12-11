import Mixed.Bridge.Green12

/-!
# `ReturnBound` proved: the twelve-step walk's return bound, from four fair arms

**Records:** CRY-204
**Shows:**
- **The four arms as places.** `arm`: the origin and the three sums of two axes. The twelve ordered differences of two different arms are exactly the twelve steps (`offD_image`, by injectivity and the card 12). `sum16`: sixteen ordered pairs of arms are four stays and the twelve steps.
- **The explicit law.** `Wf n k a c = bb n k * bb (n-k) a * bb k c`, three fair binomial shares (`bb m j = C(m,j)/2^m`): the arms are peeled in pairs (first the split into the pair of arms `{1,2}` and the pair `{3,4}`, then each pair into its two arms).
- **The collision formula** `QL_collision`: `QL n x = sum_z Uz n z * Uz n (z - x)`. Proved by induction on `n` from `QL_succ` and `Uz_succ` (a shift of the sum over places, finite supports, `sum16`).
- **Cauchy and Schwarz** `QL_le_QL_zero`: `QL n x <= QL n 0` at every place.
- **The return bound** `QL_le_D`: `QL n x <= D n = (2/(n+1))^(3/2)` at every place, with the old `D`.
**Does not show:**
- The sharp constant (the local limit theorem's `QL n 0 ~ c n^(-3/2)`) and the far form `G12L x * |x|` tends to a constant. That `Uz n` is the multinomial law written in counts is not stated (not needed: `Uz` is defined by its explicit pair-peeled form and proved to satisfy the arm recursion).
**Rests on:** none (mathematics only)
-/

namespace Mixed.Bridge.ReturnBound12

open TopDown.Statics.Rule.Defs TopDown.Statics.Rule.PairBridgeFromWalkers TopDown.Statics.Rule.PairEvents TopDown.Statics.Rule.Schwarzschild Physics.SpaceTime Physics.E8 Physics.Tick Physics.Stack TopDown.Statics.Green.GreenFunction TopDown.Statics.Bodies.NewtonPotential
  Mixed.Bridge.RestOnArmPairs Mixed.Bridge.Green12 Finset

noncomputable section

/-! ## Fair binomial shares on integers -/

/-- The fair binomial share `C(m, j) / 2^m`, nought outside `0 ≤ j ≤ m`. -/
def bb (m j : ℤ) : ℝ :=
  if 0 ≤ m ∧ 0 ≤ j then ((m.toNat).choose j.toNat : ℝ) / 2 ^ m.toNat else 0

lemma bb_nat (m j : ℕ) : bb m j = (m.choose j : ℝ) / 2 ^ m := by
  unfold bb; simp

lemma bb_nonneg (m j : ℤ) : 0 ≤ bb m j := by
  unfold bb; split_ifs <;> positivity

lemma bb_neg_left {m : ℤ} (h : m < 0) (j : ℤ) : bb m j = 0 := by
  unfold bb; rw [ite_eq_right_iff]; intro hh; omega

lemma bb_neg_right {j : ℤ} (h : j < 0) (m : ℤ) : bb m j = 0 := by
  unfold bb; rw [ite_eq_right_iff]; intro hh; omega

lemma bb_ne {m j : ℤ} (h : bb m j ≠ 0) : 0 ≤ m ∧ 0 ≤ j ∧ j ≤ m := by
  unfold bb at h
  split_ifs at h with hc
  · refine ⟨hc.1, hc.2, ?_⟩
    by_contra hlt
    push Not at hlt
    apply h
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp
  · exact absurd rfl h

lemma bb_pascal {m : ℤ} (hm : 0 ≤ m) (j : ℤ) :
    bb (m + 1) j = (bb m j + bb m (j - 1)) / 2 := by
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hm
  have e : ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) := by push_cast; ring
  by_cases hj : j < 0
  · rw [bb_neg_right hj, bb_neg_right hj, bb_neg_right (by omega)]; simp
  · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.1 hj)
    rw [e]
    cases j with
    | zero =>
      rw [bb_neg_right (by omega : ((0 : ℕ) : ℤ) - 1 < 0), bb_nat, bb_nat]
      simp [pow_succ]
      ring
    | succ i =>
      have e2 : (((i + 1 : ℕ) : ℤ) - 1) = (i : ℤ) := by push_cast; ring
      rw [e2, bb_nat, bb_nat, bb_nat, Nat.choose_succ_succ, pow_succ]
      push_cast
      ring

/-! ## The explicit law -/

/-- The law of the lazy arm sum in the pair-peeled coordinates: `k` throws on the second pair
(a fair binomial of `n`), `a` of the first pair on the second arm, `c` of the second pair on the
fourth arm. -/
def Wf (n : ℕ) (k a c : ℤ) : ℝ := bb n k * bb (n - k) a * bb k c

lemma Wf_nonneg (n : ℕ) (k a c : ℤ) : 0 ≤ Wf n k a c :=
  mul_nonneg (mul_nonneg (bb_nonneg _ _) (bb_nonneg _ _)) (bb_nonneg _ _)

lemma S12 (n : ℕ) (k a c : ℤ) :
    Wf n k a c + Wf n k (a - 1) c = 2 * (bb n k * bb k c * bb (n + 1 - k) a) := by
  unfold Wf
  by_cases h : bb n k = 0
  · simp [h]
  · obtain ⟨h0, h1, h2⟩ := bb_ne h
    have := bb_pascal (m := (n : ℤ) - k) (by omega) a
    rw [show (n : ℤ) - k + 1 = n + 1 - k by ring] at this
    rw [this]; ring

lemma S34 (n : ℕ) (k a c : ℤ) :
    Wf n (k - 1) a c + Wf n (k - 1) a (c - 1)
      = 2 * (bb n (k - 1) * bb (n + 1 - k) a * bb k c) := by
  unfold Wf
  by_cases h : bb n (k - 1) = 0
  · simp [h]
  · obtain ⟨h0, h1, h2⟩ := bb_ne h
    have := bb_pascal (m := k - 1) (by omega) c
    rw [show k - 1 + 1 = k by ring] at this
    rw [this, show (n : ℤ) - (k - 1) = n + 1 - k by ring]; ring

lemma Wf_succ (n : ℕ) (k a c : ℤ) :
    Wf (n + 1) k a c
      = (Wf n k a c + Wf n k (a - 1) c + Wf n (k - 1) a c + Wf n (k - 1) a (c - 1)) / 4 := by
  have h1 := S12 n k a c
  have h2 := S34 n k a c
  have h3 := bb_pascal (m := (n : ℤ)) (by omega) k
  have e : Wf (n + 1) k a c = bb ((n : ℤ) + 1) k * bb (n + 1 - k) a * bb k c := by
    unfold Wf; push_cast; ring_nf
  rw [e, h3]
  linarith [h1, h2]

/-! ## The explicit law as a function on places -/

/-- The four arms as places: the first at the origin, the others two of the three axes. Their
twelve ordered differences are the twelve steps. -/
def arm : Fin 4 → Z3 := ![0, ![1, 1, 0], ![1, 0, 1], ![0, 1, 1]]

/-- The law of the sum of `n` independent uniform arms, as a function of the place reached. -/
def Uz (n : ℕ) (z : Z3) : ℝ :=
  if 2 ∣ (z 0 + z 1 - z 2) then Wf n (z 2) ((z 0 + z 1 - z 2) / 2) ((z 2 - z 0 + z 1) / 2) else 0

lemma Uz_nonneg (n : ℕ) (z : Z3) : 0 ≤ Uz n z := by
  unfold Uz; split_ifs
  · exact Wf_nonneg _ _ _ _
  · exact le_refl _

lemma Uz_succ (n : ℕ) (z : Z3) : Uz (n + 1) z = (∑ i : Fin 4, Uz n (z - arm i)) / 4 := by
  have c0 : arm 0 = 0 := by funext i; fin_cases i <;> simp [arm]
  have c10 : (z - arm 1) 0 = z 0 - 1 := by simp [arm]
  have c11 : (z - arm 1) 1 = z 1 - 1 := by simp [arm]
  have c12 : (z - arm 1) 2 = z 2 := by simp [arm]
  have c20 : (z - arm 2) 0 = z 0 - 1 := by simp [arm]
  have c21 : (z - arm 2) 1 = z 1 := by simp [arm]
  have c22 : (z - arm 2) 2 = z 2 - 1 := by simp [arm]
  have c30 : (z - arm 3) 0 = z 0 := by simp [arm]
  have c31 : (z - arm 3) 1 = z 1 - 1 := by simp [arm]
  have c32 : (z - arm 3) 2 = z 2 - 1 := by simp [arm]
  rw [Fin.sum_univ_four, c0, sub_zero]
  simp only [Uz, c10, c11, c12, c20, c21, c22, c30, c31, c32]
  by_cases hp : 2 ∣ (z 0 + z 1 - z 2)
  · have p1 : 2 ∣ (z 0 - 1 + (z 1 - 1) - z 2) := by omega
    have p2 : 2 ∣ (z 0 - 1 + z 1 - (z 2 - 1)) := by omega
    have p3 : 2 ∣ (z 0 + (z 1 - 1) - (z 2 - 1)) := by omega
    simp only [hp, p1, p2, p3, ↓reduceIte]
    rw [Wf_succ]
    have e1 : (z 0 - 1 + (z 1 - 1) - z 2) / 2 = (z 0 + z 1 - z 2) / 2 - 1 := by omega
    have e2 : (z 2 - (z 0 - 1) + (z 1 - 1)) / 2 = (z 2 - z 0 + z 1) / 2 := by omega
    have e3 : (z 0 - 1 + z 1 - (z 2 - 1)) / 2 = (z 0 + z 1 - z 2) / 2 := by omega
    have e4 : (z 2 - 1 - (z 0 - 1) + z 1) / 2 = (z 2 - z 0 + z 1) / 2 := by omega
    have e5 : (z 0 + (z 1 - 1) - (z 2 - 1)) / 2 = (z 0 + z 1 - z 2) / 2 := by omega
    have e6 : (z 2 - 1 - z 0 + (z 1 - 1)) / 2 = (z 2 - z 0 + z 1) / 2 - 1 := by omega
    rw [e1, e2, e3, e4, e5, e6]
  · have p1 : ¬ 2 ∣ (z 0 - 1 + (z 1 - 1) - z 2) := by omega
    have p2 : ¬ 2 ∣ (z 0 - 1 + z 1 - (z 2 - 1)) := by omega
    have p3 : ¬ 2 ∣ (z 0 + (z 1 - 1) - (z 2 - 1)) := by omega
    simp only [hp, p1, p2, p3, ↓reduceIte]
    norm_num

lemma Wf_zero_ne {k a c : ℤ} (h : Wf 0 k a c ≠ 0) : k = 0 ∧ a = 0 ∧ c = 0 := by
  unfold Wf at h
  obtain ⟨h12, h3⟩ := mul_ne_zero_iff.1 h
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 h12
  have := bb_ne h1
  have := bb_ne h2
  have := bb_ne h3
  push_cast at *
  omega

lemma Uz_zero (z : Z3) : Uz 0 z = if z = 0 then 1 else 0 := by
  by_cases hz : z = 0
  · subst hz
    simp [Uz, Wf, bb]
  · simp only [hz, ↓reduceIte]
    by_contra hne
    unfold Uz at hne
    split_ifs at hne with hp
    · obtain ⟨h1, h2, h3⟩ := Wf_zero_ne hne
      apply hz
      funext i
      fin_cases i <;> simp <;> omega
    · exact hne rfl

/-- The parametrisation of the places the law lives on. -/
def phi (k a c : ℤ) : Z3 := ![a + k - c, a + c, k]

lemma phi_injective {k a c k' a' c' : ℤ} (h : phi k a c = phi k' a' c') :
    k = k' ∧ a = a' ∧ c = c' := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp [phi] at h0 h1 h2
  omega

lemma Uz_phi (n : ℕ) (k a c : ℤ) : Uz n (phi k a c) = Wf n k a c := by
  unfold Uz
  simp only [phi, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  rw [ite_eq_left_iff.2 (fun h => absurd (by omega) h)]
  congr 2 <;> omega

lemma Uz_ne {n : ℕ} {z : Z3} (h : Uz n z ≠ 0) :
    ∃ k a c : ℤ, z = phi k a c ∧ 0 ≤ k ∧ k ≤ n ∧ 0 ≤ a ∧ a ≤ n - k ∧ 0 ≤ c ∧ c ≤ k := by
  unfold Uz at h
  split_ifs at h with hp
  · refine ⟨z 2, (z 0 + z 1 - z 2) / 2, (z 2 - z 0 + z 1) / 2, ?_, ?_⟩
    · funext i; fin_cases i <;> simp [phi] <;> omega
    · unfold Wf at h
      obtain ⟨h12, h3⟩ := mul_ne_zero_iff.1 h
      obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 h12
      have := bb_ne h1
      have := bb_ne h2
      have := bb_ne h3
      omega
  · exact absurd rfl h

/-! ## Finite supports and correlations -/

/-- A function on places with finitely many places where it is not nought. -/
def FS (f : Z3 → ℝ) : Prop := (Function.support f).Finite

lemma FS_shift {f : Z3 → ℝ} (hf : FS f) (a : Z3) : FS (fun z => f (z - a)) := by
  unfold FS at *
  have e : Function.support (fun z => f (z - a)) = (fun z => z - a) ⁻¹' Function.support f := by
    ext z; simp
  rw [e]
  exact Set.Finite.preimage (Function.Injective.injOn sub_left_injective) hf

lemma FS_Uz (n : ℕ) : FS (Uz n) := by
  unfold FS
  refine Set.Finite.subset (Finset.finite_toSet
    ((range (n + 1) ×ˢ range (n + 1) ×ˢ range (n + 1)).image
      (fun p : ℕ × ℕ × ℕ => phi p.1 p.2.1 p.2.2))) ?_
  intro z hz
  obtain ⟨k, a, c, rfl, h0, h1, h2, h3, h4, h5⟩ := Uz_ne (Function.mem_support.1 hz)
  lift k to ℕ using h0
  lift a to ℕ using h2
  lift c to ℕ using h4
  rw [Finset.mem_coe, mem_image]
  exact ⟨(k, a, c), by simp only [mem_product, mem_range]; omega, rfl⟩

lemma summable_of_FS {f : Z3 → ℝ} (hf : (Function.support f).Finite) : Summable f :=
  summable_of_ne_finset_zero (s := hf.toFinset) (fun b hb => by simpa using hb)

lemma summable_FS {f : Z3 → ℝ} (hf : FS f) (g : Z3 → ℝ) : Summable (fun z => f z * g z) :=
  summable_of_FS (Set.Finite.subset hf (Function.support_mul_subset_left _ _))

lemma summable_sq {f : Z3 → ℝ} (hf : FS f) : Summable (fun z => f z ^ 2) :=
  summable_of_FS (Set.Finite.subset hf (fun z hz => by
    simp only [Function.mem_support] at hz ⊢
    exact fun h => hz (by simp [h])))

/-- The correlation of two functions at a shift. -/
def Cor (f g : Z3 → ℝ) (x : Z3) : ℝ := ∑' z, f z * g (z - x)

lemma Cor_shift (f g : Z3 → ℝ) (a b x : Z3) :
    Cor (fun z => f (z - a)) (fun z => g (z - b)) x = Cor f g (x + (b - a)) := by
  unfold Cor
  rw [← (Equiv.addRight a).tsum_eq]
  refine tsum_congr (fun z => ?_)
  simp only [Equiv.coe_addRight, add_sub_cancel_right]
  have e : z + a - x - b = z - (x + (b - a)) := by abel
  rw [e]

/-! ## The twelve steps as differences of two arms -/

def offD : Finset (Fin 4 × Fin 4) := univ.filter (fun p => p.1 ≠ p.2)

def Dd (p : Fin 4 × Fin 4) : Z3 := arm p.2 - arm p.1

lemma Dd_mem : ∀ p ∈ offD, Dd p ∈ steps12 := by
  intro p hp
  have hp' : p.1 ≠ p.2 := (mem_filter.1 hp).2
  rw [mem_steps12]
  obtain ⟨i, j⟩ := p
  fin_cases i <;> fin_cases j <;>
    simp_all [Dd, arm, Physics.SpaceTime.ArmPairNet.Step12, ofZ3]

lemma Dd_inj : Set.InjOn Dd (offD : Set (Fin 4 × Fin 4)) := by
  intro p hp q hq h
  obtain ⟨i, j⟩ := p
  obtain ⟨i', j'⟩ := q
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp only [offD, coe_filter, mem_univ, true_and] at hp hq
  fin_cases i <;> fin_cases j <;> fin_cases i' <;> fin_cases j' <;>
    simp_all [Dd, arm]

lemma offD_card : offD.card = 12 := by decide

lemma offD_image : offD.image Dd = steps12 := by
  apply Finset.eq_of_subset_of_card_le
  · intro e he
    obtain ⟨p, hp, rfl⟩ := mem_image.1 he
    exact Dd_mem p hp
  · rw [card_steps12, card_image_of_injOn Dd_inj, offD_card]

/-- Sixteen ordered pairs of arms: four make no move, twelve make a step. -/
lemma sum16 (g : Z3 → ℝ) :
    ∑ i : Fin 4, ∑ j : Fin 4, g (arm j - arm i) = 4 * g 0 + ∑ e ∈ steps12, g e := by
  rw [← Fintype.sum_prod_type' (f := fun i j => g (arm j - arm i)),
    ← Finset.sum_filter_add_sum_filter_not univ (fun p : Fin 4 × Fin 4 => p.1 = p.2)]
  have h1 : ∑ p ∈ univ.filter (fun p : Fin 4 × Fin 4 => p.1 = p.2), g (arm p.2 - arm p.1)
      = 4 * g 0 := by
    have : ∀ p ∈ univ.filter (fun p : Fin 4 × Fin 4 => p.1 = p.2),
        g (arm p.2 - arm p.1) = g 0 := by
      intro p hp
      have := (mem_filter.1 hp).2
      rw [this, sub_self]
    rw [sum_congr rfl this, sum_const]
    have hc : (univ.filter (fun p : Fin 4 × Fin 4 => p.1 = p.2)).card = 4 := by decide
    rw [hc]; simp
  have h2 : ∑ p ∈ univ.filter (fun p : Fin 4 × Fin 4 => ¬ p.1 = p.2), g (arm p.2 - arm p.1)
      = ∑ e ∈ steps12, g e := by
    rw [← offD_image, Finset.sum_image Dd_inj]
    rfl
  rw [h1, h2]

/-! ## The collision formula -/

theorem QL_collision : ∀ (n : ℕ) (x : Z3), QL n x = ∑' z, Uz n z * Uz n (z - x)
  | 0, x => by
    have e : ∀ z : Z3, Uz 0 z * Uz 0 (z - x) = if z = 0 then (if x = 0 then 1 else 0) else 0 := by
      intro z
      rw [Uz_zero, Uz_zero]
      by_cases hz : z = 0
      · subst hz; simp
      · simp [hz]
    rw [tsum_congr e, tsum_ite_eq]
    simp [QL]
  | n + 1, x => by
    have ih := QL_collision n
    have hS : ∀ i j : Fin 4,
        Summable (fun z => Uz n (z - arm i) * Uz n (z - x - arm j)) := fun i j =>
      summable_FS (FS_shift (FS_Uz n) (arm i)) _
    have step : ∀ z, Uz (n + 1) z * Uz (n + 1) (z - x)
        = ∑ i : Fin 4, ∑ j : Fin 4, (1 / 16 : ℝ) * (Uz n (z - arm i) * Uz n (z - x - arm j)) := by
      intro z
      rw [Uz_succ, Uz_succ, div_mul_div_comm, Finset.sum_mul_sum, div_eq_mul_inv, mul_comm,
        Finset.mul_sum]
      refine sum_congr rfl (fun i _ => ?_)
      rw [Finset.mul_sum]
      refine sum_congr rfl (fun j _ => ?_)
      ring
    have hc : ∀ i j : Fin 4,
        ∑' z, Uz n (z - arm i) * Uz n (z - x - arm j) = QL n (x + (arm j - arm i)) := by
      intro i j
      rw [ih (x + (arm j - arm i))]
      exact Cor_shift (Uz n) (Uz n) (arm i) (arm j) x
    rw [tsum_congr step, Summable.tsum_finsetSum
      (fun i _ => summable_sum (fun j _ => (hS i j).mul_left _))]
    have e2 : ∀ i : Fin 4, ∑' z, ∑ j : Fin 4,
        (1 / 16 : ℝ) * (Uz n (z - arm i) * Uz n (z - x - arm j))
        = ∑ j : Fin 4, (1 / 16 : ℝ) * QL n (x + (arm j - arm i)) := by
      intro i
      rw [Summable.tsum_finsetSum (fun j _ => (hS i j).mul_left _)]
      refine sum_congr rfl (fun j _ => ?_)
      rw [tsum_mul_left, hc]
    rw [sum_congr rfl (fun i _ => e2 i)]
    have e3 := sum16 (fun e => QL n (x + e))
    simp only [add_zero] at e3
    have e4 : ∑ i : Fin 4, ∑ j : Fin 4, (1 / 16 : ℝ) * QL n (x + (arm j - arm i))
        = (1 / 16) * (4 * QL n x + ∑ e ∈ steps12, QL n (x + e)) := by
      rw [← e3, Finset.mul_sum]
      refine sum_congr rfl (fun i _ => ?_)
      rw [Finset.mul_sum]
    rw [e4, QL_succ]
    unfold avg12
    ring

/-- **Cauchy and Schwarz.** The walk is never bigger anywhere than at the origin. -/
theorem QL_le_QL_zero (n : ℕ) (x : Z3) : QL n x ≤ QL n 0 := by
  rw [QL_collision n x, QL_collision n 0]
  have hA : Summable (fun z => Uz n z ^ 2) := summable_sq (FS_Uz n)
  have hB : Summable (fun z => Uz n (z - x) ^ 2) := summable_sq (FS_shift (FS_Uz n) x)
  have hAB : Summable (fun z => Uz n z * Uz n (z - x)) := summable_FS (FS_Uz n) _
  have e0 : ∑' z, Uz n z * Uz n (z - 0) = ∑' z, Uz n z ^ 2 := by
    refine tsum_congr (fun z => ?_)
    rw [sub_zero]; ring
  rw [e0]
  have eB : ∑' z, Uz n (z - x) ^ 2 = ∑' z, Uz n z ^ 2 :=
    (Equiv.subRight x).tsum_eq (fun z => Uz n z ^ 2)
  calc ∑' z, Uz n z * Uz n (z - x)
      ≤ ∑' z, (1 / 2 : ℝ) * (Uz n z ^ 2 + Uz n (z - x) ^ 2) :=
        Summable.tsum_le_tsum (fun z => by nlinarith [sq_nonneg (Uz n z - Uz n (z - x))]) hAB
          ((hA.add hB).mul_left _)
    _ = ∑' z, Uz n z ^ 2 := by
        rw [tsum_mul_left, Summable.tsum_add hA hB, eB]; ring

/-! ## The collision probability, as a finite sum -/

lemma Uz_sq_sum (n : ℕ) :
    ∑' z, Uz n z ^ 2 = ∑ k ∈ range (n + 1), ∑ a ∈ range (n + 1), ∑ c ∈ range (n + 1),
      Wf n k a c ^ 2 := by
  have hinj : Function.Injective (fun p : ℕ × ℕ × ℕ => phi p.1 p.2.1 p.2.2) := by
    intro p q h
    obtain ⟨h1, h2, h3⟩ := phi_injective h
    obtain ⟨p1, p2, p3⟩ := p
    obtain ⟨q1, q2, q3⟩ := q
    simp only [Nat.cast_inj] at h1 h2 h3
    simp [h1, h2, h3]
  rw [tsum_eq_sum (s := (range (n + 1) ×ˢ range (n + 1) ×ˢ range (n + 1)).image
    (fun p : ℕ × ℕ × ℕ => phi p.1 p.2.1 p.2.2))]
  · rw [Finset.sum_image (fun p _ q _ h => hinj h)]
    simp only [Uz_phi, Finset.sum_product]
  · intro z hz
    by_contra hne
    have hne' : Uz n z ≠ 0 := fun h => hne (by simp [h])
    obtain ⟨k, a, c, rfl, h0, h1, h2, h3, h4, h5⟩ := Uz_ne hne'
    lift k to ℕ using h0
    lift a to ℕ using h2
    lift c to ℕ using h4
    exact hz (mem_image.2 ⟨(k, a, c), by simp only [mem_product, mem_range]; omega, rfl⟩)

/-- The peak share `C(2m, m) / 4^m`. -/
def cb (m : ℕ) : ℝ := (m.centralBinom : ℝ) / 4 ^ m

lemma cb_nonneg (m : ℕ) : 0 ≤ cb m := by unfold cb; positivity

lemma sum_bb_sq (m N : ℕ) (hm : m ≤ N) : ∑ a ∈ range (N + 1), bb m a ^ 2 = cb m := by
  have h1 : ∑ a ∈ range (N + 1), bb m a ^ 2 = ∑ a ∈ range (m + 1), bb m a ^ 2 := by
    symm
    apply Finset.sum_subset (range_subset_range.2 (by omega))
    intro a _ ha
    simp only [mem_range] at ha
    rw [bb_nat, Nat.choose_eq_zero_of_lt (by omega)]
    simp
  rw [h1]
  have h2 : ∀ a : ℕ, bb m a ^ 2 = ((m.choose a : ℝ)) ^ 2 / 4 ^ m := by
    intro a
    rw [bb_nat, div_pow, ← pow_mul, mul_comm, pow_mul]
    norm_num
  simp only [h2]
  rw [← Finset.sum_div]
  unfold cb
  congr 1
  have := Nat.sum_range_choose_sq m
  rw [Nat.centralBinom_eq_two_mul_choose]
  exact_mod_cast this

lemma sum_Wf_sq (n k : ℕ) (hk : k ≤ n) :
    ∑ a ∈ range (n + 1), ∑ c ∈ range (n + 1), Wf n k a c ^ 2
      = bb n k ^ 2 * cb (n - k) * cb k := by
  have e : ((n : ℤ) - (k : ℤ)) = ((n - k : ℕ) : ℤ) := (Nat.cast_sub hk).symm
  have h1 : ∑ a ∈ range (n + 1), ∑ c ∈ range (n + 1), Wf n k a c ^ 2
      = (∑ a ∈ range (n + 1), bb n k ^ 2 * bb (((n - k : ℕ) : ℤ)) a ^ 2)
        * ∑ c ∈ range (n + 1), bb k c ^ 2 := by
    rw [Finset.sum_mul_sum]
    refine sum_congr rfl (fun a _ => sum_congr rfl (fun c _ => ?_))
    unfold Wf
    rw [e]
    ring
  rw [h1, ← Finset.mul_sum, sum_bb_sq (n - k) n (by omega), sum_bb_sq k n hk]

lemma bb_symm {n k : ℕ} (hk : k ≤ n) : bb n ((n - k : ℕ) : ℤ) = bb n k := by
  rw [bb_nat, bb_nat, Nat.choose_symm hk]

lemma bb_le_B {n k : ℕ} (hk : k ≤ n) : bb n k ≤ B n := by
  have h := q_le n (2 * k - n)
  unfold q at h
  rw [Finset.sum_eq_single k] at h
  · simp only [↓reduceIte] at h
    rwa [bb_nat]
  · intro j hj hjk
    rw [ite_eq_right_iff]
    intro hh
    exact absurd (by omega) hjk
  · intro hk'
    exact absurd (mem_range.2 (by omega)) hk'

/-- `sum_k C(n,k)/(2^n (k+1)) <= 2/(n+1)`. -/
lemma sum_bb_div (n : ℕ) :
    ∑ k ∈ range (n + 1), bb n k / ((k : ℝ) + 1) ≤ 2 / ((n : ℝ) + 1) := by
  have key : ∀ k ∈ range (n + 1), bb n k / ((k : ℝ) + 1)
      = (((n + 1).choose (k + 1) : ℕ) : ℝ) / (((n : ℝ) + 1) * 2 ^ n) := by
    intro k _
    have h := Nat.add_one_mul_choose_eq n k
    have h' : ((n : ℝ) + 1) * (n.choose k) = ((n + 1).choose (k + 1)) * ((k : ℝ) + 1) := by
      exact_mod_cast h
    rw [bb_nat]
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [div_div, div_eq_div_iff (by positivity) (by positivity)]
    linear_combination (2 ^ n : ℝ) * h'
  rw [sum_congr rfl key, ← Finset.sum_div]
  have hsum : ∑ k ∈ range (n + 1), (((n + 1).choose (k + 1) : ℕ) : ℝ) ≤ 2 ^ (n + 1) := by
    have h := Nat.sum_range_choose (n + 1)
    rw [Finset.sum_range_succ'] at h
    have h2 : ∑ k ∈ range (n + 1), (n + 1).choose (k + 1) ≤ 2 ^ (n + 1) := by omega
    exact_mod_cast h2
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  calc (∑ k ∈ range (n + 1), (((n + 1).choose (k + 1) : ℕ) : ℝ)) / (((n : ℝ) + 1) * 2 ^ n)
      ≤ 2 ^ (n + 1) / (((n : ℝ) + 1) * 2 ^ n) :=
        div_le_div_of_nonneg_right hsum (by positivity)
    _ = 2 / ((n : ℝ) + 1) := by
        rw [pow_succ]; field_simp

lemma main_sum (n : ℕ) :
    ∑ k ∈ range (n + 1), bb n k ^ 2 * cb (n - k) * cb k ≤ B n * (2 / ((n : ℝ) + 1)) := by
  -- step 1: two-sided product by the mean of squares
  have s1 : ∑ k ∈ range (n + 1), bb n k ^ 2 * cb (n - k) * cb k
      ≤ ∑ k ∈ range (n + 1), (1 / 2 : ℝ) *
        (bb n k ^ 2 * cb k ^ 2 + bb n ((n - k : ℕ) : ℤ) ^ 2 * cb (n - k) ^ 2) := by
    refine sum_le_sum (fun k hk => ?_)
    have hk' : k ≤ n := by simpa [Nat.lt_succ_iff] using hk
    rw [bb_symm hk']
    have := sq_nonneg (bb n k)
    nlinarith [mul_nonneg this (sq_nonneg (cb (n - k) - cb k))]
  -- step 2: the reflected half equals the other half
  have s2 : ∑ k ∈ range (n + 1), bb n ((n - k : ℕ) : ℤ) ^ 2 * cb (n - k) ^ 2
      = ∑ k ∈ range (n + 1), bb n k ^ 2 * cb k ^ 2 := by
    have := Finset.sum_range_reflect (fun k : ℕ => bb n k ^ 2 * cb k ^ 2) (n + 1)
    rw [← this]
    refine sum_congr rfl (fun k _ => ?_)
    simp only [Nat.add_sub_cancel]
  have s3 : ∑ k ∈ range (n + 1), (1 / 2 : ℝ) *
        (bb n k ^ 2 * cb k ^ 2 + bb n ((n - k : ℕ) : ℤ) ^ 2 * cb (n - k) ^ 2)
      = ∑ k ∈ range (n + 1), bb n k ^ 2 * cb k ^ 2 := by
    rw [← Finset.mul_sum, sum_add_distrib, s2]; ring
  -- step 3: the peak share is at most one over k plus one
  have s4 : ∑ k ∈ range (n + 1), bb n k ^ 2 * cb k ^ 2
      ≤ ∑ k ∈ range (n + 1), B n * (bb n k / ((k : ℝ) + 1)) := by
    refine sum_le_sum (fun k hk => ?_)
    have hk' : k ≤ n := by simpa [Nat.lt_succ_iff] using hk
    have hc : cb k ^ 2 ≤ 1 / ((k : ℝ) + 1) := by
      have h := cb_sq_le k
      have h1 : 1 / (2 * (k : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) := by
        apply one_div_le_one_div_of_le (by positivity); linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      exact le_trans h h1
    have hb := bb_le_B hk'
    have hb0 := bb_nonneg n k
    calc bb n k ^ 2 * cb k ^ 2 ≤ bb n k ^ 2 * (1 / ((k : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hc (sq_nonneg _)
      _ = bb n k * bb n k / ((k : ℝ) + 1) := by ring
      _ ≤ B n * bb n k / ((k : ℝ) + 1) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_right hb hb0
      _ = B n * (bb n k / ((k : ℝ) + 1)) := by ring
  rw [← Finset.mul_sum] at s4
  have s5 := sum_bb_div n
  have hB := B_nonneg n
  calc ∑ k ∈ range (n + 1), bb n k ^ 2 * cb (n - k) * cb k
      ≤ _ := s1
    _ = _ := s3
    _ ≤ _ := s4
    _ ≤ B n * (2 / ((n : ℝ) + 1)) := mul_le_mul_of_nonneg_left s5 hB

lemma B_mul_le_D (n : ℕ) : B n * (2 / ((n : ℝ) + 1)) ≤ D n := by
  have hy : (0 : ℝ) < 2 / ((n : ℝ) + 1) := by positivity
  have hB : B n ≤ (2 / ((n : ℝ) + 1)) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact (Real.le_sqrt (B_nonneg n) hy.le).mpr (B_sq_le n)
  have e : D n = (2 / ((n : ℝ) + 1)) * (2 / ((n : ℝ) + 1)) ^ (1 / 2 : ℝ) := by
    unfold D
    conv_lhs => rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num]
    rw [Real.rpow_add hy, Real.rpow_one]
  rw [e, mul_comm (2 / ((n : ℝ) + 1))]
  exact mul_le_mul_of_nonneg_right hB hy.le

/-- **The collision probability of four alike arms is under `D n`**: `sum_z U_n(z)^2 <= D n`. -/
theorem collision_le_D (n : ℕ) : ∑' z, Uz n z ^ 2 ≤ D n := by
  rw [Uz_sq_sum, sum_congr rfl (fun k hk => sum_Wf_sq n k (by simpa [Nat.lt_succ_iff] using hk))]
  exact (main_sum n).trans (B_mul_le_D n)

/-- **The walk's `n`-tick probabilities, at every place, are at most `D n = (2/(n+1))^(3/2)`.** -/
theorem QL_le_D (n : ℕ) (x : Z3) : QL n x ≤ D n := by
  refine (QL_le_QL_zero n x).trans ?_
  rw [QL_collision n 0]
  have e0 : ∑' z, Uz n z * Uz n (z - 0) = ∑' z, Uz n z ^ 2 := by
    refine tsum_congr (fun z => ?_)
    rw [sub_zero]; ring
  rw [e0]
  exact collision_le_D n

/-- **`ReturnBound`, proved.** -/
theorem returnBound : ReturnBound :=
  rate_to_bound (C := 1) (fun n x => by rw [one_mul]; exact QL_le_D n x)

/-- **Uniqueness of the twelve-step steady potential with no hypothesis left on the walk**: the
`Green12` theorem with `ReturnBound` supplied by `returnBound`. -/
theorem steady12_eq_QG12L_proved {k : Z3 → ℝ} {lam : ℝ} {τ η : Z3 → ℝ}
    (hs : Steady12 k lam τ η) (hlam : lam ≠ 0)
    (hk : ∀ x, x ≠ 0 → k x = 0) :
    ∀ x, potential lam τ η x = source12 k lam τ * G12L x :=
  steady12_eq_QG12L hs hlam hk returnBound

end

end Mixed.Bridge.ReturnBound12
