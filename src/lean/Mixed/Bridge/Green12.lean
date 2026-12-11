import Mixed.Bridge.RestOnArmPairs

/-!
# A Green's function of the twelve-step net, down to one named inequality

**Records:** CRY-204
**Shows:**
- The lazy twelve-step probabilities `QL` (`TQ f = f/4 + 3/4 avg12 f`, `QL (n+1) = TQ (QL n)`), never negative, with the exact support (`QL_supp`: `QL n x != 0` gives `|x i| <= n` in every coordinate) and the parity (`QL_odd`: nought at every odd-sum point, as for the walk itself).
- **One return reaches everywhere (unconditional reduction).** `summable_step`: if `n -> QL n x` is summable then so is `n -> QL n (x + e)` for each twelve-step `e` (since `QL n (x + e) <= 16 * QL (n+1) x`); `summable_all`: if `n -> QL n 0` is summable then `n -> QL n x` is summable at every place `x` (odd-sum places.
- **The one inequality.** `ReturnBound`: there is a summable sequence `b` with `QL n x <= b n` for all `n` and `x` (the textbook form: `QL n x <= C (n+1)^(-3/2)`, `rate_to_bound`, using the old `D_summable`).
- **Poisson and uniqueness, without the twelve-step `P12` sums.** `G12L x = (3/4) * GQ x`; `G12L_poisson`: `G12L x - avg12 G12L x = delta_0 x` (from summability alone), and `steady12_eq_QG12L`: the steady twelve-step potential with matter at the one place `0` is `source12 * G12L`, given `ReturnBound`.
**Does not show:**
- The far form (`G12L x * |x|` tends to a constant) is not attempted. That `G12 = (3/4) sum_n QL n` equals the old `G12` (the sum of the `P12 n x`) is not shown, and is not needed: the old definition was a sum of terms that change sign.
**Rests on:** none (mathematics only)
-/

namespace Mixed.Bridge.Green12

open TopDown.Statics.Rule.Defs TopDown.Statics.Rule.PairBridgeFromWalkers TopDown.Statics.Rule.PairEvents TopDown.Statics.Rule.Schwarzschild Physics.SpaceTime Physics.E8 Physics.Tick Physics.Stack TopDown.Statics.Green.GreenFunction TopDown.Statics.Bodies.NewtonPotential
  Mixed.Bridge.RestOnArmPairs Finset Filter Topology

noncomputable section

/-- The lazy twelve-step operator: stay with share one quarter, take a twelve-step with share three
quarters (one arm added and one arm taken, the two drawn alike and independently). -/
def TQ (f : Z3 → ℝ) (x : Z3) : ℝ := f x / 4 + 3 / 4 * avg12 f x

/-- The `n`-tick probabilities of the lazy twelve-step walk from the origin. -/
def QL : ℕ → Z3 → ℝ
  | 0 => fun x => if x = 0 then 1 else 0
  | n + 1 => TQ (QL n)

theorem QL_succ (n : ℕ) (x : Z3) : QL (n + 1) x = QL n x / 4 + 3 / 4 * avg12 (QL n) x := rfl

lemma avg12_nonneg {f : Z3 → ℝ} (h : ∀ y, 0 ≤ f y) (x : Z3) : 0 ≤ avg12 f x := by
  unfold avg12
  exact div_nonneg (sum_nonneg fun e _ => h _) (by norm_num)

theorem QL_nonneg : ∀ (n : ℕ) (x : Z3), 0 ≤ QL n x
  | 0, x => by unfold QL; split_ifs <;> norm_num
  | n + 1, x => by
    rw [QL_succ]
    have h1 := QL_nonneg n x
    have h2 := avg12_nonneg (QL_nonneg n) x
    linarith

/-! ## Facts about the twelve steps -/

lemma step_bound {e : Z3} (he : e ∈ steps12) (i : Fin 3) : -1 ≤ e i ∧ e i ≤ 1 := by
  have h := (mem_steps12 e).1 he
  simp only [Physics.SpaceTime.ArmPairNet.Step12, ofZ3] at h
  fin_cases i <;> simp <;> omega

lemma step_even {e : Z3} (he : e ∈ steps12) : (e 0 + e 1 + e 2) % 2 = 0 := by
  have h := (mem_steps12 e).1 he
  simp only [Physics.SpaceTime.ArmPairNet.Step12, ofZ3] at h
  omega

lemma neg_mem_steps12 {e : Z3} (he : e ∈ steps12) : -e ∈ steps12 := by
  have h := (mem_steps12 e).1 he
  rw [mem_steps12]
  simp only [Physics.SpaceTime.ArmPairNet.Step12, ofZ3, Pi.neg_apply] at h ⊢
  omega

/-! ## Support and parity -/

/-- **Support.** After `n` ticks the walk is within `n` of the origin in every coordinate. -/
theorem QL_supp : ∀ (n : ℕ) (x : Z3), QL n x ≠ 0 → ∀ i, -(n : ℤ) ≤ x i ∧ x i ≤ n
  | 0, x, h, i => by
    have hx : x = 0 := by
      by_contra hx
      exact h (by simp [QL, hx])
    subst hx
    simp
  | n + 1, x, h, i => by
    by_contra hi
    apply h
    have h0 : QL n x = 0 := by
      by_contra h0
      have := QL_supp n x h0 i
      exact hi (by push_cast; omega)
    have h1 : ∀ e ∈ steps12, QL n (x + e) = 0 := by
      intro e he
      by_contra h1
      have := QL_supp n (x + e) h1 i
      have hb := step_bound he i
      simp only [Pi.add_apply] at this
      exact hi (by push_cast; omega)
    rw [QL_succ, h0]
    unfold avg12
    rw [sum_eq_zero h1]
    simp

/-- **Parity.** The walk is nought at every place whose coordinates add to an odd number. -/
theorem QL_odd : ∀ (n : ℕ) (x : Z3), (x 0 + x 1 + x 2) % 2 ≠ 0 → QL n x = 0
  | 0, x, h => by
    have : x ≠ 0 := fun hx => h (by simp [hx])
    simp [QL, this]
  | n + 1, x, h => by
    rw [QL_succ, QL_odd n x h]
    unfold avg12
    rw [sum_eq_zero (fun e he => QL_odd n (x + e) (by
      have := step_even he
      simp only [Pi.add_apply]
      omega))]
    simp

/-! ## One return reaches everywhere -/

/-- If the series at `x` converges, so does the one at `x + e` for a twelve-step `e`. -/
theorem summable_step {x e : Z3} (he : e ∈ steps12) (hx : Summable (fun n => QL n x)) :
    Summable (fun n => QL n (x + e)) := by
  have h2 : Summable (fun n => 16 * QL (n + 1) x) :=
    ((summable_nat_add_iff 1).2 hx).mul_left 16
  refine Summable.of_nonneg_of_le (fun n => QL_nonneg n _) (fun n => ?_) h2
  rw [QL_succ]
  unfold avg12
  have h3 : QL n (x + e) ≤ ∑ e' ∈ steps12, QL n (x + e') :=
    single_le_sum (f := fun e' => QL n (x + e')) (fun e' _ => QL_nonneg n _) he
  have h4 := QL_nonneg n x
  linarith

theorem summable_zsmul {e : Z3} (he : e ∈ steps12) (k : ℤ) {x : Z3}
    (hx : Summable (fun n => QL n x)) : Summable (fun n => QL n (x + k • e)) := by
  induction k using Int.induction_on with
  | zero => simpa using hx
  | succ i ih =>
    have := summable_step he ih
    have e1 : x + ((i : ℤ) + 1) • e = x + (i : ℤ) • e + e := by
      rw [add_smul, one_smul, add_assoc]
    rwa [e1]
  | pred i ih =>
    have := summable_step (neg_mem_steps12 he) ih
    have e1 : x + (-(i : ℤ) - 1) • e = x + (-(i : ℤ)) • e + -e := by
      rw [sub_smul, one_smul, sub_eq_add_neg, add_assoc]
    rwa [e1]

lemma mem_u : (![1, 1, 0] : Z3) ∈ steps12 := by
  rw [mem_steps12]; simp [Physics.SpaceTime.ArmPairNet.Step12, ofZ3]

lemma mem_v : (![1, -1, 0] : Z3) ∈ steps12 := by
  rw [mem_steps12]; simp [Physics.SpaceTime.ArmPairNet.Step12, ofZ3]

lemma mem_w : (![0, 1, 1] : Z3) ∈ steps12 := by
  rw [mem_steps12]; simp [Physics.SpaceTime.ArmPairNet.Step12, ofZ3]

/-- **(S) at every place from the return at the origin.** If `n -> QL n 0` is summable, so is
`n -> QL n x` at every place `x`. -/
theorem summable_all (h0 : Summable (fun n => QL n 0)) (x : Z3) :
    Summable (fun n => QL n x) := by
  by_cases hp : (x 0 + x 1 + x 2) % 2 = 0
  · have s1 := summable_zsmul mem_u ((x 0 + x 1 - x 2) / 2) h0
    have s2 := summable_zsmul mem_v ((x 0 - x 1 + x 2) / 2) s1
    have s3 := summable_zsmul mem_w (x 2) s2
    have hx : (0 : Z3) + ((x 0 + x 1 - x 2) / 2) • (![1, 1, 0] : Z3)
        + ((x 0 - x 1 + x 2) / 2) • (![1, -1, 0] : Z3) + x 2 • (![0, 1, 1] : Z3) = x := by
      ext i
      fin_cases i <;> simp <;> omega
    rwa [hx] at s3
  · have : (fun n => QL n x) = fun _ => 0 := funext (fun n => QL_odd n x hp)
    rw [this]
    exact summable_zero

/-! ## The one named inequality, and what follows -/

/-- **The one hypothesis left (textbook, not proved here).** The `n`-tick probabilities of the lazy
twelve-step walk are bounded, at every place, by a summable sequence (the local limit theorem gives
`C (n+1)^(-3/2)`). -/
def ReturnBound : Prop := ∃ b : ℕ → ℝ, Summable b ∧ ∀ (n : ℕ) (x : Z3), QL n x ≤ b n

/-- The textbook rate `C (n+1)^(-3/2)` (with the old `D n = (2/(n+1))^(3/2)`) is a `ReturnBound`. -/
theorem rate_to_bound {C : ℝ} (h : ∀ (n : ℕ) (x : Z3), QL n x ≤ C * D n) : ReturnBound :=
  ⟨fun n => C * D n, D_summable.mul_left C, h⟩

/-- Given a return bound, the series at the origin converges (the weakest form of the hypothesis). -/
theorem returns_summable (h : ReturnBound) : Summable (fun n => QL n 0) := by
  obtain ⟨b, hb, hle⟩ := h
  exact Summable.of_nonneg_of_le (fun n => QL_nonneg n 0) (fun n => hle n 0) hb

/-- **(S).** -/
theorem summable_of_bound (h : ReturnBound) (x : Z3) : Summable (fun n => QL n x) :=
  summable_all (returns_summable h) x

/-- The Green's function sum of the lazy walk. -/
def GQ (x : Z3) : ℝ := ∑' n, QL n x

lemma GQ_nonneg (x : Z3) : 0 ≤ GQ x := tsum_nonneg (fun n => QL_nonneg n x)

/-- **(Z).** Given a return bound, `GQ` tends to nought at infinity. -/
theorem GQ_tendsto_zero (h : ReturnBound) : Tendsto GQ cofinite (𝓝 0) := by
  obtain ⟨b, hb, hle⟩ := h
  have hS : ∀ x, Summable (fun n => QL n x) := summable_of_bound ⟨b, hb, hle⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hbn : ∀ n, 0 ≤ b n := fun n => (QL_nonneg n 0).trans (hle n 0)
  have htail : Tendsto (fun N => ∑' k, b (k + N)) atTop (𝓝 0) := tendsto_sum_nat_add b
  obtain ⟨N, hN⟩ := ((tendsto_order.1 htail).2 ε hε).exists
  rw [eventually_cofinite]
  refine Set.Finite.subset (s := ((Fintype.piFinset (fun _ : Fin 3 => Finset.Ioo (-(N : ℤ)) N) : Finset Z3) : Set Z3))
    (Finset.finite_toSet _) ?_
  intro x hx
  by_contra hxF
  apply hx
  have hxF' : ∃ i, (N : ℤ) ≤ |x i| := by
    by_contra hno
    push Not at hno
    apply hxF
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro i
    exact Finset.mem_Ioo.2 (abs_lt.1 (hno i))
  obtain ⟨i, hi⟩ := hxF'
  have hz : ∀ n ∈ range N, QL n x = 0 := by
    intro n hn
    by_contra hne
    have := QL_supp n x hne i
    have hn' := Finset.mem_range.1 hn
    have : |x i| ≤ n := abs_le.2 ⟨by omega, by omega⟩
    omega
  have hsplit := (hS x).sum_add_tsum_nat_add N
  rw [sum_eq_zero hz, zero_add] at hsplit
  have hGQ : GQ x = ∑' k, QL (k + N) x := hsplit.symm
  have hle2 : ∑' k, QL (k + N) x ≤ ∑' k, b (k + N) :=
    (((summable_nat_add_iff N).2 (hS x))).tsum_le_tsum (fun k => hle _ _)
      ((summable_nat_add_iff N).2 hb)
  rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (GQ_nonneg x), hGQ]
  linarith

/-! ## Poisson and uniqueness -/

/-- The twelve-step Green's function: three quarters of the sum of the lazy walk's probabilities. -/
def G12L (x : Z3) : ℝ := 3 / 4 * GQ x

lemma GQ_eq (hS : ∀ x, Summable (fun n => QL n x)) (x : Z3) :
    GQ x = (if x = 0 then 1 else 0) + (GQ x / 4 + 3 / 4 * avg12 GQ x) := by
  have hs1 : Summable (fun n => QL n x / 4) := (hS x).div_const 4
  have hs2 : Summable (fun n => avg12 (QL n) x) := by
    unfold avg12
    exact (summable_sum (fun e _ => hS (x + e))).div_const 12
  have e1 : ∑' n, avg12 (QL n) x = avg12 GQ x := by
    unfold avg12 GQ
    rw [tsum_div_const, Summable.tsum_finsetSum (fun e _ => hS (x + e))]
  have e2 : ∑' n, QL (n + 1) x = GQ x / 4 + 3 / 4 * avg12 GQ x := by
    simp only [QL_succ]
    rw [Summable.tsum_add hs1 (hs2.mul_left _), tsum_div_const, tsum_mul_left, e1]
    rfl
  have e3 : GQ x = QL 0 x + ∑' n, QL (n + 1) x := (hS x).tsum_eq_zero_add
  have e4 : QL 0 x = if x = 0 then 1 else 0 := by simp [QL]
  linarith

/-- **Poisson for the twelve-step walk, from summability alone.** -/
theorem G12L_poisson (hS : ∀ x, Summable (fun n => QL n x)) (x : Z3) :
    G12L x - avg12 G12L x = if x = 0 then 1 else 0 := by
  have h := GQ_eq hS x
  have : avg12 G12L x = 3 / 4 * avg12 GQ x := avg12_smul (3 / 4) GQ x
  unfold G12L at *
  rw [this]
  linarith

/-- **Uniqueness, given the one return bound.** A twelve-step steady potential with matter at the
one place `0` is `source12 * G12L`: no sum of the `P12 n x`, no (S), no (Z) as separate
hypotheses. This is `RestOnArmPairs.steady12_eq_QG12` with its two conditions replaced by
`ReturnBound`. -/
theorem steady12_eq_QG12L {k : Z3 → ℝ} {lam : ℝ} {τ η : Z3 → ℝ}
    (hs : Steady12 k lam τ η) (hlam : lam ≠ 0)
    (hk : ∀ x, x ≠ 0 → k x = 0) (hB : ReturnBound) :
    ∀ x, potential lam τ η x = source12 k lam τ * G12L x := by
  have hS := summable_of_bound hB
  have hG0 : Tendsto G12L cofinite (𝓝 0) := by
    have h := (GQ_tendsto_zero hB).const_mul (3 / 4)
    rw [mul_zero] at h
    exact h
  have hd := harmonic_tendsto_zero12
    (f := fun y => potential lam τ η y - source12 k lam τ * G12L y) (fun x => by
      rw [avg12_sub, avg12_smul]
      have hg := G12L_poisson hS x
      by_cases hx : x = 0
      · subst hx; rw [ite_eq_left rfl] at hg
        have : source12 k lam τ * G12L 0 - source12 k lam τ * avg12 G12L 0 = source12 k lam τ := by
          rw [← mul_sub, hg, mul_one]
        have h0 := steady12_source hs hlam
        linarith
      · rw [ite_eq_right hx] at hg
        have := steady12_harmonic hs (hk x hx)
        have : source12 k lam τ * G12L x - source12 k lam τ * avg12 G12L x = 0 := by
          rw [← mul_sub, hg, mul_zero]
        linarith)
    (by simpa using (steady12_potential_tendsto hs).sub (hG0.const_mul (source12 k lam τ)))
  intro x
  have := hd x
  linarith

end

end Mixed.Bridge.Green12
