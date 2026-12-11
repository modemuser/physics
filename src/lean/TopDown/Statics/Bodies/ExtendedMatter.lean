import TopDown.Statics.Bodies.NewtonPotential

/-!
# Extended matter (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** STA-044, STA-045, STA-048, STA-051
**Shows:**
- Formalises top-down statements including one3_mem, not_finite_of_slide, le_avg, avg_pos, avg_mono, avg_neg.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Statics.Bodies.ExtendedMatter

open TopDown.Statics.Rule.Schwarzschild TopDown.Statics.Rule.PairEvents TopDown.Statics.Rule.Defs TopDown.Statics.Rule.PairBridgeFromWalkers TopDown.Statics.Green.GreenFunction TopDown.Statics.Bodies.NewtonPotential Finset Filter Topology

noncomputable section

/-! ### Lattice tools -/

/-- The diagonal hop `(1,1,1)`. -/
def one3 : Z3 := fun _ => 1

lemma one3_mem : one3 ∈ steps := one_mem_steps

/-- **Slide.** A property that passes from `y` to `y + (1,1,1)` holds on an infinite set. -/
lemma not_finite_of_slide {P : Z3 → Prop} {x0 : Z3} (hx : P x0) (h : ∀ y, P y → P (y + one3)) :
    ¬ {y | P y}.Finite := by
  intro hfin
  have hline : ∀ n : ℕ, P (x0 + n • one3) := by
    intro n
    induction n with
    | zero => simpa using hx
    | succ n ih => rw [succ_nsmul, ← add_assoc]; exact h _ ih
  have hinj : Function.Injective (fun n : ℕ => x0 + n • one3) := by
    intro a b hab
    have := congrFun hab 0
    simp [one3] at this
    exact_mod_cast this
  have h2 := hfin.preimage hinj.injOn
  have huniv : ((fun n : ℕ => x0 + n • one3) ⁻¹' {y | P y}) = Set.univ := by
    ext n
    simp only [Set.mem_preimage, Set.mem_univ, iff_true]
    exact hline n
  rw [huniv] at h2
  exact Set.infinite_univ h2

lemma le_avg {f : Z3 → ℝ} {m : ℝ} (h : ∀ z, m ≤ f z) (y : Z3) : m ≤ avg f y := by
  unfold avg
  rw [le_div_iff₀ (by norm_num)]
  calc m * 8 = ∑ _e ∈ steps, m := by rw [sum_const, card_steps, nsmul_eq_mul]; push_cast; ring
    _ ≤ ∑ e ∈ steps, f (y + e) := sum_le_sum (fun e _ => h _)

lemma avg_pos {f : Z3 → ℝ} (h : ∀ z, 0 < f z) (y : Z3) : 0 < avg f y := by
  unfold avg
  exact div_pos (sum_pos (fun e _ => h _) ⟨one3, one3_mem⟩) (by norm_num)

lemma avg_mono {f g : Z3 → ℝ} (h : ∀ z, f z ≤ g z) (y : Z3) : avg f y ≤ avg g y := by
  unfold avg
  exact div_le_div_of_nonneg_right (sum_le_sum (fun e _ => h _)) (by norm_num)

lemma avg_neg (f : Z3 → ℝ) (x : Z3) : avg (fun y => -f y) x = -avg f x := by
  unfold avg; rw [sum_neg_distrib]; ring

/-- If every value is `≥ m` and the mean at `y` is `m`, every neighbour of `y` has value `m`. -/
lemma nbrs_eq_of_avg {f : Z3 → ℝ} {y : Z3} {m : ℝ} (hge : ∀ z, m ≤ f z) (havg : avg f y = m) :
    ∀ e ∈ steps, f (y + e) = m := by
  unfold avg at havg
  have hsum : ∑ e ∈ steps, (f (y + e) - m) = 0 := by
    rw [sum_sub_distrib, sum_const, card_steps, nsmul_eq_mul]; push_cast; linarith
  intro e he
  have := (sum_eq_zero_iff_of_nonneg (fun e _ => sub_nonneg.mpr (hge (y + e)))).mp hsum e he
  linarith

/-! ### The damped minimum principle (textbook in spirit; our lemma) -/

/-- **Damped minimum principle.** If `c·avg f ≤ f` with `0 ≤ c ≤ 1` and `f → L ≥ 0` at infinity,
then `f ≥ 0`. -/
theorem min_principle {f c : Z3 → ℝ} {L : ℝ} (hc0 : ∀ x, 0 ≤ c x) (hc1 : ∀ x, c x ≤ 1)
    (hf : ∀ x, c x * avg f x ≤ f x) (hL : 0 ≤ L) (hlim : Tendsto f cofinite (𝓝 L)) :
    ∀ x, 0 ≤ f x := by
  by_contra hne
  push Not at hne
  obtain ⟨x0, hx0⟩ := hne
  have hev : ∀ᶠ y in cofinite, f x0 < f y := (tendsto_order.1 hlim).1 _ (by linarith)
  have hS : {y | f y ≤ f x0}.Finite := by
    refine (eventually_cofinite.1 hev).subset (fun y hy => ?_)
    simp only [Set.mem_ofPred_eq, not_lt] at hy ⊢
    exact hy
  obtain ⟨xm, hxmS, hxm⟩ := hS.toFinset.exists_min_image f ⟨x0, by simp⟩
  simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hxmS hxm
  have hmin : ∀ y, f xm ≤ f y := fun y => by
    by_cases hy : f y ≤ f x0
    · exact hxm y hy
    · push Not at hy; linarith
  have hneg : f xm < 0 := lt_of_le_of_lt hxmS hx0
  have hstep : ∀ y, f y = f xm → f (y + one3) = f xm := by
    intro y hy
    have h1 := le_avg hmin y
    have h2 := hf y
    have hcy0 := hc0 y
    have hcy1 := hc1 y
    have hcm : c y * f xm ≤ c y * avg f y := mul_le_mul_of_nonneg_left h1 hcy0
    have h3 : c y * f xm ≤ f xm := by linarith
    have hc : c y = 1 := by
      by_contra hne
      have : c y < 1 := lt_of_le_of_ne hcy1 hne
      nlinarith
    have havg : avg f y = f xm := by rw [hc, one_mul] at h2; linarith
    exact nbrs_eq_of_avg hmin havg one3 one3_mem
  exact not_finite_of_slide (P := fun y => f y = f xm) rfl hstep
    (hS.subset (fun y (hy : f y = f xm) => show f y ≤ f x0 by rw [hy]; exact hxmS))

/-- **Strict version.** If moreover `c > 0` and `L > 0`, then `f > 0`. -/
theorem pos_principle {f c : Z3 → ℝ} {L : ℝ} (hc0 : ∀ x, 0 < c x) (hc1 : ∀ x, c x ≤ 1)
    (hf : ∀ x, c x * avg f x ≤ f x) (hL : 0 < L) (hlim : Tendsto f cofinite (𝓝 L)) :
    ∀ x, 0 < f x := by
  have hnn := min_principle (fun x => (hc0 x).le) hc1 hf hL.le hlim
  by_contra hne
  push Not at hne
  obtain ⟨x0, hx0⟩ := hne
  have hx0' : f x0 = 0 := le_antisymm hx0 (hnn x0)
  have hev : ∀ᶠ y in cofinite, 0 < f y := (tendsto_order.1 hlim).1 _ hL
  have hS : {y | f y = 0}.Finite :=
    (eventually_cofinite.1 hev).subset (fun y (hy : f y = 0) => show ¬ 0 < f y by
      rw [hy]; exact lt_irrefl 0)
  refine not_finite_of_slide (P := fun y => f y = 0) hx0' (fun y hy => ?_) hS
  have h1 := le_avg hnn y
  have h2 := hf y
  have h3 : c y * avg f y = 0 := by
    have := mul_nonneg (hc0 y).le h1
    rw [show f y = 0 from hy] at h2
    linarith
  have havg : avg f y = 0 := by
    rcases mul_eq_zero.mp h3 with h | h
    · exact absurd h (hc0 y).ne'
    · exact h
  exact nbrs_eq_of_avg hnn havg one3 one3_mem

/-- **Uniqueness form.** If `f = c·avg f` with `0 ≤ c ≤ 1` and `f → 0`, then `f = 0`. -/
theorem damped_zero {f c : Z3 → ℝ} (hc0 : ∀ x, 0 ≤ c x) (hc1 : ∀ x, c x ≤ 1)
    (hf : ∀ x, f x = c x * avg f x) (hlim : Tendsto f cofinite (𝓝 0)) : ∀ x, f x = 0 := by
  have h1 := min_principle hc0 hc1 (fun x => (hf x).ge) le_rfl hlim
  have h2 := min_principle (f := fun y => -f y) hc0 hc1
    (fun x => by rw [avg_neg, hf x]; linarith) le_rfl (by simpa using hlim.neg)
  intro x
  have := h2 x
  linarith [h1 x]

/-! ### Superposition of point sources -/

lemma avg_shift (f : Z3 → ℝ) (s x : Z3) : avg (fun y => f (y - s)) x = avg f (x - s) := by
  unfold avg
  congr 1
  refine sum_congr rfl (fun e _ => ?_)
  show f (x + e - s) = f (x - s + e)
  rw [show x + e - s = x - s + e by abel]

/-- Potential of point sources of strength `Q s` at the cells `s ∈ S`: `Σ_s Q_s·G(x − s)`. -/
def pot (S : Finset Z3) (Q : Z3 → ℝ) (x : Z3) : ℝ := ∑ s ∈ S, Q s * G (x - s)

lemma avg_pot (S : Finset Z3) (Q : Z3 → ℝ) (x : Z3) :
    avg (pot S Q) x = ∑ s ∈ S, Q s * avg G (x - s) := by
  unfold avg pot
  rw [sum_comm, sum_div]
  refine sum_congr rfl (fun s _ => ?_)
  rw [← mul_sum, mul_div_assoc]
  congr 2
  refine sum_congr rfl (fun e _ => ?_)
  congr 1
  abel

/-- **Poisson for the superposition.** `pot − avg pot = Q` on `S`, `0` off `S`. -/
lemma pot_poisson (S : Finset Z3) (Q : Z3 → ℝ) (x : Z3) :
    pot S Q x - avg (pot S Q) x = if x ∈ S then Q x else 0 := by
  rw [avg_pot]
  unfold pot
  rw [← sum_sub_distrib]
  have h : ∀ s ∈ S, Q s * G (x - s) - Q s * avg G (x - s) = if s = x then Q s else 0 := by
    intro s _
    rw [← mul_sub, G_poisson]
    by_cases hsx : s = x
    · subst hsx; simp
    · have : x - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hsx)
      simp [hsx, this]
  rw [sum_congr rfl h, sum_ite_eq']

lemma G_shift_tendsto (s : Z3) : Tendsto (fun x => G (x - s)) cofinite (𝓝 0) :=
  G_tendsto_zero.comp sub_left_injective.tendsto_cofinite

lemma pot_tendsto (S : Finset Z3) (Q : Z3 → ℝ) : Tendsto (pot S Q) cofinite (𝓝 0) := by
  have := tendsto_finsetSum S (fun s _ => (G_shift_tendsto s).const_mul (Q s))
  simp only [mul_zero, sum_const_zero] at this
  exact this

lemma pot_nonneg {S : Finset Z3} {Q : Z3 → ℝ} (hQ : ∀ s ∈ S, 0 ≤ Q s) (x : Z3) : 0 ≤ pot S Q x :=
  sum_nonneg (fun s hs => mul_nonneg (hQ s hs) (G_nonneg _))

/-! ### A: the steady state with a finite matter set -/

variable {k : Z3 → ℝ} {lam : ℝ} {τ η : Z3 → ℝ}

/-- The source strength read off the counts at cell `x`: `Q_x = 2·k(x)·avg τ(x)/λ`. Run 933's
`source` is `srcAt · · · 0`. -/
def srcAt (k : Z3 → ℝ) (lam : ℝ) (τ : Z3 → ℝ) (x : Z3) : ℝ := 2 * k x * avg τ x / lam

lemma source_eq_srcAt : source k lam τ = srcAt k lam τ 0 := rfl

/-- Poisson at every cell: `U(x) − avg U(x) = Q_x`. -/
lemma poisson_at (hs : BCCSteady k lam τ η) (hlam : lam ≠ 0) (x : Z3) :
    potential lam τ η x - avg (potential lam τ η) x = srcAt k lam τ x := by
  have h := balance_diff (hs.ticks x) (hs.heat x)
  rw [avg_potential]
  unfold potential srcAt
  field_simp
  linarith

/-- **Goal 1: superposition.** With matter only on the finite set `S`, the counts' potential is
`U(x) = Σ_{s∈S} Q_s·G(x − s)`, `Q_s = 2·k_s·avg τ(s)/λ`. Unique: the difference is harmonic
everywhere and tends to `0` (run 933's maximum principle). -/
theorem superposition (hs : BCCSteady k lam τ η) (hlam : lam ≠ 0) {S : Finset Z3}
    (hk : ∀ x, x ∉ S → k x = 0) :
    ∀ x, potential lam τ η x = pot S (srcAt k lam τ) x := by
  have hd := harmonic_tendsto_zero (f := fun y => potential lam τ η y - pot S (srcAt k lam τ) y)
    (fun x => by
      rw [avg_sub]
      have h1 := poisson_at hs hlam x
      have h2 := pot_poisson S (srcAt k lam τ) x
      by_cases hx : x ∈ S
      · rw [ite_eq_left hx] at h2; linarith
      · rw [ite_eq_right hx] at h2
        have : srcAt k lam τ x = 0 := by unfold srcAt; rw [hk x hx]; ring
        linarith)
    (by simpa using (bcc_potential_tendsto hs).sub (pot_tendsto S _))
  intro x
  have := hd x
  linarith

lemma ticks_eq (hs : BCCSteady k lam τ η) (hlam : lam ≠ 0) (x : Z3) :
    τ x = lam * (1 - potential lam τ η x / 2) := by
  have := bcc_total hs x
  unfold potential
  field_simp
  linarith

lemma avg_ticks_eq (hs : BCCSteady k lam τ η) (hlam : lam ≠ 0) (x : Z3) :
    avg τ x = lam * (1 - avg (potential lam τ η) x / 2) := by
  have h1 : avg (fun y => τ y + η y) x = avg (fun _ => 2 * lam) x := by
    congr 1; funext y; exact bcc_total hs y
  rw [avg_add, avg_const] at h1
  rw [avg_potential]
  field_simp
  linarith

/-- **Goal 2a: the sources see each other.** The source strengths solve
`Q_s = 2k_s·(1 − ½·Σ_t Q_t·avg G(s − t))`, with `avg G(y) = G(y) − δ_{y,0}`. -/
theorem source_system (hs : BCCSteady k lam τ η) (hlam : lam ≠ 0) {S : Finset Z3}
    (hk : ∀ x, x ∉ S → k x = 0) (s : Z3) :
    srcAt k lam τ s = 2 * k s * (1 - (∑ t ∈ S, srcAt k lam τ t * avg G (s - t)) / 2) := by
  have h := avg_ticks_eq hs hlam s
  have hU : potential lam τ η = pot S (srcAt k lam τ) := funext (superposition hs hlam hk)
  rw [hU, avg_pot] at h
  rw [show srcAt k lam τ s = 2 * k s * avg τ s / lam from rfl, h]
  field_simp

/-- `avg G(y) = G(y) − δ_{y,0}`. -/
lemma avg_G (y : Z3) : avg G y = G y - if y = 0 then 1 else 0 := by
  have := G_eq y; linarith

/-! ### Positivity: no horizon for `k < 1` -/

/-- Ticks are nonnegative when `0 ≤ k ≤ 1` (run 933 assumed this; now derived). -/
theorem ticks_nonneg (hs : BCCSteady k lam τ η) (hlam : 0 ≤ lam) (hk0 : ∀ x, 0 ≤ k x)
    (hk1 : ∀ x, k x ≤ 1) : ∀ x, 0 ≤ τ x :=
  min_principle (c := fun x => 1 - k x) (fun x => by linarith [hk1 x]) (fun x => by linarith [hk0 x])
    (fun x => (hs.ticks x).ge) hlam hs.far_ticks

/-- **Ticks are positive everywhere when every `k < 1`.** -/
theorem ticks_pos (hs : BCCSteady k lam τ η) (hlam : 0 < lam) (hk0 : ∀ x, 0 ≤ k x)
    (hk1 : ∀ x, k x < 1) : ∀ x, 0 < τ x :=
  pos_principle (c := fun x => 1 - k x) (fun x => by linarith [hk1 x]) (fun x => by linarith [hk0 x])
    (fun x => (hs.ticks x).ge) hlam hs.far_ticks

/-- Ticks never exceed the reservoir value: `τ ≤ λ`. -/
theorem ticks_le (hs : BCCSteady k lam τ η) (hlam : 0 ≤ lam) (hk0 : ∀ x, 0 ≤ k x)
    (hk1 : ∀ x, k x ≤ 1) : ∀ x, τ x ≤ lam := by
  have h := min_principle (f := fun y => lam - τ y) (c := fun x => 1 - k x)
    (fun x => by linarith [hk1 x]) (fun x => by linarith [hk0 x])
    (fun x => by
      have e := avg_sub (fun _ => lam) τ x
      rw [e, avg_const, hs.ticks x]
      nlinarith [mul_nonneg (hk0 x) hlam])
    le_rfl (by simpa using hs.far_ticks.const_sub lam)
  intro x
  have := h x
  linarith

/-- **No horizon.** With `0 ≤ k < 1` everywhere: `0 ≤ U < 2` at every cell. -/
theorem potential_bounds (hs : BCCSteady k lam τ η) (hlam : 0 < lam) (hk0 : ∀ x, 0 ≤ k x)
    (hk1 : ∀ x, k x < 1) (x : Z3) : 0 ≤ potential lam τ η x ∧ potential lam τ η x < 2 := by
  have e := ticks_eq hs hlam.ne' x
  have h1 := ticks_pos hs hlam hk0 hk1 x
  have h2 := ticks_le hs hlam.le hk0 (fun x => (hk1 x).le) x
  constructor
  · by_contra hc
    push Not at hc
    nlinarith
  · by_contra hc
    push Not at hc
    nlinarith

/-- Every source with `k_s > 0` has `Q_s > 0` (and `Q_s ≥ 0` always). -/
theorem srcAt_pos (hs : BCCSteady k lam τ η) (hlam : 0 < lam) (hk0 : ∀ x, 0 ≤ k x)
    (hk1 : ∀ x, k x < 1) {s : Z3} (hks : 0 < k s) : 0 < srcAt k lam τ s := by
  unfold srcAt
  have := avg_pos (ticks_pos hs hlam hk0 hk1) s
  positivity

theorem srcAt_nonneg (hs : BCCSteady k lam τ η) (hlam : 0 < lam) (hk0 : ∀ x, 0 ≤ k x)
    (hk1 : ∀ x, k x ≤ 1) (s : Z3) : 0 ≤ srcAt k lam τ s := by
  unfold srcAt
  have := le_avg (ticks_nonneg hs hlam.le hk0 hk1) s
  have := hk0 s
  positivity

/-- **The steady state is unique**: two steady states with the same matter `0 ≤ k ≤ 1` and the same
`λ` have the same ticks and heat. -/
theorem steady_unique {τ' η' : Z3 → ℝ} (hs : BCCSteady k lam τ η) (hs' : BCCSteady k lam τ' η')
    (hk0 : ∀ x, 0 ≤ k x) (hk1 : ∀ x, k x ≤ 1) : τ = τ' ∧ η = η' := by
  have h := damped_zero (f := fun y => τ y - τ' y) (c := fun x => 1 - k x)
    (fun x => by linarith [hk1 x]) (fun x => by linarith [hk0 x])
    (fun x => by rw [avg_sub, hs.ticks x, hs'.ticks x]; ring)
    (by simpa using hs.far_ticks.sub hs'.far_ticks)
  have ht : τ = τ' := funext fun x => by have := h x; linarith
  refine ⟨ht, funext fun x => ?_⟩
  have h1 := bcc_total hs x
  have h2 := bcc_total hs' x
  rw [ht] at h1
  linarith

/-- **Comparison: more matter, fewer ticks.** If `k ≤ k'` pointwise (`0 ≤ k`, `k' ≤ 1`), the ticks of
the `k'` steady state are at most those of the `k` steady state, at every cell. -/
theorem ticks_antitone {k' τ' η' : Z3 → ℝ} (hs : BCCSteady k lam τ η) (hs' : BCCSteady k' lam τ' η')
    (hlam : 0 ≤ lam) (hk0 : ∀ x, 0 ≤ k x) (hkk : ∀ x, k x ≤ k' x) (hk1 : ∀ x, k' x ≤ 1) :
    ∀ x, τ' x ≤ τ x := by
  have hτ := ticks_nonneg hs hlam hk0 (fun x => (hkk x).trans (hk1 x))
  have h := min_principle (f := fun y => τ y - τ' y) (c := fun x => 1 - k' x)
    (fun x => by linarith [hk1 x]) (fun x => by linarith [hk0 x, hkk x])
    (fun x => by
      rw [avg_sub, hs.ticks x, hs'.ticks x]
      have := le_avg hτ x
      nlinarith [mul_nonneg (sub_nonneg.mpr (hkk x)) this])
    le_rfl (by simpa using hs.far_ticks.sub hs'.far_ticks)
  intro x
  have := h x
  linarith

/-! ### The coupled system: exactly one solution -/

/-- Lift a vector on `S` to `ℤ³` (zero off `S`). -/
def liftS (S : Finset Z3) (d : S → ℝ) (x : Z3) : ℝ := if h : x ∈ S then d ⟨x, h⟩ else 0

lemma liftS_mem {S : Finset Z3} (d : S → ℝ) (s : S) : liftS S d s = d s := by
  simp [liftS, s.2]

lemma liftS_not_mem {S : Finset Z3} (d : S → ℝ) {x : Z3} (hx : x ∉ S) : liftS S d x = 0 := by
  simp [liftS, hx]

lemma sum_liftS {S : Finset Z3} (d : S → ℝ) (F : Z3 → ℝ) :
    ∑ t : S, d t * F t = ∑ t ∈ S, liftS S d t * F t := by
  rw [← sum_coe_sort S (fun t => liftS S d t * F t)]
  refine sum_congr rfl (fun t _ => ?_)
  rw [liftS_mem]

/-- **The coupling map** on source vectors over the matter set `S`:
`(𝒞 d)_s = d_s + k_s·Σ_t d_t·avg G(s − t)`. The system of goal 2 is `𝒞 Q = 2k`. -/
def coupling (S : Finset Z3) (k : Z3 → ℝ) : (S → ℝ) →ₗ[ℝ] (S → ℝ) where
  toFun d s := d s + k s * ∑ t, d t * avg G ((s : Z3) - t)
  map_add' d e := by
    funext s
    simp only [Pi.add_apply, add_mul, sum_add_distrib]
    ring
  map_smul' c d := by
    funext s
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, ← mul_sum]
    ring

lemma coupling_apply (S : Finset Z3) (k : Z3 → ℝ) (d : S → ℝ) (s : S) :
    coupling S k d s = d s + k s * avg (pot S (liftS S d)) s := by
  show d s + k s * ∑ t, d t * avg G ((s : Z3) - t) = _
  rw [avg_pot, sum_liftS d (fun t => avg G ((s : Z3) - t))]

/-- **The coupling map is injective** when `0 ≤ k_s ≤ 1` on `S` (damped maximum principle). -/
theorem coupling_injective {S : Finset Z3} {k : Z3 → ℝ} (hk0 : ∀ s ∈ S, 0 ≤ k s)
    (hk1 : ∀ s ∈ S, k s ≤ 1) : Function.Injective (coupling S k) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro d hd
  set W := pot S (liftS S d) with hWdef
  have hW : ∀ x, W x = (fun x => if x ∈ S then 1 - k x else 1) x * avg W x := by
    intro x
    have hp := pot_poisson S (liftS S d) x
    by_cases hx : x ∈ S
    · rw [ite_eq_left hx] at hp
      have h0 := congrFun hd ⟨x, hx⟩
      rw [coupling_apply] at h0
      simp only [Pi.zero_apply] at h0
      rw [← liftS_mem d ⟨x, hx⟩] at h0
      simp only [ite_eq_left hx]
      rw [← hWdef] at hp h0
      linarith
    · rw [ite_eq_right hx] at hp
      simp only [ite_eq_right hx]
      rw [← hWdef] at hp
      linarith
  have hc0 : ∀ x, 0 ≤ (fun x => if x ∈ S then 1 - k x else (1 : ℝ)) x := by
    intro x
    dsimp only
    split_ifs with h
    · linarith [hk1 x h]
    · norm_num
  have hc1 : ∀ x, (fun x => if x ∈ S then 1 - k x else (1 : ℝ)) x ≤ 1 := by
    intro x
    dsimp only
    split_ifs with h
    · linarith [hk0 x h]
    · norm_num
  have hW0 := damped_zero hc0 hc1 hW (pot_tendsto _ _)
  funext s
  have hp := pot_poisson S (liftS S d) s
  rw [ite_eq_left s.2, liftS_mem] at hp
  have hWz : W = fun _ => 0 := funext hW0
  rw [← hWdef, hWz, avg_const] at hp
  simpa using hp.symm

theorem coupling_bijective {S : Finset Z3} {k : Z3 → ℝ} (hk0 : ∀ s ∈ S, 0 ≤ k s)
    (hk1 : ∀ s ∈ S, k s ≤ 1) : Function.Bijective (coupling S k) :=
  ⟨coupling_injective hk0 hk1, LinearMap.injective_iff_surjective.mp (coupling_injective hk0 hk1)⟩

/-- Matter restricted to `S`. -/
def kS (S : Finset Z3) (k : Z3 → ℝ) (x : Z3) : ℝ := if x ∈ S then k x else 0

/-- Ticks and heat built from a source vector: `λ(1 − U/2)`, `λ(1 + U/2)`, `U = pot S Q`. -/
def τQ (lam : ℝ) (S : Finset Z3) (Q : Z3 → ℝ) (x : Z3) : ℝ := lam * (1 - pot S Q x / 2)
def ηQ (lam : ℝ) (S : Finset Z3) (Q : Z3 → ℝ) (x : Z3) : ℝ := lam * (1 + pot S Q x / 2)

lemma avg_affine (a b : ℝ) (u : Z3 → ℝ) (x : Z3) :
    avg (fun y => a * (1 + b * u y)) x = a * (1 + b * avg u x) := by
  have h := avg_add (fun _ => a) (fun y => a * b * u y) x
  rw [avg_const, avg_smul] at h
  calc avg (fun y => a * (1 + b * u y)) x = avg (fun y => a + a * b * u y) x := by
        congr 1; funext y; ring
    _ = a + a * b * avg u x := h
    _ = a * (1 + b * avg u x) := by ring

lemma avg_τQ (lam : ℝ) (S : Finset Z3) (Q : Z3 → ℝ) (x : Z3) :
    avg (τQ lam S Q) x = lam * (1 - avg (pot S Q) x / 2) := by
  have := avg_affine lam (-1 / 2) (pot S Q) x
  calc avg (τQ lam S Q) x = avg (fun y => lam * (1 + (-1 / 2) * pot S Q y)) x := by
        congr 1; funext y; unfold τQ; ring
    _ = _ := by rw [this]; ring

lemma avg_ηQ (lam : ℝ) (S : Finset Z3) (Q : Z3 → ℝ) (x : Z3) :
    avg (ηQ lam S Q) x = lam * (1 + avg (pot S Q) x / 2) := by
  have := avg_affine lam (1 / 2) (pot S Q) x
  calc avg (ηQ lam S Q) x = avg (fun y => lam * (1 + (1 / 2) * pot S Q y)) x := by
        congr 1; funext y; unfold ηQ; ring
    _ = _ := by rw [this]; ring

/-- **A solution of the system gives a steady state** whose counts' sources are that solution. -/
theorem steady_of_solution {S : Finset Z3} {k : Z3 → ℝ} {lam : ℝ} {d : S → ℝ}
    (hd : coupling S k d = fun s : S => 2 * k s) :
    BCCSteady (kS S k) lam (τQ lam S (liftS S d)) (ηQ lam S (liftS S d)) ∧
    (lam ≠ 0 → ∀ s : S, srcAt (kS S k) lam (τQ lam S (liftS S d)) s = d s) := by
  set Q := liftS S d with hQ
  -- the system at each matter cell, in the form `Q_x = 2k_x(1 − avg U(x)/2)`
  have hsys : ∀ x ∈ S, Q x = 2 * k x * (1 - avg (pot S Q) x / 2) := by
    intro x hx
    have h0 := congrFun hd ⟨x, hx⟩
    rw [coupling_apply] at h0
    rw [← liftS_mem d ⟨x, hx⟩] at h0
    simp only at h0
    rw [← hQ] at h0
    linarith
  have hp : ∀ x, pot S Q x = avg (pot S Q) x + if x ∈ S then Q x else 0 := fun x => by
    have := pot_poisson S Q x; linarith
  refine ⟨⟨fun x => ?_, fun x => ?_, ?_, ?_⟩, fun hlam s => ?_⟩
  · rw [avg_τQ]; unfold τQ kS
    rw [hp x]
    by_cases hx : x ∈ S
    · rw [ite_eq_left hx, ite_eq_left hx, hsys x hx]; ring
    · rw [ite_eq_right hx, ite_eq_right hx]; ring
  · rw [avg_τQ, avg_ηQ]; unfold ηQ kS
    rw [hp x]
    by_cases hx : x ∈ S
    · rw [ite_eq_left hx, ite_eq_left hx, hsys x hx]; ring
    · rw [ite_eq_right hx, ite_eq_right hx]; ring
  · have := ((pot_tendsto S Q).div_const 2).const_sub 1 |>.const_mul lam
    show Tendsto (fun x => lam * (1 - pot S Q x / 2)) cofinite (𝓝 lam)
    simpa using this
  · have := (((pot_tendsto S Q).div_const 2).const_add 1).const_mul lam
    show Tendsto (fun x => lam * (1 + pot S Q x / 2)) cofinite (𝓝 lam)
    simpa using this
  · unfold srcAt kS
    rw [ite_eq_left s.2, avg_τQ, ← liftS_mem d s, ← hQ, hsys s s.2]
    field_simp

/-- **Existence** of a steady state for any finite matter set with `0 ≤ k_s ≤ 1`. -/
theorem steady_exists {S : Finset Z3} {k : Z3 → ℝ} (hk0 : ∀ s ∈ S, 0 ≤ k s)
    (hk1 : ∀ s ∈ S, k s ≤ 1) (lam : ℝ) :
    ∃ τ η : Z3 → ℝ, BCCSteady (kS S k) lam τ η := by
  obtain ⟨d, hd⟩ := (coupling_bijective hk0 hk1).2 (fun s : S => 2 * k s)
  exact ⟨_, _, (steady_of_solution hd).1⟩

lemma kS_nonneg {S : Finset Z3} {k : Z3 → ℝ} (hk0 : ∀ s ∈ S, 0 ≤ k s) (x : Z3) : 0 ≤ kS S k x := by
  unfold kS; split_ifs with h
  · exact hk0 x h
  · exact le_rfl

lemma kS_lt {S : Finset Z3} {k : Z3 → ℝ} (hk1 : ∀ s ∈ S, k s < 1) (x : Z3) : kS S k x < 1 := by
  unfold kS; split_ifs with h
  · exact hk1 x h
  · norm_num

lemma kS_off {S : Finset Z3} {k : Z3 → ℝ} {x : Z3} (hx : x ∉ S) : kS S k x = 0 := by
  simp [kS, hx]

/-- **Goal 2 (end).** For a finite matter set `S` with `0 < k_s < 1`, the system
`Q_s + k_s·Σ_t Q_t·avg G(s − t) = 2k_s` has exactly one solution; it is positive, and its potential
`U = Σ_s Q_s·G(· − s)` satisfies `0 ≤ U < 2` everywhere. No smallness condition is needed. -/
theorem sources_unique_pos {S : Finset Z3} {k : Z3 → ℝ} (hk0 : ∀ s ∈ S, 0 < k s)
    (hk1 : ∀ s ∈ S, k s < 1) :
    (∃! d : S → ℝ, coupling S k d = fun s : S => 2 * k s) ∧
    ∀ d : S → ℝ, coupling S k d = (fun s : S => 2 * k s) →
      (∀ s, 0 < d s) ∧ ∀ x, 0 ≤ pot S (liftS S d) x ∧ pot S (liftS S d) x < 2 := by
  have hb := coupling_bijective (fun s hs => (hk0 s hs).le) (fun s hs => (hk1 s hs).le)
  refine ⟨hb.existsUnique _, fun d hd => ?_⟩
  obtain ⟨hs, hsrc⟩ := steady_of_solution (lam := 1) hd
  have hk0' := kS_nonneg (fun s hs => (hk0 s hs).le)
  have hk1' := kS_lt hk1
  have hU : ∀ x, potential 1 (τQ 1 S (liftS S d)) (ηQ 1 S (liftS S d)) x = pot S (liftS S d) x :=
    fun x => by unfold potential τQ ηQ; ring
  refine ⟨fun s => ?_, fun x => ?_⟩
  · rw [← hsrc one_ne_zero s]
    exact srcAt_pos hs one_pos hk0' hk1' (by unfold kS; rw [ite_eq_left s.2]; exact hk0 s s.2)
  · rw [← hU x]
    exact potential_bounds hs one_pos hk0' hk1' x

/-! ### Goal 3: masses add, with shielding -/

/-- **A single cell anywhere** has run 933's source strength `Qw k = 2k/(1 + k(G(0) − 1))`. -/
theorem single_source {k : Z3 → ℝ} {s : Z3} (hs : BCCSteady (kS {s} k) lam τ η) (hlam : lam ≠ 0)
    (hk0 : 0 ≤ k s) : srcAt (kS {s} k) lam τ s = Qw (k s) := by
  have h := source_system hs hlam (S := {s}) (fun x hx => kS_off hx) s
  rw [sum_singleton, sub_self, avg_G, ite_eq_left rfl] at h
  have hks : kS {s} k s = k s := by simp [kS]
  rw [hks] at h
  have hD : 0 < 1 + k s * (G 0 - 1) := by nlinarith [one_le_G0]
  unfold Qw
  rw [eq_div_iff hD.ne']
  linear_combination h

/-- **Goal 3: shielding.** In a steady state with matter `0 ≤ k_s ≤ 1` on `S`, every cell's source is
at most what it would be alone, `Q_s ≤ Qw(k_s)`; so the total source, and the mass
`M_total = (2/π)·Σ_s Q_s`, is at most the sum of the separate ones. -/
theorem shielding {S : Finset Z3} {k : Z3 → ℝ} (hs : BCCSteady (kS S k) lam τ η) (hlam : 0 < lam)
    (hk0 : ∀ s ∈ S, 0 ≤ k s) (hk1 : ∀ s ∈ S, k s ≤ 1) :
    (∀ s ∈ S, srcAt (kS S k) lam τ s ≤ Qw (k s)) ∧
    ∑ s ∈ S, srcAt (kS S k) lam τ s ≤ ∑ s ∈ S, Qw (k s) ∧
    cBCC * ∑ s ∈ S, srcAt (kS S k) lam τ s ≤ ∑ s ∈ S, cBCC * Qw (k s) := by
  have each : ∀ s ∈ S, srcAt (kS S k) lam τ s ≤ Qw (k s) := by
    intro s hsS
    have h0 : ∀ t ∈ ({s} : Finset Z3), 0 ≤ k t := fun t ht => by
      rw [mem_singleton.mp ht]; exact hk0 s hsS
    have h1 : ∀ t ∈ ({s} : Finset Z3), k t ≤ 1 := fun t ht => by
      rw [mem_singleton.mp ht]; exact hk1 s hsS
    obtain ⟨τ₁, η₁, hs₁⟩ := steady_exists h0 h1 lam
    have hQ1 := single_source hs₁ hlam.ne' (hk0 s hsS)
    have hle : ∀ x, kS {s} k x ≤ kS S k x := by
      intro x
      by_cases hx : x = s
      · subst hx; simp [kS, hsS]
      · have hx' : x ∉ ({s} : Finset Z3) := by simpa using hx
        rw [kS, ite_eq_right hx']
        exact kS_nonneg hk0 x
    have hk1' : ∀ x, kS S k x ≤ 1 := fun x => by
      unfold kS; split_ifs with h
      · exact hk1 x h
      · norm_num
    have hmono := ticks_antitone hs₁ hs hlam.le (kS_nonneg h0) hle hk1'
    rw [← hQ1]
    unfold srcAt
    have hks : kS S k s = k s := by simp [kS, hsS]
    have hks1 : kS {s} k s = k s := by simp [kS]
    rw [hks, hks1]
    have := hk0 s hsS
    gcongr
    exact avg_mono hmono s
  have hsum := sum_le_sum each
  refine ⟨each, hsum, ?_⟩
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left hsum (by unfold cBCC; positivity)

/-! ### Cubic symmetry of `G` (textbook; proved by uniqueness) -/

/-- Coordinatewise sign flip by `v ∈ {±1}³`. -/
def flip (v x : Z3) : Z3 := fun i => v i * x i

lemma steps_sq {v : Z3} (hv : v ∈ steps) (i : Fin 3) : v i * v i = 1 := by
  have := (Fintype.mem_piFinset.mp hv) i
  simp only [mem_insert, mem_singleton] at this
  rcases this with h | h <;> rw [h] <;> norm_num

lemma flip_flip {v : Z3} (hv : v ∈ steps) (x : Z3) : flip v (flip v x) = x :=
  funext fun i => by simp only [flip]; rw [← mul_assoc, steps_sq hv]; ring

lemma flip_add (v x y : Z3) : flip v (x + y) = flip v x + flip v y :=
  funext fun i => by simp only [flip, Pi.add_apply]; ring

lemma flip_zero (v : Z3) : flip v 0 = 0 := funext fun i => by simp [flip]

lemma flip_mem {v e : Z3} (hv : v ∈ steps) (he : e ∈ steps) : flip v e ∈ steps := by
  rw [steps, Fintype.mem_piFinset] at hv he ⊢
  intro i
  have h1 := hv i
  have h2 := he i
  simp only [mem_insert, mem_singleton] at h1 h2 ⊢
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [flip, h1, h2]

lemma avg_flip {v : Z3} (hv : v ∈ steps) (f : Z3 → ℝ) (x : Z3) :
    avg (fun y => f (flip v y)) x = avg f (flip v x) := by
  unfold avg
  congr 1
  exact sum_nbij' (flip v) (flip v) (fun e he => flip_mem hv he) (fun e he => flip_mem hv he)
    (fun e _ => flip_flip hv e) (fun e _ => flip_flip hv e)
    (fun e _ => by show f (flip v (x + e)) = f (flip v x + flip v e); rw [flip_add])

/-- **`G` is invariant under coordinate sign flips** (uniqueness of the decaying Green's function). -/
theorem G_flip {v : Z3} (hv : v ∈ steps) (x : Z3) : G (flip v x) = G x := by
  have hinj : Function.Injective (flip v) := Function.LeftInverse.injective (flip_flip hv)
  have h := eq_smul_G (U := fun y => G (flip v y)) (Q := 1)
    (fun x hx => by
      show G (flip v x) = avg (fun y => G (flip v y)) x
      rw [avg_flip hv]
      have hfx : flip v x ≠ 0 := fun h0 => hx (by rw [← flip_flip hv x, h0, flip_zero])
      have := G_eq (flip v x)
      rw [ite_eq_right hfx] at this
      linarith)
    (by
      show G (flip v 0) - avg (fun y => G (flip v y)) 0 = 1
      rw [avg_flip hv, flip_zero]
      have := G_poisson 0
      rw [ite_eq_left rfl] at this
      exact this)
    (G_tendsto_zero.comp hinj.tendsto_cofinite)
  simpa using h x

/-- `G(−x) = G(x)`. -/
theorem G_neg (x : Z3) : G (-x) = G x := by
  have hv : (fun _ => (-1 : ℤ)) ∈ steps := by simp [steps, Fintype.mem_piFinset]
  have e : flip (fun _ => (-1 : ℤ)) x = -x := funext fun i => by simp [flip]
  rw [← e, G_flip hv]

/-- All 8 neighbours of the source see the same `G`, so `G(1,1,1) = avg G(0) = G(0) − 1`. -/
theorem G_steps {e : Z3} (he : e ∈ steps) : G e = G one3 := by
  have : flip e one3 = e := funext fun i => by simp [flip, one3]
  rw [← this, G_flip he]

theorem G_one3 : G one3 = G 0 - 1 := by
  have h := avg_G 0
  rw [ite_eq_left rfl] at h
  have : avg G 0 = G one3 := by
    unfold avg
    simp only [zero_add]
    have hs : ∀ e ∈ steps, G e = G one3 := fun e he => G_steps he
    rw [sum_congr rfl hs, sum_const, card_steps]
    simp
  linarith

/-! ### Goal 5: two cells, exactly -/

lemma Qw_mul (κ : ℝ) (hκ : 0 ≤ κ) : Qw κ * (1 + κ * (G 0 - 1)) = 2 * κ := by
  have hD : 0 < 1 + κ * (G 0 - 1) := by nlinarith [one_le_G0]
  unfold Qw; field_simp

/-- **Two cells `a ≠ b`, exactly.** With `g = G(a − b)`, `h = G(0) − 1`, `0 < k_a, k_b < 1`:
the determinant is positive, the sources are explicit, each cell is shielded by the other by
`Qw(k_a) − Q_a = (g/2)·Qw(k_a)·Q_b`, and the total deficit is `(g/2)(Qw(k_a)Q_b + Qw(k_b)Q_a)`,
strictly positive when `a`, `b` are on the same BCC lattice. -/
theorem two_cells {a b : Z3} (hab : a ≠ b) {k : Z3 → ℝ} (hka0 : 0 < k a) (hka1 : k a < 1)
    (hkb0 : 0 < k b) (hkb1 : k b < 1) (hs : BCCSteady (kS {a, b} k) lam τ η) (hlam : 0 < lam) :
    let Qa := srcAt (kS {a, b} k) lam τ a
    let Qb := srcAt (kS {a, b} k) lam τ b
    let g := G (a - b)
    let det := (1 + k a * (G 0 - 1)) * (1 + k b * (G 0 - 1)) - k a * k b * g ^ 2
    0 < det ∧
    Qa = 2 * k a * (1 - k b + k b * (G 0 - g)) / det ∧
    Qb = 2 * k b * (1 - k a + k a * (G 0 - g)) / det ∧
    Qw (k a) - Qa = g / 2 * Qw (k a) * Qb ∧
    Qw (k b) - Qb = g / 2 * Qw (k b) * Qa ∧
    (Qw (k a) + Qw (k b)) - (Qa + Qb) = g / 2 * (Qw (k a) * Qb + Qw (k b) * Qa) ∧
    (BCC (a - b) → Qa + Qb < Qw (k a) + Qw (k b)) := by
  intro Qa Qb g det
  have hk : ∀ x, x ∉ ({a, b} : Finset Z3) → kS {a, b} k x = 0 := fun x hx => kS_off hx
  have hka : kS {a, b} k a = k a := by simp [kS]
  have hkb : kS {a, b} k b = k b := by simp [kS]
  have hab' : a - b ≠ 0 := sub_ne_zero.mpr hab
  have hba' : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  have hgba : G (b - a) = g := by rw [show b - a = -(a - b) by abel, G_neg]
  have E1 := source_system hs hlam.ne' hk a
  have E2 := source_system hs hlam.ne' hk b
  rw [sum_pair hab, sub_self, avg_G, avg_G, ite_eq_left rfl, ite_eq_right hab', hka] at E1
  rw [sum_pair hab, sub_self, avg_G, avg_G, ite_eq_left rfl, ite_eq_right hba', hkb, hgba] at E2
  -- E1 : Qa = 2k_a(1 − (Qa·(G0 − 1 − 0) + Qb·(g − 0))/2), E2 likewise
  have hg0 : 0 ≤ g := G_nonneg _
  have hgG : g ≤ G 0 := G_le_G0 _
  have hG1 := one_le_G0
  have hα : k a * g < 1 + k a * (G 0 - 1) := by nlinarith
  have hβ : k b * g < 1 + k b * (G 0 - 1) := by nlinarith
  have hdet : 0 < det := by
    have := mul_lt_mul'' hα hβ (by positivity) (by positivity)
    simp only [det]
    nlinarith
  have hk0' := kS_nonneg (S := {a, b}) (k := k) (fun s hs => by
    rcases mem_insert.mp hs with h | h
    · rw [h]; exact hka0.le
    · rw [mem_singleton.mp h]; exact hkb0.le)
  have hk1' := kS_lt (S := {a, b}) (k := k) (fun s hs => by
    rcases mem_insert.mp hs with h | h
    · rw [h]; exact hka1
    · rw [mem_singleton.mp h]; exact hkb1)
  have hQa : 0 < Qa := srcAt_pos hs hlam hk0' hk1' (by rw [hka]; exact hka0)
  have hQb : 0 < Qb := srcAt_pos hs hlam hk0' hk1' (by rw [hkb]; exact hkb0)
  have hwa := Qw_mul (k a) hka0.le
  have hwb := Qw_mul (k b) hkb0.le
  have hαpos : 0 < 1 + k a * (G 0 - 1) := by nlinarith
  have hβpos : 0 < 1 + k b * (G 0 - 1) := by nlinarith
  have sha : Qw (k a) - Qa = g / 2 * Qw (k a) * Qb := by
    have h : (1 + k a * (G 0 - 1)) * (Qw (k a) - Qa - g / 2 * Qw (k a) * Qb) = 0 := by
      linear_combination (1 - g * Qb / 2) * hwa - E1
    rcases mul_eq_zero.mp h with h | h
    · linarith
    · linarith
  have shb : Qw (k b) - Qb = g / 2 * Qw (k b) * Qa := by
    have h : (1 + k b * (G 0 - 1)) * (Qw (k b) - Qb - g / 2 * Qw (k b) * Qa) = 0 := by
      linear_combination (1 - g * Qa / 2) * hwb - E2
    rcases mul_eq_zero.mp h with h | h
    · linarith
    · linarith
  refine ⟨hdet, ?_, ?_, sha, shb, by linear_combination sha + shb, fun hB => ?_⟩
  · rw [eq_div_iff hdet.ne']
    linear_combination (1 + k b * (G 0 - 1)) * E1 - k a * g * E2
  · rw [eq_div_iff hdet.ne']
    linear_combination (1 + k a * (G 0 - 1)) * E2 - k b * g * E1
  · have hgpos : 0 < g := G_pos hB
    have hQwa : 0 < Qw (k a) := by unfold Qw; positivity
    have hQwb : 0 < Qw (k b) := by unfold Qw; positivity
    have : 0 < g / 2 * (Qw (k a) * Qb + Qw (k b) * Qa) := by positivity
    linarith [sha, shb]

/-- **Worked example: two adjacent cells with equal `κ`** (the origin and `(1,1,1)`). Each has
`Q = 2κ/(1 + 2κ(G(0) − 1))`; alone it would have `2κ/(1 + κ(G(0) − 1))`. At `κ = 1/2`: `Q = 1/G(0)`
for each, total `2/G(0)` against `4/(G(0) + 1)` for the two cells apart; the deficit is
`2(G(0) − 1)/(G(0)(G(0) + 1)) > 0`. -/
theorem adjacent_pair {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1)
    (hs : BCCSteady (kS {0, one3} (fun _ => κ)) lam τ η) (hlam : 0 < lam) :
    let Q0 := srcAt (kS {0, one3} (fun _ => κ)) lam τ 0
    let Q1 := srcAt (kS {0, one3} (fun _ => κ)) lam τ one3
    Q0 = 2 * κ / (1 + 2 * κ * (G 0 - 1)) ∧ Q1 = 2 * κ / (1 + 2 * κ * (G 0 - 1)) ∧
    (κ = 1 / 2 → Q0 = 1 / G 0 ∧ Q1 = 1 / G 0 ∧ Qw κ + Qw κ = 4 / (G 0 + 1) ∧
      (Qw κ + Qw κ) - (Q0 + Q1) = 2 * (G 0 - 1) / (G 0 * (G 0 + 1))) := by
  intro Q0 Q1
  have hne : (0 : Z3) ≠ one3 := by
    intro h; have := congrFun h 0; simp [one3] at this
  obtain ⟨hdet, hQ0, hQ1, -, -, -, -⟩ := two_cells hne hκ0 hκ1 hκ0 hκ1 hs hlam
  have hg : G (0 - one3) = G 0 - 1 := by rw [zero_sub, G_neg, G_one3]
  rw [hg] at hQ0 hQ1
  have hG1 := one_le_G0
  have hD : 0 < 1 + 2 * κ * (G 0 - 1) := by nlinarith
  have hD1 : 0 < 1 + κ * (G 0 - 1) := by nlinarith
  have hdet' : (1 + κ * (G 0 - 1)) * (1 + κ * (G 0 - 1)) - κ * κ * (G 0 - 1) ^ 2 =
      1 + 2 * κ * (G 0 - 1) := by ring
  have hnum : 2 * κ * (1 - κ + κ * (G 0 - (G 0 - 1))) = 2 * κ := by ring
  have e0 : Q0 = 2 * κ / (1 + 2 * κ * (G 0 - 1)) := by
    show srcAt _ lam τ 0 = _
    rw [hQ0, hdet', hnum]
  have e1 : Q1 = 2 * κ / (1 + 2 * κ * (G 0 - 1)) := by
    show srcAt _ lam τ one3 = _
    rw [hQ1, hdet', hnum]
  refine ⟨e0, e1, fun hκ => ?_⟩
  subst hκ
  have hG0 : 0 < G 0 := by linarith
  have h1 : 2 * (1 / 2 : ℝ) / (1 + 2 * (1 / 2) * (G 0 - 1)) = 1 / G 0 := by
    rw [show 1 + 2 * (1 / 2 : ℝ) * (G 0 - 1) = G 0 by ring]; ring
  have hw : Qw (1 / 2) + Qw (1 / 2) = 4 / (G 0 + 1) := by
    unfold Qw
    rw [show 1 + 1 / 2 * (G 0 - 1) = (G 0 + 1) / 2 by ring]
    field_simp
    ring
  refine ⟨e0.trans h1, e1.trans h1, hw, ?_⟩
  rw [hw, e0, e1, h1]
  field_simp
  ring

/-! ### Goal 4: far field of extended matter (named hypothesis F) -/

/-- The far region: BCC sites with `|x| → ∞`. -/
def far : Filter Z3 := comap eucl atTop ⊓ 𝓟 {x | BCC x}

/-- The lattice point as a vector of Euclidean space. -/
def vec (x : Z3) : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (fun i => (x i : ℝ))

lemma eucl_eq_norm (x : Z3) : eucl x = ‖vec x‖ := by
  simp [eucl, vec, EuclideanSpace.norm_eq]

lemma vec_sub (x s : Z3) : vec (x - s) = vec x - vec s := by
  ext i
  simp [vec]

/-- `| |x| − |x − s| | ≤ |s|`. -/
lemma eucl_sub_le (x s : Z3) : |eucl x - eucl (x - s)| ≤ eucl s := by
  rw [eucl_eq_norm, eucl_eq_norm, eucl_eq_norm]
  have := abs_norm_sub_norm_le (vec x) (vec (x - s))
  rw [vec_sub]
  rwa [vec_sub, sub_sub_cancel] at this

lemma BCC_sub {x s : Z3} (hx : BCC x) (hs : BCC s) : BCC (x - s) := by
  unfold BCC at *
  simp only [Pi.sub_apply]
  omega

lemma tendsto_eucl_far : Tendsto eucl far atTop := tendsto_comap.mono_left inf_le_left

lemma eventually_far (R : ℝ) : ∀ᶠ x in far, R ≤ eucl x ∧ BCC x :=
  (tendsto_eucl_far.eventually (eventually_ge_atTop R)).and
    ((eventually_principal.2 (fun _ hx => hx)).filter_mono inf_le_right)

lemma tendsto_sub_far {s : Z3} (hs : BCC s) : Tendsto (fun x => x - s) far far := by
  unfold far
  refine tendsto_inf.2 ⟨tendsto_comap_iff.2 ?_, tendsto_principal.2 ?_⟩
  · have h1 : Tendsto (fun x => eucl x + -eucl s) far atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_eucl_far
    refine tendsto_atTop_mono (fun x => ?_) h1
    have := eucl_sub_le x s
    show eucl x + -eucl s ≤ eucl (x - s)
    linarith [le_abs_self (eucl x - eucl (x - s))]
  · exact ((eventually_principal.2 (fun _ hx => hx)).filter_mono inf_le_right).mono
      (fun x hx => BCC_sub hx hs)

/-- F in filter form: `G(x)·|x| → c` on BCC sites. -/
lemma F_tendsto {c : ℝ} (hF : BCCGreenAsymptotics c) :
    Tendsto (fun x => G x * eucl x) far (𝓝 c) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨R, hR⟩ := hF (ε / 2) (by positivity)
  filter_upwards [eventually_far (max R 1)] with x ⟨hx1, hx2⟩
  have hr : 0 < eucl x := by linarith [le_max_right R 1]
  have h := hR x hx2 (le_trans (le_max_left _ _) hx1)
  rw [Real.dist_eq]
  have e : G x * eucl x - c = eucl x * (G x - c / eucl x) := by field_simp
  rw [e, abs_mul, abs_of_pos hr]
  calc eucl x * |G x - c / eucl x| ≤ eucl x * (ε / 2 / eucl x) := by gcongr
    _ = ε / 2 := by field_simp
    _ < ε := by linarith

/-- Back from the filter to `ε`–`R` form. -/
lemma exists_R_of_tendsto {f : Z3 → ℝ} {L : ℝ} (h : Tendsto f far (𝓝 L)) {ε : ℝ} (hε : 0 < ε) :
    ∃ R, ∀ x, BCC x → R ≤ eucl x → |f x - L| ≤ ε := by
  have := (Metric.tendsto_nhds.1 h) ε hε
  unfold far at this
  rw [eventually_inf_principal, eventually_comap, eventually_atTop] at this
  obtain ⟨R, hR⟩ := this
  refine ⟨R, fun x hx hRx => ?_⟩
  have := hR (eucl x) hRx x rfl hx
  rw [Real.dist_eq] at this
  exact this.le

/-- `|x|/|x − s| → 1`. -/
lemma ratio_tendsto {s : Z3} (hs : BCC s) : Tendsto (fun x => eucl x / eucl (x - s)) far (𝓝 1) := by
  have hd : Tendsto (fun x => eucl (x - s)) far atTop := tendsto_eucl_far.comp (tendsto_sub_far hs)
  have h0 : Tendsto (fun x => eucl s / eucl (x - s)) far (𝓝 0) := tendsto_const_nhds.div_atTop hd
  have h1 : Tendsto (fun x => eucl x / eucl (x - s) - 1) far (𝓝 0) := by
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [hd.eventually (eventually_gt_atTop 0)] with x hx
    rw [Real.norm_eq_abs, show eucl x / eucl (x - s) - 1 = (eucl x - eucl (x - s)) / eucl (x - s) by
      field_simp, abs_div, abs_of_pos hx]
    exact div_le_div_of_nonneg_right (eucl_sub_le x s) hx.le
  simpa using h1.add_const 1

/-- A shifted source: `G(x − s)·|x| → c`. -/
lemma G_shift_far (hF : BCCGreenAsymptotics cBCC) {s : Z3} (hs : BCC s) :
    Tendsto (fun x => G (x - s) * eucl x) far (𝓝 cBCC) := by
  have h1 : Tendsto (fun x => G (x - s) * eucl (x - s)) far (𝓝 cBCC) :=
    (F_tendsto hF).comp (tendsto_sub_far hs)
  have h3 := h1.mul (ratio_tendsto hs)
  rw [mul_one] at h3
  refine h3.congr' ?_
  have hd : Tendsto (fun x => eucl (x - s)) far atTop := tendsto_eucl_far.comp (tendsto_sub_far hs)
  filter_upwards [hd.eventually (eventually_gt_atTop 0)] with x hx
  field_simp

/-- **Superposed far field.** For sources on BCC sites, `U(x)·|x| → c·Σ_s Q_s`, whatever the
positions: the limit depends on the sources only through their total. -/
theorem pot_far (hF : BCCGreenAsymptotics cBCC) {S : Finset Z3} (hS : ∀ s ∈ S, BCC s)
    (Q : Z3 → ℝ) : Tendsto (fun x => pot S Q x * eucl x) far (𝓝 (cBCC * ∑ s ∈ S, Q s)) := by
  have := tendsto_finsetSum S (fun s hs => (G_shift_far hF (hS s hs)).const_mul (Q s))
  have e1 : (fun x => pot S Q x * eucl x) = fun x => ∑ s ∈ S, Q s * (G (x - s) * eucl x) := by
    funext x; unfold pot; rw [sum_mul]; exact sum_congr rfl (fun s _ => by ring)
  have e2 : cBCC * ∑ s ∈ S, Q s = ∑ s ∈ S, Q s * cBCC := by
    rw [mul_sum]; exact sum_congr rfl (fun s _ => by ring)
  rw [e1, e2]
  exact this

/-- **Shape independence.** Two source sets with the same total strength have the same far field
to `o(1/|x|)`: `|U(x) − U'(x)| ≤ ε/|x|` far out. -/
theorem shape_independent (hF : BCCGreenAsymptotics cBCC) {S S' : Finset Z3}
    (hS : ∀ s ∈ S, BCC s) (hS' : ∀ s ∈ S', BCC s) (Q Q' : Z3 → ℝ)
    (hsum : ∑ s ∈ S, Q s = ∑ s ∈ S', Q' s) :
    ∀ ε > 0, ∃ R, ∀ x, BCC x → R ≤ eucl x → |pot S Q x - pot S' Q' x| ≤ ε / eucl x := by
  intro ε hε
  have h := (pot_far hF hS Q).sub (pot_far hF hS' Q')
  rw [hsum, sub_self] at h
  obtain ⟨R, hR⟩ := exists_R_of_tendsto h hε
  refine ⟨max R 1, fun x hx hRx => ?_⟩
  have hr : 0 < eucl x := by linarith [le_max_right R 1]
  have := hR x hx (le_trans (le_max_left _ _) hRx)
  rw [sub_zero, ← sub_mul, abs_mul, abs_of_pos hr] at this
  rw [le_div_iff₀ hr]
  exact this

/-- Run 933's far-field algebra, for any nonnegative potential with `U·|x| → M`. -/
theorem rule_far_field {u : Z3 → ℝ} {M : ℝ} (hu0 : ∀ x, 0 ≤ u x) (hM : 0 ≤ M)
    (hlim : ∀ δ > 0, ∃ R, ∀ x, BCC x → R ≤ eucl x → |u x * eucl x - M| ≤ δ) :
    ∀ ε > 0, ∃ R, ∀ x, BCC x → R ≤ eucl x →
      |u x * eucl x - M| ≤ ε ∧
      |Nr (u x) - Nr (M / eucl x)| ≤ ε / eucl x ∧
      |Lr (u x) - Lr (M / eucl x)| ≤ ε / eucl x ∧
      |Nr (u x) - (1 - M / eucl x)| ≤ ε / eucl x ∧
      |Lr (u x) - (1 + M / eucl x)| ≤ ε / eucl x := by
  intro ε hε
  set δ := min (ε / 4) 1 with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) one_pos
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hδε : δ ≤ ε / 4 := min_le_left _ _
  obtain ⟨R0, hR0⟩ := hlim δ hδ0
  refine ⟨max (max R0 1) (max (M + 1) (M ^ 2 / δ)), fun x hx hR => ?_⟩
  set r := eucl x with hr
  have hr1 : 1 ≤ r := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hR
  have hr0 : 0 < r := by linarith
  have hrM : M + 1 ≤ r := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hR
  have hrM2 : M ^ 2 / δ ≤ r := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hR
  have hb : |u x * r - M| ≤ δ := hR0 x hx (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hR)
  set w := u x with hw
  set v := M / r with hv
  have hv0 : 0 ≤ v := div_nonneg hM hr0.le
  have huv : |w - v| ≤ δ / r := by
    rw [le_div_iff₀ hr0]
    have e : (w - v) * r = w * r - M := by rw [hv]; field_simp
    calc |w - v| * r = |(w - v) * r| := by rw [abs_mul, abs_of_pos hr0]
      _ = |w * r - M| := by rw [e]
      _ ≤ δ := hb
  have hv1 : v ≤ 1 := by rw [hv, div_le_one hr0]; linarith
  have hu2 : w ≤ 2 := by
    have : w - v ≤ δ / r := le_trans (le_abs_self _) huv
    have : δ / r ≤ 1 := by rw [div_le_one hr0]; linarith
    linarith
  have hv2 : v ^ 2 ≤ δ / r := by
    rw [hv, div_pow, div_le_div_iff₀ (by positivity) hr0]
    rw [div_le_iff₀ hδ0] at hrM2
    nlinarith
  have hN := Nr_sub_le (hu0 x) hv0
  have hL := Lr_sub_le (hu0 x) hv0 (by linarith)
  rw [← hw] at hN hL
  have hNl := Nr_lin_le hv0
  have hLl := Lr_lin_le (v := v)
  have hδr : δ / r ≤ ε / 4 / r := div_le_div_of_nonneg_right hδε hr0.le
  have hεr : 4 * (ε / 4 / r) = ε / r := by ring
  have hεr0 : 0 ≤ ε / r := by positivity
  refine ⟨le_trans hb (by linarith), by linarith, by linarith, ?_, ?_⟩
  · calc |Nr w - (1 - v)| = |(Nr w - Nr v) + (Nr v - (1 - v))| := by ring_nf
      _ ≤ |Nr w - Nr v| + |Nr v - (1 - v)| := abs_add_le _ _
      _ ≤ ε / r := by linarith
  · calc |Lr w - (1 + v)| = |(Lr w - Lr v) + (Lr v - (1 + v))| := by ring_nf
      _ ≤ |Lr w - Lr v| + |Lr v - (1 + v)| := abs_add_le _ _
      _ ≤ ε / r := by linarith

/-- **Run 934 end theorem: isotropic Schwarzschild far from extended matter.**

Matter: conversion probabilities `0 ≤ k < 1`, zero off a finite set `S` of BCC sites. Named
hypothesis: F only. Then, with `Q_s = 2k_s·avg τ(s)/λ` read off the counts and
`M_total = (2/π)·Σ_s Q_s`:

1. `U = Σ_s Q_s·G(· − s)` (superposition, unique);
2. `Q_s ≥ 0`, and `0 ≤ U < 2` everywhere (no horizon);
3. clock = `N(U)`, ruler = `L(U)` at every cell;
4. far field: `U(x)·|x| → M_total`, and clock and ruler are within `ε/|x|` of isotropic
   Schwarzschild `N(M_total/|x|)`, `L(M_total/|x|)` and of `1 ∓ M_total/|x|`. -/
theorem schwarzschild_extended (hs : BCCSteady k lam τ η) (hlam : 0 < lam) {S : Finset Z3}
    (hSB : ∀ s ∈ S, BCC s) (hk : ∀ x, x ∉ S → k x = 0) (hk0 : ∀ x, 0 ≤ k x) (hk1 : ∀ x, k x < 1)
    {n₀ : ℝ} (hn₀ : 0 < n₀) (hF : BCCGreenAsymptotics cBCC) :
    let Q := srcAt k lam τ
    let M := cBCC * ∑ s ∈ S, Q s
    (∀ x, potential lam τ η x = pot S Q x) ∧
    (∀ s, 0 ≤ Q s) ∧
    (∀ x, 0 ≤ potential lam τ η x ∧ potential lam τ η x < 2) ∧
    (∀ x, clockAt τ η x = Nr (potential lam τ η x) ∧
      rulerAt n₀ τ η x = Lr (potential lam τ η x)) ∧
    (∀ ε > 0, ∃ R, ∀ x, BCC x → R ≤ eucl x →
      |potential lam τ η x * eucl x - M| ≤ ε ∧
      |clockAt τ η x - Nr (M / eucl x)| ≤ ε / eucl x ∧
      |rulerAt n₀ τ η x - Lr (M / eucl x)| ≤ ε / eucl x ∧
      |clockAt τ η x - (1 - M / eucl x)| ≤ ε / eucl x ∧
      |rulerAt n₀ τ η x - (1 + M / eucl x)| ≤ ε / eucl x) := by
  intro Q M
  have hU := superposition hs hlam.ne' hk
  have hQ : ∀ s, 0 ≤ Q s := srcAt_nonneg hs hlam hk0 (fun x => (hk1 x).le)
  have hb := potential_bounds hs hlam hk0 hk1
  have hM : 0 ≤ M := mul_nonneg (by unfold cBCC; positivity) (sum_nonneg (fun s _ => hQ s))
  have hlim : ∀ δ > 0, ∃ R, ∀ x, BCC x → R ≤ eucl x →
      |potential lam τ η x * eucl x - M| ≤ δ := by
    intro δ hδ
    have h := pot_far hF hSB Q
    rw [show (fun x => pot S Q x * eucl x) = fun x => potential lam τ η x * eucl x by
      funext x; rw [hU x]] at h
    exact exists_R_of_tendsto h hδ
  have hfar := rule_far_field (fun x => (hb x).1) hM hlim
  refine ⟨hU, hQ, hb, fun x => ⟨clockAt_eq hs hlam x, rulerAt_eq hs hlam hn₀ x⟩,
    fun ε hε => ?_⟩
  obtain ⟨R, hR⟩ := hfar ε hε
  refine ⟨R, fun x hx hRx => ?_⟩
  rw [clockAt_eq hs hlam x, rulerAt_eq hs hlam hn₀ x]
  exact hR x hx hRx

/-- **The end theorem is not vacuous.** For every nonempty finite set `S` of BCC sites with
`0 < k_s < 1` and every `λ > 0` there is a steady state; its total mass is positive, and the far-field
statement of `schwarzschild_extended` holds for it (given F). -/
theorem extended_not_vacuous {S : Finset Z3} (hne : S.Nonempty) (hSB : ∀ s ∈ S, BCC s)
    {k : Z3 → ℝ} (hk0 : ∀ s ∈ S, 0 < k s) (hk1 : ∀ s ∈ S, k s < 1) (hlam : 0 < lam)
    (hF : BCCGreenAsymptotics cBCC) :
    ∃ τ η : Z3 → ℝ, BCCSteady (kS S k) lam τ η ∧
      0 < cBCC * ∑ s ∈ S, srcAt (kS S k) lam τ s ∧
      ∀ ε > 0, ∃ R, ∀ x, BCC x → R ≤ eucl x →
        |potential lam τ η x * eucl x - cBCC * ∑ s ∈ S, srcAt (kS S k) lam τ s| ≤ ε := by
  obtain ⟨τ, η, hs⟩ := steady_exists (fun s hs => (hk0 s hs).le) (fun s hs => (hk1 s hs).le) lam
  have hk0' := kS_nonneg (fun s hs => (hk0 s hs).le)
  have hk1' := kS_lt hk1
  have hpos : 0 < ∑ s ∈ S, srcAt (kS S k) lam τ s :=
    sum_pos (fun s hs' => srcAt_pos hs hlam hk0' hk1' (by simp [kS, hs', hk0 s hs'])) hne
  refine ⟨τ, η, hs, mul_pos (by unfold cBCC; positivity) hpos, fun ε hε => ?_⟩
  obtain ⟨-, -, -, -, hfar⟩ := schwarzschild_extended (n₀ := 1) hs hlam hSB (fun x hx => kS_off hx)
    hk0' hk1' one_pos hF
  obtain ⟨R, hR⟩ := hfar ε hε
  exact ⟨R, fun x hx hRx => (hR x hx hRx).1⟩

end

end TopDown.Statics.Bodies.ExtendedMatter
