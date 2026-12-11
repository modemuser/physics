import Physics.SpaceTime.ArmPairNet
import Mixed.Bridge.RestOnShifts
import Mixed.Bridge.RestFromDays

/-!
# The rest of the rule at rest, on the twelve-step net of arm pairs

**Records:** CRY-200
**Shows:**
- `G_is_product`: the old `G x` is `sum_n prod_i q n (x i)` (the pin, by `rfl`). `coords_not_independent`: for the twelve steps the coordinates are NOT independent (4 of the twelve have first coordinate nought, 4 have second coordinate nought, none has both nought, while `4 * 4 / 12` is not an integer: independence.
- The twelve as places: `steps12` (twelve `Z3` vectors, `card_steps12`, `mem_steps12`), `emb_toZ3` (the old map `RestOnShifts.emb` of a twelve-step is the lattice's `emb` of the same triple), `steps12_are_arm_pairs` (each is `arm i - arm j` for distinct arms), `shift_step12` (as a shift of the stack each is in the group.
- The infinite net with the twelve steps: `avg12`, `Steady12` (the counts' mean balance, the old `BCCSteady` with `avg12` for `avg`, and the put-in far store).
- `Steady12` on the shifts (`CleanSteady12`, `hopMean12`): `avg_pullback12`, `clean12_to_steady`, `clean12_total`, `clean12_harmonic`: the same transport as `RestOnShifts.clean_to_old`.
- Uniqueness conditional on a Green's function: `P12`, `G12` (the `n`-step probabilities of the twelve-step walk by recursion, and their sum), `G12_poisson` (if every `P12 n x` is summable in `n`, `G12 x - avg12 G12 x = delta_0 x`) and `steady12_eq_QG12` (if also `G12` tends to nought, the potential is `Q * G12`).
**Does not show:**
- arms (`ArmPairNet`), which pairs and why: see `ArmPairNet` (the step stays at right angles to the hub `rOne`: put in). (2) Fair shares: one twelfth each. (3) That a count sits on a shift, and that matter is at the one place `0` with its conversion share `k 0` (as `RestOnShifts`).
**Rests on:** none (mathematics only)
-/

namespace Mixed.Bridge.RestOnArmPairs

open TopDown.Statics.Rule.Defs TopDown.Statics.Rule.PairBridgeFromWalkers TopDown.Statics.Rule.PairEvents TopDown.Statics.Rule.Schwarzschild Physics.SpaceTime Physics.E8 Physics.Tick Physics.Stack TopDown.Statics.Green.GreenFunction TopDown.Statics.Bodies.NewtonPotential
  Mixed.Bridge.RestOnShifts Finset Filter Topology

noncomputable section

/-! ## The twelve as places of `Z3` -/

def toZ3 (p : ℤ × ℤ × ℤ) : Z3 := ![p.1, p.2.1, p.2.2]

def ofZ3 (e : Z3) : ℤ × ℤ × ℤ := (e 0, e 1, e 2)

theorem ofZ3_toZ3 (p : ℤ × ℤ × ℤ) : ofZ3 (toZ3 p) = p := by
  obtain ⟨x, y, z⟩ := p; rfl

theorem toZ3_ofZ3 (e : Z3) : toZ3 (ofZ3 e) = e := by
  funext i; fin_cases i <;> rfl

theorem toZ3_injective : Function.Injective toZ3 := by
  intro p q h
  have := congrArg ofZ3 h
  rwa [ofZ3_toZ3, ofZ3_toZ3] at this

/-- **The twelve steps**, as vectors of `Z3`: two coordinates `+-1`, one nought. -/
def steps12 : Finset Z3 := (Physics.SpaceTime.ArmPairNet.twelve.toFinset).image toZ3

theorem mem_steps12 (e : Z3) : e ∈ steps12 ↔ Physics.SpaceTime.ArmPairNet.Step12 (ofZ3 e) := by
  unfold steps12
  rw [Finset.mem_image]
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [ofZ3_toZ3]
    exact (Physics.SpaceTime.ArmPairNet.mem_twelve_iff p).1 (List.mem_toFinset.1 hp)
  · intro h
    exact ⟨ofZ3 e, List.mem_toFinset.2 ((Physics.SpaceTime.ArmPairNet.mem_twelve_iff _).2 h),
      toZ3_ofZ3 e⟩

theorem card_steps12 : steps12.card = 12 := by
  unfold steps12
  rw [Finset.card_image_of_injective _ toZ3_injective,
    List.toFinset_card_of_nodup Physics.SpaceTime.ArmPairNet.twelve_nodup]
  rfl

/-- The old map of a twelve-step is the crystal's `emb` of the same triple. -/
theorem emb_toZ3 (p : ℤ × ℤ × ℤ) : emb (toZ3 p) = Physics.Tick.HopAndDay.emb p := by
  obtain ⟨x, y, z⟩ := p
  rfl

theorem steps12_are_arm_pairs {e : Z3} (h : e ∈ steps12) :
    ∃ i j : Fin 4, i ≠ j ∧ emb e = Physics.SpaceTime.ArmPairNet.arm i - Physics.SpaceTime.ArmPairNet.arm j := by
  obtain ⟨i, j, hij, he⟩ := (Physics.SpaceTime.ArmPairNet.twelve_are_arm_pairs _).1 ((mem_steps12 e).1 h)
  refine ⟨i, j, hij, ?_⟩
  have := emb_toZ3 (ofZ3 e)
  rw [toZ3_ofZ3] at this
  rw [this]; exact he

/-- **Each of the twelve, as a shift of the stack, is in the group of the nine mirrors**: two arm
shifts. -/
theorem shift_step12 {e : Z3} (h : e ∈ steps12) : Nine.InGroup (Nine.shiftBy (emb e)) := by
  obtain ⟨i, j, -, he⟩ := steps12_are_arm_pairs h
  have hi := Nine.shift_in_group _ (Physics.SpaceTime.ArmPairNet.arm_root i)
  have hj := Nine.shift_in_group _
    (root_pm (Or.inr rfl : (-1 : ℤ) = 1 ∨ (-1 : ℤ) = -1)
      (Nine.root_norm_two _ (Physics.SpaceTime.ArmPairNet.arm_root j)))
  have := inGroup_add hi hj
  rw [he, sub_eq_add_neg]
  simpa only [neg_smul, one_smul] using this

/-- The shift by a twelve-step does not move the hub's roots (as `rOne_fixed` for the eight). -/
theorem pair_emb_one12 (e : Z3) : Physics.E8.FirstFiveStoreys.pair Mixed.Bridge.FourIsAChi.rOne (emb e) = 0 :=
  pair_emb_one e

/-! ## The pin: `G` is a product of three one-dimensional walks -/

theorem G_is_product (x : Z3) : G x = ∑' n : ℕ, ∏ i, q n (x i) := rfl

/-- The eight steps, as triples. -/
def eight : List (ℤ × ℤ × ℤ) :=
  [(1, 1, 1), (1, 1, -1), (1, -1, 1), (1, -1, -1), (-1, 1, 1), (-1, 1, -1), (-1, -1, 1),
   (-1, -1, -1)]

/-- **The product trick is not available for the twelve.** 4 of the twelve have first coordinate
nought, 4 have second coordinate nought, and none has both: independent coordinates would need
`card both * 12 = card first * card second`. -/
theorem coords_not_independent :
    (Physics.SpaceTime.ArmPairNet.twelve.filter (fun p => p.1 = 0)).length = 4 ∧
    (Physics.SpaceTime.ArmPairNet.twelve.filter (fun p => p.2.1 = 0)).length = 4 ∧
    (Physics.SpaceTime.ArmPairNet.twelve.filter (fun p => p.1 = 0 ∧ p.2.1 = 0)).length = 0 ∧
    (0 : ℕ) * 12 ≠ 4 * 4 := by
  unfold Physics.SpaceTime.ArmPairNet.twelve
  decide

/-- For the eight steps the coordinates ARE independent (the reason `Pn` is a product). -/
theorem eight_independent :
    (eight.filter (fun p => p.1 = 1)).length = 4 ∧
    (eight.filter (fun p => p.2.1 = 1)).length = 4 ∧
    (eight.filter (fun p => p.1 = 1 ∧ p.2.1 = 1)).length = 2 ∧
    (2 : ℕ) * 8 = 4 * 4 := by
  unfold eight
  decide

/-! ## The infinite net with the twelve steps -/

/-- The mean over the twelve neighbours (the type-blind hop). -/
def avg12 (f : Z3 → ℝ) (x : Z3) : ℝ := (∑ e ∈ steps12, f (x + e)) / 12

lemma avg12_add (f g : Z3 → ℝ) (x : Z3) : avg12 (fun y => f y + g y) x = avg12 f x + avg12 g x := by
  unfold avg12; rw [sum_add_distrib]; ring

lemma avg12_sub (f g : Z3 → ℝ) (x : Z3) : avg12 (fun y => f y - g y) x = avg12 f x - avg12 g x := by
  unfold avg12; rw [sum_sub_distrib]; ring

lemma avg12_smul (c : ℝ) (f : Z3 → ℝ) (x : Z3) : avg12 (fun y => c * f y) x = c * avg12 f x := by
  unfold avg12; rw [← mul_sum]; ring

lemma avg12_const (c : ℝ) (x : Z3) : avg12 (fun _ => c) x = c := by
  unfold avg12; rw [sum_const, card_steps12]; simp

/-- **Put in (a reading).** The steady counts with the twelve-step hop: `BCCSteady` with `avg12`. -/
structure Steady12 (k : Z3 → ℝ) (lam : ℝ) (τ η : Z3 → ℝ) : Prop where
  ticks : ∀ x, τ x = (1 - k x) * avg12 τ x
  heat : ∀ x, η x = avg12 η x + k x * avg12 τ x
  far_ticks : Tendsto τ cofinite (𝓝 lam)
  far_heat : Tendsto η cofinite (𝓝 lam)

/-- At a point where `|f|` is maximal and `f` equals its twelve-neighbour mean, every neighbour has
the same value. (The proof of `eq_of_max` with twelve for eight.) -/
lemma eq_of_max12 {f : Z3 → ℝ} {x : Z3} (hx : f x = avg12 f x) (hmax : ∀ y, |f y| ≤ |f x|) :
    ∀ e ∈ steps12, f (x + e) = f x := by
  unfold avg12 at hx
  have hsum : ∑ e ∈ steps12, (f x - f (x + e)) = 0 := by
    rw [sum_sub_distrib, sum_const, card_steps12, nsmul_eq_mul]; push_cast; linarith
  have hsum' : ∑ e ∈ steps12, (f (x + e) - f x) = 0 := by
    rw [sum_sub_distrib, sum_const, card_steps12, nsmul_eq_mul]; push_cast; linarith
  rcases le_total 0 (f x) with h | h
  · have hnn : ∀ e ∈ steps12, 0 ≤ f x - f (x + e) := fun e _ => by
      have := hmax (x + e); rw [abs_of_nonneg h] at this; linarith [le_abs_self (f (x + e))]
    intro e he
    have := (sum_eq_zero_iff_of_nonneg hnn).mp hsum e he
    linarith
  · have hnp : ∀ e ∈ steps12, 0 ≤ f (x + e) - f x := fun e _ => by
      have := hmax (x + e); rw [abs_of_nonpos h] at this; linarith [neg_abs_le (f (x + e))]
    intro e he
    have := (sum_eq_zero_iff_of_nonneg hnp).mp hsum' e he
    linarith

/-- The step `(1,1,0)`, in `steps12`. -/
def one12 : Z3 := ![1, 1, 0]

lemma one12_mem : one12 ∈ steps12 := by
  rw [mem_steps12]
  simp [Physics.SpaceTime.ArmPairNet.Step12, ofZ3, one12]

/-- **Maximum principle on the infinite twelve-step net.** A function equal to its twelve-neighbour
mean everywhere and tending to `0` at infinity is `0`. (Slide the maximum of `|f|` along
`(1,1,0)`.) -/
theorem harmonic_tendsto_zero12 {f : Z3 → ℝ} (hf : ∀ x, f x = avg12 f x)
    (hlim : Tendsto f cofinite (𝓝 0)) : ∀ x, f x = 0 := by
  by_contra hne
  push Not at hne
  obtain ⟨x0, hx0⟩ := hne
  have hm0 : 0 < |f x0| := abs_pos.mpr hx0
  have hev : ∀ᶠ y in cofinite, |f y| < |f x0| :=
    (tendsto_order.1 (by simpa using hlim.abs)).2 _ hm0
  have hS : {y | |f x0| ≤ |f y|}.Finite := by
    refine (eventually_cofinite.1 hev).subset (fun y hy => ?_)
    simp only [Set.mem_ofPred_eq, not_lt] at hy ⊢
    exact hy
  obtain ⟨xm, hxmS, hxm⟩ := hS.toFinset.exists_max_image (fun y => |f y|)
    ⟨x0, by simp⟩
  simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hxmS hxm
  have hmax : ∀ y, |f y| ≤ |f xm| := fun y => by
    by_cases hy : |f x0| ≤ |f y|
    · exact hxm y hy
    · push Not at hy; linarith
  have hline : ∀ n : ℕ, f (xm + n • one12) = f xm := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hmax' : ∀ y, |f y| ≤ |f (xm + n • one12)| := by rw [ih]; exact hmax
      have := eq_of_max12 (hf _) hmax' one12 one12_mem
      rw [succ_nsmul, ← add_assoc, this, ih]
  have hinj : Function.Injective (fun n : ℕ => xm + n • one12) := by
    intro a b hab
    have := congrFun hab 0
    simp [one12] at this
    exact_mod_cast this
  have hfin : ((fun n : ℕ => xm + n • one12) ⁻¹' {y | |f x0| ≤ |f y|}).Finite :=
    hS.preimage hinj.injOn
  have huniv : ((fun n : ℕ => xm + n • one12) ⁻¹' {y | |f x0| ≤ |f y|}) = Set.univ := by
    ext n
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    rw [hline n]
    exact hxmS
  rw [huniv] at hfin
  exact Set.infinite_univ hfin

variable {k : Z3 → ℝ} {lam : ℝ} {τ η : Z3 → ℝ}

/-- **One κ on the twelve-step net.** Ticks plus heat is `2 lam` at every place, whatever the
matter. -/
theorem steady12_total (hs : Steady12 k lam τ η) : ∀ x, τ x + η x = 2 * lam := by
  have hz := harmonic_tendsto_zero12 (f := fun y => τ y + η y - 2 * lam)
    (fun x => by
      rw [avg12_sub, avg12_add, avg12_const]
      have := balance_sum (hs.ticks x) (hs.heat x)
      linarith)
    (by
      have := (hs.far_ticks.add hs.far_heat).sub_const (2 * lam)
      rwa [show lam + lam - 2 * lam = 0 by ring] at this)
  intro x
  have := hz x
  linarith

lemma avg12_potential (x : Z3) :
    avg12 (potential lam τ η) x = (avg12 η x - avg12 τ x) / lam := by
  unfold avg12 potential
  rw [← sum_div, sum_sub_distrib]
  ring

/-- **Harmonic off matter.** Off matter, the potential equals the mean of its twelve neighbours. -/
theorem steady12_harmonic (hs : Steady12 k lam τ η) {x : Z3} (hk : k x = 0) :
    potential lam τ η x = avg12 (potential lam τ η) x := by
  have h := balance_diff (hs.ticks x) (hs.heat x)
  rw [hk] at h
  rw [avg12_potential]
  unfold potential
  congr 1
  linarith

/-- The source strength read off the counts, with the twelve-step hop. -/
def source12 (k : Z3 → ℝ) (lam : ℝ) (τ : Z3 → ℝ) : ℝ := 2 * k 0 * avg12 τ 0 / lam

/-- **Poisson at the source.** -/
theorem steady12_source (hs : Steady12 k lam τ η) (hlam : lam ≠ 0) :
    potential lam τ η 0 - avg12 (potential lam τ η) 0 = source12 k lam τ := by
  have h := balance_diff (hs.ticks 0) (hs.heat 0)
  rw [avg12_potential]
  unfold potential source12
  field_simp
  linarith

/-- The potential tends to nought at infinity. -/
theorem steady12_potential_tendsto (hs : Steady12 k lam τ η) :
    Tendsto (potential lam τ η) cofinite (𝓝 0) := by
  have := (hs.far_heat.sub hs.far_ticks).div_const lam
  rw [sub_self, zero_div] at this
  exact this

/-! ## The counts on the shifts -/

/-- The mean of a count over the twelve neighbour shifts `β + emb e`. -/
def hopMean12 (f : (Fin 8 → ℤ) → ℝ) (β : Fin 8 → ℤ) : ℝ :=
  (∑ e ∈ steps12, f (β + emb e)) / 12

theorem avg_pullback12 (f : (Fin 8 → ℤ) → ℝ) (x : Z3) :
    avg12 (fun y => f (emb y)) x = hopMean12 f (emb x) := by
  unfold avg12 hopMean12
  congr 1
  exact Finset.sum_congr rfl (fun e _ => by show f (emb (x + e)) = f (emb x + emb e); rw [emb_add])

/-- **Put in (a reading).** `CleanSteady` with the twelve-step hop. -/
structure CleanSteady12 (k : Z3 → ℝ) (lam : ℝ) (τ η : (Fin 8 → ℤ) → ℝ) : Prop where
  ticks : ∀ x, τ (emb x) = (1 - k x) * hopMean12 τ (emb x)
  heat : ∀ x, η (emb x) = hopMean12 η (emb x) + k x * hopMean12 τ (emb x)
  far_ticks : Tendsto (fun x => τ (emb x)) cofinite (𝓝 lam)
  far_heat : Tendsto (fun x => η (emb x)) cofinite (𝓝 lam)

/-- **The transport**: counts steady on the shifts are the twelve-step steady counts on `Z3`. -/
theorem clean12_to_steady {τ η : (Fin 8 → ℤ) → ℝ} (hs : CleanSteady12 k lam τ η) :
    Steady12 k lam (fun x => τ (emb x)) (fun x => η (emb x)) where
  ticks x := by have := hs.ticks x; rw [avg_pullback12]; exact this
  heat x := by have := hs.heat x; rw [avg_pullback12, avg_pullback12]; exact this
  far_ticks := hs.far_ticks
  far_heat := hs.far_heat

theorem clean12_total {τ η : (Fin 8 → ℤ) → ℝ} (hs : CleanSteady12 k lam τ η) :
    ∀ x, τ (emb x) + η (emb x) = 2 * lam :=
  steady12_total (clean12_to_steady hs)

theorem clean12_harmonic {τ η : (Fin 8 → ℤ) → ℝ} (hs : CleanSteady12 k lam τ η) {x : Z3}
    (hk : k x = 0) : U lam τ η (emb x) = hopMean12 (U lam τ η) (emb x) := by
  have h := steady12_harmonic (clean12_to_steady hs) hk
  have e : avg12 (potential lam (fun x => τ (emb x)) (fun x => η (emb x))) x
      = hopMean12 (U lam τ η) (emb x) := avg_pullback12 (U lam τ η) x
  rw [e] at h
  exact h

/-! ## A Green's function of the twelve-step walk, conditional -/

/-- The `n`-step probabilities of the twelve-step walk from the origin, by recursion. -/
def P12 : ℕ → Z3 → ℝ
  | 0 => fun x => if x = 0 then 1 else 0
  | n + 1 => fun x => avg12 (P12 n) x

/-- The sum of the probabilities over `n`, the Green's function of the twelve-step walk (a number
only if the series converges; `tsum` is nought otherwise). -/
def G12 (x : Z3) : ℝ := ∑' n, P12 n x

/-- **Poisson, given summability** (the proof of `G_eq`): `G12 x - avg12 G12 x = delta_0 x`. The
summability is NOT proved. -/
theorem P12_zero (x : Z3) : P12 0 x = if x = 0 then 1 else 0 := rfl

theorem P12_succ (n : ℕ) (x : Z3) : P12 (n + 1) x = avg12 (P12 n) x := rfl

theorem G12_poisson (hsum : ∀ x, Summable (fun n => P12 n x)) (x : Z3) :
    G12 x - avg12 G12 x = if x = 0 then 1 else 0 := by
  have h : G12 x = (if x = 0 then 1 else 0) + avg12 G12 x := by
    unfold G12
    rw [(hsum x).tsum_eq_zero_add, P12_zero]
    congr 1
    simp only [P12_succ]
    unfold avg12
    rw [tsum_div_const, Summable.tsum_finsetSum (fun e _ => hsum (x + e))]
  linarith

/-- **Uniqueness, given a Green's function.** If `G12` is summable at every place and tends to
nought, a twelve-step steady potential with matter at the one place `0` is `Q * G12`. -/
theorem steady12_eq_QG12 (hs : Steady12 k lam τ η) (hlam : lam ≠ 0)
    (hk : ∀ x, x ≠ 0 → k x = 0) (hsum : ∀ x, Summable (fun n => P12 n x))
    (hG0 : Tendsto G12 cofinite (𝓝 0)) :
    ∀ x, potential lam τ η x = source12 k lam τ * G12 x := by
  have hd := harmonic_tendsto_zero12
    (f := fun y => potential lam τ η y - source12 k lam τ * G12 y) (fun x => by
      rw [avg12_sub, avg12_smul]
      have hg := G12_poisson hsum x
      by_cases hx : x = 0
      · subst hx; rw [ite_eq_left rfl] at hg
        have : source12 k lam τ * G12 0 - source12 k lam τ * avg12 G12 0 = source12 k lam τ := by
          rw [← mul_sub, hg, mul_one]
        have h0 := steady12_source hs hlam
        linarith
      · rw [ite_eq_right hx] at hg
        have := steady12_harmonic hs (hk x hx)
        have : source12 k lam τ * G12 x - source12 k lam τ * avg12 G12 x = 0 := by
          rw [← mul_sub, hg, mul_zero]
        linarith)
    (by simpa using (steady12_potential_tendsto hs).sub (hG0.const_mul (source12 k lam τ)))
  intro x
  have := hd x
  linarith

end

end Mixed.Bridge.RestOnArmPairs
