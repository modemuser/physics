import TopDown.Quantum.BornRace

/-!
# The memoryless race exists (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** QUA-026
**Shows:**
- Formalises top-down statements including w0_nonneg, wν_nonneg, sum_ofReal_eq_one, w0_sum, wν_sum, pmf_real.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

set_option warn.classDefReducibility false

namespace TopDown.Quantum.RaceExists
open TopDown.Statics.Rule.Schwarzschild TopDown.Statics.Rule.Defs TopDown.Quantum.BornRace TopDown.Statics.Rule.MergeFactor TopDown.Statics.Rule.TypeBlindWalkers TopDown.Statics.Rule.PairEvents TopDown.Statics.Rule.PairBridgeFromWalkers

open MeasureTheory ProbabilityTheory Finset Filter

noncomputable section

/-! ## 1. One walker: laws on the four states -/

/-- The stationary law of a walker's state `(inCell, heat)`: outside tick `1/4`, outside heat `1/4`,
in-cell tick `1/12`, in-cell heat `5/12`. -/
def w0 : Bool × Bool → ℝ
  | (false, _) => 1 / 4
  | (true, false) => 1 / 12
  | (true, true) => 5 / 12

/-- The innovation law: uniform on the four values `(lands in cell?, coin)`. -/
def wν : Bool × Bool → ℝ := fun _ => 1 / 4

lemma w0_nonneg : ∀ z, 0 ≤ w0 z := by rintro ⟨_ | _, _ | _⟩ <;> norm_num [w0]

lemma wν_nonneg : ∀ z, 0 ≤ wν z := fun _ => by norm_num [wν]

lemma sum_ofReal_eq_one (w : Bool × Bool → ℝ) (h0 : ∀ z, 0 ≤ w z) (h1 : ∑ z, w z = 1) :
    ∑ z, ENNReal.ofReal (w z) = 1 := by
  rw [← ENNReal.ofReal_sum_of_nonneg (fun z _ => h0 z), h1, ENNReal.ofReal_one]

lemma w0_sum : ∑ z, w0 z = 1 := by simp [Fintype.sum_prod_type, w0]; norm_num

lemma wν_sum : ∑ z, wν z = 1 := by norm_num [Fintype.sum_prod_type, wν]

/-- Stationary law as a probability mass function. -/
def p0 : PMF (Bool × Bool) :=
  PMF.ofFintype (fun z => ENNReal.ofReal (w0 z)) (sum_ofReal_eq_one w0 w0_nonneg w0_sum)

/-- Innovation law as a probability mass function. -/
def pν : PMF (Bool × Bool) :=
  PMF.ofFintype (fun z => ENNReal.ofReal (wν z)) (sum_ofReal_eq_one wν wν_nonneg wν_sum)

lemma pmf_real (w : Bool × Bool → ℝ) (h0 : ∀ z, 0 ≤ w z) (h1 : ∑ z, w z = 1)
    (s : Set (Bool × Bool)) :
    ((PMF.ofFintype (fun z => ENNReal.ofReal (w z)) (sum_ofReal_eq_one w h0 h1)).toMeasure s).toReal =
      ∑ z, s.indicator w z := by
  classical
  rw [PMF.toMeasure_apply_fintype, ENNReal.toReal_sum (fun z _ => ?_)]
  · refine Finset.sum_congr rfl (fun z _ => ?_)
    by_cases hz : z ∈ s
    · simp [Set.indicator_of_mem hz, PMF.ofFintype_apply, ENNReal.toReal_ofReal (h0 z)]
    · simp [Set.indicator_of_notMem hz]
  · by_cases hz : z ∈ s
    · simp [Set.indicator_of_mem hz, PMF.ofFintype_apply]
    · simp [Set.indicator_of_notMem hz]

/-- The law of step `t`'s coordinate: the stationary state at `0`, an innovation afterwards. -/
def stepLaw : ℕ → Measure (Bool × Bool)
  | 0 => p0.toMeasure
  | _ + 1 => pν.toMeasure

instance stepLaw_prob (t : ℕ) : IsProbabilityMeasure (stepLaw t) := by
  cases t <;> simp only [stepLaw] <;> infer_instance

/-- The state update: land in `x'`; in the cell the coin may turn a tick into heat, heat stays;
outside, the coin is the redrawn type. This is `clock205` with `k = 1/2`. -/
def upd (z ξ : Bool × Bool) : Bool × Bool := (ξ.1, if ξ.1 then (z.2 || ξ.2) else ξ.2)

/-- A walker's state at step `t`, read off its innovation sequence `ξ`. -/
def pstate (ξ : ℕ → Bool × Bool) : ℕ → Bool × Bool
  | 0 => ξ 0
  | t + 1 => upd (pstate ξ t) (ξ (t + 1))

lemma pstate_succ_fst (ξ : ℕ → Bool × Bool) (t : ℕ) : (pstate ξ (t + 1)).1 = (ξ (t + 1)).1 := rfl

/-- **One walker's path measure.** An infinite product (`Measure.infinitePi`). -/
def pathμ : Measure (ℕ → Bool × Bool) := Measure.infinitePi stepLaw

instance : IsProbabilityMeasure pathμ := by unfold pathμ; infer_instance

/-! ## 2. Past and future are independent -/

/-- Information in coordinate `j`. -/
def coordσ (j : ℕ) : MeasurableSpace (ℕ → Bool × Bool) :=
  MeasurableSpace.comap (fun ξ => ξ j) inferInstance

/-- Information in coordinates `≤ t`. -/
def pastσ (t : ℕ) : MeasurableSpace (ℕ → Bool × Bool) := ⨆ j ∈ Set.Iic t, coordσ j

/-- Information in coordinates `> t`. -/
def futσ (t : ℕ) : MeasurableSpace (ℕ → Bool × Bool) := ⨆ j ∈ Set.Ioi t, coordσ j

lemma coordσ_le (j : ℕ) : coordσ j ≤ MeasurableSpace.pi := (measurable_pi_apply j).comap_le

lemma iIndep_coord : iIndep coordσ pathμ := by
  have := iIndepFun_infinitePi (P := stepLaw) (X := fun _ x => x) (fun _ => measurable_id)
  exact (iIndepFun_iff_iIndep _ _ _).mp this

/-- Past and future of the innovation sequence are independent. *Textbook.* -/
lemma indep_past_fut (t : ℕ) : Indep (pastσ t) (futσ t) pathμ :=
  indep_iSup_of_disjoint coordσ_le iIndep_coord (Set.Iic_disjoint_Ioi le_rfl)

lemma pastσ_mono {t t' : ℕ} (h : t ≤ t') : pastσ t ≤ pastσ t' :=
  biSup_mono (fun _ hj => Set.mem_Iic.mpr (le_trans (Set.mem_Iic.mp hj) h))

lemma pastσ_le (t : ℕ) : pastσ t ≤ MeasurableSpace.pi := iSup₂_le (fun j _ => coordσ_le j)

lemma coord_meas_past {j t : ℕ} (h : j ≤ t) :
    Measurable[pastσ t] (fun ξ : ℕ → Bool × Bool => ξ j) :=
  (comap_measurable (fun ξ : ℕ → Bool × Bool => ξ j)).mono
    (le_iSup₂ (f := fun j (_ : j ∈ Set.Iic t) => coordσ j) j (Set.mem_Iic.mpr h)) le_rfl

lemma coord_set_fut {j t : ℕ} (h : t < j) (T : Set (Bool × Bool)) :
    MeasurableSet[futσ t] {ξ : ℕ → Bool × Bool | ξ j ∈ T} :=
  le_iSup₂ (f := fun j (_ : j ∈ Set.Ioi t) => coordσ j) j (Set.mem_Ioi.mpr h) _
    ⟨T, (Set.toFinite T).measurableSet, rfl⟩

lemma coord_set_past {j t : ℕ} (h : j ≤ t) (T : Set (Bool × Bool)) :
    MeasurableSet[pastσ t] {ξ : ℕ → Bool × Bool | ξ j ∈ T} :=
  coord_meas_past h (Set.toFinite T).measurableSet

/-- The state at step `t` is determined by the past `≤ t`. -/
lemma pstate_meas : ∀ t, Measurable[pastσ t] (fun ξ : ℕ → Bool × Bool => pstate ξ t)
  | 0 => coord_meas_past le_rfl
  | t + 1 => (measurable_of_finite (Function.uncurry upd)).comp
      (((pstate_meas t).mono (pastσ_mono (Nat.le_succ t)) le_rfl).prodMk (coord_meas_past le_rfl))

lemma path_coord (j : ℕ) (T : Set (Bool × Bool)) :
    pathμ {ξ | ξ j ∈ T} = stepLaw j T := by
  have h := Measure.infinitePi_pi (μ := stepLaw) (s := {j}) (t := fun _ => T)
    (fun _ _ => (Set.toFinite T).measurableSet)
  have hset : Set.pi (({j} : Finset ℕ) : Set ℕ) (fun _ => T) = {ξ | ξ j ∈ T} := by
    ext ξ; simp
  rw [hset] at h
  rw [pathμ, h, Finset.prod_singleton]

lemma pν_fst (b : Bool) : (pν.toMeasure {x | x.1 = b}).toReal = 1 / 2 := by
  rw [pν, pmf_real wν wν_nonneg wν_sum]
  cases b <;> simp [Fintype.sum_prod_type, wν, Set.indicator] <;> norm_num

/-- **The state law is stationary**: at every step the walker's state has law `w0`.
*Known but our reading* (finite check of invariance). -/
lemma marginal (t : ℕ) (z : Bool × Bool) : pathμ.real {ξ | pstate ξ t = z} = w0 z := by
  classical
  induction t generalizing z with
  | zero =>
    have hset : {ξ : ℕ → Bool × Bool | pstate ξ 0 = z} = {ξ | ξ 0 ∈ ({z} : Set (Bool × Bool))} := by
      ext ξ; simp [pstate]
    rw [measureReal_def, hset, path_coord]
    simp only [stepLaw, p0]
    rw [pmf_real w0 w0_nonneg w0_sum]
    simp [Set.indicator]
  | succ t ih =>
    let A : Bool × Bool → Set (ℕ → Bool × Bool) := fun z' => {ξ | pstate ξ t = z'}
    let B : Bool × Bool → Set (ℕ → Bool × Bool) := fun z' => {ξ | ξ (t + 1) ∈ {x | upd z' x = z}}
    have hdec : {ξ : ℕ → Bool × Bool | pstate ξ (t + 1) = z} =
        ⋃ z' ∈ (univ : Finset (Bool × Bool)), (A z' ∩ B z') := by
      ext ξ; simp [A, B, pstate]
    have hA : ∀ z', MeasurableSet[pastσ t] (A z') := fun z' =>
      pstate_meas t (measurableSet_singleton z')
    have hB : ∀ z', MeasurableSet[futσ t] (B z') := fun z' =>
      coord_set_fut (Nat.lt_succ_self t) _
    have hdisj : Set.PairwiseDisjoint (↑(univ : Finset (Bool × Bool))) (fun z' => A z' ∩ B z') := by
      intro z1 _ z2 _ hne
      refine Set.disjoint_left.mpr (fun ξ h1 h2 => hne ?_)
      exact h1.1.symm.trans h2.1
    have hfut_le : futσ t ≤ MeasurableSpace.pi := iSup₂_le (fun j _ => coordσ_le j)
    rw [hdec, measureReal_biUnion_finset hdisj
      (fun z' _ => (pastσ_le t _ (hA z')).inter (hfut_le _ (hB z')))]
    · have hprod : ∀ z', pathμ.real (A z' ∩ B z') = w0 z' * (1 / 4 * ∑ x : Bool × Bool,
          if upd z' x = z then 1 else 0) := by
        intro z'
        rw [measureReal_def, (Indep_iff _ _ _).mp (indep_past_fut t) _ _ (hA z') (hB z'),
          ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def, ih z', measureReal_def,
          path_coord]
        simp only [stepLaw, pν]
        rw [pmf_real wν wν_nonneg wν_sum]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        by_cases h : upd z' x = z
        · simp [Set.indicator, h, wν]
        · simp [Set.indicator, h]
      simp_rw [hprod]
      rcases z with ⟨_ | _, _ | _⟩ <;>
        simp only [Fintype.sum_prod_type, Fintype.sum_bool, upd, w0, Bool.or_true, Bool.or_false,
          Prod.mk.injEq] <;> norm_num

/-- **Window law for one walker.** State `(b0, y)` at step `s` and positions `g 0, …, g (m−1)` at
steps `s+1, …, s+m` have probability `w0 (b0, y) · (1/2)^m`. -/
lemma window_path (s : ℕ) (b0 y : Bool) (g : ℕ → Bool) : ∀ m : ℕ,
    pathμ.real {ξ | pstate ξ s = (b0, y) ∧ ∀ i < m, (ξ (s + i + 1)).1 = g i} =
      w0 (b0, y) * (1 / 2) ^ m
  | 0 => by
    have : {ξ : ℕ → Bool × Bool | pstate ξ s = (b0, y) ∧ ∀ i < 0, (ξ (s + i + 1)).1 = g i} =
        {ξ | pstate ξ s = (b0, y)} := by ext ξ; simp
    rw [this, marginal]; ring
  | m + 1 => by
    classical
    let E : Set (ℕ → Bool × Bool) := {ξ | pstate ξ s = (b0, y) ∧ ∀ i < m, (ξ (s + i + 1)).1 = g i}
    let F : Set (ℕ → Bool × Bool) := {ξ | ξ (s + m + 1) ∈ {x | x.1 = g m}}
    have hset : {ξ : ℕ → Bool × Bool | pstate ξ s = (b0, y) ∧
        ∀ i < m + 1, (ξ (s + i + 1)).1 = g i} = E ∩ F := by
      ext ξ
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, E, F]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h1, fun i hi => h2 i (Nat.lt_succ_of_lt hi)⟩, h2 m (Nat.lt_succ_self m)⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩
        refine ⟨h1, fun i hi => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
        · exact h2 i hi
        · exact h3
    have hE : MeasurableSet[pastσ (s + m)] E := by
      have : E = {ξ | pstate ξ s = (b0, y)} ∩
          ⋂ i ∈ Finset.range m, {ξ | ξ (s + i + 1) ∈ {x : Bool × Bool | x.1 = g i}} := by
        ext ξ; simp [E]
      rw [this]
      refine MeasurableSet.inter ?_ (Finset.measurableSet_biInter _ (fun i hi => ?_))
      · exact (pstate_meas s).mono (pastσ_mono (Nat.le_add_right s m)) le_rfl
          (measurableSet_singleton _)
      · exact coord_set_past (by simp at hi; omega) _
    have hF : MeasurableSet[futσ (s + m)] F := coord_set_fut (Nat.lt_succ_self _) _
    rw [hset, measureReal_def, (Indep_iff _ _ _).mp (indep_past_fut (s + m)) _ _ hE hF,
      ENNReal.toReal_mul, ← measureReal_def, window_path s b0 y g m, path_coord]
    simp only [stepLaw]
    rw [pν_fst, pow_succ]
    ring


/-- The window event of `window_path` is an event. -/
lemma window_set_meas (s : ℕ) (b0 y : Bool) (g : ℕ → Bool) (m : ℕ) :
    MeasurableSet {ξ : ℕ → Bool × Bool | pstate ξ s = (b0, y) ∧ ∀ i < m, (ξ (s + i + 1)).1 = g i} := by
  have : {ξ : ℕ → Bool × Bool | pstate ξ s = (b0, y) ∧ ∀ i < m, (ξ (s + i + 1)).1 = g i} =
      {ξ | pstate ξ s = (b0, y)} ∩
        ⋂ i ∈ Finset.range m, {ξ | ξ (s + i + 1) ∈ {x : Bool × Bool | x.1 = g i}} := by
    ext ξ; simp
  rw [this]
  refine MeasurableSet.inter ?_ (Finset.measurableSet_biInter _ (fun i _ => ?_))
  · exact pastσ_le s _ (pstate_meas s (measurableSet_singleton _))
  · exact pastσ_le _ _ (coord_set_past (le_refl (s + i + 1)) _)

/-! ## 3. Two walkers: the race hypotheses hold -/

/-- Sample space: the innovation sequences of two walkers. -/
abbrev Ω904 := Fin 2 → ℕ → Bool × Bool

/-- The two walkers are independent: a finite product of path measures. -/
def exμ : Measure Ω904 := Measure.pi (fun _ : Fin 2 => pathμ)

instance : IsProbabilityMeasure exμ := by unfold exμ; infer_instance

/-- `true` ↦ in the cell (`some ()`), `false` ↦ outside (`none`). -/
def enc (b : Bool) : Option Unit := if b then some () else none

lemma enc_eq_iff (b : Bool) (o : Option Unit) : enc b = o ↔ b = o.isSome := by
  cases b <;> rcases o with _ | ⟨⟨⟩⟩ <;> simp [enc]

/-- Position of walker `w` at step `t`. -/
def exPos (t : ℕ) (w : Fin 2) (ω : Ω904) : Option Unit := enc (pstate (ω w) t).1

/-- Type of walker `w` at step `t` (`true` = heat). -/
def exTyp (t : ℕ) (w : Fin 2) (ω : Ω904) : Bool := (pstate (ω w) t).2

/-- The race law on (cell or outside) × (tick or heat). -/
def exπ (o : Option Unit) (y : Bool) : ℝ := w0 (o.isSome, y)

/-- Lattice: one cell. Stay probability `1/2`, reservoir weight `1/2`, mark probability `1/2`,
ticks `1/3`, heat `5/3` (reservoir density `λ = 1`). -/
def exPw : Unit → Unit → ℝ := fun _ _ => 1 / 2
def exb : Unit → ℝ := fun _ => 1 / 2
def exk : Unit → ℝ := fun _ => 1 / 2
def exτ : Unit → ℝ := fun _ => 1 / 3
def exη : Unit → ℝ := fun _ => 5 / 3

lemma hop_half : ∀ a b, hop205 exPw exb 1 a b = 1 / 2 := by
  rintro (_ | ⟨⟨⟩⟩) (_ | ⟨⟨⟩⟩) <;> simp [hop205, exPw, exb] <;> norm_num

lemma pathWeight_const {S : Type*} (Q : S → S → ℝ) (q : ℝ) (hQ : ∀ a b, Q a b = q) :
    ∀ (l : List S) (x : S), pathWeight Q x l = q ^ l.length
  | [], _ => by simp [pathWeight]
  | x' :: l, x => by
    simp only [pathWeight, hQ, pathWeight_const Q q hQ l x', List.length_cons, pow_succ]
    ring

lemma exState_meas (t : ℕ) (w : Fin 2) : Measurable (fun ω : Ω904 => pstate (ω w) t) :=
  ((pstate_meas t).mono (pastσ_le t) le_rfl).comp (measurable_pi_apply w)

lemma walkerInfo_le_comap (w : Fin 2) :
    walkerInfo exPos exTyp w ≤ MeasurableSpace.comap (fun ω : Ω904 => ω w) MeasurableSpace.pi := by
  refine MeasurableSpace.generateFrom_le ?_
  rintro _ ⟨i, ⟨T, rfl⟩ | ⟨T, rfl⟩⟩
  · exact ⟨(fun ξ => pstate ξ i) ⁻¹' {z | enc z.1 ∈ T},
      (pstate_meas i).mono (pastσ_le i) le_rfl (Set.toFinite _).measurableSet, rfl⟩
  · exact ⟨(fun ξ => pstate ξ i) ⁻¹' {z | z.2 ∈ T},
      (pstate_meas i).mono (pastσ_le i) le_rfl (Set.toFinite _).measurableSet, rfl⟩

/-- **Walkers are independent.** *Textbook* (product measure). -/
lemma exIndep : iIndep (walkerInfo exPos exTyp) exμ := by
  have h := iIndepFun_pi (μ := fun _ : Fin 2 => pathμ) (X := fun _ ξ => ξ)
    (fun _ => aemeasurable_id)
  rw [iIndepFun_iff_iIndep] at h
  rw [iIndep_iff] at h ⊢
  intro s f hf
  exact h s (fun i hi => walkerInfo_le_comap i _ (hf i hi))

/-- **Window law** in run 900's form. *Known but our reading.* -/
lemma exWindow (w : Fin 2) (s m : ℕ) (xs : Fin (m + 1) → Option Unit) (y : Bool) :
    exμ.real {ω | exTyp s w ω = y ∧ ∀ i : Fin (m + 1), exPos (s + i) w ω = xs i} =
      exπ (xs 0) y * futureWeight (hop205 exPw exb 1) (clock205 exk) (xs 0) y
        (List.ofFn fun i : Fin m => xs i.succ) := by
  rw [futureWeight_typeBlind _ _ (clock205_rule exk), pathWeight_const _ (1 / 2) hop_half,
    List.length_ofFn]
  let g : ℕ → Bool := fun i => if h : i < m then (xs ⟨i + 1, by omega⟩).isSome else false
  have hset : {ω : Ω904 | exTyp s w ω = y ∧ ∀ i : Fin (m + 1), exPos (s + i) w ω = xs i} =
      (fun ω : Ω904 => ω w) ⁻¹'
        {ξ | pstate ξ s = ((xs 0).isSome, y) ∧ ∀ i < m, (ξ (s + i + 1)).1 = g i} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Fin.forall_fin_succ, exTyp, exPos, enc_eq_iff]
    constructor
    · rintro ⟨hy, h0, hs⟩
      refine ⟨Prod.ext (by simpa using h0) hy, fun i hi => ?_⟩
      have := hs ⟨i, hi⟩
      simp only [g, dite_eq_left hi]
      exact this
    · rintro ⟨h0, hs⟩
      refine ⟨by rw [h0], by simpa using congrArg Prod.fst h0, fun i => ?_⟩
      have := hs i i.isLt
      simp only [g, dite_eq_left i.isLt] at this
      exact this
  unfold exμ
  rw [hset, measureReal_def, (measurePreserving_eval (fun _ : Fin 2 => pathμ) w).measure_preimage
    (window_set_meas s _ y g m).nullMeasurableSet, ← measureReal_def, window_path]
  rfl

/-- **Stationarity of the race law.** *Known but our reading* (finite check). -/
lemma exStationary : Stationary exπ (hop205 exPw exb 1) (clock205 exk) := by
  unfold Stationary
  rintro (_ | ⟨⟨⟩⟩) (_ | _) <;>
    simp [Fintype.sum_option, hop205, clock205, exπ, w0, exPw, exb, exk] <;>
    norm_num

/-- **The memoryless race holds** for the explicit two-walker process. *New to us.* -/
theorem exRace : MemorylessRace exμ exPos exTyp exπ (hop205 exPw exb 1) (clock205 exk) where
  pos_meas i w T := exState_meas i w (Set.toFinite {z : Bool × Bool | enc z.1 ∈ T}).measurableSet
  typ_meas i w T := exState_meas i w (Set.toFinite {z : Bool × Bool | z.2 ∈ T}).measurableSet
  clock_rule := clock205_rule exk
  start_nonneg _ _ := w0_nonneg _
  window := exWindow
  indep := exIndep

/-! ## 4. Node bookkeeping -/

lemma heatPairCount_le_pairCount {W ι Ω : Type*} [Fintype W] [DecidableEq ι]
    (pos : W → Ω → ι) (typ : W → Ω → Bool) (c : ι) (ω : Ω) :
    heatPairCount pos typ c ω ≤ pairCount pos c ω := by
  unfold heatPairCount pairCount
  gcongr with p _ <;> (simp only [inCell, isHeat]; split_ifs <;> norm_num)

lemma heatPairCount_nonneg {W ι Ω : Type*} [Fintype W] [DecidableEq ι]
    (pos : W → Ω → ι) (typ : W → Ω → Bool) (c : ι) (ω : Ω) : 0 ≤ heatPairCount pos typ c ω := by
  unfold heatPairCount
  refine div_nonneg (Finset.sum_nonneg fun p _ => ?_) (by norm_num)
  unfold inCell isHeat
  split_ifs <;> norm_num

/-- The walker information of the race. -/
def 𝒲904 : MeasurableSpace Ω904 := ⨆ w, walkerInfo exPos exTyp w

lemma 𝒲904_le : 𝒲904 ≤ MeasurableSpace.pi :=
  iSup_le fun w => (walkerInfo_le_comap w).trans (measurable_pi_apply w).comap_le

/-- Pairs and heat pairs in the cell. -/
def exP (t : ℕ) : Ω904 → ℝ := pairCount (exPos t) (some ())
def exH (t : ℕ) : Ω904 → ℝ := heatPairCount (exPos t) (exTyp t) (some ())

/-- The steady node count `n* = θ²/(3β)` with `θ = η/(τ + η) = 5/6`, `β = 1/12`. -/
def exNstar : ℝ := (exη () / (exτ () + exη ())) ^ 2 / (3 * ((1 / 4) / (3 * 1)))

/-- **Node counts: the coin averages, taken exactly.** Start at `n*`; each step add `H/3` splits and
remove `β·P·n` merges. Splits and merges are set equal to their means (a deterministic node rule,
which is an instance of `NodeCoins`; node counts are then real numbers, not integers). -/
def exN : ℕ → Ω904 → ℝ
  | 0 => fun _ => exNstar
  | t + 1 => fun ω => exN t ω + exH t ω / 3 - (1 / 4) / (3 * 1) * exP t ω * exN t ω

def exS (t : ℕ) : Ω904 → ℝ := fun ω => exH t ω / 3
def exM (t : ℕ) : Ω904 → ℝ := fun ω => (1 / 4) / (3 * 1) * exP t ω * exN t ω

lemma exP_W (t : ℕ) : Measurable[𝒲904] (exP t) :=
  measurable_pairCount (fun w =>
    le_iSup (fun w => walkerInfo exPos exTyp w) w _ (walkerInfo_pos w t {some ()}))

lemma exH_W (t : ℕ) : Measurable[𝒲904] (exH t) :=
  measurable_heatPairCount
    (fun w => le_iSup (fun w => walkerInfo exPos exTyp w) w _ (walkerInfo_pos w t {some ()}))
    (fun w => le_iSup (fun w => walkerInfo exPos exTyp w) w _ (walkerInfo_typ w t {true}))

lemma exN_W : ∀ t, Measurable[𝒲904] (exN t)
  | 0 => measurable_const
  | t + 1 => ((exN_W t).add ((exH_W t).div_const 3)).sub
      (((exP_W t).const_mul _).mul (exN_W t))

lemma pairCount_nonneg {W ι Ω : Type*} [Fintype W] [DecidableEq ι]
    (pos : W → Ω → ι) (c : ι) (ω : Ω) : 0 ≤ pairCount pos c ω := by
  unfold pairCount
  refine div_nonneg (Finset.sum_nonneg fun p _ => ?_) (by norm_num)
  unfold inCell
  split_ifs <;> norm_num

lemma exP_bounds (t : ℕ) (ω : Ω904) : 0 ≤ exP t ω ∧ exP t ω ≤ 4 := by
  have h := abs_pairCount_le (exPos t) (some ()) ω
  simp only [Fintype.card_fin] at h
  unfold exP
  refine ⟨pairCount_nonneg _ _ _, ?_⟩
  have := (abs_le.mp h).2
  norm_num at this
  linarith

lemma exH_bounds (t : ℕ) (ω : Ω904) : 0 ≤ exH t ω ∧ exH t ω ≤ exP t ω :=
  ⟨heatPairCount_nonneg _ _ _ _, heatPairCount_le_pairCount _ _ _ _⟩

lemma exNstar_val : exNstar = 25 / 9 := by norm_num [exNstar, exη, exτ]

lemma exN_bounds : ∀ t ω, 0 ≤ exN t ω ∧ exN t ω ≤ 4
  | 0, _ => by simp only [exN, exNstar_val]; norm_num
  | t + 1, ω => by
    obtain ⟨hn0, hn4⟩ := exN_bounds t ω
    obtain ⟨hP0, hP4⟩ := exP_bounds t ω
    obtain ⟨hH0, hHP⟩ := exH_bounds t ω
    simp only [exN]
    have hc : 0 ≤ 1 - (1 / 4) / (3 * 1) * exP t ω := by nlinarith
    constructor
    · nlinarith [mul_nonneg hn0 hc]
    · nlinarith [mul_le_mul_of_nonneg_right hn4 hc]

lemma exInt {f : Ω904 → ℝ} (hf : Measurable[𝒲904] f) (C : ℝ) (hC : ∀ ω, |f ω| ≤ C) :
    Integrable f exμ :=
  integrable_of_bdd (hf.mono 𝒲904_le le_rfl) C hC

/-- **Node bookkeeping holds.** -/
theorem exNodes : NodeCoins exμ 𝒲904 (fun _ => 𝒲904) ((1 / 4) / (3 * 1)) 4
    (fun t => pairCount (exPos t) (some ())) (fun t => heatPairCount (exPos t) (exTyp t) (some ()))
    exN exS exM where
  history_le _ := 𝒲904_le
  walkers_le_history _ := le_rfl
  step _ _ := rfl
  split_mean t := by
    have hm : Measurable[𝒲904] (exS t) := (exH_W t).div_const 3
    refine Filter.EventuallyEq.of_eq (condExp_of_stronglyMeasurable 𝒲904_le hm.stronglyMeasurable
      (exInt hm 4 (fun ω => ?_)))
    obtain ⟨h0, h1⟩ := exH_bounds t ω
    obtain ⟨_, h4⟩ := exP_bounds t ω
    rw [abs_le]; simp only [exS]; constructor <;> linarith
  merge_mean t := by
    have hm : Measurable[𝒲904] (exM t) := ((exP_W t).const_mul _).mul (exN_W t)
    refine Filter.EventuallyEq.of_eq (condExp_of_stronglyMeasurable 𝒲904_le hm.stronglyMeasurable
      (exInt hm 4 (fun ω => ?_)))
    obtain ⟨n0, n4⟩ := exN_bounds t ω
    obtain ⟨p0, p4⟩ := exP_bounds t ω
    rw [abs_le]; simp only [exM]; constructor <;> nlinarith
  n0_meas := measurable_const
  split_meas t := ((exH_W t).div_const 3).mono 𝒲904_le le_rfl
  merge_meas t := (((exP_W t).const_mul _).mul (exN_W t)).mono 𝒲904_le le_rfl
  n0_bdd _ := by simp only [exN, exNstar_val]; rw [abs_le]; constructor <;> norm_num
  split_bdd t ω := by
    obtain ⟨h0, h1⟩ := exH_bounds t ω
    obtain ⟨_, h4⟩ := exP_bounds t ω
    rw [abs_le]; simp only [exS]; constructor <;> linarith
  merge_bdd t := ⟨4, fun ω => by
    obtain ⟨n0, n4⟩ := exN_bounds t ω
    obtain ⟨p0, p4⟩ := exP_bounds t ω
    rw [abs_le]; simp only [exM]; constructor <;> nlinarith⟩

/-- **Stationary start.** -/
lemma exStart : exμ[exN 0 | 𝒲904] =ᵐ[exμ]
    fun _ => (exη () / (exτ () + exη ())) ^ 2 / (3 * ((1 / 4) / (3 * 1))) :=
  Filter.EventuallyEq.of_eq (condExp_const 𝒲904_le _)

/-! ## 5. The full hypothesis set is satisfiable -/

/-- **Run 904 main theorem: the memoryless race exists.** Every hypothesis of
`schwarzschild_from_memoryless_race` holds for one explicit choice: one cell (`ι = Unit`) with
`Pw = b = k = 1/2`, `λ = 1`, `τ = 1/3`, `η = 5/3`, `n₀ = 1`, `M = 1`, `κ = 1`; two independent
walkers on the product space `exμ`; the race law `exπ`; node counts `exN` driven by their coin
averages. The cell has potential `U = 4/3`, strictly between `0` and `2`. *New to us.* -/
theorem race_exists :
    (∀ x y, 0 ≤ exPw x y) ∧ (∀ x, 0 ≤ exb x) ∧ (∀ x, ∑ y, exPw x y + exb x = 1) ∧
    Leaks exPw exb ∧ MeanSteady exPw exb exk 1 exτ exη ∧ (0 : ℝ) < 1 ∧
    (∀ x, 0 ≤ exk x ∧ exk x ≤ 1) ∧
    MemorylessRace exμ exPos exTyp exπ (hop205 exPw exb 1) (clock205 exk) ∧
    Stationary exπ (hop205 exPw exb 1) (clock205 exk) ∧ 0 < exπ none false ∧
    NodeCoins exμ (⨆ w, walkerInfo exPos exTyp w) (fun _ => ⨆ w, walkerInfo exPos exTyp w)
      ((1 / 4) / (3 * 1)) 4 (fun t => pairCount (exPos t) (some ()))
      (fun t => heatPairCount (exPos t) (exTyp t) (some ())) exN exS exM ∧
    exμ[exN 0 | ⨆ w, walkerInfo exPos exTyp w] =ᵐ[exμ]
      (fun _ => (exη () / (exτ () + exη ())) ^ 2 / (3 * ((1 / 4) / (3 * 1)))) ∧
    0 < potential 1 exτ exη () ∧ potential 1 exτ exη () < 2 := by
  refine ⟨fun _ _ => by norm_num [exPw], fun _ => by norm_num [exb],
    fun _ => by norm_num [exPw, exb], ?_, ?_, one_pos, fun _ => by norm_num [exk], exRace,
    exStationary, by norm_num [exπ, w0], exNodes, exStart, by norm_num [potential, exτ, exη],
    by norm_num [potential, exτ, exη]⟩
  · intro A hA _
    obtain ⟨x, hx⟩ := hA
    exact ⟨x, hx, by norm_num [exb]⟩
  · constructor
    · intro x; simp [exPw, exb, exk, exτ]; norm_num
    · intro x; simp [exPw, exb, exk, exτ, exη]; norm_num

/-- **The Schwarzschild chain fires on the explicit process.** Run 900's theorem applied to the
`race_exists` instance: the mean ruler at step `t` is the bridge ruler at `U = 4/3`, the merge
factorization is exact, and both Schwarzschild conditions hold there. -/
theorem schwarzschild_example (t : ℕ) :
    (∫ ω, exN t ω ∂exμ) / 1 = bridgeRuler (1 / 6) ((1 / 4) / (6 * 1)) (fun u => 1 * Hr u)
        (fun u => 1 * (Tr u + Hr u)) (potential 1 exτ exη ()) ∧
      ∫ ω, exN t ω * pairCount (exPos t) (some ()) ω ∂exμ =
        (∫ ω, exN t ω ∂exμ) * ∫ ω, pairCount (exPos t) (some ()) ω ∂exμ ∧
      (0 < potential 1 exτ exη () → potential 1 exτ exη () < 2 →
        S1 1 (bridgeClock (fun u => 1 * Hr u) (fun u => 1 * (Tr u + Hr u)))
            (bridgeRuler (1 / 6) ((1 / 4) / (6 * 1)) (fun u => 1 * Hr u)
              (fun u => 1 * (Tr u + Hr u))) (potential 1 exτ exη ()) ∧
          S2 1 (bridgeRuler (1 / 6) ((1 / 4) / (6 * 1)) (fun u => 1 * Hr u)
              (fun u => 1 * (Tr u + Hr u))) (potential 1 exτ exη ())) := by
  obtain ⟨hP, hb, hrow, hleak, hs, hlam, hk, hR, hst, hres, hN, hstart, -, -⟩ := race_exists
  exact schwarzschild_from_memoryless_race hP hb hrow hleak hs hlam one_pos one_pos () hk hR hst
    one_pos hres hN hstart t


/-! ## 6. From a per-walker heat-chance bias ε to the merge factor -/

section Eps

variable {Ω W ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype W] [DecidableEq W] [DecidableEq ι]

/-- If two heat chances are each within `ε` of `θ ≥ 0`, their product is within `2θε + ε²` of `θ²`. -/
lemma prod_near_sq {θ ε x y : ℝ} (hθ : 0 ≤ θ) (hx : |x - θ| ≤ ε) (hy : |y - θ| ≤ ε) :
    |x * y - θ ^ 2| ≤ 2 * θ * ε + ε ^ 2 := by
  have hx' : |x| ≤ θ + ε := by
    have := abs_sub_abs_le_abs_sub x θ
    rw [abs_of_nonneg hθ] at this
    linarith
  calc |x * y - θ ^ 2| = |x * (y - θ) + θ * (x - θ)| := by congr 1; ring
    _ ≤ |x * (y - θ)| + |θ * (x - θ)| := abs_add_le _ _
    _ = |x| * |y - θ| + θ * |x - θ| := by rw [abs_mul, abs_mul, abs_of_nonneg hθ]
    _ ≤ (θ + ε) * ε + θ * ε :=
        add_le_add (mul_le_mul hx' hy (abs_nonneg _) (by linarith [abs_nonneg x]))
          (mul_le_mul_of_nonneg_left hx hθ)
    _ = 2 * θ * ε + ε ^ 2 := by ring

omit [Fintype W] [DecidableEq W] in
lemma inCell_nonneg (pos : W → Ω → ι) (c : ι) (w : W) (ω : Ω) : 0 ≤ inCell pos c w ω := by
  unfold inCell; split_ifs <;> norm_num

omit [DecidableEq W] in
/-- **Biased type coins bound `E[Z | 𝒢]`.** Given `𝒢`, suppose walker `w` in cell `c` is heat with
chance `q w` (a function of `𝒢`, within `ε` of `θ`), independently across walkers: the pair heat
moment is `q w · q w'`. Then `|E[Z | 𝒢]| ≤ ((2θε + ε²)/3)·P`. *New to us.* -/
theorem approx_coins_Z {μ : Measure Ω} [IsFiniteMeasure μ] {𝒢 : MeasurableSpace Ω}
    (h𝒢 : 𝒢 ≤ mΩ) {pos : W → Ω → ι} {typ : W → Ω → Bool} {c : ι} {θ ε : ℝ} (hθ : 0 ≤ θ)
    (hpos : ∀ w, MeasurableSet[𝒢] {ω | pos w ω = c})
    (htyp : ∀ w, MeasurableSet[mΩ] {ω | typ w ω = true})
    (q : W → Ω → ℝ) (hq : ∀ w ω, |q w ω - θ| ≤ ε)
    (hpair : ∀ p ∈ (univ : Finset W).offDiag,
      μ[fun ω => inCell pos c p.1 ω * isHeat typ p.1 ω * (inCell pos c p.2 ω * isHeat typ p.2 ω) | 𝒢]
        =ᵐ[μ] fun ω => q p.1 ω * q p.2 ω * (inCell pos c p.1 ω * inCell pos c p.2 ω)) :
    ∀ᵐ ω ∂μ, |μ[fun ω => (heatPairCount pos typ c ω - θ ^ 2 * pairCount pos c ω) / 3 | 𝒢] ω| ≤
      (2 * θ * ε + ε ^ 2) / 3 * pairCount pos c ω := by
  have haG : ∀ w, Measurable[𝒢] (inCell pos c w) := fun w => measurable_inCell (hpos w)
  have ha : ∀ w, Measurable[mΩ] (inCell pos c w) := fun w => (haG w).mono h𝒢 le_rfl
  have hh : ∀ w, Measurable[mΩ] (isHeat typ w) := fun w => measurable_isHeat (htyp w)
  let f1 : W × W → Ω → ℝ := fun p ω =>
    inCell pos c p.1 ω * isHeat typ p.1 ω * (inCell pos c p.2 ω * isHeat typ p.2 ω)
  let f2 : W × W → Ω → ℝ := fun p ω => θ ^ 2 * (inCell pos c p.1 ω * inCell pos c p.2 ω)
  let g : W × W → Ω → ℝ := fun p => f1 p - f2 p
  have hf1i : ∀ p, Integrable (f1 p) μ := fun p =>
    integrable_of_bdd (((ha p.1).mul (hh p.1)).mul ((ha p.2).mul (hh p.2))) 1 (fun ω =>
      abs_mul_le_one (abs_mul_le_one (abs_inCell_le _ _ _ _) (abs_isHeat_le _ _ _))
        (abs_mul_le_one (abs_inCell_le _ _ _ _) (abs_isHeat_le _ _ _)))
  have hf2G : ∀ p, StronglyMeasurable[𝒢] (f2 p) := fun p =>
    (((haG p.1).mul (haG p.2)).const_mul (θ ^ 2)).stronglyMeasurable
  have hf2i : ∀ p, Integrable (f2 p) μ := fun p =>
    (integrable_of_bdd ((ha p.1).mul (ha p.2)) 1 (fun ω =>
      abs_mul_le_one (abs_inCell_le _ _ _ _) (abs_inCell_le _ _ _ _))).const_mul (θ ^ 2)
  have hgi : ∀ p, Integrable (g p) μ := fun p => (hf1i p).sub (hf2i p)
  have hterm : ∀ p ∈ (univ : Finset W).offDiag, μ[g p | 𝒢] =ᵐ[μ] fun ω =>
      (q p.1 ω * q p.2 ω - θ ^ 2) * (inCell pos c p.1 ω * inCell pos c p.2 ω) := by
    intro p hp
    have h2 : μ[f2 p | 𝒢] = f2 p := condExp_of_stronglyMeasurable h𝒢 (hf2G p) (hf2i p)
    filter_upwards [condExp_sub (hf1i p) (hf2i p) 𝒢, hpair p hp] with ω e1 e2
    show μ[f1 p - f2 p | 𝒢] ω = _
    rw [e1, Pi.sub_apply, e2, h2]
    simp only [f2]
    ring
  have hZ : (fun ω => (heatPairCount pos typ c ω - θ ^ 2 * pairCount pos c ω) / 3) =
      (1 / 6 : ℝ) • ∑ p ∈ (univ : Finset W).offDiag, g p := by
    funext ω
    rw [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    simp only [g, f1, f2, Pi.sub_apply, Finset.sum_sub_distrib, ← Finset.mul_sum,
      heatPairCount, pairCount]
    ring
  rw [hZ]
  have hsum := condExp_finsetSum (μ := μ) (s := (univ : Finset W).offDiag) (f := g)
    (fun p _ => hgi p) 𝒢
  have hall : ∀ᵐ ω ∂μ, ∀ p ∈ (univ : Finset W).offDiag, μ[g p | 𝒢] ω =
      (q p.1 ω * q p.2 ω - θ ^ 2) * (inCell pos c p.1 ω * inCell pos c p.2 ω) :=
    (Filter.eventually_all_finset _).2 hterm
  filter_upwards [condExp_smul (μ := μ) (1 / 6 : ℝ) (∑ p ∈ (univ : Finset W).offDiag, g p) 𝒢,
    hsum, hall] with ω e1 e2 e3
  rw [e1, Pi.smul_apply, e2, Finset.sum_apply, Finset.sum_congr rfl e3, smul_eq_mul]
  have haa : ∀ p : W × W, 0 ≤ inCell pos c p.1 ω * inCell pos c p.2 ω := fun p =>
    mul_nonneg (inCell_nonneg _ _ _ _) (inCell_nonneg _ _ _ _)
  have hb : ∀ p ∈ (univ : Finset W).offDiag,
      |(q p.1 ω * q p.2 ω - θ ^ 2) * (inCell pos c p.1 ω * inCell pos c p.2 ω)| ≤
        (2 * θ * ε + ε ^ 2) * (inCell pos c p.1 ω * inCell pos c p.2 ω) := by
    intro p _
    rw [abs_mul, abs_of_nonneg (haa p)]
    exact mul_le_mul_of_nonneg_right (prod_near_sq hθ (hq _ ω) (hq _ ω)) (haa p)
  unfold pairCount
  calc |1 / 6 * ∑ p ∈ (univ : Finset W).offDiag,
        (q p.1 ω * q p.2 ω - θ ^ 2) * (inCell pos c p.1 ω * inCell pos c p.2 ω)|
      = 1 / 6 * |∑ p ∈ (univ : Finset W).offDiag,
        (q p.1 ω * q p.2 ω - θ ^ 2) * (inCell pos c p.1 ω * inCell pos c p.2 ω)| := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6)]
    _ ≤ 1 / 6 * ∑ p ∈ (univ : Finset W).offDiag,
        |(q p.1 ω * q p.2 ω - θ ^ 2) * (inCell pos c p.1 ω * inCell pos c p.2 ω)| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)
    _ ≤ 1 / 6 * ∑ p ∈ (univ : Finset W).offDiag,
        (2 * θ * ε + ε ^ 2) * (inCell pos c p.1 ω * inCell pos c p.2 ω) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hb) (by norm_num)
    _ = (2 * θ * ε + ε ^ 2) / 3 *
        ((∑ p ∈ (univ : Finset W).offDiag, inCell pos c p.1 ω * inCell pos c p.2 ω) / 2) := by
        rw [← Finset.mul_sum]; ring

omit [DecidableEq W] in
/-- **The merge factor from the heat-chance bias.** Stage 8's setting with walker pair counts. If,
given `𝒢 s`, each walker in the cell is heat with a chance within `ε` of `θ > 0`, independently
(`hpair`), and `ρ = (2θε + ε²)/θ² < 1`, then `|f − 1| ≤ 2ρ/(1 − ρ)`. For small `ε`,
`ρ ≈ 2ε/θ`, so `|f − 1| ≲ 4ε/θ`. *New to us.* -/
theorem merge_factor_eps {μ : Measure Ω} [IsProbabilityMeasure μ]
    {𝒢 : ℕ → MeasurableSpace Ω} (h𝒢 : ∀ s, 𝒢 s ≤ mΩ) {𝒲 : MeasurableSpace Ω} (h𝒲 : 𝒲 ≤ mΩ)
    {β θ ε : ℝ} (hβ : 0 < β) (hε : 0 ≤ ε) (hθ : 0 < θ)
    {pos : ℕ → W → Ω → ι} {typ : ℕ → W → Ω → Bool} {c : ι} {n : ℕ → Ω → ℝ}
    (hpos : ∀ s w, MeasurableSet[𝒢 s] {ω | pos s w ω = c})
    (htyp : ∀ s w, MeasurableSet[mΩ] {ω | typ s w ω = true})
    (q : ℕ → W → Ω → ℝ) (hq : ∀ s w ω, |q s w ω - θ| ≤ ε)
    (hpair : ∀ s, ∀ p ∈ (univ : Finset W).offDiag,
      μ[fun ω => inCell (pos s) c p.1 ω * isHeat (typ s) p.1 ω *
          (inCell (pos s) c p.2 ω * isHeat (typ s) p.2 ω) | 𝒢 s]
        =ᵐ[μ] fun ω => q s p.1 ω * q s p.2 ω * (inCell (pos s) c p.1 ω * inCell (pos s) c p.2 ω))
    (hPm : ∀ s i, s ≤ i → StronglyMeasurable[𝒢 s] (fun ω => pairCount (pos i) c ω))
    (hPW : ∀ t, StronglyMeasurable[𝒲] (fun ω => pairCount (pos t) c ω))
    (hcap : ∀ i ω, 0 ≤ β * pairCount (pos i) c ω ∧ β * pairCount (pos i) c ω ≤ 1)
    (hrec : ∀ t, μ[n (t + 1) | 𝒲] =ᵐ[μ] fun ω =>
      (1 - β * pairCount (pos t) c ω) * μ[n t | 𝒲] ω + heatPairCount (pos t) (typ t) c ω / 3)
    (hstart : μ[n 0 | 𝒲] =ᵐ[μ] fun _ => θ ^ 2 / (3 * β))
    (hZi : ∀ s, Integrable (fun ω =>
      (heatPairCount (pos s) (typ s) c ω - θ ^ 2 * pairCount (pos s) c ω) / 3) μ)
    (t : ℕ) (hnt : Integrable (n t) μ) (hPpos : 0 < ∫ ω, pairCount (pos t) c ω ∂μ)
    (hρ : (2 * θ * ε + ε ^ 2) / θ ^ 2 < 1) :
    |(∫ ω, n t ω * pairCount (pos t) c ω ∂μ) /
        ((∫ ω, n t ω ∂μ) * ∫ ω, pairCount (pos t) c ω ∂μ) - 1| ≤
      2 * ((2 * θ * ε + ε ^ 2) / θ ^ 2) / (1 - (2 * θ * ε + ε ^ 2) / θ ^ 2) := by
  have hZb : ∀ s, ∀ᵐ ω ∂μ, |μ[fun ω => (heatPairCount (pos s) (typ s) c ω -
      θ ^ 2 * pairCount (pos s) c ω) / 3 | 𝒢 s] ω| ≤
      (2 * θ * ε + ε ^ 2) / 3 * pairCount (pos s) c ω := fun s =>
    approx_coins_Z (h𝒢 s) hθ.le (hpos s) (htyp s) (q s) (hq s) (hpair s)
  have hratio : (2 * θ * ε + ε ^ 2) / 3 / (β * (θ ^ 2 / (3 * β))) =
      (2 * θ * ε + ε ^ 2) / θ ^ 2 := by
    field_simp
  have hε' : 0 ≤ (2 * θ * ε + ε ^ 2) / 3 := by positivity
  have h := merge_factor_robust (P := fun s ω => pairCount (pos s) c ω)
    (H := fun s ω => heatPairCount (pos s) (typ s) c ω) h𝒢 h𝒲 hβ hε' hθ.ne' hPm hPW hcap hrec
    hstart hZb hZi t hnt hPpos (by rw [hratio]; exact hρ)
  rw [hratio] at h
  exact h

end Eps

end

end TopDown.Quantum.RaceExists
