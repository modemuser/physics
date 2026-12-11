import Mixed.Bridge.NewtonFromHopDays
import Mixed.Bridge.LazyFromHops
import Physics.Stack.DayShiftsAdd

/-!
# Every history of days counted alike: the lazy share is a count of lists of pairs of halves

**Records:** CRY-211
**Shows:**
- **Shown (Lean theorems; no `decide`, no finite check: the finite facts come from `FairHops.diff_law` through `day_share`).**
- `histories n`: ALL lists of `n` days (`n` ordered pairs of halves of `rOne`), built by putting a day in front, one for each of the 64 pairs.
- `histCount n b`: the number of histories of `n` days whose differences add to the vector `b`. `histCount_succ`: the recursion, the first day taken out (a count, a sum over the 64 pairs).
- `histCount_eq` (the box): for every `n` and every whole triple `t`, `histCount n (embZ t) = 64 ^ n * PLa n t` (as real numbers), where `embZ t = emb (t 0, t 1, t 2)`.
- `share_eq`: the share of histories ending at `emb t` among all histories is `PLa n t`.
**Does not show:**
- E8's four and `rOne` (through `nbrs rOne`, `emb`); that a day IS the difference of two halves of the place's root (CRY-186, a reading). Nothing else: in particular no probability, no independence between days, no random draw.
**Rests on:** none (mathematics only)
-/

namespace Mixed.Bridge.DayHistories

open TopDown.Statics.Rule.Defs TopDown.Statics.Rule.PairBridgeFromWalkers TopDown.Statics.Rule.PairEvents TopDown.Statics.Rule.Schwarzschild TopDown.Statics.Green.GreenFunction TopDown.Statics.Green.LazyWalk Finset
open Physics.Stack.DayShiftsAdd (Day dayDiff IsDays)
open Physics.Tick.HopAndDay (rOne emb emb_add emb_zero emb_injective)
open Physics.Stack.StepsFromNeighbours (nbrs)
open Mixed.Bridge.LazyFromHops (PLa PLa_succ PLa_zero)
open Mixed.Bridge.NewtonFromHopDays (day_share)

/-! ## The embedding of whole triples in E8's lattice -/

/-- A whole triple as a vector of E8's lattice: `emb (x 0, x 1, x 2) = x 0 rI + x 1 rJ + x 2 rK`. -/
def embZ (x : Z3) : Fin 8 → ℤ := emb (x 0, x 1, x 2)

theorem embZ_add (x y : Z3) : embZ (x + y) = embZ x + embZ y := by
  unfold embZ
  rw [← emb_add]
  rfl

theorem embZ_zero : embZ 0 = 0 := by
  unfold embZ
  exact emb_zero

theorem embZ_sub (x y : Z3) : embZ (x - y) = embZ x - embZ y := by
  have h := embZ_add (x - y) y
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

theorem embZ_injective : Function.Injective embZ := by
  intro x y h
  have h' := emb_injective h
  simp only [Prod.mk.injEq] at h'
  funext i
  fin_cases i
  · exact h'.1
  · exact h'.2.1
  · exact h'.2.2

/-! ## Days and histories -/

/-- The 64 days: the ordered pairs of halves of `rOne`. -/
def dayPairs : List Day :=
  (nbrs rOne).flatMap fun h => (nbrs rOne).map fun h' => (h, h')

theorem mem_dayPairs (d : Day) : d ∈ dayPairs ↔ d.1 ∈ nbrs rOne ∧ d.2 ∈ nbrs rOne := by
  obtain ⟨a, b⟩ := d
  simp [dayPairs]

/-- The differences of the days are the 64 differences of `FairHops`. -/
theorem diffs_eq : Physics.SpaceTime.FairHops.diffs = dayPairs.map dayDiff := by
  simp [Physics.SpaceTime.FairHops.diffs, dayPairs, Physics.Stack.DayShiftsAdd.dayDiff,
    List.map_flatMap, List.map_map, Function.comp_def]

theorem dayPairs_length : dayPairs.length = 64 := by
  have h := Physics.SpaceTime.FairHops.diffs_card
  rw [diffs_eq, List.length_map] at h
  exact h

/-- **All histories of `n` days**: all lists of `n` ordered pairs of halves of `rOne`, built by putting
a day in front, one for each of the 64 pairs. -/
def histories : ℕ → List (List Day)
  | 0 => [[]]
  | n + 1 => dayPairs.flatMap fun d => (histories n).map (d :: ·)

theorem mem_histories (n : ℕ) (ds : List Day) : ds ∈ histories n ↔ ds.length = n ∧ IsDays ds := by
  induction n generalizing ds with
  | zero =>
    cases ds with
    | nil => simp [histories, IsDays]
    | cons d ds => simp [histories]
  | succ n ih =>
    cases ds with
    | nil => simp [histories]
    | cons d ds =>
      have hd : IsDays (d :: ds) ↔ d ∈ dayPairs ∧ IsDays ds := by
        rw [mem_dayPairs]
        simp [IsDays]
      have hc : d :: ds ∈ histories (n + 1) ↔ d ∈ dayPairs ∧ ds ∈ histories n := by
        simp only [histories, List.mem_flatMap, List.mem_map, List.cons.injEq]
        constructor
        · rintro ⟨a, ha, b, hb, rfl, rfl⟩
          exact ⟨ha, hb⟩
        · rintro ⟨ha, hb⟩
          exact ⟨d, ha, ds, hb, rfl, rfl⟩
      rw [hd, hc, ih ds, List.length_cons]
      simp only [Nat.add_right_cancel_iff]
      tauto

theorem histories_length (n : ℕ) : (histories n).length = 64 ^ n := by
  induction n with
  | zero => simp [histories]
  | succ n ih =>
    rw [histories, List.length_flatMap]
    simp only [Function.comp_def, List.length_map, ih]
    rw [List.map_const', List.sum_replicate, dayPairs_length, smul_eq_mul, pow_succ]
    ring

/-- **The number of histories of `n` days whose differences add to `b`.** -/
def histCount (n : ℕ) (b : Fin 8 → ℤ) : ℕ :=
  (histories n).countP fun ds => decide ((ds.map dayDiff).sum = b)

/-- The recursion: take the first day out. -/
theorem histCount_succ (n : ℕ) (b : Fin 8 → ℤ) :
    histCount (n + 1) b = (dayPairs.map fun d => histCount n (b - dayDiff d)).sum := by
  unfold histCount
  rw [histories, List.countP_flatMap]
  congr 1
  refine List.map_congr_left (fun d _ => ?_)
  simp only [Function.comp_apply, List.countP_map]
  refine List.countP_congr (fun ds _ => ?_)
  simp only [Function.comp_apply, decide_eq_true_eq, List.map_cons, List.sum_cons]
  rw [eq_sub_iff_add_eq']

theorem histCount_succ_real (n : ℕ) (b : Fin 8 → ℤ) :
    (histCount (n + 1) b : ℝ) = (dayPairs.map fun d => (histCount n (b - dayDiff d) : ℝ)).sum := by
  rw [histCount_succ, Nat.cast_list_sum, List.map_map]
  rfl

/-! ## Grouping a list by its values on `emb` of the lazy steps -/

/-- A sum over a list, grouped by the value of `φ`, which lies in `embZ` of the lazy steps. -/
theorem sum_group {α : Type} (φ : α → Fin 8 → ℤ) (F : (Fin 8 → ℤ) → ℝ) (l : List α)
    (hl : ∀ a ∈ l, ∃ d ∈ lsteps, φ a = embZ d) :
    (l.map fun a => F (φ a)).sum =
      ∑ d ∈ lsteps, ((l.countP (fun a => decide (φ a = embZ d)) : ℕ) : ℝ) * F (embZ d) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have hl' : ∀ b ∈ l, ∃ d ∈ lsteps, φ b = embZ d := fun b hb => hl b (List.mem_cons_of_mem _ hb)
    obtain ⟨d0, hd0, h0⟩ := hl a List.mem_cons_self
    rw [List.map_cons, List.sum_cons, ih hl']
    have key : ∑ d ∈ lsteps, (if φ a = embZ d then (1 : ℝ) else 0) * F (embZ d) = F (φ a) := by
      rw [Finset.sum_eq_single d0]
      · rw [if_pos h0, one_mul, h0]
      · intro d _ hne
        rw [if_neg, zero_mul]
        intro h
        exact hne (embZ_injective (h.symm.trans h0))
      · intro h; exact absurd hd0 h
    have : ∀ d ∈ lsteps,
        (((a :: l).countP (fun b => decide (φ b = embZ d)) : ℕ) : ℝ) * F (embZ d) =
        ((l.countP (fun b => decide (φ b = embZ d)) : ℕ) : ℝ) * F (embZ d) +
          (if φ a = embZ d then (1 : ℝ) else 0) * F (embZ d) := by
      intro d _
      rw [List.countP_cons]
      by_cases h : φ a = embZ d <;> simp [h, add_mul]
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, key]
    ring

/-! ## The count of histories is `64 ^ n` times the lazy share -/

theorem wt_neg (d : Z3) : wt (-d) = wt d := by
  unfold wt
  refine Finset.prod_congr rfl (fun i _ => ?_)
  unfold w1
  simp only [Pi.neg_apply, neg_eq_iff_eq_neg]
  split_ifs <;> first | rfl | (exfalso; omega)

theorem neg_mem_lsteps (d : Z3) (hd : d ∈ lsteps) : -d ∈ lsteps := by
  rw [lsteps_mem_iff] at hd ⊢
  intro i
  rcases hd i with h | h | h <;> simp [h]

/-- **The number of pairs of halves with difference `emb s` is `64 * wt s`** (`day_share`, for the list
of days). -/
theorem dayPairs_count (d : Z3) (hd : d ∈ lsteps) :
    ((dayPairs.countP (fun a => decide (dayDiff a = embZ d)) : ℕ) : ℝ) = 64 * wt d := by
  rw [← day_share d hd, diffs_eq, List.countP_map]
  rfl

theorem dayPairs_in_range : ∀ a ∈ dayPairs, ∃ d ∈ lsteps, dayDiff a = embZ d := by
  intro a ha
  have hmem := (mem_dayPairs a).1 ha
  obtain ⟨t, ht, e⟩ := Physics.Stack.DayShiftsAdd.day_diff_is_emb a hmem
  have hb := Physics.Stack.DayShiftsAdd.mem_triples_bound t
    ((Physics.Stack.StepsFromNeighbours.mem_triples t).2
      ((Physics.Stack.StepsFromNeighbours.mem_triples t).1 ht))
  refine ⟨![t.1, t.2.1, t.2.2], ?_, ?_⟩
  · rw [lsteps_mem_iff]
    intro i
    have h1 := abs_le.1 hb.1
    have h2 := abs_le.1 hb.2.1
    have h3 := abs_le.1 hb.2.2
    fin_cases i <;> simp <;> omega
  · rw [e]
    unfold embZ
    rfl

/-- **Every history of days counted alike** (the box). For every `n` and every whole triple `t`, the
number of lists of `n` ordered pairs of halves of `rOne` whose differences add to `emb t` is
`64 ^ n` times the lazy walk's share `PLa n t`. -/
theorem histCount_eq (n : ℕ) : ∀ t : Z3, (histCount n (embZ t) : ℝ) = 64 ^ n * PLa n t := by
  induction n with
  | zero =>
    intro t
    rw [PLa_zero]
    by_cases h : t = 0
    · subst h
      simp [histCount, histories, embZ_zero]
    · have hne : embZ t ≠ 0 := fun h' => h (embZ_injective (h'.trans embZ_zero.symm))
      have hne' : ¬ ((0 : Fin 8 → ℤ) = embZ t) := fun h' => hne h'.symm
      simp [histCount, histories, h, hne']
  | succ n ih =>
    intro t
    rw [histCount_succ_real]
    refine (sum_group dayDiff (fun b => (histCount n (embZ t - b) : ℝ)) dayPairs
      dayPairs_in_range).trans ?_
    rw [PLa_succ]
    unfold avgL
    have e1 : ∀ d ∈ lsteps,
        ((dayPairs.countP (fun a => decide (dayDiff a = embZ d)) : ℕ) : ℝ) *
          (histCount n (embZ t - embZ d) : ℝ) = 64 ^ (n + 1) * (wt d * PLa n (t - d)) := by
      intro d hd
      rw [dayPairs_count d hd, ← embZ_sub, ih]
      ring
    rw [Finset.sum_congr rfl e1, ← Finset.mul_sum]
    congr 1
    refine Finset.sum_equiv (Equiv.neg Z3) (fun d => ⟨fun h => neg_mem_lsteps d h, fun h => ?_⟩)
      (fun d _ => ?_)
    · have := neg_mem_lsteps _ h
      simpa using this
    · simp only [Equiv.neg_apply, wt_neg, sub_eq_add_neg]

/-- **A share is a count.** The share of the `64 ^ n` histories of `n` days whose differences add to
`emb t` is the lazy walk's share. -/
theorem share_eq (n : ℕ) (t : Z3) :
    (histCount n (embZ t) : ℝ) / ((histories n).length : ℝ) = PLa n t := by
  rw [histCount_eq, histories_length]
  push_cast
  field_simp

end Mixed.Bridge.DayHistories
