import Physics.SpaceTime.FairHops
import Physics.Tick.HopAndDay
import Physics.Stack.Nine

/-!
# A day is a difference of two halves of the place's root, and the days add as shifts

**Records:** CRY-210
**Shows:**
- `shifts_add`: for ANY list `bs` of vectors, the stack's shifts composed, one for each vector (`composeShifts bs`), equal the one shift by the sum `bs.sum` (`shiftBy_add'`, induction on the list).
- `day_diff_is_emb`, `day_diff_reached`: every difference of two halves of `rOne` is `emb t` for a point `t` with coordinates in `-1, 0, 1` (`diff_only`), and every such `t` is hit by some pair of halves (a count in `diff_law` that is not nought).
- `days_shift_is_emb_shift`: the composed shifts of the days are the one shift by `emb` of that position, for any list of days.
- `frame_kept`, `days_keep_frame`: the shift by one day's difference keeps `rOne`'s frame number (`pair rOne (h - h') = 0`, because both halves pair to one with `rOne`); so does any composite of such shifts, for any list of days: `frameOf (composeShifts diffs (ofPair rOne n)) = n`.
**Does not show:**
- The four (nodes 2 to 5 of E8, CRY-018), the root `rOne` and the cube basis `emb` of `HopAndDay`.
- That a day IS a difference of two halves of the place's root, taken afresh each day from the same root: the list of days here is a list of pairs of halves of `rOne`, each pair a fresh draw from the
- This is the reader's point, kept: a chain of hops would move the root itself (it ends on 23 of the 24 roots of the four, counts 8, 4, 3, 1, never leaves them); the running sum lives in the shifts, not in the roots. The file shows the composition of shifts, not that the machine takes days afresh from one root.
- Fair shares and the independence of the days belong to the law of the walk (`diff_law`), not to this file: nothing here is a probability.
**Rests on:** none (mathematics only)
-/

namespace Physics.Stack.DayShiftsAdd

open Physics.E8.Storeys Matrix Physics.E8.Ground Physics.E8.Roof Physics.Stack.Nine
  Physics.Tick.HopAndDay Physics.Stack.StepsFromNeighbours Physics.SpaceTime.FairHops

/-! ## The shifts compose -/

/-- The stack's shifts composed, one for each vector of the list. -/
def composeShifts : List (Fin 8 → ℤ) → (Fin 9 → ℤ) → (Fin 9 → ℤ)
  | [], v => v
  | β :: bs, v => shiftBy β (composeShifts bs v)

/-- **(a)** The shifts composed, one for each vector, are the one shift by the sum. -/
theorem shifts_add (bs : List (Fin 8 → ℤ)) (v : Fin 9 → ℤ) :
    composeShifts bs v = shiftBy bs.sum v := by
  induction bs with
  | nil => simp [composeShifts, shiftBy_zero]
  | cons β bs ih => rw [composeShifts, ih, List.sum_cons, shiftBy_add']

/-! ## Days -/

/-- A day: an ordered pair of halves of `rOne`. -/
abbrev Day := (Fin 8 → ℤ) × (Fin 8 → ℤ)

/-- The difference of a day's two halves. -/
def dayDiff (d : Day) : Fin 8 → ℤ := d.1 - d.2

/-- A list of days, each a pair of halves of `rOne`. -/
def IsDays (ds : List Day) : Prop := ∀ d ∈ ds, d.1 ∈ nbrs rOne ∧ d.2 ∈ nbrs rOne

/-- Every day's difference is `emb t` with `t` in `{-1, 0, 1}³`. -/
theorem day_diff_is_emb (d : Day) (h : d.1 ∈ nbrs rOne ∧ d.2 ∈ nbrs rOne) :
    ∃ t ∈ triples, dayDiff d = emb t := by
  have hmem : dayDiff d ∈ diffs := by
    simp only [diffs, dayDiff, List.mem_flatMap, List.mem_map]
    exact ⟨d.1, h.1, d.2, h.2, rfl⟩
  exact diff_only _ hmem

/-- Every point of `{-1, 0, 1}³` is the difference of some pair of halves (the count of `diff_law`
is not nought). -/
theorem day_diff_reached : ∀ t ∈ triples, ∃ d : Day, d.1 ∈ nbrs rOne ∧ d.2 ∈ nbrs rOne ∧
    dayDiff d = emb t := by
  intro t ht
  have h1 := diff_law t ht
  have hw : 0 < wt t.1 * wt t.2.1 * wt t.2.2 := by
    unfold wt
    split_ifs <;> norm_num
  rw [← h1] at hw
  obtain ⟨d, hd, hd'⟩ := List.countP_pos_iff.1 hw
  simp only [diffs, List.mem_flatMap, List.mem_map] at hd
  obtain ⟨n, hn, n', hn', rfl⟩ := hd
  exact ⟨(n, n'), hn, hn', by simpa [dayDiff] using of_decide_eq_true hd'⟩

/-- `emb` is additive over lists. -/
theorem emb_list_sum (ts : List (ℤ × ℤ × ℤ)) : (ts.map emb).sum = emb ts.sum := by
  induction ts with
  | nil => simp [emb_zero]
  | cons t ts ih => rw [List.map_cons, List.sum_cons, List.sum_cons, ih, emb_add]

/-- **(b)** For a list of days, there is a list of points `ts` of `{-1, 0, 1}³`, one for each day,
such that the sum of the differences is `emb` of the sum of the points. -/
theorem sum_is_emb (ds : List Day) (hd : IsDays ds) :
    ∃ ts : List (ℤ × ℤ × ℤ), ts.length = ds.length ∧ (∀ t ∈ ts, t ∈ triples) ∧
      (ds.map dayDiff).sum = emb ts.sum := by
  induction ds with
  | nil => exact ⟨[], rfl, by simp, by simp [emb_zero]⟩
  | cons d ds ih =>
    have hd' : IsDays ds := fun e he => hd e (List.mem_cons_of_mem _ he)
    obtain ⟨ts, hl, hm, hs⟩ := ih hd'
    obtain ⟨t, ht, hdt⟩ := day_diff_is_emb d (hd d (List.mem_cons_self))
    refine ⟨t :: ts, by simp [hl], ?_, ?_⟩
    · intro u hu
      rcases List.mem_cons.1 hu with rfl | hu
      · exact ht
      · exact hm u hu
    · rw [List.map_cons, List.sum_cons, hs, hdt, List.sum_cons, emb_add]

/-- A point of `{-1, 0, 1}³` has each coordinate between `-1` and `1`. -/
theorem mem_triples_bound (t : ℤ × ℤ × ℤ) (ht : t ∈ triples) :
    |t.1| ≤ 1 ∧ |t.2.1| ≤ 1 ∧ |t.2.2| ≤ 1 := by
  obtain ⟨x, y, z⟩ := t
  simp only [triples, List.mem_flatMap, List.mem_map, List.mem_cons, List.not_mem_nil,
    or_false, Prod.mk.injEq] at ht
  obtain ⟨x', hx, y', hy, z', hz, h1, h2, h3⟩ := ht
  subst h1 h2 h3
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    rcases hz with rfl | rfl | rfl <;> decide

/-- **The position of the walk after the days is at most as far as the number of days.** -/
theorem walk_bound (ts : List (ℤ × ℤ × ℤ)) (h : ∀ t ∈ ts, t ∈ triples) :
    |ts.sum.1| ≤ ts.length ∧ |ts.sum.2.1| ≤ ts.length ∧ |ts.sum.2.2| ≤ ts.length := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    obtain ⟨a, b, c⟩ := ih (fun u hu => h u (List.mem_cons_of_mem _ hu))
    obtain ⟨a', b', c'⟩ := mem_triples_bound t (h t List.mem_cons_self)
    simp only [List.sum_cons, List.length_cons, Prod.fst_add, Prod.snd_add]
    push_cast
    refine ⟨?_, ?_, ?_⟩
    · exact (abs_add_le _ _).trans (by linarith)
    · exact (abs_add_le _ _).trans (by linarith)
    · exact (abs_add_le _ _).trans (by linarith)

/-- **(a) and (b) together.** The stack's shifts by the days' differences, composed, are the one shift
by `emb` of the position of the walk after those days. -/
theorem days_shift_is_emb_shift (ds : List Day) (hd : IsDays ds) (v : Fin 9 → ℤ) :
    ∃ ts : List (ℤ × ℤ × ℤ), ts.length = ds.length ∧ (∀ t ∈ ts, t ∈ triples) ∧
      composeShifts (ds.map dayDiff) v = shiftBy (emb ts.sum) v := by
  obtain ⟨ts, hl, hm, hs⟩ := sum_is_emb ds hd
  exact ⟨ts, hl, hm, by rw [shifts_add, hs]⟩

/-! ## The frame number of `rOne` is kept -/

private theorem pair_rOne_half (h : Fin 8 → ℤ) (hh : h ∈ nbrs rOne) : pair rOne h = 1 := by
  have := ((mem_nbrs rOne h).1 hh).2
  rw [← this]
  exact Physics.E8.FirstFiveStoreys.pair_comm _ _

/-- **(c)** One day's difference pairs to nought with `rOne`. -/
theorem pair_rOne_day (d : Day) (h : d.1 ∈ nbrs rOne ∧ d.2 ∈ nbrs rOne) :
    pair rOne (dayDiff d) = 0 := by
  unfold dayDiff
  rw [Nine.pair_sub_right, pair_rOne_half _ h.1, pair_rOne_half _ h.2]
  norm_num

/-- The shift by one day's difference keeps `rOne`'s frame number. -/
theorem frame_kept (d : Day) (h : d.1 ∈ nbrs rOne ∧ d.2 ∈ nbrs rOne) (n : ℤ) :
    shiftBy (dayDiff d) (ofPair rOne n) = ofPair rOne n := by
  rw [shiftBy_ofPair, pair_rOne_day d h, add_zero]

theorem pair_rOne_sum (ds : List Day) (hd : IsDays ds) : pair rOne (ds.map dayDiff).sum = 0 := by
  induction ds with
  | nil => simp [pair]
  | cons d ds ih =>
    have hd' : IsDays ds := fun e he => hd e (List.mem_cons_of_mem _ he)
    rw [List.map_cons, List.sum_cons, pair_add_right, pair_rOne_day d (hd d List.mem_cons_self),
      ih hd', add_zero]

/-- **(c)** Every composite of day shifts keeps `rOne`'s frame number, for any list of days. -/
theorem days_keep_frame (ds : List Day) (hd : IsDays ds) (n : ℤ) :
    frameOf (composeShifts (ds.map dayDiff) (ofPair rOne n)) = n ∧
      wOf (composeShifts (ds.map dayDiff) (ofPair rOne n)) = rOne := by
  rw [shifts_add, shiftBy_ofPair, pair_rOne_sum ds hd, add_zero, frameOf_ofPair, wOf_ofPair]
  exact ⟨rfl, rfl⟩

/-- Contrast: the shift by a half itself moves `rOne`'s frame number by one, so it is the difference
of two halves, not a hop, that keeps it. -/
theorem hop_frame_moves (h : Fin 8 → ℤ) (hh : h ∈ nbrs rOne) (n : ℤ) :
    frameOf (shiftBy h (ofPair rOne n)) = n + 1 := by
  rw [shiftBy_ofPair, frameOf_ofPair, pair_rOne_half h hh]

end Physics.Stack.DayShiftsAdd
