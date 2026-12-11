import Mixed.Bridge.FourIsAChi
import Mixed.Bridge.CountsFromZero
import TopDown.Chi.LinesAndTables
import TopDown.Chi.LinesFrame

/-!
# Two tables on the roof: what the roof's two fours supply of the old "two tables a cell", and what they cannot

**Records:** CRY-119
**Shows:**
- (1) T-lines, geometry, MET. `cosA_eq`, `cosB_eq`: each of the roof's two fours, through its four alike vectors `aA k`, `aB k` (`FourAlikeNet`), has exactly the old lines' cosine table (`oldCos`); `lines_dot`: in the coordinates `hA n` the vector `aA k` is the old step `oldLine k = four k` (`aA_is_steps`, cited) and.
- (2) T-budget, MET, but by E1 and not by the roof. `two_counts_tables`: any two shares-pairs of budget one (`CountsFromZero.OldCounts`; two runs of ticks supply them: `two_runs_tables`) are handed to the old two-table theorems `ChargeOnLines.tables_tick_alike` (both tickings are a half) and.
- (3) T-lines, the cross cosine, the OBSTRUCTION to "the two fours are the two tables". `fours_orthogonal`, `aA_aB_orthogonal`: every wire of the first four is at right angles to every wire of the second, and so every alike vector `aA k` to every `aB l`.
- (4) T-links and the amounts, the second obstruction, a dichotomy (two of the 48 isometries of the threes are checked here; by hand every one falls in one of the two cases, carrying the four steps to themselves or to their opposites).
- (5) T-coupling. The only thing in the roof that touches both fours is the place rule's root `rho`: `rho_pairs_each_wire` (it pairs with each of the eight wires by one) and `rule_not_a_wire`: the rule sends no wire to a wire (`ruleV (uP i)` is none of the eight `uP j`; so the rule does not carry one link's amount to a.
**Does not show:**
- Nothing new from bits and ticks. The frame of the roof, which four is first, the coordinates `hA n`, `hB n` of each four's three are `FourIsAChi`'s choices. NEW HERE and put in (a choice, named): the identification of the two threes, `hA n` with `hB n` (call it plus) or with `-hB n` (call it minus).
**Rests on:** none (mathematics only)
-/

namespace Mixed.Bridge.TwoTablesOnTheRoof

open Physics.E8.Storeys Matrix Physics.Counts Physics.E8 Mixed.Bridge.RoofIsThePlace Mixed.Bridge.FourAlikeNet
  Mixed.Bridge.FourIsAChi TopDown.Chi.LinesAndTables TopDown.Chi.ChargeOnLines
  Mixed.Bridge.CountsFromZero Physics.Counts.Zero TopDown.Rule.TickAsRounds

/-! ## (1) The old lines are each four's alike vectors -/

/-- The old lines' cosines: one on a line, minus a third between two (plain meaning of
`FourAlikeNet.four_gram`). -/
noncomputable def oldCos (k l : Fin 4) : ℝ := if k = l then 1 else -1 / 3

/-- The roof's cosine between two lines of the first four: the form of the alike vectors over 12. -/
noncomputable def cosA (k l : Fin 4) : ℝ := (Physics.E8.FirstFiveStoreys.pair (aA k) (aA l) : ℝ) / 12

/-- The same for the second four. -/
noncomputable def cosB (k l : Fin 4) : ℝ := (Physics.E8.FirstFiveStoreys.pair (aB k) (aB l) : ℝ) / 12

/-- The roof's cosine between a line of the first four and a line of the second. -/
noncomputable def cosAB (k l : Fin 4) : ℝ := (Physics.E8.FirstFiveStoreys.pair (aA k) (aB l) : ℝ) / 12

/-- The old lines as vectors of three numbers: the old steps. -/
def oldLine (k : Fin 4) : Fin 3 → ℝ := fun n => (four k n : ℝ)

theorem cosA_eq (k l : Fin 4) : cosA k l = oldCos k l := by
  unfold cosA oldCos
  rw [aA_gram k l]
  split_ifs <;> norm_num

theorem cosB_eq (k l : Fin 4) : cosB k l = oldCos k l := by
  unfold cosB oldCos
  rw [aB_gram k l]
  split_ifs <;> norm_num

theorem cosA_symm (k l : Fin 4) : cosA k l = cosA l k := by
  rw [cosA_eq, cosA_eq]; unfold oldCos
  by_cases h : k = l
  · subst h; rfl
  · have h' : ¬ l = k := fun e => h e.symm
    simp [h, h']

/-- **The old lines' dot product is three times the roof's cosine.** -/
theorem lines_dot (k l : Fin 4) :
    TopDown.Chi.LinesFrame.dot (oldLine k) (oldLine l) = 3 * cosA k l := by
  have h : (four k 0 * four l 0 + four k 1 * four l 1 + four k 2 * four l 2 : ℤ) =
      if k = l then 3 else -1 := by
    simpa [dotProduct, Fin.sum_univ_three] using four_gram k l
  have hR := congrArg (Int.cast : ℤ → ℝ) h
  push_cast at hR
  unfold TopDown.Chi.LinesFrame.dot oldLine
  rw [cosA_eq]; unfold oldCos
  split_ifs at hR ⊢ <;> linarith

/-- **In the coordinates of each four's three, the alike vectors are the old steps** (cited). -/
theorem alike_are_old_steps : (∀ a : Fin 4, aA a = four a 0 • hA 0 + four a 1 • hA 1 + four a 2 • hA 2) ∧
    (∀ a : Fin 4, aB a = four a 0 • hB 0 + four a 1 • hB 1 + four a 2 • hB 2) := aA_is_steps

/-- **Old `swap_transposes` on the roof's lines.** -/
theorem crossM_swap (tp xp tm xm : Fin 4 → ℝ) (k l : Fin 4) :
    crossM cosA tm xm tp xp k l = crossM cosA tp xp tm xm l k :=
  swap_transposes cosA cosA_symm tp xp tm xm k l

/-- **Old `odd_part_budget_one` on the roof's lines.** -/
theorem odd_part_on_roof (up um : Fin 4 → ℝ) (k l : Fin 4) :
    crossM cosA (fun _ => 1 / 2) (fun i => up i / 2) (fun _ => 1 / 2) (fun i => um i / 2) k l -
        crossM cosA (fun _ => 1 / 2) (fun i => up i / 2) (fun _ => 1 / 2)
          (fun i => um i / 2) l k =
      -(cosA k l / 4) * (up k * um l - up l * um k) :=
  odd_part_budget_one cosA cosA_symm up um k l

/-- **Old `one_shape_no_odd` on the roof's lines.** -/
theorem one_shape_on_roof (up : Fin 4 → ℝ) (lam : ℝ) (k l : Fin 4) :
    crossM cosA (fun _ => 1 / 2) (fun i => up i / 2) (fun _ => 1 / 2)
        (fun i => lam * up i / 2) k l -
      crossM cosA (fun _ => 1 / 2) (fun i => up i / 2) (fun _ => 1 / 2)
        (fun i => lam * up i / 2) l k = 0 :=
  one_shape_no_odd cosA cosA_symm up lam k l

/-- **The counts.** (line, table, `t` or `x`): 16 amounts; one table, (line, `t` or `x`): 8; the
roof's wires: 8. -/
theorem amounts : Fintype.card (Fin 4 × Bool × Bool) = 16 ∧ Fintype.card (Fin 4 × Bool) = 8 ∧
    Fintype.card (Fin 8) = 8 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [Fintype.card_prod]

/-! ## (2) The budget half: two runs of E1 -/

/-- **Two shares-pairs of budget one are two tables for the old two-table theorems.** -/
theorem two_counts_tables (p m : OldCounts) :
    (tableT p.ticks p.bits = 1 / 2 ∧ tableT m.ticks m.bits = 1 / 2) ∧
      tableX p.ticks p.bits - tableX m.ticks m.bits = m.ticks * p.bits - p.ticks * m.bits :=
  ⟨tables_tick_alike _ _ _ _ p.add m.add, potential_is_direction_difference _ _ _ _ p.add m.add⟩

/-- **Two runs of ticks supply the two tables' shares.** -/
theorem two_runs_tables (s t : Run) (hs : s ≠ []) (ht : t ≠ []) :
    (tableT (OldCounts.ofRun s hs).ticks (OldCounts.ofRun s hs).bits = 1 / 2 ∧
        tableT (OldCounts.ofRun t ht).ticks (OldCounts.ofRun t ht).bits = 1 / 2) ∧
      tableX (OldCounts.ofRun s hs).ticks (OldCounts.ofRun s hs).bits -
          tableX (OldCounts.ofRun t ht).ticks (OldCounts.ofRun t ht).bits =
        (OldCounts.ofRun t ht).ticks * (OldCounts.ofRun s hs).bits -
          (OldCounts.ofRun s hs).ticks * (OldCounts.ofRun t ht).bits :=
  two_counts_tables _ _

/-! ## (3) The two fours do not meet: the obstruction to "two fours are two tables" -/

theorem fours_orthogonal : ∀ a b : Fin 4, Physics.E8.FirstFiveStoreys.pair (wiresA a) (wiresB b) = 0 := by
  decide +kernel

theorem aA_aB_orthogonal : ∀ a b : Fin 4, Physics.E8.FirstFiveStoreys.pair (aA a) (aB b) = 0 := by
  decide +kernel

theorem cosAB_zero (k l : Fin 4) : cosAB k l = 0 := by
  unfold cosAB; rw [aA_aB_orthogonal k l]; simp

/-- **On the roof's own cross cosine the odd part is nothing, for every field.** -/
theorem roof_cross_no_odd (up um : Fin 4 → ℝ) (k l : Fin 4) :
    crossM cosAB (fun _ => 1 / 2) (fun i => up i / 2) (fun _ => 1 / 2) (fun i => um i / 2) k l -
        crossM cosAB (fun _ => 1 / 2) (fun i => up i / 2) (fun _ => 1 / 2)
          (fun i => um i / 2) l k = 0 := by
  unfold crossM; rw [cosAB_zero k l, cosAB_zero l k]; ring

/-- **With the old cosines (the two tables on the same lines) the odd part is there.** -/
theorem identified_has_odd : ∃ (up um : Fin 4 → ℝ) (k l : Fin 4),
    crossM cosA (fun _ => 1 / 2) (fun i => up i / 2) (fun _ => 1 / 2) (fun i => um i / 2) k l -
        crossM cosA (fun _ => 1 / 2) (fun i => up i / 2) (fun _ => 1 / 2)
          (fun i => um i / 2) l k ≠ 0 := by
  refine ⟨fun i => if i = 0 then 1 else 0, fun i => if i = 1 then 1 else 0, 0, 1, ?_⟩
  rw [odd_part_on_roof, cosA_eq]
  norm_num [oldCos]

/-- **The two threes are isometric under `hA n ↦ hB n`**: the identification is possible. -/
theorem iso_on_threes : ∀ n m : Fin 3, Physics.E8.FirstFiveStoreys.pair (hA n) (hA m) = Physics.E8.FirstFiveStoreys.pair (hB n) (hB m) ∧
    Physics.E8.FirstFiveStoreys.pair (hA n) (hA m) = if n = m then 4 else 0 := by
  decide +kernel

/-! ## (4) Eight links or two tables on four lines, not both -/

/-- **The directions of the eight wires** with the minus identification (`hA n ↦ -hB n`): the first
four's steps, then the second four's with their sign turned. -/
def wireDir : Fin 8 → V3 :=
  ![four 0, four 1, four 2, four 3, -four 0, -four 1, -four 2, -four 3]

/-- **The directions with the plus identification**: each four's steps, the same four twice. -/
def wireDirPlain : Fin 8 → V3 :=
  ![four 0, four 1, four 2, four 3, four 0, four 1, four 2, four 3]

/-- **The wires' directions in each four's own coordinates are the old steps** (cited): a wire is
half the four's one plus the steps on its three. -/
theorem wire_dirs_in_frame : (∀ a : Fin 4, (2 : ℤ) • wiresA a =
      dA + four a 0 • hA 0 + four a 1 • hA 1 + four a 2 • hA 2) ∧
    (∀ a : Fin 4, (2 : ℤ) • wiresB a =
      dB + four a 0 • hB 0 + four a 1 • hB 1 + four a 2 • hB 2) := wire_is_one_and_steps

/-- **`wireDir` is the steps for the first four and their opposites for the second.** -/
theorem wireDir_def : ∀ n : Fin 3, wireDir 0 n = four 0 n ∧ wireDir 1 n = four 1 n ∧
    wireDir 2 n = four 2 n ∧ wireDir 3 n = four 3 n ∧ wireDir 4 n = -four 0 n ∧
    wireDir 5 n = -four 1 n ∧ wireDir 6 n = -four 2 n ∧ wireDir 7 n = -four 3 n := by
  decide +kernel

/-- **Minus identification: every one of the old net's eight links is some wire's direction.** -/
theorem wireDir_onto_steps : ∀ l : Link, ∃ i : Fin 8, wireDir i = stepOf l := by decide +kernel

/-- **And every wire's direction is one of the old net's eight links.** -/
theorem wireDir_into_steps : ∀ i : Fin 8, ∃ l : Link, stepOf l = wireDir i := by decide +kernel

/-- **Eight different directions: the eight wires are the eight links, four lines forward and
back.** -/
theorem wireDir_injective : ∀ i j : Fin 8, wireDir i = wireDir j → i = j := by decide +kernel

/-- **Plus identification: only four directions, each twice.** -/
theorem plain_not_injective : wireDirPlain 0 = wireDirPlain 4 ∧ (0 : Fin 8) ≠ 4 := by
  decide +kernel

/-! ## (5) What couples the two fours -/

/-- **The place rule's root pairs with each of the eight wires by one.** -/
theorem rho_pairs_each_wire : ∀ i : Fin 8, Physics.E8.FirstFiveStoreys.pair rho (uP i) = 1 := by
  intro i
  rw [← wire_coord]
  exact congrFun rho_wires i

/-- **The rule sends no wire to a wire.** It does not carry one link's amount to a partner link. -/
theorem rule_not_a_wire : ∀ i j : Fin 8, ruleV (uP i) ≠ uP j := by decide +kernel

#print axioms cosA_eq
#print axioms lines_dot
#print axioms roof_cross_no_odd
#print axioms identified_has_odd
#print axioms wireDir_onto_steps
#print axioms rule_not_a_wire
#print axioms two_counts_tables

end Mixed.Bridge.TwoTablesOnTheRoof
