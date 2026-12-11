import Physics.PutIns
import Physics.Counts.Zero
import TopDown.Floor.StreamSpread
import TopDown.Floor.RecurrenceAndArrow
import TopDown.Floor.RingWithWall
import TopDown.Bridge.LoopSign
import TopDown.Einstein.ClockRootUnique
import TopDown.Chi.ChiAlgebra

/-!
# Re-basing P1 (COUNTS) on the bottom-up construction's E0 (`Physics/Zero`)

**Records:** CRY-045
**Shows:**
- `OldCounts`: the one object the old files need under COUNTS: two real non-negative shares with sum one.
- `ofRun_rational`, `ofRun_not_irrational`: a run gives fractions, never an irrational share.
- `streamRun`, `omegaS_streamRun`, `alphaS_streamRun`, `streamRun_getD`: the old file's shares of the first `p` ticks of a stream ARE the run's shares (so the old `StreamSpread.shares_add` is `Zero.shares_add`, restated), and every run is the first `length` ticks of a stream.
- `run_spread`, `run_pm_spread`: `StreamSpread.spread` and `pm_spread` for the stream of a run, with the run's `α·ω` and `4αω = 1 - u²`.
- `ofRun_spread_le_quarter`, `ofRun_spread_zero_iff`: the old spread bounds at a run's shares.
**Does not show:**
- That a tick shows a root of E1 or its opposite at all (the definition of a run in `Physics/Zero`, a reading). Which of the two is the bit and which the tick (a naming; here `true` is the bit, as in `StreamSpread`'s `val`, `ones`).
- **Many cells.** The old COUNTS is two counts at each cell of a net; `Physics/Zero` has one run, not a net of cells.
- **Real shares.** A run gives fractions only (`ofRun_not_irrational`). Where an old theorem takes any real share it is applied at a fraction; a share that is not a fraction is not reached (that is where the reals would have to enter, BOT-115, BOT-116, BOT-117).
- **Growth in the large.** `Zero.grows_*` is a tick appended to a run, one tick; that the total grows at every place of a net is the P1 clause "the same at every place and grows".
**Rests on:** ShareBudget
-/

namespace Mixed.Bridge.CountsFromZero

open Physics.Counts.Zero Physics.PutIns

/-! ## The one object the old files need under COUNTS -/

/-- **What the old files assume under COUNTS (P1).** Two real shares, ticks `α` and bits `ω`,
non-negative, adding to one. -/
structure OldCounts where
  ticks : ℝ
  bits : ℝ
  ticks_nonneg : 0 ≤ ticks
  bits_nonneg : 0 ≤ bits
  add : ShareBudget ticks bits

/-- The shares of a nonempty run of ticks, as `OldCounts`: `α = Zero.alpha`, `ω = Zero.omega`. -/
noncomputable def OldCounts.ofRun (s : Run) (h : s ≠ []) : OldCounts where
  ticks := (alpha s : ℝ)
  bits := (omega s : ℝ)
  ticks_nonneg := Rat.cast_nonneg.mpr (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  bits_nonneg := Rat.cast_nonneg.mpr (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  add := by dsimp [ShareBudget]; exact_mod_cast shares_add s h

theorem ofRun_ticks (s : Run) (h : s ≠ []) : (OldCounts.ofRun s h).ticks = (alpha s : ℝ) := rfl

theorem ofRun_bits (s : Run) (h : s ≠ []) : (OldCounts.ofRun s h).bits = (omega s : ℝ) := rfl

/-- A run gives fractions: each share is a rational number. -/
theorem ofRun_rational (s : Run) (h : s ≠ []) :
    (∃ q : ℚ, (OldCounts.ofRun s h).ticks = q) ∧ (∃ q : ℚ, (OldCounts.ofRun s h).bits = q) :=
  ⟨⟨alpha s, rfl⟩, ⟨omega s, rfl⟩⟩

/-- So no share from a run is irrational: where the reals would enter is not here. -/
theorem ofRun_not_irrational (s : Run) (h : s ≠ []) :
    ¬ Irrational (OldCounts.ofRun s h).ticks ∧ ¬ Irrational (OldCounts.ofRun s h).bits :=
  ⟨Rat.not_irrational _, Rat.not_irrational _⟩

/-! ## The old stream's shares are the run's shares -/

/-- The first `p` ticks of a stream as a run. -/
def streamRun (b : ℕ → Bool) (p : ℕ) : Run := (List.range p).map b

theorem length_streamRun (b : ℕ → Bool) (p : ℕ) : (streamRun b p).length = p := by
  simp [streamRun]

theorem count_streamRun (b : ℕ → Bool) (p : ℕ) :
    countR (streamRun b p) = TopDown.Floor.NoGrowthNoReals.ones b p := by
  induction p with
  | zero => simp [streamRun, countR, TopDown.Floor.NoGrowthNoReals.ones]
  | succ p ih =>
    have e : TopDown.Floor.NoGrowthNoReals.ones b (p + 1)
        = TopDown.Floor.NoGrowthNoReals.ones b p + (if b p then 1 else 0) := by
      unfold TopDown.Floor.NoGrowthNoReals.ones
      rw [Finset.sum_range_succ]
    rw [e, ← ih]
    unfold streamRun countR
    rw [List.range_succ, List.map_append, List.count_append]
    cases hb : b p <;> simp [hb]

/-- The old share of bits over the first `p` ticks is the run's `ω`. -/
theorem omegaS_streamRun (b : ℕ → Bool) (p : ℕ) :
    TopDown.Floor.StreamSpread.omegaS b p = (omega (streamRun b p) : ℝ) := by
  unfold TopDown.Floor.StreamSpread.omegaS omega
  rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, count_streamRun, length_streamRun]

/-- The old share of ticks over the first `p` ticks is the run's `α`. -/
theorem alphaS_streamRun (b : ℕ → Bool) (p : ℕ) :
    TopDown.Floor.StreamSpread.alphaS b p = (alpha (streamRun b p) : ℝ) := by
  have h := count_add (streamRun b p)
  rw [count_streamRun, length_streamRun] at h
  have h' : (countM (streamRun b p) : ℝ) = (p : ℝ) - TopDown.Floor.NoGrowthNoReals.ones b p := by
    have := congrArg (Nat.cast : ℕ → ℝ) h
    push_cast at this
    linarith
  unfold TopDown.Floor.StreamSpread.alphaS alpha
  rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, h', length_streamRun]

/-- Every run is the first `length` ticks of a stream (the stream reads the run, then ticks). -/
theorem streamRun_getD (s : Run) : streamRun (fun n => s.getD n false) s.length = s := by
  apply List.ext_getElem
  · simp [streamRun]
  · intro n h1 h2
    simp [streamRun, List.getD_eq_getElem?_getD, h2]

/-- **The old spread for a run.** `StreamSpread.spread` at the stream of a run: the mean square
deviation over the run's ticks is the product `α·ω` of the run's shares. -/
theorem run_spread (s : Run) (h : s ≠ []) :
    (∑ i ∈ Finset.range s.length,
        (TopDown.Floor.StreamSpread.val (fun n => s.getD n false) i
          - (omega s : ℝ)) ^ 2) / s.length = ((alpha s * omega s : ℚ) : ℝ) := by
  have hp : 0 < s.length := List.length_pos_iff.mpr h
  have key := TopDown.Floor.StreamSpread.spread (fun n => s.getD n false) hp
  have ho := omegaS_streamRun (fun n => s.getD n false) s.length
  have ha := alphaS_streamRun (fun n => s.getD n false) s.length
  rw [streamRun_getD] at ho ha
  rw [ho, ha] at key
  push_cast
  exact key

/-- **`4αω = 1 - u²` for a run, old form.** `StreamSpread.pm_spread` at the stream of a run. -/
theorem run_pm_spread (s : Run) (h : s ≠ []) :
    4 * ((alpha s : ℝ) * (omega s : ℝ)) = 1 - ((omega s : ℝ) - (alpha s : ℝ)) ^ 2 := by
  have := four_alpha_omega s h
  rw [← mul_assoc]
  exact_mod_cast this

/-- The old spread bound at the shares of a run. -/
theorem ofRun_spread_le_quarter (s : Run) (h : s ≠ []) :
    (OldCounts.ofRun s h).ticks * (OldCounts.ofRun s h).bits ≤ 1 / 4 :=
  TopDown.Floor.StreamSpread.spread_le_quarter (OldCounts.ofRun s h).add

/-- The old spread vanishes exactly when a run is all bits or all ticks. -/
theorem ofRun_spread_zero_iff (s : Run) (h : s ≠ []) :
    (OldCounts.ofRun s h).ticks * (OldCounts.ofRun s h).bits = 0 ↔
      (OldCounts.ofRun s h).bits = 0 ∨ (OldCounts.ofRun s h).bits = 1 :=
  TopDown.Floor.StreamSpread.spread_eq_zero_iff (OldCounts.ofRun s h).add

/-! ## COS-057 (recurrence and Loschmidt): the growing total -/

/-- **The total only grows, so a run never returns.** The step "append a tick" raises the length
by one (`Zero.grows_length`), so by the old `RecurrenceAndArrow.no_return_of_clock` no run is
ever met again. -/
theorem run_never_returns (b : Bool) (s : Run) {k : ℕ} (hk : 0 < k) :
    (fun r : Run => r ++ [b])^[k] s ≠ s :=
  TopDown.Floor.RecurrenceAndArrow.no_return_of_clock (fun r : Run => r ++ [b]) List.length
    (fun r => grows_length r b) s hk

/-! ## BOT-269 (Landauer): nothing lost, and a wall that keeps only shares writes -/

/-- Appending a tick is one-to-one on runs. -/
theorem append_tick_injective (b : Bool) : Function.Injective (fun r : Run => r ++ [b]) := by
  intro x y h
  simpa using h

/-- **R1 for runs.** Two different runs stay different after any number of appended ticks. -/
theorem run_never_merges (b : Bool) {x y : Run} (h : x ≠ y) (n : ℕ) :
    (fun r : Run => r ++ [b])^[n] x ≠ (fun r : Run => r ++ [b])^[n] y :=
  TopDown.Floor.RingWithWall.lossless_never_merges _ (append_tick_injective b) n h

/-- A wall on two-tick runs that keeps only what shares can see: it sorts the run (the bit
first). -/
def sortWall (p : Bool × Bool) : Bool × Bool := (p.1 || p.2, p.1 && p.2)

/-- It sends two runs, `(true,false)` and `(false,true)`, to the same sorted run (a decide on
the four two-tick runs). -/
theorem sortWall_merges :
    (Finset.univ.filter fun s : Bool × Bool => sortWall s = (true, false)).card = 2 := by
  decide

/-- The two merged runs have the same shares. -/
theorem sort_runs_same_shares :
    alpha [true, false] = alpha [false, true] ∧ omega [true, false] = omega [false, true] := by
  constructor <;> simp [alpha, omega, countR, countM]

/-- **R2 for the sorting wall.** Any tape of `b` bits that lets the sorting wall be run backward
has `2 ≤ 2 ^ b`: the wall that forgets the order of two ticks writes at least one bit. -/
theorem sort_tape (b : ℕ) (t : Bool × Bool → Fin b → Bool)
    (hinj : Function.Injective fun s => (sortWall s, t s)) : 2 ≤ 2 ^ b := by
  have := TopDown.Floor.RingWithWall.tape_bound_bits b sortWall t hinj (true, false)
  rwa [sortWall_merges] at this

/-! ## BOT-370 (Z2 gauge): the old theorem at one place and one loop -/

open Classical in
/-- **One place, one link from the place to itself.** The old `LoopSign.classes_count`: the
classes of sign patterns, times `2 ^ places`, equal `2 ^ links * 2`. No share is used. -/
theorem one_loop_classes :
    Nat.card ((Unit → ZMod 2) ⧸
        (TopDown.Bridge.LoopSign.cob (src := fun _ : Unit => ()) (tgt := fun _ : Unit => ())).range)
      * 2 ^ Fintype.card Unit = 2 ^ Fintype.card Unit * 2 :=
  TopDown.Bridge.LoopSign.classes_count (src := fun _ : Unit => ()) (tgt := fun _ : Unit => ())
    (fun a b => ⟨by cases a; cases b; exact TopDown.Bridge.LoopSign.Walk.nil ()⟩)

open Classical in
/-- So there are exactly two classes: the loop's sign is the one thing no relabelling removes. -/
theorem one_loop_two_classes :
    Nat.card ((Unit → ZMod 2) ⧸
        (TopDown.Bridge.LoopSign.cob (src := fun _ : Unit => ()) (tgt := fun _ : Unit => ())).range)
      = 2 := by
  have h := one_loop_classes
  simp only [Fintype.card_unit] at h
  omega

/-! ## EIN-131 (proper time as the boost invariant) -/

/-- **A clock at the shares of a run.** For a run showing both roots, any clock `τ` that every
observer agrees on and that scales with the path, taken at the two shares `(ω, α)`, is
`τ(1,1)·√(α·ω)`. (The pairing of the shares with the path's two counts is a reading.) -/
theorem clock_of_run (τ : ℝ → ℝ → ℝ) (ha : TopDown.Einstein.ClockRootUnique.Agrees τ)
    (hb : TopDown.Einstein.ClockRootUnique.Scales τ) (s : Run) (hR : 0 < countR s) (hM : 0 < countM s) :
    τ (omega s : ℝ) (alpha s : ℝ) = τ 1 1 * Real.sqrt ((omega s : ℝ) * (alpha s : ℝ)) := by
  have hl : 0 < s.length := by have := count_add s; omega
  have hw : 0 < (omega s : ℝ) := by
    unfold omega
    push_cast
    exact div_pos (by exact_mod_cast hR) (by exact_mod_cast hl)
  have hal : 0 < (alpha s : ℝ) := by
    unfold alpha
    push_cast
    exact div_pos (by exact_mod_cast hM) (by exact_mod_cast hl)
  exact TopDown.Einstein.ClockRootUnique.clock_eq_root τ ha hb _ _ hw hal

/-! ## QUA-028 (Bell's value): the node at a run's shares -/

/-- The determinant of `ChiAlgebra.node` at a run's shares and no coherence is the product of the
shares; by `Zero.four_alpha_omega_mean` that is `(1 - mean²) / 4`. -/
theorem node_det_of_run (s : Run) :
    (TopDown.Chi.ChiAlgebra.node (alpha s : ℝ) (omega s : ℝ) 0 0).det
      = (((alpha s * omega s : ℚ) : ℝ) : ℂ) := by
  rw [TopDown.Chi.ChiAlgebra.product_sees]
  congr 1
  push_cast
  ring

/-- `ChiAlgebra.bell_value`, unchanged: no share, no count, no run is used in it. -/
theorem bell_value_no_counts :
    Real.cos (2 * (Real.pi / 8 - 0)) - Real.cos (2 * (3 * Real.pi / 8 - 0))
      + Real.cos (2 * (Real.pi / 8 - Real.pi / 4)) + Real.cos (2 * (3 * Real.pi / 8 - Real.pi / 4))
      = 2 * Real.sqrt 2 :=
  TopDown.Chi.ChiAlgebra.bell_value

end Mixed.Bridge.CountsFromZero
