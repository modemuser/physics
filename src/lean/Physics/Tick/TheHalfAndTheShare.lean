import Mathlib
import Physics.Tick.CountsOfARoot
import Physics.Counts.HalfInTheTick

/-!
# The Half and the Share (`TheHalfAndTheShare`)

**Records:** CRY-1587
**Shows:**
- Proves the main results (sqSum_eq, bitsV8_sqSum_check, sq_bits_eq_Q_or_Q_add_three, total_Q_eq_fast, total_sqSum_eq_fast, rl_len_eq, map_div30_sum, half_and_share_join) on the module's objects.
**Does not show:**
- Only the standard order `W` is covered here.
- Reading of `g_sq_mean = 1/2` as the Heisenberg uncertainty bound `σ_x σ_p ≥ 1/2` is not derived here.
**Rests on:** none (mathematics only)
-/

namespace Physics.Tick.TheHalfAndTheShare

open Matrix Physics.E8.Storeys
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Tick.CountsOfARoot
open Physics.Counts.HalfInTheTick (g g_sq_sum g_sq_mean)

/-- Sum of squared bits over one `30`-tick day of root `r`. -/
def sqSum (r : Vec8) : ℤ := ((bitsOf r).map fun x => x ^ 2).sum

private def sqSumV8 (u : V8) : ℤ := ((bitsV8 u).map fun x => x ^ 2).sum

private lemma sqSum_eq (r : Vec8) : sqSum r = sqSumV8 (toV8 r) := by
  simp only [sqSum, sqSumV8, bitsOf_eq_bitsV8]

private lemma bitsV8_sqSum_check :
    (rl.all fun r =>
      let u := toV8 r
      let Q := (carryV8 u : ℤ)
      let s := sqSumV8 u
      decide (s = Q ∨ (s = Q + 3 ∧ emptyV8 u = 14 ∧ carryV8 u = 16))) = true ∧
    (rl.filter fun r => decide (sqSumV8 (toV8 r) = (carryV8 (toV8 r) : ℤ))).length = 180 ∧
    (rl.filter fun r => decide (sqSumV8 (toV8 r) = (carryV8 (toV8 r) : ℤ) + 3)).length = 60 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- For all `240` E8 roots, `∑_{t<30} bit(r, t)^2` equals `Q(r)` for `180` roots and `Q(r) + 3`
    for the `60` roots of count class `(14, 16)`. -/
theorem sq_bits_eq_Q_or_Q_add_three :
    (∀ r ∈ rl, sqSum r = carryCount r ∨
      (sqSum r = carryCount r + 3 ∧ emptyCount r = 14 ∧ carryCount r = 16)) ∧
    (rl.filter fun r => decide (sqSum r = (carryCount r : ℤ))).length = 180 ∧
    (rl.filter fun r => decide (sqSum r = (carryCount r : ℤ) + 3)).length = 60 := by
  have h1 := bitsV8_sqSum_check
  simp only [← sqSum_eq, ← carryCount_eq, ← emptyCount_eq] at h1
  refine ⟨?_, h1.2.1, h1.2.2⟩
  intro r hr
  exact of_decide_eq_true (List.all_eq_true.mp h1.1 r hr)

private lemma total_Q_eq_fast : (rl.map fun r => (carryV8 (toV8 r) : ℤ)).sum = 3420 := by
  decide +kernel

private lemma total_sqSum_eq_fast : (rl.map fun r => sqSumV8 (toV8 r)).sum = 3600 := by
  decide +kernel

private lemma rl_len_eq : rl.length = 240 := by decide +kernel

private lemma map_div30_sum {α : Type*} (l : List α) (f : α → ℤ) :
    (l.map fun r => (f r : ℚ) / 30).sum = ((l.map f).sum : ℚ) / 30 := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.sum_cons, ih, Int.cast_add]; ring

/-- **Mean of `ω` (`19/40`) and mean square bit (`1/2`) joined**:
    the `240`-root mean of `ω(r) = Q(r)/30` is `19/40`, the `240`-root mean of `sqSum(r)/30` is `1/2`,
    and `Batch17.TheHalfInTheTick.g_sq_mean` proves `mean(g^2) = 1/2`. -/
theorem half_and_share_join :
    ((rl.map fun r => (carryCount r : ℚ) / 30).sum) / (rl.length : ℚ) = 19 / 40 ∧
    ((rl.map fun r => (sqSum r : ℚ) / 30).sum) / (rl.length : ℚ) = 1 / 2 ∧
    ((rl.map fun a => ((g a : ℚ) ^ 2)).sum) / (rl.length : ℚ) = 1 / 2 := by
  have total_Q_eq : (rl.map fun r => (carryCount r : ℤ)).sum = 3420 := by
    simpa only [← carryCount_eq] using total_Q_eq_fast
  have total_sqSum_eq : (rl.map sqSum).sum = 3600 := by
    simpa only [← sqSum_eq] using total_sqSum_eq_fast
  have hq : (rl.map fun r => (carryCount r : ℚ) / 30).sum = (3420 : ℚ) / 30 := by
    have h1 := map_div30_sum rl (fun r => (carryCount r : ℤ))
    have h2 : (rl.map fun r => ((carryCount r : ℤ) : ℚ) / 30) =
        (rl.map fun r => (carryCount r : ℚ) / 30) := by
      simp only [Int.cast_natCast]
    rw [← h2, h1, total_Q_eq]
    norm_num
  have hs : (rl.map fun r => (sqSum r : ℚ) / 30).sum = (3600 : ℚ) / 30 := by
    rw [map_div30_sum rl sqSum, total_sqSum_eq]
    norm_num
  have hl : (rl.length : ℚ) = 240 := by exact_mod_cast rl_len_eq
  refine ⟨?_, ?_, g_sq_mean⟩
  · rw [hq, hl]; norm_num
  · rw [hs, hl]; norm_num

end Physics.Tick.TheHalfAndTheShare
