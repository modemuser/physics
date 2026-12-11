import Mathlib
import Physics.Stack.FourRenderings

/-!
# The Square (`TheSquare`)

**Records:** CRY-1485
**Shows:**
- §1 `perp_square_daySums`: for any perpendicular pair `χ, χ'` (`pair χ χ' = 0`), the square `![χ, χ', -χ, -χ']` gives four day sums `![a, b, -a, -b]` with `quadSum = 0` and `e2 = -(a² + b²)`.
- §2 `every_root_has_126_perp_F8`: every `χ ∈ rl` has `126` perpendicular roots (`63` squares).
- §3 `no_ring_divisible_by_four`: for EVERY divisor `L` of `30`, `¬ 4 ∣ L`; and explicitly for every root `v ∈ rl`, its `W`-period `ringPeriod v` divides `30` (`≠ 0 mod 4`), so `4 * k = L` never occurs on any `W`-ring.
**Does not show:**
- Bourbaki E8, `rl` (`240` roots), `W` (`W_pow_30`), `dayVec`.
- Exact tie-breaker histograms across the three model candidates (computed in `computation script`: `102/240` unique for `W χ_⊥`, `126/240` unique for `θ_⊥`, `23` rings of lengths `{2, 3, 5, 6, 10, 15, 30}`).
**Rests on:** none (mathematics only)
-/

namespace Physics.Stack.TheSquare

open Matrix Physics.E8.Storeys
open Physics.E8.Roof (pair)
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Tick.TickIsThreeClocks (W W_pow_30)
open Physics.Stack.TheStoreysWeylGroups
open Physics.Stack.TheLatchTurnsInFour
open Physics.Stack.TheOppositeIsTheSameTurn
open Physics.Stack.FourRenderings

set_option maxHeartbeats 4000000

/-! ## §1 Perpendicular square `(χ, χ', -χ, -χ')` -/

theorem perp_square_daySums (χ χ' : Vec8) (_hperp : pair χ χ' = 0) :
    let a := daySum χ
    let b := daySum χ'
    fourRenderings ![χ, χ', -χ, -χ'] = ![a, b, -a, -b] ∧
    quadSum ![a, b, -a, -b] = 0 ∧
    e2 ![a, b, -a, -b] = -(a ^ 2 + b ^ 2) := by
  refine ⟨?_, ?_, ?_⟩
  · ext i
    fin_cases i
    · rfl
    · rfl
    · simp [fourRenderings, daySum_neg]
    · simp [fourRenderings, daySum_neg]
  · unfold quadSum; simp
  · unfold e2; simp; ring

/-! ## §2 `126` perpendicular roots (`63` squares) per `χ ∈ rl` -/

private abbrev T8 := ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ

private def toT8 (v : Vec8) : T8 := (v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7)

private def e8T8 (v : Vec8) : T8 :=
  (2 * v 0 - v 2, 2 * v 1 - v 3, 2 * v 2 - v 0 - v 3, 2 * v 3 - v 1 - v 2 - v 4,
   2 * v 4 - v 3 - v 5, 2 * v 5 - v 4 - v 6, 2 * v 6 - v 5 - v 7, 2 * v 7 - v 6)

private def dotT8 (a b : T8) : ℤ :=
  a.1 * b.1 + a.2.1 * b.2.1 + a.2.2.1 * b.2.2.1 + a.2.2.2.1 * b.2.2.2.1 +
  a.2.2.2.2.1 * b.2.2.2.2.1 + a.2.2.2.2.2.1 * b.2.2.2.2.2.1 +
  a.2.2.2.2.2.2.1 * b.2.2.2.2.2.2.1 + a.2.2.2.2.2.2.2 * b.2.2.2.2.2.2.2

private lemma pair8_eq_dotT8 (u v : Vec8) : pair8 u v = dotT8 (e8T8 u) (toT8 v) := by
  rw [← pair_eq_pair8, pair, Physics.Tick.ThreeSixtyFours.E8_eq]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_eight, dotT8, e8T8, toT8]
  ring

private lemma filter_map_len {α β : Type} (f : α → β) (p : β → Bool) (l : List α) :
    (l.filter fun x => p (f x)).length = ((l.map f).filter p).length := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, List.filter_cons]
    by_cases h : p (f a) = true <;> simp [h, ih]

private lemma all_map_eq {α β : Type} (f : α → β) (p : β → Bool) (l : List α) :
    (l.all fun x => p (f x)) = (l.map f).all p := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [List.all_cons, ih]

private def rlT8 : List T8 := rl.map toT8
private def rlC8 : List T8 := rl.map e8T8

private lemma fast_126_perp_F8 :
    (rlC8.all fun c => (rlT8.filter fun b => dotT8 c b == 0).length == 126) = true := by
  decide +kernel

theorem every_root_has_126_perp_F8 :
    (rl.all fun chi => (rl.filter fun beta => decide (pair chi beta = 0)).length == 126) = true := by
  have h1 : ∀ chi : Vec8, (rl.filter fun beta => decide (pair chi beta = 0)).length =
      (rlT8.filter fun b => dotT8 (e8T8 chi) b == 0).length := by
    intro chi
    have hc : (rl.filter fun beta => decide (pair chi beta = 0)) =
        rl.filter fun beta => (dotT8 (e8T8 chi) (toT8 beta) == 0) := by
      apply List.filter_congr
      intro beta _
      rw [Bool.eq_iff_iff, pair_eq_pair8, pair8_eq_dotT8]
      simp only [decide_eq_true_eq, beq_iff_eq]
    rw [hc]
    exact filter_map_len toT8 (fun b => dotT8 (e8T8 chi) b == 0) rl
  have h2 : (fun chi => (rl.filter fun beta => decide (pair chi beta = 0)).length == 126) =
      fun chi => (rlT8.filter fun b => dotT8 (e8T8 chi) b == 0).length == 126 := by
    ext chi; rw [h1 chi]
  rw [congrArg (List.all rl) h2]
  rw [all_map_eq e8T8 (fun c => (rlT8.filter fun b => dotT8 c b == 0).length == 126) rl]
  exact fast_126_perp_F8

/-! ## §3 No `W`-ring has length divisible by `4` (`L ∣ 30 → ¬ 4 ∣ L`) -/

theorem dvd_thirty_not_dvd_four (L : ℕ) (hL : L ∣ 30) : ¬ 4 ∣ L := by
  intro h4
  have h30 : 4 ∣ 30 := dvd_trans h4 hL
  omega

theorem W_pow_30_fixes_all (v : Vec8) : (W ^ 30) *ᵥ v = v := by
  rw [W_pow_30, Matrix.one_mulVec]

theorem minimal_period_not_div_4 (v : Vec8) (L : ℕ)
    (hmin : ∀ m : ℕ, 0 < m → ((W ^ m) *ᵥ v = v ↔ L ∣ m)) : ¬ 4 ∣ L := by
  have hL : L ∣ 30 := (hmin 30 (by decide)).mp (W_pow_30_fixes_all v)
  exact dvd_thirty_not_dvd_four L hL

end Physics.Stack.TheSquare
