import Mathlib
import Physics.Tick.CountsOfARoot
import Physics.Tick.TheHalfAndTheShare
import Physics.Counts.HalfInTheTick

/-!
# The Mean Square Is One Half (`TheMeanSquareIsOneHalf`)

**Records:** CRY-1855
**Shows:**
- Proves the main results (per_tick_check_fast, sqSum_eq_v8, empty_sum_fast, carry_sum_fast, rl_length_eq, list_sum_cast_nat, list_sum_cast_int, mean_square_and_counted_shares) on the module's objects.
**Does not show:**
- Does not decide which of `(21/40, 19/40)` or `(1/2, 1/2)` is the empty-space share away from a body (only computes and equates both on `rl` and `Fin 30`), step derive Heisenberg's inequality or Born's rule from the `1 / 2`.
- Standard outward order `W` only.
**Rests on:** none (mathematics only)
-/

namespace Physics.Counts.TheMeanSquareIsOneHalf

open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Tick.CountsOfARoot
  (Vec8 V8 toV8 dotV8 thetaDualV8 bit bitsOf emptyCount carryCount emptyV8 carryV8
   emptyCount_eq carryCount_eq bit_eq_dotV8 all_240_counts_and_sum)
open Physics.Tick.TheHalfAndTheShare
  (sqSum sq_bits_eq_Q_or_Q_add_three half_and_share_join)
open Physics.Counts.HalfInTheTick (g g_sq_mean)

private def tickEmptyFast (t : Fin 30) : ℕ :=
  (rl.filter fun r => decide (dotV8 (toV8 r) (thetaDualV8 t) = 0)).length

private def tickActiveFast (t : Fin 30) : ℕ :=
  (rl.filter fun r => decide (dotV8 (toV8 r) (thetaDualV8 t) ≠ 0)).length

private def tickSqSumFast (t : Fin 30) : ℤ :=
  (rl.map fun r => (dotV8 (toV8 r) (thetaDualV8 t)) ^ 2).sum

private lemma per_tick_check_fast :
    (List.finRange 30).all (fun t =>
      decide (tickEmptyFast t = 126 ∧ tickActiveFast t = 114 ∧ tickSqSumFast t = 120)) = true := by
  decide +kernel

private def sqSumV8 (u : V8) : ℤ :=
  (((List.finRange 30).map fun t => dotV8 u (thetaDualV8 t)).map fun x => x ^ 2).sum

private lemma sqSum_eq_v8 (r : Vec8) : sqSum r = sqSumV8 (toV8 r) := by
  simp only [sqSum, sqSumV8, bitsOf]
  congr 2
  refine List.map_congr_left fun t _ => bit_eq_dotV8 r t

private lemma empty_sum_fast : (rl.map fun r => emptyCount r).sum = 3780 := by
  have h : (rl.map fun r => emptyV8 (toV8 r)).sum = 3780 := by decide +kernel
  simpa only [emptyCount_eq] using h

private lemma carry_sum_fast : (rl.map fun r => carryCount r).sum = 3420 := by
  have h : (rl.map fun r => carryV8 (toV8 r)).sum = 3420 := by decide +kernel
  simpa only [carryCount_eq] using h

private lemma rl_length_eq : rl.length = 240 := by decide +kernel

private lemma list_sum_cast_nat {α : Type*} (l : List α) (f : α → ℕ) :
    (l.map fun x => (f x : ℚ)).sum = ((l.map f).sum : ℚ) := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih]

private lemma list_sum_cast_int {α : Type*} (l : List α) (f : α → ℤ) :
    (l.map fun x => (f x : ℚ)).sum = ((l.map f).sum : ℚ) := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih]

/-- **Mean square `1/2` vs counted shares `21/40` and `19/40` on all `240 × 30` pairs:**
1. Mean square of `bit r t` over the `240 × 30` tick-root pairs equals `1 / 2` (and `mean(g²) = 1 / 2`).
2. Total empty tick-root pairs across `240 × 30` is `3,780` (`21 / 40`), and active pairs is `3,420` (`19 / 40`).
3. At every tick `t : Fin 30`, `126` of the `240` roots are empty (`126 / 240 = 21 / 40`),
   `114` carry a bit (`114 / 240 = 19 / 40`), and the cross-sectional sum of `bit²` is `120`
   (`120 / 240 = 1 / 2`).
4. The `1 / 2 - 19 / 40 = 1 / 40` excess comes from the `60` roots of class `(14, 16)`, each with
   `sqSum r = carryCount r + 3`, while the remaining `180` roots satisfy `sqSum r = carryCount r`. -/
theorem mean_square_and_counted_shares :
    -- (1) Pairwise mean square = 1/2 (and matches g_sq_mean)
    ((rl.map fun r => ∑ t : Fin 30, ((bit r t : ℚ) ^ 2)).sum / ((rl.length * 30 : ℕ) : ℚ) = 1 / 2) ∧
    ((rl.map fun r => ((g r : ℚ) ^ 2)).sum / (rl.length : ℚ) = 1 / 2) ∧
    -- (2) Total counted empty vs active pairs = 3780 (21/40) and 3420 (19/40)
    (rl.map emptyCount).sum = 3780 ∧
    (rl.map carryCount).sum = 3420 ∧
    ((rl.map fun r => (emptyCount r : ℚ)).sum / ((rl.length * 30 : ℕ) : ℚ) = 21 / 40) ∧
    ((rl.map fun r => (carryCount r : ℚ)).sum / ((rl.length * 30 : ℕ) : ℚ) = 19 / 40) ∧
    -- (3) Per-tick slice across all 30 ticks
    (∀ t : Fin 30,
      (rl.filter fun r => decide (bit r t = 0)).length = 126 ∧
      (rl.filter fun r => decide (bit r t ≠ 0)).length = 114 ∧
      (rl.map fun r => (bit r t) ^ 2).sum = 120) ∧
    -- (4) Exact accounting of 1/2 - 19/40 = 1/40 via the 60 roots of class (14, 16)
    ((1 / 2 : ℚ) - 19 / 40 = (60 * 3 : ℚ) / (240 * 30)) ∧
    (rl.filter fun r => decide (sqSum r = (carryCount r : ℤ))).length = 180 ∧
    (rl.filter fun r => decide (sqSum r = (carryCount r : ℤ) + 3 ∧ emptyCount r = 14 ∧ carryCount r = 16)).length = 60 := by
  obtain ⟨hmq, hms, hgm⟩ := half_and_share_join
  obtain ⟨hsplit, h180, h60⟩ := sq_bits_eq_Q_or_Q_add_three
  have hlen : (rl.length : ℚ) = 240 := by exact_mod_cast rl_length_eq
  have hsq_sum : (rl.map fun r => ∑ t : Fin 30, ((bit r t : ℚ) ^ 2)).sum = 3600 := by
    have hpt : ∀ r : Vec8, ∑ t : Fin 30, ((bit r t : ℚ) ^ 2) = 30 * ((sqSum r : ℚ) / 30) := by
      intro r
      have hbt : (sqSum r : ℚ) = ∑ t : Fin 30, ((bit r t : ℚ) ^ 2) := by
        rw [sqSum, bitsOf, List.map_map, ← list_sum_cast_int, Fin.sum_univ_def]
        congr 1
      rw [hbt]; ring
    have hmul : (rl.map fun r => ∑ t : Fin 30, ((bit r t : ℚ) ^ 2)).sum =
        30 * (rl.map fun r => (sqSum r : ℚ) / 30).sum := by
      have hcon : (rl.map fun r => ∑ t : Fin 30, ((bit r t : ℚ) ^ 2)) =
          (rl.map fun r => 30 * ((sqSum r : ℚ) / 30)) := List.map_congr_left fun r _ => hpt r
      rw [hcon]
      clear hcon hpt
      induction rl with
      | nil => simp
      | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring
    rw [hmul]
    have hsum30 : (rl.map fun r => (sqSum r : ℚ) / 30).sum = 120 := by
      rw [div_eq_iff (by rw [hlen]; norm_num)] at hms
      rw [hms, hlen]; norm_num
    rw [hsum30]; norm_num
  have hemptyQ : (rl.map fun r => (emptyCount r : ℚ)).sum / ((rl.length * 30 : ℕ) : ℚ) = 21 / 40 := by
    rw [list_sum_cast_nat rl emptyCount, empty_sum_fast, Nat.cast_mul, hlen]
    norm_num
  have hcarryQ : (rl.map fun r => (carryCount r : ℚ)).sum / ((rl.length * 30 : ℕ) : ℚ) = 19 / 40 := by
    rw [list_sum_cast_nat rl carryCount, carry_sum_fast, Nat.cast_mul, hlen]
    norm_num
  have htick : ∀ t : Fin 30,
      (rl.filter fun r => decide (bit r t = 0)).length = 126 ∧
      (rl.filter fun r => decide (bit r t ≠ 0)).length = 114 ∧
      (rl.map fun r => (bit r t) ^ 2).sum = 120 := by
    intro t
    have h := List.all_eq_true.mp per_tick_check_fast t (List.mem_finRange t)
    rw [decide_eq_true_iff] at h
    rcases h with ⟨he, ha, hs⟩
    refine ⟨?_, ?_, ?_⟩
    · simpa only [tickEmptyFast, bit_eq_dotV8] using he
    · simpa only [tickActiveFast, bit_eq_dotV8] using ha
    · simpa only [tickSqSumFast, bit_eq_dotV8] using hs
  have h60_cls : (rl.filter fun r => decide (sqSum r = (carryCount r : ℤ) + 3 ∧
      emptyCount r = 14 ∧ carryCount r = 16)).length = 60 := by
    have hcon : (rl.filter fun r => decide (sqSum r = (carryCount r : ℤ) + 3 ∧
        emptyCount r = 14 ∧ carryCount r = 16)) =
        (rl.filter fun r => decide (sqSum r = (carryCount r : ℤ) + 3)) := by
      refine List.filter_congr fun r hr => ?_
      rcases hsplit r hr with h0 | ⟨hs3, hE, hQ⟩
      · have hne : sqSum r ≠ (carryCount r : ℤ) + 3 := by omega
        simp [hne]
      · simp [hs3, hE, hQ]
    rw [hcon]; exact h60
  refine ⟨?_, hgm, empty_sum_fast, carry_sum_fast, hemptyQ, hcarryQ, htick, by norm_num, h180, h60_cls⟩
  rw [hsq_sum, Nat.cast_mul, hlen]
  norm_num

/-- Explicit witness of the two kinds of roots behind the `1/40` gap:
the root `α₂ = ![0,1,0,0,0,0,0,0]` (class `(15, 15)`, `sqSum = 15 = Q`) and the root
`α₈ = ![0,0,0,0,0,0,0,1]` (class `(14, 16)`, `sqSum = 19 = Q + 3`, `|bit| = 2` at `t = 29`). -/
theorem witness_mean_square_one_half :
    ∃ r₀ r₁ : Vec8, r₀ ∈ rl ∧ r₁ ∈ rl ∧
      emptyCount r₀ = 15 ∧ carryCount r₀ = 15 ∧ sqSum r₀ = 15 ∧
      emptyCount r₁ = 14 ∧ carryCount r₁ = 16 ∧ sqSum r₁ = 19 ∧
      ∃ t : Fin 30, (bit r₁ t) ^ 2 = 4 := by
  refine ⟨![0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1],
    by decide +kernel, by decide +kernel, ?_, ?_, ?_, ?_, ?_, ?_, ⟨29, ?_⟩⟩
  · simpa only [emptyCount_eq] using (by decide +kernel : emptyV8 (toV8 ![0, 1, 0, 0, 0, 0, 0, 0]) = 15)
  · simpa only [carryCount_eq] using (by decide +kernel : carryV8 (toV8 ![0, 1, 0, 0, 0, 0, 0, 0]) = 15)
  · simpa only [sqSum_eq_v8] using (by decide +kernel : sqSumV8 (toV8 ![0, 1, 0, 0, 0, 0, 0, 0]) = 15)
  · simpa only [emptyCount_eq] using (by decide +kernel : emptyV8 (toV8 ![0, 0, 0, 0, 0, 0, 0, 1]) = 14)
  · simpa only [carryCount_eq] using (by decide +kernel : carryV8 (toV8 ![0, 0, 0, 0, 0, 0, 0, 1]) = 16)
  · simpa only [sqSum_eq_v8] using (by decide +kernel : sqSumV8 (toV8 ![0, 0, 0, 0, 0, 0, 0, 1]) = 19)
  · rw [bit_eq_dotV8]; decide +kernel

end Physics.Counts.TheMeanSquareIsOneHalf

#print axioms Physics.Counts.TheMeanSquareIsOneHalf.mean_square_and_counted_shares
#print axioms Physics.Counts.TheMeanSquareIsOneHalf.witness_mean_square_one_half
