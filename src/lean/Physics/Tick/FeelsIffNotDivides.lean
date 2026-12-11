import Mathlib
import Physics.Tick.TickIsThreeClocks

/-!
# A root feels a clock iff its prime does not divide `⟨α, b⟩`

**Records:** CRY-1015, CRY-1037
**Shows:**
- Shown (exact linear algebra & `240`-root decidable verification; no `sorry`, no `axiom`, no `native_decide`).**
- `clock_annihilates_iff`: for EVERY `v : Fin 8 → ℤ`, `P_p_30 *ᵥ v = 0 ↔ W^{30/p} *ᵥ v = v` for `p ∈ {2, 3, 5}`.
- `pair_b_zero_roots`, `pair_b_zero_iff`: `28` roots have `⟨r, b⟩ = 0`, and for `r ∈ rl`, `⟨r, b⟩ = 0` iff `r` lies in one of the three pure-clock spaces (`2` in `im P2_30`, `6` in `im P3_30`, `20` in `im P5_30`).
- `feels_iff_not_divides`: for `r ∈ rl` with `⟨r, b⟩ ≠ 0` (`212` roots ONLY), `P_p_30 *ᵥ r = 0 ↔ p ∣ ⟨r, b⟩` for `p ∈ {2, 3, 5}` (this equivalence does NOT hold for all `240` roots: on the `28` roots with `⟨r, b⟩ = 0`, `2, 3, 5` all divide `0`, yet the `2`, `6`, `20` roots in `im P2_30`, `im P3_30`, `im P5_30` feel `p =.
- `clock_not_felt_counts`: exact counts of roots NOT feeling `p = 2, 3, 5` are `126, 72, 20`.
**Does not show:**
- `E8Storeys.E8`, `ThreeAndFamilies.rl`, and `TickIsThreeClocks` (`W`, `b`, `P2_30`, `P3_30`, `P5_30`).
- Outward order only (`DayOutFromHub.outOrder`); the other `255` orientations are not shown.
- Classification over arbitrary non-root vectors of `E8` (`P_p *ᵥ v = 0 ↔ p ∣ ⟨v, b⟩` uses `⟨r, r⟩ = 2`).
**Rests on:** none (mathematics only)
-/

namespace Physics.Tick.FeelsIffNotDivides

open Matrix Physics.E8.Storeys
open Physics.E8.Roof (pair)
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Tick.TickIsThreeClocks

private lemma kernel_iff_aux (P D Q : Matrix (Fin 8) (Fin 8) ℤ) (c : ℤ) (_hc : c ≠ 0)
    (h1 : P = c • (Q * D)) (h2 : D * P = (30 : ℤ) • D) (v : Fin 8 → ℤ) :
    P *ᵥ v = 0 ↔ D *ᵥ v = 0 := by
  constructor
  · intro hp
    have h30 : (30 : ℤ) • (D *ᵥ v) = 0 := by
      rw [← Matrix.smul_mulVec, ← h2, ← Matrix.mulVec_mulVec, hp, Matrix.mulVec_zero]
    exact (smul_eq_zero.mp h30).resolve_left (by decide)
  · intro hd
    rw [h1, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hd, Matrix.mulVec_zero, smul_zero]

private lemma mulVec_sub_one_eq_zero (M : Matrix (Fin 8) (Fin 8) ℤ) (v : Fin 8 → ℤ) :
    (M - 1) *ᵥ v = 0 ↔ M *ᵥ v = v := by
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero]

/-- For every `v : Fin 8 → ℤ`, `v` annihilates `P_p` iff `W^{30/p}` fixes `v`. -/
theorem clock_annihilates_iff (v : Fin 8 → ℤ) :
    (P2_30 *ᵥ v = 0 ↔ W15 *ᵥ v = v) ∧
    (P3_30 *ᵥ v = 0 ↔ W10 *ᵥ v = v) ∧
    (P5_30 *ᵥ v = 0 ↔ W6 *ᵥ v = v) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := kernel_iff_aux P2_30 (W15 - 1) 1 (-15) (by decide)
      (by decide +kernel) (by decide +kernel) v
    exact h.trans (mulVec_sub_one_eq_zero W15 v)
  · have h := kernel_iff_aux P3_30 (W10 - 1) (W10 + (2 : ℤ) • 1) (-10) (by decide)
      (by decide +kernel) (by decide +kernel) v
    exact h.trans (mulVec_sub_one_eq_zero W10 v)
  · have h := kernel_iff_aux P5_30 (W6 - 1) ((4 : ℤ) • 1 + (3 : ℤ) • W6 + (2 : ℤ) • W12 + W18)
      (-6) (by decide) (by decide +kernel) (by decide +kernel) v
    exact h.trans (mulVec_sub_one_eq_zero W6 v)

/-- Exactly `28` roots have `⟨r, b⟩ = 0`, and each lies purely in one of the three clock spaces
(`im P2_30`, `im P3_30`, or `im P5_30`); see `pair_b_zero_iff` for the exact set equality. -/
theorem pair_b_zero_roots :
    (rl.filter fun r => decide (pair r b = 0)).length = 28 ∧
    ∀ r ∈ rl, pair r b = 0 →
      (P1_30 *ᵥ r = 0 ∧
        (P2_30 *ᵥ r = 30 • r ∨ P3_30 *ᵥ r = 30 • r ∨ P5_30 *ᵥ r = 30 • r)) := by
  refine ⟨by decide +kernel, ?_⟩
  have hall : (rl.all fun r =>
      decide (pair r b = 0 →
        P1_30 *ᵥ r = 0 ∧ (P2_30 *ᵥ r = 30 • r ∨ P3_30 *ᵥ r = 30 • r ∨ P5_30 *ᵥ r = 30 • r))) = true := by
    decide +kernel
  intro r hr
  exact of_decide_eq_true (List.all_eq_true.mp hall r hr)

/-- Exact set equality on `rl`: `⟨r, b⟩ = 0` iff `r` lies in `im P2_30 ∪ im P3_30 ∪ im P5_30`. -/
theorem pair_b_zero_iff :
    ∀ r ∈ rl, pair r b = 0 ↔
      (P1_30 *ᵥ r = 0 ∧
        (P2_30 *ᵥ r = 30 • r ∨ P3_30 *ᵥ r = 30 • r ∨ P5_30 *ᵥ r = 30 • r)) := by
  have hall : (rl.all fun r =>
      decide (pair r b = 0 ↔
        P1_30 *ᵥ r = 0 ∧ (P2_30 *ᵥ r = 30 • r ∨ P3_30 *ᵥ r = 30 • r ∨ P5_30 *ᵥ r = 30 • r))) = true := by
    decide +kernel
  intro r hr
  exact of_decide_eq_true (List.all_eq_true.mp hall r hr)

/-- A root `r ∈ rl` with `f = ⟨r, b⟩ ≠ 0` fails to feel clock `p` iff `p ∣ ⟨r, b⟩` (`p ∈ {2, 3, 5}`). -/
theorem feels_iff_not_divides :
    ∀ r ∈ rl, pair r b ≠ 0 →
      (P2_30 *ᵥ r = 0 ↔ pair r b % 2 = 0) ∧
      (P3_30 *ᵥ r = 0 ↔ pair r b % 3 = 0) ∧
      (P5_30 *ᵥ r = 0 ↔ pair r b % 5 = 0) := by
  have hall : (rl.all fun r =>
      decide (pair r b ≠ 0 →
        (P2_30 *ᵥ r = 0 ↔ pair r b % 2 = 0) ∧
        (P3_30 *ᵥ r = 0 ↔ pair r b % 3 = 0) ∧
        (P5_30 *ᵥ r = 0 ↔ pair r b % 5 = 0))) = true := by
    decide +kernel
  intro r hr
  exact of_decide_eq_true (List.all_eq_true.mp hall r hr)

/-- Number of E8 roots NOT feeling clocks `2, 3, 5` are `126, 72, 20` respectively. -/
theorem clock_not_felt_counts :
    (rl.filter fun r => decide (P2_30 *ᵥ r = 0)).length = 126 ∧
    (rl.filter fun r => decide (P3_30 *ᵥ r = 0)).length = 72 ∧
    (rl.filter fun r => decide (P5_30 *ᵥ r = 0)).length = 20 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- Bitmask of clocks `{2, 3, 5}` felt by root `r`. -/
def feelsMask (r : Fin 8 → ℤ) : ℕ :=
  (if P2_30 *ᵥ r = 0 then 0 else 1) +
  (if P3_30 *ᵥ r = 0 then 0 else 2) +
  (if P5_30 *ᵥ r = 0 then 0 else 4)

private def feelsMaskFast (r : Fin 8 → ℤ) : ℕ :=
  (if W15 *ᵥ r = r then 0 else 1) +
  (if W10 *ᵥ r = r then 0 else 2) +
  (if W6 *ᵥ r = r then 0 else 4)

private lemma feelsMask_eq_fast (r : Fin 8 → ℤ) : feelsMask r = feelsMaskFast r := by
  have hc := clock_annihilates_iff r
  simp only [feelsMask, feelsMaskFast, hc.1, hc.2.1, hc.2.2]

private lemma felt_c0 : (rl.filter fun r => decide (feelsMaskFast r = 0)).length = 0 := by decide +kernel
private lemma felt_c1 : (rl.filter fun r => decide (feelsMaskFast r = 1)).length = 2 := by decide +kernel
private lemma felt_c2 : (rl.filter fun r => decide (feelsMaskFast r = 2)).length = 6 := by decide +kernel
private lemma felt_c3 : (rl.filter fun r => decide (feelsMaskFast r = 3)).length = 12 := by decide +kernel
private lemma felt_c4 : (rl.filter fun r => decide (feelsMaskFast r = 4)).length = 30 := by decide +kernel
private lemma felt_c5 : (rl.filter fun r => decide (feelsMaskFast r = 5)).length = 40 := by decide +kernel
private lemma felt_c6 : (rl.filter fun r => decide (feelsMaskFast r = 6)).length = 90 := by decide +kernel
private lemma felt_c7 : (rl.filter fun r => decide (feelsMaskFast r = 7)).length = 60 := by decide +kernel

/-- Exact root counts by felt subset: `(2):2, (3):6, (5):30, (2,3):12, (2,5):40, (3,5):90, (2,3,5):60`. -/
theorem felt_set_counts :
    (rl.filter fun r => decide (feelsMask r = 0)).length = 0 ∧
    (rl.filter fun r => decide (feelsMask r = 1)).length = 2 ∧
    (rl.filter fun r => decide (feelsMask r = 2)).length = 6 ∧
    (rl.filter fun r => decide (feelsMask r = 4)).length = 30 ∧
    (rl.filter fun r => decide (feelsMask r = 3)).length = 12 ∧
    (rl.filter fun r => decide (feelsMask r = 5)).length = 40 ∧
    (rl.filter fun r => decide (feelsMask r = 6)).length = 90 ∧
    (rl.filter fun r => decide (feelsMask r = 7)).length = 60 := by
  simp only [feelsMask_eq_fast]
  exact ⟨felt_c0, felt_c1, felt_c2, felt_c4, felt_c3, felt_c5, felt_c6, felt_c7⟩

/-- Product of the felt primes of a root `r`. -/
def retTime (r : Fin 8 → ℤ) : ℕ :=
  (if P2_30 *ᵥ r = 0 then 1 else 2) *
  (if P3_30 *ᵥ r = 0 then 1 else 3) *
  (if P5_30 *ᵥ r = 0 then 1 else 5)

private def W4 : Matrix (Fin 8) (Fin 8) ℤ := W2 * W2
private def W7 : Matrix (Fin 8) (Fin 8) ℤ := W6 * W
private def W8 : Matrix (Fin 8) (Fin 8) ℤ := W6 * W2
private def W9 : Matrix (Fin 8) (Fin 8) ℤ := W6 * W3
private def W11 : Matrix (Fin 8) (Fin 8) ℤ := W10 * W
private def W13 : Matrix (Fin 8) (Fin 8) ℤ := W12 * W
private def W14 : Matrix (Fin 8) (Fin 8) ℤ := W12 * W2
private def W16 : Matrix (Fin 8) (Fin 8) ℤ := W15 * W
private def W17 : Matrix (Fin 8) (Fin 8) ℤ := W15 * W2
private def W19 : Matrix (Fin 8) (Fin 8) ℤ := W18 * W
private def W21 : Matrix (Fin 8) (Fin 8) ℤ := W20 * W
private def W22 : Matrix (Fin 8) (Fin 8) ℤ := W20 * W2
private def W23 : Matrix (Fin 8) (Fin 8) ℤ := W20 * W3
private def W25 : Matrix (Fin 8) (Fin 8) ℤ := W24 * W
private def W26 : Matrix (Fin 8) (Fin 8) ℤ := W24 * W2
private def W27 : Matrix (Fin 8) (Fin 8) ℤ := W24 * W3
private def W28 : Matrix (Fin 8) (Fin 8) ℤ := W24 * W4
private def W29 : Matrix (Fin 8) (Fin 8) ℤ := W24 * W5
private def W30 : Matrix (Fin 8) (Fin 8) ℤ := W15 * W15

private def wPowMat : ℕ → Matrix (Fin 8) (Fin 8) ℤ
  | 0 => 1 | 1 => W | 2 => W2 | 3 => W3 | 4 => W4 | 5 => W5
  | 6 => W6 | 7 => W7 | 8 => W8 | 9 => W9 | 10 => W10 | 11 => W11
  | 12 => W12 | 13 => W13 | 14 => W14 | 15 => W15 | 16 => W16 | 17 => W17
  | 18 => W18 | 19 => W19 | 20 => W20 | 21 => W21 | 22 => W22 | 23 => W23
  | 24 => W24 | 25 => W25 | 26 => W26 | 27 => W27 | 28 => W28 | 29 => W29
  | _ => W30

private lemma wPowMat_step (k : ℕ) (hk : k < 30) :
    wPowMat k * W = wPowMat (k + 1) := by
  interval_cases k <;> decide +kernel

private lemma W_pow_eq_wPowMat (k : ℕ) (hk : k ≤ 30) :
    W ^ k = wPowMat k := by
  induction k with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, ih (Nat.le_of_succ_le hk), wPowMat_step n hk]

/-- Every E8 root `r ∈ rl` has minimal `W`-period equal to `retTime r` (product of felt primes). -/
theorem retTime_pow_min_period (r : Fin 8 → ℤ) (hr : r ∈ rl) :
    1 ≤ retTime r ∧
    (W ^ retTime r) *ᵥ r = r ∧
    ∀ k : ℕ, 1 ≤ k → k < retTime r → (W ^ k) *ᵥ r ≠ r := by
  have hall : (rl.all fun x =>
      decide (1 ≤ retTime x ∧
              retTime x ≤ 30 ∧
              (wPowMat (retTime x)) *ᵥ x = x ∧
              (List.range (retTime x)).all fun k => decide (1 ≤ k → (wPowMat k) *ᵥ x ≠ x))) = true := by
    decide +kernel
  have h := of_decide_eq_true (List.all_eq_true.mp hall r hr)
  refine ⟨h.1, ?_, fun k hk1 hklt => ?_⟩
  · rw [W_pow_eq_wPowMat (retTime r) h.2.1]
    exact h.2.2.1
  · rw [W_pow_eq_wPowMat k (Nat.le_trans (Nat.le_of_lt hklt) h.2.1)]
    exact of_decide_eq_true (List.all_eq_true.mp h.2.2.2 k (List.mem_range.mpr hklt)) hk1

#print axioms clock_annihilates_iff
#print axioms pair_b_zero_roots
#print axioms pair_b_zero_iff
#print axioms feels_iff_not_divides
#print axioms clock_not_felt_counts
#print axioms felt_set_counts
#print axioms retTime_pow_min_period

end Physics.Tick.FeelsIffNotDivides
