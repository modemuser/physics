import Mathlib
import Physics.Tick.TickIsThreeClocks

/-!
# Each tick carries a signed bit

**Records:** CRY-1016, CRY-1037
**Shows:**
- `pv_props`: `pair pv pv = 2` (`pv` is itself an E8 root) and `pair pv b = 1` (not `-1`).
- `rl_perm_W`, `rl_perm_W_pow`: `r ↦ W *ᵥ r` and `r ↦ (W ^ t) *ᵥ r` permute `rl` for every `t : ℕ`.
- `signedBit_bound`: for every `r ∈ rl` and every `t : ℕ`, `-2 ≤ pair ((W ^ t) *ᵥ r) pv ≤ 2`.
- `signedBit_counts_all_ticks`: at EVERY tick `t : ℕ`, over the `240` roots, `pair ((W ^ t) *ᵥ r) pv` takes `0` (`126` times), `+1` (`56`), `-1` (`56`), `+2` (`1`), and `-2` (`1`).
- `signedBit_three_cycles`: the `6` order-`3` roots (`P3_30 *ᵥ r = 30 • r`) each have exact counts `(10, 10, 10)` of `(0, +1, -1)` over a `30`-tick day.
**Does not show:**
- `E8Storeys.E8`, `ThreeAndFamilies.rl`, and `TickIsThreeClocks` (`W`, `b`, `P3_30`), and the frame increment root `pv = (2, 3, 4, 5, 4, 3, 2, 1)` from `run 1820` (`DayOutFromHub.Mc9`).
- Outward order only (`DayOutFromHub.outOrder`); the other `255` orientations are not shown.
- Proof that `⟨r, pv⟩` equals the per-tick frame-coordinate increment of `DayOutFromHub.Mc9`.
- Identification of the `±1` / `0` gains with physical bits or gauge quantum numbers.
**Rests on:** none (mathematics only)
-/

namespace Physics.Tick.SignedBit

open Matrix Physics.E8.Storeys
open Physics.E8.Roof (pair)
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Tick.TickIsThreeClocks

/-- Frame increment root `φ = (2, 3, 4, 5, 4, 3, 2, 1)` in simple-root coordinates (`run 1820`). -/
def pv : Fin 8 → ℤ := ![2, 3, 4, 5, 4, 3, 2, 1]

/-- `φ` is itself an E8 root (`⟨φ, φ⟩ = 2`) with `⟨φ, b⟩ = 1`. -/
theorem pv_props : pair pv pv = 2 ∧ pair pv b = 1 := by
  refine ⟨by decide, by decide⟩

private def W29 : Matrix (Fin 8) (Fin 8) ℤ := W24 * W5

private lemma W29_mul_W : W29 * W = 1 := by decide +kernel
private lemma W_mul_W29 : W * W29 = 1 := by decide +kernel

private lemma W_mem_rl : ∀ r ∈ rl, W *ᵥ r ∈ rl := by
  have hall : (rl.all fun r => decide (W *ᵥ r ∈ rl)) = true := by decide +kernel
  intro r hr
  exact of_decide_eq_true (List.all_eq_true.mp hall r hr)

private lemma W29_mem_rl : ∀ r ∈ rl, W29 *ᵥ r ∈ rl := by
  have hall : (rl.all fun r => decide (W29 *ᵥ r ∈ rl)) = true := by decide +kernel
  intro r hr
  exact of_decide_eq_true (List.all_eq_true.mp hall r hr)

private lemma W_inj : ∀ r₁ r₂ : Fin 8 → ℤ, W *ᵥ r₁ = W *ᵥ r₂ → r₁ = r₂ := by
  intro r₁ r₂ h
  have h1 := congrArg (fun v => W29 *ᵥ v) h
  simpa only [Matrix.mulVec_mulVec, W29_mul_W, Matrix.one_mulVec] using h1

private lemma rl_nodup : rl.Nodup := by decide +kernel

/-- `r ↦ W *ᵥ r` permutes the `240` E8 roots `rl`. -/
theorem rl_perm_W : (rl.map fun r => W *ᵥ r).Perm rl := by
  refine (List.perm_ext_iff_of_nodup ?_ rl_nodup).mpr ?_
  · exact rl_nodup.map_on fun a _ b _ hab => W_inj a b hab
  · intro x
    constructor
    · intro hx
      rcases List.mem_map.mp hx with ⟨r, hr, rfl⟩
      exact W_mem_rl r hr
    · intro hx
      refine List.mem_map.mpr ⟨W29 *ᵥ x, W29_mem_rl x hx, ?_⟩
      rw [Matrix.mulVec_mulVec, W_mul_W29, Matrix.one_mulVec]

/-- For every `t : ℕ`, `r ↦ (W ^ t) *ᵥ r` permutes `rl`. -/
theorem rl_perm_W_pow (t : ℕ) : (rl.map fun r => (W ^ t) *ᵥ r).Perm rl := by
  induction t with
  | zero => simp
  | succ n ih =>
    have hmap : (rl.map fun r => (W ^ (n + 1)) *ᵥ r) =
        (rl.map fun r => (W ^ n) *ᵥ r).map (fun r => W *ᵥ r) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro r _
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      rfl
    rw [hmap]
    exact (ih.map (fun r => W *ᵥ r)).trans rl_perm_W

/-- For every root `r ∈ rl` and every tick `t : ℕ`, the frame gain satisfies `-2 ≤ ⟨W^t r, φ⟩ ≤ 2`. -/
theorem signedBit_bound (t : ℕ) (r : Fin 8 → ℤ) (hr : r ∈ rl) :
    -2 ≤ pair ((W ^ t) *ᵥ r) pv ∧ pair ((W ^ t) *ᵥ r) pv ≤ 2 := by
  have hall : (rl.all fun x => decide (-2 ≤ pair x pv ∧ pair x pv ≤ 2)) = true := by
    decide +kernel
  have hmem : (W ^ t) *ᵥ r ∈ rl :=
    (rl_perm_W_pow t).mem_iff.mp (List.mem_map.mpr ⟨r, hr, rfl⟩)
  exact of_decide_eq_true (List.all_eq_true.mp hall ((W ^ t) *ᵥ r) hmem)

private lemma count_perm_eq (t : ℕ) (k : ℤ) :
    (rl.filter fun r => decide (pair ((W ^ t) *ᵥ r) pv = k)).length =
    (rl.filter fun r => decide (pair r pv = k)).length := by
  have hp := (rl_perm_W_pow t).filter (fun r => decide (pair r pv = k))
  rw [List.filter_map] at hp
  have hlen := hp.length_eq
  simpa [Function.comp_def] using hlen

/-- At EVERY tick `t : ℕ`, over the `240` roots, the frame gain counts are
`126` (`0`), `56` (`+1`), `56` (`-1`), `1` (`+2`), and `1` (`-2`). -/
theorem signedBit_counts_all_ticks (t : ℕ) :
    (rl.filter fun r => decide (pair ((W ^ t) *ᵥ r) pv = 0)).length = 126 ∧
    (rl.filter fun r => decide (pair ((W ^ t) *ᵥ r) pv = 1)).length = 56 ∧
    (rl.filter fun r => decide (pair ((W ^ t) *ᵥ r) pv = -1)).length = 56 ∧
    (rl.filter fun r => decide (pair ((W ^ t) *ᵥ r) pv = 2)).length = 1 ∧
    (rl.filter fun r => decide (pair ((W ^ t) *ᵥ r) pv = -2)).length = 1 := by
  simp only [count_perm_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

private def wPowMod3 (t : ℕ) : Matrix (Fin 8) (Fin 8) ℤ :=
  match t % 3 with
  | 0 => 1
  | 1 => W
  | _ => W2

private lemma wPow_three_cycle_eq (r : Fin 8 → ℤ) (hW3 : W3 *ᵥ r = r) (t : ℕ) :
    (W ^ t) *ᵥ r = wPowMod3 t *ᵥ r := by
  have h3pow : ∀ q : ℕ, (W ^ (3 * q)) *ᵥ r = r := by
    intro q
    induction q with
    | zero => simp
    | succ m ih =>
      rw [Nat.mul_succ, pow_add, ← Matrix.mulVec_mulVec, show W ^ 3 = W3 from by decide +kernel, hW3, ih]
  have hdiv : W ^ t = W ^ (t % 3) * W ^ (3 * (t / 3)) := by
    conv_lhs => rw [← Nat.div_add_mod t 3, Nat.add_comm, pow_add]
  rw [hdiv, ← Matrix.mulVec_mulVec, h3pow (t / 3)]
  have hm : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
  rcases hm with h | h | h <;> simp [wPowMod3, h, show W ^ 2 = W2 from by decide +kernel]

/-- The `6` order-`3` clock roots (`P3_30 *ᵥ r = 30 • r`) each have exact signed-bit counts
`(10, 10, 10)` of `(0, +1, -1)` over a `30`-tick day (`2` `3`-cycles of words). -/
theorem signedBit_three_cycles :
    (rl.filter fun r => decide (P3_30 *ᵥ r = 30 • r)).length = 6 ∧
    ∀ r ∈ rl, P3_30 *ᵥ r = 30 • r →
      ((List.range 30).filter fun t => decide (pair ((W ^ t) *ᵥ r) pv = 0)).length = 10 ∧
      ((List.range 30).filter fun t => decide (pair ((W ^ t) *ᵥ r) pv = 1)).length = 10 ∧
      ((List.range 30).filter fun t => decide (pair ((W ^ t) *ᵥ r) pv = -1)).length = 10 := by
  refine ⟨by decide +kernel, ?_⟩
  have hW3_all : (rl.all fun r => decide (P3_30 *ᵥ r = 30 • r → W3 *ᵥ r = r)) = true := by
    decide +kernel
  have hcnt_all : (rl.all fun r =>
      decide (P3_30 *ᵥ r = 30 • r →
        ((List.range 30).filter fun t => decide (pair (wPowMod3 t *ᵥ r) pv = 0)).length = 10 ∧
        ((List.range 30).filter fun t => decide (pair (wPowMod3 t *ᵥ r) pv = 1)).length = 10 ∧
        ((List.range 30).filter fun t => decide (pair (wPowMod3 t *ᵥ r) pv = -1)).length = 10)) = true := by
    decide +kernel
  intro r hr hP3
  have hW3 : W3 *ᵥ r = r := of_decide_eq_true (List.all_eq_true.mp hW3_all r hr) hP3
  have hcnt := of_decide_eq_true (List.all_eq_true.mp hcnt_all r hr) hP3
  simpa only [wPow_three_cycle_eq r hW3] using hcnt

#print axioms pv_props
#print axioms rl_perm_W
#print axioms rl_perm_W_pow
#print axioms signedBit_bound
#print axioms signedBit_counts_all_ticks
#print axioms signedBit_three_cycles

end Physics.Tick.SignedBit
