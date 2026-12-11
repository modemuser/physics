import Mathlib
import Physics.Stack.TheOppositeIsTheSameTurn

/-!
# What Stays Put (`WhatStaysPut`)

**Records:** CRY-1479
**Shows:**
- §1 Linearity of `bit s t = pair ((W ^ (t + 1)) *ᵥ s) theta` on `ℤ^8`.
- §2 The first eight tick functionals `t = 0..7` form an integer matrix `B8` with exact integer inverse `D8` (`D8 * B8 = 1`, `rank = 8`).
- §3 `bits_vanish_iff_zero`: `(∀ t < 30, bit s t = 0) ↔ s = 0` for EVERY `s : Vec8`.
- §4 Corollaries: `α + (-α) = 0` vanishes identically; all `2240` closed triples (`a + b + c = 0`, `E8Storeys.triangles_card`) vanish on every tick; no single root `α ∈ rl` has all `30` bits zero.
**Does not show:**
- Bourbaki E8, `W`, `theta`, `rl` (`240` roots), `triangles_card` (`2240` closed root pairs).
- Any physical or dynamical interpretation of `s = 0` or closed triples.
**Rests on:** none (mathematics only)
-/

namespace Physics.Tick.WhatStaysPut

open Matrix Physics.E8.Storeys
open Physics.E8.Roof (pair node)
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Tick.TickIsThreeClocks (W theta)
open Physics.Stack.TheStoreysWeylGroups
open Physics.Stack.TheLatchTurnsInFour
open Physics.Stack.TheOppositeIsTheSameTurn

set_option maxHeartbeats 4000000

/-! ## §1 Linearity of `bit` -/

theorem bit_add (u v : Vec8) (t : ℕ) : bit (u + v) t = bit u t + bit v t := by
  unfold bit
  rw [Matrix.mulVec_add]
  simp only [pair, add_dotProduct]

theorem bit_smul (c : ℤ) (u : Vec8) (t : ℕ) : bit (c • u) t = c * bit u t := by
  unfold bit
  rw [Matrix.mulVec_smul]
  simp only [pair, smul_dotProduct, smul_eq_mul]

private lemma vec8_basis_decomp (s : Vec8) : s = ∑ c : Fin 8, s c • node c := by
  ext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, node, Pi.single_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · intro hj; exact absurd (Finset.mem_univ j) hj

theorem bit_linear_comb (s : Vec8) (t : ℕ) :
    bit s t = ∑ c : Fin 8, s c * bit (node c) t := by
  conv_lhs => rw [vec8_basis_decomp s]
  induction (Finset.univ : Finset (Fin 8)) using Finset.induction_on with
  | empty => simp [bit, pair]
  | insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    rw [bit_add, bit_smul, ih]

/-! ## §2 Invertibility of the first `8` tick functionals (`B8`, `D8 * B8 = 1`) -/

def B8 : Mat8 := !![
  0, -1, -1, 1, 0, 0, 0, 0;
  -1, 1, 1, 0, -1, 0, 0, 0;
  1, -1, 0, 0, 1, -1, 0, 0;
  0, 1, -1, 0, 0, 1, -1, 0;
  -1, -1, 1, 0, 0, 0, 1, -1;
  1, 0, -1, 1, -1, 0, 0, 1;
  -1, 0, 0, 0, 1, -1, 0, 0;
  0, 0, 1, 0, -1, 1, -1, 0
]

def D8 : Mat8 := !![
  -1, 0, 1, 1, 1, 1, 0, 0;
  -2, 0, 1, 2, 2, 2, 1, 0;
  -3, -1, 1, 2, 3, 3, 2, 1;
  -4, -1, 2, 4, 5, 5, 3, 1;
  -4, -2, 1, 3, 4, 4, 3, 1;
  -3, -2, 0, 2, 3, 3, 2, 1;
  -2, -1, 0, 1, 2, 2, 1, 0;
  -2, -2, -1, 0, 1, 2, 2, 1
]

theorem D8_mul_B8 : D8 * B8 = (1 : Mat8) := by decide +kernel

theorem B8_row_eq_bit (r c : Fin 8) : B8 r c = bit (node c) r.1 := by
  fin_cases r <;> fin_cases c <;> decide

theorem B8_mulVec_eq_bit (s : Vec8) (r : Fin 8) : (B8 *ᵥ s) r = bit s r.1 := by
  rw [bit_linear_comb]
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [B8_row_eq_bit, mul_comm]

/-! ## §3 Exact characterization `bits_vanish_iff_zero` and corollaries -/

theorem bits_vanish_iff_zero (s : Vec8) : (∀ t : ℕ, t < 30 → bit s t = 0) ↔ s = 0 := by
  constructor
  · intro h
    have hBs : B8 *ᵥ s = 0 := by
      ext r
      rw [B8_mulVec_eq_bit, Pi.zero_apply]
      exact h r.1 (by omega)
    calc s = (1 : Mat8) *ᵥ s := (Matrix.one_mulVec s).symm
      _ = (D8 * B8) *ᵥ s := by rw [D8_mul_B8]
      _ = D8 *ᵥ (B8 *ᵥ s) := (Matrix.mulVec_mulVec s D8 B8).symm
      _ = D8 *ᵥ 0 := by rw [hBs]
      _ = 0 := Matrix.mulVec_zero D8
  · intro hs t _
    subst hs
    simp [bit, pair]

theorem opposite_pair_vanishes (α : Vec8) (t : ℕ) : bit (α + (-α)) t = 0 := by
  rw [bit_add, bit_neg]; ring

theorem closed_triple_vanishes (a b c : Vec8) (habc : a + b + c = 0) (t : ℕ) :
    bit a t + bit b t + bit c t = 0 := by
  have hsum : bit (a + b + c) t = bit a t + bit b t + bit c t := by
    rw [bit_add, bit_add]
  rw [habc] at hsum
  have hz : bit 0 t = 0 := by simp [bit, pair]
  linarith

theorem closed_triangles_2240 :
    {p : (Fin 8 → ℤ) × (Fin 8 → ℤ) |
      p.1 ∈ posRoots E8 ∧ p.2 ∈ posRoots E8 ∧ p.1 + p.2 ∈ posRoots E8}.ncard = 2240 ∧
    ∀ a b : Vec8, a ∈ posRoots E8 → b ∈ posRoots E8 → a + b ∈ posRoots E8 →
      ∀ t : ℕ, bit a t + bit b t + bit (-(a + b)) t = 0 := by
  refine ⟨triangles_card, fun a b _ _ _ t => ?_⟩
  exact closed_triple_vanishes a b (-(a + b)) (by ring) t

theorem zero_not_in_rl : (0 : Vec8) ∉ rl := by decide +kernel

theorem no_root_vanishes_all_ticks (α : Vec8) (hα : α ∈ rl) :
    ∃ t : ℕ, t < 30 ∧ bit α t ≠ 0 := by
  by_contra h
  push_neg at h
  have hzero : α = 0 := (bits_vanish_iff_zero α).1 h
  subst hzero
  exact zero_not_in_rl hα

end Physics.Tick.WhatStaysPut
