import Mathlib
import Physics.Tick.TickIsThreeClocks

/-!
# No tick with a gain treats the four links alike

**Records:** CRY-1061
**Shows:**
- `form_expansion`: for ALL `α, β : Fin 8 → ℤ`, `x : Fin 4 → ℤ`, `M : Matrix (Fin 8) (Fin 8) ℤ`, and `g : (Fin 8 → ℤ) → ℤ`, `pair12 (embedE8 (M *ᵥ α) + g α • embedL x) (embedE8 (M *ᵥ β) + g β • embedL x) = pair (M *ᵥ α) (M *ᵥ β) + g α * g β * pairL x x`.
- `root norm iff null`: if `M` preserves `pair` on E8 roots (specifically `M = W` on `rl`), then for any `α ∈ rl` with `g α ≠ 0`, `pair12 (T_map M g x α) (T_map M g x α) = 2 ↔ pairL x x = 0`. For the signed bit `gBit α = pair (W *ᵥ α) theta`, `114` roots in `rl` satisfy `gBit α ≠ 0` (`signedBit_nonzero_exists`).
- `K_L_fixed_iff`: for ALL `x : Fin 4 → ℤ`, `K_L *ᵥ x = x ↔ ∃ c : ℤ, x = c • N_L`, where `N_L = (1, 1, 1, 1)` and `K_L` is the 4-cycle permutation matrix on `L`.
- `pairL_cN`, `K_L_fixed_null_iff_zero`: `pairL (c • N_L) (c • N_L) = -12 * c^2`, hence for ALL `x : Fin 4 → ℤ`, `K_L *ᵥ x = x ∧ pairL x x = 0 ↔ x = 0`.
- `no_K_invariant_gain_tick`: if `K_L *ᵥ x = x`, `T_map M g x` preserves `pair12` on `rl`, `M` preserves `pair` on `rl`, and `∃ α ∈ rl, g α ≠ 0`, then `x = 0` (and in particular for `M = W`, `g = gBit`).
**Does not show:**
- `E8Storeys.E8`, `ThreeAndFamilies.rl` (`240` E8 roots), and `TickIsThreeClocks` (`W`, `theta`).
- Split basis `E12 = E8 + L` with Gram `G12 = diag(E8, 1 - J_4)`.
- Ticks whose E8 action is NOT of the form `W α + g(α) x` with `x ∈ L` (for example, a tilt entering the E8 block). Note that the actual `T_j` of `FourTicksOnTheRoots` have this form on the `240` E8 roots, while their `L`-block alone is not an isometry of `L` (`T_j n_k = n_k + n_j + theta`, `run 1842` line 130).
- The E14 symmetric null vector `b + N_6` (`CRY-1027` (4)), which is outside `E12`.
**Rests on:** none (mathematics only)
-/

namespace Physics.SpaceTime.NoTickTreatsLinksAlike

set_option maxHeartbeats 1000000

open Matrix Physics.E8.Storeys
open Physics.E8.Roof (pair)
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Tick.TickIsThreeClocks (theta W)

def G12 : Matrix (Fin 12) (Fin 12) ℤ :=
  Matrix.of fun i j =>
    if hi : i.1 < 8 then
      if hj : j.1 < 8 then E8 ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
    else
      if j.1 < 8 then 0 else if i = j then 0 else -1

def pair12 (u v : Fin 12 → ℤ) : ℤ := u ⬝ᵥ (G12 *ᵥ v)

def GL4 : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of fun i j => if i = j then 0 else -1

def pairL (x y : Fin 4 → ℤ) : ℤ := x ⬝ᵥ (GL4 *ᵥ y)

def embedE8 (v : Fin 8 → ℤ) : Fin 12 → ℤ :=
  fun i => if hi : i.1 < 8 then v ⟨i.1, hi⟩ else 0

def embedL (x : Fin 4 → ℤ) : Fin 12 → ℤ :=
  fun i => if hi : i.1 < 8 then 0 else x ⟨i.1 - 8, by omega⟩

def T_map (M : Matrix (Fin 8) (Fin 8) ℤ) (g : (Fin 8 → ℤ) → ℤ) (x : Fin 4 → ℤ)
    (α : Fin 8 → ℤ) : Fin 12 → ℤ :=
  embedE8 (M *ᵥ α) + g α • embedL x

private lemma sum_fin12 (f : Fin 12 → ℤ) :
    (∑ i : Fin 12, f i) =
      (∑ i : Fin 8, f ⟨i.1, by omega⟩) + f 8 + f 9 + f 10 + f 11 := by
  have h12 : (Finset.univ : Finset (Fin 12)) =
      (Finset.univ.image (fun k : Fin 8 => (⟨k.1, by omega⟩ : Fin 12))) ∪
      {8, 9, 10, 11} := by decide
  rw [h12, Finset.sum_union (by decide),
    Finset.sum_image (by intro a _ b _ h; exact Fin.ext (Fin.mk.inj h))]
  simp [Finset.sum_insert, add_assoc]

private lemma embedE8_hi (u : Fin 8 → ℤ) (i : Fin 8) :
    embedE8 u ⟨i.1, by omega⟩ = u i := by simp [embedE8, i.isLt]

private lemma embedE8_lo (u : Fin 8 → ℤ) (m : Fin 12) (hm : ¬ m.1 < 8) :
    embedE8 u m = 0 := by simp [embedE8, hm]

private lemma embedL_hi (x : Fin 4 → ℤ) (i : Fin 8) :
    embedL x ⟨i.1, by omega⟩ = 0 := by simp [embedL, i.isLt]

private lemma embedL_lo (x : Fin 4 → ℤ) (m : Fin 12) (hm : ¬ m.1 < 8) :
    embedL x m = x ⟨m.1 - 8, by omega⟩ := by simp [embedL, hm]

private lemma G12_hh (i k : Fin 8) :
    G12 ⟨i.1, by omega⟩ ⟨k.1, by omega⟩ = E8 i k := by
  unfold G12; simp [i.isLt, k.isLt]

private lemma G12_hl (i : Fin 8) (m : Fin 12) (hm : ¬ m.1 < 8) :
    G12 ⟨i.1, by omega⟩ m = 0 := by
  unfold G12; simp [i.isLt, hm]

private lemma G12_lh (m : Fin 12) (hm : ¬ m.1 < 8) (k : Fin 8) :
    G12 m ⟨k.1, by omega⟩ = 0 := by
  unfold G12; simp [hm, k.isLt]

private lemma G12_ll (m n : Fin 12) (hm : ¬ m.1 < 8) (hn : ¬ n.1 < 8) :
    G12 m n = if m = n then 0 else -1 := by
  unfold G12; simp [hm, hn]

private lemma pair12_embedE8 (u v : Fin 8 → ℤ) :
    pair12 (embedE8 u) (embedE8 v) = pair u v := by
  unfold pair12 pair
  simp only [dotProduct, Matrix.mulVec]
  rw [sum_fin12]
  have hz : ∀ m : Fin 12, ¬ m.1 < 8 →
      embedE8 u m * (∑ j : Fin 12, G12 m j * embedE8 v j) = 0 := by
    intro m hm; rw [embedE8_lo u m hm, zero_mul]
  rw [hz 8 (by decide), hz 9 (by decide), hz 10 (by decide), hz 11 (by decide)]
  simp only [add_zero]
  apply Finset.sum_congr rfl
  intro i _
  rw [embedE8_hi]
  congr 1
  rw [sum_fin12]
  have ht : ∀ m : Fin 12, ¬ m.1 < 8 →
      G12 ⟨i.1, by omega⟩ m * embedE8 v m = 0 := by
    intro m hm; rw [embedE8_lo v m hm, mul_zero]
  rw [ht 8 (by decide), ht 9 (by decide), ht 10 (by decide), ht 11 (by decide)]
  simp only [add_zero]
  apply Finset.sum_congr rfl
  intro k _
  rw [G12_hh, embedE8_hi]

private lemma pair12_embedE8_embedL (u : Fin 8 → ℤ) (x : Fin 4 → ℤ) :
    pair12 (embedE8 u) (embedL x) = 0 := by
  unfold pair12
  simp only [dotProduct, Matrix.mulVec]
  rw [sum_fin12]
  have hz : ∀ m : Fin 12, ¬ m.1 < 8 →
      embedE8 u m * (∑ j : Fin 12, G12 m j * embedL x j) = 0 := by
    intro m hm; rw [embedE8_lo u m hm, zero_mul]
  have hh : ∀ i : Fin 8, (∑ j : Fin 12, G12 ⟨i.1, by omega⟩ j * embedL x j) = 0 := by
    intro i
    rw [sum_fin12]
    have h8 : (∑ k : Fin 8, G12 ⟨i.1, by omega⟩ ⟨k.1, by omega⟩ * embedL x ⟨k.1, by omega⟩) = 0 := by
      apply Finset.sum_eq_zero; intro k _; rw [embedL_hi, mul_zero]
    rw [h8, G12_hl i 8 (by decide), G12_hl i 9 (by decide), G12_hl i 10 (by decide), G12_hl i 11 (by decide)]
    simp
  have h8sum : (∑ i : Fin 8, embedE8 u ⟨i.1, by omega⟩ *
      ∑ j : Fin 12, G12 ⟨i.1, by omega⟩ j * embedL x j) = 0 := by
    apply Finset.sum_eq_zero; intro i _; rw [hh i, mul_zero]
  rw [h8sum, hz 8 (by decide), hz 9 (by decide), hz 10 (by decide), hz 11 (by decide)]
  norm_num

private lemma pair12_embedL_embedE8 (x : Fin 4 → ℤ) (u : Fin 8 → ℤ) :
    pair12 (embedL x) (embedE8 u) = 0 := by
  unfold pair12
  simp only [dotProduct, Matrix.mulVec]
  rw [sum_fin12]
  have h8sum : (∑ i : Fin 8, embedL x ⟨i.1, by omega⟩ *
      ∑ j : Fin 12, G12 ⟨i.1, by omega⟩ j * embedE8 u j) = 0 := by
    apply Finset.sum_eq_zero; intro i _; rw [embedL_hi, zero_mul]
  have hz : ∀ m : Fin 12, ¬ m.1 < 8 →
      (∑ j : Fin 12, G12 m j * embedE8 u j) = 0 := by
    intro m hm
    rw [sum_fin12]
    have h8 : (∑ k : Fin 8, G12 m ⟨k.1, by omega⟩ * embedE8 u ⟨k.1, by omega⟩) = 0 := by
      apply Finset.sum_eq_zero; intro k _; rw [G12_lh m hm k, zero_mul]
    rw [h8, embedE8_lo u 8 (by decide), embedE8_lo u 9 (by decide),
        embedE8_lo u 10 (by decide), embedE8_lo u 11 (by decide)]
    simp
  rw [h8sum, hz 8 (by decide), hz 9 (by decide), hz 10 (by decide), hz 11 (by decide)]
  simp

private lemma pair12_embedL (x y : Fin 4 → ℤ) :
    pair12 (embedL x) (embedL y) = pairL x y := by
  unfold pair12 pairL GL4
  simp only [dotProduct, Matrix.mulVec]
  rw [sum_fin12]
  have h8sum : (∑ i : Fin 8, embedL x ⟨i.1, by omega⟩ *
      ∑ j : Fin 12, G12 ⟨i.1, by omega⟩ j * embedL y j) = 0 := by
    apply Finset.sum_eq_zero; intro i _; rw [embedL_hi, zero_mul]
  have hr : ∀ (m : Fin 12) (hm : ¬ m.1 < 8),
      (∑ j : Fin 12, G12 m j * embedL y j) =
        ∑ j : Fin 4, (if (⟨m.1 - 8, by omega⟩ : Fin 4) = j then (0 : ℤ) else -1) * y j := by
    intro m hm
    rw [sum_fin12]
    have h8 : (∑ k : Fin 8, G12 m ⟨k.1, by omega⟩ * embedL y ⟨k.1, by omega⟩) = 0 := by
      apply Finset.sum_eq_zero; intro k _; rw [G12_lh m hm k, zero_mul]
    rw [h8, zero_add, G12_ll m 8 hm (by decide), G12_ll m 9 hm (by decide),
        G12_ll m 10 hm (by decide), G12_ll m 11 hm (by decide),
        embedL_lo y 8 (by decide), embedL_lo y 9 (by decide),
        embedL_lo y 10 (by decide), embedL_lo y 11 (by decide)]
    fin_cases m <;> simp at hm <;>
      simp [Fin.sum_univ_four, Fin.ext_iff]
  rw [h8sum, zero_add, hr 8 (by decide), hr 9 (by decide), hr 10 (by decide), hr 11 (by decide),
      embedL_lo x 8 (by decide), embedL_lo x 9 (by decide),
      embedL_lo x 10 (by decide), embedL_lo x 11 (by decide)]
  simp only [Fin.sum_univ_four, Fin.isValue, Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num

private lemma pair12_add_left (a b c : Fin 12 → ℤ) :
    pair12 (a + b) c = pair12 a c + pair12 b c := by
  unfold pair12; simp

private lemma pair12_add_right (a b c : Fin 12 → ℤ) :
    pair12 a (b + c) = pair12 a b + pair12 a c := by
  unfold pair12; simp [Matrix.mulVec_add]

private lemma pair12_smul_left (s : ℤ) (a b : Fin 12 → ℤ) :
    pair12 (s • a) b = s * pair12 a b := by
  simp [pair12, dotProduct, Finset.mul_sum, mul_assoc]

private lemma pair12_smul_right (s : ℤ) (a b : Fin 12 → ℤ) :
    pair12 a (s • b) = s * pair12 a b := by
  simp only [pair12, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem form_expansion (M : Matrix (Fin 8) (Fin 8) ℤ) (g : (Fin 8 → ℤ) → ℤ)
    (x : Fin 4 → ℤ) (α β : Fin 8 → ℤ) :
    pair12 (T_map M g x α) (T_map M g x β) =
      pair (M *ᵥ α) (M *ᵥ β) + g α * g β * pairL x x := by
  unfold T_map
  rw [pair12_add_left, pair12_add_right, pair12_add_right]
  rw [pair12_embedE8, pair12_smul_right, pair12_embedE8_embedL, mul_zero, add_zero]
  rw [pair12_smul_left, pair12_embedL_embedE8, mul_zero, zero_add]
  rw [pair12_smul_left, pair12_smul_right, pair12_embedL]
  ring

theorem root_norm_iff_null (M : Matrix (Fin 8) (Fin 8) ℤ) (g : (Fin 8 → ℤ) → ℤ)
    (x : Fin 4 → ℤ) (α : Fin 8 → ℤ)
    (hM : pair (M *ᵥ α) (M *ᵥ α) = 2) (hg : g α ≠ 0) :
    pair12 (T_map M g x α) (T_map M g x α) = 2 ↔ pairL x x = 0 := by
  rw [form_expansion, hM]
  constructor
  · intro h
    have h0 : g α * g α * pairL x x = 0 := by omega
    rcases mul_eq_zero.mp h0 with hgg | hx
    · exfalso; exact hg (mul_self_eq_zero.mp hgg)
    · exact hx
  · intro hx
    rw [hx, mul_zero, add_zero]

/-- Signed bit `gBit α = ⟨W α, θ⟩` has `114` nonzero roots in `rl` (e.g. `56 + 56 + 1 + 1`). -/
def gBit (α : Fin 8 → ℤ) : ℤ := pair (W *ᵥ α) theta

theorem signedBit_nonzero_exists :
    (rl.countP fun α => decide (gBit α ≠ 0)) = 114 ∧ ∃ α ∈ rl, gBit α ≠ 0 := by
  refine ⟨by decide +kernel, ?_⟩
  have h : rl.any (fun α => decide (gBit α ≠ 0)) = true := by decide +kernel
  rcases List.any_eq_true.mp h with ⟨α, hα, hnz⟩
  exact ⟨α, hα, of_decide_eq_true hnz⟩

/-- 4-cycle permutation matrix `K_L` on `Fin 4 → ℤ` (`0 ↦ 3 ↦ 2 ↦ 1 ↦ 0`). -/
def K_L : Matrix (Fin 4) (Fin 4) ℤ :=
  !![0, 1, 0, 0;
     0, 0, 1, 0;
     0, 0, 0, 1;
     1, 0, 0, 0]

/-- Sum of the four links `N_L = (1, 1, 1, 1)`. -/
def N_L : Fin 4 → ℤ := fun _ => 1

theorem K_L_fixed_iff (x : Fin 4 → ℤ) :
    K_L *ᵥ x = x ↔ ∃ c : ℤ, x = c • N_L := by
  constructor
  · intro h
    have h0 := congrArg (fun v => v 0) h
    have h1 := congrArg (fun v => v 1) h
    have h2 := congrArg (fun v => v 2) h
    simp only [K_L, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
    refine ⟨x 0, ?_⟩
    ext i
    fin_cases i <;> simp [N_L] <;> omega
  · rintro ⟨c, rfl⟩
    ext i
    fin_cases i <;> simp [K_L, N_L, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

theorem pairL_cN (c : ℤ) : pairL (c • N_L) (c • N_L) = -12 * c ^ 2 := by
  unfold pairL GL4 N_L
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
    Fin.sum_univ_four, Fin.isValue, Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num; ring

theorem K_L_fixed_null_iff_zero (x : Fin 4 → ℤ) :
    (K_L *ᵥ x = x ∧ pairL x x = 0) ↔ x = 0 := by
  constructor
  · rintro ⟨hK, hnull⟩
    rcases (K_L_fixed_iff x).mp hK with ⟨c, rfl⟩
    rw [pairL_cN] at hnull
    have hc : c = 0 := by nlinarith
    simp [hc]
  · rintro rfl
    refine ⟨by simp, ?_⟩
    unfold pairL; simp

theorem no_K_invariant_gain_tick (M : Matrix (Fin 8) (Fin 8) ℤ) (g : (Fin 8 → ℤ) → ℤ)
    (x : Fin 4 → ℤ) (hK : K_L *ᵥ x = x)
    (hPres : ∀ α ∈ rl, pair12 (T_map M g x α) (T_map M g x α) = 2)
    (hM : ∀ α ∈ rl, pair (M *ᵥ α) (M *ᵥ α) = 2)
    (hg : ∃ α ∈ rl, g α ≠ 0) :
    x = 0 := by
  rcases hg with ⟨α, hα, hga⟩
  have hnull : pairL x x = 0 :=
    (root_norm_iff_null M g x α (hM α hα) hga).mp (hPres α hα)
  exact (K_L_fixed_null_iff_zero x).mp ⟨hK, hnull⟩

#print axioms form_expansion
#print axioms root_norm_iff_null
#print axioms signedBit_nonzero_exists
#print axioms K_L_fixed_iff
#print axioms pairL_cN
#print axioms K_L_fixed_null_iff_zero
#print axioms no_K_invariant_gain_tick

end Physics.SpaceTime.NoTickTreatsLinksAlike
