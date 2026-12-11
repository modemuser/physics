import Mathlib
import Physics.Tick.TickIsThreeClocks

/-!
# Four ticks on the roots in E12

**Records:** CRY-1057
**Shows:**
- `G12_symm`, `links_gram12`, `N12 norm`, `beta norm`: `G12` is symmetric, `<n_i, n_j> = -1` (`i ≠ j`) and `0` (`i = j`), `<N, N> = -12` for `N = n_1 + n_2 + n_3 + n_4`, and `<beta_j, beta_j> = 2` for `beta_j = -n_j - theta`.
- `c8_12_eq_block`: the product `s_8 s_7 s_6 s_1 s_5 s_3 s_2 s_4` (rightmost first) on `E12` equals `diag(c8, I_4)`.
- `T_isometry`: `(T j)ᵀ * G12 * T j = G12` for `j = 0..3`.
- `T_on_all_roots`: for all `α ∈ rl` and `j : Fin 4`, `T j *ᵥ embedE8 α = embedE8 (W *ᵥ α) + pair (W *ᵥ α) theta • nVec j`.
- `T_fixes_own_link`, `T_other_link`: `T j *ᵥ nVec j = nVec j`, and for `k ≠ j`, `T j *ᵥ nVec k = nVec k + nVec j + theta12`.
**Does not show:**
- `E8Storeys.E8`, `ThreeAndFamilies.rl` (the `240` E8 roots), and `TickIsThreeClocks` (`W`, `c8`, `theta`).
- The split basis `(e_1..e_8, n_1..n_4)` of `E12 = E8 + L` with Gram `diag(E8, 1 - J_4)` (verified unimodularly equivalent to E12 in `CRY-982` / `sims/run1842/run.py`).
- Outward reflection order `DayOutFromHub.outOrder` only; the other `255` orientations are not proved here.
- Action of `T_j` on general `E12` vectors beyond E8 roots and links `n_k` (follows by linearity).
**Rests on:** none (mathematics only)
-/

namespace Physics.SpaceTime.FourTicksOnTheRoots

set_option maxHeartbeats 1000000

open Matrix Physics.E8.Storeys
open Physics.E8.Roof (pair)
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Tick.TickIsThreeClocks (theta c8 W)

/-- Split-basis Gram matrix `G12 = diag(E8, 1 - J_4)` on `(e_1..e_8, n_1..n_4)`:
`<n_i, n_i> = 0`, `<n_i, n_j> = -1` (`i ≠ j`). -/
def G12 : Matrix (Fin 12) (Fin 12) ℤ :=
  Matrix.of fun i j =>
    if hi : i.1 < 8 then
      if hj : j.1 < 8 then E8 ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
    else
      if j.1 < 8 then 0 else if i = j then 0 else -1

/-- Bilinear pairing on `E12` in the split basis. -/
def pair12 (u v : Fin 12 → ℤ) : ℤ := u ⬝ᵥ (G12 *ᵥ v)

/-- Embed an E8 vector into `E12 = E8 + L`. -/
def embedE8 (v : Fin 8 → ℤ) : Fin 12 → ℤ :=
  fun i => if hi : i.1 < 8 then v ⟨i.1, hi⟩ else 0

/-- Embed a link vector `Fin 4 → ℤ` into `E12 = E8 + L`. -/
def embedL (v : Fin 4 → ℤ) : Fin 12 → ℤ :=
  fun i => if hi : i.1 < 8 then 0 else v ⟨i.1 - 8, by omega⟩

/-- The `j`-th null link `n_{j+1}` (`j : Fin 4`) in the split basis. -/
def nVec (j : Fin 4) : Fin 12 → ℤ :=
  fun i => if i.1 = 8 + j.1 then 1 else 0

/-- Sum of the four null links `N = n_1 + n_2 + n_3 + n_4`. -/
def N12 : Fin 12 → ℤ :=
  fun i => if i.1 < 8 then 0 else 1

/-- Highest root `θ` embedded into `E12`. -/
def theta12 : Fin 12 → ℤ := embedE8 theta

/-- Closing root `β_j = -n_{j+1} - θ` (`j : Fin 4`). -/
def beta (j : Fin 4) : Fin 12 → ℤ := -nVec j - theta12

/-- Reflection in a norm-`2` vector `r` of `E12`: `v ↦ v - ⟨v, r⟩ r`. -/
def refl12 (r : Fin 12 → ℤ) : Matrix (Fin 12) (Fin 12) ℤ :=
  Matrix.of fun i j => (if i = j then 1 else 0) - r i * (G12 *ᵥ r) j

/-- Block embedding of an `8 × 8` matrix into `E12 = E8 + L` as `diag(M, I_4)`. -/
def blockE8 (M : Matrix (Fin 8) (Fin 8) ℤ) : Matrix (Fin 12) (Fin 12) ℤ :=
  Matrix.of fun i j =>
    if hi : i.1 < 8 then
      if hj : j.1 < 8 then M ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
    else
      if i = j then 1 else 0

/-- Simple E8 reflection `s_{i+1}` (`i : Fin 8`) lifted to `E12`. -/
def sSimple12 (k : Fin 8) : Matrix (Fin 12) (Fin 12) ℤ :=
  refl12 (embedE8 (fun i => if i = k then 1 else 0))

/-- Simple E8 reflection `s_{i+1}` on `E8`. -/
def sSimple8 (k : Fin 8) : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of fun i j => (if i = j then 1 else 0) - (if i = k then 1 else 0) * E8 k j

/-- Product `s_8 s_7 s_6 s_1 s_5 s_3 s_2 s_4` (rightmost applied first). -/
def c8_12_prod : Matrix (Fin 12) (Fin 12) ℤ :=
  sSimple12 7 * sSimple12 6 * sSimple12 5 * sSimple12 0 *
  sSimple12 4 * sSimple12 2 * sSimple12 1 * sSimple12 3

/-- Block-diagonal form `diag(c8, I_4)` for fast matrix evaluation. -/
def c8_12 : Matrix (Fin 12) (Fin 12) ℤ := blockE8 c8

/-- The `j`-th per-link tick `T_{j+1} = s_(beta_j) s_8 s_7 s_6 s_1 s_5 s_3 s_2 s_4`. -/
def T (j : Fin 4) : Matrix (Fin 12) (Fin 12) ℤ :=
  refl12 (beta j) * c8_12

/-- Adjacent link transposition reflections `s_10, s_11, s_12` (`k = 0, 1, 2`),
reflecting in `n_{k+1} - n_{k+2}`. -/
def sLink (k : Fin 3) : Matrix (Fin 12) (Fin 12) ℤ :=
  refl12 (nVec ⟨k.1, by omega⟩ - nVec ⟨k.1 + 1, by omega⟩)

theorem G12_symm : G12ᵀ = G12 := by decide +kernel

theorem links_gram12 : ∀ i j : Fin 4,
    pair12 (nVec i) (nVec j) = if i = j then 0 else -1 := by
  decide +kernel

theorem N12_norm : pair12 N12 N12 = -12 := by decide +kernel

theorem beta_norm : ∀ j : Fin 4, pair12 (beta j) (beta j) = 2 := by
  decide +kernel

private lemma sSimple12_eq_blockE8 : ∀ k : Fin 8, sSimple12 k = blockE8 (sSimple8 k) := by
  intro k
  fin_cases k <;> decide +kernel

private lemma blockE8_mul (A B : Matrix (Fin 8) (Fin 8) ℤ) :
    blockE8 A * blockE8 B = blockE8 (A * B) := by
  ext i j
  simp only [Matrix.mul_apply, blockE8, Matrix.of_apply]
  have hsum : ∀ f : Fin 12 → ℤ,
      (∑ k : Fin 12, f k) = (∑ k : Fin 8, f ⟨k.1, by omega⟩) +
        f 8 + f 9 + f 10 + f 11 := by
    intro f
    have h12 : (Finset.univ : Finset (Fin 12)) =
        (Finset.univ.image (fun k : Fin 8 => (⟨k.1, by omega⟩ : Fin 12))) ∪
        {8, 9, 10, 11} := by decide
    rw [h12, Finset.sum_union (by decide), Finset.sum_image (by intro a _ b _ h; exact Fin.ext (Fin.mk.inj h))]
    simp [Finset.sum_insert, add_assoc]
  rw [hsum]
  have hne : ∀ (m : Fin 12) (k : Fin 8), ¬ m.1 < 8 → m ≠ (⟨k.1, by omega⟩ : Fin 12) := by
    intro m k hm h
    have := congrArg Fin.val h
    dsimp at this
    omega
  have h8 : ∀ x : Fin 8, (8 : Fin 12) ≠ ⟨x.1, by omega⟩ := fun x => hne 8 x (by decide)
  have h9 : ∀ x : Fin 8, (9 : Fin 12) ≠ ⟨x.1, by omega⟩ := fun x => hne 9 x (by decide)
  have h10 : ∀ x : Fin 8, (10 : Fin 12) ≠ ⟨x.1, by omega⟩ := fun x => hne 10 x (by decide)
  have h11 : ∀ x : Fin 8, (11 : Fin 12) ≠ ⟨x.1, by omega⟩ := fun x => hne 11 x (by decide)
  by_cases hi : i.1 < 8 <;> by_cases hj : j.1 < 8
  · simp [hi, hj]
  · have hnj : ∀ x : Fin 8, (⟨x.1, by omega⟩ : Fin 12) ≠ j := fun x => (hne j x hj).symm
    simp [hi, hj, hnj]
  · have hni : ∀ x : Fin 8, i ≠ (⟨x.1, by omega⟩ : Fin 12) := fun x => hne i x hi
    simp [hi, hj, hni]
    fin_cases i <;> simp at hi <;> simp [h8, h9, h10, h11]
  · have hni : ∀ x : Fin 8, i ≠ (⟨x.1, by omega⟩ : Fin 12) := fun x => hne i x hi
    simp [hi, hj, hni]
    fin_cases i <;> fin_cases j <;> simp at hi hj <;> simp

private def c8_p1 : Matrix (Fin 8) (Fin 8) ℤ := sSimple8 1 * sSimple8 3
private def c8_p2 : Matrix (Fin 8) (Fin 8) ℤ := sSimple8 4 * sSimple8 2
private def c8_p3 : Matrix (Fin 8) (Fin 8) ℤ := sSimple8 5 * sSimple8 0
private def c8_p4 : Matrix (Fin 8) (Fin 8) ℤ := sSimple8 7 * sSimple8 6
private def c8_p12 : Matrix (Fin 8) (Fin 8) ℤ := c8_p2 * c8_p1
private def c8_p34 : Matrix (Fin 8) (Fin 8) ℤ := c8_p4 * c8_p3

private lemma c8_eq_prod :
    sSimple8 7 * sSimple8 6 * sSimple8 5 * sSimple8 0 *
    sSimple8 4 * sSimple8 2 * sSimple8 1 * sSimple8 3 = c8 := by
  have h1 : sSimple8 7 * sSimple8 6 * sSimple8 5 * sSimple8 0 *
      sSimple8 4 * sSimple8 2 * sSimple8 1 * sSimple8 3 = c8_p34 * c8_p12 := by
    simp only [c8_p34, c8_p12, c8_p4, c8_p3, c8_p2, c8_p1, Matrix.mul_assoc]
  rw [h1]
  decide +kernel

theorem c8_12_eq_block : c8_12_prod = c8_12 := by
  unfold c8_12_prod c8_12
  simp only [sSimple12_eq_blockE8, blockE8_mul]
  rw [c8_eq_prod]

theorem T_isometry : ∀ j : Fin 4, (T j)ᵀ * G12 * T j = G12 := by
  intro j
  fin_cases j <;> decide +kernel

/-- Signed bit `g(α) = ⟨W α, θ⟩` on E8. -/
def gBit (α : Fin 8 → ℤ) : ℤ := pair (W *ᵥ α) theta

theorem T_on_all_roots : ∀ j : Fin 4, ∀ α ∈ rl,
    T j *ᵥ embedE8 α = embedE8 (W *ᵥ α) + gBit α • nVec j := by
  intro j
  have hall : (rl.all fun α =>
      decide (T j *ᵥ embedE8 α = embedE8 (W *ᵥ α) + gBit α • nVec j)) = true := by
    fin_cases j <;> decide +kernel
  intro α hα
  exact of_decide_eq_true (List.all_eq_true.mp hall α hα)

theorem T_fixes_own_link : ∀ j : Fin 4, T j *ᵥ nVec j = nVec j := by
  intro j
  fin_cases j <;> decide +kernel

theorem T_other_link : ∀ j k : Fin 4, j ≠ k →
    T j *ᵥ nVec k = nVec k + nVec j + theta12 := by
  intro j k hjk
  fin_cases j <;> fin_cases k <;> simp at hjk <;> decide +kernel

theorem signedBit_multiplicities :
    rl.length = 240 ∧
    (rl.countP fun α => decide (gBit α = -2)) = 1 ∧
    (rl.countP fun α => decide (gBit α = -1)) = 56 ∧
    (rl.countP fun α => decide (gBit α = 0)) = 126 ∧
    (rl.countP fun α => decide (gBit α = 1)) = 56 ∧
    (rl.countP fun α => decide (gBit α = 2)) = 1 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem beta_step :
    sLink 0 *ᵥ beta 0 = beta 1 ∧
    sLink 1 *ᵥ beta 1 = beta 2 ∧
    sLink 2 *ᵥ beta 2 = beta 3 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

#print axioms G12_symm
#print axioms links_gram12
#print axioms N12_norm
#print axioms beta_norm
#print axioms c8_12_eq_block
#print axioms T_isometry
#print axioms T_on_all_roots
#print axioms T_fixes_own_link
#print axioms T_other_link
#print axioms signedBit_multiplicities
#print axioms beta_step

end Physics.SpaceTime.FourTicksOnTheRoots
