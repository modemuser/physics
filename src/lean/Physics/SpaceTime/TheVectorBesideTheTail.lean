import Mathlib
import Physics.Tick.TickIsThreeClocks
import Physics.Tick.NoFamilySafeTickFrame

/-!
# The time-like vector beside the tail

**Records:** CRY-1063
**Shows:**
- `theta norm`: `⟨θ, θ⟩ = 2` (`θ` is an `E₈` root).
- `u_pair_beta_zero`: for EVERY `k : ℕ` and `j : Fin k`, `⟨u_k, β_j⟩ = 0`, where `u_k = (k - 1) θ + 2 N_k`, `N_k = ∑ n_i`, `β_j = -n_j - θ`, and `⟨n_i, n_j⟩ = 0` (`i = j`), `-1` (`i ≠ j`).
- `u_pair_root`: for EVERY `k : ℕ` and `α : Fin 8 → ℤ`, `⟨u_k, α⟩ = (k - 1) ⟨α, θ⟩`.
- `roots_orth_theta_count`: among the `240` roots `rl`, exactly `126` satisfy `⟨α, θ⟩ = 0` (so `u_k` is orthogonal to `E7` and to the tail `A_k`).
- `u norm general`, `u norm 4`, `u norm 8`: for EVERY `k : ℕ`, `⟨u_k, u_k⟩ = -2 * ((k : ℤ) ^ 2 - 1)`, which equals `-30` at `k = 4` and `-126` at `k = 8`.
**Does not show:**
- `E8Storeys.E8`, `ThreeAndFamilies.rl` (`240` E8 roots), `TickIsThreeClocks` (`theta`, `b`), and `NoFamilySafeTickFrame.entries256` (the `256` listed orientations of `E9` and their `b_m`).
- Completeness of `NoFamilySafeTickFrame.entries256` (that it is all `2^8` join orientations is checked in `ThreeUnprovedLinks.orient_bijection_256` / `run 1846`, not reproved here).
- Why `-30` at `k = 4` equals `-⟨b, b⟩` or `-126` at `k = 8` equals `-|Φ(E7)|` (counts only).
**Rests on:** none (mathematics only)
-/

namespace Physics.SpaceTime.TheVectorBesideTheTail

set_option maxHeartbeats 1000000

open Matrix Physics.E8.Storeys
open Physics.E8.Roof (pair)
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Tick.TickIsThreeClocks (theta b)
open Physics.Tick.NoFamilySafeTickFrame (entries256)

theorem theta_norm : pair theta theta = 2 := by decide

/-- Bilinear pairing on `E_(8+k) = E8 + L_k` represented as `(Fin 8 → ℤ) × (Fin k → ℤ)`:
`E8` orthogonal to `L_k`, and `⟨n_i, n_j⟩ = 0` (`i = j`) or `-1` (`i ≠ j`). -/
def pairL_gen (k : ℕ) (x y : Fin k → ℤ) : ℤ :=
  ∑ i : Fin k, x i * (∑ j : Fin k, (if i = j then (0 : ℤ) else -1) * y j)

def pairGen (k : ℕ) (u v : (Fin 8 → ℤ) × (Fin k → ℤ)) : ℤ :=
  pair u.1 v.1 + pairL_gen k u.2 v.2

def N_gen (k : ℕ) : Fin k → ℤ := fun _ => 1
def n_gen (k : ℕ) (j : Fin k) : Fin k → ℤ := fun i => if i = j then 1 else 0
def u_gen (k : ℕ) : (Fin 8 → ℤ) × (Fin k → ℤ) := (((k : ℤ) - 1) • theta, (2 : ℤ) • N_gen k)
def beta_gen (k : ℕ) (j : Fin k) : (Fin 8 → ℤ) × (Fin k → ℤ) := (-theta, -n_gen k j)

private lemma pairL_gen_N_n (k : ℕ) (j : Fin k) :
    pairL_gen k (N_gen k) (n_gen k j) = -((k : ℤ) - 1) := by
  unfold pairL_gen N_gen n_gen
  simp only [one_mul, mul_ite, mul_one, mul_zero]
  have hinner : ∀ i : Fin k, (∑ m : Fin k, if m = j then (if i = m then (0 : ℤ) else -1) else 0) =
      (if i = j then 0 else -1) := by
    intro i
    simp [Finset.sum_ite_eq']
  simp_rw [hinner]
  have hsum : (∑ i : Fin k, if i = j then (0 : ℤ) else -1) =
      (∑ i : Fin k, (-1 : ℤ)) - (-1 : ℤ) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    have h0 : (if j = j then (0 : ℤ) else -1) = 0 := by simp
    rw [h0, zero_add]
    have hrest : (∑ i ∈ Finset.univ.erase j, if i = j then (0 : ℤ) else -1) =
        ∑ _i ∈ Finset.univ.erase j, (-1 : ℤ) := by
      apply Finset.sum_congr rfl
      intro i hi
      simp [Finset.ne_of_mem_erase hi]
    rw [hrest]
    have hfull : (∑ _i : Fin k, (-1 : ℤ)) = (-1 : ℤ) + ∑ _i ∈ Finset.univ.erase j, (-1 : ℤ) :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ j)).symm
    linarith
  rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  simp only [nsmul_eq_mul, mul_neg, mul_one]
  ring

private lemma pairL_gen_N_N (k : ℕ) :
    pairL_gen k (N_gen k) (N_gen k) = -(k : ℤ) * ((k : ℤ) - 1) := by
  unfold pairL_gen N_gen
  simp only [one_mul, mul_one]
  have hrow : ∀ i : Fin k, (∑ j : Fin k, if i = j then (0 : ℤ) else -1) = -((k : ℤ) - 1) := by
    intro i
    have hfull : (∑ _j : Fin k, (-1 : ℤ)) = (-1 : ℤ) + ∑ _j ∈ Finset.univ.erase i, (-1 : ℤ) :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
    have heq : (∑ j : Fin k, if i = j then (0 : ℤ) else -1) =
        ∑ _j ∈ Finset.univ.erase i, (-1 : ℤ) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have h0 : (if i = i then (0 : ℤ) else -1) = 0 := by simp
      rw [h0, zero_add]
      apply Finset.sum_congr rfl
      intro j hj
      simp [(Finset.ne_of_mem_erase hj).symm]
    rw [heq]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin] at hfull
    simp only [nsmul_eq_mul, mul_neg, mul_one] at hfull
    linarith
  simp_rw [hrow]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private lemma pair_smul_left (c : ℤ) (a b : Fin 8 → ℤ) : pair (c • a) b = c * pair a b := by
  unfold pair
  simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  ring

private lemma pair_smul_right (c : ℤ) (a b : Fin 8 → ℤ) : pair a (c • b) = c * pair a b := by
  unfold pair
  simp only [dotProduct, Matrix.mulVec, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  ring

private lemma pair_neg_right (a b : Fin 8 → ℤ) : pair a (-b) = -pair a b := by
  unfold pair; simp [Matrix.mulVec_neg, dotProduct_neg]

private lemma pairL_gen_smul_left (k : ℕ) (c : ℤ) (x y : Fin k → ℤ) :
    pairL_gen k (c • x) y = c * pairL_gen k x y := by
  unfold pairL_gen
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]

private lemma pairL_gen_smul_right (k : ℕ) (c : ℤ) (x y : Fin k → ℤ) :
    pairL_gen k x (c • y) = c * pairL_gen k x y := by
  unfold pairL_gen
  simp only [Pi.smul_apply, smul_eq_mul]
  have h : ∀ i : Fin k, (∑ j : Fin k, (if i = j then (0 : ℤ) else -1) * (c * y j)) =
      c * (∑ j : Fin k, (if i = j then (0 : ℤ) else -1) * y j) := by
    intro i; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
  simp_rw [h, mul_left_comm, ← Finset.mul_sum]

private lemma pairL_gen_neg_right (k : ℕ) (x y : Fin k → ℤ) :
    pairL_gen k x (-y) = -pairL_gen k x y := by
  have h : -y = (-1 : ℤ) • y := by ext i; simp
  rw [h, pairL_gen_smul_right]
  ring

theorem u_pair_beta_zero (k : ℕ) (j : Fin k) :
    pairGen k (u_gen k) (beta_gen k j) = 0 := by
  unfold pairGen u_gen beta_gen
  rw [pair_smul_left, pair_neg_right, theta_norm]
  rw [pairL_gen_smul_left, pairL_gen_neg_right, pairL_gen_N_n]
  ring

theorem u_pair_root (k : ℕ) (α : Fin 8 → ℤ) :
    pairGen k (u_gen k) (α, 0) = ((k : ℤ) - 1) * pair α theta := by
  unfold pairGen u_gen
  have hz : pairL_gen k ((2 : ℤ) • N_gen k) 0 = 0 := by
    unfold pairL_gen; simp
  rw [hz, add_zero, pair_smul_left]
  have hsym : pair theta α = pair α theta := by
    unfold pair
    have hE8 : E8ᵀ = E8 := by decide +kernel
    rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, hE8, dotProduct_comm]
  rw [hsym]

theorem roots_orth_theta_count :
    (rl.countP fun α => decide (pair α theta = 0)) = 126 := by
  decide +kernel

theorem u_norm_general (k : ℕ) :
    pairGen k (u_gen k) (u_gen k) = -2 * ((k : ℤ) ^ 2 - 1) := by
  unfold pairGen u_gen
  rw [pair_smul_left, pair_smul_right, theta_norm, pairL_gen_smul_left, pairL_gen_smul_right,
    pairL_gen_N_N]
  ring

theorem u_norm_4 : pairGen 4 (u_gen 4) (u_gen 4) = -30 := by
  rw [u_norm_general 4]; norm_num

theorem u_norm_8 : pairGen 8 (u_gen 8) (u_gen 8) = -126 := by
  rw [u_norm_general 8]; norm_num

theorem theta_pair_b_outward : pair theta b = -1 := by decide

theorem theta_pair_b_all256 :
    entries256.length = 256 ∧
    (∀ e ∈ entries256, pair theta e.2 = 1 ∨ pair theta e.2 = -1) ∧
    (entries256.countP fun e => decide (pair theta e.2 = 1)) = 128 ∧
    (entries256.countP fun e => decide (pair theta e.2 = -1)) = 128 := by
  have hall : (entries256.all fun e => decide (pair theta e.2 = 1 ∨ pair theta e.2 = -1)) = true := by
    decide +kernel
  refine ⟨by decide +kernel, ?_, by decide +kernel, by decide +kernel⟩
  intro e he
  exact of_decide_eq_true (List.all_eq_true.mp hall e he)

#print axioms theta_norm
#print axioms u_pair_beta_zero
#print axioms u_pair_root
#print axioms roots_orth_theta_count
#print axioms u_norm_general
#print axioms u_norm_4
#print axioms u_norm_8
#print axioms theta_pair_b_outward
#print axioms theta_pair_b_all256

end Physics.SpaceTime.TheVectorBesideTheTail
