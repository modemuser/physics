import Mathlib
import Physics.Stack.ADayHoldsNoPosition

/-!
# Four Renderings (`FourRenderings`)

**Records:** CRY-1482
**Shows:**
- §1 `fourRenderings_equiv`: for any `g : Mat8` preserving `E8` (`gᵀ * E8 * g = E8`) with inverse `gi` (`g * gi = 1`, `gi * g = 1`), rendering `g *ᵥ χ` by `W` gives the same day sum as rendering `χ` by the conjugated model `gi * W * g` with reading root `gi *ᵥ theta`, and both equal `pair χ (gᵀ *ᵥ dayVec)` / `pair (g *ᵥ.
- §2 Exact `e2` integer identities (`e2 q = q 0 * q 1 + ... + q 2 * q 3`):
- `(a, a, a, a) ↦ 6 a²`
- `(a, a, a, b) ↦ 3 a (a + b)`
- `(a, a, b, b) ↦ a² + 4 a b + b²`, vanishing iff `a = 0 ∧ b = 0`
**Does not show:**
- Four vectors `Fin 4 → Vec8`, or one vector `χ` under four isometries `g_k ∈ Aut(E8)`.
- Any reading of these integer patterns (no words from the observer side appear here).
**Rests on:** none (mathematics only)
-/

namespace Physics.Stack.FourRenderings

open Matrix Physics.E8.Storeys
open Physics.E8.Roof (pair)
open Physics.Tick.TickIsThreeClocks (W theta)
open Physics.Stack.TheStoreysWeylGroups
open Physics.Stack.TheLatchTurnsInFour
open Physics.Stack.TheOppositeIsTheSameTurn
open Physics.Stack.ADayHoldsNoPosition

/-! ## §1 Four roots by one tower = one root by four conjugated towers -/

def fourRenderings (χs : Fin 4 → Vec8) : Fin 4 → ℤ := fun k => daySum (χs k)

theorem conj_pow_eq (g gi : Mat8) (hinv1 : g * gi = 1) (hinv2 : gi * g = 1) (k : ℕ) :
    (gi * W * g) ^ k = gi * W ^ k * g := by
  induction k with
  | zero => simpa using hinv2.symm
  | succ n ih =>
    rw [pow_succ, ih]
    calc gi * W ^ n * g * (gi * W * g)
        = gi * W ^ n * (g * gi) * W * g := by simp only [Matrix.mul_assoc]
      _ = gi * W ^ n * W * g := by rw [hinv1, Matrix.mul_one]
      _ = gi * (W ^ n * W) * g := by simp only [Matrix.mul_assoc]
      _ = gi * W ^ (n + 1) * g := by rw [← pow_succ]

theorem fourRenderings_equiv (g gi : Mat8) (hE : gᵀ * E8 * g = E8)
    (hinv1 : g * gi = 1) (hinv2 : gi * g = 1) (χ : Vec8) :
    daySum (g *ᵥ χ) =
      ∑ t ∈ Finset.range 30, pair (((gi * W * g) ^ (t + 1)) *ᵥ χ) (gi *ᵥ theta) := by
  simp only [daySum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [conj_pow_eq g gi hinv1 hinv2 (t + 1)]
  have hmv : (gi * W ^ (t + 1) * g) *ᵥ χ = gi *ᵥ ((W ^ (t + 1)) *ᵥ (g *ᵥ χ)) := by
    simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]
  rw [hmv]
  have hp : ∀ u v : Vec8, pair (gi *ᵥ u) (gi *ᵥ v) = pair u v := by
    intro u v
    have hgiT : giᵀ * E8 * gi = E8 := by
      calc giᵀ * E8 * gi
          = giᵀ * (gᵀ * E8 * g) * gi := by rw [hE]
        _ = (g * gi)ᵀ * E8 * (g * gi) := by
            rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
        _ = E8 := by rw [hinv1, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
    have hT : (gi *ᵥ u) ⬝ᵥ (E8 *ᵥ (gi *ᵥ v)) = u ⬝ᵥ ((giᵀ * E8 * gi) *ᵥ v) := by
      calc (gi *ᵥ u) ⬝ᵥ (E8 *ᵥ (gi *ᵥ v))
          = (u ᵥ* giᵀ) ⬝ᵥ (E8 *ᵥ (gi *ᵥ v)) := by
              congr 1; ext j
              simp [Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.transpose_apply, mul_comm]
        _ = u ⬝ᵥ (giᵀ *ᵥ (E8 *ᵥ (gi *ᵥ v))) := by rw [← Matrix.dotProduct_mulVec]
        _ = u ⬝ᵥ ((giᵀ * E8 * gi) *ᵥ v) := by
              simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    simp only [pair]; rw [hT, hgiT]
  exact (hp ((W ^ (t + 1)) *ᵥ (g *ᵥ χ)) theta).symm

/-! ## §2 Exact quadratic invariant `e2` on integer quadruples -/

def quadSum (q : Fin 4 → ℤ) : ℤ := q 0 + q 1 + q 2 + q 3

def e2 (q : Fin 4 → ℤ) : ℤ :=
  q 0 * q 1 + q 0 * q 2 + q 0 * q 3 + q 1 * q 2 + q 1 * q 3 + q 2 * q 3

theorem e2_eq_sum_sq_sub (q : Fin 4 → ℤ) :
    2 * e2 q = (quadSum q) ^ 2 - (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2) := by
  unfold e2 quadSum; ring

theorem e2_aaaa (a : ℤ) : e2 ![a, a, a, a] = 6 * a ^ 2 := by
  unfold e2; simp; ring

theorem e2_aaab (a b : ℤ) : e2 ![a, a, a, b] = 3 * a * (a + b) := by
  unfold e2; simp; ring

theorem e2_aabb (a b : ℤ) : e2 ![a, a, b, b] = a ^ 2 + 4 * a * b + b ^ 2 := by
  unfold e2; simp; ring

private lemma sq_eq_three_sq_zero : ∀ n m : ℕ, n ^ 2 = 3 * m ^ 2 → m = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro m hnm
    by_cases hn : n = 0
    · subst hn; simp at hnm; exact hnm
    have h3 : 3 ∣ n ^ 2 := ⟨m ^ 2, hnm⟩
    have hn3 : 3 ∣ n := Nat.Prime.dvd_of_dvd_pow (by decide) h3
    obtain ⟨k, rfl⟩ := hn3
    have hm3 : 3 ∣ m ^ 2 := ⟨k ^ 2, by linarith⟩
    have hm_dvd : 3 ∣ m := Nat.Prime.dvd_of_dvd_pow (by decide) hm3
    obtain ⟨m', rfl⟩ := hm_dvd
    have hk : k ^ 2 = 3 * m' ^ 2 := by nlinarith
    have hm0 : m' = 0 := ih k (by omega) m' hk
    omega

theorem e2_aabb_eq_zero_iff (a b : ℤ) : e2 ![a, a, b, b] = 0 ↔ a = 0 ∧ b = 0 := by
  rw [e2_aabb]
  constructor
  · intro h
    have hsq : (a + 2 * b) ^ 2 = 3 * b ^ 2 := by linarith
    have hnat : (a + 2 * b).natAbs ^ 2 = 3 * b.natAbs ^ 2 := by
      zify
      simpa only [sq_abs] using hsq
    have hm0 : b.natAbs = 0 := sq_eq_three_sq_zero _ _ hnat
    have hb0 : b = 0 := Int.natAbs_eq_zero.mp hm0
    subst hb0
    have ha0 : a = 0 := by nlinarith
    exact ⟨ha0, rfl⟩
  · rintro ⟨rfl, rfl⟩; norm_num

theorem e2_a_neg_a_b_neg_b (a b : ℤ) :
    quadSum ![a, -a, b, -b] = 0 ∧ e2 ![a, -a, b, -b] = -(a ^ 2 + b ^ 2) := by
  unfold quadSum e2; simp; ring

theorem e2_aaa_neg_a (a : ℤ) : e2 ![a, a, a, -a] = 0 := by
  unfold e2; simp

theorem e2_aa_neg_a_neg_a (a : ℤ) : e2 ![a, a, -a, -a] = -2 * a ^ 2 := by
  unfold e2; simp; ring

end Physics.Stack.FourRenderings
