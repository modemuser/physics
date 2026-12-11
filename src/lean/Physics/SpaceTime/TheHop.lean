import Mathlib
import Physics.Tick.TickIsThreeClocks
import Physics.Tick.CountsOfARoot
import Physics.SpaceTime.SpaceTimeNullLinks
import Physics.SpaceTime.ComplementOfE8
import Physics.SpaceTime.NullLinks

/-!
# The Hop (`TheHop`)

**Records:** CRY-1657
**Shows:**
- Proves the main results (eVec8_eq_nLink0_sub_theta, sum_fin12_split, embedE8_pair, nLink0_eq_deltaN12, nLink_orth_embedE8, pairE_embedE8_embedM, pairE_add_right, pairE_sub_left) on the module's objects.
**Does not show:**
- Mathematical results on the module's stated definitions and hypotheses; does not derive external physical identifications or unstated continuum limits.
**Rests on:** none (mathematics only)
-/

namespace Physics.SpaceTime.TheHop

open Matrix Physics.E8.Storeys
open Physics.E8.Roof (pair)
open Physics.Particles.E10126AndE11E12GravityLine (cartanE pairE eVec)
open Physics.Tick.TickIsThreeClocks (theta)
open Physics.Tick.CountsOfARoot (Vec8)
open Physics.SpaceTime.ComplementOfE8 (deltaN)
open Physics.SpaceTime.SpaceTimeNullLinks (nLink)

/-- Embed an `E_8` vector `a : Vec8` into `ℤ^{12}` (supported on `0..7`). -/
def embedE8 (a : Vec8) : Fin 12 → ℤ :=
  fun i => if h : i.1 < 8 then a ⟨i.1, h⟩ else 0

/-- Embed link-lattice coordinates `x : Fin 4 → ℤ` into `M = span(nLink 3 0..3) ⊂ E_{12}`. -/
def embedM (x : Fin 4 → ℤ) : Fin 12 → ℤ :=
  fun i => ∑ j : Fin 4, x j * nLink 3 j i

/-- Simple reflection `s_k` (`k : Fin 12`) in `E_{12}`: `v ↦ v - ⟨eVec 12 k, v⟩ eVec 12 k`. -/
def refl12 (k : Fin 12) (v : Fin 12 → ℤ) : Fin 12 → ℤ :=
  fun i => v i - pairE 12 (eVec 12 k) v * eVec 12 k i

private lemma eVec8_eq_nLink0_sub_theta :
    eVec 12 ⟨8, by decide⟩ = fun i => nLink 3 0 i - embedE8 θ i := by
  ext i
  fin_cases i <;> decide

private lemma sum_fin12_split (f : Fin 12 → ℤ) :
    (∑ i : Fin 12, f i) =
    (∑ i : Fin 8, f ⟨i.1, by omega⟩) + f ⟨8, by omega⟩ + f ⟨9, by omega⟩ + f ⟨10, by omega⟩ + f ⟨11, by omega⟩ := by
  rw [Fin.sum_univ_add (a := 8) (b := 4)]
  have hL : (∑ i : Fin 8, f (Fin.castAdd 4 i)) = ∑ i : Fin 8, f ⟨i.1, by omega⟩ := rfl
  rw [hL, Fin.sum_univ_four]
  have h8 : (Fin.natAdd 8 (0 : Fin 4) : Fin 12) = ⟨8, by omega⟩ := Fin.ext rfl
  have h9 : (Fin.natAdd 8 (1 : Fin 4) : Fin 12) = ⟨9, by omega⟩ := Fin.ext rfl
  have h10 : (Fin.natAdd 8 (2 : Fin 4) : Fin 12) = ⟨10, by omega⟩ := Fin.ext rfl
  have h11 : (Fin.natAdd 8 (3 : Fin 4) : Fin 12) = ⟨11, by omega⟩ := Fin.ext rfl
  rw [h8, h9, h10, h11]
  ring

lemma embedE8_pair (a b : Vec8) :
    pairE 12 (embedE8 a) (embedE8 b) = pair a b := by
  have hc : ∀ i j : Fin 8, cartanE 12 ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ = E8 i j := by
    intro i j; fin_cases i <;> fin_cases j <;> decide
  unfold pairE pair
  simp only [dotProduct, Matrix.mulVec]
  rw [sum_fin12_split]
  have hz : ∀ (v : Vec8) (k : Fin 12), ¬ (k.1 < 8) → embedE8 v k = 0 := fun v k hk => by
    unfold embedE8; rw [dif_neg hk]
  simp only [hz a ⟨8, by omega⟩ (by decide), hz a ⟨9, by omega⟩ (by decide),
    hz a ⟨10, by omega⟩ (by decide), hz a ⟨11, by omega⟩ (by decide), zero_mul, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sum_fin12_split]
  simp only [hz b ⟨8, by omega⟩ (by decide), hz b ⟨9, by omega⟩ (by decide),
    hz b ⟨10, by omega⟩ (by decide), hz b ⟨11, by omega⟩ (by decide), mul_zero, add_zero]
  have ha : embedE8 a ⟨i.1, by omega⟩ = a i := by unfold embedE8; simp [i.isLt]
  rw [ha]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have hb : embedE8 b ⟨j.1, by omega⟩ = b j := by unfold embedE8; simp [j.isLt]
  rw [hc, hb]

private lemma nLink0_eq_deltaN12 : nLink 3 0 = deltaN 12 := by
  ext i; fin_cases i <;> decide

lemma nLink_orth_embedE8 (j : Fin 4) (a : Vec8) :
    pairE 12 (nLink 3 j) (embedE8 a) = 0 := by
  have hcol : ∀ k : Fin 8, (cartanE 12 *ᵥ nLink 3 j) ⟨k.1, by omega⟩ = 0 := by
    intro k; fin_cases j <;> fin_cases k <;> decide
  have hsym : pairE 12 (nLink 3 j) (embedE8 a) = pairE 12 (embedE8 a) (nLink 3 j) := by
    have ht : (cartanE 12)ᵀ = cartanE 12 := by decide
    unfold pairE
    calc nLink 3 j ⬝ᵥ (cartanE 12 *ᵥ embedE8 a)
        = (nLink 3 j ᵥ* cartanE 12) ⬝ᵥ embedE8 a := by rw [Matrix.dotProduct_mulVec]
      _ = (nLink 3 j ᵥ* (cartanE 12)ᵀ) ⬝ᵥ embedE8 a := by rw [ht]
      _ = (cartanE 12 *ᵥ nLink 3 j) ⬝ᵥ embedE8 a := by rw [Matrix.vecMul_transpose]
      _ = embedE8 a ⬝ᵥ (cartanE 12 *ᵥ nLink 3 j) := by rw [dotProduct_comm]
  rw [hsym]
  unfold pairE
  simp only [dotProduct]
  rw [sum_fin12_split]
  have hz8 : embedE8 a ⟨8, by omega⟩ = 0 := by simp [embedE8]
  have hz9 : embedE8 a ⟨9, by omega⟩ = 0 := by simp [embedE8]
  have hz10 : embedE8 a ⟨10, by omega⟩ = 0 := by simp [embedE8]
  have hz11 : embedE8 a ⟨11, by omega⟩ = 0 := by simp [embedE8]
  simp only [hz8, hz9, hz10, hz11, zero_mul, add_zero]
  exact Finset.sum_eq_zero fun k _ => by rw [hcol k, mul_zero]

private lemma pairE_embedE8_embedM (a : Vec8) (x : Fin 4 → ℤ) :
    pairE 12 (embedE8 a) (embedM x) = 0 := by
  unfold pairE
  have hsym : embedE8 a ⬝ᵥ (cartanE 12 *ᵥ embedM x) = embedM x ⬝ᵥ (cartanE 12 *ᵥ embedE8 a) := by
    have ht : (cartanE 12)ᵀ = cartanE 12 := by decide
    calc embedE8 a ⬝ᵥ (cartanE 12 *ᵥ embedM x)
        = (embedE8 a ᵥ* cartanE 12) ⬝ᵥ embedM x := by rw [Matrix.dotProduct_mulVec]
      _ = (embedE8 a ᵥ* (cartanE 12)ᵀ) ⬝ᵥ embedM x := by rw [ht]
      _ = (cartanE 12 *ᵥ embedE8 a) ⬝ᵥ embedM x := by rw [Matrix.vecMul_transpose]
      _ = embedM x ⬝ᵥ (cartanE 12 *ᵥ embedE8 a) := by rw [dotProduct_comm]
  rw [hsym]
  simp only [dotProduct, embedM, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun j _ => by
    have ho := nLink_orth_embedE8 j a
    unfold pairE at ho
    simp only [dotProduct] at ho
    have hmul : (∑ i : Fin 12, x j * nLink 3 j i * (cartanE 12 *ᵥ embedE8 a) i) =
        x j * ∑ i : Fin 12, nLink 3 j i * (cartanE 12 *ᵥ embedE8 a) i := by
      simp_rw [mul_assoc, ← Finset.mul_sum]
    rw [hmul, ho, mul_zero]

private lemma pairE_add_right (u v w : Fin 12 → ℤ) :
    pairE 12 u (v + w) = pairE 12 u v + pairE 12 u w := by
  unfold pairE; rw [Matrix.mulVec_add, dotProduct_add]

private lemma pairE_sub_left (u v w : Fin 12 → ℤ) :
    pairE 12 (u - v) w = pairE 12 u w - pairE 12 v w := by
  unfold pairE; rw [sub_dotProduct]

private lemma pairE_symm12 (u v : Fin 12 → ℤ) : pairE 12 u v = pairE 12 v u := by
  have ht : (cartanE 12)ᵀ = cartanE 12 := by decide
  unfold pairE
  calc u ⬝ᵥ (cartanE 12 *ᵥ v) = (u ᵥ* cartanE 12) ⬝ᵥ v := by rw [Matrix.dotProduct_mulVec]
    _ = (u ᵥ* (cartanE 12)ᵀ) ⬝ᵥ v := by rw [ht]
    _ = (cartanE 12 *ᵥ u) ⬝ᵥ v := by rw [Matrix.vecMul_transpose]
    _ = v ⬝ᵥ (cartanE 12 *ᵥ u) := by rw [dotProduct_comm]

/-- **Main theorem (`P2`, `CRY-1572`):**
    For any `(a : Vec8, x : Fin 4 → ℤ)` inside `E_{12} = E_8 ⊕ M`, with
    `p := pairE 12 (embedM x) (deltaN 12) - pair a θ`:
    1. `refl12 ⟨8, _⟩ (embedE8 a + embedM x) = embedE8 (a + p • θ) + embedM (fun j => x j - if j = 0 then p else 0)`.
    2. When `pairE 12 (embedM x) (deltaN 12) = 0`: `p = -pair a θ`, so if `pair a θ = 0` then
       `refl12 ⟨8, _⟩` leaves `embedE8 a + embedM x` unchanged, while if `pair a θ = s` then `x 0`
       shifts by `s` along `nLink 3 0` (`s • nLink 3 0`) and `a` shifts by `(-s) • θ`. -/
theorem the_hop :
    (∀ (a : Vec8) (x : Fin 4 → ℤ),
      let p : ℤ := pairE 12 (embedM x) (deltaN 12) - pair a θ
      refl12 ⟨8, by decide⟩ (embedE8 a + embedM x) =
        embedE8 (a + p • θ) + embedM (fun j => x j - if j = 0 then p else 0)) ∧
    (∀ (a : Vec8) (x : Fin 4 → ℤ),
      pairE 12 (embedM x) (deltaN 12) = 0 →
      (pair a θ = 0 → refl12 ⟨8, by decide⟩ (embedE8 a + embedM x) = embedE8 a + embedM x) ∧
      (∀ s : ℤ, pair a θ = s →
        refl12 ⟨8, by decide⟩ (embedE8 a + embedM x) =
          embedE8 (a - s • θ) + embedM (fun j => x j + if j = 0 then s else 0))) := by
  have hform : ∀ (a : Vec8) (x : Fin 4 → ℤ),
      let p : ℤ := pairE 12 (embedM x) (deltaN 12) - pair a θ
      refl12 ⟨8, by decide⟩ (embedE8 a + embedM x) =
        embedE8 (a + p • θ) + embedM (fun j => x j - if j = 0 then p else 0) := by
    intro a x
    dsimp only
    have hp : pairE 12 (eVec 12 ⟨8, by decide⟩) (embedE8 a + embedM x) =
        pairE 12 (embedM x) (deltaN 12) - pair a θ := by
      rw [eVec8_eq_nLink0_sub_theta]
      change pairE 12 (nLink 3 0 - embedE8 θ) (embedE8 a + embedM x) = _
      rw [pairE_sub_left, pairE_add_right, pairE_add_right]
      rw [nLink_orth_embedE8 0 a, embedE8_pair θ a, pairE_embedE8_embedM θ x]
      have hsym_a : pair θ a = pair a θ := by
        have hE : E8ᵀ = E8 := by decide
        unfold pair
        calc θ ⬝ᵥ (E8 *ᵥ a) = (θ ᵥ* E8) ⬝ᵥ a := by rw [Matrix.dotProduct_mulVec]
          _ = (θ ᵥ* E8ᵀ) ⬝ᵥ a := by rw [hE]
          _ = (E8 *ᵥ θ) ⬝ᵥ a := by rw [Matrix.vecMul_transpose]
          _ = a ⬝ᵥ (E8 *ᵥ θ) := by rw [dotProduct_comm]
      rw [hsym_a, zero_add, add_zero, nLink0_eq_deltaN12, pairE_symm12 (deltaN 12) (embedM x)]
    ext i
    simp only [refl12]
    rw [hp]
    simp only [eVec8_eq_nLink0_sub_theta, Pi.add_apply, embedE8, embedM]
    set p : ℤ := pairE 12 (embedM x) (deltaN 12) - pair a θ
    have hsum : (∑ j : Fin 4, (x j - if j = 0 then p else 0) * nLink 3 j i) =
        (∑ j : Fin 4, x j * nLink 3 j i) - p * nLink 3 0 i := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul]
      rw [Finset.sum_ite_eq']
      simp [Finset.mem_univ]
    rw [hsum]
    by_cases hi : i.1 < 8
    · simp only [hi, ↓reduceDIte, Pi.smul_apply, smul_eq_mul]; ring
    · simp only [hi, ↓reduceDIte]; ring
  refine ⟨hform, fun a x hx0 => ⟨?_, ?_⟩⟩
  · intro h0
    have h := hform a x
    simp only [hx0, h0, sub_self, zero_smul, add_zero, ite_self, sub_zero] at h
    exact h
  · intro s hs
    have h := hform a x
    simp only [hx0, hs, zero_sub] at h
    rw [h]
    congr 1
    · ext i; simp [embedE8, sub_eq_add_neg, neg_smul]
    · ext i; simp only [embedM]; refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j = 0 <;> simp [hj, sub_eq_add_neg]

end Physics.SpaceTime.TheHop
