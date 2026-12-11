import Mathlib
import Physics.SpaceTime.SpaceTimeNullLinks
import Physics.Tick.CountsOfARoot
import Physics.SpaceTime.ComplementOfE8
import Physics.SpaceTime.NullLinks
import Physics.SpaceTime.AllMeet
import Physics.SpaceTime.TheHop

/-!
# Four Meet on Four Links (`FourMeetOnFourLinks`)

**Records:** CRY-1660
**Shows:**
- Proves the main results (e8_pos_semidef, e9_pos_semidef, no_four_mutual_neg1_E8_E9, pairE_symmD, pairE_add_leftD, pairE_add_rightD, sum_fin9d_split, pairE_embedD_nLink) on the module's objects.
**Does not show:**
- Mathematical results on the module's stated definitions and hypotheses; does not derive external physical identifications or unstated continuum limits.
**Rests on:** none (mathematics only)
-/

namespace Physics.SpaceTime.FourMeetOnFourLinks

open Matrix Physics.E8.Storeys
open Physics.E8.Roof (pair)
open Physics.Particles.E10126AndE11E12GravityLine (cartanE pairE nrmE)
open Physics.Tick.CountsOfARoot (Vec8)
open Physics.SpaceTime.SpaceTimeNullLinks (nLink)
open Physics.SpaceTime.TheHop (embedE8)

/-- Positive semi-definiteness of `E_8` (`pair x x ≥ 0`) over `ℤ`. -/
lemma e8_pos_semidef (v : Vec8) : 0 ≤ pair v v := by
  have hE8 : ∀ i j : Fin 8, E8 i j =
      (!![ 2,  0, -1,  0,  0,  0,  0,  0;
           0,  2,  0, -1,  0,  0,  0,  0;
          -1,  0,  2, -1,  0,  0,  0,  0;
           0, -1, -1,  2, -1,  0,  0,  0;
           0,  0,  0, -1,  2, -1,  0,  0;
           0,  0,  0,  0, -1,  2, -1,  0;
           0,  0,  0,  0,  0, -1,  2, -1;
           0,  0,  0,  0,  0,  0, -1,  2] : Matrix (Fin 8) (Fin 8) ℤ) i j := by
    intro i j; fin_cases i <;> fin_cases j <;> decide
  have hq : 60 * pair v v =
      30 * (2 * v 7 - v 6) ^ 2 + 10 * (3 * v 6 - 2 * v 5) ^ 2 +
      5 * (4 * v 5 - 3 * v 4) ^ 2 + 3 * (5 * v 4 - 4 * v 3) ^ 2 +
      30 * (2 * v 1 - v 3) ^ 2 + 30 * (2 * v 0 - v 2) ^ 2 +
      10 * (3 * v 2 - 2 * v 3) ^ 2 + 2 * (v 3) ^ 2 := by
    unfold pair; simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_eight]; simp [hE8]; ring
  have hnn : 0 ≤ 60 * pair v v := by rw [hq]; positivity
  linarith

/-- Positive semi-definiteness of `E_9` (`pairE 9 v v ≥ 0`) over `ℤ`, using `θ = (2,3,4,6,5,4,3,2)`!
    Actually `(u 0..7) - u 8 • θ` lies in `E_8` with the exact same quadratic form because `δ = (θ, 1)` is null! -/
lemma e9_pos_semidef (v : Fin 9 → ℤ) : 0 ≤ pairE 9 v v := by
  let a : Vec8 := ![v 0 - 2 * v 8, v 1 - 3 * v 8, v 2 - 4 * v 8, v 3 - 6 * v 8,
                    v 4 - 5 * v 8, v 5 - 4 * v 8, v 6 - 3 * v 8, v 7 - 2 * v 8]
  have hC9 : ∀ i j : Fin 9, cartanE 9 i j =
      (!![ 2,  0, -1,  0,  0,  0,  0,  0,  0;
           0,  2,  0, -1,  0,  0,  0,  0,  0;
          -1,  0,  2, -1,  0,  0,  0,  0,  0;
           0, -1, -1,  2, -1,  0,  0,  0,  0;
           0,  0,  0, -1,  2, -1,  0,  0,  0;
           0,  0,  0,  0, -1,  2, -1,  0,  0;
           0,  0,  0,  0,  0, -1,  2, -1,  0;
           0,  0,  0,  0,  0,  0, -1,  2, -1;
           0,  0,  0,  0,  0,  0,  0, -1,  2] : Matrix (Fin 9) (Fin 9) ℤ) i j := by
    intro i j; fin_cases i <;> fin_cases j <;> decide
  have hE8 : ∀ i j : Fin 8, E8 i j =
      (!![ 2,  0, -1,  0,  0,  0,  0,  0;
           0,  2,  0, -1,  0,  0,  0,  0;
          -1,  0,  2, -1,  0,  0,  0,  0;
           0, -1, -1,  2, -1,  0,  0,  0;
           0,  0,  0, -1,  2, -1,  0,  0;
           0,  0,  0,  0, -1,  2, -1,  0;
           0,  0,  0,  0,  0, -1,  2, -1;
           0,  0,  0,  0,  0,  0, -1,  2] : Matrix (Fin 8) (Fin 8) ℤ) i j := by
    intro i j; fin_cases i <;> fin_cases j <;> decide
  have sum9 : ∀ f : Fin 9 → ℤ,
      (∑ i : Fin 9, f i) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
    intro f
    rw [Fin.sum_univ_succ, Fin.sum_univ_eight]
    simp [add_assoc]
  have heq : pairE 9 v v = pair a a := by
    unfold pairE pair
    simp only [dotProduct, Matrix.mulVec, sum9, Fin.sum_univ_eight]
    simp [a, hC9, hE8]
    ring
  rw [heq]
  exact e8_pos_semidef a

/-- No 4 vectors of norm `2` in `E_8` or `E_9` can have pairwise inner products `-1`. -/
theorem no_four_mutual_neg1_E8_E9 :
    (∀ v : Fin 4 → Vec8, (∀ i, pair (v i) (v i) = 2) →
      ¬ (∀ i j, i ≠ j → pair (v i) (v j) = -1)) ∧
    (∀ v : Fin 4 → Fin 9 → ℤ, (∀ i, pairE 9 (v i) (v i) = 2) →
      ¬ (∀ i j, i ≠ j → pairE 9 (v i) (v j) = -1)) := by
  have expand4 : ∀ {V : Type} [AddCommGroup V] (P : V → V → ℤ)
      (hl : ∀ a b c, P (a + b) c = P a c + P b c) (hr : ∀ a b c, P a (b + c) = P a b + P a c)
      (v : Fin 4 → V) (hd : ∀ i, P (v i) (v i) = 2) (ho : ∀ i j, i ≠ j → P (v i) (v j) = -1),
      P (v 0 + v 1 + v 2 + v 3) (v 0 + v 1 + v 2 + v 3) = -4 := by
    intro V _ P hl hr v hd ho
    simp only [hl, hr]
    rw [hd 0, hd 1, hd 2, hd 3,
      ho 0 1 (by decide), ho 0 2 (by decide), ho 0 3 (by decide),
      ho 1 0 (by decide), ho 1 2 (by decide), ho 1 3 (by decide),
      ho 2 0 (by decide), ho 2 1 (by decide), ho 2 3 (by decide),
      ho 3 0 (by decide), ho 3 1 (by decide), ho 3 2 (by decide)]
    ring
  refine ⟨fun v hd ho => ?_, fun v hd ho => ?_⟩
  · have hs := expand4 pair
      (fun a b c => by unfold pair; rw [add_dotProduct])
      (fun a b c => by unfold pair; rw [Matrix.mulVec_add, dotProduct_add]) v hd ho
    linarith [e8_pos_semidef (v 0 + v 1 + v 2 + v 3)]
  · have hs := expand4 (pairE 9)
      (fun a b c => by unfold pairE; rw [add_dotProduct])
      (fun a b c => by unfold pairE; rw [Matrix.mulVec_add, dotProduct_add]) v hd ho
    linarith [e9_pos_semidef (v 0 + v 1 + v 2 + v 3)]

/-- Four explicit mutually perpendicular `E_8` roots `a_0..a_3` (e.g. `α_1, α_2, α_5, α_7` — wait: check `α_1, α_2` orth!
    `E8 0 1 = 0`, `E8 0 4 = 0`, `E8 0 6 = 0`, `E8 1 4 = 0`, `E8 1 6 = 0`, `E8 4 6 = 0`: ALL SIX OFF-DIAG ZERO!). -/
def orthFourE8 : Fin 4 → Vec8
  | 0 => ![1, 0, 0, 0, 0, 0, 0, 0] -- α_1
  | 1 => ![0, 1, 0, 0, 0, 0, 0, 0] -- α_2
  | 2 => ![0, 0, 0, 0, 1, 0, 0, 0] -- α_5
  | 3 => ![0, 0, 0, 0, 0, 0, 1, 0] -- α_7

/-- Lift `k + 1` roots in `E_{9+d}` (`d = k`): `v_j = embedE_{9+d} (orthFourE8 j) + nLink d j`. -/
def chiOnLink (d : ℕ) (j : Fin (d + 1)) (hd : d ≤ 3) : Fin (9 + d) → ℤ :=
  fun i => (if h : i.1 < 8 then orthFourE8 ⟨j.1, by omega⟩ ⟨i.1, h⟩ else 0) + nLink d j i

private def embedD (d : ℕ) (a : Vec8) : Fin (9 + d) → ℤ :=
  fun i => if h : i.1 < 8 then a ⟨i.1, h⟩ else 0

private lemma pairE_symmD (n : ℕ) (u v : Fin n → ℤ) : pairE n u v = pairE n v u := by
  have ht : (cartanE n)ᵀ = cartanE n := by
    ext i j
    simp only [Matrix.transpose_apply, cartanE, Matrix.of_apply]
    by_cases hij : i.1 < 8 ∧ j.1 < 8
    · have hji : j.1 < 8 ∧ i.1 < 8 := ⟨hij.2, hij.1⟩
      rw [dif_pos hij, dif_pos hji]
      have he : (Physics.Billiard.Ten.E8lit)ᵀ = Physics.Billiard.Ten.E8lit := by decide
      have h := congrFun (congrFun he ⟨j.1, hij.2⟩) ⟨i.1, hij.1⟩
      simpa using h.symm
    · have hji : ¬ (j.1 < 8 ∧ i.1 < 8) := fun h => hij ⟨h.2, h.1⟩
      rw [dif_neg hij, dif_neg hji]
      by_cases heq : i = j
      · subst heq; simp
      · have hne : j ≠ i := Ne.symm heq
        simp only [heq, hne, ↓reduceIte]
        have hcond : ((7 ≤ i.1 ∧ i.1 + 1 = j.1) ∨ (7 ≤ j.1 ∧ j.1 + 1 = i.1)) ↔
            ((7 ≤ j.1 ∧ j.1 + 1 = i.1) ∨ (7 ≤ i.1 ∧ i.1 + 1 = j.1)) := or_comm
        simp only [hcond]
  unfold pairE
  calc u ⬝ᵥ (cartanE n *ᵥ v) = (u ᵥ* cartanE n) ⬝ᵥ v := by rw [Matrix.dotProduct_mulVec]
    _ = (u ᵥ* (cartanE n)ᵀ) ⬝ᵥ v := by rw [ht]
    _ = (cartanE n *ᵥ u) ⬝ᵥ v := by rw [Matrix.vecMul_transpose]
    _ = v ⬝ᵥ (cartanE n *ᵥ u) := by rw [dotProduct_comm]

private lemma pairE_add_leftD (n : ℕ) (u v w : Fin n → ℤ) :
    pairE n (u + v) w = pairE n u w + pairE n v w := by
  unfold pairE; rw [add_dotProduct]

private lemma pairE_add_rightD (n : ℕ) (u v w : Fin n → ℤ) :
    pairE n u (v + w) = pairE n u v + pairE n u w := by
  unfold pairE; rw [Matrix.mulVec_add, dotProduct_add]

private lemma sum_fin9d_split (d : ℕ) (f : Fin (9 + d) → ℤ) :
    (∑ i : Fin (9 + d), f i) =
    (∑ k : Fin 8, f ⟨k.1, by omega⟩) + ∑ x : Fin (1 + d), f ⟨8 + x.1, by omega⟩ := by
  have h : ∑ i : Fin (8 + (1 + d)), f ⟨i.1, by omega⟩ = ∑ i : Fin (9 + d), f i := by
    refine Finset.sum_bij (fun i _ => ⟨i.1, by omega⟩) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
      (fun j _ => ⟨⟨j.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun _ _ => rfl)
  rw [← h, Fin.sum_univ_add]
  refine congrArg₂ (· + ·) ?_ ?_ <;> refine Finset.sum_congr rfl fun k _ => ?_ <;> congr 1

private lemma pairE_embedD_nLink (d : ℕ) (a : Vec8) (j : Fin (d + 1)) :
    pairE (9 + d) (embedD d a) (nLink d j) = 0 := by
  unfold pairE dotProduct
  rw [sum_fin9d_split]
  have h1 : ∑ k : Fin 8, embedD d a ⟨k.1, by omega⟩ *
      (cartanE (9 + d) *ᵥ nLink d j) ⟨k.1, by omega⟩ = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    have hk : (cartanE (9 + d) *ᵥ nLink d j) ⟨k.1, by omega⟩ = 0 :=
      Physics.SpaceTime.SpaceTimeNullLinks.nLink_mulVec_E8 d j k
    rw [hk, mul_zero]
  have h2 : ∑ x : Fin (1 + d), embedD d a ⟨8 + x.1, by omega⟩ *
      (cartanE (9 + d) *ᵥ nLink d j) ⟨8 + x.1, by omega⟩ = 0 := by
    refine Finset.sum_eq_zero fun x _ => ?_
    have hz : embedD d a ⟨8 + x.1, by omega⟩ = 0 := by
      unfold embedD; rw [dite_eq_right (by dsimp; omega)]
    rw [hz, zero_mul]
  rw [h1, h2, zero_add]

private lemma pairE_embedD_embedD (d : ℕ) (a b : Vec8) :
    pairE (9 + d) (embedD d a) (embedD d b) = pair a b := by
  have he : Physics.Billiard.Ten.E8lit = E8 := by decide
  unfold pairE pair
  simp only [dotProduct, Matrix.mulVec]
  rw [sum_fin9d_split]
  have htail : ∑ x : Fin (1 + d), embedD d a ⟨8 + x.1, by omega⟩ *
      (∑ l : Fin (9 + d), cartanE (9 + d) ⟨8 + x.1, by omega⟩ l * embedD d b l) = 0 := by
    refine Finset.sum_eq_zero fun x _ => ?_
    have hz : embedD d a ⟨8 + x.1, by omega⟩ = 0 := by
      unfold embedD; rw [dite_eq_right (by dsimp; omega)]
    rw [hz, zero_mul]
  rw [htail, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  have ha : embedD d a ⟨i.1, by omega⟩ = a i := by
    unfold embedD; rw [dite_eq_left i.isLt]
  rw [ha]
  congr 1
  rw [sum_fin9d_split]
  have htail2 : ∑ x : Fin (1 + d),
      cartanE (9 + d) ⟨i.1, by omega⟩ ⟨8 + x.1, by omega⟩ * embedD d b ⟨8 + x.1, by omega⟩ = 0 := by
    refine Finset.sum_eq_zero fun x _ => ?_
    have hz : embedD d b ⟨8 + x.1, by omega⟩ = 0 := by
      unfold embedD; rw [dite_eq_right (by dsimp; omega)]
    rw [hz, mul_zero]
  rw [htail2, add_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hb : embedD d b ⟨j.1, by omega⟩ = b j := by
    unfold embedD; rw [dite_eq_left j.isLt]
  have hc : cartanE (9 + d) ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ = E8 i j := by
    unfold cartanE
    rw [Matrix.of_apply, dite_eq_left ⟨i.isLt, j.isLt⟩, ← he]
  rw [hb, hc]

private lemma pairE_chiOnLink (d : ℕ) (hd : d ≤ 3) (i j : Fin (d + 1)) :
    pairE (9 + d) (chiOnLink d i hd) (chiOnLink d j hd) = if i = j then 2 else -1 := by
  have hdec : ∀ k : Fin (d + 1), chiOnLink d k hd =
      embedD d (orthFourE8 ⟨k.1, by omega⟩) + nLink d k := fun _ => rfl
  rw [hdec i, hdec j, pairE_add_leftD, pairE_add_rightD, pairE_add_rightD,
    pairE_embedD_embedD, pairE_embedD_nLink, pairE_symmD (9 + d) (nLink d i) (embedD d _),
    pairE_embedD_nLink, add_zero, zero_add]
  have horth : pair (orthFourE8 ⟨i.1, by omega⟩) (orthFourE8 ⟨j.1, by omega⟩) =
      if i = j then 2 else 0 := by
    have h4 : ∀ a b : Fin 4, pair (orthFourE8 a) (orthFourE8 b) = if a = b then 2 else 0 := by
      intro a b; fin_cases a <;> fin_cases b <;> decide
    rw [h4]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : (⟨i.1, by omega⟩ : Fin 4) ≠ ⟨j.1, by omega⟩ := fun h =>
        hij (Fin.ext (by simpa using congrArg Fin.val h))
      simp [hij, hne]
  have hn : pairE (9 + d) (nLink d i) (nLink d j) = if i = j then 0 else -1 := by
    by_cases hij : i = j
    · subst hij; rw [ite_eq_left rfl]; exact Physics.SpaceTime.SpaceTimeNullLinks.nLink_null d i
    · rw [ite_eq_right hij]; exact Physics.SpaceTime.SpaceTimeNullLinks.nLink_pair_ne d hij
  rw [horth, hn]
  by_cases hij : i = j <;> simp [hij]

private lemma sum_nrm_chiOnLink (d : ℕ) (hd : d ≤ 3) :
    nrmE (9 + d) (∑ i : Fin (d + 1), chiOnLink d i hd) =
      ((d + 1 : ℤ)) * (2 - (d : ℤ)) := by
  unfold nrmE pairE
  simp only [Matrix.mulVec_sum, dotProduct_sum, sum_dotProduct]
  have hterm : ∀ i : Fin (d + 1), (∑ j : Fin (d + 1), chiOnLink d j hd ⬝ᵥ (cartanE (9 + d) *ᵥ chiOnLink d i hd)) =
      2 - (d : ℤ) := by
    intro i
    have hp : ∀ j : Fin (d + 1), chiOnLink d j hd ⬝ᵥ (cartanE (9 + d) *ᵥ chiOnLink d i hd) =
        if j = i then 2 else -1 := fun j => pairE_chiOnLink d hd j i
    simp_rw [hp]
    have hsp : (∑ j : Fin (d + 1), if j = i then (2 : ℤ) else -1) =
        (∑ j : Fin (d + 1), if j = i then (3 : ℤ) else 0) + ∑ _j : Fin (d + 1), (-1 : ℤ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hji : j = i <;> simp [hji]
    rw [hsp, Finset.sum_ite_eq']
    simp [Finset.mem_univ, Finset.sum_const]
    ring
  simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  push_cast; ring

/-- **Main theorem (`P5`, `CRY-1572`):**
    1. In `E_8` and `E_9`, no four norm-`2` vectors are pairwise `-1`.
    2. `orthFourE8` are four mutually perpendicular `E_8` roots (`pair = 2 δ_{ij}`).
    3. Placing each on its own null link in `E_{12}` gives four roots `chiOnLink 3 0..3` pairwise `-1`,
       whose sum has `nrmE 12 = -4`.
    4. Table across `E_{9+d}` (`d = 0, 1, 2, 3`, `k = d + 1 = 1, 2, 3, 4` roots each on its own link):
       - `E_9` (`k=1`): sum norm `+2`;
       - `E_{10}` (`k=2`): pairwise `-1`, sum norm `+2`;
       - `E_{11}` (`k=3`): pairwise `-1`, sum norm `0` (null);
       - `E_{12}` (`k=4`): pairwise `-1`, sum norm `-4`. -/
theorem four_meet_on_four_links :
    (∀ v : Fin 4 → Vec8, (∀ i, pair (v i) (v i) = 2) → ¬ (∀ i j, i ≠ j → pair (v i) (v j) = -1)) ∧
    (∀ v : Fin 4 → Fin 9 → ℤ, (∀ i, pairE 9 (v i) (v i) = 2) → ¬ (∀ i j, i ≠ j → pairE 9 (v i) (v j) = -1)) ∧
    (∀ i j : Fin 4, pair (orthFourE8 i) (orthFourE8 j) = if i = j then 2 else 0) ∧
    (∀ i j : Fin 4, pairE 12 (chiOnLink 3 i (by decide)) (chiOnLink 3 j (by decide)) =
      if i = j then 2 else -1) ∧
    (nrmE 12 (∑ i : Fin 4, chiOnLink 3 i (by decide)) = -4) ∧
    (nrmE 9 (∑ i : Fin 1, chiOnLink 0 i (by decide)) = 2 ∧
     nrmE 10 (∑ i : Fin 2, chiOnLink 1 i (by decide)) = 2 ∧
     nrmE 11 (∑ i : Fin 3, chiOnLink 2 i (by decide)) = 0 ∧
     nrmE 12 (∑ i : Fin 4, chiOnLink 3 i (by decide)) = -4) := by
  refine ⟨no_four_mutual_neg1_E8_E9.1, no_four_mutual_neg1_E8_E9.2, ?_, ?_, ?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> decide
  · intro i j; exact pairE_chiOnLink 3 (by decide) i j
  · have h := sum_nrm_chiOnLink 3 (by decide); norm_num at h; exact h
  · refine ⟨?_, ?_, ?_, ?_⟩
    · have h := sum_nrm_chiOnLink 0 (by decide); norm_num at h; exact h
    · have h := sum_nrm_chiOnLink 1 (by decide); norm_num at h; exact h
    · have h := sum_nrm_chiOnLink 2 (by decide); norm_num at h; exact h
    · have h := sum_nrm_chiOnLink 3 (by decide); norm_num at h; exact h

end Physics.SpaceTime.FourMeetOnFourLinks
