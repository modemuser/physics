import Physics.Particles.E10126AndE11E12GravityLine
import Physics.SpaceTime.FourNullLinks
import Physics.SpaceTime.NullLinksAllStoreys

/-!
# Forward null links with Gram matrix `1 - J` across `E_{9+d}`

**Records:** CRY-879
**Shows:**
- **Shown (exact integer algebra for every `d : ℕ`, instantiated for `d = 1..8`, and verified against `FourNullLinks` at `d = 3`; no `sorry`, no axiom, no `native_decide`).**
- §1 `nLink d : Fin (d + 1) → Fin (9 + d) → ℤ`: the `d + 1` forward null vectors (`θ` on `0..7`, `1` on `8..8+j`, `0` on `9+j..8+d`).
- §2 `nLink_mulVec_E8`, `nLink_orth_E8`: every `nLink d j` is `cartanE (9 + d)`-orthogonal to all 8 `E8` simple roots `0..7`.
- §3 `cartanE_mulVec_nLink`, `nLink_pair`, `nLink_null`, `nLink_pair_ne`, `linkGramD_eq`, `linkGramD_eq_one_sub_J`, `det_linkGramD`: `(nLink d j)ᵀ (cartanE (9 + d)) (nLink d j) = 0`, `(nLink d j)ᵀ (cartanE (9 + d)) (nLink d l) = -1` for `j ≠ l`, so the Gram matrix is `1 - J` (`NullLinksAllStoreys.N ℤ`) with determinant.
- §4 `timeVec_orth_E8`, `timeVec_square`, `pairE_linComb`, `interval_formula_d`, `interval_formula_two_d`, `nLink_diff_eq_simple_root`: the sum `timeVec d = ∑ j, nLink d j` has square `-d(d + 1)`, linear combinations pair via `1 - J`, and consecutive differences `nLink d (j + 1) - nLink d j` are the `A_d` simple roots.
**Does not show:**
- The diagram family `cartanE (9 + d)` (`= CartanMatrix.E (9 + d)`) in Bourbaki simple-root ordering (`0..7` = `E8`, `8..8+d` = tail nodes `c_9..c_{9+d}`), and the restriction to storeys `d = 1..8` (`E_{10}..E_{17}`).
- That `nLink d` generates all integer vectors in `E_{9+d}` orthogonal to `E8` (saturation is proved for `d = 3` in `Reached/earlier stage/ComplementSpannedByLinks.lean`, and checked in Python for `d = 1..8` in `sims/run1612`).
- Shortest-null-vector minimality among all null vectors in `E8^⊥` (Python enumeration only).
- Signature `(d, 1)` of `cartanE (9 + d)` or `1 - J` (already proved over `ℚ`/`ℝ` in `NullLinksAllStoreys` and `E10126AndE11E12GravityLine` for `n = 8..13`).
**Rests on:** none (mathematics only)
-/

namespace Physics.SpaceTime.SpaceTimeNullLinks

open Matrix
open Physics.E8.Storeys (θ)
open Physics.Particles.E10126AndE11E12GravityLine (cartanE pairE nrmE eVec)
open Physics.Billiard.Ten (E8lit)
open Physics.SpaceTime.FourNullLinks (G n w E8idx pair linkGram linkGram_eq)
open Physics.SpaceTime.NullLinksAllStoreys (N det_N time_self interval_formula
  interval_formula_two)

/-! ## §1 Explicit `d + 1` forward null vectors in `E_{9+d}` -/

/-- The `d + 1` forward null vectors `n_0 .. n_d` inside `E_{9+d}` (Bourbaki simple-root
coordinates `0..8+d`): `θ` on the `E8` indices `0..7`, `1` on node `8` and on `9..8+j`,
and `0` beyond. -/
def nLink (d : ℕ) (j : Fin (d + 1)) (i : Fin (9 + d)) : ℤ :=
  if h : i.val < 8 then θ ⟨i.val, h⟩
  else if i.val ≤ 8 + j.val then 1
  else 0

/-- The `(d + 1) × (d + 1)` Gram matrix of `nLink d` under `cartanE (9 + d)`. -/
def linkGramD (d : ℕ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ :=
  Matrix.of fun j l => pairE (9 + d) (nLink d j) (nLink d l)

/-- The time vector `w_d = ∑ j, nLink d j` in `E_{9+d}`. -/
def timeVec (d : ℕ) : Fin (9 + d) → ℤ :=
  ∑ j : Fin (d + 1), nLink d j

/-- The `k`-th simple root of `E8` (`k : Fin 8`) embedded as a simple root of `E_{9+d}`. -/
def e8Root (d : ℕ) (k : Fin 8) : Fin (9 + d) → ℤ :=
  eVec (9 + d) ⟨k.val, by have := k.isLt; omega⟩

/-! ## §2 Orthogonality to the 8 `E8` simple roots -/

private theorem E8lit_mulVec_theta :
    ∀ k : Fin 8, (E8lit *ᵥ θ) k + (if k.val = 7 then -1 else 0) = 0 := by
  decide +kernel

private theorem nLink_mulVec_lt8 (d : ℕ) (l : Fin (d + 1)) (i : Fin (9 + d))
    (hi : i.val < 8) :
    (cartanE (9 + d) *ᵥ nLink d l) i = 0 := by
  unfold Matrix.mulVec dotProduct
  rw [Fin.sum_univ_add (a := 9) (b := d)]
  have htail :
      ∑ m : Fin d, cartanE (9 + d) i (Fin.natAdd 9 m) * nLink d l (Fin.natAdd 9 m) = 0 := by
    refine Finset.sum_eq_zero fun m _ => ?_
    have hm : (Fin.natAdd 9 m).val = 9 + m.val := by simp
    have hcart : cartanE (9 + d) i (Fin.natAdd 9 m) = 0 := by
      unfold cartanE
      rw [Matrix.of_apply]
      have h1 : ¬ (i.val < 8 ∧ (Fin.natAdd 9 m).val < 8) := by omega
      have h2 : i ≠ Fin.natAdd 9 m := by
        intro heq
        have := congrArg Fin.val heq
        omega
      have h3 : ¬ ((7 ≤ i.val ∧ i.val + 1 = (Fin.natAdd 9 m).val) ∨
          (7 ≤ (Fin.natAdd 9 m).val ∧ (Fin.natAdd 9 m).val + 1 = i.val)) := by
        rintro (⟨_, _⟩ | ⟨_, _⟩) <;> omega
      rw [dite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
    rw [hcart, zero_mul]
  rw [htail, add_zero, Fin.sum_univ_castSucc (n := 8)]
  have h8 : ∑ k : Fin 8,
      cartanE (9 + d) i (Fin.castAdd d (Fin.castSucc k)) *
        nLink d l (Fin.castAdd d (Fin.castSucc k)) =
      (E8lit *ᵥ θ) ⟨i.val, hi⟩ := by
    unfold Matrix.mulVec dotProduct
    refine Finset.sum_congr rfl fun k _ => ?_
    have hkval : (Fin.castAdd d (Fin.castSucc k)).val = k.val := by simp
    have hklt : (Fin.castAdd d (Fin.castSucc k)).val < 8 := by
      rw [hkval]; exact k.isLt
    have hkeq : (⟨(Fin.castAdd d (Fin.castSucc k)).val, hklt⟩ : Fin 8) = k :=
      Fin.ext hkval
    have hcart : cartanE (9 + d) i (Fin.castAdd d (Fin.castSucc k)) =
        E8lit ⟨i.val, hi⟩ k := by
      unfold cartanE
      rw [Matrix.of_apply, dite_eq_left ⟨hi, hklt⟩, hkeq]
    have hn : nLink d l (Fin.castAdd d (Fin.castSucc k)) = θ k := by
      unfold nLink
      rw [dite_eq_left hklt, hkeq]
    rw [hcart, hn]
  have hlast : cartanE (9 + d) i (Fin.castAdd d (Fin.last 8)) *
      nLink d l (Fin.castAdd d (Fin.last 8)) =
      if i.val = 7 then -1 else 0 := by
    have hval : (Fin.castAdd d (Fin.last 8)).val = 8 := by simp
    have hcart : cartanE (9 + d) i (Fin.castAdd d (Fin.last 8)) =
        if i.val = 7 then -1 else 0 := by
      unfold cartanE
      rw [Matrix.of_apply]
      have h1 : ¬ (i.val < 8 ∧ (Fin.castAdd d (Fin.last 8)).val < 8) := by omega
      have h2 : i ≠ Fin.castAdd d (Fin.last 8) := by
        intro heq
        have := congrArg Fin.val heq
        omega
      rw [dite_eq_right h1, ite_eq_right h2]
      by_cases hi7 : i.val = 7
      · have h3 : (7 ≤ i.val ∧ i.val + 1 = (Fin.castAdd d (Fin.last 8)).val) ∨
            (7 ≤ (Fin.castAdd d (Fin.last 8)).val ∧
              (Fin.castAdd d (Fin.last 8)).val + 1 = i.val) :=
          Or.inl ⟨by omega, by omega⟩
        rw [ite_eq_left h3, ite_eq_left hi7]
      · have h3 : ¬ ((7 ≤ i.val ∧ i.val + 1 = (Fin.castAdd d (Fin.last 8)).val) ∨
            (7 ≤ (Fin.castAdd d (Fin.last 8)).val ∧
              (Fin.castAdd d (Fin.last 8)).val + 1 = i.val)) := by
          rintro (⟨_, _⟩ | ⟨_, _⟩) <;> omega
        rw [ite_eq_right h3, ite_eq_right hi7]
    have hn : nLink d l (Fin.castAdd d (Fin.last 8)) = 1 := by
      unfold nLink
      have hnot8 : ¬ (Fin.castAdd d (Fin.last 8)).val < 8 := by omega
      have hle8 : (Fin.castAdd d (Fin.last 8)).val ≤ 8 + l.val := by omega
      rw [dite_eq_right hnot8, ite_eq_left hle8]
    rw [hcart, hn, mul_one]
  rw [h8, hlast]
  exact E8lit_mulVec_theta ⟨i.val, hi⟩

/-- Every forward link `nLink d j` is orthogonal to the first 8 simple roots of
`cartanE (9 + d)` (vector-product form). -/
theorem nLink_mulVec_E8 (d : ℕ) (j : Fin (d + 1)) (k : Fin 8) :
    (cartanE (9 + d) *ᵥ nLink d j) ⟨k.val, by have := k.isLt; omega⟩ = 0 :=
  nLink_mulVec_lt8 d j ⟨k.val, by have := k.isLt; omega⟩ k.isLt

/-- Every forward link `nLink d j` is orthogonal to all 8 `E8` simple roots `e8Root d k`. -/
theorem nLink_orth_E8 (d : ℕ) (j : Fin (d + 1)) (k : Fin 8) :
    pairE (9 + d) (nLink d j) (e8Root d k) = 0 := by
  unfold e8Root
  rw [Physics.Particles.E10126AndE11E12GravityLine.pairE_eVec_right]
  exact nLink_mulVec_E8 d j k

/-! ## §3 Action of `cartanE (9 + d)` on `nLink d` and Gram matrix `1 - J` -/

private lemma sum_fin_ite_val {n : ℕ} (k : ℕ) (hk : k < n) (g : Fin n → ℤ) :
    (∑ m : Fin n, if m.val = k then g m else 0) = g ⟨k, hk⟩ := by
  have h : (fun m : Fin n => if m.val = k then g m else 0) =
      fun m : Fin n => if m = ⟨k, hk⟩ then g m else 0 := by
    funext m
    by_cases hm : m.val = k
    · have hm' : m = ⟨k, hk⟩ := Fin.ext hm
      simp [hm']
    · have hm' : m ≠ ⟨k, hk⟩ := fun heq => hm (congrArg Fin.val heq)
      simp [hm, hm']
  rw [h, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]

private lemma sum_fin_ite_val_of_ge {n : ℕ} (k : ℕ) (hk : n ≤ k) (g : Fin n → ℤ) :
    (∑ m : Fin n, if m.val = k then g m else 0) = 0 := by
  refine Finset.sum_eq_zero fun m _ => ?_
  have := m.isLt
  have hne : m.val ≠ k := by omega
  simp [hne]

/-- Exact action of `cartanE (9 + d)` on `nLink d l` across all coordinates `0..8+d`. -/
theorem cartanE_mulVec_nLink (d : ℕ) (l : Fin (d + 1)) (i : Fin (9 + d)) :
    (cartanE (9 + d) *ᵥ nLink d l) i =
      (if l.val ≠ 0 ∧ i.val = 8 then -1 else 0) +
      (if l.val ≠ 0 ∧ i.val = 8 + l.val then 1 else 0) +
      (if i.val = 8 + l.val + 1 then -1 else 0) := by
  by_cases hi : i.val < 8
  · rw [nLink_mulVec_lt8 d l i hi]
    have h1 : ¬ (l.val ≠ 0 ∧ i.val = 8) := by omega
    have h2 : ¬ (l.val ≠ 0 ∧ i.val = 8 + l.val) := by omega
    have h3 : i.val ≠ 8 + l.val + 1 := by omega
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
    rfl
  · have hrow (m : Fin (9 + d)) :
        cartanE (9 + d) i m * nLink d l m =
          (if m.val = i.val then 2 * nLink d l m else 0) +
          (if m.val = i.val - 1 then -nLink d l m else 0) +
          (if m.val = i.val + 1 then -nLink d l m else 0) := by
      have hc : cartanE (9 + d) i m =
          if m.val = i.val then 2
          else if m.val = i.val - 1 ∨ m.val = i.val + 1 then -1
          else 0 := by
        unfold cartanE
        rw [Matrix.of_apply]
        have hnot8 : ¬ (i.val < 8 ∧ m.val < 8) := by omega
        rw [dite_eq_right hnot8]
        by_cases hmi : m.val = i.val
        · have hm_eq : i = m := Fin.ext hmi.symm
          rw [ite_eq_left hm_eq, ite_eq_left hmi]
        · have hm_ne : i ≠ m := fun heq => hmi (congrArg Fin.val heq).symm
          rw [ite_eq_right hm_ne, ite_eq_right hmi]
          by_cases hadj : m.val = i.val - 1 ∨ m.val = i.val + 1
          · have hcond : (7 ≤ i.val ∧ i.val + 1 = m.val) ∨
                (7 ≤ m.val ∧ m.val + 1 = i.val) := by
              rcases hadj with h | h
              · exact Or.inr ⟨by omega, by omega⟩
              · exact Or.inl ⟨by omega, by omega⟩
            rw [ite_eq_left hcond, ite_eq_left hadj]
          · have hcond : ¬ ((7 ≤ i.val ∧ i.val + 1 = m.val) ∨
                (7 ≤ m.val ∧ m.val + 1 = i.val)) := by
              rintro (⟨_, _⟩ | ⟨_, _⟩) <;> apply hadj <;> omega
            rw [ite_eq_right hcond, ite_eq_right hadj]
      rw [hc]
      by_cases h1 : m.val = i.val
      · have h2 : m.val ≠ i.val - 1 := by omega
        have h3 : m.val ≠ i.val + 1 := by omega
        have h23 : ¬ (m.val = i.val - 1 ∨ m.val = i.val + 1) := by
          rintro (h | h) <;> omega
        rw [ite_eq_left h1, ite_eq_left h1, ite_eq_right h2, ite_eq_right h3, add_zero, add_zero]
      · by_cases h2 : m.val = i.val - 1
        · have h3 : m.val ≠ i.val + 1 := by omega
          have h23 : m.val = i.val - 1 ∨ m.val = i.val + 1 := Or.inl h2
          rw [ite_eq_right h1, ite_eq_left h23, ite_eq_right h1, ite_eq_left h2,
            ite_eq_right h3]
          ring
        · by_cases h3 : m.val = i.val + 1
          · have h23 : m.val = i.val - 1 ∨ m.val = i.val + 1 := Or.inr h3
            rw [ite_eq_right h1, ite_eq_left h23, ite_eq_right h1, ite_eq_right h2,
              ite_eq_left h3]
            ring
          · have h23 : ¬ (m.val = i.val - 1 ∨ m.val = i.val + 1) := by
              rintro (h | h) <;> omega
            rw [ite_eq_right h1, ite_eq_right h23, ite_eq_right h1, ite_eq_right h2,
              ite_eq_right h3]
            ring
    unfold Matrix.mulVec dotProduct
    simp_rw [hrow, Finset.sum_add_distrib]
    have hi_lt := i.isLt
    rw [sum_fin_ite_val i.val hi_lt (fun m => 2 * nLink d l m)]
    rw [sum_fin_ite_val (i.val - 1) (by omega) (fun m => -nLink d l m)]
    have hiet : (⟨i.val, hi_lt⟩ : Fin (9 + d)) = i := Fin.eta i hi_lt
    rw [hiet]
    by_cases hnext : i.val + 1 < 9 + d
    · rw [sum_fin_ite_val (i.val + 1) hnext (fun m => -nLink d l m)]
      by_cases hi8 : i.val = 8
      · have hprev7 : (⟨i.val - 1, by omega⟩ : Fin (9 + d)).val = 7 := by simp [hi8]
        have h7lt : (⟨i.val - 1, by omega⟩ : Fin (9 + d)).val < 8 := by omega
        have h7eq : (⟨(⟨i.val - 1, by omega⟩ : Fin (9 + d)).val, h7lt⟩ : Fin 8) =
            ⟨7, by decide⟩ := Fin.ext hprev7
        have hth7 : θ ⟨7, by decide⟩ = 2 := rfl
        have hnprev : nLink d l ⟨i.val - 1, by omega⟩ = 2 := by
          unfold nLink
          rw [dite_eq_left h7lt, h7eq, hth7]
        have hni : nLink d l i = 1 := by
          unfold nLink
          have hle8 : i.val ≤ 8 + l.val := by omega
          rw [dite_eq_right hi, ite_eq_left hle8]
        have hnext_nlt : ¬ (⟨i.val + 1, hnext⟩ : Fin (9 + d)).val < 8 := by simp; omega
        have hnnext : nLink d l ⟨i.val + 1, hnext⟩ =
            if 9 ≤ 8 + l.val then 1 else 0 := by
          unfold nLink
          rw [dite_eq_right hnext_nlt]
          simp [hi8]
        rw [hnprev, hni, hnnext]
        split_ifs <;> omega
      · have hprev_nlt : ¬ (⟨i.val - 1, by omega⟩ : Fin (9 + d)).val < 8 := by simp; omega
        have hnprev : nLink d l ⟨i.val - 1, by omega⟩ =
            if i.val - 1 ≤ 8 + l.val then 1 else 0 := by
          unfold nLink
          rw [dite_eq_right hprev_nlt]
        have hni : nLink d l i = if i.val ≤ 8 + l.val then 1 else 0 := by
          unfold nLink
          rw [dite_eq_right hi]
        have hnext_nlt : ¬ (⟨i.val + 1, hnext⟩ : Fin (9 + d)).val < 8 := by simp; omega
        have hnnext : nLink d l ⟨i.val + 1, hnext⟩ =
            if i.val + 1 ≤ 8 + l.val then 1 else 0 := by
          unfold nLink
          rw [dite_eq_right hnext_nlt]
        rw [hnprev, hni, hnnext]
        split_ifs <;> omega
    · rw [sum_fin_ite_val_of_ge (i.val + 1) (by omega) (fun m => -nLink d l m)]
      have hl_lt := l.isLt
      by_cases hi8 : i.val = 8
      · have hprev7 : (⟨i.val - 1, by omega⟩ : Fin (9 + d)).val = 7 := by simp [hi8]
        have h7lt : (⟨i.val - 1, by omega⟩ : Fin (9 + d)).val < 8 := by omega
        have h7eq : (⟨(⟨i.val - 1, by omega⟩ : Fin (9 + d)).val, h7lt⟩ : Fin 8) =
            ⟨7, by decide⟩ := Fin.ext hprev7
        have hth7 : θ ⟨7, by decide⟩ = 2 := rfl
        have hnprev : nLink d l ⟨i.val - 1, by omega⟩ = 2 := by
          unfold nLink
          rw [dite_eq_left h7lt, h7eq, hth7]
        have hni : nLink d l i = 1 := by
          unfold nLink
          have hle8 : i.val ≤ 8 + l.val := by omega
          rw [dite_eq_right hi, ite_eq_left hle8]
        rw [hnprev, hni]
        split_ifs <;> omega
      · have hprev_nlt : ¬ (⟨i.val - 1, by omega⟩ : Fin (9 + d)).val < 8 := by simp; omega
        have hnprev : nLink d l ⟨i.val - 1, by omega⟩ =
            if i.val - 1 ≤ 8 + l.val then 1 else 0 := by
          unfold nLink
          rw [dite_eq_right hprev_nlt]
        have hni : nLink d l i = if i.val ≤ 8 + l.val then 1 else 0 := by
          unfold nLink
          rw [dite_eq_right hi]
        rw [hnprev, hni]
        split_ifs <;> omega

/-- Exact Gram entries of the `d + 1` forward null links in `cartanE (9 + d)`:
`0` on the diagonal, `-1` off it. -/
theorem nLink_pair (d : ℕ) (j l : Fin (d + 1)) :
    pairE (9 + d) (nLink d j) (nLink d l) = if j = l then 0 else -1 := by
  unfold pairE dotProduct
  simp_rw [cartanE_mulVec_nLink]
  have hterm (m : Fin (9 + d)) :
      nLink d j m *
        ((if l.val ≠ 0 ∧ m.val = 8 then (-1 : ℤ) else 0) +
         (if l.val ≠ 0 ∧ m.val = 8 + l.val then 1 else 0) +
         (if m.val = 8 + l.val + 1 then -1 else 0)) =
        (if m.val = 8 then (if l.val ≠ 0 then -nLink d j m else 0) else 0) +
        (if m.val = 8 + l.val then (if l.val ≠ 0 then nLink d j m else 0) else 0) +
        (if m.val = 8 + l.val + 1 then -nLink d j m else 0) := by
    have hA : nLink d j m * (if l.val ≠ 0 ∧ m.val = 8 then (-1 : ℤ) else 0) =
        if m.val = 8 then (if l.val ≠ 0 then -nLink d j m else 0) else 0 := by
      by_cases hm : m.val = 8 <;> by_cases hl : l.val ≠ 0 <;> simp [hm, hl]
    have hB : nLink d j m * (if l.val ≠ 0 ∧ m.val = 8 + l.val then (1 : ℤ) else 0) =
        if m.val = 8 + l.val then (if l.val ≠ 0 then nLink d j m else 0) else 0 := by
      by_cases hm : m.val = 8 + l.val <;> by_cases hl : l.val ≠ 0 <;> simp [hm, hl]
    have hC : nLink d j m * (if m.val = 8 + l.val + 1 then (-1 : ℤ) else 0) =
        if m.val = 8 + l.val + 1 then -nLink d j m else 0 := by
      by_cases hm : m.val = 8 + l.val + 1 <;> simp [hm]
    rw [mul_add, mul_add, hA, hB, hC]
  simp_rw [hterm, Finset.sum_add_distrib]
  have hl_lt := l.isLt
  have hj_lt := j.isLt
  rw [sum_fin_ite_val 8 (by omega) (fun m => if l.val ≠ 0 then -nLink d j m else 0)]
  rw [sum_fin_ite_val (8 + l.val) (by omega) (fun m => if l.val ≠ 0 then nLink d j m else 0)]
  have hn8 : nLink d j ⟨8, by omega⟩ = 1 := by
    unfold nLink
    have h1 : ¬ (⟨8, by omega⟩ : Fin (9 + d)).val < 8 := by dsimp; omega
    have h2 : (⟨8, by omega⟩ : Fin (9 + d)).val ≤ 8 + j.val := by dsimp; omega
    rw [dite_eq_right h1, ite_eq_left h2]
  have hnl : nLink d j ⟨8 + l.val, by omega⟩ = if l.val ≤ j.val then 1 else 0 := by
    unfold nLink
    have h1 : ¬ (⟨8 + l.val, by omega⟩ : Fin (9 + d)).val < 8 := by dsimp; omega
    rw [dite_eq_right h1]
    simp
  rw [hn8, hnl]
  by_cases h3 : 8 + l.val + 1 < 9 + d
  · rw [sum_fin_ite_val (8 + l.val + 1) h3 (fun m => -nLink d j m)]
    have hnl1 : nLink d j ⟨8 + l.val + 1, h3⟩ = if l.val + 1 ≤ j.val then 1 else 0 := by
      unfold nLink
      have h1 : ¬ (⟨8 + l.val + 1, h3⟩ : Fin (9 + d)).val < 8 := by dsimp; omega
      rw [dite_eq_right h1]
      have hle : (⟨8 + l.val + 1, h3⟩ : Fin (9 + d)).val ≤ 8 + j.val ↔ l.val + 1 ≤ j.val := by
        dsimp; omega
      by_cases hc : l.val + 1 ≤ j.val
      · rw [ite_eq_left (hle.mpr hc), ite_eq_left hc]
      · rw [ite_eq_right (mt hle.mp hc), ite_eq_right hc]
    rw [hnl1]
    by_cases hjl : j = l
    · have hjv : j.val = l.val := congrArg Fin.val hjl
      rw [ite_eq_left hjl]
      split_ifs <;> omega
    · have hjv : j.val ≠ l.val := fun heq => hjl (Fin.ext heq)
      rw [ite_eq_right hjl]
      split_ifs <;> omega
  · rw [sum_fin_ite_val_of_ge (8 + l.val + 1) (by omega) (fun m => -nLink d j m)]
    by_cases hjl : j = l
    · have hjv : j.val = l.val := congrArg Fin.val hjl
      rw [ite_eq_left hjl]
      split_ifs <;> omega
    · have hjv : j.val ≠ l.val := fun heq => hjl (Fin.ext heq)
      rw [ite_eq_right hjl]
      split_ifs <;> omega

/-- Each `nLink d j` is null under `cartanE (9 + d)`. -/
theorem nLink_null (d : ℕ) (j : Fin (d + 1)) :
    (nLink d j) ⬝ᵥ (cartanE (9 + d) *ᵥ nLink d j) = 0 := by
  change pairE (9 + d) (nLink d j) (nLink d j) = 0
  rw [nLink_pair, ite_eq_left rfl]

/-- Distinct forward links `nLink d j`, `nLink d l` (`j ≠ l`) pair to `-1`. -/
theorem nLink_pair_ne (d : ℕ) {j l : Fin (d + 1)} (h : j ≠ l) :
    (nLink d j) ⬝ᵥ (cartanE (9 + d) *ᵥ nLink d l) = -1 := by
  change pairE (9 + d) (nLink d j) (nLink d l) = -1
  rw [nLink_pair, ite_eq_right h]

/-- The `(d + 1) × (d + 1)` Gram matrix of `nLink d` equals `NullLinksAllStoreys.N ℤ = 1 - J`. -/
theorem linkGramD_eq (d : ℕ) :
    linkGramD d = (N ℤ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ) := by
  ext j l
  simp only [linkGramD, Matrix.of_apply, N, Physics.SpaceTime.NullLinksAllStoreys.J,
    Matrix.sub_apply, Matrix.one_apply, nLink_pair]
  by_cases h : j = l <;> simp [h]

/-- Explicit matrix form: `linkGramD d = 1 - J`. -/
theorem linkGramD_eq_one_sub_J (d : ℕ) :
    linkGramD d = 1 - Matrix.of (fun _ _ => (1 : ℤ)) :=
  linkGramD_eq d

/-- Determinant of `linkGramD d` is `-d`. -/
theorem det_linkGramD (d : ℕ) : (linkGramD d).det = -(d : ℤ) := by
  rw [linkGramD_eq, det_N]
  simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_one]
  ring

/-! ## §4 Time vector, interval formula, and `A_d` simple-root differences -/

private lemma pairE_sum_left {n : ℕ} {ι : Type*} (S : Finset ι) (f : ι → Fin n → ℤ)
    (y : Fin n → ℤ) :
    pairE n (∑ i ∈ S, f i) y = ∑ i ∈ S, pairE n (f i) y := by
  simp only [pairE, sum_dotProduct]

private lemma pairE_sum_right {n : ℕ} {ι : Type*} (S : Finset ι) (x : Fin n → ℤ)
    (f : ι → Fin n → ℤ) :
    pairE n x (∑ i ∈ S, f i) = ∑ i ∈ S, pairE n x (f i) := by
  simp only [pairE, Matrix.mulVec_sum, dotProduct_sum]

private lemma pairE_smul_left {n : ℕ} (c : ℤ) (x y : Fin n → ℤ) :
    pairE n (c • x) y = c * pairE n x y := by
  simp only [pairE, smul_dotProduct, smul_eq_mul]

private lemma pairE_smul_right {n : ℕ} (c : ℤ) (x y : Fin n → ℤ) :
    pairE n x (c • y) = c * pairE n x y := by
  simp only [pairE, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]

/-- Any integer linear combinations of `nLink d` pair via `N ℤ = 1 - J`. -/
theorem pairE_linComb (d : ℕ) (a b : Fin (d + 1) → ℤ) :
    pairE (9 + d) (∑ j, a j • nLink d j) (∑ l, b l • nLink d l) =
      a ⬝ᵥ ((N ℤ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ) *ᵥ b) := by
  rw [pairE_sum_left]
  simp_rw [pairE_sum_right, pairE_smul_left, pairE_smul_right, nLink_pair]
  simp only [dotProduct, Matrix.mulVec, N, Physics.SpaceTime.NullLinksAllStoreys.J,
    Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  by_cases hjl : j = l
  · simp [hjl]
  · simp [hjl]

/-- Interval formula for `x = ∑ j, a j • nLink d j`. -/
theorem interval_formula_d (d : ℕ) (a : Fin (d + 1) → ℤ) :
    nrmE (9 + d) (∑ j, a j • nLink d j) = ∑ j, a j ^ 2 - (∑ j, a j) ^ 2 := by
  unfold nrmE
  rw [pairE_linComb, interval_formula]

/-- Pairwise interval formula for `x = ∑ j, a j • nLink d j`. -/
theorem interval_formula_two_d (d : ℕ) (a : Fin (d + 1) → ℤ) :
    nrmE (9 + d) (∑ j, a j • nLink d j) =
      -2 * ∑ i, ∑ j ∈ Finset.Ioi i, a i * a j := by
  unfold nrmE
  rw [pairE_linComb, interval_formula_two]

/-- The time vector `timeVec d` is orthogonal to all 8 `E8` simple roots. -/
theorem timeVec_orth_E8 (d : ℕ) (k : Fin 8) :
    (cartanE (9 + d) *ᵥ timeVec d) ⟨k.val, by have := k.isLt; omega⟩ = 0 := by
  unfold timeVec
  rw [Matrix.mulVec_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  exact nLink_mulVec_E8 d j k

/-- The time vector `timeVec d = ∑ j, nLink d j` has squared norm `-d(d + 1)`. -/
theorem timeVec_square (d : ℕ) :
    pairE (9 + d) (timeVec d) (timeVec d) = -((d : ℤ) * ((d : ℤ) + 1)) := by
  have h1 : timeVec d = ∑ j : Fin (d + 1), (1 : ℤ) • nLink d j := by
    simp [timeVec]
  rw [h1, pairE_linComb]
  have h2 : (fun _ : Fin (d + 1) => (1 : ℤ)) =
      (Physics.SpaceTime.NullLinksAllStoreys.w ℤ : Fin (d + 1) → ℤ) := rfl
  rw [h2, time_self]
  simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_one]
  ring

/-- Consecutive differences of the `d + 1` forward links are the `A_d` simple roots
`c_{10}..c_{9+d}` (indices `9..8+d` in Bourbaki 0-based numbering). -/
theorem nLink_diff_eq_simple_root (d : ℕ) (a : Fin d) :
    nLink d ⟨a.val + 1, Nat.succ_lt_succ a.isLt⟩ - nLink d ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ =
      eVec (9 + d) ⟨9 + a.val, by have := a.isLt; omega⟩ := by
  have ha := a.isLt
  funext i
  simp only [Pi.sub_apply, nLink, eVec, Pi.single_apply]
  have hidx : (⟨9 + a.val, by omega⟩ : Fin (9 + d)).val = 9 + a.val := rfl
  by_cases hi8 : i.val < 8
  · have hne : i ≠ ⟨9 + a.val, by omega⟩ := by
      intro heq
      have hval : i.val = (⟨9 + a.val, by omega⟩ : Fin (9 + d)).val := congrArg Fin.val heq
      rw [hidx] at hval
      omega
    simp only [dite_eq_left hi8, ite_eq_right hne, sub_self]
  · simp only [dite_eq_right hi8]
    by_cases hieq : i = ⟨9 + a.val, by omega⟩
    · have hiv : i.val = 9 + a.val := by rw [hieq]
      rw [ite_eq_left hieq, ite_eq_left (by omega : i.val ≤ 8 + (a.val + 1)),
        ite_eq_right (by omega : ¬ i.val ≤ 8 + a.val)]
      norm_num
    · have hiv : i.val ≠ 9 + a.val := fun heq => hieq (Fin.ext heq)
      rw [ite_eq_right hieq]
      by_cases hle : i.val ≤ 8 + a.val
      · rw [ite_eq_left (by omega : i.val ≤ 8 + (a.val + 1)), ite_eq_left hle]
        norm_num
      · rw [ite_eq_right (by omega : ¬ i.val ≤ 8 + (a.val + 1)), ite_eq_right hle]
        norm_num

/-! ## §5 Bundled statement for `d = 1..8` (`E_{10}..E_{17}`, `HL-17.2`) -/

/-- **Headline `HL-17.2` (`CRY-532`)**: for every `d ∈ {1..8}`, `cartanE (9 + d)` holds `d + 1`
explicit forward null vectors `nLink d` orthogonal to the first 8 `E8` simple roots with Gram
matrix `1 - J`, determinant `-d`, and time vector `timeVec d` of square `-d(d + 1)`. -/
theorem hl_17_2_all_storeys :
    ∀ d : ℕ, 1 ≤ d → d ≤ 8 →
      (∀ (j : Fin (d + 1)) (k : Fin 8),
        (cartanE (9 + d) *ᵥ nLink d j) ⟨k.val, by have := k.isLt; omega⟩ = 0) ∧
      (∀ j : Fin (d + 1),
        (nLink d j) ⬝ᵥ (cartanE (9 + d) *ᵥ nLink d j) = 0) ∧
      (∀ j l : Fin (d + 1), j ≠ l →
        (nLink d j) ⬝ᵥ (cartanE (9 + d) *ᵥ nLink d l) = -1) ∧
      linkGramD d = 1 - Matrix.of (fun _ _ => (1 : ℤ)) ∧
      (linkGramD d).det = -(d : ℤ) ∧
      pairE (9 + d) (timeVec d) (timeVec d) = -((d : ℤ) * ((d : ℤ) + 1)) := by
  intro d _ _
  refine ⟨fun j k => nLink_mulVec_E8 d j k, fun j => nLink_null d j,
    fun j l h => nLink_pair_ne d h, linkGramD_eq_one_sub_J d,
    det_linkGramD d, timeVec_square d⟩

/-! ## §6 Exact check against `FourNullLinks` at `d = 3` (`E_{12}`) -/

/-- Index map from Bourbaki `E_{12}` (`0..7` = E8, `8..11` = nodes 9..12) to
`FourNullLinks` (`0..10` = chain, `11` = branch hung on `2`). -/
def bourbakiToFNLIdx : Fin 12 → Fin 12 := ![0, 11, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]

/-- Inverse index map from `FourNullLinks` to Bourbaki `E_{12}`. -/
def fnlToBourbakiIdx : Fin 12 → Fin 12 := ![0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 1]

/-- Coordinate equivalence between Bourbaki `E_{12}` (`cartanE 12`) and `FourNullLinks.G`. -/
def bourbakiToFNL : Fin 12 ≃ Fin 12 where
  toFun := bourbakiToFNLIdx
  invFun := fnlToBourbakiIdx
  left_inv := by decide
  right_inv := by decide

/-- Permutation of `Fin 8` matching Bourbaki `E8` indices `0..7` with `FourNullLinks.E8idx`. -/
def e8Perm : Fin 8 → Fin 8 := ![0, 7, 1, 2, 3, 4, 5, 6]

/-- `cartanE 12` equals `FourNullLinks.G` reindexed by `bourbakiToFNL`. -/
theorem cartanE12_eq_reindexed_G :
    cartanE 12 = G.submatrix bourbakiToFNL bourbakiToFNL := by
  decide +kernel

/-- At `d = 3`, `nLink 3 j` equals `FourNullLinks.n j` under `bourbakiToFNL`. -/
theorem nLink3_eq_reindexed_FNL :
    ∀ (j : Fin 4) (i : Fin 12), nLink 3 j i = n j (bourbakiToFNL i) := by
  decide +kernel

/-- At `d = 3`, `timeVec 3` equals `FourNullLinks.w` under `bourbakiToFNL`. -/
theorem timeVec3_eq_reindexed_FNL :
    ∀ i : Fin 12, timeVec 3 i = w (bourbakiToFNL i) := by
  decide +kernel

/-- At `d = 3`, `linkGramD 3` equals `FourNullLinks.linkGram`. -/
theorem linkGramD3_eq_FNL : linkGramD 3 = linkGram := by
  rw [linkGramD_eq_one_sub_J, linkGram_eq]

/-- `bourbakiToFNL` restricts on `0..7` to a permutation of `FourNullLinks.E8idx`. -/
theorem e8Root3_reindexed_FNL :
    ∀ k : Fin 8, bourbakiToFNL ⟨k.val, by have := k.isLt; omega⟩ = E8idx (e8Perm k) := by
  decide

/-- The bilinear pairing `pairE 12` equals `FourNullLinks.pair` under `bourbakiToFNL`. -/
theorem pairE12_eq_FNL (u v : Fin 12 → ℤ) :
    pairE 12 u v = pair (u ∘ bourbakiToFNL.symm) (v ∘ bourbakiToFNL.symm) := by
  unfold pairE pair
  rw [cartanE12_eq_reindexed_G]
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Function.comp_apply]
  rw [← Equiv.sum_comp bourbakiToFNL.symm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Equiv.apply_symm_apply]
  congr 1
  rw [← Equiv.sum_comp bourbakiToFNL.symm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp

end Physics.SpaceTime.SpaceTimeNullLinks
