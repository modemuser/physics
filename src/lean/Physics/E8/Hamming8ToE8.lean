/-
Clean-crystal Lean 4 Milestone 15 (`CRY-394`, Trials #8, #10, #11):
Open Debt #1 (`One -> E_8`) Forcing Audit, Exact `H_8 -> E_8` Construction-A Bridge,
Universal ADE Unimodularity & Cycle Obstruction, `E_{10}` `(3+1)D` `E_6^perp` Complement
& `PF16`-Graded `3+5` `Cl(8)` Witness, and Universal Chiral Half-Line Sign Gauge.

HONEST SCOPE & OPEN DEBT #1:
- The step from the One (`1`, `0`, whole ticks) to `E_8` is NOT solid without extra
  structural principles; it remains the biggest open debt of the project (`CRY-389`).
- This file proves cleanly what IS forced once those minimal principles are stated:
  1. Universal Cycle Obstruction (`cycle_not_posdef`, all `N >= 3`): any symmetric
     simply-laced Cartan matrix with a cycle (`deg_S >= 2`) fails positive-definiteness.
  2. Universal ADE Unimodularity (`E8_unique_unimodular_ADE`, all `N >= 1`): across all
     `A_n (n >= 1)`, `D_{m+4} (m >= 0)`, `E_6`, `E_7`, `E_8`, ONLY `E_8` has `det = 1`.
  3. Pure `{0, 1}` Binary Coding Bridge (`no_typeII_code_below_8`,
     `H8_is_typeII_and_unique_up_to_perm`): ZERO doubly-even self-dual binary linear codes
     exist for `1 <= n <= 7`, and at `n = 8` EVERY such code is permutation-equivalent to
     the unique `[8, 4, 4]` extended Hamming code `H_8` (`16` words: `1 + 14 + 1`).
  4. Exact Construction-A Bridge (`L_H8_is_E8_Cartan_and_240_roots`): `L(H_8)` is even and
     integral, contains `8` explicit simple roots matching `cartanCN 8` (`E_8`) identically,
     and has exactly `240 = 16 + 224` minimal norm-2 roots.
  5. `E_{10}` `(3+1)D` Complement & `PF16`-Graded `3+5` `Cl(8)` (`E10_E6perp_lorentzian_3plus1`,
     `PF16_eq_hatT6_hatT8_and_3plus5_Cl8`): `E_6^perp` inside `cartanCN 10` contains
     `A_3 = {8, 9, 10}` with exact `det = -3` and Lorentzian `[3, 1, 0]` congruence; in `16D`
     `Weil16`, `hatT 6 * hatT 8 = PF16` and an explicit `3+5` `Cl(8)` monomial basis is graded
     by `PF16` (anticommuting on `3` spatial, commuting on `5` internal).
  6. Universal Chiral Half-Line Sign Gauge (`sole_mixer_halfline_sign_gauge`,
     `chiral_halfline_sign_gauge_E9`, `chiral_halfline_sign_gauge_E10`, Hostile Read W):
     proves algebraically why inserting the sole mixer `T_m` (`m in G`) before `S_chiral` is
     exact half-line sign gauge `T_m * (U_G * U_F) = (-P) * (U_G * U_F) * P` in `16D E_9` and
     `32D E_{10}` (`Z_{32}` and `P_{F32}`).
- Clean crystal ONLY: imports ONLY `Storeys/RecurrenceAndLadder`, `Storeys/Weil16`,
  `Storeys/Spinor32AndEuler`, `Storeys/ChiralCliffordAndKasner`, and `Mathlib`.
  Zero `Bridge/` or old-map imports. Zero empirical comparisons.
  Physics labels (`Lorentzian`, `spatial`, `internal`, `chirality`, `gauge`) are
  `shape, not a result`.
-/

import Physics.Stack.RecurrenceAndLadder
import Physics.Stack.Weil16
import Physics.Billiard.Spinor32AndEuler
import Physics.Billiard.ChiralCliffordAndKasner
import Mathlib

/-!
# Trial #7 (Phase 2 algebraic core): Bare D_{10} is a rigid O(9,1) isometry (0 tidal focusing, D_{10}(e_f) = e_L) with DeWitt metric conjugacy, Lehmer eigenvector, null D=11 Kasner (sum p = sum p^2 = 1), and Loschmidt involution

**Records:** CRY-387, CRY-391, CRY-394
**Shows:**
- Proves the main results (cycle_not_posdef, ldMatDn_lower, ldMatDn_eq_val, cartanDn_eq_val, ld_row0, ld_row1, ld_row2, ld_rowGe3) on the module's objects.
**Does not show:**
- Root-system and diagram statements only; does not identify roots with physical particles or introduce spacetime coordinates.
**Rests on:** none (mathematics only)
-/

namespace Physics.E8.Hamming8ToE8

open Matrix BigOperators
open Physics.Billiard.PocketLadder
open Physics.Stack.RecurrenceAndLadder
open Physics.Stack.Weil16
open Physics.Billiard.Spinor32AndEuler
open Physics.Billiard.ChiralCliffordAndKasner

/-! ## §1 Universal Cycle Obstruction (`∀ N`, `CRY-389` Part 2) -/

/-- **Theorem 1 (Universal Cycle Obstruction, `CRY-389`):**
For ANY `N : ℕ`, any integer matrix `C : Matrix (Fin N) (Fin N) ℤ` with diagonal `2`,
and any subset `S : Finset (Fin N)` in which every vertex `i ∈ S` has off-diagonal row sum
`≤ -2` (for instance any cycle of length `≥ 3` in a simply-laced graph `C = 2I - A`),
the indicator vector `v` of `S` satisfies `v ⬝ᵥ (C *ᵥ v) ≤ 0`. Hence no cyclic simply-laced
graph can have a positive-definite Cartan matrix. -/
theorem cycle_not_posdef {N : ℕ} (C : Matrix (Fin N) (Fin N) ℤ)
    (hdiag : ∀ i, C i i = 2)
    (S : Finset (Fin N))
    (hdeg : ∀ i ∈ S, (∑ j ∈ S.erase i, C i j) ≤ -2) :
    let v : Fin N → ℤ := fun i => if i ∈ S then 1 else 0
    v ⬝ᵥ (C *ᵥ v) ≤ 0 := by
  intro v
  have hv_eval : v ⬝ᵥ (C *ᵥ v) = ∑ i ∈ S, ∑ j ∈ S, C i j := by
    simp only [dotProduct, mulVec, v, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter]
    have hfilt : Finset.univ.filter (fun i : Fin N => i ∈ S) = S := by
      ext x; simp
    rw [hfilt]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_filter, hfilt]
  rw [hv_eval]
  have hrow : ∀ i ∈ S, (∑ j ∈ S, C i j) ≤ 0 := by
    intro i hi
    rw [← Finset.add_sum_erase S (fun j => C i j) hi, hdiag i]
    have hd := hdeg i hi
    omega
  exact Finset.sum_nonpos hrow

/-! ## §2 Universal ADE Unimodularity (`∀ N ≥ 1`, `CRY-389` Part 2 / Route 2) -/

/-- Standard simply-laced Cartan matrix of type `D_{m+4}` (`m : ℕ`) with leaves `0, 1` attached
to fork node `2` and tail `2 - 3 - 4 - ... - (m + 3)`. -/
def cartanDn (m : ℕ) : Matrix (Fin (m + 4)) (Fin (m + 4)) ℤ :=
  Matrix.of fun i j =>
    if i = j then 2
    else if (i.val = 0 ∧ j.val = 2) ∨ (i.val = 2 ∧ j.val = 0) then -1
    else if (i.val = 1 ∧ j.val = 2) ∨ (i.val = 2 ∧ j.val = 1) then -1
    else if (2 ≤ i.val ∧ i.val + 1 = j.val) ∨ (2 ≤ j.val ∧ j.val + 1 = i.val) then -1
    else 0

private def ldMatDn (m : ℕ) : Matrix (Fin (m + 4)) (Fin (m + 4)) ℚ :=
  Matrix.of fun i j =>
    if i = j then 1
    else if i.val = 2 ∧ (j.val = 0 ∨ j.val = 1) then -1 / 2
    else if 2 ≤ j.val ∧ i.val = j.val + 1 then -1
    else 0

private def diagDn (m : ℕ) (k : Fin (m + 4)) : ℚ :=
  if k.val < 2 then 2 else 1

private lemma ldMatDn_lower (m : ℕ) : (ldMatDn m).BlockTriangular OrderDual.toDual := by
  intro i j hij
  have hlt : i.val < j.val := hij
  have hne : i ≠ j := fun h => by subst h; omega
  simp only [ldMatDn, Matrix.of_apply, hne, ↓reduceIte]
  split_ifs with h1 h2
  · omega
  · omega
  · rfl

private def ldValDn (a b : ℕ) : ℚ :=
  if a = b then 1
  else if a = 2 ∧ (b = 0 ∨ b = 1) then -1 / 2
  else if 2 ≤ b ∧ a = b + 1 then -1
  else 0

private def cartanValDn (a b : ℕ) : ℤ :=
  if a = b then 2
  else if (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) then -1
  else if (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) then -1
  else if (2 ≤ a ∧ a + 1 = b) ∨ (2 ≤ b ∧ b + 1 = a) then -1
  else 0

private lemma ldMatDn_eq_val (m : ℕ) (i j : Fin (m + 4)) :
    ldMatDn m i j = ldValDn i.val j.val := by
  simp only [ldMatDn, ldValDn, Matrix.of_apply, Fin.ext_iff]

private lemma cartanDn_eq_val (m : ℕ) (i j : Fin (m + 4)) :
    cartanDn m i j = cartanValDn i.val j.val := by
  simp only [cartanDn, cartanValDn, Matrix.of_apply, Fin.ext_iff]

private lemma ld_row0 (b : ℕ) : 2 * ldValDn b 0 = (cartanValDn 0 b : ℚ) := by
  rcases eq_or_ne b 0 with rfl | hb0
  · norm_num [ldValDn, cartanValDn]
  · rcases eq_or_ne b 2 with rfl | hb2
    · norm_num [ldValDn, cartanValDn]
    · have hld : ldValDn b 0 = 0 := by unfold ldValDn; split_ifs <;> first | rfl | omega
      have hc : cartanValDn 0 b = 0 := by
        unfold cartanValDn
        split_ifs with h1 h2 h3 h4
        · exact absurd h1.symm hb0
        · rcases h2 with ⟨_, h⟩ | ⟨h, _⟩
          · exact absurd h hb2
          · omega
        · rcases h3 with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
        · rcases h4 with ⟨h, _⟩ | ⟨_, h⟩ <;> omega
        · rfl
      rw [hld, hc]; norm_num

private lemma ld_row1 (b : ℕ) : 2 * ldValDn b 1 = (cartanValDn 1 b : ℚ) := by
  rcases eq_or_ne b 1 with rfl | hb1
  · norm_num [ldValDn, cartanValDn]
  · rcases eq_or_ne b 2 with rfl | hb2
    · norm_num [ldValDn, cartanValDn]
    · have hld : ldValDn b 1 = 0 := by unfold ldValDn; split_ifs <;> first | rfl | omega
      have hc : cartanValDn 1 b = 0 := by unfold cartanValDn; split_ifs <;> first | rfl | omega
      rw [hld, hc]; norm_num

private lemma ld_row2 (b : ℕ) :
    -ldValDn b 0 + (-ldValDn b 1 + ldValDn b 2) = (cartanValDn 2 b : ℚ) := by
  rcases eq_or_ne b 0 with rfl | hb0
  · norm_num [ldValDn, cartanValDn]
  · rcases eq_or_ne b 1 with rfl | hb1
    · norm_num [ldValDn, cartanValDn]
    · rcases eq_or_ne b 2 with rfl | hb2
      · norm_num [ldValDn, cartanValDn]
      · rcases eq_or_ne b 3 with rfl | hb3
        · norm_num [ldValDn, cartanValDn]
        · have h0 : ldValDn b 0 = 0 := by unfold ldValDn; split_ifs <;> first | rfl | omega
          have h1 : ldValDn b 1 = 0 := by unfold ldValDn; split_ifs <;> first | rfl | omega
          have h2 : ldValDn b 2 = 0 := by unfold ldValDn; split_ifs <;> first | rfl | omega
          have hc : cartanValDn 2 b = 0 := by unfold cartanValDn; split_ifs <;> first | rfl | omega
          rw [h0, h1, h2, hc]; norm_num

private lemma ld_rowGe3 (a b : ℕ) (ha : 3 ≤ a) :
    -ldValDn b (a - 1) + ldValDn b a = (cartanValDn a b : ℚ) := by
  rcases eq_or_ne b (a - 1) with rfl | hbm
  · have h1 : ldValDn (a - 1) (a - 1) = 1 := by unfold ldValDn; split_ifs <;> first | rfl | omega
    have h2 : ldValDn (a - 1) a = 0 := by unfold ldValDn; split_ifs <;> first | rfl | omega
    have hc : cartanValDn a (a - 1) = -1 := by unfold cartanValDn; split_ifs <;> first | rfl | omega
    rw [h1, h2, hc]; norm_num
  · rcases eq_or_ne a b with rfl | hab
    · have h1 : ldValDn a (a - 1) = -1 := by unfold ldValDn; split_ifs <;> first | rfl | omega
      have h2 : ldValDn a a = 1 := by unfold ldValDn; split_ifs <;> first | rfl | omega
      have hc : cartanValDn a a = 2 := by unfold cartanValDn; split_ifs <;> first | rfl | omega
      rw [h1, h2, hc]; norm_num
    · rcases eq_or_ne b (a + 1) with rfl | hbp
      · have h1 : ldValDn (a + 1) (a - 1) = 0 := by unfold ldValDn; split_ifs <;> first | rfl | omega
        have h2 : ldValDn (a + 1) a = -1 := by unfold ldValDn; split_ifs <;> first | rfl | omega
        have hc : cartanValDn a (a + 1) = -1 := by unfold cartanValDn; split_ifs <;> first | rfl | omega
        rw [h1, h2, hc]; norm_num
      · have h1 : ldValDn b (a - 1) = 0 := by unfold ldValDn; split_ifs <;> first | rfl | omega
        have h2 : ldValDn b a = 0 := by unfold ldValDn; split_ifs <;> first | rfl | omega
        have hc : cartanValDn a b = 0 := by unfold cartanValDn; split_ifs <;> first | rfl | omega
        rw [h1, h2, hc]; norm_num

private lemma cartanDn_eq_LDLT (m : ℕ) :
    (cartanDn m).map (Int.cast : ℤ → ℚ) =
      ldMatDn m * Matrix.diagonal (diagDn m) * (ldMatDn m)ᵀ := by
  ext i j
  rw [Matrix.mul_apply]
  have hmul : ∀ k : Fin (m + 4),
      (ldMatDn m * Matrix.diagonal (diagDn m)) i k = ldMatDn m i k * diagDn m k := fun k => by
    rw [Matrix.mul_diagonal]
  simp_rw [hmul, Matrix.transpose_apply, ldMatDn_eq_val]
  rw [Matrix.map_apply, cartanDn_eq_val]
  symm
  by_cases hi0 : i.val = 0
  · rw [Finset.sum_eq_single i]
    · have hld : ldValDn 0 0 = 1 := by unfold ldValDn; split_ifs <;> first | rfl | omega
      have hd : diagDn m i = 2 := by unfold diagDn; rw [hi0]; norm_num
      rw [hi0, hld, hd, one_mul]
      exact ld_row0 j.val
    · intro k _ hki
      have hne : i.val ≠ k.val := fun h => hki (Fin.ext h).symm
      have h0 : ldValDn i.val k.val = 0 := by unfold ldValDn; split_ifs <;> first | rfl | omega
      simp [h0]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · by_cases hi1 : i.val = 1
    · rw [Finset.sum_eq_single i]
      · have hld : ldValDn 1 1 = 1 := by unfold ldValDn; split_ifs <;> first | rfl | omega
        have hd : diagDn m i = 2 := by unfold diagDn; rw [hi1]; norm_num
        rw [hi1, hld, hd, one_mul]
        exact ld_row1 j.val
      · intro k _ hki
        have hne : i.val ≠ k.val := fun h => hki (Fin.ext h).symm
        have h0 : ldValDn i.val k.val = 0 := by unfold ldValDn; split_ifs <;> first | rfl | omega
        simp [h0]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · by_cases hi2 : i.val = 2
      · let k0 : Fin (m + 4) := ⟨0, by omega⟩
        let k1 : Fin (m + 4) := ⟨1, by omega⟩
        let S : Finset (Fin (m + 4)) := {k0, k1, i}
        have hsub : ∀ k : Fin (m + 4), k ∉ S → ldValDn i.val k.val * diagDn m k * ldValDn j.val k.val = 0 := by
          intro k hk
          simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          have hk0 : k.val ≠ 0 := fun h => hk.1 (Fin.ext h)
          have hk1 : k.val ≠ 1 := fun h => hk.2.1 (Fin.ext h)
          have hki : i.val ≠ k.val := fun h => hk.2.2 (Fin.ext h).symm
          have h0 : ldValDn i.val k.val = 0 := by unfold ldValDn; split_ifs <;> first | rfl | omega
          simp [h0]
        rw [← Finset.sum_subset (Finset.subset_univ S) (fun k _ hk => hsub k hk)]
        have h01 : k0 ≠ k1 := fun h => by have := congrArg Fin.val h; simp [k0, k1] at this
        have h0i : k0 ≠ i := fun h => by have := congrArg Fin.val h; simp [k0] at this; omega
        have h1i : k1 ≠ i := fun h => by have := congrArg Fin.val h; simp [k1] at this; omega
        rw [Finset.sum_insert (by simp [h01, h0i]), Finset.sum_insert (by simp [h1i]), Finset.sum_singleton]
        rw [hi2]
        have hv0 : ldValDn 2 k0.val * diagDn m k0 = -1 := by
          simp only [k0, diagDn, ldValDn]; norm_num
        have hv1 : ldValDn 2 k1.val * diagDn m k1 = -1 := by
          simp only [k1, diagDn, ldValDn]; norm_num
        have hvi : ldValDn 2 2 * diagDn m i = 1 := by
          simp only [diagDn, hi2, ldValDn]; norm_num
        rw [hv0, hv1, hvi]
        simpa [k0, k1] using ld_row2 j.val
      · have hi3 : 3 ≤ i.val := by omega
        let kp : Fin (m + 4) := ⟨i.val - 1, by omega⟩
        have hkp_ne : kp ≠ i := fun h => by have := congrArg Fin.val h; simp [kp] at this; omega
        let S : Finset (Fin (m + 4)) := {kp, i}
        have hsub : ∀ k : Fin (m + 4), k ∉ S → ldValDn i.val k.val * diagDn m k * ldValDn j.val k.val = 0 := by
          intro k hk
          simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          have hkp' : k.val ≠ i.val - 1 := fun h => hk.1 (Fin.ext h)
          have hki : i.val ≠ k.val := fun h => hk.2 (Fin.ext h).symm
          have h0 : ldValDn i.val k.val = 0 := by unfold ldValDn; split_ifs <;> first | rfl | omega
          simp [h0]
        rw [← Finset.sum_subset (Finset.subset_univ S) (fun k _ hk => hsub k hk)]
        rw [Finset.sum_insert (by simp [hkp_ne]), Finset.sum_singleton]
        have hvp : ldValDn i.val kp.val * diagDn m kp = -1 := by
          have hld : ldValDn i.val (i.val - 1) = -1 := by unfold ldValDn; split_ifs <;> first | rfl | omega
          have hd : diagDn m kp = 1 := by unfold diagDn; simp only [kp]; split_ifs <;> first | rfl | omega
          change ldValDn i.val (i.val - 1) * diagDn m kp = -1
          rw [hld, hd]; norm_num
        have hvi : ldValDn i.val i.val * diagDn m i = 1 := by
          have hld : ldValDn i.val i.val = 1 := by unfold ldValDn; split_ifs <;> first | rfl | omega
          have hd : diagDn m i = 1 := by unfold diagDn; split_ifs <;> first | rfl | omega
          rw [hld, hd]; norm_num
        rw [hvp, hvi]
        simpa [kp] using ld_rowGe3 i.val j.val hi3

/-- Universal determinant of `D_{m+4}` (`det = 4` for ALL `m : ℕ`). -/
theorem cartanDn_det (m : ℕ) : (cartanDn m).det = 4 := by
  have hq : ((cartanDn m).det : ℚ) = 4 := by
    have hmap : ((cartanDn m).det : ℚ) = ((cartanDn m).map (Int.cast : ℤ → ℚ)).det :=
      RingHom.map_det (Int.castRingHom ℚ) (cartanDn m)
    rw [hmap, cartanDn_eq_LDLT m, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    have hLdet : (ldMatDn m).det = 1 := by
      rw [Matrix.det_of_isLowerTriangular _ (ldMatDn_lower m)]
      refine Finset.prod_eq_one fun i _ => ?_
      simp [ldMatDn]
    rw [hLdet, one_mul, mul_one, Matrix.det_diagonal]
    let k0 : Fin (m + 4) := ⟨0, by omega⟩
    let k1 : Fin (m + 4) := ⟨1, by omega⟩
    have h01 : k0 ≠ k1 := fun h => by have := congrArg Fin.val h; simp [k0, k1] at this
    have hprod : ∏ i : Fin (m + 4), diagDn m i = diagDn m k0 * diagDn m k1 := by
      rw [← Finset.prod_subset (Finset.subset_univ ({k0, k1} : Finset (Fin (m + 4))))]
      · rw [Finset.prod_pair h01]
      · intro i _ hi
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        have h0 : i.val ≠ 0 := fun h => hi.1 (Fin.ext h)
        have h1 : i.val ≠ 1 := fun h => hi.2 (Fin.ext h)
        simp only [diagDn]; split_ifs <;> first | rfl | omega
    rw [hprod]
    simp [diagDn, k0, k1]
    norm_num
  exact_mod_cast hq

private def ld60EN (N : ℕ) : Matrix (Fin N) (Fin N) ℤ :=
  Matrix.of fun i j =>
    if i = j then 60
    else if i.val = 2 ∧ j.val = 0 then -30
    else if i.val = 3 ∧ j.val = 1 then -30
    else if i.val = 3 ∧ j.val = 2 then -40
    else if i.val = 4 ∧ j.val = 3 then -72
    else if i.val = 5 ∧ j.val = 4 then -75
    else if i.val = 6 ∧ j.val = 5 then -80
    else if i.val = 7 ∧ j.val = 6 then -90
    else 0

private def diag60EN (N : ℕ) (k : Fin N) : ℤ :=
  match k.val with
  | 0 => 120
  | 1 => 120
  | 2 => 90
  | 3 => 50
  | 4 => 48
  | 5 => 45
  | 6 => 40
  | _ => 30

private lemma det_cartanEN_of_LDLT60 (N : ℕ) (d : ℤ)
    (hEq : ld60EN N * Matrix.diagonal (diag60EN N) * (ld60EN N)ᵀ = (216000 : ℤ) • cartanCN N)
    (hprod : (∏ i : Fin N, diag60EN N i) = d * (60 : ℤ) ^ N) :
    (cartanCN N).det = d := by
  have hdet := congrArg Matrix.det hEq
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal,
      Matrix.det_smul, Fintype.card_fin] at hdet
  have hlow : (ld60EN N).BlockTriangular OrderDual.toDual := by
    intro i j hij
    have hlt : i.val < j.val := hij
    have hne : i ≠ j := fun h => by subst h; omega
    simp only [ld60EN, Matrix.of_apply, hne, ↓reduceIte]
    split_ifs <;> first | rfl | omega
  have hLdet : (ld60EN N).det = (60 : ℤ) ^ N := by
    rw [Matrix.det_of_isLowerTriangular _ hlow]
    simp [ld60EN]
  rw [hLdet, hprod] at hdet
  have h216 : (216000 : ℤ) ^ N = (60 : ℤ) ^ N * ((60 : ℤ) ^ N * (60 : ℤ) ^ N) := by
    rw [show (216000 : ℤ) = 60 * (60 * 60) by norm_num, mul_pow, mul_pow]
  have hnz : (216000 : ℤ) ^ N ≠ 0 := by positivity
  have hmul : (216000 : ℤ) ^ N * d = (216000 : ℤ) ^ N * (cartanCN N).det := by
    calc (216000 : ℤ) ^ N * d
        = (60 : ℤ) ^ N * (d * (60 : ℤ) ^ N) * (60 : ℤ) ^ N := by rw [h216]; ring
      _ = (216000 : ℤ) ^ N * (cartanCN N).det := hdet
  exact (mul_left_cancel₀ hnz hmul).symm

private lemma det_cartanE6 : (cartanCN 6).det = 3 :=
  det_cartanEN_of_LDLT60 6 3 (by decide +kernel) (by decide +kernel)
private lemma det_cartanE7 : (cartanCN 7).det = 2 :=
  det_cartanEN_of_LDLT60 7 2 (by decide +kernel) (by decide +kernel)
private lemma det_cartanE8 : (cartanCN 8).det = 1 :=
  det_cartanEN_of_LDLT60 8 1 (by decide +kernel) (by decide +kernel)

/-- **Theorem 2 (Universal Uniqueness of `E_8` Among All ADE Cartan Matrices, `∀ N ≥ 1`, `CRY-389`):**
Across ALL simply-laced finite ADE diagrams of EVERY rank (`A_n` for `n ≥ 1`, `D_{m+4}` for `m ≥ 0`,
`E_6`, `E_7`, `E_8`), `E_8` is the UNIQUE unimodular (`det = 1`) Cartan matrix. -/
theorem E8_unique_unimodular_ADE :
    (∀ n : ℕ, 1 ≤ n → (cartanAm n).det = (n : ℤ) + 1 ∧ (cartanAm n).det ≠ 1) ∧
    (∀ m : ℕ, (cartanDn m).det = 4 ∧ (cartanDn m).det ≠ 1) ∧
    (cartanCN 6).det = 3 ∧
    (cartanCN 7).det = 2 ∧
    (cartanCN 8).det = 1 := by
  refine ⟨fun n hn => ?_, fun m => ?_, det_cartanE6, det_cartanE7, det_cartanE8⟩
  · have hd := cartanAm_det n
    exact ⟨hd, by omega⟩
  · have hd := cartanDn_det m
    exact ⟨hd, by omega⟩

/-! ## §3 Pure `{0, 1}` Binary Coding Bridge (`1, 0 -> H_8 -> E_8`, `CRY-389` Part 3) -/

/-- Support of a binary word `x : Fin n → ZMod 2`. -/
def binSupp {n : ℕ} (x : Fin n → ZMod 2) : Finset (Fin n) :=
  Finset.univ.filter fun i => x i ≠ 0

/-- Hamming weight of a binary word `x : Fin n → ZMod 2`. -/
def hammingWeight {n : ℕ} (x : Fin n → ZMod 2) : ℕ :=
  (binSupp x).card

/-- Bitwise mod-2 dot product on `F_2^n`. -/
def dotZ2 {n : ℕ} (x y : Fin n → ZMod 2) : ZMod 2 :=
  ∑ i : Fin n, x i * y i

/-- All-ones binary word in `F_2^n`. -/
def allOnes (n : ℕ) : Fin n → ZMod 2 := fun _ => 1

/-- A binary linear code `C ⊆ F_2^n` is Type II (doubly-even self-dual) iff every codeword has
weight divisible by `4` and `C = C^⊥`. -/
def IsTypeII {n : ℕ} (C : Submodule (ZMod 2) (Fin n → ZMod 2)) : Prop :=
  (∀ x ∈ C, 4 ∣ hammingWeight x) ∧
  (∀ y : Fin n → ZMod 2, (∀ x ∈ C, dotZ2 x y = 0) ↔ y ∈ C)

private lemma zmod2_eq_one_of_ne_zero {a : ZMod 2} (h : a ≠ 0) : a = 1 := by
  fin_cases a
  · exact (h rfl).elim
  · rfl

private lemma dotZ2_allOnes {n : ℕ} (x : Fin n → ZMod 2) :
    dotZ2 x (allOnes n) = (hammingWeight x : ZMod 2) := by
  unfold dotZ2 allOnes hammingWeight binSupp
  simp only [mul_one]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => x i ≠ 0)]
  have h0 : ∑ i ∈ Finset.univ.filter (fun i => ¬ x i ≠ 0), x i = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    simp only [Finset.mem_filter, not_not] at hi
    exact hi.2
  rw [h0, add_zero]
  have h1 : ∑ i ∈ Finset.univ.filter (fun i => x i ≠ 0), x i =
      ∑ _i ∈ Finset.univ.filter (fun i => x i ≠ 0), (1 : ZMod 2) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [Finset.mem_filter] at hi
    exact zmod2_eq_one_of_ne_zero hi.2
  rw [h1, Finset.sum_const, nsmul_eq_mul, mul_one]

private lemma allOnes_mem_of_isTypeII {n : ℕ} {C : Submodule (ZMod 2) (Fin n → ZMod 2)}
    (hC : IsTypeII C) : allOnes n ∈ C := by
  rw [← hC.2 (allOnes n)]
  intro x hx
  rw [dotZ2_allOnes]
  obtain ⟨k, hk⟩ := hC.1 x hx
  rw [hk]
  have h2 : (4 * k : ℕ) = 2 * (2 * k) := by ring
  rw [h2, Nat.cast_mul]
  change (2 : ZMod 2) * ((2 * k : ℕ) : ZMod 2) = 0
  have : (2 : ZMod 2) = 0 := by decide
  rw [this, zero_mul]

private lemma four_dvd_of_isTypeII {n : ℕ} {C : Submodule (ZMod 2) (Fin n → ZMod 2)}
    (hC : IsTypeII C) : 4 ∣ n := by
  have hall := hC.1 (allOnes n) (allOnes_mem_of_isTypeII hC)
  have hwt : hammingWeight (allOnes n) = n := by
    unfold hammingWeight binSupp allOnes
    have h1 : (1 : ZMod 2) ≠ 0 := by decide
    simp [h1]
  rwa [hwt] at hall

private lemma self_dual_two_mul_finrank {n : ℕ} {C : Submodule (ZMod 2) (Fin n → ZMod 2)}
    (hSD : ∀ y : Fin n → ZMod 2, (∀ x ∈ C, dotZ2 x y = 0) ↔ y ∈ C) :
    2 * Module.finrank (ZMod 2) C = n := by
  let φ : (Fin n → ZMod 2) →ₗ[ZMod 2] (C →ₗ[ZMod 2] ZMod 2) :=
    { toFun := fun y =>
        { toFun := fun x => dotZ2 x.1 y
          map_add' := fun x1 x2 => by
            simp only [Submodule.coe_add, dotZ2, Pi.add_apply, add_mul, Finset.sum_add_distrib]
          map_smul' := fun c x => by
            simp only [SetLike.val_smul, dotZ2, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
              mul_assoc, Finset.mul_sum] }
      map_add' := fun y1 y2 => by
        ext x
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, dotZ2, Pi.add_apply,
          mul_add, Finset.sum_add_distrib]
      map_smul' := fun c y => by
        ext x
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
          dotZ2, Pi.smul_apply, smul_eq_mul]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring }
  have hker : LinearMap.ker φ = C := by
    ext y
    simp only [LinearMap.mem_ker, LinearMap.ext_iff, LinearMap.zero_apply, Subtype.forall]
    exact hSD y
  have hsurj : Function.Surjective φ := by
    intro f
    obtain ⟨p, hp⟩ := C.subtype.exists_leftInverse_of_injective (Submodule.ker_subtype C)
    let g : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2 := f.comp p
    refine ⟨fun i => g (Pi.single i 1), ?_⟩
    ext ⟨x, hx⟩
    have hdecomp : x = ∑ i : Fin n, x i • Pi.single i (1 : ZMod 2) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    have hpx : p x = ⟨x, hx⟩ := by
      have := congrArg (fun (L : C →ₗ[ZMod 2] C) => L ⟨x, hx⟩) hp
      simpa using this
    change dotZ2 x (fun i => g (Pi.single i 1)) = f ⟨x, hx⟩
    unfold dotZ2
    calc ∑ i : Fin n, x i * g (Pi.single i 1)
        = ∑ i : Fin n, g (x i • Pi.single i 1) := by
            refine Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
      _ = g (∑ i : Fin n, x i • Pi.single i 1) := (map_sum g _ _).symm
      _ = g x := by rw [← hdecomp]
      _ = f ⟨x, hx⟩ := by simp [g, hpx]
  have hrange : LinearMap.range φ = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hrk := LinearMap.finrank_range_add_finrank_ker φ
  rw [hrange, hker, finrank_top, Module.finrank_fin_fun] at hrk
  have hdual : Module.finrank (ZMod 2) (C →ₗ[ZMod 2] ZMod 2) = Module.finrank (ZMod 2) C := by
    rw [Module.finrank_linearMap, Module.finrank_self, mul_one]
  rw [hdual] at hrk
  omega

private lemma card_of_isTypeII {n : ℕ} {C : Submodule (ZMod 2) (Fin n → ZMod 2)}
    [DecidablePred (· ∈ C)] (hC : IsTypeII C) :
    (Finset.univ.filter (fun x : Fin n → ZMod 2 => x ∈ C)).card = 2 ^ (n / 2) := by
  have hfr := self_dual_two_mul_finrank hC.2
  have hnc : Nat.card C = 2 ^ (Module.finrank (ZMod 2) C) := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2)]
    simp [Nat.card_eq_fintype_card]
  have hfr2 : Module.finrank (ZMod 2) C = n / 2 := by omega
  rw [hfr2] at hnc
  have hcard : Fintype.card C = (Finset.univ.filter (fun x : Fin n → ZMod 2 => x ∈ C)).card := by
    rw [Fintype.card_subtype]
  rw [← hcard, ← Nat.card_eq_fintype_card, hnc]

/-- **Theorem 3 (No Type II Doubly-Even Self-Dual Binary Code Below `n = 8`, `CRY-389` Part 3):**
For EVERY block length `1 ≤ n ≤ 7`, NO binary linear code `C ⊆ F_2^n` is simultaneously
self-dual (`C = C^⊥`) and doubly-even (`4 ∣ wt(c)`). -/
theorem no_typeII_code_below_8 (n : ℕ) (h1 : 1 ≤ n) (h7 : n ≤ 7)
    (C : Submodule (ZMod 2) (Fin n → ZMod 2)) : ¬ IsTypeII C := by
  classical
  intro hC
  have h4 := four_dvd_of_isTypeII hC
  have hn4 : n = 4 := by omega
  subst hn4
  have hcard := card_of_isTypeII hC
  have hsub : Finset.univ.filter (fun x : Fin 4 → ZMod 2 => x ∈ C) ⊆ {0, allOnes 4} := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have hd := hC.1 x hx
    have hle : hammingWeight x ≤ 4 := by
      unfold hammingWeight
      calc (binSupp x).card ≤ (Finset.univ : Finset (Fin 4)).card := Finset.card_le_univ _
        _ = 4 := by simp
    have h04 : hammingWeight x = 0 ∨ hammingWeight x = 4 := by omega
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases h04 with hw0 | hw4
    · left
      ext i
      by_contra hne
      have hne' : x i ≠ 0 := fun h => hne (by simpa using h)
      have hmem : i ∈ binSupp x := by simp [binSupp, hne']
      have hpos : 0 < hammingWeight x := Finset.card_pos.mpr ⟨i, hmem⟩
      omega
    · right
      ext i
      have hall : binSupp x = Finset.univ :=
        Finset.eq_univ_of_card (binSupp x) (by simpa [hammingWeight] using hw4)
      have hi : i ∈ binSupp x := by rw [hall]; exact Finset.mem_univ i
      simp only [binSupp, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact zmod2_eq_one_of_ne_zero hi
  have hle2 : (Finset.univ.filter (fun x : Fin 4 → ZMod 2 => x ∈ C)).card ≤ 2 := by
    calc (Finset.univ.filter (fun x : Fin 4 → ZMod 2 => x ∈ C)).card
        ≤ ({0, allOnes 4} : Finset (Fin 4 → ZMod 2)).card := Finset.card_le_card hsub
      _ ≤ 2 := Finset.card_le_two
  omega

/-- Canonical `[8, 4, 4]` extended Hamming code `H_8 ⊆ F_2^8` spanned by `w1, w2, w3, allOnes 8`. -/
def h8W1 : Fin 8 → ZMod 2 := ![1, 1, 1, 1, 0, 0, 0, 0]
def h8W2 : Fin 8 → ZMod 2 := ![1, 1, 0, 0, 1, 1, 0, 0]
def h8W3 : Fin 8 → ZMod 2 := ![1, 0, 1, 0, 1, 0, 1, 0]

def H8 : Submodule (ZMod 2) (Fin 8 → ZMod 2) :=
  Submodule.span (ZMod 2) {h8W1, h8W2, h8W3, allOnes 8}

/-- Explicit decidable membership predicate for `H8`: `x ∈ H8` iff `x` is orthogonal to `h8W1, h8W2, h8W3, allOnes 8`. -/
def inH8Bool (x : Fin 8 → ZMod 2) : Bool :=
  (dotZ2 h8W1 x == 0) && (dotZ2 h8W2 x == 0) && (dotZ2 h8W3 x == 0) && (dotZ2 (allOnes 8) x == 0)

private def h8GenWord (m : Fin 16) : Fin 8 → ZMod 2 :=
  (if m.val.testBit 0 then h8W1 else 0) +
  (if m.val.testBit 1 then h8W2 else 0) +
  (if m.val.testBit 2 then h8W3 else 0) +
  (if m.val.testBit 3 then allOnes 8 else 0)

private lemma h8GenWord_mem (m : Fin 16) : h8GenWord m ∈ H8 := by
  unfold h8GenWord H8
  refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_
  · split_ifs
    · exact Submodule.subset_span (by simp)
    · exact Submodule.zero_mem _
  · split_ifs
    · exact Submodule.subset_span (by simp)
    · exact Submodule.zero_mem _
  · split_ifs
    · exact Submodule.subset_span (by simp)
    · exact Submodule.zero_mem _
  · split_ifs
    · exact Submodule.subset_span (by simp)
    · exact Submodule.zero_mem _

private lemma h8GenWord_xor (m1 m2 : Fin 16) :
    h8GenWord ⟨m1.val ^^^ m2.val, Nat.xor_lt_two_pow (n := 4) m1.isLt m2.isLt⟩ =
      h8GenWord m1 + h8GenWord m2 := by
  revert m1 m2
  decide +kernel

private lemma mem_H8_iff_exists_gen (x : Fin 8 → ZMod 2) :
    x ∈ H8 ↔ ∃ m : Fin 16, h8GenWord m = x := by
  constructor
  · intro hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · intro y hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · exact ⟨⟨1, by omega⟩, by ext i; fin_cases i <;> decide⟩
      · exact ⟨⟨2, by omega⟩, by ext i; fin_cases i <;> decide⟩
      · exact ⟨⟨4, by omega⟩, by ext i; fin_cases i <;> decide⟩
      · exact ⟨⟨8, by omega⟩, by ext i; fin_cases i <;> decide⟩
    · exact ⟨⟨0, by omega⟩, by ext i; fin_cases i <;> decide⟩
    · intro a b _ _ ⟨m1, hm1⟩ ⟨m2, hm2⟩
      refine ⟨⟨m1.val ^^^ m2.val, Nat.xor_lt_two_pow (n := 4) m1.isLt m2.isLt⟩, ?_⟩
      rw [← hm1, ← hm2]
      exact h8GenWord_xor m1 m2
    · intro c a _ ⟨m, hm⟩
      have hc : c = 0 ∨ c = 1 := (by decide : ∀ v : ZMod 2, v = 0 ∨ v = 1) c
      rcases hc with rfl | rfl
      · refine ⟨⟨0, by omega⟩, ?_⟩
        rw [zero_smul]
        ext i; fin_cases i <;> decide
      · exact ⟨m, by simpa using hm⟩
  · rintro ⟨m, rfl⟩
    exact h8GenWord_mem m

private lemma H8_mem_iff_inH8Bool (x : Fin 8 → ZMod 2) : x ∈ H8 ↔ inH8Bool x = true := by
  rw [mem_H8_iff_exists_gen]
  have hdec : ∀ x : Fin 8 → ZMod 2, (∃ m : Fin 16, h8GenWord m = x) ↔ inH8Bool x = true := by
    decide +kernel
  exact hdec x

instance instDecidableMemH8 : DecidablePred (· ∈ H8) := fun x =>
  decidable_of_iff (inH8Bool x = true) (H8_mem_iff_inH8Bool x).symm

private lemma H8_isTypeII : IsTypeII H8 := by
  constructor
  · intro x hx
    rw [mem_H8_iff_exists_gen] at hx
    rcases hx with ⟨m, rfl⟩
    revert m
    decide +kernel
  · intro y
    rw [H8_mem_iff_inH8Bool]
    constructor
    · intro hy
      have h1 := hy h8W1 (Submodule.subset_span (by simp))
      have h2 := hy h8W2 (Submodule.subset_span (by simp))
      have h3 := hy h8W3 (Submodule.subset_span (by simp))
      have h4 := hy (allOnes 8) (Submodule.subset_span (by simp))
      simp [inH8Bool, h1, h2, h3, h4]
    · intro hy x hx
      rw [mem_H8_iff_exists_gen] at hx
      rcases hx with ⟨m, rfl⟩
      have hchk : ∀ y : Fin 8 → ZMod 2, inH8Bool y = true → ∀ m : Fin 16, dotZ2 (h8GenWord m) y = 0 := by
        decide +kernel
      exact hchk y hy m

private lemma H8_weight_counts :
    (Finset.univ.filter (fun x : Fin 8 → ZMod 2 => inH8Bool x = true)).card = 16 ∧
    (Finset.univ.filter (fun x : Fin 8 → ZMod 2 => inH8Bool x = true ∧ hammingWeight x = 0)).card = 1 ∧
    (Finset.univ.filter (fun x : Fin 8 → ZMod 2 => inH8Bool x = true ∧ hammingWeight x = 4)).card = 14 ∧
    (Finset.univ.filter (fun x : Fin 8 → ZMod 2 => inH8Bool x = true ∧ hammingWeight x = 8)).card = 1 := by
  decide +kernel

/-- Permuting coordinates of a binary linear code by `σ : Equiv.Perm (Fin n)`. -/
def permCode {n : ℕ} (σ : Equiv.Perm (Fin n)) (C : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    Submodule (ZMod 2) (Fin n → ZMod 2) :=
  { carrier := {x | (x ∘ σ) ∈ C}
    add_mem' := fun ha hb => C.add_mem ha hb
    zero_mem' := C.zero_mem
    smul_mem' := fun c _ hx => C.smul_mem c hx }

private lemma hammingWeight_comp_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → ZMod 2) :
    hammingWeight (x ∘ σ) = hammingWeight x := by
  unfold hammingWeight binSupp
  refine Finset.card_bij (fun i _ => σ i) ?_ ?_ ?_
  · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hi ⊢; exact hi
  · intro i1 _ i2 _ h; exact σ.injective h
  · intro j hj
    refine ⟨σ.symm j, ?_, σ.apply_symm_apply j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply, Equiv.apply_symm_apply] at hj ⊢
    exact hj

private lemma dotZ2_comp_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (x y : Fin n → ZMod 2) :
    dotZ2 (x ∘ σ) (y ∘ σ) = dotZ2 x y := by
  unfold dotZ2
  exact Equiv.sum_comp σ (fun i => x i * y i)

private lemma isTypeII_permCode {n : ℕ} (σ : Equiv.Perm (Fin n))
    {C : Submodule (ZMod 2) (Fin n → ZMod 2)} (hC : IsTypeII C) :
    IsTypeII (permCode σ C) := by
  constructor
  · intro x hx
    rw [← hammingWeight_comp_perm σ x]
    exact hC.1 (x ∘ σ) hx
  · intro y
    change (∀ x, (x ∘ σ) ∈ C → dotZ2 x y = 0) ↔ (y ∘ σ) ∈ C
    rw [← hC.2 (y ∘ σ)]
    constructor
    · intro h u hu
      have h1 := h (u ∘ σ.symm) (by simpa [Function.comp_def] using hu)
      have h2 := dotZ2_comp_perm σ (u ∘ σ.symm) y
      simpa [Function.comp_def] using h2.trans h1
    · intro h x hx
      rw [← dotZ2_comp_perm σ x y]
      exact h (x ∘ σ) hx

private lemma binSupp_add_eq_symmDiff {n : ℕ} (x y : Fin n → ZMod 2) :
    binSupp (x + y) = (binSupp x \ binSupp y) ∪ (binSupp y \ binSupp x) := by
  ext i
  simp only [binSupp, Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply,
    Finset.mem_union, Finset.mem_sdiff, not_not]
  have h : ∀ a b : ZMod 2, a + b ≠ 0 ↔ (a ≠ 0 ∧ b = 0) ∨ (b ≠ 0 ∧ a = 0) := by decide
  exact h (x i) (y i)

private lemma hammingWeight_add_inter {n : ℕ} (x y : Fin n → ZMod 2) :
    hammingWeight (x + y) + 2 * (binSupp x ∩ binSupp y).card = hammingWeight x + hammingWeight y := by
  unfold hammingWeight
  rw [binSupp_add_eq_symmDiff]
  have hdisj : Disjoint (binSupp x \ binSupp y) (binSupp y \ binSupp x) :=
    Finset.disjoint_left.mpr fun a ha hb => (Finset.mem_sdiff.mp ha).2 (Finset.mem_sdiff.mp hb).1
  rw [Finset.card_union_of_disjoint hdisj]
  have hs1 := Finset.card_sdiff_add_card_inter (binSupp x) (binSupp y)
  have hs2 := Finset.card_sdiff_add_card_inter (binSupp y) (binSupp x)
  rw [Finset.inter_comm] at hs2
  omega

private lemma weight4_inter_card_eq_two {x y : Fin 8 → ZMod 2}
    (hx : hammingWeight x = 4) (hy : hammingWeight y = 4) (hxy : hammingWeight (x + y) = 4) :
    (binSupp x ∩ binSupp y).card = 2 := by
  have h := hammingWeight_add_inter x y
  omega

private lemma weight_four_of_mem_typeII_ne {C : Submodule (ZMod 2) (Fin 8 → ZMod 2)}
    (hC : IsTypeII C) {x : Fin 8 → ZMod 2} (hx : x ∈ C) (h0 : x ≠ 0) (h1 : x ≠ allOnes 8) :
    hammingWeight x = 4 := by
  have hd := hC.1 x hx
  have hle : hammingWeight x ≤ 8 := by
    unfold hammingWeight
    calc (binSupp x).card ≤ (Finset.univ : Finset (Fin 8)).card := Finset.card_le_univ _
      _ = 8 := by simp
  have hpos : 0 < hammingWeight x := by
    by_contra h
    have h0' : binSupp x = ∅ := Finset.card_eq_zero.mp (by unfold hammingWeight at h; omega)
    apply h0
    ext i
    by_contra hne
    have hne' : x i ≠ 0 := fun h => hne (by simpa using h)
    have : i ∈ binSupp x := by simp [binSupp, hne']
    rw [h0'] at this; exact Finset.notMem_empty i this
  have hlt8 : hammingWeight x < 8 := by
    by_contra h
    have h8 : (binSupp x).card = 8 := by unfold hammingWeight at h hle; omega
    have hall : binSupp x = Finset.univ := Finset.eq_univ_of_card _ (by simpa using h8)
    apply h1
    ext i
    have hi : i ∈ binSupp x := by rw [hall]; exact Finset.mem_univ i
    simp only [binSupp, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact zmod2_eq_one_of_ne_zero hi
  omega

private lemma perm_of_subset_card4 (A : Finset (Fin 8)) (hA : A.card = 4) :
    ∃ σ : Equiv.Perm (Fin 8), ∀ i : Fin 8, σ i ∈ A ↔ i.val < 4 := by
  let L : Finset (Fin 8) := Finset.univ.filter fun i => i.val < 4
  have hL : L.card = 4 := by decide
  have hAc : Aᶜ.card = 4 := by rw [Finset.card_compl, Fintype.card_fin, hA]
  have hLc : Lᶜ.card = 4 := by rw [Finset.card_compl, Fintype.card_fin, hL]
  let e1 : {i // i ∈ L} ≃ {i // i ∈ A} := Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hL, hA])
  let e2 : {i // i ∈ Lᶜ} ≃ {i // i ∈ Aᶜ} := Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hLc, hAc])
  let f : Fin 8 → Fin 8 := fun i =>
    if h : i ∈ L then (e1 ⟨i, h⟩).1 else (e2 ⟨i, Finset.mem_compl.mpr h⟩).1
  have hf_inj : Function.Injective f := by
    intro i j hij
    dsimp only [f] at hij
    split_ifs at hij with hi hj hj
    · have := e1.injective (Subtype.ext hij); exact congrArg Subtype.val this
    · exfalso
      have h1 : (e1 ⟨i, hi⟩).1 ∈ A := (e1 ⟨i, hi⟩).2
      have h2 : (e2 ⟨j, Finset.mem_compl.mpr hj⟩).1 ∈ Aᶜ := (e2 ⟨j, Finset.mem_compl.mpr hj⟩).2
      rw [hij] at h1; exact (Finset.mem_compl.mp h2) h1
    · exfalso
      have h1 : (e2 ⟨i, Finset.mem_compl.mpr hi⟩).1 ∈ Aᶜ := (e2 ⟨i, Finset.mem_compl.mpr hi⟩).2
      have h2 : (e1 ⟨j, hj⟩).1 ∈ A := (e1 ⟨j, hj⟩).2
      rw [hij] at h1; exact (Finset.mem_compl.mp h1) h2
    · have := e2.injective (Subtype.ext hij); exact congrArg Subtype.val this
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj), fun i => ?_⟩
  change f i ∈ A ↔ i.val < 4
  dsimp only [f]
  split_ifs with hi
  · exact ⟨fun _ => (Finset.mem_filter.mp hi).2, fun _ => (e1 ⟨i, hi⟩).2⟩
  · have hni : ¬ i.val < 4 := fun h => hi (by simp [L, h])
    have hna : (e2 ⟨i, Finset.mem_compl.mpr hi⟩).1 ∉ A :=
      Finset.mem_compl.mp (e2 ⟨i, Finset.mem_compl.mpr hi⟩).2
    exact ⟨fun h => (hna h).elim, fun h => (hni h).elim⟩

private lemma perm_split_halves (B : Finset (Fin 8))
    (h1 : (B ∩ Finset.univ.filter (fun i : Fin 8 => i.val < 4)).card = 2)
    (h2 : (B ∩ Finset.univ.filter (fun i : Fin 8 => 4 ≤ i.val)).card = 2) :
    ∃ σ : Equiv.Perm (Fin 8),
      (∀ i : Fin 8, (σ i).val < 4 ↔ i.val < 4) ∧
      (∀ i : Fin 8, σ i ∈ B ↔ i.val = 0 ∨ i.val = 1 ∨ i.val = 4 ∨ i.val = 5) := by
  let H0 : Finset (Fin 8) := Finset.univ.filter fun i => i.val < 4
  let H1 : Finset (Fin 8) := Finset.univ.filter fun i => 4 ≤ i.val
  let S0 : Finset (Fin 8) := Finset.univ.filter fun i => i.val = 0 ∨ i.val = 1
  let S1 : Finset (Fin 8) := Finset.univ.filter fun i => i.val = 2 ∨ i.val = 3
  let S2 : Finset (Fin 8) := Finset.univ.filter fun i => i.val = 4 ∨ i.val = 5
  let S3 : Finset (Fin 8) := Finset.univ.filter fun i => i.val = 6 ∨ i.val = 7
  let T0 : Finset (Fin 8) := B ∩ H0
  let T1 : Finset (Fin 8) := H0 \ B
  let T2 : Finset (Fin 8) := B ∩ H1
  let T3 : Finset (Fin 8) := H1 \ B
  have hcT0 : T0.card = 2 := h1
  have hcT2 : T2.card = 2 := h2
  have hcH0 : H0.card = 4 := by decide
  have hcH1 : H1.card = 4 := by decide
  have hcT1 : T1.card = 2 := by
    have hsd := Finset.card_sdiff_add_card_inter H0 B
    rw [Finset.inter_comm] at hsd
    change T1.card + T0.card = H0.card at hsd
    omega
  have hcT3 : T3.card = 2 := by
    have hsd := Finset.card_sdiff_add_card_inter H1 B
    rw [Finset.inter_comm] at hsd
    change T3.card + T2.card = H1.card at hsd
    omega
  have hcS0 : S0.card = 2 := by decide
  have hcS1 : S1.card = 2 := by decide
  have hcS2 : S2.card = 2 := by decide
  have hcS3 : S3.card = 2 := by decide
  let e0 : {i // i ∈ S0} ≃ {i // i ∈ T0} := Fintype.equivOfCardEq (by simp [hcS0, hcT0])
  let e1 : {i // i ∈ S1} ≃ {i // i ∈ T1} := Fintype.equivOfCardEq (by simp [hcS1, hcT1])
  let e2 : {i // i ∈ S2} ≃ {i // i ∈ T2} := Fintype.equivOfCardEq (by simp [hcS2, hcT2])
  let e3 : {i // i ∈ S3} ≃ {i // i ∈ T3} := Fintype.equivOfCardEq (by simp [hcS3, hcT3])
  let bucket (i : Fin 8) : Fin 4 := ⟨i.val / 2, by omega⟩
  have hS0_b : ∀ i : Fin 8, bucket i = 0 → i ∈ S0 := fun i h => by
    have hv := congrArg Fin.val h; simp [bucket] at hv; simp [S0]; omega
  have hS1_b : ∀ i : Fin 8, bucket i = 1 → i ∈ S1 := fun i h => by
    have hv := congrArg Fin.val h; simp [bucket] at hv; simp [S1]; omega
  have hS2_b : ∀ i : Fin 8, bucket i = 2 → i ∈ S2 := fun i h => by
    have hv := congrArg Fin.val h; simp [bucket] at hv; simp [S2]; omega
  have hS3_b : ∀ i : Fin 8, bucket i = 3 → i ∈ S3 := fun i h => by
    have hv := congrArg Fin.val h; simp [bucket] at hv; simp [S3]; omega
  let f : Fin 8 → Fin 8 := fun i =>
    match h : bucket i with
    | ⟨0, _⟩ => (e0 ⟨i, hS0_b i h⟩).1
    | ⟨1, _⟩ => (e1 ⟨i, hS1_b i h⟩).1
    | ⟨2, _⟩ => (e2 ⟨i, hS2_b i h⟩).1
    | ⟨3, _⟩ => (e3 ⟨i, hS3_b i h⟩).1
  have hf_half : ∀ i : Fin 8, (f i).val < 4 ↔ i.val < 4 := by
    intro i
    dsimp only [f]
    split
    · next h =>
      have hm := (Finset.mem_filter.mp (Finset.mem_inter.mp (e0 ⟨i, hS0_b i h⟩).2).2).2
      have hv : i.val / 2 = 0 := by simpa [bucket] using congrArg Fin.val h
      exact ⟨fun _ => by omega, fun _ => hm⟩
    · next h =>
      have hm := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (e1 ⟨i, hS1_b i h⟩).2).1).2
      have hv : i.val / 2 = 1 := by simpa [bucket] using congrArg Fin.val h
      exact ⟨fun _ => by omega, fun _ => hm⟩
    · next h =>
      have hm := (Finset.mem_filter.mp (Finset.mem_inter.mp (e2 ⟨i, hS2_b i h⟩).2).2).2
      have hv : i.val / 2 = 2 := by simpa [bucket] using congrArg Fin.val h
      exact ⟨fun hlt => by omega, fun hlt => by omega⟩
    · next h =>
      have hm := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (e3 ⟨i, hS3_b i h⟩).2).1).2
      have hv : i.val / 2 = 3 := by simpa [bucket] using congrArg Fin.val h
      exact ⟨fun hlt => by omega, fun hlt => by omega⟩
  have hf_B : ∀ i : Fin 8, f i ∈ B ↔ i.val = 0 ∨ i.val = 1 ∨ i.val = 4 ∨ i.val = 5 := by
    intro i
    dsimp only [f]
    split
    · next h =>
      have hm := (Finset.mem_inter.mp (e0 ⟨i, hS0_b i h⟩).2).1
      have hv : i.val / 2 = 0 := by simpa [bucket] using congrArg Fin.val h
      exact ⟨fun _ => by omega, fun _ => hm⟩
    · next h =>
      have hm := (Finset.mem_sdiff.mp (e1 ⟨i, hS1_b i h⟩).2).2
      have hv : i.val / 2 = 1 := by simpa [bucket] using congrArg Fin.val h
      exact ⟨fun hB => absurd hB hm, fun h => by omega⟩
    · next h =>
      have hm := (Finset.mem_inter.mp (e2 ⟨i, hS2_b i h⟩).2).1
      have hv : i.val / 2 = 2 := by simpa [bucket] using congrArg Fin.val h
      exact ⟨fun _ => by omega, fun _ => hm⟩
    · next h =>
      have hm := (Finset.mem_sdiff.mp (e3 ⟨i, hS3_b i h⟩).2).2
      have hv : i.val / 2 = 3 := by simpa [bucket] using congrArg Fin.val h
      exact ⟨fun hB => absurd hB hm, fun h => by omega⟩
  have hf_eq_of_bucket : ∀ (k : Fin 4) (i j : Fin 8), bucket i = k → bucket j = k → f i = f j → i = j := by
    intro k i j hi hj hij
    fin_cases k
    · have fi : f i = (e0 ⟨i, hS0_b i hi⟩).1 := by
        dsimp only [f]; split <;> (next h => first | rfl | (have hne := congrArg Fin.val (hi.symm.trans h); simp at hne))
      have fj : f j = (e0 ⟨j, hS0_b j hj⟩).1 := by
        dsimp only [f]; split <;> (next h => first | rfl | (have hne := congrArg Fin.val (hj.symm.trans h); simp at hne))
      rw [fi, fj] at hij; exact congrArg Subtype.val (e0.injective (Subtype.ext hij))
    · have fi : f i = (e1 ⟨i, hS1_b i hi⟩).1 := by
        dsimp only [f]; split <;> (next h => first | rfl | (have hne := congrArg Fin.val (hi.symm.trans h); simp at hne))
      have fj : f j = (e1 ⟨j, hS1_b j hj⟩).1 := by
        dsimp only [f]; split <;> (next h => first | rfl | (have hne := congrArg Fin.val (hj.symm.trans h); simp at hne))
      rw [fi, fj] at hij; exact congrArg Subtype.val (e1.injective (Subtype.ext hij))
    · have fi : f i = (e2 ⟨i, hS2_b i hi⟩).1 := by
        dsimp only [f]; split <;> (next h => first | rfl | (have hne := congrArg Fin.val (hi.symm.trans h); simp at hne))
      have fj : f j = (e2 ⟨j, hS2_b j hj⟩).1 := by
        dsimp only [f]; split <;> (next h => first | rfl | (have hne := congrArg Fin.val (hj.symm.trans h); simp at hne))
      rw [fi, fj] at hij; exact congrArg Subtype.val (e2.injective (Subtype.ext hij))
    · have fi : f i = (e3 ⟨i, hS3_b i hi⟩).1 := by
        dsimp only [f]; split <;> (next h => first | rfl | (have hne := congrArg Fin.val (hi.symm.trans h); simp at hne))
      have fj : f j = (e3 ⟨j, hS3_b j hj⟩).1 := by
        dsimp only [f]; split <;> (next h => first | rfl | (have hne := congrArg Fin.val (hj.symm.trans h); simp at hne))
      rw [fi, fj] at hij; exact congrArg Subtype.val (e3.injective (Subtype.ext hij))
  have hf_inj : Function.Injective f := by
    intro i j hij
    have hb_eq : bucket i = bucket j := by
      have hhalf : i.val < 4 ↔ j.val < 4 := by rw [← hf_half i, hij, hf_half j]
      have hB : (i.val = 0 ∨ i.val = 1 ∨ i.val = 4 ∨ i.val = 5) ↔
          (j.val = 0 ∨ j.val = 1 ∨ j.val = 4 ∨ j.val = 5) := by rw [← hf_B i, hij, hf_B j]
      apply Fin.ext; simp only [bucket]; omega
    exact hf_eq_of_bucket (bucket i) i j rfl hb_eq.symm hij
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj), hf_half, hf_B⟩

private lemma pairSwapPerm (s0 s1 s2 s3 : Bool) :
    ∃ σ : Equiv.Perm (Fin 8),
      σ.symm = σ ∧
      (∀ i : Fin 8, (σ i).val =
        if i.val < 2 then (if s0 then i.val ^^^ 1 else i.val)
        else if i.val < 4 then (if s1 then i.val ^^^ 1 else i.val)
        else if i.val < 6 then (if s2 then i.val ^^^ 1 else i.val)
        else (if s3 then i.val ^^^ 1 else i.val)) := by
  let fn : Fin 8 → Fin 8 := fun i =>
    ⟨if i.val < 2 then (if s0 then i.val ^^^ 1 else i.val)
     else if i.val < 4 then (if s1 then i.val ^^^ 1 else i.val)
     else if i.val < 6 then (if s2 then i.val ^^^ 1 else i.val)
     else (if s3 then i.val ^^^ 1 else i.val), by
      fin_cases i <;> cases s0 <;> cases s1 <;> cases s2 <;> cases s3 <;> decide⟩
  have hinv : Function.Involutive fn := by
    intro i; fin_cases i <;> cases s0 <;> cases s1 <;> cases s2 <;> cases s3 <;> decide
  let σ : Equiv.Perm (Fin 8) := Equiv.ofBijective fn hinv.bijective
  have hsymm : σ.symm = σ := by
    refine Equiv.ext fun j => ?_
    apply σ.injective
    rw [Equiv.apply_symm_apply]
    exact (hinv j).symm
  exact ⟨σ, hsymm, fun i => rfl⟩

private lemma hpair_lt (k : Fin 8) (b0 b1 b2 b3 : Bool) :
    (if k.val < 2 then (if b0 then k.val ^^^ 1 else k.val)
     else if k.val < 4 then (if b1 then k.val ^^^ 1 else k.val)
     else if k.val < 6 then (if b2 then k.val ^^^ 1 else k.val)
     else (if b3 then k.val ^^^ 1 else k.val)) < 8 := by
  fin_cases k <;> cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide

private lemma hpair_eval (k : Fin 8) (b0 b1 b2 b3 : Bool) :
    h8W3 ⟨if k.val < 2 then (if b0 then k.val ^^^ 1 else k.val)
          else if k.val < 4 then (if b1 then k.val ^^^ 1 else k.val)
          else if k.val < 6 then (if b2 then k.val ^^^ 1 else k.val)
          else (if b3 then k.val ^^^ 1 else k.val), hpair_lt k b0 b1 b2 b3⟩ =
    if k.val < 2 then (if k.val % 2 = 0 then (if b0 then 0 else 1) else (if b0 then 1 else 0))
    else if k.val < 4 then (if k.val % 2 = 0 then (if b1 then 0 else 1) else (if b1 then 1 else 0))
    else if k.val < 6 then (if k.val % 2 = 0 then (if b2 then 0 else 1) else (if b2 then 1 else 0))
    else (if k.val % 2 = 0 then (if b3 then 0 else 1) else (if b3 then 1 else 0)) := by
  fin_cases k <;> cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide

private def h8P0 : Finset (Fin 8) := {⟨0, by omega⟩, ⟨1, by omega⟩}
private def h8P1 : Finset (Fin 8) := {⟨2, by omega⟩, ⟨3, by omega⟩}
private def h8P2 : Finset (Fin 8) := {⟨4, by omega⟩, ⟨5, by omega⟩}
private def h8P3 : Finset (Fin 8) := {⟨6, by omega⟩, ⟨7, by omega⟩}
private def h8W12c : Fin 8 → ZMod 2 := h8W1 + h8W2 + allOnes 8
private def h8Span2 : Finset (Fin 8 → ZMod 2) :=
  {0, allOnes 8, h8W1, h8W1 + allOnes 8, h8W2, h8W2 + allOnes 8, h8W1 + h8W2, h8W12c}

private lemma h8_pair_facts :
    h8Span2.card ≤ 8 ∧
    hammingWeight h8W2 = 4 ∧
    hammingWeight h8W12c = 4 ∧
    binSupp h8W1 = h8P0 ∪ h8P1 ∧
    binSupp h8W2 = h8P0 ∪ h8P2 ∧
    binSupp h8W12c = h8P0 ∪ h8P3 ∧
    (Finset.univ : Finset (Fin 8)) = (h8P0 ∪ h8P1) ∪ (h8P2 ∪ h8P3) ∧
    Disjoint h8P0 h8P1 ∧ Disjoint h8P0 h8P2 ∧ Disjoint h8P0 h8P3 ∧
    Disjoint h8P2 h8P3 ∧ Disjoint (h8P0 ∪ h8P1) (h8P2 ∪ h8P3) := by
  decide +kernel

/-- **Theorem 4 (Uniqueness of `[8, 4, 4]` Extended Hamming Code `H_8`, `CRY-389` Part 3):**
1. `H_8` is Type II (doubly-even self-dual) of size `16` with exact weight counts `1` (wt 0),
   `14` (wt 4), `1` (wt 8).
2. **Universal uniqueness up to coordinate permutation:** EVERY Type II binary linear code
   `C ⊆ F_2^8` is permutation-equivalent to `H_8` (`∃ σ ∈ S_8, permCode σ C = H_8`). -/
theorem H8_is_typeII_and_unique_up_to_perm :
    IsTypeII H8 ∧
    (Finset.univ.filter (fun x : Fin 8 → ZMod 2 => x ∈ H8)).card = 16 ∧
    (Finset.univ.filter (fun x : Fin 8 → ZMod 2 => x ∈ H8 ∧ hammingWeight x = 0)).card = 1 ∧
    (Finset.univ.filter (fun x : Fin 8 → ZMod 2 => x ∈ H8 ∧ hammingWeight x = 4)).card = 14 ∧
    (Finset.univ.filter (fun x : Fin 8 → ZMod 2 => x ∈ H8 ∧ hammingWeight x = 8)).card = 1 ∧
    (∀ C : Submodule (ZMod 2) (Fin 8 → ZMod 2), IsTypeII C →
      ∃ σ : Equiv.Perm (Fin 8), permCode σ C = H8) := by
  have hcnt := H8_weight_counts
  refine ⟨H8_isTypeII, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [H8_mem_iff_inH8Bool] using hcnt.1
  · simpa only [H8_mem_iff_inH8Bool] using hcnt.2.1
  · simpa only [H8_mem_iff_inH8Bool] using hcnt.2.2.1
  · simpa only [H8_mem_iff_inH8Bool] using hcnt.2.2.2
  · intro C hC
    classical
    have hperm_comp : ∀ (σA σB : Equiv.Perm (Fin 8)) (M : Submodule (ZMod 2) (Fin 8 → ZMod 2)),
        permCode σB (permCode σA M) = permCode (σB * σA) M := by
      intro σA σB M
      ext x
      change ((x ∘ σB) ∘ σA) ∈ M ↔ (x ∘ (σB * σA)) ∈ M
      rfl
    -- Step 1: pick w1 ∈ C \ {0, allOnes 8} and permute supp(w1) to {0,1,2,3}
    have hcardC := card_of_isTypeII hC
    have hnotSub1 : ¬ (Finset.univ.filter (fun x : Fin 8 → ZMod 2 => x ∈ C) ⊆ {0, allOnes 8}) := by
      intro hsub
      have := Finset.card_le_card hsub
      have h2 : ({0, allOnes 8} : Finset (Fin 8 → ZMod 2)).card ≤ 2 := Finset.card_le_two
      omega
    rw [Finset.not_subset] at hnotSub1
    rcases hnotSub1 with ⟨w1, hw1_mem, hw1_not⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw1_mem
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw1_not
    have hw1_wt : hammingWeight w1 = 4 := weight_four_of_mem_typeII_ne hC hw1_mem hw1_not.1 hw1_not.2
    obtain ⟨σ1, hσ1⟩ := perm_of_subset_card4 (binSupp w1) hw1_wt
    let C1 := permCode σ1.symm C
    have hC1 : IsTypeII C1 := isTypeII_permCode σ1.symm hC
    have hall1_C1 : allOnes 8 ∈ C1 := allOnes_mem_of_isTypeII hC1
    have hw1_C1 : h8W1 ∈ C1 := by
      change (h8W1 ∘ σ1.symm) ∈ C
      have heq : h8W1 ∘ σ1.symm = w1 := by
        ext j
        have hj := hσ1 (σ1.symm j)
        rw [Equiv.apply_symm_apply] at hj
        simp only [Function.comp_apply, binSupp, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        have hh : h8W1 (σ1.symm j) = if (σ1.symm j).val < 4 then 1 else 0 := by
          generalize σ1.symm j = u; fin_cases u <;> decide
        rw [hh]
        by_cases hwj : w1 j = 0
        · rw [hwj]; simp only [hwj, ne_eq, not_true_eq_false, false_iff] at hj; simp [hj]
        · rw [zmod2_eq_one_of_ne_zero hwj]; simp [hj.mp hwj]
      rw [heq]; exact hw1_mem
    -- Step 2: pick w2 ∈ C1 \ {0, h8W1, allOnes 8, h8W1 + allOnes 8}
    have hcardC1 := card_of_isTypeII hC1
    let S1 : Finset (Fin 8 → ZMod 2) := {0, h8W1, allOnes 8, h8W1 + allOnes 8}
    have hnotSub2 : ¬ (Finset.univ.filter (fun x : Fin 8 → ZMod 2 => x ∈ C1) ⊆ S1) := by
      intro hsub
      have hle := Finset.card_le_card hsub
      have hs1 : S1.card ≤ 4 := by
        calc S1.card ≤ ({h8W1, allOnes 8, h8W1 + allOnes 8} : Finset _).card + 1 := Finset.card_insert_le _ _
          _ ≤ ({allOnes 8, h8W1 + allOnes 8} : Finset _).card + 1 + 1 := by linarith [Finset.card_insert_le h8W1 ({allOnes 8, h8W1 + allOnes 8} : Finset _)]
          _ ≤ 2 + 1 + 1 := by linarith [Finset.card_le_two (a := allOnes 8) (b := h8W1 + allOnes 8)]
      omega
    rw [Finset.not_subset] at hnotSub2
    rcases hnotSub2 with ⟨w2, hw2_mem, hw2_not⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw2_mem
    simp only [S1, Finset.mem_insert, Finset.mem_singleton, not_or] at hw2_not
    have hz2_add_self : ∀ u : Fin 8 → ZMod 2, u + u = 0 := fun u => by
      ext i; simp only [Pi.add_apply, Pi.zero_apply]
      have h : ∀ a : ZMod 2, a + a = 0 := by decide
      exact h (u i)
    have hw2_wt : hammingWeight w2 = 4 := weight_four_of_mem_typeII_ne hC1 hw2_mem hw2_not.1 hw2_not.2.2.1
    have hw21_ne0 : w2 + h8W1 ≠ 0 := by
      intro h; apply hw2_not.2.1
      calc w2 = w2 + (h8W1 + h8W1) := by rw [hz2_add_self, add_zero]
        _ = (w2 + h8W1) + h8W1 := by rw [add_assoc]
        _ = h8W1 := by rw [h, zero_add]
    have hw21_ne1 : w2 + h8W1 ≠ allOnes 8 := by
      intro h; apply hw2_not.2.2.2
      calc w2 = (w2 + h8W1) + h8W1 := by rw [add_assoc, hz2_add_self, add_zero]
        _ = h8W1 + allOnes 8 := by rw [h, add_comm]
    have hw21_wt : hammingWeight (w2 + h8W1) = 4 :=
      weight_four_of_mem_typeII_ne hC1 (C1.add_mem hw2_mem hw1_C1) hw21_ne0 hw21_ne1
    have hw1_std_wt : hammingWeight h8W1 = 4 := by decide
    have hinter2 : (binSupp w2 ∩ binSupp h8W1).card = 2 :=
      weight4_inter_card_eq_two hw2_wt hw1_std_wt hw21_wt
    have hsuppW1 : binSupp h8W1 = Finset.univ.filter (fun i : Fin 8 => i.val < 4) := by decide
    have hlo2 : (binSupp w2 ∩ Finset.univ.filter (fun i : Fin 8 => i.val < 4)).card = 2 := by
      rwa [← hsuppW1]
    have hhi2 : (binSupp w2 ∩ Finset.univ.filter (fun i : Fin 8 => 4 ≤ i.val)).card = 2 := by
      have hunion : binSupp w2 =
          (binSupp w2 ∩ Finset.univ.filter (fun i : Fin 8 => i.val < 4)) ∪
          (binSupp w2 ∩ Finset.univ.filter (fun i : Fin 8 => 4 ≤ i.val)) := by
        ext i
        simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hi : i.val < 4
        · simp [hi]
        · have hge : 4 ≤ i.val := by omega
          simp [hi, hge]
      have hdisj : Disjoint
          (binSupp w2 ∩ Finset.univ.filter (fun i : Fin 8 => i.val < 4))
          (binSupp w2 ∩ Finset.univ.filter (fun i : Fin 8 => 4 ≤ i.val)) := by
        refine Finset.disjoint_left.mpr fun i ha hb => ?_
        simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb; omega
      have hc : (binSupp w2).card = 4 := hw2_wt
      rw [hunion, Finset.card_union_of_disjoint hdisj] at hc
      omega
    obtain ⟨σ2, hσ2_half, hσ2_B⟩ := perm_split_halves (binSupp w2) hlo2 hhi2
    let C2 := permCode σ2.symm C1
    have hC2 : IsTypeII C2 := isTypeII_permCode σ2.symm hC1
    have hall1_C2 : allOnes 8 ∈ C2 := allOnes_mem_of_isTypeII hC2
    have hw1_C2 : h8W1 ∈ C2 := by
      change (h8W1 ∘ σ2.symm) ∈ C1
      have heq : h8W1 ∘ σ2.symm = h8W1 := by
        ext j
        have hj := hσ2_half (σ2.symm j)
        rw [Equiv.apply_symm_apply] at hj
        simp only [Function.comp_apply]
        have h1 : h8W1 (σ2.symm j) = if (σ2.symm j).val < 4 then 1 else 0 := by
          generalize σ2.symm j = u; fin_cases u <;> decide
        have h2 : h8W1 j = if j.val < 4 then 1 else 0 := by fin_cases j <;> decide
        rw [h1, h2]; simp [hj]
      rw [heq]; exact hw1_C1
    have hw2_C2 : h8W2 ∈ C2 := by
      change (h8W2 ∘ σ2.symm) ∈ C1
      have heq : h8W2 ∘ σ2.symm = w2 := by
        ext j
        have hj := hσ2_B (σ2.symm j)
        rw [Equiv.apply_symm_apply] at hj
        simp only [Function.comp_apply, binSupp, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        have hh : h8W2 (σ2.symm j) = if (σ2.symm j).val = 0 ∨ (σ2.symm j).val = 1 ∨
            (σ2.symm j).val = 4 ∨ (σ2.symm j).val = 5 then 1 else 0 := by
          generalize σ2.symm j = u; fin_cases u <;> decide
        rw [hh]
        by_cases hcond : (σ2.symm j).val = 0 ∨ (σ2.symm j).val = 1 ∨
            (σ2.symm j).val = 4 ∨ (σ2.symm j).val = 5
        · rw [ite_eq_left_iff.mpr (fun h => (h hcond).elim)]
          exact (zmod2_eq_one_of_ne_zero (hj.mpr hcond)).symm
        · rw [ite_eq_right_iff.mpr (fun h => (hcond h).elim)]
          by_contra hne
          exact hcond (hj.mp (Ne.symm hne))
      rw [heq]; exact hw2_mem
    -- Step 3: pick w3 ∈ C2 outside the 8-element span {h8W1, h8W2, allOnes 8}
    have hcardC2 := card_of_isTypeII hC2
    have hpf := h8_pair_facts
    have hnotSub3 : ¬ (Finset.univ.filter (fun x : Fin 8 → ZMod 2 => x ∈ C2) ⊆ h8Span2) := by
      intro hsub
      have hle := Finset.card_le_card hsub
      have hs2 : h8Span2.card ≤ 8 := hpf.1
      omega
    rw [Finset.not_subset] at hnotSub3
    rcases hnotSub3 with ⟨w3, hw3_mem, hw3_not⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw3_mem
    simp only [h8Span2, Finset.mem_insert, Finset.mem_singleton, not_or] at hw3_not
    have hne_pair : ∀ u : Fin 8 → ZMod 2, u ∈ C2 → w3 ≠ u → w3 ≠ u + allOnes 8 →
        hammingWeight (w3 + u) = 4 := by
      intro u hu hnu hnu1
      refine weight_four_of_mem_typeII_ne hC2 (C2.add_mem hw3_mem hu) ?_ ?_
      · intro h; apply hnu
        calc w3 = (w3 + u) + u := by rw [add_assoc, hz2_add_self, add_zero]
          _ = u := by rw [h, zero_add]
      · intro h; apply hnu1
        calc w3 = (w3 + u) + u := by rw [add_assoc, hz2_add_self, add_zero]
          _ = u + allOnes 8 := by rw [h, add_comm]
    have hw3_wt : hammingWeight w3 = 4 := weight_four_of_mem_typeII_ne hC2 hw3_mem hw3_not.1 hw3_not.2.1
    have hw3_w1 : hammingWeight (w3 + h8W1) = 4 :=
      hne_pair h8W1 hw1_C2 hw3_not.2.2.1 hw3_not.2.2.2.1
    have hw3_w2 : hammingWeight (w3 + h8W2) = 4 :=
      hne_pair h8W2 hw2_C2 hw3_not.2.2.2.2.1 hw3_not.2.2.2.2.2.1
    have hw12c_C2 : h8W12c ∈ C2 := C2.add_mem (C2.add_mem hw1_C2 hw2_C2) hall1_C2
    have hw12c_add : h8W12c + allOnes 8 = h8W1 + h8W2 := by
      dsimp only [h8W12c]; rw [add_assoc, hz2_add_self, add_zero]
    have hw3_w12c : hammingWeight (w3 + h8W12c) = 4 :=
      hne_pair h8W12c hw12c_C2 hw3_not.2.2.2.2.2.2.2 (by rw [hw12c_add]; exact hw3_not.2.2.2.2.2.2.1)
    have hw2_std_wt : hammingWeight h8W2 = 4 := hpf.2.1
    have hw12c_wt : hammingWeight h8W12c = 4 := hpf.2.2.1
    have hi1 : (binSupp w3 ∩ binSupp h8W1).card = 2 := weight4_inter_card_eq_two hw3_wt hw1_std_wt hw3_w1
    have hi2 : (binSupp w3 ∩ binSupp h8W2).card = 2 := weight4_inter_card_eq_two hw3_wt hw2_std_wt hw3_w2
    have hi3 : (binSupp w3 ∩ binSupp h8W12c).card = 2 := weight4_inter_card_eq_two hw3_wt hw12c_wt hw3_w12c
    have hP01 : binSupp h8W1 = h8P0 ∪ h8P1 := hpf.2.2.2.1
    have hP02 : binSupp h8W2 = h8P0 ∪ h8P2 := hpf.2.2.2.2.1
    have hP03 : binSupp h8W12c = h8P0 ∪ h8P3 := hpf.2.2.2.2.2.1
    have hPall : (Finset.univ : Finset (Fin 8)) = (h8P0 ∪ h8P1) ∪ (h8P2 ∪ h8P3) := hpf.2.2.2.2.2.2.1
    have h_add_pair : ∀ A B : Finset (Fin 8), Disjoint A B →
        (binSupp w3 ∩ (A ∪ B)).card = (binSupp w3 ∩ A).card + (binSupp w3 ∩ B).card := by
      intro A B hAB
      rw [Finset.inter_union_distrib_left, Finset.card_union_of_disjoint]
      exact Finset.disjoint_left.mpr fun x hx hy =>
        Finset.disjoint_left.mp hAB (Finset.mem_inter.mp hx).2 (Finset.mem_inter.mp hy).2
    have hd01 : Disjoint h8P0 h8P1 := hpf.2.2.2.2.2.2.2.1
    have hd02 : Disjoint h8P0 h8P2 := hpf.2.2.2.2.2.2.2.2.1
    have hd03 : Disjoint h8P0 h8P3 := hpf.2.2.2.2.2.2.2.2.2.1
    have hd23 : Disjoint h8P2 h8P3 := hpf.2.2.2.2.2.2.2.2.2.2.1
    have hd0123 : Disjoint (h8P0 ∪ h8P1) (h8P2 ∪ h8P3) := hpf.2.2.2.2.2.2.2.2.2.2.2
    have heq1 : (binSupp w3 ∩ h8P0).card + (binSupp w3 ∩ h8P1).card = 2 := by
      rw [← h_add_pair h8P0 h8P1 hd01, ← hP01]; exact hi1
    have heq2 : (binSupp w3 ∩ h8P0).card + (binSupp w3 ∩ h8P2).card = 2 := by
      rw [← h_add_pair h8P0 h8P2 hd02, ← hP02]; exact hi2
    have heq3 : (binSupp w3 ∩ h8P0).card + (binSupp w3 ∩ h8P3).card = 2 := by
      rw [← h_add_pair h8P0 h8P3 hd03, ← hP03]; exact hi3
    have heqall : (binSupp w3 ∩ h8P0).card + (binSupp w3 ∩ h8P1).card +
        ((binSupp w3 ∩ h8P2).card + (binSupp w3 ∩ h8P3).card) = 4 := by
      rw [← h_add_pair h8P0 h8P1 hd01, ← h_add_pair h8P2 h8P3 hd23, ← h_add_pair (h8P0 ∪ h8P1) (h8P2 ∪ h8P3) hd0123,
        ← hPall, Finset.inter_univ]
      exact hw3_wt
    have hp0 : (binSupp w3 ∩ h8P0).card = 1 := by omega
    have hp1 : (binSupp w3 ∩ h8P1).card = 1 := by omega
    have hp2 : (binSupp w3 ∩ h8P2).card = 1 := by omega
    have hp3 : (binSupp w3 ∩ h8P3).card = 1 := by omega
    have hpair_xor : ∀ (a b : Fin 8), a ≠ b → (binSupp w3 ∩ {a, b}).card = 1 →
        (w3 a = 1 ∧ w3 b = 0) ∨ (w3 a = 0 ∧ w3 b = 1) := by
      intro a b hab hc
      have hz2 : ∀ v : ZMod 2, v = 0 ∨ v = 1 := by decide
      have ha := hz2 (w3 a)
      have hb := hz2 (w3 b)
      rcases ha with ha0 | ha1 <;> rcases hb with hb0 | hb1
      · exfalso
        have hemp : binSupp w3 ∩ {a, b} = ∅ := by
          ext x; simp only [binSupp, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
          intro hne hx; rcases hx with rfl | rfl <;> exact hne ‹_›
        rw [hemp] at hc; simp at hc
      · exact Or.inr ⟨ha0, hb1⟩
      · exact Or.inl ⟨ha1, hb0⟩
      · exfalso
        have h1ne0 : (1 : ZMod 2) ≠ 0 := by decide
        have hfull : binSupp w3 ∩ {a, b} = {a, b} := by
          ext x; simp only [binSupp, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_insert, Finset.mem_singleton, and_iff_right_iff_imp]
          intro hx; rcases hx with rfl | rfl <;> simp [ha1, hb1, h1ne0]
        rw [hfull, Finset.card_pair hab] at hc; omega
    have h01 := hpair_xor ⟨0, by omega⟩ ⟨1, by omega⟩ (fun h => by have := congrArg Fin.val h; norm_num at this) hp0
    have h23 := hpair_xor ⟨2, by omega⟩ ⟨3, by omega⟩ (fun h => by have := congrArg Fin.val h; norm_num at this) hp1
    have h45 := hpair_xor ⟨4, by omega⟩ ⟨5, by omega⟩ (fun h => by have := congrArg Fin.val h; norm_num at this) hp2
    have h67 := hpair_xor ⟨6, by omega⟩ ⟨7, by omega⟩ (fun h => by have := congrArg Fin.val h; norm_num at this) hp3
    -- Step 4: swap inside each pair {2k, 2k+1} so w3 becomes h8W3 while h8W1, h8W2 stay fixed
    let s0 : Bool := decide (w3 ⟨0, by omega⟩ = 0)
    let s1 : Bool := decide (w3 ⟨2, by omega⟩ = 0)
    let s2 : Bool := decide (w3 ⟨4, by omega⟩ = 0)
    let s3 : Bool := decide (w3 ⟨6, by omega⟩ = 0)
    obtain ⟨σ3, hσ3_inv, hσ3⟩ := pairSwapPerm s0 s1 s2 s3
    let C3 := permCode σ3.symm C2
    have hC3 : IsTypeII C3 := isTypeII_permCode σ3.symm hC2
    have hall1_C3 : allOnes 8 ∈ C3 := allOnes_mem_of_isTypeII hC3
    have hw1_C3 : h8W1 ∈ C3 := by
      change (h8W1 ∘ σ3.symm) ∈ C2
      have heq : h8W1 ∘ σ3.symm = h8W1 := by
        rw [hσ3_inv]; ext j; simp only [Function.comp_apply]
        have hj := hσ3 j
        have hval : ∀ a b : Fin 8, (a.val < 4 ↔ b.val < 4) → h8W1 a = h8W1 b := by
          intro a b; fin_cases a <;> fin_cases b <;> decide
        apply hval; rw [hj]
        have hchk : ∀ (k : Fin 8) (b0 b1 b2 b3 : Bool),
            (if k.val < 2 then if b0 then k.val ^^^ 1 else k.val
             else if k.val < 4 then if b1 then k.val ^^^ 1 else k.val
             else if k.val < 6 then if b2 then k.val ^^^ 1 else k.val
             else if b3 then k.val ^^^ 1 else k.val) < 4 ↔ k.val < 4 := by
          decide
        exact hchk j s0 s1 s2 s3
      rw [heq]; exact hw1_C2
    have hw2_C3 : h8W2 ∈ C3 := by
      change (h8W2 ∘ σ3.symm) ∈ C2
      have heq : h8W2 ∘ σ3.symm = h8W2 := by
        rw [hσ3_inv]; ext j; simp only [Function.comp_apply]
        have hj := hσ3 j
        have hval : ∀ a b : Fin 8, a.val / 2 = b.val / 2 → h8W2 a = h8W2 b := by
          intro a b; fin_cases a <;> fin_cases b <;> decide
        apply hval; rw [hj]
        have hchk : ∀ (k : Fin 8) (b0 b1 b2 b3 : Bool),
            (if k.val < 2 then if b0 then k.val ^^^ 1 else k.val
             else if k.val < 4 then if b1 then k.val ^^^ 1 else k.val
             else if k.val < 6 then if b2 then k.val ^^^ 1 else k.val
             else if b3 then k.val ^^^ 1 else k.val) / 2 = k.val / 2 := by
          decide
        exact hchk j s0 s1 s2 s3
      rw [heq]; exact hw2_C2
    have hw3_C3 : h8W3 ∈ C3 := by
      change (h8W3 ∘ σ3.symm) ∈ C2
      have h1ne0 : (1 : ZMod 2) ≠ 0 := by decide
      have heq : h8W3 ∘ σ3.symm = w3 := by
        rw [hσ3_inv]; ext j; simp only [Function.comp_apply]
        have hj_eq : σ3 j = ⟨if j.val < 2 then (if s0 then j.val ^^^ 1 else j.val)
              else if j.val < 4 then (if s1 then j.val ^^^ 1 else j.val)
              else if j.val < 6 then (if s2 then j.val ^^^ 1 else j.val)
              else (if s3 then j.val ^^^ 1 else j.val), hpair_lt j s0 s1 s2 s3⟩ :=
          Fin.ext (hσ3 j)
        rw [hj_eq, hpair_eval]
        fin_cases j
        · rcases h01 with ⟨ha, _⟩ | ⟨ha, _⟩
          · have hs : s0 = false := decide_eq_false (by rw [ha]; exact h1ne0)
            change (if s0 then (0 : ZMod 2) else 1) = w3 ⟨0, by omega⟩; rw [hs, ha]; rfl
          · have hs : s0 = true := decide_eq_true ha
            change (if s0 then (0 : ZMod 2) else 1) = w3 ⟨0, by omega⟩; rw [hs, ha]; rfl
        · rcases h01 with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · have hs : s0 = false := decide_eq_false (by rw [ha]; exact h1ne0)
            change (if s0 then (1 : ZMod 2) else 0) = w3 ⟨1, by omega⟩; rw [hs, hb]; rfl
          · have hs : s0 = true := decide_eq_true ha
            change (if s0 then (1 : ZMod 2) else 0) = w3 ⟨1, by omega⟩; rw [hs, hb]; rfl
        · rcases h23 with ⟨ha, _⟩ | ⟨ha, _⟩
          · have hs : s1 = false := decide_eq_false (by rw [ha]; exact h1ne0)
            change (if s1 then (0 : ZMod 2) else 1) = w3 ⟨2, by omega⟩; rw [hs, ha]; rfl
          · have hs : s1 = true := decide_eq_true ha
            change (if s1 then (0 : ZMod 2) else 1) = w3 ⟨2, by omega⟩; rw [hs, ha]; rfl
        · rcases h23 with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · have hs : s1 = false := decide_eq_false (by rw [ha]; exact h1ne0)
            change (if s1 then (1 : ZMod 2) else 0) = w3 ⟨3, by omega⟩; rw [hs, hb]; rfl
          · have hs : s1 = true := decide_eq_true ha
            change (if s1 then (1 : ZMod 2) else 0) = w3 ⟨3, by omega⟩; rw [hs, hb]; rfl
        · rcases h45 with ⟨ha, _⟩ | ⟨ha, _⟩
          · have hs : s2 = false := decide_eq_false (by rw [ha]; exact h1ne0)
            change (if s2 then (0 : ZMod 2) else 1) = w3 ⟨4, by omega⟩; rw [hs, ha]; rfl
          · have hs : s2 = true := decide_eq_true ha
            change (if s2 then (0 : ZMod 2) else 1) = w3 ⟨4, by omega⟩; rw [hs, ha]; rfl
        · rcases h45 with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · have hs : s2 = false := decide_eq_false (by rw [ha]; exact h1ne0)
            change (if s2 then (1 : ZMod 2) else 0) = w3 ⟨5, by omega⟩; rw [hs, hb]; rfl
          · have hs : s2 = true := decide_eq_true ha
            change (if s2 then (1 : ZMod 2) else 0) = w3 ⟨5, by omega⟩; rw [hs, hb]; rfl
        · rcases h67 with ⟨ha, _⟩ | ⟨ha, _⟩
          · have hs : s3 = false := decide_eq_false (by rw [ha]; exact h1ne0)
            change (if s3 then (0 : ZMod 2) else 1) = w3 ⟨6, by omega⟩; rw [hs, ha]; rfl
          · have hs : s3 = true := decide_eq_true ha
            change (if s3 then (0 : ZMod 2) else 1) = w3 ⟨6, by omega⟩; rw [hs, ha]; rfl
        · rcases h67 with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · have hs : s3 = false := decide_eq_false (by rw [ha]; exact h1ne0)
            change (if s3 then (1 : ZMod 2) else 0) = w3 ⟨7, by omega⟩; rw [hs, hb]; rfl
          · have hs : s3 = true := decide_eq_true ha
            change (if s3 then (1 : ZMod 2) else 0) = w3 ⟨7, by omega⟩; rw [hs, hb]; rfl
      rw [heq]; exact hw3_mem
    -- Step 5: H8 ≤ C3 and both have card 16 => C3 = H8!
    have hle : H8 ≤ C3 := by
      unfold H8
      rw [Submodule.span_le]
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact hw1_C3
      · exact hw2_C3
      · exact hw3_C3
      · exact hall1_C3
    have hcardC3 := card_of_isTypeII hC3
    have hcardH8 := card_of_isTypeII H8_isTypeII
    have hfilt_eq : Finset.univ.filter (fun x : Fin 8 → ZMod 2 => x ∈ H8) =
        Finset.univ.filter (fun x : Fin 8 → ZMod 2 => x ∈ C3) := by
      refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) (by omega)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact hle hx
    refine ⟨(σ3.symm * σ2.symm) * σ1.symm, ?_⟩
    have hC3_eq : permCode ((σ3.symm * σ2.symm) * σ1.symm) C = C3 := by
      dsimp only [C3, C2, C1]
      rw [hperm_comp, hperm_comp]
    rw [hC3_eq]
    ext x
    have hmem := Finset.ext_iff.mp hfilt_eq x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    exact hmem.symm

/-! ## §4 Exact Construction-A Bridge `L(H_8) -> E_8` (`CRY-389` Part 3) -/

/-- Membership in the Construction-A scaled integer lattice `L(H_8) = {x ∈ ℤ^8 : x mod 2 ∈ H_8}`. -/
def inLH8 (x : Fin 8 → ℤ) : Prop :=
  (fun i => (x i : ZMod 2)) ∈ H8

/-- Explicit 8 simple roots inside `L(H_8)` whose scaled Gram matrix `(1/2)(b_i · b_j)` equals
Bourbaki `cartanCN 8` (`E_8`) entry-by-entry. -/
def e8BasisInLH8 : Fin 8 → (Fin 8 → ℤ)
  | ⟨0, _⟩ => ![2, 0, 0, 0, 0, 0, 0, 0]
  | ⟨1, _⟩ => ![0, -2, 0, 0, 0, 0, 0, 0]
  | ⟨2, _⟩ => ![-1, 0, 0, -1, 0, -1, -1, 0]
  | ⟨3, _⟩ => ![0, 1, 0, 1, 0, 1, 0, -1]
  | ⟨4, _⟩ => ![0, 0, 0, 0, 0, 0, 0, 2]
  | ⟨5, _⟩ => ![0, 0, 0, 0, -1, -1, 1, -1]
  | ⟨6, _⟩ => ![0, 0, 0, 0, 2, 0, 0, 0]
  | ⟨7, _⟩ => ![0, 0, -1, -1, -1, 1, 0, 0]

/-- Explicit `Finset` of all `240` minimal norm-2 roots of `L(H_8)` (`16` of type `(±2, 0^7)` plus
`224` of type `((±1)^4, 0^4)` above the `14` weight-4 words of `H_8`). -/
def rootsType1LH8 : Finset (Fin 8 → ℤ) :=
  (Finset.univ : Finset (Fin 8 × Bool)).image fun p =>
    fun j => if j = p.1 then (if p.2 then 2 else -2) else 0

def rootsType2LH8 : Finset (Fin 8 → ℤ) :=
  ((Finset.univ.filter fun m : Fin 16 => hammingWeight (h8GenWord m) = 4) ×ˢ
    (Finset.univ : Finset (Fin 16))).image fun p =>
    fun j =>
      if h8GenWord p.1 j = 0 then 0
      else
        let rank := (Finset.univ.filter fun i : Fin 8 => i.val < j.val ∧ h8GenWord p.1 i ≠ 0).card
        if p.2.val.testBit rank then 1 else -1

def rootsLH8 : Finset (Fin 8 → ℤ) := rootsType1LH8 ∪ rootsType2LH8

private lemma rootsLH8_card_exact :
    rootsType1LH8.card = 16 ∧ rootsType2LH8.card = 224 ∧ rootsLH8.card = 240 := by
  decide +kernel

/-- **Theorem 5 (Exact Construction-A Bridge `L(H_8) -> E_8`, `CRY-389` Part 3):**
1. **Integrality:** For EVERY `x, y ∈ L(H_8)`, `2 ∣ ∑ i, x i * y i`.
2. **Evenness:** For EVERY `x ∈ L(H_8)`, `4 ∣ ∑ i, (x i)^2`.
3. **Exact `E_8` Cartan match:** All `8` basis vectors `e8BasisInLH8` lie in `L(H_8)` and
   satisfy `∑ k, b_i k * b_j k = 2 * cartanCN 8 i j` for all `i, j : Fin 8`.
4. **Exact `240` minimal norm-2 roots (`16 + 224`) over ALL of `ℤ^8`:**
   `rootsLH8.card = 240` (`16` of type `(±2, 0^7)` + `224` of type `((±1)^4, 0^4)`) AND
   for EVERY `x : Fin 8 → ℤ`, `x ∈ rootsLH8 ↔ (inLH8 x ∧ ∑ i, x i ^ 2 = 4)`. -/
theorem L_H8_is_E8_Cartan_and_240_roots :
    (∀ x y : Fin 8 → ℤ, inLH8 x → inLH8 y → 2 ∣ ∑ i : Fin 8, x i * y i) ∧
    (∀ x : Fin 8 → ℤ, inLH8 x → 4 ∣ ∑ i : Fin 8, x i ^ 2) ∧
    (∀ i : Fin 8, inLH8 (e8BasisInLH8 i)) ∧
    (∀ i j : Fin 8, (∑ k : Fin 8, e8BasisInLH8 i k * e8BasisInLH8 j k) = 2 * cartanCN 8 i j) ∧
    rootsType1LH8.card = 16 ∧
    rootsType2LH8.card = 224 ∧
    rootsLH8.card = 240 ∧
    (∀ x : Fin 8 → ℤ, x ∈ rootsLH8 ↔ (inLH8 x ∧ (∑ i : Fin 8, x i ^ 2) = 4)) := by
  have hrc := rootsLH8_card_exact
  refine ⟨?_, ?_, ?_, ?_, hrc.1, hrc.2.1, hrc.2.2, ?_⟩
  · intro x y hx hy
    have h0 : dotZ2 (fun i => (x i : ZMod 2)) (fun i => (y i : ZMod 2)) = 0 :=
      (H8_isTypeII.2 _).mpr hy _ hx
    have hcast : ((∑ i : Fin 8, x i * y i : ℤ) : ZMod 2) = 0 := by
      simpa [dotZ2] using h0
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hcast
  · intro x hx
    have h4wt : 4 ∣ hammingWeight (fun i => (x i : ZMod 2)) := H8_isTypeII.1 _ hx
    have hmod4 : ∀ a : ℤ, a ^ 2 % 4 = if (a : ZMod 2) ≠ 0 then 1 else 0 := by
      intro a
      have h2 : a % 2 = 0 ∨ a % 2 = 1 := Int.emod_two_eq_zero_or_one a
      rcases h2 with h | h
      · have hd : 2 ∣ a := Int.dvd_of_emod_eq_zero h
        rcases hd with ⟨k, rfl⟩
        have hz : ((2 * k : ℤ) : ZMod 2) = 0 := by
          rw [Int.cast_mul]; change (2 : ZMod 2) * _ = 0
          have : (2 : ZMod 2) = 0 := by decide
          rw [this, zero_mul]
        simp only [hz, ne_eq, not_true_eq_false, ↓reduceIte]
        have : (2 * k) ^ 2 = 4 * (k ^ 2) := by ring
        rw [this]; omega
      · have hne : (a : ZMod 2) ≠ 0 := by
          intro hz
          have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd a 2).mp hz
          omega
        simp only [hne, ne_eq, not_false_eq_true, ↓reduceIte]
        have hq : a = 2 * (a / 2) + 1 := by omega
        rw [hq]
        have : (2 * (a / 2) + 1) ^ 2 = 4 * ((a / 2) ^ 2 + (a / 2)) + 1 := by ring
        rw [this]; omega
    have hsum_mod4 : (∑ i : Fin 8, x i ^ 2) % 4 = (hammingWeight (fun i => (x i : ZMod 2)) : ℤ) % 4 := by
      have h1 : (∑ i : Fin 8, x i ^ 2) % 4 = (∑ i : Fin 8, (x i ^ 2 % 4)) % 4 := by
        rw [Finset.sum_int_mod]
      rw [h1]
      have h2 : ∑ i : Fin 8, x i ^ 2 % 4 = (hammingWeight (fun i => (x i : ZMod 2)) : ℤ) := by
        simp_rw [hmod4]
        unfold hammingWeight binSupp
        rw [← Finset.sum_filter]
        simp
      rw [h2]
    rcases h4wt with ⟨k, hk⟩
    apply Int.dvd_of_emod_eq_zero
    rw [hsum_mod4, hk]
    push_cast
    omega
  · intro i
    rw [inLH8, H8_mem_iff_inH8Bool]
    fin_cases i <;> decide +kernel
  · intro i j
    fin_cases i <;> fin_cases j <;> decide +kernel
  · intro x
    constructor
    · intro hx
      have hchk : ∀ v ∈ rootsLH8, inH8Bool (fun i => (v i : ZMod 2)) = true ∧ (∑ i : Fin 8, v i ^ 2) = 4 := by
        decide +kernel
      have ⟨h1, h2⟩ := hchk x hx
      exact ⟨(H8_mem_iff_inH8Bool _).mpr h1, h2⟩
    · rintro ⟨hxH8, hxSum⟩
      have hmod2_eq : ∀ a : ℤ, (a : ZMod 2) = 0 ↔ 2 ∣ a := fun a => ZMod.intCast_zmod_eq_zero_iff_dvd a 2
      have hbound : ∀ i : Fin 8, x i ^ 2 ≤ 4 := fun i => by
        have hle := Finset.single_le_sum (f := fun j : Fin 8 => x j ^ 2)
          (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
        omega
      let w : Fin 8 → ZMod 2 := fun i => (x i : ZMod 2)
      have hwH8 : w ∈ H8 := hxH8
      obtain ⟨m, hm⟩ := (mem_H8_iff_exists_gen w).mp hwH8
      have hwt_all : ∀ m' : Fin 16,
          hammingWeight (h8GenWord m') = 0 ∨ hammingWeight (h8GenWord m') = 4 ∨ hammingWeight (h8GenWord m') = 8 := by
        decide +kernel
      have hwt_cases : hammingWeight w = 0 ∨ hammingWeight w = 4 ∨ hammingWeight w = 8 := by
        rw [← hm]; exact hwt_all m
      have hsq_ge1 : ∀ a : ℤ, a ≠ 0 → 1 ≤ a ^ 2 := fun a ha => by
        rcases lt_or_gt_of_ne ha with h | h <;> nlinarith
      rcases hwt_cases with hw0 | hw4 | hw8
      · -- Type 1: all x i are even, so x i ∈ {-2, 0, 2}, and sum sq = 4 => exactly one ±2
        have heven : ∀ i : Fin 8, 2 ∣ x i := by
          intro i
          rw [← hmod2_eq]
          by_contra hne
          have hpos : 0 < hammingWeight w := Finset.card_pos.mpr ⟨i, by simp [binSupp, w, hne]⟩
          omega
        have hex : ∃ i : Fin 8, x i ≠ 0 := by
          by_contra hall0
          push Not at hall0
          have : ∑ i : Fin 8, x i ^ 2 = 0 := Finset.sum_eq_zero fun i _ => by simp [hall0 i]
          omega
        rcases hex with ⟨i0, hi0⟩
        have hi0_sq : x i0 ^ 2 = 4 := by
          obtain ⟨k, hk⟩ := heven i0
          have hb := hbound i0
          rw [hk] at hb hi0 ⊢
          have hk0 : k ≠ 0 := fun h => hi0 (by simp [h])
          have hk1 : 1 ≤ k ^ 2 := hsq_ge1 k hk0
          nlinarith
        have hrest0 : ∀ j : Fin 8, j ≠ i0 → x j = 0 := by
          intro j hji
          have hsum_rest : ∑ k ∈ Finset.univ.erase i0, x k ^ 2 = 0 := by
            have := Finset.add_sum_erase Finset.univ (fun k : Fin 8 => x k ^ 2) (Finset.mem_univ i0)
            omega
          have hle := Finset.single_le_sum (f := fun k : Fin 8 => x k ^ 2)
            (fun k _ => sq_nonneg (x k)) (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
          have hsq0 : x j ^ 2 = 0 := by nlinarith [sq_nonneg (x j)]
          exact sq_eq_zero_iff.mp hsq0
        have hi0_pm : x i0 = 2 ∨ x i0 = -2 := by
          have : (x i0 - 2) * (x i0 + 2) = 0 := by linarith
          rcases mul_eq_zero.mp this with h | h <;> [left; right] <;> omega
        apply Finset.mem_union_left
        unfold rootsType1LH8
        rw [Finset.mem_image]
        rcases hi0_pm with hp | hn
        · refine ⟨(i0, true), Finset.mem_univ _, ?_⟩
          ext j; by_cases hj : j = i0
          · subst hj; simp [hp]
          · simp [hj, hrest0 j hj]
        · refine ⟨(i0, false), Finset.mem_univ _, ?_⟩
          ext j; by_cases hj : j = i0
          · subst hj; simp [hn]
          · simp [hj, hrest0 j hj]
      · -- Type 2: wt(w) = 4, so the 4 odd entries have x_i^2 >= 1 and sum = 4 => all 4 are ±1 and rest 0
        have hodd_ge1 : ∀ i ∈ binSupp w, 1 ≤ x i ^ 2 := by
          intro i hi
          simp only [binSupp, Finset.mem_filter, Finset.mem_univ, true_and, w] at hi
          have hne0 : x i ≠ 0 := fun h => hi (by simp [h])
          exact hsq_ge1 (x i) hne0
        have hsum_supp : ∑ i ∈ binSupp w, x i ^ 2 ≥ 4 := by
          calc ∑ i ∈ binSupp w, x i ^ 2
              ≥ ∑ _i ∈ binSupp w, (1 : ℤ) := Finset.sum_le_sum hodd_ge1
            _ = (binSupp w).card := by simp
            _ = 4 := by exact_mod_cast hw4
        have hsplit := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin 8 => w i ≠ 0) (fun i => x i ^ 2)).symm
        change (∑ i : Fin 8, x i ^ 2) = (∑ i ∈ binSupp w, x i ^ 2) +
            ∑ i ∈ Finset.univ.filter (fun i : Fin 8 => ¬ w i ≠ 0), x i ^ 2 at hsplit
        have hrest_nonneg : 0 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin 8 => ¬ w i ≠ 0), x i ^ 2 :=
          Finset.sum_nonneg fun i _ => sq_nonneg (x i)
        have hsupp_eq4 : ∑ i ∈ binSupp w, x i ^ 2 = 4 := by omega
        have hrest_eq0 : ∑ i ∈ Finset.univ.filter (fun i : Fin 8 => ¬ w i ≠ 0), x i ^ 2 = 0 := by omega
        have hzero_out : ∀ i : Fin 8, w i = 0 → x i = 0 := by
          intro i hi
          have hmem : i ∈ Finset.univ.filter (fun j : Fin 8 => ¬ w j ≠ 0) := by simp [hi]
          have hle := Finset.single_le_sum (f := fun j : Fin 8 => x j ^ 2) (fun j _ => sq_nonneg (x j)) hmem
          exact sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (x i)])
        have hpm_in : ∀ i : Fin 8, w i ≠ 0 → x i = 1 ∨ x i = -1 := by
          intro i hi
          have hmem : i ∈ binSupp w := by simp [binSupp, hi]
          have hsum_erase := Finset.add_sum_erase (binSupp w) (fun j : Fin 8 => x j ^ 2) hmem
          have hcard3 : ((binSupp w).erase i).card = 3 := by
            rw [Finset.card_erase_of_mem hmem]; unfold hammingWeight at hw4; omega
          have herase_ge : ∑ j ∈ (binSupp w).erase i, x j ^ 2 ≥ 3 := by
            calc ∑ j ∈ (binSupp w).erase i, x j ^ 2
                ≥ ∑ _j ∈ (binSupp w).erase i, (1 : ℤ) := Finset.sum_le_sum fun j hj => hodd_ge1 j (Finset.mem_of_mem_erase hj)
              _ = ((binSupp w).erase i).card := by simp
              _ = 3 := by exact_mod_cast hcard3
          have hsq1 : x i ^ 2 = 1 := by have := hodd_ge1 i hmem; omega
          have : (x i - 1) * (x i + 1) = 0 := by linarith
          rcases mul_eq_zero.mp this with h | h <;> [left; right] <;> omega
        let rankOf : Fin 8 → ℕ := fun j =>
          (Finset.univ.filter fun i : Fin 8 => i.val < j.val ∧ h8GenWord m i ≠ 0).card
        have hrank_lt : ∀ j : Fin 8, h8GenWord m j ≠ 0 → rankOf j < 4 := by
          intro j hj
          have hsub : (Finset.univ.filter fun i : Fin 8 => i.val < j.val ∧ h8GenWord m i ≠ 0) ⊂ binSupp w := by
            rw [Finset.ssubset_iff_of_subset]
            · exact ⟨j, by simp [binSupp, ← hm, hj], by simp⟩
            · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
              simp [binSupp, ← hm, hi.2]
          have hlt := Finset.card_lt_card hsub
          change rankOf j < hammingWeight w at hlt
          omega
        have hrank_inj : ∀ j1 j2 : Fin 8, h8GenWord m j1 ≠ 0 → h8GenWord m j2 ≠ 0 →
            rankOf j1 = rankOf j2 → j1 = j2 := by
          intro j1 j2 h1 h2 heq
          by_contra hne
          have hlt_or : j1.val < j2.val ∨ j2.val < j1.val := by
            have : j1.val ≠ j2.val := fun h => hne (Fin.ext h)
            omega
          rcases hlt_or with hlt | hlt
          · have hsub : (Finset.univ.filter fun i : Fin 8 => i.val < j1.val ∧ h8GenWord m i ≠ 0) ⊂
                (Finset.univ.filter fun i : Fin 8 => i.val < j2.val ∧ h8GenWord m i ≠ 0) := by
              rw [Finset.ssubset_iff_of_subset]
              · exact ⟨j1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, h1⟩, by simp⟩
              · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
                exact ⟨by omega, hi.2⟩
            have := Finset.card_lt_card hsub; change rankOf j1 < rankOf j2 at this; omega
          · have hsub : (Finset.univ.filter fun i : Fin 8 => i.val < j2.val ∧ h8GenWord m i ≠ 0) ⊂
                (Finset.univ.filter fun i : Fin 8 => i.val < j1.val ∧ h8GenWord m i ≠ 0) := by
              rw [Finset.ssubset_iff_of_subset]
              · exact ⟨j2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, h2⟩, by simp⟩
              · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
                exact ⟨by omega, hi.2⟩
            have := Finset.card_lt_card hsub; change rankOf j2 < rankOf j1 at this; omega
        let bBit (r : ℕ) : Bool := decide (∃ j : Fin 8, h8GenWord m j ≠ 0 ∧ rankOf j = r ∧ x j = 1)
        let bits : ℕ :=
          (if bBit 0 then 1 else 0) + (if bBit 1 then 2 else 0) +
          (if bBit 2 then 4 else 0) + (if bBit 3 then 8 else 0)
        have hbits_lt : bits < 16 := by
          dsimp only [bits]; cases bBit 0 <;> cases bBit 1 <;> cases bBit 2 <;> cases bBit 3 <;> decide
        have hbits_test : ∀ r : ℕ, r < 4 → bits.testBit r = bBit r := by
          intro r hr
          dsimp only [bits]
          interval_cases r <;> cases bBit 0 <;> cases bBit 1 <;> cases bBit 2 <;> cases bBit 3 <;> decide
        apply Finset.mem_union_right
        unfold rootsType2LH8
        rw [Finset.mem_image]
        refine ⟨(m, ⟨bits, hbits_lt⟩), ?_, ?_⟩
        · simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
          rwa [hm]
        · ext j
          by_cases hj : h8GenWord m j = 0
          · simp only [hj, ↓reduceIte]
            exact (hzero_out j (by rwa [← hm])).symm
          · simp only [hj, ↓reduceIte]
            change (if bits.testBit (rankOf j) then (1 : ℤ) else -1) = x j
            rw [hbits_test (rankOf j) (hrank_lt j hj)]
            have hpm := hpm_in j (by rwa [← hm])
            by_cases hx1 : x j = 1
            · have hbtrue : bBit (rankOf j) = true := by
                simp only [bBit, decide_eq_true_eq]
                exact ⟨j, hj, rfl, hx1⟩
              simp [hbtrue, hx1]
            · have hxm1 : x j = -1 := by rcases hpm with h | h; exact (hx1 h).elim; exact h
              have hbfalse : bBit (rankOf j) = false := by
                simp only [bBit, decide_eq_false_iff_not, not_exists, not_and]
                intro j' hj' heq hx'
                have hjj' := hrank_inj j' j hj' hj heq
                subst hjj'; exact hx1 hx'
              simp [hbfalse, hxm1]
      · -- wt(w) = 8 impossible since all 8 coordinates odd => sum x_i^2 >= 8 > 4
        have hge8 : ∑ i : Fin 8, x i ^ 2 ≥ 8 := by
          have hall : binSupp w = Finset.univ := Finset.eq_univ_of_card _ (by simpa [hammingWeight] using hw8)
          calc ∑ i : Fin 8, x i ^ 2
              ≥ ∑ _i : Fin 8, (1 : ℤ) := Finset.sum_le_sum fun i _ => by
                have hi : i ∈ binSupp w := by rw [hall]; exact Finset.mem_univ i
                simp only [binSupp, Finset.mem_filter, Finset.mem_univ, true_and, w] at hi
                have hne : x i ≠ 0 := fun h => hi (by simp [h])
                exact hsq_ge1 (x i) hne
            _ = 8 := by simp
        omega

/-! ## §5 `E_{10}` `(3+1)D` `E_6^perp` Complement & `PF16`-Graded `3+5` `Cl(8)` (`CRY-391`) -/

/-- Primitive `ℤ`-basis of `E_6^perp` inside `E_{10}`: `e_7, e_8, e_9` (`A_3 = {8, 9, 10}`) plus
`v_0 = [2, 3, 4, 6, 5, 4, 3, 0, 0, 0]`. -/
def basisE6Perp : Matrix (Fin 4) (Fin 10) ℤ :=
  ![ ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
     ![2, 3, 4, 6, 5, 4, 3, 0, 0, 0] ]

def gramE6Perp : Matrix (Fin 4) (Fin 4) ℤ :=
  basisE6Perp * cartanCN 10 * basisE6Perpᵀ

def L_E6Perp : Matrix (Fin 4) (Fin 4) ℚ :=
  ![ ![1, 0, 0, 0],
     ![-1 / 2, 1, 0, 0],
     ![0, -2 / 3, 1, 0],
     ![-3 / 2, -1, -3 / 4, 1] ]

def D_E6Perp : Fin 4 → ℚ := ![2, 3 / 2, 4 / 3, -3 / 4]

/-- **Theorem 6 (`E_{10}` `(3+1)D` Lorentzian Complement `E_6^perp`, `CRY-391` Mechanism A):**
1. Every row of `basisE6Perp` is strictly orthogonal to Bourbaki `E_6 = {0..5}` under `cartanCN 10`.
2. The first `3` basis vectors are `e_7, e_8, e_9` spanning Euclidean `A_3 = {8, 9, 10}`.
3. The `4 x 4` Gram matrix `gramE6Perp` has exact determinant `-3` and unit-lower-triangular
   congruence `L * diag(2, 3/2, 4/3, -3/4) * Lᵀ = gramE6Perp` (exact `(3+1)D` Lorentzian
   signature `[3, 1, 0]`). -/
theorem E10_E6perp_lorentzian_3plus1 :
    (∀ a : Fin 4, ∀ k : Fin 6, (basisE6Perp * cartanCN 10) a ⟨k.val, by omega⟩ = 0) ∧
    (∀ i j : Fin 3, gramE6Perp ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ = cartanAm 3 i j) ∧
    gramE6Perp.det = -3 ∧
    L_E6Perp * Matrix.diagonal D_E6Perp * L_E6Perpᵀ = gramE6Perp.map (Int.cast : ℤ → ℚ) ∧
    (0 < D_E6Perp 0 ∧ 0 < D_E6Perp 1 ∧ 0 < D_E6Perp 2 ∧ D_E6Perp 3 < 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a k; fin_cases a <;> fin_cases k <;> decide +kernel
  · intro i j; fin_cases i <;> fin_cases j <;> decide +kernel
  · decide +kernel
  · have hG : gramE6Perp = ![![2, -1, 0, -3], ![-1, 2, -1, 0], ![0, -1, 2, 0], ![-3, 0, 0, 6]] := by
      ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
    ext i j
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, Matrix.map_apply,
      Fin.sum_univ_four]
    rw [hG]
    fin_cases i <;> fin_cases j <;> norm_num [L_E6Perp, D_E6Perp]
  · norm_num [D_E6Perp]

/-- Explicit `PF16`-graded `3 + 5` `Cl(8)` monomial basis inside `Weil16`'s `<hatT 0..7>` (`CRY-391`):
`0..2` anticommute with `PF16` (3 spatial), `3..7` commute with `PF16` (5 internal). -/
def cl35Basis : Fin 8 → Matrix (Fin 16) (Fin 16) ℤ
  | ⟨0, _⟩ => hatT 0 * hatT 3 * hatT 4 * hatT 5
  | ⟨1, _⟩ => hatT 0 * hatT 3 * hatT 1 * hatT 5 * hatT 7
  | ⟨2, _⟩ => hatT 0 * hatT 3 * hatT 4 * hatT 6 * hatT 5
  | ⟨3, _⟩ => hatT 0 * hatT 1
  | ⟨4, _⟩ => hatT 0 * hatT 0 * hatT 0 * hatT 3
  | ⟨5, _⟩ => hatT 1 * hatT 2
  | ⟨6, _⟩ => hatT 1 * hatT 2 * hatT 0
  | ⟨7, _⟩ => hatT 0 * hatT 4 * hatT 3

private def cl35Word : Fin 8 → List (Fin 9)
  | ⟨0, _⟩ => [0, 3, 4, 5]
  | ⟨1, _⟩ => [0, 3, 1, 5, 7]
  | ⟨2, _⟩ => [0, 3, 4, 6, 5]
  | ⟨3, _⟩ => [0, 1]
  | ⟨4, _⟩ => [0, 0, 0, 3]
  | ⟨5, _⟩ => [1, 2]
  | ⟨6, _⟩ => [1, 2, 0]
  | ⟨7, _⟩ => [0, 4, 3]

private def cl35L (a : Fin 8) : Mat16L :=
  (cl35Word a).foldl (fun acc k => matMulL acc (hatTL k)) oneL

private lemma toMat16_matMulL (A B : Mat16L) :
    toMat16 (matMulL A B) = toMat16 A * toMat16 B := by
  ext i j
  have hchk := congrFun (congrFun (toR_rawMul ⟨A, 0⟩ ⟨B, 0⟩) i) j
  change toR ⟨matMulL A B, 0⟩ i j = (toR ⟨A, 0⟩ * toR ⟨B, 0⟩) i j at hchk
  rw [toR_zero_exp, toR_zero_exp, toR_zero_exp] at hchk
  simp only [intToR, Matrix.map_apply, Matrix.mul_apply] at hchk
  have hcast : ((toMat16 (matMulL A B) i j : ℤ) : ℝ) = (((toMat16 A * toMat16 B) i j : ℤ) : ℝ) := by
    simpa [Matrix.mul_apply] using hchk
  exact Int.cast_injective hcast

private lemma toMat16_cl35L (a : Fin 8) : toMat16 (cl35L a) = cl35Basis a := by
  fin_cases a <;>
    simp only [cl35L, cl35Word, cl35Basis, List.foldl, toMat16_matMulL, toMat16_oneL,
      toMat16_hatTL, one_mul]

/-- **Theorem 7 (`hatT 6 * hatT 8 = PF16` & `PF16`-Graded `3 + 5` `Cl(8)` Witness, `CRY-391`):**
1. `hatT 6 * hatT 8 = PF16` identically (`PF16 ∈ Alg(blind(5))`).
2. `cl35Basis 0..7` are `8` symmetric integer matrices in `<hatT 0..7>` satisfying
   `{G_a, G_b} = 2 δ_{ab} I_{16}`, with `PF16` anticommuting with `G_0, G_1, G_2` (`3` spatial)
   and commuting with `G_3..G_7` (`5` internal), and `G_0...G_7 = hatT 0 * hatT 3 * hatT 4 * hatT 5 * hatT 6 * hatT 7 ≠ ±PF16`. -/
theorem PF16_eq_hatT6_hatT8_and_3plus5_Cl8 :
    hatT 6 * hatT 8 = PF16 ∧
    (∀ a : Fin 8, (cl35Basis a)ᵀ = cl35Basis a) ∧
    (∀ a b : Fin 8, cl35Basis a * cl35Basis b + cl35Basis b * cl35Basis a =
      if a = b then (2 : ℤ) • (1 : Matrix (Fin 16) (Fin 16) ℤ) else 0) ∧
    (∀ a : Fin 8, PF16 * cl35Basis a = if a.val < 3 then -(cl35Basis a * PF16) else cl35Basis a * PF16) ∧
    cl35Basis 0 * cl35Basis 1 * cl35Basis 2 * cl35Basis 3 *
      cl35Basis 4 * cl35Basis 5 * cl35Basis 6 * cl35Basis 7 =
      hatT 0 * hatT 3 * hatT 4 * hatT 5 * hatT 6 * hatT 7 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← toMat16_hatTL 6, ← toMat16_hatTL 8, ← toMat16_pf16L, ← toMat16_matMulL]
    exact congrArg toMat16 (by decide +kernel : matMulL (hatTL 6) (hatTL 8) = pf16L)
  · intro a
    rw [← toMat16_cl35L a]
    have hT : ∀ A : Mat16L, (toMat16 A)ᵀ = toMat16 (matTransL A) := by
      intro A; ext i j
      have h := congrFun (congrFun (toR_transpose ⟨A, 0⟩) i) j
      simp only [toR_zero_exp, intToR, Matrix.map_apply, Matrix.transpose_apply] at h
      exact Int.cast_injective h.symm
    rw [hT]
    have heq : matTransL (cl35L a) = cl35L a := by fin_cases a <;> decide +kernel
    rw [heq]
  · intro a b
    rw [← toMat16_cl35L a, ← toMat16_cl35L b, ← toMat16_matMulL, ← toMat16_matMulL]
    have hchk : ∀ a b : Fin 8,
        let AB := matMulL (cl35L a) (cl35L b)
        let BA := matMulL (cl35L b) (cl35L a)
        (List.finRange 16).all (fun i => (List.finRange 16).all fun j =>
          ((AB.getD i.val []).getD j.val 0 + (BA.getD i.val []).getD j.val 0) ==
          if a = b then (if i = j then 2 else 0) else 0) = true := by
      decide +kernel
    ext i j
    have h1 := List.all_eq_true.mp (hchk a b) i (List.mem_finRange i)
    have h2 := beq_iff_eq.mp (List.all_eq_true.mp h1 j (List.mem_finRange j))
    split_ifs with hab
    · subst hab
      simp only [↓reduceIte] at h2
      simpa [toMat16, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply] using h2
    · simp only [hab, ↓reduceIte] at h2
      simpa [toMat16, Matrix.add_apply] using h2
  · intro a
    rw [← toMat16_pf16L, ← toMat16_cl35L a, ← toMat16_matMulL, ← toMat16_matMulL]
    have hchk : ∀ a : Fin 8,
        let L := matMulL pf16L (cl35L a)
        let R := matMulL (cl35L a) pf16L
        (List.finRange 16).all (fun i => (List.finRange 16).all fun j =>
          ((L.getD i.val []).getD j.val 0) ==
          if a.val < 3 then -((R.getD i.val []).getD j.val 0)
          else ((R.getD i.val []).getD j.val 0)) = true := by
      decide +kernel
    ext i j
    have h1 := List.all_eq_true.mp (hchk a) i (List.mem_finRange i)
    have h2 := beq_iff_eq.mp (List.all_eq_true.mp h1 j (List.mem_finRange j))
    split_ifs with hlt
    · simp only [hlt, ↓reduceIte] at h2
      simpa [toMat16, Matrix.neg_apply] using h2
    · simp only [hlt, ↓reduceIte] at h2
      simpa [toMat16] using h2
  · rw [← toMat16_cl35L 0, ← toMat16_cl35L 1, ← toMat16_cl35L 2, ← toMat16_cl35L 3,
        ← toMat16_cl35L 4, ← toMat16_cl35L 5, ← toMat16_cl35L 6, ← toMat16_cl35L 7,
        ← toMat16_hatTL 0, ← toMat16_hatTL 3, ← toMat16_hatTL 4, ← toMat16_hatTL 5,
        ← toMat16_hatTL 6, ← toMat16_hatTL 7]
    simp only [← toMat16_matMulL]
    exact congrArg toMat16 (by decide +kernel)

/-! ## §6 Universal Chiral Half-Line Sign Gauge Theorem (`CRY-390`, Hostile Read W) -/

/-- **Theorem 8 (Universal Algebraic Half-Line Sign Gauge for Sole-Mixer Bipartite Walks):**
In ANY associative ring `R` (with `2`-invertible scalar `c`), let `U k := c • (1 + T k)` for
skew-involutions `T k` (`(T m)^2 = -1`) and a grading involution `P` (`P^2 = 1`).
If `m` is the SOLE mixer of `P` in `G ∪ F` (so `P * T m = -(T m * P)` while `P * T k = T k * P`
for all `k ∈ G_left ++ G_right ++ F`) and `T m` commutes with all other factors in its own
half-step `G_left ++ G_right`, then:
  `T m * (U_G * U_F) = (-P) * (U_G * U_F) * P`.
Applying this at site `n = 0` before the chiral shift `S_chiral` is literally the half-line sign
gauge transformation `ψ_n ↦ -ψ_n (n ≥ 1)`, guaranteeing zero scattering (`T = T_free`). -/
theorem sole_mixer_halfline_sign_gauge {R : Type*} [Ring R] {S : Type*} [CommRing S] [Algebra S R]
    {ι : Type*} (c : S) (T : ι → R) (P : R) (m : ι)
    (Gleft Gright F : List ι)
    (hP2 : P * P = 1)
    (hTm2 : T m * T m = -1)
    (hanti : P * T m = -(T m * P))
    (hGl_T : ∀ k ∈ Gleft, T m * T k = T k * T m)
    (hGl_P : ∀ k ∈ Gleft, P * T k = T k * P)
    (hGr_P : ∀ k ∈ Gright, P * T k = T k * P)
    (hF_P : ∀ k ∈ F, P * T k = T k * P) :
    let U : ι → R := fun k => c • (1 + T k)
    let UG : R := (Gleft.map U).prod * U m * (Gright.map U).prod
    let UF : R := (F.map U).prod
    T m * (UG * UF) = (-P) * (UG * UF) * P := by
  intro U UG UF
  have hcomm_list : ∀ (A : R) (L : List ι), (∀ k ∈ L, A * T k = T k * A) →
      A * (L.map U).prod = (L.map U).prod * A := by
    intro A L hL
    induction L with
    | nil => simp
    | cons k ks ih =>
      simp only [List.map_cons, List.prod_cons]
      have hk : A * U k = U k * A := by
        simp only [U, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_add, add_mul, mul_one,
          one_mul, hL k (List.mem_cons_self ..)]
      rw [← mul_assoc, hk, mul_assoc, ih (fun j hj => hL j (List.mem_cons_of_mem k hj)), ← mul_assoc]
  have hTm_Um : T m * U m = (-P) * U m * P := by
    simp only [U, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
    congr 1
    calc T m * (1 + T m) = T m + T m * T m := by rw [mul_add, mul_one]
      _ = T m - 1 := by rw [hTm2, sub_eq_add_neg]
      _ = -(1 - T m) := by abel
      _ = -(P * P - T m * (P * P)) := by rw [hP2, mul_one]
      _ = -(P * P + P * T m * P) := by rw [hanti, neg_mul, sub_eq_add_neg, mul_assoc]
      _ = (-P) * (1 + T m) * P := by rw [neg_mul, mul_add, mul_one, neg_mul, add_mul, mul_assoc]
  have hGlT := hcomm_list (T m) Gleft hGl_T
  have hGlP := hcomm_list P Gleft hGl_P
  have hGrP := hcomm_list P Gright hGr_P
  have hFP := hcomm_list P F hF_P
  calc T m * (UG * UF)
      = (T m * (Gleft.map U).prod) * U m * (Gright.map U).prod * UF := by simp only [UG, mul_assoc]
    _ = (Gleft.map U).prod * (T m * U m) * (Gright.map U).prod * UF := by rw [hGlT]; simp only [mul_assoc]
    _ = (Gleft.map U).prod * ((-P) * U m * P) * (Gright.map U).prod * UF := by rw [hTm_Um]
    _ = -((Gleft.map U).prod * P) * U m * (P * (Gright.map U).prod) * UF := by
          simp only [mul_neg, neg_mul, mul_assoc]
    _ = -(P * (Gleft.map U).prod) * U m * ((Gright.map U).prod * P) * UF := by rw [← hGlP, hGrP]
    _ = (-P) * UG * (P * UF) := by simp only [UG, neg_mul, mul_assoc]
    _ = (-P) * (UG * UF) * P := by simp only [UF]; rw [hFP]; simp only [mul_assoc]

/-- **Theorem 9 (Exact Half-Line Sign Gauge on `16D E_9` AND `32D E_{10}`, `CRY-390` Hostile Read W):**
1. **`16D E_9` (`PF16`, sole mixer `5` in `G_9 = [0, 3, 5, 7]`):**
   `hatT_R 5 * UD9_R = (-PF16_R) * UD9_R * PF16_R`.
2. **`32D E_{10}` (`Z_{32}`, sole mixer `9` in `G_{10} = [0, 3, 5, 7, 9]`):**
   `T32_R 9 * UD10_R = (-Z32_R) * UD10_R * Z32_R`.
3. **`32D E_{10}` (`P_{F32}`, sole mixer `5` in `G_{10} = [0, 3, 5, 7, 9]`):**
   `T32_R 5 * UD10_R = (-PF32_R) * UD10_R * PF32_R`. -/
theorem chiral_halfline_sign_gauge_E9_E10 :
    let U9 : Fin 9 → Matrix (Fin 16) (Fin 16) ℝ := fun k => ((1 : ℝ) / Real.sqrt 2) • (1 + intToR (hatT k))
    let UD9 : Matrix (Fin 16) (Fin 16) ℝ :=
      (U9 0 * U9 3 * U9 5 * U9 7) * (U9 1 * U9 2 * U9 4 * U9 6 * U9 8)
    let U10 : Fin 10 → Matrix (Fin 32) (Fin 32) ℝ := fun k => ((1 : ℝ) / Real.sqrt 2) • (1 + (T32 k).map (Int.cast : ℤ → ℝ))
    let UD10 : Matrix (Fin 32) (Fin 32) ℝ :=
      (U10 0 * U10 3 * U10 5 * U10 7 * U10 9) * (U10 1 * U10 2 * U10 4 * U10 6 * U10 8)
    (intToR (hatT 5) * UD9 = (-intToR PF16) * UD9 * intToR PF16) ∧
    ((T32 9).map (Int.cast : ℤ → ℝ) * UD10 = (-(Z32.map (Int.cast : ℤ → ℝ))) * UD10 * Z32.map (Int.cast : ℤ → ℝ)) ∧
    ((T32 5).map (Int.cast : ℤ → ℝ) * UD10 = (-(PF32.map (Int.cast : ℤ → ℝ))) * UD10 * PF32.map (Int.cast : ℤ → ℝ)) := by
  have hmapR32 : ∀ A B : Matrix (Fin 32) (Fin 32) ℤ,
      A.map (Int.cast : ℤ → ℝ) * B.map Int.cast = (A * B).map Int.cast := fun A B => by
    ext i j; simp [Matrix.mul_apply]
  have hmapOne32 : (1 : Matrix (Fin 32) (Fin 32) ℤ).map (Int.cast : ℤ → ℝ) = 1 := by
    ext i j; simp [Matrix.one_apply]
  have hmapNeg32 : ∀ A : Matrix (Fin 32) (Fin 32) ℤ,
      (-A).map (Int.cast : ℤ → ℝ) = -(A.map Int.cast) := fun A => by
    ext i j; simp
  have hPF16 := PF16_comm_and_sole_mixer
  have hSM := E10_sole_mixers_Z32_PF32_ZP32
  have hT32_edges := T32_skew_sq_and_edges
  have hZ32_sq : Z32 * Z32 = 1 := by
    ext i j
    simp only [Z32, Matrix.mul_apply, Matrix.one_apply, Matrix.of_apply, mul_ite, mul_zero, ite_mul, zero_mul]
    rw [Finset.sum_eq_single i]
    · by_cases hij : i = j
      · subst hij; split_ifs <;> norm_num
      · simp [hij]
    · intro k _ hki; simp [Ne.symm hki]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hZ32_comm := hSM.2.2.2.2.2.1
  have hPF32_comm := hSM.2.2.2.2.2.2.1
  refine ⟨?_, ?_, ?_⟩
  · have hE9 := sole_mixer_halfline_sign_gauge
      (R := Matrix (Fin 16) (Fin 16) ℝ) (S := ℝ)
      ((1 : ℝ) / Real.sqrt 2) (fun k : Fin 9 => intToR (hatT k)) (intToR PF16) 5
      [0, 3] [7] [1, 2, 4, 6, 8]
      (by rw [← intToR_mul, hPF16.1, intToR_one])
      (by rw [← intToR_mul, (hatT_skew_and_sq 5).2, intToR_neg, intToR_one])
      (by rw [← intToR_mul, ← intToR_mul, hPF16.2.2, intToR_neg])
      (by intro k hk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
          rcases hk with rfl | rfl
          · rw [← intToR_mul, ← intToR_mul]; congr 1; have h := hatT_comm_anticomm 5 0; simpa [adj9] using h
          · rw [← intToR_mul, ← intToR_mul]; congr 1; have h := hatT_comm_anticomm 5 3; simpa [adj9] using h)
      (by intro k hk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
          rcases hk with rfl | rfl <;>
            (rw [← intToR_mul, ← intToR_mul]; congr 1; exact hPF16.2.1 _ (by decide)))
      (by intro k hk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
          rcases hk with rfl
          rw [← intToR_mul, ← intToR_mul]; congr 1; exact hPF16.2.1 7 (by decide))
      (by intro k hk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
          rcases hk with rfl | rfl | rfl | rfl | rfl <;>
            (rw [← intToR_mul, ← intToR_mul]; congr 1; exact hPF16.2.1 _ (by decide)))
    simpa [mul_assoc] using hE9
  · have hE10Z := sole_mixer_halfline_sign_gauge
      (R := Matrix (Fin 32) (Fin 32) ℝ) (S := ℝ)
      ((1 : ℝ) / Real.sqrt 2) (fun k : Fin 10 => (T32 k).map (Int.cast : ℤ → ℝ)) (Z32.map Int.cast) 9
      [0, 3, 5, 7] [] [1, 2, 4, 6, 8]
      (by rw [hmapR32, hZ32_sq, hmapOne32])
      (by rw [hmapR32, (hT32_edges.1 9).2, hmapNeg32, hmapOne32])
      (by rw [hmapR32, hmapR32, ← hmapNeg32]; congr 1
          have h := hZ32_comm 9
          change T32 9 * Z32 = (if (9 : ℕ) = 9 then (-1 : ℤ) else 1) • (Z32 * T32 9) at h
          have h' : T32 9 * Z32 = -(Z32 * T32 9) := by simpa using h
          rw [h', neg_neg])
      (by intro k hk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
          rcases hk with rfl | rfl | rfl | rfl
          · rw [hmapR32, hmapR32]; congr 1; have h := hT32_edges.2 9 0; rw [show adjCN (9 : Fin 10).val (0 : Fin 10).val = false from by decide] at h; simpa using h
          · rw [hmapR32, hmapR32]; congr 1; have h := hT32_edges.2 9 3; rw [show adjCN (9 : Fin 10).val (3 : Fin 10).val = false from by decide] at h; simpa using h
          · rw [hmapR32, hmapR32]; congr 1; have h := hT32_edges.2 9 5; rw [show adjCN (9 : Fin 10).val (5 : Fin 10).val = false from by decide] at h; simpa using h
          · rw [hmapR32, hmapR32]; congr 1; have h := hT32_edges.2 9 7; rw [show adjCN (9 : Fin 10).val (7 : Fin 10).val = false from by decide] at h; simpa using h)
      (by intro k hk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
          rcases hk with rfl | rfl | rfl | rfl
          · rw [hmapR32, hmapR32]; congr 1; have h := hZ32_comm 0; simpa using h.symm
          · rw [hmapR32, hmapR32]; congr 1; have h := hZ32_comm 3; simpa using h.symm
          · rw [hmapR32, hmapR32]; congr 1; have h := hZ32_comm 5; simpa using h.symm
          · rw [hmapR32, hmapR32]; congr 1; have h := hZ32_comm 7; simpa using h.symm)
      (by intro k hk; simp at hk)
      (by intro k hk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
          rcases hk with rfl | rfl | rfl | rfl | rfl
          · rw [hmapR32, hmapR32]; congr 1; have h := hZ32_comm 1; simpa using h.symm
          · rw [hmapR32, hmapR32]; congr 1; have h := hZ32_comm 2; simpa using h.symm
          · rw [hmapR32, hmapR32]; congr 1; have h := hZ32_comm 4; simpa using h.symm
          · rw [hmapR32, hmapR32]; congr 1; have h := hZ32_comm 6; simpa using h.symm
          · rw [hmapR32, hmapR32]; congr 1; have h := hZ32_comm 8; simpa using h.symm)
    simpa [mul_assoc] using hE10Z
  · have hE10P := sole_mixer_halfline_sign_gauge
      (R := Matrix (Fin 32) (Fin 32) ℝ) (S := ℝ)
      ((1 : ℝ) / Real.sqrt 2) (fun k : Fin 10 => (T32 k).map (Int.cast : ℤ → ℝ)) (PF32.map Int.cast) 5
      [0, 3] [7, 9] [1, 2, 4, 6, 8]
      (by rw [hmapR32, hSM.2.2.2.1, hmapOne32])
      (by rw [hmapR32, (hT32_edges.1 5).2, hmapNeg32, hmapOne32])
      (by rw [hmapR32, hmapR32, ← hmapNeg32]; congr 1
          have h := hPF32_comm 5
          change T32 5 * PF32 = (if (5 : ℕ) = 5 then (-1 : ℤ) else 1) • (PF32 * T32 5) at h
          have h' : T32 5 * PF32 = -(PF32 * T32 5) := by simpa using h
          rw [h', neg_neg])
      (by intro k hk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
          rcases hk with rfl | rfl
          · rw [hmapR32, hmapR32]; congr 1; have h := hT32_edges.2 5 0; rw [show adjCN (5 : Fin 10).val (0 : Fin 10).val = false from by decide] at h; simpa using h
          · rw [hmapR32, hmapR32]; congr 1; have h := hT32_edges.2 5 3; rw [show adjCN (5 : Fin 10).val (3 : Fin 10).val = false from by decide] at h; simpa using h)
      (by intro k hk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
          rcases hk with rfl | rfl
          · rw [hmapR32, hmapR32]; congr 1; have h := hPF32_comm 0; simpa using h.symm
          · rw [hmapR32, hmapR32]; congr 1; have h := hPF32_comm 3; simpa using h.symm)
      (by intro k hk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
          rcases hk with rfl | rfl
          · rw [hmapR32, hmapR32]; congr 1; have h := hPF32_comm 7; simpa using h.symm
          · rw [hmapR32, hmapR32]; congr 1; have h := hPF32_comm 9; simpa using h.symm)
      (by intro k hk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
          rcases hk with rfl | rfl | rfl | rfl | rfl
          · rw [hmapR32, hmapR32]; congr 1; have h := hPF32_comm 1; simpa using h.symm
          · rw [hmapR32, hmapR32]; congr 1; have h := hPF32_comm 2; simpa using h.symm
          · rw [hmapR32, hmapR32]; congr 1; have h := hPF32_comm 4; simpa using h.symm
          · rw [hmapR32, hmapR32]; congr 1; have h := hPF32_comm 6; simpa using h.symm
          · rw [hmapR32, hmapR32]; congr 1; have h := hPF32_comm 8; simpa using h.symm)
    simpa [mul_assoc] using hE10P

/-- **Theorem 10 (Universal `D = 11` DeWitt Null-Vector Kasner Constraints over EVERY Field `K`):**
For ANY field `K` (including `ℚ`, `ℝ`, and `ℚ[t]/(P_Lehmer)`) and ANY vector `v : Fin 10 → K`
satisfying the DeWitt null condition `v ⬝ᵥ (GDeWitt_K *ᵥ v) = 0` with nonzero sum `s := ∑ i, v i ≠ 0`,
the normalized Kasner exponents `p i := v i / s` satisfy BOTH Kasner relations identically:
`∑ i, p i = 1` AND `∑ i, (p i) ^ 2 = 1`. -/
theorem dewitt_null_kasner_constraints {K : Type*} [Field K] (v : Fin 10 → K)
    (hnull : v ⬝ᵥ (GDeWitt.map (Int.cast : ℤ → K) *ᵥ v) = 0)
    (hs : (∑ i : Fin 10, v i) ≠ 0) :
    let s : K := ∑ i : Fin 10, v i
    let p : Fin 10 → K := fun i => v i / s
    (∑ i : Fin 10, p i) = 1 ∧ (∑ i : Fin 10, (p i) ^ 2) = 1 := by
  intro s p
  have hquad : v ⬝ᵥ (GDeWitt.map (Int.cast : ℤ → K) *ᵥ v) =
      (∑ i : Fin 10, (v i) ^ 2) - s ^ 2 := by
    simp only [dotProduct, mulVec, GDeWitt, Matrix.map_apply, Matrix.of_apply, Int.cast_sub,
      apply_ite (Int.cast : ℤ → K), Int.cast_one, Int.cast_zero, sub_mul, ite_mul, one_mul,
      zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_sub]
    simp only [sq, ← Finset.sum_mul, s]
  have hsq_eq : ∑ i : Fin 10, (v i) ^ 2 = s ^ 2 := sub_eq_zero.mp (hquad.symm.trans hnull)
  constructor
  · change (∑ i : Fin 10, v i / s) = 1
    rw [← Finset.sum_div]
    exact div_self hs
  · change (∑ i : Fin 10, (v i / s) ^ 2) = 1
    simp_rw [div_pow]
    rw [← Finset.sum_div, hsq_eq]
    exact div_self (pow_ne_zero 2 hs)

#print axioms cycle_not_posdef
#print axioms cartanDn_det
#print axioms E8_unique_unimodular_ADE
#print axioms no_typeII_code_below_8
#print axioms H8_is_typeII_and_unique_up_to_perm
#print axioms L_H8_is_E8_Cartan_and_240_roots
#print axioms E10_E6perp_lorentzian_3plus1
#print axioms PF16_eq_hatT6_hatT8_and_3plus5_Cl8
#print axioms sole_mixer_halfline_sign_gauge
#print axioms chiral_halfline_sign_gauge_E9_E10
#print axioms dewitt_null_kasner_constraints

end Physics.E8.Hamming8ToE8
