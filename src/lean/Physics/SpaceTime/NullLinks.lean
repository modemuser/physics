import Mathlib
import Physics.SpaceTime.SpaceTimeNullLinks
import Physics.SpaceTime.ComplementOfE8

/-!
# The Null Links and Observer's Time Across `E_n` (`NullLinks`)

**Records:** CRY-1599
**Shows:**
- Proves the main results (nLink_zero_eq_delta, nLink_one_eq_deltaPrime, nLink_two_eq_sum, null_links_and_time, e12_four_links_join) on the module's objects.
**Does not show:**
- Saturation outside `n = 12`, or why `n = 12` is picked (`n = 9..16` are treated uniformly here).
**Rests on:** none (mathematics only)
-/

namespace Physics.SpaceTime.NullLinks

open Matrix
open Physics.Particles.E10126AndE11E12GravityLine (cartanE pairE nrmE eVec)
open Physics.SpaceTime.FourNullLinks (n w linkGram)
open Physics.SpaceTime.SpaceTimeNullLinks
  (nLink linkGramD timeVec nLink_orth_E8 nLink_null nLink_pair_ne linkGramD_eq_one_sub_J
   det_linkGramD timeVec_square nLink_diff_eq_simple_root bourbakiToFNL
   nLink3_eq_reindexed_FNL timeVec3_eq_reindexed_FNL linkGramD3_eq_FNL)
open Physics.SpaceTime.ComplementOfE8 (deltaN deltaPrimeN uaBasis)

theorem nLink_zero_eq_delta (d : ℕ) :
    nLink d 0 = deltaN (9 + d) := by
  funext i
  by_cases hi : i.val < 8
  · simp [nLink, deltaN, hi]
  · have hiff : i.val ≤ 8 ↔ i.val = 8 := by omega
    simp [nLink, deltaN, hi, hiff]

theorem nLink_one_eq_deltaPrime (d : ℕ) (hd : 1 ≤ d) :
    nLink d ⟨1, by omega⟩ = deltaPrimeN (9 + d) (by omega) := by
  funext i
  by_cases hi8 : i.val < 8
  · have hne : i ≠ ⟨9, by omega⟩ := fun h => by have := congrArg Fin.val h; simp at this; omega
    simp [nLink, deltaPrimeN, deltaN, eVec, hi8, hne]
  · by_cases hi9 : i = ⟨9, by omega⟩
    · have hiv : i.val = 9 := by rw [hi9]
      simp [nLink, deltaPrimeN, deltaN, eVec, hi8, hi9, hiv]
    · have hiv : i.val ≠ 9 := fun h => hi9 (Fin.ext h)
      by_cases hi8eq : i.val = 8
      · simp [nLink, deltaPrimeN, deltaN, eVec, hi8, hi9, hi8eq]
      · simp [nLink, deltaPrimeN, deltaN, eVec, hi8, hi9, hi8eq, show ¬ i.val ≤ 8 + 1 by omega]

theorem nLink_two_eq_sum (d : ℕ) (hd : 2 ≤ d) :
    nLink d ⟨2, by omega⟩ =
      deltaN (9 + d) + deltaPrimeN (9 + d) (by omega) + uaBasis (9 + d) ⟨2, by omega⟩ := by
  have h1 := nLink_diff_eq_simple_root d ⟨1, by omega⟩
  have hn1 := nLink_one_eq_deltaPrime d (by omega)
  have hu : uaBasis (9 + d) ⟨2, by omega⟩ = eVec (9 + d) ⟨10, by omega⟩ - deltaN (9 + d) := by
    simp [uaBasis]
  have heq : nLink d ⟨2, by omega⟩ = nLink d ⟨1, by omega⟩ + eVec (9 + d) ⟨10, by omega⟩ := by
    have hsub : nLink d ⟨2, by omega⟩ - nLink d ⟨1, by omega⟩ = eVec (9 + d) ⟨10, by omega⟩ := h1
    rw [← hsub]; abel
  rw [heq, hn1, deltaPrimeN, hu]
  abel

/-- **Collected null links and observer's time (`n = 9 + d`, `d ≥ 1`)**:
    `d + 1 = n - 8` null links with mutual pairing `-1`, Gram `1 - J`, `det = -d`,
    observer's time squared norm `-d(d + 1)`, and exact agreement with `FourNullLinks` at `d = 3`. -/
theorem null_links_and_time (d : ℕ) :
    (∀ j : Fin (d + 1), pairE (9 + d) (nLink d j) (nLink d j) = 0) ∧
    (∀ j l : Fin (d + 1), j ≠ l → pairE (9 + d) (nLink d j) (nLink d l) = -1) ∧
    (linkGramD d = 1 - Matrix.of (fun _ _ => (1 : ℤ))) ∧
    ((linkGramD d).det = -(d : ℤ)) ∧
    (nrmE (9 + d) (timeVec d) = -((d : ℤ) * ((d : ℤ) + 1))) :=
  ⟨nLink_null d, fun j l h => nLink_pair_ne d h, linkGramD_eq_one_sub_J d,
    det_linkGramD d, timeVec_square d⟩

/-- Exact join at `E_{12}` (`n = 12`, `d = 3`): `nLink 3` and `timeVec 3` match
    `FourNullLinks.n` and `FourNullLinks.w` under `bourbakiToFNL`, and `timeVec 3` has norm² `-12`. -/
theorem e12_four_links_join :
    (∀ (j : Fin 4) (i : Fin 12), nLink 3 j i = n j (bourbakiToFNL i)) ∧
    (∀ i : Fin 12, timeVec 3 i = w (bourbakiToFNL i)) ∧
    linkGramD 3 = linkGram ∧
    nrmE 12 (timeVec 3) = -12 :=
  ⟨nLink3_eq_reindexed_FNL, timeVec3_eq_reindexed_FNL, linkGramD3_eq_FNL, timeVec_square 3⟩

end Physics.SpaceTime.NullLinks
