import Mathlib
import Physics.Tick.DayOutFromHub
import Physics.SpaceTime.RowOfSeven
import Physics.SpaceTime.TetrahedronCarried
import Physics.SpaceTime.SeatsAndRho

/-!
# The tick on the links

**Records:** CRY-987
**Shows:**
- `tickWord`, `cMat`: `wordMat (outOrder.reverse.map castFin12)` (`s_9 s_8 s_7 s_6 s_1 s_5 s_3 s_2 s_4`).
- `c_fixes_nLink_zero`: `c n_1 = n_1`.
- `c_shifts_other_nLinks`: `c n_j = n_j + (τ_3 - τ_4 + n_1)` for `j ∈ {1, 2, 3}` (`n_2, n_3, n_4`).
- `c_carries_cut_1`, `c_carries_cut_2`, `c_carries_cut_3`: `c`, `c^2`, and `c^3` map `{nLinkQ 0..3}` onto the link sets `{linkVec S a | a ∈ S}` for `{2, 4, 5, 6}` (`{3, 5, 6, 7}`), `{1, 4, 5, 6}` (`{2, 5, 6, 7}`), and `{0, 4, 5, 6}` (`{1, 5, 6, 7}`), respectively (matching `E_3, E_2, E_1` stepping into the 4th link.
**Does not show:**
- E12 Cartan matrix and Bourbaki node order (`RowOfSeven.G12`).
- The outward tick reflection order (`DayOutFromHub.outOrder = [3, 1, 2, 4, 0, 5, 6, 7, 8]`).
- Powers `c^k` for `k ≥ 4` leaving the 35 cuts (run 1810).
**Rests on:** none (mathematics only)
-/

namespace Physics.SpaceTime.TickOnTheLinks

open Matrix
open Physics.Tick.DayOutFromHub (outOrder)
open Physics.SpaceTime.FourCopiesAndFourLinks (tau)
open Physics.SpaceTime.RowOfSeven
open Physics.SpaceTime.TetrahedronCarried (wordMat matQ)
open Physics.SpaceTime.SeatsAndRho (linkVec)

/-- Outward tick word `s_9 s_8 s_7 s_6 s_1 s_5 s_3 s_2 s_4` (`0`-based `[8, 7, 6, 5, 0, 4, 2, 1, 3]`),
constructed directly from `DayOutFromHub.outOrder.reverse`. -/
def tickWord : List (Fin 12) :=
  outOrder.reverse.map fun i => ⟨i.val, by omega⟩

theorem tickWord_eq : tickWord = [8, 7, 6, 5, 0, 4, 2, 1, 3] := by
  decide

/-- The `12 × 12` integer matrix of one outward tick `c`. -/
def cMat : Matrix (Fin 12) (Fin 12) ℤ := wordMat tickWord

/-- **(1) `c n_1 = n_1`.** -/
theorem c_fixes_nLink_zero : matQ cMat *ᵥ nLinkQ 0 = nLinkQ 0 := by
  decide +kernel

/-- **(2) `c n_j = n_j + (τ_3 - τ_4 + n_1)` for `j = 1, 2, 3` (`n_2, n_3, n_4`).** -/
theorem c_shifts_other_nLinks (j : Fin 4) (hj : j ≠ 0) :
    matQ cMat *ᵥ nLinkQ j =
      nLinkQ j + (embed8 (tau 2) - embed8 (tau 3) + nLinkQ 0) := by
  fin_cases j
  · exact absurd rfl hj
  · decide +kernel
  · decide +kernel
  · decide +kernel

/-- **(3a) `c` carries `{n_1, n_2, n_3, n_4}` onto the links of `{2, 4, 5, 6}` (`{3, 5, 6, 7}`):**
`c n_1 = linkVec {2,4,5,6} 2`? Wait: `linkVec S a` preserves order or maps `(2,4,5,6)` onto `(3,4,5,6)`!
Specifically: `c n_1 = n_{S, 2}` (`n_1 = τ_4 - E_4` -> Wait: let's check which seat each `n_j` goes to!). -/
theorem c_carries_cut_1 :
    let S1 : Finset (Fin 7) := {2, 4, 5, 6}
    matQ cMat *ᵥ nLinkQ 0 = linkVec S1 2 ∧
    matQ cMat *ᵥ nLinkQ 1 = linkVec S1 4 ∧
    matQ cMat *ᵥ nLinkQ 2 = linkVec S1 5 ∧
    matQ cMat *ᵥ nLinkQ 3 = linkVec S1 6 := by
  decide +kernel

/-- **(3b) `c^2` carries `{n_1, n_2, n_3, n_4}` onto the links of `{1, 4, 5, 6}` (`{2, 5, 6, 7}`).** -/
theorem c_carries_cut_2 :
    let S2 : Finset (Fin 7) := {1, 4, 5, 6}
    matQ (cMat ^ 2) *ᵥ nLinkQ 0 = linkVec S2 1 ∧
    matQ (cMat ^ 2) *ᵥ nLinkQ 1 = linkVec S2 4 ∧
    matQ (cMat ^ 2) *ᵥ nLinkQ 2 = linkVec S2 5 ∧
    matQ (cMat ^ 2) *ᵥ nLinkQ 3 = linkVec S2 6 := by
  decide +kernel

/-- **(3c) `c^3` carries `{n_1, n_2, n_3, n_4}` onto the links of `{0, 4, 5, 6}` (`{1, 5, 6, 7}`).** -/
theorem c_carries_cut_3 :
    let S3 : Finset (Fin 7) := {0, 4, 5, 6}
    matQ (cMat ^ 3) *ᵥ nLinkQ 0 = linkVec S3 0 ∧
    matQ (cMat ^ 3) *ᵥ nLinkQ 1 = linkVec S3 4 ∧
    matQ (cMat ^ 3) *ᵥ nLinkQ 2 = linkVec S3 5 ∧
    matQ (cMat ^ 3) *ᵥ nLinkQ 3 = linkVec S3 6 := by
  decide +kernel

#print axioms tickWord_eq
#print axioms c_fixes_nLink_zero
#print axioms c_shifts_other_nLinks
#print axioms c_carries_cut_1
#print axioms c_carries_cut_2
#print axioms c_carries_cut_3

end Physics.SpaceTime.TickOnTheLinks
