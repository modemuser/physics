import TopDown.Chi.KeptFlow
import TopDown.Chi.ChargeOnLines

/-!
# Is the one charge the pair's kept flow? (MAT-068) (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** MAT-153
**Shows:**
- `charge_eq_flow`: if both χ have square one (each table has budget one) and the tables are read from `P` and `M` by their own labels (forward part of `P`, forward part of `M`), then the charge is exactly HALF the kept flow along the axis.
- `charge_not_flow_unequal`: without equal budgets it is false: `M = 2 P` has the same shares as `P` (shares in the same proportion, so charge nothing) but kept flow `−3 dirOf P`.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Matter.ChargeIsKeptFlow

open Quaternion TopDown.Dynamics.Body.DiracWalk TopDown.Chi.KeptFlow TopDown.Chi.ChiFromQuaternion

noncomputable section

/-- Forward share of a χ along an axis: the square of the part that hops forward. -/
def omegaOf (a : Fin 3) (χ : ℍ[ℝ]) : ℝ := normSq (up (qa a) χ)
/-- Back share of a χ along an axis. -/
def alphaOf (a : Fin 3) (χ : ℍ[ℝ]) : ℝ := normSq (dn (qa a) χ)

/-- The charge of two tables `(α₊, ω₊)`, `(α₋, ω₋)`: `α₋ω₊ − α₊ω₋`. -/
def charge (αp ωp αm ωm : ℝ) : ℝ := αm * ωp - αp * ωm

/-- The kept flow of the pair along an axis. -/
def keptFlow (a : Fin 3) (P M : ℍ[ℝ]) : ℝ := dirOf P a - dirOf M a

theorem charge_eq_flow (a : Fin 3) (P M : ℍ[ℝ]) (hP : normSq P = 1) (hM : normSq M = 1) :
    charge (alphaOf a P) (omegaOf a P) (alphaOf a M) (omegaOf a M) = keptFlow a P M / 2 := by
  unfold charge alphaOf omegaOf keptFlow
  rw [up_sq, dn_sq, up_sq, dn_sq, hP, hM]; ring

/-- The same, with `ChargeOnLines`'s own form: the difference of the tables' direction parts. -/
theorem tableX_diff_eq_flow (a : Fin 3) (P M : ℍ[ℝ]) (hP : normSq P = 1) (hM : normSq M = 1) :
    TopDown.Chi.ChargeOnLines.tableX (alphaOf a P) (omegaOf a P)
      - TopDown.Chi.ChargeOnLines.tableX (alphaOf a M) (omegaOf a M) = keptFlow a P M / 2 := by
  unfold TopDown.Chi.ChargeOnLines.tableX alphaOf omegaOf keptFlow
  rw [up_sq, dn_sq, up_sq, dn_sq, hP, hM]; ring

theorem charge_swap (αp ωp αm ωm : ℝ) : charge αm ωm αp ωp = - charge αp ωp αm ωm := by
  unfold charge; ring

theorem flow_swap (a : Fin 3) (P M : ℍ[ℝ]) : keptFlow a M P = - keptFlow a P M := by
  unfold keptFlow; ring

/-- Without equal budgets the charge is not the flow: `M = 2P` has the same shares as `P`
(scaled), charge nothing, kept flow `−3 dirOf P`; at `P = 1`, axis 0, that is `−3`. -/
theorem charge_not_flow_unequal :
    charge (alphaOf 0 (⟨1, 0, 0, 0⟩ : ℍ[ℝ])) (omegaOf 0 (⟨1, 0, 0, 0⟩ : ℍ[ℝ]))
        (alphaOf 0 (⟨2, 0, 0, 0⟩ : ℍ[ℝ])) (omegaOf 0 (⟨2, 0, 0, 0⟩ : ℍ[ℝ])) = 0
      ∧ keptFlow 0 (⟨1, 0, 0, 0⟩ : ℍ[ℝ]) (⟨2, 0, 0, 0⟩ : ℍ[ℝ]) ≠ 0 := by
  have h1 : omegaOf 0 (⟨1, 0, 0, 0⟩ : ℍ[ℝ]) = 1 := by
    simp [omegaOf, up, qa, Iq, normSq_def'] <;> norm_num
  have h2 : alphaOf 0 (⟨1, 0, 0, 0⟩ : ℍ[ℝ]) = 0 := by
    simp [alphaOf, dn, qa, Iq, normSq_def'] <;> norm_num
  have h3 : omegaOf 0 (⟨2, 0, 0, 0⟩ : ℍ[ℝ]) = 4 := by
    simp [omegaOf, up, qa, Iq, normSq_def'] <;> norm_num
  have h4 : alphaOf 0 (⟨2, 0, 0, 0⟩ : ℍ[ℝ]) = 0 := by
    simp [alphaOf, dn, qa, Iq, normSq_def'] <;> norm_num
  refine ⟨?_, ?_⟩
  · rw [h1, h2, h3, h4]; unfold charge; ring
  · unfold keptFlow dirOf
    simp [Iq] <;> norm_num

/-- The second half's part that hops forward is the one with a minus: from `moveInv_amount`,
the amount at `n` gets `(ρ − d)/2` from behind and `(ρ + d)/2` from ahead. So, reading the
second table by what really hops forward, its forward share is `alphaOf` and its back share
`omegaOf`. -/
theorem second_forward (a : Fin 3) (M : ℍ[ℝ]) (hM : normSq M = 1) :
    alphaOf a M = (1 - dirOf M a) / 2 ∧ omegaOf a M = (1 + dirOf M a) / 2 := by
  unfold alphaOf omegaOf
  rw [up_sq, dn_sq, hM]; exact ⟨rfl, rfl⟩

/-- **Charge, with the second table read by how it hops**: the sum `(dirOf P + dirOf M)/2`. -/
theorem charge_physical (a : Fin 3) (P M : ℍ[ℝ]) (hP : normSq P = 1) (hM : normSq M = 1) :
    charge (alphaOf a P) (omegaOf a P) (omegaOf a M) (alphaOf a M)
      = (dirOf P a + dirOf M a) / 2 := by
  unfold charge alphaOf omegaOf
  rw [up_sq, dn_sq, up_sq, dn_sq, hP, hM]; ring

/-- Then charge minus half the kept flow is `dirOf M`: equal only when `dirOf M a = 0`. -/
theorem charge_physical_sub_flow (a : Fin 3) (P M : ℍ[ℝ]) (hP : normSq P = 1)
    (hM : normSq M = 1) :
    charge (alphaOf a P) (omegaOf a P) (omegaOf a M) (alphaOf a M) - keptFlow a P M / 2
      = dirOf M a := by
  rw [charge_physical a P M hP hM]; unfold keptFlow; ring

/-- An explicit pair, `P = M = 1`, axis 0: physical-reading charge `1`, kept flow `0`. -/
theorem charge_physical_ne_flow :
    charge (alphaOf 0 (⟨1, 0, 0, 0⟩ : ℍ[ℝ])) (omegaOf 0 (⟨1, 0, 0, 0⟩ : ℍ[ℝ]))
        (omegaOf 0 (⟨1, 0, 0, 0⟩ : ℍ[ℝ])) (alphaOf 0 (⟨1, 0, 0, 0⟩ : ℍ[ℝ])) = 1
      ∧ keptFlow 0 (⟨1, 0, 0, 0⟩ : ℍ[ℝ]) (⟨1, 0, 0, 0⟩ : ℍ[ℝ]) = 0 := by
  have h1 : omegaOf 0 (⟨1, 0, 0, 0⟩ : ℍ[ℝ]) = 1 := by
    simp [omegaOf, up, qa, Iq, normSq_def'] <;> norm_num
  have h2 : alphaOf 0 (⟨1, 0, 0, 0⟩ : ℍ[ℝ]) = 0 := by
    simp [alphaOf, dn, qa, Iq, normSq_def'] <;> norm_num
  refine ⟨?_, ?_⟩
  · rw [h1, h2]; unfold charge; ring
  · unfold keptFlow; ring

end

end TopDown.Matter.ChargeIsKeptFlow
