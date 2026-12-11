import Mathlib
import Physics.Matter.RightHandIsBackward
import Physics.Particles.OneWalkerPerChi

/-!
# Hinge algebra: neutral Higgs root conservation, electron pairings, and SVD-channel mass shell

**Records:** CRY-958
**Shows:**
- `higgsNeutralL_length`: there are exactly `12` neutral colourless `(10,6)` roots in E8.
- `higgs_neutral_keeps_charges`, `higgs_neutral_breaks_weak_hyper`: every one of the `12` neutral Higgs roots pairs to `0` with colour (`col1`, `col3`), electric charge (`elec3`), and `B - L` (`bl3_copy`), while carrying `2 * T3 = ±1`, `6 * Y = ∓3` (`T3 + Y = 0` and nonzero).
- `electron_family_pairings`: exact pairings on the electron family (`⟨e_L[1], e_L[1]⟩ = 2`, `⟨e_L[1], -e_L[1]⟩ = -2`, `⟨e_L[1], e_L[j]⟩ = 1` for `j ∈ {2,3,4}`, `⟨e_L[1], e^c[1]⟩ = 0`, and all five roots belong to `Mplus` with the stated `elec3` and `bl3_copy`).
- `svd_channel_mass_shell`: for any singular value `σ : ℝ` of the A3 mass matrix `M`, the model's walk channel `(V*, V_R)` coupled at angle `σ` satisfies `W * W' = 1`, `W + W' = cos σ • (U + U')`, and the mass shell `cos ω = cos σ * cos φ`.
**Does not show:**
- E8 node order and the model's Standard Model charge readings (`CRY-213`): colour (`node 0`, `node 2`), weak `2 * T3 = pr v (node 1)`, `6 * Y = 6 * v 4 - 5 * v 3`, `3 * Q = 3 * v 1 - 4 * v 3 + 3 * v 4`, and `3 * (B - L) = 3 * v 5 - 2 * v 3` across all four copies.
- The 16-wire two-handed walk `(V*, V_R)` and intertwiner `T1`.
- E8 structure constants `N(α, β)`, Jacobi identity, dynamics in space-time, or the SVD decomposition of the `64 × 64` copy matrix `M` itself (computed in `computation script`).
**Rests on:** none (mathematics only)
-/

namespace Physics.SpaceTime.HingeAlgebra

open Matrix Physics.E8.Storeys Physics.E8.Ground Physics.Particles.Sixteen
open Physics.Particles.Families (trip)
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Particles.Census (tens)
open Physics.Particles.OneWalkerPerChi (V plusL Mplus mem_plusL)
open Physics.SpaceTime.CombinedTick (W8 Vs)
open Physics.Matter.MeetingGivesMass (Mt Mi swapX dblk mass_shell_converse)
open Physics.Matter.RightHandIsBackward (VsR T1 cR tower_pair_mass)

/-! ## 1. Exact charges and neutral Higgs roots -/

/-- Colour pairing with node 1 (`node 0`). -/
def col1 (v : V) : ℤ := pr v ![1, 0, 0, 0, 0, 0, 0, 0]

/-- Colour pairing with node 3 (`node 2`). -/
def col3 (v : V) : ℤ := pr v ![0, 0, 1, 0, 0, 0, 0, 0]

/-- Twice weak isospin `2 * T3 = pr v (node 1)`. -/
def twoT3 (v : V) : ℤ := pr v ![0, 1, 0, 0, 0, 0, 0, 0]

/-- Six times hypercharge `6 * Y = 6 * v 4 - 5 * v 3`. -/
def hyper6 (v : V) : ℤ := 6 * v 4 - 5 * v 3

/-- Three times electric charge `3 * Q = 3 * v 1 - 4 * v 3 + 3 * v 4`. -/
def elec3 (v : V) : ℤ := 3 * v 1 - 4 * v 3 + 3 * v 4

/-- Three times `SO(10)` `B - L` across all four copies: `3 * v 5 - 2 * v 3`. -/
def bl3_copy (v : V) : ℤ := 3 * v 5 - 2 * v 3

/-- The 12 neutral colourless `(10,6)` roots (Higgs-shaped neutral roots). -/
def higgsNeutralL : List V :=
  rl.filter fun v => decide (trip v ∈ tens ∧ col1 v = 0 ∧ col3 v = 0 ∧ elec3 v = 0)

theorem higgsNeutralL_length : higgsNeutralL.length = 12 := by decide +kernel

theorem higgs_neutral_keeps_charges :
    ∀ r ∈ higgsNeutralL, col1 r = 0 ∧ col3 r = 0 ∧ elec3 r = 0 ∧ bl3_copy r = 0 := by
  decide +kernel

theorem higgs_neutral_breaks_weak_hyper :
    ∀ r ∈ higgsNeutralL,
      (twoT3 r = 1 ∨ twoT3 r = -1) ∧
      (hyper6 r = 3 ∨ hyper6 r = -3) ∧
      3 * twoT3 r + hyper6 r = 0 := by
  decide +kernel

/-! ## 2. Exact electron-family roots and pairings -/

def eL1 : V := ![1, 1, 2, 3, 2, 1, 0, 0]
def eL2 : V := ![1, 1, 2, 3, 2, 1, 1, 0]
def eL3 : V := ![1, 1, 2, 3, 2, 1, 1, 1]
def eL4 : V := ![-1, -2, -2, -3, -3, -3, -2, -1]
def ec1 : V := ![0, 0, 0, 0, 1, 1, 0, 0]

theorem electron_family_in_Mplus :
    eL1 ∈ Mplus ∧ eL2 ∈ Mplus ∧ eL3 ∈ Mplus ∧ eL4 ∈ Mplus ∧ ec1 ∈ Mplus ∧
    elec3 eL1 = -3 ∧ elec3 eL2 = -3 ∧ elec3 eL3 = -3 ∧ elec3 eL4 = -3 ∧ elec3 ec1 = 3 ∧
    bl3_copy eL1 = -3 ∧ bl3_copy eL2 = -3 ∧ bl3_copy eL3 = -3 ∧ bl3_copy eL4 = -3 ∧
    bl3_copy ec1 = 3 := by
  rw [← mem_plusL, ← mem_plusL, ← mem_plusL, ← mem_plusL, ← mem_plusL]
  decide +kernel

theorem electron_family_pairings :
    pr eL1 eL1 = 2 ∧
    pr eL1 (-eL1) = -2 ∧
    pr eL1 eL2 = 1 ∧
    pr eL1 eL3 = 1 ∧
    pr eL1 eL4 = 1 ∧
    pr eL1 ec1 = 0 ∧
    pr eL1 (-ec1) = 0 := by
  decide

/-! ## 3. SVD-channel mass shell on the tower's walk -/

noncomputable section

/-- For any singular value `σ : ℝ` of the A3 mass matrix `M`, the tower's walk pair `(V*, V_R)`
at `n = 1` with coupling angle `σ` is invertible, satisfies `W + W' = cos σ (U + U')`,
and obeys `cos ω = cos σ * cos φ` on every joint band vector. -/
theorem svd_channel_mass_shell (cx sx cy sy cz sz σ ω φ : ℝ)
    (hn : (cx^2 + sx^2) * (cy^2 + sy^2) * (cz^2 + sz^2) = 1)
    (v : (W8 ⊕ W8) → ℂ) (hv0 : v ≠ 0) (hσ : (Real.cos σ : ℂ) ≠ 0)
    (hW : (Mt (Real.cos σ : ℂ) (Real.sin σ : ℂ) (swapX (cR T1) (cR T1ᵀ)) *
        dblk (cR (Vs cx sx cy sy cz sz)) (cR (VsR cx sx cy sy cz sz))) *ᵥ v =
      Complex.exp (ω * Complex.I) • v)
    (hv : (dblk (cR (Vs cx sx cy sy cz sz)) (cR (VsR cx sx cy sy cz sz)) +
        dblk (cR (Vs cx sx cy sy cz sz)ᵀ) (cR (VsR cx sx cy sy cz sz)ᵀ)) *ᵥ v =
      (2 * (Real.cos φ : ℂ)) • v) :
    (Mt (Real.cos σ : ℂ) (Real.sin σ : ℂ) (swapX (cR T1) (cR T1ᵀ)) *
        dblk (cR (Vs cx sx cy sy cz sz)) (cR (VsR cx sx cy sy cz sz))) *
      (dblk (cR (Vs cx sx cy sy cz sz)ᵀ) (cR (VsR cx sx cy sy cz sz)ᵀ) *
        Mi (Real.cos σ : ℂ) (Real.sin σ : ℂ) (swapX (cR T1) (cR T1ᵀ))) = 1 ∧
    Mt (Real.cos σ : ℂ) (Real.sin σ : ℂ) (swapX (cR T1) (cR T1ᵀ)) *
        dblk (cR (Vs cx sx cy sy cz sz)) (cR (VsR cx sx cy sy cz sz)) +
      dblk (cR (Vs cx sx cy sy cz sz)ᵀ) (cR (VsR cx sx cy sy cz sz)ᵀ) *
        Mi (Real.cos σ : ℂ) (Real.sin σ : ℂ) (swapX (cR T1) (cR T1ᵀ)) =
    (Real.cos σ : ℂ) • (dblk (cR (Vs cx sx cy sy cz sz)) (cR (VsR cx sx cy sy cz sz)) +
      dblk (cR (Vs cx sx cy sy cz sz)ᵀ) (cR (VsR cx sx cy sy cz sz)ᵀ)) ∧
    Real.cos ω = Real.cos σ * Real.cos φ := by
  have hpair := tower_pair_mass cx sx cy sy cz sz σ hn
  refine ⟨hpair.1, hpair.2, ?_⟩
  obtain ⟨t1, t2⟩ := Physics.Matter.RightHandIsBackward.T1_orth
  obtain ⟨a1, a2⟩ := Physics.SpaceTime.CombinedTick.Vs_orth cx sx cy sy cz sz
  obtain ⟨b1, b2⟩ := Physics.Matter.RightHandIsBackward.VsR_orth cx sx cy sy cz sz
  rw [hn, one_smul] at a1 a2 b1 b2
  have hc := Physics.Matter.RightHandIsBackward.backward_Vs_one cx sx cy sy cz sz hn
  have hc' : cR T1 * cR (Vs cx sx cy sy cz sz) * cR T1ᵀ = cR (VsR cx sx cy sy cz sz)ᵀ := by
    rw [← Physics.Matter.RightHandIsBackward.cR_mul,
        ← Physics.Matter.RightHandIsBackward.cR_mul, hc,
        Physics.Matter.RightHandIsBackward.cR_transpose]
  have ht1 : cR T1ᵀ * cR T1 = 1 := by
    rw [← Physics.Matter.RightHandIsBackward.cR_mul, t2, Physics.Matter.RightHandIsBackward.cR_one]
  have ht2 : cR T1 * cR T1ᵀ = 1 := by
    rw [← Physics.Matter.RightHandIsBackward.cR_mul, t1, Physics.Matter.RightHandIsBackward.cR_one]
  have ha1 : cR (Vs cx sx cy sy cz sz) * cR (Vs cx sx cy sy cz sz)ᵀ = 1 := by
    rw [← Physics.Matter.RightHandIsBackward.cR_mul, a1, Physics.Matter.RightHandIsBackward.cR_one]
  have ha2 : cR (Vs cx sx cy sy cz sz)ᵀ * cR (Vs cx sx cy sy cz sz) = 1 := by
    rw [← Physics.Matter.RightHandIsBackward.cR_mul, a2, Physics.Matter.RightHandIsBackward.cR_one]
  have hb1 : cR (VsR cx sx cy sy cz sz) * cR (VsR cx sx cy sy cz sz)ᵀ = 1 := by
    rw [← Physics.Matter.RightHandIsBackward.cR_mul, b1, Physics.Matter.RightHandIsBackward.cR_one]
  have hb2 : cR (VsR cx sx cy sy cz sz)ᵀ * cR (VsR cx sx cy sy cz sz) = 1 := by
    rw [← Physics.Matter.RightHandIsBackward.cR_mul, b2, Physics.Matter.RightHandIsBackward.cR_one]
  have hX := Physics.Matter.MeetingGivesMass.swap_involution (cR T1) (cR T1ᵀ) ht1 ht2
  obtain ⟨hU, hU'⟩ := Physics.Matter.MeetingGivesMass.dblk_inv
    (cR (Vs cx sx cy sy cz sz)) (cR (Vs cx sx cy sy cz sz)ᵀ)
    (cR (VsR cx sx cy sy cz sz)) (cR (VsR cx sx cy sy cz sz)ᵀ) ha1 ha2 hb1 hb2
  have hXU := Physics.Matter.MeetingGivesMass.swap_inverts
    (cR T1) (cR T1ᵀ)
    (cR (Vs cx sx cy sy cz sz)) (cR (Vs cx sx cy sy cz sz)ᵀ)
    (cR (VsR cx sx cy sy cz sz)) (cR (VsR cx sx cy sy cz sz)ᵀ)
    ht1 ht2 ha1 ha2 hb1 hb2 hc'
  exact mass_shell_converse (swapX (cR T1) (cR T1ᵀ))
    (dblk (cR (Vs cx sx cy sy cz sz)) (cR (VsR cx sx cy sy cz sz)))
    (dblk (cR (Vs cx sx cy sy cz sz)ᵀ) (cR (VsR cx sx cy sy cz sz)ᵀ))
    σ ω φ v hv0 hX hU hU' hXU hσ hW hv

end

#print axioms higgs_neutral_keeps_charges
#print axioms electron_family_pairings
#print axioms svd_channel_mass_shell

end Physics.SpaceTime.HingeAlgebra
