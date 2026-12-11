import Mathlib
import Physics.Gravity.SteadyCountsOnTheNet
import Physics.Gravity.FarFieldOfTheCounts

/-!
# Coulomb's law from the steady-counts balance

**Records:** CRY-872
**Shows:**
- §1 **Link field and Gauss's law (`E_link`, `E_link_antisymm`, `GaussLawBCC`, `GaussLawBCCParity`, `GaussLawW`, `sum_E_link_W_eq_BCC`):** With `E_link φ κ src dst := κ * (φ src - φ dst)` for a uniform stiffness `κ`, `E_link` is antisymmetric under link reversal, and the sum of `E_link (fun v => φ (X v)) κ` over the.
- §2 **Equivalence with the steady-counts balance (`sum_E_link_BCC_eq`, `gauss_iff_diff_at`, `gauss_iff_balance_at`, `gaussBCC_iff_balance`, `gaussBCCParity_iff_balance`, `gaussW_iff_parity_balance`):** For `κ ≠ 0`, Gauss's law `∑ σ, E_link φ κ x (x + sgn σ) = q * n x` holds iff `φ` satisfies the exact steady-counts.
- §3 **Discrete divergence theorem on the BCC lattice (`bccLeavingLinks`, `bccInternalLinks`, `bcc_divergence_theorem`, `gauss_flux_leaving`):** Internal links of any finite subset `S : Finset (Fin 3 → ℤ)` cancel in opposite pairs, so the net flux of `E_link φ κ` leaving `S` equals `∑ x ∈ S, q * n x`.
- §4 **Point-charge Green solution and superposition (`delta0`, `deltaAt`, `phi_point`, `phi_point_balance`, `phi_point_gaussBCC`, `phi_point_gaussW`, `phi_shifted_balance`, `phi_superposition_gaussBCC`):** Instantiating `SteadyCountsOnTheNet.visit_count_balance`, `phi_point κ q x := (q / (8 * κ)) * G x` satisfies the.
- §5 **Far-field Coulomb law and proportionality with steady counts (`phi_point_at_origin`, `phi_point_nonneg`, `tendsto_doubled_axis_phi_point`, `tendsto_cube_axis_phi_point`, `tendsto axis norm mul phi point`, `tendsto_axis_phi_point_zero`, `axis_phi_point_le_div`, `phi_point_eq_scale_counts`,.
**Does not show:**
- Why a link carries `E_link φ κ src dst = κ * (φ src - φ dst)` (static gradient field with one stiffness `κ` on all eight links) or why local turn invariance gives Gauss's law (put in / by hand in `CRY-859`).
- Why like charges repel while like counts attract (the `i^2 = -1` sign of turns against counts).
- Uniqueness of solutions tending to `0` at infinity (discrete maximum principle / Liouville).
- Off-axis asymptotic and second-order cubic term `-(5/16) K_4 / ρ^2` of `G` (only the on-axis `1 / ρ` limit from `FarFieldOfTheCounts` is available in Lean here).
**Rests on:** none (mathematics only)
-/

namespace Physics.Gravity.CoulombFromTheBalance

noncomputable section

open Finset Filter
open scoped Topology
open Physics.Gravity.SteadyCountsOnTheNet
open Physics.Gravity.FarFieldOfTheCounts

/-! ## §1. Link field `E_link` and Gauss's law on the net -/

/-- Static link field `E_link φ κ src dst = κ * (φ src - φ dst)` with uniform stiffness `κ`. -/
def E_link {V : Type*} (φ : V → ℝ) (κ : ℝ) (src dst : V) : ℝ :=
  κ * (φ src - φ dst)

lemma E_link_antisymm {V : Type*} (φ : V → ℝ) (κ : ℝ) (src dst : V) :
    E_link φ κ dst src = - E_link φ κ src dst := by
  unfold E_link
  ring

/-- Gauss's law on the 3D BCC lattice `Fin 3 → ℤ`: the sum of `E_link` over the eight outgoing
links `x ↦ x + sgn σ` equals `q * n x` at every site `x`. -/
def GaussLawBCC (φ : (Fin 3 → ℤ) → ℝ) (κ q : ℝ) (n : (Fin 3 → ℤ) → ℝ) : Prop :=
  ∀ x : Fin 3 → ℤ, (∑ σ : Fin 3 → Bool, E_link φ κ x (x + sgn σ)) = q * n x

/-- Gauss's law restricted to `SameParity` sites (the image `X '' univ` of the 4D net `W`). -/
def GaussLawBCCParity (φ : (Fin 3 → ℤ) → ℝ) (κ q : ℝ) (n : (Fin 3 → ℤ) → ℝ) : Prop :=
  ∀ x : Fin 3 → ℤ, SameParity x → (∑ σ : Fin 3 → Bool, E_link φ κ x (x + sgn σ)) = q * n x

/-- Gauss's law on the 4D net `W = Fin 4 → ℤ`: the sum of `E_link` over the eight outgoing steps
`w ↦ w + stepW p` equals `q * m w` at every place `w`. -/
def GaussLawW (ψ : W → ℝ) (κ q : ℝ) (m : W → ℝ) : Prop :=
  ∀ w : W, (∑ p : Fin 4 × Bool, E_link ψ κ w (w + stepW p)) = q * m w

/-- For a time-independent potential `w ↦ φ (X w)`, the outgoing `E_link` sum over the eight 4D
steps `stepW` out of `w` equals the outgoing `E_link` sum over the eight BCC links `sgn` out of
`X w`. -/
lemma sum_E_link_W_eq_BCC (φ : (Fin 3 → ℤ) → ℝ) (κ : ℝ) (w : W) :
    (∑ p : Fin 4 × Bool, E_link (fun v => φ (X v)) κ w (w + stepW p)) =
      ∑ σ : Fin 3 → Bool, E_link φ κ (X w) (X w + sgn σ) := by
  have hstep : ∀ p : Fin 4 × Bool,
      E_link (fun v => φ (X v)) κ w (w + stepW p) = E_link φ κ (X w) (X w + stv p) := by
    intro p
    simp only [E_link, X_step]
  simp_rw [hstep]
  exact sum_steps (fun d => E_link φ κ (X w) (X w + d))

/-! ## §2. Exact equivalence with the steady-counts balance -/

/-- The sum of `E_link φ κ` over the eight BCC links out of `x` is `8 * κ` times the discrete
Laplacian `φ x - (1 / 8) * ∑ σ, φ (x + sgn σ)`. -/
lemma sum_E_link_BCC_eq (φ : (Fin 3 → ℤ) → ℝ) (κ : ℝ) (x : Fin 3 → ℤ) :
    (∑ σ : Fin 3 → Bool, E_link φ κ x (x + sgn σ)) =
      (8 * κ) * (φ x - (1 / 8) * ∑ σ : Fin 3 → Bool, φ (x + sgn σ)) := by
  have hcard : (Finset.univ : Finset (Fin 3 → Bool)).card = 8 := by decide
  simp only [E_link, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, hcard,
    nsmul_eq_mul, Nat.cast_ofNat]
  ring

/-- Pointwise equivalence between Gauss's law at `x` (`κ ≠ 0`) and the difference form of the
steady-counts balance equation (`visit_count_balance`) with source `q * n x / (8 * κ)`. -/
theorem gauss_iff_diff_at (φ : (Fin 3 → ℤ) → ℝ) (κ q : ℝ) (hκ : κ ≠ 0)
    (n : (Fin 3 → ℤ) → ℝ) (x : Fin 3 → ℤ) :
    (∑ σ : Fin 3 → Bool, E_link φ κ x (x + sgn σ)) = q * n x ↔
      φ x - (1 / 8) * ∑ σ : Fin 3 → Bool, φ (x + sgn σ) = q * n x / (8 * κ) := by
  rw [sum_E_link_BCC_eq]
  have h8κ : 8 * κ ≠ 0 := mul_ne_zero (by norm_num) hκ
  constructor
  · intro h
    calc φ x - (1 / 8) * ∑ σ : Fin 3 → Bool, φ (x + sgn σ)
        = (8 * κ)⁻¹ * ((8 * κ) * (φ x - (1 / 8) * ∑ σ : Fin 3 → Bool, φ (x + sgn σ))) := by
            rw [← mul_assoc, inv_mul_cancel₀ h8κ, one_mul]
      _ = q * n x / (8 * κ) := by
            rw [h, div_eq_mul_inv, mul_comm]
  · intro h
    calc (8 * κ) * (φ x - (1 / 8) * ∑ σ : Fin 3 → Bool, φ (x + sgn σ))
        = (8 * κ) * (q * n x / (8 * κ)) := by rw [h]
      _ = (q * n x) * ((8 * κ) * (8 * κ)⁻¹) := by rw [div_eq_mul_inv]; ring
      _ = q * n x := by rw [mul_inv_cancel₀ h8κ, mul_one]

/-- Pointwise equivalence between Gauss's law at `x` (`κ ≠ 0`) and the steady-counts balance
equation of `SteadyCountsOnTheNet` with source `q * n x / (8 * κ)`. -/
theorem gauss_iff_balance_at (φ : (Fin 3 → ℤ) → ℝ) (κ q : ℝ) (hκ : κ ≠ 0)
    (n : (Fin 3 → ℤ) → ℝ) (x : Fin 3 → ℤ) :
    (∑ σ : Fin 3 → Bool, E_link φ κ x (x + sgn σ)) = q * n x ↔
      φ x = (1 / 8) * ∑ σ : Fin 3 → Bool, φ (x + sgn σ) + q * n x / (8 * κ) := by
  rw [gauss_iff_diff_at φ κ q hκ n x]
  constructor <;> intro h <;> linarith

/-- Gauss's law everywhere on the BCC lattice (`κ ≠ 0`) holds iff `φ` satisfies the steady-counts
balance everywhere with source `fun x => q * n x / (8 * κ)`. -/
theorem gaussBCC_iff_balance (φ : (Fin 3 → ℤ) → ℝ) (κ q : ℝ) (hκ : κ ≠ 0)
    (n : (Fin 3 → ℤ) → ℝ) :
    GaussLawBCC φ κ q n ↔
      ∀ x : Fin 3 → ℤ, φ x = (1 / 8) * ∑ σ : Fin 3 → Bool, φ (x + sgn σ) + q * n x / (8 * κ) :=
  forall_congr' (fun x => gauss_iff_balance_at φ κ q hκ n x)

/-- Gauss's law on `SameParity` BCC sites (`κ ≠ 0`) holds iff `φ` satisfies the steady-counts
balance on `SameParity` sites with source `fun x => q * n x / (8 * κ)`. -/
theorem gaussBCCParity_iff_balance (φ : (Fin 3 → ℤ) → ℝ) (κ q : ℝ) (hκ : κ ≠ 0)
    (n : (Fin 3 → ℤ) → ℝ) :
    GaussLawBCCParity φ κ q n ↔
      ∀ x : Fin 3 → ℤ, SameParity x →
        φ x = (1 / 8) * ∑ σ : Fin 3 → Bool, φ (x + sgn σ) + q * n x / (8 * κ) := by
  constructor <;> intro h x hx
  · exact (gauss_iff_balance_at φ κ q hκ n x).mp (h x hx)
  · exact (gauss_iff_balance_at φ κ q hκ n x).mpr (h x hx)

/-- Via `SteadyCountsOnTheNet.rest_reduction`, Gauss's law on the 4D net `W` (`κ ≠ 0`) for a
time-independent potential `w ↦ φ (X w)` and source `w ↦ n (X w)` is equivalent to the BCC
steady-counts balance on `SameParity` sites with source `q * n / (8 * κ)`. -/
theorem gaussW_iff_parity_balance (φ : (Fin 3 → ℤ) → ℝ) (κ q : ℝ) (hκ : κ ≠ 0)
    (n : (Fin 3 → ℤ) → ℝ) :
    GaussLawW (fun w => φ (X w)) κ q (fun w => n (X w)) ↔
      ∀ x : Fin 3 → ℤ, SameParity x →
        φ x = (1 / 8) * ∑ σ : Fin 3 → Bool, φ (x + sgn σ) + q * n x / (8 * κ) := by
  have hW : GaussLawW (fun w => φ (X w)) κ q (fun w => n (X w)) ↔
      ∀ w : W, φ (X w) = (1 / 8) * ∑ p : Fin 4 × Bool, φ (X (w + stepW p)) +
        q * n (X w) / (8 * κ) := by
    refine forall_congr' (fun w => ?_)
    rw [sum_E_link_W_eq_BCC, gauss_iff_balance_at φ κ q hκ n (X w)]
    have hsum : (∑ σ : Fin 3 → Bool, φ (X w + sgn σ)) =
        ∑ p : Fin 4 × Bool, φ (X (w + stepW p)) := by
      rw [← sum_steps (fun d => φ (X w + d))]
      exact Finset.sum_congr rfl (fun p _ => by rw [X_step])
    rw [hsum]
  exact hW.trans (rest_reduction φ (fun x => q * n x / (8 * κ)))

/-! ## §3. Discrete divergence theorem on the BCC lattice -/

/-- Directed BCC links `(x, σ)` leaving a finite set `S : Finset (Fin 3 → ℤ)`. -/
def bccLeavingLinks (S : Finset (Fin 3 → ℤ)) : Finset ((Fin 3 → ℤ) × (Fin 3 → Bool)) :=
  (S ×ˢ (Finset.univ : Finset (Fin 3 → Bool))).filter (fun p => p.1 + sgn p.2 ∉ S)

/-- Directed BCC links `(x, σ)` internal to a finite set `S : Finset (Fin 3 → ℤ)`. -/
def bccInternalLinks (S : Finset (Fin 3 → ℤ)) : Finset ((Fin 3 → ℤ) × (Fin 3 → Bool)) :=
  (S ×ˢ (Finset.univ : Finset (Fin 3 → Bool))).filter (fun p => p.1 + sgn p.2 ∈ S)

private def revSig (σ : Fin 3 → Bool) : Fin 3 → Bool := fun a => !(σ a)

private lemma sgn_revSig (σ : Fin 3 → Bool) : sgn (revSig σ) = - sgn σ := by
  funext a
  simp only [sgn, revSig, Pi.neg_apply]
  by_cases h : σ a <;> simp [h]

private lemma step_revSig (x : Fin 3 → ℤ) (σ : Fin 3 → Bool) :
    (x + sgn σ) + sgn (revSig σ) = x := by
  rw [sgn_revSig, add_neg_cancel_right]

private lemma revSig_revSig (σ : Fin 3 → Bool) : revSig (revSig σ) = σ := by
  funext a
  simp [revSig]

/-- **Discrete divergence theorem on the BCC lattice:** for any finite subset `S`, internal links
cancel in opposite pairs so the net outgoing flux of `E_link φ κ` across `bccLeavingLinks S`
equals the sum of local divergences over `x ∈ S`. -/
theorem bcc_divergence_theorem (φ : (Fin 3 → ℤ) → ℝ) (κ : ℝ) (S : Finset (Fin 3 → ℤ)) :
    ∑ p ∈ bccLeavingLinks S, E_link φ κ p.1 (p.1 + sgn p.2) =
      ∑ x ∈ S, ∑ σ : Fin 3 → Bool, E_link φ κ x (x + sgn σ) := by
  have hsplit : ∑ x ∈ S, ∑ σ : Fin 3 → Bool, E_link φ κ x (x + sgn σ) =
      ∑ p ∈ bccInternalLinks S, E_link φ κ p.1 (p.1 + sgn p.2) +
        ∑ p ∈ bccLeavingLinks S, E_link φ κ p.1 (p.1 + sgn p.2) := by
    have hprod : ∑ x ∈ S, ∑ σ : Fin 3 → Bool, E_link φ κ x (x + sgn σ) =
        ∑ p ∈ S ×ˢ (Finset.univ : Finset (Fin 3 → Bool)), E_link φ κ p.1 (p.1 + sgn p.2) :=
      (Finset.sum_product S (Finset.univ : Finset (Fin 3 → Bool))
        (fun p => E_link φ κ p.1 (p.1 + sgn p.2))).symm
    rw [hprod]
    exact (Finset.sum_filter_add_sum_filter_not (S ×ˢ (Finset.univ : Finset (Fin 3 → Bool)))
      (fun p => p.1 + sgn p.2 ∈ S) (fun p => E_link φ κ p.1 (p.1 + sgn p.2))).symm
  have hrev : ∑ p ∈ bccInternalLinks S,
      E_link φ κ (p.1 + sgn p.2) ((p.1 + sgn p.2) + sgn (revSig p.2)) =
      ∑ p ∈ bccInternalLinks S, E_link φ κ p.1 (p.1 + sgn p.2) := by
    refine Finset.sum_nbij' (fun p => (p.1 + sgn p.2, revSig p.2))
      (fun p => (p.1 + sgn p.2, revSig p.2)) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      simp only [bccInternalLinks, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        and_true] at hp ⊢
      exact ⟨hp.2, by rw [step_revSig]; exact hp.1⟩
    · intro p hp
      simp only [bccInternalLinks, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        and_true] at hp ⊢
      exact ⟨hp.2, by rw [step_revSig]; exact hp.1⟩
    · intro p _; exact Prod.ext (step_revSig p.1 p.2) (revSig_revSig p.2)
    · intro p _; exact Prod.ext (step_revSig p.1 p.2) (revSig_revSig p.2)
    · intro p _; rfl
  have hneg : ∑ p ∈ bccInternalLinks S,
      E_link φ κ (p.1 + sgn p.2) ((p.1 + sgn p.2) + sgn (revSig p.2)) =
      - ∑ p ∈ bccInternalLinks S, E_link φ κ p.1 (p.1 + sgn p.2) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [step_revSig, E_link_antisymm]
  have hint0 : ∑ p ∈ bccInternalLinks S, E_link φ κ p.1 (p.1 + sgn p.2) = 0 := by linarith
  linarith

/-- **Finite-volume Gauss's law on the BCC lattice:** when `GaussLawBCC φ κ q n` holds, the net
flux of `E_link φ κ` leaving any finite set `S` equals the enclosed charge `∑ x ∈ S, q * n x`. -/
theorem gauss_flux_leaving (φ : (Fin 3 → ℤ) → ℝ) (κ q : ℝ) (n : (Fin 3 → ℤ) → ℝ)
    (hG : GaussLawBCC φ κ q n) (S : Finset (Fin 3 → ℤ)) :
    ∑ p ∈ bccLeavingLinks S, E_link φ κ p.1 (p.1 + sgn p.2) = ∑ x ∈ S, q * n x := by
  rw [bcc_divergence_theorem]
  exact Finset.sum_congr rfl (fun x _ => hG x)

/-! ## §4. Green-function point-charge solution and superposition -/

/-- Unit point source at the origin `0 : Fin 3 → ℤ`. -/
def delta0 (x : Fin 3 → ℤ) : ℝ := if x = 0 then 1 else 0

/-- Unit point source at site `x₀ : Fin 3 → ℤ`. -/
def deltaAt (x₀ x : Fin 3 → ℤ) : ℝ := if x = x₀ then 1 else 0

lemma deltaAt_zero (x : Fin 3 → ℤ) : deltaAt 0 x = delta0 x := rfl

/-- Point-charge potential built from `SteadyCountsOnTheNet.G`:
`phi_point κ q x = (q / (8 * κ)) * G x`. -/
def phi_point (κ q : ℝ) (x : Fin 3 → ℤ) : ℝ := (q / (8 * κ)) * G x

/-- `phi_point κ q` satisfies the exact steady-counts balance equation with source
`q * delta0 x / (8 * κ)` at every site `x : Fin 3 → ℤ`. -/
theorem phi_point_balance (κ q : ℝ) (x : Fin 3 → ℤ) :
    phi_point κ q x =
      (1 / 8) * ∑ σ : Fin 3 → Bool, phi_point κ q (x + sgn σ) + q * delta0 x / (8 * κ) := by
  have hb : G x = (1 / 8) * ∑ σ : Fin 3 → Bool, G (x + sgn σ) + delta0 x := by
    have h := visit_count_balance x
    change G x - (1 / 8) * ∑ σ : Fin 3 → Bool, G (x + sgn σ) = delta0 x at h
    linarith
  calc phi_point κ q x
      = (q / (8 * κ)) * G x := rfl
    _ = (q / (8 * κ)) * ((1 / 8) * ∑ σ : Fin 3 → Bool, G (x + sgn σ) + delta0 x) := by rw [hb]
    _ = (1 / 8) * ∑ σ : Fin 3 → Bool, (q / (8 * κ)) * G (x + sgn σ) + q * delta0 x / (8 * κ) := by
        rw [← Finset.mul_sum]; ring
    _ = (1 / 8) * ∑ σ : Fin 3 → Bool, phi_point κ q (x + sgn σ) + q * delta0 x / (8 * κ) := rfl

/-- For `κ ≠ 0`, `phi_point κ q` satisfies Gauss's law everywhere on the BCC lattice for a point
charge `q` at the origin. -/
theorem phi_point_gaussBCC (κ q : ℝ) (hκ : κ ≠ 0) :
    GaussLawBCC (phi_point κ q) κ q delta0 := by
  rw [gaussBCC_iff_balance (phi_point κ q) κ q hκ delta0]
  exact phi_point_balance κ q

/-- For `κ ≠ 0`, the lift `w ↦ phi_point κ q (X w)` satisfies Gauss's law on the 4D net `W` for
the lifted source `w ↦ delta0 (X w)`. -/
theorem phi_point_gaussW (κ q : ℝ) (hκ : κ ≠ 0) :
    GaussLawW (fun w => phi_point κ q (X w)) κ q (fun w => delta0 (X w)) := by
  rw [gaussW_iff_parity_balance (phi_point κ q) κ q hκ delta0]
  intro x _
  exact phi_point_balance κ q x

/-- Shifted Green potential `x ↦ (q / (8 * κ)) * G (x - x₀)` satisfies the steady-counts balance
with point source at `x₀`. -/
theorem phi_shifted_balance (κ q : ℝ) (x₀ x : Fin 3 → ℤ) :
    (q / (8 * κ)) * G (x - x₀) =
      (1 / 8) * ∑ σ : Fin 3 → Bool, (q / (8 * κ)) * G ((x + sgn σ) - x₀) +
        q * deltaAt x₀ x / (8 * κ) := by
  have hb := visit_count_balance (x - x₀)
  have hshift : ∀ σ : Fin 3 → Bool, (x - x₀) + sgn σ = (x + sgn σ) - x₀ := by
    intro σ; funext a; simp only [Pi.add_apply, Pi.sub_apply]; ring
  have hdelta : (if x - x₀ = 0 then (1 : ℝ) else 0) = deltaAt x₀ x := by
    simp only [deltaAt, sub_eq_zero]
  simp_rw [hshift, hdelta] at hb
  have hb' : G (x - x₀) = (1 / 8) * ∑ σ : Fin 3 → Bool, G ((x + sgn σ) - x₀) + deltaAt x₀ x := by
    linarith
  calc (q / (8 * κ)) * G (x - x₀)
      = (q / (8 * κ)) * ((1 / 8) * ∑ σ : Fin 3 → Bool, G ((x + sgn σ) - x₀) + deltaAt x₀ x) := by
          rw [hb']
    _ = (1 / 8) * ∑ σ : Fin 3 → Bool, (q / (8 * κ)) * G ((x + sgn σ) - x₀) +
          q * deltaAt x₀ x / (8 * κ) := by
        rw [← Finset.mul_sum]; ring

/-- Finite superposition of point-charge Green potentials satisfies Gauss's law on the BCC lattice
for the corresponding sum of point charges. -/
theorem phi_superposition_gaussBCC {ι : Type*} (s : Finset ι) (pos : ι → (Fin 3 → ℤ))
    (chg : ι → ℝ) (κ : ℝ) (hκ : κ ≠ 0) :
    GaussLawBCC (fun x => ∑ i ∈ s, (chg i / (8 * κ)) * G (x - pos i)) κ 1
      (fun x => ∑ i ∈ s, chg i * deltaAt (pos i) x) := by
  rw [gaussBCC_iff_balance _ κ 1 hκ _]
  intro x
  have hterm : ∀ i ∈ s, (chg i / (8 * κ)) * G (x - pos i) =
      (1 / 8) * ∑ σ : Fin 3 → Bool, (chg i / (8 * κ)) * G ((x + sgn σ) - pos i) +
        chg i * deltaAt (pos i) x / (8 * κ) :=
    fun i _ => phi_shifted_balance κ (chg i) (pos i) x
  calc ∑ i ∈ s, (chg i / (8 * κ)) * G (x - pos i)
      = ∑ i ∈ s, ((1 / 8) * ∑ σ : Fin 3 → Bool, (chg i / (8 * κ)) * G ((x + sgn σ) - pos i) +
          chg i * deltaAt (pos i) x / (8 * κ)) := Finset.sum_congr rfl hterm
    _ = (1 / 8) * ∑ σ : Fin 3 → Bool, ∑ i ∈ s, (chg i / (8 * κ)) * G ((x + sgn σ) - pos i) +
          1 * (∑ i ∈ s, chg i * deltaAt (pos i) x) / (8 * κ) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm, ← Finset.sum_div]
        simp only [one_mul]

/-! ## §5. Far-field Coulomb law and proportionality with steady counts -/

/-- Exact value of `phi_point κ q` at the origin, instantiated from
`SteadyCountsOnTheNet.visit_count_at_origin`. -/
theorem phi_point_at_origin (κ q : ℝ) :
    phi_point κ q 0 = (q / (8 * κ)) * ∑' n : ℕ, ((Nat.centralBinom n : ℝ) / 4 ^ n) ^ 3 := by
  rw [phi_point, visit_count_at_origin]

/-- Non-negativity of `phi_point κ q` when `0 ≤ q / (8 * κ)` (from `G_nonneg`). -/
theorem phi_point_nonneg {κ q : ℝ} (hqκ : 0 ≤ q / (8 * κ)) (x : Fin 3 → ℤ) :
    0 ≤ phi_point κ q x :=
  mul_nonneg hqκ (G_nonneg x)

/-- On-axis far-field Coulomb limit in doubled coordinates `|x| = 2 * k`:
`(2 * k) * phi_point κ q ![2 * k, 0, 0] → q / (4 * κ * π)` (instantiating
`Batch3.FarFieldOfTheCounts.tendsto_two_mul_axis_G`). -/
theorem tendsto_doubled_axis_phi_point (κ q : ℝ) (hκ : κ ≠ 0) :
    Tendsto (fun k : ℕ => (2 * (k : ℝ)) * phi_point κ q ![2 * (k : ℤ), 0, 0])
      atTop (𝓝 (q / (4 * κ * Real.pi))) := by
  have h1 : Tendsto (fun k : ℕ => (q / (8 * κ)) * ((2 * (k : ℝ)) * G ![2 * (k : ℤ), 0, 0]))
      atTop (𝓝 ((q / (8 * κ)) * (2 / Real.pi))) :=
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => q / (8 * κ)) atTop (𝓝 (q / (8 * κ)))).mul
      tendsto_two_mul_axis_G
  have hconst : (q / (8 * κ)) * (2 / Real.pi) = q / (4 * κ * Real.pi) := by
    rw [div_mul_div_comm, div_eq_div_iff
      (mul_ne_zero (mul_ne_zero (by norm_num) hκ) Real.pi_ne_zero)
      (mul_ne_zero (mul_ne_zero (by norm_num) hκ) Real.pi_ne_zero)]
    ring
  rw [hconst] at h1
  refine h1.congr (fun k => ?_)
  unfold phi_point
  ring

/-- On-axis far-field Coulomb `1 / ρ` limit in cube-side distance `ρ = |x| / 2 = k`:
`k * phi_point κ q ![2 * k, 0, 0] → q / (8 * κ * π)`. -/
theorem tendsto_cube_axis_phi_point (κ q : ℝ) (hκ : κ ≠ 0) :
    Tendsto (fun k : ℕ => (k : ℝ) * phi_point κ q ![2 * (k : ℤ), 0, 0])
      atTop (𝓝 (q / (8 * κ * Real.pi))) := by
  have h1 : Tendsto (fun k : ℕ => ((q / (8 * κ)) / 2) * ((2 * (k : ℝ)) * G ![2 * (k : ℤ), 0, 0]))
      atTop (𝓝 (((q / (8 * κ)) / 2) * (2 / Real.pi))) :=
    (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => (q / (8 * κ)) / 2) atTop (𝓝 ((q / (8 * κ)) / 2))).mul
      tendsto_two_mul_axis_G
  have hconst : ((q / (8 * κ)) / 2) * (2 / Real.pi) = q / (8 * κ * Real.pi) := by
    rw [div_div, div_mul_div_comm, div_eq_div_iff
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hκ) (by norm_num)) Real.pi_ne_zero)
      (mul_ne_zero (mul_ne_zero (by norm_num) hκ) Real.pi_ne_zero)]
    ring
  rw [hconst] at h1
  refine h1.congr (fun k => ?_)
  unfold phi_point
  ring

/-- Euclidean-norm formulation along the cube axis:
`|n| * phi_point κ q n → q / (4 * κ * π)` for `n = ![2 * k, 0, 0]`. -/
theorem tendsto_axis_norm_mul_phi_point (κ q : ℝ) (hκ : κ ≠ 0) :
    Tendsto (fun k : ℕ =>
      Real.sqrt (∑ i : Fin 3, ((![2 * (k : ℤ), 0, 0] i : ℝ)) ^ 2) *
        phi_point κ q ![2 * (k : ℤ), 0, 0])
      atTop (𝓝 (q / (4 * κ * Real.pi))) :=
  (tendsto_doubled_axis_phi_point κ q hκ).congr (fun k => by rw [norm_axis_eq])

/-- On-axis decay to `0`: `phi_point κ q ![2 * k, 0, 0] → 0` as `k → ∞`. -/
theorem tendsto_axis_phi_point_zero (κ q : ℝ) :
    Tendsto (fun k : ℕ => phi_point κ q ![2 * (k : ℤ), 0, 0]) atTop (𝓝 0) := by
  have h := (tendsto_const_nhds :
    Tendsto (fun _ : ℕ => q / (8 * κ)) atTop (𝓝 (q / (8 * κ)))).mul tendsto_axis_G_zero
  rw [mul_zero] at h
  exact h

/-- Explicit `O(1 / k)` upper bound along the cube axis for `0 ≤ q / (8 * κ)` and `k ≥ 2`,
instantiated from `Batch3.FarFieldOfTheCounts.axis_G_le_div`. -/
theorem axis_phi_point_le_div {κ q : ℝ} (hqκ : 0 ≤ q / (8 * κ)) (k : ℕ) (hk : 2 ≤ k) :
    phi_point κ q ![2 * (k : ℤ), 0, 0] ≤
      (q / (8 * κ)) * (Real.sqrt (3 * Real.pi) / (2 * (k : ℝ))) :=
  mul_le_mul_of_nonneg_left (axis_G_le_div k hk) hqκ

/-- Exact site-by-site proportionality between the point-charge Coulomb potential `phi_point κ q`
and a steady-counts point-source profile `s * G x` (`κ ≠ 0`, `s ≠ 0`). -/
theorem phi_point_eq_scale_counts (κ q s : ℝ) (hκ : κ ≠ 0) (hs : s ≠ 0) (x : Fin 3 → ℤ) :
    phi_point κ q x = (q / (8 * κ * s)) * (s * G x) := by
  unfold phi_point
  have hcoeff : q / (8 * κ) = (q / (8 * κ * s)) * s := by
    rw [div_mul_eq_mul_div, div_eq_div_iff (mul_ne_zero (by norm_num) hκ)
      (mul_ne_zero (mul_ne_zero (by norm_num) hκ) hs)]
    ring
  rw [hcoeff, mul_assoc]

/-- Collected statement: Gauss's law for `E_link` on the BCC net is equivalent to the steady-counts
balance with source `q * n / (8 * κ)`, `phi_point κ q` solves it on both the BCC lattice and `W`,
obeys the finite-volume divergence theorem, and inherits the on-axis `1 / ρ` far field from
`SteadyCountsOnTheNet` and `Batch3.FarFieldOfTheCounts`. -/
theorem coulomb_from_the_balance :
    -- (1) Equivalence of Gauss's law and steady-counts balance on the BCC lattice and on W
    (∀ (φ : (Fin 3 → ℤ) → ℝ) (κ q : ℝ), κ ≠ 0 → ∀ (n : (Fin 3 → ℤ) → ℝ),
      (GaussLawBCC φ κ q n ↔
        ∀ x : Fin 3 → ℤ, φ x = (1 / 8) * ∑ σ : Fin 3 → Bool, φ (x + sgn σ) + q * n x / (8 * κ)) ∧
      (GaussLawW (fun w => φ (X w)) κ q (fun w => n (X w)) ↔
        ∀ x : Fin 3 → ℤ, SameParity x →
          φ x = (1 / 8) * ∑ σ : Fin 3 → Bool, φ (x + sgn σ) + q * n x / (8 * κ))) ∧
    -- (2) Point-charge Green solution satisfies the balance, Gauss's law, and finite-volume flux
    (∀ (κ q : ℝ), κ ≠ 0 →
      GaussLawBCC (phi_point κ q) κ q delta0 ∧
      GaussLawW (fun w => phi_point κ q (X w)) κ q (fun w => delta0 (X w)) ∧
      (∀ S : Finset (Fin 3 → ℤ),
        ∑ p ∈ bccLeavingLinks S, E_link (phi_point κ q) κ p.1 (p.1 + sgn p.2) =
          ∑ x ∈ S, q * delta0 x)) ∧
    -- (3) On-axis Coulomb far field and origin value from SteadyCountsOnTheNet
    (∀ (κ q : ℝ), κ ≠ 0 →
      phi_point κ q 0 = (q / (8 * κ)) * ∑' n : ℕ, ((Nat.centralBinom n : ℝ) / 4 ^ n) ^ 3 ∧
      Tendsto (fun k : ℕ => (2 * (k : ℝ)) * phi_point κ q ![2 * (k : ℤ), 0, 0])
        atTop (𝓝 (q / (4 * κ * Real.pi))) ∧
      Tendsto (fun k : ℕ => (k : ℝ) * phi_point κ q ![2 * (k : ℤ), 0, 0])
        atTop (𝓝 (q / (8 * κ * Real.pi))) ∧
      Tendsto (fun k : ℕ => phi_point κ q ![2 * (k : ℤ), 0, 0]) atTop (𝓝 0)) :=
  ⟨fun φ κ q hκ n => ⟨gaussBCC_iff_balance φ κ q hκ n, gaussW_iff_parity_balance φ κ q hκ n⟩,
   fun κ q hκ =>
     ⟨phi_point_gaussBCC κ q hκ, phi_point_gaussW κ q hκ,
      fun S => gauss_flux_leaving (phi_point κ q) κ q delta0 (phi_point_gaussBCC κ q hκ) S⟩,
   fun κ q hκ =>
     ⟨phi_point_at_origin κ q, tendsto_doubled_axis_phi_point κ q hκ,
      tendsto_cube_axis_phi_point κ q hκ, tendsto_axis_phi_point_zero κ q⟩⟩

end

end Physics.Gravity.CoulombFromTheBalance

#print axioms Physics.Gravity.CoulombFromTheBalance.coulomb_from_the_balance
