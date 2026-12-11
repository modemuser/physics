import Mathlib
import Physics.Counts.ThreeCoordinates
import Mixed.Counts.ThePairAcrossTheWall

/-!
# Two smearings or one

**Records:** CRY-1354
**Shows:**
- Proves the main results (finite_alt_geom_sum, hasSum_alt_fermi_vac, hasSum_alt_fermi_exc, two_smearings_agree_on_mode, smearing_differences) on the module's objects.
**Does not show:**
- Relies on imported bottom-up and top-down interfaces; does not derive the top-down target premises internally.
**Rests on:** none (mathematics only)
-/

namespace Mixed.Gravity.TwoSmearingsOrOne

open Complex Real Matrix
open Physics.Counts.ThreeCoordinates
open Mixed.Counts.ThePairAcrossTheWall

/-! ## §1 Finite and infinite alternating image sums (`[known math]`) -/

/-- Exact finite-`N` alternating geometric sum identity:
`∑_{k < N} (-x)^k = (1 - (-x)^N) / (1 + x)`. -/
theorem finite_alt_geom_sum (x : ℝ) (hx : 1 + x ≠ 0) (N : ℕ) :
    (∑ k ∈ Finset.range N, (-x) ^ k) = (1 - (-x) ^ N) / (1 + x) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    field_simp [hx]
    ring

/-- Infinite alternating image sum for the empty/ground entry `(0, 0)` at `x = exp(-β E) < 1`:
`∑' k, (-1)^k exp(-k β E) = 1 / (1 + exp(-β E))`. -/
theorem hasSum_alt_fermi_vac {β E : ℝ} (hβ : 0 < β) (hE : 0 < E) :
    HasSum (fun k : ℕ => (-1 : ℝ) ^ k * Real.exp (-((k : ℝ) * β * E)))
      (1 / (1 + Real.exp (-β * E))) := by
  have hlt : Real.exp (-β * E) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hpos : 0 < Real.exp (-β * E) := Real.exp_pos _
  have hnorm : ‖-Real.exp (-β * E)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_neg, abs_of_pos hpos]
    exact hlt
  have hgeom := hasSum_geometric_of_norm_lt_one hnorm
  have h_eq : (fun k : ℕ => (-Real.exp (-β * E)) ^ k) =
      (fun k : ℕ => (-1 : ℝ) ^ k * Real.exp (-((k : ℝ) * β * E))) := by
    ext k
    rw [show -Real.exp (-β * E) = (-1 : ℝ) * Real.exp (-β * E) by ring, mul_pow]
    congr 1
    rw [← Real.exp_nat_mul]
    congr 1; ring
  have hden : (1 - -Real.exp (-β * E))⁻¹ = 1 / (1 + Real.exp (-β * E)) := by
    rw [inv_eq_one_div, show 1 - -Real.exp (-β * E) = 1 + Real.exp (-β * E) by ring]
  rw [h_eq, hden] at hgeom
  exact hgeom

/-- Infinite alternating image sum for the excited occupancy entry `(1, 1)` at `x = exp(-β E) < 1`:
`∑' k, (-1)^k exp(-(k + 1) β E) = 1 / (exp(β E) + 1)`. -/
theorem hasSum_alt_fermi_exc {β E : ℝ} (hβ : 0 < β) (hE : 0 < E) :
    HasSum (fun k : ℕ => (-1 : ℝ) ^ k * Real.exp (-(((k + 1 : ℕ) : ℝ) * β * E)))
      (1 / (Real.exp (β * E) + 1)) := by
  have hvac := hasSum_alt_fermi_vac hβ hE
  have hmul := hvac.mul_left (Real.exp (-β * E))
  have hfn : (fun k : ℕ => Real.exp (-β * E) * ((-1 : ℝ) ^ k * Real.exp (-((k : ℝ) * β * E)))) =
      (fun k : ℕ => (-1 : ℝ) ^ k * Real.exp (-(((k + 1 : ℕ) : ℝ) * β * E))) := by
    ext k
    have hexp : Real.exp (-β * E) * Real.exp (-((k : ℝ) * β * E)) =
        Real.exp (-(((k + 1 : ℕ) : ℝ) * β * E)) := by
      rw [← Real.exp_add]
      congr 1; push_cast; ring
    calc Real.exp (-β * E) * ((-1 : ℝ) ^ k * Real.exp (-((k : ℝ) * β * E)))
        = (-1 : ℝ) ^ k * (Real.exp (-β * E) * Real.exp (-((k : ℝ) * β * E))) := by ring
      _ = (-1 : ℝ) ^ k * Real.exp (-(((k + 1 : ℕ) : ℝ) * β * E)) := by rw [hexp]
  have hrhs : Real.exp (-β * E) * (1 / (1 + Real.exp (-β * E))) = 1 / (Real.exp (β * E) + 1) := by
    have hp : 0 < Real.exp (β * E) := Real.exp_pos _
    have h1 : Real.exp (-β * E) = (Real.exp (β * E))⁻¹ := by
      rw [show -β * E = -(β * E) by ring, Real.exp_neg]
    rw [h1]
    have hden1 : 1 + (Real.exp (β * E))⁻¹ ≠ 0 := by positivity
    have hden2 : Real.exp (β * E) + 1 ≠ 0 := by positivity
    field_simp [hp.ne', hden1, hden2]
  rw [hfn, hrhs] at hmul
  exact hmul

/-! ## §2 Equivalence of the two smearings for a single mode on the chart (`[model theorem]`) -/

/-- For any mode `(E, κ)` (`E > 0`, `κ > 0`, `β = 2π/κ`), Batch 20's partial trace
`partialTraceB (rhoPair h_m ph)` over the mirror subsystem equals the `2 × 2` diagonal matrix
whose entries are the `T3` alternating imaginary-time image sums (`∑ (-1)^k e^{-k β E}` and
`∑ (-1)^k e^{-(k+1) β E}`). -/
theorem two_smearings_agree_on_mode (E κ ph : ℝ) (hE : 0 < E) (hκ : 0 < κ) :
    let β := 2 * Real.pi / κ
    let h_m := Hinge.ofPhi (-Real.pi * E / κ)
    partialTraceB (rhoPair h_m ph) =
      !![((∑' k : ℕ, (-1 : ℝ) ^ k * Real.exp (-((k : ℝ) * β * E)) : ℝ) : ℂ), 0;
         0, ((∑' k : ℕ, (-1 : ℝ) ^ k * Real.exp (-(((k + 1 : ℕ) : ℝ) * β * E)) : ℝ) : ℂ)] := by
  intro β h_m
  have hβ : 0 < β := div_pos (mul_pos two_pos Real.pi_pos) hκ
  have h_exc_tsum : (∑' k : ℕ, (-1 : ℝ) ^ k * Real.exp (-(((k + 1 : ℕ) : ℝ) * β * E))) =
      1 / (Real.exp (β * E) + 1) := (hasSum_alt_fermi_exc hβ hE).tsum_eq
  have h_vac_tsum : (∑' k : ℕ, (-1 : ℝ) ^ k * Real.exp (-((k : ℝ) * β * E))) =
      1 / (1 + Real.exp (-β * E)) := (hasSum_alt_fermi_vac hβ hE).tsum_eq
  have h_omega : h_m.omega = 1 / (Real.exp (β * E) + 1) := by
    have hm := mode_hinge_fermi_factor E κ hκ
    have harg : E / (κ / (2 * Real.pi)) = β * E := by
      dsimp [β]; field_simp [hκ.ne']
    rwa [harg] at hm
  have h_alpha : h_m.alpha = 1 / (1 + Real.exp (-β * E)) := by
    have hsum : h_m.alpha + h_m.omega = 1 := h_m.sum_one
    have hpos : 0 < Real.exp (β * E) := Real.exp_pos _
    have hneg : Real.exp (-β * E) = (Real.exp (β * E))⁻¹ := by
      rw [show -β * E = -(β * E) by ring, Real.exp_neg]
    have h1 : 1 / (1 + Real.exp (-β * E)) + 1 / (Real.exp (β * E) + 1) = 1 := by
      rw [hneg]
      have hd1 : 1 + (Real.exp (β * E))⁻¹ ≠ 0 := by positivity
      have hd2 : Real.exp (β * E) + 1 ≠ 0 := by positivity
      field_simp [hpos.ne', hd1, hd2]
    linarith [h_omega]
  rw [partialTraceB_rhoPair, h_exc_tsum, h_vac_tsum, ← h_omega, ← h_alpha]

/-! ## §3 Where the two smearings DIFFER (`[known math]` / `[model theorem]`) -/

/-- (a) **Uniform stack-projection smearing vs partial trace:** projecting a uniform superposed coil
across `2` orthogonal levels yields `!![1/2, 0; 0, 1/2]` (`φ = 0`), which differs from
`partialTraceB (rhoPair h ph)` for EVERY point with `h.phi ≠ 0` (in particular every `E > 0`).
(b) **Unsigned (bosonic) image sum vs `partialTraceB`:** without alternating fermion signs `(-1)^k`,
`∑' k, exp(-(k+1) β E) = exp(-β E) / (1 - exp(-β E)) > 1` whenever `exp(-β E) > 1/2`, which can
NEVER match the trace-1 matrix `partialTraceB (rhoPair h ph)` (`h.omega < 1`). -/
theorem smearing_differences :
    (∀ h : Hinge, ∀ ph : ℝ,
      h.phi ≠ 0 → partialTraceB (rhoPair h ph) ≠ !![(1 / 2 : ℂ), 0; 0, (1 / 2 : ℂ)]) ∧
    (∀ x : ℝ, 1 / 2 < x → x < 1 →
      1 < (∑' k : ℕ, x ^ (k + 1)) ∧
      ∀ h : Hinge, h.omega < 1) := by
  refine ⟨?_, ?_⟩
  · intro h ph hphi hmat
    have htr := partialTraceB_rhoPair h ph
    rw [htr] at hmat
    have h00 : (h.alpha : ℂ) = (1 / 2 : ℂ) := congrArg (fun M => M 0 0) hmat
    have h11 : (h.omega : ℂ) = (1 / 2 : ℂ) := congrArg (fun M => M 1 1) hmat
    have ha : h.alpha = 1 / 2 := Complex.ofReal_injective (by simpa using h00)
    have ho : h.omega = 1 / 2 := Complex.ofReal_injective (by simpa using h11)
    have hpeq : h.phi = 0 := ((Hinge.empty_space_iff h).mp (ha.trans ho.symm)).2.2.1
    exact hphi hpeq
  · intro x hx1 hx2
    have hpos : 0 < x := by linarith
    have hnorm : ‖x‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos hpos]; exact hx2
    have hg := (hasSum_geometric_of_norm_lt_one hnorm).mul_left x
    have hfn : (fun k : ℕ => x * x ^ k) = (fun k : ℕ => x ^ (k + 1)) := by
      ext k; ring
    rw [hfn] at hg
    have hts : (∑' k : ℕ, x ^ (k + 1)) = x * (1 - x)⁻¹ := hg.tsum_eq
    have h1mx : 0 < 1 - x := by linarith
    have hgt : 1 < x * (1 - x)⁻¹ := by
      rw [← div_eq_mul_inv, one_lt_div h1mx]
      linarith
    exact ⟨hts ▸ hgt, fun h => h.omega_lt_one⟩

end Mixed.Gravity.TwoSmearingsOrOne

#print axioms Mixed.Gravity.TwoSmearingsOrOne.finite_alt_geom_sum
#print axioms Mixed.Gravity.TwoSmearingsOrOne.hasSum_alt_fermi_vac
#print axioms Mixed.Gravity.TwoSmearingsOrOne.hasSum_alt_fermi_exc
#print axioms Mixed.Gravity.TwoSmearingsOrOne.two_smearings_agree_on_mode
#print axioms Mixed.Gravity.TwoSmearingsOrOne.smearing_differences
