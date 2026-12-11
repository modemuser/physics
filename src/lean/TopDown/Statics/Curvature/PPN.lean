import Mathlib

/-!
# The post-Newtonian parameters of the model: the matching, machine-checked (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** STA-059
**Shows:**
- Formalises top-down statements including toStandard_retarded, ppn_eq_iff, gr_control, scalar_wave_params, label_params, stratified.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Statics.Curvature.PPN

noncomputable section

/-- A metric at first post-Newtonian order, as coefficients of the standard potentials:
`g₀₀ = −1 + 2U + uu·U² + w·Φ_W + p1·Φ₁ + p2·Φ₂ + p3·Φ₃ + p4·Φ₄ + a·A + b·B + chi·χ,tt`,
`g₀ⱼ = v·Vⱼ + wv·Wⱼ + chi0·χ,tj`, `gᵢⱼ = (1 + c·U)δᵢⱼ`. -/
@[ext] structure Metric where
  c : ℝ
  uu : ℝ
  w : ℝ
  p1 : ℝ
  p2 : ℝ
  p3 : ℝ
  p4 : ℝ
  a : ℝ
  b : ℝ
  chi : ℝ
  v : ℝ
  wv : ℝ
  chi0 : ℝ

/-- The ten PPN parameters. -/
@[ext] structure Params where
  γ : ℝ
  β : ℝ
  ξ : ℝ
  α₁ : ℝ
  α₂ : ℝ
  α₃ : ℝ
  ζ₁ : ℝ
  ζ₂ : ℝ
  ζ₃ : ℝ
  ζ₄ : ℝ

/-- **The PPN metric** in the standard gauge, at rest in the preferred frame (Will 2014, Box 2). -/
def ppn (p : Params) : Metric where
  c := 2 * p.γ
  uu := -2 * p.β
  w := -2 * p.ξ
  p1 := 2 * p.γ + 2 + p.α₃ + p.ζ₁ - 2 * p.ξ
  p2 := 2 * (3 * p.γ - 2 * p.β + 1 + p.ζ₂ + p.ξ)
  p3 := 2 * (1 + p.ζ₃)
  p4 := 2 * (3 * p.γ + 3 * p.ζ₄ - 2 * p.ξ)
  a := -(p.ζ₁ - 2 * p.ξ)
  b := 0
  chi := 0
  v := -(1 / 2) * (4 * p.γ + 3 + p.α₁ - p.α₂ + p.ζ₁ - 2 * p.ξ)
  wv := -(1 / 2) * (1 + p.α₂ - p.ζ₁ + 2 * p.ξ)
  chi0 := 0

/-- **A change of time coordinate** `t ↦ t + λ·χ,t`: `g₀₀` changes by `−2λ·χ,tt`, `g₀ⱼ` by
`−λ·χ,tj`. -/
def shiftTime (lam : ℝ) (m : Metric) : Metric :=
  { m with chi := m.chi - 2 * lam, chi0 := m.chi0 - lam }

/-- **The superpotential in standard potentials**: `χ,tt = A + B − Φ₁`, `χ,tj = Vⱼ − Wⱼ`. -/
def expandChi (m : Metric) : Metric :=
  { m with a := m.a + m.chi, b := m.b + m.chi, p1 := m.p1 - m.chi, chi := 0,
           v := m.v + m.chi0, wv := m.wv - m.chi0, chi0 := 0 }

/-- **From conserved density to rest-mass density**: `2U* = 2U + Φ₁ + 6γ·Φ₂`, with `2γ = c`. -/
def toRestDensity (m : Metric) : Metric :=
  { m with p1 := m.p1 + 1, p2 := m.p2 + 3 * m.c }

/-- From a frame in which the potential is retarded to the standard PPN form: shift the time so
that the `B` term goes, expand the superpotential, write the density as rest-mass density. -/
def toStandard (m : Metric) : Metric := toRestDensity (expandChi (shiftTime (m.chi / 2) m))

/-- A metric with a retarded potential `V = U − ½χ,tt` in `g₀₀ = −1 + 2V − 2V²` and
`gᵢⱼ = (1 + 2V)δᵢⱼ`, written with the conserved density: kinetic coefficient `kin`, cross
coefficient `cross`, internal energy `ie`, pressure `pr`, and `g₀ⱼ = vec·Vⱼ`. -/
def retarded (kin cross ie pr vec : ℝ) : Metric where
  c := 2
  uu := -2
  w := 0
  p1 := kin
  p2 := cross
  p3 := ie
  p4 := pr
  a := 0
  b := 0
  chi := -1
  v := vec
  wv := 0
  chi0 := 0

/-- General relativity in harmonic gauge: the source is energy plus stress,
`σ = ρ*(1 + (3/2)v² − U + Π + 3p/ρ*)`, and `g₀ⱼ = −4Vⱼ`. -/
def grHarmonic : Metric := retarded 3 (-2) 2 6 (-4)

/-- The model without the label: no rise of the source with speed, half the potential of the
others, no internal energy or pressure, `g₀ⱼ = 0`. -/
def modelScalar : Metric := retarded 0 (-1) 0 0 0

/-- The model with the label read as `g₀ⱼ = −4Vⱼ`. -/
def modelLabel : Metric := retarded 0 (-1) 0 0 (-4)

/-- The standard form of a metric with a retarded potential. -/
lemma toStandard_retarded (kin cross ie pr vec : ℝ) :
    toStandard (retarded kin cross ie pr vec) =
      { c := 2, uu := -2, w := 0, p1 := kin + 1, p2 := cross + 6, p3 := ie, p4 := pr, a := 0, b := 0,
        chi := 0, v := vec + 1 / 2, wv := -(1 / 2), chi0 := 0 } := by
  ext <;> simp [toStandard, toRestDensity, expandChi, shiftTime, retarded] <;> ring

/-- Solving the PPN form for its parameters: a standard-form metric with these coefficients is
the PPN metric of exactly one set of parameters. -/
lemma ppn_eq_iff (p : Params) (kin cross ie pr vec : ℝ) :
    ppn p = toStandard (retarded kin cross ie pr vec) ↔
      p.γ = 1 ∧ p.β = 1 ∧ p.ξ = 0 ∧ p.ζ₁ = 0 ∧ p.α₂ = 0 ∧ p.α₁ = -8 - 2 * vec ∧
      p.α₃ = kin - 3 ∧ p.ζ₂ = (cross + 2) / 2 ∧ p.ζ₃ = (ie - 2) / 2 ∧ p.ζ₄ = (pr - 6) / 6 := by
  rw [toStandard_retarded]
  constructor
  · intro h
    have hc := congrArg Metric.c h
    have huu := congrArg Metric.uu h
    have hw := congrArg Metric.w h
    have hp1 := congrArg Metric.p1 h
    have hp2 := congrArg Metric.p2 h
    have hp3 := congrArg Metric.p3 h
    have hp4 := congrArg Metric.p4 h
    have ha := congrArg Metric.a h
    have hv := congrArg Metric.v h
    have hwv := congrArg Metric.wv h
    simp only [ppn] at hc huu hw hp1 hp2 hp3 hp4 ha hv hwv
    have hγ : p.γ = 1 := by linarith
    have hβ : p.β = 1 := by linarith
    have hξ : p.ξ = 0 := by linarith
    have hζ₁ : p.ζ₁ = 0 := by linarith
    have hα₂ : p.α₂ = 0 := by linarith
    refine ⟨hγ, hβ, hξ, hζ₁, hα₂, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨hγ, hβ, hξ, hζ₁, hα₂, hα₁, hα₃, hζ₂, hζ₃, hζ₄⟩
    ext <;> simp [ppn, hγ, hβ, hξ, hζ₁, hα₂, hα₁, hα₃, hζ₂, hζ₃, hζ₄] <;> ring

/-- **Control: general relativity.** Harmonic gauge, taken through the same steps, is the PPN
metric with `γ = β = 1` and every other parameter zero, and of no other parameters. -/
theorem gr_control (p : Params) :
    ppn p = toStandard grHarmonic ↔
      p.γ = 1 ∧ p.β = 1 ∧ p.ξ = 0 ∧ p.ζ₁ = 0 ∧ p.α₂ = 0 ∧ p.α₁ = 0 ∧
      p.α₃ = 0 ∧ p.ζ₂ = 0 ∧ p.ζ₃ = 0 ∧ p.ζ₄ = 0 := by
  unfold grHarmonic
  rw [ppn_eq_iff]
  norm_num

/-- **The model without the label**: `α₁ = −8`, `α₂ = 0`, `α₃ = −3`, `ζ₂ = ½`, `ζ₃ = ζ₄ = −1`,
with `γ = β = 1` and `ξ = ζ₁ = 0`. -/
theorem scalar_wave_params (p : Params) :
    ppn p = toStandard modelScalar ↔
      p.γ = 1 ∧ p.β = 1 ∧ p.ξ = 0 ∧ p.ζ₁ = 0 ∧ p.α₂ = 0 ∧ p.α₁ = -8 ∧
      p.α₃ = -3 ∧ p.ζ₂ = 1 / 2 ∧ p.ζ₃ = -1 ∧ p.ζ₄ = -1 := by
  unfold modelScalar
  rw [ppn_eq_iff]
  norm_num

/-- **The model with the label**: `α₁ = α₂ = 0`; the source parameters are unchanged,
`α₃ = −3`, `ζ₂ = ½`, `ζ₃ = ζ₄ = −1`. -/
theorem label_params (p : Params) :
    ppn p = toStandard modelLabel ↔
      p.γ = 1 ∧ p.β = 1 ∧ p.ξ = 0 ∧ p.ζ₁ = 0 ∧ p.α₂ = 0 ∧ p.α₁ = 0 ∧
      p.α₃ = -3 ∧ p.ζ₂ = 1 / 2 ∧ p.ζ₃ = -1 ∧ p.ζ₄ = -1 := by
  unfold modelLabel
  rw [ppn_eq_iff]
  norm_num

/-- **Stratified theories.** A metric that in some frame has `g₀ⱼ = 0` and a retarded potential in
`g₀₀`, whatever its other coefficients, has `α₁ = −4(1 + γ)` once written in the standard form
(Will and Nordtvedt 1972). -/
theorem stratified (p : Params) (m : Metric) (hchi : m.chi = -1) (hv : m.v = 0) (hwv : m.wv = 0)
    (hchi0 : m.chi0 = 0) (h : ppn p = toStandard m) :
    p.α₁ = -4 * (1 + p.γ) := by
  have h1 := congrArg Metric.v h
  have h2 := congrArg Metric.wv h
  simp only [ppn, toStandard, toRestDensity, expandChi, shiftTime, hchi, hv, hwv, hchi0] at h1 h2
  linarith

/-- The Nordtvedt parameter (Will 2014, Eq. 77): the share of gravitational self-energy by which
a body's fall departs from that of a test body. -/
def nordtvedt (p : Params) : ℝ :=
  4 * p.β - p.γ - 3 - 10 / 3 * p.ξ - p.α₁ + 2 / 3 * p.α₂ - 2 / 3 * p.ζ₁ - 1 / 3 * p.ζ₂

/-- With the label the Nordtvedt parameter is `−1/6`. -/
theorem nordtvedt_label (p : Params) (h : ppn p = toStandard modelLabel) : nordtvedt p = -(1 / 6) := by
  obtain ⟨hγ, hβ, hξ, hζ₁, hα₂, hα₁, -, hζ₂, -, -⟩ := (label_params p).mp h
  unfold nordtvedt
  rw [hγ, hβ, hξ, hζ₁, hα₂, hα₁, hζ₂]
  norm_num

/-- Without the label it is `47/6`. -/
theorem nordtvedt_scalar (p : Params) (h : ppn p = toStandard modelScalar) : nordtvedt p = 47 / 6 := by
  obtain ⟨hγ, hβ, hξ, hζ₁, hα₂, hα₁, -, hζ₂, -, -⟩ := (scalar_wave_params p).mp h
  unfold nordtvedt
  rw [hγ, hβ, hξ, hζ₁, hα₂, hα₁, hζ₂]
  norm_num

end

end TopDown.Statics.Curvature.PPN
