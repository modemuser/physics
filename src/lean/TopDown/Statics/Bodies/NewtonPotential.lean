import TopDown.Statics.Green.GreenFunction
import TopDown.Statics.Rule.PairBridgeFromWalkers

/-!
# The M/r profile from the counts (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** STA-008, STA-009, STA-033
**Shows:**
- Formalises top-down statements including balance_diff, balance_sum, potential_harmonic_of_balance, potential_harmonic_agrees, bcc_total, avg_potential.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Statics.Bodies.NewtonPotential

open TopDown.Statics.Rule.Schwarzschild TopDown.Statics.Rule.PairEvents TopDown.Statics.Rule.Defs TopDown.Statics.Rule.PairBridgeFromWalkers TopDown.Statics.Green.GreenFunction Finset Filter Topology

noncomputable section

/-! ### The one-cell algebra of Stage 6 -/

/-- **Stage 6's balance at one cell.** If ticks `τx = (1 − k)·Aτ` and heat `ηx = Aη + k·Aτ`, where
`Aτ`, `Aη` are the mean inflows, then `ηx − τx = (Aη − Aτ) + 2k·Aτ`: the difference is carried by the
hop, plus twice the converted ticks. -/
lemma balance_diff {τx ηx k Aτ Aη : ℝ} (ht : τx = (1 - k) * Aτ) (hh : ηx = Aη + k * Aτ) :
    ηx - τx = (Aη - Aτ) + 2 * k * Aτ := by rw [ht, hh]; ring

/-- ...and the total is carried by the hop alone: `τx + ηx = Aτ + Aη`. -/
lemma balance_sum {τx ηx k Aτ Aη : ℝ} (ht : τx = (1 - k) * Aτ) (hh : ηx = Aη + k * Aτ) :
    τx + ηx = Aτ + Aη := by rw [ht, hh]; ring

/-- **Stage 6's `potential_harmonic`, re-derived from `balance_diff`.** Same statement as
`Physics.potential_harmonic`; the two agree (`potential_harmonic_agrees`). -/
theorem potential_harmonic_of_balance {ι : Type*} [Fintype ι] {P : ι → ι → ℝ} {b k : ι → ℝ}
    {lam : ℝ} {τ η : ι → ℝ} (hs : MeanSteady P b k lam τ η) {x : ι} (hk : k x = 0) :
    potential lam τ η x = ∑ y, P x y * potential lam τ η y := by
  have h := balance_diff (hs.ticks x) (hs.heat x)
  rw [hk] at h
  unfold potential
  rw [show ∑ y, P x y * ((η y - τ y) / lam) = (∑ y, P x y * η y - ∑ y, P x y * τ y) / lam by
    rw [← sum_sub_distrib, sum_div]; exact sum_congr rfl (fun y _ => by ring)]
  congr 1
  linarith

theorem potential_harmonic_agrees {ι : Type*} [Fintype ι] {P : ι → ι → ℝ} {b k : ι → ℝ}
    {lam : ℝ} {τ η : ι → ℝ} (hs : MeanSteady P b k lam τ η) {x : ι} (hk : k x = 0) :
    potential_harmonic_of_balance hs hk = potential_harmonic hs hk := rfl

/-! ### A–C: the mean counts on the BCC lattice -/

/-- **Mean steady state on the infinite BCC lattice** (Stage 6's `MeanSteady`, our reading).
Ticks and heat arrive by the type-blind hop (`avg`, 8 neighbours, `1/8` each); a tick arriving at
`x` turns into heat with probability `k x`. Far away the densities take the reservoir value `λ`. -/
structure BCCSteady (k : Z3 → ℝ) (lam : ℝ) (τ η : Z3 → ℝ) : Prop where
  ticks : ∀ x, τ x = (1 - k x) * avg τ x
  heat : ∀ x, η x = avg η x + k x * avg τ x
  far_ticks : Tendsto τ cofinite (𝓝 lam)
  far_heat : Tendsto η cofinite (𝓝 lam)

variable {k : Z3 → ℝ} {lam : ℝ} {τ η : Z3 → ℝ}

/-- **One κ on BCC.** Total density `τ + η = 2λ` everywhere, whatever the matter. -/
theorem bcc_total (hs : BCCSteady k lam τ η) : ∀ x, τ x + η x = 2 * lam := by
  have hz := harmonic_tendsto_zero (f := fun y => τ y + η y - 2 * lam)
    (fun x => by
      rw [avg_sub, avg_add, avg_const]
      have := balance_sum (hs.ticks x) (hs.heat x)
      linarith)
    (by
      have := (hs.far_ticks.add hs.far_heat).sub_const (2 * lam)
      rwa [show lam + lam - 2 * lam = 0 by ring] at this)
  intro x
  have := hz x
  linarith

lemma avg_potential (x : Z3) :
    avg (potential lam τ η) x = (avg η x - avg τ x) / lam := by
  unfold avg potential
  rw [← sum_div, sum_sub_distrib]
  ring

/-- **`potential_harmonic` on BCC.** Off matter, `U` equals the mean of its 8 neighbours. -/
theorem bcc_harmonic (hs : BCCSteady k lam τ η) {x : Z3} (hk : k x = 0) :
    potential lam τ η x = avg (potential lam τ η) x := by
  have h := balance_diff (hs.ticks x) (hs.heat x)
  rw [hk] at h
  rw [avg_potential]
  unfold potential
  congr 1
  linarith

/-- The source strength read off the counts: `Q = 2·k(0)·avg τ(0)/λ`, twice the ticks converted at
the source per unit reservoir density. -/
def source (k : Z3 → ℝ) (lam : ℝ) (τ : Z3 → ℝ) : ℝ := 2 * k 0 * avg τ 0 / lam

/-- **Poisson at the source.** `U(0) − avg U(0) = Q`. -/
theorem bcc_source (hs : BCCSteady k lam τ η) (hlam : lam ≠ 0) :
    potential lam τ η 0 - avg (potential lam τ η) 0 = source k lam τ := by
  have h := balance_diff (hs.ticks 0) (hs.heat 0)
  rw [avg_potential]
  unfold potential source
  field_simp
  linarith

/-- `U → 0` at infinity (the reservoir's potential). -/
theorem bcc_potential_tendsto (hs : BCCSteady k lam τ η) :
    Tendsto (potential lam τ η) cofinite (𝓝 0) := by
  have := (hs.far_heat.sub hs.far_ticks).div_const lam
  rw [sub_self, zero_div] at this
  exact this

/-- **Uniqueness: the counts' potential is `Q·G`** (point source at the origin). -/
theorem U_eq_QG (hs : BCCSteady k lam τ η) (hlam : lam ≠ 0) (hk : ∀ x, x ≠ 0 → k x = 0) :
    ∀ x, potential lam τ η x = source k lam τ * G x :=
  eq_smul_G (fun x hx => bcc_harmonic hs (hk x hx)) (bcc_source hs hlam)
    (bcc_potential_tendsto hs)

/-! ### Clock and ruler read off a cell -/

/-- The clock read off cell `x`: ticks over heat. -/
def clockAt (τ η : Z3 → ℝ) (x : Z3) : ℝ := τ x / η x

/-- The ruler read off cell `x`: the steady node count of Stage 6's pair rates over `n₀`. -/
def rulerAt (n₀ : ℝ) (τ η : Z3 → ℝ) (x : Z3) : ℝ :=
  nstar (1 / 6) ((1 / 4) / (6 * n₀)) (η x) (τ x + η x) / n₀

theorem clockAt_eq (hs : BCCSteady k lam τ η) (hlam : 0 < lam) (x : Z3) :
    clockAt τ η x = Nr (potential lam τ η x) := by
  obtain ⟨ht, hh, -⟩ := site_bridge hlam (bcc_total hs) x
  unfold clockAt Nr
  rw [ht, hh, mul_div_mul_left _ _ hlam.ne']

theorem rulerAt_eq (hs : BCCSteady k lam τ η) (hlam : 0 < lam) {n₀ : ℝ} (hn₀ : 0 < n₀) (x : Z3) :
    rulerAt n₀ τ η x = Lr (potential lam τ η x) := by
  obtain ⟨-, hh, -⟩ := site_bridge hlam (bcc_total hs) x
  unfold rulerAt nstar Lr
  rw [bcc_total hs x, hh]
  field_simp
  ring

/-! ### Elementary bounds on the rule -/

lemma Nr_sub_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) : |Nr u - Nr v| ≤ |u - v| := by
  have hp : 0 < (1 + u / 2) * (1 + v / 2) := by positivity
  have h1 : 1 ≤ (1 + u / 2) * (1 + v / 2) := by nlinarith
  have e : Nr u - Nr v = (v - u) / ((1 + u / 2) * (1 + v / 2)) := by
    unfold Nr Tr Hr
    field_simp
    ring
  rw [e, abs_div, abs_of_pos hp, abs_sub_comm]
  exact div_le_self (abs_nonneg _) h1

lemma Lr_sub_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (h4 : u + v ≤ 4) :
    |Lr u - Lr v| ≤ 2 * |u - v| := by
  have e : Lr u - Lr v = (u - v) * (1 + (u + v) / 4) := by unfold Lr Hr; ring
  rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 + (u + v) / 4)]
  have : 1 + (u + v) / 4 ≤ 2 := by linarith
  nlinarith [abs_nonneg (u - v)]

lemma Nr_lin_le {v : ℝ} (hv : 0 ≤ v) : |Nr v - (1 - v)| ≤ v ^ 2 := by
  have hp : 0 < 1 + v / 2 := by positivity
  have e : Nr v - (1 - v) = v ^ 2 / 2 / (1 + v / 2) := by
    unfold Nr Tr Hr
    field_simp
    ring
  rw [e, abs_of_nonneg (by positivity)]
  calc v ^ 2 / 2 / (1 + v / 2) ≤ v ^ 2 / 2 := div_le_self (by positivity) (by linarith)
    _ ≤ v ^ 2 := by nlinarith [sq_nonneg v]

lemma Lr_lin_le {v : ℝ} : |Lr v - (1 + v)| ≤ v ^ 2 := by
  have e : Lr v - (1 + v) = v ^ 2 / 4 := by unfold Lr Hr; ring
  rw [e, abs_of_nonneg (by positivity)]
  nlinarith [sq_nonneg v]

/-! ### G: the end theorem -/

/-- **Run 933 end theorem: isotropic Schwarzschild far from a point of matter, with `r = |x|`.**

The only geometric input is the BCC lattice in space (`eucl`) and its type-blind hop; the only named
hypothesis is F (`BCCGreenAsymptotics cBCC`, textbook, `c = 2/π`). The mass is read off the counts:
`M = c·Q`, `Q = 2·k(0)·avg τ(0)/λ`. Then:

1. the potential from the counts is `U = Q·G` (unique);
2. clock = `N(U)`, ruler = `L(U)` at every cell;
3. **exact**: at every cell with `0 < U < 2`, S1 and S2 hold at `u = U(x)`, i.e. at `r_eff = M/U(x)`;
4. **far field**: for every `ε > 0` there is `R` such that every BCC site with `|x| ≥ R` has
   `|U(x)·|x| − M| ≤ ε` (so `r_eff/|x| → 1`), and its clock and ruler are within `ε/|x|` of
   isotropic Schwarzschild's `N(M/|x|)`, `L(M/|x|)` and of the leading-order forms
   `1 − M/|x|`, `1 + M/|x|`. -/
theorem schwarzschild_far_field (hs : BCCSteady k lam τ η) (hlam : 0 < lam)
    (hk : ∀ x, x ≠ 0 → k x = 0) (hk0 : 0 ≤ k 0) (hτ : ∀ x, 0 ≤ τ x)
    {n₀ : ℝ} (hn₀ : 0 < n₀) (hF : BCCGreenAsymptotics cBCC) :
    let Q := source k lam τ
    let M := cBCC * Q
    (∀ x, potential lam τ η x = Q * G x) ∧
    (∀ x, clockAt τ η x = Nr (potential lam τ η x) ∧
      rulerAt n₀ τ η x = Lr (potential lam τ η x)) ∧
    (∀ x, 0 < M → 0 < potential lam τ η x → potential lam τ η x < 2 →
      S1 M Nr Lr (potential lam τ η x) ∧ S2 M Lr (potential lam τ η x)) ∧
    (∀ ε > 0, ∃ R, ∀ x, BCC x → R ≤ eucl x →
      |potential lam τ η x * eucl x - M| ≤ ε ∧
      |clockAt τ η x - Nr (M / eucl x)| ≤ ε / eucl x ∧
      |rulerAt n₀ τ η x - Lr (M / eucl x)| ≤ ε / eucl x ∧
      |clockAt τ η x - (1 - M / eucl x)| ≤ ε / eucl x ∧
      |rulerAt n₀ τ η x - (1 + M / eucl x)| ≤ ε / eucl x) := by
  intro Q M
  have hU := U_eq_QG hs hlam.ne' hk
  have hQ : 0 ≤ Q := by
    have : 0 ≤ avg τ 0 := div_nonneg (sum_nonneg (fun e _ => hτ _)) (by norm_num)
    exact div_nonneg (by positivity) hlam.le
  have hc : 0 < cBCC := by unfold cBCC; positivity
  have hM : 0 ≤ M := mul_nonneg hc.le hQ
  have hU0 : ∀ x, 0 ≤ potential lam τ η x := fun x => by rw [hU x]; exact mul_nonneg hQ (G_nonneg x)
  refine ⟨hU, fun x => ⟨clockAt_eq hs hlam x, rulerAt_eq hs hlam hn₀ x⟩,
    fun x hMpos h0 h2 => rule_is_schwarzschild hMpos h0 h2, fun ε hε => ?_⟩
  set δ := min (ε / 4) 1 with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) one_pos
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hδε : δ ≤ ε / 4 := min_le_left _ _
  obtain ⟨R0, hR0⟩ := hF (δ / (Q + 1)) (by positivity)
  refine ⟨max (max R0 1) (max (M + 1) (M ^ 2 / δ)), fun x hx hR => ?_⟩
  set r := eucl x with hr
  have hr1 : 1 ≤ r := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hR
  have hr0 : 0 < r := by linarith
  have hrM : M + 1 ≤ r := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hR
  have hrM2 : M ^ 2 / δ ≤ r := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hR
  have hG := hR0 x hx (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hR)
  set u := potential lam τ η x with hu
  set v := M / r with hv
  have hv0 : 0 ≤ v := div_nonneg hM hr0.le
  -- (b) `|U r − M| ≤ δ`
  have hb : |u * r - M| ≤ δ := by
    have e : u * r - M = Q * (r * (G x - cBCC / r)) := by
      rw [hu, hU x]; simp only [M]; field_simp; ring
    rw [e, abs_mul, abs_mul, abs_of_nonneg hQ, abs_of_pos hr0]
    have h1 : r * |G x - cBCC / r| ≤ δ / (Q + 1) := by
      rw [← hr] at hG
      calc r * |G x - cBCC / r| ≤ r * ((δ / (Q + 1)) / r) := by gcongr
        _ = δ / (Q + 1) := by field_simp
    calc Q * (r * |G x - cBCC / r|) ≤ Q * (δ / (Q + 1)) := by gcongr
      _ ≤ δ := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith
  have huv : |u - v| ≤ δ / r := by
    rw [le_div_iff₀ hr0]
    have e : (u - v) * r = u * r - M := by rw [hv]; field_simp
    calc |u - v| * r = |(u - v) * r| := by rw [abs_mul, abs_of_pos hr0]
      _ = |u * r - M| := by rw [e]
      _ ≤ δ := hb
  have hv1 : v ≤ 1 := by rw [hv, div_le_one hr0]; linarith
  have hu2 : u ≤ 2 := by
    have : u - v ≤ δ / r := le_trans (le_abs_self _) huv
    have : δ / r ≤ 1 := by rw [div_le_one hr0]; linarith
    linarith
  have hv2 : v ^ 2 ≤ δ / r := by
    rw [hv, div_pow, div_le_div_iff₀ (by positivity) hr0]
    rw [div_le_iff₀ hδ0] at hrM2
    nlinarith
  have hclock := clockAt_eq hs hlam x
  have hruler := rulerAt_eq hs hlam hn₀ x
  rw [← hu] at hclock hruler
  have hN := Nr_sub_le (hU0 x) hv0
  have hL := Lr_sub_le (hU0 x) hv0 (by linarith)
  rw [← hu] at hN hL
  have hNl := Nr_lin_le hv0
  have hLl := Lr_lin_le (v := v)
  have hδr : δ / r ≤ ε / 4 / r := div_le_div_of_nonneg_right hδε hr0.le
  have hεr : 4 * (ε / 4 / r) = ε / r := by ring
  have hεr0 : 0 ≤ ε / r := by positivity
  refine ⟨le_trans hb (by linarith), ?_, ?_, ?_, ?_⟩
  · rw [hclock]; linarith
  · rw [hruler]; linarith
  · rw [hclock]
    calc |Nr u - (1 - v)| = |(Nr u - Nr v) + (Nr v - (1 - v))| := by ring_nf
      _ ≤ |Nr u - Nr v| + |Nr v - (1 - v)| := abs_add_le _ _
      _ ≤ ε / r := by linarith
  · rw [hruler]
    calc |Lr u - (1 + v)| = |(Lr u - Lr v) + (Lr v - (1 + v))| := by ring_nf
      _ ≤ |Lr u - Lr v| + |Lr v - (1 + v)| := abs_add_le _ _
      _ ≤ ε / r := by linarith

/-! ### Stretch: the hypotheses are satisfiable (explicit witness) -/

/-- Source strength of the witness, for conversion probability `k₀` at the origin. -/
def Qw (k₀ : ℝ) : ℝ := 2 * k₀ / (1 + k₀ * (G 0 - 1))

/-- Matter: conversion probability `k₀` at the origin only. -/
def kw (k₀ : ℝ) (x : Z3) : ℝ := if x = 0 then k₀ else 0

/-- Witness ticks `λ·T(Q·G)` and heat `λ·H(Q·G)`. -/
def τw (k₀ lam : ℝ) (x : Z3) : ℝ := lam * (1 - Qw k₀ * G x / 2)
def ηw (k₀ lam : ℝ) (x : Z3) : ℝ := lam * (1 + Qw k₀ * G x / 2)

lemma avg_lin (a b : ℝ) (x : Z3) :
    avg (fun y => a * (1 + b * G y / 2)) x = a * (1 + b * avg G x / 2) := by
  have h := avg_add (fun _ => a) (fun y => a * b / 2 * G y) x
  rw [avg_const, avg_smul] at h
  calc avg (fun y => a * (1 + b * G y / 2)) x = avg (fun y => a + a * b / 2 * G y) x := by
        congr 1; funext y; ring
    _ = a + a * b / 2 * avg G x := h
    _ = a * (1 + b * avg G x / 2) := by ring

/-- **Stretch: an explicit steady state with a point of matter** (new to us). For every conversion
probability `0 ≤ k₀ < 1` at the origin and every `λ > 0`, ticks `λ(1 − U/2)` and heat `λ(1 + U/2)`
with `U = Q·G`, `Q = 2k₀/(1 + k₀(G(0) − 1))`, satisfy every hypothesis of
`schwarzschild_far_field` except F; the counts' source is `Q`, and the potential stays below the
horizon value `2` everywhere: `U ≤ U(0) = 2k₀G(0)/(1 + k₀(G(0) − 1)) < 2`. -/
theorem witness {k₀ lam : ℝ} (hk0 : 0 ≤ k₀) (hk1 : k₀ < 1) (hlam : 0 < lam) :
    BCCSteady (kw k₀) lam (τw k₀ lam) (ηw k₀ lam) ∧
    (∀ x, x ≠ 0 → kw k₀ x = 0) ∧ 0 ≤ kw k₀ 0 ∧ (∀ x, 0 ≤ τw k₀ lam x) ∧
    source (kw k₀) lam (τw k₀ lam) = Qw k₀ ∧
    (∀ x, potential lam (τw k₀ lam) (ηw k₀ lam) x = Qw k₀ * G x) ∧
    potential lam (τw k₀ lam) (ηw k₀ lam) 0 < 2 := by
  have hG1 := one_le_G0
  set D := 1 + k₀ * (G 0 - 1) with hD
  have hDpos : 0 < D := by nlinarith
  have hQ : Qw k₀ * D = 2 * k₀ := by unfold Qw; rw [← hD]; field_simp
  have hQ0 : 0 ≤ Qw k₀ := by unfold Qw; rw [← hD]; positivity
  have havgG0 : avg G 0 = G 0 - 1 := by have := G_eq 0; rw [ite_eq_left rfl] at this; linarith
  have hharm : ∀ x, x ≠ 0 → avg G x = G x := fun x hx => by
    have := G_eq x; rw [ite_eq_right hx] at this; linarith
  have hτavg : ∀ x, avg (τw k₀ lam) x = lam * (1 - Qw k₀ * avg G x / 2) := fun x => by
    have := avg_lin lam (-Qw k₀) x
    calc avg (τw k₀ lam) x = avg (fun y => lam * (1 + -Qw k₀ * G y / 2)) x := by
          congr 1; funext y; unfold τw; ring
      _ = lam * (1 - Qw k₀ * avg G x / 2) := by rw [this]; ring
  have hηavg : ∀ x, avg (ηw k₀ lam) x = lam * (1 + Qw k₀ * avg G x / 2) := fun x => avg_lin _ _ x
  have hU : ∀ x, potential lam (τw k₀ lam) (ηw k₀ lam) x = Qw k₀ * G x := fun x => by
    unfold potential τw ηw; field_simp; ring
  have hU02 : Qw k₀ * G 0 < 2 := by
    have : Qw k₀ * G 0 * D < 2 * D := by
      rw [mul_right_comm, hQ]; rw [hD]; nlinarith
    exact lt_of_mul_lt_mul_right this hDpos.le
  have hkw0 : kw k₀ 0 = k₀ := by simp [kw]
  have hkwx : ∀ x, x ≠ 0 → kw k₀ x = 0 := fun x hx => by simp [kw, hx]
  refine ⟨⟨fun x => ?_, fun x => ?_, ?_, ?_⟩, fun x hx => by simp [kw, hx], by simp [kw, hk0],
    fun x => ?_, ?_, hU, by rw [hU]; exact hU02⟩
  · rw [hτavg]
    by_cases hx : x = 0
    · subst hx; rw [hkw0]; simp only [τw]; rw [havgG0]
      linear_combination (-lam / 2) * hQ
    · rw [hkwx x hx]; simp only [τw]; rw [hharm x hx]; ring
  · rw [hηavg, hτavg]
    by_cases hx : x = 0
    · subst hx; rw [hkw0]; simp only [ηw]; rw [havgG0]
      linear_combination (lam / 2) * hQ
    · rw [hkwx x hx]; simp only [ηw]; rw [hharm x hx]; ring
  · have := (G_tendsto_zero.const_mul (Qw k₀)).div_const 2
    have := (tendsto_const_nhds (x := (1 : ℝ))).sub this
    have := this.const_mul lam
    change Tendsto (fun x => lam * (1 - Qw k₀ * G x / 2)) cofinite (𝓝 lam)
    simpa using this
  · have := (G_tendsto_zero.const_mul (Qw k₀)).div_const 2
    have := (tendsto_const_nhds (x := (1 : ℝ))).add this
    have := this.const_mul lam
    change Tendsto (fun x => lam * (1 + Qw k₀ * G x / 2)) cofinite (𝓝 lam)
    simpa using this
  · unfold τw
    have : Qw k₀ * G x ≤ Qw k₀ * G 0 := mul_le_mul_of_nonneg_left (G_le_G0 x) hQ0
    have : 0 < 1 - Qw k₀ * G x / 2 := by linarith
    positivity
  · unfold source
    rw [hτavg, havgG0, hkw0]
    have hQ' : Qw k₀ * (1 + k₀ * (G 0 - 1)) = 2 * k₀ := by rw [← hD]; exact hQ
    field_simp
    linear_combination (-1 : ℝ) * hQ'

/-- **The end theorem is not vacuous** (given F): for every `0 < k₀ < 1`, `λ > 0`, `n₀ > 0`, the
witness has positive mass `M = (2/π)·Q` and the far-field statement of `schwarzschild_far_field`
holds for it. -/
theorem far_field_witness {k₀ lam n₀ : ℝ} (hk0 : 0 < k₀) (hk1 : k₀ < 1) (hlam : 0 < lam)
    (hn₀ : 0 < n₀) (hF : BCCGreenAsymptotics cBCC) :
    0 < cBCC * Qw k₀ ∧
    ∀ ε > 0, ∃ R, ∀ x, BCC x → R ≤ eucl x →
      |potential lam (τw k₀ lam) (ηw k₀ lam) x * eucl x - cBCC * Qw k₀| ≤ ε ∧
      |clockAt (τw k₀ lam) (ηw k₀ lam) x - (1 - cBCC * Qw k₀ / eucl x)| ≤ ε / eucl x ∧
      |rulerAt n₀ (τw k₀ lam) (ηw k₀ lam) x - (1 + cBCC * Qw k₀ / eucl x)| ≤ ε / eucl x := by
  obtain ⟨hs, hk, hk0', hτ, hsrc, -, -⟩ := witness hk0.le hk1 hlam
  have hD : 0 < 1 + k₀ * (G 0 - 1) := by nlinarith [one_le_G0]
  refine ⟨mul_pos (by unfold cBCC; positivity) (by unfold Qw; positivity), fun ε hε => ?_⟩
  obtain ⟨-, -, -, hfar⟩ := schwarzschild_far_field hs hlam hk hk0' hτ hn₀ hF
  obtain ⟨R, hR⟩ := hfar ε hε
  refine ⟨R, fun x hx hRx => ?_⟩
  obtain ⟨h1, -, -, h4, h5⟩ := hR x hx hRx
  rw [hsrc] at h1 h4 h5
  exact ⟨h1, h4, h5⟩

/-! ### Second order (with F′) -/

lemma Nr_second_le {v : ℝ} (hv : 0 ≤ v) : |Nr v - (1 - v + v ^ 2 / 2)| ≤ v ^ 3 / 4 := by
  have hp : 0 < 1 + v / 2 := by positivity
  have e : Nr v - (1 - v + v ^ 2 / 2) = -(v ^ 3 / 4 / (1 + v / 2)) := by
    unfold Nr Tr Hr
    field_simp
    ring
  rw [e, abs_neg, abs_of_nonneg (by positivity)]
  exact div_le_self (by positivity) (by linarith)

lemma Lr_second (v : ℝ) : Lr v = 1 + v + v ^ 2 / 4 := by unfold Lr Hr; ring

/-- **Second order (our reading).** With the textbook `O(|x|⁻³)` error (F′), the clock and ruler read
off the counts are `1 − M/r + M²/(2r²)` and `1 + M/r + M²/(4r²)` up to `O(r⁻³)`, `r = |x|`:
isotropic Schwarzschild through second order in `M/r` (`N² = 1 − 2M/r + 2M²/r² + O(r⁻³)`, i.e.
PPN `β = 1`; `L = 1 + M/r + …`, `γ = 1`). -/
theorem schwarzschild_second_order (hs : BCCSteady k lam τ η) (hlam : 0 < lam)
    (hk : ∀ x, x ≠ 0 → k x = 0) (hk0 : 0 ≤ k 0) (hτ : ∀ x, 0 ≤ τ x)
    {n₀ : ℝ} (hn₀ : 0 < n₀) (hF3 : BCCGreenAsymptotics3 cBCC) :
    let M := cBCC * source k lam τ
    ∃ K R, ∀ x, BCC x → R ≤ eucl x →
      |clockAt τ η x - (1 - M / eucl x + (M / eucl x) ^ 2 / 2)| ≤ K / eucl x ^ 3 ∧
      |rulerAt n₀ τ η x - (1 + M / eucl x + (M / eucl x) ^ 2 / 4)| ≤ K / eucl x ^ 3 := by
  intro M
  set Q := source k lam τ with hQdef
  have hU := U_eq_QG hs hlam.ne' hk
  have hQ : 0 ≤ Q := by
    have : 0 ≤ avg τ 0 := div_nonneg (sum_nonneg (fun e _ => hτ _)) (by norm_num)
    exact div_nonneg (by positivity) hlam.le
  have hc : 0 < cBCC := by unfold cBCC; positivity
  have hM : 0 ≤ M := mul_nonneg hc.le hQ
  have hU0 : ∀ x, 0 ≤ potential lam τ η x := fun x => by rw [hU x]; exact mul_nonneg hQ (G_nonneg x)
  obtain ⟨C, R0, hR0⟩ := hF3
  set C' := max C 0 with hC'
  have hC'0 : 0 ≤ C' := le_max_right _ _
  refine ⟨2 * Q * C' + M ^ 3, max R0 (M + Q * C' + 1), fun x hx hR => ?_⟩
  set r := eucl x with hr
  have hrM : M + Q * C' + 1 ≤ r := le_trans (le_max_right _ _) hR
  have hr1 : 1 ≤ r := by nlinarith [mul_nonneg hQ hC'0]
  have hr0 : 0 < r := by linarith
  have hr3 : 0 < r ^ 3 := by positivity
  have hG := hR0 x hx (le_trans (le_max_left _ _) hR)
  rw [← hr] at hG
  set u := potential lam τ η x with hu
  set v := M / r with hv
  have hv0 : 0 ≤ v := div_nonneg hM hr0.le
  have huv : |u - v| ≤ Q * C' / r ^ 3 := by
    have e : u - v = Q * (G x - cBCC / r) := by rw [hu, hU x, hv]; simp only [M]; ring
    rw [e, abs_mul, abs_of_nonneg hQ, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (le_trans hG (by gcongr; exact le_max_left _ _)) hQ
  have hv1 : v ≤ 1 := by rw [hv, div_le_one hr0]; nlinarith [mul_nonneg hQ hC'0]
  have hr13 : r ≤ r ^ 3 := by
    calc r = r ^ 1 := (pow_one r).symm
      _ ≤ r ^ 3 := pow_le_pow_right₀ hr1 (by norm_num)
  have hu2 : u ≤ 2 := by
    have h1 : u - v ≤ Q * C' / r ^ 3 := le_trans (le_abs_self _) huv
    have h2 : Q * C' / r ^ 3 ≤ 1 := by rw [div_le_one hr3]; nlinarith
    linarith
  have hv3 : v ^ 3 = M ^ 3 / r ^ 3 := by rw [hv, div_pow]
  have hclock := clockAt_eq hs hlam x
  have hruler := rulerAt_eq hs hlam hn₀ x
  rw [← hu] at hclock hruler
  have hN := Nr_sub_le (hU0 x) hv0
  have hL := Lr_sub_le (hU0 x) hv0 (by linarith)
  rw [← hu] at hN hL
  have hN2 := Nr_second_le hv0
  have hK : (2 * Q * C' + M ^ 3) / r ^ 3 = 2 * (Q * C' / r ^ 3) + M ^ 3 / r ^ 3 := by ring
  have hM3 : 0 ≤ M ^ 3 / r ^ 3 := by positivity
  have hQC : 0 ≤ Q * C' / r ^ 3 := by positivity
  refine ⟨?_, ?_⟩
  · rw [hclock, hK]
    calc |Nr u - (1 - v + v ^ 2 / 2)| = |(Nr u - Nr v) + (Nr v - (1 - v + v ^ 2 / 2))| := by ring_nf
      _ ≤ |Nr u - Nr v| + |Nr v - (1 - v + v ^ 2 / 2)| := abs_add_le _ _
      _ ≤ 2 * (Q * C' / r ^ 3) + M ^ 3 / r ^ 3 := by rw [hv3] at hN2; linarith
  · rw [hruler, hK, ← Lr_second]
    linarith

end

end TopDown.Statics.Bodies.NewtonPotential
