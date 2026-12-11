import TopDown.Horizon.HorizonTurn

/-!
# The wall's entropy from a ratio of ways (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** WAL-015, WAL-050, WAL-052, WAL-054
**Shows:**
- Formalises top-down statements including weight_is_ratio, shift_slope, weight_slope, line_slope, slope_from_ways, entropy_from_slope.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
- Before using 'temperature' say which weight is meant. The older theorems are kept and marked (25 Nov); that (ii) is exactly N^q is not proven (only for large counts).
**Rests on:** none (mathematics only)
-/

namespace TopDown.Horizon.HorizonWays

open Real

/-! ## Part 1 -/

/-- The pull of a wall of mass `M`, `κ = 1/(4M)` (`Membrane.wall_pull`). -/
noncomputable def pull (M : ℝ) : ℝ := 1 / (4 * M)

/-- Premise W, as a definition: the weight with which a wall of entropy `S` and mass `M` shows a
signal of energy `Ω`, `exp(S(M − Ω) − S(M))`. -/
noncomputable def weight (S : ℝ → ℝ) (M Ω : ℝ) : ℝ := exp (S (M - Ω) - S M)

/-- BOTTOM. With `S = ln W` the weight is the ratio of ways, after over before. -/
theorem weight_is_ratio (W : ℝ → ℝ) (hW : ∀ x, 0 < W x) (M Ω : ℝ) :
    weight (fun x => log (W x)) M Ω = W (M - Ω) / W M := by
  unfold weight
  rw [← log_div (hW _).ne' (hW _).ne', exp_log (div_pos (hW _) (hW _))]

/-- BOTTOM. If `S` has the slope `d` at `M`, the change `S(M − Ω) − S(M)` has the slope `−d` at
`Ω = 0`. -/
theorem shift_slope (S : ℝ → ℝ) (M d : ℝ) (hd : HasDerivAt S d M) :
    HasDerivAt (fun Ω => S (M - Ω) - S M) (-d) 0 := by
  have h1 : HasDerivAt (fun Ω : ℝ => M - Ω) (-1) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_sub M
  have h2 : HasDerivAt S d ((fun Ω : ℝ => M - Ω) 0) := by simpa using hd
  have := (h2.comp (0 : ℝ) h1).sub_const (S M)
  convert this using 1
  · funext x; rfl
  · ring

/-- BOTTOM. The weight itself then has the slope `−d` at `Ω = 0`, where it is one. -/
theorem weight_slope (S : ℝ → ℝ) (M d : ℝ) (hd : HasDerivAt S d M) :
    HasDerivAt (weight S M) (-d) 0 ∧ weight S M 0 = 1 := by
  constructor
  · have := (shift_slope S M d hd).exp
    unfold weight
    convert this using 1
    simp
  · unfold weight; simp

/-- BOTTOM. `Ω ↦ −2πΩ/κ` has the slope `−2π/κ` at `0`. -/
theorem line_slope (k : ℝ) : HasDerivAt (fun Ω : ℝ => -(2 * π * Ω / k)) (-(2 * π / k)) 0 := by
  have := (((hasDerivAt_id (0 : ℝ)).const_mul (2 * π)).div_const k).neg
  convert this using 1
  · funext x; simp
  · ring

/-- 1a. BOTTOM given W, R. If the change of `S` and `−2πΩ/κ(M)` have the same slope at `Ω = 0`,
then `S'(M) = 2π/κ(M) = 8πM`. -/
theorem slope_from_ways (S : ℝ → ℝ) (M : ℝ) (hM : 0 < M) (hdiff : DifferentiableAt ℝ S M)
    (hR : deriv (fun Ω => S (M - Ω) - S M) 0 = deriv (fun Ω : ℝ => -(2 * π * Ω / pull M)) 0) :
    HasDerivAt S (2 * π / pull M) M ∧ HasDerivAt S (8 * π * M) M := by
  have hd := hdiff.hasDerivAt
  rw [(shift_slope S M _ hd).deriv, (line_slope (pull M)).deriv] at hR
  have e : deriv S M = 2 * π / pull M := by linarith
  have h8 : 2 * π / pull M = 8 * π * M := by unfold pull; field_simp; ring
  rw [e] at hd
  exact ⟨hd, h8 ▸ hd⟩

/-- 1b. BOTTOM. Slope `8πx` at every `x > 0`, `S(0) = 0`, `S` continuous from the right at `0`:
then `S(M) = 4πM² = 16πM²/4` for every `M ≥ 0`, the area over four. -/
theorem entropy_from_slope (S : ℝ → ℝ) (h0 : S 0 = 0) (hcont : ContinuousWithinAt S (Set.Ici 0) 0)
    (hslope : ∀ x, 0 < x → HasDerivAt S (8 * π * x) x) (M : ℝ) (hM : 0 ≤ M) :
    S M = 4 * π * M ^ 2 ∧ S M = 16 * π * M ^ 2 / 4 := by
  have key : S M = 4 * π * M ^ 2 := by
    rcases hM.eq_or_lt with h | h
    · rw [← h, h0]; ring
    · set g : ℝ → ℝ := fun x => S x - 4 * π * x ^ 2 with hg
      have hq : ∀ x, HasDerivAt (fun y : ℝ => 4 * π * y ^ 2) (8 * π * x) x := by
        intro x
        have := (hasDerivAt_pow 2 x).const_mul (4 * π)
        convert this using 1; push_cast; ring
      have hgc : ContinuousOn g (Set.Icc 0 M) := by
        intro x hx
        rcases hx.1.eq_or_lt with h' | h'
        · rw [← h']
          exact (hcont.mono Set.Icc_subset_Ici_self).sub
            (hq 0).continuousAt.continuousWithinAt
        · exact ((hslope x h').continuousAt.sub (hq x).continuousAt).continuousWithinAt
      have hgd : ∀ x ∈ Set.Ioo 0 M, HasDerivAt g 0 x := by
        intro x hx
        have := (hslope x hx.1).sub (hq x)
        rwa [sub_self] at this
      obtain ⟨c, _hc, e⟩ := exists_hasDerivAt_eq_slope g (fun _ => 0) h hgc hgd
      have hM0 : M - 0 ≠ 0 := by linarith
      have : g M - g 0 = 0 := by
        have := e.symm
        rwa [div_eq_zero_iff, or_iff_left hM0] at this
      simp only [hg, h0] at this
      linarith
  exact ⟨key, by rw [key]; ring⟩

/-- 1c. BOTTOM. The far temperature defined as `1/S'(M) = 1/(8πM)` is `κ/(2π)`. -/
theorem far_temp (M : ℝ) (hM : 0 < M) : 1 / (8 * π * M) = pull M / (2 * π) := by
  have hp : π ≠ 0 := pi_ne_zero
  unfold pull; field_simp; ring

/-- 1c. BOTTOM. The first law follows: `T dS = dM` for every `dM`, with `dS = 8πM dM`; and
`T dS = κ/(8π) dA` with `dA = 32πM dM` (the form of `Membrane.wall_first_law`). -/
theorem first_law (M dM : ℝ) (hM : 0 < M) :
    1 / (8 * π * M) * (8 * π * M * dM) = dM ∧
      1 / (8 * π * M) * (8 * π * M * dM) = pull M / (8 * π) * (32 * π * M * dM) := by
  have hp : π ≠ 0 := pi_ne_zero
  have hM' : M ≠ 0 := hM.ne'
  unfold pull
  constructor
  · field_simp
  · field_simp; ring

/-- 1c. BOTTOM. The entropy a unit of area, `4πM²/(16πM²)`, is `1/4` for every mass: every wall
cell alike. -/
theorem quarter_every_wall (M : ℝ) (hM : 0 < M) : 4 * π * M ^ 2 / (16 * π * M ^ 2) = 1 / 4 := by
  have hp : π ≠ 0 := pi_ne_zero
  have hM' : M ≠ 0 := hM.ne'
  field_simp; ring

/-- 1c. BOTTOM. Temperature times entropy is half the mass: `(κ/(2π))·4πM² = M/2`. -/
theorem temp_times_entropy (M : ℝ) (hM : 0 < M) : pull M / (2 * π) * (4 * π * M ^ 2) = M / 2 := by
  have hp : π ≠ 0 := pi_ne_zero
  have hM' : M ≠ 0 := hM.ne'
  unfold pull; field_simp

/-- 1d. BOTTOM. The exact weight of `S = 4πx²`: `exp(S(M − Ω) − S(M)) = exp(−8πΩ(M − Ω/2))`; this
is the first-order weight `exp(−2πΩ/κ(M))` times `exp(4πΩ²)`, and is `exp(−2πΩ/κ)` with `κ` taken
at the mass `M − Ω/2` (for `0 ≤ Ω ≤ M`, `M > 0`). -/
theorem exact_weight (M Ω : ℝ) (hM : 0 < M) (_hΩ0 : 0 ≤ Ω) (hΩM : Ω ≤ M) :
    weight (fun x => 4 * π * x ^ 2) M Ω = exp (-(8 * π * Ω * (M - Ω / 2))) ∧
      exp (-(8 * π * Ω * (M - Ω / 2))) = exp (-(2 * π * Ω / pull M)) * exp (4 * π * Ω ^ 2) ∧
      exp (-(8 * π * Ω * (M - Ω / 2))) = exp (-(2 * π * Ω / pull (M - Ω / 2))) := by
  have hM' : M ≠ 0 := hM.ne'
  have hh : M - Ω / 2 ≠ 0 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · unfold weight; congr 1; ring
  · rw [← exp_add]; congr 1; unfold pull; field_simp; ring
  · congr 1; unfold pull; field_simp; ring

/-- 1d. BOTTOM. For `Ω ≠ 0` the exact weight is strictly larger than the first-order one: they
agree only as `Ω → 0`. -/
theorem exact_above_first (M Ω : ℝ) (hΩ : Ω ≠ 0) :
    exp (-(2 * π * Ω / pull M)) < exp (-(2 * π * Ω / pull M)) * exp (4 * π * Ω ^ 2) := by
  have : 1 < exp (4 * π * Ω ^ 2) := one_lt_exp_iff.mpr (by have := pi_pos; positivity)
  have hpos := exp_pos (-(2 * π * Ω / pull M))
  nlinarith

/-- 1e. BOTTOM given W and R (R rests on `HorizonTurn.half_turn_weight`, TEXTBOOK there). Premises:
W (`hW`: the weight is the ratio of ways `exp(S(M − Ω) − S(M))`); R (`hR`: its logarithm has the
slope of `−2πΩ/κ(M)` at `Ω = 0`, every `M > 0`); `S(0) = 0`; `S` differentiable at every `M > 0`
and continuous from the right at `0`. Then the entropy is the area over four for every `M ≥ 0` and
the far temperature `1/S'(M)` is `κ/(2π)` for every `M > 0`. No temperature, Boltzmann weight,
first law or wall-cells-alike is assumed. -/
theorem wall_quarter_from_ways (S : ℝ → ℝ) (w : ℝ → ℝ → ℝ)
    (hW : ∀ M Ω, w M Ω = exp (S (M - Ω) - S M))
    (hR : ∀ M, 0 < M →
      deriv (fun Ω => log (w M Ω)) 0 = deriv (fun Ω : ℝ => -(2 * π * Ω / pull M)) 0)
    (h0 : S 0 = 0) (hdiff : ∀ M, 0 < M → DifferentiableAt ℝ S M)
    (hcont : ContinuousWithinAt S (Set.Ici 0) 0) :
    (∀ M, 0 ≤ M → S M = 16 * π * M ^ 2 / 4) ∧
      (∀ M, 0 < M → 1 / deriv S M = pull M / (2 * π)) := by
  have hR' : ∀ M, 0 < M →
      deriv (fun Ω => S (M - Ω) - S M) 0 = deriv (fun Ω : ℝ => -(2 * π * Ω / pull M)) 0 := by
    intro M hM
    have e : (fun Ω => log (w M Ω)) = fun Ω => S (M - Ω) - S M := by
      funext Ω; rw [hW, log_exp]
    rw [← e]; exact hR M hM
  have hslope : ∀ x, 0 < x → HasDerivAt S (8 * π * x) x := fun x hx =>
    (slope_from_ways S x hx (hdiff x hx) (hR' x hx)).2
  refine ⟨fun M hM => (entropy_from_slope S h0 hcont hslope M hM).2, fun M hM => ?_⟩
  rw [(hslope M hM).deriv]
  exact far_temp M hM

/-! ## Part 2 -/

/-- BOTTOM. (i) with `f = Eω/α` and `T = temp = ω/α` is `exp(−E)` at every cell. -/
theorem weight_i_is_exp_E (E α ω : ℝ) (hα : α ≠ 0) (hω : ω ≠ 0) :
    exp (-(E * ω / α) / HorizonCells.temp α ω) = exp (-E) := by
  unfold HorizonCells.temp; congr 1; field_simp

/-- BOTTOM. In flat space (`α = ω`) (i) is `exp(−f)`. -/
theorem weight_i_flat (a f : ℝ) (ha : a ≠ 0) : exp (-f / HorizonCells.temp a a) = exp (-f) := by
  rw [HorizonCells.temp_flat a ha, div_one]

/-- BOTTOM. (ii): `q` bits multiply the ways by about `N^q = exp(q ln N)`, `N = α/ω`. -/
theorem weight_ii_pow (N : ℝ) (hN : 0 < N) (q : ℕ) : N ^ q = exp (q * log N) := by
  rw [exp_nat_mul, exp_log hN]

/-- BOTTOM. In flat space (ii) is `1` for every `q`: no colour is preferred. -/
theorem weight_ii_flat (a q : ℝ) (ha : a ≠ 0) : exp (q * log (a / a)) = 1 := by
  rw [div_self ha, log_one, mul_zero, exp_zero]

/-- BOTTOM. With the energy read as a count `q ≠ 0`: (i) `exp(−qN)` (temperature `1/N`) and
(ii) `exp(q ln N)` agree exactly when `ln N = −N`. -/
theorem i_ii_agree_iff (q N : ℝ) (hq : q ≠ 0) :
    exp (-q / (1 / N)) = exp (q * log N) ↔ log N = -N := by
  rw [exp_eq_exp, div_div_eq_mul_div, div_one]
  constructor
  · intro h
    have : q * (log N + N) = 0 := by linarith
    rcases mul_eq_zero.mp this with h' | h'
    · exact absurd h' hq
    · linarith
  · intro h; rw [h]; ring

/-- BOTTOM. At most one clock has `ln N = −N`, and flat space's `N = 1` does not. -/
theorem i_ii_agree_once :
    (∀ a b : ℝ, 0 < a → 0 < b → log a = -a → log b = -b → a = b) ∧ log (1 : ℝ) ≠ -1 := by
  refine ⟨fun a b ha hb h1 h2 => ?_, by rw [log_one]; norm_num⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have := log_lt_log ha h; linarith
  · have := log_lt_log hb h; linarith

/-- BOTTOM. Boltzmann's temperature of the count per bit, `1/ln N`, is never the project's
`temp = 1/N`: `ln N < N` for every `N > 0`. -/
theorem boltzmann_temp_not_temp (N : ℝ) (hN : 0 < N) : log N < N ∧ log N ≠ N := by
  have := log_le_sub_one_of_pos hN
  exact ⟨by linarith, by intro h; linarith⟩

/-- BOTTOM. `ln x / x` rises strictly on `(0, 1]`. -/
theorem log_over_strict (a b : ℝ) (ha : 0 < a) (hab : a < b) (hb : b ≤ 1) :
    log a / a < log b / b := by
  have hb0 : 0 < b := by linarith
  have h1 : log a < log b := log_lt_log ha hab
  have h2 : log b ≤ 0 := log_nonpos hb0.le hb
  rw [div_lt_div_iff₀ ha hb0]
  nlinarith [mul_lt_mul_of_pos_right h1 hb0, mul_le_mul_of_nonpos_left hab.le h2]

/-- BOTTOM. With (ii), light of far frequency `f ≠ 0` counted as its local frequency `q = f/N`
bits: two cells with clocks in `(0, 1]` give it the same weight exactly when the clocks are equal. -/
theorem ii_balance_local (f NA NB : ℝ) (hf : f ≠ 0) (hA : 0 < NA) (hA1 : NA ≤ 1) (hB : 0 < NB)
    (hB1 : NB ≤ 1) : exp (f / NA * log NA) = exp (f / NB * log NB) ↔ NA = NB := by
  rw [exp_eq_exp]
  constructor
  · intro h
    have e : log NA / NA = log NB / NB := by
      have h' : f * (log NA / NA) = f * (log NB / NB) := by
        rw [mul_div_assoc', mul_div_assoc', div_mul_eq_mul_div, div_mul_eq_mul_div] at *
        linarith
      exact mul_left_cancel₀ hf h'
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have := log_over_strict NA NB hA h hB1; linarith
    · have := log_over_strict NB NA hB h hA1; linarith
  · intro h; rw [h]

/-- BOTTOM. With (ii) and the light counted as its far frequency `q = f ≠ 0` bits: the same weight
at two cells exactly when the clocks are equal. -/
theorem ii_balance_far (f NA NB : ℝ) (hf : f ≠ 0) (hA : 0 < NA) (hB : 0 < NB) :
    exp (f * log NA) = exp (f * log NB) ↔ NA = NB := by
  rw [exp_eq_exp]
  constructor
  · intro h
    exact log_injOn_pos (Set.mem_Ioi.mpr hA) (Set.mem_Ioi.mpr hB) (mul_left_cancel₀ hf h)
  · intro h; rw [h]

/-! ## Part 3 -/

/-- BOTTOM. A far cell in flat space has the clock `1/temp = 1` (`HorizonCells.temp_flat`); giving it
`q` bits multiplies its ways by one, so the ratio of ways of wall and far cell together is the
wall's alone. -/
theorem far_cell_adds_nothing (Rwall a : ℝ) (ha : a ≠ 0) (q : ℕ) :
    Rwall * (1 / HorizonCells.temp a a) ^ q = Rwall := by
  rw [HorizonCells.temp_flat a ha]; simp

end TopDown.Horizon.HorizonWays
