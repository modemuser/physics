import Mathlib
import TopDown.Horizon.HorizonWays
import TopDown.Horizon.HorizonShare
import TopDown.Dynamics.Field.Shares
import TopDown.Rule.RuleForms

/-!
# Balance from the count of ways: what replaces Tolman's balance (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOD-069, WAL-016, WAL-017, WAL-019, WAL-030, WAL-055
**Shows:**
- Formalises top-down statements including temp_clock_one, two_cells_alike, near_wall_one, entropy_made_count, tolman_as_algebra, count_weight_differs.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Horizon.WaysBalance

open Real

/-! ## Part A -/

/-- BOTTOM. Temperature times clock is one at every cell; no weight is used. -/
theorem temp_clock_one (α ω : ℝ) (hα : α ≠ 0) (hω : ω ≠ 0) :
    HorizonCells.temp α ω * (α / ω) = 1 :=
  HorizonCells.temp_times_clock α ω hα hω

/-- BOTTOM. For any two cells, `temp_A N_A = temp_B N_B`, with no premise about weights. -/
theorem two_cells_alike (αA ωA αB ωB : ℝ) (h1 : αA ≠ 0) (h2 : ωA ≠ 0) (h3 : αB ≠ 0)
    (h4 : ωB ≠ 0) :
    HorizonCells.temp αA ωA * (αA / ωA) = HorizonCells.temp αB ωB * (αB / ωB) := by
  rw [HorizonCells.temp_times_clock αA ωA h1 h2, HorizonCells.temp_times_clock αB ωB h3 h4]

/-- BOTTOM. Next to a wall, where the clock is `κℓ`: `temp·ℓ·κ = 1`, and so `temp·ℓ = 1/κ`
(`Membrane.near_wall_alike` with the far number one). -/
theorem near_wall_one (α ω κ ℓ : ℝ) (hα : α ≠ 0) (hω : ω ≠ 0) (hκ : κ ≠ 0)
    (hclock : α / ω = κ * ℓ) :
    HorizonCells.temp α ω * ℓ * κ = 1 ∧ HorizonCells.temp α ω * ℓ = 1 / κ := by
  have h := HorizonCells.temp_times_clock α ω hα hω
  rw [hclock] at h
  exact ⟨by rw [← h]; ring, Membrane.near_wall_alike κ ℓ _ 1 hκ h⟩

/-- BOTTOM. `q` bits of heat at a cell make `q × clock` of entropy. -/
theorem entropy_made_count (q α ω : ℝ) (hα : α ≠ 0) (hω : ω ≠ 0) :
    q / HorizonCells.temp α ω = q * (α / ω) :=
  HorizonCells.entropy_made_far_one q α ω hα hω

/-- BOTTOM, algebra about a formula. `exp(−(E/N_A)/T_A) = exp(−(E/N_B)/T_B)` exactly when
`T_A N_A = T_B N_B` (`Thermodynamics.tolman_balance`). It is no longer a theorem of the crystal's weight. -/
theorem tolman_as_algebra (E αA ωA αB ωB TA TB : ℝ) (hE : E ≠ 0) (h1 : αA ≠ 0) (h2 : ωA ≠ 0)
    (h3 : αB ≠ 0) (h4 : ωB ≠ 0) (hA : TA ≠ 0) (hB : TB ≠ 0) :
    exp (-(E * ωA / αA) / TA) = exp (-(E * ωB / αB) / TB) ↔ TA * αA / ωA = TB * αB / ωB :=
  Thermodynamics.tolman_balance E αA ωA αB ωB TA TB hE h1 h2 h3 h4 hA hB

/-- BOTTOM. Under the count, `f ≠ 0` bits weigh `exp(f ln N)`; two cells with different clocks give
them different weights (`HorizonWays.ii_balance_far`). -/
theorem count_weight_differs (f NA NB : ℝ) (hf : f ≠ 0) (hA : 0 < NA) (hB : 0 < NB)
    (hne : NA ≠ NB) : exp (f * log NA) ≠ exp (f * log NB) :=
  fun h => hne ((HorizonWays.ii_balance_far f NA NB hf hA hB).mp h)

/-! ## Part B -/

/-- BOTTOM. The swap, exact in ℕ: A gives a bit (`m_A → m_A − 1`), B takes it (`m_B → m_B + 1`). -/
theorem swap_exact (n mA mB : ℕ) (hA1 : 1 ≤ mA) (hAn : mA ≤ n) :
    n.choose (mA - 1) * n.choose (mB + 1) * ((n - mA + 1) * (mB + 1)) =
      n.choose mA * n.choose mB * (mA * (n - mB)) := by
  have h1 := HorizonCells.ways_down n mA hA1 hAn
  have h2 := HorizonCells.ways_up n mB
  calc n.choose (mA - 1) * n.choose (mB + 1) * ((n - mA + 1) * (mB + 1))
        = (n.choose (mA - 1) * (n - mA + 1)) * (n.choose (mB + 1) * (mB + 1)) := by ring
    _ = (n.choose mA * mA) * (n.choose mB * (n - mB)) := by rw [h1, h2]
    _ = n.choose mA * n.choose mB * (mA * (n - mB)) := by ring

/-- BOTTOM. The swap multiplies the product of ways by `[m_A/(n−m_A+1)]·[(n−m_B)/(m_B+1)]`. -/
theorem swap_ratio (n mA mB : ℕ) (hA1 : 1 ≤ mA) (hAn : mA ≤ n) (hBn : mB < n) :
    ((n.choose (mA - 1) * n.choose (mB + 1) : ℕ) : ℝ) =
      ((n.choose mA * n.choose mB : ℕ) : ℝ) *
        ((mA : ℝ) / ((n : ℝ) - mA + 1) * (((n : ℝ) - mB) / ((mB : ℝ) + 1))) := by
  have r1 := HorizonCells.ways_down_ratio n mA hA1 hAn
  have r2 := Thermodynamics.boltzmann_ratio n mB hBn
  have c1 : (n.choose mA : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hAn).ne'
  have c2 : (n.choose mB : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hBn.le).ne'
  rw [← r1, ← r2]
  push_cast
  field_simp

/-- BOTTOM. The gain, cross-multiplied: `m_A(n−m_B) − (n−m_A+1)(m_B+1) = (n+1)(m_A − m_B − 1)`. -/
theorem swap_gain_diff (n a b : ℝ) :
    a * (n - b) - (n - a + 1) * (b + 1) = (n + 1) * (a - b - 1) := by ring

/-- BOTTOM. The factor is at most one exactly when `m_A ≤ m_B + 1`. -/
theorem factor_le_one_iff (n a b : ℝ) (ha : a ≤ n) (hb : 0 ≤ b) (hn : 0 ≤ n) :
    a / (n - a + 1) * ((n - b) / (b + 1)) ≤ 1 ↔ a ≤ b + 1 := by
  have h1 : 0 < n - a + 1 := by linarith
  have h2 : 0 < b + 1 := by linarith
  have d := swap_gain_diff n a b
  rw [div_mul_div_comm, div_le_one (by positivity)]
  constructor
  · intro h
    by_contra hc
    have hc' := lt_of_not_ge hc
    nlinarith
  · intro h
    nlinarith

/-- BOTTOM. The factor is more than one exactly when `m_A > m_B + 1`. -/
theorem factor_gt_one_iff (n a b : ℝ) (ha : a ≤ n) (hb : 0 ≤ b) (hn : 0 ≤ n) :
    1 < a / (n - a + 1) * ((n - b) / (b + 1)) ↔ b + 1 < a := by
  rw [← not_le, ← not_le, factor_le_one_iff n a b ha hb hn]

/-- BOTTOM. The factor is one exactly when `m_A = m_B + 1`. -/
theorem factor_eq_one_iff (n a b : ℝ) (ha : a ≤ n) (hb : 0 ≤ b) (hn : 0 ≤ n) :
    a / (n - a + 1) * ((n - b) / (b + 1)) = 1 ↔ a = b + 1 := by
  have h1 : 0 < n - a + 1 := by linarith
  have h2 : 0 < b + 1 := by linarith
  have d := swap_gain_diff n a b
  rw [div_mul_div_comm, div_eq_one_iff_eq (by positivity)]
  constructor
  · intro h
    have : (n + 1) * (a - b - 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h' | h'
    · linarith
    · linarith
  · intro h
    have : (n + 1) * (a - b - 1) = 0 := by rw [h]; ring
    linarith

/-- BOTTOM. In ℕ: the swap from A to B does not raise the product of ways exactly when
`m_A ≤ m_B + 1`. -/
theorem one_way (n a b : ℕ) (ha1 : 1 ≤ a) (han : a ≤ n) (hbn : b < n) :
    n.choose (a - 1) * n.choose (b + 1) ≤ n.choose a * n.choose b ↔ a ≤ b + 1 := by
  have hP : (0 : ℝ) < ((n.choose a * n.choose b : ℕ) : ℝ) := by
    have := Nat.choose_pos han
    have := Nat.choose_pos hbn.le
    exact_mod_cast Nat.mul_pos (Nat.choose_pos han) (Nat.choose_pos hbn.le)
  rw [← Nat.cast_le (α := ℝ), swap_ratio n a b ha1 han hbn, mul_le_iff_le_one_right hP,
    factor_le_one_iff _ _ _ (by exact_mod_cast han) (by positivity) (by positivity)]
  constructor <;> intro h <;> exact_mod_cast h

/-- BOTTOM. In ℕ: the swap from A to B leaves the product of ways unchanged exactly when
`m_A = m_B + 1`. -/
theorem one_way_level (n a b : ℕ) (ha1 : 1 ≤ a) (han : a ≤ n) (hbn : b < n) :
    n.choose (a - 1) * n.choose (b + 1) = n.choose a * n.choose b ↔ a = b + 1 := by
  have hP : (0 : ℝ) < ((n.choose a * n.choose b : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (Nat.choose_pos han) (Nat.choose_pos hbn.le)
  rw [← Nat.cast_inj (R := ℝ), swap_ratio n a b ha1 han hbn]
  have e : ∀ f : ℝ, ((n.choose a * n.choose b : ℕ) : ℝ) * f =
      ((n.choose a * n.choose b : ℕ) : ℝ) ↔ f = 1 := by
    intro f
    constructor
    · intro h
      have : ((n.choose a * n.choose b : ℕ) : ℝ) * f = ((n.choose a * n.choose b : ℕ) : ℝ) * 1 := by
        rw [h, mul_one]
      exact mul_left_cancel₀ hP.ne' this
    · intro h; rw [h, mul_one]
  rw [e, factor_eq_one_iff _ _ _ (by exact_mod_cast han) (by positivity) (by positivity)]
  constructor <;> intro h <;> exact_mod_cast h

/-- BOTTOM. Neither the swap from A to B nor the swap back raises the ways exactly when
`m_A ≤ m_B + 1` and `m_B ≤ m_A + 1`, i.e. `|m_A − m_B| ≤ 1`. -/
theorem no_gain_iff (n mA mB : ℕ) (hA1 : 1 ≤ mA) (hAn : mA < n) (hB1 : 1 ≤ mB) (hBn : mB < n) :
    (n.choose (mA - 1) * n.choose (mB + 1) ≤ n.choose mA * n.choose mB ∧
      n.choose (mB - 1) * n.choose (mA + 1) ≤ n.choose mB * n.choose mA) ↔
    (mA ≤ mB + 1 ∧ mB ≤ mA + 1) := by
  rw [one_way n mA mB hA1 hAn.le hBn, one_way n mB mA hB1 hBn.le hAn]

/-- BOTTOM. In shares: the factor for A giving a bit and B taking it is `(ω_A/α_A)(α_B/ω_B) = N_B/N_A`. -/
theorem swap_factor_shares (αA ωA αB ωB : ℝ) (hαA : αA ≠ 0) (hωA : ωA ≠ 0) (hωB : ωB ≠ 0) :
    ωA / αA * (αB / ωB) = (αB / ωB) / (αA / ωA) := by
  field_simp

/-- BOTTOM. The swap gains ways exactly when the bit goes to the larger clock. -/
theorem swap_gains_iff (αA ωA αB ωB : ℝ) (hαA : 0 < αA) (hωA : 0 < ωA) (hωB : ωB ≠ 0) :
    1 < ωA / αA * (αB / ωB) ↔ αA / ωA < αB / ωB := by
  rw [swap_factor_shares αA ωA αB ωB hαA.ne' hωA.ne' hωB, one_lt_div (div_pos hαA hωA)]

/-- BOTTOM. The swap changes nothing exactly when the clocks are equal. -/
theorem swap_level_iff (αA ωA αB ωB : ℝ) (hαA : 0 < αA) (hωA : 0 < ωA) (hωB : ωB ≠ 0) :
    ωA / αA * (αB / ωB) = 1 ↔ αB / ωB = αA / ωA := by
  rw [swap_factor_shares αA ωA αB ωB hαA.ne' hωA.ne' hωB, div_eq_one_iff_eq (div_pos hαA hωA).ne']

/-- BOTTOM. With budget one, the larger clock is the cell with fewer bits. -/
theorem larger_clock_fewer_bits (αA ωA αB ωB : ℝ) (hωA : 0 < ωA) (hωB : 0 < ωB)
    (hA : αA + ωA = 1) (hB : αB + ωB = 1) : αA / ωA < αB / ωB ↔ ωB < ωA := by
  have eA : αA = 1 - ωA := by linarith
  have eB : αB = 1 - ωB := by linarith
  subst eA eB
  rw [div_lt_div_iff₀ hωA hωB]
  constructor <;> intro h <;> nlinarith

section Net

open Finset TopDown.Charge.LightStreams

variable {V L : Type*} [Fintype V]

/-- BOTTOM. On a net: if no swap along any link gains ways (`N_dst/N_src ≤ 1` on every link; the
link's twin gives the other way round), and the net is connected, the clock is the same in every
cell: flat space. -/
theorem settled_flat (N : Net V L) (clock : V → ℝ) (hpos : ∀ v, 0 < clock v)
    (hsettled : ∀ e, ¬ (1 < clock (N.dst e) / clock (N.src e)))
    (hconn : ∀ S : Finset V, S.Nonempty → (∀ e, N.dst e ∈ S → N.src e ∈ S) → S = Finset.univ)
    (u v : V) : clock u = clock v := by
  have hlink : ∀ e, clock (N.src e) = clock (N.dst e) := by
    intro e
    have h1 := hsettled e
    have h2 := hsettled (N.rev e)
    rw [N.src_rev, N.dst_rev] at h2
    rw [one_lt_div (hpos _)] at h1
    rw [one_lt_div (hpos _)] at h2
    linarith [not_lt.mp h1, not_lt.mp h2]
  set S := univ.filter (fun x => clock x = clock u) with hSdef
  have hS : S = univ := by
    apply hconn S ⟨u, by simp [S]⟩
    intro e he
    simp only [S, mem_filter, mem_univ, true_and] at he ⊢
    rw [hlink e]; exact he
  have hv : v ∈ S := by rw [hS]; exact mem_univ v
  simp only [S, mem_filter, mem_univ, true_and] at hv
  exact hv.symm

end Net

/-! ## Part C -/

/-- The clock of one body at radius `r`: `(1 − u)/(1 + u)`, `u = M/(2r)`. -/
noncomputable def bodyClock (M r : ℝ) : ℝ := (1 - M / (2 * r)) / (1 + M / (2 * r))

/-- BOTTOM. Outside the wall, `r > M/2`, the clock is more than nothing. -/
theorem body_clock_pos (M r : ℝ) (hM : 0 < M) (hr : M / 2 < r) : 0 < bodyClock M r := by
  unfold bodyClock
  have hr0 : 0 < r := by linarith
  have hu : M / (2 * r) < 1 := by rw [div_lt_one (by positivity)]; linarith
  have hu0 : 0 < M / (2 * r) := by positivity
  exact div_pos (by linarith) (by linarith)

/-- BOTTOM. The clock is larger further out: `M/2 < r₁ < r₂` gives `N(r₁) < N(r₂)`. -/
theorem clock_rises (M r₁ r₂ : ℝ) (hM : 0 < M) (h1 : M / 2 < r₁) (h12 : r₁ < r₂) :
    bodyClock M r₁ < bodyClock M r₂ := by
  unfold bodyClock
  have hr1 : 0 < r₁ := by linarith
  have hr2 : 0 < r₂ := by linarith
  have hu2 : 0 < M / (2 * r₂) := by positivity
  have hu : M / (2 * r₂) < M / (2 * r₁) := div_lt_div_of_pos_left hM (by linarith) (by linarith)
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- BOTTOM. The count's second law round a body: a swap moving a bit outward, from `r₁` to `r₂`,
multiplies the ways by `N₂/N₁ > 1`; inward by `N₁/N₂ < 1`. -/
theorem outward_gains (M r₁ r₂ : ℝ) (hM : 0 < M) (h1 : M / 2 < r₁) (h12 : r₁ < r₂) :
    1 < bodyClock M r₂ / bodyClock M r₁ ∧ bodyClock M r₁ / bodyClock M r₂ < 1 := by
  have p1 := body_clock_pos M r₁ hM h1
  have p2 := body_clock_pos M r₂ hM (by linarith)
  have hr := clock_rises M r₁ r₂ hM h1 h12
  exact ⟨(one_lt_div p1).mpr hr, (div_lt_one p2).mpr hr⟩

/-- BOTTOM. A bit carried out to flat space gains `ln(1/N₁) = −ln N₁` of log of ways: minus the
potential `ln N` where it started. -/
theorem gain_out (N₁ : ℝ) : log (1 / N₁) = -log N₁ := by
  rw [one_div, log_inv]

/-- BOTTOM. With `u = tanh φ` that gain is `2φ` (`Shares.potential_rapidity`). -/
theorem gain_out_rapidity (φ : ℝ) : log (1 / ((1 - tanh φ) / (1 + tanh φ))) = 2 * φ := by
  rw [gain_out, TopDown.Dynamics.Field.Shares.potential_rapidity]; ring

/-- BOTTOM. Next to a wall the gain has no bound: for every `C` some clock in `(0,1)` has
`ln(1/N₁) > C`. -/
theorem gain_unbounded (C : ℝ) : ∃ N₁ : ℝ, 0 < N₁ ∧ N₁ < 1 ∧ C < log (1 / N₁) := by
  refine ⟨exp (-(|C| + 1)), exp_pos _, ?_, ?_⟩
  · calc exp (-(|C| + 1)) < exp 0 := exp_lt_exp.mpr (by linarith [abs_nonneg C])
      _ = 1 := exp_zero
  · rw [gain_out, log_exp]; linarith [le_abs_self C]

/-- BOTTOM. The count's gain is at least the entropy of heat's gain: `ln(1/N) ≥ 1 − N`. -/
theorem count_ge_heat (N : ℝ) (h0 : 0 < N) : 1 - N ≤ log (1 / N) := by
  rw [gain_out]; linarith [log_le_sub_one_of_pos h0]

/-- BOTTOM. Strictly, unless `N = 1`. -/
theorem count_gt_heat (N : ℝ) (h0 : 0 < N) (h1 : N ≠ 1) : 1 - N < log (1 / N) := by
  rw [gain_out]; linarith [log_lt_sub_one_of_pos h0 h1]

/-- BOTTOM. Equal exactly in flat space. -/
theorem count_eq_heat_iff (N : ℝ) (h0 : 0 < N) : log (1 / N) = 1 - N ↔ N = 1 := by
  constructor
  · intro h
    by_contra h1
    have := count_gt_heat N h0 h1
    linarith
  · intro h; rw [h]; simp

/-- BOTTOM. They agree to first order near flat space: `ln(1/N) − (1 − N) ≤ (1 − N)²/N`. -/
theorem count_minus_heat_le (N : ℝ) (h0 : 0 < N) : log (1 / N) - (1 - N) ≤ (1 - N) ^ 2 / N := by
  have h := log_le_sub_one_of_pos (one_div_pos.mpr h0)
  have e : (1 - N) ^ 2 / N = 1 / N - 1 - (1 - N) := by field_simp
  rw [e]; linarith

/-- BOTTOM. The flow is steady: the heat through every sphere is `πM/8`, and the pull times the
area is `2π` times the field's number at every level (`Membrane.heat_through_sphere`,
`Membrane.every_level_a_wall`). -/
theorem steady_heat (M r : ℝ) (hr : r ≠ 0) :
    1 / 8 * ((M / 2) / (2 * r ^ 2)) * (4 * π * r ^ 2) = π * M / 8 ∧
      (M / 2) / (2 * r ^ 2) * (4 * π * r ^ 2) = 2 * π * (M / 2) := by
  refine ⟨?_, Membrane.every_level_a_wall (M / 2) r hr⟩
  rw [Membrane.heat_through_sphere (M / 2) r hr]; ring

/-! ## Part D -/

/-- BOTTOM. A cell's clock is `exp(−2φ)`, `φ` the rapidity with `u = tanh φ`. -/
theorem clock_is_exp_rapidity (φ : ℝ) : (1 - tanh φ) / (1 + tanh φ) = exp (-(2 * φ)) := by
  have hpos : 0 < (1 - tanh φ) / (1 + tanh φ) :=
    div_pos (by linarith [tanh_lt_one φ]) (by linarith [neg_one_lt_tanh φ])
  calc (1 - tanh φ) / (1 + tanh φ) = exp (log ((1 - tanh φ) / (1 + tanh φ))) := (exp_log hpos).symm
    _ = exp (-(2 * φ)) := by rw [TopDown.Dynamics.Field.Shares.potential_rapidity]; ring_nf

/-- TEXTBOOK (as `HorizonTurn.half_turn_weight`). The wall's weight for a signal turning `Ω` a far tick
is `exp(−(2π)(Ω/κ))`: the full turn `2π` times `Ω/κ`. -/
theorem wall_weight (Ω κ ℓ σ : ℝ) (hΩ : 0 < Ω) (hκ : 0 < κ) (hσ : σ = 1 ∨ σ = -1)
    (hsmall : ‖HorizonTurn.psiPath Ω κ ℓ (σ * π)‖ ≤ 1) :
    ‖HorizonTurn.psiPath Ω κ ℓ (σ * π)‖ ^ 2 = exp (-((2 * π) * (Ω / κ))) := by
  rw [HorizonTurn.half_turn_weight Ω κ ℓ σ hΩ hκ hσ hsmall]; congr 1; ring

/-- BOTTOM, algebra. `kSig² = exp(−(2π)(Ω/κ))` (`HorizonShare.kSig_sq`). -/
theorem wall_weight_kSig (κ Ω : ℝ) : HorizonShare.kSig κ Ω ^ 2 = exp (-((2 * π) * (Ω / κ))) := by
  rw [HorizonShare.kSig_sq]; congr 1; ring

/-- The one shape: `exp(−a·x)`. -/
noncomputable def turnWeight (a x : ℝ) : ℝ := exp (-(a * x))

/-- BOTTOM. A cell: `a = 2φ`, `x` one bit: the weight is the clock at `u = tanh φ`. -/
theorem cell_weight (φ : ℝ) : turnWeight (2 * φ) 1 = (1 - tanh φ) / (1 + tanh φ) := by
  unfold turnWeight; rw [clock_is_exp_rapidity, mul_one]

/-- BOTTOM. A wall: `a = 2π`, `x = Ω/κ`: the weight is `kSig²`. -/
theorem wall_weight_form (κ Ω : ℝ) : turnWeight (2 * π) (Ω / κ) = HorizonShare.kSig κ Ω ^ 2 := by
  unfold turnWeight; rw [wall_weight_kSig]

/-- BOTTOM. `tanh π < 1`, so `u = tanh π` is a cell's `u` outside a wall. -/
theorem tanh_pi_lt_one : tanh π < 1 := tanh_lt_one π

/-- BOTTOM. The wall's weight per unit of `Ω/κ` is a cell's clock at rapidity `π`:
`turnWeight (2π) x = ((1 − tanh π)/(1 + tanh π))^x`. No claim that a wall is such a cell. -/
theorem wall_as_cell (x : ℝ) : turnWeight (2 * π) x = ((1 - tanh π) / (1 + tanh π)) ^ x := by
  unfold turnWeight
  rw [clock_is_exp_rapidity, ← Real.exp_mul]; congr 1; ring

/-- BOTTOM. The wall's far temperature of the count's kind, `1/S'(M)`, is `κ/(2π) = 1/(2π·(1/κ))`
(`HorizonWays.far_temp`). -/
theorem wall_count_temp (M : ℝ) (hM : 0 < M) :
    1 / (8 * π * M) = HorizonWays.pull M / (2 * π) ∧
      1 / (8 * π * M) = 1 / (2 * π * (1 / HorizonWays.pull M)) := by
  refine ⟨HorizonWays.far_temp M hM, ?_⟩
  have hM' : M ≠ 0 := hM.ne'
  unfold HorizonWays.pull; field_simp; ring

/-- BOTTOM. A cell with `u = tanh φ`: `ln(ω/α) = 2φ`, so its temperature of the count's kind per
tick, `1/ln(ω/α)`, is `1/(2φ)`. -/
theorem cell_count_temp (φ : ℝ) :
    log ((1 + tanh φ) / (1 - tanh φ)) = 2 * φ ∧
      1 / log ((1 + tanh φ) / (1 - tanh φ)) = 1 / (2 * φ) := by
  have e : log ((1 + tanh φ) / (1 - tanh φ)) = 2 * φ := by
    rw [← inv_div, log_inv, TopDown.Dynamics.Field.Shares.potential_rapidity]; ring
  exact ⟨e, by rw [e]⟩

/-- BOTTOM. A cell's `ω/α` is the exponential of one over its count temperature
`T_count = 1/ln(ω/α)`. -/
theorem ratio_from_count_temp (x : ℝ) (hx : 0 < x) : x = exp (1 / (1 / log x)) := by
  rw [one_div_one_div, exp_log hx]

end TopDown.Horizon.WaysBalance
