import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Physics.E8.Basic

/-!
# TurnBackBeforeTheLimit

**Records:** CRY-1264
**Shows:**
- `N_turn_ratio`: `N_0 / N_turn N_0 m = (π - m) / m`.
- `N_turn_pos`: for `0 < m < π / 2` and `0 < N_0`, `0 < N_turn N_0 m` (strictly outside `N = 0`).
- `N_turn_lt_N0`: for `0 < m < π / 2` and `0 < N_0`, `N_turn N_0 m < N_0` (deeper in the well than release).
- `u_turn_from_one`: starting at `N_0 = 1` (`u = 0`), `u_of_N (N_turn 1 m) = 1 - 2 * m / π`.
- `u_turn_lt_one`, `u_turn_pos`: `0 < u_of_N (N_turn 1 m) < 1`.
**Does not show:**
- Does not treat the `m = 0` light limit (where `N_turn = 0` and wavepackets stall instead of reflecting, unless an extra boundary mirror is put in: see `B6`) or finite-mass-ratio 2-body recoil (`B9`).
**Rests on:** ClockAndRulerRules, HamiltonianMotion, HarmonicShares, RadialHarmonicExcess
-/

namespace Physics.Gravity.TurnBackBeforeTheLimit

noncomputable def N_turn (N_0 m : ℝ) : ℝ := N_0 * m / (Real.pi - m)
noncomputable def u_of_N (N : ℝ) : ℝ := (1 - N) / (1 + N)
noncomputable def rho_of_u (M u : ℝ) : ℝ := M / (2 * u)

theorem N_turn_ratio (N_0 m : ℝ) (hm : 0 < m) (hm_pi : m < Real.pi / 2) (hN0 : 0 < N_0) :
    N_0 / N_turn N_0 m = (Real.pi - m) / m := by
  have hden : 0 < Real.pi - m := by linarith [Real.pi_pos]
  unfold N_turn
  field_simp [ne_of_gt hN0, ne_of_gt hm, ne_of_gt hden]

theorem N_turn_pos (N_0 m : ℝ) (hm : 0 < m) (hm_pi : m < Real.pi / 2) (hN0 : 0 < N_0) :
    0 < N_turn N_0 m := by
  have hden : 0 < Real.pi - m := by linarith [Real.pi_pos]
  unfold N_turn
  exact div_pos (mul_pos hN0 hm) hden

theorem N_turn_lt_N0 (N_0 m : ℝ) (_hm : 0 < m) (hm_pi : m < Real.pi / 2) (hN0 : 0 < N_0) :
    N_turn N_0 m < N_0 := by
  have hden : 0 < Real.pi - m := by linarith [Real.pi_pos]
  have hm_lt : m < Real.pi - m := by linarith
  unfold N_turn
  rw [div_lt_iff₀ hden]
  exact mul_lt_mul_of_pos_left hm_lt hN0

theorem u_turn_from_one (m : ℝ) (hm_pi : m < Real.pi / 2) :
    u_of_N (N_turn 1 m) = 1 - 2 * m / Real.pi := by
  have hden : 0 < Real.pi - m := by linarith [Real.pi_pos]
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  unfold u_of_N N_turn
  field_simp [ne_of_gt hden, hpi]
  ring

theorem u_turn_lt_one (m : ℝ) (hm : 0 < m) (hm_pi : m < Real.pi / 2) :
    u_of_N (N_turn 1 m) < 1 := by
  rw [u_turn_from_one m hm_pi]
  have hpos : 0 < 2 * m / Real.pi := div_pos (by linarith) Real.pi_pos
  linarith

theorem u_turn_pos (m : ℝ) (_hm : 0 < m) (hm_pi : m < Real.pi / 2) :
    0 < u_of_N (N_turn 1 m) := by
  rw [u_turn_from_one m hm_pi, sub_pos, div_lt_one Real.pi_pos]
  linarith

theorem rho_turn_gt_limit (M m : ℝ) (hM : 0 < M) (hm : 0 < m) (hm_pi : m < Real.pi / 2) :
    M / 2 < rho_of_u M (u_of_N (N_turn 1 m)) := by
  have hu_pos : 0 < u_of_N (N_turn 1 m) := u_turn_pos m hm hm_pi
  have hu_lt : u_of_N (N_turn 1 m) < 1 := u_turn_lt_one m hm hm_pi
  unfold rho_of_u
  rw [lt_div_iff₀ (by positivity)]
  nlinarith

#print axioms N_turn_ratio
#print axioms N_turn_pos
#print axioms N_turn_lt_N0
#print axioms u_turn_from_one
#print axioms u_turn_lt_one
#print axioms u_turn_pos
#print axioms rho_turn_gt_limit

end Physics.Gravity.TurnBackBeforeTheLimit
