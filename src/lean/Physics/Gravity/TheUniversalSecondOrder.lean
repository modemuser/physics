import Physics.E8.Roof
import Physics.Particles.ThreeAndFamilies
import Mathlib.Tactic.Ring

/-!
# TheUniversalSecondOrder

**Records:** CRY-1265
**Shows:**
- `pair_smul_left`: `pair (fun i => c * x i) y = c * pair x y`.
- `X_step_sq`: `X_step α (X_step α (x, u, v)) = (0, 0, -(u * pair α α))`.
- `rl_len`: `rl.length = 240`.
- `rl norm two`: `∀ α ∈ rl, pair α α = 2` (checked over all 240 certified roots by `decide +kernel`).
- `X_step_sq_universal`: for every `α ∈ rl`, `X_step α (X_step α (x, u, v)) = (0, 0, -(2 * u))`.
**Does not show:**
- Does not derive that gravity uses rule `(f)` (`X^2 / 2`), does not compute the lattice Green constant `M = 2 / (π G_0)` (`B11`), and does not resolve why active mass `M` is universal while the walk rest-mass angle `m` varies across species (`B11`).
**Rests on:** none (mathematics only)
-/

namespace Physics.Gravity.TheUniversalSecondOrder

open Matrix Physics.E8.Roof Physics.Particles.ThreeAndFamilies

def X_step (α : Fin 8 → ℤ) (s : (Fin 8 → ℤ) × ℤ × ℤ) : (Fin 8 → ℤ) × ℤ × ℤ :=
  (fun i => s.2.1 * α i, 0, -pair s.1 α)

theorem pair_smul_left (c : ℤ) (x y : Fin 8 → ℤ) :
    pair (fun i => c * x i) y = c * pair x y := by
  simp only [pair, dotProduct, Finset.mul_sum, mul_assoc]

theorem X_step_sq (α : Fin 8 → ℤ) (x : Fin 8 → ℤ) (u v : ℤ) :
    X_step α (X_step α (x, u, v)) = (0, 0, -(u * pair α α)) := by
  unfold X_step
  dsimp
  have hz : (fun i : Fin 8 => (0 : ℤ) * α i) = (0 : Fin 8 → ℤ) := by ext i; simp
  rw [hz, pair_smul_left]

theorem rl_len : rl.length = 240 := by
  decide +kernel

theorem rl_norm_two : ∀ α ∈ rl, pair α α = 2 := by
  decide +kernel

def mark_f_tick (α : Fin 8 → ℤ) : ℤ := pair α α / 2
def mark_f_day (α : Fin 8 → ℤ) : ℤ := 15 * mark_f_tick α

theorem X_step_sq_universal (α : Fin 8 → ℤ) (hα : α ∈ rl) (x : Fin 8 → ℤ) (u v : ℤ) :
    X_step α (X_step α (x, u, v)) = (0, 0, -(u * 2)) := by
  rw [X_step_sq, rl_norm_two α hα]

theorem mark_f_universal_tick (α : Fin 8 → ℤ) (hα : α ∈ rl) :
    mark_f_tick α = 1 := by
  unfold mark_f_tick
  rw [rl_norm_two α hα]
  decide

theorem mark_f_universal_day (α : Fin 8 → ℤ) (hα : α ∈ rl) :
    mark_f_day α = 15 := by
  unfold mark_f_day
  rw [mark_f_universal_tick α hα]
  rfl

#print axioms pair_smul_left
#print axioms X_step_sq
#print axioms rl_len
#print axioms rl_norm_two
#print axioms X_step_sq_universal
#print axioms mark_f_universal_tick
#print axioms mark_f_universal_day

end Physics.Gravity.TheUniversalSecondOrder
