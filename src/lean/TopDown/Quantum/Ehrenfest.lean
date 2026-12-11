import TopDown.Quantum.DiracInFieldOnSites
import TopDown.Quantum.Heisenberg

/-!
# The equations of motion for the means, in any field (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** QUA-016, QUA-017
**Shows:**
- Formalises top-down statements including translation_step, translation_kept, Tsh'_Tsh, Tsh_Tsh', move_shift, moveInv_shift.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Quantum.Ehrenfest
end TopDown.Quantum.Ehrenfest

namespace TopDown.Quantum.DiracInField.Field

variable {R : Type*} [Ring R] (G : Field R)

/-- **The translation through a step.** `T` is a translation: it has an inverse and passes the
move. Then a step changes it by `S⁻¹·F⁻¹·(T·F·T⁻¹ − F)·T·S`. -/
theorem translation_step (T T' : R) (hT' : T' * T = 1) (hS : G.S * T = T * G.S) :
    G.W' * T * G.W - T = G.S' * (G.Ft * (T * G.F * T' - G.F)) * T * G.S := by
  have e1 : T * G.F = (T * G.F * T') * T := by rw [mul_assoc (T * G.F), hT', mul_one]
  have e2 : G.Ft * (T * G.F * T' - G.F) = G.Ft * (T * G.F * T') - 1 := by rw [mul_sub, G.Ft_F]
  have e3 : T = G.S' * (T * G.S) := by rw [← hS, ← mul_assoc, G.S'S, one_mul]
  calc G.W' * T * G.W - T = G.S' * G.Ft * (T * G.F) * G.S - T := by
        unfold W W'; noncomm_ring
    _ = G.S' * G.Ft * ((T * G.F * T') * T) * G.S - G.S' * (T * G.S) := by rw [← e1, ← e3]
    _ = G.S' * (G.Ft * (T * G.F * T') - 1) * T * G.S := by noncomm_ring
    _ = _ := by rw [e2]

/-- **Where the flip is the same at a site and at its neighbour, the translation is kept.** -/
theorem translation_kept (T T' : R) (hT' : T' * T = 1) (hS : G.S * T = T * G.S)
    (hF : T * G.F * T' = G.F) : G.W' * T * G.W = T := by
  have h := G.translation_step T T' hT' hS
  rw [hF, sub_self, mul_zero, mul_zero, zero_mul, zero_mul] at h
  exact sub_eq_zero.mp h

end TopDown.Quantum.DiracInField.Field

namespace TopDown.Quantum.Ehrenfest

open Quaternion TopDown.Statics.Rule.Defs TopDown.Statics.Rule.PairBridgeFromWalkers TopDown.Statics.Rule.PairEvents TopDown.Statics.Rule.Schwarzschild TopDown.Statics.Green.GreenFunction TopDown.Dynamics.Body.DiracWalk TopDown.Dynamics.Body.DwellFlip TopDown.Quantum.DiracInField
  TopDown.Quantum.DiracInFieldOnSites

noncomputable section

/-! ## The translation on the lattice -/

/-- The translation by one site along the axis `a`. -/
def Tsh (a : Fin 3) : Module.End ℝ DiracInFieldOnSites.Lat where
  toFun Ψ := (fun n => Ψ.1 (n - ax a), fun n => Ψ.2 (n - ax a))
  map_add' Ψ Φ := rfl
  map_smul' r Ψ := rfl

/-- The translation back. -/
def Tsh' (a : Fin 3) : Module.End ℝ DiracInFieldOnSites.Lat where
  toFun Ψ := (fun n => Ψ.1 (n + ax a), fun n => Ψ.2 (n + ax a))
  map_add' Ψ Φ := rfl
  map_smul' r Ψ := rfl

theorem Tsh'_Tsh (a : Fin 3) : Tsh' a * Tsh a = 1 := by
  refine LinearMap.ext fun Ψ => ?_
  refine Prod.ext ?_ ?_ <;> funext n
  · show Ψ.1 (n + ax a - ax a) = Ψ.1 n
    rw [add_sub_cancel_right]
  · show Ψ.2 (n + ax a - ax a) = Ψ.2 n
    rw [add_sub_cancel_right]

theorem Tsh_Tsh' (a : Fin 3) : Tsh a * Tsh' a = 1 := by
  refine LinearMap.ext fun Ψ => ?_
  refine Prod.ext ?_ ?_ <;> funext n
  · show Ψ.1 (n - ax a + ax a) = Ψ.1 n
    rw [sub_add_cancel]
  · show Ψ.2 (n - ax a + ax a) = Ψ.2 n
    rw [sub_add_cancel]

theorem move_shift (q : ℍ[ℝ]) (b : Fin 3) (v : Z3) (ψ : Z3 → ℍ[ℝ]) :
    move q b (fun n => ψ (n - v)) = fun n => move q b ψ (n - v) := by
  funext n
  simp only [move]
  rw [show n - ax b - v = n - v - ax b by abel, show n + ax b - v = n - v + ax b by abel]

theorem moveInv_shift (q : ℍ[ℝ]) (b : Fin 3) (v : Z3) (ψ : Z3 → ℍ[ℝ]) :
    moveInv q b (fun n => ψ (n - v)) = fun n => moveInv q b ψ (n - v) := by
  funext n
  simp only [moveInv]
  rw [show n - ax b - v = n - v - ax b by abel, show n + ax b - v = n - v + ax b by abel]

theorem S_Tsh (a : Fin 3) : Sop * Tsh a = Tsh a * Sop := by
  refine LinearMap.ext fun Ψ => ?_
  refine Prod.ext ?_ ?_
  · show weylMove (fun n => Ψ.1 (n - ax a)) = fun n => weylMove Ψ.1 (n - ax a)
    unfold weylMove
    rw [move_shift, move_shift, move_shift]
  · show weylInv (fun n => Ψ.2 (n - ax a)) = fun n => weylInv Ψ.2 (n - ax a)
    unfold weylInv
    rw [moveInv_shift, moveInv_shift, moveInv_shift]

/-- The flip of the lattice, carried one site along: the flip with the angles of the site behind. -/
theorem F_shifted (μ θ : Z3 → ℝ) (a : Fin 3) :
    Tsh a * (lat μ θ).F * Tsh' a
      = (lat (fun n => μ (n - ax a)) (fun n => θ (n - ax a))).F := by
  refine LinearMap.ext fun Ψ => ?_
  refine Prod.ext ?_ ?_ <;> funext n <;>
    simp [DiracInField.Field.F, lat, site, Yop, Xop, Tsh, Tsh', sub_add_cancel]

/-- **The translation through a step, on the lattice.** In any field the translation along an
axis changes by the move, the flip undone, and the difference between the flip with the angles of
the neighbouring site and the flip with the angles here. -/
theorem lattice_translation_step (μ θ : Z3 → ℝ) (a : Fin 3) :
    (lat μ θ).W' * Tsh a * (lat μ θ).W - Tsh a
      = Sop' * ((lat μ θ).Ft * ((lat (fun n => μ (n - ax a)) (fun n => θ (n - ax a))).F
          - (lat μ θ).F)) * Tsh a * Sop := by
  rw [← F_shifted]
  exact (lat μ θ).translation_step (Tsh a) (Tsh' a) (Tsh'_Tsh a) (S_Tsh a)

/-- **Where the angles do not change along an axis, the translation along it is kept.** -/
theorem lattice_translation_kept (μ θ : Z3 → ℝ) (a : Fin 3)
    (hμ : ∀ n, μ (n - ax a) = μ n) (hθ : ∀ n, θ (n - ax a) = θ n) :
    (lat μ θ).W' * Tsh a * (lat μ θ).W = Tsh a := by
  refine (lat μ θ).translation_kept (Tsh a) (Tsh' a) (Tsh'_Tsh a) (S_Tsh a) ?_
  rw [F_shifted]
  have e1 : (fun n => μ (n - ax a)) = μ := funext hμ
  have e2 : (fun n => θ (n - ax a)) = θ := funext hθ
  rw [e1, e2]

/-! ## The position on the lattice -/

/-- The position along the axis `a`, on one handedness. -/
def posA (a : Fin 3) (ψ : Z3 → ℍ[ℝ]) : Z3 → ℍ[ℝ] := fun n => (n a : ℝ) • ψ n

/-- **The move along an axis and the position along it.** Position after the move, less the move
after position, is the move with the sign of the spin along the axis: the part that came from
behind counts once forward, the part that came from ahead once back. -/
theorem move_pos_same (q : ℍ[ℝ]) (a : Fin 3) (ψ : Z3 → ℍ[ℝ]) :
    (fun n => posA a (move q a ψ) n - move q a (posA a ψ) n)
      = fun n => (1 / 2 : ℝ) • (ψ (n - ax a) - q * ψ (n - ax a) * Iq)
          - (1 / 2 : ℝ) • (ψ (n + ax a) + q * ψ (n + ax a) * Iq) := by
  funext n
  have h1 : (((n - ax a) a : ℤ) : ℝ) = (n a : ℝ) - 1 := by simp [ax]
  have h2 : (((n + ax a) a : ℤ) : ℝ) = (n a : ℝ) + 1 := by simp [ax]
  simp only [posA, move, mul_smul_comm, smul_mul_assoc, h1, h2]
  module

/-- Along another axis the move passes the position. -/
theorem move_pos_other (q : ℍ[ℝ]) {a b : Fin 3} (hab : a ≠ b) (ψ : Z3 → ℍ[ℝ]) :
    posA a (move q b ψ) = move q b (posA a ψ) := by
  funext n
  have h1 : (((n - ax b) a : ℤ) : ℝ) = (n a : ℝ) := by simp [ax, Pi.single_eq_of_ne hab]
  have h2 : (((n + ax b) a : ℤ) : ℝ) = (n a : ℝ) := by simp [ax, Pi.single_eq_of_ne hab]
  simp only [posA, move, mul_smul_comm, smul_mul_assoc, h1, h2]
  module

/-- The position along an axis, on both handednesses. -/
def posOp (a : Fin 3) : Module.End ℝ DiracInFieldOnSites.Lat where
  toFun Ψ := (posA a Ψ.1, posA a Ψ.2)
  map_add' Ψ Φ := by
    refine Prod.ext ?_ ?_ <;> funext n <;> simp [posA, smul_add]
  map_smul' r Ψ := by
    refine Prod.ext ?_ ?_ <;> funext n
    · show (n a : ℝ) • (r • Ψ.1 n) = r • ((n a : ℝ) • Ψ.1 n)
      exact smul_comm _ _ _
    · show (n a : ℝ) • (r • Ψ.2 n) = r • ((n a : ℝ) • Ψ.2 n)
      exact smul_comm _ _ _

theorem pos_site (a : Fin 3) (c : Z3 → ℝ) : posOp a * site c = site c * posOp a := by
  refine LinearMap.ext fun Ψ => ?_
  refine Prod.ext ?_ ?_ <;> funext n
  · show (n a : ℝ) • (c n • Ψ.1 n) = c n • ((n a : ℝ) • Ψ.1 n)
    exact smul_comm _ _ _
  · show (n a : ℝ) • (c n • Ψ.2 n) = c n • ((n a : ℝ) • Ψ.2 n)
    exact smul_comm _ _ _

theorem pos_Y (a : Fin 3) : posOp a * Yop = Yop * posOp a := by
  refine LinearMap.ext fun Ψ => ?_
  refine Prod.ext ?_ ?_ <;> funext n <;> simp [posOp, posA, Yop]

theorem pos_X (a : Fin 3) : posOp a * Xop = Xop * posOp a := by
  refine LinearMap.ext fun Ψ => ?_
  refine Prod.ext ?_ ?_ <;> funext n <;> simp [posOp, posA, Xop]

/-- **The position through a step, on the lattice.** In any field the position along an axis
changes by the move alone. -/
theorem lattice_position_step (μ θ : Z3 → ℝ) (a : Fin 3) :
    (lat μ θ).W' * posOp a * (lat μ θ).W - posOp a
      = Sop' * (posOp a * Sop - Sop * posOp a) :=
  (lat μ θ).position_step (posOp a) (pos_site a _) (pos_site a _) (pos_site a _) (pos_Y a)
    (pos_X a)

end

end TopDown.Quantum.Ehrenfest
