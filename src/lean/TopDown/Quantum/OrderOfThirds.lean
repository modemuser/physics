import TopDown.Rule.TickAsGraph
import TopDown.Dynamics.Body.DiracWalk

/-!
# The order of the three thirds: free for the field, a hand for the body (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOT-349
**Shows:**
- **The field.** `TickAsGraph.tick_in_thirds` writes the field's travel as three thirds, each "the round for one sign, then one step along that axis", `G k * R k`. Here:
- `G1_comm_R2`, `G1_comm_R3`, `G2_comm_R3`: a step along one axis commutes with the round of another sign (the three others are in `TickAsGraph`).
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Quantum.OrderOfThirds

open Matrix TopDown.Rule.TickAsRounds TopDown.Rule.TickAsGraph

section Field

variable {A : Type*} [CommRing A]

set_option maxHeartbeats 1600000 in
theorem G1_comm_R2 (a b : A) : G1 a b * (R2 : Matrix Link Link A) = R2 * G1 a b := by
  ext ⟨s1, s2, s3⟩ ⟨t1, t2, t3⟩
  cases s1 <;> cases s2 <;> cases s3 <;> cases t1 <;> cases t2 <;> cases t3 <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, G1, R2, round2, sgn]

set_option maxHeartbeats 1600000 in
theorem G1_comm_R3 (a b : A) : G1 a b * (R3 : Matrix Link Link A) = R3 * G1 a b := by
  ext ⟨s1, s2, s3⟩ ⟨t1, t2, t3⟩
  cases s1 <;> cases s2 <;> cases s3 <;> cases t1 <;> cases t2 <;> cases t3 <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, G1, R3, round3, sgn]

set_option maxHeartbeats 1600000 in
theorem G2_comm_R3 (a b : A) : G2 a b * (R3 : Matrix Link Link A) = R3 * G2 a b := by
  ext ⟨s1, s2, s3⟩ ⟨t1, t2, t3⟩
  cases s1 <;> cases s2 <;> cases s3 <;> cases t1 <;> cases t2 <;> cases t3 <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, G2, R3, round3, sgn]

set_option maxHeartbeats 1600000 in
theorem G1_comm_G2 (a b c d : A) : G1 a b * G2 c d = G2 c d * G1 a b := by
  ext ⟨s1, s2, s3⟩ ⟨t1, t2, t3⟩
  cases s1 <;> cases s2 <;> cases s3 <;> cases t1 <;> cases t2 <;> cases t3 <;>
    simp [Matrix.mul_apply, G1, G2, mul_comm]

set_option maxHeartbeats 1600000 in
theorem G1_comm_G3 (a b c d : A) : G1 a b * G3 c d = G3 c d * G1 a b := by
  ext ⟨s1, s2, s3⟩ ⟨t1, t2, t3⟩
  cases s1 <;> cases s2 <;> cases s3 <;> cases t1 <;> cases t2 <;> cases t3 <;>
    simp [Matrix.mul_apply, G1, G3, mul_comm]

set_option maxHeartbeats 1600000 in
theorem G2_comm_G3 (a b c d : A) : G2 a b * G3 c d = G3 c d * G2 a b := by
  ext ⟨s1, s2, s3⟩ ⟨t1, t2, t3⟩
  cases s1 <;> cases s2 <;> cases s3 <;> cases t1 <;> cases t2 <;> cases t3 <;>
    simp [Matrix.mul_apply, G2, G3, mul_comm]

theorem R1_comm_R2 : (R1 : Matrix Link Link A) * R2 = R2 * R1 := by
  simp only [R1, R2, ← Matrix.map_mul, rounds_commute.1]

theorem R1_comm_R3 : (R1 : Matrix Link Link A) * R3 = R3 * R1 := by
  simp only [R1, R3, ← Matrix.map_mul, rounds_commute.2.1]

theorem R2_comm_R3 : (R2 : Matrix Link Link A) * R3 = R3 * R2 := by
  simp only [R2, R3, ← Matrix.map_mul, rounds_commute.2.2]

/-- Two thirds commute when each step commutes with the other's round, the steps commute and the
rounds commute. -/
theorem thirds_comm_of {X Y P Q : Matrix Link Link A} (hXQ : X * Q = Q * X) (hYP : Y * P = P * Y)
    (hXY : X * Y = Y * X) (hPQ : P * Q = Q * P) : (X * P) * (Y * Q) = (Y * Q) * (X * P) := by
  calc (X * P) * (Y * Q) = X * (P * Y) * Q := by simp only [mul_assoc]
    _ = X * (Y * P) * Q := by rw [hYP]
    _ = (X * Y) * (P * Q) := by simp only [mul_assoc]
    _ = (Y * X) * (Q * P) := by rw [hXY, hPQ]
    _ = Y * (X * Q) * P := by simp only [mul_assoc]
    _ = Y * (Q * X) * P := by rw [hXQ]
    _ = (Y * Q) * (X * P) := by simp only [mul_assoc]

/-- **The field's first and second thirds commute.** -/
theorem third12_comm (a b c d : A) :
    (G1 a b * R1) * (G2 c d * R2) = (G2 c d * R2) * (G1 a b * (R1 : Matrix Link Link A)) :=
  thirds_comm_of (G1_comm_R2 a b) (G2_comm_R1 c d) (G1_comm_G2 a b c d) R1_comm_R2

/-- **The field's first and third thirds commute.** -/
theorem third13_comm (a b c d : A) :
    (G1 a b * R1) * (G3 c d * R3) = (G3 c d * R3) * (G1 a b * (R1 : Matrix Link Link A)) :=
  thirds_comm_of (G1_comm_R3 a b) (G3_comm_R1 c d) (G1_comm_G3 a b c d) R1_comm_R3

/-- **The field's second and third thirds commute.** -/
theorem third23_comm (a b c d : A) :
    (G2 a b * R2) * (G3 c d * R3) = (G3 c d * R3) * (G2 a b * (R2 : Matrix Link Link A)) :=
  thirds_comm_of (G2_comm_R3 a b) (G3_comm_R2 c d) (G2_comm_G3 a b c d) R2_comm_R3

/-- **For the field the reversed order is the same tick** (and so is every other order, by the three
commutations above). -/
theorem field_any_order (a b : Fin 3 → A) :
    (G1 (a 0) (b 0) * R1) * (G2 (a 1) (b 1) * R2) * (G3 (a 2) (b 2) * R3) =
      (G3 (a 2) (b 2) * R3) * (G2 (a 1) (b 1) * R2) * (G1 (a 0) (b 0) * (R1 : Matrix Link Link A)) := by
  have h12 := third12_comm (a 0) (b 0) (a 1) (b 1)
  have h13 := third13_comm (a 0) (b 0) (a 2) (b 2)
  have h23 := third23_comm (a 1) (b 1) (a 2) (b 2)
  set X := G1 (a 0) (b 0) * (R1 : Matrix Link Link A)
  set Y := G2 (a 1) (b 1) * (R2 : Matrix Link Link A)
  set Z := G3 (a 2) (b 2) * (R3 : Matrix Link Link A)
  calc X * Y * Z = Y * X * Z := by rw [h12]
    _ = Y * (X * Z) := mul_assoc Y X Z
    _ = Y * (Z * X) := by rw [h13]
    _ = (Y * Z) * X := (mul_assoc Y Z X).symm
    _ = (Z * Y) * X := by rw [h23]

end Field

section Body

open Quaternion TopDown.Dynamics.Body.DiracWalk

/-- **The body's thirds do not commute**: one χ carries the spin of all three axes. -/
theorem walk_thirds_dont_commute :
    qx (Real.pi / 2) * qy (Real.pi / 2) ≠ qy (Real.pi / 2) * qx (Real.pi / 2) := by
  intro h
  have := congrArg QuaternionAlgebra.imK h
  simp [qx, qy] at this
  norm_num at this

variable (a b c : ℝ)

theorem re_xyz : (qx a * qy b * qz c).re =
    Real.cos a * Real.cos b * Real.cos c + Real.sin a * Real.sin b * Real.sin c := by
  simp [qx, qy, qz]

theorem re_yzx : (qy b * qz c * qx a).re =
    Real.cos a * Real.cos b * Real.cos c + Real.sin a * Real.sin b * Real.sin c := by
  simp [qx, qy, qz]; ring

theorem re_zxy : (qz c * qx a * qy b).re =
    Real.cos a * Real.cos b * Real.cos c + Real.sin a * Real.sin b * Real.sin c := by
  simp [qx, qy, qz]; ring

theorem re_zyx : (qz c * qy b * qx a).re =
    Real.cos a * Real.cos b * Real.cos c - Real.sin a * Real.sin b * Real.sin c := by
  simp [qx, qy, qz]; ring

theorem re_yxz : (qy b * qx a * qz c).re =
    Real.cos a * Real.cos b * Real.cos c - Real.sin a * Real.sin b * Real.sin c := by
  simp [qx, qy, qz]; ring

theorem re_xzy : (qx a * qz c * qy b).re =
    Real.cos a * Real.cos b * Real.cos c - Real.sin a * Real.sin b * Real.sin c := by
  simp [qx, qy, qz]; ring

/-- **A fixed order has a hand**: the half trace at `p` less the one at `−p` is `2 sss`. -/
theorem odd_part_xyz : (qx a * qy b * qz c).re - (qx (-a) * qy (-b) * qz (-c)).re =
    2 * (Real.sin a * Real.sin b * Real.sin c) := by
  rw [re_xyz, re_xyz]; simp [Real.cos_neg, Real.sin_neg]; ring

/-- The mirror order has the opposite hand: `−2 sss`. -/
theorem odd_part_zyx : (qz c * qy b * qx a).re - (qz (-c) * qy (-b) * qx (-a)).re =
    -2 * (Real.sin a * Real.sin b * Real.sin c) := by
  rw [re_zyx, re_zyx]; simp [Real.cos_neg, Real.sin_neg]; ring

end Body

end TopDown.Quantum.OrderOfThirds
