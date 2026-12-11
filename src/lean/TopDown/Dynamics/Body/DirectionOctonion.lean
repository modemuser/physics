import TopDown.Dynamics.Body.BodyOctonion
import TopDown.Dynamics.Body.DirectionFlip

/-!
# The law of one direction, on the octonion (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOD-038
**Shows:**
- Formalises top-down statements including omul_neg_left, Lo_sq, Lo_anti, prod_sq, prod_anti_right, prod_anti_left.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Dynamics.Body.DirectionOctonion

open Quaternion TopDown.Dynamics.Body.MassLaw TopDown.Dynamics.Body.BodyOctonion TopDown.Dynamics.Body.DirectionFlip

noncomputable section

/-- Multiplying the octonion from the left by `c`, as a linear map. -/
def Lo (c : ℍ[ℝ] × ℍ[ℝ]) : Module.End ℝ (ℍ[ℝ] × ℍ[ℝ]) where
  toFun := omul c
  map_add' x y := by
    refine Prod.ext ?_ ?_ <;> simp [omul, mul_add, add_mul] <;> abel
  map_smul' r x := by
    refine Prod.ext ?_ ?_ <;> simp [omul, smul_sub, smul_add]

@[simp] theorem Lo_apply (c x : ℍ[ℝ] × ℍ[ℝ]) : Lo c x = omul c x := rfl

theorem omul_neg_left (u v : ℍ[ℝ] × ℍ[ℝ]) : omul (-u) v = -omul u v := by
  refine Prod.ext ?_ ?_ <;> simp [omul] <;> abel

/-- A unit without real part, multiplied twice, is minus one. -/
theorem Lo_sq (a : ℍ[ℝ] × ℍ[ℝ]) (ha : a.1.re = 0) (hn : osq a = 1) : Lo a * Lo a = -1 := by
  have ea : ostar a = -a := by
    refine Prod.ext ?_ ?_
    · ext <;> simp [ostar, ha]
    · simp [ostar]
  refine LinearMap.ext fun x => ?_
  have h := omul_undo a x
  rw [ea, omul_neg_left, hn, one_smul] at h
  simp only [Module.End.mul_apply, Lo_apply, LinearMap.neg_apply, Module.End.one_apply]
  exact neg_eq_iff_eq_neg.mp h

/-- Two units at right angles anticommute. -/
theorem Lo_anti (a b : ℍ[ℝ] × ℍ[ℝ]) (ha : a.1.re = 0) (hb : b.1.re = 0) (hab : odot a b = 0) :
    Lo a * Lo b = -(Lo b * Lo a) := by
  refine LinearMap.ext fun x => ?_
  simp only [Module.End.mul_apply, Lo_apply, LinearMap.neg_apply]
  exact flips_anticommute a b x ha hb hab

section Rules

variable {R : Type*} [Ring R]

theorem prod_sq (N X : R) (hN : N * N = -1) (hX : X * X = -1) (h : X * N = -(N * X)) :
    (N * X) * (N * X) = -1 := by
  calc (N * X) * (N * X) = N * (X * N) * X := by noncomm_ring
    _ = -((N * N) * (X * X)) := by rw [h]; noncomm_ring
    _ = -1 := by rw [hN, hX]; simp

theorem prod_anti_right (N X : R) (h : X * N = -(N * X)) :
    X * (N * X) = -((N * X) * X) := by
  rw [← mul_assoc, h, neg_mul]

theorem prod_anti_left (N X : R) (h : X * N = -(N * X)) :
    (N * X) * N = -(N * (N * X)) := by
  rw [mul_assoc, h, mul_neg]

theorem prod_comm (N X Y : R) (hN : Y * N = -(N * Y)) (hX : Y * X = -(X * Y)) :
    Y * (N * X) = (N * X) * Y := by
  rw [← mul_assoc, hN, neg_mul, mul_assoc, hX, mul_neg, neg_neg, mul_assoc]

end Rules

/-- **The five turns, made of the octonion's units.** `n` and `m` are units of momentum at right
angles: the direction and one across it; `qp`, `qo` the parts of the move along them. -/
def gens (n m : ℍ[ℝ]) (qo qp : ℝ) (hn0 : n.re = 0) (hm0 : m.re = 0) (hn : normSq n = 1)
    (hm : normSq m = 1) (hnm : n.imI * m.imI + n.imJ * m.imJ + n.imK * m.imK = 0) :
    Gens (Module.End ℝ (ℍ[ℝ] × ℍ[ℝ])) :=
  have sX : Lo (0, DiracWalk.Iq) * Lo (0, DiracWalk.Iq) = -1 :=
    Lo_sq _ (by simp) (by simp [osq, Quaternion.normSq_def', DiracWalk.Iq])
  have sY : Lo ((0 : ℍ[ℝ]), (1 : ℍ[ℝ])) * Lo (0, 1) = -1 := Lo_sq _ (by simp) (by simp [osq])
  have sN : Lo (n, 0) * Lo (n, 0) = -1 := Lo_sq _ hn0 (by simp [osq, hn])
  have sM : Lo (m, 0) * Lo (m, 0) = -1 := Lo_sq _ hm0 (by simp [osq, hm])
  have aXY : Lo (0, DiracWalk.Iq) * Lo ((0 : ℍ[ℝ]), (1 : ℍ[ℝ])) = -(Lo (0, 1) * Lo (0, DiracWalk.Iq)) :=
    Lo_anti _ _ (by simp) (by simp) (by simp [odot, DiracWalk.Iq])
  have aXN : Lo (0, DiracWalk.Iq) * Lo (n, 0) = -(Lo (n, 0) * Lo (0, DiracWalk.Iq)) :=
    Lo_anti _ _ (by simp) hn0 (by simp [odot])
  have aXM : Lo (0, DiracWalk.Iq) * Lo (m, 0) = -(Lo (m, 0) * Lo (0, DiracWalk.Iq)) :=
    Lo_anti _ _ (by simp) hm0 (by simp [odot])
  have aYN : Lo ((0 : ℍ[ℝ]), (1 : ℍ[ℝ])) * Lo (n, 0) = -(Lo (n, 0) * Lo (0, 1)) :=
    Lo_anti _ _ (by simp) hn0 (by simp [odot])
  have aYM : Lo ((0 : ℍ[ℝ]), (1 : ℍ[ℝ])) * Lo (m, 0) = -(Lo (m, 0) * Lo (0, 1)) :=
    Lo_anti _ _ (by simp) hm0 (by simp [odot])
  have aNM : Lo (n, 0) * Lo (m, 0) = -(Lo (m, 0) * Lo (n, 0)) :=
    Lo_anti _ _ hn0 hm0 (by simp [odot, hn0, hm0]; linarith)
  have aYX : Lo ((0 : ℍ[ℝ]), (1 : ℍ[ℝ])) * Lo (0, DiracWalk.Iq) = -(Lo (0, DiracWalk.Iq) * Lo (0, 1)) := by
    rw [aXY, neg_neg]
  have aMN : Lo (m, 0) * Lo (n, 0) = -(Lo (n, 0) * Lo (m, 0)) := by rw [aNM, neg_neg]
  have aMX : Lo (m, 0) * Lo (0, DiracWalk.Iq) = -(Lo (0, DiracWalk.Iq) * Lo (m, 0)) := by rw [aXM, neg_neg]
  { X := Lo (0, DiracWalk.Iq)
    Y := Lo (0, 1)
    Z := Lo (n, 0) * Lo (0, DiracWalk.Iq)
    Qo := qo • Lo (m, 0)
    Qp := qp • Lo (n, 0)
    qo := qo
    qp := qp
    XX := sX
    YY := sY
    ZZ := prod_sq _ _ sN sX aXN
    QoQo := by rw [smul_mul_smul_comm, sM]; simp [pow_two]
    QpQp := by rw [smul_mul_smul_comm, sN]; simp [pow_two]
    XY := aXY
    XZ := prod_anti_right _ _ aXN
    XQp := by rw [mul_smul_comm, smul_mul_assoc, aXN, smul_neg]
    XQo := by rw [mul_smul_comm, smul_mul_assoc, aXM, smul_neg]
    YZ := prod_comm _ _ _ aYN aYX
    YQp := by rw [mul_smul_comm, smul_mul_assoc, aYN, smul_neg]
    YQo := by rw [mul_smul_comm, smul_mul_assoc, aYM, smul_neg]
    ZQp := by rw [mul_smul_comm, smul_mul_assoc, prod_anti_left _ _ aXN, smul_neg]
    ZQo := by
      rw [mul_smul_comm, smul_mul_assoc]
      rw [(prod_comm _ _ _ aMN aMX).symm]
    QpQo := by rw [smul_mul_smul_comm, smul_mul_smul_comm, aNM, smul_neg, mul_comm qp qo] }

section Law

set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

variable (n m : ℍ[ℝ]) (qo qp : ℝ) (hn0 : n.re = 0) (hm0 : m.re = 0) (hn : normSq n = 1)
  (hm : normSq m = 1) (hnm : n.imI * m.imI + n.imJ * m.imJ + n.imK * m.imK = 0)

/-- The turn of the direction among the five is the two multiplications of
`BodyOctonion.direction_is_move_dwell`. -/
theorem Z_apply (Ψ : ℍ[ℝ] × ℍ[ℝ]) :
    (gens n m qo qp hn0 hm0 hn hm hnm).Z Ψ
      = (n * Ψ.2 * DiracWalk.Iq, star n * Ψ.1 * DiracWalk.Iq) :=
  direction_is_move_dwell n Ψ

/-- The move among the five is the multiplication by the quaternion `r − qo·m − qp·n`
(`MassLaw.move_is_omul`). -/
theorem mv_apply (r : ℝ) (Ψ : ℍ[ℝ] × ℍ[ℝ]) :
    (gens n m qo qp hn0 hm0 hn hm hnm).mv r Ψ = omul ((r : ℍ[ℝ]) - qo • m - qp • n, 0) Ψ := by
  refine Prod.ext ?_ ?_ <;>
    simp [Gens.mv, gens, omul, sub_mul, Quaternion.coe_mul_eq_smul] <;> abel

/-- Half the mass flip among the five is the multiplication by `(ch, −sh)` (`MassLaw.flip_is_omul`). -/
theorem Mh_apply (ch sh : ℝ) (Ψ : ℍ[ℝ] × ℍ[ℝ]) :
    (gens n m qo qp hn0 hm0 hn hm hnm).Mh ch sh Ψ = omul ((ch : ℍ[ℝ]), -(sh : ℍ[ℝ])) Ψ := by
  refine Prod.ext ?_ ?_ <;>
    simp [Gens.Mh, gens, omul, Quaternion.coe_mul_eq_smul, Quaternion.mul_coe_eq_smul] <;> abel

/-- The dwell among the five is the multiplication by `(ca, −sa·i)` (`MassLaw.dwell_is_omul`). -/
theorem Dw_apply (ca sa : ℝ) (Ψ : ℍ[ℝ] × ℍ[ℝ]) :
    (gens n m qo qp hn0 hm0 hn hm hnm).Dw ca sa Ψ = omul ((ca : ℍ[ℝ]), -(sa • DiracWalk.Iq)) Ψ := by
  have hI : star DiracWalk.Iq = -DiracWalk.Iq := by ext <;> simp [DiracWalk.Iq]
  refine Prod.ext ?_ ?_ <;>
    simp [Gens.Dw, gens, omul, hI, Quaternion.coe_mul_eq_smul] <;> abel

include hn0 hm0 hn hm hnm in
/-- **The octonion's units obey the rules of the five turns.** There are five turns with the rules
of `DirectionFlip.Gens` in which the dwell is the unit `(0, i)`, the mass is `(0, 1)`, the two parts of
the move are the units `m` and `n` of momentum with the sizes `qo` and `qp`, and the direction's
turn is "`(0, i)`, then `n`". -/
theorem octonion_obeys_rules :
    ∃ G : Gens (Module.End ℝ (ℍ[ℝ] × ℍ[ℝ])),
      G.X = Lo (0, DiracWalk.Iq) ∧ G.Y = Lo (0, 1) ∧ G.Z = Lo (n, 0) * Lo (0, DiracWalk.Iq)
        ∧ G.Qo = qo • Lo (m, 0) ∧ G.Qp = qp • Lo (n, 0) ∧ G.qo = qo ∧ G.qp = qp :=
  ⟨gens n m qo qp hn0 hm0 hn hm hnm, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **The law of one direction holds for the octonion.** For the five turns `gens`, made of the
octonion's units: the loop of two steps times its inverse is one, and plus its inverse is
`2 − 4 ca² (4 ch² sh² r² + qo² + qp² − 4 b0² b1² qp²)`, that is
`sin² E = cos² a (sin² μ r² + |q|² − sin² β q_p²)`. The statement is `DirectionFlip.direction_law`
for these turns, word for word. -/
theorem octonion_direction_law (ch sh b0 b1 ca sa r : ℝ) (hh : ch ^ 2 + sh ^ 2 = 1)
    (hb : b0 ^ 2 + b1 ^ 2 = 1) (ha : ca ^ 2 + sa ^ 2 = 1)
    (hmv : r ^ 2 + (gens n m qo qp hn0 hm0 hn hm hnm).qo ^ 2
      + (gens n m qo qp hn0 hm0 hn hm hnm).qp ^ 2 = 1) :
    type_of% ((gens n m qo qp hn0 hm0 hn hm hnm).direction_law ch sh b0 b1 ca sa r hh hb ha hmv) :=
  (gens n m qo qp hn0 hm0 hn hm hnm).direction_law ch sh b0 b1 ca sa r hh hb ha hmv

end Law

end

end TopDown.Dynamics.Body.DirectionOctonion
