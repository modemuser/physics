import TopDown.Rule.TickAsGraph
import TopDown.Rule.Bottom
import TopDown.Quantum.PalindromeWalk

/-!
# The order of the thirds on the adopted place, and the second χ's hop (D13, D11) (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOT-349, QUA-135
**Shows:**
- *The adopted place has no order of thirds.* `R_comm12` and kin: the three rounds commute (over any ring; `TickAsRounds.rounds_commute` was over the integers). `G_comm12` and kin: the three steps along the axes commute.
- *The order lives in the χ.* `moves_do_not_commute`: the body's walk (`DiracWalk.weyl`) moves a χ (a quaternion) along x and y by factors that do not commute; `weyl_ne_mirror`: the move in the order x, y, z and its mirror (`MassLaw.weylMirror`, z, y, x) differ, already in their half traces (`1` against `−1` at `p =.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Rule.TwoFoursOrder

open Matrix Quaternion TopDown.Rule.TickAsRounds TopDown.Rule.TickAsGraph TopDown.Dynamics.Body.DiracWalk TopDown.Dynamics.Body.MassLaw

variable {A : Type*} [CommRing A]

/-! ## 1. The adopted place: the thirds commute -/

theorem R_comm12 : (R1 : Matrix Link Link A) * R2 = R2 * R1 := by
  simp only [R1, R2, ← Matrix.map_mul, rounds_commute.1]

theorem R_comm13 : (R1 : Matrix Link Link A) * R3 = R3 * R1 := by
  simp only [R1, R3, ← Matrix.map_mul, rounds_commute.2.1]

theorem R_comm23 : (R2 : Matrix Link Link A) * R3 = R3 * R2 := by
  simp only [R2, R3, ← Matrix.map_mul, rounds_commute.2.2]

set_option maxHeartbeats 1600000 in
theorem G_comm12 (a b c d : A) : G1 a b * G2 c d = G2 c d * G1 a b := by
  ext ⟨s1, s2, s3⟩ ⟨t1, t2, t3⟩
  cases s1 <;> cases s2 <;> cases s3 <;> cases t1 <;> cases t2 <;> cases t3 <;>
    simp [Matrix.mul_apply, G1, G2] <;> ring

set_option maxHeartbeats 1600000 in
theorem G_comm13 (a b c d : A) : G1 a b * G3 c d = G3 c d * G1 a b := by
  ext ⟨s1, s2, s3⟩ ⟨t1, t2, t3⟩
  cases s1 <;> cases s2 <;> cases s3 <;> cases t1 <;> cases t2 <;> cases t3 <;>
    simp [Matrix.mul_apply, G1, G3] <;> ring

set_option maxHeartbeats 1600000 in
theorem G_comm23 (a b c d : A) : G2 a b * G3 c d = G3 c d * G2 a b := by
  ext ⟨s1, s2, s3⟩ ⟨t1, t2, t3⟩
  cases s1 <;> cases s2 <;> cases s3 <;> cases t1 <;> cases t2 <;> cases t3 <;>
    simp [Matrix.mul_apply, G2, G3] <;> ring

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

/-- The third for the first axis: its round, then one step along it. -/
def third1 (a b : A) : Matrix Link Link A := G1 a b * R1
/-- The third for the second axis. -/
def third2 (a b : A) : Matrix Link Link A := G2 a b * R2
/-- The third for the third axis. -/
def third3 (a b : A) : Matrix Link Link A := G3 a b * R3

/-- **The three thirds commute pairwise**, for any steps along the axes. -/
theorem thirds_commute (a b c d e f : A) :
    third1 a b * third2 c d = third2 c d * third1 a b ∧
      third1 a b * third3 e f = third3 e f * third1 a b ∧
      third2 c d * third3 e f = third3 e f * third2 c d := by
  have h21 := G2_comm_R1 c d
  have h31 := G3_comm_R1 e f
  have h32 := G3_comm_R2 e f
  have h12 := G1_comm_R2 a b
  have h13 := G1_comm_R3 a b
  have h23 := G2_comm_R3 c d
  refine ⟨?_, ?_, ?_⟩
  · unfold third1 third2
    calc G1 a b * R1 * (G2 c d * R2) = G1 a b * (R1 * G2 c d) * R2 := by simp only [mul_assoc]
      _ = G1 a b * (G2 c d * R1) * R2 := by rw [h21]
      _ = (G1 a b * G2 c d) * (R1 * R2) := by simp only [mul_assoc]
      _ = (G2 c d * G1 a b) * (R2 * R1) := by rw [G_comm12, R_comm12]
      _ = G2 c d * (G1 a b * R2) * R1 := by simp only [mul_assoc]
      _ = G2 c d * (R2 * G1 a b) * R1 := by rw [h12]
      _ = G2 c d * R2 * (G1 a b * R1) := by simp only [mul_assoc]
  · unfold third1 third3
    calc G1 a b * R1 * (G3 e f * R3) = G1 a b * (R1 * G3 e f) * R3 := by simp only [mul_assoc]
      _ = G1 a b * (G3 e f * R1) * R3 := by rw [h31]
      _ = (G1 a b * G3 e f) * (R1 * R3) := by simp only [mul_assoc]
      _ = (G3 e f * G1 a b) * (R3 * R1) := by rw [G_comm13, R_comm13]
      _ = G3 e f * (G1 a b * R3) * R1 := by simp only [mul_assoc]
      _ = G3 e f * (R3 * G1 a b) * R1 := by rw [h13]
      _ = G3 e f * R3 * (G1 a b * R1) := by simp only [mul_assoc]
  · unfold third2 third3
    calc G2 c d * R2 * (G3 e f * R3) = G2 c d * (R2 * G3 e f) * R3 := by simp only [mul_assoc]
      _ = G2 c d * (G3 e f * R2) * R3 := by rw [h32]
      _ = (G2 c d * G3 e f) * (R2 * R3) := by simp only [mul_assoc]
      _ = (G3 e f * G2 c d) * (R3 * R2) := by rw [G_comm23, R_comm23]
      _ = G3 e f * (G2 c d * R3) * R2 := by simp only [mul_assoc]
      _ = G3 e f * (R3 * G2 c d) * R2 := by rw [h23]
      _ = G3 e f * R3 * (G2 c d * R2) := by simp only [mul_assoc]

/-- **The whole tick does not see the order of the axes.** Rounds, any turns on single wires,
then the thirds in the order x, y, z (`TickAsGraph.tick_in_thirds`) is the same as with the
thirds in the order z, y, x; so a palindrome of thirds over two ticks is two ticks of the same
rule. -/
theorem tick_any_order (a b : Fin 3 → A) (d : Link → A) :
    third1 (a 0) (b 0) * third2 (a 1) (b 1) * third3 (a 2) (b 2) * diagonal d * (R1 * R2 * R3) =
      third3 (a 2) (b 2) * third2 (a 1) (b 1) * third1 (a 0) (b 0) * diagonal d *
        (R1 * R2 * R3) := by
  obtain ⟨h12, h13, h23⟩ := thirds_commute (a 0) (b 0) (a 1) (b 1) (a 2) (b 2)
  congr 2
  calc third1 (a 0) (b 0) * third2 (a 1) (b 1) * third3 (a 2) (b 2)
      = third2 (a 1) (b 1) * (third1 (a 0) (b 0) * third3 (a 2) (b 2)) := by
        rw [h12, mul_assoc]
    _ = third2 (a 1) (b 1) * (third3 (a 2) (b 2) * third1 (a 0) (b 0)) := by rw [h13]
    _ = (third2 (a 1) (b 1) * third3 (a 2) (b 2)) * third1 (a 0) (b 0) := by rw [mul_assoc]
    _ = third3 (a 2) (b 2) * third2 (a 1) (b 1) * third1 (a 0) (b 0) := by rw [h23]

/-- `tick_in_thirds` read with the thirds named here: the order x, y, z of the travel. -/
theorem tick_in_thirds' (a b : Fin 3 → A) (d : Link → A) :
    (G1 (a 0) (b 0) * G2 (a 1) (b 1) * G3 (a 2) (b 2)) *
        ((R1 * R2 * R3) * diagonal d * (R1 * R2 * R3)) =
      third1 (a 0) (b 0) * third2 (a 1) (b 1) * third3 (a 2) (b 2) * diagonal d *
        (R1 * R2 * R3) :=
  tick_in_thirds a b d

/-! ## 2. The body's walk: the order lives in the χ -/

/-- **The walk's moves along x and y do not commute** (at a quarter turn: `(−i)(−j) = k`,
`(−j)(−i) = −k`). -/
theorem moves_do_not_commute :
    qx (Real.pi / 2) * qy (Real.pi / 2) ≠ qy (Real.pi / 2) * qx (Real.pi / 2) := by
  intro h
  have := congrArg (fun q : ℍ[ℝ] => q.imK) h
  simp [qx, qy] at this
  norm_num at this

/-- **The move and its mirror differ**: half traces `1` and `−1` at `(π/2, π/2, π/2)`. -/
theorem weyl_ne_mirror :
    (weyl (fun _ => Real.pi / 2)).re = 1 ∧ (weylMirror (fun _ => Real.pi / 2)).re = -1 := by
  rw [weyl_re, weylMirror_re]
  simp

/-! ## 3. Order and hop: one sign -/

/-- **The sign table.** The second χ's move with the order kept or reversed and the hop kept or
reversed: the odd part `sss` has the sign of the product of the two. -/
theorem sign_table (p : Fin 3 → ℝ) :
    (weyl p).re = TopDown.Dynamics.Field.Tick.csym p + Real.sin (p 0) * Real.sin (p 1) * Real.sin (p 2) ∧
      (weylMirror (-p)).re = TopDown.Dynamics.Field.Tick.csym p + Real.sin (p 0) * Real.sin (p 1) * Real.sin (p 2) ∧
      (weylMirror p).re = TopDown.Dynamics.Field.Tick.csym p - Real.sin (p 0) * Real.sin (p 1) * Real.sin (p 2) ∧
      (weyl (-p)).re = TopDown.Dynamics.Field.Tick.csym p - Real.sin (p 0) * Real.sin (p 1) * Real.sin (p 2) := by
  unfold TopDown.Dynamics.Field.Tick.csym
  rw [Fin.prod_univ_three]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [weyl_re]
  · rw [weylMirror_re]; simp only [Pi.neg_apply, Real.cos_neg, Real.sin_neg]; ring
  · rw [weylMirror_re]
  · rw [weyl_re]; simp only [Pi.neg_apply, Real.cos_neg, Real.sin_neg]; ring

/-- **Reversing the order is reversing the hop, for the law.** -/
theorem order_is_hop (p : Fin 3 → ℝ) : (weylMirror p).re = (weyl (-p)).re := by
  rw [(sign_table p).2.2.1, (sign_table p).2.2.2]

/-- **The map's second χ is both reversed** (`PalindromeWalk.weylMirror_neg`), so it carries the
first χ's half trace: the map's body has one cubic in both halves. -/
theorem map_second_both_reversed (p : Fin 3 → ℝ) :
    star (weyl p) = weylMirror (-p) ∧ (star (weyl p)).re = (weyl p).re := by
  refine ⟨(TopDown.Quantum.PalindromeWalk.weylMirror_neg p).symm, ?_⟩
  simp

/-! ## 4. The two fours carry the two signs of the odd part -/

/-- The phase a plane wave of momentum `p` picks up along a direction `d`. -/
def phase (p : Fin 3 → ℝ) (d : Fin 3 → ℤ) : ℝ := ∑ i, p i * (d i : ℝ)

theorem forward_cos (p : Fin 3 → ℝ) :
    ∑ j : Fin 4, Real.cos (phase p (Bottom.m j)) = 4 * TopDown.Dynamics.Field.Tick.csym p := by
  unfold TopDown.Dynamics.Field.Tick.csym phase
  simp [Fin.sum_univ_four, Fin.sum_univ_three, Fin.prod_univ_three, Bottom.m,
    Real.cos_add, Real.sin_add, Real.cos_neg, Real.sin_neg, mul_neg, neg_mul]
  ring

theorem forward_sin (p : Fin 3 → ℝ) :
    ∑ j : Fin 4, Real.sin (phase p (Bottom.m j)) =
      -4 * (Real.sin (p 0) * Real.sin (p 1) * Real.sin (p 2)) := by
  unfold phase
  simp [Fin.sum_univ_four, Fin.sum_univ_three, Bottom.m,
    Real.cos_add, Real.sin_add, Real.cos_neg, Real.sin_neg, mul_neg, neg_mul]
  ring

theorem backward_cos (p : Fin 3 → ℝ) :
    ∑ j : Fin 4, Real.cos (phase p (Bottom.line (true, j))) = 4 * TopDown.Dynamics.Field.Tick.csym p := by
  unfold TopDown.Dynamics.Field.Tick.csym phase
  simp [Fin.sum_univ_four, Fin.sum_univ_three, Fin.prod_univ_three, Bottom.m, Bottom.line,
    Real.cos_add, Real.sin_add, Real.cos_neg, Real.sin_neg, mul_neg, neg_mul]
  ring

theorem backward_sin (p : Fin 3 → ℝ) :
    ∑ j : Fin 4, Real.sin (phase p (Bottom.line (true, j))) =
      4 * (Real.sin (p 0) * Real.sin (p 1) * Real.sin (p 2)) := by
  unfold phase
  simp [Fin.sum_univ_four, Fin.sum_univ_three, Bottom.m, Bottom.line,
    Real.cos_add, Real.sin_add, Real.cos_neg, Real.sin_neg, mul_neg, neg_mul]
  ring

/-- **The two fours together are the field**: the odd parts cancel, the mean is `ccc`. -/
theorem two_fours_mean (p : Fin 3 → ℝ) :
    ((∑ j : Fin 4, Real.cos (phase p (Bottom.m j))) +
        ∑ j : Fin 4, Real.cos (phase p (Bottom.line (true, j)))) / 8 = TopDown.Dynamics.Field.Tick.csym p ∧
      (∑ j : Fin 4, Real.sin (phase p (Bottom.m j))) +
        ∑ j : Fin 4, Real.sin (phase p (Bottom.line (true, j))) = 0 := by
  rw [forward_cos, backward_cos, forward_sin, backward_sin]
  constructor <;> ring

end TopDown.Rule.TwoFoursOrder
