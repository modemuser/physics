import TopDown.Rule.TickAsRounds

/-!
# The tick as a graph of events of two (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOT-057, BOT-058, BOT-059
**Shows:**
- Formalises top-down statements including W_sq, W_sum_row, W_sum_col, rounds_then_turns, step is single flips, body_is_single_turns.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Rule.TickAsGraph

open Matrix TopDown.Rule.TickAsRounds

/-- The wire of the sum: all three signs plus. -/
def o : Link := (false, false, false)

/-- The three rounds. -/
def W : Matrix Link Link ℤ := round1 * round2 * round3

theorem W_sq : ∀ s t, (W * W) s t = if s = t then 8 else 0 := by decide

theorem W_sum_row : ∀ t, W o t = 1 := by decide

theorem W_sum_col : ∀ s, W s o = 1 := by decide

variable (A : Type*) [CommRing A]

/-- The rounds, with amounts in any ring. -/
def Wc : Matrix Link Link A := W.map (Int.castRingHom A)

variable {A}

/-- `a` on the sum's wire, `b` on each difference's wire. -/
def turns (a b : A) : Link → A := fun k => if k = o then a else b

/-- **Rounds, single turns, rounds.** -/
theorem rounds_then_turns (a b : A) (s t : Link) :
    (Wc A * diagonal (turns a b) * Wc A) s t = (a - b) + if s = t then 8 * b else 0 := by
  have hsq : (Wc A * Wc A) s t = if s = t then 8 else 0 := by
    have h : Wc A * Wc A = (W * W).map (Int.castRingHom A) := (Matrix.map_mul).symm
    rw [h, Matrix.map_apply, W_sq]
    split_ifs <;> simp
  have hrow : ∀ k, Wc A o k = 1 := fun k => by simp [Wc, W_sum_row]
  have hcol : ∀ k, Wc A k o = 1 := fun k => by simp [Wc, W_sum_col]
  have e : (Wc A * diagonal (turns a b) * Wc A) s t =
      b * (Wc A * Wc A) s t + (a - b) * (Wc A s o * Wc A o t) := by
    have key : ∀ k : Link, Wc A s k * turns a b k * Wc A k t =
        b * (Wc A s k * Wc A k t) + if k = o then (a - b) * (Wc A s o * Wc A o t) else 0 := by
      intro k
      by_cases hk : k = o
      · subst hk; simp [turns]; ring
      · simp [turns, hk]; ring
    rw [Matrix.mul_apply (M := Wc A * diagonal (turns a b)), Matrix.mul_apply (M := Wc A),
      Finset.mul_sum]
    simp_rw [Matrix.mul_diagonal]
    rw [Finset.sum_congr rfl fun k _ => key k, Finset.sum_add_distrib]
    simp
  rw [e, hsq, hrow, hcol]
  split_ifs <;> ring

/-- **The NOR is single flips**: the sum keeps its sign, each difference flips. -/
theorem nor_is_single_flips (s t : Link) :
    (Wc A * diagonal (turns (1 : A) (-1)) * Wc A) s t = 2 - if s = t then 8 else 0 := by
  rw [rounds_then_turns]
  split_ifs <;> ring

/-- **The body's rule is single turns** in the same graph: the sum turned back by `θ`, each
difference turned forward and flipped. Eight times `(2cos θ/8)·(sum) − e^{iθ}·(own)`. -/
theorem body_is_single_turns (θ : ℂ) (s t : Link) :
    (Wc ℂ * diagonal (turns (Complex.exp (-θ * Complex.I)) (-Complex.exp (θ * Complex.I))) *
        Wc ℂ) s t =
      2 * Complex.cos θ - if s = t then 8 * Complex.exp (θ * Complex.I) else 0 := by
  rw [rounds_then_turns, Complex.two_cos]
  split_ifs <;> ring

/-- **NAND is NOR relabelled**: minus the scattering rule with each amount counted with its
link's sign. -/
theorem nand_is_nor_relabelled : mirror8 = -(diagonal par * scatter8 * diagonal par) := by
  decide

/-! ## Travel in thirds -/

/-- The rounds for the three signs, with amounts in any ring. -/
def R1 : Matrix Link Link A := round1.map (Int.castRingHom A)
def R2 : Matrix Link Link A := round2.map (Int.castRingHom A)
def R3 : Matrix Link Link A := round3.map (Int.castRingHom A)

/-- One step along the first axis: what was sent out along link `t` goes forward (`a`) or
backward (`b`) by its first sign, and arrives named by where it came from (that sign turned
over). -/
def G1 (a b : A) : Matrix Link Link A :=
  fun s t => if s = (!t.1, t.2.1, t.2.2) then (if t.1 then b else a) else 0

/-- One step along the second axis. -/
def G2 (a b : A) : Matrix Link Link A :=
  fun s t => if s = (t.1, !t.2.1, t.2.2) then (if t.2.1 then b else a) else 0

/-- One step along the third axis. -/
def G3 (a b : A) : Matrix Link Link A :=
  fun s t => if s = (t.1, t.2.1, !t.2.2) then (if t.2.2 then b else a) else 0

set_option maxHeartbeats 1600000 in
theorem G2_comm_R1 (a b : A) : G2 a b * (R1 : Matrix Link Link A) = R1 * G2 a b := by
  ext ⟨s1, s2, s3⟩ ⟨t1, t2, t3⟩
  cases s1 <;> cases s2 <;> cases s3 <;> cases t1 <;> cases t2 <;> cases t3 <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, G2, R1, round1, sgn]

set_option maxHeartbeats 1600000 in
theorem G3_comm_R1 (a b : A) : G3 a b * (R1 : Matrix Link Link A) = R1 * G3 a b := by
  ext ⟨s1, s2, s3⟩ ⟨t1, t2, t3⟩
  cases s1 <;> cases s2 <;> cases s3 <;> cases t1 <;> cases t2 <;> cases t3 <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, G3, R1, round1, sgn]

set_option maxHeartbeats 1600000 in
theorem G3_comm_R2 (a b : A) : G3 a b * (R2 : Matrix Link Link A) = R2 * G3 a b := by
  ext ⟨s1, s2, s3⟩ ⟨t1, t2, t3⟩
  cases s1 <;> cases s2 <;> cases s3 <;> cases t1 <;> cases t2 <;> cases t3 <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, G3, R2, round2, sgn]

/-- **The tick in thirds.** Travel along the three axes after "rounds, turns, rounds" is: rounds,
turns, and then for each axis its round and one step along it. `a k`, `b k`: a step forward and
backward along axis `k`. -/
theorem tick_in_thirds (a b : Fin 3 → A) (d : Link → A) :
    (G1 (a 0) (b 0) * G2 (a 1) (b 1) * G3 (a 2) (b 2)) *
        ((R1 * R2 * R3) * diagonal d * (R1 * R2 * R3)) =
      (G1 (a 0) (b 0) * R1) * (G2 (a 1) (b 1) * R2) * (G3 (a 2) (b 2) * R3) *
        diagonal d * (R1 * R2 * R3) := by
  have h21 := G2_comm_R1 (a 1) (b 1)
  have h31 := G3_comm_R1 (a 2) (b 2)
  have h32 := G3_comm_R2 (a 2) (b 2)
  have step : G1 (a 0) (b 0) * G2 (a 1) (b 1) * G3 (a 2) (b 2) * (R1 * R2 * R3 : Matrix Link Link A) =
      (G1 (a 0) (b 0) * R1) * (G2 (a 1) (b 1) * R2) * (G3 (a 2) (b 2) * R3) := by
    calc G1 (a 0) (b 0) * G2 (a 1) (b 1) * G3 (a 2) (b 2) * (R1 * R2 * R3 : Matrix Link Link A)
        = G1 (a 0) (b 0) * (G2 (a 1) (b 1) * (G3 (a 2) (b 2) * R1)) * R2 * R3 := by
          simp only [mul_assoc]
      _ = G1 (a 0) (b 0) * ((G2 (a 1) (b 1) * R1) * G3 (a 2) (b 2)) * R2 * R3 := by
          rw [h31]; simp only [mul_assoc]
      _ = G1 (a 0) (b 0) * R1 * (G2 (a 1) (b 1) * (G3 (a 2) (b 2) * R2)) * R3 := by
          rw [h21]; simp only [mul_assoc]
      _ = _ := by rw [h32]; simp only [mul_assoc]
  rw [← step]
  simp only [mul_assoc]

end TopDown.Rule.TickAsGraph
