import TopDown.Dynamics.Body.BodyOctonion
import TopDown.Rule.RoundsAsTurns

/-!
# The body's moves turn each χ on its own; the mass flip exchanges the two (a test of "E2 is the pair") (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOT-401, MAT-164
**Shows:**
- `each a b`: turn the first χ by `a` and the second by `b`, both from the left. `each_mul`: these compose factor by factor (a pair of quaternions side by side, no cross term).
- `move_is_each`: the body's move at `w` is `each w w̄`.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Body.PairTurns

open Quaternion Matrix TopDown.Dynamics.Body.DwellFlip TopDown.Dynamics.Body.DiracWalk

noncomputable section

/-- Turn each χ on its own, from the left: `(P, M) ↦ (a·P, b·M)`. -/
def each (a b : ℍ[ℝ]) : Module.End ℝ Amp :=
  (LinearMap.mulLeft ℝ a).prodMap (LinearMap.mulLeft ℝ b)

theorem each_apply (a b : ℍ[ℝ]) (Ψ : Amp) : each a b Ψ = (a * Ψ.1, b * Ψ.2) := rfl

/-- Two quaternions side by side: the turns compose factor by factor. -/
theorem each_mul (a b c d : ℍ[ℝ]) : each a b * each c d = each (a * c) (b * d) := by
  refine LinearMap.ext fun Ψ => ?_
  refine Prod.ext ?_ ?_ <;> simp [each]

/-- **The body's move is a turn of each χ on its own**: `w` on the first, `w̄` on the second. -/
theorem move_is_each (w : ℍ[ℝ]) : mvE w = each w (star w) := rfl

/-- **One χ alone, from the moves.** If `a = b·c` are units of move (`ā = −a` and so on), half of
"move `a`, plus move `c` then move `b`" turns the first χ by `a` and sends the second to nothing. -/
theorem first_alone {a b c : ℍ[ℝ]} (h : b * c = a) (ha : star a = -a) (hb : star b = -b)
    (hc : star c = -c) : (1 / 2 : ℝ) • (mvE a + mvE b * mvE c) = each a 0 := by
  refine LinearMap.ext fun Ψ => ?_
  refine Prod.ext ?_ ?_
  · simp only [mvE, each, LinearMap.smul_apply, LinearMap.add_apply, Module.End.mul_apply,
      LinearMap.prodMap_apply, LinearMap.mulLeft_apply, Prod.smul_fst, Prod.fst_add, ← mul_assoc, h]
    module
  · have e : star b * (star c * Ψ.2) = a * Ψ.2 := by rw [hb, hc, ← mul_assoc, neg_mul_neg, h]
    show (1 / 2 : ℝ) • (star a * Ψ.2 + star b * (star c * Ψ.2)) = 0 * Ψ.2
    rw [e, ha, neg_mul, zero_mul]
    module

/-- **The other χ alone**: half of "move `c` then move `b`, less move `a`". -/
theorem second_alone {a b c : ℍ[ℝ]} (h : b * c = a) (ha : star a = -a) (hb : star b = -b)
    (hc : star c = -c) : (1 / 2 : ℝ) • (mvE b * mvE c - mvE a) = each 0 a := by
  refine LinearMap.ext fun Ψ => ?_
  refine Prod.ext ?_ ?_
  · simp only [mvE, each, LinearMap.smul_apply, LinearMap.sub_apply, Module.End.mul_apply,
      LinearMap.prodMap_apply, LinearMap.mulLeft_apply, Prod.smul_fst, Prod.fst_sub, ← mul_assoc, h,
      zero_mul]
    module
  · have e : star b * (star c * Ψ.2) = a * Ψ.2 := by rw [hb, hc, ← mul_assoc, neg_mul_neg, h]
    show (1 / 2 : ℝ) • (star b * (star c * Ψ.2) - star a * Ψ.2) = a * Ψ.2
    rw [e, ha, neg_mul]
    module

lemma sI : star Iq = -Iq := by ext <;> simp [Iq]
lemma sJ : star Jq = -Jq := by ext <;> simp [Jq]
lemma sK : star Kq = -Kq := by ext <;> simp [Kq]
lemma jk : Jq * Kq = Iq := by ext <;> simp [Iq, Jq, Kq]
lemma ki : Kq * Iq = Jq := by ext <;> simp [Iq, Jq, Kq]
lemma ij : Iq * Jq = Kq := by ext <;> simp [Iq, Jq, Kq]

/-- **The six.** From the three units of move: each of `i, j, k` on the first χ alone and on the
second alone. -/
theorem six_alone :
    (1 / 2 : ℝ) • (mvE Iq + mvE Jq * mvE Kq) = each Iq 0 ∧
    (1 / 2 : ℝ) • (mvE Jq + mvE Kq * mvE Iq) = each Jq 0 ∧
    (1 / 2 : ℝ) • (mvE Kq + mvE Iq * mvE Jq) = each Kq 0 ∧
    (1 / 2 : ℝ) • (mvE Jq * mvE Kq - mvE Iq) = each 0 Iq ∧
    (1 / 2 : ℝ) • (mvE Kq * mvE Iq - mvE Jq) = each 0 Jq ∧
    (1 / 2 : ℝ) • (mvE Iq * mvE Jq - mvE Kq) = each 0 Kq :=
  ⟨first_alone jk sI sJ sK, first_alone ki sJ sK sI, first_alone ij sK sI sJ,
    second_alone jk sI sJ sK, second_alone ki sJ sK sI, second_alone ij sK sI sJ⟩

/-- **The mass flip exchanges the two χ's turns.** `rotE` is undone by `−rotE`. -/
theorem flip_exchanges (a b : ℍ[ℝ]) : rotE * each a b * (-rotE) = each b a ∧ rotE * (-rotE) = 1 := by
  constructor
  · refine LinearMap.ext fun Ψ => ?_
    refine Prod.ext ?_ ?_ <;> simp [rotE, each]
  · refine LinearMap.ext fun Ψ => ?_
    refine Prod.ext ?_ ?_ <;> simp [rotE]

/-- **So does the dwell flip.** `GE` is undone by `−GE`. -/
theorem dwell_exchanges (a b : ℍ[ℝ]) : GE * each a b * (-GE) = each b a ∧ GE * (-GE) = 1 := by
  have hII : Iq * Iq = -1 := by ext <;> simp [Iq]
  constructor
  · refine LinearMap.ext fun Ψ => ?_
    refine Prod.ext ?_ ?_ <;> simp [GE, each, mul_assoc, hII]
  · refine LinearMap.ext fun Ψ => ?_
    refine Prod.ext ?_ ?_ <;> simp [GE, mul_assoc, hII]

/-- **The mass flip is not a turn of each χ on its own.** -/
theorem flip_not_each : ¬ ∃ a b : ℍ[ℝ], rotE = each a b := by
  rintro ⟨a, b, h⟩
  have h2 := congrArg (fun f : Module.End ℝ Amp => (f ((1 : ℍ[ℝ]), (0 : ℍ[ℝ]))).2) h
  simp [rotE, each] at h2

/-- **Light's step is a turn of each χ on its own**: with flip angle nought the walk's step is
`w` on the first χ and `w̄` on the second. -/
theorem light_is_each (w : ℍ[ℝ]) : TopDown.Dynamics.Body.DiracWalk.step 0 w = !![w, 0; 0, star w] := by
  refine mat2_ext ?_ ?_ ?_ ?_ <;> simp [TopDown.Dynamics.Body.DiracWalk.step]

end

/-! ## The place's rounds: one, three, six -/

open TopDown.Rule.RoundsAsTurns

/-- **Two rounds close to a three**: `L1`, `L2` and `L1·L2`. -/
theorem two_rounds_three :
    L1 * L2 - L2 * L1 = 2 • (L1 * L2) ∧ L2 * (L1 * L2) - (L1 * L2) * L2 = 2 • L1 ∧
      (L1 * L2) * L1 - L1 * (L1 * L2) = 2 • L2 := by
  unfold L1 L2 sg; decide

/-- The two threes of three rounds. -/
def P1 := L1 + L2 * L3
def P2 := L2 + L3 * L1
def P3 := L3 + L1 * L2
def Q1 := L1 - L2 * L3
def Q2 := L2 - L3 * L1
def Q3 := L3 - L1 * L2

/-- **Three rounds are two threes**: each closes on itself. -/
theorem three_rounds_two_threes :
    P1 * P2 - P2 * P1 = 4 • P3 ∧ P2 * P3 - P3 * P2 = 4 • P1 ∧ P3 * P1 - P1 * P3 = 4 • P2 ∧
    Q1 * Q2 - Q2 * Q1 = -(4 • Q3) ∧ Q2 * Q3 - Q3 * Q2 = -(4 • Q1) ∧
      Q3 * Q1 - Q1 * Q3 = -(4 • Q2) := by
  unfold P1 P2 P3 Q1 Q2 Q3 L1 L2 L3 sg; decide

/-- **and the two threes commute with each other.** -/
theorem two_threes_commute :
    P1 * Q1 = Q1 * P1 ∧ P1 * Q2 = Q2 * P1 ∧ P1 * Q3 = Q3 * P1 ∧
    P2 * Q1 = Q1 * P2 ∧ P2 * Q2 = Q2 * P2 ∧ P2 * Q3 = Q3 * P2 ∧
    P3 * Q1 = Q1 * P3 ∧ P3 * Q2 = Q2 * P3 ∧ P3 * Q3 = Q3 * P3 := by
  unfold P1 P2 P3 Q1 Q2 Q3 L1 L2 L3 sg; decide

end TopDown.Body.PairTurns
