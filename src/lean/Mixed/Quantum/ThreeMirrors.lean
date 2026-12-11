import Mixed.Quantum.FixedOrderHand
import TopDown.Floor.GateOfThree

/-!
# Three mirrors on the walk and on nodes (MAT-075; BOT-339, WAL-087, WAL-088; runs 1470 to 1474)

**Records:** BOT-367, QUA-142, QUA-143
**Shows:**
- **A tick made of two mirrors is run backwards by either of them** (`two_mirrors_reverse`, `two_mirrors_inverse`): in any monoid, if `A * A = 1` and `B * B = 1` then `(A * B) * (B * A) = 1` and `A * (A * B) * A = B * A`.
- **The body's step is two mirrors** (`gam_sq`, `swapMove_sq`, `step_two_mirrors`): `step a w = gam a * swapMove w`, where `swapMove w` exchanges the pair's two χ while each moves, and `gam a` is the mirror of the pair's plane made by the flip angle. Both are their own inverse (the second for a move of size one).
- **Exchanging the pair's two χ and turning by the flip angle runs the body backwards** (the walk's chiral identity, as `Physics/SlabGauge.chiral_conj` in the symmetric frame; it rests on the map's pairing, the second χ moved by the first's move undone; the bare exchange does not do it) (`gam_reverses`): `gam a * step a.
- **The same in places, for any field of flip angles** (`gamPlaces_latticeStep`, `time_mirror_in_places`): on the map's net, `latticeStep a (Γ (latticeStep a (Γ Ψ))) = Ψ` with `Γ = gamPlaces a` acting place by place. Nothing is assumed of `a`.
- **Conjugating with the spin turned over, and every place sent to its opposite, keeps the step** (`move_flipConj`, `moveInv_flipConj`, `flipConj_latticeStep`): with `flipConj ψ n = ψ (−n) * j`, `latticeStep (a ∘ neg) (flipConj Ψ) = flipConj (latticeStep a Ψ)`.
**Does not show:**
- That inversion alone, or conjugation alone, carries the walk to the walk with the other order: for the half trace it is `FixedOrderHand.r_inversion`, for the step `FixedOrderHand.body_inverted`; in places with link phases and a potential it is computed (run 1471, to 2e-15).
- The table of the two signs (order, writing) for the eight products, and that what a body writes (the slope of its phase a tick in the flip angle, twice the imaginary part of the meeting of the pair's two χ) changes sign under `gam` and under `flipConj`: computed (run 1471), not in Lean.
- Anything about a horizon or a face (runs 1472 to 1474, computed), about the graph that grows, or that a node mirror is what a walk mirror is the view of: those ties are readings.
- The walk is borrowed (QUA-005, BOD-040); the fixed order is presumed (BOT-339); calling `gam` time reversal, `flipConj` the antimatter mirror and the inversion the hand are names.
**Rests on:** ThreeThirdsOrder
-/

namespace Mixed.Quantum.ThreeMirrors

open Quaternion Matrix TopDown.Dynamics.Body.DiracWalk TopDown.Statics.Green.GreenFunction

/-! ## A tick of two mirrors, and of three -/

theorem two_mirrors_inverse {M : Type*} [Monoid M] {A B : M} (hA : A * A = 1) (hB : B * B = 1) :
    (A * B) * (B * A) = 1 := by
  rw [mul_assoc, ← mul_assoc B B A, hB, one_mul, hA]

/-- **Either mirror runs the tick backwards.** -/
theorem two_mirrors_reverse {M : Type*} [Monoid M] {A B : M} (hA : A * A = 1) :
    A * (A * B) * A = B * A := by
  rw [← mul_assoc, hA, one_mul]

/-- **Three self-undoing thirds: backwards is the reversed order.** -/
theorem three_mirrors_inverse {M : Type*} [Monoid M] {A B C : M} (hA : A * A = 1) (hB : B * B = 1)
    (hC : C * C = 1) : (A * B * C) * (C * B * A) = 1 := by
  calc (A * B * C) * (C * B * A) = A * (B * (C * C) * B) * A := by simp only [mul_assoc]
    _ = 1 := by rw [hC, mul_one, hB, mul_one, hA]

/-! ## The body's step is two mirrors -/

noncomputable section

/-- The mirror of the pair's plane made by the flip angle `a`: the two χ exchanged, then the flip. -/
def gam (a : ℝ) : Matrix (Fin 2) (Fin 2) ℍ[ℝ] :=
  !![((-Real.sin a : ℝ) : ℍ[ℝ]), ((Real.cos a : ℝ) : ℍ[ℝ]);
     ((Real.cos a : ℝ) : ℍ[ℝ]), ((Real.sin a : ℝ) : ℍ[ℝ])]

/-- The pair's two χ exchanged while each moves. -/
def swapMove (w : ℍ[ℝ]) : Matrix (Fin 2) (Fin 2) ℍ[ℝ] := !![0, star w; w, 0]

theorem gam_sq (a : ℝ) : gam a * gam a = 1 := by
  have h := Real.sin_sq_add_cos_sq a
  rw [gam, mul_fin_two, one_fin_two]
  refine mat2_ext ?_ ?_ ?_ ?_ <;>
    simp only [of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one] <;>
    (ext <;> simp <;> try nlinarith [h])

theorem swapMove_sq {w : ℍ[ℝ]} (h : normSq w = 1) : swapMove w * swapMove w = 1 := by
  rw [swapMove, mul_fin_two, one_fin_two]
  simp [unit_star_mul h, unit_mul_star h]

/-- **The step is the swap with the move, then the mirror of the pair's plane.** -/
theorem step_two_mirrors (a : ℝ) (w : ℍ[ℝ]) : step a w = gam a * swapMove w := by
  rw [gam, swapMove, mul_fin_two, step]
  refine mat2_ext ?_ ?_ ?_ ?_ <;>
    simp only [of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one] <;>
    (ext <;> simp)

/-- **Exchanging the pair's two χ runs the body backwards**: for every flip angle and every move. -/
theorem gam_reverses (a : ℝ) (w : ℍ[ℝ]) : gam a * step a w * gam a = stepInv a w := by
  have h := Real.sin_sq_add_cos_sq a
  rw [step_two_mirrors, ← mul_assoc, gam_sq, one_mul, gam, swapMove, mul_fin_two, stepInv]
  refine mat2_ext ?_ ?_ ?_ ?_ <;>
    simp only [of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one] <;>
    (ext <;> simp <;> ring)

/-! ## The same in places, for any field of flip angles -/

/-- The mirror of the pair's plane, place by place, with the flip angle of each place. -/
def gamPlaces (a : Z3 → ℝ) (Ψ : (Z3 → ℍ[ℝ]) × (Z3 → ℍ[ℝ])) : (Z3 → ℍ[ℝ]) × (Z3 → ℍ[ℝ]) :=
  (fun n => -(Real.sin (a n) • Ψ.1 n) + Real.cos (a n) • Ψ.2 n,
   fun n => Real.cos (a n) • Ψ.1 n + Real.sin (a n) • Ψ.2 n)

/-- After a step, the mirror leaves the bare exchange: each χ moved, in the other's seat. -/
theorem gamPlaces_latticeStep (a : Z3 → ℝ) (Ψ : (Z3 → ℍ[ℝ]) × (Z3 → ℍ[ℝ])) :
    gamPlaces a (latticeStep a Ψ) = (weylInv Ψ.2, weylMove Ψ.1) := by
  refine Prod.ext ?_ ?_ <;> funext n
  · have h := Real.sin_sq_add_cos_sq (a n)
    dsimp only [gamPlaces, latticeStep]
    match_scalars <;> first | ring1 | linear_combination h
  · have h := Real.sin_sq_add_cos_sq (a n)
    dsimp only [gamPlaces, latticeStep]
    match_scalars <;> first | ring1 | linear_combination h

/-- **In places, for any field of flip angles: the mirror, a step, the mirror, a step give back what
went in.** So the mirror carries the step to the step undone. -/
theorem time_mirror_in_places (a : Z3 → ℝ) (Ψ : (Z3 → ℍ[ℝ]) × (Z3 → ℍ[ℝ])) :
    latticeStep a (gamPlaces a (latticeStep a (gamPlaces a Ψ))) = Ψ := by
  rw [gamPlaces_latticeStep]
  refine Prod.ext ?_ ?_ <;> funext n
  · have h := Real.sin_sq_add_cos_sq (a n)
    dsimp only [latticeStep]
    rw [weylMove_weylInv, weylInv_weylMove]
    dsimp only [gamPlaces]
    match_scalars <;> first | ring1 | linear_combination h
  · have h := Real.sin_sq_add_cos_sq (a n)
    dsimp only [latticeStep]
    rw [weylMove_weylInv, weylInv_weylMove]
    dsimp only [gamPlaces]
    match_scalars <;> first | ring1 | linear_combination h

/-! ## Conjugation with the spin turned over, every place sent to its opposite -/

/-- Every place to its opposite, every amount times `j` from the right (conjugation of the two
complex amounts with the spin turned over). -/
def flipConj (ψ : Z3 → ℍ[ℝ]) : Z3 → ℍ[ℝ] := fun n => ψ (-n) * Jq

lemma IJ : Iq * Jq = -(Jq * Iq) := by ext <;> simp [Iq, Jq]

lemma kk (q x : ℍ[ℝ]) : q * (x * Jq) * Iq = -(q * x * Iq * Jq) := by
  rw [mul_assoc q (x * Jq) Iq, mul_assoc x Jq Iq, mul_assoc (q * x) Iq Jq, IJ, mul_neg, neg_neg,
    mul_assoc q x]

theorem move_flipConj (q : ℍ[ℝ]) (b : Fin 3) (ψ : Z3 → ℍ[ℝ]) :
    move q b (flipConj ψ) = flipConj (move q b ψ) := by
  funext n
  have e1 : -(n - ax b) = -n + ax b := by abel
  have e2 : -(n + ax b) = -n - ax b := by abel
  simp only [move, flipConj, e1, e2, kk, add_mul, smul_mul_assoc, sub_mul, sub_neg_eq_add]
  module

/-- The move undone is the move with the spin's unit reversed. -/
lemma moveInv_eq_move_neg (q : ℍ[ℝ]) (b : Fin 3) (ψ : Z3 → ℍ[ℝ]) :
    moveInv q b ψ = move (-q) b ψ := by
  funext n
  simp only [move, moveInv, neg_mul, sub_neg_eq_add, ← sub_eq_add_neg]
  first | exact add_comm _ _ | abel

theorem moveInv_flipConj (q : ℍ[ℝ]) (b : Fin 3) (ψ : Z3 → ℍ[ℝ]) :
    moveInv q b (flipConj ψ) = flipConj (moveInv q b ψ) := by
  rw [moveInv_eq_move_neg, moveInv_eq_move_neg, move_flipConj]

/-- **The step in places is kept**: conjugating with the spin turned over and sending every place to
its opposite carries the step in the field `a` to the step in the field `a` seen from the opposite
places. For an even field it is a symmetry. -/
theorem flipConj_latticeStep (a : Z3 → ℝ) (Ψ : (Z3 → ℍ[ℝ]) × (Z3 → ℍ[ℝ])) :
    latticeStep (fun n => a (-n)) (flipConj Ψ.1, flipConj Ψ.2) =
      (flipConj (latticeStep a Ψ).1, flipConj (latticeStep a Ψ).2) := by
  have h1 : weylMove (flipConj Ψ.1) = flipConj (weylMove Ψ.1) := by
    simp only [weylMove, move_flipConj]
  have h2 : weylInv (flipConj Ψ.2) = flipConj (weylInv Ψ.2) := by
    simp only [weylInv, moveInv_flipConj]
  refine Prod.ext ?_ ?_ <;> funext n
  · simp only [latticeStep, h1, h2, flipConj, sub_mul, smul_mul_assoc]
  · simp only [latticeStep, h1, h2, flipConj, add_mul, smul_mul_assoc]

/-- It turns a plane wave's phase the other way. -/
theorem cexp_mul_J (t : ℝ) : cexp t * Jq = Jq * cexp (-t) := by
  ext <;> simp [cexp, Jq, Real.cos_neg, Real.sin_neg]

end

/-! ## Gates: a ring of three NOTs, and the gate of three -/

open Mixed.Quantum.FixedOrderHand in
/-- **The ring with every wire reversed is the inverse tick.** -/
theorem ring_reversed_is_inverse :
    ∀ s : Bool × Bool × Bool, tickR (tickF s) = s ∧ tickF (tickR s) = s := by decide

/-- The ring seen in a mirror: gates 1 and 2 exchanged. -/
def ringMirror (s : Bool × Bool × Bool) : Bool × Bool × Bool := (s.1, s.2.2, s.2.1)

open Mixed.Quantum.FixedOrderHand in
/-- **Mirroring the ring carries the tick to its inverse.** -/
theorem ring_mirror_is_inverse :
    ∀ s : Bool × Bool × Bool, ringMirror (tickF (ringMirror s)) = tickR s := by decide

open Mixed.Quantum.FixedOrderHand in
/-- **Flipping every bit changes nothing on the ring.** -/
theorem ring_complement :
    ∀ s : Bool × Bool × Bool, tickF (!s.1, !s.2.1, !s.2.2) =
      (!(tickF s).1, !(tickF s).2.1, !(tickF s).2.2) := by decide

open TopDown.Floor.GateOfThree in
/-- **The gate of three is the same with its two inputs exchanged.** -/
theorem gate_inputs_swapped : ∀ p q r : Bool, ∀ k : Fin 3,
    gate ![q, p, r] (Equiv.swap 0 1 k) = gate ![p, q, r] k := by decide

open TopDown.Floor.GateOfThree in
/-- **With every bit flipped the NOR gate of three is the gate that writes `r xor AND(p, q)`.** -/
theorem gate_complement_is_and : ∀ p q r : Bool,
    (!(gate ![!p, !q, !r] 0), !(gate ![!p, !q, !r] 1), !(gate ![!p, !q, !r] 2)) =
      (p, q, xor r (p && q)) := by decide

open TopDown.Floor.GateOfThree in
/-- So flipping every bit is not a symmetry of the gate of three. -/
theorem gate_complement_ne :
    ∃ p q r : Bool, (!(gate ![!p, !q, !r] 2)) ≠ gate ![p, q, r] 2 := by decide

end Mixed.Quantum.ThreeMirrors
