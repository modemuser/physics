import Mathlib
import TopDown.Rule.TickAsRounds

/-!
# The parity of a source bit's coefficient after rounds of events of two on the eight links (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOT-353
**Shows:**
- `round_entries`: after one, two, three rounds (in the order 1, 2, 3) every entry is 0 or ±1. `odd_count_one`, `odd_count_two`, `odd_count_three`: so a source bit has an odd coefficient in exactly 2, 4, 8 links. A bit flips an ODD number of wires in each link it reaches, after round one, two AND three.
- `three_rounds_all_odd`: after three rounds every entry of the product is `±1`.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
- Put in: a link is a bundle; wires copied without limit (BOT-118 counts copies as a choice); the pairing and signs of TickAsRounds. The route counts are the textbook unique-route property of a butterfly.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Bridge.RoundsParity

open TopDown.Rule.TickAsRounds Matrix

/-- Entries are `0` or `±1` after one, two, three rounds, and `±1` everywhere after three. -/
theorem round_entries :
    (∀ i j : Link, (round1 i j) ^ 2 ≤ 1) ∧
    (∀ i j : Link, ((round1 * round2) i j) ^ 2 ≤ 1) ∧
    (∀ i j : Link, ((round1 * round2 * round3) i j) ^ 2 = 1) := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

theorem three_rounds_all_odd : ∀ i j : Link, (round1 * round2 * round3) i j % 2 = 1 := by decide

/-- Each bit has an odd coefficient in exactly 2, 4, 8 links after one, two, three rounds. -/
theorem odd_count_one : ∀ j : Link, (Finset.univ.filter fun i => round1 i j % 2 = 1).card = 2 := by decide
theorem odd_count_two :
    ∀ j : Link, (Finset.univ.filter fun i => (round1 * round2) i j % 2 = 1).card = 4 := by decide
theorem odd_count_three :
    ∀ j : Link, (Finset.univ.filter fun i => (round1 * round2 * round3) i j % 2 = 1).card = 8 := by decide

/-- **Six rounds with no NOT between them: eight times the identity.** -/
theorem six_rounds_plain :
    (round1 * round2 * round3) * (round1 * round2 * round3) = 8 • (1 : Matrix Link Link ℤ) := by
  decide

/-- A matrix, a diagonal, the same matrix: the entry is a sum over the middle index. -/
theorem triple_apply (M : Matrix Link Link ℤ) (d : Link → ℤ) (i j : Link) :
    (M * diagonal d * M) i j = ∑ k : Link, M i k * d k * M k j := by
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_diagonal]

/-- **Any NOTs between the two sets of three rounds: every coefficient is even.** -/
theorem any_nots_between_even (d : Link → ℤ) (hd : ∀ s, d s = 1 ∨ d s = -1) (i j : Link) :
    ((round1 * round2 * round3) * diagonal d * (round1 * round2 * round3)) i j % 2 = 0 := by
  have hP : ∀ a b, (round1 * round2 * round3) a b % 2 = 1 := three_rounds_all_odd
  have hterm : ∀ k : Link,
      ((round1 * round2 * round3) i k * d k * (round1 * round2 * round3) k j) % 2 = 1 := by
    intro k
    have h1 := hP i k
    have h2 := hP k j
    rcases hd k with h | h <;> rw [h] <;> simp [Int.mul_emod, h1, h2]
  have hsum := triple_apply (round1 * round2 * round3) d i j
  rw [hsum, Finset.sum_int_mod]
  simp only [hterm, Finset.sum_const, Finset.card_univ]
  have : Fintype.card Link = 8 := by decide
  rw [this]; simp

/-- **The NAND's one NOT moves every coefficient by two (so no parity).** -/
theorem nand_changes_by_pp :
    (round1 * round2 * round3) * diagonal nandSign * (round1 * round2 * round3)
      = (round1 * round2 * round3) * (round1 * round2 * round3)
        - 2 • Matrix.vecMulVec (fun i => (round1 * round2 * round3) i (true, true, true))
            (fun j => (round1 * round2 * round3) (true, true, true) j) := by
  decide

end TopDown.Bridge.RoundsParity
