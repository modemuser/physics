import Mixed.Bridge.EightWires
import TopDown.Floor.Twist

/-!
# Do NOTs come in pairs? A flip's parity on a bundle, the ports of the second event, the storeys' sign patterns, and the second copy of E8 that one NOT reaches

**Records:** BOT-346, BOT-347, MAT-160
**Shows:**
- `flips_parity`: two bundles of equal length differ at `hamL A B` wires, and `sc A − sc B + 2·hamL A B` is a multiple of four. `flips_odd`: so if flipping one source bit changes a bundle's signed count by `2c`, the number of the bundle's wires that flip has the parity of `c`.
- `ones_even_iff`: a bundle of eight wires has an even number of ones (its sign pattern is one of E8's 128) exactly when its signed count is a multiple of four.
- `dark_port_ones`, `bright_port_ones`: in the two-slit net of `SignedCounts` (paths `S ++ V` and `S ++ NOT V`, ports after the second event of two) the ports' numbers of ones are `|S| + 2·(ones of V)` and `2·(ones of S) + |V|`: their parity never depends on the source.
- `odd_kinds`: one NOT (on wire 1) carries E8's 240 to the 112 pairs and the 128 sign patterns with an ODD number of minus signs (`WRo`, "the odd copy"); none of E8's 128 is in it.
- `twisted_scatter_keeps_odd`: the scattering rule read through one NOT (NOT, rule, NOT) keeps the odd copy (written with `notsL`, not as a matrix product). `scatter_odd_off`: the plain rule carries every odd pattern off whole numbers. `scatter_then_not`: the rule followed by one NOT carries E8 onto the odd copy.
**Does not show:**
- That a link of the map is eight wires, or that the eight links of a place are eight wires of one bundle (put in, as in `EightWires`).
**Rests on:** none (mathematics only)
-/

namespace Mixed.Bridge.NotsInPairs

open TopDown.Bridge.SignedCounts (sc sc_cons sc_eq_length_sub dark bright)
open Mixed.Bridge.EightWires
open TopDown.Rule.TickAsRounds
open Physics.E8.Storeys

/-! ## A flip's parity on a bundle -/

/-- The number of wires at which two bundles differ (position by position). -/
def hamL : List Bool → List Bool → ℕ
  | a :: A, b :: B => (if a = b then 0 else 1) + hamL A B
  | _, _ => 0

/-- **Signed counts and flips**: `sc A − sc B + 2·(wires that differ)` is a multiple of four. -/
theorem flips_parity : ∀ (A B : List Bool), A.length = B.length →
    (4 : ℤ) ∣ sc A - sc B + 2 * (hamL A B : ℤ)
  | [], [], _ => by simp [hamL]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: A, b :: B, h => by
    have ih := flips_parity A B (by simpa using h)
    rw [sc_cons, sc_cons]
    cases a <;> cases b <;> simp [hamL, TopDown.Floor.MeetingCount.sgn] <;> omega

/-- **A source bit with an odd coefficient flips an odd number of wires.** -/
theorem flips_odd (A B : List Bool) (hl : A.length = B.length) (c : ℤ)
    (h : sc A - sc B = 2 * c) : (hamL A B : ℤ) % 2 = c % 2 := by
  have := flips_parity A B hl
  omega

/-- **Eight wires: an even number of ones is a signed count that is a multiple of four.** -/
theorem ones_even_iff (A : List Bool) (h : A.length = 8) :
    A.count true % 2 = 0 ↔ (4 : ℤ) ∣ sc A := by
  rw [sc_eq_length_sub, h]
  omega

/-! ## The ports of the two-slit net -/

lemma count_flip (A : List Bool) : (TopDown.Bridge.SignedCounts.flip A).count true = A.length - A.count true := by
  induction A with
  | nil => simp [TopDown.Bridge.SignedCounts.flip]
  | cons a A ih =>
    have e : TopDown.Bridge.SignedCounts.flip (a :: A) = (!a) :: TopDown.Bridge.SignedCounts.flip A := rfl
    rw [e]
    have hle := List.count_le_length (a := true) (l := A)
    cases a <;> simp [ih] <;> omega

lemma flip_append (A B : List Bool) : TopDown.Bridge.SignedCounts.flip (A ++ B) = TopDown.Bridge.SignedCounts.flip A ++ TopDown.Bridge.SignedCounts.flip B := by simp [TopDown.Bridge.SignedCounts.flip]

lemma flip_flip (A : List Bool) : TopDown.Bridge.SignedCounts.flip (TopDown.Bridge.SignedCounts.flip A) = A := by
  simp [TopDown.Bridge.SignedCounts.flip, Function.comp_def]

/-- **The dark port's ones**: `|S| + 2·(ones of V)`, whatever the source. -/
theorem dark_port_ones (S V : List Bool) :
    ((dark (S ++ V) (S ++ TopDown.Bridge.SignedCounts.flip V)).count true : ℤ) = S.length + 2 * V.count true := by
  have hS := List.count_le_length (a := true) (l := S)
  simp only [dark, flip_append, flip_flip, List.count_append, count_flip]
  push_cast [Nat.cast_sub hS]
  ring

/-- **The bright port's ones**: `2·(ones of S) + |V|`, whatever the second path holds. -/
theorem bright_port_ones (S V : List Bool) :
    ((bright (S ++ V) (S ++ TopDown.Bridge.SignedCounts.flip V)).count true : ℤ) = 2 * S.count true + V.length := by
  have hV := List.count_le_length (a := true) (l := V)
  simp only [bright, List.count_append, count_flip]
  push_cast [Nat.cast_sub hV]
  ring

/-! ## The odd copy -/

/-- A sign pattern of eight wires with an odd number of minus signs. -/
def oddB (w : List ℤ) : Bool :=
  decide (w.length = 8) && w.all (fun x => decide (x = 1 ∨ x = -1)) &&
    decide ((w.filter fun x => decide (x = -1)).length % 2 = 1)

/-- The 240 after one NOT on wire 1. -/
def WRo : List (List ℤ) := WR.map (notsL [0])

theorem odd_kinds :
    (WRo.filter pairB).length = 112 ∧ (WRo.filter oddB).length = 128 ∧
      (WRo.filter patB).length = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- **The rule read through one NOT keeps the odd copy**: NOT, rule (over eight), NOT. -/
theorem twisted_scatter_keeps_odd :
    WRo.all (fun w =>
      (applyL scatter8 (notsL [0] w)).all (fun x => decide (x % 8 = 0)) &&
        WRo.contains (notsL [0] ((applyL scatter8 (notsL [0] w)).map (· / 8)))) = true := by
  decide +kernel

/-- The plain rule carries every odd pattern off whole numbers. -/
theorem scatter_odd_off :
    (WRo.filter oddB).all (fun w => !(applyL scatter8 w).all (fun x => decide (x % 8 = 0)))
      = true := by
  decide +kernel

/-- The rule followed by one NOT carries E8 into the odd copy. -/
theorem scatter_then_not :
    WR.all (fun w => WRo.contains (notsL [0] ((applyL scatter8 w).map (· / 8)))) = true := by
  decide +kernel

/-! ## NOR against NAND, and NOTs between the rounds -/

/-- **The NAND's rule is minus the NOR's between NOTs on the four links of odd sign.** -/
theorem mirror_is_nots_scatter :
    ∀ s t : Link, mirror8 s t = -(par s * scatter8 s t * par t) := by
  rintro ⟨a, b, c⟩ ⟨d, e, f⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

theorem par_four_minus : (Finset.univ.filter fun s : Link => par s = -1).card = 4 := by decide

theorem nor_nand_between_rounds :
    (Finset.univ.filter fun s : Link => norSign s = -1).card = 7 ∧
      (Finset.univ.filter fun s : Link => nandSign s = -1).card = 1 ∧
        (Finset.univ.filter fun s : Link => norSign s ≠ nandSign s).card = 6 := by
  decide

/-! ## The tower's pairing (k, k + 4) -/

/-- All sets of NOTs on eight wires, as lists of eight marks. -/
def masks : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => (masks n).flatMap fun l => [false :: l, true :: l]

/-- A set of NOTs keeps the parity of each pair (k, k + 4): it holds both or neither. -/
def keepsPairs (m : List Bool) : Bool :=
  (List.range 4).all fun k => m.getD k false == m.getD (k + 4) false

theorem pairing_keepers :
    ((masks 8).filter keepsPairs).length = 16 ∧
      ((masks 8).filter keepsPairs).all (fun m => decide (m.count true % 2 = 0)) = true ∧
        ((masks 8).filter fun m => decide (m.count true % 2 = 0)).length = 128 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-! ## The storeys' sign patterns -/

/-- All 240 roots in node coefficients. -/
def allRoots : List (List ℤ) := P8 ++ P8.map fun l => l.map Neg.neg

/-- The roots of storey `n`: no coefficient beyond node `n`. -/
def inStorey (n : ℕ) (l : List ℤ) : Bool := (l.drop n).all (· == 0)

/-- The sign patterns among storey `n`'s roots, in wire coordinates. -/
def storeyPats (n : ℕ) : List (List ℤ) := ((allRoots.filter (inStorey n)).map wireL).filter patB

/-- Node 1's pattern in wire coordinates. -/
def a1w : List ℤ := wireL [1, 0, 0, 0, 0, 0, 0, 0]

/-- Agrees with plus or minus node 1's pattern on wires `n` to `8`. -/
def agreesTail (n : ℕ) (w : List ℤ) : Bool :=
  (w.drop (n - 1) == a1w.drop (n - 1)) || (w.drop (n - 1) == (a1w.map Neg.neg).drop (n - 1))

/-- **Storey n's sign patterns are node 1's pattern with NOTs in pairs on the first n − 1 wires.** -/
theorem storey_patterns :
    (List.range' 1 8).all (fun n =>
      (storeyPats n).all (agreesTail n) &&
        ((signs 8).filter fun w => patB w && agreesTail n w).all (fun w => (storeyPats n).contains w))
      = true := by
  decide +kernel

theorem storey_pattern_count :
    (List.range' 2 7).all (fun n => (storeyPats n).length == 2 ^ (n - 1)) = true := by
  decide +kernel

end Mixed.Bridge.NotsInPairs
