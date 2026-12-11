import Mixed.Bridge.RoofIsThePlace
import TopDown.Statics.Green.GreenFunction

/-!
# Four alike: the old map's eight steps are four directions alike with their opposites; E8's roots cannot be that; the roof's two fours each hold one such four

**Records:** CRY-052
**Shows:**
- (1) The old net. `four_sum`: `e1 = (1,1,1)`, `e2 = (1,-1,-1)`, `e3 = (-1,1,-1)`, `e4 = (-1,-1,1)` add to nought. `four_gram`: each has length 3 and any two pair to -1 (so the angle between any two is the same: cosine -1/3).
- (2) `alike_forces`: for ANY four vectors of one length `n` with every two pairing to one value `p` and sum nought, `n + 3p = 0`. `no_four_alike_roots`: no four roots of E8 are alike and add to nought (it would need `p = -2/3`; the pairing of two roots is a whole number). So the old eight links are not roots of E8.
- (3) The roof. `wires_four_sum_ne_zero`: the four wires of the first four (and of the second) do not add to nought (they are at right angles). Their sum, in node coordinates, is twice `dA = (0,2,1,2,1,0,0,0)` for the first four and twice `dB = (2,4,5,8,7,6,4,2)` for the second (`dA_def`, `dB_def`).
- (4) The place rule (`ruleV v = pair v rho · rho - v`, that is MINUS the mirror in `rho`, `ruleV_eq_neg_mirror`; by `RoofIsThePlace.place_rule_is_minus_mirror` and `EightWires.scatter_formula` it is the map's scattering rule on the eight wires, two times the sum less eight times the own amount, over eight).
**Does not show:**
- Nothing new from bits and ticks. The labelling of the eight links by three signs (`false` is plus, as in `TickAsRounds.Link`) and the step of a link (`stepOf`) are the plain meaning of the old text.
**Rests on:** none (mathematics only)
-/

namespace Mixed.Bridge.FourAlikeNet

open Physics.E8.Storeys Matrix Mixed.Bridge.RoofIsThePlace Mixed.Bridge.EightWires Physics.E8
  TopDown.Rule.TickAsRounds

/-! ## (1) The old net: four alike and their opposites -/

abbrev V3 := Fin 3 → ℤ

def e1 : V3 := ![1, 1, 1]
def e2 : V3 := ![1, -1, -1]
def e3 : V3 := ![-1, 1, -1]
def e4 : V3 := ![-1, -1, 1]

/-- The four directions alike. -/
def four : Fin 4 → V3 := ![e1, e2, e3, e4]

/-- The three-sign label of a link read as a sign: `false` is plus one, `true` is minus one. -/
def signOf (b : Bool) : ℤ := if b then -1 else 1

/-- The step of a link of the eight (`Link = Bool × Bool × Bool`): three signs. -/
def stepOf (l : Link) : V3 := ![signOf l.1, signOf l.2.1, signOf l.2.2]

theorem four_sum : e1 + e2 + e3 + e4 = 0 := by decide +kernel

/-- Length 3 each, and any two pair to -1. -/
theorem four_gram : ∀ i j : Fin 4, four i ⬝ᵥ four j = if i = j then 3 else -1 := by
  decide +kernel

theorem stepOf_injective : ∀ l m : Link, stepOf l = stepOf m → l = m := by decide +kernel

/-- **The old crystal's eight steps are the steps of the eight links.** -/
theorem mem_steps_iff (v : V3) : v ∈ TopDown.Statics.Green.GreenFunction.steps ↔ ∃ l : Link, stepOf l = v := by
  simp only [TopDown.Statics.Green.GreenFunction.steps, Fintype.mem_piFinset, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro h
    have hv : v = ![v 0, v 1, v 2] := by ext i; fin_cases i <;> rfl
    obtain h0 | h0 := h 0 <;> obtain h1 | h1 := h 1 <;> obtain h2 | h2 := h 2 <;>
      (rw [hv, h0, h1, h2]; decide +kernel)
  · have key : ∀ l : Link, ∀ i : Fin 3, stepOf l i = 1 ∨ stepOf l i = -1 := by decide +kernel
    rintro ⟨l, rfl⟩ i
    exact key l i

/-- **The eight links are four alike (the links with an even number of minus signs, `par = 1`) and
their opposites (`par = -1`).** -/
theorem links_are_four_and_opposites : ∀ l : Link,
    (par l = 1 ∧ ∃ i, stepOf l = four i) ∨ (par l = -1 ∧ ∃ i, stepOf l = -four i) := by
  decide +kernel

/-! ## (2) No four roots of E8 are alike with sum nought -/

theorem pair_zero_right (v : Fin 8 → ℤ) : Physics.E8.FirstFiveStoreys.pair v 0 = 0 := by simp [Physics.E8.FirstFiveStoreys.pair]

/-- Four vectors of one length `n`, any two pairing to `p`, adding to nought: `n + 3 p = 0`. -/
theorem alike_forces (u : Fin 4 → Fin 8 → ℤ) (n p : ℤ) (hn : ∀ i, Physics.E8.FirstFiveStoreys.pair (u i) (u i) = n)
    (hp : ∀ i j, i ≠ j → Physics.E8.FirstFiveStoreys.pair (u i) (u j) = p) (hs : u 0 + u 1 + u 2 + u 3 = 0) :
    n + 3 * p = 0 := by
  have h0 : Physics.E8.FirstFiveStoreys.pair (u 0) (u 0 + u 1 + u 2 + u 3) = 0 := by rw [hs, pair_zero_right]
  simp only [Physics.E8.FirstFiveStoreys.pair_add_right] at h0
  have a := hn 0
  have b := hp 0 1 (by decide)
  have c := hp 0 2 (by decide)
  have d := hp 0 3 (by decide)
  omega

/-- **No four roots of E8, alike (every two pair to one value) with sum nought.** Roots have length
2, so the value would be `-2/3`. -/
theorem no_four_alike_roots (r : Fin 4 → Fin 8 → ℤ) (p : ℤ) (hr : ∀ i, IsRoot E8 (r i))
    (hp : ∀ i j, i ≠ j → Physics.E8.FirstFiveStoreys.pair (r i) (r j) = p) (hs : r 0 + r 1 + r 2 + r 3 = 0) : False := by
  have := alike_forces r 2 p (fun i => Physics.E8.FirstFiveStoreys.pair_self_root (hr i)) hp hs
  omega

/-! ## (3) The roof's two fours -/

/-- The first four's wires (doubled node coordinates, as `uP`). -/
def wiresA : Fin 4 → Fin 8 → ℤ := ![uP 0, uP 1, uP 2, uP 3]

/-- The second four's wires. -/
def wiresB : Fin 4 → Fin 8 → ℤ := ![uP 4, uP 5, uP 6, uP 7]

/-- The direction of the first four: its four wires added, halved (node coordinates). -/
def dA : Fin 8 → ℤ := ![0, 2, 1, 2, 1, 0, 0, 0]

/-- The direction of the second four. -/
def dB : Fin 8 → ℤ := ![2, 4, 5, 8, 7, 6, 4, 2]

theorem dA_def : (2 : ℤ) • dA = wiresA 0 + wiresA 1 + wiresA 2 + wiresA 3 := by decide +kernel
theorem dB_def : (2 : ℤ) • dB = wiresB 0 + wiresB 1 + wiresB 2 + wiresB 3 := by decide +kernel

/-- **The four wires of a four do not add to nought** (they are at right angles). -/
theorem wires_four_sum_ne_zero :
    wiresA 0 + wiresA 1 + wiresA 2 + wiresA 3 ≠ 0 ∧
    wiresB 0 + wiresB 1 + wiresB 2 + wiresB 3 ≠ 0 := by decide +kernel

theorem dA_norm : Physics.E8.FirstFiveStoreys.pair dA dA = 4 := by decide +kernel
theorem dB_norm : Physics.E8.FirstFiveStoreys.pair dB dB = 4 := by decide +kernel

/-- A vector of length 4 is not a root (length 2) and not twice a root (length 8). -/
theorem norm_four_neither (d : Fin 8 → ℤ) (h : Physics.E8.FirstFiveStoreys.pair d d = 4) :
    ¬ IsRoot E8 d ∧ ¬ ∃ r, IsRoot E8 r ∧ d = (2 : ℤ) • r := by
  constructor
  · intro hd
    have := Physics.E8.FirstFiveStoreys.pair_self_root hd
    omega
  · rintro ⟨r, hr, hd⟩
    have h2 := Physics.E8.FirstFiveStoreys.pair_self_root hr
    have h3 : Physics.E8.FirstFiveStoreys.pair d d = 4 * Physics.E8.FirstFiveStoreys.pair r r := by
      rw [hd, Physics.E8.FirstFiveStoreys.pair_smul_left, Physics.E8.FirstFiveStoreys.pair_smul_right]; ring
    omega

theorem dA_neither : ¬ IsRoot E8 dA ∧ ¬ ∃ r, IsRoot E8 r ∧ dA = (2 : ℤ) • r :=
  norm_four_neither dA dA_norm

theorem dB_neither : ¬ IsRoot E8 dB ∧ ¬ ∃ r, IsRoot E8 r ∧ dB = (2 : ℤ) • r :=
  norm_four_neither dB dB_norm

/-- Each direction is the sum of two roots at right angles (the first: the simple root of node 2 and
the highest root of the D4; the second: the highest root of E8 and the highest root of the D6 of
nodes 2 to 7). -/
theorem dA_two_roots : ∃ r s : Fin 8 → ℤ, IsRoot E8 r ∧ IsRoot E8 s ∧ Physics.E8.FirstFiveStoreys.pair r s = 0 ∧
    dA = r + s := by
  refine ⟨![0, 1, 0, 0, 0, 0, 0, 0], ![0, 1, 1, 2, 1, 0, 0, 0],
    cert8.mem_rootList.2 (by decide +kernel), cert8.mem_rootList.2 (by decide +kernel), ?_, ?_⟩
  · decide +kernel
  · decide +kernel

theorem dB_two_roots : ∃ r s : Fin 8 → ℤ, IsRoot E8 r ∧ IsRoot E8 s ∧ Physics.E8.FirstFiveStoreys.pair r s = 0 ∧
    dB = r + s := by
  refine ⟨![0, 1, 1, 2, 2, 2, 1, 0], ![2, 3, 4, 6, 5, 4, 3, 2],
    cert8.mem_rootList.2 (by decide +kernel), cert8.mem_rootList.2 (by decide +kernel), ?_, ?_⟩
  · decide +kernel
  · decide +kernel

/-- The pairings of `dA` with the eight simple roots (nodes 1 to 8). -/
theorem dA_nodes : ∀ j : Fin 8, Physics.E8.FirstFiveStoreys.pair dA (Pi.single j 1) = ![-1, 2, 0, 0, 0, -1, 0, 0] j := by
  decide +kernel

/-- The pairings of `dB` with the eight simple roots. -/
theorem dB_nodes : ∀ j : Fin 8, Physics.E8.FirstFiveStoreys.pair dB (Pi.single j 1) = ![-1, 0, 0, 0, 0, 1, 0, 0] j := by
  decide +kernel

/-- The root of the place is half the two directions added. -/
theorem two_rho : (2 : ℤ) • rho = dA + dB := by decide +kernel

/-- The first four's alike vectors: twice the wire less the four's direction. -/
def aA : Fin 4 → Fin 8 → ℤ := fun i => (2 : ℤ) • wiresA i - dA

/-- The second four's alike vectors. -/
def aB : Fin 4 → Fin 8 → ℤ := fun i => (2 : ℤ) • wiresB i - dB

theorem aA_sum : aA 0 + aA 1 + aA 2 + aA 3 = 0 := by decide +kernel
theorem aB_sum : aB 0 + aB 1 + aB 2 + aB 3 = 0 := by decide +kernel

/-- **Four alike**: length 12 each, any two pair to -4. -/
theorem aA_gram : ∀ i j : Fin 4, Physics.E8.FirstFiveStoreys.pair (aA i) (aA j) = if i = j then 12 else -4 := by
  decide +kernel

theorem aB_gram : ∀ i j : Fin 4, Physics.E8.FirstFiveStoreys.pair (aB i) (aB j) = if i = j then 12 else -4 := by
  decide +kernel

/-- **The old net's table of pairings times 4.** -/
theorem aA_gram_old : ∀ i j : Fin 4, Physics.E8.FirstFiveStoreys.pair (aA i) (aA j) = 4 * (four i ⬝ᵥ four j) := by
  intro i j
  rw [aA_gram, four_gram]
  split_ifs <;> norm_num

theorem aB_gram_old : ∀ i j : Fin 4, Physics.E8.FirstFiveStoreys.pair (aB i) (aB j) = 4 * (four i ⬝ᵥ four j) := by
  intro i j
  rw [aB_gram, four_gram]
  split_ifs <;> norm_num

/-- At right angles to the four's own direction. -/
theorem aA_perp : ∀ i, Physics.E8.FirstFiveStoreys.pair (aA i) dA = 0 := by decide +kernel
theorem aB_perp : ∀ i, Physics.E8.FirstFiveStoreys.pair (aB i) dB = 0 := by decide +kernel

/-- Three of the four are independent: the table of the first three has determinant 1024. -/
theorem aA_gram_det :
    (Matrix.of fun i j : Fin 3 => Physics.E8.FirstFiveStoreys.pair (aA i.castSucc) (aA j.castSucc)).det = 1024 := by
  decide +kernel

theorem aB_gram_det :
    (Matrix.of fun i j : Fin 3 => Physics.E8.FirstFiveStoreys.pair (aB i.castSucc) (aB j.castSucc)).det = 1024 := by
  decide +kernel

/-- Not roots: length 12. -/
theorem aA_not_root : ∀ i, ¬ IsRoot E8 (aA i) := by
  intro i h
  have h1 := Physics.E8.FirstFiveStoreys.pair_self_root h
  have h2 := aA_gram i i
  simp at h2
  omega

theorem aB_not_root : ∀ i, ¬ IsRoot E8 (aB i) := by
  intro i h
  have h1 := Physics.E8.FirstFiveStoreys.pair_self_root h
  have h2 := aB_gram i i
  simp at h2
  omega

/-! ## (4) The place rule on the two threes -/

/-- The place rule as a map of vectors: minus the mirror in `rho`. -/
def ruleV (v : Fin 8 → ℤ) : Fin 8 → ℤ := Physics.E8.FirstFiveStoreys.pair v rho • rho - v

theorem ruleV_eq_neg_mirror (v : Fin 8 → ℤ) : ruleV v = -mirror v := by
  unfold ruleV mirror
  exact (neg_sub _ _).symm

/-- **Each of the four alike vectors goes to its opposite** (so each of the eight to the one
across). -/
theorem rule_on_aA : ∀ i, ruleV (aA i) = -aA i := by decide +kernel
theorem rule_on_aB : ∀ i, ruleV (aB i) = -aB i := by decide +kernel

/-- **The two directions are swapped.** -/
theorem rule_swaps_d : ruleV dA = dB ∧ ruleV dB = dA := by decide +kernel

/-- A wire is half the sum of the four's direction and an alike vector: `2 wire = dA + aA i`. The rule
turns the alike part round and hands the direction to the other four. -/
theorem rule_on_wire : ∀ i, ruleV (dA + aA i) = dB - aA i := by decide +kernel
theorem rule_on_wire_B : ∀ i, ruleV (dB + aB i) = dA - aB i := by decide +kernel

theorem rule_on_wire_plain : (∀ i, ruleV (wiresA i) = rho - wiresA i) ∧
    (∀ i, ruleV (wiresB i) = rho - wiresB i) := by decide +kernel

#print axioms no_four_alike_roots
#print axioms mem_steps_iff
#print axioms rule_on_aA
#print axioms aA_gram_det

end Mixed.Bridge.FourAlikeNet
