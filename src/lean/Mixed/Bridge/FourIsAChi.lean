import Mixed.Bridge.FourAlikeNet
import TopDown.Chi.ChiFromQuaternion

/-!
# Is a four of the roof a χ in the old sense? A one and a three; the quaternion of the four's own roots

**Records:** CRY-060
**Shows:**
- (1) The old reading IS the rounds. `rounds_are_t_and_x`: the two rounds of `FourLinks` on the four wire amounts `f` give the sum `Σ f_a` and the three sums `Σ f_a·(e_a)_n` with `e_a` the old net's steps (`FourAlikeNet.four`): the old static four numbers `(t; x)` of the four are the amounts weighted by the lines `(1;.
- (2) The quaternion in wire coordinates, reading (a). The wire amounts of the four read as a quaternion `x0 + x1 i + x2 j + x3 k` is the old `ChiFromQuaternion.ofFour` (`toH_is_ofFour`, by `rfl`, and `toH_mul`: the integer product is Mathlib's quaternion product).
- (3) The coordinates in which the four's own roots are closed. `hq r = x(r)·(1 - i)` with `x(r)` the wire coordinates. `roots_are_units`, `units_are_roots`, `first4_length`, `hq_nodup`: `hq` is a bijection from the 24 roots onto the 24 doubled Hurwitz units (`hurwitz2`: eight `±2` and sixteen `(±1,±1,±1,±1)`).
- (4) The walk's hops are the four's own mirrors. `hop_i`, `hop_j`, `hop_k`: left multiplication by `i`, `j`, `k` (the walk's axis units, `DiracWalk.move` multiplies by `Iq`, `Jq`, `Kq` from the left and by `Iq` from the right as the spin) acts on the 24 roots exactly as a product of FOUR mirrors in roots of the four.
- (5) The pair. `frame_gram` for the whole eight (`dA`, `hA`, `dB`, `hB`): at right angles, each of length 4. `ruleV_on_frame`, `ruleV_coords`: the place rule (minus the mirror in `rho`) swaps the two ones, `dA` and `dB`, and turns each three round (`hA n ↦ -hA n`, `hB n ↦ -hB n`), each inside its own four.
**Does not show:**
- Nothing from bits and ticks. The frame of the roof (`uP`) and its first four are `RoofIsThePlace`'s choice. The unit "one" of a quaternion product is a chosen root (below: the simple root of node 2; any root would do, by hand, since the Weyl group of the four moves any root to any other).
**Rests on:** none (mathematics only)
-/

namespace Mixed.Bridge.FourIsAChi

open Physics.E8.Storeys Matrix Physics.E8 Mixed.Bridge.RoofIsThePlace Mixed.Bridge.FourAlikeNet
  Quaternion

/-! ## (1) The old reading is the rounds -/

/-- **The two rounds of one tick on four wire amounts are the sum and the three steps-weighted
sums.** The wires give `(t; x)` in the order the rounds leave them (`p 0, p 2, p 1, p 3` of
`TenOnWires`): the sum, then the sums on steps' second, first and third entries. -/
theorem rounds_are_t_and_x (f : TopDown.Rule.FourLinks.Four ℤ) :
    TopDown.Rule.FourLinks.round2 (TopDown.Rule.FourLinks.round1 f) =
      (f.1 + f.2.1 + f.2.2.1 + f.2.2.2,
       f.1 * four 0 1 + f.2.1 * four 1 1 + f.2.2.1 * four 2 1 + f.2.2.2 * four 3 1,
       f.1 * four 0 0 + f.2.1 * four 1 0 + f.2.2.1 * four 2 0 + f.2.2.2 * four 3 0,
       f.1 * four 0 2 + f.2.1 * four 1 2 + f.2.2.1 * four 2 2 + f.2.2.2 * four 3 2) := by
  obtain ⟨a, b, c, d⟩ := f
  simp only [TopDown.Rule.FourLinks.round1, TopDown.Rule.FourLinks.round2, TopDown.Rule.FourLinks.meet, four, e1, e2,
    e3, e4, Prod.mk.injEq]
  simp
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-- The three directions of the first four at right angles to its sum: the wires added and
subtracted in the sign patterns of the old steps (`hA n` is half of such a sum, whole in node
coordinates). -/
def hA : Fin 3 → Fin 8 → ℤ :=
  ![![0, 0, -1, -2, -1, 0, 0, 0], ![0, 0, -1, 0, -1, 0, 0, 0], ![0, 0, -1, 0, 1, 0, 0, 0]]

/-- The same for the second four. -/
def hB : Fin 3 → Fin 8 → ℤ :=
  ![![-2, -2, -3, -4, -3, -2, -2, -2], ![-2, -2, -3, -4, -3, -2, -2, 0],
    ![2, 2, 3, 4, 3, 2, 0, 0]]

theorem hA_def : (2 : ℤ) • hA 0 = wiresA 0 + wiresA 1 - wiresA 2 - wiresA 3 ∧
    (2 : ℤ) • hA 1 = wiresA 0 - wiresA 1 + wiresA 2 - wiresA 3 ∧
    (2 : ℤ) • hA 2 = wiresA 0 - wiresA 1 - wiresA 2 + wiresA 3 := by decide +kernel

theorem hB_def : (2 : ℤ) • hB 0 = wiresB 0 + wiresB 1 - wiresB 2 - wiresB 3 ∧
    (2 : ℤ) • hB 1 = wiresB 0 - wiresB 1 + wiresB 2 - wiresB 3 ∧
    (2 : ℤ) • hB 2 = wiresB 0 - wiresB 1 - wiresB 2 + wiresB 3 := by decide +kernel

/-- The eight vectors: the two ones and the two threes. -/
def frame : Fin 8 → Fin 8 → ℤ := ![dA, hA 0, hA 1, hA 2, dB, hB 0, hB 1, hB 2]

/-- **The one and the three of each four, all eight at right angles, each of length 4.** -/
theorem frame_gram : ∀ i j : Fin 8, Physics.E8.FirstFiveStoreys.pair (frame i) (frame j) = if i = j then 4 else 0 := by
  decide +kernel

/-- **A wire is half of the one and half of the old steps on the three.** `2·wire = dA + Σ_n
(e_a)_n · hA n`. -/
theorem wire_is_one_and_steps : (∀ a : Fin 4, (2 : ℤ) • wiresA a =
      dA + four a 0 • hA 0 + four a 1 • hA 1 + four a 2 • hA 2) ∧
    (∀ a : Fin 4, (2 : ℤ) • wiresB a =
      dB + four a 0 • hB 0 + four a 1 • hB 1 + four a 2 • hB 2) := by decide +kernel

/-- **`FourAlikeNet`'s alike vectors are the old steps in the basis `hA n`** (and `hB n`). -/
theorem aA_is_steps : (∀ a : Fin 4, aA a = four a 0 • hA 0 + four a 1 • hA 1 + four a 2 • hA 2) ∧
    (∀ a : Fin 4, aB a = four a 0 • hB 0 + four a 1 • hB 1 + four a 2 • hB 2) := by
  decide +kernel

/-! ## (2) The quaternion in wire coordinates -/

/-- A whole quaternion as four numbers. -/
abbrev Q := Fin 4 → ℤ

/-- Hamilton's product on whole quaternions. -/
def qmul (a b : Q) : Q :=
  ![a 0 * b 0 - a 1 * b 1 - a 2 * b 2 - a 3 * b 3,
    a 0 * b 1 + a 1 * b 0 + a 2 * b 3 - a 3 * b 2,
    a 0 * b 2 - a 1 * b 3 + a 2 * b 0 + a 3 * b 1,
    a 0 * b 3 + a 1 * b 2 - a 2 * b 1 + a 3 * b 0]

def qnorm (a : Q) : ℤ := a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 + a 3 ^ 2

/-- Half of every entry (used only where every entry is even). -/
def qhalf (a : Q) : Q := fun j => a j / 2

noncomputable section

/-- A whole quaternion as one of the old crystal's. -/
def toH (a : Q) : ℍ[ℝ] := ⟨a 0, a 1, a 2, a 3⟩

/-- **The integer product is the old crystal's quaternion product.** -/
theorem toH_mul (a b : Q) : toH (qmul a b) = toH a * toH b := by
  ext <;> simp [toH, qmul] <;> ring

/-- **Four wire amounts read as a quaternion are the old `ofFour`.** -/
theorem toH_is_ofFour (x : Q) :
    toH x = TopDown.Chi.ChiFromQuaternion.ofFour ((x 0 : ℝ), (x 1 : ℝ), (x 2 : ℝ), (x 3 : ℝ)) := rfl

end

/-- The wire coordinates of a vector of the first four: half of its pairings with the four wires
(a whole number for a root). -/
def xq (v : Fin 8 → ℤ) : Q :=
  ![Matrix.vecMul v EightWires.B 0 / 2, Matrix.vecMul v EightWires.B 1 / 2,
    Matrix.vecMul v EightWires.B 2 / 2, Matrix.vecMul v EightWires.B 3 / 2]

/-- **The four wires are the units `1, i, j, k`** (pairing of wire `a` with wire `j`: 4 or 0). -/
theorem wires_orthonormal : ∀ a j : Fin 4,
    Matrix.vecMul (wiresA a) EightWires.B (Fin.castLE (by norm_num : 4 ≤ 8) j) =
      if a = j then 4 else 0 := by decide +kernel

/-- The eight wires `±1, ±i, ±j, ±k` in wire coordinates. -/
def lip : List Q :=
  [![1, 0, 0, 0], ![-1, 0, 0, 0], ![0, 1, 0, 0], ![0, -1, 0, 0], ![0, 0, 1, 0], ![0, 0, -1, 0],
    ![0, 0, 0, 1], ![0, 0, 0, -1]]

/-- **The eight `±` wires are closed under the product** (the quaternion group). -/
theorem q8_closed : ∀ a ∈ lip, ∀ b ∈ lip, qmul a b ∈ lip := by decide +kernel

/-- Every root of the first four has length 2 in wire coordinates. -/
theorem roots_norm_two : ∀ r ∈ Physics.E8.FirstFiveStoreys.first4L, qnorm (xq r) = 2 := by decide +kernel

/-- **In wire coordinates the roots are not closed under the product: the product of any two has
length 4.** -/
theorem a_roots_not_closed : ∀ r ∈ Physics.E8.FirstFiveStoreys.first4L, ∀ s ∈ Physics.E8.FirstFiveStoreys.first4L,
    qnorm (qmul (xq r) (xq s)) = 4 := by decide +kernel

/-! ## (3) Coordinates in which the four's own roots are closed -/

/-- The chosen change of coordinates: the wire quaternion times `1 - i` (twice a unit for a root). -/
def hq (v : Fin 8 → ℤ) : Q := qmul (xq v) ![1, -1, 0, 0]

/-- The 24 doubled Hurwitz units: eight `±2` on one place, sixteen `(±1,±1,±1,±1)`. -/
def hurwitz2 : List Q :=
  [![2, 0, 0, 0], ![-2, 0, 0, 0], ![0, 2, 0, 0], ![0, -2, 0, 0], ![0, 0, 2, 0], ![0, 0, -2, 0],
    ![0, 0, 0, 2], ![0, 0, 0, -2],
    ![1, 1, 1, 1], ![1, 1, 1, -1], ![1, 1, -1, 1], ![1, 1, -1, -1], ![1, -1, 1, 1],
    ![1, -1, 1, -1], ![1, -1, -1, 1], ![1, -1, -1, -1], ![-1, 1, 1, 1], ![-1, 1, 1, -1],
    ![-1, 1, -1, 1], ![-1, 1, -1, -1], ![-1, -1, 1, 1], ![-1, -1, 1, -1], ![-1, -1, -1, 1],
    ![-1, -1, -1, -1]]

theorem first4_length : Physics.E8.FirstFiveStoreys.first4L.length = 24 := by decide +kernel

theorem roots_are_units : ∀ r ∈ Physics.E8.FirstFiveStoreys.first4L, hq r ∈ hurwitz2 := by decide +kernel

theorem units_are_roots : ∀ h ∈ hurwitz2, ∃ r ∈ Physics.E8.FirstFiveStoreys.first4L, hq r = h := by decide +kernel

theorem hq_nodup : (Physics.E8.FirstFiveStoreys.first4L.map hq).Nodup := by decide +kernel

/-- **The doubled units are closed under the doubled product** (576 products, every entry even). -/
theorem hurwitz2_closed : ∀ a ∈ hurwitz2, ∀ b ∈ hurwitz2,
    qhalf (qmul a b) ∈ hurwitz2 ∧ (2 : ℤ) • qhalf (qmul a b) = qmul a b := by decide +kernel

/-- **The 24 roots of a four are closed under the product carried by `hq`.** -/
theorem roots_closed : ∀ r ∈ Physics.E8.FirstFiveStoreys.first4L, ∀ s ∈ Physics.E8.FirstFiveStoreys.first4L,
    ∃ t ∈ Physics.E8.FirstFiveStoreys.first4L, hq t = qhalf (qmul (hq r) (hq s)) := by
  intro r hr s hs
  exact units_are_roots _ (hurwitz2_closed _ (roots_are_units r hr) _ (roots_are_units s hs)).1

/-- The roots chosen as `1, i, j, k`: nodes 2 and 3's simple roots, minus node 5's, and the highest
root of the four. -/
def rOne : Fin 8 → ℤ := ![0, 1, 0, 0, 0, 0, 0, 0]
def rI : Fin 8 → ℤ := ![0, 0, 1, 0, 0, 0, 0, 0]
def rJ : Fin 8 → ℤ := ![0, 0, 0, 0, -1, 0, 0, 0]
def rK : Fin 8 → ℤ := ![0, 1, 1, 2, 1, 0, 0, 0]

theorem units_in_four : rOne ∈ Physics.E8.FirstFiveStoreys.first4L ∧ rI ∈ Physics.E8.FirstFiveStoreys.first4L ∧ rJ ∈ Physics.E8.FirstFiveStoreys.first4L ∧
    rK ∈ Physics.E8.FirstFiveStoreys.first4L := by decide +kernel

theorem units_values : hq rOne = ![2, 0, 0, 0] ∧ hq rI = ![0, 2, 0, 0] ∧ hq rJ = ![0, 0, 2, 0] ∧
    hq rK = ![0, 0, 0, 2] := by decide +kernel

/-- **The rules of the quaternion units, among the four's own roots.** -/
theorem ijk_rules :
    qhalf (qmul (hq rI) (hq rI)) = -hq rOne ∧ qhalf (qmul (hq rJ) (hq rJ)) = -hq rOne ∧
    qhalf (qmul (hq rK) (hq rK)) = -hq rOne ∧
    qhalf (qmul (hq rI) (hq rJ)) = hq rK ∧ qhalf (qmul (hq rJ) (hq rK)) = hq rI ∧
    qhalf (qmul (hq rK) (hq rI)) = hq rJ ∧
    qhalf (qmul (hq rJ) (hq rI)) = -hq rK ∧ qhalf (qmul (hq rK) (hq rJ)) = -hq rI ∧
    qhalf (qmul (hq rI) (hq rK)) = -hq rJ := by decide +kernel

/-- `rOne` is the neutral element of the product on the roots. -/
theorem one_neutral : ∀ r ∈ Physics.E8.FirstFiveStoreys.first4L,
    qhalf (qmul (hq rOne) (hq r)) = hq r ∧ qhalf (qmul (hq r) (hq rOne)) = hq r := by
  decide +kernel

/-- **The distinguished direction `dA` is `2·(1 + k)` here: the sum of the roots `rOne` and `rK`,
not the quaternion one.** -/
theorem dA_in_c : xq dA = ![1, 1, 1, 1] ∧ hq dA = ![2, 0, 0, 2] ∧ dA = rOne + rK ∧
    Physics.E8.FirstFiveStoreys.pair rOne rK = 0 := by decide +kernel

/-! ## (4) The walk's hops are products of four mirrors of the four's roots -/

/-- The mirror in a root. -/
def mir (r v : Fin 8 → ℤ) : Fin 8 → ℤ := v - Physics.E8.FirstFiveStoreys.pair v r • r

/-- **Left multiplication by `i` is four mirrors in roots of the four.** -/
theorem hop_i : ∀ r ∈ Physics.E8.FirstFiveStoreys.first4L,
    hq (mir ![0, 1, 0, 0, 0, 0, 0, 0] (mir ![0, 1, 0, 1, 0, 0, 0, 0]
      (mir ![0, 0, -1, -1, 0, 0, 0, 0] (mir ![0, 0, 0, 0, -1, 0, 0, 0] r)))) =
      qmul ![0, 1, 0, 0] (hq r) := by decide +kernel

/-- **Left multiplication by `j`.** -/
theorem hop_j : ∀ r ∈ Physics.E8.FirstFiveStoreys.first4L,
    hq (mir ![0, 1, 0, 0, 0, 0, 0, 0] (mir ![0, 0, -1, 0, 0, 0, 0, 0]
      (mir ![0, 0, -1, -1, 0, 0, 0, 0] (mir ![0, 1, 1, 1, 1, 0, 0, 0] r)))) =
      qmul ![0, 0, 1, 0] (hq r) := by decide +kernel

/-- **Left multiplication by `k`.** -/
theorem hop_k : ∀ r ∈ Physics.E8.FirstFiveStoreys.first4L,
    hq (mir ![0, 1, 0, 0, 0, 0, 0, 0] (mir ![0, 0, -1, 0, 0, 0, 0, 0]
      (mir ![0, 0, -1, -1, -1, 0, 0, 0] (mir ![0, 0, 0, -1, 0, 0, 0, 0] r)))) =
      qmul ![0, 0, 0, 1] (hq r) := by decide +kernel

/-- The eight mirror roots used above are roots of the four. -/
theorem hop_roots_in_four :
    (![0, 1, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) ∈ Physics.E8.FirstFiveStoreys.first4L ∧
    (![0, 1, 0, 1, 0, 0, 0, 0] : Fin 8 → ℤ) ∈ Physics.E8.FirstFiveStoreys.first4L ∧
    (![0, 0, -1, -1, 0, 0, 0, 0] : Fin 8 → ℤ) ∈ Physics.E8.FirstFiveStoreys.first4L ∧
    (![0, 0, 0, 0, -1, 0, 0, 0] : Fin 8 → ℤ) ∈ Physics.E8.FirstFiveStoreys.first4L ∧
    (![0, 0, -1, 0, 0, 0, 0, 0] : Fin 8 → ℤ) ∈ Physics.E8.FirstFiveStoreys.first4L ∧
    (![0, 1, 1, 1, 1, 0, 0, 0] : Fin 8 → ℤ) ∈ Physics.E8.FirstFiveStoreys.first4L ∧
    (![0, 0, -1, -1, -1, 0, 0, 0] : Fin 8 → ℤ) ∈ Physics.E8.FirstFiveStoreys.first4L ∧
    (![0, 0, 0, -1, 0, 0, 0, 0] : Fin 8 → ℤ) ∈ Physics.E8.FirstFiveStoreys.first4L := by decide +kernel

/-! ## (5) The pair: what the place rule does to the two fours -/

theorem ruleV_add (a b : Fin 8 → ℤ) : ruleV (a + b) = ruleV a + ruleV b := by
  simp only [ruleV, Physics.E8.FirstFiveStoreys.pair_add_left, add_smul]
  abel

theorem ruleV_smul (k : ℤ) (a : Fin 8 → ℤ) : ruleV (k • a) = k • ruleV a := by
  simp only [ruleV, Physics.E8.FirstFiveStoreys.pair_smul_left, mul_smul, smul_sub]

/-- **The place rule on the frame: it swaps the two ones and turns each three round.** -/
theorem ruleV_on_frame : ruleV dA = dB ∧ ruleV dB = dA ∧ (∀ n : Fin 3, ruleV (hA n) = -hA n) ∧
    (∀ n : Fin 3, ruleV (hB n) = -hB n) := by
  refine ⟨rule_swaps_d.1, rule_swaps_d.2, ?_, ?_⟩ <;> decide +kernel

/-- **The place rule in the coordinates of the frame**: coefficients `(t_A, x_A, t_B, x_B)` go to
`(t_B, -x_A, t_A, -x_B)`. -/
theorem ruleV_coords (tA tB : ℤ) (x y : Fin 3 → ℤ) :
    ruleV (tA • dA + x 0 • hA 0 + x 1 • hA 1 + x 2 • hA 2 + tB • dB + y 0 • hB 0 + y 1 • hB 1 +
        y 2 • hB 2) =
      tB • dA + (-x 0) • hA 0 + (-x 1) • hA 1 + (-x 2) • hA 2 + tA • dB + (-y 0) • hB 0 +
        (-y 1) • hB 1 + (-y 2) • hB 2 := by
  obtain ⟨h1, h2, h3, h4⟩ := ruleV_on_frame
  simp only [ruleV_add, ruleV_smul, h1, h2, h3, h4, smul_neg, neg_smul]
  abel

/-- A pair as `(t_A, x_A, t_B, x_B)`. -/
abbrev PairState := ℤ × V3 × ℤ × V3

/-- The place rule in these coordinates (read off `ruleV_coords`). -/
def Rswap (s : PairState) : PairState := (s.2.2.1, -s.2.1, s.1, -s.2.2.2)

/-- The old swapping step with both spin turns trivial (`SwapStep.swapV` with `c₁ = c₂ = 1`):
the two χ change places whole. -/
def Sswap (s : PairState) : PairState := (s.2.2.1, s.2.2.2, s.1, s.2.1)

/-- **The two agree exactly on pairs whose threes are opposite.** -/
theorem R_eq_S_on_opposite (tA tB : ℤ) (xA xB : V3) (h : xB = -xA) :
    Rswap (tA, xA, tB, xB) = Sswap (tA, xA, tB, xB) := by
  subst h
  simp [Rswap, Sswap]

/-- **And not otherwise**: two equal threes. -/
theorem R_ne_S : ∃ s : PairState, Rswap s ≠ Sswap s := by
  refine ⟨(0, e1, 0, e1), ?_⟩
  intro h
  have := congrArg (fun p : PairState => p.2.1 0) h
  simp [Rswap, Sswap, e1] at this

#print axioms rounds_are_t_and_x
#print axioms frame_gram
#print axioms wire_is_one_and_steps
#print axioms roots_closed
#print axioms hop_i
#print axioms ruleV_coords
#print axioms R_ne_S

end Mixed.Bridge.FourIsAChi
