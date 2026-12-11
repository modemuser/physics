import Physics.E8.FirstFiveStoreys

/-!
# A pair of fours as a pair of quaternions

**Records:** CRY-202
**Shows:**
- Shown (every item a Lean theorem; finite checks are `decide +kernel`, no `sorry`, no new axiom, no `native_decide`; sizes in brackets).**
- (0) `rows_gram`, `two_fours_index`: the 8 simple roots of the two fours (nodes 2 to 5; four roots of the second four with the same D4 Cartan matrix, at right angles to the first) have determinant 4 or -4 (a unimodular certificate, `Space.det_cert`): they span the eight wires over the rationals, and the sum of the two.
- (1) The quaternion structures on one four. `products_listed`: 48 different products on the first four (the table on the simple roots, `fpOf`, determines the bilinear product on the lattice and so on the roots), each listed with a word of at most 6 simple mirrors of the four that carries the structure `s0` to a.
- (2) The coordinates `xA` (first four, structure `s0`), `yP` and `yC` (second four, structures `sP`, `sC`; they differ in the images of two simple roots, the centre and the last arm): `rows_in_structs` (the images of the simple roots are the structures), `norm identity` (for ALL vectors `2 pair v w = X.X' + Y.Y'`, a.
- (3) The 192 in the plain coordinates `yP`. `plain_block_rule`: a root of the 192 has `X` and `Y` in `d24` with the SAME one of three splittings of the four axes `1, i, j, k` into two pairs (`mt`: `{1 i | j k}`, `{1 j | i k}`, `{1 k | i j}`), and every such pair occurs once (`plain_exact`, `rest_pairs_nodup`); the.
**Does not show:**
- E8 and the order of its nodes (as `E8Storeys`); "the first four" = the roots made by nodes 2 to 5, "the second four" = its blind set (`Space.first4L`, `Space.blindL`). Hamilton's product on integer quaternions (`qmul`) and the Cayley-Dickson doubling of it (`cdraw`), both textbook forms. Nothing from bits and ticks.
**Rests on:** none (mathematics only)
-/

namespace Physics.Counts.PairOfFours

open Physics.E8.Storeys Matrix Physics.E8.FirstFiveStoreys

/-! ## Vectors as lists of eight numbers

The kernel is slow on function-valued vectors, so the roots are handled as lists of their eight
node coefficients (`vl`); `roots_agree`, `fourA_agree`, `fourB_agree`, `pair_agree` and
`mirror_agree` tie them to `Space`'s roots, fours, form and mirror. -/

/-- A vector of node coefficients, as the list of its eight numbers. -/
abbrev Vec := List ℤ

/-- The `i`-th coefficient (nought when out of range). -/
def g (v : Vec) (i : ℕ) : ℤ := v.getD i 0

/-- A function-valued vector as the list of its eight numbers. -/
def vl (v : Fin 8 → ℤ) : Vec := [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7]

/-- The diagram's form written out in full (E8's Cartan matrix: 2 on the diagonal, -1 on the seven
edges `1-3, 3-4, 4-2, 4-5, 5-6, 6-7, 7-8`), on lists. -/
def pairL (v w : Vec) : ℤ :=
  2 * (g v 0 * g w 0 + g v 1 * g w 1 + g v 2 * g w 2 + g v 3 * g w 3 + g v 4 * g w 4 +
    g v 5 * g w 5 + g v 6 * g w 6 + g v 7 * g w 7) -
  (g v 0 * g w 2 + g v 2 * g w 0 + g v 2 * g w 3 + g v 3 * g w 2 + g v 3 * g w 1 + g v 1 * g w 3 +
    g v 3 * g w 4 + g v 4 * g w 3 + g v 4 * g w 5 + g v 5 * g w 4 + g v 5 * g w 6 +
    g v 6 * g w 5 + g v 6 * g w 7 + g v 7 * g w 6)

/-- The mirror in `r`, on lists: `v - (v, r) r`. -/
def mirL (r v : Vec) : Vec :=
  [g v 0 - pairL v r * g r 0, g v 1 - pairL v r * g r 1, g v 2 - pairL v r * g r 2,
   g v 3 - pairL v r * g r 3, g v 4 - pairL v r * g r 4, g v 5 - pairL v r * g r 5,
   g v 6 - pairL v r * g r 6, g v 7 - pairL v r * g r 7]

theorem E8_eq : E8 = !![2, 0, -1, 0, 0, 0, 0, 0; 0, 2, 0, -1, 0, 0, 0, 0; -1, 0, 2, -1, 0, 0, 0, 0;
    0, -1, -1, 2, -1, 0, 0, 0; 0, 0, 0, -1, 2, -1, 0, 0; 0, 0, 0, 0, -1, 2, -1, 0;
    0, 0, 0, 0, 0, -1, 2, -1; 0, 0, 0, 0, 0, 0, -1, 2] := by decide +kernel

/-- **`Space.pair` is `pairL` on the lists of coefficients.** -/
theorem pair_agree (v w : Fin 8 → ℤ) : pair v w = pairL (vl v) (vl w) := by
  unfold pair
  rw [E8_eq]
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_eight, pairL, vl, g]
  ring

/-- **`mirL` is the mirror of `Space`'s form.** -/
theorem mirror_agree (r v : Fin 8 → ℤ) : vl (v - pair v r • r) = mirL (vl r) (vl v) := by
  rw [pair_agree]
  simp [vl, mirL, g]

/-- The 240 roots as lists of eight numbers, in the order of `rootList P8`. -/
def roots : List Vec := P8 ++ P8.map (List.map fun x => -x)

/-- The first four (nodes 2 to 5), as lists. -/
def fourA : List Vec := [[0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 1, 0, 0, 0], [0, 0, 1, 1, 0, 0, 0, 0], [0, 1, 0, 1, 0, 0, 0, 0], [0, 0, 1, 1, 1, 0, 0, 0], [0, 1, 0, 1, 1, 0, 0, 0], [0, 1, 1, 1, 0, 0, 0, 0], [0, 1, 1, 1, 1, 0, 0, 0], [0, 1, 1, 2, 1, 0, 0, 0], [0, 0, 0, 0, -1, 0, 0, 0], [0, 0, 0, -1, 0, 0, 0, 0], [0, 0, -1, 0, 0, 0, 0, 0], [0, -1, 0, 0, 0, 0, 0, 0], [0, 0, 0, -1, -1, 0, 0, 0], [0, 0, -1, -1, 0, 0, 0, 0], [0, -1, 0, -1, 0, 0, 0, 0], [0, 0, -1, -1, -1, 0, 0, 0], [0, -1, 0, -1, -1, 0, 0, 0], [0, -1, -1, -1, 0, 0, 0, 0], [0, -1, -1, -1, -1, 0, 0, 0], [0, -1, -1, -2, -1, 0, 0, 0]]

/-- The second four (the roots at right angles to the first), as lists. -/
def fourB : List Vec := [[0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 1, 1], [0, 1, 1, 2, 2, 2, 1, 0], [0, 1, 1, 2, 2, 2, 1, 1], [0, 1, 1, 2, 2, 2, 2, 1], [2, 2, 3, 4, 3, 2, 1, 0], [2, 2, 3, 4, 3, 2, 1, 1], [2, 2, 3, 4, 3, 2, 2, 1], [2, 3, 4, 6, 5, 4, 2, 1], [2, 3, 4, 6, 5, 4, 3, 1], [2, 3, 4, 6, 5, 4, 3, 2], [0, 0, 0, 0, 0, 0, 0, -1], [0, 0, 0, 0, 0, 0, -1, 0], [0, 0, 0, 0, 0, 0, -1, -1], [0, -1, -1, -2, -2, -2, -1, 0], [0, -1, -1, -2, -2, -2, -1, -1], [0, -1, -1, -2, -2, -2, -2, -1], [-2, -2, -3, -4, -3, -2, -1, 0], [-2, -2, -3, -4, -3, -2, -1, -1], [-2, -2, -3, -4, -3, -2, -2, -1], [-2, -3, -4, -6, -5, -4, -2, -1], [-2, -3, -4, -6, -5, -4, -3, -1], [-2, -3, -4, -6, -5, -4, -3, -2]]

/-- The eight simple roots (the nodes), as lists. -/
def simple8 : List Vec :=
  [[1, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0],
   [0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0],
   [0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 1]]

/-- **The lists are `Space`'s roots and fours.** -/
theorem roots_agree : (rootList (k := 8) P8).map vl = roots := by decide +kernel
theorem fourA_agree : first4L.map vl = fourA := by decide +kernel
theorem fourB_agree : blindL.map vl = fourB := by decide +kernel

/-! ## Integer quaternions -/

/-- A whole quaternion `t + x i + y j + z k`. -/
structure Q where
  t : ℤ
  x : ℤ
  y : ℤ
  z : ℤ
  deriving DecidableEq

def qz : Q := ⟨0, 0, 0, 0⟩
def qadd (a b : Q) : Q := ⟨a.t + b.t, a.x + b.x, a.y + b.y, a.z + b.z⟩
def qsub (a b : Q) : Q := ⟨a.t - b.t, a.x - b.x, a.y - b.y, a.z - b.z⟩
def qneg (a : Q) : Q := ⟨-a.t, -a.x, -a.y, -a.z⟩
def qsmul (k : ℤ) (a : Q) : Q := ⟨k * a.t, k * a.x, k * a.y, k * a.z⟩
def qconj (a : Q) : Q := ⟨a.t, -a.x, -a.y, -a.z⟩
def qdot (a b : Q) : ℤ := a.t * b.t + a.x * b.x + a.y * b.y + a.z * b.z
def qhalf (a : Q) : Q := ⟨a.t / 2, a.x / 2, a.y / 2, a.z / 2⟩
def qeven (a : Q) : Bool := a.t % 2 == 0 && a.x % 2 == 0 && a.y % 2 == 0 && a.z % 2 == 0

/-- Hamilton's product (the same as `Bridge/FourIsAChi.qmul`, restated). -/
def qmul (a b : Q) : Q :=
  ⟨a.t * b.t - a.x * b.x - a.y * b.y - a.z * b.z,
   a.t * b.x + a.x * b.t + a.y * b.z - a.z * b.y,
   a.t * b.y - a.x * b.z + a.y * b.t + a.z * b.x,
   a.t * b.z + a.x * b.y - a.y * b.x + a.z * b.t⟩

/-- The 24 doubled units of the Hurwitz order: eight `±2` on one place, sixteen `(±1,±1,±1,±1)`. -/
def hur2 : List Q := [⟨2, 0, 0, 0⟩, ⟨-2, 0, 0, 0⟩, ⟨0, 2, 0, 0⟩, ⟨0, -2, 0, 0⟩, ⟨0, 0, 2, 0⟩, ⟨0, 0, -2, 0⟩, ⟨0, 0, 0, 2⟩, ⟨0, 0, 0, -2⟩, ⟨1, 1, 1, 1⟩, ⟨1, 1, 1, -1⟩, ⟨1, 1, -1, 1⟩, ⟨1, 1, -1, -1⟩, ⟨1, -1, 1, 1⟩, ⟨1, -1, 1, -1⟩, ⟨1, -1, -1, 1⟩, ⟨1, -1, -1, -1⟩, ⟨-1, 1, 1, 1⟩, ⟨-1, 1, 1, -1⟩, ⟨-1, 1, -1, 1⟩, ⟨-1, 1, -1, -1⟩, ⟨-1, -1, 1, 1⟩, ⟨-1, -1, 1, -1⟩, ⟨-1, -1, -1, 1⟩, ⟨-1, -1, -1, -1⟩]

/-- The 24 vectors with two entries `±1` (and two nought): doubled `p` of a root in the 192. -/
def d24 : List Q := [⟨1, 1, 0, 0⟩, ⟨1, -1, 0, 0⟩, ⟨-1, 1, 0, 0⟩, ⟨-1, -1, 0, 0⟩, ⟨1, 0, 1, 0⟩, ⟨1, 0, -1, 0⟩, ⟨-1, 0, 1, 0⟩, ⟨-1, 0, -1, 0⟩, ⟨1, 0, 0, 1⟩, ⟨1, 0, 0, -1⟩, ⟨-1, 0, 0, 1⟩, ⟨-1, 0, 0, -1⟩, ⟨0, 1, 1, 0⟩, ⟨0, 1, -1, 0⟩, ⟨0, -1, 1, 0⟩, ⟨0, -1, -1, 0⟩, ⟨0, 1, 0, 1⟩, ⟨0, 1, 0, -1⟩, ⟨0, -1, 0, 1⟩, ⟨0, -1, 0, -1⟩, ⟨0, 0, 1, 1⟩, ⟨0, 0, 1, -1⟩, ⟨0, 0, -1, 1⟩, ⟨0, 0, -1, -1⟩]

/-- The eight units `±1, ±i, ±j, ±k` (whole, not doubled). -/
def lip : List Q := [⟨1, 0, 0, 0⟩, ⟨-1, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨0, -1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, -1, 0⟩, ⟨0, 0, 0, 1⟩, ⟨0, 0, 0, -1⟩]

/-- The three splittings of the four axes `1, i, j, k` into two pairs, read off a vector of `d24`
by which two places it uses: `{1 i | j k}` is 0, `{1 j | i k}` is 1, `{1 k | i j}` is 2. -/
def mt (q : Q) : ℕ :=
  if (q.t ≠ 0 ∧ q.x ≠ 0) ∨ (q.y ≠ 0 ∧ q.z ≠ 0) then 0
  else if (q.t ≠ 0 ∧ q.y ≠ 0) ∨ (q.x ≠ 0 ∧ q.z ≠ 0) then 1 else 2

/-- The swap of the splittings `1` and `2`. -/
def swp (c : ℕ) : ℕ := if c = 1 then 2 else if c = 2 then 1 else c

/-- `j` and `k` exchanged. -/
def swapjk (a : Q) : Q := ⟨a.t, a.x, a.z, a.y⟩

/-! ## (0) The index of the two fours -/

/-- The 8 simple roots: rows 0 to 3 are nodes 2 to 5, rows 4 to 7 four roots of the second four
whose Cartan matrix is the same D4 (arm, arm, centre, arm). -/
def rowsL : List Vec := [[0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0], [0, -1, -1, -2, -2, -2, -2, -1], [0, 0, 0, 0, 0, 0, 0, -1], [-2, -2, -3, -4, -3, -2, -1, 0], [2, 2, 3, 4, 3, 2, 2, 1]]

def Mrows : Matrix (Fin 8) (Fin 8) ℤ := Matrix.of fun i j => g (rowsL.getD (i : ℕ) []) j

def Pm : Matrix (Fin 8) (Fin 8) ℤ := !![0, 0, 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 1, 0, 0, 0; 0, 1, 0, 0, 0, 0, 0, 0; 0, 0, 1, 0, 0, 0, 0, 0; 0, 0, 0, 1, 0, 0, 0, 0; 1, 1, 2, 2, 1, 0, 0, 0; 0, 0, 0, 0, 0, 0, 1, 1; 0, 0, 0, 0, 0, 1, 0, 0]
def Pim : Matrix (Fin 8) (Fin 8) ℤ := !![0, -1, -1, -2, -2, 1, 0, 0; 0, 0, 1, 0, 0, 0, 0, 0; 0, 0, 0, 1, 0, 0, 0, 0; 0, 0, 0, 0, 1, 0, 0, 0; 0, 1, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 1; 1, 0, 0, 0, 0, 0, 0, 0; -1, 0, 0, 0, 0, 0, 1, 0]
def Tm : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of fun i j => if j < i then 0 else (!![-2, -2, -3, -4, -3, -2, -1, 0; 0, -1, -1, -2, -2, -2, -2, -1; 0, 0, 1, 0, 0, 0, 0, 0; 0, 0, 0, 1, 0, 0, 0, 0; 0, 0, 0, 0, 1, 0, 0, 0; 0, 0, 0, 0, 0, -2, -2, -1; 0, 0, 0, 0, 0, 0, 1, 1; 0, 0, 0, 0, 0, 0, 0, -1] : Matrix (Fin 8) (Fin 8) ℤ) i j

/-- The Cartan entry of D4 in the order arm, arm, centre, arm. -/
def G4 (t s : ℕ) : ℤ :=
  (([[2, 0, -1, 0], [0, 2, -1, 0], [-1, -1, 2, -1], [0, 0, -1, 2]] : List (List ℤ)).getD t []).getD s 0

/-- The rows are roots of the first and the second four, each four with the Cartan matrix of D4,
and the two fours at right angles. -/
theorem rows_gram :
    (∀ i ∈ List.range 4, rowsL.getD i [] ∈ fourA ∧ rowsL.getD (i + 4) [] ∈ fourB) ∧
    (∀ i ∈ List.range 4, ∀ j ∈ List.range 4,
      pairL (rowsL.getD i []) (rowsL.getD j []) = G4 i j ∧
      pairL (rowsL.getD (i + 4) []) (rowsL.getD (j + 4) []) = G4 i j ∧
      pairL (rowsL.getD i []) (rowsL.getD (j + 4) []) = 0) := by
  decide +kernel

/-- **The two fours span the eight wires: the determinant of their 8 simple roots is 4 or -4.**
So the sum of the two root lattices has index 4 in the whole lattice (the sum of two D4 has
determinant 16, the whole lattice 1: `16 = 4^2`). -/
theorem two_fours_index : Mrows.det = 4 ∨ Mrows.det = -4 := by
  have h := det_cert Mrows Pm Pim Tm (by decide +kernel) (by decide +kernel)
    (fun i j hij => by simp [Tm, hij])
  have hc : ∏ i, Tm i i = 4 := by decide +kernel
  rw [hc] at h
  exact h

/-! ## (1) Quaternion structures on one four -/

/-- The map of a structure `s` (the images, doubled units, of the four simple roots) on a root of
the first four: the root's coefficients on nodes 2 to 5 times the images. -/
def xphi (s : List Q) (r : Vec) : Q :=
  qadd (qadd (qsmul (g r 1) (s.getD 0 qz)) (qsmul (g r 2) (s.getD 1 qz)))
    (qadd (qsmul (g r 3) (s.getD 2 qz)) (qsmul (g r 4) (s.getD 3 qz)))

/-- The conditions for a structure: the pairings of the images are twice the Cartan entries (the
map keeps the form), and the 24 roots go to doubled units. -/
def IsStruct (s : List Q) : Prop :=
  qdot (s.getD 0 qz) (s.getD 1 qz) = 0 ∧ qdot (s.getD 0 qz) (s.getD 2 qz) = -2 ∧
  qdot (s.getD 1 qz) (s.getD 2 qz) = -2 ∧ qdot (s.getD 0 qz) (s.getD 3 qz) = 0 ∧
  qdot (s.getD 1 qz) (s.getD 3 qz) = 0 ∧ qdot (s.getD 2 qz) (s.getD 3 qz) = -2 ∧
  fourA.all (fun r => decide (xphi s r ∈ hur2)) = true

instance (s : List Q) : Decidable (IsStruct s) := by unfold IsStruct; infer_instance

/-- The product table of a structure on the simple roots (the position in `fourA` of the root
that `φ⁻¹(φ a · φ b)` is, for the 16 pairs `a b`) and its one (the root sent to `1`). -/
def fpOf (s : List Q) : List ℕ × ℕ :=
  ((List.range 16).map fun k => fourA.findIdx fun r =>
      decide (xphi s r = qhalf (qmul (s.getD (k / 4) qz) (s.getD (k % 4) qz))),
   fourA.findIdx fun r => decide (xphi s r = ⟨2, 0, 0, 0⟩))

/-- A mirror of simple root `j` of the four, acting on a structure: `φ ∘ mirror`. -/
def mirrorAct (j : ℕ) (s : List Q) : List Q :=
  (List.range 4).map fun t => qsub (s.getD t qz) (qsmul (G4 t j) (s.getD j qz))

def applyWord (w : List ℕ) (s : List Q) : List Q := w.foldl (fun s j => mirrorAct j s) s

/-- The first structure: nodes 2 to 5 go to `1, i, (-1-i+j+k)/2, -j`. -/
def s0 : List Q := [⟨2, 0, 0, 0⟩, ⟨0, 2, 0, 0⟩, ⟨-1, -1, 1, 1⟩, ⟨0, 0, -2, 0⟩]

/-- The 48 products on the first four: each as its table `fpOf` and one, with a word in the four
simple mirrors that carries the structure `s0` to a structure with that product (DATA from a
breadth-first search in the calculator, which also found these 48 to be ALL the products of the
1152 structures; the check below is the proof of what is stated). -/
def prodsW : List ((List ℕ × ℕ) × List ℕ) := [(([3, 2, 1, 0, 2, 15, 8, 23, 1, 19, 18, 9, 0, 11, 19, 15], 3), []), (([15, 14, 13, 12, 14, 3, 7, 23, 13, 20, 6, 7, 12, 11, 21, 3], 15), [0]), (([3, 2, 1, 0, 2, 15, 19, 11, 1, 8, 18, 19, 0, 23, 9, 15], 3), [1]), (([13, 20, 6, 7, 7, 21, 16, 1, 6, 10, 15, 17, 21, 19, 10, 20], 6), [2]), (([15, 14, 13, 12, 14, 3, 20, 11, 13, 7, 6, 21, 12, 23, 7, 3], 15), [0, 1]), (([1, 19, 18, 9, 8, 9, 22, 7, 18, 4, 3, 22, 19, 13, 5, 8], 18), [0, 2]), (([13, 7, 6, 21, 20, 21, 10, 19, 6, 16, 15, 10, 7, 1, 17, 20], 6), [1, 2]), (([18, 4, 3, 22, 22, 17, 2, 6, 3, 2, 1, 0, 5, 22, 0, 16], 1), [2, 0]), (([17, 10, 12, 4, 16, 18, 11, 17, 11, 12, 21, 2, 18, 4, 3, 22], 9), [2, 1]), (([16, 18, 11, 17, 5, 22, 0, 16, 14, 3, 20, 11, 10, 5, 14, 18], 8), [2, 3]), (([1, 8, 18, 19, 19, 9, 4, 13, 18, 22, 3, 5, 9, 7, 22, 8], 18), [0, 1, 2]), (([6, 10, 15, 17, 16, 5, 14, 10, 15, 14, 13, 12, 10, 18, 12, 4], 13), [0, 2, 0]), (([5, 4, 23, 6, 22, 6, 0, 16, 0, 23, 9, 15, 16, 5, 14, 10], 21), [0, 2, 1]), (([4, 17, 2, 22, 6, 10, 15, 17, 23, 12, 8, 2, 5, 4, 23, 6], 20), [0, 2, 3]), (([18, 22, 3, 5, 4, 17, 2, 22, 3, 2, 1, 0, 22, 6, 0, 16], 1), [1, 2, 0]), (([17, 16, 11, 18, 10, 18, 12, 4, 12, 11, 21, 3, 4, 17, 2, 22], 9), [1, 2, 1]), (([16, 5, 14, 10, 18, 22, 3, 5, 11, 0, 20, 14, 17, 16, 11, 18], 8), [1, 2, 3]), (([21, 19, 10, 20, 8, 13, 5, 21, 16, 5, 14, 10, 1, 8, 18, 19], 5), [2, 0, 1]), (([20, 1, 17, 9, 21, 19, 10, 20, 10, 18, 12, 4, 19, 9, 4, 13], 4), [2, 0, 3]), (([19, 9, 4, 13, 13, 20, 6, 7, 5, 4, 23, 6, 8, 13, 5, 21], 10), [2, 1, 3]), (([6, 16, 15, 10, 10, 5, 14, 18, 15, 14, 13, 12, 17, 10, 12, 4], 13), [0, 1, 2, 0]), (([5, 22, 0, 16, 4, 6, 23, 5, 23, 0, 9, 14, 6, 16, 15, 10], 21), [0, 1, 2, 1]), (([4, 6, 23, 5, 17, 10, 12, 4, 2, 15, 8, 23, 22, 17, 2, 6], 20), [0, 1, 2, 3]), (([9, 20, 4, 13, 7, 1, 17, 20, 22, 17, 2, 6, 8, 9, 22, 7], 17), [0, 2, 0, 1]), (([8, 9, 22, 7, 13, 7, 6, 21, 5, 22, 0, 16, 21, 8, 16, 1], 16), [0, 2, 0, 3]), (([7, 1, 17, 20, 21, 8, 16, 1, 16, 18, 11, 17, 1, 19, 18, 9], 22), [0, 2, 1, 3]), (([21, 8, 16, 1, 19, 13, 5, 8, 10, 5, 14, 18, 20, 21, 10, 19], 5), [1, 2, 0, 1]), (([20, 21, 10, 19, 1, 19, 18, 9, 17, 10, 12, 4, 9, 20, 4, 13], 4), [1, 2, 0, 3]), (([19, 13, 5, 8, 9, 20, 4, 13, 4, 6, 23, 5, 13, 7, 6, 21], 10), [1, 2, 1, 3]), (([14, 3, 20, 11, 3, 2, 1, 0, 7, 1, 17, 20, 23, 0, 9, 14], 2), [2, 0, 1, 2]), (([22, 17, 2, 6, 6, 16, 15, 10, 0, 11, 19, 15, 16, 18, 11, 17], 7), [2, 0, 1, 3]), (([12, 23, 7, 3, 11, 12, 21, 2, 21, 8, 16, 1, 3, 2, 1, 0], 0), [2, 0, 3, 2]), (([23, 0, 9, 14, 12, 23, 7, 3, 8, 9, 22, 7, 2, 15, 8, 23], 11), [2, 1, 3, 2]), (([9, 7, 22, 8, 20, 1, 17, 9, 4, 17, 2, 22, 13, 20, 6, 7], 17), [0, 1, 2, 0, 1]), (([8, 13, 5, 21, 9, 7, 22, 8, 22, 6, 0, 16, 7, 21, 16, 1], 16), [0, 1, 2, 0, 3]), (([7, 21, 16, 1, 1, 8, 18, 19, 17, 16, 11, 18, 20, 1, 17, 9], 22), [0, 1, 2, 1, 3]), (([2, 15, 19, 11, 15, 14, 13, 12, 8, 13, 5, 21, 23, 12, 8, 2], 14), [0, 2, 0, 1, 2]), (([10, 18, 12, 4, 5, 4, 23, 6, 14, 3, 7, 23, 18, 22, 3, 5], 19), [0, 2, 0, 1, 3]), (([0, 23, 9, 15, 11, 0, 20, 14, 19, 9, 4, 13, 15, 14, 13, 12], 12), [0, 2, 0, 3, 2]), (([11, 0, 20, 14, 12, 11, 21, 3, 21, 19, 10, 20, 2, 15, 19, 11], 23), [0, 2, 1, 3, 2]), (([14, 3, 7, 23, 3, 2, 1, 0, 20, 1, 17, 9, 11, 0, 20, 14], 2), [1, 2, 0, 1, 2]), (([22, 6, 0, 16, 17, 16, 11, 18, 2, 15, 19, 11, 6, 10, 15, 17], 7), [1, 2, 0, 1, 3]), (([12, 11, 21, 3, 23, 12, 8, 2, 7, 21, 16, 1, 3, 2, 1, 0], 0), [1, 2, 0, 3, 2]), (([23, 12, 8, 2, 0, 23, 9, 15, 9, 7, 22, 8, 14, 3, 7, 23], 11), [1, 2, 1, 3, 2]), (([2, 15, 8, 23, 15, 14, 13, 12, 19, 13, 5, 8, 11, 12, 21, 2], 14), [0, 1, 2, 0, 1, 2]), (([10, 5, 14, 18, 18, 4, 3, 22, 12, 23, 7, 3, 4, 6, 23, 5], 19), [0, 1, 2, 0, 1, 3]), (([0, 11, 19, 15, 23, 0, 9, 14, 9, 20, 4, 13, 15, 14, 13, 12], 12), [0, 1, 2, 0, 3, 2]), (([11, 12, 21, 2, 0, 11, 19, 15, 20, 21, 10, 19, 14, 3, 20, 11], 23), [0, 1, 2, 1, 3, 2])]

def prods : List (List ℕ × ℕ) := prodsW.map Prod.fst

/-- **48 different products, each reached from the first structure by simple mirrors of the four.**
Every one of the 48 listed is the product of a structure (it keeps the form and sends the 24 roots
to the 24 units) obtained from `s0` by a word in the simple mirrors (words of length at most 6):
the diagram of the four, and so its Weyl group (generated by these mirrors, order 192), does not
single out any one of the 48. That these 48 are all the products there are (1152 structures) is
computed in the calculator, not here. -/
theorem products_listed : prods.length = 48 ∧ prods.Nodup ∧
    ∀ p ∈ prodsW, IsStruct (applyWord p.2 s0) ∧ fpOf (applyWord p.2 s0) = p.1 := by decide +kernel

/-- **Each root is the one of exactly two of the 48** (24 ones, two hands). -/
theorem ones_twice : ∀ i ∈ List.range 24, (prods.filter fun f => f.2 = i).length = 2 := by
  decide +kernel

/-- The opposite product (`x*y` becomes `y*x`): transpose the table. -/
def trT (l : List ℕ) : List ℕ := (List.range 16).map fun k => l.getD ((k % 4) * 4 + k / 4) 0

/-- **The hand: the opposite of each of the 48 is another one of the 48, with the same one.** -/
theorem hands : ∀ f ∈ prods, (trT f.1, f.2) ∈ prods ∧ trT f.1 ≠ f.1 := by decide +kernel

/-! ## (2) Coordinates on all of E8 -/

/-- First four, structure `s0`: doubled quaternion `X = 2p` of the part in the first four's span. -/
def xA (v : Vec) : Q :=
  ⟨2 * g v 1 - g v 3, -g v 0 + 2 * g v 2 - g v 3, g v 3 - 2 * g v 4 + g v 5,
   -g v 0 + g v 3 - g v 5⟩

/-- Second four, structure `sP` (the same four images as `s0` on its simple roots `rowsL` 4 to 7):
`Y = 2q`. The plain choice. -/
def yP (v : Vec) : Q :=
  ⟨g v 0 - g v 6, g v 6 - 2 * g v 7, -g v 0 + g v 5 - g v 6, -g v 5 + g v 6⟩

/-- Second four, structure `sC`: the same as `sP` except that the centre goes to `(-1-i-j+k)/2`
and the last arm to `-k` instead of `-j`. -/
def yC (v : Vec) : Q :=
  ⟨g v 0 - g v 6, g v 6 - 2 * g v 7, g v 5 - g v 6, -g v 0 + g v 5 - g v 6⟩

def sP : List Q := s0
def sC : List Q := [⟨2, 0, 0, 0⟩, ⟨0, 2, 0, 0⟩, ⟨-1, -1, -1, 1⟩, ⟨0, 0, 0, -2⟩]

/-- The coordinates are the structures: `xA` is `xphi s0` on the first four, and the second four's
simple roots (`rowsL` 4 to 7) go to the images of `sP` under `yP` and of `sC` under `yC`. -/
theorem rows_in_structs :
    (∀ r ∈ fourA, xA r = xphi s0 r) ∧ IsStruct s0 ∧ IsStruct sC ∧
    (∀ i ∈ List.range 4, yP (rowsL.getD (i + 4) []) = sP.getD i qz ∧
      yC (rowsL.getD (i + 4) []) = sC.getD i qz) ∧
    (∀ i ∈ List.range 4, xA (rowsL.getD (i + 4) []) = qz) := by
  decide +kernel

/-- **The form of E8 is the sum of the two norms, for all vectors:** `2 pair v v = N(X) + N(Y)`, for
both choices (a polynomial identity). -/
theorem norm_identity (v w : Vec) :
    2 * pairL v w = qdot (xA v) (xA w) + qdot (yP v) (yP w) ∧
    2 * pairL v w = qdot (xA v) (xA w) + qdot (yC v) (yC w) := by
  simp only [pairL, qdot, xA, yP, yC]
  constructor <;> ring

/-- **The form of E8 is the plain dot product of the halves:** `2 pair r s = X.X' + Y.Y'` for any
two vectors, both choices (the first half's norm is `N(X)`, so a root has `N(X) + N(Y) = 4`). -/
theorem pair_formula (r s : Fin 8 → ℤ) :
    2 * pair r s = qdot (xA (vl r)) (xA (vl s)) + qdot (yP (vl r)) (yP (vl s)) ∧
    2 * pair r s = qdot (xA (vl r)) (xA (vl s)) + qdot (yC (vl r)) (yC (vl s)) := by
  rw [pair_agree]
  exact norm_identity _ _

/-- Every root has square 2 (on lists; `pair_self_root` and `pair_agree` give the same). -/
theorem roots_square : ∀ r ∈ roots, pairL r r = 2 := by decide +kernel

/-- **Every root has `N(X) + N(Y) = 4`** (for both choices). -/
theorem coords_norm : ∀ r ∈ roots, qdot (xA r) (xA r) + qdot (yP r) (yP r) = 4 ∧
    qdot (xA r) (xA r) + qdot (yC r) (yC r) = 4 := by
  intro r hr
  have h := roots_square r hr
  have h1 := (norm_identity r r).1
  have h2 := (norm_identity r r).2
  rw [h] at h1 h2
  exact ⟨by omega, by omega⟩

/-- **The first four is the doubled units: exactly the roots with `Y = 0`, and `X` is a bijection of
its 24 roots onto the 24 doubled units.** -/
theorem first_four_is_units :
    (∀ r ∈ fourA, xA r ∈ hur2 ∧ yP r = qz ∧ yC r = qz) ∧ (fourA.map xA).Nodup ∧
    (∀ u ∈ hur2, ∃ r ∈ fourA, xA r = u) ∧
    (∀ r ∈ roots, yP r = qz → r ∈ fourA) := by decide +kernel

/-- **The second four likewise, for both structures.** -/
theorem second_four_is_units :
    (∀ r ∈ fourB, yP r ∈ hur2 ∧ yC r ∈ hur2 ∧ xA r = qz) ∧ (fourB.map yP).Nodup ∧
    (fourB.map yC).Nodup ∧ (∀ u ∈ hur2, ∃ r ∈ fourB, yP r = u) ∧
    (∀ u ∈ hur2, ∃ r ∈ fourB, yC r = u) ∧ (∀ r ∈ roots, xA r = qz → r ∈ fourB) := by
  decide +kernel

/-- The roots with both halves nonzero. -/
def rest : List Vec := roots.filter fun r => decide (xA r ≠ qz ∧ yP r ≠ qz)

/-- **The 192: the roots in neither four are exactly those with both halves nonzero, 192 of them.** -/
theorem rest_is_the_192 : rest.length = 192 ∧
    (∀ r ∈ roots, r ∈ rest ↔ (r ∉ fourA ∧ r ∉ fourB)) := by decide +kernel

/-- **Both halves of a root of the 192 lie in `d24`** (norm 2 each, two entries `±1`), for both
structures. -/
theorem rest_values : ∀ r ∈ rest, xA r ∈ d24 ∧ yP r ∈ d24 ∧ yC r ∈ d24 := by decide +kernel

/-! ## (3) The 192 in the plain coordinates -/

/-- **The three splittings.** A root of the 192 has `X` and `Y` in the same one of the three
splittings of the axes `1, i, j, k` into two pairs. -/
theorem plain_block_rule : ∀ r ∈ rest, mt (xA r) = mt (yP r) := by decide +kernel

/-- `(X, Y)` is one-to-one on the 192. -/
theorem rest_pairs_nodup : (rest.map fun r => (xA r, yP r)).Nodup := by decide +kernel

/-- **Every pair `(x, y)` of `d24` in the same splitting is the pair of exactly one root.** -/
theorem plain_exact : ∀ x ∈ d24, ∀ y ∈ d24, mt x = mt y → ∃ r ∈ rest, xA r = x ∧ yP r = y := by
  decide +kernel

/-- **The three blocks have 64 roots each** (8 x 8). -/
theorem plain_blocks_64 : ∀ c ∈ [0, 1, 2], (rest.filter fun r => mt (xA r) = c).length = 64 ∧
    (d24.filter fun x => mt x = c).length = 8 := by decide +kernel

/-- **In quaternion words.** `Y` is a left multiple, equally a right multiple, equally a left
multiple of the conjugate, of `X` by one of `±1, ±i, ±j, ±k`. -/
theorem plain_quaternion_rule : ∀ r ∈ rest,
    (∃ h ∈ lip, yP r = qmul h (xA r)) ∧ (∃ h ∈ lip, yP r = qmul (xA r) h) ∧
    (∃ h ∈ lip, yP r = qmul h (qconj (xA r))) := by decide +kernel

/-- And each `(X, h X)` occurs. -/
theorem plain_left_exact : ∀ x ∈ d24, ∀ h ∈ lip, ∃ r ∈ rest, xA r = x ∧ yP r = qmul h x := by
  decide +kernel

/-- **The three classes are the three orbits of the left product by `±1, ±i, ±j, ±k` on `d24`:**
the product keeps the splitting, and eight products of one vector are eight different vectors. -/
theorem orbits_are_splittings : ∀ x ∈ d24, (∀ h ∈ lip, mt (qmul h x) = mt x ∧ qmul h x ∈ d24) ∧
    ((lip.map fun h => qmul h x).Nodup) := by decide +kernel

/-! ## (4) The 192 in the other coordinates -/

/-- **The splittings `1` and `2` are exchanged, `0` is kept** (so the three classes are matched by an
odd permutation). -/
theorem cd_block_rule : ∀ r ∈ rest, mt (yC r) = swp (mt (xA r)) := by decide +kernel

theorem cd_pairs_exact : ∀ x ∈ d24, ∀ y ∈ d24, mt y = swp (mt x) →
    ∃ r ∈ rest, xA r = x ∧ yC r = y := by decide +kernel

/-- **`Y` is a left multiple of `X` with `j` and `k` swapped.** -/
theorem cd_swap_rule : ∀ r ∈ rest, ∃ h ∈ lip, yC r = qmul h (swapjk (xA r)) := by decide +kernel

/-- In these coordinates the plain left rule fails for some roots of the 192. -/
theorem cd_left_fails : ∃ r ∈ rest, ∀ h ∈ lip, yC r ≠ qmul h (xA r) := by decide +kernel

/-! ## (5) A product on pairs -/

abbrev QQ := Q × Q

/-- The Cayley-Dickson product of the two halves, `(a, b)(c, d) = (a c - d-bar b, d a + b c-bar)`,
unhalved (the coordinates are doubled, so the product of two pairs is twice this). -/
def cdraw (a b : QQ) : QQ :=
  (qsub (qmul a.1 b.1) (qmul (qconj b.2) a.2), qadd (qmul b.2 a.1) (qmul a.2 (qconj b.1)))

def evenP (a : QQ) : Bool := qeven a.1 && qeven a.2
def hq (a : QQ) : QQ := (qhalf a.1, qhalf a.2)
def qqneg (a : QQ) : QQ := (qneg a.1, qneg a.2)
/-- The conjugate `(a, b)* = (a-bar, -b)`. -/
def qqstar (a : QQ) : QQ := (qconj a.1, qneg a.2)

/-- **In the coordinates `yP` the same product does not close the roots**: two explicit roots whose
product is not a root's pair (or is not even). -/
theorem plain_not_closed : ∃ r ∈ roots, ∃ s ∈ roots,
    ¬ (evenP (cdraw (xA r, yP r) (xA s, yP s)) = true ∧
      ∃ t ∈ roots, (xA t, yP t) = hq (cdraw (xA r, yP r) (xA s, yP s))) :=
  ⟨[-1, 0, 0, 0, 0, 0, 0, 0], by decide +kernel, [-1, -1, -1, -1, 0, 0, 0, 0], by decide +kernel, by decide +kernel⟩

/-! ## (6) Meeting and mirror -/

/-- **A sum of two roots that is a root forces pair = -1** (the square of the sum is 2 = 2 + 2 pair + 2). -/
theorem meet_forces_pair {r s : Fin 8 → ℤ} (hr : IsRoot E8 r) (hs : IsRoot E8 s)
    (h : IsRoot E8 (r + s)) : pair r s = -1 := by
  have h1 := pair_self_root hr
  have h2 := pair_self_root hs
  have h3 := pair_self_root h
  rw [pair_add_left, pair_add_right, pair_add_right, pair_comm s r] at h3
  omega

/-- **And pair = -1 makes the mirror of `s` in `r` the sum `r + s`.** -/
theorem mirror_meet {r s : Fin 8 → ℤ} (h : pair s r = -1) : s - pair s r • r = s + r := by
  rw [h]
  funext i
  simp

end Physics.Counts.PairOfFours
