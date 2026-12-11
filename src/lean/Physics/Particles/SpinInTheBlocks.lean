import Physics.Particles.ThreeAndFamilies

/-!
# Plus or minus a half along a wire, in the three blocks of 64

**Records:** CRY-187
**Shows:**
- Shown (finite checks over the 240 certified roots, the 192, or lists of them; `decide +kernel`; no `sorry`, no new axiom, no `native_decide`).**
- §1 (item 1) `frames_are_frames`: each of the six frames is four wires at right angles of square 4 with every `u_i +- u_j` twice a root of its four.
- §2 (item 2) `sixteen_half`: along each wire of `F_v0` (the frame in which block 0, which holds no copy of the sixteen, is the vector) every root of every one of the eight copies of the sixteen has doubled value `+1` or `-1`, i.e.
- §3 (item 3) `hand_table`: in each of the six frames the product of the four doubled values depends on the block alone, with three different values `+1, -1, 0` (`F_v0`: blocks 0, 1, 2 give 0, +1, -1; `F_v1`: +1, 0, -1; `F_v2`: -1, +1, 0; `S_v0`: 0, -1, +1; `S_v1`: -1, 0, +1; `S_v2`: -1, +1, 0): in each frame the block.
- §4 (item 4) `dpat_mir`: a mirror in `r` changes the doubled values by minus `(v, r)` times those of `r` (any frame). `pairD_four`, `mir_pat`: with `r` in the span of the four wires, `(v, r)` is a quarter of the dot product of the two patterns, so a mirror acts on patterns alone (`dmirP`).
**Does not show:**
- E8 and its node order; the first four, the second four, the three blocks `Cls 0, 1, 2` and their numbering, the eight copies of the sixteen, the charge forms (all from the files above, with their status words).
**Rests on:** none (mathematics only)
-/

namespace Physics.Particles.SpinInTheBlocks

open Physics.E8.Storeys Matrix Physics.E8.FirstFiveStoreys Physics.Tick.ThreeSixtyFours
open Physics.Particles.Families (Trip trip Copy eight)
open Physics.Particles.ThreeAndFamilies (rl copy_rest_check mem_copy)

/-! ## §1 The frames of the two fours -/

/-- The frame of the first four in which block 1 is a vector. -/
def F_v1 : List V :=
  [![0, 0, 1, 0, -1, 0, 0, 0], ![0, 0, 1, 0, 1, 0, 0, 0], ![0, 0, 1, 2, 1, 0, 0, 0],
    ![0, 2, 1, 2, 1, 0, 0, 0]]

/-- The frame of the first four in which block 2 is a vector (the roof's frame, with `S_v2`). -/
def F_v2 : List V :=
  [![0, 1, -1, 0, 0, 0, 0, 0], ![0, 1, 1, 0, 0, 0, 0, 0], ![0, 1, 1, 2, 0, 0, 0, 0],
    ![0, 1, 1, 2, 2, 0, 0, 0]]

/-- The frame of the first four in which block 0 is a vector (the tower's D5 wires 2 to 5). -/
def F_v0 : List V :=
  [![0, 1, 0, 0, -1, 0, 0, 0], ![0, 1, 0, 0, 1, 0, 0, 0], ![0, 1, 0, 2, 1, 0, 0, 0],
    ![0, 1, 2, 2, 1, 0, 0, 0]]

/-- The frame of the second four in which block 0 is a vector. -/
def S_v0 : List V :=
  [![2, 1, 2, 2, 1, 0, 0, 0], ![2, 3, 4, 6, 5, 4, 2, 0], ![2, 3, 4, 6, 5, 4, 2, 2],
    ![2, 3, 4, 6, 5, 4, 4, 2]]

/-- The frame of the second four in which block 1 is a vector. -/
def S_v1 : List V :=
  [![2, 2, 3, 4, 3, 2, 0, 0], ![2, 2, 3, 4, 3, 2, 2, 0], ![2, 2, 3, 4, 3, 2, 2, 2],
    ![2, 4, 5, 8, 7, 6, 4, 2]]

/-- The frame of the second four in which block 2 is a vector (the roof's frame, with `F_v2`). -/
def S_v2 : List V :=
  [![0, 1, 1, 2, 2, 2, 0, 0], ![0, 1, 1, 2, 2, 2, 2, 0], ![0, 1, 1, 2, 2, 2, 2, 2],
    ![4, 5, 7, 10, 8, 6, 4, 2]]

/-- A frame of a four `G` (a list of its roots): four wires of square 4 at right angles, each
`u_i + s u_j` twice a root of `G`. -/
def isFour (G fr : List V) : Bool :=
  fr.all fun a => fr.all fun b =>
    if a = b then pairD a a == 4
    else pairD a b == 0 && [(1 : ℤ), -1].all fun s => G.any fun r => decide (a + s • b = (2 : ℤ) • r)

/-- The doubled wire values of a root along a frame. -/
def dpat (fr : List V) (v : V) : List ℤ := fr.map fun u => pairD v u

theorem frames_are_frames :
    isFour first4L F_v0 = true ∧ isFour first4L F_v1 = true ∧ isFour first4L F_v2 = true ∧
    isFour blindD S_v0 = true ∧ isFour blindD S_v1 = true ∧ isFour blindD S_v2 = true := by
  decide +kernel

/-- Every vector with coefficients in -2..2 on nodes 2 to 5. -/
def allW : List V :=
  (List.range 5).flatMap fun a => (List.range 5).flatMap fun b => (List.range 5).flatMap fun c =>
    (List.range 5).map fun d => ![0, (a : ℤ) - 2, (b : ℤ) - 2, (c : ℤ) - 2, (d : ℤ) - 2, 0, 0, 0]

/-- The 24 wires of the three frames of the first four, with both signs. -/
def wires24 : List V := (F_v0 ++ F_v1 ++ F_v2) ++ (F_v0 ++ F_v1 ++ F_v2).map fun u => -u

/-- The wires of the first four: exactly 24 vectors of square 4 among those with coefficients -2..2,
and they are those of the three frames, all different. -/
theorem first_wires_all :
    wires24.Nodup ∧ wires24.length = 24 ∧ allW.length = 625 ∧
    (allW.filter fun w => pairD w w == 4).length = 24 ∧
    ∀ w ∈ allW, pairD w w = 4 → w ∈ wires24 := by
  decide +kernel

/-! ## The three patterns of doubled values -/

/-- The vector shape: one place `+-2`, the others 0. -/
def vecL : List (List ℤ) :=
  [[2, 0, 0, 0], [-2, 0, 0, 0], [0, 2, 0, 0], [0, -2, 0, 0], [0, 0, 2, 0], [0, 0, -2, 0],
    [0, 0, 0, 2], [0, 0, 0, -2]]

/-- All four `+-1`, product `+1`. -/
def spinP : List (List ℤ) :=
  [[1, 1, 1, 1], [1, 1, -1, -1], [1, -1, 1, -1], [1, -1, -1, 1], [-1, 1, 1, -1],
    [-1, 1, -1, 1], [-1, -1, 1, 1], [-1, -1, -1, -1]]

/-- All four `+-1`, product `-1`. -/
def spinM : List (List ℤ) :=
  [[-1, 1, 1, 1], [1, -1, 1, 1], [1, 1, -1, 1], [1, 1, 1, -1], [1, -1, -1, -1],
    [-1, 1, -1, -1], [-1, -1, 1, -1], [-1, -1, -1, 1]]

/-- The three sets are what they say: sizes, all different, products. -/
theorem pattern_sets :
    vecL.Nodup ∧ spinP.Nodup ∧ spinM.Nodup ∧ vecL.length = 8 ∧ spinP.length = 8 ∧
    spinM.length = 8 ∧ (∀ p ∈ spinP, p.prod = 1 ∧ ∀ x ∈ p, x = 1 ∨ x = -1) ∧
    (∀ p ∈ spinM, p.prod = -1 ∧ ∀ x ∈ p, x = 1 ∨ x = -1) ∧
    (∀ p ∈ vecL, p.prod = 0) ∧ (∀ p ∈ spinP, p ∉ spinM) ∧ (∀ p ∈ vecL, p ∉ spinP ∧ p ∉ spinM) := by
  decide +kernel

/-- In block `c` the doubled values along `fr` lie in `L` and each pattern of `L` is taken by exactly
8 of the 64 roots. -/
abbrev BlockPat (fr : List V) (c : ℕ) (L : List (List ℤ)) : Prop :=
  (∀ v ∈ restL, fpat v ∈ Pc c → dpat fr v ∈ L) ∧
  ∀ p ∈ L, (restL.filter fun v => decide (fpat v ∈ Pc c ∧ dpat fr v = p)).length = 8

/-- The 18 checks: frame, block, set. -/
def specs : List (List V × ℕ × List (List ℤ)) :=
  [(F_v0, 0, vecL), (F_v0, 1, spinP), (F_v0, 2, spinM),
   (F_v1, 0, spinP), (F_v1, 1, vecL), (F_v1, 2, spinM),
   (F_v2, 0, spinM), (F_v2, 1, spinP), (F_v2, 2, vecL),
   (S_v0, 0, vecL), (S_v0, 1, spinM), (S_v0, 2, spinP),
   (S_v1, 0, spinM), (S_v1, 1, vecL), (S_v1, 2, spinP),
   (S_v2, 0, spinM), (S_v2, 1, spinP), (S_v2, 2, vecL)]

theorem specs_ok : specs.all (fun s => decide (BlockPat s.1 s.2.1 s.2.2)) = true := by
  decide +kernel

theorem block_pat {s : List V × ℕ × List (List ℤ)} (hs : s ∈ specs) :
    BlockPat s.1 s.2.1 s.2.2 :=
  of_decide_eq_true (List.all_eq_true.1 specs_ok s hs)

/-- **(1) Each frame of each four: which block has the whole patterns.** For the three frames of
the first four, the vector set is in block 0, 1, 2 respectively and the other two blocks hold the two
spinor sets; the same for the second four. Each of the 6 x 3 = 18 cases is a block of 64 roots with
8 patterns of 8 roots each. -/
theorem blocks_in_frames :
    (BlockPat F_v0 0 vecL ∧ BlockPat F_v0 1 spinP ∧ BlockPat F_v0 2 spinM) ∧
    (BlockPat F_v1 0 spinP ∧ BlockPat F_v1 1 vecL ∧ BlockPat F_v1 2 spinM) ∧
    (BlockPat F_v2 0 spinM ∧ BlockPat F_v2 1 spinP ∧ BlockPat F_v2 2 vecL) ∧
    (BlockPat S_v0 0 vecL ∧ BlockPat S_v0 1 spinM ∧ BlockPat S_v0 2 spinP) ∧
    (BlockPat S_v1 0 spinM ∧ BlockPat S_v1 1 vecL ∧ BlockPat S_v1 2 spinP) ∧
    (BlockPat S_v2 0 spinM ∧ BlockPat S_v2 1 spinP ∧ BlockPat S_v2 2 vecL) :=
  ⟨⟨block_pat (s := (F_v0, 0, vecL)) (by decide +kernel),
      block_pat (s := (F_v0, 1, spinP)) (by decide +kernel),
      block_pat (s := (F_v0, 2, spinM)) (by decide +kernel)⟩,
   ⟨block_pat (s := (F_v1, 0, spinP)) (by decide +kernel),
      block_pat (s := (F_v1, 1, vecL)) (by decide +kernel),
      block_pat (s := (F_v1, 2, spinM)) (by decide +kernel)⟩,
   ⟨block_pat (s := (F_v2, 0, spinM)) (by decide +kernel),
      block_pat (s := (F_v2, 1, spinP)) (by decide +kernel),
      block_pat (s := (F_v2, 2, vecL)) (by decide +kernel)⟩,
   ⟨block_pat (s := (S_v0, 0, vecL)) (by decide +kernel),
      block_pat (s := (S_v0, 1, spinM)) (by decide +kernel),
      block_pat (s := (S_v0, 2, spinP)) (by decide +kernel)⟩,
   ⟨block_pat (s := (S_v1, 0, spinM)) (by decide +kernel),
      block_pat (s := (S_v1, 1, vecL)) (by decide +kernel),
      block_pat (s := (S_v1, 2, spinP)) (by decide +kernel)⟩,
   ⟨block_pat (s := (S_v2, 0, spinM)) (by decide +kernel),
      block_pat (s := (S_v2, 1, spinP)) (by decide +kernel),
      block_pat (s := (S_v2, 2, vecL)) (by decide +kernel)⟩⟩

/-- **For each frame a different block has whole patterns.** In the first four the vector set sits in
block 0, 1, 2 for the frames `F_v0`, `F_v1`, `F_v2`, and in the second four for `S_v0`, `S_v1`,
`S_v2`: the blocks are three, the frames are three, and the pairing is one to one. (Read off the
18 checks: the vector set is in block `c` for the frame named `v c` and in no other block.) -/
theorem vector_block_moves :
    (∀ v ∈ restL, fpat v ∈ Pc 0 → dpat F_v0 v ∈ vecL) ∧
    (∀ v ∈ restL, fpat v ∈ Pc 1 → dpat F_v1 v ∈ vecL) ∧
    (∀ v ∈ restL, fpat v ∈ Pc 2 → dpat F_v2 v ∈ vecL) ∧
    (∀ v ∈ restL, fpat v ∈ Pc 0 → dpat S_v0 v ∈ vecL) ∧
    (∀ v ∈ restL, fpat v ∈ Pc 1 → dpat S_v1 v ∈ vecL) ∧
    (∀ v ∈ restL, fpat v ∈ Pc 2 → dpat S_v2 v ∈ vecL) ∧
    (∀ v ∈ restL, fpat v ∈ Pc 1 → dpat F_v0 v ∈ spinP) ∧ (∀ v ∈ restL, fpat v ∈ Pc 2 → dpat F_v0 v ∈ spinM) ∧
    (∀ v ∈ restL, fpat v ∈ Pc 0 → dpat F_v1 v ∈ spinP) ∧ (∀ v ∈ restL, fpat v ∈ Pc 2 → dpat F_v1 v ∈ spinM) ∧
    (∀ v ∈ restL, fpat v ∈ Pc 0 → dpat F_v2 v ∈ spinM) ∧ (∀ v ∈ restL, fpat v ∈ Pc 1 → dpat F_v2 v ∈ spinP) ∧
    (∀ v ∈ restL, fpat v ∈ Pc 1 → dpat S_v0 v ∈ spinM) ∧ (∀ v ∈ restL, fpat v ∈ Pc 2 → dpat S_v0 v ∈ spinP) ∧
    (∀ v ∈ restL, fpat v ∈ Pc 0 → dpat S_v1 v ∈ spinM) ∧ (∀ v ∈ restL, fpat v ∈ Pc 2 → dpat S_v1 v ∈ spinP) ∧
    (∀ v ∈ restL, fpat v ∈ Pc 0 → dpat S_v2 v ∈ spinM) ∧ (∀ v ∈ restL, fpat v ∈ Pc 1 → dpat S_v2 v ∈ spinP) ∧
    (∀ p ∈ spinP ++ spinM, p ∉ vecL) := by
  obtain ⟨⟨a0, a1, a2⟩, ⟨b0, b1, b2⟩, ⟨c0, c1, c2⟩, ⟨d0, d1, d2⟩, ⟨e0, e1, e2⟩, ⟨f0, f1, f2⟩⟩ :=
    blocks_in_frames
  exact ⟨a0.1, b1.1, c2.1, d0.1, e1.1, f2.1, a1.1, a2.1, b0.1, b2.1, c0.1, c1.1, d1.1, d2.1,
    e0.1, e2.1, f0.1, f1.1, by
      have h := pattern_sets
      intro p hp hv
      simp only [List.mem_append] at hp
      rcases hp with hp | hp
      · exact (h.2.2.2.2.2.2.2.2.2.2 p hv).1 hp
      · exact (h.2.2.2.2.2.2.2.2.2.2 p hv).2 hp⟩

/-- In a matched pair of frames, block `c` is (vector, vector) and its 64 roots are the 8 x 8 pairs of
patterns, each pair once. -/
abbrev JointPat (f g : List V) (c : ℕ) (L1 L2 : List (List ℤ)) : Prop :=
  ∀ p ∈ L1, ∀ q ∈ L2,
    (restL.filter fun v => decide (fpat v ∈ Pc c ∧ dpat f v = p ∧ dpat g v = q)).length = 1

/-- **(1, both fours)** The matched pairs: in (`F_v0`, `S_v0`) block 0 is (vector, vector); in
(`F_v1`, `S_v1`) block 1; in (`F_v2`, `S_v2`) block 2; each block is the 8 x 8 of its two sets; the
other blocks of each pair are (spinor, spinor), with the sets of `blocks_in_frames`. -/
theorem joint_blocks :
    JointPat F_v0 S_v0 0 vecL vecL ∧ JointPat F_v1 S_v1 1 vecL vecL ∧ JointPat F_v2 S_v2 2 vecL vecL ∧
    JointPat F_v0 S_v0 1 spinP spinM ∧ JointPat F_v0 S_v0 2 spinM spinP ∧
    JointPat F_v1 S_v1 0 spinP spinM ∧ JointPat F_v1 S_v1 2 spinM spinP ∧
    JointPat F_v2 S_v2 0 spinM spinM ∧ JointPat F_v2 S_v2 1 spinP spinP := by
  decide +kernel

/-- **The turn cycles the frames.** `Tm` carries the lines of each frame onto the lines of the next:
`F_v0` to `F_v1` to `F_v2` to `F_v0`, and `S_v0` to `S_v1` to `S_v2` to `S_v0` (each line to a line,
up to sign, and every line of the next frame is reached). With `triality_symmetry` (it carries
block `c` to block `c + 1`) the frame that makes block `c` a vector goes to the frame that makes
block `c + 1` a vector. -/
theorem T_frames :
    (∀ u ∈ F_v0, ∃ w ∈ F_v1, Tm *ᵥ u = w ∨ Tm *ᵥ u = -w) ∧
    (∀ w ∈ F_v1, ∃ u ∈ F_v0, Tm *ᵥ u = w ∨ Tm *ᵥ u = -w) ∧
    (∀ u ∈ F_v1, ∃ w ∈ F_v2, Tm *ᵥ u = w ∨ Tm *ᵥ u = -w) ∧
    (∀ w ∈ F_v2, ∃ u ∈ F_v1, Tm *ᵥ u = w ∨ Tm *ᵥ u = -w) ∧
    (∀ u ∈ F_v2, ∃ w ∈ F_v0, Tm *ᵥ u = w ∨ Tm *ᵥ u = -w) ∧
    (∀ w ∈ F_v0, ∃ u ∈ F_v2, Tm *ᵥ u = w ∨ Tm *ᵥ u = -w) ∧
    (∀ u ∈ S_v0, ∃ w ∈ S_v1, Tm *ᵥ u = w ∨ Tm *ᵥ u = -w) ∧
    (∀ w ∈ S_v1, ∃ u ∈ S_v0, Tm *ᵥ u = w ∨ Tm *ᵥ u = -w) ∧
    (∀ u ∈ S_v1, ∃ w ∈ S_v2, Tm *ᵥ u = w ∨ Tm *ᵥ u = -w) ∧
    (∀ w ∈ S_v2, ∃ u ∈ S_v1, Tm *ᵥ u = w ∨ Tm *ᵥ u = -w) ∧
    (∀ u ∈ S_v2, ∃ w ∈ S_v0, Tm *ᵥ u = w ∨ Tm *ᵥ u = -w) ∧
    (∀ w ∈ S_v0, ∃ u ∈ S_v2, Tm *ᵥ u = w ∨ Tm *ᵥ u = -w) := by
  decide +kernel

/-! ## §2 The sixteen along the wires of the first four -/

/-- **(2) Every root of every copy of the sixteen moves by plus or minus a half along each wire of
`F_v0`, eight with each sign.** -/
theorem sixteen_half :
    (∀ v ∈ restL, trip v ∈ eight → ∀ u ∈ F_v0, pairD v u = 1 ∨ pairD v u = -1) ∧
    (∀ t ∈ eight, (restL.filter fun v => decide (trip v = t)).length = 16) ∧
    (∀ t ∈ eight, ∀ u ∈ F_v0,
      (restL.filter fun v => decide (trip v = t ∧ pairD v u = 1)).length = 8 ∧
      (restL.filter fun v => decide (trip v = t ∧ pairD v u = -1)).length = 8) := by
  decide +kernel

/-- The same for the roots of any copy, as roots of E8 (not only as members of the list). -/
theorem sixteen_half_roots {t : Trip} (ht : t ∈ eight) {v : V} (hv : v ∈ Copy t) {u : V}
    (hu : u ∈ F_v0) : pairD v u = 1 ∨ pairD v u = -1 := by
  obtain ⟨hr, h⟩ := mem_copy.1 hv
  have hl : v ∈ restL := copy_rest_check v (Families.mem_rl.1 hr) (by rw [h]; exact ht)
  exact sixteen_half.1 v hl (by rw [h]; exact ht) u hu

/-- The tower's sixteen, `Up`, along a wire of `F_v0`: plus or minus a half, both signs. -/
theorem up_half {v : V} (hv : v ∈ Physics.Particles.Sixteen.Up) {u : V} (hu : u ∈ F_v0) :
    pairD v u = 1 ∨ pairD v u = -1 := by
  rw [Families.up_eq_copy] at hv
  exact sixteen_half_roots (t := (1, 0, 0)) (by decide +kernel) hv hu

/-- In the other two frames no wire gives every root of a copy a half: along each wire of `F_v1`
and `F_v2` some root of each copy has value 0 or `+-2` (the half of the copy in the block that is
the vector there). -/
theorem sixteen_not_half_other :
    ∀ t ∈ eight, ∀ u ∈ F_v1 ++ F_v2, ∃ v ∈ restL, trip v = t ∧ pairD v u ≠ 1 ∧ pairD v u ≠ -1 := by
  decide +kernel

/-- The tower's fifth wire (`Space.frame_five`'s first wire), at right angles to `F_v0`. -/
def w5 : V := ![-2, -1, -2, -2, -1, 0, 0, 0]

/-- For the tower's sixteen the doubled value along the fifth wire is minus the product of the four. -/
theorem up_fifth_wire :
    pairD w5 w5 = 4 ∧ (∀ u ∈ F_v0, pairD w5 u = 0) ∧
    ∀ v ∈ restL, trip v = (1, 0, 0) → pairD v w5 = - (dpat F_v0 v).prod := by
  decide +kernel

/-- The charges of the four doubled wires of `F_v0`: electric (reading A, three times), hypercharge
A (six times), hypercharge B (six times), weak (twice the isospin), as the linear forms of
`ChargeAbove` on the doubled wire. (The wire itself gets half of each.) -/
def wireCharges (u : V) : List ℤ :=
  [Physics.Tick.ChargeAbove.elecAVec ⬝ᵥ u, Physics.Tick.ChargeAbove.hypAVec ⬝ᵥ u, Physics.Tick.ChargeAbove.hypBVec ⬝ᵥ u,
    Physics.Tick.ChargeAbove.weakVec ⬝ᵥ u]

theorem wire_charges :
    F_v0.map wireCharges = [[0, -6, 0, 2], [6, 6, 0, 2], [-2, -4, -10, 0], [-2, -4, -10, 0]] := by
  decide +kernel

/-- Every root of the first leftover (hypercharge read as `hyperY`) has hypercharge A and weak
charge nought. -/
theorem leftoverA_zero {r : V} (h : r ∈ Physics.E8.Roof.Leftover) :
    Physics.Tick.ChargeAbove.hypAVec ⬝ᵥ r = 0 ∧ Physics.Tick.ChargeAbove.weakVec ⬝ᵥ r = 0 := by
  obtain ⟨-, -, -, h1, h2⟩ := h
  refine ⟨?_, ?_⟩
  · rw [Physics.Tick.ChargeAbove.hypAVec_eq, h2]; simp
  · rw [Physics.Tick.ChargeAbove.weakVec_eq]; exact h1

/-- Every root of the second leftover (hypercharge read as the ceiling of node 4) has weak charge
nought and nought on node 4. -/
theorem leftoverB_zero {r : V} (h : r ∈ Physics.E8.Roof.LeftoverCeil) :
    Physics.Tick.ChargeAbove.weakVec ⬝ᵥ r = 0 ∧ r 3 = 0 := by
  obtain ⟨-, -, -, h1, h2⟩ := h
  exact ⟨by rw [Physics.Tick.ChargeAbove.weakVec_eq]; exact h1, h2⟩

/-- **How this sits with CRY-038.** Each wire of `F_v0` is charged: reading A, hypercharge is not
nought on any of the four (so none is in the span of the roots the forces leave alone, which all have
nought hypercharge); reading B, each has weak charge or node 4 not nought, and those roots all have
both nought. So CRY-038's room does not contain the wires. -/
theorem wire_outside_room :
    (∀ u ∈ F_v0, Physics.Tick.ChargeAbove.hypAVec ⬝ᵥ u ≠ 0) ∧
    (∀ u ∈ F_v0, Physics.Tick.ChargeAbove.weakVec ⬝ᵥ u ≠ 0 ∨ u 3 ≠ 0) := by
  decide +kernel

/-! ## §3 The two halves of a copy; block and hand -/

/-- The hand: for each frame, the product of the four doubled values for the blocks 0, 1, 2. -/
def handTab : List (List V × List ℤ) :=
  [(F_v0, [0, 1, -1]), (F_v1, [1, 0, -1]), (F_v2, [-1, 1, 0]),
   (S_v0, [0, -1, 1]), (S_v1, [-1, 0, 1]), (S_v2, [-1, 1, 0])]

/-- **(3) In each of the six frames the block is the hand.** The product of the four doubled values is
`+1` or `-1` on a spinor block (the two spinor blocks get opposite values) and 0 on the vector block,
so it names the block. -/
theorem hand_table :
    ∀ s ∈ handTab, ∀ c < 3, ∀ v ∈ restL, fpat v ∈ Pc c → (dpat s.1 v).prod = s.2.getD c 0 := by
  decide +kernel

/-- The two halves of a copy along the first four (frame `F_v0`): hand `+1` in block 1, `-1` in
block 2, each running through its eight patterns. -/
theorem halves_first_hand :
    ∀ t ∈ eight,
      (∀ v ∈ restL, trip v = t → fpat v ∈ Pc 1 → (dpat F_v0 v).prod = 1) ∧
      (∀ v ∈ restL, trip v = t → fpat v ∈ Pc 2 → (dpat F_v0 v).prod = -1) := by
  decide +kernel

theorem halves_first_runs :
    ∀ t ∈ eight,
      (∀ p ∈ spinP, ∃ v ∈ restL, trip v = t ∧ fpat v ∈ Pc 1 ∧ dpat F_v0 v = p) ∧
      (∀ p ∈ spinM, ∃ v ∈ restL, trip v = t ∧ fpat v ∈ Pc 2 ∧ dpat F_v0 v = p) := by
  decide +kernel

/-- For each copy of the sixteen (in the order of `Families.eight`): the doubled values along the
second four's frame `S_v0` of its block-1 half and of its block-2 half. DATA (the calculator
`tower/`), every use is a finite check below. -/
def rowS : List (Trip × List ℤ × List ℤ) :=
  [((1, 0, 0), [1, 1, 1, -1], [-1, 1, 1, -1]),
   ((-1, 0, 0), [-1, -1, -1, 1], [1, -1, -1, 1]),
   ((1, 1, 0), [1, 1, -1, 1], [-1, 1, -1, 1]),
   ((-1, -1, 0), [-1, -1, 1, -1], [1, -1, 1, -1]),
   ((1, 1, 1), [1, -1, 1, 1], [-1, -1, 1, 1]),
   ((-1, -1, -1), [-1, 1, -1, -1], [1, 1, -1, -1]),
   ((-3, -2, -1), [1, -1, -1, -1], [-1, -1, -1, -1]),
   ((3, 2, 1), [-1, 1, 1, 1], [1, 1, 1, 1])]

/-- **(3) Along the second four the two halves are one pattern each, and differ in one wire.** For
each copy: all 8 roots of its block-1 half have the same doubled values `q1` along `S_v0`, all 8 of
its block-2 half the same `q2`; `q1` and `q2` differ only in the first wire, where the sign flips;
the eight copies use the eight different sign triples on the other three wires; and no root of a copy
is in block 0. -/
theorem halves_second :
    rowS.map (·.1) = eight ∧
    (∀ p ∈ rowS, ∀ v ∈ restL, trip v = p.1 →
      (fpat v ∈ Pc 1 → dpat S_v0 v = p.2.1) ∧ (fpat v ∈ Pc 2 → dpat S_v0 v = p.2.2) ∧
        fpat v ∉ Pc 0) ∧
    (∀ p ∈ rowS, p.2.1.headD 0 = -(p.2.2.headD 0) ∧ p.2.1.headD 0 ≠ 0 ∧ p.2.1.tail = p.2.2.tail) ∧
    (rowS.map fun p => p.2.1.tail).Nodup := by
  decide +kernel

/-- The product of all eight doubled values, over a matched pair, is one number on both blocks that
are spinors there: `-1` in (`F_v0`, `S_v0`) on blocks 1 and 2; `-1` in (`F_v1`, `S_v1`) on blocks 0
and 2; `+1` in (`F_v2`, `S_v2`) on blocks 0 and 1 (the sign depends on the signs chosen for the
wires, not the equality of the two). -/
theorem eight_hand :
    (∀ v ∈ restL, fpat v ∈ Pc 1 ∨ fpat v ∈ Pc 2 → (dpat F_v0 v).prod * (dpat S_v0 v).prod = -1) ∧
    (∀ v ∈ restL, fpat v ∈ Pc 0 ∨ fpat v ∈ Pc 2 → (dpat F_v1 v).prod * (dpat S_v1 v).prod = -1) ∧
    (∀ v ∈ restL, fpat v ∈ Pc 0 ∨ fpat v ∈ Pc 1 → (dpat F_v2 v).prod * (dpat S_v2 v).prod = 1) := by
  decide +kernel

/-! ## §4 Mirrors -/

/-- **A mirror changes the doubled values by minus `(v, r)` times those of `r`.** For any frame. -/
theorem dpat_mir (fr : List V) (r v : V) :
    dpat fr (mir r v) = List.zipWith (fun a b => a - pairD v r * b) (dpat fr v) (dpat fr r) := by
  unfold dpat
  induction fr with
  | nil => rfl
  | cons u t ih => simp [pairD_mir]

/-- Exchange the values in places `i` and `j`, times `s`. -/
def swapNeg (i j : ℕ) (s : ℤ) (d : List ℤ) : List ℤ :=
  d.mapIdx fun k x => if k = i then s * d.getD j 0 else if k = j then s * d.getD i 0 else x

/-- `d'` is `d`, or `d` with two places exchanged, or exchanged and both signs flipped. -/
def isSwap (d d' : List ℤ) : Bool :=
  d == d' || (List.range 4).any fun i => (List.range 4).any fun j =>
    decide (i < j) && (d' == swapNeg i j 1 d || d' == swapNeg i j (-1) d)

/-- The 24 doubled-value patterns of the three sets together. -/
def P24 : List (List ℤ) := vecL ++ spinP ++ spinM

theorem P24_sub : (∀ p ∈ vecL, p ∈ P24) ∧ (∀ p ∈ spinP, p ∈ P24) ∧ (∀ p ∈ spinM, p ∈ P24) := by
  refine ⟨fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩ <;> simp [P24, hp]

/-- Every root of the 192 has its doubled values along a frame in the 24 patterns (read off the
three `BlockPat`s of that frame). -/
theorem all_in_P24 {fr : List V} {L0 L1 L2 : List (List ℤ)} (h0 : BlockPat fr 0 L0)
    (h1 : BlockPat fr 1 L1) (h2 : BlockPat fr 2 L2) (s0 : ∀ p ∈ L0, p ∈ P24)
    (s1 : ∀ p ∈ L1, p ∈ P24) (s2 : ∀ p ∈ L2, p ∈ P24) : ∀ v ∈ restL, dpat fr v ∈ P24 := by
  intro v hv
  rcases cls_cover v hv with h | h | h
  · exact s0 _ (h0.1 v hv h)
  · exact s1 _ (h1.1 v hv h)
  · exact s2 _ (h2.1 v hv h)

/-- The doubled values after the mirror in `r`, from those of `v` and of `r`: each value moves by
minus `(v, r)` times the value of `r`, and `(v, r)` is a quarter of the dot product of the two
patterns (`pairD_four`). -/
def dmirP (p q : List ℤ) : List ℤ := List.zipWith (fun x y => x - (dot4 q p / 4) * y) p q

/-- A root `r` in the span of four wires: four times `r` is the sum of its doubled values times the
wires. Then four times any pairing with `r` is the dot product of the doubled values. -/
theorem pairD_four {u0 u1 u2 u3 r : V}
    (h : (4 : ℤ) • r = pairD r u0 • u0 + pairD r u1 • u1 + pairD r u2 • u2 + pairD r u3 • u3)
    (v : V) :
    4 * pairD v r = pairD r u0 * pairD v u0 + pairD r u1 * pairD v u1 + pairD r u2 * pairD v u2 +
      pairD r u3 * pairD v u3 := by
  have h2 : pair v ((4 : ℤ) • r) =
      pair v (pairD r u0 • u0 + pairD r u1 • u1 + pairD r u2 • u2 + pairD r u3 • u3) := by rw [h]
  simp only [pair_add_right, pair_smul_right] at h2
  simp only [pairD_eq] at h2 ⊢
  linarith

/-- The condition of `pairD_four` for every root of a list `G`, for the frame `fr`. -/
def spanChk (fr G : List V) : Bool :=
  G.all fun r => decide ((4 : ℤ) • r = pairD r (fr.getD 0 0) • fr.getD 0 0 +
    pairD r (fr.getD 1 0) • fr.getD 1 0 + pairD r (fr.getD 2 0) • fr.getD 2 0 +
    pairD r (fr.getD 3 0) • fr.getD 3 0)

/-- **A mirror acts on the doubled values by `dmirP`** (for any vector `v`, any frame of four wires,
any root `r` in their span). -/
theorem mir_pat (fr : List V) (hl : fr.length = 4) (r v : V)
    (h : (4 : ℤ) • r = pairD r (fr.getD 0 0) • fr.getD 0 0 + pairD r (fr.getD 1 0) • fr.getD 1 0 +
      pairD r (fr.getD 2 0) • fr.getD 2 0 + pairD r (fr.getD 3 0) • fr.getD 3 0) :
    dpat fr (mir r v) = dmirP (dpat fr v) (dpat fr r) := by
  match fr, hl with
  | [u0, u1, u2, u3], _ =>
    simp only [List.getD_eq_getElem?_getD] at h
    simp at h
    have h4 := pairD_four h v
    have hd : dot4 (dpat [u0, u1, u2, u3] r) (dpat [u0, u1, u2, u3] v) = 4 * pairD v r := by
      simp only [dot4, dpat, List.map_cons, List.map_nil, List.getD_eq_getElem?_getD]
      simp
      linarith
    have h5 : (4 * pairD v r) / 4 = pairD v r := by omega
    rw [dpat_mir, dmirP, hd, h5]

/-- The three wires-frames' patterns: the mirror step as a statement about patterns alone. -/
theorem swap_of_frame {fr G : List V} (hl : fr.length = 4) (hP : ∀ v ∈ restL, dpat fr v ∈ P24)
    (hspan : spanChk fr G = true)
    (hsw : ∀ p ∈ P24, ∀ r ∈ G, isSwap p (dmirP p (dpat fr r)) = true) :
    ∀ r ∈ G, ∀ v ∈ restL, isSwap (dpat fr v) (dpat fr (mir r v)) = true := by
  intro r hr v hv
  have h := of_decide_eq_true ((List.all_eq_true.1 hspan) r hr)
  rw [mir_pat fr hl r v h]
  exact hsw _ (hP v hv) r hr

theorem hand_of_frame {fr G : List V} (hl : fr.length = 4) (hP : ∀ v ∈ restL, dpat fr v ∈ P24)
    (hspan : spanChk fr G = true)
    (hsw : ∀ p ∈ P24, ∀ r ∈ G, (dmirP p (dpat fr r)).prod = p.prod) :
    ∀ r ∈ G, ∀ v ∈ restL, (dpat fr (mir r v)).prod = (dpat fr v).prod := by
  intro r hr v hv
  have h := of_decide_eq_true ((List.all_eq_true.1 hspan) r hr)
  rw [mir_pat fr hl r v h]
  exact hsw _ (hP v hv) r hr

theorem frames_in_P24 :
    (∀ v ∈ restL, dpat F_v0 v ∈ P24) ∧ (∀ v ∈ restL, dpat F_v1 v ∈ P24) ∧
    (∀ v ∈ restL, dpat F_v2 v ∈ P24) ∧ (∀ v ∈ restL, dpat S_v0 v ∈ P24) ∧
    (∀ v ∈ restL, dpat S_v1 v ∈ P24) ∧ (∀ v ∈ restL, dpat S_v2 v ∈ P24) := by
  obtain ⟨⟨a0, a1, a2⟩, ⟨b0, b1, b2⟩, ⟨c0, c1, c2⟩, ⟨d0, d1, d2⟩, ⟨e0, e1, e2⟩, ⟨f0, f1, f2⟩⟩ :=
    blocks_in_frames
  obtain ⟨sv, sp, sm⟩ := P24_sub
  exact ⟨all_in_P24 a0 a1 a2 sv sp sm, all_in_P24 b0 b1 b2 sp sv sm,
    all_in_P24 c0 c1 c2 sm sp sv, all_in_P24 d0 d1 d2 sv sm sp,
    all_in_P24 e0 e1 e2 sm sv sp, all_in_P24 f0 f1 f2 sm sp sv⟩

theorem frames_span :
    spanChk F_v0 first4L = true ∧ spanChk F_v1 first4L = true ∧ spanChk F_v2 first4L = true ∧
    spanChk S_v0 blindD = true ∧ spanChk S_v1 blindD = true ∧ spanChk S_v2 blindD = true := by
  decide +kernel

theorem pattern_swaps :
    (∀ fr ∈ [F_v0, F_v1, F_v2], ∀ p ∈ P24, ∀ r ∈ first4L, isSwap p (dmirP p (dpat fr r)) = true) ∧
    (∀ fr ∈ [S_v0, S_v1, S_v2], ∀ p ∈ P24, ∀ r ∈ blindD, isSwap p (dmirP p (dpat fr r)) = true) ∧
    (∀ fr ∈ [F_v0, F_v1, F_v2], ∀ p ∈ P24, ∀ r ∈ first4L, (dmirP p (dpat fr r)).prod = p.prod) ∧
    (∀ fr ∈ [S_v0, S_v1, S_v2], ∀ p ∈ P24, ∀ r ∈ blindD, (dmirP p (dpat fr r)).prod = p.prod) := by
  decide +kernel

/-- **(4) A mirror in a root of a four flips none or two signs.** For every root of the 192, every
root `r` of the first four and each of the first four's three frames, the doubled values after the
mirror are the old ones, or with two places exchanged, or with two exchanged and both flipped (never
one flipped alone); the same for the second four's roots and frames. Proof: a mirror moves the
values by `dmirP` (`mir_pat`, for any vector), and the 24 patterns times the 24 roots of a four are
checked. -/
theorem mirror_swaps :
    (∀ r ∈ first4L, ∀ v ∈ restL, isSwap (dpat F_v0 v) (dpat F_v0 (mir r v)) = true) ∧
    (∀ r ∈ first4L, ∀ v ∈ restL, isSwap (dpat F_v1 v) (dpat F_v1 (mir r v)) = true) ∧
    (∀ r ∈ first4L, ∀ v ∈ restL, isSwap (dpat F_v2 v) (dpat F_v2 (mir r v)) = true) ∧
    (∀ r ∈ blindD, ∀ v ∈ restL, isSwap (dpat S_v0 v) (dpat S_v0 (mir r v)) = true) ∧
    (∀ r ∈ blindD, ∀ v ∈ restL, isSwap (dpat S_v1 v) (dpat S_v1 (mir r v)) = true) ∧
    (∀ r ∈ blindD, ∀ v ∈ restL, isSwap (dpat S_v2 v) (dpat S_v2 (mir r v)) = true) := by
  obtain ⟨p0, p1, p2, p3, p4, p5⟩ := frames_in_P24
  obtain ⟨s0, s1, s2, s3, s4, s5⟩ := frames_span
  obtain ⟨w1, w2, -, -⟩ := pattern_swaps
  exact ⟨swap_of_frame (by decide) p0 s0 (w1 F_v0 (by simp)),
    swap_of_frame (by decide) p1 s1 (w1 F_v1 (by simp)),
    swap_of_frame (by decide) p2 s2 (w1 F_v2 (by simp)),
    swap_of_frame (by decide) p3 s3 (w2 S_v0 (by simp)),
    swap_of_frame (by decide) p4 s4 (w2 S_v1 (by simp)),
    swap_of_frame (by decide) p5 s5 (w2 S_v2 (by simp))⟩

/-- So a mirror of a four never changes the hand (product of the four signs) along that four. -/
theorem mirror_hand :
    (∀ r ∈ first4L, ∀ v ∈ restL, (dpat F_v0 (mir r v)).prod = (dpat F_v0 v).prod) ∧
    (∀ r ∈ first4L, ∀ v ∈ restL, (dpat F_v1 (mir r v)).prod = (dpat F_v1 v).prod) ∧
    (∀ r ∈ first4L, ∀ v ∈ restL, (dpat F_v2 (mir r v)).prod = (dpat F_v2 v).prod) ∧
    (∀ r ∈ blindD, ∀ v ∈ restL, (dpat S_v0 (mir r v)).prod = (dpat S_v0 v).prod) ∧
    (∀ r ∈ blindD, ∀ v ∈ restL, (dpat S_v1 (mir r v)).prod = (dpat S_v1 v).prod) ∧
    (∀ r ∈ blindD, ∀ v ∈ restL, (dpat S_v2 (mir r v)).prod = (dpat S_v2 v).prod) := by
  obtain ⟨p0, p1, p2, p3, p4, p5⟩ := frames_in_P24
  obtain ⟨s0, s1, s2, s3, s4, s5⟩ := frames_span
  obtain ⟨-, -, w1, w2⟩ := pattern_swaps
  exact ⟨hand_of_frame (by decide) p0 s0 (w1 F_v0 (by simp)),
    hand_of_frame (by decide) p1 s1 (w1 F_v1 (by simp)),
    hand_of_frame (by decide) p2 s2 (w1 F_v2 (by simp)),
    hand_of_frame (by decide) p3 s3 (w2 S_v0 (by simp)),
    hand_of_frame (by decide) p4 s4 (w2 S_v1 (by simp)),
    hand_of_frame (by decide) p5 s5 (w2 S_v2 (by simp))⟩

/-- The two fours' wires are at right angles: every root of the second four pairs to nought with
every wire of the first four's frames, and conversely. -/
theorem fours_orthogonal :
    (∀ r ∈ blindD, ∀ u ∈ F_v0 ++ F_v1 ++ F_v2, pairD r u = 0) ∧
    (∀ r ∈ first4L, ∀ u ∈ S_v0 ++ S_v1 ++ S_v2, pairD r u = 0) := by
  decide +kernel

/-- **A mirror of one four leaves the doubled values along the other four alone** (for every vector). -/
theorem mirror_other_four :
    (∀ r ∈ blindD, ∀ v : V, ∀ u ∈ F_v0 ++ F_v1 ++ F_v2, pairD (mir r v) u = pairD v u) ∧
    (∀ r ∈ first4L, ∀ v : V, ∀ u ∈ S_v0 ++ S_v1 ++ S_v2, pairD (mir r v) u = pairD v u) := by
  refine ⟨fun r hr v u hu => ?_, fun r hr v u hu => ?_⟩
  · rw [pairD_mir, fours_orthogonal.1 r hr u hu]; ring
  · rw [pairD_mir, fours_orthogonal.2 r hr u hu]; ring

/-- The place rule's root (`RoofIsThePlace.rho`, restated; a forbidden import). -/
def rho : V := ![1, 3, 3, 5, 4, 3, 2, 1]

/-- `rho` is a root of E8 outside both fours, in block 1. -/
theorem rho_facts : rho ∈ restL ∧ fpat rho ∈ Pc 1 ∧ pairD rho rho = 2 := by
  decide +kernel

/-- The doubled values of `rho` along the frames of the first four. -/
theorem dpat_rho :
    dpat F_v0 rho = [1, 1, 1, 1] ∧ dpat F_v1 rho = [0, 0, 0, 2] ∧ dpat F_v2 rho = [1, 1, 1, 1] := by
  decide +kernel

/-- Which block a root is in: 0, 1, 2 for the three blocks, 3 for a root of one of the fours. -/
def blockOf (v : V) : ℕ :=
  if v 0 = 0 ∧ v 5 = 0 ∧ v 6 = 0 ∧ v 7 = 0 then 3
  else if first4L.all (fun r => pairD v r == 0) then 3
  else if fpat v ∈ Pc 0 then 0 else if fpat v ∈ Pc 1 then 1 else 2

theorem blockOf_cls :
    ∀ v ∈ restL, ∀ c < 3, (blockOf v = c ↔ fpat v ∈ Pc c) := by
  decide +kernel

/-- **(4) The place rule's mirror in `rho` against the blocks.** On the 240 roots (row: block of `v`,
0, 1, 2 or a four as 3; column: block of its mirror image): block 0: 32 stay, 32 go to block 2;
block 1: 40 stay, 24 go into the fours; block 2: 32 go to block 0, 32 stay; the fours: 24 stay, 24
go to block 1. It exchanges blocks 0 and 2 by half and is no map of blocks onto blocks. -/
theorem rho_blocks :
    (List.range 4).map (fun c => (List.range 4).map fun c' =>
      ((rl.map fun v => (blockOf v, blockOf (mir rho v))).filter fun p => p == (c, c')).length) =
    [[32, 0, 32, 0], [0, 40, 0, 24], [32, 0, 32, 0], [0, 24, 0, 24]] := by
  decide +kernel

/-- What stays in a spinor block under the mirror in `rho` keeps its hand along `F_v0`. -/
theorem rho_hand :
    ∀ v ∈ restL, (blockOf v = 1 ∨ blockOf v = 2) → blockOf (mir rho v) = blockOf v →
      (dpat F_v0 (mir rho v)).prod = (dpat F_v0 v).prod := by
  decide +kernel

end Physics.Particles.SpinInTheBlocks
