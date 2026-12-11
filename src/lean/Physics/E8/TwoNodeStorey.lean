import Physics.E8.FirstFiveStoreys
import Physics.E8.Roof

/-!
# Space tests part two: spin (S5), the closing node's mirror (S2), the closure (S6)

**Records:** CRY-022, CRY-037, CRY-038
**Shows:**
- S5, spin as a direction of the leftover under which all sixteen are halves.**
- `Sixteen` has 16 roots (`sixteen_card`, from `Ground.slab_up_card`).
- Root directions (`rootdirs_A`, `rootdirs_B`, finite checks over the 20 roots of each leftover, 16 pairings each): in reading A exactly six of the 20 leftover roots (three up to sign: node 7, node 7 + node 8, and the closing root + node 7 + node 8) pair to ±1 with ALL sixteen; in reading B exactly four (two up to sign:.
- ... but always on the SAME side (`S5_A`, `S5_B`): for ANY real direction `d` in the span of the leftover (not only roots; both readings), if all sixteen pair to ±1 with `d`, they pair to the SAME ε = ±1 with it.
- So what is true: a direction under which all sixteen are halves EXISTS (node 7), but then they are all the same half: each has its partner `r + node 7` outside the sixteen (`partner_outside`), in the slab above. That is the plain fact that the sixteen all have ceiling 1 on node 6 and node 7 sees node 6.
**Does not show:**
- E8 and its node order (as `Ground`): the form `pair v w = v ⬝ E8 w` in simple-root coordinates, in which a root has square 2 and two roots pair to 0, ±1 or (equal or opposite) ±2.
- "The sixteen" = `Sixteen := Ground.SlabAt 5 1`: the roots of storey 6 with ceiling `+1` (the coefficient on node 6 is 1). the model's reading ("a generation") is put in by that name only.
- "The leftover" = `Roof.Leftover` (hypercharge read as the direction of storey 4 blind to nodes 1, 2, 3; reading A) and `Roof.LeftoverCeil` (hypercharge read as the coefficient on node 4; reading B). Both are `Roof`'s put-ins, with their own status words (our reading).
- "Halves": a direction `d` has a root `r` as a half when `pair d r = ±1`. `pair` here is the form of the diagram, so the normalisation is the form's units: a root pairs ±1 or 0 with a root that is not its own plus or minus.
**Rests on:** none (mathematics only)
-/

namespace Physics.E8.TwoNodeStorey

open Physics.E8.Storeys Matrix
open Physics.E8.Roof (node closing Leftover LeftoverCeil chainRoots leftover_is_A4
  leftoverCeil_is_A4 node_isRoot)

/-! ## The objects of S5 -/

/-- The diagram's form on root coefficients (the one of `Space`). -/
abbrev pair := Physics.E8.FirstFiveStoreys.pair

theorem roof_pair_eq (v w : Fin 8 → ℤ) : Physics.E8.Roof.pair v w = pair v w := rfl

/-- **Put in** (name only): the sixteen, the roots of storey 6 with ceiling +1 (slab 6 at +1). -/
def Sixteen : Set (Fin 8 → ℤ) := Physics.E8.Ground.SlabAt 5 1

/-- The sixteen as a list: the roots with coefficient 1 on node 6 and nought on nodes 7 and 8. -/
def sixteenL : List (Fin 8 → ℤ) :=
  (rootList (k := 8) P8).filter fun v => decide (v 5 = 1 ∧ v 6 = 0 ∧ v 7 = 0)

theorem mem_sixteenL (v : Fin 8 → ℤ) : v ∈ sixteenL ↔ v ∈ Sixteen := by
  simp only [sixteenL, List.mem_filter, decide_eq_true_eq, Sixteen,
    Physics.E8.Ground.SlabAt, Set.mem_setOf_eq, ← cert8.mem_rootList]
  constructor
  · rintro ⟨hv, h5, h6, h7⟩
    refine ⟨hv, fun j hj => ?_, h5⟩
    have hj' : (6 : ℕ) ≤ (j : ℕ) := hj
    fin_cases j <;> simp_all
  · rintro ⟨hv, h, h5⟩
    exact ⟨hv, h5, h 6 (by decide), h 7 (by decide)⟩

/-- There are sixteen of them (`Ground.slab_up_card`). -/
theorem sixteen_card : Sixteen.ncard = 16 := by
  have := (Physics.E8.Ground.slab_up_card 5).1
  simpa [Sixteen] using this

/-! ### Real directions and their pairing with a root -/

/-- An integer vector read as a real one. -/
def castV (v : Fin 8 → ℤ) : Fin 8 → ℝ := fun i => (v i : ℝ)

/-- The pairing of a real direction `d` with a root `r`: `d ⬝ E8 r`. -/
def pairR (d : Fin 8 → ℝ) (r : Fin 8 → ℤ) : ℝ := d ⬝ᵥ castV (E8 *ᵥ r)

theorem pairR_castV (v r : Fin 8 → ℤ) : pairR (castV v) r = (pair v r : ℝ) := by
  simp [pairR, castV, pair, Physics.E8.FirstFiveStoreys.pair, dotProduct]

theorem pairR_add (a b : Fin 8 → ℝ) (r : Fin 8 → ℤ) : pairR (a + b) r = pairR a r + pairR b r := by
  simp [pairR, add_dotProduct]

theorem pairR_smul (c : ℝ) (a : Fin 8 → ℝ) (r : Fin 8 → ℤ) : pairR (c • a) r = c * pairR a r := by
  simp [pairR, smul_dotProduct]

/-- The real span of a set of integer vectors. -/
def LSpan (S : Set (Fin 8 → ℤ)) : Submodule ℝ (Fin 8 → ℝ) := Submodule.span ℝ (castV '' S)

/-- Reading A's four generating roots of the leftover: nodes 6, 7, 8 and the closing node. -/
def bA : Fin 4 → (Fin 8 → ℤ) := ![node 5, node 6, node 7, closing]

/-- Reading B's four generating roots of the leftover: nodes 5, 6, 7, 8. -/
def bB : Fin 4 → (Fin 8 → ℤ) := ![node 4, node 5, node 6, node 7]

theorem castV_comb (a0 a1 a2 a3 : ℤ) (p0 p1 p2 p3 : Fin 8 → ℤ) :
    castV (a0 • p0 + a1 • p1 + a2 • p2 + a3 • p3) =
      (a0 : ℝ) • castV p0 + (a1 : ℝ) • castV p1 + (a2 : ℝ) • castV p2 + (a3 : ℝ) • castV p3 := by
  ext i; simp [castV]

theorem combA : ∀ l ∈ chainRoots [node 5, node 6, node 7, closing],
    ∃ a0 ∈ [(-1 : ℤ), 0, 1], ∃ a1 ∈ [(-1 : ℤ), 0, 1], ∃ a2 ∈ [(-1 : ℤ), 0, 1],
      ∃ a3 ∈ [(-1 : ℤ), 0, 1], l = a0 • node 5 + a1 • node 6 + a2 • node 7 + a3 • closing := by
  decide +kernel

theorem combB : ∀ l ∈ chainRoots [node 4, node 5, node 6, node 7],
    ∃ a0 ∈ [(-1 : ℤ), 0, 1], ∃ a1 ∈ [(-1 : ℤ), 0, 1], ∃ a2 ∈ [(-1 : ℤ), 0, 1],
      ∃ a3 ∈ [(-1 : ℤ), 0, 1], l = a0 • node 4 + a1 • node 5 + a2 • node 6 + a3 • node 7 := by
  decide +kernel

theorem castV_mem_span {b : Fin 4 → (Fin 8 → ℤ)} {l : Fin 8 → ℤ} {a0 a1 a2 a3 : ℤ}
    (h : l = a0 • b 0 + a1 • b 1 + a2 • b 2 + a3 • b 3) :
    castV l ∈ Submodule.span ℝ (Set.range fun k => castV (b k)) := by
  rw [h, castV_comb]
  refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_ <;>
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

theorem leftoverA_in_span :
    LSpan Leftover ≤ Submodule.span ℝ (Set.range fun k => castV (bA k)) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨l, hl, rfl⟩
  obtain ⟨hv, c1, c2, c3, c4⟩ := hl
  have hmem := cert8.mem_rootList.1 hv
  have := (leftover_is_A4 l hmem).1 ⟨c1, c2, c3, c4⟩
  obtain ⟨a0, -, a1, -, a2, -, a3, -, h⟩ := combA l this
  exact castV_mem_span (b := bA) h

theorem leftoverB_in_span :
    LSpan LeftoverCeil ≤ Submodule.span ℝ (Set.range fun k => castV (bB k)) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨l, hl, rfl⟩
  obtain ⟨hv, c1, c2, c3, c4⟩ := hl
  have hmem := cert8.mem_rootList.1 hv
  have := (leftoverCeil_is_A4 l hmem).1 ⟨c1, c2, c3, c4⟩
  obtain ⟨a0, -, a1, -, a2, -, a3, -, h⟩ := combB l this
  exact castV_mem_span (b := bB) h

/-- A direction in the span of four vectors is a real combination of them. -/
theorem mem_span_four {b : Fin 4 → (Fin 8 → ℤ)} {d : Fin 8 → ℝ}
    (hd : d ∈ Submodule.span ℝ (Set.range fun k => castV (b k))) :
    ∃ c0 c1 c2 c3 : ℝ, d = c0 • castV (b 0) + c1 • castV (b 1) + c2 • castV (b 2) +
      c3 • castV (b 3) := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hd
  refine ⟨c 0, c 1, c 2, c 3, ?_⟩
  rw [← hc, Fin.sum_univ_four]

/-! ### The sixteen's pairings are affine in a few coefficients (finite checks) -/

theorem rowsA : ∀ r ∈ sixteenL, ∀ k : Fin 4,
    pair (bA k) r = pair (bA k) (node 5) + r 4 * pair (bA k) (node 4) := by
  decide +kernel

theorem rowsB : ∀ r ∈ sixteenL, ∀ k : Fin 4,
    pair (bB k) r = pair (bB k) (node 5) + r 3 * pair (bB k) (node 3) +
      r 4 * pair (bB k) (node 4) := by
  decide +kernel

theorem affineA (d : Fin 8 → ℝ) (hd : d ∈ LSpan Leftover) (r : Fin 8 → ℤ) (hr : r ∈ Sixteen) :
    pairR d r = pairR d (node 5) + (r 4 : ℝ) * pairR d (node 4) := by
  obtain ⟨c0, c1, c2, c3, rfl⟩ := mem_span_four (leftoverA_in_span hd)
  have hr' := (mem_sixteenL r).2 hr
  have e0 := rowsA r hr' 0
  have e1 := rowsA r hr' 1
  have e2 := rowsA r hr' 2
  have e3 := rowsA r hr' 3
  simp only [pairR_add, pairR_smul, pairR_castV]
  have f0 : (pair (bA 0) r : ℝ) = pair (bA 0) (node 5) + r 4 * pair (bA 0) (node 4) := by
    exact_mod_cast e0
  have f1 : (pair (bA 1) r : ℝ) = pair (bA 1) (node 5) + r 4 * pair (bA 1) (node 4) := by
    exact_mod_cast e1
  have f2 : (pair (bA 2) r : ℝ) = pair (bA 2) (node 5) + r 4 * pair (bA 2) (node 4) := by
    exact_mod_cast e2
  have f3 : (pair (bA 3) r : ℝ) = pair (bA 3) (node 5) + r 4 * pair (bA 3) (node 4) := by
    exact_mod_cast e3
  rw [f0, f1, f2, f3]
  ring

theorem affineB (d : Fin 8 → ℝ) (hd : d ∈ LSpan LeftoverCeil) (r : Fin 8 → ℤ) (hr : r ∈ Sixteen) :
    pairR d r = pairR d (node 5) + (r 3 : ℝ) * pairR d (node 3) + (r 4 : ℝ) * pairR d (node 4) := by
  obtain ⟨c0, c1, c2, c3, rfl⟩ := mem_span_four (leftoverB_in_span hd)
  have hr' := (mem_sixteenL r).2 hr
  have e0 := rowsB r hr' 0
  have e1 := rowsB r hr' 1
  have e2 := rowsB r hr' 2
  have e3 := rowsB r hr' 3
  simp only [pairR_add, pairR_smul, pairR_castV]
  have f0 : (pair (bB 0) r : ℝ) = pair (bB 0) (node 5) + r 3 * pair (bB 0) (node 3) +
      r 4 * pair (bB 0) (node 4) := by exact_mod_cast e0
  have f1 : (pair (bB 1) r : ℝ) = pair (bB 1) (node 5) + r 3 * pair (bB 1) (node 3) +
      r 4 * pair (bB 1) (node 4) := by exact_mod_cast e1
  have f2 : (pair (bB 2) r : ℝ) = pair (bB 2) (node 5) + r 3 * pair (bB 2) (node 3) +
      r 4 * pair (bB 2) (node 4) := by exact_mod_cast e2
  have f3 : (pair (bB 3) r : ℝ) = pair (bB 3) (node 5) + r 3 * pair (bB 3) (node 3) +
      r 4 * pair (bB 3) (node 4) := by exact_mod_cast e3
  rw [f0, f1, f2, f3]
  ring

/-! ### Six witnesses among the sixteen -/

/-- Six of the sixteen, with (coefficient of node 4, coefficient of node 5) = (0,0), (0,1), (1,1),
(2,1), (2,2), (3,2). -/
def w1 : Fin 8 → ℤ := ![0, 0, 0, 0, 0, 1, 0, 0]
def w2 : Fin 8 → ℤ := ![0, 0, 0, 0, 1, 1, 0, 0]
def w3 : Fin 8 → ℤ := ![0, 0, 0, 1, 1, 1, 0, 0]
def w4 : Fin 8 → ℤ := ![0, 1, 1, 2, 1, 1, 0, 0]
def w5 : Fin 8 → ℤ := ![0, 1, 1, 2, 2, 1, 0, 0]
def w6 : Fin 8 → ℤ := ![1, 1, 2, 3, 2, 1, 0, 0]

theorem witnesses : w1 ∈ Sixteen ∧ w2 ∈ Sixteen ∧ w3 ∈ Sixteen ∧ w4 ∈ Sixteen ∧ w5 ∈ Sixteen ∧
    w6 ∈ Sixteen := by
  have key : w1 ∈ sixteenL ∧ w2 ∈ sixteenL ∧ w3 ∈ sixteenL ∧ w4 ∈ sixteenL ∧ w5 ∈ sixteenL ∧
      w6 ∈ sixteenL := by decide +kernel
  exact ⟨(mem_sixteenL _).1 key.1, (mem_sixteenL _).1 key.2.1, (mem_sixteenL _).1 key.2.2.1,
    (mem_sixteenL _).1 key.2.2.2.1, (mem_sixteenL _).1 key.2.2.2.2.1,
    (mem_sixteenL _).1 key.2.2.2.2.2⟩

/-- Three numbers each ±1 in arithmetic progression are equal. -/
theorem ap3 {x y z : ℝ} (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) (hz : z = 1 ∨ z = -1)
    (h : x + z = 2 * y) : x = y ∧ y = z := by
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> rcases hz with hz | hz <;>
    (constructor <;> linarith)

/-! ### S5 for every direction of the leftover -/

/-- **S5, reading A, all real directions of the leftover.** If all sixteen pair to ±1 with `d`, they
pair to the same ε = ±1. -/
theorem S5_A (d : Fin 8 → ℝ) (hd : d ∈ LSpan Leftover)
    (h : ∀ r ∈ Sixteen, pairR d r = 1 ∨ pairR d r = -1) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ r ∈ Sixteen, pairR d r = ε := by
  obtain ⟨m1, m2, m3, m4, m5, m6⟩ := witnesses
  have a1 := affineA d hd w1 m1
  have a2 := affineA d hd w2 m2
  have a5 := affineA d hd w5 m5
  have h1 := h w1 m1
  have h2 := h w2 m2
  have h5 := h w5 m5
  have c1 : ((w1 4 : ℤ) : ℝ) = 0 := by rw [show w1 4 = 0 by decide]; norm_num
  have c2 : ((w2 4 : ℤ) : ℝ) = 1 := by rw [show w2 4 = 1 by decide]; norm_num
  have c5 : ((w5 4 : ℤ) : ℝ) = 2 := by rw [show w5 4 = 2 by decide]; norm_num
  rw [c1] at a1
  rw [c2] at a2
  rw [c5] at a5
  rw [a1] at h1
  rw [a2] at h2
  rw [a5] at h5
  have hB : pairR d (node 4) = 0 := by
    have := ap3 h1 h2 h5 (by linarith)
    linarith [this.1, this.2]
  refine ⟨pairR d (node 5), by simpa using h1, fun r hr => ?_⟩
  rw [affineA d hd r hr, hB]; ring

/-- **S5, reading B, all real directions of the leftover.** -/
theorem S5_B (d : Fin 8 → ℝ) (hd : d ∈ LSpan LeftoverCeil)
    (h : ∀ r ∈ Sixteen, pairR d r = 1 ∨ pairR d r = -1) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ r ∈ Sixteen, pairR d r = ε := by
  obtain ⟨m1, m2, m3, m4, m5, m6⟩ := witnesses
  have a1 := affineB d hd w1 m1
  have a2 := affineB d hd w2 m2
  have a3 := affineB d hd w3 m3
  have a4 := affineB d hd w4 m4
  have a5 := affineB d hd w5 m5
  have h1 := h w1 m1
  have h2 := h w2 m2
  have h3 := h w3 m3
  have h4 := h w4 m4
  have h5 := h w5 m5
  have c1 : ((w1 3 : ℤ) : ℝ) = 0 := by rw [show w1 3 = 0 by decide]; norm_num
  have c1' : ((w1 4 : ℤ) : ℝ) = 0 := by rw [show w1 4 = 0 by decide]; norm_num
  have c2 : ((w2 3 : ℤ) : ℝ) = 0 := by rw [show w2 3 = 0 by decide]; norm_num
  have c2' : ((w2 4 : ℤ) : ℝ) = 1 := by rw [show w2 4 = 1 by decide]; norm_num
  have c3 : ((w3 3 : ℤ) : ℝ) = 1 := by rw [show w3 3 = 1 by decide]; norm_num
  have c3' : ((w3 4 : ℤ) : ℝ) = 1 := by rw [show w3 4 = 1 by decide]; norm_num
  have c4 : ((w4 3 : ℤ) : ℝ) = 2 := by rw [show w4 3 = 2 by decide]; norm_num
  have c4' : ((w4 4 : ℤ) : ℝ) = 1 := by rw [show w4 4 = 1 by decide]; norm_num
  have c5 : ((w5 3 : ℤ) : ℝ) = 2 := by rw [show w5 3 = 2 by decide]; norm_num
  have c5' : ((w5 4 : ℤ) : ℝ) = 2 := by rw [show w5 4 = 2 by decide]; norm_num
  rw [c1, c1'] at a1
  rw [c2, c2'] at a2
  rw [c3, c3'] at a3
  rw [c4, c4'] at a4
  rw [c5, c5'] at a5
  rw [a1] at h1
  rw [a2] at h2
  rw [a3] at h3
  rw [a4] at h4
  rw [a5] at h5
  -- points (0,1), (1,1), (2,1) are in progression: the node-4 slope is nought
  have hB : pairR d (node 3) = 0 := by
    have := ap3 h2 h3 h4 (by linarith)
    linarith [this.1, this.2]
  -- then A, A + C, A + 2 C
  have hC : pairR d (node 4) = 0 := by
    have := ap3 h1 h2 h5 (by linarith [hB])
    linarith [this.1, this.2]
  refine ⟨pairR d (node 5), by simpa using h1, fun r hr => ?_⟩
  rw [affineB d hd r hr, hB, hC]; ring

/-- No direction of the leftover splits the sixteen into halves with both signs: if all sixteen
pair to ±1 with `d`, no two of them pair to opposite signs. Both readings. -/
theorem no_split (d : Fin 8 → ℝ)
    (hd : d ∈ LSpan Leftover ∨ d ∈ LSpan LeftoverCeil)
    (h : ∀ r ∈ Sixteen, pairR d r = 1 ∨ pairR d r = -1) :
    ¬ ∃ r ∈ Sixteen, ∃ r' ∈ Sixteen, pairR d r = 1 ∧ pairR d r' = -1 := by
  rintro ⟨r, hr, r', hr', e1, e2⟩
  obtain ⟨ε, -, hε⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ r ∈ Sixteen, pairR d r = ε := by
    rcases hd with hd | hd
    · exact S5_A d hd h
    · exact S5_B d hd h
  have := hε r hr
  have := hε r' hr'
  linarith

/-! ### Root directions (finite) -/

/-- The three roots (up to sign) of reading A's leftover that have all sixteen as halves. -/
def goodA : List (Fin 8 → ℤ) :=
  [![0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 1, 1], ![-2, -3, -4, -6, -5, -4, -2, -1],
   ![0, 0, 0, 0, 0, 0, -1, 0], ![0, 0, 0, 0, 0, 0, -1, -1], ![2, 3, 4, 6, 5, 4, 2, 1]]

/-- The two roots (up to sign) of reading B's leftover that have all sixteen as halves. -/
def goodB : List (Fin 8 → ℤ) :=
  [![0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 1, 1],
   ![0, 0, 0, 0, 0, 0, -1, 0], ![0, 0, 0, 0, 0, 0, -1, -1]]

/-- **Root directions, reading A.** Of the 20 roots of the leftover, exactly the six of `goodA` pair
to ±1 with every one of the sixteen. -/
theorem rootdirs_A : ∀ l ∈ chainRoots [node 5, node 6, node 7, closing],
    ((∀ r ∈ sixteenL, pair l r = 1 ∨ pair l r = -1) ↔ l ∈ goodA) := by
  decide +kernel

/-- **Root directions, reading B.** Exactly the four of `goodB`. -/
theorem rootdirs_B : ∀ l ∈ chainRoots [node 4, node 5, node 6, node 7],
    ((∀ r ∈ sixteenL, pair l r = 1 ∨ pair l r = -1) ↔ l ∈ goodB) := by
  decide +kernel

/-- **The partner of each of the sixteen under node 7 is outside the sixteen.** For `r` among the
sixteen, `r + node 7` is a root and is not among the sixteen (its coefficient on node 7 is 1). -/
theorem partner_outside : ∀ r ∈ sixteenL, (r + node 6) ∈ rootList (k := 8) P8 ∧
    (r + node 6) ∉ sixteenL := by
  decide +kernel

/-- Node 7 pairs to -1 with every one of the sixteen, and node 7 is a root of the leftover (both
readings). -/
theorem node7_halves : (∀ r ∈ sixteenL, pair (node 6) r = -1) ∧ node 6 ∈ Leftover ∧
    node 6 ∈ LeftoverCeil := by
  refine ⟨by decide +kernel, ?_, ?_⟩
  · refine ⟨node_isRoot 6, ?_, ?_, ?_, ?_⟩ <;> decide
  · refine ⟨node_isRoot 6, ?_, ?_, ?_, ?_⟩ <;> decide

/-- **S5, in one statement.** (i) A direction (node 7, a root of the leftover in both readings) under
which all sixteen are halves exists, all at -1. (ii) For every real direction in the span of either
leftover, all sixteen being halves forces one common side. (iii) So none splits them into 8 and 8. -/
theorem S5 :
    (∃ d ∈ LSpan Leftover, ∀ r ∈ Sixteen, pairR d r = -1) ∧
    (∃ d ∈ LSpan LeftoverCeil, ∀ r ∈ Sixteen, pairR d r = -1) ∧
    (∀ d ∈ LSpan Leftover, (∀ r ∈ Sixteen, pairR d r = 1 ∨ pairR d r = -1) →
      ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ r ∈ Sixteen, pairR d r = ε) ∧
    (∀ d ∈ LSpan LeftoverCeil, (∀ r ∈ Sixteen, pairR d r = 1 ∨ pairR d r = -1) →
      ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ r ∈ Sixteen, pairR d r = ε) := by
  obtain ⟨hh, hA, hB⟩ := node7_halves
  refine ⟨⟨castV (node 6), Submodule.subset_span ⟨_, hA, rfl⟩, ?_⟩,
    ⟨castV (node 6), Submodule.subset_span ⟨_, hB, rfl⟩, ?_⟩,
    S5_A, S5_B⟩
  · intro r hr
    rw [pairR_castV, hh r ((mem_sixteenL r).2 hr)]; norm_num
  · intro r hr
    rw [pairR_castV, hh r ((mem_sixteenL r).2 hr)]; norm_num

/-! ## S2: the closing node's mirror and the shifts -/

section S2

/-- The marks side: `pair v θ = v 7` (re-export of `E8Storeys.grade_eq_pairing`). -/
theorem pair_theta (v : Fin 8 → ℤ) : pair v θ = v 7 := grade_eq_pairing v

theorem theta7 : θ 7 = 2 := by decide

/-- The mirror in the root `θ` (linear, on root coordinates): `v ↦ v - pair(v, θ) θ`. -/
def reflTheta (v : Fin 8 → ℤ) : Fin 8 → ℤ := v - (v 7) • θ

/-- **Put in (named; textbook).** The closing node's mirror, as an affine map of the eight
coordinates: the mirror in θ followed by a shift by θ. It is the mirror in the affine hyperplane
`pair v θ = 1` (`closingMirror_eq`). Textbook: this is the affine node's reflection of the affine
Weyl group of E8. -/
def closingMirror (v : Fin 8 → ℤ) : Fin 8 → ℤ := reflTheta v + θ

theorem closingMirror_eq (v : Fin 8 → ℤ) : closingMirror v = v - (v 7 - 1) • θ := by
  unfold closingMirror reflTheta
  ext i; simp; ring

theorem reflTheta_add (a b : Fin 8 → ℤ) : reflTheta (a + b) = reflTheta a + reflTheta b := by
  unfold reflTheta
  ext i; simp; ring

theorem reflTheta_theta : reflTheta θ = -θ := by
  unfold reflTheta
  rw [theta7]
  ext i; simp; ring

theorem reflTheta_7 (v : Fin 8 → ℤ) : reflTheta v 7 = - v 7 := by
  unfold reflTheta
  simp [theta7]; ring

theorem reflTheta_invol (v : Fin 8 → ℤ) : reflTheta (reflTheta v) = v := by
  unfold reflTheta
  ext i; simp [theta7] <;> ring

theorem reflTheta_smul (k : ℤ) (a : Fin 8 → ℤ) : reflTheta (k • a) = k • reflTheta a := by
  unfold reflTheta
  ext i; simp <;> ring

/-- **The closing mirror after the mirror in θ is the shift by θ.** -/
theorem closing_after_theta (v : Fin 8 → ℤ) : closingMirror (reflTheta v) = v + θ := by
  unfold closingMirror
  rw [reflTheta_invol]

/-- ... and the mirror in θ after the closing mirror is the shift by -θ. -/
theorem theta_after_closing (v : Fin 8 → ℤ) : reflTheta (closingMirror v) = v - θ := by
  unfold closingMirror
  rw [reflTheta_add, reflTheta_invol, reflTheta_theta]
  abel

theorem closingMirror_invol (v : Fin 8 → ℤ) : closingMirror (closingMirror v) = v := by
  unfold closingMirror
  rw [reflTheta_add, reflTheta_invol, reflTheta_theta]
  abel

/-- It fixes every point of the hyperplane `v 7 = 1`, in particular the 56 roots of grade 1. -/
theorem closingMirror_fixes_grade_one {v : Fin 8 → ℤ} (hv : v ∈ grade 1) : closingMirror v = v := by
  rw [closingMirror_eq, hv.2]
  simp

/-! ### The node mirrors and the words -/

/-- A letter: a node's mirror, or the closing mirror. -/
inductive Mir where
  | node (i : Fin 8)
  | closing
  deriving DecidableEq

/-- The action of one letter. -/
def step : Mir → (Fin 8 → ℤ) → (Fin 8 → ℤ)
  | Mir.node i, v => Physics.E8.Storeys.refl E8 i v
  | Mir.closing, v => closingMirror v

/-- A word acts from the right (last letter first). -/
def run (l : List Mir) (v : Fin 8 → ℤ) : Fin 8 → ℤ := l.foldr step v

/-- A word of node mirrors. -/
def nodes (w : List (Fin 8)) : List Mir := w.map Mir.node

theorem run_append (a b : List Mir) (v : Fin 8 → ℤ) : run (a ++ b) v = run a (run b v) := by
  simp [run, List.foldr_append]

theorem run_nodes_cons (i : Fin 8) (w : List (Fin 8)) (v : Fin 8 → ℤ) :
    run (nodes (i :: w)) v = Physics.E8.Storeys.refl E8 i (run (nodes w) v) := by
  simp [run, nodes, step]

theorem refl_add (i : Fin 8) (a b : Fin 8 → ℤ) : Physics.E8.Storeys.refl E8 i (a + b) = Physics.E8.Storeys.refl E8 i a + Physics.E8.Storeys.refl E8 i b := by
  unfold Physics.E8.Storeys.refl
  ext j; simp [Matrix.mulVec_add]; ring

theorem refl_smul (i : Fin 8) (k : ℤ) (a : Fin 8 → ℤ) :
    Physics.E8.Storeys.refl E8 i (k • a) = k • Physics.E8.Storeys.refl E8 i a := by
  unfold Physics.E8.Storeys.refl
  ext j
  simp only [Pi.sub_apply, Pi.smul_apply, Matrix.mulVec_smul, smul_eq_mul]
  ring

theorem refl_refl (i : Fin 8) (v : Fin 8 → ℤ) :
    Physics.E8.Storeys.refl E8 i (Physics.E8.Storeys.refl E8 i v) = v := by
  have hd : E8 i i = 2 := cert8.diag i
  have h1 : (E8 *ᵥ (v - (E8 *ᵥ v) i • (Pi.single i 1 : Fin 8 → ℤ))) i = - (E8 *ᵥ v) i := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul]
    simp [Matrix.mulVec, dotProduct, Pi.single_apply, hd]
    ring
  unfold Physics.E8.Storeys.refl
  rw [h1]
  ext j; simp

theorem nodes_add (w : List (Fin 8)) (a b : Fin 8 → ℤ) :
    run (nodes w) (a + b) = run (nodes w) a + run (nodes w) b := by
  induction w with
  | nil => simp [run, nodes]
  | cons i w ih => rw [run_nodes_cons, run_nodes_cons, run_nodes_cons, ih, refl_add]

theorem nodes_smul (w : List (Fin 8)) (k : ℤ) (a : Fin 8 → ℤ) :
    run (nodes w) (k • a) = k • run (nodes w) a := by
  induction w with
  | nil => simp [run, nodes]
  | cons i w ih => rw [run_nodes_cons, run_nodes_cons, ih, refl_smul]

/-- A word of node mirrors followed by its reverse is the identity. -/
theorem nodes_inv (w : List (Fin 8)) (v : Fin 8 → ℤ) :
    run (nodes w.reverse) (run (nodes w) v) = v := by
  induction w generalizing v with
  | nil => simp [run, nodes]
  | cons i w ih =>
    have e : nodes (i :: w).reverse = nodes w.reverse ++ [Mir.node i] := by
      simp [nodes]
    rw [e, run_append, run_nodes_cons]
    have : run [Mir.node i] (Physics.E8.Storeys.refl E8 i (run (nodes w) v)) = run (nodes w) v := by
      simp [run, step, refl_refl]
    rw [this, ih]

/-- The explicit word of node mirrors that is the mirror in θ (found by descending from θ to the
simple root of node 8 and back; 57 letters). -/
def wTheta : List (Fin 8) :=
  [7, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4, 3, 2, 0, 6, 5, 4, 3, 1, 2, 3, 4, 5, 6, 7, 6, 5, 4, 3,
    2, 1, 3, 4, 5, 6, 0, 2, 3, 4, 5, 1, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5, 6, 7]

theorem wTheta_basis : ∀ j : Fin 8,
    run (nodes wTheta) (Pi.single j 1) = reflTheta (Pi.single j 1) := by
  decide +kernel

/-- **The mirror in θ is a product of node mirrors.** -/
theorem reflTheta_eq_word (v : Fin 8 → ℤ) : run (nodes wTheta) v = reflTheta v := by
  have hv : v = ∑ j, v j • (Pi.single j 1 : Fin 8 → ℤ) := by
    ext i; simp [Pi.single_apply, Finset.sum_apply]
  have hsum : ∀ (s : Finset (Fin 8)) , run (nodes wTheta) (∑ j ∈ s, v j • (Pi.single j 1 : Fin 8 → ℤ)) =
      reflTheta (∑ j ∈ s, v j • (Pi.single j 1 : Fin 8 → ℤ)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      have h0 : run (nodes wTheta) (0 : Fin 8 → ℤ) = 0 := by
        have := nodes_smul wTheta 0 (0 : Fin 8 → ℤ)
        simpa using this
      rw [h0]; unfold reflTheta; simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, nodes_add, reflTheta_add, ih, nodes_smul, wTheta_basis]
      rw [reflTheta_smul]
  conv_lhs => rw [hv]
  conv_rhs => rw [hv]
  exact hsum Finset.univ

/-- **The shift by θ is the closing mirror after a word of node mirrors.** -/
theorem shift_theta_word (v : Fin 8 → ℤ) : run (Mir.closing :: nodes wTheta) v = v + θ := by
  have : run (Mir.closing :: nodes wTheta) v = closingMirror (run (nodes wTheta) v) := by
    rfl
  rw [this, reflTheta_eq_word, closing_after_theta]

/-! ### One orbit of θ is all the roots -/

/-- The orbit of θ under the node mirrors. -/
inductive Orb : (Fin 8 → ℤ) → Prop
  | top : Orb θ
  | step (i : Fin 8) {v : Fin 8 → ℤ} : Orb v → Orb (Physics.E8.Storeys.refl E8 i v)

theorem orb_isRoot {v : Fin 8 → ℤ} (h : Orb v) : IsRoot E8 v := by
  induction h with
  | top => exact θ_isRoot
  | step i _ ih => exact IsRoot.refl i ih

/-- The sum of the coordinates. -/
def tot (v : Fin 8 → ℤ) : ℤ := ∑ j, v j

theorem rise : ∀ v ∈ rootList (k := 8) P8, tot v ≤ 29 ∧ (v = θ ∨ ∃ i : Fin 8, tot v < tot (Physics.E8.Storeys.refl E8 i v)) := by
  decide +kernel

theorem orbit_all {v : Fin 8 → ℤ} (hv : IsRoot E8 v) : Orb v := by
  have key : ∀ N : ℕ, ∀ v : Fin 8 → ℤ, IsRoot E8 v → 29 - tot v ≤ N → Orb v := by
    intro N
    induction N with
    | zero =>
      intro v hv hN
      obtain ⟨h29, h | ⟨i, hi⟩⟩ := rise v (cert8.mem_rootList.1 hv)
      · rw [h]; exact Orb.top
      · have h2 := (rise _ (cert8.mem_rootList.1 (IsRoot.refl i hv))).1
        omega
    | succ N ih =>
      intro v hv hN
      obtain ⟨h29, h | ⟨i, hi⟩⟩ := rise v (cert8.mem_rootList.1 hv)
      · rw [h]; exact Orb.top
      · have h1 : Orb (Physics.E8.Storeys.refl E8 i v) := ih _ (IsRoot.refl i hv) (by omega)
        have := Orb.step i h1
        rwa [refl_refl] at this
  exact key (29 - tot v).toNat v hv (by omega)

/-- Every root is `θ` carried by a word of node mirrors. -/
theorem orbit_word {v : Fin 8 → ℤ} (h : Orb v) : ∃ w : List (Fin 8), run (nodes w) θ = v := by
  induction h with
  | top => exact ⟨[], by simp [run, nodes]⟩
  | step i _ ih =>
    obtain ⟨w, hw⟩ := ih
    exact ⟨i :: w, by rw [run_nodes_cons, hw]⟩

/-- **S2.** For every root `r` there is a word of mirrors that uses the closing mirror exactly once
and node mirrors otherwise and is the shift `v ↦ v + r`: the conjugate, by a word of node mirrors, of
the shift by θ (the closing mirror after the mirror in θ). -/
theorem shift_by_root {r : Fin 8 → ℤ} (hr : IsRoot E8 r) :
    ∃ l : List Mir, l.count Mir.closing = 1 ∧ ∀ v : Fin 8 → ℤ, run l v = v + r := by
  obtain ⟨w, hw⟩ := orbit_word (orbit_all hr)
  refine ⟨nodes w ++ (Mir.closing :: nodes wTheta) ++ nodes w.reverse, ?_, fun v => ?_⟩
  · have h1 : ∀ u : List (Fin 8), (nodes u).count Mir.closing = 0 := by
      intro u
      simp only [nodes]
      rw [List.count_eq_zero]
      simp
    simp [List.count_append, List.count_cons, h1]
  · rw [run_append, run_append, shift_theta_word]
    have h2 : run (nodes w) (run (nodes w.reverse) v + θ) = v + r := by
      rw [nodes_add, hw]
      have := nodes_inv w.reverse v
      rw [List.reverse_reverse] at this
      rw [this]
    exact h2

/-- The shifts by the 240 roots move a point to 240 distinct neighbours. -/
theorem neighbours_card (v : Fin 8 → ℤ) :
    ((fun r => v + r) '' roots E8).ncard = 240 := by
  rw [Set.ncard_image_of_injective _ (add_right_injective v), E8_roots_card]

/-- **Put in (reading i, the plan's; not ours).** `w` is a neighbour in space of `v`: another roof
at the shift by a root. Needs a second roof joined at the closing node. A definition. -/
def NeighbourInSpace (v w : Fin 8 → ℤ) : Prop := IsRoot E8 (w - v)

/-- **Put in (reading ii, ours, 28 Nov).** `w` is a possible next day's frame after the frame `v`: one
tower, the roof fed back to the floor through the closing node, a new frame differing by a shift by a
root. A definition; it says nothing about which step is taken. -/
def NextFrame (v w : Fin 8 → ℤ) : Prop := IsRoot E8 (w - v)

/-- 240 possible next frames. -/
theorem nextFrame_card (v : Fin 8 → ℤ) : {w | NextFrame v w}.ncard = 240 := by
  have : {w | NextFrame v w} = (fun r => v + r) '' roots E8 := by
    ext w
    constructor
    · intro h; exact ⟨w - v, h, by simp⟩
    · rintro ⟨r, hr, rfl⟩
      have hr' : IsRoot E8 r := hr
      show IsRoot E8 (v + r - v); simpa using hr'
  rw [this]; exact neighbours_card v

/-- Composing two days composes the shifts: the step over two days is the sum of two root steps. -/
theorem days_compose {r s : Fin 8 → ℤ} (hr : IsRoot E8 r) (hs : IsRoot E8 s) :
    ∃ l : List Mir, ∀ v : Fin 8 → ℤ, run l v = v + (r + s) := by
  obtain ⟨l₁, -, h₁⟩ := shift_by_root hs
  obtain ⟨l₂, -, h₂⟩ := shift_by_root hr
  refine ⟨l₂ ++ l₁, fun v => ?_⟩
  rw [run_append, h₁, h₂]; abel

/-- A root is the combination of the eight simple roots (the eight directions) with its own
coefficients. -/
theorem root_eight_directions (r : Fin 8 → ℤ) : r = ∑ j, r j • (Pi.single j 1 : Fin 8 → ℤ) := by
  ext i; simp [Pi.single_apply, Finset.sum_apply]

end S2

/-! ## S6: the roof as the closure of the eight first χ under meeting -/

/-- **Put in (named): a χ is a root.** The dictionary of our picture (COS-122), status: our
reading. A definition, not a result. -/
def IsChi (v : Fin 8 → ℤ) : Prop := IsRoot E8 v

/-- **Put in (named): two χ meet when their roots add to a root.** (COS-122),
our reading. A definition, not a result. -/
def Meets (a b : Fin 8 → ℤ) : Prop := IsChi a ∧ IsChi b ∧ IsChi (a + b)

/-- The first `n` simple roots and their negatives: the first `n` χ. -/
def seedN (n : ℕ) : Set (Fin 8 → ℤ) :=
  {v | ∃ i : Fin 8, (i : ℕ) < n ∧ (v = Pi.single i 1 ∨ v = -Pi.single i 1)}

/-- The smallest set that holds `seed` and is closed under meeting: if `a`, `b` are in it and
`a + b` is a root, then `a + b` is in it. -/
inductive Meet (seed : Set (Fin 8 → ℤ)) : (Fin 8 → ℤ) → Prop
  | base {v : Fin 8 → ℤ} : v ∈ seed → Meet seed v
  | meet {a b : Fin 8 → ℤ} : Meet seed a → Meet seed b → IsRoot E8 (a + b) → Meet seed (a + b)

/-- **Put in (named): a ρ is the roof**: the χ that the first `n` χ close up into under meeting. A
definition, not a result; `S6` is the arithmetic about it. -/
def RoofOf (n : ℕ) : Set (Fin 8 → ℤ) := {v | Meet (seedN n) v}

/-- `Meet seed` is the least set holding `seed` and closed under meeting. -/
theorem meet_least {seed T : Set (Fin 8 → ℤ)} (hseed : seed ⊆ T)
    (hT : ∀ a ∈ T, ∀ b ∈ T, IsRoot E8 (a + b) → a + b ∈ T) {v : Fin 8 → ℤ}
    (h : Meet seed v) : v ∈ T := by
  induction h with
  | base hv => exact hseed hv
  | meet _ _ hab iha ihb => exact hT _ iha _ ihb hab

/-- The meeting-closure stays inside storey `n`. -/
theorem meet_subset (n : ℕ) {v : Fin 8 → ℤ} (h : Meet (seedN n) v) : v ∈ towerSet n := by
  induction h with
  | base hv =>
    obtain ⟨i, hi, h | h⟩ := hv
    · subst h
      refine ⟨IsRoot.simple i, fun j hj => ?_⟩
      have : j ≠ i := fun e => by subst e; omega
      simp [Pi.single_apply, this]
    · subst h
      refine ⟨(IsRoot.simple i).neg cert8.diag, fun j hj => ?_⟩
      have : j ≠ i := fun e => by subst e; omega
      simp [Pi.single_apply, this]
  | meet _ _ hab iha ihb =>
    exact ⟨hab, fun j hj => by simp [iha.2 j hj, ihb.2 j hj]⟩

/-- A signed unit vector. -/
def unit8 (i : Fin 8) (s : ℤ) : Fin 8 → ℤ := fun j => if j = i then s else 0

/-- Height: the sum of the absolute values of the coefficients. -/
def ht (v : Fin 8 → ℤ) : ℕ := ∑ j, (v j).natAbs

/-- **The step down.** Every root is plus or minus a simple root, or a root of height one less plus
or minus a simple root (the sign of the coefficient it takes from): the positive roots are reached by
adding simple roots one at a time. Finite check over the 240 (each with 8 nodes and 2 signs). -/
theorem step_down : ∀ v ∈ rootList (k := 8) P8, ∃ i : Fin 8, ∃ s ∈ [(1 : ℤ), -1],
    0 < s * v i ∧ (v = unit8 i s ∨
      (v - unit8 i s ∈ rootList (k := 8) P8 ∧ ht (v - unit8 i s) + 1 = ht v)) := by
  decide +kernel

theorem unit8_eq (i : Fin 8) : unit8 i 1 = Pi.single i 1 := by
  ext j; simp [unit8, Pi.single_apply]

theorem unit8_neg (i : Fin 8) : unit8 i (-1) = -Pi.single i 1 := by
  ext j; by_cases h : j = i <;> simp [unit8, Pi.single_apply, h]

theorem unit8_mem (n : ℕ) (i : Fin 8) (hi : (i : ℕ) < n) (s : ℤ) (hs : s ∈ [(1 : ℤ), -1]) :
    unit8 i s ∈ seedN n := by
  refine ⟨i, hi, ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact Or.inl (unit8_eq i)
  · exact Or.inr (unit8_neg i)

theorem towerSet_subset_meet (n : ℕ) {v : Fin 8 → ℤ} (hv : v ∈ towerSet n) : Meet (seedN n) v := by
  have key : ∀ N : ℕ, ∀ v : Fin 8 → ℤ, v ∈ towerSet n → ht v ≤ N → Meet (seedN n) v := by
    intro N
    induction N with
    | zero =>
      intro v hv hN
      obtain ⟨i, s, hs, hpos, h | ⟨_, h2⟩⟩ := step_down v (cert8.mem_rootList.1 hv.1)
      · have hi : (i : ℕ) < n := by
          by_contra hc
          have := hv.2 i (by omega)
          rw [this] at hpos
          simp at hpos
        rw [h]; exact Meet.base (unit8_mem n i hi s hs)
      · omega
    | succ N ih =>
      intro v hv hN
      obtain ⟨i, s, hs, hpos, h | ⟨hw, h2⟩⟩ := step_down v (cert8.mem_rootList.1 hv.1)
      · have hi : (i : ℕ) < n := by
          by_contra hc
          have := hv.2 i (by omega)
          rw [this] at hpos
          simp at hpos
        rw [h]; exact Meet.base (unit8_mem n i hi s hs)
      · have hi : (i : ℕ) < n := by
          by_contra hc
          have := hv.2 i (by omega)
          rw [this] at hpos
          simp at hpos
        have hwr : IsRoot E8 (v - unit8 i s) := cert8.mem_rootList.2 hw
        have hws : v - unit8 i s ∈ towerSet n := by
          refine ⟨hwr, fun j hj => ?_⟩
          have hji : j ≠ i := fun e => by subst e; omega
          simp [unit8, hji, hv.2 j hj]
        have hm := ih _ hws (by omega)
        have hu := Meet.base (unit8_mem n i hi s hs)
        have hroot : IsRoot E8 (v - unit8 i s + unit8 i s) := by
          rw [sub_add_cancel]; exact hv.1
        have := Meet.meet hm hu hroot
        rwa [sub_add_cancel] at this
  exact key (ht v) v hv le_rfl

/-- **S6.** For every `n ≤ 8`, the smallest set holding the first `n` simple roots (and their
negatives) and closed under meeting is exactly storey `n`: for `n = 8` all 240 roots. -/
theorem S6 (n : ℕ) : {v | Meet (seedN n) v} = towerSet n :=
  Set.ext fun _ => ⟨meet_subset n, towerSet_subset_meet n⟩

theorem S6_roof : RoofOf 8 = roots E8 := by
  have := S6 8
  rw [towerSet_eight] at this
  exact this

/-- The whole of E8 is closed under meeting, holds the eight first χ, and is inside any set that does:
the roof is the smallest closed set holding the eight. -/
theorem S6_smallest :
    seedN 8 ⊆ roots E8 ∧ (∀ a ∈ roots E8, ∀ b ∈ roots E8, IsRoot E8 (a + b) → a + b ∈ roots E8) ∧
    ∀ T : Set (Fin 8 → ℤ), seedN 8 ⊆ T → (∀ a ∈ T, ∀ b ∈ T, IsRoot E8 (a + b) → a + b ∈ T) →
      roots E8 ⊆ T := by
  refine ⟨fun v hv => ?_, fun a _ b _ h => h, fun T hs hT v hv => ?_⟩
  · have := meet_subset 8 (Meet.base hv)
    rwa [towerSet_eight] at this
  · have : v ∈ towerSet 8 := by rw [towerSet_eight]; exact hv
    exact meet_least hs hT (towerSet_subset_meet 8 this)

/-- For each storey, the closure of the first `n` χ is storey `n`, with the counts 0, 2, 4, 8, 20, 40,
72, 126, 240 (`Ground.chain`). -/
theorem S6_counts (n : ℕ) (hn : n ≤ 8) :
    (RoofOf n).ncard = [0, 2, 4, 8, 20, 40, 72, 126, 240].getD n 0 := by
  have : RoofOf n = towerSet n := S6 n
  rw [this]
  exact towerSet_card n hn

end Physics.E8.TwoNodeStorey
