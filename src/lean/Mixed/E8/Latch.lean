import Physics.E8.Ground
import TopDown.Floor.NorNets
import TopDown.Matter.PianoSixteen

/-!
# E1 to E2: slab 2, the latch, the weak seat

**Records:** CRY-006
**Shows:**
- `slab_two`: slab 2 is exactly `{α2, -α2}` (two roots, finite check over the 240 certified roots by `decide +kernel`).
- `slab_two_blind`, `pair_e0_e1`: node 2 attaches to nothing yet. Every root of slab 2 pairs to nought, in the diagram's form `pair v w := v ⬝ᵥ (E8 *ᵥ w)`, with every root of storey 1; node 1 and node 2 stand apart (Cartan entry nought both ways); each root of slab 2 has `pair` 2 with itself.
- `type_E2`: storey 2 is A1 x A1 (re-export of `E8Storeys.type_E2`).
- `latch_still`, `latch_one_to_one`: the latch of two boolean nodes reading each other holds exactly two states (10 and 01) and its tick is one-to-one (re-export of `step Nets`; run 1344's count of held states). `latch_still_card`: exactly 2 held states, by `decide`.
- `latch_compl_still`: the complement of a held state of the boolean map latch is a held state of the complement boolean map latch (De Morgan, `step Nets.step Net compl`); complementing swaps the two held states.
**Does not show:**
- E8 and the order of its nodes (as in `Ground`). `weakIsospin := ceiling 1` (textbook label: "the step adds the weak SU(2); slab 2 = W+, W-"); `latchToSlab`, the model's reading "the latch is the weak seat" (model status word: our reading); the model's own withdrawal (run 599): E2 is the weak SU(2) beside a.
**Rests on:** none (mathematics only)
-/

namespace Mixed.E8.Latch

open Physics.E8.Storeys Physics.E8.Ground Matrix

/-! ## 1. Slab 2 is a pair of roots, blind to storey 1 -/

/-- The simple root of node 2 (index 1). -/
def alpha2 : Fin 8 → ℤ := Pi.single 1 1

/-- The simple root of node 1 (index 0). -/
def alpha1 : Fin 8 → ℤ := Pi.single 0 1

/-- The diagram's form on two vectors: `v ⬝ᵥ (E8 *ᵥ w)`. -/
def pair (v w : Fin 8 → ℤ) : ℤ := v ⬝ᵥ (E8 *ᵥ w)

/-- Put in (textbook label): the weak isospin of the step E1 to E2 is its ceiling. -/
def weakIsospin (v : Fin 8 → ℤ) : ℤ := ceiling 1 v

theorem alpha2_isRoot : IsRoot E8 alpha2 :=
  cert8.mem_rootList.2 (by decide +kernel)

theorem alpha1_isRoot : IsRoot E8 alpha1 :=
  cert8.mem_rootList.2 (by decide +kernel)

/-- **Slab 2 is exactly the two roots ±α2.** (Finite check over the 240 roots.) -/
theorem slab_two : Slab 2 = {alpha2, -alpha2} := by
  ext v
  rw [show Slab 2 = Slab (((1 : Fin 8) : ℕ) + 1) from rfl, mem_slab_iff]
  have key : ∀ w ∈ rootList (k := 8) P8, (∀ j : Fin 8, 2 ≤ (j : ℕ) → w j = 0) → w 1 ≠ 0 →
      w = alpha2 ∨ w = -alpha2 := by
    decide +kernel
  constructor
  · rintro ⟨⟨hv, hs⟩, h0⟩
    have := key v (cert8.mem_rootList.1 hv) hs h0
    simpa using this
  · intro h
    rcases h with rfl | rfl
    · refine ⟨⟨alpha2_isRoot, ?_⟩, ?_⟩
      · intro j hj; fin_cases j <;> simp_all [alpha2]
      · simp [ceiling, alpha2]
    · refine ⟨⟨alpha2_isRoot.neg cert8.diag, ?_⟩, ?_⟩
      · intro j hj; fin_cases j <;> simp_all [alpha2]
      · simp [ceiling, alpha2]

/-- Storey 1 is {±α1}. -/
theorem storey_one : Storey 1 = {alpha1, -alpha1} := by
  ext v
  have key : ∀ w ∈ rootList (k := 8) P8, (∀ j : Fin 8, 1 ≤ (j : ℕ) → w j = 0) →
      w = alpha1 ∨ w = -alpha1 := by
    decide +kernel
  constructor
  · rintro ⟨hv, hs⟩
    simpa using key v (cert8.mem_rootList.1 hv) hs
  · intro h
    rcases h with rfl | rfl
    · exact ⟨alpha1_isRoot, fun j hj => by fin_cases j <;> simp_all [alpha1]⟩
    · exact ⟨alpha1_isRoot.neg cert8.diag, fun j hj => by fin_cases j <;> simp_all [alpha1]⟩

/-- Node 1 and node 2 stand apart: the diagram's form is nought between them, both ways. -/
theorem pair_e0_e1 : pair alpha1 alpha2 = 0 ∧ pair alpha2 alpha1 = 0 := by
  unfold pair alpha1 alpha2; decide

/-- Each simple root pairs to 2 with itself. -/
theorem pair_self : pair alpha1 alpha1 = 2 ∧ pair alpha2 alpha2 = 2 := by
  unfold pair alpha1 alpha2; decide

/-- **Node 2 attaches to nothing yet**: every root of slab 2 pairs to nought with every root of
storey 1. -/
theorem slab_two_blind {v w : Fin 8 → ℤ} (hv : v ∈ Slab 2) (hw : w ∈ Storey 1) :
    pair v w = 0 := by
  rw [slab_two] at hv
  rw [storey_one] at hw
  have h1 := pair_e0_e1
  have n1 : ∀ a b : Fin 8 → ℤ, pair (-a) b = - pair a b := by
    intro a b; simp [pair, neg_dotProduct]
  have n2 : ∀ a b : Fin 8 → ℤ, pair a (-b) = - pair a b := by
    intro a b; simp [pair, Matrix.mulVec_neg, dotProduct_neg]
  rcases hv with rfl | rfl <;> rcases hw with rfl | rfl <;>
    simp [n1, n2, h1.2]

/-- The two roots of slab 2 are mirrors of each other (the ceiling flips sign). -/
theorem slab_two_mirror : ceiling 1 alpha2 = 1 ∧ ceiling 1 (-alpha2) = -1 := by
  simp [ceiling, alpha2]

/-- Re-export: storey 2 is A1 x A1. -/
theorem type_E2' :
    Iso (storey 2 (by norm_num)) (Matrix.fromBlocks (CartanMatrix.A 1) 0 0 (CartanMatrix.A 1)) :=
  type_E2

/-! ## 2. The latch (re-exported from `Floor/NorNets`) -/

open TopDown.Floor.NorNets in
/-- Re-export: the latch of two NORs holds exactly 10 and 01. -/
theorem latch_still' (x : Fin 2 → Bool) :
    norNet (allRead 2) x = x ↔ (x 0 = true ∧ x 1 = false) ∨ (x 0 = false ∧ x 1 = true) :=
  latch_still x

open TopDown.Floor.NorNets in
/-- Re-export: the latch's tick is one-to-one. -/
theorem latch_one_to_one' : Function.Injective (norNet (allRead 2)) := latch_one_to_one

open TopDown.Floor.NorNets in
/-- **The latch holds exactly two states** (run 1344's count), by `decide` over the four states. -/
theorem latch_still_card :
    (Finset.univ.filter (fun x : Fin 2 → Bool => norNet (allRead 2) x = x)).card = 2 := by
  decide

open TopDown.Floor.NorNets in
/-- The complement of a held state of the NOR latch is a held state of the NAND latch. -/
theorem latch_compl_still (x : Fin 2 → Bool) (h : norNet (allRead 2) x = x) :
    nandNet (allRead 2) (TopDown.Floor.NorNets.compl x) = TopDown.Floor.NorNets.compl x := by
  rw [nandNet_compl, h]

open TopDown.Floor.NorNets in
/-- Complementing swaps the latch's two held states. -/
theorem latch_compl_swaps :
    TopDown.Floor.NorNets.compl (![true, false] : Fin 2 → Bool) = ![false, true] ∧
      TopDown.Floor.NorNets.compl (![false, true] : Fin 2 → Bool) = ![true, false] := by
  constructor <;> (funext i; fin_cases i <;> simp [TopDown.Floor.NorNets.compl])

/-! ## 3. Put in: the latch is the weak seat (a naming of two against two) -/

/-- **Put in** (tower status word: "our reading"): the latch's two held states are the two roots
of slab 2, the weak seat. Which held state is which root is a label; this definition sends the
state with gate 0 on to `α2` and the other to `-α2`. -/
def latchToSlab (x : Fin 2 → Bool) : Fin 8 → ℤ := if x 0 then alpha2 else -alpha2

open TopDown.Floor.NorNets in
/-- On the two held states this naming is a bijection onto slab 2 that carries complement to
negation. It is true by how the naming was written (two things against two): it is NOT a
derivation of the weak seat. -/
theorem latchToSlab_naming :
    (∀ x, norNet (allRead 2) x = x → latchToSlab x ∈ Slab 2) ∧
    (∀ x, norNet (allRead 2) x = x → latchToSlab (TopDown.Floor.NorNets.compl x) = - latchToSlab x) ∧
    (∀ x y, norNet (allRead 2) x = x → norNet (allRead 2) y = y →
      latchToSlab x = latchToSlab y → x = y) ∧
    (∀ v ∈ Slab 2, ∃ x, norNet (allRead 2) x = x ∧ latchToSlab x = v) := by
  have hx : ∀ x : Fin 2 → Bool, norNet (allRead 2) x = x → x = ![true, false] ∨ x = ![false, true] := by
    intro x hx
    rcases latch_still x |>.1 hx with ⟨a, b⟩ | ⟨a, b⟩
    · left; funext i; fin_cases i <;> simp [a, b]
    · right; funext i; fin_cases i <;> simp [a, b]
  have ne : alpha2 ≠ -alpha2 := by
    intro h; have := congrFun h 1; simp [alpha2] at this
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x h
    rw [slab_two]
    rcases hx x h with rfl | rfl <;> simp [latchToSlab]
  · intro x h
    rcases hx x h with rfl | rfl <;> simp [latchToSlab, TopDown.Floor.NorNets.compl]
  · intro x y hx' hy h
    rcases hx x hx' with rfl | rfl <;> rcases hx y hy with rfl | rfl <;>
      first | rfl | (exfalso; revert h; simp [latchToSlab, ne, ne.symm])
  · intro v hv
    rw [slab_two] at hv
    rcases hv with rfl | rfl
    · exact ⟨![true, false], by decide, by simp [latchToSlab]⟩
    · exact ⟨![false, true], by decide, by simp [latchToSlab]⟩

/-! ## 4. NEW: no net of reversible two-wire gates makes the weak flip -/

section Affine

/-- Three wires, as in `PianoSixteen`. -/
abbrev S3 := Bool × Bool × Bool

/-- Bitwise sum (xor) on three wires. -/
def add3 (x y : S3) : S3 := (xor x.1 y.1, xor x.2.1 y.2.1, xor x.2.2 y.2.2)

/-- Affine over the bits: preserves the sum of any three states. -/
def Aff (f : S3 → S3) : Prop := ∀ x y z : S3, f (add3 x (add3 y z)) = add3 (f x) (add3 (f y) (f z))

instance (f : S3 → S3) : Decidable (Aff f) := by unfold Aff; infer_instance

/-- A gate on the first and second wires. -/
def gate01 (g : Bool × Bool → Bool × Bool) (s : S3) : S3 := ((g (s.1, s.2.1)).1, (g (s.1, s.2.1)).2, s.2.2)

/-- A gate on the first and third wires. -/
def gate02 (g : Bool × Bool → Bool × Bool) (s : S3) : S3 := ((g (s.1, s.2.2)).1, s.2.1, (g (s.1, s.2.2)).2)

/-- A gate on the second and third wires. -/
def gate12 (g : Bool × Bool → Bool × Bool) (s : S3) : S3 := (s.1, (g (s.2.1, s.2.2)).1, (g (s.2.1, s.2.2)).2)

/-- The nets of reversible two-wire gates: any bijection of two bits placed on any two of the
three wires (the order of the pair is covered by the choice of bijection), joined one after
another. -/
inductive Reach : (S3 → S3) → Prop
  | id : Reach id
  | g01 (g : Bool × Bool → Bool × Bool) : Function.Bijective g → Reach (gate01 g)
  | g02 (g : Bool × Bool → Bool × Bool) : Function.Bijective g → Reach (gate02 g)
  | g12 (g : Bool × Bool → Bool × Bool) : Function.Bijective g → Reach (gate12 g)
  | comp (f h : S3 → S3) : Reach f → Reach h → Reach (f ∘ h)

/-- Every bijection of two bits is affine on three wires, whichever pair of wires it acts on
(finite check: all 256 functions of two bits to two bits, injective ones, times 512 triples,
times three pairs). -/
theorem gates_affine :
    ∀ g : Bool × Bool → Bool × Bool, (∀ a b, g a = g b → a = b) →
      Aff (gate01 g) ∧ Aff (gate02 g) ∧ Aff (gate12 g) := by
  decide +kernel

theorem reach_affine {f : S3 → S3} (h : Reach f) : Aff f := by
  induction h with
  | id => intro x y z; rfl
  | g01 g hg => exact (gates_affine g hg.1).1
  | g02 g hg => exact (gates_affine g hg.1).2.1
  | g12 g hg => exact (gates_affine g hg.1).2.2
  | comp f h _ _ ihf ihh =>
    intro x y z
    simp only [Function.comp]
    rw [ihh, ihf]

/-- The weak flip fixes exactly six of the eight states. -/
theorem weakFlip_fixes_six :
    (Finset.univ.filter (fun s : S3 => TopDown.Matter.PianoSixteen.weakFlip s = s)).card = 6 := by
  decide

/-- The weak flip is not affine over the bits. -/
theorem weakFlip_not_affine : ¬ Aff (TopDown.Matter.PianoSixteen.weakFlip : S3 → S3) := by
  unfold Aff; decide

/-- **No net of reversible two-wire gates makes the weak flip** (the weak flip needs three wires
meeting at once). -/
theorem weakFlip_not_reach : ¬ Reach (TopDown.Matter.PianoSixteen.weakFlip : S3 → S3) :=
  fun h => weakFlip_not_affine (reach_affine h)

end Affine

/-! ## 5. Re-exports from `PianoSixteen` (weights put in) -/

theorem weak_flip_unique' (σ : Equiv.Perm (Bool × Bool × Bool))
    (h : ∀ s, TopDown.Matter.PianoSixteen.qs (σ s) = TopDown.Matter.PianoSixteen.qs s) :
    σ = 1 ∨ σ = TopDown.Matter.PianoSixteen.weakFlip :=
  TopDown.Matter.PianoSixteen.weak_flip_unique σ h

theorem two_wires_none' (σ : Equiv.Perm (Bool × Bool))
    (h : ∀ s, TopDown.Matter.PianoSixteen.qs2 (σ s) = TopDown.Matter.PianoSixteen.qs2 s) : σ = 1 :=
  TopDown.Matter.PianoSixteen.two_wires_none σ h

end Mixed.E8.Latch
