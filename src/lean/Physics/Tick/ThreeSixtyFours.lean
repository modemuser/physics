import Physics.E8.FirstFiveStoreys
import Physics.Particles.Sixteen

/-!
# The three blocks of 64 between the two fours

**Records:** CRY-061
**Shows:**
- Shown (finite checks over the 240 certified roots, the 192, or 24 patterns; `decide +kernel`; no `sorry`, no new axiom, no `native_decide`).**
- `split_240` (1): the 240 roots are 24 (first four) + 24 (second four) + 192 (`Rest`: roots in neither); the three sets are disjoint and their union is all roots.
- (2) `Link v w`: `w` is the mirror image of `v` in a root of the first four or of the second four.
- (3) `cls_product`: for each class the pair of patterns (`fpat v`, `bpat v`) is a bijection from the 64 roots of the class onto (8 patterns of `fpat`) x (8 patterns of `bpat`): each class is 8 x 8 in the exact sense of a bijection onto a product of two sets of size 8 (`pattern_sizes`).
- (4) `triality_symmetry`: an explicit integer 8 x 8 matrix `Tm` (acting on root coefficients) with `Tmᵀ E8 Tm = E8` (it keeps the form), `Tm^3 = 1`, `Tm ≠ 1`, that maps roots to roots (240 images looked up, `T_roots_check`), is a bijection of the first four onto itself and of the second four onto itself, and sends.
**Does not show:**
- E8 and the order of its nodes (as `E8Storeys`); "the first four" = the roots made by nodes 2 to 5, "the second four" = its blind set (`Space`).
**Rests on:** none (mathematics only)
-/

namespace Physics.Tick.ThreeSixtyFours

open Physics.E8.Storeys Matrix Physics.E8.FirstFiveStoreys

abbrev V := Fin 8 → ℤ

/-! ## The mirror in a root, and its root-preserving property -/

/-- The diagram's form written out in full (E8's Cartan matrix: 2 on the diagonal, -1 on the seven
edges `1-3, 3-4, 4-2, 4-5, 5-6, 6-7, 7-8`), so that the kernel checks below are cheap.
`pair_eq_D` shows it is `Space.pair`. -/
def pairD (v w : V) : ℤ :=
  2 * (v 0 * w 0 + v 1 * w 1 + v 2 * w 2 + v 3 * w 3 + v 4 * w 4 + v 5 * w 5 + v 6 * w 6 +
    v 7 * w 7) -
  (v 0 * w 2 + v 2 * w 0 + v 2 * w 3 + v 3 * w 2 + v 3 * w 1 + v 1 * w 3 + v 3 * w 4 +
    v 4 * w 3 + v 4 * w 5 + v 5 * w 4 + v 5 * w 6 + v 6 * w 5 + v 6 * w 7 + v 7 * w 6)

theorem E8_eq : E8 = !![2, 0, -1, 0, 0, 0, 0, 0; 0, 2, 0, -1, 0, 0, 0, 0; -1, 0, 2, -1, 0, 0, 0, 0;
    0, -1, -1, 2, -1, 0, 0, 0; 0, 0, 0, -1, 2, -1, 0, 0; 0, 0, 0, 0, -1, 2, -1, 0;
    0, 0, 0, 0, 0, -1, 2, -1; 0, 0, 0, 0, 0, 0, -1, 2] := by decide +kernel

theorem pair_eq_D (v w : V) : pair v w = pairD v w := by
  unfold pair pairD
  rw [E8_eq]
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_eight]
  ring

theorem pairD_eq (v w : V) : pairD v w = pair v w := (pair_eq_D v w).symm

/-- The mirror in `r` (for a root, square 2): `v ↦ v - (v, r) r`. -/
def mir (r v : V) : V := v - pairD v r • r

theorem mir_def (r v : V) : mir r v = v - pair v r • r := by
  rw [mir, pairD_eq]

theorem pair_sub_left (a b c : V) : pair (a - b) c = pair a c - pair b c := by
  simp [pair, sub_dotProduct]

theorem pair_sub_right (a b c : V) : pair c (a - b) = pair c a - pair c b := by
  rw [pair_comm, pair_sub_left, pair_comm a c, pair_comm b c]

theorem pair_mir (e a b : V) : pair (mir e a) b = pair a b - pair a e * pair e b := by
  rw [mir_def, pair_sub_left, pair_smul_left]

theorem mir_mir {r : V} (hr : pair r r = 2) (v : V) : mir r (mir r v) = v := by
  have h : pair (v - pair v r • r) r = - pair v r := by
    rw [pair_sub_left, pair_smul_left, hr]; ring
  rw [mir_def, mir_def, h, neg_smul, sub_neg_eq_add, sub_add_cancel]

theorem mir_sub_smul {e : V} (a b : V) (c : ℤ) :
    mir e (a - c • b) = mir e a - c • mir e b := by
  ext j
  simp only [mir_def, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, pair_sub_left, pair_smul_left]
  ring

theorem pair_mir_left {e : V} (a b : V) :
    pair (mir e a) b = pair a (mir e b) := by
  rw [pair_mir, mir_def e b, pair_sub_right, pair_smul_right, pair_comm e b]
  ring

theorem mir_equiv {e : V} (he : pair e e = 2) (r v : V) :
    mir (mir e r) v = mir e (mir r (mir e v)) := by
  have h1 : mir e (mir r (mir e v)) = mir e (mir e v) - pair (mir e v) r • mir e r := by
    rw [mir_def r (mir e v), mir_sub_smul]
  rw [h1, mir_mir he, pair_mir_left]
  exact (mir_def _ _)

/-- The mirror in a node's simple root is the simple reflection of `E8Storeys`. -/
theorem pair_single (v : V) (i : Fin 8) : pair v (Pi.single i 1) = (E8 *ᵥ v) i := by
  rw [pair_comm]
  simp [pair, dotProduct, Pi.single_apply]

theorem mir_single (i : Fin 8) (v : V) : mir (Pi.single i 1) v = Physics.E8.Storeys.refl E8 i v := by
  rw [mir_def]
  unfold Physics.E8.Storeys.refl
  rw [pair_single]

/-- **A mirror in any root carries roots to roots.** (Proved from the definition of the roots as
the orbit of the simple roots under the simple mirrors.) -/
theorem mir_root {r : V} (hr : IsRoot E8 r) : ∀ v, IsRoot E8 v → IsRoot E8 (mir r v) := by
  induction hr with
  | simple i =>
    intro v hv
    rw [mir_single]
    exact IsRoot.refl i hv
  | @refl i r' hr' ih =>
    intro v hv
    have he : pair (Pi.single i 1 : V) (Pi.single i 1) = 2 := pair_self_root (IsRoot.simple i)
    have h := mir_equiv he r' v
    have hr2 : refl E8 i r' = mir (Pi.single i 1) r' := (mir_single _ _).symm
    rw [hr2, h]
    have h1 : IsRoot E8 (mir (Pi.single i 1) v) := by rw [mir_single]; exact IsRoot.refl i hv
    have h2 := ih _ h1
    rw [mir_single]
    exact IsRoot.refl i h2

/-! ## The two fours, and what is in neither -/

/-- The roots of either four. -/
def Gset : Set V := First4 ∪ Blind First4

/-- The roots in neither four. -/
def Rest : Set V := roots E8 \ Gset

abbrev isF (v : V) : Prop := v 0 = 0 ∧ v 5 = 0 ∧ v 6 = 0 ∧ v 7 = 0
abbrev isB (v : V) : Prop := ∀ r ∈ first4L, pairD v r = 0

theorem Gset_root {r : V} (h : r ∈ Gset) : IsRoot E8 r := by
  rcases h with h | h <;> exact h.1

theorem mem_rest_iff (v : V) : v ∈ Rest ↔ IsRoot E8 v ∧ ¬ isF v ∧ ¬ isB v := by
  have hb : isB v ↔ ∀ r ∈ First4, pair v r = 0 :=
    ⟨fun h r hr => by rw [← pairD_eq]; exact h r ((mem_first4L r).2 hr),
      fun h r hr => by rw [pairD_eq]; exact h r ((mem_first4L r).1 hr)⟩
  simp only [Rest, Gset, Set.mem_sdiff, Set.mem_union, roots, Set.mem_setOf_eq, First4, Blind]
  rw [hb]
  tauto

/-- The roots in neither four, as a list. -/
def restL : List V :=
  (rootList (k := 8) P8).filter fun v => decide (¬ isF v ∧ ¬ isB v)

theorem mem_restL (v : V) : v ∈ restL ↔ v ∈ Rest := by
  rw [mem_rest_iff]
  simp only [restL, List.mem_filter, decide_eq_true_eq, ← cert8.mem_rootList]

theorem restL_nodup : restL.Nodup := cert8.nodup_rootList.filter _

theorem restL_root {v : V} (h : v ∈ restL) : IsRoot E8 v := ((mem_rest_iff v).1 ((mem_restL v).1 h)).1

/-- **(1) The 240 roots are 24 + 24 + 192.** -/
theorem split_240 :
    Disjoint First4 (Blind First4) ∧ Disjoint (First4 ∪ Blind First4) Rest ∧
    First4 ∪ Blind First4 ∪ Rest = roots E8 ∧
    First4.ncard = 24 ∧ (Blind First4).ncard = 24 ∧ Rest.ncard = 192 ∧
    (roots E8).ncard = 240 ∧ 24 + 24 + 192 = 240 ∧ restL.length = 192 := by
  have hd : Disjoint First4 (Blind First4) := by
    rw [Set.disjoint_left]
    intro v hv hb
    have h0 : pair v v = 0 := hb.2 v hv
    have h2 := pair_self_root hv.1
    omega
  have hsub : Gset ⊆ roots E8 := fun v hv => Gset_root hv
  have hfin : Gset.Finite := cert8.finite.subset hsub
  have hG : Gset.ncard = 48 := by
    rw [Gset, Set.ncard_union_eq hd (cert8.finite.subset fun v h => h.1)
      (cert8.finite.subset fun v h => h.1), first4_card, blind_card]
  refine ⟨hd, Set.disjoint_sdiff_right, Set.union_sdiff_cancel hsub, first4_card, blind_card, ?_,
    E8_roots_card, rfl, by decide +kernel⟩
  rw [Rest, Set.ncard_sdiff hsub hfin, E8_roots_card, hG]

/-! ## The relation, the three classes and their patterns -/

/-- One root is the mirror image of another in a root of the first four or of the second four. -/
def Link (v w : V) : Prop := ∃ r ∈ Gset, w = mir r v

/-- "Differ by a root" is the same thing: if two roots differ by a root `r` then each is the
mirror image of the other in `r`. -/
theorem differ_by_root {v w r : V} (hv : IsRoot E8 v) (hw : IsRoot E8 w) (hr : IsRoot E8 r)
    (h : w = v + r) : w = mir r v := by
  have hv2 := pair_self_root hv
  have hw2 := pair_self_root hw
  have hr2 := pair_self_root hr
  have hp : pair v r = -1 := by
    rw [h, pair_add_left, pair_add_right, pair_add_right, pair_comm r v] at hw2
    omega
  rw [h, mir_def, hp]; simp

/-- Mirrors of the fours keep a root outside the fours outside. -/
theorem mir_Gset {r v : V} (hr : r ∈ Gset) (hv : v ∈ Gset) : mir r v ∈ Gset := by
  have hroot := mir_root (Gset_root hr) v (Gset_root hv)
  rcases hr with hr | hr <;> rcases hv with hv | hv
  · refine Or.inl ⟨hroot, ?_, ?_, ?_, ?_⟩
    · simp only [mir_def, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hv.2.1, hr.2.1]; ring
    · simp only [mir_def, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hv.2.2.1, hr.2.2.1]; ring
    · simp only [mir_def, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hv.2.2.2.1, hr.2.2.2.1]; ring
    · simp only [mir_def, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hv.2.2.2.2, hr.2.2.2.2]; ring
  · have : mir r v = v := by simp [mir_def, hv.2 r hr]
    rw [this]; exact Or.inr hv
  · have h0 : pair v r = 0 := by rw [pair_comm]; exact hr.2 v hv
    have : mir r v = v := by simp [mir_def, h0]
    rw [this]; exact Or.inl hv
  · refine Or.inr ⟨hroot, fun f hf => ?_⟩
    rw [pair_mir, hv.2 f hf, hr.2 f hf]; ring

theorem mir_rest {r v : V} (hr : r ∈ Gset) (hv : v ∈ Rest) : mir r v ∈ Rest := by
  refine ⟨mir_root (Gset_root hr) v hv.1, fun hG => hv.2 ?_⟩
  have := mir_Gset hr hG
  rwa [mir_mir (pair_self_root (Gset_root hr))] at this

/-- The second four as a list, with the cheap form (the same list as `Space.blindL`). -/
def blindD : List V := (rootList (k := 8) P8).filter fun v => decide (isB v)

theorem blindD_eq : blindD = blindL := by
  unfold blindD blindL
  refine List.filter_congr fun v _ => ?_
  simp only [isB, pairD_eq]

def gensL : List V := first4L ++ blindD

theorem mem_gensL (r : V) : r ∈ gensL ↔ r ∈ Gset := by
  simp only [gensL, blindD_eq, Gset, List.mem_append, Set.mem_union, mem_first4L, mem_blindL]

theorem gensL_length : gensL.length = 48 := by decide +kernel

/-- The `i`-th mirror root of the two fours. -/
def genOf (i : ℕ) : V := gensL.getD i 0

theorem genOf_mem {i : ℕ} (h : i < 48) : genOf i ∈ Gset := by
  rw [← mem_gensL]
  unfold genOf
  rw [List.getD_eq_getElem _ _ (by rw [gensL_length]; exact h)]
  exact List.getElem_mem _

/-- A chain of mirrors written out with every intermediate root: each step names a mirror root
`genOf g` of the two fours and the root `l` it gives. Checking one step is one mirror on a written
out root (so no mirror is ever applied to a mirror's output inside the kernel). -/
def chainB : V → List (ℕ × List ℤ) → V → Bool
  | x, [], y => List.ofFn x == List.ofFn y
  | x, (g, l) :: t, y => (decide (g < 48) && List.ofFn (mir (genOf g) x) == l) &&
      chainB (toFun l) t y

theorem chainB_sound : ∀ (steps : List (ℕ × List ℤ)) (x y : V), chainB x steps y = true →
    Relation.ReflTransGen Link x y
  | [], x, y, h => by
    have : List.ofFn x = List.ofFn y := by simpa [chainB] using h
    rw [List.ofFn_injective this]
  | (g, l) :: t, x, y, h => by
    simp only [chainB, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨hg, hl⟩, ht⟩ := h
    have hm : mir (genOf g) x = toFun l := by rw [← hl, toFun_ofFn]
    exact Relation.ReflTransGen.head ⟨genOf g, genOf_mem hg, hm.symm⟩ (chainB_sound t _ y ht)

/-- The patterns of a root against the four simple roots of the first four (nodes 2 to 5). -/
def fpat (v : V) : List ℤ :=
  [pairD v ![0, 1, 0, 0, 0, 0, 0, 0], pairD v ![0, 0, 1, 0, 0, 0, 0, 0],
    pairD v ![0, 0, 0, 1, 0, 0, 0, 0], pairD v ![0, 0, 0, 0, 1, 0, 0, 0]]

/-- The patterns of a root against four roots of the second four (`Space.b0` to `b3`). -/
def bpat (v : V) : List ℤ := [pairD v b0, pairD v b1, pairD v b2, pairD v b3]

theorem pairD_mir (r v w : V) : pairD (mir r v) w = pairD v w - pairD v r * pairD r w := by
  simp only [pairD_eq, pair_mir]

/-- A mirror changes the patterns by a multiple of the mirror root's own patterns. -/
theorem fpat_mir (r v : V) :
    fpat (mir r v) = List.zipWith (fun a b => a - pairD v r * b) (fpat v) (fpat r) := by
  unfold fpat
  simp only [pairD_mir, List.zipWith_cons_cons, List.zipWith_nil_left]

/-- For a root of the first four (nodes 2 to 5 only) the pairing with any root `v` is read off the
four patterns of `v`: `(v, r) = r₁ f₀ + r₂ f₁ + r₃ f₂ + r₄ f₃`, `f` the `fpat` of `v`. -/
theorem pairD_F (v r : V) (h : isF r) :
    pairD v r = r 1 * pairD v ![0, 1, 0, 0, 0, 0, 0, 0] + r 2 * pairD v ![0, 0, 1, 0, 0, 0, 0, 0] +
      r 3 * pairD v ![0, 0, 0, 1, 0, 0, 0, 0] + r 4 * pairD v ![0, 0, 0, 0, 1, 0, 0, 0] := by
  obtain ⟨h0, h5, h6, h7⟩ := h
  simp [pairD, h0, h5, h6, h7]
  ring

/-- The four coordinates of a root of the first four. -/
def a4 (r : V) : List ℤ := [r 1, r 2, r 3, r 4]

/-- The sum of four products. -/
def dot4 (a f : List ℤ) : ℤ :=
  a.getD 0 0 * f.getD 0 0 + a.getD 1 0 * f.getD 1 0 + a.getD 2 0 * f.getD 2 0 +
    a.getD 3 0 * f.getD 3 0

/-- The effect of the mirror in a root of the first four, on the four patterns alone. -/
def mirF (a g f : List ℤ) : List ℤ := List.zipWith (fun x y => x - dot4 a f * y) f g

theorem pairD_dot (v r : V) (h : isF r) : pairD v r = dot4 (a4 r) (fpat v) := by
  rw [pairD_F v r h]
  simp [dot4, a4, fpat]

/-- The three sets of eight `fpat`-patterns (computed by the calculator `tower/`; checked below). -/
def PcL : List (List (List ℤ)) := [
  [[-1, 0, 0, 1], [-1, 0, 1, -1], [0, -1, 0, 0], [0, -1, 1, 0], [0, 1, -1, 0], [0, 1, 0, 0], [1, 0, -1, 1], [1, 0, 0, -1]],
  [[-1, 0, 0, 0], [-1, 0, 1, 0], [0, -1, 0, 1], [0, -1, 1, -1], [0, 1, -1, 1], [0, 1, 0, -1], [1, 0, -1, 0], [1, 0, 0, 0]],
  [[-1, -1, 1, 0], [-1, 1, 0, 0], [0, 0, -1, 1], [0, 0, 0, -1], [0, 0, 0, 1], [0, 0, 1, -1], [1, -1, 0, 0], [1, 1, -1, 0]]]

def QcL : List (List (List ℤ)) := [
  [[-1, 0, 1, 0], [-1, 1, -1, 0], [0, -1, 0, 1], [0, 0, 0, -1], [0, 0, 0, 1], [0, 1, 0, -1], [1, -1, 1, 0], [1, 0, -1, 0]],
  [[-1, 0, 0, 1], [-1, 1, 0, -1], [0, -1, 1, 0], [0, 0, -1, 0], [0, 0, 1, 0], [0, 1, -1, 0], [1, -1, 0, 1], [1, 0, 0, -1]],
  [[-1, 0, 0, 0], [-1, 1, 0, 0], [0, -1, 1, 1], [0, 0, -1, 1], [0, 0, 1, -1], [0, 1, -1, -1], [1, -1, 0, 0], [1, 0, 0, 0]]]

def repsL : List (Fin 8 → ℤ) := [
  ![-1, -2, -3, -4, -3, -2, -2, -1],
  ![-1, -3, -3, -5, -4, -3, -2, -1],
  ![-2, -3, -4, -6, -5, -3, -2, -1]]

/-- The certificate of the paths: one row for each of the 192 roots outside the fours, written flat as
natural numbers (every coordinate shifted by 10, so that it is not negative; this keeps the
elaboration of the literal fast): the class `c`, then the root (8 numbers), then up to four steps,
each a mirror index `g` (into the 48 mirror roots of the two fours, `genOf`) followed by the root it
gives (8 numbers). Generated by a breadth-first search in `tower/e8.py`; DATA, checked by
`cover_check`. -/
def pathRows : List (List ℕ) := [
  [0, 11, 10, 10, 10, 10, 10, 10, 10, 32, 11, 10, 10, 10, 10, 10, 10, 10],
  [0, 11, 10, 11, 10, 10, 10, 10, 10, 2, 9, 8, 8, 6, 7, 8, 8, 9, 32, 11, 10, 11, 10, 10, 10, 10, 10],
  [0, 11, 10, 11, 11, 10, 10, 10, 10, 5, 9, 8, 8, 7, 7, 8, 8, 9, 32, 11, 10, 11, 11, 10, 10, 10, 10],
  [0, 11, 10, 11, 11, 11, 10, 10, 10, 7, 9, 8, 8, 7, 8, 8, 8, 9, 32, 11, 10, 11, 11, 11, 10, 10, 10],
  [0, 11, 11, 11, 11, 10, 10, 10, 10, 9, 9, 9, 8, 7, 7, 8, 8, 9, 32, 11, 11, 11, 11, 10, 10, 10, 10],
  [0, 11, 11, 11, 11, 11, 10, 10, 10, 10, 9, 9, 8, 7, 8, 8, 8, 9, 32, 11, 11, 11, 11, 11, 10, 10, 10],
  [0, 11, 11, 11, 12, 11, 10, 10, 10, 11, 9, 9, 8, 8, 8, 8, 8, 9, 32, 11, 11, 11, 12, 11, 10, 10, 10],
  [0, 11, 11, 12, 12, 11, 10, 10, 10, 2, 9, 8, 8, 6, 7, 8, 8, 9, 11, 9, 9, 9, 8, 8, 8, 8, 9, 32, 11, 11, 12, 12, 11, 10, 10, 10],
  [0, 11, 11, 11, 12, 12, 12, 11, 10, 34, 11, 11, 11, 12, 12, 12, 11, 10],
  [0, 11, 11, 11, 12, 12, 12, 11, 11, 35, 11, 11, 11, 12, 12, 12, 11, 11],
  [0, 11, 11, 12, 12, 12, 12, 11, 10, 2, 9, 8, 8, 6, 7, 8, 8, 9, 34, 11, 11, 12, 12, 12, 12, 11, 10],
  [0, 11, 11, 11, 12, 12, 12, 12, 11, 25, 9, 8, 7, 6, 7, 8, 9, 9, 35, 11, 11, 11, 12, 12, 12, 12, 11],
  [0, 11, 11, 12, 12, 12, 12, 11, 11, 2, 9, 8, 8, 6, 7, 8, 8, 9, 35, 11, 11, 12, 12, 12, 12, 11, 11],
  [0, 11, 11, 12, 13, 12, 12, 11, 10, 5, 9, 8, 8, 7, 7, 8, 8, 9, 34, 11, 11, 12, 13, 12, 12, 11, 10],
  [0, 11, 11, 12, 12, 12, 12, 12, 11, 2, 9, 8, 8, 6, 7, 8, 8, 9, 25, 9, 8, 8, 6, 7, 8, 9, 9, 35, 11, 11, 12, 12, 12, 12, 12, 11],
  [0, 11, 11, 12, 13, 12, 12, 11, 11, 5, 9, 8, 8, 7, 7, 8, 8, 9, 35, 11, 11, 12, 13, 12, 12, 11, 11],
  [0, 11, 11, 12, 13, 13, 12, 11, 10, 7, 9, 8, 8, 7, 8, 8, 8, 9, 34, 11, 11, 12, 13, 13, 12, 11, 10],
  [0, 11, 12, 12, 13, 12, 12, 11, 10, 9, 9, 9, 8, 7, 7, 8, 8, 9, 34, 11, 12, 12, 13, 12, 12, 11, 10],
  [0, 11, 11, 12, 13, 12, 12, 12, 11, 5, 9, 8, 8, 7, 7, 8, 8, 9, 25, 9, 8, 8, 7, 7, 8, 9, 9, 35, 11, 11, 12, 13, 12, 12, 12, 11],
  [0, 11, 11, 12, 13, 13, 12, 11, 11, 7, 9, 8, 8, 7, 8, 8, 8, 9, 35, 11, 11, 12, 13, 13, 12, 11, 11],
  [0, 11, 12, 12, 13, 12, 12, 11, 11, 9, 9, 9, 8, 7, 7, 8, 8, 9, 35, 11, 12, 12, 13, 12, 12, 11, 11],
  [0, 11, 12, 12, 13, 13, 12, 11, 10, 10, 9, 9, 8, 7, 8, 8, 8, 9, 34, 11, 12, 12, 13, 13, 12, 11, 10],
  [0, 11, 11, 12, 13, 13, 12, 12, 11, 7, 9, 8, 8, 7, 8, 8, 8, 9, 25, 9, 8, 8, 7, 8, 8, 9, 9, 35, 11, 11, 12, 13, 13, 12, 12, 11],
  [0, 11, 12, 12, 13, 12, 12, 12, 11, 9, 9, 9, 8, 7, 7, 8, 8, 9, 25, 9, 9, 8, 7, 7, 8, 9, 9, 35, 11, 12, 12, 13, 12, 12, 12, 11],
  [0, 11, 12, 12, 13, 13, 12, 11, 11, 10, 9, 9, 8, 7, 8, 8, 8, 9, 35, 11, 12, 12, 13, 13, 12, 11, 11],
  [0, 11, 12, 12, 14, 13, 12, 11, 10, 11, 9, 9, 8, 8, 8, 8, 8, 9, 34, 11, 12, 12, 14, 13, 12, 11, 10],
  [0, 11, 12, 12, 13, 13, 12, 12, 11, 10, 9, 9, 8, 7, 8, 8, 8, 9, 25, 9, 9, 8, 7, 8, 8, 9, 9, 35, 11, 12, 12, 13, 13, 12, 12, 11],
  [0, 11, 12, 12, 14, 13, 12, 11, 11, 11, 9, 9, 8, 8, 8, 8, 8, 9, 35, 11, 12, 12, 14, 13, 12, 11, 11],
  [0, 11, 12, 13, 14, 13, 12, 11, 10, 2, 9, 8, 8, 6, 7, 8, 8, 9, 11, 9, 9, 9, 8, 8, 8, 8, 9, 34, 11, 12, 13, 14, 13, 12, 11, 10],
  [0, 11, 12, 12, 14, 13, 12, 12, 11, 11, 9, 9, 8, 8, 8, 8, 8, 9, 25, 9, 9, 8, 8, 8, 8, 9, 9, 35, 11, 12, 12, 14, 13, 12, 12, 11],
  [0, 11, 12, 13, 14, 13, 12, 11, 11, 2, 9, 8, 8, 6, 7, 8, 8, 9, 11, 9, 9, 9, 8, 8, 8, 8, 9, 35, 11, 12, 13, 14, 13, 12, 11, 11],
  [0, 11, 12, 13, 14, 13, 12, 12, 11, 2, 9, 8, 8, 6, 7, 8, 8, 9, 11, 9, 9, 9, 8, 8, 8, 8, 9, 25, 9, 9, 9, 8, 8, 8, 9, 9, 35, 11, 12, 13, 14, 13, 12, 12, 11],
  [0, 9, 10, 10, 10, 10, 10, 10, 10, 2, 9, 8, 8, 6, 7, 8, 8, 9, 11, 9, 9, 9, 8, 8, 8, 8, 9, 29, 9, 10, 10, 10, 10, 10, 10, 10],
  [0, 9, 10, 9, 10, 10, 10, 10, 10, 11, 9, 9, 8, 8, 8, 8, 8, 9, 29, 9, 10, 9, 10, 10, 10, 10, 10],
  [0, 9, 10, 9, 9, 10, 10, 10, 10, 10, 9, 9, 8, 7, 8, 8, 8, 9, 29, 9, 10, 9, 9, 10, 10, 10, 10],
  [0, 9, 10, 9, 9, 9, 10, 10, 10, 9, 9, 9, 8, 7, 7, 8, 8, 9, 29, 9, 10, 9, 9, 9, 10, 10, 10],
  [0, 9, 9, 9, 9, 10, 10, 10, 10, 7, 9, 8, 8, 7, 8, 8, 8, 9, 29, 9, 9, 9, 9, 10, 10, 10, 10],
  [0, 9, 9, 9, 9, 9, 10, 10, 10, 5, 9, 8, 8, 7, 7, 8, 8, 9, 29, 9, 9, 9, 9, 9, 10, 10, 10],
  [0, 9, 9, 9, 8, 9, 10, 10, 10, 2, 9, 8, 8, 6, 7, 8, 8, 9, 29, 9, 9, 9, 8, 9, 10, 10, 10],
  [0, 9, 9, 8, 8, 9, 10, 10, 10, 29, 9, 9, 8, 8, 9, 10, 10, 10],
  [0, 9, 9, 9, 8, 8, 8, 9, 10, 2, 9, 8, 8, 6, 7, 8, 8, 9, 11, 9, 9, 9, 8, 8, 8, 8, 9, 26, 9, 9, 9, 8, 8, 8, 9, 10],
  [0, 9, 9, 9, 8, 8, 8, 9, 9, 2, 9, 8, 8, 6, 7, 8, 8, 9, 11, 9, 9, 9, 8, 8, 8, 8, 9, 25, 9, 9, 9, 8, 8, 8, 9, 9],
  [0, 9, 9, 8, 8, 8, 8, 9, 10, 11, 9, 9, 8, 8, 8, 8, 8, 9, 26, 9, 9, 8, 8, 8, 8, 9, 10],
  [0, 9, 9, 9, 8, 8, 8, 8, 9, 2, 9, 8, 8, 6, 7, 8, 8, 9, 11, 9, 9, 9, 8, 8, 8, 8, 9],
  [0, 9, 9, 8, 8, 8, 8, 9, 9, 11, 9, 9, 8, 8, 8, 8, 8, 9, 25, 9, 9, 8, 8, 8, 8, 9, 9],
  [0, 9, 9, 8, 7, 8, 8, 9, 10, 10, 9, 9, 8, 7, 8, 8, 8, 9, 26, 9, 9, 8, 7, 8, 8, 9, 10],
  [0, 9, 9, 8, 8, 8, 8, 8, 9, 11, 9, 9, 8, 8, 8, 8, 8, 9],
  [0, 9, 9, 8, 7, 8, 8, 9, 9, 10, 9, 9, 8, 7, 8, 8, 8, 9, 25, 9, 9, 8, 7, 8, 8, 9, 9],
  [0, 9, 9, 8, 7, 7, 8, 9, 10, 9, 9, 9, 8, 7, 7, 8, 8, 9, 26, 9, 9, 8, 7, 7, 8, 9, 10],
  [0, 9, 8, 8, 7, 8, 8, 9, 10, 7, 9, 8, 8, 7, 8, 8, 8, 9, 26, 9, 8, 8, 7, 8, 8, 9, 10],
  [0, 9, 9, 8, 7, 8, 8, 8, 9, 10, 9, 9, 8, 7, 8, 8, 8, 9],
  [0, 9, 9, 8, 7, 7, 8, 9, 9, 9, 9, 9, 8, 7, 7, 8, 8, 9, 25, 9, 9, 8, 7, 7, 8, 9, 9],
  [0, 9, 8, 8, 7, 8, 8, 9, 9, 7, 9, 8, 8, 7, 8, 8, 8, 9, 25, 9, 8, 8, 7, 8, 8, 9, 9],
  [0, 9, 8, 8, 7, 7, 8, 9, 10, 5, 9, 8, 8, 7, 7, 8, 8, 9, 26, 9, 8, 8, 7, 7, 8, 9, 10],
  [0, 9, 9, 8, 7, 7, 8, 8, 9, 9, 9, 9, 8, 7, 7, 8, 8, 9],
  [0, 9, 8, 8, 7, 8, 8, 8, 9, 7, 9, 8, 8, 7, 8, 8, 8, 9],
  [0, 9, 8, 8, 7, 7, 8, 9, 9, 5, 9, 8, 8, 7, 7, 8, 8, 9, 25, 9, 8, 8, 7, 7, 8, 9, 9],
  [0, 9, 8, 8, 6, 7, 8, 9, 10, 2, 9, 8, 8, 6, 7, 8, 8, 9, 26, 9, 8, 8, 6, 7, 8, 9, 10],
  [0, 9, 8, 8, 7, 7, 8, 8, 9, 5, 9, 8, 8, 7, 7, 8, 8, 9],
  [0, 9, 8, 8, 6, 7, 8, 9, 9, 2, 9, 8, 8, 6, 7, 8, 8, 9, 25, 9, 8, 8, 6, 7, 8, 9, 9],
  [0, 9, 8, 7, 6, 7, 8, 9, 10, 26, 9, 8, 7, 6, 7, 8, 9, 10],
  [0, 9, 8, 8, 6, 7, 8, 8, 9, 2, 9, 8, 8, 6, 7, 8, 8, 9],
  [0, 9, 8, 7, 6, 7, 8, 9, 9, 25, 9, 8, 7, 6, 7, 8, 9, 9],
  [0, 9, 8, 7, 6, 7, 8, 8, 9],
  [1, 11, 10, 11, 11, 11, 11, 10, 10, 33, 11, 10, 11, 11, 11, 11, 10, 10],
  [1, 11, 10, 11, 11, 11, 11, 11, 10, 34, 11, 10, 11, 11, 11, 11, 11, 10],
  [1, 11, 11, 11, 11, 11, 11, 10, 10, 3, 9, 8, 7, 5, 6, 7, 8, 9, 33, 11, 11, 11, 11, 11, 11, 10, 10],
  [1, 11, 10, 11, 11, 11, 11, 11, 11, 35, 11, 10, 11, 11, 11, 11, 11, 11],
  [1, 11, 11, 11, 11, 11, 11, 11, 10, 3, 9, 8, 7, 5, 6, 7, 8, 9, 34, 11, 11, 11, 11, 11, 11, 11, 10],
  [1, 11, 11, 11, 12, 11, 11, 10, 10, 6, 9, 8, 7, 6, 6, 7, 8, 9, 33, 11, 11, 11, 12, 11, 11, 10, 10],
  [1, 11, 11, 11, 11, 11, 11, 11, 11, 3, 9, 8, 7, 5, 6, 7, 8, 9, 35, 11, 11, 11, 11, 11, 11, 11, 11],
  [1, 11, 11, 11, 12, 11, 11, 11, 10, 6, 9, 8, 7, 6, 6, 7, 8, 9, 34, 11, 11, 11, 12, 11, 11, 11, 10],
  [1, 11, 11, 11, 12, 12, 11, 10, 10, 8, 9, 8, 7, 6, 7, 7, 8, 9, 33, 11, 11, 11, 12, 12, 11, 10, 10],
  [1, 11, 11, 12, 12, 11, 11, 10, 10, 9, 9, 8, 8, 6, 6, 7, 8, 9, 33, 11, 11, 12, 12, 11, 11, 10, 10],
  [1, 11, 11, 11, 12, 11, 11, 11, 11, 6, 9, 8, 7, 6, 6, 7, 8, 9, 35, 11, 11, 11, 12, 11, 11, 11, 11],
  [1, 11, 11, 11, 12, 12, 11, 11, 10, 8, 9, 8, 7, 6, 7, 7, 8, 9, 34, 11, 11, 11, 12, 12, 11, 11, 10],
  [1, 11, 11, 12, 12, 11, 11, 11, 10, 9, 9, 8, 8, 6, 6, 7, 8, 9, 34, 11, 11, 12, 12, 11, 11, 11, 10],
  [1, 11, 11, 12, 12, 12, 11, 10, 10, 10, 9, 8, 8, 6, 7, 7, 8, 9, 33, 11, 11, 12, 12, 12, 11, 10, 10],
  [1, 11, 11, 11, 12, 12, 11, 11, 11, 8, 9, 8, 7, 6, 7, 7, 8, 9, 35, 11, 11, 11, 12, 12, 11, 11, 11],
  [1, 11, 11, 12, 12, 11, 11, 11, 11, 9, 9, 8, 8, 6, 6, 7, 8, 9, 35, 11, 11, 12, 12, 11, 11, 11, 11],
  [1, 11, 11, 12, 12, 12, 11, 11, 10, 10, 9, 8, 8, 6, 7, 7, 8, 9, 34, 11, 11, 12, 12, 12, 11, 11, 10],
  [1, 11, 11, 12, 13, 12, 11, 10, 10, 11, 9, 8, 8, 7, 7, 7, 8, 9, 33, 11, 11, 12, 13, 12, 11, 10, 10],
  [1, 11, 11, 12, 12, 12, 11, 11, 11, 10, 9, 8, 8, 6, 7, 7, 8, 9, 35, 11, 11, 12, 12, 12, 11, 11, 11],
  [1, 11, 11, 12, 13, 12, 11, 11, 10, 11, 9, 8, 8, 7, 7, 7, 8, 9, 34, 11, 11, 12, 13, 12, 11, 11, 10],
  [1, 11, 12, 12, 13, 12, 11, 10, 10, 3, 9, 8, 7, 5, 6, 7, 8, 9, 11, 9, 9, 8, 7, 7, 7, 8, 9, 33, 11, 12, 12, 13, 12, 11, 10, 10],
  [1, 11, 11, 12, 13, 12, 11, 11, 11, 11, 9, 8, 8, 7, 7, 7, 8, 9, 35, 11, 11, 12, 13, 12, 11, 11, 11],
  [1, 11, 12, 12, 13, 12, 11, 11, 10, 3, 9, 8, 7, 5, 6, 7, 8, 9, 11, 9, 9, 8, 7, 7, 7, 8, 9, 34, 11, 12, 12, 13, 12, 11, 11, 10],
  [1, 11, 12, 12, 13, 12, 11, 11, 11, 3, 9, 8, 7, 5, 6, 7, 8, 9, 11, 9, 9, 8, 7, 7, 7, 8, 9, 35, 11, 12, 12, 13, 12, 11, 11, 11],
  [1, 11, 11, 12, 13, 13, 13, 12, 11, 27, 9, 8, 8, 7, 8, 9, 9, 9, 35, 11, 11, 12, 13, 13, 13, 12, 11],
  [1, 11, 12, 12, 13, 13, 13, 12, 11, 3, 9, 8, 7, 5, 6, 7, 8, 9, 27, 9, 9, 8, 7, 8, 9, 9, 9, 35, 11, 12, 12, 13, 13, 13, 12, 11],
  [1, 11, 12, 12, 14, 13, 13, 12, 11, 6, 9, 8, 7, 6, 6, 7, 8, 9, 27, 9, 9, 8, 8, 8, 9, 9, 9, 35, 11, 12, 12, 14, 13, 13, 12, 11],
  [1, 11, 12, 12, 14, 14, 13, 12, 11, 8, 9, 8, 7, 6, 7, 7, 8, 9, 27, 9, 9, 8, 8, 9, 9, 9, 9, 35, 11, 12, 12, 14, 14, 13, 12, 11],
  [1, 11, 12, 13, 14, 13, 13, 12, 11, 9, 9, 8, 8, 6, 6, 7, 8, 9, 27, 9, 9, 9, 8, 8, 9, 9, 9, 35, 11, 12, 13, 14, 13, 13, 12, 11],
  [1, 11, 12, 13, 14, 14, 13, 12, 11, 10, 9, 8, 8, 6, 7, 7, 8, 9, 27, 9, 9, 9, 8, 9, 9, 9, 9, 35, 11, 12, 13, 14, 14, 13, 12, 11],
  [1, 11, 12, 13, 15, 14, 13, 12, 11, 11, 9, 8, 8, 7, 7, 7, 8, 9, 27, 9, 9, 9, 9, 9, 9, 9, 9, 35, 11, 12, 13, 15, 14, 13, 12, 11],
  [1, 11, 13, 13, 15, 14, 13, 12, 11, 3, 9, 8, 7, 5, 6, 7, 8, 9, 11, 9, 9, 8, 7, 7, 7, 8, 9, 27, 9, 10, 9, 9, 9, 9, 9, 9, 35, 11, 13, 13, 15, 14, 13, 12, 11],
  [1, 9, 10, 9, 9, 9, 9, 10, 10, 3, 9, 8, 7, 5, 6, 7, 8, 9, 11, 9, 9, 8, 7, 7, 7, 8, 9, 29, 9, 10, 9, 9, 9, 9, 10, 10],
  [1, 9, 10, 9, 9, 9, 9, 9, 10, 3, 9, 8, 7, 5, 6, 7, 8, 9, 11, 9, 9, 8, 7, 7, 7, 8, 9, 28, 9, 10, 9, 9, 9, 9, 9, 10],
  [1, 9, 9, 9, 9, 9, 9, 10, 10, 11, 9, 8, 8, 7, 7, 7, 8, 9, 29, 9, 9, 9, 9, 9, 9, 10, 10],
  [1, 9, 10, 9, 9, 9, 9, 9, 9, 3, 9, 8, 7, 5, 6, 7, 8, 9, 11, 9, 9, 8, 7, 7, 7, 8, 9, 27, 9, 10, 9, 9, 9, 9, 9, 9],
  [1, 9, 9, 9, 9, 9, 9, 9, 10, 11, 9, 8, 8, 7, 7, 7, 8, 9, 28, 9, 9, 9, 9, 9, 9, 9, 10],
  [1, 9, 9, 9, 8, 9, 9, 10, 10, 10, 9, 8, 8, 6, 7, 7, 8, 9, 29, 9, 9, 9, 8, 9, 9, 10, 10],
  [1, 9, 9, 9, 9, 9, 9, 9, 9, 11, 9, 8, 8, 7, 7, 7, 8, 9, 27, 9, 9, 9, 9, 9, 9, 9, 9],
  [1, 9, 9, 9, 8, 9, 9, 9, 10, 10, 9, 8, 8, 6, 7, 7, 8, 9, 28, 9, 9, 9, 8, 9, 9, 9, 10],
  [1, 9, 9, 9, 8, 8, 9, 10, 10, 9, 9, 8, 8, 6, 6, 7, 8, 9, 29, 9, 9, 9, 8, 8, 9, 10, 10],
  [1, 9, 9, 8, 8, 9, 9, 10, 10, 8, 9, 8, 7, 6, 7, 7, 8, 9, 29, 9, 9, 8, 8, 9, 9, 10, 10],
  [1, 9, 9, 9, 8, 9, 9, 9, 9, 10, 9, 8, 8, 6, 7, 7, 8, 9, 27, 9, 9, 9, 8, 9, 9, 9, 9],
  [1, 9, 9, 9, 8, 8, 9, 9, 10, 9, 9, 8, 8, 6, 6, 7, 8, 9, 28, 9, 9, 9, 8, 8, 9, 9, 10],
  [1, 9, 9, 8, 8, 9, 9, 9, 10, 8, 9, 8, 7, 6, 7, 7, 8, 9, 28, 9, 9, 8, 8, 9, 9, 9, 10],
  [1, 9, 9, 8, 8, 8, 9, 10, 10, 6, 9, 8, 7, 6, 6, 7, 8, 9, 29, 9, 9, 8, 8, 8, 9, 10, 10],
  [1, 9, 9, 9, 8, 8, 9, 9, 9, 9, 9, 8, 8, 6, 6, 7, 8, 9, 27, 9, 9, 9, 8, 8, 9, 9, 9],
  [1, 9, 9, 8, 8, 9, 9, 9, 9, 8, 9, 8, 7, 6, 7, 7, 8, 9, 27, 9, 9, 8, 8, 9, 9, 9, 9],
  [1, 9, 9, 8, 8, 8, 9, 9, 10, 6, 9, 8, 7, 6, 6, 7, 8, 9, 28, 9, 9, 8, 8, 8, 9, 9, 10],
  [1, 9, 9, 8, 7, 8, 9, 10, 10, 3, 9, 8, 7, 5, 6, 7, 8, 9, 29, 9, 9, 8, 7, 8, 9, 10, 10],
  [1, 9, 9, 8, 8, 8, 9, 9, 9, 6, 9, 8, 7, 6, 6, 7, 8, 9, 27, 9, 9, 8, 8, 8, 9, 9, 9],
  [1, 9, 9, 8, 7, 8, 9, 9, 10, 3, 9, 8, 7, 5, 6, 7, 8, 9, 28, 9, 9, 8, 7, 8, 9, 9, 10],
  [1, 9, 8, 8, 7, 8, 9, 10, 10, 29, 9, 8, 8, 7, 8, 9, 10, 10],
  [1, 9, 9, 8, 7, 8, 9, 9, 9, 3, 9, 8, 7, 5, 6, 7, 8, 9, 27, 9, 9, 8, 7, 8, 9, 9, 9],
  [1, 9, 8, 8, 7, 8, 9, 9, 10, 28, 9, 8, 8, 7, 8, 9, 9, 10],
  [1, 9, 8, 8, 7, 8, 9, 9, 9, 27, 9, 8, 8, 7, 8, 9, 9, 9],
  [1, 9, 9, 8, 7, 7, 7, 8, 9, 3, 9, 8, 7, 5, 6, 7, 8, 9, 11, 9, 9, 8, 7, 7, 7, 8, 9],
  [1, 9, 8, 8, 7, 7, 7, 8, 9, 11, 9, 8, 8, 7, 7, 7, 8, 9],
  [1, 9, 8, 8, 6, 7, 7, 8, 9, 10, 9, 8, 8, 6, 7, 7, 8, 9],
  [1, 9, 8, 8, 6, 6, 7, 8, 9, 9, 9, 8, 8, 6, 6, 7, 8, 9],
  [1, 9, 8, 7, 6, 7, 7, 8, 9, 8, 9, 8, 7, 6, 7, 7, 8, 9],
  [1, 9, 8, 7, 6, 6, 7, 8, 9, 6, 9, 8, 7, 6, 6, 7, 8, 9],
  [1, 9, 8, 7, 5, 6, 7, 8, 9, 3, 9, 8, 7, 5, 6, 7, 8, 9],
  [1, 9, 7, 7, 5, 6, 7, 8, 9],
  [2, 10, 10, 10, 10, 10, 11, 10, 10, 33, 10, 10, 10, 10, 10, 11, 10, 10],
  [2, 10, 10, 10, 10, 10, 11, 11, 10, 34, 10, 10, 10, 10, 10, 11, 11, 10],
  [2, 10, 10, 10, 10, 11, 11, 10, 10, 0, 8, 7, 6, 4, 6, 7, 8, 9, 33, 10, 10, 10, 10, 11, 11, 10, 10],
  [2, 10, 10, 10, 10, 10, 11, 11, 11, 35, 10, 10, 10, 10, 10, 11, 11, 11],
  [2, 10, 10, 10, 10, 11, 11, 11, 10, 0, 8, 7, 6, 4, 6, 7, 8, 9, 34, 10, 10, 10, 10, 11, 11, 11, 10],
  [2, 10, 10, 10, 11, 11, 11, 10, 10, 4, 8, 7, 6, 5, 6, 7, 8, 9, 33, 10, 10, 10, 11, 11, 11, 10, 10],
  [2, 10, 10, 10, 10, 11, 11, 11, 11, 0, 8, 7, 6, 4, 6, 7, 8, 9, 35, 10, 10, 10, 10, 11, 11, 11, 11],
  [2, 10, 10, 10, 11, 11, 11, 11, 10, 4, 8, 7, 6, 5, 6, 7, 8, 9, 34, 10, 10, 10, 11, 11, 11, 11, 10],
  [2, 10, 10, 11, 11, 11, 11, 10, 10, 7, 8, 7, 7, 5, 6, 7, 8, 9, 33, 10, 10, 11, 11, 11, 11, 10, 10],
  [2, 10, 11, 10, 11, 11, 11, 10, 10, 8, 8, 8, 6, 5, 6, 7, 8, 9, 33, 10, 11, 10, 11, 11, 11, 10, 10],
  [2, 10, 10, 10, 11, 11, 11, 11, 11, 4, 8, 7, 6, 5, 6, 7, 8, 9, 35, 10, 10, 10, 11, 11, 11, 11, 11],
  [2, 10, 10, 11, 11, 11, 11, 11, 10, 7, 8, 7, 7, 5, 6, 7, 8, 9, 34, 10, 10, 11, 11, 11, 11, 11, 10],
  [2, 10, 11, 10, 11, 11, 11, 11, 10, 8, 8, 8, 6, 5, 6, 7, 8, 9, 34, 10, 11, 10, 11, 11, 11, 11, 10],
  [2, 10, 11, 11, 11, 11, 11, 10, 10, 10, 8, 8, 7, 5, 6, 7, 8, 9, 33, 10, 11, 11, 11, 11, 11, 10, 10],
  [2, 10, 10, 11, 11, 11, 11, 11, 11, 7, 8, 7, 7, 5, 6, 7, 8, 9, 35, 10, 10, 11, 11, 11, 11, 11, 11],
  [2, 10, 11, 10, 11, 11, 11, 11, 11, 8, 8, 8, 6, 5, 6, 7, 8, 9, 35, 10, 11, 10, 11, 11, 11, 11, 11],
  [2, 10, 11, 11, 11, 11, 11, 11, 10, 10, 8, 8, 7, 5, 6, 7, 8, 9, 34, 10, 11, 11, 11, 11, 11, 11, 10],
  [2, 10, 11, 11, 12, 11, 11, 10, 10, 11, 8, 8, 7, 6, 6, 7, 8, 9, 33, 10, 11, 11, 12, 11, 11, 10, 10],
  [2, 10, 11, 11, 11, 11, 11, 11, 11, 10, 8, 8, 7, 5, 6, 7, 8, 9, 35, 10, 11, 11, 11, 11, 11, 11, 11],
  [2, 10, 11, 11, 12, 11, 11, 11, 10, 11, 8, 8, 7, 6, 6, 7, 8, 9, 34, 10, 11, 11, 12, 11, 11, 11, 10],
  [2, 10, 11, 11, 12, 12, 11, 10, 10, 0, 8, 7, 6, 4, 6, 7, 8, 9, 11, 8, 8, 7, 6, 7, 7, 8, 9, 33, 10, 11, 11, 12, 12, 11, 10, 10],
  [2, 10, 11, 11, 12, 11, 11, 11, 11, 11, 8, 8, 7, 6, 6, 7, 8, 9, 35, 10, 11, 11, 12, 11, 11, 11, 11],
  [2, 10, 11, 11, 12, 12, 11, 11, 10, 0, 8, 7, 6, 4, 6, 7, 8, 9, 11, 8, 8, 7, 6, 7, 7, 8, 9, 34, 10, 11, 11, 12, 12, 11, 11, 10],
  [2, 10, 11, 11, 12, 12, 11, 11, 11, 0, 8, 7, 6, 4, 6, 7, 8, 9, 11, 8, 8, 7, 6, 7, 7, 8, 9, 35, 10, 11, 11, 12, 12, 11, 11, 11],
  [2, 12, 12, 13, 14, 13, 13, 12, 11, 30, 10, 9, 9, 8, 8, 9, 9, 9, 35, 12, 12, 13, 14, 13, 13, 12, 11],
  [2, 12, 12, 13, 14, 14, 13, 12, 11, 0, 8, 7, 6, 4, 6, 7, 8, 9, 30, 10, 9, 9, 8, 9, 9, 9, 9, 35, 12, 12, 13, 14, 14, 13, 12, 11],
  [2, 12, 12, 13, 15, 14, 13, 12, 11, 4, 8, 7, 6, 5, 6, 7, 8, 9, 30, 10, 9, 9, 9, 9, 9, 9, 9, 35, 12, 12, 13, 15, 14, 13, 12, 11],
  [2, 12, 12, 14, 15, 14, 13, 12, 11, 7, 8, 7, 7, 5, 6, 7, 8, 9, 30, 10, 9, 10, 9, 9, 9, 9, 9, 35, 12, 12, 14, 15, 14, 13, 12, 11],
  [2, 12, 13, 13, 15, 14, 13, 12, 11, 8, 8, 8, 6, 5, 6, 7, 8, 9, 30, 10, 10, 9, 9, 9, 9, 9, 9, 35, 12, 13, 13, 15, 14, 13, 12, 11],
  [2, 12, 13, 14, 15, 14, 13, 12, 11, 10, 8, 8, 7, 5, 6, 7, 8, 9, 30, 10, 10, 10, 9, 9, 9, 9, 9, 35, 12, 13, 14, 15, 14, 13, 12, 11],
  [2, 12, 13, 14, 16, 14, 13, 12, 11, 11, 8, 8, 7, 6, 6, 7, 8, 9, 30, 10, 10, 10, 10, 9, 9, 9, 9, 35, 12, 13, 14, 16, 14, 13, 12, 11],
  [2, 12, 13, 14, 16, 15, 13, 12, 11, 0, 8, 7, 6, 4, 6, 7, 8, 9, 11, 8, 8, 7, 6, 7, 7, 8, 9, 30, 10, 10, 10, 10, 10, 9, 9, 9, 35, 12, 13, 14, 16, 15, 13, 12, 11],
  [2, 10, 10, 10, 10, 10, 9, 10, 10, 0, 8, 7, 6, 4, 6, 7, 8, 9, 11, 8, 8, 7, 6, 7, 7, 8, 9, 32, 10, 10, 10, 10, 10, 9, 10, 10],
  [2, 10, 10, 10, 10, 10, 9, 9, 10, 0, 8, 7, 6, 4, 6, 7, 8, 9, 11, 8, 8, 7, 6, 7, 7, 8, 9, 31, 10, 10, 10, 10, 10, 9, 9, 10],
  [2, 10, 10, 10, 10, 9, 9, 10, 10, 11, 8, 8, 7, 6, 6, 7, 8, 9, 32, 10, 10, 10, 10, 9, 9, 10, 10],
  [2, 10, 10, 10, 10, 10, 9, 9, 9, 0, 8, 7, 6, 4, 6, 7, 8, 9, 11, 8, 8, 7, 6, 7, 7, 8, 9, 30, 10, 10, 10, 10, 10, 9, 9, 9],
  [2, 10, 10, 10, 10, 9, 9, 9, 10, 11, 8, 8, 7, 6, 6, 7, 8, 9, 31, 10, 10, 10, 10, 9, 9, 9, 10],
  [2, 10, 10, 10, 9, 9, 9, 10, 10, 10, 8, 8, 7, 5, 6, 7, 8, 9, 32, 10, 10, 10, 9, 9, 9, 10, 10],
  [2, 10, 10, 10, 10, 9, 9, 9, 9, 11, 8, 8, 7, 6, 6, 7, 8, 9, 30, 10, 10, 10, 10, 9, 9, 9, 9],
  [2, 10, 10, 10, 9, 9, 9, 9, 10, 10, 8, 8, 7, 5, 6, 7, 8, 9, 31, 10, 10, 10, 9, 9, 9, 9, 10],
  [2, 10, 10, 9, 9, 9, 9, 10, 10, 8, 8, 8, 6, 5, 6, 7, 8, 9, 32, 10, 10, 9, 9, 9, 9, 10, 10],
  [2, 10, 9, 10, 9, 9, 9, 10, 10, 7, 8, 7, 7, 5, 6, 7, 8, 9, 32, 10, 9, 10, 9, 9, 9, 10, 10],
  [2, 10, 10, 10, 9, 9, 9, 9, 9, 10, 8, 8, 7, 5, 6, 7, 8, 9, 30, 10, 10, 10, 9, 9, 9, 9, 9],
  [2, 10, 10, 9, 9, 9, 9, 9, 10, 8, 8, 8, 6, 5, 6, 7, 8, 9, 31, 10, 10, 9, 9, 9, 9, 9, 10],
  [2, 10, 9, 10, 9, 9, 9, 9, 10, 7, 8, 7, 7, 5, 6, 7, 8, 9, 31, 10, 9, 10, 9, 9, 9, 9, 10],
  [2, 10, 9, 9, 9, 9, 9, 10, 10, 4, 8, 7, 6, 5, 6, 7, 8, 9, 32, 10, 9, 9, 9, 9, 9, 10, 10],
  [2, 10, 10, 9, 9, 9, 9, 9, 9, 8, 8, 8, 6, 5, 6, 7, 8, 9, 30, 10, 10, 9, 9, 9, 9, 9, 9],
  [2, 10, 9, 10, 9, 9, 9, 9, 9, 7, 8, 7, 7, 5, 6, 7, 8, 9, 30, 10, 9, 10, 9, 9, 9, 9, 9],
  [2, 10, 9, 9, 9, 9, 9, 9, 10, 4, 8, 7, 6, 5, 6, 7, 8, 9, 31, 10, 9, 9, 9, 9, 9, 9, 10],
  [2, 10, 9, 9, 8, 9, 9, 10, 10, 0, 8, 7, 6, 4, 6, 7, 8, 9, 32, 10, 9, 9, 8, 9, 9, 10, 10],
  [2, 10, 9, 9, 9, 9, 9, 9, 9, 4, 8, 7, 6, 5, 6, 7, 8, 9, 30, 10, 9, 9, 9, 9, 9, 9, 9],
  [2, 10, 9, 9, 8, 9, 9, 9, 10, 0, 8, 7, 6, 4, 6, 7, 8, 9, 31, 10, 9, 9, 8, 9, 9, 9, 10],
  [2, 10, 9, 9, 8, 8, 9, 10, 10, 32, 10, 9, 9, 8, 8, 9, 10, 10],
  [2, 10, 9, 9, 8, 9, 9, 9, 9, 0, 8, 7, 6, 4, 6, 7, 8, 9, 30, 10, 9, 9, 8, 9, 9, 9, 9],
  [2, 10, 9, 9, 8, 8, 9, 9, 10, 31, 10, 9, 9, 8, 8, 9, 9, 10],
  [2, 10, 9, 9, 8, 8, 9, 9, 9, 30, 10, 9, 9, 8, 8, 9, 9, 9],
  [2, 8, 8, 7, 6, 7, 7, 8, 9, 0, 8, 7, 6, 4, 6, 7, 8, 9, 11, 8, 8, 7, 6, 7, 7, 8, 9],
  [2, 8, 8, 7, 6, 6, 7, 8, 9, 11, 8, 8, 7, 6, 6, 7, 8, 9],
  [2, 8, 8, 7, 5, 6, 7, 8, 9, 10, 8, 8, 7, 5, 6, 7, 8, 9],
  [2, 8, 8, 6, 5, 6, 7, 8, 9, 8, 8, 8, 6, 5, 6, 7, 8, 9],
  [2, 8, 7, 7, 5, 6, 7, 8, 9, 7, 8, 7, 7, 5, 6, 7, 8, 9],
  [2, 8, 7, 6, 5, 6, 7, 8, 9, 4, 8, 7, 6, 5, 6, 7, 8, 9],
  [2, 8, 7, 6, 4, 6, 7, 8, 9, 0, 8, 7, 6, 4, 6, 7, 8, 9],
  [2, 8, 7, 6, 4, 5, 7, 8, 9]]

/-- Undo the shift by 10. -/
def decode (l : List ℕ) : List ℤ := l.map fun x => (x : ℤ) - 10

/-- Read the class of a row. -/
def rowC (r : List ℕ) : ℕ := r.headD 0

/-- Read the root of a row. -/
def rowV (r : List ℕ) : List ℤ := decode ((r.drop 1).take 8)

/-- Read the steps (index and root) from a list of numbers, at most `n` of them. -/
def rowSteps : ℕ → List ℕ → List (ℕ × List ℤ)
  | 0, _ => []
  | _ + 1, [] => []
  | n + 1, g :: t => (g, decode (t.take 8)) :: rowSteps n (t.drop 8)

/-- Read the steps of a row (at most four). -/
def rowS (r : List ℕ) : List (ℕ × List ℤ) := rowSteps 4 (r.drop 9)

/-- The patterns of class `c`. -/
def Pc (c : ℕ) : List (List ℤ) := PcL.getD c []

/-- The patterns of class `c` against the second four. -/
def Qc (c : ℕ) : List (List ℤ) := QcL.getD c []

/-- The representative of class `c`. -/
def repOf (c : ℕ) : V := repsL.getD c 0

/-- Class `c`: the roots outside the fours whose `fpat` is one of the 8 patterns `Pc c`. -/
def Cls (c : ℕ) : Set V := {v | v ∈ restL ∧ fpat v ∈ Pc c}

theorem cls_rest {c : ℕ} {v : V} (h : v ∈ Cls c) : v ∈ Rest := (mem_restL v).1 h.1

theorem ncard_list (L : List V) (hL : L.Nodup) (Q : V → Prop) [DecidablePred Q] :
    {v | v ∈ L ∧ Q v}.ncard = (L.filter fun v => decide (Q v)).length := by
  have : {v | v ∈ L ∧ Q v} = ↑((L.filter fun v => decide (Q v)).toFinset) := by
    ext v; simp
  rw [this, Set.ncard_coe_finset, List.toFinset_card_of_nodup (hL.filter _)]

/-- **(2) Sizes.** Each class has 64 roots; the three patterns sets have 8 each and are disjoint;
the classes cover the 192 and are pairwise disjoint. -/
theorem cls_card : ∀ c < 3, (Cls c).ncard = 64 := by
  have key : ∀ c < 3, (restL.filter fun v => decide (fpat v ∈ Pc c)).length = 64 := by
    decide +kernel
  intro c hc
  have := ncard_list restL restL_nodup (fun v => fpat v ∈ Pc c)
  exact this.trans (key c hc)

theorem Pc_disjoint : ∀ a < 3, ∀ b < 3, ∀ p ∈ Pc a, p ∈ Pc b → a = b := by decide +kernel

theorem cls_disjoint {a b : ℕ} (ha : a < 3) (hb : b < 3) (hab : a ≠ b) : Disjoint (Cls a) (Cls b) := by
  rw [Set.disjoint_left]
  intro v hva hvb
  exact hab (Pc_disjoint a ha b hb _ hva.2 hvb.2)

theorem cls_cover : ∀ v ∈ restL, fpat v ∈ Pc 0 ∨ fpat v ∈ Pc 1 ∨ fpat v ∈ Pc 2 := by decide +kernel

theorem cls_union : Rest = Cls 0 ∪ Cls 1 ∪ Cls 2 := by
  ext v
  constructor
  · intro hv
    have hl := (mem_restL v).2 hv
    rcases cls_cover v hl with h | h | h
    · exact Or.inl (Or.inl ⟨hl, h⟩)
    · exact Or.inl (Or.inr ⟨hl, h⟩)
    · exact Or.inr ⟨hl, h⟩
  · rintro ((h | h) | h) <;> exact cls_rest h

theorem pattern_sizes : ∀ c < 3, (Pc c).Nodup ∧ (Pc c).length = 8 ∧ (Qc c).Nodup ∧ (Qc c).length = 8 := by
  decide +kernel

/-- The mirrors keep the pattern class. (192 roots against the 48 mirrors.) -/
theorem fpat_blind : ∀ r ∈ blindD, fpat r = [0, 0, 0, 0] := by decide +kernel

/-- The mirrors of the first four keep the pattern class: a check of 24 patterns against the 24
mirrors, 3 classes (no root is touched, only patterns). -/
theorem fpat_F_check : ∀ f ∈ Pc 0 ++ Pc 1 ++ Pc 2, ∀ r ∈ first4L, ∀ c < 3,
    (mirF (a4 r) (fpat r) f ∈ Pc c ↔ f ∈ Pc c) := by
  decide +kernel

/-- **Every mirror of a four keeps the pattern class.** -/
theorem fpat_inv : ∀ v ∈ restL, ∀ r ∈ gensL, ∀ c < 3, (fpat (mir r v) ∈ Pc c ↔ fpat v ∈ Pc c) := by
  intro v hv r hr c hc
  have hall : fpat v ∈ Pc 0 ++ Pc 1 ++ Pc 2 := by
    simp only [List.mem_append]
    rcases cls_cover v hv with h | h | h <;> tauto
  rcases List.mem_append.1 hr with hr | hr
  · have hF : isF r := ((mem_first4L r).1 hr).2
    rw [fpat_mir, pairD_dot v r hF]
    exact fpat_F_check _ hall r hr c hc
  · rw [fpat_mir, fpat_blind r hr]
    simp [fpat]

theorem cls_step {c : ℕ} (hc : c < 3) {v w : V} (hv : v ∈ Cls c) (h : Link v w) : w ∈ Cls c := by
  obtain ⟨r, hr, rfl⟩ := h
  have hrest := mir_rest hr (cls_rest hv)
  refine ⟨(mem_restL _).2 hrest, ?_⟩
  exact (fpat_inv v hv.1 r ((mem_gensL r).2 hr) c hc).2 hv.2

theorem rep_mem : ∀ c < 3, repOf c ∈ restL ∧ fpat (repOf c) ∈ Pc c := by decide +kernel

/-- **A root is told apart by its two patterns.** -/
def keyOf (v : V) : List ℤ × List ℤ := (fpat v, bpat v)

theorem keys_nodup : (restL.map keyOf).Nodup := by decide +kernel

theorem key_inj : ∀ v ∈ restL, ∀ w ∈ restL, keyOf v = keyOf w → v = w := fun _ hv _ hw h =>
  List.inj_on_of_nodup_map keys_nodup hv hw h

theorem key_range : ∀ c < 3, ∀ v ∈ restL, fpat v ∈ Pc c → bpat v ∈ Qc c := by decide +kernel

theorem key_surj : ∀ c < 3, ∀ p ∈ Pc c, ∀ q ∈ Qc c, (p, q) ∈ restL.map keyOf := by decide +kernel

/-- **(3) Each class is 8 x 8.** For each class the pair of patterns is a bijection from the 64
roots of the class onto the product of the 8 `fpat`-patterns and the 8 `bpat`-patterns. -/
theorem cls_product : ∀ c < 3, Set.BijOn keyOf (Cls c) {x | x.1 ∈ Pc c ∧ x.2 ∈ Qc c} := by
  intro c hc
  refine ⟨fun v hv => ⟨hv.2, key_range c hc v hv.1 hv.2⟩, fun v hv w hw h =>
    key_inj v hv.1 w hw.1 h, fun x hx => ?_⟩
  obtain ⟨p, q⟩ := x
  have := key_surj c hc p hx.1 q hx.2
  obtain ⟨v, hv, hvx⟩ := List.mem_map.1 this
  have h1 : fpat v = p := congrArg Prod.fst hvx
  refine ⟨v, ⟨hv, ?_⟩, hvx⟩
  rw [h1]; exact hx.1

/-- The check behind the cover: each of the 192 roots has a row of `pathRows`, whose path of
mirrors of the fours leads from the class representative to it. -/
theorem cover_check : ∀ v ∈ restL, ∃ row ∈ pathRows, List.ofFn v = rowV row ∧ rowC row < 3 ∧
    fpat v ∈ Pc (rowC row) ∧ chainB (repOf (rowC row)) (rowS row) v = true := by
  decide +kernel

/-- **(2) The three classes are the three chain closures.** The roots reached from the
representative of class `c` by mirrors in roots of the first four or of the second four are exactly
the 64 roots of `Cls c`. -/
theorem orbit_eq (c : ℕ) (hc : c < 3) :
    {w | Relation.ReflTransGen Link (repOf c) w} = Cls c := by
  ext w
  constructor
  · intro h
    have h' : Relation.ReflTransGen Link (repOf c) w := h
    clear h
    induction h' with
    | refl => exact ⟨(rep_mem c hc).1, (rep_mem c hc).2⟩
    | tail _ hl ih => exact cls_step hc ih hl
  · intro hw
    obtain ⟨row, _, hrow, hlt, hf, hch⟩ := cover_check w hw.1
    have hrc : rowC row = c := Pc_disjoint _ hlt c hc _ hf hw.2
    rw [hrc] at hch
    exact chainB_sound _ _ _ hch

/-- The class of the root of node 1 (the simple root `α₁`) is class 0. -/
theorem node_one_in_cls_zero : (![1, 0, 0, 0, 0, 0, 0, 0] : V) ∈ Cls 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

/-! ## (4) The symmetry that cycles the three classes -/

/-- The 8 x 8 integer matrix of the symmetry on root coefficients (found by the calculator as the
triality that turns the three outer nodes of each four round; checked below, not derived). -/
def Tm : Matrix (Fin 8) (Fin 8) ℤ := !![
  1, 0, 0, 0, 0, 1, -2, 0;
  0, 0, 1, 0, 0, 1, -3, 0;
  1, 0, 0, 0, 1, 1, -4, 0;
  1, 0, 0, 1, 0, 2, -6, 0;
  1, 1, 0, 0, 0, 2, -5, 0;
  1, 0, 0, 0, 0, 2, -4, 0;
  0, 0, 0, 0, 0, 2, -3, 0;
  0, 0, 0, 0, 0, 1, -2, 1]

/-- It keeps the diagram's form. -/
theorem Tm_isometry : Tmᵀ * E8 * Tm = E8 := by
  rw [E8_eq]; decide +kernel

/-- It has order three. -/
theorem Tm_cube : Tm * Tm * Tm = 1 := by decide +kernel

theorem Tm_ne_one : Tm ≠ 1 := by decide +kernel

/-- `Tm` carries each of the 240 roots to a root (240 written out images looked up in the list). -/
theorem T_roots_check : ∀ v ∈ rootList (k := 8) P8,
    List.ofFn (Tm *ᵥ v) ∈ (rootList (k := 8) P8).map List.ofFn := by decide +kernel

theorem T_root {v : V} (h : IsRoot E8 v) : IsRoot E8 (Tm *ᵥ v) := by
  obtain ⟨w, hw, hwe⟩ := List.mem_map.1 (T_roots_check v (cert8.mem_rootList.1 h))
  have : w = Tm *ᵥ v := List.ofFn_injective hwe
  rw [← this]
  exact cert8.mem_rootList.2 hw

theorem T_cube (v : V) : Tm *ᵥ (Tm *ᵥ (Tm *ᵥ v)) = v := by
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Tm_cube, Matrix.one_mulVec]

theorem T_first4 : ∀ v ∈ first4L, isF (Tm *ᵥ v) := by decide +kernel

theorem T_blind : ∀ v ∈ blindD, ∀ r ∈ first4L, pairD (Tm *ᵥ v) r = 0 := by decide +kernel

theorem T_G {v : V} (h : v ∈ Gset) : Tm *ᵥ v ∈ Gset := by
  rcases h with h | h
  · exact Or.inl ⟨T_root h.1, T_first4 v ((mem_first4L v).2 h)⟩
  · refine Or.inr ⟨T_root h.1, fun r hr => ?_⟩
    have hb : v ∈ blindD := by rw [blindD_eq]; exact (mem_blindL v).2 h
    rw [← pairD_eq]
    exact T_blind v hb r ((mem_first4L r).2 hr)

theorem T_G_rev {v : V} (h : Tm *ᵥ v ∈ Gset) : v ∈ Gset := by
  have := T_G (T_G h)
  rwa [T_cube] at this

theorem bij_of_cube {S S' : Set V} (h : ∀ v ∈ S, Tm *ᵥ v ∈ S')
    (h' : ∀ v ∈ S', Tm *ᵥ (Tm *ᵥ v) ∈ S) : Set.BijOn (fun v => Tm *ᵥ v) S S' := by
  refine ⟨h, fun a _ b _ hab => ?_, fun y hy => ⟨Tm *ᵥ (Tm *ᵥ y), h' y hy, T_cube y⟩⟩
  have hab' : Tm *ᵥ a = Tm *ᵥ b := hab
  calc a = Tm *ᵥ (Tm *ᵥ (Tm *ᵥ a)) := (T_cube a).symm
    _ = Tm *ᵥ (Tm *ᵥ (Tm *ᵥ b)) := by rw [hab']
    _ = b := T_cube b

theorem T_pat : ∀ c < 3, ∀ v ∈ restL, fpat v ∈ Pc c → fpat (Tm *ᵥ v) ∈ Pc ((c + 1) % 3) := by
  decide +kernel

theorem T_cls {c : ℕ} (hc : c < 3) {v : V} (hv : v ∈ Cls c) : Tm *ᵥ v ∈ Cls ((c + 1) % 3) := by
  have hr := cls_rest hv
  have hrest : Tm *ᵥ v ∈ Rest := ⟨T_root hr.1, fun hG => hr.2 (T_G_rev hG)⟩
  exact ⟨(mem_restL _).2 hrest, T_pat c hc v hv.1 hv.2⟩

/-- **(4) The symmetry.** `Tm` keeps the form, has order three (that it is a product of E8's node mirrors is NOT stated here),
maps roots to roots, is a bijection of the first four and of the second four onto themselves, and
carries class `c` onto class `c + 1 mod 3` (so it cycles the three classes 0 → 1 → 2 → 0). -/
theorem triality_symmetry :
    Tmᵀ * E8 * Tm = E8 ∧ Tm * Tm * Tm = 1 ∧ Tm ≠ 1 ∧ (∀ v : V, IsRoot E8 v → IsRoot E8 (Tm *ᵥ v)) ∧
    Set.BijOn (fun v => Tm *ᵥ v) First4 First4 ∧
    Set.BijOn (fun v => Tm *ᵥ v) (Blind First4) (Blind First4) ∧
    (∀ c < 3, Set.BijOn (fun v => Tm *ᵥ v) (Cls c) (Cls ((c + 1) % 3))) := by
  have f4 : ∀ v ∈ First4, Tm *ᵥ v ∈ First4 := fun v hv =>
    ⟨T_root hv.1, T_first4 v ((mem_first4L v).2 hv)⟩
  have b4 : ∀ v ∈ Blind First4, Tm *ᵥ v ∈ Blind First4 := fun v hv => by
    have hb : v ∈ blindD := by rw [blindD_eq]; exact (mem_blindL v).2 hv
    refine ⟨T_root hv.1, fun r hr => ?_⟩
    rw [← pairD_eq]
    exact T_blind v hb r ((mem_first4L r).2 hr)
  refine ⟨Tm_isometry, Tm_cube, Tm_ne_one, fun v h => T_root h,
    bij_of_cube f4 (fun v hv => f4 _ (f4 v hv)), bij_of_cube b4 (fun v hv => b4 _ (b4 v hv)), ?_⟩
  intro c hc
  refine bij_of_cube (fun v hv => T_cls hc hv) (fun v hv => ?_)
  have h1 := T_cls (c := (c + 1) % 3) (by omega) hv
  have h2 := T_cls (c := ((c + 1) % 3 + 1) % 3) (by omega) h1
  have e : (((c + 1) % 3 + 1) % 3 + 1) % 3 = c := by omega
  rw [e] at h2
  exact h2

/-- **No product of mirrors in roots of the two fours carries class 0 to another class.** The
symmetry `Tm` takes the representative of class 0 to a root that those mirrors never reach from it
(the mirrors of the fours keep each class; `Tm` does not). -/
theorem T_not_in_fours : ¬ Relation.ReflTransGen Link (repOf 0) (Tm *ᵥ repOf 0) := by
  intro h
  have h1 : Tm *ᵥ repOf 0 ∈ Cls 0 := by
    rw [← orbit_eq 0 (by norm_num)]; exact h
  have h2 : Tm *ᵥ repOf 0 ∈ Cls 1 :=
    T_cls (c := 0) (by norm_num) ⟨(rep_mem 0 (by norm_num)).1, (rep_mem 0 (by norm_num)).2⟩
  exact Set.disjoint_left.1 (cls_disjoint (by norm_num : 0 < 3) (by norm_num : 1 < 3)
    (by norm_num)) h1 h2

/-! ## (5) The classes against the storeys and against the sixteen -/

/-- Roots of the class in storey `n` (cumulative), for `n = 0` to `8`. -/
def stL (c : ℕ) : List ℕ :=
  [[0, 2, 2, 4, 8, 16, 16, 32, 64], [0, 0, 0, 0, 0, 0, 16, 32, 64],
    [0, 0, 0, 0, 0, 0, 16, 32, 64]].getD c []

/-- Roots of the class in slab `n + 1`, for `n = 0` to `7`. -/
def slL (c : ℕ) : List ℕ :=
  [[2, 0, 2, 4, 8, 0, 16, 32], [0, 0, 0, 0, 0, 16, 16, 32], [0, 0, 0, 0, 0, 16, 16, 32]].getD c []

theorem cls_storey_set (c n : ℕ) : Cls c ∩ towerSet n =
    {v | v ∈ restL ∧ ((∀ j : Fin 8, n ≤ (j : ℕ) → v j = 0) ∧ fpat v ∈ Pc c)} := by
  ext v
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨h1, h4, h2⟩
  · rintro ⟨h1, hs, hf⟩
    exact ⟨⟨h1, hf⟩, restL_root h1, hs⟩

/-- **(5) Storeys.** The number of roots of each class that lie in storey `n`. -/
theorem cls_storey : ∀ c < 3, ∀ n ≤ 8, (Cls c ∩ towerSet n).ncard = (stL c).getD n 0 := by
  have key : ∀ c < 3, ∀ n < 9, (restL.filter fun v =>
      decide ((∀ j : Fin 8, n ≤ (j : ℕ) → v j = 0) ∧ fpat v ∈ Pc c)).length =
      (stL c).getD n 0 := by decide +kernel
  intro c hc n hn
  rw [cls_storey_set]
  exact (ncard_list restL restL_nodup _).trans (key c hc n (by omega))

/-- The number of roots of each class that first appear in slab `m + 1`. -/
theorem cls_slab : ∀ c < 3, ∀ m < 8, (Cls c ∩ slab (m + 1)).ncard = (slL c).getD m 0 := by
  have arith : ∀ c < 3, ∀ m < 8, (stL c).getD (m + 1) 0 - (stL c).getD m 0 = (slL c).getD m 0 := by
    decide +kernel
  intro c hc m hm
  have hsl : Cls c ∩ slab (m + 1) = (Cls c ∩ towerSet (m + 1)) \ (Cls c ∩ towerSet m) := by
    ext v
    simp only [slab, Nat.add_sub_cancel, Set.mem_inter_iff, Set.mem_sdiff]
    tauto
  have h := Set.ncard_sdiff (Set.inter_subset_inter_right (Cls c)
    (towerSet_mono (show m ≤ m + 1 by omega))) ((towerSet_finite m).subset Set.inter_subset_right)
  rw [hsl, h, cls_storey c hc (m + 1) (by omega), cls_storey c hc m (by omega)]
  exact arith c hc m hm

theorem up_set (c : ℕ) : Physics.Particles.Sixteen.Up ∩ Cls c =
    {v | v ∈ restL ∧ (v 5 = 1 ∧ v 6 = 0 ∧ v 7 = 0 ∧ fpat v ∈ Pc c)} := by
  ext v
  constructor
  · rintro ⟨hu, hl, hf⟩
    obtain ⟨_, h5, h6, h7⟩ := Physics.Particles.Sixteen.mem_Up.1 hu
    exact ⟨hl, h5, h6, h7, hf⟩
  · rintro ⟨hl, h5, h6, h7, hf⟩
    exact ⟨Physics.Particles.Sixteen.mem_Up.2 ⟨restL_root hl, h5, h6, h7⟩, hl, hf⟩

/-- **(5) The sixteen.** `Up` has 0 roots in class 0, 8 in class 1 and 8 in class 2: the sixteen do
not lie in one class; and each of its roots is in class 1 or class 2. -/
theorem up_split :
    (∀ c < 3, (Physics.Particles.Sixteen.Up ∩ Cls c).ncard = [0, 8, 8].getD c 0) ∧
    (∀ v ∈ Physics.Particles.Sixteen.Up, v ∈ Cls 1 ∨ v ∈ Cls 2) := by
  constructor
  · have key : ∀ c < 3, (restL.filter fun v =>
        decide (v 5 = 1 ∧ v 6 = 0 ∧ v 7 = 0 ∧ fpat v ∈ Pc c)).length = [0, 8, 8].getD c 0 := by
      decide +kernel
    intro c hc
    rw [up_set]
    exact (ncard_list restL restL_nodup _).trans (key c hc)
  · have key : ∀ v ∈ rootList (k := 8) P8, v 5 = 1 → v 6 = 0 → v 7 = 0 →
        (v ∈ restL ∧ (fpat v ∈ Pc 1 ∨ fpat v ∈ Pc 2)) := by decide +kernel
    intro v hv
    obtain ⟨hroot, h5, h6, h7⟩ := Physics.Particles.Sixteen.mem_Up.1 hv
    obtain ⟨hl, h | h⟩ := key v (cert8.mem_rootList.1 hroot) h5 h6 h7
    · exact Or.inl ⟨hl, h⟩
    · exact Or.inr ⟨hl, h⟩

end Physics.Tick.ThreeSixtyFours
