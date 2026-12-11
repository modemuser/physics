import Physics.Particles.ThreeAndFamilies
import Physics.Stack.Nine

/-!
# The 240 roots in ten pieces when chargeless roots are the links

**Records:** CRY-250
**Shows:**
- Shown (finite checks by `decide +kernel` over the 240 roots, lists of at most 240; no `sorry`, no new axiom, no `native_decide`).**
- §1 (`level_bound`, `level_sizes`, `piece_sizes`). The charge level of a root lies between -4 and 4; the numbers of roots at -4 to 4 are 3, 16, 30, 48, 46, 48, 30, 16, 3 (these add to 240); level nought is 40 colourless roots and 6 that are not (colour's six), `piece_sizes` lists the ten sizes 3, 16, 30, 48, 40, 6, 48,.
- §2 (`adj_level`, `joined_level`). A chargeless difference never changes the level: if two roots are joined, their levels are equal (the form is additive); so no chain of joins changes the level.
- §3 (the trees, `pm4_ok` to `p4_ok`, `piece_sound`). For each of the ten pieces (each level other than nought, the 40 colourless of level nought, the 6 of level nought that are not) a spanning tree is given as data: a first root and a list of pairs `(child, parent)`, each parent earlier in the list.
- §4 (`no_cross`, `colourless_kept`, `joined_iff`). At level nought, a colourless root and a root that is not colourless are never joined: the difference of a colourless root and a root of colour's six is never a root (2116 pairs of the 46, finite check).
**Does not show:**
- E8 and its node order. The *charge level* of a root is `lev v = 3 v₂ - 4 v₄ + 3 v₅` on the coefficients of the nodes 2, 4, 5 (three times the electric charge, first reading, `ChargeAbove.elecAVec`, `Sixteen.q3`; `lev_eq` shows they are the same function): a put-in (CRY-028), the model's reading, status "our reading".
**Rests on:** none (mathematics only)
-/

namespace Physics.Particles.ChargePieces

open Physics.E8.Storeys Matrix Relation
open Physics.Tick.ThreeSixtyFours (V pairD)
open Physics.Particles.ThreeAndFamilies (rl)

/-- Three times the charge: the electric charge's first reading, on the coefficients of nodes 2, 4, 5
(put in, CRY-028). -/
def lev (v : V) : ℤ := 3 * v 1 - 4 * v 3 + 3 * v 4

theorem lev_eq (v : V) : lev v = Physics.Particles.Sixteen.q3 v := rfl

theorem lev_sub (v w : V) : lev (w - v) = lev w - lev v := by
  simp only [lev, Pi.sub_apply]; ring

/-- Colourless: the pairings with the roots of nodes 1 and 3 are nought (put in: which nodes are colour). -/
def colourless (v : V) : Bool :=
  decide (pairD v ![1, 0, 0, 0, 0, 0, 0, 0] = 0 ∧ pairD v ![0, 0, 1, 0, 0, 0, 0, 0] = 0)

/-- Level `k` of the charge. -/
def lvl (k : ℤ) (v : V) : Bool := decide (lev v = k)

/-- Level nought, colourless: the second forty. -/
def p0c (v : V) : Bool := decide (lev v = 0) && colourless v

/-- Level nought, not colourless: colour's six. -/
def p0k (v : V) : Bool := decide (lev v = 0) && !colourless v

/-- A whole vector of form 2 (the plain test for a root). -/
def isR (v : V) : Bool := decide (pairD v v = 2)

theorem isR_iff (v : V) : isR v = true ↔ IsRoot E8 v := by
  unfold isR
  rw [decide_eq_true_iff, ← Physics.Tick.ThreeSixtyFours.pair_eq_D]
  exact (Physics.Stack.Nine.root_iff_norm_two v).symm

theorem pairD_neg_self (x : V) : pairD (-x) (-x) = pairD x x := by
  unfold pairD
  simp only [Pi.neg_apply]
  ring

/-- **Joined:** both are roots of E8 and their difference is a root of charge level nought. -/
def Adj (v w : V) : Prop := IsRoot E8 v ∧ IsRoot E8 w ∧ IsRoot E8 (w - v) ∧ lev (w - v) = 0

theorem Adj.symm {v w : V} (h : Adj v w) : Adj w v := by
  obtain ⟨hv, hw, hd, hl⟩ := h
  refine ⟨hw, hv, ?_, ?_⟩
  · have e : v - w = -(w - v) := by abel
    rw [← isR_iff] at hd ⊢
    unfold isR at hd ⊢
    rw [e, pairD_neg_self]; exact hd
  · have := lev_sub w v
    have h2 := lev_sub v w
    omega

/-! ## §1 The levels and their sizes -/

theorem level_bound : ∀ v ∈ rl, -4 ≤ lev v ∧ lev v ≤ 4 := by decide +kernel

/-- **The sizes of the levels.** Three times the charge, from -4 to 4: 3, 16, 30, 48, 46, 48, 30, 16, 3. -/
theorem level_sizes : ∀ kn ∈ [((-4 : ℤ), 3), (-3, 16), (-2, 30), (-1, 48), (0, 46), (1, 48), (2, 30),
    (3, 16), (4, 3)], (rl.filter fun v => lvl kn.1 v).length = kn.2 := by decide +kernel

theorem level_total : 3 + 16 + 30 + 48 + 46 + 48 + 30 + 16 + 3 = 240 := by norm_num

/-- **Level nought falls in two sizes:** 40 colourless and 6 not. -/
theorem nought_split : (rl.filter p0c).length = 40 ∧ (rl.filter p0k).length = 6 := by decide +kernel

/-! ## §2 A chargeless difference never changes the level -/

theorem adj_level {v w : V} (h : Adj v w) : lev v = lev w := by
  have := lev_sub v w
  have := h.2.2.2
  omega

theorem joined_symm {v w : V} (h : ReflTransGen Adj v w) : ReflTransGen Adj w v := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ hbc ih => exact ReflTransGen.head hbc.symm ih

theorem joined_level {v w : V} (h : ReflTransGen Adj v w) : lev v = lev w := by
  induction h with
  | refl => rfl
  | tail _ hb ih => exact ih.trans (adj_level hb)

/-! ## §4 (part) Level nought does not cross between colourless and colour's six -/

/-- The 46 roots of level nought. -/
def z0 : List V := rl.filter fun v => decide (lev v = 0)

/-- **No join across the split.** For two of the 46 roots of level nought, one colourless and one not,
the difference is not a root (46 x 46 pairs). -/
theorem no_cross : ∀ v ∈ z0, ∀ w ∈ z0, colourless v ≠ colourless w → isR (w - v) = false := by
  decide +kernel

theorem adj_colourless {v w : V} (h : Adj v w) (h0 : lev v = 0) : colourless v = colourless w := by
  by_contra hne
  have hv : v ∈ z0 := by
    unfold z0
    rw [List.mem_filter]
    exact ⟨Physics.Particles.Families.mem_rl.1 h.1, by simpa using h0⟩
  have hw : w ∈ z0 := by
    unfold z0
    rw [List.mem_filter]
    exact ⟨Physics.Particles.Families.mem_rl.1 h.2.1, by
      have := adj_level h
      simp only [decide_eq_true_eq]
      omega⟩
  have := no_cross v hv w hw hne
  have h3 := (isR_iff (w - v)).2 h.2.2.1
  rw [this] at h3
  exact absurd h3 (by decide)

theorem joined_inv {v w : V} (h : ReflTransGen Adj v w) :
    lev v = lev w ∧ (lev v = 0 → colourless v = colourless w) := by
  induction h with
  | refl => exact ⟨rfl, fun _ => rfl⟩
  | tail hab hbc ih =>
    rename_i b c
    have hl := adj_level hbc
    refine ⟨ih.1.trans hl, fun h0 => ?_⟩
    have h1 := ih.2 h0
    have h2 := adj_colourless hbc (ih.1 ▸ h0)
    exact h1.trans h2

/-! ## The checker for a spanning tree -/

/-- A vector coded as one number: the coefficient `j` is the digit `j` in base 32, less 16 (every
coefficient of a root of E8 lies between -6 and 6). The tree data below are written this way so
that they are cheap to read in. -/
def vecN (n : ℕ) : V := fun j => (((n / 32 ^ (j : ℕ)) % 32 : ℕ) : ℤ) - 16

/-- A tree as flat data: two numbers a link, the child then the parent, turned into pairs of vectors. -/
def treeFn : ℕ → List ℕ → List (V × V)
  | 0, _ => []
  | n + 1, l => (vecN (l.getD 0 0), vecN (l.getD 1 0)) :: treeFn n (l.drop 2)

def treeF (l : List ℕ) : List (V × V) := treeFn (l.length / 2) l

/-- Equality of two vectors, coordinate by coordinate (a cheap test for the kernel). -/
def veq (x y : V) : Bool :=
  x 0 == y 0 && x 1 == y 1 && x 2 == y 2 && x 3 == y 3 && x 4 == y 4 && x 5 == y 5 && x 6 == y 6 &&
    x 7 == y 7

theorem veq_iff (x y : V) : veq x y = true ↔ x = y := by
  unfold veq
  simp only [Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
    funext i
    fin_cases i <;> assumption
  · rintro rfl
    simp

/-- Whether `x` is in the list. -/
def memV (x : V) (l : List V) : Bool := l.any fun y => veq y x

theorem memV_iff (x : V) (l : List V) : memV x l = true ↔ x ∈ l := by
  unfold memV
  rw [List.any_eq_true]
  constructor
  · rintro ⟨y, hy, h⟩
    rw [(veq_iff _ _).1 h] at hy
    exact hy
  · intro h
    exact ⟨x, h, (veq_iff _ _).2 rfl⟩

/-- One link of a tree: `c` and `p` are roots (form 2), and `c - p` has form 2 and charge level nought. -/
def linkOK (c p : V) : Bool := isR c && isR p && isR (c - p) && decide (lev (c - p) = 0)

/-- A tree is a list of pairs `(child, parent)`; each parent must already be reached. -/
def treeOK : List V → List (V × V) → Bool
  | _, [] => true
  | rs, (c, p) :: t => memV p rs && linkOK c p && treeOK (c :: rs) t

theorem linkOK_adj {c p : V} (h : linkOK c p = true) : Adj p c := by
  unfold linkOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hc, hp⟩, hd⟩, hl⟩ := h
  exact ⟨(isR_iff _).1 hp, (isR_iff _).1 hc, (isR_iff _).1 hd, hl⟩

theorem treeOK_sound (b : V) : ∀ (T : List (V × V)) (rs : List V), treeOK rs T = true →
    (∀ x ∈ rs, ReflTransGen Adj b x) → ∀ x ∈ T.map Prod.fst, ReflTransGen Adj b x := by
  intro T
  induction T with
  | nil => intro rs _ _ x hx; simp at hx
  | cons e t ih =>
    obtain ⟨c, p⟩ := e
    intro rs h hrs x hx
    simp only [treeOK, Bool.and_eq_true] at h
    obtain ⟨⟨hp, hl⟩, ht⟩ := h
    have hp := (memV_iff _ _).1 hp
    have hc : ReflTransGen Adj b c := (hrs p hp).tail (linkOK_adj hl)
    have key := ih (c :: rs) ht (by
      intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · exact hc
      · exact hrs y hy)
    simp only [List.map_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hc
    · exact key x hx

/-- **A tree and its cover make a piece:** if the tree checks, and every root of the piece is the first root
or a child, then every root of the piece is joined to the first root by a chain. -/
theorem piece_sound {b : V} {T : List (V × V)} {P : V → Bool} (h1 : treeOK [b] T = true)
    (h2 : ∀ v ∈ rl, P v = true → memV v (b :: T.map Prod.fst) = true) :
    ∀ v ∈ rl, P v = true → ReflTransGen Adj b v := by
  intro v hv hP
  have key := treeOK_sound b T [b] h1 (by intro x hx; simp at hx; subst hx; exact ReflTransGen.refl)
  rcases List.mem_cons.1 ((memV_iff _ _).1 (h2 v hv hP)) with rfl | hm
  · exact ReflTransGen.refl
  · exact key v hm

/-! ## §3 The spanning trees (data from the exact calculator `tower/`, checked by the kernel) -/

def pm4Base : V := vecN 567489905168

/-- Tree of the piece `pm4`: for each link, the child then the parent, each a vector coded as one number. -/
def pm4Data : List ℕ := [
  567489906192, 567489905168, 567489906193, 567489905168]

def pm4Tree : List (V × V) := treeF pm4Data

def pm3Base : V := vecN 567489872368

/-- Tree of the piece `pm3`: for each link, the child then the parent, each a vector coded as one number. -/
def pm3Data : List ℕ := [
  567525624369, 567489872368, 566345775567, 567489872368,
  568599366193, 567489872368, 568632920625, 567489872368,
  530878740943, 567489872368, 530912295375, 567489872368,
  531986037199, 567489872368, 602959104561, 567489872368,
  602992658993, 567489872368, 604066400817, 567489872368,
  566381527568, 567525624369, 532021789200, 567525624369,
  604102152818, 567525624369, 567455269392, 566345775567,
  567488823824, 566345775567]

def pm3Tree : List (V × V) := treeF pm3Data

def pm2Base : V := vecN 567488789999

/-- Tree of the piece `pm2`: for each link, the child then the parent, each a vector coded as one number. -/
def pm2Data : List ℕ := [
  567488790000, 567488789999, 567488791024, 567488789999,
  567455235567, 567488789999, 567524542000, 567488789999,
  566381493743, 567488789999, 568598283824, 567488789999,
  530877658574, 567488789999, 532021755375, 567488789999,
  602958022192, 567488789999, 604102118993, 567488789999,
  567455235568, 567488790000, 567524542001, 567488790000,
  566381493744, 567488790000, 568598283825, 567488790000,
  530877658575, 567488790000, 532021755376, 567488790000,
  602958022193, 567488790000, 604102118994, 567488790000,
  567455236592, 567488791024, 567524543025, 567488791024,
  566381494768, 567488791024, 568598284849, 567488791024,
  530877659599, 567488791024, 532021756400, 567488791024,
  602958023217, 567488791024, 604102120018, 567488791024,
  567490987568, 567455235567, 567490987569, 567455235568,
  567490988593, 567455236592]

def pm2Tree : List (V × V) := treeF pm2Data

def pm1Base : V := vecN 567489905200

/-- Tree of the piece `pm1`: for each link, the child then the parent, each a vector coded as one number. -/
def pm1Data : List ℕ := [
  567489906224, 567489905200, 567489906225, 567489905200,
  567454153199, 567489905200, 566346856943, 567489905200,
  566380411375, 567489905200, 568634002001, 567489905200,
  530913376751, 567489905200, 531987118575, 567489905200,
  532020673007, 567489905200, 602993740369, 567489905200,
  604067482193, 567489905200, 604101036625, 567489905200,
  567454154223, 567489906224, 566346857967, 567489906224,
  566380412399, 567489906224, 568634003025, 567489906224,
  530913377775, 567489906224, 531987119599, 567489906224,
  532020674031, 567489906224, 602993741393, 567489906224,
  604067483217, 567489906224, 604101037649, 567489906224,
  567454154224, 567489906225, 566346857968, 567489906225,
  566380412400, 567489906225, 568634003026, 567489906225,
  530913377776, 567489906225, 531987119600, 567489906225,
  532020674032, 567489906225, 602993741394, 567489906225,
  604067483218, 567489906225, 604101037650, 567489906225,
  568598250000, 567454153199, 530877624750, 567454153199,
  602957988368, 567454153199, 567490953744, 566346856943,
  567524508176, 566380411375, 568598251024, 567454154223,
  530877625774, 567454154223, 602957989392, 567454154223,
  567490954768, 566346857967, 567524509200, 566380412399,
  568598251025, 567454154224, 530877625775, 567454154224,
  602957989393, 567454154224, 567490954769, 566346857968,
  567524509201, 566380412400]

def pm1Tree : List (V × V) := treeF pm1Data

def p0cBase : V := vecN 567454120399

/-- Tree of the piece `p0c`: for each link, the child then the parent, each a vector coded as one number. -/
def p0cData : List ℕ := [
  566346824143, 567454120399, 566380378575, 567454120399,
  568563614224, 567454120399, 568597168656, 567454120399,
  530842988974, 567454120399, 530876543406, 567454120399,
  531987085775, 567454120399, 532020640207, 567454120399,
  602923352592, 567454120399, 602956907024, 567454120399,
  604067449393, 567454120399, 604101003825, 567454120399,
  566382576144, 566346824143, 567456317968, 566346824143,
  529769247150, 566346824143, 530913343951, 566346824143,
  601849610768, 566346824143, 602993707569, 566346824143,
  566416130576, 566380378575, 567523426832, 566380378575,
  568599366225, 568563614224, 531986037231, 568563614224,
  533130134032, 568563614224, 604066400849, 568563614224,
  605210497650, 568563614224, 568632920657, 568597168656,
  530878740975, 530842988974, 495409508782, 530842988974,
  566345775599, 530842988974, 530912295407, 530876543406,
  532022837776, 531987085775, 568633969201, 531987085775,
  532056392208, 532020640207, 602959104593, 602923352592,
  639570236018, 602923352592, 602992659025, 602956907024,
  604103201394, 604067449393, 604136755826, 604101003825,
  567525624401, 566382576144]

def p0cTree : List (V × V) := treeF p0cData

def p0kBase : V := vecN 567489872399

/-- Tree of the piece `p0k`: for each link, the child then the parent, each a vector coded as one number. -/
def p0kData : List ℕ := [
  567489871375, 567489872399, 567489873424, 567489872399,
  567489871376, 567489871375, 567489873425, 567489873424,
  567489872401, 567489871376]

def p0kTree : List (V × V) := treeF p0kData

def p1Base : V := vecN 567489838575

/-- Tree of the piece `p1`: for each link, the child then the parent, each a vector coded as one number. -/
def p1Data : List ℕ := [
  567489838576, 567489838575, 567489839600, 567489838575,
  567525590576, 567489838575, 566345741774, 567489838575,
  568599332400, 567489838575, 568632886832, 567489838575,
  530878707150, 567489838575, 530912261582, 567489838575,
  531986003406, 567489838575, 602959070768, 567489838575,
  602992625200, 567489838575, 604066367024, 567489838575,
  567525590577, 567489838576, 566345741775, 567489838576,
  568599332401, 567489838576, 568632886833, 567489838576,
  530878707151, 567489838576, 530912261583, 567489838576,
  531986003407, 567489838576, 602959070769, 567489838576,
  602992625201, 567489838576, 604066367025, 567489838576,
  567525591601, 567489839600, 566345742799, 567489839600,
  568599333425, 567489839600, 568632887857, 567489839600,
  530878708175, 567489839600, 530912262607, 567489839600,
  531986004431, 567489839600, 602959071793, 567489839600,
  602992626225, 567489839600, 604066368049, 567489839600,
  566381493775, 567525590576, 532021755407, 567525590576,
  604102119025, 567525590576, 567455235599, 566345741774,
  567488790031, 566345741774, 566381493776, 567525590577,
  532021755408, 567525590577, 604102119026, 567525590577,
  567455235600, 566345741775, 567488790032, 566345741775,
  566381494800, 567525591601, 532021756432, 567525591601,
  604102120050, 567525591601, 567455236624, 566345742799,
  567488791056, 566345742799]

def p1Tree : List (V × V) := treeF p1Data

def p2Base : V := vecN 567488756207

/-- Tree of the piece `p2`: for each link, the child then the parent, each a vector coded as one number. -/
def p2Data : List ℕ := [
  567488757231, 567488756207, 567488757232, 567488756207,
  567455201775, 567488756207, 567524508208, 567488756207,
  566381459951, 567488756207, 568598250032, 567488756207,
  530877624782, 567488756207, 532021721583, 567488756207,
  602957988400, 567488756207, 604102085201, 567488756207,
  567455202799, 567488757231, 567524509232, 567488757231,
  566381460975, 567488757231, 568598251056, 567488757231,
  530877625806, 567488757231, 532021722607, 567488757231,
  602957989424, 567488757231, 604102086225, 567488757231,
  567455202800, 567488757232, 567524509233, 567488757232,
  566381460976, 567488757232, 568598251057, 567488757232,
  530877625807, 567488757232, 532021722608, 567488757232,
  602957989425, 567488757232, 604102086226, 567488757232,
  567490953776, 567455201775, 567490954800, 567455202799,
  567490954801, 567455202800]

def p2Tree : List (V × V) := treeF p2Data

def p3Base : V := vecN 567489872432

/-- Tree of the piece `p3`: for each link, the child then the parent, each a vector coded as one number. -/
def p3Data : List ℕ := [
  567454120431, 567489872432, 566346824175, 567489872432,
  566380378607, 567489872432, 568633969233, 567489872432,
  530913343983, 567489872432, 531987085807, 567489872432,
  532020640239, 567489872432, 602993707601, 567489872432,
  604067449425, 567489872432, 604101003857, 567489872432,
  568598217232, 567454120431, 530877591982, 567454120431,
  602957955600, 567454120431, 567490920976, 566346824175,
  567524475408, 566380378607]

def p3Tree : List (V × V) := treeF p3Data

def p4Base : V := vecN 567489838607

/-- Tree of the piece `p4`: for each link, the child then the parent, each a vector coded as one number. -/
def p4Data : List ℕ := [
  567489838608, 567489838607, 567489839632, 567489838607]

def p4Tree : List (V × V) := treeF p4Data


theorem pm4_ok : treeOK [pm4Base] pm4Tree = true ∧
    ∀ v ∈ rl, lvl (-4) v = true → memV v (pm4Base :: pm4Tree.map Prod.fst) = true := by decide +kernel

theorem pm3_ok : treeOK [pm3Base] pm3Tree = true ∧
    ∀ v ∈ rl, lvl (-3) v = true → memV v (pm3Base :: pm3Tree.map Prod.fst) = true := by decide +kernel

theorem pm2_ok : treeOK [pm2Base] pm2Tree = true ∧
    ∀ v ∈ rl, lvl (-2) v = true → memV v (pm2Base :: pm2Tree.map Prod.fst) = true := by decide +kernel

theorem pm1_ok : treeOK [pm1Base] pm1Tree = true ∧
    ∀ v ∈ rl, lvl (-1) v = true → memV v (pm1Base :: pm1Tree.map Prod.fst) = true := by decide +kernel

theorem p0c_ok : treeOK [p0cBase] p0cTree = true ∧
    ∀ v ∈ rl, p0c v = true → memV v (p0cBase :: p0cTree.map Prod.fst) = true := by decide +kernel

theorem p0k_ok : treeOK [p0kBase] p0kTree = true ∧
    ∀ v ∈ rl, p0k v = true → memV v (p0kBase :: p0kTree.map Prod.fst) = true := by decide +kernel

theorem p1_ok : treeOK [p1Base] p1Tree = true ∧
    ∀ v ∈ rl, lvl 1 v = true → memV v (p1Base :: p1Tree.map Prod.fst) = true := by decide +kernel

theorem p2_ok : treeOK [p2Base] p2Tree = true ∧
    ∀ v ∈ rl, lvl 2 v = true → memV v (p2Base :: p2Tree.map Prod.fst) = true := by decide +kernel

theorem p3_ok : treeOK [p3Base] p3Tree = true ∧
    ∀ v ∈ rl, lvl 3 v = true → memV v (p3Base :: p3Tree.map Prod.fst) = true := by decide +kernel

theorem p4_ok : treeOK [p4Base] p4Tree = true ∧
    ∀ v ∈ rl, lvl 4 v = true → memV v (p4Base :: p4Tree.map Prod.fst) = true := by decide +kernel

/-- One root for each of the ten pieces: the first root of each tree. -/
def reps : List V := [pm4Base, pm3Base, pm2Base, pm1Base, p0cBase, p0kBase, p1Base, p2Base, p3Base, p4Base]


theorem reps_length : reps.length = 10 := rfl

/-- The ten are in ten different classes: two of them with the same level, and the same colourlessness at
level nought, are equal. -/
theorem reps_distinct : ∀ r ∈ reps, ∀ s ∈ reps,
    (lev r = lev s ∧ (lev r = 0 → colourless r = colourless s)) → r = s := by decide +kernel

/-! ## §5 Ten pieces -/

/-- **Every root is joined to one of the ten.** -/
theorem rep_of (v : V) (hv : v ∈ rl) : ∃ r ∈ reps, ReflTransGen Adj r v := by
  have hb := level_bound v hv
  have hcases : lev v = -4 ∨ lev v = -3 ∨ lev v = -2 ∨ lev v = -1 ∨ lev v = 0 ∨ lev v = 1 ∨
      lev v = 2 ∨ lev v = 3 ∨ lev v = 4 := by omega
  rcases hcases with h | h | h | h | h | h | h | h | h
  · exact ⟨pm4Base, by simp [reps], piece_sound pm4_ok.1 pm4_ok.2 v hv (by simp [lvl, h])⟩
  · exact ⟨pm3Base, by simp [reps], piece_sound pm3_ok.1 pm3_ok.2 v hv (by simp [lvl, h])⟩
  · exact ⟨pm2Base, by simp [reps], piece_sound pm2_ok.1 pm2_ok.2 v hv (by simp [lvl, h])⟩
  · exact ⟨pm1Base, by simp [reps], piece_sound pm1_ok.1 pm1_ok.2 v hv (by simp [lvl, h])⟩
  · by_cases hc : colourless v = true
    · exact ⟨p0cBase, by simp [reps], piece_sound p0c_ok.1 p0c_ok.2 v hv (by simp [p0c, h, hc])⟩
    · have hc' : colourless v = false := by simpa using hc
      exact ⟨p0kBase, by simp [reps], piece_sound p0k_ok.1 p0k_ok.2 v hv (by simp [p0k, h, hc'])⟩
  · exact ⟨p1Base, by simp [reps], piece_sound p1_ok.1 p1_ok.2 v hv (by simp [lvl, h])⟩
  · exact ⟨p2Base, by simp [reps], piece_sound p2_ok.1 p2_ok.2 v hv (by simp [lvl, h])⟩
  · exact ⟨p3Base, by simp [reps], piece_sound p3_ok.1 p3_ok.2 v hv (by simp [lvl, h])⟩
  · exact ⟨p4Base, by simp [reps], piece_sound p4_ok.1 p4_ok.2 v hv (by simp [lvl, h])⟩

/-- **Joined exactly when in one piece.** For two roots of E8: joined by a chain of joins exactly when they
have the same charge level and, at level nought, the same colourlessness. -/
theorem joined_iff (v w : V) (hv : v ∈ rl) (hw : w ∈ rl) :
    ReflTransGen Adj v w ↔ (lev v = lev w ∧ (lev v = 0 → colourless v = colourless w)) := by
  constructor
  · exact joined_inv
  · intro h
    obtain ⟨r, hr, hrv⟩ := rep_of v hv
    obtain ⟨s, hs, hsw⟩ := rep_of w hw
    have i1 := joined_inv hrv
    have i2 := joined_inv hsw
    have hrs : r = s := by
      apply reps_distinct r hr s hs
      refine ⟨by rw [i1.1, i2.1, h.1], fun h0 => ?_⟩
      have hv0 : lev v = 0 := by rw [← i1.1]; exact h0
      have hw0 : lev w = 0 := by rw [← h.1]; exact hv0
      have a1 := i1.2 h0
      have a2 := i2.2 (by rw [i2.1]; exact hw0)
      have a3 := h.2 hv0
      rw [a1, a3, a2]
    subst hrs
    exact (joined_symm hrv).trans hsw

/-- **Exactly ten pieces.** Every root of E8 is joined to one of ten roots, and no two of the ten are
joined: the nine charge levels, each one piece, except level nought, which is two (the second forty and
colour's six). -/
theorem ten_pieces :
    reps.length = 10 ∧ (∀ v ∈ rl, ∃ r ∈ reps, ReflTransGen Adj r v) ∧
      ∀ r ∈ reps, ∀ s ∈ reps, ReflTransGen Adj r s → r = s := by
  refine ⟨reps_length, rep_of, fun r hr s hs h => ?_⟩
  exact reps_distinct r hr s hs (joined_inv h)

/-- The ten sizes, level by level. -/
theorem piece_sizes : (rl.filter (lvl (-4))).length = 3 ∧ (rl.filter (lvl (-3))).length = 16 ∧
    (rl.filter (lvl (-2))).length = 30 ∧ (rl.filter (lvl (-1))).length = 48 ∧
    (rl.filter p0c).length = 40 ∧ (rl.filter p0k).length = 6 ∧ (rl.filter (lvl 1)).length = 48 ∧
    (rl.filter (lvl 2)).length = 30 ∧ (rl.filter (lvl 3)).length = 16 ∧
    (rl.filter (lvl 4)).length = 3 := by decide +kernel

end Physics.Particles.ChargePieces
