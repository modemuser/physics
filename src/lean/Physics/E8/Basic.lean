import Mathlib

/-!
# E8 Trunk (`Physics.E8.Basic`)

**Records:** none
**Shows:**
- Bourbaki-ordered `E8` Cartan matrix (`CartanMatrix.E 8`), simple reflections `refl`, Weyl-orbit root predicate `IsRoot`, and certified 240-root enumeration (`rootList`, `E8_roots_card`, `E8_posRoots_card`).
- Sub-diagram storeys `E0..E8` (`Storey`, `Slab`, `chain`, `ceiling`, `slab_card`) and highest root `θ` with marks `[2, 3, 4, 6, 5, 4, 3, 2]`.
- Mod-2 root patterns (`pat`), connected-piece parity (`oddPieces`), and Coxeter-element facts re-exported by `Storeys`, `Ground`, and `RootsAsPieces`.
**Does not show:**
- Root-system and diagram statements only; does not identify roots with physical particles or introduce spacetime coordinates.
**Rests on:** none (mathematics only)
-/

namespace Physics.E8.Basic

/-! ## Part 1: E8 Cartan matrix, Weyl reflections, root certificate, and storeys E0..E8 (from `Physics/E8/Storeys.lean`) -/

section

/-! ## Storeys `E0..E8` and root certificate -/


open Matrix

/-- Integer Cartan matrices on `k` nodes. -/
abbrev Cm (k : ℕ) := Matrix (Fin k) (Fin k) ℤ

variable {k : ℕ}

/-! ## §1 Roots as the Weyl orbit of the simple roots -/

/-- Simple reflection `sᵢ` in simple-root coordinates: `v ↦ v − ⟨v, αᵢ^∨⟩ αᵢ`, where
`⟨v, αᵢ^∨⟩ = (M v)ᵢ`. (For the symmetric matrices used here the transpose convention is moot.) -/
def refl (M : Cm k) (i : Fin k) (v : Fin k → ℤ) : Fin k → ℤ :=
  v - (M *ᵥ v) i • Pi.single i 1

/-- Roots of `M`: the smallest set containing the simple roots and closed under the simple
reflections (the Weyl orbit of the simple roots). -/
inductive IsRoot (M : Cm k) : (Fin k → ℤ) → Prop
  | simple (i : Fin k) : IsRoot M (Pi.single i 1)
  | refl (i : Fin k) {v : Fin k → ℤ} : IsRoot M v → IsRoot M (refl M i v)

/-- All roots. -/
def roots (M : Cm k) : Set (Fin k → ℤ) := {v | IsRoot M v}

/-- Positive roots: roots with all simple-root coefficients `≥ 0`. -/
def posRoots (M : Cm k) : Set (Fin k → ℤ) := {v | IsRoot M v ∧ ∀ i, 0 ≤ v i}

theorem refl_neg (M : Cm k) (i : Fin k) (v : Fin k → ℤ) : refl M i (-v) = -refl M i v := by
  ext j; simp [refl, Matrix.mulVec_neg]; ring

theorem refl_single (M : Cm k) (i : Fin k) (hd : M i i = 2) :
    refl M i (Pi.single i 1) = -Pi.single i 1 := by
  ext j
  by_cases h : j = i
  · subst h; simp [refl, Matrix.mulVec, dotProduct, Pi.single_apply, hd]
  · simp [refl, Pi.single_apply, h]

theorem IsRoot.neg {M : Cm k} (hd : ∀ i, M i i = 2) {v : Fin k → ℤ} (h : IsRoot M v) :
    IsRoot M (-v) := by
  induction h with
  | simple i => rw [← refl_single M i (hd i)]; exact .refl i (.simple i)
  | refl i _ ih => rw [← refl_neg]; exact .refl i ih

/-! ### Lists of integers as coefficient vectors -/

/-- Read a list as a coefficient vector (missing entries are `0`). -/
def toFun (l : List ℤ) : Fin k → ℤ := fun j => l.getD j 0

theorem toFun_ofFn (f : Fin k → ℤ) : toFun (List.ofFn f) = f := by
  ext j; simp [toFun]

theorem toFun_map_neg (l : List ℤ) : toFun (k := k) (l.map Neg.neg) = -toFun l := by
  ext j
  simp only [toFun, Pi.neg_apply, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[(j : ℕ)]? <;> simp

theorem toFun_eq_of_length (l : List ℤ) (hl : l.length = k) (j : Fin k) :
    toFun l j = l[(j : ℕ)]'(by rw [hl]; exact j.2) := by
  simp only [toFun, List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_getElem (by rw [hl]; exact j.2)]; rfl

theorem toFun_inj {a b : List ℤ} (ha : a.length = k) (hb : b.length = k)
    (h : toFun (k := k) a = toFun b) : a = b := by
  apply List.ext_getElem (ha.trans hb.symm)
  intro n h1 h2
  have := congrFun h (⟨n, ha ▸ h1⟩ : Fin k)
  rwa [toFun_eq_of_length a ha, toFun_eq_of_length b hb] at this

/-- `(M v)ᵢ` on lists. -/
def dotL (M : Cm k) (i : Fin k) (l : List ℤ) : ℤ :=
  (List.ofFn fun j => M i j * l.getD j 0).sum

theorem dotL_eq (M : Cm k) (i : Fin k) (l : List ℤ) : dotL M i l = (M *ᵥ toFun l) i := by
  simp [dotL, List.sum_ofFn, Matrix.mulVec, dotProduct, toFun]

/-- `sᵢ` on lists. -/
def reflL (M : Cm k) (i : Fin k) (l : List ℤ) : List ℤ :=
  let c := dotL M i l
  List.ofFn fun j : Fin k => if j = i then l.getD j 0 - c else l.getD j 0

theorem toFun_reflL (M : Cm k) (i : Fin k) (l : List ℤ) :
    toFun (reflL M i l) = refl M i (toFun l) := by
  rw [reflL, toFun_ofFn]
  ext j
  by_cases h : j = i
  · subst h; simp [refl, dotL_eq, toFun]
  · simp [refl, h, toFun, Pi.single_apply]

/-- The `i`-th simple root as a list. -/
def unitL (k : ℕ) (i : Fin k) : List ℤ := List.ofFn fun j : Fin k => if j = i then 1 else 0

theorem toFun_unitL (i : Fin k) : toFun (unitL k i) = Pi.single i 1 := by
  rw [unitL, toFun_ofFn]; ext j; simp [Pi.single_apply]

/-! ### The certificate -/

/-- Closure check: every simple reflection of a listed positive root is a listed root
up to sign. -/
def closedB (M : Cm k) (P : List (List ℤ)) : Bool :=
  P.all fun v => (List.finRange k).all fun i =>
    let w := reflL M i v
    P.contains w || P.contains (w.map Neg.neg)

/-- Every entry `≥ 0` and some entry `> 0`. -/
def posB (l : List ℤ) : Bool := l.all (fun x => decide (0 ≤ x)) && l.any (fun x => decide (0 < x))

def nodupB : List (List ℤ) → Bool
  | [] => true
  | v :: L => !L.contains v && nodupB L

/-- All kernel checks in one Boolean. -/
def certB (M : Cm k) (P : List (List ℤ)) : Bool :=
  (List.finRange k).all (fun i => P.contains (unitL k i)) && closedB M P && P.all posB && nodupB P

/-- A certificate that the list `P` is exactly the set of positive roots of `M`. -/
structure Cert (M : Cm k) (P : List (List ℤ)) : Prop where
  diag : ∀ i, M i i = 2
  sound : ∀ l ∈ P, IsRoot M (toFun l) ∧ l.length = k
  check : certB M P = true

theorem nodupB_nodup : ∀ {P : List (List ℤ)}, nodupB P = true → P.Nodup
  | [], _ => List.nodup_nil
  | v :: L, h => by
    simp only [nodupB, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.2 ⟨fun hv => ?_, nodupB_nodup h.2⟩
    have h1 := h.1
    rw [List.contains_iff_mem.2 hv] at h1
    exact absurd h1 (by decide)

theorem posB_nonneg {l : List ℤ} (h : posB l = true) (j : Fin k) : 0 ≤ toFun l j := by
  simp only [posB, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, decide_eq_true_eq] at h
  simp only [toFun, List.getD_eq_getElem?_getD]
  cases hx : l[(j : ℕ)]? with
  | none => simp
  | some x => simpa using h.1 x (List.mem_of_getElem? hx)

theorem posB_pos {l : List ℤ} (h : posB l = true) (hl : l.length = k) :
    ∃ j : Fin k, 0 < toFun l j := by
  simp only [posB, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, decide_eq_true_eq] at h
  obtain ⟨x, hx, hpos⟩ := h.2
  obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hx
  exact ⟨⟨n, hl ▸ hn⟩, by rw [toFun_eq_of_length l hl]; exact hpos⟩

section Cert
variable {M : Cm k} {P : List (List ℤ)}

theorem Cert.simple' (c : Cert M P) (i : Fin k) : unitL k i ∈ P := by
  have h := c.check
  simp only [certB, Bool.and_eq_true] at h
  exact List.contains_iff_mem.1 (List.all_eq_true.1 h.1.1.1 i (List.mem_finRange i))

theorem Cert.closed' (c : Cert M P) (l : List ℤ) (hl : l ∈ P) (i : Fin k) :
    reflL M i l ∈ P ∨ (reflL M i l).map Neg.neg ∈ P := by
  have h := c.check
  simp only [certB, Bool.and_eq_true] at h
  have h2 := List.all_eq_true.1 (List.all_eq_true.1 h.1.1.2 l hl) i (List.mem_finRange i)
  simp only [Bool.or_eq_true, List.contains_iff_mem] at h2
  exact h2

theorem Cert.pos' (c : Cert M P) (l : List ℤ) (hl : l ∈ P) : posB l = true := by
  have h := c.check
  simp only [certB, Bool.and_eq_true] at h
  exact List.all_eq_true.1 h.1.2 l hl

theorem Cert.nodup' (c : Cert M P) : P.Nodup := by
  have h := c.check
  simp only [certB, Bool.and_eq_true] at h
  exact nodupB_nodup h.2

/-- The root set is exactly `±` the listed vectors. -/
theorem Cert.isRoot_iff (c : Cert M P) {v : Fin k → ℤ} :
    IsRoot M v ↔ ∃ l ∈ P, toFun l = v ∨ -toFun l = v := by
  constructor
  · intro h
    induction h with
    | simple i => exact ⟨unitL k i, c.simple' i, Or.inl (toFun_unitL i)⟩
    | refl i _ ih =>
      obtain ⟨l, hl, rfl | rfl⟩ := ih
      · rcases c.closed' l hl i with h | h
        · exact ⟨_, h, Or.inl (toFun_reflL M i l)⟩
        · exact ⟨_, h, Or.inr (by rw [toFun_map_neg, toFun_reflL, neg_neg])⟩
      · rw [refl_neg]
        rcases c.closed' l hl i with h | h
        · exact ⟨_, h, Or.inr (by rw [toFun_reflL])⟩
        · exact ⟨_, h, Or.inl (by rw [toFun_map_neg, toFun_reflL])⟩
  · rintro ⟨l, hl, rfl | rfl⟩
    · exact (c.sound l hl).1
    · exact (c.sound l hl).1.neg c.diag

/-- Positive roots are exactly the listed vectors. -/
theorem Cert.mem_posRoots (c : Cert M P) {v : Fin k → ℤ} :
    v ∈ posRoots M ↔ ∃ l ∈ P, toFun l = v := by
  constructor
  · rintro ⟨hv, hpos⟩
    obtain ⟨l, hl, rfl | rfl⟩ := c.isRoot_iff.1 hv
    · exact ⟨l, hl, rfl⟩
    · obtain ⟨j, hj⟩ := posB_pos (c.pos' l hl) (c.sound l hl).2
      have := hpos j
      simp only [Pi.neg_apply, Left.nonneg_neg_iff] at this
      exact absurd hj (not_lt.2 this)
  · rintro ⟨l, hl, rfl⟩
    exact ⟨(c.sound l hl).1, posB_nonneg (c.pos' l hl)⟩

/-- All roots as a list of coefficient vectors. -/
def rootList (P : List (List ℤ)) : List (Fin k → ℤ) := P.map toFun ++ P.map fun l => -toFun l

theorem Cert.mem_rootList (c : Cert M P) {v : Fin k → ℤ} : IsRoot M v ↔ v ∈ rootList P := by
  rw [c.isRoot_iff]
  simp only [rootList, List.mem_append, List.mem_map]
  constructor
  · rintro ⟨l, hl, h | h⟩
    exacts [Or.inl ⟨l, hl, h⟩, Or.inr ⟨l, hl, h⟩]
  · rintro (⟨l, hl, h⟩ | ⟨l, hl, h⟩)
    exacts [⟨l, hl, Or.inl h⟩, ⟨l, hl, Or.inr h⟩]

theorem Cert.nodup_rootList (c : Cert M P) : (rootList (k := k) P).Nodup := by
  have hinj : ∀ a ∈ P, ∀ b ∈ P, toFun (k := k) a = toFun b → a = b := fun a ha b hb h =>
    toFun_inj (c.sound a ha).2 (c.sound b hb).2 h
  rw [rootList, List.nodup_append]
  refine ⟨c.nodup'.map_on hinj,
    c.nodup'.map_on fun a ha b hb h => hinj a ha b hb (neg_injective h), ?_⟩
  simp only [List.mem_map]
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ h
  obtain ⟨j, hj⟩ := posB_pos (c.pos' a ha) (c.sound a ha).2
  have h2 := posB_nonneg (c.pos' b hb) j
  have h3 := congrFun h j
  simp only [Pi.neg_apply] at h3
  linarith

theorem Cert.finite (c : Cert M P) : (roots M).Finite :=
  (List.finite_toSet (rootList (k := k) P)).subset fun _ hv => c.mem_rootList.1 hv

/-- Counting roots with any decidable property is counting in the list. -/
theorem Cert.ncard_filter (c : Cert M P) (Q : (Fin k → ℤ) → Prop) [DecidablePred Q] :
    {v | IsRoot M v ∧ Q v}.ncard = ((rootList P).filter fun v => decide (Q v)).length := by
  have : {v | IsRoot M v ∧ Q v} = ↑(((rootList P).filter fun v => decide (Q v)).toFinset) := by
    ext v; simp [c.mem_rootList]
  rw [this, Set.ncard_coe_finset, List.toFinset_card_of_nodup (c.nodup_rootList.filter _)]

theorem Cert.ncard_roots (c : Cert M P) : (roots M).ncard = 2 * P.length := by
  have h := c.ncard_filter (fun _ => True)
  simp only [and_true] at h
  rw [show roots M = {v | IsRoot M v} from rfl, h]
  simp [rootList]; ring

theorem Cert.ncard_posRoots (c : Cert M P) : (posRoots M).ncard = P.length := by
  have : posRoots M = toFun '' {l | l ∈ P} := by
    ext v; rw [c.mem_posRoots]; simp
  have h2 : {l | l ∈ P} = ↑P.toFinset := by ext; simp
  have hinj : Set.InjOn (toFun (k := k)) {l | l ∈ P} :=
    fun a ha b hb h => toFun_inj (c.sound a ha).2 (c.sound b hb).2 h
  rw [this, hinj.ncard_image, h2, Set.ncard_coe_finset, List.toFinset_card_of_nodup c.nodup']

end Cert

/-! ## §2 The generator

Positive roots, height by height: level 0 = the simple roots; level `h + 1` = all `sᵢ v` with
`v` in level `h` and `(M v)ᵢ < 0` (for simply-laced `M` this is `v + αᵢ`, the string rule).
Soundness is by construction (each new vector is a reflection of a root); completeness is not
assumed — the closure check in `Cert` certifies it. -/

def upL (M : Cm k) (l : List ℤ) : List (List ℤ) :=
  (List.finRange k).filterMap fun i => if dotL M i l < 0 then some (reflL M i l) else none

def dedupL : List (List ℤ) → List (List ℤ)
  | [] => []
  | v :: L => if L.contains v then dedupL L else v :: dedupL L

theorem mem_of_mem_dedupL : ∀ {L : List (List ℤ)} {v : List ℤ}, v ∈ dedupL L → v ∈ L
  | [], _, h => by simp [dedupL] at h
  | w :: L, v, h => by
    unfold dedupL at h
    split_ifs at h
    · exact List.mem_cons_of_mem _ (mem_of_mem_dedupL h)
    · rcases List.mem_cons.1 h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_of_mem_dedupL h)

def level (M : Cm k) : ℕ → List (List ℤ)
  | 0 => (List.finRange k).map (unitL k)
  | h + 1 => dedupL ((level M h).flatMap (upL M))

/-- The computed positive roots, heights `1 … H`. -/
def posL (M : Cm k) (H : ℕ) : List (List ℤ) := (List.range H).flatMap (level M)

theorem level_sound (M : Cm k) (h : ℕ) : ∀ l ∈ level M h, IsRoot M (toFun l) ∧ l.length = k := by
  induction h with
  | zero =>
    intro l hl
    simp only [level, List.mem_map, List.mem_finRange, true_and] at hl
    obtain ⟨i, rfl⟩ := hl
    exact ⟨toFun_unitL i ▸ .simple i, by simp [unitL]⟩
  | succ h ih =>
    intro l hl
    have := mem_of_mem_dedupL hl
    simp only [List.mem_flatMap, upL, List.mem_filterMap, List.mem_finRange, true_and] at this
    obtain ⟨v, hv, i, hi⟩ := this
    split_ifs at hi
    cases hi
    exact ⟨toFun_reflL M i v ▸ (ih v hv).1.refl i, by simp [reflL]⟩

theorem posL_sound (M : Cm k) (H : ℕ) : ∀ l ∈ posL M H, IsRoot M (toFun l) ∧ l.length = k := by
  intro l hl
  simp only [posL, List.mem_flatMap] at hl
  obtain ⟨h, -, hl⟩ := hl
  exact level_sound M h l hl

/-! ## §3 The storeys: restricted Cartan matrices -/

/-- Storey `n`: Mathlib's E8 Cartan matrix restricted to the first `n` nodes (Bourbaki order). -/
def storey (n : ℕ) (h : n ≤ 8) : Cm n :=
  (CartanMatrix.E 8).submatrix (Fin.castLE h) (Fin.castLE h)

/-- Mathlib's uniform family `CartanMatrix.E n` is exactly our storey `n`. -/
theorem storey_eq_E (n : ℕ) (h : n ≤ 8) : storey n h = CartanMatrix.E n := by
  ext i j
  simp only [storey, Matrix.submatrix_apply, CartanMatrix.E, Matrix.of_apply, Fin.ext_iff,
    Fin.val_castLE]

theorem cert_storey (n : ℕ) (h : n ≤ 8) : Cert (storey n h) (posL (storey n h) 30) := by
  refine ⟨fun i => by rw [storey_eq_E]; exact CartanMatrix.E_diag n i, posL_sound _ _, ?_⟩
  interval_cases n <;> (obtain rfl : h = Nat.le_of_ble_eq_true rfl := rfl) <;> decide +kernel

/-- Goal 1: positive-root counts of E0 … E8 (textbook: 0, 1, 2, 4, 10, 20, 36, 63, 120). -/
theorem posRoots_storey_card (n : ℕ) (h : n ≤ 8) :
    (posRoots (storey n h)).ncard = [0, 1, 2, 4, 10, 20, 36, 63, 120].getD n 0 := by
  rw [(cert_storey n h).ncard_posRoots]
  interval_cases n <;> (obtain rfl : h = Nat.le_of_ble_eq_true rfl := rfl) <;> decide +kernel

theorem roots_storey_card (n : ℕ) (h : n ≤ 8) :
    (roots (storey n h)).ncard = [0, 2, 4, 8, 20, 40, 72, 126, 240].getD n 0 := by
  rw [(cert_storey n h).ncard_roots, (cert_storey n h).ncard_posRoots.symm,
    posRoots_storey_card]
  interval_cases n <;> rfl

abbrev E8 : Cm 8 := CartanMatrix.E 8

/-- The 120 positive roots of E8 as a literal list (written out once so that later kernel checks
do not rerun the generator). Soundness: each entry is in the generator's output (`P8_sub`). -/
def P8 : List (List ℤ) := [
  [0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0],
  [0, 1, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 1], [0, 0, 0, 0, 0, 1, 1, 0], [0, 0, 0, 0, 1, 1, 0, 0], [0, 0, 0, 1, 1, 0, 0, 0],
  [0, 0, 1, 1, 0, 0, 0, 0], [0, 1, 0, 1, 0, 0, 0, 0], [1, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 1, 1], [0, 0, 0, 0, 1, 1, 1, 0], [0, 0, 0, 1, 1, 1, 0, 0],
  [0, 0, 1, 1, 1, 0, 0, 0], [0, 1, 0, 1, 1, 0, 0, 0], [0, 1, 1, 1, 0, 0, 0, 0], [1, 0, 1, 1, 0, 0, 0, 0], [0, 0, 0, 0, 1, 1, 1, 1], [0, 0, 0, 1, 1, 1, 1, 0],
  [0, 0, 1, 1, 1, 1, 0, 0], [0, 1, 0, 1, 1, 1, 0, 0], [0, 1, 1, 1, 1, 0, 0, 0], [1, 0, 1, 1, 1, 0, 0, 0], [1, 1, 1, 1, 0, 0, 0, 0], [0, 0, 0, 1, 1, 1, 1, 1],
  [0, 0, 1, 1, 1, 1, 1, 0], [0, 1, 0, 1, 1, 1, 1, 0], [0, 1, 1, 1, 1, 1, 0, 0], [0, 1, 1, 2, 1, 0, 0, 0], [1, 0, 1, 1, 1, 1, 0, 0], [1, 1, 1, 1, 1, 0, 0, 0],
  [0, 0, 1, 1, 1, 1, 1, 1], [0, 1, 0, 1, 1, 1, 1, 1], [0, 1, 1, 1, 1, 1, 1, 0], [0, 1, 1, 2, 1, 1, 0, 0], [1, 0, 1, 1, 1, 1, 1, 0], [1, 1, 1, 1, 1, 1, 0, 0],
  [1, 1, 1, 2, 1, 0, 0, 0], [0, 1, 1, 1, 1, 1, 1, 1], [0, 1, 1, 2, 1, 1, 1, 0], [0, 1, 1, 2, 2, 1, 0, 0], [1, 0, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1, 1, 0],
  [1, 1, 1, 2, 1, 1, 0, 0], [1, 1, 2, 2, 1, 0, 0, 0], [0, 1, 1, 2, 1, 1, 1, 1], [0, 1, 1, 2, 2, 1, 1, 0], [1, 1, 1, 1, 1, 1, 1, 1], [1, 1, 1, 2, 1, 1, 1, 0],
  [1, 1, 1, 2, 2, 1, 0, 0], [1, 1, 2, 2, 1, 1, 0, 0], [0, 1, 1, 2, 2, 1, 1, 1], [0, 1, 1, 2, 2, 2, 1, 0], [1, 1, 1, 2, 1, 1, 1, 1], [1, 1, 1, 2, 2, 1, 1, 0],
  [1, 1, 2, 2, 1, 1, 1, 0], [1, 1, 2, 2, 2, 1, 0, 0], [0, 1, 1, 2, 2, 2, 1, 1], [1, 1, 1, 2, 2, 1, 1, 1], [1, 1, 1, 2, 2, 2, 1, 0], [1, 1, 2, 2, 1, 1, 1, 1],
  [1, 1, 2, 2, 2, 1, 1, 0], [1, 1, 2, 3, 2, 1, 0, 0], [0, 1, 1, 2, 2, 2, 2, 1], [1, 1, 1, 2, 2, 2, 1, 1], [1, 1, 2, 2, 2, 1, 1, 1], [1, 1, 2, 2, 2, 2, 1, 0],
  [1, 1, 2, 3, 2, 1, 1, 0], [1, 2, 2, 3, 2, 1, 0, 0], [1, 1, 1, 2, 2, 2, 2, 1], [1, 1, 2, 2, 2, 2, 1, 1], [1, 1, 2, 3, 2, 1, 1, 1], [1, 1, 2, 3, 2, 2, 1, 0],
  [1, 2, 2, 3, 2, 1, 1, 0], [1, 1, 2, 2, 2, 2, 2, 1], [1, 1, 2, 3, 2, 2, 1, 1], [1, 1, 2, 3, 3, 2, 1, 0], [1, 2, 2, 3, 2, 1, 1, 1], [1, 2, 2, 3, 2, 2, 1, 0],
  [1, 1, 2, 3, 2, 2, 2, 1], [1, 1, 2, 3, 3, 2, 1, 1], [1, 2, 2, 3, 2, 2, 1, 1], [1, 2, 2, 3, 3, 2, 1, 0], [1, 1, 2, 3, 3, 2, 2, 1], [1, 2, 2, 3, 2, 2, 2, 1],
  [1, 2, 2, 3, 3, 2, 1, 1], [1, 2, 2, 4, 3, 2, 1, 0], [1, 1, 2, 3, 3, 3, 2, 1], [1, 2, 2, 3, 3, 2, 2, 1], [1, 2, 2, 4, 3, 2, 1, 1], [1, 2, 3, 4, 3, 2, 1, 0],
  [1, 2, 2, 3, 3, 3, 2, 1], [1, 2, 2, 4, 3, 2, 2, 1], [1, 2, 3, 4, 3, 2, 1, 1], [2, 2, 3, 4, 3, 2, 1, 0], [1, 2, 2, 4, 3, 3, 2, 1], [1, 2, 3, 4, 3, 2, 2, 1],
  [2, 2, 3, 4, 3, 2, 1, 1], [1, 2, 2, 4, 4, 3, 2, 1], [1, 2, 3, 4, 3, 3, 2, 1], [2, 2, 3, 4, 3, 2, 2, 1], [1, 2, 3, 4, 4, 3, 2, 1], [2, 2, 3, 4, 3, 3, 2, 1],
  [1, 2, 3, 5, 4, 3, 2, 1], [2, 2, 3, 4, 4, 3, 2, 1], [1, 3, 3, 5, 4, 3, 2, 1], [2, 2, 3, 5, 4, 3, 2, 1], [2, 2, 4, 5, 4, 3, 2, 1], [2, 3, 3, 5, 4, 3, 2, 1],
  [2, 3, 4, 5, 4, 3, 2, 1], [2, 3, 4, 6, 4, 3, 2, 1], [2, 3, 4, 6, 5, 3, 2, 1], [2, 3, 4, 6, 5, 4, 2, 1], [2, 3, 4, 6, 5, 4, 3, 1], [2, 3, 4, 6, 5, 4, 3, 2]]

theorem P8_sub : ∀ l ∈ P8, l ∈ posL E8 30 := by
  have h : P8.all (fun l => (posL E8 30).contains l) = true := by decide +kernel
  intro l hl
  exact List.contains_iff_mem.1 (List.all_eq_true.1 h l hl)

theorem cert8 : Cert E8 P8 :=
  ⟨CartanMatrix.E_diag 8, fun l hl => posL_sound _ _ l (P8_sub l hl), by decide +kernel⟩

theorem E8_roots_card : (roots E8).ncard = 240 := by
  have := roots_storey_card 8 le_rfl; rwa [storey_eq_E] at this

theorem E8_posRoots_card : (posRoots E8).ncard = 120 := by
  have := posRoots_storey_card 8 le_rfl; rwa [storey_eq_E] at this


/-! ## §4 The tower inside E8 and its slabs -/

/-- Extension by zero: a storey-`n` coefficient vector as an E8 coefficient vector. -/
def emb (n : ℕ) (w : Fin n → ℤ) : Fin 8 → ℤ := fun j => if hj : (j : ℕ) < n then w ⟨j, hj⟩ else 0

theorem emb_toFun {n : ℕ} (l : List ℤ) (hl : l.length = n) :
    emb n (toFun l) = toFun (k := 8) l := by
  ext j
  unfold emb toFun
  split_ifs with hj
  · rfl
  · rw [List.getD_eq_default]; omega

theorem emb_neg {n : ℕ} (w : Fin n → ℤ) : emb n (-w) = -emb n w := by
  ext j; simp only [emb, Pi.neg_apply]; split_ifs <;> simp

theorem emb_injective {n : ℕ} (h : n ≤ 8) : Function.Injective (emb n) := by
  intro a b hab
  ext j
  have := congrFun hab ⟨j, by omega⟩
  simpa [emb, j.2] using this

/-- Supported on the first `n` nodes. -/
def supp (n : ℕ) (v : Fin 8 → ℤ) : Prop := ∀ j : Fin 8, n ≤ (j : ℕ) → v j = 0

/-- Storey `n` as a set of E8 roots: E8 roots supported on the first `n` nodes. -/
def towerSet (n : ℕ) : Set (Fin 8 → ℤ) := {v | IsRoot E8 v ∧ supp n v}

/-- Kernel check behind `tower_eq`. -/
def TowerCheck (n : ℕ) (h : n ≤ 8) : Prop :=
  (∀ l ∈ posL (storey n h) 30, ∃ l' ∈ P8, toFun (k := 8) l' = toFun (k := 8) l) ∧
  (∀ l' ∈ P8, (∀ j : Fin 8, n ≤ (j : ℕ) → toFun (k := 8) l' j = 0) →
    ∃ l ∈ posL (storey n h) 30, toFun (k := 8) l = toFun (k := 8) l')

theorem towerCheck (n : ℕ) (h : n ≤ 8) : TowerCheck n h := by
  unfold TowerCheck
  interval_cases n <;> (obtain rfl : h = Nat.le_of_ble_eq_true rfl := rfl) <;> decide +kernel

/-- Textbook (parabolic subsystem): the roots of the sub-diagram on the first `n` nodes, computed
from the restricted Cartan matrix and extended by zero, are exactly the E8 roots supported there. -/
theorem tower_eq (n : ℕ) (h : n ≤ 8) : emb n '' roots (storey n h) = towerSet n := by
  have cn := cert_storey n h
  obtain ⟨ha, hb⟩ := towerCheck n h
  ext v
  simp only [roots, towerSet, Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨l, hl, rfl | rfl⟩ := cn.isRoot_iff.1 hw
    · rw [emb_toFun l (cn.sound l hl).2]
      obtain ⟨l', hl', he⟩ := ha l hl
      refine ⟨cert8.isRoot_iff.2 ⟨l', hl', Or.inl he⟩, fun j hj => ?_⟩
      simp only [toFun]
      exact List.getD_eq_default _ _ (by rw [(cn.sound l hl).2]; exact hj)
    · rw [emb_neg, emb_toFun l (cn.sound l hl).2]
      obtain ⟨l', hl', he⟩ := ha l hl
      refine ⟨cert8.isRoot_iff.2 ⟨l', hl', Or.inr (by rw [he])⟩, fun j hj => ?_⟩
      simp only [toFun, Pi.neg_apply, neg_eq_zero]
      exact List.getD_eq_default _ _ (by rw [(cn.sound l hl).2]; exact hj)
  · rintro ⟨hv, hs⟩
    obtain ⟨l', hl', rfl | rfl⟩ := cert8.isRoot_iff.1 hv
    · obtain ⟨l, hl, he⟩ := hb l' hl' hs
      exact ⟨toFun l, cn.isRoot_iff.2 ⟨l, hl, Or.inl rfl⟩,
        by rw [emb_toFun l (cn.sound l hl).2, he]⟩
    · have hs' : ∀ j : Fin 8, n ≤ (j : ℕ) → toFun (k := 8) l' j = 0 := fun j hj => by
        have := hs j hj; simpa using this
      obtain ⟨l, hl, he⟩ := hb l' hl' hs'
      exact ⟨-toFun l, cn.isRoot_iff.2 ⟨l, hl, Or.inr rfl⟩,
        by rw [emb_neg, emb_toFun l (cn.sound l hl).2, he]⟩

theorem towerSet_mono {m n : ℕ} (hmn : m ≤ n) : towerSet m ⊆ towerSet n :=
  fun _ ⟨hv, hs⟩ => ⟨hv, fun j hj => hs j (hmn.trans hj)⟩

theorem towerSet_card (n : ℕ) (h : n ≤ 8) :
    (towerSet n).ncard = [0, 2, 4, 8, 20, 40, 72, 126, 240].getD n 0 := by
  rw [← tower_eq n h, Set.ncard_image_of_injective _ (emb_injective h), roots_storey_card]

theorem towerSet_eight : towerSet 8 = roots E8 := by
  ext v; exact ⟨fun h => h.1, fun h => ⟨h, fun j hj => absurd j.2 (by omega)⟩⟩

theorem towerSet_finite (n : ℕ) : (towerSet n).Finite :=
  cert8.finite.subset fun _ h => h.1

/-- Slab `n` = roots(Eₙ) \ roots(Eₙ₋₁), inside E8. -/
def slab (n : ℕ) : Set (Fin 8 → ℤ) := towerSet n \ towerSet (n - 1)

/-- Slab `n` = the E8 roots whose last nonzero node is node `n`. -/
theorem mem_slab (n : ℕ) (h1 : 1 ≤ n) (h : n ≤ 8) (v : Fin 8 → ℤ) :
    v ∈ slab n ↔ IsRoot E8 v ∧ supp n v ∧ v ⟨n - 1, by omega⟩ ≠ 0 := by
  simp only [slab, towerSet, supp, Set.mem_sdiff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hv, hs⟩, hn⟩
    refine ⟨hv, hs, fun h0 => hn ⟨hv, fun j hj => ?_⟩⟩
    rcases (show (j : ℕ) = n - 1 ∨ n ≤ (j : ℕ) by omega) with he | he
    · rw [show j = ⟨n - 1, by omega⟩ from Fin.ext he]; exact h0
    · exact hs j he
  · rintro ⟨hv, hs, h0⟩
    exact ⟨⟨hv, hs⟩, fun ⟨_, hs'⟩ => h0 (hs' _ (by simp))⟩

/-- Goal 2: slab thicknesses 2, 2, 4, 12, 20, 32, 54, 114. -/
theorem slab_card (n : ℕ) (h1 : 1 ≤ n) (h : n ≤ 8) :
    (slab n).ncard = [0, 2, 2, 4, 12, 20, 32, 54, 114].getD n 0 := by
  rw [slab, Set.ncard_sdiff (towerSet_mono (by omega)) (towerSet_finite _),
    towerSet_card n h, towerSet_card (n - 1) (by omega)]
  interval_cases n <;> rfl

theorem slabs_disjoint {m n : ℕ} (hmn : m < n) : Disjoint (slab m) (slab n) := by
  rw [Set.disjoint_left]
  rintro v ⟨hm, -⟩ ⟨-, hn⟩
  exact hn (towerSet_mono (by omega) hm)

/-- The eight slabs tile the 240 roots of E8. -/
theorem slabs_cover : roots E8 = ⋃ n ∈ Finset.Icc 1 8, slab n := by
  ext v
  simp only [Set.mem_iUnion, Finset.mem_Icc, exists_prop]
  constructor
  · intro hv
    have hex : ∃ n, supp n v := ⟨8, fun j hj => absurd j.2 (by omega)⟩
    classical
    let n := Nat.find hex
    have hn : supp n v := Nat.find_spec hex
    have hn8 : n ≤ 8 := Nat.find_min' hex (fun j hj => absurd j.2 (by omega))
    have hn1 : 1 ≤ n := by
      by_contra h0
      have h0 : n = 0 := by omega
      have hz : v = 0 := funext fun j => hn j (by omega)
      obtain ⟨l, hl, hl'⟩ := cert8.isRoot_iff.1 hv
      obtain ⟨j, hj⟩ := posB_pos (cert8.pos' l hl) (cert8.sound l hl).2
      rcases hl' with he | he <;> have := congrFun he j <;> simp [hz] at this <;> omega
    refine ⟨n, ⟨hn1, hn8⟩, ⟨hv, hn⟩, fun ⟨_, hs⟩ => ?_⟩
    exact Nat.find_min hex (show n - 1 < n by omega) hs
  · rintro ⟨n, -, ⟨hv, -⟩, -⟩
    exact hv

theorem slab_sum :
    (slab 1).ncard + (slab 2).ncard + (slab 3).ncard + (slab 4).ncard + (slab 5).ncard +
      (slab 6).ncard + (slab 7).ncard + (slab 8).ncard = 240 := by
  rw [slab_card 1 (by norm_num) (by norm_num), slab_card 2 (by norm_num) (by norm_num),
    slab_card 3 (by norm_num) (by norm_num), slab_card 4 (by norm_num) (by norm_num),
    slab_card 5 (by norm_num) (by norm_num), slab_card 6 (by norm_num) (by norm_num),
    slab_card 7 (by norm_num) (by norm_num), slab_card 8 (by norm_num) (by norm_num)]
  rfl

/-- With the 8 Cartan directions: 240 + 8 = 248 = dim e8 (textbook dimension count). -/
theorem roots_plus_rank : (roots E8).ncard + 8 = 248 := by rw [E8_roots_card]

/-! ## §5 Storey types up to node relabelling -/

/-- `M` and `N` are the same Cartan matrix after relabelling nodes. -/
def Iso {ι κ : Type*} (M : Matrix ι ι ℤ) (N : Matrix κ κ ℤ) : Prop :=
  ∃ σ : κ ≃ ι, M.submatrix σ σ = N

theorem type_E1 : Iso (storey 1 (by norm_num)) (CartanMatrix.A 1) :=
  ⟨Equiv.refl _, by decide⟩

/-- E2 = {1, 2}: nodes 1 and 2 are not joined, so A1 × A1. -/
theorem type_E2 :
    Iso (storey 2 (by norm_num)) (Matrix.fromBlocks (CartanMatrix.A 1) 0 0 (CartanMatrix.A 1)) :=
  ⟨Equiv.ofBijective (Sum.elim ![0] ![1]) (by decide), by decide⟩

/-- E3 = {1, 2, 3}: 1 — 3 joined, 2 alone, so A2 × A1. -/
theorem type_E3 :
    Iso (storey 3 (by norm_num)) (Matrix.fromBlocks (CartanMatrix.A 2) 0 0 (CartanMatrix.A 1)) :=
  ⟨Equiv.ofBijective (Sum.elim ![0, 2] ![1]) (by decide), by decide⟩

/-- E4: the path 1 — 3 — 4 — 2, so A4. -/
theorem type_E4 : Iso (storey 4 (by norm_num)) (CartanMatrix.A 4) :=
  ⟨Equiv.ofBijective ![0, 2, 3, 1] (by decide), by decide⟩

/-- E5: 1 — 3 — 4 with 2 and 5 hanging off 4, so D5 (Mathlib's `D 5`, branch at its node 3). -/
theorem type_E5 : Iso (storey 5 (by norm_num)) (CartanMatrix.D 5) :=
  ⟨Equiv.ofBijective ![0, 2, 3, 1, 4] (by decide), by decide⟩

theorem type_E6 : Iso (storey 6 (by norm_num)) (CartanMatrix.E 6) :=
  ⟨Equiv.refl _, by rw [storey_eq_E]; rfl⟩

theorem type_E7 : Iso (storey 7 (by norm_num)) (CartanMatrix.E 7) :=
  ⟨Equiv.refl _, by rw [storey_eq_E]; rfl⟩

theorem type_E8 : Iso (storey 8 le_rfl) (CartanMatrix.E 8) :=
  ⟨Equiv.refl _, by rw [storey_eq_E]; rfl⟩

/-! ## §6 Grading by the node-8 coefficient: E7 × SU(2) -/

/-- The highest root of E8 (Bourbaki: 2α₁ + 3α₂ + 4α₃ + 6α₄ + 5α₅ + 4α₆ + 3α₇ + 2α₈). -/
def θ : Fin 8 → ℤ := ![2, 3, 4, 6, 5, 4, 3, 2]

/-- `θ = ω₈`: the highest root pairs to zero with α₁ … α₇ and to one with α₈. -/
theorem E8_mulVec_θ : E8 *ᵥ θ = Pi.single 7 1 := by decide

theorem θ_isRoot : IsRoot E8 θ := cert8.mem_rootList.2 (by decide +kernel)

theorem θ_highest {v : Fin 8 → ℤ} (hv : IsRoot E8 v) (i : Fin 8) : v i ≤ θ i := by
  have key : ∀ w ∈ rootList (k := 8) P8, ∀ i, w i ≤ θ i := by decide +kernel
  exact key v (cert8.mem_rootList.1 hv) i

/-- The grade (node-8 coefficient) is the pairing with `θ`, i.e. the weight of the `su(2)`
spanned by `e_{±θ}`, `h_θ`. -/
theorem grade_eq_pairing (v : Fin 8 → ℤ) : v ⬝ᵥ (E8 *ᵥ θ) = v 7 := by
  rw [E8_mulVec_θ]; simp [dotProduct, Pi.single_apply]

/-- Roots of grade `g`. -/
def grade (g : ℤ) : Set (Fin 8 → ℤ) := {v | IsRoot E8 v ∧ v 7 = g}

theorem grade_range {v : Fin 8 → ℤ} (hv : IsRoot E8 v) : -2 ≤ v 7 ∧ v 7 ≤ 2 := by
  have key : ∀ w ∈ rootList (k := 8) P8, -2 ≤ w 7 ∧ w 7 ≤ 2 := by decide +kernel
  exact key v (cert8.mem_rootList.1 hv)

/-- Goal 4: grade counts 1, 56, 126, 56, 1. -/
theorem grade_card :
    (grade 2).ncard = 1 ∧ (grade 1).ncard = 56 ∧ (grade 0).ncard = 126 ∧
      (grade (-1)).ncard = 56 ∧ (grade (-2)).ncard = 1 := by
  simp only [grade, cert8.ncard_filter]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem grade_two : grade 2 = {θ} := by
  ext v
  simp only [grade, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hv, h7⟩
    have key : ∀ w ∈ rootList (k := 8) P8, w 7 = 2 → w = θ := by decide +kernel
    exact key v (cert8.mem_rootList.1 hv) h7
  · rintro rfl; exact ⟨θ_isRoot, rfl⟩

theorem grade_neg_two : grade (-2) = {-θ} := by
  ext v
  simp only [grade, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hv, h7⟩
    have key : ∀ w ∈ rootList (k := 8) P8, w 7 = -2 → w = -θ := by decide +kernel
    exact key v (cert8.mem_rootList.1 hv) h7
  · rintro rfl; exact ⟨θ_isRoot.neg cert8.diag, rfl⟩

/-- Grade 0 is storey E7. -/
theorem grade_zero : grade 0 = towerSet 7 := by
  ext v
  simp only [grade, towerSet, supp, Set.mem_ofPred_eq]
  refine and_congr_right fun _ => ⟨fun h j hj => ?_, fun h => h 7 le_rfl⟩
  rw [show j = 7 from Fin.ext (by omega)]; exact h

/-- The top slab is everything of nonzero grade: the (56, 2) doublets plus `±θ`. -/
theorem slab_eight : slab 8 = {v | IsRoot E8 v ∧ v 7 ≠ 0} := by
  ext v
  rw [mem_slab 8 (by norm_num) le_rfl]
  simp only [Set.mem_ofPred_eq]
  exact ⟨fun ⟨h, _, h7⟩ => ⟨h, h7⟩, fun ⟨h, h7⟩ => ⟨h, fun j hj => absurd j.2 (by omega), h7⟩⟩

/-- E7's simple reflections keep the grade: E7 acts inside each grade. -/
theorem refl_grade (i : Fin 8) (hi : i ≠ 7) (v : Fin 8 → ℤ) : refl E8 i v 7 = v 7 := by
  simp [refl, Pi.single_apply, Ne.symm hi]

/-- The SU(2) doublets: `v ↦ v − θ` (that is, `s_θ`) is a bijection from grade 1 onto grade −1. -/
theorem doublets : Set.BijOn (fun v => v - θ) (grade 1) (grade (-1)) := by
  have k1 : ∀ w ∈ rootList (k := 8) P8, w 7 = 1 → w - θ ∈ rootList (k := 8) P8 := by
    decide +kernel
  have k2 : ∀ w ∈ rootList (k := 8) P8, w 7 = -1 → w + θ ∈ rootList (k := 8) P8 := by
    decide +kernel
  refine ⟨fun v ⟨hv, h7⟩ => ⟨cert8.mem_rootList.2 (k1 v (cert8.mem_rootList.1 hv) h7), ?_⟩,
    fun a _ b _ h => sub_left_injective h, fun w ⟨hw, h7⟩ => ⟨w + θ, ⟨cert8.mem_rootList.2
      (k2 w (cert8.mem_rootList.1 hw) h7), ?_⟩, add_sub_cancel_right w θ⟩⟩
  · simp [h7, θ]
  · simp [h7, θ]

/-- Dimension bookkeeping (textbook branching 248 = (133,1) + (1,3) + (56,2)):
grade 0 plus the 8 Cartan directions is e7 ⊕ u(1) (126 + 7 = 133, plus `h_θ`);
grades ±2 plus `h_θ` give su(2) (1 + 1 + 1 = 3); grades ±1 give 56 doublets. -/
theorem e7_su2_dims :
    (grade 0).ncard + 7 = 133 ∧ (grade 2).ncard + (grade (-2)).ncard + 1 = 3 ∧
      (grade 1).ncard + (grade (-1)).ncard = 2 * 56 ∧
      ((grade 0).ncard + 7) + ((grade 2).ncard + (grade (-2)).ncard + 1) +
        ((grade 1).ncard + (grade (-1)).ncard) = 248 := by
  obtain ⟨h2, h1, h0, hm1, hm2⟩ := grade_card
  rw [h2, h1, h0, hm1, hm2]; norm_num

/-! ## §7 Stretch: run 908's E8 facts from the same root list -/

/-- Class of a root in Λ/2Λ ≅ F₂⁸ (simple-root coordinates mod 2). -/
def cls (v : Fin 8 → ℤ) : Fin 8 → ZMod 2 := fun j => (v j : ZMod 2)

theorem cls_neg (v : Fin 8 → ℤ) : cls (-v) = cls v := by
  ext j; simp [cls, ZMod.neg_eq_self_mod_two]

theorem cls_add (a b : Fin 8 → ℤ) : cls (a + b) = cls a + cls b := by
  ext j; simp [cls]

/-- Every root has a nonzero class, so every root-pair sign is flipped by some torus element. -/
theorem cls_ne_zero {v : Fin 8 → ℤ} (hv : IsRoot E8 v) : cls v ≠ 0 := by
  have key : ∀ w ∈ rootList (k := 8) P8, cls w ≠ 0 := by decide +kernel
  exact key v (cert8.mem_rootList.1 hv)

/-- The 120 root pairs have 120 distinct classes. -/
theorem cls_injOn : Set.InjOn cls (posRoots E8) := by
  have key : (P8.map fun l => cls (toFun l)).Nodup := by decide +kernel
  rintro _ h1 _ h2 h
  obtain ⟨a, ha, rfl⟩ := cert8.mem_posRoots.1 h1
  obtain ⟨b, hb, rfl⟩ := cert8.mem_posRoots.1 h2
  rw [List.inj_on_of_nodup_map key ha hb h]

theorem cls_image_card : (cls '' posRoots E8).ncard = 120 := by
  rw [cls_injOn.ncard_image, E8_posRoots_card]

/-- A nonzero class is flipped by exactly 128 of the 256 order-2 torus elements. -/
theorem flips_card (c : Fin 8 → ZMod 2) (hc : c ≠ 0) :
    (Finset.univ.filter fun t : Fin 8 → ZMod 2 => t ⬝ᵥ c = 1).card = 128 := by
  obtain ⟨j, hj⟩ : ∃ j, c j ≠ 0 := by
    by_contra h; push Not at h; exact hc (funext h)
  have hj1 : c j = 1 := by revert hj; generalize c j = x; revert x; decide
  let τ : (Fin 8 → ZMod 2) ≃ (Fin 8 → ZMod 2) := Equiv.addRight (Pi.single j 1)
  have hτ : ∀ t, τ t ⬝ᵥ c = t ⬝ᵥ c + 1 := by
    intro t; simp [τ, add_dotProduct, single_dotProduct, hj1]
  have h01 : (Finset.univ.filter fun t : Fin 8 → ZMod 2 => t ⬝ᵥ c = 1).card =
      (Finset.univ.filter fun t : Fin 8 → ZMod 2 => ¬ t ⬝ᵥ c = 1).card := by
    refine Finset.card_bij (fun t _ => τ t) ?_ (fun a _ b _ h => τ.injective h) ?_
    · intro t ht; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      rw [hτ, ht]; decide
    · intro s hs; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
      have := hτ (τ.symm s); rw [Equiv.apply_symm_apply] at this
      have h1 : τ.symm s ⬝ᵥ c = 1 := by
        revert hs this; generalize s ⬝ᵥ c = x; generalize τ.symm s ⬝ᵥ c = y
        revert x y; decide
      exact ⟨τ.symm s, by simpa using h1, by simp⟩
  have htot := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin 8 → ZMod 2))) (p := fun t => t ⬝ᵥ c = 1)
  rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin] at htot
  omega

/-- The 8-bit cap: if torus elements can set `m` root-pair sign bits independently (the map
`t ↦ (t·cⱼ)ⱼ` is onto), then `m ≤ 8`. -/
theorem bit_cap {m : ℕ} (c : Fin m → Fin 8 → ZMod 2)
    (hs : Function.Surjective fun t : Fin 8 → ZMod 2 => fun j => t ⬝ᵥ c j) : m ≤ 8 := by
  have := Fintype.card_le_of_surjective _ hs
  simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin] at this
  exact (Nat.pow_le_pow_iff_right (by norm_num)).1 this

/-- … and the cap is reached: the 8 simple root pairs are scrambled jointly. -/
theorem simple_scramble :
    Function.Surjective fun t : Fin 8 → ZMod 2 => fun j : Fin 8 => t ⬝ᵥ cls (Pi.single j 1) := by
  intro y; refine ⟨y, funext fun j => ?_⟩
  simp [cls, dotProduct, Pi.single_apply]

theorem toFun_zipWith {a b : List ℤ} (ha : a.length = 8) (hb : b.length = 8) :
    toFun (k := 8) (List.zipWith (· + ·) a b) = toFun a + toFun b := by
  ext j
  have hz : (List.zipWith (· + ·) a b).length = 8 := by simp [ha, hb]
  rw [toFun_eq_of_length _ hz, Pi.add_apply, toFun_eq_of_length _ ha, toFun_eq_of_length _ hb,
    List.getElem_zipWith]

/-- Base-16 key of a list (used only to make the triangle count cheap for the kernel). -/
def key : List ℤ → ℕ
  | [] => 0
  | x :: l => x.toNat + 16 * key l

theorem key_zipWith : ∀ {a b : List ℤ}, a.length = b.length → (∀ x ∈ a, 0 ≤ x) →
    (∀ x ∈ b, 0 ≤ x) → key (List.zipWith (· + ·) a b) = key a + key b
  | [], [], _, _, _ => rfl
  | [], _ :: _, h, _, _ => by simp at h
  | _ :: _, [], h, _, _ => by simp at h
  | x :: a, y :: b, h, ha, hb => by
    simp only [List.zipWith_cons_cons, key]
    rw [key_zipWith (by simpa using h) (fun z hz => ha z (by simp [hz]))
      (fun z hz => hb z (by simp [hz])), Int.toNat_add (ha x (by simp)) (hb y (by simp))]
    ring

theorem key_inj : ∀ {a b : List ℤ}, a.length = b.length → (∀ x ∈ a, 0 ≤ x ∧ x < 16) →
    (∀ x ∈ b, 0 ≤ x ∧ x < 16) → key a = key b → a = b
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, h, _, _, _ => by simp at h
  | _ :: _, [], h, _, _, _ => by simp at h
  | x :: a, y :: b, h, ha, hb, hk => by
    obtain ⟨hx0, hx1⟩ := ha x (by simp)
    obtain ⟨hy0, hy1⟩ := hb y (by simp)
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, x = m := ⟨x.toNat, (Int.toNat_of_nonneg hx0).symm⟩
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, y = n := ⟨y.toNat, (Int.toNat_of_nonneg hy0).symm⟩
    simp only [key, Int.toNat_natCast] at hk
    have hm : m < 16 := by omega
    have hn : n < 16 := by omega
    have hmn : m = n := by omega
    have hab : key a = key b := by omega
    rw [hmn, key_inj (by simpa using h) (fun z hz => ha z (by simp [hz]))
      (fun z hz => hb z (by simp [hz])) hab]

theorem zipWith_bound : ∀ {a b : List ℤ}, (∀ x ∈ a, 0 ≤ x ∧ x ≤ 6) → (∀ x ∈ b, 0 ≤ x ∧ x ≤ 6) →
    ∀ x ∈ List.zipWith (· + ·) a b, 0 ≤ x ∧ x < 16
  | [], _, _, _, x, hx => by simp at hx
  | _ :: _, [], _, _, x, hx => by simp at hx
  | u :: a, w :: b, ha, hb, x, hx => by
    simp only [List.zipWith_cons_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · obtain ⟨h1, h2⟩ := ha u (by simp)
      obtain ⟨h3, h4⟩ := hb w (by simp)
      constructor <;> omega
    · exact zipWith_bound (fun y hy => ha y (by simp [hy])) (fun y hy => hb y (by simp [hy])) x hx

/-- Entries in `[0, 6]`. -/
def smallB (l : List ℤ) : Bool := l.all fun x => decide (0 ≤ x ∧ x ≤ 6)

theorem P8_small : ∀ l ∈ P8, ∀ x ∈ l, 0 ≤ x ∧ x ≤ 6 := by
  have h : P8.all smallB = true := by decide +kernel
  intro l hl x hx
  have h1 : smallB l = true := List.all_eq_true.1 h l hl
  simp only [smallB, List.all_eq_true, decide_eq_true_eq] at h1
  exact h1 x hx

theorem P8_len : ∀ l ∈ P8, l.length = 8 := fun l hl => (cert8.sound l hl).2

/-- Ordered pairs of listed positive roots whose sum is listed. -/
def triL : List (List ℤ × List ℤ) :=
  (P8 ×ˢ P8).filter fun q => P8.contains (List.zipWith (· + ·) q.1 q.2)

/-- The same filter through base-16 keys (cheap for the kernel). -/
def triK : List (List ℤ × List ℤ) :=
  (P8 ×ˢ P8).filter fun q => (P8.map key).contains (key q.1 + key q.2)

theorem triK_length : triK.length = 2240 := by decide +kernel

theorem triL_eq_triK : triL = triK := by
  unfold triL triK
  apply List.filter_congr
  rintro ⟨a, b⟩ hq
  have ha : a ∈ P8 := (List.mem_product.1 hq).1
  have hb : b ∈ P8 := (List.mem_product.1 hq).2
  dsimp only
  have hab := key_zipWith (by rw [P8_len a ha, P8_len b hb])
    (fun x hx => (P8_small a ha x hx).1) (fun x hx => (P8_small b hb x hx).1)
  rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem, List.mem_map]
  constructor
  · intro hc; exact ⟨_, hc, hab⟩
  · rintro ⟨c, hc, hck⟩
    rw [← hab] at hck
    rwa [key_inj (by simp [P8_len c hc, P8_len a ha, P8_len b hb])
      (fun x hx => ⟨(P8_small c hc x hx).1, by linarith [(P8_small c hc x hx).2]⟩)
      (zipWith_bound (P8_small a ha) (P8_small b hb)) hck] at hc

theorem mem_triL {a b : List ℤ} :
    (a, b) ∈ triL ↔ a ∈ P8 ∧ b ∈ P8 ∧ List.zipWith (· + ·) a b ∈ P8 := by
  simp only [triL, List.mem_filter, List.mem_product, List.contains_iff_mem, and_assoc]

/-- Closed root triangles: ordered pairs of positive roots whose sum is a positive root.
2240 ordered = 1120 triangles {α, β, α + β} (`α ≠ β` since `2α` is never a root). -/
theorem triangles_card :
    {p : (Fin 8 → ℤ) × (Fin 8 → ℤ) |
      p.1 ∈ posRoots E8 ∧ p.2 ∈ posRoots E8 ∧ p.1 + p.2 ∈ posRoots E8}.ncard = 2240 := by
  have hset : {p : (Fin 8 → ℤ) × (Fin 8 → ℤ) |
      p.1 ∈ posRoots E8 ∧ p.2 ∈ posRoots E8 ∧ p.1 + p.2 ∈ posRoots E8} =
      (fun q : List ℤ × List ℤ => (toFun (k := 8) q.1, toFun (k := 8) q.2)) '' {q | q ∈ triL} := by
    ext ⟨x, y⟩
    simp only [Set.mem_ofPred_eq, Set.mem_image, cert8.mem_posRoots, Prod.mk.injEq, Prod.exists,
      mem_triL]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, ⟨c, hc, he⟩⟩
      refine ⟨a, b, ⟨ha, hb, ?_⟩, rfl, rfl⟩
      rw [← toFun_zipWith (P8_len a ha) (P8_len b hb)] at he
      rwa [← toFun_inj (P8_len c hc) (by simp [P8_len a ha, P8_len b hb]) he]
    · rintro ⟨a, b, ⟨ha, hb, hc⟩, rfl, rfl⟩
      exact ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, ⟨_, hc, toFun_zipWith (P8_len a ha) (P8_len b hb)⟩⟩
  have hinj : Set.InjOn (fun q : List ℤ × List ℤ => (toFun (k := 8) q.1, toFun (k := 8) q.2))
      {q | q ∈ triL} := by
    rintro ⟨a, b⟩ ha ⟨a', b'⟩ hb h
    simp only [Set.mem_ofPred_eq, mem_triL] at ha hb
    simp only [Prod.mk.injEq] at h ⊢
    exact ⟨toFun_inj (P8_len a ha.1) (P8_len a' hb.1) h.1,
      toFun_inj (P8_len b ha.2.1) (P8_len b' hb.2.1) h.2⟩
  have hnd : triL.Nodup := by
    unfold triL; exact (cert8.nodup'.product cert8.nodup').filter _
  have h2 : {q | q ∈ triL} = ↑triL.toFinset := by ext; simp
  rw [hset, hinj.ncard_image, h2, Set.ncard_coe_finset, List.toFinset_card_of_nodup hnd,
    triL_eq_triK, triK_length]

/-- Every closed triangle is invariant under every torus element (classes add to zero mod 2). -/
theorem triangle_invariant (a b : Fin 8 → ℤ) : cls a + cls b + cls (a + b) = 0 := by
  rw [cls_add]; ext j
  simp only [Pi.add_apply, Pi.zero_apply]
  generalize cls a j = x; generalize cls b j = y
  revert x y; decide

/-- No root is twice a root, so the triangle pairs are off the diagonal. -/
theorem not_two_root {v : Fin 8 → ℤ} (hv : IsRoot E8 v) : ¬ IsRoot E8 (v + v) := by
  intro h
  apply cls_ne_zero h
  rw [cls_add]; ext j; simp only [Pi.add_apply, Pi.zero_apply]
  generalize cls v j = x; revert x; decide

/-! ## Axioms check -/

#print axioms posRoots_storey_card
#print axioms roots_storey_card
#print axioms E8_roots_card
#print axioms tower_eq
#print axioms slab_card
#print axioms slabs_disjoint
#print axioms slabs_cover
#print axioms slab_sum
#print axioms roots_plus_rank
#print axioms type_E1
#print axioms type_E2
#print axioms type_E3
#print axioms type_E4
#print axioms type_E5
#print axioms type_E6
#print axioms type_E7
#print axioms type_E8
#print axioms grade_card
#print axioms grade_two
#print axioms grade_zero
#print axioms slab_eight
#print axioms doublets
#print axioms e7_su2_dims
#print axioms cls_injOn
#print axioms cls_image_card
#print axioms flips_card
#print axioms bit_cap
#print axioms simple_scramble
#print axioms triangles_card
#print axioms triangle_invariant
#print axioms not_two_root

end

/-! ## Part 2: Storey chain, slabs, ceilings, and highest root (from `Physics/E8/Ground.lean`) -/

section

/-!
# The clean crystal, ground file: the chain of storeys and the ceiling of each step

First file of `Physics/Storeys/` (plan: a working note of the archive). Build the tower up with no space in it and see where space pops out. This folder has no
lattice, no net, no link, no walk and no place of four or eight links. This file imports
`Tower/E8Storeys` and nothing else.

**Put in (named, not derived).** E8 itself (Mathlib's Cartan matrix `CartanMatrix.E 8`) and the
order of its eight nodes: Bourbaki's order, which is the order `Tower/E8Storeys` already uses and
the tower's own (node 3 hangs on node 1, node 4 on node 3, node 2 on node 4, then 5, 6, 7, 8 in
a row). Storey `n` is the first `n` nodes. Nothing here comes from bits and ticks.

**Shown.**
* `chain`: one statement of the chain. Storey 0 is empty, storey 8 is all of E8's roots, each
  storey lies in the next, the storeys hold 0, 2, 4, 8, 20, 40, 72, 126, 240 roots and the
  slabs 2, 2, 4, 12, 20, 32, 54, 114, which add to 240, and 240 + 8 = 248. All of it is
  re-exported from `E8Storeys` (`towerSet_card`, `slab_card`, `slab_sum`, `roots_plus_rank`).
* `ceiling n`: the coefficient on the node that step `n` adds (node `n + 1`). As a reading of
  the roots of storey `n + 1` it is the pairing with that storey's one direction that the
  storey below does not see (textbook: the fundamental coweight of the new node).
* `ceiling_below`: a root of storey `n` has ceiling `n` nought.
* `mem_slab_iff`: slab `n + 1` is exactly the roots of storey `n + 1` with ceiling `n` not nought.
* `ceiling_range`: for the seven steps below the roof, every root of storey `n + 1` has ceiling
  `n` equal to -1, 0 or 1. `ceiling_roof`: at the last step it lies between -2 and 2, and it is
  2 only for the top root `θ` and -2 only for `-θ`. This is the tower's "the slab going up
  (charge +1), the storey below (charge 0), the mirror slab going down (charge -1); E8's extra
  layer adds ±2". Finite checks over the 240 certified roots (`decide +kernel`).
* `ceiling_mirror`: the mirror of any other node keeps ceiling `n`. So the storey below, whose
  mirrors are those of nodes 1 to `n`, never changes the ceiling of its own step.
* `ceiling_neg`, `slab_up_card`: the two halves of a slab are mirror images, and the half going
  up holds 1, 1, 2, 6, 10, 16, 27 roots for steps 1 to 7 and 56 at ceiling 1 plus 1 at ceiling 2
  for the roof (finite checks over the 240).
* `ceilings_fix_root`: a root is fixed by its eight ceilings (they are its coordinates).

**NOT shown.** That a ceiling is a charge of anything physical: which ceiling is weak isospin,
hypercharge or B - L is the tower's reading, to be put in by name in the later files, never as a
theorem. That the ceiling is a latch, or that its sign is a direction of crossing (the tower's
reading). Any gate: no gate net is tied to a storey here. Level 0, the clock's U(1) with α and ω:
not in this file (it has no root; the plan says what the Ground would need). Nothing about space.
-/



/-- Storey `n`: the roots of E8 that use only the first `n` nodes (`E8Storeys.towerSet`). -/
abbrev Storey (n : ℕ) : Set (Fin 8 → ℤ) := towerSet n

/-- Slab `n`: what storey `n` adds to storey `n - 1` (`E8Storeys.slab`). -/
abbrev Slab (n : ℕ) : Set (Fin 8 → ℤ) := slab n

/-- The ceiling of step `n` (from storey `n` to storey `n + 1`): the coefficient on the new
node. -/
def ceiling (n : Fin 8) (v : Fin 8 → ℤ) : ℤ := v n

/-- **The chain**, re-exported from `E8Storeys` as one statement. -/
theorem chain :
    Storey 0 = ∅ ∧ Storey 8 = roots E8 ∧ (∀ m n : ℕ, m ≤ n → Storey m ⊆ Storey n) ∧
    (∀ n : ℕ, n ≤ 8 → (Storey n).ncard = [0, 2, 4, 8, 20, 40, 72, 126, 240].getD n 0) ∧
    (∀ n : ℕ, 1 ≤ n → n ≤ 8 → (Slab n).ncard = [0, 2, 2, 4, 12, 20, 32, 54, 114].getD n 0) ∧
    (Slab 1).ncard + (Slab 2).ncard + (Slab 3).ncard + (Slab 4).ncard + (Slab 5).ncard +
      (Slab 6).ncard + (Slab 7).ncard + (Slab 8).ncard = 240 ∧
    (roots E8).ncard + 8 = 248 := by
  refine ⟨?_, towerSet_eight, fun m n h => towerSet_mono h, towerSet_card, slab_card, slab_sum,
    roots_plus_rank⟩
  have h := towerSet_card 0 (by norm_num)
  exact (Set.ncard_eq_zero (towerSet_finite 0)).1 h

/-- A root of storey `n` has ceiling `n` nought: the storey below does not reach the new node. -/
theorem ceiling_below (n : Fin 8) {v : Fin 8 → ℤ} (hv : v ∈ Storey n) : ceiling n v = 0 :=
  hv.2 n le_rfl

/-- Slab `n + 1` is the part of storey `n + 1` whose ceiling of step `n` is not nought. -/
theorem mem_slab_iff (n : Fin 8) (v : Fin 8 → ℤ) :
    v ∈ Slab (n + 1) ↔ v ∈ Storey (n + 1) ∧ ceiling n v ≠ 0 := by
  rw [mem_slab (n + 1) (by omega) (by omega)]
  constructor
  · rintro ⟨hv, hs, h0⟩
    exact ⟨⟨hv, hs⟩, h0⟩
  · rintro ⟨⟨hv, hs⟩, h0⟩
    exact ⟨hv, hs, h0⟩

/-- **Below the roof a ceiling is -1, 0 or 1.** For steps 1 to 7 (`n < 7`), every root of
storey `n + 1` has the new node's coefficient in {-1, 0, 1}. -/
theorem ceiling_range (n : Fin 8) (hn : (n : ℕ) < 7) {v : Fin 8 → ℤ}
    (hv : v ∈ Storey (n + 1)) : ceiling n v = -1 ∨ ceiling n v = 0 ∨ ceiling n v = 1 := by
  have key : ∀ w ∈ rootList (k := 8) P8, ∀ m : Fin 8, (m : ℕ) < 7 →
      (∀ j : Fin 8, (m : ℕ) + 1 ≤ (j : ℕ) → w j = 0) → w m = -1 ∨ w m = 0 ∨ w m = 1 := by
    decide +kernel
  exact key v (cert8.mem_rootList.1 hv.1) n hn hv.2

/-- **At the roof the ceiling reaches ±2, once each.** The last step's ceiling lies between -2
and 2; it is 2 only for the top root `θ` and -2 only for `-θ`. -/
theorem ceiling_roof {v : Fin 8 → ℤ} (hv : v ∈ Storey 8) :
    (-2 ≤ ceiling 7 v ∧ ceiling 7 v ≤ 2) ∧ (ceiling 7 v = 2 ↔ v = θ) ∧
      (ceiling 7 v = -2 ↔ v = -θ) := by
  refine ⟨grade_range hv.1, ⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
  · have : v ∈ grade 2 := ⟨hv.1, h⟩
    rwa [grade_two] at this
  · subst h; rfl
  · have : v ∈ grade (-2) := ⟨hv.1, h⟩
    rwa [grade_neg_two] at this
  · subst h; rfl

/-- **The storey below keeps the ceiling.** The mirror of any node other than the new one does
not change the ceiling of step `n`. -/
theorem ceiling_mirror (n i : Fin 8) (hi : i ≠ n) (v : Fin 8 → ℤ) :
    ceiling n (refl E8 i v) = ceiling n v := by
  unfold ceiling refl
  simp [Pi.single_apply, Ne.symm hi]

/-- Turning a root round turns its ceiling round: the half of a slab going down is the mirror
image of the half going up. -/
theorem ceiling_neg (n : Fin 8) (v : Fin 8 → ℤ) : ceiling n (-v) = -ceiling n v := rfl

/-- The half of slab `n + 1` at ceiling `c`. -/
def SlabAt (n : Fin 8) (c : ℤ) : Set (Fin 8 → ℤ) :=
  {v | IsRoot E8 v ∧ ((∀ j : Fin 8, (n : ℕ) + 1 ≤ (j : ℕ) → v j = 0) ∧ v n = c)}

theorem mem_slabAt (n : Fin 8) (c : ℤ) (v : Fin 8 → ℤ) :
    v ∈ SlabAt n c ↔ v ∈ Storey (n + 1) ∧ ceiling n v = c :=
  ⟨fun ⟨hv, hs, hc⟩ => ⟨⟨hv, hs⟩, hc⟩, fun ⟨⟨hv, hs⟩, hc⟩ => ⟨hv, hs, hc⟩⟩

/-- **The half going up**: 1, 1, 2, 6, 10, 16, 27, 56 roots at ceiling 1 for steps 1 to 8, and
as many at ceiling -1. -/
theorem slab_up_card (n : Fin 8) :
    (SlabAt n 1).ncard = [1, 1, 2, 6, 10, 16, 27, 56].getD n 0 ∧
      (SlabAt n (-1)).ncard = [1, 1, 2, 6, 10, 16, 27, 56].getD n 0 := by
  simp only [SlabAt, cert8.ncard_filter]
  fin_cases n <;> exact ⟨by decide +kernel, by decide +kernel⟩

/-- A root is fixed by its eight ceilings. -/
theorem ceilings_fix_root {v w : Fin 8 → ℤ} (h : ∀ n, ceiling n v = ceiling n w) : v = w :=
  funext h

end

/-! ## Part 3: Mod-2 patterns, odd-pieces equivalence, and Coxeter element (from `Physics/E8/RootsAsPieces.lean`) -/

section

/-!
# The 240 roots of E8 as patterns of ones and noughts (the second read's Lean targets)

Second read of leads MAT-125 to MAT-129. Build on `E8Storeys` (Bourbaki node order, node `i + 1`
is `Fin` index `i`; the E8 diagram has the links 1-3, 3-4, 4-5, 5-6, 6-7, 7-8 and 2-4, i.e. in
`Fin` indices 0-2, 2-3, 3-4, 4-5, 5-6, 6-7 and 1-3).

A pattern is `x : Fin k → Bool`: which nodes are on.

Shown (all by `decide`, mostly with the kernel; all for the exact Mathlib matrices):
* §1 For a pattern on a diagram, (on nodes + on links) mod 2 is the diagram's quadratic form mod 2
  (in fact nodes minus links is exactly that form); on E8 and on the path A8 (decided here; on any forest by a textbook argument, not in Lean), nodes minus links is
  the number of pieces (pieces counted independently, as connected pieces of the on-nodes); 120 of
  the 256 patterns on E8 have an odd number of pieces.
* §2 The 240 roots taken mod 2 are exactly those 120 patterns, each hit by a root and its negative
  and by no other root.
* §3 Counterpoint: on the path of eight nodes (A8) the same count is also 120, beside its 36
  positive roots.
* §4 E7's spare: the pattern on nodes 2, 5, 7 is the only nonzero pattern killed by E7's Cartan
  matrix mod 2; it has an odd number of pieces and is the pattern of none of E7's 126 roots.
* §5 E8's highest root less twice the last simple root is, mod 2, that spare on the first seven nodes (mod 2 the twice changes nothing: this is the highest root mod 2).
* §6 The Coxeter element mod 2 (two colour classes of XOR reflections): order 15 on E8 with every
  nonzero pattern of period 15; order 9 on E7 with the spare standing still; over the integers
  c^15 = -1 on E8 and c^9 = -1 on E7.
* §7 NOR tops: rooted at the last node, for every pattern the number of on nodes whose parent is
  off (the root counting as top when on) is on nodes minus on links.
* §8 Grade sizes down the chain: 56, 27, 16, 10, 6, 2, 1, 1 (storeys 8 to 1; and 1 at coefficient 2 for E8).

NOT shown: nothing here derives E8 from the machine. These are facts about a lattice read as
patterns of ones and noughts. The second read found that gates reading the patterns do nothing
E8-specific (the same gate net says yes 120 times on the path of eight nodes, §3); the NOR-tops
identity (§7) holds on every rooted tree (by argument; Lean checks it on E8 only), so it is not E8's. The 43-gate NOR net of the explorer's
scripts is not built here.
-/


open Matrix

variable {k : ℕ}

/-! ## §1 Pieces, nodes, links, the form mod 2 -/

/-- Two nodes are joined by a link of the diagram. -/
def adjB (M : Cm k) (i j : Fin k) : Bool := decide (i ≠ j ∧ M i j ≠ 0)

/-- Number of on nodes. -/
def nodesOn (x : Fin k → Bool) : ℕ := (Finset.univ.filter fun i => x i = true).card

/-- Number of links with both ends on. -/
def linksOn (M : Cm k) (x : Fin k → Bool) : ℕ :=
  (Finset.univ.filter fun p : Fin k × Fin k =>
    p.1 < p.2 ∧ adjB M p.1 p.2 = true ∧ x p.1 = true ∧ x p.2 = true).card

/-- The pattern as integers. -/
def xz (x : Fin k → Bool) : Fin k → ℤ := fun i => if x i then 1 else 0

/-- The diagram's quadratic form `(xᵀ M x) / 2` at an on-off pattern. -/
def qForm (M : Cm k) (x : Fin k → Bool) : ℤ := (xz x ⬝ᵥ (M *ᵥ xz x)) / 2

/-- One step of growing a set of nodes inside the on-nodes along links. -/
def stepL (M : Cm k) (x : Fin k → Bool) (S : List Bool) : List Bool :=
  List.ofFn fun j : Fin k =>
    S.getD j false || ((List.finRange k).any fun m => S.getD m false && adjB M m j && x j)

/-- The on-nodes reached from node `i` through on-nodes (`k` steps are more than enough). -/
def compL (M : Cm k) (x : Fin k → Bool) (i : Fin k) : List Bool :=
  (stepL M x)^[k] (List.ofFn fun j : Fin k => decide (j = i) && x i)

/-- Number of pieces: connected pieces of the on-nodes, each counted once at its least node. -/
def pieces (M : Cm k) (x : Fin k → Bool) : ℕ :=
  ((List.finRange k).filter fun i =>
    x i && (List.finRange k).all fun j => !decide (j < i) || !(compL M x i).getD j false).length

/-- An odd number of pieces. -/
def oddPieces (M : Cm k) (x : Fin k → Bool) : Prop := pieces M x % 2 = 1

instance (M : Cm k) (x : Fin k → Bool) : Decidable (oddPieces M x) :=
  inferInstanceAs (Decidable (pieces M x % 2 = 1))

/-- The form is nodes minus links, exactly, on every pattern of E8. -/
theorem qForm_E8 : ∀ x : Fin 8 → Bool, qForm E8 x = (nodesOn x : ℤ) - linksOn E8 x := by
  decide +kernel

/-- Nodes plus links mod 2 is the form mod 2. -/
theorem parity_E8 : ∀ x : Fin 8 → Bool,
    ((nodesOn x + linksOn E8 x : ℕ) : ℤ) % 2 = qForm E8 x % 2 := by
  decide +kernel

/-- On E8 (a tree) nodes minus links is the number of pieces. -/
theorem pieces_E8 : ∀ x : Fin 8 → Bool, (pieces E8 x : ℤ) = (nodesOn x : ℤ) - linksOn E8 x := by
  decide +kernel

/-- Pieces odd iff the form is odd. -/
theorem oddPieces_iff_E8 : ∀ x : Fin 8 → Bool, oddPieces E8 x ↔ qForm E8 x % 2 = 1 := by
  decide +kernel

/-- 120 of the 256 patterns on E8 have an odd number of pieces. -/
theorem oddPieces_E8_card : (Finset.univ.filter fun x : Fin 8 → Bool => oddPieces E8 x).card = 120 := by
  decide +kernel


/-! ## §2 The 240 roots mod 2 are exactly the 120 odd-piece patterns -/

/-- A vector read mod 2 as a pattern of ones and noughts. -/
def pat (v : Fin k → ℤ) : Fin k → Bool := fun j => decide (v j % 2 = 1)

theorem pat_neg (v : Fin k → ℤ) : pat (-v) = pat v := by
  ext j; simp [pat, Int.neg_emod_two]

/-- Each pattern is the pattern of exactly two of the 240 roots (a root and its negative) if it
has an odd number of pieces, and of none otherwise. -/
theorem roots_mod2_count : ∀ x : Fin 8 → Bool,
    (rootList (k := 8) P8).countP (fun v => decide (pat v = x)) =
      if oddPieces E8 x then 2 else 0 := by
  decide +kernel

/-- The patterns of the roots are exactly the 120 patterns with an odd number of pieces. -/
theorem roots_mod2_image :
    {x : Fin 8 → Bool | ∃ v, IsRoot E8 v ∧ pat v = x} = {x | oddPieces E8 x} := by
  ext x
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨v, hv, rfl⟩
    have h := roots_mod2_count (pat v)
    have hpos : 0 < (rootList (k := 8) P8).countP (fun w => decide (pat w = pat v)) :=
      List.countP_pos_iff.2 ⟨v, cert8.mem_rootList.1 hv, by simp⟩
    split_ifs at h with h1
    · exact h1
    · omega
  · intro h
    have h2 := roots_mod2_count x
    simp only [h, ↓reduceIte] at h2
    have h3 : 0 < (rootList (k := 8) P8).countP (fun v => decide (pat v = x)) := by omega
    obtain ⟨v, hv, hp⟩ := List.countP_pos_iff.1 h3
    exact ⟨v, cert8.mem_rootList.2 hv, by simpa using hp⟩

/-- The 120 odd patterns, each hit by a root and its negative. -/
theorem roots_mod2_card :
    {x : Fin 8 → Bool | ∃ v, IsRoot E8 v ∧ pat v = x}.ncard = 120 := by
  rw [roots_mod2_image]
  have : {x : Fin 8 → Bool | oddPieces E8 x} =
      ↑(Finset.univ.filter fun x : Fin 8 → Bool => oddPieces E8 x) := by ext; simp
  rw [this, Set.ncard_coe_finset, oddPieces_E8_card]

/-! ## §3 Counterpoint: the path of eight nodes -/

abbrev A8 : Cm 8 := CartanMatrix.A 8

theorem pieces_A8 : ∀ x : Fin 8 → Bool, (pieces A8 x : ℤ) = (nodesOn x : ℤ) - linksOn A8 x := by
  decide +kernel

theorem oddPieces_iff_A8 : ∀ x : Fin 8 → Bool, oddPieces A8 x ↔ qForm A8 x % 2 = 1 := by
  decide +kernel

/-- The same count on the path of eight nodes: 120 of the 256 patterns have an odd number of
pieces. -/
theorem oddPieces_A8_card : (Finset.univ.filter fun x : Fin 8 → Bool => oddPieces A8 x).card = 120 := by
  decide +kernel

theorem certA8 : Cert A8 (posL A8 30) :=
  ⟨fun i => by revert i; decide, posL_sound _ _, by decide +kernel⟩

/-- A8 has 36 positive roots, beside the 120 odd patterns. -/
theorem A8_posRoots_card : (posRoots A8).ncard = 36 := by
  rw [certA8.ncard_posRoots]; decide +kernel

/-! ## §4 E7's spare -/

abbrev E7 : Cm 7 := CartanMatrix.E 7

/-- The Cartan matrix mod 2. -/
def Cmod (M : Cm k) : Matrix (Fin k) (Fin k) (ZMod 2) := M.map Int.cast

/-- The spare on the first seven nodes: Bourbaki nodes 2, 5, 7, `Fin` indices 1, 4, 6. -/
def spare : Fin 7 → ZMod 2 := ![0, 1, 0, 0, 1, 0, 1]

/-- The spare as a pattern. -/
def spareB : Fin 7 → Bool := fun i => decide (i = 1 ∨ i = 4 ∨ i = 6)

theorem spare_eq : ∀ i, spare i = if spareB i then 1 else 0 := by decide

theorem spare_killed : Cmod E7 *ᵥ spare = 0 := by decide

/-- The spare is the only nonzero pattern killed by E7's Cartan matrix mod 2. -/
theorem spare_unique : ∀ x : Fin 7 → ZMod 2, Cmod E7 *ᵥ x = 0 → x = 0 ∨ x = spare := by
  decide +kernel

theorem spare_pieces : pieces E7 spareB = 3 := by decide +kernel

theorem spare_odd : oddPieces E7 spareB := by decide +kernel

theorem cert7 : Cert E7 (posL E7 30) := by
  have h := cert_storey 7 (by norm_num)
  rwa [storey_eq_E] at h

theorem E7_roots_card : (roots E7).ncard = 126 := by
  rw [cert7.ncard_roots]; decide +kernel

/-- The spare is the pattern of none of E7's 126 roots. -/
theorem spare_not_root : ∀ v : Fin 7 → ℤ, IsRoot E7 v → pat v ≠ spareB := by
  intro v hv
  have key : ∀ w ∈ rootList (k := 7) (posL E7 30), pat w ≠ spareB := by decide +kernel
  exact key v (cert7.mem_rootList.1 hv)

/-! ## §5 The top root less twice the last simple root -/

/-- E8's highest root (2,3,4,6,5,4,3,2) less twice the last simple root, mod 2, is the spare on
the first seven nodes and nought on the eighth. -/
theorem top_root_spare :
    (∀ i : Fin 7, pat (θ - 2 • Pi.single 7 1 : Fin 8 → ℤ) i.castSucc = spareB i) ∧
      pat (θ - 2 • Pi.single 7 1 : Fin 8 → ℤ) 7 = false := by
  decide +kernel

/-! ## §6 The Coxeter element mod 2 and over the integers -/

/-- The simple reflection `sᵢ` as an integer matrix: `v ↦ v - (M v)ᵢ eᵢ`. -/
def reflMat (M : Cm k) (i : Fin k) : Cm k :=
  1 - Matrix.of fun a b => if a = i then M i b else 0

/-- Coxeter element: the product of the reflections of colour class `B`, after those of `A`
(each class is a set of nodes with no link between two of them, so its reflections commute). -/
def coxeter (M : Cm k) (A B : List (Fin k)) : Cm k :=
  (B.map (reflMat M)).prod * (A.map (reflMat M)).prod

/-- The same over the integers mod 2 (XOR reflections). -/
def coxeter2 (M : Cm k) (A B : List (Fin k)) : Matrix (Fin k) (Fin k) (ZMod 2) :=
  (coxeter M A B).map Int.cast

def colA8 : List (Fin 8) := [0, 3, 5, 7]
def colB8 : List (Fin 8) := [1, 2, 4, 6]
def colA7 : List (Fin 7) := [0, 3, 5]
def colB7 : List (Fin 7) := [1, 2, 4, 6]

/-- No link inside a class. -/
def indepB (M : Cm k) (A : List (Fin k)) : Bool :=
  A.all fun i => A.all fun j => decide (i = j) || decide (M i j = 0)

/-- Every node is in one of the two classes. -/
def coverB (A B : List (Fin k)) : Bool :=
  (List.finRange k).all fun i => A.contains i || B.contains i

/-- The two classes are independent sets that together hold every node. -/
theorem colours_E8 : indepB E8 colA8 = true ∧ indepB E8 colB8 = true ∧
    coverB colA8 colB8 = true := by decide +kernel

theorem colours_E7 : indepB E7 colA7 = true ∧ indepB E7 colB7 = true ∧
    coverB colA7 colB7 = true := by decide +kernel

/-- On E8 the Coxeter element mod 2 has order dividing 15. -/
theorem cox8_pow15 : coxeter2 E8 colA8 colB8 ^ 15 = 1 := by decide +kernel

/-- No nonzero pattern is fixed by the third or the fifth power. -/
theorem cox8_no_fixed : ∀ x : Fin 8 → ZMod 2, x ≠ 0 →
    (coxeter2 E8 colA8 colB8 ^ 3) *ᵥ x ≠ x ∧ (coxeter2 E8 colA8 colB8 ^ 5) *ᵥ x ≠ x := by
  decide +kernel

/-- Every nonzero pattern has period exactly 15 under the Coxeter element mod 2. -/
theorem cox8_period : ∀ x : Fin 8 → ZMod 2, x ≠ 0 →
    (∀ n, n < 15 → 0 < n → ((fun v => coxeter2 E8 colA8 colB8 *ᵥ v)^[n]) x ≠ x) ∧
      ((fun v => coxeter2 E8 colA8 colB8 *ᵥ v)^[15]) x = x := by
  decide +kernel

/-- On E7 the Coxeter element mod 2 has order dividing 9. -/
theorem cox7_pow9 : coxeter2 E7 colA7 colB7 ^ 9 = 1 := by decide +kernel

/-- On E7 the fixed points of the third power are exactly 0 and the spare. -/
theorem cox7_fixed3 : ∀ x : Fin 7 → ZMod 2,
    (coxeter2 E7 colA7 colB7 ^ 3) *ᵥ x = x ↔ x = 0 ∨ x = spare := by
  decide +kernel

/-- The spare stands still under the Coxeter element mod 2. -/
theorem cox7_spare : coxeter2 E7 colA7 colB7 *ᵥ spare = spare := by decide

/-- Over the integers the fifteenth power is minus the identity on E8. -/
theorem cox8_int : coxeter E8 colA8 colB8 ^ 15 = -1 := by decide +kernel

/-- Over the integers the ninth power is minus the identity on E7. -/
theorem cox7_int : coxeter E7 colA7 colB7 ^ 9 = -1 := by decide +kernel

/-! ## §7 NOR tops -/

/-- Parent toward the last node (index 7, Bourbaki 8); the root is its own parent. -/
def par : Fin 8 → Fin 8 := ![2, 3, 3, 4, 5, 6, 7, 7]

/-- The links of E8 are exactly the child-parent pairs of the tree rooted at the last node. -/
theorem tree_links : ∀ i j : Fin 8,
    adjB E8 i j = true ↔ (i ≠ 7 ∧ j = par i) ∨ (j ≠ 7 ∧ i = par j) := by decide

/-- On nodes with parent off (the root counting as a top when on). -/
def tops (x : Fin 8 → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin 8 => x i = true ∧ (i = 7 ∨ x (par i) = false)).card

/-- For every pattern: on nodes whose parent is off equals on nodes minus on links. -/
theorem tops_eq : ∀ x : Fin 8 → Bool, (tops x : ℤ) = (nodesOn x : ℤ) - linksOn E8 x := by
  decide +kernel

theorem tops_eq_pieces : ∀ x : Fin 8 → Bool, tops x = pieces E8 x := by decide +kernel

/-! ## §8 Grade sizes down the chain -/

/-- E8: 56 roots at last-node coefficient 1 and one at 2 (from `E8Storeys`). -/
theorem grade_E8 : (grade 1).ncard = 56 ∧ (grade 2).ncard = 1 :=
  ⟨grade_card.2.1, grade_card.1⟩

/-- Storeys 1 to 8 (`m + 1` nodes): the number of roots with last-node coefficient 1 is
1, 1, 2, 6, 10, 16, 27, 56. -/
theorem grade_one_chain (m : ℕ) (h : m + 1 ≤ 8) :
    {v | IsRoot (storey (m + 1) h) v ∧ v (Fin.last m) = 1}.ncard =
      [1, 1, 2, 6, 10, 16, 27, 56].getD m 0 := by
  rw [(cert_storey (m + 1) h).ncard_filter]
  have hm : m ≤ 7 := by omega
  interval_cases m <;> (obtain rfl : h = Nat.le_of_ble_eq_true rfl := rfl) <;> decide +kernel

/-- At last-node coefficient 2 only the eighth storey has a root (the top root), one. -/
theorem grade_two_chain (m : ℕ) (h : m + 1 ≤ 8) :
    {v | IsRoot (storey (m + 1) h) v ∧ v (Fin.last m) = 2}.ncard =
      [0, 0, 0, 0, 0, 0, 0, 1].getD m 0 := by
  rw [(cert_storey (m + 1) h).ncard_filter]
  have hm : m ≤ 7 := by omega
  interval_cases m <;> (obtain rfl : h = Nat.le_of_ble_eq_true rfl := rfl) <;> decide +kernel

end

end Physics.E8.Basic
