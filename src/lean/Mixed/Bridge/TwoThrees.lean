import Mixed.Bridge.FourIsAChi
import Physics.Particles.SpinInTheBlocks

/-!
# Two threes: the quaternion's i, j, k from the left and from the right, as words of the first four's mirrors

**Records:** CRY-192
**Shows:**
- **Shown (every item a Lean theorem; the finite checks are `decide +kernel`, no `sorry`, no new axiom, no `native_decide`).**
- §1 (a) `L_left_mult`, `R_right_mult`: for each `q` and each of the 24 roots `r` of the first four, `hq (mirW (Lw q) r) = qmul q (hq r)` and `hq (mirW (Rw q) r) = qmul (hq r) q`: the word `Lw q` is multiplication by `q` from the left and `Rw q` from the right on the 24 roots (and each lands in the 24).
- §2 (b) `carries_240`, `keeps_S_v0`, `six_keep`: for any word `l` of mirrors in roots of the first four (`IsFirst l`; in particular the six words and `N`): `mirW l` carries the 240 roots onto the 240 (it keeps `IsRoot E8`, and the word reversed is its inverse), and keeps every doubled value along the second four's.
- §3 (c) `N_on_four`, `N_formula`, `N_orth`: `N` sends each of the 24 roots to its opposite (minus the identity on the first four) and is the identity on every vector at right angles to the four: for every vector `N v = v - Σ (v, r_a) r_a` over the four roots `rOne, rI, rJ, rK` (a proof: the four are at right angles, so.
- §4 (d) `se_count`, `Mr_lit`, `closure_lit`, `word_acts_in_SE`, `squares_twelve`, `forced_twelve`: the doubled values of a vector along the four wires of `F_v0` are `pf v`.
**Does not show:**
- The six words below (found by a search in Python, run 1365, then checked here); the unit `rOne` and the units `rI, rJ, rK` of `FourIsAChi`; the frame `F_v0` of the first four (the frame in which block 0 is the vector); "the three turns are asked to be mirror-maps of the four whose square is the four's turning round,.
**Rests on:** none (mathematics only)
-/

namespace Mixed.Bridge.TwoThrees

open Physics.E8.Storeys Matrix Physics.Tick Physics.Particles Physics.E8 Physics.E8.FirstFiveStoreys
open Physics.Tick.ThreeSixtyFours (V pairD mir mir_mir mir_root pairD_mir pairD_eq mir_def)
open Physics.Particles.SpinInTheBlocks (F_v0 S_v0 dpat mirror_other_four pairD_four)
open Mixed.Bridge.FourIsAChi (qmul hq rOne rI rJ rK)

/-! ## The words -/

/-- The product of the mirrors in the roots of a list, the last root first. -/
def mirW : List V → V → V
  | [], v => v
  | r :: l, v => mir r (mirW l v)

theorem mirW_append (l₁ l₂ : List V) (v : V) : mirW (l₁ ++ l₂) v = mirW l₁ (mirW l₂ v) := by
  induction l₁ with
  | nil => rfl
  | cons r t ih => simp only [List.cons_append, mirW, ih]

/-- Every root of the list is a root of the first four. -/
def IsFirst (l : List V) : Prop := ∀ r ∈ l, r ∈ first4L

theorem isFirst_append {l₁ l₂ : List V} (h₁ : IsFirst l₁) (h₂ : IsFirst l₂) : IsFirst (l₁ ++ l₂) := by
  intro r hr
  rcases List.mem_append.1 hr with h | h
  · exact h₁ r h
  · exact h₂ r h

theorem isFirst_reverse {l : List V} (h : IsFirst l) : IsFirst l.reverse := by
  intro r hr
  exact h r (List.mem_reverse.1 hr)

/-- `Li` (found by search, run 1365): four roots of the first four. -/
def wLi : List V :=
  [![0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, -1, 0, 0, 0], ![0, 0, -1, -1, -1, 0, 0, 0],
    ![0, 1, 0, 1, 1, 0, 0, 0]]
def wLj : List V :=
  [![0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0], ![0, 1, 1, 1, 1, 0, 0, 0],
    ![0, 0, -1, -1, 0, 0, 0, 0]]
def wLk : List V :=
  [![0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, -1, 0, 0, 0, 0],
    ![0, 0, -1, -1, -1, 0, 0, 0]]
def wRi : List V :=
  [![0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, -1, 0, 0, 0], ![0, 1, 0, 1, 0, 0, 0, 0],
    ![0, 0, -1, -1, 0, 0, 0, 0]]
def wRj : List V :=
  [![0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, -1, 0, 0, 0, 0],
    ![0, 1, 0, 1, 1, 0, 0, 0]]
def wRk : List V :=
  [![0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, -1, -1, 0, 0, 0],
    ![0, 0, -1, -1, 0, 0, 0, 0]]

/-- The four's turning round: the mirrors in `rOne, rI, rJ, rK`. -/
def wN : List V := [rOne, rI, rJ, rK]

/-- `q = 0, 1, 2` for `i, j, k`. -/
def Lw : Fin 3 → List V := ![wLi, wLj, wLk]
def Rw : Fin 3 → List V := ![wRi, wRj, wRk]

/-- The quaternion units `i, j, k`. -/
def qU : Fin 3 → Fin 4 → ℤ := ![![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

/-- All words used are made of roots of the first four. -/
theorem words_first : (∀ q, IsFirst (Lw q)) ∧ (∀ q, IsFirst (Rw q)) ∧ IsFirst wN := by
  have key : ∀ l ∈ [wLi, wLj, wLk, wRi, wRj, wRk, wN], ∀ r ∈ l, r ∈ first4L := by decide +kernel
  refine ⟨fun q => ?_, fun q => ?_, key wN (by simp)⟩
  · fin_cases q
    · exact key wLi (by simp)
    · exact key wLj (by simp)
    · exact key wLk (by simp)
  · fin_cases q
    · exact key wRi (by simp)
    · exact key wRj (by simp)
    · exact key wRk (by simp)

/-! ## Additivity: a word is determined by the eight unit vectors -/

theorem mir_add (r a b : V) : mir r (a + b) = mir r a + mir r b := by
  rw [mir_def, mir_def, mir_def, pair_add_left, add_smul]
  abel

theorem mirW_add (l : List V) (a b : V) : mirW l (a + b) = mirW l a + mirW l b := by
  induction l with
  | nil => rfl
  | cons r t ih => simp only [mirW, ih, mir_add]

/-- Two words that agree on the eight unit vectors are the same map of the whole space. -/
theorem mirW_ext (l l' : List V)
    (h : ∀ i : Fin 8, mirW l (Pi.single i 1) = mirW l' (Pi.single i 1)) (v : V) :
    mirW l v = mirW l' v := by
  have key : AddMonoidHom.mk' (mirW l) (mirW_add l) = AddMonoidHom.mk' (mirW l') (mirW_add l') := by
    apply AddMonoidHom.functions_ext
    intro i x
    have hx : (Pi.single i x : V) = x • (Pi.single i 1 : V) := by
      ext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [Pi.single_apply, hj]
    rw [hx, map_zsmul, map_zsmul]
    simp only [AddMonoidHom.mk'_apply]
    rw [h i]
  exact congrArg (fun f : V →+ V => f v) key

/-- Check that two words agree on the eight unit vectors. -/
def chk (l l' : List V) : Bool :=
  (List.finRange 8).all fun i => mirW l (Pi.single i 1) == mirW l' (Pi.single i 1)

theorem chk_sound {l l' : List V} (h : chk l l' = true) (v : V) : mirW l v = mirW l' v := by
  apply mirW_ext
  intro i
  have := List.all_eq_true.1 h i (List.mem_finRange i)
  exact beq_iff_eq.1 this

/-! ## (a) The six words are the left and right products on the 24 roots -/

/-- **`Lw q` is multiplication by `q` from the left on the 24 roots, and lands in the 24.** -/
theorem L_left_mult : ∀ q : Fin 3, ∀ r ∈ first4L,
    hq (mirW (Lw q) r) = qmul (qU q) (hq r) ∧ mirW (Lw q) r ∈ first4L := by decide +kernel

/-- **`Rw q` is multiplication by `q` from the right on the 24 roots, and lands in the 24.** -/
theorem R_right_mult : ∀ q : Fin 3, ∀ r ∈ first4L,
    hq (mirW (Rw q) r) = qmul (hq r) (qU q) ∧ mirW (Rw q) r ∈ first4L := by decide +kernel

/-! ## (b) The 240 and the second four's pattern -/

theorem first_root {r : V} (h : r ∈ first4L) : IsRoot E8 r :=
  cert8.mem_rootList.2 (List.mem_of_mem_filter h)

theorem first_norm : ∀ r ∈ first4L, pairD r r = 2 := by decide +kernel

theorem mirW_root {l : List V} (hl : IsFirst l) {v : V} (hv : IsRoot E8 v) : IsRoot E8 (mirW l v) := by
  induction l with
  | nil => exact hv
  | cons r t ih =>
    exact mir_root (first_root (hl r (by simp))) _ (ih (fun s hs => hl s (by simp [hs])))

theorem mirW_rev {l : List V} (hl : IsFirst l) (v : V) : mirW l.reverse (mirW l v) = v := by
  induction l generalizing v with
  | nil => rfl
  | cons r t ih =>
    have ht : IsFirst t := fun s hs => hl s (by simp [hs])
    have hr := first_norm r (hl r (by simp))
    rw [List.reverse_cons, mirW_append]
    show mirW t.reverse (mir r (mir r (mirW t v))) = v
    rw [mir_mir (by rw [← pairD_eq]; exact hr), ih ht]

/-- **(b) A word of the first four's mirrors carries the 240 roots onto the 240.** -/
theorem carries_240 {l : List V} (hl : IsFirst l) :
    (∀ v, IsRoot E8 v → IsRoot E8 (mirW l v)) ∧
    (∀ w, IsRoot E8 w → ∃ v, IsRoot E8 v ∧ mirW l v = w) := by
  refine ⟨fun v hv => mirW_root hl hv, fun w hw => ⟨mirW l.reverse w, mirW_root (isFirst_reverse hl) hw, ?_⟩⟩
  have := mirW_rev (isFirst_reverse hl) w
  rwa [List.reverse_reverse] at this

/-- **(b) A word of the first four's mirrors keeps every doubled value along the second four's
frame `S_v0`** (for every vector, so for every root), hence keeps `dpat S_v0`. -/
theorem keeps_S_v0 {l : List V} (hl : IsFirst l) (v : V) :
    (∀ u ∈ S_v0, pairD (mirW l v) u = pairD v u) ∧ dpat S_v0 (mirW l v) = dpat S_v0 v := by
  have h : ∀ u ∈ S_v0, pairD (mirW l v) u = pairD v u := by
    intro u hu
    induction l generalizing v with
    | nil => rfl
    | cons r t ih =>
      have ht : IsFirst t := fun s hs => hl s (by simp [hs])
      show pairD (mir r (mirW t v)) u = pairD v u
      rw [(mirror_other_four.2 r (hl r (by simp)) (mirW t v) u (by simp [hu])), ih ht]
  refine ⟨h, ?_⟩
  unfold dpat
  exact List.map_congr_left h

/-- **(b) The six words and `N`: onto the 240, keeping `dpat S_v0`.** -/
theorem six_keep :
    (∀ q, (∀ v, IsRoot E8 v → IsRoot E8 (mirW (Lw q) v)) ∧ ∀ v, dpat S_v0 (mirW (Lw q) v) = dpat S_v0 v) ∧
    (∀ q, (∀ v, IsRoot E8 v → IsRoot E8 (mirW (Rw q) v)) ∧ ∀ v, dpat S_v0 (mirW (Rw q) v) = dpat S_v0 v) ∧
    ((∀ v, IsRoot E8 v → IsRoot E8 (mirW wN v)) ∧ ∀ v, dpat S_v0 (mirW wN v) = dpat S_v0 v) := by
  obtain ⟨hL, hR, hN⟩ := words_first
  exact ⟨fun q => ⟨(carries_240 (hL q)).1, fun v => (keeps_S_v0 (hL q) v).2⟩,
    fun q => ⟨(carries_240 (hR q)).1, fun v => (keeps_S_v0 (hR q) v).2⟩,
    ⟨(carries_240 hN).1, fun v => (keeps_S_v0 hN v).2⟩⟩

/-! ## (c) `N`, and the squares, anticommuting and commuting -/

/-- **`N` is minus the identity on the first four's 24 roots.** -/
theorem N_on_four : ∀ r ∈ first4L, mirW wN r = -r := by decide +kernel

theorem units_orth : (∀ a ∈ [rOne, rI, rJ, rK], ∀ b ∈ [rOne, rI, rJ, rK], a ≠ b → pairD a b = 0) ∧
    pairD rOne rOne = 2 ∧ pairD rI rI = 2 ∧ pairD rJ rJ = 2 ∧ pairD rK rK = 2 := by decide +kernel

theorem mir_eq (r v : V) : mir r v = v - pairD v r • r := rfl

theorem mir_orth {r w : V} (h : pairD r w = 0) (v : V) : pairD (mir r v) w = pairD v w := by
  rw [pairD_mir, h]; ring

/-- **`N` on any vector: `v` minus its parts along the four orthogonal roots `rOne, rI, rJ, rK`.**
So minus the identity on the four they span and the identity at right angles to them. -/
theorem N_formula (v : V) : mirW wN v =
    v - (pairD v rOne • rOne + pairD v rI • rI + pairD v rJ • rJ + pairD v rK • rK) := by
  have o : ∀ a ∈ [rOne, rI, rJ, rK], ∀ b ∈ [rOne, rI, rJ, rK], a ≠ b → pairD a b = 0 :=
    units_orth.1
  have oIO : pairD rI rOne = 0 := o _ (by simp) _ (by simp) (by decide)
  have oJO : pairD rJ rOne = 0 := o _ (by simp) _ (by simp) (by decide)
  have oKO : pairD rK rOne = 0 := o _ (by simp) _ (by simp) (by decide)
  have oJI : pairD rJ rI = 0 := o _ (by simp) _ (by simp) (by decide)
  have oKI : pairD rK rI = 0 := o _ (by simp) _ (by simp) (by decide)
  have oKJ : pairD rK rJ = 0 := o _ (by simp) _ (by simp) (by decide)
  show mir rOne (mir rI (mir rJ (mir rK v))) = _
  have p1 : pairD (mir rI (mir rJ (mir rK v))) rOne = pairD v rOne := by
    rw [mir_orth oIO, mir_orth oJO, mir_orth oKO]
  have p2 : pairD (mir rJ (mir rK v)) rI = pairD v rI := by
    rw [mir_orth oJI, mir_orth oKI]
  have p3 : pairD (mir rK v) rJ = pairD v rJ := by
    rw [mir_orth oKJ]
  rw [mir_eq rOne, p1, mir_eq rI, p2, mir_eq rJ, p3, mir_eq rK]
  abel

/-- **`N` is the identity on every vector at right angles to the four.** -/
theorem N_orth {v : V} (h1 : pairD v rOne = 0) (h2 : pairD v rI = 0) (h3 : pairD v rJ = 0)
    (h4 : pairD v rK = 0) : mirW wN v = v := by
  rw [N_formula, h1, h2, h3, h4]; simp

/-- Equality of two maps given by words, from the check on the unit vectors. -/
theorem eq_of_chk {l l' : List V} (h : chk l l' = true) : ∀ v, mirW l v = mirW l' v :=
  chk_sound h

/-- **`Lq ∘ Lq = N`**, as maps of the whole space. -/
theorem L_square : ∀ q : Fin 3, ∀ v, mirW (Lw q) (mirW (Lw q) v) = mirW wN v := by
  have h : ∀ q : Fin 3, chk (Lw q ++ Lw q) wN = true := by decide +kernel
  intro q v
  rw [← mirW_append]; exact chk_sound (h q) v

/-- **`Rq ∘ Rq = N`**, as maps of the whole space. -/
theorem R_square : ∀ q : Fin 3, ∀ v, mirW (Rw q) (mirW (Rw q) v) = mirW wN v := by
  have h : ∀ q : Fin 3, chk (Rw q ++ Rw q) wN = true := by decide +kernel
  intro q v
  rw [← mirW_append]; exact chk_sound (h q) v

/-- **`La ∘ Lb = N ∘ Lb ∘ La` for `a ≠ b`:** the three from the left anticommute, `N` the minus. -/
theorem L_anti : ∀ a b : Fin 3, a ≠ b → ∀ v,
    mirW (Lw a) (mirW (Lw b) v) = mirW wN (mirW (Lw b) (mirW (Lw a) v)) := by
  have h : ∀ a b : Fin 3, a ≠ b → chk (Lw a ++ Lw b) (wN ++ (Lw b ++ Lw a)) = true := by
    decide +kernel
  intro a b hab v
  have := chk_sound (h a b hab) v
  rwa [mirW_append, mirW_append, mirW_append] at this

/-- **`Ra ∘ Rb = N ∘ Rb ∘ Ra` for `a ≠ b`.** -/
theorem R_anti : ∀ a b : Fin 3, a ≠ b → ∀ v,
    mirW (Rw a) (mirW (Rw b) v) = mirW wN (mirW (Rw b) (mirW (Rw a) v)) := by
  have h : ∀ a b : Fin 3, a ≠ b → chk (Rw a ++ Rw b) (wN ++ (Rw b ++ Rw a)) = true := by
    decide +kernel
  intro a b hab v
  have := chk_sound (h a b hab) v
  rwa [mirW_append, mirW_append, mirW_append] at this

/-- **Every `La` commutes with every `Rb`** (all nine, as maps of the whole space). -/
theorem L_R_commute : ∀ a b : Fin 3, ∀ v, mirW (Lw a) (mirW (Rw b) v) = mirW (Rw b) (mirW (Lw a) v) := by
  have h : ∀ a b : Fin 3, chk (Lw a ++ Rw b) (Rw b ++ Lw a) = true := by decide +kernel
  intro a b v
  have := chk_sound (h a b) v
  rwa [mirW_append, mirW_append] at this

/-! ## §5 Which picks anticommute -/

/-- The word of axis `q` taken from the left (`true`) or from the right (`false`). -/
def pickW (s : Bool) (q : Fin 3) : List V := if s then Lw q else Rw q

/-- The three pairs of the pick all anticommute with `N` as the minus. -/
def antiAll (s0 s1 s2 : Bool) : Bool :=
  chk (pickW s0 0 ++ pickW s1 1) (wN ++ (pickW s1 1 ++ pickW s0 0)) &&
  chk (pickW s0 0 ++ pickW s2 2) (wN ++ (pickW s2 2 ++ pickW s0 0)) &&
  chk (pickW s1 1 ++ pickW s2 2) (wN ++ (pickW s2 2 ++ pickW s1 1))

/-- The three pairs of the pick all commute. -/
def commAll (s0 s1 s2 : Bool) : Bool :=
  chk (pickW s0 0 ++ pickW s1 1) (pickW s1 1 ++ pickW s0 0) &&
  chk (pickW s0 0 ++ pickW s2 2) (pickW s2 2 ++ pickW s0 0) &&
  chk (pickW s1 1 ++ pickW s2 2) (pickW s2 2 ++ pickW s1 1)

/-- **Of the 8 picks of `L` or `R` per axis, exactly the all-`L` and the all-`R` anticommute
throughout** (each pair as `La ∘ Lb = N ∘ Lb ∘ La`, checked on the unit vectors, hence as maps). -/
theorem two_of_eight : ∀ s0 s1 s2 : Bool, antiAll s0 s1 s2 = true ↔ (s0 = s1 ∧ s1 = s2) := by
  decide +kernel

/-- **No pick has all three pairs commuting.** -/
theorem none_commute : ∀ s0 s1 s2 : Bool, commAll s0 s1 s2 = false := by decide +kernel

/-! ## (d) The 192 signed exchanges of the four wires, and the twelve with square minus one -/

abbrev M4 := Matrix (Fin 4) (Fin 4) ℤ

/-- The `i`-th wire of the frame `F_v0`. -/
def uF (i : Fin 4) : V := F_v0.getD i 0

/-- The doubled values of a vector along the four wires of `F_v0` (`dpat F_v0`, as a function). -/
def pf (v : V) : Fin 4 → ℤ := fun i => pairD v (uF i)

/-- Half the doubled values of a root of the first four along the wires (each is 0, 1 or -1). -/
def sOf (r : V) : Fin 4 → ℤ := fun i => pairD r (uF i) / 2

/-- The matrix by which the mirror in `r` acts on the doubled values `pf`: `1 - s sᵀ`. -/
def Mr (r : V) : M4 := 1 - Matrix.vecMulVec (sOf r) (sOf r)

theorem uF_span : ∀ r ∈ first4L, (4 : ℤ) • r =
    pairD r (uF 0) • uF 0 + pairD r (uF 1) • uF 1 + pairD r (uF 2) • uF 2 + pairD r (uF 3) • uF 3 := by
  decide +kernel

theorem uF_even : ∀ r ∈ first4L, ∀ i : Fin 4, pairD r (uF i) = 2 * sOf r i := by decide +kernel

theorem uF_gram : ∀ a b : Fin 4, pairD (uF a) (uF b) = if a = b then 4 else 0 := by decide +kernel

/-- **A mirror in a root of the first four acts on the doubled values along `F_v0` by the matrix
`Mr r`** (for every vector). -/
theorem pf_mir {r : V} (hr : r ∈ first4L) (v : V) : pf (mir r v) = Mr r *ᵥ pf v := by
  have h4 := pairD_four (u0 := uF 0) (u1 := uF 1) (u2 := uF 2) (u3 := uF 3) (r := r)
    (uF_span r hr) v
  have e0 := uF_even r hr 0
  have e1 := uF_even r hr 1
  have e2 := uF_even r hr 2
  have e3 := uF_even r hr 3
  have hd : sOf r 0 * pf v 0 + sOf r 1 * pf v 1 + sOf r 2 * pf v 2 + sOf r 3 * pf v 3 =
      2 * pairD v r := by
    simp only [pf]
    rw [e0, e1, e2, e3] at h4
    linarith
  have hm : ∀ i, pf (mir r v) i = pf v i - pairD v r * (2 * sOf r i) := by
    intro i
    simp only [pf]; rw [pairD_mir, uF_even r hr i]
  have hi : ∀ i, sOf r i * (sOf r 0 * pf v 0 + sOf r 1 * pf v 1 + sOf r 2 * pf v 2 +
      sOf r 3 * pf v 3) = sOf r i * (2 * pairD v r) := by
    intro i; rw [hd]
  funext i
  rw [hm i]
  simp only [Mr, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.sub_apply,
    Matrix.vecMulVec_apply, Matrix.one_apply]
  fin_cases i <;> simp <;> linarith [hi 0, hi 1, hi 2, hi 3]

/-- The matrix by which a word acts on the doubled values. -/
def patMat : List V → M4
  | [] => 1
  | r :: l => Mr r * patMat l

theorem pf_mirW {l : List V} (hl : IsFirst l) (v : V) : pf (mirW l v) = patMat l *ᵥ pf v := by
  induction l with
  | nil => simp [mirW, patMat]
  | cons r t ih =>
    have ht : IsFirst t := fun s hs => hl s (by simp [hs])
    show pf (mir r (mirW t v)) = (Mr r * patMat t) *ᵥ pf v
    rw [pf_mir (hl r (by simp)), ih ht, Matrix.mulVec_mulVec]

theorem patMat_append (l₁ l₂ : List V) : patMat (l₁ ++ l₂) = patMat l₁ * patMat l₂ := by
  induction l₁ with
  | nil => simp [patMat]
  | cons r t ih => simp only [List.cons_append, patMat, ih, Matrix.mul_assoc]

/-- The product of two 4 x 4 matrices written out (so that the kernel multiplies cheaply). -/
def mm (A B : M4) : M4 :=
  Matrix.of fun i j => A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j + A i 3 * B 3 j

theorem mm_eq (A B : M4) : mm A B = A * B := by
  ext i j
  simp [mm, Matrix.mul_apply, Fin.sum_univ_four]

/-- The 24 orderings of the four wires (written out: the library's `List.permutations` is defined by
well-founded recursion, which the kernel will not unfold). -/
def perms : List (List ℕ) :=
  [[0, 1, 2, 3],
   [0, 1, 3, 2],
   [0, 2, 1, 3],
   [0, 2, 3, 1],
   [0, 3, 1, 2],
   [0, 3, 2, 1],
   [1, 0, 2, 3],
   [1, 0, 3, 2],
   [1, 2, 0, 3],
   [1, 2, 3, 0],
   [1, 3, 0, 2],
   [1, 3, 2, 0],
   [2, 0, 1, 3],
   [2, 0, 3, 1],
   [2, 1, 0, 3],
   [2, 1, 3, 0],
   [2, 3, 0, 1],
   [2, 3, 1, 0],
   [3, 0, 1, 2],
   [3, 0, 2, 1],
   [3, 1, 0, 2],
   [3, 1, 2, 0],
   [3, 2, 0, 1],
   [3, 2, 1, 0]]

/-- The 8 rows of signs with an even number of minus signs (as `SpinInTheBlocks.spinP`). -/
def evenSigns : List (List ℤ) :=
  [[1, 1, 1, 1], [1, 1, -1, -1], [1, -1, 1, -1], [1, -1, -1, 1], [-1, 1, 1, -1], [-1, 1, -1, 1],
    [-1, -1, 1, 1], [-1, -1, -1, -1]]

theorem evenSigns_spec : evenSigns = Physics.Particles.SpinInTheBlocks.spinP := by decide +kernel

/-- Wire `j` goes to wire `p j` with the sign `s j`. -/
def seMat (p : List ℕ) (s : List ℤ) : M4 :=
  Matrix.of fun i j => if p.getD j 0 = (i : ℕ) then s.getD j 0 else 0

/-- **The signed exchanges of four wires with an even number of sign changes.** -/
def SE : List M4 := perms.flatMap fun p => evenSigns.map (seMat p)

/-- The sixteen entries of a matrix as a list. -/
def flat (A : M4) : List ℤ :=
  [A 0 0, A 0 1, A 0 2, A 0 3, A 1 0, A 1 1, A 1 2, A 1 3, A 2 0, A 2 1, A 2 2, A 2 3, A 3 0, A 3 1,
    A 3 2, A 3 3]

/-- The sixteen entries decide the matrix. -/
theorem flat_inj {A B : M4} (h : flat A = flat B) : A = B := by
  simp only [flat, List.cons.injEq, and_true] at h
  obtain ⟨h00, h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23, h30, h31, h32, h33⟩ := h
  ext i j
  fin_cases i <;> fin_cases j <;> assumption

/-- The sixteen entries of the 192, as lists (the kernel compares lists, not matrices). -/
def SEf : List (List ℤ) := SE.map flat

/-- **192 signed exchanges, all different, every entry 0, 1 or -1.** -/
theorem se_count : SE.length = 192 ∧ SEf.Nodup ∧ perms.length = 24 ∧
    evenSigns.length = 8 ∧ (∀ f ∈ SEf, ∀ x ∈ f, x = 0 ∨ x = 1 ∨ x = -1) := by
  decide +kernel

/-- The product of two matrices written out on their sixteen entries. -/
def mmf (A B : List ℤ) : List ℤ :=
  (List.range 16).map fun n =>
    A.getD (4 * (n / 4)) 0 * B.getD (n % 4) 0 + A.getD (4 * (n / 4) + 1) 0 * B.getD (4 + n % 4) 0 +
    A.getD (4 * (n / 4) + 2) 0 * B.getD (8 + n % 4) 0 + A.getD (4 * (n / 4) + 3) 0 * B.getD (12 + n % 4) 0

theorem flat_mm (A B : M4) : flat (mm A B) = mmf (flat A) (flat B) := rfl

/-- The twelve different matrices `Mr r` of the 24 roots `r` of the first four (`Mr (-r) = Mr r`),
written out (computed by `#eval` and checked below). Each is a signed exchange of two wires. -/
def MrLit : List (List ℤ) :=
  [[0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1], [1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1],
   [1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0], [0, -1, 0, 0, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1],
   [0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1], [1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0],
   [0, 0, -1, 0, 0, 1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0],
   [1, 0, 0, 0, 0, 0, -1, 0, 0, -1, 0, 0, 0, 0, 0, 1], [0, 0, 0, -1, 0, 1, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0],
   [1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 1, 0, 0, -1, 0, 0], [1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0, 0, -1, 0]]

/-- **Each mirror of the first four acts on the doubled values along the wires of `F_v0` as one of
twelve matrices (a signed exchange of two wires, the other two left alone), the 24 roots give each
twice (`r` and `-r`).** -/
theorem Mr_lit : ∀ r ∈ first4L, flat (Mr r) ∈ MrLit := by decide +kernel

/-- **Multiplying a signed exchange by any of those twelve from the left gives a signed exchange**
(12 times 192 products). -/
theorem closure_lit : flat (1 : M4) ∈ SEf ∧ ∀ M ∈ MrLit, ∀ f ∈ SEf, mmf M f ∈ SEf := by
  decide +kernel

theorem mem_SE {A : M4} (h : flat A ∈ SEf) : A ∈ SE := by
  obtain ⟨B, hB, hBe⟩ := List.mem_map.1 h
  rw [← flat_inj hBe]; exact hB

/-- **Every word of the first four's mirrors acts on the four wires' doubled values as one of the
192 signed exchanges.** -/
theorem word_acts_in_SE {l : List V} (hl : IsFirst l) :
    patMat l ∈ SE ∧ ∀ v, pf (mirW l v) = patMat l *ᵥ pf v := by
  refine ⟨?_, fun v => pf_mirW hl v⟩
  induction l with
  | nil => exact mem_SE closure_lit.1
  | cons r t ih =>
    have ht : IsFirst t := fun s hs => hl s (by simp [hs])
    have h := closure_lit.2 _ (Mr_lit r (hl r (by simp))) _ (List.mem_map.2 ⟨_, ih ht, rfl⟩ : flat (patMat t) ∈ SEf)
    show patMat (r :: t) ∈ SE
    apply mem_SE
    show flat (Mr r * patMat t) ∈ SEf
    rw [← mm_eq, flat_mm]
    exact h

/-! ### A word is determined by its matrix -/

theorem span_inv {l : List V} (hl : IsFirst l) (v : V) :
    ∃ c0 c1 c2 c3 : ℤ, (4 : ℤ) • mirW l v =
      (4 : ℤ) • v + c0 • uF 0 + c1 • uF 1 + c2 • uF 2 + c3 • uF 3 := by
  induction l with
  | nil => exact ⟨0, 0, 0, 0, by simp [mirW]⟩
  | cons r t ih =>
    have ht : IsFirst t := fun s hs => hl s (by simp [hs])
    obtain ⟨c0, c1, c2, c3, h⟩ := ih ht
    have hr := uF_span r (hl r (by simp))
    refine ⟨c0 - pairD (mirW t v) r * pairD r (uF 0), c1 - pairD (mirW t v) r * pairD r (uF 1),
      c2 - pairD (mirW t v) r * pairD r (uF 2), c3 - pairD (mirW t v) r * pairD r (uF 3), ?_⟩
    show (4 : ℤ) • mir r (mirW t v) = _
    rw [mir_eq, smul_sub]
    have e : (4 : ℤ) • (pairD (mirW t v) r • r) = pairD (mirW t v) r • ((4 : ℤ) • r) :=
      smul_comm _ _ _
    rw [e, hr, h]
    module

/-- **If two words of the first four's mirrors act the same on the doubled values of a vector they
give the same vector.** -/
theorem eq_of_pf {l l' : List V} (hl : IsFirst l) (hl' : IsFirst l') (v : V)
    (h : pf (mirW l v) = pf (mirW l' v)) : mirW l v = mirW l' v := by
  obtain ⟨c0, c1, c2, c3, e⟩ := span_inv hl v
  obtain ⟨d0, d1, d2, d3, e'⟩ := span_inv hl' v
  have g := uF_gram
  have key : ∀ j : Fin 4, pairD ((4 : ℤ) • mirW l v) (uF j) = pairD ((4 : ℤ) • mirW l' v) (uF j) := by
    intro j
    simp only [pairD_eq, Physics.E8.FirstFiveStoreys.pair_smul_left]
    have := congrFun h j
    simp only [pf, pairD_eq] at this
    rw [this]
  have gj : ∀ a b : Fin 4, Physics.E8.FirstFiveStoreys.pair (uF a) (uF b) = if a = b then 4 else 0 := by
    intro a b; rw [← pairD_eq]; exact g a b
  have k0 := key 0
  have k1 := key 1
  have k2 := key 2
  have k3 := key 3
  rw [e, e'] at k0 k1 k2 k3
  simp only [pairD_eq, Physics.E8.FirstFiveStoreys.pair_add_left, Physics.E8.FirstFiveStoreys.pair_smul_left, gj] at k0 k1 k2 k3
  simp at k0 k1 k2 k3
  have c0d : c0 = d0 := by linarith
  have c1d : c1 = d1 := by linarith
  have c2d : c2 = d2 := by linarith
  have c3d : c3 = d3 := by linarith
  subst c0d c1d c2d c3d
  have h4 : (4 : ℤ) • mirW l v = (4 : ℤ) • mirW l' v := by rw [e, e']
  funext i
  have := congrFun h4 i
  simp at this
  omega

/-- **A word is determined by its matrix: two words of the first four's mirrors with the same matrix
on the four wires are the same map of the whole space.** -/
theorem eq_of_patMat {l l' : List V} (hl : IsFirst l) (hl' : IsFirst l')
    (h : patMat l = patMat l') (v : V) : mirW l v = mirW l' v := by
  apply eq_of_pf hl hl'
  rw [pf_mirW hl, pf_mirW hl', h]

theorem mulVec_pf (M : M4) (i j : Fin 4) : (M *ᵥ pf (uF j)) i = 4 * M i j := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, pf, uF_gram]
  fin_cases j <;> simp <;> ring

/-! ### The twelve -/

/-- The twelve words: `Lq`, `Rq`, and each with `N` on top (the opposite, `-Lq`, `-Rq`). -/
def twelveWords : List (List V) :=
  [wLi, wLj, wLk, wRi, wRj, wRk, wN ++ wLi, wN ++ wLj, wN ++ wLk, wN ++ wRi, wN ++ wRj, wN ++ wRk]

theorem twelve_first : ∀ w ∈ twelveWords, IsFirst w := by
  have : ∀ w ∈ twelveWords, ∀ r ∈ w, r ∈ first4L := by decide +kernel
  exact this

/-- The matrices of the twelve words. -/
def twelve : List M4 := twelveWords.map patMat

/-- **Exactly 12 of the 192 square to minus the identity; they are the matrices of `±Lq, ±Rq`**
(read through the sixteen entries). -/
theorem squares_twelve :
    (SE.filter fun A => decide (flat (mm A A) = flat (-1 : M4))).length = 12 ∧
    (twelve.map flat).Nodup ∧ (∀ A ∈ twelve, flat A ∈ SEf) ∧
    (∀ A ∈ SE, flat (mm A A) = flat (-1 : M4) ↔ flat A ∈ twelve.map flat) := by
  decide +kernel

/-- Each of the twelve words squares to `N`, as a map of the whole space. -/
theorem twelve_square : ∀ w ∈ twelveWords, chk (w ++ w) wN = true := by decide +kernel

/-- **The maps made of the four's mirrors whose square is `N` are exactly the twelve**: any word
`l` of mirrors in roots of the first four with `l ∘ l = N` is the same map as one of the twelve
words `±Lq, ±Rq`; and each of the twelve has square `N` (`twelve_square`). -/
theorem forced_twelve {l : List V} (hl : IsFirst l) (h : ∀ v, mirW l (mirW l v) = mirW wN v) :
    ∃ w ∈ twelveWords, ∀ v, mirW l v = mirW w v := by
  have hN : IsFirst wN := words_first.2.2
  -- the matrix of `l` squares to the matrix of `N`
  have hsq : patMat l * patMat l = patMat wN := by
    have key : ∀ j : Fin 4, (patMat l * patMat l) *ᵥ pf (uF j) = patMat wN *ᵥ pf (uF j) := by
      intro j
      have e1 := pf_mirW (isFirst_append hl hl) (uF j)
      have e2 := pf_mirW hN (uF j)
      rw [patMat_append] at e1
      have e3 : mirW (l ++ l) (uF j) = mirW wN (uF j) := by rw [mirW_append]; exact h _
      rw [← e1, ← e2, e3]
    ext i j
    have := congrFun (key j) i
    rw [mulVec_pf, mulVec_pf] at this
    linarith
  have hN' : patMat wN = -1 := by
    apply flat_inj
    decide +kernel
  have hA : mm (patMat l) (patMat l) = -1 := by rw [mm_eq, hsq, hN']
  obtain ⟨hmem, -⟩ := word_acts_in_SE hl
  obtain ⟨-, -, -, hiff⟩ := squares_twelve
  have hin : flat (patMat l) ∈ twelve.map flat := (hiff _ hmem).1 (by rw [hA])
  obtain ⟨B, hB, hBe⟩ := List.mem_map.1 hin
  have hBl : B = patMat l := flat_inj hBe
  obtain ⟨w, hw, hwe⟩ := List.mem_map.1 hB
  refine ⟨w, hw, fun v => eq_of_patMat hl (twelve_first w hw) ?_ v⟩
  rw [hwe, hBl]

#print axioms L_left_mult
#print axioms R_right_mult
#print axioms carries_240
#print axioms keeps_S_v0
#print axioms N_formula
#print axioms L_anti
#print axioms R_anti
#print axioms L_R_commute
#print axioms two_of_eight
#print axioms word_acts_in_SE
#print axioms squares_twelve
#print axioms forced_twelve

end Mixed.Bridge.TwoThrees
