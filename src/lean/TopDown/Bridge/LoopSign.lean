import Mathlib

/-!
# The sign round a loop: what no relabelling removes (Z2 gauge, textbook), and what an odd loop does to a place's 240 (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOT-370, BOT-371
**Shows:**
- `relabel_closed`: a relabelling does not change the sum of the signs round any closed walk.
- `gauge_iff_loops`: in a connected net two sign patterns differ by a relabelling if and only if they have the same sign round every closed walk. So what no relabelling removes is exactly the signs round closed loops, and nothing else.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Bridge.LoopSign

open Finset

/-! ## Part A: signs, relabellings and walks, for any net -/

section A

variable {V E : Type} (src tgt : E → V)

/-- A walk along links, either way round. -/
inductive Walk : V → V → Type
  | nil (a : V) : Walk a a
  | fwd (e : E) {b : V} : Walk (tgt e) b → Walk (src e) b
  | bwd (e : E) {b : V} : Walk (src e) b → Walk (tgt e) b

variable {src tgt}

/-- The sum of the signs along a walk. -/
def Walk.sum (s : E → ZMod 2) : ∀ {a b : V}, Walk src tgt a b → ZMod 2
  | _, _, .nil _ => 0
  | _, _, .fwd e w => s e + w.sum s
  | _, _, .bwd e w => s e + w.sum s

def Walk.append : ∀ {a b c : V}, Walk src tgt a b → Walk src tgt b c → Walk src tgt a c
  | _, _, _, .nil _, w' => w'
  | _, _, _, .fwd e w, w' => .fwd e (w.append w')
  | _, _, _, .bwd e w, w' => .bwd e (w.append w')

def Walk.rev : ∀ {a b : V}, Walk src tgt a b → Walk src tgt b a
  | _, _, .nil _ => .nil _
  | _, _, .fwd e w => w.rev.append (.bwd e (.nil _))
  | _, _, .bwd e w => w.rev.append (.fwd e (.nil _))

theorem sum_append (s : E → ZMod 2) : ∀ {a b c : V} (w : Walk src tgt a b) (w' : Walk src tgt b c),
    (w.append w').sum s = w.sum s + w'.sum s
  | _, _, _, .nil _, w' => by simp [Walk.append, Walk.sum]
  | _, _, _, .fwd e w, w' => by simp [Walk.append, Walk.sum, sum_append s w w', add_assoc]
  | _, _, _, .bwd e w, w' => by simp [Walk.append, Walk.sum, sum_append s w w', add_assoc]

theorem sum_rev (s : E → ZMod 2) : ∀ {a b : V} (w : Walk src tgt a b), w.rev.sum s = w.sum s
  | _, _, .nil _ => by simp [Walk.rev, Walk.sum]
  | _, _, .fwd e w => by simp [Walk.rev, Walk.sum, sum_append, sum_rev s w, add_comm]
  | _, _, .bwd e w => by simp [Walk.rev, Walk.sum, sum_append, sum_rev s w, add_comm]

/-- The signs seen after relabelling the places by `r`. -/
def relabel (r : V → ZMod 2) (s : E → ZMod 2) : E → ZMod 2 :=
  fun e => s e + r (src e) + r (tgt e)

theorem two_eq_zero (x : ZMod 2) : x + x = 0 := by revert x; decide

theorem sum_relabel (r : V → ZMod 2) (s : E → ZMod 2) :
    ∀ {a b : V} (w : Walk src tgt a b),
      w.sum (relabel (src := src) (tgt := tgt) r s) = w.sum s + r a + r b
  | _, _, .nil a => by
      simp only [Walk.sum]
      linear_combination (-1 : ZMod 2) * two_eq_zero (r a)
  | _, _, .fwd e w => by
      simp only [Walk.sum, relabel, sum_relabel r s w]
      linear_combination two_eq_zero (r (tgt e))
  | _, _, .bwd e w => by
      simp only [Walk.sum, relabel, sum_relabel r s w]
      linear_combination two_eq_zero (r (src e))

/-- A relabelling does not change the sum of the signs round any closed walk. -/
theorem relabel_closed (r : V → ZMod 2) (s : E → ZMod 2) {a : V} (w : Walk src tgt a a) :
    w.sum (relabel (src := src) (tgt := tgt) r s) = w.sum s := by
  rw [sum_relabel]; linear_combination two_eq_zero (r a)

theorem sum_add (s t : E → ZMod 2) :
    ∀ {a b : V} (w : Walk src tgt a b), w.sum (fun e => s e + t e) = w.sum s + w.sum t
  | _, _, .nil _ => by simp [Walk.sum]
  | _, _, .fwd e w => by simp only [Walk.sum, sum_add s t w]; ring
  | _, _, .bwd e w => by simp only [Walk.sum, sum_add s t w]; ring

/-- **What no relabelling removes is exactly the signs round closed loops** (textbook Z2 gauge, any
connected net). Two sign patterns differ by a relabelling of the places if and only if they have
the same sign round every closed walk. -/
theorem gauge_iff_loops (conn : ∀ a b : V, Nonempty (Walk src tgt a b)) (s s' : E → ZMod 2) :
    (∃ r : V → ZMod 2, s' = relabel (src := src) (tgt := tgt) r s) ↔
      ∀ (a : V) (w : Walk src tgt a a), w.sum s' = w.sum s := by
  constructor
  · rintro ⟨r, rfl⟩ a w; exact relabel_closed r s w
  · intro h
    by_cases hV : Nonempty V
    · obtain ⟨v0⟩ := hV
      let t : E → ZMod 2 := fun e => s e + s' e
      let W : ∀ v, Walk src tgt v0 v := fun v => (conn v0 v).some
      refine ⟨fun v => (W v).sum t, ?_⟩
      funext e
      have hc := h v0 (((W (src e)).append (.fwd e (.nil _))).append (W (tgt e)).rev)
      have hz : (((W (src e)).append (.fwd e (.nil _))).append (W (tgt e)).rev).sum t = 0 := by
        have := sum_add s s' (((W (src e)).append (.fwd e (.nil _))).append (W (tgt e)).rev)
        simp only [t]
        rw [this, hc]; exact two_eq_zero _
      rw [sum_append, sum_append, sum_rev] at hz
      simp only [Walk.sum, t, relabel] at hz ⊢
      have c2 : (2 : ZMod 2) = 0 := by decide
      linear_combination hz + (-s e - (W (src e)).sum t - (W (tgt e)).sum t) * c2
    · exact ⟨0, funext fun e => (hV ⟨src e⟩).elim⟩

/-! ### Counting the classes -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable [Fintype V] [Fintype E]

/-- The relabelling as a map of signs: what a relabelling adds. -/
def cob : (V → ZMod 2) →+ (E → ZMod 2) where
  toFun r := fun e => r (src e) + r (tgt e)
  map_zero' := by funext e; simp
  map_add' x y := by funext e; simp only [Pi.add_apply]; ring

theorem relabel_eq (r : V → ZMod 2) (s : E → ZMod 2) :
    relabel (src := src) (tgt := tgt) r s = s + cob (src := src) (tgt := tgt) r := by
  funext e; simp only [relabel, cob, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.add_apply]; ring

theorem ker_const (r : V → ZMod 2) (hr : cob (src := src) (tgt := tgt) r = 0) :
    ∀ {a b : V} (w : Walk src tgt a b), r a = r b
  | _, _, .nil _ => rfl
  | _, _, .fwd e w => by
      have h := congrFun hr e
      simp only [cob, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.zero_apply] at h
      rw [← ker_const r hr w]
      linear_combination h + (-r (tgt e)) * (by decide : (2 : ZMod 2) = 0)
  | _, _, .bwd e w => by
      have h := congrFun hr e
      simp only [cob, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.zero_apply] at h
      rw [← ker_const r hr w]
      linear_combination h + (-r (src e)) * (by decide : (2 : ZMod 2) = 0)

theorem card_ker (conn : ∀ a b : V, Nonempty (Walk src tgt a b)) [Nonempty V] :
    Nat.card (cob (src := src) (tgt := tgt)).ker = 2 := by
  obtain ⟨v0⟩ := ‹Nonempty V›
  have : Nat.card (cob (src := src) (tgt := tgt)).ker = Nat.card (ZMod 2) := by
    refine Nat.card_congr
      { toFun := fun r => r.1 v0
        invFun := fun c => ⟨fun _ => c, by
          rw [AddMonoidHom.mem_ker]; funext e
          simp only [cob, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.zero_apply]
          exact two_eq_zero c⟩
        left_inv := fun r => by
          apply Subtype.ext; funext v
          exact ker_const r.1 (AddMonoidHom.mem_ker.mp r.2) (conn v0 v).some
        right_inv := fun c => rfl }
  rw [this]; exact Nat.card_zmod 2

open Classical in
/-- **How many loop signs are independent.** In a connected net the number of classes of sign
patterns under relabelling times `2 ^ places` is `2 ^ links * 2`; so it is `2 ^ (links - places + 1)`,
and `places ≤ links + 1`. -/
theorem classes_count (conn : ∀ a b : V, Nonempty (Walk src tgt a b)) [Nonempty V] :
    Nat.card ((E → ZMod 2) ⧸ (cob (src := src) (tgt := tgt)).range) * 2 ^ Fintype.card V =
      2 ^ Fintype.card E * 2 := by
  have h1 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (cob (src := src) (tgt := tgt)).ker
  have h2 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (cob (src := src) (tgt := tgt)).range
  have h3 : Nat.card ((V → ZMod 2) ⧸ (cob (src := src) (tgt := tgt)).ker) =
      Nat.card (cob (src := src) (tgt := tgt)).range :=
    Nat.card_congr (QuotientAddGroup.quotientKerEquivRange _).toEquiv
  rw [card_ker conn] at h1
  have hV : Nat.card (V → ZMod 2) = 2 ^ Fintype.card V := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card]
  have hE : Nat.card (E → ZMod 2) = 2 ^ Fintype.card E := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card]
  rw [hV, h3] at h1; rw [hE] at h2
  rw [h1, h2]; ring

/-- On a tree (a connected net with one link fewer than places) every sign pattern is removed by
a relabelling. -/
theorem tree_removable (conn : ∀ a b : V, Nonempty (Walk src tgt a b)) [Nonempty V]
    (htree : Fintype.card E + 1 = Fintype.card V) (s : E → ZMod 2) :
    ∃ r : V → ZMod 2, relabel (src := src) (tgt := tgt) r s = 0 := by
  have h := classes_count (src := src) (tgt := tgt) conn
  have hpos : 0 < 2 ^ Fintype.card V := by positivity
  have hQ : Nat.card ((E → ZMod 2) ⧸ (cob (src := src) (tgt := tgt)).range) = 1 := by
    have : 2 ^ Fintype.card E * 2 = 2 ^ Fintype.card V := by rw [← htree, pow_succ]
    rw [this] at h
    exact Nat.eq_of_mul_eq_mul_right hpos (by rw [h, one_mul])
  have hsub := Nat.card_eq_one_iff_unique.mp hQ
  have : (QuotientAddGroup.mk s : (E → ZMod 2) ⧸ (cob (src := src) (tgt := tgt)).range) = 0 :=
    hsub.1.elim _ _
  rw [QuotientAddGroup.eq_zero_iff] at this
  obtain ⟨r, hr⟩ := this
  refine ⟨r, ?_⟩
  funext e
  have := congrFun hr e
  simp only [relabel, cob, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at this ⊢
  simp only [Pi.zero_apply]
  linear_combination this + s e * (by decide : (2 : ZMod 2) = 0)

end A
/-! ## Part B: a lap round a loop on the eight link slots of a place (the map's own reading) -/

section B

/-- A hop across a link, read as a signed permutation of the eight slots (put in). -/
structure SP where
  perm : Equiv.Perm (Fin 8)
  sgn : Fin 8 → ℤ
  pm : ∀ i, sgn i = 1 ∨ sgn i = -1

/-- Carry a vector of slot amounts across the hop. -/
def SP.act (g : SP) (v : Fin 8 → ℤ) : Fin 8 → ℤ := fun i => g.sgn i * v (g.perm i)

/-- The hop `h` first, then `g`. -/
def SP.mul (g h : SP) : SP where
  perm := g.perm.trans h.perm
  sgn := fun i => g.sgn i * h.sgn (g.perm i)
  pm := fun i => by
    rcases g.pm i with a | a <;> rcases h.pm (g.perm i) with b | b <;> simp [a, b]

def SP.one : SP where
  perm := 1
  sgn := fun _ => 1
  pm := fun _ => Or.inl rfl

def SP.inv (g : SP) : SP where
  perm := g.perm.symm
  sgn := fun i => g.sgn (g.perm.symm i)
  pm := fun i => g.pm _

/-- The product of the signs of a hop: the parity of its NOTs. -/
def SP.par (g : SP) : ℤ := ∏ i, g.sgn i

theorem par_mul (g h : SP) : (SP.mul g h).par = g.par * h.par := by
  simp only [SP.par, SP.mul, prod_mul_distrib]
  rw [Equiv.prod_comp g.perm (fun j => h.sgn j)]

theorem par_inv (g : SP) : g.inv.par = g.par := by
  simp only [SP.par, SP.inv]
  exact Equiv.prod_comp g.perm.symm (fun j => g.sgn j)

theorem par_one : SP.one.par = 1 := by simp [SP.par, SP.one]

/-- The parity of a lap (the hops one after another) is the product of the hops' parities. -/
def hol : List SP → SP
  | [] => SP.one
  | g :: l => SP.mul g (hol l)

theorem par_hol : ∀ l : List SP, (hol l).par = (l.map SP.par).prod
  | [] => by simp [hol, par_one]
  | g :: l => by simp [hol, par_mul, par_hol l]

/-- One vector of the roots' frame: all entries `±1`, product of entries `1` (an even number of minus
signs: the 128 sign patterns of E8), or `-1` (the odd copy), or exactly two entries `±2` (the 112 pairs). -/
def IsPat (v : Fin 8 → ℤ) : Prop := (∀ i, v i = 1 ∨ v i = -1) ∧ ∏ i, v i = 1
def IsOdd (v : Fin 8 → ℤ) : Prop := (∀ i, v i = 1 ∨ v i = -1) ∧ ∏ i, v i = -1
def IsPair (v : Fin 8 → ℤ) : Prop :=
  (∀ i, v i = 0 ∨ v i = 2 ∨ v i = -2) ∧ (univ.filter fun i => v i ≠ 0).card = 2

theorem act_prod (g : SP) (v : Fin 8 → ℤ) : ∏ i, g.act v i = g.par * ∏ i, v i := by
  simp only [SP.act, SP.par, prod_mul_distrib]
  rw [Equiv.prod_comp g.perm v]

theorem act_pm (g : SP) {v : Fin 8 → ℤ} (h : ∀ i, v i = 1 ∨ v i = -1) :
    ∀ i, g.act v i = 1 ∨ g.act v i = -1 := fun i => by
  simp only [SP.act]
  rcases g.pm i with a | a <;> rcases h (g.perm i) with b | b <;> simp [a, b]

theorem par_pm (g : SP) : g.par = 1 ∨ g.par = -1 := by
  have : ∀ s : Finset (Fin 8), ∏ i ∈ s, g.sgn i = 1 ∨ ∏ i ∈ s, g.sgn i = -1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        rw [prod_insert ha]
        rcases g.pm a with x | x <;> rcases ih with y | y <;> simp [x, y]
  exact this _

/-- A hop with an even number of NOTs keeps an even sign pattern even. -/
theorem sp_pat_even (g : SP) (hg : g.par = 1) {v : Fin 8 → ℤ} (h : IsPat v) : IsPat (g.act v) :=
  ⟨act_pm g h.1, by rw [act_prod, hg, h.2]; norm_num⟩

/-- **A hop with an odd number of NOTs sends an even sign pattern (one of E8's 128) to an odd one.** -/
theorem sp_pat_odd (g : SP) (hg : g.par = -1) {v : Fin 8 → ℤ} (h : IsPat v) : IsOdd (g.act v) :=
  ⟨act_pm g h.1, by rw [act_prod, hg, h.2]; norm_num⟩

/-- Any signed permutation keeps the signed pairs (the 112). -/
theorem sp_pair (g : SP) {v : Fin 8 → ℤ} (h : IsPair v) : IsPair (g.act v) := by
  refine ⟨fun i => ?_, ?_⟩
  · simp only [SP.act]
    rcases g.pm i with a | a <;> rcases h.1 (g.perm i) with b | b | b <;> simp [a, b]
  · have : (univ.filter fun i => g.act v i ≠ 0) = univ.filter fun i => v (g.perm i) ≠ 0 := by
      ext i; simp only [mem_filter, mem_univ, true_and, SP.act]
      rcases g.pm i with a | a <;> simp [a]
    rw [this, ← h.2]
    exact Finset.card_equiv g.perm (fun i => by simp)

/-- **Two laps of an odd loop bring an even pattern back to an even pattern** (the sign squared). -/
theorem sp_pat_odd_twice (g : SP) (hg : g.par = -1) {v : Fin 8 → ℤ} (h : IsPat v) :
    IsPat ((SP.mul g g).act v) :=
  sp_pat_even _ (by rw [par_mul, hg]; norm_num) h

/-- **The loop sign is the product round the loop, and no relabelling of the places' frames
changes it.** Hops `g i` round a loop of `n + 1` places; frames `F i` (any signs, even or odd, at
each place) turn the hop `i` into `F (i + 1) · g i · (F i)⁻¹`. The product of the parities round the
loop is the same. -/
theorem relabel_lap_sign (n : ℕ) (g F : Fin (n + 1) → SP) :
    ∏ i, (SP.mul (F (finRotate (n + 1) i)) (SP.mul (g i) (F i).inv)).par = ∏ i, (g i).par := by
  simp only [par_mul, par_inv]
  rw [prod_mul_distrib, prod_mul_distrib, Equiv.prod_comp (finRotate (n + 1)) (fun j => (F j).par)]
  have hsq : (∏ i, (F i).par) * ∏ i, (F i).par = 1 := by
    have : ∀ s : Finset (Fin (n + 1)), ∏ i ∈ s, (F i).par = 1 ∨ ∏ i ∈ s, (F i).par = -1 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
          rw [prod_insert ha]
          rcases par_pm (F a) with x | x <;> rcases ih with y | y <;> simp [x, y]
    rcases this univ with h | h <;> rw [h] <;> norm_num
  calc _ = (∏ i, (g i).par) * ((∏ i, (F i).par) * ∏ i, (F i).par) := by ring
    _ = _ := by rw [hsq, mul_one]

end B

end TopDown.Bridge.LoopSign
