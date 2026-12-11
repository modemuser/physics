import Mathlib
import Reached.LightConeAndLocality

/-!
# Z_2 Gauge Loop-Sign Invariants on `E_8` Tree, `FCC12`, and `BCC12`

**Records:** CRY-068, CRY-423
**Shows:**
- Proves the main results (z2Sign_add, z2Sign_inj, walkHolonomy_append, walkHolonomy_rev, zmod2_add_self, zmod2_sub_eq_add, zmod2_add_eq_zero_iff, zmod2_eq_add_iff) on the module's objects.
**Does not show:**
- Establishes the stated target match on the module's objects under its explicit hypotheses; physical identifications and unstated assumptions remain outside the proof.
**Rests on:** none (mathematics only)
-/

namespace Reached.Z2GaugeLoops

open Matrix BigOperators
open scoped Kronecker
open Physics.E8.Storeys Physics.SpaceTime Physics.Tick Physics.Billiard Physics.E8 Physics.Particles Physics.Stack Physics.E8.Ground Physics.E8.Roof Physics.Billiard.Ten
  Physics.Stack.Weil16 Physics.E8.Hamming8ToE8
  Physics.Particles.GaugeAnomaliesAndChirality
  Physics.Particles.E10126AndE11E12GravityLine
  Physics.SpaceTime.E12ParityAndS1WaveBridge
  Reached.LightConeAndLocality

/-! ## §5 `Z_2` Gauge Complete Loop-Sign Invariant on `E_8` Tree, `FCC12`, and `BCC12` (`CRY-068`) -/

/-- Additive subgroup of symmetric edge `ZMod 2` assignments supported on `adj`. -/
def z2ConfigSub (V : Type*) (adj : V → V → Prop) : AddSubgroup (V → V → ZMod 2) where
  carrier := { A | (∀ u v, A v u = A u v) ∧ (∀ u v, ¬ adj u v → A u v = 0) }
  zero_mem' := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
  add_mem' := by
    intro A B ⟨hAs, hAz⟩ ⟨hBs, hBz⟩
    exact ⟨fun u v => by simp [hAs u v, hBs u v], fun u v hn => by simp [hAz u v hn, hBz u v hn]⟩
  neg_mem' := by
    intro A ⟨hAs, hAz⟩
    exact ⟨fun u v => by simp [hAs u v], fun u v hn => by simp [hAz u v hn]⟩

/-- Vertex `Z_2` flip coboundary `(d0 g) u v = g u + g v` on edges, `0` off edges. -/
def z2GaugeCoboundary (V : Type*) (adj : V → V → Prop) [DecidableRel adj]
    (hsymm : ∀ u v, adj u v → adj v u) :
    (V → ZMod 2) →+ z2ConfigSub V adj where
  toFun g := ⟨fun u v => if adj u v then g u + g v else 0, by
    refine ⟨fun u v => ?_, fun u v hn => by simp [hn]⟩
    by_cases h : adj u v
    · have hvu : adj v u := hsymm u v h
      simp [h, hvu, add_comm]
    · have hvu : ¬ adj v u := fun hv => h (hsymm v u hv)
      simp [h, hvu]⟩
  map_zero' := by ext u v; by_cases h : adj u v <;> simp [h]
  map_add' g₁ g₂ := by
    ext u v
    by_cases h : adj u v
    · simp only [AddSubgroup.coe_add, Pi.add_apply, h, ↓reduceIte]
      ring
    · simp [h]

/-- Multiplicative `{+1, -1} ⊂ ℤ` sign associated with `a : ZMod 2`. -/
def z2Sign (a : ZMod 2) : ℤ :=
  if a = 0 then 1 else -1

private lemma z2Sign_add (a b : ZMod 2) : z2Sign (a + b) = z2Sign a * z2Sign b := by
  fin_cases a <;> fin_cases b <;> rfl

private lemma z2Sign_inj : Function.Injective z2Sign := by
  intro a b h
  fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h (by decide)

/-- Directed walks in `(V, adj)`. -/
inductive GWalk {V : Type*} (adj : V → V → Prop) : V → V → Type _ where
  | nil (x : V) : GWalk adj x x
  | cons {x y z : V} (h : adj x y) (w : GWalk adj y z) : GWalk adj x z

/-- `ZMod 2` holonomy along a walk (`0` means `+1`, `1` means `-1`). -/
def walkHolonomy {V : Type*} {adj : V → V → Prop} (A : V → V → ZMod 2) :
    ∀ {x y : V}, GWalk adj x y → ZMod 2
  | _, _, GWalk.nil _ => 0
  | x, _, @GWalk.cons _ _ _ y _ _ w => A x y + walkHolonomy A w

/-- Multiplicative `{+1, -1}` loop/walk product along `w`. -/
def walkSign {V : Type*} {adj : V → V → Prop} (A : V → V → ZMod 2) {x y : V} (w : GWalk adj x y) : ℤ :=
  z2Sign (walkHolonomy A w)

private def walkAppend {V : Type*} {adj : V → V → Prop} :
    ∀ {x y z : V}, GWalk adj x y → GWalk adj y z → GWalk adj x z
  | _, _, _, GWalk.nil _, w2 => w2
  | _, _, _, GWalk.cons h w1, w2 => GWalk.cons h (walkAppend w1 w2)

private def walkRev {V : Type*} {adj : V → V → Prop} (hsymm : ∀ u v, adj u v → adj v u) :
    ∀ {x y : V}, GWalk adj x y → GWalk adj y x
  | _, _, GWalk.nil x => GWalk.nil x
  | _, _, GWalk.cons h w => walkAppend (walkRev hsymm w) (GWalk.cons (hsymm _ _ h) (GWalk.nil _))

private lemma walkHolonomy_append {V : Type*} {adj : V → V → Prop} (A : V → V → ZMod 2) :
    ∀ {x y z : V} (w1 : GWalk adj x y) (w2 : GWalk adj y z),
      walkHolonomy A (walkAppend w1 w2) = walkHolonomy A w1 + walkHolonomy A w2
  | _, _, _, GWalk.nil _, _ => by simp [walkAppend, walkHolonomy]
  | _, _, _, GWalk.cons _ w1, w2 => by simp [walkAppend, walkHolonomy, walkHolonomy_append A w1 w2, add_assoc]

private lemma walkHolonomy_rev {V : Type*} {adj : V → V → Prop}
    (hsymm : ∀ u v, adj u v → adj v u) (A : z2ConfigSub V adj) :
    ∀ {x y : V} (w : GWalk adj x y), walkHolonomy A.1 (walkRev hsymm w) = walkHolonomy A.1 w
  | _, _, GWalk.nil _ => rfl
  | _, _, GWalk.cons _ w => by
      simp only [walkRev, walkHolonomy_append, walkHolonomy, A.2.1 _ _,
        walkHolonomy_rev hsymm A w]
      ring

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> rfl

private lemma zmod2_sub_eq_add (a b : ZMod 2) : a - b = a + b := by
  revert a b; decide

private lemma zmod2_add_eq_zero_iff (a b : ZMod 2) : a + b = 0 ↔ a = b := by
  revert a b; decide

private lemma zmod2_eq_add_iff (a b c : ZMod 2) : a + (b + c) = 0 ↔ b = a + c := by
  revert a b c; decide

private lemma walkHolonomy_coboundary {V : Type*} {adj : V → V → Prop} [DecidableRel adj]
    (hsymm : ∀ u v, adj u v → adj v u) (g : V → ZMod 2) :
    ∀ {x y : V} (w : GWalk adj x y),
      walkHolonomy (z2GaugeCoboundary V adj hsymm g).1 w = g x + g y
  | x, _, GWalk.nil _ => by simp [walkHolonomy, zmod2_add_self]
  | x, _, GWalk.cons (y := y) (z := z) h w => by
      have ih := walkHolonomy_coboundary hsymm g w
      change (if adj x y then g x + g y else 0) +
          walkHolonomy (z2GaugeCoboundary V adj hsymm g).1 w = g x + g z
      simp only [h, ↓reduceIte, ih]
      calc (g x + g y) + (g y + g z) = g x + (g y + g y) + g z := by ring
        _ = g x + 0 + g z := by rw [zmod2_add_self]
        _ = g x + g z := by simp

private lemma walkHolonomy_add {V : Type*} {adj : V → V → Prop} (A B : V → V → ZMod 2) :
    ∀ {x y : V} (w : GWalk adj x y),
      walkHolonomy (A + B) w = walkHolonomy A w + walkHolonomy B w
  | _, _, GWalk.nil _ => by simp [walkHolonomy]
  | _, _, GWalk.cons _ w => by
      simp only [walkHolonomy, Pi.add_apply, walkHolonomy_add A B w]
      ring

private lemma z2_pure_gauge_iff {V : Type*} [Nonempty V] (adj : V → V → Prop) [DecidableRel adj]
    (hsymm : ∀ u v, adj u v → adj v u)
    (hconn : ∀ u v : V, Nonempty (GWalk adj u v))
    (A : z2ConfigSub V adj) :
    A ∈ (z2GaugeCoboundary V adj hsymm).range ↔
      ∀ (x : V) (c : GWalk adj x x), walkHolonomy A.1 c = 0 := by
  constructor
  · rintro ⟨g, rfl⟩ x c
    rw [walkHolonomy_coboundary, zmod2_add_self]
  · intro htriv
    obtain ⟨v₀⟩ := ‹Nonempty V›
    let g : V → ZMod 2 := fun x => walkHolonomy A.1 (Classical.choice (hconn v₀ x))
    refine ⟨g, Subtype.ext (funext fun x => funext fun y => ?_)⟩
    by_cases hadj : adj x y
    · let px := Classical.choice (hconn v₀ x)
      let py := Classical.choice (hconn v₀ y)
      let c : GWalk adj v₀ v₀ := walkAppend px (GWalk.cons hadj (walkRev hsymm py))
      have h0 : walkHolonomy A.1 c = 0 := htriv v₀ c
      simp only [c, walkHolonomy_append, walkHolonomy, walkHolonomy_rev hsymm A] at h0
      have hxy : A.1 x y = g x + g y := (zmod2_eq_add_iff (g x) (A.1 x y) (g y)).mp h0
      simp [z2GaugeCoboundary, hadj, hxy]
    · simp [z2GaugeCoboundary, hadj, A.2.2 x y hadj]

/-- Undirected edge count of a symmetric irreflexive graph `(V, adj)`. -/
def numUEdges (V : Type*) [Fintype V] (adj : V → V → Prop) [DecidableRel adj] : ℕ :=
  (Finset.univ.filter fun p : V × V => adj p.1 p.2).card / 2

private lemma numUEdges_eq_of_deg {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) [DecidableRel adj] (d : ℕ)
    (step : Fin d → V → V)
    (hstep_adj : ∀ x e, adj x (step e x))
    (hstep_inj : ∀ x e1 e2, step e1 x = step e2 x → e1 = e2)
    (hstep_surj : ∀ x y, adj x y → ∃ e, step e x = y) :
    numUEdges V adj = (d * Fintype.card V) / 2 := by
  unfold numUEdges
  have hbij : (Finset.univ : Finset (V × Fin d)).card =
      (Finset.univ.filter fun p : V × V => adj p.1 p.2).card := by
    refine Finset.card_bij (fun p _ => (p.1, step p.2 p.1)) ?_ ?_ ?_
    · intro ⟨x, e⟩ _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hstep_adj x e⟩
    · intro ⟨x1, e1⟩ _ ⟨x2, e2⟩ _ h
      have hx : x1 = x2 := congrArg Prod.fst h
      subst hx
      have he : step e1 x1 = step e2 x1 := congrArg Prod.snd h
      exact Prod.ext rfl (hstep_inj x1 e1 e2 he)
    · intro ⟨x, y⟩ hy
      obtain ⟨e, rfl⟩ := hstep_surj x y (Finset.mem_filter.mp hy).2
      exact ⟨(x, e), Finset.mem_univ _, rfl⟩
  rw [← hbij, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Nat.mul_comm]

private lemma numUEdges_card_equiv {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) [DecidableRel adj]
    (hsymm : ∀ u v, adj u v → adj v u) (hirr : ∀ u, ¬ adj u u) :
    Nat.card (z2ConfigSub V adj) = 2 ^ numUEdges V adj := by
  classical
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let UEdgeIdx := { p : Fin (Fintype.card V) × Fin (Fintype.card V) //
    p.1 < p.2 ∧ adj (e.symm p.1) (e.symm p.2) }
  let LEdgeIdx := { p : Fin (Fintype.card V) × Fin (Fintype.card V) //
    p.2 < p.1 ∧ adj (e.symm p.1) (e.symm p.2) }
  let DEdge := { p : Fin (Fintype.card V) × Fin (Fintype.card V) //
    adj (e.symm p.1) (e.symm p.2) }
  have hDEdge : DEdge ≃ (UEdgeIdx ⊕ LEdgeIdx) :=
    { toFun := fun ⟨⟨i, j⟩, hij⟩ =>
        if h : i < j then Sum.inl ⟨⟨i, j⟩, h, hij⟩
        else Sum.inr ⟨⟨i, j⟩, lt_of_le_of_ne (not_lt.mp h) (fun hji =>
          hirr (e.symm i) (by rwa [show j = i from hji] at hij)), hij⟩
      invFun := fun s => match s with
        | Sum.inl ⟨p, hp⟩ => ⟨p, hp.2⟩
        | Sum.inr ⟨p, hp⟩ => ⟨p, hp.2⟩
      left_inv := fun ⟨⟨i, j⟩, hij⟩ => by
        by_cases h : i < j <;> simp [h]
      right_inv := fun s => by
        rcases s with ⟨⟨i, j⟩, hij, hadj⟩ | ⟨⟨i, j⟩, hij, hadj⟩
        · simp [hij]
        · have hnot : ¬ i < j := not_lt.mpr hij.le
          simp [hnot] }
  have hUL : UEdgeIdx ≃ LEdgeIdx :=
    { toFun := fun ⟨⟨i, j⟩, hij, hadj⟩ => ⟨⟨j, i⟩, hij, hsymm _ _ hadj⟩
      invFun := fun ⟨⟨i, j⟩, hji, hadj⟩ => ⟨⟨j, i⟩, hji, hsymm _ _ hadj⟩
      left_inv := fun ⟨⟨_, _⟩, _, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _, _⟩ => rfl }
  have hD_card : Nat.card DEdge = (Finset.univ.filter fun p : V × V => adj p.1 p.2).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine Finset.card_bij (fun p _ => (e.symm p.1, e.symm p.2)) (fun ⟨i, j⟩ h => by simpa using h)
      (fun ⟨i1, j1⟩ _ ⟨i2, j2⟩ _ h =>
        Prod.ext (e.symm.injective (congrArg Prod.fst h)) (e.symm.injective (congrArg Prod.snd h)))
      (fun ⟨u, v⟩ h => ⟨(e u, e v), by simpa using h, by simp⟩)
  have hU_card : Nat.card UEdgeIdx = numUEdges V adj := by
    have hc : Nat.card DEdge = 2 * Nat.card UEdgeIdx := by
      rw [Nat.card_congr hDEdge, Nat.card_sum, Nat.card_congr hUL, two_mul]
    rw [hD_card] at hc
    unfold numUEdges
    omega
  have hcfg : z2ConfigSub V adj ≃ (UEdgeIdx → ZMod 2) :=
    { toFun := fun A ⟨⟨i, j⟩, _⟩ => A.1 (e.symm i) (e.symm j)
      invFun := fun f =>
        ⟨fun u v =>
          if h1 : e u < e v then
            if h2 : adj u v then f ⟨⟨e u, e v⟩, h1, by simpa using h2⟩ else 0
          else if h3 : e v < e u then
            if h4 : adj v u then f ⟨⟨e v, e u⟩, h3, by simpa using h4⟩ else 0
          else 0, by
          refine ⟨fun u v => ?_, fun u v hn => ?_⟩
          · rcases lt_trichotomy (e u) (e v) with hlt | heq | hgt
            · have hnlt : ¬ e v < e u := not_lt.mpr hlt.le
              by_cases hadj : adj u v
              · have hvu := hsymm u v hadj
                simp [hlt, hnlt, hadj, hvu]
              · have hvu : ¬ adj v u := fun h => hadj (hsymm v u h)
                simp [hlt, hnlt, hadj, hvu]
            · have huv : u = v := e.injective heq
              subst huv
              simp
            · have hnlt : ¬ e u < e v := not_lt.mpr hgt.le
              by_cases hadj : adj v u
              · have huv := hsymm v u hadj
                simp [hgt, hnlt, hadj, huv]
              · have huv : ¬ adj u v := fun h => hadj (hsymm u v h)
                simp [hgt, hnlt, hadj, huv]
          · by_cases h1 : e u < e v
            · simp [h1, hn]
            · by_cases h3 : e v < e u
              · have hvu : ¬ adj v u := fun h => hn (hsymm v u h)
                simp [h1, h3, hvu]
              · simp [h1, h3]⟩
      left_inv := fun A => Subtype.ext (funext fun u => funext fun v => by
        rcases lt_trichotomy (e u) (e v) with hlt | heq | hgt
        · by_cases hadj : adj u v
          · simp [hlt, hadj]
          · simp [hlt, hadj, A.2.2 u v hadj]
        · have huv : u = v := e.injective heq
          subst huv
          simp [A.2.2 u u (hirr u)]
        · have hnlt : ¬ e u < e v := not_lt.mpr hgt.le
          by_cases hadj : adj v u
          · simp [hnlt, hgt, hadj, A.2.1 u v]
          · have huv : ¬ adj u v := fun h => hadj (hsymm u v h)
            simp [hnlt, hgt, hadj, A.2.2 u v huv])
      right_inv := fun f => funext fun ⟨⟨i, j⟩, hij, hadj⟩ => by
        simp [hij, hadj] }
  rw [Nat.card_congr hcfg, Nat.card_fun, Nat.card_zmod, hU_card]

private lemma z2_gauge_class_card {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (adj : V → V → Prop) [DecidableRel adj]
    (hsymm : ∀ u v, adj u v → adj v u) (hirr : ∀ u, ¬ adj u u)
    (hconn : ∀ u v : V, Nonempty (GWalk adj u v)) :
    Nat.card (z2ConfigSub V adj ⧸ (z2GaugeCoboundary V adj hsymm).range) =
      2 ^ (numUEdges V adj + 1 - Fintype.card V) := by
  let d0 := z2GaugeCoboundary V adj hsymm
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hker : d0.ker ≃ ZMod 2 :=
    { toFun := fun g => g.1 v₀
      invFun := fun c => ⟨fun _ => c, by
        ext u v
        by_cases h : adj u v
        · simp [d0, z2GaugeCoboundary, h, zmod2_add_self]
        · simp [d0, z2GaugeCoboundary, h]⟩
      left_inv := fun g => by
        ext u
        have hconst : ∀ {a b : V}, GWalk adj a b → g.1 a = g.1 b := by
          intro a b w
          induction w with
          | nil => rfl
          | @cons x y z hxy _ ih =>
              have hg0 : d0 g.1 = 0 := g.2
              have hxy0 := congrArg (fun (M : z2ConfigSub V adj) => M.1 x y) hg0
              change (if adj x y then g.1 x + g.1 y else 0) = 0 at hxy0
              simp only [hxy, ↓reduceIte] at hxy0
              have hxeq : g.1 x = g.1 y := (zmod2_add_eq_zero_iff (g.1 x) (g.1 y)).mp hxy0
              exact hxeq.trans ih
        exact hconst (Classical.choice (hconn v₀ u))
      right_inv := fun _ => rfl }
  have hker_card : Nat.card d0.ker = 2 := by
    rw [Nat.card_congr hker, Nat.card_zmod]
  have him_mul : Nat.card d0.range * 2 = 2 ^ Fintype.card V := by
    have h1 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup d0.ker
    rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivRange d0).toEquiv, hker_card,
      Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card] at h1
    exact h1.symm
  have hVpos : 0 < Fintype.card V := Fintype.card_pos
  have him_card : Nat.card d0.range = 2 ^ (Fintype.card V - 1) := by
    have h2 : 2 ^ Fintype.card V = 2 ^ (Fintype.card V - 1) * 2 := by
      conv_lhs => rw [← Nat.sub_add_cancel hVpos, pow_succ]
    rw [h2] at him_mul
    omega
  have hlag : 2 ^ numUEdges V adj =
      Nat.card (z2ConfigSub V adj ⧸ d0.range) * 2 ^ (Fintype.card V - 1) := by
    have h := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup d0.range
    rwa [numUEdges_card_equiv adj hsymm hirr, him_card] at h
  have hqpos : 0 < Nat.card (z2ConfigSub V adj ⧸ d0.range) := Nat.card_pos
  have hle_pow : 2 ^ (Fintype.card V - 1) ≤ 2 ^ numUEdges V adj := by
    rw [hlag]
    exact Nat.le_mul_of_pos_left _ hqpos
  have hle : Fintype.card V - 1 ≤ numUEdges V adj :=
    (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hle_pow
  have hexp : numUEdges V adj = (numUEdges V adj + 1 - Fintype.card V) + (Fintype.card V - 1) := by
    omega
  rw [hexp, pow_add] at hlag
  exact (Nat.mul_right_cancel (pow_pos (by norm_num : 0 < 2) _) hlag).symm

/-- `E_8` Bourbaki Dynkin tree adjacency `E8lit i j = -1`. -/
def e8TreeAdj (i j : Fin 8) : Prop := E8lit i j = -1

instance : DecidableRel e8TreeAdj := fun i j => inferInstanceAs (Decidable (E8lit i j = -1))

private lemma e8TreeAdj_symm : ∀ i j : Fin 8, e8TreeAdj i j → e8TreeAdj j i := by
  decide

private lemma e8TreeAdj_irr : ∀ i : Fin 8, ¬ e8TreeAdj i i := by
  decide

private lemma e8TreeAdj_eq_roof (i j : Fin 8) :
    e8TreeAdj i j ↔ Roof.pair (Roof.node i) (Roof.node j) = -1 := by
  fin_cases i <;> fin_cases j <;> decide

private lemma e8TreeAdj_conn (i j : Fin 8) : Nonempty (GWalk e8TreeAdj i j) := by
  have h02 : e8TreeAdj 0 2 := by decide
  have h13 : e8TreeAdj 1 3 := by decide
  have h23 : e8TreeAdj 2 3 := by decide
  have h43 : e8TreeAdj 4 3 := by decide
  have h54 : e8TreeAdj 5 4 := by decide
  have h65 : e8TreeAdj 6 5 := by decide
  have h76 : e8TreeAdj 7 6 := by decide
  have hto3 : ∀ k : Fin 8, Nonempty (GWalk e8TreeAdj k 3) := by
    intro k
    fin_cases k
    · exact ⟨GWalk.cons h02 (GWalk.cons h23 (GWalk.nil 3))⟩
    · exact ⟨GWalk.cons h13 (GWalk.nil 3)⟩
    · exact ⟨GWalk.cons h23 (GWalk.nil 3)⟩
    · exact ⟨GWalk.nil 3⟩
    · exact ⟨GWalk.cons h43 (GWalk.nil 3)⟩
    · exact ⟨GWalk.cons h54 (GWalk.cons h43 (GWalk.nil 3))⟩
    · exact ⟨GWalk.cons h65 (GWalk.cons h54 (GWalk.cons h43 (GWalk.nil 3)))⟩
    · exact ⟨GWalk.cons h76 (GWalk.cons h65 (GWalk.cons h54 (GWalk.cons h43 (GWalk.nil 3))))⟩
  exact ⟨walkAppend (Classical.choice (hto3 i)) (walkRev e8TreeAdj_symm (Classical.choice (hto3 j)))⟩

private lemma e8Tree_pure_gauge (A : z2ConfigSub (Fin 8) e8TreeAdj) :
    (∃ g : Fin 8 → ZMod 2, A = z2GaugeCoboundary (Fin 8) e8TreeAdj e8TreeAdj_symm g) ∧
    (∀ (x : Fin 8) (c : GWalk e8TreeAdj x x), walkHolonomy A.1 c = 0 ∧ walkSign A.1 c = 1) := by
  let g : Fin 8 → ZMod 2 := fun i =>
    match i with
    | 0 => A.1 3 2 + A.1 2 0
    | 1 => A.1 3 1
    | 2 => A.1 3 2
    | 3 => 0
    | 4 => A.1 3 4
    | 5 => A.1 3 4 + A.1 4 5
    | 6 => A.1 3 4 + A.1 4 5 + A.1 5 6
    | 7 => A.1 3 4 + A.1 4 5 + A.1 5 6 + A.1 6 7
  have hA : A = z2GaugeCoboundary (Fin 8) e8TreeAdj e8TreeAdj_symm g := by
    ext i j
    change A.1 i j = if e8TreeAdj i j then g i + g j else 0
    have hsym := A.2.1
    have hzero := A.2.2
    by_cases hadj : e8TreeAdj i j
    · simp only [hadj, ↓reduceIte]
      have h1 : A.1 0 2 = A.1 2 0 := hsym 2 0
      have h2 : A.1 1 3 = A.1 3 1 := hsym 3 1
      have h3 : A.1 2 3 = A.1 3 2 := hsym 3 2
      have h4 : A.1 4 3 = A.1 3 4 := hsym 3 4
      have h5 : A.1 5 4 = A.1 4 5 := hsym 4 5
      have h6 : A.1 6 5 = A.1 5 6 := hsym 5 6
      have h7 : A.1 7 6 = A.1 6 7 := hsym 6 7
      have h2l : ∀ x : ZMod 2, (2 : ZMod 2) * x = 0 := by decide
      have h2r : ∀ x : ZMod 2, x * (2 : ZMod 2) = 0 := by decide
      have hedges : (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨
          (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) ∨
          (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) ∨
          (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3) ∨
          (i = 4 ∧ j = 5) ∨ (i = 5 ∧ j = 4) ∨
          (i = 5 ∧ j = 6) ∨ (i = 6 ∧ j = 5) ∨
          (i = 6 ∧ j = 7) ∨ (i = 7 ∧ j = 6) := by
        revert hadj; fin_cases i <;> fin_cases j <;> decide
      rcases hedges with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        (dsimp only [g]
         try rw [h1]
         try rw [h2]
         try rw [h3]
         try rw [h4]
         try rw [h5]
         try rw [h6]
         try rw [h7]
         try ring_nf
         try simp only [h2l, h2r, zero_add, add_zero])
    · simp only [hadj, ↓reduceIte, hzero i j hadj]
  refine ⟨⟨g, hA⟩, fun x c => ?_⟩
  have h0 : walkHolonomy A.1 c = 0 := by
    rw [hA, walkHolonomy_coboundary, zmod2_add_self]
  exact ⟨h0, by simp [walkSign, h0, z2Sign]⟩

private lemma fcc_step_add (x : FCC12) (e : Fin 12) : fccAdj x (x + fccShiftVec e) :=
  ⟨e, rfl⟩

private lemma fcc_walk_shift_nat (e : Fin 12) (x : FCC12) (n : ℕ) :
    Nonempty (GWalk fccAdj x (x + n • fccShiftVec e)) := by
  induction n with
  | zero => simp; exact ⟨GWalk.nil x⟩
  | succ n ih =>
      obtain ⟨w⟩ := ih
      have hstep : fccAdj (x + n • fccShiftVec e) (x + (n + 1) • fccShiftVec e) := by
        refine ⟨e, ?_⟩
        rw [add_nsmul, one_nsmul, add_assoc]
      exact ⟨walkAppend w (GWalk.cons hstep (GWalk.nil _))⟩

private lemma fcc_walk_two_x (x : FCC12) (n : ℕ) :
    Nonempty (GWalk fccAdj x (x + n • (fccShiftVec 0 + fccShiftVec 1))) := by
  induction n with
  | zero => simp; exact ⟨GWalk.nil x⟩
  | succ n ih =>
      obtain ⟨w⟩ := ih
      have h1 : fccAdj (x + n • (fccShiftVec 0 + fccShiftVec 1))
          (x + n • (fccShiftVec 0 + fccShiftVec 1) + fccShiftVec 0) := ⟨0, rfl⟩
      have h2 : fccAdj (x + n • (fccShiftVec 0 + fccShiftVec 1) + fccShiftVec 0)
          (x + (n + 1) • (fccShiftVec 0 + fccShiftVec 1)) := by
        refine ⟨1, ?_⟩
        rw [add_nsmul, one_nsmul]; abel
      exact ⟨walkAppend w (GWalk.cons h1 (GWalk.cons h2 (GWalk.nil _)))⟩

instance : DecidableRel fccAdj := fun x y =>
  inferInstanceAs (Decidable (∃ e : Fin 12, y = x + fccShiftVec e))

instance : DecidableRel bccAdj := fun x y =>
  inferInstanceAs (Decidable (∃ e : Fin 26, y = x + bccShiftVec e))

private lemma fccAdj_symm : ∀ u v : FCC12, fccAdj u v → fccAdj v u :=
  CleanCrystal_S1_And_Walk_Strict_LightCone_LiebRobinson.{0, 0, 0, 0, 0, 0, 0, 0, 0}.2.2.2.2.1.1

private lemma bccAdj_symm : ∀ u v : BCC12, bccAdj u v → bccAdj v u :=
  CleanCrystal_S1_And_Walk_Strict_LightCone_LiebRobinson.{0, 0, 0, 0, 0, 0, 0, 0, 0}.2.2.2.2.2.1

private lemma fccAdj_irr (x : FCC12) : ¬ fccAdj x x := by
  rintro ⟨e, he⟩
  have h0 : fccShifts12 e = 0 := by
    have h2 : fccShiftVec e = 0 := by
      have := congrArg (fun z => z - x) he
      simpa using this.symm
    exact congrArg Subtype.val h2
  have hne : ∀ e : Fin 12, fccShifts12 e ≠ 0 := by decide
  exact hne e h0

private lemma bccAdj_irr (x : BCC12) : ¬ bccAdj x x := by
  rintro ⟨e, he⟩
  have h0 : bccShifts26 e = 0 := by
    have h2 : bccShiftVec e = 0 := by
      have := congrArg (fun z => z - x) he
      simpa using this.symm
    exact congrArg Subtype.val h2
  have hne : ∀ e : Fin 26, bccShifts26 e ≠ 0 := by decide
  exact hne e h0

private lemma fcc_connected : ∀ u v : FCC12, Nonempty (GWalk fccAdj u v) := by
  have hzero : ∀ v : FCC12, Nonempty (GWalk fccAdj 0 v) := by
    intro v
    let c := (v.1 2).val
    let p1 : FCC12 := v + c • fccShiftVec 8
    have hp1_2 : p1.1 2 = 0 := by
      have hs8 : fccShifts12 8 2 = -1 := by decide
      have hval : p1.1 2 = v.1 2 + (c : ZMod 12) * fccShifts12 8 2 := by
        simp [p1, fccShiftVec, nsmul_eq_mul]
      rw [hval, hs8]
      dsimp only [c]
      rw [ZMod.natCast_zmod_val]
      ring
    let d1 := (p1.1 1).val
    let p2 : FCC12 := p1 + d1 • fccShiftVec 6
    have hp2_2 : p2.1 2 = 0 := by
      have hs6 : fccShifts12 6 2 = 0 := by decide
      have hval : p2.1 2 = p1.1 2 + (d1 : ZMod 12) * fccShifts12 6 2 := by
        simp [p2, fccShiftVec, nsmul_eq_mul]
      rw [hval, hp1_2, hs6, mul_zero, add_zero]
    have hp2_1 : p2.1 1 = 0 := by
      have hs6 : fccShifts12 6 1 = -1 := by decide
      have hval : p2.1 1 = p1.1 1 + (d1 : ZMod 12) * fccShifts12 6 1 := by
        simp [p2, fccShiftVec, nsmul_eq_mul]
      rw [hval, hs6]
      dsimp only [d1]
      rw [ZMod.natCast_zmod_val]
      ring
    have hp2_even : halfMod12 (p2.1 0) = 0 := by
      have hm : halfMod12 (p2.1 0 + p2.1 1 + p2.1 2) = 0 := p2.2
      rw [hp2_1, hp2_2, add_zero, add_zero] at hm
      exact hm
    have h0eq : ∀ a : ZMod 12, halfMod12 a = 0 → ((a.val / 2 : ℕ) : ZMod 12) * 2 = a := by
      decide
    let k := (p2.1 0).val / 2
    have hk : k • (fccShiftVec 0 + fccShiftVec 1) = p2 := by
      ext i
      have h0v : fccShifts12 0 0 = 1 ∧ fccShifts12 0 1 = 1 ∧ fccShifts12 0 2 = 0 := by decide
      have h1v : fccShifts12 1 0 = 1 ∧ fccShifts12 1 1 = -1 ∧ fccShifts12 1 2 = 0 := by decide
      have hval : ∀ j : Fin 3, (k • (fccShiftVec 0 + fccShiftVec 1)).1 j =
          (k : ZMod 12) * (fccShifts12 0 j + fccShifts12 1 j) := fun j => by
        simp [fccShiftVec, nsmul_eq_mul, mul_add]
      fin_cases i
      · rw [show (⟨0, by decide⟩ : Fin 3) = 0 from rfl, hval 0, h0v.1, h1v.1,
          show (1 : ZMod 12) + 1 = 2 by rfl]
        exact h0eq (p2.1 0) hp2_even
      · rw [show (⟨1, by decide⟩ : Fin 3) = 1 from rfl, hval 1, h0v.2.1, h1v.2.1,
          hp2_1, add_neg_cancel, mul_zero]
      · rw [show (⟨2, by decide⟩ : Fin 3) = 2 from rfl, hval 2, h0v.2.2, h1v.2.2,
          hp2_2, add_zero, mul_zero]
    have hw_to_p2 : Nonempty (GWalk fccAdj 0 p2) := by
      have hw := fcc_walk_two_x (0 : FCC12) k
      rwa [zero_add, hk] at hw
    have hw_p2_p1 : Nonempty (GWalk fccAdj p2 p1) := by
      obtain ⟨w⟩ := fcc_walk_shift_nat 6 p1 d1
      exact ⟨walkRev fccAdj_symm w⟩
    have hw_p1_v : Nonempty (GWalk fccAdj p1 v) := by
      obtain ⟨w⟩ := fcc_walk_shift_nat 8 v c
      exact ⟨walkRev fccAdj_symm w⟩
    exact ⟨walkAppend (Classical.choice hw_to_p2)
      (walkAppend (Classical.choice hw_p2_p1) (Classical.choice hw_p1_v))⟩
  intro u v
  exact ⟨walkAppend (walkRev fccAdj_symm (Classical.choice (hzero u))) (Classical.choice (hzero v))⟩

private lemma bcc_step_walk (e : Fin 26) (x : BCC12) (n : ℕ) :
    Nonempty (GWalk bccAdj x (x + n • bccShiftVec e)) := by
  induction n with
  | zero => simp; exact ⟨GWalk.nil x⟩
  | succ n ih =>
      obtain ⟨w⟩ := ih
      have hstep : bccAdj (x + n • bccShiftVec e) (x + (n + 1) • bccShiftVec e) := by
        refine ⟨e, ?_⟩
        rw [add_nsmul, one_nsmul, add_assoc]
      exact ⟨walkAppend w (GWalk.cons hstep (GWalk.nil _))⟩

private lemma bcc_connected : ∀ u v : BCC12, Nonempty (GWalk bccAdj u v) := by
  have hzero : ∀ v : BCC12, Nonempty (GWalk bccAdj 0 v) := by
    intro v
    let p : BCC12 := if (v.1 0).val % 2 = 0 then v else v + bccShiftVec 5
    have hp_even0 : halfMod12 (p.1 0) = 0 := by
      have hs5 : bccShifts26 5 0 = -1 := by decide
      have h12 : ∀ a : ZMod 12, halfMod12 (if a.val % 2 = 0 then a else a + (-1)) = 0 := by decide
      dsimp only [p]
      split_ifs with h
      · simpa [h] using h12 (v.1 0)
      · simpa [h, bccShiftVec, hs5] using h12 (v.1 0)
    have hp_even1 : halfMod12 (p.1 1) = 0 := by
      have hdiff : halfMod12 (p.1 0 - p.1 1) = 0 := congrArg Prod.fst p.2
      have h12 : ∀ a b : ZMod 12, halfMod12 a = 0 → halfMod12 (a - b) = 0 → halfMod12 b = 0 := by
        decide
      exact h12 _ _ hp_even0 hdiff
    have hp_even2 : halfMod12 (p.1 2) = 0 := by
      have hdiff : halfMod12 (p.1 1 - p.1 2) = 0 := congrArg Prod.snd p.2
      have h12 : ∀ a b : ZMod 12, halfMod12 a = 0 → halfMod12 (a - b) = 0 → halfMod12 b = 0 := by
        decide
      exact h12 _ _ hp_even1 hdiff
    have h0eq : ∀ a : ZMod 12, halfMod12 a = 0 → ((a.val / 2 : ℕ) : ZMod 12) * 2 = a := by
      decide
    let k0 := (p.1 0).val / 2
    let k1 := (p.1 1).val / 2
    let k2 := (p.1 2).val / 2
    have hs23 : bccShifts26 23 = ![2, 0, 0] := by decide
    have hs15 : bccShifts26 15 = ![0, 2, 0] := by decide
    have hs13 : bccShifts26 13 = ![0, 0, 2] := by decide
    let q1 : BCC12 := (0 : BCC12) + k0 • bccShiftVec 23
    let q2 : BCC12 := q1 + k1 • bccShiftVec 15
    let q3 : BCC12 := q2 + k2 • bccShiftVec 13
    have hq3 : q3 = p := by
      ext i
      fin_cases i
      · simp [q3, q2, q1, bccShiftVec, hs23, hs15, hs13, nsmul_eq_mul]
        exact h0eq _ hp_even0
      · simp [q3, q2, q1, bccShiftVec, hs23, hs15, hs13, nsmul_eq_mul]
        exact h0eq _ hp_even1
      · simp [q3, q2, q1, bccShiftVec, hs23, hs15, hs13, nsmul_eq_mul]
        exact h0eq _ hp_even2
    have hw_to_p : Nonempty (GWalk bccAdj 0 p) := by
      obtain ⟨w1⟩ := bcc_step_walk 23 0 k0
      obtain ⟨w2⟩ := bcc_step_walk 15 q1 k1
      obtain ⟨w3⟩ := bcc_step_walk 13 q2 k2
      have w : GWalk bccAdj 0 q3 := walkAppend w1 (walkAppend w2 w3)
      rw [hq3] at w
      exact ⟨w⟩
    have hw_p_v : Nonempty (GWalk bccAdj p v) := by
      dsimp only [p]
      split_ifs
      · exact ⟨GWalk.nil v⟩
      · have h5 : bccAdj v (v + bccShiftVec 5) := ⟨5, rfl⟩
        exact ⟨GWalk.cons (bccAdj_symm _ _ h5) (GWalk.nil v)⟩
    exact ⟨walkAppend (Classical.choice hw_to_p) (Classical.choice hw_p_v)⟩
  intro u v
  exact ⟨walkAppend (walkRev bccAdj_symm (Classical.choice (hzero u))) (Classical.choice (hzero v))⟩

private lemma fcc_card : Fintype.card FCC12 = 864 := by
  have hhalf : ∀ x : ZMod 12, halfMod12 (x + if x.val % 2 = 0 then 0 else 1) = 0 := by decide
  have hleftT : ∀ k : ZMod 6,
      (((2 * (k.val : ZMod 12) + 0).val / 2 : ℕ) : ZMod 6) = k := by decide
  have hleftF : ∀ k : ZMod 6,
      (((2 * (k.val : ZMod 12) + 1).val / 2 : ℕ) : ZMod 6) = k := by decide
  have hright : ∀ x y : ZMod 12, halfMod12 (x + y) = 0 →
      2 * ((((y.val / 2 : ℕ) : ZMod 6).val : ZMod 12)) + (if x.val % 2 = 0 then 0 else 1) = y := by
    decide
  let eqv : (ZMod 12 × ZMod 12 × ZMod 6) ≃ FCC12 :=
    { toFun := fun (a, b, k) =>
        ⟨![a, b, 2 * (k.val : ZMod 12) + if (a + b).val % 2 = 0 then 0 else 1], by
          change halfMod12 (a + b + (2 * (k.val : ZMod 12) + _)) = 0
          have heq : a + b + (2 * (k.val : ZMod 12) + if (a + b).val % 2 = 0 then 0 else 1) =
              ((a + b) + if (a + b).val % 2 = 0 then 0 else 1) + 2 * (k.val : ZMod 12) := by ring
          have h2 : halfMod12 (2 * (k.val : ZMod 12)) = 0 := by
            simp only [halfMod12, map_mul, show ZMod.castHom (by decide : 2 ∣ 12) (ZMod 2) 2 = 0 by decide, zero_mul]
          rw [heq]
          have hadd : ∀ u v : ZMod 12, halfMod12 (u + v) = halfMod12 u + halfMod12 v := fun u v => by
            simp only [halfMod12, map_add]
          rw [hadd, hhalf, h2, add_zero]⟩
      invFun := fun ⟨v, _⟩ => (v 0, v 1, (((v 2).val / 2 : ℕ) : ZMod 6))
      left_inv := fun (a, b, k) => by
        dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]
        by_cases h : (a + b).val % 2 = 0
        · simp only [h, ↓reduceIte]
          exact Prod.ext rfl (Prod.ext rfl (hleftT k))
        · simp only [h, ↓reduceIte]
          exact Prod.ext rfl (Prod.ext rfl (hleftF k))
      right_inv := fun ⟨v, hv⟩ => by
        ext i
        fin_cases i
        · rfl
        · rfl
        · exact hright (v 0 + v 1) (v 2) hv }
  rw [← Fintype.card_congr eqv]
  simp

private lemma fcc_counts :
    Fintype.card FCC12 = 864 ∧ numUEdges FCC12 fccAdj = 5184 := by
  have hcard : Fintype.card FCC12 = 864 := fcc_card
  have hinj : Function.Injective fccShiftVec := by
    intro a b h
    have hv : fccShifts12 a = fccShifts12 b := congrArg Subtype.val h
    have hinj12 : ∀ i j : Fin 12, fccShifts12 i = fccShifts12 j → i = j := by decide
    exact hinj12 a b hv
  have hedge := numUEdges_eq_of_deg fccAdj 12 (fun e x => x + fccShiftVec e)
    (fun x e => ⟨e, rfl⟩)
    (fun x e1 e2 h => hinj (add_left_cancel h))
    (fun x y ⟨e, he⟩ => ⟨e, he.symm⟩)
  rw [hcard] at hedge
  exact ⟨hcard, hedge⟩

private lemma bcc_counts :
    Fintype.card BCC12 = 432 ∧ numUEdges BCC12 bccAdj = 5616 := by
  have hleft : ∀ k : ZMod 6, (((2 * (k.val : ZMod 12)).val / 2 : ℕ) : ZMod 6) = k := by decide
  have hright : ∀ d : ZMod 12, halfMod12 d = 0 →
      2 * ((((d.val / 2 : ℕ) : ZMod 6).val : ZMod 12)) = d := by decide
  let eqv : (ZMod 12 × ZMod 6 × ZMod 6) ≃ BCC12 :=
    { toFun := fun (a, k1, k2) =>
        ⟨![a, a + 2 * (k1.val : ZMod 12), a + 2 * (k1.val : ZMod 12) + 2 * (k2.val : ZMod 12)], by
          change (halfMod12 (a - (a + 2 * (k1.val : ZMod 12))),
            halfMod12 ((a + 2 * (k1.val : ZMod 12)) -
              (a + 2 * (k1.val : ZMod 12) + 2 * (k2.val : ZMod 12)))) = (0, 0)
          have hneg2 : ∀ n : ℕ, halfMod12 (-(2 * (n : ZMod 12))) = 0 := fun n => by
            simp only [halfMod12, map_neg, map_mul,
              show ZMod.castHom (by decide : 2 ∣ 12) (ZMod 2) 2 = 0 by decide, zero_mul, neg_zero]
          refine Prod.ext ?_ ?_
          · rw [show a - (a + 2 * (k1.val : ZMod 12)) = -(2 * (k1.val : ZMod 12)) by ring]
            exact hneg2 k1.val
          · rw [show (a + 2 * (k1.val : ZMod 12)) -
                  (a + 2 * (k1.val : ZMod 12) + 2 * (k2.val : ZMod 12)) =
                -(2 * (k2.val : ZMod 12)) by ring]
            exact hneg2 k2.val⟩
      invFun := fun ⟨v, _⟩ =>
        (v 0, (((v 1 - v 0).val / 2 : ℕ) : ZMod 6), (((v 2 - v 1).val / 2 : ℕ) : ZMod 6))
      left_inv := fun (a, k1, k2) => by
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
        have h1 : a + 2 * (k1.val : ZMod 12) - a = 2 * (k1.val : ZMod 12) := by ring
        have h2 : a + 2 * (k1.val : ZMod 12) + 2 * (k2.val : ZMod 12) -
            (a + 2 * (k1.val : ZMod 12)) = 2 * (k2.val : ZMod 12) := by ring
        rw [h1, h2]
        exact Prod.ext rfl (Prod.ext (hleft k1) (hleft k2))
      right_inv := fun ⟨v, hv⟩ => by
        have hv1 : halfMod12 (v 0 - v 1) = 0 := congrArg Prod.fst hv
        have hv2 : halfMod12 (v 1 - v 2) = 0 := congrArg Prod.snd hv
        have hneg : ∀ x : ZMod 12, halfMod12 (-x) = -halfMod12 x := fun x => by
          simp only [halfMod12, map_neg]
        have hv1' : halfMod12 (v 1 - v 0) = 0 := by
          rw [← neg_sub (v 0) (v 1), hneg, hv1, neg_zero]
        have hv2' : halfMod12 (v 2 - v 1) = 0 := by
          rw [← neg_sub (v 1) (v 2), hneg, hv2, neg_zero]
        ext i
        fin_cases i
        · rfl
        · change v 0 + 2 * ((((v 1 - v 0).val / 2 : ℕ) : ZMod 6).val : ZMod 12) = v 1
          rw [hright _ hv1']; ring
        · change v 0 + 2 * ((((v 1 - v 0).val / 2 : ℕ) : ZMod 6).val : ZMod 12) +
              2 * ((((v 2 - v 1).val / 2 : ℕ) : ZMod 6).val : ZMod 12) = v 2
          rw [hright _ hv1', hright _ hv2']; ring }
  have hcard : Fintype.card BCC12 = 432 := by
    rw [← Fintype.card_congr eqv]
    simp
  rcases S1_Householder_To_TwoStep_Wave_Equivalence.{0, 0}.2.2 with ⟨_, _, _, _, hinj, _⟩
  have hedge := numUEdges_eq_of_deg bccAdj 26 (fun e x => x + bccShiftVec e)
    (fun x e => ⟨e, rfl⟩)
    (fun x e1 e2 h => hinj (add_left_cancel h))
    (fun x y ⟨e, he⟩ => ⟨e, he.symm⟩)
  rw [hcard] at hedge
  exact ⟨hcard, hedge⟩

private lemma fcc_nontrivial_flux :
    ∃ (A : z2ConfigSub FCC12 fccAdj) (c : GWalk fccAdj 0 0),
      walkHolonomy A.1 c = 1 ∧ walkSign A.1 c = -1 ∧
      A ∉ (z2GaugeCoboundary FCC12 fccAdj fccAdj_symm).range := by
  let x1 : FCC12 := fccShiftVec 0
  let x2 : FCC12 := x1 + fccShiftVec 8
  have hsum : x2 + fccShiftVec 11 = 0 := by
    ext i
    fin_cases i <;> decide
  have hx01 : (0 : FCC12) ≠ x1 := by
    intro h
    have hv : (0 : Grid12) = fccShifts12 0 := congrArg Subtype.val h
    exact absurd hv (by decide)
  have hx12 : x1 ≠ x2 := by
    intro h
    have hv : fccShifts12 0 = fccShifts12 0 + fccShifts12 8 := congrArg Subtype.val h
    exact absurd hv (by decide)
  have hx20 : x2 ≠ 0 := by
    intro h
    have hv : fccShifts12 0 + fccShifts12 8 = 0 := congrArg Subtype.val h
    exact absurd hv (by decide)
  let A : z2ConfigSub FCC12 fccAdj :=
    ⟨fun u v => if (u = 0 ∧ v = x1) ∨ (u = x1 ∧ v = 0) then 1 else 0, by
      refine ⟨fun u v => ?_, fun u v hn => ?_⟩
      · by_cases h : (u = 0 ∧ v = x1) ∨ (u = x1 ∧ v = 0)
        · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
        · have h2 : ¬ ((v = 0 ∧ u = x1) ∨ (v = x1 ∧ u = 0)) := by tauto
          simp [h, h2]
      · by_cases h : (u = 0 ∧ v = x1) ∨ (u = x1 ∧ v = 0)
        · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact absurd ⟨0, by simp [x1]⟩ hn
          · exact absurd (fccAdj_symm 0 x1 ⟨0, by simp [x1]⟩) hn
        · simp [h]⟩
  have he1 : fccAdj 0 x1 := ⟨0, by simp [x1]⟩
  have he2 : fccAdj x1 x2 := ⟨8, rfl⟩
  have he3 : fccAdj x2 0 := ⟨11, hsum.symm⟩
  let c : GWalk fccAdj 0 0 := GWalk.cons he1 (GWalk.cons he2 (GWalk.cons he3 (GWalk.nil 0)))
  have hhol : walkHolonomy A.1 c = 1 := by
    simp [c, walkHolonomy, A, hx01.symm, hx12.symm, hx20]
  have hsgn : walkSign A.1 c = -1 := by
    simp [walkSign, hhol, z2Sign]
  refine ⟨A, c, hhol, hsgn, ?_⟩
  rw [z2_pure_gauge_iff fccAdj _ fcc_connected A]
  intro hall
  have h0 := hall 0 c
  rw [hhol] at h0
  exact absurd h0 (by decide)

private lemma bcc_nontrivial_flux :
    ∃ (A : z2ConfigSub BCC12 bccAdj) (c : GWalk bccAdj 0 0),
      walkHolonomy A.1 c = 1 ∧ walkSign A.1 c = -1 ∧
      A ∉ (z2GaugeCoboundary BCC12 bccAdj bccAdj_symm).range := by
  let y1 : BCC12 := bccShiftVec 23
  let y2 : BCC12 := y1 + bccShiftVec 5
  have hsum : y2 + bccShiftVec 8 = 0 := by
    ext i
    fin_cases i <;> decide
  have hy01 : (0 : BCC12) ≠ y1 := by
    intro h
    have hv : (0 : Grid12) = bccShifts26 23 := congrArg Subtype.val h
    exact absurd hv (by decide)
  have hy12 : y1 ≠ y2 := by
    intro h
    have hv : bccShifts26 23 = bccShifts26 23 + bccShifts26 5 := congrArg Subtype.val h
    exact absurd hv (by decide)
  have hy20 : y2 ≠ 0 := by
    intro h
    have hv : bccShifts26 23 + bccShifts26 5 = 0 := congrArg Subtype.val h
    exact absurd hv (by decide)
  let A : z2ConfigSub BCC12 bccAdj :=
    ⟨fun u v => if (u = 0 ∧ v = y1) ∨ (u = y1 ∧ v = 0) then 1 else 0, by
      refine ⟨fun u v => ?_, fun u v hn => ?_⟩
      · by_cases h : (u = 0 ∧ v = y1) ∨ (u = y1 ∧ v = 0)
        · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
        · have h2 : ¬ ((v = 0 ∧ u = y1) ∨ (v = y1 ∧ u = 0)) := by tauto
          simp [h, h2]
      · by_cases h : (u = 0 ∧ v = y1) ∨ (u = y1 ∧ v = 0)
        · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact absurd ⟨23, by simp [y1]⟩ hn
          · exact absurd (bccAdj_symm 0 y1 ⟨23, by simp [y1]⟩) hn
        · simp [h]⟩
  have he1 : bccAdj 0 y1 := ⟨23, by simp [y1]⟩
  have he2 : bccAdj y1 y2 := ⟨5, rfl⟩
  have he3 : bccAdj y2 0 := ⟨8, hsum.symm⟩
  let c : GWalk bccAdj 0 0 := GWalk.cons he1 (GWalk.cons he2 (GWalk.cons he3 (GWalk.nil 0)))
  have hhol : walkHolonomy A.1 c = 1 := by
    simp [c, walkHolonomy, A, hy01.symm, hy12.symm, hy20]
  have hsgn : walkSign A.1 c = -1 := by
    simp [walkSign, hhol, z2Sign]
  refine ⟨A, c, hhol, hsgn, ?_⟩
  rw [z2_pure_gauge_iff bccAdj _ bcc_connected A]
  intro hall
  have h0 := hall 0 c
  rw [hhol] at h0
  exact absurd h0 (by decide)

/-- **Headline Theorem 5 (`CleanCrystal_Z2Gauge_LoopSigns_On_E8Tree_FCC12_And_BCC12`, closes Wave 5 `CRY-068`, `shape, not a result`):**
yield a run rather than a spatial net, so `Z_2` cohomology waits for a forced net).
1. **Textbook complete invariant on any connected finite symmetric irreflexive graph `(V, adj)`:**
   Two `Z_2` link configurations `A, B` are gauge-equivalent (`A - B ∈ range d0`) IF AND ONLY IF
   they agree on ALL closed-walk holonomies (`walkHolonomy` / `walkSign ∈ {+1, -1}`), pure gauge iff
   all closed-walk holonomies equal `+1`, and the gauge-class quotient has exact cardinality
   `2 ^ (numUEdges V adj + 1 - Fintype.card V)`.
2. **`E_8` Bourbaki tree (`e8TreeAdj ↔ Roof.pair (Roof.node i) (Roof.node j) = -1`):**
   Connected with `8` vertices, `7` undirected edges, gauge quotient cardinality `2 ^ 0 = 1`, and
   every `Z_2` link assignment is pure gauge (`+1` on every closed walk).
3. **`FCC12` (`864` vertices, `5184` undirected edges) and `BCC12` (`432` vertices, `5616` undirected edges):**
   Both are connected (`∀ u v, Nonempty (GWalk adj u v)`), have exact gauge quotient cardinalities
   `2 ^ 4321` (`FCC12`) and `2 ^ 5185` (`BCC12`), and exhibit explicit closed triangles (`(0, 8, 11)` on
   `FCC12` and `(23, 5, 8)` on `BCC12`) carrying nontrivial holonomy `-1` (`1 : ZMod 2`), non-pure-gauge. -/
theorem CleanCrystal_Z2Gauge_LoopSigns_On_E8Tree_FCC12_And_BCC12 :
    ((∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
        (adj : V → V → Prop) [DecidableRel adj]
        (hsymm : ∀ u v, adj u v → adj v u) (hirr : ∀ u, ¬ adj u u)
        (hconn : ∀ u v : V, Nonempty (GWalk adj u v)),
        (∀ A B : z2ConfigSub V adj,
          ((∃ g : V → ZMod 2, A - B = z2GaugeCoboundary V adj hsymm g) ↔
            ∀ (x : V) (c : GWalk adj x x),
              walkHolonomy A.1 c = walkHolonomy B.1 c ∧ walkSign A.1 c = walkSign B.1 c)) ∧
        Nat.card (z2ConfigSub V adj ⧸ (z2GaugeCoboundary V adj hsymm).range) =
          2 ^ (numUEdges V adj + 1 - Fintype.card V))) ∧
    ((∀ i j : Fin 8, e8TreeAdj i j ↔ Roof.pair (Roof.node i) (Roof.node j) = -1) ∧
      (Fintype.card (Fin 8) = 8 ∧ numUEdges (Fin 8) e8TreeAdj = 7) ∧
      Nat.card (z2ConfigSub (Fin 8) e8TreeAdj ⧸
        (z2GaugeCoboundary (Fin 8) e8TreeAdj e8TreeAdj_symm).range) = 1 ∧
      (∀ A : z2ConfigSub (Fin 8) e8TreeAdj,
        (∃ g : Fin 8 → ZMod 2, A = z2GaugeCoboundary (Fin 8) e8TreeAdj e8TreeAdj_symm g) ∧
        (∀ (x : Fin 8) (c : GWalk e8TreeAdj x x), walkSign A.1 c = 1))) ∧
    ((∀ u v : FCC12, Nonempty (GWalk fccAdj u v)) ∧
      (Fintype.card FCC12 = 864 ∧ numUEdges FCC12 fccAdj = 5184) ∧
      Nat.card (z2ConfigSub FCC12 fccAdj ⧸
        (z2GaugeCoboundary FCC12 fccAdj fccAdj_symm).range) = 2 ^ 4321 ∧
      (∃ (A : z2ConfigSub FCC12 fccAdj) (c : GWalk fccAdj 0 0),
        walkSign A.1 c = -1 ∧
        A ∉ (z2GaugeCoboundary FCC12 fccAdj fccAdj_symm).range)) ∧
    ((∀ u v : BCC12, Nonempty (GWalk bccAdj u v)) ∧
      (Fintype.card BCC12 = 432 ∧ numUEdges BCC12 bccAdj = 5616) ∧
      Nat.card (z2ConfigSub BCC12 bccAdj ⧸
        (z2GaugeCoboundary BCC12 bccAdj bccAdj_symm).range) = 2 ^ 5185 ∧
      (∃ (A : z2ConfigSub BCC12 bccAdj) (c : GWalk bccAdj 0 0),
        walkSign A.1 c = -1 ∧
        A ∉ (z2GaugeCoboundary BCC12 bccAdj bccAdj_symm).range)) := by
  have he8_edges : numUEdges (Fin 8) e8TreeAdj = 7 := by
    unfold numUEdges
    rw [Finset.card_filter, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_eight]
    decide
  refine ⟨?_, ⟨e8TreeAdj_eq_roof, ⟨rfl, he8_edges⟩, ?_, fun A => ?_⟩,
    ⟨fcc_connected, fcc_counts, ?_, ?_⟩,
    ⟨bcc_connected, bcc_counts, ?_, ?_⟩⟩
  · intro V _ _ _ adj _ hsymm hirr hconn
    refine ⟨fun A B => ?_, z2_gauge_class_card adj hsymm hirr hconn⟩
    have hiff := z2_pure_gauge_iff adj hsymm hconn (A - B)
    have hAB_eq : (A - B).1 = A.1 + B.1 := by
      ext u v
      simp only [AddSubgroup.coe_sub, AddSubgroup.coe_add, Pi.sub_apply, Pi.add_apply]
      exact zmod2_sub_eq_add (A.1 u v) (B.1 u v)
    constructor
    · rintro ⟨g, hg⟩ x c
      have h0 : walkHolonomy (A - B).1 c = 0 := hiff.mp ⟨g, hg.symm⟩ x c
      rw [hAB_eq, walkHolonomy_add] at h0
      have hhol : walkHolonomy A.1 c = walkHolonomy B.1 c :=
        (zmod2_add_eq_zero_iff (walkHolonomy A.1 c) (walkHolonomy B.1 c)).mp h0
      exact ⟨hhol, by simp [walkSign, hhol]⟩
    · intro h
      have htriv : ∀ (x : V) (c : GWalk adj x x), walkHolonomy (A - B).1 c = 0 := by
        intro x c
        rw [hAB_eq, walkHolonomy_add, (h x c).1, zmod2_add_self]
      obtain ⟨g, hg⟩ := hiff.mpr htriv
      exact ⟨g, hg.symm⟩
  · have h := z2_gauge_class_card e8TreeAdj e8TreeAdj_symm e8TreeAdj_irr e8TreeAdj_conn
    rw [he8_edges, Fintype.card_fin] at h
    exact h.trans (by decide)
  · exact ⟨(e8Tree_pure_gauge A).1, fun x c => ((e8Tree_pure_gauge A).2 x c).2⟩
  · have h := z2_gauge_class_card fccAdj fccAdj_symm fccAdj_irr fcc_connected
    rw [fcc_counts.1, fcc_counts.2] at h
    exact h.trans (congrArg (2 ^ ·) (by decide))
  · obtain ⟨A, c, _, hsgn, hnot⟩ := fcc_nontrivial_flux
    exact ⟨A, c, hsgn, hnot⟩
  · have h := z2_gauge_class_card bccAdj bccAdj_symm bccAdj_irr bcc_connected
    rw [bcc_counts.1, bcc_counts.2] at h
    exact h.trans (congrArg (2 ^ ·) (by decide))
  · obtain ⟨A, c, _, hsgn, hnot⟩ := bcc_nontrivial_flux
    exact ⟨A, c, hsgn, hnot⟩


/-! ## Axiom check -/

#print axioms CleanCrystal_Z2Gauge_LoopSigns_On_E8Tree_FCC12_And_BCC12

end Reached.Z2GaugeLoops
