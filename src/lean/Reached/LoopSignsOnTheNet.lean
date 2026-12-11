import Mathlib
import Reached.CheapRebases
import Physics.SpaceTime.RuleInTimeOnLinks
import Physics.SpaceTime.SumOverPathsOnLinks
import Reached.Z2GaugeLoops

/-!
# Loop signs on the model's net

**Records:** CRY-068, CRY-806
**Shows:**
- On the model's own 8-link periodic box `(Place n, Link n, chain Net n hn)` (`RuleInTimeOnLinks`, `n ≥ 2`, `[NeZero n]`, with `Place n = Fin 4 → ZMod n` and `Link n = Fin 4 × Bool × Place n`), two assignments of signs to links differ by a choice of signs at places if and only if they agree on every closed chain of.
- **Chains of links and connectedness on `chain Net n hn` (`NetChain`, `LinkChain`, `chain Net connected`):**
- `Link Chain n hn x y := Net Chain (chain Net n hn) x y`: chains of links `l₁, ..., lₖ : Link n` joined end-to-end by `(chain Net n hn).src` and `(chain Net n hn).dst` (`dst lₘ = src lₘ₊₁`, i.e., `SumOverPathsOnLinks.Ok n hn lₘ₊₁ lₘ`), with concatenation (`NetChain.append`) and reversal (`NetChain.rev` via `(chain Net.
- `chain Net connected`: every two places `x, y : Place n` are joined by a concrete `LinkChain` built coordinatewise from `(i, true, ·)` steps along `ei n i` (proven, not assumed).
- **Complete loop-sign iff directly on `chain Net n hn`'s links for ALL `n ≥ 2`:**
**Does not show:**
- `hn : 2 ≤ n` (with `[NeZero n]`, from `Rule In Time On Links.chain Net`; `3 ≤ n` for the simple-graph reduction and exact class count `2 ^ (3 * n ^ 4 + 1)`).
- Every new definition (`NetChain`, `LinkChain`, `linkZ2Config`, `linkCoboundary`, `chainHolonomy`, `chainSignProd`, `netAdj`) is an explicit expression in `Place n`, `Link n`, `chain Net n hn`, `ZMod 2`, and `Z2GaugeLoops.z2Sign`.
- The infinite lattice `ℤ⁴` (as in `RuleInTimeOnLinks`, `chain Net` is the finite periodic box `Fin 4 → ZMod n`); exact gauge-class count `2 ^ 49` at `n = 2` (the `n = 2` parallel-link multigraph is shown via `chain Net two parallel links`, while the class count formula is proved for the simple-graph regime `3 ≤ n`);.
**Rests on:** none (mathematics only)
-/

namespace Reached.LoopSignsOnTheNet

open Finset
open Physics.Util.FiniteNet
open Physics.SpaceTime.RuleInTimeOnLinks
open Physics.SpaceTime.SumOverPathsOnLinks
open Reached.Z2GaugeLoops

set_option linter.unusedSectionVars false

/-! ### 1. Chains of links on `towerNet n hn` and connectedness -/

section LinkChains

/-- A chain of directed links on any `Net V L` from `x` to `y`, where each link leaves from the
current place and arrives at the next. -/
inductive NetChain {V L : Type*} (N : Net V L) : V → V → Type _ where
  | nil (x : V) : NetChain N x x
  | cons {x y z : V} (l : L) (hsrc : N.src l = x) (hdst : N.dst l = y)
      (c : NetChain N y z) : NetChain N x z

/-- Chains of directed links on the tower's net `towerNet n hn`. -/
abbrev LinkChain (n : ℕ) [NeZero n] (hn : 2 ≤ n) : Place n → Place n → Type :=
  NetChain (towerNet n hn)

/-- Two consecutive links in a `LinkChain` meet in the sense of `SumOverPathsOnLinks.Ok`. -/
lemma linkChain_ok_cons {n : ℕ} [NeZero n] {hn : 2 ≤ n} {y : Place n} (l₁ l₂ : Link n)
    (hdst₁ : (towerNet n hn).dst l₁ = y) (hsrc₂ : (towerNet n hn).src l₂ = y) :
    Ok n hn l₂ l₁ := by
  unfold Ok
  rw [hdst₁, hsrc₂]

/-- Concatenation of two link chains on a `Net`. -/
def NetChain.append {V L : Type*} {N : Net V L} :
    ∀ {x y z : V}, NetChain N x y → NetChain N y z → NetChain N x z
  | _, _, _, NetChain.nil _, c₂ => c₂
  | _, _, _, NetChain.cons l hs hd c₁, c₂ => NetChain.cons l hs hd (NetChain.append c₁ c₂)

/-- Reversal of a link chain on a `Net`, using `N.rev`. -/
def NetChain.rev {V L : Type*} {N : Net V L} :
    ∀ {x y : V}, NetChain N x y → NetChain N y x
  | _, _, NetChain.nil x => NetChain.nil x
  | _, _, NetChain.cons l hs hd c =>
      NetChain.append (NetChain.rev c) (NetChain.cons (N.rev l)
        (by rw [N.src_rev, hd])
        (by rw [N.dst_rev, hs])
        (NetChain.nil _))

/-- The underlying list of links traversed by a `NetChain`. -/
def NetChain.toList {V L : Type*} {N : Net V L} :
    ∀ {x y : V}, NetChain N x y → List L
  | _, _, NetChain.nil _ => []
  | _, _, NetChain.cons l _ _ c => l :: NetChain.toList c

/-- Walk `k` forward steps along coordinate axis `i : Fin 4` starting at `x`. -/
def walkAxis {n : ℕ} [NeZero n] {hn : 2 ≤ n} (i : Fin 4) :
    (k : ℕ) → (x : Place n) → LinkChain n hn x (x + k • ei n i)
  | 0, x => by simpa [zero_smul, add_zero] using NetChain.nil (N := towerNet n hn) x
  | k + 1, x =>
      NetChain.append (walkAxis i k x)
        (NetChain.cons (i, true, x + k • ei n i) rfl
          (by
            change x + k • ei n i + step n true i = x + (k + 1) • ei n i
            rw [show step n true i = ei n i from rfl, add_nsmul, one_nsmul, add_assoc])
          (NetChain.nil _))

/-- **Connectedness of the tower's net** (proven, not assumed): every place `y` is reachable from
every place `x` by a chain of links on `towerNet n hn`. -/
theorem towerNet_connected (n : ℕ) [NeZero n] (hn : 2 ≤ n) (x y : Place n) :
    Nonempty (LinkChain n hn x y) := by
  let d : Place n := y - x
  let c0 := walkAxis (hn := hn) 0 (d 0).val x
  let c1 := walkAxis (hn := hn) 1 (d 1).val (x + (d 0).val • ei n 0)
  let c2 := walkAxis (hn := hn) 2 (d 2).val
    (x + (d 0).val • ei n 0 + (d 1).val • ei n 1)
  let c3 := walkAxis (hn := hn) 3 (d 3).val
    (x + (d 0).val • ei n 0 + (d 1).val • ei n 1 + (d 2).val • ei n 2)
  have hend : x + (d 0).val • ei n 0 + (d 1).val • ei n 1 + (d 2).val • ei n 2 +
      (d 3).val • ei n 3 = y := by
    ext j
    have hval : ∀ k : Fin 4, (d k).val • (1 : ZMod n) = y k - x k := fun k => by
      rw [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]; rfl
    fin_cases j <;>
      simp only [Pi.add_apply, Pi.smul_apply, ei, Pi.single_apply] <;>
      simp [hval]
  exact ⟨hend ▸ NetChain.append (NetChain.append (NetChain.append c0 c1) c2) c3⟩

end LinkChains

/-! ### 2. Sign assignments on links, coboundaries, and loop holonomies -/

section SignAssignments

variable (n : ℕ) [NeZero n] (hn : 2 ≤ n)

/-- Additive subgroup of `rev`-invariant `ZMod 2` assignments on the links of `towerNet n hn`. -/
def linkZ2Config : AddSubgroup (Link n → ZMod 2) where
  carrier := { A | ∀ l : Link n, A ((towerNet n hn).rev l) = A l }
  zero_mem' _ := rfl
  add_mem' hA hB l := by simp [hA l, hB l]
  neg_mem' hA l := by simp [hA l]

/-- Vertex `Z_2` flip coboundary on `towerNet n hn`: `(d0 g) l = g (src l) + g (dst l)`. -/
def linkCoboundary : (Place n → ZMod 2) →+ linkZ2Config n hn where
  toFun g := ⟨fun l => g ((towerNet n hn).src l) + g ((towerNet n hn).dst l), fun l => by
    dsimp only
    rw [(towerNet n hn).src_rev, (towerNet n hn).dst_rev, add_comm]⟩
  map_zero' := by ext l; simp
  map_add' g₁ g₂ := by
    ext l
    simp only [AddSubgroup.coe_add, Pi.add_apply]
    ring

variable {n hn}

/-- `ZMod 2` holonomy of a link assignment `A : Link n → ZMod 2` along a `LinkChain`. -/
def chainHolonomy (A : Link n → ZMod 2) : ∀ {x y : Place n}, LinkChain n hn x y → ZMod 2
  | _, _, NetChain.nil _ => 0
  | _, _, NetChain.cons l _ _ c => A l + chainHolonomy A c

/-- Multiplicative `{+1, -1}` sign of a link assignment `A : Link n → ZMod 2` along a `LinkChain`. -/
def chainSign (A : Link n → ZMod 2) {x y : Place n} (c : LinkChain n hn x y) : ℤ :=
  z2Sign (chainHolonomy A c)

/-- A `±1` sign assignment on links. -/
def IsLinkSign (s : Link n → ℤ) : Prop := ∀ l : Link n, s l = 1 ∨ s l = -1

/-- A `±1` choice of signs at places. -/
def IsPlaceSign (σ : Place n → ℤ) : Prop := ∀ x : Place n, σ x = 1 ∨ σ x = -1

/-- Multiplicative product of `s : Link n → ℤ` along a `LinkChain`. -/
def chainSignProd (s : Link n → ℤ) : ∀ {x y : Place n}, LinkChain n hn x y → ℤ
  | _, _, NetChain.nil _ => 1
  | _, _, NetChain.cons l _ _ c => s l * chainSignProd s c

private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide
private lemma zmod2_add_self' (a : ZMod 2) : a + a = 0 := by fin_cases a <;> rfl
private lemma zmod2_sub_eq_add' (a b : ZMod 2) : a - b = a + b := by revert a b; decide
private lemma zmod2_add_eq_zero_iff' (a b : ZMod 2) : a + b = 0 ↔ a = b := by revert a b; decide
private lemma zmod2_eq_add_iff' (a b c : ZMod 2) : a + (b + c) = 0 ↔ b = a + c := by
  revert a b c; decide

private lemma z2Sign_inj' : Function.Injective z2Sign := by
  intro a b h
  fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h (by decide)

private lemma chainHolonomy_append (A : Link n → ZMod 2) :
    ∀ {x y z : Place n} (c₁ : LinkChain n hn x y) (c₂ : LinkChain n hn y z),
      chainHolonomy A (NetChain.append c₁ c₂) = chainHolonomy A c₁ + chainHolonomy A c₂
  | _, _, _, NetChain.nil _, _ => by simp [NetChain.append, chainHolonomy]
  | _, _, _, NetChain.cons l hs hd c₁, c₂ => by
      simp [NetChain.append, chainHolonomy, chainHolonomy_append A c₁ c₂, add_assoc]

private lemma chainHolonomy_rev (A : Link n → ZMod 2)
    (hrev : ∀ l : Link n, A ((towerNet n hn).rev l) = A l) :
    ∀ {x y : Place n} (c : LinkChain n hn x y),
      chainHolonomy A (NetChain.rev c) = chainHolonomy A c
  | _, _, NetChain.nil _ => rfl
  | _, _, NetChain.cons l hs hd c => by
      simp only [NetChain.rev, chainHolonomy_append, chainHolonomy, hrev l,
        chainHolonomy_rev A hrev c]
      ring

private lemma chainHolonomy_add (A B : Link n → ZMod 2) :
    ∀ {x y : Place n} (c : LinkChain n hn x y),
      chainHolonomy (A + B) c = chainHolonomy A c + chainHolonomy B c
  | _, _, NetChain.nil _ => by simp [chainHolonomy]
  | _, _, NetChain.cons l _ _ c => by
      simp only [chainHolonomy, Pi.add_apply, chainHolonomy_add A B c]
      ring

private lemma chainHolonomy_coboundary (g : Place n → ZMod 2) :
    ∀ {x y : Place n} (c : LinkChain n hn x y),
      chainHolonomy (linkCoboundary n hn g).1 c = g x + g y
  | x, _, NetChain.nil _ => by simp [chainHolonomy, zmod2_add_self']
  | x, _, NetChain.cons (y := y) (z := z) l hs hd c => by
      have ih := chainHolonomy_coboundary g c
      dsimp only [chainHolonomy]
      change (g ((towerNet n hn).src l) + g ((towerNet n hn).dst l)) +
        chainHolonomy (linkCoboundary n hn g).1 c = g x + g z
      rw [hs, hd, ih]
      calc (g x + g y) + (g y + g z) = g x + (g y + g y) + g z := by ring
        _ = g x + 0 + g z := by rw [zmod2_add_self']
        _ = g x + g z := by simp

/-- **Pure-gauge iff on `towerNet n hn`** (without assuming `rev`-invariance beforehand): an
assignment `A : Link n → ZMod 2` is a vertex coboundary `g (src l) + g (dst l)` iff every closed
chain of links has holonomy `0`. Notice that the 2-link closed chain `[l, rev l]` forces
`A (rev l) = A l` automatically. -/
theorem link_pure_gauge_iff (A : Link n → ZMod 2) :
    (∃ g : Place n → ZMod 2, ∀ l : Link n, A l = (linkCoboundary n hn g).1 l) ↔
      ∀ (x : Place n) (c : LinkChain n hn x x), chainHolonomy A c = 0 := by
  constructor
  · rintro ⟨g, hg⟩ x c
    have hc : ∀ {u v : Place n} (w : LinkChain n hn u v),
        chainHolonomy A w = chainHolonomy (linkCoboundary n hn g).1 w := by
      intro u v w
      induction w with
      | nil => rfl
      | cons l _ _ w ih => simp [chainHolonomy, hg l, ih]
    rw [hc c, chainHolonomy_coboundary, zmod2_add_self']
  · intro htriv
    have hrev : ∀ l : Link n, A ((towerNet n hn).rev l) = A l := by
      intro l
      let c2 : LinkChain n hn ((towerNet n hn).src l) ((towerNet n hn).src l) :=
        NetChain.cons l rfl rfl
          (NetChain.cons ((towerNet n hn).rev l)
            ((towerNet n hn).src_rev l) ((towerNet n hn).dst_rev l)
            (NetChain.nil _))
      have h0 : chainHolonomy A c2 = 0 := htriv _ c2
      simp only [c2, chainHolonomy, add_zero] at h0
      exact ((zmod2_add_eq_zero_iff' (A l) (A ((towerNet n hn).rev l))).mp h0).symm
    let v₀ : Place n := 0
    let p : ∀ x : Place n, LinkChain n hn v₀ x :=
      fun x => Classical.choice (towerNet_connected n hn v₀ x)
    let g : Place n → ZMod 2 := fun x => chainHolonomy A (p x)
    refine ⟨g, fun l => ?_⟩
    set x := (towerNet n hn).src l
    set y := (towerNet n hn).dst l
    let c : LinkChain n hn v₀ v₀ :=
      NetChain.append (p x) (NetChain.cons l rfl rfl (NetChain.rev (p y)))
    have h0 : chainHolonomy A c = 0 := htriv v₀ c
    simp only [c, chainHolonomy_append, chainHolonomy, chainHolonomy_rev A hrev] at h0
    exact (zmod2_eq_add_iff' (g x) (A l) (g y)).mp h0

/-- **`ZMod 2` loop-sign completeness on `towerNet n hn`'s links (`n ≥ 2`).** -/
theorem link_z2_iff (A B : linkZ2Config n hn) :
    (∃ g : Place n → ZMod 2, A - B = linkCoboundary n hn g) ↔
      ∀ (x : Place n) (c : LinkChain n hn x x),
        chainHolonomy A.1 c = chainHolonomy B.1 c ∧ chainSign A.1 c = chainSign B.1 c := by
  have hAB : (A - B).1 = A.1 + B.1 := by
    ext l
    simp only [AddSubgroup.coe_sub, Pi.sub_apply, Pi.add_apply]
    exact zmod2_sub_eq_add' (A.1 l) (B.1 l)
  have hiff := link_pure_gauge_iff (n := n) (hn := hn) (A - B).1
  constructor
  · rintro ⟨g, hg⟩ x c
    have h0 : chainHolonomy (A - B).1 c = 0 :=
      hiff.mp ⟨g, fun l => by rw [hg]⟩ x c
    rw [hAB, chainHolonomy_add] at h0
    have hhol : chainHolonomy A.1 c = chainHolonomy B.1 c :=
      (zmod2_add_eq_zero_iff' (chainHolonomy A.1 c) (chainHolonomy B.1 c)).mp h0
    exact ⟨hhol, by simp [chainSign, hhol]⟩
  · intro h
    have htriv : ∀ (x : Place n) (c : LinkChain n hn x x), chainHolonomy (A - B).1 c = 0 := by
      intro x c
      rw [hAB, chainHolonomy_add, (h x c).1, zmod2_add_self']
    obtain ⟨g, hg⟩ := hiff.mpr htriv
    exact ⟨g, Subtype.ext (funext hg)⟩

/-- Convert a `±1` link sign `s : Link n → ℤ` to `ZMod 2` (`+1 ↦ 0`, `-1 ↦ 1`). -/
def signToZ2 (s : Link n → ℤ) : Link n → ZMod 2 := fun l => if s l = 1 then 0 else 1

private lemma z2Sign_signToZ2 {s : Link n → ℤ} (hs : IsLinkSign s) (l : Link n) :
    z2Sign (signToZ2 s l) = s l := by
  rcases hs l with h | h <;> simp [signToZ2, z2Sign, h]

private lemma chainSign_signToZ2 {s : Link n → ℤ} (hs : IsLinkSign s) :
    ∀ {x y : Place n} (c : LinkChain n hn x y),
      chainSign (signToZ2 s) c = chainSignProd s c
  | _, _, NetChain.nil _ => rfl
  | _, _, NetChain.cons l _ _ c => by
      have ih := chainSign_signToZ2 hs c
      unfold chainSign at ih ⊢
      unfold chainHolonomy chainSignProd
      have hadd : ∀ a b : ZMod 2, z2Sign (a + b) = z2Sign a * z2Sign b := by
        intro a b; fin_cases a <;> fin_cases b <;> rfl
      rw [hadd, z2Sign_signToZ2 hs l, ih]

/-- **`±1` loop-sign completeness on `towerNet n hn`'s links (`n ≥ 2`).**
Two assignments of `±1` signs to links of `towerNet n hn` differ by a choice of `±1` signs at
places iff they agree in product on every closed chain of links. -/
theorem link_signs_iff (s₁ s₂ : Link n → ℤ) (hs₁ : IsLinkSign s₁) (hs₂ : IsLinkSign s₂) :
    (∃ σ : Place n → ℤ, IsPlaceSign σ ∧
      ∀ l : Link n, s₁ l = σ ((towerNet n hn).src l) * σ ((towerNet n hn).dst l) * s₂ l) ↔
      ∀ (x : Place n) (c : LinkChain n hn x x), chainSignProd s₁ c = chainSignProd s₂ c := by
  let A₁ := signToZ2 s₁
  let A₂ := signToZ2 s₂
  have hiff := link_pure_gauge_iff (n := n) (hn := hn) (A₁ + A₂)
  constructor
  · rintro ⟨σ, hσ, heq⟩ x c
    have hcob : ∃ g : Place n → ZMod 2, ∀ l : Link n, (A₁ + A₂) l = (linkCoboundary n hn g).1 l := by
      refine ⟨fun p => if σ p = 1 then 0 else 1, fun l => ?_⟩
      have hl := heq l
      rcases hs₁ l with h1 | h1 <;> rcases hs₂ l with h2 | h2 <;>
        rcases hσ ((towerNet n hn).src l) with hs | hs <;>
        rcases hσ ((towerNet n hn).dst l) with hd | hd <;>
        simp [A₁, A₂, signToZ2, linkCoboundary, h1, h2, hs, hd] at hl ⊢
      all_goals decide
    have h0 := hiff.mp hcob x c
    rw [chainHolonomy_add] at h0
    have hhol : chainHolonomy A₁ c = chainHolonomy A₂ c :=
      (zmod2_add_eq_zero_iff' (chainHolonomy A₁ c) (chainHolonomy A₂ c)).mp h0
    have hsgn : chainSign A₁ c = chainSign A₂ c := by simp [chainSign, hhol]
    rwa [chainSign_signToZ2 hs₁ c, chainSign_signToZ2 hs₂ c] at hsgn
  · intro h
    have htriv : ∀ (x : Place n) (c : LinkChain n hn x x), chainHolonomy (A₁ + A₂) c = 0 := by
      intro x c
      have hsgn : chainSign A₁ c = chainSign A₂ c := by
        rw [chainSign_signToZ2 hs₁ c, chainSign_signToZ2 hs₂ c]
        exact h x c
      have hhol : chainHolonomy A₁ c = chainHolonomy A₂ c := z2Sign_inj' hsgn
      rw [chainHolonomy_add, hhol, zmod2_add_self']
    obtain ⟨g, hg⟩ := hiff.mpr htriv
    refine ⟨fun p => z2Sign (g p), fun p => by by_cases hgp : g p = 0 <;> simp [z2Sign, hgp],
      fun l => ?_⟩
    have hgl := hg l
    simp only [Pi.add_apply, linkCoboundary, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at hgl
    rcases hs₁ l with h1 | h1 <;> rcases hs₂ l with h2 | h2 <;>
      rcases zmod2_cases (g ((towerNet n hn).src l)) with hgs | hgs <;>
      rcases zmod2_cases (g ((towerNet n hn).dst l)) with hgd | hgd <;>
      simp [A₁, A₂, signToZ2, z2Sign, h1, h2, hgs, hgd] at hgl ⊢

end SignAssignments

/-! ### 3. Nontrivial plaquette flux witness on `towerNet n hn` (`n ≥ 2`) -/

section Plaquette

variable (n : ℕ) [NeZero n] (hn : 2 ≤ n)

/-- A 4-link closed plaquette `0 → e₀ → e₀ + e₁ → e₁ → 0` on `towerNet n hn`. -/
def plaquetteChain : LinkChain n hn 0 0 :=
  let e0 := ei n 0
  let e1 := ei n 1
  NetChain.cons (0, true, 0) rfl (by simp [towerNet, step, e0])
    (NetChain.cons (1, true, e0) rfl (by simp [towerNet, step, e1])
      (NetChain.cons (0, false, e0 + e1) rfl
        (by
          change e0 + e1 + step n false 0 = e1
          simp [step, e0, add_assoc])
        (NetChain.cons (1, false, e1) rfl
          (by
            change e1 + step n false 1 = 0
            simp [step, e1])
          (NetChain.nil 0))))

/-- A `rev`-invariant `ZMod 2` configuration concentrated on the single undirected link
`{(0, true, 0), (0, false, e₀)}`. -/
def plaquetteConfig : linkZ2Config n hn :=
  ⟨fun l => if l = (0, true, 0) ∨ l = (0, false, ei n 0) then 1 else 0, by
    intro l
    have h1 : (towerNet n hn).rev (0, true, 0) = (0, false, ei n 0) := by
      simp [towerNet, step]
    have h2 : (towerNet n hn).rev (0, false, ei n 0) = (0, true, 0) := by
      simp [towerNet, step]
    by_cases heq1 : l = (0, true, 0)
    · subst heq1; simp [h1]
    · by_cases heq2 : l = (0, false, ei n 0)
      · subst heq2; simp [h2]
      · have hr1 : (towerNet n hn).rev l ≠ (0, true, 0) := by
          intro h
          have h' := congrArg (towerNet n hn).rev h
          rw [(towerNet n hn).rev_rev, h1] at h'
          exact heq2 h'
        have hr2 : (towerNet n hn).rev l ≠ (0, false, ei n 0) := by
          intro h
          have h' := congrArg (towerNet n hn).rev h
          rw [(towerNet n hn).rev_rev, h2] at h'
          exact heq1 h'
        simp [heq1, heq2, hr1, hr2]⟩

/-- For every `n ≥ 2`, `plaquetteConfig n hn` has loop sign `-1` on `plaquetteChain n hn` and is
therefore not pure gauge. -/
theorem nontrivial_flux_plaquette :
    ∃ (A : linkZ2Config n hn) (c : LinkChain n hn 0 0),
      chainSign A.1 c = -1 ∧ A ∉ (linkCoboundary n hn).range := by
  have h1ne0 : (1 : ZMod n) ≠ 0 := by
    have : Fact (1 < n) := ⟨by omega⟩
    exact one_ne_zero
  have he1_ne0 : ei n 1 ≠ 0 := by
    intro h
    have := congrFun h 1
    simp [ei] at this
    exact h1ne0 this
  have hsgn : chainSign (plaquetteConfig n hn).1 (plaquetteChain n hn) = -1 := by
    have hhol : chainHolonomy (plaquetteConfig n hn).1 (plaquetteChain n hn) = 1 := by
      dsimp only [plaquetteChain, plaquetteConfig]
      simp [chainHolonomy, he1_ne0]
    simp [chainSign, hhol, z2Sign]
  refine ⟨plaquetteConfig n hn, plaquetteChain n hn, hsgn, ?_⟩
  rintro ⟨g, hg⟩
  have hsub : plaquetteConfig n hn - 0 = linkCoboundary n hn g := by
    rw [sub_zero]
    exact hg.symm
  have h0 := (link_z2_iff (n := n) (hn := hn) (plaquetteConfig n hn) 0).mp
    ⟨g, hsub⟩ 0 (plaquetteChain n hn)
  have h0sgn : chainSign (0 : linkZ2Config n hn).1 (plaquetteChain n hn) = 1 := by
    have hh : chainHolonomy (0 : Link n → ZMod 2) (plaquetteChain n hn) = 0 := by
      simp [plaquetteChain, chainHolonomy]
    simp [chainSign, hh, z2Sign]
  rw [hsgn, h0sgn] at h0
  exact absurd h0.2 (by decide)

end Plaquette

/-! ### 4. Bridge to `Attach/CheapRebases` / `Targets.Z2GaugeLoops` (`3 ≤ n`) and the `n = 2` multigraph -/

section BridgeToCheapRebases

/-- The place-adjacency induced by `towerNet n hn`'s links and joins. -/
def netAdj (n : ℕ) [NeZero n] (hn : 2 ≤ n) (u v : Place n) : Prop :=
  ∃ l : Link n, (towerNet n hn).src l = u ∧ (towerNet n hn).dst l = v

lemma netAdj_iff (n : ℕ) [NeZero n] (hn : 2 ≤ n) (u v : Place n) :
    netAdj n hn u v ↔ ∃ (i : Fin 4) (b : Bool), v = u + step n b i := by
  constructor
  · rintro ⟨⟨i, b, x⟩, rfl, rfl⟩
    exact ⟨i, b, rfl⟩
  · rintro ⟨i, b, rfl⟩
    exact ⟨(i, b, u), rfl, rfl⟩

instance (n : ℕ) [NeZero n] (hn : 2 ≤ n) : DecidableRel (netAdj n hn) := fun u v =>
  decidable_of_iff (∃ (i : Fin 4) (b : Bool), v = u + step n b i) (netAdj_iff n hn u v).symm

theorem netAdj_symm (n : ℕ) [NeZero n] (hn : 2 ≤ n) :
    ∀ u v : Place n, netAdj n hn u v → netAdj n hn v u := by
  rintro u v ⟨l, hs, hd⟩
  exact ⟨(towerNet n hn).rev l, by rw [(towerNet n hn).src_rev, hd],
    by rw [(towerNet n hn).dst_rev, hs]⟩

theorem netAdj_irr (n : ℕ) [NeZero n] (hn : 2 ≤ n) :
    ∀ u : Place n, ¬ netAdj n hn u u := by
  rintro u ⟨⟨i, b, x⟩, hx, hdst⟩
  change x = u at hx
  change x + step n b i = u at hdst
  subst hx
  have h0 : step n b i = 0 := by
    have := sub_eq_zero.mpr hdst
    simpa [add_sub_cancel_left] using this
  exact step_ne n hn b i h0

/-- Map a `LinkChain` on `towerNet n hn` to a `GWalk` on `(Place n, netAdj n hn)`. -/
def chainToWalk {n : ℕ} [NeZero n] {hn : 2 ≤ n} :
    ∀ {x y : Place n}, LinkChain n hn x y → GWalk (netAdj n hn) x y
  | _, _, NetChain.nil x => GWalk.nil x
  | _, _, NetChain.cons l hs hd c => GWalk.cons ⟨l, hs, hd⟩ (chainToWalk c)

theorem netAdj_conn (n : ℕ) [NeZero n] (hn : 2 ≤ n) :
    ∀ u v : Place n, Nonempty (GWalk (netAdj n hn) u v) := fun u v =>
  let ⟨c⟩ := towerNet_connected n hn u v
  ⟨chainToWalk c⟩

/-- At `n = 2`, `towerNet 2 _` is a 2-fold multigraph: `(0, true, 0)` and `(0, false, 0)` are
distinct links with the same `src` and `dst`, and form a 2-link closed chain on which a
`rev`-invariant sign assignment can take holonomy `-1`. -/
theorem towerNet_two_parallel_links (h2 : 2 ≤ 2 := by omega) :
    let l₁ : Link 2 := (0, true, 0)
    let l₂ : Link 2 := (0, false, 0)
    l₁ ≠ l₂ ∧ l₂ ≠ (towerNet 2 h2).rev l₁ ∧
      (towerNet 2 h2).src l₁ = (towerNet 2 h2).src l₂ ∧
      (towerNet 2 h2).dst l₁ = (towerNet 2 h2).dst l₂ ∧
      ∃ (A : linkZ2Config 2 h2) (c : LinkChain 2 h2 0 0), chainSign A.1 c = -1 := by
  refine ⟨by decide, ?_, rfl, ?_, ?_⟩
  · simp [towerNet]
    exact (step_ne 2 h2 true 0).symm
  · ext j
    fin_cases j <;> simp [towerNet, step, ei]
  · let A : linkZ2Config 2 h2 :=
      ⟨fun l => if l = (0, true, 0) ∨ l = (0, false, ei 2 0) then 1 else 0, by
        intro l
        have h1 : (towerNet 2 h2).rev (0, true, 0) = (0, false, ei 2 0) := by
          simp [towerNet, step]
        have h2' : (towerNet 2 h2).rev (0, false, ei 2 0) = (0, true, 0) := by
          simp [towerNet, step]
        by_cases he1 : l = (0, true, 0)
        · subst he1; simp [h1]
        · by_cases he2 : l = (0, false, ei 2 0)
          · subst he2; simp [h2']
          · have hr1 : (towerNet 2 h2).rev l ≠ (0, true, 0) := fun h => by
              have := congrArg (towerNet 2 h2).rev h
              rw [(towerNet 2 h2).rev_rev, h1] at this
              exact he2 this
            have hr2 : (towerNet 2 h2).rev l ≠ (0, false, ei 2 0) := fun h => by
              have := congrArg (towerNet 2 h2).rev h
              rw [(towerNet 2 h2).rev_rev, h2'] at this
              exact he1 this
            simp [he1, he2, hr1, hr2]⟩
    have hdst1 : (towerNet 2 h2).dst (0, true, 0) = ei 2 0 := by simp [towerNet, step]
    have hsrc2 : (towerNet 2 h2).src (0, true, ei 2 0) = ei 2 0 := rfl
    have hdst2 : (towerNet 2 h2).dst (0, true, ei 2 0) = 0 := by
      ext j
      fin_cases j <;> (simp [towerNet, step, ei]; try decide)
    let c : LinkChain 2 h2 0 0 :=
      NetChain.cons (0, true, 0) rfl hdst1
        (NetChain.cons (0, true, ei 2 0) hsrc2 hdst2 (NetChain.nil 0))
    have he0 : ei 2 0 ≠ 0 := by
      intro h0
      have h00 := congrFun h0 0
      simp [ei] at h00
    refine ⟨A, c, ?_⟩
    have hhol : chainHolonomy A.1 c = 1 := by
      dsimp only [c, chainHolonomy, A]
      simp [he0]
    simp [chainSign, hhol, z2Sign]

/-- For `3 ≤ n`, `(src l, dst l)` uniquely determines `l : Link n`: `towerNet n hn` is a simple
graph with no parallel links. -/
theorem link_unique_of_three_le {n : ℕ} [NeZero n] (hn3 : 3 ≤ n) (hn : 2 ≤ n := by omega)
    {l₁ l₂ : Link n}
    (hsrc : (towerNet n hn).src l₁ = (towerNet n hn).src l₂)
    (hdst : (towerNet n hn).dst l₁ = (towerNet n hn).dst l₂) : l₁ = l₂ := by
  obtain ⟨i₁, b₁, x₁⟩ := l₁
  obtain ⟨i₂, b₂, x₂⟩ := l₂
  change x₁ = x₂ at hsrc
  change x₁ + step n b₁ i₁ = x₂ + step n b₂ i₂ at hdst
  subst hsrc
  have hstep : step n b₁ i₁ = step n b₂ i₂ := add_left_cancel hdst
  have h1ne0 : (1 : ZMod n) ≠ 0 := by
    have : Fact (1 < n) := ⟨by omega⟩
    exact one_ne_zero
  have h2ne0 : (2 : ZMod n) ≠ 0 := by
    have hval2 : ((2 : ℕ) : ZMod n).val = 2 := ZMod.val_natCast_of_lt (by omega)
    intro h
    have h' : ((2 : ℕ) : ZMod n) = 0 := by simpa using h
    rw [h', ZMod.val_zero] at hval2
    omega
  have hi : i₁ = i₂ := by
    by_contra hne
    have hf := congrFun hstep i₁
    cases b₁ <;> cases b₂ <;> simp [step, ei, hne] at hf
    all_goals exact h1ne0 hf
  subst hi
  have hb : b₁ = b₂ := by
    by_contra hne
    have hf := congrFun hstep i₁
    cases b₁ <;> cases b₂
    · exact absurd rfl hne
    · simp [step, ei] at hf
      have h2 : (2 : ZMod n) = 0 := by
        have := congrArg (· + (1 : ZMod n)) hf
        calc (2 : ZMod n) = 1 + 1 := by norm_num
          _ = -1 + 1 := this.symm
          _ = 0 := by ring
      exact h2ne0 h2
    · simp [step, ei] at hf
      have h2 : (2 : ZMod n) = 0 := by
        have := congrArg (· + (1 : ZMod n)) hf
        calc (2 : ZMod n) = 1 + 1 := by norm_num
          _ = -1 + 1 := this
          _ = 0 := by ring
      exact h2ne0 h2
    · exact absurd rfl hne
  subst hb
  rfl

/-- Sum an assignment `A : Link n → ZMod 2` over links from `u` to `v`; for `3 ≤ n` this picks out
the unique link from `u` to `v` if `netAdj u v`, and `0` otherwise. -/
def linkToAdjVal (n : ℕ) [NeZero n] (hn : 2 ≤ n) (A : Link n → ZMod 2) (u v : Place n) : ZMod 2 :=
  ∑ l ∈ Finset.univ.filter (fun l : Link n =>
    (towerNet n hn).src l = u ∧ (towerNet n hn).dst l = v), A l

lemma linkToAdjVal_apply {n : ℕ} [NeZero n] (hn3 : 3 ≤ n) (hn : 2 ≤ n := by omega)
    (A : Link n → ZMod 2) (l : Link n) :
    linkToAdjVal n hn A ((towerNet n hn).src l) ((towerNet n hn).dst l) = A l := by
  unfold linkToAdjVal
  have hsing : Finset.univ.filter (fun l' : Link n =>
      (towerNet n hn).src l' = (towerNet n hn).src l ∧
      (towerNet n hn).dst l' = (towerNet n hn).dst l) = {l} := by
    ext l'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨hs, hd⟩
      exact link_unique_of_three_le hn3 hn hs hd
    · intro h; subst h; exact ⟨rfl, rfl⟩
  rw [hsing, Finset.sum_singleton]

/-- Explicit `AddEquiv` between `rev`-invariant `ZMod 2` assignments on `Link n` and
`Z2GaugeLoops.z2ConfigSub (Place n) (netAdj n hn)` for `3 ≤ n`. -/
def linkZ2ConfigEquiv (n : ℕ) [NeZero n] (hn3 : 3 ≤ n) (hn : 2 ≤ n := by omega) :
    linkZ2Config n hn ≃+ z2ConfigSub (Place n) (netAdj n hn) where
  toFun A := ⟨linkToAdjVal n hn A.1, by
    refine ⟨fun u v => ?_, fun u v hadj => ?_⟩
    · unfold linkToAdjVal
      refine Finset.sum_bij (fun l _ => (towerNet n hn).rev l) ?_ ?_ ?_ ?_
      · intro l hl
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
        rw [(towerNet n hn).src_rev, (towerNet n hn).dst_rev]
        exact ⟨hl.2, hl.1⟩
      · intro l₁ _ l₂ _ h
        have := congrArg (towerNet n hn).rev h
        simpa [(towerNet n hn).rev_rev] using this
      · intro l hl
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
        refine ⟨(towerNet n hn).rev l, ?_, (towerNet n hn).rev_rev l⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [(towerNet n hn).src_rev, (towerNet n hn).dst_rev]
        exact ⟨hl.2, hl.1⟩
      · intro l _
        exact (A.2 l).symm
    · unfold linkToAdjVal
      have hempty : Finset.univ.filter (fun l : Link n =>
          (towerNet n hn).src l = u ∧ (towerNet n hn).dst l = v) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro l _ hl
        exact hadj ⟨l, hl.1, hl.2⟩
      rw [hempty, Finset.sum_empty]⟩
  invFun M := ⟨fun l => M.1 ((towerNet n hn).src l) ((towerNet n hn).dst l), fun l => by
    dsimp only
    rw [(towerNet n hn).src_rev, (towerNet n hn).dst_rev]
    exact M.2.1 _ _⟩
  left_inv A := by
    ext l
    exact linkToAdjVal_apply hn3 hn A.1 l
  right_inv M := by
    ext u v
    change linkToAdjVal n hn (fun l => M.1 ((towerNet n hn).src l) ((towerNet n hn).dst l)) u v =
      M.1 u v
    by_cases hadj : netAdj n hn u v
    · obtain ⟨l, rfl, rfl⟩ := hadj
      exact linkToAdjVal_apply hn3 hn _ l
    · unfold linkToAdjVal
      have hempty : Finset.univ.filter (fun l : Link n =>
          (towerNet n hn).src l = u ∧ (towerNet n hn).dst l = v) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro l _ hl
        exact hadj ⟨l, hl.1, hl.2⟩
      rw [hempty, Finset.sum_empty, M.2.2 u v hadj]
  map_add' A B := by
    ext u v
    simp [linkToAdjVal, Finset.sum_add_distrib]

lemma linkZ2ConfigEquiv_coboundary (n : ℕ) [NeZero n] (hn3 : 3 ≤ n) (hn : 2 ≤ n := by omega)
    (g : Place n → ZMod 2) :
    linkZ2ConfigEquiv n hn3 hn (linkCoboundary n hn g) =
      z2GaugeCoboundary (Place n) (netAdj n hn) (netAdj_symm n hn) g := by
  apply (linkZ2ConfigEquiv n hn3 hn).symm.injective
  rw [(linkZ2ConfigEquiv n hn3 hn).symm_apply_apply]
  ext l
  have hadj : netAdj n hn ((towerNet n hn).src l) ((towerNet n hn).dst l) := ⟨l, rfl, rfl⟩
  simp [linkZ2ConfigEquiv, linkCoboundary, z2GaugeCoboundary, hadj]

lemma walkHolonomy_chainToWalk {n : ℕ} [NeZero n] (hn3 : 3 ≤ n) (hn : 2 ≤ n := by omega)
    (A : linkZ2Config n hn) :
    ∀ {x y : Place n} (c : LinkChain n hn x y),
      walkHolonomy (linkZ2ConfigEquiv n hn3 hn A).1 (chainToWalk c) = chainHolonomy A.1 c
  | _, _, NetChain.nil _ => rfl
  | _, _, NetChain.cons l hs hd c => by
      have ih := walkHolonomy_chainToWalk hn3 hn A c
      dsimp only [chainToWalk, walkHolonomy, chainHolonomy]
      rw [ih]
      congr 1
      rw [← hs, ← hd]
      exact linkToAdjVal_apply hn3 hn A.1 l

lemma netAdj_numUEdges (n : ℕ) [NeZero n] (hn3 : 3 ≤ n) (hn : 2 ≤ n := by omega) :
    numUEdges (Place n) (netAdj n hn) = 4 * n ^ 4 := by
  unfold numUEdges
  have hbij : (Finset.univ : Finset (Link n)).card =
      (Finset.univ.filter fun p : Place n × Place n => netAdj n hn p.1 p.2).card := by
    refine Finset.card_bij (fun l _ => ((towerNet n hn).src l, (towerNet n hn).dst l))
      ?_ ?_ ?_
    · intro l _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨l, rfl, rfl⟩⟩
    · intro l₁ _ l₂ _ h
      exact link_unique_of_three_le hn3 hn (congrArg Prod.fst h) (congrArg Prod.snd h)
    · rintro ⟨u, v⟩ h
      obtain ⟨l, hs, hd⟩ := (Finset.mem_filter.mp h).2
      exact ⟨l, Finset.mem_univ _, Prod.ext hs hd⟩
  have hcard : (Finset.univ : Finset (Link n)).card = 8 * n ^ 4 := by
    rw [Finset.card_univ]
    change Fintype.card (Fin 4 × Bool × (Fin 4 → ZMod n)) = 8 * n ^ 4
    simp [Fintype.card_prod, Fintype.card_fin, ZMod.card]
    ring
  rw [← hbij, hcard]
  omega

/-- **Gauge-class cardinality on `towerNet n hn` (`3 ≤ n`)**, obtained from the generic loop-sign
theorem `CleanCrystal_Z2Gauge_LoopSigns_On_E8Tree_FCC12_And_BCC12.1` (imported and used in
`Attach/CheapRebases`) via the isomorphism `linkZ2ConfigEquiv`. -/
theorem towerNet_gauge_class_card (n : ℕ) [NeZero n] (hn3 : 3 ≤ n) (hn : 2 ≤ n := by omega) :
    Nat.card (linkZ2Config n hn ⧸ (linkCoboundary n hn).range) = 2 ^ (3 * n ^ 4 + 1) := by
  have gen := (CleanCrystal_Z2Gauge_LoopSigns_On_E8Tree_FCC12_And_BCC12).1
    (V := Place n) (netAdj n hn) (netAdj_symm n hn) (netAdj_irr n hn) (netAdj_conn n hn)
  have hcard := gen.2
  rw [netAdj_numUEdges n hn3 hn] at hcard
  have hV : Fintype.card (Place n) = n ^ 4 := by
    change Fintype.card (Fin 4 → ZMod n) = n ^ 4
    simp [ZMod.card]
  rw [hV] at hcard
  have hexp : 4 * n ^ 4 + 1 - n ^ 4 = 3 * n ^ 4 + 1 := by omega
  rw [hexp] at hcard
  let e := linkZ2ConfigEquiv n hn3 hn
  let f1 : linkZ2Config n hn →+
      (z2ConfigSub (Place n) (netAdj n hn) ⧸
        (z2GaugeCoboundary (Place n) (netAdj n hn) (netAdj_symm n hn)).range) :=
    (QuotientAddGroup.mk' _).comp e.toAddMonoidHom
  let f2 : z2ConfigSub (Place n) (netAdj n hn) →+
      (linkZ2Config n hn ⧸ (linkCoboundary n hn).range) :=
    (QuotientAddGroup.mk' _).comp e.symm.toAddMonoidHom
  let qEquiv : (linkZ2Config n hn ⧸ (linkCoboundary n hn).range) ≃
      (z2ConfigSub (Place n) (netAdj n hn) ⧸
        (z2GaugeCoboundary (Place n) (netAdj n hn) (netAdj_symm n hn)).range) :=
    { toFun := QuotientAddGroup.lift (linkCoboundary n hn).range f1 (by
        rintro A ⟨g, rfl⟩
        change QuotientAddGroup.mk (e (linkCoboundary n hn g)) = 0
        rw [QuotientAddGroup.eq_zero_iff]
        exact ⟨g, (linkZ2ConfigEquiv_coboundary n hn3 hn g).symm⟩)
      invFun := QuotientAddGroup.lift
        (z2GaugeCoboundary (Place n) (netAdj n hn) (netAdj_symm n hn)).range f2 (by
        rintro M ⟨g, rfl⟩
        change QuotientAddGroup.mk
          (e.symm (z2GaugeCoboundary (Place n) (netAdj n hn) (netAdj_symm n hn) g)) = 0
        rw [QuotientAddGroup.eq_zero_iff]
        refine ⟨g, ?_⟩
        apply e.injective
        rw [e.apply_symm_apply, linkZ2ConfigEquiv_coboundary n hn3 hn])
      left_inv := fun q => Quotient.inductionOn q fun A => by
        change QuotientAddGroup.mk (e.symm (e A)) = QuotientAddGroup.mk A
        simp
      right_inv := fun q => Quotient.inductionOn q fun M => by
        change QuotientAddGroup.mk (e (e.symm M)) = QuotientAddGroup.mk M
        simp }
  rw [Nat.card_congr qEquiv, hcard]

/-- **`Attach/CheapRebases` / `Targets.Z2GaugeLoops` generic theorem instantiated on `towerNet n hn`**
(`3 ≤ n`): equivalence via `GWalk (netAdj n hn)` and `linkZ2ConfigEquiv`. -/
theorem towerNet_z2_from_generic (n : ℕ) [NeZero n] (hn3 : 3 ≤ n) (hn : 2 ≤ n := by omega)
    (A B : linkZ2Config n hn) :
    (∃ g : Place n → ZMod 2, A - B = linkCoboundary n hn g) ↔
      ∀ (x : Place n) (w : GWalk (netAdj n hn) x x),
        walkHolonomy (linkZ2ConfigEquiv n hn3 hn A).1 w =
          walkHolonomy (linkZ2ConfigEquiv n hn3 hn B).1 w ∧
        walkSign (linkZ2ConfigEquiv n hn3 hn A).1 w =
          walkSign (linkZ2ConfigEquiv n hn3 hn B).1 w := by
  have gen := (CleanCrystal_Z2Gauge_LoopSigns_On_E8Tree_FCC12_And_BCC12).1
    (V := Place n) (netAdj n hn) (netAdj_symm n hn) (netAdj_irr n hn) (netAdj_conn n hn)
  have h := gen.1 (linkZ2ConfigEquiv n hn3 hn A) (linkZ2ConfigEquiv n hn3 hn B)
  rw [← map_sub] at h
  have hcob : (∃ g : Place n → ZMod 2, A - B = linkCoboundary n hn g) ↔
      (∃ g : Place n → ZMod 2,
        linkZ2ConfigEquiv n hn3 hn (A - B) =
          z2GaugeCoboundary (Place n) (netAdj n hn) (netAdj_symm n hn) g) := by
    constructor
    · rintro ⟨g, hg⟩
      exact ⟨g, by rw [hg, linkZ2ConfigEquiv_coboundary n hn3 hn]⟩
    · rintro ⟨g, hg⟩
      refine ⟨g, (linkZ2ConfigEquiv n hn3 hn).injective ?_⟩
      rw [hg, linkZ2ConfigEquiv_coboundary n hn3 hn]
  exact hcob.trans h

end BridgeToCheapRebases

/-! ### 5. Collecting theorem: `loop_signs_are_complete` -/

private lemma two_le_twelve : (2 : ℕ) ≤ 12 := by decide
private lemma three_le_twelve : (3 : ℕ) ≤ 12 := by decide

/-- **Loop signs on the tower's net (`CRY-068`)**: on the tower's own 8-link periodic box
`(Place n, Link n, towerNet n hn)` (`n ≥ 2`, `[NeZero n]`):
1. Two `±1` link sign assignments `s₁, s₂ : Link n → ℤ` differ by a choice of `±1` signs at
   places (`s₁ l = σ (src l) * σ (dst l) * s₂ l`) **if and only if** they agree in product on every
   closed chain of links `LinkChain n hn x x`.
2. Two `rev`-invariant `ZMod 2` link configurations `A, B : linkZ2Config n hn` differ by a place
   coboundary `linkCoboundary n hn g` **if and only if** they agree on `chainHolonomy` and
   `chainSign` on every closed chain of links.
3. The quotient is nontrivial for every `n ≥ 2`: an explicit `rev`-invariant link assignment has
   loop sign `-1` on the 4-link plaquette `0 → e₀ → e₀ + e₁ → e₁ → 0`.
4. For `3 ≤ n` (simple-graph regime, no parallel links), `linkZ2ConfigEquiv` identifies
   `linkZ2Config n hn` with `z2ConfigSub (Place n) (netAdj n hn)` of `Attach/CheapRebases` /
   `Targets.Z2GaugeLoops`, giving the exact gauge-class cardinality `2 ^ (3 * n ^ 4 + 1)`
   (and `2 ^ 62209` on the `n = 12` box). -/
theorem loop_signs_are_complete (n : ℕ) [NeZero n] (hn : 2 ≤ n) :
    (∀ s₁ s₂ : Link n → ℤ, IsLinkSign s₁ → IsLinkSign s₂ →
      ((∃ σ : Place n → ℤ, IsPlaceSign σ ∧
        ∀ l : Link n, s₁ l = σ ((towerNet n hn).src l) * σ ((towerNet n hn).dst l) * s₂ l) ↔
        ∀ (x : Place n) (c : LinkChain n hn x x), chainSignProd s₁ c = chainSignProd s₂ c)) ∧
    (∀ A B : linkZ2Config n hn,
      ((∃ g : Place n → ZMod 2, A - B = linkCoboundary n hn g) ↔
        ∀ (x : Place n) (c : LinkChain n hn x x),
          chainHolonomy A.1 c = chainHolonomy B.1 c ∧ chainSign A.1 c = chainSign B.1 c)) ∧
    (∃ (A : linkZ2Config n hn) (c : LinkChain n hn 0 0),
      chainSign A.1 c = -1 ∧ A ∉ (linkCoboundary n hn).range) ∧
    (3 ≤ n →
      Nat.card (linkZ2Config n hn ⧸ (linkCoboundary n hn).range) = 2 ^ (3 * n ^ 4 + 1)) ∧
    (Nat.card (linkZ2Config 12 two_le_twelve ⧸ (linkCoboundary 12 two_le_twelve).range) =
      2 ^ 62209) := by
  refine ⟨fun s₁ s₂ hs₁ hs₂ => link_signs_iff s₁ s₂ hs₁ hs₂,
    fun A B => link_z2_iff A B,
    nontrivial_flux_plaquette n hn,
    fun hn3 => towerNet_gauge_class_card n hn3 hn,
    ?_⟩
  have h12 := towerNet_gauge_class_card 12 three_le_twelve two_le_twelve
  rwa [show 3 * 12 ^ 4 + 1 = 62209 by norm_num] at h12

#print axioms loop_signs_are_complete

end Reached.LoopSignsOnTheNet
