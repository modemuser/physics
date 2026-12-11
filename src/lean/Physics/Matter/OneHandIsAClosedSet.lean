import Mathlib
import Physics.Particles.ThreeAndFamilies

/-!
# One hand is a closed set

**Records:** CRY-1243
**Shows:**
- `matter_and_C1_C2_counts`: `128` matter roots (`64` in `M_+`, `64` in `M_-`), `60` `(10, 6)` roots, and `C_1`, `C_2` partition the `256` wires into two disjoint sets of `128`.
- `W_hops_preserve_C1_C2`: weak hops (`a ↦ a ± α_2` when a matter root) stay within `M_+` and `M_-` (`64` hops), hence keep `C_1` and `C_2` closed, and are non-zero on `32` left and `32` right wires of `C_1` (the weak doublets).
- `bracket_hops_preserve_C1_C2`: the `60` `(10, 6)` roots make `1920` hops among the `128` matter roots, ALL crossing `M_+ ↔ M_-` (`0` same-sign hops), so with the hand swap `L ↔ R` they map `C_1 → C_1` and `C_2 → C_2`.
- `X16_exchanges_C1_and_C2`: the walk's same-label hand swap `X_16 : (a, h) ↦ (a, !h)` maps `C_1` bijectively onto `C_2` (and `C_2` onto `C_1`), conflicting with keeping one closed set `C_1`.
**Does not show:**
- `E8Storeys.E8`, `ThreeAndFamilies.rl` (`240` E8 roots).
- Reading B matter split (`M_+`, `M_-`, `128` matter roots), weak boson roots `±α_2`, and the `60` `(10, 6)` roots of the matter `D_8` (`c_6 ∈ {-2, 2}`).
- Reading A wire classification (where `M_+`/`M_-` are replaced by the `100` matter roots of the five places).
- Dynamics / mass shells of the step using the bracket mass instead of `X_16` (see earlier stage `B2`).
**Rests on:** LeftHandedSixteenConvention
-/

namespace Physics.Matter.OneHandIsAClosedSet

open Physics.E8.Storeys
open Physics.E8.Roof (pair)
open Physics.Particles.ThreeAndFamilies (rl)

set_option maxHeartbeats 4000000

abbrev Vec8 := Fin 8 → ℤ

/-- Matter root in Reading B (`c_6` odd, `128` roots). -/
def isMatter (a : Vec8) : Bool := a 5 % 2 != 0

/-- `M_+` (`c_6 ∈ {1, -3}`, `64` roots of copies `1..4`). -/
def isMPlus (a : Vec8) : Bool := a 5 == 1 || a 5 == -3

/-- `M_- = -M_+` (`c_6 ∈ {-1, 3}`, `64` mirror roots). -/
def isMMinus (a : Vec8) : Bool := a 5 == -1 || a 5 == 3

/-- The `60` `(10, 6)` roots of the matter `D_8` (`c_6 ∈ {-2, 2}`). -/
def isTenSix (a : Vec8) : Bool := a 5 == 2 || a 5 == -2

def alpha2 : Vec8 := ![0, 1, 0, 0, 0, 0, 0, 0]
def negAlpha2 : Vec8 := ![0, -1, 0, 0, 0, 0, 0, 0]

def matterRoots : List Vec8 := rl.filter isMatter
def tenSixRoots : List Vec8 := rl.filter isTenSix

private def key8 (v : Vec8) : ℤ :=
  v 0 + 32 * (v 1 + 32 * (v 2 + 32 * (v 3 + 32 * (v 4 + 32 * (v 5 + 32 * (v 6 + 32 * v 7))))))

private def inBox15 (v : Vec8) : Prop := ∀ i : Fin 8, -15 ≤ v i ∧ v i ≤ 15

private lemma key8_inj {u v : Vec8} (hu : inBox15 u) (hv : inBox15 v) (hk : key8 u = key8 v) :
    u = v := by
  dsimp [key8] at hk
  have hu0 := hu 0; have hv0 := hv 0
  have hu1 := hu 1; have hv1 := hv 1
  have hu2 := hu 2; have hv2 := hv 2
  have hu3 := hu 3; have hv3 := hv 3
  have hu4 := hu 4; have hv4 := hv 4
  have hu5 := hu 5; have hv5 := hv 5
  have hu6 := hu 6; have hv6 := hv 6
  have hu7 := hu 7; have hv7 := hv 7
  have e0 : u 0 = v 0 := by omega
  have r1 : u 1 + 32 * (u 2 + 32 * (u 3 + 32 * (u 4 + 32 * (u 5 + 32 * (u 6 + 32 * u 7))))) =
            v 1 + 32 * (v 2 + 32 * (v 3 + 32 * (v 4 + 32 * (v 5 + 32 * (v 6 + 32 * v 7))))) := by omega
  have e1 : u 1 = v 1 := by omega
  have r2 : u 2 + 32 * (u 3 + 32 * (u 4 + 32 * (u 5 + 32 * (u 6 + 32 * u 7)))) =
            v 2 + 32 * (v 3 + 32 * (v 4 + 32 * (v 5 + 32 * (v 6 + 32 * v 7)))) := by omega
  have e2 : u 2 = v 2 := by omega
  have r3 : u 3 + 32 * (u 4 + 32 * (u 5 + 32 * (u 6 + 32 * u 7))) =
            v 3 + 32 * (v 4 + 32 * (v 5 + 32 * (v 6 + 32 * v 7))) := by omega
  have e3 : u 3 = v 3 := by omega
  have r4 : u 4 + 32 * (u 5 + 32 * (u 6 + 32 * u 7)) =
            v 4 + 32 * (v 5 + 32 * (v 6 + 32 * v 7)) := by omega
  have e4 : u 4 = v 4 := by omega
  have r5 : u 5 + 32 * (u 6 + 32 * u 7) = v 5 + 32 * (v 6 + 32 * v 7) := by omega
  have e5 : u 5 = v 5 := by omega
  have r6 : u 6 + 32 * u 7 = v 6 + 32 * v 7 := by omega
  have e6 : u 6 = v 6 := by omega
  have e7 : u 7 = v 7 := by omega
  ext i; fin_cases i <;> assumption

private inductive VecBST
  | leaf
  | node (k : ℤ) (v : Vec8) (l r : VecBST)

private def lookupBST : VecBST → ℤ → Option Vec8
  | .leaf, _ => none
  | .node k v l r, x => if x == k then some v else if x < k then lookupBST l x else lookupBST r x

private def allBST (p : ℤ → Vec8 → Bool) : VecBST → Bool
  | .leaf => true
  | .node k v l r => p k v && allBST p l && allBST p r

private lemma lookupBST_prop {p : ℤ → Vec8 → Bool} {t : VecBST}
    (ht : allBST p t = true) {x : ℤ} {v : Vec8}
    (h : lookupBST t x = some v) : p x v = true := by
  induction t with
  | leaf => simp [lookupBST] at h
  | node k w l r ihl ihr =>
    simp only [allBST, Bool.and_eq_true] at ht
    rcases ht with ⟨⟨hp, hl⟩, hr⟩
    simp only [lookupBST] at h
    split_ifs at h with h1 h2
    · cases h; exact beq_iff_eq.mp h1 ▸ hp
    · exact ihl hl h
    · exact ihr hr h

private def matterBST : VecBST :=
  (.node (33554432) ![0, 0, 0, 0, 0, 1, 0, 0] (.node (-1109493825) ![-1, -2, -2, -3, -2, -1, -1, 0] (.node (-35469232193) ![-1, -2, -2, -3, -2, -1, -1, -1] (.node (-36612213826) ![-2, -2, -3, -4, -4, -3, -2, -1] (.node (-36612246626) ![-2, -3, -3, -5, -4, -3, -2, -1] (.node (-36612247650) ![-2, -3, -4, -5, -4, -3, -2, -1] (.node (-36612280418) ![-2, -3, -4, -6, -4, -3, -2, -1] (.node (-36613328994) ![-2, -3, -4, -6, -5, -3, -2, -1] .leaf .leaf) .leaf) (.node (-36612247618) ![-2, -2, -4, -5, -4, -3, -2, -1] .leaf .leaf)) (.node (-36612246594) ![-2, -2, -3, -5, -4, -3, -2, -1] (.node (-36612246625) ![-1, -3, -3, -5, -4, -3, -2, -1] .leaf .leaf) (.node (-36612246593) ![-1, -2, -3, -5, -4, -3, -2, -1] .leaf .leaf))) (.node (-36611165249) ![-1, -2, -3, -4, -3, -3, -2, -1] (.node (-36612212801) ![-1, -2, -2, -4, -4, -3, -2, -1] (.node (-36612213825) ![-1, -2, -3, -4, -4, -3, -2, -1] .leaf .leaf) (.node (-36611165250) ![-2, -2, -3, -4, -3, -3, -2, -1] .leaf .leaf)) (.node (-36611131457) ![-1, -2, -2, -3, -3, -3, -2, -1] (.node (-36611164225) ![-1, -2, -2, -4, -3, -3, -2, -1] .leaf .leaf) (.node (-36611131425) ![-1, -1, -2, -3, -3, -3, -2, -1] .leaf .leaf)))) (.node (-35468117025) ![-1, -1, -1, -1, -1, -1, -1, -1] (.node (-35469198368) ![0, -1, -1, -2, -2, -1, -1, -1] (.node (-35469199393) ![-1, -1, -2, -2, -2, -1, -1, -1] (.node (-35469232161) ![-1, -1, -2, -3, -2, -1, -1, -1] .leaf .leaf) (.node (-35469198369) ![-1, -1, -1, -2, -2, -1, -1, -1] .leaf .leaf)) (.node (-35468149793) ![-1, -1, -1, -2, -1, -1, -1, -1] (.node (-35468150817) ![-1, -1, -2, -2, -1, -1, -1, -1] .leaf .leaf) (.node (-35468149792) ![0, -1, -1, -2, -1, -1, -1, -1] .leaf .leaf))) (.node (-35468116000) ![0, -1, 0, -1, -1, -1, -1, -1] (.node (-35468116993) ![-1, 0, -1, -1, -1, -1, -1, -1] (.node (-35468117024) ![0, -1, -1, -1, -1, -1, -1, -1] .leaf .leaf) (.node (-35468116992) ![0, 0, -1, -1, -1, -1, -1, -1] .leaf .leaf)) (.node (-35468083200) ![0, 0, 0, 0, -1, -1, -1, -1] (.node (-35468115968) ![0, 0, 0, -1, -1, -1, -1, -1] .leaf .leaf) (.node (-35467034624) ![0, 0, 0, 0, 0, -1, -1, -1] .leaf .leaf))))) (.node (-35752001) ![-1, -2, -2, -3, -2, -1, 0, 0] (.node (-1108378657) ![-1, -1, -1, -1, -1, -1, -1, 0] (.node (-1109460000) ![0, -1, -1, -2, -2, -1, -1, 0] (.node (-1109461025) ![-1, -1, -2, -2, -2, -1, -1, 0] (.node (-1109493793) ![-1, -1, -2, -3, -2, -1, -1, 0] .leaf .leaf) (.node (-1109460001) ![-1, -1, -1, -2, -2, -1, -1, 0] .leaf .leaf)) (.node (-1108411425) ![-1, -1, -1, -2, -1, -1, -1, 0] (.node (-1108412449) ![-1, -1, -2, -2, -1, -1, -1, 0] .leaf .leaf) (.node (-1108411424) ![0, -1, -1, -2, -1, -1, -1, 0] .leaf .leaf))) (.node (-1108377632) ![0, -1, 0, -1, -1, -1, -1, 0] (.node (-1108378625) ![-1, 0, -1, -1, -1, -1, -1, 0] (.node (-1108378656) ![0, -1, -1, -1, -1, -1, -1, 0] .leaf .leaf) (.node (-1108378624) ![0, 0, -1, -1, -1, -1, -1, 0] .leaf .leaf)) (.node (-1108344832) ![0, 0, 0, 0, -1, -1, -1, 0] (.node (-1108377600) ![0, 0, 0, -1, -1, -1, -1, 0] .leaf .leaf) (.node (-1107296256) ![0, 0, 0, 0, 0, -1, -1, 0] .leaf .leaf)))) (.node (-34636833) ![-1, -1, -1, -1, -1, -1, 0, 0] (.node (-35718176) ![0, -1, -1, -2, -2, -1, 0, 0] (.node (-35719201) ![-1, -1, -2, -2, -2, -1, 0, 0] (.node (-35751969) ![-1, -1, -2, -3, -2, -1, 0, 0] .leaf .leaf) (.node (-35718177) ![-1, -1, -1, -2, -2, -1, 0, 0] .leaf .leaf)) (.node (-34669601) ![-1, -1, -1, -2, -1, -1, 0, 0] (.node (-34670625) ![-1, -1, -2, -2, -1, -1, 0, 0] .leaf .leaf) (.node (-34669600) ![0, -1, -1, -2, -1, -1, 0, 0] .leaf .leaf))) (.node (-34635808) ![0, -1, 0, -1, -1, -1, 0, 0] (.node (-34636801) ![-1, 0, -1, -1, -1, -1, 0, 0] (.node (-34636832) ![0, -1, -1, -1, -1, -1, 0, 0] .leaf .leaf) (.node (-34636800) ![0, 0, -1, -1, -1, -1, 0, 0] .leaf .leaf)) (.node (-34603008) ![0, 0, 0, 0, -1, -1, 0, 0] (.node (-34635776) ![0, 0, 0, -1, -1, -1, 0, 0] .leaf .leaf) (.node (-33554432) ![0, 0, 0, 0, 0, -1, 0, 0] .leaf .leaf)))))) (.node (35467034624) ![0, 0, 0, 0, 0, 1, 1, 1] (.node (1107296256) ![0, 0, 0, 0, 0, 1, 1, 0] (.node (34669600) ![0, 1, 1, 2, 1, 1, 0, 0] (.node (34636800) ![0, 0, 1, 1, 1, 1, 0, 0] (.node (34635776) ![0, 0, 0, 1, 1, 1, 0, 0] (.node (34603008) ![0, 0, 0, 0, 1, 1, 0, 0] .leaf .leaf) (.node (34635808) ![0, 1, 0, 1, 1, 1, 0, 0] .leaf .leaf)) (.node (34636832) ![0, 1, 1, 1, 1, 1, 0, 0] (.node (34636801) ![1, 0, 1, 1, 1, 1, 0, 0] .leaf .leaf) (.node (34636833) ![1, 1, 1, 1, 1, 1, 0, 0] .leaf .leaf))) (.node (35718177) ![1, 1, 1, 2, 2, 1, 0, 0] (.node (34670625) ![1, 1, 2, 2, 1, 1, 0, 0] (.node (34669601) ![1, 1, 1, 2, 1, 1, 0, 0] .leaf .leaf) (.node (35718176) ![0, 1, 1, 2, 2, 1, 0, 0] .leaf .leaf)) (.node (35751969) ![1, 1, 2, 3, 2, 1, 0, 0] (.node (35719201) ![1, 1, 2, 2, 2, 1, 0, 0] .leaf .leaf) (.node (35752001) ![1, 2, 2, 3, 2, 1, 0, 0] .leaf .leaf)))) (.node (1108411424) ![0, 1, 1, 2, 1, 1, 1, 0] (.node (1108378624) ![0, 0, 1, 1, 1, 1, 1, 0] (.node (1108377600) ![0, 0, 0, 1, 1, 1, 1, 0] (.node (1108344832) ![0, 0, 0, 0, 1, 1, 1, 0] .leaf .leaf) (.node (1108377632) ![0, 1, 0, 1, 1, 1, 1, 0] .leaf .leaf)) (.node (1108378656) ![0, 1, 1, 1, 1, 1, 1, 0] (.node (1108378625) ![1, 0, 1, 1, 1, 1, 1, 0] .leaf .leaf) (.node (1108378657) ![1, 1, 1, 1, 1, 1, 1, 0] .leaf .leaf))) (.node (1109460001) ![1, 1, 1, 2, 2, 1, 1, 0] (.node (1108412449) ![1, 1, 2, 2, 1, 1, 1, 0] (.node (1108411425) ![1, 1, 1, 2, 1, 1, 1, 0] .leaf .leaf) (.node (1109460000) ![0, 1, 1, 2, 2, 1, 1, 0] .leaf .leaf)) (.node (1109493793) ![1, 1, 2, 3, 2, 1, 1, 0] (.node (1109461025) ![1, 1, 2, 2, 2, 1, 1, 0] .leaf .leaf) (.node (1109493825) ![1, 2, 2, 3, 2, 1, 1, 0] .leaf .leaf))))) (.node (36611131425) ![1, 1, 2, 3, 3, 3, 2, 1] (.node (35468149792) ![0, 1, 1, 2, 1, 1, 1, 1] (.node (35468116992) ![0, 0, 1, 1, 1, 1, 1, 1] (.node (35468115968) ![0, 0, 0, 1, 1, 1, 1, 1] (.node (35468083200) ![0, 0, 0, 0, 1, 1, 1, 1] .leaf .leaf) (.node (35468116000) ![0, 1, 0, 1, 1, 1, 1, 1] .leaf .leaf)) (.node (35468117024) ![0, 1, 1, 1, 1, 1, 1, 1] (.node (35468116993) ![1, 0, 1, 1, 1, 1, 1, 1] .leaf .leaf) (.node (35468117025) ![1, 1, 1, 1, 1, 1, 1, 1] .leaf .leaf))) (.node (35469198369) ![1, 1, 1, 2, 2, 1, 1, 1] (.node (35468150817) ![1, 1, 2, 2, 1, 1, 1, 1] (.node (35468149793) ![1, 1, 1, 2, 1, 1, 1, 1] .leaf .leaf) (.node (35469198368) ![0, 1, 1, 2, 2, 1, 1, 1] .leaf .leaf)) (.node (35469232161) ![1, 1, 2, 3, 2, 1, 1, 1] (.node (35469199393) ![1, 1, 2, 2, 2, 1, 1, 1] .leaf .leaf) (.node (35469232193) ![1, 2, 2, 3, 2, 1, 1, 1] .leaf .leaf)))) (.node (36612246593) ![1, 2, 3, 5, 4, 3, 2, 1] (.node (36611165250) ![2, 2, 3, 4, 3, 3, 2, 1] (.node (36611164225) ![1, 2, 2, 4, 3, 3, 2, 1] (.node (36611131457) ![1, 2, 2, 3, 3, 3, 2, 1] .leaf .leaf) (.node (36611165249) ![1, 2, 3, 4, 3, 3, 2, 1] .leaf .leaf)) (.node (36612213825) ![1, 2, 3, 4, 4, 3, 2, 1] (.node (36612212801) ![1, 2, 2, 4, 4, 3, 2, 1] .leaf .leaf) (.node (36612213826) ![2, 2, 3, 4, 4, 3, 2, 1] .leaf .leaf))) (.node (36612247618) ![2, 2, 4, 5, 4, 3, 2, 1] (.node (36612246625) ![1, 3, 3, 5, 4, 3, 2, 1] (.node (36612246594) ![2, 2, 3, 5, 4, 3, 2, 1] .leaf .leaf) (.node (36612246626) ![2, 3, 3, 5, 4, 3, 2, 1] .leaf .leaf)) (.node (36612280418) ![2, 3, 4, 6, 4, 3, 2, 1] (.node (36612247650) ![2, 3, 4, 5, 4, 3, 2, 1] .leaf .leaf) (.node (36613328994) ![2, 3, 4, 6, 5, 3, 2, 1] .leaf .leaf)))))))

private lemma matterBST_ok :
    allBST (fun k v => (k == key8 v) && rl.contains v && isMatter v &&
      (List.finRange 8).all fun i => decide (-7 ≤ v i ∧ v i ≤ 7)) matterBST = true := by
  decide +kernel

private lemma matterRoots_in_bst :
    (matterRoots.all fun a => (lookupBST matterBST (key8 a)).isSome) = true := by
  decide +kernel

private lemma rl_coords_bounded :
    (rl.all fun v => (List.finRange 8).all fun i => decide (-7 ≤ v i ∧ v i ≤ 7)) = true := by
  decide +kernel

private lemma tenSix_c6 :
    (tenSixRoots.all fun h => decide (h 5 = 2 ∨ h 5 = -2)) = true := by
  decide +kernel

private lemma matter_c6 :
    (matterRoots.all fun a => isMPlus a || isMMinus a) = true := by
  decide +kernel

private lemma rl_c6_bounds :
    (rl.all fun v => decide (∀ i : Fin 8, -7 ≤ v i ∧ v i ≤ 7) &&
      (!isMatter v || isMPlus v || isMMinus v)) = true := by
  decide +kernel

private lemma mem_matter_eq_bst (b : Vec8) (hb : inBox15 b) :
    (rl.contains b && isMatter b) = (lookupBST matterBST (key8 b)).isSome := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro h
    simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at h
    have hm : b ∈ matterRoots := List.mem_filter.mpr h
    exact List.all_eq_true.mp matterRoots_in_bst b hm
  · intro h
    cases hopt : lookupBST matterBST (key8 b) with
    | none => simp [hopt] at h
    | some v =>
      have hp := lookupBST_prop matterBST_ok hopt
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_finRange,
        decide_eq_true_eq] at hp
      rcases hp with ⟨⟨⟨hk, hrl⟩, hmat⟩, hv⟩
      have hv15 : inBox15 v := fun i => ⟨by linarith [(hv i (by trivial)).1], by linarith [(hv i (by trivial)).2]⟩
      have heq := key8_inj hb hv15 hk
      subst heq
      rw [hrl, hmat]
      rfl

private lemma filter_congr_mem {α : Type*} {l : List α} {p q : α → Bool}
    (h : ∀ x ∈ l, p x = q x) : l.filter p = l.filter q := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filter_cons]
    have hx := h x (by simp)
    rw [hx, ih (fun y hy => h y (by simp [hy]))]

private lemma filterMap_congr_mem {α β : Type*} {l : List α} {f g : α → Option β}
    (h : ∀ x ∈ l, f x = g x) : l.filterMap f = l.filterMap g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filterMap_cons]
    rw [h x (by simp)]
    cases g x <;> simp [ih (fun y hy => h y (by simp [hy]))]

private lemma flatMap_congr_mem {α β : Type*} {l : List α} {f g : α → List β}
    (h : ∀ x ∈ l, f x = g x) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons]
    rw [h x (by simp), ih (fun y hy => h y (by simp [hy]))]

private lemma mem_rl_bounded {v : Vec8} (hv : v ∈ rl) : ∀ i : Fin 8, -7 ≤ v i ∧ v i ≤ 7 := by
  have h1 := List.all_eq_true.mp rl_coords_bounded v hv
  intro i
  exact decide_eq_true_eq.mp (List.all_eq_true.mp h1 i (List.mem_finRange i))

private lemma add_inBox15 {a h : Vec8} (ha : a ∈ rl) (hh : h ∈ rl) : inBox15 (a + h) := by
  intro i
  have ha' := mem_rl_bounded ha i
  have hh' := mem_rl_bounded hh i
  change -15 ≤ a i + h i ∧ a i + h i ≤ 15
  omega

/-- Wire `(a, hand)` with `hand = true` for `L`, `false` for `R`. -/
abbrev Wire := Vec8 × Bool

def allWires : List Wire :=
  matterRoots.flatMap fun a => [(a, true), (a, false)]

def inC1 (w : Wire) : Bool :=
  if w.2 then isMPlus w.1 else isMMinus w.1

def inC2 (w : Wire) : Bool :=
  if w.2 then isMMinus w.1 else isMPlus w.1

def X16Wire (w : Wire) : Wire := (w.1, !w.2)

theorem matter_and_C1_C2_counts :
    matterRoots.length = 128 ∧
    (matterRoots.filter isMPlus).length = 64 ∧
    (matterRoots.filter isMMinus).length = 64 ∧
    tenSixRoots.length = 60 ∧
    allWires.length = 256 ∧
    (allWires.filter inC1).length = 128 ∧
    (allWires.filter inC2).length = 128 ∧
    (allWires.all fun w => inC1 w != inC2 w) = true ∧
    (matterRoots.all fun a => isMPlus a != isMMinus a) = true := by
  decide +kernel

private lemma wHop_cond_eq (a b : Vec8) (ha : a ∈ matterRoots) (hb5 : b 5 = a 5)
    (hb15 : inBox15 b) :
    rl.contains b = (lookupBST matterBST (key8 b)).isSome := by
  have hmatA : isMatter a = true := (List.mem_filter.mp ha).2
  have hmatB : isMatter b = true := by simpa [isMatter, hb5] using hmatA
  have h := mem_matter_eq_bst b hb15
  simpa [hmatB] using h

private lemma wHop_inBox {a s : Vec8} (ha : a ∈ rl) (hs : ∀ i : Fin 8, -1 ≤ s i ∧ s i ≤ 1) :
    inBox15 (a + s) := by
  intro i
  have ha' := mem_rl_bounded ha i
  have hs' := hs i
  change -15 ≤ a i + s i ∧ a i + s i ≤ 15
  omega

theorem W_hops_preserve_C1_C2 :
    let wHops := matterRoots.flatMap fun a =>
      [a + alpha2, a + negAlpha2].filter fun b => rl.contains b && isMatter b
    wHops.length = 64 ∧
    (matterRoots.all fun a =>
      [a + alpha2, a + negAlpha2].all fun b =>
        !(rl.contains b && isMatter b) || (isMPlus a == isMPlus b && isMMinus a == isMMinus b)) = true ∧
    (allWires.filter fun w =>
      inC1 w && w.2 && [w.1 + alpha2, w.1 + negAlpha2].any fun b => rl.contains b).length = 32 ∧
    (allWires.filter fun w =>
      inC1 w && !w.2 && [w.1 + alpha2, w.1 + negAlpha2].any fun b => rl.contains b).length = 32 := by
  have ha2 : ∀ i : Fin 8, -1 ≤ alpha2 i ∧ alpha2 i ≤ 1 := by intro i; fin_cases i <;> decide
  have hna2 : ∀ i : Fin 8, -1 ≤ negAlpha2 i ∧ negAlpha2 i ≤ 1 := by intro i; fin_cases i <;> decide
  have h1 : (matterRoots.flatMap fun a =>
      [a + alpha2, a + negAlpha2].filter fun b => rl.contains b && isMatter b).length = 64 := by
    have heq : (matterRoots.flatMap fun a =>
        [a + alpha2, a + negAlpha2].filter fun b => rl.contains b && isMatter b) =
        (matterRoots.flatMap fun a =>
        [a + alpha2, a + negAlpha2].filter fun b => (lookupBST matterBST (key8 b)).isSome) := by
      refine flatMap_congr_mem fun a ha => ?_
      have harl : a ∈ rl := (List.mem_filter.mp ha).1
      refine filter_congr_mem fun b hb => ?_
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb
      rcases hb with rfl | rfl
      · exact mem_matter_eq_bst _ (wHop_inBox harl ha2)
      · exact mem_matter_eq_bst _ (wHop_inBox harl hna2)
    rw [heq]
    decide +kernel
  have h2 : (matterRoots.all fun a =>
      [a + alpha2, a + negAlpha2].all fun b =>
        !(rl.contains b && isMatter b) || (isMPlus a == isMPlus b && isMMinus a == isMMinus b)) = true := by
    rw [List.all_eq_true]
    intro a ha
    rw [List.all_eq_true]
    intro b hb
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, beq_iff_eq]
    have hb5 : b 5 = a 5 := by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb
      rcases hb with rfl | rfl <;> change a 5 + _ = a 5 <;> simp [alpha2, negAlpha2]
    right
    exact ⟨by simp [isMPlus, hb5], by simp [isMMinus, hb5]⟩
  have heqW : ∀ w ∈ allWires,
      ([w.1 + alpha2, w.1 + negAlpha2].any fun b => rl.contains b) =
      ([w.1 + alpha2, w.1 + negAlpha2].any fun b => (lookupBST matterBST (key8 b)).isSome) := by
    intro w hw
    simp only [allWires, List.mem_flatMap, List.mem_cons, List.mem_nil_iff, or_false] at hw
    rcases hw with ⟨a, ha, rfl | rfl⟩ <;>
    · have harl : a ∈ rl := (List.mem_filter.mp ha).1
      have h1a : rl.contains (a + alpha2) = (lookupBST matterBST (key8 (a + alpha2))).isSome :=
        wHop_cond_eq a (a + alpha2) ha (by change a 5 + alpha2 5 = a 5; simp [alpha2]) (wHop_inBox harl ha2)
      have h2a : rl.contains (a + negAlpha2) = (lookupBST matterBST (key8 (a + negAlpha2))).isSome :=
        wHop_cond_eq a (a + negAlpha2) ha (by change a 5 + negAlpha2 5 = a 5; simp [negAlpha2]) (wHop_inBox harl hna2)
      simp only [List.any_cons, List.any_nil, Bool.or_false]
      rw [h1a, h2a]
  have h3 : (allWires.filter fun w =>
      inC1 w && w.2 && [w.1 + alpha2, w.1 + negAlpha2].any fun b => rl.contains b).length = 32 := by
    rw [filter_congr_mem fun w hw => by rw [heqW w hw]]
    decide +kernel
  have h4 : (allWires.filter fun w =>
      inC1 w && !w.2 && [w.1 + alpha2, w.1 + negAlpha2].any fun b => rl.contains b).length = 32 := by
    rw [filter_congr_mem fun w hw => by rw [heqW w hw]]
    decide +kernel
  exact ⟨h1, h2, h3, h4⟩

private lemma c6_flip {a h : Vec8} (ha : a ∈ matterRoots) (hh : h ∈ tenSixRoots)
    (hb : rl.contains (a + h) = true) (hmat : isMatter (a + h) = true) :
    isMPlus a = isMMinus (a + h) ∧ isMMinus a = isMPlus (a + h) := by
  have ha' := List.all_eq_true.mp matter_c6 a ha
  have hh' := decide_eq_true_eq.mp (List.all_eq_true.mp tenSix_c6 h hh)
  have hbrl : a + h ∈ rl := List.contains_iff_mem.mp hb
  have hb' := List.all_eq_true.mp rl_c6_bounds (a + h) hbrl
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at ha' hb'
  have hb2 : isMPlus (a + h) = true ∨ isMMinus (a + h) = true := by
    rcases hb'.2 with (hnot | hpm) | hpm
    · exact False.elim (by rw [hmat] at hnot; cases hnot)
    · exact Or.inl hpm
    · exact Or.inr hpm
  have hc5 : (a + h) 5 = a 5 + h 5 := rfl
  simp only [isMPlus, isMMinus, Bool.or_eq_true, beq_iff_eq] at ha' hb2 ⊢
  constructor <;> apply Bool.eq_iff_iff.mpr <;> simp only [Bool.or_eq_true, beq_iff_eq] <;> omega

theorem bracket_hops_preserve_C1_C2 :
    let bHops := matterRoots.flatMap fun a =>
      tenSixRoots.filterMap fun h =>
        let b := a + h
        if rl.contains b && isMatter b then some (a, b) else none
    bHops.length = 1920 ∧
    (bHops.all fun (a, b) => isMPlus a == isMMinus b && isMMinus a == isMPlus b) = true ∧
    (allWires.all fun w =>
      tenSixRoots.all fun h =>
        let b := w.1 + h
        !(rl.contains b && isMatter b) ||
          (inC1 w == inC1 (b, !w.2) && inC2 w == inC2 (b, !w.2))) = true := by
  have hbHops_eq : (matterRoots.flatMap fun a =>
      tenSixRoots.filterMap fun h =>
        let b := a + h
        if rl.contains b && isMatter b then some (a, b) else none) =
      (matterRoots.flatMap fun a =>
      tenSixRoots.filterMap fun h =>
        let b := a + h
        if (lookupBST matterBST (key8 b)).isSome then some (a, b) else none) := by
    refine flatMap_congr_mem fun a ha => ?_
    have harl : a ∈ rl := (List.mem_filter.mp ha).1
    refine filterMap_congr_mem fun h hh => ?_
    have hhrl : h ∈ rl := (List.mem_filter.mp hh).1
    dsimp only
    rw [mem_matter_eq_bst (a + h) (add_inBox15 harl hhrl)]
  have hlen : (matterRoots.flatMap fun a =>
      tenSixRoots.filterMap fun h =>
        let b := a + h
        if rl.contains b && isMatter b then some (a, b) else none).length = 1920 := by
    rw [hbHops_eq]
    decide +kernel
  have hall1 : ((matterRoots.flatMap fun a =>
      tenSixRoots.filterMap fun h =>
        let b := a + h
        if rl.contains b && isMatter b then some (a, b) else none).all fun (a, b) =>
      isMPlus a == isMMinus b && isMMinus a == isMPlus b) = true := by
    rw [List.all_eq_true]
    intro p hp
    simp only [List.mem_flatMap, List.mem_filterMap] at hp
    rcases hp with ⟨a, ha, h, hh, hif⟩
    split_ifs at hif with hcond
    cases hif
    simp only [Bool.and_eq_true] at hcond
    have hf := c6_flip ha hh hcond.1 hcond.2
    simp [hf.1, hf.2]
  have hall2 : (allWires.all fun w =>
      tenSixRoots.all fun h =>
        let b := w.1 + h
        !(rl.contains b && isMatter b) ||
          (inC1 w == inC1 (b, !w.2) && inC2 w == inC2 (b, !w.2))) = true := by
    rw [List.all_eq_true]
    intro w hw
    rw [List.all_eq_true]
    intro h hh
    simp only [allWires, List.mem_flatMap, List.mem_cons, List.mem_nil_iff, or_false] at hw
    rcases hw with ⟨a, ha, rfl | rfl⟩ <;>
    · dsimp only
      cases hc1 : rl.contains (a + h) <;> cases hc2 : isMatter (a + h)
      · simp
      · simp
      · simp
      · have hf := c6_flip ha hh hc1 hc2
        simp [inC1, inC2, hf.1, hf.2]
  exact ⟨hlen, hall1, hall2⟩

theorem X16_exchanges_C1_and_C2 (w : Wire) (hw : w ∈ allWires) :
    (inC1 w = true ↔ inC2 (X16Wire w) = true) ∧
    (inC2 w = true ↔ inC1 (X16Wire w) = true) ∧
    X16Wire (X16Wire w) = w := by
  have hall : (allWires.all fun u =>
      decide ((inC1 u = true ↔ inC2 (X16Wire u) = true) ∧
              (inC2 u = true ↔ inC1 (X16Wire u) = true) ∧
              X16Wire (X16Wire u) = u)) = true := by
    decide +kernel
  exact decide_eq_true_iff.mp (List.all_eq_true.mp hall w hw)

end Physics.Matter.OneHandIsAClosedSet

#print axioms Physics.Matter.OneHandIsAClosedSet.matter_and_C1_C2_counts
#print axioms Physics.Matter.OneHandIsAClosedSet.W_hops_preserve_C1_C2
#print axioms Physics.Matter.OneHandIsAClosedSet.bracket_hops_preserve_C1_C2
#print axioms Physics.Matter.OneHandIsAClosedSet.X16_exchanges_C1_and_C2
