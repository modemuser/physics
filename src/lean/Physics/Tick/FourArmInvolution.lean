import Physics.Tick.HopAndDay
import Physics.Counts.Chi

/-!
# The four-arm map is an involution

**Records:** CRY-889
**Shows:**
- Shown (exact integer algebra over `ℤ` plus `decide +kernel` over the 56-root neighbour list of `chiRoot` and Weyl-orbit transport to all 240 roots; no `sorry`, no axiom, no `native_decide`).**
- §1 **Pairing & mirror lemmas**: `mirrorR_invol` and `mirrorR_comm` (stack mirrors in orthogonal roots commute, and each root mirror is an involution on `Fin 9 → ℤ`); `pair_eq_two_iff` and `pair_eq_neg_two_iff` (for E8 roots, `pair r h = 2 ↔ r = h` and `pair r h = -2 ↔ r = -h`).
- §2 **The four-arm map `F`**:
- `fourArmMap_ofPair`, `wOf_fourArmMap`, `frameOf_fourArmMap`: for any `FourArmStar h a1 a2 a3 a4`, `F` sends `ofPair x n` to `ofPair (x - pair x a1 • a1 - pair x a2 • a2 - pair x a3 • a3 - pair x a4 • a4) (n + 2 * pair x h)`.
- `fourArmMap_swap12`, `fourArmMap_swap23`, `fourArmMap_swap34`: `F` is invariant under permuting the four arms.
**Does not show:**
- E8 in Bourbaki node order (`E8Storeys.E8`), its certified `240` roots `rl := rootList P8`, and its affine extension `C9 = CartanMatrix.E 9` (`ofPair α n = α + n • delta`).
- A four-arm star `FourArmStar h a1 a2 a3 a4` around a root `h`: roots `h, a1, a2, a3, a4` of E8 with `(2 : ℤ) • h + a1 + a2 + a3 + a4 = 0`, `pair h a_i = -1`, and `pair a_i a_j = 0` (`i ≠ j`).
- The four-arm map `fourArmMap a1 a2 a3 a4` (`F`): the four stack mirrors `mirrorR (ofPair a_i 1)` applied in turn, each taken one frame up.
- Any dynamical or physical reading of frames, days, or places.
**Rests on:** none (mathematics only)
-/

namespace Physics.Tick.FourArmInvolution

open Matrix
open Physics.E8.Storeys
open Physics.E8.Ground
open Physics.E8.Roof (pair)
open Physics.Stack.Nine
open Physics.Tick.HopAndDay

/-- The `240` certified roots of E8 as a list (`E8Storeys.rootList P8`). -/
abbrev rl : List (Fin 8 → ℤ) := rootList (k := 8) P8

theorem mem_rl {v : Fin 8 → ℤ} : IsRoot E8 v ↔ v ∈ rl := cert8.mem_rootList

theorem rl_nodup : rl.Nodup := cert8.nodup_rootList

/-! ## §1 Pairing and stack-mirror lemmas -/

theorem pair_neg_left (a b : Fin 8 → ℤ) : pair (-a) b = -pair a b := by
  simp [pair, neg_dotProduct]

theorem pair_neg_right (a b : Fin 8 → ℤ) : pair a (-b) = -pair a b := by
  simp [pair, Matrix.mulVec_neg, dotProduct_neg]

theorem pair_zero_left (b : Fin 8 → ℤ) : pair 0 b = 0 := by
  simp [pair]

theorem pair_zero_right (a : Fin 8 → ℤ) : pair a 0 = 0 := by
  simp [pair]

/-- Two E8 roots pair to `2` if and only if they are equal. -/
theorem pair_eq_two_iff {r h : Fin 8 → ℤ} (hr : IsRoot E8 r) (hh : IsRoot E8 h) :
    pair r h = 2 ↔ r = h := by
  constructor
  · intro hp
    have hsub : pair (r - h) (r - h) = 0 := by
      rw [pair_sub_left, pair_sub_right, pair_sub_right, pair_comm h r,
        root_norm_two r hr, root_norm_two h hh, hp]
      ring
    exact sub_eq_zero.1 ((pair_eq_zero_iff (r - h)).1 hsub)
  · rintro rfl
    exact root_norm_two r hr

/-- Two E8 roots pair to `-2` if and only if they are opposite. -/
theorem pair_eq_neg_two_iff {r h : Fin 8 → ℤ} (hr : IsRoot E8 r) (hh : IsRoot E8 h) :
    pair r h = -2 ↔ r = -h := by
  have hneg : IsRoot E8 (-h) := hh.neg cert8.diag
  have hp : pair r h = -2 ↔ pair r (-h) = 2 := by
    rw [pair_neg_right]
    omega
  rw [hp, pair_eq_two_iff hr hneg]

/-- Any stack mirror in a vector of E8-square `2` is an involution on `Fin 9 → ℤ`. -/
theorem mirrorR_invol (a : Fin 8 → ℤ) (ha : pair a a = 2) (m : ℤ) (v : Fin 9 → ℤ) :
    mirrorR (ofPair a m) (mirrorR (ofPair a m) v) = v := by
  rw [← ofPair_wOf v, mirror_ofPair, mirror_ofPair]
  have hpa : pair (wOf v - pair (wOf v) a • a) a = -pair (wOf v) a := by
    rw [pair_sub_left, pair_smul_left, ha]
    ring
  rw [hpa]
  congr 1
  · rw [neg_smul, sub_neg_eq_add, sub_add_cancel]
  · ring

/-- Stack mirrors in orthogonal E8 vectors commute on `Fin 9 → ℤ`. -/
theorem mirrorR_comm (a b : Fin 8 → ℤ) (hab : pair a b = 0) (m₁ m₂ : ℤ) (v : Fin 9 → ℤ) :
    mirrorR (ofPair a m₁) (mirrorR (ofPair b m₂) v) =
      mirrorR (ofPair b m₂) (mirrorR (ofPair a m₁) v) := by
  rw [← ofPair_wOf v, mirror_ofPair, mirror_ofPair, mirror_ofPair, mirror_ofPair]
  have hba : pair b a = 0 := by rw [pair_comm, hab]
  have h1 : pair (wOf v - pair (wOf v) b • b) a = pair (wOf v) a := by
    rw [pair_sub_left, pair_smul_left, hba]
    ring
  have h2 : pair (wOf v - pair (wOf v) a • a) b = pair (wOf v) b := by
    rw [pair_sub_left, pair_smul_left, hab]
    ring
  rw [h1, h2]
  congr 1
  · exact sub_right_comm _ _ _
  · ring

/-! ## §2 Four-arm stars and the four-arm map `F` -/

/-- A four-arm star around `h` in E8: `h` and `a1, a2, a3, a4` are roots of E8,
`2 • h + a1 + a2 + a3 + a4 = 0`, each arm meets `h` (`pair h a_i = -1`), and the four arms are
mutually orthogonal (`pair a_i a_j = 0` for `i ≠ j`). -/
structure FourArmStar (h a1 a2 a3 a4 : Fin 8 → ℤ) : Prop where
  h_root : IsRoot E8 h
  a1_root : IsRoot E8 a1
  a2_root : IsRoot E8 a2
  a3_root : IsRoot E8 a3
  a4_root : IsRoot E8 a4
  hub : (2 : ℤ) • h + a1 + a2 + a3 + a4 = 0
  p1 : pair h a1 = -1
  p2 : pair h a2 = -1
  p3 : pair h a3 = -1
  p4 : pair h a4 = -1
  o12 : pair a1 a2 = 0
  o13 : pair a1 a3 = 0
  o14 : pair a1 a4 = 0
  o23 : pair a2 a3 = 0
  o24 : pair a2 a4 = 0
  o34 : pair a3 a4 = 0

/-- The opposite star `(-h; -a1, -a2, -a3, -a4)` of a four-arm star. -/
theorem FourArmStar.neg {h a1 a2 a3 a4 : Fin 8 → ℤ} (S : FourArmStar h a1 a2 a3 a4) :
    FourArmStar (-h) (-a1) (-a2) (-a3) (-a4) where
  h_root := S.h_root.neg cert8.diag
  a1_root := S.a1_root.neg cert8.diag
  a2_root := S.a2_root.neg cert8.diag
  a3_root := S.a3_root.neg cert8.diag
  a4_root := S.a4_root.neg cert8.diag
  hub := by
    have h0 := S.hub
    rw [smul_neg]
    calc -((2 : ℤ) • h) + -a1 + -a2 + -a3 + -a4
        = -((2 : ℤ) • h + a1 + a2 + a3 + a4) := by abel
      _ = -0 := by rw [h0]
      _ = 0 := neg_zero
  p1 := by rw [pair_neg_left, pair_neg_right, neg_neg]; exact S.p1
  p2 := by rw [pair_neg_left, pair_neg_right, neg_neg]; exact S.p2
  p3 := by rw [pair_neg_left, pair_neg_right, neg_neg]; exact S.p3
  p4 := by rw [pair_neg_left, pair_neg_right, neg_neg]; exact S.p4
  o12 := by rw [pair_neg_left, pair_neg_right, neg_neg]; exact S.o12
  o13 := by rw [pair_neg_left, pair_neg_right, neg_neg]; exact S.o13
  o14 := by rw [pair_neg_left, pair_neg_right, neg_neg]; exact S.o14
  o23 := by rw [pair_neg_left, pair_neg_right, neg_neg]; exact S.o23
  o24 := by rw [pair_neg_left, pair_neg_right, neg_neg]; exact S.o24
  o34 := by rw [pair_neg_left, pair_neg_right, neg_neg]; exact S.o34

theorem FourArmStar.swap12 {h a1 a2 a3 a4 : Fin 8 → ℤ} (S : FourArmStar h a1 a2 a3 a4) :
    FourArmStar h a2 a1 a3 a4 where
  h_root := S.h_root
  a1_root := S.a2_root
  a2_root := S.a1_root
  a3_root := S.a3_root
  a4_root := S.a4_root
  hub := by rw [← S.hub]; abel
  p1 := S.p2
  p2 := S.p1
  p3 := S.p3
  p4 := S.p4
  o12 := by rw [pair_comm]; exact S.o12
  o13 := S.o23
  o14 := S.o24
  o23 := S.o13
  o24 := S.o14
  o34 := S.o34

theorem FourArmStar.swap23 {h a1 a2 a3 a4 : Fin 8 → ℤ} (S : FourArmStar h a1 a2 a3 a4) :
    FourArmStar h a1 a3 a2 a4 where
  h_root := S.h_root
  a1_root := S.a1_root
  a2_root := S.a3_root
  a3_root := S.a2_root
  a4_root := S.a4_root
  hub := by rw [← S.hub]; abel
  p1 := S.p1
  p2 := S.p3
  p3 := S.p2
  p4 := S.p4
  o12 := S.o13
  o13 := S.o12
  o14 := S.o14
  o23 := by rw [pair_comm]; exact S.o23
  o24 := S.o34
  o34 := S.o24

theorem FourArmStar.swap34 {h a1 a2 a3 a4 : Fin 8 → ℤ} (S : FourArmStar h a1 a2 a3 a4) :
    FourArmStar h a1 a2 a4 a3 where
  h_root := S.h_root
  a1_root := S.a1_root
  a2_root := S.a2_root
  a3_root := S.a4_root
  a4_root := S.a3_root
  hub := by rw [← S.hub]; abel
  p1 := S.p1
  p2 := S.p2
  p3 := S.p4
  p4 := S.p3
  o12 := S.o12
  o13 := S.o14
  o14 := S.o13
  o23 := S.o24
  o24 := S.o23
  o34 := by rw [pair_comm]; exact S.o34

/-- Given `h` and three mutually orthogonal roots `a1, a2, a3` meeting `h`, the uniquely forced
fourth arm `-(2 • h + a1 + a2 + a3)`. -/
def fourthArm (h a1 a2 a3 : Fin 8 → ℤ) : Fin 8 → ℤ :=
  -((2 : ℤ) • h + a1 + a2 + a3)

/-- Any ordered triple `(a1, a2, a3)` of mutually orthogonal roots meeting `h` uniquely completes to
a `FourArmStar h a1 a2 a3 (fourthArm h a1 a2 a3)`. -/
theorem star_of_triple {h a1 a2 a3 : Fin 8 → ℤ}
    (hh : IsRoot E8 h) (h1 : IsRoot E8 a1) (h2 : IsRoot E8 a2) (h3 : IsRoot E8 a3)
    (hp1 : pair h a1 = -1) (hp2 : pair h a2 = -1) (hp3 : pair h a3 = -1)
    (ho12 : pair a1 a2 = 0) (ho13 : pair a1 a3 = 0) (ho23 : pair a2 a3 = 0) :
    FourArmStar h a1 a2 a3 (fourthArm h a1 a2 a3) := by
  have hp4 : pair h (fourthArm h a1 a2 a3) = -1 := by
    unfold fourthArm
    rw [pair_neg_right, pair_add_right, pair_add_right, pair_add_right, pair_smul_right,
      root_norm_two h hh, hp1, hp2, hp3]
    ring
  have ho14 : pair a1 (fourthArm h a1 a2 a3) = 0 := by
    unfold fourthArm
    rw [pair_neg_right, pair_add_right, pair_add_right, pair_add_right, pair_smul_right,
      pair_comm a1 h, hp1, root_norm_two a1 h1, ho12, ho13]
    ring
  have ho24 : pair a2 (fourthArm h a1 a2 a3) = 0 := by
    unfold fourthArm
    rw [pair_neg_right, pair_add_right, pair_add_right, pair_add_right, pair_smul_right,
      pair_comm a2 h, hp2, pair_comm a2 a1, ho12, root_norm_two a2 h2, ho23]
    ring
  have ho34 : pair a3 (fourthArm h a1 a2 a3) = 0 := by
    unfold fourthArm
    rw [pair_neg_right, pair_add_right, pair_add_right, pair_add_right, pair_smul_right,
      pair_comm a3 h, hp3, pair_comm a3 a1, ho13, pair_comm a3 a2, ho23, root_norm_two a3 h3]
    ring
  have h4norm : pair (fourthArm h a1 a2 a3) (fourthArm h a1 a2 a3) = 2 := by
    nth_rw 2 [fourthArm]
    rw [pair_neg_right, pair_add_right, pair_add_right, pair_add_right, pair_smul_right,
      pair_comm _ h, hp4, pair_comm _ a1, ho14, pair_comm _ a2, ho24, pair_comm _ a3, ho34]
    ring
  exact
    { h_root := hh
      a1_root := h1
      a2_root := h2
      a3_root := h3
      a4_root := norm_two_root _ h4norm
      hub := by unfold fourthArm; exact add_neg_cancel _
      p1 := hp1
      p2 := hp2
      p3 := hp3
      p4 := hp4
      o12 := ho12
      o13 := ho13
      o14 := ho14
      o23 := ho23
      o24 := ho24
      o34 := ho34 }

/-- The four-arm map `F(a1, a2, a3, a4)` on E9 (`Fin 9 → ℤ`): the four stack mirrors
`mirrorR (ofPair a_i 1)` applied in turn, each one frame up. -/
def fourArmMap (a1 a2 a3 a4 : Fin 8 → ℤ) (v : Fin 9 → ℤ) : Fin 9 → ℤ :=
  mirrorR (ofPair a4 1) (mirrorR (ofPair a3 1) (mirrorR (ofPair a2 1)
    (mirrorR (ofPair a1 1) v)))

/-- Short alias `F` for `fourArmMap`. -/
abbrev F := fourArmMap

/-- Closed form of `fourArmMap` on `ofPair x n`: reflects `x` in the four mutually orthogonal arms
and shifts the frame count by `+2 * pair x h`. -/
theorem fourArmMap_ofPair {h a1 a2 a3 a4 : Fin 8 → ℤ} (S : FourArmStar h a1 a2 a3 a4)
    (x : Fin 8 → ℤ) (n : ℤ) :
    fourArmMap a1 a2 a3 a4 (ofPair x n) =
      ofPair (x - pair x a1 • a1 - pair x a2 • a2 - pair x a3 • a3 - pair x a4 • a4)
        (n + 2 * pair x h) := by
  unfold fourArmMap
  rw [mirror_ofPair, mirror_ofPair, mirror_ofPair, mirror_ofPair]
  have h2 : pair (x - pair x a1 • a1) a2 = pair x a2 := by
    rw [pair_sub_left, pair_smul_left, S.o12]
    ring
  have h3 : pair (x - pair x a1 • a1 - pair x a2 • a2) a3 = pair x a3 := by
    rw [pair_sub_left, pair_sub_left, pair_smul_left, pair_smul_left, S.o13, S.o23]
    ring
  have h4 : pair (x - pair x a1 • a1 - pair x a2 • a2 - pair x a3 • a3) a4 = pair x a4 := by
    rw [pair_sub_left, pair_sub_left, pair_sub_left, pair_smul_left, pair_smul_left, pair_smul_left,
      S.o14, S.o24, S.o34]
    ring
  rw [h2, h3, h4]
  have hsum : pair x a1 + pair x a2 + pair x a3 + pair x a4 = -(2 * pair x h) := by
    have hp0 : pair x ((2 : ℤ) • h + a1 + a2 + a3 + a4) = 0 := by rw [S.hub, pair_zero_right]
    rw [pair_add_right, pair_add_right, pair_add_right, pair_add_right, pair_smul_right] at hp0
    linarith
  rw [show n - pair x a1 * 1 - pair x a2 * 1 - pair x a3 * 1 - pair x a4 * 1 = n + 2 * pair x h by
    linarith]

theorem wOf_fourArmMap {h a1 a2 a3 a4 : Fin 8 → ℤ} (S : FourArmStar h a1 a2 a3 a4)
    (v : Fin 9 → ℤ) :
    wOf (fourArmMap a1 a2 a3 a4 v) =
      wOf v - pair (wOf v) a1 • a1 - pair (wOf v) a2 • a2 - pair (wOf v) a3 • a3 -
        pair (wOf v) a4 • a4 := by
  conv_lhs => rw [← ofPair_wOf v, fourArmMap_ofPair S]
  rw [wOf_ofPair]

/-- **Frame-shift law of the four-arm map**: `F` shifts every `v : Fin 9 → ℤ` by
`2 * pair (wOf v) h` frames. -/
theorem frameOf_fourArmMap {h a1 a2 a3 a4 : Fin 8 → ℤ} (S : FourArmStar h a1 a2 a3 a4)
    (v : Fin 9 → ℤ) :
    frameOf (fourArmMap a1 a2 a3 a4 v) = frameOf v + 2 * pair (wOf v) h := by
  conv_lhs => rw [← ofPair_wOf v, fourArmMap_ofPair S]
  rw [frameOf_ofPair]

/-- Order independence across adjacent arm swaps (`S₄` symmetry of the four-arm map). -/
theorem fourArmMap_swap12 {h a1 a2 a3 a4 : Fin 8 → ℤ} (S : FourArmStar h a1 a2 a3 a4)
    (v : Fin 9 → ℤ) :
    fourArmMap a2 a1 a3 a4 v = fourArmMap a1 a2 a3 a4 v := by
  unfold fourArmMap
  rw [mirrorR_comm a1 a2 S.o12 1 1 v]

theorem fourArmMap_swap23 {h a1 a2 a3 a4 : Fin 8 → ℤ} (S : FourArmStar h a1 a2 a3 a4)
    (v : Fin 9 → ℤ) :
    fourArmMap a1 a3 a2 a4 v = fourArmMap a1 a2 a3 a4 v := by
  unfold fourArmMap
  rw [mirrorR_comm a2 a3 S.o23 1 1 (mirrorR (ofPair a1 1) v)]

theorem fourArmMap_swap34 {h a1 a2 a3 a4 : Fin 8 → ℤ} (S : FourArmStar h a1 a2 a3 a4)
    (v : Fin 9 → ℤ) :
    fourArmMap a1 a2 a4 a3 v = fourArmMap a1 a2 a3 a4 v := by
  unfold fourArmMap
  rw [mirrorR_comm a3 a4 S.o34 1 1 (mirrorR (ofPair a2 1) (mirrorR (ofPair a1 1) v))]

/-- Extending `HopAndDay.hub_chain`: the four-arm map sends `h` at frame `n` to `-h` at frame
`n + 4`. -/
theorem fourArmMap_hub {h a1 a2 a3 a4 : Fin 8 → ℤ} (S : FourArmStar h a1 a2 a3 a4) (n : ℤ) :
    fourArmMap a1 a2 a3 a4 (ofPair h n) = ofPair (-h) (n + 4) :=
  hub_chain h a1 a2 a3 a4 n S.hub S.p1 S.p2 S.p3 S.p4 S.o12 S.o13 S.o14 S.o23 S.o24 S.o34

/-- **The four-arm map is an involution**: `F (F v) = v` for every `v : Fin 9 → ℤ`. -/
theorem fourArmMap_involutive {h a1 a2 a3 a4 : Fin 8 → ℤ} (S : FourArmStar h a1 a2 a3 a4)
    (v : Fin 9 → ℤ) :
    fourArmMap a1 a2 a3 a4 (fourArmMap a1 a2 a3 a4 v) = v := by
  unfold fourArmMap
  have ha1 : pair a1 a1 = 2 := root_norm_two a1 S.a1_root
  have ha2 : pair a2 a2 = 2 := root_norm_two a2 S.a2_root
  have ha3 : pair a3 a3 = 2 := root_norm_two a3 S.a3_root
  have ha4 : pair a4 a4 = 2 := root_norm_two a4 S.a4_root
  rw [mirrorR_comm a1 a4 S.o14 1 1 (mirrorR (ofPair a3 1) _)]
  rw [mirrorR_comm a1 a3 S.o13 1 1 (mirrorR (ofPair a2 1) _)]
  rw [mirrorR_comm a1 a2 S.o12 1 1 (mirrorR (ofPair a1 1) v)]
  rw [mirrorR_invol a1 ha1 1 v]
  rw [mirrorR_comm a2 a4 S.o24 1 1 (mirrorR (ofPair a3 1) _)]
  rw [mirrorR_comm a2 a3 S.o23 1 1 (mirrorR (ofPair a2 1) v)]
  rw [mirrorR_invol a2 ha2 1 v]
  rw [mirrorR_comm a3 a4 S.o34 1 1 (mirrorR (ofPair a3 1) v)]
  rw [mirrorR_invol a3 ha3 1 v]
  rw [mirrorR_invol a4 ha4 1 v]

/-- Function-level involution: `F ∘ F = id`. -/
theorem fourArmMap_comp_self {h a1 a2 a3 a4 : Fin 8 → ℤ} (S : FourArmStar h a1 a2 a3 a4) :
    fourArmMap a1 a2 a3 a4 ∘ fourArmMap a1 a2 a3 a4 = id :=
  funext (fourArmMap_involutive S)

/-! ## §3 Uniqueness of the `+4` frame shift on E8 roots and 8-step return via `-a_i` -/

/-- For every E8 root `r` (in particular every `r ∈ rl`), the frame shift of `F` on `ofPair r n`
lies in `{-4, -2, 0, 2, 4}`, equals `+4` iff `r = h`, and equals `-4` iff `r = -h`. Moreover `F`
sends `ofPair r n` to `ofPair (-r) (n + 4)` iff `r = h`. -/
theorem fourArmMap_frameShift_root {h a1 a2 a3 a4 : Fin 8 → ℤ} (S : FourArmStar h a1 a2 a3 a4)
    {r : Fin 8 → ℤ} (hr : IsRoot E8 r) (n : ℤ) :
    (frameOf (fourArmMap a1 a2 a3 a4 (ofPair r n)) - n = -4 ∨
      frameOf (fourArmMap a1 a2 a3 a4 (ofPair r n)) - n = -2 ∨
      frameOf (fourArmMap a1 a2 a3 a4 (ofPair r n)) - n = 0 ∨
      frameOf (fourArmMap a1 a2 a3 a4 (ofPair r n)) - n = 2 ∨
      frameOf (fourArmMap a1 a2 a3 a4 (ofPair r n)) - n = 4) ∧
    (frameOf (fourArmMap a1 a2 a3 a4 (ofPair r n)) = n + 4 ↔ r = h) ∧
    (frameOf (fourArmMap a1 a2 a3 a4 (ofPair r n)) = n - 4 ↔ r = -h) ∧
    (fourArmMap a1 a2 a3 a4 (ofPair r n) = ofPair (-r) (n + 4) ↔ r = h) := by
  have hfs : frameOf (fourArmMap a1 a2 a3 a4 (ofPair r n)) = n + 2 * pair r h := by
    rw [frameOf_fourArmMap S, wOf_ofPair, frameOf_ofPair]
  have hbd := (Physics.Counts.Chi.pair_counts hr).1 h S.h_root
  rw [Physics.Counts.Chi.pair_eq_matrix] at hbd
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hfs]
    have hpr : pair r h = -2 ∨ pair r h = -1 ∨ pair r h = 0 ∨ pair r h = 1 ∨ pair r h = 2 := by
      unfold pair at *; omega
    rcases hpr with hp | hp | hp | hp | hp <;> simp [hp]
  · rw [hfs]
    have hp : n + 2 * pair r h = n + 4 ↔ pair r h = 2 := by omega
    rw [hp, pair_eq_two_iff hr S.h_root]
  · rw [hfs]
    have hp : n + 2 * pair r h = n - 4 ↔ pair r h = -2 := by omega
    rw [hp, pair_eq_neg_two_iff hr S.h_root]
  · constructor
    · intro hEq
      have hf := congrArg frameOf hEq
      rw [hfs, frameOf_ofPair] at hf
      have hp : pair r h = 2 := by omega
      exact (pair_eq_two_iff hr S.h_root).1 hp
    · rintro rfl
      exact fourArmMap_hub S n

/-- The list of frame shifts `frameOf (F (ofPair r n)) - n` as `r` runs over `rl`. -/
def frameShiftList (n : ℤ) (a1 a2 a3 a4 : Fin 8 → ℤ) : List ℤ :=
  rl.map fun r => frameOf (fourArmMap a1 a2 a3 a4 (ofPair r n)) - n

private theorem count_map_iff {α : Type} (l : List α) (f g : α → ℤ) (a b : ℤ)
    (h : ∀ x ∈ l, f x = a ↔ g x = b) :
    (l.map f).count a = (l.map g).count b := by
  rw [← Physics.Counts.Chi.filter_len, ← Physics.Counts.Chi.filter_len]
  congr 1
  refine List.filter_congr fun x hx => ?_
  rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
  exact h x hx

/-- Over the `240` roots of `rl`, the frame shifts of `fourArmMap` lie in `{-4, -2, 0, 2, 4}` with
exact counts `(4 : 1, 2 : 56, 0 : 126, -2 : 56, -4 : 1)`. -/
theorem fourArmMap_frameShift_counts {h a1 a2 a3 a4 : Fin 8 → ℤ} (S : FourArmStar h a1 a2 a3 a4)
    (n : ℤ) :
    (∀ x ∈ frameShiftList n a1 a2 a3 a4, x = -4 ∨ x = -2 ∨ x = 0 ∨ x = 2 ∨ x = 4) ∧
    (frameShiftList n a1 a2 a3 a4).count 4 = 1 ∧
    (frameShiftList n a1 a2 a3 a4).count 2 = 56 ∧
    (frameShiftList n a1 a2 a3 a4).count 0 = 126 ∧
    (frameShiftList n a1 a2 a3 a4).count (-2) = 56 ∧
    (frameShiftList n a1 a2 a3 a4).count (-4) = 1 := by
  obtain ⟨hr, h2, h1, h0, hm1, hm2⟩ := Physics.Counts.Chi.pair_check h (mem_rl.1 S.h_root)
  have hrel : ∀ r ∈ rl,
      frameOf (fourArmMap a1 a2 a3 a4 (ofPair r n)) - n = 2 * Physics.Counts.Chi.pair h r := by
    intro r _
    rw [frameOf_fourArmMap S, wOf_ofPair, frameOf_ofPair, pair_comm r h,
      Physics.Counts.Chi.pair_eq_matrix]
    unfold pair
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [frameShiftList, List.mem_map] at hx
    obtain ⟨r, hr', rfl⟩ := hx
    have hbd := hr _ (List.mem_map.2 ⟨r, hr', rfl⟩)
    rw [hrel r hr']
    omega
  · exact (count_map_iff rl _ _ 4 2 fun r hr' => by rw [hrel r hr']; omega).trans h2
  · exact (count_map_iff rl _ _ 2 1 fun r hr' => by rw [hrel r hr']; omega).trans h1
  · exact (count_map_iff rl _ _ 0 0 fun r hr' => by rw [hrel r hr']; omega).trans h0
  · exact (count_map_iff rl _ _ (-2) (-1) fun r hr' => by rw [hrel r hr']; omega).trans hm1
  · exact (count_map_iff rl _ _ (-4) (-2) fun r hr' => by rw [hrel r hr']; omega).trans hm2

/-- **Eight-step return via the opposite arms `-a_i`**: applying the four-arm map of `-h` (arms
`-a1, -a2, -a3, -a4`, each one frame up) after `F` is the pure stack shift `shiftBy (4 • h)`. -/
theorem fourArmMap_eight_steps {h a1 a2 a3 a4 : Fin 8 → ℤ} (S : FourArmStar h a1 a2 a3 a4)
    (v : Fin 9 → ℤ) :
    fourArmMap (-a1) (-a2) (-a3) (-a4) (fourArmMap a1 a2 a3 a4 v) =
      shiftBy ((4 : ℤ) • h) v := by
  rw [← ofPair_wOf v, fourArmMap_ofPair S, fourArmMap_ofPair S.neg, shiftBy_ofPair]
  set x := wOf v
  set y := x - pair x a1 • a1 - pair x a2 • a2 - pair x a3 • a3 - pair x a4 • a4
  have hy1 : pair y a1 = -pair x a1 := by
    dsimp [y]
    simp only [pair_sub_left, pair_smul_left, root_norm_two a1 S.a1_root,
      S.o12, S.o13, S.o14, pair_comm a2 a1, pair_comm a3 a1, pair_comm a4 a1]
    ring
  have hy2 : pair y a2 = -pair x a2 := by
    dsimp [y]
    simp only [pair_sub_left, pair_smul_left, root_norm_two a2 S.a2_root,
      S.o12, S.o23, S.o24, pair_comm a3 a2, pair_comm a4 a2]
    ring
  have hy3 : pair y a3 = -pair x a3 := by
    dsimp [y]
    simp only [pair_sub_left, pair_smul_left, root_norm_two a3 S.a3_root,
      S.o13, S.o23, S.o34, pair_comm a4 a3]
    ring
  have hy4 : pair y a4 = -pair x a4 := by
    dsimp [y]
    simp only [pair_sub_left, pair_smul_left, root_norm_two a4 S.a4_root,
      S.o14, S.o24, S.o34]
    ring
  have hyh : pair y h = -pair x h := by
    have hsum : pair x a1 + pair x a2 + pair x a3 + pair x a4 = -(2 * pair x h) := by
      have hp0 : pair x ((2 : ℤ) • h + a1 + a2 + a3 + a4) = 0 := by rw [S.hub, pair_zero_right]
      rw [pair_add_right, pair_add_right, pair_add_right, pair_add_right, pair_smul_right] at hp0
      linarith
    dsimp [y]
    simp only [pair_sub_left, pair_smul_left, pair_comm a1 h, pair_comm a2 h,
      pair_comm a3 h, pair_comm a4 h, S.p1, S.p2, S.p3, S.p4]
    linarith
  congr 1
  · simp only [pair_neg_right, hy1, hy2, hy3, hy4, neg_neg, smul_neg]
    dsimp [y]
    abel
  · rw [pair_neg_right, hyh, pair_smul_right]
    ring

/-- On `ofPair h n`, four steps reach `ofPair (-h) (n + 4)` and four more steps via `-a_i` bring
`h` back to itself at frame `n + 8` (whereas repeating `F` returns to `ofPair h n`). -/
theorem fourArmMap_eight_steps_hub {h a1 a2 a3 a4 : Fin 8 → ℤ} (S : FourArmStar h a1 a2 a3 a4)
    (n : ℤ) :
    fourArmMap a1 a2 a3 a4 (ofPair h n) = ofPair (-h) (n + 4) ∧
    fourArmMap (-a1) (-a2) (-a3) (-a4) (fourArmMap a1 a2 a3 a4 (ofPair h n)) =
      ofPair h (n + 8) ∧
    fourArmMap a1 a2 a3 a4 (fourArmMap a1 a2 a3 a4 (ofPair h n)) = ofPair h n := by
  refine ⟨fourArmMap_hub S n, ?_, fourArmMap_involutive S (ofPair h n)⟩
  rw [fourArmMap_eight_steps S (ofPair h n), shiftBy_ofPair, pair_smul_right,
    root_norm_two h S.h_root, show n + 4 * 2 = n + 8 by ring]

/-- Instantiation on `HopAndDay.hub_instance`: `(rOne; arm1, arm2, arm3, arm4)` is a
`FourArmStar`. -/
theorem hub_instance_star : FourArmStar rOne arm1 arm2 arm3 arm4 := by
  obtain ⟨r0, r1, r2, r3, r4, hub, p1, p2, p3, p4, o12, o13, o14, o23, o24, o34⟩ := hub_instance
  exact ⟨r0, r1, r2, r3, r4, hub, p1, p2, p3, p4, o12, o13, o14, o23, o24, o34⟩

/-! ## §4 Counting the `15120` ordered four-arm stars for every root of `rl` -/

/-- The set of ordered four-arm star tuples `(a1, a2, a3, a4)` around `h`. -/
def starSet (h : Fin 8 → ℤ) :
    Set ((Fin 8 → ℤ) × (Fin 8 → ℤ) × (Fin 8 → ℤ) × (Fin 8 → ℤ)) :=
  {q | FourArmStar h q.1 q.2.1 q.2.2.1 q.2.2.2}

private theorem refl_add (i : Fin 8) (u v : Fin 8 → ℤ) :
    Physics.E8.Storeys.refl E8 i (u + v) = Physics.E8.Storeys.refl E8 i u + Physics.E8.Storeys.refl E8 i v := by
  simp only [Physics.E8.Storeys.refl, Matrix.mulVec_add, Pi.add_apply, add_smul]
  abel

private theorem refl_smul (i : Fin 8) (c : ℤ) (u : Fin 8 → ℤ) :
    Physics.E8.Storeys.refl E8 i (c • u) = c • Physics.E8.Storeys.refl E8 i u := by
  simp only [Physics.E8.Storeys.refl, Matrix.mulVec_smul]
  ext j
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

private theorem act_add (l : List (Fin 8)) (u v : Fin 8 → ℤ) :
    Physics.Counts.Chi.act l (u + v) =
      Physics.Counts.Chi.act l u + Physics.Counts.Chi.act l v := by
  induction l with
  | nil => rfl
  | cons i t ih =>
    rw [Physics.Counts.Chi.act_cons, Physics.Counts.Chi.act_cons, Physics.Counts.Chi.act_cons,
      ih, refl_add]

private theorem act_smul (l : List (Fin 8)) (c : ℤ) (u : Fin 8 → ℤ) :
    Physics.Counts.Chi.act l (c • u) = c • Physics.Counts.Chi.act l u := by
  induction l with
  | nil => rfl
  | cons i t ih =>
    rw [Physics.Counts.Chi.act_cons, Physics.Counts.Chi.act_cons, ih, refl_smul]

private theorem act_zero (l : List (Fin 8)) : Physics.Counts.Chi.act l 0 = 0 := by
  simpa using act_smul l 0 0

private theorem pair_act (l : List (Fin 8)) (u v : Fin 8 → ℤ) :
    pair (Physics.Counts.Chi.act l u) (Physics.Counts.Chi.act l v) = pair u v := by
  induction l with
  | nil => rfl
  | cons i t ih =>
    rw [Physics.Counts.Chi.act_cons, Physics.Counts.Chi.act_cons, pair_refl, ih]

private theorem act_append (l₁ l₂ : List (Fin 8)) (v : Fin 8 → ℤ) :
    Physics.Counts.Chi.act (l₁ ++ l₂) v =
      Physics.Counts.Chi.act l₁ (Physics.Counts.Chi.act l₂ v) := by
  simp [Physics.Counts.Chi.act, List.foldr_append]

private theorem act_reverse_act :
    ∀ (l : List (Fin 8)) (v : Fin 8 → ℤ),
      Physics.Counts.Chi.act l.reverse (Physics.Counts.Chi.act l v) = v
  | [], _ => rfl
  | i :: t, v => by
    rw [List.reverse_cons, act_append, Physics.Counts.Chi.act_cons, Physics.Counts.Chi.act_cons]
    have h0 : Physics.Counts.Chi.act [] (Physics.E8.Storeys.refl E8 i (Physics.Counts.Chi.act t v)) =
        Physics.E8.Storeys.refl E8 i (Physics.Counts.Chi.act t v) := rfl
    rw [h0, refl_refl]
    exact act_reverse_act t v

private theorem act_act_reverse (l : List (Fin 8)) (v : Fin 8 → ℤ) :
    Physics.Counts.Chi.act l (Physics.Counts.Chi.act l.reverse v) = v := by
  simpa using act_reverse_act l.reverse v

private theorem act_isRoot_iff (l : List (Fin 8)) (v : Fin 8 → ℤ) :
    IsRoot E8 (Physics.Counts.Chi.act l v) ↔ IsRoot E8 v := by
  constructor
  · intro hv
    have := Physics.Counts.Chi.act_isRoot hv l.reverse
    rwa [act_reverse_act] at this
  · intro hv
    exact Physics.Counts.Chi.act_isRoot hv l

/-- A Weyl-group word `act l` preserves `FourArmStar` in both directions. -/
theorem FourArmStar_act_iff (l : List (Fin 8)) (h a1 a2 a3 a4 : Fin 8 → ℤ) :
    FourArmStar (Physics.Counts.Chi.act l h) (Physics.Counts.Chi.act l a1)
      (Physics.Counts.Chi.act l a2) (Physics.Counts.Chi.act l a3) (Physics.Counts.Chi.act l a4) ↔
      FourArmStar h a1 a2 a3 a4 := by
  constructor
  · intro S
    refine
      { h_root := (act_isRoot_iff l h).1 S.h_root
        a1_root := (act_isRoot_iff l a1).1 S.a1_root
        a2_root := (act_isRoot_iff l a2).1 S.a2_root
        a3_root := (act_isRoot_iff l a3).1 S.a3_root
        a4_root := (act_isRoot_iff l a4).1 S.a4_root
        hub := ?_
        p1 := by simpa [pair_act] using S.p1
        p2 := by simpa [pair_act] using S.p2
        p3 := by simpa [pair_act] using S.p3
        p4 := by simpa [pair_act] using S.p4
        o12 := by simpa [pair_act] using S.o12
        o13 := by simpa [pair_act] using S.o13
        o14 := by simpa [pair_act] using S.o14
        o23 := by simpa [pair_act] using S.o23
        o24 := by simpa [pair_act] using S.o24
        o34 := by simpa [pair_act] using S.o34 }
    have := congrArg (Physics.Counts.Chi.act l.reverse) S.hub
    rw [act_add, act_add, act_add, act_add, act_smul, act_zero,
      act_reverse_act, act_reverse_act, act_reverse_act, act_reverse_act, act_reverse_act] at this
    exact this
  · intro S
    refine
      { h_root := (act_isRoot_iff l h).2 S.h_root
        a1_root := (act_isRoot_iff l a1).2 S.a1_root
        a2_root := (act_isRoot_iff l a2).2 S.a2_root
        a3_root := (act_isRoot_iff l a3).2 S.a3_root
        a4_root := (act_isRoot_iff l a4).2 S.a4_root
        hub := ?_
        p1 := by simpa [pair_act] using S.p1
        p2 := by simpa [pair_act] using S.p2
        p3 := by simpa [pair_act] using S.p3
        p4 := by simpa [pair_act] using S.p4
        o12 := by simpa [pair_act] using S.o12
        o13 := by simpa [pair_act] using S.o13
        o14 := by simpa [pair_act] using S.o14
        o23 := by simpa [pair_act] using S.o23
        o24 := by simpa [pair_act] using S.o24
        o34 := by simpa [pair_act] using S.o34 }
    rw [← act_smul, ← act_add, ← act_add, ← act_add, ← act_add, S.hub, act_zero]

/-- Weyl-orbit invariance of the cardinality of `starSet h`. -/
theorem starSet_act_ncard (l : List (Fin 8)) (h : Fin 8 → ℤ) :
    (starSet (Physics.Counts.Chi.act l h)).ncard = (starSet h).ncard := by
  let f : (Fin 8 → ℤ) × (Fin 8 → ℤ) × (Fin 8 → ℤ) × (Fin 8 → ℤ) →
      (Fin 8 → ℤ) × (Fin 8 → ℤ) × (Fin 8 → ℤ) × (Fin 8 → ℤ) :=
    fun q => (Physics.Counts.Chi.act l q.1, Physics.Counts.Chi.act l q.2.1,
      Physics.Counts.Chi.act l q.2.2.1, Physics.Counts.Chi.act l q.2.2.2)
  have hf_inj : Function.Injective f := by
    rintro ⟨a1, a2, a3, a4⟩ ⟨b1, b2, b3, b4⟩ hq
    have h1 := congrArg (fun x => Physics.Counts.Chi.act l.reverse x.1) hq
    have h2 := congrArg (fun x => Physics.Counts.Chi.act l.reverse x.2.1) hq
    have h3 := congrArg (fun x => Physics.Counts.Chi.act l.reverse x.2.2.1) hq
    have h4 := congrArg (fun x => Physics.Counts.Chi.act l.reverse x.2.2.2) hq
    dsimp [f] at h1 h2 h3 h4
    rw [act_reverse_act, act_reverse_act] at h1 h2 h3 h4
    simp only [Prod.mk.injEq]
    exact ⟨h1, h2, h3, h4⟩
  have himg : starSet (Physics.Counts.Chi.act l h) = f '' starSet h := by
    ext ⟨b1, b2, b3, b4⟩
    constructor
    · intro hb
      refine ⟨(Physics.Counts.Chi.act l.reverse b1, Physics.Counts.Chi.act l.reverse b2,
        Physics.Counts.Chi.act l.reverse b3, Physics.Counts.Chi.act l.reverse b4), ?_, ?_⟩
      · rw [starSet, Set.mem_ofPred_eq, ← FourArmStar_act_iff l,
          act_act_reverse, act_act_reverse, act_act_reverse, act_act_reverse]
        exact hb
      · simp [f, act_act_reverse]
    · rintro ⟨⟨a1, a2, a3, a4⟩, ha, heq⟩
      rw [← heq, starSet, Set.mem_ofPred_eq, FourArmStar_act_iff]
      exact ha
  rw [himg, Set.ncard_image_of_injective _ hf_inj]

/-! ### Fast neighbor-list count on `Chi.chiRoot` -/

private structure Vec8 where
  a0 : ℤ
  a1 : ℤ
  a2 : ℤ
  a3 : ℤ
  a4 : ℤ
  a5 : ℤ
  a6 : ℤ
  a7 : ℤ
  deriving DecidableEq

private def ofV (v : Fin 8 → ℤ) : Vec8 :=
  ⟨v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7⟩

private def Vec8.toV (t : Vec8) : Fin 8 → ℤ :=
  ![t.a0, t.a1, t.a2, t.a3, t.a4, t.a5, t.a6, t.a7]

private theorem toV_ofV (v : Fin 8 → ℤ) : (ofV v).toV = v := by
  funext j
  fin_cases j <;> rfl

private theorem ofV_toV (t : Vec8) : ofV t.toV = t := rfl

private theorem ofV_inj : Function.Injective ofV := fun u v h => by
  rw [← toV_ofV u, h, toV_ofV]

private def pair8 (t u : Vec8) : ℤ :=
  2 * (t.a0 * u.a0 + t.a1 * u.a1 + t.a2 * u.a2 + t.a3 * u.a3 + t.a4 * u.a4 + t.a5 * u.a5 +
    t.a6 * u.a6 + t.a7 * u.a7)
  - (t.a0 * u.a2 + t.a2 * u.a0) - (t.a1 * u.a3 + t.a3 * u.a1) - (t.a2 * u.a3 + t.a3 * u.a2)
  - (t.a3 * u.a4 + t.a4 * u.a3) - (t.a4 * u.a5 + t.a5 * u.a4) - (t.a5 * u.a6 + t.a6 * u.a5)
  - (t.a6 * u.a7 + t.a7 * u.a6)

private theorem pair8_comm (t u : Vec8) : pair8 t u = pair8 u t := by
  simp only [pair8]
  ring

private theorem pair8_ofV (v w : Fin 8 → ℤ) : pair8 (ofV v) (ofV w) = pair v w := by
  simp [pair8, ofV, pair, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, E8, CartanMatrix.E]
  ring

private theorem pair8_toV (t u : Vec8) : pair8 t u = pair t.toV u.toV := by
  rw [← pair8_ofV, ofV_toV, ofV_toV]

private def rl8 : List Vec8 := rl.map ofV

private def h8 : Vec8 := ⟨1, 0, 0, 0, 0, 0, 0, 0⟩

private theorem h8_toV : h8.toV = Physics.Counts.Chi.chiRoot := by
  funext j
  fin_cases j <;> rfl

private theorem h8_eq : h8 = ofV Physics.Counts.Chi.chiRoot := by
  rw [← h8_toV, ofV_toV]

private def nb8 : List Vec8 := rl8.filter fun a => decide (pair8 h8 a = -1)

/-- The `56` roots of `rl` meeting `Chi.chiRoot`, pre-materialized in exact `rl8` order. -/
private def nb56 : List Vec8 :=
  [⟨0, 0, 1, 0, 0, 0, 0, 0⟩,
   ⟨0, 0, 1, 1, 0, 0, 0, 0⟩,
   ⟨0, 0, 1, 1, 1, 0, 0, 0⟩,
   ⟨0, 1, 1, 1, 0, 0, 0, 0⟩,
   ⟨0, 0, 1, 1, 1, 1, 0, 0⟩,
   ⟨0, 1, 1, 1, 1, 0, 0, 0⟩,
   ⟨0, 0, 1, 1, 1, 1, 1, 0⟩,
   ⟨0, 1, 1, 1, 1, 1, 0, 0⟩,
   ⟨0, 1, 1, 2, 1, 0, 0, 0⟩,
   ⟨0, 0, 1, 1, 1, 1, 1, 1⟩,
   ⟨0, 1, 1, 1, 1, 1, 1, 0⟩,
   ⟨0, 1, 1, 2, 1, 1, 0, 0⟩,
   ⟨0, 1, 1, 1, 1, 1, 1, 1⟩,
   ⟨0, 1, 1, 2, 1, 1, 1, 0⟩,
   ⟨0, 1, 1, 2, 2, 1, 0, 0⟩,
   ⟨0, 1, 1, 2, 1, 1, 1, 1⟩,
   ⟨0, 1, 1, 2, 2, 1, 1, 0⟩,
   ⟨0, 1, 1, 2, 2, 1, 1, 1⟩,
   ⟨0, 1, 1, 2, 2, 2, 1, 0⟩,
   ⟨0, 1, 1, 2, 2, 2, 1, 1⟩,
   ⟨0, 1, 1, 2, 2, 2, 2, 1⟩,
   ⟨1, 2, 3, 4, 3, 2, 1, 0⟩,
   ⟨1, 2, 3, 4, 3, 2, 1, 1⟩,
   ⟨1, 2, 3, 4, 3, 2, 2, 1⟩,
   ⟨1, 2, 3, 4, 3, 3, 2, 1⟩,
   ⟨1, 2, 3, 4, 4, 3, 2, 1⟩,
   ⟨1, 2, 3, 5, 4, 3, 2, 1⟩,
   ⟨1, 3, 3, 5, 4, 3, 2, 1⟩,
   ⟨-1, 0, -1, 0, 0, 0, 0, 0⟩,
   ⟨-1, 0, -1, -1, 0, 0, 0, 0⟩,
   ⟨-1, 0, -1, -1, -1, 0, 0, 0⟩,
   ⟨-1, -1, -1, -1, 0, 0, 0, 0⟩,
   ⟨-1, 0, -1, -1, -1, -1, 0, 0⟩,
   ⟨-1, -1, -1, -1, -1, 0, 0, 0⟩,
   ⟨-1, 0, -1, -1, -1, -1, -1, 0⟩,
   ⟨-1, -1, -1, -1, -1, -1, 0, 0⟩,
   ⟨-1, -1, -1, -2, -1, 0, 0, 0⟩,
   ⟨-1, 0, -1, -1, -1, -1, -1, -1⟩,
   ⟨-1, -1, -1, -1, -1, -1, -1, 0⟩,
   ⟨-1, -1, -1, -2, -1, -1, 0, 0⟩,
   ⟨-1, -1, -1, -1, -1, -1, -1, -1⟩,
   ⟨-1, -1, -1, -2, -1, -1, -1, 0⟩,
   ⟨-1, -1, -1, -2, -2, -1, 0, 0⟩,
   ⟨-1, -1, -1, -2, -1, -1, -1, -1⟩,
   ⟨-1, -1, -1, -2, -2, -1, -1, 0⟩,
   ⟨-1, -1, -1, -2, -2, -1, -1, -1⟩,
   ⟨-1, -1, -1, -2, -2, -2, -1, 0⟩,
   ⟨-1, -1, -1, -2, -2, -2, -1, -1⟩,
   ⟨-1, -1, -1, -2, -2, -2, -2, -1⟩,
   ⟨-2, -2, -3, -4, -3, -2, -1, 0⟩,
   ⟨-2, -2, -3, -4, -3, -2, -1, -1⟩,
   ⟨-2, -2, -3, -4, -3, -2, -2, -1⟩,
   ⟨-2, -2, -3, -4, -3, -3, -2, -1⟩,
   ⟨-2, -2, -3, -4, -4, -3, -2, -1⟩,
   ⟨-2, -2, -3, -5, -4, -3, -2, -1⟩,
   ⟨-2, -3, -3, -5, -4, -3, -2, -1⟩]

private theorem nb8_eq : nb8 = nb56 := by decide +kernel

private theorem nb56_nodup : nb56.Nodup := by
  rw [← nb8_eq]
  exact (rl_nodup.map ofV_inj).filter _

private theorem mem_nb56 {t : Vec8} :
    t ∈ nb56 ↔ IsRoot E8 t.toV ∧ pair Physics.Counts.Chi.chiRoot t.toV = -1 := by
  rw [← nb8_eq, nb8, List.mem_filter, rl8, List.mem_map]
  constructor
  · rintro ⟨⟨v, hv, rfl⟩, hp⟩
    rw [decide_eq_true_eq, h8_eq, pair8_ofV] at hp
    refine ⟨?_, ?_⟩
    · simpa [toV_ofV] using cert8.mem_rootList.2 hv
    · simpa [toV_ofV] using hp
  · rintro ⟨ht, hp⟩
    refine ⟨⟨t.toV, cert8.mem_rootList.1 ht, ofV_toV t⟩, ?_⟩
    rw [decide_eq_true_eq, h8_eq, ← ofV_toV t, pair8_ofV]
    exact hp

private def rOrth (t u : Vec8) : Bool := decide (pair8 t u = 0)

private theorem rOrth_comm (t u : Vec8) : rOrth t u = rOrth u t := by
  simp only [rOrth, pair8_comm]

private theorem nb56_norm_two : ∀ t ∈ nb56, pair8 t t = 2 := by decide +kernel

private def triples8 : List (Vec8 × Vec8 × Vec8) :=
  nb56.flatMap fun a1 =>
    let n1 := nb56.filter fun a2 => rOrth a1 a2
    n1.flatMap fun a2 =>
      (n1.filter fun a3 => rOrth a2 a3).map fun a3 => (a1, a2, a3)

private theorem triples8_nodup : triples8.Nodup := by
  unfold triples8
  refine List.nodup_flatMap.mpr ⟨fun a1 _ => ?_, ?_⟩
  · have hn1 : (nb56.filter fun a2 => rOrth a1 a2).Nodup := nb56_nodup.filter _
    refine List.nodup_flatMap.mpr ⟨fun a2 _ => ?_, ?_⟩
    · refine (hn1.filter _).map fun x y h => ?_
      exact (Prod.ext_iff.1 (Prod.ext_iff.1 h).2).2
    · refine hn1.imp ?_
      intro a2 a2' hne t h1 h2
      simp only [List.mem_map] at h1 h2
      rcases h1 with ⟨a3, -, rfl⟩
      rcases h2 with ⟨a3', -, h⟩
      exact hne (Prod.ext_iff.1 (Prod.ext_iff.1 h).2).1.symm
  · refine nb56_nodup.imp ?_
    intro a1 a1' hne t h1 h2
    simp only [List.mem_flatMap, List.mem_map] at h1 h2
    rcases h1 with ⟨a2, -, a3, -, rfl⟩
    rcases h2 with ⟨a2', -, a3', -, h⟩
    exact hne (Prod.ext_iff.1 h).1.symm

private theorem mem_triples8 (t : Vec8 × Vec8 × Vec8) :
    t ∈ triples8 ↔
      t.1 ∈ nb56 ∧ t.2.1 ∈ nb56 ∧ t.2.2 ∈ nb56 ∧
      pair8 t.1 t.2.1 = 0 ∧ pair8 t.1 t.2.2 = 0 ∧ pair8 t.2.1 t.2.2 = 0 := by
  rcases t with ⟨a1, a2, a3⟩
  simp only [triples8, List.mem_flatMap, List.mem_map, List.mem_filter, rOrth,
    decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨x1, hx1, x2, ⟨hx2, h12⟩, x3, ⟨⟨hx3, h13⟩, h23⟩, rfl, rfl, rfl⟩
    exact ⟨hx1, hx2, hx3, h12, h13, h23⟩
  · rintro ⟨h1, h2, h3, h12, h13, h23⟩
    exact ⟨a1, h1, a2, ⟨h2, h12⟩, a3, ⟨⟨h3, h13⟩, h23⟩, rfl, rfl, rfl⟩

private def sumDeg {α : Type*} (R : α → α → Bool) (L : List α) : ℕ :=
  (L.map fun x => (L.filter fun y => R x y).length).sum

private def countOrdPairs {α : Type*} (R : α → α → Bool) : List α → ℕ
  | [] => 0
  | x :: xs => (xs.filter fun y => R x y).length + countOrdPairs R xs

private theorem list_sum_map_const_mul {α : Type*} (c : ℕ) (f : α → ℕ) :
    ∀ L : List α, (L.map fun x => c * f x).sum = c * (L.map f).sum
  | [] => by simp
  | x :: xs => by
    simp only [List.map_cons, List.sum_cons, list_sum_map_const_mul c f xs]
    ring

private theorem list_sum_map_add {α : Type*} (f g : α → ℕ) :
    ∀ L : List α, (L.map fun x => f x + g x).sum = (L.map f).sum + (L.map g).sum
  | [] => by simp
  | x :: xs => by
    simp only [List.map_cons, List.sum_cons, list_sum_map_add f g xs]
    omega

private theorem list_sum_map_ite_one {α : Type*} (p : α → Bool) :
    ∀ L : List α, (L.map fun x => if p x then 1 else 0).sum = (L.filter p).length
  | [] => by simp
  | x :: xs => by
    cases h : p x <;> simp [h, list_sum_map_ite_one p xs, Nat.add_comm]

private theorem sumDeg_eq_two_mul_countOrdPairs {α : Type*} (R : α → α → Bool)
    (hcomm : ∀ x y, R x y = R y x) :
    ∀ L : List α, (∀ x ∈ L, R x x = false) →
      sumDeg R L = 2 * countOrdPairs R L
  | [], _ => by simp [sumDeg, countOrdPairs]
  | x :: xs, hirr => by
    have hx : R x x = false := hirr x (by simp)
    have hxs : ∀ y ∈ xs, R y y = false := fun y hy => hirr y (by simp [hy])
    have ih := sumDeg_eq_two_mul_countOrdPairs R hcomm xs hxs
    have hfilt_x : ((x :: xs).filter fun y => R x y).length = (xs.filter fun y => R x y).length := by
      simp [hx]
    have hstep : ∀ a : α, ((x :: xs).filter fun y => R a y).length =
        (if R a x then 1 else 0) + (xs.filter fun y => R a y).length := by
      intro a
      cases ha : R a x <;> simp [ha]
      omega
    have hswap : (xs.filter fun a => R a x).length = (xs.filter fun a => R x a).length := by
      congr 1
      exact List.filter_congr fun a _ => hcomm a x
    unfold sumDeg at ih ⊢
    simp only [List.map_cons, List.sum_cons, hfilt_x, countOrdPairs]
    have hmap : (xs.map fun a => ((x :: xs).filter fun y => R a y).length).sum =
        (xs.map fun a => (if R a x then 1 else 0) + (xs.filter fun y => R a y).length).sum := by
      congr 1
      exact List.map_congr_left fun a _ => hstep a
    rw [hmap, list_sum_map_add, list_sum_map_ite_one, hswap, ih]
    omega

private theorem count_triples_half :
    (nb56.map fun a1 => countOrdPairs rOrth (nb56.filter fun a2 => rOrth a1 a2)).sum = 7560 := by
  decide +kernel

private theorem triples8_length : triples8.length = 15120 := by
  have hirr : ∀ x ∈ nb56, rOrth x x = false := by
    intro x hx
    have h2 := nb56_norm_two x hx
    simp [rOrth, h2]
  have hlen1 : triples8.length =
      (nb56.map fun a1 =>
        let n1 := nb56.filter fun a2 => rOrth a1 a2
        sumDeg rOrth n1).sum := by
    unfold triples8
    rw [List.length_flatMap]
    exact congrArg List.sum (List.map_congr_left fun a1 _ => by
      rw [List.length_flatMap]
      unfold sumDeg
      exact congrArg List.sum (List.map_congr_left fun a2 _ => by rw [List.length_map]))
  have hlen2 :
      (nb56.map fun a1 =>
        let n1 := nb56.filter fun a2 => rOrth a1 a2
        sumDeg rOrth n1).sum =
      (nb56.map fun a1 =>
        2 * countOrdPairs rOrth (nb56.filter fun a2 => rOrth a1 a2)).sum := by
    exact congrArg List.sum (List.map_congr_left fun a1 _ => by
      apply sumDeg_eq_two_mul_countOrdPairs rOrth rOrth_comm
      intro x hx
      exact hirr x (List.mem_filter.1 hx).1)
  rw [hlen1, hlen2, list_sum_map_const_mul, count_triples_half]

private theorem starSet_chiRoot_ncard :
    (starSet Physics.Counts.Chi.chiRoot).ncard = 15120 := by
  let emb : Vec8 × Vec8 × Vec8 →
      (Fin 8 → ℤ) × (Fin 8 → ℤ) × (Fin 8 → ℤ) × (Fin 8 → ℤ) :=
    fun t => (t.1.toV, t.2.1.toV, t.2.2.toV,
      fourthArm Physics.Counts.Chi.chiRoot t.1.toV t.2.1.toV t.2.2.toV)
  have hemb_inj : Function.Injective emb := by
    rintro ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩ h
    simp only [emb, Prod.mk.injEq] at h
    have h1 : a1 = b1 := by rw [← ofV_toV a1, h.1, ofV_toV]
    have h2 : a2 = b2 := by rw [← ofV_toV a2, h.2.1, ofV_toV]
    have h3 : a3 = b3 := by rw [← ofV_toV a3, h.2.2.1, ofV_toV]
    subst h1; subst h2; subst h3; rfl
  have himg : starSet Physics.Counts.Chi.chiRoot = emb '' ↑(triples8.toFinset) := by
    ext ⟨a1, a2, a3, a4⟩
    simp only [starSet, Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, List.mem_toFinset,
      mem_triples8, mem_nb56, pair8_toV, emb, Prod.mk.injEq]
    constructor
    · intro S
      have h4 : a4 = fourthArm Physics.Counts.Chi.chiRoot a1 a2 a3 :=
        eq_neg_of_add_eq_zero_right S.hub
      refine ⟨(ofV a1, ofV a2, ofV a3), ?_, ?_⟩
      · simp only [toV_ofV]
        exact ⟨⟨S.a1_root, S.p1⟩, ⟨S.a2_root, S.p2⟩, ⟨S.a3_root, S.p3⟩, S.o12, S.o13, S.o23⟩
      · rw [toV_ofV, toV_ofV, toV_ofV]
        exact ⟨rfl, rfl, rfl, h4.symm⟩
    · rintro ⟨⟨t1, t2, t3⟩, ⟨⟨ht1, hp1⟩, ⟨ht2, hp2⟩, ⟨ht3, hp3⟩, ho12, ho13, ho23⟩,
        rfl, rfl, rfl, rfl⟩
      exact star_of_triple Physics.Counts.Chi.chiRoot_isRoot ht1 ht2 ht3 hp1 hp2 hp3 ho12 ho13 ho23
  rw [himg, Set.ncard_image_of_injective _ hemb_inj, Set.ncard_coe_finset,
    List.toFinset_card_of_nodup triples8_nodup, triples8_length]

/-- **All `15120` ordered four-arm stars around any E8 root**: for every `h` with `IsRoot E8 h`,
there are exactly `15120` ordered tuples `(a1, a2, a3, a4)` forming a `FourArmStar` around `h`
(`630` unordered four-arm sets × `24` orders). -/
theorem starSet_ncard {h : Fin 8 → ℤ} (hh : IsRoot E8 h) : (starSet h).ncard = 15120 := by
  obtain ⟨l, rfl⟩ := Physics.Counts.Chi.one_orbit.1 hh
  rw [starSet_act_ncard, starSet_chiRoot_ncard]

/-- For every `h ∈ rl`, there are `15120` ordered four-arm stars around `h`. -/
theorem starSet_ncard_rl {h : Fin 8 → ℤ} (hh : h ∈ rl) : (starSet h).ncard = 15120 :=
  starSet_ncard (mem_rl.2 hh)

/-! ## §5 Combined `HL-12.6` theorem -/

/-- **Combined statement of `HL-12.6` (`CRY-774`, `CRY-830` delta)**:
1. Every root `h ∈ rl` has `15120` ordered four-arm stars `(a1, a2, a3, a4) ∈ starSet h`.
2. For every E8 root `h`, every `(a1, a2, a3, a4) ∈ starSet h`, and every `n : ℤ`, the four-arm
   map `F := fourArmMap a1 a2 a3 a4` satisfies:
   - `F ∘ F = id` (`F` is an involution on `Fin 9 → ℤ`),
   - `frameOf (F v) = frameOf v + 2 * pair (wOf v) h` for all `v : Fin 9 → ℤ`,
   - among all `r ∈ rl`, only `r = h` moves `+4` frames (going to `-h` at frame `n + 4`) and only
     `r = -h` moves `-4` frames,
   - `fourArmMap (-a1) (-a2) (-a3) (-a4) (F (ofPair h n)) = ofPair h (n + 8)` (back to `h` in
     eight steps via `-a_i`). -/
theorem hl12_6_four_arm_involution :
    (∀ h ∈ rl, (starSet h).ncard = 15120) ∧
    (∀ (h : Fin 8 → ℤ) (a1 a2 a3 a4 : Fin 8 → ℤ),
      (a1, a2, a3, a4) ∈ starSet h →
      fourArmMap a1 a2 a3 a4 ∘ fourArmMap a1 a2 a3 a4 = id ∧
      (∀ v : Fin 9 → ℤ,
        frameOf (fourArmMap a1 a2 a3 a4 v) = frameOf v + 2 * pair (wOf v) h) ∧
      (∀ n : ℤ,
        fourArmMap a1 a2 a3 a4 (ofPair h n) = ofPair (-h) (n + 4) ∧
        fourArmMap (-a1) (-a2) (-a3) (-a4) (fourArmMap a1 a2 a3 a4 (ofPair h n)) =
          ofPair h (n + 8)) ∧
      (∀ r ∈ rl, ∀ n : ℤ,
        (frameOf (fourArmMap a1 a2 a3 a4 (ofPair r n)) = n + 4 ↔ r = h) ∧
        (frameOf (fourArmMap a1 a2 a3 a4 (ofPair r n)) = n - 4 ↔ r = -h))) := by
  refine ⟨fun h hh => starSet_ncard_rl hh, fun h a1 a2 a3 a4 hS => ?_⟩
  have S : FourArmStar h a1 a2 a3 a4 := hS
  refine ⟨fourArmMap_comp_self S, frameOf_fourArmMap S, fun n => ?_, fun r hr n => ?_⟩
  · exact ⟨fourArmMap_hub S n, (fourArmMap_eight_steps_hub S n).2.1⟩
  · obtain ⟨_, hp, hm, _⟩ := fourArmMap_frameShift_root S (mem_rl.2 hr) n
    exact ⟨hp, hm⟩

end Physics.Tick.FourArmInvolution
