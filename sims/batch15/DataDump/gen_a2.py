#!/usr/bin/env python3
"""Generate Physics/Tick/ListsAreTheGroups.lean from the verified Batch 13/14 lists
plus BFS predecessor tables for all six groups: 6, 24, E6-24, 96, 120, 600."""
import re
from pathlib import Path

ROOT = Path("<local-path>")

def read_text(rel):
    return (ROOT / rel).read_text()

def extract_arr(txt, var):
    m = re.search(rf"def {var}[^=]*:=\s*\[([^\]]+)\]", txt, re.S)
    return [int(x.strip()) for x in m.group(1).split(",") if x.strip()]

def bfs_pred(actA, actB):
    n = len(actA)
    pred = [None] * n
    pred[0] = (0, 1)
    for p in range(n):
        a = actA[p] % n
        b = actB[p] % n
        if a > 0 and pred[a] is None and p < a:
            pred[a] = (p, 1)
        if b > 0 and pred[b] is None and p < b:
            pred[b] = (p, 0)
    assert all(x is not None for x in pred), "Not index-monotone!"
    return pred

def fmt_pred_list(name, pred):
    vals = [2 * p + f for (p, f) in pred]
    rows = []
    for k in range(0, len(vals), 20):
        rows.append("  " + ", ".join(str(x) for x in vals[k:k+20]))
    return f"def {name} : List Nat := [\n" + ",\n".join(rows) + "\n]"

def get_lines(txt, start_line_prefix, end_line_prefix):
    lines = txt.splitlines()
    s = next(i for i, l in enumerate(lines) if l.startswith(start_line_prefix))
    e = next(i for i, l in enumerate(lines[s+1:], s+1) if l.startswith(end_line_prefix))
    return "\n".join(lines[s:e])

t_braid13 = read_text("Physics/Tick/TheBraidGroupsOfTheClocks.lean")
t_icos13  = read_text("Physics/Tick/TheIcosianOrbits.lean")
t_st14    = read_text("Physics/Tick/TheStoreysBraid.lean")
t_rep14   = read_text("Physics/Tick/BraidGroupSixHundredClosed.lean")

mat2_block = get_lines(t_braid13, "def mat2List", "def mul2Table")
mat3_block = get_lines(t_braid13, "def mat3List", "def mul3Table")
e7_block   = get_lines(t_st14, "def C7 : Mat7", "def centre96")
e6_block   = get_lines(t_st14, "def mul6", "#print axioms e7_clocks_braid")

lines_ic = t_icos13.splitlines()
idx_ic0 = next(i for i, l in enumerate(lines_ic) if l.startswith("def matDRows0"))
idx_ic1 = next(i for i, l in enumerate(lines_ic) if l.startswith("private lemma keyD_sorted_strict"))
icos_body = "\n".join(lines_ic[idx_ic0:idx_ic1])

lines_rep = t_rep14.splitlines()
idx_m50 = next(i for i, l in enumerate(lines_rep) if l.startswith("def mat5Rows0"))
idx_z5  = next(i for i, l in enumerate(lines_rep) if l.startswith("def z5Indices"))
idx_a5f = next(i for i, l in enumerate(lines_rep) if l.startswith("private lemma a5_eq_flat"))
idx_g5e = next(i for i, l in enumerate(lines_rep) if l.startswith("private lemma centre_chunk_0"))
p5_mat_and_act    = "\n".join(lines_rep[idx_m50:idx_z5])
p5_chunks_and_thm = "\n".join(lines_rep[idx_a5f:idx_g5e])

p5_key  = get_lines(t_braid13, "def u5Key", "def perm5Arr")
p5_perm = get_lines(t_braid13, "def perm5Arr", "private lemma perm5_inv")

pred2   = bfs_pred([1, 0, 4, 5, 2, 3], [2, 3, 0, 1, 5, 4])
pred3   = bfs_pred([1, 3, 5, 0, 8, 10, 11, 12, 14, 15, 2, 17, 18, 19, 4, 21, 20, 6, 7, 23, 22, 9, 16, 13],
                   [2, 4, 6, 7, 9, 8, 0, 13, 12, 1, 16, 14, 5, 3, 20, 18, 19, 21, 22, 10, 11, 23, 15, 17])
predE6  = bfs_pred(extract_arr(t_st14, "actA24Arr"), extract_arr(t_st14, "actB24Arr"))
predE7  = bfs_pred(extract_arr(t_st14, "actA96Arr"), extract_arr(t_st14, "actB96Arr"))
pred120 = bfs_pred(extract_arr(t_icos13, "actUDArr"), extract_arr(t_icos13, "actVDArr"))
pred600 = bfs_pred(extract_arr(t_rep14, "actA5Arr"), extract_arr(t_rep14, "actB5Arr"))

lean_src = f'''import Mathlib
import Physics.Attach.Batch9.TickIsThreeClocks
import Physics.Attach.Batch9.HubLessTurn

/-! **Rests on:** TOWER, MATH. (Names: `PREMISES.md`.) -/

/-!
# Closed lists are the generated groups (`A2 ListsAreTheGroups`)

File of `Physics/Attach/Batch15/`. Upgrades every closed-list theorem of Nights 13 and 14
(`6`, `24`, `E6-24`, `96`, `120`, `600`) from `⟨a, b⟩ ⊆ range mat` to exact equality
`range mat = ⟨a, b⟩` and `Nat.card ⟨a, b⟩ = N`, by proving an explicit BFS predecessor table
`pred i = (parent, isA)` with `parent < i` and `(if isA then actA else actB) parent = i`
for every nonzero index `i`.

**Put in (named, not derived).**
* `TickIsThreeClocks.W6`, `W10`, `W15`, `W24`, `HubLessTurn.H6`, `H10`, `H15`, `H24` (outward order).
* `E7`, `E6` turns `W7, H7, W6, H6` and matrix/action tables copied from `Batch13/TheBraidGroupsOfTheClocks`,
  `Batch13/TheIcosianOrbits`, `Batch14/TheStoreysBraid`, `Batch14/Batch13Repairs` (because Nights 13
  and 14 have no prebuilt `.olean` files).
* BFS predecessor tables `pred2Arr, pred3Arr, predE6Arr, pred96Arr, predDArr, pred5Arr`.

**Shown (exact matrix & group-generation theorems; no `sorry`, no `axiom`, no `native_decide`).**
1. `closed_list_eq_subgroup`: abstract theorem showing that an injective `Fin N → G` (`N ≥ 1`)
   with `mat 0 = 1`, left-closure under finite-order generators `a, b` (`a^pa = 1, b^pb = 1`),
   and index-monotone predecessor function implies `Set.range mat = (Submonoid.closure {{a, b}} : Set G)`,
   `Units.val '' (Subgroup.closure {{u_a, u_b}} : Set Gˣ) = Set.range mat`, and
   `Nat.card (Subgroup.closure {{u_a, u_b}}) = N`.
2. `g2_eq_generated_group`: `⟨W15, H15⟩` has order `6` and equals `Set.range mat2`.
3. `g3_eq_generated_group`: `⟨W10, H10⟩` has order `24` and equals `Set.range mat3`.
4. `e6_eq_generated_group`: `⟨W6^2, H6^2⟩` (`E6`) has order `24` and equals `Set.range mat24`.
5. `e7_eq_generated_group`: `⟨W7^3, H7^3⟩` (`E7`) has order `96` and equals `Set.range mat96`.
6. `icosian_D_eq_generated_group`: `⟨uD, vD⟩` has order `120` and equals `Set.range matD`.
7. `g5_eq_generated_group`: `⟨W6, H6⟩` (`p = 5`) has order `600` and equals `Set.range mat5`.

**What is NOT shown.**
* Outward reflection order only (`W`, `W7`, `W6`); `H` is Batch 9/10's fixed hub-less turn.
* Isomorphisms to `S_3`, `SL(2,3)`, `G_8`, `SL(2,5)`, `SL(2,5) × C_5` (already in Nights 13–14).
-/

namespace Physics.Attach.Batch15.ListsAreTheGroups

open Matrix
open Physics.Attach.Batch9.TickIsThreeClocks (W10 W15 W24)
open Physics.Attach.Batch9.HubLessTurn (H10 H15 H24)

set_option maxHeartbeats 16000000

section AbstractGroupClosure

def unitOfPowEqOne {{G : Type*}} [Monoid G] (a : G) (p : ℕ) (hp : 0 < p) (h : a ^ p = 1) : Gˣ where
  val := a
  inv := a ^ (p - 1)
  val_inv := by
    have hp1 : 1 + (p - 1) = p := by omega
    calc a * a ^ (p - 1) = a ^ 1 * a ^ (p - 1) := by rw [pow_one]
      _ = a ^ (1 + (p - 1)) := (pow_add a 1 (p - 1)).symm
      _ = 1 := by rw [hp1, h]
  inv_val := by
    have hp1 : (p - 1) + 1 = p := by omega
    calc a ^ (p - 1) * a = a ^ (p - 1) * a ^ 1 := by rw [pow_one]
      _ = a ^ ((p - 1) + 1) := (pow_add a (p - 1) 1).symm
      _ = 1 := by rw [hp1, h]

private lemma pred_ok_of_all {{N : ℕ}} (actA actB : Fin N → Fin N) (predArr : List ℕ)
    (hall : (List.finRange N).all (fun j =>
      if j.1 == 0 then true else
      let code := predArr.getD j.1 0
      let p := code / 2
      if hlt : p < j.1 then
        (if code % 2 == 1 then actA ⟨p, lt_trans hlt j.2⟩ else actB ⟨p, lt_trans hlt j.2⟩) == j
      else false) = true) :
    ∀ i : Fin N, 0 < i.1 →
      let code := predArr.getD i.1 0
      let p := code / 2
      ∃ hlt : p < i.1,
        (if code % 2 == 1 then actA ⟨p, lt_trans hlt i.2⟩
         else actB ⟨p, lt_trans hlt i.2⟩) = i := by
  intro i hi
  have hj := List.all_eq_true.mp hall i (List.mem_finRange i)
  have hnz : (i.1 == 0) = false := beq_false_of_ne (Nat.ne_of_gt hi)
  simp only [hnz, Bool.false_eq_true, ↓reduceIte] at hj
  by_cases hlt : predArr.getD i.1 0 / 2 < i.1
  · rw [dif_pos hlt] at hj
    exact ⟨hlt, beq_iff_eq.mp hj⟩
  · rw [dif_neg hlt] at hj
    exact absurd hj Bool.false_ne_true

theorem closed_list_eq_subgroup {{G : Type*}} [Monoid G] [DecidableEq G]
    {{N : ℕ}} (hN : 0 < N)
    (a b : G) (pa pb : ℕ) (hpa : 0 < pa) (hpb : 0 < pb) (ha : a ^ pa = 1) (hb : b ^ pb = 1)
    (mat : Fin N → G) (hinj : Function.Injective mat)
    (actA actB : Fin N → Fin N) (predArr : List ℕ)
    (h0 : mat ⟨0, hN⟩ = 1)
    (hact : ∀ i : Fin N, a * mat i = mat (actA i) ∧ b * mat i = mat (actB i))
    (hpred : ∀ i : Fin N, 0 < i.1 →
      let code := predArr.getD i.1 0
      let p := code / 2
      ∃ hlt : p < i.1,
        (if code % 2 == 1 then actA ⟨p, lt_trans hlt i.2⟩
         else actB ⟨p, lt_trans hlt i.2⟩) = i) :
    let ua := unitOfPowEqOne a pa hpa ha
    let ub := unitOfPowEqOne b pb hpb hb
    Set.range mat = (Submonoid.closure {{a, b}} : Set G) ∧
    Units.val '' (Subgroup.closure {{ua, ub}} : Set Gˣ) = Set.range mat ∧
    Nat.card (Subgroup.closure {{ua, ub}}) = N := by
  intro ua ub
  have hmem_mon : ∀ i : Fin N, mat i ∈ Submonoid.closure ({{a, b}} : Set G) := by
    have hnat : ∀ n : ℕ, ∀ hn : n < N, mat ⟨n, hn⟩ ∈ Submonoid.closure ({{a, b}} : Set G) := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro hn
        by_cases hz : n = 0
        · subst hz; rw [h0]; exact Submonoid.one_mem _
        · have hpos : 0 < (⟨n, hn⟩ : Fin N).1 := Nat.pos_of_ne_zero hz
          rcases hpred ⟨n, hn⟩ hpos with ⟨hlt, heq⟩
          set code := predArr.getD n 0
          set p := code / 2
          have hp_mem := ih p hlt (lt_trans hlt hn)
          have ha_mem : a ∈ Submonoid.closure ({{a, b}} : Set G) := Submonoid.subset_closure (by simp)
          have hb_mem : b ∈ Submonoid.closure ({{a, b}} : Set G) := Submonoid.subset_closure (by simp)
          have hif : (if (code % 2 == 1) = true then actA ⟨p, lt_trans hlt hn⟩
              else actB ⟨p, lt_trans hlt hn⟩) = ⟨n, hn⟩ := heq
          cases hc : (code % 2 == 1)
          · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hif
            rw [← hif, ← (hact ⟨p, lt_trans hlt hn⟩).2]
            exact Submonoid.mul_mem _ hb_mem hp_mem
          · simp only [hc, ↓reduceIte] at hif
            rw [← hif, ← (hact ⟨p, lt_trans hlt hn⟩).1]
            exact Submonoid.mul_mem _ ha_mem hp_mem
    intro i; exact hnat i.1 i.2
  have hmon_sub : (Submonoid.closure ({{a, b}} : Set G) : Set G) ⊆ Set.range mat := by
    have hmul_closed : ∀ x ∈ Submonoid.closure ({{a, b}} : Set G),
        ∀ y ∈ Set.range mat, x * y ∈ Set.range mat := by
      intro x hx
      induction hx using Submonoid.closure_induction with
      | mem x hx =>
        intro y hy
        rcases hy with ⟨i, rfl⟩
        rcases hx with rfl | rfl
        · exact ⟨actA i, (hact i).1.symm⟩
        · exact ⟨actB i, (hact i).2.symm⟩
      | one => intro y hy; simpa using hy
      | mul x₁ x₂ _ _ ih1 ih2 =>
        intro y hy
        rw [mul_assoc]
        exact ih1 _ (ih2 y hy)
    intro x hx
    simpa [h0] using hmul_closed x hx 1 ⟨⟨0, hN⟩, h0⟩
  have hrange_eq : Set.range mat = (Submonoid.closure ({{a, b}} : Set G) : Set G) := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩; exact hmem_mon i
    · exact fun hx => hmon_sub hx
  have hua_val : ua.val = a := rfl
  have hub_val : ub.val = b := rfl
  have hua_inv_val : (ua⁻¹ : Gˣ).val = a ^ (pa - 1) := rfl
  have hub_inv_val : (ub⁻¹ : Gˣ).val = b ^ (pb - 1) := rfl
  have hua_inv : (ua⁻¹ : Gˣ).val ∈ Submonoid.closure ({{a, b}} : Set G) := by
    rw [hua_inv_val]
    exact Submonoid.pow_mem (Submonoid.subset_closure (by simp)) (pa - 1)
  have hub_inv : (ub⁻¹ : Gˣ).val ∈ Submonoid.closure ({{a, b}} : Set G) := by
    rw [hub_inv_val]
    exact Submonoid.pow_mem (Submonoid.subset_closure (by simp)) (pb - 1)
  have hgrp_sub : ∀ u ∈ Subgroup.closure ({{ua, ub}} : Set Gˣ),
      u.val ∈ Submonoid.closure ({{a, b}} : Set G) ∧
      (u⁻¹).val ∈ Submonoid.closure ({{a, b}} : Set G) := by
    intro u hu
    induction hu using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with rfl | rfl
      · exact ⟨Submonoid.subset_closure (by simp [hua_val]), hua_inv⟩
      · exact ⟨Submonoid.subset_closure (by simp [hub_val]), hub_inv⟩
    | one => exact ⟨Submonoid.one_mem _, by simp [Submonoid.one_mem]⟩
    | mul x y _ _ hx hy =>
      refine ⟨by simpa [Units.val_mul] using Submonoid.mul_mem _ hx.1 hy.1, ?_⟩
      rw [_root_.mul_inv_rev, Units.val_mul]
      exact Submonoid.mul_mem _ hy.2 hx.2
    | inv x _ hx => exact ⟨hx.2, by simpa using hx.1⟩
  have hmon_to_grp : ∀ x ∈ Submonoid.closure ({{a, b}} : Set G),
      ∃ u ∈ Subgroup.closure ({{ua, ub}} : Set Gˣ), u.val = x := by
    intro x hx
    induction hx using Submonoid.closure_induction with
    | mem x hx =>
      rcases hx with rfl | rfl
      · exact ⟨ua, Subgroup.subset_closure (by simp), rfl⟩
      · exact ⟨ub, Subgroup.subset_closure (by simp), rfl⟩
    | one => exact ⟨1, Subgroup.one_mem _, rfl⟩
    | mul x₁ x₂ _ _ ih1 ih2 =>
      rcases ih1 with ⟨u₁, hu₁, rfl⟩
      rcases ih2 with ⟨u₂, hu₂, rfl⟩
      exact ⟨u₁ * u₂, Subgroup.mul_mem _ hu₁ hu₂, rfl⟩
  have himg_eq : Units.val '' (Subgroup.closure ({{ua, ub}} : Set Gˣ) : Set Gˣ) = Set.range mat := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact hrange_eq ▸ (hgrp_sub u hu).1
    · intro hx
      rw [hrange_eq] at hx
      rcases hmon_to_grp x hx with ⟨u, hu, rfl⟩
      exact ⟨u, hu, rfl⟩
  have hcard : Nat.card (Subgroup.closure ({{ua, ub}} : Set Gˣ)) = N := by
    have hinj_val : Function.Injective (fun u : Subgroup.closure ({{ua, ub}} : Set Gˣ) => u.1.val) :=
      fun u v h => Subtype.ext (Units.ext h)
    have hsurj : ∀ i : Fin N, ∃ u : Subgroup.closure ({{ua, ub}} : Set Gˣ), u.1.val = mat i := by
      intro i
      have hi : mat i ∈ Units.val '' (Subgroup.closure ({{ua, ub}} : Set Gˣ) : Set Gˣ) := by
        rw [himg_eq]; exact ⟨i, rfl⟩
      rcases hi with ⟨u, hu, huval⟩
      exact ⟨⟨u, hu⟩, huval⟩
    have hrev : ∀ u : Subgroup.closure ({{ua, ub}} : Set Gˣ), ∃ i : Fin N, mat i = u.1.val := by
      intro u
      have hu : u.1.val ∈ Set.range mat := by
        rw [← himg_eq]; exact ⟨u.1, u.2, rfl⟩
      exact hu
    choose f hf using hsurj
    choose g hg using hrev
    let e : Subgroup.closure ({{ua, ub}} : Set Gˣ) ≃ Fin N :=
      {{ toFun := g
         invFun := f
         left_inv := fun u => hinj_val ((hf (g u)).trans (hg u))
         right_inv := fun i => hinj ((hg (f i)).trans (hf i)) }}
    rw [Nat.card_congr e, Nat.card_fin]
  exact ⟨hrange_eq, himg_eq, hcard⟩

end AbstractGroupClosure

section E8Braid_P2_P3

abbrev Mat8 := Matrix (Fin 8) (Fin 8) ℤ
def a2 : Mat8 := W15
def b2 : Mat8 := H15
def a3 : Mat8 := W10
def b3 : Mat8 := H10

{mat2_block}

{fmt_pred_list("pred2Arr", pred2)}

private lemma p2_pows : a2 ^ 2 = 1 ∧ b2 ^ 2 = 1 := by
  refine ⟨by decide +kernel, by decide +kernel⟩

private lemma p2_inj : Function.Injective mat2 := by
  intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)

private lemma p2_closed : mat2 0 = 1 ∧ ∀ i : Fin 6, a2 * mat2 i = mat2 (actA2 i) ∧ b2 * mat2 i = mat2 (actB2 i) := by
  refine ⟨by decide +kernel, ?_⟩
  intro i; fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel⟩

private lemma p2_pred_ok : ∀ i : Fin 6, 0 < i.1 →
    let code := pred2Arr.getD i.1 0
    let p := code / 2
    ∃ hlt : p < i.1, (if code % 2 == 1 then actA2 ⟨p, lt_trans hlt i.2⟩ else actB2 ⟨p, lt_trans hlt i.2⟩) = i :=
  pred_ok_of_all actA2 actB2 pred2Arr (by decide +kernel)

theorem g2_eq_generated_group :
    let ua := unitOfPowEqOne a2 2 (by decide) p2_pows.1
    let ub := unitOfPowEqOne b2 2 (by decide) p2_pows.2
    Set.range mat2 = (Submonoid.closure {{a2, b2}} : Set Mat8) ∧
    Units.val '' (Subgroup.closure {{ua, ub}} : Set Mat8ˣ) = Set.range mat2 ∧
    Nat.card (Subgroup.closure {{ua, ub}}) = 6 :=
  closed_list_eq_subgroup (by decide) a2 b2 2 2 (by decide) (by decide) p2_pows.1 p2_pows.2
    mat2 p2_inj actA2 actB2 pred2Arr p2_closed.1 p2_closed.2 p2_pred_ok

{mat3_block}

{fmt_pred_list("pred3Arr", pred3)}

private lemma p3_pows : a3 ^ 3 = 1 ∧ b3 ^ 3 = 1 := by
  refine ⟨by decide +kernel, by decide +kernel⟩

private lemma p3_inj : Function.Injective mat3 := by
  have h : (List.finRange 24 |>.map mat3).Nodup := by decide +kernel
  intro i j hij
  have hnodup := List.nodup_iff_injective_get.mp h
  have hi : i.1 < (List.finRange 24 |>.map mat3).length := by simp
  have hj : j.1 < (List.finRange 24 |>.map mat3).length := by simp
  have heq : (List.finRange 24 |>.map mat3).get ⟨i.1, hi⟩ = (List.finRange 24 |>.map mat3).get ⟨j.1, hj⟩ := by
    simpa using hij
  have := hnodup heq
  exact Fin.ext (by simpa using congrArg Fin.val this)

private lemma p3_closed : mat3 0 = 1 ∧ ∀ i : Fin 24, a3 * mat3 i = mat3 (actA3 i) ∧ b3 * mat3 i = mat3 (actB3 i) := by
  refine ⟨by decide +kernel, ?_⟩
  intro i; revert i; decide +kernel

private lemma p3_pred_ok : ∀ i : Fin 24, 0 < i.1 →
    let code := pred3Arr.getD i.1 0
    let p := code / 2
    ∃ hlt : p < i.1, (if code % 2 == 1 then actA3 ⟨p, lt_trans hlt i.2⟩ else actB3 ⟨p, lt_trans hlt i.2⟩) = i :=
  pred_ok_of_all actA3 actB3 pred3Arr (by decide +kernel)

theorem g3_eq_generated_group :
    let ua := unitOfPowEqOne a3 3 (by decide) p3_pows.1
    let ub := unitOfPowEqOne b3 3 (by decide) p3_pows.2
    Set.range mat3 = (Submonoid.closure {{a3, b3}} : Set Mat8) ∧
    Units.val '' (Subgroup.closure {{ua, ub}} : Set Mat8ˣ) = Set.range mat3 ∧
    Nat.card (Subgroup.closure {{ua, ub}}) = 24 :=
  closed_list_eq_subgroup (by decide) a3 b3 3 3 (by decide) (by decide) p3_pows.1 p3_pows.2
    mat3 p3_inj actA3 actB3 pred3Arr p3_closed.1 p3_closed.2 p3_pred_ok

end E8Braid_P2_P3

section E7_E6_Braid

abbrev Mat7 := Matrix (Fin 7) (Fin 7) ℤ
abbrev Mat6 := Matrix (Fin 6) (Fin 6) ℤ

{e7_block}

{e6_block}

{fmt_pred_list("pred96Arr", predE7)}

{fmt_pred_list("predE6Arr", predE6)}

private lemma e7_pows : a7 ^ 4 = 1 ∧ b7 ^ 4 = 1 := by
  simp only [a7, b7, pow7_eq]; exact ⟨by decide +kernel, by decide +kernel⟩

private lemma e7_inj : Function.Injective mat96 := by
  intro i j hij
  exact by_contra fun hne => g96_distinct i j hne hij

private lemma e7_pred_ok : ∀ i : Fin 96, 0 < i.1 →
    let code := pred96Arr.getD i.1 0
    let p := code / 2
    ∃ hlt : p < i.1, (if code % 2 == 1 then actA96 ⟨p, lt_trans hlt i.2⟩ else actB96 ⟨p, lt_trans hlt i.2⟩) = i :=
  pred_ok_of_all actA96 actB96 pred96Arr (by decide +kernel)

theorem e7_eq_generated_group :
    let ua := unitOfPowEqOne a7 4 (by decide) e7_pows.1
    let ub := unitOfPowEqOne b7 4 (by decide) e7_pows.2
    Set.range mat96 = (Submonoid.closure {{a7, b7}} : Set Mat7) ∧
    Units.val '' (Subgroup.closure {{ua, ub}} : Set Mat7ˣ) = Set.range mat96 ∧
    Nat.card (Subgroup.closure {{ua, ub}}) = 96 :=
  closed_list_eq_subgroup (by decide) a7 b7 4 4 (by decide) (by decide) e7_pows.1 e7_pows.2
    mat96 e7_inj actA96 actB96 pred96Arr g96_closed_all.1 g96_closed_all.2.2.2 e7_pred_ok

private lemma e6_pows : a6 ^ 3 = 1 ∧ b6 ^ 3 = 1 := by
  simp only [a6, b6, pow6_eq]; exact ⟨by decide +kernel, by decide +kernel⟩

private lemma e6_inj : Function.Injective mat24 := by
  intro i j hij
  exact by_contra fun hne => e6_clocks_braid_and_24.2.2.2.2.2.2.2.2.1 i j hne hij

private lemma e6_closed : mat24 0 = 1 ∧ ∀ i : Fin 24, a6 * mat24 i = mat24 (actA24 i) ∧ b6 * mat24 i = mat24 (actB24 i) :=
  ⟨e6_clocks_braid_and_24.2.2.2.2.2.1, e6_clocks_braid_and_24.2.2.2.2.2.2.2.2.2⟩

private lemma e6_pred_ok : ∀ i : Fin 24, 0 < i.1 →
    let code := predE6Arr.getD i.1 0
    let p := code / 2
    ∃ hlt : p < i.1, (if code % 2 == 1 then actA24 ⟨p, lt_trans hlt i.2⟩ else actB24 ⟨p, lt_trans hlt i.2⟩) = i :=
  pred_ok_of_all actA24 actB24 predE6Arr (by decide +kernel)

theorem e6_eq_generated_group :
    let ua := unitOfPowEqOne a6 3 (by decide) e6_pows.1
    let ub := unitOfPowEqOne b6 3 (by decide) e6_pows.2
    Set.range mat24 = (Submonoid.closure {{a6, b6}} : Set Mat6) ∧
    Units.val '' (Subgroup.closure {{ua, ub}} : Set Mat6ˣ) = Set.range mat24 ∧
    Nat.card (Subgroup.closure {{ua, ub}}) = 24 :=
  closed_list_eq_subgroup (by decide) a6 b6 3 3 (by decide) (by decide) e6_pows.1 e6_pows.2
    mat24 e6_inj actA24 actB24 predE6Arr e6_closed.1 e6_closed.2 e6_pred_ok

end E7_E6_Braid

section E8Braid_P5_600

abbrev Mat8'' := Matrix (Fin 8) (Fin 8) ℤ
def a5 : Mat8'' := Physics.Attach.Batch9.TickIsThreeClocks.W6
def b5 : Mat8'' := Physics.Attach.Batch9.HubLessTurn.H6

def unpackRow8' (w : Nat) (j : Fin 8) : ℤ :=
  let s : Nat := match j with | 0 => 1 | 1 => 16 | 2 => 256 | 3 => 4096 | 4 => 65536 | 5 => 1048576 | 6 => 16777216 | 7 => 268435456
  Int.ofNat ((w / s) % 16) - 8

{p5_mat_and_act.replace("unpackRow8", "unpackRow8'")}

{p5_chunks_and_thm}

{p5_key}

{p5_perm}

private lemma perm5_right_inv (i : Fin 600) : perm5 (invPerm5 i) = i := by
  revert i; decide +kernel

private lemma key5_sorted_strict : ∀ k : Fin 599, key5 (perm5 k.castSucc) < key5 (perm5 k.succ) := by
  decide +kernel

private lemma g5_inj : Function.Injective mat5 := by
  intro i j hij
  have hi : perm5 (invPerm5 i) = i := perm5_right_inv i
  have hj : perm5 (invPerm5 j) = j := perm5_right_inv j
  rw [← hi, ← hj] at hij ⊢
  have hk : key5 (perm5 (invPerm5 i)) = key5 (perm5 (invPerm5 j)) := by simp [key5, hij]
  have hmono : StrictMono (fun k : Fin 600 => key5 (perm5 k)) := Fin.strictMono_iff_lt_succ.mpr key5_sorted_strict
  exact congrArg perm5 (hmono.injective hk)

private lemma p5_pows : a5 ^ 5 = 1 ∧ b5 ^ 5 = 1 := by
  have ha : a5 = matOfFlat a5Flat := a5_eq_flat
  have hb : b5 = matOfFlat b5Flat := b5_eq_flat
  have h1 : (1 : Mat8'') = matOfFlat idFlat := one_eq_flat
  have ha5 : flatMul8 a5Flat (flatMul8 a5Flat (flatMul8 a5Flat (flatMul8 a5Flat a5Flat))) = idFlat := by decide +kernel
  have hb5 : flatMul8 b5Flat (flatMul8 b5Flat (flatMul8 b5Flat (flatMul8 b5Flat b5Flat))) = idFlat := by decide +kernel
  refine ⟨?_, ?_⟩
  · rw [pow_succ, pow_succ, pow_succ, pow_succ, pow_one, ha, flatMul8_matOfFlat, flatMul8_matOfFlat,
        flatMul8_matOfFlat, flatMul8_matOfFlat, ha5, ← h1]
  · rw [pow_succ, pow_succ, pow_succ, pow_succ, pow_one, hb, flatMul8_matOfFlat, flatMul8_matOfFlat,
        flatMul8_matOfFlat, flatMul8_matOfFlat, hb5, ← h1]

{fmt_pred_list("pred5Arr", pred600)}

private lemma pred5_chunk (c : Fin 24) (k : Fin 25) :
    let i : Fin 600 := ⟨c.1 * 25 + k.1, by omega⟩
    if i.1 == 0 then true else
    let code := pred5Arr.getD i.1 0
    let p := code / 2
    if hlt : p < i.1 then
      (if code % 2 == 1 then actA5 ⟨p, lt_trans hlt i.2⟩ else actB5 ⟨p, lt_trans hlt i.2⟩) == i
    else false := by
  revert c k; decide +kernel

private lemma p5_pred_ok : ∀ i : Fin 600, 0 < i.1 →
    let code := pred5Arr.getD i.1 0
    let p := code / 2
    ∃ hlt : p < i.1, (if code % 2 == 1 then actA5 ⟨p, lt_trans hlt i.2⟩ else actB5 ⟨p, lt_trans hlt i.2⟩) = i := by
  intro i hi
  let c : Fin 24 := ⟨i.1 / 25, by omega⟩
  let k : Fin 25 := ⟨i.1 % 25, Nat.mod_lt _ (by decide)⟩
  have hci : (⟨c.1 * 25 + k.1, by omega⟩ : Fin 600) = i := Fin.ext (by dsimp [c, k]; omega)
  have hj := pred5_chunk c k
  rw [hci] at hj
  have hnz : (i.1 == 0) = false := beq_false_of_ne (Nat.ne_of_gt hi)
  simp only [hnz, Bool.false_eq_true, ↓reduceIte] at hj
  by_cases hlt : pred5Arr.getD i.1 0 / 2 < i.1
  · rw [dif_pos hlt] at hj
    exact ⟨hlt, beq_iff_eq.mp hj⟩
  · rw [dif_neg hlt] at hj
    exact absurd hj Bool.false_ne_true

theorem g5_eq_generated_group :
    let ua := unitOfPowEqOne a5 5 (by decide) p5_pows.1
    let ub := unitOfPowEqOne b5 5 (by decide) p5_pows.2
    Set.range mat5 = (Submonoid.closure {{a5, b5}} : Set Mat8'') ∧
    Units.val '' (Subgroup.closure {{ua, ub}} : Set Mat8''ˣ) = Set.range mat5 ∧
    Nat.card (Subgroup.closure {{ua, ub}}) = 600 :=
  closed_list_eq_subgroup (by decide) a5 b5 5 5 (by decide) (by decide) p5_pows.1 p5_pows.2
    mat5 g5_inj actA5 actB5 pred5Arr g5_closed_all.1 g5_closed_all.2.2.2 p5_pred_ok

end E8Braid_P5_600

section Icosian_D_120

open E8Braid_P5_600 (flatMul8 matOfFlat matToList8 matToList8_inj flatMul8_matOfFlat idFlat one_eq_flat)

abbrev Mat8' := Matrix (Fin 8) (Fin 8) ℤ
def a5' : Mat8' := Physics.Attach.Batch9.TickIsThreeClocks.W6
def b5' : Mat8' := Physics.Attach.Batch9.HubLessTurn.H6
def a5Inv' : Mat8' := W24
def b5Inv' : Mat8' := H24
def uD : Mat8' := a5' * b5' * a5Inv' * b5Inv'
def vD : Mat8' := a5' * a5' * b5' * a5Inv' * a5Inv' * b5Inv'

def unpackRow8 (w : Nat) (j : Fin 8) : ℤ :=
  let s : Nat := match j with | 0 => 1 | 1 => 16 | 2 => 256 | 3 => 4096 | 4 => 65536 | 5 => 1048576 | 6 => 16777216 | 7 => 268435456
  Int.ofNat ((w / s) % 16) - 8

{icos_body}

{fmt_pred_list("predDArr", pred120)}

def flatMatD (i : Fin 120) : List ℤ := matToList8 (matD i)
def uDFlat : List ℤ := matToList8 (matD 1)
def vDFlat : List ℤ := matToList8 (matD 2)

private lemma matD_eq_matOfFlat (i : Fin 120) : matD i = matOfFlat (flatMatD i) := by
  apply matToList8_inj
  ext
  simp [flatMatD, matToList8, matOfFlat]

private lemma uD_eq_flat : uD = matOfFlat uDFlat := by
  apply matToList8_inj; decide

private lemma vD_eq_flat : vD = matOfFlat vDFlat := by
  apply matToList8_inj; decide

private lemma matD_0_flat : flatMatD 0 = idFlat := by decide +kernel

private lemma keyD_sorted_strict : ∀ k : Fin 119, keyD (permD k.castSucc) < keyD (permD k.succ) := by
  decide +kernel

private lemma permD_surj : ∀ i : Fin 120, permD (invPermD i) = i := by
  intro i; revert i; decide +kernel

private lemma D_inj : Function.Injective matD := by
  intro i j hij
  have hi : permD (invPermD i) = i := permD_surj i
  have hj : permD (invPermD j) = j := permD_surj j
  rw [← hi, ← hj] at hij ⊢
  have hk : keyD (permD (invPermD i)) = keyD (permD (invPermD j)) := by simp [keyD, hij]
  have hmono : StrictMono (fun k : Fin 120 => keyD (permD k)) := Fin.strictMono_iff_lt_succ.mpr keyD_sorted_strict
  exact congrArg permD (hmono.injective hk)

private lemma flatMul8_pow2 (x : List ℤ) : List ℤ := flatMul8 x x

private lemma D_pows : uD ^ 10 = 1 ∧ vD ^ 6 = 1 := by
  have hu2 : flatMul8 uDFlat uDFlat = flatMul8 uDFlat uDFlat := rfl
  have hu10 :
      let u2 := flatMul8 uDFlat uDFlat
      let u4 := flatMul8 u2 u2
      let u5 := flatMul8 uDFlat u4
      flatMul8 u5 u5 = idFlat := by decide +kernel
  have hv6 :
      let v2 := flatMul8 vDFlat vDFlat
      let v3 := flatMul8 vDFlat v2
      flatMul8 v3 v3 = idFlat := by decide +kernel
  refine ⟨?_, ?_⟩
  · have hpow : uD ^ 10 = (uD * (uD * uD) * (uD * uD)) * (uD * (uD * uD) * (uD * uD)) := by
      simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    rw [hpow, uD_eq_flat, flatMul8_matOfFlat, flatMul8_matOfFlat, flatMul8_matOfFlat, flatMul8_matOfFlat]
    · have : flatMul8 (flatMul8 uDFlat (flatMul8 (flatMul8 uDFlat uDFlat) (flatMul8 uDFlat uDFlat)))
                      (flatMul8 uDFlat (flatMul8 (flatMul8 uDFlat uDFlat) (flatMul8 uDFlat uDFlat))) = idFlat := hu10
      rw [this, ← one_eq_flat]
  · have hpow : vD ^ 6 = (vD * (vD * vD)) * (vD * (vD * vD)) := by
      simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    rw [hpow, vD_eq_flat, flatMul8_matOfFlat, flatMul8_matOfFlat, flatMul8_matOfFlat, flatMul8_matOfFlat]
    have : flatMul8 (flatMul8 vDFlat (flatMul8 vDFlat vDFlat))
                    (flatMul8 vDFlat (flatMul8 vDFlat vDFlat)) = idFlat := hv6
    rw [this, ← one_eq_flat]

private lemma D_closed_c0 : ∀ k : Fin 40,
    let i : Fin 120 := ⟨k.1, by omega⟩
    flatMul8 uDFlat (flatMatD i) = flatMatD (actUD i) ∧
    flatMul8 vDFlat (flatMatD i) = flatMatD (actVD i) := by
  intro k; revert k; decide +kernel

private lemma D_closed_c1 : ∀ k : Fin 40,
    let i : Fin 120 := ⟨40 + k.1, by omega⟩
    flatMul8 uDFlat (flatMatD i) = flatMatD (actUD i) ∧
    flatMul8 vDFlat (flatMatD i) = flatMatD (actVD i) := by
  intro k; revert k; decide +kernel

private lemma D_closed_c2 : ∀ k : Fin 40,
    let i : Fin 120 := ⟨80 + k.1, by omega⟩
    flatMul8 uDFlat (flatMatD i) = flatMatD (actUD i) ∧
    flatMul8 vDFlat (flatMatD i) = flatMatD (actVD i) := by
  intro k; revert k; decide +kernel

private lemma D_closed : matD 0 = 1 ∧ ∀ i : Fin 120, uD * matD i = matD (actUD i) ∧ vD * matD i = matD (actVD i) := by
  refine ⟨?_, fun i => ?_⟩
  · rw [matD_eq_matOfFlat 0, matD_0_flat, ← one_eq_flat]
  · let k : Fin 40 := ⟨i.1 % 40, Nat.mod_lt _ (by decide)⟩
    have hflat : flatMul8 uDFlat (flatMatD i) = flatMatD (actUD i) ∧
                 flatMul8 vDFlat (flatMatD i) = flatMatD (actVD i) := by
      rcases (show i.1 / 40 = 0 ∨ i.1 / 40 = 1 ∨ i.1 / 40 = 2 by omega) with h | h | h
      · have hi : (⟨k.1, by omega⟩ : Fin 120) = i := Fin.ext (by dsimp [k]; omega)
        rw [← hi]; exact D_closed_c0 k
      · have hi : (⟨40 + k.1, by omega⟩ : Fin 120) = i := Fin.ext (by dsimp [k]; omega)
        rw [← hi]; exact D_closed_c1 k
      · have hi : (⟨80 + k.1, by omega⟩ : Fin 120) = i := Fin.ext (by dsimp [k]; omega)
        rw [← hi]; exact D_closed_c2 k
    rw [matD_eq_matOfFlat i, matD_eq_matOfFlat (actUD i), matD_eq_matOfFlat (actVD i),
        uD_eq_flat, vD_eq_flat, flatMul8_matOfFlat, flatMul8_matOfFlat, hflat.1, hflat.2]
    exact ⟨rfl, rfl⟩

private lemma D_pred_ok : ∀ i : Fin 120, 0 < i.1 →
    let code := predDArr.getD i.1 0
    let p := code / 2
    ∃ hlt : p < i.1, (if code % 2 == 1 then actUD ⟨p, lt_trans hlt i.2⟩ else actVD ⟨p, lt_trans hlt i.2⟩) = i :=
  pred_ok_of_all actUD actVD predDArr (by decide +kernel)

theorem icosian_D_eq_generated_group :
    let ua := unitOfPowEqOne uD 10 (by decide) D_pows.1
    let ub := unitOfPowEqOne vD 6 (by decide) D_pows.2
    Set.range matD = (Submonoid.closure {{uD, vD}} : Set Mat8') ∧
    Units.val '' (Subgroup.closure {{ua, ub}} : Set Mat8'ˣ) = Set.range matD ∧
    Nat.card (Subgroup.closure {{ua, ub}}) = 120 :=
  closed_list_eq_subgroup (by decide) uD vD 10 6 (by decide) (by decide) D_pows.1 D_pows.2
    matD D_inj actUD actVD predDArr D_closed.1 D_closed.2 D_pred_ok

end Icosian_D_120

#print axioms closed_list_eq_subgroup
#print axioms g2_eq_generated_group
#print axioms g3_eq_generated_group
#print axioms e6_eq_generated_group
#print axioms e7_eq_generated_group
#print axioms icosian_D_eq_generated_group
#print axioms g5_eq_generated_group

end Physics.Attach.Batch15.ListsAreTheGroups
'''

out_path = ROOT / "Physics/Tick/ListsAreTheGroups.lean"
out_path.write_text(lean_src)
print(f"Wrote {out_path} ({len(lean_src.splitlines())} lines)")
