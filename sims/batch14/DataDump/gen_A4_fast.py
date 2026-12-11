#!/usr/bin/env python3
"""Generate fast A4 TheStoreysBraid.lean using flat List Int pattern-match tables
(zero ![...] vecCons overhead on 96/24 matrices, lifting cleanly to Matrix (Fin n) (Fin n) Z)."""
import json
from pathlib import Path

ROOT = Path("<local-path>")
dA = json.loads((ROOT / "sims/batch14/DataDump/dump_partA.json").read_text())
dg = json.loads((ROOT / "sims/batch14/DataDump/dump_g7_C4.json").read_text())

def fmt_mat(M):
    return "![" + ", ".join("![" + ", ".join(str(x) for x in row) + "]" for row in M) + "]"

def fmt_flat(M):
    return "[" + ", ".join(str(x) for row in M for x in row) + "]"

def build_perm_sorted(mats):
    n = len(mats)
    keys = [[x for row in M for x in row] for M in mats]
    perm = sorted(range(n), key=lambda idx: keys[idx])
    inv = [0]*n
    for pos, idx in enumerate(perm):
        inv[idx] = pos
    return perm, inv

perm96, invPerm96 = build_perm_sorted(dA["mats96"])
perm24, invPerm24 = build_perm_sorted(dA["mats24"])

lines = []
lines.append("""import Mathlib

/-! **Rests on:** TOWER, MATH. (Names: `PREMISES.md`.) -/

/-!
# The storeys' braid (`A4 TheStoreysBraid`)

File of `Physics/Attach/Batch14/`. Formalises `CRY-1103` (`sims/run1862/run.py`):
* `E7`'s intrinsic turn `W7` and hub-less turn `H7` (`7 × 7` integer matrices on `E7`'s simple
  roots, order `12`): `a7 = W7^3`, `b7 = H7^3` have order `4`, satisfy `a7 * b7 * a7 = b7 * a7 * b7`
  while `(a7, b7⁻¹)` does not braid, generate a closed list `mat96` of `96` distinct matrices
  with exact centre of order `4` (`centre96 = [0, 42, 79, 93]`).
* Explicit `21`-reflection `W(E7)` conjugator `g7` (`g7 * g7Inv = 1` and `g7 * W7 = H7 * g7`).
* `E6`'s intrinsic turn `W6` and hub-less turn `H6` (`6 × 6` integer matrices, order `6`):
  `a6 = W6^2`, `b6 = H6^2` have order `3`, braid (`a6 * b6 * a6 = b6 * a6 * b6`), and generate
  a closed list `mat24` of `24` distinct matrices.

**Put in (named, not derived).**
* Outward reflection order (`W7`, `W6`) and hub-less turns (`H7`, `H6`) from `sims/run1862/run.py`.
* Transcribed `96`-element and `24`-element matrix tables and action tables from `DataDump/dump.py`,
  and `21`-reflection conjugator `g7` from `DataDump/find_g7.py`; Lean checks every identity directly.

**Shown (exact `7 × 7` and `6 × 6` integer matrix identities; no `sorry`, no `axiom`, no `native_decide`).**
1. `e7_clocks_braid`: `W7^12 = 1`, `H7^12 = 1`, `a7^4 = 1`, `b7^4 = 1`, `a7 * b7 * a7 = b7 * a7 * b7`,
   and `a7 * b7Inv * a7 ≠ b7Inv * a7 * b7Inv`.
2. `e7_conjugator_W7_H7`: `g7 * g7Inv = 1`, `g7Inv * g7 = 1`, `g7 * W7 = H7 * g7`, and `g7^T * C7 * g7 = C7`.
3. `g96_distinct`, `g96_closed_all`: all `96` matrices of `⟨a7, b7⟩` are pairwise distinct and closed
   under left multiplication by `a7` and `b7`.
4. `g96_centre_order_4`: the `4` elements in `centre96` commute with `a7, b7` and the remaining `92` do not.
5. `e6_clocks_braid_and_24`: `W6^6 = 1`, `H6^6 = 1`, `a6^3 = 1`, `b6^3 = 1`, `a6 * b6 * a6 = b6 * a6 * b6`,
   and the `24` matrices of `⟨a6, b6⟩` are pairwise distinct and closed under `a6, b6`.

**What is NOT shown.**
* Explicit isomorphism of `⟨a7, b7⟩` with the complex reflection group `G_8` or `⟨a6, b6⟩` with `SL(2, 3)`.
* Outward reflection order only.
-/

namespace Physics.Attach.Batch14.TheStoreysBraid

open Matrix

set_option maxHeartbeats 8000000

abbrev Mat7 := Matrix (Fin 7) (Fin 7) ℤ
abbrev Mat6 := Matrix (Fin 6) (Fin 6) ℤ
""")
C7 = [[2, 0, -1, 0, 0, 0, 0], [0, 2, 0, -1, 0, 0, 0], [-1, 0, 2, -1, 0, 0, 0], [0, -1, -1, 2, -1, 0, 0], [0, 0, 0, -1, 2, -1, 0], [0, 0, 0, 0, -1, 2, -1], [0, 0, 0, 0, 0, -1, 2]]
lines.append("""
def C7 : Mat7 := """ + fmt_mat(C7) + """
def W7 : Mat7 := """ + fmt_mat(dA["W7i"]) + """
def H7 : Mat7 := """ + fmt_mat(dA["H7i"]) + """
def g7 : Mat7 := """ + fmt_mat(dg["g7"]) + """
def g7Inv : Mat7 := """ + fmt_mat(dg["g7_inv"]) + """
def a7 : Mat7 := W7 ^ 3
def b7 : Mat7 := H7 ^ 3
def b7Inv : Mat7 := H7 ^ 9
def W6 : Mat6 := """ + fmt_mat(dA["W6i"]) + """
def H6 : Mat6 := """ + fmt_mat(dA["H6i"]) + """
def a6 : Mat6 := W6 ^ 2
def b6 : Mat6 := H6 ^ 2
""")

# Fast O(1)-dispatch flat representations for 7x7 and 6x6!
lines.append("""
def mul7 (A B : Mat7) : Mat7 := Matrix.of fun r c =>
  A r 0 * B 0 c + A r 1 * B 1 c + A r 2 * B 2 c + A r 3 * B 3 c +
  A r 4 * B 4 c + A r 5 * B 5 c + A r 6 * B 6 c

private lemma mul7_eq (A B : Mat7) : A * B = mul7 A B := by
  ext r c; simp [Matrix.mul_apply, Fin.sum_univ_succ, mul7]; ring

def pow7 (A : Mat7) : ℕ → Mat7
  | 0 => 1
  | n + 1 => mul7 A (pow7 A n)

private lemma pow7_eq (A : Mat7) (n : ℕ) : A ^ n = pow7 A n := by
  induction n with
  | zero => rfl
  | succ k ih => rw [pow_succ', ih, mul7_eq]; rfl

def flat96 (i : Fin 96) : List ℤ := match i.1 with
""")
for idx, M in enumerate(dA["mats96"]):
    lines.append(f"  | {idx} => {fmt_flat(M)}")
lines.append("  | _ => []")

lines.append("""
def mat96 (i : Fin 96) : Mat7 :=
  let v := flat96 i
  Matrix.of fun r c => v.getD (7 * r.1 + c.1) 0

def actA96Arr : List (Fin 96) := """ + str(dA["actA96"]) + """
def actB96Arr : List (Fin 96) := """ + str(dA["actB96"]) + """
def actA96 (i : Fin 96) : Fin 96 := actA96Arr.getD i.1 0
def actB96 (i : Fin 96) : Fin 96 := actB96Arr.getD i.1 0
def perm96Arr : List (Fin 96) := """ + str(perm96) + """
def invPerm96Arr : List (Fin 96) := """ + str(invPerm96) + """
def perm96 (i : Fin 96) : Fin 96 := perm96Arr.getD i.1 0
def invPerm96 (i : Fin 96) : Fin 96 := invPerm96Arr.getD i.1 0

def dot7 (a b : List ℤ) (r c : ℕ) : ℤ :=
  a.getD (7 * r) 0 * b.getD c 0 +
  a.getD (7 * r + 1) 0 * b.getD (7 + c) 0 +
  a.getD (7 * r + 2) 0 * b.getD (14 + c) 0 +
  a.getD (7 * r + 3) 0 * b.getD (21 + c) 0 +
  a.getD (7 * r + 4) 0 * b.getD (28 + c) 0 +
  a.getD (7 * r + 5) 0 * b.getD (35 + c) 0 +
  a.getD (7 * r + 6) 0 * b.getD (42 + c) 0

def flatMul7 (a b : List ℤ) : List ℤ :=
  [ """ + ", ".join(f"dot7 a b {r} {c}" for r in range(7) for c in range(7)) + """ ]

private lemma flatMul7_len (a b : List ℤ) : (flatMul7 a b).length = 49 := rfl

private lemma flatMul7_correct (a b c : List ℤ) (h : flatMul7 a b = c) :
    mul7 (Matrix.of fun r k => a.getD (7 * r.1 + k.1) 0)
         (Matrix.of fun k col => b.getD (7 * k.1 + col.1) 0) =
         Matrix.of fun r col => c.getD (7 * r.1 + col.1) 0 := by
  ext r col
  have hc : (flatMul7 a b).getD (7 * r.1 + col.1) 0 = c.getD (7 * r.1 + col.1) 0 := by rw [h]
  fin_cases r <;> fin_cases col <;> (dsimp [mul7, dot7, flatMul7] at hc ⊢; exact hc)

private lemma flat96_len (i : Fin 96) : (flat96 i).length = 49 := by
  revert i; decide +kernel

private lemma getD_eq_of_eq_len49 (a b : List ℤ) (ha : a.length = 49) (hb : b.length = 49)
    (h : ∀ r c : Fin 7, a.getD (7 * r.1 + c.1) 0 = b.getD (7 * r.1 + c.1) 0) : a = b := by
  apply List.ext_getElem (by omega)
  intro k hk1 hk2
  let r : Fin 7 := ⟨k / 7, by omega⟩
  let c : Fin 7 := ⟨k % 7, by omega⟩
  have hrc := h r c
  have hidx : 7 * r.1 + c.1 = k := by simp [r, c]; omega
  rw [hidx] at hrc
  simpa [List.getD, List.getElem?_eq_getElem hk1, List.getElem?_eq_getElem hk2] using hrc

private lemma perm96_right_inv (i : Fin 96) : perm96 (invPerm96 i) = i := by
  revert i; decide +kernel

private lemma flat96_sorted : StrictMono (fun k : Fin 96 => flat96 (perm96 k)) :=
  Fin.strictMono_iff_lt_succ.mpr (by decide +kernel)

theorem g96_distinct : ∀ i j : Fin 96, i ≠ j → mat96 i ≠ mat96 j := by
  intro i j hij hmat
  have hi : perm96 (invPerm96 i) = i := perm96_right_inv i
  have hj : perm96 (invPerm96 j) = j := perm96_right_inv j
  rw [← hi, ← hj] at hij hmat
  have hab : invPerm96 i ≠ invPerm96 j := fun h => hij (congrArg perm96 h)
  have hget : ∀ r c : Fin 7,
      (flat96 (perm96 (invPerm96 i))).getD (7 * r.1 + c.1) 0 =
      (flat96 (perm96 (invPerm96 j))).getD (7 * r.1 + c.1) 0 := by
    intro r c
    exact congrArg (fun M : Mat7 => M r c) hmat
  have hk := getD_eq_of_eq_len49 _ _ (flat96_len _) (flat96_len _) hget
  exact hab (flat96_sorted.injective hk)

theorem e7_clocks_braid :
    W7 ^ 12 = 1 ∧ W7 ^ 4 ≠ 1 ∧ W7 ^ 6 ≠ 1 ∧
    H7 ^ 12 = 1 ∧ H7 ^ 4 ≠ 1 ∧ H7 ^ 6 ≠ 1 ∧
    a7 ^ 4 = 1 ∧ a7 ^ 2 ≠ 1 ∧
    b7 ^ 4 = 1 ∧ b7 ^ 2 ≠ 1 ∧
    a7 * b7 * a7 = b7 * a7 * b7 ∧
    a7 * b7Inv * a7 ≠ b7Inv * a7 * b7Inv := by
  simp only [a7, b7, b7Inv, pow7_eq, mul7_eq]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem e7_conjugator_W7_H7 :
    g7 * g7Inv = 1 ∧ g7Inv * g7 = 1 ∧ g7 * W7 = H7 * g7 ∧ g7ᵀ * C7 * g7 = C7 := by
  simp only [mul7_eq]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private lemma flat_init :
    mat96 0 = 1 ∧ mat96 1 = a7 ∧ mat96 2 = b7 := by
  simp only [a7, b7, pow7_eq]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private lemma flat96_closed_all :
    ∀ i : Fin 96, flatMul7 (flat96 1) (flat96 i) = flat96 (actA96 i) ∧
                  flatMul7 (flat96 2) (flat96 i) = flat96 (actB96 i) := by
  intro i; revert i; decide +kernel

theorem g96_closed_all :
    mat96 0 = 1 ∧ mat96 1 = a7 ∧ mat96 2 = b7 ∧
    (∀ i : Fin 96, a7 * mat96 i = mat96 (actA96 i) ∧ b7 * mat96 i = mat96 (actB96 i)) := by
  refine ⟨flat_init.1, flat_init.2.1, flat_init.2.2, fun i => ?_⟩
  rw [← flat_init.2.1, ← flat_init.2.2, mul7_eq, mul7_eq]
  have h := flat96_closed_all i
  exact ⟨flatMul7_correct _ _ _ h.1, flatMul7_correct _ _ _ h.2⟩

def centre96 : List (Fin 96) := [0, 42, 79, 93]

private lemma flat96_centre :
    ∀ i : Fin 96, (flatMul7 (flat96 i) (flat96 1) == flatMul7 (flat96 1) (flat96 i) &&
                   flatMul7 (flat96 i) (flat96 2) == flatMul7 (flat96 2) (flat96 i)) =
                  centre96.contains i := by
  intro i; revert i; decide +kernel

theorem g96_centre_order_4 :
    centre96.length = 4 ∧ centre96.Nodup ∧
    (∀ i : Fin 96, (mat96 i * a7 = a7 * mat96 i ∧ mat96 i * b7 = b7 * mat96 i) ↔ i ∈ centre96) := by
  refine ⟨by decide, by decide, fun i => ?_⟩
  have h := flat96_centre i
  rw [← flat_init.2.1, ← flat_init.2.2, mul7_eq, mul7_eq, mul7_eq, mul7_eq]
  have hfA := flatMul7_correct (flat96 i) (flat96 1) (flatMul7 (flat96 i) (flat96 1)) rfl
  have hfA2 := flatMul7_correct (flat96 1) (flat96 i) (flatMul7 (flat96 1) (flat96 i)) rfl
  have hfB := flatMul7_correct (flat96 i) (flat96 2) (flatMul7 (flat96 i) (flat96 2)) rfl
  have hfB2 := flatMul7_correct (flat96 2) (flat96 i) (flatMul7 (flat96 2) (flat96 i)) rfl
  have hl1 : (flatMul7 (flat96 i) (flat96 1)).length = 49 := flatMul7_len _ _
  have hl2 : (flatMul7 (flat96 1) (flat96 i)).length = 49 := flatMul7_len _ _
  have hl3 : (flatMul7 (flat96 i) (flat96 2)).length = 49 := flatMul7_len _ _
  have hl4 : (flatMul7 (flat96 2) (flat96 i)).length = 49 := flatMul7_len _ _
  constructor
  · intro ⟨h1, h2⟩
    have e1 : flatMul7 (flat96 i) (flat96 1) = flatMul7 (flat96 1) (flat96 i) :=
      getD_eq_of_eq_len49 _ _ hl1 hl2 fun r c => congrArg (fun M : Mat7 => M r c) (hfA.symm.trans (h1.trans hfA2))
    have e2 : flatMul7 (flat96 i) (flat96 2) = flatMul7 (flat96 2) (flat96 i) :=
      getD_eq_of_eq_len49 _ _ hl3 hl4 fun r c => congrArg (fun M : Mat7 => M r c) (hfB.symm.trans (h2.trans hfB2))
    have ht : centre96.contains i = true := by rw [← h]; simp [e1, e2]
    exact List.elem_iff.mp ht
  · intro hmem
    have ht : centre96.contains i = true := List.elem_iff.mpr hmem
    rw [← h] at ht
    simp only [Bool.and_eq_true, beq_iff_eq] at ht
    exact ⟨by rw [hfA, hfA2, ht.1], by rw [hfB, hfB2, ht.2]⟩
""")

# 6x6 section (also flat O(1) match + flatMul6)
lines.append("""
def mul6 (A B : Mat6) : Mat6 := Matrix.of fun r c =>
  A r 0 * B 0 c + A r 1 * B 1 c + A r 2 * B 2 c +
  A r 3 * B 3 c + A r 4 * B 4 c + A r 5 * B 5 c

private lemma mul6_eq (A B : Mat6) : A * B = mul6 A B := by
  ext r c; simp [Matrix.mul_apply, Fin.sum_univ_succ, mul6]; ring

def pow6 (A : Mat6) : ℕ → Mat6
  | 0 => 1
  | n + 1 => mul6 A (pow6 A n)

private lemma pow6_eq (A : Mat6) (n : ℕ) : A ^ n = pow6 A n := by
  induction n with
  | zero => rfl
  | succ k ih => rw [pow_succ', ih, mul6_eq]; rfl

def flat24 (i : Fin 24) : List ℤ := match i.1 with
""")
for idx, M in enumerate(dA["mats24"]):
    lines.append(f"  | {idx} => {fmt_flat(M)}")
lines.append("  | _ => []")

lines.append("""
def mat24 (i : Fin 24) : Mat6 :=
  let v := flat24 i
  Matrix.of fun r c => v.getD (6 * r.1 + c.1) 0

def actA24Arr : List (Fin 24) := """ + str(dA["actA24"]) + """
def actB24Arr : List (Fin 24) := """ + str(dA["actB24"]) + """
def actA24 (i : Fin 24) : Fin 24 := actA24Arr.getD i.1 0
def actB24 (i : Fin 24) : Fin 24 := actB24Arr.getD i.1 0
def perm24Arr : List (Fin 24) := """ + str(perm24) + """
def invPerm24Arr : List (Fin 24) := """ + str(invPerm24) + """
def perm24 (i : Fin 24) : Fin 24 := perm24Arr.getD i.1 0
def invPerm24 (i : Fin 24) : Fin 24 := invPerm24Arr.getD i.1 0

private lemma flat24_len (i : Fin 24) : (flat24 i).length = 36 := by
  revert i; decide +kernel

private lemma getD_eq_of_eq_len36 (a b : List ℤ) (ha : a.length = 36) (hb : b.length = 36)
    (h : ∀ r c : Fin 6, a.getD (6 * r.1 + c.1) 0 = b.getD (6 * r.1 + c.1) 0) : a = b := by
  apply List.ext_getElem (by omega)
  intro k hk1 hk2
  let r : Fin 6 := ⟨k / 6, by omega⟩
  let c : Fin 6 := ⟨k % 6, by omega⟩
  have hrc := h r c
  have hidx : 6 * r.1 + c.1 = k := by simp [r, c]; omega
  rw [hidx] at hrc
  simpa [List.getD, List.getElem?_eq_getElem hk1, List.getElem?_eq_getElem hk2] using hrc

private lemma perm24_right_inv (i : Fin 24) : perm24 (invPerm24 i) = i := by
  revert i; decide +kernel

private lemma flat24_sorted : StrictMono (fun k : Fin 24 => flat24 (perm24 k)) :=
  Fin.strictMono_iff_lt_succ.mpr (by decide +kernel)

theorem e6_clocks_braid_and_24 :
    W6 ^ 6 = 1 ∧ H6 ^ 6 = 1 ∧ a6 ^ 3 = 1 ∧ b6 ^ 3 = 1 ∧ a6 * b6 * a6 = b6 * a6 * b6 ∧
    mat24 0 = 1 ∧ mat24 1 = a6 ∧ mat24 2 = b6 ∧
    (∀ i j : Fin 24, i ≠ j → mat24 i ≠ mat24 j) ∧
    (∀ i : Fin 24, a6 * mat24 i = mat24 (actA24 i) ∧ b6 * mat24 i = mat24 (actB24 i)) := by
  simp only [a6, b6, pow6_eq, mul6_eq]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel, ?_, by decide +kernel⟩
  intro i j hij hmat
  have hi : perm24 (invPerm24 i) = i := perm24_right_inv i
  have hj : perm24 (invPerm24 j) = j := perm24_right_inv j
  rw [← hi, ← hj] at hij hmat
  have hab : invPerm24 i ≠ invPerm24 j := fun h => hij (congrArg perm24 h)
  have hget : ∀ r c : Fin 6,
      (flat24 (perm24 (invPerm24 i))).getD (6 * r.1 + c.1) 0 =
      (flat24 (perm24 (invPerm24 j))).getD (6 * r.1 + c.1) 0 := fun r c => congrArg (fun M : Mat6 => M r c) hmat
  have hk := getD_eq_of_eq_len36 _ _ (flat24_len _) (flat24_len _) hget
  exact hab (flat24_sorted.injective hk)

#print axioms e7_clocks_braid
#print axioms e7_conjugator_W7_H7
#print axioms g96_distinct
#print axioms g96_closed_all
#print axioms g96_centre_order_4
#print axioms e6_clocks_braid_and_24

end Physics.Attach.Batch14.TheStoreysBraid
""")

out_path = ROOT / "Physics/Tick/TheStoreysBraid.lean"
out_path.write_text("\n".join(lines))
print("Wrote", out_path)
