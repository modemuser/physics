#!/usr/bin/env python3
"""Generate Physics/Tick/TheStoreysBraid.lean from dump_partA.json and dump_g7_C4.json."""
import json
from pathlib import Path

ROOT = Path("<local-path>")
dA = json.load(open(ROOT / "sims/batch14/DataDump/dump_partA.json"))
dG = json.load(open(ROOT / "sims/batch14/DataDump/dump_g7_C4.json"))

def fmt_mat(M, indent="  "):
    rows = []
    for r in M:
        rows.append("![" + ", ".join(str(x) for x in r) + "]")
    return "![\n" + indent + (",\n" + indent).join(rows) + "]"

def key_of(M):
    return tuple(x for r in M for x in r)

mats96 = dA["mats96"]
# Sort keys for O(96) strict monotonicity proof!
indexed96 = sorted([(key_of(m), i) for i, m in enumerate(mats96)])
perm96 = [i for _, i in indexed96]
inv96 = [0] * 96
for pos, idx in enumerate(perm96):
    inv96[idx] = pos
# Verify strictly increasing keys
for k in range(95):
    assert indexed96[k][0] < indexed96[k + 1][0]

mats24 = dA["mats24"]
indexed24 = sorted([(key_of(m), i) for i, m in enumerate(mats24)])
perm24 = [i for _, i in indexed24]
inv24 = [0] * 24
for pos, idx in enumerate(perm24):
    inv24[idx] = pos
for k in range(23):
    assert indexed24[k][0] < indexed24[k + 1][0]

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
* Transcribed `96`-element and `24`-element matrix lists and action tables from `DataDump/dump.py`,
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

lines.append("def C7 : Mat7 := " + fmt_mat([
    [ 2,  0, -1,  0,  0,  0,  0],
    [ 0,  2,  0, -1,  0,  0,  0],
    [-1,  0,  2, -1,  0,  0,  0],
    [ 0, -1, -1,  2, -1,  0,  0],
    [ 0,  0,  0, -1,  2, -1,  0],
    [ 0,  0,  0,  0, -1,  2, -1],
    [ 0,  0,  0,  0,  0, -1,  2],
]))
lines.append("def W7 : Mat7 := " + fmt_mat(dA["W7i"]))
lines.append("def H7 : Mat7 := " + fmt_mat(dA["H7i"]))
lines.append("def g7 : Mat7 := " + fmt_mat(dG["g7"]))
lines.append("def g7Inv : Mat7 := " + fmt_mat(dG["g7_inv"]))
lines.append("def a7 : Mat7 := W7 ^ 3")
lines.append("def b7 : Mat7 := H7 ^ 3")
lines.append("def b7Inv : Mat7 := H7 ^ 9")

lines.append("def W6 : Mat6 := " + fmt_mat(dA["W6i"]))
lines.append("def H6 : Mat6 := " + fmt_mat(dA["H6i"]))
lines.append("def a6 : Mat6 := W6 ^ 2")
lines.append("def b6 : Mat6 := H6 ^ 2")

lines.append("\ndef mat96List : List Mat7 := [\n  " + ",\n  ".join(fmt_mat(m, "    ") for m in mats96) + "\n]")
lines.append("def mat96 (i : Fin 96) : Mat7 := mat96List.getD i.1 1")
lines.append("def actA96Arr : List (Fin 96) := " + str(dA["actA96"]))
lines.append("def actB96Arr : List (Fin 96) := " + str(dA["actB96"]))
lines.append("def actA96 (i : Fin 96) : Fin 96 := actA96Arr.getD i.1 0")
lines.append("def actB96 (i : Fin 96) : Fin 96 := actB96Arr.getD i.1 0")
lines.append("def perm96Arr : List (Fin 96) := " + str(perm96))
lines.append("def invPerm96Arr : List (Fin 96) := " + str(inv96))
lines.append("def perm96 (i : Fin 96) : Fin 96 := perm96Arr.getD i.1 0")
lines.append("def invPerm96 (i : Fin 96) : Fin 96 := invPerm96Arr.getD i.1 0")

lines.append("""
def key96 (i : Fin 96) : List ℤ :=
  (List.finRange 7).flatMap fun r => (List.finRange 7).map fun c => mat96 i r c

private lemma perm96_right_inv (i : Fin 96) : perm96 (invPerm96 i) = i := by
  revert i; decide +kernel

private lemma key96_sorted : ∀ k : Fin 95, key96 (perm96 k.castSucc) < key96 (perm96 k.succ) := by
  decide +kernel

theorem g96_distinct : ∀ i j : Fin 96, i ≠ j → mat96 i ≠ mat96 j := by
  intro i j hij hmat
  have hi : perm96 (invPerm96 i) = i := perm96_right_inv i
  have hj : perm96 (invPerm96 j) = j := perm96_right_inv j
  rw [← hi, ← hj] at hij hmat
  have hab : invPerm96 i ≠ invPerm96 j := fun h => hij (congrArg perm96 h)
  have hk : key96 (perm96 (invPerm96 i)) = key96 (perm96 (invPerm96 j)) := by simp [key96, hmat]
  exact hab ((Fin.strictMono_iff_lt_succ.mpr key96_sorted).injective hk)
""")

lines.append("""
theorem e7_clocks_braid :
    W7 ^ 12 = 1 ∧ W7 ^ 4 ≠ 1 ∧ W7 ^ 6 ≠ 1 ∧
    H7 ^ 12 = 1 ∧ H7 ^ 4 ≠ 1 ∧ H7 ^ 6 ≠ 1 ∧
    a7 ^ 4 = 1 ∧ a7 ^ 2 ≠ 1 ∧
    b7 ^ 4 = 1 ∧ b7 ^ 2 ≠ 1 ∧
    a7 * b7 * a7 = b7 * a7 * b7 ∧
    a7 * b7Inv * a7 ≠ b7Inv * a7 * b7Inv := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem e7_conjugator_W7_H7 :
    g7 * g7Inv = 1 ∧ g7Inv * g7 = 1 ∧ g7 * W7 = H7 * g7 ∧ g7ᵀ * C7 * g7 = C7 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private lemma g96_closed_c0 :
    mat96 0 = 1 ∧ mat96 1 = a7 ∧ mat96 2 = b7 ∧
    (∀ k : Fin 32, let i : Fin 96 := ⟨k.1, by omega⟩; a7 * mat96 i = mat96 (actA96 i) ∧ b7 * mat96 i = mat96 (actB96 i)) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private lemma g96_closed_c1 :
    ∀ k : Fin 32, let i : Fin 96 := ⟨32 + k.1, by omega⟩; a7 * mat96 i = mat96 (actA96 i) ∧ b7 * mat96 i = mat96 (actB96 i) := by
  decide +kernel

private lemma g96_closed_c2 :
    ∀ k : Fin 32, let i : Fin 96 := ⟨64 + k.1, by omega⟩; a7 * mat96 i = mat96 (actA96 i) ∧ b7 * mat96 i = mat96 (actB96 i) := by
  decide +kernel

theorem g96_closed_all :
    mat96 0 = 1 ∧ mat96 1 = a7 ∧ mat96 2 = b7 ∧
    (∀ i : Fin 96, a7 * mat96 i = mat96 (actA96 i) ∧ b7 * mat96 i = mat96 (actB96 i)) := by
  refine ⟨g96_closed_c0.1, g96_closed_c0.2.1, g96_closed_c0.2.2, fun i => ?_⟩
  by_cases h1 : i.1 < 32
  · exact g96_closed_c0.2.2.2 ⟨i.1, h1⟩
  · by_cases h2 : i.1 < 64
    · have := g96_closed_c1 ⟨i.1 - 32, by omega⟩
      convert this using 2 <;> exact Fin.ext (by omega)
    · have := g96_closed_c2 ⟨i.1 - 64, by omega⟩
      convert this using 2 <;> exact Fin.ext (by omega)

def centre96 : List (Fin 96) := [0, 42, 79, 93]

theorem g96_centre_order_4 :
    centre96.length = 4 ∧ centre96.Nodup ∧
    (∀ i : Fin 96, (mat96 i * a7 = a7 * mat96 i ∧ mat96 i * b7 = b7 * mat96 i) ↔ i ∈ centre96) := by
  refine ⟨by decide, by decide, ?_⟩
  have h : (List.finRange 96).all (fun i =>
      decide ((mat96 i * a7 == a7 * mat96 i && mat96 i * b7 == b7 * mat96 i) = centre96.contains i)) = true := by
    decide +kernel
  intro i
  have hi := List.all_eq_true.mp h i (List.mem_finRange i)
  simp only [decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq, List.elem_eq_mem] at hi
  constructor
  · intro ⟨h1, h2⟩
    have : (mat96 i * a7 == a7 * mat96 i && mat96 i * b7 == b7 * mat96 i) = true := by simp [h1, h2]
    rw [hi] at this
    exact decide_eq_true_iff.mp this
  · intro hmem
    have : centre96.contains i = true := decide_eq_true_iff.mpr hmem
    rw [← hi] at this
    simp only [Bool.and_eq_true, beq_iff_eq] at this
    exact this
""")

lines.append("\ndef mat24List : List Mat6 := [\n  " + ",\n  ".join(fmt_mat(m, "    ") for m in mats24) + "\n]")
lines.append("def mat24 (i : Fin 24) : Mat6 := mat24List.getD i.1 1")
lines.append("def actA24Arr : List (Fin 24) := " + str(dA["actA24"]))
lines.append("def actB24Arr : List (Fin 24) := " + str(dA["actB24"]))
lines.append("def actA24 (i : Fin 24) : Fin 24 := actA24Arr.getD i.1 0")
lines.append("def actB24 (i : Fin 24) : Fin 24 := actB24Arr.getD i.1 0")
lines.append("def perm24Arr : List (Fin 24) := " + str(perm24))
lines.append("def invPerm24Arr : List (Fin 24) := " + str(inv24))
lines.append("def perm24 (i : Fin 24) : Fin 24 := perm24Arr.getD i.1 0")
lines.append("def invPerm24 (i : Fin 24) : Fin 24 := invPerm24Arr.getD i.1 0")

lines.append("""
def key24 (i : Fin 24) : List ℤ :=
  (List.finRange 6).flatMap fun r => (List.finRange 6).map fun c => mat24 i r c

private lemma perm24_right_inv (i : Fin 24) : perm24 (invPerm24 i) = i := by
  revert i; decide +kernel

private lemma key24_sorted : ∀ k : Fin 23, key24 (perm24 k.castSucc) < key24 (perm24 k.succ) := by
  decide +kernel

theorem e6_clocks_braid_and_24 :
    W6 ^ 6 = 1 ∧ H6 ^ 6 = 1 ∧ a6 ^ 3 = 1 ∧ b6 ^ 3 = 1 ∧ a6 * b6 * a6 = b6 * a6 * b6 ∧
    mat24 0 = 1 ∧ mat24 1 = a6 ∧ mat24 2 = b6 ∧
    (∀ i j : Fin 24, i ≠ j → mat24 i ≠ mat24 j) ∧
    (∀ i : Fin 24, a6 * mat24 i = mat24 (actA24 i) ∧ b6 * mat24 i = mat24 (actB24 i)) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel, ?_, by decide +kernel⟩
  intro i j hij hmat
  have hi : perm24 (invPerm24 i) = i := perm24_right_inv i
  have hj : perm24 (invPerm24 j) = j := perm24_right_inv j
  rw [← hi, ← hj] at hij hmat
  have hab : invPerm24 i ≠ invPerm24 j := fun h => hij (congrArg perm24 h)
  have hk : key24 (perm24 (invPerm24 i)) = key24 (perm24 (invPerm24 j)) := by simp [key24, hmat]
  exact hab ((Fin.strictMono_iff_lt_succ.mpr key24_sorted).injective hk)

#print axioms e7_clocks_braid
#print axioms e7_conjugator_W7_H7
#print axioms g96_distinct
#print axioms g96_closed_all
#print axioms g96_centre_order_4
#print axioms e6_clocks_braid_and_24

end Physics.Attach.Batch14.TheStoreysBraid
""")

(ROOT / "Physics/Tick/TheStoreysBraid.lean").write_text("\n".join(lines))
print("Wrote TheStoreysBraid.lean")
