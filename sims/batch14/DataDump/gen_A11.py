#!/usr/bin/env python3
"""Generate standalone Physics/Tick/BraidGroupSixHundredClosed.lean for A11."""
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
SRC = (ROOT / "Physics/Tick/TheBraidGroupsOfTheClocks.lean").read_text()

# Extract mat5Rows0..23, actA5Arr, actB5Arr, z5Indices verbatim
blocks = []
for c in range(24):
    m = re.search(rf"(def mat5Rows{c} : List Nat := \[.*?\n\])", SRC, re.S)
    assert m, f"missing mat5Rows{c}"
    blocks.append(m.group(1))

m_actA = re.search(r"(def actA5Arr : List \(Fin 600\) := \[.*?\n\])", SRC, re.S)
m_actB = re.search(r"(def actB5Arr : List \(Fin 600\) := \[.*?\n\])", SRC, re.S)
m_z5 = re.search(r"(def z5Indices : List \(Fin 600\) := \[.*?\])", SRC, re.S)
assert m_actA and m_actB and m_z5

# Extract exact flat entries of a5 (mat5 1) and b5 (mat5 2) by unpacking mat5Rows0
nums0 = [int(x, 16) for x in re.findall(r"0x[0-9a-fA-F]+", blocks[0])]
def unpack_mat(idx_in_chunk):
    res = []
    for row in range(8):
        w = nums0[idx_in_chunk * 8 + row]
        for j in range(8):
            res.append(((w // (16 ** j)) % 16) - 8)
    return res

id_flat = unpack_mat(0)
a5_flat = unpack_mat(1)
b5_flat = unpack_mat(2)
assert id_flat == [1 if r == c else 0 for r in range(8) for c in range(8)]

lines = [
"""import Mathlib
import Physics.Attach.Batch9.TickIsThreeClocks
import Physics.Attach.Batch9.HubLessTurn

/-! **Rests on:** TOWER, MATH. (Names: `PREMISES.md`.) -/

/-!
# Batch 13 repairs (`A11 Batch13Repairs`)

File of `Physics/Attach/Batch14/`. Completes the `partial` `p = 5` verification of
`Physics/Tick/TheBraidGroupsOfTheClocks.lean` (which verified chunk `0` and the `10`
central elements only): closes all `24` chunks (`0..23`, covering all `600` elements of `<a5, b5>`)
under left multiplication by `a5 = W^6` and `b5 = H^6`, and proves the exact `600`-element centre
characterisation (`mat5 i * a5 = a5 * mat5 i ∧ mat5 i * b5 = b5 * mat5 i ↔ i ∈ z5Indices`).

**Put in (named, not derived).**
* `TickIsThreeClocks.W6` (`a5`) and `HubLessTurn.H6` (`b5`).
* Transcribed `600`-element `8`-row hex tables `mat5Rows0..23`, left-multiplication permutations
  `actA5Arr`, `actB5Arr`, and `10`-element centre list `z5Indices` from Batch 13 (`sims/batch13/DataDump/dump.py`).

**Shown (exact integer matrix arithmetic over all `600` elements; no `sorry`, no `axiom`, no `native_decide`).**
1. `g5_closed_all`: `mat5 0 = 1`, `mat5 1 = a5`, `mat5 2 = b5`, and for every `i : Fin 600`,
   `a5 * mat5 i = mat5 (actA5 i) ∧ b5 * mat5 i = mat5 (actB5 i)` (all `24` chunks `0..23` verified).
2. `g5_centre_exact`: `z5Indices.length = 10`, `z5Indices.Nodup`, and for every `i : Fin 600`,
   `(mat5 i * a5 = a5 * mat5 i ∧ mat5 i * b5 = b5 * mat5 i) ↔ i ∈ z5Indices`.

**What is NOT shown.**
* Outward reflection order only (`W6`); `H6` is Batch 9/10's fixed hub-less turn.
* Uniqueness (`g5_distinct`) is already proved in Batch 13; `SL(2, 5) × C_5` isomorphism is not repeated here.
* Batch 13 header audit and `CRY-1080` factor-of-3 reconciliation are recorded in `notes/batch14/Batch13Repairs.md`.
-/

namespace Physics.Attach.Batch14.Batch13Repairs

open Matrix
open Physics.Attach.Batch9.TickIsThreeClocks (W6)
open Physics.Attach.Batch9.HubLessTurn (H6)

set_option maxHeartbeats 8000000

abbrev Mat8 := Matrix (Fin 8) (Fin 8) ℤ
def a5 : Mat8 := W6
def b5 : Mat8 := H6

def unpackRow8 (w : Nat) (j : Fin 8) : ℤ :=
  let s : Nat := match j with | 0 => 1 | 1 => 16 | 2 => 256 | 3 => 4096 | 4 => 65536 | 5 => 1048576 | 6 => 16777216 | 7 => 268435456
  Int.ofNat ((w / s) % 16) - 8
""",
    *blocks,
    "",
"""def chunkRows (c : Nat) : List Nat := match c with
  | 0 => mat5Rows0 | 1 => mat5Rows1 | 2 => mat5Rows2 | 3 => mat5Rows3
  | 4 => mat5Rows4 | 5 => mat5Rows5 | 6 => mat5Rows6 | 7 => mat5Rows7
  | 8 => mat5Rows8 | 9 => mat5Rows9 | 10 => mat5Rows10 | 11 => mat5Rows11
  | 12 => mat5Rows12 | 13 => mat5Rows13 | 14 => mat5Rows14 | 15 => mat5Rows15
  | 16 => mat5Rows16 | 17 => mat5Rows17 | 18 => mat5Rows18 | 19 => mat5Rows19
  | 20 => mat5Rows20 | 21 => mat5Rows21 | 22 => mat5Rows22 | _ => mat5Rows23

def mat5 (i : Fin 600) : Mat8 :=
  let c := i.1 / 25
  let r := i.1 % 25
  let rows := chunkRows c
  Matrix.of fun row col => unpackRow8 (rows.getD (r * 8 + row.1) 0) col

def unpackRowList (w : Nat) : List ℤ :=
  [ Int.ofNat (w % 16) - 8,
    Int.ofNat ((w / 16) % 16) - 8,
    Int.ofNat ((w / 256) % 16) - 8,
    Int.ofNat ((w / 4096) % 16) - 8,
    Int.ofNat ((w / 65536) % 16) - 8,
    Int.ofNat ((w / 1048576) % 16) - 8,
    Int.ofNat ((w / 16777216) % 16) - 8,
    Int.ofNat ((w / 268435456) % 16) - 8 ]

def flatMat5 (i : Fin 600) : List ℤ :=
  let c := i.1 / 25
  let r := i.1 % 25
  let rows := chunkRows c
  let b := r * 8
  unpackRowList (rows.getD b 0) ++
  unpackRowList (rows.getD (b + 1) 0) ++
  unpackRowList (rows.getD (b + 2) 0) ++
  unpackRowList (rows.getD (b + 3) 0) ++
  unpackRowList (rows.getD (b + 4) 0) ++
  unpackRowList (rows.getD (b + 5) 0) ++
  unpackRowList (rows.getD (b + 6) 0) ++
  unpackRowList (rows.getD (b + 7) 0)

def matOfFlat (v : List ℤ) : Mat8 :=
  Matrix.of fun r c => v.getD (8 * r.1 + c.1) 0

def matToList8 (M : Mat8) : List ℤ :=
  (List.finRange 8).flatMap fun r => (List.finRange 8).map fun c => M r c

private lemma matToList8_inj (A B : Mat8) (h : matToList8 A = matToList8 B) : A = B := by
  ext r c
  have hc : (matToList8 A).getD (8 * r.1 + c.1) 0 = (matToList8 B).getD (8 * r.1 + c.1) 0 := by rw [h]
  fin_cases r <;> fin_cases c <;> exact hc

def dot8List (a b : List ℤ) (r c : ℕ) : ℤ :=
  a.getD (8 * r) 0 * b.getD c 0 +
  a.getD (8 * r + 1) 0 * b.getD (8 + c) 0 +
  a.getD (8 * r + 2) 0 * b.getD (16 + c) 0 +
  a.getD (8 * r + 3) 0 * b.getD (24 + c) 0 +
  a.getD (8 * r + 4) 0 * b.getD (32 + c) 0 +
  a.getD (8 * r + 5) 0 * b.getD (40 + c) 0 +
  a.getD (8 * r + 6) 0 * b.getD (48 + c) 0 +
  a.getD (8 * r + 7) 0 * b.getD (56 + c) 0

def flatMul8 (a b : List ℤ) : List ℤ :=
  [ dot8List a b 0 0, dot8List a b 0 1, dot8List a b 0 2, dot8List a b 0 3, dot8List a b 0 4, dot8List a b 0 5, dot8List a b 0 6, dot8List a b 0 7,
    dot8List a b 1 0, dot8List a b 1 1, dot8List a b 1 2, dot8List a b 1 3, dot8List a b 1 4, dot8List a b 1 5, dot8List a b 1 6, dot8List a b 1 7,
    dot8List a b 2 0, dot8List a b 2 1, dot8List a b 2 2, dot8List a b 2 3, dot8List a b 2 4, dot8List a b 2 5, dot8List a b 2 6, dot8List a b 2 7,
    dot8List a b 3 0, dot8List a b 3 1, dot8List a b 3 2, dot8List a b 3 3, dot8List a b 3 4, dot8List a b 3 5, dot8List a b 3 6, dot8List a b 3 7,
    dot8List a b 4 0, dot8List a b 4 1, dot8List a b 4 2, dot8List a b 4 3, dot8List a b 4 4, dot8List a b 4 5, dot8List a b 4 6, dot8List a b 4 7,
    dot8List a b 5 0, dot8List a b 5 1, dot8List a b 5 2, dot8List a b 5 3, dot8List a b 5 4, dot8List a b 5 5, dot8List a b 5 6, dot8List a b 5 7,
    dot8List a b 6 0, dot8List a b 6 1, dot8List a b 6 2, dot8List a b 6 3, dot8List a b 6 4, dot8List a b 6 5, dot8List a b 6 6, dot8List a b 6 7,
    dot8List a b 7 0, dot8List a b 7 1, dot8List a b 7 2, dot8List a b 7 3, dot8List a b 7 4, dot8List a b 7 5, dot8List a b 7 6, dot8List a b 7 7 ]

private lemma flatMul8_matOfFlat (a b : List ℤ) :
    matOfFlat a * matOfFlat b = matOfFlat (flatMul8 a b) := by
  ext r col
  fin_cases r <;> fin_cases col <;>
    (simp [Matrix.mul_apply, matOfFlat, flatMul8, dot8List, Fin.sum_univ_succ]; ring)

private lemma mat5_eq_matOfFlat (i : Fin 600) : mat5 i = matOfFlat (flatMat5 i) := by
  ext row col
  have h1 : (flatMat5 i).getD (8 * row.1 + col.1) 0 = unpackRow8 ((chunkRows (i.1 / 25)).getD ((i.1 % 25) * 8 + row.1) 0) col := by
    fin_cases row <;> fin_cases col <;>
      simp [flatMat5, unpackRowList, unpackRow8, List.getD_eq_getElem?_getD]
  simpa [mat5, matOfFlat] using h1.symm

""",
    f"def idFlat : List ℤ := {id_flat}",
    f"def a5Flat : List ℤ := {a5_flat}",
    f"def b5Flat : List ℤ := {b5_flat}",
    "",
    m_actA.group(1),
    "def actA5 (i : Fin 600) : Fin 600 := actA5Arr.getD i.1 0",
    "",
    m_actB.group(1),
    "def actB5 (i : Fin 600) : Fin 600 := actB5Arr.getD i.1 0",
    "",
    m_z5.group(1),
    "",
"""private lemma a5_eq_flat : a5 = matOfFlat a5Flat := by apply matToList8_inj; decide +kernel
private lemma b5_eq_flat : b5 = matOfFlat b5Flat := by apply matToList8_inj; decide +kernel
private lemma one_eq_flat : (1 : Mat8) = matOfFlat idFlat := by apply matToList8_inj; decide +kernel
private lemma mat5_0_flat : flatMat5 0 = idFlat := by decide +kernel
private lemma mat5_1_flat : flatMat5 1 = a5Flat := by decide +kernel
private lemma mat5_2_flat : flatMat5 2 = b5Flat := by decide +kernel
""",
]

for c in range(24):
    lines.append(
        f"private lemma closed_chunk_{c} : ∀ k : Fin 25, let i : Fin 600 := ⟨{c} * 25 + k.1, by omega⟩; "
        f"flatMul8 a5Flat (flatMat5 i) = flatMat5 (actA5 i) ∧ "
        f"flatMul8 b5Flat (flatMat5 i) = flatMat5 (actB5 i) := by\n"
        f"  intro k; revert k; decide +kernel"
    )

lines.append("""
theorem g5_closed_all :
    mat5 0 = 1 ∧ mat5 1 = a5 ∧ mat5 2 = b5 ∧
    (∀ i : Fin 600, a5 * mat5 i = mat5 (actA5 i) ∧ b5 * mat5 i = mat5 (actB5 i)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mat5_eq_matOfFlat 0, mat5_0_flat, ← one_eq_flat]
  · rw [mat5_eq_matOfFlat 1, mat5_1_flat, ← a5_eq_flat]
  · rw [mat5_eq_matOfFlat 2, mat5_2_flat, ← b5_eq_flat]
  · intro i
    let k : Fin 25 := ⟨i.1 % 25, Nat.mod_lt _ (by decide)⟩
    have hc : i.1 / 25 < 24 := by omega
    have hflat : flatMul8 a5Flat (flatMat5 i) = flatMat5 (actA5 i) ∧
                 flatMul8 b5Flat (flatMat5 i) = flatMat5 (actB5 i) := by
      rcases (show i.1 / 25 = 0 ∨ i.1 / 25 = 1 ∨ i.1 / 25 = 2 ∨ i.1 / 25 = 3 ∨
                   i.1 / 25 = 4 ∨ i.1 / 25 = 5 ∨ i.1 / 25 = 6 ∨ i.1 / 25 = 7 ∨
                   i.1 / 25 = 8 ∨ i.1 / 25 = 9 ∨ i.1 / 25 = 10 ∨ i.1 / 25 = 11 ∨
                   i.1 / 25 = 12 ∨ i.1 / 25 = 13 ∨ i.1 / 25 = 14 ∨ i.1 / 25 = 15 ∨
                   i.1 / 25 = 16 ∨ i.1 / 25 = 17 ∨ i.1 / 25 = 18 ∨ i.1 / 25 = 19 ∨
                   i.1 / 25 = 20 ∨ i.1 / 25 = 21 ∨ i.1 / 25 = 22 ∨ i.1 / 25 = 23 by omega)
        with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
""")
for c in range(24):
    lines.append(
        f"      · have hi : (⟨{c} * 25 + k.1, by omega⟩ : Fin 600) = i := Fin.ext (by dsimp [k]; omega)\n"
        f"        rw [← hi]; exact closed_chunk_{c} k"
    )

lines.append("""    rw [mat5_eq_matOfFlat i, mat5_eq_matOfFlat (actA5 i), mat5_eq_matOfFlat (actB5 i),
        a5_eq_flat, b5_eq_flat, flatMul8_matOfFlat, flatMul8_matOfFlat, hflat.1, hflat.2]
    exact ⟨rfl, rfl⟩
""")

for c in range(24):
    lines.append(
        f"private lemma centre_chunk_{c} : ∀ k : Fin 25, let i : Fin 600 := ⟨{c} * 25 + k.1, by omega⟩; "
        f"((flatMul8 (flatMat5 i) a5Flat == flatMat5 (actA5 i) && "
        f"flatMul8 (flatMat5 i) b5Flat == flatMat5 (actB5 i)) == z5Indices.contains i) = true := by\n"
        f"  intro k; revert k; decide +kernel"
    )

lines.append("""
private lemma matOfFlat_inj (a b : List ℤ) (ha : a.length = 64) (hb : b.length = 64)
    (h : matOfFlat a = matOfFlat b) : a = b := by
  apply List.ext_getElem (by omega)
  intro n h1 h2
  have hrc := congrFun (congrFun h ⟨n / 8, Nat.div_lt_of_lt_mul (by omega)⟩) ⟨n % 8, Nat.mod_lt _ (by decide)⟩
  dsimp [matOfFlat] at hrc
  have hid : 8 * (n / 8) + n % 8 = n := Nat.div_add_mod n 8
  rw [hid] at hrc
  simpa [List.getD_eq_getElem?_getD, h1, h2] using hrc

private lemma flatMat5_len (i : Fin 600) : (flatMat5 i).length = 64 := by
  simp [flatMat5, unpackRowList]

private lemma flatMul8_len (a b : List ℤ) : (flatMul8 a b).length = 64 := rfl

theorem g5_centre_exact :
    z5Indices.length = 10 ∧ z5Indices.Nodup ∧
    (∀ i : Fin 600, (mat5 i * a5 = a5 * mat5 i ∧ mat5 i * b5 = b5 * mat5 i) ↔ i ∈ z5Indices) := by
  refine ⟨by decide, by decide, ?_⟩
  intro i
  have hclosed := g5_closed_all.2.2.2 i
  rw [hclosed.1, hclosed.2]
  let k : Fin 25 := ⟨i.1 % 25, Nat.mod_lt _ (by decide)⟩
  have hc : i.1 / 25 < 24 := by omega
  have hchk : ((flatMul8 (flatMat5 i) a5Flat == flatMat5 (actA5 i) &&
                flatMul8 (flatMat5 i) b5Flat == flatMat5 (actB5 i)) == z5Indices.contains i) = true := by
    rcases (show i.1 / 25 = 0 ∨ i.1 / 25 = 1 ∨ i.1 / 25 = 2 ∨ i.1 / 25 = 3 ∨
                 i.1 / 25 = 4 ∨ i.1 / 25 = 5 ∨ i.1 / 25 = 6 ∨ i.1 / 25 = 7 ∨
                 i.1 / 25 = 8 ∨ i.1 / 25 = 9 ∨ i.1 / 25 = 10 ∨ i.1 / 25 = 11 ∨
                 i.1 / 25 = 12 ∨ i.1 / 25 = 13 ∨ i.1 / 25 = 14 ∨ i.1 / 25 = 15 ∨
                 i.1 / 25 = 16 ∨ i.1 / 25 = 17 ∨ i.1 / 25 = 18 ∨ i.1 / 25 = 19 ∨
                 i.1 / 25 = 20 ∨ i.1 / 25 = 21 ∨ i.1 / 25 = 22 ∨ i.1 / 25 = 23 by omega)
      with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
""")
for c in range(24):
    lines.append(
        f"    · have hi : (⟨{c} * 25 + k.1, by omega⟩ : Fin 600) = i := Fin.ext (by dsimp [k]; omega)\n"
        f"      rw [← hi]; exact centre_chunk_{c} k"
    )

lines.append("""  rw [mat5_eq_matOfFlat i, mat5_eq_matOfFlat (actA5 i), mat5_eq_matOfFlat (actB5 i),
      a5_eq_flat, b5_eq_flat, flatMul8_matOfFlat, flatMul8_matOfFlat]
  have ha : (matOfFlat (flatMul8 (flatMat5 i) a5Flat) = matOfFlat (flatMat5 (actA5 i))) ↔
      (flatMul8 (flatMat5 i) a5Flat = flatMat5 (actA5 i)) :=
    ⟨matOfFlat_inj _ _ (flatMul8_len _ _) (flatMat5_len _), congrArg matOfFlat⟩
  have hb : (matOfFlat (flatMul8 (flatMat5 i) b5Flat) = matOfFlat (flatMat5 (actB5 i))) ↔
      (flatMul8 (flatMat5 i) b5Flat = flatMat5 (actB5 i)) :=
    ⟨matOfFlat_inj _ _ (flatMul8_len _ _) (flatMat5_len _), congrArg matOfFlat⟩
  rw [ha, hb, ← List.contains_iff_mem]
  have hbeq := beq_iff_eq.mp hchk
  constructor
  · rintro ⟨haeq, hbeq2⟩
    rw [← hbeq, Bool.and_eq_true, beq_iff_eq, beq_iff_eq]
    exact ⟨haeq, hbeq2⟩
  · intro hmem
    rw [← hbeq, Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at hmem
    exact hmem

#print axioms g5_closed_all
#print axioms g5_centre_exact

end Physics.Attach.Batch14.Batch13Repairs
""")

out_path = ROOT / "Physics/Tick/BraidGroupSixHundredClosed.lean"
out_path.write_text("\n".join(lines))
print(f"Wrote {out_path} ({out_path.stat().st_size} bytes)")
