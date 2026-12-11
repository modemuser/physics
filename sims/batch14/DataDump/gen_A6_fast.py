#!/usr/bin/env python3
"""Update A6 TheInvertersOfTheTurn.lean with fast step-verified W^0..W^29 table (zero closure nesting)."""
import sys, json, numpy as np
from pathlib import Path
sys.path.insert(0, "<local-path>")
import lib_batch9 as ln9

W = ln9.W_MAT.astype(np.int64)
pows = [np.eye(8, dtype=np.int64).tolist()]
cur = np.eye(8, dtype=np.int64)
for _ in range(29):
    cur = W @ cur
    pows.append(cur.tolist())

def fmt_flat(M): return "[" + ", ".join(str(x) for row in M for x in row) + "]"

wflat_lines = ["def WFlat : ℕ → List ℤ"]
for idx, M in enumerate(pows):
    wflat_lines.append(f"  | {idx} => {fmt_flat(M)}")
wflat_lines.append("  | _ => []")

# Replace Wpow and pow8 in TheInvertersOfTheTurn.lean cleanly
p = Path("<local-path>")
src = p.read_text()
old_block = """def pow8 (A : Mat8) : ℕ → Mat8
  | 0 => 1
  | n + 1 => mul8 A (pow8 A n)

private lemma pow8_eq (A : Mat8) (n : ℕ) : A ^ n = pow8 A n := by
  induction n with
  | zero => rfl
  | succ k ih => rw [pow_succ', ih, mul8_eq]; rfl"""

new_block = "\n".join(wflat_lines) + """

def WpowMat (k : ℕ) : Mat8 :=
  let v := WFlat k
  Matrix.of fun r c => v.getD (8 * r.1 + c.1) 0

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
  [ """ + ", ".join(f"dot8List a b {r} {c}" for r in range(8) for c in range(8)) + """ ]

private lemma flatMul8_correct (a b c : List ℤ) (h : flatMul8 a b = c) :
    mul8 (Matrix.of fun r k => a.getD (8 * r.1 + k.1) 0)
         (Matrix.of fun k col => b.getD (8 * k.1 + col.1) 0) =
         Matrix.of fun r col => c.getD (8 * r.1 + col.1) 0 := by
  ext r col
  have hc : (flatMul8 a b).getD (8 * r.1 + col.1) 0 = c.getD (8 * r.1 + col.1) 0 := by rw [h]
  fin_cases r <;> fin_cases col <;> (dsimp [mul8, dot8List, flatMul8] at hc ⊢; exact hc)

private lemma WFlat_steps : ∀ k : Fin 29, flatMul8 (WFlat 1) (WFlat k.1) = WFlat (k.1 + 1) := by
  intro k; revert k; decide +kernel

private lemma WpowMat_eq_pow : ∀ k : Fin 30, WpowMat k.1 = W ^ k.1 := by
  have h0 : WpowMat 0 = 1 := by decide +kernel
  have h1 : WpowMat 1 = W := by decide +kernel
  have hgen : ∀ n : ℕ, n < 30 → WpowMat n = W ^ n := by
    intro n hn
    induction n with
    | zero => simpa using h0
    | succ m ih =>
      rw [pow_succ', ih (by omega), mul8_eq, ← h1]
      exact (flatMul8_correct _ _ _ (WFlat_steps ⟨m, by omega⟩)).symm
  intro k; exact hgen k.1 k.2"""

assert old_block in src
src = src.replace(old_block, new_block)
src = src.replace("def Wpow (k : Fin 30) : Mat8 := pow8 W k.1", "def Wpow (k : Fin 30) : Mat8 := WpowMat k.1")
src = src.replace("simp only [mul8_eq, pow8_eq, mulVec8_eq]",
                  "have hw29 : W ^ 29 = WpowMat 29 := (WpowMat_eq_pow 29).symm\n  simp only [hw29, mul8_eq, mulVec8_eq]")
src = src.replace("mul8 c (mul8 W c) = pow8 W 29", "mul8 c (mul8 W c) = WpowMat 29")
src = src.replace("pow8_eq, mulVec8_eq", "mulVec8_eq")
src = src.replace("refine ⟨hspec.1, ?_, hspec.2.1, hspec.2.2.1⟩",
                  "rw [← WpowMat_eq_pow 29]; refine ⟨hspec.1, ?_, hspec.2.1, hspec.2.2.1⟩")
p.write_text(src)
print("Updated", p)
