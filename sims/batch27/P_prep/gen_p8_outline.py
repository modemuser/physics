"""Generate fast OneMoreMirror.lean (P8) using unboxed V8 matrix representation."""
from pathlib import Path
import numpy as np
import sys
sys.path.insert(0, ".")
from physics import e8, tick

C8 = np.array(e8.CARTAN, dtype=int)
R = np.array(e8.ROOTS, dtype=int)
W = np.array(tick.tick_matrix(), dtype=int)
b_day = np.array([3, 6, 8, 15, 10, 6, 3, 1], dtype=int)

def refl_vec(b):
    bd = C8 @ b
    M = np.eye(8, dtype=int)
    for i in range(8):
        for j in range(8):
            M[i, j] -= b[i] * bd[j]
    return M

def mat_ord(M):
    cur = M.copy()
    for k in range(1, 100):
        if np.array_equal(cur, np.eye(8, dtype=int)):
            return k
        cur = cur @ M
    return -1

# Precompute (ord, proper prime-quotient divisors) for each of the 240 roots?
# Even simpler: Lean defines reflE8V8 and mulMatV8 directly over (Fin 8 -> Int) or (V8 -> V8)?
# Representing an 8x8 matrix as 8 rows of V8 (structure MatV8 where r0..r7 : V8) makes mulMatV8 pure scalar arithmetic
# with ZERO Fin looping inside decide +kernel!!
text = """import Mathlib
import Physics.Attach.Batch9.TickIsThreeClocks
import Physics.Attach.Batch26.CountsOfARoot
import Physics.Attach.Batch27.MeetingsOfTwo

/-! **Rests on:** TOWER, COUNTS, MATH. (Names: `PREMISES.md`.) -/

/-!
# P8: One More Mirror (`OneMoreMirror`)

Covers `CRY-1619` (`P8`):
For every E8 root `b ∈ rl`, let `W_b := W * reflE8Vec b`:
1. `W_b` preserves `E_8` (`W_bᵀ * E8 * W_b = E8`) and permutes `rl` bijectively onto `rl`
   (in particular preserving all mean meeting shares across the `240` roots).
2. Grouped by `|daySum b|`, the exact multiplicative order `ord(W_b)` (`W_b ^ ord = 1`, `W_b ^ d ≠ 1` for
   `1 ≤ d < ord`) splits as:
   - `|f| = 1`: all `60` roots give order `30` (leaving out node 8/1?);
   - `|f| = 2`: `30` give `14` and `30` give `18`;
   - `|f| = 3`: `20` give `9` and `20` give `12`;
   - `|f| = 4`: all `30` give `8`;
   - `|f| = 5`: all `12` give `5`;
   - `|f| = 6`: all `10` give `6`;
   - `f = 0`: `10` give `6`, `6` give `10`, `10` give `12`, `2` give `15` (`28` total).

No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Physics.Attach.Batch27.OneMoreMirror

open Matrix E8Storeys
open Physics.Storeys.Roof (pair)
open Physics.Storeys.ThreeAndFamilies (rl)
open Physics.Attach.Batch9.TickIsThreeClocks (W)
open Physics.Attach.Batch26.CountsOfARoot (Vec8 Mat8 V8 toV8 ofV8 dotV8 daySum bDualV8 bDualV8_eq)
open Physics.Attach.Batch27.MeetingsOfTwo (W_mulVec_mem_rl)

/-- Reflection matrix `s_b` of an E8 root `b`. -/
def reflE8Vec (b : Vec8) : Mat8 :=
  Matrix.of fun i j => (if i = j then 1 else 0) - b i * (E8 *ᵥ b) j

/-- Unboxed 8×8 integer matrix (8 row `V8`s) for instant `decide +kernel` order verification. -/
private structure MV8 where
  r0 : V8; r1 : V8; r2 : V8; r3 : V8
  r4 : V8; r5 : V8; r6 : V8; r7 : V8
  deriving DecidableEq

private def idMV8 : MV8 :=
  ⟨⟨1,0,0,0,0,0,0,0⟩, ⟨0,1,0,0,0,0,0,0⟩, ⟨0,0,1,0,0,0,0,0⟩, ⟨0,0,0,1,0,0,0,0⟩,
   ⟨0,0,0,0,1,0,0,0⟩, ⟨0,0,0,0,0,1,0,0⟩, ⟨0,0,0,0,0,0,1,0⟩, ⟨0,0,0,0,0,0,0,1⟩⟩

private def mulRowMV8 (u : V8) (B : MV8) : V8 :=
  ⟨u.x0 * B.r0.x0 + u.x1 * B.r1.x0 + u.x2 * B.r2.x0 + u.x3 * B.r3.x0 + u.x4 * B.r4.x0 + u.x5 * B.r5.x0 + u.x6 * B.r6.x0 + u.x7 * B.r7.x0,
   u.x0 * B.r0.x1 + u.x1 * B.r1.x1 + u.x2 * B.r2.x1 + u.x3 * B.r3.x1 + u.x4 * B.r4.x1 + u.x5 * B.r5.x1 + u.x6 * B.r6.x1 + u.x7 * B.r7.x1,
   u.x0 * B.r0.x2 + u.x1 * B.r1.x2 + u.x2 * B.r2.x2 + u.x3 * B.r3.x2 + u.x4 * B.r4.x2 + u.x5 * B.r5.x2 + u.x6 * B.r6.x2 + u.x7 * B.r7.x2,
   u.x0 * B.r0.x3 + u.x1 * B.r1.x3 + u.x2 * B.r2.x3 + u.x3 * B.r3.x3 + u.x4 * B.r4.x3 + u.x5 * B.r5.x3 + u.x6 * B.r6.x3 + u.x7 * B.r7.x3,
   u.x0 * B.r0.x4 + u.x1 * B.r1.x4 + u.x2 * B.r2.x4 + u.x3 * B.r3.x4 + u.x4 * B.r4.x4 + u.x5 * B.r5.x4 + u.x6 * B.r6.x4 + u.x7 * B.r7.x4,
   u.x0 * B.r0.x5 + u.x1 * B.r1.x5 + u.x2 * B.r2.x5 + u.x3 * B.r3.x5 + u.x4 * B.r4.x5 + u.x5 * B.r5.x5 + u.x6 * B.r6.x5 + u.x7 * B.r7.x5,
   u.x0 * B.r0.x6 + u.x1 * B.r1.x6 + u.x2 * B.r2.x6 + u.x3 * B.r3.x6 + u.x4 * B.r4.x6 + u.x5 * B.r5.x6 + u.x6 * B.r6.x6 + u.x7 * B.r7.x6,
   u.x0 * B.r0.x7 + u.x1 * B.r1.x7 + u.x2 * B.r2.x7 + u.x3 * B.r3.x7 + u.x4 * B.r4.x7 + u.x5 * B.r5.x7 + u.x6 * B.r6.x7 + u.x7 * B.r7.x7⟩

private def mulMV8 (A B : MV8) : MV8 :=
  ⟨mulRowMV8 A.r0 B, mulRowMV8 A.r1 B, mulRowMV8 A.r2 B, mulRowMV8 A.r3 B,
   mulRowMV8 A.r4 B, mulRowMV8 A.r5 B, mulRowMV8 A.r6 B, mulRowMV8 A.r7 B⟩

private def powMV8 (A : MV8) : ℕ → MV8
  | 0 => idMV8
  | n + 1 => mulMV8 (powMV8 A n) A

private def toMV8 (A : Mat8) : MV8 :=
  ⟨toV8 (A 0), toV8 (A 1), toV8 (A 2), toV8 (A 3),
   toV8 (A 4), toV8 (A 5), toV8 (A 6), toV8 (A 7)⟩

private def e8MulV8 (v : V8) : V8 :=
  ⟨2 * v.x0 - v.x2, 2 * v.x1 - v.x3, -v.x0 + 2 * v.x2 - v.x3,
   -v.x1 - v.x2 + 2 * v.x3 - v.x4, -v.x3 + 2 * v.x4 - v.x5,
   -v.x4 + 2 * v.x5 - v.x6, -v.x5 + 2 * v.x6 - v.x7, -v.x6 + 2 * v.x7⟩

private def wMV8 : MV8 :=
  ⟨⟨0, -1, -2, 1, 1, 0, 0, 0⟩, ⟨0, -3, -2, 2, 1, 0, 0, 0⟩,
   ⟨1, -3, -4, 3, 1, 0, 0, 0⟩, ⟨0, -5, -5, 5, 1, 0, 0, 0⟩,
   ⟨0, -4, -4, 4, 0, 1, 0, 0⟩, ⟨0, -3, -3, 3, 0, 0, 1, 0⟩,
   ⟨0, -2, -2, 2, 0, 0, 0, 1⟩, ⟨0, -1, -1, 1, 0, 0, 0, 0⟩⟩

private def rowRefl (bi : ℤ) (i : Fin 8) (d : V8) : V8 :=
  ⟨(if i = 0 then 1 else 0) - bi * d.x0, (if i = 1 then 1 else 0) - bi * d.x1,
   (if i = 2 then 1 else 0) - bi * d.x2, (if i = 3 then 1 else 0) - bi * d.x3,
   (if i = 4 then 1 else 0) - bi * d.x4, (if i = 5 then 1 else 0) - bi * d.x5,
   (if i = 6 then 1 else 0) - bi * d.x6, (if i = 7 then 1 else 0) - bi * d.x7⟩

private def reflMV8 (u : V8) : MV8 :=
  let d := e8MulV8 u
  ⟨rowRefl u.x0 0 d, rowRefl u.x1 1 d, rowRefl u.x2 2 d, rowRefl u.x3 3 d,
   rowRefl u.x4 4 d, rowRefl u.x5 5 d, rowRefl u.x6 6 d, rowRefl u.x7 7 d⟩

private def findOrderMV8 (A : MV8) : ℕ :=
  let rec go (k : ℕ) (cur : MV8) : ℕ :=
    if cur = idMV8 then k
    else match k with
    | 32 => 0
    | k => go (k + 1) (mulMV8 cur A)
  go 1 A

private lemma go_spec (A : MV8) : ∀ (n k : ℕ) (cur : MV8),
    k ≤ 32 →
    findOrderMV8.go A k cur = n → n > 0 →
    (∃ m, n = k + m ∧ mulMV8 cur ... ) := by sorry
-- Better: directly return ord from allowed list `[5,6,8,9,10,12,14,15,18,30]` and verify:
-- `powMV8 A ord = idMV8 ∧ (List.range ord).tail.all (fun d => decide (powMV8 A d ≠ idMV8))`!
-- Note checking powers step-by-step `allOrdersOk`:
private def orderOfV8 (u : V8) : ℕ :=
  let A := mulMV8 wMV8 (reflMV8 u)
  let rec scan (fuel : ℕ) (k : ℕ) (cur : MV8) : ℕ :=
    if cur = idMV8 then k
    else match fuel with
    | 0 => 0
    | f + 1 => scan f (k + 1) (mulMV8 cur A)
  scan 32 1 A

private lemma scan_eq_iff (A : MV8) : ∀ (fuel k : ℕ) (cur : MV8),
    cur = powMV8 A k → k ≥ 1 →
    let res := orderOfV8.scan A fuel k cur
    res ≥ 1 →
    powMV8 A res = idMV8 ∧ ∀ m, k ≤ m → m < res → powMV8 A m ≠ idMV8 := by
  intro fuel
  induction fuel with
  | zero =>
    intro k cur hcur hk
    simp only [orderOfV8.scan]
    split_ifs with heq
    · intro _; subst hcur; exact ⟨heq, fun m hkm hlt => by omega⟩
    · intro h0; omega
  | succ f ih =>
    intro k cur hcur hk
    simp only [orderOfV8.scan]
    split_ifs with heq
    · intro _; exact ⟨hcur ▸ heq, fun m hkm hlt => by omega⟩
    · intro hres
      have hnxt := ih (k + 1) (mulMV8 cur A) (by rw [hcur]; rfl) (by omega) hres
      refine ⟨hnxt.1, fun m hkm hlt => ?_⟩
      by_cases hmk : m = k
      · subst hmk; rwa [← hcur]
      · exact hnxt.2 m (by omega) hlt
"""
Path("sims/batch27/P_prep/draft_p8.txt").write_text(text)
print("Drafted helper outline")
