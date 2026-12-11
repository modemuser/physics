import Mathlib
import Physics.Particles.ThreeAndFamilies
import Physics.Tick.TickIsThreeClocks
import Physics.Tick.HubLessTurn

/-!
# The inverters of the turn

**Records:** CRY-1147
**Shows:**
- `u0_inverts_W`: `u0 * u0 = 1`, `u0ᵀ * E8 * u0 = E8`, `u0 * W * u0 = W^29` (`W⁻¹`), `u0 *ᵥ b = -b`, `u0 *ᵥ bA = -bA`, and `u0 *ᵥ gamma = -gamma`.
- `sixty_inverters_are_involutions`: all `60` matrices `invMat sgn k := (if sgn then 1 else -1) • u0 * W^k` (`sgn : Bool`, `k : Fin 30`) are pairwise distinct, satisfy `c * c = 1`, `cᵀ * E8 * c = E8`, `c * W * c = W^29`, with `c *ᵥ b = -b` for `sgn = true` (`30` elements) and `c *ᵥ b = b` for `sgn = false` (`30`).
- `inverters_on_readingA_labels`: on all `240` roots of `rl` and all `60` inverters `c = invMat sgn k`:
- `sixY (c *ᵥ r) = if sgn then -sixY r else sixY r` (all `30` with `c *ᵥ b = -b` negate `Y_A`; all `30` with `c *ᵥ b = +b` keep `Y_A`).
- `colClass (c *ᵥ r) = if colClass r = 2 then 2 else if sgn then -colClass r else colClass r` (`3 ↔ 3bar` for all `30` with `c *ᵥ b = -b`, kept for `+b`; octet `2 → 2` fixed on the `6` nonzero gluon weights).
**Does not show:**
- `E8Storeys.E8`, `ThreeAndFamilies.rl`, `TickIsThreeClocks` (`W`, `b`), `HubLessTurn.H`.
- Reading A labels (`cA1`, `cA2`, `cA3`, `gamma`, `bA`) matching `PlacesTensAndFives`.
- Transcribed base inverter `u0` from `sims/run1863/run.py` (`DataDump/dump.py`) and four orthogonal roots `sRoots` for `s` from `sims/run1861/part1.py`; Lean checks every identity directly.
- Outward reflection order only (`W`, `H`).
**Rests on:** none (mathematics only)
-/

namespace Physics.Tick.TheInvertersOfTheTurn

open Matrix Physics.E8.Storeys
open Physics.E8.Roof (pair)
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Tick.TickIsThreeClocks (W b)
open Physics.Tick.HubLessTurn (H)

set_option maxHeartbeats 8000000

abbrev Mat8 := Matrix (Fin 8) (Fin 8) ℤ
abbrev Vec8 := Fin 8 → ℤ

def mulVec8 (M : Mat8) (v : Vec8) : Vec8
  | r => M r 0 * v 0 + M r 1 * v 1 + M r 2 * v 2 + M r 3 * v 3 +
         M r 4 * v 4 + M r 5 * v 5 + M r 6 * v 6 + M r 7 * v 7

def mul8 (A B : Mat8) : Mat8 := Matrix.of fun r c =>
  A r 0 * B 0 c + A r 1 * B 1 c + A r 2 * B 2 c + A r 3 * B 3 c +
  A r 4 * B 4 c + A r 5 * B 5 c + A r 6 * B 6 c + A r 7 * B 7 c

private lemma mulVec8_eq (M : Mat8) (v : Vec8) : M *ᵥ v = mulVec8 M v := by
  ext r; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, mulVec8]; ring

private lemma mul8_eq (A B : Mat8) : A * B = mul8 A B := by
  ext r c; simp [Matrix.mul_apply, Fin.sum_univ_succ, mul8]; ring

def WFlat : ℕ → List ℤ
  | 0 => [1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1]
  | 1 => [0, -1, -2, 1, 1, 0, 0, 0, 0, -3, -2, 2, 1, 0, 0, 0, 1, -3, -4, 3, 1, 0, 0, 0, 0, -5, -5, 5, 1, 0, 0, 0, 0, -4, -4, 4, 0, 1, 0, 0, 0, -3, -3, 3, 0, 0, 1, 0, 0, -2, -2, 2, 0, 0, 0, 1, 0, -1, -1, 1, 0, 0, 0, 0]
  | 2 => [-2, 0, 1, 1, -2, 1, 0, 0, -2, 1, 0, 2, -3, 1, 0, 0, -4, 1, 1, 2, -3, 1, 0, 0, -5, 1, 1, 4, -5, 1, 0, 0, -4, 1, 1, 3, -4, 0, 1, 0, -3, 1, 1, 2, -3, 0, 0, 1, -2, 1, 1, 1, -2, 0, 0, 0, -1, 1, 1, 0, -1, 0, 0, 0]
  | 3 => [1, -1, 0, 1, 0, -2, 1, 0, 0, -2, 1, 1, 1, -3, 1, 0, 1, -3, 1, 2, 0, -3, 1, 0, 1, -4, 1, 3, 1, -5, 1, 0, 1, -3, 1, 2, 1, -4, 0, 1, 1, -2, 1, 1, 1, -3, 0, 0, 1, -1, 1, 0, 1, -2, 0, 0, 1, -1, 0, 0, 1, -1, 0, 0]
  | 4 => [0, 1, -1, 0, 1, 0, -2, 1, 1, 1, -2, 1, 0, 1, -3, 1, 1, 2, -3, 1, 1, 0, -3, 1, 1, 2, -4, 2, 1, 1, -5, 1, 1, 2, -3, 1, 1, 1, -4, 0, 1, 2, -2, 0, 1, 1, -3, 0, 1, 1, -2, 0, 1, 1, -2, 0, 0, 1, -1, 0, 0, 1, -1, 0]
  | 5 => [-1, -1, 1, 0, 0, 1, 0, -2, -2, -1, 1, 0, 1, 0, 1, -3, -3, -2, 2, 0, 1, 1, 0, -3, -4, -3, 2, 1, 1, 1, 1, -5, -3, -2, 2, 0, 1, 1, 1, -4, -2, -2, 1, 0, 1, 1, 1, -3, -2, -1, 1, 0, 0, 1, 1, -2, -1, -1, 1, 0, 0, 0, 1, -1]
  | 6 => [1, 0, -1, 1, -1, 0, 1, 0, 1, -1, -1, 2, -2, 1, 0, 1, 2, -1, -2, 3, -3, 1, 1, 0, 2, -2, -3, 5, -4, 1, 1, 1, 2, -2, -3, 4, -3, 1, 1, 1, 1, -1, -2, 3, -3, 1, 1, 1, 1, -1, -1, 2, -2, 0, 1, 1, 1, 0, -1, 1, -1, 0, 0, 1]
  | 7 => [-1, -1, -1, 1, 1, -1, 0, 1, -1, -1, -2, 2, 1, -2, 1, 0, -2, -1, -2, 2, 2, -3, 1, 1, -3, -2, -3, 4, 2, -4, 1, 1, -3, -1, -2, 3, 1, -3, 1, 1, -2, -1, -1, 2, 1, -3, 1, 1, -1, 0, -1, 1, 1, -2, 0, 1, -1, 0, 0, 0, 1, -1, 0, 0]
  | 8 => [-1, 0, 1, 1, -2, 1, -1, 0, -2, 0, 2, 1, -2, 1, -2, 1, -2, -1, 2, 2, -3, 2, -3, 1, -3, -1, 3, 3, -4, 2, -4, 1, -2, -1, 3, 2, -3, 1, -3, 1, -1, 0, 2, 1, -2, 1, -3, 1, -1, 0, 2, 0, -1, 1, -2, 0, 0, 0, 1, 0, -1, 1, -1, 0]
  | 9 => [1, 0, 0, 0, 1, -2, 1, -1, 2, -1, -1, 1, 1, -2, 1, -2, 2, 0, -1, 1, 1, -3, 2, -3, 3, -1, -2, 2, 2, -4, 2, -4, 3, 0, -2, 1, 2, -3, 1, -3, 2, 0, -1, 0, 2, -2, 1, -3, 2, 0, -1, 0, 1, -1, 1, -2, 1, 0, -1, 0, 1, -1, 1, -1]
  | 10 => [0, 0, -1, 0, 1, 1, -2, 1, -1, 1, -1, 0, 1, 1, -2, 1, -1, 0, -1, 0, 2, 1, -3, 2, -2, 0, -2, 1, 2, 2, -4, 2, -2, 0, -1, 0, 2, 2, -3, 1, -1, 0, -1, 0, 1, 2, -2, 1, -1, 0, -1, 0, 1, 1, -1, 1, -1, 0, 0, 0, 0, 1, -1, 1]
  | 11 => [-1, -1, 0, 1, -1, 1, 1, -2, -1, -3, 0, 2, -1, 1, 1, -2, -1, -3, -1, 3, -2, 2, 1, -3, -2, -5, -1, 5, -3, 2, 2, -4, -1, -4, -1, 4, -3, 2, 2, -3, -1, -3, -1, 3, -2, 1, 2, -2, -1, -2, 0, 2, -2, 1, 1, -1, 0, -1, 0, 1, -1, 0, 1, -1]
  | 12 => [0, 0, 0, 1, -1, -1, 1, 1, 0, 1, -1, 2, -2, -1, 1, 1, -1, 1, 0, 2, -2, -2, 2, 1, -1, 1, -1, 4, -3, -3, 2, 2, -1, 1, -1, 3, -2, -3, 2, 2, -1, 1, 0, 2, -2, -2, 1, 2, 0, 1, 0, 1, -1, -2, 1, 1, 0, 1, 0, 0, 0, -1, 0, 1]
  | 13 => [0, -1, -1, 1, 1, -1, -1, 1, -1, -2, 0, 1, 2, -2, -1, 1, 0, -3, -1, 2, 2, -2, -2, 2, -1, -4, -1, 3, 3, -3, -3, 2, -1, -3, 0, 2, 2, -2, -3, 2, 0, -2, 0, 1, 2, -2, -2, 1, 0, -1, 0, 0, 2, -1, -2, 1, 0, -1, 0, 0, 1, 0, -1, 0]
  | 14 => [-1, 1, 1, 0, -1, 1, -1, -1, 0, 1, 0, 1, -2, 2, -2, -1, -1, 2, 0, 1, -2, 2, -2, -2, -1, 2, 0, 2, -3, 3, -3, -3, 0, 2, 0, 1, -2, 2, -2, -3, 0, 2, 0, 0, -1, 2, -2, -2, 0, 1, 0, 0, -1, 2, -1, -2, 0, 1, 0, 0, -1, 1, 0, -1]
  | 15 => [1, -1, 0, 0, 1, -1, 1, -1, 0, -1, 0, 0, 2, -2, 2, -2, 0, -2, 1, 0, 2, -2, 2, -2, 0, -3, 0, 1, 3, -3, 3, -3, 0, -2, 0, 0, 3, -2, 2, -2, 0, -2, 0, 0, 2, -1, 2, -2, 0, -1, 0, 0, 1, -1, 2, -1, 0, -1, 0, 0, 1, -1, 1, 0]
  | 16 => [0, 0, -2, 1, 0, 1, -1, 1, 0, -1, -2, 2, -1, 2, -2, 2, 1, -1, -4, 3, -1, 2, -2, 2, 0, -2, -5, 5, -2, 3, -3, 3, 0, -2, -4, 4, -2, 3, -2, 2, 0, -1, -3, 3, -2, 2, -1, 2, 0, -1, -2, 2, -1, 1, -1, 2, 0, 0, -1, 1, -1, 1, -1, 1]
  | 17 => [-2, -1, 1, 1, -1, 0, 1, -1, -2, -1, 0, 2, -1, -1, 2, -2, -4, -1, 1, 2, -1, -1, 2, -2, -5, -2, 1, 4, -2, -2, 3, -3, -4, -1, 1, 3, -2, -2, 3, -2, -3, -1, 1, 2, -1, -2, 2, -1, -2, 0, 1, 1, -1, -1, 1, -1, -1, 0, 1, 0, 0, -1, 1, -1]
  | 18 => [1, 0, 0, 1, -1, -1, 0, 1, 0, 0, 1, 1, -1, -1, -1, 2, 1, -1, 1, 2, -2, -1, -1, 2, 1, -1, 1, 3, -2, -2, -2, 3, 1, -1, 1, 2, -1, -2, -2, 3, 1, 0, 1, 1, -1, -1, -2, 2, 1, 0, 1, 0, 0, -1, -1, 1, 1, 0, 0, 0, 0, 0, -1, 1]
  | 19 => [0, 0, -1, 0, 2, -1, -1, 0, 1, -1, -2, 1, 2, -1, -1, -1, 1, 0, -3, 1, 3, -2, -1, -1, 1, -1, -4, 2, 4, -2, -2, -2, 1, 0, -3, 1, 3, -1, -2, -2, 1, 0, -2, 0, 3, -1, -1, -2, 1, 0, -2, 0, 2, 0, -1, -1, 0, 0, -1, 0, 1, 0, 0, -1]
  | 20 => [-1, 0, 1, 0, -1, 2, -1, -1, -2, 1, 1, 0, -1, 2, -1, -1, -3, 0, 2, 0, -1, 3, -2, -1, -4, 0, 2, 1, -2, 4, -2, -2, -3, 0, 2, 0, -1, 3, -1, -2, -2, 0, 1, 0, -1, 3, -1, -1, -2, 0, 1, 0, -1, 2, 0, -1, -1, 0, 1, 0, -1, 1, 0, 0]
  | 21 => [1, -1, -1, 1, 0, -1, 2, -1, 1, -3, -1, 2, 0, -1, 2, -1, 2, -3, -2, 3, -1, -1, 3, -2, 2, -5, -3, 5, -1, -2, 4, -2, 2, -4, -3, 4, -1, -1, 3, -1, 1, -3, -2, 3, -1, -1, 3, -1, 1, -2, -1, 2, -1, -1, 2, 0, 1, -1, -1, 1, 0, -1, 1, 0]
  | 22 => [-1, 0, -1, 1, 0, 0, -1, 2, -1, 1, -2, 2, -1, 0, -1, 2, -2, 1, -2, 2, 0, -1, -1, 3, -3, 1, -3, 4, -1, -1, -2, 4, -3, 1, -2, 3, -1, -1, -1, 3, -2, 1, -1, 2, -1, -1, -1, 3, -1, 1, -1, 1, 0, -1, -1, 2, -1, 1, 0, 0, 0, 0, -1, 1]
  | 23 => [-1, -1, 1, 1, -1, 0, 0, -1, -2, -2, 2, 1, 0, -1, 0, -1, -2, -3, 2, 2, -1, 0, -1, -1, -3, -4, 3, 3, -1, -1, -1, -2, -2, -3, 3, 2, -1, -1, -1, -1, -1, -2, 2, 1, 0, -1, -1, -1, -1, -1, 2, 0, 0, 0, -1, -1, 0, -1, 1, 0, 0, 0, 0, -1]
  | 24 => [1, 1, 0, 0, 0, -1, 0, 0, 2, 1, -1, 1, -1, 0, -1, 0, 2, 2, -1, 1, -1, -1, 0, -1, 3, 2, -2, 2, -1, -1, -1, -1, 3, 2, -2, 1, 0, -1, -1, -1, 2, 2, -1, 0, 0, 0, -1, -1, 2, 1, -1, 0, 0, 0, 0, -1, 1, 1, -1, 0, 0, 0, 0, 0]
  | 25 => [0, -1, -1, 0, 2, 0, -1, 0, -1, -1, -1, 0, 3, -1, 0, -1, -1, -2, -1, 0, 4, -1, -1, 0, -2, -3, -2, 1, 5, -1, -1, -1, -2, -2, -1, 0, 4, 0, -1, -1, -1, -2, -1, 0, 3, 0, 0, -1, -1, -1, -1, 0, 2, 0, 0, 0, -1, -1, 0, 0, 1, 0, 0, 0]
  | 26 => [-1, 0, 0, 1, -2, 2, 0, -1, -1, -1, 0, 2, -3, 3, -1, 0, -1, -1, -1, 3, -4, 4, -1, -1, -2, -2, -1, 5, -6, 5, -1, -1, -1, -2, -1, 4, -5, 4, 0, -1, -1, -1, -1, 3, -4, 3, 0, 0, -1, -1, 0, 2, -3, 2, 0, 0, 0, 0, 0, 1, -2, 1, 0, 0]
  | 27 => [0, -1, 0, 1, 0, -2, 2, 0, 0, -1, -1, 2, 0, -3, 3, -1, -1, -1, 0, 2, 0, -4, 4, -1, -1, -2, -1, 4, 0, -6, 5, -1, -1, -1, -1, 3, 0, -5, 4, 0, -1, -1, 0, 2, 0, -4, 3, 0, 0, 0, 0, 1, 0, -3, 2, 0, 0, 0, 0, 0, 1, -2, 1, 0]
  | 28 => [0, 0, -1, 1, 0, 0, -2, 2, -1, 0, 0, 1, 0, 0, -3, 3, 0, -1, -1, 2, 0, 0, -4, 4, -1, -1, -1, 3, 0, 0, -6, 5, -1, -1, 0, 2, 0, 0, -5, 4, 0, 0, 0, 1, 0, 0, -4, 3, 0, 0, 0, 0, 1, 0, -3, 2, 0, 0, 0, 0, 0, 1, -2, 1]
  | 29 => [-1, 0, 1, 0, 0, 0, 0, -2, 0, -1, 0, 1, 0, 0, 0, -3, -1, 0, 0, 1, 0, 0, 0, -4, -1, -1, 0, 2, 0, 0, 0, -6, 0, 0, 0, 1, 0, 0, 0, -5, 0, 0, 0, 0, 1, 0, 0, -4, 0, 0, 0, 0, 0, 1, 0, -3, 0, 0, 0, 0, 0, 0, 1, -2]
  | _ => []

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
  [ dot8List a b 0 0, dot8List a b 0 1, dot8List a b 0 2, dot8List a b 0 3, dot8List a b 0 4, dot8List a b 0 5, dot8List a b 0 6, dot8List a b 0 7, dot8List a b 1 0, dot8List a b 1 1, dot8List a b 1 2, dot8List a b 1 3, dot8List a b 1 4, dot8List a b 1 5, dot8List a b 1 6, dot8List a b 1 7, dot8List a b 2 0, dot8List a b 2 1, dot8List a b 2 2, dot8List a b 2 3, dot8List a b 2 4, dot8List a b 2 5, dot8List a b 2 6, dot8List a b 2 7, dot8List a b 3 0, dot8List a b 3 1, dot8List a b 3 2, dot8List a b 3 3, dot8List a b 3 4, dot8List a b 3 5, dot8List a b 3 6, dot8List a b 3 7, dot8List a b 4 0, dot8List a b 4 1, dot8List a b 4 2, dot8List a b 4 3, dot8List a b 4 4, dot8List a b 4 5, dot8List a b 4 6, dot8List a b 4 7, dot8List a b 5 0, dot8List a b 5 1, dot8List a b 5 2, dot8List a b 5 3, dot8List a b 5 4, dot8List a b 5 5, dot8List a b 5 6, dot8List a b 5 7, dot8List a b 6 0, dot8List a b 6 1, dot8List a b 6 2, dot8List a b 6 3, dot8List a b 6 4, dot8List a b 6 5, dot8List a b 6 6, dot8List a b 6 7, dot8List a b 7 0, dot8List a b 7 1, dot8List a b 7 2, dot8List a b 7 3, dot8List a b 7 4, dot8List a b 7 5, dot8List a b 7 6, dot8List a b 7 7 ]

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
      calc WpowMat (m + 1)
          = mul8 (WpowMat 1) (WpowMat m) := (flatMul8_correct _ _ _ (WFlat_steps ⟨m, by omega⟩)).symm
        _ = W * W ^ m := by rw [← mul8_eq, h1, ih (by omega)]
        _ = W ^ (m + 1) := by rw [pow_succ']
  intro k; exact hgen k.1 k.2

def pair8 (u v : Vec8) : ℤ :=
  ∑ i : Fin 8, u i * (E8 i 0 * v 0 + E8 i 1 * v 1 + E8 i 2 * v 2 + E8 i 3 * v 3 +
                      E8 i 4 * v 4 + E8 i 5 * v 5 + E8 i 6 * v 6 + E8 i 7 * v 7)

private lemma pair_eq_pair8 (u v : Vec8) : pair u v = pair8 u v := by
  simp only [pair, pair8]
  apply Finset.sum_congr rfl; intro i _
  congr 1
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]; ring

private lemma pair_isometry_involution (M : Mat8) (hiso : Mᵀ * E8 * M = E8) (hinv : M * M = 1)
    (r v : Vec8) : pair (M *ᵥ r) v = pair r (M *ᵥ v) := by
  have h1 : ∀ x y : Vec8, pair (M *ᵥ x) (M *ᵥ y) = pair x y := by
    intro x y
    change (M *ᵥ x) ⬝ᵥ (E8 *ᵥ (M *ᵥ y)) = x ⬝ᵥ (E8 *ᵥ y)
    rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, hiso]
  have h2 := h1 r (M *ᵥ v)
  rw [mulVec_mulVec, hinv, one_mulVec] at h2
  exact h2

def u0 : Mat8 :=
  ![![1, 0, 0, 0, 0, -2, 2, 0],
    ![0, 0, 1, -1, 1, -3, 3, 0],
    ![1, 1, 0, -1, 1, -4, 4, 0],
    ![1, 1, 1, -2, 1, -5, 6, 0],
    ![0, 1, 1, -1, 0, -4, 5, 0],
    ![0, 0, 0, 0, 0, -3, 4, 0],
    ![0, 0, 0, 0, 0, -2, 3, 0],
    ![0, 0, 0, 0, 0, -1, 2, -1]]

def cA1 : Vec8 := ![-1, -1, -2, -2, -1, -1, -1, 0]
def cA2 : Vec8 := ![-1, -1, -1, -2, -2, -1, -1, -1]
def cA3 : Vec8 := ![2, 2, 3, 4, 3, 2, 2, 1]
def gamma : Vec8 := ![-1, -2, -2, -3, -2, -2, -1, -1]
def bA : Vec8 := ![-3, -6, -8, -15, -10, -6, -3, -1]

def twoT3 (r : Vec8) : ℤ := pair r gamma
def sixY (r : Vec8) : ℤ := pair r bA

def colClassOfW (w1 w2 : ℤ) : ℤ :=
  if w1 == 0 && w2 == 0 then 0
  else if (w1 == 1 && w2 == 0) || (w1 == -1 && w2 == 1) || (w1 == 0 && w2 == -1) then 1
  else if (w1 == -1 && w2 == 0) || (w1 == 1 && w2 == -1) || (w1 == 0 && w2 == 1) then -1
  else 2

def colClass (r : Vec8) : ℤ := colClassOfW (-pair r cA1) (-pair r cA2)

def u0WFlat : ℕ → List ℤ
  | 0 => [1, 0, 0, 0, 0, -2, 2, 0, 0, 0, 1, -1, 1, -3, 3, 0, 1, 1, 0, -1, 1, -4, 4, 0, 1, 1, 1, -2, 1, -5, 6, 0, 0, 1, 1, -1, 0, -4, 5, 0, 0, 0, 0, 0, 0, -3, 4, 0, 0, 0, 0, 0, 0, -2, 3, 0, 0, 0, 0, 0, 0, -1, 2, -1]
  | 1 => [0, 1, 0, -1, 1, 0, -2, 2, 1, 1, 0, -1, 0, 1, -3, 3, 0, 1, 1, -2, 1, 1, -4, 4, 1, 2, 1, -3, 1, 1, -5, 6, 1, 1, 1, -2, 1, 0, -4, 5, 0, 1, 1, -1, 0, 0, -3, 4, 0, 0, 0, 0, 0, 0, -2, 3, 0, 0, 0, 0, 0, 0, -1, 2]
  | 2 => [0, 0, 1, -1, 0, 1, 0, -2, 0, 1, 1, -2, 1, 0, 1, -3, 1, 1, 1, -2, 0, 1, 1, -4, 1, 2, 2, -4, 1, 1, 1, -5, 1, 2, 1, -3, 1, 1, 0, -4, 1, 1, 1, -2, 1, 0, 0, -3, 0, 1, 1, -1, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, -1]
  | 3 => [1, 1, 0, -1, 0, 0, 1, 0, 1, 1, 1, -2, 0, 1, 0, 1, 1, 2, 1, -3, 1, 0, 1, 1, 2, 3, 2, -5, 1, 1, 1, 1, 1, 2, 2, -4, 1, 1, 1, 0, 1, 2, 1, -3, 1, 1, 0, 0, 1, 1, 1, -2, 1, 0, 0, 0, 0, 1, 1, -1, 0, 0, 0, 0]
  | 4 => [0, -1, -1, 0, 1, 0, 0, 1, 1, -1, -2, 0, 1, 0, 1, 0, 1, -2, -2, 0, 1, 1, 0, 1, 2, -2, -3, -1, 2, 1, 1, 1, 2, -2, -3, 0, 1, 1, 1, 1, 1, -2, -2, 0, 1, 1, 1, 0, 1, -1, -2, 0, 1, 1, 0, 0, 1, -1, -1, 0, 1, 0, 0, 0]
  | 5 => [-1, 1, 1, 0, -2, 1, 0, 0, -2, 2, 2, -1, -2, 1, 0, 1, -2, 3, 2, -1, -3, 1, 1, 0, -3, 4, 3, -2, -4, 2, 1, 1, -3, 3, 2, -1, -3, 1, 1, 1, -2, 2, 1, 0, -3, 1, 1, 1, -2, 1, 1, 0, -2, 1, 1, 0, -1, 1, 0, 0, -1, 1, 0, 0]
  | 6 => [1, 0, 1, -1, 1, -2, 1, 0, 2, -1, 1, -1, 1, -2, 1, 0, 2, -1, 2, -2, 2, -3, 1, 1, 3, -1, 3, -3, 2, -4, 2, 1, 2, -1, 3, -2, 1, -3, 1, 1, 1, -1, 2, -1, 1, -3, 1, 1, 1, -1, 1, 0, 0, -2, 1, 1, 0, -1, 1, 0, 0, -1, 1, 0]
  | 7 => [1, 1, -1, -1, 1, 1, -2, 1, 1, 3, -1, -2, 1, 1, -2, 1, 2, 3, -2, -2, 1, 2, -3, 1, 3, 5, -2, -4, 2, 2, -4, 2, 3, 4, -2, -3, 2, 1, -3, 1, 2, 3, -1, -2, 1, 1, -3, 1, 1, 2, -1, -1, 1, 0, -2, 1, 1, 1, -1, 0, 0, 0, -1, 1]
  | 8 => [-1, 0, 1, -1, 0, 1, 1, -2, -1, -1, 2, -2, 1, 1, 1, -2, -2, 0, 3, -3, 1, 1, 2, -3, -2, 0, 4, -5, 2, 2, 2, -4, -2, 0, 3, -4, 2, 2, 1, -3, -1, 0, 2, -3, 2, 1, 1, -3, -1, 0, 2, -2, 1, 1, 0, -2, -1, 0, 1, -1, 1, 0, 0, -1]
  | 9 => [1, 0, 0, 0, -1, 0, 1, 1, 2, 1, -1, 0, -2, 1, 1, 1, 3, 0, -1, 0, -2, 1, 1, 2, 4, 1, -1, -1, -3, 2, 2, 2, 3, 0, -1, 0, -3, 2, 2, 1, 2, 0, -1, 0, -2, 2, 1, 1, 2, 0, -1, 0, -1, 1, 1, 0, 1, 0, 0, 0, -1, 1, 0, 0]
  | 10 => [0, 0, -1, 0, 1, -1, 0, 1, -1, 0, 0, -1, 2, -2, 1, 1, -1, 1, -1, -1, 2, -2, 1, 1, -1, 1, -1, -2, 3, -3, 2, 2, -1, 1, -1, -1, 2, -3, 2, 2, -1, 0, -1, 0, 1, -2, 2, 1, -1, 0, -1, 0, 1, -1, 1, 1, 0, 0, -1, 0, 1, -1, 1, 0]
  | 11 => [-1, 1, 2, -1, -1, 1, -1, 0, 0, 1, 2, -1, -2, 2, -2, 1, -1, 1, 4, -2, -2, 2, -2, 1, -1, 2, 5, -3, -3, 3, -3, 2, -1, 1, 4, -2, -2, 2, -3, 2, -1, 1, 3, -1, -2, 1, -2, 2, -1, 0, 2, 0, -2, 1, -1, 1, -1, 0, 1, 0, -1, 1, -1, 1]
  | 12 => [2, 0, 0, -1, 1, -1, 1, -1, 2, 1, 0, -2, 2, -2, 2, -2, 4, 1, -1, -2, 2, -2, 2, -2, 5, 2, 0, -4, 3, -3, 3, -3, 4, 2, 0, -3, 2, -2, 2, -3, 3, 1, 0, -2, 2, -2, 1, -2, 2, 1, 0, -1, 1, -2, 1, -1, 1, 0, 0, 0, 0, -1, 1, -1]
  | 13 => [0, 1, -1, -1, 1, 1, -1, 1, 0, 1, 0, -2, 1, 2, -2, 2, -1, 2, 0, -3, 2, 2, -2, 2, 0, 3, 0, -5, 3, 3, -3, 3, 0, 2, 0, -4, 3, 2, -2, 2, 0, 2, 0, -3, 2, 2, -2, 1, 0, 1, 0, -2, 2, 1, -2, 1, 0, 1, 0, -1, 1, 0, -1, 1]
  | 14 => [-1, -1, 1, 0, -1, 1, 1, -1, 0, -1, 0, 0, -1, 1, 2, -2, 0, -2, 1, 0, -2, 2, 2, -2, 0, -2, 1, -1, -2, 3, 3, -3, 0, -2, 0, 0, -2, 3, 2, -2, 0, -2, 0, 0, -1, 2, 2, -2, 0, -1, 0, 0, -1, 2, 1, -2, 0, -1, 0, 0, 0, 1, 0, -1]
  | 15 => [1, 1, 0, 0, -1, -1, 1, 1, 0, 2, 1, -1, -1, -1, 1, 2, 1, 3, 0, -1, -1, -2, 2, 2, 1, 4, 1, -2, -2, -2, 3, 3, 0, 3, 1, -1, -2, -2, 3, 2, 0, 2, 0, 0, -2, -1, 2, 2, 0, 1, 0, 0, -1, -1, 2, 1, 0, 1, 0, 0, -1, 0, 1, 0]
  | 16 => [0, 0, 0, -1, 2, -1, -1, 1, 1, -1, 0, -1, 2, -1, -1, 1, 0, -1, 1, -2, 3, -1, -2, 2, 1, -1, 1, -3, 4, -2, -2, 3, 1, -1, 1, -2, 3, -2, -2, 3, 0, -1, 1, -1, 2, -2, -1, 2, 0, -1, 0, 0, 1, -1, -1, 2, 0, -1, 0, 0, 1, -1, 0, 1]
  | 17 => [0, 1, 1, -1, -1, 2, -1, -1, 0, 3, 1, -2, -1, 2, -1, -1, 1, 3, 1, -2, -2, 3, -1, -2, 1, 5, 2, -4, -2, 4, -2, -2, 1, 4, 1, -3, -1, 3, -2, -2, 1, 3, 1, -2, -1, 2, -2, -1, 0, 2, 1, -1, -1, 1, -1, -1, 0, 1, 0, 0, -1, 1, -1, 0]
  | 18 => [1, 0, 0, -1, 1, -1, 2, -1, 1, -1, 1, -2, 2, -1, 2, -1, 1, 0, 1, -3, 3, -2, 3, -1, 2, 0, 2, -5, 4, -2, 4, -2, 1, 0, 2, -4, 3, -1, 3, -2, 1, 0, 1, -3, 3, -1, 2, -2, 1, 0, 1, -2, 2, -1, 1, -1, 0, 0, 1, -1, 1, -1, 1, -1]
  | 19 => [0, 0, -1, 0, 0, 1, -1, 2, 1, 1, -2, 0, -1, 2, -1, 2, 1, 0, -2, 0, -1, 3, -2, 3, 2, 1, -3, -1, -1, 4, -2, 4, 2, 0, -3, 0, -1, 3, -1, 3, 1, 0, -2, 0, -1, 3, -1, 2, 1, 0, -2, 0, 0, 2, -1, 1, 1, 0, -1, 0, 0, 1, -1, 1]
  | 20 => [-1, 0, 1, 0, -1, 0, 1, -1, -2, 0, 2, -1, 0, -1, 2, -1, -2, 1, 2, -1, -1, -1, 3, -2, -3, 1, 3, -2, -1, -1, 4, -2, -3, 1, 2, -1, -1, -1, 3, -1, -2, 0, 1, 0, -1, -1, 3, -1, -2, 0, 1, 0, -1, 0, 2, -1, -1, 0, 0, 0, 0, 0, 1, -1]
  | 21 => [1, 1, 1, -1, 0, -1, 0, 1, 2, 1, 1, -1, -1, 0, -1, 2, 2, 1, 2, -2, 0, -1, -1, 3, 3, 2, 3, -3, -1, -1, -1, 4, 2, 1, 3, -2, -1, -1, -1, 3, 1, 1, 2, -1, -1, -1, -1, 3, 1, 0, 1, 0, -1, -1, 0, 2, 0, 0, 1, 0, -1, 0, 0, 1]
  | 22 => [1, 0, -1, -1, 2, 0, -1, 0, 1, 1, -1, -2, 3, -1, 0, -1, 2, 1, -2, -2, 3, 0, -1, -1, 3, 2, -2, -4, 5, -1, -1, -1, 3, 2, -2, -3, 4, -1, -1, -1, 2, 1, -1, -2, 3, -1, -1, -1, 1, 1, -1, -1, 2, -1, -1, 0, 1, 0, -1, 0, 1, -1, 0, 0]
  | 23 => [-1, 1, 1, -1, -1, 2, 0, -1, -1, 1, 2, -2, -1, 3, -1, 0, -2, 2, 3, -3, -1, 3, 0, -1, -2, 3, 4, -5, -1, 5, -1, -1, -2, 2, 3, -4, 0, 4, -1, -1, -1, 2, 2, -3, 0, 3, -1, -1, -1, 1, 2, -2, 0, 2, -1, -1, -1, 1, 1, -1, 0, 1, -1, 0]
  | 24 => [1, -1, 0, 0, 0, -1, 2, 0, 2, -1, -1, 0, 0, -1, 3, -1, 3, -2, -1, 0, 0, -1, 3, 0, 4, -2, -1, -1, 0, -1, 5, -1, 3, -2, -1, 0, -1, 0, 4, -1, 2, -2, -1, 0, 0, 0, 3, -1, 2, -1, -1, 0, 0, 0, 2, -1, 1, -1, 0, 0, 0, 0, 1, -1]
  | 25 => [0, 1, -1, 0, 0, 0, -1, 2, -1, 2, 0, -1, 0, 0, -1, 3, -1, 3, -1, -1, 0, 0, -1, 3, -1, 4, -1, -2, 0, 0, -1, 5, -1, 3, -1, -1, 0, -1, 0, 4, -1, 2, -1, 0, -1, 0, 0, 3, -1, 1, -1, 0, 0, 0, 0, 2, 0, 1, -1, 0, 0, 0, 0, 1]
  | 26 => [-1, 0, 2, -1, 0, 0, 0, -1, 0, -1, 2, -1, 0, 0, 0, -1, -1, -1, 4, -2, 0, 0, 0, -1, -1, -1, 5, -3, 0, 0, 0, -1, -1, -1, 4, -2, 0, 0, -1, 0, -1, -1, 3, -1, 0, -1, 0, 0, -1, -1, 2, 0, -1, 0, 0, 0, -1, -1, 1, 0, 0, 0, 0, 0]
  | 27 => [2, 1, 0, -1, 0, 0, 0, 0, 2, 3, 0, -2, 0, 0, 0, 0, 4, 3, -1, -2, 0, 0, 0, 0, 5, 5, 0, -4, 0, 0, 0, 0, 4, 4, 0, -3, 0, 0, 0, -1, 3, 3, 0, -2, 0, 0, -1, 0, 2, 2, 0, -1, 0, -1, 0, 0, 1, 1, 0, 0, -1, 0, 0, 0]
  | 28 => [0, 0, -1, -1, 2, 0, 0, 0, 0, -1, 0, -2, 3, 0, 0, 0, -1, 0, 0, -3, 4, 0, 0, 0, 0, 0, 0, -5, 6, 0, 0, 0, 0, 0, 0, -4, 5, 0, 0, 0, 0, 0, 0, -3, 4, 0, 0, -1, 0, 0, 0, -2, 3, 0, -1, 0, 0, 0, 0, -1, 2, -1, 0, 0]
  | 29 => [-1, 0, 1, 0, -2, 2, 0, 0, 0, 1, 0, 0, -3, 3, 0, 0, 0, 0, 1, 0, -4, 4, 0, 0, 0, 1, 1, -1, -5, 6, 0, 0, 0, 0, 0, 0, -4, 5, 0, 0, 0, 0, 0, 0, -3, 4, 0, 0, 0, 0, 0, 0, -2, 3, 0, -1, 0, 0, 0, 0, -1, 2, -1, 0]
  | _ => []

def invFlat (sgn : Bool) (k : Fin 30) : List ℤ :=
  if sgn then u0WFlat k.1 else (u0WFlat k.1).map (-·)

def Wpow (k : Fin 30) : Mat8 := WpowMat k.1

def invMat (sgn : Bool) (k : Fin 30) : Mat8 :=
  if sgn then mul8 u0 (Wpow k) else -mul8 u0 (Wpow k)

def all60Idx : List (Bool × Fin 30) :=
  [true, false].flatMap fun sgn => (List.finRange 30).map fun k => (sgn, k)

theorem u0_inverts_W :
    u0 * u0 = 1 ∧ u0ᵀ * E8 * u0 = E8 ∧ u0 * W * u0 = W ^ 29 ∧
    u0 *ᵥ b = -b ∧ u0 *ᵥ bA = -bA ∧ u0 *ᵥ gamma = -gamma := by
  have hw29 : W ^ 29 = WpowMat 29 := (WpowMat_eq_pow 29).symm
  simp only [hw29, mul8_eq, mulVec8_eq]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel⟩

private lemma W_core_facts :
    W * W ^ 29 = 1 ∧ W ^ 29 * W = 1 ∧ Wᵀ * E8 * W = E8 ∧
    W *ᵥ b = b ∧ W *ᵥ bA = bA ∧ W *ᵥ gamma = -gamma ∧
    W *ᵥ cA1 = cA3 ∧ W *ᵥ cA2 = cA1 ∧ W *ᵥ cA3 = cA2 ∧
    u0 *ᵥ cA1 = cA2 ∧ u0 *ᵥ cA2 = cA1 ∧ u0 *ᵥ cA3 = cA3 := by
  have hw29 : W ^ 29 = WpowMat 29 := (WpowMat_eq_pow 29).symm
  simp only [hw29, mul8_eq, mulVec8_eq]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel⟩

private lemma invMat_algebra (s : Bool) (k : Fin 30) :
    let c := invMat s k
    c * c = 1 ∧ cᵀ * E8 * c = E8 ∧ c * W * c = W ^ 29 ∧
    c *ᵥ b = (if s then -b else b) ∧
    c *ᵥ bA = (if s then -bA else bA) ∧
    c *ᵥ gamma = (if (s != (k.1 % 2 == 1)) then -gamma else gamma) ∧
    (c *ᵥ cA1 = (if s then 1 else -1) • (if k.1 % 3 == 0 then cA2 else if k.1 % 3 == 1 then cA3 else cA1)) ∧
    (c *ᵥ cA2 = (if s then 1 else -1) • (if k.1 % 3 == 0 then cA1 else if k.1 % 3 == 1 then cA2 else cA3)) := by
  have ⟨hu_sq, hu_iso, hu_inv, hu_b, hu_bA, hu_g⟩ := u0_inverts_W
  have ⟨hw_r, hw_l, hw_iso, hw_b, hw_bA, hw_g, hw_c1, hw_c2, hw_c3, hu_c1, hu_c2, hu_c3⟩ := W_core_facts
  have hpow_iso : ∀ n : ℕ, (W ^ n)ᵀ * E8 * (W ^ n) = E8 := by
    intro n; induction n with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, Matrix.transpose_mul]
      calc (Wᵀ * (W ^ m)ᵀ) * E8 * (W ^ m * W)
          = Wᵀ * ((W ^ m)ᵀ * E8 * (W ^ m)) * W := by simp only [Matrix.mul_assoc]
        _ = Wᵀ * E8 * W := by rw [ih]
        _ = E8 := hw_iso
  have hpow_inv : ∀ n : ℕ, u0 * (W ^ n) * u0 = (W ^ 29) ^ n := by
    intro n; induction n with
    | zero => simp [hu_sq]
    | succ m ih =>
      calc u0 * (W ^ m * W) * u0
          = (u0 * W ^ m * u0) * (u0 * W * u0) := by
              simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc u0 u0, hu_sq, Matrix.one_mul]
        _ = (W ^ 29) ^ m * W ^ 29 := by rw [ih, hu_inv]
        _ = (W ^ 29) ^ (m + 1) := (pow_succ _ _).symm
  have hpow_cancel : ∀ n : ℕ, (W ^ 29) ^ n * W ^ n = 1 := by
    intro n; induction n with
    | zero => simp
    | succ m ih =>
      calc (W ^ 29) ^ (m + 1) * W ^ (m + 1)
          = (W ^ 29) ^ m * (W ^ 29 * W) * W ^ m := by
              rw [pow_succ (W ^ 29) m, pow_succ' W m]; simp only [Matrix.mul_assoc]
        _ = (W ^ 29) ^ m * W ^ m := by rw [hw_l, Matrix.mul_one]
        _ = 1 := ih
  have hcomm_u0 : ∀ n : ℕ, W ^ n * u0 = u0 * (W ^ 29) ^ n := by
    intro n
    calc W ^ n * u0 = (u0 * u0) * (W ^ n * u0) := by rw [hu_sq, Matrix.one_mul]
      _ = u0 * (u0 * W ^ n * u0) := by simp only [Matrix.mul_assoc]
      _ = u0 * (W ^ 29) ^ n := by rw [hpow_inv n]
  have hW_b : ∀ n : ℕ, (W ^ n) *ᵥ b = b := by
    intro n; induction n with
    | zero => simp
    | succ m ih => rw [pow_succ', ← mulVec_mulVec, ih, hw_b]
  have hW_bA : ∀ n : ℕ, (W ^ n) *ᵥ bA = bA := by
    intro n; induction n with
    | zero => simp
    | succ m ih => rw [pow_succ', ← mulVec_mulVec, ih, hw_bA]
  have hW_g : ∀ n : ℕ, (W ^ n) *ᵥ gamma = if n % 2 == 1 then -gamma else gamma := by
    intro n; induction n with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', ← mulVec_mulVec, ih]
      by_cases hm : m % 2 = 1
      · have hsm : (m + 1) % 2 = 0 := by omega
        simp [hm, hsm, mulVec_neg, hw_g]
      · have hsm : (m + 1) % 2 = 1 := by omega
        simp [hm, hsm, hw_g]
  have hW_c : ∀ n : ℕ,
      ((W ^ n) *ᵥ cA1 = if n % 3 == 0 then cA1 else if n % 3 == 1 then cA3 else cA2) ∧
      ((W ^ n) *ᵥ cA2 = if n % 3 == 0 then cA2 else if n % 3 == 1 then cA1 else cA3) ∧
      ((W ^ n) *ᵥ cA3 = if n % 3 == 0 then cA3 else if n % 3 == 1 then cA2 else cA1) := by
    intro n; induction n with
    | zero => simp
    | succ m ih =>
      rcases ih with ⟨i1, i2, i3⟩
      rw [pow_succ', ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, i1, i2, i3]
      by_cases h0 : m % 3 = 0 <;> by_cases h1 : m % 3 = 1
      · omega
      · have hs : (m + 1) % 3 = 1 := by omega
        have hm0 : m % 3 = 0 := by omega
        simp [hs, hm0, hw_c1, hw_c2, hw_c3]
      · have hs : (m + 1) % 3 = 2 := by omega
        simp [hs, h1, hw_c1, hw_c2, hw_c3]
      · have hs : (m + 1) % 3 = 0 := by omega
        simp [hs, h0, h1, hw_c1, hw_c2, hw_c3]
  have hpows : Wpow k = W ^ k.1 := WpowMat_eq_pow k
  have hbase_sq : (u0 * W ^ k.1) * (u0 * W ^ k.1) = 1 := by
    calc (u0 * W ^ k.1) * (u0 * W ^ k.1) = (u0 * W ^ k.1 * u0) * W ^ k.1 := by simp only [Matrix.mul_assoc]
      _ = (W ^ 29) ^ k.1 * W ^ k.1 := by rw [hpow_inv k.1]
      _ = 1 := hpow_cancel k.1
  have hbase_iso : (u0 * W ^ k.1)ᵀ * E8 * (u0 * W ^ k.1) = E8 := by
    rw [Matrix.transpose_mul]
    calc (W ^ k.1)ᵀ * u0ᵀ * E8 * (u0 * W ^ k.1)
        = (W ^ k.1)ᵀ * (u0ᵀ * E8 * u0) * W ^ k.1 := by simp only [Matrix.mul_assoc]
      _ = (W ^ k.1)ᵀ * E8 * W ^ k.1 := by rw [hu_iso]
      _ = E8 := hpow_iso k.1
  have hbase_conj : (u0 * W ^ k.1) * W * (u0 * W ^ k.1) = W ^ 29 := by
    calc (u0 * W ^ k.1) * W * (u0 * W ^ k.1)
        = u0 * ((W ^ k.1 * W) * u0) * W ^ k.1 := by simp only [Matrix.mul_assoc]
      _ = u0 * (W ^ (k.1 + 1) * u0) * W ^ k.1 := by rw [← pow_succ]
      _ = (u0 * u0) * (W ^ 29) ^ (k.1 + 1) * W ^ k.1 := by rw [hcomm_u0 (k.1 + 1)]; simp only [Matrix.mul_assoc]
      _ = W ^ 29 * ((W ^ 29) ^ k.1 * W ^ k.1) := by rw [hu_sq, Matrix.one_mul, pow_succ' (W ^ 29) k.1]; simp only [Matrix.mul_assoc]
      _ = W ^ 29 := by rw [hpow_cancel k.1, Matrix.mul_one]
  dsimp only [invMat]
  rw [← mul8_eq, hpows]
  have ⟨hc1, hc2, hc3⟩ := hW_c k.1
  cases s
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_bne, neg_mul, mul_neg, neg_neg,
               Matrix.transpose_neg, neg_mulVec]
    refine ⟨hbase_sq, hbase_iso, hbase_conj, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← mulVec_mulVec, hW_b, hu_b, neg_neg]
    · rw [← mulVec_mulVec, hW_bA, hu_bA, neg_neg]
    · rw [← mulVec_mulVec, hW_g]
      by_cases hk : k.1 % 2 = 1 <;> simp [hk, mulVec_neg, hu_g]
    · rw [← mulVec_mulVec, hc1]
      by_cases hm0 : k.1 % 3 = 0 <;> by_cases hm1 : k.1 % 3 = 1 <;>
        simp [hm0, hm1, hu_c1, hu_c2, hu_c3, one_smul, neg_smul]
    · rw [← mulVec_mulVec, hc2]
      by_cases hm0 : k.1 % 3 = 0 <;> by_cases hm1 : k.1 % 3 = 1 <;>
        simp [hm0, hm1, hu_c1, hu_c2, hu_c3, one_smul, neg_smul]
  · simp only [↓reduceIte, Bool.true_bne]
    refine ⟨hbase_sq, hbase_iso, hbase_conj, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← mulVec_mulVec, hW_b, hu_b]
    · rw [← mulVec_mulVec, hW_bA, hu_bA]
    · rw [← mulVec_mulVec, hW_g]
      by_cases hk : k.1 % 2 = 1 <;> simp [hk, mulVec_neg, hu_g]
    · rw [← mulVec_mulVec, hc1]
      by_cases hm0 : k.1 % 3 = 0 <;> by_cases hm1 : k.1 % 3 = 1 <;>
        simp [hm0, hm1, hu_c1, hu_c2, hu_c3, one_smul]
    · rw [← mulVec_mulVec, hc2]
      by_cases hm0 : k.1 % 3 = 0 <;> by_cases hm1 : k.1 % 3 = 1 <;>
        simp [hm0, hm1, hu_c1, hu_c2, hu_c3, one_smul]

def matToList8 (M : Mat8) : List ℤ :=
  (List.finRange 8).flatMap fun r => (List.finRange 8).map fun c => M r c

def u0WMat (k : ℕ) : Mat8 :=
  let v := u0WFlat k
  Matrix.of fun r c => v.getD (8 * r.1 + c.1) 0

private lemma u0WFlat_steps : ∀ k : Fin 30, flatMul8 (u0WFlat 0) (WFlat k.1) = u0WFlat k.1 := by
  intro k; revert k; decide +kernel

private lemma u0WMat_eq : ∀ k : Fin 30, mul8 u0 (Wpow k) = u0WMat k.1 := by
  have hu0 : Matrix.of (fun r c : Fin 8 => (u0WFlat 0).getD (8 * r.1 + c.1) 0) = u0 := by decide +kernel
  intro k
  have h1 := flatMul8_correct _ _ _ (u0WFlat_steps k)
  rw [hu0] at h1
  exact h1

private lemma matToList8_u0WMat : ∀ k : Fin 30, matToList8 (u0WMat k.1) = u0WFlat k.1 := by
  intro k; revert k; decide +kernel

private lemma matToList8_neg (M : Mat8) : matToList8 (-M) = (matToList8 M).map (-·) := by
  simp only [matToList8, Matrix.neg_apply, List.map_flatMap, List.map_map]; rfl

private lemma matToList8_invMat (s : Bool) (k : Fin 30) : matToList8 (invMat s k) = invFlat s k := by
  cases s
  · simp [invMat, invFlat, u0WMat_eq k, matToList8_neg, matToList8_u0WMat k]
  · simp [invMat, invFlat, u0WMat_eq k, matToList8_u0WMat k]

theorem sixty_inverters_are_involutions :
    (all60Idx.map fun (s, k) => invMat s k).Nodup ∧
    (all60Idx.all fun (s, k) =>
      let c := invMat s k
      decide (mul8 c c = 1 ∧ mul8 c (mul8 W c) = WpowMat 29 ∧
        mulVec8 c b = if s then -b else b)) = true ∧
    (∀ s : Bool, ∀ k : Fin 30,
      let c := invMat s k
      c * c = 1 ∧ cᵀ * E8 * c = E8 ∧ c * W * c = W ^ 29 ∧
      c *ᵥ b = (if s then -b else b)) := by
  have hndF : (all60Idx.map fun (s, k) => invFlat s k).Nodup := by decide +kernel
  have hnd : (all60Idx.map fun (s, k) => invMat s k).Nodup := by
    have hmap : (all60Idx.map fun (s, k) => invFlat s k) =
                ((all60Idx.map fun (s, k) => invMat s k).map matToList8) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro x _; exact (matToList8_invMat x.1 x.2).symm
    rw [hmap] at hndF
    exact List.Nodup.of_map matToList8 hndF
  refine ⟨hnd, ?_, ?_⟩
  · apply List.all_eq_true.mpr
    intro ⟨s, k⟩ _
    have ⟨hsq, _, hconj, hb, _⟩ := invMat_algebra s k
    have hw29 : WpowMat 29 = W ^ 29 := WpowMat_eq_pow 29
    simp only [decide_eq_true_eq]
    rw [← mul8_eq, ← mul8_eq, ← mul8_eq, ← mul_assoc, hw29, ← mulVec8_eq]
    exact ⟨hsq, hconj, hb⟩
  · intro s k
    have ⟨hsq, hiso, hconj, hb, _⟩ := invMat_algebra s k
    exact ⟨hsq, hiso, hconj, hb⟩

private lemma c_action_on_dual_vectors :
    ∀ s : Bool, ∀ k : Fin 30,
      let c := invMat s k
      c *ᵥ bA = (if s then -bA else bA) ∧
      c *ᵥ gamma = (if (s != (k.1 % 2 == 1)) then -gamma else gamma) ∧
      (c *ᵥ cA1 = (if s then 1 else -1) • (if k.1 % 3 == 0 then cA2 else if k.1 % 3 == 1 then cA3 else cA1)) ∧
      (c *ᵥ cA2 = (if s then 1 else -1) • (if k.1 % 3 == 0 then cA1 else if k.1 % 3 == 1 then cA2 else cA3)) := by
  intro s k
  have ⟨_, _, _, _, hbA, hg, hc1, hc2⟩ := invMat_algebra s k
  exact ⟨hbA, hg, hc1, hc2⟩

private def validColWeight (w1 w2 : ℤ) : Prop :=
  (w1 = 0 ∧ w2 = 0) ∨
  (w1 = 1 ∧ w2 = 0) ∨ (w1 = -1 ∧ w2 = 1) ∨ (w1 = 0 ∧ w2 = -1) ∨
  (w1 = -1 ∧ w2 = 0) ∨ (w1 = 1 ∧ w2 = -1) ∨ (w1 = 0 ∧ w2 = 1) ∨
  (w1 = 1 ∧ w2 = 1) ∨ (w1 = -1 ∧ w2 = -1) ∨ (w1 = 2 ∧ w2 = -1) ∨
  (w1 = -2 ∧ w2 = 1) ∨ (w1 = 1 ∧ w2 = -2) ∨ (w1 = -1 ∧ w2 = 2)

private lemma rl_cA_weights :
    ∀ r ∈ rl,
      -pair r cA3 = -(-pair r cA1) - (-pair r cA2) ∧
      validColWeight (-pair r cA1) (-pair r cA2) := by
  have h : (rl.all fun r =>
      let w1 := -pair8 r cA1; let w2 := -pair8 r cA2; let w3 := -pair8 r cA3
      decide (w3 = -w1 - w2 ∧
        ((w1 = 0 ∧ w2 = 0) ∨
         (w1 = 1 ∧ w2 = 0) ∨ (w1 = -1 ∧ w2 = 1) ∨ (w1 = 0 ∧ w2 = -1) ∨
         (w1 = -1 ∧ w2 = 0) ∨ (w1 = 1 ∧ w2 = -1) ∨ (w1 = 0 ∧ w2 = 1) ∨
         (w1 = 1 ∧ w2 = 1) ∨ (w1 = -1 ∧ w2 = -1) ∨ (w1 = 2 ∧ w2 = -1) ∨
         (w1 = -2 ∧ w2 = 1) ∨ (w1 = 1 ∧ w2 = -2) ∨ (w1 = -1 ∧ w2 = 2)))) = true := by
    decide +kernel
  intro r hr
  simpa [pair_eq_pair8, validColWeight] using decide_eq_true_iff.mp (List.all_eq_true.mp h r hr)

private def flipCol (s : Bool) (c : ℤ) : ℤ :=
  if c = 2 then 2 else if s then -c else c

private lemma colClassOfW_symm_mod (w1 w2 : ℤ) (hw : validColWeight w1 w2) :
    colClassOfW w2 w1 = flipCol true (colClassOfW w1 w2) ∧
    colClassOfW (-w1 - w2) w2 = flipCol true (colClassOfW w1 w2) ∧
    colClassOfW w1 (-w1 - w2) = flipCol true (colClassOfW w1 w2) ∧
    colClassOfW (-w2) (-w1) = flipCol false (colClassOfW w1 w2) ∧
    colClassOfW (w1 + w2) (-w2) = flipCol false (colClassOfW w1 w2) ∧
    colClassOfW (-w1) (w1 + w2) = flipCol false (colClassOfW w1 w2) := by
  rcases hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
                 ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

private lemma pair_neg_right (x v : Vec8) : pair x (-v) = -pair x v := by
  simp only [pair, Matrix.mulVec_neg, dotProduct_neg]

private lemma pair_smul_right (x : Vec8) (a : ℤ) (v : Vec8) : pair x (a • v) = a * pair x v := by
  simp only [pair, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]

private lemma colClassOfW_inv_case (s : Bool) (m : ℕ) (x1 x2 x3 : ℤ)
    (hx3 : x3 = -x1 - x2) (hw : validColWeight x1 x2) :
    colClassOfW
      ((if s then 1 else -1) * (if m % 3 == 0 then x2 else if m % 3 == 1 then x3 else x1))
      ((if s then 1 else -1) * (if m % 3 == 0 then x1 else if m % 3 == 1 then x2 else x3)) =
    flipCol s (colClassOfW x1 x2) := by
  subst hx3
  have hm : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
  have ⟨hs0, hs1, hs2, ht0, ht1, ht2⟩ := colClassOfW_symm_mod x1 x2 hw
  cases s
  · change colClassOfW
        ((-1 : ℤ) * (if (m % 3 == 0) = true then x2 else if (m % 3 == 1) = true then -x1 - x2 else x1))
        ((-1 : ℤ) * (if (m % 3 == 0) = true then x1 else if (m % 3 == 1) = true then x2 else -x1 - x2)) =
      flipCol false (colClassOfW x1 x2)
    rcases hm with h0 | h1 | h2
    · rw [if_pos (beq_iff_eq.mpr h0), if_pos (beq_iff_eq.mpr h0)]
      rw [show (-1 : ℤ) * x2 = -x2 by ring, show (-1 : ℤ) * x1 = -x1 by ring]
      exact ht0
    · have hne0 : (m % 3 == 0) ≠ true := by intro h; have := beq_iff_eq.mp h; omega
      rw [if_neg hne0, if_neg hne0, if_pos (beq_iff_eq.mpr h1), if_pos (beq_iff_eq.mpr h1)]
      rw [show (-1 : ℤ) * (-x1 - x2) = x1 + x2 by ring, show (-1 : ℤ) * x2 = -x2 by ring]
      exact ht1
    · have hne0 : (m % 3 == 0) ≠ true := by intro h; have := beq_iff_eq.mp h; omega
      have hne1 : (m % 3 == 1) ≠ true := by intro h; have := beq_iff_eq.mp h; omega
      rw [if_neg hne0, if_neg hne0, if_neg hne1, if_neg hne1]
      rw [show (-1 : ℤ) * x1 = -x1 by ring, show (-1 : ℤ) * (-x1 - x2) = x1 + x2 by ring]
      exact ht2
  · change colClassOfW
        ((1 : ℤ) * (if (m % 3 == 0) = true then x2 else if (m % 3 == 1) = true then -x1 - x2 else x1))
        ((1 : ℤ) * (if (m % 3 == 0) = true then x1 else if (m % 3 == 1) = true then x2 else -x1 - x2)) =
      flipCol true (colClassOfW x1 x2)
    rcases hm with h0 | h1 | h2
    · rw [if_pos (beq_iff_eq.mpr h0), if_pos (beq_iff_eq.mpr h0), one_mul, one_mul]
      exact hs0
    · have hne0 : (m % 3 == 0) ≠ true := by intro h; have := beq_iff_eq.mp h; omega
      rw [if_neg hne0, if_neg hne0, if_pos (beq_iff_eq.mpr h1), if_pos (beq_iff_eq.mpr h1), one_mul, one_mul]
      exact hs1
    · have hne0 : (m % 3 == 0) ≠ true := by intro h; have := beq_iff_eq.mp h; omega
      have hne1 : (m % 3 == 1) ≠ true := by intro h; have := beq_iff_eq.mp h; omega
      rw [if_neg hne0, if_neg hne0, if_neg hne1, if_neg hne1, one_mul, one_mul]
      exact hs2

theorem inverters_on_readingA_labels :
    ∀ s : Bool, ∀ k : Fin 30, ∀ r ∈ rl,
      let c := invMat s k
      sixY (c *ᵥ r) = (if s then -sixY r else sixY r) ∧
      twoT3 (c *ᵥ r) = (if (s != (k.1 % 2 == 1)) then -twoT3 r else twoT3 r) ∧
      colClass (c *ᵥ r) = (if colClass r = 2 then 2 else if s then -colClass r else colClass r) := by
  intro s k r hr
  have ⟨hinv, hiso, _, _⟩ := sixty_inverters_are_involutions.2.2 s k
  have ⟨hbA, hgam, hc1, hc2⟩ := c_action_on_dual_vectors s k
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [sixY]
    rw [pair_isometry_involution (invMat s k) hiso hinv r bA, hbA]
    cases s <;> simp only [↓reduceIte, Bool.false_eq_true, pair_neg_right]
  · dsimp only [twoT3]
    rw [pair_isometry_involution (invMat s k) hiso hinv r gamma, hgam]
    cases (s != (k.1 % 2 == 1)) <;> simp only [↓reduceIte, Bool.false_eq_true, pair_neg_right]
  · dsimp only [colClass]
    rw [pair_isometry_involution (invMat s k) hiso hinv r cA1,
        pair_isometry_involution (invMat s k) hiso hinv r cA2,
        hc1, hc2, pair_smul_right, pair_smul_right]
    have hif : ∀ (b : Bool) (u v : Vec8),
        pair r (if b then u else v) = if b then pair r u else pair r v := by
      intro b u v; cases b <;> rfl
    have hneg_mul : ∀ (a b : ℤ), -(a * b) = a * (-b) := fun a b => by ring
    have hneg_if : ∀ (b : Bool) (u v : ℤ), -(if b then u else v) = if b then -u else -v := by
      intro b u v; cases b <;> rfl
    rw [hif, hif, hif, hif, hneg_mul, hneg_mul, hneg_if, hneg_if, hneg_if, hneg_if]
    have ⟨hsum, hwt⟩ := rl_cA_weights r hr
    exact colClassOfW_inv_case s k.1 (-pair r cA1) (-pair r cA2) (-pair r cA3) hsum hwt

def sRoots : Fin 4 → Vec8
  | 0 => ![-1, -1, -1, -2, -2, -1, 0, 0]
  | 1 => ![-1, -2, -3, -4, -3, -2, -1, 0]
  | 2 => ![-1, -2, -2, -4, -3, -2, -2, -1]
  | 3 => ![-1, -1, -2, -3, -2, -2, -1, -1]

def reflVec (r : Vec8) : Mat8 :=
  Matrix.of fun i j => (if i = j then 1 else 0) - r i * (∑ k : Fin 8, E8 k j * r k)

def matOfFlat (v : List ℤ) : Mat8 :=
  Matrix.of fun r c => v.getD (8 * r.1 + c.1) 0

def rfFlat : Fin 4 → List ℤ
  | 0 => [0, 0, 1, 0, -1, 0, 1, 0, -1, 1, 1, 0, -1, 0, 1, 0, -1, 0, 2, 0, -1, 0, 1, 0, -2, 0, 2, 1, -2, 0, 2, 0, -2, 0, 2, 0, -1, 0, 2, 0, -1, 0, 1, 0, -1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1]
  | 1 => [2, 0, -1, 0, 0, 0, 0, 1, 2, 1, -2, 0, 0, 0, 0, 2, 3, 0, -2, 0, 0, 0, 0, 3, 4, 0, -4, 1, 0, 0, 0, 4, 3, 0, -3, 0, 1, 0, 0, 3, 2, 0, -2, 0, 0, 1, 0, 2, 1, 0, -1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1]
  | 2 => [1, 0, 1, -1, 0, 1, -1, 0, 0, 1, 2, -2, 0, 2, -2, 0, 0, 0, 3, -2, 0, 2, -2, 0, 0, 0, 4, -3, 0, 4, -4, 0, 0, 0, 3, -3, 1, 3, -3, 0, 0, 0, 2, -2, 0, 3, -2, 0, 0, 0, 2, -2, 0, 2, -1, 0, 0, 0, 1, -1, 0, 1, -1, 1]
  | 3 => [1, 1, 0, -1, 1, -1, 1, -1, 0, 2, 0, -1, 1, -1, 1, -1, 0, 2, 1, -2, 2, -2, 2, -2, 0, 3, 0, -2, 3, -3, 3, -3, 0, 2, 0, -2, 3, -2, 2, -2, 0, 2, 0, -2, 2, -1, 2, -2, 0, 1, 0, -1, 1, -1, 2, -1, 0, 1, 0, -1, 1, -1, 1, 0]

def s01Flat : List ℤ := [1, 0, 0, 0, -1, 0, 1, 1, 1, 1, -1, 0, -1, 0, 1, 2, 2, 0, -1, 0, -1, 0, 1, 3, 2, 0, -2, 1, -2, 0, 2, 4, 1, 0, -1, 0, -1, 0, 2, 3, 1, 0, -1, 0, -1, 1, 1, 2, 1, 0, -1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1]
def s012Flat : List ℤ := [1, 0, 1, -1, -1, 1, 0, 1, 1, 1, 1, -2, -1, 2, -1, 2, 2, 0, 1, -2, -1, 2, -1, 3, 2, 0, 2, -3, -2, 4, -2, 4, 1, 0, 2, -3, -1, 3, -1, 3, 1, 0, 1, -2, -1, 3, -1, 2, 1, 0, 1, -2, 0, 2, -1, 1, 0, 0, 1, -1, 0, 1, -1, 1]
def sMatFlat : List ℤ := [1, 1, 1, -2, 0, 0, 1, 0, 1, 2, 1, -3, 0, 1, 0, 1, 2, 2, 1, -4, 1, 0, 1, 1, 2, 3, 2, -6, 1, 1, 1, 1, 1, 2, 2, -5, 1, 1, 1, 1, 1, 2, 1, -4, 1, 1, 1, 0, 1, 1, 1, -3, 1, 1, 0, 0, 0, 1, 1, -2, 1, 0, 0, 0]
def sWFlat : List ℤ := [1, 1, 0, -2, 1, 0, 0, 1, 1, 1, 1, -3, 1, 0, 1, 0, 1, 2, 1, -4, 1, 1, 0, 1, 2, 3, 2, -6, 1, 1, 1, 1, 2, 2, 1, -4, 0, 1, 1, 1, 1, 1, 1, -3, 0, 1, 1, 1, 1, 1, 0, -2, 0, 1, 1, 0, 1, 0, 0, -1, 0, 1, 0, 0]
def sWsFlat : List ℤ := [-1, 0, 1, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0, 0, -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0, 1, 0, 0, -1, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 1, -1]
def HFlat : List ℤ := [0, 0, -1, 1, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0, 0, 1, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, -1, 1, 0, 0, 0, 0, 0, 1, -1, 0, 1, 0, 0, 0, 0, 1, -1, 0, 0, 1, 0, 0, 0, 1, -1, 0, 0, 0]
def idFlat : List ℤ := [1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1]

def reflMat8 (r : Vec8) : Mat8 := Matrix.of fun i j =>
  (if i = j then (1 : ℤ) else 0) - r i *
    (E8 0 j * r 0 + E8 1 j * r 1 + E8 2 j * r 2 + E8 3 j * r 3 +
     E8 4 j * r 4 + E8 5 j * r 5 + E8 6 j * r 6 + E8 7 j * r 7)

private lemma reflVec_eq_reflMat8 (r : Vec8) : reflVec r = reflMat8 r := by
  ext i j; simp only [reflVec, reflMat8, Fin.sum_univ_eight]

def E8Flat : List ℤ := [2, 0, -1, 0, 0, 0, 0, 0, 0, 2, 0, -1, 0, 0, 0, 0, -1, 0, 2, -1, 0, 0, 0, 0, 0, -1, -1, 2, -1, 0, 0, 0, 0, 0, 0, -1, 2, -1, 0, 0, 0, 0, 0, 0, -1, 2, -1, 0, 0, 0, 0, 0, 0, -1, 2, -1, 0, 0, 0, 0, 0, 0, -1, 2]

def vecToList8 (v : Vec8) : List ℤ := (List.finRange 8).map v

private lemma vecToList8_inj (u v : Vec8) (h : vecToList8 u = vecToList8 v) : u = v := by
  ext i
  have hi : (vecToList8 u).getD i.1 0 = (vecToList8 v).getD i.1 0 := by rw [h]
  fin_cases i <;> exact hi

private lemma matToList8_inj (A B : Mat8) (h : matToList8 A = matToList8 B) : A = B := by
  ext r c
  have hc : (matToList8 A).getD (8 * r.1 + c.1) 0 = (matToList8 B).getD (8 * r.1 + c.1) 0 := by rw [h]
  fin_cases r <;> fin_cases c <;> exact hc

def reflEntry8 (rv : List ℤ) (i j : ℕ) : ℤ :=
  (if i == j then (1 : ℤ) else 0) - rv.getD i 0 *
    (E8Flat.getD j 0 * rv.getD 0 0 + E8Flat.getD (8 + j) 0 * rv.getD 1 0 +
     E8Flat.getD (16 + j) 0 * rv.getD 2 0 + E8Flat.getD (24 + j) 0 * rv.getD 3 0 +
     E8Flat.getD (32 + j) 0 * rv.getD 4 0 + E8Flat.getD (40 + j) 0 * rv.getD 5 0 +
     E8Flat.getD (48 + j) 0 * rv.getD 6 0 + E8Flat.getD (56 + j) 0 * rv.getD 7 0)

def reflList8 (rv : List ℤ) : List ℤ :=
  (List.finRange 8).flatMap fun i => (List.finRange 8).map fun j => reflEntry8 rv i.1 j.1

private lemma E8_eq_matOfFlat : E8 = matOfFlat E8Flat := by
  apply matToList8_inj; decide +kernel

private lemma reflVec_eq_matOfFlat (r : Vec8) :
    reflVec r = matOfFlat (reflList8 (vecToList8 r)) := by
  ext i j
  rw [reflVec_eq_reflMat8]
  have he8 : ∀ a b : Fin 8, E8 a b = E8Flat.getD (8 * a.1 + b.1) 0 := fun a b => by
    have h := congrFun (congrFun E8_eq_matOfFlat a) b
    exact h
  simp only [reflMat8, matOfFlat, reflList8, reflEntry8, vecToList8, he8]
  fin_cases i <;> fin_cases j <;> rfl

private lemma flatMul8_matOfFlat (a b c : List ℤ) (h : flatMul8 a b = c) :
    matOfFlat a * matOfFlat b = matOfFlat c := by
  rw [mul8_eq]; exact flatMul8_correct a b c h

def sMat : Mat8 := ((reflVec (sRoots 0) * reflVec (sRoots 1)) * reflVec (sRoots 2)) * reflVec (sRoots 3)

private lemma sMat_eq_lit : sMat = matOfFlat sMatFlat := by
  have hr0 : reflList8 (vecToList8 (sRoots 0)) = rfFlat 0 := by decide +kernel
  have hr1 : reflList8 (vecToList8 (sRoots 1)) = rfFlat 1 := by decide +kernel
  have hr2 : reflList8 (vecToList8 (sRoots 2)) = rfFlat 2 := by decide +kernel
  have hr3 : reflList8 (vecToList8 (sRoots 3)) = rfFlat 3 := by decide +kernel
  have hm01 : flatMul8 (rfFlat 0) (rfFlat 1) = s01Flat := by decide +kernel
  have hm012 : flatMul8 s01Flat (rfFlat 2) = s012Flat := by decide +kernel
  have hm0123 : flatMul8 s012Flat (rfFlat 3) = sMatFlat := by decide +kernel
  rw [sMat, reflVec_eq_matOfFlat (sRoots 0), reflVec_eq_matOfFlat (sRoots 1),
      reflVec_eq_matOfFlat (sRoots 2), reflVec_eq_matOfFlat (sRoots 3), hr0, hr1, hr2, hr3]
  rw [flatMul8_matOfFlat _ _ _ hm01, flatMul8_matOfFlat _ _ _ hm012, flatMul8_matOfFlat _ _ _ hm0123]

def pairList8 (u v : List ℤ) : ℤ :=
  u.getD 0 0 * (E8Flat.getD 0 0 * v.getD 0 0 + E8Flat.getD 1 0 * v.getD 1 0 + E8Flat.getD 2 0 * v.getD 2 0 + E8Flat.getD 3 0 * v.getD 3 0 +
                E8Flat.getD 4 0 * v.getD 4 0 + E8Flat.getD 5 0 * v.getD 5 0 + E8Flat.getD 6 0 * v.getD 6 0 + E8Flat.getD 7 0 * v.getD 7 0) +
  u.getD 1 0 * (E8Flat.getD 8 0 * v.getD 0 0 + E8Flat.getD 9 0 * v.getD 1 0 + E8Flat.getD 10 0 * v.getD 2 0 + E8Flat.getD 11 0 * v.getD 3 0 +
                E8Flat.getD 12 0 * v.getD 4 0 + E8Flat.getD 13 0 * v.getD 5 0 + E8Flat.getD 14 0 * v.getD 6 0 + E8Flat.getD 15 0 * v.getD 7 0) +
  u.getD 2 0 * (E8Flat.getD 16 0 * v.getD 0 0 + E8Flat.getD 17 0 * v.getD 1 0 + E8Flat.getD 18 0 * v.getD 2 0 + E8Flat.getD 19 0 * v.getD 3 0 +
                E8Flat.getD 20 0 * v.getD 4 0 + E8Flat.getD 21 0 * v.getD 5 0 + E8Flat.getD 22 0 * v.getD 6 0 + E8Flat.getD 23 0 * v.getD 7 0) +
  u.getD 3 0 * (E8Flat.getD 24 0 * v.getD 0 0 + E8Flat.getD 25 0 * v.getD 1 0 + E8Flat.getD 26 0 * v.getD 2 0 + E8Flat.getD 27 0 * v.getD 3 0 +
                E8Flat.getD 28 0 * v.getD 4 0 + E8Flat.getD 29 0 * v.getD 5 0 + E8Flat.getD 30 0 * v.getD 6 0 + E8Flat.getD 31 0 * v.getD 7 0) +
  u.getD 4 0 * (E8Flat.getD 32 0 * v.getD 0 0 + E8Flat.getD 33 0 * v.getD 1 0 + E8Flat.getD 34 0 * v.getD 2 0 + E8Flat.getD 35 0 * v.getD 3 0 +
                E8Flat.getD 36 0 * v.getD 4 0 + E8Flat.getD 37 0 * v.getD 5 0 + E8Flat.getD 38 0 * v.getD 6 0 + E8Flat.getD 39 0 * v.getD 7 0) +
  u.getD 5 0 * (E8Flat.getD 40 0 * v.getD 0 0 + E8Flat.getD 41 0 * v.getD 1 0 + E8Flat.getD 42 0 * v.getD 2 0 + E8Flat.getD 43 0 * v.getD 3 0 +
                E8Flat.getD 44 0 * v.getD 4 0 + E8Flat.getD 45 0 * v.getD 5 0 + E8Flat.getD 46 0 * v.getD 6 0 + E8Flat.getD 47 0 * v.getD 7 0) +
  u.getD 6 0 * (E8Flat.getD 48 0 * v.getD 0 0 + E8Flat.getD 49 0 * v.getD 1 0 + E8Flat.getD 50 0 * v.getD 2 0 + E8Flat.getD 51 0 * v.getD 3 0 +
                E8Flat.getD 52 0 * v.getD 4 0 + E8Flat.getD 53 0 * v.getD 5 0 + E8Flat.getD 54 0 * v.getD 6 0 + E8Flat.getD 55 0 * v.getD 7 0) +
  u.getD 7 0 * (E8Flat.getD 56 0 * v.getD 0 0 + E8Flat.getD 57 0 * v.getD 1 0 + E8Flat.getD 58 0 * v.getD 2 0 + E8Flat.getD 59 0 * v.getD 3 0 +
                E8Flat.getD 60 0 * v.getD 4 0 + E8Flat.getD 61 0 * v.getD 5 0 + E8Flat.getD 62 0 * v.getD 6 0 + E8Flat.getD 63 0 * v.getD 7 0)

private lemma vecToList8_getD (v : Vec8) :
    (vecToList8 v).getD 0 0 = v 0 ∧ (vecToList8 v).getD 1 0 = v 1 ∧
    (vecToList8 v).getD 2 0 = v 2 ∧ (vecToList8 v).getD 3 0 = v 3 ∧
    (vecToList8 v).getD 4 0 = v 4 ∧ (vecToList8 v).getD 5 0 = v 5 ∧
    (vecToList8 v).getD 6 0 = v 6 ∧ (vecToList8 v).getD 7 0 = v 7 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma pair_eq_pairList8 (u v : Vec8) : pair u v = pairList8 (vecToList8 u) (vecToList8 v) := by
  rw [pair_eq_pair8]
  have he8 : ∀ a b : Fin 8, E8 a b = E8Flat.getD (8 * a.1 + b.1) 0 := fun a b =>
    congrFun (congrFun E8_eq_matOfFlat a) b
  have hu := vecToList8_getD u
  have hv := vecToList8_getD v
  simp only [pair8, Fin.sum_univ_eight, pairList8, he8,
             Fin.val_zero, Fin.val_one, Fin.val_two,
             show (3 : Fin 8).1 = 3 from rfl, show (4 : Fin 8).1 = 4 from rfl,
             show (5 : Fin 8).1 = 5 from rfl, show (6 : Fin 8).1 = 6 from rfl,
             show (7 : Fin 8).1 = 7 from rfl,
             Nat.reduceMul, Nat.reduceAdd,
             hu.1, hu.2.1, hu.2.2.1, hu.2.2.2.1, hu.2.2.2.2.1, hu.2.2.2.2.2.1, hu.2.2.2.2.2.2.1, hu.2.2.2.2.2.2.2,
             hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.1, hv.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2]

theorem s_four_orth_reflections_W_to_Hinv :
    (∀ i : Fin 4, rl.contains (sRoots i) = true) ∧
    (∀ i j : Fin 4, i ≠ j → pair (sRoots i) (sRoots j) = 0) ∧
    sMat * sMat = 1 ∧
    sMat * W * sMat * H = 1 := by
  have hmemAll : ((List.finRange 4).all fun i => (rl.map vecToList8).contains (vecToList8 (sRoots i))) = true := by
    decide +kernel
  have horthAll : ((List.finRange 4).all fun i => (List.finRange 4).all fun j =>
      if i == j then true else pairList8 (vecToList8 (sRoots i)) (vecToList8 (sRoots j)) == 0) = true := by
    decide +kernel
  have hW : W = matOfFlat (WFlat 1) := by apply matToList8_inj; decide +kernel
  have hH : H = matOfFlat HFlat := by apply matToList8_inj; decide +kernel
  have hid : (1 : Mat8) = matOfFlat idFlat := by apply matToList8_inj; decide +kernel
  have hsq : flatMul8 sMatFlat sMatFlat = idFlat := by decide +kernel
  have hsw : flatMul8 sMatFlat (WFlat 1) = sWFlat := by decide +kernel
  have hsws : flatMul8 sWFlat sMatFlat = sWsFlat := by decide +kernel
  have hswh : flatMul8 sWsFlat HFlat = idFlat := by decide +kernel
  refine ⟨fun i => by
            have h1 := List.all_eq_true.mp hmemAll i (List.mem_finRange i)
            rw [List.contains_iff_mem, List.mem_map] at h1
            rcases h1 with ⟨r, hr, heq⟩
            exact List.contains_iff_mem.mpr (vecToList8_inj r (sRoots i) heq ▸ hr),
          fun i j hij => by
            rw [pair_eq_pairList8]
            have h1 := List.all_eq_true.mp (List.all_eq_true.mp horthAll i (List.mem_finRange i)) j (List.mem_finRange j)
            have hne : (i == j) = false := beq_false_of_ne hij
            rw [hne] at h1
            exact beq_iff_eq.mp h1,
          ?_, ?_⟩
  · rw [sMat_eq_lit, flatMul8_matOfFlat _ _ _ hsq, ← hid]
  · rw [sMat_eq_lit, hW, hH, flatMul8_matOfFlat _ _ _ hsw, flatMul8_matOfFlat _ _ _ hsws,
        flatMul8_matOfFlat _ _ _ hswh, ← hid]

#print axioms u0_inverts_W
#print axioms sixty_inverters_are_involutions
#print axioms inverters_on_readingA_labels
#print axioms s_four_orth_reflections_W_to_Hinv

end Physics.Tick.TheInvertersOfTheTurn
