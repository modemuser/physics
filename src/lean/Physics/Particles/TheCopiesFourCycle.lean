import Mathlib
import Physics.Particles.ThreeAndFamilies
import Physics.Tick.TickIsThreeClocks
import Physics.Tick.HubLessTurn

/-!
# The copies four-cycle

**Records:** CRY-1153
**Shows:**
- `C4_order_four`: `C4 ^ 4 = 1`, `C4 ^ 2 ≠ 1`, and `C4ᵀ * E8 * C4 = E8`.
- `C4_preserves_readingB_labels`: on every root `r ∈ rl`, `C4 *ᵥ r ∈ rl` and `C4 *ᵥ r` has the exact same colour weights `(pair r colB1, pair r colB2)`, `twoT3B`, and `sixYB` as `r`.
- `matter_32_rings_of_four`: Reading B matter (`128` roots of `rl` with `copyNum r ≠ 0`) is partitioned into `32` disjoint `C4`-rings `[s, C4 *ᵥ s, C4^2 *ᵥ s, C4^3 *ᵥ s]` (`s ∈ seedRoots`), each passing through all `4` distinct copies `1, 2, 3, 4`, and along `tau1_minus_tau3` every matter ring reads `[x, 0, -x, 0]` with.
- `C4_commutation`: `C4 * H ^ 15 = H ^ 15 * C4`, `C4 * H ^ 10 = H ^ 10 * C4`, and `C4 * W ≠ W * C4`.
**Does not show:**
- `E8Storeys.E8`, `ThreeAndFamilies.rl` (`240` certified roots).
- `TickIsThreeClocks.W`, `HubLessTurn.H`.
- Transcribed `8 × 8` integer matrix `C4` and `tau1_minus_tau3` (`[0, 0, 0, 0, 0, 0, -1, -1]`) from `sims/earlier stage/DataDump/dump_g7_C4.json` (`run 1867`), Reading B dual vectors (`colB1`, `colB2`, `gammaB` = `2 * T3v`, `bB` = `6 * Yv`), and the four copy axes `twoTau 0..3` from `sims/run1804/run.py` /.
- Anything about `E12` (links `n_1..n_4` and `K = s_10 s_11 s_12` from `run 1843`).
**Rests on:** none (mathematics only)
-/

namespace Physics.Particles.TheCopiesFourCycle

open Matrix Physics.E8.Storeys
open Physics.E8.Roof (pair)
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Tick.TickIsThreeClocks (W)
open Physics.Tick.HubLessTurn (H)

set_option maxHeartbeats 8000000

abbrev Mat8 := Matrix (Fin 8) (Fin 8) ℤ
abbrev Vec8 := Fin 8 → ℤ

def E8Flat : List ℤ := [2, 0, -1, 0, 0, 0, 0, 0, 0, 2, 0, -1, 0, 0, 0, 0, -1, 0, 2, -1, 0, 0, 0, 0, 0, -1, -1, 2, -1, 0, 0, 0, 0, 0, 0, -1, 2, -1, 0, 0, 0, 0, 0, 0, -1, 2, -1, 0, 0, 0, 0, 0, 0, -1, 2, -1, 0, 0, 0, 0, 0, 0, -1, 2]
def idFlat : List ℤ := [1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1]
def C4Flat : List ℤ := [1, 0, 0, 0, 0, 0, 0, -2, 0, 1, 0, 0, 0, 0, 0, -3, 0, 0, 1, 0, 0, 0, 0, -4, 0, 0, 0, 1, 0, 0, 0, -6, 0, 0, 0, 0, 1, 0, 0, -5, 0, 0, 0, 0, 0, 1, 0, -4, 0, 0, 0, 0, 0, 1, 0, -3, 0, 0, 0, 0, 0, 0, 1, -2]
def C4_2Flat : List ℤ := [1, 0, 0, 0, 0, 0, -2, 2, 0, 1, 0, 0, 0, 0, -3, 3, 0, 0, 1, 0, 0, 0, -4, 4, 0, 0, 0, 1, 0, 0, -6, 6, 0, 0, 0, 0, 1, 0, -5, 5, 0, 0, 0, 0, 0, 1, -4, 4, 0, 0, 0, 0, 0, 1, -3, 2, 0, 0, 0, 0, 0, 1, -2, 1]
def C4_3Flat : List ℤ := [1, 0, 0, 0, 0, -2, 2, 0, 0, 1, 0, 0, 0, -3, 3, 0, 0, 0, 1, 0, 0, -4, 4, 0, 0, 0, 0, 1, 0, -6, 6, 0, 0, 0, 0, 0, 1, -5, 5, 0, 0, 0, 0, 0, 0, -3, 4, 0, 0, 0, 0, 0, 0, -2, 2, 1, 0, 0, 0, 0, 0, -1, 1, 0]
def C4TFlat : List ℤ := [1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, -2, -3, -4, -6, -5, -4, -3, -2]
def C4TE8Flat : List ℤ := [2, 0, -1, 0, 0, 0, 0, 0, 0, 2, 0, -1, 0, 0, 0, 0, -1, 0, 2, -1, 0, 0, 0, 0, 0, -1, -1, 2, -1, 0, 0, 0, 0, 0, 0, -1, 2, -1, 0, 0, 0, 0, 0, 0, -1, 1, 1, -1, 0, 0, 0, 0, 0, 0, -1, 2, 0, 0, 0, 0, 0, 0, 0, -1]
def HFlat : List ℤ := [0, 0, -1, 1, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0, 0, 1, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, -1, 1, 0, 0, 0, 0, 0, 1, -1, 0, 1, 0, 0, 0, 0, 1, -1, 0, 0, 1, 0, 0, 0, 1, -1, 0, 0, 0]
def H2Flat : List ℤ := [-1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 1, 0, 0, 0, 0, 1, 0, -1, 0, 1, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0]
def H4Flat : List ℤ := [0, 0, -1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0, 1, 0, 0, -1, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 1, -1]
def H5Flat : List ℤ := [-1, 0, 1, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0, 0, -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1]
def H10Flat : List ℤ := [0, 0, -1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1]
def H15Flat : List ℤ := [1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1]
def WFlat : List ℤ := [0, -1, -2, 1, 1, 0, 0, 0, 0, -3, -2, 2, 1, 0, 0, 0, 1, -3, -4, 3, 1, 0, 0, 0, 0, -5, -5, 5, 1, 0, 0, 0, 0, -4, -4, 4, 0, 1, 0, 0, 0, -3, -3, 3, 0, 0, 1, 0, 0, -2, -2, 2, 0, 0, 0, 1, 0, -1, -1, 1, 0, 0, 0, 0]
def C4WFlat : List ℤ := [0, 1, 0, -1, 1, 0, 0, 0, 0, 0, 1, -1, 1, 0, 0, 0, 1, 1, 0, -1, 1, 0, 0, 0, 0, 1, 1, -1, 1, 0, 0, 0, 0, 1, 1, -1, 0, 1, 0, 0, 0, 1, 1, -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1]
def WC4Flat : List ℤ := [0, -1, -2, 1, 1, 0, 0, 0, 0, -3, -2, 2, 1, 0, 0, 0, 1, -3, -4, 3, 1, 0, 0, 0, 0, -5, -5, 5, 1, 0, 0, 0, 0, -4, -4, 4, 0, 1, 0, 0, 0, -3, -3, 3, 0, 1, 0, 0, 0, -2, -2, 2, 0, 0, 1, 0, 0, -1, -1, 1, 0, 0, 0, 1]
def C4H10Flat : List ℤ := [0, 0, -1, 1, 0, 0, 0, -2, 0, 1, 0, 0, 0, 0, 0, -3, 1, 0, -1, 1, 0, 0, 0, -4, 0, 0, 0, 1, 0, 0, 0, -6, 0, 0, 0, 0, 1, 0, 0, -5, 0, 0, 0, 0, 0, 1, 0, -4, 0, 0, 0, 0, 0, 1, 0, -3, 0, 0, 0, 0, 0, 0, 1, -2]
def C4H15Flat : List ℤ := [1, 0, 0, 0, 0, 0, 0, -2, 0, -1, 0, 1, 0, 0, 0, -3, 0, 0, 1, 0, 0, 0, 0, -4, 0, 0, 0, 1, 0, 0, 0, -6, 0, 0, 0, 0, 1, 0, 0, -5, 0, 0, 0, 0, 0, 1, 0, -4, 0, 0, 0, 0, 0, 1, 0, -3, 0, 0, 0, 0, 0, 0, 1, -2]

def matOfFlat (v : List ℤ) : Mat8 :=
  Matrix.of fun r c => v.getD (8 * r.1 + c.1) 0

def matToList8 (M : Mat8) : List ℤ :=
  (List.finRange 8).flatMap fun r => (List.finRange 8).map fun c => M r c

def vecToList8 (v : Vec8) : List ℤ := (List.finRange 8).map v

private lemma vecToList8_getD (v : Vec8) :
    (vecToList8 v).getD 0 0 = v 0 ∧ (vecToList8 v).getD 1 0 = v 1 ∧
    (vecToList8 v).getD 2 0 = v 2 ∧ (vecToList8 v).getD 3 0 = v 3 ∧
    (vecToList8 v).getD 4 0 = v 4 ∧ (vecToList8 v).getD 5 0 = v 5 ∧
    (vecToList8 v).getD 6 0 = v 6 ∧ (vecToList8 v).getD 7 0 = v 7 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma vecToList8_inj (u v : Vec8) (h : vecToList8 u = vecToList8 v) : u = v := by
  ext i
  have hi : (vecToList8 u).getD i.1 0 = (vecToList8 v).getD i.1 0 := by rw [h]
  fin_cases i <;> exact hi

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

def mulVecList8 (m v : List ℤ) : List ℤ :=
  (List.finRange 8).map fun r =>
    m.getD (8 * r.1) 0 * v.getD 0 0 +
    m.getD (8 * r.1 + 1) 0 * v.getD 1 0 +
    m.getD (8 * r.1 + 2) 0 * v.getD 2 0 +
    m.getD (8 * r.1 + 3) 0 * v.getD 3 0 +
    m.getD (8 * r.1 + 4) 0 * v.getD 4 0 +
    m.getD (8 * r.1 + 5) 0 * v.getD 5 0 +
    m.getD (8 * r.1 + 6) 0 * v.getD 6 0 +
    m.getD (8 * r.1 + 7) 0 * v.getD 7 0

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

private lemma E8_eq_flat (a b : Fin 8) : E8 a b = E8Flat.getD (8 * a.1 + b.1) 0 := by
  fin_cases a <;> fin_cases b <;> decide

private lemma pair_eq_pairList8 (u v : Vec8) : pair u v = pairList8 (vecToList8 u) (vecToList8 v) := by
  have hu := vecToList8_getD u
  have hv := vecToList8_getD v
  simp only [pair, Matrix.mulVec, dotProduct, Fin.sum_univ_eight, pairList8, E8_eq_flat,
             Fin.val_zero, Fin.val_one, Fin.val_two,
             show (3 : Fin 8).1 = 3 from rfl, show (4 : Fin 8).1 = 4 from rfl,
             show (5 : Fin 8).1 = 5 from rfl, show (6 : Fin 8).1 = 6 from rfl,
             show (7 : Fin 8).1 = 7 from rfl,
             Nat.reduceMul, Nat.reduceAdd,
             hu.1, hu.2.1, hu.2.2.1, hu.2.2.2.1, hu.2.2.2.2.1, hu.2.2.2.2.2.1, hu.2.2.2.2.2.2.1, hu.2.2.2.2.2.2.2,
             hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.1, hv.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2]

private lemma flatMul8_matOfFlat (a b : List ℤ) :
    matOfFlat a * matOfFlat b = matOfFlat (flatMul8 a b) := by
  ext r col
  fin_cases r <;> fin_cases col <;>
    simp [Matrix.mul_apply, matOfFlat, flatMul8, dot8List, Fin.sum_univ_eight]

private lemma mulVec_matOfFlat (m : List ℤ) (v : Vec8) :
    vecToList8 (matOfFlat m *ᵥ v) = mulVecList8 m (vecToList8 v) := by
  have hv := vecToList8_getD v
  apply List.ext_getElem (by simp [vecToList8, mulVecList8])
  intro n h1 h2
  have hn : n < 8 := by simpa [vecToList8] using h1
  rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 by omega)
    with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [vecToList8, mulVecList8, Matrix.mulVec, dotProduct, Fin.sum_univ_eight, matOfFlat,
          hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.1, hv.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2]

def C4 : Mat8 := matOfFlat C4Flat

def colB1 : Vec8 := ![1, 0, 0, 0, 0, 0, 0, 0]
def colB2 : Vec8 := ![0, 0, 1, 0, 0, 0, 0, 0]
def gammaB : Vec8 := ![0, 1, 0, 0, 0, 0, 0, 0]
def bB : Vec8 := ![-2, -3, -4, -6, 0, 0, 0, 0]
def tau1MinusTau3 : Vec8 := ![0, 0, 0, 0, 0, 0, -1, -1]
def t13L : List ℤ := [0, 0, 0, 0, 0, 0, -1, -1]

def twoTauList : Fin 4 → List ℤ
  | 0 => [1, 2, 2, 3, 2, 2, 0, 0]
  | 1 => [1, 2, 2, 3, 2, 2, 2, 0]
  | 2 => [1, 2, 2, 3, 2, 2, 2, 2]
  | 3 => [-3, -4, -6, -9, -8, -6, -4, -2]

def twoTau (j : Fin 4) : Vec8 := fun i => (twoTauList j).getD i.1 0

def isCopyJL (v : List ℤ) (j : Fin 4) : Bool :=
  let d := pairList8 v (twoTauList j)
  ((d == 2 || d == -2) &&
   ((List.finRange 4).all fun k => if k == j then true else pairList8 v (twoTauList k) == 0)) ||
  ((d == 1 || d == -1) &&
   ((List.finRange 4).all fun k => if k == j then true else pairList8 v (twoTauList k) == -d))

def copyNumL (v : List ℤ) : ℕ :=
  if isCopyJL v 0 then 1
  else if isCopyJL v 1 then 2
  else if isCopyJL v 2 then 3
  else if isCopyJL v 3 then 4
  else 0

def copyNum (r : Vec8) : ℕ := copyNumL (vecToList8 r)

private lemma twoTau_vecToList (j : Fin 4) : vecToList8 (twoTau j) = twoTauList j := by
  fin_cases j <;> rfl

private lemma copyNum_eq (r : Vec8) : copyNum r = copyNumL (vecToList8 r) := rfl

private lemma W_eq_flat : W = matOfFlat WFlat := by apply matToList8_inj; decide +kernel
private lemma H_eq_flat : H = matOfFlat HFlat := by apply matToList8_inj; decide +kernel
private lemma E8_eq_matOfFlat : E8 = matOfFlat E8Flat := by apply matToList8_inj; decide +kernel
private lemma one_eq_flat : (1 : Mat8) = matOfFlat idFlat := by apply matToList8_inj; decide +kernel

theorem C4_order_four :
    C4 ^ 4 = 1 ∧ C4 ^ 2 ≠ 1 ∧ C4ᵀ * E8 * C4 = E8 := by
  have hsq : flatMul8 C4Flat C4Flat = C4_2Flat := by decide +kernel
  have h4 : flatMul8 C4_2Flat C4_2Flat = idFlat := by decide +kernel
  have hne : matToList8 (matOfFlat C4_2Flat) ≠ matToList8 (matOfFlat idFlat) := by decide +kernel
  have hC4T : C4ᵀ = matOfFlat C4TFlat := by apply matToList8_inj; decide +kernel
  have hiso1 : flatMul8 C4TFlat E8Flat = C4TE8Flat := by decide +kernel
  have hiso2 : flatMul8 C4TE8Flat C4Flat = E8Flat := by decide +kernel
  have hp2 : C4 * C4 = matOfFlat C4_2Flat := by
    dsimp only [C4]; rw [flatMul8_matOfFlat, hsq]
  refine ⟨?_, ?_, ?_⟩
  · rw [pow_succ, pow_succ, pow_succ, pow_one]
    calc C4 * C4 * C4 * C4 = (C4 * C4) * (C4 * C4) := by simp only [Matrix.mul_assoc]
      _ = matOfFlat idFlat := by rw [hp2, flatMul8_matOfFlat, h4]
      _ = 1 := one_eq_flat.symm
  · intro heq
    rw [pow_two, hp2, one_eq_flat] at heq
    exact hne (congrArg matToList8 heq)
  · rw [hC4T, E8_eq_matOfFlat]
    dsimp only [C4]
    rw [flatMul8_matOfFlat, hiso1, flatMul8_matOfFlat, hiso2]

private lemma pair_isometry (M : Mat8) (hiso : Mᵀ * E8 * M = E8) (x y : Vec8) :
    pair (M *ᵥ x) (M *ᵥ y) = pair x y := by
  change (M *ᵥ x) ⬝ᵥ (E8 *ᵥ (M *ᵥ y)) = x ⬝ᵥ (E8 *ᵥ y)
  rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, hiso]

theorem C4_preserves_readingB_labels :
    ∀ r ∈ rl,
      C4 *ᵥ r ∈ rl ∧
      pair (C4 *ᵥ r) colB1 = pair r colB1 ∧
      pair (C4 *ᵥ r) colB2 = pair r colB2 ∧
      pair (C4 *ᵥ r) gammaB = pair r gammaB ∧
      pair (C4 *ᵥ r) bB = pair r bB := by
  have hmem :
      (let rlL := rl.map vecToList8
       rlL.all fun rL => rlL.contains (mulVecList8 C4Flat rL)) = true := by
    decide +kernel
  have hf1 : C4 *ᵥ colB1 = colB1 := by
    apply vecToList8_inj; dsimp only [C4]; rw [mulVec_matOfFlat]; decide +kernel
  have hf2 : C4 *ᵥ colB2 = colB2 := by
    apply vecToList8_inj; dsimp only [C4]; rw [mulVec_matOfFlat]; decide +kernel
  have hfg : C4 *ᵥ gammaB = gammaB := by
    apply vecToList8_inj; dsimp only [C4]; rw [mulVec_matOfFlat]; decide +kernel
  have hfb : C4 *ᵥ bB = bB := by
    apply vecToList8_inj; dsimp only [C4]; rw [mulVec_matOfFlat]; decide +kernel
  have hiso := C4_order_four.2.2
  intro r hr
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h1 := List.all_eq_true.mp hmem (vecToList8 r) (List.mem_map.mpr ⟨r, hr, rfl⟩)
    rw [List.contains_iff_mem, List.mem_map] at h1
    rcases h1 with ⟨r', hr', heq⟩
    dsimp only [C4]; rw [← vecToList8_inj r' (matOfFlat C4Flat *ᵥ r) (heq.trans (mulVec_matOfFlat C4Flat r).symm)]
    exact hr'
  · calc pair (C4 *ᵥ r) colB1 = pair (C4 *ᵥ r) (C4 *ᵥ colB1) := by rw [hf1]
      _ = pair r colB1 := pair_isometry C4 hiso r colB1
  · calc pair (C4 *ᵥ r) colB2 = pair (C4 *ᵥ r) (C4 *ᵥ colB2) := by rw [hf2]
      _ = pair r colB2 := pair_isometry C4 hiso r colB2
  · calc pair (C4 *ᵥ r) gammaB = pair (C4 *ᵥ r) (C4 *ᵥ gammaB) := by rw [hfg]
      _ = pair r gammaB := pair_isometry C4 hiso r gammaB
  · calc pair (C4 *ᵥ r) bB = pair (C4 *ᵥ r) (C4 *ᵥ bB) := by rw [hfb]
      _ = pair r bB := pair_isometry C4 hiso r bB

def seedRoots : List (List ℤ) := [[-1, -2, -2, -3, -2, -1, 0, 0], [-1, -1, -2, -3, -2, -1, 0, 0], [-1, -1, -2, -2, -2, -1, 0, 0], [-1, -1, -2, -2, -1, -1, 0, 0], [-1, -1, -1, -2, -2, -1, 0, 0], [-1, -1, -1, -2, -1, -1, 0, 0], [-1, -1, -1, -1, -1, -1, 0, 0], [-1, 0, -1, -1, -1, -1, 0, 0], [0, -1, -1, -2, -2, -1, 0, 0], [0, -1, -1, -2, -1, -1, 0, 0], [0, -1, -1, -1, -1, -1, 0, 0], [0, -1, 0, -1, -1, -1, 0, 0], [0, 0, -1, -1, -1, -1, 0, 0], [0, 0, 0, -1, -1, -1, 0, 0], [0, 0, 0, 0, -1, -1, 0, 0], [0, 0, 0, 0, 0, -1, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 1, 0, 0], [0, 0, 0, 1, 1, 1, 0, 0], [0, 0, 1, 1, 1, 1, 0, 0], [0, 1, 0, 1, 1, 1, 0, 0], [0, 1, 1, 1, 1, 1, 0, 0], [0, 1, 1, 2, 1, 1, 0, 0], [0, 1, 1, 2, 2, 1, 0, 0], [1, 0, 1, 1, 1, 1, 0, 0], [1, 1, 1, 1, 1, 1, 0, 0], [1, 1, 1, 2, 1, 1, 0, 0], [1, 1, 1, 2, 2, 1, 0, 0], [1, 1, 2, 2, 1, 1, 0, 0], [1, 1, 2, 2, 2, 1, 0, 0], [1, 1, 2, 3, 2, 1, 0, 0], [1, 2, 2, 3, 2, 1, 0, 0]]

def ringOfL (s : List ℤ) : List (List ℤ) :=
  [s, mulVecList8 C4Flat s, mulVecList8 C4_2Flat s, mulVecList8 C4_3Flat s]

def ringOfVec (s : Vec8) : List Vec8 :=
  [s, C4 *ᵥ s, (C4 ^ 2) *ᵥ s, (C4 ^ 3) *ᵥ s]

theorem matter_32_rings_of_four :
    seedRoots.length = 32 ∧
    let matterRL := (rl.map vecToList8).filter fun v => copyNumL v != 0
    let orbAll := seedRoots.flatMap ringOfL
    matterRL.length = 128 ∧
    orbAll.length = 128 ∧
    orbAll.Nodup ∧
    (orbAll.all fun v => matterRL.contains v) = true ∧
    (matterRL.all fun v => orbAll.contains v) = true ∧
    (seedRoots.all fun s =>
      let rng := ringOfL s
      let cs := rng.map copyNumL
      let xs := rng.map fun v => pairList8 v t13L
      [1, 2, 3, 4].all (fun c => cs.contains c) &&
      (xs == [1, 0, -1, 0] || xs == [-1, 0, 1, 0])) = true := by
  refine ⟨by decide, by decide +kernel, by decide +kernel, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem C4_commutation :
    C4 * H ^ 15 = H ^ 15 * C4 ∧
    C4 * H ^ 10 = H ^ 10 * C4 ∧
    C4 * W ≠ W * C4 := by
  have hh2 : flatMul8 HFlat HFlat = H2Flat := by decide +kernel
  have hh4 : flatMul8 H2Flat H2Flat = H4Flat := by decide +kernel
  have hh5 : flatMul8 H4Flat HFlat = H5Flat := by decide +kernel
  have hh10 : flatMul8 H5Flat H5Flat = H10Flat := by decide +kernel
  have hh15 : flatMul8 H10Flat H5Flat = H15Flat := by decide +kernel
  have hch10L : flatMul8 C4Flat H10Flat = C4H10Flat := by decide +kernel
  have hch10R : flatMul8 H10Flat C4Flat = C4H10Flat := by decide +kernel
  have hch15L : flatMul8 C4Flat H15Flat = C4H15Flat := by decide +kernel
  have hch15R : flatMul8 H15Flat C4Flat = C4H15Flat := by decide +kernel
  have hcwL : flatMul8 C4Flat WFlat = C4WFlat := by decide +kernel
  have hwcL : flatMul8 WFlat C4Flat = WC4Flat := by decide +kernel
  have hneq : matToList8 (matOfFlat C4WFlat) ≠ matToList8 (matOfFlat WC4Flat) := by decide +kernel
  have hH2 : H ^ 2 = matOfFlat H2Flat := by
    rw [pow_two, H_eq_flat, flatMul8_matOfFlat, hh2]
  have hH4 : H ^ 4 = matOfFlat H4Flat := by
    rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, hH2, flatMul8_matOfFlat, hh4]
  have hH5 : H ^ 5 = matOfFlat H5Flat := by
    rw [pow_succ, hH4, H_eq_flat, flatMul8_matOfFlat, hh5]
  have hH10 : H ^ 10 = matOfFlat H10Flat := by
    rw [show (10 : ℕ) = 5 + 5 by rfl, pow_add, hH5, flatMul8_matOfFlat, hh10]
  have hH15 : H ^ 15 = matOfFlat H15Flat := by
    rw [show (15 : ℕ) = 10 + 5 by rfl, pow_add, hH10, hH5, flatMul8_matOfFlat, hh15]
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [C4]; rw [hH15, flatMul8_matOfFlat, flatMul8_matOfFlat, hch15L, hch15R]
  · dsimp only [C4]; rw [hH10, flatMul8_matOfFlat, flatMul8_matOfFlat, hch10L, hch10R]
  · intro heq
    dsimp only [C4] at heq
    rw [W_eq_flat, flatMul8_matOfFlat, flatMul8_matOfFlat, hcwL, hwcL] at heq
    exact hneq (congrArg matToList8 heq)

#print axioms C4_order_four
#print axioms C4_preserves_readingB_labels
#print axioms matter_32_rings_of_four
#print axioms C4_commutation

end Physics.Particles.TheCopiesFourCycle
