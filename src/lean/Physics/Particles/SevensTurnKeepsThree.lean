import Mathlib
import Physics.Particles.ThreeAndFamilies

/-!
# Seven's turn keeps three generations

**Records:** CRY-1181, CRY-1219
**Shows:**
- `set81_in_rl_and_W7_invariant`: `set81.length = 81`, `set81.Nodup`, `∀ r ∈ set81, r ∈ rl`, and `∀ r ∈ set81, W7 *ᵥ r ∈ set81` (`W7 ^ 12 = 1`).
- `set81_net_three_generations`: exact counts in `set81` (`Q = 18`, `Qbar = 0`, `u^c = 9`, `ubar = 0`, `d^c = 18`, `dbar = 9`, `L = 12`, `Lbar = 6`, `e^c = 3`, `ebar = 0`, `nu = 6`, total `81 = 45 + 36`), giving net `(Q: 18, u^c: 9, d^c: 9, L: 6, e^c: 3)`.
- `set81_six_anomalies_vanish`: all `6` anomaly sums vanish on `set81`.
- `W7_breaks_ten_objects`: `∃ r ∈ rl, isTenKind r = true ∧ isTenKind (W7 *ᵥ r) = false`.
**Does not show:**
- `E8Storeys.E8`, `ThreeAndFamilies.rl`.
- Explicit outward `E_7` turn `W7` (`W_7` in `[4,2,3,5,1,6,7,0]` outward order), the `81`-root list `set81` (verified `W_7`-invariant; not `<W_7, W^5>`-invariant, as `W` moves `set81`), and Reading A label vectors `cA1, cA2, gamma, bA`.
- Uniqueness of `set81` among `⟨W_7, s_{cA1}, s_{cA2}, s_γ⟩`-closed chiral assignments is now proved in `earlier stage/SevensTurnUniqueness.lean` (`A9`); frame-specificity (`2/128` orientations) noted in earlier stage C2.
- Outward `W_7` reflection order only; `H_7` and Reading B are checked in Python `B4`.
**Rests on:** none (mathematics only)
-/

namespace Physics.Particles.SevensTurnKeepsThree

open Matrix Physics.E8.Storeys
open Physics.Particles.ThreeAndFamilies (rl)

set_option maxHeartbeats 8000000

abbrev Vec8 := Fin 8 → ℤ
abbrev Mat8 := Matrix (Fin 8) (Fin 8) ℤ

def W7 : Mat8 := ![
  ![0, -1, 0, 1, -1, 0, 0, 2],
  ![0, -2, 1, 1, -1, 0, 0, 2],
  ![1, -2, 0, 2, -2, 0, 0, 3],
  ![0, -3, 1, 3, -3, 0, 0, 4],
  ![0, -2, 1, 2, -3, 1, 0, 3],
  ![0, -1, 1, 1, -2, 0, 1, 2],
  ![0, 0, 1, 0, -1, 0, 0, 2],
  ![0, 0, 0, 0, 0, 0, 0, 1]
]

def cA1 : Vec8 := ![-1, -1, -2, -2, -1, -1, -1, 0]
def cA2 : Vec8 := ![-1, -1, -1, -2, -2, -1, -1, -1]
def gamma : Vec8 := ![-1, -2, -2, -3, -2, -2, -1, -1]
def bA : Vec8 := ![-3, -6, -8, -15, -10, -6, -3, -1]

def mulVec8 (M : Mat8) (v : Vec8) : Vec8
  | r => M r 0 * v 0 + M r 1 * v 1 + M r 2 * v 2 + M r 3 * v 3 +
         M r 4 * v 4 + M r 5 * v 5 + M r 6 * v 6 + M r 7 * v 7

def pair8 (u v : Vec8) : ℤ :=
  let mv := mulVec8 E8 v
  u 0 * mv 0 + u 1 * mv 1 + u 2 * mv 2 + u 3 * mv 3 +
  u 4 * mv 4 + u 5 * mv 5 + u 6 * mv 6 + u 7 * mv 7

private lemma mulVec8_eq (M : Mat8) (v : Vec8) : M *ᵥ v = mulVec8 M v := by
  ext r; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, mulVec8]; ring

def xCol (r : Vec8) : ℤ := pair8 r cA1 + 2 * pair8 r cA2
def tWeak (r : Vec8) : ℤ := pair8 r gamma
def sixY (r : Vec8) : ℤ := pair8 r bA

-- Colour class: 1 for 3 (xCol in {1, -2}... wait check exact: p = pair r cA1, q = pair r cA2)
-- In Reading A (Batch 14 B1): col = (-p, -q):
--   3  : (-p,-q) in {(1,0), (-1,1), (0,-1)} => (p,q) in {(-1,0), (1,-1), (0,1)}
--   3b : (-p,-q) in {(0,1), (1,-1), (-1,0)} => (p,q) in {(0,-1), (-1,1), (1,0)}
def isCol3 (r : Vec8) : Bool :=
  let p := pair8 r cA1; let q := pair8 r cA2
  (p == -1 && q == 0) || (p == 1 && q == -1) || (p == 0 && q == 1)

def isCol3b (r : Vec8) : Bool :=
  let p := pair8 r cA1; let q := pair8 r cA2
  (p == 0 && q == -1) || (p == -1 && q == 1) || (p == 1 && q == 0)

def isCol1 (r : Vec8) : Bool := pair8 r cA1 == 0 && pair8 r cA2 == 0
def isWk2 (r : Vec8) : Bool := tWeak r == 1 || tWeak r == -1
def isWk1 (r : Vec8) : Bool := tWeak r == 0

def isQ    (r : Vec8) : Bool := isCol3 r  && isWk2 r && sixY r == 1
def isQbar (r : Vec8) : Bool := isCol3b r && isWk2 r && sixY r == -1
def isUc   (r : Vec8) : Bool := isCol3b r && isWk1 r && sixY r == -4
def isUbar (r : Vec8) : Bool := isCol3 r  && isWk1 r && sixY r == 4
def isDc   (r : Vec8) : Bool := isCol3b r && isWk1 r && sixY r == 2
def isDbar (r : Vec8) : Bool := isCol3 r  && isWk1 r && sixY r == -2
def isL    (r : Vec8) : Bool := isCol1 r  && isWk2 r && sixY r == -3
def isLbar (r : Vec8) : Bool := isCol1 r  && isWk2 r && sixY r == 3
def isEc   (r : Vec8) : Bool := isCol1 r  && isWk1 r && sixY r == 6
def isEbar (r : Vec8) : Bool := isCol1 r  && isWk1 r && sixY r == -6
def isNu   (r : Vec8) : Bool := isCol1 r  && isWk1 r && sixY r == 0

def isTenKind (r : Vec8) : Bool :=
  isQ r || isQbar r || isUc r || isUbar r || isEc r || isEbar r

def set81 : List Vec8 := [
  ![1, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 1, 0, 0, 0, 0, 0],
  ![0, -1, -1, -1, 0, 0, 0, 0],
  ![-1, 0, -1, -1, -1, 0, 0, 0],
  ![0, -1, 0, -1, -1, 0, 0, 0],
  ![0, 0, 0, 0, 1, 0, 0, 0],
  ![1, 1, 1, 1, 1, 0, 0, 0],
  ![-1, -1, -2, -2, -1, -1, 0, 0],
  ![-1, -1, -1, -2, -2, -1, 0, 0],
  ![0, 0, -1, -1, -1, -1, 0, 0],
  ![0, 0, 0, 0, 0, 1, 0, 0],
  ![0, 1, 1, 1, 1, 1, 0, 0],
  ![-2, -2, -3, -4, -3, -2, -1, 0],
  ![-1, -2, -2, -3, -2, -1, -1, 0],
  ![-1, -1, -2, -3, -3, -2, -1, 0],
  ![-1, -1, -1, -2, -1, -1, -1, 0],
  ![0, -1, -1, -2, -2, -1, -1, 0],
  ![0, 0, 0, -1, -1, -1, -1, 0],
  ![0, 0, 0, 0, 0, 0, 1, 0],
  ![0, 1, 0, 1, 1, 1, 1, 0],
  ![1, 0, 1, 1, 1, 1, 1, 0],
  ![1, 1, 1, 2, 2, 2, 1, 0],
  ![1, 1, 2, 2, 2, 1, 1, 0],
  ![1, 2, 2, 3, 3, 2, 1, 0],
  ![-2, -3, -4, -6, -5, -4, -2, -1],
  ![-2, -2, -4, -5, -4, -3, -2, -1],
  ![-2, -2, -3, -4, -3, -2, -1, -1],
  ![-1, -3, -3, -5, -4, -3, -2, -1],
  ![-1, -2, -3, -4, -3, -2, -2, -1],
  ![-1, -2, -2, -4, -3, -3, -2, -1],
  ![-1, -2, -2, -3, -2, -1, -1, -1],
  ![-1, -1, -2, -3, -3, -2, -1, -1],
  ![-1, -1, -2, -3, -2, -2, -2, -1],
  ![-1, -1, -1, -2, -1, -1, -1, -1],
  ![0, -1, -1, -2, -2, -1, -1, -1],
  ![0, 0, 0, -1, -1, -1, -1, -1],
  ![0, 0, 0, 0, 0, 0, 1, 1],
  ![0, 1, 0, 1, 1, 1, 1, 1],
  ![0, 1, 1, 2, 2, 2, 2, 1],
  ![1, 0, 1, 1, 1, 1, 1, 1],
  ![1, 1, 1, 2, 2, 2, 1, 1],
  ![1, 1, 2, 2, 2, 1, 1, 1],
  ![1, 1, 2, 3, 3, 3, 2, 1],
  ![1, 2, 2, 3, 2, 2, 2, 1],
  ![1, 2, 2, 3, 3, 2, 1, 1],
  ![1, 2, 3, 4, 4, 3, 2, 1],
  ![2, 2, 3, 4, 3, 3, 2, 1],
  ![2, 3, 4, 5, 4, 3, 2, 1],
  ![0, -1, 0, 0, 0, 0, 0, 0],
  ![-1, 0, -1, 0, 0, 0, 0, 0],
  ![0, 1, 0, 1, 0, 0, 0, 0],
  ![1, 0, 1, 1, 0, 0, 0, 0],
  ![0, 0, 1, 1, 1, 0, 0, 0],
  ![1, 1, 2, 2, 1, 0, 0, 0],
  ![-1, -1, -1, -1, -1, -1, 0, 0],
  ![0, 0, 0, 0, -1, -1, 0, 0],
  ![0, 0, 0, 1, 1, 1, 0, 0],
  ![0, 1, 1, 2, 2, 1, 0, 0],
  ![1, 1, 1, 2, 1, 1, 0, 0],
  ![1, 2, 2, 3, 2, 1, 0, 0],
  ![-1, -1, -2, -2, -2, -2, -1, 0],
  ![0, -1, -1, -1, -1, -1, -1, 0],
  ![0, 0, 0, 0, 0, -1, -1, 0],
  ![0, 1, 1, 2, 1, 1, 1, 0],
  ![1, 1, 2, 3, 2, 2, 1, 0],
  ![1, 2, 3, 4, 3, 2, 1, 0],
  ![-2, -2, -3, -4, -4, -3, -2, -1],
  ![-1, -2, -2, -3, -3, -2, -2, -1],
  ![-1, -1, -2, -2, -2, -2, -1, -1],
  ![-1, -1, -1, -2, -2, -2, -2, -1],
  ![0, -1, -1, -1, -1, -1, -1, -1],
  ![0, 0, 0, 0, 0, -1, -1, -1],
  ![0, 1, 1, 2, 1, 1, 1, 1],
  ![1, 1, 2, 3, 2, 2, 1, 1],
  ![1, 2, 2, 4, 3, 2, 2, 1],
  ![1, 2, 3, 4, 3, 2, 1, 1],
  ![2, 2, 3, 5, 4, 3, 2, 1],
  ![2, 3, 4, 6, 5, 3, 2, 1],
  ![0, 0, 0, -1, 0, 0, 0, 0],
  ![0, -1, -1, -2, -1, 0, 0, 0],
  ![-1, -1, -2, -3, -2, -1, 0, 0]
]

private lemma set81_in_rl_aux :
    set81.length = 81 ∧
    set81.Nodup ∧
    set81.all (fun r => rl.contains r) = true ∧
    set81.all (fun r => set81.contains (mulVec8 W7 r)) = true ∧
    W7 ^ 12 = 1 := by
  have h12 : W7 ^ 12 = 1 := by
    have h4 : W7 * W7 * W7 * W7 = W7 * W7 * W7 * W7 := rfl
    have hW12 : (W7 * W7 * W7 * W7) * (W7 * W7 * W7 * W7) * (W7 * W7 * W7 * W7) = 1 := by decide +kernel
    simpa only [pow_succ, pow_zero, one_mul, mul_assoc] using hW12
  exact ⟨by decide, by decide +kernel, by decide +kernel, by decide +kernel, h12⟩

theorem set81_in_rl_and_W7_invariant :
    set81.length = 81 ∧
    set81.Nodup ∧
    (∀ r ∈ set81, r ∈ rl) ∧
    (∀ r ∈ set81, W7 *ᵥ r ∈ set81) ∧
    W7 ^ 12 = 1 := by
  refine ⟨set81_in_rl_aux.1, set81_in_rl_aux.2.1, ?_, ?_, set81_in_rl_aux.2.2.2.2⟩
  · intro r hr; exact List.contains_iff_mem.mp (List.all_eq_true.mp set81_in_rl_aux.2.2.1 r hr)
  · intro r hr
    rw [mulVec8_eq]
    exact List.contains_iff_mem.mp (List.all_eq_true.mp set81_in_rl_aux.2.2.2.1 r hr)

theorem set81_net_three_generations :
    (set81.filter isQ).length = 18 ∧
    (set81.filter isQbar).length = 0 ∧
    (set81.filter isUc).length = 9 ∧
    (set81.filter isUbar).length = 0 ∧
    (set81.filter isDc).length = 18 ∧
    (set81.filter isDbar).length = 9 ∧
    (set81.filter isL).length = 12 ∧
    (set81.filter isLbar).length = 6 ∧
    (set81.filter isEc).length = 3 ∧
    (set81.filter isEbar).length = 0 ∧
    (set81.filter isNu).length = 6 ∧
    (set81.filter isDc).length - (set81.filter isDbar).length = 9 ∧
    (set81.filter isL).length - (set81.filter isLbar).length = 6 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel, by decide, by decide⟩

theorem set81_six_anomalies_vanish :
    (set81.map fun r => (xCol r) ^ 3).sum = 0 ∧
    (set81.map fun r => sixY r * (xCol r) ^ 2).sum = 0 ∧
    (set81.map fun r => sixY r * (tWeak r) ^ 2).sum = 0 ∧
    (set81.map fun r => (sixY r) ^ 3).sum = 0 ∧
    (set81.map sixY).sum = 0 ∧
    (set81.map fun r => (tWeak r) ^ 2).sum % 4 = 0 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem W7_breaks_ten_objects :
    ∃ r ∈ rl, isTenKind r = true ∧ isTenKind (W7 *ᵥ r) = false := by
  refine ⟨![1, 0, 1, 0, 0, 0, 0, 0], by decide +kernel, by decide +kernel, ?_⟩
  rw [mulVec8_eq]; decide +kernel

#print axioms set81_in_rl_and_W7_invariant
#print axioms set81_net_three_generations
#print axioms set81_six_anomalies_vanish
#print axioms W7_breaks_ten_objects

end Physics.Particles.SevensTurnKeepsThree
