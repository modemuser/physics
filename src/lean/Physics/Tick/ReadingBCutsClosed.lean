import Mathlib
import Physics.Particles.ThreeAndFamilies
import Physics.Tick.HubLessTurn

/-!
# Earlier stage repairs

**Records:** CRY-1124
**Shows:**
- `readingB_cuts_are_root_systems`: all six `H`-invariant sets lie in `rl`, are `Nodup` of counts `2, 126, 6, 72, 20, 20`, have the stated Cartan matrices `A_1, E_7, A_2, E_6, A_4, A_4`, all-nonnegative or all-nonpositive coefficient expansions, reflection closure, mutual orthogonality across pairs `(E_7, A_1)`, `(E_6,.
- `rl_refl_closed`: for all `r, s ∈ rl`, `s - pair s r • r ∈ rl`.
- `eight_cuts_refl_closed`: for every `k : Fin 9` and all `r, s ∈ rl`, if `inCut k r = true` and `inCut k s = true`, then `inCut k (s - pair s r • r) = true` and `s - pair s r • r ∈ rl`.
**Does not show:**
- `E8Storeys.E8`, `ThreeAndFamilies.rl`, `HubLessTurn.H`.
- Transcribed `H` cut lists from `earlier stage/TheTurnsOwnCuts.lean`, `adjMat` and `mark` from `earlier stage/TheEightCuts.lean`, and simple systems/coefficients from `sims/earlier stage/DataDump/dump_A5_A11.py`.
- Uniqueness of the `H`-invariant cuts among all cuts of `E8` (computed in `run 1851`).
**Rests on:** none (mathematics only)
-/

namespace Physics.Tick.ReadingBCutsClosed

open Matrix Physics.E8.Storeys
open Physics.E8.Roof (pair)
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Tick.HubLessTurn (H)

set_option maxHeartbeats 4000000

def reflVec (r s : Fin 8 → ℤ) : Fin 8 → ℤ := s - pair s r • r

def alpha2Pair : List (Fin 8 → ℤ) := [
  ![0, 1, 0, 0, 0, 0, 0, 0],
  ![0, -1, 0, 0, 0, 0, 0, 0]
]
def alpha2Pair_simple : Fin 1 → (Fin 8 → ℤ) :=
  ![![0, 1, 0, 0, 0, 0, 0, 0]]
def alpha2Pair_coeffs : List (Fin 1 → ℤ) := [
  ![1],
  ![-1]
]
def alpha2Pair_cartan : Matrix (Fin 1) (Fin 1) ℤ :=
  ![![2]]

def E7_HRoots : List (Fin 8 → ℤ) := [
  ![-1, 0, 0, 0, 0, 0, 0, 0],
  ![1, 0, 0, 0, 0, 0, 0, 0],
  ![-1, 0, -1, 0, 0, 0, 0, 0],
  ![0, 0, -1, 0, 0, 0, 0, 0],
  ![0, 0, 1, 0, 0, 0, 0, 0],
  ![1, 0, 1, 0, 0, 0, 0, 0],
  ![-1, -1, -2, -2, -1, 0, 0, 0],
  ![-1, -1, -1, -2, -1, 0, 0, 0],
  ![0, -1, -1, -2, -1, 0, 0, 0],
  ![0, 0, 0, 0, -1, 0, 0, 0],
  ![0, 0, 0, 0, 1, 0, 0, 0],
  ![0, 1, 1, 2, 1, 0, 0, 0],
  ![1, 1, 1, 2, 1, 0, 0, 0],
  ![1, 1, 2, 2, 1, 0, 0, 0],
  ![-1, -1, -2, -2, -2, -1, 0, 0],
  ![-1, -1, -2, -2, -1, -1, 0, 0],
  ![-1, -1, -1, -2, -2, -1, 0, 0],
  ![-1, -1, -1, -2, -1, -1, 0, 0],
  ![0, -1, -1, -2, -2, -1, 0, 0],
  ![0, -1, -1, -2, -1, -1, 0, 0],
  ![0, 0, 0, 0, -1, -1, 0, 0],
  ![0, 0, 0, 0, 0, -1, 0, 0],
  ![0, 0, 0, 0, 0, 1, 0, 0],
  ![0, 0, 0, 0, 1, 1, 0, 0],
  ![0, 1, 1, 2, 1, 1, 0, 0],
  ![0, 1, 1, 2, 2, 1, 0, 0],
  ![1, 1, 1, 2, 1, 1, 0, 0],
  ![1, 1, 1, 2, 2, 1, 0, 0],
  ![1, 1, 2, 2, 1, 1, 0, 0],
  ![1, 1, 2, 2, 2, 1, 0, 0],
  ![-2, -2, -3, -4, -3, -2, -1, 0],
  ![-1, -2, -3, -4, -3, -2, -1, 0],
  ![-1, -2, -2, -4, -3, -2, -1, 0],
  ![-1, -1, -2, -2, -2, -2, -1, 0],
  ![-1, -1, -2, -2, -2, -1, -1, 0],
  ![-1, -1, -2, -2, -1, -1, -1, 0],
  ![-1, -1, -1, -2, -2, -2, -1, 0],
  ![-1, -1, -1, -2, -2, -1, -1, 0],
  ![-1, -1, -1, -2, -1, -1, -1, 0],
  ![0, -1, -1, -2, -2, -2, -1, 0],
  ![0, -1, -1, -2, -2, -1, -1, 0],
  ![0, -1, -1, -2, -1, -1, -1, 0],
  ![0, 0, 0, 0, -1, -1, -1, 0],
  ![0, 0, 0, 0, 0, -1, -1, 0],
  ![0, 0, 0, 0, 0, 0, -1, 0],
  ![0, 0, 0, 0, 0, 0, 1, 0],
  ![0, 0, 0, 0, 0, 1, 1, 0],
  ![0, 0, 0, 0, 1, 1, 1, 0],
  ![0, 1, 1, 2, 1, 1, 1, 0],
  ![0, 1, 1, 2, 2, 1, 1, 0],
  ![0, 1, 1, 2, 2, 2, 1, 0],
  ![1, 1, 1, 2, 1, 1, 1, 0],
  ![1, 1, 1, 2, 2, 1, 1, 0],
  ![1, 1, 1, 2, 2, 2, 1, 0],
  ![1, 1, 2, 2, 1, 1, 1, 0],
  ![1, 1, 2, 2, 2, 1, 1, 0],
  ![1, 1, 2, 2, 2, 2, 1, 0],
  ![1, 2, 2, 4, 3, 2, 1, 0],
  ![1, 2, 3, 4, 3, 2, 1, 0],
  ![2, 2, 3, 4, 3, 2, 1, 0],
  ![-2, -3, -4, -6, -5, -4, -3, -2],
  ![-2, -3, -4, -6, -5, -4, -3, -1],
  ![-2, -3, -4, -6, -5, -4, -2, -1],
  ![-2, -3, -4, -6, -5, -3, -2, -1],
  ![-2, -3, -4, -6, -4, -3, -2, -1],
  ![-2, -2, -3, -4, -4, -3, -2, -1],
  ![-2, -2, -3, -4, -3, -3, -2, -1],
  ![-2, -2, -3, -4, -3, -2, -2, -1],
  ![-2, -2, -3, -4, -3, -2, -1, -1],
  ![-1, -2, -3, -4, -4, -3, -2, -1],
  ![-1, -2, -3, -4, -3, -3, -2, -1],
  ![-1, -2, -3, -4, -3, -2, -2, -1],
  ![-1, -2, -3, -4, -3, -2, -1, -1],
  ![-1, -2, -2, -4, -4, -3, -2, -1],
  ![-1, -2, -2, -4, -3, -3, -2, -1],
  ![-1, -2, -2, -4, -3, -2, -2, -1],
  ![-1, -2, -2, -4, -3, -2, -1, -1],
  ![-1, -1, -2, -2, -2, -2, -2, -1],
  ![-1, -1, -2, -2, -2, -2, -1, -1],
  ![-1, -1, -2, -2, -2, -1, -1, -1],
  ![-1, -1, -2, -2, -1, -1, -1, -1],
  ![-1, -1, -1, -2, -2, -2, -2, -1],
  ![-1, -1, -1, -2, -2, -2, -1, -1],
  ![-1, -1, -1, -2, -2, -1, -1, -1],
  ![-1, -1, -1, -2, -1, -1, -1, -1],
  ![0, -1, -1, -2, -2, -2, -2, -1],
  ![0, -1, -1, -2, -2, -2, -1, -1],
  ![0, -1, -1, -2, -2, -1, -1, -1],
  ![0, -1, -1, -2, -1, -1, -1, -1],
  ![0, 0, 0, 0, -1, -1, -1, -1],
  ![0, 0, 0, 0, 0, -1, -1, -1],
  ![0, 0, 0, 0, 0, 0, -1, -1],
  ![0, 0, 0, 0, 0, 0, 0, -1],
  ![0, 0, 0, 0, 0, 0, 0, 1],
  ![0, 0, 0, 0, 0, 0, 1, 1],
  ![0, 0, 0, 0, 0, 1, 1, 1],
  ![0, 0, 0, 0, 1, 1, 1, 1],
  ![0, 1, 1, 2, 1, 1, 1, 1],
  ![0, 1, 1, 2, 2, 1, 1, 1],
  ![0, 1, 1, 2, 2, 2, 1, 1],
  ![0, 1, 1, 2, 2, 2, 2, 1],
  ![1, 1, 1, 2, 1, 1, 1, 1],
  ![1, 1, 1, 2, 2, 1, 1, 1],
  ![1, 1, 1, 2, 2, 2, 1, 1],
  ![1, 1, 1, 2, 2, 2, 2, 1],
  ![1, 1, 2, 2, 1, 1, 1, 1],
  ![1, 1, 2, 2, 2, 1, 1, 1],
  ![1, 1, 2, 2, 2, 2, 1, 1],
  ![1, 1, 2, 2, 2, 2, 2, 1],
  ![1, 2, 2, 4, 3, 2, 1, 1],
  ![1, 2, 2, 4, 3, 2, 2, 1],
  ![1, 2, 2, 4, 3, 3, 2, 1],
  ![1, 2, 2, 4, 4, 3, 2, 1],
  ![1, 2, 3, 4, 3, 2, 1, 1],
  ![1, 2, 3, 4, 3, 2, 2, 1],
  ![1, 2, 3, 4, 3, 3, 2, 1],
  ![1, 2, 3, 4, 4, 3, 2, 1],
  ![2, 2, 3, 4, 3, 2, 1, 1],
  ![2, 2, 3, 4, 3, 2, 2, 1],
  ![2, 2, 3, 4, 3, 3, 2, 1],
  ![2, 2, 3, 4, 4, 3, 2, 1],
  ![2, 3, 4, 6, 4, 3, 2, 1],
  ![2, 3, 4, 6, 5, 3, 2, 1],
  ![2, 3, 4, 6, 5, 4, 2, 1],
  ![2, 3, 4, 6, 5, 4, 3, 1],
  ![2, 3, 4, 6, 5, 4, 3, 2]
]
def E7_HRoots_simple : Fin 7 → (Fin 8 → ℤ) :=
  ![![0, 0, 0, 0, 0, 0, 0, 1],
    ![0, 0, 0, 0, 1, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 0, 1, 0, 0],
    ![0, 1, 1, 2, 1, 0, 0, 0],
    ![1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 1, 0, 0, 0, 0, 0]]
def E7_HRoots_coeffs : List (Fin 7 → ℤ) := [
  ![0, 0, 0, 0, 0, -1, 0],
  ![0, 0, 0, 0, 0, 1, 0],
  ![0, 0, 0, 0, 0, -1, -1],
  ![0, 0, 0, 0, 0, 0, -1],
  ![0, 0, 0, 0, 0, 0, 1],
  ![0, 0, 0, 0, 0, 1, 1],
  ![0, 0, 0, 0, -1, -1, -1],
  ![0, 0, 0, 0, -1, -1, 0],
  ![0, 0, 0, 0, -1, 0, 0],
  ![0, -1, 0, 0, 0, 0, 0],
  ![0, 1, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 1, 0, 0],
  ![0, 0, 0, 0, 1, 1, 0],
  ![0, 0, 0, 0, 1, 1, 1],
  ![0, -1, 0, -1, -1, -1, -1],
  ![0, 0, 0, -1, -1, -1, -1],
  ![0, -1, 0, -1, -1, -1, 0],
  ![0, 0, 0, -1, -1, -1, 0],
  ![0, -1, 0, -1, -1, 0, 0],
  ![0, 0, 0, -1, -1, 0, 0],
  ![0, -1, 0, -1, 0, 0, 0],
  ![0, 0, 0, -1, 0, 0, 0],
  ![0, 0, 0, 1, 0, 0, 0],
  ![0, 1, 0, 1, 0, 0, 0],
  ![0, 0, 0, 1, 1, 0, 0],
  ![0, 1, 0, 1, 1, 0, 0],
  ![0, 0, 0, 1, 1, 1, 0],
  ![0, 1, 0, 1, 1, 1, 0],
  ![0, 0, 0, 1, 1, 1, 1],
  ![0, 1, 0, 1, 1, 1, 1],
  ![0, -1, -1, -2, -2, -2, -1],
  ![0, -1, -1, -2, -2, -1, -1],
  ![0, -1, -1, -2, -2, -1, 0],
  ![0, -1, -1, -2, -1, -1, -1],
  ![0, -1, -1, -1, -1, -1, -1],
  ![0, 0, -1, -1, -1, -1, -1],
  ![0, -1, -1, -2, -1, -1, 0],
  ![0, -1, -1, -1, -1, -1, 0],
  ![0, 0, -1, -1, -1, -1, 0],
  ![0, -1, -1, -2, -1, 0, 0],
  ![0, -1, -1, -1, -1, 0, 0],
  ![0, 0, -1, -1, -1, 0, 0],
  ![0, -1, -1, -1, 0, 0, 0],
  ![0, 0, -1, -1, 0, 0, 0],
  ![0, 0, -1, 0, 0, 0, 0],
  ![0, 0, 1, 0, 0, 0, 0],
  ![0, 0, 1, 1, 0, 0, 0],
  ![0, 1, 1, 1, 0, 0, 0],
  ![0, 0, 1, 1, 1, 0, 0],
  ![0, 1, 1, 1, 1, 0, 0],
  ![0, 1, 1, 2, 1, 0, 0],
  ![0, 0, 1, 1, 1, 1, 0],
  ![0, 1, 1, 1, 1, 1, 0],
  ![0, 1, 1, 2, 1, 1, 0],
  ![0, 0, 1, 1, 1, 1, 1],
  ![0, 1, 1, 1, 1, 1, 1],
  ![0, 1, 1, 2, 1, 1, 1],
  ![0, 1, 1, 2, 2, 1, 0],
  ![0, 1, 1, 2, 2, 1, 1],
  ![0, 1, 1, 2, 2, 2, 1],
  ![-2, -2, -3, -4, -3, -2, -1],
  ![-1, -2, -3, -4, -3, -2, -1],
  ![-1, -2, -2, -4, -3, -2, -1],
  ![-1, -2, -2, -3, -3, -2, -1],
  ![-1, -1, -2, -3, -3, -2, -1],
  ![-1, -2, -2, -3, -2, -2, -1],
  ![-1, -1, -2, -3, -2, -2, -1],
  ![-1, -1, -2, -2, -2, -2, -1],
  ![-1, -1, -1, -2, -2, -2, -1],
  ![-1, -2, -2, -3, -2, -1, -1],
  ![-1, -1, -2, -3, -2, -1, -1],
  ![-1, -1, -2, -2, -2, -1, -1],
  ![-1, -1, -1, -2, -2, -1, -1],
  ![-1, -2, -2, -3, -2, -1, 0],
  ![-1, -1, -2, -3, -2, -1, 0],
  ![-1, -1, -2, -2, -2, -1, 0],
  ![-1, -1, -1, -2, -2, -1, 0],
  ![-1, -1, -2, -2, -1, -1, -1],
  ![-1, -1, -1, -2, -1, -1, -1],
  ![-1, -1, -1, -1, -1, -1, -1],
  ![-1, 0, -1, -1, -1, -1, -1],
  ![-1, -1, -2, -2, -1, -1, 0],
  ![-1, -1, -1, -2, -1, -1, 0],
  ![-1, -1, -1, -1, -1, -1, 0],
  ![-1, 0, -1, -1, -1, -1, 0],
  ![-1, -1, -2, -2, -1, 0, 0],
  ![-1, -1, -1, -2, -1, 0, 0],
  ![-1, -1, -1, -1, -1, 0, 0],
  ![-1, 0, -1, -1, -1, 0, 0],
  ![-1, -1, -1, -1, 0, 0, 0],
  ![-1, 0, -1, -1, 0, 0, 0],
  ![-1, 0, -1, 0, 0, 0, 0],
  ![-1, 0, 0, 0, 0, 0, 0],
  ![1, 0, 0, 0, 0, 0, 0],
  ![1, 0, 1, 0, 0, 0, 0],
  ![1, 0, 1, 1, 0, 0, 0],
  ![1, 1, 1, 1, 0, 0, 0],
  ![1, 0, 1, 1, 1, 0, 0],
  ![1, 1, 1, 1, 1, 0, 0],
  ![1, 1, 1, 2, 1, 0, 0],
  ![1, 1, 2, 2, 1, 0, 0],
  ![1, 0, 1, 1, 1, 1, 0],
  ![1, 1, 1, 1, 1, 1, 0],
  ![1, 1, 1, 2, 1, 1, 0],
  ![1, 1, 2, 2, 1, 1, 0],
  ![1, 0, 1, 1, 1, 1, 1],
  ![1, 1, 1, 1, 1, 1, 1],
  ![1, 1, 1, 2, 1, 1, 1],
  ![1, 1, 2, 2, 1, 1, 1],
  ![1, 1, 1, 2, 2, 1, 0],
  ![1, 1, 2, 2, 2, 1, 0],
  ![1, 1, 2, 3, 2, 1, 0],
  ![1, 2, 2, 3, 2, 1, 0],
  ![1, 1, 1, 2, 2, 1, 1],
  ![1, 1, 2, 2, 2, 1, 1],
  ![1, 1, 2, 3, 2, 1, 1],
  ![1, 2, 2, 3, 2, 1, 1],
  ![1, 1, 1, 2, 2, 2, 1],
  ![1, 1, 2, 2, 2, 2, 1],
  ![1, 1, 2, 3, 2, 2, 1],
  ![1, 2, 2, 3, 2, 2, 1],
  ![1, 1, 2, 3, 3, 2, 1],
  ![1, 2, 2, 3, 3, 2, 1],
  ![1, 2, 2, 4, 3, 2, 1],
  ![1, 2, 3, 4, 3, 2, 1],
  ![2, 2, 3, 4, 3, 2, 1]
]
def E7_HRoots_cartan : Matrix (Fin 7) (Fin 7) ℤ :=
  ![![2, 0, -1, 0, 0, 0, 0],
    ![0, 2, 0, -1, 0, 0, 0],
    ![-1, 0, 2, -1, 0, 0, 0],
    ![0, -1, -1, 2, -1, 0, 0],
    ![0, 0, 0, -1, 2, -1, 0],
    ![0, 0, 0, 0, -1, 2, -1],
    ![0, 0, 0, 0, 0, -1, 2]]

def A2_HRoots : List (Fin 8 → ℤ) := [
  ![-1, 0, 0, 0, 0, 0, 0, 0],
  ![1, 0, 0, 0, 0, 0, 0, 0],
  ![-1, 0, -1, 0, 0, 0, 0, 0],
  ![0, 0, -1, 0, 0, 0, 0, 0],
  ![0, 0, 1, 0, 0, 0, 0, 0],
  ![1, 0, 1, 0, 0, 0, 0, 0]
]
def A2_HRoots_simple : Fin 2 → (Fin 8 → ℤ) :=
  ![![1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 1, 0, 0, 0, 0, 0]]
def A2_HRoots_coeffs : List (Fin 2 → ℤ) := [
  ![-1, 0],
  ![1, 0],
  ![-1, -1],
  ![0, -1],
  ![0, 1],
  ![1, 1]
]
def A2_HRoots_cartan : Matrix (Fin 2) (Fin 2) ℤ :=
  ![![2, -1],
    ![-1, 2]]

def E6_HRoots : List (Fin 8 → ℤ) := [
  ![0, -1, 0, 0, 0, 0, 0, 0],
  ![0, 1, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, -1, 0, 0, 0],
  ![0, 0, 0, 0, 1, 0, 0, 0],
  ![-1, -2, -2, -3, -2, -1, 0, 0],
  ![-1, -1, -2, -3, -2, -1, 0, 0],
  ![0, 0, 0, 0, -1, -1, 0, 0],
  ![0, 0, 0, 0, 0, -1, 0, 0],
  ![0, 0, 0, 0, 0, 1, 0, 0],
  ![0, 0, 0, 0, 1, 1, 0, 0],
  ![1, 1, 2, 3, 2, 1, 0, 0],
  ![1, 2, 2, 3, 2, 1, 0, 0],
  ![-1, -2, -2, -3, -3, -2, -1, 0],
  ![-1, -2, -2, -3, -2, -2, -1, 0],
  ![-1, -2, -2, -3, -2, -1, -1, 0],
  ![-1, -1, -2, -3, -3, -2, -1, 0],
  ![-1, -1, -2, -3, -2, -2, -1, 0],
  ![-1, -1, -2, -3, -2, -1, -1, 0],
  ![0, 0, 0, 0, -1, -1, -1, 0],
  ![0, 0, 0, 0, 0, -1, -1, 0],
  ![0, 0, 0, 0, 0, 0, -1, 0],
  ![0, 0, 0, 0, 0, 0, 1, 0],
  ![0, 0, 0, 0, 0, 1, 1, 0],
  ![0, 0, 0, 0, 1, 1, 1, 0],
  ![1, 1, 2, 3, 2, 1, 1, 0],
  ![1, 1, 2, 3, 2, 2, 1, 0],
  ![1, 1, 2, 3, 3, 2, 1, 0],
  ![1, 2, 2, 3, 2, 1, 1, 0],
  ![1, 2, 2, 3, 2, 2, 1, 0],
  ![1, 2, 2, 3, 3, 2, 1, 0],
  ![-2, -3, -4, -6, -5, -4, -3, -2],
  ![-2, -3, -4, -6, -5, -4, -3, -1],
  ![-2, -3, -4, -6, -5, -4, -2, -1],
  ![-2, -3, -4, -6, -5, -3, -2, -1],
  ![-2, -3, -4, -6, -4, -3, -2, -1],
  ![-1, -2, -2, -3, -3, -3, -2, -1],
  ![-1, -2, -2, -3, -3, -2, -2, -1],
  ![-1, -2, -2, -3, -3, -2, -1, -1],
  ![-1, -2, -2, -3, -2, -2, -2, -1],
  ![-1, -2, -2, -3, -2, -2, -1, -1],
  ![-1, -2, -2, -3, -2, -1, -1, -1],
  ![-1, -1, -2, -3, -3, -3, -2, -1],
  ![-1, -1, -2, -3, -3, -2, -2, -1],
  ![-1, -1, -2, -3, -3, -2, -1, -1],
  ![-1, -1, -2, -3, -2, -2, -2, -1],
  ![-1, -1, -2, -3, -2, -2, -1, -1],
  ![-1, -1, -2, -3, -2, -1, -1, -1],
  ![0, 0, 0, 0, -1, -1, -1, -1],
  ![0, 0, 0, 0, 0, -1, -1, -1],
  ![0, 0, 0, 0, 0, 0, -1, -1],
  ![0, 0, 0, 0, 0, 0, 0, -1],
  ![0, 0, 0, 0, 0, 0, 0, 1],
  ![0, 0, 0, 0, 0, 0, 1, 1],
  ![0, 0, 0, 0, 0, 1, 1, 1],
  ![0, 0, 0, 0, 1, 1, 1, 1],
  ![1, 1, 2, 3, 2, 1, 1, 1],
  ![1, 1, 2, 3, 2, 2, 1, 1],
  ![1, 1, 2, 3, 2, 2, 2, 1],
  ![1, 1, 2, 3, 3, 2, 1, 1],
  ![1, 1, 2, 3, 3, 2, 2, 1],
  ![1, 1, 2, 3, 3, 3, 2, 1],
  ![1, 2, 2, 3, 2, 1, 1, 1],
  ![1, 2, 2, 3, 2, 2, 1, 1],
  ![1, 2, 2, 3, 2, 2, 2, 1],
  ![1, 2, 2, 3, 3, 2, 1, 1],
  ![1, 2, 2, 3, 3, 2, 2, 1],
  ![1, 2, 2, 3, 3, 3, 2, 1],
  ![2, 3, 4, 6, 4, 3, 2, 1],
  ![2, 3, 4, 6, 5, 3, 2, 1],
  ![2, 3, 4, 6, 5, 4, 2, 1],
  ![2, 3, 4, 6, 5, 4, 3, 1],
  ![2, 3, 4, 6, 5, 4, 3, 2]
]
def E6_HRoots_simple : Fin 6 → (Fin 8 → ℤ) :=
  ![![0, 0, 0, 0, 1, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 1],
    ![0, 0, 0, 0, 0, 1, 0, 0],
    ![0, 0, 0, 0, 0, 0, 1, 0],
    ![1, 1, 2, 3, 2, 1, 0, 0],
    ![0, 1, 0, 0, 0, 0, 0, 0]]
def E6_HRoots_coeffs : List (Fin 6 → ℤ) := [
  ![0, 0, 0, 0, 0, -1],
  ![0, 0, 0, 0, 0, 1],
  ![-1, 0, 0, 0, 0, 0],
  ![1, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, -1, -1],
  ![0, 0, 0, 0, -1, 0],
  ![-1, 0, -1, 0, 0, 0],
  ![0, 0, -1, 0, 0, 0],
  ![0, 0, 1, 0, 0, 0],
  ![1, 0, 1, 0, 0, 0],
  ![0, 0, 0, 0, 1, 0],
  ![0, 0, 0, 0, 1, 1],
  ![-1, 0, -1, -1, -1, -1],
  ![0, 0, -1, -1, -1, -1],
  ![0, 0, 0, -1, -1, -1],
  ![-1, 0, -1, -1, -1, 0],
  ![0, 0, -1, -1, -1, 0],
  ![0, 0, 0, -1, -1, 0],
  ![-1, 0, -1, -1, 0, 0],
  ![0, 0, -1, -1, 0, 0],
  ![0, 0, 0, -1, 0, 0],
  ![0, 0, 0, 1, 0, 0],
  ![0, 0, 1, 1, 0, 0],
  ![1, 0, 1, 1, 0, 0],
  ![0, 0, 0, 1, 1, 0],
  ![0, 0, 1, 1, 1, 0],
  ![1, 0, 1, 1, 1, 0],
  ![0, 0, 0, 1, 1, 1],
  ![0, 0, 1, 1, 1, 1],
  ![1, 0, 1, 1, 1, 1],
  ![-1, -2, -2, -3, -2, -1],
  ![-1, -1, -2, -3, -2, -1],
  ![-1, -1, -2, -2, -2, -1],
  ![-1, -1, -1, -2, -2, -1],
  ![0, -1, -1, -2, -2, -1],
  ![-1, -1, -2, -2, -1, -1],
  ![-1, -1, -1, -2, -1, -1],
  ![-1, -1, -1, -1, -1, -1],
  ![0, -1, -1, -2, -1, -1],
  ![0, -1, -1, -1, -1, -1],
  ![0, -1, 0, -1, -1, -1],
  ![-1, -1, -2, -2, -1, 0],
  ![-1, -1, -1, -2, -1, 0],
  ![-1, -1, -1, -1, -1, 0],
  ![0, -1, -1, -2, -1, 0],
  ![0, -1, -1, -1, -1, 0],
  ![0, -1, 0, -1, -1, 0],
  ![-1, -1, -1, -1, 0, 0],
  ![0, -1, -1, -1, 0, 0],
  ![0, -1, 0, -1, 0, 0],
  ![0, -1, 0, 0, 0, 0],
  ![0, 1, 0, 0, 0, 0],
  ![0, 1, 0, 1, 0, 0],
  ![0, 1, 1, 1, 0, 0],
  ![1, 1, 1, 1, 0, 0],
  ![0, 1, 0, 1, 1, 0],
  ![0, 1, 1, 1, 1, 0],
  ![0, 1, 1, 2, 1, 0],
  ![1, 1, 1, 1, 1, 0],
  ![1, 1, 1, 2, 1, 0],
  ![1, 1, 2, 2, 1, 0],
  ![0, 1, 0, 1, 1, 1],
  ![0, 1, 1, 1, 1, 1],
  ![0, 1, 1, 2, 1, 1],
  ![1, 1, 1, 1, 1, 1],
  ![1, 1, 1, 2, 1, 1],
  ![1, 1, 2, 2, 1, 1],
  ![0, 1, 1, 2, 2, 1],
  ![1, 1, 1, 2, 2, 1],
  ![1, 1, 2, 2, 2, 1],
  ![1, 1, 2, 3, 2, 1],
  ![1, 2, 2, 3, 2, 1]
]
def E6_HRoots_cartan : Matrix (Fin 6) (Fin 6) ℤ :=
  ![![2, 0, -1, 0, 0, 0],
    ![0, 2, 0, -1, 0, 0],
    ![-1, 0, 2, -1, 0, 0],
    ![0, -1, -1, 2, -1, 0],
    ![0, 0, 0, -1, 2, -1],
    ![0, 0, 0, 0, -1, 2]]

def A4_still_HRoots : List (Fin 8 → ℤ) := [
  ![-1, 0, 0, 0, 0, 0, 0, 0],
  ![1, 0, 0, 0, 0, 0, 0, 0],
  ![0, -1, 0, 0, 0, 0, 0, 0],
  ![0, 1, 0, 0, 0, 0, 0, 0],
  ![-1, 0, -1, 0, 0, 0, 0, 0],
  ![0, 0, -1, 0, 0, 0, 0, 0],
  ![0, 0, 1, 0, 0, 0, 0, 0],
  ![1, 0, 1, 0, 0, 0, 0, 0],
  ![-2, -3, -4, -5, -4, -3, -2, -1],
  ![-2, -3, -3, -5, -4, -3, -2, -1],
  ![-2, -2, -4, -5, -4, -3, -2, -1],
  ![-2, -2, -3, -5, -4, -3, -2, -1],
  ![-1, -3, -3, -5, -4, -3, -2, -1],
  ![-1, -2, -3, -5, -4, -3, -2, -1],
  ![1, 2, 3, 5, 4, 3, 2, 1],
  ![1, 3, 3, 5, 4, 3, 2, 1],
  ![2, 2, 3, 5, 4, 3, 2, 1],
  ![2, 2, 4, 5, 4, 3, 2, 1],
  ![2, 3, 3, 5, 4, 3, 2, 1],
  ![2, 3, 4, 5, 4, 3, 2, 1]
]
def A4_still_HRoots_simple : Fin 4 → (Fin 8 → ℤ) :=
  ![![0, 1, 0, 0, 0, 0, 0, 0],
    ![1, 2, 3, 5, 4, 3, 2, 1],
    ![1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 1, 0, 0, 0, 0, 0]]
def A4_still_HRoots_coeffs : List (Fin 4 → ℤ) := [
  ![0, 0, -1, 0],
  ![0, 0, 1, 0],
  ![-1, 0, 0, 0],
  ![1, 0, 0, 0],
  ![0, 0, -1, -1],
  ![0, 0, 0, -1],
  ![0, 0, 0, 1],
  ![0, 0, 1, 1],
  ![-1, -1, -1, -1],
  ![-1, -1, -1, 0],
  ![0, -1, -1, -1],
  ![0, -1, -1, 0],
  ![-1, -1, 0, 0],
  ![0, -1, 0, 0],
  ![0, 1, 0, 0],
  ![1, 1, 0, 0],
  ![0, 1, 1, 0],
  ![0, 1, 1, 1],
  ![1, 1, 1, 0],
  ![1, 1, 1, 1]
]
def A4_still_HRoots_cartan : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![2, -1, 0, 0],
    ![-1, 2, -1, 0],
    ![0, -1, 2, -1],
    ![0, 0, -1, 2]]

def A4_turn_HRoots : List (Fin 8 → ℤ) := [
  ![0, 0, 0, 0, -1, 0, 0, 0],
  ![0, 0, 0, 0, 1, 0, 0, 0],
  ![0, 0, 0, 0, -1, -1, 0, 0],
  ![0, 0, 0, 0, 0, -1, 0, 0],
  ![0, 0, 0, 0, 0, 1, 0, 0],
  ![0, 0, 0, 0, 1, 1, 0, 0],
  ![0, 0, 0, 0, -1, -1, -1, 0],
  ![0, 0, 0, 0, 0, -1, -1, 0],
  ![0, 0, 0, 0, 0, 0, -1, 0],
  ![0, 0, 0, 0, 0, 0, 1, 0],
  ![0, 0, 0, 0, 0, 1, 1, 0],
  ![0, 0, 0, 0, 1, 1, 1, 0],
  ![0, 0, 0, 0, -1, -1, -1, -1],
  ![0, 0, 0, 0, 0, -1, -1, -1],
  ![0, 0, 0, 0, 0, 0, -1, -1],
  ![0, 0, 0, 0, 0, 0, 0, -1],
  ![0, 0, 0, 0, 0, 0, 0, 1],
  ![0, 0, 0, 0, 0, 0, 1, 1],
  ![0, 0, 0, 0, 0, 1, 1, 1],
  ![0, 0, 0, 0, 1, 1, 1, 1]
]
def A4_turn_HRoots_simple : Fin 4 → (Fin 8 → ℤ) :=
  ![![0, 0, 0, 0, 1, 0, 0, 0],
    ![0, 0, 0, 0, 0, 1, 0, 0],
    ![0, 0, 0, 0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 1]]
def A4_turn_HRoots_coeffs : List (Fin 4 → ℤ) := [
  ![-1, 0, 0, 0],
  ![1, 0, 0, 0],
  ![-1, -1, 0, 0],
  ![0, -1, 0, 0],
  ![0, 1, 0, 0],
  ![1, 1, 0, 0],
  ![-1, -1, -1, 0],
  ![0, -1, -1, 0],
  ![0, 0, -1, 0],
  ![0, 0, 1, 0],
  ![0, 1, 1, 0],
  ![1, 1, 1, 0],
  ![-1, -1, -1, -1],
  ![0, -1, -1, -1],
  ![0, 0, -1, -1],
  ![0, 0, 0, -1],
  ![0, 0, 0, 1],
  ![0, 0, 1, 1],
  ![0, 1, 1, 1],
  ![1, 1, 1, 1]
]
def A4_turn_HRoots_cartan : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![2, -1, 0, 0],
    ![-1, 2, -1, 0],
    ![0, -1, 2, -1],
    ![0, 0, -1, 2]]

private lemma E8_symm : E8ᵀ = E8 := by decide +kernel
private lemma E8_diag2 : ∀ i : Fin 8, E8 i i = 2 := by intro i; fin_cases i <;> decide +kernel

private lemma pair_symm (u v : Fin 8 → ℤ) : pair u v = pair v u := by
  simp only [pair, dotProduct, Matrix.mulVec]
  calc ∑ i, u i * ∑ j, E8 i j * v j
      = ∑ i, ∑ j, u i * (E8 i j * v j) := by simp only [Finset.mul_sum]
    _ = ∑ j, ∑ i, v j * (E8 j i * u i) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
        have h : E8 i j = E8 j i := by
          have := congrFun (congrFun E8_symm j) i
          simpa [Matrix.transpose_apply] using this
        rw [h]; ring
    _ = ∑ j, v j * ∑ i, E8 j i * u i := by simp only [Finset.mul_sum]

private lemma pair_sub_left (u v w : Fin 8 → ℤ) : pair (u - v) w = pair u w - pair v w := by
  simp only [pair, dotProduct, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

private lemma pair_smul_left (c : ℤ) (u v : Fin 8 → ℤ) : pair (c • u) v = c * pair u v := by
  simp only [pair, dotProduct, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

private lemma pair_single_right (v : Fin 8 → ℤ) (i : Fin 8) :
    pair v (Pi.single i 1) = (E8 *ᵥ v) i := by
  rw [pair_symm]
  simp only [pair, dotProduct, Pi.single_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · intro h; exact absurd (Finset.mem_univ i) h

private lemma reflVec_simple (i : Fin 8) (s : Fin 8 → ℤ) :
    reflVec (Pi.single i 1) s = Physics.E8.Storeys.refl E8 i s := by
  simp only [reflVec, Physics.E8.Storeys.refl, pair_single_right]

private lemma refl_sub (i : Fin 8) (u v : Fin 8 → ℤ) :
    Physics.E8.Storeys.refl E8 i (u - v) = Physics.E8.Storeys.refl E8 i u - Physics.E8.Storeys.refl E8 i v := by
  ext k; simp only [Physics.E8.Storeys.refl, Pi.sub_apply, Matrix.mulVec_sub, Pi.smul_apply, smul_eq_mul]; ring

private lemma refl_smul (i : Fin 8) (c : ℤ) (v : Fin 8 → ℤ) :
    Physics.E8.Storeys.refl E8 i (c • v) = c • Physics.E8.Storeys.refl E8 i v := by
  ext k
  simp only [Physics.E8.Storeys.refl, Pi.sub_apply, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  ring

private lemma refl_invol (i : Fin 8) (v : Fin 8 → ℤ) :
    Physics.E8.Storeys.refl E8 i (Physics.E8.Storeys.refl E8 i v) = v := by
  ext k
  simp only [Physics.E8.Storeys.refl, Pi.sub_apply, Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.smul_apply,
    smul_eq_mul]
  have hs : (E8 *ᵥ (Pi.single i (1 : ℤ))) i = 2 := by
    simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, E8_diag2 i]
  rw [hs]
  by_cases h : k = i
  · simp [h]; ring
  · simp [h]

private lemma pair_refl_left (i : Fin 8) (u v : Fin 8 → ℤ) :
    pair (Physics.E8.Storeys.refl E8 i u) v = pair u (Physics.E8.Storeys.refl E8 i v) := by
  rw [pair_symm u (Physics.E8.Storeys.refl E8 i v)]
  simp only [Physics.E8.Storeys.refl, pair_sub_left, pair_smul_left]
  rw [pair_symm (Pi.single i 1) v, pair_symm (Pi.single i 1) u, pair_single_right, pair_single_right,
    pair_symm u v]
  ring

private lemma reflVec_refl_left (i : Fin 8) (r s : Fin 8 → ℤ) :
    reflVec (Physics.E8.Storeys.refl E8 i r) s = Physics.E8.Storeys.refl E8 i (reflVec r (Physics.E8.Storeys.refl E8 i s)) := by
  simp only [reflVec]
  rw [refl_sub, refl_smul, refl_invol, pair_symm s (Physics.E8.Storeys.refl E8 i r), pair_refl_left,
    pair_symm (Physics.E8.Storeys.refl E8 i s) r]

theorem rl_refl_closed : ∀ r ∈ rl, ∀ s ∈ rl, reflVec r s ∈ rl := by
  intro r hr s hs
  have key : ∀ r, Physics.E8.Storeys.IsRoot E8 r → ∀ s, Physics.E8.Storeys.IsRoot E8 s → Physics.E8.Storeys.IsRoot E8 (reflVec r s) := by
    intro r hr0
    induction hr0 with
    | simple i => intro s hs0; rw [reflVec_simple]; exact Physics.E8.Storeys.IsRoot.refl i hs0
    | refl i _ ih =>
      intro s hs0
      rw [reflVec_refl_left]
      exact Physics.E8.Storeys.IsRoot.refl i (ih _ (Physics.E8.Storeys.IsRoot.refl i hs0))
  exact cert8.mem_rootList.1 (key r (cert8.mem_rootList.2 hr) s (cert8.mem_rootList.2 hs))

private lemma orth_refl_closed {m : ℕ} (S : List (Fin 8 → ℤ)) (orth : Fin m → (Fin 8 → ℤ))
    (hsub : S.all (fun r => decide (r ∈ rl)) = true)
    (hchar : rl.all (fun r => decide (r ∈ S ↔ (List.finRange m).all (fun k => decide (pair r (orth k) = 0)) = true)) = true) :
    ∀ r ∈ S, ∀ s ∈ S, reflVec r s ∈ S := by
  have hS : ∀ r, r ∈ S → r ∈ rl := by simpa [List.all_eq_true] using hsub
  have hc : ∀ r ∈ rl, (r ∈ S ↔ ∀ k : Fin m, pair r (orth k) = 0) := by
    simpa [List.all_eq_true] using hchar
  intro r hr s hs
  have hr_rl := hS r hr
  have hs_rl := hS s hs
  have hrr := (hc r hr_rl).1 hr
  have hss := (hc s hs_rl).1 hs
  refine (hc (reflVec r s) (rl_refl_closed r hr_rl s hs_rl)).2 fun k => ?_
  simp only [reflVec, pair_sub_left, pair_smul_left, hss k, hrr k, mul_zero, sub_zero]

private def checkRootSys {rk : ℕ} (S : List (Fin 8 → ℤ)) (simp : Fin rk → (Fin 8 → ℤ))
    (coeffs : List (Fin rk → ℤ)) (cartan : Matrix (Fin rk) (Fin rk) ℤ) (n : ℕ) : Bool :=
  S.length == n && S.Nodup &&
  S.all (fun r => decide (r ∈ rl) && decide (H *ᵥ r ∈ S)) &&
  (List.finRange rk).all (fun i => decide (simp i ∈ S)) &&
  (List.finRange rk).all (fun i => (List.finRange rk).all fun j => decide (pair (simp i) (simp j) = cartan i j)) &&
  coeffs.length == n &&
  (List.zip S coeffs).all (fun (r, c) =>
    decide (r = ∑ k : Fin rk, c k • simp k) &&
    ((List.finRange rk).all (fun k => decide (0 ≤ c k)) || (List.finRange rk).all (fun k => decide (c k ≤ 0))))

theorem readingB_cuts_are_root_systems :
    checkRootSys alpha2Pair alpha2Pair_simple alpha2Pair_coeffs alpha2Pair_cartan 2 = true ∧
    checkRootSys E7_HRoots E7_HRoots_simple E7_HRoots_coeffs E7_HRoots_cartan 126 = true ∧
    checkRootSys A2_HRoots A2_HRoots_simple A2_HRoots_coeffs A2_HRoots_cartan 6 = true ∧
    checkRootSys E6_HRoots E6_HRoots_simple E6_HRoots_coeffs E6_HRoots_cartan 72 = true ∧
    checkRootSys A4_still_HRoots A4_still_HRoots_simple A4_still_HRoots_coeffs A4_still_HRoots_cartan 20 = true ∧
    checkRootSys A4_turn_HRoots A4_turn_HRoots_simple A4_turn_HRoots_coeffs A4_turn_HRoots_cartan 20 = true ∧
    (E7_HRoots.all fun r => alpha2Pair.all fun s => decide (pair r s = 0)) = true ∧
    (E6_HRoots.all fun r => A2_HRoots.all fun s => decide (pair r s = 0)) = true ∧
    (A4_still_HRoots.all fun r => A4_turn_HRoots.all fun s => decide (pair r s = 0)) = true ∧
    (∀ r ∈ alpha2Pair, ∀ s ∈ alpha2Pair, reflVec r s ∈ alpha2Pair) ∧
    (∀ r ∈ E7_HRoots, ∀ s ∈ E7_HRoots, reflVec r s ∈ E7_HRoots) ∧
    (∀ r ∈ A2_HRoots, ∀ s ∈ A2_HRoots, reflVec r s ∈ A2_HRoots) ∧
    (∀ r ∈ E6_HRoots, ∀ s ∈ E6_HRoots, reflVec r s ∈ E6_HRoots) ∧
    (∀ r ∈ A4_still_HRoots, ∀ s ∈ A4_still_HRoots, reflVec r s ∈ A4_still_HRoots) ∧
    (∀ r ∈ A4_turn_HRoots, ∀ s ∈ A4_turn_HRoots, reflVec r s ∈ A4_turn_HRoots) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
          by decide +kernel,
          orth_refl_closed alpha2Pair E7_HRoots_simple (by decide +kernel) (by decide +kernel),
          orth_refl_closed E7_HRoots alpha2Pair_simple (by decide +kernel) (by decide +kernel),
          orth_refl_closed A2_HRoots E6_HRoots_simple (by decide +kernel) (by decide +kernel),
          orth_refl_closed E6_HRoots A2_HRoots_simple (by decide +kernel) (by decide +kernel),
          orth_refl_closed A4_still_HRoots A4_turn_HRoots_simple (by decide +kernel) (by decide +kernel),
          orth_refl_closed A4_turn_HRoots A4_still_HRoots_simple (by decide +kernel) (by decide +kernel)⟩

-- Reflection closure of all 9 cuts from Batch12/TheEightCuts:
def mark : Fin 9 → ℤ := ![1, 2, 3, 4, 6, 5, 4, 3, 2]
def adjMat : Fin 9 → Matrix (Fin 8) (Fin 8) ℤ
  | 0 =>
  !![1, 0, 0, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 1]
  | 1 =>
  !![-1, 0, 0, 0, 0, 0, 0, 0;
     -3, 2, 0, 0, 0, 0, 0, 0;
     -4, 0, 2, 0, 0, 0, 0, 0;
     -6, 0, 0, 2, 0, 0, 0, 0;
     -5, 0, 0, 0, 2, 0, 0, 0;
     -4, 0, 0, 0, 0, 2, 0, 0;
     -3, 0, 0, 0, 0, 0, 2, 0;
     -2, 0, 0, 0, 0, 0, 0, 2]
  | 2 =>
  !![0, -1, 0, 0, 0, 0, 0, 0;
     3, -2, 0, 0, 0, 0, 0, 0;
     0, -4, 3, 0, 0, 0, 0, 0;
     0, -6, 0, 3, 0, 0, 0, 0;
     0, -5, 0, 0, 3, 0, 0, 0;
     0, -4, 0, 0, 0, 3, 0, 0;
     0, -3, 0, 0, 0, 0, 3, 0;
     0, -2, 0, 0, 0, 0, 0, 3]
  | 3 =>
  !![0, 0, -1, 0, 0, 0, 0, 0;
     4, 0, -2, 0, 0, 0, 0, 0;
     0, 4, -3, 0, 0, 0, 0, 0;
     0, 0, -6, 4, 0, 0, 0, 0;
     0, 0, -5, 0, 4, 0, 0, 0;
     0, 0, -4, 0, 0, 4, 0, 0;
     0, 0, -3, 0, 0, 0, 4, 0;
     0, 0, -2, 0, 0, 0, 0, 4]
  | 4 =>
  !![0, 0, 0, -1, 0, 0, 0, 0;
     6, 0, 0, -2, 0, 0, 0, 0;
     0, 6, 0, -3, 0, 0, 0, 0;
     0, 0, 6, -4, 0, 0, 0, 0;
     0, 0, 0, -5, 6, 0, 0, 0;
     0, 0, 0, -4, 0, 6, 0, 0;
     0, 0, 0, -3, 0, 0, 6, 0;
     0, 0, 0, -2, 0, 0, 0, 6]
  | 5 =>
  !![0, 0, 0, 0, -1, 0, 0, 0;
     5, 0, 0, 0, -2, 0, 0, 0;
     0, 5, 0, 0, -3, 0, 0, 0;
     0, 0, 5, 0, -4, 0, 0, 0;
     0, 0, 0, 5, -6, 0, 0, 0;
     0, 0, 0, 0, -4, 5, 0, 0;
     0, 0, 0, 0, -3, 0, 5, 0;
     0, 0, 0, 0, -2, 0, 0, 5]
  | 6 =>
  !![0, 0, 0, 0, 0, -1, 0, 0;
     4, 0, 0, 0, 0, -2, 0, 0;
     0, 4, 0, 0, 0, -3, 0, 0;
     0, 0, 4, 0, 0, -4, 0, 0;
     0, 0, 0, 4, 0, -6, 0, 0;
     0, 0, 0, 0, 4, -5, 0, 0;
     0, 0, 0, 0, 0, -3, 4, 0;
     0, 0, 0, 0, 0, -2, 0, 4]
  | 7 =>
  !![0, 0, 0, 0, 0, 0, -1, 0;
     3, 0, 0, 0, 0, 0, -2, 0;
     0, 3, 0, 0, 0, 0, -3, 0;
     0, 0, 3, 0, 0, 0, -4, 0;
     0, 0, 0, 3, 0, 0, -6, 0;
     0, 0, 0, 0, 3, 0, -5, 0;
     0, 0, 0, 0, 0, 3, -4, 0;
     0, 0, 0, 0, 0, 0, -2, 3]
  | 8 =>
  !![0, 0, 0, 0, 0, 0, 0, -1;
     2, 0, 0, 0, 0, 0, 0, -2;
     0, 2, 0, 0, 0, 0, 0, -3;
     0, 0, 2, 0, 0, 0, 0, -4;
     0, 0, 0, 2, 0, 0, 0, -6;
     0, 0, 0, 0, 2, 0, 0, -5;
     0, 0, 0, 0, 0, 2, 0, -4;
     0, 0, 0, 0, 0, 0, 2, -3]


def inCut (k : Fin 9) (r : Fin 8 → ℤ) : Bool :=
  (List.finRange 8).all fun i => decide (mark k ∣ (adjMat k *ᵥ r) i)

theorem eight_cuts_refl_closed (k : Fin 9) (r s : Fin 8 → ℤ)
    (hr_rl : r ∈ rl) (hs_rl : s ∈ rl)
    (hr : inCut k r = true) (hs : inCut k s = true) :
    reflVec r s ∈ rl ∧ inCut k (reflVec r s) = true := by
  refine ⟨rl_refl_closed r hr_rl s hs_rl, ?_⟩
  simp only [inCut, List.all_eq_true, List.mem_finRange, true_implies, decide_eq_true_eq] at hr hs ⊢
  intro i
  have hlin : (adjMat k *ᵥ reflVec r s) i = (adjMat k *ᵥ s) i - pair s r * (adjMat k *ᵥ r) i := by
    simp only [reflVec, Matrix.mulVec, dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hlin]
  exact Int.dvd_sub (hs i) (Int.dvd_mul_of_dvd_right (hr i))

#print axioms readingB_cuts_are_root_systems
#print axioms rl_refl_closed
#print axioms eight_cuts_refl_closed

end Physics.Tick.ReadingBCutsClosed
