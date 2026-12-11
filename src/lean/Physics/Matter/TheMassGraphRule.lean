import Mathlib
import Physics.Particles.ThreeAndFamilies
import Physics.Tick.TickIsThreeClocks

/-!
# The mass graph rule

**Records:** CRY-1150, CRY-1184
**Shows:**
- `matter_higgs_partition`: `rl` contains `100` matter roots and `40` Higgs-type roots, intersecting in `L` (`20` roots; `120` distinct roots in all).
- `mass_triple_counts_and_place_rules`: over unordered pairs of matter roots matching `-h` (`h ∈ Higgs`), `tripleStats = (120, 180, 60)` (`360` total) and `placeRuleAllValid = true`.
- `mass_triple_root_sum_exact`: every triple `(a, b, h)` in `(Matter, Matter, Higgs)` with `a + b + h = 0` falls into `(Q, u^c, Lbar)`, `(Q, d^c, L)`, or `(e^c, L, L)` (either order) and obeys the exact place-partition rules (`validPlaceRule = true`).
**Does not show:**
- `E8Storeys.E8`, `ThreeAndFamilies.rl`.
- Reading A dual vectors (`fiveCT`, `cA1`, `cA2`, `gamma`, `bA`) matching `PlacesTensAndFives`.
- SM multiplet predicates (`100` matter roots: `30 Q`, `15 u^c`, `5 e^c`, `30 d^c`, `20 L`; `40` Higgs-type roots: `20 L`, `20 Lbar`; union `120` distinct roots).
- Root sums `a + b + h = 0` only; no Frenkel–Kac structure constants (those and up-type antisymmetry are proved in `earlier stage/TheUpTypeTensorIsAntisymmetric.lean`).
**Rests on:** none (mathematics only)
-/

namespace Physics.Matter.TheMassGraphRule

open Matrix Physics.E8.Storeys
open Physics.E8.Roof (pair)
open Physics.Particles.ThreeAndFamilies (rl)

set_option maxHeartbeats 8000000

abbrev Vec8 := Fin 8 → ℤ

def E8Flat : List ℤ :=
  [2, 0, -1, 0, 0, 0, 0, 0, 0, 2, 0, -1, 0, 0, 0, 0, -1, 0, 2, -1, 0, 0, 0, 0, 0, -1, -1, 2, -1, 0, 0, 0,
   0, 0, 0, -1, 2, -1, 0, 0, 0, 0, 0, 0, -1, 2, -1, 0, 0, 0, 0, 0, 0, -1, 2, -1, 0, 0, 0, 0, 0, 0, -1, 2]

def vecToList8 (v : Vec8) : List ℤ := (List.finRange 8).map v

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

private lemma vecToList8_getD (v : Vec8) :
    (vecToList8 v).getD 0 0 = v 0 ∧ (vecToList8 v).getD 1 0 = v 1 ∧
    (vecToList8 v).getD 2 0 = v 2 ∧ (vecToList8 v).getD 3 0 = v 3 ∧
    (vecToList8 v).getD 4 0 = v 4 ∧ (vecToList8 v).getD 5 0 = v 5 ∧
    (vecToList8 v).getD 6 0 = v 6 ∧ (vecToList8 v).getD 7 0 = v 7 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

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

def fiveCT : Fin 5 → List ℤ
  | 0 => [3, 6, 8, 10, 10, 6, 3, 1]
  | 1 => [-2, -4, -7, -10, -10, -9, -7, -4]
  | 2 => [-2, -4, -2, -5, -5, -4, -2, 1]
  | 3 => [-2, 1, -2, 0, 0, 1, 3, 1]
  | 4 => [3, 1, 3, 5, 5, 6, 3, 1]

def fiveCTVec : Fin 5 → Vec8
  | 0 => ![3, 6, 8, 10, 10, 6, 3, 1]
  | 1 => ![-2, -4, -7, -10, -10, -9, -7, -4]
  | 2 => ![-2, -4, -2, -5, -5, -4, -2, 1]
  | 3 => ![-2, 1, -2, 0, 0, 1, 3, 1]
  | 4 => ![3, 1, 3, 5, 5, 6, 3, 1]

def cA1L : List ℤ := [-1, -1, -2, -2, -1, -1, -1, 0]
def cA2L : List ℤ := [-1, -1, -1, -2, -2, -1, -1, -1]
def gammaL : List ℤ := [-1, -2, -2, -3, -2, -2, -1, -1]
def bAL : List ℤ := [-3, -6, -8, -15, -10, -6, -3, -1]

def cA1 : Vec8 := ![-1, -1, -2, -2, -1, -1, -1, 0]
def cA2 : Vec8 := ![-1, -1, -1, -2, -2, -1, -1, -1]
def gamma : Vec8 := ![-1, -2, -2, -3, -2, -2, -1, -1]
def bA : Vec8 := ![-3, -6, -8, -15, -10, -6, -3, -1]

def isCol3L (w : ℤ × ℤ) : Bool := w == (1, 0) || w == (-1, 1) || w == (0, -1)
def isCol3barL (w : ℤ × ℤ) : Bool := w == (0, 1) || w == (1, -1) || w == (-1, 0)
def isCol1L (w : ℤ × ℤ) : Bool := w == (0, 0)

def colWeight (r : Vec8) : ℤ × ℤ := (-pair r cA1, -pair r cA2)
def twoT3 (r : Vec8) : ℤ := pair r gamma
def sixY (r : Vec8) : ℤ := pair r bA

def isQ (r : Vec8) : Bool := isCol3L (colWeight r) && decide (twoT3 r == 1 ∨ twoT3 r == -1) && sixY r == 1
def isUc (r : Vec8) : Bool := isCol3barL (colWeight r) && twoT3 r == 0 && sixY r == -4
def isEc (r : Vec8) : Bool := isCol1L (colWeight r) && twoT3 r == 0 && sixY r == 6
def isDc (r : Vec8) : Bool := isCol3barL (colWeight r) && twoT3 r == 0 && sixY r == 2
def isL (r : Vec8) : Bool := isCol1L (colWeight r) && decide (twoT3 r == 1 ∨ twoT3 r == -1) && sixY r == -3
def isLbar (r : Vec8) : Bool := isCol1L (colWeight r) && decide (twoT3 r == 1 ∨ twoT3 r == -1) && sixY r == 3

def isMatter (r : Vec8) : Bool := isQ r || isUc r || isEc r || isDc r || isL r
def isHiggs (r : Vec8) : Bool := isL r || isLbar r

def placesOf (r : Vec8) : List (Fin 5) :=
  let vals := (List.finRange 5).map fun a => pair r (fiveCTVec a)
  if vals.any fun v => v.natAbs == 5 then
    (List.finRange 5).filter fun a => (pair r (fiveCTVec a)).natAbs == 5
  else if vals.any fun v => v.natAbs == 4 then
    (List.finRange 5).filter fun a => (pair r (fiveCTVec a)).natAbs == 4
  else if vals.any fun v => v.natAbs == 3 then
    (List.finRange 5).filter fun a => (pair r (fiveCTVec a)).natAbs == 3
  else []

def isQL (rlv : List ℤ) : Bool :=
  let w := (-pairList8 rlv cA1L, -pairList8 rlv cA2L)
  let t := pairList8 rlv gammaL
  let y := pairList8 rlv bAL
  isCol3L w && decide (t == 1 ∨ t == -1) && y == 1

def isUcL (rlv : List ℤ) : Bool :=
  let w := (-pairList8 rlv cA1L, -pairList8 rlv cA2L)
  let t := pairList8 rlv gammaL
  let y := pairList8 rlv bAL
  isCol3barL w && t == 0 && y == -4

def isEcL (rlv : List ℤ) : Bool :=
  let w := (-pairList8 rlv cA1L, -pairList8 rlv cA2L)
  let t := pairList8 rlv gammaL
  let y := pairList8 rlv bAL
  isCol1L w && t == 0 && y == 6

def isDcL (rlv : List ℤ) : Bool :=
  let w := (-pairList8 rlv cA1L, -pairList8 rlv cA2L)
  let t := pairList8 rlv gammaL
  let y := pairList8 rlv bAL
  isCol3barL w && t == 0 && y == 2

def isLL (rlv : List ℤ) : Bool :=
  let w := (-pairList8 rlv cA1L, -pairList8 rlv cA2L)
  let t := pairList8 rlv gammaL
  let y := pairList8 rlv bAL
  isCol1L w && decide (t == 1 ∨ t == -1) && y == -3

def isLbarL (rlv : List ℤ) : Bool :=
  let w := (-pairList8 rlv cA1L, -pairList8 rlv cA2L)
  let t := pairList8 rlv gammaL
  let y := pairList8 rlv bAL
  isCol1L w && decide (t == 1 ∨ t == -1) && y == 3

def isMatterL (rlv : List ℤ) : Bool := isQL rlv || isUcL rlv || isEcL rlv || isDcL rlv || isLL rlv
def isHiggsL (rlv : List ℤ) : Bool := isLL rlv || isLbarL rlv

def placesOfL (rlv : List ℤ) : List (Fin 5) :=
  let vals := (List.finRange 5).map fun a => pairList8 rlv (fiveCT a)
  if vals.any fun v => v.natAbs == 5 then
    (List.finRange 5).filter fun a => (pairList8 rlv (fiveCT a)).natAbs == 5
  else if vals.any fun v => v.natAbs == 4 then
    (List.finRange 5).filter fun a => (pairList8 rlv (fiveCT a)).natAbs == 4
  else if vals.any fun v => v.natAbs == 3 then
    (List.finRange 5).filter fun a => (pairList8 rlv (fiveCT a)).natAbs == 3
  else []

private lemma dual_vecs_eq :
    vecToList8 cA1 = cA1L ∧ vecToList8 cA2 = cA2L ∧ vecToList8 gamma = gammaL ∧
    vecToList8 bA = bAL ∧ (∀ a : Fin 5, vecToList8 (fiveCTVec a) = fiveCT a) := by
  refine ⟨rfl, rfl, rfl, rfl, fun a => by fin_cases a <;> rfl⟩

private lemma preds_eq (r : Vec8) :
    isQ r = isQL (vecToList8 r) ∧ isUc r = isUcL (vecToList8 r) ∧
    isEc r = isEcL (vecToList8 r) ∧ isDc r = isDcL (vecToList8 r) ∧
    isL r = isLL (vecToList8 r) ∧ isLbar r = isLbarL (vecToList8 r) ∧
    isMatter r = isMatterL (vecToList8 r) ∧ isHiggs r = isHiggsL (vecToList8 r) ∧
    placesOf r = placesOfL (vecToList8 r) := by
  have ⟨hc1, hc2, hgam, hbA, hfct⟩ := dual_vecs_eq
  have hcw : colWeight r = (-pairList8 (vecToList8 r) cA1L, -pairList8 (vecToList8 r) cA2L) := by
    simp [colWeight, pair_eq_pairList8, hc1, hc2]
  have ht3 : twoT3 r = pairList8 (vecToList8 r) gammaL := by simp [twoT3, pair_eq_pairList8, hgam]
  have h6y : sixY r = pairList8 (vecToList8 r) bAL := by simp [sixY, pair_eq_pairList8, hbA]
  have hfc : ∀ a : Fin 5, pair r (fiveCTVec a) = pairList8 (vecToList8 r) (fiveCT a) :=
    fun a => by rw [pair_eq_pairList8, hfct a]
  simp only [isQ, isQL, isUc, isUcL, isEc, isEcL, isDc, isDcL, isL, isLL, isLbar, isLbarL,
             isMatter, isMatterL, isHiggs, isHiggsL, placesOf, placesOfL, hcw, ht3, h6y, hfc]
  decide

def packList (v : List ℤ) : ℤ :=
  v.getD 0 0 + 64 * (v.getD 1 0 + 64 * (v.getD 2 0 + 64 * (v.getD 3 0 +
  64 * (v.getD 4 0 + 64 * (v.getD 5 0 + 64 * (v.getD 6 0 + 64 * v.getD 7 0))))))

def packVec (v : Vec8) : ℤ := packList (vecToList8 v)

private lemma rl_coords_bounded : ∀ r ∈ rl, ∀ i : Fin 8, -6 ≤ r i ∧ r i ≤ 6 := by
  have h : (rl.all fun r => (List.finRange 8).all fun i => decide (-6 ≤ r i ∧ r i ≤ 6)) = true := by
    decide +kernel
  intro r hr i
  exact decide_eq_true_iff.mp (List.all_eq_true.mp (List.all_eq_true.mp h r hr) i (List.mem_finRange i))

private lemma pack_sum_zero_iff (a b h : Vec8)
    (ha : ∀ i : Fin 8, -6 ≤ a i ∧ a i ≤ 6)
    (hb : ∀ i : Fin 8, -6 ≤ b i ∧ b i ≤ 6)
    (hh : ∀ i : Fin 8, -6 ≤ h i ∧ h i ≤ 6) :
    packVec a + packVec b + packVec h = 0 ↔ a + b + h = 0 := by
  constructor
  · intro hp
    have hua := vecToList8_getD a
    have hub := vecToList8_getD b
    have huh := vecToList8_getD h
    simp only [packVec, packList, hua.1, hua.2.1, hua.2.2.1, hua.2.2.2.1,
               hua.2.2.2.2.1, hua.2.2.2.2.2.1, hua.2.2.2.2.2.2.1, hua.2.2.2.2.2.2.2,
               hub.1, hub.2.1, hub.2.2.1, hub.2.2.2.1,
               hub.2.2.2.2.1, hub.2.2.2.2.2.1, hub.2.2.2.2.2.2.1, hub.2.2.2.2.2.2.2,
               huh.1, huh.2.1, huh.2.2.1, huh.2.2.2.1,
               huh.2.2.2.2.1, huh.2.2.2.2.2.1, huh.2.2.2.2.2.2.1, huh.2.2.2.2.2.2.2] at hp
    have ⟨ha0, hA0⟩ := ha 0; have ⟨hb0, hB0⟩ := hb 0; have ⟨hh0, hH0⟩ := hh 0
    have ⟨ha1, hA1⟩ := ha 1; have ⟨hb1, hB1⟩ := hb 1; have ⟨hh1, hH1⟩ := hh 1
    have ⟨ha2, hA2⟩ := ha 2; have ⟨hb2, hB2⟩ := hb 2; have ⟨hh2, hH2⟩ := hh 2
    have ⟨ha3, hA3⟩ := ha 3; have ⟨hb3, hB3⟩ := hb 3; have ⟨hh3, hH3⟩ := hh 3
    have ⟨ha4, hA4⟩ := ha 4; have ⟨hb4, hB4⟩ := hb 4; have ⟨hh4, hH4⟩ := hh 4
    have ⟨ha5, hA5⟩ := ha 5; have ⟨hb5, hB5⟩ := hb 5; have ⟨hh5, hH5⟩ := hh 5
    have ⟨ha6, hA6⟩ := ha 6; have ⟨hb6, hB6⟩ := hb 6; have ⟨hh6, hH6⟩ := hh 6
    have ⟨ha7, hA7⟩ := ha 7; have ⟨hb7, hB7⟩ := hb 7; have ⟨hh7, hH7⟩ := hh 7
    have c0 : a 0 + b 0 + h 0 = 0 := by omega
    have c1 : a 1 + b 1 + h 1 = 0 := by omega
    have c2 : a 2 + b 2 + h 2 = 0 := by omega
    have c3 : a 3 + b 3 + h 3 = 0 := by omega
    have c4 : a 4 + b 4 + h 4 = 0 := by omega
    have c5 : a 5 + b 5 + h 5 = 0 := by omega
    have c6 : a 6 + b 6 + h 6 = 0 := by omega
    have c7 : a 7 + b 7 + h 7 = 0 := by omega
    ext i; fin_cases i <;> assumption
  · intro hz
    have hv : ∀ i : Fin 8, a i + b i + h i = 0 := fun i => congrFun hz i
    have hua := vecToList8_getD a
    have hub := vecToList8_getD b
    have huh := vecToList8_getD h
    simp only [packVec, packList, hua.1, hua.2.1, hua.2.2.1, hua.2.2.2.1,
               hua.2.2.2.2.1, hua.2.2.2.2.2.1, hua.2.2.2.2.2.2.1, hua.2.2.2.2.2.2.2,
               hub.1, hub.2.1, hub.2.2.1, hub.2.2.2.1,
               hub.2.2.2.2.1, hub.2.2.2.2.2.1, hub.2.2.2.2.2.2.1, hub.2.2.2.2.2.2.2,
               huh.1, huh.2.1, huh.2.2.1, huh.2.2.2.1,
               huh.2.2.2.2.1, huh.2.2.2.2.2.1, huh.2.2.2.2.2.2.1, huh.2.2.2.2.2.2.2]
    have h0 := hv 0; have h1 := hv 1; have h2 := hv 2; have h3 := hv 3
    have h4 := hv 4; have h5 := hv 5; have h6 := hv 6; have h7 := hv 7
    omega

private lemma pack_inj_rl (a b : Vec8) (ha : a ∈ rl) (hb : b ∈ rl) :
    packVec a = packVec b ↔ a = b := by
  have ha_ := rl_coords_bounded a ha
  have hb_ := rl_coords_bounded b hb
  constructor
  · intro hp
    have hua := vecToList8_getD a
    have hub := vecToList8_getD b
    simp only [packVec, packList, hua.1, hua.2.1, hua.2.2.1, hua.2.2.2.1,
               hua.2.2.2.2.1, hua.2.2.2.2.2.1, hua.2.2.2.2.2.2.1, hua.2.2.2.2.2.2.2,
               hub.1, hub.2.1, hub.2.2.1, hub.2.2.2.1,
               hub.2.2.2.2.1, hub.2.2.2.2.2.1, hub.2.2.2.2.2.2.1, hub.2.2.2.2.2.2.2] at hp
    have ⟨ha0, hA0⟩ := ha_ 0; have ⟨hb0, hB0⟩ := hb_ 0
    have ⟨ha1, hA1⟩ := ha_ 1; have ⟨hb1, hB1⟩ := hb_ 1
    have ⟨ha2, hA2⟩ := ha_ 2; have ⟨hb2, hB2⟩ := hb_ 2
    have ⟨ha3, hA3⟩ := ha_ 3; have ⟨hb3, hB3⟩ := hb_ 3
    have ⟨ha4, hA4⟩ := ha_ 4; have ⟨hb4, hB4⟩ := hb_ 4
    have ⟨ha5, hA5⟩ := ha_ 5; have ⟨hb5, hB5⟩ := hb_ 5
    have ⟨ha6, hA6⟩ := ha_ 6; have ⟨hb6, hB6⟩ := hb_ 6
    have ⟨ha7, hA7⟩ := ha_ 7; have ⟨hb7, hB7⟩ := hb_ 7
    have c0 : a 0 = b 0 := by omega
    have c1 : a 1 = b 1 := by omega
    have c2 : a 2 = b 2 := by omega
    have c3 : a 3 = b 3 := by omega
    have c4 : a 4 = b 4 := by omega
    have c5 : a 5 = b 5 := by omega
    have c6 : a 6 = b 6 := by omega
    have c7 : a 7 = b 7 := by omega
    ext i; fin_cases i <;> assumption
  · intro heq; rw [heq]

theorem matter_higgs_partition :
    (rl.filter isMatter).length = 100 ∧
    (rl.filter isQ).length = 30 ∧
    (rl.filter isUc).length = 15 ∧
    (rl.filter isEc).length = 5 ∧
    (rl.filter isDc).length = 30 ∧
    (rl.filter isL).length = 20 ∧
    (rl.filter isLbar).length = 20 ∧
    (rl.filter isHiggs).length = 40 := by
  have hlist :
      let rlL := rl.map vecToList8
      (rlL.filter isMatterL).length = 100 ∧
      (rlL.filter isQL).length = 30 ∧
      (rlL.filter isUcL).length = 15 ∧
      (rlL.filter isEcL).length = 5 ∧
      (rlL.filter isDcL).length = 30 ∧
      (rlL.filter isLL).length = 20 ∧
      (rlL.filter isLbarL).length = 20 ∧
      (rlL.filter isHiggsL).length = 40 := by
    decide +kernel
  have hm : ∀ (p : Vec8 → Bool) (q : List ℤ → Bool), (∀ r, p r = q (vecToList8 r)) →
      (rl.filter p).length = ((rl.map vecToList8).filter q).length := by
    intro p q hpq
    rw [List.filter_map, List.length_map]
    congr 1; exact List.filter_congr fun r _ => hpq r
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [hm isMatter isMatterL fun r => (preds_eq r).2.2.2.2.2.2.1] using hlist.1
  · simpa [hm isQ isQL fun r => (preds_eq r).1] using hlist.2.1
  · simpa [hm isUc isUcL fun r => (preds_eq r).2.1] using hlist.2.2.1
  · simpa [hm isEc isEcL fun r => (preds_eq r).2.2.1] using hlist.2.2.2.1
  · simpa [hm isDc isDcL fun r => (preds_eq r).2.2.2.1] using hlist.2.2.2.2.1
  · simpa [hm isL isLL fun r => (preds_eq r).2.2.2.2.1] using hlist.2.2.2.2.2.1
  · simpa [hm isLbar isLbarL fun r => (preds_eq r).2.2.2.2.2.1] using hlist.2.2.2.2.2.2.1
  · simpa [hm isHiggs isHiggsL fun r => (preds_eq r).2.2.2.2.2.2.2.1] using hlist.2.2.2.2.2.2.2

def tagOf (v : List ℤ) : ℕ :=
  if isQL v then 0 else if isUcL v then 1 else if isEcL v then 2
  else if isDcL v then 3 else if isLL v then 4 else if isLbarL v then 5 else 6

def tagRoot (v : List ℤ) : ℤ × ℕ × List (Fin 5) :=
  (packList v, tagOf v, placesOfL v)

def countHiggsPairs (higgsT : List (ℤ × ℕ × List (Fin 5))) (as bs : List (ℤ × ℕ × List (Fin 5))) (kh : ℕ) : ℕ :=
  (as.map fun ta =>
    (bs.filter fun tb =>
      match higgsT.find? fun th => th.1 == -(ta.1 + tb.1) with
      | none => false
      | some th => th.2.1 == kh).length).sum

/-- Counts `(up = (Q, u^c, Lbar), down = (Q, d^c, L), lept = (e^c, L, L))` over matter roots. -/
def tripleStats : ℕ × ℕ × ℕ :=
  let matT := ((rl.map vecToList8).filter isMatterL).map tagRoot
  let higgsT := ((rl.map vecToList8).filter isHiggsL).map tagRoot
  let qT := matT.filter fun t => t.2.1 == 0
  let ucT := matT.filter fun t => t.2.1 == 1
  let ecT := matT.filter fun t => t.2.1 == 2
  let dcT := matT.filter fun t => t.2.1 == 3
  let lT := matT.filter fun t => t.2.1 == 4
  (countHiggsPairs higgsT qT ucT 5,
   countHiggsPairs higgsT qT dcT 4,
   countHiggsPairs higgsT ecT lT 4)

def validPlaceRuleTag (ta tb th : ℤ × ℕ × List (Fin 5)) : Bool :=
  let ka := ta.2.1; let pa := ta.2.2
  let kb := tb.2.1; let pb := tb.2.2
  let kh := th.2.1; let ph := th.2.2
  if ((ka == 0 && kb == 1) || (ka == 1 && kb == 0)) && kh == 5 then
    match pa, pb with
    | [p], [q] => p != q && (ph == if p < q then [p, q] else [q, p])
    | _, _ => false
  else if (((ka == 0 && kb == 3) || (ka == 3 && kb == 0)) && kh == 4) ||
          (((ka == 2 && kb == 4) || (ka == 4 && kb == 2)) && kh == 4) then
    let allP := pa ++ pb ++ ph
    pa.length + pb.length + ph.length == 5 && allP.Nodup
  else false

def validPlaceRule (a b h : List ℤ) : Bool :=
  validPlaceRuleTag (tagRoot a) (tagRoot b) (tagRoot h)

def placeRuleAllValid : Bool :=
  let matT := ((rl.map vecToList8).filter isMatterL).map tagRoot
  let higgsT := ((rl.map vecToList8).filter isHiggsL).map tagRoot
  matT.all fun ta => matT.all fun tb =>
    match higgsT.find? fun th => th.1 == -(ta.1 + tb.1) with
    | none => true
    | some th => validPlaceRuleTag ta tb th

def combinedMassCheck : Bool :=
  let matT := ((rl.map vecToList8).filter isMatterL).map tagRoot
  let higgsT := ((rl.map vecToList8).filter isHiggsL).map tagRoot
  let qT := matT.filter fun t => t.2.1 == 0
  let ucT := matT.filter fun t => t.2.1 == 1
  let ecT := matT.filter fun t => t.2.1 == 2
  let dcT := matT.filter fun t => t.2.1 == 3
  let lT := matT.filter fun t => t.2.1 == 4
  (countHiggsPairs higgsT qT ucT 5 == 120) &&
  (countHiggsPairs higgsT qT dcT 4 == 180) &&
  (countHiggsPairs higgsT ecT lT 4 == 60) &&
  (matT.all fun ta => matT.all fun tb =>
    match higgsT.find? fun th => th.1 == -(ta.1 + tb.1) with
    | none => true
    | some th => validPlaceRuleTag ta tb th)

theorem mass_triple_counts_and_place_rules :
    tripleStats = (120, 180, 60) ∧
    placeRuleAllValid = true := by
  have hchk : combinedMassCheck = true := by decide +kernel
  dsimp only [combinedMassCheck] at hchk
  simp only [Bool.and_eq_true, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
  refine ⟨?_, h4⟩
  dsimp only [tripleStats]
  rw [h1, h2, h3]

private lemma kinds_disjoint_on_rl :
    (let rlL := rl.map vecToList8
     rlL.all fun v =>
       (if isQL v then 1 else 0) + (if isUcL v then 1 else 0) + (if isEcL v then 1 else 0) +
       (if isDcL v then 1 else 0) + (if isLL v then 1 else 0) + (if isLbarL v then 1 else 0) ≤ 1) = true := by
  decide +kernel

theorem mass_triple_root_sum_exact :
    ∀ a ∈ rl, ∀ b ∈ rl, ∀ h ∈ rl,
      isMatter a = true → isMatter b = true → isHiggs h = true → a + b + h = 0 →
      (isQ a && isUc b && isLbar h || isUc a && isQ b && isLbar h ||
       isQ a && isDc b && isL h || isDc a && isQ b && isL h ||
       isEc a && isL b && isL h || isL a && isEc b && isL h) = true ∧
      validPlaceRule (vecToList8 a) (vecToList8 b) (vecToList8 h) = true := by
  intro a ha b hb h hh hma hmb hhg hsum
  have hpk : packVec a + packVec b + packVec h = 0 :=
    (pack_sum_zero_iff a b h (rl_coords_bounded a ha) (rl_coords_bounded b hb) (rl_coords_bounded h hh)).2 hsum
  have hal : vecToList8 a ∈ (rl.map vecToList8).filter isMatterL :=
    List.mem_filter.mpr ⟨List.mem_map.mpr ⟨a, ha, rfl⟩, by rw [← (preds_eq a).2.2.2.2.2.2.1]; exact hma⟩
  have hbl : vecToList8 b ∈ (rl.map vecToList8).filter isMatterL :=
    List.mem_filter.mpr ⟨List.mem_map.mpr ⟨b, hb, rfl⟩, by rw [← (preds_eq b).2.2.2.2.2.2.1]; exact hmb⟩
  have hhl : vecToList8 h ∈ (rl.map vecToList8).filter isHiggsL :=
    List.mem_filter.mpr ⟨List.mem_map.mpr ⟨h, hh, rfl⟩, by rw [← (preds_eq h).2.2.2.2.2.2.2.1]; exact hhg⟩
  have hrll : ∀ u v : List ℤ,
      u ∈ rl.map vecToList8 → v ∈ rl.map vecToList8 → packList u = packList v → u = v := by
    intro u v hu hv hpq
    rcases List.mem_map.mp hu with ⟨u', hu', rfl⟩
    rcases List.mem_map.mp hv with ⟨v', hv', rfl⟩
    exact congrArg vecToList8 ((pack_inj_rl u' v' hu' hv').1 hpq)
  have hall_pairs := mass_triple_counts_and_place_rules.2
  dsimp only [placeRuleAllValid] at hall_pairs
  have halT : tagRoot (vecToList8 a) ∈ ((rl.map vecToList8).filter isMatterL).map tagRoot :=
    List.mem_map.mpr ⟨vecToList8 a, hal, rfl⟩
  have hblT : tagRoot (vecToList8 b) ∈ ((rl.map vecToList8).filter isMatterL).map tagRoot :=
    List.mem_map.mpr ⟨vecToList8 b, hbl, rfl⟩
  have hmatch := List.all_eq_true.mp (List.all_eq_true.mp hall_pairs _ halT) _ hblT
  have hpkL : packList (vecToList8 h) = -(packList (vecToList8 a) + packList (vecToList8 b)) := by
    have : packList (vecToList8 a) + packList (vecToList8 b) + packList (vecToList8 h) = 0 := hpk
    omega
  have hhlT : tagRoot (vecToList8 h) ∈ ((rl.map vecToList8).filter isHiggsL).map tagRoot :=
    List.mem_map.mpr ⟨vecToList8 h, hhl, rfl⟩
  have hex : ∃ th ∈ ((rl.map vecToList8).filter isHiggsL).map tagRoot,
      th.1 == -((tagRoot (vecToList8 a)).1 + (tagRoot (vecToList8 b)).1) :=
    ⟨tagRoot (vecToList8 h), hhlT, beq_iff_eq.mpr hpkL⟩
  cases hfind : (((rl.map vecToList8).filter isHiggsL).map tagRoot).find?
      (fun th => th.1 == -((tagRoot (vecToList8 a)).1 + (tagRoot (vecToList8 b)).1)) with
  | none =>
    exfalso
    rcases hex with ⟨th, hmem, hbeq⟩
    exact (List.find?_eq_none.mp hfind th hmem) hbeq
  | some th =>
    have hthmem : th ∈ (((rl.map vecToList8).filter isHiggsL).map tagRoot) :=
      List.mem_of_find?_eq_some hfind
    rcases List.mem_map.mp hthmem with ⟨hl, hlmem, rfl⟩
    have hlpk0 : ((tagRoot hl).1 == -((tagRoot (vecToList8 a)).1 + (tagRoot (vecToList8 b)).1)) = true :=
      List.find?_some (p := fun th : ℤ × ℕ × List (Fin 5) => th.1 == -((tagRoot (vecToList8 a)).1 + (tagRoot (vecToList8 b)).1)) hfind
    have hlpk : packList hl = -(packList (vecToList8 a) + packList (vecToList8 b)) :=
      beq_iff_eq.mp hlpk0
    have hleq : hl = vecToList8 h := hrll hl (vecToList8 h)
      (List.mem_filter.mp hlmem).1 (List.mem_filter.mp hhl).1 (by rw [hlpk, hpkL])
    rw [hfind, hleq] at hmatch
    refine ⟨?_, hmatch⟩
    have hdisj : ∀ v ∈ rl,
        (if isQL (vecToList8 v) then 1 else 0) + (if isUcL (vecToList8 v) then 1 else 0) +
        (if isEcL (vecToList8 v) then 1 else 0) + (if isDcL (vecToList8 v) then 1 else 0) +
        (if isLL (vecToList8 v) then 1 else 0) + (if isLbarL (vecToList8 v) then 1 else 0) ≤ 1 := by
      intro v hv
      have hvL : vecToList8 v ∈ rl.map vecToList8 := List.mem_map.mpr ⟨v, hv, rfl⟩
      exact decide_eq_true_iff.mp (List.all_eq_true.mp kinds_disjoint_on_rl _ hvL)
    have hka : ∀ v ∈ rl,
        (tagOf (vecToList8 v) == 0) = isQL (vecToList8 v) ∧
        (tagOf (vecToList8 v) == 1) = isUcL (vecToList8 v) ∧
        (tagOf (vecToList8 v) == 2) = isEcL (vecToList8 v) ∧
        (tagOf (vecToList8 v) == 3) = isDcL (vecToList8 v) ∧
        (tagOf (vecToList8 v) == 4) = isLL (vecToList8 v) ∧
        (tagOf (vecToList8 v) == 5) = isLbarL (vecToList8 v) := by
      intro v hv
      have hd := hdisj v hv
      dsimp only [tagOf]
      cases hq : isQL (vecToList8 v) <;> cases huc : isUcL (vecToList8 v) <;>
      cases hec : isEcL (vecToList8 v) <;> cases hdc : isDcL (vecToList8 v) <;>
      cases hl1 : isLL (vecToList8 v) <;> cases hlb : isLbarL (vecToList8 v) <;>
      simp_all <;> omega
    have hpred := hmatch
    dsimp only [validPlaceRuleTag, tagRoot] at hpred
    have ta_ := hka a ha; have tb_ := hka b hb; have th_ := hka h hh
    have pa := preds_eq a; have pb := preds_eq b; have ph := preds_eq h
    simp only [ta_.1, ta_.2.1, ta_.2.2.1, ta_.2.2.2.1, ta_.2.2.2.2.1,
               tb_.1, tb_.2.1, tb_.2.2.1, tb_.2.2.2.1, tb_.2.2.2.2.1,
               th_.2.2.2.2.1, th_.2.2.2.2.2,
               ← pa.1, ← pa.2.1, ← pa.2.2.1, ← pa.2.2.2.1, ← pa.2.2.2.2.1,
               ← pb.1, ← pb.2.1, ← pb.2.2.1, ← pb.2.2.2.1, ← pb.2.2.2.2.1,
               ← ph.2.2.2.2.1, ← ph.2.2.2.2.2.1] at hpred
    split_ifs at hpred with h1 h2
    · have h1' := Bool.and_eq_true _ _ |>.mp h1
      rcases Bool.or_eq_true _ _ |>.mp h1'.1 with h1a | h1b
      · simp [h1a, h1'.2]
      · simp [h1b, h1'.2]
    · rcases Bool.or_eq_true _ _ |>.mp h2 with h2a | h2b
      · have h2' := Bool.and_eq_true _ _ |>.mp h2a
        rcases Bool.or_eq_true _ _ |>.mp h2'.1 with ha | hb
        · simp [ha, h2'.2]
        · simp [hb, h2'.2]
      · have h2' := Bool.and_eq_true _ _ |>.mp h2b
        rcases Bool.or_eq_true _ _ |>.mp h2'.1 with ha | hb
        · simp [ha, h2'.2]
        · simp [hb, h2'.2]

#print axioms matter_higgs_partition
#print axioms mass_triple_counts_and_place_rules
#print axioms mass_triple_root_sum_exact

end Physics.Matter.TheMassGraphRule
