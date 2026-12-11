import Mathlib
import Physics.Particles.ThreeAndFamilies
import Physics.Tick.TickIsThreeClocks

/-!
# Three places are anomaly-free

**Records:** CRY-1143
**Shows:**
- `matter_in_subset_count`: for every subset `S` of `k : ℕ` places (`S ⊆ Finset.univ : Finset (Fin 5)`), the matter roots supported inside `S` (`placesOf r ⊆ S`) number `10 * k + 5 * k * (k - 1) / 2` (i.e. `0, 10, 25, 45, 70, 100` for `k = 0..5`).
- `anomaly_sums_as_fn_of_k`: for every subset `S` of size `k` (`k ∈ 0..5`), the six anomaly sums equal the exact rational functions of `k`: `SU(3)^3 = k * (k - 3) / 2`, `SU(3)^2 Y = k * (k - 3) / 6`, `SU(2)^2 Y = -k * (k - 3) / 4`, `Y^3 = -5 * k * (k - 3) / 72`, `∑ Y = 0`, `doublets = k * (k + 5) / 2` (even iff `k ∈ {0,.
- `anomaly_free_iff_three`: for any non-empty subset `S` of places (`1 ≤ S.card ≤ 5`), all six anomaly sums vanish **if and only if** `S.card = 3` (over `0..5`, iff `S.card = 0 ∨ S.card = 3`).
- `ten_triples_content`: every one of the `10` triples `T` (`T.card = 3`) is anomaly-free and carries `Q: 18, u^c: 9, d^c: 9, L: 6, e^c: 3` (`45` roots).
- `gen_q_anomaly_free`: all `30` single-place generations `Gen_q` (ten at `q ∈ T`, five-bar on `T \ {q}`) have `15` roots (`6 Q + 3 u^c + 3 d^c + 2 L + 1 e^c`) and all six anomaly sums equal to `0`.
**Does not show:**
- `E8Storeys.E8`, `ThreeAndFamilies.rl`, Reading A charges (`cA1`, `cA2`, `gamma`, `bA`) and `fiveCT` (same definitions as `earlier stage/PlacesTensAndFives`, kept standalone because `earlier stage` has no prebuilt `.olean`).
- Six anomaly sums on a multiset `S` of roots (`SU(3)^3`, `SU(3)^2 Y`, `SU(2)^2 Y`, `Y^3`, `∑ Y`, `doublets mod 2`).
- Why matter is confined to a set of places (all `5` places give the anomalous `100`).
- Outward reflection order only (`W`).
**Rests on:** none (mathematics only)
-/

namespace Physics.Particles.ThreePlacesAreAnomalyFree

open Physics.E8.Storeys
open Physics.E8.Roof (pair)
open Physics.Particles.ThreeAndFamilies (rl)

set_option maxHeartbeats 4000000

def fiveCT : Fin 5 → Fin 8 → ℤ
  | 0 => ![3, 6, 8, 10, 10, 6, 3, 1]
  | 1 => ![-2, -4, -7, -10, -10, -9, -7, -4]
  | 2 => ![-2, -4, -2, -5, -5, -4, -2, 1]
  | 3 => ![-2, 1, -2, 0, 0, 1, 3, 1]
  | 4 => ![3, 1, 3, 5, 5, 6, 3, 1]

def cA1 : Fin 8 → ℤ := ![-1, -1, -2, -2, -1, -1, -1, 0]
def cA2 : Fin 8 → ℤ := ![-1, -1, -1, -2, -2, -1, -1, -1]
def gamma : Fin 8 → ℤ := ![-1, -2, -2, -3, -2, -2, -1, -1]
def bA : Fin 8 → ℤ := ![-3, -6, -8, -15, -10, -6, -3, -1]

def colWeight (r : Fin 8 → ℤ) : ℤ × ℤ := (-pair r cA1, -pair r cA2)
def isCol3 (r : Fin 8 → ℤ) : Bool :=
  let w := colWeight r; w == (1, 0) || w == (-1, 1) || w == (0, -1)
def isCol3bar (r : Fin 8 → ℤ) : Bool :=
  let w := colWeight r; w == (0, 1) || w == (1, -1) || w == (-1, 0)
def isCol1 (r : Fin 8 → ℤ) : Bool := colWeight r == (0, 0)
def twoT3 (r : Fin 8 → ℤ) : ℤ := pair r gamma
def sixY (r : Fin 8 → ℤ) : ℤ := pair r bA

def isQ (r : Fin 8 → ℤ) : Bool := isCol3 r && decide (twoT3 r == 1 ∨ twoT3 r == -1) && sixY r == 1
def isUc (r : Fin 8 → ℤ) : Bool := isCol3bar r && twoT3 r == 0 && sixY r == -4
def isEc (r : Fin 8 → ℤ) : Bool := isCol1 r && twoT3 r == 0 && sixY r == 6
def isDc (r : Fin 8 → ℤ) : Bool := isCol3bar r && twoT3 r == 0 && sixY r == 2
def isL (r : Fin 8 → ℤ) : Bool := isCol1 r && decide (twoT3 r == 1 ∨ twoT3 r == -1) && sixY r == -3
def isTen (r : Fin 8 → ℤ) : Bool := isQ r || isUc r || isEc r
def isFiveBar (r : Fin 8 → ℤ) : Bool := isDc r || isL r
def isMatter (r : Fin 8 → ℤ) : Bool := isTen r || isFiveBar r

def yp5 (r : Fin 8 → ℤ) (a : Fin 5) : ℤ := pair r (fiveCT a)
def placesOf (r : Fin 8 → ℤ) : List (Fin 5) :=
  let vals := (List.finRange 5).map (yp5 r)
  if vals.any fun v => v.natAbs == 5 then (List.finRange 5).filter fun a => (yp5 r a).natAbs == 5
  else if vals.any fun v => v.natAbs == 4 then (List.finRange 5).filter fun a => (yp5 r a).natAbs == 4
  else if vals.any fun v => v.natAbs == 3 then (List.finRange 5).filter fun a => (yp5 r a).natAbs == 3
  else []

/-- Scaled integer anomaly sums on a root list `L` (exact integer forms):
`x = ⟨r, cA1⟩ + 2⟨r, cA2⟩`, `y6 = 6 Y`, `t = ⟨r, gamma⟩`.
* `sum6_su3_3 = 6 * SU(3)^3 = ∑ (-x^3)`
* `sum36_su3_2_Y = 36 * SU(3)^2 Y = ∑ y6 * x^2`
* `sum12_su2_2_Y = 12 * SU(2)^2 Y = ∑ y6 * t^2`
* `sum216_Y3 = 216 * Y^3 = ∑ y6^3`
* `sum6_Y = 6 * ∑ Y = ∑ y6`
* `two_doublets = 2 * (#doublets) = ∑ t^2` (even doublet count iff `two_doublets % 4 = 0`). -/
def xCol (r : Fin 8 → ℤ) : ℤ := pair r cA1 + 2 * pair r cA2

def su3_3_x6 (L : List (Fin 8 → ℤ)) : ℤ := (L.map fun r => -(xCol r) ^ 3).sum
def su3_2_Y_x36 (L : List (Fin 8 → ℤ)) : ℤ := (L.map fun r => sixY r * (xCol r) ^ 2).sum
def su2_2_Y_x12 (L : List (Fin 8 → ℤ)) : ℤ := (L.map fun r => sixY r * (twoT3 r) ^ 2).sum
def Y3_x216 (L : List (Fin 8 → ℤ)) : ℤ := (L.map fun r => (sixY r) ^ 3).sum
def sumY_x6 (L : List (Fin 8 → ℤ)) : ℤ := (L.map sixY).sum
def doublets_x2 (L : List (Fin 8 → ℤ)) : ℤ := (L.map fun r => (twoT3 r) ^ 2).sum

def matterInMask (mask : Fin 32) : List (Fin 8 → ℤ) :=
  rl.filter fun r => isMatter r && (placesOf r).all fun a => (mask.1 >>> a.1) % 2 == 1

def maskCard (mask : Fin 32) : ℕ :=
  (List.finRange 5).countP fun a => (mask.1 >>> a.1) % 2 == 1

/-- Check all 32 subsets (`Fin 32` bitmasks) against the exact integer `k`-formulas. -/
private def checkAllMasks : Bool :=
  (List.finRange 32).all fun mask =>
    let L := matterInMask mask
    let k : ℤ := (maskCard mask : ℤ)
    L.length == (10 * maskCard mask + 5 * maskCard mask * (maskCard mask - 1) / 2) &&
    su3_3_x6 L == 3 * k * (k - 3) &&
    su3_2_Y_x36 L == 6 * k * (k - 3) &&
    su2_2_Y_x12 L == -3 * k * (k - 3) &&
    Y3_x216 L == -15 * k * (k - 3) &&
    sumY_x6 L == 0 &&
    doublets_x2 L == k * (k + 5)

private lemma all_masks_ok : checkAllMasks = true := by decide +kernel

theorem matter_in_subset_count (mask : Fin 32) :
    (matterInMask mask).length = 10 * maskCard mask + 5 * maskCard mask * (maskCard mask - 1) / 2 := by
  have h := List.all_eq_true.mp all_masks_ok mask (List.mem_finRange mask)
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1.1.1.1

theorem anomaly_sums_as_fn_of_k (mask : Fin 32) :
    let L := matterInMask mask
    let k : ℤ := (maskCard mask : ℤ)
    (su3_3_x6 L : ℚ) / 6 = (k : ℚ) * (k - 3) / 2 ∧
    (su3_2_Y_x36 L : ℚ) / 36 = (k : ℚ) * (k - 3) / 6 ∧
    (su2_2_Y_x12 L : ℚ) / 12 = -(k : ℚ) * (k - 3) / 4 ∧
    (Y3_x216 L : ℚ) / 216 = -5 * (k : ℚ) * (k - 3) / 72 ∧
    (sumY_x6 L : ℚ) / 6 = 0 ∧
    doublets_x2 L = k * (k + 5) := by
  have h := List.all_eq_true.mp all_masks_ok mask (List.mem_finRange mask)
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  refine ⟨?_, ?_, ?_, ?_, ?_, h.2⟩
  · rw [h.1.1.1.1.1.2]; push_cast; ring
  · rw [h.1.1.1.1.2]; push_cast; ring
  · rw [h.1.1.1.2]; push_cast; ring
  · rw [h.1.1.2]; push_cast; ring
  · rw [h.1.2]; norm_num

def isAnomalyFree (L : List (Fin 8 → ℤ)) : Bool :=
  su3_3_x6 L == 0 && su3_2_Y_x36 L == 0 && su2_2_Y_x12 L == 0 &&
  Y3_x216 L == 0 && sumY_x6 L == 0 && doublets_x2 L % 4 == 0

theorem anomaly_free_iff_three (mask : Fin 32) (hne : 1 ≤ maskCard mask) :
    isAnomalyFree (matterInMask mask) = true ↔ maskCard mask = 3 := by
  have h : (List.finRange 32).all (fun m =>
      (maskCard m < 1) || (isAnomalyFree (matterInMask m) == (maskCard m == 3))) = true := by
    decide +kernel
  have hm := List.all_eq_true.mp h mask (List.mem_finRange mask)
  simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hm
  rcases hm with hlt | heq
  · omega
  · rw [heq]; simp

theorem ten_triples_content :
    ((List.finRange 32).filter fun m => maskCard m == 3).length = 10 ∧
    ((List.finRange 32).all fun m => !(maskCard m == 3) || (
      let L := matterInMask m
      isAnomalyFree L &&
      (L.filter isQ).length == 18 &&
      (L.filter isUc).length == 9 &&
      (L.filter isDc).length == 9 &&
      (L.filter isL).length == 6 &&
      (L.filter isEc).length == 3 &&
      L.length == 45)) = true := by
  refine ⟨by decide, by decide +kernel⟩

def genQ (mask : Fin 32) (q : Fin 5) : List (Fin 8 → ℤ) :=
  let pairMask : Fin 32 := ⟨mask.1 ^^^ (1 <<< q.1), by revert mask q; decide⟩
  rl.filter fun r =>
    isMatter r &&
    ((placesOf r == [q]) || (isFiveBar r && (placesOf r).all fun a => (pairMask.1 >>> a.1) % 2 == 1))

private def checkGenQ : Bool :=
  (List.finRange 32).all fun m =>
    !(maskCard m == 3) || ((List.finRange 5).all fun q =>
      !((m.1 >>> q.1) % 2 == 1) || (
        let G := genQ m q
        isAnomalyFree G &&
        (G.filter isQ).length == 6 &&
        (G.filter isUc).length == 3 &&
        (G.filter isDc).length == 3 &&
        (G.filter isL).length == 2 &&
        (G.filter isEc).length == 1 &&
        G.length == 15))

theorem gen_q_anomaly_free :
    ((List.finRange 32).flatMap fun m =>
      if maskCard m == 3 then
        (List.finRange 5).filter fun q => (m.1 >>> q.1) % 2 == 1
      else []).length = 30 ∧
    checkGenQ = true := by
  refine ⟨by decide, by decide +kernel⟩

#print axioms matter_in_subset_count
#print axioms anomaly_sums_as_fn_of_k
#print axioms anomaly_free_iff_three
#print axioms ten_triples_content
#print axioms gen_q_anomaly_free

end Physics.Particles.ThreePlacesAreAnomalyFree
