import Mathlib
import Physics.Matter.TheFrameUnderTheCharges
import Physics.Tick.TheLadderOfFour
import Physics.SpaceTime.TimeAndThePairings
import Physics.Matter.ABodyGivesOffAFrame

/-!
# A generation is a direction (`AGenerationIsADirection`)

**Records:** CRY-1841
**Shows:**
- `eight_spatial_directions`: on the `128` ladder roots (`isOddN6`), `spatial (frame4 v)` takes exactly `8` distinct values, `16` roots on each: the `4` cyclic turns `posDir 0..3` of `(-6, -2, 2, 6)` and their `4` negatives.
- `spatial norm five`: every one of the `8` spatial directions `s` satisfies `ABodyGivesOffAFrame.pair s s = 80` and `pairE 12 (linkComb s) (linkComb s) = 80` (i.e. `(s / 4)^2 = 5`), and `pairE 12 (linkComb s) wVec = 0`.
- **DEEP (`disphenoid_geometry`)**: in `TimeAndThePairings`'s orthogonal basis `(xVec, yVec, zVec)` of `E12`, the four positive generation vectors `g_k = linkComb (posDir k)` are:
- `g_0 = 2 • (-2 • xVec - yVec)`,
- `g_1 = 2 • (yVec + 2 • zVec)`,
**Does not show:**
- Tick's-frame labels (`C4'` gives spatial part `0` for every root, `CRY-1737`);
- Which of `posDir` vs `-posDir` is particle vs antiparticle (conventional orientation);
- Other orders of the nine reflections.
**Rests on:** none (mathematics only)
-/

namespace Physics.Matter.AGenerationIsADirection

open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Stack.TheStoreysWeylGroups (Vec8)
open Physics.Tick.TheSquareOfTheCopies (f08 f18 f28 f38)
open Physics.Tick.TheLadderOfFour (isOddN6)
open Physics.SpaceTime.TurningGenerationsTurnsLinks (frame4)
open Physics.Matter.ABodyGivesOffAFrame (ownTime)
open Physics.Matter.TheFrameUnderTheCharges
  (spatial tOf frame4_eq ownTime_shifted)
open Physics.Particles.E10126AndE11E12GravityLine (pairE)
open Physics.SpaceTime.TimeAndThePairings
  (wVec xVec yVec zVec linkComb pairE_linkComb wVec_eq_comb xVec_eq_comb yVec_eq_comb zVec_eq_comb)

set_option maxHeartbeats 8000000

abbrev Sp4 := ℤ × ℤ × ℤ × ℤ

def spatOf (v : Vec8) : Sp4 :=
  let t := tOf v
  (4 * f08 v - t, 4 * f18 v - t, 4 * f28 v - t, 4 * f38 v - t)

def sp4ToFn (s : Sp4) : Fin 4 → ℤ
  | 0 => s.1
  | 1 => s.2.1
  | 2 => s.2.2.1
  | 3 => s.2.2.2

lemma sp4ToFn_spatOf (v : Vec8) : sp4ToFn (spatOf v) = spatial (frame4 v) := by
  unfold Physics.Matter.TheFrameUnderTheCharges.spatial
  rw [frame4_eq, ownTime_shifted]
  ext i
  fin_cases i <;> simp [sp4ToFn, spatOf, Physics.Matter.TheFrameUnderTheCharges.shifted] <;> ring

def posDir : Fin 4 → Fin 4 → ℤ
  | 0 => ![-6, -2,  2,  6]
  | 1 => ![ 6, -6, -2,  2]
  | 2 => ![ 2,  6, -6, -2]
  | 3 => ![-2,  2,  6, -6]

def dir8List : List Sp4 :=
  [ (-6, -2,  2,  6), ( 6, -6, -2,  2), ( 2,  6, -6, -2), (-2,  2,  6, -6),
    ( 6,  2, -2, -6), (-6,  6,  2, -2), (-2, -6,  6,  2), ( 2, -2, -6,  6) ]

def dir8Fn : Fin 8 → Fin 4 → ℤ
  | 0 => posDir 0
  | 1 => posDir 1
  | 2 => posDir 2
  | 3 => posDir 3
  | 4 => -posDir 0
  | 5 => -posDir 1
  | 6 => -posDir 2
  | 7 => -posDir 3

private def ladderRoots : List Vec8 := rl.filter isOddN6

private lemma eight_dirs_check_fast :
    dir8List.length = 8 ∧
    dir8List.Nodup ∧
    (dir8List.map fun d => (ladderRoots.filter fun v => decide (spatOf v = d)).length) =
      [16, 16, 16, 16, 16, 16, 16, 16] ∧
    (ladderRoots.all fun v => decide (spatOf v ∈ dir8List)) = true := by
  decide +kernel

private lemma dir8_match_fn (k : Fin 8) : sp4ToFn (dir8List.get ⟨k.1, by fin_cases k <;> decide⟩) = dir8Fn k := by
  fin_cases k <;> ext i <;> fin_cases i <;> rfl

private lemma sp4ToFn_inj {a b : Sp4} (h : sp4ToFn a = sp4ToFn b) : a = b := by
  rcases a with ⟨a0, a1, a2, a3⟩
  rcases b with ⟨b0, b1, b2, b3⟩
  have h0 := congrFun h 0; have h1 := congrFun h 1
  have h2 := congrFun h 2; have h3 := congrFun h 3
  simp [sp4ToFn] at h0 h1 h2 h3
  simp [h0, h1, h2, h3]

private lemma count_each_dir_fast :
    (ladderRoots.filter fun v => decide (spatOf v = (-6, -2, 2, 6))).length = 16 ∧
    (ladderRoots.filter fun v => decide (spatOf v = (6, -6, -2, 2))).length = 16 ∧
    (ladderRoots.filter fun v => decide (spatOf v = (2, 6, -6, -2))).length = 16 ∧
    (ladderRoots.filter fun v => decide (spatOf v = (-2, 2, 6, -6))).length = 16 ∧
    (ladderRoots.filter fun v => decide (spatOf v = (6, 2, -2, -6))).length = 16 ∧
    (ladderRoots.filter fun v => decide (spatOf v = (-6, 6, 2, -2))).length = 16 ∧
    (ladderRoots.filter fun v => decide (spatOf v = (-2, -6, 6, 2))).length = 16 ∧
    (ladderRoots.filter fun v => decide (spatOf v = (2, -2, -6, 6))).length = 16 := by
  decide +kernel

/-- **1. Exactly 8 spatial directions on the 128 ladder roots, 16 roots each.** -/
theorem eight_spatial_directions :
    (∀ v ∈ rl, isOddN6 v = true → ∃ k : Fin 8, spatial (frame4 v) = dir8Fn k) ∧
    (∀ k : Fin 8, (ladderRoots.filter fun v => decide (spatial (frame4 v) = dir8Fn k)).length = 16) ∧
    (∀ j k : Fin 8, j ≠ k → dir8Fn j ≠ dir8Fn k) := by
  refine ⟨fun v hv hodd => ?_, fun k => ?_, fun j k hjk h => ?_⟩
  · have hm := of_decide_eq_true
      (List.all_eq_true.1 eight_dirs_check_fast.2.2.2 v (List.mem_filter.2 ⟨hv, hodd⟩))
    obtain ⟨idx, hidx⟩ := List.get_of_mem hm
    have hlt : idx.1 < 8 := by rw [← eight_dirs_check_fast.1]; exact idx.2
    refine ⟨⟨idx.1, hlt⟩, ?_⟩
    rw [← sp4ToFn_spatOf v, ← hidx, dir8_match_fn ⟨idx.1, hlt⟩]
  · have hpred : ∀ d : Sp4, sp4ToFn d = dir8Fn k →
        (ladderRoots.filter fun v => decide (spatial (frame4 v) = dir8Fn k)) =
        (ladderRoots.filter fun v => decide (spatOf v = d)) := by
      intro d hd
      congr 1; funext v
      apply decide_eq_decide.2
      rw [← sp4ToFn_spatOf v, ← hd]
      exact ⟨sp4ToFn_inj, congrArg sp4ToFn⟩
    fin_cases k
    · rw [hpred (-6, -2, 2, 6) (dir8_match_fn 0)]; exact count_each_dir_fast.1
    · rw [hpred (6, -6, -2, 2) (dir8_match_fn 1)]; exact count_each_dir_fast.2.1
    · rw [hpred (2, 6, -6, -2) (dir8_match_fn 2)]; exact count_each_dir_fast.2.2.1
    · rw [hpred (-2, 2, 6, -6) (dir8_match_fn 3)]; exact count_each_dir_fast.2.2.2.1
    · rw [hpred (6, 2, -2, -6) (dir8_match_fn 4)]; exact count_each_dir_fast.2.2.2.2.1
    · rw [hpred (-6, 6, 2, -2) (dir8_match_fn 5)]; exact count_each_dir_fast.2.2.2.2.2.1
    · rw [hpred (-2, -6, 6, 2) (dir8_match_fn 6)]; exact count_each_dir_fast.2.2.2.2.2.2.1
    · rw [hpred (2, -2, -6, 6) (dir8_match_fn 7)]; exact count_each_dir_fast.2.2.2.2.2.2.2
  · fin_cases j <;> fin_cases k <;> first
      | exact absurd rfl hjk
      | (have h0 := congrFun h 0; have h1 := congrFun h 1;
         simp [dir8Fn, posDir] at h0 h1)

/-- **2. Every spatial direction has squared length 80 (`(s/4)^2 = 5`) and is orthogonal to `wVec`.** -/
theorem spatial_norm_five (k : Fin 8) :
    Physics.Matter.ABodyGivesOffAFrame.pair (dir8Fn k) (dir8Fn k) = 80 ∧
    pairE 12 (linkComb (dir8Fn k)) (linkComb (dir8Fn k)) = 80 ∧
    pairE 12 (linkComb (dir8Fn k)) wVec = 0 := by
  rw [wVec_eq_comb, pairE_linkComb, pairE_linkComb]
  fin_cases k <;> simp [Physics.Matter.ABodyGivesOffAFrame.pair, dir8Fn, posDir, Fin.sum_univ_four]

/-- **3 (DEEP): The four positive generation directions in the `(xVec, yVec, zVec)` basis of `E12`
    form a tetragonal disphenoid (not a regular tetrahedron).** -/
theorem disphenoid_geometry :
    linkComb (posDir 0) = (2 : ℤ) • ((-2 : ℤ) • xVec - yVec) ∧
    linkComb (posDir 1) = (2 : ℤ) • (yVec + (2 : ℤ) • zVec) ∧
    linkComb (posDir 2) = (2 : ℤ) • ((2 : ℤ) • xVec - yVec) ∧
    linkComb (posDir 3) = (2 : ℤ) • (yVec - (2 : ℤ) • zVec) ∧
    (∑ k : Fin 4, linkComb (posDir k)) = 0 ∧
    (∀ k : Fin 4, pairE 12 (linkComb (posDir k)) (linkComb (posDir k)) = 80) ∧
    (∀ k : Fin 4, pairE 12 (linkComb (posDir k)) (linkComb (posDir (k + 1))) = -16) ∧
    (∀ k : Fin 4, pairE 12 (linkComb (posDir k)) (linkComb (posDir (k + 2))) = -48) ∧
    pairE 12 (linkComb (posDir 0)) (linkComb (posDir 1)) ≠
      pairE 12 (linkComb (posDir 0)) (linkComb (posDir 2)) := by
  have hx : linkComb (posDir 0) = (2 : ℤ) • ((-2 : ℤ) • xVec - yVec) := by
    rw [xVec_eq_comb, yVec_eq_comb]
    ext j; simp [linkComb, posDir, Fin.sum_univ_four]; ring
  have hy : linkComb (posDir 1) = (2 : ℤ) • (yVec + (2 : ℤ) • zVec) := by
    rw [yVec_eq_comb, zVec_eq_comb]
    ext j; simp [linkComb, posDir, Fin.sum_univ_four]; ring
  have hz : linkComb (posDir 2) = (2 : ℤ) • ((2 : ℤ) • xVec - yVec) := by
    rw [xVec_eq_comb, yVec_eq_comb]
    ext j; simp [linkComb, posDir, Fin.sum_univ_four]; ring
  have hw : linkComb (posDir 3) = (2 : ℤ) • (yVec - (2 : ℤ) • zVec) := by
    rw [yVec_eq_comb, zVec_eq_comb]
    ext j; simp [linkComb, posDir, Fin.sum_univ_four]; ring
  have hsum : (∑ k : Fin 4, linkComb (posDir k)) = 0 := by
    rw [Fin.sum_univ_four, hx, hy, hz, hw]
    ext j; simp; ring
  have hdiag : ∀ k : Fin 4, pairE 12 (linkComb (posDir k)) (linkComb (posDir k)) = 80 := by
    intro k; fin_cases k <;> rw [pairE_linkComb] <;> simp [posDir, Fin.sum_univ_four]
  have hadj : ∀ k : Fin 4, pairE 12 (linkComb (posDir k)) (linkComb (posDir (k + 1))) = -16 := by
    intro k; fin_cases k <;> rw [pairE_linkComb] <;> simp [posDir, Fin.sum_univ_four]
  have hopp : ∀ k : Fin 4, pairE 12 (linkComb (posDir k)) (linkComb (posDir (k + 2))) = -48 := by
    intro k; fin_cases k <;> rw [pairE_linkComb] <;> simp [posDir, Fin.sum_univ_four]
  have hneq : pairE 12 (linkComb (posDir 0)) (linkComb (posDir 1)) ≠
      pairE 12 (linkComb (posDir 0)) (linkComb (posDir 2)) := by
    have h01 : pairE 12 (linkComb (posDir 0)) (linkComb (posDir 1)) = -16 := by simpa using hadj 0
    have h02 : pairE 12 (linkComb (posDir 0)) (linkComb (posDir 2)) = -48 := by simpa using hopp 0
    rw [h01, h02]; decide
  exact ⟨hx, hy, hz, hw, hsum, hdiag, hadj, hopp, hneq⟩

/-- **4. Witness:** every one of the 8 spatial directions occurs on `rl`. -/
theorem witness_eight_directions :
    ∀ k : Fin 8, ∃ v ∈ rl, isOddN6 v = true ∧ spatial (frame4 v) = dir8Fn k := by
  have hany : (dir8List.all fun d => ladderRoots.any fun v => decide (spatOf v = d)) = true := by
    decide +kernel
  intro k
  let d := dir8List.get ⟨k.1, by fin_cases k <;> decide⟩
  have hd : d ∈ dir8List := List.get_mem _ _
  have hv := List.all_eq_true.1 hany d hd
  rw [List.any_eq_true] at hv
  obtain ⟨v, hvMem, hvs⟩ := hv
  have hvs' : spatOf v = d := of_decide_eq_true hvs
  refine ⟨v, (List.mem_filter.1 hvMem).1, (List.mem_filter.1 hvMem).2, ?_⟩
  rw [← sp4ToFn_spatOf v, hvs', dir8_match_fn k]

end Physics.Matter.AGenerationIsADirection

#print axioms Physics.Matter.AGenerationIsADirection.eight_spatial_directions
#print axioms Physics.Matter.AGenerationIsADirection.spatial_norm_five
#print axioms Physics.Matter.AGenerationIsADirection.disphenoid_geometry
#print axioms Physics.Matter.AGenerationIsADirection.witness_eight_directions
