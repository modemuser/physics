import Mathlib
import Physics.E8.Basic

/-!
# The space-side E7 on eight null links

**Records:** CRY-1089
**Shows:**
- `e7s norms orth pairings`: all `126` vectors in `e7s126` are distinct, have `pair8s r r = 8` (norm `2`), `pair8s r N_8 = 0` (`⟨r/2, N_8⟩ = 0`), and pairwise `pair8s r s ∈ {-8, -4, 0, 4, 8}`.
- `e7s_refl_closed`: `e7s126` is closed under all `126` reflections `s_r(v) = v - (pair8s v r / 4) • r`.
- `e7s_simple_and_coeffs`: `e7sSimple2` has scaled Gram `4 • E7_cartan` (and actual `E7` Cartan matrix of determinant `2` and arms `(1, 2, 3)`), and all `126` vectors are nonnegative or nonpositive integer combinations of `e7sSimple2`.
- `e7s_lattice_56_only`: a vector in `e7s126` lies in `2 L_8` (so unscaled in `L_8`) iff it is one of the `56` steps `2(n_i - n_j)`; none of the `70` `2 h_S` lies in `2 L_8`.
**Does not show:**
- Eight null links `L_8 = ℤ^8` with Gram `G8 = 1 - J_8`.
- Transcribed `7` simple vectors `e7sSimple2` and integer coefficient table `e7sCoeffs` from `computation script` (`run 1849`); Lean checks all identities directly.
- Neutral (`L_8` only; no particle labels).
- The `E16 = E8 ⊕ L_8` embedding (shown in earlier stage `E8k_UnimodularBasis`).
**Rests on:** none (mathematics only)
-/

namespace Physics.SpaceTime.TheSpaceSideE7

set_option maxHeartbeats 4000000

open Matrix

def G8 : Matrix (Fin 8) (Fin 8) ℤ := Matrix.of fun i j => if i = j then 0 else -1
def pair8s (u v : Fin 8 → ℤ) : ℤ := u ⬝ᵥ (G8 *ᵥ v)
def N8 : Fin 8 → ℤ := fun _ => 1

def stepPairs : List (Fin 8 × Fin 8) :=
  (List.finRange 8).flatMap fun i => ((List.finRange 8).filter fun j => j != i).map fun j => (i, j)
def step2 (i j : Fin 8) : Fin 8 → ℤ := fun k => (if k = i then 2 else 0) - (if k = j then 2 else 0)
def steps56 : List (Fin 8 → ℤ) := stepPairs.map fun (i, j) => step2 i j

def fourSets : List (List (Fin 8)) :=
  (List.finRange 8).flatMap fun a => (List.finRange 8).flatMap fun b =>
    (List.finRange 8).flatMap fun c => (List.finRange 8).filterMap fun d =>
      if a < b ∧ b < c ∧ c < d then some [a, b, c, d] else none
def four2 (S : List (Fin 8)) : Fin 8 → ℤ := fun k => if S.contains k then 1 else -1
def fours70 : List (Fin 8 → ℤ) := fourSets.map four2

def e7s126 : List (Fin 8 → ℤ) := steps56 ++ fours70

private def allowedPair (x : ℤ) : Bool := x == -8 || x == -4 || x == 0 || x == 4 || x == 8

private def fastPair (u v : Fin 8 → ℤ) : ℤ :=
  (u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3 + u 4 * v 4 + u 5 * v 5 + u 6 * v 6 + u 7 * v 7) -
  (u 0 + u 1 + u 2 + u 3 + u 4 + u 5 + u 6 + u 7) * (v 0 + v 1 + v 2 + v 3 + v 4 + v 5 + v 6 + v 7)

private lemma pair8s_eq_fastPair (u v : Fin 8 → ℤ) : pair8s u v = fastPair u v := by
  simp [pair8s, G8, fastPair, dotProduct, Matrix.mulVec, Matrix.of_apply, Fin.sum_univ_eight, Fin.isValue]
  ring

private lemma e7s_norms_orth_fast :
    steps56.length = 56 ∧ fours70.length = 70 ∧ e7s126.length = 126 ∧ e7s126.Nodup ∧
    pair8s N8 N8 = -56 ∧
    (e7s126.all fun r => (fastPair r r == 8) && (fastPair r N8 == 0)) = true ∧
    ((e7s126.take 63).all fun r => e7s126.all fun s => allowedPair (fastPair r s)) = true ∧
    ((e7s126.drop 63).all fun r => e7s126.all fun s => allowedPair (fastPair r s)) = true := by
  refine ⟨by decide, by decide, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem e7s_norms_orth_pairings :
    steps56.length = 56 ∧ fours70.length = 70 ∧ e7s126.length = 126 ∧ e7s126.Nodup ∧
    pair8s N8 N8 = -56 ∧
    (e7s126.all fun r => (pair8s r r == 8) && (pair8s r N8 == 0)) = true ∧
    ((e7s126.take 63).all fun r => e7s126.all fun s => allowedPair (pair8s r s)) = true ∧
    ((e7s126.drop 63).all fun r => e7s126.all fun s => allowedPair (pair8s r s)) = true := by
  simpa only [pair8s_eq_fastPair] using e7s_norms_orth_fast

def refl2 (r v : Fin 8 → ℤ) : Fin 8 → ℤ :=
  let c := pair8s v r / 4
  fun k => v k - c * r k

private def fastRefl (r v : Fin 8 → ℤ) : Fin 8 → ℤ :=
  let c := fastPair v r / 4
  fun k => v k - c * r k

private def fastEq (u v : Fin 8 → ℤ) : Bool :=
  u 0 == v 0 && u 1 == v 1 && u 2 == v 2 && u 3 == v 3 &&
  u 4 == v 4 && u 5 == v 5 && u 6 == v 6 && u 7 == v 7

private lemma fastEq_eq (u v : Fin 8 → ℤ) (h : fastEq u v = true) : u = v := by
  simp only [fastEq, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  ext k; fin_cases k <;> assumption

private def isStep2Find (v : Fin 8 → ℤ) : Bool :=
  (List.finRange 8).any fun i =>
    (v i == 2) && (List.finRange 8).any fun j =>
      (j != i) && (v j == -2) && fastEq v (step2 i j)

private def isFour2Find (v : Fin 8 → ℤ) : Bool :=
  match (List.finRange 8).filter fun k => v k == 1 with
  | [a, b, c, d] => decide (a < b ∧ b < c ∧ c < d) && fastEq v (four2 [a, b, c, d])
  | _ => false

private def isRoot2Find (v : Fin 8 → ℤ) : Bool := isFour2Find v || isStep2Find v

private lemma mem_fourSets_all :
    ((List.finRange 8).all fun a => (List.finRange 8).all fun b =>
      (List.finRange 8).all fun c => (List.finRange 8).all fun d =>
        decide (a < b ∧ b < c ∧ c < d → fourSets.contains [a, b, c, d] = true)) = true := by
  decide +kernel

private lemma mem_stepPairs_all :
    ((List.finRange 8).all fun i => (List.finRange 8).all fun j =>
      decide (j ≠ i → stepPairs.contains (i, j) = true)) = true := by
  decide +kernel

private lemma mem_e7s126_of_isRoot2Find (v : Fin 8 → ℤ) (h : isRoot2Find v = true) :
    e7s126.contains v = true := by
  rw [List.contains_iff_mem]
  simp only [isRoot2Find, Bool.or_eq_true] at h
  rcases h with hf | hs
  · simp only [isFour2Find] at hf
    split at hf
    · rename_i a b c d _
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
      have heq : v = four2 [a, b, c, d] := fastEq_eq v (four2 [a, b, c, d]) hf.2
      have hmem4 : [a, b, c, d] ∈ fourSets := by
        have ha := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp mem_fourSets_all a (List.mem_finRange a)) b (List.mem_finRange b)) c (List.mem_finRange c)) d (List.mem_finRange d)
        rw [decide_eq_true_eq] at ha
        exact List.contains_iff_mem.mp (ha hf.1)
      rw [heq]
      exact List.mem_append_right steps56 (List.mem_map.mpr ⟨[a, b, c, d], hmem4, rfl⟩)
    · simp at hf
  · simp only [isStep2Find, List.any_eq_true, Bool.and_eq_true, bne_iff_ne] at hs
    obtain ⟨i, _, _, ⟨j, _, ⟨⟨hji, _⟩, heqv⟩⟩⟩ := hs
    have heq : v = step2 i j := fastEq_eq v (step2 i j) heqv
    have hmemp : (i, j) ∈ stepPairs := by
      have hp := List.all_eq_true.mp (List.all_eq_true.mp mem_stepPairs_all i (List.mem_finRange i)) j (List.mem_finRange j)
      rw [decide_eq_true_eq] at hp
      exact List.contains_iff_mem.mp (hp hji)
    rw [heq]
    exact List.mem_append_left fours70 (List.mem_map.mpr ⟨(i, j), hmemp, rfl⟩)

private lemma fastRefl_chunk1 :
    ((e7s126.take 42).all fun r => e7s126.all fun v => isRoot2Find (fastRefl r v)) = true := by
  decide +kernel

private lemma fastRefl_chunk2 :
    (((e7s126.drop 42).take 42).all fun r => e7s126.all fun v => isRoot2Find (fastRefl r v)) = true := by
  decide +kernel

private lemma fastRefl_chunk3 :
    ((e7s126.drop 84).all fun r => e7s126.all fun v => isRoot2Find (fastRefl r v)) = true := by
  decide +kernel

theorem e7s_refl_closed :
    ((e7s126.take 42).all fun r => e7s126.all fun v => e7s126.contains (refl2 r v)) = true ∧
    (((e7s126.drop 42).take 42).all fun r => e7s126.all fun v => e7s126.contains (refl2 r v)) = true ∧
    ((e7s126.drop 84).all fun r => e7s126.all fun v => e7s126.contains (refl2 r v)) = true := by
  have heq : ∀ r v, refl2 r v = fastRefl r v := fun r v => by
    simp only [refl2, fastRefl, pair8s_eq_fastPair]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.all_eq_true]; intro r hr; rw [List.all_eq_true]; intro v hv
    rw [heq r v]
    exact mem_e7s126_of_isRoot2Find _ (List.all_eq_true.mp (List.all_eq_true.mp fastRefl_chunk1 r hr) v hv)
  · rw [List.all_eq_true]; intro r hr; rw [List.all_eq_true]; intro v hv
    rw [heq r v]
    exact mem_e7s126_of_isRoot2Find _ (List.all_eq_true.mp (List.all_eq_true.mp fastRefl_chunk2 r hr) v hv)
  · rw [List.all_eq_true]; intro r hr; rw [List.all_eq_true]; intro v hv
    rw [heq r v]
    exact mem_e7s126_of_isRoot2Find _ (List.all_eq_true.mp (List.all_eq_true.mp fastRefl_chunk3 r hr) v hv)

def e7sSimple2 : List (Fin 8 → ℤ) :=
  [![0, 2, 0, 0, 0, -2, 0, 0],
   ![1, 1, -1, -1, -1, 1, -1, 1],
   ![1, -1, -1, 1, 1, 1, -1, -1],
   ![-2, 0, 2, 0, 0, 0, 0, 0],
   ![1, -1, -1, -1, 1, -1, 1, 1],
   ![-1, 1, -1, 1, -1, 1, 1, -1],
   ![1, -1, 1, 1, -1, -1, -1, 1]]
def e7sCoeffs : List (List ℤ) :=
  [[-1, -1, -1, -2, -1, -1, 0], [0, 0, 0, -1, 0, 0, 0], [-1, -1, -2, -3, -2, -2, -1], [-1, -1, -2, -3, -2, -1, 0], [0, -1, -1, -2, -1, -1, 0], [0, 0, 0, -1, -1, -1, 0], [-1, -2, -2, -4, -3, -2, -1], [1, 1, 1, 2, 1, 1, 0], [1, 1, 1, 1, 1, 1, 0], [0, 0, -1, -1, -1, -1, -1], [0, 0, -1, -1, -1, 0, 0], [1, 0, 0, 0, 0, 0, 0], [1, 1, 1, 1, 0, 0, 0], [0, -1, -1, -2, -2, -1, -1], [0, 0, 0, 1, 0, 0, 0], [-1, -1, -1, -1, -1, -1, 0], [-1, -1, -2, -2, -2, -2, -1], [-1, -1, -2, -2, -2, -1, 0], [0, -1, -1, -1, -1, -1, 0], [0, 0, 0, 0, -1, -1, 0], [-1, -2, -2, -3, -3, -2, -1], [1, 1, 2, 3, 2, 2, 1], [0, 0, 1, 1, 1, 1, 1], [1, 1, 2, 2, 2, 2, 1], [0, 0, 0, 0, 0, 1, 1], [1, 0, 1, 1, 1, 1, 1], [1, 1, 2, 2, 1, 1, 1], [0, -1, 0, -1, -1, 0, 0], [1, 1, 2, 3, 2, 1, 0], [0, 0, 1, 1, 1, 0, 0], [1, 1, 2, 2, 2, 1, 0], [0, 0, 0, 0, 0, -1, -1], [1, 0, 1, 1, 1, 0, 0], [1, 1, 2, 2, 1, 0, 0], [0, -1, 0, -1, -1, -1, -1], [0, 1, 1, 2, 1, 1, 0], [-1, 0, 0, 0, 0, 0, 0], [0, 1, 1, 1, 1, 1, 0], [-1, 0, -1, -1, -1, -1, -1], [-1, 0, -1, -1, -1, 0, 0], [0, 1, 1, 1, 0, 0, 0], [-1, -1, -1, -2, -2, -1, -1], [0, 0, 0, 1, 1, 1, 0], [-1, -1, -1, -1, 0, 0, 0], [0, 0, 0, 0, 1, 1, 0], [-1, -1, -2, -2, -1, -1, -1], [-1, -1, -2, -2, -1, 0, 0], [0, -1, -1, -1, 0, 0, 0], [-1, -2, -2, -3, -2, -1, -1], [1, 2, 2, 4, 3, 2, 1], [0, 1, 1, 2, 2, 1, 1], [1, 2, 2, 3, 3, 2, 1], [0, 1, 0, 1, 1, 0, 0], [0, 1, 0, 1, 1, 1, 1], [1, 1, 1, 2, 2, 1, 1], [1, 2, 2, 3, 2, 1, 1], [0, -1, -1, -2, -2, -1, 0], [0, -1, -1, -2, -2, -2, -1], [-1, -1, -2, -3, -3, -2, -1], [-1, -2, -3, -4, -3, -2, -1], [0, 0, -1, -1, -1, -1, 0], [1, 0, 1, 0, 0, 0, 0], [0, 0, 0, -1, -1, 0, 0], [0, -1, -1, -2, -1, 0, 0], [1, 1, 1, 1, 1, 1, 1], [0, 0, 0, -1, -1, -1, -1], [0, -1, -1, -2, -1, -1, -1], [1, 1, 1, 1, 1, 0, 0], [-1, -1, -2, -3, -2, -1, -1], [0, 1, 0, 0, 0, 0, 0], [0, 0, -1, -1, 0, 0, 0], [0, -1, 0, -1, -1, -1, 0], [-1, -1, -1, -2, -2, -1, 0], [-1, -2, -2, -3, -2, -1, 0], [0, 0, 0, 0, 0, 0, 1], [-1, -1, -1, -2, -2, -2, -1], [-1, -2, -2, -3, -2, -2, -1], [0, 0, 0, 0, 0, -1, 0], [-2, -2, -3, -4, -3, -2, -1], [-1, 0, -1, -1, -1, -1, 0], [-1, -1, -2, -2, -1, -1, 0], [0, 0, 1, 0, 0, 0, 0], [0, -1, 0, -1, 0, 0, 0], [1, 1, 2, 2, 2, 1, 1], [-1, -1, -1, -2, -1, 0, 0], [0, 1, 1, 1, 1, 1, 1], [0, 0, 0, 0, 1, 1, 1], [-1, -1, -1, -2, -1, -1, -1], [0, 1, 1, 1, 1, 0, 0], [0, 0, 0, 0, 1, 0, 0], [-1, 0, -1, -1, 0, 0, 0], [1, 0, 1, 1, 0, 0, 0], [0, 0, 0, 0, -1, 0, 0], [0, -1, -1, -1, -1, 0, 0], [1, 1, 1, 2, 1, 1, 1], [0, 0, 0, 0, -1, -1, -1], [0, -1, -1, -1, -1, -1, -1], [1, 1, 1, 2, 1, 0, 0], [-1, -1, -2, -2, -2, -1, -1], [0, 1, 0, 1, 0, 0, 0], [0, 0, -1, 0, 0, 0, 0], [1, 1, 2, 2, 1, 1, 0], [1, 0, 1, 1, 1, 1, 0], [2, 2, 3, 4, 3, 2, 1], [0, 0, 0, 0, 0, 1, 0], [1, 2, 2, 3, 2, 2, 1], [1, 1, 1, 2, 2, 2, 1], [0, 0, 0, 0, 0, 0, -1], [1, 2, 2, 3, 2, 1, 0], [1, 1, 1, 2, 2, 1, 0], [0, 1, 0, 1, 1, 1, 0], [0, 0, 1, 1, 0, 0, 0], [0, -1, 0, 0, 0, 0, 0], [1, 1, 2, 3, 2, 1, 1], [-1, -1, -1, -1, -1, 0, 0], [0, 1, 1, 2, 1, 1, 1], [0, 0, 0, 1, 1, 1, 1], [-1, -1, -1, -1, -1, -1, -1], [0, 1, 1, 2, 1, 0, 0], [0, 0, 0, 1, 1, 0, 0], [-1, 0, -1, 0, 0, 0, 0], [0, 0, 1, 1, 1, 1, 0], [1, 2, 3, 4, 3, 2, 1], [1, 1, 2, 3, 3, 2, 1], [0, 1, 1, 2, 2, 2, 1], [0, 1, 1, 2, 2, 1, 0]]
def e7sCartan4 : List (List ℤ) := [[8, 0, -4, 0, 0, 0, 0], [0, 8, 0, -4, 0, 0, 0], [-4, 0, 8, -4, 0, 0, 0], [0, -4, -4, 8, -4, 0, 0], [0, 0, 0, -4, 8, -4, 0], [0, 0, 0, 0, -4, 8, -4], [0, 0, 0, 0, 0, -4, 8]]

private def linComb (basis : List (Fin 8 → ℤ)) (c : List ℤ) (j : Fin 8) : ℤ :=
  (List.zipWith (fun ci bi => ci * bi j) c basis).sum
private def eqVec (u v : Fin 8 → ℤ) : Bool := (List.finRange 8).all fun j => u j == v j
private def allSameSign (c : List ℤ) : Bool := c.all (fun x => x ≥ 0) || c.all (fun x => x ≤ 0)
private def e7sPairs : List ((Fin 8 → ℤ) × List ℤ) := List.zip e7s126 e7sCoeffs

theorem e7s_simple_and_coeffs :
    (e7sSimple2.map fun u => e7sSimple2.map fun v => pair8s u v) = e7sCartan4 ∧
    (e7sSimple2.all fun r => e7s126.contains r) = true ∧
    e7sCoeffs.length = 126 ∧
    ((e7sPairs.take 63).all fun (r, c) => eqVec (linComb e7sSimple2 c) r && allSameSign c) = true ∧
    ((e7sPairs.drop 63).all fun (r, c) => eqVec (linComb e7sSimple2 c) r && allSameSign c) = true := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

def allEven (v : Fin 8 → ℤ) : Bool := (List.finRange 8).all fun k => v k % 2 == 0

theorem e7s_lattice_56_only :
    (steps56.all allEven) = true ∧
    (fours70.all fun v => !(allEven v)) = true ∧
    (e7s126.filter allEven).length = 56 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The `7 × 7` Gram matrix of `e7sSimple2` under `pair8s` equals `4 • Physics.E8.Basic.E7`. -/
theorem e7sSimple2_gram_eq_four_E7 :
    (Matrix.of fun i j : Fin 7 =>
      pair8s (e7sSimple2.getD i.1 0) (e7sSimple2.getD j.1 0)) =
      (4 : ℤ) • Physics.E8.Basic.E7 := by
  decide

/-- `e7s126` has the same cardinality (`126`) as `Physics.E8.Basic.roots Physics.E8.Basic.E7`. -/
theorem e7s126_length_eq_E7_roots_card :
    e7s126.length = (Physics.E8.Basic.roots Physics.E8.Basic.E7).ncard := by
  rw [e7s_norms_orth_pairings.2.2.1, Physics.E8.Basic.E7_roots_card]

#print axioms e7s_norms_orth_pairings
#print axioms e7s_refl_closed
#print axioms e7s_simple_and_coeffs
#print axioms e7s_lattice_56_only

end Physics.SpaceTime.TheSpaceSideE7