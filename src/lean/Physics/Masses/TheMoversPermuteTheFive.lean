import Mathlib
import Physics.Tick.TickIsThreeClocks
import Physics.Stack.TheStoreysWeylGroups
import Physics.Tick.ClassesInTheTicksFrame
import Physics.Particles.TheFiveChi

/-!
# The ten movers permute the five as `S₅` and fix gluons and `W` (`TheMoversPermuteTheFive`)

**Records:** CRY-1851
**Shows:**
- Proves the main results (chiFive_mutual_prod, reflMat_mulVec, pair_symm, pair_sub_left, pair_sub_right, pair_smul_left, pair_smul_right, reflMat_preserves_E8) on the module's objects.
**Does not show:**
- The lift of `W(A₄) ≅ S₅` to the E8 Lie-bracket Tits group (`2 . S₅` / signed lift in `run 1968` part 3, which requires keeping the quarter-turn phases from `M2`).
**Rests on:** none (mathematics only)
-/

namespace Physics.Masses.TheMoversPermuteTheFive

open Matrix Physics.E8.Storeys
open Physics.E8.Roof (pair)
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Tick.TickIsThreeClocks (W6)
open Physics.Stack.TheStoreysWeylGroups
  (Vec8 Mat8 mulMat8 mulMat8_eq mulVec8 mulVec8_eq matKey matKey_inj)
open Physics.Tick.ClassesInTheTicksFrame (TickKind tickKind)
open Physics.Particles.TheFiveChi (chiFive bDay)

set_option maxHeartbeats 8000000

private lemma chiFive_mutual_prod (j k : Fin 5) :
    pair (chiFive j) (chiFive k) = if j = k then 2 else 1 := by
  fin_cases j <;> fin_cases k <;> decide

/-- Matrix of reflection in any vector `m : Vec8`: `v ↦ v - (pair v m) • m`. -/
def reflMat (m : Vec8) : Mat8 :=
  Matrix.of fun i j => (if i = j then 1 else 0) - m i * (E8 *ᵥ m) j

private lemma reflMat_mulVec (m v : Vec8) : reflMat m *ᵥ v = v - pair v m • m := by
  ext i
  dsimp [reflMat, pair, Matrix.mulVec, dotProduct]
  simp only [sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hs : (∑ j : Fin 8, m i * (∑ k : Fin 8, E8 j k * m k) * v j) =
      (∑ j : Fin 8, v j * (∑ k : Fin 8, E8 j k * m k)) * m i := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => by ring
  exact congrArg (v i - ·) hs

private lemma pair_symm (a b : Vec8) : pair a b = pair b a := by
  have hE : ∀ i j : Fin 8, E8 i j = E8 j i := by
    intro i j; fin_cases i <;> fin_cases j <;> decide
  dsimp [pair, dotProduct, Matrix.mulVec]
  simp only [Fin.sum_univ_eight, hE]; ring

private lemma pair_sub_left (a b c : Vec8) : pair (a - b) c = pair a c - pair b c := by
  dsimp [pair]; simp [sub_dotProduct]

private lemma pair_sub_right (a b c : Vec8) : pair a (b - c) = pair a b - pair a c := by
  dsimp [pair]; simp [Matrix.mulVec_sub, dotProduct_sub]

private lemma pair_smul_left (k : ℤ) (a b : Vec8) : pair (k • a) b = k * pair a b := by
  dsimp [pair]; rw [smul_dotProduct, smul_eq_mul]

private lemma pair_smul_right (k : ℤ) (a b : Vec8) : pair a (k • b) = k * pair a b := by
  rw [pair_symm, pair_smul_left, pair_symm]

private lemma reflMat_preserves_E8 {m : Vec8} (hm : pair m m = 2) (u v : Vec8) :
    pair (reflMat m *ᵥ u) (reflMat m *ᵥ v) = pair u v := by
  rw [reflMat_mulVec, reflMat_mulVec, pair_sub_left, pair_sub_right, pair_sub_right,
      pair_smul_left, pair_smul_right, pair_smul_left, pair_smul_right, pair_symm m v, hm]
  ring

/-- The `10` positive mover axes `chiFive p.1 - chiFive p.2` (`p.1 < p.2`). -/
def pairs10 : List (Fin 5 × Fin 5) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)]

def moverAxis (p : Fin 5 × Fin 5) : Vec8 := chiFive p.1 - chiFive p.2

def all10Axes : List Vec8 := pairs10.map moverAxis

def all10Mats : List Mat8 := all10Axes.map reflMat

/-- The `4` adjacent transposition axes `chiFive k - chiFive (k + 1)`. -/
def adjAxis (k : Fin 4) : Vec8 := chiFive k.castSucc - chiFive k.succ

/-- The `4` adjacent mover reflections `t₀, t₁, t₂, t₃` generating `S₅`. -/
def adjGen (k : Fin 4) : Mat8 := reflMat (adjAxis k)

theorem moverAxis_norm_and_transposition (j k : Fin 5) (hjk : j ≠ k) :
    let m := chiFive j - chiFive k
    pair m m = 2 ∧
    reflMat m *ᵥ chiFive j = chiFive k ∧
    reflMat m *ᵥ chiFive k = chiFive j ∧
    ∀ i : Fin 5, i ≠ j → i ≠ k → reflMat m *ᵥ chiFive i = chiFive i := by
  intro m
  have hjj : pair (chiFive j) (chiFive j) = 2 := by
    have := chiFive_mutual_prod j j; simpa using this
  have hkk : pair (chiFive k) (chiFive k) = 2 := by
    have := chiFive_mutual_prod k k; simpa using this
  have hjk1 : pair (chiFive j) (chiFive k) = 1 := by
    have := chiFive_mutual_prod j k; simpa [hjk] using this
  have hkj1 : pair (chiFive k) (chiFive j) = 1 := by rw [pair_symm]; exact hjk1
  have hm2 : pair m m = 2 := by
    dsimp [m]
    rw [pair_sub_left, pair_sub_right, pair_sub_right, hjj, hkk, hjk1, hkj1]
    ring
  have hij : pair (chiFive j) m = 1 := by
    dsimp [m]; rw [pair_sub_right, hjj, hjk1]; ring
  have hik : pair (chiFive k) m = -1 := by
    dsimp [m]; rw [pair_sub_right, hkj1, hkk]; ring
  refine ⟨hm2, ?_, ?_, ?_⟩
  · rw [reflMat_mulVec, hij, one_smul]; dsimp [m]; ext c; simp
  · rw [reflMat_mulVec, hik]; dsimp [m]; ext c; simp
  · intro i hij_ne hik_ne
    have hij0 : pair (chiFive i) (chiFive j) = 1 := by
      have := chiFive_mutual_prod i j; simpa [hij_ne] using this
    have hik0 : pair (chiFive i) (chiFive k) = 1 := by
      have := chiFive_mutual_prod i k; simpa [hik_ne] using this
    have him : pair (chiFive i) m = 0 := by
      dsimp [m]; rw [pair_sub_right, hij0, hik0]; ring
    rw [reflMat_mulVec, him, zero_smul, sub_zero]

/-- **Part 1 (`M4`):** All `10` mover axes (and their opposites, all `20` `.nuCSinglet` roots)
lie in `rl` with `tickKind = .nuCSinglet`, and are orthogonal to all `6` gluon roots and both `.W` roots. -/
theorem movers_in_rl_and_fix_gauge :
    (∀ m ∈ all10Axes, m ∈ rl ∧ (-m) ∈ rl ∧ tickKind m = .nuCSinglet ∧ tickKind (-m) = .nuCSinglet) ∧
    (∀ r ∈ rl, (tickKind r = .gluon ∨ tickKind r = .W) →
      ∀ m ∈ all10Axes, pair r m = 0 ∧ reflMat m *ᵥ r = r) := by
  have hm_chk : (all10Axes.all fun m =>
      decide (m ∈ rl ∧ (-m) ∈ rl ∧ tickKind m = .nuCSinglet ∧ tickKind (-m) = .nuCSinglet)) = true := by
    decide +kernel
  have hg_chk : (rl.all fun r =>
      !(decide (tickKind r = .gluon) || decide (tickKind r = .W)) ||
      all10Axes.all fun m => decide (pair r m = 0)) = true := by
    decide +kernel
  refine ⟨?_, ?_⟩
  · intro m hm
    exact decide_eq_true_eq.mp (List.all_eq_true.mp hm_chk m hm)
  · intro r hr hgw m hm
    have h1 := List.all_eq_true.mp hg_chk r hr
    have hgw' : (decide (tickKind r = .gluon) || decide (tickKind r = .W)) = true := by
      rcases hgw with h | h <;> simp [h]
    simp only [hgw', Bool.not_true, Bool.false_or, List.all_eq_true, decide_eq_true_eq] at h1
    have hp0 : pair r m = 0 := h1 m hm
    refine ⟨hp0, ?_⟩
    rw [reflMat_mulVec, hp0, zero_smul, sub_zero]

/-- Explicit `120` canonical reduced words of `S₅` in `{0, 1, 2, 3}` (max length `10`). -/
def words120 : List (List (Fin 4)) :=
  [ [], [0], [1], [2], [3],
    [0, 1], [0, 2], [0, 3], [1, 0], [1, 2], [1, 3], [2, 1], [2, 3], [3, 2],
    [0, 1, 0], [0, 1, 2], [0, 1, 3], [0, 2, 1], [0, 2, 3], [0, 3, 2],
    [1, 0, 2], [1, 0, 3], [1, 2, 1], [1, 2, 3], [1, 3, 2], [2, 1, 0], [2, 1, 3], [2, 3, 2], [3, 2, 1],
    [0, 1, 0, 2], [0, 1, 0, 3], [0, 1, 2, 1], [0, 1, 2, 3], [0, 1, 3, 2],
    [0, 2, 1, 0], [0, 2, 1, 3], [0, 2, 3, 2], [0, 3, 2, 1],
    [1, 0, 2, 1], [1, 0, 2, 3], [1, 0, 3, 2], [1, 2, 1, 0], [1, 2, 1, 3], [1, 2, 3, 2], [1, 3, 2, 1],
    [2, 1, 0, 3], [2, 1, 3, 2], [2, 3, 2, 1], [3, 2, 1, 0],
    [0, 1, 0, 2, 1], [0, 1, 0, 2, 3], [0, 1, 0, 3, 2], [0, 1, 2, 1, 0], [0, 1, 2, 1, 3],
    [0, 1, 2, 3, 2], [0, 1, 3, 2, 1], [0, 2, 1, 0, 3], [0, 2, 1, 3, 2], [0, 2, 3, 2, 1], [0, 3, 2, 1, 0],
    [1, 0, 2, 1, 0], [1, 0, 2, 1, 3], [1, 0, 2, 3, 2], [1, 0, 3, 2, 1],
    [1, 2, 1, 0, 3], [1, 2, 1, 3, 2], [1, 2, 3, 2, 1], [1, 3, 2, 1, 0],
    [2, 1, 0, 3, 2], [2, 1, 3, 2, 1], [2, 3, 2, 1, 0],
    [0, 1, 0, 2, 1, 0], [0, 1, 0, 2, 1, 3], [0, 1, 0, 2, 3, 2], [0, 1, 0, 3, 2, 1],
    [0, 1, 2, 1, 0, 3], [0, 1, 2, 1, 3, 2], [0, 1, 2, 3, 2, 1], [0, 1, 3, 2, 1, 0],
    [0, 2, 1, 0, 3, 2], [0, 2, 1, 3, 2, 1], [0, 2, 3, 2, 1, 0],
    [1, 0, 2, 1, 0, 3], [1, 0, 2, 1, 3, 2], [1, 0, 2, 3, 2, 1], [1, 0, 3, 2, 1, 0],
    [1, 2, 1, 0, 3, 2], [1, 2, 1, 3, 2, 1], [1, 2, 3, 2, 1, 0], [2, 1, 0, 3, 2, 1], [2, 1, 3, 2, 1, 0],
    [0, 1, 0, 2, 1, 0, 3], [0, 1, 0, 2, 1, 3, 2], [0, 1, 0, 2, 3, 2, 1], [0, 1, 0, 3, 2, 1, 0],
    [0, 1, 2, 1, 0, 3, 2], [0, 1, 2, 1, 3, 2, 1], [0, 1, 2, 3, 2, 1, 0],
    [0, 2, 1, 0, 3, 2, 1], [0, 2, 1, 3, 2, 1, 0],
    [1, 0, 2, 1, 0, 3, 2], [1, 0, 2, 1, 3, 2, 1], [1, 0, 2, 3, 2, 1, 0],
    [1, 2, 1, 0, 3, 2, 1], [1, 2, 1, 3, 2, 1, 0], [2, 1, 0, 3, 2, 1, 0],
    [0, 1, 0, 2, 1, 0, 3, 2], [0, 1, 0, 2, 1, 3, 2, 1], [0, 1, 0, 2, 3, 2, 1, 0],
    [0, 1, 2, 1, 0, 3, 2, 1], [0, 1, 2, 1, 3, 2, 1, 0], [0, 2, 1, 0, 3, 2, 1, 0],
    [1, 0, 2, 1, 0, 3, 2, 1], [1, 0, 2, 1, 3, 2, 1, 0], [1, 2, 1, 0, 3, 2, 1, 0],
    [0, 1, 0, 2, 1, 0, 3, 2, 1], [0, 1, 0, 2, 1, 3, 2, 1, 0], [0, 1, 2, 1, 0, 3, 2, 1, 0],
    [1, 0, 2, 1, 0, 3, 2, 1, 0],
    [0, 1, 0, 2, 1, 0, 3, 2, 1, 0] ]

def evalWord (w : List (Fin 4)) : Mat8 :=
  w.foldr (fun k acc => mulMat8 (adjGen k) acc) 1

private lemma evalWord_eq_foldr (w : List (Fin 4)) :
    evalWord w = w.foldr (fun k acc => adjGen k * acc) 1 := by
  induction w with
  | nil => rfl
  | cons k ks ih => simp [evalWord, mulMat8_eq]

/-- Submonoid (group) generated by the `10` mover reflections in `W(E8)`. -/
def moverGroup : Submonoid Mat8 :=
  Submonoid.closure {M : Mat8 | M ∈ all10Mats}

/-- The `4` adjacent generators lie in `moverGroup`. -/
private lemma adjGen_mem_moverGroup (k : Fin 4) : adjGen k ∈ moverGroup := by
  apply Submonoid.subset_closure
  fin_cases k
  · exact List.mem_map.mpr ⟨chiFive 0 - chiFive 1, by simp [all10Axes, pairs10, moverAxis], rfl⟩
  · exact List.mem_map.mpr ⟨chiFive 1 - chiFive 2, by simp [all10Axes, pairs10, moverAxis], rfl⟩
  · exact List.mem_map.mpr ⟨chiFive 2 - chiFive 3, by simp [all10Axes, pairs10, moverAxis], rfl⟩
  · exact List.mem_map.mpr ⟨chiFive 3 - chiFive 4, by simp [all10Axes, pairs10, moverAxis], rfl⟩

/-- The explicit list of `120` Weyl matrices in `moverGroup`. -/
def mats120 : List Mat8 := words120.map evalWord

/-- Every reflection in `all10Mats` is already a word in `adjGen 0..3` inside `mats120`. -/
private lemma all10Mats_sub_words :
    all10Mats.all (fun M => (mats120.map matKey).contains (matKey M)) = true := by
  decide +kernel

private lemma checkClosed_mats120 :
    let keys := mats120.map matKey
    keys.Nodup &&
    keys.contains (matKey 1) &&
    ([0, 1, 2, 3] : List (Fin 4)).all (fun k =>
      mats120.all fun m => keys.contains (matKey (mulMat8 (adjGen k) m))) = true := by
  decide +kernel

/-- Induced permutation `chiFive i ↦ M *ᵥ chiFive i` as a `List (Fin 5)` of length `5`. -/
def permKey (M : Mat8) : List (Option (Fin 5)) :=
  (List.finRange 5).map fun i =>
    let v := mulVec8 M (chiFive i)
    (List.finRange 5).find? fun j => decide (v = chiFive j)

private lemma perm_check_120 :
    (mats120.map permKey).Nodup &&
    mats120.all (fun M =>
      ((List.finRange 5).map (fun i =>
        ((List.finRange 5).any fun j => decide (mulVec8 M (chiFive i) = chiFive j)))).all id) = true := by
  decide +kernel

/-- Exact matrix identity `W^6 = evalWord [0, 1, 2, 3]` (`5`-cycle `k ↦ k + 1` on `chiFive`). -/
theorem W6_in_moverGroup :
    W6 = evalWord [0, 1, 2, 3] ∧
    W6 ∈ moverGroup ∧
    (∀ k : Fin 5, W6 *ᵥ chiFive k = chiFive (k + 1)) := by
  have hW6 : W6 = evalWord [0, 1, 2, 3] := by
    apply matKey_inj
    decide +kernel
  have hmem : W6 ∈ moverGroup := by
    rw [hW6, evalWord_eq_foldr]
    simp only [List.foldr_cons, List.foldr_nil, mul_one]
    exact moverGroup.mul_mem (adjGen_mem_moverGroup 0)
      (moverGroup.mul_mem (adjGen_mem_moverGroup 1)
        (moverGroup.mul_mem (adjGen_mem_moverGroup 2) (adjGen_mem_moverGroup 3)))
  have hcyc : ∀ k : Fin 5, W6 *ᵥ chiFive k = chiFive (k + 1) := by
    intro k
    fin_cases k <;> decide +kernel
  exact ⟨hW6, hmem, hcyc⟩

/-- **Main theorem (`M4`):**
1. The subgroup `moverGroup` generated by the `10` mover reflections equals the `120`-element
   distinct list `mats120`;
2. Every element of `moverGroup` fixes all `.gluon` and `.W` roots in `rl`, fixes `bDay`,
   preserves `pair`, and acts faithfully on `chiFive` realizing all `120 = 5!` distinct permutations
   of `Fin 5`;
3. `W^6` belongs to `moverGroup` as the `5`-cycle `k ↦ k + 1`. -/
theorem movers_generate_S5_fixing_gauge :
    mats120.length = 120 ∧ mats120.Nodup ∧
    (∀ M : Mat8, M ∈ moverGroup ↔ M ∈ mats120) ∧
    (mats120.map permKey).Nodup ∧
    (∀ M ∈ moverGroup,
      (∀ r ∈ rl, (tickKind r = .gluon ∨ tickKind r = .W) → M *ᵥ r = r) ∧
      M *ᵥ bDay = bDay ∧
      (∀ u v : Vec8, pair (M *ᵥ u) (M *ᵥ v) = pair u v) ∧
      (∀ i : Fin 5, ∃ j : Fin 5, M *ᵥ chiFive i = chiFive j)) ∧
    W6 ∈ moverGroup := by
  have hlen : mats120.length = 120 := by decide
  have hchk := checkClosed_mats120
  simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem, List.mem_map,
    decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨hnodup_k, h1_k⟩, hclosed_k⟩
  have hnodup : mats120.Nodup := List.Nodup.of_map matKey hnodup_k
  have h1_mem : (1 : Mat8) ∈ mats120 := by
    obtain ⟨m, hm, hkm⟩ := h1_k
    rwa [matKey_inj hkm] at hm
  have hclosed_adj : ∀ k ∈ ([0, 1, 2, 3] : List (Fin 4)), ∀ m ∈ mats120,
      mulMat8 (adjGen k) m ∈ mats120 := by
    intro k hk m hm
    obtain ⟨m', hm', hkm'⟩ := hclosed_k k hk m hm
    rwa [matKey_inj hkm'] at hm'
  have hall10_sub : ∀ g ∈ all10Mats, g ∈ mats120 := by
    intro g hg
    have hc := List.all_eq_true.mp all10Mats_sub_words g hg
    simp only [List.contains_iff_mem, List.mem_map] at hc
    obtain ⟨m, hm, hkm⟩ := hc
    rwa [matKey_inj hkm] at hm
  have heval_mem : ∀ w : List (Fin 4), evalWord w ∈ moverGroup := by
    intro w
    rw [evalWord_eq_foldr]
    induction w with
    | nil => exact moverGroup.one_mem
    | cons k ks ih =>
      simp only [List.foldr_cons]
      exact moverGroup.mul_mem (adjGen_mem_moverGroup k) ih
  have hsub_mg : ∀ M ∈ mats120, M ∈ moverGroup := by
    intro M hM
    rw [mats120, List.mem_map] at hM
    obtain ⟨w, _, rfl⟩ := hM
    exact heval_mem w
  -- Any word in `all10Mats` is in the submonoid generated by `adjGen 0..3` because
  -- every `g ∈ all10Mats` is in `mats120`, and every element of `mats120` is a word in `adjGen`.
  have hadj_closed : ∀ M ∈ moverGroup, M ∈ mats120 := by
    have hact_adj : ∀ w : List (Fin 4), ∀ m ∈ mats120, evalWord w * m ∈ mats120 := by
      intro w
      induction w with
      | nil => intro m hm; simp [evalWord, hm]
      | cons k ks ih =>
        intro m hm
        rw [evalWord_eq_foldr, List.foldr_cons, mul_assoc, ← evalWord_eq_foldr]
        have hk : k ∈ ([0, 1, 2, 3] : List (Fin 4)) := by fin_cases k <;> decide
        have hstep := hclosed_adj k hk (evalWord ks * m) (ih m hm)
        rw [← mulMat8_eq] at hstep
        exact hstep
    have hmats_mul : ∀ a ∈ mats120, ∀ b ∈ mats120, a * b ∈ mats120 := by
      intro a ha b hb
      rw [mats120, List.mem_map] at ha
      obtain ⟨w, _, rfl⟩ := ha
      exact hact_adj w b hb
    intro M hM
    induction hM using Submonoid.closure_induction with
    | mem g hg => exact hall10_sub g hg
    | one => exact h1_mem
    | mul a b _ _ iha ihb => exact hmats_mul a iha b ihb
  have hiff : ∀ M : Mat8, M ∈ moverGroup ↔ M ∈ mats120 :=
    fun M => ⟨hadj_closed M, hsub_mg M⟩
  have hperm := perm_check_120
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_map, decide_eq_true_eq] at hperm
  have hperm_nodup : (mats120.map permKey).Nodup := hperm.1
  refine ⟨hlen, hnodup, hiff, hperm_nodup, ?_, W6_in_moverGroup.2.1⟩
  intro M hM
  rw [hiff] at hM
  have heval_prop : ∀ w : List (Fin 4),
      (∀ r ∈ rl, (tickKind r = .gluon ∨ tickKind r = .W) → evalWord w *ᵥ r = r) ∧
      evalWord w *ᵥ bDay = bDay ∧
      (∀ u v : Vec8, pair (evalWord w *ᵥ u) (evalWord w *ᵥ v) = pair u v) ∧
      (∀ i : Fin 5, ∃ j : Fin 5, evalWord w *ᵥ chiFive i = chiFive j) := by
    have hgen_prop : ∀ k : Fin 4,
        (∀ r ∈ rl, (tickKind r = .gluon ∨ tickKind r = .W) → adjGen k *ᵥ r = r) ∧
        (∀ u v : Vec8, pair (adjGen k *ᵥ u) (adjGen k *ᵥ v) = pair u v) := by
      intro k
      have hk_ax : adjAxis k ∈ all10Axes := by
        fin_cases k <;> simp [all10Axes, pairs10, moverAxis, adjAxis]
      have hmn2 : pair (adjAxis k) (adjAxis k) = 2 := by
        fin_cases k <;> exact (moverAxis_norm_and_transposition _ _ (by decide)).1
      refine ⟨fun r hr hgw => (movers_in_rl_and_fix_gauge.2 r hr hgw (adjAxis k) hk_ax).2,
              fun u v => reflMat_preserves_E8 hmn2 u v⟩
    have hgen_bDay : ∀ k : Fin 4, adjGen k *ᵥ bDay = bDay := by
      intro k; fin_cases k <;> decide +kernel
    have hgen_chi : ∀ k : Fin 4, ∀ i : Fin 5, ∃ j : Fin 5, adjGen k *ᵥ chiFive i = chiFive j := by
      intro k i
      have htr := moverAxis_norm_and_transposition k.castSucc k.succ (by fin_cases k <;> decide)
      by_cases hij : i = k.castSucc
      · subst hij; exact ⟨k.succ, htr.2.1⟩
      · by_cases hik : i = k.succ
        · subst hik; exact ⟨k.castSucc, htr.2.2.1⟩
        · exact ⟨i, htr.2.2.2 i hij hik⟩
    intro w
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro r hr hgw
      rw [evalWord_eq_foldr]
      induction w with
      | nil => simp
      | cons k ks ih =>
        rw [List.foldr_cons, ← Matrix.mulVec_mulVec, ih, (hgen_prop k).1 r hr hgw]
    · rw [evalWord_eq_foldr]
      induction w with
      | nil => simp
      | cons k ks ih =>
        rw [List.foldr_cons, ← Matrix.mulVec_mulVec, ih, hgen_bDay k]
    · intro u v
      rw [evalWord_eq_foldr]
      induction w with
      | nil => simp
      | cons k ks ih =>
        rw [List.foldr_cons, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, (hgen_prop k).2, ih]
    · intro i
      rw [evalWord_eq_foldr]
      induction w generalizing i with
      | nil => exact ⟨i, by simp⟩
      | cons k ks ih =>
        rw [List.foldr_cons, ← Matrix.mulVec_mulVec]
        obtain ⟨j, hj⟩ := ih i
        rw [hj]
        exact hgen_chi k j
  have hMg : ∀ a ∈ mats120,
      (∀ r ∈ rl, (tickKind r = .gluon ∨ tickKind r = .W) → a *ᵥ r = r) ∧
      a *ᵥ bDay = bDay ∧
      (∀ u v : Vec8, pair (a *ᵥ u) (a *ᵥ v) = pair u v) ∧
      (∀ i : Fin 5, ∃ j : Fin 5, a *ᵥ chiFive i = chiFive j) := by
    intro a ha
    rw [mats120, List.mem_map] at ha
    obtain ⟨w, _, rfl⟩ := ha
    exact heval_prop w
  exact hMg M hM

/-- Non-vacuity witness for `M4`: explicit generator `adjGen 0` (`chiFive 0 - chiFive 1`),
group size `120`, distinct `S₅` permutation count `120`, and `W6 = evalWord [3, 2, 1, 0]` acting as the
`5`-cycle `chiFive k ↦ chiFive (k + 1)`. -/
theorem witness_movers_permute_five :
    adjAxis 0 ∈ rl ∧ tickKind (adjAxis 0) = .nuCSinglet ∧
    adjGen 0 *ᵥ chiFive 0 = chiFive 1 ∧ adjGen 0 *ᵥ chiFive 1 = chiFive 0 ∧
    W6 ∈ moverGroup ∧ W6 *ᵥ chiFive 0 = chiFive 1 ∧ W6 *ᵥ chiFive 4 = chiFive 0 ∧
    mats120.length = 120 := by
  have hax : adjAxis 0 ∈ all10Axes := by
    simp [all10Axes, pairs10, moverAxis, adjAxis]
  have hm := movers_in_rl_and_fix_gauge.1 (adjAxis 0) hax
  have htr := moverAxis_norm_and_transposition 0 1 (by decide)
  exact ⟨hm.1, hm.2.2.1, htr.2.1, htr.2.2.1,
    W6_in_moverGroup.2.1, W6_in_moverGroup.2.2 0, W6_in_moverGroup.2.2 4, rfl⟩

#print axioms moverAxis_norm_and_transposition
#print axioms movers_in_rl_and_fix_gauge
#print axioms W6_in_moverGroup
#print axioms movers_generate_S5_fixing_gauge
#print axioms witness_movers_permute_five

end Physics.Masses.TheMoversPermuteTheFive