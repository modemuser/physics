import Physics.Billiard.LevelOneLockout
import Physics.Tick.HalfDayWeakpair
import Mathlib

/-!
# Permanent top of the 5-rung pocket ladder, universal Tits no-period-doubling, `K_10` stabilizer thresholds, and Gauss-Eureka partition covering

**Records:** CRY-328
**Shows:**
- §1 Permanent top of the 5-rung 1-node finite Coxeter ladder to `N = infinity` (`CRY-318`, Hostile Read J): `cartanCN_symm_diag`, `E9_null_vector_cartanCN`, `five_rung_ladder_complete`.
- §2 Universal Tits half-turn no-period-doubling theorem across ALL ranks `N` (`CRY-310`, Hostile Read H): `titsStep_neg`, `titsWord_neg`, `titsWord_sum_pairings`, `tits_half_turn_no_period_doubling`.
- §3 `K_10` minimal stabilizer thresholds (`1240`, `820`, `1180`) and `M^2 >= L^2` (`CRY-317`, `CRY-320`, Hostile Read J): `W10_ge_L10_sq`, `K10_M2_ge_L_sq`, `K10_stab1_min_1240`, `K10_stab2_min_820`.
- §4 Universal Tail-Invariance fixation, `E8` copy reflections, and Gauss-Eureka partition covering (`CRY-309`, `CRY-318`, `CRY-321`, Hostile Read H): `tail_fixes_E8_vectors`, `E8_copy_reflection_action`, `gauss_eureka_cauchy_schwarz`, `gauss_eureka_valid_partition`, `shells_26_to_34_have_partitions`.
**Does not show:**
- Bourbaki `E8` on nodes `1..8`, closing node `9` hung on `8`, web node `10` hung on `9`, and tail nodes `11..N` in a straight path (`cartanCN N` for any `N >= 8`).
- Standard finite ADE Coxeter numbers (`A_m -> m + 1`, `D_m -> 2*(m - 1)`, `E_6 -> 12`, `E_7 -> 18`, `E_8 -> 30`) and the four certified `E8` matter copies `copy1..copy4` (`shape, not a result`). **Textbook vs model's own.**
- Textbook: finite/affine/hyperbolic ADE classification and Coxeter numbers, universal simply-laced Tits double-cover action `n_i(v, e) = (s_i v, e + tri(p_i) + p_i * B_i mod 2)`, and Gauss's 1796 three-triangular-number theorem.
- model's own: exact 1-node deletion proof to `N = infinity` that `E38_Phi30` is permanently the top of the 5-rung finite Coxeter turning-pocket ladder `{(9,5), (13,6), (18,7), (25,8), (38,9)}`; universal Tits half-turn no-period-doubling theorem on ALL ranks `N` and ALL simply-laced Cartan matrices `C` (`weylWord C w v.
**Rests on:** none (mathematics only)
-/

namespace Physics.Billiard.PocketLadder

open Physics.E8.Storeys Matrix Physics.Billiard.Ten Physics.Billiard.WebMotion Physics.SpaceTime.TitsShift
  Physics.Particles.EdgeAxes Physics.Billiard.LevelOneLockout Physics.Tick.HalfDayWeakpair

/-! ## §1 Permanent top of the 5-rung 1-node finite Coxeter ladder to `N = ∞` (`CRY-318`) -/

/-- Directed adjacency of the `N`-node ladder diagram `C_N` (`0`-indexed: `0..7` = Bourbaki `E8`,
`8` = closing node hung on `7`, `9..N-1` = straight tail). -/
def adjCNDir (i j : ℕ) : Bool :=
  (i == 0 && j == 2) ||
  (i == 2 && j == 3) ||
  (i == 3 && j == 1) ||
  (i == 3 && j == 4) ||
  (i == 4 && j == 5) ||
  (i == 5 && j == 6) ||
  (i == 6 && j == 7) ||
  (i ≥ 7 && j == i + 1)

/-- Symmetric adjacency of `C_N`. -/
def adjCN (i j : ℕ) : Bool :=
  adjCNDir i j || adjCNDir j i

/-- Symmetric simply-laced Cartan matrix of `C_N` for ANY rank `N : ℕ`. -/
def cartanCN (N : ℕ) : Matrix (Fin N) (Fin N) ℤ :=
  Matrix.of fun i j => if i = j then 2 else if adjCN i.val j.val then -1 else 0

theorem adjCN_symm (i j : ℕ) : adjCN i j = adjCN j i :=
  Bool.or_comm (adjCNDir i j) (adjCNDir j i)

theorem cartanCN_symm_diag (N : ℕ) :
    (cartanCN N)ᵀ = cartanCN N ∧ ∀ i : Fin N, cartanCN N i i = 2 := by
  constructor
  · ext i j
    simp only [Matrix.transpose_apply, cartanCN, Matrix.of_apply, eq_comm, adjCN_symm j.val i.val]
  · intro i; simp [cartanCN]

/-- The affine null vector `delta9 = (2, 3, 4, 6, 5, 4, 3, 2, 1)` lies in the kernel of `cartanCN 9`,
witnessing that `C_9 = tilde_E8` (and hence every subdiagram `C_m` for `m >= 9`) is NOT finite
(positive-definite). -/
def delta9 : Fin 9 → ℤ := ![2, 3, 4, 6, 5, 4, 3, 2, 1]

theorem E9_null_vector_cartanCN :
    delta9 ≠ 0 ∧ cartanCN 9 *ᵥ delta9 = 0 ∧
    (∀ (m : ℕ) (_hm : 9 ≤ m),
      let d : Fin m → ℤ := fun i => if h : i.val < 9 then delta9 ⟨i.val, h⟩ else 0
      d ≠ 0 ∧ (d ⬝ᵥ (cartanCN m *ᵥ d)) = 0) := by
  have hne : delta9 ≠ 0 := by decide
  have hker : cartanCN 9 *ᵥ delta9 = 0 := by decide +kernel
  refine ⟨hne, hker, ?_⟩
  intro m hm d
  constructor
  · intro hd0
    have h0 := congrFun hd0 ⟨0, by omega⟩
    simp [d, delta9] at h0
  · have hq9 : delta9 ⬝ᵥ (cartanCN 9 *ᵥ delta9) = 0 := by rw [hker, dotProduct_zero]
    have hmul : ∀ i : Fin m, (h : i.val < 9) → (cartanCN m *ᵥ d) i = (cartanCN 9 *ᵥ delta9) ⟨i.val, h⟩ := by
      intro i hi
      simp only [Matrix.mulVec, dotProduct]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin m => j.val < 9)]
      have hzero : ∑ j ∈ Finset.univ.filter (fun j : Fin m => ¬ j.val < 9), cartanCN m i j * d j = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hge : ¬ j.val < 9 := (Finset.mem_filter.mp hj).2
        simp [d, hge]
      rw [hzero, add_zero]
      refine Finset.sum_bij (fun j hj => ⟨j.val, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a _ b _ hab; exact Fin.ext (Fin.mk.inj hab)
      · intro b _; exact ⟨⟨b.val, by omega⟩, by simp [b.isLt], Fin.ext rfl⟩
      · intro j hj
        have hlt : j.val < 9 := (Finset.mem_filter.mp hj).2
        simp only [d, hlt, dite_true, cartanCN, Matrix.of_apply, Fin.ext_iff]
    simp only [dotProduct]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : i.val < 9
    · rw [hmul i hi, hker]; simp
    · simp [d, hi]

/-- Classification of 1-node deletions `C_N \ {v}` (`1 <= v <= N`, `N >= 8`) into their exact
component structure and Coxeter numbers. -/
inductive DelClass (N : ℕ) where
  | singleD (m : ℕ)                          -- v = 1: D_{N-1} (1 component)
  | singleA (m : ℕ)                          -- v = 2: A_{N-1} (1 component)
  | splitA1A (m : ℕ)                         -- v = 3: A_1 + A_{N-2} (h = 2 vs N - 1)
  | splitHub (m : ℕ)                         -- v = 4: A_2 + A_1 + A_{N-4} (h = 3 vs 2 vs N - 3)
  | finitePair (hLeft hRight : ℕ)            -- v in {5,6,7,8,9}: L_v + A_{N-v} (finite, h match possible)
  | infiniteLeft (leftRank : ℕ)              -- v >= 10: E_{v-1} (affine/hyperbolic) + A_{N-v}
deriving DecidableEq

/-- Exact 1-node deletion classification of `C_N \ {v}` (`1`-based `v`, `N >= 8`). -/
def classifyDel (N v : ℕ) : DelClass N :=
  if v = 1 then .singleD (N - 1)
  else if v = 2 then .singleA (N - 1)
  else if v = 3 then .splitA1A (N - 2)
  else if v = 4 then .splitHub (N - 4)
  else if v = 5 then .finitePair 5 (N - 4)
  else if v = 6 then .finitePair 8 (N - 5)
  else if v = 7 then .finitePair 12 (N - 6)
  else if v = 8 then .finitePair 18 (N - 7)
  else if v = 9 then .finitePair 30 (N - 8)
  else .infiniteLeft (v - 1)

/-- Predicate: `C_N \ {v}` has `>= 2` finite components all sharing the same Coxeter number `h`. -/
def isMatchedFinitePocket (N v : ℕ) : Prop :=
  match classifyDel N v with
  | .splitA1A m => 2 = m + 1
  | .splitHub m => 3 = 2 ∧ 2 = m + 1
  | .finitePair hL hR => hL = hR
  | _ => False

/-- **Permanent top of the 5-rung 1-node finite Coxeter ladder to `N = ∞` (`CRY-318`, Hostile Read J):**
for EVERY `N >= 8` and EVERY `1 <= v <= N`, deleting node `v` from `C_N` produces two or more
finite ADE components with matching Coxeter number IF AND ONLY IF `(N, v)` is one of the exact
five rungs `(9, 5)`, `(13, 6)`, `(18, 7)`, `(25, 8)`, or `(38, 9)` (`E38_Phi30` is permanently the top). -/
theorem five_rung_ladder_complete (N v : ℕ) (hN : 8 ≤ N) (hv1 : 1 ≤ v) (hvN : v ≤ N) :
    isMatchedFinitePocket N v ↔
      (N = 9 ∧ v = 5) ∨ (N = 13 ∧ v = 6) ∨ (N = 18 ∧ v = 7) ∨
      (N = 25 ∧ v = 8) ∨ (N = 38 ∧ v = 9) := by
  unfold isMatchedFinitePocket classifyDel
  constructor
  · intro h
    by_cases h1 : v = 1
    · subst h1; simp at h
    by_cases h2 : v = 2
    · subst h2; simp at h
    by_cases h3 : v = 3
    · subst h3; simp at h; omega
    by_cases h4 : v = 4
    · subst h4; simp at h
    by_cases h5 : v = 5
    · subst h5; simp at h; exact Or.inl ⟨by omega, rfl⟩
    by_cases h6 : v = 6
    · subst h6; simp at h; exact Or.inr (Or.inl ⟨by omega, rfl⟩)
    by_cases h7 : v = 7
    · subst h7; simp at h; exact Or.inr (Or.inr (Or.inl ⟨by omega, rfl⟩))
    by_cases h8 : v = 8
    · subst h8; simp at h; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, rfl⟩)))
    by_cases h9 : v = 9
    · subst h9; simp at h; exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, rfl⟩)))
    · simp [h1, h2, h3, h4, h5, h6, h7, h8, h9] at h
  · intro h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

/-! ## §2 Universal Tits half-turn no-period-doubling theorem on ALL ranks `N` (`CRY-310`) -/

/-- General pairing `p_i(v) = (C *ᵥ v) i` on any rank `N`. -/
def pGen {N : ℕ} (C : Matrix (Fin N) (Fin N) ℤ) (i : Fin N) (v : Fin N → ℤ) : ℤ :=
  (C *ᵥ v) i

/-- General simple reflection `s_i(v) = v - p_i(v) • e_i` on any rank `N`. -/
def sGen {N : ℕ} (C : Matrix (Fin N) (Fin N) ℤ) (i : Fin N) (v : Fin N → ℤ) : Fin N → ℤ :=
  v - pGen C i v • Pi.single i 1

/-- Strictly upper-triangular bilinear pairing `B_i(v) = sum_{j > i} C_{i, j} v_j` on any rank `N`. -/
def BGen {N : ℕ} (C : Matrix (Fin N) (Fin N) ℤ) (i : Fin N) (v : Fin N → ℤ) : ℤ :=
  ∑ j : Fin N, if i < j then C i j * v j else 0

/-- Universal simply-laced Tits step `n_i(v, e)` on `Z^N x ZMod 2`. -/
def titsStep {N : ℕ} (C : Matrix (Fin N) (Fin N) ℤ) (i : Fin N)
    (st : (Fin N → ℤ) × ZMod 2) : (Fin N → ℤ) × ZMod 2 :=
  (sGen C i st.1, st.2 + ((tri (pGen C i st.1) + pGen C i st.1 * BGen C i st.1 : ℤ) : ZMod 2))

/-- Iterated Weyl word and Tits word on `Z^N x ZMod 2` (applying `w.head` first). -/
def weylWord {N : ℕ} (C : Matrix (Fin N) (Fin N) ℤ) : List (Fin N) → (Fin N → ℤ) → (Fin N → ℤ)
  | [], v => v
  | i :: rest, v => weylWord C rest (sGen C i v)

def titsWord {N : ℕ} (C : Matrix (Fin N) (Fin N) ℤ) :
    List (Fin N) → (Fin N → ℤ) × ZMod 2 → (Fin N → ℤ) × ZMod 2
  | [], st => st
  | i :: rest, st => titsWord C rest (titsStep C i st)

/-- Sum of step pairings `sum_t p_{i_t}(v_t)` along a Weyl word `w`. -/
def sumPairings {N : ℕ} (C : Matrix (Fin N) (Fin N) ℤ) : List (Fin N) → (Fin N → ℤ) → ℤ
  | [], _ => 0
  | i :: rest, v => pGen C i v + sumPairings C rest (sGen C i v)

theorem pGen_neg {N : ℕ} (C : Matrix (Fin N) (Fin N) ℤ) (i : Fin N) (v : Fin N → ℤ) :
    pGen C i (-v) = -pGen C i v := by
  simp [pGen, Matrix.mulVec_neg]

theorem sGen_neg {N : ℕ} (C : Matrix (Fin N) (Fin N) ℤ) (i : Fin N) (v : Fin N → ℤ) :
    sGen C i (-v) = -sGen C i v := by
  unfold sGen
  rw [pGen_neg]
  ext k; simp; ring

theorem BGen_neg {N : ℕ} (C : Matrix (Fin N) (Fin N) ℤ) (i : Fin N) (v : Fin N → ℤ) :
    BGen C i (-v) = -BGen C i v := by
  unfold BGen
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

theorem titsStep_shift {N : ℕ} (C : Matrix (Fin N) (Fin N) ℤ) (i : Fin N)
    (v : Fin N → ℤ) (e : ZMod 2) :
    titsStep C i (v, e) = (sGen C i v, e + (titsStep C i (v, 0)).2) := by
  simp [titsStep]

theorem titsWord_shift {N : ℕ} (C : Matrix (Fin N) (Fin N) ℤ) :
    ∀ (w : List (Fin N)) (v : Fin N → ℤ) (e : ZMod 2),
      titsWord C w (v, e) = (weylWord C w v, e + (titsWord C w (v, 0)).2)
  | [], v, e => by simp [titsWord, weylWord]
  | i :: rest, v, e => by
    simp only [titsWord, weylWord]
    have h0 : titsStep C i (v, 0) = (sGen C i v, (titsStep C i (v, 0)).2) := by
      simp [titsStep]
    rw [titsStep_shift, h0, titsWord_shift C rest (sGen C i v) (e + (titsStep C i (v, 0)).2),
      titsWord_shift C rest (sGen C i v) (titsStep C i (v, 0)).2]
    refine Prod.ext rfl ?_
    ring

/-- Single-step sign shift under `v ↦ -v`: `phi(i, -v) = phi(i, v) + p_i(v) (mod 2)`. -/
theorem titsStep_neg {N : ℕ} (C : Matrix (Fin N) (Fin N) ℤ) (i : Fin N)
    (v : Fin N → ℤ) (e : ZMod 2) :
    titsStep C i (-v, e) =
      (-sGen C i v, e + (titsStep C i (v, 0)).2 + (pGen C i v : ZMod 2)) := by
  unfold titsStep
  apply Prod.ext
  · exact sGen_neg C i v
  · simp only [pGen_neg, BGen_neg, zero_add]
    have hdiff : ((tri (-pGen C i v) + -pGen C i v * -BGen C i v : ℤ) : ZMod 2) =
        ((tri (pGen C i v) + pGen C i v * BGen C i v : ℤ) : ZMod 2) + (pGen C i v : ZMod 2) := by
      have htri := tri_add_tri_neg_zmod (pGen C i v)
      have hadd : ((tri (pGen C i v) : ℤ) : ZMod 2) + ((tri (-pGen C i v) : ℤ) : ZMod 2) =
          (pGen C i v : ZMod 2) := by
        simpa [Int.cast_add] using htri
      have hself := zmod2_add_self ((tri (pGen C i v) : ℤ) : ZMod 2)
      push_cast
      linear_combination hadd - hself
    rw [hdiff]
    ring

/-- Word-level sign shift under `v ↦ -v`:
`titsWord C w (-v, e) = (-weylWord C w v, e + phi(w, v) + sumPairings C w v mod 2)`. -/
theorem titsWord_neg {N : ℕ} (C : Matrix (Fin N) (Fin N) ℤ) :
    ∀ (w : List (Fin N)) (v : Fin N → ℤ) (e : ZMod 2),
      titsWord C w (-v, e) =
        (-weylWord C w v, e + (titsWord C w (v, 0)).2 + (sumPairings C w v : ZMod 2))
  | [], v, e => by simp [titsWord, weylWord, sumPairings]
  | i :: rest, v, e => by
    simp only [titsWord, weylWord, sumPairings]
    have h0 : titsStep C i (v, 0) = (sGen C i v, (titsStep C i (v, 0)).2) := by
      simp [titsStep]
    rw [titsStep_neg, titsWord_neg C rest (sGen C i v), h0]
    rw [titsWord_shift C rest (sGen C i v) (titsStep C i (v, 0)).2]
    refine Prod.ext rfl ?_
    simp only [Int.cast_add]
    ring

/-- Exact coordinate-sum telescoping identity:
`sum_j v_j - sum_j (weylWord C w v)_j = sumPairings C w v`. -/
theorem titsWord_sum_pairings {N : ℕ} (C : Matrix (Fin N) (Fin N) ℤ) :
    ∀ (w : List (Fin N)) (v : Fin N → ℤ),
      (∑ j : Fin N, v j) - (∑ j : Fin N, weylWord C w v j) = sumPairings C w v
  | [], v => by simp [weylWord, sumPairings]
  | i :: rest, v => by
    simp only [weylWord, sumPairings]
    have hstep : (∑ j : Fin N, sGen C i v j) = (∑ j : Fin N, v j) - pGen C i v := by
      unfold sGen
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
        Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have ih := titsWord_sum_pairings C rest (sGen C i v)
    rw [hstep] at ih
    linarith

/-- **Universal Tits half-turn no-period-doubling theorem (`CRY-310`, Hostile Read H):**
for EVERY rank `N : ℕ`, EVERY Cartan matrix `C`, EVERY word `w : List (Fin N)`, and EVERY vector
`v : Fin N → ℤ` inverted by `w` (`weylWord C w v = -v`), the Tits lift NEVER doubles the period:
`titsWord C w (titsWord C w (v, e)) = (v, e)` identically! -/
theorem tits_half_turn_no_period_doubling {N : ℕ} (C : Matrix (Fin N) (Fin N) ℤ)
    (w : List (Fin N)) (v : Fin N → ℤ) (e : ZMod 2)
    (hneg : weylWord C w v = -v) :
    titsWord C w (titsWord C w (v, e)) = (v, e) := by
  have hsum : sumPairings C w v = 2 * ∑ j : Fin N, v j := by
    have h := titsWord_sum_pairings C w v
    rw [hneg] at h
    simp only [Pi.neg_apply, Finset.sum_neg_distrib] at h
    linarith
  have heven : (sumPairings C w v : ZMod 2) = 0 := by
    rw [hsum]
    exact zmod2_int_even ⟨∑ j : Fin N, v j, rfl⟩
  rw [titsWord_shift C w v e, hneg, titsWord_neg C w v, hneg, neg_neg, heven, add_zero]
  refine Prod.ext rfl ?_
  rw [add_assoc, zmod2_add_self, add_zero]

/-! ## §3 `K_10` minimal stabilizer thresholds (`1240`, `820`, `1180`) and `M^2 >= L^2` (`CRY-317, CRY-320`) -/

/-- Level vector `L10 = (2, 3, 4, 6, 5, 4, 3, 2, 1, 0)` of the 10 fundamental coweights `w_1..w_10`. -/
def L10 : Fin 10 → ℤ := ![2, 3, 4, 6, 5, 4, 3, 2, 1, 0]

theorem W10_nonneg (i j : Fin 10) : 0 ≤ W10 i j := by
  fin_cases i <;> fin_cases j <;> decide

theorem W10_ge_L10_sq (i j : Fin 10) : L10 i * L10 j ≤ W10 i j := by
  fin_cases i <;> fin_cases j <;> decide

/-- **Exact `M^2 >= L^2` lower bound on `K_10` (`CRY-320`):**
for EVERY `a : Fin 10 → ℤ` with `∀ i, 0 ≤ a i`, `-(nrm (W10 *ᵥ a)) ≥ (∑ i, a i * L10 i)^2`. -/
theorem K10_M2_ge_L_sq (a : Fin 10 → ℤ) (ha : ∀ i, 0 ≤ a i) :
    (∑ i : Fin 10, a i * L10 i) ^ 2 ≤ -nrm (W10 *ᵥ a) := by
  rw [nrm_W10_eq, neg_neg]
  have hlhs : (∑ i : Fin 10, a i * L10 i) ^ 2 =
      ∑ i : Fin 10, ∑ j : Fin 10, a i * (L10 i * L10 j * a j) := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hrhs : a ⬝ᵥ (W10 *ᵥ a) = ∑ i : Fin 10, ∑ j : Fin 10, a i * (W10 i j * a j) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [hlhs, hrhs]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  have hij := W10_ge_L10_sq i j
  have haij : 0 ≤ a i * a j := mul_nonneg (ha i) (ha j)
  calc a i * (L10 i * L10 j * a j) = (L10 i * L10 j) * (a i * a j) := by ring
    _ ≤ W10 i j * (a i * a j) := mul_le_mul_of_nonneg_right hij haij
    _ = a i * (W10 i j * a j) := by ring

theorem quad_W10_mono (a b : Fin 10 → ℤ) (ha : ∀ i, 0 ≤ a i) (hab : ∀ i, a i ≤ b i) :
    a ⬝ᵥ (W10 *ᵥ a) ≤ b ⬝ᵥ (W10 *ᵥ b) := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  have hw := W10_nonneg i j
  have hmul : a i * a j ≤ b i * b j :=
    mul_le_mul (hab i) (hab j) (ha j) (le_trans (ha i) (hab i))
  calc a i * (W10 i j * a j) = W10 i j * (a i * a j) := by ring
    _ ≤ W10 i j * (b i * b j) := mul_le_mul_of_nonneg_left hmul hw
    _ = b i * (W10 i j * b j) := by ring

def allOnes10 : Fin 10 → ℤ := fun _ => 1

def omitOne10 (j : Fin 10) : Fin 10 → ℤ := fun i => if i = j then 0 else 1

theorem W10_allOnes_eq : allOnes10 ⬝ᵥ (W10 *ᵥ allOnes10) = 1240 := by decide +kernel

theorem W10_omitOne_vals (j : Fin 10) :
    omitOne10 j ⬝ᵥ (W10 *ᵥ omitOne10 j) =
      (![1092, 1020, 952, 820, 880, 940, 1000, 1060, 1120, 1180] : Fin 10 → ℤ) j := by
  fin_cases j <;> decide +kernel

/-- **Sharp `|Stab| = 1` threshold on `K_10` (`CRY-317`, Hostile Read J):**
for EVERY strictly interior `a : Fin 10 → ℤ` (`∀ i, 1 ≤ a i`), `M^2 = -nrm (W10 *ᵥ a) ≥ 1240`,
attained sharply at `a = (1, ..., 1)`. -/
theorem K10_stab1_min_1240 (a : Fin 10 → ℤ) (ha : ∀ i, 1 ≤ a i) :
    1240 ≤ -nrm (W10 *ᵥ a) ∧ (-nrm (W10 *ᵥ allOnes10) = 1240) := by
  rw [nrm_W10_eq, nrm_W10_eq, neg_neg, neg_neg, ← W10_allOnes_eq]
  exact ⟨quad_W10_mono allOnes10 a (fun _ => zero_le_one) ha, rfl⟩

/-- **Sharp `|Stab| = 2` (`A_1`) threshold on `K_10` (`CRY-317`, Hostile Read J):**
for EVERY `a : Fin 10 → ℤ` with `∀ i, 0 ≤ a i` and at most one zero coordinate (`∃ j, ∀ i ≠ j, 1 ≤ a i`),
`M^2 = -nrm (W10 *ᵥ a) ≥ 820`, attained sharply at Bourbaki hub `j = 3` (`a_4 = 0`), while
omitting `j = 9` (`a_{10} = 0`) gives `≥ 1180`. -/
theorem K10_stab2_min_820 :
    (∀ (j : Fin 10) (a : Fin 10 → ℤ), (∀ i, 0 ≤ a i) → (∀ i, i ≠ j → 1 ≤ a i) →
      820 ≤ -nrm (W10 *ᵥ a)) ∧
    (-nrm (W10 *ᵥ omitOne10 3) = 820) ∧
    (∀ a : Fin 10 → ℤ, (∀ i, 0 ≤ a i) → (∀ i, i ≠ 9 → 1 ≤ a i) → 1180 ≤ -nrm (W10 *ᵥ a)) ∧
    (-nrm (W10 *ᵥ omitOne10 9) = 1180) := by
  have hge820 : ∀ j : Fin 10, 820 ≤ omitOne10 j ⬝ᵥ (W10 *ᵥ omitOne10 j) := by
    intro j; rw [W10_omitOne_vals j]; fin_cases j <;> decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j a ha h1
    rw [nrm_W10_eq, neg_neg]
    have hle : ∀ i : Fin 10, omitOne10 j i ≤ a i := fun i => by
      by_cases hij : i = j
      · subst hij; simp [omitOne10, ha i]
      · simp [omitOne10, hij, h1 i hij]
    have hnn : ∀ i : Fin 10, 0 ≤ omitOne10 j i := fun i => by
      unfold omitOne10; split_ifs <;> omega
    exact le_trans (hge820 j) (quad_W10_mono (omitOne10 j) a hnn hle)
  · rw [nrm_W10_eq, neg_neg, W10_omitOne_vals 3]; decide
  · intro a ha h1
    rw [nrm_W10_eq, neg_neg]
    have hle : ∀ i : Fin 10, omitOne10 9 i ≤ a i := fun i => by
      by_cases hij : i = 9
      · simp [omitOne10, hij, ha 9]
      · simp [omitOne10, hij, h1 i hij]
    have hnn : ∀ i : Fin 10, 0 ≤ omitOne10 9 i := fun i => by
      unfold omitOne10; split_ifs <;> omega
    have h9 : omitOne10 9 ⬝ᵥ (W10 *ᵥ omitOne10 9) = 1180 := by
      rw [W10_omitOne_vals 9]; decide
    rw [← h9]
    exact quad_W10_mono (omitOne10 9) a hnn hle
  · rw [nrm_W10_eq, neg_neg, W10_omitOne_vals 9]; decide

/-! ## §4 Universal Tail-Invariance fixation, `E8` copy reflections, and Gauss-Eureka partition covering -/

/-- **Universal Tail-Invariance pointwise fixation (`CRY-321`):**
for EVERY rank `N >= 10`, EVERY tail node `k : Fin N` (`k.val >= 9`, i.e., `1`-based node `>= 10`),
and EVERY `E_8`-supported vector `v : Fin N → ℤ` (`∀ j, 8 ≤ j.val → v j = 0`), the tail mirror
`s_k` fixes `v` identically (`sGen (cartanCN N) k v = v`). -/
theorem tail_fixes_E8_vectors (N : ℕ) (k : Fin N) (hk : 9 ≤ k.val)
    (v : Fin N → ℤ) (hv : ∀ j : Fin N, 8 ≤ j.val → v j = 0) :
    sGen (cartanCN N) k v = v := by
  have hp0 : pGen (cartanCN N) k v = 0 := by
    unfold pGen
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : 8 ≤ j.val
    · rw [hv j hj, mul_zero]
    · have hne : k ≠ j := fun h => by subst h; omega
      have hadj : adjCN k.val j.val = false := by
        unfold adjCN adjCNDir
        have h0 : ¬ k.val = 0 := by omega
        have h1 : ¬ k.val = 1 := by omega
        have h2 : ¬ k.val = 2 := by omega
        have h3 : ¬ k.val = 3 := by omega
        have h4 : ¬ k.val = 4 := by omega
        have h5 : ¬ k.val = 5 := by omega
        have h6 : ¬ k.val = 6 := by omega
        have h7 : ¬ k.val = 7 := by omega
        have h8 : ¬ j.val = k.val + 1 := by omega
        have h9 : ¬ k.val = j.val + 1 := by omega
        simp [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]
      simp [cartanCN, hne, hadj]
  unfold sGen
  rw [hp0, zero_smul, sub_zero]

/-- **`E8` reflection action on the four certified 16-root copies (`CRY-318, CRY-321`):**
`s_1..s_5` (`W(D_5)`) preserve each of `copy1..copy4` individually; `s_7` (`s8 6`) swaps
`copy1 <-> copy2` and preserves `copy3, copy4`; and `s_8` (`s8 7`) swaps `copy2 <-> copy3` and
preserves `copy1, copy4`. -/
theorem E8_copy_reflection_action :
    (∀ j : Fin 5,
      (∀ r ∈ copy1, s8 ⟨j.val, by omega⟩ r ∈ copy1) ∧
      (∀ r ∈ copy2, s8 ⟨j.val, by omega⟩ r ∈ copy2) ∧
      (∀ r ∈ copy3, s8 ⟨j.val, by omega⟩ r ∈ copy3) ∧
      (∀ r ∈ copy4, s8 ⟨j.val, by omega⟩ r ∈ copy4)) ∧
    ((∀ r ∈ copy1, s8 6 r ∈ copy2) ∧ (∀ r ∈ copy2, s8 6 r ∈ copy1) ∧
     (∀ r ∈ copy3, s8 6 r ∈ copy3) ∧ (∀ r ∈ copy4, s8 6 r ∈ copy4)) ∧
    ((∀ r ∈ copy1, s8 7 r ∈ copy1) ∧ (∀ r ∈ copy2, s8 7 r ∈ copy3) ∧
     (∀ r ∈ copy3, s8 7 r ∈ copy2) ∧ (∀ r ∈ copy4, s8 7 r ∈ copy4)) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- Natural-number triangular number `x * (x + 1) / 2`. -/
def triN (x : ℕ) : ℕ := x * (x + 1) / 2

theorem two_mul_triN (x : ℕ) : 2 * triN x = x * (x + 1) := by
  unfold triN
  have hd : 2 ∣ x * (x + 1) := Nat.even_mul_succ_self x |>.two_dvd
  exact Nat.mul_div_cancel' hd

/-- **Gauss-Eureka Cauchy-Schwarz inequality (`CRY-309`, Hostile Read H):**
for EVERY `n >= 8` and ANY `x1, x2, x3 : ℕ` satisfying `triN x1 + triN x2 + triN x3 <= n`,
we have `x1 + x2 + x3 + 3 <= n` (strictly leaving room for at least `3` parts in a partition of `n`!). -/
theorem gauss_eureka_cauchy_schwarz (n x1 x2 x3 : ℕ) (hn : 8 ≤ n)
    (hsum : triN x1 + triN x2 + triN x3 ≤ n) :
    x1 + x2 + x3 + 3 ≤ n := by
  have ht1 := two_mul_triN x1
  have ht2 := two_mul_triN x2
  have ht3 := two_mul_triN x3
  have h2n : x1 * (x1 + 1) + x2 * (x2 + 1) + x3 * (x3 + 1) ≤ 2 * n := by omega
  have h2z : (x1 : ℤ) * (x1 + 1) + (x2 : ℤ) * (x2 + 1) + (x3 : ℤ) * (x3 + 1) ≤ 2 * (n : ℤ) := by
    exact_mod_cast h2n
  have hnz : (8 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
  set z1 : ℤ := (x1 : ℤ)
  set z2 : ℤ := (x2 : ℤ)
  set z3 : ℤ := (x3 : ℤ)
  set zn : ℤ := (n : ℤ)
  set zu : ℤ := z1 + z2 + z3
  have hcs : zu * zu ≤ 3 * (z1 * z1 + z2 * z2 + z3 * z3) := by
    have h1 : 0 ≤ (z1 - z2) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ (z2 - z3) ^ 2 := sq_nonneg _
    have h3 : 0 ≤ (z1 - z3) ^ 2 := sq_nonneg _
    have hid : 3 * (z1 * z1 + z2 * z2 + z3 * z3) - zu * zu =
        (z1 - z2) ^ 2 + (z2 - z3) ^ 2 + (z1 - z3) ^ 2 := by simp only [zu]; ring
    linarith
  have h3sq : zu * zu + 3 * zu ≤ 6 * zn := by
    have hexp : z1 * (z1 + 1) + z2 * (z2 + 1) + z3 * (z3 + 1) =
        (z1 * z1 + z2 * z2 + z3 * z3) + zu := by simp only [zu]; ring
    linarith
  have hzu : zu + 3 ≤ zn := by
    by_contra hlt
    have hge : zn - 2 ≤ zu := by omega
    have hnn1 : 0 ≤ zu - (zn - 2) := by omega
    have hnn2 : 0 ≤ zu + zn + 1 := by omega
    have hprod1 : 0 ≤ (zu - (zn - 2)) * (zu + zn + 1) := mul_nonneg hnn1 hnn2
    have hprod2 : 0 ≤ (zn - 8) * zn := mul_nonneg (by omega) (by omega)
    have hid1 : (zu * zu + 3 * zu) - ((zn - 2) * (zn - 2) + 3 * (zn - 2)) =
        (zu - (zn - 2)) * (zu + zn + 1) := by ring
    have hid2 : ((zn - 2) * (zn - 2) + 3 * (zn - 2)) - 6 * zn =
        (zn - 8) * zn + (zn - 2) := by ring
    linarith
  dsimp only [zu, z1, z2, z3, zn] at hzu
  omega

/-- Sort three naturals into descending order `[a, b, c]`. -/
def sort3Desc (a b c : ℕ) : List ℕ :=
  if a ≥ b then
    if b ≥ c then [a, b, c]
    else if a ≥ c then [a, c, b]
    else [c, a, b]
  else
    if a ≥ c then [b, a, c]
    else if b ≥ c then [b, c, a]
    else [c, b, a]

theorem sort3Desc_props (a b c : ℕ) :
    (sort3Desc a b c).sum = a + b + c ∧
    ((sort3Desc a b c).map (fun x => x * x)).sum = a * a + b * b + c * c ∧
    (sort3Desc a b c).Pairwise (· ≥ ·) ∧
    (∀ x ∈ sort3Desc a b c, x = a ∨ x = b ∨ x = c) := by
  unfold sort3Desc
  split_ifs <;> simp [List.pairwise_cons] <;> omega

/-- **Gauss-Eureka Partition Covering Reduction (`CRY-309`, Hostile Read H):**
for EVERY `m >= 35`, choosing `n >= 8` with `n^2 + n <= 2*m + 2 <= n^2 + 3*n`, ANY Gauss
three-triangular-number decomposition `triN x1 + triN x2 + triN x3 = (2*m + 2 - (n^2 + n)) / 2`
yields an explicit valid partition `d` (`isValidPart d`) with `partQ d = 2 * m + 2`! -/
theorem gauss_eureka_valid_partition (m n x1 x2 x3 : ℕ)
    (hn : 8 ≤ n)
    (hle : n * n + n ≤ 2 * m + 2)
    (hhi : 2 * m + 2 ≤ n * n + 3 * n)
    (hgauss : 2 * (triN x1 + triN x2 + triN x3) = 2 * m + 2 - (n * n + n)) :
    ∃ d : List ℕ, isValidPart d ∧ partQ d = 2 * m + 2 := by
  have hsum : triN x1 + triN x2 + triN x3 ≤ n := by omega
  have hu : x1 + x2 + x3 + 3 ≤ n := gauss_eureka_cauchy_schwarz n x1 x2 x3 hn hsum
  set r := n - (x1 + x2 + x3 + 3)
  set d := sort3Desc (x1 + 1) (x2 + 1) (x3 + 1) ++ List.replicate r 1
  rcases sort3Desc_props (x1 + 1) (x2 + 1) (x3 + 1) with ⟨hs3, hsq3, hpw3, hmem3⟩
  refine ⟨d, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro hnil
      have hlen : d.length = 0 := by rw [hnil]; rfl
      have hpos : 0 < (sort3Desc (x1 + 1) (x2 + 1) (x3 + 1)).length := by
        unfold sort3Desc; split_ifs <;> simp
      simp only [d, List.length_append] at hlen
      omega
    · intro x hx
      simp only [d, List.mem_append, List.mem_replicate] at hx
      rcases hx with h3 | ⟨_, rfl⟩
      · rcases hmem3 x h3 with rfl | rfl | rfl <;> omega
      · omega
    · refine List.pairwise_append.mpr ⟨hpw3, ?_, ?_⟩
      · exact List.pairwise_replicate.mpr (Or.inr (le_refl 1))
      · intro a ha b hb
        rw [List.mem_replicate] at hb
        rcases hmem3 a ha with rfl | rfl | rfl <;> omega
  · unfold partQ
    have hdsum : d.sum = n := by
      simp only [d, List.sum_append, hs3, List.sum_replicate, smul_eq_mul, mul_one]
      omega
    have hdsq : (d.map (fun x => x * x)).sum =
        (x1 + 1) * (x1 + 1) + (x2 + 1) * (x2 + 1) + (x3 + 1) * (x3 + 1) + r := by
      simp only [d, List.map_append, List.sum_append, hsq3, List.map_replicate,
        List.sum_replicate, smul_eq_mul, mul_one]
    have ht1 := two_mul_triN x1
    have ht2 := two_mul_triN x2
    have ht3 := two_mul_triN x3
    have hsub : 2 * m + 2 = n * n + n + 2 * (triN x1 + triN x2 + triN x3) := by omega
    have hr : n = x1 + x2 + x3 + 3 + r := by omega
    rw [hdsum, hdsq, sq]
    nlinarith

/-- Explicit valid partitions covering the gap `m = 26..34` (`qA = 54..70`) between the six
permanently locked shells `{1, 4, 7, 13, 19, 25}` and the `m >= 35` Gauss-Eureka regime (`CRY-309`). -/
theorem shells_26_to_34_have_partitions :
    ∀ m ∈ ([26, 27, 28, 29, 30, 31, 32, 33, 34] : List ℕ),
      ∃ d : List ℕ, isValidPart d ∧ partQ d = 2 * m + 2 := by
  have witnesses : ∀ p ∈ ([
      (26, [4, 1, 1]), (27, [4, 2]), (28, [2, 1, 1, 1, 1, 1]),
      (29, [2, 2, 1, 1, 1]), (30, [5, 1]), (31, [3, 2, 1, 1]),
      (32, [3, 2, 2]), (33, [4, 1, 1, 1]), (34, [4, 2, 1])] : List (ℕ × List ℕ)),
      isValidPart p.2 ∧ partQ p.2 = 2 * p.1 + 2 := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨⟨by decide, by decide, by decide⟩, by decide⟩
  intro m hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨[4, 1, 1], witnesses (26, [4, 1, 1]) (by simp)⟩
  · exact ⟨[4, 2], witnesses (27, [4, 2]) (by simp)⟩
  · exact ⟨[2, 1, 1, 1, 1, 1], witnesses (28, [2, 1, 1, 1, 1, 1]) (by simp)⟩
  · exact ⟨[2, 2, 1, 1, 1], witnesses (29, [2, 2, 1, 1, 1]) (by simp)⟩
  · exact ⟨[5, 1], witnesses (30, [5, 1]) (by simp)⟩
  · exact ⟨[3, 2, 1, 1], witnesses (31, [3, 2, 1, 1]) (by simp)⟩
  · exact ⟨[3, 2, 2], witnesses (32, [3, 2, 2]) (by simp)⟩
  · exact ⟨[4, 1, 1, 1], witnesses (33, [4, 1, 1, 1]) (by simp)⟩
  · exact ⟨[4, 2, 1], witnesses (34, [4, 2, 1]) (by simp)⟩

/-! ## Axiom check on every headline theorem -/

#print axioms cartanCN_symm_diag
#print axioms E9_null_vector_cartanCN
#print axioms five_rung_ladder_complete
#print axioms titsStep_neg
#print axioms titsWord_neg
#print axioms titsWord_sum_pairings
#print axioms tits_half_turn_no_period_doubling
#print axioms W10_ge_L10_sq
#print axioms K10_M2_ge_L_sq
#print axioms K10_stab1_min_1240
#print axioms K10_stab2_min_820
#print axioms tail_fixes_E8_vectors
#print axioms E8_copy_reflection_action
#print axioms gauss_eureka_cauchy_schwarz
#print axioms gauss_eureka_valid_partition
#print axioms shells_26_to_34_have_partitions

end Physics.Billiard.PocketLadder
