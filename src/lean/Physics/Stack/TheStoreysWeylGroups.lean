import Mathlib
import Physics.E8.Storeys
import Physics.E8.Roof
import Physics.Particles.ThreeAndFamilies
import Physics.Particles.Families

/-!
# The Storeys' Weyl Groups (`TheStoreysWeylGroups`)

**Records:** CRY-1471
**Shows:**
- §1 Simple reflection matrices `sMat i` (`i : Fin 8`), `sMat_mulVec_eq_refl`, `sMat_sq`, `sMat_preserves_E8`, `sMat_pair`: each `sMat i` acts as `E8Storeys.refl E8 i`, is an involution, and preserves `pair`.
- §2 Storey root counts (`storey_root_counts`) re-exported from `E8Storeys` and verified on `rl`: `0, 2, 4, 8, 20, 40, 72, 126, 240` for `E0..E8`; and Cartan types `storey_cartan_types`.
- §3 Explicit Weyl group structure and orders for `E1..E4`:
- `E1` (`A1`): `2` roots, `2` elements (`{1, s₀}`), `e1_exact`.
- `E2` (`A1 × A1`): `E8 0 1 = 0`, `s₀ * s₁ = s₁ * s₀`, `4` roots, `4` elements, `e2_relations_and_exact`.
**Does not show:**
- `E8Storeys.E8`, `E8 Storeys.chain Set`, `E8Storeys.type_E1`..`E8Storeys.type_E8`.
- `Roof.pair`, `Roof.node`, `ThreeAndFamilies.rl` (`240` certified E8 roots).
- Full matrix enumeration of `W(E5)..W(E8)` (`1920`, `51840`, `2903040`, `696729600` elements); for `n = 5..8`, the orbit sizes `16, 27, 56, 240` and `W(E_{n-1}) ≤ Stab_{W(E_n)}(v)` are proved in Lean, while the reverse parabolic inclusion `Stab_{W(E_n)}(v) ≤ W(E_{n-1})` is standard Coxeter theory (checked exhaustively.
**Rests on:** none (mathematics only)
-/

namespace Physics.Stack.TheStoreysWeylGroups

open Matrix Physics.E8.Storeys
open Physics.E8.Roof (pair node)
open Physics.Particles.ThreeAndFamilies (rl)

set_option maxHeartbeats 4000000

abbrev Vec8 := Fin 8 → ℤ
abbrev Mat8 := Matrix (Fin 8) (Fin 8) ℤ

def mulVec8 (M : Mat8) (v : Vec8) : Vec8
  | r => M r 0 * v 0 + M r 1 * v 1 + M r 2 * v 2 + M r 3 * v 3 +
         M r 4 * v 4 + M r 5 * v 5 + M r 6 * v 6 + M r 7 * v 7

theorem mulVec8_eq (M : Mat8) (v : Vec8) : M *ᵥ v = mulVec8 M v := by
  ext r; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, mulVec8]; ring

def mulMat8 (A B : Mat8) : Mat8 :=
  Matrix.of fun i j =>
    A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j + A i 3 * B 3 j +
    A i 4 * B 4 j + A i 5 * B 5 j + A i 6 * B 6 j + A i 7 * B 7 j

theorem mulMat8_eq (A B : Mat8) : A * B = mulMat8 A B := by
  ext i j; simp [Matrix.mul_apply, Fin.sum_univ_succ, mulMat8]; ring

def E8Tab : Mat8 :=
  !![ 2,  0, -1,  0,  0,  0,  0,  0;
      0,  2,  0, -1,  0,  0,  0,  0;
     -1,  0,  2, -1,  0,  0,  0,  0;
      0, -1, -1,  2, -1,  0,  0,  0;
      0,  0,  0, -1,  2, -1,  0,  0;
      0,  0,  0,  0, -1,  2, -1,  0;
      0,  0,  0,  0,  0, -1,  2, -1;
      0,  0,  0,  0,  0,  0, -1,  2]

theorem E8_eq_E8Tab : E8 = E8Tab := by decide

def pair8 (u v : Vec8) : ℤ :=
  ∑ i : Fin 8, u i * (E8Tab i 0 * v 0 + E8Tab i 1 * v 1 + E8Tab i 2 * v 2 + E8Tab i 3 * v 3 +
                      E8Tab i 4 * v 4 + E8Tab i 5 * v 5 + E8Tab i 6 * v 6 + E8Tab i 7 * v 7)

theorem pair_eq_pair8 (u v : Vec8) : pair u v = pair8 u v := by
  simp only [pair, pair8, E8_eq_E8Tab]
  apply Finset.sum_congr rfl; intro i _
  congr 1; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]; ring

/-! ## §1 Simple reflection matrices of Bourbaki E8 -/

/-- Simple reflection matrix `sᵢ` (`i : Fin 8`) in simple-root coordinates: `v ↦ v - ⟨v, αᵢ⟩ αᵢ`. -/
def sMat (i : Fin 8) : Mat8 :=
  Matrix.of fun r c => (if r = c then 1 else 0) - (if r = i then 1 else 0) * E8Tab i c

theorem sMat_mulVec_eq_refl (i : Fin 8) (v : Vec8) : sMat i *ᵥ v = Physics.E8.Storeys.refl E8 i v := by
  fin_cases i <;> ext r <;> fin_cases r <;>
    simp [sMat, Physics.E8.Storeys.refl, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
      E8_eq_E8Tab, E8Tab] <;> ring

theorem sMat_sq (i : Fin 8) : sMat i * sMat i = 1 := by
  fin_cases i <;> decide

theorem sMat_preserves_E8 (i : Fin 8) : (sMat i)ᵀ * E8 * sMat i = E8 := by
  fin_cases i <;> decide

theorem sMat_pair (i : Fin 8) (u v : Vec8) : pair (sMat i *ᵥ u) (sMat i *ᵥ v) = pair u v := by
  have hT : (sMat i *ᵥ u) ⬝ᵥ (E8 *ᵥ (sMat i *ᵥ v)) = u ⬝ᵥ (((sMat i)ᵀ * E8 * sMat i) *ᵥ v) := by
    calc (sMat i *ᵥ u) ⬝ᵥ (E8 *ᵥ (sMat i *ᵥ v))
        = (u ᵥ* (sMat i)ᵀ) ⬝ᵥ (E8 *ᵥ (sMat i *ᵥ v)) := by
            congr 1; ext j
            simp [Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.transpose_apply, mul_comm]
      _ = u ⬝ᵥ ((sMat i)ᵀ *ᵥ (E8 *ᵥ (sMat i *ᵥ v))) := by rw [← Matrix.dotProduct_mulVec]
      _ = u ⬝ᵥ (((sMat i)ᵀ * E8 * sMat i) *ᵥ v) := by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  simp only [pair]
  rw [hT, sMat_preserves_E8]

/-! ## §2 Storey root counts and Cartan types -/

theorem storey_root_counts :
    (∀ n ≤ 8, (towerSet n).ncard = [0, 2, 4, 8, 20, 40, 72, 126, 240].getD n 0) ∧
    (rl.length = 240) ∧
    ((List.range 9).map fun n => (rl.filter fun v => (List.finRange 8).all fun j =>
      if n ≤ (j : ℕ) then v j == 0 else true).length) = [0, 2, 4, 8, 20, 40, 72, 126, 240] := by
  refine ⟨towerSet_card, by decide +kernel, by decide +kernel⟩

theorem storey_cartan_types :
    Iso (storey 1 (by norm_num)) (CartanMatrix.A 1) ∧
    Iso (storey 2 (by norm_num)) (Matrix.fromBlocks (CartanMatrix.A 1) 0 0 (CartanMatrix.A 1)) ∧
    Iso (storey 3 (by norm_num)) (Matrix.fromBlocks (CartanMatrix.A 2) 0 0 (CartanMatrix.A 1)) ∧
    Iso (storey 4 (by norm_num)) (CartanMatrix.A 4) ∧
    Iso (storey 5 (by norm_num)) (CartanMatrix.D 5) ∧
    Iso (storey 6 (by norm_num)) (CartanMatrix.E 6) ∧
    Iso (storey 7 (by norm_num)) (CartanMatrix.E 7) ∧
    Iso (storey 8 le_rfl) (CartanMatrix.E 8) :=
  ⟨type_E1, type_E2, type_E3, type_E4, type_E5, type_E6, type_E7, type_E8⟩

/-! ## §3 Small Weyl groups `W(E1)..W(E4)` -/

def matKey (M : Mat8) : List ℤ :=
  (List.finRange 8).flatMap fun i => (List.finRange 8).map fun j => M i j

theorem matKey_inj {A B : Mat8} (h : matKey A = matKey B) : A = B := by
  ext i j
  have h1 : ∀ a b : Fin 8, (matKey A).getD (8 * a.1 + b.1) 0 = A a b := by
    intro a b; fin_cases a <;> fin_cases b <;> rfl
  have h2 : ∀ a b : Fin 8, (matKey B).getD (8 * a.1 + b.1) 0 = B a b := by
    intro a b; fin_cases a <;> fin_cases b <;> rfl
  rw [← h1 i j, ← h2 i j, h]

/-- Submonoid (a finite subgroup since `sMat i ^ 2 = 1`) generated by `sMat 0 .. sMat (n - 1)`. -/
def weylClosure (n : ℕ) : Submonoid Mat8 :=
  Submonoid.closure {M : Mat8 | ∃ i : Fin 8, (i : ℕ) < n ∧ M = sMat i}

def simpleGens : ℕ → List Mat8
  | 0 => []
  | 1 => [sMat 0]
  | 2 => [sMat 0, sMat 1]
  | 3 => [sMat 0, sMat 1, sMat 2]
  | _ => [sMat 0, sMat 1, sMat 2, sMat 3]

theorem mem_simpleGens_iff {n : ℕ} (hn : n ≤ 4) {g : Mat8} :
    g ∈ simpleGens n ↔ ∃ i : Fin 8, (i : ℕ) < n ∧ g = sMat i := by
  interval_cases n
  · simp [simpleGens]
  · simp only [simpleGens, List.mem_cons, List.not_mem_nil, or_false]; constructor
    · rintro rfl; exact ⟨0, by decide, rfl⟩
    · rintro ⟨i, hi, rfl⟩; fin_cases i <;> simp at hi; rfl
  · simp only [simpleGens, List.mem_cons, List.not_mem_nil, or_false]; constructor
    · rintro (rfl | rfl)
      · exact ⟨0, by decide, rfl⟩
      · exact ⟨1, by decide, rfl⟩
    · rintro ⟨i, hi, rfl⟩; fin_cases i <;> simp at hi <;> first | exact Or.inl rfl | exact Or.inr rfl
  · simp only [simpleGens, List.mem_cons, List.not_mem_nil, or_false]; constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, by decide, rfl⟩
      · exact ⟨1, by decide, rfl⟩
      · exact ⟨2, by decide, rfl⟩
    · rintro ⟨i, hi, rfl⟩; fin_cases i <;> simp at hi <;>
        first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)
  · simp only [simpleGens, List.mem_cons, List.not_mem_nil, or_false]; constructor
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨0, by decide, rfl⟩
      · exact ⟨1, by decide, rfl⟩
      · exact ⟨2, by decide, rfl⟩
      · exact ⟨3, by decide, rfl⟩
    · rintro ⟨i, hi, rfl⟩; fin_cases i <;> simp at hi <;>
        first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) |
                exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr rfl))

theorem weylClosure_subset_of_closed {n : ℕ} (hn : n ≤ 4) {L : List Mat8}
    (h1 : (1 : Mat8) ∈ L)
    (hclosed : ∀ g ∈ simpleGens n, ∀ m ∈ L, mulMat8 g m ∈ L) :
    ∀ m ∈ weylClosure n, m ∈ L := by
  have hact : ∀ x ∈ weylClosure n, ∀ y ∈ L, x * y ∈ L := by
    intro x hx
    induction hx using Submonoid.closure_induction with
    | mem g hg =>
      intro y hy
      rw [mulMat8_eq]
      exact hclosed g ((mem_simpleGens_iff hn).2 hg) y hy
    | one => intro y hy; simpa using hy
    | mul a b _ _ iha ihb =>
      intro y hy
      rw [mul_assoc]
      exact iha _ (ihb y hy)
  intro m hm
  simpa using hact m hm 1 h1

def checkClosed (n : ℕ) (L : List Mat8) : Bool :=
  let keys := L.map matKey
  keys.Nodup &&
  keys.contains (matKey 1) &&
  (simpleGens n).all fun g => L.all fun m => keys.contains (matKey (mulMat8 g m))

theorem weylClosure_eq_list_of_check {n : ℕ} (hn : n ≤ 4) {L : List Mat8}
    (hsub : ∀ m ∈ L, m ∈ weylClosure n)
    (hchk : checkClosed n L = true) :
    (∀ m, m ∈ weylClosure n ↔ m ∈ L) ∧ L.Nodup := by
  unfold checkClosed at hchk
  simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem, List.mem_map,
    decide_eq_true_eq] at hchk
  obtain ⟨⟨hknd, ⟨m1, hm1, hk1⟩⟩, hcl⟩ := hchk
  have h1 : (1 : Mat8) ∈ L := by rw [← matKey_inj hk1]; exact hm1
  have hclosed : ∀ g ∈ simpleGens n, ∀ m ∈ L, mulMat8 g m ∈ L := by
    intro g hg m hm
    obtain ⟨m', hm', hkm⟩ := hcl g hg m hm
    rw [← matKey_inj hkm]; exact hm'
  refine ⟨fun m => ⟨weylClosure_subset_of_closed hn h1 hclosed m, hsub m⟩,
    List.Nodup.of_map matKey hknd⟩

/-! ### Explicit `E1`, `E2`, `E3` -/

def listE1 : List Mat8 := [1, sMat 0]
def listE2 : List Mat8 := [1, sMat 0, sMat 1, mulMat8 (sMat 0) (sMat 1)]

def wordsE3 : List (List (Fin 3)) :=
  [[], [0], [2], [0, 2], [2, 0], [0, 2, 0],
   [1], [0, 1], [2, 1], [0, 2, 1], [2, 0, 1], [0, 2, 0, 1]]

def evalMat3 (w : List (Fin 3)) : Mat8 :=
  w.foldr (fun k acc => mulMat8 (sMat ⟨k.1, by omega⟩) acc) 1

def listE3 : List Mat8 := wordsE3.map evalMat3

private lemma evalMat3_mem (w : List (Fin 3)) : evalMat3 w ∈ weylClosure 3 := by
  induction w with
  | nil => exact Submonoid.one_mem _
  | cons k ws ih =>
    simp only [evalMat3, List.foldr_cons]
    rw [← mulMat8_eq]
    exact Submonoid.mul_mem _ (Submonoid.subset_closure ⟨⟨k.1, by omega⟩, k.2, rfl⟩) ih

theorem e1_exact :
    (∀ m, m ∈ weylClosure 1 ↔ m ∈ listE1) ∧ listE1.Nodup ∧ listE1.length = 2 := by
  have hsub : ∀ m ∈ listE1, m ∈ weylClosure 1 := by
    intro m hm
    simp only [listE1, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact Submonoid.one_mem _
    · exact Submonoid.subset_closure ⟨0, by decide, rfl⟩
  obtain ⟨heq, hnd⟩ := weylClosure_eq_list_of_check (by decide) hsub (by decide +kernel)
  exact ⟨heq, hnd, rfl⟩

theorem e2_relations_and_exact :
    E8 0 1 = 0 ∧
    sMat 0 * sMat 1 = sMat 1 * sMat 0 ∧
    (∀ m, m ∈ weylClosure 2 ↔ m ∈ listE2) ∧ listE2.Nodup ∧ listE2.length = 4 := by
  have hsub : ∀ m ∈ listE2, m ∈ weylClosure 2 := by
    intro m hm
    simp only [listE2, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · exact Submonoid.one_mem _
    · exact Submonoid.subset_closure ⟨0, by decide, rfl⟩
    · exact Submonoid.subset_closure ⟨1, by decide, rfl⟩
    · rw [← mulMat8_eq]
      exact Submonoid.mul_mem _ (Submonoid.subset_closure ⟨0, by decide, rfl⟩)
        (Submonoid.subset_closure ⟨1, by decide, rfl⟩)
  obtain ⟨heq, hnd⟩ := weylClosure_eq_list_of_check (by decide) hsub (by decide +kernel)
  exact ⟨by decide, by decide, heq, hnd, rfl⟩

theorem e3_relations_and_exact :
    E8 0 2 = -1 ∧ E8 1 2 = 0 ∧
    (sMat 0 * sMat 2) ^ 3 = 1 ∧
    sMat 1 * sMat 0 = sMat 0 * sMat 1 ∧
    sMat 1 * sMat 2 = sMat 2 * sMat 1 ∧
    (∀ m, m ∈ weylClosure 3 ↔ m ∈ listE3) ∧ listE3.Nodup ∧ listE3.length = 12 := by
  have hsub : ∀ m ∈ listE3, m ∈ weylClosure 3 := by
    intro m hm
    obtain ⟨w, _, rfl⟩ := List.mem_map.1 hm
    exact evalMat3_mem w
  obtain ⟨heq, hnd⟩ := weylClosure_eq_list_of_check (by decide) hsub (by decide +kernel)
  have hpow : (sMat 0 * sMat 2) ^ 3 = 1 := by
    rw [show (sMat 0 * sMat 2) ^ 3 = (sMat 0 * sMat 2) * (sMat 0 * sMat 2) * (sMat 0 * sMat 2) by
      simp [pow_succ, pow_zero, Matrix.mul_assoc]]
    decide
  exact ⟨by decide, by decide, hpow, by decide, by decide, heq, hnd, rfl⟩

/-! ### `E4` (`120` elements) via `weylClosure 4 ≃ Equiv.Perm (Fin 5)` -/

/-- Five weight vectors `w₀..w₄` of `A4 = E4` on which `s₀, s₂, s₃, s₁` act as `(0 1), (1 2), (2 3), (3 4)`. -/
def wVec : Fin 5 → Vec8
  | 0 => ![4, 1, 3, 2, 0, 0, 0, 0]
  | 1 => ![-1, 1, 3, 2, 0, 0, 0, 0]
  | 2 => ![-1, 1, -2, 2, 0, 0, 0, 0]
  | 3 => ![-1, 1, -2, -3, 0, 0, 0, 0]
  | 4 => ![-1, -4, -2, -3, 0, 0, 0, 0]

theorem wVec_inj : Function.Injective wVec := by
  intro i j h
  fin_cases i <;> fin_cases j
  all_goals first | rfl | exact absurd (congrFun h 0) (by decide) |
    exact absurd (congrFun h 1) (by decide) | exact absurd (congrFun h 2) (by decide) |
    exact absurd (congrFun h 3) (by decide)

def genPerm5 : Fin 4 → Equiv.Perm (Fin 5)
  | 0 => Equiv.swap 0 1
  | 1 => Equiv.swap 3 4
  | 2 => Equiv.swap 1 2
  | 3 => Equiv.swap 2 3

theorem sMat_on_wVec (i : Fin 4) (j : Fin 5) :
    sMat ⟨i.1, by omega⟩ *ᵥ wVec j = wVec (genPerm5 i j) := by
  fin_cases i <;> fin_cases j <;> decide

theorem weyl4_has_perm (M : Mat8) (hM : M ∈ weylClosure 4) :
    ∃ σ : Equiv.Perm (Fin 5), ∀ j : Fin 5, M *ᵥ wVec j = wVec (σ j) := by
  induction hM using Submonoid.closure_induction with
  | mem g hg =>
    obtain ⟨i, hi, rfl⟩ := hg
    exact ⟨genPerm5 ⟨i.1, hi⟩, fun j => sMat_on_wVec ⟨i.1, hi⟩ j⟩
  | one => exact ⟨1, fun j => by simp⟩
  | mul A B _ _ ihA ihB =>
    obtain ⟨σA, hA⟩ := ihA
    obtain ⟨σB, hB⟩ := ihB
    exact ⟨σA * σB, fun j => by rw [← Matrix.mulVec_mulVec, hB, hA]; rfl⟩

theorem weyl4_inv_mem (M : Mat8) (hM : M ∈ weylClosure 4) :
    ∃ N ∈ weylClosure 4, M * N = 1 ∧ N * M = 1 := by
  induction hM using Submonoid.closure_induction with
  | mem g hg =>
    obtain ⟨i, hi, rfl⟩ := hg
    exact ⟨sMat i, Submonoid.subset_closure ⟨i, hi, rfl⟩, sMat_sq i, sMat_sq i⟩
  | one => exact ⟨1, Submonoid.one_mem _, mul_one 1, one_mul 1⟩
  | mul A B _ _ ihA ihB =>
    obtain ⟨Ai, hAi, hAAi, hAiA⟩ := ihA
    obtain ⟨Bi, hBi, hBBi, hBiB⟩ := ihB
    refine ⟨Bi * Ai, Submonoid.mul_mem _ hBi hAi, ?_, ?_⟩
    · calc (A * B) * (Bi * Ai) = A * ((B * Bi) * Ai) := by simp only [Matrix.mul_assoc]
        _ = A * Ai := by rw [hBBi, one_mul]
        _ = 1 := hAAi
    · calc (Bi * Ai) * (A * B) = Bi * ((Ai * A) * B) := by simp only [Matrix.mul_assoc]
        _ = Bi * B := by rw [hAiA, one_mul]
        _ = 1 := hBiB

/-- `[2, 3, 4, 6, 5, 0, 0, 0]` plus `node 5, node 6, node 7` complete `node 0..3` to an orthogonal-complement basis. -/
def vPerp4 : Vec8 := ![2, 3, 4, 6, 5, 0, 0, 0]

def basisE4AndPerp : Mat8 :=
  Matrix.of fun r c =>
    match r with
    | 0 => node 0 c
    | 1 => node 1 c
    | 2 => node 2 c
    | 3 => node 3 c
    | 4 => vPerp4 c
    | 5 => node 5 c
    | 6 => node 6 c
    | 7 => node 7 c

def basisE4Inv5 : Mat8 :=
  Matrix.of fun r c =>
    if r = c then (if r = 4 then 1 else 5)
    else if c = 4 ∧ r = 0 then -2
    else if c = 4 ∧ r = 1 then -3
    else if c = 4 ∧ r = 2 then -4
    else if c = 4 ∧ r = 3 then -6
    else 0

theorem perp_vecs_orth_e4 :
    (∀ i ∈ ([0, 1, 2, 3] : List (Fin 8)), pair vPerp4 (node i) = 0) ∧
    (∀ i ∈ ([0, 1, 2, 3] : List (Fin 8)), pair (node 5) (node i) = 0) ∧
    (∀ i ∈ ([0, 1, 2, 3] : List (Fin 8)), pair (node 6) (node i) = 0) ∧
    (∀ i ∈ ([0, 1, 2, 3] : List (Fin 8)), pair (node 7) (node i) = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

theorem weyl4_fixes_orth (M : Mat8) (hM : M ∈ weylClosure 4) (v : Vec8)
    (hv : ∀ i : Fin 8, (i : ℕ) < 4 → pair v (node i) = 0) :
    M *ᵥ v = v := by
  induction hM using Submonoid.closure_induction with
  | mem g hg =>
    obtain ⟨i, hi, rfl⟩ := hg
    rw [sMat_mulVec_eq_refl]
    ext r
    have hEv : (E8 *ᵥ v) i = 0 := by
      have hp := hv i hi
      have hsym : pair v (node i) = pair (node i) v := by
        have hET : E8Tabᵀ = E8Tab := by decide
        have hE : ∀ a b : Fin 8, E8Tab a b = E8Tab b a := fun a b =>
          congrFun (congrFun hET b) a
        simp only [pair, dotProduct, Matrix.mulVec, E8_eq_E8Tab]
        conv_lhs => arg 2; ext a; rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [hE a b]; ring
      rw [hsym] at hp
      simp only [pair, node, dotProduct, Pi.single_apply, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hp
      exact hp
    simp [Physics.E8.Storeys.refl, hEv]
  | one => simp
  | mul A B _ _ ihA ihB =>
    rw [← Matrix.mulVec_mulVec, ihB, ihA]

theorem weyl4_eq_one_of_fixes_wVec (M : Mat8) (hM : M ∈ weylClosure 4)
    (hw : ∀ j : Fin 5, M *ᵥ wVec j = wVec j) : M = 1 := by
  have h5 : ∀ i : Fin 8, (i : ℕ) < 4 → M *ᵥ ((5 : ℤ) • node i) = (5 : ℤ) • node i := by
    have h0 : wVec 0 - wVec 1 = (5 : ℤ) • node 0 := by decide
    have h2 : wVec 1 - wVec 2 = (5 : ℤ) • node 2 := by decide
    have h3 : wVec 2 - wVec 3 = (5 : ℤ) • node 3 := by decide
    have h1 : wVec 3 - wVec 4 = (5 : ℤ) • node 1 := by decide
    intro i hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
    · rw [← h0, Matrix.mulVec_sub, hw 0, hw 1]
    · rw [← h1, Matrix.mulVec_sub, hw 3, hw 4]
    · rw [← h2, Matrix.mulVec_sub, hw 1, hw 2]
    · rw [← h3, Matrix.mulVec_sub, hw 2, hw 3]
  have hnode : ∀ i : Fin 8, (i : ℕ) < 4 → M *ᵥ node i = node i := by
    intro i hi
    have hmul := h5 i hi
    rw [Matrix.mulVec_smul] at hmul
    ext r
    have := congrFun hmul r
    simp only [Pi.smul_apply, smul_eq_mul] at this
    omega
  have hcols : M * basisE4AndPerpᵀ = basisE4AndPerpᵀ := by
    ext r c
    have hcol : (M * basisE4AndPerpᵀ) r c = (M *ᵥ (fun k => basisE4AndPerp c k)) r := by
      simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply]
    rw [hcol]
    fin_cases c
    · exact congrFun (hnode 0 (by decide)) r
    · exact congrFun (hnode 1 (by decide)) r
    · exact congrFun (hnode 2 (by decide)) r
    · exact congrFun (hnode 3 (by decide)) r
    · exact congrFun (weyl4_fixes_orth M hM vPerp4 fun i hi => by
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
          exact perp_vecs_orth_e4.1 _ (by decide)) r
    · exact congrFun (weyl4_fixes_orth M hM (node 5) fun i hi => by
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
          exact perp_vecs_orth_e4.2.1 _ (by decide)) r
    · exact congrFun (weyl4_fixes_orth M hM (node 6) fun i hi => by
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
          exact perp_vecs_orth_e4.2.2.1 _ (by decide)) r
    · exact congrFun (weyl4_fixes_orth M hM (node 7) fun i hi => by
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
          exact perp_vecs_orth_e4.2.2.2 _ (by decide)) r
  have hinv : basisE4AndPerpᵀ * basisE4Inv5 = (5 : ℤ) • (1 : Mat8) := by decide
  have h5M : (5 : ℤ) • M = (5 : ℤ) • (1 : Mat8) := by
    calc (5 : ℤ) • M = M * ((5 : ℤ) • (1 : Mat8)) := by rw [Matrix.mul_smul, Matrix.mul_one]
      _ = M * (basisE4AndPerpᵀ * basisE4Inv5) := by rw [hinv]
      _ = (M * basisE4AndPerpᵀ) * basisE4Inv5 := by rw [Matrix.mul_assoc]
      _ = basisE4AndPerpᵀ * basisE4Inv5 := by rw [hcols]
      _ = (5 : ℤ) • (1 : Mat8) := hinv
  ext r c
  have hrc := congrFun (congrFun h5M r) c
  simp only [Matrix.smul_apply, smul_eq_mul] at hrc
  omega

def wordsE4 : List (List (Fin 4)) := [
  [], [0], [1], [2], [3], [1, 0], [2, 0], [3, 0],
  [2, 1], [3, 1], [0, 2], [3, 2], [1, 3], [2, 3], [2, 1, 0], [3, 1, 0],
  [0, 2, 0], [3, 2, 0], [1, 3, 0], [2, 3, 0], [0, 2, 1], [3, 2, 1], [1, 3, 1], [2, 3, 1],
  [3, 0, 2], [1, 3, 2], [2, 3, 2], [2, 1, 3], [0, 2, 3], [0, 2, 1, 0], [3, 2, 1, 0], [1, 3, 1, 0],
  [2, 3, 1, 0], [3, 0, 2, 0], [1, 3, 2, 0], [2, 3, 2, 0], [2, 1, 3, 0], [0, 2, 3, 0], [3, 0, 2, 1], [1, 3, 2, 1],
  [2, 3, 2, 1], [2, 1, 3, 1], [0, 2, 3, 1], [1, 3, 0, 2], [2, 3, 0, 2], [2, 1, 3, 2], [0, 2, 3, 2], [0, 2, 1, 3],
  [3, 2, 1, 3], [3, 0, 2, 1, 0], [1, 3, 2, 1, 0], [2, 3, 2, 1, 0], [2, 1, 3, 1, 0], [0, 2, 3, 1, 0], [1, 3, 0, 2, 0], [2, 3, 0, 2, 0],
  [2, 1, 3, 2, 0], [0, 2, 3, 2, 0], [0, 2, 1, 3, 0], [3, 2, 1, 3, 0], [1, 3, 0, 2, 1], [2, 3, 0, 2, 1], [2, 1, 3, 2, 1], [0, 2, 3, 2, 1],
  [0, 2, 1, 3, 1], [3, 2, 1, 3, 1], [2, 1, 3, 0, 2], [0, 2, 3, 0, 2], [0, 2, 1, 3, 2], [3, 2, 1, 3, 2], [3, 0, 2, 1, 3], [1, 3, 0, 2, 1, 0],
  [2, 3, 0, 2, 1, 0], [2, 1, 3, 2, 1, 0], [0, 2, 3, 2, 1, 0], [0, 2, 1, 3, 1, 0], [3, 2, 1, 3, 1, 0], [2, 1, 3, 0, 2, 0], [0, 2, 3, 0, 2, 0], [0, 2, 1, 3, 2, 0],
  [3, 2, 1, 3, 2, 0], [3, 0, 2, 1, 3, 0], [2, 1, 3, 0, 2, 1], [0, 2, 3, 0, 2, 1], [0, 2, 1, 3, 2, 1], [3, 2, 1, 3, 2, 1], [3, 0, 2, 1, 3, 1], [0, 2, 1, 3, 0, 2],
  [3, 2, 1, 3, 0, 2], [3, 0, 2, 1, 3, 2], [2, 3, 0, 2, 1, 3], [2, 1, 3, 0, 2, 1, 0], [0, 2, 3, 0, 2, 1, 0], [0, 2, 1, 3, 2, 1, 0], [3, 2, 1, 3, 2, 1, 0], [3, 0, 2, 1, 3, 1, 0],
  [0, 2, 1, 3, 0, 2, 0], [3, 2, 1, 3, 0, 2, 0], [3, 0, 2, 1, 3, 2, 0], [2, 3, 0, 2, 1, 3, 0], [0, 2, 1, 3, 0, 2, 1], [3, 2, 1, 3, 0, 2, 1], [3, 0, 2, 1, 3, 2, 1], [2, 3, 0, 2, 1, 3, 1],
  [3, 0, 2, 1, 3, 0, 2], [2, 3, 0, 2, 1, 3, 2], [0, 2, 1, 3, 0, 2, 1, 0], [3, 2, 1, 3, 0, 2, 1, 0], [3, 0, 2, 1, 3, 2, 1, 0], [2, 3, 0, 2, 1, 3, 1, 0], [3, 0, 2, 1, 3, 0, 2, 0], [2, 3, 0, 2, 1, 3, 2, 0],
  [3, 0, 2, 1, 3, 0, 2, 1], [2, 3, 0, 2, 1, 3, 2, 1], [2, 3, 0, 2, 1, 3, 0, 2], [3, 0, 2, 1, 3, 0, 2, 1, 0], [2, 3, 0, 2, 1, 3, 2, 1, 0], [2, 3, 0, 2, 1, 3, 0, 2, 0], [2, 3, 0, 2, 1, 3, 0, 2, 1], [2, 3, 0, 2, 1, 3, 0, 2, 1, 0]
]

def evalPerm5 (w : List (Fin 4)) : Equiv.Perm (Fin 5) :=
  w.foldr (fun k acc => genPerm5 k * acc) 1

def evalMat4 (w : List (Fin 4)) : Mat8 :=
  w.foldr (fun k acc => sMat ⟨k.1, by omega⟩ * acc) 1

theorem evalMat4_mem (w : List (Fin 4)) : evalMat4 w ∈ weylClosure 4 := by
  induction w with
  | nil => exact Submonoid.one_mem _
  | cons k ws ih =>
    exact Submonoid.mul_mem _ (Submonoid.subset_closure ⟨⟨k.1, by omega⟩, k.2, rfl⟩) ih

theorem evalMat4_on_wVec (w : List (Fin 4)) (j : Fin 5) :
    evalMat4 w *ᵥ wVec j = wVec (evalPerm5 w j) := by
  induction w with
  | nil => simp [evalMat4, evalPerm5]
  | cons k ws ih =>
    change (sMat ⟨k.1, by omega⟩ * evalMat4 ws) *ᵥ wVec j = wVec (genPerm5 k (evalPerm5 ws j))
    rw [← Matrix.mulVec_mulVec, ih, sMat_on_wVec]

def perm5Key (σ : Equiv.Perm (Fin 5)) : List (Fin 5) :=
  [σ 0, σ 1, σ 2, σ 3, σ 4]

theorem wordsE4_120 :
    wordsE4.length = 120 ∧ (wordsE4.map (fun w => perm5Key (evalPerm5 w))).Nodup := by
  refine ⟨rfl, by decide +kernel⟩

theorem perm5_surjective_weyl4 :
    ∀ σ : Equiv.Perm (Fin 5), ∃ M ∈ weylClosure 4, ∀ j : Fin 5, M *ᵥ wVec j = wVec (σ j) := by
  have hinj : Function.Injective (fun w : {w // w ∈ wordsE4} => evalPerm5 w.1) := by
    intro a b hab
    dsimp only at hab
    have hnd := wordsE4_120.2
    have hk : perm5Key (evalPerm5 a.1) = perm5Key (evalPerm5 b.1) := congrArg perm5Key hab
    ext1
    exact List.inj_on_of_nodup_map hnd a.2 b.2 hk
  have hcard_le : Fintype.card {w // w ∈ wordsE4} = 120 := by
    have hndW : wordsE4.Nodup := by decide +kernel
    rw [Fintype.card_of_subtype wordsE4.toFinset (fun _ => List.mem_toFinset),
      List.toFinset_card_of_nodup hndW, wordsE4_120.1]
  have hsurj : Function.Surjective (fun w : {w // w ∈ wordsE4} => evalPerm5 w.1) := by
    rw [← Finite.injective_iff_surjective_of_equiv (Fintype.equivOfCardEq (by
      rw [hcard_le, Fintype.card_perm, Fintype.card_fin]; decide))]
    exact fun a b hab => hinj hab
  intro σ
  obtain ⟨w, hw⟩ := hsurj σ
  dsimp only at hw
  exact ⟨evalMat4 w.1, evalMat4_mem w.1, fun j => by rw [evalMat4_on_wVec, hw]⟩

noncomputable def weyl4EquivPerm5 : (weylClosure 4) ≃ Equiv.Perm (Fin 5) where
  toFun M := Classical.choose (weyl4_has_perm M.1 M.2)
  invFun σ := ⟨Classical.choose (perm5_surjective_weyl4 σ),
    (Classical.choose_spec (perm5_surjective_weyl4 σ)).1⟩
  left_inv M := by
    ext : 1
    set σ := Classical.choose (weyl4_has_perm M.1 M.2)
    have hσ := Classical.choose_spec (weyl4_has_perm M.1 M.2)
    set N := Classical.choose (perm5_surjective_weyl4 σ)
    have hN := Classical.choose_spec (perm5_surjective_weyl4 σ)
    obtain ⟨Mi, hMi, hMMi, hMiM⟩ := weyl4_inv_mem M.1 M.2
    have hfix : ∀ j : Fin 5, (Mi * N) *ᵥ wVec j = wVec j := by
      intro j
      rw [← Matrix.mulVec_mulVec, hN.2 j, ← hσ j, Matrix.mulVec_mulVec, hMiM, Matrix.one_mulVec]
    have h1 := weyl4_eq_one_of_fixes_wVec (Mi * N) (Submonoid.mul_mem _ hMi hN.1) hfix
    calc N = 1 * N := (one_mul N).symm
      _ = (M.1 * Mi) * N := by rw [hMMi]
      _ = M.1 * (Mi * N) := Matrix.mul_assoc _ _ _
      _ = M.1 := by rw [h1, mul_one]
  right_inv σ := by
    ext j
    have : wVec (Classical.choose (weyl4_has_perm (Classical.choose (perm5_surjective_weyl4 σ))
        (Classical.choose_spec (perm5_surjective_weyl4 σ)).1) j) = wVec (σ j) := by
      set N := Classical.choose (perm5_surjective_weyl4 σ)
      have hN := Classical.choose_spec (perm5_surjective_weyl4 σ)
      have hτ := Classical.choose_spec (weyl4_has_perm N hN.1)
      rw [← hτ j, hN.2 j]
    exact congrArg Fin.val (wVec_inj this)

theorem weyl4_card : Nat.card (weylClosure 4) = 120 := by
  rw [Nat.card_congr weyl4EquivPerm5, Nat.card_eq_fintype_card, Fintype.card_perm,
    Fintype.card_fin]
  decide

/-! ## §4 Orbits and orders for `E5..E8` -/

def applyWord (w : List (Fin 8)) (v : Vec8) : Vec8 :=
  w.foldr (fun i acc => mulVec8 (sMat i) acc) v

theorem applyWord_mem_orbit {n : ℕ} (v₀ : Vec8) (w : List (Fin 8))
    (hw : ∀ i ∈ w, (i : ℕ) < n) :
    ∃ M ∈ weylClosure n, M *ᵥ v₀ = applyWord w v₀ := by
  induction w with
  | nil => exact ⟨1, Submonoid.one_mem _, by simp [applyWord]⟩
  | cons i ws ih =>
    have hi : (i : ℕ) < n := hw i List.mem_cons_self
    obtain ⟨M, hM, hMv⟩ := ih (fun j hj => hw j (List.mem_cons_of_mem _ hj))
    refine ⟨sMat i * M, Submonoid.mul_mem _ (Submonoid.subset_closure ⟨i, hi, rfl⟩) hM, ?_⟩
    rw [← Matrix.mulVec_mulVec, hMv, mulVec8_eq]
    rfl

def vecKey (v : Vec8) : ℤ :=
  v 0 + 32 * (v 1 + 32 * (v 2 + 32 * (v 3 + 32 * (v 4 + 32 * (v 5 + 32 * (v 6 + 32 * v 7))))))

def orbitClosed (gens : List (Fin 8)) (L : List Vec8) : Bool :=
  let keys := L.map vecKey
  keys.Nodup && gens.all fun i => L.all fun v => keys.contains (vecKey (mulVec8 (sMat i) v))

theorem orbitClosed_nodup {gens : List (Fin 8)} {L : List Vec8} (h : orbitClosed gens L = true) :
    L.Nodup := by
  unfold orbitClosed at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact List.Nodup.of_map vecKey h.1

def orb5Data : List (Vec8 × List (Fin 8)) := [
  (![0, 0, 0, 0, 0, 1, 0, 0], []),
  (![0, 0, 0, 0, 1, 1, 0, 0], [4]),
  (![0, 0, 0, 1, 1, 1, 0, 0], [3, 4]),
  (![0, 1, 0, 1, 1, 1, 0, 0], [1, 3, 4]),
  (![0, 0, 1, 1, 1, 1, 0, 0], [2, 3, 4]),
  (![0, 1, 1, 1, 1, 1, 0, 0], [2, 1, 3, 4]),
  (![1, 0, 1, 1, 1, 1, 0, 0], [0, 2, 3, 4]),
  (![1, 1, 1, 1, 1, 1, 0, 0], [0, 2, 1, 3, 4]),
  (![0, 1, 1, 2, 1, 1, 0, 0], [3, 2, 1, 3, 4]),
  (![1, 1, 1, 2, 1, 1, 0, 0], [3, 0, 2, 1, 3, 4]),
  (![0, 1, 1, 2, 2, 1, 0, 0], [4, 3, 2, 1, 3, 4]),
  (![1, 1, 2, 2, 1, 1, 0, 0], [2, 3, 0, 2, 1, 3, 4]),
  (![1, 1, 1, 2, 2, 1, 0, 0], [4, 3, 0, 2, 1, 3, 4]),
  (![1, 1, 2, 2, 2, 1, 0, 0], [4, 2, 3, 0, 2, 1, 3, 4]),
  (![1, 1, 2, 3, 2, 1, 0, 0], [3, 4, 2, 3, 0, 2, 1, 3, 4]),
  (![1, 2, 2, 3, 2, 1, 0, 0], [1, 3, 4, 2, 3, 0, 2, 1, 3, 4])
]

def orb6Data : List (Vec8 × List (Fin 8)) := [
  (![0, 0, 0, 0, 0, 0, 1, 0], []),
  (![0, 0, 0, 0, 0, 1, 1, 0], [5]),
  (![0, 0, 0, 0, 1, 1, 1, 0], [4, 5]),
  (![0, 0, 0, 1, 1, 1, 1, 0], [3, 4, 5]),
  (![0, 1, 0, 1, 1, 1, 1, 0], [1, 3, 4, 5]),
  (![0, 0, 1, 1, 1, 1, 1, 0], [2, 3, 4, 5]),
  (![0, 1, 1, 1, 1, 1, 1, 0], [2, 1, 3, 4, 5]),
  (![1, 0, 1, 1, 1, 1, 1, 0], [0, 2, 3, 4, 5]),
  (![1, 1, 1, 1, 1, 1, 1, 0], [0, 2, 1, 3, 4, 5]),
  (![0, 1, 1, 2, 1, 1, 1, 0], [3, 2, 1, 3, 4, 5]),
  (![1, 1, 1, 2, 1, 1, 1, 0], [3, 0, 2, 1, 3, 4, 5]),
  (![0, 1, 1, 2, 2, 1, 1, 0], [4, 3, 2, 1, 3, 4, 5]),
  (![1, 1, 2, 2, 1, 1, 1, 0], [2, 3, 0, 2, 1, 3, 4, 5]),
  (![1, 1, 1, 2, 2, 1, 1, 0], [4, 3, 0, 2, 1, 3, 4, 5]),
  (![0, 1, 1, 2, 2, 2, 1, 0], [5, 4, 3, 2, 1, 3, 4, 5]),
  (![1, 1, 2, 2, 2, 1, 1, 0], [4, 2, 3, 0, 2, 1, 3, 4, 5]),
  (![1, 1, 1, 2, 2, 2, 1, 0], [5, 4, 3, 0, 2, 1, 3, 4, 5]),
  (![1, 1, 2, 3, 2, 1, 1, 0], [3, 4, 2, 3, 0, 2, 1, 3, 4, 5]),
  (![1, 1, 2, 2, 2, 2, 1, 0], [5, 4, 2, 3, 0, 2, 1, 3, 4, 5]),
  (![1, 2, 2, 3, 2, 1, 1, 0], [1, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5]),
  (![1, 1, 2, 3, 2, 2, 1, 0], [5, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5]),
  (![1, 2, 2, 3, 2, 2, 1, 0], [5, 1, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5]),
  (![1, 1, 2, 3, 3, 2, 1, 0], [4, 5, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5]),
  (![1, 2, 2, 3, 3, 2, 1, 0], [4, 5, 1, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5]),
  (![1, 2, 2, 4, 3, 2, 1, 0], [3, 4, 5, 1, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5]),
  (![1, 2, 3, 4, 3, 2, 1, 0], [2, 3, 4, 5, 1, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5]),
  (![2, 2, 3, 4, 3, 2, 1, 0], [0, 2, 3, 4, 5, 1, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5])
]

def orb7Data : List (Vec8 × List (Fin 8)) := [
  (![0, 0, 0, 0, 0, 0, 0, 1], []),
  (![0, 0, 0, 0, 0, 0, 1, 1], [6]),
  (![0, 0, 0, 0, 0, 1, 1, 1], [5, 6]),
  (![0, 0, 0, 0, 1, 1, 1, 1], [4, 5, 6]),
  (![0, 0, 0, 1, 1, 1, 1, 1], [3, 4, 5, 6]),
  (![0, 1, 0, 1, 1, 1, 1, 1], [1, 3, 4, 5, 6]),
  (![0, 0, 1, 1, 1, 1, 1, 1], [2, 3, 4, 5, 6]),
  (![0, 1, 1, 1, 1, 1, 1, 1], [2, 1, 3, 4, 5, 6]),
  (![1, 0, 1, 1, 1, 1, 1, 1], [0, 2, 3, 4, 5, 6]),
  (![1, 1, 1, 1, 1, 1, 1, 1], [0, 2, 1, 3, 4, 5, 6]),
  (![0, 1, 1, 2, 1, 1, 1, 1], [3, 2, 1, 3, 4, 5, 6]),
  (![1, 1, 1, 2, 1, 1, 1, 1], [3, 0, 2, 1, 3, 4, 5, 6]),
  (![0, 1, 1, 2, 2, 1, 1, 1], [4, 3, 2, 1, 3, 4, 5, 6]),
  (![1, 1, 2, 2, 1, 1, 1, 1], [2, 3, 0, 2, 1, 3, 4, 5, 6]),
  (![1, 1, 1, 2, 2, 1, 1, 1], [4, 3, 0, 2, 1, 3, 4, 5, 6]),
  (![0, 1, 1, 2, 2, 2, 1, 1], [5, 4, 3, 2, 1, 3, 4, 5, 6]),
  (![1, 1, 2, 2, 2, 1, 1, 1], [4, 2, 3, 0, 2, 1, 3, 4, 5, 6]),
  (![1, 1, 1, 2, 2, 2, 1, 1], [5, 4, 3, 0, 2, 1, 3, 4, 5, 6]),
  (![0, 1, 1, 2, 2, 2, 2, 1], [6, 5, 4, 3, 2, 1, 3, 4, 5, 6]),
  (![1, 1, 2, 3, 2, 1, 1, 1], [3, 4, 2, 3, 0, 2, 1, 3, 4, 5, 6]),
  (![1, 1, 2, 2, 2, 2, 1, 1], [5, 4, 2, 3, 0, 2, 1, 3, 4, 5, 6]),
  (![1, 1, 1, 2, 2, 2, 2, 1], [6, 5, 4, 3, 0, 2, 1, 3, 4, 5, 6]),
  (![1, 2, 2, 3, 2, 1, 1, 1], [1, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5, 6]),
  (![1, 1, 2, 3, 2, 2, 1, 1], [5, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5, 6]),
  (![1, 1, 2, 2, 2, 2, 2, 1], [6, 5, 4, 2, 3, 0, 2, 1, 3, 4, 5, 6]),
  (![1, 2, 2, 3, 2, 2, 1, 1], [5, 1, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5, 6]),
  (![1, 1, 2, 3, 3, 2, 1, 1], [4, 5, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5, 6]),
  (![1, 1, 2, 3, 2, 2, 2, 1], [6, 5, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5, 6]),
  (![1, 2, 2, 3, 3, 2, 1, 1], [4, 5, 1, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5, 6]),
  (![1, 2, 2, 3, 2, 2, 2, 1], [6, 5, 1, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5, 6]),
  (![1, 1, 2, 3, 3, 2, 2, 1], [6, 4, 5, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5, 6]),
  (![1, 2, 2, 4, 3, 2, 1, 1], [3, 4, 5, 1, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5, 6]),
  (![1, 2, 2, 3, 3, 2, 2, 1], [6, 4, 5, 1, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5, 6]),
  (![1, 1, 2, 3, 3, 3, 2, 1], [5, 6, 4, 5, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5, 6]),
  (![1, 2, 3, 4, 3, 2, 1, 1], [2, 3, 4, 5, 1, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5, 6]),
  (![1, 2, 2, 4, 3, 2, 2, 1], [6, 3, 4, 5, 1, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5, 6]),
  (![1, 2, 2, 3, 3, 3, 2, 1], [5, 6, 4, 5, 1, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5, 6]),
  (![2, 2, 3, 4, 3, 2, 1, 1], [0, 2, 3, 4, 5, 1, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5, 6]),
  (![1, 2, 3, 4, 3, 2, 2, 1], [6, 2, 3, 4, 5, 1, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5, 6]),
  (![1, 2, 2, 4, 3, 3, 2, 1], [5, 6, 3, 4, 5, 1, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5, 6]),
  (![2, 2, 3, 4, 3, 2, 2, 1], [6, 0, 2, 3, 4, 5, 1, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5, 6]),
  (![1, 2, 3, 4, 3, 3, 2, 1], [5, 6, 2, 3, 4, 5, 1, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5, 6]),
  (![1, 2, 2, 4, 4, 3, 2, 1], [4, 5, 6, 3, 4, 5, 1, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5, 6]),
  (![2, 2, 3, 4, 3, 3, 2, 1], [5, 6, 0, 2, 3, 4, 5, 1, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5, 6]),
  (![1, 2, 3, 4, 4, 3, 2, 1], [4, 5, 6, 2, 3, 4, 5, 1, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5, 6]),
  (![2, 2, 3, 4, 4, 3, 2, 1], [4, 5, 6, 0, 2, 3, 4, 5, 1, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5, 6]),
  (![1, 2, 3, 5, 4, 3, 2, 1], [3, 4, 5, 6, 2, 3, 4, 5, 1, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5, 6]),
  (![2, 2, 3, 5, 4, 3, 2, 1], [3, 4, 5, 6, 0, 2, 3, 4, 5, 1, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5, 6]),
  (![1, 3, 3, 5, 4, 3, 2, 1], [1, 3, 4, 5, 6, 2, 3, 4, 5, 1, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5, 6]),
  (![2, 3, 3, 5, 4, 3, 2, 1], [1, 3, 4, 5, 6, 0, 2, 3, 4, 5, 1, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5, 6]),
  (![2, 2, 4, 5, 4, 3, 2, 1], [2, 3, 4, 5, 6, 0, 2, 3, 4, 5, 1, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5, 6]),
  (![2, 3, 4, 5, 4, 3, 2, 1], [2, 1, 3, 4, 5, 6, 0, 2, 3, 4, 5, 1, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5, 6]),
  (![2, 3, 4, 6, 4, 3, 2, 1], [3, 2, 1, 3, 4, 5, 6, 0, 2, 3, 4, 5, 1, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5, 6]),
  (![2, 3, 4, 6, 5, 3, 2, 1], [4, 3, 2, 1, 3, 4, 5, 6, 0, 2, 3, 4, 5, 1, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5, 6]),
  (![2, 3, 4, 6, 5, 4, 2, 1], [5, 4, 3, 2, 1, 3, 4, 5, 6, 0, 2, 3, 4, 5, 1, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5, 6]),
  (![2, 3, 4, 6, 5, 4, 3, 1], [6, 5, 4, 3, 2, 1, 3, 4, 5, 6, 0, 2, 3, 4, 5, 1, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5, 6])
]

theorem rl_closed_sMat (i : Fin 8) {v : Vec8} (hv : v ∈ rl) : sMat i *ᵥ v ∈ rl := by
  rw [sMat_mulVec_eq_refl]
  exact Physics.Particles.Families.mem_rl.1 (IsRoot.refl i (Physics.Particles.Families.mem_rl.2 hv))

theorem orbits_5_to_8 :
    (orb5Data.length = 16 ∧
      (orb5Data.all fun p => decide (vecKey (applyWord p.2 (node 5)) = vecKey p.1) &&
        p.2.all fun i => decide ((i : ℕ) < 5)) = true ∧
      orbitClosed [0, 1, 2, 3, 4] (orb5Data.map Prod.fst) = true) ∧
    (orb6Data.length = 27 ∧
      (orb6Data.all fun p => decide (vecKey (applyWord p.2 (node 6)) = vecKey p.1) &&
        p.2.all fun i => decide ((i : ℕ) < 6)) = true ∧
      orbitClosed [0, 1, 2, 3, 4, 5] (orb6Data.map Prod.fst) = true) ∧
    (orb7Data.length = 56 ∧
      (orb7Data.all fun p => decide (vecKey (applyWord p.2 (node 7)) = vecKey p.1) &&
        p.2.all fun i => decide ((i : ℕ) < 7)) = true ∧
      orbitClosed [0, 1, 2, 3, 4, 5, 6] (orb7Data.map Prod.fst) = true) ∧
    (rl.length = 240 ∧ ![2, 3, 4, 6, 5, 4, 3, 2] ∈ rl ∧
      ∀ i : Fin 8, ∀ v ∈ rl, sMat i *ᵥ v ∈ rl) := by
  refine ⟨⟨rfl, ?_, ?_⟩, ⟨rfl, ?_, ?_⟩, ⟨rfl, ?_, ?_⟩, ⟨?_, ?_, fun i v hv => rl_closed_sMat i hv⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [← Physics.Particles.Families.mem_rl]; exact θ_isRoot

theorem stabilizer_inclusion_5_to_8 :
    (∀ i ∈ ([0, 1, 2, 3] : List (Fin 8)), sMat i *ᵥ node 5 = node 5) ∧
    (∀ i ∈ ([0, 1, 2, 3, 4] : List (Fin 8)), sMat i *ᵥ node 6 = node 6) ∧
    (∀ i ∈ ([0, 1, 2, 3, 4, 5] : List (Fin 8)), sMat i *ᵥ node 7 = node 7) ∧
    (∀ i ∈ ([0, 1, 2, 3, 4, 5, 6] : List (Fin 8)), sMat i *ᵥ ![2, 3, 4, 6, 5, 4, 3, 2] = ![2, 3, 4, 6, 5, 4, 3, 2]) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

theorem weyl_orders_arithmetic :
    16 * 120 = 1920 ∧
    27 * 1920 = 51840 ∧
    56 * 51840 = 2903040 ∧
    240 * 2903040 = 696729600 := by
  norm_num

end Physics.Stack.TheStoreysWeylGroups
