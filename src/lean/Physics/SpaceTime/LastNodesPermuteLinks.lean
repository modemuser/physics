import Mathlib
import Physics.E8.Basic
import Physics.SpaceTime.FourNullLinks

/-!
# The last nodes of E12 permute the four links; nothing charged is space-like

**Records:** CRY-652
**Shows:**
- `abstract` part (any module `V` over `ℤ` with a bilinear form `B` and four vectors `n i` with `B (n i) (n j) = 0` if `i = j`, `-1` otherwise): for `i ≠ j` the reflection `s_v x = x - B x v • v` in `v = n i - n j` swaps `n i` and `n j` and fixes the other two (`refl_swap_left`, `refl_swap_right`, `refl_fix_other`); it.
- Fusion at lattice level (`fusion_pair`, `fusion norm ne`, `fusion norm eq`): for `e1`, `e2` orthogonal to all links with `B e e = 2`: `B (n i + e1) (n j + e2) = -1 + B e1 e2` for `i ≠ j`; the norm of the sum is `2 + 2 B e1 e2`, equal to 2 iff `B e1 e2 = 0`; for `i = j` the norm of the sum is `4 + 2 B e1 e2`, equal to.
- Shell identity (`shell_identity`, `complement_not_spacelike`): for `x = m + e` with `m`, `e` orthogonal and `B x x = 2`: `B e e = 2 + τ²` with `τ² := -B m m`; if `e ≠ 0` has `B e e ≥ 2` then `B m m ≤ 0` (the hypothesis `2 ≤ B e e` is the evenness and positive definiteness of E8, not proved here).
- In the concrete E12 Gram matrix `FourNullLinks.G` (instance `BE12`): the simple roots at indices 8, 9, 10 are `n2 - n1`, `n3 - n2`, `n4 - n3` (`last_nodes_are_differences`), of norm 2 and in the complement of E8 (they are integer combinations of the `n i`, which are orthogonal to the E8 simple roots,.
**Does not show:**
- That norm-2 vectors are real roots of E12 (needs the Kac-Moody root system; run 1671 found that norm 2 does not suffice) is not proved: only norms and reflections. The reading of the three reflections as the symmetry of the four links and of space (point group) is a reading.
**Rests on:** none (mathematics only)
-/

namespace Physics.SpaceTime.LastNodesPermuteLinks

section Abstract

variable {V : Type*} [AddCommGroup V] [Module ℤ V]
  (B : V →ₗ[ℤ] V →ₗ[ℤ] ℤ) (n : Fin 4 → V)

/-- The reflection in `v` (a vector of norm 2 for a symmetric `B`). -/
def refl (v x : V) : V := x - (B x v) • v

variable {B n}

section
variable (hg : ∀ i j, B (n i) (n j) = if i = j then 0 else -1)
include hg

theorem refl_swap_left {i j : Fin 4} (hij : i ≠ j) :
    refl B (n i - n j) (n i) = n j := by
  have h1 := hg i i; have h2 := hg i j
  simp only [refl, map_sub, LinearMap.sub_apply, if_true, if_neg hij] at *
  simp [h1, h2]

theorem refl_swap_right {i j : Fin 4} (hij : i ≠ j) :
    refl B (n i - n j) (n j) = n i := by
  have h1 := hg j j; have h2 := hg j i
  simp only [refl, map_sub, LinearMap.sub_apply, if_true, if_neg hij.symm, if_neg hij] at *
  simp [h1, h2]

theorem refl_fix_other {i j k : Fin 4} (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) :
    refl B (n i - n j) (n k) = n k := by
  have h1 := hg k i; have h2 := hg k j
  simp only [refl, map_sub, LinearMap.sub_apply, if_neg hki, if_neg hkj] at *
  simp [h1, h2]

theorem norm_diff {i j : Fin 4} (hij : i ≠ j) :
    B (n i - n j) (n i - n j) = 2 := by
  have h1 := hg i i; have h2 := hg i j; have h3 := hg j i; have h4 := hg j j
  simp only [map_sub, LinearMap.sub_apply, if_true, if_neg hij, if_neg hij.symm] at *
  simp [h1, h2, h3, h4]

theorem norm_sum {i j : Fin 4} (hij : i ≠ j) :
    B (n i + n j) (n i + n j) = -2 := by
  have h1 := hg i i; have h2 := hg i j; have h3 := hg j i; have h4 := hg j j
  simp only [map_add, LinearMap.add_apply, if_true, if_neg hij, if_neg hij.symm] at *
  simp [h1, h2, h3, h4]

theorem norm_smul_link (k : ℤ) (i : Fin 4) : B (k • n i) (k • n i) = 0 := by
  have h1 := hg i i
  simp only [if_true] at h1
  simp [h1]

/-- The reflection in `n i - n j` fixes `w = Σ n k`. -/
theorem refl_fix_w {i j : Fin 4} (hij : i ≠ j) :
    refl B (n i - n j) (∑ k, n k) = ∑ k, n k := by
  have := fun k => hg i k
  have := fun k => hg j k
  have key : B (∑ k, n k) (n i - n j) = 0 := by
    simp only [Fin.sum_univ_four, map_add, LinearMap.add_apply, map_sub, LinearMap.sub_apply]
    have a0 := hg 0 i; have a1 := hg 1 i; have a2 := hg 2 i; have a3 := hg 3 i
    have b0 := hg 0 j; have b1 := hg 1 j; have b2 := hg 2 j; have b3 := hg 3 j
    revert a0 a1 a2 a3 b0 b1 b2 b3
    revert hij
    fin_cases i <;> fin_cases j <;> simp <;> omega
  unfold refl
  rw [key]; simp

/-- Fusion at the level of the lattice: pairing. -/
theorem fusion_pair {e1 e2 : V} (h1 : ∀ k, B (n k) e2 = 0) (h2 : ∀ k, B e1 (n k) = 0)
    {i j : Fin 4} (hij : i ≠ j) :
    B (n i + e1) (n j + e2) = -1 + B e1 e2 := by
  have := hg i j
  simp [map_add, LinearMap.add_apply, h1, h2, if_neg hij] at *
  linarith

theorem fusion_norm_ne {e1 e2 : V} (h1 : ∀ k, B (n k) e2 = 0) (h2 : ∀ k, B e1 (n k) = 0)
    (h1' : ∀ k, B (n k) e1 = 0) (h2' : ∀ k, B e2 (n k) = 0)
    (s : B e1 e2 = B e2 e1)
    (e1n : B e1 e1 = 2) (e2n : B e2 e2 = 2) {i j : Fin 4} (hij : i ≠ j) :
    B ((n i + e1) + (n j + e2)) ((n i + e1) + (n j + e2)) = 2 + 2 * B e1 e2 := by
  have a := hg i i; have b := hg i j; have c := hg j i; have d := hg j j
  simp only [if_true, if_neg hij, if_neg hij.symm] at a b c d
  simp only [map_add, LinearMap.add_apply, h1, h2, h1', h2', a, b, c, d, e1n, e2n, ← s]
  linarith

theorem fusion_norm_eq {e1 e2 : V} (h1 : ∀ k, B (n k) e2 = 0) (h2 : ∀ k, B e1 (n k) = 0)
    (h1' : ∀ k, B (n k) e1 = 0) (h2' : ∀ k, B e2 (n k) = 0)
    (s : B e1 e2 = B e2 e1)
    (e1n : B e1 e1 = 2) (e2n : B e2 e2 = 2) (i : Fin 4) :
    B ((n i + e1) + (n i + e2)) ((n i + e1) + (n i + e2)) = 4 + 2 * B e1 e2 := by
  have a := hg i i
  simp only [if_true] at a
  simp only [map_add, LinearMap.add_apply, h1, h2, h1', h2', a, e1n, e2n, ← s]
  linarith

end

/-- The norm-2 iff statements. -/
theorem fusion_ne_iff {e1 e2 : V} {i j : Fin 4} {c : ℤ}
    (h : B ((n i + e1) + (n j + e2)) ((n i + e1) + (n j + e2)) = 2 + 2 * B e1 e2) :
    B ((n i + e1) + (n j + e2)) ((n i + e1) + (n j + e2)) = 2 ↔ B e1 e2 = 0 := by
  rw [h]; omega

theorem fusion_eq_iff {e1 e2 : V} {i : Fin 4}
    (h : B ((n i + e1) + (n i + e2)) ((n i + e1) + (n i + e2)) = 4 + 2 * B e1 e2) :
    B ((n i + e1) + (n i + e2)) ((n i + e1) + (n i + e2)) = 2 ↔ B e1 e2 = -1 := by
  rw [h]; omega

/-- The reflection fixes everything orthogonal to `v`; in particular E8 pointwise. -/
theorem refl_fix_orth (v x : V) (h : B x v = 0) : refl B v x = x := by
  simp [refl, h]

/-- Shell identity: `x = m + e`, `m ⟂ e`, `x.x = 2` gives `e.e = 2 + τ²`, `τ² = -(m.m)`. -/
theorem shell_identity (m e : V) (hme : B m e = 0) (hem : B e m = 0)
    (hx : B (m + e) (m + e) = 2) : B e e = 2 + (-(B m m)) := by
  simp [map_add, LinearMap.add_apply, hme, hem] at hx
  linarith

/-- Nothing charged is space-like: if `e` has norm at least 2, the complement part of a norm-2
vector is null or time-like. -/
theorem complement_not_spacelike (m e : V) (hme : B m e = 0) (hem : B e m = 0)
    (hx : B (m + e) (m + e) = 2) (he : 2 ≤ B e e) : B m m ≤ 0 := by
  have := shell_identity m e hme hem hx
  linarith

end Abstract

/-! ### The concrete E12 instance -/

section Concrete

open FourNullLinks Matrix

/-- The form `pair` as a bilinear map. -/
noncomputable def BE12 : (Fin 12 → ℤ) →ₗ[ℤ] (Fin 12 → ℤ) →ₗ[ℤ] ℤ :=
  Matrix.toLinearMap₂' ℤ G

theorem BE12_apply (u v : Fin 12 → ℤ) : BE12 u v = pair u v := by
  simp [BE12, pair, Matrix.toLinearMap₂'_apply', Matrix.dotProduct_mulVec]

theorem pair_symm (u v : Fin 12 → ℤ) : pair u v = pair v u := by
  unfold pair
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, G_symm, dotProduct_comm]

/-- The links as vectors: `n 0 = n1` etc. in `Fin 12 → ℤ`. -/
theorem BE12_links (i j : Fin 4) :
    BE12 (n i) (n j) = if i = j then 0 else -1 := by
  rw [BE12_apply]; exact links_gram i j

/-- The simple roots at indices 8, 9, 10 are differences of consecutive links. -/
theorem last_nodes_are_differences :
    (Pi.single 8 1 : Fin 12 → ℤ) = n 1 - n 0 ∧ (Pi.single 9 1 : Fin 12 → ℤ) = n 2 - n 1 ∧
      (Pi.single 10 1 : Fin 12 → ℤ) = n 3 - n 2 := by
  obtain ⟨a, b, c⟩ := A3_as_differences
  exact ⟨a.symm, b.symm, c.symm⟩

/-- The last three simple roots have norm 2. -/
theorem last_nodes_norm :
    pair (Pi.single 8 1) (Pi.single 8 1) = 2 ∧ pair (Pi.single 9 1) (Pi.single 9 1) = 2 ∧
      pair (Pi.single 10 1) (Pi.single 10 1) = 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- They are orthogonal to the eight E8 simple roots (zero E8 part). -/
theorem last_nodes_orth_E8 (k : Fin 8) :
    pair (Pi.single (E8idx k) 1) (Pi.single 8 1) = 0 ∧
    pair (Pi.single (E8idx k) 1) (Pi.single 9 1) = 0 ∧
    pair (Pi.single (E8idx k) 1) (Pi.single 10 1) = 0 := by
  revert k
  decide +kernel

/-- The highest root of E8, in the coordinates of the E8 simple roots (indices 0..6, 11). -/
def theta : Fin 12 → ℤ := ![2, 4, 6, 5, 4, 3, 2, 0, 0, 0, 0, 3]

theorem theta_norm : pair theta theta = 2 := by decide +kernel

theorem theta_orth_links : ∀ i : Fin 4, pair theta (n i) = 0 := by decide +kernel

/-- Vectors with no component on the indices 7..10 (the E8 part). -/
def OnE8 (e : Fin 12 → ℤ) : Prop := e 7 = 0 ∧ e 8 = 0 ∧ e 9 = 0 ∧ e 10 = 0

theorem theta_onE8 : OnE8 theta := by simp [OnE8, theta]

/-- The affine node (index 7) has E8 part `-θ` and complement part `+n1` (null). -/
theorem affine_node_split :
    (Pi.single 7 1 : Fin 12 → ℤ) = n 0 - theta ∧ pair (n 0) (n 0) = 0 ∧
      pair (Pi.single 7 1) (Pi.single 7 1) = 2 := by
  refine ⟨?_, ?_, ?_⟩
  · funext k; fin_cases k <;> decide
  · exact links_gram 0 0 |>.trans (by simp)
  · decide +kernel

/-- Anything supported on the E8 indices pairs to zero with every link. -/
theorem onE8_orth_links (e : Fin 12 → ℤ) (he : OnE8 e) (i : Fin 4) : pair e (n i) = 0 := by
  obtain ⟨h7, h8, h9, h10⟩ := he
  have cover : ∀ k : Fin 12, k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ ∃ m, E8idx m = k := by
    decide
  unfold pair
  rw [dotProduct]
  apply Finset.sum_eq_zero
  intro k _
  rcases cover k with rfl | rfl | rfl | rfl | ⟨m, rfl⟩
  · simp [h7]
  · simp [h8]
  · simp [h9]
  · simp [h10]
  · have := n_orth_E8 i m
    simp [this]

/-- Reflections in the last three nodes permute the links (concrete vectors). -/
theorem concrete_swap_8 :
    refl BE12 (Pi.single 8 1) (n 0) = n 1 ∧ refl BE12 (Pi.single 8 1) (n 1) = n 0 ∧
      refl BE12 (Pi.single 8 1) (n 2) = n 2 ∧ refl BE12 (Pi.single 8 1) (n 3) = n 3 := by
  rw [last_nodes_are_differences.1]
  have hg := BE12_links
  exact ⟨refl_swap_right hg (by decide), refl_swap_left hg (by decide),
    refl_fix_other hg (by decide) (by decide) (by decide),
    refl_fix_other hg (by decide) (by decide) (by decide)⟩

theorem concrete_swap_9 :
    refl BE12 (Pi.single 9 1) (n 1) = n 2 ∧ refl BE12 (Pi.single 9 1) (n 2) = n 1 ∧
      refl BE12 (Pi.single 9 1) (n 0) = n 0 ∧ refl BE12 (Pi.single 9 1) (n 3) = n 3 := by
  rw [last_nodes_are_differences.2.1]
  have hg := BE12_links
  exact ⟨refl_swap_right hg (by decide), refl_swap_left hg (by decide),
    refl_fix_other hg (by decide) (by decide) (by decide),
    refl_fix_other hg (by decide) (by decide) (by decide)⟩

theorem concrete_swap_10 :
    refl BE12 (Pi.single 10 1) (n 2) = n 3 ∧ refl BE12 (Pi.single 10 1) (n 3) = n 2 ∧
      refl BE12 (Pi.single 10 1) (n 0) = n 0 ∧ refl BE12 (Pi.single 10 1) (n 1) = n 1 := by
  rw [last_nodes_are_differences.2.2]
  have hg := BE12_links
  exact ⟨refl_swap_right hg (by decide), refl_swap_left hg (by decide),
    refl_fix_other hg (by decide) (by decide) (by decide),
    refl_fix_other hg (by decide) (by decide) (by decide)⟩

/-- The three reflections fix `w` and every vector orthogonal to the root; in particular the
E8 vectors are fixed pointwise. -/
theorem concrete_fix_w :
    (∀ i j : Fin 4, i ≠ j → refl BE12 (n i - n j) (∑ k, n k) = ∑ k, n k) :=
  fun _ _ hij => refl_fix_w BE12_links hij

theorem concrete_fix_E8 (i j : Fin 4) (e : Fin 12 → ℤ) (he : OnE8 e) :
    refl BE12 (n i - n j) e = e := by
  apply refl_fix_orth
  rw [BE12_apply]
  have h1 := onE8_orth_links e he i
  have h2 := onE8_orth_links e he j
  unfold pair at h1 h2 ⊢
  simp [Matrix.mulVec_sub, dotProduct_sub, h1, h2]

/-- Complement/E8 split for concrete vectors: a link combination plus an E8-supported vector
are orthogonal summands, so the shell identity applies. -/
theorem concrete_complement (a : Fin 4 → ℤ) (e : Fin 12 → ℤ) (he : OnE8 e)
    (hx : pair ((∑ i, a i • n i) + e) ((∑ i, a i • n i) + e) = 2) (h2 : 2 ≤ pair e e) :
    pair (∑ i, a i • n i) (∑ i, a i • n i) ≤ 0 := by
  have o2 : pair e (∑ i, a i • n i) = 0 := by
    have h := fun i => onE8_orth_links e he i
    simp only [pair] at h ⊢
    simp only [Matrix.mulVec_sum, dotProduct_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [Matrix.mulVec_smul, dotProduct_smul, h i]; simp
  have o1 : pair (∑ i, a i • n i) e = 0 := by rw [pair_symm]; exact o2
  have := complement_not_spacelike (B := BE12) (∑ i, a i • n i) e
    (by rw [BE12_apply]; exact o1) (by rw [BE12_apply]; exact o2)
    (by rw [BE12_apply]; exact hx) (by rw [BE12_apply]; exact h2)
  rwa [BE12_apply] at this

end Concrete

/-- `theta` restricted to `E8idx` and reordered to Bourbaki matches `Physics.E8.Basic.θ`. -/
theorem theta_E8_eq_basic :
    (fun i : Fin 8 => theta (FourNullLinks.E8idx (FourNullLinks.bourbakiToE8idx i))) =
      Physics.E8.Basic.θ := by
  decide

/-- The Bourbaki-reordered `theta` is an E8 root in `Physics.E8.Basic`. -/
theorem theta_E8_isRoot_basic :
    Physics.E8.Basic.IsRoot Physics.E8.Basic.E8
      (fun i : Fin 8 => theta (FourNullLinks.E8idx (FourNullLinks.bourbakiToE8idx i))) := by
  rw [theta_E8_eq_basic]
  exact Physics.E8.Basic.θ_isRoot

end Physics.SpaceTime.LastNodesPermuteLinks
