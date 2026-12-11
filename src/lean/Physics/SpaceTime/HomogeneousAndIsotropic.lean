import Mathlib
import Physics.SpaceTime.LastNodesPermuteLinks
import Physics.SpaceTime.CombinedTick
import Physics.SpaceTime.ComplexTick
import Physics.SpaceTime.RuleInTimeOnLinks
import Physics.SpaceTime.SumOverPathsOnLinks
import Physics.SpaceTime.TranslationSymmetryOfTheTick
import Physics.SpaceTime.NoetherOnTheTick

/-!
# Homogeneity and isotropy of the model's tick

**Records:** CRY-803
**Shows:**
- **Link reflections of `LastNodesPermuteLinks` generate all `24` link-direction permutations (`S_4`):**
- `lastNodes_refl_swap`: for `i ≠ j`, `LastNodesPermuteLinks.refl BE12 (n i - n j)` permutes the four null links `FourNullLinks.n k ↦ FourNullLinks.n (Equiv.swap i j k)` while fixing `w = ∑ k, n k` (`concrete_fix_w`) and every `E8`-supported vector (`concrete_fix_E8`).
- In particular, the simple roots at indices `8, 9, 10` (`concrete_swap_8`, `concrete_swap_9`, `concrete_swap_10`) realize the adjacent transpositions `swap 0 1`, `swap 1 2`, `swap 2 3`.
- `adjacent_swaps_generate_perm4`: `{swap 0 1, swap 1 2, swap 2 3}` generates all `24` elements of `Equiv.Perm (Fin 4)`.
- **The discrete Euclidean space group `LinkSym n` (`Place n ⋊ B_4`, order `384 * n ^ 4`) commutes with `scatter (chain Net n hn) 8` and `SumOverPathsOnLinks.K n hn`:**
**Does not show:**
- Full classification of all graph automorphisms of `(ZMod n)^4` for special small `n` (note for `n = 4`, `ZMod 4` as a 4-cycle is `Q_2`, so `(ZMod 4)^4 ≅ Q_8` has extra graph symmetries mixing sub-bits; `LinkSym n` is proved to be an embedded subgroup of symmetries of `chain Net` and `scatter` for all `n ≥ 2`).
- Continuum `ISO(3)` limit from the discrete lattice symmetry group `LinkSym n`.
- `n : ℕ` with `[NeZero n]` and `hn : 2 ≤ n` (from `Rule In Time On Links.chain Net`).
- New definitions (explicit expressions in the model's objects `Place n`, `Link n`, `chain Net`, `Equiv.Perm (Fin 4)`, `CT.Vs`, `CT.Lx..Lz`): `signedPermPlace`, `LinkSym`, `actLink`, `actState`, `perm4`, `perm8`, `signedPermW8`, `signedPerm8`, `isKlein4`, `permCyc`.
**Rests on:** none (mathematics only)
-/

namespace Physics.SpaceTime.HomogeneousAndIsotropic

open Finset Matrix Physics.Util.FiniteNet
open Physics.SpaceTime.RuleInTimeOnLinks Physics.SpaceTime.SumOverPathsOnLinks
open Physics.SpaceTime.TranslationSymmetryOfTheTick
open Physics.SpaceTime.NoetherOnTheTick
open Physics.SpaceTime.LastNodesPermuteLinks
open Physics.SpaceTime.FourNullLinks
open Physics.SpaceTime.CombinedTick
open Physics.SpaceTime.ComplexTick

set_option linter.unusedSectionVars false

/-! ### 1. Reflections of `LastNodesPermuteLinks` generate `Equiv.Perm (Fin 4)` -/

/-- Every reflection `refl BE12 (n i - n j)` (`i ≠ j`) in `LastNodesPermuteLinks` permutes the
four null links `FourNullLinks.n` by `Equiv.swap i j` while fixing `w = ∑ k, n k` and all
`E8`-supported vectors. -/
theorem lastNodes_refl_swap {i j : Fin 4} (hij : i ≠ j) :
    (∀ k : Fin 4, refl BE12 (n i - n j) (n k) = n (Equiv.swap i j k)) ∧
    refl BE12 (n i - n j) (∑ k, n k) = ∑ k, n k ∧
    (∀ e : Fin 12 → ℤ, OnE8 e → refl BE12 (n i - n j) e = e) := by
  refine ⟨?_, concrete_fix_w i j hij, fun e he => concrete_fix_E8 i j e he⟩
  intro k
  by_cases hki : k = i
  · subst hki; simp [Equiv.swap_apply_left, refl_swap_left BE12_links hij]
  · by_cases hkj : k = j
    · subst hkj; simp [Equiv.swap_apply_right, refl_swap_right BE12_links hij]
    · rw [Equiv.swap_apply_of_ne_of_ne hki hkj]
      exact refl_fix_other BE12_links hij hki hkj

/-- The concrete simple roots at E12 nodes 8, 9, 10 realize the three adjacent transpositions
`swap 0 1`, `swap 1 2`, `swap 2 3` on `FourNullLinks.n`. -/
theorem lastNodes_simple_roots_swaps (k : Fin 4) :
    refl BE12 (Pi.single 8 1) (n k) = n (Equiv.swap (0 : Fin 4) 1 k) ∧
    refl BE12 (Pi.single 9 1) (n k) = n (Equiv.swap (1 : Fin 4) 2 k) ∧
    refl BE12 (Pi.single 10 1) (n k) = n (Equiv.swap (2 : Fin 4) 3 k) := by
  fin_cases k <;>
    simp [concrete_swap_8.1, concrete_swap_8.2.1, concrete_swap_8.2.2.1, concrete_swap_8.2.2.2,
      concrete_swap_9.1, concrete_swap_9.2.1, concrete_swap_9.2.2.1, concrete_swap_9.2.2.2,
      concrete_swap_10.1, concrete_swap_10.2.1, concrete_swap_10.2.2.1, concrete_swap_10.2.2.2,
      Equiv.swap_apply_def]

/-- The three adjacent transpositions from nodes 8, 9, 10 generate all `24` elements of
`Equiv.Perm (Fin 4)`. -/
theorem adjacent_swaps_generate_perm4 :
    Subgroup.closure
      ({Equiv.swap (0 : Fin 4) 1, Equiv.swap 1 2, Equiv.swap 2 3} : Set (Equiv.Perm (Fin 4))) = ⊤ := by
  rw [Subgroup.eq_top_iff']
  intro σ
  let S : Set (Equiv.Perm (Fin 4)) :=
    {Equiv.swap (0 : Fin 4) 1, Equiv.swap 1 2, Equiv.swap 2 3}
  have hs01 : Equiv.swap (0 : Fin 4) 1 ∈ Subgroup.closure S :=
    Subgroup.subset_closure (by simp [S])
  have hs12 : Equiv.swap (1 : Fin 4) 2 ∈ Subgroup.closure S :=
    Subgroup.subset_closure (by simp [S])
  have hs23 : Equiv.swap (2 : Fin 4) 3 ∈ Subgroup.closure S :=
    Subgroup.subset_closure (by simp [S])
  have hs02 : Equiv.swap (0 : Fin 4) 2 ∈ Subgroup.closure S := by
    have h : Equiv.swap (0 : Fin 4) 2 =
        Equiv.swap (0 : Fin 4) 1 * Equiv.swap (1 : Fin 4) 2 * Equiv.swap (0 : Fin 4) 1 := by decide
    rw [h]; exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hs01 hs12) hs01
  have hs13 : Equiv.swap (1 : Fin 4) 3 ∈ Subgroup.closure S := by
    have h : Equiv.swap (1 : Fin 4) 3 =
        Equiv.swap (1 : Fin 4) 2 * Equiv.swap (2 : Fin 4) 3 * Equiv.swap (1 : Fin 4) 2 := by decide
    rw [h]; exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hs12 hs23) hs12
  have hs03 : Equiv.swap (0 : Fin 4) 3 ∈ Subgroup.closure S := by
    have h : Equiv.swap (0 : Fin 4) 3 =
        Equiv.swap (0 : Fin 4) 1 * Equiv.swap (1 : Fin 4) 3 * Equiv.swap (0 : Fin 4) 1 := by decide
    rw [h]; exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hs01 hs13) hs01
  have hall : ∀ τ : Equiv.Perm (Fin 4), τ.IsSwap → τ ∈ Subgroup.closure S := by
    rintro τ ⟨i, j, hij, rfl⟩
    fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
    · exact hs01
    · exact hs02
    · exact hs03
    · rw [Equiv.swap_comm]; exact hs01
    · exact hs12
    · exact hs13
    · rw [Equiv.swap_comm]; exact hs02
    · rw [Equiv.swap_comm]; exact hs12
    · exact hs23
    · rw [Equiv.swap_comm]; exact hs03
    · rw [Equiv.swap_comm]; exact hs13
    · rw [Equiv.swap_comm]; exact hs23
  have hcl : Subgroup.closure {τ : Equiv.Perm (Fin 4) | τ.IsSwap} ≤ Subgroup.closure S := by
    rw [Subgroup.closure_le]
    exact hall
  rw [Equiv.Perm.closure_isSwap] at hcl
  exact hcl (Subgroup.mem_top σ)

/-! ### 2. The discrete Euclidean space group `LinkSym n` on `Link n` -/

/-- Signed permutation of `Place n` associated with `σ : Equiv.Perm (Fin 4)` and
`ε : Fin 4 → Bool` (`ε i = true` negates axis `i` before permuting by `σ`). -/
def signedPermPlace {n : ℕ} (σ : Equiv.Perm (Fin 4)) (ε : Fin 4 → Bool) (x : Place n) : Place n :=
  fun j => if ε (σ.symm j) then -x (σ.symm j) else x (σ.symm j)

@[simp]
lemma signedPermPlace_one {n : ℕ} (x : Place n) :
    signedPermPlace (1 : Equiv.Perm (Fin 4)) (fun _ => false) x = x := by
  ext j; rfl

@[simp]
lemma signedPermPlace_zero {n : ℕ} (σ : Equiv.Perm (Fin 4)) (ε : Fin 4 → Bool) :
    signedPermPlace σ ε (0 : Place n) = 0 := by
  ext j
  simp only [signedPermPlace, Pi.zero_apply]
  cases ε (σ.symm j) <;> simp

lemma signedPermPlace_add {n : ℕ} (σ : Equiv.Perm (Fin 4)) (ε : Fin 4 → Bool) (x y : Place n) :
    signedPermPlace σ ε (x + y) = signedPermPlace σ ε x + signedPermPlace σ ε y := by
  ext j
  simp only [signedPermPlace, Pi.add_apply]
  cases ε (σ.symm j) <;> simp; abel

lemma signedPermPlace_neg {n : ℕ} (σ : Equiv.Perm (Fin 4)) (ε : Fin 4 → Bool) (x : Place n) :
    signedPermPlace σ ε (-x) = -signedPermPlace σ ε x := by
  ext j
  simp only [signedPermPlace, Pi.neg_apply]
  cases ε (σ.symm j) <;> simp

lemma signedPermPlace_comp {n : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin 4)) (ε₁ ε₂ : Fin 4 → Bool)
    (x : Place n) :
    signedPermPlace σ₁ ε₁ (signedPermPlace σ₂ ε₂ x) =
      signedPermPlace (σ₁ * σ₂) (fun i => xor (ε₂ i) (ε₁ (σ₂ i))) x := by
  ext j
  simp only [signedPermPlace]
  have hinv : (σ₁ * σ₂).symm j = σ₂.symm (σ₁.symm j) := rfl
  have happly : σ₂ (σ₂.symm (σ₁.symm j)) = σ₁.symm j := σ₂.apply_symm_apply _
  simp only [hinv, happly]
  cases ε₁ (σ₁.symm j) <;> cases ε₂ (σ₂.symm (σ₁.symm j)) <;> simp

lemma signedPermPlace_ei {n : ℕ} (σ : Equiv.Perm (Fin 4)) (ε : Fin 4 → Bool) (i : Fin 4) :
    signedPermPlace σ ε (ei n i) = if ε i then -ei n (σ i) else ei n (σ i) := by
  ext j
  simp only [signedPermPlace, ei]
  by_cases h : j = σ i
  · subst h
    simp only [Equiv.symm_apply_apply, Pi.single_eq_same]
    cases ε i <;> simp
  · have h' : σ.symm j ≠ i := fun hc => h (by rw [← hc, Equiv.apply_symm_apply])
    simp only [Pi.single_apply]
    cases ε (σ.symm j) <;> cases ε i <;> simp [h', h]

lemma signedPermPlace_step {n : ℕ} (σ : Equiv.Perm (Fin 4)) (ε : Fin 4 → Bool)
    (b : Bool) (i : Fin 4) :
    signedPermPlace σ ε (step n b i) = step n (xor b (ε i)) (σ i) := by
  cases b <;> cases h : ε i <;> simp [step, signedPermPlace_neg, signedPermPlace_ei, h]

/-- Elements of the discrete space group `Place n ⋊ B_4`: a lattice shift `shift : Place n`,
a permutation `perm : Equiv.Perm (Fin 4)` of the four link directions, and axis sign flips
`flip : Fin 4 → Bool`. -/
@[ext]
structure LinkSym (n : ℕ) where
  shift : Place n
  perm : Equiv.Perm (Fin 4)
  flip : Fin 4 → Bool
  deriving DecidableEq

/-- Equivalence with the product type for counting elements. -/
def linkSymEquiv (n : ℕ) : LinkSym n ≃ Place n × Equiv.Perm (Fin 4) × (Fin 4 → Bool) where
  toFun g := (g.shift, g.perm, g.flip)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance (n : ℕ) [NeZero n] : Fintype (LinkSym n) :=
  Fintype.ofEquiv _ (linkSymEquiv n).symm

theorem card_LinkSym (n : ℕ) [NeZero n] : Fintype.card (LinkSym n) = n ^ 4 * 384 := by
  rw [Fintype.card_congr (linkSymEquiv n), Fintype.card_prod, Fintype.card_prod]
  have h1 : Fintype.card (Place n) = n ^ 4 := by
    simp [Place, ZMod.card]
  have h2 : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by decide
  have h3 : Fintype.card (Fin 4 → Bool) = 16 := by decide
  rw [h1, h2, h3]

private def mulLinkSym {n : ℕ} (g h : LinkSym n) : LinkSym n :=
  ⟨g.shift + signedPermPlace g.perm g.flip h.shift,
   g.perm * h.perm,
   fun i => xor (h.flip i) (g.flip (h.perm i))⟩

private def invLinkSym {n : ℕ} (g : LinkSym n) : LinkSym n :=
  ⟨-signedPermPlace g.perm⁻¹ (fun i => g.flip (g.perm⁻¹ i)) g.shift,
   g.perm⁻¹,
   fun i => g.flip (g.perm⁻¹ i)⟩

private lemma mulLinkSym_assoc {n : ℕ} (a b c : LinkSym n) :
    mulLinkSym (mulLinkSym a b) c = mulLinkSym a (mulLinkSym b c) := by
  refine LinkSym.ext ?_ ?_ ?_
  · dsimp only [mulLinkSym]
    rw [signedPermPlace_add, signedPermPlace_comp]
    abel
  · exact mul_assoc _ _ _
  · funext i
    dsimp only [mulLinkSym]
    simp

instance (n : ℕ) : Group (LinkSym n) where
  one := ⟨0, 1, fun _ => false⟩
  mul := mulLinkSym
  inv := invLinkSym
  mul_assoc := mulLinkSym_assoc
  one_mul a := by
    refine LinkSym.ext ?_ ?_ ?_
    · change (0 : Place n) + signedPermPlace 1 (fun _ => false) a.shift = a.shift
      rw [signedPermPlace_one, zero_add]
    · change (1 : Equiv.Perm (Fin 4)) * a.perm = a.perm; exact one_mul _
    · funext i; change xor (a.flip i) false = a.flip i; simp
  mul_one a := by
    refine LinkSym.ext ?_ ?_ ?_
    · change a.shift + signedPermPlace a.perm a.flip 0 = a.shift
      rw [signedPermPlace_zero, add_zero]
    · change a.perm * 1 = a.perm; exact mul_one _
    · funext i; change xor false (a.flip i) = a.flip i; simp
  inv_mul_cancel a := by
    refine LinkSym.ext ?_ ?_ ?_
    · change -signedPermPlace a.perm⁻¹ (fun i => a.flip (a.perm⁻¹ i)) a.shift +
          signedPermPlace a.perm⁻¹ (fun i => a.flip (a.perm⁻¹ i)) a.shift = 0
      exact neg_add_cancel _
    · change a.perm⁻¹ * a.perm = 1; exact inv_mul_cancel _
    · funext i; change xor (a.flip i) (a.flip (a.perm⁻¹ (a.perm i))) = false; simp

lemma linkSym_one_def (n : ℕ) :
    (1 : LinkSym n) = ⟨0, 1, fun _ => false⟩ := rfl

lemma linkSym_mul_def {n : ℕ} (g h : LinkSym n) :
    g * h = ⟨g.shift + signedPermPlace g.perm g.flip h.shift,
      g.perm * h.perm, fun i => xor (h.flip i) (g.flip (h.perm i))⟩ := rfl

lemma linkSym_inv_def {n : ℕ} (g : LinkSym n) :
    g⁻¹ = ⟨-signedPermPlace g.perm⁻¹ (fun i => g.flip (g.perm⁻¹ i)) g.shift,
      g.perm⁻¹, fun i => g.flip (g.perm⁻¹ i)⟩ := rfl

/-- Embedding of box translations `Place n` into `LinkSym n`. -/
def ofShift {n : ℕ} (a : Place n) : LinkSym n := ⟨a, 1, fun _ => false⟩

/-- Embedding of the `24` link-direction permutations `Equiv.Perm (Fin 4)` into `LinkSym n`. -/
def ofPerm {n : ℕ} (σ : Equiv.Perm (Fin 4)) : LinkSym n := ⟨0, σ, fun _ => false⟩

/-- Embedding of the `16` axis sign flips `Fin 4 → Bool` into `LinkSym n`. -/
def ofFlip {n : ℕ} (ε : Fin 4 → Bool) : LinkSym n := ⟨0, 1, ε⟩

/-- Action of `g : LinkSym n` on a directed link `ℓ : Link n`. -/
def actLink {n : ℕ} (g : LinkSym n) (ℓ : Link n) : Link n :=
  (g.perm ℓ.1, xor ℓ.2.1 (g.flip ℓ.1), signedPermPlace g.perm g.flip ℓ.2.2 + g.shift)

/-- Action of `g : LinkSym n` on a place `x : Place n`. -/
def actPlace {n : ℕ} (g : LinkSym n) (x : Place n) : Place n :=
  signedPermPlace g.perm g.flip x + g.shift

@[simp]
lemma actLink_one {n : ℕ} (ℓ : Link n) : actLink (1 : LinkSym n) ℓ = ℓ := by
  obtain ⟨i, b, x⟩ := ℓ
  simp [actLink, linkSym_one_def]

lemma actLink_mul {n : ℕ} (g h : LinkSym n) (ℓ : Link n) :
    actLink (g * h) ℓ = actLink g (actLink h ℓ) := by
  obtain ⟨i, b, x⟩ := ℓ
  simp only [actLink, linkSym_mul_def, Equiv.Perm.coe_mul, Function.comp_apply]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · simp
  · rw [signedPermPlace_add, signedPermPlace_comp]
    abel_nf

lemma actPlace_one {n : ℕ} (x : Place n) : actPlace (1 : LinkSym n) x = x := by
  simp [actPlace, linkSym_one_def]

lemma actPlace_mul {n : ℕ} (g h : LinkSym n) (x : Place n) :
    actPlace (g * h) x = actPlace g (actPlace h x) := by
  simp only [actPlace, linkSym_mul_def]
  rw [signedPermPlace_add, signedPermPlace_comp]
  abel_nf

/-- `LinkSym n` acts by permutations on `Link n` via a group homomorphism. -/
def actLinkHom (n : ℕ) : LinkSym n →* Equiv.Perm (Link n) where
  toFun g :=
    { toFun := actLink g
      invFun := actLink g⁻¹
      left_inv := fun ℓ => by rw [← actLink_mul, inv_mul_cancel, actLink_one]
      right_inv := fun ℓ => by rw [← actLink_mul, mul_inv_cancel, actLink_one] }
  map_one' := by ext ℓ <;> simp [actLink_one]
  map_mul' g h := by ext ℓ <;> simp [actLink_mul]

/-- The action `actLinkHom n` is faithful for every `n`. -/
theorem actLink_injective (n : ℕ) : Function.Injective (actLinkHom n) := by
  intro g h hgh
  have hpt : ∀ i : Fin 4, actLink g (i, true, 0) = actLink h (i, true, 0) := by
    intro i
    exact Equiv.Perm.congr_fun hgh (i, true, 0)
  have hshift : g.shift = h.shift := by
    have := congrArg (fun ℓ : Link n => ℓ.2.2) (hpt 0)
    simpa [actLink] using this
  have hperm : g.perm = h.perm := by
    ext i
    have := congrArg (fun ℓ : Link n => ℓ.1) (hpt i)
    simp only [actLink] at this
    exact congrArg Fin.val this
  have hflip : g.flip = h.flip := by
    funext i
    have := congrArg (fun ℓ : Link n => ℓ.2.1) (hpt i)
    simp only [actLink, Bool.true_xor] at this
    cases hg : g.flip i <;> cases hh : h.flip i <;> simp_all
  exact LinkSym.ext hshift hperm hflip

/-- Action of `g : LinkSym n` on link states `f : Link n → ℝ`, `(actState g f) ℓ = f (actLink g⁻¹ ℓ)`. -/
def actState {n : ℕ} (g : LinkSym n) (f : Link n → ℝ) : Link n → ℝ :=
  fun ℓ => f (actLink g⁻¹ ℓ)

@[simp]
lemma actState_one {n : ℕ} (f : Link n → ℝ) : actState (1 : LinkSym n) f = f := by
  funext ℓ; simp [actState]

lemma actState_mul {n : ℕ} (g h : LinkSym n) (f : Link n → ℝ) :
    actState (g * h) f = actState g (actState h f) := by
  funext ℓ
  simp [actState, _root_.mul_inv_rev, actLink_mul]

lemma actState_add {n : ℕ} (g : LinkSym n) (f₁ f₂ : Link n → ℝ) :
    actState g (f₁ + f₂) = actState g f₁ + actState g f₂ := rfl

lemma actState_smul {n : ℕ} (g : LinkSym n) (c : ℝ) (f : Link n → ℝ) :
    actState g (c • f) = c • actState g f := rfl

lemma actState_ofShift {n : ℕ} (a : Place n) (f : Link n → ℝ) :
    actState (ofShift a) f = translate a f := by
  funext ⟨i, b, x⟩
  unfold actState actLink ofShift Physics.SpaceTime.TranslationSymmetryOfTheTick.translate
  rw [linkSym_inv_def]
  simp [← sub_eq_add_neg]

lemma actLink_ofShift {n : ℕ} (a : Place n) (ℓ : Link n) :
    actLink (ofShift a) ℓ = shiftLink a ℓ := by
  obtain ⟨i, b, x⟩ := ℓ
  simp [actLink, ofShift, shiftLink]

lemma actState_parity {n : ℕ} (f : Link n → ℝ) :
    actState (ofFlip (fun _ => true)) f = parityLink f := by
  funext ⟨i, b, x⟩
  have hs : signedPermPlace (1 : Equiv.Perm (Fin 4)) (fun _ => true) x = -x := by
    ext j; simp [signedPermPlace]; rfl
  simp only [actState, actLink, ofFlip, linkSym_inv_def, parityLink, inv_one,
    signedPermPlace_zero, neg_zero, add_zero, Bool.xor_true, Equiv.Perm.coe_one, id_eq]
  rw [hs]

/-! ### 3. Equivariance of `towerNet`, commutation with `scatter`, `turn`, and `SP.K` -/

lemma towerNet_src_actLink (n : ℕ) [NeZero n] (hn : 2 ≤ n) (g : LinkSym n) (ℓ : Link n) :
    (towerNet n hn).src (actLink g ℓ) = actPlace g ((towerNet n hn).src ℓ) :=
  rfl

lemma towerNet_dst_actLink (n : ℕ) [NeZero n] (hn : 2 ≤ n) (g : LinkSym n) (ℓ : Link n) :
    (towerNet n hn).dst (actLink g ℓ) = actPlace g ((towerNet n hn).dst ℓ) := by
  obtain ⟨i, b, x⟩ := ℓ
  simp only [towerNet, actLink, actPlace]
  rw [signedPermPlace_add, signedPermPlace_step]
  abel_nf

lemma towerNet_rev_actLink (n : ℕ) [NeZero n] (hn : 2 ≤ n) (g : LinkSym n) (ℓ : Link n) :
    (towerNet n hn).rev (actLink g ℓ) = actLink g ((towerNet n hn).rev ℓ) := by
  obtain ⟨i, b, x⟩ := ℓ
  simp only [towerNet, actLink, Bool.not_xor]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  rw [signedPermPlace_add, signedPermPlace_step]
  abel_nf

lemma actLink_inv_actLink {n : ℕ} (g : LinkSym n) (ℓ : Link n) :
    actLink g⁻¹ (actLink g ℓ) = ℓ := by
  rw [← actLink_mul, inv_mul_cancel, actLink_one]

lemma actLink_actLink_inv {n : ℕ} (g : LinkSym n) (ℓ : Link n) :
    actLink g (actLink g⁻¹ ℓ) = ℓ := by
  rw [← actLink_mul, mul_inv_cancel, actLink_one]

lemma actPlace_inv_actPlace {n : ℕ} (g : LinkSym n) (x : Place n) :
    actPlace g⁻¹ (actPlace g x) = x := by
  rw [← actPlace_mul, inv_mul_cancel, actPlace_one]

lemma actPlace_actPlace_inv {n : ℕ} (g : LinkSym n) (x : Place n) :
    actPlace g (actPlace g⁻¹ x) = x := by
  rw [← actPlace_mul, mul_inv_cancel, actPlace_one]

/-- Every element `g : LinkSym n` (every shift, every permutation of the four link directions,
and every sign flip) commutes with the tower's one-tick map `scatter (towerNet n hn) 8`. -/
theorem tick_commutes_with_LinkSym (n : ℕ) [NeZero n] (hn : 2 ≤ n)
    (g : LinkSym n) (f : Link n → ℝ) :
    scatter (towerNet n hn) 8 (actState g f) = actState g (scatter (towerNet n hn) 8 f) := by
  funext ℓ
  obtain ⟨i, b, x⟩ := ℓ
  have hinv_ℓ : actLink g⁻¹ (i, b, x) =
      ((actLink g⁻¹ (i, b, x)).1, (actLink g⁻¹ (i, b, x)).2.1, actPlace g⁻¹ x) := by
    simp [actLink, actPlace]
  change scatter (towerNet n hn) 8 (actState g f) (i, b, x) =
    scatter (towerNet n hn) 8 f (actLink g⁻¹ (i, b, x))
  rw [hinv_ℓ]
  rw [tower_scatter_cell n hn (actState g f) x (i, b),
      tower_scatter_cell n hn f (actPlace g⁻¹ x) ((actLink g⁻¹ (i, b, x)).1, (actLink g⁻¹ (i, b, x)).2.1)]
  have hrev_single : actState g f ((towerNet n hn).rev (i, b, x)) =
      f ((towerNet n hn).rev ((actLink g⁻¹ (i, b, x)).1, (actLink g⁻¹ (i, b, x)).2.1, actPlace g⁻¹ x)) := by
    rw [actState, ← towerNet_rev_actLink n hn g⁻¹ (i, b, x), ← hinv_ℓ]
  rw [hrev_single]
  congr 2
  refine Finset.sum_nbij'
    (fun c : Fin 4 × Bool => (g⁻¹.perm c.1, xor c.2 (g⁻¹.flip c.1)))
    (fun c : Fin 4 × Bool => (g.perm c.1, xor c.2 (g.flip c.1)))
    ?_ ?_ ?_ ?_ ?_
  · intro c _; simp
  · intro c _; simp
  · intro ⟨j, d⟩ _
    have hj : (actLink g (actLink g⁻¹ (j, d, 0))).1 = j := by
      rw [actLink_actLink_inv]
    have hd : (actLink g (actLink g⁻¹ (j, d, 0))).2.1 = d := by
      rw [actLink_actLink_inv]
    simp only [actLink] at hj hd
    exact Prod.ext hj hd
  · intro ⟨j, d⟩ _
    have hj : (actLink g⁻¹ (actLink g (j, d, 0))).1 = j := by
      rw [actLink_inv_actLink]
    have hd : (actLink g⁻¹ (actLink g (j, d, 0))).2.1 = d := by
      rw [actLink_inv_actLink]
    simp only [actLink] at hj hd
    exact Prod.ext hj hd
  · intro ⟨j, d⟩ _
    simp only [actState]
    rw [← towerNet_rev_actLink n hn g⁻¹ (j, d, x)]
    simp [actLink, actPlace]

/-- The `t`-tick iterate `(scatter (towerNet n hn) 8)^[t]` commutes with every `g : LinkSym n`. -/
theorem tick_iterate_commutes_with_LinkSym (n : ℕ) [NeZero n] (hn : 2 ≤ n)
    (g : LinkSym n) (f : Link n → ℝ) (t : ℕ) :
    (scatter (towerNet n hn) 8)^[t] (actState g f) =
      actState g ((scatter (towerNet n hn) 8)^[t] f) := by
  induction t generalizing f with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
        tick_commutes_with_LinkSym n hn g f, ih]

/-- Link reversal `turn (towerNet n hn)` commutes with every `g : LinkSym n`. -/
theorem turn_commutes_with_LinkSym (n : ℕ) [NeZero n] (hn : 2 ≤ n)
    (g : LinkSym n) (f : Link n → ℝ) :
    turn (towerNet n hn) (actState g f) = actState g (turn (towerNet n hn) f) := by
  funext ℓ
  simp [turn, actState, ← towerNet_rev_actLink n hn g⁻¹ ℓ]

/-- The kernel `SumOverPathsOnLinks.K n hn` is invariant under every `g : LinkSym n`. -/
theorem kernel_actLink_invariant (n : ℕ) [NeZero n] (hn : 2 ≤ n)
    (g : LinkSym n) (ℓ ℓ' : Link n) :
    K n hn (actLink g ℓ) (actLink g ℓ') = K n hn ℓ ℓ' := by
  simp only [K, Matrix.of_apply, towerNet_dst_actLink, towerNet_src_actLink,
    towerNet_rev_actLink]
  have h1 : actPlace g ((towerNet n hn).dst ℓ') = actPlace g ((towerNet n hn).src ℓ) ↔
      (towerNet n hn).dst ℓ' = (towerNet n hn).src ℓ := by
    constructor
    · intro h
      have := congrArg (actPlace g⁻¹) h
      simpa [actPlace_inv_actPlace] using this
    · intro h; rw [h]
  have h2 : actLink g ℓ' = actLink g ((towerNet n hn).rev ℓ) ↔
      ℓ' = (towerNet n hn).rev ℓ := by
    constructor
    · intro h
      have := congrArg (actLink g⁻¹) h
      simpa [actLink_inv_actLink] using this
    · intro h; rw [h]
  simp [h1, h2]

/-- The `t`-tick kernel power `K n hn ^ t` commutes with `actState g`. -/
theorem kernel_commutes_with_LinkSym (n : ℕ) [NeZero n] (hn : 2 ≤ n)
    (g : LinkSym n) (f : Link n → ℝ) (t : ℕ) :
    (K n hn ^ t) *ᵥ (actState g f) = actState g ((K n hn ^ t) *ᵥ f) := by
  rw [← tower_iterate_eq_pow, ← tower_iterate_eq_pow]
  exact tick_iterate_commutes_with_LinkSym n hn g f t

lemma sum_actState (n : ℕ) [NeZero n] (g : LinkSym n) (f : Link n → ℝ) :
    ∑ ℓ : Link n, actState g f ℓ = ∑ ℓ : Link n, f ℓ := by
  refine Finset.sum_nbij' (actLink g⁻¹) (actLink g) ?_ ?_ ?_ ?_ ?_
  · intro ℓ _; simp
  · intro ℓ _; simp
  · intro ℓ _; exact actLink_actLink_inv g ℓ
  · intro ℓ _; exact actLink_inv_actLink g ℓ
  · intro ℓ _; rfl

/-- Every `g : LinkSym n` preserves the total count, the `ℓ²` inner product, and produces a
conserved Noether bilinear form along `scatter (towerNet n hn) 8`. -/
theorem noether_LinkSym (n : ℕ) [NeZero n] (hn : 2 ≤ n)
    (g : LinkSym n) (f h : Link n → ℝ) (t : ℕ) :
    ∑ ℓ : Link n, actState g f ℓ = ∑ ℓ : Link n, f ℓ ∧
    ∑ ℓ : Link n, actState g f ℓ * actState g h ℓ = ∑ ℓ : Link n, f ℓ * h ℓ ∧
    ∑ ℓ : Link n, ((scatter (towerNet n hn) 8)^[t] f) ℓ *
        actState g ((scatter (towerNet n hn) 8)^[t] f) ℓ =
      ∑ ℓ : Link n, f ℓ * actState g f ℓ := by
  refine ⟨sum_actState n g f, ?_, ?_⟩
  · simpa [actState] using sum_actState n g (fun ℓ => f ℓ * h ℓ)
  · exact tick_noether_conserved n hn (actState g) (tick_commutes_with_LinkSym n hn g) f f t

/-- Counterexample: permuting link directions `i ↦ Equiv.swap 0 1 i` WITHOUT permuting `Place n`
fails to commute with `scatter (towerNet n hn) 8`. -/
theorem pureDirPerm_fails_tick (n : ℕ) [NeZero n] (hn : 2 ≤ n) :
    ∃ f : Link n → ℝ,
      scatter (towerNet n hn) 8 (fun ℓ => f (Equiv.swap 0 1 ℓ.1, ℓ.2.1, ℓ.2.2)) ≠
        (fun ℓ => scatter (towerNet n hn) 8 f (Equiv.swap 0 1 ℓ.1, ℓ.2.1, ℓ.2.2)) := by
  let f₀ : Link n → ℝ := fun ℓ => if ℓ = (0, true, 0) then 1 else 0
  refine ⟨f₀, ?_⟩
  intro h
  have hval := congrFun h (1, true, ei n 1)
  have h1ne0 : (1 : ZMod n) ≠ 0 := by
    have : Fact (1 < n) := ⟨by omega⟩
    exact one_ne_zero
  have hlhs : scatter (towerNet n hn) 8 (fun ℓ => f₀ (Equiv.swap 0 1 ℓ.1, ℓ.2.1, ℓ.2.2))
      (1, true, ei n 1) = 1 / 4 := by
    rw [tower_scatter_cell n hn _ (ei n 1) (1, true)]
    have hterm : (fun c' : Fin 4 × Bool =>
        f₀ (Equiv.swap 0 1 ((towerNet n hn).rev (c'.1, c'.2, ei n 1)).1,
            ((towerNet n hn).rev (c'.1, c'.2, ei n 1)).2.1,
            ((towerNet n hn).rev (c'.1, c'.2, ei n 1)).2.2))
        = fun c' => if c' = (1, false) then (1 : ℝ) else 0 := by
      funext ⟨j, d⟩
      simp only [towerNet, f₀]
      by_cases hjd : (j, d) = (1, false)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hjd
        have hsw : Equiv.swap (0 : Fin 4) 1 1 = 0 := by decide
        simp [step, hsw]
      · simp only [hjd, ↓reduceIte]
        split_ifs with heq
        · exfalso
          have h1 := congrArg (fun ℓ : Link n => ℓ.1) heq
          have h2 := congrArg (fun ℓ : Link n => ℓ.2.1) heq
          dsimp at h1 h2
          have hj1 : j = 1 := by
            fin_cases j <;> simp_all [Equiv.swap_apply_def]
          have hd0 : d = false := by cases d <;> simp_all
          exact hjd (Prod.ext hj1 hd0)
        · rfl
    have hself : f₀ (Equiv.swap 0 1 ((towerNet n hn).rev (1, true, ei n 1)).1,
        ((towerNet n hn).rev (1, true, ei n 1)).2.1,
        ((towerNet n hn).rev (1, true, ei n 1)).2.2) = 0 := by
      have hsw : Equiv.swap (0 : Fin 4) 1 1 = 0 := by decide
      simp only [f₀, towerNet, hsw, Bool.not_true]
      split_ifs with heq
      · exfalso
        have h2 := congrArg (fun ℓ : Link n => ℓ.2.1) heq
        simp at h2
      · rfl
    rw [hterm, hself]
    simp
  have hrhs : scatter (towerNet n hn) 8 f₀ (Equiv.swap 0 1 1, true, ei n 1) = 0 := by
    have hs1 : Equiv.swap (0 : Fin 4) 1 1 = 0 := by decide
    rw [hs1, tower_scatter_cell n hn f₀ (ei n 1) (0, true)]
    have hterm : ∀ c' : Fin 4 × Bool,
        f₀ ((towerNet n hn).rev (c'.1, c'.2, ei n 1)) = 0 := by
      intro ⟨j, d⟩
      simp only [f₀, towerNet]
      split_ifs with heq
      · exfalso
        have h1 := congrArg (fun ℓ : Link n => ℓ.1) heq
        have h2 := congrArg (fun ℓ : Link n => ℓ.2.1) heq
        have h3 := congrArg (fun ℓ : Link n => ℓ.2.2) heq
        dsimp at h1 h2 h3
        subst h1
        have hd0 : d = false := by cases d <;> simp_all
        subst hd0
        simp only [step, Bool.false_eq_true, ↓reduceIte] at h3
        have h0c := congrFun h3 0
        simp [ei] at h0c
        exact h1ne0 h0c
      · rfl
    simp [Finset.sum_congr rfl (fun c _ => hterm c), hterm (0, true)]
  rw [hlhs, hrhs] at hval
  norm_num at hval

/-- Counterexample: flipping link orientation `b ↦ !b` WITHOUT negating `Place n` fails to commute
with `scatter (towerNet n hn) 8` for `n ≥ 3`. -/
theorem pureFlip_fails_tick (n : ℕ) [NeZero n] (hn3 : 3 ≤ n) :
    ∃ f : Link n → ℝ,
      scatter (towerNet n (by omega)) 8 (fun ℓ => f (ℓ.1, !ℓ.2.1, ℓ.2.2)) ≠
        (fun ℓ => scatter (towerNet n (by omega)) 8 f (ℓ.1, !ℓ.2.1, ℓ.2.2)) := by
  let hn : 2 ≤ n := by omega
  let f₀ : Link n → ℝ := fun ℓ => if ℓ = (0, false, 0) then 1 else 0
  refine ⟨f₀, ?_⟩
  intro h
  have hval := congrFun h (0, true, ei n 0)
  have h2ne0 : (2 : ZMod n) ≠ 0 := by
    intro h2
    have hval2 : ((2 : ℕ) : ZMod n).val = 2 := ZMod.val_natCast_of_lt (by omega)
    norm_num at hval2
    rw [h2, ZMod.val_zero] at hval2
    omega
  have hlhs : scatter (towerNet n hn) 8 (fun ℓ => f₀ (ℓ.1, !ℓ.2.1, ℓ.2.2)) (0, true, ei n 0) =
      1 / 4 := by
    rw [tower_scatter_cell n hn _ (ei n 0) (0, true)]
    have hterm : (fun c' : Fin 4 × Bool =>
        f₀ (((towerNet n hn).rev (c'.1, c'.2, ei n 0)).1,
            !((towerNet n hn).rev (c'.1, c'.2, ei n 0)).2.1,
            ((towerNet n hn).rev (c'.1, c'.2, ei n 0)).2.2))
        = fun c' => if c' = (0, false) then (1 : ℝ) else 0 := by
      funext ⟨j, d⟩
      simp only [towerNet, f₀, Bool.not_not]
      by_cases hjd : (j, d) = (0, false)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hjd
        simp [step]
      · split_ifs with heq
        · exfalso
          have h1 := congrArg (fun ℓ : Link n => ℓ.1) heq
          have h2 := congrArg (fun ℓ : Link n => ℓ.2.1) heq
          dsimp at h1 h2
          subst h1
          have hd0 : d = false := by cases d <;> simp_all
          exact hjd (Prod.ext rfl hd0)
        · simp
    have hself : f₀ (((towerNet n hn).rev (0, true, ei n 0)).1,
        !((towerNet n hn).rev (0, true, ei n 0)).2.1,
        ((towerNet n hn).rev (0, true, ei n 0)).2.2) = 0 := by
      simp [f₀, towerNet]
    rw [hterm, hself]
    simp
  have hrhs : scatter (towerNet n hn) 8 f₀ (0, !true, ei n 0) = 0 := by
    simp only [Bool.not_true]
    rw [tower_scatter_cell n hn f₀ (ei n 0) (0, false)]
    have hterm : ∀ c' : Fin 4 × Bool,
        f₀ ((towerNet n hn).rev (c'.1, c'.2, ei n 0)) = 0 := by
      intro ⟨j, d⟩
      simp only [f₀, towerNet]
      split_ifs with heq
      · exfalso
        have h1 := congrArg (fun ℓ : Link n => ℓ.1) heq
        have h2 := congrArg (fun ℓ : Link n => ℓ.2.1) heq
        have h3 := congrArg (fun ℓ : Link n => ℓ.2.2) heq
        dsimp at h1 h2 h3
        subst h1
        have hd1 : d = true := by cases d <;> simp_all
        subst hd1
        simp only [step, ↓reduceIte] at h3
        have h0c := congrFun h3 0
        simp only [Pi.add_apply, ei, Pi.single_eq_same, Pi.zero_apply] at h0c
        exact h2ne0 (by linear_combination h0c)
      · rfl
    simp [Finset.sum_congr rfl (fun c _ => hterm c), hterm (0, false)]
  rw [hlhs, hrhs] at hval
  norm_num at hval

/-! ### 4. Symmetry breaking on `CombinedTick.Vs` due to the fixed order of the thirds -/

/-- `4×4` permutation matrix representing `σ : Equiv.Perm (Fin 4)` on `ℝ⁴` (`e_i ↦ e_{σ i}`). -/
def perm4 (σ : Equiv.Perm (Fin 4)) : M4 :=
  Matrix.of fun i j => if i = σ j then 1 else 0

/-- `8×8` block-diagonal permutation matrix `diag(perm4 σ, perm4 σ)` on `W8 = Fin 4 ⊕ Fin 4`. -/
def perm8 (σ : Equiv.Perm (Fin 4)) : Matrix W8 W8 ℝ :=
  D2 (perm4 σ) (perm4 σ)

/-- Equivalence on `W8 = Fin 4 ⊕ Fin 4` induced by `(σ, ε)` (`Fin 4 × Bool` link permutations with
sign flips). -/
def signedPermW8 (σ : Equiv.Perm (Fin 4)) (ε : Fin 4 → Bool) : Equiv.Perm W8 where
  toFun := Sum.elim
    (fun i => if ε i then Sum.inr (σ i) else Sum.inl (σ i))
    (fun i => if ε i then Sum.inl (σ i) else Sum.inr (σ i))
  invFun := Sum.elim
    (fun j => if ε (σ.symm j) then Sum.inr (σ.symm j) else Sum.inl (σ.symm j))
    (fun j => if ε (σ.symm j) then Sum.inl (σ.symm j) else Sum.inr (σ.symm j))
  left_inv w := by
    rcases w with i | i <;> simp only [Sum.elim_inl, Sum.elim_inr] <;>
      cases h : ε i <;> simp [h]
  right_inv w := by
    rcases w with j | j <;> simp only [Sum.elim_inl, Sum.elim_inr] <;>
      cases h : ε (σ.symm j) <;> simp [h]

/-- `8×8` signed permutation matrix on `W8 = Fin 4 ⊕ Fin 4`. -/
def signedPerm8 (σ : Equiv.Perm (Fin 4)) (ε : Fin 4 → Bool) : Matrix W8 W8 ℝ :=
  Matrix.of fun w w' => if w = signedPermW8 σ ε w' then 1 else 0

lemma perm4_eq_permMatrix (σ : Equiv.Perm (Fin 4)) :
    perm4 σ = (σ⁻¹).permMatrix ℝ := by
  ext i j
  simp only [perm4, Matrix.of_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
    Equiv.toPEquiv_apply, Equiv.Perm.inv_def, Option.mem_def, Option.some.injEq]
  by_cases h : i = σ j
  · have h' : σ.symm i = j := by rw [h, Equiv.symm_apply_apply]
    simp [h]
  · have h' : σ.symm i ≠ j := fun hc => h (by rw [← hc, Equiv.apply_symm_apply])
    simp [h, h']

lemma perm4_orth (σ : Equiv.Perm (Fin 4)) : perm4 σ * (perm4 σ)ᵀ = 1 := by
  rw [perm4_eq_permMatrix, Matrix.transpose_permMatrix, inv_inv, ← Matrix.permMatrix_mul]
  simp

lemma perm4_orth' (σ : Equiv.Perm (Fin 4)) : (perm4 σ)ᵀ * perm4 σ = 1 := by
  rw [perm4_eq_permMatrix, Matrix.transpose_permMatrix, inv_inv, ← Matrix.permMatrix_mul]
  simp

lemma perm8_orth (σ : Equiv.Perm (Fin 4)) : perm8 σ * (perm8 σ)ᵀ = 1 := by
  rw [perm8, D2_transpose, D2_mul, perm4_orth]
  simpa using D2_smul_one 1

lemma perm8_orth' (σ : Equiv.Perm (Fin 4)) : (perm8 σ)ᵀ * perm8 σ = 1 := by
  rw [perm8, D2_transpose, D2_mul, perm4_orth']
  simpa using D2_smul_one 1

lemma perm8_eq_signedPerm8 (σ : Equiv.Perm (Fin 4)) :
    perm8 σ = signedPerm8 σ (fun _ => false) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [perm8, perm4, D2, signedPerm8, signedPermW8]

/-- Every permutation `π : Equiv.Perm W8` matrix commutes with `S8 = (1/4) J8 - 1`. -/
lemma permW8_comm_S8 (π : Equiv.Perm W8) :
    (Matrix.of fun w w' : W8 => if w = π w' then (1 : ℝ) else 0) * S8 =
      S8 * (Matrix.of fun w w' : W8 => if w = π w' then (1 : ℝ) else 0) := by
  rw [S8, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    Matrix.one_mul]
  congr 2
  ext i j
  simp only [Matrix.mul_apply, Matrix.of_apply, J8, mul_one, one_mul]
  rw [Finset.sum_eq_single (π.symm i)]
  · simp
  · intro x _ hne
    simp [show i ≠ π x from fun h => hne (by rw [h, Equiv.symm_apply_apply])]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- All `384` signed link permutations commute with `S8`. -/
theorem signedPerm8_comm_S8 (σ : Equiv.Perm (Fin 4)) (ε : Fin 4 → Bool) :
    signedPerm8 σ ε * S8 = S8 * signedPerm8 σ ε :=
  permW8_comm_S8 (signedPermW8 σ ε)

/-- All `24` link-direction permutations `perm8 σ` commute with `S8` and with `Rev`. -/
theorem perm8_comm_S8_Rev (σ : Equiv.Perm (Fin 4)) :
    perm8 σ * S8 = S8 * perm8 σ ∧ perm8 σ * Rev = Rev * perm8 σ := by
  refine ⟨?_, ?_⟩
  · rw [perm8_eq_signedPerm8]; exact signedPerm8_comm_S8 σ (fun _ => false)
  · simp [perm8, Rev, D2, Matrix.fromBlocks_multiply]

/-- At zero spatial momentum (`sx = sy = sz = 0`), ALL `24` link-direction permutations commute
with `CT.Vs cx 0 cy 0 cz 0`. -/
theorem perm8_comm_Vs_zero (σ : Equiv.Perm (Fin 4)) (cx cy cz : ℝ) :
    perm8 σ * Vs cx 0 cy 0 cz 0 = Vs cx 0 cy 0 cz 0 * perm8 σ := by
  have hA : A cx 0 cy 0 cz 0 = (cx * cy * cz) • (1 : M4) := by
    simp [A, Fx, Fy, Fz, smul_smul]; ring_nf
  have hB : B cx 0 cy 0 cz 0 = (cx * cy * cz) • (1 : M4) := by
    simp [B, Fx, Fy, Fz, smul_smul]; ring_nf
  have hD : D2 (A cx 0 cy 0 cz 0) (B cx 0 cy 0 cz 0) = (cx * cy * cz) • (1 : Matrix W8 W8 ℝ) := by
    rw [hA, hB, D2_smul_one]
  have hS : perm8 σ * S8 = S8 * perm8 σ := (perm8_comm_S8_Rev σ).1
  have hR : perm8 σ * Rev = Rev * perm8 σ := (perm8_comm_S8_Rev σ).2
  simp only [Vs, hD, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
  rw [← Matrix.mul_assoc, hR, Matrix.mul_assoc, hS, ← Matrix.mul_assoc]

/-! #### Integer-matrix bridge for fast exact classification across all 24 / 384 elements -/

private def LxZ : Matrix (Fin 4) (Fin 4) ℤ := !![0,-1,0,0; 1,0,0,0; 0,0,0,-1; 0,0,1,0]
private def LyZ : Matrix (Fin 4) (Fin 4) ℤ := !![0,0,-1,0; 0,0,0,1; 1,0,0,0; 0,-1,0,0]
private def LzZ : Matrix (Fin 4) (Fin 4) ℤ := !![0,0,0,-1; 0,0,-1,0; 0,1,0,0; 1,0,0,0]
private def RxZ : Matrix (Fin 4) (Fin 4) ℤ := !![0,-1,0,0; 1,0,0,0; 0,0,0,1; 0,0,-1,0]
private def RyZ : Matrix (Fin 4) (Fin 4) ℤ := !![0,0,-1,0; 0,0,0,-1; 1,0,0,0; 0,1,0,0]
private def RzZ : Matrix (Fin 4) (Fin 4) ℤ := !![0,0,0,-1; 0,0,1,0; 0,-1,0,0; 1,0,0,0]

private abbrev i2r : ℤ →+* ℝ := Int.castRingHom ℝ

private lemma map_mul_i2r {α β γ : Type*} [Fintype β]
    (A : Matrix α β ℤ) (B : Matrix β γ ℤ) :
    (A * B).map i2r = A.map i2r * B.map i2r :=
  Matrix.map_mul

private lemma map_neg_i2r {α β : Type*} (A : Matrix α β ℤ) :
    (-A).map i2r = -(A.map i2r) := by
  ext i j; simp

private lemma map_transpose_i2r {α β : Type*} (A : Matrix α β ℤ) :
    Aᵀ.map i2r = (A.map i2r)ᵀ :=
  rfl

private lemma LZ_cast :
    LxZ.map i2r = Lx ∧ LyZ.map i2r = Ly ∧ LzZ.map i2r = Lz := by
  refine ⟨?_, ?_, ?_⟩ <;>
  (ext i j; fin_cases i <;> fin_cases j <;> simp [LxZ, LyZ, LzZ, Lx, Ly, Lz])

private lemma RZ_cast :
    RxZ.map i2r = Physics.SpaceTime.ComplexTick.Rx ∧
    RyZ.map i2r = Physics.SpaceTime.ComplexTick.Ry ∧
    RzZ.map i2r = Physics.SpaceTime.ComplexTick.Rz := by
  refine ⟨?_, ?_, ?_⟩ <;>
  (ext i j; fin_cases i <;> fin_cases j <;>
    simp [RxZ, RyZ, RzZ, Physics.SpaceTime.ComplexTick.Rx, Physics.SpaceTime.ComplexTick.Ry,
      Physics.SpaceTime.ComplexTick.Rz])

private def perm4Z (σ : Equiv.Perm (Fin 4)) : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of fun i j => if i = σ j then 1 else 0

private lemma perm4Z_cast (σ : Equiv.Perm (Fin 4)) :
    (perm4Z σ).map i2r = perm4 σ := by
  ext i j
  simp [perm4Z, perm4, apply_ite]

private def LDirsZ : List (Matrix (Fin 4) (Fin 4) ℤ) := [LxZ, -LxZ, LyZ, -LyZ, LzZ, -LzZ]
private def RDirsZ : List (Matrix (Fin 4) (Fin 4) ℤ) := [RxZ, -RxZ, RyZ, -RyZ, RzZ, -RzZ]

private lemma perm4Z_L_iff_even :
    ∀ σ : Equiv.Perm (Fin 4),
      (perm4Z σ * LxZ * (perm4Z σ)ᵀ ∈ LDirsZ ∧
       perm4Z σ * LyZ * (perm4Z σ)ᵀ ∈ LDirsZ ∧
       perm4Z σ * LzZ * (perm4Z σ)ᵀ ∈ LDirsZ) ↔
      Equiv.Perm.sign σ = 1 := by
  decide +kernel

private lemma perm4Z_odd_L_to_R :
    ∀ σ : Equiv.Perm (Fin 4), Equiv.Perm.sign σ = -1 →
      perm4Z σ * LxZ * (perm4Z σ)ᵀ ∈ RDirsZ ∧
      perm4Z σ * LyZ * (perm4Z σ)ᵀ ∈ RDirsZ ∧
      perm4Z σ * LzZ * (perm4Z σ)ᵀ ∈ RDirsZ := by
  decide +kernel

private lemma card_even_odd_perm4 :
    Fintype.card {σ : Equiv.Perm (Fin 4) // Equiv.Perm.sign σ = 1} = 12 ∧
    Fintype.card {σ : Equiv.Perm (Fin 4) // Equiv.Perm.sign σ = -1} = 12 := by
  decide +kernel

/-- The `12` even permutations (`Equiv.Perm.sign σ = 1`) are EXACTLY the permutations of `Fin 4`
that preserve `{±Lx, ±Ly, ±Lz}` by conjugation. All `12` odd permutations map `{Lx, Ly, Lz}` to
the right-turn triple `{±Rx, ±Ry, ±Rz}`. -/
theorem perm4_preserves_L_iff_even (σ : Equiv.Perm (Fin 4)) :
    let LDirs : Set M4 := {Lx, -Lx, Ly, -Ly, Lz, -Lz}
    let RDirs : Set M4 := {Physics.SpaceTime.ComplexTick.Rx, -Physics.SpaceTime.ComplexTick.Rx,
      Physics.SpaceTime.ComplexTick.Ry, -Physics.SpaceTime.ComplexTick.Ry,
      Physics.SpaceTime.ComplexTick.Rz, -Physics.SpaceTime.ComplexTick.Rz}
    ((perm4 σ * Lx * (perm4 σ)ᵀ ∈ LDirs ∧
      perm4 σ * Ly * (perm4 σ)ᵀ ∈ LDirs ∧
      perm4 σ * Lz * (perm4 σ)ᵀ ∈ LDirs) ↔ Equiv.Perm.sign σ = 1) ∧
    (Equiv.Perm.sign σ = -1 →
      perm4 σ * Lx * (perm4 σ)ᵀ ∈ RDirs ∧
      perm4 σ * Ly * (perm4 σ)ᵀ ∈ RDirs ∧
      perm4 σ * Lz * (perm4 σ)ᵀ ∈ RDirs) := by
  intro LDirs RDirs
  have hcast : ∀ M : Matrix (Fin 4) (Fin 4) ℤ,
      (perm4Z σ * M * (perm4Z σ)ᵀ).map i2r = perm4 σ * M.map i2r * (perm4 σ)ᵀ := by
    intro M
    rw [map_mul_i2r, map_mul_i2r, perm4Z_cast, map_transpose_i2r, perm4Z_cast]
  have hinj : Function.Injective (Matrix.map · i2r : Matrix (Fin 4) (Fin 4) ℤ → M4) := by
    intro X Y hXY; ext i j
    exact Int.cast_injective (congrFun (congrFun hXY i) j)
  have hmemL : ∀ A : Matrix (Fin 4) (Fin 4) ℤ,
      A ∈ LDirsZ ↔ A.map i2r ∈ LDirs := by
    intro A
    simp only [LDirsZ, List.mem_cons, List.not_mem_nil, or_false, LDirs, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
      · left; exact LZ_cast.1
      · right; left; rw [map_neg_i2r, LZ_cast.1]
      · right; right; left; exact LZ_cast.2.1
      · right; right; right; left; rw [map_neg_i2r, LZ_cast.2.1]
      · right; right; right; right; left; exact LZ_cast.2.2
      · right; right; right; right; right; rw [map_neg_i2r, LZ_cast.2.2]
    · rintro (h | h | h | h | h | h)
      · left; exact hinj (h.trans LZ_cast.1.symm)
      · right; left; exact hinj (by change A.map i2r = (-LxZ).map i2r; rw [h, map_neg_i2r, LZ_cast.1])
      · right; right; left; exact hinj (h.trans LZ_cast.2.1.symm)
      · right; right; right; left
        exact hinj (by change A.map i2r = (-LyZ).map i2r; rw [h, map_neg_i2r, LZ_cast.2.1])
      · right; right; right; right; left; exact hinj (h.trans LZ_cast.2.2.symm)
      · right; right; right; right; right
        exact hinj (by change A.map i2r = (-LzZ).map i2r; rw [h, map_neg_i2r, LZ_cast.2.2])
  have hmemR : ∀ A : Matrix (Fin 4) (Fin 4) ℤ,
      A ∈ RDirsZ → A.map i2r ∈ RDirs := by
    intro A hA
    simp only [RDirsZ, List.mem_cons, List.not_mem_nil, or_false] at hA
    simp only [RDirs, Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases hA with rfl | rfl | rfl | rfl | rfl | rfl
    · left; exact RZ_cast.1
    · right; left; rw [map_neg_i2r, RZ_cast.1]
    · right; right; left; exact RZ_cast.2.1
    · right; right; right; left; rw [map_neg_i2r, RZ_cast.2.1]
    · right; right; right; right; left; exact RZ_cast.2.2
    · right; right; right; right; right; rw [map_neg_i2r, RZ_cast.2.2]
  refine ⟨?_, ?_⟩
  · have hZ := perm4Z_L_iff_even σ
    rw [hmemL, hmemL, hmemL, hcast LxZ, hcast LyZ, hcast LzZ,
      LZ_cast.1, LZ_cast.2.1, LZ_cast.2.2] at hZ
    exact hZ
  · intro hodd
    have hZ := perm4Z_odd_L_to_R σ hodd
    refine ⟨?_, ?_, ?_⟩
    · have h1 := hmemR _ hZ.1; rwa [hcast LxZ, LZ_cast.1] at h1
    · have h2 := hmemR _ hZ.2.1; rwa [hcast LyZ, LZ_cast.2.1] at h2
    · have h3 := hmemR _ hZ.2.2; rwa [hcast LzZ, LZ_cast.2.2] at h3

/-- Integer version of `Vs (3/5) (sx/5) (3/5) (sy/5) (3/5) (sz/5)` scaled by `500 = 4 * 5^3`. -/
private def FxZ (c s : ℤ) : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of fun i j => (if i = j then c else 0) - s * LxZ i j
private def FyZ (c s : ℤ) : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of fun i j => (if i = j then c else 0) - s * LyZ i j
private def FzZ (c s : ℤ) : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of fun i j => (if i = j then c else 0) - s * LzZ i j
private def AZ (sx sy sz : ℤ) : Matrix (Fin 4) (Fin 4) ℤ := FzZ 3 sz * FyZ 3 sy * FxZ 3 sx
private def BZ (sx sy sz : ℤ) : Matrix (Fin 4) (Fin 4) ℤ := FxZ 3 sx * FyZ 3 sy * FzZ 3 sz
private def RevZ : Matrix W8 W8 ℤ := Matrix.fromBlocks 0 1 1 0
private def S8Z : Matrix W8 W8 ℤ := Matrix.of fun w w' => if w = w' then -3 else 1
private def VsZ (sx sy sz : ℤ) : Matrix W8 W8 ℤ :=
  RevZ * Matrix.fromBlocks (AZ sx sy sz) 0 0 (BZ sx sy sz) * S8Z
private def signedPerm8Z (σ : Equiv.Perm (Fin 4)) (ε : Fin 4 → Bool) : Matrix W8 W8 ℤ :=
  Matrix.of fun w w' => if w = signedPermW8 σ ε w' then 1 else 0

private lemma signedPerm8Z_cast (σ : Equiv.Perm (Fin 4)) (ε : Fin 4 → Bool) :
    (signedPerm8Z σ ε).map i2r = signedPerm8 σ ε := by
  ext i j
  simp [signedPerm8Z, signedPerm8, apply_ite]

private lemma VsZ_cast (sx sy sz : ℤ) :
    ((1 / 500 : ℝ) • (VsZ sx sy sz).map i2r) =
      Vs (3 / 5) ((sx : ℝ) / 5) (3 / 5) ((sy : ℝ) / 5) (3 / 5) ((sz : ℝ) / 5) := by
  have hFx : ((FxZ 3 sx).map i2r) = (5 : ℝ) • Fx (3 / 5) ((sx : ℝ) / 5) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [FxZ, Fx, LxZ, Lx] <;> ring
  have hFy : ((FyZ 3 sy).map i2r) = (5 : ℝ) • Fy (3 / 5) ((sy : ℝ) / 5) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [FyZ, Fy, LyZ, Ly] <;> ring
  have hFz : ((FzZ 3 sz).map i2r) = (5 : ℝ) • Fz (3 / 5) ((sz : ℝ) / 5) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [FzZ, Fz, LzZ, Lz] <;> ring
  have hA : ((AZ sx sy sz).map i2r) =
      (125 : ℝ) • A (3 / 5) ((sx : ℝ) / 5) (3 / 5) ((sy : ℝ) / 5) (3 / 5) ((sz : ℝ) / 5) := by
    simp only [AZ, map_mul_i2r, hFz, hFy, hFx, Matrix.smul_mul, Matrix.mul_smul, smul_smul, A]
    norm_num
  have hB : ((BZ sx sy sz).map i2r) =
      (125 : ℝ) • B (3 / 5) ((sx : ℝ) / 5) (3 / 5) ((sy : ℝ) / 5) (3 / 5) ((sz : ℝ) / 5) := by
    simp only [BZ, map_mul_i2r, hFx, hFy, hFz, Matrix.smul_mul, Matrix.mul_smul, smul_smul, B]
    norm_num
  have hRev : RevZ.map i2r = Rev := by
    ext i j; rcases i with i | i <;> rcases j with j | j <;>
      simp [RevZ, Rev, Matrix.fromBlocks, Matrix.one_apply]
  have hS8 : S8Z.map i2r = (4 : ℝ) • S8 := by
    ext i j; rcases i with i | i <;> rcases j with j | j <;>
      simp [S8Z, S8, J8, Matrix.one_apply] <;> by_cases hij : i = j <;> simp [hij] <;> norm_num
  have hD2 : (Matrix.fromBlocks (AZ sx sy sz) 0 0 (BZ sx sy sz)).map i2r =
      (125 : ℝ) • D2 (A (3 / 5) ((sx : ℝ) / 5) (3 / 5) ((sy : ℝ) / 5) (3 / 5) ((sz : ℝ) / 5))
        (B (3 / 5) ((sx : ℝ) / 5) (3 / 5) ((sy : ℝ) / 5) (3 / 5) ((sz : ℝ) / 5)) := by
    ext i j; rcases i with i | i <;> rcases j with j | j <;>
      simp only [Matrix.map_apply, D2, Matrix.fromBlocks, Matrix.smul_apply, smul_eq_mul]
    · exact congrFun (congrFun hA i) j
    · simp
    · simp
    · exact congrFun (congrFun hB i) j
  rw [VsZ, map_mul_i2r, map_mul_i2r, hRev, hD2, hS8, Vs]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  norm_num

/-- The Klein four-subgroup `V_4 ⊂ A_4 ⊂ S_4` of `Equiv.Perm (Fin 4)`. -/
def isKlein4 (σ : Equiv.Perm (Fin 4)) : Prop :=
  σ = 1 ∨
  σ = Equiv.swap 0 1 * Equiv.swap 2 3 ∨
  σ = Equiv.swap 0 2 * Equiv.swap 1 3 ∨
  σ = Equiv.swap 0 3 * Equiv.swap 1 2

instance : DecidablePred isKlein4 := fun σ => by
  unfold isKlein4; infer_instance

theorem card_isKlein4 : Fintype.card {σ : Equiv.Perm (Fin 4) // isKlein4 σ} = 4 := by
  decide +kernel

private lemma VsZ_strict_comm_iff :
    ∀ (σ : Equiv.Perm (Fin 4)) (ε : Fin 4 → Bool),
      signedPerm8Z σ ε * VsZ 4 4 4 = VsZ 4 4 4 * signedPerm8Z σ ε ↔
        (σ = 1 ∧ ε = fun _ => false) := by
  decide +kernel

private lemma VsZ_covariant_iff :
    ∀ (σ : Equiv.Perm (Fin 4)) (ε : Fin 4 → Bool),
      (∃ sg : Fin 3 → Bool,
        signedPerm8Z σ ε * VsZ 4 4 4 * (signedPerm8Z σ ε)ᵀ =
          VsZ (if sg 0 then -4 else 4) (if sg 1 then -4 else 4) (if sg 2 then -4 else 4)) ↔
        (isKlein4 σ ∧ ε = fun _ => false) := by
  decide +kernel

/-- **Strict commutation (`24 → 1`):** at unit-normalized equal nonzero momenta `(cx, sx) = (3/5, 4/5)`,
among all `384` signed link permutations `signedPerm8 σ ε`, ONLY `(1, fun _ => false)` commutes
with `CT.Vs` (so `23` of `24` pure permutations fail strict commutation). -/
theorem Vs_strict_comm_iff (σ : Equiv.Perm (Fin 4)) (ε : Fin 4 → Bool) :
    signedPerm8 σ ε * Vs (3 / 5) (4 / 5) (3 / 5) (4 / 5) (3 / 5) (4 / 5) =
        Vs (3 / 5) (4 / 5) (3 / 5) (4 / 5) (3 / 5) (4 / 5) * signedPerm8 σ ε ↔
      (σ = 1 ∧ ε = fun _ => false) := by
  have h500 : (1 / 500 : ℝ) ≠ 0 := by norm_num
  have hV : Vs (3 / 5) (4 / 5) (3 / 5) (4 / 5) (3 / 5) (4 / 5) =
      (1 / 500 : ℝ) • (VsZ 4 4 4).map (Int.castRingHom ℝ) := by
    simpa using (VsZ_cast 4 4 4).symm
  have hinj : Function.Injective (Matrix.map · (Int.castRingHom ℝ) :
      Matrix W8 W8 ℤ → Matrix W8 W8 ℝ) := by
    intro X Y hXY; ext i j
    exact Int.cast_injective (congrFun (congrFun hXY i) j)
  rw [hV, Matrix.mul_smul, Matrix.smul_mul, smul_right_inj h500, ← signedPerm8Z_cast,
    ← Matrix.map_mul, ← Matrix.map_mul, hinj.eq_iff]
  exact VsZ_strict_comm_iff σ ε

/-- **Momentum-covariant symmetry of `CT.Vs` (`24 → 12 → 4`):** at `(3/5, 4/5)`, among all `384`
signed permutations `signedPerm8 σ ε`, conjugation of `CT.Vs` produces `CT.Vs` at some signed
momentum `(3/5, ±4/5, ...)` **iff** `isKlein4 σ ∧ ε = fun _ => false` (the `4` Klein-4 permutations
only; all `20` other permutations of `Fin 4` and all `ε ≠ 0` fail). -/
theorem Vs_covariant_iff_klein4 (σ : Equiv.Perm (Fin 4)) (ε : Fin 4 → Bool) :
    (∃ sg : Fin 3 → Bool,
      signedPerm8 σ ε * Vs (3 / 5) (4 / 5) (3 / 5) (4 / 5) (3 / 5) (4 / 5) * (signedPerm8 σ ε)ᵀ =
        Vs (3 / 5) (if sg 0 then -4 / 5 else 4 / 5)
           (3 / 5) (if sg 1 then -4 / 5 else 4 / 5)
           (3 / 5) (if sg 2 then -4 / 5 else 4 / 5)) ↔
      (isKlein4 σ ∧ ε = fun _ => false) := by
  have h500 : (1 / 500 : ℝ) ≠ 0 := by norm_num
  have hV4 : Vs (3 / 5) (4 / 5) (3 / 5) (4 / 5) (3 / 5) (4 / 5) =
      (1 / 500 : ℝ) • (VsZ 4 4 4).map (Int.castRingHom ℝ) := by
    simpa using (VsZ_cast 4 4 4).symm
  have hVsg : ∀ sg : Fin 3 → Bool,
      Vs (3 / 5) (if sg 0 then -4 / 5 else 4 / 5)
         (3 / 5) (if sg 1 then -4 / 5 else 4 / 5)
         (3 / 5) (if sg 2 then -4 / 5 else 4 / 5) =
      (1 / 500 : ℝ) •
        (VsZ (if sg 0 then -4 else 4) (if sg 1 then -4 else 4) (if sg 2 then -4 else 4)).map
          (Int.castRingHom ℝ) := by
    intro sg
    have h0 := VsZ_cast (if sg 0 then -4 else 4) (if sg 1 then -4 else 4) (if sg 2 then -4 else 4)
    have hcast : ∀ b : Bool, (((if b then (-4 : ℤ) else 4) : ℤ) : ℝ) / 5 = if b then -4 / 5 else 4 / 5 := by
      intro b; cases b <;> norm_num
    rw [hcast (sg 0), hcast (sg 1), hcast (sg 2)] at h0
    exact h0.symm
  have hinj : Function.Injective (Matrix.map · (Int.castRingHom ℝ) :
      Matrix W8 W8 ℤ → Matrix W8 W8 ℝ) := by
    intro X Y hXY; ext i j
    exact Int.cast_injective (congrFun (congrFun hXY i) j)
  have hiff : ∀ sg : Fin 3 → Bool,
      signedPerm8 σ ε * Vs (3 / 5) (4 / 5) (3 / 5) (4 / 5) (3 / 5) (4 / 5) * (signedPerm8 σ ε)ᵀ =
        Vs (3 / 5) (if sg 0 then -4 / 5 else 4 / 5)
           (3 / 5) (if sg 1 then -4 / 5 else 4 / 5)
           (3 / 5) (if sg 2 then -4 / 5 else 4 / 5) ↔
      signedPerm8Z σ ε * VsZ 4 4 4 * (signedPerm8Z σ ε)ᵀ =
        VsZ (if sg 0 then -4 else 4) (if sg 1 then -4 else 4) (if sg 2 then -4 else 4) := by
    intro sg
    rw [hV4, hVsg sg, Matrix.mul_smul, Matrix.smul_mul, smul_right_inj h500,
      ← signedPerm8Z_cast, ← Matrix.transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, hinj.eq_iff]
  simp_rw [hiff]
  exact VsZ_covariant_iff σ ε

/-! #### Exact symbolic Klein-4 covariance on `CT.Vs` for all real `(cx, sx, cy, sy, cz, sz)` -/

private lemma conj_F_pos (P : M4) (hP : P * Pᵀ = 1) {L : M4} (hL : P * L * Pᵀ = L) (c s : ℝ) :
    P * (c • 1 - s • L) * Pᵀ = c • 1 - s • L := by
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hP, hL]

private lemma conj_F_neg (P : M4) (hP : P * Pᵀ = 1) {L : M4} (hL : P * L * Pᵀ = -L) (c s : ℝ) :
    P * (c • 1 - s • L) * Pᵀ = c • 1 - (-s) • L := by
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hP,
    Matrix.mul_smul, Matrix.smul_mul, hL, smul_neg, neg_smul]

private lemma conj_D2_Vs (σ : Equiv.Perm (Fin 4))
    (hx : perm4 σ * Lx * (perm4 σ)ᵀ = Lx ∨ perm4 σ * Lx * (perm4 σ)ᵀ = -Lx)
    (hy : perm4 σ * Ly * (perm4 σ)ᵀ = Ly ∨ perm4 σ * Ly * (perm4 σ)ᵀ = -Ly)
    (hz : perm4 σ * Lz * (perm4 σ)ᵀ = Lz ∨ perm4 σ * Lz * (perm4 σ)ᵀ = -Lz)
    (cx sx cy sy cz sz : ℝ) :
    let sx' := if perm4 σ * Lx * (perm4 σ)ᵀ = Lx then sx else -sx
    let sy' := if perm4 σ * Ly * (perm4 σ)ᵀ = Ly then sy else -sy
    let sz' := if perm4 σ * Lz * (perm4 σ)ᵀ = Lz then sz else -sz
    perm8 σ * Vs cx sx cy sy cz sz * (perm8 σ)ᵀ = Vs cx sx' cy sy' cz sz' := by
  intro sx' sy' sz'
  set P := perm4 σ
  have hP1 : P * Pᵀ = 1 := perm4_orth σ
  have hP2 : Pᵀ * P = 1 := perm4_orth' σ
  have hFx : P * Fx cx sx * Pᵀ = Fx cx sx' := by
    dsimp only [sx', Fx]
    rcases hx with hx | hx
    · rw [ite_eq_left_iff.mpr (fun h => False.elim (h hx))]; exact conj_F_pos P hP1 hx cx sx
    · have hne : P * Lx * Pᵀ ≠ Lx := by
        rw [hx]; intro heq
        have h00 := congrFun (congrFun heq 0) 1
        simp [Lx] at h00
        norm_num at h00
      rw [ite_eq_right_iff.mpr (fun h => False.elim (hne h))]; exact conj_F_neg P hP1 hx cx sx
  have hFy : P * Fy cy sy * Pᵀ = Fy cy sy' := by
    dsimp only [sy', Fy]
    rcases hy with hy | hy
    · rw [ite_eq_left_iff.mpr (fun h => False.elim (h hy))]; exact conj_F_pos P hP1 hy cy sy
    · have hne : P * Ly * Pᵀ ≠ Ly := by
        rw [hy]; intro heq
        have h00 := congrFun (congrFun heq 0) 2
        simp [Ly] at h00
        norm_num at h00
      rw [ite_eq_right_iff.mpr (fun h => False.elim (hne h))]; exact conj_F_neg P hP1 hy cy sy
  have hFz : P * Fz cz sz * Pᵀ = Fz cz sz' := by
    dsimp only [sz', Fz]
    rcases hz with hz | hz
    · rw [ite_eq_left_iff.mpr (fun h => False.elim (h hz))]; exact conj_F_pos P hP1 hz cz sz
    · have hne : P * Lz * Pᵀ ≠ Lz := by
        rw [hz]; intro heq
        have h00 := congrFun (congrFun heq 0) 3
        simp [Lz] at h00
        norm_num at h00
      rw [ite_eq_right_iff.mpr (fun h => False.elim (hne h))]; exact conj_F_neg P hP1 hz cz sz
  have hA : P * A cx sx cy sy cz sz * Pᵀ = A cx sx' cy sy' cz sz' := by
    calc P * (Fz cz sz * Fy cy sy * Fx cx sx) * Pᵀ
        = P * Fz cz sz * 1 * Fy cy sy * 1 * Fx cx sx * Pᵀ := by
          simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = P * Fz cz sz * (Pᵀ * P) * Fy cy sy * (Pᵀ * P) * Fx cx sx * Pᵀ := by
          simp only [hP2]
      _ = (P * Fz cz sz * Pᵀ) * (P * Fy cy sy * Pᵀ) * (P * Fx cx sx * Pᵀ) := by
          simp only [Matrix.mul_assoc]
      _ = A cx sx' cy sy' cz sz' := by rw [hFz, hFy, hFx, A]
  have hB : P * B cx sx cy sy cz sz * Pᵀ = B cx sx' cy sy' cz sz' := by
    calc P * (Fx cx sx * Fy cy sy * Fz cz sz) * Pᵀ
        = P * Fx cx sx * 1 * Fy cy sy * 1 * Fz cz sz * Pᵀ := by
          simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = P * Fx cx sx * (Pᵀ * P) * Fy cy sy * (Pᵀ * P) * Fz cz sz * Pᵀ := by
          simp only [hP2]
      _ = (P * Fx cx sx * Pᵀ) * (P * Fy cy sy * Pᵀ) * (P * Fz cz sz * Pᵀ) := by
          simp only [Matrix.mul_assoc]
      _ = B cx sx' cy sy' cz sz' := by rw [hFx, hFy, hFz, B]
  have hS : perm8 σ * S8 = S8 * perm8 σ := (perm8_comm_S8_Rev σ).1
  have hR : perm8 σ * Rev = Rev * perm8 σ := (perm8_comm_S8_Rev σ).2
  have h8 : perm8 σ * (perm8 σ)ᵀ = 1 := perm8_orth σ
  have h8' : (perm8 σ)ᵀ * perm8 σ = 1 := perm8_orth' σ
  calc perm8 σ * Vs cx sx cy sy cz sz * (perm8 σ)ᵀ
      = perm8 σ * Rev * D2 (A cx sx cy sy cz sz) (B cx sx cy sy cz sz) * S8 * (perm8 σ)ᵀ := by
        simp [Vs, Matrix.mul_assoc]
    _ = Rev * (perm8 σ * D2 (A cx sx cy sy cz sz) (B cx sx cy sy cz sz) * (perm8 σ)ᵀ) * S8 := by
        rw [hR]
        have hS' : S8 * (perm8 σ)ᵀ = (perm8 σ)ᵀ * S8 := by
          calc S8 * (perm8 σ)ᵀ
              = (perm8 σ)ᵀ * (perm8 σ * S8) * (perm8 σ)ᵀ := by
                rw [← Matrix.mul_assoc (perm8 σ)ᵀ, h8', Matrix.one_mul]
            _ = (perm8 σ)ᵀ * (S8 * perm8 σ) * (perm8 σ)ᵀ := by rw [hS]
            _ = (perm8 σ)ᵀ * S8 := by simp only [Matrix.mul_assoc, h8, Matrix.mul_one]
        simp only [Matrix.mul_assoc, hS']
    _ = Vs cx sx' cy sy' cz sz' := by
        rw [perm8, D2_transpose, D2_mul, D2_mul, hA, hB]
        simp [Vs, Matrix.mul_assoc]

private lemma k0123_L :
    perm4 (Equiv.swap 0 1 * Equiv.swap 2 3) * Lx * (perm4 (Equiv.swap 0 1 * Equiv.swap 2 3))ᵀ = -Lx ∧
    perm4 (Equiv.swap 0 1 * Equiv.swap 2 3) * Ly * (perm4 (Equiv.swap 0 1 * Equiv.swap 2 3))ᵀ = -Ly ∧
    perm4 (Equiv.swap 0 1 * Equiv.swap 2 3) * Lz * (perm4 (Equiv.swap 0 1 * Equiv.swap 2 3))ᵀ = Lz := by
  have h1 : perm4Z (Equiv.swap 0 1 * Equiv.swap 2 3) * LxZ *
      (perm4Z (Equiv.swap 0 1 * Equiv.swap 2 3))ᵀ = -LxZ := by decide +kernel
  have h2 : perm4Z (Equiv.swap 0 1 * Equiv.swap 2 3) * LyZ *
      (perm4Z (Equiv.swap 0 1 * Equiv.swap 2 3))ᵀ = -LyZ := by decide +kernel
  have h3 : perm4Z (Equiv.swap 0 1 * Equiv.swap 2 3) * LzZ *
      (perm4Z (Equiv.swap 0 1 * Equiv.swap 2 3))ᵀ = LzZ := by decide +kernel
  refine ⟨?_, ?_, ?_⟩
  · have t := congrArg (Matrix.map · i2r) h1
    rwa [map_mul_i2r, map_mul_i2r, perm4Z_cast, map_transpose_i2r, perm4Z_cast, map_neg_i2r,
      LZ_cast.1] at t
  · have t := congrArg (Matrix.map · i2r) h2
    rwa [map_mul_i2r, map_mul_i2r, perm4Z_cast, map_transpose_i2r, perm4Z_cast, map_neg_i2r,
      LZ_cast.2.1] at t
  · have t := congrArg (Matrix.map · i2r) h3
    rwa [map_mul_i2r, map_mul_i2r, perm4Z_cast, map_transpose_i2r, perm4Z_cast, LZ_cast.2.2] at t

private lemma k0213_L :
    perm4 (Equiv.swap 0 2 * Equiv.swap 1 3) * Lx * (perm4 (Equiv.swap 0 2 * Equiv.swap 1 3))ᵀ = Lx ∧
    perm4 (Equiv.swap 0 2 * Equiv.swap 1 3) * Ly * (perm4 (Equiv.swap 0 2 * Equiv.swap 1 3))ᵀ = -Ly ∧
    perm4 (Equiv.swap 0 2 * Equiv.swap 1 3) * Lz * (perm4 (Equiv.swap 0 2 * Equiv.swap 1 3))ᵀ = -Lz := by
  have h1 : perm4Z (Equiv.swap 0 2 * Equiv.swap 1 3) * LxZ *
      (perm4Z (Equiv.swap 0 2 * Equiv.swap 1 3))ᵀ = LxZ := by decide +kernel
  have h2 : perm4Z (Equiv.swap 0 2 * Equiv.swap 1 3) * LyZ *
      (perm4Z (Equiv.swap 0 2 * Equiv.swap 1 3))ᵀ = -LyZ := by decide +kernel
  have h3 : perm4Z (Equiv.swap 0 2 * Equiv.swap 1 3) * LzZ *
      (perm4Z (Equiv.swap 0 2 * Equiv.swap 1 3))ᵀ = -LzZ := by decide +kernel
  refine ⟨?_, ?_, ?_⟩
  · have t := congrArg (Matrix.map · i2r) h1
    rwa [map_mul_i2r, map_mul_i2r, perm4Z_cast, map_transpose_i2r, perm4Z_cast, LZ_cast.1] at t
  · have t := congrArg (Matrix.map · i2r) h2
    rwa [map_mul_i2r, map_mul_i2r, perm4Z_cast, map_transpose_i2r, perm4Z_cast, map_neg_i2r,
      LZ_cast.2.1] at t
  · have t := congrArg (Matrix.map · i2r) h3
    rwa [map_mul_i2r, map_mul_i2r, perm4Z_cast, map_transpose_i2r, perm4Z_cast, map_neg_i2r,
      LZ_cast.2.2] at t

private lemma k0312_L :
    perm4 (Equiv.swap 0 3 * Equiv.swap 1 2) * Lx * (perm4 (Equiv.swap 0 3 * Equiv.swap 1 2))ᵀ = -Lx ∧
    perm4 (Equiv.swap 0 3 * Equiv.swap 1 2) * Ly * (perm4 (Equiv.swap 0 3 * Equiv.swap 1 2))ᵀ = Ly ∧
    perm4 (Equiv.swap 0 3 * Equiv.swap 1 2) * Lz * (perm4 (Equiv.swap 0 3 * Equiv.swap 1 2))ᵀ = -Lz := by
  have h1 : perm4Z (Equiv.swap 0 3 * Equiv.swap 1 2) * LxZ *
      (perm4Z (Equiv.swap 0 3 * Equiv.swap 1 2))ᵀ = -LxZ := by decide +kernel
  have h2 : perm4Z (Equiv.swap 0 3 * Equiv.swap 1 2) * LyZ *
      (perm4Z (Equiv.swap 0 3 * Equiv.swap 1 2))ᵀ = LyZ := by decide +kernel
  have h3 : perm4Z (Equiv.swap 0 3 * Equiv.swap 1 2) * LzZ *
      (perm4Z (Equiv.swap 0 3 * Equiv.swap 1 2))ᵀ = -LzZ := by decide +kernel
  refine ⟨?_, ?_, ?_⟩
  · have t := congrArg (Matrix.map · i2r) h1
    rwa [map_mul_i2r, map_mul_i2r, perm4Z_cast, map_transpose_i2r, perm4Z_cast, map_neg_i2r,
      LZ_cast.1] at t
  · have t := congrArg (Matrix.map · i2r) h2
    rwa [map_mul_i2r, map_mul_i2r, perm4Z_cast, map_transpose_i2r, perm4Z_cast, LZ_cast.2.1] at t
  · have t := congrArg (Matrix.map · i2r) h3
    rwa [map_mul_i2r, map_mul_i2r, perm4Z_cast, map_transpose_i2r, perm4Z_cast, map_neg_i2r,
      LZ_cast.2.2] at t

/-- **Exact symbolic Klein-4 covariance of `CT.Vs`:** for ALL real `(cx, sx, cy, sy, cz, sz)`,
the four elements of `V_4` intertwine `CT.Vs` with two momentum signs flipped. -/
theorem klein4_Vs_exact (cx sx cy sy cz sz : ℝ) :
    (perm8 1 * Vs cx sx cy sy cz sz * (perm8 1)ᵀ = Vs cx sx cy sy cz sz) ∧
    (perm8 (Equiv.swap 0 1 * Equiv.swap 2 3) * Vs cx sx cy sy cz sz *
        (perm8 (Equiv.swap 0 1 * Equiv.swap 2 3))ᵀ = Vs cx (-sx) cy (-sy) cz sz) ∧
    (perm8 (Equiv.swap 0 2 * Equiv.swap 1 3) * Vs cx sx cy sy cz sz *
        (perm8 (Equiv.swap 0 2 * Equiv.swap 1 3))ᵀ = Vs cx sx cy (-sy) cz (-sz)) ∧
    (perm8 (Equiv.swap 0 3 * Equiv.swap 1 2) * Vs cx sx cy sy cz sz *
        (perm8 (Equiv.swap 0 3 * Equiv.swap 1 2))ᵀ = Vs cx (-sx) cy sy cz (-sz)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : perm8 1 = 1 := by
      ext i j
      rcases i with i | i <;> rcases j with j | j <;>
        simp [perm8, perm4, D2, Matrix.one_apply] <;> rfl
    simp [h1]
  · have hk := k0123_L
    have h := conj_D2_Vs (Equiv.swap 0 1 * Equiv.swap 2 3)
      (Or.inr hk.1) (Or.inr hk.2.1) (Or.inl hk.2.2) cx sx cy sy cz sz
    have hne1 : perm4 (Equiv.swap 0 1 * Equiv.swap 2 3) * Lx *
        (perm4 (Equiv.swap 0 1 * Equiv.swap 2 3))ᵀ ≠ Lx := by
      rw [hk.1]; intro heq; have h0 := congrFun (congrFun heq 0) 1; simp [Lx] at h0; norm_num at h0
    have hne2 : perm4 (Equiv.swap 0 1 * Equiv.swap 2 3) * Ly *
        (perm4 (Equiv.swap 0 1 * Equiv.swap 2 3))ᵀ ≠ Ly := by
      rw [hk.2.1]; intro heq; have h0 := congrFun (congrFun heq 0) 2; simp [Ly] at h0; norm_num at h0
    simpa [hne1, hne2, hk.2.2] using h
  · have hk := k0213_L
    have h := conj_D2_Vs (Equiv.swap 0 2 * Equiv.swap 1 3)
      (Or.inl hk.1) (Or.inr hk.2.1) (Or.inr hk.2.2) cx sx cy sy cz sz
    have hne2 : perm4 (Equiv.swap 0 2 * Equiv.swap 1 3) * Ly *
        (perm4 (Equiv.swap 0 2 * Equiv.swap 1 3))ᵀ ≠ Ly := by
      rw [hk.2.1]; intro heq; have h0 := congrFun (congrFun heq 0) 2; simp [Ly] at h0; norm_num at h0
    have hne3 : perm4 (Equiv.swap 0 2 * Equiv.swap 1 3) * Lz *
        (perm4 (Equiv.swap 0 2 * Equiv.swap 1 3))ᵀ ≠ Lz := by
      rw [hk.2.2]; intro heq; have h0 := congrFun (congrFun heq 0) 3; simp [Lz] at h0; norm_num at h0
    simpa [hk.1, hne2, hne3] using h
  · have hk := k0312_L
    have h := conj_D2_Vs (Equiv.swap 0 3 * Equiv.swap 1 2)
      (Or.inr hk.1) (Or.inl hk.2.1) (Or.inr hk.2.2) cx sx cy sy cz sz
    have hne1 : perm4 (Equiv.swap 0 3 * Equiv.swap 1 2) * Lx *
        (perm4 (Equiv.swap 0 3 * Equiv.swap 1 2))ᵀ ≠ Lx := by
      rw [hk.1]; intro heq; have h0 := congrFun (congrFun heq 0) 1; simp [Lx] at h0; norm_num at h0
    have hne3 : perm4 (Equiv.swap 0 3 * Equiv.swap 1 2) * Lz *
        (perm4 (Equiv.swap 0 3 * Equiv.swap 1 2))ᵀ ≠ Lz := by
      rw [hk.2.2]; intro heq; have h0 := congrFun (congrFun heq 0) 3; simp [Lz] at h0; norm_num at h0
    simpa [hne1, hk.2.1, hne3] using h

/-! #### Explicit failing permutations on `CT.Vs` -/

/-- The cyclic permutation `1 ↦ 2 ↦ 3 ↦ 1` (`0 ↦ 0`), corresponding to `ThirdsOnLinks.Pc`.
It is an EVEN permutation (`sign = 1`) and cycles `(Lx, Ly, Lz) ↦ (Ly, Lz, Lx)`. -/
def permCyc : Equiv.Perm (Fin 4) := Equiv.swap 1 3 * Equiv.swap 1 2

theorem permCyc_even_and_cycles_L :
    Equiv.Perm.sign permCyc = 1 ∧
    perm4 permCyc * Lx * (perm4 permCyc)ᵀ = Ly ∧
    perm4 permCyc * Ly * (perm4 permCyc)ᵀ = Lz ∧
    perm4 permCyc * Lz * (perm4 permCyc)ᵀ = Lx := by
  have hs : Equiv.Perm.sign permCyc = 1 := by decide +kernel
  have h1 : perm4Z permCyc * LxZ * (perm4Z permCyc)ᵀ = LyZ := by decide +kernel
  have h2 : perm4Z permCyc * LyZ * (perm4Z permCyc)ᵀ = LzZ := by decide +kernel
  have h3 : perm4Z permCyc * LzZ * (perm4Z permCyc)ᵀ = LxZ := by decide +kernel
  refine ⟨hs, ?_, ?_, ?_⟩
  · have t := congrArg (Matrix.map · i2r) h1
    rwa [map_mul_i2r, map_mul_i2r, perm4Z_cast, map_transpose_i2r, perm4Z_cast, LZ_cast.1,
      LZ_cast.2.1] at t
  · have t := congrArg (Matrix.map · i2r) h2
    rwa [map_mul_i2r, map_mul_i2r, perm4Z_cast, map_transpose_i2r, perm4Z_cast, LZ_cast.2.1,
      LZ_cast.2.2] at t
  · have t := congrArg (Matrix.map · i2r) h3
    rwa [map_mul_i2r, map_mul_i2r, perm4Z_cast, map_transpose_i2r, perm4Z_cast, LZ_cast.2.2,
      LZ_cast.1] at t

/-- **Failing even permutation (fixed order of the thirds):** although `permCyc` is even and
cycles the quaternion units `(Lx, Ly, Lz) ↦ (Ly, Lz, Lx)`, it FAILS both strict commutation and
momentum-covariant conjugation of `CT.Vs` at `(3/5, 4/5)` (because `Fz Fy Fx ≠ Fx Fz Fy`). -/
theorem permCyc_fails_Vs :
    ¬ isKlein4 permCyc ∧
    perm8 permCyc * Vs (3 / 5) (4 / 5) (3 / 5) (4 / 5) (3 / 5) (4 / 5) ≠
      Vs (3 / 5) (4 / 5) (3 / 5) (4 / 5) (3 / 5) (4 / 5) * perm8 permCyc ∧
    ∀ sg : Fin 3 → Bool,
      perm8 permCyc * Vs (3 / 5) (4 / 5) (3 / 5) (4 / 5) (3 / 5) (4 / 5) * (perm8 permCyc)ᵀ ≠
        Vs (3 / 5) (if sg 0 then -4 / 5 else 4 / 5)
           (3 / 5) (if sg 1 then -4 / 5 else 4 / 5)
           (3 / 5) (if sg 2 then -4 / 5 else 4 / 5) := by
  have hnk : ¬ isKlein4 permCyc := by decide +kernel
  have hne : permCyc ≠ 1 := by decide +kernel
  refine ⟨hnk, ?_, ?_⟩
  · intro h
    rw [perm8_eq_signedPerm8, Vs_strict_comm_iff] at h
    exact hne h.1
  · intro sg h
    have hex : ∃ sg' : Fin 3 → Bool,
        signedPerm8 permCyc (fun _ => false) *
            Vs (3 / 5) (4 / 5) (3 / 5) (4 / 5) (3 / 5) (4 / 5) *
            (signedPerm8 permCyc (fun _ => false))ᵀ =
          Vs (3 / 5) (if sg' 0 then -4 / 5 else 4 / 5)
             (3 / 5) (if sg' 1 then -4 / 5 else 4 / 5)
             (3 / 5) (if sg' 2 then -4 / 5 else 4 / 5) :=
      ⟨sg, by simpa [← perm8_eq_signedPerm8] using h⟩
    rw [Vs_covariant_iff_klein4] at hex
    exact hnk hex.1

/-- **Failing odd permutation (`concrete_swap_10` reflection):** `Equiv.swap 2 3` has `sign = -1`,
reverses orientation (`perm4 (swap 2 3) * Lx * (perm4 (swap 2 3))ᵀ = Rx`), and FAILS both strict
commutation and momentum-covariant conjugation of `CT.Vs` at `(3/5, 4/5)`. -/
theorem swap23_fails_Vs :
    Equiv.Perm.sign (Equiv.swap (2 : Fin 4) 3) = -1 ∧
    perm4 (Equiv.swap 2 3) * Lx * (perm4 (Equiv.swap 2 3))ᵀ = Physics.SpaceTime.ComplexTick.Rx ∧
    perm8 (Equiv.swap 2 3) * Vs (3 / 5) (4 / 5) (3 / 5) (4 / 5) (3 / 5) (4 / 5) ≠
      Vs (3 / 5) (4 / 5) (3 / 5) (4 / 5) (3 / 5) (4 / 5) * perm8 (Equiv.swap 2 3) ∧
    ∀ sg : Fin 3 → Bool,
      perm8 (Equiv.swap 2 3) * Vs (3 / 5) (4 / 5) (3 / 5) (4 / 5) (3 / 5) (4 / 5) *
          (perm8 (Equiv.swap 2 3))ᵀ ≠
        Vs (3 / 5) (if sg 0 then -4 / 5 else 4 / 5)
           (3 / 5) (if sg 1 then -4 / 5 else 4 / 5)
           (3 / 5) (if sg 2 then -4 / 5 else 4 / 5) := by
  have hs : Equiv.Perm.sign (Equiv.swap (2 : Fin 4) 3) = -1 := by decide +kernel
  have hnk : ¬ isKlein4 (Equiv.swap (2 : Fin 4) 3) := by decide +kernel
  have hne : Equiv.swap (2 : Fin 4) 3 ≠ 1 := by decide +kernel
  have hL : perm4Z (Equiv.swap 2 3) * LxZ * (perm4Z (Equiv.swap 2 3))ᵀ = RxZ := by decide +kernel
  refine ⟨hs, ?_, ?_, ?_⟩
  · have t := congrArg (Matrix.map · i2r) hL
    rwa [map_mul_i2r, map_mul_i2r, perm4Z_cast, map_transpose_i2r, perm4Z_cast, LZ_cast.1,
      RZ_cast.1] at t
  · intro h
    rw [perm8_eq_signedPerm8, Vs_strict_comm_iff] at h
    exact hne h.1
  · intro sg h
    have hex : ∃ sg' : Fin 3 → Bool,
        signedPerm8 (Equiv.swap 2 3) (fun _ => false) *
            Vs (3 / 5) (4 / 5) (3 / 5) (4 / 5) (3 / 5) (4 / 5) *
            (signedPerm8 (Equiv.swap 2 3) (fun _ => false))ᵀ =
          Vs (3 / 5) (if sg' 0 then -4 / 5 else 4 / 5)
             (3 / 5) (if sg' 1 then -4 / 5 else 4 / 5)
             (3 / 5) (if sg' 2 then -4 / 5 else 4 / 5) :=
      ⟨sg, by simpa [← perm8_eq_signedPerm8] using h⟩
    rw [Vs_covariant_iff_klein4] at hex
    exact hnk hex.1

/-- Although `20` of the `24` permutations fail to intertwine the matrix `CT.Vs` because of the
fixed order of the thirds, the scalars `nn`, `cc`, `pp` of `CT.annihilator_Vs` are symmetric under
all `6` axis permutations `π : Equiv.Perm (Fin 3)` and all `8` momentum sign flips `sg : Fin 3 → Bool`. -/
theorem scalars_symmetric (π : Equiv.Perm (Fin 3)) (sg : Fin 3 → Bool)
    (c s : Fin 3 → ℝ) :
    let c' : Fin 3 → ℝ := fun a => c (π a)
    let s' : Fin 3 → ℝ := fun a => if sg a then -s (π a) else s (π a)
    nn (c' 0) (s' 0) (c' 1) (s' 1) (c' 2) (s' 2) = nn (c 0) (s 0) (c 1) (s 1) (c 2) (s 2) ∧
    cc (c' 0) (c' 1) (c' 2) = cc (c 0) (c 1) (c 2) ∧
    pp (c' 0) (s' 0) (c' 1) (s' 1) (c' 2) (s' 2) = pp (c 0) (s 0) (c 1) (s 1) (c 2) (s 2) := by
  intro c' s'
  have hsq : ∀ a : Fin 3, s' a * s' a = s (π a) * s (π a) := by
    intro a; dsimp only [s']; cases sg a <;> simp
  have hfin : ∀ f : Fin 3 → ℝ, f (π 0) * f (π 1) * f (π 2) = f 0 * f 1 * f 2 := by
    intro f
    have h := Equiv.prod_comp π f
    simpa [Fin.prod_univ_three, mul_assoc] using h
  refine ⟨?_, ?_, ?_⟩
  · simp only [nn, hsq]
    exact hfin (fun a => c a * c a + s a * s a)
  · simp only [cc]
    exact hfin c
  · simp only [pp, hsq]
    exact hfin (fun a => c a * c a - s a * s a)

/-! ### 5. Collecting theorem -/

/-- **Homogeneity and isotropy of the tower's tick (`CRY-137`):**
1. The reflections in the last three nodes of E12 (`LastNodesPermuteLinks.refl BE12`) realize
   the adjacent transpositions `swap 0 1`, `swap 1 2`, `swap 2 3` on `FourNullLinks.n` while fixing
   `w = ∑ k, n k` and `E8` pointwise, and those three transpositions generate all `24` elements of
   `Equiv.Perm (Fin 4)`.
2. The discrete Euclidean group `LinkSym n` (`Place n ⋊ B_4`, cardinality `n ^ 4 * 384`, acting
   faithfully on `Link n`) contains all `n ^ 4` shifts `translate a`, all `24` link-direction
   permutations, and all `16` sign flips (including `parityLink`), and **every** `g : LinkSym n`
   commutes with `scatter (towerNet n hn) 8`, its `t`-tick iterate, `turn (towerNet n hn)`, and
   `SumOverPathsOnLinks.K n hn ^ t`, giving a conserved Noether current.
3. On `CombinedTick.Vs` (which fixes the order of the thirds `A = Fz Fy Fx`, `B = Fx Fy Fz`):
   - All `384` `signedPerm8 σ ε` commute with `S8`, all `24` `perm8 σ` commute with `Rev` and with
     `Vs cx 0 cy 0 cz 0`.
   - At `(3/5, 4/5)`, strict commutation selects **only `1`** element (`σ = 1, ε = false`);
     quaternion-axis preservation `{±Lx, ±Ly, ±Lz}` selects the **12 even** permutations (`sign σ = 1`);
     momentum-covariant commutation selects **exactly `4`** permutations (the Klein four-group
     `isKlein4`), proved both by an exact symbolic identity for all `(cx, sx, cy, sy, cz, sz)` and
     an `iff` characterization at `(3/5, 4/5)`.
   - Failing witnesses are exhibited for both failure mechanisms: the even `3`-cycle `permCyc`
     (blocked by the fixed order of the thirds) and the odd reflection `Equiv.swap 2 3` (blocked by
     orientation reversal).
   - Meanwhile, the annihilating scalars `nn`, `cc`, `pp` retain full `48`-element `O_h` symmetry. -/
theorem symmetries_of_the_tick (n : ℕ) [NeZero n] (hn : 2 ≤ n) :
    -- (1) LastNodesPermuteLinks reflections generate all 24 permutations of Fin 4
    (∀ k : Fin 4,
      Physics.SpaceTime.LastNodesPermuteLinks.refl BE12 (Pi.single 8 1) (Physics.SpaceTime.FourNullLinks.n k) =
        Physics.SpaceTime.FourNullLinks.n (Equiv.swap 0 1 k) ∧
      Physics.SpaceTime.LastNodesPermuteLinks.refl BE12 (Pi.single 9 1) (Physics.SpaceTime.FourNullLinks.n k) =
        Physics.SpaceTime.FourNullLinks.n (Equiv.swap 1 2 k) ∧
      Physics.SpaceTime.LastNodesPermuteLinks.refl BE12 (Pi.single 10 1) (Physics.SpaceTime.FourNullLinks.n k) =
        Physics.SpaceTime.FourNullLinks.n (Equiv.swap 2 3 k)) ∧
    Subgroup.closure
      ({Equiv.swap (0 : Fin 4) 1, Equiv.swap 1 2, Equiv.swap 2 3} : Set (Equiv.Perm (Fin 4))) = ⊤ ∧
    -- (2) LinkSym n: size 384 * n^4, faithful, contains shifts/perms/flips, all commute with tick & K
    Fintype.card (LinkSym n) = n ^ 4 * 384 ∧
    Function.Injective (actLinkHom n) ∧
    (∀ (a : Place n) (f : Link n → ℝ), actState (ofShift a) f = translate a f) ∧
    (∀ f : Link n → ℝ, actState (ofFlip (fun _ => true)) f = parityLink f) ∧
    (∀ (g : LinkSym n) (f h : Link n → ℝ) (t : ℕ),
      scatter (towerNet n hn) 8 (actState g f) = actState g (scatter (towerNet n hn) 8 f) ∧
      (scatter (towerNet n hn) 8)^[t] (actState g f) =
        actState g ((scatter (towerNet n hn) 8)^[t] f) ∧
      turn (towerNet n hn) (actState g f) = actState g (turn (towerNet n hn) f) ∧
      (K n hn ^ t) *ᵥ (actState g f) = actState g ((K n hn ^ t) *ᵥ f) ∧
      ∑ ℓ : Link n, actState g f ℓ * actState g h ℓ = ∑ ℓ : Link n, f ℓ * h ℓ) ∧
    -- (3) CombinedTick.Vs: exact 24 -> 12 -> 4 -> 1 symmetry breaking & failing witnesses
    (∀ σ : Equiv.Perm (Fin 4), perm8 σ * S8 = S8 * perm8 σ ∧ perm8 σ * Rev = Rev * perm8 σ) ∧
    (∀ (σ : Equiv.Perm (Fin 4)) (cx cy cz : ℝ),
      perm8 σ * Vs cx 0 cy 0 cz 0 = Vs cx 0 cy 0 cz 0 * perm8 σ) ∧
    (∀ σ : Equiv.Perm (Fin 4),
      (perm4 σ * Lx * (perm4 σ)ᵀ ∈ ({Lx, -Lx, Ly, -Ly, Lz, -Lz} : Set M4) ∧
       perm4 σ * Ly * (perm4 σ)ᵀ ∈ ({Lx, -Lx, Ly, -Ly, Lz, -Lz} : Set M4) ∧
       perm4 σ * Lz * (perm4 σ)ᵀ ∈ ({Lx, -Lx, Ly, -Ly, Lz, -Lz} : Set M4)) ↔
        Equiv.Perm.sign σ = 1) ∧
    (∀ (σ : Equiv.Perm (Fin 4)) (ε : Fin 4 → Bool),
      (signedPerm8 σ ε * Vs (3 / 5) (4 / 5) (3 / 5) (4 / 5) (3 / 5) (4 / 5) =
          Vs (3 / 5) (4 / 5) (3 / 5) (4 / 5) (3 / 5) (4 / 5) * signedPerm8 σ ε ↔
        (σ = 1 ∧ ε = fun _ => false)) ∧
      ((∃ sg : Fin 3 → Bool,
        signedPerm8 σ ε * Vs (3 / 5) (4 / 5) (3 / 5) (4 / 5) (3 / 5) (4 / 5) *
            (signedPerm8 σ ε)ᵀ =
          Vs (3 / 5) (if sg 0 then -4 / 5 else 4 / 5)
             (3 / 5) (if sg 1 then -4 / 5 else 4 / 5)
             (3 / 5) (if sg 2 then -4 / 5 else 4 / 5)) ↔
        (isKlein4 σ ∧ ε = fun _ => false))) ∧
    (∀ cx sx cy sy cz sz : ℝ,
      perm8 1 * Vs cx sx cy sy cz sz * (perm8 1)ᵀ = Vs cx sx cy sy cz sz ∧
      perm8 (Equiv.swap 0 1 * Equiv.swap 2 3) * Vs cx sx cy sy cz sz *
          (perm8 (Equiv.swap 0 1 * Equiv.swap 2 3))ᵀ = Vs cx (-sx) cy (-sy) cz sz ∧
      perm8 (Equiv.swap 0 2 * Equiv.swap 1 3) * Vs cx sx cy sy cz sz *
          (perm8 (Equiv.swap 0 2 * Equiv.swap 1 3))ᵀ = Vs cx sx cy (-sy) cz (-sz) ∧
      perm8 (Equiv.swap 0 3 * Equiv.swap 1 2) * Vs cx sx cy sy cz sz *
          (perm8 (Equiv.swap 0 3 * Equiv.swap 1 2))ᵀ = Vs cx (-sx) cy sy cz (-sz)) ∧
    Fintype.card {σ : Equiv.Perm (Fin 4) // isKlein4 σ} = 4 ∧
    (¬ isKlein4 permCyc ∧
      perm8 permCyc * Vs (3 / 5) (4 / 5) (3 / 5) (4 / 5) (3 / 5) (4 / 5) ≠
        Vs (3 / 5) (4 / 5) (3 / 5) (4 / 5) (3 / 5) (4 / 5) * perm8 permCyc ∧
      ∀ sg : Fin 3 → Bool,
        perm8 permCyc * Vs (3 / 5) (4 / 5) (3 / 5) (4 / 5) (3 / 5) (4 / 5) * (perm8 permCyc)ᵀ ≠
          Vs (3 / 5) (if sg 0 then -4 / 5 else 4 / 5)
             (3 / 5) (if sg 1 then -4 / 5 else 4 / 5)
             (3 / 5) (if sg 2 then -4 / 5 else 4 / 5)) ∧
    (Equiv.Perm.sign (Equiv.swap (2 : Fin 4) 3) = -1 ∧
      perm8 (Equiv.swap 2 3) * Vs (3 / 5) (4 / 5) (3 / 5) (4 / 5) (3 / 5) (4 / 5) ≠
        Vs (3 / 5) (4 / 5) (3 / 5) (4 / 5) (3 / 5) (4 / 5) * perm8 (Equiv.swap 2 3) ∧
      ∀ sg : Fin 3 → Bool,
        perm8 (Equiv.swap 2 3) * Vs (3 / 5) (4 / 5) (3 / 5) (4 / 5) (3 / 5) (4 / 5) *
            (perm8 (Equiv.swap 2 3))ᵀ ≠
          Vs (3 / 5) (if sg 0 then -4 / 5 else 4 / 5)
             (3 / 5) (if sg 1 then -4 / 5 else 4 / 5)
             (3 / 5) (if sg 2 then -4 / 5 else 4 / 5)) ∧
    (∀ (π : Equiv.Perm (Fin 3)) (sg : Fin 3 → Bool) (c s : Fin 3 → ℝ),
      let c' : Fin 3 → ℝ := fun a => c (π a)
      let s' : Fin 3 → ℝ := fun a => if sg a then -s (π a) else s (π a)
      nn (c' 0) (s' 0) (c' 1) (s' 1) (c' 2) (s' 2) = nn (c 0) (s 0) (c 1) (s 1) (c 2) (s 2) ∧
      cc (c' 0) (c' 1) (c' 2) = cc (c 0) (c 1) (c 2) ∧
      pp (c' 0) (s' 0) (c' 1) (s' 1) (c' 2) (s' 2) = pp (c 0) (s 0) (c 1) (s 1) (c 2) (s 2)) := by
  refine ⟨lastNodes_simple_roots_swaps, adjacent_swaps_generate_perm4, card_LinkSym n,
    actLink_injective n, actState_ofShift, actState_parity,
    fun g f h t => ⟨tick_commutes_with_LinkSym n hn g f,
      tick_iterate_commutes_with_LinkSym n hn g f t,
      turn_commutes_with_LinkSym n hn g f,
      kernel_commutes_with_LinkSym n hn g f t,
      (noether_LinkSym n hn g f h t).2.1⟩,
    perm8_comm_S8_Rev, perm8_comm_Vs_zero,
    fun σ => (perm4_preserves_L_iff_even σ).1,
    fun σ ε => ⟨Vs_strict_comm_iff σ ε, Vs_covariant_iff_klein4 σ ε⟩,
    klein4_Vs_exact, card_isKlein4, permCyc_fails_Vs,
    ⟨swap23_fails_Vs.1, swap23_fails_Vs.2.2.1, swap23_fails_Vs.2.2.2⟩,
    scalars_symmetric⟩

end Physics.SpaceTime.HomogeneousAndIsotropic

#print axioms Physics.SpaceTime.HomogeneousAndIsotropic.symmetries_of_the_tick
