import Physics.SpaceTime.MirrorLinks
import Physics.Tick.ThreeSixtyFours
import Physics.Particles.ThreeAndFamilies
import Physics.SpaceTime.RuleInTimeOnLinks

/-!
# The eight-link coin as minus the E8 reflection in the all-halves root (`HL-11.1`, `BOT-333`, `BOT-334`)

**Records:** CRY-884
**Shows:**
- Shown (exact rational/integer linear algebra and finite checks on the 240 certified roots; no `sorry`, no axiom, no `native_decide`).**
- §1 `S8 = (1/4) • J8 - 1` on `Fin 8 → ℚ`:
- `all Halves sq norm`: `allHalves = (1/2, ..., 1/2)` has squared Euclidean norm `2`.
- `S8_mulVec_eq_neg_refl`: `S8 *ᵥ x = -reflQ allHalves x` for every `x : Fin 8 → ℚ`.
- `S8_involutive`, `S8_sq`, `S8_symm`, `S8_orthogonal`, `S8_isometry`, `S8_bijective`, `S8_commutes_perm`: `S8` is a symmetric orthogonal involution on `ℚ^8` and commutes with all coordinate permutations.
**Does not show:**
- E8 and its Bourbaki simple-root numbering (`E8Storeys.E8`, `ThreeAndFamilies.rl`).
- The standard Bourbaki-to-even coordinate matrix `B` (`B * Bᵀ = 4 • E8`) and its orientation (choice of signs on the eight coordinates; reversing one coordinate breaks root invariance).
- The reading identifying the eight arriving links at a `Rule In Time On Links.chain Net` vertex with the eight standard coordinates of `ℚ^8`.
- Full Weyl-group generation `⟨W(D8), S8⟩ = W(E8)` of order `696,729,600` (`BOT-334` / `HL-11.2`).
**Rests on:** none (mathematics only)
-/

namespace Physics.Tick.RuleAtAPlaceCoin

open Matrix
open Physics.E8.Storeys
open Physics.E8.FirstFiveStoreys (pair_self_root)
open Physics.Tick.ThreeSixtyFours (V pairD E8_eq pairD_eq pair_eq_D mir mir_def mir_root mir_mir)
open Physics.Particles.ThreeAndFamilies (rl)

/-! ## §1 The 8-link coin `S8 = (1/4) J - 1` and `-refl allHalves` over `ℚ` -/

/-- The `8 × 8` all-ones matrix over `ℚ`. -/
def J8 : Matrix (Fin 8) (Fin 8) ℚ := Matrix.of fun _ _ => 1

/-- The eight-link scattering coin `S8 = (1/4) J - 1` over `ℚ`. -/
def S8 : Matrix (Fin 8) (Fin 8) ℚ := (1 / 4 : ℚ) • J8 - 1

/-- The all-halves root `(1/2, ..., 1/2)` in `ℚ^8`. -/
def allHalves : Fin 8 → ℚ := fun _ => 1 / 2

/-- Euclidean reflection in `r` on `ℚ^8`: `x ↦ x - (2 (x · r) / (r · r)) r`. -/
def reflQ (r x : Fin 8 → ℚ) : Fin 8 → ℚ :=
  x - ((2 * (x ⬝ᵥ r)) / (r ⬝ᵥ r)) • r

theorem allHalves_sq_norm : allHalves ⬝ᵥ allHalves = 2 := by
  simp [allHalves, dotProduct]
  norm_num

theorem S8_mulVec_apply (x : Fin 8 → ℚ) (i : Fin 8) :
    (S8 *ᵥ x) i = (1 / 4 : ℚ) * (∑ j : Fin 8, x j) - x i := by
  have hJ : J8 *ᵥ x = fun _ => ∑ j : Fin 8, x j := by
    ext k
    simp [J8, Matrix.mulVec, dotProduct]
  rw [S8, Matrix.sub_mulVec, Matrix.smul_mulVec, hJ, one_mulVec]
  simp [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]

/-- `S8` is minus the Euclidean reflection in `allHalves`: `S8 x = -reflQ allHalves x`. -/
theorem S8_mulVec_eq_neg_refl (x : Fin 8 → ℚ) : S8 *ᵥ x = -reflQ allHalves x := by
  have hdot : x ⬝ᵥ allHalves = (1 / 2 : ℚ) * ∑ j : Fin 8, x j := by
    simp only [dotProduct, allHalves]
    rw [← Finset.sum_mul]
    ring
  ext i
  rw [S8_mulVec_apply]
  simp only [reflQ, Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    allHalves_sq_norm, hdot]
  simp only [allHalves]
  ring

theorem S8_sum_mulVec (x : Fin 8 → ℚ) : ∑ i : Fin 8, (S8 *ᵥ x) i = ∑ j : Fin 8, x j := by
  simp only [S8_mulVec_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul]
  ring

theorem S8_involutive (x : Fin 8 → ℚ) : S8 *ᵥ (S8 *ᵥ x) = x := by
  ext i
  rw [S8_mulVec_apply, S8_sum_mulVec, S8_mulVec_apply]
  ring

theorem S8_sq : S8 * S8 = 1 := by
  ext i j
  have h1 : (S8 * S8) i j = ((S8 * S8) *ᵥ Pi.single j (1 : ℚ)) i := by
    rw [Matrix.mulVec_single_one]; rfl
  have h2 := congrFun (by rw [← Matrix.mulVec_mulVec]; exact S8_involutive (Pi.single j 1) :
    (S8 * S8) *ᵥ Pi.single j (1 : ℚ) = Pi.single j (1 : ℚ)) i
  rw [h1, h2, Pi.single_apply, Matrix.one_apply]

theorem S8_symm : S8ᵀ = S8 := by
  ext i j
  simp only [Matrix.transpose_apply, S8, J8, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.of_apply, Matrix.one_apply, smul_eq_mul]
  by_cases h : i = j
  · subst h; rfl
  · simp [h, Ne.symm h]

theorem S8_orthogonal : S8ᵀ * S8 = 1 := by
  rw [S8_symm, S8_sq]

theorem S8_isometry (x y : Fin 8 → ℚ) : (S8 *ᵥ x) ⬝ᵥ (S8 *ᵥ y) = x ⬝ᵥ y := by
  calc (S8 *ᵥ x) ⬝ᵥ (S8 *ᵥ y)
      = (x ᵥ* S8ᵀ) ⬝ᵥ (S8 *ᵥ y) := by rw [← Matrix.vecMul_transpose]
    _ = x ⬝ᵥ (S8ᵀ *ᵥ (S8 *ᵥ y)) := by rw [← Matrix.dotProduct_mulVec]
    _ = x ⬝ᵥ ((S8ᵀ * S8) *ᵥ y) := by rw [← Matrix.mulVec_mulVec]
    _ = x ⬝ᵥ y := by rw [S8_orthogonal, Matrix.one_mulVec]

theorem S8_bijective : Function.Bijective (S8 *ᵥ ·) :=
  ⟨fun _ _ h => by
    have h' := congrArg (S8 *ᵥ ·) h
    simpa only [S8_involutive] using h',
   fun y => ⟨S8 *ᵥ y, S8_involutive y⟩⟩

/-- `S8` commutes with every coordinate permutation of `Fin 8`. -/
theorem S8_commutes_perm (σ : Equiv.Perm (Fin 8)) (x : Fin 8 → ℚ) :
    S8 *ᵥ (x ∘ σ) = (S8 *ᵥ x) ∘ σ := by
  ext i
  simp only [Function.comp_apply, S8_mulVec_apply]
  rw [Equiv.sum_comp σ x]

/-! ## §2 Tie to `MirrorLinks.scatter8` and `RuleInTimeOnLinks.towerNet` -/

/-- Canonical identification between `MirrorLinks.W8` (`Fin 4 ⊕ Fin 4`) and `Fin 8`. -/
def w8Equiv : Physics.SpaceTime.MirrorLinks.W8 ≃ Fin 8 where
  toFun := Sum.elim (fun i => ⟨i.val, by omega⟩) (fun i => ⟨i.val + 4, by omega⟩)
  invFun i := if h : i.val < 4 then Sum.inl ⟨i.val, h⟩ else Sum.inr ⟨i.val - 4, by omega⟩
  left_inv x := by rcases x with i | i <;> fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

theorem S8_eq_mirrorLinks_scatter8 (a b : Physics.SpaceTime.MirrorLinks.W8) :
    S8 (w8Equiv a) (w8Equiv b) = Physics.SpaceTime.MirrorLinks.scatter8 a b := by
  simp only [S8, J8, Physics.SpaceTime.MirrorLinks.scatter8, Physics.SpaceTime.MirrorLinks.J8,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.one_apply, smul_eq_mul]
  by_cases h : a = b
  · subst h; simp
  · have h' : w8Equiv a ≠ w8Equiv b := fun he => h (w8Equiv.injective he)
    simp [h, h']

/-- Under `w8Equiv`, the eight-link vertex scattering of `RuleInTimeOnLinks.towerNet` is `S8`. -/
theorem tower_scatter_is_S8 (n : ℕ) [NeZero n] (hn : 2 ≤ n)
    (f : Physics.SpaceTime.RuleInTimeOnLinks.Link n → ℝ)
    (v : Physics.SpaceTime.RuleInTimeOnLinks.Place n)
    (w : Physics.SpaceTime.MirrorLinks.W8) :
    Physics.Util.FiniteNet.scatter (Physics.SpaceTime.RuleInTimeOnLinks.towerNet n hn) 8 f
        ((Physics.SpaceTime.RuleInTimeOnLinks.toLink w).1,
         (Physics.SpaceTime.RuleInTimeOnLinks.toLink w).2, v) =
      ((S8.map (fun q : ℚ => (q : ℝ))) *ᵥ
        (fun i => f ((Physics.SpaceTime.RuleInTimeOnLinks.towerNet n hn).rev
          ((Physics.SpaceTime.RuleInTimeOnLinks.toLink (w8Equiv.symm i)).1,
           (Physics.SpaceTime.RuleInTimeOnLinks.toLink (w8Equiv.symm i)).2, v)))) (w8Equiv w) := by
  rw [Physics.SpaceTime.RuleInTimeOnLinks.tower_scatter_is_scatter8 n hn f v w]
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
  rw [← Equiv.sum_comp w8Equiv]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [S8_eq_mirrorLinks_scatter8, Equiv.symm_apply_apply]

/-! ## §3 Bourbaki-to-even isometry and the all-halves root -/

/-- Twice Bourbaki's eight simple roots of `E8` in even coordinates, one row per node. -/
def B : Matrix (Fin 8) (Fin 8) ℤ := !![
  1, -1, -1, -1, -1, -1, -1,  1;
  2,  2,  0,  0,  0,  0,  0,  0;
 -2,  2,  0,  0,  0,  0,  0,  0;
  0, -2,  2,  0,  0,  0,  0,  0;
  0,  0, -2,  2,  0,  0,  0,  0;
  0,  0,  0, -2,  2,  0,  0,  0;
  0,  0,  0,  0, -2,  2,  0,  0;
  0,  0,  0,  0,  0, -2,  2,  0]

/-- Exact integer matrix `4 * B⁻¹`. -/
def B4Inv : Matrix (Fin 8) (Fin 8) ℤ := !![
  0, 1, -1,  0, 0, 0, 0, 0;
  0, 1,  1,  0, 0, 0, 0, 0;
  0, 1,  1,  2, 0, 0, 0, 0;
  0, 1,  1,  2, 2, 0, 0, 0;
  0, 1,  1,  2, 2, 2, 0, 0;
  0, 1,  1,  2, 2, 2, 2, 0;
  0, 1,  1,  2, 2, 2, 2, 2;
  4, 5,  7, 10, 8, 6, 4, 2]

theorem B_gram : B * Bᵀ = (4 : ℤ) • E8 := by
  rw [E8_eq]
  decide +kernel

theorem B_mul_B4Inv : B * B4Inv = (4 : ℤ) • 1 := by decide +kernel

theorem B4Inv_mul_B : B4Inv * B = (4 : ℤ) • 1 := by decide +kernel

/-- Integer doubled-even-coordinate map `v ↦ Bᵀ *ᵥ v`. -/
def even2Of (v : V) : V := Bᵀ *ᵥ v

theorem even2Of_injective : Function.Injective even2Of := by
  intro u v huv
  have h1 : B4Invᵀ *ᵥ (Bᵀ *ᵥ u) = B4Invᵀ *ᵥ (Bᵀ *ᵥ v) := congrArg (B4Invᵀ *ᵥ ·) huv
  have hmul : B4Invᵀ * Bᵀ = (4 : ℤ) • 1 := by
    rw [← Matrix.transpose_mul, B_mul_B4Inv, Matrix.transpose_smul, Matrix.transpose_one]
  simp only [Matrix.mulVec_mulVec, hmul, Matrix.smul_mulVec, Matrix.one_mulVec] at h1
  funext i
  have hi := congrFun h1 i
  simp only [Pi.smul_apply, smul_eq_mul] at hi
  linarith

/-- Cast an integer `E8` vector to `Fin 8 → ℚ`. -/
def cast8 (v : V) : Fin 8 → ℚ := fun i => (v i : ℚ)

theorem cast8_neg (u : V) : cast8 (-u) = -cast8 u := by
  ext i; simp [cast8]

theorem cast8_sub (u v : V) : cast8 (u - v) = cast8 u - cast8 v := by
  ext i; simp [cast8]

theorem cast8_smul (c : ℤ) (u : V) : cast8 (c • u) = (c : ℚ) • cast8 u := by
  ext i; simp [cast8]

/-- Rational `E8` Cartan matrix and Cartan pairing on `Fin 8 → ℚ`. -/
def E8Q : Matrix (Fin 8) (Fin 8) ℚ := E8.map (Int.castRingHom ℚ)

def pairQ8 (x y : Fin 8 → ℚ) : ℚ := x ⬝ᵥ (E8Q *ᵥ y)

theorem pairQ8_cast (u v : V) :
    pairQ8 (cast8 u) (cast8 v) = (Physics.E8.FirstFiveStoreys.pair u v : ℚ) := by
  unfold pairQ8 E8Q cast8 Physics.E8.FirstFiveStoreys.pair
  simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, eq_intCast]
  push_cast
  rfl

/-- Rational Bourbaki simple-root basis matrix `(1/2) • B` and `4 * B⁻¹` scaled by `1/2`. -/
def BQ : Matrix (Fin 8) (Fin 8) ℚ := (1 / 2 : ℚ) • B.map (Int.castRingHom ℚ)

def B4InvQ : Matrix (Fin 8) (Fin 8) ℚ := (1 / 2 : ℚ) • B4Inv.map (Int.castRingHom ℚ)

/-- Bourbaki-to-even coordinate map on `ℚ^8`: `x ↦ (1/2) Bᵀ x`. -/
def evenOf (x : Fin 8 → ℚ) : Fin 8 → ℚ := BQᵀ *ᵥ x

theorem evenOf_neg (x : Fin 8 → ℚ) : evenOf (-x) = -evenOf x := by
  simp [evenOf, Matrix.mulVec_neg]

theorem evenOf_sub (x y : Fin 8 → ℚ) : evenOf (x - y) = evenOf x - evenOf y := by
  simp [evenOf, Matrix.mulVec_sub]

theorem evenOf_smul (c : ℚ) (x : Fin 8 → ℚ) : evenOf (c • x) = c • evenOf x := by
  simp [evenOf, Matrix.mulVec_smul]

theorem evenOf_cast8 (v : V) : evenOf (cast8 v) = (1 / 2 : ℚ) • cast8 (even2Of v) := by
  ext i
  simp only [evenOf, BQ, even2Of, cast8, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, Matrix.smul_apply, Matrix.map_apply, eq_intCast]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

theorem BQ_mul_transpose : BQ * BQᵀ = E8Q := by
  have hB : (B * Bᵀ).map (Int.castRingHom ℚ) = (4 : ℚ) • E8Q := by
    rw [B_gram]
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, eq_intCast, E8Q]
    push_cast
    rfl
  calc BQ * BQᵀ
      = ((1 / 2 : ℚ) • B.map (Int.castRingHom ℚ)) *
          ((1 / 2 : ℚ) • (B.map (Int.castRingHom ℚ))ᵀ) := by
          rw [BQ, Matrix.transpose_smul]
    _ = ((1 / 2 : ℚ) * (1 / 2 : ℚ)) •
          (B.map (Int.castRingHom ℚ) * (Bᵀ).map (Int.castRingHom ℚ)) := by
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.transpose_map]
    _ = (1 / 4 : ℚ) • ((B * Bᵀ).map (Int.castRingHom ℚ)) := by
          rw [← Matrix.map_mul]; norm_num
    _ = (1 / 4 : ℚ) • ((4 : ℚ) • E8Q) := by rw [hB]
    _ = E8Q := by rw [smul_smul]; norm_num

theorem evenOf_isometry (x y : Fin 8 → ℚ) : evenOf x ⬝ᵥ evenOf y = pairQ8 x y := by
  unfold evenOf pairQ8
  calc (BQᵀ *ᵥ x) ⬝ᵥ (BQᵀ *ᵥ y)
      = (x ᵥ* (BQᵀ)ᵀ) ⬝ᵥ (BQᵀ *ᵥ y) := by rw [← Matrix.vecMul_transpose]
    _ = x ⬝ᵥ ((BQᵀ)ᵀ *ᵥ (BQᵀ *ᵥ y)) := by rw [← Matrix.dotProduct_mulVec]
    _ = x ⬝ᵥ ((BQ * BQᵀ) *ᵥ y) := by rw [← Matrix.mulVec_mulVec, Matrix.transpose_transpose]
    _ = x ⬝ᵥ (E8Q *ᵥ y) := by rw [BQ_mul_transpose]

theorem B4InvQ_mul_BQ_transpose : B4InvQᵀ * BQᵀ = 1 := by
  have hB : (B * B4Inv).map (Int.castRingHom ℚ) =
      (4 : ℚ) • (1 : Matrix (Fin 8) (Fin 8) ℚ) := by
    rw [B_mul_B4Inv]
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, eq_intCast]
    split_ifs <;> norm_num
  calc B4InvQᵀ * BQᵀ
      = ((1 / 2 : ℚ) • (B4Inv.map (Int.castRingHom ℚ))ᵀ) *
          ((1 / 2 : ℚ) • (B.map (Int.castRingHom ℚ))ᵀ) := by
          rw [B4InvQ, BQ, Matrix.transpose_smul, Matrix.transpose_smul]
    _ = ((1 / 2 : ℚ) * (1 / 2 : ℚ)) •
          ((B4Invᵀ).map (Int.castRingHom ℚ) * (Bᵀ).map (Int.castRingHom ℚ)) := by
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.transpose_map,
            Matrix.transpose_map]
    _ = (1 / 4 : ℚ) • ((B * B4Inv)ᵀ.map (Int.castRingHom ℚ)) := by
          rw [← Matrix.map_mul, ← Matrix.transpose_mul]; norm_num
    _ = (1 / 4 : ℚ) • (((B * B4Inv).map (Int.castRingHom ℚ))ᵀ) := by
          rw [Matrix.transpose_map]
    _ = (1 / 4 : ℚ) • ((4 : ℚ) • (1 : Matrix (Fin 8) (Fin 8) ℚ)) := by
          rw [hB, Matrix.transpose_smul, Matrix.transpose_one]
    _ = 1 := by rw [smul_smul]; norm_num

theorem evenOf_left_inv (x : Fin 8 → ℚ) : B4InvQᵀ *ᵥ evenOf x = x := by
  rw [evenOf, Matrix.mulVec_mulVec, B4InvQ_mul_BQ_transpose, Matrix.one_mulVec]

theorem evenOf_injective : Function.Injective evenOf :=
  Function.LeftInverse.injective evenOf_left_inv

/-- Doubly-even list map `l ↦ Bᵀ *ᵥ l` for fast kernel checks on `P8`. -/
def even2L (l : List ℤ) : List ℤ :=
  List.ofFn fun k : Fin 8 => (List.ofFn fun i : Fin 8 => l.getD i 0 * B i k).sum

theorem toFun_even2L (l : List ℤ) : toFun (k := 8) (even2L l) = even2Of (toFun (k := 8) l) := by
  rw [even2L, toFun_ofFn]
  ext k
  simp only [even2Of, Matrix.mulVec, dotProduct, Matrix.transpose_apply, toFun,
    List.sum_ofFn]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- The all-halves root in Bourbaki simple-root coordinates: `(1, 3, 3, 5, 4, 3, 2, 1)`. -/
def allHalvesRootL : List ℤ := [1, 3, 3, 5, 4, 3, 2, 1]

def allHalvesRoot : V := ![1, 3, 3, 5, 4, 3, 2, 1]

theorem allHalvesRootL_mem_P8 : P8.contains allHalvesRootL = true := by decide +kernel

theorem allHalvesRoot_eq_toFun : allHalvesRoot = toFun (k := 8) allHalvesRootL := by
  ext i; fin_cases i <;> rfl

theorem allHalvesRoot_mem_rl : allHalvesRoot ∈ rl := by
  rw [allHalvesRoot_eq_toFun]
  simp only [rl, rootList, List.mem_append, List.mem_map]
  exact Or.inl ⟨allHalvesRootL, List.contains_iff_mem.1 allHalvesRootL_mem_P8, rfl⟩

theorem allHalvesRoot_isRoot : IsRoot E8 allHalvesRoot :=
  cert8.mem_rootList.2 allHalvesRoot_mem_rl

theorem even2Of_allHalvesRoot : even2Of allHalvesRoot = fun _ => 1 := by
  rw [allHalvesRoot_eq_toFun, ← toFun_even2L]
  have h : even2L allHalvesRootL = List.replicate 8 (1 : ℤ) := by decide
  rw [h]
  ext i
  fin_cases i <;> rfl

theorem evenOf_allHalvesRoot : evenOf (cast8 allHalvesRoot) = allHalves := by
  rw [evenOf_cast8, even2Of_allHalvesRoot]
  ext i
  simp [cast8, allHalves]

/-- Under `evenOf`, minus the E8 root reflection `-mir allHalvesRoot` equals `S8`. -/
theorem evenOf_neg_mir_allHalves (v : V) :
    evenOf (cast8 (-mir allHalvesRoot v)) = S8 *ᵥ evenOf (cast8 v) := by
  have hp : evenOf (cast8 v) ⬝ᵥ allHalves =
      (Physics.E8.FirstFiveStoreys.pair v allHalvesRoot : ℚ) := by
    rw [← evenOf_allHalvesRoot, evenOf_isometry, pairQ8_cast]
  have hmir : cast8 (-mir allHalvesRoot v) =
      -(cast8 v - (Physics.E8.FirstFiveStoreys.pair v allHalvesRoot : ℚ) • cast8 allHalvesRoot) := by
    rw [mir_def, cast8_neg, cast8_sub, cast8_smul]
  rw [hmir, evenOf_neg, evenOf_sub, evenOf_smul, evenOf_allHalvesRoot, S8_mulVec_eq_neg_refl]
  congr 1
  simp only [reflQ, allHalves_sq_norm]
  have h2 : (2 * (evenOf (cast8 v) ⬝ᵥ allHalves)) / 2 = evenOf (cast8 v) ⬝ᵥ allHalves := by
    ring
  rw [h2, hp]

theorem neg_mir_allHalves_isRoot {v : V} (hv : IsRoot E8 v) :
    IsRoot E8 (-mir allHalvesRoot v) := by
  have hdiag : ∀ i : Fin 8, E8 i i = 2 := by rw [E8_eq]; decide
  exact IsRoot.neg hdiag (mir_root allHalvesRoot_isRoot v hv)

theorem neg_mir_allHalves_involutive (v : V) :
    -mir allHalvesRoot (-mir allHalvesRoot v) = v := by
  have hlin : ∀ u : V, mir allHalvesRoot (-u) = -mir allHalvesRoot u := by
    intro u
    have hpneg : Physics.E8.FirstFiveStoreys.pair (-u) allHalvesRoot =
        -Physics.E8.FirstFiveStoreys.pair u allHalvesRoot := by
      unfold Physics.E8.FirstFiveStoreys.pair
      simp [neg_dotProduct]
    ext i
    simp only [mir_def, hpneg, Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hr2 : Physics.E8.FirstFiveStoreys.pair allHalvesRoot allHalvesRoot = 2 :=
    pair_self_root allHalvesRoot_isRoot
  rw [hlin, neg_neg, mir_mir hr2 v]

theorem neg_mir_allHalves_bijOn :
    Set.BijOn (fun v => -mir allHalvesRoot v) (roots E8) (roots E8) :=
  ⟨fun _ hv => neg_mir_allHalves_isRoot hv,
   fun _ _ _ _ hab => by
     have := congrArg (fun v => -mir allHalvesRoot v) hab
     simpa [neg_mir_allHalves_involutive] using this,
   fun y hy => ⟨-mir allHalvesRoot y, neg_mir_allHalves_isRoot hy,
     neg_mir_allHalves_involutive y⟩⟩

/-! ## §4 The 240 even-coordinate roots `rl_even` and `S8` bijection -/

/-- All `112` signed pairs `±2 e_i ± 2 e_j` (`i < j`) as integer lists. -/
def allPairsL : List (List ℤ) :=
  (List.finRange 8).flatMap fun i => (List.finRange 8).flatMap fun j =>
    if i < j then
      [2, -2].flatMap fun a => [2, -2].map fun b =>
        List.ofFn fun k : Fin 8 => if k = i then a else if k = j then b else (0 : ℤ)
    else []

/-- All `2^n` lists of `±1` of length `n`. -/
def signsL : ℕ → List (List ℤ)
  | 0 => [[]]
  | n + 1 => (signsL n).flatMap fun l => [1 :: l, -1 :: l]

/-- Recognizer for even-parity sign patterns of length 8. -/
def patBool (w : List ℤ) : Bool :=
  decide (w.length = 8) && w.all (fun x => decide (x = 1 ∨ x = -1)) &&
    decide ((w.filter fun x => decide (x = -1)).length % 2 = 0)

/-- All `128` even sign patterns `(±1, ..., ±1)` as integer lists. -/
def allEvenPatsL : List (List ℤ) := (signsL 8).filter patBool

/-- All `240 = 112 + 128` doubled even-coordinate roots of `E8` as integer lists. -/
def rlEven2L : List (List ℤ) := allPairsL ++ allEvenPatsL

/-- The `240` doubled even-coordinate roots as vectors `Fin 8 → ℤ`. -/
def rl_even2 : List (Fin 8 → ℤ) := rlEven2L.map (toFun (k := 8))

/-- The `240` even-coordinate roots of `E8` in `ℚ^8`: `112` signed pairs `±e_i ± e_j` and
`128` even sign patterns `1/2 (±1, ..., ±1)`. -/
def rl_even : List (Fin 8 → ℚ) := rl_even2.map (fun w => (1 / 2 : ℚ) • cast8 w)

theorem rlEven2L_split :
    allPairsL.length = 112 ∧ allEvenPatsL.length = 128 ∧ rlEven2L.length = 240 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

theorem rlEven2L_length : rlEven2L.length = 240 := rlEven2L_split.2.2

theorem rlEven2L_nodup : rlEven2L.Nodup := nodupB_nodup (by decide +kernel)

theorem rlEven2L_len8 : ∀ l ∈ rlEven2L, l.length = 8 := by
  have key : rlEven2L.all (fun l => decide (l.length = 8)) = true := by decide +kernel
  intro l hl
  exact of_decide_eq_true (List.all_eq_true.1 key l hl)

theorem rl_even2_length : rl_even2.length = 240 := by
  simp [rl_even2, rlEven2L_length]

theorem rl_even_length : rl_even.length = 240 := by
  simp [rl_even, rl_even2_length]

theorem rl_even2_nodup : rl_even2.Nodup := by
  refine rlEven2L_nodup.map_on ?_
  intro a ha b hb h
  exact toFun_inj (rlEven2L_len8 a ha) (rlEven2L_len8 b hb) h

theorem rl_even_nodup : rl_even.Nodup := by
  refine rl_even2_nodup.map ?_
  intro u v huv
  ext i
  have hi := congrFun huv i
  simp only [Pi.smul_apply, smul_eq_mul, cast8] at hi
  have hi' : (u i : ℚ) = (v i : ℚ) := by linarith
  exact Int.cast_injective hi'

theorem rl_nodup : rl.Nodup := cert8.nodup_rootList

theorem rl_toFinset : (rl.toFinset : Set V) = roots E8 := by
  ext v
  simp only [Finset.mem_coe, List.mem_toFinset, rl, ← cert8.mem_rootList, roots, Set.mem_ofPred_eq]

theorem rl_length : rl.length = 240 := by
  rw [← List.toFinset_card_of_nodup rl_nodup, ← Set.ncard_coe_finset, rl_toFinset, E8_roots_card]

theorem even2L_P8_mem : P8.all (fun l => rlEven2L.contains (even2L l)) = true := by
  decide +kernel

theorem rlEven2L_neg_mem : rlEven2L.all (fun w => rlEven2L.contains (w.map Neg.neg)) = true := by
  decide +kernel

theorem even2Of_mem_rl_even2 {v : V} (hv : v ∈ rl) : even2Of v ∈ rl_even2 := by
  simp only [rl, rootList, List.mem_append, List.mem_map] at hv
  rcases hv with ⟨l, hl, rfl⟩ | ⟨l, hl, rfl⟩
  · have h1 : even2L l ∈ rlEven2L :=
      List.contains_iff_mem.1 (List.all_eq_true.1 even2L_P8_mem l hl)
    rw [← toFun_even2L]
    exact List.mem_map.2 ⟨even2L l, h1, rfl⟩
  · have h1 : even2L l ∈ rlEven2L :=
      List.contains_iff_mem.1 (List.all_eq_true.1 even2L_P8_mem l hl)
    have h2 : (even2L l).map Neg.neg ∈ rlEven2L :=
      List.contains_iff_mem.1 (List.all_eq_true.1 rlEven2L_neg_mem (even2L l) h1)
    have heq : even2Of (-toFun (k := 8) l) = toFun (k := 8) ((even2L l).map Neg.neg) := by
      calc even2Of (-toFun (k := 8) l)
          = -even2Of (toFun (k := 8) l) := show Bᵀ *ᵥ (-toFun (k := 8) l) = -(Bᵀ *ᵥ toFun (k := 8) l) from
              Matrix.mulVec_neg _ _
        _ = -toFun (k := 8) (even2L l) := by rw [toFun_even2L]
        _ = toFun (k := 8) ((even2L l).map Neg.neg) := (toFun_map_neg (even2L l)).symm
    rw [heq]
    exact List.mem_map.2 ⟨(even2L l).map Neg.neg, h2, rfl⟩

theorem even2Of_rl_toFinset : (rl.map even2Of).toFinset = rl_even2.toFinset := by
  have hnd1 : (rl.map even2Of).Nodup := rl_nodup.map even2Of_injective
  have hsub : (rl.map even2Of).toFinset ⊆ rl_even2.toFinset := by
    intro w hw
    rw [List.mem_toFinset, List.mem_map] at hw
    obtain ⟨v, hv, rfl⟩ := hw
    exact List.mem_toFinset.2 (even2Of_mem_rl_even2 hv)
  have hcard : rl_even2.toFinset.card ≤ (rl.map even2Of).toFinset.card := by
    rw [List.toFinset_card_of_nodup rl_even2_nodup, List.toFinset_card_of_nodup hnd1,
      rl_even2_length, List.length_map, rl_length]
  exact Finset.eq_of_subset_of_card_le hsub hcard

theorem mem_rl_even2_iff_isRoot (w : V) :
    w ∈ rl_even2 ↔ ∃ v : V, IsRoot E8 v ∧ even2Of v = w := by
  have hmem : w ∈ rl_even2 ↔ w ∈ rl.map even2Of := by
    rw [← List.mem_toFinset, ← even2Of_rl_toFinset, List.mem_toFinset]
  rw [hmem, List.mem_map]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨v, cert8.mem_rootList.2 hv, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨v, cert8.mem_rootList.1 hv, rfl⟩

/-- `rl_even` is the exact image of `E8`'s `240` certified roots under `evenOf ∘ cast8`. -/
theorem mem_rl_even_iff_isRoot (w : Fin 8 → ℚ) :
    w ∈ rl_even ↔ ∃ v : V, IsRoot E8 v ∧ evenOf (cast8 v) = w := by
  simp only [rl_even, List.mem_map, mem_rl_even2_iff_isRoot]
  constructor
  · rintro ⟨u, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨v, hv, evenOf_cast8 v⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨even2Of v, ⟨v, hv, rfl⟩, (evenOf_cast8 v).symm⟩

theorem allHalves_mem_rl_even : allHalves ∈ rl_even :=
  (mem_rl_even_iff_isRoot allHalves).2 ⟨allHalvesRoot, allHalvesRoot_isRoot, evenOf_allHalvesRoot⟩

theorem rl_even_sq_norm {w : Fin 8 → ℚ} (hw : w ∈ rl_even) : w ⬝ᵥ w = 2 := by
  obtain ⟨v, hv, rfl⟩ := (mem_rl_even_iff_isRoot w).1 hw
  rw [evenOf_isometry, pairQ8_cast, pair_self_root hv]
  norm_num

theorem S8_mem_rl_even {w : Fin 8 → ℚ} (hw : w ∈ rl_even) : S8 *ᵥ w ∈ rl_even := by
  obtain ⟨v, hv, rfl⟩ := (mem_rl_even_iff_isRoot w).1 hw
  refine (mem_rl_even_iff_isRoot (S8 *ᵥ evenOf (cast8 v))).2 ?_
  exact ⟨-mir allHalvesRoot v, neg_mir_allHalves_isRoot hv, evenOf_neg_mir_allHalves v⟩

theorem S8_mapsTo_rl_even : Set.MapsTo (S8 *ᵥ ·) {w | w ∈ rl_even} {w | w ∈ rl_even} :=
  fun _ hw => S8_mem_rl_even hw

/-- **`S8` maps the `240` roots in `rl_even` bijectively onto `rl_even`.** -/
theorem S8_bijOn_rl_even : Set.BijOn (S8 *ᵥ ·) {w | w ∈ rl_even} {w | w ∈ rl_even} :=
  ⟨S8_mapsTo_rl_even,
   fun _ _ _ _ hab => S8_bijective.1 hab,
   fun y hy => ⟨S8 *ᵥ y, S8_mem_rl_even hy, S8_involutive y⟩⟩

/-! ## §5 Single-flip and orientation sensitivity (`BOT-333`) -/

/-- Flipping coordinate `0` of `allHalves` (an odd-parity half-spin pattern). -/
def oneFlipHalves : Fin 8 → ℚ := ![-1 / 2, 1 / 2, 1 / 2, 1 / 2, 1 / 2, 1 / 2, 1 / 2, 1 / 2]

theorem two_mul_mem_int_of_mem_rl_even {w : Fin 8 → ℚ} (hw : w ∈ rl_even) (i : Fin 8) :
    ∃ z : ℤ, (2 : ℚ) * w i = z := by
  simp only [rl_even, List.mem_map] at hw
  obtain ⟨u, _, rfl⟩ := hw
  refine ⟨u i, ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, cast8]
  ring

theorem S8_oneFlipHalves_apply0 : (S8 *ᵥ oneFlipHalves) 0 = 5 / 4 := by
  rw [S8_mulVec_apply]
  simp [oneFlipHalves, Fin.sum_univ_eight]
  norm_num

theorem S8_oneFlipHalves_not_mem : S8 *ᵥ oneFlipHalves ∉ rl_even := by
  intro h
  obtain ⟨z, hz⟩ := two_mul_mem_int_of_mem_rl_even h 0
  rw [S8_oneFlipHalves_apply0] at hz
  have h1 : (5 : ℚ) = ((2 * z : ℤ) : ℚ) := by push_cast; linarith
  have h2 : (5 : ℤ) = 2 * z := Int.cast_injective h1
  omega

theorem oneFlipHalves_not_mem : oneFlipHalves ∉ rl_even :=
  fun h => S8_oneFlipHalves_not_mem (S8_mem_rl_even h)

/-- Reversing the sign orientation of coordinate `0` alone: `F0 = diag(-1, 1, ..., 1)`. -/
def F0 : Matrix (Fin 8) (Fin 8) ℚ := Matrix.diagonal ![-1, 1, 1, 1, 1, 1, 1, 1]

theorem F0_S8_F0_breaks : (F0 * S8 * F0) *ᵥ allHalves ∉ rl_even := by
  have hF0_all : F0 *ᵥ allHalves = oneFlipHalves := by
    ext i
    fin_cases i <;> simp [F0, allHalves, oneFlipHalves, Matrix.mulVec_diagonal]
    norm_num
  have h0 : ((F0 * S8 * F0) *ᵥ allHalves) 0 = -(5 / 4) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hF0_all]
    simp [F0, Matrix.mulVec_diagonal, S8_oneFlipHalves_apply0]
  intro h
  obtain ⟨z, hz⟩ := two_mul_mem_int_of_mem_rl_even h 0
  rw [h0] at hz
  have h1 : (-5 : ℚ) = ((2 * z : ℤ) : ℚ) := by push_cast; linarith
  have h2 : (-5 : ℤ) = 2 * z := Int.cast_injective h1
  omega

/-! ## §6 Combined headline theorem (`HL-11.1`) -/

/-- **`HL-11.1` (`BOT-333`, `BOT-334`):**
In Bourbaki even coordinates (`rl_even : List (Fin 8 → ℚ)`, `240` roots), `allHalves = (1/2, ..., 1/2)`
is a root of `E8` of squared norm `2` (image of `allHalvesRoot = ![1, 3, 3, 5, 4, 3, 2, 1]`),
the eight-link scattering coin `S8 = (1/4) • J8 - 1` equals `-reflQ allHalves`, satisfies `S8² = 1`,
intertwines `-mir allHalvesRoot` on `E8`, and maps `rl_even` bijectively onto `rl_even`. -/
theorem rule_at_a_place_coin :
    allHalves ∈ rl_even ∧
    allHalves ⬝ᵥ allHalves = 2 ∧
    (∀ x : Fin 8 → ℚ, S8 *ᵥ x = -reflQ allHalves x) ∧
    S8 * S8 = 1 ∧
    Set.BijOn (S8 *ᵥ ·) {w | w ∈ rl_even} {w | w ∈ rl_even} ∧
    (∀ v : V, evenOf (cast8 (-mir allHalvesRoot v)) = S8 *ᵥ evenOf (cast8 v)) ∧
    Set.BijOn (fun v => -mir allHalvesRoot v) (roots E8) (roots E8) :=
  ⟨allHalves_mem_rl_even, allHalves_sq_norm, S8_mulVec_eq_neg_refl, S8_sq,
    S8_bijOn_rl_even, evenOf_neg_mir_allHalves, neg_mir_allHalves_bijOn⟩

end Physics.Tick.RuleAtAPlaceCoin
