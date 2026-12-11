import Physics.Stack.Nine
import Physics.Stack.HalfSteps
import Physics.Tick.TwoThirtiesApart
import Mathlib

/-!
# The number `120` is a count and a ratio, not a period

**Records:** CRY-888
**Shows:**
- Shown (exact integer/rational algebra, cyclotomic divisibility, and finite kernel checks; no `sorry`, no axiom, no `native_decide`).**
- §1 **Squared marks of affine `E_8`**:
- `delta_sq_sum`, `delta_sq_eq_four_mul_thirty`, `delta_sq_eq_four_mul_sum`: `∑ i : Fin 9, delta i ^ 2 = 120 = 4 * 30 = 4 * ∑ i, delta i`.
- `delta_sq_eq_marks_sq`, `delta_sq_eq_four_mul_Tday`, `S_eq_reexport`: connects `120` to the two half-step classes (`60 + 60`, `HalfSteps.marks_sq`), the day norm `|Tday|^2 = 30 = 120 / 4`, and the mark-weighted frame formula `S v = 120 * frameOf v + Wt (wOf v)`.
- §2 **`120` root lines of `E_8`**:
**Does not show:**
- E8 in Bourbaki node order (`E8Storeys.E8`) and its affine extension `C9 = CartanMatrix.E 9` with null marks `Nine.delta = ![2, 3, 4, 6, 5, 4, 3, 2, 1]`.
- The `120` positive roots `E8Storeys.P8` (whose negatives give the other `120` of the `240` roots).
- `Nine.InGroup`: words in the nine reflections `mirror9 i` of `E9`.
- Higher rungs `E_{10}`..`E_{38}`, where `120` first appears as a joint turning period at `E_{13}` (`lcm(30, 8) = 120`, `CRY-774`).
**Rests on:** none (mathematics only)
-/

namespace Physics.Stack.OneTwentyNotAPeriod

open Matrix
open Physics.E8.Storeys
open Physics.E8.Ground
open Physics.E8.Roof (pair)
open Physics.Stack.Nine
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Tick.ThreeSixtyFours (pairD)
open Physics.Stack.HalfSteps (marks_sq Tday T_pairs S Wt S_eq)

/-! ## §1 Squared marks of affine `E_8` add to `120 = 4 × 30` -/

/-- The squared marks of affine `E_8` (`Nine.delta = ![2, 3, 4, 6, 5, 4, 3, 2, 1]`) add to `120`. -/
theorem delta_sq_sum : ∑ i : Fin 9, delta i ^ 2 = 120 := by decide

/-- `120 = 4 * 30`, where `30 = ∑ i, delta i` (`Nine.delta_sum`). -/
theorem delta_sq_eq_four_mul_thirty : ∑ i : Fin 9, delta i ^ 2 = 4 * 30 := by decide

/-- The sum of the squared marks of affine `E_8` is four times the sum of the marks. -/
theorem delta_sq_eq_four_mul_sum : ∑ i : Fin 9, delta i ^ 2 = 4 * ∑ i : Fin 9, delta i := by decide

/-- Splitting `∑ i, delta i ^ 2 = 120` into the two half-step classes `60 + 60` (`HalfSteps.marks_sq`). -/
theorem delta_sq_eq_marks_sq :
    ∑ i : Fin 9, delta i ^ 2 =
      (delta 8 ^ 2 + delta 6 ^ 2 + delta 4 ^ 2 + delta 1 ^ 2 + delta 2 ^ 2) +
        (delta 7 ^ 2 + delta 5 ^ 2 + delta 3 ^ 2 + delta 0 ^ 2) := by
  decide

/-- `∑ i, delta i ^ 2 = 4 * |Tday|^2`, matching `|Tday|^2 = 30 = 120 / 4`. -/
theorem delta_sq_eq_four_mul_Tday : ∑ i : Fin 9, delta i ^ 2 = 4 * pairD Tday Tday := by
  rw [delta_sq_eq_four_mul_thirty, T_pairs.2.2]

/-- Re-export of `HalfSteps.S_eq`: one frame is `120` units of the mark-weighted count `S`. -/
theorem S_eq_reexport (v : Fin 9 → ℤ) : S v = 120 * frameOf v + Wt (wOf v) := S_eq v

/-! ## §2 `E_8` has `120` root lines (`±α`) -/

/-- The root line determined by a vector `v`, as the unordered pair `{v, -v}`. -/
def rootLine (v : Fin 8 → ℤ) : Finset (Fin 8 → ℤ) := {v, -v}

theorem rootLine_neg (v : Fin 8 → ℤ) : rootLine (-v) = rootLine v := by
  ext x
  simp only [rootLine, Finset.mem_insert, Finset.mem_singleton, neg_neg]
  tauto

/-- The `120` positive roots of `E_8` as a list of vectors `Fin 8 → ℤ`. -/
def posList : List (Fin 8 → ℤ) := P8.map (toFun (k := 8))

/-- The finite set of `E_8` root lines `{α, -α}` over the `240` roots `rl`. -/
def rootLines : Finset (Finset (Fin 8 → ℤ)) := rl.toFinset.image rootLine

theorem rootLines_eq_pos : rootLines = posList.toFinset.image rootLine := by
  ext L
  simp only [rootLines, posList, rl, rootList, Finset.mem_image, List.mem_toFinset,
    List.mem_append, List.mem_map]
  constructor
  · rintro ⟨v, ⟨l, hl, rfl⟩ | ⟨l, hl, rfl⟩, rfl⟩
    · exact ⟨toFun l, ⟨l, hl, rfl⟩, rfl⟩
    · exact ⟨toFun l, ⟨l, hl, rfl⟩, (rootLine_neg (toFun l)).symm⟩
  · rintro ⟨v, ⟨l, hl, rfl⟩, rfl⟩
    exact ⟨toFun l, Or.inl ⟨l, hl, rfl⟩, rfl⟩

theorem rootLine_injOn_posList : Set.InjOn rootLine ↑(posList.toFinset) := by
  intro u hu v hv huv
  simp only [Finset.mem_coe, List.mem_toFinset, posList, List.mem_map] at hu hv
  have hu_pos : u ∈ posRoots E8 := cert8.mem_posRoots.2 hu
  have hv_pos : v ∈ posRoots E8 := cert8.mem_posRoots.2 hv
  have hmem : u ∈ rootLine v := by
    rw [← huv]
    simp [rootLine]
  simp only [rootLine, Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl
  · rfl
  · have hzero : -v = 0 := by
      ext j
      have h1 : 0 ≤ (-v) j := hu_pos.2 j
      have h2 : 0 ≤ v j := hv_pos.2 j
      simp only [Pi.neg_apply, Pi.zero_apply] at h1 ⊢
      omega
    have hnorm := root_norm_two (-v) hu_pos.1
    rw [hzero] at hnorm
    simp [pair] at hnorm

theorem posList_nodup : posList.Nodup :=
  (List.nodup_append.1 cert8.nodup_rootList).1

theorem posList_length : posList.length = 120 := by
  unfold posList
  rw [List.length_map, ← cert8.ncard_posRoots, E8_posRoots_card]

/-- **`E_8` has `120` root lines.** -/
theorem rootLines_card : rootLines.card = 120 := by
  rw [rootLines_eq_pos, Finset.card_image_of_injOn rootLine_injOn_posList,
    List.toFinset_card_of_nodup posList_nodup, posList_length]

theorem rootLine_mem_rootLines {α : Fin 8 → ℤ} (hα : IsRoot E8 α) : rootLine α ∈ rootLines := by
  refine Finset.mem_image.2 ⟨α, ?_, rfl⟩
  rw [List.mem_toFinset]
  exact cert8.mem_rootList.1 hα

theorem mem_rootLines_iff (L : Finset (Fin 8 → ℤ)) :
    L ∈ rootLines ↔ ∃ α, IsRoot E8 α ∧ L = rootLine α := by
  constructor
  · intro hL
    obtain ⟨α, hα, rfl⟩ := Finset.mem_image.1 hL
    rw [List.mem_toFinset] at hα
    exact ⟨α, cert8.mem_rootList.2 hα, rfl⟩
  · rintro ⟨α, hα, rfl⟩
    exact rootLine_mem_rootLines hα

/-! ## §3 Every reflection and group element of `E_9` projects via `wOf` to `E_8` -/

/-- Reflection in the highest root `θ` as an `8 × 8` integer matrix: `w ↦ w - (w 7) • θ`. -/
def smatTheta : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of fun a b => (if a = b then 1 else 0) - (if b = 7 then θ a else 0)

theorem smatTheta_mulVec (w : Fin 8 → ℤ) : smatTheta *ᵥ w = w - (w 7) • θ := by
  funext a
  fin_cases a <;>
    simp [smatTheta, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, θ] <;> ring

/-- The `E_8` matrix of the `i`-th simple reflection of `E_9`: `Turn.smat j` for `i = j.castSucc`,
and `smatTheta` for the closing node `i = 8`. -/
def projMirror9Mat (i : Fin 9) : Matrix (Fin 8) (Fin 8) ℤ :=
  if h : (i : ℕ) < 8 then Physics.Stack.Turn.smat ⟨i, h⟩ else smatTheta

/-- Every simple reflection of `E_9` projects via `wOf` to the linear map `projMirror9Mat i`
on `E_8`. -/
theorem wOf_mirror9 (i : Fin 9) (v : Fin 9 → ℤ) :
    wOf (mirror9 i v) = projMirror9Mat i *ᵥ wOf v := by
  induction i using Fin.lastCases with
  | last =>
    have hp : projMirror9Mat (Fin.last 8) = smatTheta := by simp [projMirror9Mat]
    change wOf (mirror9 8 v) = projMirror9Mat (Fin.last 8) *ᵥ wOf v
    rw [hp, (mirror_closing v).1, smatTheta_mulVec]
  | cast j =>
    have hp : projMirror9Mat j.castSucc = Physics.Stack.Turn.smat j := by
      simp [projMirror9Mat, j.isLt]
    rw [hp, (mirror_node j v).1, Physics.Stack.Turn.refl_mulVec]

theorem projMirror9Mat_sq (i : Fin 9) : projMirror9Mat i * projMirror9Mat i = 1 := by
  fin_cases i <;> decide +kernel

theorem projMirror9Mat_det_unit (i : Fin 9) : IsUnit (projMirror9Mat i).det := by
  have h := congrArg Matrix.det (projMirror9Mat_sq i)
  rw [Matrix.det_mul, Matrix.det_one] at h
  exact IsUnit.of_mul_eq_one _ h

theorem projMirror9Mat_preserves_pair (i : Fin 9) (w : Fin 8 → ℤ) :
    pair (projMirror9Mat i *ᵥ w) (projMirror9Mat i *ᵥ w) = pair w w := by
  induction i using Fin.lastCases with
  | last =>
    have hp : projMirror9Mat (Fin.last 8) = smatTheta := by simp [projMirror9Mat]
    rw [hp, smatTheta_mulVec]
    have p1 : pair w θ = w 7 := pair_theta w
    have p2 : pair θ w = w 7 := by rw [pair_comm]; exact pair_theta w
    simp only [pair_sub_left, pair_sub_right, pair_smul_left, pair_smul_right, p1, p2,
      pair_theta_theta]
    ring
  | cast j =>
    have hp : projMirror9Mat j.castSucc = Physics.Stack.Turn.smat j := by
      simp [projMirror9Mat, j.isLt]
    rw [hp, ← Physics.Stack.Turn.refl_mulVec]
    exact pair_refl j w w

theorem projMirror9Mat_preserves_root (i : Fin 9) {w : Fin 8 → ℤ} (hw : IsRoot E8 w) :
    IsRoot E8 (projMirror9Mat i *ᵥ w) := by
  have h9 : IsRoot9 (ofPair w 0) := (root9_iff _).2 (by rw [wOf_ofPair]; exact hw)
  have h9' : IsRoot9 (mirror9 i (ofPair w 0)) := by
    unfold IsRoot9 at *
    rw [mirror9_form]
    exact h9
  have hr := (root9_iff _).1 h9'
  rwa [wOf_mirror9, wOf_ofPair] at hr

/-- Matrices generated by the `E_8` projections of `E_9`'s nine reflections (a subgroup of `W(E_8)`
containing all simple reflections of `E_8` and `s_θ`). -/
inductive IsWeyl8 : Matrix (Fin 8) (Fin 8) ℤ → Prop
  | one : IsWeyl8 1
  | mirror9_proj (i : Fin 9) : IsWeyl8 (projMirror9Mat i)
  | mul {A B : Matrix (Fin 8) (Fin 8) ℤ} : IsWeyl8 A → IsWeyl8 B → IsWeyl8 (A * B)

theorem IsWeyl8.pow {A : Matrix (Fin 8) (Fin 8) ℤ} (hA : IsWeyl8 A) (k : ℕ) :
    IsWeyl8 (A ^ k) := by
  induction k with
  | zero => simp only [pow_zero]; exact IsWeyl8.one
  | succ k ih => rw [pow_succ]; exact IsWeyl8.mul ih hA

theorem IsWeyl8.det_unit {A : Matrix (Fin 8) (Fin 8) ℤ} (hA : IsWeyl8 A) : IsUnit A.det := by
  induction hA with
  | one => simp
  | mirror9_proj i => exact projMirror9Mat_det_unit i
  | mul _ _ ihA ihB => rw [Matrix.det_mul]; exact ihA.mul ihB

theorem IsWeyl8.preserves_pair {A : Matrix (Fin 8) (Fin 8) ℤ} (hA : IsWeyl8 A) (w : Fin 8 → ℤ) :
    pair (A *ᵥ w) (A *ᵥ w) = pair w w := by
  induction hA generalizing w with
  | one => simp
  | mirror9_proj i => exact projMirror9Mat_preserves_pair i w
  | mul _ _ ihA ihB =>
    rw [← Matrix.mulVec_mulVec, ihA, ihB]

theorem IsWeyl8.preserves_root {A : Matrix (Fin 8) (Fin 8) ℤ} (hA : IsWeyl8 A)
    {w : Fin 8 → ℤ} (hw : IsRoot E8 w) : IsRoot E8 (A *ᵥ w) := by
  induction hA generalizing w with
  | one => simpa using hw
  | mirror9_proj i => exact projMirror9Mat_preserves_root i hw
  | mul _ _ ihA ihB =>
    rw [← Matrix.mulVec_mulVec]
    exact ihA (ihB hw)

theorem IsWeyl8.isOfFinOrder {A : Matrix (Fin 8) (Fin 8) ℤ} (hA : IsWeyl8 A) : 0 < orderOf A := by
  let f : ℕ → (Fin 8 → rl.toFinset) := fun k j =>
    ⟨(A ^ k) *ᵥ Pi.single j 1, by
      rw [List.mem_toFinset]
      exact cert8.mem_rootList.1 ((hA.pow k).preserves_root (IsRoot.simple j))⟩
  obtain ⟨m, n, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite f
  have hcol : ∀ a b : ℕ, (∀ j : Fin 8, f a j = f b j) → A ^ a = A ^ b := by
    intro a b hab
    ext i j
    have hj := congrArg Subtype.val (hab j)
    dsimp [f] at hj
    rw [Matrix.mulVec_single_one, Matrix.mulVec_single_one] at hj
    exact congrFun hj i
  have hpow_eq : ∀ a b : ℕ, a < b → f a = f b → A ^ (b - a) = 1 := by
    intro a b hlt hf
    have hAB := hcol a b (fun j => congrFun hf j)
    have hunitA : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).2 hA.det_unit
    obtain ⟨u, hu⟩ := hunitA.pow a
    have h1 : (u : Matrix (Fin 8) (Fin 8) ℤ) * 1 =
        (u : Matrix (Fin 8) (Fin 8) ℤ) * A ^ (b - a) := by
      rw [hu, mul_one, ← pow_add, Nat.add_sub_of_le hlt.le, hAB]
    have h2 := congrArg (fun M => (↑u⁻¹ : Matrix (Fin 8) (Fin 8) ℤ) * M) h1
    simp only [← mul_assoc, Units.inv_mul, one_mul] at h2
    exact h2.symm
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact orderOf_pos_iff.2 (isOfFinOrder_iff_pow_eq_one.2
      ⟨n - m, Nat.sub_pos_of_lt hlt, hpow_eq m n hlt heq⟩)
  · exact orderOf_pos_iff.2 (isOfFinOrder_iff_pow_eq_one.2
      ⟨m - n, Nat.sub_pos_of_lt hgt, hpow_eq n m hgt heq.symm⟩)

/-- **Every element `g` of `E_9`'s group (`Nine.InGroup g`) projects via `wOf` to an `8 × 8`
matrix `A` in `W(E_8)`** (`IsWeyl8 A`). -/
theorem inGroup_proj_E8 {g : (Fin 9 → ℤ) → (Fin 9 → ℤ)} (hg : InGroup g) :
    ∃ A : Matrix (Fin 8) (Fin 8) ℤ, IsWeyl8 A ∧ ∀ v : Fin 9 → ℤ, wOf (g v) = A *ᵥ wOf v := by
  induction hg with
  | id => exact ⟨1, IsWeyl8.one, fun v => (Matrix.one_mulVec (wOf v)).symm⟩
  | mirror i => exact ⟨projMirror9Mat i, IsWeyl8.mirror9_proj i, fun v => wOf_mirror9 i v⟩
  | comp _ _ ihf ihg =>
    obtain ⟨Af, hAf, hfp⟩ := ihf
    obtain ⟨Ag, hAg, hgp⟩ := ihg
    exact ⟨Af * Ag, IsWeyl8.mul hAf hAg, fun v => by rw [hfp, hgp, Matrix.mulVec_mulVec]⟩
  | congr heq _ ihg =>
    obtain ⟨Ag, hAg, hgp⟩ := ihg
    exact ⟨Ag, hAg, fun v => by rw [heq v, hgp v]⟩

/-! ## §4 Cyclotomic degree bound: no matrix in `GL_8(ℚ)` or `W(E_8)` has order `120` -/

private def divs120 : Finset ℕ := {1, 2, 3, 4, 5, 6, 8, 10, 12, 15, 20, 24, 30, 40, 60, 120}

private theorem divisors_120_eq : Nat.divisors 120 = divs120 := by decide +kernel

private theorem div120_not_8 : ∀ d ∈ divs120, ¬ (8 ∣ d) → d ∣ 60 := by decide
private theorem div120_not_3 : ∀ d ∈ divs120, ¬ (3 ∣ d) → d ∣ 40 := by decide
private theorem div120_not_5 : ∀ d ∈ divs120, ¬ (5 ∣ d) → d ∣ 24 := by decide

private theorem div120_dvd_8_3_5 : ∀ d ∈ divs120, 8 ∣ d → 3 ∣ d → 5 ∣ d → 120 ∣ d := by decide
private theorem div120_dvd_8_3 : ∀ d ∈ divs120, 8 ∣ d → 3 ∣ d → 24 ∣ d := by decide
private theorem div120_dvd_8_5 : ∀ d ∈ divs120, 8 ∣ d → 5 ∣ d → 40 ∣ d := by decide
private theorem div120_dvd_3_5 : ∀ d ∈ divs120, 3 ∣ d → 5 ∣ d → 15 ∣ d := by decide

private theorem div120_totient_bounds :
    ∀ d ∈ divs120,
      (8 ∣ d → 4 ≤ Nat.totient d) ∧
      (3 ∣ d → 2 ≤ Nat.totient d) ∧
      (5 ∣ d → 4 ≤ Nat.totient d) ∧
      (24 ∣ d → 8 ≤ Nat.totient d) ∧
      (40 ∣ d → 16 ≤ Nat.totient d) ∧
      (15 ∣ d → 8 ≤ Nat.totient d) ∧
      (120 ∣ d → 32 ≤ Nat.totient d) := by
  decide +kernel

/-- **Finite cyclotomic degree obstruction for `120`**: no subset `S ⊆ Nat.divisors 120` with
`120 ∣ S.lcm id` has `∑ d ∈ S, Nat.totient d < 10` (in particular, `≤ 8` is impossible). -/
theorem cyclotomic_lcm_120_totient_ge_10 {S : Finset ℕ}
    (hS : S ⊆ Nat.divisors 120) (hL : 120 ∣ S.lcm id) :
    10 ≤ ∑ d ∈ S, Nat.totient d := by
  have hS' : S ⊆ divs120 := divisors_120_eq ▸ hS
  have hex8 : ∃ a ∈ S, 8 ∣ a := by
    by_contra hno
    push Not at hno
    have hl : S.lcm id ∣ 60 := Finset.lcm_dvd fun d hd => div120_not_8 d (hS' hd) (hno d hd)
    exact absurd (dvd_trans hL hl) (by decide)
  have hex3 : ∃ b ∈ S, 3 ∣ b := by
    by_contra hno
    push Not at hno
    have hl : S.lcm id ∣ 40 := Finset.lcm_dvd fun d hd => div120_not_3 d (hS' hd) (hno d hd)
    exact absurd (dvd_trans hL hl) (by decide)
  have hex5 : ∃ c ∈ S, 5 ∣ c := by
    by_contra hno
    push Not at hno
    have hl : S.lcm id ∣ 24 := Finset.lcm_dvd fun d hd => div120_not_5 d (hS' hd) (hno d hd)
    exact absurd (dvd_trans hL hl) (by decide)
  obtain ⟨a, ha, ha8⟩ := hex8
  obtain ⟨b, hb, hb3⟩ := hex3
  obtain ⟨c, hc, hc5⟩ := hex5
  have le_sum1 : ∀ x ∈ S, Nat.totient x ≤ ∑ d ∈ S, Nat.totient d := fun x hx => by
    have hsub : ({x} : Finset ℕ) ⊆ S := Finset.singleton_subset_iff.2 hx
    simpa using Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
  have le_sum2 : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      Nat.totient x + Nat.totient y ≤ ∑ d ∈ S, Nat.totient d := by
    intro x hx y hy hxy
    have hsub : ({x, y} : Finset ℕ) ⊆ S := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have h := Finset.sum_le_sum_of_subset_of_nonneg (f := Nat.totient) hsub (fun _ _ _ => Nat.zero_le _)
    rwa [Finset.sum_pair hxy] at h
  have le_sum3 : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ y → x ≠ z → y ≠ z →
      Nat.totient x + Nat.totient y + Nat.totient z ≤ ∑ d ∈ S, Nat.totient d := by
    intro x hx y hy z hz hxy hxz hyz
    have hsub : ({x, y, z} : Finset ℕ) ⊆ S := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;> assumption
    have h := Finset.sum_le_sum_of_subset_of_nonneg (f := Nat.totient) hsub (fun _ _ _ => Nat.zero_le _)
    have hsum : ({x, y, z} : Finset ℕ).sum Nat.totient =
        Nat.totient x + Nat.totient y + Nat.totient z := by
      rw [Finset.sum_insert (by simp [hxy, hxz]), Finset.sum_pair hyz]
      ring
    linarith
  by_cases hab : a = b
  · subst hab
    by_cases hac : a = c
    · subst hac
      have h120 : 120 ∣ a := div120_dvd_8_3_5 a (hS' ha) ha8 hb3 hc5
      have ht := (div120_totient_bounds a (hS' ha)).2.2.2.2.2.2 h120
      linarith [le_sum1 a ha]
    · have h24 : 24 ∣ a := div120_dvd_8_3 a (hS' ha) ha8 hb3
      have hta := (div120_totient_bounds a (hS' ha)).2.2.2.1 h24
      have htc := (div120_totient_bounds c (hS' hc)).2.2.1 hc5
      linarith [le_sum2 a ha c hc hac]
  · by_cases hac : a = c
    · subst hac
      have h40 : 40 ∣ a := div120_dvd_8_5 a (hS' ha) ha8 hc5
      have hta := (div120_totient_bounds a (hS' ha)).2.2.2.2.1 h40
      linarith [le_sum1 a ha]
    · by_cases hbc : b = c
      · subst hbc
        have h15 : 15 ∣ b := div120_dvd_3_5 b (hS' hb) hb3 hc5
        have hta := (div120_totient_bounds a (hS' ha)).1 ha8
        have htb := (div120_totient_bounds b (hS' hb)).2.2.2.2.2.1 h15
        linarith [le_sum2 a ha b hb hab]
      · have hta := (div120_totient_bounds a (hS' ha)).1 ha8
        have htb := (div120_totient_bounds b (hS' hb)).2.1 hb3
        have htc := (div120_totient_bounds c (hS' hc)).2.2.1 hc5
        linarith [le_sum3 a ha b hb c hc hab hac hbc]

/-- **No `8 × 8` rational matrix has multiplicative order `120`.** -/
theorem no_matrix_Q_order_120 (A : Matrix (Fin 8) (Fin 8) ℚ) : orderOf A ≠ 120 := by
  classical
  suffices h : ∀ m : ℕ, m = 120 → orderOf A ≠ m from h 120 rfl
  intro m hm hord
  have hm_pos : 0 < m := hm ▸ (by norm_num : 0 < 120)
  have hpow : A ^ m = 1 := hord ▸ pow_orderOf_eq_one A
  have haeval_m : Polynomial.aeval A (Polynomial.X ^ m - 1 : Polynomial ℚ) = 0 := by
    simp only [map_sub, map_pow, Polynomial.aeval_X, map_one, hpow, sub_self]
  let p : Polynomial ℚ := minpoly ℚ A
  have hp_dvd : p ∣ Polynomial.X ^ m - 1 := minpoly.dvd ℚ A haeval_m
  have hp_char : p ∣ A.charpoly := Matrix.minpoly_dvd_charpoly A
  have hprod_m :
      (∏ d ∈ Nat.divisors m, Polynomial.cyclotomic d ℚ) = Polynomial.X ^ m - 1 :=
    Polynomial.prod_cyclotomic_eq_X_pow_sub_one hm_pos ℚ
  rw [← hprod_m] at hp_dvd
  let S : Finset ℕ := (Nat.divisors m).filter (fun d => Polynomial.cyclotomic d ℚ ∣ p)
  let R : Finset ℕ := (Nat.divisors m).filter (fun d => ¬ (Polynomial.cyclotomic d ℚ ∣ p))
  have hsplit : (∏ d ∈ S, Polynomial.cyclotomic d ℚ) * (∏ d ∈ R, Polynomial.cyclotomic d ℚ) =
      ∏ d ∈ Nat.divisors m, Polynomial.cyclotomic d ℚ :=
    Finset.prod_filter_mul_prod_filter_not (Nat.divisors m)
      (fun d => Polynomial.cyclotomic d ℚ ∣ p) (fun d => Polynomial.cyclotomic d ℚ)
  rw [← hsplit] at hp_dvd
  have hcop_R : IsCoprime p (∏ d ∈ R, Polynomial.cyclotomic d ℚ) := by
    refine IsCoprime.prod_right fun d hd => ?_
    obtain ⟨hd_div, hd_ndvd⟩ := Finset.mem_filter.1 hd
    have hpos : 0 < d := Nat.pos_of_mem_divisors hd_div
    exact ((Polynomial.cyclotomic.irreducible_rat hpos).coprime_iff_not_dvd.2 hd_ndvd).symm
  have hp_dvd_S : p ∣ ∏ d ∈ S, Polynomial.cyclotomic d ℚ :=
    IsCoprime.dvd_of_dvd_mul_right hcop_R hp_dvd
  have hS_dvd_p : (∏ d ∈ S, Polynomial.cyclotomic d ℚ) ∣ p :=
    Finset.prod_dvd_of_coprime
      (fun _ _ _ _ hab => Polynomial.cyclotomic.isCoprime_rat hab)
      (fun _ hd => (Finset.mem_filter.1 hd).2)
  have hS_dvd_char : (∏ d ∈ S, Polynomial.cyclotomic d ℚ) ∣ A.charpoly :=
    dvd_trans hS_dvd_p hp_char
  have hdeg_le : ∑ d ∈ S, Nat.totient d ≤ 8 := by
    have h1 := Polynomial.natDegree_le_of_dvd hS_dvd_char (Matrix.charpoly_monic A).ne_zero
    rw [Matrix.charpoly_natDegree_eq_dim A, Fintype.card_fin] at h1
    rw [Polynomial.natDegree_prod_of_monic (h := fun d _ => Polynomial.cyclotomic.monic d ℚ)] at h1
    simpa [Polynomial.natDegree_cyclotomic] using h1
  let L : ℕ := S.lcm id
  have hS_sub_m : S ⊆ Nat.divisors m := Finset.filter_subset _ _
  have hS_sub : S ⊆ Nat.divisors 120 := hm ▸ hS_sub_m
  have hL_dvd_m : L ∣ m :=
    Finset.lcm_dvd fun d hd => (Nat.mem_divisors.1 (hS_sub_m hd)).1
  have hL_dvd_120 : L ∣ 120 := hm ▸ hL_dvd_m
  have hL_ne : L ≠ 0 := by
    intro h0
    rw [h0] at hL_dvd_120
    exact absurd hL_dvd_120 (by decide)
  have hL_pos : 0 < L := Nat.pos_of_ne_zero hL_ne
  have hS_dvd_XL : (∏ d ∈ S, Polynomial.cyclotomic d ℚ) ∣ Polynomial.X ^ L - 1 := by
    refine Finset.prod_dvd_of_coprime
      (fun _ _ _ _ hab => Polynomial.cyclotomic.isCoprime_rat hab) ?_
    intro d hd
    have hd_mem : d ∈ Nat.divisors L := Nat.mem_divisors.2 ⟨Finset.dvd_lcm hd, hL_ne⟩
    have hprodL := Polynomial.prod_cyclotomic_eq_X_pow_sub_one hL_pos ℚ
    rw [← hprodL]
    exact Finset.dvd_prod_of_mem _ hd_mem
  have hp_dvd_XL : p ∣ Polynomial.X ^ L - 1 := dvd_trans hp_dvd_S hS_dvd_XL
  have haevalL : Polynomial.aeval A (Polynomial.X ^ L - 1 : Polynomial ℚ) = 0 :=
    minpoly.dvd_iff.1 hp_dvd_XL
  have hpowL : A ^ L = 1 := by
    simp only [map_sub, map_pow, Polynomial.aeval_X, map_one, sub_eq_zero] at haevalL
    exact haevalL
  have hm_dvd_L : m ∣ L := hord ▸ orderOf_dvd_of_pow_eq_one hpowL
  have h120_dvd_L : 120 ∣ L := hm ▸ hm_dvd_L
  have h10 := cyclotomic_lcm_120_totient_ge_10 hS_sub h120_dvd_L
  omega

/-- No `8 × 8` rational matrix of finite order has order divisible by `120`. -/
theorem no_matrix_Q_order_mul_120 (A : Matrix (Fin 8) (Fin 8) ℚ) (hfin : 0 < orderOf A) :
    ¬ (120 ∣ orderOf A) := by
  rintro ⟨m, hm⟩
  have hm_ne : m ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hm
    omega
  have hord : orderOf (A ^ m) = 120 := by
    rw [orderOf_pow' A hm_ne, hm, Nat.gcd_eq_right (dvd_mul_left m 120),
      Nat.mul_div_cancel 120 (Nat.pos_of_ne_zero hm_ne)]
  exact no_matrix_Q_order_120 (A ^ m) hord

/-- **No `8 × 8` integer matrix has multiplicative order `120`.** -/
theorem no_matrix_Z_order_120 (A : Matrix (Fin 8) (Fin 8) ℤ) : orderOf A ≠ 120 := by
  let f : Matrix (Fin 8) (Fin 8) ℤ →+* Matrix (Fin 8) (Fin 8) ℚ := (Int.castRingHom ℚ).mapMatrix
  have hf_inj : Function.Injective f :=
    Matrix.map_injective (show Function.Injective (Int.castRingHom ℚ) from Int.cast_injective)
  rw [← orderOf_injective f.toMonoidHom hf_inj A]
  exact no_matrix_Q_order_120 (f A)

/-- No `8 × 8` integer matrix of finite order has order divisible by `120`. -/
theorem no_matrix_Z_order_mul_120 (A : Matrix (Fin 8) (Fin 8) ℤ) (hfin : 0 < orderOf A) :
    ¬ (120 ∣ orderOf A) := by
  let f : Matrix (Fin 8) (Fin 8) ℤ →+* Matrix (Fin 8) (Fin 8) ℚ := (Int.castRingHom ℚ).mapMatrix
  have hf_inj : Function.Injective f :=
    Matrix.map_injective (show Function.Injective (Int.castRingHom ℚ) from Int.cast_injective)
  have hord_eq : orderOf (f A) = orderOf A := orderOf_injective f.toMonoidHom hf_inj A
  rw [← hord_eq] at hfin ⊢
  exact no_matrix_Q_order_mul_120 (f A) hfin

/-- **No element of `E_9`'s group (`Nine.InGroup g`) has an `E_8` part of order `120`** (nor of
order divisible by `120`). -/
theorem e9_group_E8_part_not_order_120 {g : (Fin 9 → ℤ) → (Fin 9 → ℤ)} (hg : InGroup g) :
    ∃ A : Matrix (Fin 8) (Fin 8) ℤ,
      IsWeyl8 A ∧ (∀ v : Fin 9 → ℤ, wOf (g v) = A *ᵥ wOf v) ∧
        0 < orderOf A ∧ orderOf A ≠ 120 ∧ ¬ (120 ∣ orderOf A) := by
  obtain ⟨A, hA, hproj⟩ := inGroup_proj_E8 hg
  have hfin := hA.isOfFinOrder
  exact ⟨A, hA, hproj, hfin, no_matrix_Z_order_120 A, no_matrix_Z_order_mul_120 A hfin⟩

/-- **`HL-13.7` (`CRY-830`, `CRY-774`) summary**: `120` is exact as the sum of squared marks of
affine `E_8` (`120 = 4 × 30`) and as the count of `E_8` root lines; every element of `E_9`'s group
projects via `wOf` to `W(E_8)` (`IsWeyl8`), and no `8 × 8` rational/integer matrix (hence no `E_8`
part of an element of `E_9`'s group, while the two thirties `Mt` and `Eh` have order `30`) has
order `120`. -/
theorem hl13_7_one_twenty_not_a_period :
    (∑ i : Fin 9, delta i ^ 2 = 120 ∧ ∑ i : Fin 9, delta i ^ 2 = 4 * 30) ∧
      rootLines.card = 120 ∧
      (∀ g : (Fin 9 → ℤ) → (Fin 9 → ℤ), InGroup g →
        ∃ A : Matrix (Fin 8) (Fin 8) ℤ, IsWeyl8 A ∧ (∀ v, wOf (g v) = A *ᵥ wOf v) ∧
          orderOf A ≠ 120 ∧ ¬ (120 ∣ orderOf A)) ∧
      (∀ A : Matrix (Fin 8) (Fin 8) ℚ, orderOf A ≠ 120) ∧
      (orderOf Physics.Stack.Turn.Mt = 30 ∧ orderOf Physics.Tick.TurnIsArms.Eh = 30) :=
  ⟨⟨delta_sq_sum, delta_sq_eq_four_mul_thirty⟩,
   rootLines_card,
   fun _ hg => by
     obtain ⟨A, hA, hp, _, hne, hnd⟩ := e9_group_E8_part_not_order_120 hg
     exact ⟨A, hA, hp, hne, hnd⟩,
   no_matrix_Q_order_120,
   Physics.Tick.TwoThirtiesApart.orders_thirty⟩

end Physics.Stack.OneTwentyNotAPeriod
