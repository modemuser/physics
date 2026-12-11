import Mathlib
import Physics.SpaceTime.RuleInTimeOnLinks
import Physics.SpaceTime.SumOverPathsOnLinks
import Physics.SpaceTime.TranslationSymmetryOfTheTick
import Physics.SpaceTime.CombinedTick
import Physics.SpaceTime.ComplexTick

/-!
# Noether conservation laws on the model's tick

**Records:** CRY-093, CRY-757
**Shows:**
- `tick_preserves_inner`, `tick_iterate_preserves_inner`: by polarisation from `Rule In Time On Links.chain keeps squares` and linearity of `scatter`, the model's one-tick map `scatter (chain Net n hn) 8` (and its `t`-tick iterate) preserves the `ℓ²` inner product `∑ ℓ, f ℓ * g ℓ` on `Link n → ℝ`.
- `tick_noether_conserved`, `tick_noether_linear`: any observable `Q` on `Link n → ℝ` commuting with `scatter (chain Net n hn) 8` has conserved matrix elements `∑ ℓ, (W^[t] g) ℓ * Q (W^[t] f) ℓ = ∑ ℓ, g ℓ * Q f ℓ` for all `t : ℕ`.
- Instantiations for the model's own symmetries (with no abstract `[U, Q] = 0` hypothesis):
- Translation autocorrelations (`noether_translation_autocorr`, `noether_kernel_autocorr`, `noether_symTranslate`, `noether_diffTranslate`): from item 16 (`TranslationSymmetryOfTheTick.tick_iterate_commutes_with_translations` and `kernel_pow_commutes_with_translations`), `∑ ℓ, (W^[t] f) ℓ * translate a (W^[t] f) ℓ`, `∑.
- Total count (`noether_total_count`): `totalProj f` (projection onto the constant state `1`, commuting with `scatter` via `chain keeps total` and `scatter_const`) and `∑ ℓ, (W^[t] f) ℓ` are conserved.
**Does not show:**
- Continuous translation symmetries (the box `Fin 4 → ZMod n` is finite and discrete) or time translation as an infinitesimal generator.
- Continuous internal rotation symmetries (`ComplexTick.R8_not_comm_Vs` rules out `R8` on `Vs`).
- Conservation laws with a position-dependent potential or external field.
- No extra hypotheses beyond `n : ℕ`, `[NeZero n]`, `hn : 2 ≤ n` (from `chain Net`), `a : Place n`, `f : Link n → ℝ`, `t : ℕ`.
**Rests on:** none (mathematics only)
-/

namespace Physics.SpaceTime.NoetherOnTheTick

open Finset Matrix Physics.Util.FiniteNet
open Physics.SpaceTime.RuleInTimeOnLinks Physics.SpaceTime.SumOverPathsOnLinks
open Physics.SpaceTime.TranslationSymmetryOfTheTick
open Physics.SpaceTime.CombinedTick Physics.SpaceTime.ComplexTick

set_option linter.unusedSectionVars false

/-! ### Orthogonality by polarisation on `Link n → ℝ` -/

/-- The tower's one-tick map `scatter (towerNet n hn) 8` preserves the `ℓ²` inner product on
`Link n → ℝ`, proved by polarisation from `tower_keeps_squares` and linearity of `scatter`. -/
theorem tick_preserves_inner (n : ℕ) [NeZero n] (hn : 2 ≤ n) (f g : Link n → ℝ) :
    ∑ ℓ : Link n, scatter (towerNet n hn) 8 f ℓ * scatter (towerNet n hn) 8 g ℓ =
      ∑ ℓ : Link n, f ℓ * g ℓ := by
  let W := scatter (towerNet n hn) 8
  have hfg := tower_keeps_squares n hn (f + g)
  have hf := tower_keeps_squares n hn f
  have hg := tower_keeps_squares n hn g
  have hadd : W (f + g) = W f + W g := scatter_add (towerNet n hn) 8 f g
  have hlhs : ∑ ℓ : Link n, (W (f + g) ℓ) ^ 2 =
      ∑ ℓ : Link n, (W f ℓ) ^ 2 + 2 * ∑ ℓ : Link n, W f ℓ * W g ℓ +
        ∑ ℓ : Link n, (W g ℓ) ^ 2 := by
    have hpt : ∀ ℓ : Link n, (W (f + g) ℓ) ^ 2 =
        (W f ℓ) ^ 2 + 2 * (W f ℓ * W g ℓ) + (W g ℓ) ^ 2 := by
      intro ℓ
      rw [hadd]
      simp only [Pi.add_apply]
      ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hrhs : ∑ ℓ : Link n, ((f + g) ℓ) ^ 2 =
      ∑ ℓ : Link n, (f ℓ) ^ 2 + 2 * ∑ ℓ : Link n, f ℓ * g ℓ +
        ∑ ℓ : Link n, (g ℓ) ^ 2 := by
    have hpt : ∀ ℓ : Link n, ((f + g) ℓ) ^ 2 =
        (f ℓ) ^ 2 + 2 * (f ℓ * g ℓ) + (g ℓ) ^ 2 := by
      intro ℓ
      simp only [Pi.add_apply]
      ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
  change ∑ ℓ : Link n, W f ℓ * W g ℓ = ∑ ℓ : Link n, f ℓ * g ℓ
  change ∑ ℓ : Link n, (W (f + g) ℓ) ^ 2 = ∑ ℓ : Link n, ((f + g) ℓ) ^ 2 at hfg
  change ∑ ℓ : Link n, (W f ℓ) ^ 2 = ∑ ℓ : Link n, (f ℓ) ^ 2 at hf
  change ∑ ℓ : Link n, (W g ℓ) ^ 2 = ∑ ℓ : Link n, (g ℓ) ^ 2 at hg
  linarith

/-- The `t`-tick iterate `(scatter (towerNet n hn) 8)^[t]` preserves the `ℓ²` inner product. -/
theorem tick_iterate_preserves_inner (n : ℕ) [NeZero n] (hn : 2 ≤ n)
    (f g : Link n → ℝ) (t : ℕ) :
    ∑ ℓ : Link n, ((scatter (towerNet n hn) 8)^[t] f) ℓ *
        ((scatter (towerNet n hn) 8)^[t] g) ℓ =
      ∑ ℓ : Link n, f ℓ * g ℓ := by
  induction t generalizing f g with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]
    exact tick_preserves_inner n hn f g

private lemma commutes_iterate_of_commutes {α : Type*} (W Q : α → α)
    (hcomm : ∀ x, W (Q x) = Q (W x)) (t : ℕ) (x : α) :
    W^[t] (Q x) = Q (W^[t] x) := by
  induction t generalizing x with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hcomm x, ih]

/-- General Noether conservation on the tower's tick: any map `Q : (Link n → ℝ) → (Link n → ℝ)`
that commutes with `scatter (towerNet n hn) 8` has conserved bilinear matrix elements along
tick iterates. -/
theorem tick_noether_conserved (n : ℕ) [NeZero n] (hn : 2 ≤ n)
    (Q : (Link n → ℝ) → Link n → ℝ)
    (hcomm : ∀ h, scatter (towerNet n hn) 8 (Q h) = Q (scatter (towerNet n hn) 8 h))
    (g f : Link n → ℝ) (t : ℕ) :
    ∑ ℓ : Link n, ((scatter (towerNet n hn) 8)^[t] g) ℓ *
        Q ((scatter (towerNet n hn) 8)^[t] f) ℓ =
      ∑ ℓ : Link n, g ℓ * Q f ℓ := by
  rw [← commutes_iterate_of_commutes (scatter (towerNet n hn) 8) Q hcomm t f]
  exact tick_iterate_preserves_inner n hn g (Q f) t

/-- Linear-observable form of Noether conservation on the tower's tick. -/
theorem tick_noether_linear (n : ℕ) [NeZero n] (hn : 2 ≤ n)
    (Q : (Link n → ℝ) →ₗ[ℝ] (Link n → ℝ))
    (hcomm : ∀ h, scatter (towerNet n hn) 8 (Q h) = Q (scatter (towerNet n hn) 8 h))
    (g f : Link n → ℝ) (t : ℕ) :
    ∑ ℓ : Link n, ((scatter (towerNet n hn) 8)^[t] g) ℓ *
        Q ((scatter (towerNet n hn) 8)^[t] f) ℓ =
      ∑ ℓ : Link n, g ℓ * Q f ℓ :=
  tick_noether_conserved n hn Q hcomm g f t

/-! ### Instantiated conserved quantities: translations, total count, squares, parity -/

/-- Box translation `translate a` as an `ℝ`-linear observable on `Link n → ℝ`. -/
def translateLin {n : ℕ} (a : Place n) : (Link n → ℝ) →ₗ[ℝ] (Link n → ℝ) where
  toFun := translate a
  map_add' := translate_add_fn a
  map_smul' := translate_smul a

/-- Symmetric translation observable `(1/2) (T_a + T_{-a})` on `Link n → ℝ`. -/
noncomputable def symTranslate {n : ℕ} (a : Place n) (f : Link n → ℝ) : Link n → ℝ :=
  (1 / 2 : ℝ) • (translate a f + translate (-a) f)

/-- Antisymmetric shift difference `(1/2) (T_{-a} - T_a)` (discrete momentum current). -/
noncomputable def diffTranslate {n : ℕ} (a : Place n) (f : Link n → ℝ) : Link n → ℝ :=
  (1 / 2 : ℝ) • (translate (-a) f - translate a f)

lemma translate_adjoint {n : ℕ} [NeZero n] (a : Place n) (g f : Link n → ℝ) :
    ∑ ℓ : Link n, g ℓ * translate a f ℓ = ∑ ℓ : Link n, translate (-a) g ℓ * f ℓ := by
  refine Finset.sum_nbij' (fun ℓ => (ℓ.1, ℓ.2.1, ℓ.2.2 - a)) (shiftLink a) ?_ ?_ ?_ ?_ ?_
  · intro ℓ _; simp
  · intro ℓ _; simp
  · intro ℓ _; obtain ⟨i, b, x⟩ := ℓ; simp [shiftLink]
  · intro ℓ _; obtain ⟨i, b, x⟩ := ℓ; simp [shiftLink]
  · intro ℓ _
    obtain ⟨i, b, x⟩ := ℓ
    rw [translate_neg_apply]
    unfold TranslationSymmetryOfTheTick.translate shiftLink
    simp

lemma symTranslate_selfAdjoint {n : ℕ} [NeZero n] (a : Place n) (g f : Link n → ℝ) :
    ∑ ℓ : Link n, g ℓ * symTranslate a f ℓ = ∑ ℓ : Link n, symTranslate a g ℓ * f ℓ := by
  have h1 : ∀ x : Link n, g x * symTranslate a f x =
      (1 / 2 : ℝ) * (g x * translate a f x) + (1 / 2 : ℝ) * (g x * translate (-a) f x) := by
    intro x; simp [symTranslate]; ring
  have h2 : ∀ x : Link n, symTranslate a g x * f x =
      (1 / 2 : ℝ) * (translate a g x * f x) + (1 / 2 : ℝ) * (translate (-a) g x * f x) := by
    intro x; simp [symTranslate]; ring
  simp_rw [h1, h2, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [translate_adjoint a g f, translate_adjoint (-a) g f, neg_neg]
  ring

lemma symTranslate_commutes (n : ℕ) [NeZero n] (hn : 2 ≤ n)
    (a : Place n) (f : Link n → ℝ) :
    scatter (towerNet n hn) 8 (symTranslate a f) =
      symTranslate a (scatter (towerNet n hn) 8 f) := by
  unfold symTranslate
  have hlin := scatter_linear (towerNet n hn) 8 (1 / 2 : ℝ) (translate a f + translate (-a) f) 0
  have h0 : scatter (towerNet n hn) 8 0 = 0 := by
    funext e; simp [scatter, Net.p]
  rw [add_zero, h0, add_zero] at hlin
  rw [hlin, scatter_add, tick_commutes_with_translations n hn a f,
      tick_commutes_with_translations n hn (-a) f]

lemma diffTranslate_commutes (n : ℕ) [NeZero n] (hn : 2 ≤ n)
    (a : Place n) (f : Link n → ℝ) :
    scatter (towerNet n hn) 8 (diffTranslate a f) =
      diffTranslate a (scatter (towerNet n hn) 8 f) := by
  unfold diffTranslate
  have hlin := scatter_linear (towerNet n hn) 8 (1 / 2 : ℝ) (translate (-a) f - translate a f) 0
  have h0 : scatter (towerNet n hn) 8 0 = 0 := by
    funext e; simp [scatter, Net.p]
  rw [add_zero, h0, add_zero] at hlin
  rw [hlin, scatter_sub, tick_commutes_with_translations n hn (-a) f,
      tick_commutes_with_translations n hn a f]

/-- Translation Noether conservation on the tower's tick: both the autocorrelation
`∑ ℓ, f_t ℓ * translate a f_t ℓ` (using item 16), the direct iterate form
`∑ ℓ, f_t ℓ * (W^[t] (translate a f)) ℓ`, the symmetric translation `symTranslate a`,
the kernel-power form `K n hn ^ t`, and the cross-correlator with `diffTranslate a` are all
conserved across ticks. -/
theorem noether_translation_autocorr (n : ℕ) [NeZero n] (hn : 2 ≤ n)
    (a : Place n) (g f : Link n → ℝ) (t : ℕ) :
    (∑ ℓ : Link n, ((scatter (towerNet n hn) 8)^[t] f) ℓ *
        translate a ((scatter (towerNet n hn) 8)^[t] f) ℓ =
      ∑ ℓ : Link n, f ℓ * translate a f ℓ) ∧
    (∑ ℓ : Link n, ((scatter (towerNet n hn) 8)^[t] f) ℓ *
        ((scatter (towerNet n hn) 8)^[t] (translate a f)) ℓ =
      ∑ ℓ : Link n, f ℓ * translate a f ℓ) ∧
    (∑ ℓ : Link n, ((K n hn ^ t) *ᵥ f) ℓ * translate a ((K n hn ^ t) *ᵥ f) ℓ =
      ∑ ℓ : Link n, f ℓ * translate a f ℓ) ∧
    (∑ ℓ : Link n, ((scatter (towerNet n hn) 8)^[t] f) ℓ *
        symTranslate a ((scatter (towerNet n hn) 8)^[t] f) ℓ =
      ∑ ℓ : Link n, f ℓ * symTranslate a f ℓ) ∧
    (∑ ℓ : Link n, ((scatter (towerNet n hn) 8)^[t] g) ℓ *
        diffTranslate a ((scatter (towerNet n hn) 8)^[t] f) ℓ =
      ∑ ℓ : Link n, g ℓ * diffTranslate a f ℓ) := by
  have htrans : ∑ ℓ : Link n, ((scatter (towerNet n hn) 8)^[t] f) ℓ *
      translate a ((scatter (towerNet n hn) 8)^[t] f) ℓ =
      ∑ ℓ : Link n, f ℓ * translate a f ℓ := by
    rw [← tick_iterate_commutes_with_translations n hn a f t]
    exact tick_iterate_preserves_inner n hn f (translate a f) t
  refine ⟨htrans, ?_, ?_, ?_, ?_⟩
  · exact tick_iterate_preserves_inner n hn f (translate a f) t
  · simp_rw [← tower_iterate_eq_pow n hn t f]
    exact htrans
  · exact tick_noether_conserved n hn (symTranslate a)
      (symTranslate_commutes n hn a) f f t
  · exact tick_noether_conserved n hn (diffTranslate a)
      (diffTranslate_commutes n hn a) g f t

/-- Constant link states are fixed by `scatter (towerNet n hn) 8`. -/
lemma scatter_const (n : ℕ) [NeZero n] (hn : 2 ≤ n) (c : ℝ) :
    scatter (towerNet n hn) 8 (fun _ : Link n => c) = fun _ => c := by
  funext ℓ
  obtain ⟨i, b, x⟩ := ℓ
  rw [tower_scatter_cell n hn (fun _ => c) x (i, b)]
  simp [Fintype.card_prod]
  ring

/-- Orthogonal projection onto the constant link mode `fun _ => 1` (carrying the total count). -/
noncomputable def totalProj {n : ℕ} [NeZero n] (f : Link n → ℝ) : Link n → ℝ :=
  fun _ => (∑ ℓ' : Link n, f ℓ') / (Fintype.card (Link n) : ℝ)

lemma totalProj_commutes (n : ℕ) [NeZero n] (hn : 2 ≤ n) (f : Link n → ℝ) :
    scatter (towerNet n hn) 8 (totalProj f) = totalProj (scatter (towerNet n hn) 8 f) := by
  unfold totalProj
  rw [scatter_const n hn, tower_keeps_total n hn f]

/-- Conservation of total count and of the `totalProj` observable on tick iterates. -/
theorem noether_total_count (n : ℕ) [NeZero n] (hn : 2 ≤ n) (f : Link n → ℝ) (t : ℕ) :
    (∑ ℓ : Link n, ((scatter (towerNet n hn) 8)^[t] f) ℓ = ∑ ℓ : Link n, f ℓ) ∧
    (∑ ℓ : Link n, ((scatter (towerNet n hn) 8)^[t] f) ℓ *
        totalProj ((scatter (towerNet n hn) 8)^[t] f) ℓ =
      ∑ ℓ : Link n, f ℓ * totalProj f ℓ) := by
  refine ⟨(tick_conserved_totals n hn 0 f t).2.2.1, ?_⟩
  exact tick_noether_conserved n hn totalProj (totalProj_commutes n hn) f f t

/-- Box parity inversion on directed links: flips link orientation `b ↦ !b` and negates place
`x ↦ -x` (`parityLink f (i, b, x) = f (i, !b, -x)`). -/
def parityLink {n : ℕ} (f : Link n → ℝ) : Link n → ℝ :=
  fun ℓ => f (ℓ.1, !ℓ.2.1, -ℓ.2.2)

lemma parityLink_commutes (n : ℕ) [NeZero n] (hn : 2 ≤ n) (f : Link n → ℝ) :
    scatter (towerNet n hn) 8 (parityLink f) = parityLink (scatter (towerNet n hn) 8 f) := by
  funext ℓ
  obtain ⟨i, b, x⟩ := ℓ
  change scatter (towerNet n hn) 8 (parityLink f) (i, b, x) =
    scatter (towerNet n hn) 8 f (i, !b, -x)
  rw [tower_scatter_cell n hn (parityLink f) x (i, b),
      tower_scatter_cell n hn f (-x) (i, !b)]
  have hrev : ∀ c : Fin 4 × Bool,
      parityLink f ((towerNet n hn).rev (c.1, c.2, x)) =
        f ((towerNet n hn).rev (c.1, !c.2, -x)) := by
    intro c
    simp only [parityLink, towerNet, Bool.not_not, step_not]
    have hx : -(x + step n c.2 c.1) = -x + -step n c.2 c.1 := by abel
    rw [hx]
  rw [hrev (i, b)]
  congr 2
  refine Finset.sum_nbij' (fun c : Fin 4 × Bool => (c.1, !c.2))
      (fun c : Fin 4 × Bool => (c.1, !c.2)) ?_ ?_ ?_ ?_ ?_
  · intro c _; simp
  · intro c _; simp
  · intro c _; ext <;> simp
  · intro c _; ext <;> simp
  · intro c _; exact hrev c

/-- Conservation of parity autocorrelation on the tower's tick. -/
theorem noether_parity_autocorr (n : ℕ) [NeZero n] (hn : 2 ≤ n)
    (f : Link n → ℝ) (t : ℕ) :
    ∑ ℓ : Link n, ((scatter (towerNet n hn) 8)^[t] f) ℓ *
        parityLink ((scatter (towerNet n hn) 8)^[t] f) ℓ =
      ∑ ℓ : Link n, f ℓ * parityLink f ℓ :=
  tick_noether_conserved n hn parityLink (parityLink_commutes n hn) f f t

/-! ### Momentum-space orthogonality (`CombinedTick.Vs`) and CRY-705 no-go (`ComplexTick.R8_not_comm_Vs`) -/

/-- In momentum space, the 8×8 tick `Vs` (when `c_a² + s_a² = 1`) preserves dot products and
matrix elements of any commuting `Q : Matrix W8 W8 ℝ`. -/
theorem Vs_pow_noether {cx sx cy sy cz sz : ℝ}
    (hx : cx ^ 2 + sx ^ 2 = 1) (hy : cy ^ 2 + sy ^ 2 = 1) (hz : cz ^ 2 + sz ^ 2 = 1)
    (Q : Matrix W8 W8 ℝ)
    (hQ : Q * Vs cx sx cy sy cz sz = Vs cx sx cy sy cz sz * Q)
    (u v : W8 → ℝ) (t : ℕ) :
    ((Vs cx sx cy sy cz sz ^ t) *ᵥ u) ⬝ᵥ (Q *ᵥ ((Vs cx sx cy sy cz sz ^ t) *ᵥ v)) =
      u ⬝ᵥ (Q *ᵥ v) := by
  set V := Vs cx sx cy sy cz sz with hV
  have hVtV : Vᵀ * V = 1 := (Vs_orthogonal hx hy hz).2
  have hstep : ∀ x y : W8 → ℝ, (V *ᵥ x) ⬝ᵥ (V *ᵥ y) = x ⬝ᵥ y := by
    intro x y
    rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hVtV, Matrix.one_mulVec]
  have hpow : ∀ k (x y : W8 → ℝ), ((V ^ k) *ᵥ x) ⬝ᵥ ((V ^ k) *ᵥ y) = x ⬝ᵥ y := by
    intro k
    induction k with
    | zero => intro x y; simp
    | succ k ih =>
      intro x y
      rw [pow_succ, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ih, hstep]
  have hcomm_pow : Q * V ^ t = V ^ t * Q := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, hQ, ← Matrix.mul_assoc]
  rw [Matrix.mulVec_mulVec, hcomm_pow, ← Matrix.mulVec_mulVec, hpow t u (Q *ᵥ v)]

/-! ### Collecting theorem -/

/-- **Noether's theorem on the tower's tick (`CRY-093`):**
For the tower's own tick `W := scatter (towerNet n hn) 8` on link amounts `Link n → ℝ`,
any `t : ℕ`, any place shift `a : Place n`, and any initial state `f : Link n → ℝ`:
1. Translation autocorrelation `∑ ℓ, (W^[t] f) ℓ * translate a (W^[t] f) ℓ` is constant in `t`
   (from item 16 `tick_iterate_commutes_with_translations` and `tower_keeps_squares`).
2. Direct iterate form `∑ ℓ, (W^[t] f) ℓ * (W^[t] (translate a f)) ℓ` is constant in `t`.
3. Kernel-power form `∑ ℓ, ((K n hn ^ t) *ᵥ f) ℓ * translate a ((K n hn ^ t) *ᵥ f) ℓ` is constant.
4. Symmetric translation generator `symTranslate a` is conserved.
5. Total count `∑ ℓ, (W^[t] f) ℓ` is constant.
6. Sum of squares `∑ ℓ, ((W^[t] f) ℓ) ^ 2` is constant.
7. Parity autocorrelation `∑ ℓ, (W^[t] f) ℓ * parityLink (W^[t] f) ℓ` is constant.
8. Any linear observable `Q` commuting with `W` has constant expectation `∑ ℓ, f_t ℓ * Q f_t ℓ`.
9. CRY-705 no-go: no unit right-turn `R8` commutes with `Vs`, so there is no continuous `R8`
   internal rotation symmetry of the real tick. -/
theorem noether_on_the_tick (n : ℕ) [NeZero n] (hn : 2 ≤ n)
    (a : Place n) (f : Link n → ℝ) (t : ℕ) :
    (∑ ℓ : Link n, ((scatter (towerNet n hn) 8)^[t] f) ℓ *
        translate a ((scatter (towerNet n hn) 8)^[t] f) ℓ =
      ∑ ℓ : Link n, f ℓ * translate a f ℓ) ∧
    (∑ ℓ : Link n, ((scatter (towerNet n hn) 8)^[t] f) ℓ *
        ((scatter (towerNet n hn) 8)^[t] (translate a f)) ℓ =
      ∑ ℓ : Link n, f ℓ * translate a f ℓ) ∧
    (∑ ℓ : Link n, ((K n hn ^ t) *ᵥ f) ℓ * translate a ((K n hn ^ t) *ᵥ f) ℓ =
      ∑ ℓ : Link n, f ℓ * translate a f ℓ) ∧
    (∑ ℓ : Link n, ((scatter (towerNet n hn) 8)^[t] f) ℓ *
        symTranslate a ((scatter (towerNet n hn) 8)^[t] f) ℓ =
      ∑ ℓ : Link n, f ℓ * symTranslate a f ℓ) ∧
    (∑ ℓ : Link n, ((scatter (towerNet n hn) 8)^[t] f) ℓ = ∑ ℓ : Link n, f ℓ) ∧
    (∑ ℓ : Link n, (((scatter (towerNet n hn) 8)^[t] f) ℓ) ^ 2 = ∑ ℓ : Link n, (f ℓ) ^ 2) ∧
    (∑ ℓ : Link n, ((scatter (towerNet n hn) 8)^[t] f) ℓ *
        parityLink ((scatter (towerNet n hn) 8)^[t] f) ℓ =
      ∑ ℓ : Link n, f ℓ * parityLink f ℓ) ∧
    (∀ Q : (Link n → ℝ) →ₗ[ℝ] (Link n → ℝ),
      (∀ h, scatter (towerNet n hn) 8 (Q h) = Q (scatter (towerNet n hn) 8 h)) →
      ∑ ℓ : Link n, ((scatter (towerNet n hn) 8)^[t] f) ℓ *
        Q ((scatter (towerNet n hn) 8)^[t] f) ℓ = ∑ ℓ : Link n, f ℓ * Q f ℓ) ∧
    (∀ rx ry rz cx sx cy sy cz sz : ℝ,
      rx ^ 2 + ry ^ 2 + rz ^ 2 = 1 →
      cx ^ 2 + sx ^ 2 = 1 → cy ^ 2 + sy ^ 2 = 1 → cz ^ 2 + sz ^ 2 = 1 →
      ¬ Commute (R8 rx ry rz) (Vs cx sx cy sy cz sz)) := by
  obtain ⟨h1, h2, h3, h4, _⟩ := noether_translation_autocorr n hn a f f t
  refine ⟨h1, h2, h3, h4, (noether_total_count n hn f t).1,
    (tick_conserved_totals n hn a f t).2.2.2.1,
    noether_parity_autocorr n hn f t,
    fun Q hQ => tick_noether_linear n hn Q hQ f f t,
    fun rx ry rz cx sx cy sy cz sz hr hx hy hz =>
      R8_not_comm_Vs rx ry rz cx sx cy sy cz sz hr hx hy hz⟩

end Physics.SpaceTime.NoetherOnTheTick

#print axioms Physics.SpaceTime.NoetherOnTheTick.noether_on_the_tick
