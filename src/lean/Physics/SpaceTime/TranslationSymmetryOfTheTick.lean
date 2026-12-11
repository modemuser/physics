import Mathlib
import Physics.SpaceTime.RuleInTimeOnLinks
import Physics.SpaceTime.SumOverPathsOnLinks
import Physics.SpaceTime.ChainOnTheBox
import Physics.SpaceTime.CombinedTick

/-!
# Translation symmetry of the model's tick

**Records:** CRY-756
**Shows:**
- `shiftLink a ℓ` shifts the place coordinate of a link `ℓ : Link n` by `a : Place n`, and `translate a f ℓ := f (ℓ.1, ℓ.2.1, ℓ.2.2 - a)` is the box translation `T_a` on link states `Link n → ℝ`.
- `tick_commutes_with_translations` (collecting theorem): the model's one-tick map `scatter (chain Net n hn) 8` commutes with every box translation `translate a`: `scatter (chain Net n hn) 8 (translate a f) = translate a (scatter (chain Net n hn) 8 f)`.
- `tick_iterate_commutes_with_translations`: the `t`-tick iterate `(scatter (chain Net n hn) 8)^[t]` commutes with `translate a`.
- `kernel_shiftLink_invariant`, `kernel_commutes_with_translations`, `kernel_pow_commutes_with_translations`: the kernel `SumOverPathsOnLinks.K n hn` is translation-invariant (`K (shiftLink a ℓ) (shiftLink a ℓ') = K ℓ ℓ'`) and commutes with `translate a` at one tick and `t` ticks.
- `chain reversal and hands`: packages `Rule In Time On Links.chain runs backwards` (`turn ∘ scatter ∘ turn ∘ scatter = id`), `turn_commutes_with_translations`, and `CombinedTick.reversal_Vs_one` (`S8 * Vs c (-s) * S8 * Vs c s = 1`).
**Does not show:**
- The Noether conservation law for translation generators (`∑ ℓ, f_t ℓ * translate a f_t ℓ = const`, which uses `tick_commutes_with_translations` and orthogonality; that is the companion item `NoetherOnTheTick`).
- Continuous translation symmetries (the box is discrete `Fin 4 → ZMod n`, `n` finite); internal continuous rotation symmetries (`ComplexTick.R8_not_comm_Vs` is a no-go, CRY-705).
- Completeness of `boxWave` eigenvectors for the full 8-band link step.
- No extra hypotheses beyond `n : ℕ`, `[NeZero n]`, `hn : 2 ≤ n` (from `chain Net`), `a : Place n`, and `f : Link n → ℝ`.
**Rests on:** none (mathematics only)
-/

namespace Physics.SpaceTime.TranslationSymmetryOfTheTick

open Finset Matrix Physics.Util.FiniteNet
open Physics.SpaceTime.RuleInTimeOnLinks Physics.SpaceTime.SumOverPathsOnLinks
open Physics.SpaceTime.ChainOnTheBox Physics.SpaceTime.DispersionFromRule
open Physics.SpaceTime.CombinedTick

set_option linter.unusedSectionVars false

/-! ### Box translations on links and link states -/

/-- Shift the place of a directed link `ℓ : Link n` by `a : Place n`. -/
def shiftLink {n : ℕ} (a : Place n) (ℓ : Link n) : Link n :=
  (ℓ.1, ℓ.2.1, ℓ.2.2 + a)

/-- Box translation `T_a` acting on link amounts: `(translate a f) ℓ = f (ℓ shifted by -a)`. -/
def translate {n : ℕ} (a : Place n) (f : Link n → ℝ) : Link n → ℝ :=
  fun ℓ => f (ℓ.1, ℓ.2.1, ℓ.2.2 - a)

@[simp]
lemma shiftLink_zero {n : ℕ} (ℓ : Link n) : shiftLink (0 : Place n) ℓ = ℓ := by
  obtain ⟨i, b, x⟩ := ℓ
  simp [shiftLink]

lemma shiftLink_add {n : ℕ} (a b : Place n) (ℓ : Link n) :
    shiftLink a (shiftLink b ℓ) = shiftLink (a + b) ℓ := by
  obtain ⟨i, c, x⟩ := ℓ
  simp [shiftLink, add_assoc, add_comm a b]

lemma shiftLink_sub_add {n : ℕ} (a : Place n) (ℓ : Link n) :
    shiftLink a (shiftLink (-a) ℓ) = ℓ := by
  obtain ⟨i, b, x⟩ := ℓ
  simp [shiftLink]

lemma translate_neg_apply {n : ℕ} (a : Place n) (f : Link n → ℝ) (ℓ : Link n) :
    translate (-a) f ℓ = f (shiftLink a ℓ) := by
  simp [translate, shiftLink, sub_neg_eq_add]

@[simp]
lemma translate_zero {n : ℕ} (f : Link n → ℝ) : translate (0 : Place n) f = f := by
  funext ℓ
  obtain ⟨i, b, x⟩ := ℓ
  simp [translate]

lemma translate_add {n : ℕ} (a b : Place n) (f : Link n → ℝ) :
    translate a (translate b f) = translate (a + b) f := by
  funext ℓ
  obtain ⟨i, c, x⟩ := ℓ
  simp [translate, sub_sub, add_comm a b]

lemma translate_add_fn {n : ℕ} (a : Place n) (f g : Link n → ℝ) :
    translate a (f + g) = translate a f + translate a g := by
  rfl

lemma translate_smul {n : ℕ} (a : Place n) (c : ℝ) (f : Link n → ℝ) :
    translate a (c • f) = c • translate a f := by
  rfl

theorem translate_bijective {n : ℕ} (a : Place n) :
    Function.Bijective (translate a : (Link n → ℝ) → Link n → ℝ) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨translate (-a), ?_, ?_⟩
  · intro f; rw [translate_add, neg_add_cancel, translate_zero]
  · intro f; rw [translate_add, add_neg_cancel, translate_zero]

/-! ### Equivariance of `towerNet` under place shifts -/

lemma towerNet_src_shiftLink (n : ℕ) [NeZero n] (hn : 2 ≤ n) (a : Place n) (ℓ : Link n) :
    (towerNet n hn).src (shiftLink a ℓ) = (towerNet n hn).src ℓ + a :=
  rfl

lemma towerNet_dst_shiftLink (n : ℕ) [NeZero n] (hn : 2 ≤ n) (a : Place n) (ℓ : Link n) :
    (towerNet n hn).dst (shiftLink a ℓ) = (towerNet n hn).dst ℓ + a := by
  obtain ⟨i, b, x⟩ := ℓ
  simp [towerNet, shiftLink, add_assoc, add_comm a]

lemma towerNet_rev_shiftLink (n : ℕ) [NeZero n] (hn : 2 ≤ n) (a : Place n) (ℓ : Link n) :
    (towerNet n hn).rev (shiftLink a ℓ) = shiftLink a ((towerNet n hn).rev ℓ) := by
  obtain ⟨i, b, x⟩ := ℓ
  simp [towerNet, shiftLink, add_assoc, add_comm a]

lemma towerNet_p_translate (n : ℕ) [NeZero n] (hn : 2 ≤ n)
    (a : Place n) (f : Link n → ℝ) (v : Place n) :
    (towerNet n hn).p (translate a f) v = (towerNet n hn).p f (v - a) := by
  unfold Net.p
  refine Finset.sum_nbij' (fun ℓ => (ℓ.1, ℓ.2.1, ℓ.2.2 - a)) (shiftLink a)
    ?_ ?_ ?_ ?_ ?_
  · intro ℓ hℓ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hℓ ⊢
    obtain ⟨i, b, x⟩ := ℓ
    have hdst : x + step n b i = v := hℓ
    simp only [towerNet] at hdst ⊢
    rw [← hdst]
    abel
  · intro ℓ hℓ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hℓ ⊢
    obtain ⟨i, b, x⟩ := ℓ
    have hdst : x + step n b i = v - a := hℓ
    simp only [towerNet, shiftLink] at hdst ⊢
    rw [add_right_comm, hdst, sub_add_cancel]
  · intro ℓ _
    obtain ⟨i, b, x⟩ := ℓ
    simp [shiftLink]
  · intro ℓ _
    obtain ⟨i, b, x⟩ := ℓ
    simp [shiftLink]
  · intro ℓ _
    rfl

/-! ### Commutation with `scatter`, iterates, and `turn` -/

private lemma tick_commutes_aux (n : ℕ) [NeZero n] (hn : 2 ≤ n)
    (a : Place n) (f : Link n → ℝ) :
    scatter (towerNet n hn) 8 (translate a f) = translate a (scatter (towerNet n hn) 8 f) := by
  funext ℓ
  obtain ⟨i, b, x⟩ := ℓ
  change scatter (towerNet n hn) 8 (translate a f) (i, b, x) =
    scatter (towerNet n hn) 8 f (i, b, x - a)
  rw [tower_scatter_cell n hn (translate a f) x (i, b),
      tower_scatter_cell n hn f (x - a) (i, b)]
  have hrev : ∀ c : Fin 4 × Bool,
      translate a f ((towerNet n hn).rev (c.1, c.2, x)) =
        f ((towerNet n hn).rev (c.1, c.2, x - a)) := by
    intro c
    simp only [translate, towerNet]
    rw [add_sub_right_comm]
  rw [hrev (i, b)]
  congr 2
  exact Finset.sum_congr rfl (fun c _ => hrev c)

/-- The `t`-tick iterate of the tower's scatter commutes with every box translation. -/
theorem tick_iterate_commutes_with_translations (n : ℕ) [NeZero n] (hn : 2 ≤ n)
    (a : Place n) (f : Link n → ℝ) (t : ℕ) :
    (scatter (towerNet n hn) 8)^[t] (translate a f) =
      translate a ((scatter (towerNet n hn) 8)^[t] f) := by
  induction t generalizing f with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
        tick_commutes_aux n hn a f, ih]

/-- Link reversal `turn (towerNet n hn)` commutes with every box translation. -/
theorem turn_commutes_with_translations (n : ℕ) [NeZero n] (hn : 2 ≤ n)
    (a : Place n) (f : Link n → ℝ) :
    turn (towerNet n hn) (translate a f) = translate a (turn (towerNet n hn) f) := by
  funext ℓ
  obtain ⟨i, b, x⟩ := ℓ
  simp [turn, translate, towerNet, add_sub_right_comm]

/-! ### Kernel `SumOverPathsOnLinks.K` translation invariance and commutation -/

/-- The one-tick kernel `K n hn` is invariant under simultaneous shift of both links by `a`. -/
theorem kernel_shiftLink_invariant (n : ℕ) [NeZero n] (hn : 2 ≤ n)
    (a : Place n) (ℓ ℓ' : Link n) :
    K n hn (shiftLink a ℓ) (shiftLink a ℓ') = K n hn ℓ ℓ' := by
  simp only [K, Matrix.of_apply, towerNet_dst_shiftLink, towerNet_src_shiftLink,
    towerNet_rev_shiftLink]
  have h1 : (towerNet n hn).dst ℓ' + a = (towerNet n hn).src ℓ + a ↔
      (towerNet n hn).dst ℓ' = (towerNet n hn).src ℓ :=
    add_left_inj a
  have h2 : shiftLink a ℓ' = shiftLink a ((towerNet n hn).rev ℓ) ↔
      ℓ' = (towerNet n hn).rev ℓ := by
    constructor
    · intro h
      have := congrArg (shiftLink (-a)) h
      simpa [shiftLink] using this
    · intro h; rw [h]
  simp [h1, h2]

/-- The one-tick kernel `K n hn` commutes with `translate a`. -/
theorem kernel_commutes_with_translations (n : ℕ) [NeZero n] (hn : 2 ≤ n)
    (a : Place n) (f : Link n → ℝ) :
    K n hn *ᵥ (translate a f) = translate a (K n hn *ᵥ f) := by
  rw [← tower_scatter_eq_kernel, ← tower_scatter_eq_kernel]
  exact tick_commutes_aux n hn a f

/-- The `t`-tick kernel power `K n hn ^ t` commutes with `translate a`. -/
theorem kernel_pow_commutes_with_translations (n : ℕ) [NeZero n] (hn : 2 ≤ n)
    (a : Place n) (f : Link n → ℝ) (t : ℕ) :
    (K n hn ^ t) *ᵥ (translate a f) = translate a ((K n hn ^ t) *ᵥ f) := by
  rw [← tower_iterate_eq_pow, ← tower_iterate_eq_pow]
  exact tick_iterate_commutes_with_translations n hn a f t

/-! ### Reversal-and-hands symmetries and conserved totals -/

/-- Reversal-and-hands symmetries of the tower's tick: link reversal commutes with box
translations and undoes two-step scattering (`tower_runs_backwards`), while in momentum space
`S8` reverses `Vs` with flipped momenta (`reversal_Vs_one`). -/
theorem tower_reversal_and_hands (n : ℕ) [NeZero n] (hn : 2 ≤ n)
    (a : Place n) (f : Link n → ℝ)
    (cx sx cy sy cz sz : ℝ)
    (hx : cx ^ 2 + sx ^ 2 = 1) (hy : cy ^ 2 + sy ^ 2 = 1) (hz : cz ^ 2 + sz ^ 2 = 1) :
    turn (towerNet n hn) (translate a f) = translate a (turn (towerNet n hn) f) ∧
    turn (towerNet n hn) (scatter (towerNet n hn) 8 (turn (towerNet n hn)
      (scatter (towerNet n hn) 8 f))) = f ∧
    S8 * Vs cx (-sx) cy (-sy) cz (-sz) * S8 * Vs cx sx cy sy cz sz = 1 :=
  ⟨turn_commutes_with_translations n hn a f,
   tower_runs_backwards n hn f,
   reversal_Vs_one hx hy hz⟩

lemma sum_translate (n : ℕ) [NeZero n] (a : Place n) (g : Link n → ℝ) :
    ∑ ℓ : Link n, translate a g ℓ = ∑ ℓ : Link n, g ℓ := by
  refine Finset.sum_nbij' (fun ℓ => (ℓ.1, ℓ.2.1, ℓ.2.2 - a)) (shiftLink a)
    ?_ ?_ ?_ ?_ ?_
  · intro ℓ _; simp
  · intro ℓ _; simp
  · intro ℓ _; obtain ⟨i, b, x⟩ := ℓ; simp [shiftLink]
  · intro ℓ _; obtain ⟨i, b, x⟩ := ℓ; simp [shiftLink]
  · intro ℓ _; rfl

/-- Conserved totals and squares on the box: preserved by one tick (`tower_keeps_total`,
`tower_keeps_squares`), by `t` ticks, and by every box translation `translate a`. -/
theorem tick_conserved_totals (n : ℕ) [NeZero n] (hn : 2 ≤ n)
    (a : Place n) (f : Link n → ℝ) (t : ℕ) :
    ∑ ℓ, scatter (towerNet n hn) 8 f ℓ = ∑ ℓ, f ℓ ∧
    ∑ ℓ, (scatter (towerNet n hn) 8 f ℓ) ^ 2 = ∑ ℓ, (f ℓ) ^ 2 ∧
    ∑ ℓ, ((scatter (towerNet n hn) 8)^[t] f) ℓ = ∑ ℓ, f ℓ ∧
    ∑ ℓ, (((scatter (towerNet n hn) 8)^[t] f) ℓ) ^ 2 = ∑ ℓ, (f ℓ) ^ 2 ∧
    ∑ ℓ, translate a f ℓ = ∑ ℓ, f ℓ ∧
    ∑ ℓ, (translate a f ℓ) ^ 2 = ∑ ℓ, (f ℓ) ^ 2 ∧
    Function.Bijective (scatter (towerNet n hn) 8) := by
  have ht : ∀ k, ∑ ℓ, ((scatter (towerNet n hn) 8)^[k] f) ℓ = ∑ ℓ, f ℓ ∧
      ∑ ℓ, (((scatter (towerNet n hn) 8)^[k] f) ℓ) ^ 2 = ∑ ℓ, (f ℓ) ^ 2 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨(tower_keeps_total n hn _).trans ih.1, (tower_keeps_squares n hn _).trans ih.2⟩
  refine ⟨tower_keeps_total n hn f, tower_keeps_squares n hn f, (ht t).1, (ht t).2,
    sum_translate n a f, ?_, tower_bijective n hn⟩
  simpa [translate] using sum_translate n a (fun ℓ => (f ℓ) ^ 2)

/-! ### Translation eigenvalues of `ChainOnTheBox.boxWave` -/

/-- Complexified plane wave on the periodic box (`(boxPlaneWave n m φ v).re = boxWave n m φ v`). -/
noncomputable def boxPlaneWave (n : ℕ) [NeZero n] (m : Fin 4 → ℤ) (φ : ℝ) (v : Place n) : ℂ :=
  Complex.exp (Complex.I * (arg (Pm n m) φ (fun i => ((v i).val : ℤ)) : ℂ))

theorem boxPlaneWave_re (n : ℕ) [NeZero n] (m : Fin 4 → ℤ) (φ : ℝ) (v : Place n) :
    (boxPlaneWave n m φ v).re = boxWave n m φ v := by
  unfold boxPlaneWave boxWave cw
  rw [mul_comm Complex.I _, Complex.exp_mul_I]
  simp [← Complex.ofReal_cos]

private lemma arg_box_sub (n : ℕ) [NeZero n] (m : Fin 4 → ℤ) (φ : ℝ) (v a : Place n) :
    ∃ k : Fin 4 → ℤ,
      arg (Pm n m) φ (fun i => (((v - a) i).val : ℤ)) =
        arg (Pm n m) φ (fun i => ((v i).val : ℤ)) -
          ∑ i : Fin 4, Pm n m i * ((a i).val : ℝ) +
            ((∑ i : Fin 4, m i * k i : ℤ) : ℝ) * (2 * Real.pi) := by
  have hk : ∀ i : Fin 4,
      ∃ k : ℤ, (((v - a) i).val : ℤ) - (((v i).val : ℤ) - ((a i).val : ℤ)) = n * k := by
    intro i
    apply (ZMod.intCast_eq_intCast_iff_dvd_sub
      (((v i).val : ℤ) - ((a i).val : ℤ)) (((v - a) i).val : ℤ) n).1
    simp
  choose k hk using hk
  refine ⟨k, ?_⟩
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have hterm : ∀ i : Fin 4,
      Pm n m i * (((v - a) i).val : ℝ) =
        Pm n m i * ((v i).val : ℝ) - Pm n m i * ((a i).val : ℝ) +
          ((m i * k i : ℤ) : ℝ) * (2 * Real.pi) := by
    intro i
    have hiZ : (((v - a) i).val : ℤ) = ((v i).val : ℤ) - ((a i).val : ℤ) + (n : ℤ) * k i := by
      linarith [hk i]
    have hi : (((v - a) i).val : ℝ) = ((v i).val : ℝ) - ((a i).val : ℝ) + (n : ℝ) * (k i : ℝ) := by
      have h1 : (((((v - a) i).val : ℤ) : ℝ)) =
          ((((v i).val : ℤ) - ((a i).val : ℤ) + (n : ℤ) * k i : ℤ) : ℝ) := by
        exact_mod_cast hiZ
      push_cast at h1
      exact h1
    unfold Pm
    rw [hi]
    push_cast
    field_simp
  unfold arg
  push_cast
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  push_cast
  rw [Finset.sum_mul]
  ring

/-- Translating `boxWave n m φ` by `-a` shifts its phase by `-∑ i, Pm n m i * (a i).val`. -/
theorem boxWave_translate (n : ℕ) [NeZero n] (m : Fin 4 → ℤ) (φ : ℝ) (v a : Place n) :
    boxWave n m φ (v - a) =
      boxWave n m (φ - ∑ i : Fin 4, Pm n m i * ((a i).val : ℝ)) v := by
  obtain ⟨k, harg⟩ := arg_box_sub n m φ v a
  unfold boxWave cw
  have hsub : arg (Pm n m) (φ - ∑ i : Fin 4, Pm n m i * ((a i).val : ℝ))
      (fun i => ((v i).val : ℤ)) =
      arg (Pm n m) φ (fun i => ((v i).val : ℤ)) -
        ∑ i : Fin 4, Pm n m i * ((a i).val : ℝ) := by
    unfold arg; ring
  rw [harg, hsub, Real.cos_add_int_mul_two_pi]

/-- Real translation formula for `boxWave`: linear combination of `boxWave` and `sw` with
eigenvalue coefficients `cos(P·a)` and `sin(P·a)`. -/
theorem boxWave_translate_real_eig (n : ℕ) [NeZero n] (m : Fin 4 → ℤ) (φ : ℝ) (v a : Place n) :
    boxWave n m φ (v - a) =
      Real.cos (∑ i : Fin 4, Pm n m i * ((a i).val : ℝ)) * boxWave n m φ v +
        Real.sin (∑ i : Fin 4, Pm n m i * ((a i).val : ℝ)) *
          sw (Pm n m) φ (fun i => ((v i).val : ℤ)) := by
  rw [boxWave_translate]
  unfold boxWave cw sw
  have hsub : arg (Pm n m) (φ - ∑ i : Fin 4, Pm n m i * ((a i).val : ℝ))
      (fun i => ((v i).val : ℤ)) =
      arg (Pm n m) φ (fun i => ((v i).val : ℤ)) -
        ∑ i : Fin 4, Pm n m i * ((a i).val : ℝ) := by
    unfold arg; ring
  rw [hsub, Real.cos_sub]
  ring

/-- Every complexified box wave `boxPlaneWave n m φ` is an eigenfunction of box translation
`v ↦ v - a` with eigenvalue `exp (-I * ∑ i, Pm n m i * (a i).val)`. -/
theorem boxPlaneWave_translate_eigenvalue (n : ℕ) [NeZero n] (m : Fin 4 → ℤ) (φ : ℝ)
    (v a : Place n) :
    boxPlaneWave n m φ (v - a) =
      Complex.exp (-Complex.I * (∑ i : Fin 4, Pm n m i * ((a i).val : ℝ) : ℝ)) *
        boxPlaneWave n m φ v := by
  obtain ⟨k, harg⟩ := arg_box_sub n m φ v a
  unfold boxPlaneWave
  rw [harg]
  have hmul : Complex.I * ((arg (Pm n m) φ (fun i => ((v i).val : ℤ)) -
      ∑ i : Fin 4, Pm n m i * ((a i).val : ℝ) +
        ((∑ i : Fin 4, m i * k i : ℤ) : ℝ) * (2 * Real.pi) : ℝ) : ℂ) =
      (-Complex.I * (∑ i : Fin 4, Pm n m i * ((a i).val : ℝ) : ℝ)) +
        (Complex.I * (arg (Pm n m) φ (fun i => ((v i).val : ℤ)) : ℝ)) +
        ((∑ i : Fin 4, m i * k i : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [hmul, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Along a single link direction `ei n j` (for `n ≥ 2`), `boxPlaneWave` has translation
eigenvalue `exp (-I * Pm n m j)`. -/
theorem boxPlaneWave_ei_eigenvalue (n : ℕ) [NeZero n] (hn : 2 ≤ n) (m : Fin 4 → ℤ)
    (φ : ℝ) (v : Place n) (j : Fin 4) :
    boxPlaneWave n m φ (v - ei n j) =
      Complex.exp (-Complex.I * (Pm n m j : ℝ)) * boxPlaneWave n m φ v := by
  rw [boxPlaneWave_translate_eigenvalue]
  have hval : ∀ i : Fin 4, (ei n j i).val = if i = j then 1 else 0 := by
    intro i
    by_cases hij : i = j
    · subst hij
      have hn1 : n ≠ 1 := by omega
      simp [ei, ZMod.val_one'' hn1]
    · simp [ei, hij]
  congr 2
  simp only [hval]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij; simp [hij]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- **Collecting theorem:** The tower's one-tick map `scatter (towerNet n hn) 8` commutes with
every box translation `translate a`. -/
theorem tick_commutes_with_translations (n : ℕ) [NeZero n] (hn : 2 ≤ n)
    (a : Place n) (f : Link n → ℝ) :
    scatter (towerNet n hn) 8 (translate a f) = translate a (scatter (towerNet n hn) 8 f) :=
  tick_commutes_aux n hn a f

end Physics.SpaceTime.TranslationSymmetryOfTheTick

#print axioms Physics.SpaceTime.TranslationSymmetryOfTheTick.tick_commutes_with_translations
