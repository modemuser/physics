import Mathlib
import TopDown.Body.MassOnNet

/-!
# The only rule that treats the links alike and keeps squares (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOD-017
**Shows:**
- `alike_iff`: a table `M` that does not change when the links are renamed by any permutation (`M (σ i) (σ j) = M i j`) is exactly `x·1 + y·J`, `J` the table of all ones. (Any `q`, also 1.)
- `mix_keeps_iff`: for at least two links, `x·1 + y·J` keeps the sum of squares for all amounts if and only if `‖x‖ = 1` and `‖x + q·y‖ = 1`, `q` the number of links.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Body.SymmetricMix

open Complex Matrix

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The table `x·1 + y·J`, `J` all ones. -/
def mixM (x y : ℂ) : Matrix κ κ ℂ := Matrix.of fun i j => (if i = j then x else 0) + y

/-- What a table does not change when the links are renamed by any permutation. -/
def Alike (M : Matrix κ κ ℂ) : Prop := ∀ (σ : Equiv.Perm κ) i j, M (σ i) (σ j) = M i j

/-- The table keeps the sum of squares for all amounts. -/
def Keeps (M : Matrix κ κ ℂ) : Prop :=
  ∀ f : κ → ℂ, ∑ e, normSq (M.mulVec f e) = ∑ e, normSq (f e)

theorem mixM_mulVec (x y : ℂ) (f : κ → ℂ) (e : κ) :
    (mixM x y).mulVec f e = x * f e + y * ∑ e, f e := by
  simp [mixM, Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib, Finset.mul_sum,
    mul_comm]

/-- **Alike in the links is exactly `x·1 + y·J`.** -/
theorem alike_iff (M : Matrix κ κ ℂ) : Alike M ↔ ∃ x y : ℂ, M = mixM x y := by
  constructor
  · intro h
    by_cases hne : Nonempty κ
    · obtain ⟨a⟩ := hne
      have hd : ∀ i, M i i = M a a := by
        intro i
        have := h (Equiv.swap a i) a a
        rw [Equiv.swap_apply_left] at this
        exact this
      by_cases h2 : ∃ b, b ≠ a
      · obtain ⟨b, hb⟩ := h2
        have ho : ∀ i j, i ≠ j → M i j = M a b := by
          intro i j hij
          have hb' : (Equiv.swap a i) b ≠ i := by
            intro h'
            have := (Equiv.swap a i).injective (h'.trans (Equiv.swap_apply_left a i).symm)
            exact hb this
          set σ := (Equiv.swap ((Equiv.swap a i) b) j) * (Equiv.swap a i) with hσ
          have h1 : σ a = i := by
            simp only [hσ, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
            exact Equiv.swap_apply_of_ne_of_ne hb'.symm hij
          have h3 : σ b = j := by
            simp only [hσ, Equiv.Perm.mul_apply]
            exact Equiv.swap_apply_left _ _
          have := h σ a b
          rw [h1, h3] at this
          exact this
        refine ⟨M a a - M a b, M a b, ?_⟩
        ext i j
        by_cases hij : i = j
        · subst hij; simp [mixM, hd]
        · simp [mixM, hij, ho i j hij]
      · push Not at h2
        refine ⟨M a a, 0, ?_⟩
        ext i j
        have : i = j := (h2 i).trans (h2 j).symm
        subst this
        simp [mixM, hd]
    · refine ⟨0, 0, ?_⟩
      ext i
      exact absurd ⟨i⟩ hne
  · rintro ⟨x, y, rfl⟩ σ i j
    simp [mixM]

omit [DecidableEq κ] in
/-- The sum of squares after `x·1 + y·J`, in terms of the sums before. -/
theorem sum_normSq_mix (x y : ℂ) (f : κ → ℂ) :
    ∑ e, normSq (x * f e + y * ∑ e, f e) =
      normSq x * ∑ e, normSq (f e) +
        ((Fintype.card κ : ℝ) * normSq y + 2 * (x * (starRingEnd ℂ) y).re) *
          normSq (∑ e, f e) := by
  set S := ∑ e, f e with hS
  have h1 : ∀ e, normSq (x * f e + y * S) =
      normSq x * normSq (f e) + normSq y * normSq S +
        2 * (x * (starRingEnd ℂ) y * (f e * (starRingEnd ℂ) S)).re := by
    intro e
    rw [normSq_add, normSq_mul, normSq_mul, map_mul]
    congr 2
    ring_nf
  simp only [h1]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← re_sum, ← Finset.mul_sum,
    ← Finset.sum_mul, ← hS]
  have : S * (starRingEnd ℂ) S = (normSq S : ℂ) := mul_conj S
  rw [this, re_mul_ofReal]
  ring

/-- **Keeping squares, in x and y.** For two or more links. -/
theorem mix_keeps_iff (x y : ℂ) {a b : κ} (hab : a ≠ b) :
    Keeps (mixM (κ := κ) x y) ↔ ‖x‖ = 1 ∧ ‖x + (Fintype.card κ : ℂ) * y‖ = 1 := by
  have : Nonempty κ := ⟨a⟩
  set q : ℝ := (Fintype.card κ : ℝ) with hq
  have hq0 : q ≠ 0 := by
    rw [hq]; exact_mod_cast Fintype.card_ne_zero
  have key : normSq (x + (Fintype.card κ : ℂ) * y) =
      normSq x + q * (q * normSq y + 2 * (x * (starRingEnd ℂ) y).re) := by
    have : (Fintype.card κ : ℂ) = ((q : ℝ) : ℂ) := by simp [hq]
    rw [this, normSq_add, normSq_mul, normSq_ofReal, map_mul, conj_ofReal]
    have h2 : (x * (↑q * (starRingEnd ℂ) y)).re = q * (x * (starRingEnd ℂ) y).re := by
      rw [mul_left_comm, re_ofReal_mul]
    rw [h2]; ring
  have hn : ∀ z : ℂ, normSq z = 1 ↔ ‖z‖ = 1 := by
    intro z
    rw [normSq_eq_norm_sq]
    constructor
    · intro h; nlinarith [norm_nonneg z]
    · intro h; rw [h]; norm_num
  constructor
  · intro hk
    have e1 := hk ((Pi.single a (1:ℂ) : κ → ℂ) + (Pi.single b (-1:ℂ) : κ → ℂ))
    have e2 := hk (Pi.single a (1:ℂ) : κ → ℂ)
    simp only [mixM_mulVec, sum_normSq_mix] at e1 e2
    have s1 : ∑ e, ((Pi.single a (1:ℂ) : κ → ℂ) + (Pi.single b (-1:ℂ) : κ → ℂ)) e = 0 := by
      simp [Finset.sum_add_distrib, Finset.sum_pi_single']
    have n1 : ∑ e, normSq (((Pi.single a (1:ℂ) : κ → ℂ) + (Pi.single b (-1:ℂ) : κ → ℂ)) e) = 2 := by
      have : ∀ e, normSq (((Pi.single a (1:ℂ) : κ → ℂ) + (Pi.single b (-1:ℂ) : κ → ℂ)) e) =
          (if e = a then 1 else 0) + (if e = b then 1 else 0) := by
        intro e
        by_cases ha : e = a
        · subst ha; simp [hab]
        · by_cases hb : e = b
          · subst hb; simp [ha]
          · simp [ha, hb]
      simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      norm_num
    have s2 : ∑ e, (Pi.single a (1:ℂ) : κ → ℂ) e = 1 := by simp
    have n2 : ∑ e, normSq ((Pi.single a (1:ℂ) : κ → ℂ) e) = 1 := by
      have : ∀ e, normSq ((Pi.single a (1:ℂ) : κ → ℂ) e) = if e = a then 1 else 0 := by
        intro e
        by_cases ha : e = a
        · subst ha; simp
        · simp [ha]
      simp [this]
    rw [s1, n1] at e1
    rw [s2, n2] at e2
    simp only [normSq_zero, mul_zero, add_zero] at e1
    have hx : normSq x = 1 := by linarith
    have hc : q * normSq y + 2 * (x * (starRingEnd ℂ) y).re = 0 := by
      simp only [normSq_one, mul_one] at e2
      linarith
    refine ⟨(hn x).1 hx, (hn _).1 ?_⟩
    rw [key, hx, hc]; ring
  · rintro ⟨h1, h2⟩ f
    have hx := (hn x).2 h1
    have hw := (hn _).2 h2
    rw [key, hx] at hw
    have hc : q * normSq y + 2 * (x * (starRingEnd ℂ) y).re = 0 := by
      have : q * (q * normSq y + 2 * (x * (starRingEnd ℂ) y).re) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hq0
      · exact h
    simp only [mixM_mulVec]
    rw [sum_normSq_mix, hx, hc]; ring

/-- **Alike in the links and keeping squares: exactly `x·1 + y·J` with two sizes one.** -/
theorem alike_keeps_iff (M : Matrix κ κ ℂ) {a b : κ} (hab : a ≠ b) :
    (Alike M ∧ Keeps M) ↔
      ∃ x y : ℂ, M = mixM x y ∧ ‖x‖ = 1 ∧ ‖x + (Fintype.card κ : ℂ) * y‖ = 1 := by
  constructor
  · rintro ⟨hA, hK⟩
    obtain ⟨x, y, rfl⟩ := (alike_iff M).1 hA
    exact ⟨x, y, rfl, (mix_keeps_iff x y hab).1 hK⟩
  · rintro ⟨x, y, rfl, h1, h2⟩
    exact ⟨(alike_iff _).2 ⟨x, y, rfl⟩, (mix_keeps_iff x y hab).2 ⟨h1, h2⟩⟩

/-- **Every pair of sizes one occurs.** -/
theorem exists_alike_keeps {a b : κ} (hab : a ≠ b) (u w : ℂ) (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) :
    ∃ y : ℂ, Alike (mixM (κ := κ) u y) ∧ Keeps (mixM (κ := κ) u y) ∧ u + (Fintype.card κ : ℂ) * y = w := by
  have : Nonempty κ := ⟨a⟩
  have hq : (Fintype.card κ : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have e : u + (Fintype.card κ : ℂ) * ((w - u) / Fintype.card κ) = w := by field_simp; ring
  refine ⟨(w - u) / Fintype.card κ, (alike_iff (mixM (κ := κ) u ((w - u) / Fintype.card κ))).2 ⟨_, _, rfl⟩, ?_, e⟩
  refine (mix_keeps_iff _ _ hab).2 ⟨hu, ?_⟩
  rw [e]; exact hw

/-- **Two numbers of size one are a common phase times the turned rule's two.** -/
theorem family_is_turned (u w : ℂ) (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) :
    ∃ φ θ : ℝ, u = exp (φ * I) * (-exp (θ * I)) ∧ w = exp (φ * I) * exp (-(θ : ℂ) * I) := by
  have eu : u = exp ((arg u : ℝ) * I) := by
    have := norm_mul_exp_arg_mul_I u
    rw [hu, ofReal_one, one_mul] at this; exact this.symm
  have ew : w = exp ((arg w : ℝ) * I) := by
    have := norm_mul_exp_arg_mul_I w
    rw [hw, ofReal_one, one_mul] at this; exact this.symm
  refine ⟨(arg u + arg w - Real.pi) / 2, (arg u - arg w - Real.pi) / 2, ?_, ?_⟩
  · conv_lhs => rw [eu]
    have hn : ∀ t : ℂ, -cexp t = cexp (t + Real.pi * I) := by
      intro t; rw [Complex.exp_add, Complex.exp_pi_mul_I]; ring
    rw [hn, ← Complex.exp_add]
    congr 1
    push_cast; ring
  · conv_lhs => rw [ew]
    rw [← Complex.exp_add]
    congr 1
    push_cast; ring

/-- `MassOnNet.turned` is the member `x = −e^{iθ}`, `y = 2cosθ/q` of the family. -/
theorem turned_eq_mix (q θ : ℝ) (f : κ → ℂ) (e : κ) :
    TopDown.Body.MassOnNet.turned q θ f e =
      (mixM (-exp (θ * I)) ((2 * Real.cos θ / q : ℝ) : ℂ)).mulVec f e := by
  rw [mixM_mulVec]; unfold TopDown.Body.MassOnNet.turned; ring

end TopDown.Body.SymmetricMix
