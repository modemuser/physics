import Physics.E8.Basic

/-!
# Finite net and cell scattering (linear algebra on a regular finite graph)

**Records:** none
**Shows:**
- Proves the main results (sum_in_rev, card_out, sum_p, p_eq_out, scatter_keeps_each_cell, scatter_keeps_total, scatter_gives_the_rule, scatter_keeps_squares) on the module's objects.
**Does not show:**
- Mathematical results on the module's stated definitions and hypotheses; does not derive external physical identifications or unstated continuum limits.
**Rests on:** none (mathematics only)
-/

namespace Physics.Util.FiniteNet

open Finset

/-- A finite net: cells `V`, oriented links `L`, each with a start, an end and a reversed twin. -/
structure Net (V L : Type*) where
  src : L → V
  dst : L → V
  rev : L → L
  rev_rev : ∀ e, rev (rev e) = e
  src_rev : ∀ e, src (rev e) = dst e
  dst_rev : ∀ e, dst (rev e) = src e
  rev_ne : ∀ e, rev e ≠ e

set_option linter.unusedSectionVars false

variable {V L : Type*} [Fintype V] [Fintype L] [DecidableEq V] [DecidableEq L]

namespace Net

variable (N : Net V L)

/-- The cell count: everything that has just arrived at `v`. -/
def p (f : L → ℝ) (v : V) : ℝ := ∑ e ∈ univ.filter (fun e => N.dst e = v), f e

/-- The mean over neighbours: `(1/q)` times the sum of `g` at the far ends of the links arriving. -/
noncomputable def mean (q : ℕ) (g : V → ℝ) (v : V) : ℝ :=
  (1 / (q : ℝ)) * ∑ e ∈ univ.filter (fun e => N.dst e = v), g (N.src e)

/-- Summing over the links arriving at `v` a function of their reversals is summing over
the links leaving `v`. -/
lemma sum_in_rev (g : L → ℝ) (v : V) :
    ∑ e ∈ univ.filter (fun e => N.dst e = v), g (N.rev e) =
      ∑ e ∈ univ.filter (fun e => N.src e = v), g e := by
  apply Finset.sum_nbij' N.rev N.rev
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    rw [N.src_rev]; exact he
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    rw [N.dst_rev]; exact he
  · intro e _; exact N.rev_rev e
  · intro e _; exact N.rev_rev e
  · intro e _; rfl

/-- As many links leave a cell as arrive at it. -/
lemma card_out (v : V) :
    (univ.filter (fun e => N.src e = v)).card = (univ.filter (fun e => N.dst e = v)).card := by
  have h := N.sum_in_rev (fun _ => (1 : ℝ)) v
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h
  exact_mod_cast h.symm

/-- The total of the cell counts is the total over links: each link ends at one cell. -/
lemma sum_p (g : L → ℝ) : ∑ v, N.p g v = ∑ e, g e :=
  Finset.sum_fiberwise (univ : Finset L) N.dst g

end Net

section Scatter

variable (N : Net V L)

/-- Cell scattering on a net: link `e` leaving a cell carries `2/q` of all that arrived there,
less what arrived along `e` turned round. -/
noncomputable def scatter (q : ℕ) (f : L → ℝ) (e : L) : ℝ :=
  (2 / (q : ℝ)) * N.p f (N.src e) - f (N.rev e)

/-- Every link turned round. -/
def turn (f : L → ℝ) (e : L) : ℝ := f (N.rev e)

/-- What arrived at `v` is the sum, over the links leaving `v`, of what came along them
turned round. -/
lemma p_eq_out (f : L → ℝ) (v : V) :
    ∑ e ∈ univ.filter (fun e => N.src e = v), f (N.rev e) = N.p f v := by
  have hb := N.sum_in_rev (fun e => f (N.rev e)) v
  simp only [N.rev_rev] at hb
  exact hb.symm

/-- What leaves a cell is what arrived: `Σ_{src e = v} scatter f e = p f v`. -/
theorem scatter_keeps_each_cell (q : ℕ) (hq : 1 ≤ q)
    (hdeg : ∀ v, (univ.filter (fun e => N.dst e = v)).card = q) (f : L → ℝ) (v : V) :
    ∑ e ∈ univ.filter (fun e => N.src e = v), scatter N q f e = N.p f v := by
  have hq0 : (q : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have hc : ∀ e ∈ univ.filter (fun e => N.src e = v),
      scatter N q f e = (2 / (q : ℝ)) * N.p f v - f (N.rev e) := by
    intro e he; unfold scatter; rw [(Finset.mem_filter.1 he).2]
  rw [Finset.sum_congr rfl hc, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, N.card_out,
    hdeg, p_eq_out]
  have : (q : ℝ) * (2 / (q : ℝ) * N.p f v) = 2 * N.p f v := by field_simp
  linarith

/-- The total over the net is kept from tick to tick. -/
theorem scatter_keeps_total (q : ℕ) (hq : 1 ≤ q)
    (hdeg : ∀ v, (univ.filter (fun e => N.dst e = v)).card = q) (f : L → ℝ) :
    ∑ e, scatter N q f e = ∑ e, f e := by
  rw [← Finset.sum_fiberwise univ N.src (scatter N q f)]
  rw [Finset.sum_congr rfl (fun v _ => scatter_keeps_each_cell N q hq hdeg f v)]
  exact N.sum_p f

/-- On any regular net of degree `q ≥ 1`, three successive scattered states obey
`p₂ + p₀ = 2 · mean p₁`. -/
theorem scatter_gives_the_rule (q : ℕ) (hq : 1 ≤ q)
    (hdeg : ∀ v, (univ.filter (fun e => N.dst e = v)).card = q)
    (f₀ f₁ f₂ : L → ℝ) (h₁ : f₁ = scatter N q f₀) (h₂ : f₂ = scatter N q f₁) (v : V) :
    N.p f₂ v + N.p f₀ v = 2 * N.mean q (N.p f₁) v := by
  have hback : ∑ e ∈ univ.filter (fun e => N.dst e = v), f₁ (N.rev e) = N.p f₀ v := by
    rw [N.sum_in_rev f₁ v, h₁]
    exact scatter_keeps_each_cell N q hq hdeg f₀ v
  have hp : N.p f₂ v = ∑ e ∈ univ.filter (fun e => N.dst e = v),
      ((2 / (q : ℝ)) * N.p f₁ (N.src e) - f₁ (N.rev e)) := by
    rw [h₂]; rfl
  rw [hp, Finset.sum_sub_distrib, ← Finset.mul_sum, hback]
  unfold Net.mean
  ring

/-- The sum over all links of the squared amounts is kept: the step loses nothing. -/
theorem scatter_keeps_squares (q : ℕ) (hq : 1 ≤ q)
    (hdeg : ∀ v, (univ.filter (fun e => N.dst e = v)).card = q) (f : L → ℝ) :
    ∑ e, (scatter N q f e) ^ 2 = ∑ e, (f e) ^ 2 := by
  have hq0 : (q : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have hcell : ∀ v, ∑ e ∈ univ.filter (fun e => N.src e = v), (scatter N q f e) ^ 2 =
      ∑ e ∈ univ.filter (fun e => N.src e = v), (f (N.rev e)) ^ 2 := by
    intro v
    have hc : ∀ e ∈ univ.filter (fun e => N.src e = v), (scatter N q f e) ^ 2 =
        ((4 / (q : ℝ) ^ 2) * (N.p f v) ^ 2 - ((4 / (q : ℝ)) * N.p f v) * f (N.rev e))
          + (f (N.rev e)) ^ 2 := by
      intro e he; unfold scatter; rw [(Finset.mem_filter.1 he).2]; ring
    rw [Finset.sum_congr rfl hc, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul, ← Finset.mul_sum, p_eq_out, N.card_out, hdeg]
    have : (q : ℝ) * (4 / (q : ℝ) ^ 2 * N.p f v ^ 2) = 4 / (q : ℝ) * N.p f v * N.p f v := by
      field_simp
    linarith
  rw [← Finset.sum_fiberwise univ N.src (fun e => (scatter N q f e) ^ 2)]
  rw [Finset.sum_congr rfl (fun v _ => hcell v)]
  rw [Finset.sum_fiberwise univ N.src (fun e => (f (N.rev e)) ^ 2)]
  exact Equiv.sum_comp (Function.Involutive.toPerm N.rev N.rev_rev) (fun e => (f e) ^ 2)

/-- Turning every link round, scattering, and turning round again undoes a step:
`turn (scatter (turn (scatter f))) = f`. So the map is a bijection. -/
theorem scatter_runs_backwards (q : ℕ) (hq : 1 ≤ q)
    (hdeg : ∀ v, (univ.filter (fun e => N.dst e = v)).card = q) (f : L → ℝ) :
    turn N (scatter N q (turn N (scatter N q f))) = f := by
  funext e
  have h1 : N.p (turn N (scatter N q f)) (N.dst e) = N.p f (N.dst e) := by
    show ∑ e' ∈ univ.filter (fun e' => N.dst e' = N.dst e), scatter N q f (N.rev e') = _
    rw [N.sum_in_rev (scatter N q f) (N.dst e)]
    exact scatter_keeps_each_cell N q hq hdeg f (N.dst e)
  show (2 / (q : ℝ)) * N.p (turn N (scatter N q f)) (N.src (N.rev e))
      - turn N (scatter N q f) (N.rev (N.rev e)) = f e
  rw [N.src_rev, h1, N.rev_rev]
  show (2 / (q : ℝ)) * N.p f (N.dst e) - scatter N q f (N.rev e) = f e
  unfold scatter
  rw [N.src_rev, N.rev_rev]
  ring

/-- The scattering is a bijection of link states. -/
theorem scatter_bijective (q : ℕ) (hq : 1 ≤ q)
    (hdeg : ∀ v, (univ.filter (fun e => N.dst e = v)).card = q) :
    Function.Bijective (scatter N q) := by
  have hturn : ∀ g : L → ℝ, turn N (turn N g) = g := by
    intro g; funext e; simp [turn, N.rev_rev]
  refine Function.bijective_iff_has_inverse.2
    ⟨fun g => turn N (scatter N q (turn N g)), ?_, ?_⟩
  · intro f; exact scatter_runs_backwards N q hq hdeg f
  · intro g
    have h := scatter_runs_backwards N q hq hdeg (turn N g)
    have h' := congrArg (turn N) h
    rw [hturn, hturn] at h'
    exact h'

/-- The cell amount is linear. -/
lemma p_linear (c : ℝ) (f g : L → ℝ) (v : V) :
    N.p (c • f + g) v = c * N.p f v + N.p g v := by
  simp [Net.p, Finset.sum_add_distrib, Finset.mul_sum]

/-- The scattering is linear. -/
theorem scatter_linear (q : ℕ) (c : ℝ) (f g : L → ℝ) :
    scatter N q (c • f + g) = c • scatter N q f + scatter N q g := by
  funext e
  simp only [scatter, p_linear, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The scattering of a sum is the sum of the scatterings. -/
theorem scatter_add (q : ℕ) (f g : L → ℝ) :
    scatter N q (f + g) = scatter N q f + scatter N q g := by
  have h := scatter_linear N q 1 f g
  simpa using h

/-- The scattering of a difference is the difference of the scatterings. -/
theorem scatter_sub (q : ℕ) (f g : L → ℝ) :
    scatter N q (f - g) = scatter N q f - scatter N q g := by
  have h := scatter_linear N q (-1) g f
  rw [neg_one_smul, neg_one_smul, neg_add_eq_sub, neg_add_eq_sub] at h
  exact h

/-- An amount `s v` added evenly on the `q` links leaving each cell `v`. -/
noncomputable def pour (q : ℕ) (s : V → ℝ) (e : L) : ℝ := s (N.src e) / q

/-- If after each scattering an amount `s v` is added evenly on the links leaving `v`,
then on any regular net `p₂ + p₀ = 2 · mean p₁ + mean s₁ − s₀`. -/
theorem with_a_source (q : ℕ) (hq : 1 ≤ q)
    (hdeg : ∀ v, (univ.filter (fun e => N.dst e = v)).card = q)
    (f₀ f₁ f₂ : L → ℝ) (s₀ s₁ : V → ℝ)
    (h₁ : f₁ = scatter N q f₀ + pour N q s₀) (h₂ : f₂ = scatter N q f₁ + pour N q s₁) (v : V) :
    N.p f₂ v + N.p f₀ v = 2 * N.mean q (N.p f₁) v + N.mean q s₁ v - s₀ v := by
  have hq0 : (q : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have hpour_out : ∑ e ∈ univ.filter (fun e => N.src e = v), pour N q s₀ e = s₀ v := by
    have hc : ∀ e ∈ univ.filter (fun e => N.src e = v), pour N q s₀ e = s₀ v / q := by
      intro e he; unfold pour; rw [(Finset.mem_filter.1 he).2]
    rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, N.card_out, hdeg]
    field_simp
  have hback : ∑ e ∈ univ.filter (fun e => N.dst e = v), f₁ (N.rev e) = N.p f₀ v + s₀ v := by
    rw [N.sum_in_rev f₁ v, h₁]
    simp only [Pi.add_apply]
    rw [Finset.sum_add_distrib, scatter_keeps_each_cell N q hq hdeg f₀ v, hpour_out]
  have hp : N.p f₂ v = ∑ e ∈ univ.filter (fun e => N.dst e = v),
      (((2 / (q : ℝ)) * N.p f₁ (N.src e) - f₁ (N.rev e)) + s₁ (N.src e) / q) := by
    rw [h₂]; rfl
  rw [hp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hback]
  unfold Net.mean
  have : ∑ e ∈ univ.filter (fun e => N.dst e = v), s₁ (N.src e) / (q : ℝ) =
      1 / (q : ℝ) * ∑ e ∈ univ.filter (fun e => N.dst e = v), s₁ (N.src e) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun e _ => ?_); ring
  rw [this]
  ring

end Scatter

end Physics.Util.FiniteNet
