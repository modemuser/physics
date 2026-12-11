import Mathlib
import TopDown.Charge.LightStreams

/-!
# The rule in time from a rule on links (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOT-017, BOT-024, BOT-025
**Shows:**
- Formalises top-down statements including p_eq_out, scatter_keeps_each_cell, scatter_keeps_total, scatter_gives_the_rule, scatter_keeps_squares, scatter_runs_backwards.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Rule.RuleInTime

open Finset TopDown.Charge.LightStreams

set_option linter.unusedSectionVars false

variable {V L : Type*} [Fintype V] [Fintype L] [DecidableEq V] [DecidableEq L]
variable (N : Net V L)

/-- The rule on links: link `e` leaving a cell carries `2/q` of all that arrived there, less what
arrived along `e` turned round. -/
noncomputable def scatter (q : ℕ) (f : L → ℝ) (e : L) : ℝ :=
  (2 / (q : ℝ)) * N.p f (N.src e) - f (N.rev e)

/-- Every link turned round. -/
def turn (f : L → ℝ) (e : L) : ℝ := f (N.rev e)

/-- BOTTOM. What arrived at `v` is the sum, over the links leaving `v`, of what came along them
turned round. -/
lemma p_eq_out (f : L → ℝ) (v : V) :
    ∑ e ∈ univ.filter (fun e => N.src e = v), f (N.rev e) = N.p f v := by
  have hb := N.sum_in_rev (fun e => f (N.rev e)) v
  simp only [N.rev_rev] at hb
  exact hb.symm

/-- BOTTOM. Item 2: what leaves a cell is what arrived: `Σ_{src e = v} scatter f e = p f v`. -/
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

/-- BOTTOM. Item 2: the total over the net is kept from tick to tick. -/
theorem scatter_keeps_total (q : ℕ) (hq : 1 ≤ q)
    (hdeg : ∀ v, (univ.filter (fun e => N.dst e = v)).card = q) (f : L → ℝ) :
    ∑ e, scatter N q f e = ∑ e, f e := by
  rw [← Finset.sum_fiberwise univ N.src (scatter N q f)]
  rw [Finset.sum_congr rfl (fun v _ => scatter_keeps_each_cell N q hq hdeg f v)]
  exact N.sum_p f

/-- BOTTOM. Item 1: on any regular net of degree `q ≥ 1`, three successive scattered states obey
`p₂ + p₀ = 2 · mean p₁`: the rule in time, exactly. -/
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

/-- BOTTOM. Item 3: the sum over all links of the squared amounts is kept: the rule loses
nothing. -/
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

/-- BOTTOM. Item 4: turning every link round, scattering, and turning round again undoes a step:
`turn (scatter (turn (scatter f))) = f`. So the rule is a bijection. -/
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

/-- BOTTOM. The scattering is a bijection of link states. -/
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
    -- h : turn (scatter (turn (scatter (turn g)))) = turn g
    have h' := congrArg (turn N) h
    rw [hturn, hturn] at h'
    exact h'

/-! ## Forced: one cell -/

/-- The all-ones `q × q` matrix. -/
def allOnes (q : ℕ) : Matrix (Fin q) (Fin q) ℝ := Matrix.of fun _ _ => 1

/-- BOTTOM. `J · J = q · J`. -/
lemma allOnes_mul_self (q : ℕ) : allOnes q * allOnes q = (q : ℝ) • allOnes q := by
  ext i j
  simp [allOnes, Matrix.mul_apply]

/-- BOTTOM. `(aJ + bI)(aJ + bI) = (a² q + 2ab) J + b² I`. -/
lemma cell_square (q : ℕ) (a b : ℝ) :
    (a • allOnes q + b • (1 : Matrix (Fin q) (Fin q) ℝ)) *
        (a • allOnes q + b • (1 : Matrix (Fin q) (Fin q) ℝ)) =
      (a ^ 2 * q + 2 * a * b) • allOnes q + b ^ 2 • (1 : Matrix (Fin q) (Fin q) ℝ) := by
  simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
    allOnes_mul_self, smul_smul]
  module

/-- BOTTOM. Item 5(ii) in matrix form: for `q ≥ 2`, `(aJ + bI)² = I` exactly when `b² = 1` and
`a (a q + 2b) = 0`. -/
theorem cell_square_eq_one_iff (q : ℕ) (hq : 2 ≤ q) (a b : ℝ) :
    (a • allOnes q + b • (1 : Matrix (Fin q) (Fin q) ℝ)) *
        (a • allOnes q + b • (1 : Matrix (Fin q) (Fin q) ℝ)) = 1 ↔
      b ^ 2 = 1 ∧ a * (a * q + 2 * b) = 0 := by
  rw [cell_square]
  constructor
  · intro h
    have h01 := congrFun (congrFun h ⟨0, by omega⟩) ⟨1, by omega⟩
    have h00 := congrFun (congrFun h ⟨0, by omega⟩) ⟨0, by omega⟩
    simp [allOnes] at h01 h00
    constructor
    · linarith
    · linarith
  · rintro ⟨hb, ha⟩
    have : a ^ 2 * q + 2 * a * b = 0 := by linarith
    rw [this, hb]; simp

/-- The rule at one cell: leaving amount on link `i` is `a · (all that arrived) + b · x i`. -/
def cellRule (q : ℕ) (a b : ℝ) (x : Fin q → ℝ) (i : Fin q) : ℝ := a * ∑ j, x j + b * x i

/-- BOTTOM. The rule at one cell is the matrix `aJ + bI` acting on the arriving amounts. -/
lemma cellRule_eq_mulVec (q : ℕ) (a b : ℝ) (x : Fin q → ℝ) :
    (a • allOnes q + b • (1 : Matrix (Fin q) (Fin q) ℝ)).mulVec x = cellRule q a b x := by
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  funext i
  simp [allOnes, Matrix.mulVec, dotProduct, cellRule]

/-- BOTTOM. Item 5(i): for `q ≥ 1`, the rule keeps the total at the cell for every set of arriving
amounts exactly when `a q + b = 1`. -/
theorem cell_keeps_total_iff (q : ℕ) (hq : 1 ≤ q) (a b : ℝ) :
    (∀ x : Fin q → ℝ, ∑ i, cellRule q a b x i = ∑ i, x i) ↔ a * q + b = 1 := by
  have hsum : ∀ x : Fin q → ℝ, ∑ i, cellRule q a b x i = (a * q + b) * ∑ i, x i := by
    intro x
    simp only [cellRule, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    ring
  constructor
  · intro h
    have h1 := h (fun _ => 1)
    rw [hsum] at h1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h1
    have hq0 : (q : ℝ) ≠ 0 := by
      have : (1 : ℝ) ≤ q := by exact_mod_cast hq
      linarith
    have := mul_right_cancel₀ hq0 (h1.trans (one_mul _).symm)
    exact this
  · intro h x; rw [hsum, h, one_mul]

/-- BOTTOM. Item 5: for `q ≥ 1`, if `a q + b = 1`, `b² = 1` and `a (a q + 2b) = 0`, then either
`a = 0, b = 1` (everything goes back the way it came) or `a = 2/q, b = −1` (the scattering). -/
theorem forced_scatter (q : ℕ) (hq : 1 ≤ q) (a b : ℝ)
    (hkeep : a * q + b = 1) (hsq : b ^ 2 = 1) (_hcross : a * (a * q + 2 * b) = 0) :
    (a = 0 ∧ b = 1) ∨ (a = 2 / q ∧ b = -1) := by
  have hq0 : (q : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have hb : b = 1 ∨ b = -1 := by
    have : (b - 1) * (b + 1) = 0 := by ring_nf; linarith
    rcases mul_eq_zero.1 this with h | h
    · left; linarith
    · right; linarith
  rcases hb with rfl | rfl
  · left
    refine ⟨?_, rfl⟩
    have : a * q = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · exact absurd h hq0
  · right
    refine ⟨?_, rfl⟩
    field_simp
    linarith

/-- BOTTOM. Item 5, in matrix form: for `q ≥ 2`, a rule `aJ + bI` that keeps the total for every
set of arriving amounts and is undone by itself is `I` or `(2/q) J − I`; and both are such rules. -/
theorem forced_scatter_matrix (q : ℕ) (hq : 2 ≤ q) (a b : ℝ) :
    ((∀ x : Fin q → ℝ, ∑ i, cellRule q a b x i = ∑ i, x i) ∧
      (a • allOnes q + b • (1 : Matrix (Fin q) (Fin q) ℝ)) *
        (a • allOnes q + b • (1 : Matrix (Fin q) (Fin q) ℝ)) = 1) ↔
      ((a = 0 ∧ b = 1) ∨ (a = 2 / q ∧ b = -1)) := by
  have hq1 : 1 ≤ q := by omega
  have hq0 : (q : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  rw [cell_keeps_total_iff q hq1, cell_square_eq_one_iff q hq]
  constructor
  · rintro ⟨hk, hs, hc⟩
    exact forced_scatter q hq1 a b hk hs hc
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · norm_num
    · refine ⟨?_, by norm_num, ?_⟩
      · field_simp; ring
      · field_simp; ring

/-! ## Two links and more -/

/-- BOTTOM. What arrived at `src e` is what came along `rev e` plus what came along the others. -/
lemma p_split (f : L → ℝ) (e : L) :
    N.p f (N.src e) =
      f (N.rev e) + ∑ e' ∈ univ.filter (fun e' => N.dst e' = N.src e ∧ e' ≠ N.rev e), f e' := by
  have h := N.noTurn_eq 2 f e
  unfold Net.noTurn at h
  norm_num at h
  linarith

/-- BOTTOM. The scattering written out: `2/q − 1` of what came along `rev e` goes back, `2/q` of
what came along each other link goes on. -/
theorem scatter_weights (q : ℕ) (f : L → ℝ) (e : L) :
    scatter N q f e = (2 / (q : ℝ) - 1) * f (N.rev e)
      + (2 / (q : ℝ)) * ∑ e' ∈ univ.filter (fun e' => N.dst e' = N.src e ∧ e' ≠ N.rev e), f e' := by
  unfold scatter
  rw [p_split]
  ring

/-- BOTTOM. Item 6: with `q = 2` the scattering is `LightStreams`' never-turning-back rule, on any
net: `scatter 2 = noTurn 2`. On a net with two links a cell the sum in `noTurn 2` is over the one
link other than `rev e`: what arrived along it passes straight through. -/
theorem two_links_pass_straight_through :
    scatter N 2 = N.noTurn 2 := by
  funext f e
  rw [N.noTurn_eq]
  unfold scatter
  norm_num

/-- BOTTOM. Item 6, written out: with `q = 2`, nothing goes back, and the link `e` carries exactly
what arrived at `src e` along the links other than `rev e`. -/
theorem two_links_weights (f : L → ℝ) (e : L) :
    scatter N 2 f e = ∑ e' ∈ univ.filter (fun e' => N.dst e' = N.src e ∧ e' ≠ N.rev e), f e' := by
  rw [scatter_weights]
  norm_num

/-- BOTTOM. Item 7: for `q > 2` the factor on the link a part came by is `2/q − 1 < 0`; and there
are amounts all `≥ 0` (one unit on `rev e`, nothing elsewhere) whose scattering puts a negative
amount on `e`. So with more than two links the amounts cannot all be counts: they are
differences. -/
theorem more_links_send_some_back_with_a_minus (q : ℕ) (hq : 2 < q) (e : L) :
    2 / (q : ℝ) - 1 < 0 ∧
      ∃ f : L → ℝ, (∀ e', 0 ≤ f e') ∧ scatter N q f e < 0 := by
  have hq2 : (2 : ℝ) < q := by exact_mod_cast hq
  have hneg : 2 / (q : ℝ) - 1 < 0 := by
    have : 2 / (q : ℝ) < 1 := by rw [div_lt_one (by linarith)]; exact hq2
    linarith
  refine ⟨hneg, fun e' => if e' = N.rev e then 1 else 0, ?_, ?_⟩
  · intro e'
    show (0 : ℝ) ≤ if e' = N.rev e then 1 else 0
    split_ifs <;> norm_num
  · have hp : N.p (fun e' => if e' = N.rev e then (1 : ℝ) else 0) (N.src e) = 1 := by
      unfold Net.p
      rw [Finset.sum_ite_eq']
      simp [N.dst_rev]
    unfold scatter
    rw [hp]
    simpa using hneg

/-- BOTTOM. Item 7: with eight links a cell the factors are `1/4` onward on each link and `−3/4`
back along the link a part came by. -/
theorem eight_links_factors :
    2 / ((8 : ℕ) : ℝ) = 1 / 4 ∧ 2 / ((8 : ℕ) : ℝ) - 1 = -3 / 4 := by
  norm_num

/-! ## Linear; the two tables -/

/-- BOTTOM. The cell amount is linear. -/
lemma p_linear (c : ℝ) (f g : L → ℝ) (v : V) :
    N.p (c • f + g) v = c * N.p f v + N.p g v := by
  simp [Net.p, Finset.sum_add_distrib, Finset.mul_sum]

/-- BOTTOM. Item 8: the scattering is linear. -/
theorem scatter_linear (q : ℕ) (c : ℝ) (f g : L → ℝ) :
    scatter N q (c • f + g) = c • scatter N q f + scatter N q g := by
  funext e
  simp only [scatter, p_linear, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- BOTTOM. Item 8: the scattering of a sum is the sum of the scatterings. -/
theorem scatter_add (q : ℕ) (f g : L → ℝ) :
    scatter N q (f + g) = scatter N q f + scatter N q g := by
  have h := scatter_linear N q 1 f g
  simpa using h

/-- BOTTOM. Item 8: the scattering of a difference is the difference of the scatterings. -/
theorem scatter_sub (q : ℕ) (f g : L → ℝ) :
    scatter N q (f - g) = scatter N q f - scatter N q g := by
  have h := scatter_linear N q (-1) g f
  rw [neg_one_smul, neg_one_smul, neg_add_eq_sub, neg_add_eq_sub] at h
  exact h

/-- BOTTOM. Item 8: if the plus table and the minus table each scatter, their difference (light,
charge's field) and their sum (gravity's side) each obey the rule in time on any regular net. -/
theorem two_tables_scatter (q : ℕ) (hq : 1 ≤ q)
    (hdeg : ∀ v, (univ.filter (fun e => N.dst e = v)).card = q)
    (a₀ a₁ a₂ b₀ b₁ b₂ : L → ℝ)
    (ha₁ : a₁ = scatter N q a₀) (ha₂ : a₂ = scatter N q a₁)
    (hb₁ : b₁ = scatter N q b₀) (hb₂ : b₂ = scatter N q b₁) (v : V) :
    N.p (a₂ - b₂) v + N.p (a₀ - b₀) v = 2 * N.mean q (N.p (a₁ - b₁)) v ∧
      N.p (a₂ + b₂) v + N.p (a₀ + b₀) v = 2 * N.mean q (N.p (a₁ + b₁)) v := by
  constructor
  · exact scatter_gives_the_rule N q hq hdeg _ _ _ (by rw [ha₁, hb₁, scatter_sub])
      (by rw [ha₂, hb₂, scatter_sub]) v
  · exact scatter_gives_the_rule N q hq hdeg _ _ _ (by rw [ha₁, hb₁, scatter_add])
      (by rw [ha₂, hb₂, scatter_add]) v

/-! ## Forced at the level of cells -/

/-- BOTTOM. Item 9: for a cell rule `U(t+1) = a · mean U(t) + b · U(t) + c · U(t−1)`, if nothing
stays (`b = 0`), a field the same everywhere and at two ticks stays so (`a + b + c = 1`), and the rule
read backwards is the same rule (`c ≠ 0`, `1/c = c`, `−a/c = a`, `−b/c = b`), then it is the rule in
time `(2, 0, −1)` or `U(t+1) = U(t−1)`, i.e. `(0, 0, 1)`. -/
theorem cell_rule_forced (a b c : ℝ) (hb : b = 0) (hsum : a + b + c = 1)
    (hc : c ≠ 0) (h1 : 1 / c = c) (ha : -a / c = a) (_hb' : -b / c = b) :
    (a = 2 ∧ b = 0 ∧ c = -1) ∨ (a = 0 ∧ b = 0 ∧ c = 1) := by
  have hcc : (c - 1) * (c + 1) = 0 := by
    field_simp at h1
    ring_nf; linarith
  rcases mul_eq_zero.1 hcc with h | h
  · right
    have hc1 : c = 1 := by linarith
    subst hc1
    refine ⟨?_, hb, rfl⟩
    simp at ha; linarith
  · left
    have hc1 : c = -1 := by linarith
    refine ⟨?_, hb, hc1⟩
    linarith

/-- BOTTOM. Item 9: if moreover the neighbours count at all (`a ≠ 0`), the rule is the rule in
time: `a = 2, b = 0, c = −1`. -/
theorem cell_rule_forced_moving (a b c : ℝ) (ha0 : a ≠ 0) (hb : b = 0) (hsum : a + b + c = 1)
    (hc : c ≠ 0) (h1 : 1 / c = c) (ha : -a / c = a) (hb' : -b / c = b) :
    a = 2 ∧ b = 0 ∧ c = -1 := by
  rcases cell_rule_forced a b c hb hsum hc h1 ha hb' with h | h
  · exact h
  · exact absurd h.1 ha0

/-- BOTTOM. Item 9: the rule in time `(2, 0, −1)` meets all three requirements. -/
theorem rule_in_time_meets_all :
    let a : ℝ := 2; let b : ℝ := 0; let c : ℝ := -1
    b = 0 ∧ a + b + c = 1 ∧ c ≠ 0 ∧ 1 / c = c ∧ -a / c = a ∧ -b / c = b := by
  norm_num

/-- BOTTOM. Item 9: the never-turning-back rule (`LightStreams.no_return_rule`) has
`a = q/(q−1), b = 0, c = −1/(q−1)`; for `q ≥ 2` it meets `b = 0` and `a + b + c = 1`, and it reads
the same backwards exactly when `q = 2`. -/
theorem no_turn_cell_rule (q : ℕ) (hq : 2 ≤ q) :
    let a : ℝ := (q : ℝ) / ((q : ℝ) - 1); let b : ℝ := 0; let c : ℝ := -(1 / ((q : ℝ) - 1))
    a + b + c = 1 ∧
      ((c ≠ 0 ∧ 1 / c = c ∧ -a / c = a ∧ -b / c = b) ↔ q = 2) := by
  intro a b c
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq1 : (q : ℝ) - 1 ≠ 0 := by linarith
  refine ⟨?_, ?_⟩
  · simp only [a, b, c]
    field_simp
    ring
  · constructor
    · rintro ⟨_, h1, _, _⟩
      simp only [c] at h1
      field_simp at h1
      have : ((q : ℝ) - 2) * (q : ℝ) = 0 := by nlinarith
      rcases mul_eq_zero.1 this with h | h
      · exact_mod_cast (by linarith : (q : ℝ) = 2)
      · exact absurd h (by linarith)
    · rintro rfl
      simp only [a, b, c]
      norm_num

/-! ## With a source -/

/-- An amount `s v` added evenly on the `q` links leaving each cell `v`. -/
noncomputable def pour (q : ℕ) (s : V → ℝ) (e : L) : ℝ := s (N.src e) / q

/-- BOTTOM. Item 10: if after each scattering an amount `s v` is added evenly on the links leaving
`v` (`f₁ = scatter f₀ + pour s₀`, `f₂ = scatter f₁ + pour s₁`), then on any regular net
`p₂ + p₀ = 2 · mean p₁ + mean s₁ − s₀`. -/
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

end TopDown.Rule.RuleInTime
