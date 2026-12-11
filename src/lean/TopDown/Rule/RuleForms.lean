import Mathlib
import TopDown.Rule.RestFromScatter
import TopDown.Horizon.Membrane
import TopDown.Chi.CellChi

/-!
# The rules' forms: the statements the overview's table marked "not in Lean" (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOT-016, BOT-023, BOT-035, WAL-003, WAL-083
**Shows:**
- Formalises top-down statements including alike_forces_form, alike_of_form, cell_squares, cell_keeps_squares_iff, cell_keeps_total_and_squares_iff, record_only_grows.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Rule.RuleForms

open Finset TopDown.Charge.LightStreams TopDown.Rule.RuleInTime

set_option linter.unusedSectionVars false

/-! ## The cell's table: alike links force `a J + b 1` -/

/-- BOTTOM. For `q ≥ 2`: a table that is unchanged when the links are put in any other order is
`a` times the table of ones plus `b` times the table that keeps each link (`a` an entry off the
diagonal, `b` a diagonal entry less `a`). -/
theorem alike_forces_form (q : ℕ) (hq : 2 ≤ q) (M : Matrix (Fin q) (Fin q) ℝ)
    (hM : ∀ σ : Equiv.Perm (Fin q), ∀ i j, M (σ i) (σ j) = M i j) :
    ∃ a b : ℝ, M = a • allOnes q + b • (1 : Matrix (Fin q) (Fin q) ℝ) := by
  set z : Fin q := ⟨0, by omega⟩
  set o : Fin q := ⟨1, by omega⟩
  have hzo : z ≠ o := by simp [z, o, Fin.ext_iff]
  refine ⟨M z o, M z z - M z o, ?_⟩
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, allOnes, Matrix.of_apply,
    smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    have h := hM (Equiv.swap z i) z z
    rw [Equiv.swap_apply_left] at h
    rw [h]; simp
  · set ρ := Equiv.swap z i
    set j' := ρ j
    have hj' : j' ≠ z := by
      intro h
      have : ρ j = ρ i := by
        change j' = ρ i
        rw [h]; simp [ρ]
      exact hij (ρ.injective this).symm
    set σ := ρ * Equiv.swap o j'
    have h0 : σ z = i := by
      simp only [σ, Equiv.Perm.mul_apply]
      rw [Equiv.swap_apply_of_ne_of_ne hzo (Ne.symm hj')]
      simp [ρ]
    have h1 : σ o = j := by
      simp only [σ, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
      simp [j', ρ]
    have h := hM σ z o
    rw [h0, h1] at h
    rw [h]; simp [hij]

/-- BOTTOM. Conversely, every `a J + b 1` is unchanged when the links are put in any other
order. -/
theorem alike_of_form (q : ℕ) (a b : ℝ) (σ : Equiv.Perm (Fin q)) (i j : Fin q) :
    (a • allOnes q + b • (1 : Matrix (Fin q) (Fin q) ℝ)) (σ i) (σ j) =
      (a • allOnes q + b • (1 : Matrix (Fin q) (Fin q) ℝ)) i j := by
  simp [Matrix.one_apply, allOnes, σ.injective.eq_iff]

/-! ## Keeping the squares at one cell -/

/-- BOTTOM. The sum of squares leaving a cell is `a (a q + 2b)` times the square of the total
arriving, plus `b²` times the sum of squares arriving. -/
lemma cell_squares (q : ℕ) (a b : ℝ) (x : Fin q → ℝ) :
    ∑ i, (cellRule q a b x i) ^ 2 = a * (a * q + 2 * b) * (∑ i, x i) ^ 2 + b ^ 2 * ∑ i, (x i) ^ 2 := by
  have h : ∀ i, (cellRule q a b x i) ^ 2 =
      a ^ 2 * (∑ j, x j) ^ 2 + (2 * a * b * ∑ j, x j) * x i + b ^ 2 * (x i) ^ 2 := by
    intro i; simp only [cellRule]; ring
  rw [Finset.sum_congr rfl (fun i _ => h i), Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  simp only [← Finset.mul_sum]
  ring

/-- BOTTOM. For `q ≥ 2`, the rule at a cell keeps the sum of squares for every set of arriving
amounts exactly when `b² = 1` and `a (a q + 2b) = 0`. -/
theorem cell_keeps_squares_iff (q : ℕ) (hq : 2 ≤ q) (a b : ℝ) :
    (∀ x : Fin q → ℝ, ∑ i, (cellRule q a b x i) ^ 2 = ∑ i, (x i) ^ 2) ↔
      (b ^ 2 = 1 ∧ a * (a * q + 2 * b) = 0) := by
  set z : Fin q := ⟨0, by omega⟩
  set o : Fin q := ⟨1, by omega⟩
  have hzo : z ≠ o := by simp [z, o, Fin.ext_iff]
  constructor
  · intro h
    -- one amount on one link
    have h1 := h (fun i => if i = z then 1 else 0)
    rw [cell_squares] at h1
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, ite_pow, one_pow] at h1
    norm_num at h1
    -- one amount on each of two links
    have h2 := h (fun i => (if i = z then 1 else 0) + (if i = o then 1 else 0))
    rw [cell_squares] at h2
    have hsq : ∀ i : Fin q, ((if i = z then (1 : ℝ) else 0) + (if i = o then 1 else 0)) ^ 2 =
        (if i = z then 1 else 0) + (if i = o then 1 else 0) := by
      intro i
      by_cases h0 : i = z
      · subst h0; simp [hzo]
      · by_cases h1 : i = o
        · subst h1; simp [Ne.symm hzo]
        · simp [h0, h1]
    simp only [hsq, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h2
    norm_num at h2
    constructor <;> nlinarith
  · rintro ⟨hb, hc⟩ x
    rw [cell_squares, hc, hb]; ring

/-- BOTTOM. For `q ≥ 2`, keeping the total and keeping the squares, for every set of arriving
amounts, leave exactly two rules: everything goes back the way it came (`a = 0, b = 1`), or the
scattering (`a = 2/q, b = −1`). -/
theorem cell_keeps_total_and_squares_iff (q : ℕ) (hq : 2 ≤ q) (a b : ℝ) :
    ((∀ x : Fin q → ℝ, ∑ i, cellRule q a b x i = ∑ i, x i) ∧
      (∀ x : Fin q → ℝ, ∑ i, (cellRule q a b x i) ^ 2 = ∑ i, (x i) ^ 2)) ↔
      ((a = 0 ∧ b = 1) ∨ (a = 2 / q ∧ b = -1)) := by
  have hq1 : 1 ≤ q := by omega
  have hq0 : (q : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  rw [cell_keeps_total_iff q hq1, cell_keeps_squares_iff q hq]
  constructor
  · rintro ⟨hk, hs, hc⟩
    exact forced_scatter q hq1 a b hk hs hc
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · norm_num
    · refine ⟨?_, by norm_num, ?_⟩
      · field_simp; ring
      · field_simp; ring

/-! ## The record only grows -/

/-- BOTTOM. If what is written at a cell is never negative and the record grows each tick by
what is written, the record at a later tick is never less than at an earlier one. -/
theorem record_only_grows {V : Type*} (W w : ℕ → V → ℝ) (v : V) (hw : ∀ t, 0 ≤ w t v)
    (hW : ∀ t, W (t + 1) v = W t v + w t v) {t t' : ℕ} (htt : t ≤ t') : W t v ≤ W t' v := by
  have hmono : Monotone (fun s => W s v) := by
    apply monotone_nat_of_le_succ
    intro s; rw [hW s]; linarith [hw s]
  exact hmono htt

/-- BOTTOM. Standing still, what is written in a tick is `w = 2k · mean τ`; it is not negative
when `k` and the neighbours' mean of ticks are not. -/
theorem written_nonneg (k m : ℝ) (hk : 0 ≤ k) (hm : 0 ≤ m) : 0 ≤ 2 * k * m := by positivity

/-! ## The budget is the same in every cell -/

section Budget

variable {V L : Type*} [Fintype V] [Fintype L] [DecidableEq V] [DecidableEq L]
variable (N : Net V L)

open TopDown.Rule.RestFromScatter

/-- BOTTOM. If the budget (ticks plus bits) is the same function `B` at three ticks running, then
in every cell `B` is the neighbours' mean of `B`. -/
theorem budget_standing (q : ℕ) (hq : 1 ≤ q)
    (hdeg : ∀ v, (univ.filter (fun e => N.dst e = v)).card = q)
    (a₀ a₁ a₂ b₀ b₁ b₂ : L → ℝ) (S0 S1 S2 : V → ℝ)
    (ha₁ : a₁ = scatter N q a₀ + pour N q (-S0)) (ha₂ : a₂ = scatter N q a₁ + pour N q (-S1))
    (hb₁ : b₁ = scatter N q b₀ + pour N q S0) (hb₂ : b₂ = scatter N q b₁ + pour N q S1)
    (B : V → ℝ) (hB0 : ∀ u, budget N q a₀ b₀ S0 u = B u) (hB1 : ∀ u, budget N q a₁ b₁ S1 u = B u)
    (hB2 : ∀ u, budget N q a₂ b₂ S2 u = B u) (v : V) :
    B v = N.mean q B v := by
  have h := budget_rule N q hq hdeg a₀ a₁ a₂ b₀ b₁ b₂ S0 S1 S2 ha₁ ha₂ hb₁ hb₂ v
  have hf : budget N q a₁ b₁ S1 = B := funext hB1
  rw [hB2, hB0, hf] at h
  linarith

/-- BOTTOM. On a finite net where `q ≥ 1` links arrive at every cell and which is connected (a
set of cells that holds the start of every link ending in it, and is not empty, is all cells), a
function equal in every cell to its neighbours' mean is the same in every cell. Proof by the
largest value: where it is reached, all the neighbours reach it too. -/
theorem harmonic_const (q : ℕ) (hq : 1 ≤ q)
    (hdeg : ∀ v, (univ.filter (fun e => N.dst e = v)).card = q)
    (hconn : ∀ S : Finset V, S.Nonempty → (∀ e, N.dst e ∈ S → N.src e ∈ S) → S = Finset.univ)
    (B : V → ℝ) (hB : ∀ v, B v = N.mean q B v) (u v : V) : B u = B v := by
  have hq0 : (q : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  obtain ⟨x0, -, hx0⟩ := Finset.exists_max_image univ B ⟨u, mem_univ u⟩
  set m := B x0
  set S := univ.filter (fun x => B x = m)
  have hS : S = univ := by
    apply hconn S ⟨x0, by simp [S, m]⟩
    intro e he
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    set w := N.dst e
    have hw := hB w
    rw [he] at hw
    unfold Net.mean at hw
    have hsum : ∑ e' ∈ univ.filter (fun e' => N.dst e' = w), B (N.src e') = q * m := by
      field_simp at hw; linarith
    have hzero : ∑ e' ∈ univ.filter (fun e' => N.dst e' = w), (m - B (N.src e')) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, hdeg, nsmul_eq_mul, hsum]; ring
    have hall := (Finset.sum_eq_zero_iff_of_nonneg
      (fun e' _ => sub_nonneg.2 (hx0 (N.src e') (mem_univ _)))).1 hzero
    have := hall e (by simp [w])
    linarith
  have hu : u ∈ S := by rw [hS]; exact mem_univ u
  have hv : v ∈ S := by rw [hS]; exact mem_univ v
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
  rw [hu, hv]

/-- BOTTOM. On a finite, regular, connected net, a budget that stands still over three ticks is
the same in every cell. -/
theorem budget_same_everywhere (q : ℕ) (hq : 1 ≤ q)
    (hdeg : ∀ v, (univ.filter (fun e => N.dst e = v)).card = q)
    (hconn : ∀ S : Finset V, S.Nonempty → (∀ e, N.dst e ∈ S → N.src e ∈ S) → S = Finset.univ)
    (a₀ a₁ a₂ b₀ b₁ b₂ : L → ℝ) (S0 S1 S2 : V → ℝ)
    (ha₁ : a₁ = scatter N q a₀ + pour N q (-S0)) (ha₂ : a₂ = scatter N q a₁ + pour N q (-S1))
    (hb₁ : b₁ = scatter N q b₀ + pour N q S0) (hb₂ : b₂ = scatter N q b₁ + pour N q S1)
    (B : V → ℝ) (hB0 : ∀ u, budget N q a₀ b₀ S0 u = B u) (hB1 : ∀ u, budget N q a₁ b₁ S1 u = B u)
    (hB2 : ∀ u, budget N q a₂ b₂ S2 u = B u) (u v : V) : B u = B v :=
  harmonic_const N q hq hdeg hconn B
    (budget_standing N q hq hdeg a₀ a₁ a₂ b₀ b₁ b₂ S0 S1 S2 ha₁ ha₂ hb₁ hb₂ B hB0 hB1 hB2) u v

end Budget

/-! ## The wall's reading is not one-to-one -/

section Wall

open TopDown.Horizon.Membrane

/-- BOTTOM. If two different insides give the same reading at the wall at every step, no rule
applied to the outside's whole history gives back the inside. -/
theorem reading_not_one_to_one {I O R : Type*} (g : I → I) (read : I → R) (f : O → R → O)
    (o0 : O) (i0 i0' : I) (hne : i0 ≠ i0') (h : ∀ n, read (g^[n] i0) = read (g^[n] i0')) :
    ¬ ∃ recover : (ℕ → O) → I, ∀ i, recover (fun n => (run g read f i o0 n).2) = i := by
  rintro ⟨recover, hrec⟩
  have hsame : (fun n => (run g read f i0 o0 n).2) = (fun n => (run g read f i0' o0 n).2) :=
    funext (outside_from_reading g read g read f i0 i0' o0 h)
  apply hne
  rw [← hrec i0, ← hrec i0', hsame]

/-- BOTTOM. Such insides exist: two insides (`true`, `false`) that never change, read the same
at the wall; whatever the outside does, its history cannot tell them apart. -/
theorem wall_hides_inside_example {O : Type*} (f : O → Unit → O) (o0 : O) :
    ¬ ∃ recover : (ℕ → O) → Bool,
      ∀ i, recover (fun n => (run (id : Bool → Bool) (fun _ => ()) f i o0 n).2) = i :=
  reading_not_one_to_one id (fun _ => ()) f o0 true false (by decide) (fun _ => rfl)

end Wall

/-! ## The rule of motion as an object -/

/-- The adopted rule of motion: the rapidity after a step is the rapidity before less `dlnE`, the
step of `ln E` along the direction. This definition IS the adopted rule; it is not derived. -/
def rapidityStep (φ dlnE : ℝ) : ℝ := φ - dlnE

/-- RULE. With no charge, `E`'s log is `ln(α/ω)`; its step is taken to first order as
`dα/α − dω/ω` (the first-order step of the logarithm, taken as given). With the shares adding to
one and `dα = −dω`, the step of the rapidity is `+ dω/(α ω)`. -/
theorem rapidity_step_no_charge (φ α ω dα dω : ℝ) (hα : α ≠ 0) (hω : ω ≠ 0) (hb : α + ω = 1)
    (hd : dα = -dω) : rapidityStep φ (dα / α - dω / ω) = φ + dω / (α * ω) := by
  have h := TopDown.Chi.CellChi.pull_two_imbalances α ω dα dω hα hω hb hd
  have h2 : -dα / α = -(dα / α) := neg_div α dα
  unfold rapidityStep
  linarith

/-- RULE. Under a pull that is the same at every step, the rapidity grows evenly: after `n`
steps it is `φ − n · dlnE`. -/
theorem rapidity_steps (φ dlnE : ℝ) (n : ℕ) :
    (fun ψ => rapidityStep ψ dlnE)^[n] φ = φ - n * dlnE := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    unfold rapidityStep
    push_cast; ring

/-! ## The cell's scattering `S` and the turn `T` -/

section ST

variable {V L : Type*} [Fintype V] [Fintype L] [DecidableEq V] [DecidableEq L]
variable (N : Net V L)

/-- The scattering at the cell a link arrives at, written on the arriving link: `2/q` of all that
arrived at that cell, less what arrived along the link itself. -/
noncomputable def cellScatter (q : ℕ) (f : L → ℝ) (e : L) : ℝ :=
  (2 / (q : ℝ)) * N.p f (N.dst e) - f e

/-- BOTTOM. One tick is the scattering at each cell followed by turning every link round. -/
theorem scatter_is_turn_after_cell (q : ℕ) (f : L → ℝ) :
    scatter N q f = turn N (cellScatter N q f) := by
  funext e
  simp [scatter, turn, cellScatter, N.dst_rev]

/-- BOTTOM. On a regular net the cell's scattering keeps what arrived at each cell. -/
lemma p_cellScatter (q : ℕ) (hq : 1 ≤ q)
    (hdeg : ∀ v, (univ.filter (fun e => N.dst e = v)).card = q) (f : L → ℝ) (v : V) :
    N.p (cellScatter N q f) v = N.p f v := by
  have hq0 : (q : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have hc : ∀ e ∈ univ.filter (fun e => N.dst e = v),
      cellScatter N q f e = (2 / (q : ℝ)) * N.p f v - f e := by
    intro e he; unfold cellScatter; rw [(Finset.mem_filter.1 he).2]
  unfold Net.p
  rw [Finset.sum_congr rfl hc, Finset.sum_sub_distrib, Finset.sum_const, hdeg, nsmul_eq_mul]
  unfold Net.p
  field_simp
  ring

/-- BOTTOM. On a regular net the cell's scattering, done twice, is nothing: `S² = 1`. -/
theorem cellScatter_twice (q : ℕ) (hq : 1 ≤ q)
    (hdeg : ∀ v, (univ.filter (fun e => N.dst e = v)).card = q) (f : L → ℝ) :
    cellScatter N q (cellScatter N q f) = f := by
  funext e
  have h := p_cellScatter N q hq hdeg f (N.dst e)
  unfold cellScatter at h ⊢
  rw [h]; ring

/-- BOTTOM. Turning every link round twice is nothing: `T² = 1`. -/
theorem turn_twice (f : L → ℝ) : turn N (turn N f) = f := by
  funext e; simp [turn, N.rev_rev]

/-- BOTTOM. If the cell's scattering and the turn commuted, two ticks would undo each other on a
regular net, so nothing would move. -/
theorem commute_would_freeze (q : ℕ) (hq : 1 ≤ q)
    (hdeg : ∀ v, (univ.filter (fun e => N.dst e = v)).card = q)
    (hc : ∀ f, turn N (cellScatter N q f) = cellScatter N q (turn N f)) (f : L → ℝ) :
    scatter N q (scatter N q f) = f := by
  rw [scatter_is_turn_after_cell, scatter_is_turn_after_cell, ← hc (cellScatter N q f),
    cellScatter_twice N q hq hdeg, turn_twice]

end ST

/-- A ring of three cells, two links each way between neighbours: link `(i, true)` runs from `i`
to `i + 1`, link `(i, false)` back from `i + 1` to `i`. -/
def ring3 : Net (Fin 3) (Fin 3 × Bool) where
  src e := if e.2 then e.1 else e.1 + 1
  dst e := if e.2 then e.1 + 1 else e.1
  rev e := (e.1, !e.2)
  rev_rev e := by simp
  src_rev e := by rcases e with ⟨i, b⟩; cases b <;> simp
  dst_rev e := by rcases e with ⟨i, b⟩; cases b <;> simp
  rev_ne e := by rcases e with ⟨i, b⟩; cases b <;> simp

/-- BOTTOM. Two links arrive at every cell of the ring. -/
theorem ring3_deg : ∀ v, (univ.filter (fun e => ring3.dst e = v)).card = 2 := by
  decide

/-- BOTTOM. On the ring, one amount on link `(0, true)` is not back there after two ticks: two
ticks do not undo each other. -/
theorem ring3_two_ticks_move :
    scatter ring3 2 (scatter ring3 2 (fun e => if e = (0, true) then 1 else 0)) (0, true) ≠ 1 := by
  simp only [scatter, Net.p, Finset.sum_filter, Fintype.sum_prod_type, Fin.sum_univ_three,
    Fintype.sum_bool]
  norm_num [ring3]

/-- BOTTOM. On the ring of three cells the cell's scattering and the turn do not commute. -/
theorem not_commute :
    ¬ ∀ f, turn ring3 (cellScatter ring3 2 f) = cellScatter ring3 2 (turn ring3 f) := by
  intro hc
  have h := commute_would_freeze ring3 2 (by norm_num) ring3_deg hc
    (fun e => if e = (0, true) then 1 else 0)
  have h' := congrFun h (0, true)
  exact ring3_two_ticks_move (by rw [h']; simp)

end TopDown.Rule.RuleForms
