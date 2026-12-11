import Mathlib

/-!
# Things that never turn back, on any net (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** MAT-028
**Shows:**
- Formalises top-down statements including sum_in_rev, card_out, noTurn_eq, sum_p, hop_is_mean, back_is_old.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Charge.LightStreams

open Finset

/-- A net: cells `V`, oriented links `L`, each with a start, an end and a reversed twin. -/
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

/-- The plain hop: what is at a cell leaves evenly along all `q` links leaving it. -/
noncomputable def hop (q : ℕ) (f : L → ℝ) (e : L) : ℝ := N.p f (N.src e) / q

/-- Never turning back: what arrived along `e'` leaves evenly along the `q − 1` links leaving
`dst e'` other than `rev e'`. -/
noncomputable def noTurn (q : ℕ) (f : L → ℝ) (e : L) : ℝ :=
  (1 / ((q : ℝ) - 1)) *
    ∑ e' ∈ univ.filter (fun e' => N.dst e' = N.src e ∧ e' ≠ N.rev e), f e'

/-- BOTTOM. Summing over the links arriving at `v` a function of their reversals is summing over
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

/-- BOTTOM. As many links leave a cell as arrive at it. -/
lemma card_out (v : V) :
    (univ.filter (fun e => N.src e = v)).card = (univ.filter (fun e => N.dst e = v)).card := by
  have h := N.sum_in_rev (fun _ => (1 : ℝ)) v
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h
  exact_mod_cast h.symm

/-- BOTTOM. Never turning back, written out: the new count on `e` is the count at `src e` less what
came along `rev e`, shared among `q − 1` links. -/
lemma noTurn_eq (q : ℕ) (f : L → ℝ) (e : L) :
    N.noTurn q f e = (N.p f (N.src e) - f (N.rev e)) / ((q : ℝ) - 1) := by
  have h : ∀ e', (if N.dst e' = N.src e then f e' else 0) =
      (if N.dst e' = N.src e ∧ e' ≠ N.rev e then f e' else 0) +
        (if e' = N.rev e then f e' else 0) := by
    intro e'
    by_cases h1 : e' = N.rev e
    · subst h1; simp [N.dst_rev]
    · by_cases h2 : N.dst e' = N.src e <;> simp [h1, h2]
  have hs : N.p f (N.src e) =
      (∑ e' ∈ univ.filter (fun e' => N.dst e' = N.src e ∧ e' ≠ N.rev e), f e') + f (N.rev e) := by
    unfold p
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_congr rfl (fun e' _ => h e'),
      Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp
  unfold noTurn
  rw [hs]; ring

/-- BOTTOM. The total of the cell counts is the total over links: each link ends at one cell. -/
lemma sum_p (g : L → ℝ) : ∑ v, N.p g v = ∑ e, g e :=
  Finset.sum_fiberwise (univ : Finset L) N.dst g

/-- BOTTOM. Item 1: the plain hop makes the new cell counts the neighbours' mean. -/
theorem hop_is_mean (q : ℕ) (f : L → ℝ) (v : V) :
    N.p (N.hop q f) v = N.mean q (N.p f) v := by
  unfold hop mean
  rw [Net.p, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  ring

/-- BOTTOM. The key count: what sits on the reversed links of the links arriving at `v`, one tick
after `f₀`, is everything that was at `v` in `f₀`. -/
lemma back_is_old (q : ℕ) (hq : 2 ≤ q)
    (hdeg : ∀ v, (univ.filter (fun e => N.dst e = v)).card = q) (f₀ : L → ℝ) (v : V) :
    ∑ e ∈ univ.filter (fun e => N.dst e = v), N.noTurn q f₀ (N.rev e) = N.p f₀ v := by
  have hq1 : (q : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  rw [N.sum_in_rev (N.noTurn q f₀) v]
  have hc : ∀ e ∈ univ.filter (fun e => N.src e = v),
      N.noTurn q f₀ e = (N.p f₀ v - f₀ (N.rev e)) / ((q : ℝ) - 1) := by
    intro e he
    rw [N.noTurn_eq, (Finset.mem_filter.1 he).2]
  rw [Finset.sum_congr rfl hc, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const,
    nsmul_eq_mul, N.card_out, hdeg]
  have hb := N.sum_in_rev (fun e => f₀ (N.rev e)) v
  simp only [N.rev_rev] at hb
  rw [← hb]
  change ((q : ℝ) * N.p f₀ v - N.p f₀ v) / ((q : ℝ) - 1) = N.p f₀ v
  field_simp

/-- BOTTOM. Item 2: things that never turn back obey, on any regular net of degree `q ≥ 2`,
`p₂ = (q/(q−1)) · mean p₁ − (1/(q−1)) · p₀`. -/
theorem no_return_rule (q : ℕ) (hq : 2 ≤ q)
    (hdeg : ∀ v, (univ.filter (fun e => N.dst e = v)).card = q)
    (f₀ f₁ f₂ : L → ℝ) (h₁ : f₁ = N.noTurn q f₀) (h₂ : f₂ = N.noTurn q f₁) (v : V) :
    N.p f₂ v = ((q : ℝ) / ((q : ℝ) - 1)) * N.mean q (N.p f₁) v
      - (1 / ((q : ℝ) - 1)) * N.p f₀ v := by
  have hq0 : (q : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have hq1 : (q : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have hback := N.back_is_old q hq hdeg f₀ v
  rw [← h₁] at hback
  have hp : N.p f₂ v = (∑ e ∈ univ.filter (fun e => N.dst e = v), N.p f₁ (N.src e)
      - N.p f₀ v) / ((q : ℝ) - 1) := by
    rw [h₂, Net.p]
    simp_rw [N.noTurn_eq]
    rw [← Finset.sum_div, Finset.sum_sub_distrib, hback]
  rw [hp]
  unfold mean
  field_simp

/-- BOTTOM. Item 3: with two links a cell, things that never turn back obey
`p₂ + p₀ = 2 · mean p₁`: the rule in time with nothing written. -/
theorem two_links_is_the_wave_rule
    (hdeg : ∀ v, (univ.filter (fun e => N.dst e = v)).card = 2)
    (f₀ f₁ f₂ : L → ℝ) (h₁ : f₁ = N.noTurn 2 f₀) (h₂ : f₂ = N.noTurn 2 f₁) (v : V) :
    N.p f₂ v + N.p f₀ v = 2 * N.mean 2 (N.p f₁) v := by
  have h := N.no_return_rule 2 le_rfl hdeg f₀ f₁ f₂ h₁ h₂ v
  rw [h]
  norm_num

/-- BOTTOM. Item 5a: the plain hop keeps the total count. -/
theorem hop_total_kept (q : ℕ) (hq : 0 < q)
    (hdeg : ∀ v, (univ.filter (fun e => N.dst e = v)).card = q) (f : L → ℝ) :
    ∑ v, N.p (N.hop q f) v = ∑ v, N.p f v := by
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [N.sum_p (N.hop q f)]
  unfold hop
  rw [← Finset.sum_fiberwise (univ : Finset L) N.src (fun e => N.p f (N.src e) / (q : ℝ))]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  have hc : ∀ e ∈ univ.filter (fun e => N.src e = v), N.p f (N.src e) / q = N.p f v / q := by
    intro e he; rw [(Finset.mem_filter.1 he).2]
  rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, N.card_out, hdeg]
  field_simp

/-- BOTTOM. Item 5b: never turning back keeps the total count. -/
theorem noTurn_total_kept (q : ℕ) (hq : 2 ≤ q)
    (hdeg : ∀ v, (univ.filter (fun e => N.dst e = v)).card = q) (f : L → ℝ) :
    ∑ v, N.p (N.noTurn q f) v = ∑ v, N.p f v := by
  have hq1 : (q : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have hall : ∀ g : L → ℝ, ∑ v, N.p g v = ∑ e, g e := N.sum_p
  rw [hall, hall]
  simp_rw [N.noTurn_eq]
  rw [← Finset.sum_div, Finset.sum_sub_distrib]
  have hrev : ∑ e, f (N.rev e) = ∑ e, f e :=
    Equiv.sum_comp (Function.Involutive.toPerm N.rev N.rev_rev) f
  have hsrc : ∑ e, N.p f (N.src e) = (q : ℝ) * ∑ e, f e := by
    rw [← Finset.sum_fiberwise univ N.src (fun e => N.p f (N.src e)), ← hall, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    have hc : ∀ e ∈ univ.filter (fun e => N.src e = v), N.p f (N.src e) = N.p f v := by
      intro e he; rw [(Finset.mem_filter.1 he).2]
    rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, N.card_out, hdeg]
  rw [hrev, hsrc]
  field_simp

/-- BOTTOM. Item 6a: never turning back is linear, sums. -/
theorem noTurn_add (q : ℕ) (f g : L → ℝ) :
    N.noTurn q (f + g) = N.noTurn q f + N.noTurn q g := by
  funext e
  simp only [Pi.add_apply, N.noTurn_eq, p, Finset.sum_add_distrib]
  ring

/-- BOTTOM. Item 6a: never turning back is linear, differences. -/
theorem noTurn_sub (q : ℕ) (f g : L → ℝ) :
    N.noTurn q (f - g) = N.noTurn q f - N.noTurn q g := by
  funext e
  simp only [Pi.sub_apply, N.noTurn_eq, p, Finset.sum_sub_distrib]
  ring

/-- BOTTOM. The cell count of a sum or difference of tables is the sum or difference of counts. -/
lemma p_add (f g : L → ℝ) (v : V) : N.p (f + g) v = N.p f v + N.p g v := by
  simp [p, Finset.sum_add_distrib]

/-- BOTTOM. The cell count of a difference of tables is the difference of their counts. -/
lemma p_sub (f g : L → ℝ) (v : V) : N.p (f - g) v = N.p f v - N.p g v := by
  simp [p, Finset.sum_sub_distrib]

/-- BOTTOM. Item 6: if the plus table and the minus table each never turn back, their sum and
their difference obey the same rule in time as each table. -/
theorem two_tables_streams (q : ℕ) (hq : 2 ≤ q)
    (hdeg : ∀ v, (univ.filter (fun e => N.dst e = v)).card = q)
    (a₀ a₁ a₂ b₀ b₁ b₂ : L → ℝ)
    (ha₁ : a₁ = N.noTurn q a₀) (ha₂ : a₂ = N.noTurn q a₁)
    (hb₁ : b₁ = N.noTurn q b₀) (hb₂ : b₂ = N.noTurn q b₁) (v : V) :
    N.p (a₂ + b₂) v = ((q : ℝ) / ((q : ℝ) - 1)) * N.mean q (N.p (a₁ + b₁)) v
        - (1 / ((q : ℝ) - 1)) * N.p (a₀ + b₀) v ∧
      N.p (a₂ - b₂) v = ((q : ℝ) / ((q : ℝ) - 1)) * N.mean q (N.p (a₁ - b₁)) v
        - (1 / ((q : ℝ) - 1)) * N.p (a₀ - b₀) v := by
  constructor
  · exact N.no_return_rule q hq hdeg _ _ _ (by rw [ha₁, hb₁, N.noTurn_add])
      (by rw [ha₂, hb₂, N.noTurn_add]) v
  · exact N.no_return_rule q hq hdeg _ _ _ (by rw [ha₁, hb₁, N.noTurn_sub])
      (by rw [ha₂, hb₂, N.noTurn_sub]) v

/-- BOTTOM. Item 6, one direction: with two links a cell, the difference of the two tables'
streams and their sum both obey the wave rule `p₂ + p₀ = 2 · mean p₁`. -/
theorem two_tables_difference_wave
    (hdeg : ∀ v, (univ.filter (fun e => N.dst e = v)).card = 2)
    (a₀ a₁ a₂ b₀ b₁ b₂ : L → ℝ)
    (ha₁ : a₁ = N.noTurn 2 a₀) (ha₂ : a₂ = N.noTurn 2 a₁)
    (hb₁ : b₁ = N.noTurn 2 b₀) (hb₂ : b₂ = N.noTurn 2 b₁) (v : V) :
    N.p (a₂ - b₂) v + N.p (a₀ - b₀) v = 2 * N.mean 2 (N.p (a₁ - b₁)) v ∧
      N.p (a₂ + b₂) v + N.p (a₀ + b₀) v = 2 * N.mean 2 (N.p (a₁ + b₁)) v := by
  constructor
  · exact N.two_links_is_the_wave_rule hdeg _ _ _ (by rw [ha₁, hb₁, N.noTurn_sub])
      (by rw [ha₂, hb₂, N.noTurn_sub]) v
  · exact N.two_links_is_the_wave_rule hdeg _ _ _ (by rw [ha₁, hb₁, N.noTurn_add])
      (by rw [ha₂, hb₂, N.noTurn_add]) v

end Net

/-- BOTTOM. Item 4: the weights of the never-turning-back rule are those of the wave rule,
`(q/(q−1), 1/(q−1)) = (2, 1)`, exactly when `q = 2` (for `q ≥ 2`). -/
theorem coefficients_wave_iff (q : ℕ) (hq : 2 ≤ q) :
    ((q : ℝ) / ((q : ℝ) - 1) = 2 ∧ 1 / ((q : ℝ) - 1) = 1) ↔ q = 2 := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq1 : (q : ℝ) - 1 ≠ 0 := by linarith
  constructor
  · rintro ⟨_, h⟩
    rw [div_eq_iff hq1] at h
    have : (q : ℝ) = 2 := by linarith
    exact_mod_cast this
  · rintro rfl
    norm_num

/-- BOTTOM. Item 4: with eight links a cell the weights are `8/7` and `1/7`, not `2` and `1`. -/
theorem eight_links_is_not :
    ((8 : ℕ) : ℝ) / (((8 : ℕ) : ℝ) - 1) = 8 / 7 ∧ 1 / (((8 : ℕ) : ℝ) - 1) = 1 / 7 ∧
      ((8 : ℕ) : ℝ) / (((8 : ℕ) : ℝ) - 1) ≠ 2 ∧ 1 / (((8 : ℕ) : ℝ) - 1) ≠ 1 := by
  norm_num

/-! ## On a line -/

/-- One tick of never turning back on a line (two links a cell): what arrived from the left goes on
to the right, what arrived from the right goes on to the left. `r x` is what arrived at `x` from
`x − 1`, `l x` what arrived at `x` from `x + 1`. -/
def lineStep (s : (ℤ → ℝ) × (ℤ → ℝ)) : (ℤ → ℝ) × (ℤ → ℝ) :=
  (fun x => s.1 (x - 1), fun x => s.2 (x + 1))

/-- BOTTOM. After `t` ticks the right-movers are shifted `t` cells right and the left-movers `t`
cells left. -/
theorem line_step_iter (R Lf : ℤ → ℝ) (t : ℕ) :
    (lineStep^[t] (R, Lf)) = (fun x => R (x - t), fun x => Lf (x + t)) := by
  induction t with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [lineStep, Prod.mk.injEq]
    constructor
    · funext x; congr 1; push_cast; ring
    · funext x; congr 1; push_cast; ring

/-- BOTTOM. Item 7: the cell counts `u(x, t) = R(x − t) + L(x + t)` of right-movers and
left-movers obey `u(x, t+1) + u(x, t−1) = u(x+1, t) + u(x−1, t)`, the wave rule on a line. -/
theorem streams_solve_wave (R Lf : ℤ → ℝ) (x t : ℤ) :
    let u : ℤ → ℤ → ℝ := fun x t => R (x - t) + Lf (x + t)
    u x (t + 1) + u x (t - 1) = u (x + 1) t + u (x - 1) t := by
  intro u
  simp only [u]
  have e1 : x - (t + 1) = x - 1 - t := by ring
  have e2 : x + (t + 1) = x + 1 + t := by ring
  have e3 : x - (t - 1) = x + 1 - t := by ring
  have e4 : x + (t - 1) = x - 1 + t := by ring
  rw [e1, e2, e3, e4]
  ring

end TopDown.Charge.LightStreams
