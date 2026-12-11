import Mathlib
import TopDown.Rule.RuleSource

/-!
# The in-between: the half, the growth on links, and the silent patterns (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOT-028, BOT-029, BOT-031
**Shows:**
- Formalises top-down statements including pour_out, leaving_total, half_is_the_in_between, rule_for_the_in_between, link_pair_is_cell_share, link_pair_is_cell_share_pour.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Rule.InBetween

open Finset TopDown.Charge.LightStreams TopDown.Rule.RuleInTime TopDown.Rule.RuleSource

set_option linter.unusedSectionVars false

variable {V L : Type*} [Fintype V] [Fintype L] [DecidableEq V] [DecidableEq L]
variable (N : Net V L)

/-! ## The half is the in-between -/

/-- BOTTOM. Helper: the record poured on the links leaving `v` adds up to `S v`. -/
lemma pour_out (q : ℕ) (hq : 1 ≤ q)
    (hdeg : ∀ v, (univ.filter (fun e => N.dst e = v)).card = q) (S : V → ℝ) (v : V) :
    ∑ e ∈ univ.filter (fun e => N.src e = v), pour N q S e = S v := by
  have hq0 : (q : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have hc : ∀ e ∈ univ.filter (fun e => N.src e = v), pour N q S e = S v / q := by
    intro e he; unfold pour; rw [(Finset.mem_filter.1 he).2]
  rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, N.card_out, hdeg]
  field_simp

/-- BOTTOM. With matter pouring, what leaves a cell in a tick is what arrived plus the record
poured: `Σ_{src e = v} (scatter f + pour S) e = p f v + S v`. -/
theorem leaving_total (q : ℕ) (hq : 1 ≤ q)
    (hdeg : ∀ v, (univ.filter (fun e => N.dst e = v)).card = q) (f : L → ℝ) (S : V → ℝ) (v : V) :
    ∑ e ∈ univ.filter (fun e => N.src e = v), (scatter N q f + pour N q S) e = N.p f v + S v := by
  simp only [Pi.add_apply]
  rw [Finset.sum_add_distrib, scatter_keeps_each_cell N q hq hdeg f v, pour_out N q hq hdeg S v]

/-- The in-between at a cell: the mean of what arrives there and what leaves it in the same tick. -/
noncomputable def inb (q : ℕ) (f : L → ℝ) (S : V → ℝ) (v : V) : ℝ :=
  (N.p f v + ∑ e ∈ univ.filter (fun e => N.src e = v), (scatter N q f + pour N q S) e) / 2

/-- BOTTOM. The mean of what arrives at a cell and what leaves it is what arrived plus half the
record; where there is no matter, arriving and leaving are equal and the in-between is `p f v`. -/
theorem half_is_the_in_between (q : ℕ) (hq : 1 ≤ q)
    (hdeg : ∀ v, (univ.filter (fun e => N.dst e = v)).card = q) (f : L → ℝ) (S : V → ℝ) (v : V) :
    inb N q f S v = N.p f v + S v / 2 ∧
      (S v = 0 → ∑ e ∈ univ.filter (fun e => N.src e = v), (scatter N q f + pour N q S) e
          = N.p f v ∧ inb N q f S v = N.p f v) := by
  have h := leaving_total N q hq hdeg f S v
  refine ⟨?_, fun h0 => ⟨?_, ?_⟩⟩
  · unfold inb; rw [h]; ring
  · rw [h, h0, add_zero]
  · unfold inb; rw [h, h0]; ring

/-- BOTTOM. The rule in time for the in-between: with `f₁ = scatter f₀ + pour S0`,
`f₂ = scatter f₁ + pour S1` and any `S2`, `inb₂ + inb₀ = 2 · mean inb₁ + (S₂ − S₀)/2`. No half
is put in: it comes from taking the in-between of arriving and leaving. -/
theorem rule_for_the_in_between (q : ℕ) (hq : 1 ≤ q)
    (hdeg : ∀ v, (univ.filter (fun e => N.dst e = v)).card = q)
    (f₀ f₁ f₂ : L → ℝ) (S0 S1 S2 : V → ℝ)
    (h₁ : f₁ = scatter N q f₀ + pour N q S0) (h₂ : f₂ = scatter N q f₁ + pour N q S1) (v : V) :
    inb N q f₂ S2 v + inb N q f₀ S0 v = 2 * N.mean q (inb N q f₁ S1) v + (S2 v - S0 v) / 2 := by
  have e1 : inb N q f₁ S1 = fun u => N.p f₁ u + S1 u / 2 := by
    funext u; exact (half_is_the_in_between N q hq hdeg f₁ S1 u).1
  rw [e1, (half_is_the_in_between N q hq hdeg f₂ S2 v).1,
    (half_is_the_in_between N q hq hdeg f₀ S0 v).1]
  exact record_source N q hq hdeg f₀ f₁ f₂ S0 S1 S2 h₁ h₂ v

/-! ## The growth on links is cancelled in a pair -/

/-- BOTTOM. What arrives on a link plus what goes back on that same link in the next tick is the
cell's even share of all that arrived: `f e + scatter f (rev e) = (2/q) · p f (dst e)`. Any net. -/
theorem link_pair_is_cell_share (q : ℕ) (f : L → ℝ) (e : L) :
    f e + scatter N q f (N.rev e) = (2 / (q : ℝ)) * N.p f (N.dst e) := by
  unfold scatter
  rw [N.src_rev, N.rev_rev]
  ring

/-- BOTTOM. The same with matter pouring: `f e + (scatter f + pour S)(rev e)
= (2/q) · p f (dst e) + S (dst e)/q`. Any net. -/
theorem link_pair_is_cell_share_pour (q : ℕ) (f : L → ℝ) (S : V → ℝ) (e : L) :
    f e + (scatter N q f + pour N q S) (N.rev e)
      = (2 / (q : ℝ)) * N.p f (N.dst e) + S (N.dst e) / q := by
  simp only [Pi.add_apply]
  unfold pour
  rw [N.src_rev]
  linarith [link_pair_is_cell_share N q f e]

/-- BOTTOM. Where the cell amounts stand still at both ends of a link with no record there, the
link amount grows by `(2/q)(P(src e) − P(dst e))` every pair of ticks, while the pair
"arrived now on `e` + sent back next tick on `rev e`" is `(2/q) · P (dst e)` at every tick. -/
theorem unbounded_part_cancels (q : ℕ) (f : ℕ → L → ℝ) (S : ℕ → V → ℝ) (P : V → ℝ)
    (hf : ∀ t, f (t + 1) = scatter N q (f t) + pour N q (S t)) (e : L)
    (hs : ∀ t, S t (N.src e) = 0) (hd : ∀ t, S t (N.dst e) = 0)
    (hPs : ∀ t, N.p (f t) (N.src e) = P (N.src e)) (hPd : ∀ t, N.p (f t) (N.dst e) = P (N.dst e)) :
    (∀ n : ℕ, f (2 * n) e = f 0 e + n * ((2 / (q : ℝ)) * (P (N.src e) - P (N.dst e)))) ∧
      (∀ t : ℕ, f t e + f (t + 1) (N.rev e) = (2 / (q : ℝ)) * P (N.dst e)) := by
  refine ⟨static_field_grows_on_links_away N q f S P hf e hs hd hPs hPd, fun t => ?_⟩
  rw [hf t, link_pair_is_cell_share_pour, hPd t, hd t]
  ring

/-- BOTTOM. In the same situation: after `n` pairs of ticks the link amount is its start plus `n`
times the field's step across the link; over each pair of ticks it gains exactly that step. -/
theorem growth_is_the_running_total_of_the_slope (q : ℕ) (f : ℕ → L → ℝ) (S : ℕ → V → ℝ)
    (P : V → ℝ) (hf : ∀ t, f (t + 1) = scatter N q (f t) + pour N q (S t)) (e : L)
    (hs : ∀ t, S t (N.src e) = 0) (hd : ∀ t, S t (N.dst e) = 0)
    (hPs : ∀ t, N.p (f t) (N.src e) = P (N.src e)) (hPd : ∀ t, N.p (f t) (N.dst e) = P (N.dst e))
    (n : ℕ) :
    f (2 * n) e = f 0 e + n * ((2 / (q : ℝ)) * (P (N.src e) - P (N.dst e))) ∧
      f (2 * (n + 1)) e - f (2 * n) e = (2 / (q : ℝ)) * (P (N.src e) - P (N.dst e)) := by
  have g := static_field_grows_on_links_away N q f S P hf e hs hd hPs hPd
  refine ⟨g n, ?_⟩
  rw [g n, g (n + 1)]
  push_cast
  ring

/-! ## Silent patterns -/

/-- BOTTOM. Helper: the neighbours' mean is additive. -/
lemma mean_add (q : ℕ) (g h : V → ℝ) (v : V) :
    N.mean q (fun u => g u + h u) v = N.mean q g v + N.mean q h v := by
  unfold Net.mean
  rw [Finset.sum_add_distrib]
  ring

/-- A field on cells in time obeys the rule in time with source `s`. -/
def RuleWith (q : ℕ) (P s : ℕ → V → ℝ) : Prop :=
  ∀ t v, P (t + 2) v + P t v = 2 * N.mean q (P (t + 1)) v + s t v

/-- A field on cells in time obeys the rule in time with no source. -/
def RuleNoSource (q : ℕ) (P : ℕ → V → ℝ) : Prop :=
  ∀ t v, P (t + 2) v + P t v = 2 * N.mean q (P (t + 1)) v

/-- Silent: obeys the rule in time with no source, and its neighbours' mean is nothing at every
cell and tick. -/
def Silent (q : ℕ) (P : ℕ → V → ℝ) : Prop :=
  RuleNoSource N q P ∧ ∀ t v, N.mean q (P t) v = 0

/-- The sum of a field over a pair of ticks. -/
def pairSum (P : ℕ → V → ℝ) : ℕ → V → ℝ := fun t v => P (t + 2) v + P t v

/-- BOTTOM. A silent field has `P (t+2) = −P t`, so `P (t+4) = P t` (period four) and
`P (t+2) + P t = 0`: each cell only flips its own sign every two ticks. -/
theorem silent_flips (q : ℕ) (P : ℕ → V → ℝ) (hP : Silent N q P) (t : ℕ) (v : V) :
    P (t + 2) v = -P t v ∧ P (t + 4) v = P t v ∧ P (t + 2) v + P t v = 0 := by
  have h : ∀ t, P (t + 2) v + P t v = 0 := by
    intro t
    have := hP.1 t v
    rw [hP.2 (t + 1) v] at this
    linarith
  have h2 := h (t + 2)
  refine ⟨by linarith [h t], ?_, h t⟩
  have : t + 2 + 2 = t + 4 := by ring
  rw [this] at h2
  linarith [h t]

/-- BOTTOM. If `P` obeys the rule in time with source `s`, its sum over a pair of ticks obeys the
same rule with the source summed over a pair of ticks. -/
theorem two_tick_sum_obeys_the_rule (q : ℕ) (P s : ℕ → V → ℝ) (hP : RuleWith N q P s) :
    RuleWith N q (pairSum P) (pairSum s) := by
  intro t v
  have a := hP (t + 2) v
  have b := hP t v
  have m := mean_add N q (P (t + 1 + 2)) (P (t + 1)) v
  have e1 : t + 2 + 2 = t + 4 := by ring
  have e2 : t + 2 + 1 = t + 1 + 2 := by ring
  rw [e1, e2] at a
  unfold pairSum
  rw [m]
  have e3 : t + 2 + 2 = t + 4 := by ring
  rw [e3]
  linarith

/-- BOTTOM. The same with no source. -/
theorem two_tick_sum_obeys_the_rule_no_source (q : ℕ) (P : ℕ → V → ℝ)
    (hP : RuleNoSource N q P) : RuleNoSource N q (pairSum P) := by
  have h : RuleWith N q P (fun _ _ => 0) := by
    intro t v; rw [hP t v]; ring
  intro t v
  have := two_tick_sum_obeys_the_rule N q P _ h t v
  simp only [pairSum, add_zero] at this
  simp only [pairSum]
  linarith

/-- BOTTOM. If `P = A + B` with `B` silent, the sum of `P` over a pair of ticks is that of `A`:
a reading taken over a pair of ticks does not see silent patterns. -/
theorem silent_part_drops_out (q : ℕ) (A B : ℕ → V → ℝ) (hB : Silent N q B) :
    pairSum (A + B) = pairSum A := by
  funext t v
  simp only [pairSum, Pi.add_apply]
  linarith [(silent_flips N q B hB t v).2.2]

/-! ## Silent states on links -/

/-- BOTTOM. On any net, a link state whose amounts add to nothing at every cell scatters to minus
itself turned round: `scatter f e = −f (rev e)`; and the new cell amounts are minus those of
`turn f`. -/
theorem silent_on_links_scatter (q : ℕ) (f : L → ℝ) (hp : ∀ v, N.p f v = 0) :
    scatter N q f = (fun e => -f (N.rev e)) ∧
      ∀ v, N.p (scatter N q f) v = -N.p (turn N f) v := by
  have hs : scatter N q f = fun e => -f (N.rev e) := by
    funext e; unfold scatter; rw [hp]; ring
  refine ⟨hs, fun v => ?_⟩
  rw [hs]
  unfold Net.p turn
  rw [Finset.sum_neg_distrib]

/-- BOTTOM. On any net, under `p f = 0` and `p (turn f) = 0` everywhere: `scatter (scatter f) = f`
and `p (scatter f) = 0`. The state swings back and forth with period two and no cell amount ever
shows it. -/
theorem silent_on_links (q : ℕ) (f : L → ℝ) (hp : ∀ v, N.p f v = 0)
    (ht : ∀ v, N.p (turn N f) v = 0) :
    scatter N q (scatter N q f) = f ∧ ∀ v, N.p (scatter N q f) v = 0 := by
  obtain ⟨hs, hps⟩ := silent_on_links_scatter N q f hp
  have hps0 : ∀ v, N.p (scatter N q f) v = 0 := by intro v; rw [hps, ht]; ring
  refine ⟨?_, hps0⟩
  funext e
  have := (silent_on_links_scatter N q (scatter N q f) hps0).1
  rw [this, hs]
  simp [N.rev_rev]

/-- BOTTOM. On any net, the cell amounts stay nothing at every tick exactly when both the arriving
amounts and the turned-round amounts add to nothing at every cell. -/
theorem silent_on_links_iff (q : ℕ) (f : L → ℝ) :
    (∀ n : ℕ, ∀ v, N.p ((scatter N q)^[n] f) v = 0) ↔
      ((∀ v, N.p f v = 0) ∧ ∀ v, N.p (turn N f) v = 0) := by
  constructor
  · intro h
    have h0 : ∀ v, N.p f v = 0 := h 0
    refine ⟨h0, fun v => ?_⟩
    have h1 := h 1 v
    simp only [Function.iterate_one] at h1
    rw [(silent_on_links_scatter N q f h0).2 v] at h1
    linarith
  · rintro ⟨hp, ht⟩
    obtain ⟨hss, hps⟩ := silent_on_links N q f hp ht
    have key : ∀ n : ℕ, (scatter N q)^[2 * n] f = f ∧ (scatter N q)^[2 * n + 1] f = scatter N q f := by
      intro n
      induction n with
      | zero => simp
      | succ k ih =>
        have e1 : 2 * (k + 1) = 2 * k + 1 + 1 := by ring
        have e2 : 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 := by ring
        refine ⟨?_, ?_⟩
        · rw [e1, Function.iterate_succ_apply', ih.2, hss]
        · rw [e2, Function.iterate_succ_apply', Function.iterate_succ_apply', ih.2, hss]
    intro n v
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · rw [(key k).1]; exact hp v
    · rw [(key k).2]; exact hps v

/-- BOTTOM. On any net, a flow (each link carries minus what its reverse carries) with no source at
any cell (what leaves each cell adds to nothing) meets the condition: `p f = 0`, `p (turn f) = 0`. -/
theorem flow_is_silent (f : L → ℝ) (hanti : ∀ e, f (N.rev e) = -f e)
    (hsrc : ∀ v, ∑ e ∈ univ.filter (fun e => N.src e = v), f e = 0) :
    (∀ v, N.p f v = 0) ∧ ∀ v, N.p (turn N f) v = 0 := by
  have ht : ∀ v, N.p (turn N f) v = 0 := by
    intro v
    show ∑ e ∈ univ.filter (fun e => N.dst e = v), f (N.rev e) = 0
    rw [N.sum_in_rev f v, hsrc]
  refine ⟨fun v => ?_, ht⟩
  have := ht v
  unfold Net.p turn at this
  simp only [hanti, Finset.sum_neg_distrib, neg_eq_zero] at this
  exact this

/-- BOTTOM. Scattering `n` times is additive. -/
lemma scatter_iterate_add (q : ℕ) (f g : L → ℝ) (n : ℕ) :
    (scatter N q)^[n] (f + g) = (scatter N q)^[n] f + (scatter N q)^[n] g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
      ih, scatter_add]

/-- BOTTOM. On any net, adding a silent link state (`p g = 0`, `p (turn g) = 0`) changes no cell
amount at any later tick. -/
theorem silent_links_unseen (q : ℕ) (f g : L → ℝ) (hp : ∀ v, N.p g v = 0)
    (ht : ∀ v, N.p (turn N g) v = 0) (n : ℕ) (v : V) :
    N.p ((scatter N q)^[n] (f + g)) v = N.p ((scatter N q)^[n] f) v := by
  rw [scatter_iterate_add]
  have h0 := ((silent_on_links_iff N q g).2 ⟨hp, ht⟩) n v
  have : N.p ((scatter N q)^[n] f + (scatter N q)^[n] g) v =
      N.p ((scatter N q)^[n] f) v + N.p ((scatter N q)^[n] g) v := by
    unfold Net.p; simp only [Pi.add_apply]; rw [Finset.sum_add_distrib]
  rw [this, h0, add_zero]

/-! ## What the outside sees -/

/-- BOTTOM. At a cell `v` with no matter (`S v = 0`): its amount, the in-between, is what arrives;
adding any silent link state changes none of its amounts at any tick; and adding any silent field
changes none of its sums over a pair of ticks. -/
theorem what_the_outside_sees (q : ℕ) (hq : 1 ≤ q)
    (hdeg : ∀ v, (univ.filter (fun e => N.dst e = v)).card = q) (v : V)
    (f : L → ℝ) (S : V → ℝ) (hS : S v = 0)
    (g : L → ℝ) (hg : ∀ u, N.p g u = 0) (hgt : ∀ u, N.p (turn N g) u = 0)
    (A B : ℕ → V → ℝ) (hB : Silent N q B) :
    inb N q f S v = N.p f v ∧
      (∀ n : ℕ, N.p ((scatter N q)^[n] (f + g)) v = N.p ((scatter N q)^[n] f) v) ∧
      (∀ t : ℕ, pairSum (A + B) t v = pairSum A t v) := by
  refine ⟨((half_is_the_in_between N q hq hdeg f S v).2 hS).2,
    fun n => silent_links_unseen N q f g hg hgt n v, fun t => ?_⟩
  rw [silent_part_drops_out N q A B hB]

end TopDown.Rule.InBetween
