import Mathlib
import TopDown.Rule.InBetween

/-!
# The rule at rest from scattering: ticks and bits apart (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOT-033, BOT-034, STA-014, WAL-080
**Shows:**
- Formalises top-down statements including pour_neg, mean_sub, mean_const, ticks_rule, bits_rule, budget_rule.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Rule.RestFromScatter

open Finset TopDown.Charge.LightStreams TopDown.Rule.RuleInTime TopDown.Rule.RuleSource TopDown.Rule.InBetween

set_option linter.unusedSectionVars false

variable {V L : Type*} [Fintype V] [Fintype L] [DecidableEq V] [DecidableEq L]
variable (N : Net V L)

/-! ## Helpers -/

/-- BOTTOM. Pouring a used-up record is minus pouring the record. -/
lemma pour_neg (q : ℕ) (S : V → ℝ) : pour N q (-S) = -pour N q S := by
  funext e; simp [pour, neg_div]

/-- BOTTOM. The neighbours' mean of a difference is the difference of the means. -/
lemma mean_sub (q : ℕ) (g h : V → ℝ) (v : V) :
    N.mean q (fun u => g u - h u) v = N.mean q g v - N.mean q h v := by
  unfold Net.mean
  rw [Finset.sum_sub_distrib]
  ring

/-- BOTTOM. On a regular net the neighbours' mean of a field the same everywhere is that field. -/
lemma mean_const (q : ℕ) (hq : 1 ≤ q)
    (hdeg : ∀ v, (univ.filter (fun e => N.dst e = v)).card = q) (c : ℝ) (v : V) :
    N.mean q (fun _ => c) v = c := by
  have hq0 : (q : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  unfold Net.mean
  rw [Finset.sum_const, nsmul_eq_mul, hdeg]
  field_simp

/-! ## The two amounts apart -/

/-- BOTTOM. The ticks, poured as used up: `τ₂ + τ₀ = 2 · mean τ₁ − (S₂ − S₀)/2`. -/
theorem ticks_rule (q : ℕ) (hq : 1 ≤ q)
    (hdeg : ∀ v, (univ.filter (fun e => N.dst e = v)).card = q)
    (a₀ a₁ a₂ : L → ℝ) (S0 S1 S2 : V → ℝ)
    (ha₁ : a₁ = scatter N q a₀ + pour N q (-S0)) (ha₂ : a₂ = scatter N q a₁ + pour N q (-S1))
    (v : V) :
    inb N q a₂ (-S2) v + inb N q a₀ (-S0) v =
      2 * N.mean q (inb N q a₁ (-S1)) v - (S2 v - S0 v) / 2 := by
  have h := rule_for_the_in_between N q hq hdeg a₀ a₁ a₂ (-S0) (-S1) (-S2) ha₁ ha₂ v
  simp only [Pi.neg_apply] at h
  linarith

/-- BOTTOM. The bits, poured as gained: `η₂ + η₀ = 2 · mean η₁ + (S₂ − S₀)/2`. -/
theorem bits_rule (q : ℕ) (hq : 1 ≤ q)
    (hdeg : ∀ v, (univ.filter (fun e => N.dst e = v)).card = q)
    (b₀ b₁ b₂ : L → ℝ) (S0 S1 S2 : V → ℝ)
    (hb₁ : b₁ = scatter N q b₀ + pour N q S0) (hb₂ : b₂ = scatter N q b₁ + pour N q S1) (v : V) :
    inb N q b₂ S2 v + inb N q b₀ S0 v = 2 * N.mean q (inb N q b₁ S1) v + (S2 v - S0 v) / 2 :=
  rule_for_the_in_between N q hq hdeg b₀ b₁ b₂ S0 S1 S2 hb₁ hb₂ v

/-! ## Item 1: the budget -/

/-- The budget at a cell: ticks plus bits, each the in-between. -/
noncomputable def budget (q : ℕ) (a b : L → ℝ) (S : V → ℝ) (v : V) : ℝ :=
  inb N q a (-S) v + inb N q b S v

/-- The field at a cell: bits less ticks, each the in-between. -/
noncomputable def field (q : ℕ) (a b : L → ℝ) (S : V → ℝ) (v : V) : ℝ :=
  inb N q b S v - inb N q a (-S) v

/-- BOTTOM. The budget `τ + η` obeys the rule in time with no source at every cell, matter or not,
for any records: `B₂ + B₀ = 2 · mean B₁`. -/
theorem budget_rule (q : ℕ) (hq : 1 ≤ q)
    (hdeg : ∀ v, (univ.filter (fun e => N.dst e = v)).card = q)
    (a₀ a₁ a₂ b₀ b₁ b₂ : L → ℝ) (S0 S1 S2 : V → ℝ)
    (ha₁ : a₁ = scatter N q a₀ + pour N q (-S0)) (ha₂ : a₂ = scatter N q a₁ + pour N q (-S1))
    (hb₁ : b₁ = scatter N q b₀ + pour N q S0) (hb₂ : b₂ = scatter N q b₁ + pour N q S1) (v : V) :
    budget N q a₂ b₂ S2 v + budget N q a₀ b₀ S0 v = 2 * N.mean q (budget N q a₁ b₁ S1) v := by
  have ht := ticks_rule N q hq hdeg a₀ a₁ a₂ S0 S1 S2 ha₁ ha₂ v
  have hb := bits_rule N q hq hdeg b₀ b₁ b₂ S0 S1 S2 hb₁ hb₂ v
  have hm : N.mean q (budget N q a₁ b₁ S1) v =
      N.mean q (inb N q a₁ (-S1)) v + N.mean q (inb N q b₁ S1) v :=
    InBetween.mean_add N q _ _ v
  rw [hm]
  unfold budget
  linarith

/-- BOTTOM. The budget is just what arrived, ticks plus bits: the two halves of the record
cancel. -/
theorem budget_is_arrived (q : ℕ) (hq : 1 ≤ q)
    (hdeg : ∀ v, (univ.filter (fun e => N.dst e = v)).card = q)
    (a b : L → ℝ) (S : V → ℝ) (v : V) :
    budget N q a b S v = N.p (a + b) v := by
  unfold budget
  rw [(half_is_the_in_between N q hq hdeg a (-S) v).1, (half_is_the_in_between N q hq hdeg b S v).1,
    N.p_add]
  simp only [Pi.neg_apply]
  ring

/-- BOTTOM. Ticks plus bits on links scatter with no pour at all: the record poured as bits gained
and as ticks used up cancels. Any net. -/
theorem budget_links_scatter (q : ℕ) (a₀ a₁ b₀ b₁ : L → ℝ) (S0 : V → ℝ)
    (ha₁ : a₁ = scatter N q a₀ + pour N q (-S0)) (hb₁ : b₁ = scatter N q b₀ + pour N q S0) :
    a₁ + b₁ = scatter N q (a₀ + b₀) := by
  rw [ha₁, hb₁, scatter_add, pour_neg]
  abel

/-- BOTTOM. The total of ticks plus bits over all links is kept by a tick. -/
theorem budget_links_total_kept (q : ℕ) (hq : 1 ≤ q)
    (hdeg : ∀ v, (univ.filter (fun e => N.dst e = v)).card = q)
    (a₀ a₁ b₀ b₁ : L → ℝ) (S0 : V → ℝ)
    (ha₁ : a₁ = scatter N q a₀ + pour N q (-S0)) (hb₁ : b₁ = scatter N q b₀ + pour N q S0) :
    ∑ e, (a₁ + b₁) e = ∑ e, (a₀ + b₀) e := by
  rw [budget_links_scatter N q a₀ a₁ b₀ b₁ S0 ha₁ hb₁]
  exact scatter_keeps_total N q hq hdeg _

/-! ## Item 2: the field bits less ticks -/

/-- BOTTOM. The field `F = η − τ` obeys the rule in time with source `S₂ − S₀`: twice what
`record_source` gives for one amount. -/
theorem field_rule (q : ℕ) (hq : 1 ≤ q)
    (hdeg : ∀ v, (univ.filter (fun e => N.dst e = v)).card = q)
    (a₀ a₁ a₂ b₀ b₁ b₂ : L → ℝ) (S0 S1 S2 : V → ℝ)
    (ha₁ : a₁ = scatter N q a₀ + pour N q (-S0)) (ha₂ : a₂ = scatter N q a₁ + pour N q (-S1))
    (hb₁ : b₁ = scatter N q b₀ + pour N q S0) (hb₂ : b₂ = scatter N q b₁ + pour N q S1) (v : V) :
    field N q a₂ b₂ S2 v + field N q a₀ b₀ S0 v =
      2 * N.mean q (field N q a₁ b₁ S1) v + (S2 v - S0 v) := by
  have ht := ticks_rule N q hq hdeg a₀ a₁ a₂ S0 S1 S2 ha₁ ha₂ v
  have hb := bits_rule N q hq hdeg b₀ b₁ b₂ S0 S1 S2 hb₁ hb₂ v
  have hm : N.mean q (field N q a₁ b₁ S1) v =
      N.mean q (inb N q b₁ S1) v - N.mean q (inb N q a₁ (-S1)) v :=
    mean_sub N q _ _ v
  rw [hm]
  unfold field
  linarith

/-- BOTTOM. With the record growing by `w` a tick, the field's source is `2w`. -/
theorem field_rule_written (q : ℕ) (hq : 1 ≤ q)
    (hdeg : ∀ v, (univ.filter (fun e => N.dst e = v)).card = q)
    (a₀ a₁ a₂ b₀ b₁ b₂ : L → ℝ) (S0 S1 S2 w : V → ℝ) (hS1 : S1 = S0 + w) (hS2 : S2 = S1 + w)
    (ha₁ : a₁ = scatter N q a₀ + pour N q (-S0)) (ha₂ : a₂ = scatter N q a₁ + pour N q (-S1))
    (hb₁ : b₁ = scatter N q b₀ + pour N q S0) (hb₂ : b₂ = scatter N q b₁ + pour N q S1) (v : V) :
    field N q a₂ b₂ S2 v + field N q a₀ b₀ S0 v =
      2 * N.mean q (field N q a₁ b₁ S1) v + 2 * w v := by
  rw [field_rule N q hq hdeg a₀ a₁ a₂ b₀ b₁ b₂ S0 S1 S2 ha₁ ha₂ hb₁ hb₂ v, hS2, hS1]
  simp only [Pi.add_apply]
  ring

/-! ## Item 3: standing still -/

/-- BOTTOM. If the ticks `τ` stand still over three ticks (`T`) while the record grows by `w` a
tick, then `τ = mean τ − w/2`. -/
theorem ticks_standing (q : ℕ) (hq : 1 ≤ q)
    (hdeg : ∀ v, (univ.filter (fun e => N.dst e = v)).card = q)
    (a₀ a₁ a₂ : L → ℝ) (S0 S1 S2 w T : V → ℝ) (hS1 : S1 = S0 + w) (hS2 : S2 = S1 + w)
    (ha₁ : a₁ = scatter N q a₀ + pour N q (-S0)) (ha₂ : a₂ = scatter N q a₁ + pour N q (-S1))
    (hT0 : ∀ u, inb N q a₀ (-S0) u = T u) (hT1 : ∀ u, inb N q a₁ (-S1) u = T u)
    (hT2 : ∀ u, inb N q a₂ (-S2) u = T u) (v : V) :
    T v = N.mean q T v - w v / 2 := by
  have h := ticks_rule N q hq hdeg a₀ a₁ a₂ S0 S1 S2 ha₁ ha₂ v
  rw [show inb N q a₁ (-S1) = T from funext hT1, hT0, hT2, hS2, hS1] at h
  simp only [Pi.add_apply] at h
  linarith

/-- BOTTOM. If the bits `η` stand still over three ticks (`H`) while the record grows by `w` a
tick, then `η = mean η + w/2`. -/
theorem bits_standing (q : ℕ) (hq : 1 ≤ q)
    (hdeg : ∀ v, (univ.filter (fun e => N.dst e = v)).card = q)
    (b₀ b₁ b₂ : L → ℝ) (S0 S1 S2 w H : V → ℝ) (hS1 : S1 = S0 + w) (hS2 : S2 = S1 + w)
    (hb₁ : b₁ = scatter N q b₀ + pour N q S0) (hb₂ : b₂ = scatter N q b₁ + pour N q S1)
    (hH0 : ∀ u, inb N q b₀ S0 u = H u) (hH1 : ∀ u, inb N q b₁ S1 u = H u)
    (hH2 : ∀ u, inb N q b₂ S2 u = H u) (v : V) :
    H v = N.mean q H v + w v / 2 := by
  have h := bits_rule N q hq hdeg b₀ b₁ b₂ S0 S1 S2 hb₁ hb₂ v
  rw [show inb N q b₁ S1 = H from funext hH1, hH0, hH2, hS2, hS1] at h
  simp only [Pi.add_apply] at h
  linarith

/-- BOTTOM. Standing still (ticks `T`, bits `H`, record growing by `w` a tick), the static paper's
rule `τ = (1 − k) · mean τ`, `η = mean η + k · mean τ` holds at a cell exactly when what is
written there in a tick is `w = 2k · mean τ`. -/
theorem static_rule_iff (q : ℕ) (hq : 1 ≤ q)
    (hdeg : ∀ v, (univ.filter (fun e => N.dst e = v)).card = q)
    (a₀ a₁ a₂ b₀ b₁ b₂ : L → ℝ) (S0 S1 S2 w T H : V → ℝ) (hS1 : S1 = S0 + w) (hS2 : S2 = S1 + w)
    (ha₁ : a₁ = scatter N q a₀ + pour N q (-S0)) (ha₂ : a₂ = scatter N q a₁ + pour N q (-S1))
    (hb₁ : b₁ = scatter N q b₀ + pour N q S0) (hb₂ : b₂ = scatter N q b₁ + pour N q S1)
    (hT0 : ∀ u, inb N q a₀ (-S0) u = T u) (hT1 : ∀ u, inb N q a₁ (-S1) u = T u)
    (hT2 : ∀ u, inb N q a₂ (-S2) u = T u)
    (hH0 : ∀ u, inb N q b₀ S0 u = H u) (hH1 : ∀ u, inb N q b₁ S1 u = H u)
    (hH2 : ∀ u, inb N q b₂ S2 u = H u) (k : ℝ) (v : V) :
    (T v = (1 - k) * N.mean q T v ∧ H v = N.mean q H v + k * N.mean q T v) ↔
      w v = 2 * k * N.mean q T v := by
  have ht := ticks_standing N q hq hdeg a₀ a₁ a₂ S0 S1 S2 w T hS1 hS2 ha₁ ha₂ hT0 hT1 hT2 v
  have hb := bits_standing N q hq hdeg b₀ b₁ b₂ S0 S1 S2 w H hS1 hS2 hb₁ hb₂ hH0 hH1 hH2 v
  constructor
  · rintro ⟨h1, _⟩; linarith
  · intro h; constructor <;> linarith

/-- BOTTOM. The same in terms of the cell's own ticks: for `k ≠ 1`, standing still, the static
paper's rule holds at a cell exactly when `w = 2k τ / (1 − k)`. -/
theorem static_rule_iff_own (q : ℕ) (hq : 1 ≤ q)
    (hdeg : ∀ v, (univ.filter (fun e => N.dst e = v)).card = q)
    (a₀ a₁ a₂ b₀ b₁ b₂ : L → ℝ) (S0 S1 S2 w T H : V → ℝ) (hS1 : S1 = S0 + w) (hS2 : S2 = S1 + w)
    (ha₁ : a₁ = scatter N q a₀ + pour N q (-S0)) (ha₂ : a₂ = scatter N q a₁ + pour N q (-S1))
    (hb₁ : b₁ = scatter N q b₀ + pour N q S0) (hb₂ : b₂ = scatter N q b₁ + pour N q S1)
    (hT0 : ∀ u, inb N q a₀ (-S0) u = T u) (hT1 : ∀ u, inb N q a₁ (-S1) u = T u)
    (hT2 : ∀ u, inb N q a₂ (-S2) u = T u)
    (hH0 : ∀ u, inb N q b₀ S0 u = H u) (hH1 : ∀ u, inb N q b₁ S1 u = H u)
    (hH2 : ∀ u, inb N q b₂ S2 u = H u) (k : ℝ) (hk : k ≠ 1) (v : V) :
    (T v = (1 - k) * N.mean q T v ∧ H v = N.mean q H v + k * N.mean q T v) ↔
      w v = 2 * k * T v / (1 - k) := by
  rw [static_rule_iff N q hq hdeg a₀ a₁ a₂ b₀ b₁ b₂ S0 S1 S2 w T H hS1 hS2 ha₁ ha₂ hb₁ hb₂
    hT0 hT1 hT2 hH0 hH1 hH2 k v]
  have ht := ticks_standing N q hq hdeg a₀ a₁ a₂ S0 S1 S2 w T hS1 hS2 ha₁ ha₂ hT0 hT1 hT2 v
  have h1k : (1 : ℝ) - k ≠ 0 := sub_ne_zero.2 (Ne.symm hk)
  rw [eq_div_iff h1k]
  constructor
  · intro h; rw [ht, h]; ring
  · intro h
    rw [ht] at h
    -- w (1 − k) = 2k (mean T − w/2)  ⟺  w = 2k mean T
    linarith

/-- BOTTOM. Standing still, the ticks arriving at a cell are `τ + S/2` and grow by `w/2` a tick;
the ticks leaving are `τ − S/2` and fall by `w/2` a tick. So the arriving ticks do not stand still
at a cell with matter; the in-between `τ` and the neighbours' mean `mean τ = τ + w/2` do. -/
theorem arriving_and_leaving (q : ℕ) (hq : 1 ≤ q)
    (hdeg : ∀ v, (univ.filter (fun e => N.dst e = v)).card = q)
    (a₀ a₁ : L → ℝ) (S0 S1 w T : V → ℝ) (hS1 : S1 = S0 + w)
    (hT0 : ∀ u, inb N q a₀ (-S0) u = T u) (hT1 : ∀ u, inb N q a₁ (-S1) u = T u) (v : V) :
    N.p a₀ v = T v + S0 v / 2 ∧
      ∑ e ∈ univ.filter (fun e => N.src e = v), (scatter N q a₀ + pour N q (-S0)) e
        = T v - S0 v / 2 ∧
      N.p a₁ v - N.p a₀ v = w v / 2 := by
  have i0 := (half_is_the_in_between N q hq hdeg a₀ (-S0) v).1
  have i1 := (half_is_the_in_between N q hq hdeg a₁ (-S1) v).1
  have l0 := leaving_total N q hq hdeg a₀ (-S0) v
  rw [hT0] at i0
  rw [hT1] at i1
  have e1 := congrFun hS1 v
  simp only [Pi.neg_apply, Pi.add_apply] at i0 i1 e1
  simp only [Pi.neg_apply] at l0
  refine ⟨by linarith, by rw [l0]; linarith, by linarith⟩

/-! ## Item 4: where the two comes from -/

/-- BOTTOM. Standing still, each of ticks and bits sits `w/2` from its neighbours' mean, which is
a quarter of the record's growth over the two ticks the rule spans, `(S₂ − S₀)/4`; bits less
ticks sits `w` from its mean. The rule's source for one amount over two ticks is `(S₂ − S₀)/2 = w`
(the in-between shows half the record), and it is shared by the field at both ends, `P₂ + P₀ = 2P`.
So the static rule's move `k · mean τ` is `w/2`, half of what is written in a tick. -/
theorem where_the_two_comes_from (q : ℕ) (hq : 1 ≤ q)
    (hdeg : ∀ v, (univ.filter (fun e => N.dst e = v)).card = q)
    (a₀ a₁ a₂ b₀ b₁ b₂ : L → ℝ) (S0 S1 S2 w T H : V → ℝ) (hS1 : S1 = S0 + w) (hS2 : S2 = S1 + w)
    (ha₁ : a₁ = scatter N q a₀ + pour N q (-S0)) (ha₂ : a₂ = scatter N q a₁ + pour N q (-S1))
    (hb₁ : b₁ = scatter N q b₀ + pour N q S0) (hb₂ : b₂ = scatter N q b₁ + pour N q S1)
    (hT0 : ∀ u, inb N q a₀ (-S0) u = T u) (hT1 : ∀ u, inb N q a₁ (-S1) u = T u)
    (hT2 : ∀ u, inb N q a₂ (-S2) u = T u)
    (hH0 : ∀ u, inb N q b₀ S0 u = H u) (hH1 : ∀ u, inb N q b₁ S1 u = H u)
    (hH2 : ∀ u, inb N q b₂ S2 u = H u) (v : V) :
    N.mean q T v - T v = w v / 2 ∧ H v - N.mean q H v = w v / 2 ∧
      w v / 2 = (S2 v - S0 v) / 4 ∧
      (H v - T v) - N.mean q (fun u => H u - T u) v = w v := by
  have ht := ticks_standing N q hq hdeg a₀ a₁ a₂ S0 S1 S2 w T hS1 hS2 ha₁ ha₂ hT0 hT1 hT2 v
  have hb := bits_standing N q hq hdeg b₀ b₁ b₂ S0 S1 S2 w H hS1 hS2 hb₁ hb₂ hH0 hH1 hH2 v
  have hm := mean_sub N q H T v
  have e1 := congrFun hS1 v
  have e2 := congrFun hS2 v
  simp only [Pi.add_apply] at e1 e2
  refine ⟨by linarith, by linarith, by linarith, by rw [hm]; linarith⟩

/-! ## Item 5: budget one -/

/-- BOTTOM. Standing still with budget one in every cell (`τ + η = 1`), the shares
`α = τ/(τ+η)`, `ω = η/(τ+η)` obey the static paper's rule at a cell exactly when
`w = 2k · mean α`. -/
theorem budget_one_shares (q : ℕ) (hq : 1 ≤ q)
    (hdeg : ∀ v, (univ.filter (fun e => N.dst e = v)).card = q)
    (a₀ a₁ a₂ b₀ b₁ b₂ : L → ℝ) (S0 S1 S2 w T H : V → ℝ) (hS1 : S1 = S0 + w) (hS2 : S2 = S1 + w)
    (ha₁ : a₁ = scatter N q a₀ + pour N q (-S0)) (ha₂ : a₂ = scatter N q a₁ + pour N q (-S1))
    (hb₁ : b₁ = scatter N q b₀ + pour N q S0) (hb₂ : b₂ = scatter N q b₁ + pour N q S1)
    (hT0 : ∀ u, inb N q a₀ (-S0) u = T u) (hT1 : ∀ u, inb N q a₁ (-S1) u = T u)
    (hT2 : ∀ u, inb N q a₂ (-S2) u = T u)
    (hH0 : ∀ u, inb N q b₀ S0 u = H u) (hH1 : ∀ u, inb N q b₁ S1 u = H u)
    (hH2 : ∀ u, inb N q b₂ S2 u = H u) (hone : ∀ u, T u + H u = 1) (k : ℝ) (v : V) :
    let α : V → ℝ := fun u => T u / (T u + H u)
    let ω : V → ℝ := fun u => H u / (T u + H u)
    (α v = (1 - k) * N.mean q α v ∧ ω v = N.mean q ω v + k * N.mean q α v) ↔
      w v = 2 * k * N.mean q α v := by
  intro α ω
  have hα : α = T := by funext u; simp only [α, hone u, div_one]
  have hω : ω = H := by funext u; simp only [ω, hone u, div_one]
  rw [hα, hω]
  exact static_rule_iff N q hq hdeg a₀ a₁ a₂ b₀ b₁ b₂ S0 S1 S2 w T H hS1 hS2 ha₁ ha₂ hb₁ hb₂
    hT0 hT1 hT2 hH0 hH1 hH2 k v

/-- BOTTOM. With budget one in every cell on a regular net, the ticks' half of the static rule
`τ = (1 − k) · mean τ` gives the bits' half `η = mean η + k · mean τ`. -/
theorem budget_one_bits_follow (q : ℕ) (hq : 1 ≤ q)
    (hdeg : ∀ v, (univ.filter (fun e => N.dst e = v)).card = q)
    (T H : V → ℝ) (hone : ∀ u, T u + H u = 1) (k : ℝ) (v : V)
    (hT : T v = (1 - k) * N.mean q T v) :
    H v = N.mean q H v + k * N.mean q T v := by
  have hH : H = fun u => (fun _ => (1 : ℝ)) u - T u := by
    funext u; have := hone u; simp only; linarith
  have hm : N.mean q H v = 1 - N.mean q T v := by
    rw [hH, mean_sub, mean_const N q hq hdeg]
  have h1 := hone v
  rw [hm]
  linarith

/-! ## Item 6: the wall -/

/-- BOTTOM. Standing still, the ticks at a cell are nothing (`τ = 0`, the static rule with `k = 1`)
exactly when what is written there in a tick is `w = 2 · mean τ`: all the ticks the neighbours
offer, counted twice. -/
theorem wall (q : ℕ) (hq : 1 ≤ q)
    (hdeg : ∀ v, (univ.filter (fun e => N.dst e = v)).card = q)
    (a₀ a₁ a₂ : L → ℝ) (S0 S1 S2 w T : V → ℝ) (hS1 : S1 = S0 + w) (hS2 : S2 = S1 + w)
    (ha₁ : a₁ = scatter N q a₀ + pour N q (-S0)) (ha₂ : a₂ = scatter N q a₁ + pour N q (-S1))
    (hT0 : ∀ u, inb N q a₀ (-S0) u = T u) (hT1 : ∀ u, inb N q a₁ (-S1) u = T u)
    (hT2 : ∀ u, inb N q a₂ (-S2) u = T u) (v : V) :
    (T v = 0 ↔ w v = 2 * N.mean q T v) ∧ (T v = (1 - 1) * N.mean q T v ↔ T v = 0) := by
  have ht := ticks_standing N q hq hdeg a₀ a₁ a₂ S0 S1 S2 w T hS1 hS2 ha₁ ha₂ hT0 hT1 hT2 v
  refine ⟨⟨fun h => by linarith, fun h => by linarith⟩, by simp⟩

end TopDown.Rule.RestFromScatter
