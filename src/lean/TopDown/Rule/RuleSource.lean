import Mathlib
import TopDown.Rule.RuleInTime

/-!
# The rule in time: the source, and the three requirements (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOT-018, BOT-027, BOT-029
**Shows:**
- Formalises top-down statements including mean_add_half, record_source, source_is_what_is_written, steady_matter_static_rule, two_ticks_on_a_link_pour, two_ticks_on_a_link.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Rule.RuleSource

open Finset TopDown.Charge.LightStreams TopDown.Rule.RuleInTime

set_option linter.unusedSectionVars false

variable {V L : Type*} [Fintype V] [Fintype L] [DecidableEq V] [DecidableEq L]
variable (N : Net V L)

/-! ## Part 1: the source -/

/-- BOTTOM. Helper: the neighbours' mean of `g + h/2` is the mean of `g` plus half the mean of
`h`. -/
lemma mean_add_half (q : ℕ) (g h : V → ℝ) (v : V) :
    N.mean q (fun u => g u + h u / 2) v = N.mean q g v + N.mean q h v / 2 := by
  unfold Net.mean
  rw [Finset.sum_add_distrib, ← Finset.sum_div]
  ring

/-- BOTTOM (the rule in time with matter's record). If matter pours its whole record `S t` each
tick and the field is `P = p f + S/2`, then `P₂ + P₀ = 2 · mean P₁ + (S₂ − S₀)/2`. -/
theorem record_source (q : ℕ) (hq : 1 ≤ q)
    (hdeg : ∀ v, (univ.filter (fun e => N.dst e = v)).card = q)
    (f₀ f₁ f₂ : L → ℝ) (S0 S1 S2 : V → ℝ)
    (h₁ : f₁ = scatter N q f₀ + pour N q S0) (h₂ : f₂ = scatter N q f₁ + pour N q S1) (v : V) :
    (N.p f₂ v + S2 v / 2) + (N.p f₀ v + S0 v / 2) =
      2 * N.mean q (fun u => N.p f₁ u + S1 u / 2) v + (S2 v - S0 v) / 2 := by
  have h := with_a_source N q hq hdeg f₀ f₁ f₂ S0 S1 h₁ h₂ v
  rw [mean_add_half]
  linarith

/-- BOTTOM. If the record grows by `w` each tick, the source term is `w v`: what is written in a
tick. So `P₂ + P₀ = 2 · mean P₁ + w`. -/
theorem source_is_what_is_written (q : ℕ) (hq : 1 ≤ q)
    (hdeg : ∀ v, (univ.filter (fun e => N.dst e = v)).card = q)
    (f₀ f₁ f₂ : L → ℝ) (S0 S1 S2 w : V → ℝ) (hS1 : S1 = S0 + w) (hS2 : S2 = S1 + w)
    (h₁ : f₁ = scatter N q f₀ + pour N q S0) (h₂ : f₂ = scatter N q f₁ + pour N q S1) (v : V) :
    (N.p f₂ v + S2 v / 2) + (N.p f₀ v + S0 v / 2) =
      2 * N.mean q (fun u => N.p f₁ u + S1 u / 2) v + w v := by
  have h := record_source N q hq hdeg f₀ f₁ f₂ S0 S1 S2 h₁ h₂ v
  have e1 := congrFun hS1 v
  have e2 := congrFun hS2 v
  simp only [Pi.add_apply] at e1 e2
  rw [h]
  linarith

/-- BOTTOM. If the field stands still (`P` at three ticks) while the record grows by `w` a tick,
then `P = mean P + w/2`: the static paper's rule with half of what is written in a tick. -/
theorem steady_matter_static_rule (q : ℕ) (hq : 1 ≤ q)
    (hdeg : ∀ v, (univ.filter (fun e => N.dst e = v)).card = q)
    (f₀ f₁ f₂ : L → ℝ) (S0 S1 S2 w P : V → ℝ) (hS1 : S1 = S0 + w) (hS2 : S2 = S1 + w)
    (h₁ : f₁ = scatter N q f₀ + pour N q S0) (h₂ : f₂ = scatter N q f₁ + pour N q S1)
    (hP0 : (fun u => N.p f₀ u + S0 u / 2) = P) (hP1 : (fun u => N.p f₁ u + S1 u / 2) = P)
    (hP2 : (fun u => N.p f₂ u + S2 u / 2) = P) (v : V) :
    P v = N.mean q P v + w v / 2 := by
  have h := source_is_what_is_written N q hq hdeg f₀ f₁ f₂ S0 S1 S2 w hS1 hS2 h₁ h₂ v
  rw [hP1] at h
  have a0 := congrFun hP0 v
  have a2 := congrFun hP2 v
  linarith

/-- BOTTOM. On any net (regular or not), two ticks with pouring: on a link `e`,
`f₂ e = f₀ e + (2/q)(p f₁ (src e) − p f₀ (dst e)) + (S₁(src e) − S₀(dst e))/q`. -/
theorem two_ticks_on_a_link_pour (q : ℕ) (f₀ f₁ f₂ : L → ℝ) (S0 S1 : V → ℝ)
    (h₁ : f₁ = scatter N q f₀ + pour N q S0) (h₂ : f₂ = scatter N q f₁ + pour N q S1) (e : L) :
    f₂ e = f₀ e + (2 / (q : ℝ)) * (N.p f₁ (N.src e) - N.p f₀ (N.dst e))
      + (S1 (N.src e) - S0 (N.dst e)) / q := by
  rw [h₂]
  simp only [Pi.add_apply]
  unfold scatter pour
  rw [h₁]
  simp only [Pi.add_apply]
  unfold scatter pour
  rw [N.src_rev, N.rev_rev]
  ring

/-- BOTTOM. Away from matter, no pour: for `f₁ = scatter f₀`, `f₂ = scatter f₁` on any net,
`f₂ e = f₀ e + (2/q)(p f₁ (src e) − p f₀ (dst e))`. -/
theorem two_ticks_on_a_link (q : ℕ) (f₀ f₁ f₂ : L → ℝ)
    (h₁ : f₁ = scatter N q f₀) (h₂ : f₂ = scatter N q f₁) (e : L) :
    f₂ e = f₀ e + (2 / (q : ℝ)) * (N.p f₁ (N.src e) - N.p f₀ (N.dst e)) := by
  rw [h₂]
  unfold scatter
  rw [h₁]
  unfold scatter
  rw [N.src_rev, N.rev_rev]
  ring

/-- BOTTOM. The same while matter pours elsewhere: on a link whose two ends have no record,
`f₂ e = f₀ e + (2/q)(p f₁ (src e) − p f₀ (dst e))`. -/
theorem two_ticks_on_a_link_away (q : ℕ) (f₀ f₁ f₂ : L → ℝ) (S0 S1 : V → ℝ)
    (h₁ : f₁ = scatter N q f₀ + pour N q S0) (h₂ : f₂ = scatter N q f₁ + pour N q S1) (e : L)
    (hs : S1 (N.src e) = 0) (hd : S0 (N.dst e) = 0) :
    f₂ e = f₀ e + (2 / (q : ℝ)) * (N.p f₁ (N.src e) - N.p f₀ (N.dst e)) := by
  rw [two_ticks_on_a_link_pour N q f₀ f₁ f₂ S0 S1 h₁ h₂ e, hs, hd]
  ring

/-- BOTTOM. With no pour anywhere on a regular net, cell amounts that stand still (`P` at three
ticks) obey `P = mean P` at every cell: with no matter the field is flat in the static sense. -/
theorem no_pour_static_is_flat (q : ℕ) (hq : 1 ≤ q)
    (hdeg : ∀ v, (univ.filter (fun e => N.dst e = v)).card = q)
    (f₀ f₁ f₂ : L → ℝ) (P : V → ℝ)
    (h₁ : f₁ = scatter N q f₀) (h₂ : f₂ = scatter N q f₁)
    (hP0 : N.p f₀ = P) (hP1 : N.p f₁ = P) (hP2 : N.p f₂ = P) (v : V) :
    P v = N.mean q P v := by
  have h := scatter_gives_the_rule N q hq hdeg f₀ f₁ f₂ h₁ h₂ v
  rw [hP0, hP1, hP2] at h
  linarith

/-- BOTTOM. If the cell amounts stand still (`p f₁ = p f₀ = P`) under two scatterings, then on
every link `f₂ e − f₀ e = (2/q)(P(src e) − P(dst e))`. -/
theorem static_field_grows_on_links (q : ℕ) (f₀ f₁ f₂ : L → ℝ) (P : V → ℝ)
    (h₁ : f₁ = scatter N q f₀) (h₂ : f₂ = scatter N q f₁)
    (hP0 : N.p f₀ = P) (hP1 : N.p f₁ = P) (e : L) :
    f₂ e - f₀ e = (2 / (q : ℝ)) * (P (N.src e) - P (N.dst e)) := by
  rw [two_ticks_on_a_link N q f₀ f₁ f₂ h₁ h₂ e, hP0, hP1]
  ring

/-- BOTTOM. By induction: if `f (t+1) = scatter (f t)` and `p (f t) = P` for all `t`, then
`f (2n) e = f 0 e + n · (2/q)(P(src e) − P(dst e))`: without bound where `P` is uneven. (With no
pour, `no_pour_static_is_flat` shows `P = mean P`.) -/
theorem static_field_grows_on_links_iter (q : ℕ) (f : ℕ → L → ℝ) (P : V → ℝ)
    (hf : ∀ t, f (t + 1) = scatter N q (f t)) (hP : ∀ t, N.p (f t) = P) (e : L) (n : ℕ) :
    f (2 * n) e = f 0 e + n * ((2 / (q : ℝ)) * (P (N.src e) - P (N.dst e))) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h := static_field_grows_on_links N q (f (2 * k)) (f (2 * k + 1)) (f (2 * k + 2)) P
      (hf _) (hf _) (hP _) (hP _) e
    have : 2 * (k + 1) = 2 * k + 2 := by ring
    rw [this]
    push_cast
    linarith

/-- BOTTOM. The same away from matter while matter pours: if `f (t+1) = scatter (f t) + pour (S t)`,
the record is zero at both ends of `e` at all ticks, and the cell amounts at both ends stand still,
then `f (2n) e = f 0 e + n · (2/q)(P(src e) − P(dst e))`. -/
theorem static_field_grows_on_links_away (q : ℕ) (f : ℕ → L → ℝ) (S : ℕ → V → ℝ) (P : V → ℝ)
    (hf : ∀ t, f (t + 1) = scatter N q (f t) + pour N q (S t)) (e : L)
    (hs : ∀ t, S t (N.src e) = 0) (hd : ∀ t, S t (N.dst e) = 0)
    (hPs : ∀ t, N.p (f t) (N.src e) = P (N.src e)) (hPd : ∀ t, N.p (f t) (N.dst e) = P (N.dst e))
    (n : ℕ) :
    f (2 * n) e = f 0 e + n * ((2 / (q : ℝ)) * (P (N.src e) - P (N.dst e))) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h := two_ticks_on_a_link_away N q (f (2 * k)) (f (2 * k + 1)) (f (2 * k + 2))
      (S (2 * k)) (S (2 * k + 1)) (hf _) (hf _) e (hs _) (hd _)
    rw [hPs, hPd] at h
    have : 2 * (k + 1) = 2 * k + 2 := by ring
    rw [this]
    push_cast
    linarith

/-- BOTTOM. A link and the same link turned round grow oppositely: if `p f₁ = p f₀ = P`, then
`f₂ e + f₂ (rev e) − (f₀ e + f₀ (rev e)) = 0`. -/
theorem link_and_its_reverse (q : ℕ) (f₀ f₁ f₂ : L → ℝ) (P : V → ℝ)
    (h₁ : f₁ = scatter N q f₀) (h₂ : f₂ = scatter N q f₁)
    (hP0 : N.p f₀ = P) (hP1 : N.p f₁ = P) (e : L) :
    f₂ e + f₂ (N.rev e) - (f₀ e + f₀ (N.rev e)) = 0 := by
  have a := static_field_grows_on_links N q f₀ f₁ f₂ P h₁ h₂ hP0 hP1 e
  have b := static_field_grows_on_links N q f₀ f₁ f₂ P h₁ h₂ hP0 hP1 (N.rev e)
  rw [N.src_rev, N.dst_rev] at b
  linarith

/-- BOTTOM. The same away from matter while matter pours: if the record is zero at both ends of
`e` and the cell amounts there stand still, the sum on `e` and `rev e` stands still. -/
theorem link_and_its_reverse_away (q : ℕ) (f₀ f₁ f₂ : L → ℝ) (S0 S1 : V → ℝ) (P : V → ℝ)
    (h₁ : f₁ = scatter N q f₀ + pour N q S0) (h₂ : f₂ = scatter N q f₁ + pour N q S1) (e : L)
    (hs0 : S0 (N.src e) = 0) (hs1 : S1 (N.src e) = 0)
    (hd0 : S0 (N.dst e) = 0) (hd1 : S1 (N.dst e) = 0)
    (hp0s : N.p f₀ (N.src e) = P (N.src e)) (hp0d : N.p f₀ (N.dst e) = P (N.dst e))
    (hp1s : N.p f₁ (N.src e) = P (N.src e)) (hp1d : N.p f₁ (N.dst e) = P (N.dst e)) :
    f₂ e + f₂ (N.rev e) - (f₀ e + f₀ (N.rev e)) = 0 := by
  have a := two_ticks_on_a_link_away N q f₀ f₁ f₂ S0 S1 h₁ h₂ e hs1 hd0
  have b := two_ticks_on_a_link_away N q f₀ f₁ f₂ S0 S1 h₁ h₂ (N.rev e)
    (by rw [N.src_rev]; exact hd1) (by rw [N.dst_rev]; exact hs0)
  rw [N.src_rev, N.dst_rev] at b
  rw [hp1s, hp0d] at a
  rw [hp1d, hp0s] at b
  linarith

/-! ## Part 2: the three requirements -/

/-- BOTTOM. On amounts that add to nothing at the cell, the rule `aJ + bI` is multiplication by
`b`; on amounts the same on every link, with `a q + b = 1`, it keeps them. -/
theorem differences_times_b (q : ℕ) (a b : ℝ) :
    (∀ x : Fin q → ℝ, ∑ j, x j = 0 → cellRule q a b x = b • x) ∧
      (a * q + b = 1 → ∀ (c : ℝ) (x : Fin q → ℝ), (∀ i, x i = c) → cellRule q a b x = x) := by
  refine ⟨?_, ?_⟩
  · intro x hx
    funext i
    simp [cellRule, hx]
  · intro hk c x hx
    funext i
    simp only [cellRule, hx, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linear_combination c * hk

/-- The even part: the mean of the amounts, on every link. -/
noncomputable def evenPart (q : ℕ) (x : Fin q → ℝ) : Fin q → ℝ := fun _ => (∑ j, x j) / q

/-- BOTTOM. Every `x` is its even part plus a part that adds to nothing (for `q ≥ 1`). -/
theorem split_even_and_difference (q : ℕ) (hq : 1 ≤ q) (x : Fin q → ℝ) :
    x = evenPart q x + (x - evenPart q x) ∧ ∑ j, (x - evenPart q x) j = 0 := by
  refine ⟨by abel, ?_⟩
  have hq0 : (q : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  simp only [Pi.sub_apply, evenPart, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

/-- BOTTOM. One tick on "even + difference": with `a q + b = 1`, a constant `m` plus a part `y`
adding to nothing goes to `m` plus `b • y`. -/
lemma cellRule_even_plus_diff (q : ℕ) (a b : ℝ) (hk : a * q + b = 1) (m : ℝ) (y : Fin q → ℝ)
    (hy : ∑ j, y j = 0) :
    cellRule q a b (fun i => m + y i) = fun i => m + b * y i := by
  funext i
  simp only [cellRule, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, hy]
  linear_combination m * hk

/-- BOTTOM. After `n` ticks at one cell (with `a q + b = 1`, `q ≥ 1`) the result is the even part
plus `bⁿ` times the difference part. -/
theorem iterate_cellRule (q : ℕ) (hq : 1 ≤ q) (a b : ℝ) (hk : a * q + b = 1)
    (x : Fin q → ℝ) (n : ℕ) :
    (cellRule q a b)^[n] x = evenPart q x + b ^ n • (x - evenPart q x) := by
  have hd := (split_even_and_difference q hq x).2
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    have hy : ∑ j, (b ^ k • (x - evenPart q x)) j = 0 := by
      simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hd, mul_zero]
    have := cellRule_even_plus_diff q a b hk ((∑ j, x j) / q) (b ^ k • (x - evenPart q x)) hy
    have e1 : evenPart q x + b ^ k • (x - evenPart q x) =
        fun i => (∑ j, x j) / q + (b ^ k • (x - evenPart q x)) i := by
      funext i; simp [evenPart]
    rw [e1, this]
    funext i
    simp only [evenPart, Pi.add_apply, Pi.smul_apply, smul_eq_mul, pow_succ]
    ring

/-- BOTTOM. The differences neither die away nor grow (`|b|ⁿ` bounded above and bounded below by
a positive number) exactly when `|b| = 1`, i.e. `b = 1` or `b = −1`. -/
theorem no_arrow_iff (b : ℝ) :
    (((∃ C : ℝ, ∀ n : ℕ, |b| ^ n ≤ C) ∧ (∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, c ≤ |b| ^ n)) ↔ |b| = 1) ∧
      (|b| = 1 ↔ (b = 1 ∨ b = -1)) := by
  refine ⟨⟨?_, ?_⟩, abs_eq zero_le_one⟩
  · rintro ⟨⟨C, hC⟩, ⟨c, hc, hc'⟩⟩
    rcases lt_trichotomy |b| 1 with h | h | h
    · obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hc h
      exact absurd (hc' n) (not_le.2 hn)
    · exact h
    · obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C h
      exact absurd (hC n) (not_le.2 hn)
  · intro h
    exact ⟨⟨1, fun n => by rw [h, one_pow]⟩, ⟨1, one_pos, fun n => by rw [h, one_pow]⟩⟩

/-- BOTTOM. (1) all links alike, (2) the total kept (`a q + b = 1`) and (3') the differences
neither die away nor grow (`|b| = 1`) leave only `(0, 1)` and `(2/q, −1)`, for `q ≥ 1`. -/
theorem forced_without_squares (q : ℕ) (hq : 1 ≤ q) (a b : ℝ)
    (hkeep : a * q + b = 1) (hb : |b| = 1) :
    (a = 0 ∧ b = 1) ∨ (a = 2 / q ∧ b = -1) := by
  have hq0 : (q : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  rcases (abs_eq zero_le_one).1 hb with rfl | rfl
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

/-- BOTTOM. `(0, 1)` sends every part back the way it came (each leaving link carries exactly what
arrived on it); `(2/q, −1)` lets a unit arriving on link `j` leave with `2/q` on every other link. -/
theorem moves_on (q : ℕ) :
    (∀ (x : Fin q → ℝ) (i : Fin q), cellRule q 0 1 x i = x i) ∧
      (∀ i j : Fin q, i ≠ j → cellRule q (2 / q) (-1) (Pi.single j 1) i = 2 / q) := by
  refine ⟨fun x i => by simp [cellRule], fun i j hij => ?_⟩
  simp [cellRule, Pi.single_apply, hij]

/-- BOTTOM. `LightStreams`' never-turning-back rule at one cell is `a = 1/(q−1)`, `b = −1/(q−1)`
(each leaving link gets the rest shared among `q − 1`); it keeps the total; for `q > 2`, `|b| < 1`
(differences die away by `1/(q−1)` a tick); for `q = 2`, `b = −1` and it is the scattering. -/
theorem never_turning_back_forgets (q : ℕ) (hq : 2 ≤ q) :
    (∀ (x : Fin q → ℝ) (i : Fin q),
        cellRule q (1 / ((q : ℝ) - 1)) (-(1 / ((q : ℝ) - 1))) x i =
          ((∑ j, x j) - x i) / ((q : ℝ) - 1)) ∧
      (1 / ((q : ℝ) - 1)) * q + (-(1 / ((q : ℝ) - 1))) = 1 ∧
      (2 < q → |(-(1 / ((q : ℝ) - 1)))| < 1) ∧
      (q = 2 → (1 / ((q : ℝ) - 1)) = 2 / q ∧ (-(1 / ((q : ℝ) - 1))) = -1) := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq1 : (q : ℝ) - 1 ≠ 0 := by linarith
  refine ⟨fun x i => ?_, ?_, fun h => ?_, fun h => ?_⟩
  · simp only [cellRule]; field_simp; ring
  · field_simp; ring
  · have h3 : (3 : ℝ) ≤ q := by exact_mod_cast h
    rw [abs_neg, abs_of_pos (by apply div_pos one_pos; linarith)]
    rw [div_lt_one (by linarith)]
    linarith
  · subst h; norm_num

/-- BOTTOM. The network form of the same: on any net, the never-turning-back rule on a link is
`(1/(q−1)) · (all that arrived) − (1/(q−1)) · (what came along it turned round)`. -/
theorem noTurn_cell_form (q : ℕ) (f : L → ℝ) (e : L) :
    N.noTurn q f e = (1 / ((q : ℝ) - 1)) * N.p f (N.src e)
      + (-(1 / ((q : ℝ) - 1))) * f (N.rev e) := by
  rw [N.noTurn_eq]; ring

/-- BOTTOM. The plain hop at one cell is `a = 1/q`, `b = 0`: it keeps the total and forgets all
difference between links in one tick. -/
theorem plain_hop_forgets (q : ℕ) (hq : 1 ≤ q) :
    (1 / (q : ℝ)) * q + 0 = 1 ∧
      ∀ x : Fin q → ℝ, ∑ j, x j = 0 → cellRule q (1 / q) 0 x = 0 := by
  have hq0 : (q : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  refine ⟨by field_simp; norm_num, fun x hx => ?_⟩
  funext i
  simp [cellRule, hx]

end TopDown.Rule.RuleSource
