import TopDown.Dynamics.Field.TickEnergy

/-!
# The rule in time as the reading of a walk, with every site alike (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** EIN-010
**Shows:**
- Formalises top-down statements including m8_const, m8_lin, m8_const_sub, m8_sq_sub, m8_sq_nonneg, sq_m8_le.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Dynamics.Field.FieldWalk

open TopDown.Statics.Rule.Defs TopDown.Statics.Rule.PairEvents TopDown.Statics.Rule.Schwarzschild TopDown.Statics.Rule.PairBridgeFromWalkers TopDown.Statics.Green.GreenFunction TopDown.Dynamics.Field.WaveEnergyBound TopDown.Statics.Bodies.PotentialOnMatter TopDown.Dynamics.Field.Tick
open Finset Function

noncomputable section

/-! ## Means over the eight steps -/

/-- The mean over the eight steps. -/
def m8 (g : Z3 → ℝ) : ℝ := (∑ e ∈ steps, g e) / 8

lemma m8_const (c : ℝ) : m8 (fun _ => c) = c := by
  simp only [m8, sum_const, card_steps, nsmul_eq_mul]
  push_cast
  ring

lemma m8_lin (a c : ℝ) (f g : Z3 → ℝ) :
    m8 (fun e => a * f e - c * g e) = a * m8 f - c * m8 g := by
  simp only [m8, sum_sub_distrib, ← mul_sum]
  ring

lemma m8_const_sub (c : ℝ) (g : Z3 → ℝ) : m8 (fun e => c - g e) = c - m8 g := by
  simp only [m8, sum_sub_distrib, sum_const, card_steps, nsmul_eq_mul]
  push_cast
  ring

/-- `mean (c − a)² = c² − 2c·mean a + mean a²`. -/
lemma m8_sq_sub (c : ℝ) (a : Z3 → ℝ) :
    m8 (fun e => (c - a e) ^ 2) = c ^ 2 - 2 * c * m8 a + m8 (fun e => a e ^ 2) := by
  have h : ∀ e, (c - a e) ^ 2 = c ^ 2 - 2 * c * a e + a e ^ 2 := fun e => by ring
  simp only [h, m8, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_steps,
    nsmul_eq_mul]
  push_cast
  ring

lemma m8_sq_nonneg (a : Z3 → ℝ) : 0 ≤ m8 (fun e => a e ^ 2) :=
  div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)

/-- The square of the mean is at most the mean of the squares. -/
lemma sq_m8_le (a : Z3 → ℝ) : m8 a ^ 2 ≤ m8 (fun e => a e ^ 2) := by
  have h := m8_sq_nonneg (fun e => m8 a - a e)
  rw [m8_sq_sub] at h
  nlinarith

/-- The eight steps come in opposite pairs. -/
lemma m8_neg (g : Z3 → ℝ) : m8 (fun e => g (-e)) = m8 g := by
  unfold m8
  congr 1
  exact Finset.sum_nbij' (fun d => -d) (fun d => -d) (fun d hd => TopDown.Statics.Green.GreenSlopeBcc.neg_mem_steps hd)
    (fun d hd => TopDown.Statics.Green.GreenSlopeBcc.neg_mem_steps hd) (fun d _ => neg_neg d) (fun d _ => neg_neg d) fun d _ => rfl

/-! ## The walk -/

/-- A state: `b x e` is the amplitude at the site `x` that arrived from the neighbour `x + e`,
`h x` the amplitude that came back from the stub of `x`, and `g x` the amplitude on its way back
in the stub. -/
structure St where
  b : Z3 → Z3 → ℝ
  h : Z3 → ℝ
  g : Z3 → ℝ

variable (k : Z3 → ℝ)

/-- The reading of a site. -/
def read (s : St) (x : Z3) : ℝ := (1 - k x) * m8 (s.b x) + k x * s.h x

/-- What the site `x` sends back on its link to `x + e`. -/
def out (s : St) (x e : Z3) : ℝ := 2 * read k s x - s.b x e

/-- One step: every site scatters. What `y + e` sends back towards `y` arrives at `y`; the stub
gives back what it got one step earlier and takes `h − 2·read`. -/
def step (s : St) : St where
  b := fun y e => out k s (y + e) (-e)
  h := s.g
  g := fun x => s.h x - 2 * read k s x

lemma m8_out (s : St) (x : Z3) : m8 (out k s x) = 2 * read k s x - m8 (s.b x) :=
  m8_const_sub _ _

/-- **The reading obeys the rule**, at every site, with matter on any sites. -/
theorem read_step (s : St) (y : Z3) :
    read k (step k (step k s)) y = tickStep k (read k (step k s)) (read k s) y := by
  have h1 : ∀ e, out k (step k s) (y + e) (-e) = 2 * read k (step k s) (y + e) - out k s y e := by
    intro e
    show 2 * read k (step k s) (y + e) - out k s (y + e + -e) (- -e) = _
    rw [add_neg_cancel_right, neg_neg]
  have h2 : m8 (fun e => out k (step k s) (y + e) (-e)) =
      2 * avg (read k (step k s)) y - (2 * read k s y - m8 (s.b y)) := by
    simp only [h1]
    have := m8_lin 2 1 (fun e => read k (step k s) (y + e)) (out k s y)
    simp only [one_mul] at this
    rw [this, m8_out]
    rfl
  show (1 - k y) * m8 (fun e => out k (step k s) (y + e) (-e)) + k y * (s.h y - 2 * read k s y) =
    2 * (1 - k y) * avg (read k (step k s)) y - read k s y
  rw [h2]
  unfold read
  ring

/-- The walk after `t` steps. -/
def orbit (s : St) (t : ℕ) : St := (step k)^[t] s

lemma orbit_succ (s : St) (t : ℕ) : orbit k s (t + 1) = step k (orbit k s t) :=
  Function.iterate_succ_apply' _ _ _

/-- **Along the walk the reading obeys the rule.** -/
theorem orbit_rule (s : St) (t : ℕ) :
    read k (orbit k s (t + 2)) = tickStep k (read k (orbit k s (t + 1))) (read k (orbit k s t)) := by
  funext y
  rw [orbit_succ, orbit_succ]
  exact read_step k (orbit k s t) y

/-! ## Steady states are readings -/

/-- The walk whose links and returned stub amplitudes all carry the field `τ`, with empty stubs. -/
def lift (τ : Z3 → ℝ) : St where
  b := fun x _ => τ x
  h := τ
  g := fun _ => 0

lemma read_lift (τ : Z3 → ℝ) : read k (lift τ) = τ := by
  funext x
  show (1 - k x) * m8 (fun _ => τ x) + k x * τ x = τ x
  rw [m8_const]; ring

lemma read_step_lift {τ : Z3 → ℝ} (hfix : ∀ x, τ x = (1 - k x) * avg τ x) :
    read k (step k (lift τ)) = τ := by
  funext y
  have h1 : ∀ e, out k (lift τ) (y + e) (-e) = τ (y + e) := by
    intro e
    show 2 * read k (lift τ) (y + e) - τ (y + e) = _
    rw [read_lift]; ring
  show (1 - k y) * m8 (fun e => out k (lift τ) (y + e) (-e)) + k y * 0 = τ y
  simp only [h1]
  rw [hfix y]
  show (1 - k y) * avg τ y + k y * 0 = _
  ring

/-- **Every steady state is the reading of a walk, at every step.** -/
theorem steady_lift {τ : Z3 → ℝ} (hfix : ∀ x, τ x = (1 - k x) * avg τ x) (t : ℕ) :
    read k (orbit k (lift τ) t) = τ := by
  have hf : tickStep k τ τ = τ := (fixed_iff k τ).mpr hfix
  have key : ∀ t, read k (orbit k (lift τ) t) = τ ∧ read k (orbit k (lift τ) (t + 1)) = τ := by
    intro t
    induction t with
    | zero => exact ⟨read_lift k τ, by rw [orbit_succ]; exact read_step_lift k hfix⟩
    | succ t ih => exact ⟨ih.2, by rw [orbit_rule, ih.1, ih.2, hf]⟩
  exact (key t).1

/-! ## States that vanish outside finitely many sites -/

/-- A site with nothing on its links or in its stub. -/
def quiet (s : St) (x : Z3) : Prop := (∀ e ∈ steps, s.b x e = 0) ∧ s.h x = 0 ∧ s.g x = 0

/-- All but finitely many sites are quiet. -/
def FinSt (s : St) : Prop := {x | ¬ quiet s x}.Finite

variable {k}

lemma read_quiet {s : St} {x : Z3} (h : quiet s x) : read k s x = 0 := by
  simp [read, m8, h.2.1, sum_eq_zero h.1]

lemma out_quiet {s : St} {x e : Z3} (h : quiet s x) (he : e ∈ steps) : out k s x e = 0 := by
  simp [out, read_quiet h, h.1 e he]

lemma step_quiet {s : St} {x : Z3} (h : quiet s x) (h' : ∀ e ∈ steps, quiet s (x + e)) :
    quiet (step k s) x := by
  refine ⟨fun e he => ?_, ?_, ?_⟩
  · show out k s (x + e) (-e) = 0
    exact out_quiet (h' e he) (TopDown.Statics.Green.GreenSlopeBcc.neg_mem_steps he)
  · show s.g x = 0
    exact h.2.2
  · show s.h x - 2 * read k s x = 0
    rw [h.2.1, read_quiet h]; ring

theorem FinSt.step {s : St} (hs : FinSt s) : FinSt (step k s) := by
  have hfin : ({x | ¬ quiet s x} ∪
      ⋃ e ∈ (steps : Set Z3), (fun x : Z3 => x + e) ⁻¹' {x | ¬ quiet s x}).Finite := by
    refine hs.union (Set.Finite.biUnion steps.finite_toSet fun e _ => ?_)
    exact hs.preimage (Set.injOn_of_injective (add_left_injective e))
  refine hfin.subset fun x hx => ?_
  by_contra hnot
  apply hx
  simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage, not_or,
    not_exists, not_not, Finset.mem_coe] at hnot
  exact step_quiet hnot.1 fun e he => hnot.2 e he

lemma FinSt.fs {s : St} (hs : FinSt s) {f : Z3 → ℝ} (h : ∀ x, quiet s x → f x = 0) : FS f :=
  hs.subset fun x hx hq => hx (h x hq)

theorem FinSt.orbit {s : St} (hs : FinSt s) (t : ℕ) : FinSt (orbit k s t) := by
  induction t with
  | zero => exact hs
  | succ t ih => rw [orbit_succ]; exact ih.step

/-! ## The conserved sum -/

variable (k)

/-- The share of one site in the sum: `mean_e b² + k/(1 − k)·(h² + g²)`. -/
def cellN (s : St) (x : Z3) : ℝ :=
  m8 (fun e => s.b x e ^ 2) + k x / (1 - k x) * (s.h x ^ 2 + s.g x ^ 2)

/-- The conserved sum. -/
def norm (s : St) : ℝ := ∑' x, cellN k s x

variable {k}

lemma cellN_nonneg (hk0 : ∀ x, 0 ≤ k x) (hk1 : ∀ x, k x < 1) (s : St) (x : Z3) :
    0 ≤ cellN k s x :=
  add_nonneg (m8_sq_nonneg _)
    (mul_nonneg (div_nonneg (hk0 x) (by linarith [hk1 x])) (by positivity))

lemma cellN_quiet {s : St} {x : Z3} (h : quiet s x) : cellN k s x = 0 := by
  have : ∑ e ∈ steps, s.b x e ^ 2 = 0 := sum_eq_zero fun e he => by rw [h.1 e he]; ring
  simp [cellN, m8, this, h.2.1, h.2.2]

/-- **Scattering keeps the site's share**: what goes out on the links and into the stub carries
the same sum of squares as what came in. -/
lemma cell_keeps (s : St) {x : Z3} (hk1 : k x < 1) :
    m8 (fun e => out k s x e ^ 2) + k x / (1 - k x) * (s.g x ^ 2 + (s.h x - 2 * read k s x) ^ 2) =
      cellN k s x := by
  have hne : 1 - k x ≠ 0 := by linarith
  show m8 (fun e => (2 * read k s x - s.b x e) ^ 2) + _ = _
  rw [m8_sq_sub]
  unfold cellN read
  field_simp
  ring

/-- A sum over sites of a mean over links is the mean of the sums. -/
lemma tsum_m8 (F : Z3 → Z3 → ℝ) (hF : ∀ e ∈ steps, FS fun x => F x e) :
    ∑' x, m8 (F x) = (∑ e ∈ steps, ∑' x, F x e) / 8 := by
  unfold m8
  rw [tsum_div_const, Summable.tsum_finsetSum fun e he => (hF e he).summable]

/-- Counting each link amplitude where it arrives or where it was sent gives the same sum. -/
lemma shift_m8 (F : Z3 → Z3 → ℝ) (hF : ∀ e ∈ steps, FS fun x => F x e) :
    ∑' y, m8 (fun e => F (y + e) (-e)) = ∑' x, m8 (F x) := by
  have hF' : ∀ e ∈ steps, FS fun y => F (y + e) (-e) := fun e he =>
    (hF (-e) (TopDown.Statics.Green.GreenSlopeBcc.neg_mem_steps he)).shift e
  rw [tsum_m8 F hF, tsum_m8 (fun y e => F (y + e) (-e)) hF']
  congr 1
  have h1 : ∀ e ∈ steps, ∑' y, F (y + e) (-e) = ∑' x, F x (-e) := fun e _ =>
    (Equiv.addRight e).tsum_eq fun x => F x (-e)
  rw [sum_congr rfl h1]
  exact Finset.sum_nbij' (fun d => -d) (fun d => -d) (fun d hd => TopDown.Statics.Green.GreenSlopeBcc.neg_mem_steps hd)
    (fun d hd => TopDown.Statics.Green.GreenSlopeBcc.neg_mem_steps hd) (fun d _ => neg_neg d) (fun d _ => neg_neg d) fun d _ => rfl

/-- **One step keeps the sum.** -/
theorem norm_step (hk1 : ∀ x, k x < 1) {s : St} (hs : FinSt s) :
    norm k (step k s) = norm k s := by
  -- the links, counted where they arrive
  have hb : ∑' y, m8 (fun e => (step k s).b y e ^ 2) = ∑' x, m8 (fun e => out k s x e ^ 2) :=
    shift_m8 (fun x e => out k s x e ^ 2) fun e he =>
      hs.fs fun x hq => by rw [out_quiet hq he]; ring
  have hsum1 : Summable fun y => m8 (fun e => (step k s).b y e ^ 2) :=
    ((hs.step (k := k)).fs fun x hq => by
      have : ∑ e ∈ steps, (step k s).b x e ^ 2 = 0 :=
        sum_eq_zero fun e he => by rw [hq.1 e he]; ring
      simp [m8, this]).summable
  have hsum2 : Summable fun x => k x / (1 - k x) * (s.g x ^ 2 + (s.h x - 2 * read k s x) ^ 2) :=
    (hs.fs fun x hq => by rw [hq.2.1, hq.2.2, read_quiet hq]; ring).summable
  have hsum3 : Summable fun x => m8 (fun e => out k s x e ^ 2) :=
    (hs.fs fun x hq => by
      have : ∑ e ∈ steps, out k s x e ^ 2 = 0 :=
        sum_eq_zero fun e he => by rw [out_quiet hq he]; ring
      simp [m8, this]).summable
  show ∑' x, (m8 (fun e => (step k s).b x e ^ 2) +
      k x / (1 - k x) * (s.g x ^ 2 + (s.h x - 2 * read k s x) ^ 2)) = _
  rw [hsum1.tsum_add hsum2, hb, ← hsum3.tsum_add hsum2]
  exact tsum_congr fun x => cell_keeps s (hk1 x)

/-- **The sum is conserved along the walk.** -/
theorem norm_orbit (hk1 : ∀ x, k x < 1) {s : St} (hs : FinSt s) (t : ℕ) :
    norm k (orbit k s t) = norm k s := by
  induction t with
  | zero => rfl
  | succ t ih => rw [orbit_succ, norm_step hk1 (hs.orbit t), ih]

/-! ## The reading is bounded -/

/-- The reading of a site is bounded by the site's share. -/
lemma read_sq_le (s : St) {x : Z3} (hk0 : 0 ≤ k x) (hk1 : k x < 1) :
    read k s x ^ 2 ≤ (1 - k x) * cellN k s x := by
  have hne : 1 - k x ≠ 0 := by linarith
  have h1 : (1 - k x) * cellN k s x =
      (1 - k x) * m8 (fun e => s.b x e ^ 2) + k x * (s.h x ^ 2 + s.g x ^ 2) := by
    unfold cellN; field_simp
  have h2 := sq_m8_le (s.b x)
  have h3 : 0 ≤ k x * (1 - k x) * (m8 (s.b x) - s.h x) ^ 2 :=
    mul_nonneg (mul_nonneg hk0 (by linarith)) (sq_nonneg _)
  have h4 : 0 ≤ (1 - k x) * (m8 (fun e => s.b x e ^ 2) - m8 (s.b x) ^ 2) :=
    mul_nonneg (by linarith) (by linarith)
  have h5 : 0 ≤ k x * s.g x ^ 2 := mul_nonneg hk0 (sq_nonneg _)
  rw [h1]
  unfold read
  nlinarith

lemma cellN_le_norm (hk0 : ∀ x, 0 ≤ k x) (hk1 : ∀ x, k x < 1) {s : St} (hs : FinSt s) (x : Z3) :
    cellN k s x ≤ norm k s :=
  (hs.fs fun _ hq => cellN_quiet hq).summable.le_tsum x fun j _ => cellN_nonneg hk0 hk1 s j

/-- **The reading of a walk is bounded for ever**, at every site, with matter `0 ≤ k < 1` on any
sites: `read(t, x)² ≤ (1 − k x)·norm(0)`. -/
theorem read_bounded (hk0 : ∀ x, 0 ≤ k x) (hk1 : ∀ x, k x < 1) {s : St} (hs : FinSt s)
    (t : ℕ) (x : Z3) : read k (orbit k s t) x ^ 2 ≤ (1 - k x) * norm k s := by
  have h1 := read_sq_le (orbit k s t) (hk0 x) (hk1 x)
  have h2 := cellN_le_norm hk0 hk1 (hs.orbit (k := k) t) x
  rw [norm_orbit hk1 hs t] at h2
  have h3 : (1 - k x) * cellN k (orbit k s t) x ≤ (1 - k x) * norm k s :=
    mul_le_mul_of_nonneg_left h2 (by linarith [hk1 x])
  linarith

end

end TopDown.Dynamics.Field.FieldWalk
