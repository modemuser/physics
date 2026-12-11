import TopDown.Dynamics.Field.WaveEnergyBound

/-!
# The wave as the reading of a scattering walk (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** EIN-010
**Shows:**
- Formalises top-down statements including cube_card, mean8_const, mean8_lin, mean8_const_sub, mean8_sq_sub, mean8_reflect.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Dynamics.Field.ScatteringWalk

open TopDown.Statics.Rule.Schwarzschild TopDown.Statics.Rule.Defs TopDown.Statics.Rule.PairEvents TopDown.Statics.Rule.PairBridgeFromWalkers TopDown.Statics.Green.GreenFunction TopDown.Statics.Green.LazyWalk TopDown.Dynamics.Field.LazyWave TopDown.Dynamics.Field.WaveEnergyBound
open Finset Function

noncomputable section

/-! ## Means over the eight corners -/

/-- The mean over the eight corners `{0,1}³`. -/
def mean8 (g : Z3 → ℝ) : ℝ := (∑ e ∈ cube, g e) / 8

lemma cube_card : cube.card = 8 := by
  rw [cube, Fintype.card_piFinset]
  simp

lemma mean8_const (c : ℝ) : mean8 (fun _ => c) = c := by
  simp only [mean8, sum_const, cube_card, nsmul_eq_mul]
  push_cast
  ring

lemma mean8_lin (a c : ℝ) (f g : Z3 → ℝ) :
    mean8 (fun e => a * f e - c * g e) = a * mean8 f - c * mean8 g := by
  simp only [mean8, sum_sub_distrib, ← mul_sum]
  ring

lemma mean8_const_sub (c : ℝ) (g : Z3 → ℝ) : mean8 (fun e => c - g e) = c - mean8 g := by
  simp only [mean8, sum_sub_distrib, sum_const, cube_card, nsmul_eq_mul]
  push_cast
  ring

/-- `mean (c − a)² = c² − 2c·mean a + mean a²`. -/
lemma mean8_sq_sub (c : ℝ) (a : Z3 → ℝ) :
    mean8 (fun e => (c - a e) ^ 2) = c ^ 2 - 2 * c * mean8 a + mean8 (fun e => a e ^ 2) := by
  have h : ∀ e, (c - a e) ^ 2 = c ^ 2 - 2 * c * a e + a e ^ 2 := fun e => by ring
  simp only [h, mean8, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, cube_card,
    nsmul_eq_mul]
  push_cast
  ring

/-- Sending each amplitude back as twice the mean minus itself keeps the mean square. -/
lemma mean8_reflect (a : Z3 → ℝ) :
    mean8 (fun e => (2 * mean8 a - a e) ^ 2) = mean8 (fun e => a e ^ 2) := by
  rw [mean8_sq_sub]; ring

lemma mean8_sq_nonneg (a : Z3 → ℝ) : 0 ≤ mean8 (fun e => a e ^ 2) :=
  div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)

/-- The square of the mean is at most the mean of the squares. -/
lemma sq_mean8_le (a : Z3 → ℝ) : mean8 a ^ 2 ≤ mean8 (fun e => a e ^ 2) := by
  have h := mean8_sq_nonneg (fun e => mean8 a - a e)
  rw [mean8_sq_sub] at h
  nlinarith

/-! ## The walk -/

/-- A state at a whole tick: `b x e` is the amplitude arriving at the cell `x` on its link to the
corner site `x − e` (`e ∈ cube`), and `h x` is the amplitude in the stub of `x`. -/
structure St where
  b : Z3 → Z3 → ℝ
  h : Z3 → ℝ

variable (k : Z3 → ℝ)

/-- The reading of a cell. -/
def read (s : St) (x : Z3) : ℝ := (1 - k x) * mean8 (s.b x) + k x * s.h x

/-- What the cell `x` sends out on its link `e`. -/
def out (s : St) (x e : Z3) : ℝ := 2 * read k s x - s.b x e

/-- The mean of what arrives at the corner site `y`, from the cells `y + e`. -/
def corner (s : St) (y : Z3) : ℝ := mean8 fun e => out k s (y + e) e

/-- One tick: the cells scatter, then the corner sites. The stub's amplitude returns reversed. -/
def step (s : St) : St where
  b := fun x e => 2 * corner k s (x - e) - out k s x e
  h := fun x => s.h x - 2 * read k s x

/-- From cells to corner sites: the mean over the eight cells around a corner. -/
def down (f : Z3 → ℝ) (y : Z3) : ℝ := mean8 fun e => f (y + e)

/-- From corner sites to cells: the mean over the eight corners of a cell. -/
def up (g : Z3 → ℝ) (x : Z3) : ℝ := mean8 fun e => g (x - e)

/-- **Two half steps are one lazy step.** -/
theorem up_down (f : Z3 → ℝ) (x : Z3) : up (down f) x = avgL f x := by
  have h := cube_pairs fun d => f (x + d)
  have e : ∀ e e' : Z3, x - e + e' = x + (e' - e) := fun e e' => by abel
  simp only [up, down, mean8, e]
  rw [← sum_div, h, avgL]
  ring

lemma mean8_out (s : St) (x : Z3) : mean8 (out k s x) = 2 * read k s x - mean8 (s.b x) :=
  mean8_const_sub _ _

/-- The reading after one tick, from the corner means. -/
theorem read_step (s : St) (x : Z3) :
    read k (step k s) x = 2 * (1 - k x) * up (corner k s) x - read k s x := by
  have h1 : mean8 ((step k s).b x) = 2 * up (corner k s) x - mean8 (out k s x) := by
    have := mean8_lin 2 1 (fun e => corner k s (x - e)) (out k s x)
    simpa [step, up] using this
  show (1 - k x) * mean8 ((step k s).b x) + k x * (s.h x - 2 * read k s x) = _
  rw [h1, mean8_out]
  unfold read
  ring

/-- The corner means after one tick, from the new reading. -/
theorem corner_step (s : St) (y : Z3) :
    corner k (step k s) y = 2 * down (read k (step k s)) y - corner k s y := by
  have h : ∀ e, out k (step k s) (y + e) e =
      2 * read k (step k s) (y + e) - 1 * (2 * corner k s y - out k s (y + e) e) := by
    intro e
    show 2 * read k (step k s) (y + e) - (2 * corner k s (y + e - e) - out k s (y + e) e) = _
    rw [add_sub_cancel_right]; ring
  show mean8 (fun e => out k (step k s) (y + e) e) = _
  simp only [h]
  rw [mean8_lin, mean8_const_sub]
  show _ = 2 * mean8 (fun e => read k (step k s) (y + e)) - mean8 (fun e => out k s (y + e) e)
  show 2 * mean8 (fun e => read k (step k s) (y + e)) -
      1 * (2 * mean8 (fun e => out k s (y + e) e) - mean8 (fun e => out k s (y + e) e)) = _
  ring

/-- **The reading obeys the wave rule with `c² = 4`**, with matter present. -/
theorem read_wave (s : St) :
    read k (step k (step k s)) = waveStep 4 k (read k (step k s)) (read k s) := by
  funext x
  have h2 := read_step k (step k s) x
  have h1 := read_step k s x
  have hc : corner k (step k s) =
      fun y => 2 * down (read k (step k s)) y - 1 * corner k s y := by
    funext y; rw [corner_step]; ring
  have hu : up (corner k (step k s)) x =
      2 * avgL (read k (step k s)) x - up (corner k s) x := by
    rw [hc]
    show mean8 (fun e => 2 * down (read k (step k s)) (x - e) - 1 * corner k s (x - e)) = _
    rw [mean8_lin]
    show 2 * up (down (read k (step k s))) x - 1 * up (corner k s) x = _
    rw [up_down]; ring
  rw [h2, hu]
  unfold waveStep
  linear_combination h1

/-- The walk from a starting state. -/
def orbit (s : St) (t : ℕ) : St := (step k)^[t] s

lemma orbit_succ (s : St) (t : ℕ) : orbit k s (t + 1) = step k (orbit k s t) :=
  iterate_succ_apply' _ _ _

/-- **The readings of a walk are a solution of the wave rule with `c² = 4`.** -/
theorem orbit_wave (s : St) (t : ℕ) :
    read k (orbit k s (t + 2)) =
      waveStep 4 k (read k (orbit k s (t + 1))) (read k (orbit k s t)) := by
  rw [show t + 2 = (t + 1) + 1 from rfl, orbit_succ, orbit_succ]
  exact read_wave k _

/-- A fixed point of the wave plus the readings of a walk is a solution of the wave rule. -/
theorem steady_plus_walk {τs : Z3 → ℝ} (hfix : waveStep 4 k τs τs = τs) (s : St) (t : ℕ) :
    (fun x => τs x + read k (orbit k s (t + 2)) x) =
      waveStep 4 k (fun x => τs x + read k (orbit k s (t + 1)) x)
        (fun x => τs x + read k (orbit k s t) x) := by
  funext x
  have h1 := congrFun hfix x
  have h2 := congrFun (orbit_wave k s t) x
  unfold waveStep at *
  rw [avgL_add]
  linarith

/-! ## The half-step rule, with matter that may change in time -/

/-- **The half-step rule reads as the wave rule.** Fields `α t` on cells and `β t` on corner sites,
updated in turn: a node's new value is twice the mean of its eight neighbours minus its old value,
and a matter cell takes the share `1 − k` of the mean. At whole ticks `α` obeys the wave rule with
`c² = 4` and the matter of the middle tick, up to one term in the change of the matter. -/
theorem halfstep_wave (k : ℕ → Z3 → ℝ) (α β : ℕ → Z3 → ℝ)
    (hα : ∀ t x, α (t + 1) x = 2 * (1 - k (t + 1) x) * up (β t) x - α t x)
    (hβ : ∀ t y, β (t + 1) y = 2 * down (α (t + 1)) y - β t y) (t : ℕ) (x : Z3) :
    α (t + 2) x = waveStep 4 (k (t + 1)) (α (t + 1)) (α t) x +
      2 * (k (t + 1) x - k (t + 2) x) * up (β (t + 1)) x := by
  have h2 : α (t + 2) x = 2 * (1 - k (t + 2) x) * up (β (t + 1)) x - α (t + 1) x := hα (t + 1) x
  have h1 := hα t x
  have hb : β (t + 1) = fun y => 2 * down (α (t + 1)) y - 1 * β t y := by
    funext y; rw [hβ]; ring
  have hu : up (β (t + 1)) x = 2 * avgL (α (t + 1)) x - up (β t) x := by
    rw [hb]
    show mean8 (fun e => 2 * down (α (t + 1)) (x - e) - 1 * β t (x - e)) = _
    rw [mean8_lin]
    show 2 * up (down (α (t + 1))) x - 1 * up (β t) x = _
    rw [up_down]; ring
  rw [h2, hu]
  unfold waveStep
  linear_combination h1

/-- With matter fixed in time the half-step rule reads exactly as the wave rule with `c² = 4`. -/
theorem halfstep_wave_static (α β : ℕ → Z3 → ℝ)
    (hα : ∀ t x, α (t + 1) x = 2 * (1 - k x) * up (β t) x - α t x)
    (hβ : ∀ t y, β (t + 1) y = 2 * down (α (t + 1)) y - β t y) (t : ℕ) :
    α (t + 2) = waveStep 4 k (α (t + 1)) (α t) := by
  funext x
  have h := halfstep_wave (fun _ => k) α β hα hβ t x
  simpa using h

/-! ## Steady states are readings -/

/-- The lift of a field: every link and the stub of a cell carry the cell's value. -/
def lift (τ : Z3 → ℝ) : St where
  b := fun x _ => τ x
  h := τ

lemma read_lift (τ : Z3 → ℝ) : read k (lift τ) = τ := by
  funext x
  show (1 - k x) * mean8 (fun _ => τ x) + k x * τ x = τ x
  rw [mean8_const]; ring

lemma corner_lift (τ : Z3 → ℝ) : corner k (lift τ) = down τ := by
  funext y
  show mean8 (fun e => 2 * read k (lift τ) (y + e) - τ (y + e)) = mean8 fun e => τ (y + e)
  rw [read_lift]
  congr 1; funext e; ring

/-- **Every steady state is the reading of a walk**, at every tick: the walk started from the lift
of a field with `τ = (1 − k)·avgL τ` reads `τ` for ever. -/
theorem steady_lift {τs : Z3 → ℝ} (hfix : ∀ x, τs x = (1 - k x) * avgL τs x) (t : ℕ) :
    read k (orbit k (lift τs) t) = τs := by
  have h1 : read k (orbit k (lift τs) 1) = τs := by
    funext x
    show read k (step k (lift τs)) x = τs x
    rw [read_step, corner_lift, up_down, read_lift]
    linarith [hfix x]
  have hw : waveStep 4 k τs τs = τs := (fixed_iff (by norm_num) k τs).mpr hfix
  have key : ∀ t, read k (orbit k (lift τs) t) = τs ∧ read k (orbit k (lift τs) (t + 1)) = τs := by
    intro t
    induction t with
    | zero => exact ⟨read_lift k τs, h1⟩
    | succ t ih => exact ⟨ih.2, by rw [orbit_wave, ih.1, ih.2, hw]⟩
  exact (key t).1

/-! ## States that vanish outside finitely many cells -/

/-- Nothing arrives at the cell and its stub is empty. -/
def quiet (s : St) (x : Z3) : Prop := (∀ e ∈ cube, s.b x e = 0) ∧ s.h x = 0

/-- All but finitely many cells are quiet. -/
def FinSt (s : St) : Prop := {x | ¬ quiet s x}.Finite

variable {k}

lemma read_quiet {s : St} {x : Z3} (h : quiet s x) : read k s x = 0 := by
  simp [read, mean8, h.2, sum_eq_zero h.1]

lemma out_quiet {s : St} {x e : Z3} (h : quiet s x) (he : e ∈ cube) : out k s x e = 0 := by
  simp [out, read_quiet h, h.1 e he]

lemma corner_quiet {s : St} {y : Z3} (h : ∀ e ∈ cube, quiet s (y + e)) : corner k s y = 0 := by
  have : ∑ e ∈ cube, out k s (y + e) e = 0 := sum_eq_zero fun e he => out_quiet (h e he) he
  simp [corner, mean8, this]

lemma step_quiet {s : St} {x : Z3} (h : quiet s x)
    (h' : ∀ e ∈ cube, ∀ e' ∈ cube, quiet s (x - e + e')) : quiet (step k s) x := by
  refine ⟨fun e he => ?_, ?_⟩
  · show 2 * corner k s (x - e) - out k s x e = 0
    rw [corner_quiet (h' e he), out_quiet h he]; ring
  · show s.h x - 2 * read k s x = 0
    rw [h.2, read_quiet h]; ring

theorem FinSt.step {s : St} (hs : FinSt s) : FinSt (step k s) := by
  have hfin : ({x | ¬ quiet s x} ∪
      ⋃ e ∈ (cube : Set Z3), ⋃ e' ∈ (cube : Set Z3),
        (fun x : Z3 => x - e + e') ⁻¹' {x | ¬ quiet s x}).Finite := by
    refine hs.union (Set.Finite.biUnion cube.finite_toSet fun e _ =>
      Set.Finite.biUnion cube.finite_toSet fun e' _ => ?_)
    exact hs.preimage (Set.injOn_of_injective
      ((add_left_injective e').comp (sub_left_injective (b := e))))
  refine hfin.subset fun x hx => ?_
  by_contra hnot
  apply hx
  simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage, not_or,
    not_exists, not_not, Finset.mem_coe] at hnot
  exact step_quiet hnot.1 fun e he e' he' => hnot.2 e he e' he'

lemma FinSt.fs {s : St} (hs : FinSt s) {f : Z3 → ℝ} (h : ∀ x, quiet s x → f x = 0) : FS f :=
  hs.subset fun x hx hq => hx (h x hq)

theorem FinSt.orbit {s : St} (hs : FinSt s) (t : ℕ) : FinSt (orbit k s t) := by
  induction t with
  | zero => exact hs
  | succ t ih => rw [orbit_succ]; exact ih.step

/-! ## The conserved sum -/

variable (k)

/-- The share of one cell in the sum: `mean_e b² + k/(1 − k)·h²`. -/
def cellN (s : St) (x : Z3) : ℝ := mean8 (fun e => s.b x e ^ 2) + k x / (1 - k x) * s.h x ^ 2

/-- The conserved sum. -/
def norm (s : St) : ℝ := ∑' x, cellN k s x

variable {k}

lemma cellN_nonneg (hk0 : ∀ x, 0 ≤ k x) (hk1 : ∀ x, k x < 1) (s : St) (x : Z3) :
    0 ≤ cellN k s x :=
  add_nonneg (mean8_sq_nonneg _)
    (mul_nonneg (div_nonneg (hk0 x) (by linarith [hk1 x])) (sq_nonneg _))

lemma cellN_quiet {s : St} {x : Z3} (h : quiet s x) : cellN k s x = 0 := by
  have : ∑ e ∈ cube, s.b x e ^ 2 = 0 := sum_eq_zero fun e he => by rw [h.1 e he]; ring
  simp [cellN, mean8, this, h.2]

/-- **The cell rule keeps the cell's share.** -/
lemma cell_keeps (s : St) {x : Z3} (hk1 : k x < 1) :
    mean8 (fun e => out k s x e ^ 2) + k x / (1 - k x) * (s.h x - 2 * read k s x) ^ 2 =
      cellN k s x := by
  have hne : 1 - k x ≠ 0 := by linarith
  show mean8 (fun e => (2 * read k s x - s.b x e) ^ 2) + _ = _
  rw [mean8_sq_sub]
  unfold cellN read
  field_simp
  ring

/-- A sum over cells of a mean over links is the mean of the sums. -/
lemma tsum_mean8 (F : Z3 → Z3 → ℝ) (hF : ∀ e ∈ cube, FS fun x => F x e) :
    ∑' x, mean8 (F x) = (∑ e ∈ cube, ∑' x, F x e) / 8 := by
  unfold mean8
  rw [tsum_div_const, Summable.tsum_finsetSum fun e he => (hF e he).summable]

/-- Counting each link from its corner site or from its cell gives the same sum. -/
lemma shift_mean8 (F : Z3 → Z3 → ℝ) (hF : ∀ e ∈ cube, FS fun x => F x e) :
    ∑' y, mean8 (fun e => F (y + e) e) = ∑' x, mean8 (F x) := by
  rw [tsum_mean8 F hF, tsum_mean8 (fun y e => F (y + e) e) fun e he => (hF e he).shift e]
  congr 1
  exact sum_congr rfl fun e _ => (Equiv.addRight e).tsum_eq fun x => F x e

/-- **One tick keeps the sum.** -/
theorem norm_step (hk1 : ∀ x, k x < 1) {s : St} (hs : FinSt s) :
    norm k (step k s) = norm k s := by
  have hs' := hs.step (k := k)
  -- the links, counted at the corner sites
  have hb : ∑' x, mean8 (fun e => (step k s).b x e ^ 2) =
      ∑' x, mean8 (fun e => out k s x e ^ 2) := by
    rw [← shift_mean8 (fun x e => (step k s).b x e ^ 2) fun e he =>
      hs'.fs fun x hq => by rw [hq.1 e he]; ring]
    rw [← shift_mean8 (fun x e => out k s x e ^ 2) fun e he =>
      hs.fs fun x hq => by rw [out_quiet hq he]; ring]
    refine tsum_congr fun y => ?_
    have h : ∀ e, (step k s).b (y + e) e ^ 2 =
        (2 * mean8 (fun e => out k s (y + e) e) - out k s (y + e) e) ^ 2 := by
      intro e
      show (2 * corner k s (y + e - e) - out k s (y + e) e) ^ 2 = _
      rw [add_sub_cancel_right]; rfl
    simp only [h]
    exact mean8_reflect fun e => out k s (y + e) e
  have hsum1 : Summable fun x => mean8 (fun e => (step k s).b x e ^ 2) :=
    (hs'.fs fun x hq => by
      have : ∑ e ∈ cube, (step k s).b x e ^ 2 = 0 :=
        sum_eq_zero fun e he => by rw [hq.1 e he]; ring
      simp [mean8, this]).summable
  have hsum2 : Summable fun x => k x / (1 - k x) * (s.h x - 2 * read k s x) ^ 2 :=
    (hs.fs fun x hq => by rw [hq.2, read_quiet hq]; ring).summable
  have hsum3 : Summable fun x => mean8 (fun e => out k s x e ^ 2) :=
    (hs.fs fun x hq => by
      have : ∑ e ∈ cube, out k s x e ^ 2 = 0 :=
        sum_eq_zero fun e he => by rw [out_quiet hq he]; ring
      simp [mean8, this]).summable
  show ∑' x, (mean8 (fun e => (step k s).b x e ^ 2) +
      k x / (1 - k x) * (s.h x - 2 * read k s x) ^ 2) = _
  rw [hsum1.tsum_add hsum2, hb, ← hsum3.tsum_add hsum2]
  exact tsum_congr fun x => cell_keeps s (hk1 x)

/-- **The sum is conserved along the walk.** -/
theorem norm_orbit (hk1 : ∀ x, k x < 1) {s : St} (hs : FinSt s) (t : ℕ) :
    norm k (orbit k s t) = norm k s := by
  induction t with
  | zero => rfl
  | succ t ih => rw [orbit_succ, norm_step hk1 (hs.orbit t), ih]

/-! ## The reading is bounded -/

/-- The reading of a cell is bounded by the cell's share. -/
lemma read_sq_le (s : St) {x : Z3} (hk0 : 0 ≤ k x) (hk1 : k x < 1) :
    read k s x ^ 2 ≤ (1 - k x) * cellN k s x := by
  have hne : 1 - k x ≠ 0 := by linarith
  have h1 : (1 - k x) * cellN k s x =
      (1 - k x) * mean8 (fun e => s.b x e ^ 2) + k x * s.h x ^ 2 := by
    unfold cellN; field_simp
  have h2 := sq_mean8_le (s.b x)
  have h3 : 0 ≤ k x * (1 - k x) * (mean8 (s.b x) - s.h x) ^ 2 :=
    mul_nonneg (mul_nonneg hk0 (by linarith)) (sq_nonneg _)
  have h4 : 0 ≤ (1 - k x) * (mean8 (fun e => s.b x e ^ 2) - mean8 (s.b x) ^ 2) :=
    mul_nonneg (by linarith) (by linarith)
  rw [h1]
  unfold read
  nlinarith

lemma cellN_le_norm (hk0 : ∀ x, 0 ≤ k x) (hk1 : ∀ x, k x < 1) {s : St} (hs : FinSt s) (x : Z3) :
    cellN k s x ≤ norm k s :=
  (hs.fs fun _ hq => cellN_quiet hq).summable.le_tsum x fun j _ => cellN_nonneg hk0 hk1 s j

/-- **The reading of a walk is bounded for ever**, with any matter `0 ≤ k < 1`:
`read(t, x)² ≤ (1 − k x)·norm(0)`. -/
theorem read_bounded (hk0 : ∀ x, 0 ≤ k x) (hk1 : ∀ x, k x < 1) {s : St} (hs : FinSt s)
    (t : ℕ) (x : Z3) : read k (orbit k s t) x ^ 2 ≤ (1 - k x) * norm k s := by
  have h1 := read_sq_le (orbit k s t) (hk0 x) (hk1 x)
  have h2 := cellN_le_norm hk0 hk1 (hs.orbit (k := k) t) x
  rw [norm_orbit hk1 hs t] at h2
  have h3 : (1 - k x) * cellN k (orbit k s t) x ≤ (1 - k x) * norm k s :=
    mul_le_mul_of_nonneg_left h2 (by linarith [hk1 x])
  linarith

/-- **A wave that starts as a fixed point plus a walk stays within a fixed distance of the fixed
point for ever**, at `c² = 4`: with `τ t = τ* + read(t)`, a solution of the wave rule by
`steady_plus_walk`, `(τ(t, x) − τ*(x))² ≤ (1 − k x)·norm(0)`. -/
theorem steady_plus_walk_bounded (hk0 : ∀ x, 0 ≤ k x) (hk1 : ∀ x, k x < 1) {s : St}
    (hs : FinSt s) (τs : Z3 → ℝ) (t : ℕ) (x : Z3) :
    (τs x + read k (orbit k s t) x - τs x) ^ 2 ≤ (1 - k x) * norm k s := by
  rw [add_sub_cancel_left]
  exact read_bounded hk0 hk1 hs t x

end

end TopDown.Dynamics.Field.ScatteringWalk
