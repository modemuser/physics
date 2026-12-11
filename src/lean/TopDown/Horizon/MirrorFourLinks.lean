import TopDown.Horizon.MirrorIsSignFlip
import TopDown.Body.SymmetricMix

/-!
# The mirror behind a horizon on any net is complex conjugation, not a sign (WAL-160's four-link open note) (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** WAL-167, WAL-168
**Shows:**
- `place_neg_is_conj`: the table at `−θ` is the table at `θ` with every entry conjugated.
- `trace_place`: its trace is `2cos θ − q·e^{iθ}`.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Horizon.MirrorFourLinks

set_option linter.unusedSectionVars false

open Complex Matrix TopDown.Body.SymmetricMix

/-! ## One place -/

section Place

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The body's rule at a place as a table: `−e^{iθ}` on the diagonal plus `2cos θ/q` everywhere. -/
noncomputable def T (q θ : ℝ) : Matrix κ κ ℂ :=
  mixM (-exp ((θ : ℂ) * I)) (((2 * Real.cos θ / q : ℝ)) : ℂ)

theorem T_apply (q θ : ℝ) (f : κ → ℂ) (e : κ) :
    (T q θ : Matrix κ κ ℂ).mulVec f e = TopDown.Body.MassOnNet.turned q θ f e := by
  unfold T TopDown.Body.MassOnNet.turned
  rw [mixM_mulVec]; ring

theorem conj_exp_I (θ : ℝ) : (starRingEnd ℂ) (exp ((θ : ℂ) * I)) = exp (((-θ : ℝ) : ℂ) * I) := by
  rw [← exp_conj]; congr 1; simp

/-- **At `−θ` the table is the conjugate table.** -/
theorem place_neg_is_conj (q θ : ℝ) :
    (T q (-θ) : Matrix κ κ ℂ) = (T q θ).map (starRingEnd ℂ) := by
  ext i j
  simp only [T, mixM, Matrix.of_apply, Matrix.map_apply, map_add, Real.cos_neg]
  split_ifs <;> simp only [map_neg, map_zero, conj_ofReal, conj_exp_I, zero_add]

theorem trace_mixM (x y : ℂ) : trace (mixM x y : Matrix κ κ ℂ) = (Fintype.card κ : ℂ) * (x + y) := by
  simp [trace, mixM, mul_add]

/-- **The trace** is `2cos θ − q·e^{iθ}` when `q` is the number of links. -/
theorem trace_place (q θ : ℝ) (hq : (Fintype.card κ : ℝ) = q) (hq0 : q ≠ 0) :
    trace (T q θ : Matrix κ κ ℂ) = 2 * Real.cos θ - q * exp ((θ : ℂ) * I) := by
  rw [T, trace_mixM]
  have : (Fintype.card κ : ℂ) = (q : ℂ) := by exact_mod_cast hq
  rw [this]
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq0
  push_cast
  field_simp
  ring

theorem trace_conj_invariant (A M M' : Matrix κ κ ℂ) (h : M' * M = 1) :
    trace (M * A * M') = trace A := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, h, Matrix.one_mul]

theorem exp_I_re_im (θ : ℝ) : exp ((θ : ℂ) * I) = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I := by
  rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin]

/-- **No invertible table turns the rule at `θ` into the rule at `−θ`**, for any number of links
`q ≥ 1`, when `sin θ ≠ 0`. -/
theorem no_similarity (q θ : ℝ) (hq : (Fintype.card κ : ℝ) = q) (hq0 : q ≠ 0)
    (hs : Real.sin θ ≠ 0) (M M' : Matrix κ κ ℂ) (h : M' * M = 1) :
    M * T q θ * M' ≠ T q (-θ) := by
  intro hc
  have h1 := congrArg trace hc
  rw [trace_conj_invariant _ _ _ h, trace_place q θ hq hq0, trace_place q (-θ) hq hq0,
    exp_I_re_im, exp_I_re_im, Real.cos_neg, Real.sin_neg] at h1
  push_cast at h1
  have h3 : ((q * Real.sin θ : ℝ) : ℂ) * (2 * I) = 0 := by push_cast; linear_combination -h1
  rcases mul_eq_zero.mp h3 with h4 | h4
  · rcases mul_eq_zero.mp (Complex.ofReal_eq_zero.mp h4) with h5 | h5
    · exact hq0 h5
    · exact hs h5
  · simp at h4

/-- **With a minus it needs two links** (or `cos θ = 0`, where the table is a number times one). -/
theorem minus_similarity_needs_two (q θ : ℝ) (hq : (Fintype.card κ : ℝ) = q) (hq0 : q ≠ 0)
    (M M' : Matrix κ κ ℂ) (h : M' * M = 1) (hc : M * T q θ * M' = -T q (-θ)) :
    q = 2 ∨ Real.cos θ = 0 := by
  have h1 := congrArg trace hc
  rw [trace_conj_invariant _ _ _ h, Matrix.trace_neg, trace_place q θ hq hq0,
    trace_place q (-θ) hq hq0, exp_I_re_im, exp_I_re_im, Real.cos_neg, Real.sin_neg] at h1
  push_cast at h1
  have h4 : (((q - 2) * Real.cos θ : ℝ) : ℂ) * 2 = 0 := by push_cast; linear_combination -h1
  have : (q - 2) * Real.cos θ = 0 := by
    rcases mul_eq_zero.mp h4 with h5 | h5
    · exact Complex.ofReal_eq_zero.mp h5
    · norm_num at h5
  rcases mul_eq_zero.mp this with h3 | h3
  · left; linarith
  · right; exact h3

end Place

/-- **On two links it happens, with the minus**: `T(−θ) = −D·T(θ)·D`, `D = diag(1, −1)`. -/
theorem two_links_minus_sign_flip (θ : ℝ) :
    (T 2 (-θ) : Matrix (Fin 2) (Fin 2) ℂ) =
      -(TopDown.Horizon.MirrorIsSignFlip.D * T 2 θ * TopDown.Horizon.MirrorIsSignFlip.D) := by
  ext i j
  have e1 := exp_I_re_im θ
  have e2 := exp_I_re_im (-θ)
  rw [Real.cos_neg, Real.sin_neg] at e2
  fin_cases i <;> fin_cases j <;>
    simp only [T, mixM, TopDown.Horizon.MirrorIsSignFlip.D, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.neg_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one, Real.cos_neg, e1, e2] <;>
    simp

/-! ## Any net -/

section Net

variable {P L : Type*} [Fintype L] [DecidableEq P] (src dst : L → P) (rev : L → L)

/-- What arrives at the place `x`: the sum over the links that reach it. -/
noncomputable def arrive (ψ : L → ℂ) (x : P) : ℂ :=
  ∑ m ∈ Finset.univ.filter (fun m => dst m = x), ψ m

/-- One tick: the amount on `l` is the body's rule at the place `l` leaves. -/
noncomputable def step (q θ : P → ℝ) (ψ : L → ℂ) : L → ℂ := fun l =>
  ((2 * Real.cos (θ (src l)) / q (src l) : ℝ) : ℂ) * arrive dst ψ (src l) -
    exp ((θ (src l) : ℂ) * I) * ψ (rev l)

/-- The state with every amount conjugated. -/
def cj (ψ : L → ℂ) : L → ℂ := fun l => (starRingEnd ℂ) (ψ l)

theorem arrive_cj (ψ : L → ℂ) (x : P) : arrive dst (cj ψ) x = (starRingEnd ℂ) (arrive dst ψ x) := by
  simp [arrive, cj, map_sum]

/-- **The tick at `−θ` is the conjugate of the tick at `θ` from the conjugate state.** -/
theorem step_neg_conj (q θ : P → ℝ) (ψ : L → ℂ) :
    step src dst rev q (fun x => -θ x) ψ = cj (step src dst rev q θ (cj ψ)) := by
  funext l
  simp only [step, cj, map_sub, map_mul, arrive_cj, Complex.conj_conj, conj_ofReal,
    Real.cos_neg, conj_exp_I]

variable (S : P → Prop) [DecidablePred S]

/-- The mirrored turn on the stretch `S`. -/
def mirrorTurn (θ : P → ℝ) (x : P) : ℝ := if S x then -θ x else θ x

/-- `Kd`: conjugate the amounts on links that reach a place of `S`. -/
def Kd (ψ : L → ℂ) : L → ℂ := fun l => if S (dst l) then (starRingEnd ℂ) (ψ l) else ψ l

/-- `Ks`: conjugate the amounts on links that leave a place of `S`. -/
def Ks (ψ : L → ℂ) : L → ℂ := fun l => if S (src l) then (starRingEnd ℂ) (ψ l) else ψ l

/-- `E`: conjugate the amounts on links that cross the edge of `S`. -/
def E (ψ : L → ℂ) : L → ℂ := fun l => if (S (src l) ↔ S (dst l)) then ψ l else (starRingEnd ℂ) (ψ l)

theorem Kd_Kd (ψ : L → ℂ) : Kd dst S (Kd dst S ψ) = ψ := by
  funext l; unfold Kd; split_ifs <;> simp

theorem Ks_eq (ψ : L → ℂ) : Ks src S ψ = Kd dst S (E src dst S ψ) := by
  funext l
  unfold Ks Kd E
  by_cases h1 : S (src l) <;> by_cases h2 : S (dst l) <;> simp [h1, h2]

theorem arrive_Kd (ψ : L → ℂ) (x : P) :
    arrive dst (Kd dst S ψ) x = if S x then (starRingEnd ℂ) (arrive dst ψ x) else arrive dst ψ x := by
  unfold arrive Kd
  split_ifs with h
  · rw [map_sum]
    apply Finset.sum_congr rfl
    intro m hm
    rw [(Finset.mem_filter.mp hm).2, ite_eq_left h]
  · apply Finset.sum_congr rfl
    intro m hm
    rw [(Finset.mem_filter.mp hm).2, ite_eq_right h]

/-- **One tick of the mirrored rule is `Ks ∘ step θ ∘ Kd`.** -/
theorem step_mirror (hrev : ∀ l, dst (rev l) = src l) (q θ : P → ℝ) (ψ : L → ℂ) :
    step src dst rev q (mirrorTurn S θ) ψ = Ks src S (step src dst rev q θ (Kd dst S ψ)) := by
  funext l
  unfold Ks
  by_cases h : S (src l)
  · rw [ite_eq_left h]
    simp only [step, mirrorTurn, ite_eq_left h, arrive_Kd, Kd, hrev, map_sub, map_mul,
      Complex.conj_conj, conj_ofReal, Real.cos_neg, conj_exp_I]
  · rw [ite_eq_right h]
    simp only [step, mirrorTurn, ite_eq_right h, arrive_Kd, Kd, hrev]

/-- **`n` ticks of the mirrored rule are `Kd ∘ (E ∘ step θ)^n ∘ Kd`.** -/
theorem iterate_mirror (hrev : ∀ l, dst (rev l) = src l) (q θ : P → ℝ) (n : ℕ) (ψ : L → ℂ) :
    (step src dst rev q (mirrorTurn S θ))^[n] ψ =
      Kd dst S ((fun φ => E src dst S (step src dst rev q θ φ))^[n] (Kd dst S ψ)) := by
  induction n generalizing ψ with
  | zero => simp [Kd_Kd]
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih, step_mirror src dst rev S hrev, Ks_eq src dst S,
      Kd_Kd, ← Function.iterate_succ_apply]

/-- With no edge `E` does nothing. -/
theorem E_no_edge (h : ∀ l, S (src l) ↔ S (dst l)) (ψ : L → ℂ) : E src dst S ψ = ψ := by
  funext l; unfold E; rw [ite_eq_left (h l)]

/-- **On the whole net the mirrored run is the conjugate of the plain run from the conjugate
start.** -/
theorem whole_net_mirror (q θ : P → ℝ) (n : ℕ) (ψ : L → ℂ) :
    (step src dst rev q (fun x => -θ x))^[n] ψ = cj ((step src dst rev q θ)^[n] (cj ψ)) := by
  induction n generalizing ψ with
  | zero => funext l; simp [cj]
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih, step_neg_conj]
    have : cj (cj (step src dst rev q θ (cj ψ))) = step src dst rev q θ (cj ψ) := by
      funext l; simp [cj]
    rw [this, ← Function.iterate_succ_apply]

/-- The run of the plain rule with the conjugations at the edges. -/
noncomputable def edgeRun (q θ : P → ℝ) (n : ℕ) (ψ : L → ℂ) : L → ℂ :=
  (fun φ => E src dst S (step src dst rev q θ φ))^[n] ψ

/-- **Same squares on every link**, from a start that `Kd` leaves as it is. -/
theorem density_mirror (hrev : ∀ l, dst (rev l) = src l) (q θ : P → ℝ) (n : ℕ) (ψ : L → ℂ)
    (hψ : Kd dst S ψ = ψ) (l : L) :
    normSq ((step src dst rev q (mirrorTurn S θ))^[n] ψ l) =
      normSq (edgeRun src dst rev S q θ n ψ l) := by
  rw [iterate_mirror src dst rev S hrev, hψ]
  unfold edgeRun Kd
  split_ifs <;> simp

/-- **The meeting of two links that reach one place**: the same outside `S`, its conjugate
inside (real part the same, imaginary part of the other sign). -/
theorem meeting_mirror (hrev : ∀ l, dst (rev l) = src l) (q θ : P → ℝ) (n : ℕ) (ψ : L → ℂ)
    (hψ : Kd dst S ψ = ψ) (l m : L) (hlm : dst l = dst m) :
    (starRingEnd ℂ) ((step src dst rev q (mirrorTurn S θ))^[n] ψ l) *
        (step src dst rev q (mirrorTurn S θ))^[n] ψ m =
      if S (dst l) then
        (starRingEnd ℂ) ((starRingEnd ℂ) (edgeRun src dst rev S q θ n ψ l) * edgeRun src dst rev S q θ n ψ m)
      else (starRingEnd ℂ) (edgeRun src dst rev S q θ n ψ l) * edgeRun src dst rev S q θ n ψ m := by
  rw [iterate_mirror src dst rev S hrev, hψ]
  unfold edgeRun Kd
  rw [← hlm]
  split_ifs <;> simp

/-- **What arrives at a place** is its conjugate inside `S` and the same outside. -/
theorem arrive_mirror (hrev : ∀ l, dst (rev l) = src l) (q θ : P → ℝ) (n : ℕ) (ψ : L → ℂ)
    (hψ : Kd dst S ψ = ψ) (x : P) :
    arrive dst ((step src dst rev q (mirrorTurn S θ))^[n] ψ) x =
      if S x then (starRingEnd ℂ) (arrive dst (edgeRun src dst rev S q θ n ψ) x)
      else arrive dst (edgeRun src dst rev S q θ n ψ) x := by
  rw [iterate_mirror src dst rev S hrev, hψ, arrive_Kd]
  rfl

/-- The written amount at a place: `(2/q)·|what arrives|²` less the sum of the arriving squares
(WAL-085's time wire squared less the space wires'). -/
noncomputable def written (q : P → ℝ) (ψ : L → ℂ) (x : P) : ℝ :=
  2 / q x * normSq (arrive dst ψ x) - ∑ m ∈ Finset.univ.filter (fun m => dst m = x), normSq (ψ m)

/-- **The written amount is the same at every place** for the mirrored run and the run with the
conjugations at the edges (which is the mirrored run seen through `Kd`; not the bare plain run). -/
theorem written_mirror (hrev : ∀ l, dst (rev l) = src l) (q θ : P → ℝ) (n : ℕ) (ψ : L → ℂ)
    (hψ : Kd dst S ψ = ψ) (x : P) :
    written dst q ((step src dst rev q (mirrorTurn S θ))^[n] ψ) x =
      written dst q (edgeRun src dst rev S q θ n ψ) x := by
  unfold written
  rw [arrive_mirror src dst rev S hrev q θ n ψ hψ x]
  congr 1
  · split_ifs <;> simp
  · apply Finset.sum_congr rfl
    intro m _
    exact density_mirror src dst rev S hrev q θ n ψ hψ m

end Net

end TopDown.Horizon.MirrorFourLinks
