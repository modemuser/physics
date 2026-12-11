import Mathlib
import TopDown.Rule.ComplexEventForced

/-!
# What the gauge `w` and the sign of the complex event leave unseen (BOT-014) (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOT-014
**Shows:**
- One event. `eventC_gauge_vec`: `eventC w` on `(a, b)` is the real event `eventC 1` on `(a, conj w · b)`, with the second output times `w`. So `w` is a phase on the second wire, in and out. `eventC_squares_blind`: the squares of both outputs are the same as for `eventC 1` on `(a, conj w · b)`.
- The sign. `meeting_phase_blind`: multiplying both outputs of one event by a phase `λ` (`|λ| = 1`, so `λ = -1` is the sign) changes no square and no product `conj x · y` of the two outputs of that event.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
- Proven (TopDown/Rule/ComplexEventForced): the forced form for turning amounts is eventC w or its negative, |w|=1; w is a gauge (D H D^-1, D = diag(1,w)); w=1 is the real event (FourLinks.meet over sqrt2); the first-worded brief (without.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Rule.ComplexEventGauge

open Matrix Complex TopDown.Rule.ComplexEventForced

/-- The factor `1/√2` as a complex number. -/
noncomputable def kk : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)

private lemma kk_sq : kk * kk = 1 / 2 := by
  have h : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h0 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = 1 / 2 := by
    field_simp; linarith
  unfold kk
  rw [← Complex.ofReal_mul, this]; simp

/-- `eventC w` on two amounts, component by component. -/
theorem eventC_apply (w a b : ℂ) :
    (eventC w *ᵥ ![a, b]) 0 = kk * (a + star w * b) ∧
      (eventC w *ᵥ ![a, b]) 1 = kk * (w * a - b) := by
  simp [eventC, kk, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  constructor <;> ring

private lemma w_conj (w : ℂ) (hw : ‖w‖ = 1) : w * (starRingEnd ℂ) w = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hw]; simp

private lemma normSq_w (w : ℂ) (hw : ‖w‖ = 1) : Complex.normSq w = 1 := by
  rw [Complex.normSq_eq_norm_sq, hw]; norm_num

/-! ## 1. One event: the gauge is a phase on the second wire -/

/-- **The gauge on amounts**: `eventC w` on `(a, b)` is `eventC 1` on `(a, conj w · b)`, the
second output turned by `w`. -/
theorem eventC_gauge_vec (w a b : ℂ) (hw : ‖w‖ = 1) :
    (eventC w *ᵥ ![a, b]) 0 = (eventC 1 *ᵥ ![a, star w * b]) 0 ∧
      (eventC w *ᵥ ![a, b]) 1 = w * (eventC 1 *ᵥ ![a, star w * b]) 1 := by
  have hww := w_conj w hw
  rw [(eventC_apply w a b).1, (eventC_apply w a b).2, (eventC_apply 1 a (star w * b)).1,
    (eventC_apply 1 a (star w * b)).2]
  constructor
  · simp
  · simp
    linear_combination (kk * b) * hww

/-- **Squares are blind to the gauge at one event**: both outputs have the same square as for
`eventC 1` on `(a, conj w · b)`. So `w` is a phase on the second wire. -/
theorem eventC_squares_blind (w a b : ℂ) (hw : ‖w‖ = 1) (i : Fin 2) :
    Complex.normSq ((eventC w *ᵥ ![a, b]) i) =
      Complex.normSq ((eventC 1 *ᵥ ![a, star w * b]) i) := by
  obtain ⟨h0, h1⟩ := eventC_gauge_vec w a b hw
  fin_cases i
  · simpa using congrArg Complex.normSq h0
  · have := congrArg Complex.normSq h1
    simpa [Complex.normSq_mul, normSq_w w hw] using this

/-- The product `conj x · y` of the two outputs is NOT blind to `w`: it picks up `w`.
(A reading at the event is read in a phase convention for the second wire.) -/
theorem eventC_meeting_gauge (w a b : ℂ) (hw : ‖w‖ = 1) :
    star ((eventC w *ᵥ ![a, b]) 0) * (eventC w *ᵥ ![a, b]) 1 =
      w * (star ((eventC 1 *ᵥ ![a, star w * b]) 0) * (eventC 1 *ᵥ ![a, star w * b]) 1) := by
  obtain ⟨h0, h1⟩ := eventC_gauge_vec w a b hw
  rw [h0, h1]; ring

/-! ## 2. The sign -/

/-- **A phase on both outputs of one event changes no square and no product of its outputs.**
At `λ = -1` this is the overall sign. -/
theorem meeting_phase_blind (l x y : ℂ) (hl : ‖l‖ = 1) :
    Complex.normSq (l * x) = Complex.normSq x ∧ Complex.normSq (l * y) = Complex.normSq y ∧
      star (l * x) * (l * y) = star x * y := by
  have hll := w_conj l hl
  refine ⟨?_, ?_, ?_⟩
  · rw [Complex.normSq_mul, normSq_w l hl]; ring
  · rw [Complex.normSq_mul, normSq_w l hl]; ring
  · simp only [Complex.star_def, map_mul]
    linear_combination ((starRingEnd ℂ) x * y) * hll

/-- A run of layer maps, each with a sign in front: `run [(σ₁, f₁), …] v` applies `f₁`, times
`σ₁`, then `f₂` times `σ₂`, and so on. -/
def run {V : Type*} [AddCommGroup V] [Module ℂ V] : List (ℂ × (V →ₗ[ℂ] V)) → V → V
  | [], v => v
  | (s, f) :: l, v => run l (s • f v)

private lemma run_smul {V : Type*} [AddCommGroup V] [Module ℂ V] (l : List (ℂ × (V →ₗ[ℂ] V)))
    (c : ℂ) (v : V) : run l (c • v) = c • run l v := by
  induction l generalizing v with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨s, f⟩ := p
    simp only [run, map_smul]
    rw [smul_comm s c, ih]

/-- **A sign on every event of a layer together is one common sign on the whole run**: the
signed run is `∏ σ` times the unsigned run, for any linear layers. (So it changes no square.) -/
theorem signed_run {V : Type*} [AddCommGroup V] [Module ℂ V] (l : List (ℂ × (V →ₗ[ℂ] V)))
    (v : V) :
    run l v = (l.map Prod.fst).prod • run (l.map fun p => ((1 : ℂ), p.2)) v := by
  induction l generalizing v with
  | nil => simp [run]
  | cons p l ih =>
    obtain ⟨s, f⟩ := p
    simp only [run, List.map_cons, List.prod_cons, one_smul]
    rw [ih, run_smul, smul_smul, mul_comm]

/-- One event of two on wires `i ≠ j` among `n` wires, with a sign `σ` on its two outputs and the
phase `w`; other wires idle. -/
noncomputable def evS {n : ℕ} (σ : ℂ) (i j : Fin n) (w : ℂ) (v : Fin n → ℂ) : Fin n → ℂ :=
  Function.update (Function.update v i (σ * (kk * (v i + star w * v j)))) j
    (σ * (kk * (w * v i - v j)))

/-- The event with no sign. -/
noncomputable def evA {n : ℕ} (i j : Fin n) (w : ℂ) (v : Fin n → ℂ) : Fin n → ℂ :=
  evS 1 i j w v

private lemma kk_pos : 0 < (1 / Real.sqrt 2 : ℝ) := by
  have := Real.sqrt_pos.mpr (show (0 : ℝ) < 2 by norm_num)
  positivity

/-- **A sign at one event only IS seen.** Three wires, input `(1, 0, 0)`: the event on wires
`0, 1`; then the event on wires `1, 2` with sign `σ`; then the event on `0, 1` again. The
square of the first output differs between `σ = 1` and `σ = -1`. -/
theorem one_sign_seen :
    let v : Fin 3 → ℂ := ![1, 0, 0]
    let net : ℂ → Fin 3 → ℂ := fun σ =>
      evS 1 0 1 1 (evS σ 1 2 1 (evS 1 0 1 1 v))
    Complex.normSq (net 1 0) ≠ Complex.normSq (net (-1) 0) := by
  intro v net
  set k : ℝ := 1 / Real.sqrt 2 with hk
  have hkp : 0 < k := kk_pos
  have hkk : k * k = 1 / 2 := by
    have h : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h0 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    rw [hk]; field_simp; linarith
  have key : ∀ σ : ℂ, net σ 0 = kk * (kk + σ * (kk * kk)) := by
    intro σ
    simp [net, v, evS]
  have e1 : net 1 0 = ((k * (k + k * k) : ℝ) : ℂ) := by
    rw [key]; simp [kk, hk]
  have e2 : net (-1) 0 = ((k * (k - k * k) : ℝ) : ℂ) := by
    rw [key]; simp [kk, hk]; ring
  rw [e1, e2, Complex.normSq_ofReal, Complex.normSq_ofReal]
  intro h
  have : (k * (k + k * k)) * (k * (k + k * k)) - (k * (k - k * k)) * (k * (k - k * k)) = 4 * k ^ 5 := by
    ring
  have h5 : 0 < 4 * k ^ 5 := by positivity
  linarith

/-! ## 3. A gauge field on the wires -/

/-- A net: a list of events, each on a pair of wires with its own phase `w`. -/
noncomputable def runNet {n : ℕ} : List (Fin n × Fin n × ℂ) → (Fin n → ℂ) → (Fin n → ℂ)
  | [], v => v
  | (i, j, w) :: l, v => runNet l (evA i j w v)

/-- One event under a phase convention `φ` per wire: with `w = φ j · conj (φ i)` it is the real
event on the phase-stripped amounts, the outputs given their phases back. -/
theorem evA_gauge {n : ℕ} (φ : Fin n → ℂ) (i j : Fin n) (hij : i ≠ j) (hφ : ∀ a, ‖φ a‖ = 1)
    (u : Fin n → ℂ) :
    evA i j (φ j * star (φ i)) (fun a => φ a * u a) = fun a => φ a * evA i j 1 u a := by
  have hi := w_conj (φ i) (hφ i)
  have hj := w_conj (φ j) (hφ j)
  funext a
  by_cases haj : a = j
  · subst haj
    simp [evA, evS]
    linear_combination (kk * (φ a * u i)) * hi
  · by_cases hai : a = i
    · subst hai
      simp [evA, evS, hij]
      linear_combination (kk * (φ a * u j)) * hj
    · simp [evA, evS, haj, hai]

/-- **The unseen direction, in general.** On any net of events on pairs of wires, if the phase of
the event on `(i, j)` is `φ j · conj (φ i)` for one phase `φ` per wire, the net is the net with
all phases `1`, run on the phase-stripped input and with the phases put back on the output. -/
theorem gauge_net {n : ℕ} (φ : Fin n → ℂ) (hφ : ∀ a, ‖φ a‖ = 1)
    (L : List (Fin n × Fin n)) (hL : ∀ e ∈ L, e.1 ≠ e.2) (u : Fin n → ℂ) :
    runNet (L.map fun e => (e.1, e.2, φ e.2 * star (φ e.1))) (fun a => φ a * u a) =
      fun a => φ a * runNet (L.map fun e => (e.1, e.2, (1 : ℂ))) u a := by
  induction L generalizing u with
  | nil => rfl
  | cons e L ih =>
    have he := hL e (List.mem_cons_self ..)
    have hL' : ∀ e' ∈ L, e'.1 ≠ e'.2 := fun e' h => hL e' (List.mem_cons_of_mem _ h)
    simp only [List.map_cons, runNet]
    rw [evA_gauge φ e.1 e.2 he hφ u]
    exact ih hL' _

/-- **So every square is that of the real net on the phase-stripped input.** -/
theorem gauge_net_squares {n : ℕ} (φ : Fin n → ℂ) (hφ : ∀ a, ‖φ a‖ = 1)
    (L : List (Fin n × Fin n)) (hL : ∀ e ∈ L, e.1 ≠ e.2) (u : Fin n → ℂ) (a : Fin n) :
    Complex.normSq (runNet (L.map fun e => (e.1, e.2, φ e.2 * star (φ e.1)))
        (fun b => φ b * u b) a) =
      Complex.normSq (runNet (L.map fun e => (e.1, e.2, (1 : ℂ))) u a) := by
  rw [gauge_net φ hφ L hL u, Complex.normSq_mul, normSq_w _ (hφ a)]; ring

/-- **The seen direction, two wires.** The event on wires `0, 1` with `w = 1`, then again with
`w = 1`: the square of the first output is `1`. With `w = 1` then `w = -1` (net phase `-1` round
the loop of the two events, which no phase per wire gives, since a gauge makes both `w` equal on
the same oriented pair) it is `0`. -/
theorem loop_phase_seen :
    let v : Fin 2 → ℂ := ![1, 0]
    Complex.normSq (runNet [((0 : Fin 2), (1 : Fin 2), (1 : ℂ)), (0, 1, 1)] v 0) = 1 ∧
      Complex.normSq (runNet [((0 : Fin 2), (1 : Fin 2), (1 : ℂ)), (0, 1, -1)] v 0) = 0 := by
  intro v
  have h2 : kk * kk = 1 / 2 := kk_sq
  constructor
  · have : runNet [((0 : Fin 2), (1 : Fin 2), (1 : ℂ)), (0, 1, 1)] v 0 = 1 := by
      simp [runNet, evA, evS, v]
      linear_combination 2 * h2
    rw [this]; simp
  · have : runNet [((0 : Fin 2), (1 : Fin 2), (1 : ℂ)), (0, 1, -1)] v 0 = 0 := by
      simp [runNet, evA, evS, v]
    rw [this]; simp

end TopDown.Rule.ComplexEventGauge
