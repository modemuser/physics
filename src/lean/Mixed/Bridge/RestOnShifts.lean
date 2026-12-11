import Mixed.Bridge.FourIsAChi
import TopDown.Statics.Bodies.NewtonPotential
import Physics.Stack.Nine

/-!
# The rest of the rule at rest: a field from place to place, on the bottom-up construction's shifts

**Records:** CRY-121
**Shows:**
- `gram`: `rI`, `rJ`, `rK` are roots (length 2), at right angles to each other and to `rOne`.
- `pair_emb`, `emb norm`: `pair (emb x) (emb y) = 2 (x.y)` and so `pair (emb x) (emb x) = 2 |x|^2` (integers, no roots). `eucl_sq`, `eucl_eq`: the old length is `eucl x = sqrt (pair/2)`, and `eucl x ^ 2 = pair (emb x) (emb x) / 2`. `emb_add`, `emb_injective`: it is additive and one to one.
- `shiftBy_add`: `shiftBy β (shiftBy γ v) = shiftBy (β + γ) v`; `hop_is_shift`: the neighbour of place `β` along the step `e` is the shift by `emb e` taken after the shift of `β`. `shift_step`: each of the eight steps' shifts is a word in the nine mirrors (a sum of three signed roots).
- `rOne_fixed`: the shift `emb x` does NOT move the roots `ofPair rOne n` of the first four's hub (`pair rOne (emb x) = 0`). So "places are the points reached from `rOne` by the shifts" is false as worded: the place is the shift itself (the label), not a point of the stack reached from `rOne`.
- The old half of the rule at rest through `emb`, each the old theorem applied to the pulled-back counts (`clean_to_old` is the only step, by `avg_pullback`): `clean_total` (`bcc_total`: ticks plus heat is `2 lam` at every shift); `clean_harmonic` (`bcc_harmonic`: off matter the potential is the mean over the eight.
**Does not show:**
- (1) That a count sits on a shift: `CleanSteady` puts the counts `τ`, `η` on the labels `β`, a reading (CRY-050 puts counts on roots, not on shifts).
**Rests on:** none (mathematics only)
-/

namespace Mixed.Bridge.RestOnShifts

open Physics.E8.Storeys TopDown.Statics.Rule.Defs TopDown.Statics.Rule.PairBridgeFromWalkers TopDown.Statics.Rule.PairEvents TopDown.Statics.Rule.Schwarzschild Physics.E8 Physics.Stack Mixed.Bridge.FourIsAChi TopDown.Statics.Green.GreenFunction
  TopDown.Statics.Bodies.NewtonPotential Finset Filter Topology

noncomputable section

/-! ## The map `emb` and its form -/

/-- **Put in (a choice of three roots of one four).** The old place `x` as a vector of E8's root
lattice: `x 0 • rI + x 1 • rJ + x 2 • rK`. -/
def emb (x : Z3) : Fin 8 → ℤ := x 0 • rI + x 1 • rJ + x 2 • rK

theorem gram :
    Physics.E8.FirstFiveStoreys.pair rI rI = 2 ∧ Physics.E8.FirstFiveStoreys.pair rJ rJ = 2 ∧ Physics.E8.FirstFiveStoreys.pair rK rK = 2 ∧
    Physics.E8.FirstFiveStoreys.pair rI rJ = 0 ∧ Physics.E8.FirstFiveStoreys.pair rJ rI = 0 ∧ Physics.E8.FirstFiveStoreys.pair rI rK = 0 ∧ Physics.E8.FirstFiveStoreys.pair rK rI = 0 ∧
    Physics.E8.FirstFiveStoreys.pair rJ rK = 0 ∧ Physics.E8.FirstFiveStoreys.pair rK rJ = 0 ∧
    Physics.E8.FirstFiveStoreys.pair rOne rI = 0 ∧ Physics.E8.FirstFiveStoreys.pair rOne rJ = 0 ∧ Physics.E8.FirstFiveStoreys.pair rOne rK = 0 ∧
    Physics.E8.FirstFiveStoreys.pair rI rOne = 0 ∧ Physics.E8.FirstFiveStoreys.pair rJ rOne = 0 ∧ Physics.E8.FirstFiveStoreys.pair rK rOne = 0 := by
  decide +kernel

theorem pair_smul_left' (k : ℤ) (a b : Fin 8 → ℤ) : Physics.E8.FirstFiveStoreys.pair (k • a) b = k * Physics.E8.FirstFiveStoreys.pair a b := by
  unfold Physics.E8.FirstFiveStoreys.pair; simp only [smul_dotProduct, smul_eq_mul]

theorem pair_smul_right' (k : ℤ) (a b : Fin 8 → ℤ) : Physics.E8.FirstFiveStoreys.pair a (k • b) = k * Physics.E8.FirstFiveStoreys.pair a b := by
  unfold Physics.E8.FirstFiveStoreys.pair; simp only [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]

theorem pair_emb (x y : Z3) :
    Physics.E8.FirstFiveStoreys.pair (emb x) (emb y) = 2 * (x 0 * y 0 + x 1 * y 1 + x 2 * y 2) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, -⟩ := gram
  unfold emb
  simp only [Physics.E8.FirstFiveStoreys.pair_add_left, Physics.E8.FirstFiveStoreys.pair_add_right, pair_smul_left', pair_smul_right',
    a1, a2, a3, a4, a5, a6, a7, a8, a9]
  ring

/-- **The old length squared, exactly:** `pair (emb x) (emb x) = 2 (x0² + x1² + x2²)`. -/
theorem emb_norm (x : Z3) :
    Physics.E8.FirstFiveStoreys.pair (emb x) (emb x) = 2 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) := by
  rw [pair_emb]; ring

theorem pair_emb_one (x : Z3) : Physics.E8.FirstFiveStoreys.pair rOne (emb x) = 0 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, b1, b2, b3, -⟩ := gram
  unfold emb
  simp only [Physics.E8.FirstFiveStoreys.pair_add_right, pair_smul_right', b1, b2, b3]; ring

theorem pair_rI_emb (x : Z3) : Physics.E8.FirstFiveStoreys.pair rI (emb x) = 2 * x 0 := by
  obtain ⟨a1, -, -, a4, -, a6, -, -, -, -⟩ := gram
  unfold emb
  simp only [Physics.E8.FirstFiveStoreys.pair_add_right, pair_smul_right', a1, a4, a6]; ring

theorem pair_rJ_emb (x : Z3) : Physics.E8.FirstFiveStoreys.pair rJ (emb x) = 2 * x 1 := by
  obtain ⟨-, a2, -, -, a5, -, -, a8, -, -⟩ := gram
  unfold emb
  simp only [Physics.E8.FirstFiveStoreys.pair_add_right, pair_smul_right', a2, a5, a8]; ring

theorem pair_rK_emb (x : Z3) : Physics.E8.FirstFiveStoreys.pair rK (emb x) = 2 * x 2 := by
  obtain ⟨-, -, a3, -, -, -, a7, -, a9, -⟩ := gram
  unfold emb
  simp only [Physics.E8.FirstFiveStoreys.pair_add_right, pair_smul_right', a3, a7, a9]; ring

theorem emb_add (x y : Z3) : emb (x + y) = emb x + emb y := by
  funext i; simp only [emb, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem emb_injective : Function.Injective emb := by
  intro x y h
  have h1 := congrArg (Physics.E8.FirstFiveStoreys.pair rI) h
  have h2 := congrArg (Physics.E8.FirstFiveStoreys.pair rJ) h
  have h3 := congrArg (Physics.E8.FirstFiveStoreys.pair rK) h
  rw [pair_rI_emb, pair_rI_emb] at h1
  rw [pair_rJ_emb, pair_rJ_emb] at h2
  rw [pair_rK_emb, pair_rK_emb] at h3
  funext i
  fin_cases i
  · simp only [Fin.zero_eta]; omega
  · simp only [Fin.mk_one]; omega
  · change x 2 = y 2; omega

/-- **The old length is the root of the form over two** (the square is exact, no roots needed:
`eucl_sq`). -/
theorem eucl_sq (x : Z3) : eucl x ^ 2 = ((Physics.E8.FirstFiveStoreys.pair (emb x) (emb x) : ℤ) : ℝ) / 2 := by
  have h : eucl x ^ 2 = ∑ i, ((x i : ℝ)) ^ 2 := by
    unfold eucl; exact Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _))
  rw [h, emb_norm, Fin.sum_univ_three]; push_cast; ring

theorem eucl_eq (x : Z3) : eucl x = Real.sqrt (((Physics.E8.FirstFiveStoreys.pair (emb x) (emb x) : ℤ) : ℝ) / 2) := by
  rw [← eucl_sq]; exact (Real.sqrt_sq (eucl_nonneg x)).symm

/-! ## The places as shifts of the stack -/

theorem shiftBy_add (β γ : Fin 8 → ℤ) (v : Fin 9 → ℤ) :
    Nine.shiftBy β (Nine.shiftBy γ v) = Nine.shiftBy (β + γ) v := by
  have hr : ∀ a b : Fin 8 → ℤ, Roof.pair a (b) = Physics.E8.FirstFiveStoreys.pair a b := fun _ _ => rfl
  unfold Nine.shiftBy
  rw [Nine.wOf_add, Nine.wOf_smul, Nine.wOf_delta, smul_zero, add_zero]
  have : Roof.pair (Nine.wOf v) (β + γ) = Roof.pair (Nine.wOf v) β + Roof.pair (Nine.wOf v) γ := by
    rw [hr, hr, hr, Physics.E8.FirstFiveStoreys.pair_add_right]
  rw [this, add_smul]; abel

/-- The neighbour of place `β` along the step `e` is the shift by `emb e` after the shift of `β`. -/
theorem hop_is_shift (β : Fin 8 → ℤ) (e : Z3) (v : Fin 9 → ℤ) :
    Nine.shiftBy (β + emb e) v = Nine.shiftBy (emb e) (Nine.shiftBy β v) := by
  rw [shiftBy_add, add_comm]

theorem inGroup_add {β γ : Fin 8 → ℤ} (hb : Nine.InGroup (Nine.shiftBy β))
    (hg : Nine.InGroup (Nine.shiftBy γ)) : Nine.InGroup (Nine.shiftBy (β + γ)) :=
  Nine.InGroup.congr (fun v => (shiftBy_add β γ v).symm) (Nine.InGroup.comp hb hg)

theorem root_pm {c : ℤ} (hc : c = 1 ∨ c = -1) {r : Fin 8 → ℤ} (hr : Physics.E8.FirstFiveStoreys.pair r r = 2) :
    IsRoot E8 (c • r) := by
  apply Nine.norm_two_root
  have h : Roof.pair (c • r) (c • r) = c * c * Physics.E8.FirstFiveStoreys.pair r r := by
    rw [Nine.pair_smul_left, Nine.pair_smul_right]
    change c * (c * Physics.E8.FirstFiveStoreys.pair r r) = _
    ring
  rw [h, hr]
  rcases hc with rfl | rfl <;> norm_num

theorem mem_steps_pm {e : Z3} (h : e ∈ steps) (i : Fin 3) : e i = 1 ∨ e i = -1 := by
  simp only [steps, Fintype.mem_piFinset, Finset.mem_insert, Finset.mem_singleton] at h
  exact h i

/-- **Each of the eight steps, as a shift of the stack, is a word in the nine mirrors** (a sum of
three signed roots, `Nine.shift_in_group`). -/
theorem shift_step {e : Z3} (h : e ∈ steps) : Nine.InGroup (Nine.shiftBy (emb e)) := by
  obtain ⟨a1, a2, a3, -⟩ := gram
  have r1 := Nine.shift_in_group _ (root_pm (mem_steps_pm h 0) a1)
  have r2 := Nine.shift_in_group _ (root_pm (mem_steps_pm h 1) a2)
  have r3 := Nine.shift_in_group _ (root_pm (mem_steps_pm h 2) a3)
  exact inGroup_add (inGroup_add r1 r2) r3

/-- Different places are different shifts: the frame counts of `ofPair rI 0`, `ofPair rJ 0`,
`ofPair rK 0` tell them apart. -/
theorem shift_injective {x y : Z3} (h : Nine.shiftBy (emb x) = Nine.shiftBy (emb y)) : x = y := by
  apply emb_injective
  have key : ∀ r : Fin 8 → ℤ, Physics.E8.FirstFiveStoreys.pair r (emb x) = Physics.E8.FirstFiveStoreys.pair r (emb y) := by
    intro r
    have := congrFun h (Nine.ofPair r 0)
    rw [Nine.shiftBy_ofPair, Nine.shiftBy_ofPair] at this
    have h0 := (Nine.ofPair_inj this).2
    have h' : Roof.pair r (emb x) = Roof.pair r (emb y) := by omega
    exact h'
  have h1 := key rI
  have h2 := key rJ
  have h3 := key rK
  rw [pair_rI_emb, pair_rI_emb] at h1
  rw [pair_rJ_emb, pair_rJ_emb] at h2
  rw [pair_rK_emb, pair_rK_emb] at h3
  have hx : x = y := by
    funext i
    fin_cases i
    · simp only [Fin.zero_eta]; omega
    · simp only [Fin.mk_one]; omega
    · change x 2 = y 2; omega
  rw [hx]

/-- **The shift by the three does not move the hub's roots.** So the place is the shift (a label),
not a point of the stack reached from `rOne`. -/
theorem rOne_fixed (x : Z3) (n : ℤ) :
    Nine.shiftBy (emb x) (Nine.ofPair rOne n) = Nine.ofPair rOne n := by
  rw [Nine.shiftBy_ofPair]
  have : Roof.pair rOne (emb x) = 0 := pair_emb_one x
  rw [this, add_zero]

/-! ## The hop on counts that sit on shifts (put in) -/

/-- The mean of a count over the eight neighbour shifts `β + emb e`. -/
def hopMean (f : (Fin 8 → ℤ) → ℝ) (β : Fin 8 → ℤ) : ℝ :=
  (∑ e ∈ steps, f (β + emb e)) / 8

theorem avg_pullback (f : (Fin 8 → ℤ) → ℝ) (x : Z3) :
    avg (fun y => f (emb y)) x = hopMean f (emb x) := by
  unfold avg hopMean
  congr 1
  exact Finset.sum_congr rfl (fun e _ => by show f (emb (x + e)) = f (emb x + emb e); rw [emb_add])

/-- **Put in (a reading).** The steady counts of the old file (`BCCSteady`), with the counts `τ`
(ticks) and `η` (bits) sitting on the shifts `emb x` and hopping alike to the eight neighbour shifts;
`far_ticks`, `far_heat` are the put-in far store, "no end". -/
structure CleanSteady (k : Z3 → ℝ) (lam : ℝ) (τ η : (Fin 8 → ℤ) → ℝ) : Prop where
  ticks : ∀ x, τ (emb x) = (1 - k x) * hopMean τ (emb x)
  heat : ∀ x, η (emb x) = hopMean η (emb x) + k x * hopMean τ (emb x)
  far_ticks : Tendsto (fun x => τ (emb x)) cofinite (𝓝 lam)
  far_heat : Tendsto (fun x => η (emb x)) cofinite (𝓝 lam)

/-- The potential read off a shift. -/
def U (lam : ℝ) (τ η : (Fin 8 → ℤ) → ℝ) (β : Fin 8 → ℤ) : ℝ := (η β - τ β) / lam

variable {k : Z3 → ℝ} {lam : ℝ} {τ η : (Fin 8 → ℤ) → ℝ}

/-- **The transport.** Counts steady on the shifts are the old steady counts on `Z3` pulled back
through `emb`. -/
theorem clean_to_old (hs : CleanSteady k lam τ η) :
    BCCSteady k lam (fun x => τ (emb x)) (fun x => η (emb x)) where
  ticks x := by have := hs.ticks x; rw [avg_pullback]; exact this
  heat x := by have := hs.heat x; rw [avg_pullback, avg_pullback]; exact this
  far_ticks := hs.far_ticks
  far_heat := hs.far_heat

/-- **One κ.** (`bcc_total`.) Ticks plus bits is `2 lam` at every shift, whatever the matter. -/
theorem clean_total (hs : CleanSteady k lam τ η) : ∀ x, τ (emb x) + η (emb x) = 2 * lam :=
  bcc_total (clean_to_old hs)

/-- **Harmonic off matter.** (`bcc_harmonic`.) Where `k x = 0` the potential equals the mean of the
potential over the eight neighbour shifts. -/
theorem clean_harmonic (hs : CleanSteady k lam τ η) {x : Z3} (hk : k x = 0) :
    U lam τ η (emb x) = hopMean (U lam τ η) (emb x) := by
  have h := bcc_harmonic (clean_to_old hs) hk
  have e : avg (potential lam (fun x => τ (emb x)) (fun x => η (emb x))) x
      = hopMean (U lam τ η) (emb x) := avg_pullback (U lam τ η) x
  rw [e] at h
  exact h

/-- **`U = Q G`** (`U_eq_QG`): for matter at the one place `0` only. -/
theorem clean_U_eq_QG (hs : CleanSteady k lam τ η) (hlam : lam ≠ 0)
    (hk : ∀ x, x ≠ 0 → k x = 0) :
    ∀ x, U lam τ η (emb x) = source k lam (fun x => τ (emb x)) * G x :=
  U_eq_QG (clean_to_old hs) hlam hk

/-- Clock (ticks over bits) at a shift is the old `Nr` of the potential. -/
theorem clean_clock (hs : CleanSteady k lam τ η) (hlam : 0 < lam) (x : Z3) :
    τ (emb x) / η (emb x) = Nr (U lam τ η (emb x)) :=
  clockAt_eq (clean_to_old hs) hlam x

/-- Ruler at a shift is the old `Lr` of the potential. -/
theorem clean_ruler (hs : CleanSteady k lam τ η) (hlam : 0 < lam) {n₀ : ℝ} (hn₀ : 0 < n₀)
    (x : Z3) :
    nstar (1 / 6) ((1 / 4) / (6 * n₀)) (η (emb x)) (τ (emb x) + η (emb x)) / n₀ =
      Lr (U lam τ η (emb x)) :=
  rulerAt_eq (clean_to_old hs) hlam hn₀ x

/-- The length of a shift's label: the root of the form over two. -/
def reach (x : Z3) : ℝ := Real.sqrt (((Physics.E8.FirstFiveStoreys.pair (emb x) (emb x) : ℤ) : ℝ) / 2)

/-- **Schwarzschild's far field on the clean net** (`schwarzschild_far_field`, transported). With
matter at the one place `0` only, the potential from the counts is `Q G`; Schwarzschild's two
conditions hold at every place with `0 < U < 2` (and `0 < M`); and far away, `U` times
`reach x = sqrt (pair (emb x) (emb x) / 2)` is within `eps` of `M = cBCC * Q`, the clock and ruler
within `eps / reach` of `N (M / reach)`, `L (M / reach)` and `1 - M/reach`, `1 + M/reach`. Put in:
`hF` (textbook, the old file's named hypothesis), the far store, matter's share, and that counts
sit on shifts. -/
theorem clean_far_field (hs : CleanSteady k lam τ η) (hlam : 0 < lam)
    (hk : ∀ x, x ≠ 0 → k x = 0) (hk0 : 0 ≤ k 0) (hτ : ∀ x, 0 ≤ τ (emb x))
    {n₀ : ℝ} (hn₀ : 0 < n₀) (hF : BCCGreenAsymptotics cBCC) :
    (∀ x, U lam τ η (emb x) = source k lam (fun x => τ (emb x)) * G x) ∧
    (∀ x, 0 < cBCC * source k lam (fun x => τ (emb x)) → 0 < U lam τ η (emb x) →
      U lam τ η (emb x) < 2 →
      S1 (cBCC * source k lam (fun x => τ (emb x))) Nr Lr (U lam τ η (emb x)) ∧
      S2 (cBCC * source k lam (fun x => τ (emb x))) Lr (U lam τ η (emb x))) ∧
    (∀ ε > 0, ∃ R, ∀ x, BCC x → R ≤ reach x →
      |U lam τ η (emb x) * reach x - cBCC * source k lam (fun x => τ (emb x))| ≤ ε ∧
      |τ (emb x) / η (emb x) - Nr (cBCC * source k lam (fun x => τ (emb x)) / reach x)|
        ≤ ε / reach x ∧
      |nstar (1 / 6) ((1 / 4) / (6 * n₀)) (η (emb x)) (τ (emb x) + η (emb x)) / n₀
          - Lr (cBCC * source k lam (fun x => τ (emb x)) / reach x)| ≤ ε / reach x ∧
      |τ (emb x) / η (emb x) - (1 - cBCC * source k lam (fun x => τ (emb x)) / reach x)|
        ≤ ε / reach x ∧
      |nstar (1 / 6) ((1 / 4) / (6 * n₀)) (η (emb x)) (τ (emb x) + η (emb x)) / n₀
          - (1 + cBCC * source k lam (fun x => τ (emb x)) / reach x)| ≤ ε / reach x) := by
  obtain ⟨h1, -, h3, h4⟩ := schwarzschild_far_field (clean_to_old hs) hlam hk hk0 hτ hn₀ hF
  have key : ∀ x, reach x = eucl x := fun x => (eucl_eq x).symm
  refine ⟨h1, fun x hM h0 h2 => h3 x hM h0 h2, fun ε hε => ?_⟩
  obtain ⟨R, hR⟩ := h4 ε hε
  refine ⟨R, fun x hx hRx => ?_⟩
  rw [key x] at hRx ⊢
  exact hR x hx hRx

end

end Mixed.Bridge.RestOnShifts
