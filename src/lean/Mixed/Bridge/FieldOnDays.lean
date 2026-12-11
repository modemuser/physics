import Mixed.Bridge.DayHistories
import Mixed.Bridge.NewtonFromHopDays
import Physics.Stack.StepsFromNeighbours

/-!
# The far field from days, stated on E8's vectors: counts, the mean over the 64 pairs of halves, the form's length

**Records:** CRY-211
**Shows:**
- `dayMean_embZ`: for ANY count `f` on E8's vectors and any whole triple `x`, the mean over the 64 ordered pairs `(h, h')` of halves of `rOne` of `f (b + h - h')`, at `b = embZ x`, is the old lazy mean `avgL` of `f` pulled back along `embZ`.
- `pair_embZ`, `formLen_embZ`: the form's square on a day sum is `2 (x0^2 + x1^2 + x2^2)`, so its length is `sqrt 2` times the old distance `eucl x`. (`StepsFromNeighbours.pair_emb_emb`.)
- `cofinite_le_farFilter`: the far filter (`x` runs through whole triples, with the form's square on `embZ x` growing) is finer than the cofinite filter. A box argument: only finitely many triples have the form's square below a given number.
- `schwarzschild_on_days` (the last theorem): given counts `tau`, `eta` on E8's vectors and matter's share `k`, with the two laws on the day sums (below), the potential `(eta - tau) / lam` lies in `[0, 2)`; the clock `tau / eta` is `N(U)` and the ruler (Stage 6's node count over `n0`) is `L(U)` at every day sum; and far.
- `far_tendsto`: `sqrt(pair b b) * U b` tends to `M` along the far filter (the same, as a limit). **The constant, worked out.** The old lazy far form (`GreenTail.lazy_tail`, `schwarzschild_lazy`) reads `U * |x| -> cL * Q` with `cL = 1 / pi` and `|x| = eucl x`, the Euclidean length of the whole triple.
**Does not show:**
- E8's four and `rOne` (nodes 2 to 5): the halves `nbrs rOne`, and `emb`.
- A day as the difference of two halves of the place's root (a reading, CRY-186).
- Every history of days counted alike: `Mixed/DayHistories.histCount_eq` (File A of this box) makes "fair, independent, drawn afresh" a count of lists, `64 ^ n` of them, with no chance in it.
- Two counts `tau`, `eta` on the day sums, with the old balance (the two laws) and matter's share `k` at one place, `0 <= k < 1`, matter only at `b = 0`.
**Rests on:** none (mathematics only)
-/

namespace Mixed.Bridge.FieldOnDays

open TopDown.Statics.Rule.Defs TopDown.Statics.Rule.PairBridgeFromWalkers TopDown.Statics.Rule.PairEvents TopDown.Statics.Rule.Schwarzschild TopDown.Statics.Green.GreenFunction TopDown.Statics.Bodies.NewtonPotential TopDown.Statics.Green.LazyWalk TopDown.Statics.Green.LazyWalkCarry Finset
  Filter Topology
open Physics.Stack Physics.SpaceTime Physics.E8 Physics.Tick
open Physics.Stack.DayShiftsAdd (Day dayDiff)
open Physics.Tick.HopAndDay (rOne emb)
open Physics.Stack.StepsFromNeighbours (nbrs pair_emb_emb)
open Mixed.Bridge.DayHistories (embZ embZ_zero embZ_injective embZ_add dayPairs dayPairs_count
  dayPairs_in_range sum_group)

noncomputable section

/-! ## The objects, all on E8's vectors -/

/-- **The mean over the 64 days.** The mean over the 64 ordered pairs `(h, h')` of halves of `rOne` of
`f (b + h - h')`, for a count `f` on E8's lattice vectors. -/
def dayMean (f : (Fin 8 → ℤ) → ℝ) (b : Fin 8 → ℤ) : ℝ :=
  (1 / 64) * (dayPairs.map fun d => f (b + d.1 - d.2)).sum

/-- A day sum: a vector `embZ x` of E8's lattice for a whole triple `x` (the span of the day
differences). -/
def IsDaySum (b : Fin 8 → ℤ) : Prop := ∃ x : Z3, embZ x = b

/-- The form's own length: the square root of the pairing of `b` with itself. -/
def formLen (b : Fin 8 → ℤ) : ℝ := Real.sqrt ((Roof.pair b b : ℤ) : ℝ)

/-- The far filter on whole triples: `x` runs through them with the form's square on `embZ x`
growing. -/
def farFilter : Filter Z3 := Filter.comap (fun x : Z3 => Roof.pair (embZ x) (embZ x)) atTop

/-- The source at the place `0`, read from the counts through the clean mean:
`Q = 2 k(0) dayMean tau 0 / lam`. -/
def srcDay (k τ : (Fin 8 → ℤ) → ℝ) (lam : ℝ) : ℝ := 2 * k 0 * dayMean τ 0 / lam

/-- The mass in the form's length: `sqrt 2 * Q / pi`. -/
def massDay (k τ : (Fin 8 → ℤ) → ℝ) (lam : ℝ) : ℝ := Real.sqrt 2 * srcDay k τ lam / Real.pi

/-- The clock read off a day sum: ticks over bits (the old RULE). -/
def clockDay (τ η : (Fin 8 → ℤ) → ℝ) (b : Fin 8 → ℤ) : ℝ := τ b / η b

/-- The ruler read off a day sum: Stage 6's steady node count over `n₀` (the old RULE). -/
def rulerDay (n₀ : ℝ) (τ η : (Fin 8 → ℤ) → ℝ) (b : Fin 8 → ℤ) : ℝ :=
  nstar (1 / 6) ((1 / 4) / (6 * n₀)) (η b) (τ b + η b) / n₀

/-! ## The clean mean is the old lazy mean -/

/-- **The clean mean is the lazy mean.** For any count `f` on E8's vectors, the mean over the 64 pairs
of halves at `embZ x` is the old lazy mean of `f ∘ embZ` at `x`. Uses `day_share` (through
`dayPairs_count`). -/
theorem dayMean_embZ (f : (Fin 8 → ℤ) → ℝ) (x : Z3) :
    dayMean f (embZ x) = avgL (fun y => f (embZ y)) x := by
  have h1 : (dayPairs.map fun d : Day => f (embZ x + d.1 - d.2)) =
      dayPairs.map fun d : Day => f (embZ x + dayDiff d) := by
    refine List.map_congr_left (fun d _ => ?_)
    simp only [Physics.Stack.DayShiftsAdd.dayDiff, add_sub_assoc]
  have hs := sum_group dayDiff (fun a => f (embZ x + a)) dayPairs dayPairs_in_range
  unfold dayMean
  rw [h1, hs, Finset.mul_sum]
  unfold avgL
  refine Finset.sum_congr rfl (fun d hd => ?_)
  beta_reduce
  rw [dayPairs_count d hd, embZ_add]
  ring

/-! ## The form's length -/

theorem pair_embZ (x : Z3) :
    Roof.pair (embZ x) (embZ x) = 2 * ((x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2) := by
  unfold embZ
  exact pair_emb_emb (x 0, x 1, x 2)

/-- **The form's length of a day sum is `sqrt 2` times the old distance.** -/
theorem formLen_embZ (x : Z3) : formLen (embZ x) = Real.sqrt 2 * eucl x := by
  unfold formLen eucl
  rw [pair_embZ, Fin.sum_univ_three]
  push_cast
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]

/-! ## The far filter is finer than the cofinite filter -/

theorem tendsto_pairLen :
    Tendsto (fun x : Z3 => Roof.pair (embZ x) (embZ x)) cofinite atTop := by
  rw [Filter.tendsto_atTop]
  intro B
  rw [Filter.eventually_cofinite]
  refine Set.Finite.subset
    (Set.Finite.pi (t := fun _ : Fin 3 => Set.Icc (-B) B) (fun _ => Set.finite_Icc _ _)) ?_
  intro x hx
  simp only [Set.mem_setOf_eq, not_le, pair_embZ] at hx
  simp only [Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies]
  have key : ∀ a b c : ℤ, 2 * (a ^ 2 + b ^ 2 + c ^ 2) < B → -B ≤ a ∧ a ≤ B := by
    intro a b c h
    have h1 := Int.le_self_sq a
    have h2 := Int.le_self_sq (-a)
    have h3 : (-a) ^ 2 = a ^ 2 := neg_sq a
    have h4 := sq_nonneg a
    have h5 := sq_nonneg b
    have h6 := sq_nonneg c
    constructor <;> linarith
  intro i
  fin_cases i
  · exact key (x 0) (x 1) (x 2) hx
  · exact key (x 1) (x 0) (x 2) (by linarith)
  · exact key (x 2) (x 0) (x 1) (by linarith)

theorem cofinite_le_farFilter : (cofinite : Filter Z3) ≤ farFilter := by
  unfold farFilter
  rw [← Filter.tendsto_iff_comap]
  exact tendsto_pairLen

/-! ## The last theorem -/

/-- **Schwarzschild's far form from counts on E8's vectors.** Hypotheses only on the clean side:
counts `τ`, `η` on E8's lattice vectors and a share `k`, `0 ≤ k < 1`, matter only at `b = 0`; at every
day sum `τ b = (1 − k b) dayMean τ b` and `η b = dayMean η b + k b dayMean τ b`; `τ` and `η` tend to
the level `lam > 0` as the form's square grows; `n₀ > 0` is the ruler's unit of count. Conclusion: the
potential `(η − τ)/lam` is in `[0, 2)`; clock `τ/η = N(U)`, ruler `= L(U)`; and with `r = sqrt (pair b b)`
and `M = sqrt 2 * Q / π`, `Q = 2 k(0) dayMean τ 0 / lam`: `r U` is within `ε` of `M`, clock and ruler
within `ε / r` of `N(M/r)`, `L(M/r)`, `1 − M/r`, `1 + M/r`, for every `ε > 0` beyond some `R`. -/
theorem schwarzschild_on_days
    {k τ η : (Fin 8 → ℤ) → ℝ} {lam n₀ : ℝ} (hlam : 0 < lam) (hn₀ : 0 < n₀)
    (hk : ∀ b, IsDaySum b → b ≠ 0 → k b = 0)
    (hk0 : ∀ b, IsDaySum b → 0 ≤ k b) (hk1 : ∀ b, IsDaySum b → k b < 1)
    (hτ : ∀ b, IsDaySum b → τ b = (1 - k b) * dayMean τ b)
    (hη : ∀ b, IsDaySum b → η b = dayMean η b + k b * dayMean τ b)
    (hfτ : Tendsto (fun x : Z3 => τ (embZ x)) farFilter (𝓝 lam))
    (hfη : Tendsto (fun x : Z3 => η (embZ x)) farFilter (𝓝 lam)) :
    (∀ b, IsDaySum b → 0 ≤ potential lam τ η b ∧ potential lam τ η b < 2) ∧
    (∀ b, IsDaySum b → clockDay τ η b = Nr (potential lam τ η b) ∧
      rulerDay n₀ τ η b = Lr (potential lam τ η b)) ∧
    (∀ ε > 0, ∃ R : ℝ, ∀ x : Z3, R ≤ formLen (embZ x) →
      |potential lam τ η (embZ x) * formLen (embZ x) - massDay k τ lam| ≤ ε ∧
      |clockDay τ η (embZ x) - Nr (massDay k τ lam / formLen (embZ x))| ≤ ε / formLen (embZ x) ∧
      |rulerDay n₀ τ η (embZ x) - Lr (massDay k τ lam / formLen (embZ x))| ≤ ε / formLen (embZ x) ∧
      |clockDay τ η (embZ x) - (1 - massDay k τ lam / formLen (embZ x))| ≤ ε / formLen (embZ x) ∧
      |rulerDay n₀ τ η (embZ x) - (1 + massDay k τ lam / formLen (embZ x))| ≤ ε / formLen (embZ x)) := by
  -- pull the counts back along `embZ`: the old lazy steady state
  have hs : LazySteady (fun x => k (embZ x)) lam (fun x => τ (embZ x)) (fun x => η (embZ x)) := by
    refine ⟨fun x => ?_, fun x => ?_, ?_, ?_⟩
    · have h1 := hτ (embZ x) ⟨x, rfl⟩
      rw [dayMean_embZ] at h1
      exact h1
    · have h1 := hη (embZ x) ⟨x, rfl⟩
      rw [dayMean_embZ, dayMean_embZ] at h1
      exact h1
    · exact hfτ.mono_left cofinite_le_farFilter
    · exact hfη.mono_left cofinite_le_farFilter
  have hk' : ∀ x, x ∉ ({0} : Finset Z3) → k (embZ x) = 0 := by
    intro x hx
    have hx0 : x ≠ 0 := by simpa using hx
    exact hk (embZ x) ⟨x, rfl⟩ (fun h => hx0 (embZ_injective (h.trans embZ_zero.symm)))
  have hS := schwarzschild_lazy hs hlam (S := {0}) hk' (fun x => hk0 _ ⟨x, rfl⟩)
    (fun x => hk1 _ ⟨x, rfl⟩) hn₀ TopDown.Statics.Green.GreenFar.F_proved
  simp only at hS
  obtain ⟨-, -, hb, hcr, -, hfar⟩ := hS
  have hsrc : srcL (fun x => k (embZ x)) lam (fun x => τ (embZ x)) 0 = srcDay k τ lam := by
    have h0 := dayMean_embZ τ 0
    rw [embZ_zero] at h0
    unfold srcL srcDay
    beta_reduce
    rw [embZ_zero, ← h0]
  rw [Finset.sum_singleton, hsrc] at hfar
  have hMeq : massDay k τ lam = Real.sqrt 2 * (cL * srcDay k τ lam) := by
    unfold massDay cL; ring
  refine ⟨?_, ?_, ?_⟩
  · rintro b ⟨x, rfl⟩
    exact hb x
  · rintro b ⟨x, rfl⟩
    exact hcr x
  · intro ε hε
    have hsq : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
    obtain ⟨R, hR⟩ := hfar (ε / Real.sqrt 2) (div_pos hε hsq)
    refine ⟨Real.sqrt 2 * max R 1, fun x hx => ?_⟩
    have hl := formLen_embZ x
    have he1 : max R 1 ≤ eucl x := by
      rw [hl] at hx
      exact le_of_mul_le_mul_left hx hsq
    have he0 : 0 < eucl x := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) he1)
    obtain ⟨h1, h2, h3, h4, h5⟩ := hR x (le_trans (le_max_left _ _) he1)
    have hsq' : Real.sqrt 2 ≠ 0 := hsq.ne'
    have he0' : eucl x ≠ 0 := he0.ne'
    have hq : Real.sqrt 2 * (cL * srcDay k τ lam) / (Real.sqrt 2 * eucl x) =
        cL * srcDay k τ lam / eucl x := by
      field_simp
    have hε' : ε / (Real.sqrt 2 * eucl x) = ε / Real.sqrt 2 / eucl x := by
      rw [div_div]
    rw [hl, hMeq, hq, hε']
    refine ⟨?_, h2, h3, h4, h5⟩
    have hU : potential lam τ η (embZ x) =
        potential lam (fun x => τ (embZ x)) (fun x => η (embZ x)) x := rfl
    rw [hU]
    have e : potential lam (fun x => τ (embZ x)) (fun x => η (embZ x)) x * (Real.sqrt 2 * eucl x) -
          Real.sqrt 2 * (cL * srcDay k τ lam) =
        Real.sqrt 2 * (potential lam (fun x => τ (embZ x)) (fun x => η (embZ x)) x * eucl x -
          cL * srcDay k τ lam) := by ring
    rw [e, abs_mul, abs_of_pos hsq]
    calc Real.sqrt 2 * |potential lam (fun x => τ (embZ x)) (fun x => η (embZ x)) x * eucl x -
            cL * srcDay k τ lam|
        ≤ Real.sqrt 2 * (ε / Real.sqrt 2) := mul_le_mul_of_nonneg_left h1 hsq.le
      _ = ε := by field_simp

/-- **The same, as a limit.** `sqrt (pair b b) * U b` tends to `sqrt 2 * Q / π` along the far filter of
whole triples, ordered by the form's length. -/
theorem far_tendsto
    {k τ η : (Fin 8 → ℤ) → ℝ} {lam n₀ : ℝ} (hlam : 0 < lam) (hn₀ : 0 < n₀)
    (hk : ∀ b, IsDaySum b → b ≠ 0 → k b = 0)
    (hk0 : ∀ b, IsDaySum b → 0 ≤ k b) (hk1 : ∀ b, IsDaySum b → k b < 1)
    (hτ : ∀ b, IsDaySum b → τ b = (1 - k b) * dayMean τ b)
    (hη : ∀ b, IsDaySum b → η b = dayMean η b + k b * dayMean τ b)
    (hfτ : Tendsto (fun x : Z3 => τ (embZ x)) farFilter (𝓝 lam))
    (hfη : Tendsto (fun x : Z3 => η (embZ x)) farFilter (𝓝 lam)) :
    Tendsto (fun x : Z3 => formLen (embZ x) * potential lam τ η (embZ x))
      (Filter.comap (fun x : Z3 => formLen (embZ x)) atTop) (𝓝 (massDay k τ lam)) := by
  obtain ⟨-, -, h⟩ := schwarzschild_on_days (n₀ := n₀) hlam hn₀ hk hk0 hk1 hτ hη hfτ hfη
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨R, hR⟩ := h (ε / 2) (half_pos hε)
  rw [Filter.eventually_comap]
  filter_upwards [Filter.eventually_ge_atTop R] with r hr x hx
  have h1 := (hR x (by rw [hx]; exact hr)).1
  rw [Real.dist_eq, mul_comm]
  linarith

end

end Mixed.Bridge.FieldOnDays
