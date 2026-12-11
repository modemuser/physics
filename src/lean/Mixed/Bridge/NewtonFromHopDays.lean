import Mixed.Bridge.FarFormPaid
import Physics.Stack.DayShiftsAdd
import Mixed.Bridge.LazyFromHops
import TopDown.Statics.Green.GreenTail

/-!
# Newton's mass over distance from days of two halves: the far field on the lazy kernel

**Records:** CRY-210
**Shows:**
- `lazy_steady_from_days`: the counts `tauL = lam - (lam Q / 2) L`, `etaL = lam + (lam Q / 2) L` are `LazySteady` (ticks plus bits `2 lam` everywhere, the balance off matter, the source equation at the place `0`, the far level) for matter at the one place `0` whose share `k 0` obeys the one equation `hm`.
- `day_share`, `avgL_by_days`: the lazy walk's weight of the step `d` is the share of the 64 ordered pairs of halves of `rOne` whose difference is `emb d` (`FairHops.diff_law`, counted: `count = 64 wt d`), so the lazy mean is the mean over the days; `lazy_step_is_day_shift`: each lazy step is the difference of some two.
- `newton_far_potential`: the potential `U = Q * L` read off the counts satisfies `|x| * U x -> Q / pi` as `|x| -> infinity` (`GreenTail.lazy_tail`, `L = Gz`), where `|x|` is `GreenFunction.eucl x`.
- `unit_factor`: `cBCC = 2 cL` and `eucl (2 x) = 2 eucl x`. The eight-step constant `2 Q / pi` and the lazy `Q / pi` differ by the factor of two, and that is the unit of length: a lazy place `x` is the eight-step place `2 x`. It is not a different law.
- `schwarzschild_from_hop_days` (the last theorem): with matter at the one place `0`, `0 <= k < 1`, the potential is `Q * L`; `0 <= U < 2`; clock = `N(U)` and ruler = `L(U)` at every place; Stage 3's conditions S1 and S2 hold at every place with `0 < U < 2`; and far away `U * |x|` is within `eps` of `M = Q / pi`, with.
**Does not show:**
- E8 and the chosen four (nodes 2 to 5; `rOne`, `rI`, `rJ`, `rK` and `emb` of `HopAndDay`), through `DayShiftsAdd` and `FairHops`.
- A day as the difference of two halves of the place's root, each day drawn afresh and alike (fair) and apart from the others (independent): this is `day_share` and the lazy kernel of `LazyFromHops`, whose step is taken as the day (`LazyFromHops`, "put in"); independence and freshness are the definition of the lazy walk.
- The old balance of the two counts with matter's share at one place: `LazySteady`'s two laws, `hm` (`k 0` times the mean ticks at the source is `lam Q / 2`), matter at the one place `0` only (`hk`), `0 <= k < 1`.
- The level and the far store: the level `lam`, `0 < lam`; the counts' form `lam -+ (lam Q / 2) L`, with the far store as `L -> 0`, which is a theorem (`L_tendsto_zero`).
**Rests on:** none (mathematics only)
-/

namespace Mixed.Bridge.NewtonFromHopDays

open TopDown.Statics.Rule.Defs TopDown.Statics.Rule.PairBridgeFromWalkers TopDown.Statics.Rule.PairEvents TopDown.Statics.Rule.Schwarzschild TopDown.Statics.Green.GreenFunction TopDown.Statics.Bodies.NewtonPotential TopDown.Statics.Bodies.ExtendedMatter TopDown.Statics.Green.LazyWalk
  TopDown.Statics.Green.LazyWalkCarry Finset Filter Topology
open Mixed.Bridge.LazyFromHops (L L_eq_Gz L_balance L_tendsto_zero)

noncomputable section

/-! ## The counts from the lazy days -/

/-- The ticks that remain: the level less half the excess `lam Q L`. Put in (the form). -/
def tauL (lam Q : ℝ) (x : Z3) : ℝ := lam + (-(lam * Q / 2)) * L x

/-- The bits: the level plus half the excess `lam Q L`. Put in (the form). -/
def etaL (lam Q : ℝ) (x : Z3) : ℝ := lam + (lam * Q / 2) * L x

lemma sum_wt' : ∑ d ∈ lsteps, wt d = 1 := by
  unfold lsteps wt
  rw [← Finset.prod_univ_sum]
  have h : ∑ t ∈ ({-1, 0, 1} : Finset ℤ), w1 t = 1 := by
    simp [w1]; norm_num
  simp [h]

lemma avgL_affine (a b : ℝ) (f : Z3 → ℝ) (x : Z3) :
    avgL (fun y => a + b * f y) x = a + b * avgL f x := by
  unfold avgL
  have : ∑ d ∈ lsteps, wt d * (a + b * f (x + d)) =
      a * ∑ d ∈ lsteps, wt d + b * ∑ d ∈ lsteps, wt d * f (x + d) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun d _ => by ring)
  rw [this, sum_wt']
  ring

theorem budget_lazy (lam Q : ℝ) (x : Z3) : tauL lam Q x + etaL lam Q x = 2 * lam := by
  simp only [tauL, etaL]; ring

theorem excess_lazy (lam Q : ℝ) (x : Z3) : etaL lam Q x - tauL lam Q x = lam * Q * L x := by
  simp only [tauL, etaL]; ring

theorem avgL_tauL (lam Q : ℝ) (x : Z3) :
    avgL (tauL lam Q) x = lam + (-(lam * Q / 2)) * avgL L x := by
  unfold tauL; exact avgL_affine _ _ _ _

theorem avgL_etaL (lam Q : ℝ) (x : Z3) :
    avgL (etaL lam Q) x = lam + (lam * Q / 2) * avgL L x := by
  unfold etaL; exact avgL_affine _ _ _ _

variable {k : Z3 → ℝ} {lam : ℝ}

/-- **The counts from the lazy days are steady** (the old `LazySteady`), for matter at the one place
`0` whose share obeys the one equation `hm`. -/
theorem lazy_steady_from_days (Q : ℝ) (hk : ∀ x, x ≠ 0 → k x = 0)
    (hm : k 0 * (lam + (-(lam * Q / 2)) * avgL L 0) = lam * Q / 2) :
    LazySteady k lam (tauL lam Q) (etaL lam Q) := by
  refine ⟨fun x => ?_, fun x => ?_, ?_, ?_⟩
  · have hb := L_balance x
    rw [avgL_tauL]; unfold tauL
    by_cases hx : x = 0
    · subst hx
      simp only [ite_true] at hb
      have : avgL L 0 = L 0 - 1 := by linarith
      rw [this] at hm ⊢
      linear_combination hm
    · rw [hk x hx]
      simp only [hx, ite_false] at hb
      have : avgL L x = L x := by linarith
      rw [this]; ring
  · have hb := L_balance x
    rw [avgL_etaL, avgL_tauL]; unfold etaL
    by_cases hx : x = 0
    · subst hx
      simp only [ite_true] at hb
      have : avgL L 0 = L 0 - 1 := by linarith
      rw [this] at hm ⊢
      linear_combination (-1 : ℝ) * hm
    · rw [hk x hx]
      simp only [hx, ite_false] at hb
      have : avgL L x = L x := by linarith
      rw [this]; ring
  · have h := (tendsto_const_nhds (x := lam)).add (L_tendsto_zero.const_mul (-(lam * Q / 2)))
    rw [mul_zero, add_zero] at h
    exact h
  · have h := (tendsto_const_nhds (x := lam)).add (L_tendsto_zero.const_mul (lam * Q / 2))
    rw [mul_zero, add_zero] at h
    exact h

/-- The old source of the counts is `Q`, given matter's equation `hm`. -/
theorem srcL_eq_Q (hlam : lam ≠ 0) (Q : ℝ)
    (hm : k 0 * (lam + (-(lam * Q / 2)) * avgL L 0) = lam * Q / 2) :
    srcL k lam (tauL lam Q) 0 = Q := by
  unfold srcL
  rw [avgL_tauL, mul_assoc, hm]
  field_simp

/-- The potential of the counts is `Q * L`. -/
theorem potential_eq (hlam : lam ≠ 0) (Q : ℝ) (x : Z3) :
    potential lam (tauL lam Q) (etaL lam Q) x = Q * L x := by
  unfold potential
  rw [excess_lazy]
  field_simp

/-! ## The days' law is the lazy kernel's weights -/

/-- **A day's share is the lazy weight.** Of the 64 ordered pairs of halves of `rOne`, the number whose
difference is `emb d` is `64 * wt d`, for each lazy step `d`. -/
theorem day_share (d : Z3) (hd : d ∈ lsteps) :
    ((Physics.SpaceTime.FairHops.diffs.countP
        (fun δ => decide (δ = Physics.Tick.HopAndDay.emb (d 0, d 1, d 2))) : ℕ) : ℝ)
      = 64 * wt d := by
  have hmem := lsteps_mem_iff.1 hd
  have ht : (d 0, d 1, d 2) ∈ Physics.Stack.StepsFromNeighbours.triples := by
    rw [Physics.Stack.StepsFromNeighbours.mem_triples]
    have h0 := hmem 0
    have h1 := hmem 1
    have h2 := hmem 2
    simp only [Physics.Stack.StepsFromNeighbours.Cube1, Set.mem_setOf_eq]
    omega
  rw [Physics.SpaceTime.FairHops.diff_law _ ht]
  unfold wt
  rw [Fin.prod_univ_three]
  have key : ∀ t : ℤ, (t = -1 ∨ t = 0 ∨ t = 1) →
      ((Physics.SpaceTime.FairHops.wt t : ℕ) : ℝ) = 4 * w1 t := by
    intro t ht
    rcases ht with rfl | rfl | rfl <;> simp [Physics.SpaceTime.FairHops.wt, w1] <;> norm_num
  push_cast
  rw [key _ (hmem 0), key _ (hmem 1), key _ (hmem 2)]
  ring

/-- **The lazy mean is the mean over the days.** -/
theorem avgL_by_days (g : Z3 → ℝ) (x : Z3) :
    avgL g x = ∑ d ∈ lsteps,
      (((Physics.SpaceTime.FairHops.diffs.countP
        (fun δ => decide (δ = Physics.Tick.HopAndDay.emb (d 0, d 1, d 2))) : ℕ) : ℝ) / 64)
        * g (x + d) := by
  unfold avgL
  refine Finset.sum_congr rfl (fun d hd => ?_)
  rw [day_share d hd]
  ring

/-- **Each lazy step is a day's shift, and keeps `rOne`'s frame number.** -/
theorem lazy_step_is_day_shift (d : Z3) (hd : d ∈ lsteps) (n : ℤ) :
    ∃ p : Physics.Stack.DayShiftsAdd.Day,
      p.1 ∈ Physics.Stack.StepsFromNeighbours.nbrs Physics.Tick.HopAndDay.rOne ∧
      p.2 ∈ Physics.Stack.StepsFromNeighbours.nbrs Physics.Tick.HopAndDay.rOne ∧
      Physics.Stack.DayShiftsAdd.dayDiff p = Physics.Tick.HopAndDay.emb (d 0, d 1, d 2) ∧
      Physics.Stack.Nine.shiftBy (Physics.Tick.HopAndDay.emb (d 0, d 1, d 2))
        (Physics.Stack.Nine.ofPair Physics.Tick.HopAndDay.rOne n)
        = Physics.Stack.Nine.ofPair Physics.Tick.HopAndDay.rOne n := by
  have hmem := lsteps_mem_iff.1 hd
  have ht : (d 0, d 1, d 2) ∈ Physics.Stack.StepsFromNeighbours.triples := by
    rw [Physics.Stack.StepsFromNeighbours.mem_triples]
    have h0 := hmem 0
    have h1 := hmem 1
    have h2 := hmem 2
    simp only [Physics.Stack.StepsFromNeighbours.Cube1, Set.mem_setOf_eq]
    omega
  obtain ⟨p, h1, h2, h3⟩ := Physics.Stack.DayShiftsAdd.day_diff_reached _ ht
  refine ⟨p, h1, h2, h3, ?_⟩
  rw [← h3]
  exact Physics.Stack.DayShiftsAdd.frame_kept p ⟨h1, h2⟩ n

/-! ## The far form -/

/-- **The potential's far form: `|x| U -> Q / pi`.** -/
theorem newton_far_potential (hlam : lam ≠ 0) (Q : ℝ) :
    Tendsto (fun x => eucl x * potential lam (tauL lam Q) (etaL lam Q) x)
      (comap eucl atTop) (𝓝 (cL * Q)) := by
  have h := (TopDown.Statics.Green.GreenTail.lazy_tail).const_mul Q
  have e : Q * (1 / Real.pi) = cL * Q := by unfold cL; ring
  rw [e] at h
  refine h.congr (fun x => ?_)
  rw [potential_eq hlam Q x, L_eq_Gz]
  ring

/-- **The factor against the eight-step constant is the unit of length.** -/
theorem unit_factor : cBCC = 2 * cL ∧ ∀ x : Z3, eucl (dbl x) = 2 * eucl x :=
  ⟨cBCC_eq, eucl_dbl⟩

/-- **Newton's mass over distance, and Schwarzschild's far field, on the lazy kernel from days.**
Matter at the one place `0` with `0 <= k < 1` and the one equation `hm`, level `lam > 0`: the counts
`tauL`, `etaL` are `LazySteady`; the potential is `Q * L`; `0 <= U < 2`; the clock is `N(U)` and the
ruler `L(U)`; S1 and S2 hold wherever `0 < M` and `0 < U < 2`; far away `U * |x|` is within `eps` of
`M = cL * Q = Q / pi`, with the clock and ruler within `eps / |x|` of `N(M/|x|)`, `L(M/|x|)` and of
`1 - M/|x|`, `1 + M/|x|`. No eight steps and no far hypothesis are put in; `n0 > 0` is the old ruler
rule's unit of count. -/
theorem schwarzschild_from_hop_days (hlam : 0 < lam) (Q : ℝ)
    (hk : ∀ x, x ≠ 0 → k x = 0) (hk0 : ∀ x, 0 ≤ k x) (hk1 : ∀ x, k x < 1)
    (hm : k 0 * (lam + (-(lam * Q / 2)) * avgL L 0) = lam * Q / 2)
    {n₀ : ℝ} (hn₀ : 0 < n₀) :
    LazySteady k lam (tauL lam Q) (etaL lam Q) ∧
    (∀ x, potential lam (tauL lam Q) (etaL lam Q) x = Q * L x) ∧
    (∀ x, 0 ≤ potential lam (tauL lam Q) (etaL lam Q) x ∧
      potential lam (tauL lam Q) (etaL lam Q) x < 2) ∧
    (∀ x, clockAt (tauL lam Q) (etaL lam Q) x = Nr (potential lam (tauL lam Q) (etaL lam Q) x) ∧
      rulerAt n₀ (tauL lam Q) (etaL lam Q) x = Lr (potential lam (tauL lam Q) (etaL lam Q) x)) ∧
    (∀ x, 0 < cL * Q → 0 < potential lam (tauL lam Q) (etaL lam Q) x →
      potential lam (tauL lam Q) (etaL lam Q) x < 2 →
      S1 (cL * Q) Nr Lr (potential lam (tauL lam Q) (etaL lam Q) x) ∧
      S2 (cL * Q) Lr (potential lam (tauL lam Q) (etaL lam Q) x)) ∧
    (∀ ε > 0, ∃ R, ∀ x, R ≤ eucl x →
      |potential lam (tauL lam Q) (etaL lam Q) x * eucl x - cL * Q| ≤ ε ∧
      |clockAt (tauL lam Q) (etaL lam Q) x - Nr (cL * Q / eucl x)| ≤ ε / eucl x ∧
      |rulerAt n₀ (tauL lam Q) (etaL lam Q) x - Lr (cL * Q / eucl x)| ≤ ε / eucl x ∧
      |clockAt (tauL lam Q) (etaL lam Q) x - (1 - cL * Q / eucl x)| ≤ ε / eucl x ∧
      |rulerAt n₀ (tauL lam Q) (etaL lam Q) x - (1 + cL * Q / eucl x)| ≤ ε / eucl x) := by
  have hs := lazy_steady_from_days Q hk hm
  have hsrc := srcL_eq_Q hlam.ne' Q hm
  have hS := schwarzschild_lazy hs hlam (S := {0})
    (fun x hx => hk x (by simpa using hx)) hk0 hk1 hn₀ TopDown.Statics.Green.GreenFar.F_proved
  simp only at hS
  obtain ⟨-, -, hb, hcr, hS12, hfar⟩ := hS
  have hM : cL * ∑ s ∈ ({0} : Finset Z3), srcL k lam (tauL lam Q) s = cL * Q := by
    rw [Finset.sum_singleton, hsrc]
  rw [hM] at hS12 hfar
  exact ⟨hs, potential_eq hlam.ne' Q, hb, hcr, hS12, hfar⟩

end

end Mixed.Bridge.NewtonFromHopDays
