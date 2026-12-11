import TopDown.Horizon.ReplayByQuarterTurn

/-!
# A quarter turn on a region only: what stays far enough inside is replayed exactly (WAL-188) (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** WAL-188
**Shows:**
- **Shown (any finite net; `src (rev l) = dst l`, `rev (rev l) = l`, `q x` the number of links that reach `x`; `θ` any real field; `Ω` any set of places).**
- `step_congr_turn`, `step_congr_state`: the amount on `l` after a tick reads the turn only at `src l`, and the amounts only on the links that reach `src l` (`rev l` is one of them).
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Horizon.RegionReplay

set_option linter.unusedSectionVars false

open Complex TopDown.Horizon.MirrorFourLinks TopDown.Horizon.MirrorIsTimeBackward TopDown.Horizon.ReplayByQuarterTurn

section Net

variable {P L : Type*} [Fintype L] [DecidableEq L] [DecidableEq P] (src dst : L → P) (rev : L → L)

/-- One tick reads the turn only at the place the link leaves. -/
theorem step_congr_turn (q θ θ' : P → ℝ) (ψ : L → ℂ) (l : L) (h : θ (src l) = θ' (src l)) :
    step src dst rev q θ ψ l = step src dst rev q θ' ψ l := by
  simp [step, h]

/-- One tick reads the amounts only on the links that reach the place the link leaves. -/
theorem step_congr_state (hrev : ∀ l, dst (rev l) = src l) (q θ : P → ℝ) (ψ ψ' : L → ℂ) (l : L)
    (h : ∀ m, dst m = src l → ψ m = ψ' m) :
    step src dst rev q θ ψ l = step src dst rev q θ ψ' l := by
  have ha : arrive dst ψ (src l) = arrive dst ψ' (src l) := by
    unfold arrive
    exact Finset.sum_congr rfl (fun m hm => h m (Finset.mem_filter.1 hm).2)
  have hr := h (rev l) (hrev l)
  simp only [step, ha, hr]

variable (Ω : P → Prop)

/-- If nothing is on links reaching outside places, nothing leaves an outside place. -/
theorem step_zero_out (hrev : ∀ l, dst (rev l) = src l) (q θ : P → ℝ) (ψ : L → ℂ)
    (hψ : ∀ m, ¬ Ω (dst m) → ψ m = 0) (l : L) (hl : ¬ Ω (src l)) :
    step src dst rev q θ ψ l = 0 := by
  have ha : arrive dst ψ (src l) = 0 := by
    unfold arrive
    refine Finset.sum_eq_zero (fun m hm => hψ m ?_)
    rw [(Finset.mem_filter.1 hm).2]; exact hl
  have hr : ψ (rev l) = 0 := hψ _ (by rw [hrev]; exact hl)
  simp [step, ha, hr]

/-- **Two fields that agree on `Ω` give the same tick on a state that is `0` on links reaching
outside places.** -/
theorem step_eq_on_support (hrev : ∀ l, dst (rev l) = src l) (q θ θ' : P → ℝ) (ψ : L → ℂ)
    (hθ : ∀ x, Ω x → θ x = θ' x) (hψ : ∀ m, ¬ Ω (dst m) → ψ m = 0) :
    step src dst rev q θ ψ = step src dst rev q θ' ψ := by
  funext l
  by_cases h : Ω (src l)
  · exact step_congr_turn src dst rev q θ θ' ψ l (hθ _ h)
  · rw [step_zero_out src dst rev Ω hrev q θ ψ hψ l h,
      step_zero_out src dst rev Ω hrev q θ' ψ hψ l h]

variable [DecidablePred Ω]

/-- The quarter turn on `Ω`, the plain field outside. -/
noncomputable def regionQ (θ : P → ℝ) (x : P) : ℝ := if Ω x then Real.pi / 2 else θ x

/-- The mirrored turn on `Ω`, the plain field outside. -/
noncomputable def regionM (θ : P → ℝ) (x : P) : ℝ := if Ω x then -θ x else θ x

variable (hsr : ∀ l, src (rev l) = dst l) (hinv : ∀ l, rev (rev l) = l)
  (q : P → ℝ) (hq : ∀ x, q x = nIn dst x)

theorem hrev_of (hsr : ∀ l, src (rev l) = dst l) (hinv : ∀ l, rev (rev l) = l) :
    ∀ l, dst (rev l) = src l := by
  intro l
  have := hsr (rev l)
  rw [hinv] at this
  exact this.symm

include hsr hinv hq

/-- Plain states: if `A_s` is `0` on links arriving outside `Ω` for `s ≤ T`, then `A_{s+1}` is `0`
on links leaving outside places (for `s + 1 ≤ T`). -/
theorem plain_leaving_zero (θ : P → ℝ) (T : ℕ) (ψ : L → ℂ)
    (hA : ∀ s ≤ T, ∀ m, ¬ Ω (dst m) → (step src dst rev q θ)^[s] ψ m = 0)
    (s : ℕ) (hs : s + 1 ≤ T) (l : L) (hl : ¬ Ω (src l)) :
    (step src dst rev q θ)^[s + 1] ψ l = 0 := by
  rw [Function.iterate_succ_apply']
  exact step_zero_out src dst rev Ω (hrev_of src dst rev hsr hinv) q θ _ (hA s (by omega)) l hl

/-- The region's mirrored ticks may be replaced by the uniform ones along the way. -/
theorem region_iter_eq (θ : P → ℝ) (T : ℕ) (ψ : L → ℂ)
    (hA : ∀ s ≤ T, ∀ m, ¬ Ω (dst m) → (step src dst rev q θ)^[s] ψ m = 0) :
    ∀ t ≤ T,
      (step src dst rev q (regionM Ω θ))^[t]
          (step src dst rev q (fun _ => Real.pi / 2) ((step src dst rev q θ)^[T] ψ)) =
        (step src dst rev q (fun y => -θ y))^[t]
          (step src dst rev q (fun _ => Real.pi / 2) ((step src dst rev q θ)^[T] ψ)) := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro ht
    have hrev := hrev_of src dst rev hsr hinv
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega)]
    apply step_eq_on_support src dst rev Ω hrev
    · intro x hx; simp [regionM, hx]
    · intro m hm
      rw [halfway_quarter src dst rev hsr hinv q hq θ T t (by omega) ψ]
      have : (step src dst rev q θ)^[T - t] ψ (rev m) = 0 := by
        obtain ⟨s, hs⟩ : ∃ s, T - t = s + 1 := ⟨T - t - 1, by omega⟩
        rw [hs]
        exact plain_leaving_zero src dst rev Ω hsr hinv q hq θ T ψ hA s (by omega) (rev m)
          (by rw [hsr]; exact hm)
      simp [R, this]

/-- **Half way.** Under the hypothesis, after the region's quarter tick and `t ≤ T` region-mirrored
ticks the state is `−i·R` of the plain state at tick `T − t`. -/
theorem region_halfway (θ : P → ℝ) (T : ℕ) (ψ : L → ℂ)
    (hA : ∀ s ≤ T, ∀ m, ¬ Ω (dst m) → (step src dst rev q θ)^[s] ψ m = 0) (t : ℕ) (ht : t ≤ T) :
    (step src dst rev q (regionM Ω θ))^[t]
        (step src dst rev q (regionQ Ω θ) ((step src dst rev q θ)^[T] ψ)) =
      fun l => (-I) * R rev ((step src dst rev q θ)^[T - t] ψ) l := by
  have hrev := hrev_of src dst rev hsr hinv
  have h0 : step src dst rev q (regionQ Ω θ) ((step src dst rev q θ)^[T] ψ) =
      step src dst rev q (fun _ => Real.pi / 2) ((step src dst rev q θ)^[T] ψ) :=
    step_eq_on_support src dst rev Ω hrev q _ _ _ (fun x hx => by simp [regionQ, hx]) (hA T le_rfl)
  rw [h0, region_iter_eq src dst rev Ω hsr hinv q hq θ T ψ hA t ht,
    halfway_quarter src dst rev hsr hinv q hq θ T t ht ψ]

/-- **The region replay.** Plain `T` ticks, one tick with `π/2` on `Ω` and `θ` outside, `T` ticks
with `−θ` on `Ω` and `θ` outside: `−i·R` of the start, if the plain state at every tick `s ≤ T` is
`0` on every link arriving at a place outside `Ω`. -/
theorem region_replay (θ : P → ℝ) (T : ℕ) (ψ : L → ℂ)
    (hA : ∀ s ≤ T, ∀ m, ¬ Ω (dst m) → (step src dst rev q θ)^[s] ψ m = 0) :
    (step src dst rev q (regionM Ω θ))^[T]
        (step src dst rev q (regionQ Ω θ) ((step src dst rev q θ)^[T] ψ)) =
      fun l => (-I) * R rev ψ l := by
  rw [region_halfway src dst rev Ω hsr hinv q hq θ T ψ hA T le_rfl]
  simp

/-! ### The light cone: a checkable sufficient condition -/

/-- Places within `k` links of a place outside `Ω`: outside itself, or a link leaves it to a place
within `k − 1`. -/
def Near : ℕ → P → Prop
  | 0, x => ¬ Ω x
  | k + 1, x => Near k x ∨ ∃ l, src l = x ∧ Near k (dst l)

omit hsr hinv hq in
theorem Near_succ_le {k : ℕ} {x : P} (h : Near src dst Ω k x) : Near src dst Ω (k + 1) x :=
  Or.inl h

omit hsr hinv hq in
theorem Near_mono {k n : ℕ} (hk : k ≤ n) {x : P} (h : Near src dst Ω k x) : Near src dst Ω n x := by
  induction n, hk using Nat.le_induction with
  | base => exact h
  | succ n _ ih => exact Near_succ_le src dst Ω ih

/-- **Light cone.** If the start is `0` on every link arriving at a place within `T` links of an
outside place, then the hypothesis of `region_replay` holds. -/
theorem region_replay_of_dist (θ : P → ℝ) (T : ℕ) (ψ : L → ℂ)
    (h0 : ∀ m, Near src dst Ω T (dst m) → ψ m = 0) :
    ∀ s ≤ T, ∀ m, ¬ Ω (dst m) → (step src dst rev q θ)^[s] ψ m = 0 := by
  have hrev := hrev_of src dst rev hsr hinv
  have key : ∀ s ≤ T, ∀ m, Near src dst Ω (T - s) (dst m) →
      (step src dst rev q θ)^[s] ψ m = 0 := by
    intro s
    induction s with
    | zero => intro _ m hm; simpa using h0 m (by simpa using hm)
    | succ s ih =>
      intro hs l hl
      rw [Function.iterate_succ_apply']
      have h1 : step src dst rev q θ ((step src dst rev q θ)^[s] ψ) l =
          step src dst rev q θ (fun _ => 0) l := by
        apply step_congr_state src dst rev hrev
        intro m hm
        apply ih (by omega)
        have hT : T - s = (T - (s + 1)) + 1 := by omega
        rw [hT, hm]
        exact Or.inr ⟨l, rfl, hl⟩
      rw [h1]
      simp [step, arrive]
  intro s hs m hm
  exact key s hs m (Near_mono src dst Ω (Nat.zero_le _) hm)

/-! ### What the region's quarter tick does not do -/

omit hsr hinv hq in
/-- **No whole-net replay with a region field.** If a place `x` is outside `Ω`, a link `l` leaves
it and `cos θ x ≠ 0`, then the region's quarter tick (`T = 0`) is not `−i·R`: the start that is
`1` on `rev l` and `0` elsewhere gives `l` the amount `2cos θx/q x − e^{iθx}`, whose imaginary part
`−sin θ x` is not `−1`. -/
theorem region_not_replay (hrev : ∀ l, dst (rev l) = src l) (θ : P → ℝ) (l : L)
    (hl : ¬ Ω (src l)) (hc : Real.cos (θ (src l)) ≠ 0) :
    ¬ (∀ ψ : L → ℂ, step src dst rev q (regionQ Ω θ) ψ = fun l => (-I) * R rev ψ l) := by
  intro h
  let ψ : L → ℂ := fun m => if m = rev l then 1 else 0
  have h1 := congrFun (h ψ) l
  have hm : rev l ∈ Finset.univ.filter (fun m => dst m = src l) := by simp [hrev]
  have ha : arrive dst ψ (src l) = 1 := by
    unfold arrive
    simp only [ψ]
    rw [Finset.sum_ite_eq']
    simp [hm]
  have hψ : ψ (rev l) = 1 := by simp [ψ]
  simp only [step, regionQ, hl, ite_false, ha, hψ, R, mul_one] at h1
  have h2 := congrArg Complex.im h1
  simp [Complex.exp_ofReal_mul_I_im] at h2
  apply hc
  have : Real.sin (θ (src l)) = 1 := by linarith
  have h3 := Real.sin_sq_add_cos_sq (θ (src l))
  rw [this] at h3
  nlinarith

end Net

/-! ### Two plain ticks are not `c·R` -/

section Sq

variable {P L : Type*} [Fintype L] [DecidableEq L] [DecidableEq P] (src dst : L → P) (rev : L → L)
  (hsr : ∀ l, src (rev l) = dst l) (hinv : ∀ l, rev (rev l) = l)
  (hne : ∀ l, src l ≠ dst l)
include hsr hinv hne

/-- **Two plain ticks put nothing back on the reversed link of a one-link start.** On a net with
no link from a place to itself, for the start that is `1` on `m` and `0` elsewhere, after two
ticks of any field the amount on `rev m` is `0`. -/
theorem step_sq_rev_zero (q θ : P → ℝ) (m : L) :
    (step src dst rev q θ)^[2] (fun l => if l = m then (1 : ℂ) else 0) (rev m) = 0 := by
  have hrev := hrev_of src dst rev hsr hinv
  -- the amount after one tick on a link `l`
  have h1 : ∀ l, step src dst rev q θ (fun l => if l = m then (1 : ℂ) else 0) l =
      (if dst m = src l then ((2 * Real.cos (θ (src l)) / q (src l) : ℝ) : ℂ) else 0) -
      (if rev l = m then exp ((θ (src l) : ℂ) * I) else 0) := by
    intro l
    have ha : arrive dst (fun l => if l = m then (1 : ℂ) else 0) (src l) =
        if dst m = src l then 1 else 0 := by
      unfold arrive
      rw [Finset.sum_ite_eq']
      simp [Finset.mem_filter]
    simp only [step, ha]
    by_cases h : dst m = src l <;> by_cases h' : rev l = m <;> simp [h, h']
  have e1 : ∀ l, dst l = dst m → step src dst rev q θ
      (fun l => if l = m then (1 : ℂ) else 0) l = 0 := by
    intro l hl
    rw [h1 l]
    have a : ¬ dst m = src l := by rw [← hl]; exact fun h => hne l h.symm
    have b : ¬ rev l = m := by
      intro h; apply hne m
      have := hsr l
      rw [h] at this
      rw [this, hl]
    simp [a, b]
  have e2 : step src dst rev q θ (fun l => if l = m then (1 : ℂ) else 0) m = 0 := by
    rw [h1 m]
    have a : ¬ dst m = src m := fun h => hne m h.symm
    have b : ¬ rev m = m := by
      intro h; apply hne m
      have := hsr m
      rw [h] at this
      exact this
    simp [a, b]
  rw [Function.iterate_succ_apply', Function.iterate_one]
  have ha : arrive dst (step src dst rev q θ (fun l => if l = m then (1 : ℂ) else 0)) (src (rev m))
      = 0 := by
    unfold arrive
    refine Finset.sum_eq_zero (fun l hl => e1 l ?_)
    rw [(Finset.mem_filter.1 hl).2, hsr]
  generalize hX : step src dst rev q θ (fun l => if l = m then (1 : ℂ) else 0) = X at ha e2
  have hs : step src dst rev q θ X (rev m) =
      ((2 * Real.cos (θ (src (rev m))) / q (src (rev m)) : ℝ) : ℂ) * arrive dst X (src (rev m)) -
        exp ((θ (src (rev m)) : ℂ) * I) * X (rev (rev m)) := rfl
  rw [hs, ha, hinv, e2]
  simp

/-- **Two plain ticks are never `c·R`, `c ≠ 0`** (any field of turns, any net without a link from a
place to itself, which has a link `m`). -/
theorem not_two_ticks_const_R (q θ : P → ℝ) (m : L) :
    ¬ ∃ c : ℂ, c ≠ 0 ∧ ∀ ψ : L → ℂ,
      (step src dst rev q θ)^[2] ψ = fun l => c * R rev ψ l := by
  rintro ⟨c, hc, h⟩
  have h1 := congrFun (h (fun l => if l = m then (1 : ℂ) else 0)) (rev m)
  rw [step_sq_rev_zero src dst rev hsr hinv hne q θ m] at h1
  simp [R, hinv] at h1
  exact hc h1.symm

end Sq

end TopDown.Horizon.RegionReplay
