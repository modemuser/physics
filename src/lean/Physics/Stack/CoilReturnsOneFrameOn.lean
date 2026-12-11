import Mathlib
import Physics.Stack.TurnHoldsOneHop

/-!
# Each root's coil returns one frame on

**Records:** CRY-835
**Shows:**
- `Wf_iter_thirty`, `ringLen_least_return`: for EVERY `α : Fin 8 → ℤ`, `1 ≤ ringLen α ≤ 30` and `ringLen α` is the least `k ≥ 1` with `(Wf^[k]) α = α` (and equivalently `(Winv^[k]) α = α`, `wOf (turn9c^[k] (ofPair α n)) = α`, `wOf (turnBack^[k] (ofPair α n)) = α`).
- `frameOf_turn9c_iter_add`, `turn9c_iter_ofPair`, `turn9c_iter_return_mul`: `turn9c^[k]` shifts frames linearly/translation-invariantly in `n`, and when `(Wf^[r]) α = α`, repeating `r` turns `j` times shifts the frame by `j` times the `r`-turn shift.
- `coil_returns_one_frame_on`: collecting theorem for all `α ∈ rl` with `pairD Tvec α ≠ 0`.
- `coil_at_rest_stays_in_frame`: companion for the 28 roots at rest (`pairD Tvec α = 0`), showing `ringLen α ∈ {2, 3, 5}` is the least return and leaves the frame number unchanged.
- `coil_step_distribution`: exact finite counts over `rl` (`182` roots advance by `±1` frame on return, `30` by `±2` when `|f| = 4`, `28` stay at `0`, and the `30` roots with `f = 1` have `ringLen α = 30` and advance by `1`).
**Does not show:**
- That a turn is a physical tick or that a frame is a physical rendering ("a day is rendered into a frame" remains our picture).
- Why the out-from-the-hub order is selected over the other 255 join orientations of the nine mirrors. No external assumptions (unconditional theorems on `TurnHoldsOneHop` and `E8Storeys`).
**Rests on:** none (mathematics only)
-/

namespace Physics.Stack.CoilReturnsOneFrameOn

open Matrix Physics.E8.Storeys
open Physics.Stack.Nine (ofPair wOf frameOf ext9 ofPair_wOf ofPair_inj wOf_ofPair frameOf_ofPair)
open Physics.Tick.ThreeSixtyFours (V pairD)
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Tick.DayOutFromHub (turn9c turnC)
open Physics.Tick.DayClosedForm (Tvec)
open Physics.Stack.TurnHoldsOneHop

/-! ## 1. `ringLen α` as the least return period under `Wf`, `Winv`, `turn9c`, and `turnBack` -/

theorem wl_eq_Wf (α : V) : wl α = Wf α := by
  rw [wl, Wf_eq]

theorem wl_iter_eq_Wf (k : ℕ) (α : V) : (wl^[k]) α = (Wf^[k]) α := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, wl_eq_Wf]

theorem wl_iter_eq_pow (k : ℕ) (α : V) : (wl^[k]) α = (Wm ^ k) *ᵥ α := by
  induction k with
  | zero => simp [Matrix.one_mulVec]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, wl, Matrix.mulVec_mulVec, ← pow_succ']

/-- Thirty turns of `Wf` return every E8 vector to itself. -/
theorem Wf_iter_thirty (α : V) : (Wf^[30]) α = α := by
  rw [← wl_iter_eq_Wf, wl_iter_eq_pow, thirty_returns, Matrix.one_mulVec]

/-- `Wf^[k]` and `Winv^[k]` are inverse maps for every `k : ℕ`. -/
theorem Winv_iter_Wf_iter (k : ℕ) (α : V) : (Winv^[k]) ((Wf^[k]) α) = α := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply', (winv_wl _).1, ih]

theorem Wf_iter_Winv_iter (k : ℕ) (α : V) : (Wf^[k]) ((Winv^[k]) α) = α := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply', (winv_wl _).2, ih]

theorem Winv_iter_eq_iff (k : ℕ) (α : V) : (Winv^[k]) α = α ↔ (Wf^[k]) α = α := by
  constructor
  · intro h
    have h1 := congrArg (Wf^[k]) h
    rw [Wf_iter_Winv_iter] at h1
    exact h1.symm
  · intro h
    have h1 := congrArg (Winv^[k]) h
    rw [Winv_iter_Wf_iter] at h1
    exact h1.symm

/-- The E8 part of `k` turns under `turnBack` is `Winv^[k]`. -/
theorem wOf_turnBack_iter (k : ℕ) (α : V) (n : ℤ) :
    wOf (turnBack^[k] (ofPair α n)) = (Winv^[k]) α := by
  induction k generalizing α n with
  | zero => simp [wOf_ofPair]
  | succ k ih =>
    rw [Function.iterate_succ_apply, turnBack_on_pair, ih]
    rw [Function.iterate_succ_apply]

/-- For every `α : V`, `ringLen α` satisfies `1 ≤ ringLen α ≤ 30` and is the least `k ≥ 1`
such that `(Wf^[k]) α = α` (and equivalently `(Winv^[k]) α = α`, `wOf (turn9c^[k] (ofPair α n)) = α`,
or `wOf (turnBack^[k] (ofPair α n)) = α`). -/
theorem ringLen_least_return (α : V) :
    1 ≤ ringLen α ∧ ringLen α ≤ 30 ∧
    (Wf^[ringLen α]) α = α ∧
    (∀ k : ℕ, 1 ≤ k → k < ringLen α → (Wf^[k]) α ≠ α) ∧
    (∀ (k : ℕ) (n : ℤ),
      ((Winv^[k]) α = α ↔ (Wf^[k]) α = α) ∧
      (wOf (turn9c^[k] (ofPair α n)) = α ↔ (Wf^[k]) α = α) ∧
      (wOf (turnBack^[k] (ofPair α n)) = α ↔ (Wf^[k]) α = α)) := by
  let L : List V := List.iterate wl (wl α) 30
  let p : V → Bool := fun w => decide (w = α)
  have hlen : L.length = 30 := by simp [L]
  have hget : ∀ i : ℕ, ∀ hi : i < 30, L[i]'(hlen ▸ hi) = (Wf^[i + 1]) α := by
    intro i hi
    simp only [L, List.getElem_iterate]
    rw [← Function.iterate_succ_apply, wl_iter_eq_Wf]
  have hex : ∃ w ∈ L, p w = true := by
    refine ⟨L[29]'(by omega), List.getElem_mem _, ?_⟩
    have h29 : L[29]'(by omega) = (Wf^[30]) α := hget 29 (by omega)
    rw [h29, Wf_iter_thirty]
    simp [p]
  have hidx_lt : L.findIdx p < L.length := List.findIdx_lt_length.mpr hex
  have hidx_lt30 : L.findIdx p < 30 := hlen ▸ hidx_lt
  have hr_def : ringLen α = L.findIdx p + 1 := rfl
  have hhit : p (L[L.findIdx p]'hidx_lt) = true := List.findIdx_getElem (w := hidx_lt)
  have hWf_hit : (Wf^[ringLen α]) α = α := by
    rw [hr_def]
    have hg : L[L.findIdx p]'hidx_lt = (Wf^[L.findIdx p + 1]) α := hget (L.findIdx p) hidx_lt30
    rw [hg] at hhit
    exact of_decide_eq_true hhit
  refine ⟨by omega, by omega, hWf_hit, ?_, ?_⟩
  · intro k hk1 hkr
    have hk_lt : k - 1 < L.findIdx p := by omega
    have hmiss : p (L[k - 1]'(by omega)) = false := by
      have hnb := List.not_of_lt_findIdx (p := p) (xs := L) hk_lt
      simpa using hnb
    have hg : L[k - 1]'(by omega) = (Wf^[k]) α := by
      have h1 := hget (k - 1) (by omega)
      have hsub : k - 1 + 1 = k := by omega
      rwa [hsub] at h1
    rw [hg] at hmiss
    exact of_decide_eq_false hmiss
  · intro k n
    exact ⟨Winv_iter_eq_iff k α,
      by rw [wOf_iter],
      by rw [wOf_turnBack_iter, Winv_iter_eq_iff]⟩

/-! ## 2. Frame linearity of `turn9c^[k]` and the return-step formula -/

/-- The frame coordinate after `k` turns of `turn9c` starting at `ofPair β m` is `m` plus the
frame coordinate starting at `ofPair β 0`. -/
theorem frameOf_turn9c_iter_add (k : ℕ) (β : V) (m : ℤ) :
    frameOf (turn9c^[k] (ofPair β m)) = m + frameOf (turn9c^[k] (ofPair β 0)) := by
  induction k generalizing β m with
  | zero => simp [frameOf_ofPair]
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, turn_on_pair, turn_on_pair]
    rw [ih (Wf β) (m + (turnC β) 7), ih (Wf β) (0 + (turnC β) 7)]
    ring

/-- Explicit pair form of `turn9c^[k] (ofPair β m)`. -/
theorem turn9c_iter_ofPair (k : ℕ) (β : V) (m : ℤ) :
    turn9c^[k] (ofPair β m) =
      ofPair ((Wf^[k]) β) (m + frameOf (turn9c^[k] (ofPair β 0))) := by
  apply ext9
  · rw [wOf_iter, wOf_ofPair]
  · rw [frameOf_turn9c_iter_add, frameOf_ofPair]

/-- When `(Wf^[r]) α = α`, repeating `r` turns `j` times multiplies the frame shift by `j`. -/
theorem turn9c_iter_return_mul {r : ℕ} {α : V} (hr : (Wf^[r]) α = α) (j : ℕ) (n : ℤ) :
    turn9c^[j * r] (ofPair α n) =
      ofPair α (n + (j : ℤ) * frameOf (turn9c^[r] (ofPair α 0))) := by
  induction j generalizing n with
  | zero => simp
  | succ j ih =>
    rw [Nat.succ_mul, Function.iterate_add_apply]
    have hstep : turn9c^[r] (ofPair α n) = ofPair α (n + frameOf (turn9c^[r] (ofPair α 0))) := by
      rw [turn9c_iter_ofPair, hr]
    rw [hstep, ih]
    apply ext9
    · rw [wOf_ofPair, wOf_ofPair]
    · rw [frameOf_ofPair, frameOf_ofPair]
      push_cast
      ring

theorem turnBack_iter_turn9c_iter (k : ℕ) (x : Fin 9 → ℤ) :
    turnBack^[k] (turn9c^[k] x) = x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply', turnBack_turn, ih]

/-! ## 3. Main theorem (`CRY-830`): return period and one-frame advance -/

/-- **Collecting theorem (`CRY-830`).**
For every E8 root `α ∈ rl` with frames a day `f := pairD Tvec α ≠ 0` and ring length
`r := ringLen α`:
1. `r = 30 / Nat.gcd f.natAbs 30`, `1 ≤ r`, and `r ∣ 30`.
2. `r` is the **least** `k ≥ 1` with `(Wf^[k]) α = α`, and equivalently the least `k ≥ 1` with
   `(Winv^[k]) α = α`, `wOf (turn9c^[k] (ofPair α n)) = α`, or
   `wOf (turnBack^[k] (ofPair α n)) = α`.
3. Starting at `ofPair α n`, after `r` turns the root returns to `α` with frame shifted by
   `-f / ↑(Nat.gcd f.natAbs 30)` under `turn9c`, and by `+f / ↑(Nat.gcd f.natAbs 30)` under
   `turnBack`. -/
theorem coil_returns_one_frame_on :
    ∀ α ∈ rl, pairD Tvec α ≠ 0 →
      let f := pairD Tvec α
      let k_rep := Nat.gcd f.natAbs 30
      let r := ringLen α
      (r = 30 / k_rep ∧ 1 ≤ r ∧ r ∣ 30) ∧
      ((Wf^[r]) α = α ∧ (Winv^[r]) α = α ∧
        (∀ k : ℕ, 1 ≤ k → k < r →
          (Wf^[k]) α ≠ α ∧ (Winv^[k]) α ≠ α ∧
          ∀ n : ℤ, wOf (turn9c^[k] (ofPair α n)) ≠ α ∧
            wOf (turnBack^[k] (ofPair α n)) ≠ α)) ∧
      (∀ n : ℤ,
        turn9c^[r] (ofPair α n) = ofPair α (n - f / (k_rep : ℤ)) ∧
        turnBack^[r] (ofPair α n) = ofPair α (n + f / (k_rep : ℤ))) := by
  intro α hα hf
  dsimp only
  set f := pairD Tvec α
  set k_rep := Nat.gcd f.natAbs 30
  set r := ringLen α
  have hr_eq : r = 30 / k_rep := ring_lengths α hα hf
  have hk_dvd_30 : k_rep ∣ 30 := Nat.gcd_dvd_right f.natAbs 30
  have hk_pos : 0 < k_rep := Nat.gcd_pos_of_pos_right _ (by decide)
  have hkr : k_rep * r = 30 := by
    rw [hr_eq]
    exact Nat.mul_div_cancel' hk_dvd_30
  have hr_dvd_30 : r ∣ 30 := ⟨k_rep, by linarith⟩
  obtain ⟨hr_ge, _, hWf_r, hleast, hequiv⟩ := ringLen_least_return α
  have hWinv_r : (Winv^[r]) α = α := (hequiv r 0).1.mpr hWf_r
  have hk_dvd_f : (k_rep : ℤ) ∣ f := Int.natCast_dvd.mpr (Nat.gcd_dvd_left f.natAbs 30)
  let δ := frameOf (turn9c^[r] (ofPair α 0))
  have hturn9c_step : ∀ m : ℤ, turn9c^[r] (ofPair α m) = ofPair α (m + δ) := by
    intro m
    rw [turn9c_iter_ofPair, hWf_r]
  have h30a : turn9c^[30] (ofPair α 0) = ofPair α ((k_rep : ℤ) * δ) := by
    have h := turn9c_iter_return_mul hWf_r k_rep 0
    rw [hkr, zero_add] at h
    exact h
  have h30b : turn9c^[30] (ofPair α 0) = ofPair α (-f) := by
    simpa [f] using thirty_turns_frames α 0
  have hkd : (k_rep : ℤ) * δ = -f := (ofPair_inj (h30a.symm.trans h30b)).2
  let q : ℤ := f / (k_rep : ℤ)
  have hkq : (k_rep : ℤ) * q = f := Int.mul_ediv_cancel' hk_dvd_f
  have hk_ne : (k_rep : ℤ) ≠ 0 := by positivity
  have hδ : δ = -q := by
    apply mul_left_cancel₀ hk_ne
    rw [hkd, ← hkq]
    ring
  refine ⟨⟨hr_eq, hr_ge, hr_dvd_30⟩, ⟨hWf_r, hWinv_r, ?_⟩, ?_⟩
  · intro k hk1 hkr_lt
    have hne_Wf : (Wf^[k]) α ≠ α := hleast k hk1 hkr_lt
    have heq := hequiv k 0
    refine ⟨hne_Wf, fun h => hne_Wf (heq.1.mp h), fun n => ?_⟩
    have heqn := hequiv k n
    exact ⟨fun h => hne_Wf (heqn.2.1.mp h), fun h => hne_Wf (heqn.2.2.mp h)⟩
  · intro n
    have h9c : turn9c^[r] (ofPair α n) = ofPair α (n - q) := by
      rw [hturn9c_step n, hδ]
      rfl
    have hback : turnBack^[r] (ofPair α n) = ofPair α (n + q) := by
      have h1 : turn9c^[r] (ofPair α (n + q)) = ofPair α n := by
        rw [hturn9c_step (n + q), hδ]
        have hring : n + q + -q = n := by ring
        rw [hring]
      have h2 := congrArg (turnBack^[r]) h1
      rw [turnBack_iter_turn9c_iter] at h2
      exact h2.symm
    exact ⟨h9c, hback⟩

/-! ## 4. Companion: the 28 roots at rest and the exact distribution on `rl` -/

/-- Every root at rest (`pairD Tvec α = 0`, all 28 of them) has least return period `2`, `3`,
or `5` and returns to the **same** frame `n` under both `turn9c` and `turnBack`. -/
theorem coil_at_rest_stays_in_frame :
    ∀ α ∈ rl, pairD Tvec α = 0 →
      (ringLen α = 2 ∨ ringLen α = 3 ∨ ringLen α = 5) ∧ ringLen α ∣ 30 ∧
      (Wf^[ringLen α]) α = α ∧
      (∀ k : ℕ, 1 ≤ k → k < ringLen α → (Wf^[k]) α ≠ α) ∧
      (∀ n : ℤ,
        turn9c^[ringLen α] (ofPair α n) = ofPair α n ∧
        turnBack^[ringLen α] (ofPair α n) = ofPair α n) := by
  intro α hα hf0
  have h235 := ring_lengths_rest α hα hf0
  have hr_dvd : ringLen α ∣ 30 := by
    rcases h235 with h | h | h <;> rw [h] <;> decide
  obtain ⟨k_rep, hk_eq⟩ : ∃ k_rep : ℕ, k_rep * ringLen α = 30 := by
    obtain ⟨k_rep, hk⟩ := hr_dvd
    exact ⟨k_rep, by linarith⟩
  have hk_pos : 0 < k_rep := by
    by_contra h0
    have : k_rep = 0 := by omega
    rw [this, zero_mul] at hk_eq
    omega
  obtain ⟨_, _, hWf_r, hleast, _⟩ := ringLen_least_return α
  let δ := frameOf (turn9c^[ringLen α] (ofPair α 0))
  have h30a : turn9c^[30] (ofPair α 0) = ofPair α ((k_rep : ℤ) * δ) := by
    have h := turn9c_iter_return_mul hWf_r k_rep 0
    rw [hk_eq, zero_add] at h
    exact h
  have h30b : turn9c^[30] (ofPair α 0) = ofPair α 0 := by
    have h := thirty_turns_frames α 0
    rwa [hf0, sub_zero] at h
  have hkd : (k_rep : ℤ) * δ = 0 := (ofPair_inj (h30a.symm.trans h30b)).2
  have hk_ne : (k_rep : ℤ) ≠ 0 := by positivity
  have hδ : δ = 0 := mul_left_cancel₀ hk_ne (by simpa using hkd)
  refine ⟨h235, hr_dvd, hWf_r, hleast, fun n => ?_⟩
  have h9c : turn9c^[ringLen α] (ofPair α n) = ofPair α n := by
    rw [turn9c_iter_ofPair, hWf_r]
    simp [δ, hδ]
  have hback : turnBack^[ringLen α] (ofPair α n) = ofPair α n := by
    have h := congrArg (turnBack^[ringLen α]) h9c
    rw [turnBack_iter_turn9c_iter] at h
    exact h.symm
  exact ⟨h9c, hback⟩

/-- Exact return-step counts on `rl` (`CRY-830`): `182` roots advance by `±1` frame on return,
`30` advance by `±2` frames (`|f| = 4`, return period `15`), `28` stay at `0`, and the `30` roots
with `f = 1` have `ringLen α = 30` (one ring of the tick, advancing by `1` frame). -/
theorem coil_step_distribution :
    (rl.filter fun α =>
      decide (pairD Tvec α ≠ 0 ∧ (pairD Tvec α / ↑(Nat.gcd (pairD Tvec α).natAbs 30)).natAbs = 1)).length = 182 ∧
    (rl.filter fun α =>
      decide (pairD Tvec α ≠ 0 ∧ (pairD Tvec α / ↑(Nat.gcd (pairD Tvec α).natAbs 30)).natAbs = 2)).length = 30 ∧
    (rl.filter fun α => decide (pairD Tvec α = 0)).length = 28 ∧
    (rl.filter fun α => decide (pairD Tvec α = 1 ∧ ringLen α = 30)).length = 30 := by
  decide +kernel

end Physics.Stack.CoilReturnsOneFrameOn

#print axioms Physics.Stack.CoilReturnsOneFrameOn.coil_returns_one_frame_on
#print axioms Physics.Stack.CoilReturnsOneFrameOn.coil_at_rest_stays_in_frame
#print axioms Physics.Stack.CoilReturnsOneFrameOn.coil_step_distribution
