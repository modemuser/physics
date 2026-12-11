import Physics.Stack.NextCopyNextFrame
import Physics.Tick.DayOutFromHub
import Physics.Tick.DayClosedForm
import Physics.Tick.HopAndDay
import Physics.Particles.ThreeAndTheFourth
import Physics.Stack.Nine
import Mathlib

/-!
# One turn of the nine holds one hop

**Records:** CRY-252
**Shows:**
- Shown (algebra by `ring`/`omega`, finite checks by `decide +kernel` over the 240 roots `rl`, over the twelve carriers, over small matrices; no `sorry`, no new axiom, no `native_decide`).**
- §1 `turn_on_pair`, `turn_on_pair_frame`, `turn_on_pair_matrix`: for EVERY E8 vector `alpha` (so for all 240 roots) and every frame `n`, one turn out from the hub sends `(alpha, n)` to `(W alpha, n + pair alpha phi)` where `W = R_theta .
- §2 `node_keeps_frame`, `closing_moves_frame`, `closing_root`, `closing_is_carrier`, `closing_hops`: of the nine mirrors the eight node mirrors never change a frame number (for every nine-vector), the closing mirror changes it by `pair alpha theta` (the count on node 8) and by nothing else is it a frame step; the.
- §3 `W_keeps_T`, `turn_keeps_frames_a_day`, `no_turns_between_copies`: `W Tvec = Tvec`, and `pairD Tvec (W alpha) = pairD Tvec alpha` for every `alpha` (frames a day are kept by a turn; for `Winv` too); hence for each of the twelve carriers `(a, b, c)` and every member `v` of copy `a`, no number `k` of turns takes `(v,.
- §4 `ring_lengths`, `ring_lengths_rest`, `ring_counts`, `rings_total`, `thirty_returns`: for every root `alpha` the least `k >= 1` with `W^k alpha = alpha` (`ringLen alpha`) is `30 / gcd(f, 30)` when `f = pairD Tvec alpha` is not nought, and 2, 3 or 5 when it is (2, 6 and 20 roots: the 28 at rest); `rings_total`: the.
**Does not show:**
- Our picture, quoted exactly from CRY-020: "E8 is just a machine which ticks. And every day it projects a new frame into the roof. ... Then the roof feeds back to the floor". It is a picture; no theorem below uses it.
**Rests on:** none (mathematics only)
-/

set_option maxHeartbeats 1000000

namespace Physics.Stack.TurnHoldsOneHop

open Physics.E8.Storeys Matrix Physics.E8.Ground Physics.E8.Roof Physics.Stack.Nine
open Physics.Tick.ThreeSixtyFours (V pairD)
open Physics.Particles.Families (lab)
open Physics.Particles.ThreeAndFamilies (rl cp)
open Physics.Particles.ThreeAndTheFourth (carryTab)
open Physics.Tick.DayOutFromHub (turn9c turnC turnC_eq Mc betaC thirty_ofPair_out)
open Physics.Tick.DayClosedForm (Tvec)
open Physics.Tick.HopAndDay (mirrorR hop mirror_ofPair)
open Physics.Stack.NextCopyNextFrame (copyRung carrier_moves shift_is_minus_frames
  next_copy_next_frame roof_pair_eq)

/-! ## §0 Small pairing facts -/

/-- The pairing with the top root is the count on node 8. -/
theorem pair_theta (α : V) : pair α θ = α 7 := by
  simp [pair, θ, E8, CartanMatrix.E, dotProduct, mulVec, Fin.sum_univ_succ]

/-- **The mirror in the top root** `theta` on E8 vectors. -/
def Rθ (α : V) : V := α - α 7 • θ

/-- **The eight node mirrors reversed, then nothing else**: nodes 8, 7, 6, 5, 1, 2, 3, 4 (indices 7,
6, 5, 0, 4, 2, 1, 3), the first named applied first. -/
def turnCrev (v : V) : V :=
  refl E8 3 (refl E8 1 (refl E8 2 (refl E8 4 (refl E8 0 (refl E8 5 (refl E8 6 (refl E8 7 v)))))))

/-- **The E8 part of one turn out from the hub (the files' order, closing mirror last).** -/
def Wf (α : V) : V := Rθ (turnC α)

/-- **The E8 part of one turn of the run's orientation (closing mirror first, hub's last).** -/
def Winv (α : V) : V := turnCrev (Rθ α)

/-- The matrix of `Wf` (computed in `tower/`, checked here: `Wf_eq`). -/
def Wm : Matrix (Fin 8) (Fin 8) ℤ :=
  !![0, -1, -2, 1, 1, 0, 0, 0;
     0, -3, -2, 2, 1, 0, 0, 0;
     1, -3, -4, 3, 1, 0, 0, 0;
     0, -5, -5, 5, 1, 0, 0, 0;
     0, -4, -4, 4, 0, 1, 0, 0;
     0, -3, -3, 3, 0, 0, 1, 0;
     0, -2, -2, 2, 0, 0, 0, 1;
     0, -1, -1, 1, 0, 0, 0, 0]

/-- **The vector of the frame step**: `phi = Lc^-1 theta`; its pairing with `alpha` is the count on
node 8 after the eight node mirrors. -/
def φv : V := ![2, 3, 4, 5, 4, 3, 2, 1]

theorem Wf_eq (α : V) : Wf α = Wm *ᵥ α := by
  unfold Wf Rθ
  rw [turnC_eq]
  funext i
  fin_cases i <;>
    simp [Wm, Mc, θ, mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

theorem step_is_pair (α : V) : (turnC α) 7 = pair α φv := by
  rw [turnC_eq]
  simp [Mc, φv, pair, E8, CartanMatrix.E, mulVec, dotProduct, Fin.sum_univ_succ]

theorem step_is_counts (α : V) : (turnC α) 7 = α 1 + α 2 - α 3 := by
  rw [turnC_eq]
  simp [Mc, mulVec, dotProduct, Fin.sum_univ_succ]
  ring

/-- `phi` is a root of E8, and pairs to minus one with the day's vector. -/
theorem phi_facts : pair φv φv = 2 ∧ φv ∈ rl ∧ pairD Tvec φv = -1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [roof_pair_eq]; decide +kernel
  · decide +kernel
  · decide +kernel

/-! ## §1 One turn on a stack root -/

/-- A node mirror on a stack root: the E8 part is reflected, the frame number stays. -/
theorem node_on_pair (j : Fin 8) (α : V) (n : ℤ) :
    mirror9 j.castSucc (ofPair α n) = ofPair (refl E8 j α) n := by
  obtain ⟨h1, h2⟩ := mirror_node j (ofPair α n)
  apply ext9
  · rw [h1, wOf_ofPair, wOf_ofPair]
  · rw [h2, frameOf_ofPair, frameOf_ofPair]

/-- The closing mirror on a stack root: the mirror in `theta` on the E8 part, and the frame number
moves up by the count on node 8. -/
theorem closing_on_pair (α : V) (n : ℤ) :
    mirror9 8 (ofPair α n) = ofPair (Rθ α) (n + pair α θ) := by
  unfold mirror9
  rw [closing_pairing]
  apply ext9
  · rw [wOf_sub, wOf_smul, wOf_single_eight, wOf_ofPair, wOf_ofPair]
    funext i
    simp [Rθ]
  · rw [frameOf_sub, frameOf_smul, frameOf_single_eight, frameOf_ofPair, frameOf_ofPair,
      pair_theta]
    simp [wOf_ofPair]

/-- **(1) One turn out from the hub on a stack root.** For every E8 vector `α` and frame `n`:
`(α, n) -> (W α, n + (Lc α) 7)`, `W = R_theta . Lc`. -/
theorem turn_on_pair (α : V) (n : ℤ) :
    turn9c (ofPair α n) = ofPair (Wf α) (n + (turnC α) 7) := by
  have h : turn9c (ofPair α n) = mirror9 8 (mirror9 (7 : Fin 8).castSucc (mirror9 (6 : Fin 8).castSucc
      (mirror9 (5 : Fin 8).castSucc (mirror9 (0 : Fin 8).castSucc (mirror9 (4 : Fin 8).castSucc
      (mirror9 (2 : Fin 8).castSucc (mirror9 (1 : Fin 8).castSucc
      (mirror9 (3 : Fin 8).castSucc (ofPair α n))))))))) := rfl
  rw [h]
  simp only [node_on_pair, closing_on_pair, pair_theta]
  rfl

/-- **(1)** The same with the vector of the frame step: `(α, n) -> (W α, n + pair α φ)`. -/
theorem turn_on_pair_frame (α : V) (n : ℤ) :
    turn9c (ofPair α n) = ofPair (Wf α) (n + pair α φv) := by
  rw [turn_on_pair, step_is_pair]

/-- **(1)** The same with the matrix of `W` and the counts `α 1 + α 2 - α 3` on nodes 2, 3, 4. -/
theorem turn_on_pair_matrix (α : V) (n : ℤ) :
    turn9c (ofPair α n) = ofPair (Wm *ᵥ α) (n + (α 1 + α 2 - α 3)) := by
  rw [turn_on_pair, Wf_eq, step_is_counts]

/-- The run's orientation of the nine mirrors: the closing mirror first, then the eight node mirrors
8, 7, 6, 5, 1, 2, 3, 4: the INVERSE of `turn9c`. -/
def turnBack (v : Fin 9 → ℤ) : Fin 9 → ℤ :=
  mirror9 3 (mirror9 1 (mirror9 2 (mirror9 4 (mirror9 0 (mirror9 5 (mirror9 6
    (mirror9 7 (mirror9 8 v))))))))

/-- **(1)** In the run's orientation one turn is exactly `(α, n) -> (Winv α, n + pair α theta)`, with
the top root itself. -/
theorem turnBack_on_pair (α : V) (n : ℤ) :
    turnBack (ofPair α n) = ofPair (Winv α) (n + pair α θ) := by
  have h : turnBack (ofPair α n) = mirror9 (3 : Fin 8).castSucc (mirror9 (1 : Fin 8).castSucc
      (mirror9 (2 : Fin 8).castSucc (mirror9 (4 : Fin 8).castSucc (mirror9 (0 : Fin 8).castSucc
      (mirror9 (5 : Fin 8).castSucc (mirror9 (6 : Fin 8).castSucc (mirror9 (7 : Fin 8).castSucc
      (mirror9 8 (ofPair α n))))))))) := rfl
  rw [h]
  simp only [node_on_pair, closing_on_pair]
  rfl

/-- Each mirror is an involution. -/
theorem mirror9_invol (i : Fin 9) (v : Fin 9 → ℤ) : mirror9 i (mirror9 i v) = v := by
  have h : ∀ j : Fin 9, Turn.smat9 j * Turn.smat9 j = 1 := by decide +kernel
  rw [Turn.mirror9_mulVec, Turn.mirror9_mulVec, Matrix.mulVec_mulVec, h, Matrix.one_mulVec]

theorem turnBack_turn (v : Fin 9 → ℤ) : turnBack (turn9c v) = v := by
  simp only [turnBack, turn9c, mirror9_invol]

theorem turn_turnBack (v : Fin 9 → ℤ) : turn9c (turnBack v) = v := by
  simp only [turnBack, turn9c, mirror9_invol]

/-- `Winv` and `Wf` are inverse maps of E8 vectors. -/
theorem winv_wl (α : V) : Winv (Wf α) = α ∧ Wf (Winv α) = α := by
  have h1 := turnBack_turn (ofPair α 0)
  have h2 := turn_turnBack (ofPair α 0)
  rw [turn_on_pair, turnBack_on_pair] at h1
  rw [turnBack_on_pair, turn_on_pair] at h2
  exact ⟨(ofPair_inj h1).1, (ofPair_inj h2).1⟩

/-! ## §2 Of the nine mirrors only the closing one changes a frame number -/

/-- **(2) The eight node mirrors never change a frame number**, on every nine-vector. -/
theorem node_keeps_frame (j : Fin 8) (v : Fin 9 → ℤ) :
    frameOf (mirror9 j.castSucc v) = frameOf v := (mirror_node j v).2

/-- **(2) The closing mirror moves the frame number by the count on node 8** (`pair α theta`). -/
theorem closing_moves_frame (v : Fin 9 → ℤ) :
    frameOf (mirror9 8 v) = frameOf v + pair (wOf v) θ := by
  have h := closing_on_pair (wOf v) (frameOf v)
  rw [ofPair_wOf] at h
  rw [h, frameOf_ofPair]

/-- **(2) The closing node's root, as a stack root, is `(-theta, frame 1)`.** -/
theorem closing_root : wOf (Pi.single 8 1) = -θ ∧ frameOf (Pi.single 8 1) = 1 :=
  ⟨wOf_single_eight, frameOf_single_eight⟩

/-- **(2) The closing mirror is the mirror in the stack root `(-theta, 1)`**: `HopAndDay.mirrorR`. -/
theorem closing_is_mirrorR (α : V) (n : ℤ) :
    mirror9 8 (ofPair α n) = mirrorR (ofPair (-θ) 1) (ofPair α n) := by
  rw [closing_on_pair, mirror_ofPair]
  have h1 : pair α (-θ) = -pair α θ := by
    rw [pair_comm, show (-θ : V) = (-1 : ℤ) • θ by simp, pair_smul_left, pair_comm]; ring
  rw [h1]
  apply ext9
  · rw [wOf_ofPair, wOf_ofPair]
    funext i
    simp [Rθ, pair_theta]
  · rw [frameOf_ofPair, frameOf_ofPair]
    ring

/-- **(2) `-theta` is the carrier from the third copy (`lab 2`) to the fourth (`lab 3`).** -/
theorem closing_is_carrier : ((2 : Fin 4), (3 : Fin 4), -θ) ∈ carryTab := by decide +kernel

/-- **(2) The closing mirror takes each member of the third copy at frame `n` to the same-named
member of the fourth copy at frame `n + 1`.** (The closing node's root is the carrier from the third
copy to the fourth, at frame 1.) -/
theorem closing_hops : ∀ v ∈ cp (lab 2), ∀ n : ℤ,
    mirror9 8 (ofPair v n) = ofPair (v + (-θ)) (n + 1) ∧
    (v + (-θ)) ∈ cp (lab 3) ∧
    (∀ w ∈ cp (lab 3), Physics.Stack.NextCopyNextFrame.labels w =
      Physics.Stack.NextCopyNextFrame.labels v → w = v + (-θ)) := by
  intro v hv n
  have h := next_copy_next_frame _ closing_is_carrier v hv n
  obtain ⟨h1, _, h3, _, h5⟩ := h
  refine ⟨?_, h3, h5⟩
  rw [closing_is_mirrorR]
  exact h1

/-! ## §3 The E8 part keeps the day's vector -/

theorem W_keeps_T : Wm *ᵥ Tvec = Tvec ∧ Wf Tvec = Tvec ∧ Winv Tvec = Tvec := by
  refine ⟨?_, ?_, ?_⟩
  · decide +kernel
  · rw [Wf_eq]; decide +kernel
  · have h2 : Wf Tvec = Tvec := by rw [Wf_eq]; decide +kernel
    have h := (winv_wl Tvec).1
    rw [h2] at h
    exact h

theorem pairD_W (α : V) : pairD Tvec (Wm *ᵥ α) = pairD Tvec α := by
  simp [pairD, Tvec, Wm, mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

/-- **(3) A turn keeps frames a day**: `⟨W α, T⟩ = ⟨α, T⟩` for every E8 vector. -/
theorem turn_keeps_frames_a_day (α : V) :
    pairD Tvec (Wf α) = pairD Tvec α ∧ pairD Tvec (Winv α) = pairD Tvec α := by
  refine ⟨by rw [Wf_eq, pairD_W], ?_⟩
  have h := pairD_W (Winv α)
  rw [← Wf_eq, (winv_wl α).2] at h
  exact h.symm

/-- The E8 part of `k` turns. -/
theorem wOf_iter (k : ℕ) (α : V) (n : ℤ) :
    wOf (turn9c^[k] (ofPair α n)) = (Wf^[k]) α := by
  induction k generalizing α n with
  | zero => simp [wOf_ofPair]
  | succ k ih =>
    rw [Function.iterate_succ_apply, turn_on_pair, ih]
    rw [Function.iterate_succ_apply]

/-- The E8 part of `k` turns keeps frames a day. -/
theorem Wf_iter_keeps (k : ℕ) (α : V) : pairD Tvec ((Wf^[k]) α) = pairD Tvec α := by
  induction k generalizing α with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, (turn_keeps_frames_a_day α).1]

/-- Twelve carriers: the two copies have different rungs, so the carrier moves the day. -/
theorem carrier_rungs_differ : ∀ p ∈ carryTab, copyRung p.2.1 ≠ copyRung p.1 := by
  decide +kernel

/-- **(3) No number of turns takes a member of one copy to the same-named member of another copy**,
whatever the frames: for each carrier `(a, b, c)`, member `v` of copy `a`, number of turns `k` and
frames `n`, `m`, `k` turns of `(v, n)` are never `(v + c, m)`. -/
theorem no_turns_between_copies : ∀ p ∈ carryTab, ∀ v ∈ cp (lab p.1), ∀ (k : ℕ) (n m : ℤ),
    turn9c^[k] (ofPair v n) ≠ ofPair (v + p.2.2) m := by
  intro p hp v hv k n m h
  have h1 := wOf_iter k v n
  rw [h, wOf_ofPair] at h1
  have h2 := Wf_iter_keeps k v
  rw [← h1] at h2
  have h3 := (Physics.Stack.NextCopyNextFrame.member_moves p hp v hv).2
  have h4 := carrier_rungs_differ p hp
  omega

/-! ## §4 The rings -/

/-- The step on E8 vectors as a matrix. -/
def wl (α : V) : V := Wm *ᵥ α

/-- **The length of the ring of `α` under `W`**: the least `k >= 1` with `W^k α = α` (searched among
`k = 1` to `30`; `thirty_returns` shows `W^30 = 1`, so the search is complete). -/
def ringLen (α : V) : ℕ := ((List.iterate wl (wl α) 30).findIdx fun w => decide (w = α)) + 1

theorem thirty_returns : Wm ^ 30 = 1 := by decide +kernel

/-- **(4) Ring lengths when frames a day is not nought: `30 / gcd (f, 30)`** (240 roots; computed
first in `tower/`). -/
theorem ring_lengths : ∀ α ∈ rl, pairD Tvec α ≠ 0 →
    ringLen α = 30 / Nat.gcd (pairD Tvec α).natAbs 30 := by
  decide +kernel

/-- **(4) The 28 at rest go round in 2, 3 or 5.** -/
theorem ring_lengths_rest : ∀ α ∈ rl, pairD Tvec α = 0 → ringLen α = 2 ∨ ringLen α = 3 ∨
    ringLen α = 5 := by
  decide +kernel

/-- **(4) How many of the 28 at rest are on rings of 2, 3, 5**: 2, 6 and 20. -/
theorem ring_counts :
    (rl.filter fun α => decide (pairD Tvec α = 0 ∧ ringLen α = 2)).length = 2 ∧
    (rl.filter fun α => decide (pairD Tvec α = 0 ∧ ringLen α = 3)).length = 6 ∧
    (rl.filter fun α => decide (pairD Tvec α = 0 ∧ ringLen α = 5)).length = 20 := by
  decide +kernel

/-- **(4) The number of rings is 23**: the sum over the 240 roots of `30 / ringLen` is `23 * 30`
(each ring of length `l` has `l` roots and each contributes `30 / l`, so a ring adds 30). -/
theorem rings_total : (rl.map fun α => 30 / ringLen α).sum = 690 := by
  decide +kernel

/-! ## §5 The top root's ring and the day -/

/-- **(5) The thirty roots of the top root's ring add up to the day's vector.** -/
theorem ring_of_top_sums_to_T : (List.iterate wl θ 30).sum = Tvec ∧ wl^[30] θ = θ := by
  decide +kernel

/-- **(5)** The same ring read the other way (under `Winv`): the same thirty roots. -/
theorem ring_of_top_sums_to_T_back : (List.iterate Winv θ 30).sum = Tvec := by
  decide +kernel

/-- **(5) Thirty turns out from the hub**: `(α, n) -> (α, n - pairD Tvec α)` (the files' sign). -/
theorem thirty_turns_frames (α : V) (n : ℤ) :
    turn9c^[30] (ofPair α n) = ofPair α (n - pairD Tvec α) := by
  rw [thirty_ofPair_out]
  have h := shift_is_minus_frames α
  rw [h]
  rfl

/-- **(5) Thirty turns of the run's orientation**: `(α, n) -> (α, n + pairD Tvec α)`. -/
theorem thirty_turnBack_frames (α : V) (n : ℤ) :
    turnBack^[30] (ofPair α n) = ofPair α (n + pairD Tvec α) := by
  have hinv : ∀ (k : ℕ) (x : Fin 9 → ℤ), turnBack^[k] (turn9c^[k] x) = x := by
    intro k
    induction k with
    | zero => intro x; rfl
    | succ k ih =>
      intro x
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply', turnBack_turn]
      exact ih x
  have h := thirty_turns_frames α (n + pairD Tvec α)
  have h2 := congrArg (turnBack^[30]) h
  rw [hinv] at h2
  have h3 : n + pairD Tvec α - pairD Tvec α = n := by ring
  rw [h3] at h2
  exact h2.symm

end Physics.Stack.TurnHoldsOneHop
