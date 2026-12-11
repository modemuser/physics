import Mathlib
import Physics.Tick.TickIsThreeClocks
import Physics.Tick.CountsOfARoot
import Physics.Tick.ThreeRings
import Physics.Stack.ParsevalRootByRoot
import Physics.Stack.OwnTimeIsTheEmptyTicks

/-!
# The Reader's Rings (`TheReadersRings`)

**Records:** CRY-1640
**Shows:**
- Proves the main results (wStepV8_eq, wPowV8_eq, readers_fast, pair_theta_theta, ofV8_toV8_id, readerOf_mulVec, the_readers_rings) on the module's objects.
**Does not show:**
- Mathematical results on the module's stated definitions and hypotheses; does not derive external physical identifications or unstated continuum limits.
**Rests on:** none (mathematics only)
-/

namespace Physics.Particles.TheReadersRings

open Matrix Physics.E8.Storeys
open Physics.E8.Roof (pair)
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Tick.TickIsThreeClocks
open Physics.Tick.CountsOfARoot
open Physics.Tick.ThreeRings
open Physics.Stack.ParsevalRootByRoot
open Physics.Stack.OwnTimeIsTheEmptyTicks

/-- Fast unboxed action of `W` (`TickIsThreeClocks.W`) on `V8`. -/
def wStepV8 (v : V8) : V8 :=
  ⟨-v.x1 - 2 * v.x2 + v.x3 + v.x4,
   -3 * v.x1 - 2 * v.x2 + 2 * v.x3 + v.x4,
   v.x0 - 3 * v.x1 - 4 * v.x2 + 3 * v.x3 + v.x4,
   -5 * v.x1 - 5 * v.x2 + 5 * v.x3 + v.x4,
   -4 * v.x1 - 4 * v.x2 + 4 * v.x3 + v.x5,
   -3 * v.x1 - 3 * v.x2 + 3 * v.x3 + v.x6,
   -2 * v.x1 - 2 * v.x2 + 2 * v.x3 + v.x7,
   -v.x1 - v.x2 + v.x3⟩

def wPowV8 : ℕ → V8 → V8
  | 0, v => v
  | n + 1, v => wStepV8 (wPowV8 n v)

private lemma wStepV8_eq (v : Vec8) : wStepV8 (toV8 v) = toV8 (W *ᵥ v) := by
  have hrow : ∀ i j : Fin 8, W i j =
      (!![0, -1, -2, 1, 1, 0, 0, 0;
          0, -3, -2, 2, 1, 0, 0, 0;
          1, -3, -4, 3, 1, 0, 0, 0;
          0, -5, -5, 5, 1, 0, 0, 0;
          0, -4, -4, 4, 0, 1, 0, 0;
          0, -3, -3, 3, 0, 0, 1, 0;
          0, -2, -2, 2, 0, 0, 0, 1;
          0, -1, -1, 1, 0, 0, 0, 0] : Matrix (Fin 8) (Fin 8) ℤ) i j := by
    intro i j; fin_cases i <;> fin_cases j <;> decide
  simp only [wStepV8, toV8, Matrix.mulVec, dotProduct, Fin.sum_univ_eight, hrow]
  congr 1 <;> norm_num <;> ring

lemma wPowV8_eq (n : ℕ) (v : Vec8) : wPowV8 n (toV8 v) = toV8 ((W ^ n) *ᵥ v) := by
  induction n with
  | zero => simp [wPowV8]
  | succ k ih =>
    rw [wPowV8, ih, wStepV8_eq, Matrix.mulVec_mulVec, ← pow_succ']

private def thetaV8 : V8 := toV8 theta
private def negThetaV8 : V8 := toV8 (-theta)

private def readersV8 : List V8 :=
  (rl.map toV8).filter fun u => (List.finRange 30).any fun t => decide (Int.natAbs (dotV8 u (thetaDualV8 t)) = 2)

private def thetaPairs30 : List (Fin 30 × Bool) :=
  (List.finRange 30).flatMap fun t => [(t, true), (t, false)]

private def wInvThetaV8 (p : Fin 30 × Bool) : V8 :=
  wPowV8 ((30 - p.1.1) % 30) (if p.2 then thetaV8 else negThetaV8)

private def readerTargets : List V8 :=
  thetaPairs30.map wInvThetaV8

private lemma readers_fast :
    readersV8.length = 60 ∧
    readerTargets.Nodup = true ∧
    (readersV8.all fun u =>
      let q2 := (ofV8 u) ⬝ᵥ ((E8 * P2_30) *ᵥ (ofV8 u))
      let q3 := (ofV8 u) ⬝ᵥ ((E8 * P3_30) *ᵥ (ofV8 u))
      let q5 := (ofV8 u) ⬝ᵥ ((E8 * P5_30) *ᵥ (ofV8 u))
      let f := dotV8 u bDualV8
      decide (u ∈ readerTargets) &&
      decide (f * f = 1 ∧ q2 = 15 ∧ q3 = 20 ∧ q5 = 24)) = true ∧
    (thetaPairs30.all fun p =>
      decide (wInvThetaV8 p ∈ readersV8)) = true := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

private lemma pair_theta_theta : pair theta theta = 2 := by decide

private lemma ofV8_toV8_id (v : Vec8) : ofV8 (toV8 v) = v := by
  funext i; fin_cases i <;> rfl

/-- Explicit unique map from `Fin 30 × Bool` (`(t₀, sgn)`) onto the `60` size-`2` readers in `rl`. -/
def readerOf (t₀ : Fin 30) (sgn : Bool) : Vec8 :=
  ofV8 (wInvThetaV8 (t₀, sgn))

lemma readerOf_mulVec (t₀ : Fin 30) (sgn : Bool) :
    (W ^ t₀.1) *ᵥ readerOf t₀ sgn = (if sgn then (1 : ℤ) else -1) • theta := by
  have hr : readerOf t₀ sgn = (W ^ ((30 - t₀.1) % 30)) *ᵥ (if sgn then theta else -theta) := by
    unfold readerOf wInvThetaV8
    cases sgn
    · change ofV8 (wPowV8 ((30 - t₀.1) % 30) (toV8 (-theta))) = _
      rw [wPowV8_eq, ofV8_toV8_id]; simp
    · change ofV8 (wPowV8 ((30 - t₀.1) % 30) (toV8 theta)) = _
      rw [wPowV8_eq, ofV8_toV8_id]; simp
  rw [hr, Matrix.mulVec_mulVec, ← pow_add]
  have hmul : ∃ k : ℕ, t₀.1 + (30 - t₀.1) % 30 = 30 * k := ⟨(t₀.1 + (30 - t₀.1) % 30) / 30, by omega⟩
  obtain ⟨k, hk⟩ := hmul
  rw [hk, pow_mul, W_pow_30, one_pow, Matrix.one_mulVec]
  cases sgn <;> simp

/-- **Main theorem (`Q4`, `CRY-1567`, `CRY-1557`):**
    1. Every root `r ∈ rl` with `!isSmallBit r` (all `60` size-`2` readers) satisfies:
       there exists a **unique** `(t₀ : Fin 30, sgn : Bool)` such that
       `(W ^ t₀.1) *ᵥ r = (if sgn then (1 : ℤ) else -1) • theta`, and for that root:
       `daySum r ^ 2 = 1`, `ringNormSq P2 r = 1 / 2`, `ringNormSq P3 r = 2 / 3`, `ringNormSq P5 r = 4 / 5`.
    2. Conversely, for every `(t₀, sgn) : Fin 30 × Bool`, `readerOf t₀ sgn ∈ rl ∧ !isSmallBit (readerOf t₀ sgn)`,
       and `readerOf` is injective (`60` distinct roots bijectively indexed by `Fin 30 × Bool`). -/
theorem the_readers_rings :
    (∀ r ∈ rl, !isSmallBit r →
      (∃! p : Fin 30 × Bool, (W ^ p.1.1) *ᵥ r = (if p.2 then (1 : ℤ) else -1) • theta) ∧
      daySum r ^ 2 = 1 ∧ ringNormSq P2 r = 1 / 2 ∧ ringNormSq P3 r = 2 / 3 ∧ ringNormSq P5 r = 4 / 5) ∧
    (∀ (t₀ : Fin 30) (sgn : Bool),
      readerOf t₀ sgn ∈ rl ∧ !isSmallBit (readerOf t₀ sgn) ∧
      (W ^ t₀.1) *ᵥ readerOf t₀ sgn = (if sgn then (1 : ℤ) else -1) • theta) ∧
    Function.Injective (fun p : Fin 30 × Bool => readerOf p.1 p.2) := by
  obtain ⟨_, hnodup, hall_readers, hall_pairs⟩ := readers_fast
  have hmem_readers : ∀ r : Vec8, toV8 r ∈ readersV8 ↔ r ∈ rl ∧ ∃ t : Fin 30, Int.natAbs (bit r t) = 2 := by
    intro r
    unfold readersV8
    simp only [List.mem_filter, List.mem_map, List.any_eq_true, List.mem_finRange, true_and,
      decide_eq_true_eq]
    constructor
    · rintro ⟨⟨a, ha, hae⟩, ⟨t, ht⟩⟩
      have har : a = r := by
        have := congrArg ofV8 hae
        rwa [ofV8_toV8_id, ofV8_toV8_id] at this
      subst har
      rw [← bit_eq_dotV8] at ht
      exact ⟨ha, t, ht⟩
    · rintro ⟨hr, t, ht⟩
      refine ⟨⟨r, hr, rfl⟩, ⟨t, ?_⟩⟩
      rw [← bit_eq_dotV8]; exact ht
  have hhas_two : ∀ r ∈ rl, !isSmallBit r → ∃ t : Fin 30, Int.natAbs (bit r t) = 2 := by
    intro r hr hn
    obtain ⟨t₀, hsq, _, _⟩ := own_time_is_empty_ticks.2.2.2 r hr hn
    have h4 : (bit r t₀ : ℝ) ^ 2 = 4 := by linarith
    have hz : bit r t₀ ^ 2 = 4 := by exact_mod_cast h4
    have hc : (bit r t₀ - 2) * (bit r t₀ + 2) = 0 := by linarith
    refine ⟨t₀, ?_⟩
    rcases mul_eq_zero.mp hc with h | h <;> omega
  have huniq : ∀ (r : Vec8) (hr : r ∈ rl) (hn : !isSmallBit r)
      (p₁ p₂ : Fin 30 × Bool),
      (W ^ p₁.1.1) *ᵥ r = (if p₁.2 then (1 : ℤ) else -1) • theta →
      (W ^ p₂.1.1) *ᵥ r = (if p₂.2 then (1 : ℤ) else -1) • theta → p₁ = p₂ := by
    intro r hr hn ⟨t₁, s₁⟩ ⟨t₂, s₂⟩ h₁ h₂
    obtain ⟨t₀, _, hne, _⟩ := own_time_is_empty_ticks.2.2.2 r hr hn
    have hb : ∀ (t : Fin 30) (s : Bool),
        (W ^ t.1) *ᵥ r = (if s then (1 : ℤ) else -1) • theta → bit r t = if s then 2 else -2 := by
      intro t s hs
      unfold bit
      rw [hs]
      unfold pair
      rw [smul_dotProduct, smul_eq_mul]
      change (if s then (1 : ℤ) else -1) * pair theta theta = _
      rw [pair_theta_theta]
      cases s <;> norm_num
    have hb₁ := hb t₁ s₁ h₁
    have hb₂ := hb t₂ s₂ h₂
    have ht₁ : t₁ = t₀ := by
      by_contra hneq
      have hle := hne t₁ hneq
      cases s₁ <;> simp at hb₁ <;> omega
    have ht₂ : t₂ = t₀ := by
      by_contra hneq
      have hle := hne t₂ hneq
      cases s₂ <;> simp at hb₂ <;> omega
    subst ht₁ ht₂
    have hs : s₁ = s₂ := by
      cases s₁ <;> cases s₂ <;> simp_all
    subst hs; rfl
  have hnot_sm : ∀ (r : Vec8) (t : Fin 30), Int.natAbs (bit r t) = 2 → !isSmallBit r = true := by
    intro r t ht
    cases hsm : isSmallBit r
    · rfl
    · exfalso
      have hs := decide_eq_true_eq.mp (List.all_eq_true.mp hsm t (List.mem_finRange t))
      omega
  refine ⟨fun r hr hn => ?_, fun t₀ sgn => ?_, ?_⟩
  · have hmem : toV8 r ∈ readersV8 := (hmem_readers r).mpr ⟨hr, hhas_two r hr hn⟩
    have hinfo := List.all_eq_true.mp hall_readers (toV8 r) hmem
    have hband := Bool.and_eq_true_iff.mp hinfo
    have hin : toV8 r ∈ readerTargets := decide_eq_true_eq.mp hband.1
    rw [readerTargets, List.mem_map] at hin
    obtain ⟨p, _, hp_eq⟩ := hin
    have hrp : r = readerOf p.1 p.2 := by
      unfold readerOf; rw [hp_eq, ofV8_toV8_id]
    have hex : (W ^ p.1.1) *ᵥ r = (if p.2 then (1 : ℤ) else -1) • theta := by
      rw [hrp]; exact readerOf_mulVec p.1 p.2
    refine ⟨⟨p, hex, fun q hq => huniq r hr hn q p hq hex⟩, ?_⟩
    have hnums := decide_eq_true_eq.mp hband.2
    rw [ofV8_toV8_id, bDualV8_eq] at hnums
    obtain ⟨hf, hq2, hq3, hq5⟩ := hnums
    have hn2 := ringNormSq_eq_int P2_30 ring_proj_self_int.1 r
    have hn3 := ringNormSq_eq_int P3_30 ring_proj_self_int.2.1 r
    have hn5 := ringNormSq_eq_int P5_30 ring_proj_self_int.2.2 r
    change 30 * ringNormSq P2 r = _ at hn2
    change 30 * ringNormSq P3 r = _ at hn3
    change 30 * ringNormSq P5 r = _ at hn5
    have hq2q : ((r ⬝ᵥ ((E8 * P2_30) *ᵥ r) : ℤ) : ℚ) = 15 := by exact_mod_cast hq2
    have hq3q : ((r ⬝ᵥ ((E8 * P3_30) *ᵥ r) : ℤ) : ℚ) = 20 := by exact_mod_cast hq3
    have hq5q : ((r ⬝ᵥ ((E8 * P5_30) *ᵥ r) : ℤ) : ℚ) = 24 := by exact_mod_cast hq5
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  · have hp_mem : (t₀, sgn) ∈ thetaPairs30 := by
      unfold thetaPairs30
      rw [List.mem_flatMap]
      refine ⟨t₀, List.mem_finRange t₀, ?_⟩
      cases sgn <;> simp
    have hin : wInvThetaV8 (t₀, sgn) ∈ readersV8 :=
      decide_eq_true_eq.mp (List.all_eq_true.mp hall_pairs (t₀, sgn) hp_mem)
    have hrr := (hmem_readers (readerOf t₀ sgn)).mp (by
      have htr : toV8 (readerOf t₀ sgn) = wInvThetaV8 (t₀, sgn) := by
        unfold readerOf; cases wInvThetaV8 (t₀, sgn); rfl
      rw [htr]; exact hin)
    refine ⟨hrr.1, hnot_sm (readerOf t₀ sgn) hrr.2.choose hrr.2.choose_spec, readerOf_mulVec t₀ sgn⟩
  · rintro ⟨t₁, s₁⟩ ⟨t₂, s₂⟩ hp
    dsimp only at hp
    have hm₁ := readerOf_mulVec t₁ s₁
    have hm₂ := readerOf_mulVec t₂ s₂
    have hsm₁ : readerOf t₁ s₁ ∈ rl ∧ !isSmallBit (readerOf t₁ s₁) = true := by
      have hm := (hmem_readers (readerOf t₁ s₁)).mp (by
        have hmem_p : (t₁, s₁) ∈ thetaPairs30 := by
          unfold thetaPairs30; rw [List.mem_flatMap]
          refine ⟨t₁, List.mem_finRange t₁, ?_⟩; cases s₁ <;> simp
        have hin := decide_eq_true_eq.mp (List.all_eq_true.mp hall_pairs (t₁, s₁) hmem_p)
        have htr : toV8 (readerOf t₁ s₁) = wInvThetaV8 (t₁, s₁) := by
          unfold readerOf; cases wInvThetaV8 (t₁, s₁); rfl
        rw [htr]; exact hin)
      exact ⟨hm.1, hnot_sm (readerOf t₁ s₁) hm.2.choose hm.2.choose_spec⟩
    have h1_eq : (W ^ t₂.1) *ᵥ readerOf t₁ s₁ = (if s₂ then (1 : ℤ) else -1) • theta := by
      rw [hp]; exact hm₂
    exact huniq (readerOf t₁ s₁) hsm₁.1 hsm₁.2 (t₁, s₁) (t₂, s₂) hm₁ h1_eq

end Physics.Particles.TheReadersRings