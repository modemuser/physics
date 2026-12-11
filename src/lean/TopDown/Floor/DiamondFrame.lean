import Mathlib
import TopDown.Cosmos.HistoryTower

/-!
# A frame as a diamond: what is thrown away on the narrowing side equals what is fed on the widening side (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOT-348
**Shows:**
- `layer_count_lost` (any `k`): `2 m + lost = k n + F` where `lost` is the number of out wires of the `n` nodes read by no node of the next layer (each out wire read at most `k` times, `k` slots a node). With nothing lost it is `layer_count` of `History chain` (the widening side, re-used by `widening_fed`).
- `width_total`: the diamond has `(T+1)^2` nodes; `width_symm`: the widths mirror about the widest layer.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Floor.DiamondFrame

open Finset

/-! ## 1. The layer law with loss -/

section Layer

variable {n m : ℕ}

/-- Reads of gate `u`'s out wires by the next layer. -/
def reads (inp : Fin m → Fin 2 → Option (Fin n)) (u : Fin n) : ℕ :=
  (Finset.univ.filter fun p : Fin m × Fin 2 => inp p.1 p.2 = some u).card

/-- Out wires thrown: of the `k` out slots of gate `u`, those read by no gate. -/
def lost (k : ℕ) (inp : Fin m → Fin 2 → Option (Fin n)) : ℕ :=
  ∑ u : Fin n, (k - reads inp u)

/-- The layer law with loss: `2 m + lost = k n + F`. With every out wire read, `lost = 0` and this
is `HistoryTower.layer_count`. -/
theorem layer_count_lost {k F : ℕ} (inp : Fin m → Fin 2 → Option (Fin n))
    (hle : ∀ u, reads inp u ≤ k)
    (hF : (Finset.univ.filter fun p : Fin m × Fin 2 => inp p.1 p.2 = none).card = F) :
    2 * m + lost k inp = k * n + F := by
  have h := Finset.card_eq_sum_card_fiberwise
    (f := fun p : Fin m × Fin 2 => inp p.1 p.2) (s := (Finset.univ : Finset (Fin m × Fin 2)))
    (t := (Finset.univ : Finset (Option (Fin n)))) (fun _ _ => Finset.mem_univ _)
  rw [Fintype.sum_option] at h
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at h
  rw [hF] at h
  have h2 : 2 * m = F + ∑ u : Fin n, reads inp u := by
    have : m * 2 = F + ∑ u : Fin n, reads inp u := h
    rw [Nat.mul_comm] at this; exact this
  have h3 : ∑ u : Fin n, (k - reads inp u) + ∑ u : Fin n, reads inp u = k * n := by
    rw [← Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl (fun u _ => Nat.sub_add_cancel (hle u))]
    simp [Nat.mul_comm]
  unfold lost
  omega

end Layer

/-! ## 2. The diamond's widths -/

/-- Widths of the diamond with `T + 1` widening layers: `0, 1, ..., T+1, T, ..., 1, 0`. -/
def width (T j : ℕ) : ℕ := if j ≤ T + 1 then j else 2 * T + 2 - j

theorem width_zero (T : ℕ) : width T 0 = 0 := by simp [width]

theorem width_end (T : ℕ) : width T (2 * T + 2) = 0 := by
  unfold width; split_ifs <;> omega

theorem width_up {T j : ℕ} (h : j ≤ T) : width T (j + 1) = width T j + 1 := by
  unfold width; split_ifs <;> omega

theorem width_down {T j : ℕ} (h : T + 1 ≤ j) (h2 : j ≤ 2 * T + 1) :
    width T j = width T (j + 1) + 1 := by
  unfold width; split_ifs <;> omega

theorem width_symm {T j : ℕ} (h : j ≤ 2 * T + 2) : width T (2 * T + 2 - j) = width T j := by
  unfold width; split_ifs <;> omega

/-- The diamond has `(T+1)^2` gates. -/
theorem width_total (T : ℕ) : ∑ j ∈ range (2 * T + 3), width T j = (T + 1) ^ 2 := by
  have e : 2 * T + 3 = (T + 2) + (T + 1) := by omega
  rw [e, Finset.sum_range_add]
  have h1 : ∑ j ∈ range (T + 2), width T j = ∑ j ∈ range (T + 2), j := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have := Finset.mem_range.1 hj
    unfold width; split_ifs <;> omega
  have h2 : ∑ i ∈ range (T + 1), width T (T + 2 + i) = ∑ i ∈ range (T + 1), (T - i) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have := Finset.mem_range.1 hi
    unfold width; split_ifs <;> omega
  have h3 : ∑ i ∈ range (T + 1), (T - i) = ∑ i ∈ range (T + 1), i := by
    have := Finset.sum_range_reflect (fun i => i) (T + 1)
    simpa using this
  rw [h1, h2, h3]
  have g1 := Finset.sum_range_id_mul_two (T + 2)
  have g2 := Finset.sum_range_id_mul_two (T + 1)
  have t1 : T + 2 - 1 = T + 1 := by omega
  rw [t1] at g1
  have t2 : T + 1 - 1 = T := by omega
  rw [t2] at g2
  nlinarith

/-! ## 3. Fed and lost, layer against mirror layer -/

/-- Conservation in layer step `j` for `k` slots a gate: `2 N(j+1) + L = k N(j) + F`. Read for
integer bookkeeping: the layer sizes `N`, fed `Fd` and lost `Ls` per step. -/
def Conserves (k : ℕ) (N Fd Ls : ℕ → ℕ) : Prop :=
  ∀ j, 2 * N (j + 1) + Ls j = k * N j + Fd j

/-- Layer by layer, the feed at step `j` minus the loss at the mirror step `2T+1-j` of the diamond is
`(2 - k) (N_j + N_{j+1})`, when the widening side loses nothing and the narrowing side is fed nothing. -/
theorem diamond_balance {k T : ℕ} {Fd Ls : ℕ → ℕ} (hc : Conserves k (width T) Fd Ls)
    (hL : ∀ j, j ≤ T → Ls j = 0) (hF : ∀ j, T + 1 ≤ j → Fd j = 0) {j : ℕ} (hj : j ≤ T) :
    (Fd j : ℤ) - Ls (2 * T + 1 - j) = (2 - (k : ℤ)) * (width T j + width T (j + 1)) := by
  have h1 := hc j
  have h2 := hc (2 * T + 1 - j)
  have e1 : 2 * T + 1 - j + 1 = 2 * T + 2 - j := by omega
  rw [e1] at h2
  have s1 : width T (2 * T + 2 - j) = width T j := width_symm (by omega)
  have s2 : width T (2 * T + 1 - j) = width T (j + 1) := by
    have := width_symm (T := T) (j := j + 1) (by omega)
    rw [← this]; congr 1; omega
  rw [s1, s2, hF _ (by omega)] at h2
  rw [hL j hj] at h1
  have h1' : (2 * (width T (j + 1)) : ℤ) = k * width T j + Fd j := by exact_mod_cast (by omega : 2 * width T (j + 1) = k * width T j + Fd j)
  have h2' : (2 * (width T j) : ℤ) + Ls (2 * T + 1 - j) = k * width T (j + 1) := by
    exact_mod_cast (by omega : 2 * width T j + Ls (2 * T + 1 - j) = k * width T (j + 1) + 0)
  linarith

/-- For `k != 2` the feed never equals the loss at the mirror layer (when the two layers are not
both empty). -/
theorem balance_ne {k T : ℕ} {Fd Ls : ℕ → ℕ} (hc : Conserves k (width T) Fd Ls)
    (hL : ∀ j, j ≤ T → Ls j = 0) (hF : ∀ j, T + 1 ≤ j → Fd j = 0) (hk : k ≠ 2) {j : ℕ}
    (hj : j ≤ T) : Fd j ≠ Ls (2 * T + 1 - j) := by
  intro h
  have := diamond_balance hc hL hF hj
  rw [h, sub_self] at this
  have hpos : (0 : ℤ) < width T j + width T (j + 1) := by
    have := width_up (T := T) hj
    have : (0 : ℤ) < (width T (j + 1) : ℤ) := by exact_mod_cast (by omega : 0 < width T (j + 1))
    positivity
  have hk' : (2 - (k : ℤ)) ≠ 0 := by
    intro h0; apply hk; omega
  exact (mul_ne_zero hk' hpos.ne') this.symm

/-- In total, over `n` steps between empty ends: `lost - fed = (k - 2) * gates`. Any `k`, any widths. -/
theorem total_lost_sub_fed {k n : ℕ} {N Fd Ls : ℕ → ℕ} (hc : Conserves k N Fd Ls)
    (h0 : N 0 = 0) (hn : N n = 0) :
    (∑ j ∈ range n, Ls j : ℤ) - ∑ j ∈ range n, Fd j = ((k : ℤ) - 2) * ∑ j ∈ range n, N j := by
  have hs : ∑ j ∈ range n, N (j + 1) = ∑ j ∈ range n, N j := by
    have a := Finset.sum_range_succ N n
    have b := Finset.sum_range_succ' N n
    omega
  have e : ∀ j, (2 * N (j + 1) : ℤ) + Ls j = k * N j + Fd j := fun j => by exact_mod_cast hc j
  have : ∑ j ∈ range n, ((2 * N (j + 1) : ℤ) + Ls j) = ∑ j ∈ range n, ((k : ℤ) * N j + Fd j) :=
    Finset.sum_congr rfl fun j _ => e j
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at this
  have hs' : (∑ j ∈ range n, (N (j + 1) : ℤ)) = ∑ j ∈ range n, (N j : ℤ) := by exact_mod_cast hs
  rw [hs'] at this
  push_cast
  linarith

/-- The diamond for two in, two out (`k = 2`): fed 2 on every widening step, lost 2 on every
narrowing step, the loss at the mirror step equals the feed, and the totals are `2 (T+1)`. -/
theorem diamond_fed_lost {T : ℕ} {Fd Ls : ℕ → ℕ} (hc : Conserves 2 (width T) Fd Ls)
    (hL : ∀ j, j ≤ T → Ls j = 0) (hF : ∀ j, T + 1 ≤ j → Fd j = 0) :
    (∀ j, j ≤ T → Fd j = 2) ∧ (∀ j, T + 1 ≤ j → j ≤ 2 * T + 1 → Ls j = 2) ∧
    (∀ j, j ≤ T → Fd j = Ls (2 * T + 1 - j)) ∧
    ∑ j ∈ range (2 * T + 2), Fd j = 2 * (T + 1) ∧ ∑ j ∈ range (2 * T + 2), Ls j = 2 * (T + 1) := by
  have hFd : ∀ j, j ≤ T → Fd j = 2 := by
    intro j hj
    have h := hc j
    rw [hL j hj, width_up hj] at h
    omega
  have hLs : ∀ j, T + 1 ≤ j → j ≤ 2 * T + 1 → Ls j = 2 := by
    intro j h1 h2
    have h := hc j
    rw [hF j h1, width_down (T := T) h1 (by omega)] at h
    omega
  have hmir : ∀ j, j ≤ T → Fd j = Ls (2 * T + 1 - j) := by
    intro j hj
    rw [hFd j hj, hLs (2 * T + 1 - j) (by omega) (by omega)]
  have sF : ∑ j ∈ range (2 * T + 2), Fd j = 2 * (T + 1) := by
    have e : 2 * T + 2 = (T + 1) + (T + 1) := by omega
    rw [e, Finset.sum_range_add]
    have a : ∑ j ∈ range (T + 1), Fd j = ∑ j ∈ range (T + 1), 2 :=
      Finset.sum_congr rfl fun j hj => hFd j (by have := Finset.mem_range.1 hj; omega)
    have b : ∑ j ∈ range (T + 1), Fd (T + 1 + j) = 0 :=
      Finset.sum_eq_zero fun j _ => hF _ (by omega)
    rw [a, b]; simp; ring
  have sL : ∑ j ∈ range (2 * T + 2), Ls j = 2 * (T + 1) := by
    have e : 2 * T + 2 = (T + 1) + (T + 1) := by omega
    rw [e, Finset.sum_range_add]
    have a : ∑ j ∈ range (T + 1), Ls j = 0 :=
      Finset.sum_eq_zero fun j hj => hL j (by have := Finset.mem_range.1 hj; omega)
    have b : ∑ j ∈ range (T + 1), Ls (T + 1 + j) = ∑ j ∈ range (T + 1), 2 :=
      Finset.sum_congr rfl fun j hj => hLs _ (by omega)
        (by have := Finset.mem_range.1 hj; omega)
    rw [a, b]; simp; ring
  exact ⟨hFd, hLs, hmir, sF, sL⟩

/-- The plane diamond of BOT-251 (`T = 7`, 7 + 7 steps between the first and the last gate):
64 gates, widest layer 8, 16 fed ticks, 16 thrown wires. -/
theorem diamond_seven :
    (∑ j ∈ range 17, width 7 j = 64) ∧ width 7 8 = 8 ∧ 2 * (7 + 1) = 16 := by
  refine ⟨?_, ?_, rfl⟩
  · have := width_total 7
    simpa using this
  · decide

/-- The widening side by `HistoryTower.layer_count_N`: a layer of `t + 2` gates that reads, with
two reads a gate, every out wire of the `t + 1` gates before exactly twice, is fed exactly 2 ticks. -/
theorem widening_fed {T t F : ℕ} (ht : t ≤ T)
    (inp : Fin (width T (t + 1)) → Fin 2 → Option (Fin (width T t)))
    (hout : ∀ u : Fin (width T t),
      (Finset.univ.filter fun p : Fin (width T (t + 1)) × Fin 2 => inp p.1 p.2 = some u).card = 2)
    (hF : (Finset.univ.filter fun p : Fin (width T (t + 1)) × Fin 2 => inp p.1 p.2 = none).card
      = F) : F = 2 := by
  have h := TopDown.Cosmos.HistoryTower.layer_count_N (N := width T) (F := fun _ => F) (k := 2) t inp hout hF
  have := width_up (T := T) ht
  omega

/-- The narrowing side by `layer_count_lost`: a layer of `w` gates (fed nothing) reading the out wires
of `w + 1` gates, `2` slots a gate, has exactly `2` out wires read by no gate. -/
theorem narrowing_lost {T t : ℕ} (ht : T + 1 ≤ t) (ht2 : t ≤ 2 * T + 1)
    (inp : Fin (width T (t + 1)) → Fin 2 → Option (Fin (width T t)))
    (hle : ∀ u, reads inp u ≤ 2)
    (hF : (Finset.univ.filter fun p : Fin (width T (t + 1)) × Fin 2 => inp p.1 p.2 = none).card
      = 0) : lost 2 inp = 2 := by
  have h := layer_count_lost (k := 2) inp hle hF
  have := width_down (T := T) ht (by omega)
  omega

/-! ## 4. One-to-one with the tape -/

section Chain

variable (S : ℕ → Type) (E Z : ℕ → Type)

/-- The fed ticks of the first `n` steps, one `E j` a step. -/
def Fed : ℕ → Type
  | 0 => PUnit
  | n + 1 => Fed n × E n

variable {S E Z}

/-- All `n` steps in turn: carried wires and fed ticks to the final carried wires and the thrown
wires of every step. -/
def run (step : ∀ j, S j × E j → S (j + 1) × Z j) :
    ∀ n, S 0 × Fed E n → S n × Fed Z n
  | 0, p => (p.1, PUnit.unit)
  | n + 1, p =>
    let r := run step n (p.1, p.2.1)
    let q := step n (r.1, p.2.2)
    (q.1, (r.2, q.2))

/-- If every step is one-to-one, so is the whole run. -/
theorem chain_injective (step : ∀ j, S j × E j → S (j + 1) × Z j)
    (hs : ∀ j, Function.Injective (step j)) : ∀ n, Function.Injective (run step n) := by
  intro n
  induction n with
  | zero =>
    intro a b h
    obtain ⟨a1, a2⟩ := a
    obtain ⟨b1, b2⟩ := b
    have h' : a1 = b1 := (Prod.ext_iff.1 h).1
    subst h'
    rfl
  | succ n ih =>
    intro a b h
    obtain ⟨a1, a2, a3⟩ := a
    obtain ⟨b1, b2, b3⟩ := b
    have h1 : (step n ((run step n (a1, a2)).1, a3)).1 = (step n ((run step n (b1, b2)).1, b3)).1 :=
      (Prod.ext_iff.1 h).1
    have h23 := (Prod.ext_iff.1 h).2
    have h2 : (run step n (a1, a2)).2 = (run step n (b1, b2)).2 := (Prod.ext_iff.1 h23).1
    have h3 : (step n ((run step n (a1, a2)).1, a3)).2 = (step n ((run step n (b1, b2)).1, b3)).2 :=
      (Prod.ext_iff.1 h23).2
    have hq := hs n (Prod.ext h1 h3)
    have hq1 : (run step n (a1, a2)).1 = (run step n (b1, b2)).1 := (Prod.ext_iff.1 hq).1
    have hq2 : a3 = b3 := (Prod.ext_iff.1 hq).2
    have this := ih (Prod.ext hq1 h2)
    have e1 : a1 = b1 := congrArg Prod.fst this
    have e2 : a2 = b2 := congrArg Prod.snd this
    subst e1; subst e2; subst hq2
    rfl

end Chain

section BitChain

/-- Bit strings of a given length. -/
abbrev Bits (c : ℕ) : Type := Fin c → Bool

theorem finite_fed (f : ℕ → ℕ) : ∀ n, Finite (Fed (fun j => Bits (f j)) n) := by
  intro n
  induction n with
  | zero => exact inferInstanceAs (Finite PUnit)
  | succ n ih =>
    haveI := ih
    exact inferInstanceAs (Finite (Fed (fun j => Bits (f j)) n × Bits (f n)))

theorem card_fed (f : ℕ → ℕ) (n : ℕ) : Nat.card (Fed (fun j => Bits (f j)) n) = 2 ^ ∑ j ∈ range n, f j := by
  induction n with
  | zero => simp [Fed]
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_add, ← ih]
    change Nat.card (Fed (fun j => Bits (f j)) n × Bits (f n)) = Nat.card (Fed (fun j => Bits (f j)) n) * 2 ^ f n
    rw [Nat.card_prod]
    simp [Bits, Nat.card_fun]

/-- A diamond (or any frame) whose steps carry `c j` wires, feed `f j` ticks and throw `l j` wires, is
one-to-one when each step is. If it starts and ends with no carried wires and the fed ticks and
thrown wires are equally many, it is a bijection of bit strings. -/
theorem bit_chain_bijective (c f l : ℕ → ℕ) (n : ℕ) (h0 : c 0 = 0) (hn : c n = 0)
    (hsum : ∑ j ∈ range n, f j = ∑ j ∈ range n, l j)
    (step : ∀ j, Bits (c j) × Bits (f j) → Bits (c (j + 1)) × Bits (l j))
    (hs : ∀ j, Function.Injective (step j)) :
    Function.Bijective (run (S := fun j => Bits (c j)) (E := fun j => Bits (f j))
      (Z := fun j => Bits (l j)) step n) := by
  have hi := chain_injective (S := fun j => Bits (c j)) (E := fun j => Bits (f j))
    (Z := fun j => Bits (l j)) step hs n
  have hc0 : Nat.card (Bits (c 0)) = 1 := by simp [Bits, Nat.card_fun, h0]
  have hcn : Nat.card (Bits (c n)) = 1 := by simp [Bits, Nat.card_fun, hn]
  haveI := finite_fed l n
  refine hi.bijective_of_nat_card_le ?_
  rw [Nat.card_prod, Nat.card_prod, card_fed, card_fed, hc0, hcn, hsum]

end BitChain

/-- The diamond as a whole, for two in and two out (`k = 2`): the layer steps carry `2 N_j` wires,
feed `2` ticks on the widening side and throw `2` wires on the narrowing side; if each step is
one-to-one, the whole run from the `2(T+1)` fed ticks to the `2(T+1)` thrown wires is a bijection. -/
theorem diamond_one_to_one (T : ℕ)
    (step : ∀ j, Bits (2 * width T j) × Bits (if j ≤ T then 2 else 0) →
      Bits (2 * width T (j + 1)) × Bits (if j ≤ T then 0 else 2))
    (hs : ∀ j, Function.Injective (step j)) :
    Function.Bijective (run (S := fun j => Bits (2 * width T j))
      (E := fun j => Bits (if j ≤ T then 2 else 0)) (Z := fun j => Bits (if j ≤ T then 0 else 2))
      step (2 * T + 2)) := by
  refine bit_chain_bijective (fun j => 2 * width T j) (fun j => if j ≤ T then 2 else 0)
    (fun j => if j ≤ T then 0 else 2) (2 * T + 2) (by simp [width_zero]) (by simp [width_end]) ?_
    step hs
  have e : 2 * T + 2 = (T + 1) + (T + 1) := by omega
  have sf : ∑ j ∈ range (2 * T + 2), (if j ≤ T then 2 else 0) = 2 * (T + 1) := by
    rw [e, Finset.sum_range_add]
    have a : ∑ j ∈ range (T + 1), (if j ≤ T then 2 else 0) = ∑ j ∈ range (T + 1), 2 :=
      Finset.sum_congr rfl fun j hj => if_pos (by have := Finset.mem_range.1 hj; omega)
    have b : ∑ j ∈ range (T + 1), (if T + 1 + j ≤ T then 2 else 0) = 0 :=
      Finset.sum_eq_zero fun j _ => if_neg (by omega)
    rw [a, b]; simp; ring
  have sl : ∑ j ∈ range (2 * T + 2), (if j ≤ T then 0 else 2) = 2 * (T + 1) := by
    rw [e, Finset.sum_range_add]
    have c : ∑ j ∈ range (T + 1), (if j ≤ T then 0 else 2) = 0 :=
      Finset.sum_eq_zero fun j hj => if_pos (by have := Finset.mem_range.1 hj; omega)
    have d : ∑ j ∈ range (T + 1), (if T + 1 + j ≤ T then 0 else 2) = ∑ j ∈ range (T + 1), 2 :=
      Finset.sum_congr rfl fun j _ => if_neg (by omega)
    rw [c, d]; simp; ring
  rw [sf, sl]

end TopDown.Floor.DiamondFrame
