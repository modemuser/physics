import Mathlib
import TopDown.Cosmos.HistoryTower
import TopDown.Floor.GateOfThree

/-!
# How a graph of nodes of three grows, and what a closed cycle must throw away (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** COS-058
**Shows:**
- `three_law`: for a layered graph of nodes of three with every wire read exactly once, `2 N(t+1) = 3 N(t) + F(t)` (from `layer_count_N`).
- `fed_parity`, `no_feed_even`: then `F(t)` and `N(t)` have the same parity. With no fed read the layer has an even number of nodes and `N(t+1) = 3 N(t) / 2`.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Cosmos.GrowthByGateOfThree

open TopDown.Cosmos.HistoryTower

/-! ## 1. The layer law for gates of three -/

/-- Gates each reading two wires, each earlier gate handing on three wires each read exactly once,
`F` reads fed from outside: `2 N(t+1) = 3 N(t) + F(t)`. -/
theorem three_law {N F : ℕ → ℕ} (t : ℕ)
    (inp : Fin (N (t + 1)) → Fin 2 → Option (Fin (N t)))
    (hout : ∀ u : Fin (N t),
      (Finset.univ.filter fun p : Fin (N (t + 1)) × Fin 2 => inp p.1 p.2 = some u).card = 3)
    (hF : (Finset.univ.filter fun p : Fin (N (t + 1)) × Fin 2 => inp p.1 p.2 = none).card = F t) :
    2 * N (t + 1) = 3 * N t + F t :=
  layer_count_N t inp hout hF

/-- Fed reads and gates have the same parity. -/
theorem fed_parity {n n' F : ℕ} (h : 2 * n' = 3 * n + F) : F % 2 = n % 2 := by omega

/-- With nothing fed the layer is even and the next is three halves of it. -/
theorem no_feed_even {n n' : ℕ} (h : 2 * n' = 3 * n + 0) : 2 ∣ n ∧ n' = 3 * (n / 2) := by
  omega

/-- A one-line step of pure growth: `2^T N(T) = 3^T N(0)` from offset `a`. -/
theorem grow_from {N : ℕ → ℕ} (a : ℕ) :
    ∀ T, (∀ t, t < T → 2 * N (a + t + 1) = 3 * N (a + t)) → 2 ^ T * N (a + T) = 3 ^ T * N a := by
  intro T
  induction T with
  | zero => intro _; simp
  | succ T ih =>
    intro h
    have h1 := ih (fun t ht => h t (by omega))
    have h2 := h T (by omega)
    have e : a + (T + 1) = a + T + 1 := by omega
    rw [e, pow_succ, pow_succ]
    calc 2 ^ T * 2 * N (a + T + 1) = 2 ^ T * (2 * N (a + T + 1)) := by ring
      _ = 2 ^ T * (3 * N (a + T)) := by rw [h2]
      _ = 3 * (2 ^ T * N (a + T)) := by ring
      _ = 3 * (3 ^ T * N a) := by rw [h1]
      _ = 3 ^ T * 3 * N a := by ring

/-- No feeding for `T` layers: `2^T N(T) = 3^T N(0)`, hence `2^T ∣ N(0)`. -/
theorem pure_growth_power {N F : ℕ → ℕ} (T : ℕ)
    (hN : ∀ t, 2 * N (t + 1) = 3 * N t + F t) (hF : ∀ t, t < T → F t = 0) :
    2 ^ T * N T = 3 ^ T * N 0 := by
  have := grow_from (N := N) 0 T (fun t ht => by
    have := hN (0 + t); have := hF (0 + t) (by omega); simpa [*] using hN (0 + t))
  simpa using this

theorem pure_growth_needs_power_of_two {N F : ℕ → ℕ} (T : ℕ)
    (hN : ∀ t, 2 * N (t + 1) = 3 * N t + F t) (hF : ∀ t, t < T → F t = 0) :
    2 ^ T ∣ N 0 := by
  have h := pure_growth_power T hN hF
  have hc : Nat.Coprime (2 ^ T) (3 ^ T) := Nat.Coprime.pow _ _ (by norm_num)
  exact hc.dvd_of_dvd_mul_left ⟨N T, by linarith⟩

/-- From one gate the first layer needs an odd, so positive, number of fed reads. -/
theorem from_one_gate_needs_feed {N F : ℕ → ℕ} (h0 : N 0 = 1)
    (hN : ∀ t, 2 * N (t + 1) = 3 * N t + F t) : F 0 % 2 = 1 ∧ 1 ≤ F 0 := by
  have := hN 0
  omega

/-- Pure `3/2` growth from one gate is impossible for any number `T ≥ 1` of layers. -/
theorem no_pure_growth_from_one {N F : ℕ → ℕ} (h0 : N 0 = 1)
    (hN : ∀ t, 2 * N (t + 1) = 3 * N t + F t) (T : ℕ) (hT : 1 ≤ T) :
    ¬ ∀ t, t < T → F t = 0 := by
  intro hF
  have := from_one_gate_needs_feed h0 hN
  have := hF 0 (by omega)
  omega

/-! ## 2. The least feeding and the first ten layers -/

/-- The layer sizes under the least feeding (`F = N mod 2`), from one gate: `ceil (3 N / 2)`. -/
def minN : ℕ → ℕ
  | 0 => 1
  | t + 1 => (3 * minN t + 1) / 2

theorem minN_law (t : ℕ) : 2 * minN (t + 1) = 3 * minN t + minN t % 2 := by
  show 2 * ((3 * minN t + 1) / 2) = _
  omega

theorem minN_unique {N F : ℕ → ℕ} (h0 : N 0 = 1) (hN : ∀ t, 2 * N (t + 1) = 3 * N t + F t)
    (hF : ∀ t, F t ≤ 1) : ∀ t, N t = minN t := by
  intro t
  induction t with
  | zero => simpa [minN] using h0
  | succ t ih =>
    have := hN t
    have := hF t
    show N (t + 1) = (3 * minN t + 1) / 2
    rw [← ih]
    omega

theorem minN_first_ten : (List.range 10).map minN = [1, 2, 3, 5, 8, 12, 18, 27, 41, 62] := by
  decide

theorem minN_feeds_first_ten :
    (List.range 10).map (fun t => minN t % 2) = [1, 0, 1, 1, 0, 0, 0, 1, 1, 0] := by
  decide

/-! ## 3. The long-run rate -/

theorem layer_ratio_step {n n' F : ℕ} (h : 2 * n' = 3 * n + F) (hF : F ≤ 1) :
    3 * n ≤ 2 * n' ∧ 2 * n' ≤ 3 * n + 1 := by omega

/-- `N(t)` lies between `(3/2)^t` and `2 (3/2)^t`: the rate is `3/2` a layer. -/
theorem growth_bounds {N F : ℕ → ℕ} (h0 : N 0 = 1)
    (hN : ∀ t, 2 * N (t + 1) = 3 * N t + F t) (hF : ∀ t, F t ≤ 1) :
    ∀ t, 3 ^ t ≤ 2 ^ t * N t ∧ 2 ^ t * (N t + 1) ≤ 2 * 3 ^ t := by
  intro t
  induction t with
  | zero => simp [h0]
  | succ t ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have h := hN t
    have hf := hF t
    have l1 : 3 * N t ≤ 2 * N (t + 1) := by omega
    have l2 : 2 * (N (t + 1) + 1) ≤ 3 * (N t + 1) := by omega
    constructor
    · calc 3 ^ (t + 1) = 3 * 3 ^ t := by ring
        _ ≤ 3 * (2 ^ t * N t) := Nat.mul_le_mul_left _ ih1
        _ = 2 ^ t * (3 * N t) := by ring
        _ ≤ 2 ^ t * (2 * N (t + 1)) := Nat.mul_le_mul_left _ l1
        _ = 2 ^ (t + 1) * N (t + 1) := by ring
    · calc 2 ^ (t + 1) * (N (t + 1) + 1) = 2 ^ t * (2 * (N (t + 1) + 1)) := by ring
        _ ≤ 2 ^ t * (3 * (N t + 1)) := Nat.mul_le_mul_left _ l2
        _ = 3 * (2 ^ t * (N t + 1)) := by ring
        _ ≤ 3 * (2 * 3 ^ t) := Nat.mul_le_mul_left _ ih2
        _ = 2 * 3 ^ (t + 1) := by ring

/-! ## 4. What the seam must throw away -/

/-- After `L` layers with nothing fed the roof hands on `3 N(L)` wires; the floor reads `2 N(0)`.
At least `N(0)` wires are unread. -/
theorem cycle_wires_lost {N : ℕ → ℕ} (L : ℕ)
    (h : ∀ t, t < L → 2 * N (t + 1) = 3 * N t) : N 0 ≤ N L ∧ N 0 ≤ 3 * N L - 2 * N 0 := by
  have mono : ∀ T, T ≤ L → N 0 ≤ N T := by
    intro T
    induction T with
    | zero => intro _; exact le_refl _
    | succ T ih =>
      intro hT
      have := ih (by omega)
      have := h T (by omega)
      omega
  have := mono L le_rfl
  exact ⟨this, by omega⟩

/-- A cycle of gates of three alone never returns to its own count. -/
theorem no_ring_return {N : ℕ → ℕ} (L : ℕ) (hL : 1 ≤ L) (h : ∀ t, t < L → 2 * N (t + 1) = 3 * N t)
    (hpos : 0 < N 0) : N L ≠ N 0 := by
  intro heq
  have e := grow_from (N := N) 0 L (fun t ht => by simpa using h t ht)
  simp only [Nat.zero_add] at e
  rw [heq] at e
  have e2 : 2 ^ L = 3 ^ L := Nat.eq_of_mul_eq_mul_right hpos e
  have : 2 ^ L < 3 ^ L := Nat.pow_lt_pow_left (by norm_num) (by omega)
  omega

/-- `m` layers of gates of three then `s` layers of plain NORs (two in, one out), nothing fed,
every wire read once: the count never returns. -/
theorem plain_seam_no_return {N : ℕ → ℕ} (m s : ℕ)
    (h3 : ∀ t, t < m → 2 * N (t + 1) = 3 * N t)
    (h1 : ∀ t, t < s → 2 * N (m + t + 1) = N (m + t)) (hpos : 0 < N 0) :
    N (m + s) = N 0 → m = 0 ∧ s = 0 := by
  intro heq
  have e3 := grow_from (N := N) 0 m (fun t ht => by simpa using h3 t ht)
  simp only [Nat.zero_add] at e3
  have e1 : ∀ T, T ≤ s → 2 ^ T * N (m + T) = N m := by
    intro T
    induction T with
    | zero => intro _; simp
    | succ T ih =>
      intro hT
      have a := ih (by omega)
      have b := h1 T (by omega)
      have : m + (T + 1) = m + T + 1 := by omega
      rw [this, pow_succ]
      calc 2 ^ T * 2 * N (m + T + 1) = 2 ^ T * (2 * N (m + T + 1)) := by ring
        _ = 2 ^ T * N (m + T) := by rw [b]
        _ = N m := a
  have es := e1 s le_rfl
  rw [heq] at es
  -- N m * ... : 2^s N 0 = N m and 2^m N m = 3^m N 0
  have key : 2 ^ (m + s) * N 0 = 3 ^ m * N 0 := by
    calc 2 ^ (m + s) * N 0 = 2 ^ m * (2 ^ s * N 0) := by ring
      _ = 2 ^ m * N m := by rw [es]
      _ = 3 ^ m * N 0 := e3
  have e2 : 2 ^ (m + s) = 3 ^ m := Nat.eq_of_mul_eq_mul_right hpos key
  have hodd : Odd (3 ^ m) := Odd.pow (by decide)
  by_contra hne
  have hpos2 : 0 < m + s := by omega
  have heven : Even (2 ^ (m + s)) := (Nat.even_pow.2 ⟨by decide, by omega⟩)
  rw [e2] at heven
  exact (Nat.not_even_iff_odd.2 hodd) heven

/-- The tower's eight floors as a size check only: eight layers from `256` gates, nothing fed. -/
theorem seam_example_eight : 3 * (3 ^ 8 * (256 / 2 ^ 8)) - 2 * 256 = 19171 := by norm_num

end TopDown.Cosmos.GrowthByGateOfThree
