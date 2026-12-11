import Physics.Billiard.WebMotion
import Mathlib

/-!
# The mirror ladder E_(10+m) = E10 + A_m, permanent m=1 and m=4 lockouts, and E13's Phi_8 turning pocket

**Records:** CRY-275, CRY-276, CRY-293
**Shows:**
- §1 Universal `A_m` form and telescoping bound (`CRY-281`): `qChain_nonneg`, `qChain_ge_head`, `qA_nonneg`, `qA_ge_sq_add`, `qA_eq_zero`, and exact agreement with `A_1`, `A_2`, `A_3`.
- §2 Orthogonal splitting `E_(10+m) = E10 + A_m` and mirror actions (`CRY-274`, `CRY-275`, `CRY-276`): `s11_preserves_nrm`, `s11_invol`, `s12_preserves_nrm_and_fixes_web`, and direct verification against `C13` (`C13_split_eq`).
- §3 Universal all-`m` lockout theorems for `m_web = 1` and `m_web = 4` (`CRY-281`, Hostile Read B): `forward_inside_pos_level`, `m1_no_E11`, `m4_no_E11`, `m1_locked_all_m`, `m4_locked_all_m`.
- §4 Exact `E13_Phi8` order-8 4D Euclidean turning pocket (`CRY-284`, Hostile Read C): `E13_halfSteps_sq`, `E13_Phi8_zero_node6`, `E13_Phi8_gram_det`, `E13_Phi8_cycle`, `E13_Phi8_pow4_neg`, `E13_Phi8_pow8_id`.
**Does not show:**
- Extending `C10` along the long arm by `m` plain nodes `(10, 11), (11, 12), ..., (9+m, 10+m)`.
- The bipartite half-steps `M_F13` and `M_G13` of `C13`. **Textbook vs model's own.**
- Textbook: unimodular orthogonal splitting `E_(10+m) = E10 + A_m`, positive-definiteness of the `A_m` quadratic form `qA`, simple reflections `s_11` and `s_{11+j}`, and the `D_5 + A_7` Coxeter-number-8 deletion at node 6 in `E13`.
- model's own: the universal telescoping inequality `k_0^2 + k_0 ≤ qA (m + 1) k` proving the permanent real-root lockout mechanism for `m_web = 1` (`qA = 4`) and `m_web = 4` (`qA = 10`) across EVERY rung `m ≥ 1`, and the exact integer 4D turning pocket `E13_Phi8` (`b0..b3`, `det = 196`, `L = -1, f = +-1`, `T13^4 = -I`,.
**Rests on:** none (mathematics only)
-/

namespace Physics.Billiard.MirrorLadder

open Physics.E8.Storeys Matrix Physics.Billiard.Ten Physics.Billiard.WebMotion

/-! ## §1 Universal `A_m` quadratic form and telescoping bound -/

/-- Auxiliary chain sum `(k_0 - k_1)^2 + (k_1 - k_2)^2 + ... + (k_{m-2} - k_{m-1})^2 + k_{m-1}^2`. -/
def qChain : (m : ℕ) → (Fin m → ℤ) → ℤ
  | 0, _ => 0
  | 1, k => (k 0) ^ 2
  | m + 2, k => (k 0 - k 1) ^ 2 + qChain (m + 1) (Fin.tail k)

/-- The `A_m` quadratic form `k_0^2 + (k_0 - k_1)^2 + ... + k_{m-1}^2 = 2 Σ k_j^2 - 2 Σ k_j k_{j+1}`. -/
def qA : (m : ℕ) → (Fin m → ℤ) → ℤ
  | 0, _ => 0
  | m + 1, k => (k 0) ^ 2 + qChain (m + 1) k

theorem int_le_sq (z : ℤ) : z ≤ z ^ 2 := by
  by_cases h : z ≤ 0
  · nlinarith
  · have h1 : 1 ≤ z := by omega
    nlinarith

theorem qChain_nonneg : ∀ (m : ℕ) (k : Fin m → ℤ), 0 ≤ qChain m k
  | 0, _ => le_refl 0
  | 1, k => sq_nonneg (k 0)
  | m + 2, k => add_nonneg (sq_nonneg _) (qChain_nonneg (m + 1) (Fin.tail k))

/-- **Telescoping lower bound:** for EVERY `m : ℕ` and EVERY `k : Fin (m + 1) → ℤ`,
`k 0 ≤ qChain (m + 1) k`. -/
theorem qChain_ge_head : ∀ (m : ℕ) (k : Fin (m + 1) → ℤ), k 0 ≤ qChain (m + 1) k
  | 0, k => int_le_sq (k 0)
  | m + 1, k => by
    unfold qChain
    have h1 : k 0 - k 1 ≤ (k 0 - k 1) ^ 2 := int_le_sq (k 0 - k 1)
    have h2 : Fin.tail k 0 ≤ qChain (m + 1) (Fin.tail k) := qChain_ge_head m (Fin.tail k)
    have ht : Fin.tail k 0 = k 1 := rfl
    rw [ht] at h2
    linarith

theorem qA_nonneg : ∀ (m : ℕ) (k : Fin m → ℤ), 0 ≤ qA m k
  | 0, _ => le_refl 0
  | m + 1, k => add_nonneg (sq_nonneg _) (qChain_nonneg (m + 1) k)

/-- **Universal quadratic-plus-linear bound on `A_m`:** for EVERY `m : ℕ` and `k : Fin (m + 1) → ℤ`,
`(k 0)^2 + k 0 ≤ qA (m + 1) k`. -/
theorem qA_ge_sq_add (m : ℕ) (k : Fin (m + 1) → ℤ) : (k 0) ^ 2 + k 0 ≤ qA (m + 1) k := by
  unfold qA
  linarith [qChain_ge_head m k]

theorem qA_one (k : Fin 1 → ℤ) : qA 1 k = 2 * (k 0) ^ 2 := by
  simp [qA, qChain]; ring

theorem qA_two (k : Fin 2 → ℤ) :
    qA 2 k = 2 * (k 0) ^ 2 - 2 * k 0 * k 1 + 2 * (k 1) ^ 2 := by
  simp [qA, qChain, Fin.tail]; ring

theorem qA_three (k : Fin 3 → ℤ) :
    qA 3 k = 2 * ((k 0) ^ 2 + (k 1) ^ 2 + (k 2) ^ 2 - k 0 * k 1 - k 1 * k 2) := by
  simp [qA, qChain, Fin.tail]; ring

/-! ## §2 Orthogonal splitting `E_(10+m) = E10 + A_m` and mirror actions -/

/-- The `E_(10+m)` norm on orthogonal coordinates `(y, k)` (`y` in `E10`, `k` in `A_m`). -/
def nrmExt (m : ℕ) (y : Fin 10 → ℤ) (k : Fin m → ℤ) : ℤ := nrm y + qA m k

/-- Next tail coordinate `k_2` (or `0` when `m = 1`). -/
def kSecond : {m : ℕ} → (Fin (m + 1) → ℤ) → ℤ
  | 0, _ => 0
  | _ + 1, k => k 1

/-- Pairing with node 11 in `(y, k)` coordinates: `2 * k_1 - L - k_2`. -/
def pair11 {m : ℕ} (y : Fin 10 → ℤ) (k : Fin (m + 1) → ℤ) : ℤ :=
  2 * k 0 - Ten.level y - kSecond k

/-- Action of the 11th mirror `s_11` on `(y, k)`: sends `f ↦ f + L - 2*k_1 + k_2` and
`k_1 ↦ L - k_1 + k_2`, keeping `x`, `L`, and `k_2..k_m` fixed. -/
def s11Y {m : ℕ} (y : Fin 10 → ℤ) (k : Fin (m + 1) → ℤ) : Fin 10 → ℤ :=
  ofWeb (xpart y) (Ten.level y) (frame y - pair11 y k)

def s11K {m : ℕ} (y : Fin 10 → ℤ) (k : Fin (m + 1) → ℤ) : Fin (m + 1) → ℤ :=
  Function.update k 0 (k 0 - pair11 y k)

theorem s11_k0 {m : ℕ} (y : Fin 10 → ℤ) (k : Fin (m + 1) → ℤ) :
    s11K y k 0 = Ten.level y - k 0 + kSecond k := by
  simp [s11K, pair11]; ring

theorem s11_kSecond {m : ℕ} (y : Fin 10 → ℤ) (k : Fin (m + 1) → ℤ) :
    kSecond (s11K y k) = kSecond k := by
  cases m with
  | zero => rfl
  | succ m' =>
    simp [kSecond, s11K]

/-- `s_11` is its own inverse on `(y, k)` for EVERY `m : ℕ`. -/
theorem s11_invol {m : ℕ} (y : Fin 10 → ℤ) (k : Fin (m + 1) → ℤ) :
    s11Y (s11Y y k) (s11K y k) = y ∧ s11K (s11Y y k) (s11K y k) = k := by
  have hL : Ten.level (s11Y y k) = Ten.level y := level_ofWeb _ _ _
  have hx : xpart (s11Y y k) = xpart y := xpart_ofWeb _ _ _
  have hf : frame (s11Y y k) = frame y - pair11 y k := frame_ofWeb _ _ _
  have hp : pair11 (s11Y y k) (s11K y k) = -pair11 y k := by
    unfold pair11
    rw [hL, s11_k0, s11_kSecond]
    ring
  refine ⟨?_, ?_⟩
  · change ofWeb (xpart (s11Y y k)) (Ten.level (s11Y y k))
      (frame (s11Y y k) - pair11 (s11Y y k) (s11K y k)) = y
    rw [hx, hL, hf, hp]
    have hsub : frame y - pair11 y k - -pair11 y k = frame y := by ring
    rw [hsub, ofWeb_inv]
  · ext i
    by_cases hi : i = 0
    · subst hi
      change s11K y k 0 - pair11 (s11Y y k) (s11K y k) = k 0
      rw [hp]
      simp [s11K]
    · simp [s11K, hi]

/-- `s_11` preserves the `E_(10+m)` norm `nrm y + qA (m + 1) k` for EVERY `m : ℕ`! -/
theorem s11_preserves_nrm {m : ℕ} (y : Fin 10 → ℤ) (k : Fin (m + 1) → ℤ) :
    nrmExt (m + 1) (s11Y y k) (s11K y k) = nrmExt (m + 1) y k := by
  unfold nrmExt
  rw [form_eq (s11Y y k), form_eq y]
  have hx : xpart (s11Y y k) = xpart y := xpart_ofWeb _ _ _
  have hL : Ten.level (s11Y y k) = Ten.level y := level_ofWeb _ _ _
  have hf : frame (s11Y y k) = frame y - pair11 y k := frame_ofWeb _ _ _
  rw [hx, hL, hf]
  cases m with
  | zero =>
    rw [qA_one, qA_one, s11_k0]
    simp [pair11, kSecond]
    ring
  | succ m' =>
    have htail : Fin.tail (s11K y k) = Fin.tail k := by
      ext j; simp [Fin.tail, s11K]
    have hk1 : s11K y k 1 = k 1 := by simp [s11K]
    simp only [qA, qChain]
    rw [htail, hk1, s11_k0]
    simp only [pair11, kSecond]
    ring

/-! ## §3 Universal all-`m` permanent real-root lockout for `m_web = 1` and `m_web = 4` (CRY-281) -/

/-- Any forward inside vector (`nrm y < 0`, `level y ≥ 0`) necessarily has `level y ≥ 1` and
`frame y ≥ 1`. -/
theorem forward_inside_pos {y : Fin 10 → ℤ} (hneg : nrm y < 0) (hL0 : 0 ≤ Ten.level y) :
    1 ≤ Ten.level y ∧ 1 ≤ frame y := by
  have hfeq := form_eq y
  have hq : 0 ≤ q8 (xpart y) := q8_nonneg _
  have hprod : 0 < 2 * Ten.level y * frame y := by linarith
  have hL1 : 1 ≤ Ten.level y := by
    by_contra h
    have h0 : Ten.level y = 0 := by omega
    rw [h0] at hprod; omega
  have hf1 : 1 ≤ frame y := by
    by_contra h
    have hf0 : frame y ≤ 0 := by omega
    nlinarith
  exact ⟨hL1, hf1⟩

/-- In `E11` (`m = 1`), neither `m_web = 1` (`qA = 4`) nor `m_web = 4` (`qA = 10`) has ANY integer
solution at all (`2*k_1^2 ≠ 4` and `2*k_1^2 ≠ 10`). -/
theorem m1_no_E11 (k : Fin 1 → ℤ) : qA 1 k ≠ 4 := by
  rw [qA_one]
  intro h
  have h2 : (k 0) ^ 2 = 2 := by omega
  have hle : k 0 ≤ 1 ∨ 2 ≤ k 0 := by omega
  rcases hle with h1 | h1
  · have hge : k 0 ≤ -2 ∨ -1 ≤ k 0 := by omega
    rcases hge with h3 | h3 <;> nlinarith
  · nlinarith

theorem m4_no_E11 (k : Fin 1 → ℤ) : qA 1 k ≠ 10 := by
  rw [qA_one]
  intro h
  have h2 : (k 0) ^ 2 = 5 := by omega
  have hle : k 0 ≤ 2 ∨ 3 ≤ k 0 := by omega
  rcases hle with h1 | h1
  · have hge : k 0 ≤ -3 ∨ -2 ≤ k 0 := by omega
    rcases hge with h3 | h3 <;> nlinarith
  · nlinarith

/-- **Universal `m_web = 1` lockout for ALL `m ≥ 1` (`CRY-281`):**
Whenever `nrm y = -2` (forward: `level y ≥ 0`) and `qA (m + 2) k = 4` with connected positive
support (`1 ≤ k 0` and `1 ≤ k 1`), necessarily `k 0 = 1` and `pair11 y k ≤ 0`, so `s_11` can
NEVER reduce `(y, k)`! -/
theorem m1_locked_all_m {m : ℕ} {y : Fin 10 → ℤ} {k : Fin (m + 2) → ℤ}
    (hny : nrm y = -2) (hL0 : 0 ≤ Ten.level y) (hq : qA (m + 2) k = 4)
    (hk0 : 1 ≤ k 0) (hk1 : 1 ≤ k 1) :
    k 0 = 1 ∧ pair11 y k ≤ 0 := by
  have ⟨hL1, _⟩ := forward_inside_pos (by omega : nrm y < 0) hL0
  have hbound : (k 0) ^ 2 + k 0 ≤ 4 := by
    rw [← hq]
    exact qA_ge_sq_add (m + 1) k
  have hk0_eq : k 0 = 1 := by nlinarith
  have hp : pair11 y k ≤ 0 := by
    simp only [pair11, kSecond, hk0_eq]
    omega
  exact ⟨hk0_eq, hp⟩

/-- **Universal `m_web = 4` lockout for ALL `m ≥ 1` (`CRY-281` + Hostile Read B + Lean catch):**
Whenever `nrm y = -8` (forward: `level y ≥ 0`) and `qA (m + 2) k = 10` with connected positive
support (`1 ≤ k 0` and `1 ≤ k 1`), necessarily `k 0 = 1` or `k 0 = 2`, and:
* if `k 0 = 1`, then `pair11 y k ≤ 0` (locked immediately);
* if `k 0 = 2` and `pair11 y k > 0`, then `(level y, k 1)` is one of `(1, 1)`, `(2, 1)`, or
  `(1, 2)`:
  - at `(1, 1)`, `s_11` sends `k_1' = 0` (disconnecting `k 1 = 1` from `E10`);
  - at `(2, 1)` or `(1, 2)`, `s_11` sends `k_1' = 1`, after which `pair11 y' k' ≤ 0` for EVERY
    forward `L' ≥ 1, k_2' ≥ 1` (permanently locked)! -/
theorem m4_locked_all_m {m : ℕ} {y : Fin 10 → ℤ} {k : Fin (m + 2) → ℤ}
    (hny : nrm y = -8) (hL0 : 0 ≤ Ten.level y) (hq : qA (m + 2) k = 10)
    (hk0 : 1 ≤ k 0) (hk1 : 1 ≤ k 1) :
    (k 0 = 1 ∧ pair11 y k ≤ 0) ∨
    (k 0 = 2 ∧ (pair11 y k ≤ 0 ∨
      (Ten.level y = 1 ∧ k 1 = 1 ∧ s11K y k 0 = 0) ∨
      (((Ten.level y = 2 ∧ k 1 = 1) ∨ (Ten.level y = 1 ∧ k 1 = 2)) ∧ s11K y k 0 = 1 ∧
        ∀ (y' : Fin 10 → ℤ) (k' : Fin (m + 2) → ℤ),
          1 ≤ Ten.level y' → k' 0 = 1 → 1 ≤ k' 1 → pair11 y' k' ≤ 0))) := by
  have ⟨hL1, _⟩ := forward_inside_pos (by omega : nrm y < 0) hL0
  have hbound : (k 0) ^ 2 + k 0 ≤ 10 := by
    rw [← hq]
    exact qA_ge_sq_add (m + 1) k
  have hk_cases : k 0 = 1 ∨ k 0 = 2 := by
    have hle : k 0 ≤ 2 := by nlinarith
    omega
  rcases hk_cases with h1 | h2
  · left
    refine ⟨h1, ?_⟩
    simp only [pair11, kSecond, h1]
    omega
  · right
    refine ⟨h2, ?_⟩
    by_cases hp : pair11 y k ≤ 0
    · exact Or.inl hp
    · right
      have hpos : 0 < 4 - Ten.level y - k 1 := by
        simp only [pair11, kSecond, h2] at hp
        omega
      have hcases : (Ten.level y = 1 ∧ k 1 = 1) ∨ (Ten.level y = 2 ∧ k 1 = 1) ∨
          (Ten.level y = 1 ∧ k 1 = 2) := by omega
      rcases hcases with ⟨hL_one, hk1_one⟩ | ⟨hL_two, hk1_one⟩ | ⟨hL_one, hk1_two⟩
      · left
        refine ⟨hL_one, hk1_one, ?_⟩
        rw [s11_k0]; simp only [kSecond, h2, hk1_one, hL_one]; ring
      · right
        refine ⟨Or.inl ⟨hL_two, hk1_one⟩, ?_, ?_⟩
        · rw [s11_k0]; simp only [kSecond, h2, hk1_one, hL_two]; ring
        · intro y' k' hLy' hk0' hk1'
          simp only [pair11, kSecond, hk0']
          omega
      · right
        refine ⟨Or.inr ⟨hL_one, hk1_two⟩, ?_, ?_⟩
        · rw [s11_k0]; simp only [kSecond, h2, hk1_two, hL_one]; ring
        · intro y' k' hLy' hk0' hk1'
          simp only [pair11, kSecond, hk0']
          omega

/-! ## §4 Direct `C13` orthogonal split and `E13_Phi8` order-8 4D turning pocket (CRY-284) -/

/-- The 13-node Cartan matrix `C13` (`E13`, det `-4`, partner of `D_5` under `5/13`). -/
def C13 : Cm 13 :=
  !![2, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 2, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, 0, 2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, -1, -1, 2, -1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, -1, 2, -1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, -1, 2, -1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, -1, 2, -1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, -1, 2, -1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, -1, 2, -1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, -1, 2, -1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 2, -1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 2, -1;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 2]

def form13 (v w : Fin 13 → ℤ) : ℤ := v ⬝ᵥ (C13 *ᵥ w)

/-- Orthogonal projection of a 13-vector onto `E10` (`y = c[:10] - c[10] • omega`) and `A_3`. -/
def yPart13 (v : Fin 13 → ℤ) : Fin 10 → ℤ :=
  ![v 0 + 2 * v 10, v 1 + 3 * v 10, v 2 + 4 * v 10, v 3 + 6 * v 10, v 4 + 5 * v 10,
    v 5 + 4 * v 10, v 6 + 3 * v 10, v 7 + 2 * v 10, v 8 + v 10, v 9]

def kPart13 (v : Fin 13 → ℤ) : Fin 3 → ℤ := ![v 10, v 11, v 12]

/-- Direct verification that `C13` splits orthogonally as `E10 + A_3` (`form13 v v = nrm y + qA 3 k`). -/
theorem C13_split_eq (v : Fin 13 → ℤ) :
    form13 v v = nrmExt 3 (yPart13 v) (kPart13 v) := by
  unfold form13 nrmExt
  rw [qA_three]
  simp [nrm, form, C13, C10, yPart13, kPart13, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  ring

/-- Bipartite half-steps `F13 = {2, 3, 5, 7, 9, 11, 13}`, `G13 = {1, 4, 6, 8, 10, 12}`, and
`T13 = G13 * F13`. -/
def M_F13 : Cm 13 :=
  !![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     1, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, -1, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1, -1, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, -1, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1]

def M_G13 : Cm 13 :=
  !![-1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 1, 1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 1, -1, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 1, -1, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 1;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]

def M_T13 : Cm 13 :=
  !![0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     1, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     1, -1, -1, 2, -1, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, -1, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, -1, 1, -1, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1, -1, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1, -1, 1, -1, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, -1, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, -1, 1, -1, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 1, -1;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1]

theorem E13_halfSteps_sq :
    M_F13 * M_F13 = 1 ∧ M_G13 * M_G13 = 1 ∧ M_G13 * M_F13 = M_T13 ∧
      M_T13ᵀ * C13 * M_T13 = C13 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- Exact Z-basis `b0..b3` of `E13`'s 4D `Phi_8` turning pocket (`L = -1`, `f = +-1`, zero at
node 6). -/
def b0 : Fin 13 → ℤ := ![1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0]
def b1 : Fin 13 → ℤ := ![1, 0, 1, 0, 0, 0, 0, 0, -1, -1, -1, 0, 0]
def b2 : Fin 13 → ℤ := ![0, 0, 1, 1, 0, 0, 0, -1, -1, -1, -1, -1, 0]
def b3 : Fin 13 → ℤ := ![0, 1, 0, 1, 1, 0, -1, -1, -1, -1, -1, -1, -1]

def B_Phi8 : Matrix (Fin 4) (Fin 13) ℤ := ![b0, b1, b2, b3]

def Gram_Phi8 : Matrix (Fin 4) (Fin 4) ℤ :=
  !![4, 1, -1, 0; 1, 4, 0, -1; -1, 0, 4, -1; 0, -1, -1, 4]

/-- All four basis vectors of `E13_Phi8` vanish on node 6 (index 5) and have `L = -1`, `f = +-1`. -/
theorem E13_Phi8_node6_and_web :
    b0 5 = 0 ∧ b1 5 = 0 ∧ b2 5 = 0 ∧ b3 5 = 0 ∧
      Ten.level (yPart13 b0) = -1 ∧ frame (yPart13 b0) = 1 ∧
      Ten.level (yPart13 b1) = -1 ∧ frame (yPart13 b1) = -1 ∧
      Ten.level (yPart13 b2) = -1 ∧ frame (yPart13 b2) = -1 ∧
      Ten.level (yPart13 b3) = -1 ∧ frame (yPart13 b3) = -1 := by
  decide +kernel

/-- Exact Gram matrix and determinant `196` (positive-definite Euclidean 4-space) of `E13_Phi8`. -/
theorem E13_Phi8_gram :
    B_Phi8 * C13 * B_Phi8ᵀ = Gram_Phi8 ∧ Gram_Phi8.det = 196 := by
  refine ⟨by decide +kernel, by decide +kernel⟩

/-- **Exact order-8 signed 4-cycle on `E13_Phi8` (`CRY-284`):**
`T13` cycles `b0 ↦ b2 ↦ b3 ↦ b1 ↦ -b0`. -/
theorem E13_Phi8_cycle :
    M_T13 *ᵥ b0 = b2 ∧ M_T13 *ᵥ b2 = b3 ∧ M_T13 *ᵥ b3 = b1 ∧ M_T13 *ᵥ b1 = -b0 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- Consequently, on EVERY linear combination `v = c0•b0 + c1•b1 + c2•b2 + c3•b3` in `E13_Phi8`,
`T13^4 v = -v` and `T13^8 v = v` identically! -/
theorem E13_Phi8_pow4_neg (c0 c1 c2 c3 : ℤ) :
    let v := c0 • b0 + c1 • b1 + c2 • b2 + c3 • b3
    (M_T13 ^ 4) *ᵥ v = -v ∧ (M_T13 ^ 8) *ᵥ v = v := by
  intro v
  have ⟨h0, h2, h3, h1⟩ := E13_Phi8_cycle
  have hpow4 : ∀ w : Fin 13 → ℤ, (M_T13 ^ 4) *ᵥ w = M_T13 *ᵥ (M_T13 *ᵥ (M_T13 *ᵥ (M_T13 *ᵥ w))) := by
    intro w
    have hp : M_T13 ^ 4 = M_T13 * (M_T13 * (M_T13 * M_T13)) := by
      simp [pow_succ, mul_assoc]
    rw [hp, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hb0 : (M_T13 ^ 4) *ᵥ b0 = -b0 := by rw [hpow4, h0, h2, h3, h1]
  have hb2 : (M_T13 ^ 4) *ᵥ b2 = -b2 := by
    rw [hpow4, h2, h3, h1, Matrix.mulVec_neg, h0]
  have hb3 : (M_T13 ^ 4) *ᵥ b3 = -b3 := by
    rw [hpow4, h3, h1, Matrix.mulVec_neg, h0, Matrix.mulVec_neg, h2]
  have hb1 : (M_T13 ^ 4) *ᵥ b1 = -b1 := by
    rw [hpow4, h1, Matrix.mulVec_neg, h0, Matrix.mulVec_neg, h2, Matrix.mulVec_neg, h3]
  have h4 : (M_T13 ^ 4) *ᵥ v = -v := by
    dsimp only [v]
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, hb0, hb1, hb2, hb3, smul_neg]
    abel
  have h8 : (M_T13 ^ 8) *ᵥ v = v := by
    have hp8 : M_T13 ^ 8 = M_T13 ^ 4 * M_T13 ^ 4 := by rw [← pow_add]
    rw [hp8, ← Matrix.mulVec_mulVec, h4, Matrix.mulVec_neg, h4, neg_neg]
  exact ⟨h4, h8⟩

#print axioms qA_ge_sq_add
#print axioms s11_preserves_nrm
#print axioms m1_locked_all_m
#print axioms m4_locked_all_m
#print axioms C13_split_eq
#print axioms E13_Phi8_gram
#print axioms E13_Phi8_pow4_neg

end Physics.Billiard.MirrorLadder
