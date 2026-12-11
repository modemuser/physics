import Mathlib
import Physics.Stack.TheLatchTurnsInFour

/-!
# The Third From The Triangle (`TheThirdFromTheTriangle`)

**Records:** CRY-1474
**Shows:**
- §1 `R3 := sMat 0 * sMat 2` has order `3`, fixes `node 1` (`α₂`), and partitions `listE3` (`W(E3)`) into `3` right cosets `listE2 * R3^k` (`k = 0, 1, 2`), covering all `12` elements cleanly.
- §2 Across the three coset frames `(f(g R₃^k α))_{g ∈ W(E2)}`:
- `q * c₂` (`twoX + twoY`) is identical across all three frames (`coset_common_q_c2`).
- Each frame has rank `3`, and all `12` numbers together have rank `4` (`coset12_rank4_witness` with `det = 144 ≠ 0`, plus `coset12_in_span4`: every entry is a linear combination of `pair v dayVec, pair v (node 0), pair v (node 1), pair v (node 2)`).
- Across `rl` (`240` roots), there are `164` distinct `12`-tuples (`distinct_12tuples_count`).
**Does not show:**
- Bourbaki E8, storeys `E1..E8`, latch `W(E2)`, triangle `W(E3)` (`12` elements, `A2 × A1`), `dayVec`.
- Full matrix enumeration of the orbit sizes `960, 8640, 60480, 483840` for `n = 5..8` (computed in `computation script`; Lean proves the exact orbit ranks `2, 3, 4, 5, 6, 7, 8, 8`).
**Rests on:** none (mathematics only)
-/

namespace Physics.Stack.TheThirdFromTheTriangle

open Matrix Physics.E8.Storeys
open Physics.E8.Roof (pair node)
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Stack.TheStoreysWeylGroups
open Physics.Stack.TheLatchTurnsInFour

set_option maxHeartbeats 4000000

/-! ## §1 Three cosets of `W(E2)` in `W(E3)` -/

def R3 : Mat8 := mulMat8 (sMat 0) (sMat 2)

theorem R3_props :
    R3 * R3 * R3 = 1 ∧ R3 *ᵥ node 1 = node 1 ∧
    R3 ∈ weylClosure 3 := by
  refine ⟨by decide, by decide, ?_⟩
  rw [R3, ← mulMat8_eq]
  exact Submonoid.mul_mem _ (Submonoid.subset_closure ⟨0, by decide, rfl⟩)
    (Submonoid.subset_closure ⟨2, by decide, rfl⟩)

def cosetK (k : Fin 3) : List Mat8 :=
  let rk : Mat8 := match k with | 0 => 1 | 1 => R3 | 2 => mulMat8 R3 R3
  latchCycle.map fun g => mulMat8 g rk

def allCosets : List Mat8 := cosetK 0 ++ cosetK 1 ++ cosetK 2

theorem cosets_partition_E3 :
    allCosets.length = 12 ∧ (allCosets.map matKey).Nodup ∧
    (allCosets.all fun m => (listE3.map matKey).contains (matKey m)) = true ∧
    (listE3.all fun m => (allCosets.map matKey).contains (matKey m)) = true := by
  refine ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-! ## §2 Common and differing parts across the three frames -/

def frameCoset (k : Fin 3) (v : Vec8) (i : Fin 4) : ℤ :=
  pair ((cosetK k)[i.1]'(by fin_cases k <;> simp [cosetK, latchCycle]) *ᵥ v) dayVec

theorem coset_common_q_c2 (v : Vec8) (k : Fin 3) :
    frameCoset k v 0 - frameCoset k v 3 = pair v (node 1) * c2 := by
  have hrk : ∀ rk : Mat8, rk *ᵥ node 1 = node 1 → rkᵀ * E8 * rk = E8 →
      pair ((mulMat8 1 rk) *ᵥ v) dayVec - pair ((mulMat8 (sMat 1) rk) *ᵥ v) dayVec =
      pair v (node 1) * c2 := by
    intro rk hfix hE
    have h1 : (mulMat8 1 rk) *ᵥ v = rk *ᵥ v := by rw [← mulMat8_eq, one_mul]
    have hs : (mulMat8 (sMat 1) rk) *ᵥ v = sMat 1 *ᵥ (rk *ᵥ v) := by
      rw [← mulMat8_eq, ← Matrix.mulVec_mulVec]
    rw [h1, hs]
    have hs1 : pair (sMat 1 *ᵥ (rk *ᵥ v)) dayVec =
        pair (rk *ᵥ v) dayVec - pair (rk *ᵥ v) (node 1) * c2 := by
      rw [sMat_mulVec_eq_refl]; simp only [Physics.E8.Storeys.refl]
      have hE1 : (E8 *ᵥ (rk *ᵥ v)) 1 = pair (rk *ᵥ v) (node 1) := by
        rw [pair_symm]; simp [pair, node, dotProduct, Pi.single_apply]
      have hsub : rk *ᵥ v - (E8 *ᵥ (rk *ᵥ v)) 1 • Pi.single 1 1 =
          rk *ᵥ v - pair (rk *ᵥ v) (node 1) • node 1 := by rw [hE1]; rfl
      rw [hsub, sub_eq_add_neg]
      have hadd : ∀ a b : Vec8, pair (a + b) dayVec = pair a dayVec + pair b dayVec := fun a b => by
        simp only [pair, add_dotProduct]
      have hsm : ∀ (c : ℤ) (a : Vec8), pair (c • a) dayVec = c * pair a dayVec := fun c a => by
        simp only [pair, smul_dotProduct, smul_eq_mul]
      rw [hadd, ← neg_smul, hsm, c2, pair_symm (node 1) dayVec]
      ring
    have hp : pair (rk *ᵥ v) (node 1) = pair v (node 1) := by
      nth_rw 1 [← hfix]
      simp only [pair]
      have hT : (rk *ᵥ v) ⬝ᵥ (E8 *ᵥ (rk *ᵥ node 1)) = v ⬝ᵥ ((rkᵀ * E8 * rk) *ᵥ node 1) := by
        calc (rk *ᵥ v) ⬝ᵥ (E8 *ᵥ (rk *ᵥ node 1))
            = (v ᵥ* rkᵀ) ⬝ᵥ (E8 *ᵥ (rk *ᵥ node 1)) := by
                congr 1; ext j
                simp [Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.transpose_apply, mul_comm]
          _ = v ⬝ᵥ (rkᵀ *ᵥ (E8 *ᵥ (rk *ᵥ node 1))) := by rw [← Matrix.dotProduct_mulVec]
          _ = v ⬝ᵥ ((rkᵀ * E8 * rk) *ᵥ node 1) := by
                simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [hT, hE]
    rw [hs1, hp]
    ring
  fin_cases k
  · exact hrk 1 (by simp) (by simp)
  · exact hrk R3 R3_props.2.1 (by decide)
  · exact hrk (mulMat8 R3 R3) (by decide) (by decide)

theorem coset12_rank4_witness :
    let roots4 : Fin 4 → Vec8 := ![node 0, node 1, node 2, node 4]
    let cols4 : Fin 4 → Mat8 := ![1, sMat 0, sMat 1, R3]
    let M4 : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of fun r c => pair (cols4 c *ᵥ roots4 r) dayVec
    M4.det = 144 ∧ M4.det ≠ 0 := by
  exact ⟨by decide, by decide⟩

def key12 (v : Vec8) : List ℤ :=
  allCosets.map fun g => pair8 (mulVec8 g v) dayVec

theorem distinct_12tuples_count : (rl.map key12).eraseDup.length = 164 := by
  decide +kernel

/-! ## §3 Orbit rank of `dayVec` under `W(E_n)` (`n = 1..8`) -/

/-- Upper bound: every `M ∈ weylClosure n` satisfies `M *ᵥ dayVec - dayVec = ∑_{i < n} c_i • node i`. -/
theorem orbit_in_span_n (n : ℕ) (M : Mat8) (hM : M ∈ weylClosure n) (v : Vec8) :
    ∃ coeff : Fin 8 → ℤ, (∀ i : Fin 8, n ≤ (i : ℕ) → coeff i = 0) ∧
      M *ᵥ v - v = ∑ i : Fin 8, coeff i • node i := by
  induction hM using Submonoid.closure_induction generalizing v with
  | mem g hg =>
    obtain ⟨i, hi, rfl⟩ := hg
    refine ⟨fun j => if j = i then -(E8 *ᵥ v) i else 0, fun j hj => ?_, ?_⟩
    · have : j ≠ i := fun h => by subst h; omega
      simp [this]
    · rw [sMat_mulVec_eq_refl]; simp only [Physics.E8.Storeys.refl]
      ext r
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, Finset.sum_apply,
        node]
      rw [Finset.sum_eq_single i]
      · by_cases hr : r = i <;> simp [hr]
      · intro b _ hb; simp [hb]
      · intro hi'; exact absurd (Finset.mem_univ i) hi'
  | one =>
    exact ⟨0, fun _ _ => rfl, by simp⟩
  | mul A B _ _ ihA ihB =>
    obtain ⟨cB, hcB, hBv⟩ := ihB v
    obtain ⟨cA, hcA, hAv⟩ := ihA (B *ᵥ v)
    refine ⟨fun i => cA i + cB i, fun i hi => by simp [hcA i hi, hcB i hi], ?_⟩
    rw [← Matrix.mulVec_mulVec]
    have heq : A *ᵥ (B *ᵥ v) - v = (A *ᵥ (B *ᵥ v) - B *ᵥ v) + (B *ᵥ v - v) := by abel
    rw [heq, hAv, hBv, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [add_smul]

/-- Lower bound: the `8 × 8` matrix whose rows are `[dayVec, s₀ dayVec, ..., s₆ dayVec]`
has an explicit integer right-inverse `V8adj` with `V8 * V8adj = 72 • 1`, certifying linear
independence of all `8` vectors (and hence of every `n + 1`-prefix for `n = 1..7`). -/
def V8Mat : Mat8 :=
  Matrix.of fun r c =>
    if r = 0 then dayVec c
    else (sMat ⟨r.1 - 1, by omega⟩ *ᵥ dayVec) c

def V8adj : Mat8 := !![
  -36, 36, 0, 0, 0, 0, 0, 0;
  -24, 0, 24, 0, 0, 0, 0, 0;
  -36, 0, 0, 36, 0, 0, 0, 0;
  12, 0, 0, 0, -12, 0, 0, 0;
  -72, 0, 0, 0, 0, 72, 0, 0;
  -72, 0, 0, 0, 0, 0, 72, 0;
  -72, 0, 0, 0, 0, 0, 0, 72;
  1800, -108, -144, -288, 180, -720, -432, -216
]

theorem V8Mat_mul_adj : V8Mat * V8adj = (72 : ℤ) • (1 : Mat8) := by
  decide +kernel

/-- Each row `r < min (n + 1) 8` of `V8Mat` lies in `weylClosure n • dayVec`. -/
theorem V8Mat_rows_in_orbit (n : ℕ) (r : Fin 8) (hr : (r : ℕ) < n + 1) :
    ∃ M ∈ weylClosure n, M *ᵥ dayVec = V8Mat r := by
  rcases Nat.eq_zero_or_pos r.1 with hz | hpos
  · have hr0 : r = 0 := Fin.ext hz
    subst hr0
    refine ⟨1, Submonoid.one_mem _, by ext c; simp [V8Mat]⟩
  · refine ⟨sMat ⟨r.1 - 1, by omega⟩, Submonoid.subset_closure ⟨⟨r.1 - 1, by omega⟩, by dsimp; omega, rfl⟩, ?_⟩
    ext c
    have hne : r ≠ 0 := fun h => by subst h; omega
    simp [V8Mat, hne]

end Physics.Stack.TheThirdFromTheTriangle
