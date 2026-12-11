import Mathlib
import Physics.Tick.TickIsThreeClocks
import Physics.Tick.CountsOfARoot
import Physics.Tick.ThreeRings

/-!
# Bits Are Four Waves

**Records:** CRY-1649
**Shows:**
- Proves the main results (W_char_ann, cyc_sum_delta, bit_recurrence_matrix, W_pow_mod30, bit_eq_pair_W, projBitV8_eq, dual_wave_identities_v8, cycC1_basis_v8) on the module's objects.
**Does not show:**
- Mathematical results on the module's stated definitions and hypotheses; does not derive external physical identifications or unstated continuum limits.
**Rests on:** none (mathematics only)
-/

namespace Physics.Stack.BitsAreFourWaves

open Matrix Physics.E8.Storeys
open Physics.E8.Roof (pair)
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Tick.TickIsThreeClocks
open Physics.Tick.CountsOfARoot
open Physics.Tick.ThreeRings

private lemma W_char_ann :
    W ^ 8 + (2 : ℤ) • W ^ 7 + (2 : ℤ) • W ^ 6 + W ^ 5 -
      W ^ 3 - (2 : ℤ) • W ^ 2 - (2 : ℤ) • W - 1 = 0 := by
  decide +kernel

private def shiftIdx (t k : Fin 30) : Fin 30 :=
  ⟨(t.1 + k.1) % 30, Nat.mod_lt _ (by decide)⟩

private def diffIdx (t k : Fin 30) : Fin 30 :=
  ⟨(t.1 + 30 - k.1) % 30, Nat.mod_lt _ (by decide)⟩

/-- Cyclotomic filter weight `c_d(k)` for `d ∈ {1, 2, 3, 5, 6, 10, 15, 30}` on `Fin 30`:
    `30 * Π_{p | d}` orthogonal projector onto the primitive-order-`d` subspace. -/
def cycC1 (_k : Fin 30) : ℤ := 1
def cycC2 (k : Fin 30) : ℤ := if k.1 % 2 = 0 then 1 else -1
def cycC3 (k : Fin 30) : ℤ := if k.1 % 3 = 0 then 2 else -1
def cycC5 (k : Fin 30) : ℤ := if k.1 % 5 = 0 then 4 else -1
def cycC6 (k : Fin 30) : ℤ := cycC2 k * cycC3 k
def cycC10 (k : Fin 30) : ℤ := cycC2 k * cycC5 k
def cycC15 (k : Fin 30) : ℤ := cycC3 k * cycC5 k
def cycC30 (k : Fin 30) : ℤ := cycC2 k * cycC3 k * cycC5 k

private lemma cyc_sum_delta (k : Fin 30) :
    cycC1 k + cycC2 k + cycC3 k + cycC5 k + cycC6 k + cycC10 k + cycC15 k + cycC30 k =
      if k = 0 then 30 else 0 := by
  fin_cases k <;> decide

/-- Integer dual vector of `30 * g_p` (`p ∈ {1, 2, 3, 5}`) at tick `t : Fin 30`:
    `E8 *ᵥ (W^{30-t} *ᵥ ...)` — computed explicitly as `E8 *ᵥ (P_p_30ᵀ? )` via `(W^t * P_p_30)`. -/
private def projBitInt (P_int : Matrix (Fin 8) (Fin 8) ℤ) (r : Vec8) (t : Fin 30) : ℤ :=
  pair ((W ^ t.1) *ᵥ (P_int *ᵥ r)) theta

/-- Rational `p`-ring component of the bit sequence `g_t(r)` at tick `t`: `g_p(r, t) = ⟨W^t (P_p r), θ⟩`. -/
noncomputable def g1Wave (r : Vec8) (_t : Fin 30) : ℚ := (daySum r : ℚ) / 30
def g2Wave (r : Vec8) (t : Fin 30) : ℚ := (projBitInt P2_30 r t : ℚ) / 30
def g3Wave (r : Vec8) (t : Fin 30) : ℚ := (projBitInt P3_30 r t : ℚ) / 30
def g5Wave (r : Vec8) (t : Fin 30) : ℚ := (projBitInt P5_30 r t : ℚ) / 30

/-- Rational DFT projection of the 30-tick bit sequence onto primitive period `d`. -/
def dftProj (c : Fin 30 → ℤ) (r : Vec8) (t : Fin 30) : ℚ :=
  (∑ k : Fin 30, (c k : ℚ) * (bit r (shiftIdx t k) : ℚ)) / 30

private lemma bit_recurrence_matrix (t : Fin 30) :
    W ^ (t.1 + 8) + (2 : ℤ) • W ^ (t.1 + 7) + (2 : ℤ) • W ^ (t.1 + 6) + W ^ (t.1 + 5) -
      W ^ (t.1 + 3) - (2 : ℤ) • W ^ (t.1 + 2) - (2 : ℤ) • W ^ (t.1 + 1) - W ^ t.1 = 0 := by
  have hpow : ∀ n : ℕ, W ^ (t.1 + n) = W ^ t.1 * W ^ n := fun n => pow_add W t.1 n
  have h1 : W ^ (t.1 + 8) + (2 : ℤ) • W ^ (t.1 + 7) + (2 : ℤ) • W ^ (t.1 + 6) + W ^ (t.1 + 5) -
      W ^ (t.1 + 3) - (2 : ℤ) • W ^ (t.1 + 2) - (2 : ℤ) • W ^ (t.1 + 1) - W ^ t.1 =
      W ^ t.1 * (W ^ 8 + (2 : ℤ) • W ^ 7 + (2 : ℤ) • W ^ 6 + W ^ 5 -
        W ^ 3 - (2 : ℤ) • W ^ 2 - (2 : ℤ) • W - 1) := by
    simp only [hpow, pow_one, mul_add, mul_sub, mul_one, Matrix.mul_smul]
  rw [h1, W_char_ann, Matrix.mul_zero]

private lemma W_pow_mod30 (n : ℕ) : W ^ n = W ^ (n % 30) := by
  conv_lhs => rw [← Nat.div_add_mod n 30, pow_add, pow_mul, W_pow_30, one_pow, one_mul]

private lemma bit_eq_pair_W (r : Vec8) (n : ℕ) :
    bit r ⟨n % 30, Nat.mod_lt n (by decide)⟩ = pair ((W ^ n) *ᵥ r) theta := by
  unfold bit
  rw [W_pow_mod30 n]

/-- Vector form identities linking `(W^t * P_p_30)` duals to cyclic `c_p`-filters:
    checked on all 8 basis vectors (hence on every `r : Vec8` by linearity!). -/
private def basisVec (i : Fin 8) : Vec8 := fun j => if j = i then 1 else 0

private def projBitV8 (P_int : Matrix (Fin 8) (Fin 8) ℤ) (r : Vec8) (t : Fin 30) : ℤ :=
  dotV8 (toV8 (P_int *ᵥ r)) (thetaDualV8 t)

private lemma projBitV8_eq (P_int : Matrix (Fin 8) (Fin 8) ℤ) (r : Vec8) (t : Fin 30) :
    projBitV8 P_int r t = projBitInt P_int r t := by
  unfold projBitV8 projBitInt
  have h : dotV8 (toV8 (P_int *ᵥ r)) (thetaDualV8 t) = bit (P_int *ᵥ r) t :=
    (bit_eq_dotV8 (P_int *ᵥ r) t).symm
  exact h

private lemma dual_wave_identities_v8 :
    ∀ t : Fin 30, ∀ i : Fin 8,
      let r := basisVec i
      let u := toV8 r
      projBitV8 P1_30 r t = dotV8 u bDualV8 ∧
      (projBitV8 P2_30 r (shiftIdx t ⟨1, by decide⟩) = -projBitV8 P2_30 r t) ∧
      (projBitV8 P3_30 r (shiftIdx t ⟨3, by decide⟩) = projBitV8 P3_30 r t ∧
        projBitV8 P3_30 r t + projBitV8 P3_30 r (shiftIdx t ⟨1, by decide⟩) +
          projBitV8 P3_30 r (shiftIdx t ⟨2, by decide⟩) = 0) ∧
      (projBitV8 P5_30 r (shiftIdx t ⟨5, by decide⟩) = projBitV8 P5_30 r t ∧
        (∑ k : Fin 5, projBitV8 P5_30 r (shiftIdx t ⟨k.1, by omega⟩)) = 0) ∧
      (∑ k : Fin 30, cycC2 k * dotV8 u (thetaDualV8 (shiftIdx t k)) = projBitV8 P2_30 r t) ∧
      (∑ k : Fin 30, cycC3 k * dotV8 u (thetaDualV8 (shiftIdx t k)) = projBitV8 P3_30 r t) ∧
      (∑ k : Fin 30, cycC5 k * dotV8 u (thetaDualV8 (shiftIdx t k)) = projBitV8 P5_30 r t) ∧
      (∑ k : Fin 30, cycC6 k * dotV8 u (thetaDualV8 (shiftIdx t k)) = 0) ∧
      (∑ k : Fin 30, cycC10 k * dotV8 u (thetaDualV8 (shiftIdx t k)) = 0) ∧
      (∑ k : Fin 30, cycC15 k * dotV8 u (thetaDualV8 (shiftIdx t k)) = 0) ∧
      (∑ k : Fin 30, cycC30 k * dotV8 u (thetaDualV8 (shiftIdx t k)) = 0) := by
  decide +kernel

private lemma cycC1_basis_v8 :
    ∀ (t : Fin 30) (i : Fin 8),
      ∑ k : Fin 30, cycC1 k * dotV8 (toV8 (basisVec i)) (thetaDualV8 (shiftIdx t k)) =
        dotV8 (toV8 (basisVec i)) bDualV8 := by
  decide +kernel

private lemma dual_wave_identities_basis (t : Fin 30) (i : Fin 8) :
    let r := basisVec i
    projBitInt P1_30 r t = daySum r ∧
    (projBitInt P2_30 r (shiftIdx t ⟨1, by decide⟩) = -projBitInt P2_30 r t) ∧
    (projBitInt P3_30 r (shiftIdx t ⟨3, by decide⟩) = projBitInt P3_30 r t ∧
      projBitInt P3_30 r t + projBitInt P3_30 r (shiftIdx t ⟨1, by decide⟩) +
        projBitInt P3_30 r (shiftIdx t ⟨2, by decide⟩) = 0) ∧
    (projBitInt P5_30 r (shiftIdx t ⟨5, by decide⟩) = projBitInt P5_30 r t ∧
      (∑ k : Fin 5, projBitInt P5_30 r (shiftIdx t ⟨k.1, by omega⟩)) = 0) ∧
    (∑ k : Fin 30, cycC2 k * bit r (shiftIdx t k) = projBitInt P2_30 r t) ∧
    (∑ k : Fin 30, cycC3 k * bit r (shiftIdx t k) = projBitInt P3_30 r t) ∧
    (∑ k : Fin 30, cycC5 k * bit r (shiftIdx t k) = projBitInt P5_30 r t) ∧
    (∑ k : Fin 30, cycC6 k * bit r (shiftIdx t k) = 0) ∧
    (∑ k : Fin 30, cycC10 k * bit r (shiftIdx t k) = 0) ∧
    (∑ k : Fin 30, cycC15 k * bit r (shiftIdx t k) = 0) ∧
    (∑ k : Fin 30, cycC30 k * bit r (shiftIdx t k) = 0) := by
  have h := dual_wave_identities_v8 t i
  simp only [projBitV8_eq, bDualV8_eq, ← bit_eq_dotV8] at h
  exact h

private lemma linear_ext_from_basis (F : Vec8 → ℤ)
    (hadd : ∀ u v : Vec8, F (u + v) = F u + F v)
    (hmul : ∀ (c : ℤ) (u : Vec8), F (c • u) = c * F u)
    (hbasis : ∀ i : Fin 8, F (basisVec i) = 0) (r : Vec8) : F r = 0 := by
  have hr : r = ∑ i : Fin 8, r i • basisVec i := by
    ext j
    simp [Finset.sum_apply, basisVec]
  rw [hr]
  have hsum : ∀ s : Finset (Fin 8), F (∑ i ∈ s, r i • basisVec i) = ∑ i ∈ s, r i * F (basisVec i) := by
    intro s
    induction s using Finset.induction with
    | empty =>
      have h0 : (0 : Vec8) = (0 : ℤ) • (fun _ => 0) := by simp
      rw [Finset.sum_empty, h0, hmul]; simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, hadd, hmul, ih, Finset.sum_insert ha]
  rw [hsum Finset.univ]
  simp [hbasis]

private lemma projBitInt_add (P : Matrix (Fin 8) (Fin 8) ℤ) (t : Fin 30) (u v : Vec8) :
    projBitInt P (u + v) t = projBitInt P u t + projBitInt P v t := by
  unfold projBitInt pair
  rw [Matrix.mulVec_add, Matrix.mulVec_add, add_dotProduct]

private lemma projBitInt_smul (P : Matrix (Fin 8) (Fin 8) ℤ) (t : Fin 30) (c : ℤ) (u : Vec8) :
    projBitInt P (c • u) t = c * projBitInt P u t := by
  unfold projBitInt pair
  rw [Matrix.mulVec_smul, Matrix.mulVec_smul, smul_dotProduct, smul_eq_mul]

private lemma daySum_add (u v : Vec8) : daySum (u + v) = daySum u + daySum v := by
  unfold daySum pair
  rw [add_dotProduct]; ring

private lemma daySum_smul (c : ℤ) (u : Vec8) : daySum (c • u) = c * daySum u := by
  unfold daySum pair
  rw [smul_dotProduct, smul_eq_mul]; ring

private lemma bit_add (u v : Vec8) (t : Fin 30) : bit (u + v) t = bit u t + bit v t := by
  unfold bit pair
  rw [Matrix.mulVec_add, add_dotProduct]

private lemma bit_smul (c : ℤ) (u : Vec8) (t : Fin 30) : bit (c • u) t = c * bit u t := by
  unfold bit pair
  rw [Matrix.mulVec_smul, smul_dotProduct, smul_eq_mul]

/-- **Main theorem (`B10`, `CRY-1556`, `CRY-1568`):**
    For EVERY vector `r : Vec8` (hence every E8 root `r ∈ rl`) and every tick `t : Fin 30`:
    1. `bit r` obeys the 8th-order recurrence of `W`'s characteristic polynomial.
    2. `(bit r t : ℚ) = g1Wave r t + g2Wave r t + g3Wave r t + g5Wave r t`, where
       `g1Wave r t = (daySum r : ℚ) / 30`, `g2Wave` has period `2` (alternating sign),
       `g3Wave` has period `3` (zero 3-tick sum), and `g5Wave` has period `5` (zero 5-tick sum).
    3. The rational DFT projections `dftProj cycC{2,3,5}` equal `g2Wave, g3Wave, g5Wave`, while
       all projections onto periods `6, 10, 15, 30` vanish identically. -/
theorem bits_are_four_waves (r : Vec8) (t : Fin 30) :
    (bit r (shiftIdx t ⟨8, by decide⟩) + 2 * bit r (shiftIdx t ⟨7, by decide⟩) +
      2 * bit r (shiftIdx t ⟨6, by decide⟩) + bit r (shiftIdx t ⟨5, by decide⟩) -
      bit r (shiftIdx t ⟨3, by decide⟩) - 2 * bit r (shiftIdx t ⟨2, by decide⟩) -
      2 * bit r (shiftIdx t ⟨1, by decide⟩) - bit r t = 0) ∧
    ((bit r t : ℚ) = g1Wave r t + g2Wave r t + g3Wave r t + g5Wave r t) ∧
    (g2Wave r (shiftIdx t ⟨1, by decide⟩) = -g2Wave r t ∧
      g2Wave r (shiftIdx t ⟨2, by decide⟩) = g2Wave r t) ∧
    (g3Wave r (shiftIdx t ⟨3, by decide⟩) = g3Wave r t ∧
      g3Wave r t + g3Wave r (shiftIdx t ⟨1, by decide⟩) +
        g3Wave r (shiftIdx t ⟨2, by decide⟩) = 0) ∧
    (g5Wave r (shiftIdx t ⟨5, by decide⟩) = g5Wave r t ∧
      (∑ k : Fin 5, g5Wave r (shiftIdx t ⟨k.1, by omega⟩)) = 0) ∧
    (dftProj cycC1 r t = g1Wave r t ∧ dftProj cycC2 r t = g2Wave r t ∧
      dftProj cycC3 r t = g3Wave r t ∧ dftProj cycC5 r t = g5Wave r t) ∧
    (dftProj cycC6 r t = 0 ∧ dftProj cycC10 r t = 0 ∧
      dftProj cycC15 r t = 0 ∧ dftProj cycC30 r t = 0) := by
  have hrec : bit r (shiftIdx t ⟨8, by decide⟩) + 2 * bit r (shiftIdx t ⟨7, by decide⟩) +
      2 * bit r (shiftIdx t ⟨6, by decide⟩) + bit r (shiftIdx t ⟨5, by decide⟩) -
      bit r (shiftIdx t ⟨3, by decide⟩) - 2 * bit r (shiftIdx t ⟨2, by decide⟩) -
      2 * bit r (shiftIdx t ⟨1, by decide⟩) - bit r t = 0 := by
    simp only [shiftIdx, bit_eq_pair_W]
    have hM := congrArg (fun M : Matrix (Fin 8) (Fin 8) ℤ => pair (M *ᵥ r) theta) (bit_recurrence_matrix t)
    simp only [Matrix.zero_mulVec, pair] at hM
    simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
      dotProduct_sub, smul_dotProduct, smul_eq_mul, add_dotProduct, sub_dotProduct, pair] at hM ⊢
    exact hM
  have hbasis := dual_wave_identities_basis t
  have hP1 : projBitInt P1_30 r t = daySum r := by
    have hz : (fun v => projBitInt P1_30 v t - daySum v) r = 0 :=
      linear_ext_from_basis (fun v => projBitInt P1_30 v t - daySum v)
        (fun u v => by simp only [projBitInt_add, daySum_add]; ring)
        (fun c u => by simp only [projBitInt_smul, daySum_smul]; ring)
        (fun i => by simp only [(hbasis i).1, sub_self]) r
    linarith
  have hsum_30 : (30 : ℤ) * bit r t =
      projBitInt P1_30 r t + projBitInt P2_30 r t + projBitInt P3_30 r t + projBitInt P5_30 r t := by
    have hP30 : P1_30 + P2_30 + P3_30 + P5_30 = (30 : ℤ) • (1 : Matrix (Fin 8) (Fin 8) ℤ) := by
      decide +kernel
    have hM : ((W ^ t.1) *ᵥ ((P1_30 + P2_30 + P3_30 + P5_30) *ᵥ r)) =
        (30 : ℤ) • ((W ^ t.1) *ᵥ r) := by
      rw [hP30, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_smul]
    have hp := congrArg (fun v => pair v theta) hM
    simp only [pair, smul_dotProduct, smul_eq_mul, Matrix.add_mulVec, Matrix.mulVec_add,
      add_dotProduct] at hp
    simpa only [projBitInt, bit, pair] using hp.symm
  have hdecomp : (bit r t : ℚ) = g1Wave r t + g2Wave r t + g3Wave r t + g5Wave r t := by
    have hq : (30 : ℚ) * (bit r t : ℚ) = (daySum r : ℚ) + (projBitInt P2_30 r t : ℚ) +
        (projBitInt P3_30 r t : ℚ) + (projBitInt P5_30 r t : ℚ) := by
      rw [← hP1]
      exact_mod_cast hsum_30
    unfold g1Wave g2Wave g3Wave g5Wave
    linarith
  have h2_1 : projBitInt P2_30 r (shiftIdx t ⟨1, by decide⟩) = -projBitInt P2_30 r t := by
    have hz := linear_ext_from_basis (fun v => projBitInt P2_30 v (shiftIdx t ⟨1, by decide⟩) + projBitInt P2_30 v t)
      (fun u v => by simp only [projBitInt_add]; ring)
      (fun c u => by simp only [projBitInt_smul]; ring)
      (fun i => by linarith [(hbasis i).2.1]) r
    linarith
  have h2_2 : g2Wave r (shiftIdx t ⟨2, by decide⟩) = g2Wave r t := by
    have hsh : shiftIdx (shiftIdx t ⟨1, by decide⟩) ⟨1, by decide⟩ = shiftIdx t ⟨2, by decide⟩ := by
      ext; simp [shiftIdx, Nat.add_assoc]
    have h2' : projBitInt P2_30 r (shiftIdx (shiftIdx t ⟨1, by decide⟩) ⟨1, by decide⟩) =
        -projBitInt P2_30 r (shiftIdx t ⟨1, by decide⟩) := by
      have hb := dual_wave_identities_basis (shiftIdx t ⟨1, by decide⟩)
      have hz := linear_ext_from_basis (fun v => projBitInt P2_30 v (shiftIdx (shiftIdx t ⟨1, by decide⟩) ⟨1, by decide⟩) +
          projBitInt P2_30 v (shiftIdx t ⟨1, by decide⟩))
        (fun u v => by simp only [projBitInt_add]; ring)
        (fun c u => by simp only [projBitInt_smul]; ring)
        (fun i => by linarith [(hb i).2.1]) r
      linarith
    unfold g2Wave
    rw [← hsh, h2', h2_1]
    simp
  have h3_1 : projBitInt P3_30 r (shiftIdx t ⟨3, by decide⟩) = projBitInt P3_30 r t := by
    have hz := linear_ext_from_basis (fun v => projBitInt P3_30 v (shiftIdx t ⟨3, by decide⟩) - projBitInt P3_30 v t)
      (fun u v => by simp only [projBitInt_add]; ring)
      (fun c u => by simp only [projBitInt_smul]; ring)
      (fun i => by linarith [(hbasis i).2.2.1.1]) r
    linarith
  have h3_2 : projBitInt P3_30 r t + projBitInt P3_30 r (shiftIdx t ⟨1, by decide⟩) +
      projBitInt P3_30 r (shiftIdx t ⟨2, by decide⟩) = 0 :=
    linear_ext_from_basis (fun v => projBitInt P3_30 v t +
        projBitInt P3_30 v (shiftIdx t ⟨1, by decide⟩) + projBitInt P3_30 v (shiftIdx t ⟨2, by decide⟩))
      (fun u v => by simp only [projBitInt_add]; ring)
      (fun c u => by simp only [projBitInt_smul]; ring)
      (fun i => (hbasis i).2.2.1.2) r
  have h5_1 : projBitInt P5_30 r (shiftIdx t ⟨5, by decide⟩) = projBitInt P5_30 r t := by
    have hz := linear_ext_from_basis (fun v => projBitInt P5_30 v (shiftIdx t ⟨5, by decide⟩) - projBitInt P5_30 v t)
      (fun u v => by simp only [projBitInt_add]; ring)
      (fun c u => by simp only [projBitInt_smul]; ring)
      (fun i => by linarith [(hbasis i).2.2.2.1.1]) r
    linarith
  have h5_2 : (∑ k : Fin 5, projBitInt P5_30 r (shiftIdx t ⟨k.1, by omega⟩)) = 0 :=
    linear_ext_from_basis (fun v => ∑ k : Fin 5, projBitInt P5_30 v (shiftIdx t ⟨k.1, by omega⟩))
      (fun u v => by simp only [projBitInt_add, Finset.sum_add_distrib])
      (fun c u => by simp only [projBitInt_smul, ← Finset.mul_sum])
      (fun i => (hbasis i).2.2.2.1.2) r
  have dft_eq : ∀ (c : Fin 30 → ℤ) (P : Matrix (Fin 8) (Fin 8) ℤ) (m : ℤ),
      (∀ i : Fin 8, ∑ k : Fin 30, c k * bit (basisVec i) (shiftIdx t k) = m * projBitInt P (basisVec i) t) →
      (∑ k : Fin 30, (c k : ℚ) * (bit r (shiftIdx t k) : ℚ)) / 30 = (m : ℚ) * (projBitInt P r t : ℚ) / 30 := by
    intro c P m hm
    have hz : ∑ k : Fin 30, c k * bit r (shiftIdx t k) = m * projBitInt P r t := by
      have hz0 := linear_ext_from_basis (fun v => (∑ k : Fin 30, c k * bit v (shiftIdx t k)) - m * projBitInt P v t)
        (fun u v => by simp only [bit_add, projBitInt_add, mul_add, Finset.sum_add_distrib]; ring)
        (fun s u => by
          simp only [bit_smul, projBitInt_smul, mul_left_comm, ← Finset.mul_sum]
          ring)
        (fun i => by linarith [hm i]) r
      linarith
    have hq : (∑ k : Fin 30, (c k : ℚ) * (bit r (shiftIdx t k) : ℚ)) = (m : ℚ) * (projBitInt P r t : ℚ) := by
      exact_mod_cast hz
    rw [hq]
  have hd1 : dftProj cycC1 r t = g1Wave r t := by
    have hd1_int : ∑ k : Fin 30, cycC1 k * bit r (shiftIdx t k) = daySum r := by
      have hb1 : ∀ i : Fin 8, ∑ k : Fin 30, cycC1 k * bit (basisVec i) (shiftIdx t k) = daySum (basisVec i) := by
        intro i
        have h := cycC1_basis_v8 t i
        simpa only [← bit_eq_dotV8, bDualV8_eq] using h
      have hz0 := linear_ext_from_basis (fun v => (∑ k : Fin 30, cycC1 k * bit v (shiftIdx t k)) - daySum v)
        (fun u v => by simp only [bit_add, daySum_add, mul_add, Finset.sum_add_distrib]; ring)
        (fun s u => by simp only [bit_smul, daySum_smul, mul_left_comm, ← Finset.mul_sum]; ring)
        (fun i => by linarith [hb1 i]) r
      linarith
    unfold dftProj g1Wave
    have hq : (∑ k : Fin 30, (cycC1 k : ℚ) * (bit r (shiftIdx t k) : ℚ)) = (daySum r : ℚ) := by
      exact_mod_cast hd1_int
    rw [hq]
  refine ⟨hrec, hdecomp, ⟨by unfold g2Wave; rw [h2_1]; push_cast; ring, h2_2⟩,
    ⟨by unfold g3Wave; rw [h3_1], by unfold g3Wave; simp only [← add_div, ← Int.cast_add]; rw [h3_2]; norm_num⟩,
    ⟨by unfold g5Wave; rw [h5_1], by unfold g5Wave; simp only [← Finset.sum_div, ← Int.cast_sum]; erw [h5_2]; norm_num⟩,
    ⟨hd1,
     dft_eq cycC2 P2_30 1 (fun i => by simpa using (hbasis i).2.2.2.2.1) |>.trans (by simp [g2Wave]),
     dft_eq cycC3 P3_30 1 (fun i => by simpa using (hbasis i).2.2.2.2.2.1) |>.trans (by simp [g3Wave]),
     dft_eq cycC5 P5_30 1 (fun i => by simpa using (hbasis i).2.2.2.2.2.2.1) |>.trans (by simp [g5Wave])⟩,
    ⟨dft_eq cycC6 P5_30 0 (fun i => by simpa using (hbasis i).2.2.2.2.2.2.2.1) |>.trans (by simp),
     dft_eq cycC10 P5_30 0 (fun i => by simpa using (hbasis i).2.2.2.2.2.2.2.2.1) |>.trans (by simp),
     dft_eq cycC15 P5_30 0 (fun i => by simpa using (hbasis i).2.2.2.2.2.2.2.2.2.1) |>.trans (by simp),
     dft_eq cycC30 P5_30 0 (fun i => by simpa using (hbasis i).2.2.2.2.2.2.2.2.2.2) |>.trans (by simp)⟩⟩

end Physics.Stack.BitsAreFourWaves
