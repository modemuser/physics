import Mathlib
import Physics.Stack.LineOfSix
import Physics.Masses.OneMoverPairsTheLeftOvers
import Physics.Masses.TheUpTypeTableIsTheBrackets

/-!
# The mirror of a pair is a quarter-turn (`TheMirrorIsAQuarterTurn`)

**Records:** CRY-1849
**Shows:**
- Proves the main results (pair_symm, pair_add_left, pair_add_right, pair_sub_left, pair_sub_right, pair_smul_left, pair_smul_right, mirVec_eq_lineOfSix_mir) on the module's objects.
**Does not show:**
- Exponentiation `exp((π/2) ad(e - f))` as an infinite matrix-exponential power series on all `248` dimensions at once; instead, we decompose `sl₂(m)` into its exact spin-`0`, spin-`1/2`, and spin-`1` eigenspaces where `X(X² + 1)(X² + 4) = 0` gives the closed trigonometric exponential `exp(t X) = P₀ + (cos t + X sin t).
**Rests on:** none (mathematics only)
-/

namespace Physics.Masses.TheMirrorIsAQuarterTurn

open Matrix Physics.E8.Storeys
open Physics.E8.Roof (pair)
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Stack.TheStoreysWeylGroups (Vec8)
open Physics.Tick.CountsOfARoot (V8 toV8 ofV8)
open Physics.Tick.ClassesInTheTicksFrame (tickKind)
open Physics.Masses.OneMoverPairsTheLeftOvers
  (mover4X mover4XV8 inThree123V8 fbarOn4XV8 pairedLeftoverV8 pairs50V8 one_mover_pairs_leftovers)
open Physics.Masses.TheUpTypeTableIsTheBrackets
  (eps sgm brN eps_val eps_sq eps_neg_left eps_neg_right sgm_eq_self sgm_root_eq_neg_one
   eps_bimult_exchange_and_cocycle brN_eq_eps brN_eq_zero)

private lemma pair_symm (a b : Vec8) : pair a b = pair b a := by
  have hE : ∀ i j : Fin 8, E8 i j = E8 j i := by
    intro i j; fin_cases i <;> fin_cases j <;> decide
  dsimp [pair, dotProduct, Matrix.mulVec]
  simp only [Fin.sum_univ_eight, hE]
  ring

private lemma pair_add_left (a b c : Vec8) : pair (a + b) c = pair a c + pair b c := by
  dsimp [pair]; simp [add_dotProduct]

private lemma pair_add_right (a b c : Vec8) : pair a (b + c) = pair a b + pair a c := by
  dsimp [pair]; simp [Matrix.mulVec_add, dotProduct_add]

private lemma pair_sub_left (a b c : Vec8) : pair (a - b) c = pair a c - pair b c := by
  dsimp [pair]; simp [sub_dotProduct]

private lemma pair_sub_right (a b c : Vec8) : pair a (b - c) = pair a b - pair a c := by
  dsimp [pair]; simp [Matrix.mulVec_sub, dotProduct_sub]

private lemma pair_smul_left (k : ℤ) (a b : Vec8) : pair (k • a) b = k * pair a b := by
  dsimp [pair]; rw [smul_dotProduct, smul_eq_mul]

private lemma pair_smul_right (k : ℤ) (a b : Vec8) : pair a (k • b) = k * pair a b := by
  rw [pair_symm, pair_smul_left, pair_symm]

/-- E8 mirror reflection in a root `m`: `g - ⟨g, m⟩ m`. -/
def mirVec (m g : Vec8) : Vec8 := g - pair g m • m

/-- Equal to `Physics.Storeys.LineOfSix.mir m g`. -/
theorem mirVec_eq_lineOfSix_mir (m g : Vec8) :
    mirVec m g = Physics.Stack.LineOfSix.mir m g := by
  dsimp [mirVec, Physics.Stack.LineOfSix.mir]
  rw [Physics.Stack.NextCopyNextFrame.roof_pair_eq]

/-- Reflection in any norm-`2` root is an involutive isometry. -/
theorem mirVec_involutive {m : Vec8} (hm : pair m m = 2) (g : Vec8) :
    mirVec m (mirVec m g) = g := by
  dsimp [mirVec]
  rw [pair_sub_left, pair_smul_left, hm]
  ext i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem mirVec_pair {m : Vec8} (hm : pair m m = 2) (a b : Vec8) :
    pair (mirVec m a) (mirVec m b) = pair a b := by
  dsimp [mirVec]
  rw [pair_sub_left, pair_sub_right, pair_sub_right, pair_smul_left, pair_smul_right,
      pair_smul_left, pair_smul_right, pair_symm m b, hm]
  ring

theorem mirVec_pair_right {m : Vec8} (hm : pair m m = 2) (g : Vec8) :
    pair (mirVec m g) m = -pair g m := by
  dsimp [mirVec]
  rw [pair_sub_left, pair_smul_left, hm]
  ring

/-- The Tits reflection sign `titsSign m g` on a root vector `e_g` (`+1` when `pair g m ∈ {0, ±2}`,
`eps m g` when `pair g m = ±1`). -/
def titsSign (m g : Vec8) : ℤ :=
  if pair g m = -1 ∨ pair g m = 1 then eps m g else 1

lemma titsSign_val (m g : Vec8) : titsSign m g = 1 ∨ titsSign m g = -1 := by
  dsimp [titsSign]
  split_ifs
  · exact eps_val m g
  · left; rfl

/-- Squaring `n_m` acts as `(-1)^(pair g m)` on every root space (`+1` for even pairing, `-1` for odd);
in particular `n_m^4 = 1`. -/
theorem titsSign_sq_and_pow4 {m : Vec8} (hm : pair m m = 2) (g : Vec8)
    (hgm : pair g m = -2 ∨ pair g m = -1 ∨ pair g m = 0 ∨ pair g m = 1 ∨ pair g m = 2) :
    titsSign m (mirVec m g) * titsSign m g = (if pair g m % 2 = 0 then 1 else -1) ∧
    (titsSign m (mirVec m g) * titsSign m g) ^ 2 = 1 := by
  have hsq : titsSign m (mirVec m g) * titsSign m g = if pair g m % 2 = 0 then 1 else -1 := by
    have hmirp := mirVec_pair_right hm g
    rcases hgm with h | h | h | h | h
    · have hmirp1 : pair (mirVec m g) m = 2 := by omega
      simp [titsSign, h, hmirp1]
    · have hmir_g : mirVec m g = g + m := by
        dsimp [mirVec]; rw [h]; ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      have hmirp1 : pair (mirVec m g) m = 1 := by omega
      simp only [titsSign, h, hmirp1, true_or, or_true, ↓reduceIte]
      rw [hmir_g, eps_bimult_exchange_and_cocycle.2.1 m g m]
      have hmm : eps m m = -1 := by rw [← sgm_eq_self]; exact sgm_root_eq_neg_one m hm
      have hsq1 : eps m g * eps m g = 1 := eps_sq m g
      rw [hmm]
      have hcalc : eps m g * -1 * eps m g = -(eps m g * eps m g) := by ring
      rw [hcalc, hsq1]; decide
    · have hmirp1 : pair (mirVec m g) m = 0 := by omega
      simp [titsSign, h, hmirp1]
    · have hmir_g : mirVec m g = g + (-m) := by
        dsimp [mirVec]; rw [h]; ext i
        simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring
      have hmirp1 : pair (mirVec m g) m = -1 := by omega
      simp only [titsSign, h, hmirp1, true_or, or_true, ↓reduceIte]
      rw [hmir_g, eps_bimult_exchange_and_cocycle.2.1 m g (-m), eps_neg_right, ← sgm_eq_self,
          sgm_root_eq_neg_one m hm]
      have hsq1 : eps m g * eps m g = 1 := eps_sq m g
      have hcalc : eps m g * -1 * eps m g = -(eps m g * eps m g) := by ring
      rw [hcalc, hsq1]; decide
    · have hmirp1 : pair (mirVec m g) m = -2 := by omega
      simp [titsSign, h, hmirp1]
  refine ⟨hsq, ?_⟩
  rw [hsq]; split_ifs <;> norm_num

/-- **Global E8 Lie-bracket automorphism:** on any triple `(a, b, a + b)` with `pair a b = -1`,
the Tits lift `n_m` satisfies `[n_m(e_a), n_m(e_b)] = n_m([e_a, e_b])`. -/
theorem tits_preserves_bracket {m : Vec8} (hm : pair m m = 2) {a b : Vec8}
    (hab : pair a b = -1)
    (ha : pair a m = -1 ∨ pair a m = 0 ∨ pair a m = 1)
    (hb : pair b m = -1 ∨ pair b m = 0 ∨ pair b m = 1)
    (habm : pair (a + b) m = -2 ∨ pair (a + b) m = -1 ∨ pair (a + b) m = 0 ∨
            pair (a + b) m = 1 ∨ pair (a + b) m = 2) :
    titsSign m a * titsSign m b * eps (mirVec m a) (mirVec m b) =
      eps a b * titsSign m (a + b) := by
  have hex : ∀ x y : Vec8, pair x y = 0 → eps x y = eps y x := by
    intro x y hxy
    have h1 := eps_bimult_exchange_and_cocycle.2.2.1 x y
    have hm0 : pair x y % 2 = 0 := by rw [hxy]; decide
    simp only [hm0, ↓reduceIte] at h1
    rcases eps_val x y with hx | hx <;> rcases eps_val y x with hy | hy <;> simp [hx, hy] at h1 ⊢
  have hex_neg : ∀ x y : Vec8, (pair x y = -1 ∨ pair x y = 1) → eps x y = -eps y x := by
    intro x y hxy
    have h1 := eps_bimult_exchange_and_cocycle.2.2.1 x y
    have hm1 : pair x y % 2 ≠ 0 := by rcases hxy with h | h <;> rw [h] <;> decide
    simp only [hm1, ↓reduceIte] at h1
    rcases eps_val x y with hx | hx <;> rcases eps_val y x with hy | hy <;> simp [hx, hy] at h1 ⊢
  have hadd_m : pair (a + b) m = pair a m + pair b m := pair_add_left a b m
  have hmm : eps m m = -1 := by rw [← sgm_eq_self]; exact sgm_root_eq_neg_one m hm
  have hm_neg : ∀ x : Vec8, eps x (-m) = eps x m := fun x => eps_neg_right x m
  have hm_negl : ∀ x : Vec8, eps (-m) x = eps m x := fun x => eps_neg_left m x
  rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb
  · -- (-1, -1): pair (a+b) m = -2, mirVec a = a+m, mirVec b = b+m
    have hs : pair (a + b) m = -2 := by rw [hadd_m, ha, hb]; norm_num
    have hmir_a : mirVec m a = a + m := by
      dsimp [mirVec]; rw [ha]; ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hmir_b : mirVec m b = b + m := by
      dsimp [mirVec]; rw [hb]; ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hs_not : ¬ ((-2 : ℤ) = -1 ∨ (-2 : ℤ) = 1) := by omega
    simp only [titsSign, ha, hb, hs, hs_not, true_or, or_true, ↓reduceIte, mul_one]
    rw [hmir_a, hmir_b, eps_bimult_exchange_and_cocycle.1, eps_bimult_exchange_and_cocycle.2.1,
        eps_bimult_exchange_and_cocycle.2.1, hmm]
    have ham : eps a m = -eps m a := hex_neg a m (Or.inl ha)
    rw [ham]
    rcases eps_val m a with h1 | h1 <;> rcases eps_val m b with h2 | h2 <;>
      rcases eps_val a b with h3 | h3 <;> simp [h1, h2, h3]
  · -- (-1, 0): pair (a+b) m = -1
    have hs : pair (a + b) m = -1 := by rw [hadd_m, ha, hb]; norm_num
    have hmir_a : mirVec m a = a + m := by
      dsimp [mirVec]; rw [ha]; ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hmir_b : mirVec m b = b := by
      dsimp [mirVec]; rw [hb]; ext i; simp only [Pi.sub_apply, zero_smul, Pi.zero_apply, sub_zero]
    have hb0 : ¬ ((0 : ℤ) = -1 ∨ (0 : ℤ) = 1) := by omega
    simp only [titsSign, ha, hb, hs, hb0, true_or, or_true, ↓reduceIte, mul_one]
    rw [hmir_a, hmir_b, eps_bimult_exchange_and_cocycle.1, eps_bimult_exchange_and_cocycle.2.1 m a b]
    have hmb : eps m b = eps b m := hex m b (by rw [pair_symm]; exact hb)
    have hsq1 : eps m a * eps m a = 1 := eps_sq m a
    rw [hmb]
    nlinarith
  · -- (-1, 1): pair (a+b) m = 0
    have hs : pair (a + b) m = 0 := by rw [hadd_m, ha, hb]; norm_num
    have hmir_a : mirVec m a = a + m := by
      dsimp [mirVec]; rw [ha]; ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hmir_b : mirVec m b = b + (-m) := by
      dsimp [mirVec]; rw [hb]; ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hs0 : ¬ ((0 : ℤ) = -1 ∨ (0 : ℤ) = 1) := by omega
    simp only [titsSign, ha, hb, hs, hs0, true_or, or_true, ↓reduceIte, mul_one]
    rw [hmir_a, hmir_b, eps_bimult_exchange_and_cocycle.1, eps_bimult_exchange_and_cocycle.2.1,
        eps_bimult_exchange_and_cocycle.2.1]
    simp only [hm_neg, hmm]
    have ham : eps a m = -eps m a := hex_neg a m (Or.inl ha)
    rw [ham]
    rcases eps_val m a with h1 | h1 <;> rcases eps_val m b with h2 | h2 <;>
      rcases eps_val a b with h3 | h3 <;> simp [h1, h2, h3]
  · -- (0, -1): pair (a+b) m = -1
    have hs : pair (a + b) m = -1 := by rw [hadd_m, ha, hb]; norm_num
    have hmir_a : mirVec m a = a := by
      dsimp [mirVec]; rw [ha]; ext i; simp only [Pi.sub_apply, zero_smul, Pi.zero_apply, sub_zero]
    have hmir_b : mirVec m b = b + m := by
      dsimp [mirVec]; rw [hb]; ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have ha0 : ¬ ((0 : ℤ) = -1 ∨ (0 : ℤ) = 1) := by omega
    simp only [titsSign, ha, hb, hs, ha0, true_or, or_true, ↓reduceIte, one_mul]
    rw [hmir_a, hmir_b, eps_bimult_exchange_and_cocycle.2.1 a b m,
        eps_bimult_exchange_and_cocycle.2.1 m a b]
    have ham : eps a m = eps m a := hex a m ha
    have hsq1 : eps m b * eps m b = 1 := eps_sq m b
    rw [ham]
    nlinarith
  · -- (0, 0): pair (a+b) m = 0
    have hs : pair (a + b) m = 0 := by rw [hadd_m, ha, hb]; norm_num
    have hmir_a : mirVec m a = a := by
      dsimp [mirVec]; rw [ha]; ext i; simp only [Pi.sub_apply, zero_smul, Pi.zero_apply, sub_zero]
    have hmir_b : mirVec m b = b := by
      dsimp [mirVec]; rw [hb]; ext i; simp only [Pi.sub_apply, zero_smul, Pi.zero_apply, sub_zero]
    have h0 : ¬ ((0 : ℤ) = -1 ∨ (0 : ℤ) = 1) := by omega
    simp only [titsSign, ha, hb, hs, h0, ↓reduceIte, mul_one, one_mul, hmir_a, hmir_b]
  · -- (0, 1): pair (a+b) m = 1
    have hs : pair (a + b) m = 1 := by rw [hadd_m, ha, hb]; norm_num
    have hmir_a : mirVec m a = a := by
      dsimp [mirVec]; rw [ha]; ext i; simp only [Pi.sub_apply, zero_smul, Pi.zero_apply, sub_zero]
    have hmir_b : mirVec m b = b + (-m) := by
      dsimp [mirVec]; rw [hb]; ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring
    have ha0 : ¬ ((0 : ℤ) = -1 ∨ (0 : ℤ) = 1) := by omega
    simp only [titsSign, ha, hb, hs, ha0, true_or, or_true, ↓reduceIte, one_mul]
    rw [hmir_a, hmir_b, eps_bimult_exchange_and_cocycle.2.1 a b (-m), hm_neg,
        eps_bimult_exchange_and_cocycle.2.1 m a b]
    have ham : eps a m = eps m a := hex a m ha
    have hsq1 : eps m b * eps m b = 1 := eps_sq m b
    rw [ham]
    nlinarith
  · -- (1, -1): pair (a+b) m = 0
    have hs : pair (a + b) m = 0 := by rw [hadd_m, ha, hb]; norm_num
    have hmir_a : mirVec m a = a + (-m) := by
      dsimp [mirVec]; rw [ha]; ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hmir_b : mirVec m b = b + m := by
      dsimp [mirVec]; rw [hb]; ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hs0 : ¬ ((0 : ℤ) = -1 ∨ (0 : ℤ) = 1) := by omega
    simp only [titsSign, ha, hb, hs, hs0, true_or, or_true, ↓reduceIte, mul_one]
    rw [hmir_a, hmir_b, eps_bimult_exchange_and_cocycle.1, eps_bimult_exchange_and_cocycle.2.1,
        eps_bimult_exchange_and_cocycle.2.1]
    simp only [hm_negl, hmm]
    have ham : eps a m = -eps m a := hex_neg a m (Or.inr ha)
    rw [ham]
    rcases eps_val m a with h1 | h1 <;> rcases eps_val m b with h2 | h2 <;>
      rcases eps_val a b with h3 | h3 <;> simp [h1, h2, h3]
  · -- (1, 0): pair (a+b) m = 1
    have hs : pair (a + b) m = 1 := by rw [hadd_m, ha, hb]; norm_num
    have hmir_a : mirVec m a = a + (-m) := by
      dsimp [mirVec]; rw [ha]; ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hmir_b : mirVec m b = b := by
      dsimp [mirVec]; rw [hb]; ext i; simp only [Pi.sub_apply, zero_smul, Pi.zero_apply, sub_zero]
    have hb0 : ¬ ((0 : ℤ) = -1 ∨ (0 : ℤ) = 1) := by omega
    simp only [titsSign, ha, hb, hs, hb0, true_or, or_true, ↓reduceIte, mul_one]
    rw [hmir_a, hmir_b, eps_bimult_exchange_and_cocycle.1, hm_negl,
        eps_bimult_exchange_and_cocycle.2.1 m a b]
    have hsq1 : eps m a * eps m a = 1 := eps_sq m a
    nlinarith
  · -- (1, 1): pair (a+b) m = 2
    have hs : pair (a + b) m = 2 := by rw [hadd_m, ha, hb]; norm_num
    have hmir_a : mirVec m a = a + (-m) := by
      dsimp [mirVec]; rw [ha]; ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hmir_b : mirVec m b = b + (-m) := by
      dsimp [mirVec]; rw [hb]; ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hs2 : ¬ ((2 : ℤ) = -1 ∨ (2 : ℤ) = 1) := by omega
    simp only [titsSign, ha, hb, hs, hs2, true_or, or_true, ↓reduceIte, mul_one]
    rw [hmir_a, hmir_b, eps_bimult_exchange_and_cocycle.1, eps_bimult_exchange_and_cocycle.2.1,
        eps_bimult_exchange_and_cocycle.2.1]
    simp only [hm_neg, hm_negl, hmm]
    have ham : eps a m = -eps m a := hex_neg a m (Or.inr ha)
    rw [ham]
    rcases eps_val m a with h1 | h1 <;> rcases eps_val m b with h2 | h2 <;>
      rcases eps_val a b with h3 | h3 <;> simp [h1, h2, h3]

/-- **Quarter-turn `sl₂(m)` theorem (spin-1/2 doublet block `(e_g, e_{g+m})`):**
On every `2`-dimensional root string with `s = eps m g ∈ {±1}`,
`n = exp(ad e) exp(-ad f) exp(ad e)` equals the generator `X = ad(e - f)` of rotations
satisfying `X² = -1` and `exp((π/2) X) = cos(π/2) • 1 + sin(π/2) • X = X`, mapping
`e_g ↦ s • e_{g+m}` and `e_{g+m} ↦ (-s) • e_g`. -/
theorem quarter_turn_spin_half (s : ℝ) (hs : s * s = 1) :
    let E : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; s, 0]
    let F : Matrix (Fin 2) (Fin 2) ℝ := !![0, s; 0, 0]
    let X : Matrix (Fin 2) (Fin 2) ℝ := E - F
    E * E = 0 ∧ F * F = 0 ∧
    E * F - F * E = !![-1, 0; 0, 1] ∧
    (1 + E) * (1 - F) * (1 + E) = X ∧
    X * X = -1 ∧
    X * (X * X + 1) = 0 ∧
    (Real.cos (Real.pi / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
      Real.sin (Real.pi / 2) • X) = X ∧
    X *ᵥ ![1, 0] = ![0, s] ∧
    X *ᵥ ![0, 1] = ![-s, 0] := by
  intro E F X
  rcases mul_self_eq_one_iff.mp hs with rfl | rfl
  · have hE : E * E = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [E]
    have hF : F * F = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [F]
    have hEF : E * F - F * E = !![(-1 : ℝ), 0; 0, 1] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [E, F]
    have hTits : (1 + E) * (1 - F) * (1 + E) = X := by
      ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [E, F, X, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
    have hX2 : X * X = -1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [E, F, X, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
    have hX3 : X * (X * X + 1) = 0 := by rw [hX2, neg_add_cancel, mul_zero]
    have hQuarter : (Real.cos (Real.pi / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        Real.sin (Real.pi / 2) • X) = X := by
      rw [Real.cos_pi_div_two, Real.sin_pi_div_two, zero_smul, zero_add, one_smul]
    have hv0 : X *ᵥ ![1, 0] = ![0, 1] := by
      ext i; fin_cases i <;> simp [E, F, X, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hv1 : X *ᵥ ![0, 1] = ![-1, 0] := by
      ext i; fin_cases i <;> simp [E, F, X, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    exact ⟨hE, hF, hEF, hTits, hX2, hX3, hQuarter, hv0, hv1⟩
  · have hE : E * E = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [E]
    have hF : F * F = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [F]
    have hEF : E * F - F * E = !![(-1 : ℝ), 0; 0, 1] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [E, F]
    have hTits : (1 + E) * (1 - F) * (1 + E) = X := by
      ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [E, F, X, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
    have hX2 : X * X = -1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [E, F, X, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
    have hX3 : X * (X * X + 1) = 0 := by rw [hX2, neg_add_cancel, mul_zero]
    have hQuarter : (Real.cos (Real.pi / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        Real.sin (Real.pi / 2) • X) = X := by
      rw [Real.cos_pi_div_two, Real.sin_pi_div_two, zero_smul, zero_add, one_smul]
    have hv0 : X *ᵥ ![1, 0] = ![0, -1] := by
      ext i; fin_cases i <;> simp [E, F, X, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hv1 : X *ᵥ ![0, 1] = ![-(-1 : ℝ), 0] := by
      ext i; fin_cases i <;> simp [E, F, X, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    exact ⟨hE, hF, hEF, hTits, hX2, hX3, hQuarter, hv0, hv1⟩

/-- **Quarter-turn `sl₂(m)` theorem (spin-1 adjoint block `(e_m, h_m, f_m)`):**
With `f_m = sgm(-m) • e_{-m} = -e_{-m}`, `X = ad(e_m - f_m)` satisfies `X (X² + 4) = 0`,
and `n_m = exp(ad e) exp(-ad f) exp(ad e) = exp((π/2) X) = P₀ + (cos π + (X/2) sin π) P₂ = 1 + (1/2) • X²`
maps `(e_m, h_m, e_{-m}) ↦ (e_{-m}, -h_m, e_m)` (`titsSign = +1` on `±m`). -/
theorem quarter_turn_spin_one :
    let E : Matrix (Fin 3) (Fin 3) ℝ := !![0, -2, 0; 0, 0, 1; 0, 0, 0]
    let F : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 0; -1, 0, 0; 0, 2, 0]
    let X : Matrix (Fin 3) (Fin 3) ℝ := E - F
    let P0 : Matrix (Fin 3) (Fin 3) ℝ := 1 + (1 / 4 : ℝ) • (X * X)
    let P2 : Matrix (Fin 3) (Fin 3) ℝ := -(1 / 4 : ℝ) • (X * X)
    E * E * E = 0 ∧ F * F * F = 0 ∧
    E * F - F * E = !![2, 0, 0; 0, 0, 0; 0, 0, -2] ∧
    X * (X * X + (4 : ℝ) • 1) = 0 ∧
    P0 + P2 = 1 ∧ P0 * P2 = 0 ∧ P0 * P0 = P0 ∧ P2 * P2 = P2 ∧
    (1 + E + (1 / 2 : ℝ) • (E * E)) * (1 - F + (1 / 2 : ℝ) • (F * F)) *
      (1 + E + (1 / 2 : ℝ) • (E * E)) =
      P0 + (Real.cos Real.pi • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
        (Real.sin Real.pi / 2) • X) * P2 ∧
    (P0 + (Real.cos Real.pi • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
      (Real.sin Real.pi / 2) • X) * P2) = !![0, 0, -1; 0, -1, 0; -1, 0, 0] := by
  intro E F X P0 P2
  have hE3 : E * E * E = 0 := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [E]
  have hF3 : F * F * F = 0 := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [F]
  have hEF : E * F - F * E = !![(2 : ℝ), 0, 0; 0, 0, 0; 0, 0, -2] := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [E, F]
  have hX3 : X * (X * X + (4 : ℝ) • 1) = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [E, F, X, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]
  have hsum : P0 + P2 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [P0, P2, E, F, X, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]
  have hP02 : P0 * P2 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [P0, P2, E, F, X, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]
  have hP00 : P0 * P0 = P0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [P0, E, F, X, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]
  have hP22 : P2 * P2 = P2 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [P2, E, F, X, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]
  have hExp : P0 + (Real.cos Real.pi • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
      (Real.sin Real.pi / 2) • X) * P2 = !![0, 0, -1; 0, -1, 0; -1, 0, 0] := by
    rw [Real.cos_pi, Real.sin_pi, zero_div, zero_smul, add_zero]
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [P0, P2, E, F, X, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]
  have hTits : (1 + E + (1 / 2 : ℝ) • (E * E)) * (1 - F + (1 / 2 : ℝ) • (F * F)) *
      (1 + E + (1 / 2 : ℝ) • (E * E)) =
      P0 + (Real.cos Real.pi • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
        (Real.sin Real.pi / 2) • X) * P2 := by
    rw [hExp]
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [E, F, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]
  exact ⟨hE3, hF3, hEF, hX3, hsum, hP02, hP00, hP22, hTits, hExp⟩

/-- **Application to `mover4X` on all `240` E8 roots (`rl`):**
- On the `90` three-generation matter roots and `10` `{4, X}` five-bar roots: `pair r mover4X = 0`,
  so `mirVec mover4X r = r`, `titsSign mover4X r = 1`, and `n^2 = +1`.
- On all `100` leftover matter roots (`pairedLeftoverV8`): `pair r mover4X = -1 ∨ pair r mover4X = 1`,
  and `n^2 = -1` (`titsSign mover4X (mirVec mover4X r) * titsSign mover4X r = -1`);
- For every `(a, b) ∈ pairs50V8`, `mirVec mover4X (ofV8 a) = ofV8 b` and `mirVec mover4X (ofV8 b) = ofV8 a`
  with product of Tits signs `-1`. -/
theorem mover4X_quarter_turn_on_rl :
    (∀ r ∈ rl, inThree123V8 (tickKind r) (toV8 r) = true ∨ fbarOn4XV8 (tickKind r) (toV8 r) = true →
      pair r mover4X = 0 ∧ mirVec mover4X r = r ∧ titsSign mover4X r = 1) ∧
    (∀ r ∈ rl, pairedLeftoverV8 (tickKind r) (toV8 r) = true →
      (pair r mover4X = -1 ∨ pair r mover4X = 1) ∧
      titsSign mover4X (mirVec mover4X r) * titsSign mover4X r = -1) ∧
    (∀ p ∈ pairs50V8,
      mirVec mover4X (ofV8 p.1) = ofV8 p.2 ∧ mirVec mover4X (ofV8 p.2) = ofV8 p.1 ∧
      titsSign mover4X (ofV8 p.1) * titsSign mover4X (ofV8 p.2) = -1) := by
  have hm2 : pair mover4X mover4X = 2 := by decide +kernel
  have hr_pair_bd : ∀ r ∈ rl,
      pair r mover4X = -2 ∨ pair r mover4X = -1 ∨ pair r mover4X = 0 ∨
      pair r mover4X = 1 ∨ pair r mover4X = 2 := by
    intro r hr
    have hok : (rl.all fun x =>
        decide (pair x mover4X = -2 ∨ pair x mover4X = -1 ∨ pair x mover4X = 0 ∨
                pair x mover4X = 1 ∨ pair x mover4X = 2)) = true := by
      decide +kernel
    exact decide_eq_true_eq.mp (List.all_eq_true.mp hok r hr)
  refine ⟨?_, ?_, ?_⟩
  · intro r hr hclass
    have hp0 : pair r mover4X = 0 := one_mover_pairs_leftovers.2.1 r hr hclass
    have hmir : mirVec mover4X r = r := by
      dsimp [mirVec]; rw [hp0]; ext i; simp only [Pi.sub_apply, zero_smul, Pi.zero_apply, sub_zero]
    have hts : titsSign mover4X r = 1 := by
      have h0 : ¬ ((0 : ℤ) = -1 ∨ (0 : ℤ) = 1) := by omega
      simp [titsSign, hp0, h0]
    exact ⟨hp0, hmir, hts⟩
  · intro r hr hleft
    have hmem := one_mover_pairs_leftovers.2.2.2 r hr hleft
    have hp_all : (pairs50V8.all fun p =>
        decide (pair (ofV8 p.1) mover4X = -1 ∧ pair (ofV8 p.2) mover4X = 1)) = true := by
      decide +kernel
    have hmem_flat : toV8 r ∈ (pairs50V8.flatMap fun p => [p.1, p.2]) := hmem
    rw [List.mem_flatMap] at hmem_flat
    obtain ⟨p, hp_in, hrv⟩ := hmem_flat
    have hpp := decide_eq_true_eq.mp (List.all_eq_true.mp hp_all p hp_in)
    have hof_to : ofV8 (toV8 r) = r := by ext i; fin_cases i <;> rfl
    have hpm1 : pair r mover4X = -1 ∨ pair r mover4X = 1 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hrv
      rcases hrv with h1 | h2
      · left; have hr1 : r = ofV8 p.1 := by rw [← h1, hof_to]
        rw [hr1]; exact hpp.1
      · right; have hr2 : r = ofV8 p.2 := by rw [← h2, hof_to]
        rw [hr2]; exact hpp.2
    have hsq := (titsSign_sq_and_pow4 hm2 r (hr_pair_bd r hr)).1
    have hmod : pair r mover4X % 2 ≠ 0 := by rcases hpm1 with h | h <;> rw [h] <;> decide
    simp only [hmod, ↓reduceIte] at hsq
    exact ⟨hpm1, hsq⟩
  · intro p hp
    have hp_all : (pairs50V8.all fun p =>
        decide (pair (ofV8 p.1) mover4X = -1 ∧ pair (ofV8 p.2) mover4X = 1 ∧
                ofV8 p.2 = ofV8 p.1 + mover4X)) = true := by
      decide +kernel
    have hpp := decide_eq_true_eq.mp (List.all_eq_true.mp hp_all p hp)
    have hm1 : mirVec mover4X (ofV8 p.1) = ofV8 p.2 := by
      dsimp [mirVec]; rw [hpp.1, hpp.2.2]; ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hm2v : mirVec mover4X (ofV8 p.2) = ofV8 p.1 := by
      rw [← hm1]; exact mirVec_involutive hm2 (ofV8 p.1)
    have hsq := (titsSign_sq_and_pow4 hm2 (ofV8 p.1) (by right; left; exact hpp.1)).1
    have hmod : pair (ofV8 p.1) mover4X % 2 ≠ 0 := by rw [hpp.1]; decide
    simp only [hmod, ↓reduceIte] at hsq
    rw [hm1, mul_comm] at hsq
    exact ⟨hm1, hm2v, hsq⟩

/-- Explicit witness for `M2`:
- `m = mover4X ∈ rl`, `r₀ = ![0, 0, 0, 1, 1, 1, 0, 0] ∈ rl` (`inThree123V8`: `n = +1`, `n² = +1`);
- `p₀ = pairs50V8.head!` (`Q4`/`QX` style leftover pair: `n² = -1`). -/
theorem witness_quarter_turn :
    mover4X ∈ rl ∧
    let r0 : Vec8 := ![0, 0, 0, 1, 1, 1, 0, 0]
    r0 ∈ rl ∧ pair r0 mover4X = 0 ∧ titsSign mover4X r0 = 1 ∧
    let p0 := pairs50V8.head (by decide)
    ofV8 p0.1 ∈ rl ∧ ofV8 p0.2 ∈ rl ∧
    pair (ofV8 p0.1) mover4X = -1 ∧
    titsSign mover4X (ofV8 p0.1) * titsSign mover4X (ofV8 p0.2) = -1 := by
  have hm := one_mover_pairs_leftovers.1.1
  have hr0 : (![0, 0, 0, 1, 1, 1, 0, 0] : Vec8) ∈ rl := by decide +kernel
  have hp0 : pair (![0, 0, 0, 1, 1, 1, 0, 0] : Vec8) mover4X = 0 := by decide
  have hts0 : titsSign mover4X (![0, 0, 0, 1, 1, 1, 0, 0] : Vec8) = 1 := by
    have h0 : ¬ ((0 : ℤ) = -1 ∨ (0 : ℤ) = 1) := by omega
    simp [titsSign, hp0, h0]
  have hp_mem : pairs50V8.head (by decide) ∈ pairs50V8 := List.head_mem (by decide)
  have hmp := mover4X_quarter_turn_on_rl.2.2 _ hp_mem
  have hpa : ofV8 (pairs50V8.head (by decide)).1 ∈ rl := by decide +kernel
  have hpb : ofV8 (pairs50V8.head (by decide)).2 ∈ rl := by decide +kernel
  have hpair_a : pair (ofV8 (pairs50V8.head (by decide)).1) mover4X = -1 := by decide
  exact ⟨hm, hr0, hp0, hts0, hpa, hpb, hpair_a, hmp.2.2⟩

#print axioms mirVec_eq_lineOfSix_mir
#print axioms mirVec_involutive
#print axioms mirVec_pair
#print axioms titsSign_sq_and_pow4
#print axioms tits_preserves_bracket
#print axioms quarter_turn_spin_half
#print axioms quarter_turn_spin_one
#print axioms mover4X_quarter_turn_on_rl
#print axioms witness_quarter_turn

end Physics.Masses.TheMirrorIsAQuarterTurn