import Physics.Particles.EdgeAxes
import Mathlib

/-!
# 256-cut half-day weakpair reflections, `Z_GUT` bridge, `E8` spherical 2-designs, and exact degree-4 `Delta_4` SOS bounds

**Records:** CRY-324
**Shows:**
- §1 The 8 half-day `weakpair` roots, `D_4` Hamming cube, and 256-cut `dayVec + r = 2*T_half` & `Z_GUT` bridge (`CRY-314`, `CRY-316`, `CRY-322`): `rWeak_gram_hamming`, `dayVec_add_rCut_eq`, `linRefl9_source_flip_rCut`, `stepOrd_bip_iter15`, `source_flip_iter15`, `halfDay_256_geometry_and_ZGUT`.
- §2 Action of all 8 `s_{rWeak a b c}` on the 64 certified matter roots (`CRY-316`): `rWeak_matter_action`.
- §3 Exact `E8` spherical 2-design isotropicity over `ℝ` (`CRY-310`, `CRY-314`): `e8_spherical_2design`.
- §4 Exact degree-4 `Delta_4` 4+4 wire SOS identity and global bounds `[-3/16, +3/64]` over `ℝ` (`CRY-314`, Hostile Read I): `delta4_wire_identity`, `delta4_global_bounds`, `delta4_tight_kMatter_and_pfMinus`.
**Does not show:**
- Bourbaki `E8` and `EDGES9` from `EdgeAxes.lean`, matter parity `P_F` (`r 5 % 2 != 0`), Standard Model linear charge readings (`threeQ`, `fortyEightZ`, `hml3`, `c1`, `c2`, `copy1..copy4`), and the `E8` wire-coordinate transform `toWire2` (`W2 * W2^T = 4 * C8`).
- Textbook: reflection conjugation on a root system, Steinberg tree source-flip conjugation, spherical 2-design second-moment isotropicity, and polynomial sum-of-squares bounds.
- model's own: exact 8-root `D_4` Hamming-cube weakpair family `rWeak a b c` (`pair8 = 2 - d_H`); exact XOR laws giving `W_9(o)^{15} = s_{rCut o}` and `dayVec o + rCut o = 2 * halfDayVec o` across all 256 `EDGES9` cuts; universal source-flip propagation `source_flip_iter15` from the bipartite base case.
**Rests on:** none (mathematics only)
-/

namespace Physics.Tick.HalfDayWeakpair

open Physics.E8.Storeys Matrix Physics.Billiard.Ten Physics.Billiard.WebMotion Physics.SpaceTime.TitsShift
  Physics.Particles.EdgeAxes

/-! ## §1 The 8 half-day `weakpair` roots, `D_4` cube, and 256-cut `Z_GUT` bridge -/

/-- Exact reflection of `x : Fin 8 → ℤ` in a root `r : Fin 8 → ℤ` (`q8 r = 2`). -/
def reflRoot8 (r x : Fin 8 → ℤ) : Fin 8 → ℤ := x - pair8 r x • r

theorem reflRoot8_neg (r x : Fin 8 → ℤ) : reflRoot8 (-r) x = reflRoot8 r x := by
  unfold reflRoot8
  have h : pair8 (-r) x = -pair8 r x := by
    have := pair8_smul_left (-1) r x
    simpa using this
  rw [h]
  ext i; simp

theorem pair8_sub_right (a b c : Fin 8 → ℤ) : pair8 a (b - c) = pair8 a b - pair8 a c := by
  rw [pair8_symm, pair8_sub_left, pair8_symm b, pair8_symm c]

theorem linRefl9_pair8 (v : Fin 9) (x y : Fin 8 → ℤ) :
    pair8 (linRefl9 v x) (linRefl9 v y) = pair8 x y := by
  match v with
  | ⟨0, _⟩ =>
    simp only [linRefl9, sTheta]
    rw [pair8_sub_left, pair8_smul_left, pair8_sub_right, pair8_sub_right,
      pair8_smul_right, pair8_smul_right, pair8_theta_theta, pair8_symm θ y]
    ring
  | ⟨j + 1, hj⟩ =>
    simp only [linRefl9]
    rw [pair8_s8_left, s8_invol]

theorem linRefl9_invol (v : Fin 9) (x : Fin 8 → ℤ) : linRefl9 v (linRefl9 v x) = x := by
  match v with
  | ⟨0, _⟩ => exact sTheta_invol x
  | ⟨j + 1, hj⟩ => exact s8_invol ⟨j, by omega⟩ x

theorem linRefl9_reflRoot8_conj (v : Fin 9) (r x : Fin 8 → ℤ) :
    linRefl9 v (reflRoot8 r (linRefl9 v x)) = reflRoot8 (linRefl9 v r) x := by
  unfold reflRoot8
  have hsub : linRefl9 v (linRefl9 v x - pair8 r (linRefl9 v x) • r) =
      linRefl9 v (linRefl9 v x) - pair8 r (linRefl9 v x) • linRefl9 v r := by
    have ha := linRefl9_add v (linRefl9 v x) (-(pair8 r (linRefl9 v x) • r))
    have hn := linRefl9_smul v (-pair8 r (linRefl9 v x)) r
    have h1 : linRefl9 v x - pair8 r (linRefl9 v x) • r =
        linRefl9 v x + (-pair8 r (linRefl9 v x)) • r := by ext k; simp; ring
    rw [h1, linRefl9_add, hn]
    ext k; simp; ring
  rw [hsub, linRefl9_invol]
  have hp : pair8 r (linRefl9 v x) = pair8 (linRefl9 v r) x := by
    rw [← linRefl9_pair8 v r (linRefl9 v x), linRefl9_invol]
  rw [hp]

/-- The 8 half-day `weakpair` positive roots `r(a, b, c) = (1, 1+a, 2, 3, 2+b, 2, 1+c, 1)`. -/
def rWeak (a b c : Bool) : Fin 8 → ℤ :=
  ![1, 1 + bitInt a, 2, 3, 2 + bitInt b, 2, 1 + bitInt c, 1]

/-- Hamming distance `0..3` on `{0, 1}^3`. -/
def hamming3 (a1 b1 c1 a2 b2 c2 : Bool) : ℤ :=
  (if a1 != a2 then 1 else 0) + (if b1 != b2 then 1 else 0) + (if c1 != c2 then 1 else 0)

/-- **Exact `D_4` Hamming-cube pairing matrix of the 8 half-day `weakpair` roots (`CRY-322`):**
`pair8 (rWeak a1 b1 c1) (rWeak a2 b2 c2) = 2 - hamming3 a1 b1 c1 a2 b2 c2`. -/
theorem rWeak_gram_hamming (a1 b1 c1 a2 b2 c2 : Bool) :
    pair8 (rWeak a1 b1 c1) (rWeak a2 b2 c2) = 2 - hamming3 a1 b1 c1 a2 b2 c2 := by
  cases a1 <;> cases b1 <;> cases c1 <;> cases a2 <;> cases b2 <;> cases c2 <;> decide +kernel

/-- Exact XOR laws for `(a, b, c)` in `EdgeAxes.lean`'s `EDGES9` orientation convention (`CRY-314`). -/
def cutC (o : Fin 8 → Bool) : Bool := !(xor (o 6) (o 7))
def cutB (o : Fin 8 → Bool) : Bool := !(xor (xor (xor (o 4) (o 5)) (o 6)) (o 7))
def cutA (o : Fin 8 → Bool) : Bool :=
  xor (xor (xor (xor (xor (o 2) (o 3)) (o 4)) (o 5)) (o 6)) (o 7)

/-- The half-day `weakpair` root `r(o)` assigned to any of the 256 orientations `o : Fin 8 → Bool`. -/
def rCut (o : Fin 8 → Bool) : Fin 8 → ℤ := rWeak (cutA o) (cutB o) (cutC o)

/-- The exact half-day translate `T_half(o) = (dayVec o + rCut o) / 2`. -/
def halfDayVec (o : Fin 8 → Bool) : Fin 8 → ℤ := fun i => (dayVec o i + rCut o i) / 2

theorem orient_eq_vec (o : Fin 8 → Bool) :
    o = ![o 0, o 1, o 2, o 3, o 4, o 5, o 6, o 7] := by
  ext k; fin_cases k <;> rfl

/-- **Exact 256-cut half-day identity (`CRY-316`):** `dayVec o + rCut o = 2 • halfDayVec o`
(hence `dayVec o ≡ rCut o (mod 2)` identically across all 256 cuts). -/
theorem dayVec_add_rCut_eq (o : Fin 8 → Bool) :
    dayVec o + rCut o = (2 : ℤ) • halfDayVec o := by
  have heven : ∀ (o0 o1 o2 o3 o4 o5 o6 o7 : Bool) (i : Fin 8),
      let f : Fin 8 → Bool := ![o0, o1, o2, o3, o4, o5, o6, o7]
      (dayVec f i + rCut f i) % 2 = 0 := by
    decide +kernel
  have hmod : ∀ i : Fin 8, (dayVec o i + rCut o i) % 2 = 0 := by
    intro i
    rw [orient_eq_vec o]
    exact heven (o 0) (o 1) (o 2) (o 3) (o 4) (o 5) (o 6) (o 7) i
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, halfDayVec]
  have := hmod i
  omega

/-- **Source-flip propagation of `rCut` and `halfDayVec` across all 256 cuts (`CRY-314, CRY-316`):**
for EVERY valid source flip `(v, o)`, `linRefl9 v (rCut o) = ± rCut (flipNode v o)` and
`reflect9 v (reflRoot8 (rCut o) (reflect9 v 0) + halfDayVec o) = halfDayVec (flipNode v o)`. -/
theorem linRefl9_source_flip_rCut (v : Fin 9) (o : Fin 8 → Bool) (hs : isSource v o = true) :
    (linRefl9 v (rCut o) = rCut (flipNode v o) ∨ linRefl9 v (rCut o) = -(rCut (flipNode v o))) ∧
    reflect9 v (reflRoot8 (rCut o) (reflect9 v 0) + halfDayVec o) = halfDayVec (flipNode v o) := by
  have hall : ∀ (v : Fin 9) (o0 o1 o2 o3 o4 o5 o6 o7 : Bool),
      let f : Fin 8 → Bool := ![o0, o1, o2, o3, o4, o5, o6, o7]
      isSource v f = true →
        (linRefl9 v (rCut f) = rCut (flipNode v f) ∨
          linRefl9 v (rCut f) = -(rCut (flipNode v f))) ∧
        reflect9 v (reflRoot8 (rCut f) (reflect9 v 0) + halfDayVec f) =
          halfDayVec (flipNode v f) := by
    decide +kernel
  rw [orient_eq_vec o] at hs ⊢
  exact hall v (o 0) (o 1) (o 2) (o 3) (o 4) (o 5) (o 6) (o 7) hs

/-- Affine `9 x 9` matrix for `x ↦ reflRoot8 r x + t` on `embedAff x`. -/
def e8Col (r : Fin 8 → ℤ) (j : Fin 8) : ℤ := ∑ m : Fin 8, e8Entry j m * r m

def affHalfDay (r t : Fin 8 → ℤ) : Matrix (Fin 9) (Fin 9) ℤ :=
  Matrix.of fun i j =>
    if hi : i.val < 8 then
      if hj : j.val < 8 then
        (if i = j then 1 else 0) - r ⟨i.val, hi⟩ * e8Col r ⟨j.val, hj⟩
      else t ⟨i.val, hi⟩
    else if i = j then 1 else 0

theorem M_bipAff_pow15 :
    M_bipAff ^ 15 = affHalfDay (rCut bipOrient) (halfDayVec bipOrient) := by
  decide +kernel

/-- **Bipartite base case for the 15-step half-day (`CRY-311, CRY-314`):**
`(stepOrd bipOrd)^[15] x = reflRoot8 (rCut bipOrient) x + halfDayVec bipOrient` for EVERY `x : Fin 8 → ℤ`. -/
theorem stepOrd_bip_iter15 (x : Fin 8 → ℤ) :
    (stepOrd bipOrd)^[15] x = reflRoot8 (rCut bipOrient) x + halfDayVec bipOrient := by
  have hiter : ∀ n : ℕ, (M_bipAff ^ n) *ᵥ embedAff x = embedAff ((stepOrd bipOrd)^[n] x) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, stepOrd_bip_aff, Function.iterate_succ_apply']
  have h15 := hiter 15
  rw [M_bipAff_pow15] at h15
  ext k
  have hk := congrFun h15 (Fin.castSucc k)
  simp only [Matrix.mulVec, dotProduct, affHalfDay, Matrix.of_apply, embedAff] at hk
  rw [Fin.sum_univ_castSucc] at hk
  simp only [Fin.val_castSucc, k.isLt, dite_true, Fin.eta, Fin.last] at hk
  have h8 : ¬ (8 : ℕ) < 8 := by omega
  simp only [h8, dite_false] at hk
  have hsum : ∑ j : Fin 8,
      ((if Fin.castSucc k = Fin.castSucc j then (1 : ℤ) else 0) -
        rCut bipOrient k * e8Col (rCut bipOrient) j) * x j =
      x k - pair8 (rCut bipOrient) x * rCut bipOrient k := by
    have hterm : ∀ j : Fin 8,
        ((if Fin.castSucc k = Fin.castSucc j then (1 : ℤ) else 0) -
          rCut bipOrient k * e8Col (rCut bipOrient) j) * x j =
        (if j = k then x j else 0) -
          rCut bipOrient k * (e8Col (rCut bipOrient) j * x j) := by
      intro j
      by_cases hjk : j = k
      · subst hjk; simp; ring
      · have hne : Fin.castSucc k ≠ Fin.castSucc j := fun h => hjk (Fin.castSucc_inj.mp h).symm
        simp [hne, hjk]; ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      ← Finset.mul_sum]
    have hdot : ∑ j : Fin 8, e8Col (rCut bipOrient) j * x j = pair8 (rCut bipOrient) x := by
      rw [pair8_symm]
      simp only [pair8, e8Col, e8Entry, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [hdot]; ring
  have hsum' : ∑ j : Fin 8,
      (if hj : j.val < 8 then
          (if Fin.castSucc k = Fin.castSucc j then (1 : ℤ) else 0) -
            rCut bipOrient k * e8Col (rCut bipOrient) ⟨j.val, hj⟩
        else halfDayVec bipOrient k) *
      (if hj : j.val < 8 then x ⟨j.val, hj⟩ else 1) =
      x k - pair8 (rCut bipOrient) x * rCut bipOrient k := by
    convert hsum using 2 with j
    simp [j.isLt]
  rw [hsum'] at hk
  simp only [Pi.add_apply, reflRoot8, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  linarith

theorem reflect9_eq_add (v : Fin 9) (x : Fin 8 → ℤ) :
    reflect9 v x = linRefl9 v x + reflect9 v 0 := by
  match v with
  | ⟨0, _⟩ =>
    simp only [reflect9, linRefl9, sTheta]
    have h0 : pair8 0 θ = 0 := by simp [pair8, dotProduct]
    rw [h0]; ext k; simp
  | ⟨j + 1, hj⟩ =>
    simp only [reflect9, linRefl9]
    have h0 : s8 ⟨j, by omega⟩ 0 = 0 := by simpa using s8_smul ⟨j, by omega⟩ 0 0
    rw [h0]; ext k; simp

/-- **Universal source-flip propagation for the 15-step half-day (`CRY-314, CRY-316`):**
moving a leading source mirror `v` to the back conjugates `(stepOrd)^[15]` from
`reflRoot8 (rCut o) x + halfDayVec o` to `reflRoot8 (rCut (flipNode v o)) x + halfDayVec (flipNode v o)`
on ALL `x : Fin 8 → ℤ`. Together with `stepOrd_bip_iter15` and `EdgeAxes.all_256_orientations_reachable`,
this proves the exact half-day formula across all 256 orientations of `EDGES9`. -/
theorem source_flip_iter15 (v : Fin 9) (rest : List (Fin 9)) (o : Fin 8 → Bool)
    (hs : isSource v o = true)
    (h15 : ∀ x, (stepOrd (v :: rest))^[15] x = reflRoot8 (rCut o) x + halfDayVec o) :
    ∀ x, (stepOrd (rest ++ [v]))^[15] x =
      reflRoot8 (rCut (flipNode v o)) x + halfDayVec (flipNode v o) := by
  intro x
  have hconj : stepOrd (rest ++ [v]) = fun y => reflect9 v (stepOrd (v :: rest) (reflect9 v y)) := by
    funext y
    unfold stepOrd
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, List.foldl_cons, reflect9_invol]
  rw [hconj, iter_conj (reflect9 v) (stepOrd (v :: rest)) (reflect9_invol v) 15 x,
    h15 (reflect9 v x)]
  have hlin_refl : ∀ y z : Fin 8 → ℤ, reflRoot8 (rCut o) (y + z) =
      reflRoot8 (rCut o) y + reflRoot8 (rCut o) z := by
    intro y z
    unfold reflRoot8
    have hp : pair8 (rCut o) (y + z) = pair8 (rCut o) y + pair8 (rCut o) z := by
      rw [pair8_symm, pair8_add_left, pair8_symm y, pair8_symm z]
    rw [hp]; ext k; simp; ring
  have hflip := linRefl9_source_flip_rCut v o hs
  have hr : reflRoot8 (linRefl9 v (rCut o)) x = reflRoot8 (rCut (flipNode v o)) x := by
    rcases hflip.1 with hpos | hneg
    · rw [hpos]
    · rw [hneg, reflRoot8_neg]
  rw [reflect9_eq_add v x, hlin_refl, reflect9_eq_add v _, linRefl9_add, linRefl9_add,
    linRefl9_reflRoot8_conj, hr]
  have ht := hflip.2
  rw [reflect9_eq_add v _, linRefl9_add] at ht
  ext k
  have htk := congrFun ht k
  simp only [Pi.add_apply] at htk ⊢
  linarith

/-- **Complete 256-cut half-day geometry and `Z_GUT` = neutral `weakpair` bridge (`CRY-314, CRY-316`):**
for EVERY one of the 256 orientations `o : Fin 8 → Bool`:
1. `rCut o` is a certified `E8` root in `storey 8` (`rCut o 7 = 1`, `pair8 (rCut o) θ = 1`),
   with `P_F = +1` (`rCut o 5 % 2 = 0`) and `hml3 (rCut o) = 0`;
2. `pair8 (dayVec o) (rCut o) = 0`, `pair8 (halfDayVec o) (rCut o) = 1`, and `q8 (halfDayVec o) = 8`;
3. **`threeQ (rCut o) = 0 ↔ o 2 = o 3 ↔ fortyEightZ (dayVec o) = 0`**: electrical neutrality of the
   half-day `weakpair` reflection root is IDENTICAL to `Z_GUT` day-invariance across all 256 cuts! -/
theorem halfDay_256_geometry_and_ZGUT (o : Fin 8 → Bool) :
    rCut o ∈ rootList (k := 8) P8 ∧
    rCut o 7 = 1 ∧
    pair8 (rCut o) θ = 1 ∧
    rCut o 5 % 2 = 0 ∧
    hml3 (rCut o) = 0 ∧
    pair8 (dayVec o) (rCut o) = 0 ∧
    pair8 (halfDayVec o) (rCut o) = 1 ∧
    q8 (halfDayVec o) = 8 ∧
    (threeQ (rCut o) = 0 ↔ o 2 = o 3) ∧
    (threeQ (rCut o) = 0 ↔ pair8 (dayVec o) wZ_8 = 0) := by
  have hall : ∀ (o0 o1 o2 o3 o4 o5 o6 o7 : Bool),
      let f : Fin 8 → Bool := ![o0, o1, o2, o3, o4, o5, o6, o7]
      rCut f 7 = 1 ∧ pair8 (rCut f) θ = 1 ∧ rCut f 5 % 2 = 0 ∧ hml3 (rCut f) = 0 ∧
      pair8 (dayVec f) (rCut f) = 0 ∧ pair8 (halfDayVec f) (rCut f) = 1 ∧
      q8 (halfDayVec f) = 8 ∧ (threeQ (rCut f) = 0 ↔ o2 = o3) := by
    decide +kernel
  have hmem : ∀ a b c : Bool, rWeak a b c ∈ rootList (k := 8) P8 := by decide +kernel
  have hzg : pair8 (dayVec o) wZ_8 = 0 ↔ o 2 = o 3 := (Z_GUT_invariant_iff o).1
  have h1 := hmem (cutA o) (cutB o) (cutC o)
  have h2 : rCut o 7 = 1 ∧ pair8 (rCut o) θ = 1 ∧ rCut o 5 % 2 = 0 ∧ hml3 (rCut o) = 0 ∧
      pair8 (dayVec o) (rCut o) = 0 ∧ pair8 (halfDayVec o) (rCut o) = 1 ∧
      q8 (halfDayVec o) = 8 ∧ (threeQ (rCut o) = 0 ↔ o 2 = o 3) := by
    rw [orient_eq_vec o]
    exact hall (o 0) (o 1) (o 2) (o 3) (o 4) (o 5) (o 6) (o 7)
  exact ⟨h1, h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2.1, h2.2.2.2.2.2.1,
    h2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2, h2.2.2.2.2.2.2.2.trans hzg.symm⟩

/-! ## §2 Action of all 8 `s_{rWeak a b c}` on the 64 certified matter roots (`CRY-316`) -/

/-- The 64 certified matter roots `copy1 ++ copy2 ++ copy3 ++ copy4`. -/
def matter64 : List (Fin 8 → ℤ) := copy1 ++ copy2 ++ copy3 ++ copy4

/-- Predicate checking if `v` is one of the 64 mirror roots `-matter64`. -/
def isMirror64 (v : Fin 8 → ℤ) : Bool := decide ((-v) ∈ matter64)

/-- **Exact `32`-moved / `32`-fixed `L <-> R` action of all 8 half-day `weakpair` reflections
on the 64 certified matter roots (`CRY-316`, `shape, not a result`):**
for EVERY `a b c : Bool`:
1. `s_{rWeak a b c}` preserves `P_F = -1` (`x 5 % 2 ≠ 0`) and colour `(c1, c2)` on all 64 matter roots;
2. on EACH of `copy1..copy4` (`16` roots), `s_{rWeak}` maps exactly `8` roots to mirror roots (`-matter64`)
   and fixes the other `8` roots (`32` moved, `32` fixed in total);
3. whenever `a ≠ b` (the 4 neutral `Q = 0` roots), `s_{rWeak}` preserves electric charge `threeQ`
   and `hml3` on all 64 matter roots. -/
theorem rWeak_matter_action (a b c : Bool) :
    (∀ v ∈ matter64, (reflRoot8 (rWeak a b c) v) 5 % 2 ≠ 0 ∧
      c1 (reflRoot8 (rWeak a b c) v) = c1 v ∧ c2 (reflRoot8 (rWeak a b c) v) = c2 v) ∧
    ((copy1.filter fun v => isMirror64 (reflRoot8 (rWeak a b c) v)).length = 8 ∧
     (copy1.filter fun v => decide (reflRoot8 (rWeak a b c) v = v)).length = 8) ∧
    ((copy2.filter fun v => isMirror64 (reflRoot8 (rWeak a b c) v)).length = 8 ∧
     (copy2.filter fun v => decide (reflRoot8 (rWeak a b c) v = v)).length = 8) ∧
    ((copy3.filter fun v => isMirror64 (reflRoot8 (rWeak a b c) v)).length = 8 ∧
     (copy3.filter fun v => decide (reflRoot8 (rWeak a b c) v = v)).length = 8) ∧
    ((copy4.filter fun v => isMirror64 (reflRoot8 (rWeak a b c) v)).length = 8 ∧
     (copy4.filter fun v => decide (reflRoot8 (rWeak a b c) v = v)).length = 8) ∧
    (a ≠ b → ∀ v ∈ matter64,
      threeQ (reflRoot8 (rWeak a b c) v) = threeQ v ∧
      hml3 (reflRoot8 (rWeak a b c) v) = hml3 v) := by
  cases a <;> cases b <;> cases c <;> decide +kernel

/-! ## §3 Exact `E8` spherical 2-design isotropicity over `ℝ` (`CRY-310`, `CRY-314`) -/

/-- Certified `P_F = -1` (`128` roots) and `P_F = +1` (`112` roots) subsets of `E8Storeys.rootList`. -/
def pfMinusRoots : List (Fin 8 → ℤ) :=
  (rootList (k := 8) P8).filter fun r => decide (r 5 % 2 ≠ 0)

def pfPlusRoots : List (Fin 8 → ℤ) :=
  (rootList (k := 8) P8).filter fun r => decide (r 5 % 2 = 0)

/-- Twice the `E8` wire-coordinate transform `W = 2 * to_wires(v)` over `ℤ` and `ℝ` (`W2 * W2^T = 4 * C8`). -/
def toWire2 (v : Fin 8 → ℤ) : Fin 8 → ℤ :=
  ![v 0 + 2 * v 1 - 2 * v 2,
    -v 0 + 2 * v 1 + 2 * v 2 - 2 * v 3,
    -v 0 + 2 * v 3 - 2 * v 4,
    -v 0 + 2 * v 4 - 2 * v 5,
    -v 0 + 2 * v 5 - 2 * v 6,
    -v 0 + 2 * v 6 - 2 * v 7,
    -v 0 + 2 * v 7,
    v 0]

def toWire2R (v : Fin 8 → ℝ) : Fin 8 → ℝ :=
  ![v 0 + 2 * v 1 - 2 * v 2,
    -v 0 + 2 * v 1 + 2 * v 2 - 2 * v 3,
    -v 0 + 2 * v 3 - 2 * v 4,
    -v 0 + 2 * v 4 - 2 * v 5,
    -v 0 + 2 * v 5 - 2 * v 6,
    -v 0 + 2 * v 6 - 2 * v 7,
    -v 0 + 2 * v 7,
    v 0]

/-- Real `E8` bilinear pairing `pair8R v r = v^T C8 r` and quadratic form `q8R v = v^T C8 v`. -/
def pair8R (v : Fin 8 → ℝ) (r : Fin 8 → ℤ) : ℝ :=
  ∑ i : Fin 8, ∑ j : Fin 8, (e8Entry i j : ℝ) * v i * (r j : ℝ)

def q8R (v : Fin 8 → ℝ) : ℝ :=
  ∑ i : Fin 8, ∑ j : Fin 8, (e8Entry i j : ℝ) * v i * v j

theorem four_mul_pair8R_eq_wire (v : Fin 8 → ℝ) (r : Fin 8 → ℤ) :
    4 * pair8R v r = ∑ k : Fin 8, toWire2R v k * (toWire2 r k : ℝ) := by
  simp only [pair8R, toWire2R, toWire2, Fin.sum_univ_eight, e8Entry, E8lit,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  push_cast
  ring

theorem four_mul_q8R_eq_wire (v : Fin 8 → ℝ) :
    4 * q8R v = ∑ k : Fin 8, (toWire2R v k) ^ 2 := by
  simp only [q8R, toWire2R, Fin.sum_univ_eight, e8Entry, E8lit,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  push_cast
  ring

/-- Four explicit wire-coordinate root families partitioning `pfPlusRoots` (`48 + 64 = 112`),
`pfMinusRoots` (`64 + 64 = 128`), and `matter64` (`32 + 32 = 64`) under `toWire2`. -/
def wireVec2 (i j : Fin 8) (s1 s2 : ℤ) : Fin 8 → ℤ :=
  fun k => if k = i then s1 else if k = j then s2 else 0

def famPInt : List (Fin 8 → ℤ) :=
  let pairs : List (Fin 8 × Fin 8) :=
    [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3),(4,5),(4,6),(4,7),(5,6),(5,7),(6,7)]
  pairs.flatMap fun p =>
    [(2, 2), (2, -2), (-2, 2), (-2, -2)].map fun s => wireVec2 p.1 p.2 s.1 s.2

def famMInt : List (Fin 8 → ℤ) :=
  let pairs : List (Fin 8 × Fin 8) :=
    [(0,4),(0,5),(0,6),(0,7),(1,4),(1,5),(1,6),(1,7),
     (2,4),(2,5),(2,6),(2,7),(3,4),(3,5),(3,6),(3,7)]
  pairs.flatMap fun p =>
    [(2, 2), (2, -2), (-2, 2), (-2, -2)].map fun s => wireVec2 p.1 p.2 s.1 s.2

def evenSigns4 : List (ℤ × ℤ × ℤ × ℤ) :=
  [(1,1,1,1), (1,1,-1,-1), (1,-1,1,-1), (1,-1,-1,1),
   (-1,1,1,-1), (-1,1,-1,1), (-1,-1,1,1), (-1,-1,-1,-1)]

def oddSigns4 : List (ℤ × ℤ × ℤ × ℤ) :=
  [(-1,1,1,1), (1,-1,1,1), (1,1,-1,1), (1,1,1,-1),
   (1,-1,-1,-1), (-1,1,-1,-1), (-1,-1,1,-1), (-1,-1,-1,1)]

def matterHalfY4 : List (ℤ × ℤ × ℤ × ℤ) :=
  [(-1,-1,-1,-1), (-1,-1,1,1), (-1,1,-1,1), (1,-1,-1,1)]

def pairHalfVec (p q : ℤ × ℤ × ℤ × ℤ) : Fin 8 → ℤ :=
  ![p.1, p.2.1, p.2.2.1, p.2.2.2, q.1, q.2.1, q.2.2.1, q.2.2.2]

def famEvenHalf : List (Fin 8 → ℤ) :=
  evenSigns4.flatMap fun p => evenSigns4.map fun q => pairHalfVec p q

def famOddHalf : List (Fin 8 → ℤ) :=
  oddSigns4.flatMap fun p => oddSigns4.map fun q => pairHalfVec p q

def famMatter64 : List (Fin 8 → ℤ) :=
  ([(0 : Fin 8), 1, 2, 3].flatMap fun i =>
    [(4, (2 : ℤ)), (5, 2), (6, 2), (7, -2)].flatMap fun js =>
      [(2 : ℤ), -2].map fun s1 => wireVec2 i js.1 s1 js.2) ++
  (evenSigns4.flatMap fun p => matterHalfY4.map fun q => pairHalfVec p q)

def dotW (w : Fin 8 → ℝ) (u : Fin 8 → ℤ) : ℝ :=
  ∑ k : Fin 8, w k * (u k : ℝ)

theorem perm_pfMinus_wire :
    List.Perm (pfMinusRoots.map toWire2) (famMInt ++ famEvenHalf) := by
  have h1 : (pfMinusRoots.map toWire2).Nodup := by decide +kernel
  have h2 : (famMInt ++ famEvenHalf).Nodup := by decide +kernel
  have hmem1 : ∀ u ∈ pfMinusRoots.map toWire2, u ∈ famMInt ++ famEvenHalf := by decide +kernel
  have hmem2 : ∀ u ∈ famMInt ++ famEvenHalf, u ∈ pfMinusRoots.map toWire2 := by decide +kernel
  exact (List.perm_ext_iff_of_nodup h1 h2).mpr fun u => ⟨hmem1 u, hmem2 u⟩

theorem perm_pfPlus_wire :
    List.Perm (pfPlusRoots.map toWire2) (famPInt ++ famOddHalf) := by
  have h1 : (pfPlusRoots.map toWire2).Nodup := by decide +kernel
  have h2 : (famPInt ++ famOddHalf).Nodup := by decide +kernel
  have hmem1 : ∀ u ∈ pfPlusRoots.map toWire2, u ∈ famPInt ++ famOddHalf := by decide +kernel
  have hmem2 : ∀ u ∈ famPInt ++ famOddHalf, u ∈ pfPlusRoots.map toWire2 := by decide +kernel
  exact (List.perm_ext_iff_of_nodup h1 h2).mpr fun u => ⟨hmem1 u, hmem2 u⟩

theorem perm_matter64_wire :
    List.Perm (matter64.map toWire2) famMatter64 := by
  have h1 : (matter64.map toWire2).Nodup := by decide +kernel
  have h2 : famMatter64.Nodup := by decide +kernel
  have hmem1 : ∀ u ∈ matter64.map toWire2, u ∈ famMatter64 := by decide +kernel
  have hmem2 : ∀ u ∈ famMatter64, u ∈ matter64.map toWire2 := by decide +kernel
  exact (List.perm_ext_iff_of_nodup h1 h2).mpr fun u => ⟨hmem1 u, hmem2 u⟩

/-- Helper: expand `16 * sum_{r in L} (pair8R v r)^2` via a permuted wire-coordinate list `W`. -/
theorem sum_pair8R_sq_via_wire (L W : List (Fin 8 → ℤ)) (hperm : List.Perm (L.map toWire2) W)
    (v : Fin 8 → ℝ) :
    16 * (L.map fun r => (pair8R v r) ^ 2).sum =
      ∑ a : Fin 8, ∑ b : Fin 8,
        (((W.map fun u => u a * u b).sum : ℤ) : ℝ) * toWire2R v a * toWire2R v b := by
  have h1 : ∀ M : List (Fin 8 → ℤ),
      16 * (M.map fun r => (pair8R v r) ^ 2).sum =
        ∑ a : Fin 8, ∑ b : Fin 8,
          ((((M.map toWire2).map fun u => u a * u b).sum : ℤ) : ℝ) * toWire2R v a * toWire2R v b := by
    intro M
    induction M with
    | nil => simp
    | cons r rest ih =>
      simp only [List.map_cons, List.sum_cons, mul_add, Int.cast_add, add_mul,
        Finset.sum_add_distrib]
      rw [ih]
      congr 1
      have h4 : 16 * (pair8R v r) ^ 2 = (4 * pair8R v r) ^ 2 := by ring
      rw [h4, four_mul_pair8R_eq_wire, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      push_cast; ring
  rw [h1 L]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [(hperm.map fun u => u a * u b).sum_eq]

/-- **Exact `E8` spherical 2-design isotropicity over `ℝ` (`CRY-310, CRY-314`):**
`pfMinusRoots` (`128`), `pfPlusRoots` (`112`), and `matter64` (`64`) EACH form an exact spherical
2-design with identical mean `(1/4) * q8R v` for EVERY `v : Fin 8 → ℝ` (so NO Euclidean quadratic
form separates `P_F = -1` from `P_F = +1` or `matter_64` in mean!). -/
theorem e8_spherical_2design (v : Fin 8 → ℝ) :
    pfMinusRoots.length = 128 ∧ pfPlusRoots.length = 112 ∧ matter64.length = 64 ∧
    (pfMinusRoots.map fun r => (pair8R v r) ^ 2).sum = 32 * q8R v ∧
    (pfPlusRoots.map fun r => (pair8R v r) ^ 2).sum = 28 * q8R v ∧
    (matter64.map fun r => (pair8R v r) ^ 2).sum = 16 * q8R v := by
  have hm_mat : ∀ a b : Fin 8,
      ((famMInt ++ famEvenHalf).map fun u => u a * u b).sum = if a = b then 128 else 0 := by
    intro a b; fin_cases a <;> fin_cases b <;> decide +kernel
  have hp_mat : ∀ a b : Fin 8,
      ((famPInt ++ famOddHalf).map fun u => u a * u b).sum = if a = b then 112 else 0 := by
    intro a b; fin_cases a <;> fin_cases b <;> decide +kernel
  have h64_mat : ∀ a b : Fin 8,
      (famMatter64.map fun u => u a * u b).sum = if a = b then 64 else 0 := by
    intro a b; fin_cases a <;> fin_cases b <;> decide +kernel
  have hgen : ∀ (L W : List (Fin 8 → ℤ)) (c : ℤ),
      List.Perm (L.map toWire2) W →
      (∀ a b : Fin 8, (W.map fun u => u a * u b).sum = if a = b then 4 * c else 0) →
      (L.map fun r => (pair8R v r) ^ 2).sum = (c : ℝ) * q8R v := by
    intro L W c hperm hmat
    have h16 := sum_pair8R_sq_via_wire L W hperm v
    have hrhs : ∑ a : Fin 8, ∑ b : Fin 8,
        (((W.map fun u => u a * u b).sum : ℤ) : ℝ) * toWire2R v a * toWire2R v b =
        (4 * (c : ℝ)) * (4 * q8R v) := by
      rw [four_mul_q8R_eq_wire, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hinner : ∀ b : Fin 8,
          (((W.map fun u => u a * u b).sum : ℤ) : ℝ) * toWire2R v a * toWire2R v b =
            if b = a then 4 * (c : ℝ) * (toWire2R v a) ^ 2 else 0 := by
        intro b
        rw [hmat a b]
        by_cases hba : b = a
        · subst hba; simp; ring
        · have hab : a ≠ b := Ne.symm hba
          simp [hab, hba]
      simp_rw [hinner, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hrhs] at h16
    linarith
  have hlm : pfMinusRoots.length = 128 := by
    have := perm_pfMinus_wire.length_eq
    rw [List.length_map] at this; rw [this]; decide +kernel
  have hlp : pfPlusRoots.length = 112 := by
    have := perm_pfPlus_wire.length_eq
    rw [List.length_map] at this; rw [this]; decide +kernel
  have hl64 : matter64.length = 64 := by
    have := perm_matter64_wire.length_eq
    rw [List.length_map] at this; rw [this]; decide +kernel
  exact ⟨hlm, hlp, hl64,
    by simpa using hgen pfMinusRoots (famMInt ++ famEvenHalf) 32 perm_pfMinus_wire hm_mat,
    by simpa using hgen pfPlusRoots (famPInt ++ famOddHalf) 28 perm_pfPlus_wire hp_mat,
    by simpa using hgen matter64 famMatter64 16 perm_matter64_wire h64_mat⟩

/-! ## §4 Exact degree-4 `Delta_4` 4+4 wire SOS identity and global bounds `[-3/16, +3/64]` (`CRY-314`) -/

theorem dotW_wireVec2 (w : Fin 8 → ℝ) (i j : Fin 8) (hij : i ≠ j) (s1 s2 : ℤ) :
    dotW w (wireVec2 i j s1 s2) = w i * (s1 : ℝ) + w j * (s2 : ℝ) := by
  unfold dotW wireVec2
  have hterm : ∀ k : Fin 8, w k * ((if k = i then s1 else if k = j then s2 else 0 : ℤ) : ℝ) =
      (if k = i then w i * (s1 : ℝ) else 0) + (if k = j then w j * (s2 : ℝ) else 0) := by
    intro k
    by_cases hki : k = i
    · subst hki; simp [hij]
    · by_cases hkj : k = j
      · subst hkj; simp [hki]
      · simp [hki, hkj]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem pair4_pow4 (a b : ℝ) :
    (a * 2 + b * 2) ^ 4 + (a * 2 + b * -2) ^ 4 + (a * -2 + b * 2) ^ 4 + (a * -2 + b * -2) ^ 4 =
      64 * (a ^ 4 + 6 * a ^ 2 * b ^ 2 + b ^ 4) := by ring

theorem sum_famPInt_pow4 (w : Fin 8 → ℝ) :
    (famPInt.map fun u => (dotW w u) ^ 4).sum =
      64 * (3 * (w 0 ^ 4 + w 1 ^ 4 + w 2 ^ 4 + w 3 ^ 4 + w 4 ^ 4 + w 5 ^ 4 + w 6 ^ 4 + w 7 ^ 4) +
        6 * (w 0 ^ 2 * w 1 ^ 2 + w 0 ^ 2 * w 2 ^ 2 + w 0 ^ 2 * w 3 ^ 2 +
             w 1 ^ 2 * w 2 ^ 2 + w 1 ^ 2 * w 3 ^ 2 + w 2 ^ 2 * w 3 ^ 2 +
             w 4 ^ 2 * w 5 ^ 2 + w 4 ^ 2 * w 6 ^ 2 + w 4 ^ 2 * w 7 ^ 2 +
             w 5 ^ 2 * w 6 ^ 2 + w 5 ^ 2 * w 7 ^ 2 + w 6 ^ 2 * w 7 ^ 2)) := by
  simp only [famPInt, List.flatMap_cons, List.flatMap_nil, List.map_append, List.map_cons,
    List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero,
    dotW, wireVec2, Fin.sum_univ_eight]
  norm_num
  ring

theorem sum_famMInt_pow4 (w : Fin 8 → ℝ) :
    (famMInt.map fun u => (dotW w u) ^ 4).sum =
      64 * (4 * (w 0 ^ 4 + w 1 ^ 4 + w 2 ^ 4 + w 3 ^ 4 + w 4 ^ 4 + w 5 ^ 4 + w 6 ^ 4 + w 7 ^ 4) +
        6 * (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2) *
            (w 4 ^ 2 + w 5 ^ 2 + w 6 ^ 2 + w 7 ^ 2)) := by
  simp only [famMInt, List.flatMap_cons, List.flatMap_nil, List.map_append, List.map_cons,
    List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero,
    dotW, wireVec2, Fin.sum_univ_eight]
  norm_num
  ring

def dot4 (a0 a1 a2 a3 : ℝ) (p : ℤ × ℤ × ℤ × ℤ) : ℝ :=
  a0 * (p.1 : ℝ) + a1 * (p.2.1 : ℝ) + a2 * (p.2.2.1 : ℝ) + a3 * (p.2.2.2 : ℝ)

theorem dotW_pairHalfVec (w : Fin 8 → ℝ) (p q : ℤ × ℤ × ℤ × ℤ) :
    dotW w (pairHalfVec p q) = dot4 (w 0) (w 1) (w 2) (w 3) p + dot4 (w 4) (w 5) (w 6) (w 7) q := by
  simp only [dotW, pairHalfVec, dot4, Fin.sum_univ_eight, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

theorem evenSigns4_moments (a0 a1 a2 a3 : ℝ) :
    (evenSigns4.map fun p => dot4 a0 a1 a2 a3 p).sum = 0 ∧
    (evenSigns4.map fun p => (dot4 a0 a1 a2 a3 p) ^ 2).sum =
      8 * (a0 ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2) ∧
    (evenSigns4.map fun p => (dot4 a0 a1 a2 a3 p) ^ 3).sum = 0 ∧
    (evenSigns4.map fun p => (dot4 a0 a1 a2 a3 p) ^ 4).sum =
      8 * (a0 ^ 4 + a1 ^ 4 + a2 ^ 4 + a3 ^ 4 +
        6 * (a0 ^ 2 * a1 ^ 2 + a0 ^ 2 * a2 ^ 2 + a0 ^ 2 * a3 ^ 2 +
             a1 ^ 2 * a2 ^ 2 + a1 ^ 2 * a3 ^ 2 + a2 ^ 2 * a3 ^ 2) +
        24 * a0 * a1 * a2 * a3) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (simp only [evenSigns4, dot4, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Int.cast_one, Int.cast_neg]; ring)

theorem oddSigns4_moments (a0 a1 a2 a3 : ℝ) :
    (oddSigns4.map fun p => dot4 a0 a1 a2 a3 p).sum = 0 ∧
    (oddSigns4.map fun p => (dot4 a0 a1 a2 a3 p) ^ 2).sum =
      8 * (a0 ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2) ∧
    (oddSigns4.map fun p => (dot4 a0 a1 a2 a3 p) ^ 3).sum = 0 ∧
    (oddSigns4.map fun p => (dot4 a0 a1 a2 a3 p) ^ 4).sum =
      8 * (a0 ^ 4 + a1 ^ 4 + a2 ^ 4 + a3 ^ 4 +
        6 * (a0 ^ 2 * a1 ^ 2 + a0 ^ 2 * a2 ^ 2 + a0 ^ 2 * a3 ^ 2 +
             a1 ^ 2 * a2 ^ 2 + a1 ^ 2 * a3 ^ 2 + a2 ^ 2 * a3 ^ 2) -
        24 * a0 * a1 * a2 * a3) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (simp only [oddSigns4, dot4, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Int.cast_one, Int.cast_neg]; ring)

theorem sum_add_pow4_grid {α β : Type*} (L1 : List α) (L2 : List β) (f : α → ℝ) (g : β → ℝ) :
    (L1.flatMap fun a => L2.map fun b => (f a + g b) ^ 4).sum =
      (L2.length : ℝ) * (L1.map fun a => (f a) ^ 4).sum +
      4 * (L1.map fun a => (f a) ^ 3).sum * (L2.map fun b => g b).sum +
      6 * (L1.map fun a => (f a) ^ 2).sum * (L2.map fun b => (g b) ^ 2).sum +
      4 * (L1.map fun a => f a).sum * (L2.map fun b => (g b) ^ 3).sum +
      (L1.length : ℝ) * (L2.map fun b => (g b) ^ 4).sum := by
  have hinner : ∀ x : ℝ, (L2.map fun b => (x + g b) ^ 4).sum =
      (L2.length : ℝ) * x ^ 4 +
      4 * x ^ 3 * (L2.map fun b => g b).sum +
      6 * x ^ 2 * (L2.map fun b => (g b) ^ 2).sum +
      4 * x * (L2.map fun b => (g b) ^ 3).sum +
      (L2.map fun b => (g b) ^ 4).sum := by
    intro x
    induction L2 with
    | nil => simp
    | cons b bs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      rw [ih]; ring
  induction L1 with
  | nil => simp
  | cons a as ih =>
    simp only [List.flatMap_cons, List.sum_append, List.map_cons, List.sum_cons, List.length_cons,
      Nat.cast_add, Nat.cast_one]
    rw [hinner (f a), ih]; ring

theorem sum_famEvenHalf_pow4 (w : Fin 8 → ℝ) :
    (famEvenHalf.map fun u => (dotW w u) ^ 4).sum =
      64 * (w 0 ^ 4 + w 1 ^ 4 + w 2 ^ 4 + w 3 ^ 4 + w 4 ^ 4 + w 5 ^ 4 + w 6 ^ 4 + w 7 ^ 4 +
        6 * (w 0 ^ 2 * w 1 ^ 2 + w 0 ^ 2 * w 2 ^ 2 + w 0 ^ 2 * w 3 ^ 2 +
             w 1 ^ 2 * w 2 ^ 2 + w 1 ^ 2 * w 3 ^ 2 + w 2 ^ 2 * w 3 ^ 2 +
             w 4 ^ 2 * w 5 ^ 2 + w 4 ^ 2 * w 6 ^ 2 + w 4 ^ 2 * w 7 ^ 2 +
             w 5 ^ 2 * w 6 ^ 2 + w 5 ^ 2 * w 7 ^ 2 + w 6 ^ 2 * w 7 ^ 2) +
        6 * (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2) * (w 4 ^ 2 + w 5 ^ 2 + w 6 ^ 2 + w 7 ^ 2) +
        24 * (w 0 * w 1 * w 2 * w 3 + w 4 * w 5 * w 6 * w 7)) := by
  have hmap : famEvenHalf.map (fun u => (dotW w u) ^ 4) =
      evenSigns4.flatMap fun p => evenSigns4.map fun q =>
        (dot4 (w 0) (w 1) (w 2) (w 3) p + dot4 (w 4) (w 5) (w 6) (w 7) q) ^ 4 := by
    unfold famEvenHalf
    rw [List.map_flatMap]
    congr 1; funext p
    rw [List.map_map]
    congr 1; funext q
    simp only [Function.comp_apply, dotW_pairHalfVec]
  rw [hmap, sum_add_pow4_grid]
  have hx := evenSigns4_moments (w 0) (w 1) (w 2) (w 3)
  have hy := evenSigns4_moments (w 4) (w 5) (w 6) (w 7)
  have hlen : (evenSigns4.length : ℝ) = 8 := by norm_num [evenSigns4]
  rw [hlen, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2, hy.1, hy.2.1, hy.2.2.1, hy.2.2.2]
  ring

theorem sum_famOddHalf_pow4 (w : Fin 8 → ℝ) :
    (famOddHalf.map fun u => (dotW w u) ^ 4).sum =
      64 * (w 0 ^ 4 + w 1 ^ 4 + w 2 ^ 4 + w 3 ^ 4 + w 4 ^ 4 + w 5 ^ 4 + w 6 ^ 4 + w 7 ^ 4 +
        6 * (w 0 ^ 2 * w 1 ^ 2 + w 0 ^ 2 * w 2 ^ 2 + w 0 ^ 2 * w 3 ^ 2 +
             w 1 ^ 2 * w 2 ^ 2 + w 1 ^ 2 * w 3 ^ 2 + w 2 ^ 2 * w 3 ^ 2 +
             w 4 ^ 2 * w 5 ^ 2 + w 4 ^ 2 * w 6 ^ 2 + w 4 ^ 2 * w 7 ^ 2 +
             w 5 ^ 2 * w 6 ^ 2 + w 5 ^ 2 * w 7 ^ 2 + w 6 ^ 2 * w 7 ^ 2) +
        6 * (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2) * (w 4 ^ 2 + w 5 ^ 2 + w 6 ^ 2 + w 7 ^ 2) -
        24 * (w 0 * w 1 * w 2 * w 3 + w 4 * w 5 * w 6 * w 7)) := by
  have hmap : famOddHalf.map (fun u => (dotW w u) ^ 4) =
      oddSigns4.flatMap fun p => oddSigns4.map fun q =>
        (dot4 (w 0) (w 1) (w 2) (w 3) p + dot4 (w 4) (w 5) (w 6) (w 7) q) ^ 4 := by
    unfold famOddHalf
    rw [List.map_flatMap]
    congr 1; funext p
    rw [List.map_map]
    congr 1; funext q
    simp only [Function.comp_apply, dotW_pairHalfVec]
  rw [hmap, sum_add_pow4_grid]
  have hx := oddSigns4_moments (w 0) (w 1) (w 2) (w 3)
  have hy := oddSigns4_moments (w 4) (w 5) (w 6) (w 7)
  have hlen : (oddSigns4.length : ℝ) = 8 := by norm_num [oddSigns4]
  rw [hlen, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2, hy.1, hy.2.1, hy.2.2.1, hy.2.2.2]
  ring

/-- Degree-4 anisotropy `Delta_4(v) = mean_{PF=-1} <v, r>^4 - mean_{PF=+1} <v, r>^4` over `ℝ`. -/
noncomputable def delta4R (v : Fin 8 → ℝ) : ℝ :=
  (pfMinusRoots.map fun r => (pair8R v r) ^ 4).sum / 128 -
  (pfPlusRoots.map fun r => (pair8R v r) ^ 4).sum / 112

/-- Exact 4+4 wire SOS terms for `w = toWire2R v`. -/
def wireNormX2 (w : Fin 8 → ℝ) : ℝ := w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2
def wireNormY2 (w : Fin 8 → ℝ) : ℝ := w 4 ^ 2 + w 5 ^ 2 + w 6 ^ 2 + w 7 ^ 2
def wireQuadX (w : Fin 8 → ℝ) : ℝ :=
  (w 0 * w 1 - w 2 * w 3) ^ 2 + (w 0 * w 2 - w 1 * w 3) ^ 2 + (w 0 * w 3 - w 1 * w 2) ^ 2
def wireQuadY (w : Fin 8 → ℝ) : ℝ :=
  (w 4 * w 5 - w 6 * w 7) ^ 2 + (w 4 * w 6 - w 5 * w 7) ^ 2 + (w 4 * w 7 - w 5 * w 6) ^ 2

theorem sum_pow4_via_wire (L W : List (Fin 8 → ℤ)) (hperm : List.Perm (L.map toWire2) W)
    (v : Fin 8 → ℝ) :
    256 * (L.map fun r => (pair8R v r) ^ 4).sum = (W.map fun u => (dotW (toWire2R v) u) ^ 4).sum := by
  have h1 : ∀ M : List (Fin 8 → ℤ),
      256 * (M.map fun r => (pair8R v r) ^ 4).sum =
      ((M.map toWire2).map fun u => (dotW (toWire2R v) u) ^ 4).sum := by
    intro M
    rw [List.map_map]
    induction M with
    | nil => simp
    | cons r rest ih =>
      simp only [List.map_cons, List.sum_cons, mul_add, Function.comp_apply]
      rw [ih]
      congr 1
      have hp : 256 * (pair8R v r) ^ 4 = (4 * pair8R v r) ^ 4 := by ring
      rw [hp, four_mul_pair8R_eq_wire]; rfl
  rw [h1 L]
  exact (hperm.map (fun u => (dotW (toWire2R v) u) ^ 4)).sum_eq

/-- **Exact 38-monomial 4+4 wire SOS identity for `Delta_4` on ALL of `ℝ^8` (`CRY-314`, Hostile Read I):**
for EVERY `v : Fin 8 → ℝ`, letting `w = toWire2R v`,
`14336 * delta4R v = 12 * (nx2 + ny2)^2 + 120 * nx2 * ny2 - 240 * (sx + sy)`. -/
theorem delta4_wire_identity (v : Fin 8 → ℝ) :
    let w := toWire2R v
    14336 * delta4R v =
      12 * (wireNormX2 w + wireNormY2 w) ^ 2 +
      120 * wireNormX2 w * wireNormY2 w -
      240 * (wireQuadX w + wireQuadY w) := by
  intro w
  have hm := sum_pow4_via_wire pfMinusRoots (famMInt ++ famEvenHalf) perm_pfMinus_wire v
  have hp := sum_pow4_via_wire pfPlusRoots (famPInt ++ famOddHalf) perm_pfPlus_wire v
  rw [List.map_append, List.sum_append, sum_famMInt_pow4, sum_famEvenHalf_pow4] at hm
  rw [List.map_append, List.sum_append, sum_famPInt_pow4, sum_famOddHalf_pow4] at hp
  have hd : 14336 * delta4R v =
      (7 * (256 * (pfMinusRoots.map fun r => (pair8R v r) ^ 4).sum) -
       8 * (256 * (pfPlusRoots.map fun r => (pair8R v r) ^ 4).sum)) / 16 := by
    unfold delta4R; ring
  rw [hd, hm, hp]
  simp only [w, wireNormX2, wireNormY2, wireQuadX, wireQuadY]
  ring

/-- Elementary 6-square SOS inequality `4 * sx <= 3 * nx^2` for any 4 real numbers. -/
theorem quad4_sos_bound (a0 a1 a2 a3 : ℝ) :
    4 * ((a0 * a1 - a2 * a3) ^ 2 + (a0 * a2 - a1 * a3) ^ 2 + (a0 * a3 - a1 * a2) ^ 2) ≤
      3 * (a0 ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2) ^ 2 := by
  have h : 3 * (a0 ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2) ^ 2 -
      4 * ((a0 * a1 - a2 * a3) ^ 2 + (a0 * a2 - a1 * a3) ^ 2 + (a0 * a3 - a1 * a2) ^ 2) =
      (a0 ^ 2 + a1 ^ 2 - a2 ^ 2 - a3 ^ 2) ^ 2 +
      (a0 ^ 2 - a1 ^ 2 + a2 ^ 2 - a3 ^ 2) ^ 2 +
      (a0 ^ 2 - a1 ^ 2 - a2 ^ 2 + a3 ^ 2) ^ 2 +
      4 * ((a0 * a1 + a2 * a3) ^ 2 + (a0 * a2 + a1 * a3) ^ 2 + (a0 * a3 + a1 * a2) ^ 2) := by
    ring
  have hnn : 0 ≤ (a0 ^ 2 + a1 ^ 2 - a2 ^ 2 - a3 ^ 2) ^ 2 +
      (a0 ^ 2 - a1 ^ 2 + a2 ^ 2 - a3 ^ 2) ^ 2 +
      (a0 ^ 2 - a1 ^ 2 - a2 ^ 2 + a3 ^ 2) ^ 2 +
      4 * ((a0 * a1 + a2 * a3) ^ 2 + (a0 * a2 + a1 * a3) ^ 2 + (a0 * a3 + a1 * a2) ^ 2) := by
    positivity
  linarith

/-- **Global degree-4 `Delta_4` bounds on ALL of `ℝ^8` (`CRY-314`, pure SOS proof):**
`-(3 / 16) * (q8R v)^2 ≤ delta4R v ≤ (3 / 64) * (q8R v)^2` for EVERY `v : Fin 8 → ℝ`. -/
theorem delta4_global_bounds (v : Fin 8 → ℝ) :
    -(3 / 16 : ℝ) * (q8R v) ^ 2 ≤ delta4R v ∧ delta4R v ≤ (3 / 64 : ℝ) * (q8R v) ^ 2 := by
  set w := toWire2R v
  have hq : wireNormX2 w + wireNormY2 w = 4 * q8R v := by
    rw [four_mul_q8R_eq_wire]
    simp only [w, wireNormX2, wireNormY2, Fin.sum_univ_eight]
    ring
  have hid := delta4_wire_identity v
  have hx := quad4_sos_bound (w 0) (w 1) (w 2) (w 3)
  have hy := quad4_sos_bound (w 4) (w 5) (w 6) (w 7)
  have hnx : 0 ≤ wireNormX2 w := by unfold wireNormX2; positivity
  have hny : 0 ≤ wireNormY2 w := by unfold wireNormY2; positivity
  have hsx : 0 ≤ wireQuadX w := by unfold wireQuadX; positivity
  have hsy : 0 ≤ wireQuadY w := by unfold wireQuadY; positivity
  have hdiff_sq : 0 ≤ (wireNormX2 w - wireNormY2 w) ^ 2 := sq_nonneg _
  have hprod : 0 ≤ wireNormX2 w * wireNormY2 w := mul_nonneg hnx hny
  change 4 * wireQuadX w ≤ 3 * (wireNormX2 w) ^ 2 at hx
  change 4 * wireQuadY w ≤ 3 * (wireNormY2 w) ^ 2 at hy
  constructor
  · -- Lower bound: 14336 * (delta4R v + (3/16) * (q8R v)^2)
    -- = 180*(nx2+ny2)^2 + 120*nx2*ny2 - 240*(sx+sy)
    -- = 60*(3*nx2^2 - 4*sx) + 60*(3*ny2^2 - 4*sy) + 480*nx2*ny2 >= 0
    have hlow : -168 * (wireNormX2 w + wireNormY2 w) ^ 2 ≤ 14336 * delta4R v := by
      rw [hid]
      nlinarith
    rw [hq] at hlow
    linarith
  · -- Upper bound: 42*(nx2+ny2)^2 - 14336*delta4R v = 30*(nx2-ny2)^2 + 240*(sx+sy) >= 0
    have hup : 14336 * delta4R v ≤ 42 * (wireNormX2 w + wireNormY2 w) ^ 2 := by
      rw [hid]
      nlinarith
    rw [hq] at hup
    linarith

/-- **Tightness of both global bounds (`CRY-314`):** `kMatter = alpha_2 + alpha_5` achieves the
exact lower extremum `-(3 / 16) * (q8R v)^2`, while EVERY `P_F = -1` root (`128` roots) achieves
the exact upper extremum `+(3 / 64) * (q8R v)^2`. -/
theorem delta4_tight_kMatter_and_pfMinus :
    delta4R (fun i => (kMatter i : ℝ)) = -(3 / 16 : ℝ) * (q8R (fun i => (kMatter i : ℝ))) ^ 2 ∧
    ∀ r ∈ pfMinusRoots,
      delta4R (fun i => (r i : ℝ)) = (3 / 64 : ℝ) * (q8R (fun i => (r i : ℝ))) ^ 2 := by
  constructor
  · set vk : Fin 8 → ℝ := fun i => (kMatter i : ℝ)
    have hwk : toWire2R vk = ![2, 2, -2, 2, 0, 0, 0, 0] := by
      ext i; fin_cases i <;>
        (simp only [toWire2R, vk, kMatter, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]; norm_num)
    have hq : q8R vk = 4 := by
      have h4 := four_mul_q8R_eq_wire vk
      rw [hwk] at h4
      simp only [Fin.sum_univ_eight, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] at h4
      norm_num at h4
      linarith
    have hid := delta4_wire_identity vk
    dsimp only at hid
    rw [hwk] at hid
    simp only [wireNormX2, wireNormY2, wireQuadX, wireQuadY,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hid
    norm_num at hid
    rw [hq]
    linarith
  · intro r hr
    have hmem : toWire2 r ∈ famMInt ++ famEvenHalf :=
      (perm_pfMinus_wire.subset (List.mem_map_of_mem hr))
    have hwire_eq : toWire2R (fun i => (r i : ℝ)) = fun k => (toWire2 r k : ℝ) := by
      ext k; fin_cases k <;> (simp only [toWire2R, toWire2]; push_cast; ring)
    have hid := delta4_wire_identity (fun i => (r i : ℝ))
    dsimp only at hid
    have hq4 := four_mul_q8R_eq_wire (fun i => (r i : ℝ))
    rw [hwire_eq] at hid hq4
    have hcheck : ∀ u ∈ famMInt ++ famEvenHalf,
        let u0 := u 0; let u1 := u 1; let u2 := u 2; let u3 := u 3
        let u4 := u 4; let u5 := u 5; let u6 := u 6; let u7 := u 7
        u0 ^ 2 + u1 ^ 2 + u2 ^ 2 + u3 ^ 2 = 4 ∧
        u4 ^ 2 + u5 ^ 2 + u6 ^ 2 + u7 ^ 2 = 4 ∧
        (u0 * u1 - u2 * u3) ^ 2 + (u0 * u2 - u1 * u3) ^ 2 + (u0 * u3 - u1 * u2) ^ 2 = 0 ∧
        (u4 * u5 - u6 * u7) ^ 2 + (u4 * u6 - u5 * u7) ^ 2 + (u4 * u7 - u5 * u6) ^ 2 = 0 := by
      decide +kernel
    rcases hcheck (toWire2 r) hmem with ⟨hx, hy, hsx, hsy⟩
    have hxR : wireNormX2 (fun k => (toWire2 r k : ℝ)) = 4 := by
      unfold wireNormX2; dsimp only; exact_mod_cast hx
    have hyR : wireNormY2 (fun k => (toWire2 r k : ℝ)) = 4 := by
      unfold wireNormY2; dsimp only; exact_mod_cast hy
    have hsxR : wireQuadX (fun k => (toWire2 r k : ℝ)) = 0 := by
      unfold wireQuadX; dsimp only; exact_mod_cast hsx
    have hsyR : wireQuadY (fun k => (toWire2 r k : ℝ)) = 0 := by
      unfold wireQuadY; dsimp only; exact_mod_cast hsy
    rw [hxR, hyR, hsxR, hsyR] at hid
    have hq2 : q8R (fun i => (r i : ℝ)) = 2 := by
      have hsum : (∑ k : Fin 8, (toWire2 r k : ℝ) ^ 2) =
          wireNormX2 (fun k => (toWire2 r k : ℝ)) + wireNormY2 (fun k => (toWire2 r k : ℝ)) := by
        simp only [wireNormX2, wireNormY2, Fin.sum_univ_eight]; ring
      rw [hsum, hxR, hyR] at hq4
      linarith
    rw [hq2]
    linarith

/-! ## Axiom check on every headline theorem -/

#print axioms rWeak_gram_hamming
#print axioms dayVec_add_rCut_eq
#print axioms linRefl9_source_flip_rCut
#print axioms stepOrd_bip_iter15
#print axioms source_flip_iter15
#print axioms halfDay_256_geometry_and_ZGUT
#print axioms rWeak_matter_action
#print axioms e8_spherical_2design
#print axioms delta4_wire_identity
#print axioms delta4_global_bounds
#print axioms delta4_tight_kMatter_and_pfMinus

end Physics.Tick.HalfDayWeakpair
