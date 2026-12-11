import Physics.Tick.DayClosedForm
import Physics.Tick.DayOutFromHub
import Physics.SpaceTime.FourNullLinks

/-!
# The four copies and the four links are one tetrahedron

**Records:** CRY-853
**Shows:**
- **Shown (exact rational/integer arithmetic and finite checks over `rl`; no `sorry`, no axiom, no `native_decide`).**
- §0 Rational forms `pairQ8` on E8 and `pairQ12` on E12 extending `ThreeSixtyFours.pairD` and `FourNullLinks.pair`.
- §1 `tau_explicit`, `tau orthonormal`: four orthonormal vectors `tau 0 .. tau 3` in E8 ⊗ ℚ.
- §2 `rPlus_isRoot`, `rPlus_neutral_higgs`, `rPlus_unique_on_pair`, `twelve_neutral_higgs`, `rPlus_joins_up_type`, `rMinus_joins_down_type`: for `j < k`, `tau j + tau k` is the neutral Higgs-shaped root `r+_{jk}` on the pair `{j, k}` (`pairD · nodeTwo = +1`, `pairD · nodeOne = 0`, `pairD · nodeThree = 0`), joining.
- §3 `tau_on_copies`: `tau j` pairs `1/2` or `1` with every member of copy `j` and `-1/2` or `0` with every member of the other three copies.
**Does not show:**
- No map of the E8 construction carrying the four copies in E8 to the four null links in E12 is claimed or constructed here.
- `gram_copies_eq_gram_links` is an equality of `4 × 4` Gram matrices only.
- Nothing about mixing angles, Yukawa couplings, or particle masses.
- No derivation of why E8 has four copies or why the E8 construction stops at E12 (`n = 12`).
**Rests on:** none (mathematics only)
-/

namespace Physics.SpaceTime.FourCopiesAndFourLinks

open Physics.E8.Storeys Matrix
open Physics.Tick.ThreeSixtyFours (V pairD)
open Physics.Particles.Families (trip Copy lab eight)
open Physics.Particles.ThreeAndFamilies (rl cp mem_cp)
open Physics.Particles.ThreeAndTheFourth (nodeOne nodeTwo nodeThree twentyL tensT)
open Physics.Particles.Sixteen (sg)
open Physics.Tick.ChargeAbove (elecAVec)

/-! ## §0 Rational bilinear forms on E8 and E12 -/

/-- Embed an integer E8 root-coordinate vector into `Fin 8 → ℚ`. -/
def cast8 (v : V) : Fin 8 → ℚ := fun i => (v i : ℚ)

/-- The E8 Cartan pairing over `ℚ`. -/
def pairQ8 (x y : Fin 8 → ℚ) : ℚ := x ⬝ᵥ (E8.map (Int.castRingHom ℚ) *ᵥ y)

theorem pairQ8_eq_D (x y : Fin 8 → ℚ) :
    pairQ8 x y =
      2 * (x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3 + x 4 * y 4 + x 5 * y 5 + x 6 * y 6 +
        x 7 * y 7) -
      (x 0 * y 2 + x 2 * y 0 + x 2 * y 3 + x 3 * y 2 + x 3 * y 1 + x 1 * y 3 + x 3 * y 4 +
        x 4 * y 3 + x 4 * y 5 + x 5 * y 4 + x 5 * y 6 + x 6 * y 5 + x 6 * y 7 + x 7 * y 6) := by
  unfold pairQ8
  rw [Physics.Tick.ThreeSixtyFours.E8_eq]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_eight]
  ring

theorem pairQ8_cast (v w : V) : pairQ8 (cast8 v) (cast8 w) = (pairD v w : ℚ) := by
  rw [pairQ8_eq_D]
  unfold pairD cast8
  push_cast
  ring

theorem pairQ8_symm (x y : Fin 8 → ℚ) : pairQ8 x y = pairQ8 y x := by
  rw [pairQ8_eq_D, pairQ8_eq_D]; ring

theorem pairQ8_add_left (x y z : Fin 8 → ℚ) : pairQ8 (x + y) z = pairQ8 x z + pairQ8 y z := by
  simp only [pairQ8_eq_D, Pi.add_apply]; ring

theorem pairQ8_add_right (x y z : Fin 8 → ℚ) : pairQ8 x (y + z) = pairQ8 x y + pairQ8 x z := by
  simp only [pairQ8_eq_D, Pi.add_apply]; ring

theorem pairQ8_sub_left (x y z : Fin 8 → ℚ) : pairQ8 (x - y) z = pairQ8 x z - pairQ8 y z := by
  simp only [pairQ8_eq_D, Pi.sub_apply]; ring

theorem pairQ8_sub_right (x y z : Fin 8 → ℚ) : pairQ8 x (y - z) = pairQ8 x y - pairQ8 x z := by
  simp only [pairQ8_eq_D, Pi.sub_apply]; ring

theorem pairQ8_smul_left (c : ℚ) (x y : Fin 8 → ℚ) : pairQ8 (c • x) y = c * pairQ8 x y := by
  simp only [pairQ8_eq_D, Pi.smul_apply, smul_eq_mul]; ring

theorem pairQ8_smul_right (c : ℚ) (x y : Fin 8 → ℚ) : pairQ8 x (c • y) = c * pairQ8 x y := by
  simp only [pairQ8_eq_D, Pi.smul_apply, smul_eq_mul]; ring

theorem pairQ8_neg_left (x y : Fin 8 → ℚ) : pairQ8 (-x) y = -pairQ8 x y := by
  simp only [pairQ8_eq_D, Pi.neg_apply]; ring

/-- Embed an integer E12 coordinate vector into `Fin 12 → ℚ`. -/
def cast12 (v : Fin 12 → ℤ) : Fin 12 → ℚ := fun i => (v i : ℚ)

/-- The E12 Gram pairing over `ℚ` (using `FourNullLinks.G`). -/
def pairQ12 (x y : Fin 12 → ℚ) : ℚ :=
  x ⬝ᵥ (Physics.SpaceTime.FourNullLinks.G.map (Int.castRingHom ℚ) *ᵥ y)

theorem pairQ12_cast (u v : Fin 12 → ℤ) :
    pairQ12 (cast12 u) (cast12 v) = (Physics.SpaceTime.FourNullLinks.pair u v : ℚ) := by
  unfold pairQ12 Physics.SpaceTime.FourNullLinks.pair cast12
  simp [Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul]

theorem pairQ12_add_left (x y z : Fin 12 → ℚ) : pairQ12 (x + y) z = pairQ12 x z + pairQ12 y z := by
  simp only [pairQ12, add_dotProduct]

theorem pairQ12_add_right (x y z : Fin 12 → ℚ) : pairQ12 x (y + z) = pairQ12 x y + pairQ12 x z := by
  simp only [pairQ12, Matrix.mulVec_add, dotProduct_add]

theorem pairQ12_sub_left (x y z : Fin 12 → ℚ) : pairQ12 (x - y) z = pairQ12 x z - pairQ12 y z := by
  simp only [pairQ12, sub_dotProduct]

theorem pairQ12_sub_right (x y z : Fin 12 → ℚ) : pairQ12 x (y - z) = pairQ12 x y - pairQ12 x z := by
  simp only [pairQ12, Matrix.mulVec_sub, dotProduct_sub]

theorem pairQ12_smul_left (c : ℚ) (x y : Fin 12 → ℚ) : pairQ12 (c • x) y = c * pairQ12 x y := by
  simp only [pairQ12, smul_dotProduct, smul_eq_mul]

theorem pairQ12_smul_right (c : ℚ) (x y : Fin 12 → ℚ) : pairQ12 x (c • y) = c * pairQ12 x y := by
  simp only [pairQ12, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]

theorem pairQ12_sum_left {ι : Type*} (S : Finset ι) (f : ι → Fin 12 → ℚ) (y : Fin 12 → ℚ) :
    pairQ12 (∑ i ∈ S, f i) y = ∑ i ∈ S, pairQ12 (f i) y := by
  simp only [pairQ12, sum_dotProduct]

theorem pairQ12_sum_right {ι : Type*} (S : Finset ι) (x : Fin 12 → ℚ) (f : ι → Fin 12 → ℚ) :
    pairQ12 x (∑ i ∈ S, f i) = ∑ i ∈ S, pairQ12 x (f i) := by
  simp only [pairQ12, Matrix.mulVec_sum, dotProduct_sum]

/-! ## §1 Four orthonormal vectors `tau 0 .. tau 3` -/

/-- Twice `tau 0 .. tau 3` in E8 simple-root coordinates. -/
def twoTau : Fin 4 → V :=
  ![![1, 2, 2, 3, 2, 2, 0, 0],
    ![1, 2, 2, 3, 2, 2, 2, 0],
    ![1, 2, 2, 3, 2, 2, 2, 2],
    ![-3, -4, -6, -9, -8, -6, -4, -2]]

/-- The four orthonormal copy vectors `tau 0 .. tau 3` in E8 ⊗ ℚ (indexed `0..3` for copies
1..4). -/
def tau (j : Fin 4) : Fin 8 → ℚ := (1 / 2 : ℚ) • cast8 (twoTau j)

theorem tau_explicit :
    tau 0 = ![1 / 2, 1, 1, 3 / 2, 1, 1, 0, 0] ∧
    tau 1 = ![1 / 2, 1, 1, 3 / 2, 1, 1, 1, 0] ∧
    tau 2 = ![1 / 2, 1, 1, 3 / 2, 1, 1, 1, 1] ∧
    tau 3 = ![-3 / 2, -2, -3, -9 / 2, -4, -3, -2, -1] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> funext i <;> fin_cases i <;> simp [tau, twoTau, cast8] <;> norm_num

private theorem pairQ8_tau_tau (i j : Fin 4) :
    pairQ8 (tau i) (tau j) = (pairD (twoTau i) (twoTau j) : ℚ) / 4 := by
  unfold tau
  rw [pairQ8_smul_left, pairQ8_smul_right, pairQ8_cast]
  ring

private theorem pairQ8_tau_cast (j : Fin 4) (v : V) :
    pairQ8 (tau j) (cast8 v) = (pairD (twoTau j) v : ℚ) / 2 := by
  unfold tau
  rw [pairQ8_smul_left, pairQ8_cast]
  ring

private theorem twoTau_gram_int :
    ∀ i j : Fin 4, pairD (twoTau i) (twoTau j) = if i = j then 4 else 0 := by
  decide +kernel

/-- **(1) The four copy vectors are orthonormal in E8 ⊗ ℚ.** -/
theorem tau_orthonormal (i j : Fin 4) :
    pairQ8 (tau i) (tau j) = if i = j then 1 else 0 := by
  rw [pairQ8_tau_tau, twoTau_gram_int]
  split_ifs <;> norm_num

/-! ## §2 The joining roots `tau j + tau k` -/

/-- The six ordered pairs `(j, k)` with `j < k`. -/
def pairs6 : List (Fin 4 × Fin 4) := [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

/-- Integer root coordinates of `tau j + tau k`. -/
def rPlusInt (j k : Fin 4) : V := fun a => (twoTau j a + twoTau k a) / 2

private theorem two_rPlusInt_eq :
    ∀ p ∈ pairs6, ∀ a : Fin 8, 2 * rPlusInt p.1 p.2 a = twoTau p.1 a + twoTau p.2 a := by
  decide +kernel

private theorem two_rPlusInt_all :
    ∀ j k : Fin 4, ∀ a : Fin 8, 2 * rPlusInt j k a = twoTau j a + twoTau k a := by
  decide +kernel

theorem cast8_rPlusInt (j k : Fin 4) : cast8 (rPlusInt j k) = tau j + tau k := by
  funext a
  have h : (2 : ℚ) * (rPlusInt j k a : ℚ) = (twoTau j a : ℚ) + (twoTau k a : ℚ) := by
    exact_mod_cast two_rPlusInt_all j k a
  simp only [cast8, Pi.add_apply, tau, Pi.smul_apply, smul_eq_mul]
  linarith

private theorem rPlusInt_mem_rl : ∀ p ∈ pairs6, rPlusInt p.1 p.2 ∈ rl := by decide +kernel

private theorem pairs6_complete (j k : Fin 4) (h : j < k) : (j, k) ∈ pairs6 := by
  fin_cases j <;> fin_cases k <;> simp_all [pairs6]

/-- **(2a) Each `tau j + tau k` (`j < k`) is a root of E8.** -/
theorem rPlus_isRoot (j k : Fin 4) (h : j < k) : IsRoot E8 (rPlusInt j k) :=
  Physics.Particles.Families.mem_rl.2 (rPlusInt_mem_rl (j, k) (pairs6_complete j k h))

private theorem rPlus_higgs_check :
    ∀ p ∈ pairs6,
      Physics.Particles.TwoFives.addr (rPlusInt p.1 p.2) ∈ Physics.Particles.TwoFives.higgsList ∧
      elecAVec ⬝ᵥ rPlusInt p.1 p.2 = 0 ∧
      pairD (rPlusInt p.1 p.2) nodeOne = 0 ∧
      pairD (rPlusInt p.1 p.2) nodeThree = 0 ∧
      pairD (rPlusInt p.1 p.2) nodeTwo = 1 ∧
      Physics.Particles.TwoFives.hyp6 (rPlusInt p.1 p.2) = -3 ∧
      Physics.Particles.TwoFives.rvec (rPlusInt p.1 p.2) =
        Physics.Particles.TwoFives.setVec [p.1.val + 1, p.2.val + 1] ∧
      Physics.Particles.TwoFives.fvec (rPlusInt p.1 p.2) =
        Physics.Particles.TwoFives.setVec [0, 1, 2, 3] ∧
      rPlusInt p.1 p.2 ∈ twentyL ∧
      trip (rPlusInt p.1 p.2) ∈ tensT := by
  unfold Physics.Particles.TwoFives.hyp6 Physics.Tick.ChargeAbove.hypAVec
  decide +kernel

/-- **(2b) Each `tau j + tau k` (`j < k`) is the neutral Higgs-shaped root `r+_{jk}` on `{j, k}`.**
It lies in `TwoFives.higgsList`, has electric charge 0, colour 0, weak pairing `+1` (not `0`),
hypercharge `-1/2`, room label `{j+1, k+1}`, and lies in `twentyL ∩ tensT`. -/
theorem rPlus_neutral_higgs (j k : Fin 4) (h : j < k) :
    Physics.Particles.TwoFives.addr (rPlusInt j k) ∈ Physics.Particles.TwoFives.higgsList ∧
    elecAVec ⬝ᵥ rPlusInt j k = 0 ∧
    pairD (rPlusInt j k) nodeOne = 0 ∧
    pairD (rPlusInt j k) nodeThree = 0 ∧
    pairD (rPlusInt j k) nodeTwo = 1 ∧
    Physics.Particles.TwoFives.hyp6 (rPlusInt j k) = -3 ∧
    Physics.Particles.TwoFives.rvec (rPlusInt j k) =
      Physics.Particles.TwoFives.setVec [j.val + 1, k.val + 1] ∧
    Physics.Particles.TwoFives.fvec (rPlusInt j k) =
      Physics.Particles.TwoFives.setVec [0, 1, 2, 3] ∧
    rPlusInt j k ∈ twentyL ∧
    trip (rPlusInt j k) ∈ tensT :=
  rPlus_higgs_check (j, k) (pairs6_complete j k h)

private theorem rPlus_unique_check :
    ∀ p ∈ pairs6, ∀ v ∈ rl,
      (Physics.Particles.TwoFives.addr v ∈ Physics.Particles.TwoFives.higgsList ∧
        elecAVec ⬝ᵥ v = 0 ∧
        pairD v nodeTwo = 1 ∧
        Physics.Particles.TwoFives.rvec v =
          Physics.Particles.TwoFives.setVec [p.1.val + 1, p.2.val + 1]) ↔
      v = rPlusInt p.1 p.2 := by
  decide +kernel

/-- **(2c) `rPlusInt j k` is the unique neutral Higgs-shaped root with `T3 = +1/2` on the pair
`{j+1, k+1}`.** -/
theorem rPlus_unique_on_pair (j k : Fin 4) (h : j < k) (v : V) (hv : IsRoot E8 v) :
    (Physics.Particles.TwoFives.addr v ∈ Physics.Particles.TwoFives.higgsList ∧
      elecAVec ⬝ᵥ v = 0 ∧
      pairD v nodeTwo = 1 ∧
      Physics.Particles.TwoFives.rvec v =
        Physics.Particles.TwoFives.setVec [j.val + 1, k.val + 1]) ↔
    v = rPlusInt j k :=
  rPlus_unique_check (j, k) (pairs6_complete j k h) v (Physics.Particles.Families.mem_rl.1 hv)

/-- The twelve neutral Higgs-shaped roots `±(tau j + tau k)`. -/
def twelveRoots : List V :=
  pairs6.map (fun p => rPlusInt p.1 p.2) ++ pairs6.map (fun p => -rPlusInt p.1 p.2)

/-- **(2d) The twelve roots `±(tau j + tau k)` are all 12 neutral Higgs-shaped roots of E8.** -/
theorem twelve_neutral_higgs :
    twelveRoots.length = 12 ∧
    twelveRoots.Nodup ∧
    (∀ v ∈ rl, v ∈ twelveRoots ↔
      (Physics.Particles.TwoFives.addr v ∈ Physics.Particles.TwoFives.higgsList ∧
        elecAVec ⬝ᵥ v = 0)) ∧
    (∀ v ∈ rl, v ∈ twelveRoots ↔ (v ∈ twentyL ∧ trip v ∈ tensT)) := by
  decide +kernel

/-- Mass-partner relation between two copy members, extending `Sixteen.massPair`'s five-sign flip
(first four `sg` signs negated, slot 4 sign kept). -/
abbrev IsMassPartner (v w : V) : Prop :=
  sg w 0 = -sg v 0 ∧ sg w 1 = -sg v 1 ∧ sg w 2 = -sg v 2 ∧ sg w 3 = -sg v 3 ∧ sg w 4 = sg v 4

/-- Complementary pair among `0..3` for a pair `j < k`. -/
def compPair (j k : Fin 4) : Fin 4 × Fin 4 :=
  if j = 0 ∧ k = 1 then (2, 3)
  else if j = 0 ∧ k = 2 then (1, 3)
  else if j = 0 ∧ k = 3 then (1, 2)
  else if j = 1 ∧ k = 2 then (0, 3)
  else if j = 1 ∧ k = 3 then (0, 2)
  else (0, 1)

private theorem rPlus_joins_up_check :
    ∀ p ∈ pairs6, ∀ e1 ∈ cp (lab p.1), sg e1 4 = -1 →
      let e2 := rPlusInt p.1 p.2 - e1
      e2 ∈ cp (lab p.2) ∧
      IsMassPartner e1 e2 ∧
      elecAVec ⬝ᵥ e1 + elecAVec ⬝ᵥ e2 = 0 ∧
      pairD e1 nodeOne + pairD e2 nodeOne = 0 ∧
      pairD e1 nodeThree + pairD e2 nodeThree = 0 := by
  decide +kernel

private theorem rMinus_joins_down_check :
    ∀ p ∈ pairs6, ∀ e1 ∈ cp (lab p.1), sg e1 4 = 1 →
      (rPlusInt p.1 p.2 - e1) ∉ cp (lab p.2) ∧
      let q := compPair p.1 p.2
      let e2 := -rPlusInt q.1 q.2 - e1
      e2 ∈ cp (lab p.2) ∧
      IsMassPartner e1 e2 ∧
      elecAVec ⬝ᵥ e1 + elecAVec ⬝ᵥ e2 = 0 ∧
      pairD e1 nodeOne + pairD e2 nodeOne = 0 ∧
      pairD e1 nodeThree + pairD e2 nodeThree = 0 := by
  decide +kernel

/-- **(2e) Joining property for up-type / neutrino members (CRY-841).** For every `j < k` and every
up-type/neutrino member `e1 ∈ Copy (lab j)` (`sg e1 4 = -1`), there is a unique `e2 ∈ Copy (lab k)`
with `e1 + e2 = tau j + tau k`, and `e2` is the mass partner of `e1` with opposite electric charge
and opposite colour. -/
theorem rPlus_joins_up_type (j k : Fin 4) (h : j < k) (e1 : V) (he1 : e1 ∈ Copy (lab j))
    (hup : sg e1 4 = -1) :
    (∃! e2 : V, e2 ∈ Copy (lab k) ∧ e1 + e2 = rPlusInt j k) ∧
    (∀ e2 ∈ Copy (lab k), e1 + e2 = rPlusInt j k →
      IsMassPartner e1 e2 ∧ elecAVec ⬝ᵥ e1 + elecAVec ⬝ᵥ e2 = 0 ∧
      pairD e1 nodeOne + pairD e2 nodeOne = 0 ∧ pairD e1 nodeThree + pairD e2 nodeThree = 0) := by
  obtain ⟨hmem, hp, hq, hc1, hc3⟩ :=
    rPlus_joins_up_check (j, k) (pairs6_complete j k h) e1 (mem_cp.2 he1) hup
  refine ⟨⟨rPlusInt j k - e1, ⟨mem_cp.1 hmem, add_sub_cancel e1 _⟩, ?_⟩, ?_⟩
  · intro y ⟨_, hy⟩
    calc y = (e1 + y) - e1 := (add_sub_cancel_left e1 y).symm
      _ = rPlusInt j k - e1 := by rw [hy]
  · intro e2 _ heq
    have hsub : e2 = rPlusInt j k - e1 := by
      calc e2 = (e1 + e2) - e1 := (add_sub_cancel_left e1 e2).symm
        _ = rPlusInt j k - e1 := by rw [heq]
    subst hsub
    exact ⟨hp, hq, hc1, hc3⟩

/-- **(2f) Joining property for down-type / charged-lepton members (CRY-841).** For `j < k` and
`e1 ∈ Copy (lab j)` with `sg e1 4 = 1`, `e1 + e2` never equals `rPlusInt j k` in `Copy (lab k)`;
instead `e1` joins uniquely to its mass partner in `Copy (lab k)` via `-rPlusInt q.1 q.2` on the
complementary pair `q = compPair j k`. -/
theorem rMinus_joins_down_type (j k : Fin 4) (h : j < k) (e1 : V) (he1 : e1 ∈ Copy (lab j))
    (hdn : sg e1 4 = 1) :
    (∀ e2 ∈ Copy (lab k), e1 + e2 ≠ rPlusInt j k) ∧
    (let q := compPair j k;
      (∃! e2 : V, e2 ∈ Copy (lab k) ∧ e1 + e2 = -rPlusInt q.1 q.2) ∧
      (∀ e2 ∈ Copy (lab k), e1 + e2 = -rPlusInt q.1 q.2 →
        IsMassPartner e1 e2 ∧ elecAVec ⬝ᵥ e1 + elecAVec ⬝ᵥ e2 = 0 ∧
        pairD e1 nodeOne + pairD e2 nodeOne = 0 ∧ pairD e1 nodeThree + pairD e2 nodeThree = 0)) := by
  obtain ⟨hnot, hmem, hp, hq, hc1, hc3⟩ :=
    rMinus_joins_down_check (j, k) (pairs6_complete j k h) e1 (mem_cp.2 he1) hdn
  refine ⟨?_, ?_⟩
  · intro e2 he2 heq
    apply hnot
    have hsub : e2 = rPlusInt j k - e1 := by
      calc e2 = (e1 + e2) - e1 := (add_sub_cancel_left e1 e2).symm
        _ = rPlusInt j k - e1 := by rw [heq]
    rw [← hsub]
    exact mem_cp.2 he2
  · dsimp only
    refine ⟨⟨-rPlusInt (compPair j k).1 (compPair j k).2 - e1, ⟨mem_cp.1 hmem, add_sub_cancel e1 _⟩,
      ?_⟩, ?_⟩
    · intro y ⟨_, hy⟩
      calc y = (e1 + y) - e1 := (add_sub_cancel_left e1 y).symm
        _ = -rPlusInt (compPair j k).1 (compPair j k).2 - e1 := by rw [hy]
    · intro e2 _ heq
      have hsub : e2 = -rPlusInt (compPair j k).1 (compPair j k).2 - e1 := by
        calc e2 = (e1 + e2) - e1 := (add_sub_cancel_left e1 e2).symm
          _ = -rPlusInt (compPair j k).1 (compPair j k).2 - e1 := by rw [heq]
      subst hsub
      exact ⟨hp, hq, hc1, hc3⟩

/-! ## §3 Which copy: `tau j` on the 64 members -/

private theorem twoTau_on_copies_int :
    ∀ j c : Fin 4, ∀ v ∈ cp (lab c),
      if c = j then (pairD (twoTau j) v = 1 ∨ pairD (twoTau j) v = 2)
      else (pairD (twoTau j) v = -1 ∨ pairD (twoTau j) v = 0) := by
  decide +kernel

/-- **(3) `tau j` pairs `1/2` or `1` with every member of copy `j`, and `-1/2` or `0` with every
member of the other three copies.** -/
theorem tau_on_copies (j c : Fin 4) (v : V) (hv : v ∈ Copy (lab c)) :
    if c = j then (pairQ8 (tau j) (cast8 v) = 1 / 2 ∨ pairQ8 (tau j) (cast8 v) = 1)
    else (pairQ8 (tau j) (cast8 v) = -1 / 2 ∨ pairQ8 (tau j) (cast8 v) = 0) := by
  have h := twoTau_on_copies_int j c v (mem_cp.2 hv)
  rw [pairQ8_tau_cast]
  split_ifs with hcj <;> simp only [hcj, ↓reduceIte] at h
  · rcases h with h1 | h2
    · left; rw [h1]; norm_num
    · right; rw [h2]; norm_num
  · rcases h with h1 | h2
    · left; rw [h1]; norm_num
    · right; rw [h2]; norm_num

/-! ## §4 The common part `u` and the regular tetrahedron `t` -/

/-- The common direction `u = (1/2) (tau 0 + tau 1 + tau 2 + tau 3)`. -/
def u : Fin 8 → ℚ := (1 / 2 : ℚ) • ∑ j : Fin 4, tau j

/-- The tetrahedral differences `t j = tau j - (1/2) u`. -/
def t (j : Fin 4) : Fin 8 → ℚ := tau j - (1 / 2 : ℚ) • u

theorem u_explicit : u = ![0, 1 / 2, 0, 0, -1 / 2, 0, 0, 0] := by
  funext i
  fin_cases i <;> simp [u, tau, twoTau, cast8, Fin.sum_univ_four] <;> norm_num

/-- **(4a) `<u, u> = 1`.** -/
theorem u_norm : pairQ8 u u = 1 := by
  rw [u_explicit, pairQ8_eq_D]
  norm_num

private theorem pairQ8_sum_right {ι : Type*} [DecidableEq ι] (S : Finset ι) (x : Fin 8 → ℚ)
    (f : ι → Fin 8 → ℚ) :
    pairQ8 x (∑ i ∈ S, f i) = ∑ i ∈ S, pairQ8 x (f i) := by
  induction S using Finset.induction_on with
  | empty => simp [pairQ8_eq_D]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, pairQ8_add_right, ih]

theorem tau_pair_u (j : Fin 4) : pairQ8 (tau j) u = 1 / 2 := by
  unfold u
  rw [pairQ8_smul_right, pairQ8_sum_right]
  have hs : (∑ i : Fin 4, pairQ8 (tau j) (tau i)) = 1 := by
    fin_cases j <;> simp [tau_orthonormal]
  rw [hs]
  norm_num

theorem t_orth_u (j : Fin 4) : pairQ8 (t j) u = 0 := by
  unfold t
  rw [pairQ8_sub_left, pairQ8_smul_left, tau_pair_u, u_norm]
  norm_num

/-- **(4b) The `t j` form a regular tetrahedron: `<t i, t i> = 3/4` and `<t i, t j> = -1/4` for
`i ≠ j`.** -/
theorem t_gram (i j : Fin 4) : pairQ8 (t i) (t j) = if i = j then 3 / 4 else -1 / 4 := by
  unfold t
  rw [pairQ8_sub_left, pairQ8_sub_right, pairQ8_sub_right,
    pairQ8_smul_left, pairQ8_smul_right, pairQ8_smul_right, pairQ8_smul_left]
  rw [tau_orthonormal, tau_pair_u, pairQ8_symm u (tau j), tau_pair_u, u_norm]
  split_ifs <;> norm_num

/-- **(4c) `t 0 + t 1 + t 2 + t 3 = 0`.** -/
theorem t_sum_zero : ∑ j : Fin 4, t j = 0 := by
  funext a
  simp only [Finset.sum_apply, t, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_four,
    Pi.zero_apply]
  have hu : u a = (1 / 2 : ℚ) * (tau 0 a + tau 1 a + tau 2 a + tau 3 a) := by
    simp [u, Fin.sum_univ_four]
  rw [hu]
  ring

private theorem sum_twoTau_on_copies_int :
    ∀ c : Fin 4, ∀ v ∈ cp (lab c),
      (∑ j : Fin 4, pairD (twoTau j) v) = if sg v 4 = -1 then 2 else -2 := by
  decide +kernel

/-- Bonus exact check from `ucharge.py`: `u` reads `+1/2` on `u, nu, uc, nuc` (`sg v 4 = -1`) and
`-1/2` on `d, e, dc, ec` (`sg v 4 = 1`) across all 64 members. -/
theorem u_on_copies (c : Fin 4) (v : V) (hv : v ∈ Copy (lab c)) :
    pairQ8 u (cast8 v) = if sg v 4 = -1 then 1 / 2 else -1 / 2 := by
  have h : u = (1 / 4 : ℚ) • ∑ j : Fin 4, cast8 (twoTau j) := by
    funext a
    simp [u, tau, Fin.sum_univ_four]
    ring
  rw [h, pairQ8_smul_left]
  have hsum : pairQ8 (∑ j : Fin 4, cast8 (twoTau j)) (cast8 v) =
      ∑ j : Fin 4, (pairD (twoTau j) v : ℚ) := by
    rw [pairQ8_symm, pairQ8_sum_right]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pairQ8_symm, pairQ8_cast]
  rw [hsum]
  have hint := sum_twoTau_on_copies_int c v (mem_cp.2 hv)
  have hq : (∑ j : Fin 4, (pairD (twoTau j) v : ℚ)) = ((∑ j : Fin 4, pairD (twoTau j) v : ℤ) : ℚ) := by
    push_cast; rfl
  rw [hq, hint]
  split_ifs <;> norm_num

/-! ## §5 E12's four null links `n 0 .. n 3`, `w`, and `s 0 .. s 3` -/

/-- E12's four null links (`FourNullLinks.n 0 .. 3`) embedded in `(Fin 12 → ℚ)`. -/
def nQ (j : Fin 4) : Fin 12 → ℚ := cast12 (Physics.SpaceTime.FourNullLinks.n j)

/-- Sum of the four null links `w = n 0 + n 1 + n 2 + n 3`. -/
def wQ : Fin 12 → ℚ := ∑ j : Fin 4, nQ j

/-- Spatial parts of the four links `s j = nQ j - (1/4) wQ`. -/
def s (j : Fin 4) : Fin 12 → ℚ := nQ j - (1 / 4 : ℚ) • wQ

theorem wQ_eq_w : wQ = cast12 Physics.SpaceTime.FourNullLinks.w := by
  funext k
  have hs := Physics.SpaceTime.FourNullLinks.sum_links k
  have h0 : Physics.SpaceTime.FourNullLinks.n 0 = Physics.SpaceTime.FourNullLinks.n1 := rfl
  have h1 : Physics.SpaceTime.FourNullLinks.n 1 = Physics.SpaceTime.FourNullLinks.n2 := rfl
  have h2 : Physics.SpaceTime.FourNullLinks.n 2 = Physics.SpaceTime.FourNullLinks.n3 := rfl
  have h3 : Physics.SpaceTime.FourNullLinks.n 3 = Physics.SpaceTime.FourNullLinks.n4 := rfl
  simp only [wQ, nQ, cast12, Finset.sum_apply, Fin.sum_univ_four, h0, h1, h2, h3]
  exact_mod_cast hs

theorem pairQ12_nQ (i j : Fin 4) : pairQ12 (nQ i) (nQ j) = if i = j then 0 else -1 := by
  unfold nQ
  rw [pairQ12_cast, Physics.SpaceTime.FourNullLinks.links_gram]
  split_ifs <;> norm_num

/-- **(5a) `<w, w> = -12`.** -/
theorem wQ_norm : pairQ12 wQ wQ = -12 := by
  rw [wQ_eq_w, pairQ12_cast, Physics.SpaceTime.FourNullLinks.w_square]
  norm_num

/-- **(5b) `<n j, w> = -3`.** -/
theorem nQ_pair_wQ (j : Fin 4) : pairQ12 (nQ j) wQ = -3 := by
  unfold wQ
  rw [pairQ12_sum_right]
  fin_cases j <;> simp [Fin.sum_univ_four, pairQ12_nQ] <;> norm_num

/-- **(5c) `<s j, w> = 0`.** -/
theorem s_orth_wQ (j : Fin 4) : pairQ12 (s j) wQ = 0 := by
  unfold s
  rw [pairQ12_sub_left, pairQ12_smul_left, nQ_pair_wQ, wQ_norm]
  norm_num

/-- **(5d) `<s i, s i> = 3/4` and `<s i, s j> = -1/4` for `i ≠ j`.** -/
theorem s_gram (i j : Fin 4) : pairQ12 (s i) (s j) = if i = j then 3 / 4 else -1 / 4 := by
  unfold s
  rw [pairQ12_sub_left, pairQ12_sub_right, pairQ12_sub_right,
    pairQ12_smul_left, pairQ12_smul_right, pairQ12_smul_right, pairQ12_smul_left]
  have hw_left : pairQ12 wQ (nQ j) = -3 := by
    unfold wQ
    rw [pairQ12_sum_left]
    fin_cases j <;> simp [Fin.sum_univ_four, pairQ12_nQ] <;> norm_num
  rw [pairQ12_nQ, nQ_pair_wQ, hw_left, wQ_norm]
  split_ifs <;> norm_num

/-- **(5e) `s 0 + s 1 + s 2 + s 3 = 0`.** -/
theorem s_sum_zero : ∑ j : Fin 4, s j = 0 := by
  funext a
  simp only [Finset.sum_apply, s, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_four,
    Pi.zero_apply]
  have hw : wQ a = nQ 0 a + nQ 1 a + nQ 2 a + nQ 3 a := by
    simp [wQ, Fin.sum_univ_four]
  rw [hw]
  ring

/-! ## §6 One shape: equality of Gram matrices and orthogonal decompositions -/

/-- The 4 × 4 Gram matrix of `(t 0, .., t 3)` in E8 ⊗ ℚ. -/
def gramCopies : Matrix (Fin 4) (Fin 4) ℚ := Matrix.of fun i j => pairQ8 (t i) (t j)

/-- The 4 × 4 Gram matrix of `(s 0, .., s 3)` in E12 ⊗ ℚ. -/
def gramLinks : Matrix (Fin 4) (Fin 4) ℚ := Matrix.of fun i j => pairQ12 (s i) (s j)

/-- **(6a) One shape:** the Gram matrix of `(t 0, .., t 3)` equals the Gram matrix of
`(s 0, .., s 3)`. -/
theorem gram_copies_eq_gram_links : gramCopies = gramLinks := by
  ext i j
  simp only [gramCopies, gramLinks, Matrix.of_apply, t_gram, s_gram]

theorem tau_decomp (j : Fin 4) : tau j = (1 / 2 : ℚ) • u + t j := by
  unfold t; abel

theorem nQ_decomp (j : Fin 4) : nQ j = (1 / 4 : ℚ) • wQ + s j := by
  unfold s; abel

theorem half_u_norm : pairQ8 ((1 / 2 : ℚ) • u) ((1 / 2 : ℚ) • u) = 1 / 4 := by
  rw [pairQ8_smul_left, pairQ8_smul_right, u_norm]; norm_num

theorem quarter_wQ_norm : pairQ12 ((1 / 4 : ℚ) • wQ) ((1 / 4 : ℚ) • wQ) = -3 / 4 := by
  rw [pairQ12_smul_left, pairQ12_smul_right, wQ_norm]; norm_num

/-- **(6b) Copy decomposition:** `<tau j, tau j> = <(1/2) u, (1/2) u> + <t j, t j> = 1/4 + 3/4 = 1`. -/
theorem tau_norm_decomp (j : Fin 4) :
    pairQ8 (tau j) (tau j) = pairQ8 ((1 / 2 : ℚ) • u) ((1 / 2 : ℚ) • u) + pairQ8 (t j) (t j) ∧
    pairQ8 ((1 / 2 : ℚ) • u) ((1 / 2 : ℚ) • u) = 1 / 4 ∧
    pairQ8 (t j) (t j) = 3 / 4 ∧
    pairQ8 (tau j) (tau j) = 1 := by
  refine ⟨?_, half_u_norm, ?_, ?_⟩
  · rw [half_u_norm, t_gram, tau_orthonormal]
    simp; norm_num
  · rw [t_gram]; simp
  · rw [tau_orthonormal]; simp

/-- **(6c) Link decomposition:** `<n j, n j> = <(1/4) w, (1/4) w> + <s j, s j> = -3/4 + 3/4 = 0`. -/
theorem nQ_norm_decomp (j : Fin 4) :
    pairQ12 (nQ j) (nQ j) = pairQ12 ((1 / 4 : ℚ) • wQ) ((1 / 4 : ℚ) • wQ) + pairQ12 (s j) (s j) ∧
    pairQ12 ((1 / 4 : ℚ) • wQ) ((1 / 4 : ℚ) • wQ) = -3 / 4 ∧
    pairQ12 (s j) (s j) = 3 / 4 ∧
    pairQ12 (nQ j) (nQ j) = 0 := by
  refine ⟨?_, quarter_wQ_norm, ?_, ?_⟩
  · rw [quarter_wQ_norm, s_gram, pairQ12_nQ]
    simp; norm_num
  · rw [s_gram]; simp
  · rw [pairQ12_nQ]; simp

/-! ## §7 The day on the copies (`DayClosedForm.Tvec` / `DayOutFromHub.betaC`) -/

/-- The day functional `f(x) = <Tvec, x>` using `DayClosedForm.Tvec` (`= -DayOutFromHub.betaC`). -/
def dayF (x : Fin 8 → ℚ) : ℚ := pairQ8 (cast8 Physics.Tick.DayClosedForm.Tvec) x

theorem Tvec_eq_neg_betaC :
    Physics.Tick.DayClosedForm.Tvec = -Physics.Tick.DayOutFromHub.betaC := by
  decide

/-- **(7a) The day on the four copies:** `f(tau j) = (1, 0, -1, -2)`. -/
theorem dayF_tau :
    dayF (tau 0) = 1 ∧ dayF (tau 1) = 0 ∧ dayF (tau 2) = -1 ∧ dayF (tau 3) = -2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [dayF, tau, twoTau, Physics.Tick.DayClosedForm.Tvec, cast8, pairQ8_eq_D] <;> norm_num

/-- **(7b) The day on `u`:** `f(u) = -1` (so each copy's common part `(1/2) u` reads `-1/2`). -/
theorem dayF_u : dayF u = -1 := by
  rw [u_explicit]
  simp [dayF, Physics.Tick.DayClosedForm.Tvec, cast8, pairQ8_eq_D]
  norm_num

theorem dayF_half_u : dayF ((1 / 2 : ℚ) • u) = -1 / 2 := by
  unfold dayF
  rw [pairQ8_smul_right]
  have hu : pairQ8 (cast8 Physics.Tick.DayClosedForm.Tvec) u = -1 := dayF_u
  rw [hu]
  norm_num

theorem dayF_t :
    dayF (t 0) = 3 / 2 ∧ dayF (t 1) = 1 / 2 ∧ dayF (t 2) = -1 / 2 ∧ dayF (t 3) = -3 / 2 := by
  have hsub : ∀ j : Fin 4, dayF (t j) = dayF (tau j) - dayF ((1 / 2 : ℚ) • u) := by
    intro j
    unfold dayF t
    exact pairQ8_sub_right _ _ _
  rw [hsub 0, hsub 1, hsub 2, hsub 3, dayF_tau.1, dayF_tau.2.1, dayF_tau.2.2.1, dayF_tau.2.2.2,
    dayF_half_u]
  norm_num

/-- **(7c) Additivity on the joining roots:** `f(tau j + tau k) = f(tau j) + f(tau k)`. -/
theorem dayF_rPlus (j k : Fin 4) :
    dayF (cast8 (rPlusInt j k)) = dayF (tau j) + dayF (tau k) := by
  unfold dayF
  rw [cast8_rPlusInt, pairQ8_add_right]

/-! ## §8 The twelve, twice -/

theorem twelve_pair_u : ∀ r ∈ twelveRoots, pairQ8 (cast8 r) u = 1 ∨ pairQ8 (cast8 r) u = -1 := by
  intro r hr
  simp only [twelveRoots, List.mem_append, List.mem_map] at hr
  rcases hr with ⟨p, _, rfl⟩ | ⟨p, _, rfl⟩
  · left
    rw [cast8_rPlusInt, pairQ8_add_left, tau_pair_u, tau_pair_u]
    norm_num
  · right
    have hneg : cast8 (-rPlusInt p.1 p.2) = -cast8 (rPlusInt p.1 p.2) := rfl
    rw [hneg, pairQ8_neg_left, cast8_rPlusInt, pairQ8_add_left, tau_pair_u, tau_pair_u]
    norm_num

/-- **(8a) Over the twelve roots `±(tau j + tau k)`, `∑ <r, u>^2 = 12`.** -/
theorem twelve_E8_sum_sq : (twelveRoots.map fun r => (pairQ8 (cast8 r) u) ^ 2).sum = 12 := by
  have hlen : twelveRoots.length = 12 := twelve_neutral_higgs.1
  have hsq : ∀ r ∈ twelveRoots, (pairQ8 (cast8 r) u) ^ 2 = 1 := by
    intro r hr
    rcases twelve_pair_u r hr with h | h <;> rw [h] <;> norm_num
  have hmap : twelveRoots.map (fun r => (pairQ8 (cast8 r) u) ^ 2) = List.replicate 12 (1 : ℚ) := by
    apply List.ext_getElem
    · simp [hlen]
    · intro i hi1 hi2
      simp only [List.getElem_map, List.getElem_replicate]
      exact hsq _ (List.getElem_mem _)
  rw [hmap]
  norm_num

/-- **(8b) In E12, `-<w, w> = 12`.** -/
theorem twelve_E12_neg_w_sq : -pairQ12 wQ wQ = 12 := by
  rw [wQ_norm]
  norm_num

/-- **(8c) Both twelves together.** -/
theorem twelve_twice :
    (twelveRoots.map fun r => (pairQ8 (cast8 r) u) ^ 2).sum = 12 ∧ -pairQ12 wQ wQ = 12 :=
  ⟨twelve_E8_sum_sq, twelve_E12_neg_w_sq⟩

/-- Contrast with `wQ_norm = -12`: in E8, `|(∑ tau j)|^2 = 4`. -/
theorem sum_tau_norm : pairQ8 (∑ j : Fin 4, tau j) (∑ j : Fin 4, tau j) = 4 := by
  have h : ∑ j : Fin 4, tau j = (2 : ℚ) • u := by
    funext a
    simp only [u, Pi.smul_apply, smul_eq_mul]
    ring
  rw [h, pairQ8_smul_left, pairQ8_smul_right, u_norm]
  norm_num

end Physics.SpaceTime.FourCopiesAndFourLinks
