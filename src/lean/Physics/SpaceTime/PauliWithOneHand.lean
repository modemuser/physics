import Mathlib
import Physics.SpaceTime.ExchangeSignOfTwoWalkers
import Physics.SpaceTime.DiracOnThePair

/-!
# Pauli with one hand: the second factor of the walker, and what the exchange sign is

**Records:** CRY-785
**Shows:**
- **The two swaps** (`swap_eq`, Dirac's identity `swap = (1 + σ·σ)/2` read off the quaternion units): with `kS = (1 - Σ_a L_a ⊗ L_a)/2` (swap of the two spins) and `kF = (1 - Σ_a R_a ⊗ R_a)/2` (swap of the two second factors), the exchange of the two walkers is the product `swap = kS · kF`.
- **`exchange_sign_is_minus_second_factor`** (general): if `kF ψ = f ψ` (`f² = 1`) and the exchange about each of the three axes multiplies `ψ` by the same `s`, then for `ψ ≠ 0`: `s = -f`, `(L_a ⊗ L_a) ψ = ψ` for each `a` (the two spins form the singlet), and `swap ψ = s ψ`. I.e.
- **Turn the 2 into 1** (`kF_of_kRz`, `kRz_of_both`, `pauli_with_one_hand`, `one_hand_summary`): if the two second factors are the same up to sign, `(R_z ⊗ R_z) ψ = -ψ` (true when both walkers are in the `+i` line of `R_z`, or both in the `-i` line; `H = ker(R_z - i)` is a copy of the spinor `ℂ²` that every `L_a`.
- **What the tick sees of the second factor** (real matrices, `CombinedTick`, `RightHandIsBackward`, `DiracOnThePair`): `hop_blind` (every hop `F_a(c, s) = c - s L_a`, and `A`, `B`, commute with every `X` that commutes with the three `L_a`, e.g.
**Does not show:**
- **Assumed / put in (Exact form used here: the two walkers carry the SAME value of the second factor, `(R_z ⊗ R_z) ψ = -ψ`. This is PUT IN; the file does not show that two alike walkers must have it. The exchange `E_a` is the run-1760 reading (turn the pair by half a turn, swap the places).
**Rests on:** none (mathematics only)
-/

open Matrix Kronecker Physics.SpaceTime Physics.Tick Physics.Matter Physics.SpaceTime.ExchangeSignOfTwoWalkers
noncomputable section
namespace Physics.SpaceTime.PauliWithOneHand

abbrev C4 := ThirdsOnLinks.C4
abbrev M16 := Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ

abbrev cLx : C4 := ThirdsOnLinks.Lx
abbrev cLy : C4 := ThirdsOnLinks.Ly
abbrev cLz : C4 := ThirdsOnLinks.Lz
abbrev cRx : C4 := ThirdsOnLinks.Rx
abbrev cRy : C4 := ThirdsOnLinks.Ry
abbrev cRz : C4 := ThirdsOnLinks.Rz

macro "c4m" : tactic =>
  `(tactic| (ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, ThirdsOnLinks.Lx, ThirdsOnLinks.Ly, ThirdsOnLinks.Lz,
      ThirdsOnLinks.Rx, ThirdsOnLinks.Ry, ThirdsOnLinks.Rz] <;> norm_num))

theorem R_sq : cRx * cRx = -1 ∧ cRy * cRy = -1 ∧ cRz * cRz = -1 := by
  refine ⟨?_, ?_, ?_⟩ <;> c4m

theorem R_prod : cRx * cRy = -cRz ∧ cRy * cRz = -cRx ∧ cRz * cRx = -cRy ∧
    cRy * cRx = cRz ∧ cRz * cRy = cRx ∧ cRx * cRz = cRy := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> c4m

theorem LR_comm : (cLx * cRx = cRx * cLx ∧ cLx * cRy = cRy * cLx ∧ cLx * cRz = cRz * cLx) ∧
    (cLy * cRx = cRx * cLy ∧ cLy * cRy = cRy * cLy ∧ cLy * cRz = cRz * cLy) ∧
    (cLz * cRx = cRx * cLz ∧ cLz * cRy = cRy * cLz ∧ cLz * cRz = cRz * cLz) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;> c4m

/-- `kr R_a`, `kr L_a` on two walkers -/
abbrev kLx : M16 := kr cLx
abbrev kLy : M16 := kr cLy
abbrev kLz : M16 := kr cLz
abbrev kRx : M16 := kr cRx
abbrev kRy : M16 := kr cRy
abbrev kRz : M16 := kr cRz

theorem kR_rel : kRx * kRy = kRz ∧ kRy * kRz = kRx ∧ kRz * kRx = kRy ∧
    kRy * kRx = kRz ∧ kRz * kRy = kRx ∧ kRx * kRz = kRy ∧
    kRx * kRx = 1 ∧ kRy * kRy = 1 ∧ kRz * kRz = 1 := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := R_prod
  obtain ⟨s1, s2, s3⟩ := R_sq
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← kr_mul, a1, kr_neg]
  · rw [← kr_mul, a2, kr_neg]
  · rw [← kr_mul, a3, kr_neg]
  · rw [← kr_mul, a4]
  · rw [← kr_mul, a5]
  · rw [← kr_mul, a6]
  · rw [← kr_mul, s1, kr_neg, kr_one]
  · rw [← kr_mul, s2, kr_neg, kr_one]
  · rw [← kr_mul, s3, kr_neg, kr_one]

theorem kL_rel : kLx * kLy = kLz ∧ kLy * kLz = kLx ∧ kLz * kLx = kLy ∧
    kLy * kLx = kLz ∧ kLz * kLy = kLx ∧ kLx * kLz = kLy := kr_prod

theorem kLR_comm : ∀ A ∈ ({kLx, kLy, kLz} : Set M16), ∀ B ∈ ({kRx, kRy, kRz} : Set M16),
    A * B = B * A := by
  obtain ⟨⟨c11, c12, c13⟩, ⟨c21, c22, c23⟩, ⟨c31, c32, c33⟩⟩ := LR_comm
  intro A hA B hB
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hA hB
  rcases hA with rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl <;>
  (simp only [← kr_mul]; congr 1)

def swapM : M16 := Matrix.of fun p q => if q = p.swap then 1 else 0

theorem swapM_mulVec (ψ : W2) : swapM *ᵥ ψ = swapV ψ := by
  funext p
  simp [swapM, swapV, Matrix.mulVec, dotProduct]

/-- `(1 - Σ_a L_a ⊗ L_a) / 2`: the exchange of the two spins (Dirac's identity). -/
def kS : M16 := (1/2 : ℂ) • (1 - (kLx + kLy + kLz))
/-- `(1 - Σ_a R_a ⊗ R_a) / 2`: the exchange of the two second factors. -/
def kF : M16 := (1/2 : ℂ) • (1 - (kRx + kRy + kRz))

set_option maxHeartbeats 4000000 in
theorem swap_eq : swapM = kS * kF := by
  ext ⟨i, j⟩ ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
  simp [swapM, kS, kF, kr, Matrix.mul_apply, Matrix.sub_apply, Matrix.add_apply,
    Fintype.sum_prod_type, Fin.sum_univ_four, Matrix.kroneckerMap_apply,
    ThirdsOnLinks.Lx, ThirdsOnLinks.Ly, ThirdsOnLinks.Lz,
    ThirdsOnLinks.Rx, ThirdsOnLinks.Ry, ThirdsOnLinks.Rz, Matrix.one_apply] <;> norm_num

theorem swapV_eq (ψ : W2) : swapV ψ = kS *ᵥ (kF *ᵥ ψ) := by
  rw [← swapM_mulVec, swap_eq, Matrix.mulVec_mulVec]

theorem comm_mulVec {X Y : M16} (h : Commute X Y) (v : W2) : X *ᵥ (Y *ᵥ v) = Y *ᵥ (X *ᵥ v) := by
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h.eq]

theorem kL_commute : Commute kLx kLy ∧ Commute kLx kLz ∧ Commute kLy kLz := by
  obtain ⟨h1, h2, h3, g1, g2, g3⟩ := kL_rel
  exact ⟨h1.trans g1.symm, g3.trans h3.symm, h2.trans g2.symm⟩

theorem kR_commute : Commute kRx kRy ∧ Commute kRx kRz ∧ Commute kRy kRz := by
  obtain ⟨h1, h2, h3, g1, g2, g3, -⟩ := kR_rel
  exact ⟨h1.trans g1.symm, g3.trans h3.symm, h2.trans g2.symm⟩

theorem commute_poly {A X Y Z : M16} (hx : Commute A X) (hy : Commute A Y) (hz : Commute A Z)
    (c : ℂ) : Commute A (c • (1 - (X + Y + Z))) :=
  ((Commute.one_right A).sub_right ((hx.add_right hy).add_right hz)).smul_right c

theorem kLa_kS : Commute kLx kS ∧ Commute kLy kS ∧ Commute kLz kS := by
  obtain ⟨cxy, cxz, cyz⟩ := kL_commute
  exact ⟨commute_poly (Commute.refl _) cxy cxz _, commute_poly cxy.symm (Commute.refl _) cyz _,
    commute_poly cxz.symm cyz.symm (Commute.refl _) _⟩

theorem kLa_kF : Commute kLx kF ∧ Commute kLy kF ∧ Commute kLz kF := by
  have h := kLR_comm
  have c : ∀ A ∈ ({kLx, kLy, kLz} : Set M16), Commute A kF := fun A hA =>
    commute_poly (h A hA _ (by simp)) (h A hA _ (by simp)) (h A hA _ (by simp)) _
  exact ⟨c _ (by simp), c _ (by simp), c _ (by simp)⟩

theorem kS_of_fixed (ψ : W2) (hx : kLx *ᵥ ψ = ψ) (hy : kLy *ᵥ ψ = ψ) (hz : kLz *ᵥ ψ = ψ) :
    kS *ᵥ ψ = -ψ := by
  simp only [kS, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, hx,
    hy, hz]
  module

theorem axis_fixed (A : C4) (hS : Commute (kr A) kS) (hF : Commute (kr A) kF) (ψ : W2)
    (f s : ℂ) (hf : f * f = 1) (hs : s * s = 1) (hFψ : kF *ᵥ ψ = f • ψ)
    (hSψ : kS *ᵥ ψ = (f * s) • ψ) (hE : swapV (kr A *ᵥ ψ) = s • ψ) : kr A *ᵥ ψ = ψ := by
  have h1 : swapV (kr A *ᵥ ψ) = s • (kr A *ᵥ ψ) := by
    rw [swapV_eq, comm_mulVec hF.symm, hFψ, Matrix.mulVec_smul, Matrix.mulVec_smul,
      comm_mulVec hS.symm, hSψ, Matrix.mulVec_smul, smul_smul]
    congr 1
    calc f * (f * s) = (f * f) * s := by ring
      _ = s := by rw [hf, one_mul]
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs
  exact smul_right_injective _ hs0 (h1.symm.trans hE)

/-- **The general statement.** Let two walkers be in a state whose second factor has swap
sign `f` (`kF ψ = f ψ`, `f² = 1`). If the exchange about each of the three axes multiplies the
state by the same `s`, then (for `ψ ≠ 0`) `s = -f`, every `L_a ⊗ L_a` acts as `+1` (the two spins
are in the singlet), and the overall swap sign is `s = -f`. -/
theorem exchange_sign_is_minus_second_factor (ψ : W2) (f s : ℂ) (hf : f * f = 1)
    (hF : kF *ᵥ ψ = f • ψ) (hx : Ex ψ = s • ψ) (hy : Ey ψ = s • ψ) (hz : Ez ψ = s • ψ) :
    ψ = 0 ∨ (s = -f ∧ kLx *ᵥ ψ = ψ ∧ kLy *ᵥ ψ = ψ ∧ kLz *ᵥ ψ = ψ ∧ swapV ψ = s • ψ) := by
  by_cases h0 : ψ = 0
  · exact Or.inl h0
  refine Or.inr ?_
  have hss : (s * s) • ψ = ψ := by
    have := (E_sq).1 ψ
    rw [hx] at this
    have h2 : Ex (s • ψ) = s • Ex ψ := E_smul _ _ _
    rw [h2, hx, smul_smul] at this
    exact this
  have hs : s * s = 1 := by
    have : (s * s - 1) • ψ = 0 := by rw [sub_smul, hss, one_smul, sub_self]
    rcases smul_eq_zero.mp this with h | h
    · exact sub_eq_zero.mp h
    · exact absurd h h0
  have hsw : swapV ψ = s • ψ := by
    have := swap_parity_of_fixed s ψ hx hy hz
    rw [this, hs, mul_one]
  have hSψ : kS *ᵥ ψ = (f * s) • ψ := by
    have h1 : f • (kS *ᵥ ψ) = s • ψ := by
      rw [← Matrix.mulVec_smul, ← hF, ← swapV_eq]; exact hsw
    calc kS *ᵥ ψ = (f * f) • (kS *ᵥ ψ) := by rw [hf, one_smul]
      _ = f • (f • (kS *ᵥ ψ)) := by rw [smul_smul]
      _ = (f * s) • ψ := by rw [h1, smul_smul]
  obtain ⟨cS1, cS2, cS3⟩ := kLa_kS
  obtain ⟨cF1, cF2, cF3⟩ := kLa_kF
  have hxx : kLx *ᵥ ψ = ψ :=
    axis_fixed cLx cS1 cF1 ψ f s hf hs hF hSψ (by rw [← Ex_eq]; exact hx)
  have hyy : kLy *ᵥ ψ = ψ :=
    axis_fixed cLy cS2 cF2 ψ f s hf hs hF hSψ (by rw [← Ey_eq]; exact hy)
  have hzz : kLz *ᵥ ψ = ψ :=
    axis_fixed cLz cS3 cF3 ψ f s hf hs hF hSψ (by rw [← Ez_eq]; exact hz)
  have hneg := kS_of_fixed ψ hxx hyy hzz
  have hfs : f * s = -1 := by
    have : (f * s + 1) • ψ = 0 := by rw [add_smul, ← hSψ, hneg, one_smul, neg_add_cancel]
    rcases smul_eq_zero.mp this with h | h
    · exact eq_neg_of_add_eq_zero_left h
    · exact absurd h h0
  refine ⟨?_, hxx, hyy, hzz, hsw⟩
  calc s = (f * f) * s := by rw [hf, one_mul]
    _ = f * (f * s) := by ring
    _ = -f := by rw [hfs]; ring

/-- Second factor symmetric (`f = 1`): every common exchange sign is `-1` and the swap is `-1`. -/
theorem symmetric_second_factor (ψ : W2) (hF : kF *ᵥ ψ = ψ) (s : ℂ)
    (hx : Ex ψ = s • ψ) (hy : Ey ψ = s • ψ) (hz : Ez ψ = s • ψ) :
    swapV ψ = -ψ ∧ (ψ ≠ 0 → s = -1) := by
  have hF' : kF *ᵥ ψ = (1 : ℂ) • ψ := by rw [one_smul]; exact hF
  rcases exchange_sign_is_minus_second_factor ψ 1 s (by norm_num) hF' hx hy hz with h | ⟨h1, -, -, -, h5⟩
  · subst h; exact ⟨by funext p; simp [swapV], fun h => absurd rfl h⟩
  · have : s = -1 := by simpa using h1
    subst this
    exact ⟨by simpa using h5, fun _ => rfl⟩

/-- Second factor antisymmetric (`f = -1`): the common exchange sign is `+1` and the swap is `+1`. -/
theorem antisymmetric_second_factor (ψ : W2) (hF : kF *ᵥ ψ = -ψ) (s : ℂ)
    (hx : Ex ψ = s • ψ) (hy : Ey ψ = s • ψ) (hz : Ez ψ = s • ψ) :
    swapV ψ = ψ ∧ (ψ ≠ 0 → s = 1) := by
  have hF' : kF *ᵥ ψ = (-1 : ℂ) • ψ := by rw [neg_one_smul]; exact hF
  rcases exchange_sign_is_minus_second_factor ψ (-1) s (by norm_num) hF' hx hy hz with h | ⟨h1, -, -, -, h5⟩
  · subst h; exact ⟨by funext p; simp [swapV], fun h => absurd rfl h⟩
  · have : s = 1 := by simpa using h1
    subst this
    exact ⟨by simpa using h5, fun _ => rfl⟩


/-! ### Turn the 2 into 1: both walkers carry the same value of the second factor -/

/-- Only `R_z ⊗ R_z = -1` is needed: then the second factor is symmetric. -/
theorem kF_of_kRz (ψ : W2) (h : kRz *ᵥ ψ = -ψ) : kF *ᵥ ψ = ψ := by
  obtain ⟨-, -, a3, -, -, a6, -⟩ := kR_rel
  have hy : kRy *ᵥ ψ = -(kRx *ᵥ ψ) := by
    rw [← a3, ← Matrix.mulVec_mulVec]
    have hc : Commute kRz kRx := a3.trans a6.symm
    rw [comm_mulVec hc, h, Matrix.mulVec_neg]
  simp only [kF, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, hy, h]
  module

theorem kRz_of_both (ψ : W2) (h1 : (cRz ⊗ₖ (1 : C4)) *ᵥ ψ = Complex.I • ψ)
    (h2 : ((1 : C4) ⊗ₖ cRz) *ᵥ ψ = Complex.I • ψ) : kRz *ᵥ ψ = -ψ := by
  have : kRz = (cRz ⊗ₖ (1 : C4)) * ((1 : C4) ⊗ₖ cRz) := by
    rw [← Matrix.mul_kronecker_mul, mul_one, one_mul]; rfl
  rw [this, ← Matrix.mulVec_mulVec, h2, Matrix.mulVec_smul, h1, smul_smul, Complex.I_mul_I,
    neg_one_smul]

/-- **Pauli with one hand.** Two walkers whose second factors are the same up to sign
(`R_z ⊗ R_z ψ = -ψ`, which holds when both sit in the `+i` (or both in the `-i`) eigenspace of
`R_z`, `kRz_of_both`). If the exchange about each of the three axes multiplies the state by the
same `s`, then the swap of the two walkers is `-1` on it, and for `ψ ≠ 0` the common sign is `-1`
and the two spins are in the singlet. -/
theorem pauli_with_one_hand (ψ : W2) (hz2 : kRz *ᵥ ψ = -ψ) (s : ℂ)
    (hx : Ex ψ = s • ψ) (hy : Ey ψ = s • ψ) (hz : Ez ψ = s • ψ) :
    swapV ψ = -ψ ∧ (ψ ≠ 0 → s = -1 ∧ kLx *ᵥ ψ = ψ ∧ kLy *ᵥ ψ = ψ ∧ kLz *ᵥ ψ = ψ) := by
  have hF := kF_of_kRz ψ hz2
  have hF' : kF *ᵥ ψ = (1 : ℂ) • ψ := by rw [one_smul]; exact hF
  by_cases h0 : ψ = 0
  · subst h0; exact ⟨by funext p; simp [swapV], fun h => absurd rfl h⟩
  rcases exchange_sign_is_minus_second_factor ψ 1 s (by norm_num) hF' hx hy hz with h | ⟨h1, h2, h3, h4, h5⟩
  · exact absurd h h0
  · have : s = -1 := by simpa using h1
    subst this
    exact ⟨by simpa using h5, fun _ => ⟨rfl, h2, h3, h4⟩⟩

/-- The two second-factor lines used below: `R_z u = i u`. -/
def u1 : Fin 4 → ℂ := ![1, 0, 0, -Complex.I]
def u2 : Fin 4 → ℂ := ![0, 1, Complex.I, 0]

/-- The singlet of two spins, both second factors in the `+i` line of `R_z`. -/
def psiS : W2 := fun p => u1 p.1 * u2 p.2 - u2 p.1 * u1 p.2

theorem psiS_ne : psiS ≠ 0 := by
  intro h
  have := congrFun h (0, 1)
  simp [psiS, u1, u2] at this

macro "w2m" : tactic =>
  `(tactic| (funext ⟨i, j⟩; fin_cases i <;> fin_cases j <;>
    simp [Ex_eq, Ey_eq, Ez_eq, swapV, psiS, u1, u2, kr, Matrix.mulVec, dotProduct,
      Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Fin.sum_univ_four, Matrix.one_apply,
      ThirdsOnLinks.Lx, ThirdsOnLinks.Ly, ThirdsOnLinks.Lz, ThirdsOnLinks.Rz] <;>
    ring_nf <;> simp [Complex.ext_iff]))

theorem psiS_firstfactor : (cRz ⊗ₖ (1 : C4)) *ᵥ psiS = Complex.I • psiS := by w2m
theorem psiS_secondfactor : ((1 : C4) ⊗ₖ cRz) *ᵥ psiS = Complex.I • psiS := by w2m
theorem psiS_exchange : Ex psiS = -psiS ∧ Ey psiS = -psiS ∧ Ez psiS = -psiS := by
  refine ⟨?_, ?_, ?_⟩ <;> w2m

/-- In the one-line space (`H ⊗ H`, `H = ker (R_z - i)`, dimension 4) the singlet exists, has
exchange sign `-1` about every axis and swap `-1`; and by `pauli_with_one_hand` it is the only
kind of state with one sign about all three axes. -/
theorem one_hand_summary :
    (∃ ψ : W2, ψ ≠ 0 ∧ (cRz ⊗ₖ (1 : C4)) *ᵥ ψ = Complex.I • ψ ∧
        ((1 : C4) ⊗ₖ cRz) *ᵥ ψ = Complex.I • ψ ∧
        Ex ψ = -ψ ∧ Ey ψ = -ψ ∧ Ez ψ = -ψ ∧ swapV ψ = -ψ) ∧
    (∀ ψ : W2, (cRz ⊗ₖ (1 : C4)) *ᵥ ψ = Complex.I • ψ → ((1 : C4) ⊗ₖ cRz) *ᵥ ψ = Complex.I • ψ →
      ∀ s : ℂ, Ex ψ = s • ψ → Ey ψ = s • ψ → Ez ψ = s • ψ →
        swapV ψ = -ψ ∧ (ψ ≠ 0 → s = -1)) := by
  obtain ⟨a, b, c⟩ := psiS_exchange
  refine ⟨⟨psiS, psiS_ne, psiS_firstfactor, psiS_secondfactor, a, b, c,
    (pauli_with_one_hand psiS (kRz_of_both _ psiS_firstfactor psiS_secondfactor) (-1)
      (by simpa using a) (by simpa using b) (by simpa using c)).1⟩, ?_⟩
  intro ψ h1 h2 s hx hy hz
  have := pauli_with_one_hand ψ (kRz_of_both ψ h1 h2) s hx hy hz
  exact ⟨this.1, fun h => (this.2 h).1⟩


/-! ### Where the second factor sits against the tower's contrast states (run 1760) -/

macro "kfm" : tactic =>
  `(tactic| (funext ⟨i, j⟩; fin_cases i <;> fin_cases j <;>
    simp [kF, kr, psiPlus, psiMinus, Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.add_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Fin.sum_univ_four,
      Matrix.one_apply, ThirdsOnLinks.Rx, ThirdsOnLinks.Ry, ThirdsOnLinks.Rz] <;> norm_num))

/-- Run 1760's all-`+1` state (symmetric swap) has an ANTIsymmetric second factor. -/
theorem psiPlus_second_factor : kF *ᵥ psiPlus = -psiPlus := by kfm
/-- Run 1760's all-`-1` state (antisymmetric swap) has a symmetric second factor. -/
theorem psiMinus_second_factor : kF *ᵥ psiMinus = psiMinus := by kfm

/-! ### Which operators of the tick do not see the second factor (real 4x4 and 8x8 matrices) -/

section Real

open Physics.SpaceTime.CombinedTick Physics.Matter.RightHandIsBackward Physics.SpaceTime.DiracOnThePair
  Physics.Matter.RealMeeting

/-- A matrix that commutes with `L_x, L_y, L_z` (such as `R_x, R_y, R_z`) commutes with every hop
`F_a(c, s) = c - s L_a` and with the products `A` and `B` of the three hops. -/
theorem hop_blind (X : M4) (hx : CombinedTick.Lx * X = X * CombinedTick.Lx)
    (hy : CombinedTick.Ly * X = X * CombinedTick.Ly) (hz : CombinedTick.Lz * X = X * CombinedTick.Lz)
    (cx sx cy sy cz sz : ℝ) :
    Fx cx sx * X = X * Fx cx sx ∧ Fy cy sy * X = X * Fy cy sy ∧ Fz cz sz * X = X * Fz cz sz ∧
    A cx sx cy sy cz sz * X = X * A cx sx cy sy cz sz ∧
    B cx sx cy sy cz sz * X = X * B cx sx cy sy cz sz := by
  have f : ∀ (c s : ℝ) (L : M4), L * X = X * L → (c • (1 : M4) - s • L) * X = X * (c • (1 : M4) - s • L) := by
    intro c s L h
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, h, Matrix.one_mul, Matrix.mul_one]
  have h1 : Fx cx sx * X = X * Fx cx sx := f _ _ _ hx
  have h2 : Fy cy sy * X = X * Fy cy sy := f _ _ _ hy
  have h3 : Fz cz sz * X = X * Fz cz sz := f _ _ _ hz
  have c1 : Commute (Fx cx sx) X := h1
  have c2 : Commute (Fy cy sy) X := h2
  have c3 : Commute (Fz cz sz) X := h3
  refine ⟨h1, h2, h3, ?_, ?_⟩
  · exact ((c3.mul_left c2).mul_left c1 : Commute (Fz cz sz * Fy cy sy * Fx cx sx) X)
  · exact ((c1.mul_left c2).mul_left c3 : Commute (Fx cx sx * Fy cy sy * Fz cz sz) X)

/-- Forward and backward block `D2(A, B)` and the hand swap `Rev` do not see `D2(X, X)`. -/
theorem block_blind (X : M4) (hx : CombinedTick.Lx * X = X * CombinedTick.Lx)
    (hy : CombinedTick.Ly * X = X * CombinedTick.Ly) (hz : CombinedTick.Lz * X = X * CombinedTick.Lz)
    (cx sx cy sy cz sz : ℝ) :
    D2 (A cx sx cy sy cz sz) (B cx sx cy sy cz sz) * D2 X X =
      D2 X X * D2 (A cx sx cy sy cz sz) (B cx sx cy sy cz sz) := by
  obtain ⟨-, -, -, hA, hB⟩ := hop_blind X hx hy hz cx sx cy sy cz sz
  rw [D2_mul, D2_mul, hA, hB]

/-- **The tick is blind to the second factor on the octet.** For `X` commuting with the three
turns (e.g. `X = R_a`), one tick `V* = Rev D2(A, B) S8` acts on the octet `q` (the vectors
`(v, -v)`, where `S8 = -1`) in the same way before and after `D2(X, X)`. -/
theorem tick_blind_on_octet (X : M4) (hx : CombinedTick.Lx * X = X * CombinedTick.Lx)
    (hy : CombinedTick.Ly * X = X * CombinedTick.Ly) (hz : CombinedTick.Lz * X = X * CombinedTick.Lz)
    (cx sx cy sy cz sz : ℝ) :
    Vs cx sx cy sy cz sz * D2 X X * q = D2 X X * Vs cx sx cy sy cz sz * q := by
  have hq : D2 X X * q = q * D2 X X := D2_q X
  have hR : D2 X X * Rev = Rev * D2 X X := (Rev_D2 X).symm
  have hAB := block_blind X hx hy hz cx sx cy sy cz sz
  have e1 : S8 * (q * D2 X X) = -(q * D2 X X) := by
    rw [← Matrix.mul_assoc, S8_q]; simp
  have e2 : S8 * q = -q := S8_q
  calc Vs cx sx cy sy cz sz * D2 X X * q
      = Rev * D2 (A cx sx cy sy cz sz) (B cx sx cy sy cz sz) * (S8 * (D2 X X * q)) := by
        unfold Vs; simp only [Matrix.mul_assoc]
    _ = -(Rev * (D2 (A cx sx cy sy cz sz) (B cx sx cy sy cz sz) * (D2 X X * q))) := by
        rw [hq, e1]; simp [Matrix.mul_assoc]
    _ = -(D2 X X * (Rev * (D2 (A cx sx cy sy cz sz) (B cx sx cy sy cz sz) * q))) := by
        congr 1
        rw [← Matrix.mul_assoc (D2 (A cx sx cy sy cz sz) (B cx sx cy sy cz sz)), hAB,
          Matrix.mul_assoc, ← Matrix.mul_assoc Rev, ← hR, Matrix.mul_assoc]
    _ = D2 X X * Vs cx sx cy sy cz sz * q := by
        unfold Vs
        have : D2 X X * (Rev * D2 (A cx sx cy sy cz sz) (B cx sx cy sy cz sz) * S8) * q
            = D2 X X * (Rev * D2 (A cx sx cy sy cz sz) (B cx sx cy sy cz sz) * (S8 * q)) := by
          simp only [Matrix.mul_assoc]
        rw [this, e2]; simp [Matrix.mul_assoc]


/-- The coin `S8` is NOT blind to the second factor: it does not commute with `D2(R_x, R_x)`. -/
theorem S8_not_blind : S8 * D2 RightHandIsBackward.Rx RightHandIsBackward.Rx ≠
    D2 RightHandIsBackward.Rx RightHandIsBackward.Rx * S8 := by
  intro h
  have := congrFun (congrFun h (Sum.inl 0)) (Sum.inl 0)
  simp [S8, J8, D2, RightHandIsBackward.Rx, Matrix.mul_apply, Fintype.sum_sum_type,
    Fin.sum_univ_four, Matrix.one_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁] at this
  norm_num at this

/-! ### The Dirac octet: `K` and `Γ_a` do not see the second factor -/

theorem Gh_blind (X P : M4) (h : X * P = P * X) : Gh X * D2 P P * q = D2 P P * Gh X * q := by
  have hq := D2_q P
  have hc : D2 X X * D2 P P = D2 P P * D2 X X := by rw [D2_mul, D2_mul, h]
  calc Gh X * D2 P P * q = Gh X * (q * D2 P P) := by rw [Matrix.mul_assoc, hq]
    _ = (Gh X * q) * D2 P P := by rw [Matrix.mul_assoc]
    _ = -(D2 X X * (q * D2 P P)) := by rw [Gh_q]; simp [Matrix.mul_assoc]
    _ = -(D2 X X * (D2 P P * q)) := by rw [hq]
    _ = -((D2 X X * D2 P P) * q) := by rw [Matrix.mul_assoc]
    _ = -((D2 P P * D2 X X) * q) := by rw [hc]
    _ = -(D2 P P * (D2 X X * q)) := by rw [Matrix.mul_assoc]
    _ = D2 P P * (Gh X * q) := by rw [Gh_q]; simp
    _ = D2 P P * Gh X * q := by rw [Matrix.mul_assoc]

theorem gamma_blind_on_octet (X Y P P' : M4) (h1 : X * P = P * X) (h2 : Y * P' = P' * Y) :
    Gam X Y * pairU (D2 P P) (D2 P' P') * Qp = pairU (D2 P P) (D2 P' P') * Gam X Y * Qp := by
  unfold Gam Qp
  rw [pairU_mul, pairU_mul, pairU_mul, pairU_mul, Gh_blind X P h1, Gh_blind Y P' h2]

theorem K_blind_on_octet (P P' : M4) (hP : Mm * P = P' * Mm) :
    Kp * pairU (D2 P P) (D2 P' P') * Qp = pairU (D2 P P) (D2 P' P') * Kp * Qp := by
  have hP' : Mmᵀ * P' = P * Mmᵀ := by
    obtain ⟨-, h2⟩ := Mm_orth
    calc Mmᵀ * P' = Mmᵀ * (P' * (Mm * Mmᵀ)) := by rw [(Mm_orth).1, Matrix.mul_one]
      _ = Mmᵀ * (P' * Mm) * Mmᵀ := by simp only [Matrix.mul_assoc]
      _ = Mmᵀ * (Mm * P) * Mmᵀ := by rw [hP]
      _ = (Mmᵀ * Mm) * P * Mmᵀ := by simp only [Matrix.mul_assoc]
      _ = P * Mmᵀ := by rw [h2, Matrix.one_mul]
  have i1 : T1 * D2 P P * q = D2 P' P' * T1 * q := by
    calc T1 * D2 P P * q = T1 * (q * D2 P P) := by rw [Matrix.mul_assoc, D2_q]
      _ = (T1 * q) * D2 P P := by rw [Matrix.mul_assoc]
      _ = (q * T2) * D2 P P := by rw [T1_q]
      _ = q * (T2 * D2 P P) := by rw [Matrix.mul_assoc]
      _ = q * (D2 P' P' * T2) := by rw [T2, D2_mul, D2_mul, hP]
      _ = (q * D2 P' P') * T2 := by rw [Matrix.mul_assoc]
      _ = (D2 P' P' * q) * T2 := by rw [D2_q]
      _ = D2 P' P' * (q * T2) := by rw [Matrix.mul_assoc]
      _ = D2 P' P' * (T1 * q) := by rw [T1_q]
      _ = D2 P' P' * T1 * q := by rw [Matrix.mul_assoc]
  have i2 : T1ᵀ * D2 P' P' * q = D2 P P * T1ᵀ * q := by
    calc T1ᵀ * D2 P' P' * q = T1ᵀ * (q * D2 P' P') := by rw [Matrix.mul_assoc, D2_q]
      _ = (T1ᵀ * q) * D2 P' P' := by rw [Matrix.mul_assoc]
      _ = (T2ᵀ * q) * D2 P' P' := by rw [T1t_q]
      _ = T2ᵀ * (q * D2 P' P') := by rw [Matrix.mul_assoc]
      _ = T2ᵀ * (D2 P' P' * q) := by rw [D2_q]
      _ = (T2ᵀ * D2 P' P') * q := by rw [Matrix.mul_assoc]
      _ = (D2 P P * T2ᵀ) * q := by rw [T2_T, D2_mul, D2_mul, hP']
      _ = D2 P P * (T2ᵀ * q) := by rw [Matrix.mul_assoc]
      _ = D2 P P * (T1ᵀ * q) := by rw [T1t_q]
      _ = D2 P P * T1ᵀ * q := by rw [Matrix.mul_assoc]
  unfold Kp Qp pairK pairU
  simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    Matrix.neg_mul, Matrix.mul_neg, neg_zero]
  rw [i1, i2]

/-- If `Y` is the left turn `L'` carried through `Mm` and `P` commutes with `L'`, the conjugate
of `P` commutes with `Y`. -/
theorem hand2_commute (Y L' P : M4) (hY : Mm * L' * Mmᵀ = -Y) (h : L' * P = P * L') :
    Y * (Mm * P * Mmᵀ) = (Mm * P * Mmᵀ) * Y := by
  have hYe : Y = -(Mm * L' * Mmᵀ) := by rw [hY, neg_neg]
  have e : ∀ M : M4, Mmᵀ * (Mm * M) = M := fun M => by
    rw [← Matrix.mul_assoc, (Mm_orth).2, Matrix.one_mul]
  rw [hYe]
  simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc, e]
  rw [← Matrix.mul_assoc L', h, Matrix.mul_assoc]

/-- **The Dirac octet does not see the second factor.** Let `P` commute with the three left turns
(e.g. `P = R_x`, `R_y`, `R_z`) and let `Φ = diag(D2(P,P), D2(P',P'))` with `P' = Mm P Mmᵀ` (the same
second factor seen from the right hand through the meeting `Mm`). Then on the octet `Q` the meeting
generator `K` and the three generators `Γ_x, Γ_y, Γ_z` commute with `Φ`. -/
theorem dirac_octet_blind (P : M4) (hx : CombinedTick.Lx * P = P * CombinedTick.Lx)
    (hy : CombinedTick.Ly * P = P * CombinedTick.Ly) (hz : CombinedTick.Lz * P = P * CombinedTick.Lz) :
    let Φ := pairU (D2 P P) (D2 (Mm * P * Mmᵀ) (Mm * P * Mmᵀ))
    Kp * Φ * Qp = Φ * Kp * Qp ∧
    Gam CombinedTick.Lx RightHandIsBackward.Rx * Φ * Qp = Φ * Gam CombinedTick.Lx RightHandIsBackward.Rx * Qp ∧
    Gam CombinedTick.Ly RightHandIsBackward.Ry * Φ * Qp = Φ * Gam CombinedTick.Ly RightHandIsBackward.Ry * Qp ∧
    Gam CombinedTick.Lz RightHandIsBackward.Rz * Φ * Qp = Φ * Gam CombinedTick.Lz RightHandIsBackward.Rz * Qp := by
  intro Φ
  obtain ⟨m1, m2, m3⟩ := Mm_L
  refine ⟨K_blind_on_octet P _ ?_, gamma_blind_on_octet _ _ _ _ hx ?_,
    gamma_blind_on_octet _ _ _ _ hy ?_, gamma_blind_on_octet _ _ _ _ hz ?_⟩
  · obtain ⟨-, h2⟩ := Mm_orth
    calc Mm * P = Mm * P * (Mmᵀ * Mm) := by rw [h2, Matrix.mul_one]
      _ = (Mm * P * Mmᵀ) * Mm := by simp only [Matrix.mul_assoc]
  · exact hand2_commute _ _ P m1 hx
  · exact hand2_commute _ _ P m2 hy
  · exact hand2_commute _ _ P m3 hz

end Real

end Physics.SpaceTime.PauliWithOneHand
