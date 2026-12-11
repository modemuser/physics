import Mathlib
import Physics.Stack.Nine
import Physics.Billiard.Ten
import Physics.E8.FirstFiveStoreys
import Physics.SpaceTime.SpaceTimeNullLinks

/-!
# Stack root wavefront on E₁₀ and null-link frame coordinate on E₁₂

**Records:** CRY-923
**Shows:**
- Shown (`#print axioms`: standard `[propext, Classical.choice, Quot.sound]` only; no `sorry`, no `axiom`, no `native_decide`).**
- `ofCoords_props`: `ofCoords x l f` has exact `xpart = x`, `level = l`, and `frame = f`.
- `stack_root_wavefront` and `stack_root_wavefront_iff`: pairing `ofE9 (Nine.ofPair α n)` with `ofCoords x 1 f` in `Ten.form` equals `Space.pair α x - n`, which vanishes iff `Space.pair α x = n`.
- `frameAlongLink_e12Decomp`: in `E₁₂`, `v = e12Embed e - ∑ j : Fin 4, c j • nLink 3 j` has exact link coordinate `-c j` on link `j` (`nLinkCoeffs v j = -(c j)`).
- `e12_frame_fourier`: shifting `c` by `± Pi.single j 1` shifts the link-Fourier factor `exp(I * ∑ k, p k * (frame k))` by `exp(∓ I * p j)`.
**Does not show:**
- The clean-lattice `E₉` root embedding `ofPair α n` into `E₁₀` (`Physics/Nine`, `Physics/Ten`, `Physics/Space`) and the four `d = 3` forward null links `nLink 3` in `E₁₂` (`SpaceTimeNullLinks`).
- Any dynamical wave equation or physical identification of `E₁₀`, `E₁₂`, or the Fourier momentum `p`.
**Rests on:** none (mathematics only)
-/

namespace Physics.Stack.StackRootWavefront

open Physics.E8 Physics.Billiard Physics.Tick Physics.Particles Physics.SpaceTime Physics.Stack
open Physics.SpaceTime.SpaceTimeNullLinks (nLink)

/-! ## §1 Stack root wavefront at `E₁₀` -/

/-- Embed a 9-vector of `E₉` into `E₁₀` by `0` on the tenth node (index `9`). -/
def ofE9 (v : Fin 9 → ℤ) : Fin 10 → ℤ :=
  ![v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, 0]

/-- Construct the `E₁₀` vector with `E₈` spatial part `x`, tenth-node level `l`, and frame `f`
(so index `8` is `l + f`, index `9` is `l`, and index `k < 8` is `x k + (l + f) * θ k`). -/
def ofCoords (x : Fin 8 → ℤ) (l f : ℤ) : Fin 10 → ℤ :=
  ![x 0 + 2 * (l + f), x 1 + 3 * (l + f), x 2 + 4 * (l + f), x 3 + 6 * (l + f),
    x 4 + 5 * (l + f), x 5 + 4 * (l + f), x 6 + 3 * (l + f), x 7 + 2 * (l + f), l + f, l]

theorem ofCoords_props (x : Fin 8 → ℤ) (l f : ℤ) :
    Ten.xpart (ofCoords x l f) = x ∧
    Ten.level (ofCoords x l f) = l ∧
    Ten.frame (ofCoords x l f) = f := by
  refine ⟨?_, ?_, ?_⟩
  · ext i; fin_cases i <;> simp [Ten.xpart, ofCoords] <;> ring
  · rfl
  · simp [Ten.frame, ofCoords]

/-- **A stack root `ofE9 (Nine.ofPair α n)` pairs with `ofCoords x 1 f` as `Space.pair α x - n`.** -/
theorem stack_root_wavefront (α x : Fin 8 → ℤ) (n f : ℤ) :
    Ten.form (ofE9 (Nine.ofPair α n)) (ofCoords x 1 f) = Physics.E8.FirstFiveStoreys.pair α x - n := by
  simp [Ten.form, Ten.C10, ofE9, Nine.ofPair, ofCoords, Physics.E8.FirstFiveStoreys.pair, Ten.E8lit_eq, Ten.E8lit,
    Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  ring

/-- Hence a place `(x, level = 1, frame = f)` lies on the null wavefront of stack root `(α, n)`
if and only if `Space.pair α x = n`. -/
theorem stack_root_wavefront_iff (α x : Fin 8 → ℤ) (n f : ℤ) :
    Ten.form (ofE9 (Nine.ofPair α n)) (ofCoords x 1 f) = 0 ↔ Physics.E8.FirstFiveStoreys.pair α x = n := by
  rw [stack_root_wavefront]
  omega

/-! ## §2 Null-link frame coordinate and Fourier shift at `E₁₂` -/

/-- Embed `e : Fin 8 → ℤ` into `E₁₂` (`0` on nodes `8..11`). -/
def e12Embed (e : Fin 8 → ℤ) : Fin 12 → ℤ :=
  fun i => if h : i.val < 8 then e ⟨i.val, h⟩ else 0

/-- Recover the 4 `nLink 3` coordinates from tail entries `8..11` of a vector in `E₁₂`. -/
def nLinkCoeffs (v : Fin 12 → ℤ) : Fin 4 → ℤ :=
  ![v 8 - v 9, v 9 - v 10, v 10 - v 11, v 11]

/-- Vector `e - ∑ j, c j • nLink 3 j` in `E₁₂`. -/
def frameAlongLink (e : Fin 8 → ℤ) (c : Fin 4 → ℤ) : Fin 12 → ℤ :=
  e12Embed e - ∑ j : Fin 4, c j • nLink 3 j

private lemma frameAlongLink_at8 (e : Fin 8 → ℤ) (c : Fin 4 → ℤ) :
    frameAlongLink e c 8 = -(c 0 + c 1 + c 2 + c 3) := by
  have he8 : e12Embed e 8 = 0 := by simp [e12Embed]
  have hn0 : nLink 3 0 8 = 1 := by decide
  have hn1 : nLink 3 1 8 = 1 := by decide
  have hn2 : nLink 3 2 8 = 1 := by decide
  have hn3 : nLink 3 3 8 = 1 := by decide
  simp [frameAlongLink, Fin.sum_univ_four, he8, hn0, hn1, hn2, hn3]

private lemma frameAlongLink_at9 (e : Fin 8 → ℤ) (c : Fin 4 → ℤ) :
    frameAlongLink e c 9 = -(c 1 + c 2 + c 3) := by
  have he9 : e12Embed e 9 = 0 := by simp [e12Embed]
  have hn0 : nLink 3 0 9 = 0 := by decide
  have hn1 : nLink 3 1 9 = 1 := by decide
  have hn2 : nLink 3 2 9 = 1 := by decide
  have hn3 : nLink 3 3 9 = 1 := by decide
  simp [frameAlongLink, Fin.sum_univ_four, he9, hn0, hn1, hn2, hn3]

private lemma frameAlongLink_at10 (e : Fin 8 → ℤ) (c : Fin 4 → ℤ) :
    frameAlongLink e c 10 = -(c 2 + c 3) := by
  have he10 : e12Embed e 10 = 0 := by simp [e12Embed]
  have hn0 : nLink 3 0 10 = 0 := by decide
  have hn1 : nLink 3 1 10 = 0 := by decide
  have hn2 : nLink 3 2 10 = 1 := by decide
  have hn3 : nLink 3 3 10 = 1 := by decide
  simp [frameAlongLink, Fin.sum_univ_four, he10, hn0, hn1, hn2, hn3]

private lemma frameAlongLink_at11 (e : Fin 8 → ℤ) (c : Fin 4 → ℤ) :
    frameAlongLink e c 11 = -(c 3) := by
  have he11 : e12Embed e 11 = 0 := by simp [e12Embed]
  have hn0 : nLink 3 0 11 = 0 := by decide
  have hn1 : nLink 3 1 11 = 0 := by decide
  have hn2 : nLink 3 2 11 = 0 := by decide
  have hn3 : nLink 3 3 11 = 1 := by decide
  simp [frameAlongLink, Fin.sum_univ_four, he11, hn0, hn1, hn2, hn3]

/-- The frame coordinate along link `j` of `e12Embed e - ∑ k, c k • nLink 3 k` equals `-c j`. -/
theorem frameAlongLink_e12Decomp (e : Fin 8 → ℤ) (c : Fin 4 → ℤ) (j : Fin 4) :
    nLinkCoeffs (frameAlongLink e c) j = -(c j) := by
  fin_cases j
  · simp [nLinkCoeffs, frameAlongLink_at8, frameAlongLink_at9]
  · simp [nLinkCoeffs, frameAlongLink_at9, frameAlongLink_at10]
  · simp [nLinkCoeffs, frameAlongLink_at10, frameAlongLink_at11]
  · simp [nLinkCoeffs, frameAlongLink_at11]

/-- Link-Fourier phase `exp (I * ∑ k, p k * (nLinkCoeffs v k))`. -/
noncomputable def linkFourier (p : Fin 4 → ℝ) (v : Fin 12 → ℤ) : ℂ :=
  Complex.exp (Complex.I * ∑ k : Fin 4, (p k : ℂ) * ((nLinkCoeffs v k : ℤ) : ℂ))

/-- Shifting coordinate `c` along link `j` by `+1` or `-1` multiplies `linkFourier p` by
`exp (-I * p j)` or `exp (+I * p j)` respectively. -/
theorem e12_frame_fourier (p : Fin 4 → ℝ) (e : Fin 8 → ℤ) (c : Fin 4 → ℤ) (j : Fin 4) :
    linkFourier p (frameAlongLink e (c + Pi.single j (1 : ℤ))) =
      Complex.exp (-Complex.I * (p j : ℂ)) * linkFourier p (frameAlongLink e c) ∧
    linkFourier p (frameAlongLink e (c - Pi.single j (1 : ℤ))) =
      Complex.exp (Complex.I * (p j : ℂ)) * linkFourier p (frameAlongLink e c) := by
  have hsum_add :
      (∑ k : Fin 4, (p k : ℂ) * ((nLinkCoeffs (frameAlongLink e (c + Pi.single j 1)) k : ℤ) : ℂ)) =
        (∑ k : Fin 4, (p k : ℂ) * ((nLinkCoeffs (frameAlongLink e c) k : ℤ) : ℂ)) - (p j : ℂ) := by
    have hpt : ∀ k : Fin 4,
        ((nLinkCoeffs (frameAlongLink e (c + Pi.single j 1)) k : ℤ) : ℂ) =
          ((nLinkCoeffs (frameAlongLink e c) k : ℤ) : ℂ) - if k = j then (1 : ℂ) else 0 := by
      intro k
      rw [frameAlongLink_e12Decomp, frameAlongLink_e12Decomp, Pi.add_apply]
      by_cases hkj : k = j
      · subst hkj; simp; ring
      · simp [hkj]
    simp_rw [hpt, mul_sub, Finset.sum_sub_distrib]
    have hs : (∑ k : Fin 4, (p k : ℂ) * (if k = j then (1 : ℂ) else 0)) = (p j : ℂ) := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [hkj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [hs]
  have hsum_sub :
      (∑ k : Fin 4, (p k : ℂ) * ((nLinkCoeffs (frameAlongLink e (c - Pi.single j 1)) k : ℤ) : ℂ)) =
        (∑ k : Fin 4, (p k : ℂ) * ((nLinkCoeffs (frameAlongLink e c) k : ℤ) : ℂ)) + (p j : ℂ) := by
    have hpt : ∀ k : Fin 4,
        ((nLinkCoeffs (frameAlongLink e (c - Pi.single j 1)) k : ℤ) : ℂ) =
          ((nLinkCoeffs (frameAlongLink e c) k : ℤ) : ℂ) + if k = j then (1 : ℂ) else 0 := by
      intro k
      rw [frameAlongLink_e12Decomp, frameAlongLink_e12Decomp, Pi.sub_apply]
      by_cases hkj : k = j
      · subst hkj; simp; ring
      · simp [hkj]
    simp_rw [hpt, mul_add, Finset.sum_add_distrib]
    have hs : (∑ k : Fin 4, (p k : ℂ) * (if k = j then (1 : ℂ) else 0)) = (p j : ℂ) := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [hkj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [hs]
  constructor
  · unfold linkFourier
    rw [hsum_add, mul_sub, ← Complex.exp_add]
    congr 1; ring
  · unfold linkFourier
    rw [hsum_sub, mul_add, ← Complex.exp_add]
    congr 1; ring

#print axioms ofCoords_props
#print axioms stack_root_wavefront
#print axioms stack_root_wavefront_iff
#print axioms frameAlongLink_e12Decomp
#print axioms e12_frame_fourier

end Physics.Stack.StackRootWavefront
