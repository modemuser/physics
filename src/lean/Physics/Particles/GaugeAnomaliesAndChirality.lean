import Physics.E8.BooleanH8AndObstruction
import Mathlib

/-!
# Clean-lattice Pati-Salam Branching, `16` vs `15` Anomalies, Zero-Sum Chiral Obstruction, Equivariant Yukawa Antisymmetry, `E_6 x A_3` Gap Partition, `Q(E_8)/Q(D_5)` `BCC` Glue, and `120 -> 36` Quartic Spherical `4`-Design Frame (Lean Milestone 18)

**Records:** CRY-010, CRY-109, CRY-154, CRY-155, CRY-401, CRY-408, CRY-628
**Shows:**
- Proves the main results (pairQ_intToRat8, pairQ_symm, pairQ_mulVec_const, rootKey32_inj, rootList_bounds, mem_rootList_iff_key, a3Roots3_isRoot, mem_d5RootsList_iff) on the module's objects.
**Does not show:**
- Demoted back to open (30 Nov 2026 honest audit): the verified Lean proof in [Physics/Particles/Copy1GaugeAlgebra, Physics/Particles/GaugeAnomaliesAndChirality, Reached/StrongForce] is a top-down target specification (continuum GR/QFT/thermo template or put-in.
**Rests on:** none (mathematics only)
-/

namespace Physics.Particles.GaugeAnomaliesAndChirality

open Matrix BigOperators
open Physics.E8.Storeys
open Physics.E8.Ground
open Physics.E8.Roof
open Physics.Billiard.Ten
open Physics.Billiard.WebMotion
open Physics.SpaceTime.TitsShift
open Physics.Particles.EdgeAxes
open Physics.Tick.HalfDayWeakpair
open Physics.Stack.Weil16
open Physics.Billiard.Spinor32AndEuler
open Physics.E8.BooleanH8AndObstruction

/-! ## §0 Common Clean-Crystal Helpers -/

/-- Cast an integer `8`-vector to `ℚ^8`. -/
def intToRat8 (v : Fin 8 → ℤ) : Fin 8 → ℚ := fun i => (v i : ℚ)

/-- Rational `E_8` Cartan pairing `uᵀ E8lit v` on `ℚ^8`. -/
def pairQ (u v : Fin 8 → ℚ) : ℚ :=
  u ⬝ᵥ (E8lit.map (Int.cast : ℤ → ℚ) *ᵥ v)

theorem pairQ_intToRat8 (u v : Fin 8 → ℤ) :
    pairQ (intToRat8 u) (intToRat8 v) = (pair8 u v : ℚ) := by
  simp only [pairQ, pair8, intToRat8, Matrix.mulVec, dotProduct, Matrix.map_apply]
  push_cast
  rfl

theorem pairQ_symm (u v : Fin 8 → ℚ) : pairQ u v = pairQ v u := by
  simp [pairQ, E8lit, Matrix.mulVec, dotProduct, Fin.sum_univ_eight]; ring

theorem pairQ_mulVec_const (h : Fin 8 → ℚ) (f : Fin 8 → ℚ)
    (hf : E8lit.map (Int.cast : ℤ → ℚ) *ᵥ h = f) (v : Fin 8 → ℤ) :
    pairQ h (intToRat8 v) = ∑ i : Fin 8, f i * (v i : ℚ) := by
  rw [pairQ_symm]
  simp only [pairQ, hf, intToRat8, dotProduct]
  refine Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- Base-`32` injective key on `[-16, 15]^8` for fast kernel membership checks. -/
def rootKey32 (v : Fin 8 → ℤ) : ℤ :=
  (v 0 + 16) + 32 * ((v 1 + 16) + 32 * ((v 2 + 16) + 32 * ((v 3 + 16) +
  32 * ((v 4 + 16) + 32 * ((v 5 + 16) + 32 * ((v 6 + 16) + 32 * (v 7 + 16)))))))

theorem rootKey32_inj {u v : Fin 8 → ℤ}
    (hu : ∀ i, -16 ≤ u i ∧ u i < 16) (hv : ∀ i, -16 ≤ v i ∧ v i < 16)
    (hk : rootKey32 u = rootKey32 v) : u = v := by
  unfold rootKey32 at hk
  have hu0 := hu 0; have hv0 := hv 0
  have hu1 := hu 1; have hv1 := hv 1
  have hu2 := hu 2; have hv2 := hv 2
  have hu3 := hu 3; have hv3 := hv 3
  have hu4 := hu 4; have hv4 := hv 4
  have hu5 := hu 5; have hv5 := hv 5
  have hu6 := hu 6; have hv6 := hv 6
  have hu7 := hu 7; have hv7 := hv 7
  have h0 : u 0 = v 0 := by omega
  have hk1 : (u 1 + 16) + 32 * ((u 2 + 16) + 32 * ((u 3 + 16) +
      32 * ((u 4 + 16) + 32 * ((u 5 + 16) + 32 * ((u 6 + 16) + 32 * (u 7 + 16)))))) =
      (v 1 + 16) + 32 * ((v 2 + 16) + 32 * ((v 3 + 16) +
      32 * ((v 4 + 16) + 32 * ((v 5 + 16) + 32 * ((v 6 + 16) + 32 * (v 7 + 16)))))) := by omega
  have h1 : u 1 = v 1 := by omega
  have hk2 : (u 2 + 16) + 32 * ((u 3 + 16) + 32 * ((u 4 + 16) + 32 * ((u 5 + 16) +
      32 * ((u 6 + 16) + 32 * (u 7 + 16))))) =
      (v 2 + 16) + 32 * ((v 3 + 16) + 32 * ((v 4 + 16) + 32 * ((v 5 + 16) +
      32 * ((v 6 + 16) + 32 * (v 7 + 16))))) := by omega
  have h2 : u 2 = v 2 := by omega
  have hk3 : (u 3 + 16) + 32 * ((u 4 + 16) + 32 * ((u 5 + 16) +
      32 * ((u 6 + 16) + 32 * (u 7 + 16)))) =
      (v 3 + 16) + 32 * ((v 4 + 16) + 32 * ((v 5 + 16) +
      32 * ((v 6 + 16) + 32 * (v 7 + 16)))) := by omega
  have h3 : u 3 = v 3 := by omega
  have hk4 : (u 4 + 16) + 32 * ((u 5 + 16) + 32 * ((u 6 + 16) + 32 * (u 7 + 16))) =
      (v 4 + 16) + 32 * ((v 5 + 16) + 32 * ((v 6 + 16) + 32 * (v 7 + 16))) := by omega
  have h4 : u 4 = v 4 := by omega
  have hk5 : (u 5 + 16) + 32 * ((u 6 + 16) + 32 * (u 7 + 16)) =
      (v 5 + 16) + 32 * ((v 6 + 16) + 32 * (v 7 + 16)) := by omega
  have h5 : u 5 = v 5 := by omega
  have hk6 : (u 6 + 16) + 32 * (u 7 + 16) = (v 6 + 16) + 32 * (v 7 + 16) := by omega
  have h6 : u 6 = v 6 := by omega
  have h7 : u 7 = v 7 := by omega
  ext i; fin_cases i <;> assumption

theorem rootList_bounds : ∀ r ∈ rootList (k := 8) P8, ∀ i : Fin 8, -6 ≤ r i ∧ r i ≤ 6 := by
  decide +kernel

def rootKeys240 : List ℤ := (rootList (k := 8) P8).map rootKey32

theorem mem_rootList_iff_key {v : Fin 8 → ℤ} (hv : ∀ i, -16 ≤ v i ∧ v i < 16) :
    v ∈ rootList (k := 8) P8 ↔ rootKey32 v ∈ rootKeys240 := by
  constructor
  · intro h; exact List.mem_map.2 ⟨v, h, rfl⟩
  · intro h
    rcases List.mem_map.1 h with ⟨r, hr, hkr⟩
    have hr_b : ∀ i, -16 ≤ r i ∧ r i < 16 := fun i =>
      let ⟨h1, h2⟩ := rootList_bounds r hr i; ⟨by omega, by omega⟩
    rw [← rootKey32_inj hr_b hv hkr]
    exact hr

/-! ## §1 Pati-Salam `A_3 x A_1_L x A_1_R` & `A_4` inside `D_5 = Storey 5` (`CRY-402`, Read AH) -/

def d5RootsList : List (Fin 8 → ℤ) :=
  (rootList (k := 8) P8).filter fun r => decide (r 5 = 0 ∧ r 6 = 0 ∧ r 7 = 0)

def a4RootsList : List (Fin 8 → ℤ) :=
  (rootList (k := 8) P8).filter fun r => decide (r 4 = 0 ∧ r 5 = 0 ∧ r 6 = 0 ∧ r 7 = 0)

def thetaD5 : Fin 8 → ℤ := ![1, 1, 2, 2, 1, 0, 0, 0]

def psA3Simple : Fin 3 → (Fin 8 → ℤ) := ![Physics.E8.Roof.node 0, Physics.E8.Roof.node 2, -thetaD5]

def psA3List : List (Fin 8 → ℤ) :=
  d5RootsList.filter fun r => decide (pair8 r (Physics.E8.Roof.node 1) = 0 ∧ pair8 r (Physics.E8.Roof.node 4) = 0)

def su3cList : List (Fin 8 → ℤ) :=
  d5RootsList.filter fun r => decide (r 1 = 0 ∧ r 3 = 0 ∧ r 4 = 0)

def su2LList : List (Fin 8 → ℤ) := [Physics.E8.Roof.node 1, -Physics.E8.Roof.node 1]

def su2RList : List (Fin 8 → ℤ) := [Physics.E8.Roof.node 4, -Physics.E8.Roof.node 4]

def d5BiFundList : List (Fin 8 → ℤ) :=
  d5RootsList.filter fun r => decide (pair8 r (Physics.E8.Roof.node 1) ≠ 0 ∧ pair8 r (Physics.E8.Roof.node 4) ≠ 0)

def a3Roots3 : List (Fin 3 → ℤ) :=
  [![1,0,0], ![0,1,0], ![0,0,1], ![1,1,0], ![0,1,1], ![1,1,1],
   ![-1,0,0], ![0,-1,0], ![0,0,-1], ![-1,-1,0], ![0,-1,-1], ![-1,-1,-1]]

lemma a3Roots3_isRoot : ∀ c ∈ a3Roots3, IsRoot (CartanMatrix.A 3) c := by
  intro c hc
  have s0 : IsRoot (CartanMatrix.A 3) (Pi.single 0 1) := IsRoot.simple 0
  have s1 : IsRoot (CartanMatrix.A 3) (Pi.single 1 1) := IsRoot.simple 1
  have s2 : IsRoot (CartanMatrix.A 3) (Pi.single 2 1) := IsRoot.simple 2
  have s01 : IsRoot (CartanMatrix.A 3) ![1, 1, 0] := by
    have h := IsRoot.refl (M := CartanMatrix.A 3) 1 s0
    have heq : refl (CartanMatrix.A 3) 1 (Pi.single 0 1) = ![1, 1, 0] := by decide
    rwa [heq] at h
  have s12 : IsRoot (CartanMatrix.A 3) ![0, 1, 1] := by
    have h := IsRoot.refl (M := CartanMatrix.A 3) 2 s1
    have heq : refl (CartanMatrix.A 3) 2 (Pi.single 1 1) = ![0, 1, 1] := by decide
    rwa [heq] at h
  have s012 : IsRoot (CartanMatrix.A 3) ![1, 1, 1] := by
    have h := IsRoot.refl (M := CartanMatrix.A 3) 2 s01
    have heq : refl (CartanMatrix.A 3) 2 ![1, 1, 0] = ![1, 1, 1] := by decide
    rwa [heq] at h
  have hd : ∀ i : Fin 3, (CartanMatrix.A 3) i i = 2 := by decide
  simp only [a3Roots3, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · convert s0 using 1; decide
  · convert s1 using 1; decide
  · convert s2 using 1; decide
  · exact s01
  · exact s12
  · exact s012
  · convert s0.neg hd using 1; decide
  · convert s1.neg hd using 1; decide
  · convert s2.neg hd using 1; decide
  · convert s01.neg hd using 1; decide
  · convert s12.neg hd using 1; decide
  · convert s012.neg hd using 1; decide

theorem mem_d5RootsList_iff (v : Fin 8 → ℤ) : v ∈ d5RootsList ↔ v ∈ Storey 5 := by
  simp only [d5RootsList, List.mem_filter, decide_eq_true_eq, ← cert8.mem_rootList]
  constructor
  · rintro ⟨hv, h5, h6, h7⟩
    refine ⟨hv, fun j hj => ?_⟩
    have hj' : 5 ≤ j.val := hj
    fin_cases j <;> simp_all
  · rintro ⟨hv, hs⟩
    exact ⟨hv, hs 5 (by decide), hs 6 (by decide), hs 7 (by decide)⟩

theorem mem_a4RootsList_iff (v : Fin 8 → ℤ) : v ∈ a4RootsList ↔ v ∈ Storey 4 := by
  simp only [a4RootsList, List.mem_filter, decide_eq_true_eq, ← cert8.mem_rootList]
  constructor
  · rintro ⟨hv, h4, h5, h6, h7⟩
    refine ⟨hv, fun j hj => ?_⟩
    have hj' : 4 ≤ j.val := hj
    fin_cases j <;> simp_all
  · rintro ⟨hv, hs⟩
    exact ⟨hv, hs 4 (by decide), hs 5 (by decide), hs 6 (by decide), hs 7 (by decide)⟩

/-- **Theorem 1 (`PatiSalamInD5`, `CRY-402`, Read AH, `shape, not a result`):**
Inside `D_5 = Storey 5` (`40` roots) alongside Georgi-Glashow `A_4 = Storey 4` (`20` roots),
`thetaD5 = (1,1,2,2,1,0,0,0)` is the unique height-`7` root of `D_5`; `{alpha_1, alpha_3, -thetaD5}`
has exact `A_3` Cartan matrix (`12` roots, Weyl-closed, containing `SU(3)_c`'s `6` roots), is mutually
orthogonal to `SU(2)_L` (`±alpha_2`, `2` roots) and `SU(2)_R` (`±alpha_5`, `2` roots), and partitions
`D_5`'s `40` roots cleanly as `12 + 2 + 2 + 24` (`(6,2,2)` bifundamentals). -/
theorem PatiSalamInD5 :
    d5RootsList.length = 40 ∧ a4RootsList.length = 20 ∧
    thetaD5 ∈ d5RootsList ∧
    (∀ i : Fin 5, pair8 thetaD5 (Physics.E8.Roof.node ⟨i.val, by omega⟩) = (![0, 0, 1, 0, 0] : Fin 5 → ℤ) i) ∧
    (∀ r ∈ d5RootsList, (∑ i : Fin 8, r i) ≤ (∑ i : Fin 8, thetaD5 i) ∧
      ((∑ i : Fin 8, r i) = (∑ i : Fin 8, thetaD5 i) ↔ r = thetaD5)) ∧
    Matrix.of (fun i j : Fin 3 => pair8 (psA3Simple i) (psA3Simple j)) = CartanMatrix.A 3 ∧
    psA3List.length = 12 ∧ su3cList.length = 6 ∧ su2LList.length = 2 ∧ su2RList.length = 2 ∧
    d5BiFundList.length = 24 ∧
    (∀ r ∈ su3cList, r ∈ psA3List) ∧
    (∀ r ∈ psA3List, ∃ c ∈ a3Roots3, r = ∑ i : Fin 3, c i • psA3Simple i) ∧
    (∀ c ∈ a3Roots3, (∑ i : Fin 3, c i • psA3Simple i) ∈ psA3List) ∧
    (∀ i : Fin 3, ∀ r ∈ psA3List, reflRoot8 (psA3Simple i) r ∈ psA3List) ∧
    (∀ a ∈ psA3List, ∀ b ∈ su2LList ++ su2RList, pair8 a b = 0) ∧
    (∀ a ∈ su2LList, ∀ b ∈ su2RList, pair8 a b = 0) ∧
    List.Perm d5RootsList (psA3List ++ su2LList ++ su2RList ++ d5BiFundList) ∧
    (∀ r ∈ d5BiFundList,
      (pair8 r (Physics.E8.Roof.node 1) = 1 ∨ pair8 r (Physics.E8.Roof.node 1) = -1) ∧
      (pair8 r (Physics.E8.Roof.node 4) = 1 ∨ pair8 r (Physics.E8.Roof.node 4) = -1)) := by
  have h1 : d5RootsList.length = 40 := by decide +kernel
  have h2 : a4RootsList.length = 20 := by decide +kernel
  have h3 : thetaD5 ∈ d5RootsList := by decide +kernel
  have h4 : ∀ i : Fin 5, pair8 thetaD5 (Physics.E8.Roof.node ⟨i.val, by omega⟩) =
      (![0, 0, 1, 0, 0] : Fin 5 → ℤ) i := by decide +kernel
  have h5 : ∀ r ∈ d5RootsList, (∑ i : Fin 8, r i) ≤ (∑ i : Fin 8, thetaD5 i) ∧
      ((∑ i : Fin 8, r i) = (∑ i : Fin 8, thetaD5 i) ↔ r = thetaD5) := by decide +kernel
  have h6 : Matrix.of (fun i j : Fin 3 => pair8 (psA3Simple i) (psA3Simple j)) =
      CartanMatrix.A 3 := by decide +kernel
  have h7 : psA3List.length = 12 := by decide +kernel
  have h8 : su3cList.length = 6 := by decide +kernel
  have h9 : su2LList.length = 2 := by decide
  have h10 : su2RList.length = 2 := by decide
  have h11 : d5BiFundList.length = 24 := by decide +kernel
  have h12 : ∀ r ∈ su3cList, r ∈ psA3List := by decide +kernel
  have h13 : ∀ r ∈ psA3List, ∃ c ∈ a3Roots3, r = ∑ i : Fin 3, c i • psA3Simple i := by
    decide +kernel
  have h14 : ∀ c ∈ a3Roots3, (∑ i : Fin 3, c i • psA3Simple i) ∈ psA3List := by decide +kernel
  have h15 : ∀ i : Fin 3, ∀ r ∈ psA3List, reflRoot8 (psA3Simple i) r ∈ psA3List := by
    decide +kernel
  have h16 : ∀ a ∈ psA3List, ∀ b ∈ su2LList ++ su2RList, pair8 a b = 0 := by decide +kernel
  have h17 : ∀ a ∈ su2LList, ∀ b ∈ su2RList, pair8 a b = 0 := by decide +kernel
  have hnd1 : d5RootsList.Nodup := (cert8.nodup_rootList).filter _
  have hnd2 : (psA3List ++ su2LList ++ su2RList ++ d5BiFundList).Nodup := by decide +kernel
  have hm1 : ∀ r ∈ d5RootsList, r ∈ psA3List ++ su2LList ++ su2RList ++ d5BiFundList := by
    decide +kernel
  have hm2 : ∀ r ∈ psA3List ++ su2LList ++ su2RList ++ d5BiFundList, r ∈ d5RootsList := by
    decide +kernel
  have hperm : List.Perm d5RootsList (psA3List ++ su2LList ++ su2RList ++ d5BiFundList) :=
    (List.perm_ext_iff_of_nodup hnd1 hnd2).2 fun r => ⟨hm1 r, hm2 r⟩
  have h24 : ∀ r ∈ d5BiFundList,
      (pair8 r (Physics.E8.Roof.node 1) = 1 ∨ pair8 r (Physics.E8.Roof.node 1) = -1) ∧
      (pair8 r (Physics.E8.Roof.node 4) = 1 ∨ pair8 r (Physics.E8.Roof.node 4) = -1) := by decide +kernel
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, hperm, h24⟩

/-! ## §2 `8D` Rational Cartan Vectors, Copy-Universal `B - L`, and Tree `3/8` (`CRY-402`, Read AH) -/

def hT3L : Fin 8 → ℚ := ![0, 1/2, 0, 0, 0, 0, 0, 0]
def hT3R : Fin 8 → ℚ := ![0, 0, 0, 0, 1/2, 0, 0, 0]
def hBL2 : Fin 8 → ℚ := ![-1/3, -1/2, -2/3, -1, -1/2, 0, 0, 0]
def hY   : Fin 8 → ℚ := hT3R + hBL2
def hQ   : Fin 8 → ℚ := hT3L + hY
def hX   : Fin 8 → ℚ := ![1/2, 3/4, 1, 3/2, 5/4, 0, 0, 0]
def hT3c : Fin 8 → ℚ := ![1/2, 0, 0, 0, 0, 0, 0, 0]
def hH8c : Fin 8 → ℚ := ![1, 0, 2, 0, 0, 0, 0, 0]

def twoT3R (v : Fin 8 → ℤ) : ℤ := 2 * v 4 - v 3 - v 5
def fourX  (v : Fin 8 → ℤ) : ℤ := 4 * v 4 - 5 * v 5
def twoT3c (v : Fin 8 → ℤ) : ℤ := c1 v
def h8cZ   (v : Fin 8 → ℤ) : ℤ := c1 v + 2 * c2 v

theorem E8_mulVec_cartanVecs :
    E8lit.map (Int.cast : ℤ → ℚ) *ᵥ hT3L = ![0, 1, 0, -1/2, 0, 0, 0, 0] ∧
    E8lit.map (Int.cast : ℤ → ℚ) *ᵥ hT3R = ![0, 0, 0, -1/2, 1, -1/2, 0, 0] ∧
    E8lit.map (Int.cast : ℤ → ℚ) *ᵥ hBL2 = ![0, 0, 0, -1/3, 0, 1/2, 0, 0] ∧
    E8lit.map (Int.cast : ℤ → ℚ) *ᵥ hY   = ![0, 0, 0, -5/6, 1, 0, 0, 0] ∧
    E8lit.map (Int.cast : ℤ → ℚ) *ᵥ hQ   = ![0, 1, 0, -4/3, 1, 0, 0, 0] ∧
    E8lit.map (Int.cast : ℤ → ℚ) *ᵥ hX   = ![0, 0, 0, 0, 1, -5/4, 0, 0] ∧
    E8lit.map (Int.cast : ℤ → ℚ) *ᵥ hT3c = ![1, 0, -1/2, 0, 0, 0, 0, 0] ∧
    E8lit.map (Int.cast : ℤ → ℚ) *ᵥ hH8c = ![0, 0, 3, -2, 0, 0, 0, 0] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (ext i; fin_cases i <;>
      simp [hT3L, hT3R, hBL2, hY, hQ, hX, hT3c, hH8c, E8lit, Matrix.mulVec, dotProduct,
        Fin.sum_univ_eight] <;> norm_num)

theorem pairQ_charges_eq (v : Fin 8 → ℤ) :
    pairQ hT3L (intToRat8 v) = (twoT3 v : ℚ) / 2 ∧
    pairQ hT3R (intToRat8 v) = (twoT3R v : ℚ) / 2 ∧
    2 * pairQ hBL2 (intToRat8 v) = (hml3 v : ℚ) / 3 ∧
    pairQ hY   (intToRat8 v) = (sixY v : ℚ) / 6 ∧
    pairQ hQ   (intToRat8 v) = (threeQ v : ℚ) / 3 ∧
    pairQ hX   (intToRat8 v) = (fourX v : ℚ) / 4 ∧
    pairQ hT3c (intToRat8 v) = (c1 v : ℚ) / 2 ∧
    pairQ hH8c (intToRat8 v) = (h8cZ v : ℚ) := by
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8⟩ := E8_mulVec_cartanVecs
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [pairQ_mulVec_const hT3L _ m1]; simp [Fin.sum_univ_eight, twoT3]; ring
  · rw [pairQ_mulVec_const hT3R _ m2]; simp [Fin.sum_univ_eight, twoT3R]; ring
  · rw [pairQ_mulVec_const hBL2 _ m3]; simp [Fin.sum_univ_eight, hml3]; ring
  · rw [pairQ_mulVec_const hY   _ m4]; simp [Fin.sum_univ_eight, sixY]; ring
  · rw [pairQ_mulVec_const hQ   _ m5]; simp [Fin.sum_univ_eight, threeQ]; ring
  · rw [pairQ_mulVec_const hX   _ m6]; simp [Fin.sum_univ_eight, fourX]; ring
  · rw [pairQ_mulVec_const hT3c _ m7]
    simp [Fin.sum_univ_eight, c1, wC1, pair8, E8lit, Matrix.mulVec, dotProduct]; ring
  · rw [pairQ_mulVec_const hH8c _ m8]
    simp [Fin.sum_univ_eight, h8cZ, c1, c2, wC1, wC2, pair8, E8lit, Matrix.mulVec, dotProduct]; ring

def copyAt : Fin 4 → List (Fin 8 → ℤ)
  | 0 => copy1
  | 1 => copy2
  | 2 => copy3
  | 3 => copy4

def sumSqQ (L : List (Fin 8 → ℤ)) (h : Fin 8 → ℚ) : ℚ :=
  (L.map fun r => (pairQ h (intToRat8 r)) ^ 2).sum

lemma sumSqQ_eq_div (L : List (Fin 8 → ℤ)) (h : Fin 8 → ℚ) (fZ : (Fin 8 → ℤ) → ℤ) (d : ℚ)
    (_hd : d ≠ 0) (hf : ∀ r, pairQ h (intToRat8 r) = (fZ r : ℚ) / d) :
    sumSqQ L h = ((L.map fun r => fZ r ^ 2).sum : ℤ) / d ^ 2 := by
  unfold sumSqQ
  induction L with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih, hf x, div_pow, Int.cast_add, Int.cast_pow]
      ring

/-- **Theorem 2 (`CopyUniversalBMinusLAndTreeRatio`, `CRY-402`, Read AH, `shape, not a result`):**
Exact `8D` rational Cartan geometry (`<T3L, Y> = <T3L, T3R> = <T3R, (B-L)/2> = 0`, `<Y, Y>/<T3L, T3L> = 5/3`,
`<T3L, T3L>/<Q, Q> = 3/8`, `<hX, hX> = 5/4`), copy-universal `B - L = 2*pairQ hBL2 v` (`{-1:2, -1/3:6, 1/3:6, 1:2}`)
across all `4` copies `C_1..C_4` (the `4X` copy distribution is not proved in this theorem), and exact
`Tr(T3L^2)/Tr(Q^2) = 3/8` and `Tr(Y^2)/Tr(T3L^2) = 5/3` over `C_1..C_4`, `D_5`, and `E_8`. -/
theorem CopyUniversalBMinusLAndTreeRatio :
    pairQ hT3L hY = 0 ∧ pairQ hT3L hT3R = 0 ∧ pairQ hT3L hBL2 = 0 ∧ pairQ hT3R hBL2 = 0 ∧
    pairQ hT3L hT3L = 1 / 2 ∧ pairQ hT3R hT3R = 1 / 2 ∧ pairQ hBL2 hBL2 = 1 / 3 ∧
    pairQ hY hY = 5 / 6 ∧ pairQ hQ hQ = 4 / 3 ∧ pairQ hX hX = 5 / 4 ∧
    pairQ hY hY / pairQ hT3L hT3L = 5 / 3 ∧
    pairQ hT3L hT3L / pairQ hQ hQ = 3 / 8 ∧
    (∀ i : Fin 4,
      ((copyAt i).filter fun r => decide (2 * pairQ hBL2 (intToRat8 r) = -1)).length = 2 ∧
      ((copyAt i).filter fun r => decide (2 * pairQ hBL2 (intToRat8 r) = -1 / 3)).length = 6 ∧
      ((copyAt i).filter fun r => decide (2 * pairQ hBL2 (intToRat8 r) = 1 / 3)).length = 6 ∧
      ((copyAt i).filter fun r => decide (2 * pairQ hBL2 (intToRat8 r) = 1)).length = 2) ∧
    (∀ i : Fin 4,
      sumSqQ (copyAt i) hT3L = 2 ∧ sumSqQ (copyAt i) hY = 10 / 3 ∧ sumSqQ (copyAt i) hQ = 16 / 3 ∧
      sumSqQ (copyAt i) hT3L / sumSqQ (copyAt i) hQ = 3 / 8 ∧
      sumSqQ (copyAt i) hY / sumSqQ (copyAt i) hT3L = 5 / 3) ∧
    (sumSqQ d5RootsList hT3L = 8 ∧ sumSqQ d5RootsList hY = 40 / 3 ∧ sumSqQ d5RootsList hQ = 64 / 3 ∧
      sumSqQ d5RootsList hT3L / sumSqQ d5RootsList hQ = 3 / 8 ∧
      sumSqQ d5RootsList hY / sumSqQ d5RootsList hT3L = 5 / 3) ∧
    (sumSqQ (rootList (k := 8) P8) hT3L = 30 ∧ sumSqQ (rootList (k := 8) P8) hY = 50 ∧
      sumSqQ (rootList (k := 8) P8) hQ = 80 ∧
      sumSqQ (rootList (k := 8) P8) hT3L / sumSqQ (rootList (k := 8) P8) hQ = 3 / 8 ∧
      sumSqQ (rootList (k := 8) P8) hY / sumSqQ (rootList (k := 8) P8) hT3L = 5 / 3) := by
  have horth : pairQ hT3L hY = 0 ∧ pairQ hT3L hT3R = 0 ∧ pairQ hT3L hBL2 = 0 ∧ pairQ hT3R hBL2 = 0 ∧
      pairQ hT3L hT3L = 1 / 2 ∧ pairQ hT3R hT3R = 1 / 2 ∧ pairQ hBL2 hBL2 = 1 / 3 ∧
      pairQ hY hY = 5 / 6 ∧ pairQ hQ hQ = 4 / 3 ∧ pairQ hX hX = 5 / 4 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (simp [pairQ, hT3L, hT3R, hBL2, hY, hQ, hX, E8lit, Matrix.mulVec, dotProduct,
        Fin.sum_univ_eight]; try norm_num)
  have hrat1 : pairQ hY hY / pairQ hT3L hT3L = 5 / 3 := by rw [horth.2.2.2.2.2.2.2.1, horth.2.2.2.2.1]; norm_num
  have hrat2 : pairQ hT3L hT3L / pairQ hQ hQ = 3 / 8 := by rw [horth.2.2.2.2.1, horth.2.2.2.2.2.2.2.2.1]; norm_num
  have hbl_int : ∀ i : Fin 4,
      ((copyAt i).filter fun r => decide (hml3 r = -3)).length = 2 ∧
      ((copyAt i).filter fun r => decide (hml3 r = -1)).length = 6 ∧
      ((copyAt i).filter fun r => decide (hml3 r = 1)).length = 6 ∧
      ((copyAt i).filter fun r => decide (hml3 r = 3)).length = 2 := by
    intro i; fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  have hbl_q : ∀ i : Fin 4,
      ((copyAt i).filter fun r => decide (2 * pairQ hBL2 (intToRat8 r) = -1)).length = 2 ∧
      ((copyAt i).filter fun r => decide (2 * pairQ hBL2 (intToRat8 r) = -1 / 3)).length = 6 ∧
      ((copyAt i).filter fun r => decide (2 * pairQ hBL2 (intToRat8 r) = 1 / 3)).length = 6 ∧
      ((copyAt i).filter fun r => decide (2 * pairQ hBL2 (intToRat8 r) = 1)).length = 2 := by
    intro i
    have hcongr : ∀ (q : ℚ) (k : ℤ), q = (k : ℚ) / 3 →
        ((copyAt i).filter fun r => decide (2 * pairQ hBL2 (intToRat8 r) = q)) =
        ((copyAt i).filter fun r => decide (hml3 r = k)) := by
      intro q k hq
      refine congrArg (fun p => (copyAt i).filter p) (funext fun r => ?_)
      rw [(pairQ_charges_eq r).2.2.1, hq]
      apply decide_eq_decide.2
      exact ⟨fun h => Int.cast_injective (α := ℚ) (by linarith), fun h => by rw [h]⟩
    have hb := hbl_int i
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hcongr (-1) (-3) (by norm_num)]; exact hb.1
    · rw [hcongr (-1 / 3) (-1) (by norm_num)]; exact hb.2.1
    · rw [hcongr (1 / 3) 1 (by norm_num)]; exact hb.2.2.1
    · rw [hcongr 1 3 (by norm_num)]; exact hb.2.2.2
  have hsum_c : ∀ i : Fin 4,
      ((copyAt i).map fun r => twoT3 r ^ 2).sum = 8 ∧
      ((copyAt i).map fun r => sixY r ^ 2).sum = 120 ∧
      ((copyAt i).map fun r => threeQ r ^ 2).sum = 48 := by
    intro i; fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  have hsum_d5 :
      (d5RootsList.map fun r => twoT3 r ^ 2).sum = 32 ∧
      (d5RootsList.map fun r => sixY r ^ 2).sum = 480 ∧
      (d5RootsList.map fun r => threeQ r ^ 2).sum = 192 := by
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  have hsum_e8 :
      ((rootList (k := 8) P8).map fun r => twoT3 r ^ 2).sum = 120 ∧
      ((rootList (k := 8) P8).map fun r => sixY r ^ 2).sum = 1800 ∧
      ((rootList (k := 8) P8).map fun r => threeQ r ^ 2).sum = 720 := by
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  have htr_c : ∀ i : Fin 4,
      sumSqQ (copyAt i) hT3L = 2 ∧ sumSqQ (copyAt i) hY = 10 / 3 ∧ sumSqQ (copyAt i) hQ = 16 / 3 ∧
      sumSqQ (copyAt i) hT3L / sumSqQ (copyAt i) hQ = 3 / 8 ∧
      sumSqQ (copyAt i) hY / sumSqQ (copyAt i) hT3L = 5 / 3 := by
    intro i
    have ht : sumSqQ (copyAt i) hT3L = 2 := by
      rw [sumSqQ_eq_div _ hT3L twoT3 2 (by norm_num) (fun r => (pairQ_charges_eq r).1), (hsum_c i).1]; norm_num
    have hy : sumSqQ (copyAt i) hY = 10 / 3 := by
      rw [sumSqQ_eq_div _ hY sixY 6 (by norm_num) (fun r => (pairQ_charges_eq r).2.2.2.1), (hsum_c i).2.1]; norm_num
    have hq : sumSqQ (copyAt i) hQ = 16 / 3 := by
      rw [sumSqQ_eq_div _ hQ threeQ 3 (by norm_num) (fun r => (pairQ_charges_eq r).2.2.2.2.1), (hsum_c i).2.2]; norm_num
    exact ⟨ht, hy, hq, by rw [ht, hq]; norm_num, by rw [hy, ht]; norm_num⟩
  have htr_d5 : sumSqQ d5RootsList hT3L = 8 ∧ sumSqQ d5RootsList hY = 40 / 3 ∧
      sumSqQ d5RootsList hQ = 64 / 3 ∧
      sumSqQ d5RootsList hT3L / sumSqQ d5RootsList hQ = 3 / 8 ∧
      sumSqQ d5RootsList hY / sumSqQ d5RootsList hT3L = 5 / 3 := by
    have ht : sumSqQ d5RootsList hT3L = 8 := by
      rw [sumSqQ_eq_div _ hT3L twoT3 2 (by norm_num) (fun r => (pairQ_charges_eq r).1), hsum_d5.1]; norm_num
    have hy : sumSqQ d5RootsList hY = 40 / 3 := by
      rw [sumSqQ_eq_div _ hY sixY 6 (by norm_num) (fun r => (pairQ_charges_eq r).2.2.2.1), hsum_d5.2.1]; norm_num
    have hq : sumSqQ d5RootsList hQ = 64 / 3 := by
      rw [sumSqQ_eq_div _ hQ threeQ 3 (by norm_num) (fun r => (pairQ_charges_eq r).2.2.2.2.1), hsum_d5.2.2]; norm_num
    exact ⟨ht, hy, hq, by rw [ht, hq]; norm_num, by rw [hy, ht]; norm_num⟩
  have htr_e8 : sumSqQ (rootList (k := 8) P8) hT3L = 30 ∧ sumSqQ (rootList (k := 8) P8) hY = 50 ∧
      sumSqQ (rootList (k := 8) P8) hQ = 80 ∧
      sumSqQ (rootList (k := 8) P8) hT3L / sumSqQ (rootList (k := 8) P8) hQ = 3 / 8 ∧
      sumSqQ (rootList (k := 8) P8) hY / sumSqQ (rootList (k := 8) P8) hT3L = 5 / 3 := by
    have ht : sumSqQ (rootList (k := 8) P8) hT3L = 30 := by
      rw [sumSqQ_eq_div _ hT3L twoT3 2 (by norm_num) (fun r => (pairQ_charges_eq r).1), hsum_e8.1]; norm_num
    have hy : sumSqQ (rootList (k := 8) P8) hY = 50 := by
      rw [sumSqQ_eq_div _ hY sixY 6 (by norm_num) (fun r => (pairQ_charges_eq r).2.2.2.1), hsum_e8.2.1]; norm_num
    have hq : sumSqQ (rootList (k := 8) P8) hQ = 80 := by
      rw [sumSqQ_eq_div _ hQ threeQ 3 (by norm_num) (fun r => (pairQ_charges_eq r).2.2.2.2.1), hsum_e8.2.2]; norm_num
    exact ⟨ht, hy, hq, by rw [ht, hq]; norm_num, by rw [hy, ht]; norm_num⟩
  exact ⟨horth.1, horth.2.1, horth.2.2.1, horth.2.2.2.1, horth.2.2.2.2.1, horth.2.2.2.2.2.1,
    horth.2.2.2.2.2.2.1, horth.2.2.2.2.2.2.2.1, horth.2.2.2.2.2.2.2.2.1, horth.2.2.2.2.2.2.2.2.2,
    hrat1, hrat2, hbl_q, htr_c, htr_d5, htr_e8⟩

/-! ## §3 `16` vs `15` SM and `D_5 / PS` Anomaly Traces (`CRY-402`, Read AH) -/

def qT3L (r : Fin 8 → ℤ) : ℚ := pairQ hT3L (intToRat8 r)
def qT3R (r : Fin 8 → ℤ) : ℚ := pairQ hT3R (intToRat8 r)
def qBL  (r : Fin 8 → ℤ) : ℚ := 2 * pairQ hBL2 (intToRat8 r)
def qY   (r : Fin 8 → ℤ) : ℚ := pairQ hY (intToRat8 r)
def qT3c (r : Fin 8 → ℤ) : ℚ := pairQ hT3c (intToRat8 r)
def qH8c (r : Fin 8 → ℤ) : ℚ := pairQ hH8c (intToRat8 r)
def qWc2 (r : Fin 8 → ℤ) : ℚ := (c2Col r : ℚ) / 3

/-- Tuple of all `14` SM anomaly traces (covering all `6` independent SM anomaly conditions). -/
def smTracesQ (L : List (Fin 8 → ℤ)) : List ℚ :=
  [ (L.map qY).sum,
    (L.map fun r => qY r ^ 3).sum,
    (L.map fun r => qT3L r ^ 2 * qY r).sum,
    (L.map fun r => qWc2 r * qY r).sum,
    (L.map fun r => qT3c r ^ 2 * qY r).sum,
    (L.map fun r => qH8c r ^ 2 * qY r).sum,
    (L.map qT3L).sum,
    (L.map fun r => qT3L r ^ 3).sum,
    (L.map qT3c).sum,
    (L.map qH8c).sum,
    (L.map fun r => qT3c r ^ 3).sum,
    (L.map fun r => qT3c r ^ 2 * qH8c r).sum,
    (L.map fun r => qT3c r * qH8c r ^ 2).sum,
    (L.map fun r => qH8c r ^ 3).sum ]

/-- Integer-scaled `14` SM anomaly traces (`smTracesZ` maps to `smTracesQ` via explicit powers). -/
def smTracesZ (L : List (Fin 8 → ℤ)) : List ℤ :=
  [ (L.map sixY).sum,
    (L.map fun r => sixY r ^ 3).sum,
    (L.map fun r => twoT3 r ^ 2 * sixY r).sum,
    (L.map fun r => c2Col r * sixY r).sum,
    (L.map fun r => c1 r ^ 2 * sixY r).sum,
    (L.map fun r => h8cZ r ^ 2 * sixY r).sum,
    (L.map twoT3).sum,
    (L.map fun r => twoT3 r ^ 3).sum,
    (L.map c1).sum,
    (L.map h8cZ).sum,
    (L.map fun r => c1 r ^ 3).sum,
    (L.map fun r => c1 r ^ 2 * h8cZ r).sum,
    (L.map fun r => c1 r * h8cZ r ^ 2).sum,
    (L.map fun r => h8cZ r ^ 3).sum ]

/-- Tuple of all `10` `D_5 / PS` anomaly traces:
`(Tr BL, Tr BL^3, Tr T3R, Tr T3R^3, Tr T3R^2 BL, Tr BL^2 T3R, Tr T3L^2 BL, Tr wc2 BL, Tr T3c^2 BL, Tr H8c^2 BL)`. -/
def psTracesQ (L : List (Fin 8 → ℤ)) : List ℚ :=
  [ (L.map qBL).sum,
    (L.map fun r => qBL r ^ 3).sum,
    (L.map qT3R).sum,
    (L.map fun r => qT3R r ^ 3).sum,
    (L.map fun r => qT3R r ^ 2 * qBL r).sum,
    (L.map fun r => qBL r ^ 2 * qT3R r).sum,
    (L.map fun r => qT3L r ^ 2 * qBL r).sum,
    (L.map fun r => qWc2 r * qBL r).sum,
    (L.map fun r => qT3c r ^ 2 * qBL r).sum,
    (L.map fun r => qH8c r ^ 2 * qBL r).sum ]

def psTracesZ (L : List (Fin 8 → ℤ)) : List ℤ :=
  [ (L.map hml3).sum,
    (L.map fun r => hml3 r ^ 3).sum,
    (L.map twoT3R).sum,
    (L.map fun r => twoT3R r ^ 3).sum,
    (L.map fun r => twoT3R r ^ 2 * hml3 r).sum,
    (L.map fun r => hml3 r ^ 2 * twoT3R r).sum,
    (L.map fun r => twoT3 r ^ 2 * hml3 r).sum,
    (L.map fun r => c2Col r * hml3 r).sum,
    (L.map fun r => c1 r ^ 2 * hml3 r).sum,
    (L.map fun r => h8cZ r ^ 2 * hml3 r).sum ]

def copy15 : List (Fin 8 → ℤ) := copy1.filter fun r => decide (r ≠ Physics.E8.Roof.node 5)

private lemma sum_map_rat_div (L : List (Fin 8 → ℤ)) (fQ : (Fin 8 → ℤ) → ℚ) (fZ : (Fin 8 → ℤ) → ℤ)
    (d : ℚ) (_hd : d ≠ 0) (hf : ∀ r, fQ r = (fZ r : ℚ) / d) :
    (L.map fQ).sum = ((L.map fZ).sum : ℚ) / d := by
  induction L with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih, hf x, Int.cast_add]; ring

private def scaleDiv : List ℤ → List ℚ → List ℚ
  | z :: zs, d :: ds => ((z : ℚ) / d) :: scaleDiv zs ds
  | _, _ => []

private lemma smTracesQ_eq_scaled (L : List (Fin 8 → ℤ)) :
    smTracesQ L = scaleDiv (smTracesZ L)
      [6, 216, 24, 18, 24, 6, 2, 8, 2, 1, 8, 4, 2, 1] := by
  have h := pairQ_charges_eq
  unfold smTracesQ smTracesZ
  simp only [scaleDiv, List.cons.injEq, and_true]
  refine ⟨sum_map_rat_div L qY sixY 6 (by norm_num) (fun r => (h r).2.2.2.1),
    sum_map_rat_div L _ _ 216 (by norm_num) (fun r => by simp only [qY, (h r).2.2.2.1]; push_cast; ring),
    sum_map_rat_div L _ _ 24 (by norm_num) (fun r => by simp only [qT3L, qY, (h r).1, (h r).2.2.2.1]; push_cast; ring),
    sum_map_rat_div L _ _ 18 (by norm_num) (fun r => by simp only [qWc2, qY, (h r).2.2.2.1]; push_cast; ring),
    sum_map_rat_div L _ _ 24 (by norm_num) (fun r => by simp only [qT3c, qY, (h r).2.2.2.2.2.2.1, (h r).2.2.2.1]; push_cast; ring),
    sum_map_rat_div L _ _ 6 (by norm_num) (fun r => by simp only [qH8c, qY, (h r).2.2.2.2.2.2.2, (h r).2.2.2.1]; push_cast; ring),
    sum_map_rat_div L qT3L twoT3 2 (by norm_num) (fun r => (h r).1),
    sum_map_rat_div L _ _ 8 (by norm_num) (fun r => by simp only [qT3L, (h r).1]; push_cast; ring),
    sum_map_rat_div L qT3c c1 2 (by norm_num) (fun r => (h r).2.2.2.2.2.2.1),
    sum_map_rat_div L qH8c h8cZ 1 (by norm_num) (fun r => by simp only [qH8c, (h r).2.2.2.2.2.2.2]; ring),
    sum_map_rat_div L _ _ 8 (by norm_num) (fun r => by simp only [qT3c, (h r).2.2.2.2.2.2.1]; push_cast; ring),
    sum_map_rat_div L _ _ 4 (by norm_num) (fun r => by simp only [qT3c, qH8c, (h r).2.2.2.2.2.2.1, (h r).2.2.2.2.2.2.2]; push_cast; ring),
    sum_map_rat_div L _ _ 2 (by norm_num) (fun r => by simp only [qT3c, qH8c, (h r).2.2.2.2.2.2.1, (h r).2.2.2.2.2.2.2]; push_cast; ring),
    sum_map_rat_div L _ _ 1 (by norm_num) (fun r => by simp only [qH8c, (h r).2.2.2.2.2.2.2]; push_cast; ring)⟩

private lemma psTracesQ_eq_scaled (L : List (Fin 8 → ℤ)) :
    psTracesQ L = scaleDiv (psTracesZ L)
      [3, 27, 2, 8, 12, 18, 12, 9, 12, 3] := by
  have h := pairQ_charges_eq
  unfold psTracesQ psTracesZ
  simp only [scaleDiv, List.cons.injEq, and_true]
  refine ⟨sum_map_rat_div L qBL hml3 3 (by norm_num) (fun r => (h r).2.2.1),
    sum_map_rat_div L _ _ 27 (by norm_num) (fun r => by simp only [qBL, (h r).2.2.1]; push_cast; ring),
    sum_map_rat_div L qT3R twoT3R 2 (by norm_num) (fun r => (h r).2.1),
    sum_map_rat_div L _ _ 8 (by norm_num) (fun r => by simp only [qT3R, (h r).2.1]; push_cast; ring),
    sum_map_rat_div L _ _ 12 (by norm_num) (fun r => by simp only [qT3R, qBL, (h r).2.1, (h r).2.2.1]; push_cast; ring),
    sum_map_rat_div L _ _ 18 (by norm_num) (fun r => by simp only [qT3R, qBL, (h r).2.1, (h r).2.2.1]; push_cast; ring),
    sum_map_rat_div L _ _ 12 (by norm_num) (fun r => by simp only [qT3L, qBL, (h r).1, (h r).2.2.1]; push_cast; ring),
    sum_map_rat_div L _ _ 9 (by norm_num) (fun r => by simp only [qWc2, qBL, (h r).2.2.1]; push_cast; ring),
    sum_map_rat_div L _ _ 12 (by norm_num) (fun r => by simp only [qT3c, qBL, (h r).2.2.2.2.2.2.1, (h r).2.2.1]; push_cast; ring),
    sum_map_rat_div L _ _ 3 (by norm_num) (fun r => by simp only [qH8c, qBL, (h r).2.2.2.2.2.2.2, (h r).2.2.1]; push_cast; ring)⟩

/-- **Theorem 3 (`SixteenVsFifteenAnomalies`, `CRY-402`, Read AH, `shape, not a result`):**
Across ALL `4` `16`-root copies `copy1..copy4`, every one of the `14` SM traces AND `10` `D_5/PS` traces
vanishes identically; removing `nu_R^c = alpha_6 = Roof.node 5` (`15` roots) preserves all `14` SM traces
at `0`, while breaking `B - L` and `T_{3R}` (`Tr(B-L) = -1, Tr((B-L)^3) = -1, Tr(T3R) = 1/2,
Tr(T3R^3) = 1/8, Tr(T3R^2 (B-L)) = -1/4, Tr((B-L)^2 T3R) = 1/2`). -/
theorem SixteenVsFifteenAnomalies :
    Physics.E8.Roof.node 5 ∈ copy1 ∧ copy15.length = 15 ∧
    (∀ i : Fin 4, smTracesQ (copyAt i) = List.replicate 14 0 ∧
                  psTracesQ (copyAt i) = List.replicate 10 0) ∧
    smTracesQ copy15 = List.replicate 14 0 ∧
    psTracesQ copy15 = [-1, -1, 1/2, 1/8, -1/4, 1/2, 0, 0, 0, 0] := by
  have hmem : Physics.E8.Roof.node 5 ∈ copy1 := by decide +kernel
  have hlen : copy15.length = 15 := by decide +kernel
  have hsm_c : ∀ i : Fin 4, smTracesZ (copyAt i) = List.replicate 14 0 := by
    intro i; fin_cases i <;> decide +kernel
  have hps_c : ∀ i : Fin 4, psTracesZ (copyAt i) = List.replicate 10 0 := by
    intro i; fin_cases i <;> decide +kernel
  have hsm_15 : smTracesZ copy15 = List.replicate 14 0 := by decide +kernel
  have hps_15 : psTracesZ copy15 = [-3, -27, 1, 1, -3, 9, 0, 0, 0, 0] := by decide +kernel
  refine ⟨hmem, hlen, fun i => ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [smTracesQ_eq_scaled, hsm_c i]
    simp only [List.replicate_succ, List.replicate_zero, scaleDiv]; norm_num
  · rw [psTracesQ_eq_scaled, hps_c i]
    simp only [List.replicate_succ, List.replicate_zero, scaleDiv]; norm_num
  · rw [smTracesQ_eq_scaled, hsm_15]
    simp only [List.replicate_succ, List.replicate_zero, scaleDiv]; norm_num
  · rw [psTracesQ_eq_scaled, hps_15]
    simp only [scaleDiv]; norm_num

/-! ## §4 Universal Zero-Sum Chiral Mirror Obstruction (`CRY-403`, Read AI) -/

def a3Weight (v : Fin 8 → ℤ) : Fin 3 → ℤ :=
  ![pair8 v (Physics.E8.Roof.node 6), pair8 v (Physics.E8.Roof.node 7), pair8 v Physics.E8.Roof.closing]

private lemma list_sum_pos {R : Type*} [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R] :
    ∀ l : List R, l ≠ [] → (∀ x ∈ l, 0 < x) → 0 < l.sum
  | [], hne, _ => (hne rfl).elim
  | [x], _, hx => by simpa using hx x (by simp)
  | x :: y :: xs, _, hx => by
      simp only [List.sum_cons]
      have hx1 : 0 < x := hx x (by simp)
      have hx2 : 0 < (y :: xs).sum := list_sum_pos (y :: xs) (by simp) (fun z hz => hx z (by simp [hz]))
      exact add_pos hx1 hx2

private lemma exists_pos_of_sum_pos {R : Type*} [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R] :
    ∀ l : List R, 0 < l.sum → ∃ x ∈ l, 0 < x
  | [], h => by simp at h
  | x :: xs, h => by
      by_cases hx : 0 < x
      · exact ⟨x, by simp, hx⟩
      · have hle : x ≤ 0 := not_lt.mp hx
        simp only [List.sum_cons] at h
        have hxs : 0 < xs.sum := by
          by_contra hns
          have hns' : xs.sum ≤ 0 := not_lt.mp hns
          exact (not_lt_of_ge (add_nonpos hle hns')) h
        obtain ⟨y, hy, hyp⟩ := exists_pos_of_sum_pos xs hxs
        exact ⟨y, by simp [hy], hyp⟩

private lemma map_add_hom_sum {R α : Type*} [AddCommGroup R] [AddCommMonoid α]
    (phi : α →+ R) : ∀ l : List α, phi l.sum = (l.map phi).sum
  | [] => phi.map_zero
  | x :: xs => by simp only [List.sum_cons, List.map_cons, phi.map_add, map_add_hom_sum phi xs]

private lemma sum_map_neg_hom {R : Type*} [AddCommGroup R] (phi : (Fin 8 → ℤ) →+ R) :
    ∀ L : List (Fin 8 → ℤ), ((L.map Neg.neg).map phi).sum = -((L.map phi).sum)
  | [] => by simp
  | x :: xs => by
      simp only [List.map_cons, List.sum_cons, sum_map_neg_hom phi xs, phi.map_neg]
      abel

/-- **Theorem 4 (`E8_ZeroSum_Chiral_Mirror_Obstruction`, `CRY-403`, Read AI, `shape, not a result`):**
The `64` root vectors of `(16, 4)` (`matter64`) sum identically to `(0,0,0,0,0,0,0,0)` in `ℤ^8`
(and the `4` `A_3` weights sum to `(0,0,0)`). Consequently, for ANY additive functional `phi : (Fin 8 → ℤ) →+ R`
(ZERO `D_5`-invariance assumption needed!) over any linearly ordered commutative additive group `R`
(in particular `ℤ`, `ℚ`, and `ℝ`), positivity on any `3` distinct copies forces at least one root of
the `4`th mirror copy `-C_d` into the `phi > 0` sector. -/
theorem E8_ZeroSum_Chiral_Mirror_Obstruction :
    matter64.sum = (0 : Fin 8 → ℤ) ∧
    (copy1.sum + copy2.sum + copy3.sum + copy4.sum = (0 : Fin 8 → ℤ)) ∧
    ((∀ r ∈ copy1, a3Weight r = ![-1, 0, 0]) ∧
     (∀ r ∈ copy2, a3Weight r = ![1, -1, 0]) ∧
     (∀ r ∈ copy3, a3Weight r = ![0, 1, -1]) ∧
     (∀ r ∈ copy4, a3Weight r = ![0, 0, 1]) ∧
     ((![-1, 0, 0] : Fin 3 → ℤ) + ![1, -1, 0] + ![0, 1, -1] + ![0, 0, 1] = 0)) ∧
    (∀ {R : Type*} [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]
      (phi : (Fin 8 → ℤ) →+ R) (a b c d : Fin 4),
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      (∀ r ∈ copyAt a ++ copyAt b ++ copyAt c, 0 < phi r) →
      ∃ m ∈ (copyAt d).map Neg.neg, 0 < phi m) := by
  have hm64 : matter64.sum = (0 : Fin 8 → ℤ) := by decide +kernel
  have hsum4 : copy1.sum + copy2.sum + copy3.sum + copy4.sum = (0 : Fin 8 → ℤ) := by decide +kernel
  have ha3 : (∀ r ∈ copy1, a3Weight r = ![-1, 0, 0]) ∧
      (∀ r ∈ copy2, a3Weight r = ![1, -1, 0]) ∧
      (∀ r ∈ copy3, a3Weight r = ![0, 1, -1]) ∧
      (∀ r ∈ copy4, a3Weight r = ![0, 0, 1]) ∧
      ((![-1, 0, 0] : Fin 3 → ℤ) + ![1, -1, 0] + ![0, 1, -1] + ![0, 0, 1] = 0) := by
    refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide⟩
  refine ⟨hm64, hsum4, ha3, ?_⟩
  intro R _ _ _ phi a b c d hab hac had hbc hbd hcd hpos
  have hne : ∀ k : Fin 4, copyAt k ≠ [] := fun k => by fin_cases k <;> decide +kernel
  have ha_pos : 0 < ((copyAt a).map phi).sum :=
    list_sum_pos _ (by simp [hne a]) fun y hy => by
      rcases List.mem_map.1 hy with ⟨r, hr, rfl⟩
      exact hpos r (by simp [hr])
  have hb_pos : 0 < ((copyAt b).map phi).sum :=
    list_sum_pos _ (by simp [hne b]) fun y hy => by
      rcases List.mem_map.1 hy with ⟨r, hr, rfl⟩
      exact hpos r (by simp [hr])
  have hc_pos : 0 < ((copyAt c).map phi).sum :=
    list_sum_pos _ (by simp [hne c]) fun y hy => by
      rcases List.mem_map.1 hy with ⟨r, hr, rfl⟩
      exact hpos r (by simp [hr])
  have hc1 : copy1.sum = ![8, 12, 16, 24, 20, 16, 0, 0] := by decide +kernel
  have hc2 : copy2.sum = ![8, 12, 16, 24, 20, 16, 16, 0] := by decide +kernel
  have hc3 : copy3.sum = ![8, 12, 16, 24, 20, 16, 16, 16] := by decide +kernel
  have hc4 : copy4.sum = ![-24, -36, -48, -72, -60, -48, -32, -16] := by decide +kernel
  have hsum_all : (Finset.univ : Finset (Fin 4)).sum (fun i => (copyAt i).sum) = 0 := by
    rw [Fin.sum_univ_four]; simp only [copyAt, hc1, hc2, hc3, hc4]; decide
  have hfin : ({a, b, c, d} : Finset (Fin 4)) = Finset.univ := by
    apply Finset.eq_univ_of_card
    simp [Finset.card_insert_of_notMem, hab, hac, had, hbc, hbd, hcd]
  have hsum_perm : (copyAt a).sum + (copyAt b).sum + (copyAt c).sum + (copyAt d).sum = 0 := by
    rw [← hsum_all, ← hfin]
    simp [Finset.sum_insert, hab, hac, had, hbc, hbd, hcd, add_assoc]
  have hphi0 : ((copyAt a).map phi).sum + ((copyAt b).map phi).sum +
      ((copyAt c).map phi).sum + ((copyAt d).map phi).sum = 0 := by
    rw [← map_add_hom_sum phi, ← map_add_hom_sum phi, ← map_add_hom_sum phi, ← map_add_hom_sum phi,
      ← phi.map_add, ← phi.map_add, ← phi.map_add, hsum_perm, phi.map_zero]
  have hneg_pos : 0 < -((copyAt d).map phi).sum := by
    have hneg_eq : -((copyAt d).map phi).sum =
        ((copyAt a).map phi).sum + ((copyAt b).map phi).sum + ((copyAt c).map phi).sum := by
      have h1 := eq_neg_of_add_eq_zero_right hphi0
      rw [h1, neg_neg]
    rw [hneg_eq]
    exact add_pos (add_pos ha_pos hb_pos) hc_pos
  rw [← sum_map_neg_hom phi (copyAt d)] at hneg_pos
  obtain ⟨y, hy, hyp⟩ := exists_pos_of_sum_pos _ hneg_pos
  rcases List.mem_map.1 hy with ⟨m, hm, rfl⟩
  exact ⟨m, hm, hyp⟩

/-- Concrete corollary for ANY `ℝ`-linear functional `phi : (Fin 8 → ℝ) →ₗ[ℝ] ℝ`. -/
theorem E8_RealLinear_Chiral_Mirror_Obstruction (phi : (Fin 8 → ℝ) →ₗ[ℝ] ℝ)
    (a b c d : Fin 4) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hpos : ∀ r ∈ copyAt a ++ copyAt b ++ copyAt c, 0 < phi (fun i => (r i : ℝ))) :
    ∃ m ∈ (copyAt d).map Neg.neg, 0 < phi (fun i => (m i : ℝ)) := by
  let phiZ : (Fin 8 → ℤ) →+ ℝ :=
    { toFun := fun r => phi (fun i => (r i : ℝ))
      map_zero' := by
        have h0 : (fun i : Fin 8 => (((0 : Fin 8 → ℤ) i : ℤ) : ℝ)) = 0 := by ext i; simp
        rw [h0, phi.map_zero]
      map_add' := fun x y => by
        have h : (fun i => ((x + y) i : ℝ)) = (fun i => (x i : ℝ)) + (fun i => (y i : ℝ)) := by
          ext i; simp
        rw [h, phi.map_add] }
  exact E8_ZeroSum_Chiral_Mirror_Obstruction.2.2.2 phiZ a b c d hab hac had hbc hbd hcd hpos

/-! ## §5 `E_8` Yukawas: Zero Diag, Zero Majorana, Equivariant Antisymmetry & Rank-2 Koide (`CRY-403`, Read AI) -/

def tensTriples : List (ℤ × ℤ × ℤ) :=
  [(-2, -1, 0), (-2, -1, -1), (-2, -2, -1), (2, 1, 0), (2, 1, 1), (2, 2, 1)]

def tens60 : List (Fin 8 → ℤ) :=
  (rootList (k := 8) P8).filter fun r => decide ((r 5, r 6, r 7) ∈ tensTriples)

def tensKeysFor (i j : Fin 4) : List ℤ :=
  let t1 := match i with | 0 => (1,0,0) | 1 => (1,1,0) | 2 => (1,1,1) | 3 => (-3,-2,-1)
  let t2 := match j with | 0 => (1,0,0) | 1 => (1,1,0) | 2 => (1,1,1) | 3 => (-3,-2,-1)
  let ht := (-(t1.1 + t2.1), -(t1.2.1 + t2.2.1), -(t1.2.2 + t2.2.2))
  (tens60.filter fun r => decide ((r 5, r 6, r 7) = ht)).map rootKey32

def nucRoots : List (Fin 8 → ℤ) :=
  matter64.filter fun r => decide (c1 r = 0 ∧ c2 r = 0 ∧ twoT3 r = 0 ∧ sixY r = 0)

def hNeutralU : List (Fin 8 → ℤ) :=
  tens60.filter fun r => decide (c1 r = 0 ∧ c2 r = 0 ∧ threeQ r = 0 ∧ sixY r = 3)

def hNeutralD : List (Fin 8 → ℤ) :=
  tens60.filter fun r => decide (c1 r = 0 ∧ c2 r = 0 ∧ threeQ r = 0 ∧ sixY r = -3)

/-- `TitsShift` Chevalley cocycle `eps_tits(a, b) = (-1)^(B8 a b mod 2)`. -/
def epsTits (a b : Fin 8 → ℤ) : ℤ := if Physics.SpaceTime.TitsShift.B8 a b % 2 = 0 then 1 else -1

/-- Upper-triangular `B_up(a, b)` + `g_tri` matching `run1593` identically mod 2. -/
def B_up (a b : Fin 8 → ℤ) : ℤ :=
  (∑ i : Fin 8, a i * b i) +
    ∑ i : Fin 8, ∑ j : Fin 8, if i < j then a i * E8lit i j * b j else 0

def g_tri (a : Fin 8 → ℤ) : ℤ := ∑ i : Fin 8, Physics.SpaceTime.TitsShift.tri (a i)

theorem B_up_tri_eq_B8_zmod2 (a b : Fin 8 → ℤ) :
    ((B_up a b + g_tri a + g_tri b + g_tri (a + b) : ℤ) : ZMod 2) =
      ((Physics.SpaceTime.TitsShift.B8 a b : ℤ) : ZMod 2) := by
  have htri : g_tri a + g_tri b + g_tri (a + b) =
      2 * (g_tri a + g_tri b) + ∑ i : Fin 8, a i * b i := by
    simp only [g_tri, Pi.add_apply, Physics.SpaceTime.TitsShift.tri_add, Finset.sum_add_distrib]
    ring
  rw [add_assoc (B_up a b), add_assoc (B_up a b), htri]
  unfold B_up
  rw [← Physics.SpaceTime.TitsShift.B8_eq_sum a b]
  have hdvd : 2 ∣ ((∑ i : Fin 8, a i * b i + Physics.SpaceTime.TitsShift.B8 a b +
      (2 * (g_tri a + g_tri b) + ∑ i : Fin 8, a i * b i)) - Physics.SpaceTime.TitsShift.B8 a b) := by
    refine ⟨g_tri a + g_tri b + ∑ i : Fin 8, a i * b i, ?_⟩
    ring
  exact Physics.SpaceTime.TitsShift.zmod2_eq_of_dvd_sub hdvd

/-- Equivariant `D_5 x A_3` tensor-basis sign (`-1` on `L`-doublets of `C_4`, matching Read AI). -/
def equivSign (i : Fin 4) (r : Fin 8 → ℤ) : ℤ :=
  if i = 3 ∧ twoT3 r ≠ 0 then -1 else 1

/-- Species selector inside `copy_i`:
`0: nu, 1: nu^c, 2: e, 3: e^c, 4: u (all col), 5: u^c, 6: d (all col), 7: d^c,
8..10: u col 0..2, 11..13: d col 0..2`. -/
def isSpecies (code : ℕ) (r : Fin 8 → ℤ) : Bool :=
  match code with
  | 0 => c1 r == 0 && c2 r == 0 && twoT3 r == 1 && sixY r == -3
  | 1 => c1 r == 0 && c2 r == 0 && twoT3 r == 0 && sixY r == 0
  | 2 => c1 r == 0 && c2 r == 0 && twoT3 r == -1 && sixY r == -3
  | 3 => c1 r == 0 && c2 r == 0 && twoT3 r == 0 && sixY r == 6
  | 4 => !(c1 r == 0 && c2 r == 0) && twoT3 r == 1 && sixY r == 1
  | 5 => !(c1 r == 0 && c2 r == 0) && twoT3 r == 0 && sixY r == -4
  | 6 => !(c1 r == 0 && c2 r == 0) && twoT3 r == -1 && sixY r == 1
  | 7 => !(c1 r == 0 && c2 r == 0) && twoT3 r == 0 && sixY r == 2
  | 8 => c1 r == 1 && c2 r == 0 && twoT3 r == 1 && sixY r == 1
  | 9 => c1 r == -1 && c2 r == 1 && twoT3 r == 1 && sixY r == 1
  | 10 => c1 r == 0 && c2 r == -1 && twoT3 r == 1 && sixY r == 1
  | 11 => c1 r == 1 && c2 r == 0 && twoT3 r == -1 && sixY r == 1
  | 12 => c1 r == -1 && c2 r == 1 && twoT3 r == -1 && sixY r == 1
  | 13 => c1 r == 0 && c2 r == -1 && twoT3 r == -1 && sixY r == 1
  | _ => false

def yukawa4 (h : Fin 8 → ℤ) (cL cR : ℕ) : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of fun i j =>
    ((copyAt i).filter (isSpecies cL)).foldl (fun acc r1 =>
      ((copyAt j).filter (isSpecies cR)).foldl (fun acc2 r2 =>
        if -r1 - r2 = h then acc2 + equivSign i r1 * equivSign j r2 * epsTits r1 r2
        else acc2) acc) 0

def yukawa3 (h : Fin 8 → ℤ) (cL cR : ℕ) : Matrix (Fin 3) (Fin 3) ℤ :=
  (yukawa4 h cL cR).submatrix (Fin.castLE (by norm_num)) (Fin.castLE (by norm_num))

def tripleCountOffDiag : ℕ :=
  ((List.finRange 4).map fun i =>
    ((List.finRange 4).map fun j =>
      if i = j then 0
      else
        let ks := tensKeysFor i j
        ((copyAt i).map fun r1 =>
          ((copyAt j).filter fun r2 => ks.contains (rootKey32 (-r1 - r2))).length).sum).sum).sum

/-- **Universal `3 x 3` real skew-symmetric spectral & Koide `Q = 1/2` theorem (`CRY-403`, Read AI):**
for ANY real `3 x 3` skew-symmetric matrix `A` (`Aᵀ = -A`), letting `v = ![A 1 2, A 2 0, A 0 1]`
and `M2 = (A 1 2)^2 + (A 2 0)^2 + (A 0 1)^2`:
1. `A *ᵥ v = 0`, `(Aᵀ * A) *ᵥ v = 0`, and `(Aᵀ * A) * (Aᵀ * A - M2 • 1) = 0`.
2. Whenever `M2 > 0`, `ker(Aᵀ * A)` has dimension `1` and `ker(Aᵀ * A - M2 • 1)` has dimension `2`.
3. For `M = √M2 > 0`, `Koide(0, M, M) = 1 / 2`. -/
theorem skew3_spectral_and_koide (A : Matrix (Fin 3) (Fin 3) ℝ) (hskew : Aᵀ = -A) :
    let a := A 1 2
    let b := A 2 0
    let c := A 0 1
    let M2 := a ^ 2 + b ^ 2 + c ^ 2
    let v : Fin 3 → ℝ := ![a, b, c]
    A *ᵥ v = 0 ∧
    (Aᵀ * A) *ᵥ v = 0 ∧
    (∀ w : Fin 3 → ℝ, v ⬝ᵥ w = 0 → (Aᵀ * A) *ᵥ w = M2 • w) ∧
    (Aᵀ * A) * (Aᵀ * A - M2 • (1 : Matrix (Fin 3) (Fin 3) ℝ)) = 0 ∧
    (0 < M2 →
      Module.finrank ℝ (LinearMap.ker (Aᵀ * A).mulVecLin) = 1 ∧
      Module.finrank ℝ (LinearMap.ker (Aᵀ * A - M2 • (1 : Matrix (Fin 3) (Fin 3) ℝ)).mulVecLin) = 2 ∧
      let M := Real.sqrt M2
      (0 + M + M) / (Real.sqrt 0 + Real.sqrt M + Real.sqrt M) ^ 2 = (1 / 2 : ℝ)) := by
  have hdiag : A 0 0 = 0 ∧ A 1 1 = 0 ∧ A 2 2 = 0 := by
    have h0 := congrFun (congrFun hskew 0) 0
    have h1 := congrFun (congrFun hskew 1) 1
    have h2 := congrFun (congrFun hskew 2) 2
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at h0 h1 h2
    exact ⟨by linarith, by linarith, by linarith⟩
  have hsym : A 1 0 = -A 0 1 ∧ A 0 2 = -A 2 0 ∧ A 2 1 = -A 1 2 := by
    have h01 := congrFun (congrFun hskew 0) 1
    have h20 := congrFun (congrFun hskew 2) 0
    have h12 := congrFun (congrFun hskew 1) 2
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at h01 h20 h12
    exact ⟨h01, h20, h12⟩
  intro a b c M2 v
  have hAv : A *ᵥ v = 0 := by
    ext i; fin_cases i <;>
      simp [v, a, b, c, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hdiag.1, hdiag.2.1, hdiag.2.2,
        hsym.1, hsym.2.1, hsym.2.2] <;> ring
  have hAAv : (Aᵀ * A) *ᵥ v = 0 := by
    rw [← Matrix.mulVec_mulVec, hAv, Matrix.mulVec_zero]
  have hAAw : ∀ w : Fin 3 → ℝ, v ⬝ᵥ w = 0 → (Aᵀ * A) *ᵥ w = M2 • w := by
    intro w hw
    simp only [dotProduct, Fin.sum_univ_three, v, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hw
    ext i
    fin_cases i
    · simp [M2, a, b, c, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
        Fin.sum_univ_three, hdiag.1, hdiag.2.1, hdiag.2.2, hsym.1, hsym.2.2]
      linear_combination -a * hw
    · simp [M2, a, b, c, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
        Fin.sum_univ_three, hdiag.1, hdiag.2.1, hdiag.2.2, hsym.2.1, hsym.2.2]
      linear_combination -b * hw
    · simp [M2, a, b, c, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
        Fin.sum_univ_three, hdiag.1, hdiag.2.1, hdiag.2.2, hsym.1, hsym.2.1]
      linear_combination -c * hw
  have hmin : (Aᵀ * A) * (Aᵀ * A - M2 • (1 : Matrix (Fin 3) (Fin 3) ℝ)) = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M2, a, b, c, Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        Matrix.transpose_apply, Fin.sum_univ_three, hdiag.1, hdiag.2.1, hdiag.2.2,
        hsym.1, hsym.2.1, hsym.2.2] <;> ring
  refine ⟨hAv, hAAv, hAAw, hmin, ?_⟩
  intro hpos
  have hv_ne : v ≠ 0 := by
    intro hv0
    have ha0 : a = 0 := by simpa [v] using congrFun hv0 0
    have hb0 : b = 0 := by simpa [v] using congrFun hv0 1
    have hc0 : c = 0 := by simpa [v] using congrFun hv0 2
    simp only [M2, ha0, hb0, hc0] at hpos; linarith
  let ker0 := LinearMap.ker (Aᵀ * A).mulVecLin
  let kerM := LinearMap.ker (Aᵀ * A - M2 • (1 : Matrix (Fin 3) (Fin 3) ℝ)).mulVecLin
  have hker0_eq : ker0 = Submodule.span ℝ {v} := by
    apply le_antisymm
    · intro x hx
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx
      have hdot : (Aᵀ * A) *ᵥ x = M2 • x - (v ⬝ᵥ x) • v := by
        ext i; fin_cases i <;>
          simp [v, M2, a, b, c, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
            Fin.sum_univ_three, hdiag.1, hdiag.2.1, hdiag.2.2, hsym.1, hsym.2.1, hsym.2.2] <;> ring
      rw [hx] at hdot
      have hx_eq : x = ((v ⬝ᵥ x) / M2) • v := by
        have hM : M2 • x = (v ⬝ᵥ x) • v := (sub_eq_zero.mp hdot.symm)
        calc x = M2⁻¹ • (M2 • x) := (inv_smul_smul₀ hpos.ne' x).symm
          _ = M2⁻¹ • ((v ⬝ᵥ x) • v) := by rw [hM]
          _ = ((v ⬝ᵥ x) / M2) • v := by rw [smul_smul]; congr 1; ring
      rw [hx_eq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton v))
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      exact hAAv
  have hfr0 : Module.finrank ℝ ker0 = 1 := by
    rw [hker0_eq, finrank_span_singleton hv_ne]
  let hdot_lin : (Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun w => v ⬝ᵥ w
      map_add' := fun x y => dotProduct_add v x y
      map_smul' := fun r x => by simp [dotProduct_smul] }
  have hkerM_eq : kerM = LinearMap.ker hdot_lin := by
    ext w
    simp only [kerM, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero, hdot_lin, LinearMap.coe_mk,
      AddHom.coe_mk]
    constructor
    · intro hM
      have hdv : v ⬝ᵥ ((Aᵀ * A) *ᵥ w) = v ⬝ᵥ (M2 • w) := congrArg (dotProduct v) hM
      have h0 : v ⬝ᵥ ((Aᵀ * A) *ᵥ w) = 0 := by
        have hT : (Aᵀ * A)ᵀ = Aᵀ * A := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
        have hv_vec : v ᵥ* (Aᵀ * A) = (Aᵀ * A) *ᵥ v := by rw [← Matrix.mulVec_transpose, hT]
        rw [dotProduct_mulVec, hv_vec, hAAv, zero_dotProduct]
      rw [h0, dotProduct_smul, smul_eq_mul] at hdv
      exact (mul_eq_zero.mp hdv.symm).resolve_left hpos.ne'
    · exact hAAw w
  have hsurj_dot : LinearMap.range hdot_lin = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro r
    refine ⟨(r / M2) • v, ?_⟩
    simp only [hdot_lin, LinearMap.coe_mk, AddHom.coe_mk, dotProduct_smul, smul_eq_mul]
    have hvv : v ⬝ᵥ v = M2 := by simp [v, M2, dotProduct, Fin.sum_univ_three]; ring
    rw [hvv]
    field_simp [hpos.ne']
  have hrkM := LinearMap.finrank_range_add_finrank_ker hdot_lin
  rw [hsurj_dot, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hrkM
  have hfrM : Module.finrank ℝ kerM = 2 := by rw [hkerM_eq]; omega
  refine ⟨hfr0, hfrM, ?_⟩
  intro M
  have hM_pos : 0 < M := Real.sqrt_pos.mpr hpos
  have hsq : Real.sqrt M * Real.sqrt M = M := Real.mul_self_sqrt hM_pos.le
  rw [Real.sqrt_zero, zero_add, zero_add]
  calc (M + M) / (Real.sqrt M + Real.sqrt M) ^ 2
      = (2 * M) / (4 * (Real.sqrt M * Real.sqrt M)) := by ring
    _ = (2 * M) / (4 * M) := by rw [hsq]
    _ = 1 / 2 := by field_simp [hM_pos.ne']; ring

private lemma yukawa_closing_check :
    ∀ r ∈ copy3, r + Physics.E8.Roof.closing ∈ copy4 ∧
      (epsTits Physics.E8.Roof.closing r = -1 ↔ twoT3 r ≠ 0) ∧
      (epsTits Physics.E8.Roof.closing r = 1 ↔ twoT3 r = 0) := by decide +kernel

private lemma yukawa_neutralU_skew :
    ∀ h ∈ hNeutralU,
      (yukawa4 h 0 1)ᵀ = -yukawa4 h 0 1 ∧ (yukawa3 h 0 1)ᵀ = -yukawa3 h 0 1 ∧
      (yukawa4 h 4 5)ᵀ = -yukawa4 h 4 5 ∧ (yukawa3 h 4 5)ᵀ = -yukawa3 h 4 5 ∧
      (yukawa4 h 8 5)ᵀ = -yukawa4 h 8 5 ∧ (yukawa4 h 9 5)ᵀ = -yukawa4 h 9 5 ∧
      (yukawa4 h 10 5)ᵀ = -yukawa4 h 10 5 := by decide +kernel

private lemma yukawa_neutralD_skew :
    ∀ h ∈ hNeutralD,
      (yukawa4 h 2 3)ᵀ = -yukawa4 h 2 3 ∧ (yukawa3 h 2 3)ᵀ = -yukawa3 h 2 3 ∧
      (yukawa4 h 6 7)ᵀ = -yukawa4 h 6 7 ∧ (yukawa3 h 6 7)ᵀ = -yukawa3 h 6 7 ∧
      (yukawa4 h 11 7)ᵀ = -yukawa4 h 11 7 ∧ (yukawa4 h 12 7)ᵀ = -yukawa4 h 12 7 ∧
      (yukawa4 h 13 7)ᵀ = -yukawa4 h 13 7 := by decide +kernel

private lemma yukawa_counts_check :
    tens60.length = 60 ∧ nucRoots.length = 4 ∧
    hNeutralU.length = 6 ∧ hNeutralD.length = 6 ∧
    tripleCountOffDiag = 960 := by decide +kernel

private lemma yukawa_diag_chk0 :
    (copy1.all fun r1 => copy1.all fun r2 =>
      !rootKeys240.contains (rootKey32 (-r1 - r2))) = true := by decide +kernel

private lemma yukawa_diag_chk1 :
    (copy2.all fun r1 => copy2.all fun r2 =>
      !rootKeys240.contains (rootKey32 (-r1 - r2))) = true := by decide +kernel

private lemma yukawa_diag_chk2 :
    (copy3.all fun r1 => copy3.all fun r2 =>
      !rootKeys240.contains (rootKey32 (-r1 - r2))) = true := by decide +kernel

private lemma yukawa_diag_chk3 :
    (copy4.all fun r1 => copy4.all fun r2 =>
      !rootKeys240.contains (rootKey32 (-r1 - r2))) = true := by decide +kernel

private lemma yukawa_maj_chk :
    (nucRoots.all fun a => nucRoots.all fun b =>
      !rootKeys240.contains (rootKey32 (-a - b)) &&
      !rootKeys240.contains (rootKey32 (a + b))) = true := by decide +kernel

/-- **Theorem 5 (`E8_Yukawa_ZeroDiag_ZeroMajorana_And_Equivariant_Antisymmetry`, `CRY-403`, Read AI):**
1. `960` ordered `16 x 16 x 10` root triples, `0` diagonal (`i = j`) triples across all `240` roots,
   and `0` Majorana `nu^c x nu^c` triples across all `240` roots.
2. Exact `TitsShift` cocycle `epsTits` gives `diag(-1_L, +1_R)` on `C_3 -> C_4` via `-theta`; in the
   `D_5 x A_3`-equivariant tensor basis, ALL `12/12` neutral Higgs `4 x 4` Yukawas (`nu, e, u, d`,
   and per-colour `u_0..2, d_0..2`) satisfy `Y_4ᵀ = -Y_4` and ALL `12/12` `3 x 3` Yukawas satisfy
   `Y_3ᵀ = -Y_3` (where `6` are nonzero `A_2` matrices with `M^2 = 1` and `6` vanish identically;
   `skew3_spectral_and_koide` is proved generally and not instantiated on `yukawa3` here). -/
theorem E8_Yukawa_ZeroDiag_ZeroMajorana_And_Equivariant_Antisymmetry :
    tens60.length = 60 ∧ nucRoots.length = 4 ∧
    hNeutralU.length = 6 ∧ hNeutralD.length = 6 ∧
    tripleCountOffDiag = 960 ∧
    (∀ i : Fin 4, ∀ r1 ∈ copyAt i, ∀ r2 ∈ copyAt i, -r1 - r2 ∉ rootList (k := 8) P8) ∧
    (∀ a ∈ nucRoots, ∀ b ∈ nucRoots,
      -a - b ∉ rootList (k := 8) P8 ∧ a + b ∉ rootList (k := 8) P8) ∧
    (∀ r ∈ copy3, r + Physics.E8.Roof.closing ∈ copy4 ∧
      (epsTits Physics.E8.Roof.closing r = -1 ↔ twoT3 r ≠ 0) ∧
      (epsTits Physics.E8.Roof.closing r = 1 ↔ twoT3 r = 0)) ∧
    (∀ h ∈ hNeutralU,
      (yukawa4 h 0 1)ᵀ = -yukawa4 h 0 1 ∧ (yukawa3 h 0 1)ᵀ = -yukawa3 h 0 1 ∧
      (yukawa4 h 4 5)ᵀ = -yukawa4 h 4 5 ∧ (yukawa3 h 4 5)ᵀ = -yukawa3 h 4 5 ∧
      (yukawa4 h 8 5)ᵀ = -yukawa4 h 8 5 ∧ (yukawa4 h 9 5)ᵀ = -yukawa4 h 9 5 ∧
      (yukawa4 h 10 5)ᵀ = -yukawa4 h 10 5) ∧
    (∀ h ∈ hNeutralD,
      (yukawa4 h 2 3)ᵀ = -yukawa4 h 2 3 ∧ (yukawa3 h 2 3)ᵀ = -yukawa3 h 2 3 ∧
      (yukawa4 h 6 7)ᵀ = -yukawa4 h 6 7 ∧ (yukawa3 h 6 7)ᵀ = -yukawa3 h 6 7 ∧
      (yukawa4 h 11 7)ᵀ = -yukawa4 h 11 7 ∧ (yukawa4 h 12 7)ᵀ = -yukawa4 h 12 7 ∧
      (yukawa4 h 13 7)ᵀ = -yukawa4 h 13 7) := by
  obtain ⟨ht60, hnuc, hnu, hnd, h960⟩ := yukawa_counts_check
  have hdiag : ∀ i : Fin 4, ∀ r1 ∈ copyAt i, ∀ r2 ∈ copyAt i,
      -r1 - r2 ∉ rootList (k := 8) P8 := by
    intro i r1 hr1 r2 hr2 hmem
    have hcopy_sub : ∀ k : Fin 4, ∀ r ∈ copyAt k, r ∈ rootList (k := 8) P8 := by
      intro k r hr; fin_cases k <;> exact (List.mem_filter.mp hr).1
    have hb1 := rootList_bounds r1 (hcopy_sub i r1 hr1)
    have hb2 := rootList_bounds r2 (hcopy_sub i r2 hr2)
    have hbd : ∀ m, -16 ≤ (-r1 - r2) m ∧ (-r1 - r2) m < 16 := fun m => by
      have := hb1 m; have := hb2 m; simp; omega
    have hk := (mem_rootList_iff_key hbd).1 hmem
    have hchk : ((copyAt i).all fun x1 => (copyAt i).all fun x2 =>
        !rootKeys240.contains (rootKey32 (-x1 - x2))) = true := by
      fin_cases i
      · exact yukawa_diag_chk0
      · exact yukawa_diag_chk1
      · exact yukawa_diag_chk2
      · exact yukawa_diag_chk3
    have hj := List.all_eq_true.1 (List.all_eq_true.1 hchk r1 hr1) r2 hr2
    simp [hk] at hj
  have hmaj : ∀ a ∈ nucRoots, ∀ b ∈ nucRoots,
      -a - b ∉ rootList (k := 8) P8 ∧ a + b ∉ rootList (k := 8) P8 := by
    have hnuc_sub : ∀ r ∈ nucRoots, r ∈ rootList (k := 8) P8 := by
      intro r hr
      have hm := (List.mem_filter.mp hr).1
      simp only [matter64, List.mem_append] at hm
      rcases hm with ((h1 | h2) | h3) | h4
      · exact (List.mem_filter.mp h1).1
      · exact (List.mem_filter.mp h2).1
      · exact (List.mem_filter.mp h3).1
      · exact (List.mem_filter.mp h4).1
    intro a ha b hb
    have hba := rootList_bounds a (hnuc_sub a ha)
    have hbb := rootList_bounds b (hnuc_sub b hb)
    have hbm : ∀ m, -16 ≤ (-a - b) m ∧ (-a - b) m < 16 := fun m => by
      have := hba m; have := hbb m; simp; omega
    have hbp : ∀ m, -16 ≤ (a + b) m ∧ (a + b) m < 16 := fun m => by
      have := hba m; have := hbb m; simp; omega
    have hc := Bool.and_eq_true_iff.1 (List.all_eq_true.1 (List.all_eq_true.1 yukawa_maj_chk a ha) b hb)
    constructor <;> intro hmem
    · have hk := (mem_rootList_iff_key hbm).1 hmem
      have := hc.1; simp [hk] at this
    · have hk := (mem_rootList_iff_key hbp).1 hmem
      have := hc.2; simp [hk] at this
  exact ⟨ht60, hnuc, hnu, hnd, h960, hdiag, hmaj, yukawa_closing_check,
    yukawa_neutralU_skew, yukawa_neutralD_skew⟩

/-! ## §6 `E_6 x A_3` `32D` Dirac Gap Copy Partition (`CRY-403`, Read AI) -/

def mask8OfRoot (r : Fin 8 → ℤ) : ℕ :=
  (List.finRange 8).foldl (fun acc k => if r k % 2 ≠ 0 then acc ||| (1 <<< k.val) else acc) 0

/-- The `6` positive roots of `A_3 = {8, 9, 10}` (`T32` indices `7, 8, 9`) as `10`-bit masks. -/
def a3GapMasks6 : List ℕ := [128, 256, 512, 384, 768, 896]

def gapPat6 (r : Fin 8 → ℤ) : List Bool :=
  a3GapMasks6.map fun a => omega10 (mask8OfRoot r) a

def gapPat3 (r : Fin 8 → ℤ) : List Bool :=
  [128, 256, 512].map fun a => omega10 (mask8OfRoot r) a

private lemma kron16x2_I2_mul (A B : Matrix (Fin 16) (Fin 16) ℤ) :
    kron16x2 A matI2 * kron16x2 B matI2 = kron16x2 (A * B) matI2 := by
  ext a b
  simp only [Matrix.mul_apply, kron16x2, Matrix.of_apply]
  let e : Fin 16 × Fin 2 ≃ Fin 32 :=
    { toFun := fun p => ⟨2 * p.1.val + p.2.val, by omega⟩
      invFun := fun i => (⟨i.val / 2, by omega⟩, ⟨i.val % 2, by omega⟩)
      left_inv := fun ⟨p, q⟩ => Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
      right_inv := fun i => Fin.ext (by dsimp; omega) }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  have ha2 : a.val % 2 = 0 ∨ a.val % 2 = 1 := by omega
  have hb2 : b.val % 2 = 0 ∨ b.val % 2 = 1 := by omega
  have heq : ∀ x y : Fin 2, matI2 x y = if x.val = y.val then 1 else 0 := fun x y => by
    fin_cases x <;> fin_cases y <;> rfl
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fin.sum_univ_two]
  have hd0 : (e (k, 0)).val / 2 = k.val := by dsimp [e]; omega
  have hm0 : (e (k, 0)).val % 2 = 0 := by dsimp [e]; omega
  have hd1 : (e (k, 1)).val / 2 = k.val := by dsimp [e]; omega
  have hm1 : (e (k, 1)).val % 2 = 1 := by dsimp [e]; omega
  simp only [hd0, hm0, hd1, hm1, heq]
  rcases ha2 with ha0 | ha1 <;> rcases hb2 with hb0 | hb1 <;> simp_all

theorem pauliProd_T32_lt256 (x : ℕ) (hx : x < 256) :
    pauliProd T32 x = kron16x2 (pauliProd hatT8 x) matI2 := by
  have hbit_hi : ∀ k : Fin 10, 8 ≤ k.val → x.testBit k.val = false := by
    intro k hk
    have hx8 : x < 2 ^ 8 := by omega
    exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hx8 (Nat.pow_le_pow_right (by norm_num) hk))
  have hsplit : pauliProd T32 x = pauliProdList T32 x ((List.finRange 8).map (Fin.castLE (by decide))) := by
    unfold pauliProd pauliProdList
    have hr : List.finRange 10 =
        (List.finRange 8).map (Fin.castLE (by decide)) ++ [⟨8, by decide⟩, ⟨9, by decide⟩] := by
      decide
    rw [hr, List.foldl_append, List.foldl_cons, List.foldl_cons, List.foldl_nil]
    have h8 : x.testBit 8 = false := hbit_hi ⟨8, by decide⟩ (by decide)
    have h9 : x.testBit 9 = false := hbit_hi ⟨9, by decide⟩ (by decide)
    simp [h8, h9]
  rw [hsplit]
  suffices hgen : ∀ (l : List (Fin 8)) (A : Matrix (Fin 16) (Fin 16) ℤ),
      (l.map (Fin.castLE (by decide))).foldl (fun acc i => if x.testBit i.val then acc * T32 i else acc)
        (kron16x2 A matI2) =
      kron16x2 (l.foldl (fun acc i => if x.testBit i.val then acc * hatT8 i else acc) A) matI2 by
    have h1 : kron16x2 (1 : Matrix (Fin 16) (Fin 16) ℤ) matI2 = 1 := by decide +kernel
    have hres := hgen (List.finRange 8) 1
    dsimp only [pauliProd, pauliProdList] at hres ⊢
    rw [h1] at hres
    exact hres
  intro l
  induction l with
  | nil => intro A; rfl
  | cons k ks ih =>
      intro A
      simp only [List.map_cons, List.foldl_cons, Fin.val_castLE]
      by_cases hb : x.testBit k.val = true
      · simp only [hb, ite_true]
        have hk32 : T32 (Fin.castLE (by omega) k) = kron16x2 (hatT8 k) matI2 := T32_eq_kron.1 k
        rw [hk32, kron16x2_I2_mul, ih]
      · simp only [hb, Bool.false_eq_true, ite_false]
        exact ih A

/-- **Theorem 6 (`E6xA3_32D_Dirac_Gap_Copy_Partition`, `CRY-403`, Read AI, `shape, not a result`):**
Under the exact `32D` `Spinor32` commutation form `omega10` (proven faithful to `pauliProd T32` via
`E10_CommE6_no_Cl31_and_Z32_prod_Cl04_Cl40`), testing all `64` positive matter roots against the
`6` positive roots of `A_3 = {8, 9, 10}` (`[128, 256, 512, 384, 768, 896]`) partitions all `4` copies
uniformly `16/16` (`C_1 -> CCCCCC / CCC`, `C_2 -> ACCACA / ACC`, `C_3 -> AACCAC / AAC`, `C_4 -> CACAAA / CAC`). -/
theorem E6xA3_32D_Dirac_Gap_Copy_Partition :
    (pauliProd T32 128 = T32 7 ∧ pauliProd T32 256 = T32 8 ∧ pauliProd T32 512 = T32 9 ∧
     pauliProd T32 384 = T32 7 * T32 8 ∧ pauliProd T32 768 = T32 8 * T32 9 ∧
     pauliProd T32 896 = T32 7 * T32 8 * T32 9) ∧
    (∀ r ∈ matter64, mask8OfRoot r < 256 ∧
      pauliProd T32 (mask8OfRoot r) = kron16x2 (pauliProd hatT8 (mask8OfRoot r)) matI2) ∧
    (∀ r ∈ matter64, ∀ a ∈ a3GapMasks6,
      pauliProd T32 (mask8OfRoot r) * pauliProd T32 a =
        (if omega10 (mask8OfRoot r) a then (-1 : ℤ) else 1) •
          (pauliProd T32 a * pauliProd T32 (mask8OfRoot r))) ∧
    (∀ r ∈ copy1, gapPat6 r = [false, false, false, false, false, false] ∧
                  gapPat3 r = [false, false, false]) ∧
    (∀ r ∈ copy2, gapPat6 r = [true, false, false, true, false, true] ∧
                  gapPat3 r = [true, false, false]) ∧
    (∀ r ∈ copy3, gapPat6 r = [true, true, false, false, true, false] ∧
                  gapPat3 r = [true, true, false]) ∧
    (∀ r ∈ copy4, gapPat6 r = [false, true, false, true, true, true] ∧
                  gapPat3 r = [false, true, false]) := by
  have hfr10 : List.finRange 10 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] := by decide
  have hpauli : pauliProd T32 128 = T32 7 ∧ pauliProd T32 256 = T32 8 ∧ pauliProd T32 512 = T32 9 ∧
      pauliProd T32 384 = T32 7 * T32 8 ∧ pauliProd T32 768 = T32 8 * T32 9 ∧
      pauliProd T32 896 = T32 7 * T32 8 * T32 9 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hb : ∀ k : Fin 10, (128 : ℕ).testBit k.val = (k == 7) := by decide
      unfold pauliProd pauliProdList; rw [hfr10]; simp only [List.foldl_cons, List.foldl_nil, hb]; norm_num
    · have hb : ∀ k : Fin 10, (256 : ℕ).testBit k.val = (k == 8) := by decide
      unfold pauliProd pauliProdList; rw [hfr10]; simp only [List.foldl_cons, List.foldl_nil, hb]; norm_num
    · have hb : ∀ k : Fin 10, (512 : ℕ).testBit k.val = (k == 9) := by decide
      unfold pauliProd pauliProdList; rw [hfr10]; simp only [List.foldl_cons, List.foldl_nil, hb]; norm_num
    · have hb : ∀ k : Fin 10, (384 : ℕ).testBit k.val = (k == 7 || k == 8) := by decide
      unfold pauliProd pauliProdList; rw [hfr10]; simp only [List.foldl_cons, List.foldl_nil, hb]; norm_num
    · have hb : ∀ k : Fin 10, (768 : ℕ).testBit k.val = (k == 8 || k == 9) := by decide
      unfold pauliProd pauliProdList; rw [hfr10]; simp only [List.foldl_cons, List.foldl_nil, hb]; norm_num
    · have hb : ∀ k : Fin 10, (896 : ℕ).testBit k.val = (k == 7 || k == 8 || k == 9) := by decide
      unfold pauliProd pauliProdList; rw [hfr10]; simp only [List.foldl_cons, List.foldl_nil, hb]; norm_num
  have hlt : ∀ r ∈ matter64, mask8OfRoot r < 256 := by decide +kernel
  have hcomm : ∀ x y : ℕ, pauliProd T32 x * pauliProd T32 y =
      (if omega10 x y then (-1 : ℤ) else 1) • (pauliProd T32 y * pauliProd T32 x) :=
    E10_CommE6_no_Cl31_and_Z32_prod_Cl04_Cl40.1
  have hp1 : ∀ r ∈ copy1, gapPat6 r = [false, false, false, false, false, false] ∧
      gapPat3 r = [false, false, false] := by decide +kernel
  have hp2 : ∀ r ∈ copy2, gapPat6 r = [true, false, false, true, false, true] ∧
      gapPat3 r = [true, false, false] := by decide +kernel
  have hp3 : ∀ r ∈ copy3, gapPat6 r = [true, true, false, false, true, false] ∧
      gapPat3 r = [true, true, false] := by decide +kernel
  have hp4 : ∀ r ∈ copy4, gapPat6 r = [false, true, false, true, true, true] ∧
      gapPat3 r = [false, true, false] := by decide +kernel
  refine ⟨hpauli, fun r hr => ⟨hlt r hr, pauliProd_T32_lt256 _ (hlt r hr)⟩,
    fun r _ a _ => hcomm (mask8OfRoot r) a, hp1, hp2, hp3, hp4⟩

/-! ## §7 `Q(E_8) / Q(D_5)` `BCC` `A_3^*` Quotient, `Z_4` Glue, and `L = 1` Fiber Laplacian (`CRY-404`, Trial #19) -/

def b3Vecs : Fin 3 → (Fin 8 → ℤ) := ![Physics.E8.Roof.node 6, Physics.E8.Roof.node 7, Physics.E8.Roof.closing]
def b5Vecs : Fin 5 → (Fin 8 → ℤ) := ![Physics.E8.Roof.node 0, Physics.E8.Roof.node 1, Physics.E8.Roof.node 2, Physics.E8.Roof.node 3, Physics.E8.Roof.node 4]

def G3_A3 : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of fun i j => pair8 (b3Vecs i) (b3Vecs j)
def G5_D5 : Matrix (Fin 5) (Fin 5) ℤ := Matrix.of fun i j => pair8 (b5Vecs i) (b5Vecs j)

def G3Inv4 : Matrix (Fin 3) (Fin 3) ℤ := ![![3, 2, 1], ![2, 4, 2], ![1, 2, 3]]
def G5Inv4 : Matrix (Fin 5) (Fin 5) ℤ :=
  ![![4, 2, 4, 4, 2], ![2, 5, 4, 6, 3], ![4, 4, 8, 8, 4], ![4, 6, 8, 12, 6], ![2, 3, 4, 6, 5]]

def img3 : Fin 3 → (Fin 3 → ℤ) := ![![0, 1, -1], ![1, -1, 0], ![0, 1, 1]]
def img5 : Fin 5 → (Fin 5 → ℤ) :=
  ![![1, -1, 0, 0, 0], ![0, 0, 0, 1, -1], ![0, 1, -1, 0, 0], ![0, 0, 1, -1, 0], ![0, 0, 0, 1, 1]]

/-- Cleared-by-`4` orthogonal projections in `ℤ^8`. -/
def projA3_4 (v : Fin 8 → ℤ) : Fin 8 → ℤ :=
  ∑ i : Fin 3, (∑ j : Fin 3, G3Inv4 i j * pair8 v (b3Vecs j)) • b3Vecs i

def projD5_4 (v : Fin 8 → ℤ) : Fin 8 → ℤ :=
  ∑ i : Fin 5, (∑ j : Fin 5, G5Inv4 i j * pair8 v (b5Vecs j)) • b5Vecs i

def projA3Q (v : Fin 8 → ℤ) : Fin 8 → ℚ := fun k => (projA3_4 v k : ℚ) / 4
def projD5Q (v : Fin 8 → ℤ) : Fin 8 → ℚ := fun k => (projD5_4 v k : ℚ) / 4

/-- Exact doubled `ℝ^3` (`2 * A_3^*`, BCC) and `ℝ^5` (`2 * D_5^*`) coordinates on ALL `v : Fin 8 → ℤ`. -/
def v3_2 (v : Fin 8 → ℤ) : Fin 3 → ℤ :=
  ![-v 5 + 2 * v 7, -v 5 + 2 * v 6 - 2 * v 7, v 5 - 2 * v 6]

def v5_2 (v : Fin 8 → ℤ) : Fin 5 → ℤ :=
  ![2 * v 0 - v 5, 2 * v 2 - 2 * v 0 - v 5, 2 * v 3 - 2 * v 2 - v 5,
    2 * v 1 + 2 * v 4 - 2 * v 3 - v 5, -2 * v 1 + 2 * v 4 - v 5]

def z4Coset3 (v : Fin 8 → ℤ) : ℤ := (∑ i : Fin 3, v3_2 v i) % 4
def z4Coset5 (v : Fin 8 → ℤ) : ℤ := (∑ i : Fin 5, v5_2 v i) % 4

def l1FiberMat240 : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of fun a b =>
    let d : ℤ := ((b.val : ℤ) - (a.val : ℤ)) % 4
    let cnt : ℤ := ((rootList (k := 8) P8).filter fun r => decide (z4Coset5 r = d)).length
    (if a = b then 240 else 0) - cnt

def l1FiberQ240 : Matrix (Fin 4) (Fin 4) ℚ :=
  (1 / 240 : ℚ) • l1FiberMat240.map (Int.cast : ℤ → ℚ)

def l1FiberMat40 : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of fun a b =>
    let d : ℤ := ((b.val : ℤ) - (a.val : ℤ)) % 4
    let cnt : ℤ := (d5RootsList.filter fun r => decide (z4Coset5 r = d)).length
    (if a = b then 40 else 0) - cnt

theorem proj_split_universal (v : Fin 8 → ℤ) :
    projA3_4 v + projD5_4 v = (4 : ℤ) • v ∧
    pair8 (projA3_4 v) (projD5_4 v) = 0 ∧
    (2 : ℤ) • v3_2 v = (fun k => ∑ i : Fin 3, (∑ j : Fin 3, G3Inv4 i j * pair8 v (b3Vecs j)) * img3 i k) ∧
    (2 : ℤ) • v5_2 v = (fun k => ∑ i : Fin 5, (∑ j : Fin 5, G5Inv4 i j * pair8 v (b5Vecs j)) * img5 i k) ∧
    Physics.Billiard.Ten.q8 (projA3_4 v) = 4 * (v3_2 v ⬝ᵥ v3_2 v) ∧
    Physics.Billiard.Ten.q8 (projD5_4 v) = 4 * (v5_2 v ⬝ᵥ v5_2 v) ∧
    z4Coset3 v = z4Coset5 v ∧ z4Coset5 v = (-v 5) % 4 := by
  have hb3 : pair8 v (b3Vecs 0) = -v 5 + 2 * v 6 - v 7 ∧
      pair8 v (b3Vecs 1) = -v 6 + 2 * v 7 ∧
      pair8 v (b3Vecs 2) = -v 7 := by
    refine ⟨?_, ?_, ?_⟩ <;>
      (simp [b3Vecs, pair8, E8lit, Physics.E8.Roof.node, Physics.E8.Roof.closing, θ, Matrix.mulVec, dotProduct,
        Fin.sum_univ_eight]; try ring)
  have hb5 : pair8 v (b5Vecs 0) = 2 * v 0 - v 2 ∧
      pair8 v (b5Vecs 1) = 2 * v 1 - v 3 ∧
      pair8 v (b5Vecs 2) = -v 0 + 2 * v 2 - v 3 ∧
      pair8 v (b5Vecs 3) = -v 1 - v 2 + 2 * v 3 - v 4 ∧
      pair8 v (b5Vecs 4) = -v 3 + 2 * v 4 - v 5 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      (simp [b5Vecs, pair8, E8lit, Physics.E8.Roof.node, Matrix.mulVec, dotProduct,
        Fin.sum_univ_eight]; try ring)
  have hcA3 : projA3_4 v = ![2 * v 5, 3 * v 5, 4 * v 5, 6 * v 5, 5 * v 5, 4 * v 5,
      4 * v 6, 4 * v 7] := by
    ext k
    simp only [projA3_4, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three,
      hb3.1, hb3.2.1, hb3.2.2]
    fin_cases k <;>
      (simp [G3Inv4, b3Vecs, Physics.E8.Roof.node, Physics.E8.Roof.closing, θ]; try ring)
  have hcD5 : projD5_4 v = ![4 * v 0 - 2 * v 5, 4 * v 1 - 3 * v 5, 4 * v 2 - 4 * v 5,
      4 * v 3 - 6 * v 5, 4 * v 4 - 5 * v 5, 0, 0, 0] := by
    ext k
    simp only [projD5_4, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_five,
      hb5.1, hb5.2.1, hb5.2.2.1, hb5.2.2.2.1, hb5.2.2.2.2]
    fin_cases k <;>
      (simp [G5Inv4, b5Vecs, Physics.E8.Roof.node]; try ring)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcA3, hcD5]; ext k; fin_cases k <;> simp
  · rw [hcA3, hcD5]
    simp [pair8, E8lit, Matrix.mulVec, dotProduct, Fin.sum_univ_eight]; ring
  · ext k
    simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three, hb3.1, hb3.2.1, hb3.2.2]
    fin_cases k <;> (simp [v3_2, img3, G3Inv4]; try ring)
  · ext k
    simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_five, hb5.1, hb5.2.1, hb5.2.2.1,
      hb5.2.2.2.1, hb5.2.2.2.2]
    fin_cases k <;> (simp [v5_2, img5, G5Inv4]; try ring)
  · rw [hcA3]
    simp [Physics.Billiard.Ten.q8, E8lit, v3_2, Matrix.mulVec, dotProduct, Fin.sum_univ_eight,
      Fin.sum_univ_three]; ring
  · rw [hcD5]
    simp [Physics.Billiard.Ten.q8, E8lit, v5_2, Matrix.mulVec, dotProduct, Fin.sum_univ_eight,
      Fin.sum_univ_five]; ring
  · have h3 : ∑ i : Fin 3, v3_2 v i = -v 5 := by simp [v3_2, Fin.sum_univ_three]; ring
    have h5 : ∑ i : Fin 5, v5_2 v i = 4 * v 4 - 5 * v 5 := by simp [v5_2, Fin.sum_univ_five]; ring
    unfold z4Coset3 z4Coset5
    rw [h3, h5]
    omega
  · have h5 : ∑ i : Fin 5, v5_2 v i = 4 * v 4 - 5 * v 5 := by simp [v5_2, Fin.sum_univ_five]; ring
    unfold z4Coset5
    rw [h5]
    omega

/-- **Theorem 7 (`Q_E8_Quotient_Q_D5_Is_BCC_A3Star_With_Z4_Glue`, `CRY-404`, Trial #19, Read AJ):**
Under the orthogonal split `span(A_3) + span(D_5)`:
1. `G3 * G3Inv4 = 4 • 1` (`det = 4`), `G5 * G5Inv4 = 4 • 1` (`det = 4`), `E8.det = 1`, `pair8(b3, b5) = 0`.
2. Every `r ∈ rootList P8` splits with `0` residual (`projA3Q r + projD5Q r = intToRat8 r`,
   `pairQ (projA3Q r) (projD5Q r) = 0`, `|r_3|^2 + |r_5|^2 = 2`), partitioning `240` roots as
   `40` at `(0, 2)` (`1` vector `x 40`), `128` at `(3/4, 5/4)` (`8` BCC NN `x 16`), `60` at `(1, 1)`
   (`6` BCC NNN `x 10`), and `12` at `(2, 0)` (`12` FCC `A_3` `x 1`).
3. Exact `Z_4` glue bijection `z4Coset3 r = z4Coset5 r` with coset counts `{0: 52, 1: 64, 2: 60, 3: 64}`.
4. `L = 1` `4`-coset glued `D_5` Laplacian `l1FiberMat40 = 0`, and `240`-root fiber Laplacian `l1FiberQ240`
   has exact minimal polynomial `L * (L - 31/30) * (L - 16/15) = 0` and orthogonal eigenbasis
   `{0: 1, 31/30: 2, 16/15: 1}`. -/
theorem Q_E8_Quotient_Q_D5_Is_BCC_A3Star_With_Z4_Glue :
    (∀ i : Fin 3, ∀ j : Fin 5, pair8 (b3Vecs i) (b5Vecs j) = 0) ∧
    (G3_A3 * G3Inv4 = (4 : ℤ) • 1 ∧ G5_D5 * G5Inv4 = (4 : ℤ) • 1) ∧
    (∀ r ∈ rootList (k := 8) P8,
      projA3Q r + projD5Q r = intToRat8 r ∧ pairQ (projA3Q r) (projD5Q r) = 0 ∧
      pairQ (projA3Q r) (projA3Q r) + pairQ (projD5Q r) (projD5Q r) = 2 ∧
      z4Coset3 r = z4Coset5 r) ∧
    ((rootList (k := 8) P8).filter fun r => decide (v3_2 r ⬝ᵥ v3_2 r = 0 ∧ v5_2 r ⬝ᵥ v5_2 r = 8)).length = 40 ∧
    ((rootList (k := 8) P8).filter fun r => decide (v3_2 r ⬝ᵥ v3_2 r = 3 ∧ v5_2 r ⬝ᵥ v5_2 r = 5)).length = 128 ∧
    ((rootList (k := 8) P8).filter fun r => decide (v3_2 r ⬝ᵥ v3_2 r = 4 ∧ v5_2 r ⬝ᵥ v5_2 r = 4)).length = 60 ∧
    ((rootList (k := 8) P8).filter fun r => decide (v3_2 r ⬝ᵥ v3_2 r = 8 ∧ v5_2 r ⬝ᵥ v5_2 r = 0)).length = 12 ∧
    (let v3s_nn := ((rootList (k := 8) P8).filter fun r => decide (v3_2 r ⬝ᵥ v3_2 r = 3)).map v3_2
     let v3s_nnn := ((rootList (k := 8) P8).filter fun r => decide (v3_2 r ⬝ᵥ v3_2 r = 4)).map v3_2
     v3s_nn.dedup.length = 8 ∧ (∀ u ∈ v3s_nn.dedup, v3s_nn.count u = 16) ∧
     v3s_nnn.dedup.length = 6 ∧ (∀ u ∈ v3s_nnn.dedup, v3s_nnn.count u = 10)) ∧
    (((rootList (k := 8) P8).filter fun r => decide (z4Coset5 r = 0)).length = 52 ∧
     ((rootList (k := 8) P8).filter fun r => decide (z4Coset5 r = 1)).length = 64 ∧
     ((rootList (k := 8) P8).filter fun r => decide (z4Coset5 r = 2)).length = 60 ∧
     ((rootList (k := 8) P8).filter fun r => decide (z4Coset5 r = 3)).length = 64) ∧
    l1FiberMat40 = 0 ∧
    (l1FiberQ240 * (l1FiberQ240 - (31 / 30 : ℚ) • 1) * (l1FiberQ240 - (16 / 15 : ℚ) • 1) = 0 ∧
     l1FiberQ240 *ᵥ ![1, 1, 1, 1] = 0 ∧
     l1FiberQ240 *ᵥ ![1, 0, -1, 0] = (31 / 30 : ℚ) • ![1, 0, -1, 0] ∧
     l1FiberQ240 *ᵥ ![0, 1, 0, -1] = (31 / 30 : ℚ) • ![0, 1, 0, -1] ∧
     l1FiberQ240 *ᵥ ![1, -1, 1, -1] = (16 / 15 : ℚ) • ![1, -1, 1, -1]) := by
  have horth : ∀ i : Fin 3, ∀ j : Fin 5, pair8 (b3Vecs i) (b5Vecs j) = 0 := by decide +kernel
  have hinv : G3_A3 * G3Inv4 = (4 : ℤ) • 1 ∧ G5_D5 * G5Inv4 = (4 : ℤ) • 1 :=
    ⟨by decide +kernel, by decide +kernel⟩
  have h240_split : ∀ r ∈ rootList (k := 8) P8,
      projA3Q r + projD5Q r = intToRat8 r ∧ pairQ (projA3Q r) (projD5Q r) = 0 ∧
      pairQ (projA3Q r) (projA3Q r) + pairQ (projD5Q r) (projD5Q r) = 2 ∧
      z4Coset3 r = z4Coset5 r := by
    intro r hr
    obtain ⟨hs, ho, _, _, hq3, hq5, hc, _⟩ := proj_split_universal r
    have hr_norm : Physics.Billiard.Ten.q8 r = 2 := by
      have h : ∀ w ∈ rootList (k := 8) P8, Physics.Billiard.Ten.q8 w = 2 := by decide +kernel
      exact h r hr
    refine ⟨?_, ?_, ?_, hc⟩
    · ext k
      have hk := congrFun hs k
      simp only [projA3Q, projD5Q, intToRat8, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hk ⊢
      have hkq : (projA3_4 r k : ℚ) + (projD5_4 r k : ℚ) = 4 * (r k : ℚ) := by exact_mod_cast hk
      linarith
    · have hbil : pairQ (projA3Q r) (projD5Q r) =
          (1 / 16 : ℚ) * (pair8 (projA3_4 r) (projD5_4 r) : ℚ) := by
        rw [← pairQ_intToRat8 (projA3_4 r) (projD5_4 r)]
        simp only [pairQ, projA3Q, projD5Q, intToRat8, Matrix.mulVec, dotProduct, Fin.sum_univ_eight]
        ring
      rw [hbil, ho]; norm_num
    · have hbil3 : pairQ (projA3Q r) (projA3Q r) = (Physics.Billiard.Ten.q8 (projA3_4 r) : ℚ) / 16 := by
        rw [← Physics.Billiard.WebMotion.pair8_self, ← pairQ_intToRat8]
        simp only [pairQ, projA3Q, intToRat8, Matrix.mulVec, dotProduct, Fin.sum_univ_eight]
        ring
      have hbil5 : pairQ (projD5Q r) (projD5Q r) = (Physics.Billiard.Ten.q8 (projD5_4 r) : ℚ) / 16 := by
        rw [← Physics.Billiard.WebMotion.pair8_self, ← pairQ_intToRat8]
        simp only [pairQ, projD5Q, intToRat8, Matrix.mulVec, dotProduct, Fin.sum_univ_eight]
        ring
      have hsum8 : v3_2 r ⬝ᵥ v3_2 r + v5_2 r ⬝ᵥ v5_2 r = 8 := by
        have h4 : 4 * (v3_2 r ⬝ᵥ v3_2 r + v5_2 r ⬝ᵥ v5_2 r) = 16 * Physics.Billiard.Ten.q8 r := by
          rw [mul_add, ← hq3, ← hq5]
          have h16 := congrArg Physics.Billiard.Ten.q8 hs
          have hadd : Physics.Billiard.Ten.q8 (projA3_4 r + projD5_4 r) =
              Physics.Billiard.Ten.q8 (projA3_4 r) + 2 * pair8 (projA3_4 r) (projD5_4 r) + Physics.Billiard.Ten.q8 (projD5_4 r) :=
            Physics.Billiard.WebMotion.q8_add _ _
          have hsm : Physics.Billiard.Ten.q8 ((4 : ℤ) • r) = 16 * Physics.Billiard.Ten.q8 r := by
            simpa using Physics.Billiard.WebMotion.q8_add_smul 4 0 r r
          rw [hadd, ho, mul_zero, add_zero, hsm] at h16
          linarith
        rw [hr_norm] at h4; omega
      rw [hbil3, hbil5, hq3, hq5]
      have hsum8Q : ((v3_2 r ⬝ᵥ v3_2 r : ℤ) : ℚ) + ((v5_2 r ⬝ᵥ v5_2 r : ℤ) : ℚ) = 8 := by
        exact_mod_cast hsum8
      push_cast; linarith
  have h40 : ((rootList (k := 8) P8).filter fun r => decide (v3_2 r ⬝ᵥ v3_2 r = 0 ∧ v5_2 r ⬝ᵥ v5_2 r = 8)).length = 40 := by decide +kernel
  have h128 : ((rootList (k := 8) P8).filter fun r => decide (v3_2 r ⬝ᵥ v3_2 r = 3 ∧ v5_2 r ⬝ᵥ v5_2 r = 5)).length = 128 := by decide +kernel
  have h60 : ((rootList (k := 8) P8).filter fun r => decide (v3_2 r ⬝ᵥ v3_2 r = 4 ∧ v5_2 r ⬝ᵥ v5_2 r = 4)).length = 60 := by decide +kernel
  have h12 : ((rootList (k := 8) P8).filter fun r => decide (v3_2 r ⬝ᵥ v3_2 r = 8 ∧ v5_2 r ⬝ᵥ v5_2 r = 0)).length = 12 := by decide +kernel
  have hshells :
      let v3s_nn := ((rootList (k := 8) P8).filter fun r => decide (v3_2 r ⬝ᵥ v3_2 r = 3)).map v3_2
      let v3s_nnn := ((rootList (k := 8) P8).filter fun r => decide (v3_2 r ⬝ᵥ v3_2 r = 4)).map v3_2
      v3s_nn.dedup.length = 8 ∧ (∀ u ∈ v3s_nn.dedup, v3s_nn.count u = 16) ∧
      v3s_nnn.dedup.length = 6 ∧ (∀ u ∈ v3s_nnn.dedup, v3s_nnn.count u = 10) := by
    refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  have hglue :
      ((rootList (k := 8) P8).filter fun r => decide (z4Coset5 r = 0)).length = 52 ∧
      ((rootList (k := 8) P8).filter fun r => decide (z4Coset5 r = 1)).length = 64 ∧
      ((rootList (k := 8) P8).filter fun r => decide (z4Coset5 r = 2)).length = 60 ∧
      ((rootList (k := 8) P8).filter fun r => decide (z4Coset5 r = 3)).length = 64 := by
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  have hL40 : l1FiberMat40 = 0 := by decide +kernel
  have hL240_lit : l1FiberMat240 =
      ![![188, -64, -60, -64], ![-64, 188, -64, -60], ![-60, -64, 188, -64], ![-64, -60, -64, 188]] := by
    ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
  have hL240_int_min : l1FiberMat240 * (l1FiberMat240 - (248 : ℤ) • 1) * (l1FiberMat240 - (256 : ℤ) • 1) = 0 := by
    rw [hL240_lit]; decide
  have hL240_spec :
      l1FiberQ240 * (l1FiberQ240 - (31 / 30 : ℚ) • 1) * (l1FiberQ240 - (16 / 15 : ℚ) • 1) = 0 ∧
      l1FiberQ240 *ᵥ ![1, 1, 1, 1] = 0 ∧
      l1FiberQ240 *ᵥ ![1, 0, -1, 0] = (31 / 30 : ℚ) • ![1, 0, -1, 0] ∧
      l1FiberQ240 *ᵥ ![0, 1, 0, -1] = (31 / 30 : ℚ) • ![0, 1, 0, -1] ∧
      l1FiberQ240 *ᵥ ![1, -1, 1, -1] = (16 / 15 : ℚ) • ![1, -1, 1, -1] := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · let M : Matrix (Fin 4) (Fin 4) ℚ := l1FiberMat240.map Int.cast
      have hMQ : M * (M - (248 : ℚ) • 1) * (M - (256 : ℚ) • 1) = 0 := by
        ext i j
        have h := congrFun (congrFun hL240_int_min i) j
        simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
          Matrix.map_apply, Matrix.zero_apply, smul_eq_mul, M] at h ⊢
        exact_mod_cast h
      have h1 : l1FiberQ240 - (31 / 30 : ℚ) • 1 = (1 / 240 : ℚ) • (M - (248 : ℚ) • 1) := by
        simp only [l1FiberQ240, M, smul_sub, smul_smul]; norm_num
      have h2 : l1FiberQ240 - (16 / 15 : ℚ) • 1 = (1 / 240 : ℚ) • (M - (256 : ℚ) • 1) := by
        simp only [l1FiberQ240, M, smul_sub, smul_smul]; norm_num
      change ((1 / 240 : ℚ) • M) * (l1FiberQ240 - (31 / 30 : ℚ) • 1) *
          (l1FiberQ240 - (16 / 15 : ℚ) • 1) = 0
      rw [h1, h2]
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hMQ, smul_zero]
    · ext i
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, l1FiberQ240, Matrix.smul_apply,
        Matrix.map_apply, smul_eq_mul]
      rw [hL240_lit]
      fin_cases i <;> simp <;> norm_num
    · ext i
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, l1FiberQ240, Matrix.smul_apply,
        Matrix.map_apply, smul_eq_mul]
      rw [hL240_lit]
      fin_cases i <;> simp <;> norm_num
    · ext i
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, l1FiberQ240, Matrix.smul_apply,
        Matrix.map_apply, smul_eq_mul]
      rw [hL240_lit]
      fin_cases i <;> simp <;> norm_num
    · ext i
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, l1FiberQ240, Matrix.smul_apply,
        Matrix.map_apply, smul_eq_mul]
      rw [hL240_lit]
      fin_cases i <;> simp <;> norm_num
  exact ⟨horth, hinv, h240_split, h40, h128, h60, h12, hshells, hglue, hL40, hL240_spec⟩

/-! ## §8 `120 -> 36` Frobenius Frame `T_36`, Quartic Spherical `4`-Design, and `27` Spatial `TT` Modes (`CRY-401`, Read AG) -/

def posRootsList8 : List (Fin 8 → ℤ) := P8.map (toFun (k := 8))

theorem posRootsList8_len : posRootsList8.length = 120 := by decide

def posRoot8 (e : Fin 120) : Fin 8 → ℤ := posRootsList8.getD e.val 0

theorem finRange_posRoot8 : (List.finRange 120).map posRoot8 = posRootsList8 := by
  apply List.ext_getElem
  · simp [posRootsList8_len]
  · intro i hi1 hi2
    simp only [List.getElem_map, List.getElem_finRange, posRoot8, Fin.val_cast]
    exact List.getD_eq_getElem _ _ hi2

/-- Canonical `36` Voigt pairs `(i, j)` in `Sym^2(ℝ^8)`: `0..7` diagonal `(i, i)`, `8..35` upper `i < j`. -/
def voigt8List : List (Fin 8 × Fin 8) :=
  (List.finRange 8).map (fun i => (i, i)) ++
  (List.finRange 8).flatMap fun i =>
    ((List.finRange 8).filter fun j => i.val < j.val).map fun j => (i, j)

theorem voigt8List_len : voigt8List.length = 36 := by decide

def voigt8 (a : Fin 36) : Fin 8 × Fin 8 := voigt8List.getD a.val (0, 0)

noncomputable def frobScale8 (a : Fin 36) : ℝ := if a.val < 8 then 1 else Real.sqrt 2

noncomputable def B_Frob120 : Matrix (Fin 36) (Fin 120) ℝ :=
  Matrix.of fun a e =>
    let u := toWire2 (posRoot8 e)
    let p := voigt8 a
    (frobScale8 a / 4) * ((u p.1 * u p.2 : ℤ) : ℝ)

def G120_mat : Matrix (Fin 120) (Fin 120) ℝ :=
  Matrix.of fun e f => ((pair8 (posRoot8 e) (posRoot8 f) : ℤ) : ℝ) ^ 2

def T36_int : Matrix (Fin 36) (Fin 36) ℤ :=
  Matrix.of fun a b =>
    if a.val < 8 ∧ b.val < 8 then (if a = b then 18 else 6)
    else if 8 ≤ a.val ∧ 8 ≤ b.val ∧ a = b then 12
    else 0

def T36_mat : Matrix (Fin 36) (Fin 36) ℝ := T36_int.map Int.cast

def T36_Q : Matrix (Fin 36) (Fin 36) ℚ := T36_int.map Int.cast

private lemma perm_filter_part {α : Type*} (p : α → Bool) :
    ∀ l : List α, l.Perm (l.filter p ++ l.filter fun x => !p x)
  | [] => .nil
  | x :: xs => by
      cases hx : p x
      · simp only [List.filter_cons, hx, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
        exact ((perm_filter_part p xs).cons x).trans List.perm_middle.symm
      · simp only [List.filter_cons, hx, ↓reduceIte, Bool.not_true, List.cons_append]
        exact (perm_filter_part p xs).cons x

private lemma toWire2_neg (r : Fin 8 → ℤ) : toWire2 (-r) = -toWire2 r := by
  ext i; fin_cases i <;> simp [toWire2] <;> ring

private lemma list_sum_map_const_mul {α : Type*} (L : List α) (c : ℝ) (f : α → ℝ) :
    (L.map fun x => c * f x).sum = c * (L.map f).sum := by
  induction L with | nil => simp | cons x xs ih => simp [ih]; ring

private lemma list_sum_map_add {α : Type*} (L : List α) (f g : α → ℝ) :
    (L.map fun x => f x + g x).sum = (L.map f).sum + (L.map g).sum := by
  induction L with | nil => simp | cons x xs ih => simp [ih]; ring

private lemma list_sum_map_sub {α : Type*} (L : List α) (f g : α → ℝ) :
    (L.map fun x => f x - g x).sum = (L.map f).sum - (L.map g).sum := by
  induction L with | nil => simp | cons x xs ih => simp [ih]; ring

private lemma list_mul_256_pow4 (v : Fin 8 → ℝ) :
    ∀ L : List (Fin 8 → ℤ),
      256 * (L.map fun r => (pair8R v r) ^ 4).sum =
        (L.map fun r => (dotW (toWire2R v) (toWire2 r)) ^ 4).sum
  | [] => by simp
  | r :: rs => by
      simp only [List.map_cons, List.sum_cons, mul_add, list_mul_256_pow4 v rs]
      congr 1
      have h4 : 256 * (pair8R v r) ^ 4 = (4 * pair8R v r) ^ 4 := by ring
      rw [h4, four_mul_pair8R_eq_wire]; rfl

private lemma list_sum_map_poly2 (L : List (Fin 8 → ℤ)) (x y : Fin 8) (c0 c1 : ℝ) :
    (L.map fun r => (c0 * (toWire2 r x : ℝ) + c1 * (toWire2 r y : ℝ)) ^ 4).sum =
      c0 ^ 4 * (L.map fun r => (toWire2 r x : ℝ) ^ 4).sum +
      4 * c0 ^ 3 * c1 * (L.map fun r => (toWire2 r x : ℝ) ^ 3 * (toWire2 r y : ℝ)).sum +
      6 * c0 ^ 2 * c1 ^ 2 * (L.map fun r => (toWire2 r x : ℝ) ^ 2 * (toWire2 r y : ℝ) ^ 2).sum +
      4 * c0 * c1 ^ 3 * (L.map fun r => (toWire2 r x : ℝ) * (toWire2 r y : ℝ) ^ 3).sum +
      c1 ^ 4 * (L.map fun r => (toWire2 r y : ℝ) ^ 4).sum := by
  induction L with | nil => simp | cons r rs ih => simp only [List.map_cons, List.sum_cons, ih]; ring

private lemma list_sum_map_hid3 (L : List (Fin 8 → ℤ)) (x y z : Fin 8) :
    (L.map fun r =>
      (((toWire2 r x : ℝ) + (toWire2 r y : ℝ) + (toWire2 r z : ℝ)) ^ 4 -
       ((toWire2 r x : ℝ) + (toWire2 r y : ℝ) - (toWire2 r z : ℝ)) ^ 4 -
       ((toWire2 r x : ℝ) - (toWire2 r y : ℝ) + (toWire2 r z : ℝ)) ^ 4 +
       ((toWire2 r x : ℝ) - (toWire2 r y : ℝ) - (toWire2 r z : ℝ)) ^ 4)).sum =
      48 * (L.map fun r => (toWire2 r x : ℝ) ^ 2 * (toWire2 r y : ℝ) * (toWire2 r z : ℝ)).sum +
      16 * (L.map fun r => (toWire2 r y : ℝ) ^ 3 * (toWire2 r z : ℝ)).sum +
      16 * (L.map fun r => (toWire2 r z : ℝ) ^ 3 * (toWire2 r y : ℝ)).sum := by
  induction L with | nil => simp | cons r rs ih => simp only [List.map_cons, List.sum_cons, ih]; ring

private lemma list_sum_map_hid4 (L : List (Fin 8 → ℤ)) (w x y z : Fin 8) :
    192 * (L.map fun r => (toWire2 r w : ℝ) * (toWire2 r x : ℝ) *
        (toWire2 r y : ℝ) * (toWire2 r z : ℝ)).sum =
      (L.map fun r => ((toWire2 r w : ℝ) + (toWire2 r x : ℝ) + (toWire2 r y : ℝ) + (toWire2 r z : ℝ)) ^ 4).sum -
      (L.map fun r => ((toWire2 r w : ℝ) + (toWire2 r x : ℝ) + (toWire2 r y : ℝ) - (toWire2 r z : ℝ)) ^ 4).sum -
      (L.map fun r => ((toWire2 r w : ℝ) + (toWire2 r x : ℝ) - (toWire2 r y : ℝ) + (toWire2 r z : ℝ)) ^ 4).sum +
      (L.map fun r => ((toWire2 r w : ℝ) + (toWire2 r x : ℝ) - (toWire2 r y : ℝ) - (toWire2 r z : ℝ)) ^ 4).sum -
      (L.map fun r => ((toWire2 r w : ℝ) - (toWire2 r x : ℝ) + (toWire2 r y : ℝ) + (toWire2 r z : ℝ)) ^ 4).sum +
      (L.map fun r => ((toWire2 r w : ℝ) - (toWire2 r x : ℝ) + (toWire2 r y : ℝ) - (toWire2 r z : ℝ)) ^ 4).sum +
      (L.map fun r => ((toWire2 r w : ℝ) - (toWire2 r x : ℝ) - (toWire2 r y : ℝ) + (toWire2 r z : ℝ)) ^ 4).sum -
      (L.map fun r => ((toWire2 r w : ℝ) - (toWire2 r x : ℝ) - (toWire2 r y : ℝ) - (toWire2 r z : ℝ)) ^ 4).sum := by
  induction L with
  | nil => simp
  | cons r rs ih =>
      rw [List.map_cons, List.sum_cons, mul_add, ih]
      simp only [List.map_cons, List.sum_cons]
      ring

private lemma P_pos_wire_eq (a : Fin 8 → ℝ) :
    (posRootsList8.map fun r => (dotW a (toWire2 r)) ^ 4).sum =
      288 * (∑ k : Fin 8, a k ^ 2) ^ 2 := by
  have h1 : ((rootList (k := 8) P8).map fun r => (dotW a (toWire2 r)) ^ 4).sum =
      2 * (posRootsList8.map fun r => (dotW a (toWire2 r)) ^ 4).sum := by
    change ((P8.map (toFun (k := 8)) ++ P8.map fun l => -(toFun (k := 8) l)).map
      fun r => (dotW a (toWire2 r)) ^ 4).sum = _
    rw [List.map_append, List.sum_append, List.map_map]
    have hneg_eq : (P8.map fun l => (dotW a (toWire2 (-(toFun (k := 8) l)))) ^ 4) =
        P8.map fun l => (dotW a (toWire2 (toFun (k := 8) l))) ^ 4 := by
      refine List.map_congr_left fun l _ => ?_
      rw [toWire2_neg]
      have hd : dotW a (-toWire2 (toFun (k := 8) l)) = -dotW a (toWire2 (toFun (k := 8) l)) := by
        simp [dotW, Finset.sum_neg_distrib]
      rw [hd]; ring
    change (posRootsList8.map fun r => (dotW a (toWire2 r)) ^ 4).sum +
        (P8.map fun l => (dotW a (toWire2 (-(toFun (k := 8) l)))) ^ 4).sum = _
    rw [hneg_eq]
    change (posRootsList8.map fun r => (dotW a (toWire2 r)) ^ 4).sum +
        (posRootsList8.map fun r => (dotW a (toWire2 r)) ^ 4).sum = _
    ring
  have hp : List.Perm (rootList (k := 8) P8) (pfMinusRoots ++ pfPlusRoots) := by
    have h := perm_filter_part (fun r : Fin 8 → ℤ => decide (r 5 % 2 ≠ 0)) (rootList (k := 8) P8)
    have hpred : (fun r : Fin 8 → ℤ => !decide (r 5 % 2 ≠ 0)) =
        (fun r : Fin 8 → ℤ => decide (r 5 % 2 = 0)) := funext fun r => by
      by_cases hr : r 5 % 2 = 0 <;> simp [hr]
    have hcompl : (rootList (k := 8) P8).filter (fun r => !decide (r 5 % 2 ≠ 0)) = pfPlusRoots := by
      rw [hpred]; rfl
    rwa [hcompl] at h
  have h240 : ((rootList (k := 8) P8).map fun r => (dotW a (toWire2 r)) ^ 4).sum =
      576 * (∑ k : Fin 8, a k ^ 2) ^ 2 := by
    have hp_sum := (hp.map (fun r => (dotW a (toWire2 r)) ^ 4)).sum_eq
    rw [hp_sum, List.map_append, List.sum_append]
    have hm := (perm_pfMinus_wire.map (fun u => (dotW a u) ^ 4)).sum_eq
    have hpl := (perm_pfPlus_wire.map (fun u => (dotW a u) ^ 4)).sum_eq
    simp only [List.map_map, Function.comp_def] at hm hpl
    rw [hm, hpl, List.map_append, List.sum_append, List.map_append, List.sum_append]
    rw [sum_famMInt_pow4, sum_famEvenHalf_pow4, sum_famPInt_pow4, sum_famOddHalf_pow4]
    simp only [Fin.sum_univ_eight]
    ring
  linarith

/-- Exact quartic isotropicity on the `120` positive roots (spherical `4`-design; degree-6 `7`-design not proved here). -/
theorem posRoots120_quartic_isotropic (v : Fin 8 → ℝ) :
    (posRootsList8.map fun r => (pair8R v r) ^ 4).sum = 18 * (q8R v) ^ 2 := by
  rw [← mul_left_cancel_iff_of_pos (by norm_num : (0 : ℝ) < 256)]
  rw [list_mul_256_pow4 v posRootsList8, P_pos_wire_eq, ← four_mul_q8R_eq_wire]
  ring

/-- Polarization of `P_pos_wire_eq`: exact `4`-index wire moment sum over `120` positive roots! -/
theorem posWire120_moment4 (i j k l : Fin 8) :
    (posRootsList8.map fun r =>
      (toWire2 r i : ℝ) * (toWire2 r j : ℝ) * (toWire2 r k : ℝ) * (toWire2 r l : ℝ)).sum =
    if i = j ∧ j = k ∧ k = l then 288
    else if (i = j ∧ k = l) ∨ (i = k ∧ j = l) ∨ (i = l ∧ j = k) then 96
    else 0 := by
  have hQ_e : ∀ (a : Fin 8 → ℝ),
      (posRootsList8.map fun r => (dotW a (toWire2 r)) ^ 4).sum = 288 * (∑ m : Fin 8, a m ^ 2) ^ 2 :=
    P_pos_wire_eq
  -- Step 1: single index a = e_x gives sum u_x^4 = 288
  have h_iiii : ∀ x : Fin 8,
      (posRootsList8.map fun r => (toWire2 r x : ℝ) ^ 4).sum = 288 := by
    intro x
    have h := hQ_e (Pi.single x 1)
    have hL : (posRootsList8.map fun r => (dotW (Pi.single x (1 : ℝ)) (toWire2 r)) ^ 4).sum =
        (posRootsList8.map fun r => (toWire2 r x : ℝ) ^ 4).sum := by
      congr 1; refine List.map_congr_left fun r _ => ?_
      have hd : dotW (Pi.single x (1 : ℝ)) (toWire2 r) = (toWire2 r x : ℝ) := by
        simp [dotW, Pi.single_apply, Finset.sum_ite_eq']
      rw [hd]
    have hR : (∑ m : Fin 8, ((Pi.single x (1 : ℝ) : Fin 8 → ℝ) m) ^ 2) = 1 := by
      simp [Pi.single_apply]
    rw [hL, hR] at h; linarith
  -- Step 2: two distinct indices x != y give sum u_x^2 u_y^2 = 96 and sum u_x^3 u_y = 0
  have h_2var : ∀ x y : Fin 8, x ≠ y →
      (posRootsList8.map fun r => (toWire2 r x : ℝ) ^ 2 * (toWire2 r y : ℝ) ^ 2).sum = 96 ∧
      (posRootsList8.map fun r => (toWire2 r x : ℝ) ^ 3 * (toWire2 r y : ℝ)).sum = 0 := by
    intro x y hxy
    have heval : ∀ c0 c1 : ℝ,
        (posRootsList8.map fun r => (c0 * (toWire2 r x : ℝ) + c1 * (toWire2 r y : ℝ)) ^ 4).sum =
          288 * (c0 ^ 2 + c1 ^ 2) ^ 2 := by
      intro c0 c1
      let v2 : Fin 8 → ℝ := c0 • Pi.single x 1 + c1 • Pi.single y 1
      have h := hQ_e v2
      have hL : (posRootsList8.map fun r => (dotW v2 (toWire2 r)) ^ 4).sum =
          (posRootsList8.map fun r => (c0 * (toWire2 r x : ℝ) + c1 * (toWire2 r y : ℝ)) ^ 4).sum := by
        congr 1; refine List.map_congr_left fun r _ => ?_
        have hd : dotW v2 (toWire2 r) =
            c0 * (toWire2 r x : ℝ) + c1 * (toWire2 r y : ℝ) := by
          simp [v2, dotW, Pi.single_apply, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq']
        rw [hd]
      have hR : (∑ m : Fin 8, (v2 m) ^ 2) = c0 ^ 2 + c1 ^ 2 := by
        have hterm : ∀ m : Fin 8, (v2 m) ^ 2 =
            (if m = x then c0 ^ 2 else 0) + (if m = y then c1 ^ 2 else 0) := by
          intro m
          by_cases hmx : m = x
          · subst hmx; simp [v2, hxy]
          · by_cases hmy : m = y
            · subst hmy; simp [v2, Ne.symm hxy]
            · simp [v2, hmx, hmy]
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [hL, hR] at h; exact h
    have hp1 := heval 1 1; rw [list_sum_map_poly2, h_iiii x, h_iiii y] at hp1
    have hm1 := heval 1 (-1); rw [list_sum_map_poly2, h_iiii x, h_iiii y] at hm1
    have hp2 := heval 2 1; rw [list_sum_map_poly2, h_iiii x, h_iiii y] at hp2
    have hm2 := heval 2 (-1); rw [list_sum_map_poly2, h_iiii x, h_iiii y] at hm2
    norm_num at hp1 hm1 hp2 hm2
    exact ⟨by linarith, by linarith⟩
  -- Step 3: three distinct indices x, y, z give sum u_x^2 u_y u_z = 0
  have h_3var : ∀ x y z : Fin 8, x ≠ y → x ≠ z → y ≠ z →
      (posRootsList8.map fun r => (toWire2 r x : ℝ) ^ 2 * (toWire2 r y : ℝ) * (toWire2 r z : ℝ)).sum = 0 := by
    intro x y z hxy hxz hyz
    have heval3 : ∀ s1 s2 : ℝ, (s1 = 1 ∨ s1 = -1) → (s2 = 1 ∨ s2 = -1) →
        (posRootsList8.map fun r => ((toWire2 r x : ℝ) + s1 * (toWire2 r y : ℝ) + s2 * (toWire2 r z : ℝ)) ^ 4).sum =
          288 * 9 := by
      intro s1 s2 hs1 hs2
      have hs1_sq : s1 ^ 2 = 1 := by rcases hs1 with rfl | rfl <;> norm_num
      have hs2_sq : s2 ^ 2 = 1 := by rcases hs2 with rfl | rfl <;> norm_num
      let v3 : Fin 8 → ℝ := Pi.single x 1 + s1 • Pi.single y 1 + s2 • Pi.single z 1
      have h := hQ_e v3
      have hL : (posRootsList8.map fun r => (dotW v3 (toWire2 r)) ^ 4).sum =
          (posRootsList8.map fun r => ((toWire2 r x : ℝ) + s1 * (toWire2 r y : ℝ) + s2 * (toWire2 r z : ℝ)) ^ 4).sum := by
        congr 1; refine List.map_congr_left fun r _ => ?_
        have hd : dotW v3 (toWire2 r) =
            (toWire2 r x : ℝ) + s1 * (toWire2 r y : ℝ) + s2 * (toWire2 r z : ℝ) := by
          simp [v3, dotW, Pi.single_apply, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq']
        rw [hd]
      have hR : (∑ m : Fin 8, (v3 m) ^ 2) = 3 := by
        have hterm : ∀ m : Fin 8, (v3 m) ^ 2 =
            (if m = x then 1 else 0) + (if m = y then 1 else 0) + (if m = z then 1 else 0) := by
          intro m
          by_cases hmx : m = x
          · subst hmx; simp [v3, hxy, hxz]
          · by_cases hmy : m = y
            · subst hmy; simp [v3, Ne.symm hxy, hyz, hs1_sq]
            · by_cases hmz : m = z
              · subst hmz; simp [v3, Ne.symm hxz, Ne.symm hyz, hs2_sq]
              · simp [v3, hmx, hmy, hmz]
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        norm_num
      rw [hL, hR] at h; linarith
    have hpp := heval3 1 1 (Or.inl rfl) (Or.inl rfl)
    have hpm := heval3 1 (-1) (Or.inl rfl) (Or.inr rfl)
    have hmp := heval3 (-1) 1 (Or.inr rfl) (Or.inl rfl)
    have hmm := heval3 (-1) (-1) (Or.inr rfl) (Or.inr rfl)
    simp only [one_mul, neg_one_mul] at hpp hpm hmp hmm
    have hid := list_sum_map_hid3 posRootsList8 x y z
    rw [list_sum_map_add, list_sum_map_sub, list_sum_map_sub] at hid
    simp only [show ∀ a b : ℝ, a + -b = a - b by intros; ring] at hpm hmp hmm
    rw [hpp, hpm, hmp, hmm, (h_2var y z hyz).2, (h_2var z y hyz.symm).2] at hid
    linarith
  -- Step 4: four distinct indices w, x, y, z give sum u_w u_x u_y u_z = 0
  have h_4var : ∀ w x y z : Fin 8,
      w ≠ x → w ≠ y → w ≠ z → x ≠ y → x ≠ z → y ≠ z →
      (posRootsList8.map fun r => (toWire2 r w : ℝ) * (toWire2 r x : ℝ) * (toWire2 r y : ℝ) * (toWire2 r z : ℝ)).sum = 0 := by
    intro w x y z hwx hwy hwz hxy hxz hyz
    have heval4 : ∀ s0 s1 s2 : ℝ, (s0 = 1 ∨ s0 = -1) → (s1 = 1 ∨ s1 = -1) → (s2 = 1 ∨ s2 = -1) →
        (posRootsList8.map fun r => ((toWire2 r w : ℝ) + s0 * (toWire2 r x : ℝ) +
          s1 * (toWire2 r y : ℝ) + s2 * (toWire2 r z : ℝ)) ^ 4).sum = 288 * 16 := by
      intro s0 s1 s2 hs0 hs1 hs2
      have hs0_sq : s0 ^ 2 = 1 := by rcases hs0 with rfl | rfl <;> norm_num
      have hs1_sq : s1 ^ 2 = 1 := by rcases hs1 with rfl | rfl <;> norm_num
      have hs2_sq : s2 ^ 2 = 1 := by rcases hs2 with rfl | rfl <;> norm_num
      let v4 : Fin 8 → ℝ := Pi.single w 1 + s0 • Pi.single x 1 + s1 • Pi.single y 1 + s2 • Pi.single z 1
      have h := hQ_e v4
      have hL : (posRootsList8.map fun r => (dotW v4 (toWire2 r)) ^ 4).sum =
          (posRootsList8.map fun r => ((toWire2 r w : ℝ) + s0 * (toWire2 r x : ℝ) +
          s1 * (toWire2 r y : ℝ) + s2 * (toWire2 r z : ℝ)) ^ 4).sum := by
        congr 1; refine List.map_congr_left fun r _ => ?_
        have hd : dotW v4 (toWire2 r) =
            (toWire2 r w : ℝ) + s0 * (toWire2 r x : ℝ) + s1 * (toWire2 r y : ℝ) + s2 * (toWire2 r z : ℝ) := by
          simp [v4, dotW, Pi.single_apply, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq']
        rw [hd]
      have hR : (∑ m : Fin 8, (v4 m) ^ 2) = 4 := by
        have hterm : ∀ m : Fin 8, (v4 m) ^ 2 =
            (if m = w then 1 else 0) + (if m = x then 1 else 0) +
            (if m = y then 1 else 0) + (if m = z then 1 else 0) := by
          intro m
          by_cases hmw : m = w
          · subst hmw; simp [v4, hwx, hwy, hwz]
          · by_cases hmx : m = x
            · subst hmx; simp [v4, Ne.symm hwx, hxy, hxz, hs0_sq]
            · by_cases hmy : m = y
              · subst hmy; simp [v4, Ne.symm hwy, Ne.symm hxy, hyz, hs1_sq]
              · by_cases hmz : m = z
                · subst hmz; simp [v4, Ne.symm hwz, Ne.symm hxz, Ne.symm hyz, hs2_sq]
                · simp [v4, hmw, hmx, hmy, hmz]
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        norm_num
      rw [hL, hR] at h; linarith
    have hppp := heval4 1 1 1 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
    have hppm := heval4 1 1 (-1) (Or.inl rfl) (Or.inl rfl) (Or.inr rfl)
    have hpmp := heval4 1 (-1) 1 (Or.inl rfl) (Or.inr rfl) (Or.inl rfl)
    have hpmm := heval4 1 (-1) (-1) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl)
    have hmpp := heval4 (-1) 1 1 (Or.inr rfl) (Or.inl rfl) (Or.inl rfl)
    have hmpm := heval4 (-1) 1 (-1) (Or.inr rfl) (Or.inl rfl) (Or.inr rfl)
    have hmmp := heval4 (-1) (-1) 1 (Or.inr rfl) (Or.inr rfl) (Or.inl rfl)
    have hmmm := heval4 (-1) (-1) (-1) (Or.inr rfl) (Or.inr rfl) (Or.inr rfl)
    simp only [one_mul, neg_one_mul] at hppp hppm hpmp hpmm hmpp hmpm hmmp hmmm
    simp only [show ∀ a b : ℝ, a + -b = a - b by intros; ring] at hppm hpmp hpmm hmpp hmpm hmmp hmmm
    have hid := list_sum_map_hid4 posRootsList8 w x y z
    rw [hppp, hppm, hpmp, hpmm, hmpp, hmpm, hmmp, hmmm] at hid
    linarith
  -- Step 5: explicit 15-leaf Bell(4) partition tree (zero metavariable ambiguity!)
  by_cases hij : i = j
  · subst hij
    by_cases hik : i = k
    · subst hik
      by_cases hil : i = l
      · subst hil
        have hp : (posRootsList8.map fun r => (toWire2 r i : ℝ) * (toWire2 r i : ℝ) *
            (toWire2 r i : ℝ) * (toWire2 r i : ℝ)).sum =
            (posRootsList8.map fun r => (toWire2 r i : ℝ) ^ 4).sum := by
          congr 1; refine List.map_congr_left fun r _ => by ring
        rw [hp, h_iiii i]; simp
      · have hp : (posRootsList8.map fun r => (toWire2 r i : ℝ) * (toWire2 r i : ℝ) *
            (toWire2 r i : ℝ) * (toWire2 r l : ℝ)).sum =
            (posRootsList8.map fun r => (toWire2 r i : ℝ) ^ 3 * (toWire2 r l : ℝ)).sum := by
          congr 1; refine List.map_congr_left fun r _ => by ring
        rw [hp, (h_2var i l hil).2]; simp [hil]
    · by_cases hil : i = l
      · subst hil
        have hp : (posRootsList8.map fun r => (toWire2 r i : ℝ) * (toWire2 r i : ℝ) *
            (toWire2 r k : ℝ) * (toWire2 r i : ℝ)).sum =
            (posRootsList8.map fun r => (toWire2 r i : ℝ) ^ 3 * (toWire2 r k : ℝ)).sum := by
          congr 1; refine List.map_congr_left fun r _ => by ring
        rw [hp, (h_2var i k hik).2]; simp [hik, Ne.symm hik]
      · by_cases hkl : k = l
        · subst hkl
          have hp : (posRootsList8.map fun r => (toWire2 r i : ℝ) * (toWire2 r i : ℝ) *
              (toWire2 r k : ℝ) * (toWire2 r k : ℝ)).sum =
              (posRootsList8.map fun r => (toWire2 r i : ℝ) ^ 2 * (toWire2 r k : ℝ) ^ 2).sum := by
            congr 1; refine List.map_congr_left fun r _ => by ring
          rw [hp, (h_2var i k hik).1]; simp [hik]
        · have hp : (posRootsList8.map fun r => (toWire2 r i : ℝ) * (toWire2 r i : ℝ) *
              (toWire2 r k : ℝ) * (toWire2 r l : ℝ)).sum =
              (posRootsList8.map fun r => (toWire2 r i : ℝ) ^ 2 * (toWire2 r k : ℝ) * (toWire2 r l : ℝ)).sum := by
            congr 1; refine List.map_congr_left fun r _ => by ring
          rw [hp, h_3var i k l hik hil hkl]; simp [hik, hil, hkl]
  · by_cases hik : i = k
    · subst hik
      by_cases hil : i = l
      · subst hil
        have hp : (posRootsList8.map fun r => (toWire2 r i : ℝ) * (toWire2 r j : ℝ) *
            (toWire2 r i : ℝ) * (toWire2 r i : ℝ)).sum =
            (posRootsList8.map fun r => (toWire2 r i : ℝ) ^ 3 * (toWire2 r j : ℝ)).sum := by
          congr 1; refine List.map_congr_left fun r _ => by ring
        rw [hp, (h_2var i j hij).2]; simp [hij, Ne.symm hij]
      · by_cases hjl : j = l
        · subst hjl
          have hp : (posRootsList8.map fun r => (toWire2 r i : ℝ) * (toWire2 r j : ℝ) *
              (toWire2 r i : ℝ) * (toWire2 r j : ℝ)).sum =
              (posRootsList8.map fun r => (toWire2 r i : ℝ) ^ 2 * (toWire2 r j : ℝ) ^ 2).sum := by
            congr 1; refine List.map_congr_left fun r _ => by ring
          rw [hp, (h_2var i j hij).1]; simp [hij]
        · have hp : (posRootsList8.map fun r => (toWire2 r i : ℝ) * (toWire2 r j : ℝ) *
              (toWire2 r i : ℝ) * (toWire2 r l : ℝ)).sum =
              (posRootsList8.map fun r => (toWire2 r i : ℝ) ^ 2 * (toWire2 r j : ℝ) * (toWire2 r l : ℝ)).sum := by
            congr 1; refine List.map_congr_left fun r _ => by ring
          rw [hp, h_3var i j l hij hil hjl]; simp [hij, hil, hjl]
    · by_cases hil : i = l
      · subst hil
        by_cases hjk : j = k
        · subst hjk
          have hp : (posRootsList8.map fun r => (toWire2 r i : ℝ) * (toWire2 r j : ℝ) *
              (toWire2 r j : ℝ) * (toWire2 r i : ℝ)).sum =
              (posRootsList8.map fun r => (toWire2 r i : ℝ) ^ 2 * (toWire2 r j : ℝ) ^ 2).sum := by
            congr 1; refine List.map_congr_left fun r _ => by ring
          rw [hp, (h_2var i j hij).1]; simp [hij]
        · have hp : (posRootsList8.map fun r => (toWire2 r i : ℝ) * (toWire2 r j : ℝ) *
              (toWire2 r k : ℝ) * (toWire2 r i : ℝ)).sum =
              (posRootsList8.map fun r => (toWire2 r i : ℝ) ^ 2 * (toWire2 r j : ℝ) * (toWire2 r k : ℝ)).sum := by
            congr 1; refine List.map_congr_left fun r _ => by ring
          rw [hp, h_3var i j k hij hik hjk]; simp [hij, hik, hjk]
      · by_cases hjk : j = k
        · subst hjk
          by_cases hjl : j = l
          · subst hjl
            have hp : (posRootsList8.map fun r => (toWire2 r i : ℝ) * (toWire2 r j : ℝ) *
                (toWire2 r j : ℝ) * (toWire2 r j : ℝ)).sum =
                (posRootsList8.map fun r => (toWire2 r j : ℝ) ^ 3 * (toWire2 r i : ℝ)).sum := by
              congr 1; refine List.map_congr_left fun r _ => by ring
            rw [hp, (h_2var j i (Ne.symm hij)).2]; simp [hij]
          · have hp : (posRootsList8.map fun r => (toWire2 r i : ℝ) * (toWire2 r j : ℝ) *
                (toWire2 r j : ℝ) * (toWire2 r l : ℝ)).sum =
                (posRootsList8.map fun r => (toWire2 r j : ℝ) ^ 2 * (toWire2 r i : ℝ) * (toWire2 r l : ℝ)).sum := by
              congr 1; refine List.map_congr_left fun r _ => by ring
            rw [hp, h_3var j i l (Ne.symm hij) hjl hil]; simp [hij, hil, hjl]
        · by_cases hjl : j = l
          · subst hjl
            have hp : (posRootsList8.map fun r => (toWire2 r i : ℝ) * (toWire2 r j : ℝ) *
                (toWire2 r k : ℝ) * (toWire2 r j : ℝ)).sum =
                (posRootsList8.map fun r => (toWire2 r j : ℝ) ^ 2 * (toWire2 r i : ℝ) * (toWire2 r k : ℝ)).sum := by
              congr 1; refine List.map_congr_left fun r _ => by ring
            rw [hp, h_3var j i k (Ne.symm hij) hjk hik]; simp [hij, hik, hjk]
          · by_cases hkl : k = l
            · subst hkl
              have hp : (posRootsList8.map fun r => (toWire2 r i : ℝ) * (toWire2 r j : ℝ) *
                  (toWire2 r k : ℝ) * (toWire2 r k : ℝ)).sum =
                  (posRootsList8.map fun r => (toWire2 r k : ℝ) ^ 2 * (toWire2 r i : ℝ) * (toWire2 r j : ℝ)).sum := by
                congr 1; refine List.map_congr_left fun r _ => by ring
              rw [hp, h_3var k i j (Ne.symm hik) (Ne.symm hjk) hij]; simp [hij, hik, hjk]
            · rw [h_4var i j k l hij hik hil hjk hjl hkl]; simp [hij, hik, hil, hjk, hjl, hkl]

theorem BFrob_mul_transpose : B_Frob120 * B_Frob120ᵀ = T36_mat := by
  ext a b
  rw [Matrix.mul_apply, Fin.sum_univ_def]
  simp only [B_Frob120, Matrix.transpose_apply, Matrix.of_apply, T36_mat, T36_int, Matrix.map_apply]
  have hmap : ((List.finRange 120).map fun e =>
      (frobScale8 a / 4 * ((toWire2 (posRoot8 e) (voigt8 a).1 * toWire2 (posRoot8 e) (voigt8 a).2 : ℤ) : ℝ)) *
      (frobScale8 b / 4 * ((toWire2 (posRoot8 e) (voigt8 b).1 * toWire2 (posRoot8 e) (voigt8 b).2 : ℤ) : ℝ))) =
      posRootsList8.map fun r =>
      (frobScale8 a / 4 * ((toWire2 r (voigt8 a).1 * toWire2 r (voigt8 a).2 : ℤ) : ℝ)) *
      (frobScale8 b / 4 * ((toWire2 r (voigt8 b).1 * toWire2 r (voigt8 b).2 : ℤ) : ℝ)) := by
    rw [← finRange_posRoot8, List.map_map]; rfl
  rw [hmap]
  have hfrob : ∀ x : Fin 36, frobScale8 x * frobScale8 x = if x.val < 8 then 1 else 2 := by
    intro x; unfold frobScale8
    split_ifs
    · ring
    · exact Real.mul_self_sqrt (by norm_num)
  have hsum_eq : (posRootsList8.map fun r =>
      (frobScale8 a / 4 * ((toWire2 r (voigt8 a).1 * toWire2 r (voigt8 a).2 : ℤ) : ℝ)) *
      (frobScale8 b / 4 * ((toWire2 r (voigt8 b).1 * toWire2 r (voigt8 b).2 : ℤ) : ℝ))).sum =
      (frobScale8 a * frobScale8 b / 16) * (posRootsList8.map fun r =>
        (toWire2 r (voigt8 a).1 : ℝ) * (toWire2 r (voigt8 a).2 : ℝ) *
        (toWire2 r (voigt8 b).1 : ℝ) * (toWire2 r (voigt8 b).2 : ℝ)).sum := by
    rw [← list_sum_map_const_mul]
    congr 1; refine List.map_congr_left fun r _ => by simp only [Int.cast_mul]; ring
  rw [hsum_eq, posWire120_moment4]
  have hvoigt_diag : ∀ x : Fin 36, (voigt8 x).1 = (voigt8 x).2 ↔ x.val < 8 := by decide
  have hvoigt_lt : ∀ x : Fin 36, 8 ≤ x.val → (voigt8 x).1 < (voigt8 x).2 := by decide
  have hvoigt_inj : ∀ x y : Fin 36, voigt8 x = voigt8 y → x = y := by decide
  by_cases ha : a.val < 8 <;> by_cases hb : b.val < 8
  · have hda := (hvoigt_diag a).2 ha
    have hdb := (hvoigt_diag b).2 hb
    have hsa : frobScale8 a = 1 := by simp [frobScale8, ha]
    have hsb : frobScale8 b = 1 := by simp [frobScale8, hb]
    by_cases hab : a = b
    · subst hab; simp [hda, hsa, ha]; norm_num
    · have hne2 : (voigt8 a).2 ≠ (voigt8 b).2 :=
        fun heq => hab (hvoigt_inj a b (Prod.ext (hda.trans (heq.trans hdb.symm)) heq))
      simp [hda, hdb, hne2, hsa, hsb, ha, hb, hab]; norm_num
  · have hda := (hvoigt_diag a).2 ha
    have hltb := hvoigt_lt b (by omega)
    have hne1 : (voigt8 b).1 ≠ (voigt8 b).2 := ne_of_lt hltb
    have hnot : ¬ (a.val < 8 ∧ b.val < 8) := by omega
    have hnot2 : ¬ (8 ≤ a.val ∧ 8 ≤ b.val ∧ a = b) := by omega
    have hc1 : ¬ ((voigt8 a).2 = (voigt8 b).1 ∧ (voigt8 a).2 = (voigt8 b).2) :=
      fun ⟨h1, h2⟩ => hne1 (h1.symm.trans h2)
    have hc2 : ¬ ((voigt8 a).2 = (voigt8 b).2 ∧ (voigt8 a).2 = (voigt8 b).1) :=
      fun ⟨h1, h2⟩ => hne1 (h2.symm.trans h1)
    simp [hda, hne1, hnot, hnot2, hc1, hc2]
  · have hdb := (hvoigt_diag b).2 hb
    have hlta := hvoigt_lt a (by omega)
    have hne1 : (voigt8 a).1 ≠ (voigt8 a).2 := ne_of_lt hlta
    have hnot : ¬ (a.val < 8 ∧ b.val < 8) := by omega
    have hnot2 : ¬ (8 ≤ a.val ∧ 8 ≤ b.val ∧ a = b) := by omega
    have hc1 : ¬ ((voigt8 a).1 = (voigt8 b).2 ∧ (voigt8 a).2 = (voigt8 b).2) :=
      fun ⟨h1, h2⟩ => hne1 (h1.trans h2.symm)
    simp [hdb, hne1, hnot, hnot2, hc1]
  · have ha8 : 8 ≤ a.val := by omega
    have hb8 : 8 ≤ b.val := by omega
    have hlta := hvoigt_lt a ha8
    have hltb := hvoigt_lt b hb8
    have hnea : (voigt8 a).1 ≠ (voigt8 a).2 := ne_of_lt hlta
    have hneb : (voigt8 b).1 ≠ (voigt8 b).2 := ne_of_lt hltb
    have hnot : ¬ (a.val < 8 ∧ b.val < 8) := by omega
    by_cases hab : a = b
    · subst hab
      have hf2 : frobScale8 a * frobScale8 a = 2 := by simpa [ha] using hfrob a
      have hcond : ¬ ((voigt8 a).1 = (voigt8 a).2 ∧ (voigt8 a).2 = (voigt8 a).1 ∧ (voigt8 a).1 = (voigt8 a).2) := by
        intro h; exact hnea h.1
      simp only [hnot, ite_false, ha8, and_self, ite_true, hcond, or_true, true_or]
      rw [hf2]; norm_num
    · have hpair_ne : voigt8 a ≠ voigt8 b := fun h => hab (hvoigt_inj a b h)
      have hnot_eq : ¬ (((voigt8 a).1 = (voigt8 b).1 ∧ (voigt8 a).2 = (voigt8 b).2) ∨
          ((voigt8 a).1 = (voigt8 b).2 ∧ (voigt8 a).2 = (voigt8 b).1)) := by
        rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact hpair_ne (Prod.ext h1 h2)
        · omega
      simp [hnot, ha8, hb8, hab, hnea, hneb, hnot_eq]

def voigt8Diag : List (Fin 8 × Fin 8) :=
  [(0,0), (1,1), (2,2), (3,3), (4,4), (5,5), (6,6), (7,7)]

def voigt8Off : List (Fin 8 × Fin 8) :=
  [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7),
   (1,2), (1,3), (1,4), (1,5), (1,6), (1,7),
   (2,3), (2,4), (2,5), (2,6), (2,7),
   (3,4), (3,5), (3,6), (3,7),
   (4,5), (4,6), (4,7),
   (5,6), (5,7),
   (6,7)]

private lemma voigt8_frob_id (u v : Fin 8 → ℝ) :
    (∑ a : Fin 36, (if a.val < 8 then (1 : ℝ) else 2) *
      (u (voigt8 a).1 * u (voigt8 a).2) * (v (voigt8 a).1 * v (voigt8 a).2)) =
      (∑ k : Fin 8, u k * v k) ^ 2 := by
  let e : Fin 8 ⊕ Fin 28 ≃ Fin 36 := finSumFinEquiv
  have hdiag : (List.finRange 8).map (fun a : Fin 8 => voigt8 (e (Sum.inl a))) = voigt8Diag := by
    decide
  have hoff : (List.finRange 28).map (fun b : Fin 28 => voigt8 (e (Sum.inr b))) = voigt8Off := by
    decide
  rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
  have hL : (∑ a : Fin 8, (if (e (Sum.inl a)).val < 8 then (1 : ℝ) else 2) *
        (u (voigt8 (e (Sum.inl a))).1 * u (voigt8 (e (Sum.inl a))).2) *
        (v (voigt8 (e (Sum.inl a))).1 * v (voigt8 (e (Sum.inl a))).2)) =
      (voigt8Diag.map fun p => (u p.1 * u p.2) * (v p.1 * v p.2)).sum := by
    have hsimp : (∑ a : Fin 8, (if (e (Sum.inl a)).val < 8 then (1 : ℝ) else 2) *
          (u (voigt8 (e (Sum.inl a))).1 * u (voigt8 (e (Sum.inl a))).2) *
          (v (voigt8 (e (Sum.inl a))).1 * v (voigt8 (e (Sum.inl a))).2)) =
        (((List.finRange 8).map fun a : Fin 8 => voigt8 (e (Sum.inl a))).map
          fun p => (u p.1 * u p.2) * (v p.1 * v p.2)).sum := by
      rw [List.map_map, ← Fin.sum_univ_def]
      refine Finset.sum_congr rfl fun a _ => ?_
      have ha : (e (Sum.inl a)).val < 8 := by simp [e, finSumFinEquiv]
      simp [ha]
    rw [hsimp, hdiag]
  have hR : (∑ b : Fin 28, (if (e (Sum.inr b)).val < 8 then (1 : ℝ) else 2) *
        (u (voigt8 (e (Sum.inr b))).1 * u (voigt8 (e (Sum.inr b))).2) *
        (v (voigt8 (e (Sum.inr b))).1 * v (voigt8 (e (Sum.inr b))).2)) =
      (voigt8Off.map fun p => 2 * (u p.1 * u p.2) * (v p.1 * v p.2)).sum := by
    have hsimp : (∑ b : Fin 28, (if (e (Sum.inr b)).val < 8 then (1 : ℝ) else 2) *
          (u (voigt8 (e (Sum.inr b))).1 * u (voigt8 (e (Sum.inr b))).2) *
          (v (voigt8 (e (Sum.inr b))).1 * v (voigt8 (e (Sum.inr b))).2)) =
        (((List.finRange 28).map fun b : Fin 28 => voigt8 (e (Sum.inr b))).map
          fun p => 2 * (u p.1 * u p.2) * (v p.1 * v p.2)).sum := by
      rw [List.map_map, ← Fin.sum_univ_def]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hb : ¬ (e (Sum.inr b)).val < 8 := by simp [e, finSumFinEquiv]
      simp [hb]
    rw [hsimp, hoff]
  rw [hL, hR]
  simp only [voigt8Diag, voigt8Off, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, Fin.sum_univ_eight]
  ring

private lemma pair8R_cast (u r : Fin 8 → ℤ) :
    pair8R (fun i => (u i : ℝ)) r = (pair8 u r : ℝ) := by
  simp only [pair8R, pair8, e8Entry, E8lit, Matrix.mulVec, dotProduct, Matrix.of_apply,
    Fin.sum_univ_eight]
  push_cast
  ring

theorem BFrob_transpose_mul : B_Frob120ᵀ * B_Frob120 = G120_mat := by
  ext e f
  rw [Matrix.mul_apply]
  simp only [B_Frob120, G120_mat, Matrix.transpose_apply, Matrix.of_apply]
  have hsplit : ∑ a : Fin 36,
      (frobScale8 a / 4 * ((toWire2 (posRoot8 e) (voigt8 a).1 * toWire2 (posRoot8 e) (voigt8 a).2 : ℤ) : ℝ)) *
      (frobScale8 a / 4 * ((toWire2 (posRoot8 f) (voigt8 a).1 * toWire2 (posRoot8 f) (voigt8 a).2 : ℤ) : ℝ)) =
      (1 / 16 : ℝ) * (∑ a : Fin 36,
        (if a.val < 8 then (1 : ℝ) else 2) *
        ((toWire2 (posRoot8 e) (voigt8 a).1 : ℝ) * (toWire2 (posRoot8 e) (voigt8 a).2 : ℝ)) *
        ((toWire2 (posRoot8 f) (voigt8 a).1 : ℝ) * (toWire2 (posRoot8 f) (voigt8 a).2 : ℝ))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    unfold frobScale8
    by_cases ha : a.val < 8
    · simp only [ha, ite_true, Int.cast_mul]; ring
    · have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      simp only [ha, ite_false, Int.cast_mul]
      set x1 : ℝ := (toWire2 (posRoot8 e) (voigt8 a).1 : ℝ) * (toWire2 (posRoot8 e) (voigt8 a).2 : ℝ)
      set x2 : ℝ := (toWire2 (posRoot8 f) (voigt8 a).1 : ℝ) * (toWire2 (posRoot8 f) (voigt8 a).2 : ℝ)
      calc (Real.sqrt 2 / 4 * x1) * (Real.sqrt 2 / 4 * x2)
          = (Real.sqrt 2 * Real.sqrt 2 / 16) * x1 * x2 := by ring
        _ = (1 / 16) * (2 * x1 * x2) := by rw [hsq]; ring
  rw [hsplit, voigt8_frob_id (fun k => (toWire2 (posRoot8 e) k : ℝ))
      (fun k => (toWire2 (posRoot8 f) k : ℝ))]
  have hw : ∑ k : Fin 8, (toWire2 (posRoot8 e) k : ℝ) * (toWire2 (posRoot8 f) k : ℝ) =
      4 * ((pair8 (posRoot8 e) (posRoot8 f) : ℤ) : ℝ) := by
    have h := four_mul_pair8R_eq_wire (fun i => (posRoot8 e i : ℝ)) (posRoot8 f)
    have hcast : ∀ k : Fin 8, toWire2R (fun i => (posRoot8 e i : ℝ)) k =
        (toWire2 (posRoot8 e) k : ℝ) := fun k => by fin_cases k <;> simp [toWire2R, toWire2]
    simp_rw [hcast] at h
    rw [← h, pair8R_cast]
  rw [hw]; ring

/-- `8 x 8` determinant reduction matrices for `6 J_8 + 12 I_8` (`det = 60 * 12^7`). -/
def M8_frame : Matrix (Fin 8) (Fin 8) ℤ := Matrix.of fun i j => if i = j then 18 else 6
def Q8_tri : Matrix (Fin 8) (Fin 8) ℤ := Matrix.of fun i j => if i = j then 1 else if j = 0 then -1 else 0
def P8_tri : Matrix (Fin 8) (Fin 8) ℤ := Matrix.of fun i j => if i = j then 1 else if j = 0 then 1 else 0
def U8_tri : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of fun i j => if i = 0 then (if j = 0 then 60 else 6) else if i = j then 12 else 0

theorem T36_int_det_exact : T36_int.det = 60 * 12 ^ 35 := by
  let e : Fin 8 ⊕ Fin 28 ≃ Fin 36 := finSumFinEquiv
  have hblk : Matrix.reindex e.symm e.symm T36_int =
      Matrix.fromBlocks M8_frame 0 0 ((12 : ℤ) • (1 : Matrix (Fin 28) (Fin 28) ℤ)) := by
    ext i j
    rcases i with i8 | i28 <;> rcases j with j8 | j28
    · simp [e, finSumFinEquiv, T36_int, M8_frame, i8.isLt, j8.isLt, Fin.ext_iff]
    · have hnot : ¬ (8 + j28.val < 8) := by omega
      simp [e, finSumFinEquiv, T36_int, i8.isLt, hnot]
    · have hnot : ¬ (8 + i28.val < 8) := by omega
      simp [e, finSumFinEquiv, T36_int, hnot, j8.isLt]
    · have h1 : ¬ (8 + i28.val < 8) := by omega
      have h2 : ¬ (8 + j28.val < 8) := by omega
      simp [e, finSumFinEquiv, T36_int, h1, h2, Matrix.ofNat_apply, Fin.ext_iff]
  have hdet_blk : T36_int.det = M8_frame.det * ((12 : ℤ) • (1 : Matrix (Fin 28) (Fin 28) ℤ)).det := by
    have := congrArg Matrix.det hblk
    rwa [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂] at this
  have hmul : Q8_tri * M8_frame * P8_tri = U8_tri := by decide +kernel
  have hQlt : Q8_tri.IsLowerTriangular := by decide +kernel
  have hPlt : P8_tri.IsLowerTriangular := by decide +kernel
  have hUut : U8_tri.IsUpperTriangular := by decide +kernel
  have hQdet : Q8_tri.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular Q8_tri hQlt]; decide
  have hPdet : P8_tri.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular P8_tri hPlt]; decide
  have hUdet : U8_tri.det = 60 * 12 ^ 7 := by
    rw [Matrix.det_of_isUpperTriangular hUut]; decide
  have hMdet : M8_frame.det = 60 * 12 ^ 7 := by
    have h := congrArg Matrix.det hmul
    rw [Matrix.det_mul, Matrix.det_mul, hQdet, hPdet, one_mul, mul_one, hUdet] at h
    exact h
  have h28 : ((12 : ℤ) • (1 : Matrix (Fin 28) (Fin 28) ℤ)).det = 12 ^ 28 := by
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
  rw [hdet_blk, hMdet, h28]; ring

/-- Universal spatial `TT` nullspace dimension over ANY field `K` with `(2 : K) ≠ 0` and `d ≥ 3`:
`finrank K ker(ttMap d k) = d * (d + 1) / 2 - (d + 1)` (`27` at `d = 8`, `2` at `d = 3`). -/
def symMatOf {d : ℕ} {K : Type*} [Field K]
    (h : (Fin d → K) × ({p : Fin d × Fin d // p.1 < p.2} → K)) (i j : Fin d) : K :=
  if hij : i = j then h.1 i
  else if hlt : i < j then h.2 ⟨(i, j), hlt⟩
  else h.2 ⟨(j, i), lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hij)⟩

def ttMap (d : ℕ) {K : Type*} [Field K] (k : Fin d → K) :
    ((Fin d → K) × ({p : Fin d × Fin d // p.1 < p.2} → K)) →ₗ[K] (Fin d → K) × K where
  toFun h := (fun j => ∑ i : Fin d, k i * symMatOf h i j, ∑ i : Fin d, h.1 i)
  map_add' x y := by
    ext j
    · simp only [Prod.fst_add, Pi.add_apply]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [symMatOf, Prod.fst_add, Prod.snd_add, Pi.add_apply]; split_ifs <;> ring
    · simp [Finset.sum_add_distrib]
  map_smul' c x := by
    ext j
    · change ∑ i : Fin d, k i * symMatOf (c • x) i j = c * ∑ i : Fin d, k i * symMatOf x i j
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [symMatOf, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring
    · simp [Finset.mul_sum]

private lemma symMatOf_of_symm {d : ℕ} {K : Type*} [Field K] (h1 : Fin d → K)
    (val : Fin d → Fin d → K) (hval : ∀ u v, val u v = val v u) (u v : Fin d) (hne : u ≠ v) :
    symMatOf (h1, fun q => val q.1.1 q.1.2) u v = val u v := by
  unfold symMatOf
  simp only [hne, ↓reduceDIte]
  split_ifs with hlt
  · rfl
  · exact hval v u

private lemma ttMap_surj_zero_coord {d : ℕ} {K : Type*} [Field K] (k : Fin d → K)
    (p z : Fin d) (hzp : z ≠ p) (hp : k p ≠ 0) (hkz : k z = 0)
    (b : Fin d → K) (t : K) :
    ∃ h, ttMap d k h = (b, t) := by
  let S_rest : K := ∑ r ∈ Finset.univ.erase p, k r * (b r / k p)
  let h1 : Fin d → K := fun i =>
    if i = p then (b p - S_rest) / k p
    else if i = z then t - (b p - S_rest) / k p
    else 0
  let offVal : Fin d → Fin d → K := fun u v =>
    if u = p ∧ v ≠ p then b v / k p
    else if v = p ∧ u ≠ p then b u / k p
    else 0
  have hoff_sym : ∀ u v, offVal u v = offVal v u := fun u v => by
    unfold offVal
    by_cases hup : u = p <;> by_cases hvp : v = p <;> simp [hup, hvp]
  let h2 : {q : Fin d × Fin d // q.1 < q.2} → K := fun q => offVal q.1.1 q.1.2
  refine ⟨(h1, h2), Prod.ext ?_ ?_⟩
  · ext q
    simp only [ttMap, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases hqp : q = p
    · rw [hqp]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
      have hdiag : k p * symMatOf (h1, h2) p p = b p - S_rest := by
        simp only [symMatOf, ↓reduceDIte, h1, ↓reduceIte]
        field_simp [hp]
      have hsum : ∑ i ∈ Finset.univ.erase p, k i * symMatOf (h1, h2) i p = S_rest := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hip : i ≠ p := (Finset.mem_erase.mp hi).1
        rw [symMatOf_of_symm h1 offVal hoff_sym i p hip]
        simp [offVal, hip]
      rw [hdiag, hsum]; ring
    · have hqp_mem : q ∈ Finset.univ.erase p := Finset.mem_erase.mpr ⟨hqp, Finset.mem_univ q⟩
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p), ← Finset.add_sum_erase _ _ hqp_mem]
      have hterm_p : k p * symMatOf (h1, h2) p q = b q := by
        rw [symMatOf_of_symm h1 offVal hoff_sym p q (Ne.symm hqp)]
        simp [offVal, hqp]
        field_simp [hp]
      have hterm_q : k q * symMatOf (h1, h2) q q = 0 := by
        simp only [symMatOf, ↓reduceDIte, h1, hqp, ↓reduceIte]
        by_cases hqz : q = z
        · subst hqz; simp [hkz]
        · simp [hqz]
      have hsum_rest : ∑ i ∈ (Finset.univ.erase p).erase q, k i * symMatOf (h1, h2) i q = 0 :=
        Finset.sum_eq_zero fun i hi => by
          have hi1 : i ≠ q := (Finset.mem_erase.mp hi).1
          have hi2 : i ≠ p := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
          rw [symMatOf_of_symm h1 offVal hoff_sym i q hi1]
          simp [offVal, hi2, hqp]
      rw [hterm_p, hterm_q, hsum_rest, add_zero, add_zero]
  · simp only [ttMap, LinearMap.coe_mk, AddHom.coe_mk]
    have hz_mem : z ∈ Finset.univ.erase p := Finset.mem_erase.mpr ⟨hzp, Finset.mem_univ z⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p), ← Finset.add_sum_erase _ _ hz_mem]
    have hrest : ∑ i ∈ (Finset.univ.erase p).erase z, h1 i = 0 :=
      Finset.sum_eq_zero fun i hi => by
        have hiz : i ≠ z := (Finset.mem_erase.mp hi).1
        have hip : i ≠ p := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        simp [h1, hip, hiz]
    rw [hrest, add_zero]
    simp [h1, hzp]

private lemma ttMap_surj_all_nonzero {d : ℕ} {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (k : Fin d → K) (p j m : Fin d) (hjp : j ≠ p) (hmp : m ≠ p) (hjm : j ≠ m)
    (hp : k p ≠ 0) (hj : k j ≠ 0) (hm : k m ≠ 0) (b : Fin d → K) (t : K) :
    ∃ h, ttMap d k h = (b, t) := by
  let rest : Finset (Fin d) := ((Finset.univ.erase p).erase j).erase m
  let bp' : K := b p - k p * t - ∑ r ∈ rest, k r * (b r / k p)
  let bj' : K := b j
  let bm' : K := b m
  let x_pj : K := (k p * bp' + k j * bj' - k m * bm') / (2 * k p * k j)
  let x_pm : K := (k p * bp' + k m * bm' - k j * bj') / (2 * k p * k m)
  let x_jm : K := (k j * bj' + k m * bm' - k p * bp') / (2 * k j * k m)
  let h1 : Fin d → K := fun i => if i = p then t else 0
  let offVal : Fin d → Fin d → K := fun u v =>
    if (u = p ∧ v = j) ∨ (u = j ∧ v = p) then x_pj
    else if (u = p ∧ v = m) ∨ (u = m ∧ v = p) then x_pm
    else if (u = j ∧ v = m) ∨ (u = m ∧ v = j) then x_jm
    else if u = p ∧ v ≠ p then b v / k p
    else if v = p ∧ u ≠ p then b u / k p
    else 0
  have hoff_sym : ∀ u v, offVal u v = offVal v u := fun u v => by
    unfold offVal
    have h1 : ((u = p ∧ v = j) ∨ (u = j ∧ v = p)) ↔ ((v = p ∧ u = j) ∨ (v = j ∧ u = p)) := by
      rw [or_comm]; exact or_congr and_comm and_comm
    have h2' : ((u = p ∧ v = m) ∨ (u = m ∧ v = p)) ↔ ((v = p ∧ u = m) ∨ (v = m ∧ u = p)) := by
      rw [or_comm]; exact or_congr and_comm and_comm
    have h3 : ((u = j ∧ v = m) ∨ (u = m ∧ v = j)) ↔ ((v = j ∧ u = m) ∨ (v = m ∧ u = j)) := by
      rw [or_comm]; exact or_congr and_comm and_comm
    simp only [h1, h2', h3]
    split_ifs <;> try rfl
    all_goals
      by_cases hup : u = p <;> by_cases hvp : v = p <;> simp_all
  let h2v : {q : Fin d × Fin d // q.1 < q.2} → K := fun q => offVal q.1.1 q.1.2
  have hsplit3 : ∀ f : Fin d → K,
      (∑ i : Fin d, f i) = f p + (f j + (f m + ∑ r ∈ rest, f r)) := by
    intro f
    have hj_mem : j ∈ Finset.univ.erase p := Finset.mem_erase.mpr ⟨hjp, Finset.mem_univ j⟩
    have hm_mem : m ∈ (Finset.univ.erase p).erase j :=
      Finset.mem_erase.mpr ⟨hjm.symm, Finset.mem_erase.mpr ⟨hmp, Finset.mem_univ m⟩⟩
    rw [← Finset.add_sum_erase _ f (Finset.mem_univ p), ← Finset.add_sum_erase _ f hj_mem,
      ← Finset.add_sum_erase _ f hm_mem]
  have hpj_val : offVal p j = x_pj ∧ offVal j p = x_pj := by
    simp [offVal, hjp, hjp.symm]
  have hpm_val : offVal p m = x_pm ∧ offVal m p = x_pm := by
    simp [offVal, hmp, hmp.symm, hjm.symm]
  have hjm_val : offVal j m = x_jm ∧ offVal m j = x_jm := by
    simp [offVal, hjp, hmp, hjm]
  refine ⟨(h1, h2v), Prod.ext ?_ ?_⟩
  · ext q
    simp only [ttMap, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases hqp : q = p
    · rw [hqp]
      rw [hsplit3]
      have hrp : ∑ r ∈ rest, k r * symMatOf (h1, h2v) r p = ∑ r ∈ rest, k r * (b r / k p) := by
        refine Finset.sum_congr rfl fun r hr => ?_
        have hrm : r ≠ m := (Finset.mem_erase.mp hr).1
        have hrj : r ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
        have hrp' : r ≠ p := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).2).1
        rw [symMatOf_of_symm h1 offVal hoff_sym r p hrp']
        simp [offVal, hrp', hrj, hrm]
      have hpp : symMatOf (h1, h2v) p p = t := by simp [symMatOf, h1]
      have hjp' : symMatOf (h1, h2v) j p = x_pj := by
        rw [symMatOf_of_symm h1 offVal hoff_sym j p hjp]; exact hpj_val.2
      have hmp' : symMatOf (h1, h2v) m p = x_pm := by
        rw [symMatOf_of_symm h1 offVal hoff_sym m p hmp]; exact hpm_val.2
      rw [hpp, hjp', hmp', hrp]
      dsimp only [x_pj, x_pm, bp', bj', bm']
      field_simp [h2, hp, hj, hm]
      ring
    · by_cases hqj : q = j
      · rw [hqj]
        rw [hsplit3]
        have hrj : ∑ r ∈ rest, k r * symMatOf (h1, h2v) r j = 0 :=
          Finset.sum_eq_zero fun r hr => by
            have hrm : r ≠ m := (Finset.mem_erase.mp hr).1
            have hrj' : r ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
            have hrp' : r ≠ p := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).2).1
            rw [symMatOf_of_symm h1 offVal hoff_sym r j hrj']
            simp [offVal, hrp', hjp, hrj', hrm]
        have hpj' : symMatOf (h1, h2v) p j = x_pj := by
          rw [symMatOf_of_symm h1 offVal hoff_sym p j hjp.symm]; exact hpj_val.1
        have hjj : symMatOf (h1, h2v) j j = 0 := by simp [symMatOf, h1, hjp]
        have hmj' : symMatOf (h1, h2v) m j = x_jm := by
          rw [symMatOf_of_symm h1 offVal hoff_sym m j hjm.symm]; exact hjm_val.2
        rw [hpj', hjj, hmj', hrj]
        dsimp only [x_pj, x_jm, bp', bj', bm']
        field_simp [h2, hp, hj, hm]
        ring
      · by_cases hqm : q = m
        · rw [hqm]
          rw [hsplit3]
          have hrm : ∑ r ∈ rest, k r * symMatOf (h1, h2v) r m = 0 :=
            Finset.sum_eq_zero fun r hr => by
              have hrm' : r ≠ m := (Finset.mem_erase.mp hr).1
              have hrj' : r ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
              have hrp' : r ≠ p := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).2).1
              rw [symMatOf_of_symm h1 offVal hoff_sym r m hrm']
              simp [offVal, hrp', hmp, hrj', hrm']
          have hpm' : symMatOf (h1, h2v) p m = x_pm := by
            rw [symMatOf_of_symm h1 offVal hoff_sym p m hmp.symm]; exact hpm_val.1
          have hjm' : symMatOf (h1, h2v) j m = x_jm := by
            rw [symMatOf_of_symm h1 offVal hoff_sym j m hjm]; exact hjm_val.1
          have hmm : symMatOf (h1, h2v) m m = 0 := by simp [symMatOf, h1, hmp]
          rw [hpm', hjm', hmm, hrm]
          dsimp only [x_pm, x_jm, bp', bj', bm']
          field_simp [h2, hp, hj, hm]
          ring
        · have hqp_mem : q ∈ Finset.univ.erase p := Finset.mem_erase.mpr ⟨hqp, Finset.mem_univ q⟩
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p), ← Finset.add_sum_erase _ _ hqp_mem]
          have hterm_p : k p * symMatOf (h1, h2v) p q = b q := by
            rw [symMatOf_of_symm h1 offVal hoff_sym p q (Ne.symm hqp)]
            simp [offVal, hqj, hqm, hqp]
            field_simp [hp]
          have hterm_q : k q * symMatOf (h1, h2v) q q = 0 := by
            simp [symMatOf, h1, hqp]
          have hsum_rest : ∑ i ∈ (Finset.univ.erase p).erase q, k i * symMatOf (h1, h2v) i q = 0 :=
            Finset.sum_eq_zero fun i hi => by
              have hiq : i ≠ q := (Finset.mem_erase.mp hi).1
              have hip : i ≠ p := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
              rw [symMatOf_of_symm h1 offVal hoff_sym i q hiq]
              simp [offVal, hip, hqp, hqj, hqm]
          rw [hterm_p, hterm_q, hsum_rest, add_zero, add_zero]
  · simp [ttMap, h1, Finset.sum_ite_eq']

theorem spatial_tt_dim_universal {d : ℕ} (hd : 3 ≤ d) {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (k : Fin d → K) (hk : k ≠ 0) :
    Module.finrank K (LinearMap.ker (ttMap d k)) + (d + 1) =
      Module.finrank K ((Fin d → K) × ({p : Fin d × Fin d // p.1 < p.2} → K)) := by
  have hsurj : Function.Surjective (ttMap d k) := by
    obtain ⟨p, hp⟩ : ∃ p : Fin d, k p ≠ 0 := by
      by_contra h; simp only [not_exists, not_not] at h; exact hk (funext h)
    have hcard : 2 ≤ (Finset.univ.erase p : Finset (Fin d)).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_fin]; omega
    obtain ⟨j, hj, m, hm, hjm⟩ := Finset.one_lt_card.mp hcard
    rw [Finset.mem_erase] at hj hm
    rcases hj with ⟨hjp, _⟩; rcases hm with ⟨hmp, _⟩
    intro ⟨b, t⟩
    by_cases hkj : k j = 0
    · exact ttMap_surj_zero_coord k p j hjp hp hkj b t
    · by_cases hkm : k m = 0
      · exact ttMap_surj_zero_coord k p m hmp hp hkm b t
      · exact ttMap_surj_all_nonzero h2 k p j m hjp hmp hjm hp hkj hkm b t
  have hrk := LinearMap.finrank_range_add_finrank_ker (ttMap d k)
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_prod,
      Module.finrank_fin_fun, Module.finrank_self] at hrk
  omega

def u1_36 : Fin 36 → ℤ := fun a => if a.val < 8 then 1 else 0

/-- **Theorem 8 (`Q_E8_120_To_36_Spherical_7Design_Frame`, `CRY-401`, Read AG, `shape, not a result`):**
(Note: theorem name retains `7Design` while item 4 proves degree-4 quartic `4`-design isotropy only, not degree-6 `7`-design.)
Over the `120` positive roots of `E_8`:
1. `B_Frob120 * B_Frob120ᵀ = T36_mat` and `B_Frob120ᵀ * B_Frob120 = G120_mat`.
2. `(T36_mat - 60 • 1) * (T36_mat - 12 • 1) = 0`, `G120_mat * (G120_mat - 60 • 1) * (G120_mat - 12 • 1) = 0`,
   `T36_mat.trace = 480`, and `T36_int.det = 60 * 12 ^ 35`.
3. Exact spectrum `{60: 1, 12: 35}` (`finrank ker(T36 - 60 I) = 1`, `finrank ker(T36 - 12 I) = 35`),
   `finrank range(B_Frob120) = 36`, `finrank ker(B_Frob120) = 84`.
4. Exact quartic spherical `4`-design isotropicity `∑_{E_8^+} <v, r>^4 = 18 * q8R(v)^2`, and
   `27` spatial `TT` modes in `8D` (`vs` `2` in `3D`). -/
theorem Q_E8_120_To_36_Spherical_7Design_Frame :
    posRootsList8.length = 120 ∧
    B_Frob120 * B_Frob120ᵀ = T36_mat ∧
    B_Frob120ᵀ * B_Frob120 = G120_mat ∧
    (T36_mat - (60 : ℝ) • 1) * (T36_mat - (12 : ℝ) • 1) = 0 ∧
    G120_mat * (G120_mat - (60 : ℝ) • 1) * (G120_mat - (12 : ℝ) • 1) = 0 ∧
    T36_mat.trace = 480 ∧
    T36_int.det = 60 * 12 ^ 35 ∧
    Module.finrank ℝ (LinearMap.ker (T36_mat - (60 : ℝ) • 1).mulVecLin) = 1 ∧
    Module.finrank ℝ (LinearMap.ker (T36_mat - (12 : ℝ) • 1).mulVecLin) = 35 ∧
    Module.finrank ℝ (LinearMap.range B_Frob120.mulVecLin) = 36 ∧
    Module.finrank ℝ (LinearMap.ker B_Frob120.mulVecLin) = 84 ∧
    (∀ v : Fin 8 → ℝ, (posRootsList8.map fun r => (pair8R v r) ^ 4).sum = 18 * (q8R v) ^ 2) ∧
    (∀ k : Fin 8 → ℚ, k ≠ 0 → Module.finrank ℚ (LinearMap.ker (ttMap 8 k)) = 27) := by
  -- 1. T36_int minpoly, trace, and rank-1 shift identity:
  have hTmin_int : (T36_int - (60 : ℤ) • 1) * (T36_int - (12 : ℤ) • 1) = 0 := by decide +kernel
  have hTtr_int : T36_int.trace = 480 := by decide +kernel
  have hT12_int : T36_int - (12 : ℤ) • 1 = Matrix.of fun a b => 6 * u1_36 a * u1_36 b := by
    decide +kernel
  -- Lift to T36_mat over ℝ
  have hTmin : (T36_mat - (60 : ℝ) • 1) * (T36_mat - (12 : ℝ) • 1) = 0 := by
    ext i j
    have h := congrFun (congrFun hTmin_int i) j
    simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      T36_mat, Matrix.map_apply, Matrix.zero_apply, smul_eq_mul] at h ⊢
    exact_mod_cast h
  have hTtr : T36_mat.trace = 480 := by
    simp only [Matrix.trace, Matrix.diag, T36_mat, Matrix.map_apply, ← Int.cast_sum]
    exact_mod_cast hTtr_int
  -- 2. G120 minpoly directly from B_Frob^T * (T36 - 60 I) * (T36 - 12 I) * B_Frob = 0:
  have hGmin : G120_mat * (G120_mat - (60 : ℝ) • 1) * (G120_mat - (12 : ℝ) • 1) = 0 := by
    rw [← BFrob_transpose_mul]
    let I36 : Matrix (Fin 36) (Fin 36) ℝ := 1
    let I120 : Matrix (Fin 120) (Fin 120) ℝ := 1
    have h1 : (B_Frob120ᵀ * B_Frob120) * (B_Frob120ᵀ * B_Frob120 - (60 : ℝ) • I120) =
        B_Frob120ᵀ * (T36_mat - (60 : ℝ) • I36) * B_Frob120 := by
      calc (B_Frob120ᵀ * B_Frob120) * (B_Frob120ᵀ * B_Frob120 - (60 : ℝ) • I120)
          = (B_Frob120ᵀ * B_Frob120) * (B_Frob120ᵀ * B_Frob120) -
              (60 : ℝ) • (B_Frob120ᵀ * B_Frob120) := by
              rw [mul_sub, Matrix.mul_smul, Matrix.mul_one]
        _ = B_Frob120ᵀ * (B_Frob120 * B_Frob120ᵀ) * B_Frob120 -
              B_Frob120ᵀ * ((60 : ℝ) • I36) * B_Frob120 := by
              rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
              simp only [Matrix.mul_assoc]
        _ = B_Frob120ᵀ * T36_mat * B_Frob120 - B_Frob120ᵀ * ((60 : ℝ) • I36) * B_Frob120 := by
              rw [BFrob_mul_transpose]
        _ = B_Frob120ᵀ * (T36_mat - (60 : ℝ) • I36) * B_Frob120 := by
              rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    rw [h1]
    have h2 : ∀ X : Matrix (Fin 36) (Fin 36) ℝ,
        (B_Frob120ᵀ * X * B_Frob120) * (B_Frob120ᵀ * B_Frob120 - (12 : ℝ) • I120) =
        B_Frob120ᵀ * (X * (T36_mat - (12 : ℝ) • I36)) * B_Frob120 := fun X => by
      calc (B_Frob120ᵀ * X * B_Frob120) * (B_Frob120ᵀ * B_Frob120 - (12 : ℝ) • I120)
          = B_Frob120ᵀ * (X * (B_Frob120 * B_Frob120ᵀ)) * B_Frob120 -
              (12 : ℝ) • (B_Frob120ᵀ * X * B_Frob120) := by
              rw [mul_sub, Matrix.mul_smul, Matrix.mul_one]
              simp only [Matrix.mul_assoc]
        _ = B_Frob120ᵀ * (X * T36_mat) * B_Frob120 - (12 : ℝ) • (B_Frob120ᵀ * X * B_Frob120) := by
              rw [BFrob_mul_transpose]
        _ = B_Frob120ᵀ * (X * (T36_mat - (12 : ℝ) • I36)) * B_Frob120 := by
              rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_sub, Matrix.sub_mul,
                Matrix.mul_smul, Matrix.smul_mul]
    rw [h2 (T36_mat - (60 : ℝ) • I36)]
    change B_Frob120ᵀ * ((T36_mat - (60 : ℝ) • 1) * (T36_mat - (12 : ℝ) • 1)) * B_Frob120 = 0
    rw [hTmin, Matrix.mul_zero, Matrix.zero_mul]
  -- 3. Range/kernel of B_Frob120 via right inverse B_Frob120^T * T36_inv:
  have hsurjB : Function.Surjective B_Frob120.mulVecLin := by
    let T36_inv : Matrix (Fin 36) (Fin 36) ℝ := (1 / 720 : ℝ) • ((72 : ℝ) • 1 - T36_mat)
    have hTinv : T36_mat * T36_inv = 1 := by
      have h1 : (T36_mat - (60 : ℝ) • 1) * (T36_mat - (12 : ℝ) • 1) =
          (720 : ℝ) • (1 : Matrix (Fin 36) (Fin 36) ℝ) - T36_mat * ((72 : ℝ) • 1 - T36_mat) := by
        simp only [mul_sub, sub_mul, Matrix.mul_one, Matrix.one_mul, Matrix.smul_mul,
          Matrix.mul_smul, smul_smul]
        ext i j; simp; ring
      rw [h1] at hTmin
      have h720 : T36_mat * ((72 : ℝ) • 1 - T36_mat) = (720 : ℝ) • 1 := (sub_eq_zero.mp hTmin).symm
      simp only [T36_inv, Matrix.mul_smul, h720, smul_smul]; norm_num
    intro y
    refine ⟨(B_Frob120ᵀ * T36_inv) *ᵥ y, ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, BFrob_mul_transpose,
      hTinv, Matrix.one_mulVec]
  have hrangeB : Module.finrank ℝ (LinearMap.range B_Frob120.mulVecLin) = 36 := by
    rw [LinearMap.range_eq_top.mpr hsurjB, finrank_top, Module.finrank_fin_fun]
  have hkerB : Module.finrank ℝ (LinearMap.ker B_Frob120.mulVecLin) = 84 := by
    have hrk := LinearMap.finrank_range_add_finrank_ker B_Frob120.mulVecLin
    rw [hrangeB, Module.finrank_fin_fun] at hrk
    omega
  -- 4. Eigenspace finranks via exact rank-1 factorization `T36 - 12 I = 6 u1R u1R^T`:
  let u1R : Fin 36 → ℝ := fun a => (u1_36 a : ℝ)
  have hu1_norm : u1R ⬝ᵥ u1R = 8 := by
    have hZ : u1_36 ⬝ᵥ u1_36 = 8 := by decide
    simp only [dotProduct, u1R, ← Int.cast_mul, ← Int.cast_sum]
    exact_mod_cast hZ
  have hu1_ne : u1R ≠ 0 := by
    intro h0
    have := congrFun h0 0
    simp [u1R, u1_36] at this
  have hT12_mulVec : ∀ x : Fin 36 → ℝ, (T36_mat - (12 : ℝ) • 1) *ᵥ x = (6 * (u1R ⬝ᵥ x)) • u1R := by
    intro x
    ext a
    have hentry : ∀ b : Fin 36, (T36_mat - (12 : ℝ) • 1) a b = 6 * u1R a * u1R b := by
      intro b
      have h := congrFun (congrFun hT12_int a) b
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply,
        T36_mat, Matrix.map_apply, smul_eq_mul, u1R] at h ⊢
      exact_mod_cast h
    simp only [Matrix.mulVec, dotProduct, hentry, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => by ring
  let dotU1 : (Fin 36 → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x => u1R ⬝ᵥ x
      map_add' := fun x y => dotProduct_add u1R x y
      map_smul' := fun r x => by simp [dotProduct_smul] }
  have hker12_eq : LinearMap.ker (T36_mat - (12 : ℝ) • 1).mulVecLin = LinearMap.ker dotU1 := by
    ext x
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, hT12_mulVec, dotU1,
      LinearMap.coe_mk, AddHom.coe_mk]
    constructor
    · intro h0
      have h00 := congrFun h0 0
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h00
      have hu0 : u1R 0 = 1 := by simp [u1R, u1_36]
      rw [hu0, mul_one] at h00
      linarith
    · intro hd; rw [hd, mul_zero, zero_smul]
  have hsurj_u1 : LinearMap.range dotU1 = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro r
    refine ⟨(r / 8) • u1R, ?_⟩
    simp only [dotU1, LinearMap.coe_mk, AddHom.coe_mk, dotProduct_smul, hu1_norm, smul_eq_mul]
    ring
  have hfr12 : Module.finrank ℝ (LinearMap.ker (T36_mat - (12 : ℝ) • 1).mulVecLin) = 35 := by
    have hrk := LinearMap.finrank_range_add_finrank_ker dotU1
    rw [hsurj_u1, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hrk
    rw [hker12_eq]; omega
  have hker60_eq : LinearMap.ker (T36_mat - (60 : ℝ) • 1).mulVecLin = Submodule.span ℝ {u1R} := by
    have hdiff : ∀ x : Fin 36 → ℝ, (T36_mat - (60 : ℝ) • 1) *ᵥ x =
        (6 * (u1R ⬝ᵥ x)) • u1R - (48 : ℝ) • x := by
      intro x
      have hsplit : T36_mat - (60 : ℝ) • 1 = (T36_mat - (12 : ℝ) • 1) - (48 : ℝ) • 1 := by
        ext i j; simp [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
      rw [hsplit, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hT12_mulVec]
    apply le_antisymm
    · intro x hx
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hdiff, sub_eq_zero] at hx
      have hx_eq : x = ((u1R ⬝ᵥ x) / 8) • u1R := by
        ext a
        have ha := congrFun hx a
        simp only [Pi.smul_apply, smul_eq_mul] at ha ⊢
        linarith
      rw [hx_eq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton u1R))
    · rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe, LinearMap.mem_ker,
        Matrix.mulVecLin_apply, hdiff, hu1_norm, sub_eq_zero]
      norm_num
  have hfr60 : Module.finrank ℝ (LinearMap.ker (T36_mat - (60 : ℝ) • 1).mulVecLin) = 1 := by
    rw [hker60_eq, finrank_span_singleton hu1_ne]
  -- 5. 27 spatial TT modes in 8D:
  have hTT8 : ∀ k : Fin 8 → ℚ, k ≠ 0 → Module.finrank ℚ (LinearMap.ker (ttMap 8 k)) = 27 := by
    intro k hk
    have hdim := spatial_tt_dim_universal (d := 8) (by omega) (by norm_num : (2 : ℚ) ≠ 0) k hk
    have hcard28 : Fintype.card {p : Fin 8 × Fin 8 // p.1 < p.2} = 28 := by decide
    rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fintype_fun_eq_card,
      hcard28] at hdim
    omega
  exact ⟨posRootsList8_len, BFrob_mul_transpose, BFrob_transpose_mul, hTmin, hGmin, hTtr,
    T36_int_det_exact, hfr60, hfr12, hrangeB, hkerB, posRoots120_quartic_isotropic, hTT8⟩

/-! ## Axiom check on all 8 headline theorems -/

#print axioms PatiSalamInD5
#print axioms CopyUniversalBMinusLAndTreeRatio
#print axioms SixteenVsFifteenAnomalies
#print axioms E8_ZeroSum_Chiral_Mirror_Obstruction
#print axioms E8_Yukawa_ZeroDiag_ZeroMajorana_And_Equivariant_Antisymmetry
#print axioms E6xA3_32D_Dirac_Gap_Copy_Partition
#print axioms Q_E8_Quotient_Q_D5_Is_BCC_A3Star_With_Z4_Glue
#print axioms Q_E8_120_To_36_Spherical_7Design_Frame

end Physics.Particles.GaugeAnomaliesAndChirality
