import Mathlib
import Physics.Particles.Z5Z6OrbifoldAndNelsonBarrCP
import Physics.Billiard.ChiralCliffordAndKasner

/-!
# Clean-lattice `E_9` KK Proton Stability, `Spin(8)` `M_t^{30} = +I_{16}` & 1-Loop Betas, `alpha_9` / `Z_5` Dark Sector, and Commuting-Operator Linearized Einstein Bianchi + `E_{12}` `l_1` Weights

**Records:** CRY-135, CRY-460, CRY-467
**Shows:**
- §1 Automatic Massive `E_9` KK (`n >= 1`) `dim-5` Proton Stability in `Z_6 x Z_6` `W = (1, 1, 1, 1, 3)` (`CRY-460`):**
- `E_9` KK charge invariance: `kacS6 . delta9 = 6 === 0 (mod 6)` and `w9DT . delta9 = 24 === 0 (mod 6)`, so every KK level `Nine.ofPair r n` (`n : ℤ`) carries identical `(q_1, q_2) mod 6` charges.
- Exact `coltrip36` partition into `T_{m2}, Tbar_{m2}` (`q_1 = 4`, holding ALL `72 + 18 + 36 + 36 + 18` `Z^8`-conserving matter couplings) and `T_{p2}, Tbar_{p2}` (`q_1 = 2`, having `0` `Z^8`-conserving matter couplings), while all `18` `(0, 0)`-invariant color-singlet KK Dirac mass pairs `(T, Tbar)` exclusively.
- Residual protection under `<theta> != 0`: `P_F(theta8) = +1` keeps all `dim-4` RPV forbidden to all orders; `130 / 162` (`65/81 QQQ L + 65/81 u^c u^c d^c e^c`) `dim-5` tuples have `q_2 != 0` and stay forbidden to all orders in `<theta>, <theta^*>`; `<theta>` mixes `T_{m2} <-> Tbar_{m2}` only in `6` triples (`(4, 1).
- §2 Exact `Spin(8)` Lift of the `30`-Tick `E_8` Coxeter Clock & Exact 1-Loop Betas (`CRY-082`, `CRY-146`):**
**Does not show:**
- Dynamical selection of `W = (1, 1, 1, 1, 3)` over unbroken `D_5`, physical values of `M_c`, `alpha_0`, dark-matter mass scales or relic abundances, or deriving the 2-derivative Einstein-Hilbert kinetic form and gravitational coupling `kappa` from `E_{12}` alone.
- Demoted back to open (30 Nov 2026 honest audit): the verified Lean proof in [Physics/Particles/KKProtonStabilitySpin8PeriodicityAndBianchi, Physics/Particles/Z5Z6OrbifoldAndNelsonBarrCP, Reached/Why3Plus1HuygensProtonBaryogenesisAndDarkMatter] is a top-down.
- Demoted back to open (30 Nov 2026 honest audit): the verified Lean proof in [Physics/Particles/KKProtonStabilitySpin8PeriodicityAndBianchi, Reached/NonDegenerateDTFlavorNoGoAndUnitaryPageCurve, Reached/Why3Plus1HuygensProtonBaryogenesisAndDarkMatter,.
**Rests on:** none (mathematics only)
-/

namespace Physics.Particles.KKProtonStabilitySpin8PeriodicityAndBianchi

open Matrix BigOperators
open Physics.E8.Storeys Physics.SpaceTime Physics.Tick Physics.Billiard Physics.E8 Physics.Particles Physics.Stack
open Physics.E8.Ground Physics.E8.Roof Physics.Billiard.Ten
open Physics.Stack.Weil16 Physics.E8.Hamming8ToE8 Physics.Tick.HalfDayWeakpair
open Physics.Billiard.WebMotion Physics.Particles.GaugeAnomaliesAndChirality
open Physics.Particles.E10126AndE11E12GravityLine Physics.SpaceTime.E12ParityAndS1WaveBridge
open Physics.SpaceTime.Core Physics.Particles.StandardModelBase Physics.Particles.ThreeGenerations
open Physics.Particles.WeinbergAngle Physics.Particles.Z5Z6OrbifoldAndNelsonBarrCP

/-! ## §0 Shared Helpers and Fast Boolean Bridges -/

private lemma sum_univ_9 {α : Type*} [AddCommMonoid α] (f : Fin 9 → α) :
    ∑ i : Fin 9, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  abel

private def allBounded16 (L : List (Fin 8 → ℤ)) : Bool :=
  L.all fun r => (List.finRange 8).all fun i => decide (-16 ≤ r i ∧ r i < 16)

private lemma allBounded16_spec {L : List (Fin 8 → ℤ)} (h : allBounded16 L = true) :
    ∀ r ∈ L, ∀ i : Fin 8, -16 ≤ r i ∧ r i < 16 := by
  intro r hr i
  have h1 := (List.all_eq_true.mp h) r hr
  exact of_decide_eq_true ((List.all_eq_true.mp h1) i (List.mem_finRange i))

private lemma perm_by_keys {A B : List (Fin 8 → ℤ)}
    (hndA : A.Nodup)
    (hbA : allBounded16 A = true)
    (hbB : allBounded16 B = true)
    (hndBk : (B.map rootKey32).Nodup)
    (hAB : (A.map rootKey32).all (fun k => decide (k ∈ B.map rootKey32)) = true)
    (hBA : (B.map rootKey32).all (fun k => decide (k ∈ A.map rootKey32)) = true) :
    List.Perm A B := by
  have hAnd := allBounded16_spec hbA
  have hBnd := allBounded16_spec hbB
  have hndB : B.Nodup := List.Nodup.of_map rootKey32 hndBk
  refine (List.perm_ext_iff_of_nodup hndA hndB).2 fun r => ⟨fun hr => ?_, fun hr => ?_⟩
  · have hk : rootKey32 r ∈ B.map rootKey32 :=
      of_decide_eq_true ((List.all_eq_true.mp hAB) _ (List.mem_map.2 ⟨r, hr, rfl⟩))
    rcases List.mem_map.1 hk with ⟨b, hb, hkb⟩
    rwa [← rootKey32_inj (hBnd b hb) (hAnd r hr) hkb]
  · have hk : rootKey32 r ∈ A.map rootKey32 :=
      of_decide_eq_true ((List.all_eq_true.mp hBA) _ (List.mem_map.2 ⟨r, hr, rfl⟩))
    rcases List.mem_map.1 hk with ⟨a, ha, hka⟩
    rwa [← rootKey32_inj (hAnd a ha) (hBnd r hr) hka]

private def mat16EqL (A B : Mat16L) : Bool :=
  (List.finRange 16).all fun i =>
    (List.finRange 16).all fun j => (A.getD i.val []).getD j.val 0 == (B.getD i.val []).getD j.val 0

private lemma toMat16_eq_of_mat16EqL {A B : Mat16L} (h : mat16EqL A B = true) :
    toMat16 A = toMat16 B := by
  ext i j
  unfold mat16EqL at h
  simp only [List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq] at h
  exact h i j

private lemma toMat16_foldl_add {α : Type*} (L : List α) (f : α → Mat16L) (init : Mat16L) :
    toMat16 (L.foldl (fun acc a => matAdd16L acc (f a)) init) =
      toMat16 init + (L.map fun a => toMat16 (f a)).sum := by
  induction L generalizing init with
  | nil => simp
  | cons a as ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih (matAdd16L init (f a)), toMat16_matAdd16L, add_assoc]

private lemma pairE_add_left {n : ℕ} (u₁ u₂ v : Fin n → ℤ) :
    pairE n (u₁ + u₂) v = pairE n u₁ v + pairE n u₂ v := by
  simp only [pairE, dotProduct, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private lemma pairE_add_right {n : ℕ} (u v₁ v₂ : Fin n → ℤ) :
    pairE n u (v₁ + v₂) = pairE n u v₁ + pairE n u v₂ := by
  rw [pairE_symm, pairE_add_left, pairE_symm n v₁ u, pairE_symm n v₂ u]

private lemma pairE_neg_right {n : ℕ} (u v : Fin n → ℤ) :
    pairE n u (-v) = -pairE n u v := by
  simp only [pairE, Matrix.mulVec_neg, dotProduct, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]

private lemma nrmE_add {n : ℕ} (u v : Fin n → ℤ) :
    nrmE n (u + v) = nrmE n u + 2 * pairE n u v + nrmE n v := by
  unfold nrmE
  rw [pairE_add_left, pairE_add_right, pairE_add_right, pairE_symm n v u]
  ring

private lemma nrmE_sub {n : ℕ} (u v : Fin n → ℤ) :
    nrmE n (u - v) = nrmE n u - 2 * pairE n u v + nrmE n v := by
  have h : u - v = u + (-v) := sub_eq_add_neg u v
  rw [h, nrmE_add, pairE_neg_right]
  have hn : nrmE n (-v) = nrmE n v := by
    unfold nrmE
    rw [pairE_neg_right, pairE_symm n (-v) v, pairE_neg_right, neg_neg]
  rw [hn]
  ring


/-! ## §1 Automatic Massive `E_9` KK (`n >= 1`) `dim-5` Proton Stability in `Z_6 x Z_6` `W = (1, 1, 1, 1, 3)` (`CRY-460`) -/

/-- `9`-component `W_9` Wilson-line vector extending `(0,0,0,1,1,1,1,3)` by `0` on node `9`. -/
def w9DT : Fin 9 → ℤ := ![0, 0, 0, 1, 1, 1, 1, 3, 0]

/-- `E_9` first `Z_6` Kac grading `kacS6 . v mod 6`. -/
def z6Grade9 (v : Fin 9 → ℤ) : ℤ := (∑ i : Fin 9, kacS6 i * v i) % 6

/-- `E_9` second `Z_6` Wilson-line grading `w9DT . v mod 6`. -/
def wDTGrade9 (v : Fin 9 → ℤ) : ℤ := (∑ i : Fin 9, w9DT i * v i) % 6

/-- The `9` color-triplet roots `T_{m2}` (`r 5 = -2`, `Y = -1/3`). -/
def coltripTm2 : List (Fin 8 → ℤ) :=
  coltrip36.filter fun r => decide (r 5 = -2 ∧ EdgeAxes.sixY r = -2)

/-- The `9` anti-color-triplet roots `Tbar_{m2}` (`r 5 = -2`, `Y = +1/3`). -/
def coltripTbarm2 : List (Fin 8 → ℤ) :=
  coltrip36.filter fun r => decide (r 5 = -2 ∧ EdgeAxes.sixY r = 2)

/-- The `9` color-triplet roots `T_{p2}` (`r 5 = +2`, `Y = -1/3`). -/
def coltripTp2 : List (Fin 8 → ℤ) :=
  coltrip36.filter fun r => decide (r 5 = 2 ∧ EdgeAxes.sixY r = -2)

/-- The `9` anti-color-triplet roots `Tbar_{p2}` (`r 5 = +2`, `Y = +1/3`). -/
def coltripTbarp2 : List (Fin 8 → ℤ) :=
  coltrip36.filter fun r => decide (r 5 = 2 ∧ EdgeAxes.sixY r = 2)

/-- All `18` `T` (`Y = -1/3`) and `18` `Tbar` (`Y = +1/3`) color-triplet roots. -/
def coltripTAll18 : List (Fin 8 → ℤ) := coltripTm2 ++ coltripTp2
def coltripTbarAll18 : List (Fin 8 → ℤ) := coltripTbarm2 ++ coltripTbarp2

/-- The `SM`-singlet root `theta8 = THETA = (2, 3, 4, 6, 5, 4, 3, 2)` in `(4, 0)`. -/
def theta8 : Fin 8 → ℤ := Physics.E8.Storeys.θ

/-- Species predicates on `copyList3` (`isQ, isL, isUc, isDc, isEc, isNuc`). -/
def isQ (r : Fin 8 → ℤ) : Bool := isSpecies 4 r || isSpecies 6 r
def isL (r : Fin 8 → ℤ) : Bool := isSpecies 0 r || isSpecies 2 r
def isUc (r : Fin 8 → ℤ) : Bool := isSpecies 5 r
def isDc (r : Fin 8 → ℤ) : Bool := isSpecies 7 r
def isEc (r : Fin 8 → ℤ) : Bool := isSpecies 3 r
def isNuc (r : Fin 8 → ℤ) : Bool := isSpecies 1 r

/-- Color-singlet `(0, 0)`-invariant KK Dirac mass pairs `(T, Tbar)` across all `18 x 18` pairs. -/
def kkDiracPairs00 : List ((Fin 8 → ℤ) × (Fin 8 → ℤ)) :=
  coltripTAll18.flatMap fun t =>
    coltripTbarAll18.filterMap fun tb =>
      if decide (EdgeAxes.c1 t + EdgeAxes.c1 tb = 0 ∧ EdgeAxes.c2 t + EdgeAxes.c2 tb = 0 ∧
        (z6Grade t + z6Grade tb) % 6 = 0 ∧ (wDTGrade t + wDTGrade tb) % 6 = 0)
      then some (t, tb) else none

/-- All `6` `E_8`-triple `<theta>`-mixings `t + tb + theta8 = 0` inside `T_{m2} x Tbar_{m2}`. -/
def thetaTripletMix6 : List ((Fin 8 → ℤ) × (Fin 8 → ℤ)) :=
  coltripTm2.flatMap fun t =>
    coltripTbarm2.filterMap fun tb =>
      if decide (t + tb + theta8 = 0) then some (t, tb) else none

private def coltripTm2Keys : List ℤ := coltripTm2.map rootKey32
private def coltripTbarm2Keys : List ℤ := coltripTbarm2.map rootKey32

/-- All `Z^8`-conserving `Q Q T` (`72`), `e^c u^c T` (`18`), `Q L Tbar` (`36`), `u^c d^c Tbar` (`36`),
and `d^c nu^c T` (`18`) matter-triplet triples (`a + b + t = 0`). -/
def qqTriples72 : List ((Fin 8 → ℤ) × (Fin 8 → ℤ) × (Fin 8 → ℤ)) :=
  (copyList3.filter isQ).flatMap fun a =>
    (copyList3.filter isQ).filterMap fun b =>
      if (-a - b) ∈ coltripTm2 then some (a, b, -a - b) else none

private def qqTriples72Fast : List ((Fin 8 → ℤ) × (Fin 8 → ℤ) × (Fin 8 → ℤ)) :=
  (copyList3.filter isQ).flatMap fun a =>
    (copyList3.filter isQ).filterMap fun b =>
      if rootKey32 (-a - b) ∈ coltripTm2Keys then some (a, b, -a - b) else none

def euTriples18 : List ((Fin 8 → ℤ) × (Fin 8 → ℤ) × (Fin 8 → ℤ)) :=
  (copyList3.filter isEc).flatMap fun a =>
    (copyList3.filter isUc).filterMap fun b =>
      if (-a - b) ∈ coltripTm2 then some (a, b, -a - b) else none

private def euTriples18Fast : List ((Fin 8 → ℤ) × (Fin 8 → ℤ) × (Fin 8 → ℤ)) :=
  (copyList3.filter isEc).flatMap fun a =>
    (copyList3.filter isUc).filterMap fun b =>
      if rootKey32 (-a - b) ∈ coltripTm2Keys then some (a, b, -a - b) else none

def qlTriples36 : List ((Fin 8 → ℤ) × (Fin 8 → ℤ) × (Fin 8 → ℤ)) :=
  (copyList3.filter isQ).flatMap fun a =>
    (copyList3.filter isL).filterMap fun b =>
      if (-a - b) ∈ coltripTbarm2 then some (a, b, -a - b) else none

private def qlTriples36Fast : List ((Fin 8 → ℤ) × (Fin 8 → ℤ) × (Fin 8 → ℤ)) :=
  (copyList3.filter isQ).flatMap fun a =>
    (copyList3.filter isL).filterMap fun b =>
      if rootKey32 (-a - b) ∈ coltripTbarm2Keys then some (a, b, -a - b) else none

def udTriples36 : List ((Fin 8 → ℤ) × (Fin 8 → ℤ) × (Fin 8 → ℤ)) :=
  (copyList3.filter isUc).flatMap fun a =>
    (copyList3.filter isDc).filterMap fun b =>
      if (-a - b) ∈ coltripTbarm2 then some (a, b, -a - b) else none

private def udTriples36Fast : List ((Fin 8 → ℤ) × (Fin 8 → ℤ) × (Fin 8 → ℤ)) :=
  (copyList3.filter isUc).flatMap fun a =>
    (copyList3.filter isDc).filterMap fun b =>
      if rootKey32 (-a - b) ∈ coltripTbarm2Keys then some (a, b, -a - b) else none

def dnuTriples18 : List ((Fin 8 → ℤ) × (Fin 8 → ℤ) × (Fin 8 → ℤ)) :=
  (copyList3.filter isDc).flatMap fun a =>
    (copyList3.filter isNuc).filterMap fun b =>
      if (-a - b) ∈ coltripTm2 then some (a, b, -a - b) else none

private def dnuTriples18Fast : List ((Fin 8 → ℤ) × (Fin 8 → ℤ) × (Fin 8 → ℤ)) :=
  (copyList3.filter isDc).flatMap fun a =>
    (copyList3.filter isNuc).filterMap fun b =>
      if rootKey32 (-a - b) ∈ coltripTm2Keys then some (a, b, -a - b) else none

/-- Explicit `q_2 mod 6` tables per generation `copy1..copy3` (`Fin 3`) for `Q, u^c, d^c, L, e^c`. -/
def copyQ_q2 : Fin 3 → ℤ := ![3, 4, 1]
def copyUc_q2 : Fin 3 → ℤ := ![4, 5, 2]
def copyDc_q2 : Fin 3 → ℤ := ![5, 0, 3]
def copyL_q2 : Fin 3 → ℤ := ![0, 1, 4]
def copyEc_q2 : Fin 3 → ℤ := ![2, 3, 0]

/-- All `81` `4`-generation tuples `(i, j, k, l) ∈ (Fin 3)^4`. -/
def allTuples81 : List (Fin 3 × Fin 3 × Fin 3 × Fin 3) :=
  (List.finRange 3).flatMap fun i =>
    (List.finRange 3).flatMap fun j =>
      (List.finRange 3).flatMap fun k =>
        (List.finRange 3).map fun l => (i, j, k, l)

/-- `(q_1, q_2) mod 6` charges of `Q_i Q_j Q_k L_l` and `u^c_i u^c_j d^c_k e^c_l`. -/
def qqqlCharge (t : Fin 3 × Fin 3 × Fin 3 × Fin 3) : ℤ × ℤ :=
  (4, (copyQ_q2 t.1 + copyQ_q2 t.2.1 + copyQ_q2 t.2.2.1 + copyL_q2 t.2.2.2) % 6)

def uudeCharge (t : Fin 3 × Fin 3 × Fin 3 × Fin 3) : ℤ × ℤ :=
  (4, (copyUc_q2 t.1 + copyUc_q2 t.2.1 + copyDc_q2 t.2.2.1 + copyEc_q2 t.2.2.2) % 6)

/-- Root-level `T_{m2} <-> Tbar_{m2}` mediation predicate for `Q_i Q_j Q_k L_l` and `u^c_i u^c_j d^c_k e^c_l`
under `<theta> != 0` (`t + tb + theta8 = 0`). -/
private def isMedPairQQ_QL (a b c l : Fin 3) : Bool :=
  ((copyAt a.castSucc).filter isQ).any fun r1 =>
    ((copyAt b.castSucc).filter isQ).any fun r2 =>
      let t := -r1 - r2
      (rootKey32 t ∈ coltripTm2Keys) &&
      (((copyAt c.castSucc).filter isQ).any fun r3 =>
        ((copyAt l.castSucc).filter isL).any fun r4 =>
          let tb := -r3 - r4
          (rootKey32 tb ∈ coltripTbarm2Keys) && decide (t + tb + theta8 = 0))

private def isMedPairEU_UD (l a b k : Fin 3) : Bool :=
  ((copyAt l.castSucc).filter isEc).any fun r1 =>
    ((copyAt a.castSucc).filter isUc).any fun r2 =>
      let t := -r1 - r2
      (rootKey32 t ∈ coltripTm2Keys) &&
      (((copyAt b.castSucc).filter isUc).any fun r3 =>
        ((copyAt k.castSucc).filter isDc).any fun r4 =>
          let tb := -r3 - r4
          (rootKey32 tb ∈ coltripTbarm2Keys) && decide (t + tb + theta8 = 0))

def isMediatedQQQL (t : Fin 3 × Fin 3 × Fin 3 × Fin 3) : Bool :=
  let (i, j, k, l) := t
  isMedPairQQ_QL i j k l || isMedPairQQ_QL i k j l || isMedPairQQ_QL j k i l

def isMediatedUUDE (t : Fin 3 × Fin 3 × Fin 3 × Fin 3) : Bool :=
  let (i, j, k, l) := t
  isMedPairEU_UD l i j k || isMedPairEU_UD l j i k

private lemma e9_kac_w_delta_chk :
    (∑ i : Fin 9, kacS6 i * Ten.delta9 i) = 6 ∧
    (∑ i : Fin 9, w9DT i * Ten.delta9 i) = 24 := by
  decide +kernel

private lemma coltripTm2_b16 : allBounded16 coltripTm2 = true := by decide +kernel
private lemma coltripTbarm2_b16 : allBounded16 coltripTbarm2 = true := by decide +kernel

private lemma coltripTm2_bounds : ∀ t ∈ coltripTm2, ∀ i : Fin 8, -16 ≤ t i ∧ t i < 16 :=
  allBounded16_spec coltripTm2_b16

private lemma coltripTbarm2_bounds : ∀ t ∈ coltripTbarm2, ∀ i : Fin 8, -16 ≤ t i ∧ t i < 16 :=
  allBounded16_spec coltripTbarm2_b16

private lemma copyList3_b6 :
    (copyList3.all fun r => (List.finRange 8).all fun i => decide (-6 ≤ r i ∧ r i ≤ 6)) = true := by
  decide +kernel

private lemma copyList3_bounds_kk : ∀ r ∈ copyList3, ∀ i : Fin 8, -6 ≤ r i ∧ r i ≤ 6 := fun r hr i =>
  of_decide_eq_true ((List.all_eq_true.mp ((List.all_eq_true.mp copyList3_b6) r hr)) i (List.mem_finRange i))

private lemma mem_coltripTm2_iff_key {v : Fin 8 → ℤ} (hv : ∀ i : Fin 8, -16 ≤ v i ∧ v i < 16) :
    v ∈ coltripTm2 ↔ rootKey32 v ∈ coltripTm2Keys := by
  constructor
  · intro h; exact List.mem_map.2 ⟨v, h, rfl⟩
  · intro h
    rcases List.mem_map.1 h with ⟨r, hr, hkr⟩
    rw [← rootKey32_inj (coltripTm2_bounds r hr) hv hkr]
    exact hr

private lemma mem_coltripTbarm2_iff_key {v : Fin 8 → ℤ} (hv : ∀ i : Fin 8, -16 ≤ v i ∧ v i < 16) :
    v ∈ coltripTbarm2 ↔ rootKey32 v ∈ coltripTbarm2Keys := by
  constructor
  · intro h; exact List.mem_map.2 ⟨v, h, rfl⟩
  · intro h
    rcases List.mem_map.1 h with ⟨r, hr, hkr⟩
    rw [← rootKey32_inj (coltripTbarm2_bounds r hr) hv hkr]
    exact hr

private lemma filterMap_congr_mem_kk {α β : Type*} (L : List α) (f g : α → Option β)
    (hfg : ∀ x ∈ L, f x = g x) : L.filterMap f = L.filterMap g := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filterMap_cons, hfg x (by simp)]
    rw [ih fun y hy => hfg y (by simp [hy])]

private lemma flatMap_congr_mem_kk {α β : Type*} (L : List α) (f g : α → List β)
    (hfg : ∀ x ∈ L, f x = g x) : L.flatMap f = L.flatMap g := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, hfg x (by simp)]
    rw [ih fun y hy => hfg y (by simp [hy])]

private lemma triples_fast_eq_aux (p1 p2 : (Fin 8 → ℤ) → Bool)
    (pool : List (Fin 8 → ℤ)) (poolK : List ℤ)
    (hiff : ∀ v : Fin 8 → ℤ, (∀ i : Fin 8, -16 ≤ v i ∧ v i < 16) → (v ∈ pool ↔ rootKey32 v ∈ poolK)) :
    (copyList3.filter p1).flatMap (fun a => (copyList3.filter p2).filterMap fun b =>
      if rootKey32 (-a - b) ∈ poolK then some (a, b, -a - b) else none) =
    (copyList3.filter p1).flatMap (fun a => (copyList3.filter p2).filterMap fun b =>
      if (-a - b) ∈ pool then some (a, b, -a - b) else none) := by
  refine flatMap_congr_mem_kk _ _ _ fun a ha => ?_
  have hba := copyList3_bounds_kk a (List.mem_filter.mp ha).1
  refine filterMap_congr_mem_kk _ _ _ fun b hb => ?_
  have hbb := copyList3_bounds_kk b (List.mem_filter.mp hb).1
  have hbd : ∀ i : Fin 8, -16 ≤ (-a - b) i ∧ (-a - b) i < 16 := fun i => by
    have h1 := hba i; have h2 := hbb i; simp only [Pi.sub_apply, Pi.neg_apply]; omega
  simp only [hiff (-a - b) hbd]

private lemma coltrip_perm_chk :
    List.Perm coltrip36 (coltripTm2 ++ coltripTbarm2 ++ coltripTp2 ++ coltripTbarp2) := by
  have hnd : coltrip36.Nodup := (e8Roots_nodup.filter _).filter _
  exact perm_by_keys hnd
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma coltrip_lengths_and_charges_chk :
    coltripTm2.length = 9 ∧ coltripTbarm2.length = 9 ∧
    coltripTp2.length = 9 ∧ coltripTbarp2.length = 9 ∧
    coltripTm2.all (fun r => decide ((z6Grade r, wDTGrade r) ∈ ([(4, 1), (4, 2), (4, 5)] : List (ℤ × ℤ)))) = true ∧
    coltripTbarm2.all (fun r => decide ((z6Grade r, wDTGrade r) ∈ ([(4, 2), (4, 4), (4, 5)] : List (ℤ × ℤ)))) = true ∧
    coltripTp2.all (fun r => decide ((z6Grade r, wDTGrade r) ∈ ([(2, 1), (2, 2), (2, 4)] : List (ℤ × ℤ)))) = true ∧
    coltripTbarp2.all (fun r => decide ((z6Grade r, wDTGrade r) ∈ ([(2, 1), (2, 4), (2, 5)] : List (ℤ × ℤ)))) = true ∧
    d5Leptoquark12.length = 12 ∧
    d5Leptoquark12.all (fun r => decide ((z6Grade r = 0 ∧ wDTGrade r = 1 ∧ EdgeAxes.sixY r = -5) ∨
      (z6Grade r = 0 ∧ wDTGrade r = 5 ∧ EdgeAxes.sixY r = 5))) = true := by
  decide +kernel

private lemma coltripTp2_Tbarp2_coord5_chk :
    (coltripTp2 ++ coltripTbarp2).all (fun r => decide (r 5 = 2)) = true := by
  decide +kernel

private lemma copyList3_coord5_kk : copyList3.all (fun r => decide (r 5 = 1)) = true := by
  decide +kernel

private lemma couplings_fast_chk :
    qqTriples72Fast.length = 72 ∧
    euTriples18Fast.length = 18 ∧
    qlTriples36Fast.length = 36 ∧
    udTriples36Fast.length = 36 ∧
    dnuTriples18Fast.length = 18 := by
  decide +kernel

private lemma kkDiracPairs00_chk :
    kkDiracPairs00.length = 18 ∧
    kkDiracPairs00.all (fun p =>
      decide ((p.1 ∈ coltripTm2 ∧ p.2 ∈ coltripTbarp2) ∨
              (p.1 ∈ coltripTp2 ∧ p.2 ∈ coltripTbarm2))) = true ∧
    kkDiracPairs00.all (fun p => decide (!(p.1 ∈ coltripTm2 && p.2 ∈ coltripTbarm2))) = true := by
  decide +kernel

private lemma copy_species_q2_chk :
    (List.finRange 3).all (fun i =>
      (copyAt i.castSucc).all fun r =>
        (if isQ r then decide (z6Grade r = 1 ∧ wDTGrade r = copyQ_q2 i) else true) &&
        (if isUc r then decide (z6Grade r = 1 ∧ wDTGrade r = copyUc_q2 i) else true) &&
        (if isDc r then decide (z6Grade r = 1 ∧ wDTGrade r = copyDc_q2 i) else true) &&
        (if isL r then decide (z6Grade r = 1 ∧ wDTGrade r = copyL_q2 i) else true) &&
        (if isEc r then decide (z6Grade r = 1 ∧ wDTGrade r = copyEc_q2 i) else true)) = true := by
  decide +kernel

private lemma copy_species_q2_spec :
    ∀ (i : Fin 3) (r : Fin 8 → ℤ), r ∈ copyAt i.castSucc →
      (isQ r = true → z6Grade r = 1 ∧ wDTGrade r = copyQ_q2 i) ∧
      (isUc r = true → z6Grade r = 1 ∧ wDTGrade r = copyUc_q2 i) ∧
      (isDc r = true → z6Grade r = 1 ∧ wDTGrade r = copyDc_q2 i) ∧
      (isL r = true → z6Grade r = 1 ∧ wDTGrade r = copyL_q2 i) ∧
      (isEc r = true → z6Grade r = 1 ∧ wDTGrade r = copyEc_q2 i) := by
  intro i r hr
  have h := (List.all_eq_true.mp ((List.all_eq_true.mp copy_species_q2_chk) i (List.mem_finRange i))) r hr
  simp only [Bool.and_eq_true] at h
  refine ⟨fun hq => ?_, fun hu => ?_, fun hd => ?_, fun hl => ?_, fun he => ?_⟩
  · have h1 := h.1.1.1.1; simp only [hq, ↓reduceIte, decide_eq_true_eq] at h1; exact h1
  · have h1 := h.1.1.1.2; simp only [hu, ↓reduceIte, decide_eq_true_eq] at h1; exact h1
  · have h1 := h.1.1.2; simp only [hd, ↓reduceIte, decide_eq_true_eq] at h1; exact h1
  · have h1 := h.1.2; simp only [hl, ↓reduceIte, decide_eq_true_eq] at h1; exact h1
  · have h1 := h.2; simp only [he, ↓reduceIte, decide_eq_true_eq] at h1; exact h1

private lemma theta8_props_chk :
    theta8 ∈ z6x6Sector 4 0 ∧ theta8 5 = 4 ∧
    z6Grade theta8 = 4 ∧ wDTGrade theta8 = 0 ∧ wDTGrade (-theta8) = 0 ∧
    huDT 5 = -2 ∧ hdDT 5 = -2 := by
  decide +kernel

private lemma thetaTripletMix6_chk :
    thetaTripletMix6.length = 6 ∧
    thetaTripletMix6.all (fun p =>
      decide ((wDTGrade p.1 = 1 ∧ wDTGrade p.2 = 5) ∨
              (wDTGrade p.1 = 2 ∧ wDTGrade p.2 = 4))) = true := by
  decide +kernel

private lemma tm2_45_tbarm2_42_isolation_chk :
    (coltripTm2.filter fun t => decide (wDTGrade t = 5)).length = 3 ∧
    (coltripTbarm2.filter fun tb => decide (wDTGrade tb = 2)).length = 3 ∧
    coltripTm2.all (fun t => coltripTbarm2.all fun tb =>
      (if decide (wDTGrade t = 5) then decide ((wDTGrade t + wDTGrade tb) % 6 ≠ 0) else true) &&
      (if decide (wDTGrade tb = 2) then decide ((wDTGrade t + wDTGrade tb) % 6 ≠ 0) else true)) = true := by
  decide +kernel

private lemma allTuples81_chk :
    allTuples81.length = 81 ∧
    allTuples81.all (fun t => decide ((qqqlCharge t).1 = 4 ∧ (uudeCharge t).1 = 4)) = true ∧
    (allTuples81.filter fun t => decide ((qqqlCharge t).2 ≠ 0)).length = 65 ∧
    (allTuples81.filter fun t => decide ((uudeCharge t).2 ≠ 0)).length = 65 ∧
    (allTuples81.filter isMediatedQQQL).length = 12 ∧
    (allTuples81.filter isMediatedUUDE).length = 12 ∧
    allTuples81.all (fun t =>
      (if isMediatedQQQL t then decide (t.1 = 2 ∨ t.2.1 = 2 ∨ t.2.2.1 = 2 ∨ t.2.2.2 = 2) else true) &&
      (if isMediatedUUDE t then decide (t.1 = 2 ∨ t.2.1 = 2 ∨ t.2.2.1 = 2 ∨ t.2.2.2 = 2) else true)) = true := by
  decide +kernel

private lemma mem_allTuples81 (t : Fin 3 × Fin 3 × Fin 3 × Fin 3) : t ∈ allTuples81 := by
  rcases t with ⟨i, j, k, l⟩
  simp only [allTuples81, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
  exact ⟨i, j, k, l, rfl⟩

/-- **Theorem 1 (`Z6xZ6_KK_ProtonStability_And_ThetaProtection`, `CRY-460`, `shape, not a result`):**
1. **`E_9` KK charge invariance:** `kacS6 · delta9 = 6 ≡ 0 (mod 6)` and `w9DT · delta9 = 24 ≡ 0 (mod 6)`,
   forcing every massive KK level `Nine.ofPair r n` (`n : ℤ`) to carry identical `(q_1, q_2) mod 6`.
2. **Exact KK missing-partner protection at `<theta> = 0`:** `coltrip36` partitions cleanly as
   `T_{m2} (9) + Tbar_{m2} (9) + T_{p2} (9) + Tbar_{p2} (9)`, where ALL `72 + 18 + 36 + 36 + 18`
   matter-triplet couplings hit `T_{m2}, Tbar_{m2}` (`q_1 = 4`), `0` hit `T_{p2}, Tbar_{p2}` (`q_1 = 2`),
   and ALL `18` `(0, 0)`-invariant color-singlet Dirac pairs cross-pair `T_{m2} <-> Tbar_{p2}` and
   `T_{p2} <-> Tbar_{m2}` (`0` `T_{m2} Tbar_{m2}` pairs at `(0, 0)`), eliminating all `162 / 162` `dim-5`
   operators at `O(1 / M_c)`.
3. **`<theta> != 0` residual protection:** `P_F(theta8) = +1` keeps all `dim-4` RPV forbidden to all
   orders; `130 / 162` (`65/81 + 65/81`) `dim-5` flavor tuples have `q_2 != 0` and remain forbidden to
   all orders in `<theta>, <theta^*>`; `<theta>` mixes `T_{m2} <-> Tbar_{m2}` only in `6` triples
   (`(4,1)<->(4,5)` and `(4,2)<->(4,4)`), leaving `T_{m2}(4,5)` and `Tbar_{m2}(4,2)` unmixed to all
   orders; and ALL `24` (`12 + 12`) `T <-> Tbar`-mediated `dim-5` operators contain generation `copy3`
   (`0` in `{1, 2}^4`). -/
theorem Z6xZ6_KK_ProtonStability_And_ThetaProtection :
    ((∑ i : Fin 9, kacS6 i * Ten.delta9 i) = 6 ∧
      (∑ i : Fin 9, kacS6 i * Ten.delta9 i) % 6 = 0 ∧
      (∑ i : Fin 9, w9DT i * Ten.delta9 i) = 24 ∧
      (∑ i : Fin 9, w9DT i * Ten.delta9 i) % 6 = 0 ∧
      ∀ (r : Fin 8 → ℤ) (n : ℤ),
        z6Grade9 (Nine.ofPair r n) = z6Grade r ∧ wDTGrade9 (Nine.ofPair r n) = wDTGrade r) ∧
    (List.Perm coltrip36 (coltripTm2 ++ coltripTbarm2 ++ coltripTp2 ++ coltripTbarp2) ∧
      coltripTm2.length = 9 ∧ coltripTbarm2.length = 9 ∧
      coltripTp2.length = 9 ∧ coltripTbarp2.length = 9 ∧
      (∀ r ∈ coltripTm2, (z6Grade r, wDTGrade r) ∈ ([(4, 1), (4, 2), (4, 5)] : List (ℤ × ℤ))) ∧
      (∀ r ∈ coltripTbarm2, (z6Grade r, wDTGrade r) ∈ ([(4, 2), (4, 4), (4, 5)] : List (ℤ × ℤ))) ∧
      (∀ r ∈ coltripTp2, (z6Grade r, wDTGrade r) ∈ ([(2, 1), (2, 2), (2, 4)] : List (ℤ × ℤ))) ∧
      (∀ r ∈ coltripTbarp2, (z6Grade r, wDTGrade r) ∈ ([(2, 1), (2, 4), (2, 5)] : List (ℤ × ℤ))) ∧
      d5Leptoquark12.length = 12 ∧
      (∀ r ∈ d5Leptoquark12, (z6Grade r = 0 ∧ wDTGrade r = 1 ∧ EdgeAxes.sixY r = -5) ∨
        (z6Grade r = 0 ∧ wDTGrade r = 5 ∧ EdgeAxes.sixY r = 5))) ∧
    ((∀ a ∈ copyList3, ∀ b ∈ copyList3, ∀ t ∈ coltripTp2 ++ coltripTbarp2, a + b + t ≠ 0) ∧
      qqTriples72.length = 72 ∧ euTriples18.length = 18 ∧
      qlTriples36.length = 36 ∧ udTriples36.length = 36 ∧ dnuTriples18.length = 18 ∧
      kkDiracPairs00.length = 18 ∧
      (∀ p ∈ kkDiracPairs00,
        (p.1 ∈ coltripTm2 ∧ p.2 ∈ coltripTbarp2) ∨ (p.1 ∈ coltripTp2 ∧ p.2 ∈ coltripTbarm2)) ∧
      (∀ p ∈ kkDiracPairs00, ¬(p.1 ∈ coltripTm2 ∧ p.2 ∈ coltripTbarm2))) ∧
    (theta8 ∈ z6x6Sector 4 0 ∧ theta8 5 = 4 ∧ (-1 : ℤ) ^ (theta8 5).natAbs = 1 ∧
      z6Grade theta8 = 4 ∧ wDTGrade theta8 = 0 ∧ wDTGrade (-theta8) = 0 ∧
      (∀ a ∈ copyList3, ∀ b ∈ copyList3, ∀ c ∈ copyList3, ∀ p q r s : ℤ,
        (a + b + c + p • theta8 + q • (-theta8) + r • huDT + s • hdDT) 5 % 2 ≠ 0 ∧
        a + b + c + p • theta8 + q • (-theta8) + r • huDT + s • hdDT ≠ 0) ∧
      (∀ (i : Fin 3) (r : Fin 8 → ℤ), r ∈ copyAt i.castSucc →
        (isQ r = true → z6Grade r = 1 ∧ wDTGrade r = copyQ_q2 i) ∧
        (isUc r = true → z6Grade r = 1 ∧ wDTGrade r = copyUc_q2 i) ∧
        (isDc r = true → z6Grade r = 1 ∧ wDTGrade r = copyDc_q2 i) ∧
        (isL r = true → z6Grade r = 1 ∧ wDTGrade r = copyL_q2 i) ∧
        (isEc r = true → z6Grade r = 1 ∧ wDTGrade r = copyEc_q2 i)) ∧
      allTuples81.length = 81 ∧
      (∀ t : Fin 3 × Fin 3 × Fin 3 × Fin 3,
        (qqqlCharge t).1 = 4 ∧ (uudeCharge t).1 = 4 ∧
        (qqqlCharge t).1 ≠ 0 ∧ (uudeCharge t).1 ≠ 0) ∧
      (allTuples81.filter fun t => decide ((qqqlCharge t).2 ≠ 0)).length = 65 ∧
      (allTuples81.filter fun t => decide ((uudeCharge t).2 ≠ 0)).length = 65 ∧
      (∀ (t : Fin 3 × Fin 3 × Fin 3 × Fin 3) (p q : ℤ),
        (qqqlCharge t).2 ≠ 0 → ((qqqlCharge t).2 + p * wDTGrade theta8 + q * wDTGrade (-theta8)) % 6 ≠ 0) ∧
      (∀ (t : Fin 3 × Fin 3 × Fin 3 × Fin 3) (p q : ℤ),
        (uudeCharge t).2 ≠ 0 → ((uudeCharge t).2 + p * wDTGrade theta8 + q * wDTGrade (-theta8)) % 6 ≠ 0) ∧
      thetaTripletMix6.length = 6 ∧
      (∀ p ∈ thetaTripletMix6,
        (wDTGrade p.1 = 1 ∧ wDTGrade p.2 = 5) ∨ (wDTGrade p.1 = 2 ∧ wDTGrade p.2 = 4)) ∧
      (∀ t ∈ coltripTm2, wDTGrade t = 5 → ∀ tb ∈ coltripTbarm2, ∀ p q : ℤ,
        (wDTGrade t + wDTGrade tb + p * wDTGrade theta8 + q * wDTGrade (-theta8)) % 6 ≠ 0) ∧
      (∀ tb ∈ coltripTbarm2, wDTGrade tb = 2 → ∀ t ∈ coltripTm2, ∀ p q : ℤ,
        (wDTGrade t + wDTGrade tb + p * wDTGrade theta8 + q * wDTGrade (-theta8)) % 6 ≠ 0) ∧
      (allTuples81.filter isMediatedQQQL).length = 12 ∧
      (allTuples81.filter isMediatedUUDE).length = 12 ∧
      (∀ t : Fin 3 × Fin 3 × Fin 3 × Fin 3,
        isMediatedQQQL t = true → t.1 = 2 ∨ t.2.1 = 2 ∨ t.2.2.1 = 2 ∨ t.2.2.2 = 2) ∧
      (∀ t : Fin 3 × Fin 3 × Fin 3 × Fin 3,
        isMediatedUUDE t = true → t.1 = 2 ∨ t.2.1 = 2 ∨ t.2.2.1 = 2 ∨ t.2.2.2 = 2)) := by
  rcases e9_kac_w_delta_chk with ⟨hk6, hw24⟩
  have he9_inv : ∀ (r : Fin 8 → ℤ) (n : ℤ),
      z6Grade9 (Nine.ofPair r n) = z6Grade r ∧ wDTGrade9 (Nine.ofPair r n) = wDTGrade r := by
    intro r n
    constructor
    · have h : (∑ i : Fin 9, kacS6 i * Nine.ofPair r n i) = r 5 + 6 * n := by
        simp [kacS6, Nine.ofPair, sum_univ_9]; ring
      unfold z6Grade9 z6Grade
      rw [h]; omega
    · have h : (∑ i : Fin 9, w9DT i * Nine.ofPair r n i) =
          (r 3 + r 4 + r 5 + r 6 + 3 * r 7) + 24 * n := by
        simp [w9DT, Nine.ofPair, sum_univ_9]; ring
      unfold wDTGrade9 wDTGrade
      simp only [h]
      omega
  rcases coltrip_lengths_and_charges_chk with
    ⟨htm2, htb2, htp2, htbp2, hct1, hct2, hct3, hct4, hlq_len, hlq_ch⟩
  have hzero_tp2 : ∀ a ∈ copyList3, ∀ b ∈ copyList3, ∀ t ∈ coltripTp2 ++ coltripTbarp2,
      a + b + t ≠ 0 := by
    intro a ha b hb t ht heq
    have ha5 : a 5 = 1 := of_decide_eq_true ((List.all_eq_true.mp copyList3_coord5_kk) a ha)
    have hb5 : b 5 = 1 := of_decide_eq_true ((List.all_eq_true.mp copyList3_coord5_kk) b hb)
    have ht5 : t 5 = 2 := of_decide_eq_true ((List.all_eq_true.mp coltripTp2_Tbarp2_coord5_chk) t ht)
    have hc := congrFun heq 5
    simp only [Pi.add_apply, Pi.zero_apply] at hc
    omega
  have hqq_eq : qqTriples72Fast = qqTriples72 :=
    triples_fast_eq_aux isQ isQ coltripTm2 coltripTm2Keys (fun _ hv => mem_coltripTm2_iff_key hv)
  have heu_eq : euTriples18Fast = euTriples18 :=
    triples_fast_eq_aux isEc isUc coltripTm2 coltripTm2Keys (fun _ hv => mem_coltripTm2_iff_key hv)
  have hql_eq : qlTriples36Fast = qlTriples36 :=
    triples_fast_eq_aux isQ isL coltripTbarm2 coltripTbarm2Keys (fun _ hv => mem_coltripTbarm2_iff_key hv)
  have hud_eq : udTriples36Fast = udTriples36 :=
    triples_fast_eq_aux isUc isDc coltripTbarm2 coltripTbarm2Keys (fun _ hv => mem_coltripTbarm2_iff_key hv)
  have hdnu_eq : dnuTriples18Fast = dnuTriples18 :=
    triples_fast_eq_aux isDc isNuc coltripTm2 coltripTm2Keys (fun _ hv => mem_coltripTm2_iff_key hv)
  rcases couplings_fast_chk with ⟨hqq_l, heu_l, hql_l, hud_l, hdnu_l⟩
  rcases kkDiracPairs00_chk with ⟨hkk_l, hkk_cross, hkk_no_m2⟩
  rcases theta8_props_chk with ⟨hth_mem, hth5, hth_q1, hth_q2, hnth_q2, hhu5, hhd5⟩
  have hrpv : ∀ a ∈ copyList3, ∀ b ∈ copyList3, ∀ c ∈ copyList3, ∀ p q r s : ℤ,
      (a + b + c + p • theta8 + q • (-theta8) + r • huDT + s • hdDT) 5 % 2 ≠ 0 ∧
      a + b + c + p • theta8 + q • (-theta8) + r • huDT + s • hdDT ≠ 0 := by
    intro a ha b hb c hc p q r s
    have ha5 : a 5 = 1 := of_decide_eq_true ((List.all_eq_true.mp copyList3_coord5_kk) a ha)
    have hb5 : b 5 = 1 := of_decide_eq_true ((List.all_eq_true.mp copyList3_coord5_kk) b hb)
    have hc5 : c 5 = 1 := of_decide_eq_true ((List.all_eq_true.mp copyList3_coord5_kk) c hc)
    have hsum : (a + b + c + p • theta8 + q • (-theta8) + r • huDT + s • hdDT) 5 =
        3 + 4 * p - 4 * q - 2 * r - 2 * s := by
      simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul,
        ha5, hb5, hc5, hth5, hhu5, hhd5]
      ring
    have hmod : (a + b + c + p • theta8 + q • (-theta8) + r • huDT + s • hdDT) 5 % 2 ≠ 0 := by
      rw [hsum]; omega
    refine ⟨hmod, fun h0 => ?_⟩
    have hz := congrFun h0 5
    simp only [Pi.zero_apply] at hz
    omega
  rcases allTuples81_chk with ⟨ht81_l, hq1_4, hqqql_65, huude_65, hmedQ_l, hmedU_l, hmed_c3⟩
  rcases thetaTripletMix6_chk with ⟨hmix_l, hmix_q⟩
  rcases tm2_45_tbarm2_42_isolation_chk with ⟨_, _, hiso⟩
  refine ⟨⟨hk6, by omega, hw24, by omega, he9_inv⟩,
    ⟨coltrip_perm_chk, htm2, htb2, htp2, htbp2,
      fun r hr => of_decide_eq_true ((List.all_eq_true.mp hct1) r hr),
      fun r hr => of_decide_eq_true ((List.all_eq_true.mp hct2) r hr),
      fun r hr => of_decide_eq_true ((List.all_eq_true.mp hct3) r hr),
      fun r hr => of_decide_eq_true ((List.all_eq_true.mp hct4) r hr),
      hlq_len, fun r hr => of_decide_eq_true ((List.all_eq_true.mp hlq_ch) r hr)⟩,
    ⟨hzero_tp2, hqq_eq ▸ hqq_l, heu_eq ▸ heu_l, hql_eq ▸ hql_l, hud_eq ▸ hud_l, hdnu_eq ▸ hdnu_l,
      hkk_l, fun p hp => of_decide_eq_true ((List.all_eq_true.mp hkk_cross) p hp),
      fun p hp => by
        have h := (List.all_eq_true.mp hkk_no_m2) p hp
        simp only [decide_eq_true_eq, Bool.not_eq_true', Bool.and_eq_false_iff,
          decide_eq_false_iff_not] at h
        rintro ⟨h1, h2⟩
        rcases h with h | h <;> exact h (by assumption)⟩,
    ⟨hth_mem, hth5, by rw [hth5]; decide, hth_q1, hth_q2, hnth_q2, hrpv, copy_species_q2_spec, ht81_l,
      fun t => by
        have h := of_decide_eq_true ((List.all_eq_true.mp hq1_4) t (mem_allTuples81 t))
        exact ⟨h.1, h.2, by omega, by omega⟩,
      hqqql_65, huude_65,
      fun t p q hne => by
        rw [hth_q2, hnth_q2]
        have hlt : 0 ≤ (qqqlCharge t).2 ∧ (qqqlCharge t).2 < 6 := by
          unfold qqqlCharge; omega
        have hm : (qqqlCharge t).2 % 6 = (qqqlCharge t).2 := Int.emod_eq_of_lt hlt.1 hlt.2
        simpa [hm] using hne,
      fun t p q hne => by
        rw [hth_q2, hnth_q2]
        have hlt : 0 ≤ (uudeCharge t).2 ∧ (uudeCharge t).2 < 6 := by
          unfold uudeCharge; omega
        have hm : (uudeCharge t).2 % 6 = (uudeCharge t).2 := Int.emod_eq_of_lt hlt.1 hlt.2
        simpa [hm] using hne,
      hmix_l, fun p hp => of_decide_eq_true ((List.all_eq_true.mp hmix_q) p hp),
      fun t ht hq5 tb htb p q => by
        have h1 := (List.all_eq_true.mp ((List.all_eq_true.mp hiso) t ht)) tb htb
        simp only [Bool.and_eq_true] at h1
        have h2 := h1.1
        rw [decide_eq_true hq5] at h2
        simp only [ite_true, decide_eq_true_eq] at h2
        rw [hth_q2, hnth_q2]
        simpa using h2,
      fun tb htb hq2 t ht p q => by
        have h1 := (List.all_eq_true.mp ((List.all_eq_true.mp hiso) t ht)) tb htb
        simp only [Bool.and_eq_true] at h1
        have h2 := h1.2
        rw [decide_eq_true hq2] at h2
        simp only [ite_true, decide_eq_true_eq] at h2
        rw [hth_q2, hnth_q2]
        simpa using h2,
      hmedQ_l, hmedU_l,
      fun t ht => by
        have h1 := (List.all_eq_true.mp hmed_c3) t (mem_allTuples81 t)
        simp only [Bool.and_eq_true, ht, ite_true, decide_eq_true_eq] at h1
        exact h1.1,
      fun t ht => by
        have h1 := (List.all_eq_true.mp hmed_c3) t (mem_allTuples81 t)
        simp only [Bool.and_eq_true, ht, ite_true, decide_eq_true_eq] at h1
        exact h1.2⟩⟩


/-! ## §2 Exact `Spin(8)` Lift of the `30`-Tick `E_8` Coxeter Clock & Exact 1-Loop Betas (`CRY-082`, `CRY-146`) -/

/-- Orthonormal wire transform `wiresB = 2 * to_wires` from `tower/wires.py`: `wiresB * wiresBᵀ = 4 • E8lit`. -/
def wiresB : Matrix (Fin 8) (Fin 8) ℤ :=
  !![ 1, -1, -1, -1, -1, -1, -1,  1;
      2,  2,  0,  0,  0,  0,  0,  0;
     -2,  2,  0,  0,  0,  0,  0,  0;
      0, -2,  2,  0,  0,  0,  0,  0;
      0,  0, -2,  2,  0,  0,  0,  0;
      0,  0,  0, -2,  2,  0,  0,  0;
      0,  0,  0,  0, -2,  2,  0,  0;
      0,  0,  0,  0,  0, -2,  2,  0]

/-- `E_8` bipartite Coxeter element `M_t = S_B S_A` in Bourbaki node basis (`COL_A = [0,3,5,7]`, `COL_B = [1,2,4,6]`). -/
def MtNode8 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![-1,  0,  1,  0,  0,  0,  0,  0;
      0,  0,  1, -1,  1,  0,  0,  0;
     -1,  1,  1, -1,  1,  0,  0,  0;
      0,  1,  1, -1,  1,  0,  0,  0;
      0,  1,  1, -1,  1, -1,  1,  0;
      0,  0,  0,  0,  1, -1,  1,  0;
      0,  0,  0,  0,  1, -1,  1, -1;
      0,  0,  0,  0,  0,  0,  1, -1]

/-- Cleared integer Clifford element `(2 sqrt 2) * gamma(uhat_j) = ∑_a wiresB j a • gamma8 a`. -/
def gammaNodeInt (j : Fin 8) : Matrix (Fin 16) (Fin 16) ℤ :=
  ∑ a : Fin 8, wiresB j a • ChiralCliffordAndKasner.gamma8 a

/-- Exact normalized real Clifford element `gamma(uhat_j)` (`gammaNodeR j ^ 2 = 1`). -/
noncomputable def gammaNodeR (j : Fin 8) : Matrix (Fin 16) (Fin 16) ℝ :=
  (1 / (2 * Real.sqrt 2) : ℝ) • (gammaNodeInt j).map (Int.cast : ℤ → ℝ)

/-- Exact `Spin(8)` lift `tilde_Mt` directly as the 8-fold Clifford product `S_B S_A` over `ℝ`. -/
noncomputable def tildeMt16R : Matrix (Fin 16) (Fin 16) ℝ :=
  gammaNodeR 6 * gammaNodeR 4 * gammaNodeR 2 * gammaNodeR 1 *
    gammaNodeR 7 * gammaNodeR 5 * gammaNodeR 3 * gammaNodeR 0

/-- Fast `Mat16L` representation of `ChiralCliffordAndKasner.gamma8 0..7`. -/
def gamma8L : Fin 8 → Mat16L
  | ⟨0, _⟩ => matMulL (hatTL 0) (hatTL 5)
  | ⟨1, _⟩ => matMulL (hatTL 2) (hatTL 5)
  | ⟨2, _⟩ => matMulL (matMulL (hatTL 0) (hatTL 2)) (hatTL 5)
  | ⟨3, _⟩ => matMulL (matMulL (hatTL 1) (hatTL 5)) (hatTL 6)
  | ⟨4, _⟩ => matMulL (matMulL (hatTL 4) (hatTL 5)) (hatTL 7)
  | ⟨5, _⟩ => matMulL (matMulL (matMulL (hatTL 0) (hatTL 3)) (hatTL 4)) (hatTL 5)
  | ⟨6, _⟩ => matMulL (matMulL (matMulL (hatTL 1) (hatTL 5)) (hatTL 6)) (hatTL 7)
  | ⟨7, _⟩ => matMulL (matMulL (matMulL (matMulL (matMulL (matMulL (hatTL 0) (hatTL 0)) (hatTL 0)) (hatTL 1)) (hatTL 3)) (hatTL 5)) (hatTL 4)

def gammaNodeL (j : Fin 8) : Mat16L :=
  (List.finRange 8).foldl (fun acc a => matAdd16L acc (matScale16L (wiresB j a) (gamma8L a))) zero16L

def gammaNodeProdL : Mat16L :=
  matMulL (matMulL (matMulL (matMulL (matMulL (matMulL (matMulL
    (gammaNodeL 6) (gammaNodeL 4)) (gammaNodeL 2)) (gammaNodeL 1))
    (gammaNodeL 7)) (gammaNodeL 5)) (gammaNodeL 3)) (gammaNodeL 0)

def tildeMt16L : Mat16L := [
  [0,0,0,0,0,0,-4,0,0,0,0,0,0,0,0,0],
  [2,2,-2,2,0,0,0,0,0,0,0,0,0,0,0,0],
  [-2,2,0,0,-2,-2,0,0,0,0,0,0,0,0,0,0],
  [0,0,-2,-2,2,-2,0,0,0,0,0,0,0,0,0,0],
  [2,0,0,-2,-2,0,0,-2,0,0,0,0,0,0,0,0],
  [0,2,2,0,2,0,0,-2,0,0,0,0,0,0,0,0],
  [0,-2,0,2,0,-2,0,-2,0,0,0,0,0,0,0,0],
  [2,0,2,0,0,-2,0,2,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,-1,1,-1,-3,-1,1,-1,1],
  [0,0,0,0,0,0,0,0,1,-1,1,-1,1,-1,-3,-1],
  [0,0,0,0,0,0,0,0,1,-1,1,-1,1,3,1,-1],
  [0,0,0,0,0,0,0,0,-1,-3,-1,1,-1,1,-1,1],
  [0,0,0,0,0,0,0,0,-1,1,3,1,-1,1,-1,1],
  [0,0,0,0,0,0,0,0,-1,1,-1,1,3,1,-1,1],
  [0,0,0,0,0,0,0,0,3,1,-1,1,-1,1,-1,1],
  [0,0,0,0,0,0,0,0,-1,1,-1,1,-1,1,-1,-3]
]

def m2L : Mat16L := [
  [0,1,0,-1,0,1,0,1,0,0,0,0,0,0,0,0],
  [1,0,-1,0,1,0,-1,0,0,0,0,0,0,0,0,0],
  [0,0,-1,1,0,0,1,1,0,0,0,0,0,0,0,0],
  [1,-1,0,0,-1,1,0,0,0,0,0,0,0,0,0,0],
  [-1,0,0,1,0,1,-1,0,0,0,0,0,0,0,0,0],
  [0,1,-1,0,-1,0,0,-1,0,0,0,0,0,0,0,0],
  [-1,-1,-1,-1,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,-1,-1,-1,1,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,1,0,0,1,-1,0,-1],
  [0,0,0,0,0,0,0,0,-1,0,1,-1,0,0,1,0],
  [0,0,0,0,0,0,0,0,0,1,0,0,1,1,0,1],
  [0,0,0,0,0,0,0,0,-1,0,-1,1,0,0,1,0],
  [0,0,0,0,0,0,0,0,0,-1,0,0,1,1,0,-1],
  [0,0,0,0,0,0,0,0,-1,0,1,1,0,0,-1,0],
  [0,0,0,0,0,0,0,0,-1,0,-1,-1,0,0,-1,0],
  [0,0,0,0,0,0,0,0,0,-1,0,0,1,-1,0,1]
]

def m4L : Mat16L := [
  [0,1,-1,0,0,-1,-1,0,0,0,0,0,0,0,0,0],
  [0,1,1,0,0,1,-1,0,0,0,0,0,0,0,0,0],
  [0,-1,0,-1,-1,0,-1,0,0,0,0,0,0,0,0,0],
  [0,1,0,-1,-1,0,1,0,0,0,0,0,0,0,0,0],
  [1,0,0,1,-1,0,0,-1,0,0,0,0,0,0,0,0],
  [1,0,0,-1,1,0,0,-1,0,0,0,0,0,0,0,0],
  [-1,0,1,0,0,-1,0,-1,0,0,0,0,0,0,0,0],
  [1,0,1,0,0,-1,0,1,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,-1,0,1,1,-1],
  [0,0,0,0,0,0,0,0,0,0,0,-1,0,1,-1,1],
  [0,0,0,0,0,0,0,0,-1,-1,1,0,1,0,0,0],
  [0,0,0,0,0,0,0,0,-1,-1,-1,0,-1,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,1,0,1,-1,-1],
  [0,0,0,0,0,0,0,0,0,0,0,1,0,1,1,1],
  [0,0,0,0,0,0,0,0,1,-1,1,0,-1,0,0,0],
  [0,0,0,0,0,0,0,0,1,-1,-1,0,1,0,0,0]
]

def m5L : Mat16L := [
  [1,0,-1,0,0,1,0,1,0,0,0,0,0,0,0,0],
  [0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [-1,0,1,0,0,1,0,1,0,0,0,0,0,0,0,0],
  [0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0],
  [-1,0,-1,0,1,0,-1,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,-1,1,-1,-1,0,0,0,0,0,0,0,0],
  [-1,0,-1,0,-1,0,1,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,-1,-1,-1,1,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,1,1,0,0,1,0,0,1],
  [0,0,0,0,0,0,0,0,-1,1,0,0,1,0,0,-1],
  [0,0,0,0,0,0,0,0,0,0,1,1,0,1,1,0],
  [0,0,0,0,0,0,0,0,0,0,-1,1,0,-1,1,0],
  [0,0,0,0,0,0,0,0,-1,-1,0,0,1,0,0,1],
  [0,0,0,0,0,0,0,0,0,0,-1,1,0,1,-1,0],
  [0,0,0,0,0,0,0,0,0,0,-1,-1,0,1,1,0],
  [0,0,0,0,0,0,0,0,-1,1,0,0,-1,0,0,1]
]

def tildeMt16Z : Matrix (Fin 16) (Fin 16) ℤ := toMat16 tildeMt16L
def M2Z : Matrix (Fin 16) (Fin 16) ℤ := toMat16 m2L
def M4Z : Matrix (Fin 16) (Fin 16) ℤ := toMat16 m4L
def M5Z : Matrix (Fin 16) (Fin 16) ℤ := toMat16 m5L

/-- Exact `16 x 16` rational `Spin(8)` lift `tilde_Mt` (`= (1/4) • tildeMt16Z`). -/
def tildeMt16 : Matrix (Fin 16) (Fin 16) ℚ :=
  (1 / 4 : ℚ) • tildeMt16Z.map (Int.cast : ℤ → ℚ)

private def conjMtL (j : Fin 8) : Mat16L :=
  matMulL (matMulL tildeMt16L (gammaNodeL j)) (matTransL tildeMt16L)

private def targetMtL (j : Fin 8) : Mat16L :=
  matScale16L 16 ((List.finRange 8).foldl
    (fun acc i => matAdd16L acc (matScale16L (MtNode8 i j) (gammaNodeL i))) zero16L)

private lemma toMat16_gamma8L (a : Fin 8) : toMat16 (gamma8L a) = ChiralCliffordAndKasner.gamma8 a := by
  fin_cases a <;>
    simp [gamma8L, ChiralCliffordAndKasner.gamma8, toMat16_mul, toMat16_hatTL]

private lemma toMat16_gammaNodeL (j : Fin 8) : toMat16 (gammaNodeL j) = gammaNodeInt j := by
  unfold gammaNodeL gammaNodeInt
  rw [toMat16_foldl_add, toMat16_zero16L, zero_add]
  simp only [toMat16_matScale16L, toMat16_gamma8L, ← Fin.sum_univ_def]

private lemma wiresB_gram_chk :
    wiresB * wiresBᵀ = (4 : ℤ) • E8lit := by
  decide +kernel

private lemma MtNode8_props_chk :
    MtNode8 ^ 15 = -1 ∧ MtNode8.trace = -1 ∧
    ((List.finRange 8).all fun j => (List.finRange 8).all fun i =>
      MtNode8 i j ==
        TitsShift.s8 6 (TitsShift.s8 4 (TitsShift.s8 2 (TitsShift.s8 1
          (TitsShift.s8 7 (TitsShift.s8 5 (TitsShift.s8 3
            (TitsShift.s8 0 (Pi.single j (1 : ℤ))))))))) i) = true := by
  decide +kernel

private lemma tildeMt16L_checks :
    mat16EqL gammaNodeProdL (matScale16L 1024 tildeMt16L) = true ∧
    mat16EqL (matMulL tildeMt16L (matTransL tildeMt16L)) (matScale16L 16 oneL) = true ∧
    mat16EqL (matMulL tildeMt16L tildeMt16L) (matScale16L 8 m2L) = true ∧
    mat16EqL (matMulL m2L m2L) (matScale16L 2 m4L) = true ∧
    mat16EqL (matMulL m4L tildeMt16L) (matScale16L 4 m5L) = true ∧
    mat16EqL (matMulL (matMulL m5L m5L) m5L) (matScale16L 8 pf16L) = true ∧
    mat16EqL (matMulL pf16L pf16L) oneL = true ∧
    mat16EqL (matMulL tildeMt16L pf16L) (matMulL pf16L tildeMt16L) = true ∧
    (List.finRange 8).all (fun j => mat16EqL (conjMtL j) (targetMtL j)) = true := by
  decide +kernel

private lemma tildeMt16Z_traces_chk :
    tildeMt16Z.trace = -4 ∧
    (∑ i : Fin 8, tildeMt16Z ⟨i.val, by omega⟩ ⟨i.val, by omega⟩) = 0 ∧
    (∑ i : Fin 8, tildeMt16Z ⟨i.val + 8, by omega⟩ ⟨i.val + 8, by omega⟩) = -4 := by
  decide +kernel

private lemma gammaNodeInt_sq (j : Fin 8) :
    gammaNodeInt j * gammaNodeInt j = (8 : ℤ) • 1 ∧ (gammaNodeInt j)ᵀ = gammaNodeInt j := by
  obtain ⟨hsym8, hcliff8, _, _⟩ := ChiralCliffordAndKasner.gamma8_symm_clifford_and_PF16
  constructor
  · have hsum_sq : (∑ a : Fin 8, wiresB j a * wiresB j a) = 8 := by
      have hm := congrFun (congrFun wiresB_gram_chk j) j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul] at hm
      have hdiag : E8lit j j = 2 := by fin_cases j <;> decide
      rw [hdiag] at hm
      norm_num at hm
      exact hm
    unfold gammaNodeInt
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hdiag_mul : ∀ a b : Fin 8,
        (wiresB j a * wiresB j b) • (ChiralCliffordAndKasner.gamma8 a * ChiralCliffordAndKasner.gamma8 b) +
        (wiresB j b * wiresB j a) • (ChiralCliffordAndKasner.gamma8 b * ChiralCliffordAndKasner.gamma8 a) =
          (wiresB j a * wiresB j b) •
            ((if a = b then (2 : ℤ) else 0) • (1 : Matrix (Fin 16) (Fin 16) ℤ)) := by
      intro a b
      rw [mul_comm (wiresB j b) (wiresB j a), ← smul_add, hcliff8 a b]
    have h2 : (2 : ℤ) • (∑ a : Fin 8, ∑ b : Fin 8,
        (wiresB j a * wiresB j b) •
          (ChiralCliffordAndKasner.gamma8 a * ChiralCliffordAndKasner.gamma8 b)) =
        (16 : ℤ) • (1 : Matrix (Fin 16) (Fin 16) ℤ) := by
      have hswap : ∑ a : Fin 8, ∑ b : Fin 8,
            (wiresB j a * wiresB j b) •
              (ChiralCliffordAndKasner.gamma8 a * ChiralCliffordAndKasner.gamma8 b) =
          ∑ b : Fin 8, ∑ a : Fin 8,
            (wiresB j a * wiresB j b) •
              (ChiralCliffordAndKasner.gamma8 a * ChiralCliffordAndKasner.gamma8 b) :=
        Finset.sum_comm
      rw [two_smul]
      conv_lhs =>
        arg 2
        rw [hswap]
      rw [← Finset.sum_add_distrib]
      have hinner : ∀ a : Fin 8,
          (∑ b : Fin 8, (wiresB j a * wiresB j b) •
              (ChiralCliffordAndKasner.gamma8 a * ChiralCliffordAndKasner.gamma8 b)) +
          (∑ b : Fin 8, (wiresB j b * wiresB j a) •
              (ChiralCliffordAndKasner.gamma8 b * ChiralCliffordAndKasner.gamma8 a)) =
          (2 * (wiresB j a * wiresB j a)) • (1 : Matrix (Fin 16) (Fin 16) ℤ) := by
        intro a
        rw [← Finset.sum_add_distrib]
        simp_rw [hdiag_mul]
        rw [Finset.sum_eq_single a
          (fun b _ hba => by simp [Ne.symm hba])
          (fun ha => (ha (Finset.mem_univ a)).elim)]
        simp only [ite_true, smul_smul]
        rw [mul_comm _ (2 : ℤ)]
      simp_rw [hinner, ← Finset.sum_smul, ← Finset.mul_sum, hsum_sq]
      norm_num
    ext r c
    have hrc := congrFun (congrFun h2 r) c
    simp only [Matrix.smul_apply, smul_eq_mul] at hrc ⊢
    omega
  · unfold gammaNodeInt
    simp only [Matrix.transpose_sum, Matrix.transpose_smul, hsym8]

/-- Light Higgs `4`-root sector `(H_u, H_d)` (`n_H = 2` complex doublets) inside `z6x6Sector 4 0`. -/
def higgs40 : List (Fin 8 → ℤ) :=
  (z6x6Sector 4 0).filter fun r => decide (r ∈ higgs24_TG)

/-- Asymptotic-freedom-positive 1-loop SM beta coefficients `b_i^{AF} = -b_i` (`b_i^{AF} > 0` grows in IR). -/
def b1AF (L_Weyl L_Higgs : List (Fin 8 → ℤ)) : ℚ := -b1FromRoots L_Weyl L_Higgs
def b2AF (L_Weyl L_Higgs : List (Fin 8 → ℤ)) : ℚ := -b2FromRoots L_Weyl L_Higgs
def b3AF (L_Weyl L_Higgs : List (Fin 8 → ℤ)) : ℚ := -b3FromRoots L_Weyl L_Higgs

/-- Unification triangle ratio `B_{123} = (b_2 - b_3) / (b_1 - b_2)`. -/
def B123 (b1 b2 b3 : ℚ) : ℚ := (b2 - b3) / (b1 - b2)

/-- 1-loop weak mixing angle `sin^2 theta_W(t) = 3(1 - b_2 t) / (8 - (5 b_1 + 3 b_2) t)` with AF-positive `b_i`. -/
def sin2ThetaW1Loop (b1 b2 t : ℚ) : ℚ :=
  3 * (1 - b2 * t) / (8 - (5 * b1 + 3 * b2) * t)

/-- `Z_5` (`SU(5)_{vis} x SU(5)_{hid}`) orbifold grading `r 4 % 5`. -/
def z5SU5Grade (r : Fin 8 → ℤ) : ℤ := r 4 % 5

/-- Sector `k` of `e8Roots` under `z5SU5Grade`. -/
def su5Sector (k : ℤ) : List (Fin 8 → ℤ) :=
  e8Roots.filter fun r => decide (z5SU5Grade r = k)

/-- Visible `(24, 1)` `20` roots (`a4RootsList`) and hidden `(1, 24)` `20` roots (`SU(5)_{vis}`-blind). -/
def su5Vis20 : List (Fin 8 → ℤ) := a4RootsList
def su5Hid20 : List (Fin 8 → ℤ) :=
  e8Roots.filter fun r =>
    decide (pair8 r (Roof.node 0) = 0 ∧ pair8 r (Roof.node 1) = 0 ∧
      pair8 r (Roof.node 2) = 0 ∧ pair8 r (Roof.node 3) = 0)

/-- Canonical `4` simple roots of `SU(5)' = (1, 24)` inside `E_8`. -/
def su5HidSimple : Fin 4 → (Fin 8 → ℤ) :=
  ![Roof.node 7, Roof.node 6, Roof.node 5, ![2, 3, 4, 6, 5, 3, 2, 1]]

/-- `SU(5)'` Dynkin index `T(L) = ∑_{r ∈ L} (pair8 r (Roof.node 7) / 2)^2`. -/
def dynkinHid (L : List (Fin 8 → ℤ)) : ℚ :=
  (L.map fun r => ((pair8 r (Roof.node 7) : ℚ) / 2) ^ 2).sum

/-- `Z_5` hidden `SU(5)'` 1-loop beta coefficient (`< 0` is asymptotically free):
`b_0 = -(11/3) T(24) + (2/3) (T_{SYM} + T_{Weyl}) + (1/3) T_{Scalar}`. -/
def su5HidBeta0 (L_SYM L_Weyl L_Scalar : List (Fin 8 → ℤ)) : ℚ :=
  -(11 / 3 : ℚ) * dynkinHid su5Hid20 +
    (2 / 3 : ℚ) * (dynkinHid L_SYM + dynkinHid L_Weyl) +
    (1 / 3 : ℚ) * dynkinHid L_Scalar

private lemma higgs40_chk :
    higgs40.length = 4 ∧
    (higgs40.filter fun r => decide (r ∈ coltrip36)).length = 0 ∧
    (higgs40.filter fun r => decide (r ∈ d5Leptoquark12)).length = 0 ∧
    (higgs40.map fun r => EdgeAxes.sixY r ^ 2).sum = 36 ∧
    (higgs40.map fun r => EdgeAxes.twoT3 r ^ 2).sum = 4 ∧
    (higgs40.map fun r => EdgeAxes.c1 r ^ 2).sum = 0 := by
  decide +kernel

private lemma su5_hid_dynkin_chk :
    (su5Sector 0).length = 40 ∧ (su5Sector 1).length = 50 ∧ (su5Sector 2).length = 50 ∧
    (su5Sector 3).length = 50 ∧ (su5Sector 4).length = 50 ∧
    su5Vis20.length = 20 ∧ su5Hid20.length = 20 ∧
    ((List.finRange 4).all fun i => (List.finRange 4).all fun j =>
      pair8 (su5HidSimple i) (su5HidSimple j) == CartanMatrix.A 4 i j) = true ∧
    ((List.finRange 4).all fun i => decide (su5HidSimple i ∈ su5Hid20)) = true ∧
    ((List.finRange 4).all fun i =>
      ((su5Hid20.map fun r => pair8 r (su5HidSimple i) ^ 2).sum == 20) &&
      (((su5Sector 1).map fun r => pair8 r (su5HidSimple i) ^ 2).sum == 20) &&
      (((su5Sector 2).map fun r => pair8 r (su5HidSimple i) ^ 2).sum == 30) &&
      (((su5Sector 3).map fun r => pair8 r (su5HidSimple i) ^ 2).sum == 30) &&
      (((su5Sector 4).map fun r => pair8 r (su5HidSimple i) ^ 2).sum == 20)) = true := by
  decide +kernel

private lemma dynkinHid_eq_sum (L : List (Fin 8 → ℤ)) :
    dynkinHid L = (((L.map fun r => pair8 r (su5HidSimple 0) ^ 2).sum : ℤ) : ℚ) / 4 := by
  unfold dynkinHid
  have hs0 : su5HidSimple 0 = Roof.node 7 := rfl
  rw [hs0]
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    push_cast; ring

private lemma dynkinHid_append (A B : List (Fin 8 → ℤ)) :
    dynkinHid (A ++ B) = dynkinHid A + dynkinHid B := by
  unfold dynkinHid
  simp only [List.map_append, List.sum_append]

private lemma dynkinT1_eq_Z_local (L : List (Fin 8 → ℤ)) :
    dynkinT1 L = (((L.map fun r => EdgeAxes.sixY r ^ 2).sum : ℤ) : ℚ) / 60 := by
  unfold dynkinT1
  rw [list_sum_sq_div L qY EdgeAxes.sixY 6 qY_eq_EdgeAxes]
  ring

private lemma dynkinT2_eq_Z_local (L : List (Fin 8 → ℤ)) :
    dynkinT2 L = (((L.map fun r => EdgeAxes.twoT3 r ^ 2).sum : ℤ) : ℚ) / 4 := by
  unfold dynkinT2
  rw [list_sum_sq_div L qT3L EdgeAxes.twoT3 2 qT3L_eq_EdgeAxes]
  ring

private lemma dynkinT3_eq_Z_local (L : List (Fin 8 → ℤ)) :
    dynkinT3 L = (((L.map fun r => EdgeAxes.c1 r ^ 2).sum : ℤ) : ℚ) / 4 := by
  unfold dynkinT3
  rw [list_sum_sq_div L qT3c EdgeAxes.c1 2 qT3c_eq_EdgeAxes]
  ring

private lemma z6Sector1_dynkin_eq :
    dynkinT1 (z6Sector 1) = 6 ∧ dynkinT2 (z6Sector 1) = 6 ∧ dynkinT3 (z6Sector 1) = 6 := by
  rcases affine_E9_Z5_Z6_kac_orbifold_classification with
    ⟨_, _, ⟨_, _, _, _, _, _, _, hp, _⟩⟩
  have h1 : ((z6Sector 1).map fun r => EdgeAxes.sixY r ^ 2).sum =
      (copyList3.map fun r => EdgeAxes.sixY r ^ 2).sum := (hp.map _).sum_eq
  have h2 : ((z6Sector 1).map fun r => EdgeAxes.twoT3 r ^ 2).sum =
      (copyList3.map fun r => EdgeAxes.twoT3 r ^ 2).sum := (hp.map _).sum_eq
  have h3 : ((z6Sector 1).map fun r => EdgeAxes.c1 r ^ 2).sum =
      (copyList3.map fun r => EdgeAxes.c1 r ^ 2).sum := (hp.map _).sum_eq
  rcases E8_rootSummed_dynkin_and_betas with ⟨_, _, _, _, hcopy, _⟩
  rw [dynkinT1_eq_Z_local, h1, ← dynkinT1_eq_Z_local]
  rw [dynkinT2_eq_Z_local, h2, ← dynkinT2_eq_Z_local]
  rw [dynkinT3_eq_Z_local, h3, ← dynkinT3_eq_Z_local]
  exact hcopy

private lemma z6Sector3_dynkin_eq :
    dynkinT1 (z6Sector 3) = 4 ∧ dynkinT2 (z6Sector 3) = 4 ∧ dynkinT3 (z6Sector 3) = 4 := by
  rcases affine_E9_Z5_Z6_kac_orbifold_classification with
    ⟨_, _, ⟨_, _, _, _, _, _, _, _, hp, _⟩⟩
  have h1 : ((z6Sector 3).map fun r => EdgeAxes.sixY r ^ 2).sum = 240 := by
    have hs : ((EdgeAxes.copy4 ++ EdgeAxes.copy4.map Neg.neg).map fun r => EdgeAxes.sixY r ^ 2).sum = 240 := by
      decide +kernel
    exact ((hp.map _).sum_eq).trans hs
  have h2 : ((z6Sector 3).map fun r => EdgeAxes.twoT3 r ^ 2).sum = 16 := by
    have hs : ((EdgeAxes.copy4 ++ EdgeAxes.copy4.map Neg.neg).map fun r => EdgeAxes.twoT3 r ^ 2).sum = 16 := by
      decide +kernel
    exact ((hp.map _).sum_eq).trans hs
  have h3 : ((z6Sector 3).map fun r => EdgeAxes.c1 r ^ 2).sum = 16 := by
    have hs : ((EdgeAxes.copy4 ++ EdgeAxes.copy4.map Neg.neg).map fun r => EdgeAxes.c1 r ^ 2).sum = 16 := by
      decide +kernel
    exact ((hp.map _).sum_eq).trans hs
  rw [dynkinT1_eq_Z_local, h1, dynkinT2_eq_Z_local, h2, dynkinT3_eq_Z_local, h3]
  norm_num

private lemma mul8_smul {R : Type*} [CommRing R] {n : ℕ} (c : R)
    (A₀ A₁ A₂ A₃ A₄ A₅ A₆ A₇ : Matrix (Fin n) (Fin n) R) :
    (c • A₀) * (c • A₁) * (c • A₂) * (c • A₃) * (c • A₄) * (c • A₅) * (c • A₆) * (c • A₇) =
      (c ^ 8) • (A₀ * A₁ * A₂ * A₃ * A₄ * A₅ * A₆ * A₇) := by
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [show c * (c * (c * (c * (c * (c * (c * c)))))) = c ^ 8 by ring]

private lemma matrix_ratCast_pow {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (k : ℕ) :
    (A.map (Rat.cast : ℚ → ℝ)) ^ k = (A ^ k).map (Rat.cast : ℚ → ℝ) := by
  induction k with
  | zero => ext i j; by_cases hij : i = j <;> simp [hij]
  | succ k ih =>
    rw [pow_succ, pow_succ, ih]
    ext i j; simp [Matrix.mul_apply, Rat.cast_sum, Rat.cast_mul]

/-- **Theorem 2 (`Spin8_Mt30_PeriodicBC_And_OneLoopBetas`, `CRY-082`, `CRY-146`, `shape, not a result`):**
1. Exact `Spin(8)` lift `tildeMt16` (`tildeMt16R` over `ℝ` built directly from `gamma8` and `wiresB`):
   orthogonal (`tildeMt16 * tildeMt16ᵀ = 1`), conjugates `gamma(w_j)` via `MtNode8` (`MtNode8^15 = -1`,
   `MtNode8^30 = 1`), commutes with `PF16` (`Tr_{16} = -1`, `Tr_{8_s} = 0`, `Tr_{8_c} = -1`), satisfies
   `tildeMt16^15 = +PF16`, and forces **`tildeMt16^30 = +1` AND `(-tildeMt16)^30 = +1`** identically
   (periodic BCs), contrasted with the scalar Euler `2 pi` spinor phase `exp(i pi) * I_2 = -I_2`
   (stand-in for `E_1 = SU(2)` `2 pi` spinor twist).
2. Exact 1-loop gauge betas from `z6Sector 1` + `higgs40` (`n_H = 2`):
   `(b_3^{AF}, b_2^{AF}, b_1^{AF}) = (7, 3, -21/5)` (asymptotic-freedom sign `b_i^{AF} = -b_i`,
   opposite to `WeinbergAngle.beta_i` and `su5HidBeta0`),
   `B_{123} = 5 / 9` (vs `115/218` for `n_H = 1` SM, `1/2` for `n_H = 0`, `65/106` for `n_H = 4`, invariant
   under `z6Sector 3`), `sin^2 theta_W(0) = 3/8 -> 33/124 (t=1/14) -> 3/17 (t=1/7)`, and `Z_5` hidden
   `SU(5)'` asymptotic freedom (`b_0 = -55/3, -15, -10, -5/3 < 0`). -/
theorem Spin8_Mt30_PeriodicBC_And_OneLoopBetas :
    ((wiresB * wiresBᵀ = (4 : ℤ) • E8lit ∧
      (∀ j : Fin 8, gammaNodeR j * gammaNodeR j = 1 ∧ (gammaNodeR j)ᵀ = gammaNodeR j) ∧
      tildeMt16R = tildeMt16.map (Rat.cast : ℚ → ℝ)) ∧
      (MtNode8 ^ 15 = -1 ∧ MtNode8 ^ 30 = 1 ∧ MtNode8.trace = -1 ∧
        ∀ j : Fin 8, (fun i => MtNode8 i j) =
          TitsShift.s8 6 (TitsShift.s8 4 (TitsShift.s8 2 (TitsShift.s8 1
            (TitsShift.s8 7 (TitsShift.s8 5 (TitsShift.s8 3
              (TitsShift.s8 0 (Pi.single j (1 : ℤ)))))))))) ∧
      (tildeMt16 * tildeMt16ᵀ = 1 ∧
       tildeMt16.trace = -1 ∧ (-tildeMt16).trace = 1 ∧
       (∑ i : Fin 8, tildeMt16 ⟨i.val, by omega⟩ ⟨i.val, by omega⟩) = 0 ∧
       (∑ i : Fin 8, tildeMt16 ⟨i.val + 8, by omega⟩ ⟨i.val + 8, by omega⟩) = -1 ∧
       (∀ j : Fin 8,
         tildeMt16 * ((gammaNodeInt j).map (Int.cast : ℤ → ℚ)) * tildeMt16ᵀ =
           ∑ i : Fin 8, (MtNode8 i j : ℚ) • ((gammaNodeInt i).map (Int.cast : ℤ → ℚ))) ∧
       tildeMt16 * PF16.map (Int.cast : ℤ → ℚ) = PF16.map (Int.cast : ℤ → ℚ) * tildeMt16 ∧
       tildeMt16 ^ 15 = PF16.map (Int.cast : ℤ → ℚ) ∧
       (-tildeMt16) ^ 15 = -(PF16.map (Int.cast : ℤ → ℚ)) ∧
       tildeMt16 ^ 30 = 1 ∧ (-tildeMt16) ^ 30 = 1 ∧
       tildeMt16R ^ 15 = PF16.map (Int.cast : ℤ → ℝ) ∧
       tildeMt16R ^ 30 = 1 ∧ (-tildeMt16R) ^ 30 = 1) ∧
      (Complex.exp ((Real.pi : ℂ) * Complex.I) • (1 : Matrix (Fin 2) (Fin 2) ℂ) = -1 ∧
       Complex.exp ((2 * Real.pi : ℂ) * Complex.I) • (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1)) ∧
    ((higgs40.length = 4 ∧
        (higgs40.filter fun r => decide (r ∈ coltrip36)).length = 0 ∧
        (higgs40.filter fun r => decide (r ∈ d5Leptoquark12)).length = 0 ∧
        dynkinT1 higgs40 = 3 / 5 ∧ dynkinT2 higgs40 = 1 ∧ dynkinT3 higgs40 = 0) ∧
      (b3AF (z6Sector 1) higgs40 = 7 ∧
       b2AF (z6Sector 1) higgs40 = 3 ∧
       b1AF (z6Sector 1) higgs40 = -21 / 5 ∧
       B123 (b1AF (z6Sector 1) higgs40) (b2AF (z6Sector 1) higgs40) (b3AF (z6Sector 1) higgs40) = 5 / 9) ∧
      (B123 (-beta1 3 0 0) (-beta2 3 0 0) (-beta3 3 0) = 1 / 2 ∧
       B123 (-beta1 3 1 0) (-beta2 3 1 0) (-beta3 3 0) = 115 / 218 ∧
       B123 (-beta1 3 4 0) (-beta2 3 4 0) (-beta3 3 0) = 65 / 106 ∧
       B123 (b1AF (z6Sector 1 ++ z6Sector 3) higgs40)
            (b2AF (z6Sector 1 ++ z6Sector 3) higgs40)
            (b3AF (z6Sector 1 ++ z6Sector 3) higgs40) = 5 / 9) ∧
      (sin2ThetaW1Loop (-21 / 5) 3 0 = 3 / 8 ∧
       sin2ThetaW1Loop (-21 / 5) 3 (1 / 14) = 33 / 124 ∧
       sin2ThetaW1Loop (-21 / 5) 3 (1 / 7) = 3 / 17)) ∧
    (su5HidBeta0 [] [] [] = -55 / 3 ∧ su5HidBeta0 [] [] [] < 0 ∧
      su5HidBeta0 su5Hid20 [] [] = -15 ∧ su5HidBeta0 su5Hid20 [] [] < 0 ∧
      su5HidBeta0 [] (su5Sector 1) [] = -15 ∧ su5HidBeta0 [] (su5Sector 1) [] < 0 ∧
      su5HidBeta0 [] (su5Sector 2) [] = -40 / 3 ∧ su5HidBeta0 [] (su5Sector 2) [] < 0 ∧
      su5HidBeta0 [] (su5Sector 1 ++ su5Sector 2) [] = -10 ∧
      su5HidBeta0 [] (su5Sector 1 ++ su5Sector 2) [] < 0 ∧
      su5HidBeta0 [] (su5Sector 1 ++ su5Sector 2 ++ su5Sector 3 ++ su5Sector 4) [] = -5 / 3 ∧
      su5HidBeta0 [] (su5Sector 1 ++ su5Sector 2 ++ su5Sector 3 ++ su5Sector 4) [] < 0 ∧
      su5HidBeta0 [] (su5Sector 1 ++ su5Sector 2 ++ su5Sector 1 ++ su5Sector 2 ++ su5Sector 1 ++ su5Sector 2) [] = 20 / 3 ∧
      0 < su5HidBeta0 [] (su5Sector 1 ++ su5Sector 2 ++ su5Sector 1 ++ su5Sector 2 ++ su5Sector 1 ++ su5Sector 2) []) := by
  have hgnR : ∀ j : Fin 8, gammaNodeR j * gammaNodeR j = 1 ∧ (gammaNodeR j)ᵀ = gammaNodeR j := by
    intro j
    obtain ⟨hsq, hsym⟩ := gammaNodeInt_sq j
    constructor
    · unfold gammaNodeR
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← intCast_matrix_mul_gen (R := ℝ), hsq,
        intCast_matrix_smul_gen, intCast_matrix_one_gen, smul_smul]
      have hsc : (1 / (2 * Real.sqrt 2) : ℝ) * (1 / (2 * Real.sqrt 2)) * ((8 : ℤ) : ℝ) = 1 := by
        have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        calc (1 / (2 * Real.sqrt 2) : ℝ) * (1 / (2 * Real.sqrt 2)) * ((8 : ℤ) : ℝ)
            = 8 / (4 * Real.sqrt 2 ^ 2) := by push_cast; ring
          _ = 8 / (4 * 2) := by rw [hsq2]
          _ = 1 := by norm_num
      rw [hsc, one_smul]
    · unfold gammaNodeR
      rw [Matrix.transpose_smul, ← intCast_matrix_trans_gen (R := ℝ), hsym]
  rcases MtNode8_props_chk with ⟨hm15, hmtr, hms8⟩
  have hm30 : MtNode8 ^ 30 = 1 := by
    rw [show (30 : ℕ) = 15 * 2 by norm_num, pow_mul, hm15, neg_one_sq]
  have hmt_s8 : ∀ j : Fin 8, (fun i => MtNode8 i j) =
      TitsShift.s8 6 (TitsShift.s8 4 (TitsShift.s8 2 (TitsShift.s8 1
        (TitsShift.s8 7 (TitsShift.s8 5 (TitsShift.s8 3
          (TitsShift.s8 0 (Pi.single j (1 : ℤ))))))))) := by
    intro j
    ext i
    have h := (List.all_eq_true.mp ((List.all_eq_true.mp hms8) j (List.mem_finRange j)))
      i (List.mem_finRange i)
    exact beq_iff_eq.mp h
  rcases tildeMt16L_checks with
    ⟨hprodL, horthL, hsqL, hm4L, hm5L, hm15L, hpf2L, hcommL, hconjL⟩
  have hprodZ : gammaNodeInt 6 * gammaNodeInt 4 * gammaNodeInt 2 * gammaNodeInt 1 *
      gammaNodeInt 7 * gammaNodeInt 5 * gammaNodeInt 3 * gammaNodeInt 0 = (1024 : ℤ) • tildeMt16Z := by
    have h1 := toMat16_eq_of_mat16EqL hprodL
    unfold gammaNodeProdL at h1
    simp only [toMat16_mul, toMat16_gammaNodeL, toMat16_matScale16L] at h1
    exact h1
  have hprodR : tildeMt16R = tildeMt16.map (Rat.cast : ℚ → ℝ) := by
    have hrhs : tildeMt16.map (Rat.cast : ℚ → ℝ) =
        (1 / 4 : ℝ) • tildeMt16Z.map (Int.cast : ℤ → ℝ) := by
      unfold tildeMt16
      ext i j
      simp [Rat.cast_mul, Rat.cast_intCast]
    rw [hrhs]
    unfold tildeMt16R gammaNodeR
    rw [mul8_smul]
    simp only [← intCast_matrix_mul_gen (R := ℝ)]
    rw [hprodZ, intCast_matrix_smul_gen, smul_smul]
    have hsc : (1 / (2 * Real.sqrt 2) : ℝ) ^ 8 * ((1024 : ℤ) : ℝ) = 1 / 4 := by
      have h2 : (2 * Real.sqrt 2 : ℝ) ^ 2 = 8 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      calc (1 / (2 * Real.sqrt 2) : ℝ) ^ 8 * ((1024 : ℤ) : ℝ)
          = ((1 / (2 * Real.sqrt 2) : ℝ) ^ 2) ^ 4 * 1024 := by push_cast; ring
        _ = (1 / ((2 * Real.sqrt 2 : ℝ) ^ 2)) ^ 4 * 1024 := by rw [div_pow, one_pow]
        _ = (1 / 8 : ℝ) ^ 4 * 1024 := by rw [h2]
        _ = 1 / 4 := by norm_num
    rw [hsc]
  have horthZ : tildeMt16Z * tildeMt16Zᵀ = (16 : ℤ) • 1 := by
    have h := toMat16_eq_of_mat16EqL horthL
    rw [toMat16_mul, toMat16_trans, toMat16_matScale16L, toMat16_oneL] at h
    exact h
  have horthQ : tildeMt16 * tildeMt16ᵀ = 1 := by
    unfold tildeMt16
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      ← intCast_matrix_trans_gen (R := ℚ), ← intCast_matrix_mul_gen (R := ℚ),
      horthZ, intCast_matrix_smul_gen, intCast_matrix_one_gen, smul_smul,
      show (1 / 4 : ℚ) * (1 / 4) * ((16 : ℤ) : ℚ) = 1 by norm_num, one_smul]
  have hsqZ : tildeMt16Z * tildeMt16Z = (8 : ℤ) • M2Z := by
    have h := toMat16_eq_of_mat16EqL hsqL
    rw [toMat16_mul, toMat16_matScale16L] at h; exact h
  have hm4Z : M2Z * M2Z = (2 : ℤ) • M4Z := by
    have h := toMat16_eq_of_mat16EqL hm4L
    rw [toMat16_mul, toMat16_matScale16L] at h; exact h
  have hm5Z : M4Z * tildeMt16Z = (4 : ℤ) • M5Z := by
    have h := toMat16_eq_of_mat16EqL hm5L
    rw [toMat16_mul, toMat16_matScale16L] at h; exact h
  have hm15Z : M5Z * M5Z * M5Z = (8 : ℤ) • PF16 := by
    have h := toMat16_eq_of_mat16EqL hm15L
    rw [toMat16_mul, toMat16_mul, toMat16_matScale16L, toMat16_pf16L] at h; exact h
  have hpf2Z : PF16 * PF16 = 1 := by
    have h := toMat16_eq_of_mat16EqL hpf2L
    rw [toMat16_mul, toMat16_pf16L, toMat16_oneL] at h; exact h
  have hcommZ : tildeMt16Z * PF16 = PF16 * tildeMt16Z := by
    have h := toMat16_eq_of_mat16EqL hcommL
    rw [toMat16_mul, toMat16_mul, toMat16_pf16L] at h; exact h
  have hcommQ : tildeMt16 * PF16.map (Int.cast : ℤ → ℚ) =
      PF16.map (Int.cast : ℤ → ℚ) * tildeMt16 := by
    unfold tildeMt16
    rw [Matrix.smul_mul, Matrix.mul_smul, ← intCast_matrix_mul_gen (R := ℚ),
      ← intCast_matrix_mul_gen (R := ℚ), hcommZ]
  have hpow2 : tildeMt16 ^ 2 = (1 / 2 : ℚ) • M2Z.map (Int.cast : ℤ → ℚ) := by
    rw [pow_two]
    unfold tildeMt16
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← intCast_matrix_mul_gen (R := ℚ),
      hsqZ, intCast_matrix_smul_gen, smul_smul,
      show (1 / 4 : ℚ) * (1 / 4) * ((8 : ℤ) : ℚ) = 1 / 2 by norm_num]
  have hpow4 : tildeMt16 ^ 4 = (1 / 2 : ℚ) • M4Z.map (Int.cast : ℤ → ℚ) := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, pow_two, hpow2,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← intCast_matrix_mul_gen (R := ℚ),
      hm4Z, intCast_matrix_smul_gen, smul_smul,
      show (1 / 2 : ℚ) * (1 / 2) * ((2 : ℤ) : ℚ) = 1 / 2 by norm_num]
  have hpow5 : tildeMt16 ^ 5 = (1 / 2 : ℚ) • M5Z.map (Int.cast : ℤ → ℚ) := by
    rw [pow_succ, hpow4]
    conv_lhs => rhs; unfold tildeMt16
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← intCast_matrix_mul_gen (R := ℚ),
      hm5Z, intCast_matrix_smul_gen, smul_smul,
      show (1 / 2 : ℚ) * (1 / 4) * ((4 : ℤ) : ℚ) = 1 / 2 by norm_num]
  have hm15Q : (M5Z.map (Int.cast : ℤ → ℚ)) ^ 3 = (8 : ℚ) • PF16.map (Int.cast : ℤ → ℚ) := by
    rw [pow_succ, pow_two, ← intCast_matrix_mul_gen (R := ℚ),
      ← intCast_matrix_mul_gen (R := ℚ), hm15Z, intCast_matrix_smul_gen]
    simp only [Int.cast_ofNat]
  have hpow15 : tildeMt16 ^ 15 = PF16.map (Int.cast : ℤ → ℚ) := by
    rw [show (15 : ℕ) = 5 * 3 by norm_num, pow_mul, hpow5, smul_pow, hm15Q, smul_smul,
      show (1 / 2 : ℚ) ^ 3 * (8 : ℚ) = 1 by norm_num, one_smul]
  have hnpow15 : (-tildeMt16) ^ 15 = -(PF16.map (Int.cast : ℤ → ℚ)) := by
    rw [neg_pow, Odd.neg_one_pow (n := 15) ⟨7, rfl⟩, neg_one_mul, hpow15]
  have hpf2Q : (PF16.map (Int.cast : ℤ → ℚ)) ^ 2 = 1 := by
    rw [pow_two, ← intCast_matrix_mul_gen (R := ℚ), hpf2Z, intCast_matrix_one_gen]
  have hpow30 : tildeMt16 ^ 30 = 1 := by
    rw [show (30 : ℕ) = 15 * 2 by norm_num, pow_mul, hpow15, hpf2Q]
  have hnpow30 : (-tildeMt16) ^ 30 = 1 := by
    rw [neg_pow, Even.neg_one_pow (n := 30) ⟨15, rfl⟩, one_mul, hpow30]
  have hpow15R : tildeMt16R ^ 15 = PF16.map (Int.cast : ℤ → ℝ) := by
    rw [hprodR, matrix_ratCast_pow, hpow15]
    ext i j; simp
  have hpow30R : tildeMt16R ^ 30 = 1 := by
    rw [show (30 : ℕ) = 15 * 2 by norm_num, pow_mul, hpow15R, pow_two,
      ← intCast_matrix_mul_gen (R := ℝ), hpf2Z, intCast_matrix_one_gen]
  have hnpow30R : (-tildeMt16R) ^ 30 = 1 := by
    rw [neg_pow, Even.neg_one_pow (n := 30) ⟨15, rfl⟩, one_mul, hpow30R]
  have hconjQ : ∀ j : Fin 8,
      tildeMt16 * ((gammaNodeInt j).map (Int.cast : ℤ → ℚ)) * tildeMt16ᵀ =
        ∑ i : Fin 8, (MtNode8 i j : ℚ) • ((gammaNodeInt i).map (Int.cast : ℤ → ℚ)) := by
    intro j
    have hj := toMat16_eq_of_mat16EqL ((List.all_eq_true.mp hconjL) j (List.mem_finRange j))
    unfold conjMtL targetMtL at hj
    rw [toMat16_mul, toMat16_mul, toMat16_trans, toMat16_gammaNodeL,
      toMat16_matScale16L, toMat16_foldl_add, toMat16_zero16L, zero_add] at hj
    simp only [toMat16_matScale16L, toMat16_gammaNodeL, ← Fin.sum_univ_def] at hj
    have hZ : tildeMt16Z * gammaNodeInt j * tildeMt16Zᵀ =
        (16 : ℤ) • ∑ i : Fin 8, MtNode8 i j • gammaNodeInt i := hj
    unfold tildeMt16
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      ← intCast_matrix_trans_gen (R := ℚ), ← intCast_matrix_mul_gen (R := ℚ),
      ← intCast_matrix_mul_gen (R := ℚ), hZ, intCast_matrix_smul_gen, smul_smul,
      show (1 / 4 : ℚ) * (1 / 4) * ((16 : ℤ) : ℚ) = 1 by norm_num, one_smul]
    ext r c
    simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Int.cast_sum, Int.cast_mul]
  rcases tildeMt16Z_traces_chk with ⟨htrZ, htrZs, htrZc⟩
  have htrQ : tildeMt16.trace = -1 := by
    unfold tildeMt16
    rw [Matrix.trace_smul, smul_eq_mul]
    have ht : (tildeMt16Z.map (Int.cast : ℤ → ℚ)).trace = (tildeMt16Z.trace : ℚ) := by
      simp [Matrix.trace, Matrix.diag, Int.cast_sum]
    rw [ht, htrZ]; norm_num
  have hntrQ : (-tildeMt16).trace = 1 := by rw [Matrix.trace_neg, htrQ]; norm_num
  have htrsQ : (∑ i : Fin 8, tildeMt16 ⟨i.val, by omega⟩ ⟨i.val, by omega⟩) = 0 := by
    unfold tildeMt16
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, ← Finset.mul_sum, ← Int.cast_sum,
      htrZs, Int.cast_zero, mul_zero]
  have htrcQ : (∑ i : Fin 8, tildeMt16 ⟨i.val + 8, by omega⟩ ⟨i.val + 8, by omega⟩) = -1 := by
    unfold tildeMt16
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, ← Finset.mul_sum, ← Int.cast_sum,
      htrZc]
    norm_num
  have he1 : Complex.exp ((Real.pi : ℂ) * Complex.I) • (1 : Matrix (Fin 2) (Fin 2) ℂ) = -1 ∧
      Complex.exp ((2 * Real.pi : ℂ) * Complex.I) • (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
    rw [Complex.exp_pi_mul_I, Complex.exp_two_pi_mul_I, neg_one_smul, one_smul]
    exact ⟨rfl, rfl⟩
  rcases higgs40_chk with ⟨hh_len, hh_ct, hh_lq, hh_Y, hh_T, hh_C⟩
  have hh_T1 : dynkinT1 higgs40 = 3 / 5 := by rw [dynkinT1_eq_Z_local, hh_Y]; norm_num
  have hh_T2 : dynkinT2 higgs40 = 1 := by rw [dynkinT2_eq_Z_local, hh_T]; norm_num
  have hh_T3 : dynkinT3 higgs40 = 0 := by rw [dynkinT3_eq_Z_local, hh_C]; norm_num
  rcases z6Sector1_dynkin_eq with ⟨hs1_1, hs1_2, hs1_3⟩
  rcases z6Sector3_dynkin_eq with ⟨hs3_1, hs3_2, hs3_3⟩
  rcases E8_rootSummed_dynkin_and_betas with
    ⟨_, ⟨_, _, _, _, _, hg_T3⟩, ⟨_, _, _, _, hw_T2, _⟩, _⟩
  have hb_3 : b3AF (z6Sector 1) higgs40 = 7 := by
    unfold b3AF b3FromRoots; rw [hg_T3, hs1_3, hh_T3]; norm_num
  have hb_2 : b2AF (z6Sector 1) higgs40 = 3 := by
    unfold b2AF b2FromRoots; rw [hw_T2, hs1_2, hh_T2]; norm_num
  have hb_1 : b1AF (z6Sector 1) higgs40 = -21 / 5 := by
    unfold b1AF b1FromRoots; rw [hs1_1, hh_T1]; norm_num
  have hB_59 : B123 (b1AF (z6Sector 1) higgs40) (b2AF (z6Sector 1) higgs40) (b3AF (z6Sector 1) higgs40) = 5 / 9 := by
    rw [hb_1, hb_2, hb_3]; unfold B123; norm_num
  have hB_comp : B123 (-beta1 3 0 0) (-beta2 3 0 0) (-beta3 3 0) = 1 / 2 ∧
      B123 (-beta1 3 1 0) (-beta2 3 1 0) (-beta3 3 0) = 115 / 218 ∧
      B123 (-beta1 3 4 0) (-beta2 3 4 0) (-beta3 3 0) = 65 / 106 := by
    unfold B123 beta1 beta2 beta3; norm_num
  have hB_vl : B123 (b1AF (z6Sector 1 ++ z6Sector 3) higgs40)
      (b2AF (z6Sector 1 ++ z6Sector 3) higgs40)
      (b3AF (z6Sector 1 ++ z6Sector 3) higgs40) = 5 / 9 := by
    have ha1 : dynkinT1 (z6Sector 1 ++ z6Sector 3) = 10 := by
      unfold dynkinT1; simp only [List.map_append, List.sum_append]
      have a1 : dynkinT1 (z6Sector 1) + dynkinT1 (z6Sector 3) = 10 := by rw [hs1_1, hs3_1]; norm_num
      unfold dynkinT1 at a1; linarith
    have ha2 : dynkinT2 (z6Sector 1 ++ z6Sector 3) = 10 := by
      unfold dynkinT2; simp only [List.map_append, List.sum_append]
      have a2 : dynkinT2 (z6Sector 1) + dynkinT2 (z6Sector 3) = 10 := by rw [hs1_2, hs3_2]; norm_num
      unfold dynkinT2 at a2; exact a2
    have ha3 : dynkinT3 (z6Sector 1 ++ z6Sector 3) = 10 := by
      unfold dynkinT3; simp only [List.map_append, List.sum_append]
      have a3 : dynkinT3 (z6Sector 1) + dynkinT3 (z6Sector 3) = 10 := by rw [hs1_3, hs3_3]; norm_num
      unfold dynkinT3 at a3; exact a3
    unfold B123 b1AF b2AF b3AF b1FromRoots b2FromRoots b3FromRoots
    rw [ha1, ha2, ha3, hh_T1, hh_T2, hh_T3, hg_T3, hw_T2]
    norm_num
  have hsin : sin2ThetaW1Loop (-21 / 5) 3 0 = 3 / 8 ∧
      sin2ThetaW1Loop (-21 / 5) 3 (1 / 14) = 33 / 124 ∧
      sin2ThetaW1Loop (-21 / 5) 3 (1 / 7) = 3 / 17 := by
    unfold sin2ThetaW1Loop; norm_num
  rcases su5_hid_dynkin_chk with ⟨_, _, _, _, _, _, _, _, _, hhid_all⟩
  have hhid_0 := (List.all_eq_true.mp hhid_all) 0 (List.mem_finRange 0)
  simp only [Bool.and_eq_true, beq_iff_eq] at hhid_0
  have hd_h20 : dynkinHid su5Hid20 = 5 := by rw [dynkinHid_eq_sum, hhid_0.1.1.1.1]; norm_num
  have hd_s1 : dynkinHid (su5Sector 1) = 5 := by rw [dynkinHid_eq_sum, hhid_0.1.1.1.2]; norm_num
  have hd_s2 : dynkinHid (su5Sector 2) = 15 / 2 := by rw [dynkinHid_eq_sum, hhid_0.1.1.2]; norm_num
  have hd_s3 : dynkinHid (su5Sector 3) = 15 / 2 := by rw [dynkinHid_eq_sum, hhid_0.1.2]; norm_num
  have hd_s4 : dynkinHid (su5Sector 4) = 5 := by rw [dynkinHid_eq_sum, hhid_0.2]; norm_num
  have hd_nil : dynkinHid [] = 0 := by simp [dynkinHid]
  have hb_pure : su5HidBeta0 [] [] [] = -55 / 3 := by
    unfold su5HidBeta0; rw [hd_h20, hd_nil]; norm_num
  have hb_sym : su5HidBeta0 su5Hid20 [] [] = -15 := by
    unfold su5HidBeta0; rw [hd_h20, hd_nil]; norm_num
  have hb_k1 : su5HidBeta0 [] (su5Sector 1) [] = -15 := by
    unfold su5HidBeta0; rw [hd_h20, hd_s1, hd_nil]; norm_num
  have hb_k2 : su5HidBeta0 [] (su5Sector 2) [] = -40 / 3 := by
    unfold su5HidBeta0; rw [hd_h20, hd_s2, hd_nil]; norm_num
  have hb_1g : su5HidBeta0 [] (su5Sector 1 ++ su5Sector 2) [] = -10 := by
    unfold su5HidBeta0; rw [dynkinHid_append, hd_h20, hd_s1, hd_s2, hd_nil]; norm_num
  have hb_200 : su5HidBeta0 [] (su5Sector 1 ++ su5Sector 2 ++ su5Sector 3 ++ su5Sector 4) [] = -5 / 3 := by
    unfold su5HidBeta0
    rw [dynkinHid_append, dynkinHid_append, dynkinHid_append,
      hd_h20, hd_s1, hd_s2, hd_s3, hd_s4, hd_nil]
    norm_num
  have hb_3g : su5HidBeta0 []
      (su5Sector 1 ++ su5Sector 2 ++ su5Sector 1 ++ su5Sector 2 ++ su5Sector 1 ++ su5Sector 2) [] = 20 / 3 := by
    unfold su5HidBeta0
    rw [dynkinHid_append, dynkinHid_append, dynkinHid_append, dynkinHid_append, dynkinHid_append,
      hd_h20, hd_s1, hd_s2, hd_nil]
    norm_num
  refine ⟨⟨⟨wiresB_gram_chk, hgnR, hprodR⟩,
      ⟨hm15, hm30, hmtr, hmt_s8⟩,
      ⟨horthQ, htrQ, hntrQ, htrsQ, htrcQ, hconjQ, hcommQ, hpow15, hnpow15, hpow30, hnpow30,
        hpow15R, hpow30R, hnpow30R⟩,
      he1⟩,
    ⟨⟨hh_len, hh_ct, hh_lq, hh_T1, hh_T2, hh_T3⟩,
      ⟨hb_3, hb_2, hb_1, hB_59⟩,
      ⟨hB_comp.1, hB_comp.2.1, hB_comp.2.2, hB_vl⟩,
      hsin⟩,
    ⟨hb_pure, by rw [hb_pure]; norm_num,
      hb_sym, by rw [hb_sym]; norm_num,
      hb_k1, by rw [hb_k1]; norm_num,
      hb_k2, by rw [hb_k2]; norm_num,
      hb_1g, by rw [hb_1g]; norm_num,
      hb_200, by rw [hb_200]; norm_num,
      hb_3g, by rw [hb_3g]; norm_num⟩⟩


/-! ## §3 Clean-Crystal Dark Matter Triad: `E_{10}` `alpha_9` Height-1 Stability & `Z_5` Hidden `SU(5)'` `(1, 24)` Neutrality (`CRY-135`) -/

/-- `E_{10}` root embedding of `E_9` vector `r + n * delta`. -/
def ofPair10 (r : Fin 8 → ℤ) (n : ℤ) : Fin 10 → ℤ :=
  embed10 r + n • Ten.deltaV

/-- Height `∑_{i=0}^9 v_i` of a vector in `ℤ^{10}`. -/
def height10 (v : Fin 10 → ℤ) : ℤ := ∑ i : Fin 10, v i

/-- SM-neutrality predicate on `E_8` (`c1 = c2 = T3 = Y = 0`). -/
def isSMNeutral (r : Fin 8 → ℤ) : Bool :=
  EdgeAxes.c1 r == 0 && EdgeAxes.c2 r == 0 && EdgeAxes.twoT3 r == 0 && EdgeAxes.sixY r == 0

private lemma e8Roots_q8_eq_two : e8Roots.all (fun r => decide (q8 r = 2)) = true := by
  decide +kernel

private lemma nrmE10_eq_Ten_nrm (v : Fin 10 → ℤ) : nrmE 10 v = Ten.nrm v := by
  unfold nrmE pairE Ten.nrm Ten.form
  rw [← C10lit_eq_cartanE10, C10lit_eq_Ten]

private lemma nrmE10_embed10_eq_q8 (r : Fin 8 → ℤ) : nrmE 10 (embed10 r) = q8 r := by
  rw [nrmE10_eq_Ten_nrm, Ten.form_eq]
  have hl : Ten.level (embed10 r) = 0 := rfl
  have hf : Ten.frame (embed10 r) = 0 := rfl
  have hx : Ten.xpart (embed10 r) = r := by
    ext i; fin_cases i <;> simp [Ten.xpart, embed10]
  rw [hl, hf, hx]; ring

private lemma alpha9_delta_chk :
    pairE 10 alpha9_10 Ten.deltaV = -1 ∧ nrmE 10 Ten.deltaV = 0 := by
  decide +kernel

private lemma su5_perm_and_neutral_chk :
    List.Perm (su5Sector 0) (su5Vis20 ++ su5Hid20) ∧
    List.Perm su5Hid20 (e8Roots.filter isSMNeutral) := by
  have hnd0 : (su5Sector 0).Nodup := e8Roots_nodup.filter _
  have hndh : su5Hid20.Nodup := e8Roots_nodup.filter _
  refine ⟨perm_by_keys hnd0 (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel),
    perm_by_keys hndh (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private lemma su5_bifund_no_neutral_chk :
    (su5Sector 1 ++ su5Sector 2 ++ su5Sector 3 ++ su5Sector 4).all
      (fun r => !(isSMNeutral r) &&
        !(decide (pair8 r (Roof.node 0) = 0 ∧ pair8 r (Roof.node 1) = 0 ∧
          pair8 r (Roof.node 2) = 0 ∧ pair8 r (Roof.node 3) = 0))) = true ∧
    su5Vis20.all (fun r => !(isSMNeutral r) &&
      !(decide (pair8 r (Roof.node 0) = 0 ∧ pair8 r (Roof.node 1) = 0 ∧
        pair8 r (Roof.node 2) = 0 ∧ pair8 r (Roof.node 3) = 0))) = true := by
  decide +kernel

private lemma height10_pos_of_nonneg_ne_zero (v : Fin 10 → ℤ)
    (hnn : ∀ i : Fin 10, 0 ≤ v i) (hne : v ≠ 0) : 1 ≤ height10 v := by
  have hex : ∃ i₀ : Fin 10, v i₀ ≠ 0 := by
    by_contra h
    apply hne
    ext i
    by_contra hi
    exact h ⟨i, hi⟩
  obtain ⟨i₀, hi₀⟩ := hex
  have h1 : 1 ≤ v i₀ := by have := hnn i₀; omega
  have hle : v i₀ ≤ ∑ i : Fin 10, v i :=
    Finset.single_le_sum (fun i _ => hnn i) (Finset.mem_univ i₀)
  unfold height10
  omega

private lemma height10_sum {ι : Type*} (S : Finset ι) (v : ι → (Fin 10 → ℤ)) :
    height10 (∑ j ∈ S, v j) = ∑ j ∈ S, height10 (v j) := by
  unfold height10
  simp only [Finset.sum_apply]
  exact Finset.sum_comm

/-- **Theorem 3 (`E10_Alpha9Stability_And_Z5HiddenSU5DarkSector`, `CRY-135`, `shape, not a result`):**
1. **`E_{10}` `alpha_9 = eVec 10 9` uniqueness, `E_8` decoupling, and height-1 stability:**
   `alpha9_10` has `L = 1`, `f = -1`, `nrmE 10 = 2`, is a certified simple root of `E_{10}`, and is
   the UNIQUE `(L = 1, f = -1)` vector of norm^2 `2` in `ℤ^{10}`. Across all `240` `E_8` roots `r`,
   `pairE 10 alpha9_10 (embed10 r) = 0` and `nrmE 10 (alpha9_10 +- embed10 r) = 4` (`0` couplings),
   while coupling to `E_9` `n = +1` states (`pairE = -1, nrmE = 2` or `0`). No sum of `k >= 2`
   nonzero nonneg integer vectors can equal `alpha9_10`, and no `ℤ`-linear combination of `L = 0`
   vectors can reach `alpha9_10`.
2. **`Z_5` hidden `SU(5)'` `(1, 24)` dark sector:** `Z_5` (`r 4 % 5`) partitions `E_8` into
   `(40, 50, 50, 50, 50)` (`su5Vis20 ++ su5Hid20` in `k = 0`), and across all `240` `E_8` roots,
   the `20` hidden `(1, 24)` roots `su5Hid20` are the UNIQUE `SU(5)_{vis}`-neutral AND SM-neutral
   roots (`0` neutral roots in all `200` bifundamentals and `0` in `su5Vis20`). -/
theorem E10_Alpha9Stability_And_Z5HiddenSU5DarkSector :
    ((Ten.level alpha9_10 = 1 ∧ Ten.frame alpha9_10 = -1 ∧ nrmE 10 alpha9_10 = 2 ∧
        IsRoot (cartanE 10) alpha9_10 ∧
        ∀ v : Fin 10 → ℤ, (Ten.level v = 1 ∧ Ten.frame v = -1 ∧ nrmE 10 v = 2) ↔ v = alpha9_10) ∧
      (∀ r ∈ e8Roots,
        pairE 10 alpha9_10 (embed10 r) = 0 ∧
        nrmE 10 (alpha9_10 + embed10 r) = 4 ∧
        nrmE 10 (alpha9_10 - embed10 r) = 4 ∧
        pairE 10 alpha9_10 (ofPair10 r 1) = -1 ∧
        nrmE 10 (alpha9_10 + ofPair10 r 1) = 2) ∧
      (pairE 10 alpha9_10 Ten.deltaV = -1 ∧ nrmE 10 (alpha9_10 + Ten.deltaV) = 0) ∧
      (height10 alpha9_10 = 1 ∧
        (∀ {ι : Type} (S : Finset ι) (v : ι → (Fin 10 → ℤ)),
          2 ≤ S.card → (∀ j ∈ S, (∀ i : Fin 10, 0 ≤ v j i) ∧ v j ≠ 0) →
          ∑ j ∈ S, v j ≠ alpha9_10) ∧
        (∀ (k : ℕ), 2 ≤ k → ∀ (v : Fin k → (Fin 10 → ℤ)),
          (∀ j : Fin k, (∀ i : Fin 10, 0 ≤ v j i) ∧ v j ≠ 0) →
          ∑ j : Fin k, v j ≠ alpha9_10) ∧
        (∀ {ι : Type} (S : Finset ι) (c : ι → ℤ) (v : ι → (Fin 10 → ℤ)),
          (∀ j ∈ S, (v j) 9 = 0) →
          (∑ j ∈ S, c j • v j) 9 = 0 ∧ ∑ j ∈ S, c j • v j ≠ alpha9_10))) ∧
    (((su5Sector 0).length = 40 ∧ (su5Sector 1).length = 50 ∧ (su5Sector 2).length = 50 ∧
        (su5Sector 3).length = 50 ∧ (su5Sector 4).length = 50 ∧
        su5Vis20.length = 20 ∧ su5Hid20.length = 20 ∧
        List.Perm (su5Sector 0) (su5Vis20 ++ su5Hid20) ∧
        Matrix.of (fun i j : Fin 4 => pair8 (su5HidSimple i) (su5HidSimple j)) = CartanMatrix.A 4 ∧
        (∀ i : Fin 4, su5HidSimple i ∈ su5Hid20)) ∧
      (List.Perm su5Hid20 (e8Roots.filter isSMNeutral) ∧
        (∀ r ∈ e8Roots, isSMNeutral r = true ↔ r ∈ su5Hid20) ∧
        (∀ r ∈ e8Roots,
          (pair8 r (Roof.node 0) = 0 ∧ pair8 r (Roof.node 1) = 0 ∧
           pair8 r (Roof.node 2) = 0 ∧ pair8 r (Roof.node 3) = 0) ↔ r ∈ su5Hid20) ∧
        (∀ r ∈ su5Sector 1 ++ su5Sector 2 ++ su5Sector 3 ++ su5Sector 4,
          isSMNeutral r = false ∧
          ¬(pair8 r (Roof.node 0) = 0 ∧ pair8 r (Roof.node 1) = 0 ∧
            pair8 r (Roof.node 2) = 0 ∧ pair8 r (Roof.node 3) = 0)) ∧
        (∀ r ∈ su5Vis20, isSMNeutral r = false))) := by
  obtain ⟨hnrm_a, hroot_a, _, hall_a, _, hL_a⟩ := E10_alpha9_singlet_stability
  have hl : Ten.level alpha9_10 = 1 := rfl
  have hf : Ten.frame alpha9_10 = -1 := rfl
  have huniq : ∀ v : Fin 10 → ℤ,
      (Ten.level v = 1 ∧ Ten.frame v = -1 ∧ nrmE 10 v = 2) ↔ v = alpha9_10 := by
    intro v
    constructor
    · rintro ⟨hvL, hvF, hvn⟩
      rw [nrmE10_eq_Ten_nrm, Ten.form_eq, hvL, hvF] at hvn
      have hq0 : q8 (Ten.xpart v) = 0 := by linarith
      have hx0 := Ten.q8_eq_zero hq0
      have hv9 : v 9 = 1 := hvL
      have hv8 : v 8 = 0 := by
        have : Ten.frame v = v 8 - v 9 := rfl
        linarith
      ext i
      rcases Nat.lt_or_ge i.val 8 with hi | hi
      · have hxi := congrFun hx0 ⟨i.val, hi⟩
        rw [Ten.xpart_apply v ⟨i.val, hi⟩, hv8, zero_mul, sub_zero] at hxi
        have hvi : v i = 0 := hxi
        rw [hvi]
        simp [alpha9_10, eVec, Pi.single_apply, Fin.ext_iff]
        omega
      · have hi89 : i = 8 ∨ i = 9 := by
          rcases Nat.eq_or_lt_of_le hi with h8 | hgt
          · exact Or.inl (Fin.ext h8.symm)
          · exact Or.inr (Fin.ext (by omega))
        rcases hi89 with rfl | rfl
        · simpa [alpha9_10, eVec, Pi.single_apply] using hv8
        · simpa [alpha9_10, eVec, Pi.single_apply] using hv9
    · rintro rfl
      exact ⟨hl, hf, hnrm_a⟩
  rcases alpha9_delta_chk with ⟨hp_d, hn_d⟩
  have he8_dec : ∀ r ∈ e8Roots,
      pairE 10 alpha9_10 (embed10 r) = 0 ∧
      nrmE 10 (alpha9_10 + embed10 r) = 4 ∧
      nrmE 10 (alpha9_10 - embed10 r) = 4 ∧
      pairE 10 alpha9_10 (ofPair10 r 1) = -1 ∧
      nrmE 10 (alpha9_10 + ofPair10 r 1) = 2 := by
    intro r hr
    have hp0 : pairE 10 alpha9_10 (embed10 r) = 0 := hall_a r
    have hq2 : q8 r = 2 := of_decide_eq_true ((List.all_eq_true.mp e8Roots_q8_eq_two) r hr)
    have hn_r : nrmE 10 (embed10 r) = 2 := by rw [nrmE10_embed10_eq_q8, hq2]
    have hp_op : pairE 10 alpha9_10 (ofPair10 r 1) = -1 := by
      unfold ofPair10
      rw [one_smul, pairE_add_right, hp0, hp_d, zero_add]
    have hn_op : nrmE 10 (ofPair10 r 1) = 2 := by
      unfold ofPair10
      rw [one_smul, nrmE_add, hn_r, hn_d]
      have hpd : pairE 10 (embed10 r) Ten.deltaV = 0 := by
        unfold pairE
        rw [← C10lit_eq_cartanE10, C10lit_eq_Ten, Ten.C10_delta,
          dotProduct_neg, dotProduct_single, mul_one]
        simp [embed10]
      rw [hpd]; ring
    refine ⟨hp0, ?_, ?_, hp_op, ?_⟩
    · rw [nrmE_add, hnrm_a, hp0, hn_r]; ring
    · rw [nrmE_sub, hnrm_a, hp0, hn_r]; ring
    · rw [nrmE_add, hnrm_a, hp_op, hn_op]; ring
  have hnd_delta : nrmE 10 (alpha9_10 + Ten.deltaV) = 0 := by
    rw [nrmE_add, hnrm_a, hp_d, hn_d]; ring
  have hh1 : height10 alpha9_10 = 1 := by decide
  have hk_gen : ∀ {ι : Type} (S : Finset ι) (v : ι → (Fin 10 → ℤ)),
      2 ≤ S.card → (∀ j ∈ S, (∀ i : Fin 10, 0 ≤ v j i) ∧ v j ≠ 0) →
      ∑ j ∈ S, v j ≠ alpha9_10 := by
    intro ι S v hcard hv heq
    have hsum_ge : 2 ≤ height10 (∑ j ∈ S, v j) := by
      rw [height10_sum]
      have hterm : ∀ j ∈ S, (1 : ℤ) ≤ height10 (v j) := fun j hj =>
        height10_pos_of_nonneg_ne_zero (v j) (hv j hj).1 (hv j hj).2
      have hle := Finset.sum_le_sum hterm
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hle
      omega
    rw [heq, hh1] at hsum_ge
    omega
  have hk_fin : ∀ (k : ℕ) (hk : 2 ≤ k) (v : Fin k → (Fin 10 → ℤ)),
      (∀ j : Fin k, (∀ i : Fin 10, 0 ≤ v j i) ∧ v j ≠ 0) →
      ∑ j : Fin k, v j ≠ alpha9_10 := fun k hk v hv =>
    hk_gen (ι := Fin k) Finset.univ v
      (by rw [Finset.card_univ, Fintype.card_fin]; exact hk) (fun j _ => hv j)
  have hL_prot : ∀ {ι : Type} (S : Finset ι) (c : ι → ℤ) (v : ι → (Fin 10 → ℤ)),
      (∀ j ∈ S, (v j) 9 = 0) →
      (∑ j ∈ S, c j • v j) 9 = 0 ∧ ∑ j ∈ S, c j • v j ≠ alpha9_10 := fun S c v hv =>
    ⟨(hL_a S c v hv).1, (hL_a S c v hv).2.1⟩
  rcases su5_hid_dynkin_chk with ⟨h50, h51, h52, h53, h54, hv20, hh20, hA4_b, hsh_mem_b, _⟩
  have hA4_hid : Matrix.of (fun i j : Fin 4 => pair8 (su5HidSimple i) (su5HidSimple j)) = CartanMatrix.A 4 := by
    ext i j
    exact beq_iff_eq.mp ((List.all_eq_true.mp ((List.all_eq_true.mp hA4_b) i (List.mem_finRange i)))
      j (List.mem_finRange j))
  have hsh_mem : ∀ i : Fin 4, su5HidSimple i ∈ su5Hid20 := fun i =>
    of_decide_eq_true ((List.all_eq_true.mp hsh_mem_b) i (List.mem_finRange i))
  rcases su5_perm_and_neutral_chk with ⟨hperm0, hpermH⟩
  rcases su5_bifund_no_neutral_chk with ⟨hbi_no, hvis_no⟩
  have hsm_iff : ∀ r ∈ e8Roots, isSMNeutral r = true ↔ r ∈ su5Hid20 := fun r hr => by
    have hmem : r ∈ e8Roots.filter isSMNeutral ↔ r ∈ su5Hid20 := hpermH.symm.mem_iff
    simpa [List.mem_filter, hr] using hmem
  have hvis_iff : ∀ r ∈ e8Roots,
      (pair8 r (Roof.node 0) = 0 ∧ pair8 r (Roof.node 1) = 0 ∧
       pair8 r (Roof.node 2) = 0 ∧ pair8 r (Roof.node 3) = 0) ↔ r ∈ su5Hid20 := fun r hr => by
    simp [su5Hid20, List.mem_filter, hr]
  refine ⟨⟨⟨hl, hf, hnrm_a, hroot_a, huniq⟩, he8_dec, ⟨hp_d, hnd_delta⟩,
      ⟨hh1, hk_gen, hk_fin, hL_prot⟩⟩,
    ⟨⟨h50, h51, h52, h53, h54, hv20, hh20, hperm0, hA4_hid, hsh_mem⟩,
      ⟨hpermH, hsm_iff, hvis_iff,
        fun r hr => by
          have h := (List.all_eq_true.mp hbi_no) r hr
          simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
          exact h,
        fun r hr => by
          have h := (List.all_eq_true.mp hvis_no) r hr
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
          exact h.1⟩⟩⟩


/-! ## §4 Commuting-Operator Linearized Einstein Tensor `G_{\mu\nu}`, Exact Bianchi Identity, Gauge Invariance, & `E_{12}` `l_1` Weights (`CRY-069`, `CRY-143`) -/

/-- `(3, 0, 1)` Minkowski diagonal signature `![-1, 1, 1, 1]`. -/
def etaVal : Fin 4 → ℝ := ![-1, 1, 1, 1]

/-- `(3, 0, 1)` Minkowski metric `diag(-1, 1, 1, 1)`. -/
def eta4 : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal etaVal

/-- Abstract operator divergence `D^mu M_{mu nu} = ∑_mu eta4_{mu,mu} D_mu (M_{mu,nu})`. -/
def divOp {V : Type*} [AddCommGroup V] [Module ℝ V]
    (D : Fin 4 → (V →ₗ[ℝ] V)) (M : Matrix (Fin 4) (Fin 4) V) (ν : Fin 4) : V :=
  ∑ μ : Fin 4, etaVal μ • D μ (M μ ν)

/-- Abstract factorized wave operator `Box = ∑_mu eta4_{mu,mu} D_mu^2`. -/
def boxOp {V : Type*} [AddCommGroup V] [Module ℝ V]
    (D : Fin 4 → (V →ₗ[ℝ] V)) (x : V) : V :=
  ∑ α : Fin 4, etaVal α • D α (D α x)

/-- Abstract Minkowski trace `tr_eta M = ∑_alpha eta4_{alpha,alpha} M_{alpha,alpha}`. -/
def trEtaV {V : Type*} [AddCommGroup V] [Module ℝ V] (M : Matrix (Fin 4) (Fin 4) V) : V :=
  ∑ α : Fin 4, etaVal α • M α α

/-- `D = 4` trace-reversed perturbation `hbar = h - (1/2) (tr_eta h) eta4`. -/
noncomputable def hbarV {V : Type*} [AddCommGroup V] [Module ℝ V]
    (h : Matrix (Fin 4) (Fin 4) V) : Matrix (Fin 4) (Fin 4) V :=
  Matrix.of fun μ ν => h μ ν - (1 / 2 : ℝ) • ((if μ = ν then etaVal μ else 0) • trEtaV h)

/-- Commuting-operator linearized Ricci tensor `R_op(D, h)`. -/
noncomputable def ricciOp {V : Type*} [AddCommGroup V] [Module ℝ V]
    (D : Fin 4 → (V →ₗ[ℝ] V)) (h : Matrix (Fin 4) (Fin 4) V) : Matrix (Fin 4) (Fin 4) V :=
  Matrix.of fun μ ν =>
    (1 / 2 : ℝ) • (D μ (divOp D h ν) + D ν (divOp D h μ) - boxOp D (h μ ν) - D μ (D ν (trEtaV h)))

/-- Commuting-operator linearized Ricci scalar `Rsc_op(D, h) = tr_eta R_op(D, h)`. -/
noncomputable def ricciScalarOp {V : Type*} [AddCommGroup V] [Module ℝ V]
    (D : Fin 4 → (V →ₗ[ℝ] V)) (h : Matrix (Fin 4) (Fin 4) V) : V :=
  trEtaV (ricciOp D h)

/-- Commuting-operator linearized Einstein tensor `G_op = R_op - (1/2) Rsc_op eta4`. -/
noncomputable def einsteinOp {V : Type*} [AddCommGroup V] [Module ℝ V]
    (D : Fin 4 → (V →ₗ[ℝ] V)) (h : Matrix (Fin 4) (Fin 4) V) : Matrix (Fin 4) (Fin 4) V :=
  Matrix.of fun μ ν =>
    ricciOp D h μ ν - (1 / 2 : ℝ) • ((if μ = ν then etaVal μ else 0) • ricciScalarOp D h)

/-- Commuting-operator linearized diffeomorphism shift `D_mu xi_nu + D_nu xi_mu`. -/
def gaugeShiftOp {V : Type*} [AddCommGroup V] [Module ℝ V]
    (D : Fin 4 → (V →ₗ[ℝ] V)) (ξ : Fin 4 → V) : Matrix (Fin 4) (Fin 4) V :=
  Matrix.of fun μ ν => D μ (ξ ν) + D ν (ξ μ)

-- Fourier / polynomial symbol-space specializations over ℝ:
def minkSq (k : Fin 4 → ℝ) : ℝ := ∑ α : Fin 4, eta4 α α * k α * k α
def trEta (M : Matrix (Fin 4) (Fin 4) ℝ) : ℝ := ∑ α : Fin 4, eta4 α α * M α α
noncomputable def hbar (h : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  h - (1 / 2 : ℝ) • (trEta h • eta4)
def gaugeShift (k ξ : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun μ ν => k μ * ξ ν + k ν * ξ μ
noncomputable def R_lin (k : Fin 4 → ℝ) (h : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun μ ν =>
    (1 / 2 : ℝ) * (k μ * (∑ α : Fin 4, eta4 α α * k α * h α ν) +
      k ν * (∑ α : Fin 4, eta4 α α * k α * h α μ) -
      minkSq k * h μ ν - k μ * k ν * trEta h)
noncomputable def Rsc_lin (k : Fin 4 → ℝ) (h : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  trEta (R_lin k h)
noncomputable def G_lin (k : Fin 4 → ℝ) (h : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  R_lin k h - (1 / 2 : ℝ) • (Rsc_lin k h • eta4)

/-- Fourier symbol multiplication operators `D_sym k μ := k μ • id`. -/
def D_sym (k : Fin 4 → ℝ) (μ : Fin 4) : ℝ →ₗ[ℝ] ℝ :=
  k μ • LinearMap.id

/-- Concrete `FCC12` spacetime scalar fields `(ℤ × FCC12) → ℝ`. -/
abbrev SpacetimeFCC := (ℤ × FCC12) → ℝ

/-- Centered time difference `D_0 f (t, x) = (f(t+1, x) - f(t-1, x)) / 2`. -/
noncomputable def D0_FCC : SpacetimeFCC →ₗ[ℝ] SpacetimeFCC where
  toFun f p := (1 / 2 : ℝ) * (f (p.1 + 1, p.2) - f (p.1 - 1, p.2))
  map_add' f g := by ext p; simp; ring
  map_smul' c f := by ext p; simp; ring

/-- Symmetric `12`-neighbor `FCC12` spatial derivative `D_i f (t, x) = (1/8) ∑_e s_{e,i} f(t, x + s_e)`. -/
noncomputable def Di_FCC (i : Fin 3) : SpacetimeFCC →ₗ[ℝ] SpacetimeFCC where
  toFun f p := (1 / 8 : ℝ) * ∑ e : Fin 12, (fccShiftsZ e i : ℝ) * f (p.1, p.2 + fccShiftVec e)
  map_add' f g := by
    ext p
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    ext p
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    ring

/-- The `4` commuting discrete spacetime derivative operators on `FCC12`. -/
noncomputable def D_FCC : Fin 4 → (SpacetimeFCC →ₗ[ℝ] SpacetimeFCC)
  | ⟨0, _⟩ => D0_FCC
  | ⟨1, _⟩ => Di_FCC 0
  | ⟨2, _⟩ => Di_FCC 1
  | ⟨3, _⟩ => Di_FCC 2

private lemma etaVal_sq (α : Fin 4) : etaVal α * etaVal α = 1 := by
  fin_cases α <;> norm_num [etaVal]

private lemma boxOp_comm {V : Type*} [AddCommGroup V] [Module ℝ V]
    (D : Fin 4 → (V →ₗ[ℝ] V)) (hcomm : ∀ μ ν x, D μ (D ν x) = D ν (D μ x))
    (μ : Fin 4) (x : V) :
    D μ (boxOp D x) = boxOp D (D μ x) := by
  unfold boxOp
  simp only [map_sum, map_smul, hcomm μ]

private lemma boxOp_add {V : Type*} [AddCommGroup V] [Module ℝ V]
    (D : Fin 4 → (V →ₗ[ℝ] V)) (x y : V) :
    boxOp D (x + y) = boxOp D x + boxOp D y := by
  simp [boxOp, map_add, smul_add, Finset.sum_add_distrib]

private lemma sum_etaVal_half_diag {V : Type*} [AddCommGroup V] [Module ℝ V]
    (ν : Fin 4) (f : Fin 4 → V) :
    (∑ μ : Fin 4, etaVal μ • ((1 / 2 : ℝ) • ((if μ = ν then etaVal μ else 0) • f μ))) =
      (1 / 2 : ℝ) • f ν := by
  rw [Finset.sum_eq_single ν
    (fun μ _ hμ => by simp [hμ])
    (fun hν => (hν (Finset.mem_univ ν)).elim)]
  simp only [ite_true]
  rw [smul_comm (etaVal ν) (1 / 2 : ℝ), smul_smul (etaVal ν) (etaVal ν) (f ν), etaVal_sq, one_smul]

private lemma ricciScalarOp_eq {V : Type*} [AddCommGroup V] [Module ℝ V]
    (D : Fin 4 → (V →ₗ[ℝ] V)) (h : Matrix (Fin 4) (Fin 4) V) :
    ricciScalarOp D h = (∑ α : Fin 4, etaVal α • D α (divOp D h α)) - boxOp D (trEtaV h) := by
  unfold ricciScalarOp trEtaV ricciOp
  simp only [Matrix.of_apply, smul_sub, smul_add, smul_smul, Finset.sum_sub_distrib,
    Finset.sum_add_distrib]
  have h1 : (∑ α : Fin 4, (etaVal α * (1 / 2 : ℝ)) • D α (divOp D h α)) +
      (∑ α : Fin 4, (etaVal α * (1 / 2 : ℝ)) • D α (divOp D h α)) =
      ∑ α : Fin 4, etaVal α • D α (divOp D h α) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← add_smul]
    congr 1; ring
  have h2 : (∑ α : Fin 4, (etaVal α * (1 / 2 : ℝ)) • boxOp D (h α α)) =
      (1 / 2 : ℝ) • boxOp D (∑ α : Fin 4, etaVal α • h α α) := by
    unfold boxOp
    simp only [map_sum, map_smul, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ => ?_
    refine Finset.sum_congr rfl fun α _ => ?_
    simp only [smul_smul]
    congr 1; ring
  have h3 : (∑ α : Fin 4, (etaVal α * (1 / 2 : ℝ)) • D α (D α (trEtaV h))) =
      (1 / 2 : ℝ) • boxOp D (trEtaV h) := by
    unfold boxOp
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [smul_smul, mul_comm (etaVal α) (1 / 2 : ℝ), ← smul_smul]
  rw [h1, h2, h3]
  rw [show trEtaV h = ∑ α : Fin 4, etaVal α • h α α from rfl]
  have hhalf : ∀ x y : V, x - (1 / 2 : ℝ) • y - (1 / 2 : ℝ) • y = x - y := fun x y => by
    rw [sub_sub, ← add_smul, show (1 / 2 : ℝ) + (1 / 2 : ℝ) = 1 by norm_num, one_smul]
  exact hhalf (∑ α : Fin 4, etaVal α • D α (divOp D h α)) (boxOp D (∑ α : Fin 4, etaVal α • h α α))

private lemma divOp_einsteinOp_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    (D : Fin 4 → (V →ₗ[ℝ] V)) (hcomm : ∀ μ ν x, D μ (D ν x) = D ν (D μ x))
    (h : Matrix (Fin 4) (Fin 4) V) (ν : Fin 4) :
    divOp D (einsteinOp D h) ν = 0 := by
  unfold divOp einsteinOp
  simp only [Matrix.of_apply, map_sub, map_smul, smul_sub, Finset.sum_sub_distrib,
    sum_etaVal_half_diag]
  have h1 : (∑ μ : Fin 4, etaVal μ • D μ (ricciOp D h μ ν)) =
      (1 / 2 : ℝ) • D ν (ricciScalarOp D h) := by
    unfold ricciOp
    simp only [Matrix.of_apply, map_smul, map_sub, map_add, smul_smul, smul_sub, smul_add,
      Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have ha : (∑ μ : Fin 4, (etaVal μ * (1 / 2 : ℝ)) • D μ (D μ (divOp D h ν))) =
        (1 / 2 : ℝ) • boxOp D (divOp D h ν) := by
      unfold boxOp
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [smul_smul, mul_comm (etaVal μ) (1 / 2 : ℝ)]
    have hc : (∑ μ : Fin 4, (etaVal μ * (1 / 2 : ℝ)) • D μ (boxOp D (h μ ν))) =
        (1 / 2 : ℝ) • boxOp D (divOp D h ν) := by
      simp_rw [boxOp_comm D hcomm]
      unfold boxOp divOp
      simp only [map_sum, map_smul, Finset.smul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ => ?_
      refine Finset.sum_congr rfl fun μ _ => ?_
      simp only [smul_smul]
      congr 1; ring
    have hb : (∑ μ : Fin 4, (etaVal μ * (1 / 2 : ℝ)) • D μ (D ν (divOp D h μ))) =
        (1 / 2 : ℝ) • D ν (∑ μ : Fin 4, etaVal μ • D μ (divOp D h μ)) := by
      simp only [map_sum, map_smul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [hcomm μ ν, mul_comm (etaVal μ) (1 / 2 : ℝ), ← smul_smul]
    have hd : (∑ μ : Fin 4, (etaVal μ * (1 / 2 : ℝ)) • D μ (D μ (D ν (trEtaV h)))) =
        (1 / 2 : ℝ) • D ν (boxOp D (trEtaV h)) := by
      rw [boxOp_comm D hcomm ν (trEtaV h)]
      unfold boxOp
      simp only [Finset.smul_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [mul_comm (etaVal μ) (1 / 2 : ℝ), ← smul_smul]
    rw [ha, hb, hc, hd, ricciScalarOp_eq, map_sub, smul_sub]
    abel
  rw [h1, sub_self]

private lemma ricciOp_gaugeShiftOp_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    (D : Fin 4 → (V →ₗ[ℝ] V)) (hcomm : ∀ μ ν x, D μ (D ν x) = D ν (D μ x))
    (ξ : Fin 4 → V) :
    ricciOp D (gaugeShiftOp D ξ) = 0 := by
  let S : V := ∑ α : Fin 4, etaVal α • D α (ξ α)
  have hdiv : ∀ ν : Fin 4, divOp D (gaugeShiftOp D ξ) ν = boxOp D (ξ ν) + D ν S := by
    intro ν
    unfold divOp gaugeShiftOp boxOp
    simp only [Matrix.of_apply, map_add, smul_add, Finset.sum_add_distrib]
    congr 1
    simp only [S, map_sum, map_smul]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [hcomm α ν]
  have htr : trEtaV (gaugeShiftOp D ξ) = (2 : ℝ) • S := by
    unfold trEtaV gaugeShiftOp
    simp only [Matrix.of_apply, smul_add, Finset.sum_add_distrib]
    change S + S = (2 : ℝ) • S
    rw [two_smul]
  ext μ ν
  unfold ricciOp
  simp only [Matrix.of_apply, Matrix.zero_apply, hdiv, htr]
  simp only [gaugeShiftOp, Matrix.of_apply, map_add, map_smul, boxOp_add]
  rw [boxOp_comm D hcomm μ (ξ ν), boxOp_comm D hcomm ν (ξ μ), hcomm ν μ S]
  have h2S : (2 : ℝ) • D μ (D ν S) = D μ (D ν S) + D μ (D ν S) := two_smul ℝ _
  rw [h2S]
  have hz : boxOp D (D μ (ξ ν)) + D μ (D ν S) + (boxOp D (D ν (ξ μ)) + D μ (D ν S)) -
      (boxOp D (D μ (ξ ν)) + boxOp D (D ν (ξ μ))) - (D μ (D ν S) + D μ (D ν S)) = 0 := by
    abel
  rw [hz, smul_zero]

private lemma einsteinOp_add {V : Type*} [AddCommGroup V] [Module ℝ V]
    (D : Fin 4 → (V →ₗ[ℝ] V)) (h₁ h₂ : Matrix (Fin 4) (Fin 4) V) :
    einsteinOp D (h₁ + h₂) = einsteinOp D h₁ + einsteinOp D h₂ := by
  have hdiv : ∀ ν, divOp D (h₁ + h₂) ν = divOp D h₁ ν + divOp D h₂ ν := fun ν => by
    simp [divOp, smul_add, Finset.sum_add_distrib]
  have htr : trEtaV (h₁ + h₂) = trEtaV h₁ + trEtaV h₂ := by
    simp [trEtaV, smul_add, Finset.sum_add_distrib]
  have hric : ricciOp D (h₁ + h₂) = ricciOp D h₁ + ricciOp D h₂ := by
    ext μ ν
    simp only [ricciOp, Matrix.of_apply, Matrix.add_apply, hdiv, htr, map_add, boxOp,
      sub_eq_add_neg, smul_add, smul_neg, Finset.sum_add_distrib]
    abel
  have hsc : ricciScalarOp D (h₁ + h₂) = ricciScalarOp D h₁ + ricciScalarOp D h₂ := by
    unfold ricciScalarOp trEtaV
    rw [hric]
    simp [Matrix.add_apply, smul_add, Finset.sum_add_distrib]
  ext μ ν
  simp only [einsteinOp, Matrix.of_apply, Matrix.add_apply, hric, hsc, smul_add]
  abel

private lemma einsteinOp_harmonic_eq {V : Type*} [AddCommGroup V] [Module ℝ V]
    (D : Fin 4 → (V →ₗ[ℝ] V)) (hcomm : ∀ μ ν x, D μ (D ν x) = D ν (D μ x))
    (h : Matrix (Fin 4) (Fin 4) V) (hharm : ∀ ν : Fin 4, divOp D (hbarV h) ν = 0) :
    ∀ μ ν : Fin 4, einsteinOp D h μ ν = -(1 / 2 : ℝ) • boxOp D (hbarV h μ ν) := by
  have hdiv_eq : ∀ ν : Fin 4, divOp D h ν = (1 / 2 : ℝ) • D ν (trEtaV h) := by
    intro ν
    have h0 := hharm ν
    have hsplit : divOp D (hbarV h) ν = divOp D h ν - (1 / 2 : ℝ) • D ν (trEtaV h) := by
      unfold divOp hbarV
      simp only [Matrix.of_apply, map_sub, map_smul, smul_sub, Finset.sum_sub_distrib,
        sum_etaVal_half_diag]
    rw [hsplit] at h0
    exact sub_eq_zero.mp h0
  have hric : ∀ μ ν : Fin 4, ricciOp D h μ ν = -(1 / 2 : ℝ) • boxOp D (h μ ν) := by
    intro μ ν
    unfold ricciOp
    simp only [Matrix.of_apply, hdiv_eq, map_smul]
    have hhalf : (1 / 2 : ℝ) • D μ (D ν (trEtaV h)) + (1 / 2 : ℝ) • D ν (D μ (trEtaV h)) -
        boxOp D (h μ ν) - D μ (D ν (trEtaV h)) = -boxOp D (h μ ν) := by
      rw [hcomm ν μ, ← two_smul ℝ ((1 / 2 : ℝ) • D μ (D ν (trEtaV h))), smul_smul,
        show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_smul]
      abel
    rw [hhalf, smul_neg, neg_smul]
  have hsc : ricciScalarOp D h = -(1 / 2 : ℝ) • boxOp D (trEtaV h) := by
    unfold ricciScalarOp trEtaV
    simp_rw [hric]
    unfold boxOp
    simp only [map_sum, map_smul, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ => ?_
    refine Finset.sum_congr rfl fun α _ => ?_
    simp only [smul_smul]; congr 1; ring
  intro μ ν
  unfold einsteinOp hbarV
  simp only [Matrix.of_apply, hric, hsc]
  have hbox_sub : boxOp D (h μ ν - (1 / 2 : ℝ) • ((if μ = ν then etaVal μ else 0) • trEtaV h)) =
      boxOp D (h μ ν) - (1 / 2 : ℝ) • ((if μ = ν then etaVal μ else 0) • boxOp D (trEtaV h)) := by
    unfold boxOp
    simp only [map_sub, map_smul, smul_sub, Finset.sum_sub_distrib]
    congr 1
    simp only [Finset.smul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    simp only [smul_smul]; congr 1; ring
  rw [hbox_sub, smul_sub]
  have hpos : -((1 / 2 : ℝ) • ((if μ = ν then etaVal μ else 0) • (-(1 / 2 : ℝ) • boxOp D (trEtaV h)))) =
      -(-(1 / 2 : ℝ) • ((1 / 2 : ℝ) • ((if μ = ν then etaVal μ else 0) • boxOp D (trEtaV h)))) := by
    simp only [smul_neg, neg_smul, neg_neg, smul_smul]
    rw [← neg_smul]
    congr 1
    ring
  rw [sub_eq_add_neg, sub_eq_add_neg, hpos]

private lemma einsteinOp_universal_closure {V : Type*} [AddCommGroup V] [Module ℝ V]
    (D : Fin 4 → (V →ₗ[ℝ] V)) (hcomm : ∀ μ ν x, D μ (D ν x) = D ν (D μ x)) :
    (∀ (h : Matrix (Fin 4) (Fin 4) V) (ν : Fin 4), divOp D (einsteinOp D h) ν = 0) ∧
    (∀ (h : Matrix (Fin 4) (Fin 4) V) (ξ : Fin 4 → V),
      einsteinOp D (h + gaugeShiftOp D ξ) = einsteinOp D h) ∧
    (∀ (h : Matrix (Fin 4) (Fin 4) V), (∀ ν : Fin 4, divOp D (hbarV h) ν = 0) →
      ∀ μ ν : Fin 4, einsteinOp D h μ ν = -(1 / 2 : ℝ) • boxOp D (hbarV h μ ν)) := by
  refine ⟨fun h ν => divOp_einsteinOp_zero D hcomm h ν,
    fun h ξ => by
      rw [einsteinOp_add]
      have hz : einsteinOp D (gaugeShiftOp D ξ) = 0 := by
        ext μ ν
        have hric0 : ricciOp D (gaugeShiftOp D ξ) = 0 := ricciOp_gaugeShiftOp_zero D hcomm ξ
        have hsc0 : ricciScalarOp D (gaugeShiftOp D ξ) = 0 := by
          unfold ricciScalarOp trEtaV; rw [hric0]; simp
        simp [einsteinOp, hric0, hsc0]
      rw [hz, add_zero],
    fun h hharm μ ν => einsteinOp_harmonic_eq D hcomm h hharm μ ν⟩

private lemma D_sym_comm (k : Fin 4 → ℝ) (μ ν : Fin 4) (x : ℝ) :
    D_sym k μ (D_sym k ν x) = D_sym k ν (D_sym k μ x) := by
  simp [D_sym]; ring

private lemma sym_ops_bridge (k : Fin 4 → ℝ) (h : Matrix (Fin 4) (Fin 4) ℝ)
    (ξ : Fin 4 → ℝ) :
    (∀ μ ν, (eta4 μ ν : ℝ) = if μ = ν then etaVal μ else 0) ∧
    minkSq k = boxOp (D_sym k) 1 ∧
    trEta h = trEtaV h ∧
    hbar h = hbarV h ∧
    gaugeShift k ξ = gaugeShiftOp (D_sym k) ξ ∧
    R_lin k h = ricciOp (D_sym k) h ∧
    Rsc_lin k h = ricciScalarOp (D_sym k) h ∧
    G_lin k h = einsteinOp (D_sym k) h := by
  have heta : ∀ μ ν : Fin 4, eta4 μ ν = if μ = ν then etaVal μ else 0 := fun μ ν => by
    simp [eta4, Matrix.diagonal_apply]
  have heta_diag : ∀ α : Fin 4, eta4 α α = etaVal α := fun α => by simp [heta]
  have hbox : minkSq k = boxOp (D_sym k) 1 := by
    simp [minkSq, boxOp, D_sym, heta_diag]; refine Finset.sum_congr rfl fun α _ => by ring
  have htr : trEta h = trEtaV h := by
    simp [trEta, trEtaV, heta_diag]
  have hhb : hbar h = hbarV h := by
    ext μ ν
    simp only [hbar, hbarV, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
      heta, htr]
    ring
  have hgs : gaugeShift k ξ = gaugeShiftOp (D_sym k) ξ := by
    ext μ ν; simp [gaugeShift, gaugeShiftOp, D_sym]
  have hR : R_lin k h = ricciOp (D_sym k) h := by
    ext μ ν
    simp only [R_lin, ricciOp, Matrix.of_apply, D_sym, LinearMap.smul_apply, LinearMap.id_apply,
      smul_eq_mul, divOp, trEtaV, boxOp, minkSq, heta_diag, htr]
    have hbox_x : ∀ x : ℝ, (∑ α : Fin 4, etaVal α * (k α * (k α * x))) =
        (∑ α : Fin 4, etaVal α * k α * k α) * x := fun x => by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun α _ => by ring
    simp_rw [hbox_x]
    have hdiv_x : ∀ ρ, (∑ α : Fin 4, etaVal α * (k α * h α ρ)) =
        ∑ α : Fin 4, etaVal α * k α * h α ρ := fun ρ => by
      refine Finset.sum_congr rfl fun α _ => by ring
    simp_rw [hdiv_x]
    ring
  have hRsc : Rsc_lin k h = ricciScalarOp (D_sym k) h := by
    unfold Rsc_lin ricciScalarOp trEta trEtaV
    rw [hR]; simp [heta_diag]
  have hG : G_lin k h = einsteinOp (D_sym k) h := by
    ext μ ν
    simp only [G_lin, einsteinOp, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply,
      smul_eq_mul, hR, hRsc, heta]
    ring
  exact ⟨heta, hbox, htr, hhb, hgs, hR, hRsc, hG⟩

private lemma D_FCC_comm (μ ν : Fin 4) (f : SpacetimeFCC) :
    D_FCC μ (D_FCC ν f) = D_FCC ν (D_FCC μ f) := by
  have h0i : ∀ i : Fin 3, D0_FCC (Di_FCC i f) = Di_FCC i (D0_FCC f) := by
    intro i
    ext ⟨t, x⟩
    simp only [D0_FCC, Di_FCC, LinearMap.coe_mk, AddHom.coe_mk,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    ring
  have hij : ∀ i j : Fin 3, Di_FCC i (Di_FCC j f) = Di_FCC j (Di_FCC i f) := by
    intro i j
    ext ⟨t, x⟩
    simp only [Di_FCC, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e1 _ => ?_
    refine Finset.sum_congr rfl fun e2 _ => ?_
    rw [add_right_comm x (fccShiftVec e2) (fccShiftVec e1)]
    ring
  fin_cases μ <;> fin_cases ν <;> simp only [D_FCC] <;>
    first | exact h0i _ | exact (h0i _).symm | exact hij _ _

private lemma fccShifts_gram_chk :
    (List.finRange 3).all (fun i => (List.finRange 3).all fun j =>
      ((List.finRange 12).map fun e => fccShiftsZ e i * fccShiftsZ e j).sum ==
        if i == j then 8 else 0) = true := by
  decide +kernel

/-- `E_{12}` `gl(4)` diagonal Cartan generators `4 * K^mu_mu` inside `ℤ^{12}` (`∑ K = -w_time`). -/
def K_diag_12_x4 : Fin 4 → (Fin 12 → ℤ) :=
  ![ -w_time + (3 : ℤ) • eVec 12 9 + (2 : ℤ) • eVec 12 10 + eVec 12 11,
     -w_time - eVec 12 9 + (2 : ℤ) • eVec 12 10 + eVec 12 11,
     -w_time - eVec 12 9 - (2 : ℤ) • eVec 12 10 + eVec 12 11,
     -w_time - eVec 12 9 - (2 : ℤ) • eVec 12 10 - (3 : ℤ) • eVec 12 11 ]

/-- `4 * w_time_12` embedded into `E_{13}` (`0` on node `13`). -/
def w_time_13 : Fin 13 → ℤ :=
  fun i => if h : i.val < 12 then w_time ⟨i.val, h⟩ else 0

private lemma K_diag_12_gram_chk :
    ((List.finRange 12).all fun i => (∑ μ : Fin 4, K_diag_12_x4 μ i) == ((-4 : ℤ) • w_time) i) = true ∧
    (List.finRange 4).all (fun μ => (List.finRange 4).all fun ν =>
      pairE 12 (K_diag_12_x4 μ) (K_diag_12_x4 ν) == if μ == ν then 0 else -16) = true := by
  decide +kernel

private lemma P_coords_w_time_chk :
    (List.finRange 4).all (fun a => pairE 13 (-w_time_13) (P_coords a) == 1) = true ∧
    (List.finRange 4).all (fun a =>
      (pairE 13 (P_coords a) (eVec 13 9) == (![0, 0, -1, 1] : Fin 4 → ℤ) a) &&
      (pairE 13 (P_coords a) (eVec 13 10) == (![0, -1, 1, 0] : Fin 4 → ℤ) a) &&
      (pairE 13 (P_coords a) (eVec 13 11) == (![-1, 1, 0, 0] : Fin 4 → ℤ) a)) = true := by
  decide +kernel

/-- **Theorem 4 (`CommutingOperator_LinearizedEinstein_Bianchi_And_E12_l1_Weights`, `CRY-069`, `CRY-143`, `shape, not a result`):**
1. **Universal commuting-operator linearized Einstein closure:** For ANY four pairwise commuting
   `ℝ`-linear operators `D : Fin 4 -> (V ->ₗ[ℝ] V)`, exact Bianchi identity `divOp D (einsteinOp D h) = 0`,
   exact diffeomorphism invariance `einsteinOp D (h + gaugeShiftOp D ξ) = einsteinOp D h`, and exact
   harmonic-gauge wave reduction `einsteinOp D h μ ν = -(1/2) • boxOp D (hbarV h μ ν)`.
2. **Fourier symbol-space & concrete `FCC12` instantiations:** Exact Bianchi `∑ μ, eta4 μ μ * k μ * G_lin k h μ ν = 0`,
   gauge invariance, and harmonic reduction for `R_lin, Rsc_lin, G_lin` over `ℝ`, AND pairwise
   commutativity `D_FCC μ ∘ₗ D_FCC ν = D_FCC ν ∘ₗ D_FCC μ` on `(ℤ × FCC12) → ℝ` with exact
   `1`-step FCC gradient normalization `∑ e, s_{e,i} s_{e,j} = 8 δ_{ij}` (plus standalone trig
   evaluation contrasting `-sin^2(pi/2) = -1` against the `1`-hop `lapFCC` symbol `-2` at `(pi/2, 0, 0)`).
3. **`E_{12}` `gl(4)` Cartan Gram & `E_{13}` `l_1(E_{12})` weights:** `<K^μ_μ | K^ν_ν>_{E_{12}} = δ_{μν} - 1`
   (`c_{E_{12}} = 1`), and all `4` `l_1(E_{12})` roots `P_coords 0..3` in `E_{13}` satisfy
   `IsRoot (cartanE 13) (P_coords a)`, `nrmE 13 (P_coords a) = 2`, `<-4 w_time_12, P_coords a> = +1`,
   orthogonal pairing `0` with all `8` `E_8` simple roots, and exact `A_3` Dynkin labels
   `(0, 0, -1), (0, -1, 1), (-1, 1, 0), (1, 0, 0)` (fundamental `4` in `(e_9, e_{10}, e_{11})`
   order, equivalently `4bar` in reversed/dual order). -/
theorem CommutingOperator_LinearizedEinstein_Bianchi_And_E12_l1_Weights :
    (∀ {V : Type} [AddCommGroup V] [Module ℝ V]
      (D : Fin 4 → (V →ₗ[ℝ] V)), (∀ μ ν x, D μ (D ν x) = D ν (D μ x)) →
      (∀ (h : Matrix (Fin 4) (Fin 4) V) (ν : Fin 4), divOp D (einsteinOp D h) ν = 0) ∧
      (∀ (h : Matrix (Fin 4) (Fin 4) V) (ξ : Fin 4 → V),
        einsteinOp D (h + gaugeShiftOp D ξ) = einsteinOp D h) ∧
      (∀ (h : Matrix (Fin 4) (Fin 4) V), (∀ ν : Fin 4, divOp D (hbarV h) ν = 0) →
        ∀ μ ν : Fin 4, einsteinOp D h μ ν = -(1 / 2 : ℝ) • boxOp D (hbarV h μ ν))) ∧
    ((∀ (k : Fin 4 → ℝ) (h : Matrix (Fin 4) (Fin 4) ℝ) (ν : Fin 4),
        ∑ μ : Fin 4, eta4 μ μ * k μ * G_lin k h μ ν = 0) ∧
      (∀ (k ξ : Fin 4 → ℝ) (h : Matrix (Fin 4) (Fin 4) ℝ),
        G_lin k (h + gaugeShift k ξ) = G_lin k h) ∧
      (∀ (k : Fin 4 → ℝ) (h : Matrix (Fin 4) (Fin 4) ℝ),
        (∀ ν : Fin 4, ∑ μ : Fin 4, eta4 μ μ * k μ * hbar h μ ν = 0) →
        ∀ μ ν : Fin 4, G_lin k h μ ν = -(1 / 2 : ℝ) * minkSq k * hbar h μ ν)) ∧
    ((∀ μ ν : Fin 4, ∀ f : SpacetimeFCC, D_FCC μ (D_FCC ν f) = D_FCC ν (D_FCC μ f)) ∧
      (∀ (h : Matrix (Fin 4) (Fin 4) SpacetimeFCC) (ν : Fin 4),
        divOp D_FCC (einsteinOp D_FCC h) ν = 0) ∧
      (∀ (h : Matrix (Fin 4) (Fin 4) SpacetimeFCC) (ξ : Fin 4 → SpacetimeFCC),
        einsteinOp D_FCC (h + gaugeShiftOp D_FCC ξ) = einsteinOp D_FCC h) ∧
      (∀ (h : Matrix (Fin 4) (Fin 4) SpacetimeFCC),
        (∀ ν : Fin 4, divOp D_FCC (hbarV h) ν = 0) →
        ∀ μ ν : Fin 4, einsteinOp D_FCC h μ ν = -(1 / 2 : ℝ) • boxOp D_FCC (hbarV h μ ν)) ∧
      (∀ i j : Fin 3, (∑ e : Fin 12, fccShiftsZ e i * fccShiftsZ e j) = if i = j then 8 else 0) ∧
      (-(Real.sin (Real.pi / 2) * (Real.cos 0 + Real.cos 0) / 2) ^ 2 = (-1 : ℝ) ∧
       -(3 - Real.cos (Real.pi / 2) * Real.cos 0 - Real.cos (Real.pi / 2) * Real.cos 0 -
           Real.cos 0 * Real.cos 0 : ℝ) = (-2 : ℝ))) ∧
    (((∑ μ : Fin 4, K_diag_12_x4 μ) = (-4 : ℤ) • w_time ∧
        nrmE 12 (-w_time) = -12 ∧
        (∀ μ ν : Fin 4, (pairE 12 (K_diag_12_x4 μ) (K_diag_12_x4 ν) : ℚ) / 16 =
          (if μ = ν then 1 else 0) - 1)) ∧
      (∀ a : Fin 4, IsRoot (cartanE 13) (P_coords a) ∧ nrmE 13 (P_coords a) = 2 ∧
        pairE 13 (-w_time_13) (P_coords a) = 1 ∧
        (∀ i : Fin 8, pairE 13 (P_coords a) (eVec 13 ⟨i.val, by omega⟩) = 0) ∧
        (pairE 13 (P_coords a) (eVec 13 9), pairE 13 (P_coords a) (eVec 13 10),
          pairE 13 (P_coords a) (eVec 13 11)) =
          ((![(0, 0, -1), (0, -1, 1), (-1, 1, 0), (1, 0, 0)] : Fin 4 → ℤ × ℤ × ℤ) a))) := by
  have hsym_bi : ∀ (k : Fin 4 → ℝ) (h : Matrix (Fin 4) (Fin 4) ℝ) (ν : Fin 4),
      ∑ μ : Fin 4, eta4 μ μ * k μ * G_lin k h μ ν = 0 := by
    intro k h ν
    obtain ⟨heta, _, _, _, _, _, _, hG⟩ := sym_ops_bridge k h 0
    have h0 := (einsteinOp_universal_closure (D_sym k) (D_sym_comm k)).1 h ν
    rw [← hG] at h0
    simpa [divOp, D_sym, heta, ite_true, smul_eq_mul, mul_assoc] using h0
  have hsym_gi : ∀ (k ξ : Fin 4 → ℝ) (h : Matrix (Fin 4) (Fin 4) ℝ),
      G_lin k (h + gaugeShift k ξ) = G_lin k h := by
    intro k ξ h
    obtain ⟨_, _, _, _, hgs1, _, _, hG1⟩ := sym_ops_bridge k h ξ
    obtain ⟨_, _, _, _, _, _, _, hG2⟩ := sym_ops_bridge k (h + gaugeShift k ξ) ξ
    rw [hG2, hG1, hgs1]
    exact (einsteinOp_universal_closure (D_sym k) (D_sym_comm k)).2.1 h ξ
  have hsym_ha : ∀ (k : Fin 4 → ℝ) (h : Matrix (Fin 4) (Fin 4) ℝ),
      (∀ ν : Fin 4, ∑ μ : Fin 4, eta4 μ μ * k μ * hbar h μ ν = 0) →
      ∀ μ ν : Fin 4, G_lin k h μ ν = -(1 / 2 : ℝ) * minkSq k * hbar h μ ν := by
    intro k h hharm μ ν
    obtain ⟨heta, hbox, _, hhb, _, _, _, hG⟩ := sym_ops_bridge k h 0
    have hharm' : ∀ ν : Fin 4, divOp (D_sym k) (hbarV h) ν = 0 := fun ν => by
      simpa [divOp, D_sym, heta, ite_true, hhb, smul_eq_mul, mul_assoc] using hharm ν
    have h0 := (einsteinOp_universal_closure (D_sym k) (D_sym_comm k)).2.2 h hharm' μ ν
    rw [← hG, ← hhb] at h0
    have hbox_mul : boxOp (D_sym k) (hbar h μ ν) = minkSq k * hbar h μ ν := by
      simp [boxOp, D_sym, minkSq, heta, Finset.sum_mul]
      refine Finset.sum_congr rfl fun α _ => by ring
    rw [hbox_mul] at h0
    simpa [smul_eq_mul, mul_assoc] using h0
  have hfcc_gen := einsteinOp_universal_closure D_FCC D_FCC_comm
  have hfcc_gram : ∀ i j : Fin 3,
      (∑ e : Fin 12, fccShiftsZ e i * fccShiftsZ e j) = if i = j then 8 else 0 := by
    intro i j
    have h := (List.all_eq_true.mp ((List.all_eq_true.mp fccShifts_gram_chk) i (List.mem_finRange i)))
      j (List.mem_finRange j)
    rw [beq_iff_eq, ← Fin.sum_univ_def] at h
    rw [h]
    by_cases hij : i = j
    · subst hij; simp
    · have hb : (i == j) = false := beq_false_of_ne hij
      simp [hij, hb]
  have hlap_contr : -(Real.sin (Real.pi / 2) * (Real.cos 0 + Real.cos 0) / 2) ^ 2 = (-1 : ℝ) ∧
      -(3 - Real.cos (Real.pi / 2) * Real.cos 0 - Real.cos (Real.pi / 2) * Real.cos 0 -
          Real.cos 0 * Real.cos 0 : ℝ) = (-2 : ℝ) := by
    rw [Real.sin_pi_div_two, Real.cos_pi_div_two, Real.cos_zero]
    norm_num
  rcases K_diag_12_gram_chk with ⟨hKsum_b, hKgram⟩
  have hKsum : (∑ μ : Fin 4, K_diag_12_x4 μ) = (-4 : ℤ) • w_time := by
    ext i
    simpa [Finset.sum_apply] using beq_iff_eq.mp ((List.all_eq_true.mp hKsum_b) i (List.mem_finRange i))
  have hw_nrm : nrmE 12 (-w_time) = -12 := by
    rcases E8_To_E13_CartanDet_Signature_And_GravityLineCuts with
      ⟨_, _, _, _, _, _, _, _, _, ⟨_, _, _, h, _⟩⟩
    unfold nrmE
    rw [pairE_neg_right, pairE_symm 12 (-w_time) w_time, pairE_neg_right, neg_neg]
    exact h
  have hK_gram : ∀ μ ν : Fin 4, (pairE 12 (K_diag_12_x4 μ) (K_diag_12_x4 ν) : ℚ) / 16 =
      (if μ = ν then 1 else 0) - 1 := by
    intro μ ν
    have h := (List.all_eq_true.mp ((List.all_eq_true.mp hKgram) μ (List.mem_finRange μ)))
      ν (List.mem_finRange ν)
    rw [beq_iff_eq] at h
    by_cases hmn : μ = ν
    · subst hmn; simp only [beq_self_eq_true, ↓reduceIte] at h; rw [h]; simp only [↓reduceIte]; norm_num
    · have hb : (μ == ν) = false := beq_false_of_ne hmn
      simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
      rw [h]; simp only [hmn, ↓reduceIte]; norm_num
  rcases CurlA3_MinPoly_And_Delta9_Parity_SO13_Involution with ⟨_, _, _, _, _, _, ⟨hP_e13, _⟩⟩
  rcases P_coords_w_time_chk with ⟨hPw, hPa3⟩
  have hP_all : ∀ a : Fin 4, IsRoot (cartanE 13) (P_coords a) ∧ nrmE 13 (P_coords a) = 2 ∧
      pairE 13 (-w_time_13) (P_coords a) = 1 ∧
      (∀ i : Fin 8, pairE 13 (P_coords a) (eVec 13 ⟨i.val, by omega⟩) = 0) ∧
      (pairE 13 (P_coords a) (eVec 13 9), pairE 13 (P_coords a) (eVec 13 10),
        pairE 13 (P_coords a) (eVec 13 11)) =
        ((![(0, 0, -1), (0, -1, 1), (-1, 1, 0), (1, 0, 0)] : Fin 4 → ℤ × ℤ × ℤ) a) := by
    intro a
    obtain ⟨hroot, hnrm, _, _, horth⟩ := hP_e13 a
    have hw1 := beq_iff_eq.mp ((List.all_eq_true.mp hPw) a (List.mem_finRange a))
    have ha3 := (List.all_eq_true.mp hPa3) a (List.mem_finRange a)
    simp only [Bool.and_eq_true, beq_iff_eq] at ha3
    refine ⟨hroot, hnrm, hw1, horth, ?_⟩
    rw [ha3.1.1, ha3.1.2, ha3.2]
    fin_cases a <;> rfl
  exact ⟨fun D hcomm => einsteinOp_universal_closure D hcomm, ⟨hsym_bi, hsym_gi, hsym_ha⟩,
    ⟨D_FCC_comm, hfcc_gen.1, hfcc_gen.2.1, hfcc_gen.2.2, hfcc_gram, hlap_contr⟩,
    ⟨⟨hKsum, hw_nrm, hK_gram⟩, hP_all⟩⟩


/-! ## §5 Master Headline Theorem & Axiom Verification -/

/-- **Headline Theorem (`KKProtonStability_Spin8Periodicity_Alpha9DarkSector_And_DiscreteBianchi`, `shape, not a result`):**
Bundles all four Wave 5 clean-crystal pillars:
1. `Z_6 x Z_6` `W = (1, 1, 1, 1, 3)` `E_9` KK charge invariance, `<theta> = 0` `0/162` `dim-5`
   missing-partner protection, and `<theta> != 0` `P_F = +1` (`dim-4` RPV forbidden) + `130/162`
   all-orders `dim-5` protection + `copy3`-only (`0` `{1, 2}^4`) `24` `T <-> Tbar`-mediated operators.
2. Exact `16 x 16` `Spin(8)` lift `tildeMt16` (`tildeMt16^15 = +PF16`, `tildeMt16^30 = (-tildeMt16)^30 = +1`)
   from `Cl(8, 0)` `gamma8`, exact `Z_6 x Z_6` 1-loop betas `(b_3^{AF}, b_2^{AF}, b_1^{AF}) = (7, 3, -21/5)`
   (`b_i^{AF} = -b_i`) and `B_{123} = 5/9`,
   and `Z_5` hidden `SU(5)'` asymptotic freedom (`-55/3, -15, -10, -5/3 < 0`).
3. `E_{10}` `alpha_9 = eVec 10 9` unique `(1, -1)` height-1 stability (`0` `k >= 2` nonneg decays,
   `240/240` `E_8` decoupling, `L = 0` protection) and `Z_5` `(1, 24)` unique SM-neutral sector.
4. Universal commuting-operator linearized Einstein Bianchi identity, gauge invariance, and
   harmonic-gauge reduction (Fourier symbol space and concrete `FCC12` operators), `E_{12}`
   `gl(4)` Cartan Gram `delta_{mu,nu} - 1`, and `E_{13}` `l_1(E_{12})` weights `<-4 w_time_12, r_a> = +1`. -/
theorem KKProtonStability_Spin8Periodicity_Alpha9DarkSector_And_DiscreteBianchi :
    ((∑ i : Fin 9, kacS6 i * Ten.delta9 i) = 6 ∧
      (∑ i : Fin 9, w9DT i * Ten.delta9 i) = 24 ∧
      (∀ (r : Fin 8 → ℤ) (n : ℤ),
        z6Grade9 (Nine.ofPair r n) = z6Grade r ∧ wDTGrade9 (Nine.ofPair r n) = wDTGrade r) ∧
      coltripTm2.length = 9 ∧ coltripTbarm2.length = 9 ∧
      coltripTp2.length = 9 ∧ coltripTbarp2.length = 9 ∧
      kkDiracPairs00.length = 18 ∧
      (∀ p ∈ kkDiracPairs00, ¬(p.1 ∈ coltripTm2 ∧ p.2 ∈ coltripTbarm2)) ∧
      (∀ t : Fin 3 × Fin 3 × Fin 3 × Fin 3, (qqqlCharge t).1 ≠ 0 ∧ (uudeCharge t).1 ≠ 0) ∧
      (allTuples81.filter fun t => decide ((qqqlCharge t).2 ≠ 0)).length = 65 ∧
      (allTuples81.filter fun t => decide ((uudeCharge t).2 ≠ 0)).length = 65 ∧
      (allTuples81.filter isMediatedQQQL).length = 12 ∧
      (allTuples81.filter isMediatedUUDE).length = 12 ∧
      (∀ t : Fin 3 × Fin 3 × Fin 3 × Fin 3,
        isMediatedQQQL t = true → t.1 = 2 ∨ t.2.1 = 2 ∨ t.2.2.1 = 2 ∨ t.2.2.2 = 2) ∧
      (∀ t : Fin 3 × Fin 3 × Fin 3 × Fin 3,
        isMediatedUUDE t = true → t.1 = 2 ∨ t.2.1 = 2 ∨ t.2.2.1 = 2 ∨ t.2.2.2 = 2)) ∧
    (tildeMt16R = tildeMt16.map (Rat.cast : ℚ → ℝ) ∧
      tildeMt16 * tildeMt16ᵀ = 1 ∧
      tildeMt16 ^ 15 = PF16.map (Int.cast : ℤ → ℚ) ∧
      tildeMt16 ^ 30 = 1 ∧ (-tildeMt16) ^ 30 = 1 ∧
      tildeMt16R ^ 30 = 1 ∧ (-tildeMt16R) ^ 30 = 1 ∧
      b3AF (z6Sector 1) higgs40 = 7 ∧ b2AF (z6Sector 1) higgs40 = 3 ∧ b1AF (z6Sector 1) higgs40 = -21 / 5 ∧
      B123 (b1AF (z6Sector 1) higgs40) (b2AF (z6Sector 1) higgs40) (b3AF (z6Sector 1) higgs40) = 5 / 9 ∧
      su5HidBeta0 [] [] [] = -55 / 3 ∧
      su5HidBeta0 [] (su5Sector 1 ++ su5Sector 2) [] = -10 ∧
      su5HidBeta0 [] (su5Sector 1 ++ su5Sector 2 ++ su5Sector 3 ++ su5Sector 4) [] = -5 / 3) ∧
    (IsRoot (cartanE 10) alpha9_10 ∧ nrmE 10 alpha9_10 = 2 ∧
      (∀ r ∈ e8Roots,
        pairE 10 alpha9_10 (embed10 r) = 0 ∧
        nrmE 10 (alpha9_10 + embed10 r) = 4 ∧
        nrmE 10 (alpha9_10 - embed10 r) = 4) ∧
      (∀ (k : ℕ), 2 ≤ k → ∀ v : Fin k → (Fin 10 → ℤ),
        (∀ j : Fin k, (∀ i : Fin 10, 0 ≤ v j i) ∧ v j ≠ 0) →
        ∑ j : Fin k, v j ≠ alpha9_10) ∧
      (∀ r ∈ e8Roots, isSMNeutral r = true ↔ r ∈ su5Hid20) ∧
      (∀ r ∈ su5Sector 1 ++ su5Sector 2 ++ su5Sector 3 ++ su5Sector 4, isSMNeutral r = false)) ∧
    ((∀ (k : Fin 4 → ℝ) (h : Matrix (Fin 4) (Fin 4) ℝ) (ν : Fin 4),
        ∑ μ : Fin 4, eta4 μ μ * k μ * G_lin k h μ ν = 0) ∧
      (∀ (k ξ : Fin 4 → ℝ) (h : Matrix (Fin 4) (Fin 4) ℝ),
        G_lin k (h + gaugeShift k ξ) = G_lin k h) ∧
      (∀ (k : Fin 4 → ℝ) (h : Matrix (Fin 4) (Fin 4) ℝ),
        (∀ ν : Fin 4, ∑ μ : Fin 4, eta4 μ μ * k μ * hbar h μ ν = 0) →
        ∀ μ ν : Fin 4, G_lin k h μ ν = -(1 / 2 : ℝ) * minkSq k * hbar h μ ν) ∧
      (∀ (h : Matrix (Fin 4) (Fin 4) SpacetimeFCC) (ν : Fin 4),
        divOp D_FCC (einsteinOp D_FCC h) ν = 0) ∧
      (∀ μ ν : Fin 4, (pairE 12 (K_diag_12_x4 μ) (K_diag_12_x4 ν) : ℚ) / 16 =
        (if μ = ν then 1 else 0) - 1) ∧
      (∀ a : Fin 4, IsRoot (cartanE 13) (P_coords a) ∧ nrmE 13 (P_coords a) = 2 ∧
        pairE 13 (-w_time_13) (P_coords a) = 1 ∧
        (∀ i : Fin 8, pairE 13 (P_coords a) (eVec 13 ⟨i.val, by omega⟩) = 0))) := by
  rcases Z6xZ6_KK_ProtonStability_And_ThetaProtection with
    ⟨⟨hkac6, _, hw24, _, he9_inv⟩,
     ⟨_, htm2_l, htbm2_l, htp2_l, htbp2_l, _⟩,
     ⟨_, _, _, _, _, _, hkk_l, _, hkk_nom2⟩,
     ⟨_, _, _, _, _, _, _, _, _, hq1, h65q, h65u, _, _, _, _, _, _, h12q, h12u, hc3q, hc3u⟩⟩
  rcases Spin8_Mt30_PeriodicBC_And_OneLoopBetas with
    ⟨⟨⟨_, _, hprodR⟩, _,
      ⟨horthQ, _, _, _, _, _, _, hpow15, _, hpow30, hnpow30, _, hpow30R, hnpow30R⟩, _⟩,
     ⟨_, ⟨hb3, hb2, hb1, hB59⟩, _, _⟩,
     ⟨hb_pure, _, _, _, _, _, _, _, hb_1g, _, hb_200, _⟩⟩
  rcases E10_Alpha9Stability_And_Z5HiddenSU5DarkSector with
    ⟨⟨⟨_, _, hnrm_a, hroot_a, _⟩, he8_dec, _, ⟨_, _, hk_fin, _⟩⟩,
     ⟨_, ⟨_, hsm_iff, _, hbi, _⟩⟩⟩
  rcases CommutingOperator_LinearizedEinstein_Bianchi_And_E12_l1_Weights with
    ⟨_, ⟨hsym_bi, hsym_gi, hsym_ha⟩, ⟨_, hfcc_bi, _⟩, ⟨⟨_, _, hK_gram⟩, hP_all⟩⟩
  refine ⟨⟨hkac6, hw24, he9_inv, htm2_l, htbm2_l, htp2_l, htbp2_l, hkk_l, hkk_nom2,
      fun t => ⟨(hq1 t).2.2.1, (hq1 t).2.2.2⟩, h65q, h65u, h12q, h12u, hc3q, hc3u⟩,
    ⟨hprodR, horthQ, hpow15, hpow30, hnpow30, hpow30R, hnpow30R,
      hb3, hb2, hb1, hB59, hb_pure, hb_1g, hb_200⟩,
    ⟨hroot_a, hnrm_a,
      fun r hr => ⟨(he8_dec r hr).1, (he8_dec r hr).2.1, (he8_dec r hr).2.2.1⟩,
      fun k hk v hv => hk_fin k hk v hv,
      hsm_iff, fun r hr => (hbi r hr).1⟩,
    ⟨hsym_bi, hsym_gi, hsym_ha, hfcc_bi, hK_gram,
      fun a => ⟨(hP_all a).1, (hP_all a).2.1, (hP_all a).2.2.1, (hP_all a).2.2.2.1⟩⟩⟩

#print axioms Z6xZ6_KK_ProtonStability_And_ThetaProtection
#print axioms Spin8_Mt30_PeriodicBC_And_OneLoopBetas
#print axioms E10_Alpha9Stability_And_Z5HiddenSU5DarkSector
#print axioms CommutingOperator_LinearizedEinstein_Bianchi_And_E12_l1_Weights
#print axioms KKProtonStability_Spin8Periodicity_Alpha9DarkSector_And_DiscreteBianchi

end Physics.Particles.KKProtonStabilitySpin8PeriodicityAndBianchi
