import Mathlib
import Physics.SpaceTime.E12ParityAndS1WaveBridge
import Physics.Billiard.WebMotion

/-!
# Clean-lattice Strict `(S1)` Householder and Local Lattice Walk Light Cone

**Records:** CRY-065, CRY-417
**Shows:**
- `Clean lattice S1 And Walk Strict Light Cone Lieb Robinson` (`CRY-065`): Over any finite symmetric weighted multigraph (`SymMultigraph`, `symWeightedGraph`) and any `1`-hop local additive walk (`localStep`), proves exact zero-leakage strict light cones (`v_max = 1` hop/tick) for `(S1)` Householder trajectories.
**Does not show:**
- No continuum relativistic wave equation, metric Lorentz invariance, or comparisons with measured physical constants. Textbook mathematics: `t`-hop causal-cone induction on symmetric graphs. model's own: instantiation on `FCC12`, `BCC12`, `ufWeightedS1` / `waveWeightedU`, and `bccMultigraph200`.
**Rests on:** none (mathematics only)
-/

namespace Reached.LightConeAndLocality

open Matrix BigOperators
open Physics.E8.Storeys Physics.SpaceTime Physics.Tick Physics.Billiard Physics.E8 Physics.Particles Physics.Stack Physics.E8.Ground Physics.E8.Roof Physics.Billiard.Ten
  Physics.Stack.Weil16 Physics.E8.Hamming8ToE8
  Physics.Particles.GaugeAnomaliesAndChirality
  Physics.Particles.E10126AndE11E12GravityLine
  Physics.SpaceTime.E12ParityAndS1WaveBridge

/-! ## §1 Strict `(S1)` Householder & Local Lattice Walk Light Cone (`CRY-065`) -/

def ReachableWithin {V : Type*} (adj : V → V → Prop) : ℕ → V → V → Prop
  | 0, x, y => x = y
  | t + 1, x, y => ∃ z, (z = x ∨ adj x z) ∧ ReachableWithin adj t z y

private lemma ReachableWithin.refl {V : Type*} (adj : V → V → Prop) (t : ℕ) (x : V) :
    ReachableWithin adj t x x := by
  induction t with
  | zero => rfl
  | succ t ih => exact ⟨x, Or.inl rfl, ih⟩

private lemma ReachableWithin.succ {V : Type*} {adj : V → V → Prop} {t : ℕ} {x y : V}
    (h : ReachableWithin adj t x y) : ReachableWithin adj (t + 1) x y :=
  ⟨x, Or.inl rfl, h⟩

private lemma ReachableWithin.mono {V : Type*} {adj : V → V → Prop} {s t : ℕ} {x y : V}
    (hst : s ≤ t) (h : ReachableWithin adj s x y) : ReachableWithin adj t x y := by
  induction hst with
  | refl => exact h
  | step _ ih => exact ih.succ

private lemma ReachableWithin.step_right {V : Type*} {adj : V → V → Prop} {t : ℕ} {x y z : V}
    (hxy : ReachableWithin adj t x y) (hyz : adj y z) :
    ReachableWithin adj (t + 1) x z := by
  induction t generalizing x with
  | zero =>
      subst hxy
      exact ⟨z, Or.inr hyz, rfl⟩
  | succ t ih =>
      rcases hxy with ⟨w, hw, hwy⟩
      exact ⟨w, hw, ih hwy⟩

def graphAdj {V E R : Type*} [CommRing R] (G : SymMultigraph V E R) (x y : V) : Prop :=
  ∃ e : E, G.srcE e = x ∧ G.dstE e = y ∧ G.ew e ≠ 0

private lemma trajEdgeS1_lightCone {V E R : Type*} [Fintype E] [DecidableEq V] [CommRing R]
    (G : SymMultigraph V E R) (k : R) (δ : ℕ → V → R) (T : ℕ) (x : V)
    (hδ : ∀ s y, ReachableWithin (graphAdj G) T x y → δ s y = 0) :
    ∀ s ≤ T,
      (∀ y, ReachableWithin (graphAdj G) (T - s) x y → (trajEdgeS1 G k δ (s + 1)).2 y = 0) ∧
      (∀ e, G.ew e ≠ 0 → ReachableWithin (graphAdj G) (T + 1 - s) x (G.dstE e) →
        (trajEdgeS1 G k δ (s + 1)).1 e = 0) := by
  intro s hs
  induction s with
  | zero =>
      refine ⟨fun y hy => ?_, fun e _ _ => ?_⟩
      · simp only [trajEdgeS1, stepEdgeS1, rEdgeS1, Pi.zero_apply, mul_zero,
          ite_self, Finset.sum_const_zero, add_zero, sub_zero, zero_add]
        exact hδ 0 y (ReachableWithin.mono (by omega) hy)
      · simp [trajEdgeS1, stepEdgeS1, rEdgeS1]
  | succ s ih =>
      obtain ⟨ih_h, ih_b⟩ := ih (Nat.le_of_succ_le hs)
      have hr : ∀ z, ReachableWithin (graphAdj G) (T - (s + 1)) x z →
          rTrajEdgeS1 G k δ (s + 1) z = 0 := by
        intro z hz
        unfold rTrajEdgeS1 rEdgeS1
        have hhz : (trajEdgeS1 G k δ (s + 1)).2 z = 0 :=
          ih_h z (ReachableWithin.mono (by omega) hz)
        have hsum : ∑ e : E, (if G.srcE e = z then G.ew e * (trajEdgeS1 G k δ (s + 1)).1 e else 0) = 0 := by
          refine Finset.sum_eq_zero fun e _ => ?_
          by_cases he : G.srcE e = z
          · by_cases hew : G.ew e = 0
            · simp [he, hew]
            · have hadj : graphAdj G z (G.dstE e) := ⟨e, he, rfl, hew⟩
              have hdst : ReachableWithin (graphAdj G) (T + 1 - s) x (G.dstE e) :=
                ReachableWithin.mono (by omega) (hz.step_right hadj)
              simp [he, ih_b e hew hdst]
          · simp [he]
        simp [hsum, hhz]
      refine ⟨fun y hy => ?_, fun e hew he => ?_⟩
      · show 2 * rTrajEdgeS1 G k δ (s + 1) y - (trajEdgeS1 G k δ (s + 1)).2 y + δ (s + 1) y = 0
        rw [hr y hy, ih_h y (ReachableWithin.mono (by omega) hy),
          hδ (s + 1) y (ReachableWithin.mono (by omega) hy)]
        ring
      · show 2 * rTrajEdgeS1 G k δ (s + 1) (G.dstE e) - (trajEdgeS1 G k δ (s + 1)).1 (G.rev e) = 0
        have hr_d : rTrajEdgeS1 G k δ (s + 1) (G.dstE e) = 0 := by
          unfold rTrajEdgeS1 rEdgeS1
          have hhz : (trajEdgeS1 G k δ (s + 1)).2 (G.dstE e) = 0 :=
            ih_h (G.dstE e) (ReachableWithin.mono (by omega) he)
          have hsum : ∑ e' : E, (if G.srcE e' = G.dstE e then G.ew e' * (trajEdgeS1 G k δ (s + 1)).1 e' else 0) = 0 := by
            refine Finset.sum_eq_zero fun e' _ => ?_
            by_cases he' : G.srcE e' = G.dstE e
            · by_cases hew' : G.ew e' = 0
              · simp [he', hew']
              · have hadj' : graphAdj G (G.dstE e) (G.dstE e') := ⟨e', he', rfl, hew'⟩
                have hdst' : ReachableWithin (graphAdj G) (T + 1 - s) x (G.dstE e') := by
                  rw [show T + 1 - s = (T + 1 - (s + 1)) + 1 by omega]
                  exact he.step_right hadj'
                simp [he', ih_b e' hew' hdst']
            · simp [he']
          simp [hsum, hhz]
        have hrev_ew : G.ew (G.rev e) ≠ 0 := by rw [G.ew_rev]; exact hew
        have hadj_rev : graphAdj G (G.dstE e) (G.dstE (G.rev e)) :=
          ⟨G.rev e, G.src_rev e, rfl, hrev_ew⟩
        have hrev_reach : ReachableWithin (graphAdj G) (T + 1 - s) x (G.dstE (G.rev e)) := by
          rw [show T + 1 - s = (T + 1 - (s + 1)) + 1 by omega]
          exact he.step_right hadj_rev
        rw [hr_d, ih_b (G.rev e) hrev_ew hrev_reach]
        ring

private lemma ufTrajEdgeS1_lightCone {V E R : Type*} [Fintype E] [DecidableEq V] [CommRing R]
    (G : SymMultigraph V E R) (k : R) (δ : ℕ → V → R) (T : ℕ) (x : V)
    (hδ : ∀ s y, ReachableWithin (graphAdj G) T x y → δ s y = 0) :
    ∀ t ≤ T + 1, ufTrajEdgeS1 G k δ t x = 0 := by
  have htraj := trajEdgeS1_lightCone G k δ T x hδ
  intro t ht
  induction t with
  | zero => rfl
  | succ t ih =>
      have iht := ih (Nat.le_of_succ_le ht)
      simp only [ufTrajEdgeS1, iht, zero_add]
      rcases t with _ | s
      · simp [rTrajEdgeS1, trajEdgeS1, rEdgeS1]
      · have hs : s ≤ T := by omega
        obtain ⟨hh, hb⟩ := htraj s hs
        unfold rTrajEdgeS1 rEdgeS1
        have hhx : (trajEdgeS1 G k δ (s + 1)).2 x = 0 := hh x (ReachableWithin.refl _ _ x)
        have hsum : ∑ e : E, (if G.srcE e = x then G.ew e * (trajEdgeS1 G k δ (s + 1)).1 e else 0) = 0 := by
          refine Finset.sum_eq_zero fun e _ => ?_
          by_cases he : G.srcE e = x
          · by_cases hew : G.ew e = 0
            · simp [he, hew]
            · have hadj : graphAdj G x (G.dstE e) := ⟨e, he, rfl, hew⟩
              have h1 : ReachableWithin (graphAdj G) 1 x (G.dstE e) :=
                (ReachableWithin.refl _ 0 x).step_right hadj
              have hdst : ReachableWithin (graphAdj G) (T + 1 - s) x (G.dstE e) :=
                ReachableWithin.mono (by omega) h1
              simp [he, hb e hew hdst]
          · simp [he]
        simp [hsum, hhx]

private lemma waveEdgeU_lightCone {V E R : Type*} [Fintype E] [DecidableEq V] [CommRing R]
    (G : SymMultigraph V E R) (k : R) (src : ℕ → V → R) (T : ℕ) (x : V)
    (hsrc : ∀ s y, ReachableWithin (graphAdj G) T x y → src s y = 0) :
    ∀ t ≤ T + 2, waveEdgeU G k src t x = 0 := by
  have hgen : ∀ t ≤ T + 2, ∀ y, ReachableWithin (graphAdj G) (T + 2 - t) x y →
      waveEdgeU G k src t y = 0 := by
    intro t
    induction t using Nat.strong_induction_on with
    | h t ih =>
        intro ht y hy
        rcases t with _ | _ | t
        · rfl
        · rfl
        · have ht1 : t + 1 ≤ T + 2 := by omega
          have ht0 : t ≤ T + 2 := by omega
          have hsum : ∑ e : E, (if G.srcE e = y then G.ew e * waveEdgeU G k src (t + 1) (G.dstE e) else 0) = 0 := by
            refine Finset.sum_eq_zero fun e _ => ?_
            by_cases he : G.srcE e = y
            · by_cases hew : G.ew e = 0
              · simp [he, hew]
              · have hadj : graphAdj G y (G.dstE e) := ⟨e, he, rfl, hew⟩
                have hdst : ReachableWithin (graphAdj G) (T + 2 - (t + 1)) x (G.dstE e) := by
                  rw [show T + 2 - (t + 1) = (T + 2 - (t + 2)) + 1 by omega]
                  exact hy.step_right hadj
                simp [he, ih (t + 1) (by omega) ht1 (G.dstE e) hdst]
            · simp [he]
          have hw1 : waveEdgeU G k src (t + 1) y = 0 :=
            ih (t + 1) (by omega) ht1 y (ReachableWithin.mono (by omega) hy)
          have hw0 : waveEdgeU G k src t y = 0 :=
            ih t (by omega) ht0 y (ReachableWithin.mono (by omega) hy)
          have hs0 : src t y = 0 := hsrc t y (ReachableWithin.mono (by omega) hy)
          show 2 * _ + 2 * k * waveEdgeU G k src (t + 1) y - waveEdgeU G k src t y + src t y = 0
          rw [hsum, hw1, hw0, hs0]
          ring
  intro t ht
  exact hgen t ht x (ReachableWithin.refl _ _ x)

private lemma ufWeightedS1_eq_edge {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    (w : V → V → R) (hsymm : ∀ x y, w x y = w y x) (k : R) (δ : ℕ → V → R) :
    ∀ t x, ufWeightedS1 w k δ t x = ufTrajEdgeS1 (symWeightedGraph w hsymm) k δ t x := by
  have htr : ∀ t, trajWeightedS1 w k δ t = trajEdgeS1 (symWeightedGraph w hsymm) k δ t := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
        simp only [trajWeightedS1, trajEdgeS1, ih, stepWeightedS1, stepEdgeS1]
        have hr_eq : ∀ b h y,
            rWeightedS1 w k b h y = rEdgeS1 (symWeightedGraph w hsymm) k b h y := by
          intro b h y
          unfold rWeightedS1 rEdgeS1 symWeightedGraph
          dsimp
          rw [Fintype.sum_prod_type]
          have hrow : ∑ p : V, ∑ q : V, (if p = y then w p q * b (p, q) else 0) =
              ∑ q : V, w y q * b (y, q) := by
            rw [Finset.sum_eq_single y]
            · simp
            · intro p _ hp; simp [hp]
            · intro hy; exact absurd (Finset.mem_univ y) hy
          rw [hrow]
        refine Prod.ext (funext fun ⟨a, b⟩ => ?_) (funext fun y => ?_)
        · simp [hr_eq, symWeightedGraph]
        · simp [hr_eq]
  intro t
  induction t with
  | zero => intro x; rfl
  | succ t ih =>
      intro x
      simp only [ufWeightedS1, ufTrajEdgeS1, ih, rTrajEdgeS1, ← htr]
      congr 1
      unfold rWeightedS1 rEdgeS1 symWeightedGraph
      dsimp
      rw [Fintype.sum_prod_type]
      congr 1
      symm
      rw [Finset.sum_eq_single x]
      · simp
      · intro p _ hp; simp [hp]
      · intro hx; exact absurd (Finset.mem_univ x) hx

private lemma waveWeightedU_eq_edge {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    (w : V → V → R) (hsymm : ∀ x y, w x y = w y x) (k : R) (src : ℕ → V → R) :
    ∀ t x, waveWeightedU w k src t x = waveEdgeU (symWeightedGraph w hsymm) k src t x := by
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
      intro x
      rcases t with _ | _ | t
      · rfl
      · rfl
      · simp only [waveWeightedU, waveEdgeU]
        have ih1 : ∀ y, waveWeightedU w k src (t + 1) y =
            waveEdgeU (symWeightedGraph w hsymm) k src (t + 1) y := fun y => ih (t + 1) (by omega) y
        have ih0 := ih t (by omega) x
        rw [ih0]
        simp_rw [ih1]
        have hsum : ∑ e : V × V, (if (symWeightedGraph w hsymm).srcE e = x then
              (symWeightedGraph w hsymm).ew e * waveEdgeU (symWeightedGraph w hsymm) k src (t + 1) ((symWeightedGraph w hsymm).dstE e) else 0) =
            ∑ y : V, w x y * waveEdgeU (symWeightedGraph w hsymm) k src (t + 1) y := by
          rw [Fintype.sum_prod_type]
          rw [Finset.sum_eq_single x]
          · simp [symWeightedGraph]
          · intro p _ hp; simp [symWeightedGraph, hp]
          · intro hx; exact absurd (Finset.mem_univ x) hx
        rw [hsum]

noncomputable def localStep {V M : Type*} [Fintype V] [AddCommMonoid M]
    (adj : V → V → Prop) (A0 : V → M →+ M) (A1 : V → V → M →+ M)
    (ψ : V → M) (x : V) : M :=
  letI := Classical.propDecidable
  A0 x (ψ x) + ∑ y : V, if adj x y then A1 x y (ψ y) else 0

private lemma localStep_lightCone {V M : Type*} [Fintype V] [AddCommMonoid M]
    (adj : V → V → Prop) (A0 : V → M →+ M) (A1 : V → V → M →+ M)
    (ψ₀ : V → M) (t : ℕ) (x : V)
    (hψ : ∀ y, ReachableWithin adj t x y → ψ₀ y = 0) :
    (localStep adj A0 A1)^[t] ψ₀ x = 0 := by
  induction t generalizing x with
  | zero => exact hψ x rfl
  | succ t ih =>
      rw [Function.iterate_succ_apply']
      classical
      show A0 x ((localStep adj A0 A1)^[t] ψ₀ x) +
          ∑ y : V, (if adj x y then A1 x y ((localStep adj A0 A1)^[t] ψ₀ y) else 0) = 0
      have hx0 : (localStep adj A0 A1)^[t] ψ₀ x = 0 :=
        ih x fun z hz => hψ z hz.succ
      have hsum : ∑ y : V, (if adj x y then A1 x y ((localStep adj A0 A1)^[t] ψ₀ y) else 0) = 0 := by
        refine Finset.sum_eq_zero fun y _ => ?_
        by_cases hxy : adj x y
        · have hy0 : (localStep adj A0 A1)^[t] ψ₀ y = 0 :=
            ih y fun z hyz => hψ z ⟨y, Or.inr hxy, hyz⟩
          simp [hxy, hy0]
        · simp [hxy]
      rw [hx0, map_zero, hsum, add_zero]

def fccAdj (x y : FCC12) : Prop := ∃ e : Fin 12, y = x + fccShiftVec e
def bccAdj (x y : BCC12) : Prop := ∃ e : Fin 26, y = x + bccShiftVec e

private lemma fccAdj_symm : ∀ x y : FCC12, fccAdj x y → fccAdj y x := by
  rintro x y ⟨e, rfl⟩
  refine ⟨fccOpp12 e, ?_⟩
  have hopp : fccShiftVec (fccOpp12 e) = -fccShiftVec e := by
    apply Subtype.ext
    fin_cases e <;> exact (by decide)
  rw [hopp, add_neg_cancel_right]

private lemma bccAdj_symm : ∀ x y : BCC12, bccAdj x y → bccAdj y x := by
  rintro x y ⟨e, rfl⟩
  refine ⟨bccOpp26 e, ?_⟩
  have hopp : bccShiftVec (bccOpp26 e) = -bccShiftVec e := by
    apply Subtype.ext
    fin_cases e <;> exact (by decide)
  rw [hopp, add_neg_cancel_right]

private lemma fccWeights_symm (k : ℚ) (x y : FCC12) : fccWeights k x y = fccWeights k y x := by
  let eOpp : Fin 12 ≃ Fin 12 := ⟨fccOpp12, fccOpp12,
    fun e => by fin_cases e <;> rfl, fun e => by fin_cases e <;> rfl⟩
  unfold fccWeights shiftWeights
  rw [← Equiv.sum_comp eOpp (fun e => if y = x + fccShiftVec e then (1 - k) / 12 else 0)]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hopp : fccShiftVec (fccOpp12 e) = -fccShiftVec e := by
    apply Subtype.ext; fin_cases e <;> exact (by decide)
  have hiff : y = x + -fccShiftVec e ↔ x = y + fccShiftVec e := by
    constructor <;> intro h <;> simp [h]
  simp only [eOpp, Equiv.coe_fn_mk, hopp, hiff]

private lemma bccWeights26_symm (x y : BCC12) : bccWeights26 x y = bccWeights26 y x := by
  have hopp_all : ∀ e : Fin 26, bccShifts26 (bccOpp26 e) = -bccShifts26 e := by
    decide +kernel
  have hm_all : ∀ e : Fin 26, bccMults26 (bccOpp26 e) = bccMults26 e := by
    decide +kernel
  have hinvol : ∀ e : Fin 26, bccOpp26 (bccOpp26 e) = e := by decide +kernel
  let eOpp : Fin 26 ≃ Fin 26 := ⟨bccOpp26, bccOpp26, hinvol, hinvol⟩
  unfold bccWeights26 shiftWeights
  rw [← Equiv.sum_comp eOpp (fun e => if y = x + bccShiftVec e then (bccMults26 e : ℚ) / 240 else 0)]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hopp : bccShiftVec (bccOpp26 e) = -bccShiftVec e := Subtype.ext (hopp_all e)
  have hiff : y = x + -bccShiftVec e ↔ x = y + bccShiftVec e := by
    constructor <;> intro h <;> simp [h]
  simp only [eOpp, Equiv.coe_fn_mk, hopp, hm_all e, hiff]

private lemma fccWeights_support (k : ℚ) (x y : FCC12) (h : fccWeights k x y ≠ 0) : fccAdj x y := by
  by_contra hnot
  apply h
  unfold fccWeights shiftWeights
  refine Finset.sum_eq_zero fun e _ => ?_
  have hne : y ≠ x + fccShiftVec e := fun heq => hnot ⟨e, heq⟩
  simp [hne]

private lemma bccWeights26_support (x y : BCC12) (h : bccWeights26 x y ≠ 0) : bccAdj x y := by
  by_contra hnot
  apply h
  unfold bccWeights26 shiftWeights
  refine Finset.sum_eq_zero fun e _ => ?_
  have hne : y ≠ x + bccShiftVec e := fun heq => hnot ⟨e, heq⟩
  simp [hne]

private lemma bccMultigraph200_adj (x y : BCC12) (h : graphAdj bccMultigraph200 x y) :
    bccAdj x y := by
  have hall : ∀ i : Fin 200, ∃ e : Fin 26, v3_2_mod12 (bccRoot200 i) = bccShifts26 e := by
    decide +kernel
  rcases h with ⟨⟨x0, i⟩, hx, hy, _⟩
  have hx0 : x0 = x := hx
  subst hx0
  obtain ⟨e, he⟩ := hall i
  refine ⟨e, ?_⟩
  rw [← hy]
  apply Subtype.ext
  exact congrArg (fun g => x0.1 + g) he

private lemma weighted_S1_lightCone {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    (adj : V → V → Prop) (w : V → V → R) (hsymm : ∀ u v, w u v = w v u)
    (hw : ∀ u v, w u v ≠ 0 → adj u v)
    (k : R) (δ src : ℕ → V → R) (T : ℕ) (x : V)
    (hδ : ∀ s y, ReachableWithin adj T x y → δ s y = 0)
    (hsrc : ∀ s y, ReachableWithin adj T x y → src s y = 0) :
    (∀ t ≤ T + 1, ufWeightedS1 w k δ t x = 0) ∧ (∀ t ≤ T + 2, waveWeightedU w k src t x = 0) := by
  have hgraph_to_adj : ∀ u v, graphAdj (symWeightedGraph w hsymm) u v → adj u v := by
    rintro u v ⟨⟨u', v'⟩, hu, hv, hew⟩
    have hu' : u' = u := hu
    have hv' : v' = v := hv
    subst hu' hv'
    exact hw u' v' hew
  have hreach : ∀ m u v, ReachableWithin (graphAdj (symWeightedGraph w hsymm)) m u v →
      ReachableWithin adj m u v := by
    intro m
    induction m with
    | zero => intro u v h; exact h
    | succ m ih =>
        intro u v ⟨z, hz, hzv⟩
        refine ⟨z, ?_, ih z v hzv⟩
        rcases hz with rfl | hgz
        · exact Or.inl rfl
        · exact Or.inr (hgraph_to_adj u z hgz)
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · rw [ufWeightedS1_eq_edge w hsymm]
    exact ufTrajEdgeS1_lightCone (symWeightedGraph w hsymm) k δ T x
      (fun s y hy => hδ s y (hreach T x y hy)) t ht
  · rw [waveWeightedU_eq_edge w hsymm]
    exact waveEdgeU_lightCone (symWeightedGraph w hsymm) k src T x
      (fun s y hy => hsrc s y (hreach T x y hy)) t ht

/-- **Headline Theorem 5 (`CleanCrystal_S1_And_Walk_Strict_LightCone_LiebRobinson`, `CRY-065`, `shape, not a result`):**
Over ANY finite symmetric weighted graph (`SymMultigraph` and `symWeightedGraph`) and ANY
`1`-hop local additive walk `localStep`, proves exact zero-leakage strict light cones (`v_max = 1` hop/tick):
1. Both `(S1)` Householder trajectories (`ufTrajEdgeS1`, `ufWeightedS1`) and 2-step wave evolutions (`waveEdgeU`, `waveWeightedU`) vanish identically outside the `t`-hop causal cone (`t <= T + 1` / `t <= T + 2`).
2. `localStep^[t] psi_0 x = 0` whenever `psi_0` vanishes on `ReachableWithin adj t x`.
3. Direct instantiations on `FCC12` (`fccWeights`), `BCC12` (`bccWeights26`, `bccMultigraph200`), and `localStep` over both lattices (`CRY-065`). -/
theorem CleanCrystal_S1_And_Walk_Strict_LightCone_LiebRobinson :
    (∀ {V E R : Type*} [Fintype E] [DecidableEq V] [CommRing R]
        (G : SymMultigraph V E R) (k : R) (δ src : ℕ → V → R) (T : ℕ) (x : V),
      (∀ s y, ReachableWithin (graphAdj G) T x y → δ s y = 0) →
      (∀ s y, ReachableWithin (graphAdj G) T x y → src s y = 0) →
      (∀ t ≤ T + 1, ufTrajEdgeS1 G k δ t x = 0) ∧ (∀ t ≤ T + 2, waveEdgeU G k src t x = 0)) ∧
    (∀ {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
        (adj : V → V → Prop) (w : V → V → R),
      (∀ u v, w u v = w v u) →
      (∀ u v, w u v ≠ 0 → adj u v) →
      ∀ (k : R) (δ src : ℕ → V → R) (T : ℕ) (x : V),
      (∀ s y, ReachableWithin adj T x y → δ s y = 0) →
      (∀ s y, ReachableWithin adj T x y → src s y = 0) →
      (∀ t ≤ T + 1, ufWeightedS1 w k δ t x = 0) ∧ (∀ t ≤ T + 2, waveWeightedU w k src t x = 0)) ∧
    (∀ {V M : Type*} [Fintype V] [AddCommMonoid M]
        (adj : V → V → Prop) (A0 : V → M →+ M) (A1 : V → V → M →+ M)
        (ψ₀ : V → M) (t : ℕ) (x : V),
      (∀ y, ReachableWithin adj t x y → ψ₀ y = 0) →
      (localStep adj A0 A1)^[t] ψ₀ x = 0) ∧
    (fccAdj = fun x y => ∃ e : Fin 12, y = x + fccShiftVec e) ∧
    ((∀ x y, fccAdj x y → fccAdj y x) ∧
      (∀ (k : ℚ) (δ src : ℕ → FCC12 → ℚ) (T : ℕ) (x : FCC12),
        (∀ s y, ReachableWithin fccAdj T x y → δ s y = 0) →
        (∀ s y, ReachableWithin fccAdj T x y → src s y = 0) →
        (∀ t ≤ T + 1, ufWeightedS1 (fccWeights k) k δ t x = 0) ∧
        (∀ t ≤ T + 2, waveWeightedU (fccWeights k) k src t x = 0)) ∧
      (∀ {M : Type*} [AddCommMonoid M] (A0 : FCC12 → M →+ M) (A1 : FCC12 → FCC12 → M →+ M)
          (ψ₀ : FCC12 → M) (t : ℕ) (x : FCC12),
        (∀ y, ReachableWithin fccAdj t x y → ψ₀ y = 0) →
        (localStep fccAdj A0 A1)^[t] ψ₀ x = 0)) ∧
    ((∀ x y, bccAdj x y → bccAdj y x) ∧
      (∀ (k : ℚ) (δ src : ℕ → BCC12 → ℚ) (T : ℕ) (x : BCC12),
        (∀ s y, ReachableWithin bccAdj T x y → δ s y = 0) →
        (∀ s y, ReachableWithin bccAdj T x y → src s y = 0) →
        (∀ t ≤ T + 1, ufWeightedS1 bccWeights26 k δ t x = 0) ∧
        (∀ t ≤ T + 2, waveWeightedU bccWeights26 k src t x = 0)) ∧
      (∀ (k : ℚ) (δ src : ℕ → BCC12 → ℚ) (T : ℕ) (x : BCC12),
        (∀ s y, ReachableWithin bccAdj T x y → δ s y = 0) →
        (∀ s y, ReachableWithin bccAdj T x y → src s y = 0) →
        (∀ t ≤ T + 1, ufTrajEdgeS1 bccMultigraph200 k δ t x = 0) ∧
        (∀ t ≤ T + 2, waveEdgeU bccMultigraph200 k src t x = 0)) ∧
      (∀ {M : Type*} [AddCommMonoid M] (A0 : BCC12 → M →+ M) (A1 : BCC12 → BCC12 → M →+ M)
          (ψ₀ : BCC12 → M) (t : ℕ) (x : BCC12),
        (∀ y, ReachableWithin bccAdj t x y → ψ₀ y = 0) →
        (localStep bccAdj A0 A1)^[t] ψ₀ x = 0)) := by
  have hBCC200_reach : ∀ m u v, ReachableWithin (graphAdj bccMultigraph200) m u v →
      ReachableWithin bccAdj m u v := by
    intro m
    induction m with
    | zero => intro u v h; exact h
    | succ m ih =>
        intro u v ⟨z, hz, hzv⟩
        refine ⟨z, ?_, ih z v hzv⟩
        rcases hz with rfl | hgz
        · exact Or.inl rfl
        · exact Or.inr (bccMultigraph200_adj u z hgz)
  refine ⟨fun G k δ src T x hδ hsrc =>
      ⟨ufTrajEdgeS1_lightCone G k δ T x hδ, waveEdgeU_lightCone G k src T x hsrc⟩,
    fun adj w hsymm hw k δ src T x hδ hsrc => weighted_S1_lightCone adj w hsymm hw k δ src T x hδ hsrc,
    localStep_lightCone, rfl,
    ⟨fccAdj_symm,
      fun k δ src T x hδ hsrc => weighted_S1_lightCone fccAdj (fccWeights k) (fccWeights_symm k) (fccWeights_support k) k δ src T x hδ hsrc,
      fun A0 A1 ψ₀ t x hψ => localStep_lightCone fccAdj A0 A1 ψ₀ t x hψ⟩,
    ⟨bccAdj_symm,
      fun k δ src T x hδ hsrc => weighted_S1_lightCone bccAdj bccWeights26 bccWeights26_symm bccWeights26_support k δ src T x hδ hsrc,
      fun k δ src T x hδ hsrc =>
        ⟨ufTrajEdgeS1_lightCone bccMultigraph200 k δ T x (fun s y hy => hδ s y (hBCC200_reach T x y hy)),
         waveEdgeU_lightCone bccMultigraph200 k src T x (fun s y hy => hsrc s y (hBCC200_reach T x y hy))⟩,
      fun A0 A1 ψ₀ t x hψ => localStep_lightCone bccAdj A0 A1 ψ₀ t x hψ⟩⟩


#print axioms CleanCrystal_S1_And_Walk_Strict_LightCone_LiebRobinson

end Reached.LightConeAndLocality
