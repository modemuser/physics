import Mathlib
import Physics.Stack.Turn
import Physics.Particles.OneWalkerPerChi

/-!
# `HL-42.0` (`CRY-015`): The 15th power of E8's Coxeter element is `-1`, negates every charge, and chirality comes from one walker per root-with-opposite

**Records:** CRY-886
**Shows:**
- §1 **15th power of E8's Coxeter element is `-1`**: `mt_pow_fifteen` (`Turn.Mt ^ 15 = -1`), `mt_pow_thirty` (`Turn.Mt ^ 30 = 1`), `cox15_step_eq_neg` (`Turn.step^[15] v = -v` for all `v : Fin 8 → ℤ`), `cox15_turn_eq_neg` (`Turn.turn^[15] v = -v`), plus `Turn.MtRev ^ 15 = -1` and `Roof.coxeter_fifteen` (`coxeter ^ 15 =.
- §2 **Swaps `Sixteen.Up ↔ Sixteen.Down` and `Mplus ↔ Mminus`**: `Turn.step^[15]` restricts to bijections `Set.BijOn (Turn.step^[15]) Sixteen.Up Sixteen.Down` (`cox15_bijOn_up_down`) and `Set.BijOn (Turn.step^[15]) OneWalkerPerChi.Mplus OneWalkerPerChi.Mminus` (`cox15_bijOn_Mplus_Mminus`) and their inverses; complements.
- §3 **Negates all SM charges**: `Turn.step^[15]` negates `Sixteen.sg`, `Hub.slot`, `MassKeepsCharge.qx w`, `Hub.chargeOf w`, `OneWalkerPerChi.pair5`, and `Sixteen.q3` on EVERY `v : Fin 8 → ℤ`.
- §4 **Zero-sum chiral obstruction**: every odd function `f` (`∀ v, f (-v) = -f v`) sums to `0` over all 240 E8 roots `ThreeAndFamilies.rl` (`e8_roots_zero_sum`) and over all 128 matter roots `matterL` (`matter_zero_sum`), hence every SM linear charge `qx w` sums to `0` on both (`sm_charges_zero_sum`).
- §5 **Connection to `Reached/OneWalkerPerChi`**: `Turn.step^[15]` commutes with every gauge reflection `Sixteen.refR r` (`cox15_commutes_refR`) and preserves `OneWalkerPerChi.Reaches` (`cox15_preserves_reaches`).
**Does not show:**
- E8 and its Bourbaki node order (`Ground`); `Turn.turn` / `Turn.Mt` (product of the 8 node mirrors in order `1..8`), `Turn.MtRev`, and `RootsAsPieces.coxeter` (bipartite order).
- the model's five-slot SM charge weight vectors (`Sixteen.H3`, `Sixteen.H8`, `Hub.T3s`, `Hub.Ys`, `Hub.Qs`, `MassKeepsCharge.BL`) and `HandAndMirror.P4`, `HandAndMirror.P5`.
- The one-walker-per-`χ` condition on `OneWalkerPerChi.Matter` (exactly one of `{e, -e}` in `S`) and `OneWalkerPerChi.Gauge`-reflection closure (`D5 ⊕ A3`, 52 roots).
- Unbroken-`E6` remark**: `Turn.Mt` is a Coxeter element of `E8` (`orderOf Mt = 30`, `Mt^15 = -1`), NOT an element of `W(E6)` (`E6` has Coxeter number `12` and `-1 ∉ W(E6)`; `Turn.storeys_not_kept` shows `Turn.turn` itself does not keep `Storey 6`, though `Mt^15 = -1` keeps `Storey 6` and swaps `Sixteen.Up ↔.
**Rests on:** none (mathematics only)
-/

namespace Physics.Tick.OneWalkerNegatesCharges

open Matrix Physics.E8.Storeys
open Physics.Particles Physics.Tick Physics.E8 Physics.Stack
open Physics.Matter Physics.Particles

/-! ## §1 The 15th power of E8's Coxeter element is `-1` -/

/-- The 15th power of E8's Coxeter matrix `Turn.Mt` is `-1`. -/
theorem mt_pow_fifteen : Turn.Mt ^ 15 = -1 :=
  Turn.Mt_pow.2.2.2.2.2.1

/-- The 30th power of `Turn.Mt` is `1`. -/
theorem mt_pow_thirty : Turn.Mt ^ 30 = 1 :=
  Turn.Mt_pow.2.2.2.2.2.2

/-- Fifteen applications of `Turn.step` negate every vector `v : Fin 8 → ℤ`. -/
theorem cox15_step_eq_neg (v : Fin 8 → ℤ) : Turn.step^[15] v = -v := by
  rw [Turn.iter_eq, mt_pow_fifteen, Matrix.neg_mulVec, Matrix.one_mulVec]

/-- Fifteen applications of `Turn.turn` negate every vector `v : Fin 8 → ℤ`. -/
theorem cox15_turn_eq_neg (v : Fin 8 → ℤ) : Turn.turn^[15] v = -v := by
  rw [Turn.turn_eq_step]
  exact cox15_step_eq_neg v

/-- Summary of prebuilt Coxeter 15th-power `-1` facts (`Turn.Mt`, `Turn.MtRev`, and bipartite
`RootsAsPieces.coxeter`). -/
theorem coxeter_fifteen_powers :
    Turn.Mt ^ 15 = -1 ∧ Turn.Mt ^ 30 = 1 ∧ Turn.MtRev ^ 15 = -1 ∧
    Physics.E8.RootsAsPieces.coxeter E8 Physics.E8.RootsAsPieces.colA8 Physics.E8.RootsAsPieces.colB8 ^ 15 = -1 ∧
    (∀ v : Fin 8 → ℤ, Turn.step^[15] v = -v ∧ Turn.turn^[15] v = -v) :=
  ⟨mt_pow_fifteen, mt_pow_thirty, Turn.rev_matrix.2.2.1, Roof.coxeter_fifteen,
    fun v => ⟨cox15_step_eq_neg v, cox15_turn_eq_neg v⟩⟩

theorem cox15_preserves_root {v : Fin 8 → ℤ} :
    IsRoot E8 (Turn.step^[15] v) ↔ IsRoot E8 v := by
  rw [cox15_step_eq_neg]
  constructor
  · intro h
    simpa using Physics.Particles.OneWalkerPerChi.neg_root h
  · exact Physics.Particles.OneWalkerPerChi.neg_root

theorem cox15_preserves_storey (n : ℕ) {v : Fin 8 → ℤ} :
    Turn.step^[15] v ∈ Ground.Storey n ↔ v ∈ Ground.Storey n := by
  rw [cox15_step_eq_neg]
  constructor
  · rintro ⟨hr, hs⟩
    refine ⟨by simpa using Physics.Particles.OneWalkerPerChi.neg_root hr, fun j hj => ?_⟩
    have h := hs j hj
    simp only [Pi.neg_apply] at h
    omega
  · rintro ⟨hr, hs⟩
    refine ⟨Physics.Particles.OneWalkerPerChi.neg_root hr, fun j hj => ?_⟩
    simp only [Pi.neg_apply, hs j hj, neg_zero]

theorem cox15_preserves_pair (u v : Fin 8 → ℤ) :
    Roof.pair (Turn.step^[15] u) (Turn.step^[15] v) = Roof.pair u v := by
  rw [cox15_step_eq_neg, cox15_step_eq_neg]
  simp only [Roof.pair, Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg]

/-! ## §2 Swapping `Sixteen.Up ↔ Sixteen.Down` and `Mplus ↔ Mminus` -/

theorem cox15_mem_up_iff_down {v : Fin 8 → ℤ} :
    Turn.step^[15] v ∈ Sixteen.Up ↔ v ∈ Sixteen.Down := by
  rw [cox15_step_eq_neg, Sixteen.mem_Up, Sixteen.mem_Down]
  constructor
  · rintro ⟨hr, h5, h6, h7⟩
    refine ⟨by simpa using Physics.Particles.OneWalkerPerChi.neg_root hr, ?_, ?_, ?_⟩ <;>
      simp only [Pi.neg_apply] at h5 h6 h7 <;> omega
  · rintro ⟨hr, h5, h6, h7⟩
    refine ⟨Physics.Particles.OneWalkerPerChi.neg_root hr, ?_, ?_, ?_⟩ <;>
      simp only [Pi.neg_apply] <;> omega

theorem cox15_mem_down_iff_up {v : Fin 8 → ℤ} :
    Turn.step^[15] v ∈ Sixteen.Down ↔ v ∈ Sixteen.Up := by
  rw [cox15_step_eq_neg, Sixteen.mem_Down, Sixteen.mem_Up]
  constructor
  · rintro ⟨hr, h5, h6, h7⟩
    refine ⟨by simpa using Physics.Particles.OneWalkerPerChi.neg_root hr, ?_, ?_, ?_⟩ <;>
      simp only [Pi.neg_apply] at h5 h6 h7 <;> omega
  · rintro ⟨hr, h5, h6, h7⟩
    refine ⟨Physics.Particles.OneWalkerPerChi.neg_root hr, ?_, ?_, ?_⟩ <;>
      simp only [Pi.neg_apply] <;> omega

theorem cox15_bijOn_up_down : Set.BijOn (Turn.step^[15]) Sixteen.Up Sixteen.Down := by
  refine ⟨fun v hv => cox15_mem_down_iff_up.2 hv,
    fun v _ w _ h => by rw [cox15_step_eq_neg, cox15_step_eq_neg] at h; exact neg_injective h,
    fun w hw => ⟨-w, ?_, by rw [cox15_step_eq_neg, neg_neg]⟩⟩
  exact cox15_mem_down_iff_up.1 (by rw [cox15_step_eq_neg, neg_neg]; exact hw)

theorem cox15_bijOn_down_up : Set.BijOn (Turn.step^[15]) Sixteen.Down Sixteen.Up := by
  refine ⟨fun v hv => cox15_mem_up_iff_down.2 hv,
    fun v _ w _ h => by rw [cox15_step_eq_neg, cox15_step_eq_neg] at h; exact neg_injective h,
    fun w hw => ⟨-w, ?_, by rw [cox15_step_eq_neg, neg_neg]⟩⟩
  exact cox15_mem_up_iff_down.1 (by rw [cox15_step_eq_neg, neg_neg]; exact hw)

theorem up_disjoint_down : Disjoint Sixteen.Up Sixteen.Down := by
  rw [Set.disjoint_left]
  intro v hv hw
  have h1 := (Sixteen.mem_Up.1 hv).2.1
  have h2 := (Sixteen.mem_Down.1 hw).2.1
  omega

theorem cox15_plusSet_up {v : Fin 8 → ℤ} (hv : v ∈ Sixteen.Up) :
    Sixteen.plusSet (Turn.step^[15] v) = (Sixteen.plusSet v)ᶜ := by
  rw [cox15_step_eq_neg]
  exact (Sixteen.down_is_odd hv).2.1

theorem up_subset_Mplus : Sixteen.Up ⊆ Physics.Particles.OneWalkerPerChi.Mplus := by
  intro v hv
  rw [Families.up_eq_copy] at hv
  exact ⟨hv.1, by rw [hv.2]; decide⟩

theorem down_subset_Mminus : Sixteen.Down ⊆ Physics.Particles.OneWalkerPerChi.Mminus := by
  intro v hv
  rw [Physics.Particles.OneWalkerPerChi.mem_Mminus, ← cox15_step_eq_neg v]
  exact up_subset_Mplus (cox15_mem_up_iff_down.2 hv)

theorem cox15_mem_Mminus_iff_Mplus {v : Fin 8 → ℤ} :
    Turn.step^[15] v ∈ Physics.Particles.OneWalkerPerChi.Mminus ↔ v ∈ Physics.Particles.OneWalkerPerChi.Mplus := by
  rw [cox15_step_eq_neg, Physics.Particles.OneWalkerPerChi.mem_Mminus, neg_neg]

theorem cox15_mem_Mplus_iff_Mminus {v : Fin 8 → ℤ} :
    Turn.step^[15] v ∈ Physics.Particles.OneWalkerPerChi.Mplus ↔ v ∈ Physics.Particles.OneWalkerPerChi.Mminus := by
  rw [cox15_step_eq_neg, Physics.Particles.OneWalkerPerChi.mem_Mminus]

theorem cox15_bijOn_Mplus_Mminus :
    Set.BijOn (Turn.step^[15]) Physics.Particles.OneWalkerPerChi.Mplus Physics.Particles.OneWalkerPerChi.Mminus := by
  refine ⟨fun v hv => cox15_mem_Mminus_iff_Mplus.2 hv,
    fun v _ w _ h => by rw [cox15_step_eq_neg, cox15_step_eq_neg] at h; exact neg_injective h,
    fun w hw => ⟨-w, cox15_mem_Mminus_iff_Mplus.1 (by rw [cox15_step_eq_neg, neg_neg]; exact hw),
      by rw [cox15_step_eq_neg, neg_neg]⟩⟩

theorem cox15_bijOn_Mminus_Mplus :
    Set.BijOn (Turn.step^[15]) Physics.Particles.OneWalkerPerChi.Mminus Physics.Particles.OneWalkerPerChi.Mplus := by
  refine ⟨fun v hv => cox15_mem_Mplus_iff_Mminus.2 hv,
    fun v _ w _ h => by rw [cox15_step_eq_neg, cox15_step_eq_neg] at h; exact neg_injective h,
    fun w hw => ⟨-w, cox15_mem_Mplus_iff_Mminus.1 (by rw [cox15_step_eq_neg, neg_neg]; exact hw),
      by rw [cox15_step_eq_neg, neg_neg]⟩⟩

theorem cox15_preserves_matter {v : Fin 8 → ℤ} :
    Turn.step^[15] v ∈ Physics.Particles.OneWalkerPerChi.Matter ↔ v ∈ Physics.Particles.OneWalkerPerChi.Matter := by
  rw [Physics.Particles.OneWalkerPerChi.matter_roots_two_classes.1, Set.mem_union, Set.mem_union,
    cox15_mem_Mplus_iff_Mminus, cox15_mem_Mminus_iff_Mplus, or_comm]

private lemma gaugeTrips_neg :
    ∀ t ∈ Physics.Particles.OneWalkerPerChi.gaugeTrips, -t ∈ Physics.Particles.OneWalkerPerChi.gaugeTrips := by
  decide

theorem cox15_preserves_gauge {r : Fin 8 → ℤ} :
    Turn.step^[15] r ∈ Physics.Particles.OneWalkerPerChi.Gauge ↔ r ∈ Physics.Particles.OneWalkerPerChi.Gauge := by
  rw [cox15_step_eq_neg]
  constructor
  · rintro ⟨hr, ht⟩
    have hr' : IsRoot E8 r := by simpa using Physics.Particles.OneWalkerPerChi.neg_root hr
    have ht' : Families.trip r ∈ Physics.Particles.OneWalkerPerChi.gaugeTrips := by
      have h := gaugeTrips_neg _ ht
      rwa [Families.trip_neg, neg_neg] at h
    exact ⟨hr', ht'⟩
  · rintro ⟨hr, ht⟩
    refine ⟨Physics.Particles.OneWalkerPerChi.neg_root hr, ?_⟩
    rw [Families.trip_neg]
    exact gaugeTrips_neg _ ht

theorem cox15_P4_P5 (v : Fin 8 → ℤ) :
    HandAndMirror.P4 (Turn.step^[15] v) = HandAndMirror.P4 v ∧
      HandAndMirror.P5 (Turn.step^[15] v) = -HandAndMirror.P5 v := by
  rw [cox15_step_eq_neg]
  exact HandAndMirror.product_neg v

/-! ## §3 `Turn.step^[15]` (`-1`) negates every SM charge -/

theorem sg_neg (v : Fin 8 → ℤ) (a : Fin 5) : Sixteen.sg (-v) a = -Sixteen.sg v a := by
  fin_cases a <;> simp [Sixteen.sg] <;> ring

theorem slot_neg (v : Fin 8 → ℤ) (a : Fin 5) : Hub.slot (-v) a = -Hub.slot v a := by
  fin_cases a <;> simp [Hub.slot] <;> ring

theorem qx_neg (w : Fin 5 → ℚ) (v : Fin 8 → ℤ) :
    Physics.Matter.MassKeepsCharge.qx w (-v) = -Physics.Matter.MassKeepsCharge.qx w v := by
  simp only [Physics.Matter.MassKeepsCharge.qx, Fin.sum_univ_five, sg_neg]
  push_cast
  ring

theorem cox15_qx_neg (w : Fin 5 → ℚ) (v : Fin 8 → ℤ) :
    Physics.Matter.MassKeepsCharge.qx w (Turn.step^[15] v) = -Physics.Matter.MassKeepsCharge.qx w v := by
  rw [cox15_step_eq_neg, qx_neg]

theorem chargeOf_neg (w : Fin 5 → ℚ) (v : Fin 8 → ℤ) :
    Hub.chargeOf w (-v) = -Hub.chargeOf w v := by
  simp only [Hub.chargeOf, Fin.sum_univ_five, slot_neg]
  push_cast
  ring

theorem cox15_chargeOf_neg (w : Fin 5 → ℚ) (v : Fin 8 → ℤ) :
    Hub.chargeOf w (Turn.step^[15] v) = -Hub.chargeOf w v := by
  rw [cox15_step_eq_neg, chargeOf_neg]

theorem pair5_neg (w : Fin 5 → ℤ) (v : Fin 8 → ℤ) :
    Physics.Particles.OneWalkerPerChi.pair5 w (-v) = -Physics.Particles.OneWalkerPerChi.pair5 w v := by
  simp only [Physics.Particles.OneWalkerPerChi.pair5, sg_neg]
  ring

theorem cox15_pair5_neg (w : Fin 5 → ℤ) (v : Fin 8 → ℤ) :
    Physics.Particles.OneWalkerPerChi.pair5 w (Turn.step^[15] v) = -Physics.Particles.OneWalkerPerChi.pair5 w v := by
  rw [cox15_step_eq_neg, pair5_neg]

theorem q3_neg (v : Fin 8 → ℤ) : Sixteen.q3 (-v) = -Sixteen.q3 v := by
  simp only [Sixteen.q3, Ground.ceiling_neg]
  ring

theorem cox15_q3_neg (v : Fin 8 → ℤ) : Sixteen.q3 (Turn.step^[15] v) = -Sixteen.q3 v := by
  rw [cox15_step_eq_neg, q3_neg]

/-- **`Turn.step^[15]` (`Mt^15 = -1`) negates every Standard Model charge** on every vector
`v : Fin 8 → ℤ`: colour (`H3q`, `H8q`, integer `pair5 H3`, `pair5 H8`), weak isospin (`T3s`),
hypercharge (`Ys`), electric charge (`Qs`, `q3`), and `B - L` (`BL`). -/
theorem cox15_negates_sm_charges (v : Fin 8 → ℤ) :
    Physics.Matter.MassKeepsCharge.qx Physics.Matter.MassKeepsCharge.H3q (Turn.step^[15] v) =
      -Physics.Matter.MassKeepsCharge.qx Physics.Matter.MassKeepsCharge.H3q v ∧
    Physics.Matter.MassKeepsCharge.qx Physics.Matter.MassKeepsCharge.H8q (Turn.step^[15] v) =
      -Physics.Matter.MassKeepsCharge.qx Physics.Matter.MassKeepsCharge.H8q v ∧
    Physics.Particles.OneWalkerPerChi.pair5 Sixteen.H3 (Turn.step^[15] v) =
      -Physics.Particles.OneWalkerPerChi.pair5 Sixteen.H3 v ∧
    Physics.Particles.OneWalkerPerChi.pair5 Sixteen.H8 (Turn.step^[15] v) =
      -Physics.Particles.OneWalkerPerChi.pair5 Sixteen.H8 v ∧
    Physics.Matter.MassKeepsCharge.qx Hub.T3s (Turn.step^[15] v) = -Physics.Matter.MassKeepsCharge.qx Hub.T3s v ∧
    Physics.Matter.MassKeepsCharge.qx Hub.Ys (Turn.step^[15] v) = -Physics.Matter.MassKeepsCharge.qx Hub.Ys v ∧
    Physics.Matter.MassKeepsCharge.qx Hub.Qs (Turn.step^[15] v) = -Physics.Matter.MassKeepsCharge.qx Hub.Qs v ∧
    Physics.Matter.MassKeepsCharge.qx Physics.Matter.MassKeepsCharge.BL (Turn.step^[15] v) =
      -Physics.Matter.MassKeepsCharge.qx Physics.Matter.MassKeepsCharge.BL v ∧
    Hub.chargeOf Hub.T3s (Turn.step^[15] v) = -Hub.chargeOf Hub.T3s v ∧
    Hub.chargeOf Hub.Ys (Turn.step^[15] v) = -Hub.chargeOf Hub.Ys v ∧
    Hub.chargeOf Hub.Qs (Turn.step^[15] v) = -Hub.chargeOf Hub.Qs v ∧
    Sixteen.q3 (Turn.step^[15] v) = -Sixteen.q3 v :=
  ⟨cox15_qx_neg _ v, cox15_qx_neg _ v, cox15_pair5_neg _ v, cox15_pair5_neg _ v,
   cox15_qx_neg _ v, cox15_qx_neg _ v, cox15_qx_neg _ v, cox15_qx_neg _ v,
   cox15_chargeOf_neg _ v, cox15_chargeOf_neg _ v, cox15_chargeOf_neg _ v, cox15_q3_neg v⟩

private lemma chQ_five (w : Fin 5 → ℚ) (s : Finset (Fin 5)) :
    Physics.Particles.ChargesForcedOnTheSixteen.chQ w s =
      (if (0 : Fin 5) ∈ s then w 0 else 0) + (if (1 : Fin 5) ∈ s then w 1 else 0) +
      (if (2 : Fin 5) ∈ s then w 2 else 0) + (if (3 : Fin 5) ∈ s then w 3 else 0) +
      (if (4 : Fin 5) ∈ s then w 4 else 0) := by
  have h := Finset.sum_ite_mem (Finset.univ : Finset (Fin 5)) s w
  simp only [Finset.univ_inter] at h
  unfold Physics.Particles.ChargesForcedOnTheSixteen.chQ
  rw [← h, Fin.sum_univ_five]

private lemma chQ_compl (w : Fin 5 → ℚ) (s : Finset (Fin 5)) :
    Physics.Particles.ChargesForcedOnTheSixteen.chQ w sᶜ + Physics.Particles.ChargesForcedOnTheSixteen.chQ w s =
      ∑ a, w a := by
  rw [chQ_five, chQ_five, Fin.sum_univ_five]
  simp only [Finset.mem_compl]
  by_cases h0 : (0 : Fin 5) ∈ s <;> by_cases h1 : (1 : Fin 5) ∈ s <;>
    by_cases h2 : (2 : Fin 5) ∈ s <;> by_cases h3 : (3 : Fin 5) ∈ s <;>
    by_cases h4 : (4 : Fin 5) ∈ s <;>
    simp [h0, h1, h2, h3, h4] <;> ring

/-- On `Sixteen.Up`, `Turn.step^[15]` negates `rootCharge w` for every traceless weight `w`
(`H3q`, `H8q`, `Hub.T3s`, `Hub.Ys`, `Hub.Qs`). -/
theorem cox15_negates_rootCharge (w : Fin 5 → ℚ) (hsum : ∑ a, w a = 0)
    {v : Fin 8 → ℤ} (hv : v ∈ Sixteen.Up) :
    Physics.Particles.ChargesForcedOnTheSixteen.rootCharge w (Turn.step^[15] v) =
      -Physics.Particles.ChargesForcedOnTheSixteen.rootCharge w v := by
  unfold Physics.Particles.ChargesForcedOnTheSixteen.rootCharge
  rw [cox15_plusSet_up hv]
  have hc := chQ_compl w (Sixteen.plusSet v)
  rw [hsum] at hc
  linarith

theorem sm_weights_traceless :
    ∑ a, Physics.Matter.MassKeepsCharge.H3q a = 0 ∧
    ∑ a, Physics.Matter.MassKeepsCharge.H8q a = 0 ∧
    ∑ a, Hub.T3s a = 0 ∧
    ∑ a, Hub.Ys a = 0 ∧
    ∑ a, Hub.Qs a = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [Fin.sum_univ_five, Physics.Matter.MassKeepsCharge.H3q, Physics.Matter.MassKeepsCharge.H8q,
      Sixteen.H3, Sixteen.H8, Hub.T3s, Hub.Ys, Hub.Qs]
  all_goals norm_num

/-! ## §4 Zero-sum chiral obstruction over all 240 E8 roots and all 128 matter roots -/

private lemma list_map_neg_sum (f : (Fin 8 → ℤ) → ℚ) (hf : ∀ v, f (-v) = -f v)
    (L : List (Fin 8 → ℤ)) :
    (L.map (fun v => f (-v))).sum = -(L.map f).sum := by
  induction L with
  | nil => simp
  | cons a t ih => simp [hf a, ih]; ring

/-- Every odd function sums to zero over all 240 certified roots of E8 (`ThreeAndFamilies.rl`). -/
theorem e8_roots_zero_sum (f : (Fin 8 → ℤ) → ℚ) (hf : ∀ v, f (-v) = -f v) :
    (ThreeAndFamilies.rl.map f).sum = 0 := by
  change ((Physics.E8.Storeys.rootList (k := 8) Physics.E8.Storeys.P8).map f).sum = 0
  rw [Physics.E8.Storeys.rootList, List.map_append, List.sum_append]
  have h1 : ((Physics.E8.Storeys.P8.map fun l => -Physics.E8.Storeys.toFun (k := 8) l).map f) =
      (Physics.E8.Storeys.P8.map (Physics.E8.Storeys.toFun (k := 8))).map (fun v => f (-v)) := by
    simp only [List.map_map]; rfl
  rw [h1, list_map_neg_sum f hf]
  ring

/-- Explicit duplicate-free list of all 128 matter roots (`Mplus` paired with `Mminus`). -/
def matterL : List (Fin 8 → ℤ) :=
  Physics.Particles.OneWalkerPerChi.plusL ++ Physics.Particles.OneWalkerPerChi.plusL.map Neg.neg

theorem matterL_props :
    matterL.Nodup ∧ matterL.length = 128 ∧
    ∀ v, v ∈ matterL ↔ v ∈ Physics.Particles.OneWalkerPerChi.Matter := by
  have hdisj : List.Disjoint Physics.Particles.OneWalkerPerChi.plusL (Physics.Particles.OneWalkerPerChi.plusL.map Neg.neg) := by
    intro v hv1 hv2
    rw [List.mem_map] at hv2
    obtain ⟨u, hu, rfl⟩ := hv2
    have h1 := Physics.Particles.OneWalkerPerChi.mem_plusL.1 hv1
    have h2 : -u ∈ Physics.Particles.OneWalkerPerChi.Mminus := ⟨u, Physics.Particles.OneWalkerPerChi.mem_plusL.1 hu, rfl⟩
    exact Set.disjoint_left.1 Physics.Particles.OneWalkerPerChi.matter_roots_two_classes.2.1 h1 h2
  have hnd1 : Physics.Particles.OneWalkerPerChi.plusL.Nodup := cert8.nodup_rootList.filter _
  have hnd2 : (Physics.Particles.OneWalkerPerChi.plusL.map Neg.neg).Nodup := hnd1.map neg_injective
  refine ⟨List.nodup_append.2 ⟨hnd1, hnd2, fun _ ha _ hb hab => hdisj ha (hab ▸ hb)⟩, ?_, ?_⟩
  · simp [matterL, Physics.Particles.OneWalkerPerChi.plus_length]
  · intro v
    rw [matterL, List.mem_append, List.mem_map, Physics.Particles.OneWalkerPerChi.matter_roots_two_classes.1,
      Set.mem_union, Physics.Particles.OneWalkerPerChi.mem_plusL]
    refine or_congr_right ?_
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u, Physics.Particles.OneWalkerPerChi.mem_plusL.1 hu, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u, Physics.Particles.OneWalkerPerChi.mem_plusL.2 hu, rfl⟩

/-- Every odd function sums to zero over all 128 matter roots (`matterL`). -/
theorem matter_zero_sum (f : (Fin 8 → ℤ) → ℚ) (hf : ∀ v, f (-v) = -f v) :
    (matterL.map f).sum = 0 := by
  rw [matterL, List.map_append, List.sum_append]
  have h1 : (Physics.Particles.OneWalkerPerChi.plusL.map Neg.neg).map f =
      Physics.Particles.OneWalkerPerChi.plusL.map (fun v => f (-v)) := by
    simp only [List.map_map]; rfl
  rw [h1, list_map_neg_sum f hf]
  ring

/-- Every five-slot linear charge `MassKeepsCharge.qx w` (including `H3q`, `H8q`, `T3s`, `Ys`,
`Qs`, `BL`) sums to zero over all 240 roots and over all 128 matter roots. -/
theorem sm_charges_zero_sum (w : Fin 5 → ℚ) :
    (ThreeAndFamilies.rl.map (Physics.Matter.MassKeepsCharge.qx w)).sum = 0 ∧
    (matterL.map (Physics.Matter.MassKeepsCharge.qx w)).sum = 0 :=
  ⟨e8_roots_zero_sum _ (qx_neg w), matter_zero_sum _ (qx_neg w)⟩

/-! ## §5 Connection to `OneWalkerPerChi`: one walker per `{e, step^[15] e}` gives `Mplus` or `Mminus` -/

theorem cox15_commutes_refR (r v : Fin 8 → ℤ) :
    Sixteen.refR r (Turn.step^[15] v) = Turn.step^[15] (Sixteen.refR r v) := by
  rw [cox15_step_eq_neg, cox15_step_eq_neg, Physics.Particles.OneWalkerPerChi.refR_neg]

theorem refR_cox15_left (r v : Fin 8 → ℤ) :
    Sixteen.refR (Turn.step^[15] r) v = Sixteen.refR r v := by
  rw [cox15_step_eq_neg]
  ext i
  simp only [Sixteen.refR, Sixteen.pr, Matrix.mulVec_neg, dotProduct_neg, Pi.sub_apply,
    Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
  ring

theorem cox15_preserves_reaches {v w : Fin 8 → ℤ} (h : Physics.Particles.OneWalkerPerChi.Reaches v w) :
    Physics.Particles.OneWalkerPerChi.Reaches (Turn.step^[15] v) (Turn.step^[15] w) := by
  rw [cox15_step_eq_neg, cox15_step_eq_neg]
  exact Physics.Particles.OneWalkerPerChi.reaches_neg h

/-- One walker per root-with-opposite `{e, Turn.step^[15] e}` inside `OneWalkerPerChi.Matter`. -/
def OneWalker (S : Set (Fin 8 → ℤ)) : Prop :=
  S ⊆ Physics.Particles.OneWalkerPerChi.Matter ∧
  ∀ e ∈ Physics.Particles.OneWalkerPerChi.Matter,
    (e ∈ S ∨ Turn.step^[15] e ∈ S) ∧ ¬ (e ∈ S ∧ Turn.step^[15] e ∈ S)

/-- Closure under reflections in the 52 gauge roots (`D5 ⊕ A3`). -/
def GaugeClosed (S : Set (Fin 8 → ℤ)) : Prop :=
  ∀ r ∈ Physics.Particles.OneWalkerPerChi.Gauge, ∀ v ∈ S, Sixteen.refR r v ∈ S

theorem oneWalker_iff (S : Set (Fin 8 → ℤ)) :
    OneWalker S ↔
      S ⊆ Physics.Particles.OneWalkerPerChi.Matter ∧
        ∀ e ∈ Physics.Particles.OneWalkerPerChi.Matter, (e ∈ S ∨ -e ∈ S) ∧ ¬ (e ∈ S ∧ -e ∈ S) := by
  simp only [OneWalker, cox15_step_eq_neg]

theorem Mplus_oneWalker_gaugeClosed :
    OneWalker Physics.Particles.OneWalkerPerChi.Mplus ∧ GaugeClosed Physics.Particles.OneWalkerPerChi.Mplus := by
  refine ⟨⟨?_, fun e he => ⟨?_, ?_⟩⟩, Physics.Particles.OneWalkerPerChi.gauge_reflections_keep_the_classes.1⟩
  · rw [Physics.Particles.OneWalkerPerChi.matter_roots_two_classes.1]
    exact Set.subset_union_left
  · rw [cox15_step_eq_neg]
    rw [Physics.Particles.OneWalkerPerChi.matter_roots_two_classes.1, Set.mem_union,
      Physics.Particles.OneWalkerPerChi.mem_Mminus] at he
    exact he
  · rintro ⟨h1, h2⟩
    rw [cox15_step_eq_neg, ← Physics.Particles.OneWalkerPerChi.mem_Mminus] at h2
    exact Set.disjoint_left.1 Physics.Particles.OneWalkerPerChi.matter_roots_two_classes.2.1 h1 h2

theorem Mminus_oneWalker_gaugeClosed :
    OneWalker Physics.Particles.OneWalkerPerChi.Mminus ∧ GaugeClosed Physics.Particles.OneWalkerPerChi.Mminus := by
  refine ⟨⟨?_, fun e he => ⟨?_, ?_⟩⟩, Physics.Particles.OneWalkerPerChi.gauge_reflections_keep_the_classes.2.1⟩
  · rw [Physics.Particles.OneWalkerPerChi.matter_roots_two_classes.1]
    exact Set.subset_union_right
  · rw [cox15_step_eq_neg]
    simp only [Physics.Particles.OneWalkerPerChi.mem_Mminus, neg_neg]
    rw [Physics.Particles.OneWalkerPerChi.matter_roots_two_classes.1, Set.mem_union,
      Physics.Particles.OneWalkerPerChi.mem_Mminus] at he
    exact he.symm
  · rintro ⟨h1, h2⟩
    rw [cox15_step_eq_neg, Physics.Particles.OneWalkerPerChi.mem_Mminus, neg_neg] at h2
    exact Set.disjoint_left.1 Physics.Particles.OneWalkerPerChi.matter_roots_two_classes.2.1 h2 h1

/-- **Exactly two chiral solutions**: a subset `S` of `Matter` holds one walker per root-with-opposite
`{e, Turn.step^[15] e}` and is closed under `Gauge` reflections iff `S = Mplus` or `S = Mminus`. -/
theorem oneWalker_gaugeClosed_iff (S : Set (Fin 8 → ℤ)) :
    (OneWalker S ∧ GaugeClosed S) ↔
      (S = Physics.Particles.OneWalkerPerChi.Mplus ∨ S = Physics.Particles.OneWalkerPerChi.Mminus) := by
  constructor
  · rintro ⟨⟨hsub, hone⟩, hcl⟩
    simp only [cox15_step_eq_neg] at hone
    exact Physics.Particles.OneWalkerPerChi.one_of_each_pair_and_gauge_closed S hsub hone hcl
  · rintro (rfl | rfl)
    · exact Mplus_oneWalker_gaugeClosed
    · exact Mminus_oneWalker_gaugeClosed

/-- A one-walker set contains no opposite pair `{e, step^[15] e}` (`e1 + e2 ≠ 0`). -/
theorem oneWalker_no_opposite {S : Set (Fin 8 → ℤ)} (hS : OneWalker S) :
    (∀ e ∈ S, Turn.step^[15] e ∉ S) ∧ (∀ e1 ∈ S, ∀ e2 ∈ S, e1 + e2 ≠ 0) := by
  refine ⟨fun e he hneg => (hS.2 e (hS.1 he)).2 ⟨he, hneg⟩, fun e1 h1 e2 h2 hsum => ?_⟩
  have he2 : e2 = Turn.step^[15] e1 := by
    rw [cox15_step_eq_neg]
    ext i
    have hi := congrFun hsum i
    simp only [Pi.add_apply, Pi.zero_apply, Pi.neg_apply] at hi ⊢
    omega
  rw [he2] at h2
  exact (hS.2 e1 (hS.1 h1)).2 ⟨h1, h2⟩

/-- Any gauge-closed one-walker set either contains `Sixteen.Up` and excludes `Sixteen.Down`,
or contains `Sixteen.Down` and excludes `Sixteen.Up`. -/
theorem chiral_sector_split {S : Set (Fin 8 → ℤ)} (hS : OneWalker S ∧ GaugeClosed S) :
    (S = Physics.Particles.OneWalkerPerChi.Mplus ∧ Sixteen.Up ⊆ S ∧ Disjoint S Sixteen.Down) ∨
    (S = Physics.Particles.OneWalkerPerChi.Mminus ∧ Sixteen.Down ⊆ S ∧ Disjoint S Sixteen.Up) := by
  rcases (oneWalker_gaugeClosed_iff S).1 hS with rfl | rfl
  · left
    refine ⟨rfl, up_subset_Mplus, ?_⟩
    rw [Set.disjoint_left]
    intro v hv hd
    exact Set.disjoint_left.1 Physics.Particles.OneWalkerPerChi.matter_roots_two_classes.2.1 hv
      (down_subset_Mminus hd)
  · right
    refine ⟨rfl, down_subset_Mminus, ?_⟩
    rw [Set.disjoint_left]
    intro v hv hu
    exact Set.disjoint_left.1 Physics.Particles.OneWalkerPerChi.matter_roots_two_classes.2.1
      (up_subset_Mplus hu) hv

/-! ## §6 Combined `HL-42.0` (`CRY-015`) theorem -/

/-- **Combined `HL-42.0` (`CRY-015`) clean-crystal statement.**
1. `Turn.Mt ^ 15 = -1` (and `Mt ^ 30 = 1`, `MtRev ^ 15 = -1`, bipartite `coxeter ^ 15 = -1`), so
   `Turn.step^[15] v = -v` for all `v : Fin 8 → ℤ`, preserving `IsRoot E8`, `Storey n`, and `pair`.
2. `Turn.step^[15]` swaps `Sixteen.Up ↔ Sixteen.Down` and `Mplus ↔ Mminus` bijectively, keeps
   `Matter`, `Gauge`, and `P4`, and flips `P5`.
3. `Turn.step^[15]` negates every SM charge (`H3q`, `H8q`, `pair5 H3`, `pair5 H8`, `T3s`, `Ys`,
   `Qs`, `BL`, `q3`, and `rootCharge w` on `Sixteen.Up` for traceless `w`).
4. Every odd charge `qx w` sums to `0` over all 240 E8 roots and over all 128 matter roots.
5. `Turn.step^[15]` commutes with every `Gauge` reflection, and the one-walker-per-`{e, step^[15] e}`
   plus `Gauge`-closure condition characterizes `{Mplus, Mminus}`, excluding opposite pairs and
   separating `Sixteen.Up` from `Sixteen.Down`. -/
theorem one_walker_negates_charges :
    -- (1) Coxeter 15th power = -1
    (Turn.Mt ^ 15 = -1 ∧ Turn.Mt ^ 30 = 1 ∧ Turn.MtRev ^ 15 = -1 ∧
      Physics.E8.RootsAsPieces.coxeter E8 Physics.E8.RootsAsPieces.colA8 Physics.E8.RootsAsPieces.colB8 ^ 15 = -1 ∧
      (∀ v : Fin 8 → ℤ, Turn.step^[15] v = -v) ∧
      (∀ u v : Fin 8 → ℤ, Roof.pair (Turn.step^[15] u) (Turn.step^[15] v) = Roof.pair u v)) ∧
    -- (2) Swaps Up ↔ Down and Mplus ↔ Mminus, keeps P4, flips P5
    (Set.BijOn (Turn.step^[15]) Sixteen.Up Sixteen.Down ∧
      Set.BijOn (Turn.step^[15]) Sixteen.Down Sixteen.Up ∧
      Set.BijOn (Turn.step^[15]) Physics.Particles.OneWalkerPerChi.Mplus Physics.Particles.OneWalkerPerChi.Mminus ∧
      Set.BijOn (Turn.step^[15]) Physics.Particles.OneWalkerPerChi.Mminus Physics.Particles.OneWalkerPerChi.Mplus ∧
      (∀ v : Fin 8 → ℤ, HandAndMirror.P4 (Turn.step^[15] v) = HandAndMirror.P4 v ∧
        HandAndMirror.P5 (Turn.step^[15] v) = -HandAndMirror.P5 v)) ∧
    -- (3) Negates all SM charges
    ((∀ v : Fin 8 → ℤ,
        Physics.Matter.MassKeepsCharge.qx Physics.Matter.MassKeepsCharge.H3q (Turn.step^[15] v) =
          -Physics.Matter.MassKeepsCharge.qx Physics.Matter.MassKeepsCharge.H3q v ∧
        Physics.Matter.MassKeepsCharge.qx Physics.Matter.MassKeepsCharge.H8q (Turn.step^[15] v) =
          -Physics.Matter.MassKeepsCharge.qx Physics.Matter.MassKeepsCharge.H8q v ∧
        Physics.Matter.MassKeepsCharge.qx Hub.T3s (Turn.step^[15] v) = -Physics.Matter.MassKeepsCharge.qx Hub.T3s v ∧
        Physics.Matter.MassKeepsCharge.qx Hub.Ys (Turn.step^[15] v) = -Physics.Matter.MassKeepsCharge.qx Hub.Ys v ∧
        Physics.Matter.MassKeepsCharge.qx Hub.Qs (Turn.step^[15] v) = -Physics.Matter.MassKeepsCharge.qx Hub.Qs v ∧
        Physics.Matter.MassKeepsCharge.qx Physics.Matter.MassKeepsCharge.BL (Turn.step^[15] v) =
          -Physics.Matter.MassKeepsCharge.qx Physics.Matter.MassKeepsCharge.BL v ∧
        Sixteen.q3 (Turn.step^[15] v) = -Sixteen.q3 v) ∧
      (∀ w : Fin 5 → ℚ, ∑ a, w a = 0 → ∀ v ∈ Sixteen.Up,
        Physics.Particles.ChargesForcedOnTheSixteen.rootCharge w (Turn.step^[15] v) =
          -Physics.Particles.ChargesForcedOnTheSixteen.rootCharge w v)) ∧
    -- (4) Zero-sum obstruction on 240 roots and 128 matter roots
    (∀ w : Fin 5 → ℚ,
      (ThreeAndFamilies.rl.map (Physics.Matter.MassKeepsCharge.qx w)).sum = 0 ∧
      (matterL.map (Physics.Matter.MassKeepsCharge.qx w)).sum = 0) ∧
    -- (5) Gauge equivariance and one-walker chirality
    ((∀ r v : Fin 8 → ℤ, Sixteen.refR r (Turn.step^[15] v) = Turn.step^[15] (Sixteen.refR r v)) ∧
      (∀ r : Fin 8 → ℤ, Turn.step^[15] r ∈ Physics.Particles.OneWalkerPerChi.Gauge ↔ r ∈ Physics.Particles.OneWalkerPerChi.Gauge) ∧
      (∀ S : Set (Fin 8 → ℤ),
        (OneWalker S ∧ GaugeClosed S) ↔
          (S = Physics.Particles.OneWalkerPerChi.Mplus ∨ S = Physics.Particles.OneWalkerPerChi.Mminus)) ∧
      (∀ S : Set (Fin 8 → ℤ), (OneWalker S ∧ GaugeClosed S) →
        (∀ e ∈ S, Turn.step^[15] e ∉ S) ∧
        ((S = Physics.Particles.OneWalkerPerChi.Mplus ∧ Sixteen.Up ⊆ S ∧ Disjoint S Sixteen.Down) ∨
         (S = Physics.Particles.OneWalkerPerChi.Mminus ∧ Sixteen.Down ⊆ S ∧ Disjoint S Sixteen.Up)))) :=
  ⟨⟨mt_pow_fifteen, mt_pow_thirty, Turn.rev_matrix.2.2.1, Roof.coxeter_fifteen,
      cox15_step_eq_neg, cox15_preserves_pair⟩,
   ⟨cox15_bijOn_up_down, cox15_bijOn_down_up, cox15_bijOn_Mplus_Mminus,
      cox15_bijOn_Mminus_Mplus, cox15_P4_P5⟩,
   ⟨fun v => ⟨cox15_qx_neg _ v, cox15_qx_neg _ v, cox15_qx_neg _ v, cox15_qx_neg _ v,
        cox15_qx_neg _ v, cox15_qx_neg _ v, cox15_q3_neg v⟩,
    fun w hsum _ hv => cox15_negates_rootCharge w hsum hv⟩,
   sm_charges_zero_sum,
   ⟨cox15_commutes_refR, fun _ => cox15_preserves_gauge, oneWalker_gaugeClosed_iff,
      fun _ hS => ⟨(oneWalker_no_opposite hS.1).1, chiral_sector_split hS⟩⟩⟩

#print axioms one_walker_negates_charges

end Physics.Tick.OneWalkerNegatesCharges
