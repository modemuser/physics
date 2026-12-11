import Mathlib
import Physics.Particles.Sixteen
import Physics.Particles.GaugeAnomaliesAndChirality
import Physics.Particles.ChargesForcedOnTheSixteen

/-!
# Charges from anomalies on the sixteen

**Records:** CRY-808
**Shows:**
- `mem_copy1_iff_mem_Up`, `copy1_plusSet_perm`: exact bijection between `EdgeAxes.copy1` (`GaugeAnomaliesAndChirality.copyAt 0`), `Sixteen.Up`, and `Sixteen.evens`.
- `gauge_weights_on_up`: on every root `v ∈ Sixteen.Up`, `qT3L`, `qY`, `pairQ hQ`, `qT3c`, `qH8c`, and `qWc2` from `GaugeAnomaliesAndChirality` agree with the `plusSet` slot sums of `Hub.T3s`, `Hub.Ys`, `Hub.Qs`, `Sixteen.H3 / 2`, `Sixteen.H8`, and `(3 * ch H3 ^ 2 + ch H8 ^ 2) / 12`.
- `rootCharge_linear_on_up`: on every root `v ∈ Sixteen.Up`, `rootCharge w v = Hub.chargeOf w v + (w 3 + w 4) * (v 4 : ℚ)`.
- `anomaly_sums_formulas`: exact closed polynomials for all seven anomaly traces on `copy1` (`Sixteen.Up`) for an arbitrary `w : Fin 5 → ℚ`.
- `fifth_power_formula_traceless`: when `∑ a, w a = 0`, the fifth-power sum on `copy1` is `-60 * w 0 * w 1 * w 2 * w 3 * w 4`; for `Hub.Ys` it equals `5 / 9 ≠ 0`.
**Does not show:**
- That `hsymm` or weak blindness follows from linear/cubic/mixed gauge anomalies on `Sixteen.Up` (false: proved impossible by `anomaly_plane_all_vanish` and `w_mix` counterexample).
- Non-linear charge assignments on the 6 SM multiplets not coming from a linear form on `Fin 5 → ℚ`.
- Colour blindness: `Hub.chargeOf w (Roof.node 0) = 0` and `Hub.chargeOf w (Roof.node 2) = 0`.
- Vanishing of at least one gauge anomaly sum over `Sixteen.Up` (`copy1`): linear `∑ rootCharge w`, cubic `∑ (rootCharge w)^3`, weak-mixed `∑ (qT3L)^2 * rootCharge w`, or colour-mixed `∑ qWc2 * rootCharge w`, `∑ (qT3c)^2 * rootCharge w`, `∑ (qH8c)^2 * rootCharge w`.
**Rests on:** none (mathematics only)
-/

namespace Physics.Particles.ChargesFromAnomalies

open BigOperators
open Physics.E8.Storeys
open Physics.SpaceTime Physics.Tick Physics.Billiard Physics.E8 Physics.Particles Physics.Stack
open Physics.E8.Ground
open Physics.E8.Roof (node)
open Physics.Particles.EdgeAxes
open Physics.Particles.GaugeAnomaliesAndChirality
open Physics.Particles.ChargesForcedOnTheSixteen

/-! ## 1. Exact bridge between `Sixteen.Up`, `EdgeAxes.copy1`, and `Sixteen.evens` -/

theorem copy1_eq_copyAt0 : copy1 = copyAt 0 := rfl

theorem mem_copy1_iff_mem_Up (v : Fin 8 → ℤ) : v ∈ copy1 ↔ v ∈ Sixteen.Up := by
  rw [copy1, copyRoots, List.mem_filter, decide_eq_true_eq, ← cert8.mem_rootList, Sixteen.mem_Up]

theorem copy1_nodup : copy1.Nodup := by
  unfold copy1 copyRoots
  exact (cert8.nodup_rootList).filter _

theorem copy1_plusSet_perm : (copy1.map Sixteen.plusSet).Perm evensList := by
  have hnd1 : (copy1.map Sixteen.plusSet).Nodup := by
    refine List.Nodup.map_on ?_ copy1_nodup
    intro x hx y hy hxy
    exact Sixteen.plusSet_inj_up ((mem_copy1_iff_mem_Up x).1 hx) ((mem_copy1_iff_mem_Up y).1 hy) hxy
  refine (List.perm_ext_iff_of_nodup hnd1 evensList_nodup).2 ?_
  intro s
  simp only [List.mem_map, mem_copy1_iff_mem_Up, mem_evensList_iff]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact (Sixteen.up_even_charge hv).2.1
  · intro hs
    obtain ⟨v, hv, hps⟩ := Sixteen.up_surj s hs
    exact ⟨v, hv, hps⟩

theorem sum_copy1_plusSet (f : Finset (Fin 5) → ℚ) :
    (copy1.map (fun v => f (Sixteen.plusSet v))).sum = (evensList.map f).sum := by
  have hmap : copy1.map (fun v => f (Sixteen.plusSet v)) =
      (copy1.map Sixteen.plusSet).map f := by
    simp [List.map_map, Function.comp_def]
  rw [hmap]
  exact (copy1_plusSet_perm.map f).sum_eq

/-! ## 2. Exact match of `GaugeAnomaliesAndChirality` weights on `Sixteen.Up` -/

private theorem int_weights_on_copy1 :
    ∀ v ∈ copy1,
      twoT3 v = Sixteen.ch Sixteen.T2 (Sixteen.plusSet v) ∧
      sixY v = Sixteen.ch Sixteen.Y6 (Sixteen.plusSet v) ∧
      threeQ v = Sixteen.ch Sixteen.Q3 (Sixteen.plusSet v) ∧
      c1 v = Sixteen.ch Sixteen.H3 (Sixteen.plusSet v) ∧
      h8cZ v = Sixteen.ch Sixteen.H8 (Sixteen.plusSet v) ∧
      4 * c2Col v = 3 * (Sixteen.ch Sixteen.H3 (Sixteen.plusSet v)) ^ 2 +
        (Sixteen.ch Sixteen.H8 (Sixteen.plusSet v)) ^ 2 := by
  decide +kernel

theorem gauge_weights_on_up {v : Fin 8 → ℤ} (hv : v ∈ Sixteen.Up) :
    qT3L v = chQ Hub.T3s (Sixteen.plusSet v) ∧
    qY v = chQ Hub.Ys (Sixteen.plusSet v) ∧
    pairQ hQ (intToRat8 v) = chQ Hub.Qs (Sixteen.plusSet v) ∧
    qT3c v = (Sixteen.ch Sixteen.H3 (Sixteen.plusSet v) : ℚ) / 2 ∧
    qH8c v = (Sixteen.ch Sixteen.H8 (Sixteen.plusSet v) : ℚ) ∧
    qWc2 v = (3 * ((Sixteen.ch Sixteen.H3 (Sixteen.plusSet v) : ℚ)) ^ 2 +
      ((Sixteen.ch Sixteen.H8 (Sixteen.plusSet v) : ℚ)) ^ 2) / 12 := by
  obtain ⟨ht, hy, hq, hc1, hh8, hwc⟩ := int_weights_on_copy1 v ((mem_copy1_iff_mem_Up v).2 hv)
  have pq := pairQ_charges_eq v
  have hT3s : chQ Hub.T3s (Sixteen.plusSet v) = (Sixteen.ch Sixteen.T2 (Sixteen.plusSet v) : ℚ) / 2 := by
    unfold chQ Sixteen.ch
    rw [eq_div_iff (by norm_num), Finset.sum_mul]
    push_cast
    refine Finset.sum_congr rfl fun a _ => ?_
    have := (Hub.whole_forms a).2.1
    rw [mul_comm, this]
    rfl
  have hYs : chQ Hub.Ys (Sixteen.plusSet v) = (Sixteen.ch Sixteen.Y6 (Sixteen.plusSet v) : ℚ) / 6 := by
    unfold chQ Sixteen.ch
    rw [eq_div_iff (by norm_num), Finset.sum_mul]
    push_cast
    refine Finset.sum_congr rfl fun a _ => ?_
    have := (Hub.whole_forms a).1
    rw [mul_comm, this]
    rfl
  have hQs : chQ Hub.Qs (Sixteen.plusSet v) = (Sixteen.ch Sixteen.Q3 (Sixteen.plusSet v) : ℚ) / 3 := by
    unfold chQ Sixteen.ch
    rw [eq_div_iff (by norm_num), Finset.sum_mul]
    push_cast
    refine Finset.sum_congr rfl fun a _ => ?_
    have := (Hub.whole_forms a).2.2.1
    rw [mul_comm, this]
    rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold qT3L; rw [pq.1, ht, hT3s]
  · unfold qY; rw [pq.2.2.2.1, hy, hYs]
  · rw [pq.2.2.2.2.1, hq, hQs]
  · unfold qT3c; rw [pq.2.2.2.2.2.2.1, hc1]
  · unfold qH8c; rw [pq.2.2.2.2.2.2.2, hh8]
  · unfold qWc2
    have hwcQ : (4 : ℚ) * (c2Col v : ℚ) =
        3 * ((Sixteen.ch Sixteen.H3 (Sixteen.plusSet v) : ℚ)) ^ 2 +
        ((Sixteen.ch Sixteen.H8 (Sixteen.plusSet v) : ℚ)) ^ 2 := by
      exact_mod_cast hwc
    linarith

/-! ## 3. Linearity of `rootCharge w` on `Sixteen.Up` -/

/-- On `Sixteen.Up` (`v 5 = 1`), `rootCharge w v` is strictly linear in `v` (even when `∑ w ≠ 0`):
`rootCharge w v = Hub.chargeOf w v + (w 3 + w 4) * (v 4 : ℚ)`. -/
theorem rootCharge_linear_on_up (w : Fin 5 → ℚ) {v : Fin 8 → ℤ} (hv : v ∈ Sixteen.Up) :
    rootCharge w v = Hub.chargeOf w v + (w 3 + w 4) * (v 4 : ℚ) := by
  obtain ⟨hsg, _, _⟩ := Sixteen.up_even_charge hv
  have hv5 : v 5 = 1 := (Sixteen.mem_Up.1 hv).2.1
  have hind : ∀ i : Fin 5, (if i ∈ Sixteen.plusSet v then w i else 0) =
      w i * (1 + (Sixteen.sg v i : ℚ)) / 2 := by
    intro i
    simp only [Sixteen.plusSet, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hsg i with hi | hi <;> (simp [hi]; try ring)
  have hsum_ite : rootCharge w v = ∑ i : Fin 5, w i * (1 + (Sixteen.sg v i : ℚ)) / 2 := by
    have h := Finset.sum_ite_mem (Finset.univ : Finset (Fin 5)) (Sixteen.plusSet v) w
    simp only [Finset.univ_inter] at h
    unfold rootCharge chQ
    rw [← h]
    exact Finset.sum_congr rfl fun i _ => hind i
  rw [hsum_ite, Hub.chargeOf_expand]
  simp only [Fin.sum_univ_five, Sixteen.sg, hv5]
  push_cast
  ring

/-! ## 4. Exact closed-form anomaly sums over `Sixteen.Up` (`copy1`) -/

/-- Helper: express `∑ a, w a` in terms of explicit coordinates `w 0 .. w 4`. -/
private lemma sum_w_five (w : Fin 5 → ℚ) :
    ∑ a : Fin 5, w a = w 0 + w 1 + w 2 + w 3 + w 4 :=
  Fin.sum_univ_five w

private lemma sum_w_sq_five (w : Fin 5 → ℚ) :
    ∑ a : Fin 5, w a ^ 2 = w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2 + w 4 ^ 2 :=
  Fin.sum_univ_five (fun a => w a ^ 2)

private lemma chQ_expand (w : Fin 5 → ℚ) (s : Finset (Fin 5)) :
    chQ w s = (if 0 ∈ s then w 0 else 0) + (if 1 ∈ s then w 1 else 0) +
      (if 2 ∈ s then w 2 else 0) + (if 3 ∈ s then w 3 else 0) + (if 4 ∈ s then w 4 else 0) := by
  have h := Finset.sum_ite_mem (Finset.univ : Finset (Fin 5)) s w
  simp only [Finset.univ_inter] at h
  unfold chQ
  rw [← h, Fin.sum_univ_five]

/-- Exact closed forms for all seven anomaly traces on `copy1` (`Sixteen.Up`), for any
`w : Fin 5 → ℚ` (with NO `hsum` and NO `hsymm` assumed). -/
theorem anomaly_sums_formulas (w : Fin 5 → ℚ) :
    (copy1.map (rootCharge w)).sum = 8 * (∑ a, w a) ∧
    (copy1.map (fun v => rootCharge w v ^ 3)).sum =
      2 * (∑ a, w a) * (3 * ∑ a, w a ^ 2 + (∑ a, w a) ^ 2) ∧
    (copy1.map (fun v => qT3L v ^ 2 * rootCharge w v)).sum = ∑ a, w a ∧
    (copy1.map (fun v => qT3L v * rootCharge w v ^ 2)).sum = 2 * (w 3 - w 4) * (∑ a, w a) ∧
    (copy1.map (fun v => qWc2 v * rootCharge w v)).sum = 2 * (∑ a, w a) ∧
    (copy1.map (fun v => qT3c v ^ 2 * rootCharge w v)).sum = ∑ a, w a ∧
    (copy1.map (fun v => qH8c v ^ 2 * rootCharge w v)).sum = 12 * (∑ a, w a) := by
  have hmap_eq : ∀ (g : Finset (Fin 5) → ℚ) (h : (Fin 8 → ℤ) → ℚ),
      (∀ v ∈ copy1, h v = g (Sixteen.plusSet v)) →
      (copy1.map h).sum = (evensList.map g).sum := by
    intro g h hfg
    rw [← sum_copy1_plusSet g]
    congr 1
    exact List.map_congr_left hfg
  have hlin : (copy1.map (rootCharge w)).sum = 8 * (∑ a, w a) := by
    rw [hmap_eq (chQ w) (rootCharge w) (fun _ _ => rfl), sum_w_five]
    simp only [evensList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, chQ_expand]
    simp; ring
  have hcub : (copy1.map (fun v => rootCharge w v ^ 3)).sum =
      2 * (∑ a, w a) * (3 * ∑ a, w a ^ 2 + (∑ a, w a) ^ 2) := by
    rw [hmap_eq (fun s => chQ w s ^ 3) (fun v => rootCharge w v ^ 3) (fun _ _ => rfl),
      sum_w_five, sum_w_sq_five]
    simp only [evensList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, chQ_expand]
    simp; ring
  have hw2 : (copy1.map (fun v => qT3L v ^ 2 * rootCharge w v)).sum = ∑ a, w a := by
    rw [hmap_eq (fun s => chQ Hub.T3s s ^ 2 * chQ w s) _
      (fun v hv => by rw [(gauge_weights_on_up ((mem_copy1_iff_mem_Up v).1 hv)).1]; rfl),
      sum_w_five]
    simp only [evensList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, chQ_expand]
    simp [Hub.T3s]; ring
  have hwq : (copy1.map (fun v => qT3L v * rootCharge w v ^ 2)).sum =
      2 * (w 3 - w 4) * (∑ a, w a) := by
    rw [hmap_eq (fun s => chQ Hub.T3s s * chQ w s ^ 2) _
      (fun v hv => by rw [(gauge_weights_on_up ((mem_copy1_iff_mem_Up v).1 hv)).1]; rfl),
      sum_w_five]
    simp only [evensList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, chQ_expand]
    simp [Hub.T3s]; ring
  have hwc2 : (copy1.map (fun v => qWc2 v * rootCharge w v)).sum = 2 * (∑ a, w a) := by
    rw [hmap_eq (fun s => ((3 * ((Sixteen.ch Sixteen.H3 s : ℚ)) ^ 2 +
        ((Sixteen.ch Sixteen.H8 s : ℚ)) ^ 2) / 12) * chQ w s) _
      (fun v hv => by rw [(gauge_weights_on_up ((mem_copy1_iff_mem_Up v).1 hv)).2.2.2.2.2]; rfl),
      sum_w_five]
    simp only [evensList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, chQ_expand,
      Sixteen.ch]
    simp [Sixteen.H3, Sixteen.H8]; ring
  have ht3c : (copy1.map (fun v => qT3c v ^ 2 * rootCharge w v)).sum = ∑ a, w a := by
    rw [hmap_eq (fun s => ((Sixteen.ch Sixteen.H3 s : ℚ) / 2) ^ 2 * chQ w s) _
      (fun v hv => by rw [(gauge_weights_on_up ((mem_copy1_iff_mem_Up v).1 hv)).2.2.2.1]; rfl),
      sum_w_five]
    simp only [evensList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, chQ_expand,
      Sixteen.ch]
    simp [Sixteen.H3]; ring
  have hh8c : (copy1.map (fun v => qH8c v ^ 2 * rootCharge w v)).sum = 12 * (∑ a, w a) := by
    rw [hmap_eq (fun s => ((Sixteen.ch Sixteen.H8 s : ℚ)) ^ 2 * chQ w s) _
      (fun v hv => by rw [(gauge_weights_on_up ((mem_copy1_iff_mem_Up v).1 hv)).2.2.2.2.1]; rfl),
      sum_w_five]
    simp only [evensList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, chQ_expand,
      Sixteen.ch]
    simp [Sixteen.H8]; ring
  exact ⟨hlin, hcub, hw2, hwq, hwc2, ht3c, hh8c⟩

/-- **Any one anomaly sum forces tracelessness (`∑ a, w a = 0`)**: replacing Batch 1's explicit
`hsum` hypothesis. -/
theorem any_anomaly_forces_traceless (w : Fin 5 → ℚ)
    (hanom :
      (copy1.map (rootCharge w)).sum = 0 ∨
      (copy1.map (fun v => rootCharge w v ^ 3)).sum = 0 ∨
      (copy1.map (fun v => qT3L v ^ 2 * rootCharge w v)).sum = 0 ∨
      (copy1.map (fun v => qWc2 v * rootCharge w v)).sum = 0 ∨
      (copy1.map (fun v => qT3c v ^ 2 * rootCharge w v)).sum = 0 ∨
      (copy1.map (fun v => qH8c v ^ 2 * rootCharge w v)).sum = 0) :
    ∑ a, w a = 0 := by
  obtain ⟨h1, h3, hw2, _, hwc2, ht3c, hh8c⟩ := anomaly_sums_formulas w
  rcases hanom with h | h | h | h | h | h
  · rw [h1] at h; linarith
  · rw [h3] at h
    rcases mul_eq_zero.1 h with h2s | hpos
    · linarith
    · have hsq : ∑ a, w a ^ 2 = 0 := by
        have h1pos : 0 ≤ ∑ a : Fin 5, w a ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg (w a)
        have h2pos : 0 ≤ (∑ a : Fin 5, w a) ^ 2 := sq_nonneg _
        linarith
      have hw0 : ∀ a : Fin 5, w a = 0 := by
        intro a
        have ha : w a ^ 2 ≤ ∑ b : Fin 5, w b ^ 2 :=
          Finset.single_le_sum (fun b _ => sq_nonneg (w b)) (Finset.mem_univ a)
        have hsq0 : w a ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
        exact sq_eq_zero_iff.1 hsq0
      simp [hw0]
  · rw [hw2] at h; exact h
  · rw [hwc2] at h; linarith
  · rw [ht3c] at h; exact h
  · rw [hh8c] at h; linarith

/-! ## 5. The 2D `(T3s, Ys)` plane, its obstruction, weak blindness, and `hsymm` -/

/-- **Colour blindness + any anomaly sum gives the 2D `(T3s, Ys)` plane** (without `hsum` or
`hsymm`). -/
theorem colour_blind_anomaly_plane (w : Fin 5 → ℚ)
    (hcol0 : Hub.chargeOf w (node 0) = 0) (hcol2 : Hub.chargeOf w (node 2) = 0)
    (hanom :
      (copy1.map (rootCharge w)).sum = 0 ∨
      (copy1.map (fun v => rootCharge w v ^ 3)).sum = 0 ∨
      (copy1.map (fun v => qT3L v ^ 2 * rootCharge w v)).sum = 0 ∨
      (copy1.map (fun v => qWc2 v * rootCharge w v)).sum = 0 ∨
      (copy1.map (fun v => qT3c v ^ 2 * rootCharge w v)).sum = 0 ∨
      (copy1.map (fun v => qH8c v ^ 2 * rootCharge w v)).sum = 0) :
    ∑ a, w a = 0 ∧
      ∀ a : Fin 5, w a = (w 3 - w 4) * Hub.T3s a + (w 3 + w 4) * Hub.Ys a :=
  let hsum := any_anomaly_forces_traceless w hanom
  ⟨hsum, blind_decomp w hsum hcol0 hcol2⟩

/-- **2D Obstruction (why anomaly cancellation does NOT do `hsymm`'s work):**
EVERY vector `w = α • Hub.T3s + β • Hub.Ys` in the 2D plane satisfies colour blindness AND all
seven linear, quadratic-mixed, and cubic anomaly sums on `Sixteen.Up` (`copy1`). -/
theorem anomaly_plane_all_vanish (α β : ℚ) :
    let w : Fin 5 → ℚ := fun a => α * Hub.T3s a + β * Hub.Ys a
    ∑ a, w a = 0 ∧
    Hub.chargeOf w (node 0) = 0 ∧ Hub.chargeOf w (node 2) = 0 ∧
    (copy1.map (rootCharge w)).sum = 0 ∧
    (copy1.map (fun v => rootCharge w v ^ 3)).sum = 0 ∧
    (copy1.map (fun v => qT3L v ^ 2 * rootCharge w v)).sum = 0 ∧
    (copy1.map (fun v => qT3L v * rootCharge w v ^ 2)).sum = 0 ∧
    (copy1.map (fun v => qWc2 v * rootCharge w v)).sum = 0 ∧
    (copy1.map (fun v => qT3c v ^ 2 * rootCharge w v)).sum = 0 ∧
    (copy1.map (fun v => qH8c v ^ 2 * rootCharge w v)).sum = 0 := by
  intro w
  have hsum : ∑ a, w a = 0 := by
    simp [w, Fin.sum_univ_five, Hub.T3s, Hub.Ys]; ring
  obtain ⟨c0, c2, _, _⟩ := Hub.charge_node w
  have hcol0 : Hub.chargeOf w (node 0) = 0 := by rw [c0]; simp [w, Hub.T3s, Hub.Ys]
  have hcol2 : Hub.chargeOf w (node 2) = 0 := by rw [c2]; simp [w, Hub.T3s, Hub.Ys]
  obtain ⟨h1, h3, hw2, hwq, hwc2, ht3c, hh8c⟩ := anomaly_sums_formulas w
  refine ⟨hsum, hcol0, hcol2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h1, hsum, mul_zero]
  · rw [h3, hsum, mul_zero, zero_mul]
  · rw [hw2, hsum]
  · rw [hwq, hsum, mul_zero]
  · rw [hwc2, hsum, mul_zero]
  · rw [ht3c, hsum]
  · rw [hh8c, hsum, mul_zero]

/-- Explicit counterexample in the 2D plane: `wMix = Hub.T3s + 3 • Hub.Ys = ![-1, -1, -1, 2, 1]`
satisfies colour blindness, ALL seven anomaly sums on `Sixteen.Up` (`copy1`), and `wMix 0 ≠ 0`,
yet is neither a multiple of `Hub.Ys` nor of `Hub.Qs`. -/
def wMix : Fin 5 → ℚ := ![-1, -1, -1, 2, 1]

theorem wMix_counterexample :
    wMix = (fun a => Hub.T3s a + 3 * Hub.Ys a) ∧
    Hub.chargeOf wMix (node 0) = 0 ∧ Hub.chargeOf wMix (node 2) = 0 ∧
    wMix 0 ≠ 0 ∧
    (copy1.map (rootCharge wMix)).sum = 0 ∧
    (copy1.map (fun v => rootCharge wMix v ^ 3)).sum = 0 ∧
    (copy1.map (fun v => qT3L v ^ 2 * rootCharge wMix v)).sum = 0 ∧
    (copy1.map (fun v => qT3L v * rootCharge wMix v ^ 2)).sum = 0 ∧
    (copy1.map (fun v => qWc2 v * rootCharge wMix v)).sum = 0 ∧
    (copy1.map (fun v => qT3c v ^ 2 * rootCharge wMix v)).sum = 0 ∧
    (copy1.map (fun v => qH8c v ^ 2 * rootCharge wMix v)).sum = 0 ∧
    (¬ ∃ c : ℚ, ∀ a, wMix a = c * Hub.Ys a) ∧
    (¬ ∃ c : ℚ, ∀ a, wMix a = c * Hub.Qs a) := by
  have hdef : wMix = (fun a => Hub.T3s a + 3 * Hub.Ys a) := by
    funext a; fin_cases a <;> simp [wMix, Hub.T3s, Hub.Ys] <;> norm_num
  have hp := anomaly_plane_all_vanish 1 3
  simp only [one_mul] at hp
  rw [← hdef] at hp
  refine ⟨hdef, hp.2.1, hp.2.2.1, by simp [wMix],
    hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1,
    hp.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2, ?_, ?_⟩
  · rintro ⟨c, hc⟩
    have h3 := hc 3
    have h4 := hc 4
    simp [wMix, Hub.Ys] at h3 h4
    linarith
  · rintro ⟨c, hc⟩
    have h4 := hc 4
    simp [wMix, Hub.Qs] at h4

/-- **Weak blindness IS what selects hypercharge `Hub.Ys`:** adding `Hub.chargeOf w (node 1) = 0`
to colour blindness and any one anomaly sum (NO `hsum` and NO `hsymm`) forces `w` to be a scalar
multiple of `Hub.Ys`. -/
theorem hyper_from_anomalies_and_weak_blindness (w : Fin 5 → ℚ)
    (hcol0 : Hub.chargeOf w (node 0) = 0) (hcol2 : Hub.chargeOf w (node 2) = 0)
    (hweak : Hub.chargeOf w (node 1) = 0)
    (hanom :
      (copy1.map (rootCharge w)).sum = 0 ∨
      (copy1.map (fun v => rootCharge w v ^ 3)).sum = 0 ∨
      (copy1.map (fun v => qT3L v ^ 2 * rootCharge w v)).sum = 0 ∨
      (copy1.map (fun v => qWc2 v * rootCharge w v)).sum = 0 ∨
      (copy1.map (fun v => qT3c v ^ 2 * rootCharge w v)).sum = 0 ∨
      (copy1.map (fun v => qH8c v ^ 2 * rootCharge w v)).sum = 0) :
    (∀ a : Fin 5, w a = (2 * w 3) * Hub.Ys a) ∧
    (∀ v ∈ Sixteen.Up, rootCharge w v = (2 * w 3) * qY v) := by
  have hsum := any_anomaly_forces_traceless w hanom
  have hY := hyper_from_blindness w hsum hcol0 hcol2 hweak
  obtain ⟨_, _, _, c1⟩ := Hub.charge_node w
  rw [c1] at hweak
  have hw4 : w 4 = w 3 := by linarith
  have hw_eq : ∀ a : Fin 5, w a = (2 * w 3) * Hub.Ys a := by
    intro a; rw [hY a, hw4]; ring
  refine ⟨hw_eq, fun v hv => ?_⟩
  rw [(gauge_weights_on_up hv).2.1]
  unfold rootCharge chQ
  calc ∑ a ∈ Sixteen.plusSet v, w a
      = ∑ a ∈ Sixteen.plusSet v, (2 * w 3) * Hub.Ys a :=
          Finset.sum_congr rfl fun a _ => hw_eq a
    _ = (2 * w 3) * ∑ a ∈ Sixteen.plusSet v, Hub.Ys a := by rw [← Finset.mul_sum]

/-- **Fifth-power contrast with `hsymm`:** when `∑ a, w a = 0`, the fifth-power sum over
`Sixteen.Up` (`copy1`) is `-60 * w 0 * w 1 * w 2 * w 3 * w 4`. Thus `Hub.Ys` violates the
fifth-power condition (`5 / 9 ≠ 0`), whereas Batch 1's `hsymm` forces `∑^5 = 0` and hence
selects `Hub.Qs` (`w 4 = 0`) rather than `Hub.Ys`. -/
theorem fifth_power_formula_traceless (w : Fin 5 → ℚ) (hsum : ∑ a, w a = 0) :
    (copy1.map (fun v => rootCharge w v ^ 5)).sum = -60 * w 0 * w 1 * w 2 * w 3 * w 4 := by
  unfold rootCharge
  rw [sum_copy1_plusSet (fun s => chQ w s ^ 5)]
  simp only [Fin.sum_univ_five] at hsum
  have hw4 : w 4 = -(w 0 + w 1 + w 2 + w 3) := by linarith
  simp only [evensList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, chQ_expand]
  simp
  rw [hw4]
  ring

theorem hyper_violates_fifth_power :
    (copy1.map (fun v => rootCharge Hub.Ys v ^ 5)).sum = 5 / 9 ∧
    (copy1.map (fun v => rootCharge Hub.Qs v ^ 5)).sum = 0 := by
  have hYsum : ∑ a, Hub.Ys a = 0 := by simp [Fin.sum_univ_five, Hub.Ys]; norm_num
  have hQsum : ∑ a, Hub.Qs a = 0 := by simp [Fin.sum_univ_five, Hub.Qs]; norm_num
  rw [fifth_power_formula_traceless Hub.Ys hYsum, fifth_power_formula_traceless Hub.Qs hQsum]
  simp [Hub.Ys, Hub.Qs]
  norm_num

/-! ## 6. General 8D linear functional: `copy1` (16 states) vs `copy15` (15 states without `ν_R^c`) -/

/-- General linear charge on `Fin 8 → ℤ` with coefficients `c : Fin 8 → ℚ`. -/
def linCharge (c : Fin 8 → ℚ) (v : Fin 8 → ℤ) : ℚ := ∑ i : Fin 8, c i * (v i : ℚ)

private lemma sum_linCharge_list (L : List (Fin 8 → ℤ)) (c : Fin 8 → ℚ) :
    (L.map (linCharge c)).sum = ∑ i : Fin 8, c i * (((L.map (fun v => v i)).sum : ℤ) : ℚ) := by
  induction L with
  | nil => simp
  | cons v vs ih =>
      simp only [List.map_cons, List.sum_cons, ih, linCharge]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      push_cast
      ring

private lemma sum_wc2_linCharge_list (L : List (Fin 8 → ℤ)) (c : Fin 8 → ℚ) :
    (L.map (fun v => qWc2 v * linCharge c v)).sum =
      ∑ i : Fin 8, c i * ((((L.map (fun v => c2Col v * v i)).sum : ℤ) : ℚ) / 3) := by
  induction L with
  | nil => simp
  | cons v vs ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      unfold qWc2 linCharge
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      push_cast
      ring

private theorem copy1_coord_sums :
    (copy1.map (fun v => v 0)).sum = 8 ∧
    (copy1.map (fun v => v 1)).sum = 12 ∧
    (copy1.map (fun v => v 2)).sum = 16 ∧
    (copy1.map (fun v => v 3)).sum = 24 ∧
    (copy1.map (fun v => v 4)).sum = 20 ∧
    (copy1.map (fun v => v 5)).sum = 16 ∧
    (copy1.map (fun v => v 6)).sum = 0 ∧
    (copy1.map (fun v => v 7)).sum = 0 ∧
    (copy1.map (fun v => c2Col v * v 0)).sum = 6 ∧
    (copy1.map (fun v => c2Col v * v 1)).sum = 9 ∧
    (copy1.map (fun v => c2Col v * v 2)).sum = 12 ∧
    (copy1.map (fun v => c2Col v * v 3)).sum = 18 ∧
    (copy1.map (fun v => c2Col v * v 4)).sum = 15 ∧
    (copy1.map (fun v => c2Col v * v 5)).sum = 12 ∧
    (copy1.map (fun v => c2Col v * v 6)).sum = 0 ∧
    (copy1.map (fun v => c2Col v * v 7)).sum = 0 := by
  decide +kernel

private theorem copy15_coord_sums :
    (copy15.map (fun v => v 0)).sum = 8 ∧
    (copy15.map (fun v => v 1)).sum = 12 ∧
    (copy15.map (fun v => v 2)).sum = 16 ∧
    (copy15.map (fun v => v 3)).sum = 24 ∧
    (copy15.map (fun v => v 4)).sum = 20 ∧
    (copy15.map (fun v => v 5)).sum = 15 ∧
    (copy15.map (fun v => v 6)).sum = 0 ∧
    (copy15.map (fun v => v 7)).sum = 0 ∧
    (copy15.map (fun v => c2Col v * v 0)).sum = 6 ∧
    (copy15.map (fun v => c2Col v * v 1)).sum = 9 ∧
    (copy15.map (fun v => c2Col v * v 2)).sum = 12 ∧
    (copy15.map (fun v => c2Col v * v 3)).sum = 18 ∧
    (copy15.map (fun v => c2Col v * v 4)).sum = 15 ∧
    (copy15.map (fun v => c2Col v * v 5)).sum = 12 ∧
    (copy15.map (fun v => c2Col v * v 6)).sum = 0 ∧
    (copy15.map (fun v => c2Col v * v 7)).sum = 0 := by
  decide +kernel

/-- On `copy15` (removing `ν_R^c = Roof.node 5` as in `SixteenVsFifteenAnomalies`), colour
blindness (`c 0 = 0`, `c 2 = 0`, i.e., `linCharge c (node 0) = 0`, `linCharge c (node 2) = 0`)
plus vanishing of the linear and colour-mixed anomaly sums kills the constant `v 5` (`HML`) shift
(`c 5 = 0`), yet STILL leaves the full 2D `(T3, Y)` plane (`3 * c 1 + 6 * c 3 + 5 * c 4 = 0`). -/
theorem fifteen_kills_constant_shift (c : Fin 8 → ℚ)
    (hc0 : linCharge c (node 0) = 0) (hc2 : linCharge c (node 2) = 0)
    (hc6 : c 6 = 0) (hc7 : c 7 = 0)
    (hlin : (copy15.map (linCharge c)).sum = 0)
    (hwc2 : (copy15.map (fun v => qWc2 v * linCharge c v)).sum = 0) :
    c 5 = 0 ∧
    3 * c 1 + 6 * c 3 + 5 * c 4 = 0 ∧
    ∀ v ∈ Sixteen.Up,
      linCharge c v = (c 1 / 2) * (2 * qT3L v) + (c 4 / 6) * (6 * qY v) := by
  have h0 : c 0 = 0 := by simpa [linCharge, node, Pi.single_apply] using hc0
  have h2 : c 2 = 0 := by simpa [linCharge, node, Pi.single_apply] using hc2
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7, w0, w1, w2, w3, w4, w5, w6, w7⟩ := copy15_coord_sums
  rw [sum_linCharge_list, Fin.sum_univ_eight, s0, s1, s2, s3, s4, s5, s6, s7] at hlin
  rw [sum_wc2_linCharge_list, Fin.sum_univ_eight, w0, w1, w2, w3, w4, w5, w6, w7] at hwc2
  push_cast at hlin hwc2
  rw [h0, h2, hc6, hc7] at hlin hwc2
  have hc5 : c 5 = 0 := by linarith
  have hrel : 3 * c 1 + 6 * c 3 + 5 * c 4 = 0 := by linarith
  refine ⟨hc5, hrel, fun v hv => ?_⟩
  obtain ⟨_, hv5, hv6, hv7⟩ := Sixteen.mem_Up.1 hv
  have pq := pairQ_charges_eq v
  have hT : qT3L v = (twoT3 v : ℚ) / 2 := pq.1
  have hY : qY v = (sixY v : ℚ) / 6 := pq.2.2.2.1
  simp only [linCharge, Fin.sum_univ_eight, h0, h2, hc5, hc6, hc7, hv5, hv6, hv7]
  rw [hT, hY]
  simp only [twoT3, sixY]
  push_cast
  have hc3 : c 3 = -(c 1 / 2 + 5 * c 4 / 6) := by linarith
  rw [hc3]
  ring

/-! ## 7. Collecting theorem `charges_from_anomalies` -/

/-- **Charges from anomalies on the sixteen (`CRY-013`, Batch 2, `NEIGHBOUR` resolution).**
On `Sixteen.Up` (`EdgeAxes.copy1 = GaugeAnomaliesAndChirality.copyAt 0`):
1. **What the anomaly sums do (without `hsum` and without `hsymm`):** For any five-slot charge
   `w : Fin 5 → ℚ` that is blind to colour (`Hub.chargeOf w (node 0) = 0`,
   `Hub.chargeOf w (node 2) = 0`), vanishing of ANY ONE of the six gauge anomaly sums over
   `copy1` (`linear`, `cubic`, `weak-mixed`, or `colour-mixed`) forces `∑ a, w a = 0` and
   confines `w` to the 2D `(Hub.T3s, Hub.Ys)` plane.
2. **2D Obstruction (why anomaly cancellation does NOT replace `hsymm`):** Every vector
   `α • Hub.T3s + β • Hub.Ys` in that 2D plane is colour-blind AND annihilates ALL seven linear,
   quadratic-mixed, and cubic anomaly traces on `copy1` (in particular `wMix = ![-1, -1, -1, 2, 1]`
   has `wMix 0 ≠ 0` and vanishes on all anomaly sums yet is neither a multiple of `Hub.Ys` nor of
   `Hub.Qs`).
3. **Weak blindness selects hypercharge `Hub.Ys`:** Adding weak blindness
   (`Hub.chargeOf w (node 1) = 0`) to colour blindness and any one anomaly sum forces
   `w = (2 * w 3) • Hub.Ys` (and `rootCharge w v = (2 * w 3) * qY v` on `Sixteen.Up`).
4. **Contrast with `hsymm` (`Hub.Qs`):** `Hub.Ys` has non-vanishing fifth-power sum `5 / 9 ≠ 0`
   (violating `hsymm`), whereas `hsymm` (`∑^5 = -60 * ∏ w a = 0`) is what isolated `Hub.Qs`
   (`w 4 = 0`) in Batch 1. -/
theorem charges_from_anomalies :
    (∀ w : Fin 5 → ℚ,
      Hub.chargeOf w (node 0) = 0 → Hub.chargeOf w (node 2) = 0 →
      ((copy1.map (rootCharge w)).sum = 0 ∨
       (copy1.map (fun v => rootCharge w v ^ 3)).sum = 0 ∨
       (copy1.map (fun v => qT3L v ^ 2 * rootCharge w v)).sum = 0 ∨
       (copy1.map (fun v => qWc2 v * rootCharge w v)).sum = 0 ∨
       (copy1.map (fun v => qT3c v ^ 2 * rootCharge w v)).sum = 0 ∨
       (copy1.map (fun v => qH8c v ^ 2 * rootCharge w v)).sum = 0) →
      ∑ a, w a = 0 ∧
        ∀ a : Fin 5, w a = (w 3 - w 4) * Hub.T3s a + (w 3 + w 4) * Hub.Ys a) ∧
    (∀ α β : ℚ,
      let w : Fin 5 → ℚ := fun a => α * Hub.T3s a + β * Hub.Ys a
      Hub.chargeOf w (node 0) = 0 ∧ Hub.chargeOf w (node 2) = 0 ∧
      (copy1.map (rootCharge w)).sum = 0 ∧
      (copy1.map (fun v => rootCharge w v ^ 3)).sum = 0 ∧
      (copy1.map (fun v => qT3L v ^ 2 * rootCharge w v)).sum = 0 ∧
      (copy1.map (fun v => qT3L v * rootCharge w v ^ 2)).sum = 0 ∧
      (copy1.map (fun v => qWc2 v * rootCharge w v)).sum = 0 ∧
      (copy1.map (fun v => qT3c v ^ 2 * rootCharge w v)).sum = 0 ∧
      (copy1.map (fun v => qH8c v ^ 2 * rootCharge w v)).sum = 0) ∧
    (Hub.chargeOf wMix (node 0) = 0 ∧ Hub.chargeOf wMix (node 2) = 0 ∧ wMix 0 ≠ 0 ∧
      (copy1.map (rootCharge wMix)).sum = 0 ∧
      (copy1.map (fun v => rootCharge wMix v ^ 3)).sum = 0 ∧
      (copy1.map (fun v => qT3L v ^ 2 * rootCharge wMix v)).sum = 0 ∧
      (copy1.map (fun v => qT3L v * rootCharge wMix v ^ 2)).sum = 0 ∧
      (copy1.map (fun v => qWc2 v * rootCharge wMix v)).sum = 0 ∧
      (copy1.map (fun v => qT3c v ^ 2 * rootCharge wMix v)).sum = 0 ∧
      (copy1.map (fun v => qH8c v ^ 2 * rootCharge wMix v)).sum = 0 ∧
      (¬ ∃ c : ℚ, ∀ a, wMix a = c * Hub.Ys a) ∧
      (¬ ∃ c : ℚ, ∀ a, wMix a = c * Hub.Qs a)) ∧
    (∀ w : Fin 5 → ℚ,
      Hub.chargeOf w (node 0) = 0 → Hub.chargeOf w (node 2) = 0 →
      Hub.chargeOf w (node 1) = 0 →
      ((copy1.map (rootCharge w)).sum = 0 ∨
       (copy1.map (fun v => rootCharge w v ^ 3)).sum = 0 ∨
       (copy1.map (fun v => qT3L v ^ 2 * rootCharge w v)).sum = 0 ∨
       (copy1.map (fun v => qWc2 v * rootCharge w v)).sum = 0 ∨
       (copy1.map (fun v => qT3c v ^ 2 * rootCharge w v)).sum = 0 ∨
       (copy1.map (fun v => qH8c v ^ 2 * rootCharge w v)).sum = 0) →
      (∀ a : Fin 5, w a = (2 * w 3) * Hub.Ys a) ∧
      (∀ v ∈ Sixteen.Up, rootCharge w v = (2 * w 3) * qY v)) ∧
    ((copy1.map (fun v => rootCharge Hub.Ys v ^ 5)).sum = 5 / 9 ∧
      (copy1.map (fun v => rootCharge Hub.Qs v ^ 5)).sum = 0) := by
  refine ⟨colour_blind_anomaly_plane, ?_, ?_, hyper_from_anomalies_and_weak_blindness,
    hyper_violates_fifth_power⟩
  · intro α β
    exact (anomaly_plane_all_vanish α β).2
  · exact wMix_counterexample.2

end Physics.Particles.ChargesFromAnomalies

#print axioms Physics.Particles.ChargesFromAnomalies.charges_from_anomalies
