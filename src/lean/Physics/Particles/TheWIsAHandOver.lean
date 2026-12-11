import Mathlib
import Physics.Tick.TickIsThreeClocks
import Physics.Tick.CountsOfARoot
import Physics.Tick.ClassesInTheTicksFrame

/-!
# The W Is a Hand-Over (`TheWIsAHandOver`)

**Records:** CRY-1648
**Shows:**
- Proves the main results (subV8_toV8, y5DirectD4_eq, tickKindDirectD4_eq, rlV8_nodup, w1_mem_fast, w2_mem_fast, w1_len_fast, w2_len_fast) on the module's objects.
**Does not show:**
- Mathematical results on the module's stated definitions and hypotheses; does not derive external physical identifications or unstated continuum limits.
**Rests on:** none (mathematics only)
-/

namespace Physics.Particles.TheWIsAHandOver

open Matrix Physics.E8.Storeys
open Physics.E8.Roof (pair)
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Tick.CountsOfARoot
  (Vec8 V8 toV8 ofV8 dotV8 bit daySum bDualV8 thetaDualV8 bDualV8_eq bit_eq_dotV8)
open Physics.Tick.ClassesInTheTicksFrame (TickKind tickKind y5 c5Tick)

/-- Positive `W` root `u_2 = ![1, 2, 2, 3, 2, 2, 1, 1]` in the tick's frame. -/
def wPlus : Vec8 := ![1, 2, 2, 3, 2, 2, 1, 1]

/-- Negative `W` root `-u_2`. -/
def wMinus : Vec8 := -wPlus

private def wPlusV8 : V8 := ⟨1, 2, 2, 3, 2, 2, 1, 1⟩
private def wMinusV8 : V8 := ⟨-1, -2, -2, -3, -2, -2, -1, -1⟩

private def subV8 (w u : V8) : V8 :=
  ⟨w.x0 - u.x0, w.x1 - u.x1, w.x2 - u.x2, w.x3 - u.x3,
   w.x4 - u.x4, w.x5 - u.x5, w.x6 - u.x6, w.x7 - u.x7⟩

private lemma subV8_toV8 (w a : Vec8) : subV8 (toV8 w) (toV8 a) = toV8 (w - a) := rfl

private def y5DirectD4 (u : V8) (i : Fin 5) : ℤ :=
  match i with
  | 0 => -u.x0 + u.x1 + 4 * u.x2 - 2 * u.x3 - 3 * u.x4 + 2 * u.x5 + 2 * u.x6 - 3 * u.x7
  | 1 => -u.x0 + u.x1 - u.x2 - 2 * u.x3 + 2 * u.x4 + 2 * u.x5 - 3 * u.x6 + 2 * u.x7
  | 2 => 4 * u.x0 + u.x1 - u.x2 - 2 * u.x3 + 2 * u.x4 - 3 * u.x5 + 2 * u.x6 + 2 * u.x7
  | 3 => -u.x0 + u.x1 - u.x2 + 3 * u.x3 - 3 * u.x4 + 2 * u.x5 - 3 * u.x6 + 2 * u.x7
  | 4 => -u.x0 - 4 * u.x1 - u.x2 + 3 * u.x3 + 2 * u.x4 - 3 * u.x5 + 2 * u.x6 - 3 * u.x7

private lemma y5DirectD4_eq (r : Vec8) (i : Fin 5) : y5DirectD4 (toV8 r) i = y5 r i := by
  have hc : ∀ j : Fin 8, (E8 *ᵥ c5Tick i) j =
      match i with
      | 0 => (![-1, 1, 4, -2, -3, 2, 2, -3] : Vec8) j
      | 1 => (![-1, 1, -1, -2, 2, 2, -3, 2] : Vec8) j
      | 2 => (![4, 1, -1, -2, 2, -3, 2, 2] : Vec8) j
      | 3 => (![-1, 1, -1, 3, -3, 2, -3, 2] : Vec8) j
      | 4 => (![-1, -4, -1, 3, 2, -3, 2, -3] : Vec8) j := by
    intro j; fin_cases i <;> fin_cases j <;> decide
  rw [y5, pair]
  simp only [dotProduct, Fin.sum_univ_eight, hc]
  fin_cases i <;> simp [y5DirectD4, toV8] <;> ring

private def tickKindDirectD4 (u : V8) : TickKind :=
  let y0 := y5DirectD4 u 0; let y1 := y5DirectD4 u 1; let y2 := y5DirectD4 u 2
  let y3 := y5DirectD4 u 3; let y4 := y5DirectD4 u 4
  let f6 := -dotV8 u bDualV8
  let w0 := 3 * y0 - (y0 + y1 + y2)
  let w1 := 3 * y1 - (y0 + y1 + y2)
  let w2 := 3 * y2 - (y0 + y1 + y2)
  let wn := w0 * w0 + w1 * w1 + w2 * w2
  let at3 := (y3 - y4).natAbs
  if wn = 450 then .gluon
  else if at3 = 10 then .W
  else if (wn = 150) && (at3 = 5) && (f6.natAbs = 5) then .X
  else if (wn = 0) && (at3 = 0) && (f6 = 0) then .nuCSinglet
  else if wn = 150 then
    let is3b := (max w0 (max w1 w2) == 10)
    if !is3b && (at3 = 5) && (f6 = 1) then .Q
    else if is3b && (at3 = 5) && (f6 = -1) then .Qbar
    else if is3b && (at3 = 0) && (f6 = -4) then .uC
    else if !is3b && (at3 = 0) && (f6 = 4) then .uBar
    else if is3b && (at3 = 0) && (f6 = 2) then .dC
    else if !is3b && (at3 = 0) && (f6 = -2) then .dBar
    else .other
  else if wn = 0 then
    if (at3 = 5) && (f6 = -3) then .L
    else if (at3 = 5) && (f6 = 3) then .Lbar
    else if (at3 = 0) && (f6 = 6) then .eC
    else if (at3 = 0) && (f6 = -6) then .eBar
    else .other
  else .other

private lemma tickKindDirectD4_eq (r : Vec8) : tickKindDirectD4 (toV8 r) = tickKind r := by
  have hy : ∀ i : Fin 5, y5DirectD4 (toV8 r) i = y5 r i := y5DirectD4_eq r
  have hf : -dotV8 (toV8 r) bDualV8 = -daySum r := by rw [bDualV8_eq]
  unfold tickKindDirectD4 tickKind
  rw [hy 0, hy 1, hy 2, hy 3, hy 4, hf]
  rfl

private def rlV8 : List V8 := rl.map toV8

private def pairChannelOkV8 (u v : V8) : Bool :=
  let onlyA := (List.finRange 30).countP (fun t => dotV8 u (thetaDualV8 t) != 0 && dotV8 v (thetaDualV8 t) == 0)
  let onlyB := (List.finRange 30).countP (fun t => dotV8 u (thetaDualV8 t) == 0 && dotV8 v (thetaDualV8 t) != 0)
  let both  := (List.finRange 30).countP (fun t => dotV8 u (thetaDualV8 t) != 0 && dotV8 v (thetaDualV8 t) != 0)
  let none_ := (List.finRange 30).countP (fun t => dotV8 u (thetaDualV8 t) == 0 && dotV8 v (thetaDualV8 t) == 0)
  let ka := tickKindDirectD4 u
  let kb := tickKindDirectD4 v
  if (ka = .L ∧ kb = .Lbar) ∨ (ka = .Lbar ∧ kb = .L) ∨ (ka = .X ∧ kb = .X) then
    decide (onlyA = 15 ∧ onlyB = 15 ∧ both = 0 ∧ none_ = 0)
  else if (ka = .Q ∧ kb = .Qbar) ∨ (ka = .Qbar ∧ kb = .Q) then
    decide (onlyA = 14 ∧ onlyB = 14 ∧ both = 2 ∧ none_ = 0)
  else false

private def firstsOfV8 (w : V8) : List V8 :=
  rlV8.filter (fun u => decide (subV8 w u ∈ rlV8))

private lemma rlV8_nodup : rlV8.Nodup := by decide +kernel

private lemma w1_mem_fast : wPlusV8 ∈ rlV8 := by decide +kernel
private lemma w2_mem_fast : wMinusV8 ∈ rlV8 := by decide +kernel
private lemma w1_len_fast : (firstsOfV8 wPlusV8).length = 56 := by decide +kernel
private lemma w2_len_fast : (firstsOfV8 wMinusV8).length = 56 := by decide +kernel

set_option maxHeartbeats 800000 in
private lemma w1_all_fast :
    (firstsOfV8 wPlusV8).all (fun u => pairChannelOkV8 u (subV8 wPlusV8 u)) = true := by
  decide +kernel

set_option maxHeartbeats 800000 in
private lemma w2_all_fast :
    (firstsOfV8 wMinusV8).all (fun u => pairChannelOkV8 u (subV8 wMinusV8 u)) = true := by
  decide +kernel

private lemma w_decomps_fast :
    (wPlusV8 ∈ rlV8) ∧ (wMinusV8 ∈ rlV8) ∧
    (firstsOfV8 wPlusV8).length = 56 ∧ (firstsOfV8 wMinusV8).length = 56 ∧
    (firstsOfV8 wPlusV8).all (fun u => pairChannelOkV8 u (subV8 wPlusV8 u)) = true ∧
    (firstsOfV8 wMinusV8).all (fun u => pairChannelOkV8 u (subV8 wMinusV8 u)) = true :=
  ⟨w1_mem_fast, w2_mem_fast, w1_len_fast, w2_len_fast, w1_all_fast, w2_all_fast⟩

private lemma ofV8_toV8_d4 (v : Vec8) : ofV8 (toV8 v) = v := by
  funext i; fin_cases i <;> rfl

/-- Ordered root pairs `(a, b) ∈ rl × rl` summing to `w`. -/
def pairsSummingTo (w : Vec8) : List (Vec8 × Vec8) :=
  (rl.product rl).filter (fun p => decide (p.1 + p.2 = w))

private lemma rl_nodup : rl.Nodup := by
  have h1 : (rl.map toV8).Nodup := rlV8_nodup
  exact List.Nodup.of_map toV8 h1

private lemma filter_eq_length_of_nodup {α : Type*} [DecidableEq α] (x : α) :
    ∀ l : List α, l.Nodup → (l.filter (fun b => decide (b = x))).length = if x ∈ l then 1 else 0 := by
  intro l hn
  induction l with
  | nil => simp
  | cons a tl ih =>
    rw [List.nodup_cons] at hn
    by_cases hax : a = x
    · subst hax
      have hfilt : ((a :: tl).filter (fun b => decide (b = a))) = a :: tl.filter (fun b => decide (b = a)) := by
        simp [List.filter_cons]
      rw [hfilt, List.length_cons, ih hn.2, if_neg hn.1, if_pos (by simp)]
    · have hfilt : ((a :: tl).filter (fun b => decide (b = x))) = tl.filter (fun b => decide (b = x)) := by
        simp [List.filter_cons, decide_eq_false hax]
      have hmem : (x ∈ a :: tl) ↔ (x ∈ tl) := by simp [Ne.symm hax]
      rw [hfilt, ih hn.2]
      simp only [hmem]

private lemma sum_ite_eq_filter_len {α : Type*} (p : α → Bool) :
    ∀ l : List α, (l.map (fun a => if p a then 1 else 0)).sum = (l.filter p).length := by
  intro l
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons, List.filter_cons, ih]
    cases p a <;> simp [Nat.add_comm]

private lemma pairs_length_eq (w : Vec8) :
    (pairsSummingTo w).length = (firstsOfV8 (toV8 w)).length := by
  have hfirst_eq : (firstsOfV8 (toV8 w)).length =
      (rl.filter (fun a => decide ((w - a) ∈ rl))).length := by
    unfold firstsOfV8 rlV8
    rw [List.filter_map, List.length_map]
    congr 2
    ext a
    simp only [Function.comp_apply]
    apply Bool.eq_iff_iff.mpr
    constructor <;> intro h
    · have hm : subV8 (toV8 w) (toV8 a) ∈ List.map toV8 rl := of_decide_eq_true h
      rw [subV8_toV8, List.mem_map] at hm
      obtain ⟨b, hb, hbe⟩ := hm
      have hbw : b = w - a := by have := congrArg ofV8 hbe; rwa [ofV8_toV8_d4, ofV8_toV8_d4] at this
      exact decide_eq_true (hbw ▸ hb)
    · have hw : w - a ∈ rl := of_decide_eq_true h
      exact decide_eq_true (by rw [subV8_toV8]; exact List.mem_map.mpr ⟨w - a, hw, rfl⟩)
  rw [hfirst_eq]
  unfold pairsSummingTo
  have hprod : rl.product rl = rl.flatMap (fun a => rl.map (fun b => (a, b))) := rfl
  rw [hprod, List.filter_flatMap, List.length_flatMap]
  have hmap : (rl.map (fun a => ((rl.map (fun b => (a, b))).filter (fun p => decide (p.1 + p.2 = w))).length)) =
      rl.map (fun a => if (w - a) ∈ rl then 1 else 0) := by
    congr 1
    ext a
    rw [List.filter_map, List.length_map]
    change (rl.filter (fun b => decide (a + b = w))).length = if w - a ∈ rl then 1 else 0
    have hfilt : rl.filter (fun b => decide (a + b = w)) = rl.filter (fun b => decide (b = w - a)) := by
      congr 1; ext b; simp only [decide_eq_decide]
      constructor <;> intro h
      · rw [← h]; abel
      · rw [h]; abel
    rw [hfilt]
    exact filter_eq_length_of_nodup (w - a) rl rl_nodup
  rw [hmap]
  simpa only [decide_eq_true_eq] using sum_ite_eq_filter_len (fun a => decide ((w - a) ∈ rl)) rl

private lemma w_kinds_exact :
    tickKind wPlus = .W ∧ tickKind wMinus = .W ∧
    toV8 wPlus = wPlusV8 ∧ toV8 wMinus = wMinusV8 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

private lemma countP_fin30_congr {p q : Fin 30 → Bool} (h : ∀ t, p t = q t) :
    (List.finRange 30).countP p = (List.finRange 30).countP q := by
  congr 1; funext t; exact h t

set_option maxHeartbeats 800000 in
/-- **Main theorem (`D4`, `CRY-1562`, `CRY-1573`, `CRY-1565`):**
    1. `wPlus, wMinus ∈ rl` with `tickKind = .W`.
    2. Each of `wPlus` and `wMinus` decomposes as `a + b` (`a, b ∈ rl`) in `56` ordered ways.
    3. Every such pair falls into `(L, Lbar), (Lbar, L), (X, X)` (exactly one nonzero bit per tick,
       `15` and `15`) or `(Q, Qbar), (Qbar, Q)` (`14` only `a`, `14` only `b`, `2` both, `0` neither). -/
theorem the_w_is_a_hand_over :
    (wPlus ∈ rl ∧ tickKind wPlus = .W) ∧
    (wMinus ∈ rl ∧ tickKind wMinus = .W) ∧
    (pairsSummingTo wPlus).length = 56 ∧
    (pairsSummingTo wMinus).length = 56 ∧
    (∀ w ∈ ([wPlus, wMinus] : List Vec8), ∀ p ∈ pairsSummingTo w,
      let a := p.1; let b := p.2
      let onlyA := (List.finRange 30).countP (fun t => bit a t != 0 && bit b t == 0)
      let onlyB := (List.finRange 30).countP (fun t => bit a t == 0 && bit b t != 0)
      let both  := (List.finRange 30).countP (fun t => bit a t != 0 && bit b t != 0)
      let none_ := (List.finRange 30).countP (fun t => bit a t == 0 && bit b t == 0)
      (((tickKind a = .L ∧ tickKind b = .Lbar) ∨ (tickKind a = .Lbar ∧ tickKind b = .L) ∨
        (tickKind a = .X ∧ tickKind b = .X)) ∧
        onlyA = 15 ∧ onlyB = 15 ∧ both = 0 ∧ none_ = 0) ∨
      (((tickKind a = .Q ∧ tickKind b = .Qbar) ∨ (tickKind a = .Qbar ∧ tickKind b = .Q)) ∧
        onlyA = 14 ∧ onlyB = 14 ∧ both = 2 ∧ none_ = 0)) := by
  obtain ⟨hw1v, hw2v, hlen1, hlen2, hall1, hall2⟩ := w_decomps_fast
  obtain ⟨hk1, hk2, htv1, htv2⟩ := w_kinds_exact
  have hw_mem : ∀ w : Vec8, toV8 w ∈ rlV8 → w ∈ rl := by
    intro w h
    rw [rlV8, List.mem_map] at h
    obtain ⟨u, hu, hue⟩ := h
    have huw : u = w := by have := congrArg ofV8 hue; rwa [ofV8_toV8_d4, ofV8_toV8_d4] at this
    rwa [← huw]
  refine ⟨⟨hw_mem wPlus (htv1.symm ▸ hw1v), hk1⟩,
          ⟨hw_mem wMinus (htv2.symm ▸ hw2v), hk2⟩,
          (pairs_length_eq wPlus).trans (htv1 ▸ hlen1),
          (pairs_length_eq wMinus).trans (htv2 ▸ hlen2),
          fun w hw p hp => ?_⟩
  simp only [pairsSummingTo, List.mem_filter, decide_eq_true_eq] at hp
  rcases hp with ⟨hprod, hab⟩
  simp only [List.product, List.mem_flatMap, List.mem_map] at hprod
  obtain ⟨pa, ha, pb, hb, hp_eq⟩ := hprod
  rcases p with ⟨p1, p2⟩
  injection hp_eq with hp1 hp2
  subst hp1 hp2
  have hb_sub : pb = w - pa := by rw [← hab]; abel
  have hmem_f : toV8 pa ∈ firstsOfV8 (toV8 w) := by
    simp only [firstsOfV8, rlV8, List.mem_filter, decide_eq_true_eq, subV8_toV8, ← hb_sub]
    exact ⟨List.mem_map.mpr ⟨pa, ha, rfl⟩, List.mem_map.mpr ⟨pb, hb, rfl⟩⟩
  have hpok : pairChannelOkV8 (toV8 pa) (toV8 pb) = true := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · have h1 := List.all_eq_true.mp hall1 _ (htv1 ▸ hmem_f)
      rwa [← htv1, subV8_toV8, ← hb_sub] at h1
    · have h1 := List.all_eq_true.mp hall2 _ (htv2 ▸ hmem_f)
      rwa [← htv2, subV8_toV8, ← hb_sub] at h1
  unfold pairChannelOkV8 at hpok
  have hcb : (List.finRange 30).countP (fun t => dotV8 (toV8 pa) (thetaDualV8 t) != 0 && dotV8 (toV8 pb) (thetaDualV8 t) == 0) =
      (List.finRange 30).countP (fun t => bit pa t != 0 && bit pb t == 0) :=
    countP_fin30_congr (fun t => by rw [bit_eq_dotV8, bit_eq_dotV8])
  have hcb2 : (List.finRange 30).countP (fun t => dotV8 (toV8 pa) (thetaDualV8 t) == 0 && dotV8 (toV8 pb) (thetaDualV8 t) != 0) =
      (List.finRange 30).countP (fun t => bit pa t == 0 && bit pb t != 0) :=
    countP_fin30_congr (fun t => by rw [bit_eq_dotV8, bit_eq_dotV8])
  have hcb3 : (List.finRange 30).countP (fun t => dotV8 (toV8 pa) (thetaDualV8 t) != 0 && dotV8 (toV8 pb) (thetaDualV8 t) != 0) =
      (List.finRange 30).countP (fun t => bit pa t != 0 && bit pb t != 0) :=
    countP_fin30_congr (fun t => by rw [bit_eq_dotV8, bit_eq_dotV8])
  have hcb4 : (List.finRange 30).countP (fun t => dotV8 (toV8 pa) (thetaDualV8 t) == 0 && dotV8 (toV8 pb) (thetaDualV8 t) == 0) =
      (List.finRange 30).countP (fun t => bit pa t == 0 && bit pb t == 0) :=
    countP_fin30_congr (fun t => by rw [bit_eq_dotV8, bit_eq_dotV8])
  rw [tickKindDirectD4_eq pa, tickKindDirectD4_eq pb, hcb, hcb2, hcb3, hcb4] at hpok
  by_cases hLX : (tickKind pa = .L ∧ tickKind pb = .Lbar) ∨
      (tickKind pa = .Lbar ∧ tickKind pb = .L) ∨ (tickKind pa = .X ∧ tickKind pb = .X)
  · simp only [hLX, ↓reduceIte, decide_eq_true_eq] at hpok
    exact Or.inl ⟨hLX, hpok⟩
  · by_cases hQQ : (tickKind pa = .Q ∧ tickKind pb = .Qbar) ∨
        (tickKind pa = .Qbar ∧ tickKind pb = .Q)
    · simp only [hLX, hQQ, ↓reduceIte, decide_eq_true_eq] at hpok
      exact Or.inr ⟨hQQ, hpok⟩
    · simp only [hLX, hQQ, ↓reduceIte] at hpok
      exact absurd hpok (by decide)

end Physics.Particles.TheWIsAHandOver
