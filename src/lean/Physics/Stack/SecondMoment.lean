import Physics.Tick.FrameHolds
import Physics.Counts.Zero

/-!
# The second moment of a frame, as ρ against the χ to ρ ladder

**Records:** CRY-055
**Shows:**
- `var_sum`, `lin_sq_le_sec`, `var_nonneg`: with total one, `V(x,x)` is the average of `(<r,x> - <m,x>)^2`, so `S(x) >= <m,x>^2` for every `x` (Cauchy-Schwarz for a weighted mean) and `V` is not below nought.
- Storey 1 (`twoS r`, `twoAmt r w a`: shares `w` on `r`, `a` on `-r`, `w + a = 1`): `meanVec_two`: `m = (w - a) r`; `two_lin`; `two_varB`: `V(x,y) = 4 a w <r,x> <r,y>`, so the spread at E1 is exactly the product of the two shares times the form of the one root squared.
- The uniform frame (amount 1/240 on every root, `uni`): `uni_tot` (total one, 240 roots, `rootsF_card`), `uni_lin`: `m = 0`; `uni_sec`: `S(x,y) = <x,y> / 4`, that is 60 (`FrameHolds.spread_and_back`) over 240; `uni_varB`: `V = S`.
- The trace. `wire_pair`: for the eight doubled wires (`FrameHolds.wireV`), `sum over k of wire k u * wire k v = 4 <u,v>`. `trace_sec`: `sum over the eight doubled wires of S(wire k) = 8 total` (4 for the doubling times 2, a root's square; over wires of square 1 it is `2 total`) (the total is the trace part: the 1).
**Does not show:**
- E8 and its node order (as `Ground`); `wireV`, the frame of eight doubled wires, from `FrameHolds` (Bourbaki's, one of 135, put in). the model's own status word for the readings below: "reading" (our reading), none is a result.
**Rests on:** none (mathematics only)
-/

namespace Physics.Stack.SecondMoment

open Physics.E8.Storeys Matrix Physics.E8.Ground Physics.E8.Roof Physics.Stack.Nine
open Physics.Tick.FrameHolds

/-! ## Definitions -/

/-- Amounts on vectors of eight: rational, so shares can be written. -/
abbrev Amt := (Fin 8 → ℤ) → ℚ

/-- The total of the amounts over `S`. -/
def qtot (S : Finset (Fin 8 → ℤ)) (c : Amt) : ℚ := ∑ r ∈ S, c r

/-- The mean vector paired with `x`: sum of amount times `<r, x>` (the first moment). -/
def qlin (S : Finset (Fin 8 → ℤ)) (c : Amt) (x : Fin 8 → ℤ) : ℚ :=
  ∑ r ∈ S, c r * (pair r x : ℚ)

/-- The second moment as a table: sum of amount times `<r,x> <r,y>`. -/
def qsec (S : Finset (Fin 8 → ℤ)) (c : Amt) (x y : Fin 8 → ℤ) : ℚ :=
  ∑ r ∈ S, c r * ((pair r x : ℚ) * (pair r y : ℚ))

/-- The spread table: the second moment less the mean times the mean. -/
def qvar (S : Finset (Fin 8 → ℤ)) (c : Amt) (x y : Fin 8 → ℤ) : ℚ :=
  qsec S c x y - qlin S c x * qlin S c y

/-- A vector of eight whole numbers as one of rationals. -/
def castV (r : Fin 8 → ℤ) : Fin 8 → ℚ := fun i => (r i : ℚ)

/-- The mean vector itself: sum of amount times root, in node coordinates. -/
def meanVec (S : Finset (Fin 8 → ℤ)) (c : Amt) : Fin 8 → ℚ := ∑ r ∈ S, c r • castV r

/-- A rational vector (node coordinates) paired with a whole one by the diagram's form. -/
def pairQ (u : Fin 8 → ℚ) (x : Fin 8 → ℤ) : ℚ := ∑ i, u i * (((E8 *ᵥ x) i : ℤ) : ℚ)

theorem pair_eq_pairQ (r x : Fin 8 → ℤ) : (pair r x : ℚ) = pairQ (castV r) x := by
  simp [pair, pairQ, castV, dotProduct]

/-- **The mean vector, paired with `x`, is `qlin`.** -/
theorem pairQ_meanVec (S : Finset (Fin 8 → ℤ)) (c : Amt) (x : Fin 8 → ℤ) :
    pairQ (meanVec S c) x = qlin S c x := by
  unfold meanVec qlin pairQ
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [pair_eq_pairQ]
  unfold pairQ
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  ring

theorem qsec_comm (S : Finset (Fin 8 → ℤ)) (c : Amt) (x y : Fin 8 → ℤ) :
    qsec S c x y = qsec S c y x := by
  unfold qsec
  refine Finset.sum_congr rfl (fun r _ => ?_)
  ring

theorem qvar_comm (S : Finset (Fin 8 → ℤ)) (c : Amt) (x y : Fin 8 → ℤ) :
    qvar S c x y = qvar S c y x := by
  unfold qvar
  rw [qsec_comm]
  ring

/-! ## 1. The spread is not below nought; it is nought only for one dot -/

/-- **The spread as an average of squares.** With the total one, `V(x,x)` is the average over the
roots of `(<r,x> - <m,x>)^2`. -/
theorem var_sum (S : Finset (Fin 8 → ℤ)) (c : Amt) (x : Fin 8 → ℤ) (h : qtot S c = 1) :
    qvar S c x x = ∑ r ∈ S, c r * ((pair r x : ℚ) - qlin S c x) ^ 2 := by
  have e : ∀ r, c r * ((pair r x : ℚ) - qlin S c x) ^ 2
      = c r * ((pair r x : ℚ) * (pair r x : ℚ)) - 2 * qlin S c x * (c r * (pair r x : ℚ))
        + qlin S c x ^ 2 * c r := by
    intro r; ring
  simp only [e]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have h1 : ∑ r ∈ S, c r * (pair r x : ℚ) = qlin S c x := rfl
  have h0 : ∑ r ∈ S, c r = 1 := h
  unfold qvar qsec
  rw [h1, h0]
  ring

/-- **The spread is not below nothing**: for amounts not below nought with total one, `V(x,x)` is
not below nought. -/
theorem var_nonneg (S : Finset (Fin 8 → ℤ)) (c : Amt) (hc : ∀ r ∈ S, 0 ≤ c r)
    (h : qtot S c = 1) (x : Fin 8 → ℤ) : 0 ≤ qvar S c x x := by
  rw [var_sum S c x h]
  exact Finset.sum_nonneg (fun r hr => mul_nonneg (hc r hr) (sq_nonneg _))

/-- **Cauchy-Schwarz for a weighted mean**: `S(x) >= <m,x>^2` for every `x`. -/
theorem lin_sq_le_sec (S : Finset (Fin 8 → ℤ)) (c : Amt) (hc : ∀ r ∈ S, 0 ≤ c r)
    (h : qtot S c = 1) (x : Fin 8 → ℤ) : qlin S c x ^ 2 ≤ qsec S c x x := by
  have := var_nonneg S c hc h x
  unfold qvar at this
  nlinarith

/-- **When is the spread nought?** For shares over roots, `V(x,x) = 0` for every `x` exactly when
all the weight sits on one root. -/
theorem var_zero_iff (S : Finset (Fin 8 → ℤ)) (c : Amt) (hc : ∀ r ∈ S, 0 ≤ c r)
    (h : qtot S c = 1) :
    (∀ x, qvar S c x x = 0) ↔ ∃ r0 ∈ S, c r0 = 1 ∧ ∀ s ∈ S, s ≠ r0 → c s = 0 := by
  constructor
  · intro hv
    have hz : ∀ x, ∀ r ∈ S, c r * ((pair r x : ℚ) - qlin S c x) ^ 2 = 0 := by
      intro x
      have h0 := hv x
      rw [var_sum S c x h] at h0
      exact (Finset.sum_eq_zero_iff_of_nonneg
        (fun r hr => mul_nonneg (hc r hr) (sq_nonneg _))).1 h0
    have hex : ∃ r0 ∈ S, c r0 ≠ 0 := by
      by_contra hno
      push Not at hno
      have h0 : qtot S c = 0 := Finset.sum_eq_zero hno
      rw [h] at h0
      exact one_ne_zero h0
    obtain ⟨r0, hr0, hc0⟩ := hex
    have hpos : ∀ r ∈ S, c r ≠ 0 → ∀ x, (pair r x : ℚ) = qlin S c x := by
      intro r hr hcr x
      rcases mul_eq_zero.1 (hz x r hr) with h1 | h1
      · exact absurd h1 hcr
      · exact sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h1)
    have hone : ∀ s ∈ S, c s ≠ 0 → s = r0 := by
      intro s hs hcs
      have e : ∀ x, pair r0 x = pair s x := by
        intro x
        have a1 := hpos r0 hr0 hc0 x
        have a2 := hpos s hs hcs x
        exact_mod_cast a1.trans a2.symm
      have h3 : pair (r0 - s) (r0 - s) = 0 := by
        have := e (r0 - s)
        rw [Nine.pair_sub_left]
        omega
      exact (sub_eq_zero.1 ((Nine.pair_eq_zero_iff _).1 h3)).symm
    refine ⟨r0, hr0, ?_, fun s hs hne => ?_⟩
    · have h2 : qtot S c = c r0 :=
        Finset.sum_eq_single r0 (fun s hs hne => by
          by_contra hcs
          exact hne (hone s hs hcs)) (fun hn => absurd hr0 hn)
      rw [← h2]
      exact h
    · by_contra hcs
      exact hne (hone s hs hcs)
  · rintro ⟨r0, hr0, h1, h0⟩ x
    have hs : ∀ y z, qsec S c y z = c r0 * ((pair r0 y : ℚ) * (pair r0 z : ℚ)) := by
      intro y z
      unfold qsec
      exact Finset.sum_eq_single r0 (fun s hs' hne => by rw [h0 s hs' hne]; ring)
        (fun hn => absurd hr0 hn)
    have hl : ∀ y, qlin S c y = c r0 * (pair r0 y : ℚ) := by
      intro y
      unfold qlin
      exact Finset.sum_eq_single r0 (fun s hs' hne => by rw [h0 s hs' hne]; ring)
        (fun hn => absurd hr0 hn)
    unfold qvar
    rw [hs, hl, h1]
    ring

/-! ## 2. Storey 1: a root and its opposite -/

theorem pair_neg_right (a b : Fin 8 → ℤ) : pair a (-b) = -pair a b := by
  rw [Nine.pair_comm, pair_neg_left, Nine.pair_comm]

theorem ne_neg {r : Fin 8 → ℤ} (hr : pair r r = 2) : r ≠ -r := by
  intro h
  have h2 : pair r r = pair r (-r) := by rw [← h]
  rw [pair_neg_right] at h2
  omega

/-- The two roots of a storey-1 frame. -/
def twoS (r : Fin 8 → ℤ) : Finset (Fin 8 → ℤ) := {r, -r}

/-- Shares `w` on the root `r` and `a` on its opposite. -/
def twoAmt (r : Fin 8 → ℤ) (w a : ℚ) (v : Fin 8 → ℤ) : ℚ :=
  if v = r then w else if v = -r then a else 0

theorem twoAmt_r {r : Fin 8 → ℤ} (w a : ℚ) : twoAmt r w a r = w := by
  unfold twoAmt
  rw [if_pos rfl]

theorem twoAmt_neg {r : Fin 8 → ℤ} (hne : r ≠ -r) (w a : ℚ) : twoAmt r w a (-r) = a := by
  unfold twoAmt
  rw [if_neg (Ne.symm hne), if_pos rfl]

theorem two_tot {r : Fin 8 → ℤ} (hne : r ≠ -r) (w a : ℚ) : qtot (twoS r) (twoAmt r w a) = w + a := by
  unfold qtot twoS
  rw [Finset.sum_pair hne, twoAmt_r, twoAmt_neg hne]

/-- **The mean at storey 1**, paired with `x`: `(w - a) <r,x>`. -/
theorem two_lin {r : Fin 8 → ℤ} (hne : r ≠ -r) (w a : ℚ) (x : Fin 8 → ℤ) :
    qlin (twoS r) (twoAmt r w a) x = (w - a) * (pair r x : ℚ) := by
  unfold qlin twoS
  rw [Finset.sum_pair hne, twoAmt_r, twoAmt_neg hne]
  simp only [pair_neg_left]
  push_cast
  ring

/-- **The mean vector at storey 1 is `(w - a) r`.** -/
theorem meanVec_two {r : Fin 8 → ℤ} (hne : r ≠ -r) (w a : ℚ) :
    meanVec (twoS r) (twoAmt r w a) = (w - a) • castV r := by
  unfold meanVec twoS
  rw [Finset.sum_pair hne, twoAmt_r, twoAmt_neg hne]
  funext i
  simp only [castV, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply, Int.cast_neg]
  ring

theorem two_sec {r : Fin 8 → ℤ} (hne : r ≠ -r) (w a : ℚ) (x y : Fin 8 → ℤ) :
    qsec (twoS r) (twoAmt r w a) x y = (w + a) * ((pair r x : ℚ) * (pair r y : ℚ)) := by
  unfold qsec twoS
  rw [Finset.sum_pair hne, twoAmt_r, twoAmt_neg hne]
  simp only [pair_neg_left]
  push_cast
  ring

/-- **The spread at storey 1 is four times the product of the two shares.** For `w + a = 1`,
`V(x,y) = 4 a w <r,x> <r,y>`. -/
theorem two_varB {r : Fin 8 → ℤ} (hne : r ≠ -r) {w a : ℚ} (h : w + a = 1) (x y : Fin 8 → ℤ) :
    qvar (twoS r) (twoAmt r w a) x y = 4 * a * w * ((pair r x : ℚ) * (pair r y : ℚ)) := by
  unfold qvar
  simp only [two_sec hne, two_lin hne]
  rw [h]
  have ha : a = 1 - w := by linarith
  subst ha
  ring

theorem chiRoot_sq : pair Physics.Counts.Chi.chiRoot Physics.Counts.Chi.chiRoot = 2 :=
  Nine.pair_single_single 0

theorem chiRoot_ne_neg : Physics.Counts.Chi.chiRoot ≠ -Physics.Counts.Chi.chiRoot :=
  ne_neg chiRoot_sq

/-- **E1, tied to Zero.** For a nonempty run of ticks (`Zero`), shares `omega` on `chiRoot` and
`alpha` on its opposite: `V(x,y) = 4 alpha omega <chi,x><chi,y>` and it is Zero's
`1 - meanCeiling^2` times the same. -/
theorem storey_one_spread (s : Physics.Counts.Zero.Run) (hs : s ≠ []) (x y : Fin 8 → ℤ) :
    qvar (twoS Physics.Counts.Chi.chiRoot)
        (twoAmt Physics.Counts.Chi.chiRoot (Physics.Counts.Zero.omega s) (Physics.Counts.Zero.alpha s)) x y
      = 4 * Physics.Counts.Zero.alpha s * Physics.Counts.Zero.omega s
          * ((pair Physics.Counts.Chi.chiRoot x : ℚ) * (pair Physics.Counts.Chi.chiRoot y : ℚ))
    ∧ qvar (twoS Physics.Counts.Chi.chiRoot)
        (twoAmt Physics.Counts.Chi.chiRoot (Physics.Counts.Zero.omega s) (Physics.Counts.Zero.alpha s)) x y
      = (1 - Physics.Counts.Zero.meanCeiling s ^ 2)
          * ((pair Physics.Counts.Chi.chiRoot x : ℚ) * (pair Physics.Counts.Chi.chiRoot y : ℚ)) := by
  have hsum : Physics.Counts.Zero.omega s + Physics.Counts.Zero.alpha s = 1 := by
    rw [add_comm]; exact Physics.Counts.Zero.shares_add s hs
  have h1 := two_varB chiRoot_ne_neg hsum x y
  refine ⟨h1, ?_⟩
  rw [h1, ← Physics.Counts.Zero.four_alpha_omega_mean s hs]

/-- **The mean at E1 is the mean ceiling times the root**: `m = meanCeiling * chiRoot`, and `m`
paired with `x` is `meanCeiling * <chi, x>`. -/
theorem storey_one_mean (s : Physics.Counts.Zero.Run) (x : Fin 8 → ℤ) :
    meanVec (twoS Physics.Counts.Chi.chiRoot)
        (twoAmt Physics.Counts.Chi.chiRoot (Physics.Counts.Zero.omega s) (Physics.Counts.Zero.alpha s))
      = Physics.Counts.Zero.meanCeiling s • castV Physics.Counts.Chi.chiRoot
    ∧ qlin (twoS Physics.Counts.Chi.chiRoot)
        (twoAmt Physics.Counts.Chi.chiRoot (Physics.Counts.Zero.omega s) (Physics.Counts.Zero.alpha s)) x
      = Physics.Counts.Zero.meanCeiling s * (pair Physics.Counts.Chi.chiRoot x : ℚ) := by
  rw [Physics.Counts.Zero.mean_eq]
  exact ⟨meanVec_two chiRoot_ne_neg _ _, two_lin chiRoot_ne_neg _ _ x⟩

/-! ## 4. The trace over the eight wires (stated before the uniform frame, which uses `sixty_pairs`) -/

/-- **The eight doubled wires**: `sum over k of wire k u * wire k v = 4 <u,v>`. -/
theorem wire_pair (u v : Fin 8 → ℤ) : ∑ k, wire k u * wire k v = 4 * pair u v := by
  have h1 : pair ((4 : ℤ) • u) v = pair (∑ k, wire k u • wireV k) v := by
    rw [four_smul_eq u]
  have h2 : pair (∑ k, wire k u • wireV k) v = ∑ k, pair (wire k u • wireV k) v :=
    map_sum (pairL v) (fun k => wire k u • wireV k) Finset.univ
  rw [Nine.pair_smul_left, h2] at h1
  simp only [Nine.pair_smul_left] at h1
  rw [h1]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  simp only [wire]
  rw [Nine.pair_comm (wireV k) v]

/-- Over the eight wires, a root's squared pairings add to 8, as rationals. -/
theorem wire_sq_root {r : Fin 8 → ℤ} (hr : pair r r = 2) :
    ∑ k, (pair r (wireV k) : ℚ) * (pair r (wireV k) : ℚ) = 8 := by
  have h := wire_pair r r
  rw [hr] at h
  have h2 : ((∑ k, wire k r * wire k r : ℤ) : ℚ) = 8 := by rw [h]; norm_num
  push_cast at h2
  unfold wire at h2
  exact h2

/-- **The trace of the second moment over the eight wires is eight times the total.** -/
theorem trace_sec (S : Finset (Fin 8 → ℤ)) (c : Amt) (hS : ∀ r ∈ S, IsRoot E8 r) :
    ∑ k, qsec S c (wireV k) (wireV k) = 8 * qtot S c := by
  unfold qsec qtot
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun r hr => ?_)
  rw [← Finset.mul_sum, wire_sq_root (root_norm_two r (hS r hr))]
  ring

theorem pairs_two (S : Finset (Fin 8 → ℤ)) (c : Amt) :
    ∑ r ∈ S, ∑ s ∈ S, c r * c s * (2 - (pair r s : ℚ))
      = 2 * qtot S c ^ 2 - ∑ r ∈ S, ∑ s ∈ S, c r * c s * (pair r s : ℚ) := by
  have h : 2 * qtot S c ^ 2 = ∑ r ∈ S, ∑ s ∈ S, c r * c s * 2 := by
    unfold qtot
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    ring
  rw [h, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  ring

/-- Over the eight wires, the squares of the mean's pairings add to four times the mean's square. -/
theorem trace_lin (S : Finset (Fin 8 → ℤ)) (c : Amt) :
    ∑ k, qlin S c (wireV k) ^ 2 = 4 * ∑ r ∈ S, ∑ s ∈ S, c r * c s * (pair r s : ℚ) := by
  have e : ∀ k, qlin S c (wireV k) ^ 2
      = ∑ r ∈ S, ∑ s ∈ S, c r * c s * ((pair r (wireV k) : ℚ) * (pair s (wireV k) : ℚ)) := by
    intro k
    unfold qlin
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    refine Finset.sum_congr rfl (fun s _ => ?_)
    ring
  simp only [e]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [← Finset.mul_sum]
  have h := wire_pair r s
  have h2 : ((∑ k, wire k r * wire k s : ℤ) : ℚ) = 4 * (pair r s : ℚ) := by
    rw [h]; simp
  push_cast at h2
  unfold wire at h2
  rw [h2]
  ring

/-- **The trace of the spread over the eight wires** (total one, roots): four times the sum over
pairs of amount times amount times (2 less the pairing), the rational form of `FrameHolds.spread`.
Not below nought when the amounts are not. -/
theorem trace_var (S : Finset (Fin 8 → ℤ)) (c : Amt) (hS : ∀ r ∈ S, IsRoot E8 r)
    (h : qtot S c = 1) :
    ∑ k, qvar S c (wireV k) (wireV k)
      = 4 * ∑ r ∈ S, ∑ s ∈ S, c r * c s * (2 - (pair r s : ℚ)) := by
  unfold qvar
  have e : ∀ k, qsec S c (wireV k) (wireV k) - qlin S c (wireV k) * qlin S c (wireV k)
      = qsec S c (wireV k) (wireV k) - qlin S c (wireV k) ^ 2 := by
    intro k; ring
  simp only [e]
  rw [Finset.sum_sub_distrib, trace_sec S c hS, trace_lin, pairs_two, h]
  ring

theorem trace_var_nonneg (S : Finset (Fin 8 → ℤ)) (c : Amt) (hS : ∀ r ∈ S, IsRoot E8 r)
    (hc : ∀ r ∈ S, 0 ≤ c r) (h : qtot S c = 1) : 0 ≤ ∑ k, qvar S c (wireV k) (wireV k) :=
  Finset.sum_nonneg (fun k _ => var_nonneg S c hc h _)

/-- **The trace at E1** is `32 alpha omega` (shares `w`, `a`, with `w + a = 1`, a root `r`). -/
theorem trace_two {r : Fin 8 → ℤ} (hr : pair r r = 2) {w a : ℚ} (h : w + a = 1) :
    ∑ k, qvar (twoS r) (twoAmt r w a) (wireV k) (wireV k) = 32 * a * w := by
  have hne := ne_neg hr
  simp only [two_varB hne h]
  rw [← Finset.mul_sum, wire_sq_root hr]
  ring

/-! ## 3. The uniform frame: all directions alike -/

theorem rootsF_card : rootsF.card = 240 := by
  rw [rootsF, List.toFinset_card_of_nodup cert8.nodup_rootList]
  decide +kernel

theorem neg_root_mem {r : Fin 8 → ℤ} (hr : r ∈ rootsF) : -r ∈ rootsF := by
  rw [mem_rootsF] at hr ⊢
  rw [root_iff_norm_two] at hr ⊢
  rw [pair_neg_left, pair_neg_right, neg_neg]
  exact hr

/-- **The uniform frame**: the same amount, one 240th, on each root. -/
def uni (_v : Fin 8 → ℤ) : ℚ := 1 / 240

theorem uni_tot : qtot rootsF uni = 1 := by
  unfold qtot uni
  rw [Finset.sum_const, rootsF_card, nsmul_eq_mul]
  norm_num

/-- The pairings of one vector with the 240 add to nought (the 240 come in opposite pairs). -/
theorem sum_pair_roots (x : Fin 8 → ℤ) : ∑ r ∈ rootsF, pair r x = 0 := by
  have hT := Finset.sum_nbij' (s := rootsF) (t := rootsF) (fun r => -r) (fun r => -r)
    (fun r hr => neg_root_mem hr) (fun r hr => neg_root_mem hr)
    (fun r _ => neg_neg r) (fun r _ => neg_neg r)
    (f := fun r => pair (-r) x) (g := fun r => pair r x) (fun r _ => rfl)
  simp only [pair_neg_left, Finset.sum_neg_distrib] at hT
  omega

/-- **The uniform frame has mean nought.** -/
theorem uni_lin (x : Fin 8 → ℤ) : qlin rootsF uni x = 0 := by
  unfold qlin uni
  rw [← Finset.mul_sum]
  have h := congrArg (fun z : ℤ => (z : ℚ)) (sum_pair_roots x)
  push_cast at h
  exact mul_eq_zero_of_right _ h

/-- **Sixty.** `FrameHolds.spread_and_back` in two-vector form: the 240 pairings, multiplied in
pairs, add to 60 times the pairing of the two vectors. -/
theorem sixty_pairs (x y : Fin 8 → ℤ) :
    ∑ r ∈ rootsF, pair r x * pair r y = 60 * pair x y := by
  have h := spread_and_back x
  have h2 : pair y (moment rootsF (fun r => pair x r)) = 60 * pair y x := by
    rw [h, Nine.pair_smul_right]
  unfold moment at h2
  rw [pair_sum_right] at h2
  simp only [Nine.pair_smul_right] at h2
  rw [Nine.pair_comm y x] at h2
  rw [← h2]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [Nine.pair_comm r x, Nine.pair_comm r y]

/-- **The second moment of the uniform frame is a quarter of the diagram's form**: sixty over 240. -/
theorem uni_sec (x y : Fin 8 → ℤ) : qsec rootsF uni x y = (1 / 4) * (pair x y : ℚ) := by
  unfold qsec uni
  rw [← Finset.mul_sum]
  have h := congrArg (fun z : ℤ => (z : ℚ)) (sixty_pairs x y)
  push_cast at h
  rw [h]
  ring

/-- **The spread of the uniform frame**: the same quarter of the form (no mean to take out). Every
direction is alike; the trace-free part is nought. -/
theorem uni_varB (x y : Fin 8 → ℤ) : qvar rootsF uni x y = (1 / 4) * (pair x y : ℚ) := by
  unfold qvar
  simp only [uni_sec, uni_lin]
  ring

/-- The uniform frame is not one dot, so its spread is not nought (`var_zero_iff`): `V(x,x)` is a
quarter of `<x,x>`, positive for `x` not nought. -/
theorem uni_varB_pos (x : Fin 8 → ℤ) (hx : x ≠ 0) : 0 < qvar rootsF uni x x := by
  rw [uni_varB]
  have h : 0 < pair x x := lt_of_le_of_ne (Nine.pair_nonneg x) (fun h0 => hx ((Nine.pair_eq_zero_iff x).1 h0.symm))
  have h' : (0 : ℚ) < (pair x x : ℚ) := by exact_mod_cast h
  linarith

/-- The trace of the uniform frame's spread over the eight wires: 8, which is `8 total`. -/
theorem uni_trace : ∑ k, qvar rootsF uni (wireV k) (wireV k) = 8 := by
  have h4 : ∀ k, qvar rootsF uni (wireV k) (wireV k) = 1 := fun k => by
    rw [uni_varB]
    have := wires_frame k k
    rw [if_pos rfl] at this
    rw [this]
    norm_num
  rw [Finset.sum_congr rfl (fun k _ => h4 k)]
  simp

#print axioms var_zero_iff
#print axioms two_varB
#print axioms trace_var
#print axioms uni_varB

end Physics.Stack.SecondMoment
