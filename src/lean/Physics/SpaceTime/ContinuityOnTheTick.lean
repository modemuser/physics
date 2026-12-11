import Mathlib
import Physics.Util.FiniteNet
import Physics.Util.FiniteNet
import Physics.SpaceTime.RuleInTimeOnLinks

/-!
# Local continuity on the model's tick

**Records:** CRY-796
**Shows:**
- For one tick of the model's own scattering step `scatter (chain Net n hn) 8` on link states `f : Link n → ℝ` over the periodic box `Place n = Fin 4 → ZMod n` (`[NeZero n]`, `hn : 2 ≤ n`):
- **Per-place cell scattering unitarity (`outSquares_scatter_eq_inSquares`):** At every place `v : Place n`, the sum of squares on the 8 links leaving `v` after the tick equals the sum of squares on the 8 links that arrived at `v` before the tick: `out Squares n hn (scatter (chain Net n hn) 8 f) v = in Squares n hn f v`.
- **Arriving squares at `v` from its neighbours (`inSquares_scatter_eq_from_neighbours`):** At every place `v : Place n`, the sum of squares on the 8 links arriving at `v` after the tick equals the sum of squares on the 8 reversed links `(chain Net n hn).rev e` (for `src e = v`) that left `v`'s neighbours `dst e` toward.
- **Exact local continuity equation at every place (`local_continuity_place`):** With the antisymmetric post-tick link square flux `square Flux n hn f e := (scatter (chain Net n hn) 8 f e) ^ 2 - (scatter (chain Net n hn) 8 f (rev e)) ^ 2` (`squareFlux_antisymm`), every place `v` obeys the exact discrete continuity.
- **Exact continuity on any finite region `S` (`region_continuity`):** Summing over any `S : Finset (Place n)`, internal link fluxes cancel pairwise by antisymmetry, leaving only the flux across `boundaryOutLinks n hn S`: `∑ v ∈ S, in Squares n hn (scatter (chain Net n hn) 8 f) v - ∑ v ∈ S, in Squares n hn f v = - ∑ e ∈.
**Does not show:**
- A continuum PDE limit `∂_t ρ + ∇ · J = 0` on `ℝ^{1,3}`.
- Physical interpretation of `inSquares` as probability or energy density (`CRY-777`).
- Non-periodic infinite lattice `ℤ⁴` (`chain Net` is defined on the finite box `Fin 4 → ZMod n`).
- `n : ℕ` with `[NeZero n]` and `hn : 2 ≤ n` (from `Rule In Time On Links.chain Net`).
**Rests on:** none (mathematics only)
-/

namespace Physics.SpaceTime.ContinuityOnTheTick


open Physics.Util.FiniteNet
open Finset Physics.Util.FiniteNet Physics.SpaceTime.RuleInTimeOnLinks

set_option linter.unusedSectionVars false

noncomputable section

/-! ### 1. Local densities and fluxes on `towerNet` -/

/-- Sum of squares on the links arriving at place `v` in link state `f`. -/
def inSquares (n : ℕ) [NeZero n] (hn : 2 ≤ n) (f : Link n → ℝ) (v : Place n) : ℝ :=
  ∑ e ∈ univ.filter (fun e => (towerNet n hn).dst e = v), (f e) ^ 2

/-- Sum of squares on the links leaving place `v` in link state `f`. -/
def outSquares (n : ℕ) [NeZero n] (hn : 2 ≤ n) (f : Link n → ℝ) (v : Place n) : ℝ :=
  ∑ e ∈ univ.filter (fun e => (towerNet n hn).src e = v), (f e) ^ 2

/-- Net post-tick square flux leaving `src e` toward `dst e` along link `e` during one tick
`f ↦ scatter (towerNet n hn) 8 f`. -/
def squareFlux (n : ℕ) [NeZero n] (hn : 2 ≤ n) (f : Link n → ℝ) (e : Link n) : ℝ :=
  (scatter (towerNet n hn) 8 f e) ^ 2 -
    (scatter (towerNet n hn) 8 f ((towerNet n hn).rev e)) ^ 2

/-- Links leaving a finite region `S : Finset (Place n)` (`src e ∈ S` and `dst e ∉ S`). -/
def boundaryOutLinks (n : ℕ) [NeZero n] (hn : 2 ≤ n) (S : Finset (Place n)) : Finset (Link n) :=
  univ.filter (fun e => (towerNet n hn).src e ∈ S ∧ (towerNet n hn).dst e ∉ S)

/-- Net post-tick linear count flux leaving `src e` toward `dst e` along link `e`. -/
def countFlux (n : ℕ) [NeZero n] (hn : 2 ≤ n) (f : Link n → ℝ) (e : Link n) : ℝ :=
  scatter (towerNet n hn) 8 f e - scatter (towerNet n hn) 8 f ((towerNet n hn).rev e)

lemma squareFlux_antisymm (n : ℕ) [NeZero n] (hn : 2 ≤ n) (f : Link n → ℝ) (e : Link n) :
    squareFlux n hn f ((towerNet n hn).rev e) = - squareFlux n hn f e := by
  simp only [squareFlux, (towerNet n hn).rev_rev]
  ring

lemma countFlux_antisymm (n : ℕ) [NeZero n] (hn : 2 ≤ n) (f : Link n → ℝ) (e : Link n) :
    countFlux n hn f ((towerNet n hn).rev e) = - countFlux n hn f e := by
  simp only [countFlux, (towerNet n hn).rev_rev]
  ring

/-! ### 2. Per-place local conservation for one tick of `scatter (towerNet n hn) 8` -/

/-- **Local cell scattering unitarity:** at every place `v`, the sum of squares on the 8 links
leaving `v` after one tick equals the sum of squares on the 8 links that arrived at `v` before the
tick (equivalently, `∑_{src e = v} (f (rev e)) ^ 2`). -/
theorem outSquares_scatter_eq_inSquares (n : ℕ) [NeZero n] (hn : 2 ≤ n)
    (f : Link n → ℝ) (v : Place n) :
    outSquares n hn (scatter (towerNet n hn) 8 f) v = inSquares n hn f v := by
  have hc : ∀ e ∈ univ.filter (fun e => (towerNet n hn).src e = v),
      (scatter (towerNet n hn) 8 f e) ^ 2 =
        ((1 / 16 : ℝ) * ((towerNet n hn).p f v) ^ 2 -
          ((1 / 2 : ℝ) * (towerNet n hn).p f v) * f ((towerNet n hn).rev e)) +
          (f ((towerNet n hn).rev e)) ^ 2 := by
    intro e he
    unfold scatter
    rw [(Finset.mem_filter.1 he).2]
    ring
  have hrev_sq : ∑ e ∈ univ.filter (fun e => (towerNet n hn).src e = v),
      (f ((towerNet n hn).rev e)) ^ 2 = inSquares n hn f v := by
    have hb := (towerNet n hn).sum_in_rev (fun e => (f ((towerNet n hn).rev e)) ^ 2) v
    simp only [(towerNet n hn).rev_rev] at hb
    simpa [inSquares] using hb.symm
  have hrev_lin : ∑ e ∈ univ.filter (fun e => (towerNet n hn).src e = v),
      f ((towerNet n hn).rev e) = (towerNet n hn).p f v := by
    have hb := (towerNet n hn).sum_in_rev (fun e => f ((towerNet n hn).rev e)) v
    simp only [(towerNet n hn).rev_rev] at hb
    exact hb.symm
  unfold outSquares
  rw [Finset.sum_congr rfl hc, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    nsmul_eq_mul, ← Finset.mul_sum, (towerNet n hn).card_out, tower_deg n hn v, hrev_lin, hrev_sq]
  ring

/-- **Arriving squares at `v` from its neighbours:** after one tick, the sum of squares on the
8 links arriving at `v` equals the sum of squares on the links `rev e` (for `src e = v`) that left
`v`'s neighbours `dst e` toward `v`, and equals `∑_{src e = v} ((1/4) * p f (dst e) - f e) ^ 2`. -/
theorem inSquares_scatter_eq_from_neighbours (n : ℕ) [NeZero n] (hn : 2 ≤ n)
    (f : Link n → ℝ) (v : Place n) :
    (inSquares n hn (scatter (towerNet n hn) 8 f) v =
      ∑ e ∈ univ.filter (fun e => (towerNet n hn).src e = v),
        (scatter (towerNet n hn) 8 f ((towerNet n hn).rev e)) ^ 2) ∧
    (inSquares n hn (scatter (towerNet n hn) 8 f) v =
      ∑ e ∈ univ.filter (fun e => (towerNet n hn).src e = v),
        ((1 / 4 : ℝ) * (towerNet n hn).p f ((towerNet n hn).dst e) - f e) ^ 2) := by
  have h1 : inSquares n hn (scatter (towerNet n hn) 8 f) v =
      ∑ e ∈ univ.filter (fun e => (towerNet n hn).src e = v),
        (scatter (towerNet n hn) 8 f ((towerNet n hn).rev e)) ^ 2 := by
    have hb := (towerNet n hn).sum_in_rev
      (fun e => (scatter (towerNet n hn) 8 f ((towerNet n hn).rev e)) ^ 2) v
    simp only [(towerNet n hn).rev_rev] at hb
    simpa [inSquares] using hb
  refine ⟨h1, ?_⟩
  rw [h1]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  unfold scatter
  rw [(towerNet n hn).src_rev, (towerNet n hn).rev_rev]
  norm_num

/-- Indexed by `(i, b) : Fin 4 × Bool`, the arriving squares at `v` after the tick equal the
squares leaving neighbours `v + step n b i` along `(towerNet n hn).rev (i, b, v)` toward `v`. -/
theorem inSquares_scatter_eq_sum_dir (n : ℕ) [NeZero n] (hn : 2 ≤ n)
    (f : Link n → ℝ) (v : Place n) :
    inSquares n hn (scatter (towerNet n hn) 8 f) v =
      ∑ c : Fin 4 × Bool,
        (scatter (towerNet n hn) 8 f ((towerNet n hn).rev (c.1, c.2, v))) ^ 2 := by
  rw [(inSquares_scatter_eq_from_neighbours n hn f v).1]
  refine Finset.sum_nbij' (fun e => (e.1, e.2.1)) (fun c => (c.1, c.2, v)) ?_ ?_ ?_ ?_ ?_
  · intros; simp
  · intro c _; rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, rfl⟩
  · intro e he
    obtain ⟨i, b, x⟩ := e
    have hx : x = v := by simpa [towerNet] using (Finset.mem_filter.1 he).2
    simp [hx]
  · intro c _; simp
  · intro e he
    obtain ⟨i, b, x⟩ := e
    have hx : x = v := by simpa [towerNet] using (Finset.mem_filter.1 he).2
    simp [hx]

/-- **Exact local continuity equation at a single place `v`:**
`inSquares f' v - inSquares f v = - ∑_{src e = v} squareFlux f e`. -/
theorem local_continuity_place (n : ℕ) [NeZero n] (hn : 2 ≤ n)
    (f : Link n → ℝ) (v : Place n) :
    inSquares n hn (scatter (towerNet n hn) 8 f) v - inSquares n hn f v =
      - ∑ e ∈ univ.filter (fun e => (towerNet n hn).src e = v), squareFlux n hn f e := by
  have hin := (inSquares_scatter_eq_from_neighbours n hn f v).1
  have hout := outSquares_scatter_eq_inSquares n hn f v
  unfold outSquares at hout
  rw [hin, ← hout]
  simp only [squareFlux, Finset.sum_sub_distrib]
  ring

/-- Rearranged form of `local_continuity_place`: density after the tick plus net outgoing flux
equals density before the tick. -/
theorem local_continuity_balance (n : ℕ) [NeZero n] (hn : 2 ≤ n)
    (f : Link n → ℝ) (v : Place n) :
    inSquares n hn (scatter (towerNet n hn) 8 f) v +
        ∑ e ∈ univ.filter (fun e => (towerNet n hn).src e = v), squareFlux n hn f e =
      inSquares n hn f v := by
  linarith [local_continuity_place n hn f v]

/-! ### 3. Discrete divergence theorem for antisymmetric fluxes and region continuity -/

/-- On `towerNet`, internal links (`src e ∈ S ∧ dst e ∈ S`) cancel pairwise for any antisymmetric
link function `J`. -/
lemma sum_internal_antisymm_zero (n : ℕ) [NeZero n] (hn : 2 ≤ n)
    (S : Finset (Place n)) (J : Link n → ℝ)
    (hJ : ∀ e, J ((towerNet n hn).rev e) = - J e) :
    ∑ e ∈ univ.filter (fun e => (towerNet n hn).src e ∈ S ∧ (towerNet n hn).dst e ∈ S), J e = 0 := by
  have hsum :
      ∑ e ∈ univ.filter (fun e => (towerNet n hn).src e ∈ S ∧ (towerNet n hn).dst e ∈ S), J e =
      ∑ e ∈ univ.filter (fun e => (towerNet n hn).src e ∈ S ∧ (towerNet n hn).dst e ∈ S),
        J ((towerNet n hn).rev e) := by
    refine Finset.sum_nbij' (towerNet n hn).rev (towerNet n hn).rev ?_ ?_ ?_ ?_ ?_
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      rw [(towerNet n hn).src_rev, (towerNet n hn).dst_rev]
      exact ⟨he.2, he.1⟩
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      rw [(towerNet n hn).src_rev, (towerNet n hn).dst_rev]
      exact ⟨he.2, he.1⟩
    · intro e _; exact (towerNet n hn).rev_rev e
    · intro e _; exact (towerNet n hn).rev_rev e
    · intro e _; rw [(towerNet n hn).rev_rev]
  have hneg :
      ∑ e ∈ univ.filter (fun e => (towerNet n hn).src e ∈ S ∧ (towerNet n hn).dst e ∈ S),
        J ((towerNet n hn).rev e) =
      - ∑ e ∈ univ.filter (fun e => (towerNet n hn).src e ∈ S ∧ (towerNet n hn).dst e ∈ S),
        J e := by
    simp_rw [hJ, Finset.sum_neg_distrib]
  linarith

/-- Summing the outgoing divergence `∑_{src e = v} J e` over `v ∈ S` leaves only the boundary flux
across `boundaryOutLinks n hn S`. -/
lemma sum_out_eq_boundary_of_antisymm (n : ℕ) [NeZero n] (hn : 2 ≤ n)
    (S : Finset (Place n)) (J : Link n → ℝ)
    (hJ : ∀ e, J ((towerNet n hn).rev e) = - J e) :
    ∑ v ∈ S, ∑ e ∈ univ.filter (fun e => (towerNet n hn).src e = v), J e =
      ∑ e ∈ boundaryOutLinks n hn S, J e := by
  have hpart : ∑ v ∈ S, ∑ e ∈ univ.filter (fun e => (towerNet n hn).src e = v), J e =
      ∑ e ∈ univ.filter (fun e => (towerNet n hn).src e ∈ S), J e := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    by_cases he : (towerNet n hn).src e ∈ S
    · simp [he]
    · have hzero : ∀ v ∈ S, (if (towerNet n hn).src e = v then J e else 0) = 0 := by
        intro v hv
        have hne : (towerNet n hn).src e ≠ v := fun h => he (h ▸ hv)
        simp [hne]
      rw [Finset.sum_congr rfl hzero]
      simp [he]
  have hdisj : ∑ e ∈ univ.filter (fun e => (towerNet n hn).src e ∈ S), J e =
      ∑ e ∈ univ.filter (fun e => (towerNet n hn).src e ∈ S ∧ (towerNet n hn).dst e ∈ S), J e +
        ∑ e ∈ boundaryOutLinks n hn S, J e := by
    simp only [Finset.sum_filter, boundaryOutLinks]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    by_cases hs : (towerNet n hn).src e ∈ S <;> by_cases hd : (towerNet n hn).dst e ∈ S <;>
      simp [hs, hd]
  rw [hpart, hdisj, sum_internal_antisymm_zero n hn S J hJ, zero_add]

/-- **Exact continuity on any finite region `S`:** the change in total arriving squares inside `S`
equals minus the net square flux leaving `S` across `boundaryOutLinks n hn S`. -/
theorem region_continuity (n : ℕ) [NeZero n] (hn : 2 ≤ n)
    (f : Link n → ℝ) (S : Finset (Place n)) :
    ∑ v ∈ S, inSquares n hn (scatter (towerNet n hn) 8 f) v -
        ∑ v ∈ S, inSquares n hn f v =
      - ∑ e ∈ boundaryOutLinks n hn S, squareFlux n hn f e := by
  rw [← Finset.sum_sub_distrib]
  have hloc : ∑ v ∈ S, (inSquares n hn (scatter (towerNet n hn) 8 f) v - inSquares n hn f v) =
      - ∑ v ∈ S, ∑ e ∈ univ.filter (fun e => (towerNet n hn).src e = v), squareFlux n hn f e := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun v _ => local_continuity_place n hn f v)
  rw [hloc, sum_out_eq_boundary_of_antisymm n hn S (squareFlux n hn f) (squareFlux_antisymm n hn f)]

/-! ### 4. Summing over all places: global conservation from local continuity -/

/-- Summing `inSquares` over all places gives the total sum of squares over all links. -/
theorem sum_places_inSquares_eq (n : ℕ) [NeZero n] (hn : 2 ≤ n) (f : Link n → ℝ) :
    ∑ v : Place n, inSquares n hn f v = ∑ e : Link n, (f e) ^ 2 := by
  simpa [inSquares, Net.p] using (towerNet n hn).sum_p (fun e => (f e) ^ 2)

/-- Summing `outSquares` over all places gives the total sum of squares over all links. -/
theorem sum_places_outSquares_eq (n : ℕ) [NeZero n] (hn : 2 ≤ n) (f : Link n → ℝ) :
    ∑ v : Place n, outSquares n hn f v = ∑ e : Link n, (f e) ^ 2 := by
  simpa [outSquares] using Finset.sum_fiberwise (univ : Finset (Link n)) (towerNet n hn).src
    (fun e => (f e) ^ 2)

lemma boundaryOutLinks_univ (n : ℕ) [NeZero n] (hn : 2 ≤ n) :
    boundaryOutLinks n hn Finset.univ = ∅ := by
  ext e
  simp [boundaryOutLinks]

/-- **Global conservation recovered from local continuity:** summing over all places (`S = univ`),
the boundary vanishes, so the total arriving sum of squares (and the link sum of squares) is kept. -/
theorem total_squares_kept_from_local (n : ℕ) [NeZero n] (hn : 2 ≤ n) (f : Link n → ℝ) :
    (∑ v : Place n, inSquares n hn (scatter (towerNet n hn) 8 f) v =
      ∑ v : Place n, inSquares n hn f v) ∧
    (∑ e : Link n, (scatter (towerNet n hn) 8 f e) ^ 2 = ∑ e : Link n, (f e) ^ 2) := by
  have hreg := region_continuity n hn f Finset.univ
  rw [boundaryOutLinks_univ, Finset.sum_empty, neg_zero] at hreg
  have htot : ∑ v : Place n, inSquares n hn (scatter (towerNet n hn) 8 f) v =
      ∑ v : Place n, inSquares n hn f v := sub_eq_zero.mp hreg
  refine ⟨htot, ?_⟩
  rw [← sum_places_inSquares_eq n hn (scatter (towerNet n hn) 8 f),
      ← sum_places_inSquares_eq n hn f]
  exact htot

/-! ### 5. Multi-tick (`t : ℕ`) continuity -/

/-- One-tick continuity at step `t` for `f_t = (scatter (towerNet n hn) 8)^[t] f`. -/
theorem iterate_continuity_place (n : ℕ) [NeZero n] (hn : 2 ≤ n)
    (f : Link n → ℝ) (v : Place n) (t : ℕ) :
    inSquares n hn ((scatter (towerNet n hn) 8)^[t + 1] f) v -
        inSquares n hn ((scatter (towerNet n hn) 8)^[t] f) v =
      - ∑ e ∈ univ.filter (fun e => (towerNet n hn).src e = v),
        squareFlux n hn ((scatter (towerNet n hn) 8)^[t] f) e := by
  rw [Function.iterate_succ_apply']
  exact local_continuity_place n hn ((scatter (towerNet n hn) 8)^[t] f) v

/-- Telescoped local continuity over `t` ticks at place `v`. -/
theorem iterate_telescoped_place (n : ℕ) [NeZero n] (hn : 2 ≤ n)
    (f : Link n → ℝ) (v : Place n) (t : ℕ) :
    inSquares n hn ((scatter (towerNet n hn) 8)^[t] f) v - inSquares n hn f v =
      - ∑ k ∈ Finset.range t,
        ∑ e ∈ univ.filter (fun e => (towerNet n hn).src e = v),
          squareFlux n hn ((scatter (towerNet n hn) 8)^[k] f) e := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ, neg_add]
    have hstep := iterate_continuity_place n hn f v t
    linarith

/-- Telescoped regional continuity over `t` ticks for any `S : Finset (Place n)`. -/
theorem iterate_telescoped_region (n : ℕ) [NeZero n] (hn : 2 ≤ n)
    (f : Link n → ℝ) (S : Finset (Place n)) (t : ℕ) :
    ∑ v ∈ S, inSquares n hn ((scatter (towerNet n hn) 8)^[t] f) v -
        ∑ v ∈ S, inSquares n hn f v =
      - ∑ k ∈ Finset.range t,
        ∑ e ∈ boundaryOutLinks n hn S,
          squareFlux n hn ((scatter (towerNet n hn) 8)^[k] f) e := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ, neg_add]
    have hstep := region_continuity n hn ((scatter (towerNet n hn) 8)^[t] f) S
    rw [← Function.iterate_succ_apply' (scatter (towerNet n hn) 8) t f] at hstep
    linarith

/-- Global sum of arriving squares over all places is conserved after `t` ticks. -/
theorem iterate_total_squares_kept (n : ℕ) [NeZero n] (hn : 2 ≤ n)
    (f : Link n → ℝ) (t : ℕ) :
    ∑ v : Place n, inSquares n hn ((scatter (towerNet n hn) 8)^[t] f) v =
      ∑ v : Place n, inSquares n hn f v := by
  have h := iterate_telescoped_region n hn f Finset.univ t
  simp only [boundaryOutLinks_univ, Finset.sum_empty, Finset.sum_const_zero, neg_zero] at h
  exact sub_eq_zero.mp h

/-! ### 6. Companion: local continuity for the signed place amount `(towerNet n hn).p` -/

/-- Exact local continuity at `v` for the signed place amount `(towerNet n hn).p`. -/
theorem local_count_continuity_place (n : ℕ) [NeZero n] (hn : 2 ≤ n)
    (f : Link n → ℝ) (v : Place n) :
    (towerNet n hn).p (scatter (towerNet n hn) 8 f) v - (towerNet n hn).p f v =
      - ∑ e ∈ univ.filter (fun e => (towerNet n hn).src e = v), countFlux n hn f e := by
  have hin : (towerNet n hn).p (scatter (towerNet n hn) 8 f) v =
      ∑ e ∈ univ.filter (fun e => (towerNet n hn).src e = v),
        scatter (towerNet n hn) 8 f ((towerNet n hn).rev e) := by
    have hb := (towerNet n hn).sum_in_rev
      (fun e => scatter (towerNet n hn) 8 f ((towerNet n hn).rev e)) v
    simp only [(towerNet n hn).rev_rev] at hb
    simpa [Net.p] using hb
  have hout : ∑ e ∈ univ.filter (fun e => (towerNet n hn).src e = v),
        scatter (towerNet n hn) 8 f e = (towerNet n hn).p f v :=
    scatter_keeps_each_cell (towerNet n hn) 8 (by norm_num) (tower_deg n hn) f v
  change (towerNet n hn).p (scatter (towerNet n hn) 8 f) v - (towerNet n hn).p f v =
    - ∑ e ∈ univ.filter (fun e => (towerNet n hn).src e = v),
      (scatter (towerNet n hn) 8 f e - scatter (towerNet n hn) 8 f ((towerNet n hn).rev e))
  rw [hin, ← hout, Finset.sum_sub_distrib]
  ring

/-- Regional continuity for `(towerNet n hn).p` on any `S : Finset (Place n)`. -/
theorem region_count_continuity (n : ℕ) [NeZero n] (hn : 2 ≤ n)
    (f : Link n → ℝ) (S : Finset (Place n)) :
    ∑ v ∈ S, (towerNet n hn).p (scatter (towerNet n hn) 8 f) v -
        ∑ v ∈ S, (towerNet n hn).p f v =
      - ∑ e ∈ boundaryOutLinks n hn S, countFlux n hn f e := by
  rw [← Finset.sum_sub_distrib]
  have hloc : ∑ v ∈ S, ((towerNet n hn).p (scatter (towerNet n hn) 8 f) v - (towerNet n hn).p f v) =
      - ∑ v ∈ S, ∑ e ∈ univ.filter (fun e => (towerNet n hn).src e = v), countFlux n hn f e := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun v _ => local_count_continuity_place n hn f v)
  rw [hloc, sum_out_eq_boundary_of_antisymm n hn S (countFlux n hn f) (countFlux_antisymm n hn f)]

/-! ### 7. Non-trivial local dynamics witness -/

/-- A point link-impulse `f₀` arriving at `0` shows genuine local change: at `0`, the arriving sum
of squares drops from `1` to `0` (`-1` change) balanced by net outgoing square flux `+1`, while the
global sum over all places remains `1`. -/
theorem local_change_witness (n : ℕ) [NeZero n] (hn : 2 ≤ n) :
    ∃ f₀ : Link n → ℝ,
      inSquares n hn f₀ 0 = 1 ∧
      inSquares n hn (scatter (towerNet n hn) 8 f₀) 0 = 0 ∧
      (∑ e ∈ univ.filter (fun e => (towerNet n hn).src e = 0), squareFlux n hn f₀ e = 1) ∧
      ∑ v : Place n, inSquares n hn (scatter (towerNet n hn) 8 f₀) v = 1 := by
  let e₀ : Link n := (0, true, -ei n 0)
  let f₀ : Link n → ℝ := fun e => if e = e₀ then 1 else 0
  have he₀_dst : (towerNet n hn).dst e₀ = 0 := by
    simp [e₀, towerNet, step]
  have hf₀_sq : ∀ e : Link n, (f₀ e) ^ 2 = if e = e₀ then 1 else 0 := by
    intro e
    by_cases h : e = e₀ <;> simp [f₀, h]
  have hin0 : inSquares n hn f₀ 0 = 1 := by
    unfold inSquares
    simp_rw [hf₀_sq]
    rw [Finset.sum_eq_single e₀]
    · simp
    · intro e _ hne
      simp [hne]
    · intro hmem
      exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ e₀, he₀_dst⟩) hmem
  have hdst0_src_ne : ∀ e : Link n, (towerNet n hn).dst e = 0 → (towerNet n hn).src e ≠ 0 := by
    intro e hdst hsrc
    obtain ⟨i, b, x⟩ := e
    have hx0 : x = 0 := hsrc
    have hstep0 : step n b i = 0 := by
      simpa [towerNet, hx0] using hdst
    exact step_ne n hn b i hstep0
  have hsc0 : ∀ e : Link n, (towerNet n hn).dst e = 0 →
      scatter (towerNet n hn) 8 f₀ e = 0 := by
    intro e hdst
    have hne : (towerNet n hn).src e ≠ 0 := hdst0_src_ne e hdst
    have hp0 : (towerNet n hn).p f₀ ((towerNet n hn).src e) = 0 := by
      unfold Net.p
      rw [Finset.sum_filter]
      refine Finset.sum_eq_zero (fun e' _ => ?_)
      by_cases h : e' = e₀
      · subst h
        simp [he₀_dst, hne.symm]
      · simp [f₀, h]
    have hrev0 : f₀ ((towerNet n hn).rev e) = 0 := by
      have hrdst : (towerNet n hn).dst ((towerNet n hn).rev e) ≠ 0 := by
        rw [(towerNet n hn).dst_rev]
        exact hne
      have hrne : (towerNet n hn).rev e ≠ e₀ := fun h => hrdst (h ▸ he₀_dst)
      simp [f₀, hrne]
    unfold scatter
    rw [hp0, hrev0]
    ring
  have hin_sc0 : inSquares n hn (scatter (towerNet n hn) 8 f₀) 0 = 0 := by
    unfold inSquares
    refine Finset.sum_eq_zero (fun e he => ?_)
    have hdst : (towerNet n hn).dst e = 0 := (Finset.mem_filter.1 he).2
    rw [hsc0 e hdst]
    ring
  have hflux0 : ∑ e ∈ univ.filter (fun e => (towerNet n hn).src e = 0),
      squareFlux n hn f₀ e = 1 := by
    have hloc := local_continuity_place n hn f₀ 0
    rw [hin_sc0, hin0] at hloc
    linarith
  have htot : ∑ v : Place n, inSquares n hn (scatter (towerNet n hn) 8 f₀) v = 1 := by
    rw [(total_squares_kept_from_local n hn f₀).1, sum_places_inSquares_eq]
    simp_rw [hf₀_sq]
    simp
  exact ⟨f₀, hin0, hin_sc0, hflux0, htot⟩

/-! ### 8. Collecting theorem -/

/-- **Local continuity on the tower's tick (`ContinuityOnTheTick`):**
For one tick of `scatter (towerNet n hn) 8` on link amounts `f : Link n → ℝ`, any place `v : Place n`,
any finite set of places `S : Finset (Place n)`, and any number of ticks `t : ℕ`:
1. *Local cell unitarity:* the sum of squares on the links leaving `v` after the tick equals the
   sum of squares on the links arriving at `v` before the tick.
2. *Arriving squares equal neighbour emissions:* the sum of squares on the links arriving at `v`
   after the tick equals the sum of squares on the reversed links `(towerNet n hn).rev e` (for
   `src e = v`) that left `v`'s neighbours toward `v`, i.e., `((1/4) * p f (dst e) - f e)^2`.
3. *Exact local continuity equation at `v`:*
   `inSquares (scatter f) v - inSquares f v = - ∑_{src e = v} squareFlux f e`.
4. *Exact regional continuity on any `S`:*
   internal fluxes cancel pairwise, leaving `- ∑_{e ∈ boundaryOutLinks S} squareFlux f e`.
5. *Global conservation summed over all places:*
   for `S = univ`, the boundary is empty, so `∑ v, inSquares (scatter f) v = ∑ v, inSquares f v`,
   `∑ e, (scatter f e)^2 = ∑ e, (f e)^2`, and `∑ v, inSquares (scatter^[t] f) v = ∑ v, inSquares f v`.
6. *Telescoped `t`-tick local continuity at `v`:*
   `inSquares (scatter^[t] f) v - inSquares f v` equals minus the `t`-tick sum of local divergences.
7. *Non-trivial local change:* there exists `f₀` whose arriving squares at `0` drop from `1` to
   `0` with outgoing flux `1`, while the total over all places stays `1`. -/
theorem local_continuity (n : ℕ) [NeZero n] (hn : 2 ≤ n)
    (f : Link n → ℝ) (v : Place n) (S : Finset (Place n)) (t : ℕ) :
    (outSquares n hn (scatter (towerNet n hn) 8 f) v = inSquares n hn f v) ∧
    (inSquares n hn (scatter (towerNet n hn) 8 f) v =
      ∑ e ∈ univ.filter (fun e => (towerNet n hn).src e = v),
        (scatter (towerNet n hn) 8 f ((towerNet n hn).rev e)) ^ 2) ∧
    (inSquares n hn (scatter (towerNet n hn) 8 f) v =
      ∑ e ∈ univ.filter (fun e => (towerNet n hn).src e = v),
        ((1 / 4 : ℝ) * (towerNet n hn).p f ((towerNet n hn).dst e) - f e) ^ 2) ∧
    (inSquares n hn (scatter (towerNet n hn) 8 f) v - inSquares n hn f v =
      - ∑ e ∈ univ.filter (fun e => (towerNet n hn).src e = v), squareFlux n hn f e) ∧
    (∑ v' ∈ S, inSquares n hn (scatter (towerNet n hn) 8 f) v' -
        ∑ v' ∈ S, inSquares n hn f v' =
      - ∑ e ∈ boundaryOutLinks n hn S, squareFlux n hn f e) ∧
    (∑ v' : Place n, inSquares n hn (scatter (towerNet n hn) 8 f) v' =
      ∑ v' : Place n, inSquares n hn f v') ∧
    (∑ e : Link n, (scatter (towerNet n hn) 8 f e) ^ 2 = ∑ e : Link n, (f e) ^ 2) ∧
    (∑ v' : Place n, inSquares n hn ((scatter (towerNet n hn) 8)^[t] f) v' =
      ∑ v' : Place n, inSquares n hn f v') ∧
    (inSquares n hn ((scatter (towerNet n hn) 8)^[t] f) v - inSquares n hn f v =
      - ∑ k ∈ Finset.range t,
        ∑ e ∈ univ.filter (fun e => (towerNet n hn).src e = v),
          squareFlux n hn ((scatter (towerNet n hn) 8)^[k] f) e) ∧
    (∃ f₀ : Link n → ℝ,
      inSquares n hn f₀ 0 = 1 ∧
      inSquares n hn (scatter (towerNet n hn) 8 f₀) 0 = 0 ∧
      (∑ e ∈ univ.filter (fun e => (towerNet n hn).src e = 0), squareFlux n hn f₀ e = 1) ∧
      ∑ v' : Place n, inSquares n hn (scatter (towerNet n hn) 8 f₀) v' = 1) := by
  obtain ⟨hnb1, hnb2⟩ := inSquares_scatter_eq_from_neighbours n hn f v
  obtain ⟨htot1, htot2⟩ := total_squares_kept_from_local n hn f
  exact ⟨outSquares_scatter_eq_inSquares n hn f v,
    hnb1, hnb2,
    local_continuity_place n hn f v,
    region_continuity n hn f S,
    htot1, htot2,
    iterate_total_squares_kept n hn f t,
    iterate_telescoped_place n hn f v t,
    local_change_witness n hn⟩

end

end Physics.SpaceTime.ContinuityOnTheTick

#print axioms Physics.SpaceTime.ContinuityOnTheTick.local_continuity
