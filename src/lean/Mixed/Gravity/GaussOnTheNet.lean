import Mathlib
import Physics.Gravity.CountsAreWalkers
import Physics.SpaceTime.RuleInTimeOnLinks
import Mixed.Gravity.GravityPremisesOnTheTower
import Mixed.Gravity.EinsteinAtRestFromTheShares

/-!
# Gauss's law on the model's net

**Records:** CRY-795
**Shows:**
- For link counts `f` in balance with a link source `σ` (`BalanceWithSource`) on any abstract net `(V, ι, nb, rev)` satisfying the pairing involution (`h1 : nb (nb x b) (rev x b) = x`, `h2 : rev (nb x b) (rev x b) = b`), and specifically on the model's 8-link periodic box `(Place n, Dir, nbT n, revT n)` (`Rule In Time.
- **Discrete divergence theorem on any net (`net_divergence_theorem`):** For ANY finite set of places `S : Finset V` and ANY antisymmetric link function `J : V → ι → ℝ` (`∀ x b, J (nb x b) (rev x b) = - J x b`), the involution `(x, b) ↦ (nb x b, rev x b)` pairs internal links `(x ∈ S, nb x b ∈ S)` so their sum vanishes.
- **Gauss's law for `BalanceWithSource` on any net (`net_gauss_count`, `net_gauss_walker`):**
- *Place-count (discrete-Poisson) flux* `countFlux nb f x b := count f x - count f (nb x b)` (`q = card ι ≥ 3`): `∑ p ∈ leavingLinks nb S, countFlux nb f p.1 p.2 = ∑ x ∈ S, poissonSource nb rev σ x`, where `poissonSource nb rev σ x := (qq ι ^ 2 / 4) * ∑ b, (σ x b + (1 - 4 / qq ι) * σ (nb x b) (rev x b))`.
- *Walker (link-current) flux* `walkerFlux nb rev f x b := f (nb x b) (rev x b) - f x b` (valid for any `Nonempty ι`): `∑ p ∈ leavingLinks nb S, walkerFlux nb rev f p.1 p.2 = ∑ x ∈ S, ∑ b, σ (nb x b) (rev x b)`.
**Does not show:**
- Uniqueness of solutions on `Place n` up to an additive constant (requires connectedness of `nbT`, not needed for Gauss's theorem) or the `1/r²` continuum Coulomb law on `ℝ³`.
- That a point source on `Place n` induces `U = M / ρ` at large distances (`CRY-775`).
- Time-dependent continuity equations under `RuleInTime.scatter` (this file treats stationary `BalanceWithSource`).
- `n : ℕ` with `[NeZero n]` and `hn : 2 ≤ n` (for the `chain Net` link equivalence and singleton non-self-loop `step_ne`; the core `nbT`/`revT` Gauss laws hold for all `[NeZero n]`).
**Rests on:** none (mathematics only)
-/

namespace Mixed.Gravity.GaussOnTheNet

open Finset
open Physics.Gravity.CountsAreWalkers
open Physics.SpaceTime.RuleInTimeOnLinks
open Mixed.Gravity.GravityPremisesOnTheTower
open Mixed.Gravity.EinsteinAtRestFromTheShares

set_option linter.unusedSectionVars false

noncomputable section

/-! ## §1. Discrete divergence theorem on any net `(V, ι, nb, rev)` -/

section AbstractNet

variable {V ι : Type*} [DecidableEq V] [Fintype ι] [DecidableEq ι]

/-- Directed links `(x, b)` leaving a finite set `S : Finset V`: `x ∈ S` and `nb x b ∉ S`. -/
def leavingLinks (nb : V → ι → V) (S : Finset V) : Finset (V × ι) :=
  (S ×ˢ Finset.univ).filter (fun p => nb p.1 p.2 ∉ S)

/-- Directed links `(x, b)` internal to a finite set `S : Finset V`: `x ∈ S` and `nb x b ∈ S`. -/
def internalLinks (nb : V → ι → V) (S : Finset V) : Finset (V × ι) :=
  (S ×ˢ Finset.univ).filter (fun p => nb p.1 p.2 ∈ S)

lemma mem_leavingLinks (nb : V → ι → V) (S : Finset V) (p : V × ι) :
    p ∈ leavingLinks nb S ↔ p.1 ∈ S ∧ nb p.1 p.2 ∉ S := by
  simp [leavingLinks]

lemma mem_internalLinks (nb : V → ι → V) (S : Finset V) (p : V × ι) :
    p ∈ internalLinks nb S ↔ p.1 ∈ S ∧ nb p.1 p.2 ∈ S := by
  simp [internalLinks]

/-- Rewriting the sum over `leavingLinks nb S` as a double sum over `x ∈ S` and `nb x b ∉ S`. -/
lemma sum_leavingLinks_eq_sum_filter (nb : V → ι → V) (S : Finset V) (G : V → ι → ℝ) :
    ∑ p ∈ leavingLinks nb S, G p.1 p.2 =
      ∑ x ∈ S, ∑ b ∈ Finset.univ.filter (fun b => nb x b ∉ S), G x b := by
  unfold leavingLinks
  rw [Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [← Finset.sum_filter]

/-- Rewriting the sum over `internalLinks nb S` as a double sum over `x ∈ S` and `nb x b ∈ S`. -/
lemma sum_internalLinks_eq_sum_filter (nb : V → ι → V) (S : Finset V) (G : V → ι → ℝ) :
    ∑ p ∈ internalLinks nb S, G p.1 p.2 =
      ∑ x ∈ S, ∑ b ∈ Finset.univ.filter (fun b => nb x b ∈ S), G x b := by
  unfold internalLinks
  rw [Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [← Finset.sum_filter]

/-- Split any sum over `x ∈ S, b : ι` into internal links plus leaving links. -/
lemma sum_split_internal_leaving (nb : V → ι → V) (S : Finset V) (G : V → ι → ℝ) :
    ∑ x ∈ S, ∑ b : ι, G x b =
      ∑ p ∈ internalLinks nb S, G p.1 p.2 + ∑ p ∈ leavingLinks nb S, G p.1 p.2 := by
  have hprod : ∑ x ∈ S, ∑ b : ι, G x b = ∑ p ∈ S ×ˢ (Finset.univ : Finset ι), G p.1 p.2 :=
    (Finset.sum_product (S) (Finset.univ : Finset ι) (fun p => G p.1 p.2)).symm
  rw [hprod]
  exact (Finset.sum_filter_add_sum_filter_not (S ×ˢ (Finset.univ : Finset ι))
    (fun p => nb p.1 p.2 ∈ S) (fun p => G p.1 p.2)).symm

/-- The link-reversal map `(x, b) ↦ (nb x b, rev x b)` preserves `internalLinks nb S` and is an
involution on it, so summing along reversed internal links leaves the sum unchanged. -/
lemma sum_internalLinks_rev (nb : V → ι → V) (rev : V → ι → ι)
    (h1 : ∀ x b, nb (nb x b) (rev x b) = x) (h2 : ∀ x b, rev (nb x b) (rev x b) = b)
    (S : Finset V) (G : V → ι → ℝ) :
    ∑ p ∈ internalLinks nb S, G (nb p.1 p.2) (rev p.1 p.2) =
      ∑ p ∈ internalLinks nb S, G p.1 p.2 := by
  refine Finset.sum_nbij' (fun p => (nb p.1 p.2, rev p.1 p.2))
    (fun p => (nb p.1 p.2, rev p.1 p.2)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    rw [mem_internalLinks] at hp ⊢
    exact ⟨hp.2, by rw [h1]; exact hp.1⟩
  · intro p hp
    rw [mem_internalLinks] at hp ⊢
    exact ⟨hp.2, by rw [h1]; exact hp.1⟩
  · intro p _
    ext <;> simp [h1, h2]
  · intro p _
    ext <;> simp [h1, h2]
  · intro p _; rfl

/-- Any antisymmetric link function (`J (nb x b) (rev x b) = - J x b`) sums to `0` over the
internal links of any finite set `S`. -/
lemma sum_internalLinks_antisymm_zero (nb : V → ι → V) (rev : V → ι → ι)
    (h1 : ∀ x b, nb (nb x b) (rev x b) = x) (h2 : ∀ x b, rev (nb x b) (rev x b) = b)
    (S : Finset V) (J : V → ι → ℝ) (hJ : ∀ x b, J (nb x b) (rev x b) = - J x b) :
    ∑ p ∈ internalLinks nb S, J p.1 p.2 = 0 := by
  have hrev := sum_internalLinks_rev nb rev h1 h2 S J
  have hneg : ∑ p ∈ internalLinks nb S, J (nb p.1 p.2) (rev p.1 p.2) =
      - ∑ p ∈ internalLinks nb S, J p.1 p.2 := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun p _ => hJ p.1 p.2)
  linarith

/-- **Discrete divergence theorem on any net:** for any antisymmetric link quantity `J` and any
finite set of places `S`, the net flux out of `S` across `leavingLinks nb S` equals the sum over
`x ∈ S` of the local divergence `∑ b, J x b`. -/
theorem net_divergence_theorem (nb : V → ι → V) (rev : V → ι → ι)
    (h1 : ∀ x b, nb (nb x b) (rev x b) = x) (h2 : ∀ x b, rev (nb x b) (rev x b) = b)
    (S : Finset V) (J : V → ι → ℝ) (hJ : ∀ x b, J (nb x b) (rev x b) = - J x b) :
    ∑ p ∈ leavingLinks nb S, J p.1 p.2 = ∑ x ∈ S, ∑ b : ι, J x b := by
  rw [sum_split_internal_leaving nb S J, sum_internalLinks_antisymm_zero nb rev h1 h2 S J hJ,
    zero_add]

end AbstractNet

/-! ## §2. Gauss's law for `BalanceWithSource` on an abstract net -/

section AbstractGauss

variable {V ι : Type*} [DecidableEq V] [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- Place-count (potential / discrete-Laplacian) flux leaving `x` along link `b`:
`count f x - count f (nb x b)`. -/
def countFlux (nb : V → ι → V) (f : V → ι → ℝ) (x : V) (b : ι) : ℝ :=
  count f x - count f (nb x b)

/-- Walker (link-current) flux leaving `x` along link `b`: walkers arriving at `nb x b` from `x`
minus walkers arriving at `x` from `nb x b`. -/
def walkerFlux (nb : V → ι → V) (rev : V → ι → ι) (f : V → ι → ℝ) (x : V) (b : ι) : ℝ :=
  f (nb x b) (rev x b) - f x b

/-- Total place-count flux leaving a finite set `S : Finset V` across `leavingLinks nb S`. -/
def totalCountFlux (nb : V → ι → V) (f : V → ι → ℝ) (S : Finset V) : ℝ :=
  ∑ p ∈ leavingLinks nb S, countFlux nb f p.1 p.2

/-- Total walker link-current flux leaving a finite set `S : Finset V` across `leavingLinks nb S`. -/
def totalWalkerFlux (nb : V → ι → V) (rev : V → ι → ι) (f : V → ι → ℝ) (S : Finset V) : ℝ :=
  ∑ p ∈ leavingLinks nb S, walkerFlux nb rev f p.1 p.2

/-- Effective discrete-Poisson source density at place `x` for link source `σ`, matching
`EinsteinAtRestFromTheShares.discrete_poisson`. -/
def poissonSource (nb : V → ι → V) (rev : V → ι → ι) (σ : V → ι → ℝ) (x : V) : ℝ :=
  (qq ι ^ 2 / 4) * ∑ b : ι, (σ x b + (1 - 4 / qq ι) * σ (nb x b) (rev x b))

lemma countFlux_antisymm (nb : V → ι → V) (rev : V → ι → ι)
    (h1 : ∀ x b, nb (nb x b) (rev x b) = x) (f : V → ι → ℝ) (x : V) (b : ι) :
    countFlux nb f (nb x b) (rev x b) = - countFlux nb f x b := by
  simp only [countFlux, h1]
  ring

lemma walkerFlux_antisymm (nb : V → ι → V) (rev : V → ι → ι)
    (h1 : ∀ x b, nb (nb x b) (rev x b) = x) (h2 : ∀ x b, rev (nb x b) (rev x b) = b)
    (f : V → ι → ℝ) (x : V) (b : ι) :
    walkerFlux nb rev f (nb x b) (rev x b) = - walkerFlux nb rev f x b := by
  simp only [walkerFlux, h1, h2]
  ring

/-- Local walker-current divergence at a single place `x` under `BalanceWithSource`: summing
`f (nb x b) (rev x b) - f x b` over all `b : ι` equals `∑ b, σ (nb x b) (rev x b)`. -/
theorem walker_divergence_at_place {nb : V → ι → V} {rev : V → ι → ι}
    (h1 : ∀ x b, nb (nb x b) (rev x b) = x) (h2 : ∀ x b, rev (nb x b) (rev x b) = b)
    {f σ : V → ι → ℝ} (hf : BalanceWithSource nb rev f σ) (x : V) :
    ∑ b : ι, walkerFlux nb rev f x b = ∑ b : ι, σ (nb x b) (rev x b) := by
  have hleave : ∀ b : ι, f (nb x b) (rev x b) =
      (∑ c : ι, f x c * T c b) + σ (nb x b) (rev x b) := by
    intro b
    have := hf (nb x b) (rev x b)
    simpa [h1 x b, h2 x b] using this
  have hsum_leave : ∑ b : ι, f (nb x b) (rev x b) =
      count f x + ∑ b : ι, σ (nb x b) (rev x b) := by
    simp_rw [hleave, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_comm]
    calc ∑ c : ι, ∑ b : ι, f x c * T c b
        = ∑ c : ι, f x c * ∑ b : ι, T c b := by
          refine Finset.sum_congr rfl (fun c _ => ?_)
          rw [← Finset.mul_sum]
      _ = ∑ c : ι, f x c * 1 := by
          refine Finset.sum_congr rfl (fun c _ => ?_)
          rw [T_row_sum c]
      _ = count f x := by simp [count]
  calc ∑ b : ι, walkerFlux nb rev f x b
      = ∑ b : ι, f (nb x b) (rev x b) - ∑ b : ι, f x b := by
        simp only [walkerFlux, Finset.sum_sub_distrib]
    _ = (count f x + ∑ b : ι, σ (nb x b) (rev x b)) - count f x := by
        rw [hsum_leave, count]
    _ = ∑ b : ι, σ (nb x b) (rev x b) := by ring

/-- Exact link-by-link relation between `walkerFlux` and `countFlux` under `BalanceWithSource`
for `q = card ι ≥ 3`:
`walkerFlux nb rev f x b = (2 / (q * (q - 2))) * countFlux nb f x b + (q / (2 * (q - 2))) * (σ (nb x b) (rev x b) - σ x b)`. -/
theorem walkerFlux_eq_countFlux_sub_source {nb : V → ι → V} {rev : V → ι → ι}
    (h1 : ∀ x b, nb (nb x b) (rev x b) = x) (h2 : ∀ x b, rev (nb x b) (rev x b) = b)
    (hq : 3 ≤ Fintype.card ι) {f σ : V → ι → ℝ} (hf : BalanceWithSource nb rev f σ)
    (x : V) (b : ι) :
    walkerFlux nb rev f x b =
      (2 / (qq ι * (qq ι - 2))) * countFlux nb f x b +
        (qq ι / (2 * (qq ι - 2))) * (σ (nb x b) (rev x b) - σ x b) := by
  have hq3 : (3 : ℝ) ≤ qq ι := by unfold qq; exact_mod_cast hq
  have hq0 : qq ι ≠ 0 := by linarith
  have hq2 : qq ι - 2 ≠ 0 := by linarith
  have hstep : ∀ y c,
      f y c = (1 - 4 / qq ι) * f (nb y c) (rev y c) + 4 / qq ι ^ 2 * count f (nb y c) + σ y c := by
    intro y c
    rw [hf y c]
    simp only [T_apply, mul_add, Finset.sum_add_distrib, count, Finset.mul_sum]
    congr 1
    congr 1
    · simp; ring
    · apply Finset.sum_congr rfl; intro d _; ring
  have e1 := hstep x b
  have e2 := hstep (nb x b) (rev x b)
  rw [h1 x b, h2 x b] at e2
  have hdiff : (2 - 4 / qq ι) * walkerFlux nb rev f x b =
      (4 / qq ι ^ 2) * countFlux nb f x b + (σ (nb x b) (rev x b) - σ x b) := by
    unfold walkerFlux countFlux
    linear_combination e2 - e1
  have hcoeff : 2 - 4 / qq ι = 2 * (qq ι - 2) / qq ι := by
    field_simp [hq0]; ring
  have hne : (2 * (qq ι - 2) / qq ι) ≠ 0 := by positivity
  rw [hcoeff] at hdiff
  calc walkerFlux nb rev f x b
      = ((4 / qq ι ^ 2) * countFlux nb f x b + (σ (nb x b) (rev x b) - σ x b)) /
          (2 * (qq ι - 2) / qq ι) := by
        rw [eq_div_iff hne]
        linear_combination hdiff
    _ = (2 / (qq ι * (qq ι - 2))) * countFlux nb f x b +
          (qq ι / (2 * (qq ι - 2))) * (σ (nb x b) (rev x b) - σ x b) := by
        field_simp [hq0, hq2]; ring

/-- **Gauss's law for place counts on any net (`q ≥ 3`):**
the sum of `countFlux` over the links leaving ANY finite set `S` equals the sum of
`poissonSource` inside `S`. -/
theorem net_gauss_count {nb : V → ι → V} {rev : V → ι → ι}
    (h1 : ∀ x b, nb (nb x b) (rev x b) = x) (h2 : ∀ x b, rev (nb x b) (rev x b) = b)
    (hq : 3 ≤ Fintype.card ι) {f σ : V → ι → ℝ} (hf : BalanceWithSource nb rev f σ)
    (S : Finset V) :
    totalCountFlux nb f S = ∑ x ∈ S, poissonSource nb rev σ x := by
  unfold totalCountFlux
  rw [net_divergence_theorem nb rev h1 h2 S (countFlux nb f) (countFlux_antisymm nb rev h1 f)]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  have hdiv : ∑ b : ι, countFlux nb f x b = qq ι * count f x - ∑ b : ι, count f (nb x b) := by
    simp only [countFlux, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rfl
  rw [hdiv]
  exact discrete_poisson h1 h2 hq hf x

/-- **Gauss's law for walker link currents on any net (`Nonempty ι`):**
the sum of `walkerFlux` over the links leaving ANY finite set `S` equals the sum of outgoing
link sources `σ (nb x b) (rev x b)` over `x ∈ S`. -/
theorem net_gauss_walker {nb : V → ι → V} {rev : V → ι → ι}
    (h1 : ∀ x b, nb (nb x b) (rev x b) = x) (h2 : ∀ x b, rev (nb x b) (rev x b) = b)
    {f σ : V → ι → ℝ} (hf : BalanceWithSource nb rev f σ) (S : Finset V) :
    totalWalkerFlux nb rev f S = ∑ x ∈ S, ∑ b : ι, σ (nb x b) (rev x b) := by
  unfold totalWalkerFlux
  rw [net_divergence_theorem nb rev h1 h2 S (walkerFlux nb rev f)
    (walkerFlux_antisymm nb rev h1 h2 f)]
  exact Finset.sum_congr rfl (fun x _ => walker_divergence_at_place h1 h2 hf x)

end AbstractGauss

/-! ## §3. Gauss's law on the tower's 8-link periodic box (`Place n`, `Dir`, `nbT n`, `revT n`) -/

section TowerGauss

variable (n : ℕ) [NeZero n]

/-- Directed links `(x, c) : Place n × Dir` leaving a finite set `S : Finset (Place n)`. -/
def towerLeavingLinks (S : Finset (Place n)) : Finset (Place n × Dir) :=
  leavingLinks (nbT n) S

/-- Directed links `(x, c) : Place n × Dir` internal to a finite set `S : Finset (Place n)`. -/
def towerInternalLinks (S : Finset (Place n)) : Finset (Place n × Dir) :=
  internalLinks (nbT n) S

/-- Directed `Link n` edges of `RuleInTimeOnLinks.towerNet n hn` leaving `S` (`src l ∈ S ∧ dst l ∉ S`). -/
def netLeavingLinks (hn : 2 ≤ n) (S : Finset (Place n)) : Finset (Link n) :=
  Finset.univ.filter (fun l => (towerNet n hn).src l ∈ S ∧ (towerNet n hn).dst l ∉ S)

/-- Any sum over `towerLeavingLinks n S` equals the exact same sum over `netLeavingLinks n hn S`
on `RuleInTimeOnLinks.towerNet n hn`. -/
theorem sum_towerLeavingLinks_eq_netLeavingLinks (hn : 2 ≤ n) (S : Finset (Place n))
    (G : Place n → Dir → ℝ) :
    ∑ p ∈ towerLeavingLinks n S, G p.1 p.2 =
      ∑ l ∈ netLeavingLinks n hn S, G l.2.2 (l.1, l.2.1) := by
  refine Finset.sum_nbij' (fun p => (p.2.1, p.2.2, p.1)) (fun l => (l.2.2, (l.1, l.2.1)))
    ?_ ?_ ?_ ?_ ?_
  · intro p hp
    rw [towerLeavingLinks, mem_leavingLinks] at hp
    rw [netLeavingLinks, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    simpa [towerNet, nbT] using hp
  · intro l hl
    rw [netLeavingLinks, Finset.mem_filter] at hl
    rw [towerLeavingLinks, mem_leavingLinks]
    simpa [towerNet, nbT] using hl.2
  · intro p _
    ext <;> simp
  · intro l _
    ext <;> simp
  · intro p _; rfl

/-- Effective discrete-Poisson source at `x : Place n` on the tower's 8-link net:
`16 * ∑ c : Dir, (σ x c + (1/2) * σ (nbT n x c) (revT n x c))`. -/
def towerPoissonSource (σ : Place n → Dir → ℝ) (x : Place n) : ℝ :=
  16 * ∑ c : Dir, (σ x c + (1 / 2) * σ (nbT n x c) (revT n x c))

lemma towerPoissonSource_eq (σ : Place n → Dir → ℝ) (x : Place n) :
    poissonSource (nbT n) (revT n) σ x = towerPoissonSource n σ x := by
  unfold poissonSource towerPoissonSource
  rw [qq_dir]
  norm_num

/-- Exact link-by-link relation between walker flux and count flux on the tower's net (`q = 8`):
`walkerFlux = (1/24) * countFlux + (2/3) * (σ_nb - σ)`. -/
theorem tower_walkerFlux_eq {f σ : Place n → Dir → ℝ}
    (hf : BalanceWithSource (nbT n) (revT n) f σ) (x : Place n) (c : Dir) :
    walkerFlux (nbT n) (revT n) f x c =
      (1 / 24) * countFlux (nbT n) f x c +
        (2 / 3) * (σ (nbT n x c) (revT n x c) - σ x c) := by
  have h := walkerFlux_eq_countFlux_sub_source (nbT_nbT n) (revT_revT n)
    (by rw [card_dir]; norm_num) hf x c
  rw [qq_dir] at h
  norm_num at h ⊢
  exact h

/-- **Gauss's law for place counts on the tower's net (`Place n`, `nbT n`):**
for any `f, σ` in `BalanceWithSource (nbT n) (revT n) f σ` and ANY finite set `S : Finset (Place n)`,
the net count flux out of `S` across `towerLeavingLinks n S` equals `∑ x ∈ S, towerPoissonSource n σ x`. -/
theorem tower_gauss_count {f σ : Place n → Dir → ℝ}
    (hf : BalanceWithSource (nbT n) (revT n) f σ) (S : Finset (Place n)) :
    totalCountFlux (nbT n) f S = ∑ x ∈ S, towerPoissonSource n σ x := by
  rw [net_gauss_count (nbT_nbT n) (revT_revT n) (by rw [card_dir]; norm_num) hf S]
  exact Finset.sum_congr rfl (fun x _ => towerPoissonSource_eq n σ x)

/-- **Gauss's law for walker link currents on the tower's net (`Place n`, `nbT n`):**
the net walker flux out of ANY finite set `S : Finset (Place n)` across `towerLeavingLinks n S`
equals `∑ x ∈ S, ∑ c : Dir, σ (nbT n x c) (revT n x c)`. -/
theorem tower_gauss_walker {f σ : Place n → Dir → ℝ}
    (hf : BalanceWithSource (nbT n) (revT n) f σ) (S : Finset (Place n)) :
    totalWalkerFlux (nbT n) (revT n) f S =
      ∑ x ∈ S, ∑ c : Dir, σ (nbT n x c) (revT n x c) :=
  net_gauss_walker (nbT_nbT n) (revT_revT n) hf S

/-- Exact decomposition of the total `towerPoissonSource` over `S` into internal links of `S`
(weight `24`) plus incoming and outgoing boundary links across `∂S` (weights `16` and `8`), and
of the outgoing link source `∑ x ∈ S, ∑ c, σ (nbT n x c) (revT n x c)`. -/
theorem tower_source_internal_boundary (σ : Place n → Dir → ℝ) (S : Finset (Place n)) :
    (∑ x ∈ S, towerPoissonSource n σ x =
      24 * ∑ p ∈ towerInternalLinks n S, σ p.1 p.2 +
        16 * ∑ p ∈ towerLeavingLinks n S, σ p.1 p.2 +
        8 * ∑ p ∈ towerLeavingLinks n S, σ (nbT n p.1 p.2) (revT n p.1 p.2)) ∧
    (∑ x ∈ S, ∑ c : Dir, σ (nbT n x c) (revT n x c) =
      ∑ p ∈ towerInternalLinks n S, σ p.1 p.2 +
        ∑ p ∈ towerLeavingLinks n S, σ (nbT n p.1 p.2) (revT n p.1 p.2)) := by
  have hsplit1 := sum_split_internal_leaving (nbT n) S σ
  have hsplit2 := sum_split_internal_leaving (nbT n) S (fun x c => σ (nbT n x c) (revT n x c))
  have hrev := sum_internalLinks_rev (nbT n) (revT n) (nbT_nbT n) (revT_revT n) S σ
  change ∑ x ∈ S, ∑ c : Dir, σ x c =
      ∑ p ∈ towerInternalLinks n S, σ p.1 p.2 + ∑ p ∈ towerLeavingLinks n S, σ p.1 p.2 at hsplit1
  change ∑ x ∈ S, ∑ c : Dir, σ (nbT n x c) (revT n x c) =
      ∑ p ∈ towerInternalLinks n S, σ (nbT n p.1 p.2) (revT n p.1 p.2) +
        ∑ p ∈ towerLeavingLinks n S, σ (nbT n p.1 p.2) (revT n p.1 p.2) at hsplit2
  change ∑ p ∈ towerInternalLinks n S, σ (nbT n p.1 p.2) (revT n p.1 p.2) =
      ∑ p ∈ towerInternalLinks n S, σ p.1 p.2 at hrev
  rw [hrev] at hsplit2
  refine ⟨?_, hsplit2⟩
  have hps : ∑ x ∈ S, towerPoissonSource n σ x =
      16 * (∑ x ∈ S, ∑ c : Dir, σ x c) +
        8 * (∑ x ∈ S, ∑ c : Dir, σ (nbT n x c) (revT n x c)) := by
    simp only [towerPoissonSource, ← Finset.mul_sum]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  rw [hsplit1, hsplit2] at hps
  linarith

/-- **Interior-supported source simplification:** when `σ` vanishes on all boundary links crossing
`∂S` (both inward and outward), `totalCountFlux` is `24 * ∑ x ∈ S, ∑ c, σ x c` and
`totalWalkerFlux` is `∑ x ∈ S, ∑ c, σ x c` (so `totalCountFlux = 24 * totalWalkerFlux`). -/
theorem tower_gauss_interior_source {f σ : Place n → Dir → ℝ}
    (hf : BalanceWithSource (nbT n) (revT n) f σ) (S : Finset (Place n))
    (hbdry : ∀ p ∈ towerLeavingLinks n S, σ p.1 p.2 = 0 ∧ σ (nbT n p.1 p.2) (revT n p.1 p.2) = 0) :
    totalCountFlux (nbT n) f S = 24 * ∑ x ∈ S, ∑ c : Dir, σ x c ∧
      totalWalkerFlux (nbT n) (revT n) f S = ∑ x ∈ S, ∑ c : Dir, σ x c ∧
      totalCountFlux (nbT n) f S = 24 * totalWalkerFlux (nbT n) (revT n) f S := by
  have ⟨hs1, hs2⟩ := tower_source_internal_boundary n σ S
  have hL1 : ∑ p ∈ towerLeavingLinks n S, σ p.1 p.2 = 0 :=
    Finset.sum_eq_zero (fun p hp => (hbdry p hp).1)
  have hL2 : ∑ p ∈ towerLeavingLinks n S, σ (nbT n p.1 p.2) (revT n p.1 p.2) = 0 :=
    Finset.sum_eq_zero (fun p hp => (hbdry p hp).2)
  have hsplit := sum_split_internal_leaving (nbT n) S σ
  change ∑ x ∈ S, ∑ c : Dir, σ x c =
      ∑ p ∈ towerInternalLinks n S, σ p.1 p.2 + ∑ p ∈ towerLeavingLinks n S, σ p.1 p.2 at hsplit
  rw [hL1, add_zero] at hsplit
  rw [hL1] at hs1
  rw [hL2] at hs1 hs2
  rw [tower_gauss_count n hf S, tower_gauss_walker n hf S, hs1, hs2, ← hsplit]
  refine ⟨by ring, by ring, by ring⟩

/-- **No charge, no flux:** if `σ` vanishes on links at every place in `S` and its outgoing
neighbours, both `totalCountFlux` and `totalWalkerFlux` out of `S` vanish. -/
theorem tower_gauss_no_source {f σ : Place n → Dir → ℝ}
    (hf : BalanceWithSource (nbT n) (revT n) f σ) (S : Finset (Place n))
    (hzero : ∀ x ∈ S, ∀ c : Dir, σ x c = 0 ∧ σ (nbT n x c) (revT n x c) = 0) :
    totalCountFlux (nbT n) f S = 0 ∧ totalWalkerFlux (nbT n) (revT n) f S = 0 := by
  rw [tower_gauss_count n hf S, tower_gauss_walker n hf S]
  constructor
  · refine Finset.sum_eq_zero (fun x hx => ?_)
    unfold towerPoissonSource
    rw [Finset.sum_eq_zero (fun c _ => by rw [(hzero x hx c).1, (hzero x hx c).2]; ring)]
    ring
  · refine Finset.sum_eq_zero (fun x hx => Finset.sum_eq_zero (fun c _ => (hzero x hx c).2))

/-- **Two-species / potential Gauss law on the tower's net:** for ticks `ft` and bits `fh`
satisfying `BalanceWithSource (nbT n) (revT n)` with sources `σt, σh` and `lam ≠ 0`, the flux of
`U := Physics.potential lam (count ft) (count fh)` across `towerLeavingLinks n S` equals
`(1 / lam) * ∑ x ∈ S, (towerPoissonSource n σh x - towerPoissonSource n σt x)`. -/
theorem tower_gauss_potential {lam : ℝ} (hlam : lam ≠ 0)
    {ft fh σt σh : Place n → Dir → ℝ}
    (hft : BalanceWithSource (nbT n) (revT n) ft σt)
    (hfh : BalanceWithSource (nbT n) (revT n) fh σh) (S : Finset (Place n)) :
    ∑ p ∈ towerLeavingLinks n S,
        (TopDown.Statics.Rule.PairBridgeFromWalkers.potential lam (count ft) (count fh) p.1 -
          TopDown.Statics.Rule.PairBridgeFromWalkers.potential lam (count ft) (count fh) (nbT n p.1 p.2)) =
      (1 / lam) * ∑ x ∈ S, (towerPoissonSource n σh x - towerPoissonSource n σt x) := by
  have hpot : ∀ x c,
      TopDown.Statics.Rule.PairBridgeFromWalkers.potential lam (count ft) (count fh) x -
        TopDown.Statics.Rule.PairBridgeFromWalkers.potential lam (count ft) (count fh) (nbT n x c) =
      (1 / lam) * (countFlux (nbT n) fh x c - countFlux (nbT n) ft x c) := by
    intro x c
    simp only [TopDown.Statics.Rule.PairBridgeFromWalkers.potential, countFlux]
    field_simp [hlam]
    ring
  calc ∑ p ∈ towerLeavingLinks n S,
          (TopDown.Statics.Rule.PairBridgeFromWalkers.potential lam (count ft) (count fh) p.1 -
            TopDown.Statics.Rule.PairBridgeFromWalkers.potential lam (count ft) (count fh) (nbT n p.1 p.2))
      = ∑ p ∈ towerLeavingLinks n S,
          ((1 / lam) * (countFlux (nbT n) fh p.1 p.2 - countFlux (nbT n) ft p.1 p.2)) := by
        exact Finset.sum_congr rfl (fun p _ => hpot p.1 p.2)
    _ = (1 / lam) * (totalCountFlux (nbT n) fh S - totalCountFlux (nbT n) ft S) := by
        rw [← Finset.mul_sum, Finset.sum_sub_distrib]
        rfl
    _ = (1 / lam) * ∑ x ∈ S, (towerPoissonSource n σh x - towerPoissonSource n σt x) := by
        rw [tower_gauss_count n hfh S, tower_gauss_count n hft S, Finset.sum_sub_distrib]

/-- **Singleton and whole-box specializations:**
1. For `hn : 2 ≤ n` and any single place `x₀ : Place n`, every link `(x₀, c)` leaves `{x₀}`
   (by `step_ne n hn`), so `totalCountFlux (nbT n) f {x₀} = ∑ c, (count f x₀ - count f (nbT n x₀ c)) = towerPoissonSource n σ x₀`.
2. For `S = Finset.univ`, `towerLeavingLinks n Finset.univ = ∅`, so both fluxes out of `Place n`
   vanish and the total source over the periodic box is `0` (`tower_discrete_poisson.2`). -/
theorem tower_gauss_singleton_and_univ (hn : 2 ≤ n) {f σ : Place n → Dir → ℝ}
    (hf : BalanceWithSource (nbT n) (revT n) f σ) (x₀ : Place n) :
    (totalCountFlux (nbT n) f {x₀} =
        ∑ c : Dir, (count f x₀ - count f (nbT n x₀ c)) ∧
      totalCountFlux (nbT n) f {x₀} = towerPoissonSource n σ x₀ ∧
      totalWalkerFlux (nbT n) (revT n) f {x₀} = ∑ c : Dir, σ (nbT n x₀ c) (revT n x₀ c)) ∧
    (towerLeavingLinks n Finset.univ = ∅ ∧
      ∑ x : Place n, towerPoissonSource n σ x = 0 ∧
      ∑ x : Place n, ∑ c : Dir, σ (nbT n x c) (revT n x c) = 0) := by
  have hne : ∀ c : Dir, nbT n x₀ c ≠ x₀ := by
    intro c hc
    have hstep : step n c.2 c.1 = 0 := by
      have : x₀ + step n c.2 c.1 = x₀ + 0 := by simpa [nbT] using hc
      exact add_left_cancel this
    exact step_ne n hn c.2 c.1 hstep
  have hsing : totalCountFlux (nbT n) f {x₀} = ∑ c : Dir, (count f x₀ - count f (nbT n x₀ c)) := by
    unfold totalCountFlux
    rw [sum_leavingLinks_eq_sum_filter, Finset.sum_singleton]
    have hfilt : Finset.univ.filter (fun c : Dir => nbT n x₀ c ∉ ({x₀} : Finset (Place n))) =
        Finset.univ := by
      ext c
      simp [hne c]
    rw [hfilt]
    rfl
  have huniv_empty : towerLeavingLinks n Finset.univ = ∅ := by
    ext p
    simp [towerLeavingLinks, mem_leavingLinks]
  have hzero1 : ∑ x : Place n, towerPoissonSource n σ x = 0 := by
    have hg := tower_gauss_count n hf Finset.univ
    unfold totalCountFlux at hg
    change ∑ p ∈ towerLeavingLinks n Finset.univ, countFlux (nbT n) f p.1 p.2 = _ at hg
    rw [huniv_empty, Finset.sum_empty] at hg
    exact hg.symm
  have hzero2 : ∑ x : Place n, ∑ c : Dir, σ (nbT n x c) (revT n x c) = 0 := by
    have hg := tower_gauss_walker n hf Finset.univ
    unfold totalWalkerFlux at hg
    change ∑ p ∈ towerLeavingLinks n Finset.univ, walkerFlux (nbT n) (revT n) f p.1 p.2 = _ at hg
    rw [huniv_empty, Finset.sum_empty] at hg
    exact hg.symm
  refine ⟨⟨hsing, ?_, ?_⟩, ⟨huniv_empty, hzero1, hzero2⟩⟩
  · simpa using tower_gauss_count n hf {x₀}
  · simpa using tower_gauss_walker n hf {x₀}

/-- **Constructive nontrivial witness (`2 ≤ n`):**
on `Place n`, the link state `f₀ x _ = if x = 0 then 1/8 else 0` with its exact balance source
`σ₀ x c = f₀ x c - ∑ d, f₀ (nbT n x c) d * T d (revT n x c)` satisfies `BalanceWithSource`, and
for `S = {0}` has nonzero fluxes `totalCountFlux = 8` and `totalWalkerFlux = -1`, matching the
enclosed sources `towerPoissonSource = 8` and `∑ c, σ₀ (nbT n 0 c) (revT n 0 c) = -1`. -/
theorem tower_gauss_nontrivial_witness (hn : 2 ≤ n) :
    let f₀ : Place n → Dir → ℝ := fun x _ => if x = 0 then 1 / 8 else 0
    let σ₀ : Place n → Dir → ℝ := fun x c => f₀ x c - ∑ d, f₀ (nbT n x c) d * T d (revT n x c)
    BalanceWithSource (nbT n) (revT n) f₀ σ₀ ∧
      totalCountFlux (nbT n) f₀ {0} = 8 ∧
      ∑ x ∈ ({0} : Finset (Place n)), towerPoissonSource n σ₀ x = 8 ∧
      totalWalkerFlux (nbT n) (revT n) f₀ {0} = -1 ∧
      ∑ x ∈ ({0} : Finset (Place n)), ∑ c : Dir, σ₀ (nbT n x c) (revT n x c) = -1 := by
  intro f₀ σ₀
  have hf₀ : BalanceWithSource (nbT n) (revT n) f₀ σ₀ := by
    intro x c
    simp [σ₀]
  have hnb0 : ∀ c : Dir, nbT n 0 c ≠ 0 := by
    intro c hc
    have hstep : step n c.2 c.1 = 0 := by
      have : (0 : Place n) + step n c.2 c.1 = 0 + 0 := by simpa [nbT] using hc
      exact add_left_cancel this
    exact step_ne n hn c.2 c.1 hstep
  have hcount0 : count f₀ 0 = 1 := by
    simp [count, f₀]
  have hcount_nb : ∀ c : Dir, count f₀ (nbT n 0 c) = 0 := by
    intro c
    simp [count, f₀, hnb0 c]
  have hsing := (tower_gauss_singleton_and_univ n hn hf₀ 0).1
  have hcf : totalCountFlux (nbT n) f₀ {0} = 8 := by
    rw [hsing.1]
    simp_rw [hcount0, hcount_nb]
    simp
  have hps : ∑ x ∈ ({0} : Finset (Place n)), towerPoissonSource n σ₀ x = 8 := by
    rw [← tower_gauss_count n hf₀ {0}, hcf]
  have hwf : totalWalkerFlux (nbT n) (revT n) f₀ {0} = -1 := by
    unfold totalWalkerFlux
    rw [sum_leavingLinks_eq_sum_filter, Finset.sum_singleton]
    have hfilt : Finset.univ.filter (fun c : Dir => nbT n 0 c ∉ ({0} : Finset (Place n))) =
        Finset.univ := by
      ext c
      simp [hnb0 c]
    rw [hfilt]
    have hterm : ∀ c : Dir, walkerFlux (nbT n) (revT n) f₀ 0 c = -(1 / 8 : ℝ) := by
      intro c
      simp [walkerFlux, f₀, hnb0 c]
    simp_rw [hterm]
    simp
  have hws : ∑ x ∈ ({0} : Finset (Place n)), ∑ c : Dir, σ₀ (nbT n x c) (revT n x c) = -1 := by
    rw [← tower_gauss_walker n hf₀ {0}, hwf]
  exact ⟨hf₀, hcf, hps, hwf, hws⟩

end TowerGauss

/-! ## §4. Collecting theorem -/

/-- **Gauss's law on the tower's net (`CRY-105`).**
For any periodic box size `n ≥ 2`, any link counts `f` and link source `σ` in balance
(`BalanceWithSource (nbT n) (revT n) f σ`), and ANY finite set of places `S : Finset (Place n)`:
1. The place-count flux across the links leaving `S` (`towerLeavingLinks n S`, equal to the
   `RuleInTimeOnLinks.towerNet n hn` boundary links `netLeavingLinks n hn S`) equals the total
   effective Poisson source inside `S`:
   `totalCountFlux (nbT n) f S = ∑ x ∈ S, towerPoissonSource n σ x`.
2. The walker link-current flux across the links leaving `S` equals the total outgoing link
   source inside `S`:
   `totalWalkerFlux (nbT n) (revT n) f S = ∑ x ∈ S, ∑ c : Dir, σ (nbT n x c) (revT n x c)`.
3. Every link `(x, c)` satisfies the exact identity
   `walkerFlux (nbT n) (revT n) f x c = (1/24) * countFlux (nbT n) f x c + (2/3) * (σ (nbT n x c) (revT n x c) - σ x c)`.
4. When `σ` vanishes on boundary links crossing `∂S`, `totalCountFlux = 24 * ∑ x ∈ S, ∑ c, σ x c`
   and `totalWalkerFlux = ∑ x ∈ S, ∑ c, σ x c`.
5. For two species (`ft, fh` in `BalanceWithSource` with sources `σt, σh`, `lam ≠ 0`), the flux of
   `Physics.potential lam (count ft) (count fh)` across `towerLeavingLinks n S` equals
   `(1 / lam) * ∑ x ∈ S, (towerPoissonSource n σh x - towerPoissonSource n σt x)`.
6. Over the whole closed box `S = Finset.univ`, `towerLeavingLinks n Finset.univ = ∅` and the
   total source vanishes. -/
theorem gauss_on_the_net (n : ℕ) [NeZero n] (hn : 2 ≤ n)
    (f σ : Place n → Dir → ℝ) (hf : BalanceWithSource (nbT n) (revT n) f σ)
    (S : Finset (Place n)) :
    (totalCountFlux (nbT n) f S =
        ∑ l ∈ netLeavingLinks n hn S, countFlux (nbT n) f l.2.2 (l.1, l.2.1) ∧
      totalCountFlux (nbT n) f S = ∑ x ∈ S, towerPoissonSource n σ x) ∧
    (totalWalkerFlux (nbT n) (revT n) f S =
        ∑ l ∈ netLeavingLinks n hn S, walkerFlux (nbT n) (revT n) f l.2.2 (l.1, l.2.1) ∧
      totalWalkerFlux (nbT n) (revT n) f S =
        ∑ x ∈ S, ∑ c : Dir, σ (nbT n x c) (revT n x c)) ∧
    (∀ x c, walkerFlux (nbT n) (revT n) f x c =
      (1 / 24) * countFlux (nbT n) f x c +
        (2 / 3) * (σ (nbT n x c) (revT n x c) - σ x c)) ∧
    ((∀ p ∈ towerLeavingLinks n S, σ p.1 p.2 = 0 ∧ σ (nbT n p.1 p.2) (revT n p.1 p.2) = 0) →
      totalCountFlux (nbT n) f S = 24 * ∑ x ∈ S, ∑ c : Dir, σ x c ∧
      totalWalkerFlux (nbT n) (revT n) f S = ∑ x ∈ S, ∑ c : Dir, σ x c) ∧
    (∀ (lam : ℝ), lam ≠ 0 → ∀ (ft fh σt σh : Place n → Dir → ℝ),
      BalanceWithSource (nbT n) (revT n) ft σt →
      BalanceWithSource (nbT n) (revT n) fh σh →
      ∑ p ∈ towerLeavingLinks n S,
          (TopDown.Statics.Rule.PairBridgeFromWalkers.potential lam (count ft) (count fh) p.1 -
            TopDown.Statics.Rule.PairBridgeFromWalkers.potential lam (count ft) (count fh) (nbT n p.1 p.2)) =
        (1 / lam) * ∑ x ∈ S, (towerPoissonSource n σh x - towerPoissonSource n σt x)) ∧
    (towerLeavingLinks n Finset.univ = ∅ ∧
      ∑ x : Place n, towerPoissonSource n σ x = 0 ∧
      ∑ x : Place n, ∑ c : Dir, σ (nbT n x c) (revT n x c) = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨sum_towerLeavingLinks_eq_netLeavingLinks n hn S (countFlux (nbT n) f),
      tower_gauss_count n hf S⟩
  · exact ⟨sum_towerLeavingLinks_eq_netLeavingLinks n hn S (walkerFlux (nbT n) (revT n) f),
      tower_gauss_walker n hf S⟩
  · intro x c; exact tower_walkerFlux_eq n hf x c
  · intro hbdry
    have h := tower_gauss_interior_source n hf S hbdry
    exact ⟨h.1, h.2.1⟩
  · intro lam hlam ft fh σt σh hft hfh
    exact tower_gauss_potential n hlam hft hfh S
  · exact (tower_gauss_singleton_and_univ n hn hf 0).2

#print axioms gauss_on_the_net

end

end Mixed.Gravity.GaussOnTheNet
