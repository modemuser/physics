import Mathlib
import Physics.SpaceTime.RuleInTimeOnLinks
import Physics.SpaceTime.SumOverPathsOnLinks

/-!
# Two slits on the model's own net

**Records:** CRY-169, CRY-817
**Shows:**
- On the model's tick `W = scatter (chain Net n hn) 8` (real amounts on links), a *screen* at tick `s` is a set of links; two disjoint sets of links `S₁, S₂` are the slits. Cut the state `g = W^s f₀` to `S` (amounts on all other links set to `0`: the wall absorbs) and evolve `m` more ticks (`t = s + m`).
- `two_slits_on_the_net` (a): `A_{S₁∪S₂}(l) = A_{S₁}(l) + A_{S₂}(l)` for every link `l`, and the same for the place amounts `p`; hence `A_{12}² = A₁² + A₂² + 2 A₁ A₂` (links and places);
- (b) closing a slit removes the cross term: `A_∅ = 0`, so `A_{S₁∪∅}² = A₁²`;
- (c) `A_{S}(l) = Σ_{j∈S} (K^m) l j · g j`, and for `m = k+1` the entry `(K^(k+1)) l j` is the sum over chains of links `j → q₀ → … → q_{k-1} → l` of the product of the kernel entries (`wt`, the proven sum over paths); so the cross term `2 A₁ A₂` is the double sum over pairs of chains, one from a link of `S₁` and one.
- `two_slits_witness`: on the box `n = 4`, source one link `l₀`, state `g = W¹ (e_{l₀})`, slits the single links `a = (0,+,0)` and `b = (1,+,0)`, `m = 2` further ticks: at the link `(1,−,e₀+e₁)` the cross term is `2 A₁ A₂ = -6/4096 < 0` and at `(2,+,e₀+e₁)` it is `2 A₁ A₂ = 2/4096 > 0` (fringes).
**Does not show:**
- Born's rule (the square as intensity is CRY-777); a far-field fringe formula or a fringe spacing in terms of path difference; a physical wall (the cut is put in: amounts outside the slits are set to zero by hand); that a chain touching both slits is excluded (it is not: chains may pass either slit only at the screen.
**Rests on:** none (mathematics only)
-/

namespace Physics.SpaceTime.TwoSlitsOnTheNet

open Finset Matrix Physics.Util.FiniteNet Physics.SpaceTime.RuleInTimeOnLinks
  Physics.SpaceTime.SumOverPathsOnLinks

set_option linter.unusedSectionVars false

variable (n : ℕ) [NeZero n] (hn : 2 ≤ n)

/-- Cut a link state to the links of `S` (the wall absorbs the rest). -/
def cut (S : Finset (Link n)) (g : Link n → ℝ) : Link n → ℝ :=
  fun j => if j ∈ S then g j else 0

/-- The amount at link `l`, `m` ticks after the screen, from a state cut to `S`. -/
noncomputable def amt (S : Finset (Link n)) (g : Link n → ℝ) (m : ℕ) (l : Link n) : ℝ :=
  ((scatter (towerNet n hn) 8)^[m] (cut n S g)) l

/-- The place amount likewise. -/
noncomputable def pamt (S : Finset (Link n)) (g : Link n → ℝ) (m : ℕ) (v : Place n) : ℝ :=
  (towerNet n hn).p ((scatter (towerNet n hn) 8)^[m] (cut n S g)) v

lemma cut_union (S₁ S₂ : Finset (Link n)) (h : Disjoint S₁ S₂) (g : Link n → ℝ) :
    cut n (S₁ ∪ S₂) g = cut n S₁ g + cut n S₂ g := by
  funext j
  simp only [cut, Pi.add_apply, Finset.mem_union]
  by_cases h1 : j ∈ S₁
  · have h2 : j ∉ S₂ := Finset.disjoint_left.mp h h1
    simp [h1, h2]
  · by_cases h2 : j ∈ S₂ <;> simp [h1, h2]

lemma cut_empty (g : Link n → ℝ) : cut n ∅ g = 0 := by
  funext j; simp [cut]

lemma amt_eq_sum (S : Finset (Link n)) (g : Link n → ℝ) (m : ℕ) (l : Link n) :
    amt n hn S g m l = ∑ j ∈ S, (K n hn ^ m) l j * g j := by
  unfold amt
  rw [tower_iterate_eq_pow n hn m]
  simp only [Matrix.mulVec, dotProduct, cut, mul_ite, mul_zero, Finset.sum_ite_mem,
    Finset.univ_inter]

lemma amt_union (S₁ S₂ : Finset (Link n)) (h : Disjoint S₁ S₂) (g : Link n → ℝ) (m : ℕ)
    (l : Link n) :
    amt n hn (S₁ ∪ S₂) g m l = amt n hn S₁ g m l + amt n hn S₂ g m l := by
  unfold amt
  rw [cut_union n S₁ S₂ h, tower_iterate_eq_pow, tower_iterate_eq_pow, tower_iterate_eq_pow,
    Matrix.mulVec_add]
  rfl

lemma pamt_union (S₁ S₂ : Finset (Link n)) (h : Disjoint S₁ S₂) (g : Link n → ℝ) (m : ℕ)
    (v : Place n) :
    pamt n hn (S₁ ∪ S₂) g m v = pamt n hn S₁ g m v + pamt n hn S₂ g m v := by
  unfold pamt Net.p
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  have := amt_union n hn S₁ S₂ h g m e
  simpa [amt] using this

lemma amt_empty (g : Link n → ℝ) (m : ℕ) (l : Link n) : amt n hn ∅ g m l = 0 := by
  unfold amt
  rw [cut_empty, tower_iterate_eq_pow]
  simp

/-- **Two slits on the tower's net.** For any initial state `f₀`, screen tick `s`, disjoint slit
sets `S₁, S₂` of links of `towerNet n hn`, `m` ticks after the screen, every link `l`, every
place `v`:
(1) the amount with both slits open is the sum of the amounts with one open;
(2) the square is `A₁² + A₂² + 2 A₁ A₂`, likewise at places;
(3) closing slit 2 leaves `A₁²` (the cross term goes with it);
(4) with `g = W^s f₀`, `A_i(l) = Σ_{j∈S_i} (K^m) l j · g j`;
(5) for `m = k+1`, `A_i(l) = Σ_{j∈S_i} Σ_{q : Fin k → Link} wt K k l q j · g j`, and the cross
term `A₁ A₂` is the double sum over `j∈S₁`, `j'∈S₂`, and pairs of chains `q, q'` of
`wt q j · wt q' j' · g j · g j'`. -/
theorem two_slits_on_the_net (f₀ : Link n → ℝ) (s m : ℕ) (S₁ S₂ : Finset (Link n))
    (h : Disjoint S₁ S₂) (l : Link n) (v : Place n) :
    let g := (scatter (towerNet n hn) 8)^[s] f₀
    amt n hn (S₁ ∪ S₂) g m l = amt n hn S₁ g m l + amt n hn S₂ g m l ∧
    pamt n hn (S₁ ∪ S₂) g m v = pamt n hn S₁ g m v + pamt n hn S₂ g m v ∧
    (amt n hn (S₁ ∪ S₂) g m l) ^ 2 =
      (amt n hn S₁ g m l) ^ 2 + (amt n hn S₂ g m l) ^ 2 +
        2 * (amt n hn S₁ g m l * amt n hn S₂ g m l) ∧
    (pamt n hn (S₁ ∪ S₂) g m v) ^ 2 =
      (pamt n hn S₁ g m v) ^ 2 + (pamt n hn S₂ g m v) ^ 2 +
        2 * (pamt n hn S₁ g m v * pamt n hn S₂ g m v) ∧
    (amt n hn (S₁ ∪ ∅) g m l) ^ 2 = (amt n hn S₁ g m l) ^ 2 ∧
    amt n hn ∅ g m l = 0 ∧
    amt n hn S₁ g m l = ∑ j ∈ S₁, (K n hn ^ m) l j * g j ∧
    amt n hn S₂ g m l = ∑ j ∈ S₂, (K n hn ^ m) l j * g j ∧
    (∀ k, m = k + 1 →
      amt n hn S₁ g m l = ∑ j ∈ S₁, ∑ q : Fin k → Link n, wt (K n hn) k l q j * g j ∧
      amt n hn S₂ g m l = ∑ j ∈ S₂, ∑ q : Fin k → Link n, wt (K n hn) k l q j * g j ∧
      amt n hn S₁ g m l * amt n hn S₂ g m l =
        ∑ j ∈ S₁, ∑ j' ∈ S₂, ∑ q : Fin k → Link n, ∑ q' : Fin k → Link n,
          (wt (K n hn) k l q j * wt (K n hn) k l q' j') * (g j * g j')) := by
  intro g
  have hA := amt_union n hn S₁ S₂ h g m l
  have hP := pamt_union n hn S₁ S₂ h g m v
  have hE := amt_empty n hn g m l
  have e1 := amt_eq_sum n hn S₁ g m l
  have e2 := amt_eq_sum n hn S₂ g m l
  refine ⟨hA, hP, ?_, ?_, ?_, hE, e1, e2, ?_⟩
  · rw [hA]; ring
  · rw [hP]; ring
  · have := amt_union n hn S₁ ∅ (Finset.disjoint_empty_right _) g m l
    rw [this, hE]; simp
  · intro k hk
    subst hk
    have p1 : ∀ S : Finset (Link n), amt n hn S g (k + 1) l =
        ∑ j ∈ S, ∑ q : Fin k → Link n, wt (K n hn) k l q j * g j := by
      intro S
      rw [amt_eq_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [pow_succ_apply_eq_sum_paths, Finset.sum_mul]
    refine ⟨p1 S₁, p1 S₂, ?_⟩
    rw [p1 S₁, p1 S₂, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    refine Finset.sum_congr rfl (fun j' _ => ?_)
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    refine Finset.sum_congr rfl (fun q' _ => ?_)
    ring

/-! ### The witness: fringes on the box `n = 4` -/

section Witness

abbrev P4 := Place 4

def e0 : P4 := ![1, 0, 0, 0]
def e1 : P4 := ![0, 1, 0, 0]

lemma h4 : 2 ≤ 4 := by norm_num

/-- The source link, arriving at the origin. -/
def l0 : Link 4 := (0, true, -e0)
/-- slit a, slit b: links leaving the origin. -/
def la : Link 4 := (0, true, 0)
def lb : Link 4 := (1, true, 0)
/-- the two middle links: `a` then `qa` arrives at `e0+e1`; `b` then `qb` likewise. -/
def qa : Link 4 := (1, true, e0)
def qb : Link 4 := (0, true, e1)

lemma step_unique1 : ∀ (c : Fin 4 × Bool), step 4 c.2 c.1 = ei 4 1 → c = (1, true) := by
  decide
lemma step_unique0 : ∀ (c : Fin 4 × Bool), step 4 c.2 c.1 = ei 4 0 → c = (0, true) := by
  decide

lemma e0_eq : e0 = ei 4 0 := by decide
lemma e1_eq : e1 = ei 4 1 := by decide

lemma K2_single (l j q0 : Link 4)
    (hu : ∀ q : Link 4, Ok 4 h4 l q → Ok 4 h4 q j → q = q0) :
    (K 4 h4 ^ 2) l j = K 4 h4 l q0 * K 4 h4 q0 j := by
  rw [pow_two, Matrix.mul_apply]
  refine Finset.sum_eq_single q0 (fun q _ hq => ?_) (fun h => absurd (Finset.mem_univ _) h)
  rw [K_entry 4 h4 l q, K_entry 4 h4 q j]
  by_cases h1 : Ok 4 h4 l q
  · by_cases h2 : Ok 4 h4 q j
    · exact absurd (hu q h1 h2) hq
    · simp [h2]
  · simp [h1]

lemma K2_a (l : Link 4) (hl : l.2.2 = e0 + e1) :
    (K 4 h4 ^ 2) l la = K 4 h4 l qa * K 4 h4 qa la := by
  apply K2_single
  rintro ⟨i, b, x⟩ h1 h2
  have h1' : x + step 4 b i = l.2.2 := h1
  have h2' : (0 : P4) + step 4 true 0 = x := h2
  have hx : x = e0 := by
    rw [← h2', zero_add, e0_eq]; rfl
  rw [hl, hx] at h1'
  have : step 4 b i = ei 4 1 := by
    rw [← e1_eq]; exact add_left_cancel h1'
  have := step_unique1 (i, b) this
  simp only [Prod.mk.injEq] at this
  obtain ⟨rfl, rfl⟩ := this
  simp [qa, hx]

lemma K2_b (l : Link 4) (hl : l.2.2 = e0 + e1) :
    (K 4 h4 ^ 2) l lb = K 4 h4 l qb * K 4 h4 qb lb := by
  apply K2_single
  rintro ⟨i, b, x⟩ h1 h2
  have h1' : x + step 4 b i = l.2.2 := h1
  have h2' : (0 : P4) + step 4 true 1 = x := h2
  have hx : x = e1 := by
    rw [← h2', zero_add, e1_eq]; rfl
  rw [hl, hx] at h1'
  have : step 4 b i = ei 4 0 := by
    rw [← e0_eq]; exact add_left_cancel (by rw [add_comm e0 e1] at h1'; exact h1')
  have := step_unique0 (i, b) this
  simp only [Prod.mk.injEq] at this
  obtain ⟨rfl, rfl⟩ := this
  simp [qb, hx]

/-- the two probe links, both leaving the place `e₀ + e₁`. -/
def lm : Link 4 := (1, false, e0 + e1)
def lp : Link 4 := (2, true, e0 + e1)

lemma K_qa_la : K 4 h4 qa la = 1 / 4 := by
  rw [K_entry]
  have h1 : Ok 4 h4 qa la := by unfold Ok; decide
  have h2 : ¬ Back 4 h4 qa la := by unfold Back; decide
  simp [h1, h2]
lemma K_qb_lb : K 4 h4 qb lb = 1 / 4 := by
  rw [K_entry]
  have h1 : Ok 4 h4 qb lb := by unfold Ok; decide
  have h2 : ¬ Back 4 h4 qb lb := by unfold Back; decide
  simp [h1, h2]
lemma K_la_l0 : K 4 h4 la l0 = 1 / 4 := by
  rw [K_entry]
  have h1 : Ok 4 h4 la l0 := by unfold Ok; decide
  have h2 : ¬ Back 4 h4 la l0 := by unfold Back; decide
  simp [h1, h2]
lemma K_lb_l0 : K 4 h4 lb l0 = 1 / 4 := by
  rw [K_entry]
  have h1 : Ok 4 h4 lb l0 := by unfold Ok; decide
  have h2 : ¬ Back 4 h4 lb l0 := by unfold Back; decide
  simp [h1, h2]
lemma K_lm_qa : K 4 h4 lm qa = -3 / 4 := by
  rw [K_entry]
  have h1 : Ok 4 h4 lm qa := by unfold Ok; decide
  have h2 : Back 4 h4 lm qa := by unfold Back; decide
  simp [h1, h2]
lemma K_lm_qb : K 4 h4 lm qb = 1 / 4 := by
  rw [K_entry]
  have h1 : Ok 4 h4 lm qb := by unfold Ok; decide
  have h2 : ¬ Back 4 h4 lm qb := by unfold Back; decide
  simp [h1, h2]
lemma K_lp_qa : K 4 h4 lp qa = 1 / 4 := by
  rw [K_entry]
  have h1 : Ok 4 h4 lp qa := by unfold Ok; decide
  have h2 : ¬ Back 4 h4 lp qa := by unfold Back; decide
  simp [h1, h2]
lemma K_lp_qb : K 4 h4 lp qb = 1 / 4 := by
  rw [K_entry]
  have h1 : Ok 4 h4 lp qb := by unfold Ok; decide
  have h2 : ¬ Back 4 h4 lp qb := by unfold Back; decide
  simp [h1, h2]

/-- The source: one unit on the link `l₀`. -/
noncomputable def src1 : Link 4 → ℝ := Pi.single l0 1

lemma g_la : (scatter (towerNet 4 h4) 8)^[1] src1 la = 1 / 4 := by
  rw [Function.iterate_one, tower_scatter_eq_kernel]
  simp [src1, Matrix.mulVec_single, K_la_l0]
lemma g_lb : (scatter (towerNet 4 h4) 8)^[1] src1 lb = 1 / 4 := by
  rw [Function.iterate_one, tower_scatter_eq_kernel]
  simp [src1, Matrix.mulVec_single, K_lb_l0]

lemma amt_a (l : Link 4) (c : ℝ) (hc : (K 4 h4 ^ 2) l la = c) :
    amt 4 h4 {la} ((scatter (towerNet 4 h4) 8)^[1] src1) 2 l = c * (1 / 4) := by
  rw [amt_eq_sum, Finset.sum_singleton, hc, g_la]
lemma amt_b (l : Link 4) (c : ℝ) (hc : (K 4 h4 ^ 2) l lb = c) :
    amt 4 h4 {lb} ((scatter (towerNet 4 h4) 8)^[1] src1) 2 l = c * (1 / 4) := by
  rw [amt_eq_sum, Finset.sum_singleton, hc, g_lb]

lemma la_ne_lb : Disjoint ({la} : Finset (Link 4)) {lb} := by
  rw [Finset.disjoint_singleton]; decide

/-- **Fringes on the box `n = 4`.** Source: one unit on the link `l₀ = (0,+,-e₀)`; one tick
(`s = 1`) gives `g`, with `g(a) = g(b) = 1/4` on the links `a = (0,+,0)`, `b = (1,+,0)` leaving the
origin; the slits are `{a}` and `{b}`; `m = 2` ticks further. At `l₋ = (1,-,e₀+e₁)` the two ways
(through `q_a = (1,+,e₀)` and `q_b = (0,+,e₁)`) carry weights `-3/16` and `1/16`: the amounts are
`A₁ = -3/64`, `A₂ = 1/64`, the cross term `2A₁A₂ = -3/2048 < 0` and `A₁₂² = 4/4096 <
A₁² + A₂² = 10/4096`. At `l₊ = (2,+,e₀+e₁)` the weights are `1/16, 1/16`: `A₁ = A₂ = 1/64`,
the cross term `2/4096 > 0`, `A₁₂² = 4/4096 > 2/4096`. -/
theorem two_slits_witness :
    let g := (scatter (towerNet 4 h4) 8)^[1] src1
    amt 4 h4 {la} g 2 lm = -3 / 64 ∧ amt 4 h4 {lb} g 2 lm = 1 / 64 ∧
    amt 4 h4 {la} g 2 lp = 1 / 64 ∧ amt 4 h4 {lb} g 2 lp = 1 / 64 ∧
    2 * (amt 4 h4 {la} g 2 lm * amt 4 h4 {lb} g 2 lm) < 0 ∧
    0 < 2 * (amt 4 h4 {la} g 2 lp * amt 4 h4 {lb} g 2 lp) ∧
    (amt 4 h4 ({la} ∪ {lb}) g 2 lm) ^ 2 =
      (amt 4 h4 {la} g 2 lm) ^ 2 + (amt 4 h4 {lb} g 2 lm) ^ 2 +
        2 * (amt 4 h4 {la} g 2 lm * amt 4 h4 {lb} g 2 lm) ∧
    (amt 4 h4 ({la} ∪ {lb}) g 2 lm) ^ 2 < (amt 4 h4 {la} g 2 lm) ^ 2 + (amt 4 h4 {lb} g 2 lm) ^ 2 ∧
    (amt 4 h4 {la} g 2 lp) ^ 2 + (amt 4 h4 {lb} g 2 lp) ^ 2 < (amt 4 h4 ({la} ∪ {lb}) g 2 lp) ^ 2 := by
  intro g
  have hm : lm.2.2 = e0 + e1 := rfl
  have hp : lp.2.2 = e0 + e1 := rfl
  have a1 : amt 4 h4 {la} g 2 lm = -3 / 64 := by
    rw [amt_a lm (-3 / 16) (by rw [K2_a lm hm, K_lm_qa, K_qa_la]; norm_num)]; norm_num
  have b1 : amt 4 h4 {lb} g 2 lm = 1 / 64 := by
    rw [amt_b lm (1 / 16) (by rw [K2_b lm hm, K_lm_qb, K_qb_lb]; norm_num)]; norm_num
  have a2 : amt 4 h4 {la} g 2 lp = 1 / 64 := by
    rw [amt_a lp (1 / 16) (by rw [K2_a lp hp, K_lp_qa, K_qa_la]; norm_num)]; norm_num
  have b2 : amt 4 h4 {lb} g 2 lp = 1 / 64 := by
    rw [amt_b lp (1 / 16) (by rw [K2_b lp hp, K_lp_qb, K_qb_lb]; norm_num)]; norm_num
  have u1 := amt_union 4 h4 {la} {lb} la_ne_lb g 2 lm
  have u2 := amt_union 4 h4 {la} {lb} la_ne_lb g 2 lp
  refine ⟨a1, b1, a2, b2, ?_, ?_, ?_, ?_, ?_⟩
  · rw [a1, b1]; norm_num
  · rw [a2, b2]; norm_num
  · rw [u1]; ring
  · rw [u1, a1, b1]; norm_num
  · rw [u2, a2, b2]; norm_num

end Witness

end Physics.SpaceTime.TwoSlitsOnTheNet

#print axioms Physics.SpaceTime.TwoSlitsOnTheNet.two_slits_on_the_net
#print axioms Physics.SpaceTime.TwoSlitsOnTheNet.two_slits_witness
