import Mathlib

/-!
# Half of Maxwell's equations on a net, exactly, in whole steps (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** MAT-024
**Shows:**
- Formalises top-down statements including lsum_sub, lsum_add, lsum_neg, gradient_round_a_loop, circ_add, circ_sub.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Charge.MaxwellOnNet

variable {V : Type*}

/-- A link count turns sign when the link is turned round. -/
def Antisymm (a : V → V → ℝ) : Prop := ∀ u v, a u v = -a v u

/-- The links of a closed path read cyclically: `c₀ → c₁, …, c_{n−1} → c₀`. -/
def links (p : List V) : List (V × V) := p.zip (p.rotate 1)

/-- The sum of a link count round a closed path. -/
def circ (a : V → V → ℝ) (p : List V) : ℝ := ((links p).map fun e => a e.1 e.2).sum

/-- The electric count on the link `u → v` at step `t`. -/
def elec (φ : ℕ → V → ℝ) (a : ℕ → V → V → ℝ) (t : ℕ) (u v : V) : ℝ :=
  -(φ t v - φ t u) - (a (t + 1) u v - a t u v)

/-- The magnetic count through a closed path at step `t`. -/
def mag (a : ℕ → V → V → ℝ) (t : ℕ) (p : List V) : ℝ := circ (a t) p

/-- A sum of differences is the difference of the sums. -/
theorem lsum_sub {α : Type*} (L : List α) (g h : α → ℝ) :
    (L.map fun e => g e - h e).sum = (L.map g).sum - (L.map h).sum := by
  induction L with
  | nil => simp
  | cons x L ih => simp only [List.map_cons, List.sum_cons, ih]; ring

/-- A sum of sums is the sum of the sums. -/
theorem lsum_add {α : Type*} (L : List α) (g h : α → ℝ) :
    (L.map fun e => g e + h e).sum = (L.map g).sum + (L.map h).sum := by
  induction L with
  | nil => simp
  | cons x L ih => simp only [List.map_cons, List.sum_cons, ih]; ring

/-- A sum of negatives is the negative of the sum. -/
theorem lsum_neg {α : Type*} (L : List α) (g : α → ℝ) :
    (L.map fun e => -g e).sum = -(L.map g).sum := by
  induction L with
  | nil => simp
  | cons x L ih => simp only [List.map_cons, List.sum_cons, ih]; ring

/-- BOTTOM. **The steps of a cell count round a closed path add to nothing.** -/
theorem gradient_round_a_loop (f : V → ℝ) (p : List V) :
    circ (fun u v => f v - f u) p = 0 := by
  unfold circ links
  have h1 : ((p.zip (p.rotate 1)).map fun e => f e.2) = (p.rotate 1).map f := by
    have := List.map_snd_zip (l₁ := p) (l₂ := p.rotate 1) (by simp)
    conv_rhs => rw [← this]
    rw [List.map_map]; rfl
  have h2 : ((p.zip (p.rotate 1)).map fun e => f e.1) = p.map f := by
    have := List.map_fst_zip (l₁ := p) (l₂ := p.rotate 1) (by simp)
    conv_rhs => rw [← this]
    rw [List.map_map]; rfl
  rw [lsum_sub (p.zip (p.rotate 1)) (fun e => f e.2) (fun e => f e.1), h1, h2,
    ((List.rotate_perm p 1).map f).sum_eq, sub_self]

/-- Sums round a closed path add. -/
theorem circ_add (a b : V → V → ℝ) (p : List V) :
    circ (fun u v => a u v + b u v) p = circ a p + circ b p := by
  exact lsum_add _ _ _

/-- Sums round a closed path subtract. -/
theorem circ_sub (a b : V → V → ℝ) (p : List V) :
    circ (fun u v => a u v - b u v) p = circ a p - circ b p := by
  exact lsum_sub _ _ _

/-- Sums round a closed path turn sign with the count. -/
theorem circ_neg (a : V → V → ℝ) (p : List V) :
    circ (fun u v => -a u v) p = -circ a p := by
  exact lsum_neg _ _

/-- BOTTOM. **Faraday's law on a net**: round every closed path the electric count adds to minus
the change of the magnetic count through it in one step. Exact, any net, any potentials. -/
theorem faraday_on_a_net (φ : ℕ → V → ℝ) (a : ℕ → V → V → ℝ) (t : ℕ) (p : List V) :
    circ (elec φ a t) p = -(mag a (t + 1) p - mag a t p) := by
  have : elec φ a t = fun u v => -(φ t v - φ t u) - (a (t + 1) u v - a t u v) := rfl
  rw [this, circ_sub (fun u v => -(φ t v - φ t u)), circ_neg (fun u v => φ t v - φ t u),
    gradient_round_a_loop, circ_sub]
  simp [mag]

/-- The sum round a closed surface's faces is the sum over all its links. -/
theorem sum_faces (a : V → V → ℝ) (F : List (List V)) :
    (F.map (circ a)).sum = ((F.flatMap links).map fun e => a e.1 e.2).sum := by
  induction F with
  | nil => simp
  | cons f F ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih, circ]

/-- BOTTOM. **No monopoles, any closed surface.** If the links of all faces, each turned round,
are the same links again (up to order), an antisymmetric link count adds to nothing round the
faces. -/
theorem no_monopoles_on_a_surface (a : V → V → ℝ) (ha : Antisymm a) (F : List (List V))
    (hF : ((F.flatMap links).map Prod.swap).Perm (F.flatMap links)) :
    (F.map (circ a)).sum = 0 := by
  rw [sum_faces]
  set E := F.flatMap links
  have h : ((E.map Prod.swap).map fun e => a e.1 e.2).sum = -(E.map fun e => a e.1 e.2).sum := by
    rw [List.map_map, ← lsum_neg]
    congr 1
    apply List.map_congr_left
    intro e _
    exact ha e.2 e.1
  rw [(hF.map fun e => a e.1 e.2).sum_eq] at h
  linarith

/-- BOTTOM. **No monopoles on a net**: the magnetic counts through the faces of a closed surface
(as in `no_monopoles_on_a_surface`) add to nothing, at every step. -/
theorem no_monopoles_on_a_net (a : ℕ → V → V → ℝ) (ha : ∀ t, Antisymm (a t)) (t : ℕ)
    (F : List (List V))
    (hF : ((F.flatMap links).map Prod.swap).Perm (F.flatMap links)) :
    (F.map (mag a t)).sum = 0 :=
  no_monopoles_on_a_surface (a t) (ha t) F hF

/-- BOTTOM. **The tetrahedron**: four cells, the four triangles oriented outward alike; the four
circulations of an antisymmetric link count add to nothing. -/
theorem no_monopoles_tetrahedron (a : V → V → ℝ) (ha : Antisymm a) (u v w x : V) :
    circ a [u, v, w] + circ a [u, x, v] + circ a [v, x, w] + circ a [w, x, u] = 0 := by
  simp [circ, links, List.rotate_cons_succ]
  rw [ha v u, ha w v, ha u w, ha x v, ha w x, ha x u]
  ring

/-- BOTTOM. **The cube**: eight cells, bottom `p₀ p₁ p₂ p₃` and top `q₀ q₁ q₂ q₃` (`qᵢ` above `pᵢ`),
six squares oriented alike; the six circulations of an antisymmetric link count add to nothing. -/
theorem no_monopoles_cube (a : V → V → ℝ) (ha : Antisymm a) (p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ : V) :
    circ a [p₀, p₃, p₂, p₁] + circ a [q₀, q₁, q₂, q₃]
      + circ a [p₀, p₁, q₁, q₀] + circ a [p₁, p₂, q₂, q₁]
      + circ a [p₂, p₃, q₃, q₂] + circ a [p₃, p₀, q₀, q₃] = 0 := by
  simp [circ, links, List.rotate_cons_succ]
  rw [ha p₀ p₃, ha p₃ p₂, ha p₂ p₁, ha p₁ p₀, ha q₁ q₀, ha q₂ q₁, ha q₃ q₂, ha q₀ q₃,
    ha q₁ p₁, ha q₂ p₂, ha q₃ p₃, ha q₀ p₀]
  ring

/-- The potentials after a gauge change by a cell count `χ` in time: the cell part. -/
def gaugeφ (φ : ℕ → V → ℝ) (χ : ℕ → V → ℝ) : ℕ → V → ℝ :=
  fun t v => φ t v - (χ (t + 1) v - χ t v)

/-- The potentials after a gauge change by a cell count `χ` in time: the link part. -/
def gaugeA (a : ℕ → V → V → ℝ) (χ : ℕ → V → ℝ) : ℕ → V → V → ℝ :=
  fun t u v => a t u v + (χ t v - χ t u)

/-- BOTTOM. A gauge change leaves every electric count unchanged. -/
theorem gauge_freedom_elec (φ : ℕ → V → ℝ) (a : ℕ → V → V → ℝ) (χ : ℕ → V → ℝ) :
    elec (gaugeφ φ χ) (gaugeA a χ) = elec φ a := by
  funext t u v; simp only [elec, gaugeφ, gaugeA]; ring

/-- BOTTOM. A gauge change leaves every magnetic count unchanged. -/
theorem gauge_freedom_mag (a : ℕ → V → V → ℝ) (χ : ℕ → V → ℝ) :
    mag (gaugeA a χ) = mag a := by
  funext t p
  show circ (fun u v => a t u v + (χ t v - χ t u)) p = circ (a t) p
  rw [circ_add, gradient_round_a_loop, add_zero]

/-- BOTTOM. **Gauge freedom on a net**: electric and magnetic counts both unchanged. -/
theorem gauge_freedom_on_a_net (φ : ℕ → V → ℝ) (a : ℕ → V → V → ℝ) (χ : ℕ → V → ℝ) :
    elec (gaugeφ φ χ) (gaugeA a χ) = elec φ a ∧ mag (gaugeA a χ) = mag a :=
  ⟨gauge_freedom_elec φ a χ, gauge_freedom_mag a χ⟩

/-- An antisymmetric link count adds to nothing over all links within a set of cells. -/
theorem antisymm_sum_inside (j : V → V → ℝ) (hj : Antisymm j) (S : Finset V) :
    ∑ v ∈ S, ∑ u ∈ S, j v u = 0 := by
  have h : ∑ v ∈ S, ∑ u ∈ S, j v u = -∑ v ∈ S, ∑ u ∈ S, j v u := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun u _ => hj u v
  linarith

section Finite

variable [Fintype V]

/-- BOTTOM. **Charge is kept on a net**: if the charge on a cell changes only by what flows along
its links, and the flow is antisymmetric, the total charge is the same at every step. -/
theorem charge_kept_on_a_net (ρ : ℕ → V → ℝ) (j : ℕ → V → V → ℝ) (hj : ∀ t, Antisymm (j t))
    (hρ : ∀ t v, ρ (t + 1) v = ρ t v - ∑ u, j t v u) (t : ℕ) :
    ∑ v, ρ t v = ∑ v, ρ 0 v := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [← ih]
    simp only [hρ, Finset.sum_sub_distrib]
    rw [antisymm_sum_inside (j t) (hj t) Finset.univ, sub_zero]

/-- BOTTOM. **Charge is kept locally**: the charge in a set `S` of cells changes in a step by
minus what flows out of `S` across its boundary; links inside `S` cancel in pairs. -/
theorem charge_kept_locally [DecidableEq V] (ρ : ℕ → V → ℝ) (j : ℕ → V → V → ℝ)
    (hj : ∀ t, Antisymm (j t)) (hρ : ∀ t v, ρ (t + 1) v = ρ t v - ∑ u, j t v u)
    (S : Finset V) (t : ℕ) :
    ∑ v ∈ S, ρ (t + 1) v = ∑ v ∈ S, ρ t v - ∑ v ∈ S, ∑ u ∈ Sᶜ, j t v u := by
  simp only [hρ, Finset.sum_sub_distrib]
  congr 1
  have : ∀ v, ∑ u, j t v u = ∑ u ∈ S, j t v u + ∑ u ∈ Sᶜ, j t v u :=
    fun v => (Finset.sum_add_sum_compl S _).symm
  simp only [this, Finset.sum_add_distrib, antisymm_sum_inside (j t) (hj t) S, zero_add]

/-- BOTTOM. **Gauss's law stays true**: if each link's electric count changes in a step by a
magnetic part with nothing out of any cell, minus the current, and charge changes only by what
flows, then `Σ_u e t v u − ρ t v` is the same at every step. -/
theorem gauss_stays_true (e m j : ℕ → V → V → ℝ) (ρ : ℕ → V → ℝ)
    (hamp : ∀ t u v, e (t + 1) u v - e t u v = m t u v - j t u v)
    (hm : ∀ t v, ∑ u, m t v u = 0)
    (hρ : ∀ t v, ρ (t + 1) v = ρ t v - ∑ u, j t v u) (t : ℕ) (v : V) :
    ∑ u, e t v u - ρ t v = ∑ u, e 0 v u - ρ 0 v := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [← ih]
    have he : ∀ u, e (t + 1) v u = e t v u + (m t v u - j t v u) :=
      fun u => by linarith [hamp t v u]
    simp only [he, Finset.sum_add_distrib, Finset.sum_sub_distrib, hm, hρ]
    ring

end Finite

/-- BOTTOM. **Two tables on a net**: the differences of the plus and minus table's potentials
give the differences of each table's electric counts and magnetic counts. -/
theorem two_tables_on_a_net (φp φm : ℕ → V → ℝ) (ap am : ℕ → V → V → ℝ) :
    elec (fun t v => φp t v - φm t v) (fun t u v => ap t u v - am t u v)
        = (fun t u v => elec φp ap t u v - elec φm am t u v) ∧
      mag (fun t u v => ap t u v - am t u v) = fun t p => mag ap t p - mag am t p := by
  refine ⟨?_, ?_⟩
  · funext t u v; simp only [elec]; ring
  · funext t p; simp only [mag]; rw [circ_sub]

/-- BOTTOM. Equal tables give no field: no electric count and no magnetic count. -/
theorem equal_tables_no_field (φ : ℕ → V → ℝ) (a : ℕ → V → V → ℝ) :
    elec (fun t v => φ t v - φ t v) (fun t u v => a t u v - a t u v) = (fun _ _ _ => 0) ∧
      mag (fun t u v => a t u v - a t u v) = fun _ _ => 0 := by
  refine ⟨?_, ?_⟩
  · funext t u v; simp [elec]
  · funext t p; simp [mag, circ]

end TopDown.Charge.MaxwellOnNet
