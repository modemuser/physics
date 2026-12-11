import Mathlib
import TopDown.Charge.MaxwellOnNet
import TopDown.Charge.LightWaves
import TopDown.Chi.RungCountDown

/-!
# Maxwell on the rungs (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** MAT-025, MAT-026
**Shows:**
- Formalises top-down statements including link_field, three_cells_loop, gauss_one_table, gauss_two_tables, link_count_antisymm, flux_region.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
- Rigid carrying from ticks and bits is not shown.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Charge.MaxwellOnRungs

open TopDown.Charge.MaxwellOnNet

/-! ## Rung two: one link -/

/-- BOTTOM. **The field on a link.** With nothing changing in time, the electric count on the link
`u → v` is the potential at `u` less the potential at `v`. -/
theorem link_field {V : Type*} (φ : ℕ → V → ℝ) (a : ℕ → V → V → ℝ) (t : ℕ)
    (hstatic : a (t + 1) = a t) (u v : V) :
    elec φ a t u v = φ t u - φ t v := by
  simp only [elec, hstatic]; ring

/-! ## Rung three: three cells -/

/-- BOTTOM. **The first loop.** Round three cells, the electric count adds to minus the change of
the magnetic count (Faraday); in statics the three electric counts add to nothing. -/
theorem three_cells_loop {V : Type*} (φ : ℕ → V → ℝ) (a : ℕ → V → V → ℝ) (t : ℕ) (u v w : V) :
    circ (elec φ a t) [u, v, w] = -(mag a (t + 1) [u, v, w] - mag a t [u, v, w]) ∧
      (a (t + 1) = a t → elec φ a t u v + elec φ a t v w + elec φ a t w u = 0) := by
  refine ⟨faraday_on_a_net φ a t [u, v, w], fun h => ?_⟩
  simp only [elec, h]; ring

section Gauss

variable {V : Type*} [Fintype V]

/-- BOTTOM. **Gauss for one table.** If a table obeys the static rule (its value is the
hop-weighted mean of its neighbours plus what is written), what leaves a cell along its links,
weighted by the hop chances, is what is written there. -/
theorem gauss_one_table (w : V → V → ℝ) (hsum : ∀ v, ∑ u, w v u = 1) (U s : V → ℝ)
    (hU : ∀ v, U v = ∑ u, w v u * U u + s v) (v : V) :
    ∑ u, w v u * (U v - U u) = s v := by
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul]
  linarith [hU v]

/-- BOTTOM. **Gauss from two tables.** The difference of two tables obeying the static rule obeys
Gauss's law with the difference of what is written (the charge); the sum obeys it with the sum
(gravity's side). -/
theorem gauss_two_tables (w : V → V → ℝ) (hsum : ∀ v, ∑ u, w v u = 1) (Up Um sp sm : V → ℝ)
    (hUp : ∀ v, Up v = ∑ u, w v u * Up u + sp v) (hUm : ∀ v, Um v = ∑ u, w v u * Um u + sm v)
    (v : V) :
    ∑ u, w v u * ((Up v - Um v) - (Up u - Um u)) = sp v - sm v ∧
      ∑ u, w v u * ((Up v + Um v) - (Up u + Um u)) = sp v + sm v := by
  have hp := gauss_one_table w hsum Up sp hUp v
  have hm := gauss_one_table w hsum Um sm hUm v
  constructor
  · rw [← hp, ← hm, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun u _ => by ring
  · rw [← hp, ← hm, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ => by ring

omit [Fintype V] in
/-- BOTTOM. With symmetric hop chances the link count `w u v · (Φ u − Φ v)` turns sign when the
link is turned round. -/
theorem link_count_antisymm (w : V → V → ℝ) (hsymm : ∀ u v, w u v = w v u) (Φ : V → ℝ) :
    Antisymm (fun u v => w u v * (Φ u - Φ v)) := by
  intro u v; show w u v * (Φ u - Φ v) = -(w v u * (Φ v - Φ u)); rw [hsymm]; ring

/-- BOTTOM. **Flux out of a region.** If at every cell what leaves along the links is `q`, then
what leaves a set `S` through its boundary links is the sum of `q` inside; links inside cancel. -/
theorem flux_region [DecidableEq V] (w : V → V → ℝ) (hsymm : ∀ u v, w u v = w v u)
    (Φ q : V → ℝ) (hG : ∀ v, ∑ u, w v u * (Φ v - Φ u) = q v) (S : Finset V) :
    ∑ v ∈ S, ∑ u ∈ Sᶜ, w v u * (Φ v - Φ u) = ∑ v ∈ S, q v := by
  have hin := antisymm_sum_inside _ (link_count_antisymm w hsymm Φ) S
  have split : ∀ v, ∑ u, w v u * (Φ v - Φ u)
      = ∑ u ∈ S, w v u * (Φ v - Φ u) + ∑ u ∈ Sᶜ, w v u * (Φ v - Φ u) :=
    fun v => (Finset.sum_add_sum_compl S _).symm
  calc ∑ v ∈ S, ∑ u ∈ Sᶜ, w v u * (Φ v - Φ u)
      = ∑ v ∈ S, ∑ u, w v u * (Φ v - Φ u) - ∑ v ∈ S, ∑ u ∈ S, w v u * (Φ v - Φ u) := by
        simp only [split, Finset.sum_add_distrib]; ring
    _ = ∑ v ∈ S, q v := by rw [hin, sub_zero]; exact Finset.sum_congr rfl fun v _ => hG v

/-- BOTTOM. **Gauss's law for a region.** What leaves a set of cells through its boundary links,
in the difference of the two tables, is the charge inside. -/
theorem gauss_region [DecidableEq V] (w : V → V → ℝ) (hsymm : ∀ u v, w u v = w v u)
    (hsum : ∀ v, ∑ u, w v u = 1) (Up Um sp sm : V → ℝ)
    (hUp : ∀ v, Up v = ∑ u, w v u * Up u + sp v) (hUm : ∀ v, Um v = ∑ u, w v u * Um u + sm v)
    (S : Finset V) :
    ∑ v ∈ S, ∑ u ∈ Sᶜ, w v u * ((Up v - Um v) - (Up u - Um u)) = ∑ v ∈ S, (sp v - sm v) :=
  flux_region w hsymm (fun v => Up v - Um v) (fun v => sp v - sm v)
    (fun v => (gauss_two_tables w hsum Up Um sp sm hUp hUm v).1) S

/-- BOTTOM. **No charge, no flux.** Where the matter writes the same in both tables, nothing
leaves the region. -/
theorem no_charge_no_flux [DecidableEq V] (w : V → V → ℝ) (hsymm : ∀ u v, w u v = w v u)
    (hsum : ∀ v, ∑ u, w v u = 1) (Up Um sp sm : V → ℝ)
    (hUp : ∀ v, Up v = ∑ u, w v u * Up u + sp v) (hUm : ∀ v, Um v = ∑ u, w v u * Um u + sm v)
    (S : Finset V) (hs : ∀ v ∈ S, sp v = sm v) :
    ∑ v ∈ S, ∑ u ∈ Sᶜ, w v u * ((Up v - Um v) - (Up u - Um u)) = 0 := by
  rw [gauss_region w hsymm hsum Up Um sp sm hUp hUm S]
  exact Finset.sum_eq_zero fun v hv => by rw [hs v hv, sub_self]

end Gauss

/-- BOTTOM. **Three in a row.** On a line with hop chance one half to each side, Gauss's law of
the two tables' difference is the second difference: `2Φ(x) − Φ(x−1) − Φ(x+1) = 2(s₊ − s₋)(x)`. -/
theorem three_in_a_row (Up Um sp sm : ℤ → ℝ)
    (hUp : ∀ x, Up x = 1 / 2 * Up (x - 1) + 1 / 2 * Up (x + 1) + sp x)
    (hUm : ∀ x, Um x = 1 / 2 * Um (x - 1) + 1 / 2 * Um (x + 1) + sm x) (x : ℤ) :
    1 / 2 * ((Up x - Um x) - (Up (x - 1) - Um (x - 1)))
        + 1 / 2 * ((Up x - Um x) - (Up (x + 1) - Um (x + 1))) = sp x - sm x ∧
      2 * (Up x - Um x) - (Up (x - 1) - Um (x - 1)) - (Up (x + 1) - Um (x + 1))
        = 2 * (sp x - sm x) := by
  have h1 := hUp x
  have h2 := hUm x
  constructor <;> linarith

/-! ## Rung four: four cells -/

/-- BOTTOM. **The first closed surface.** Four cells: the magnetic counts through the four faces
of the tetrahedron add to nothing, at every step. -/
theorem four_cells_surface {V : Type*} (a : ℕ → V → V → ℝ) (ha : ∀ t, Antisymm (a t)) (t : ℕ)
    (u v w x : V) :
    mag a t [u, v, w] + mag a t [u, x, v] + mag a t [v, x, w] + mag a t [w, x, u] = 0 :=
  no_monopoles_tetrahedron (a t) (ha t) u v w x

/-- BOTTOM. **Links on the rungs.** Two, three, four and five cells have one, three, six and ten
links; the fifth cell brings four (`RungCountDown.links_step`). -/
theorem rung_links :
    Nat.choose 2 2 = 1 ∧ Nat.choose 3 2 = 3 ∧ Nat.choose 4 2 = 6 ∧ Nat.choose 5 2 = 10 ∧
      Nat.choose 5 2 = Nat.choose 4 2 + 4 :=
  ⟨by decide, by decide, by decide, by decide, TopDown.Chi.RungCountDown.links_step 4⟩

/-! ## Rung five: a cell a tick later -/

section Motion

open TopDown.Einstein.LinearisedEinstein TopDown.Charge.MaxwellEquations TopDown.Charge.LorentzForce TopDown.Charge.LightWaves

variable {A : Type*} [CommRing A] (D : Fin 4 → Derivation ℤ A A)
  (hD : ∀ a b x, D a (D b x) = D b (D a x))

/-- The slope of `Φ` along a velocity: `(V·∇) Φ`. -/
def along (V : Fin 3 → A) (x : A) : A := ∑ j, V j * Ds D j x

/-- `(V·∇)² Φ` written out: `Σⱼ Σₖ Vⱼ Vₖ Dⱼ Dₖ Φ`. -/
def along2 (V : Fin 3 → A) (Φ : A) : A := ∑ j, ∑ k, V j * V k * Ds D j (Ds D k Φ)

/-- A derivation of the rigid-motion law: `D a (D₀ Φ) = −Σⱼ Vⱼ D a (Dⱼ Φ)`. -/
theorem rigid_D (Φ : A) (V : Fin 3 → A) (hV : ∀ a j, D a (V j) = 0)
    (hrigid : D 0 Φ = -along D V Φ) (a : Fin 4) :
    D a (D 0 Φ) = -(V 0 * D a (D 1 Φ) + V 1 * D a (D 2 Φ) + V 2 * D a (D 3 Φ)) := by
  rw [hrigid]
  simp [along, Fin.sum_univ_three, Ds, D_const_mul D _ _ _ (hV _ _)]

include hD in
/-- TEXTBOOK. **Rigid motion twice.** `D₀ D₀ Φ = Σⱼ Σₖ Vⱼ Vₖ Dⱼ Dₖ Φ`. -/
theorem rigid_twice (Φ : A) (V : Fin 3 → A) (hV : ∀ a j, D a (V j) = 0)
    (hrigid : D 0 Φ = -along D V Φ) :
    D 0 (D 0 Φ) = along2 D V Φ := by
  have h0 := rigid_D D Φ V hV hrigid 0
  have h1 := rigid_D D Φ V hV hrigid 1
  have h2 := rigid_D D Φ V hV hrigid 2
  have h3 := rigid_D D Φ V hV hrigid 3
  rw [hD 0 1, hD 0 2, hD 0 3] at h0
  rw [h0, h1, h2, h3]
  simp [along2, Fin.sum_univ_three, Ds]
  rw [hD 1 2, hD 1 3, hD 2 3]
  ring

include hD in
/-- BOTTOM, given Gauss in statics (`lap Φ = −ρ`) and motion read as a body at rest seen in
motion (constant `V`, field carried rigidly, `Av i = Vᵢ Φ`). **Ampère is Gauss in motion**: with
`E1 i = −Dᵢ Φ` and `B = curl Av`, `(curl B) i − D₀ (E1 i) = Vᵢ ρ`, exactly. -/
theorem ampere_is_gauss_in_motion (Φ ρ : A) (V : Fin 3 → A) (hV : ∀ a j, D a (V j) = 0)
    (hgauss : lap D Φ = -ρ) (hrigid : D 0 Φ = -along D V Φ) (i : Fin 3) :
    curl D (B D (fun j => V j * Φ)) i - D 0 (-(Ds D i Φ)) = V i * ρ := by
  have h1 := rigid_D D Φ V hV hrigid 1
  have h2 := rigid_D D Φ V hV hrigid 2
  have h3 := rigid_D D Φ V hV hrigid 3
  unfold lap at hgauss
  fin_cases i <;>
  simp [curl, B, Ds, D_const_mul D _ _ _ (hV _ _), hD 0 1, hD 0 2, hD 0 3] <;>
  rw [hD 2 1, hD 3 1, hD 3 2] at * <;>
  simp only [h1, h2, h3]
  · linear_combination (-(V 0)) * hgauss
  · linear_combination (-(V 1)) * hgauss
  · linear_combination (-(V 2)) * hgauss

include hD in
/-- TEXTBOOK. **Ampère with the full field.** With `E i = −Dᵢ Φ − D₀ (Av i)`,
`(curl B) i − D₀ (E i) − Vᵢ ρ = Vᵢ Σⱼ Σₖ Vⱼ Vₖ Dⱼ Dₖ Φ`: second order in `V`. -/
theorem ampere_exact_remainder (Φ ρ : A) (V : Fin 3 → A) (hV : ∀ a j, D a (V j) = 0)
    (hgauss : lap D Φ = -ρ) (hrigid : D 0 Φ = -along D V Φ) (i : Fin 3) :
    curl D (B D (fun j => V j * Φ)) i - D 0 (E D Φ (fun j => V j * Φ) i) - V i * ρ
      = V i * along2 D V Φ := by
  have h := ampere_is_gauss_in_motion D hD Φ ρ V hV hgauss hrigid i
  have ht := rigid_twice D hD Φ V hV hrigid
  have hE : D 0 (E D Φ (fun j => V j * Φ) i) = D 0 (-(Ds D i Φ)) - V i * D 0 (D 0 Φ) := by
    simp [E, D_const_mul D _ _ _ (hV _ _)]
  rw [hE, ← ht]
  linear_combination h

include hD in
/-- TEXTBOOK. **Gauss in motion.** With the full field, `div E = ρ + Σⱼ Σₖ Vⱼ Vₖ Dⱼ Dₖ Φ`: at first
order in `V` Gauss's law is unchanged by motion. -/
theorem gauss_in_motion (Φ ρ : A) (V : Fin 3 → A) (hV : ∀ a j, D a (V j) = 0)
    (hgauss : lap D Φ = -ρ) (hrigid : D 0 Φ = -along D V Φ) :
    div D (E D Φ (fun j => V j * Φ)) = ρ + along2 D V Φ := by
  rw [← rigid_twice D hD Φ V hV hrigid]
  have h0 := rigid_D D Φ V hV hrigid 0
  rw [hD 0 1, hD 0 2, hD 0 3] at h0
  unfold lap at hgauss
  simp [div, E, Ds, D_const_mul D _ _ _ (hV _ _)]
  rw [h0]
  linear_combination (-1 : A) * hgauss

include hD in
/-- RULE. **Exact with the rule in time.** If `box Φ = −ρ` (the rule in time) instead of the
static form, then with the same rigid motion Gauss's law and Ampère's law with current `V ρ` hold
exactly. -/
theorem exact_with_the_rule (Φ ρ : A) (V : Fin 3 → A) (hV : ∀ a j, D a (V j) = 0)
    (hbox : box D Φ = -ρ) (hrigid : D 0 Φ = -along D V Φ) :
    div D (E D Φ (fun j => V j * Φ)) = ρ ∧
      ∀ i, curl D (B D (fun j => V j * Φ)) i - D 0 (E D Φ (fun j => V j * Φ) i) = V i * ρ := by
  have ht := rigid_twice D hD Φ V hV hrigid
  have hlap : lap D Φ = -(ρ - along2 D V Φ) := by
    unfold box S4 at hbox; unfold lap; simp only at hbox
    rw [← ht]; linear_combination hbox
  refine ⟨?_, fun i => ?_⟩
  · rw [gauss_in_motion D hD Φ _ V hV hlap hrigid]; ring
  · have h := ampere_exact_remainder D hD Φ _ V hV hlap hrigid i
    linear_combination h

/-- BOTTOM. **Magnetism is motion.** The magnetic field of a body at rest seen in motion is
`∇Φ × V`; with `V = 0` there is none: a charge at rest has no magnetic field. -/
theorem magnetism_is_motion (Φ : A) (V : Fin 3 → A) (hV : ∀ a j, D a (V j) = 0) (i : Fin 3) :
    B D (fun j => V j * Φ) i = cross (grad D Φ) V i ∧
      ((∀ j, V j = 0) → B D (fun j => V j * Φ) i = 0) := by
  refine ⟨moving_source_B D Φ V hV i, fun h0 => ?_⟩
  rw [moving_source_B D Φ V hV i]
  fin_cases i <;> simp [cross, h0]

end Motion

end TopDown.Charge.MaxwellOnRungs
