import TopDown.Quantum.RaceExists

/-!
# Which motion keeps the memoryless race intact? (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** QUA-027
**Shows:**
- Formalises top-down statements including typeCoins_iff_no_extra_info, steering_independent_gives_race, abs_prod_inCell_le, TypeCoins.mono, zmod2_cases, eps2_add.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

set_option warn.classDefReducibility false

namespace TopDown.Quantum.RaceSteering
open TopDown.Quantum.RaceExists TopDown.Statics.Rule.Schwarzschild TopDown.Statics.Rule.Defs TopDown.Quantum.BornRace TopDown.Statics.Rule.MergeFactor TopDown.Statics.Rule.TypeBlindWalkers TopDown.Statics.Rule.PairEvents TopDown.Statics.Rule.PairBridgeFromWalkers

open MeasureTheory ProbabilityTheory Finset Filter

noncomputable section

/-! ## 1. Goal 1: the steering condition -/

section Steering

variable {Ω W ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype W] [DecidableEq W] [DecidableEq ι]

/-- The coin moment of a set `A` of walkers in cell `c`: "all of `A` are in `c` and heat". -/
def coinMoment (pos : W → Ω → ι) (typ : W → Ω → Bool) (c : ι) (A : Finset W) : Ω → ℝ :=
  fun ω => ∏ w ∈ A, inCell pos c w ω * isHeat typ w ω

omit [Fintype W] [DecidableEq W] in
/-- **The exact condition.** Suppose the coins are race coins given the present `𝒩`. Then they are
race coins given `𝒢` if and only if `𝒢` adds no information about any coin moment:
`E[coinMoment A | 𝒢] = E[coinMoment A | 𝒩]` for every set `A`. This is the weakest condition, since it
is necessary and sufficient. *Textbook.* -/
theorem typeCoins_iff_no_extra_info {μ : Measure Ω} {𝒩 𝒢 : MeasurableSpace Ω}
    {pos : W → Ω → ι} {typ : W → Ω → Bool} {c : ι} {θ : ℝ} (hP : TypeCoins μ 𝒩 pos typ c θ) :
    TypeCoins μ 𝒢 pos typ c θ ↔
      ∀ A, μ[coinMoment pos typ c A | 𝒢] =ᵐ[μ] μ[coinMoment pos typ c A | 𝒩] := by
  constructor
  · intro hG A
    exact (hG A).trans (hP A).symm
  · intro h A
    exact (h A).trans (hP A)

omit [Fintype W] [DecidableEq W] in
/-- **Goal 1: steering independent of the coins keeps the race.** Let `𝒩` (present positions) lie
inside `𝒢` (present and future positions), and let the future positions be functions of the present
and of the steering randomness: `𝒢 ≤ 𝒩 ⊔ ℛ`. If, given the present, the steering carries no
information about the coins (`E[coinMoment A | 𝒩 ⊔ ℛ] = E[coinMoment A | 𝒩]`: conditional
independence of coins and steering given the present), then race coins given `𝒩` are race coins given
`𝒢`. *Textbook* (tower property). -/
theorem steering_independent_gives_race {μ : Measure Ω} [IsFiniteMeasure μ]
    {𝒩 ℛ 𝒢 : MeasurableSpace Ω} (h𝒩𝒢 : 𝒩 ≤ 𝒢) (h𝒢 : 𝒢 ≤ 𝒩 ⊔ ℛ) (hle : 𝒩 ⊔ ℛ ≤ mΩ)
    {pos : W → Ω → ι} {typ : W → Ω → Bool} {c : ι} {θ : ℝ}
    (hci : ∀ A, μ[coinMoment pos typ c A | 𝒩 ⊔ ℛ] =ᵐ[μ] μ[coinMoment pos typ c A | 𝒩])
    (hP : TypeCoins μ 𝒩 pos typ c θ) : TypeCoins μ 𝒢 pos typ c θ := by
  rw [typeCoins_iff_no_extra_info hP]
  intro A
  have h𝒢m : 𝒢 ≤ mΩ := h𝒢.trans hle
  refine (condExp_condExp_of_le h𝒢 hle).symm.trans ?_
  refine (condExp_congr_ae (hci A)).trans ?_
  exact EventuallyEq.of_eq (condExp_of_stronglyMeasurable h𝒢m
    (stronglyMeasurable_condExp.mono h𝒩𝒢) integrable_condExp)

omit [Fintype W] [DecidableEq W] in
lemma abs_prod_inCell_le (pos : W → Ω → ι) (c : ι) (A : Finset W) (ω : Ω) :
    |∏ w ∈ A, inCell pos c w ω| ≤ 1 := by
  rw [Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun w _ => abs_inCell_le _ _ _ _)

omit [Fintype W] [DecidableEq W] in
/-- **Less information keeps the race.** Race coins given `𝒢` are race coins given any smaller
`𝒢'` that still knows the positions at step `s`. *Textbook.* -/
theorem TypeCoins.mono {μ : Measure Ω} [IsFiniteMeasure μ] {𝒢 𝒢' : MeasurableSpace Ω}
    (h : 𝒢' ≤ 𝒢) (h𝒢 : 𝒢 ≤ mΩ) {pos : W → Ω → ι} {typ : W → Ω → Bool} {c : ι} {θ : ℝ}
    (hpos : ∀ w, MeasurableSet[𝒢'] {ω | pos w ω = c}) (hG : TypeCoins μ 𝒢 pos typ c θ) :
    TypeCoins μ 𝒢' pos typ c θ := by
  intro A
  have hprod : Measurable[𝒢'] (fun ω => ∏ w ∈ A, inCell pos c w ω) :=
    Finset.measurable_fun_prod (f := fun w ω => inCell pos c w ω) A
      (fun w _ => measurable_inCell (hpos w))
  have hgm : StronglyMeasurable[𝒢'] (fun ω => θ ^ A.card * ∏ w ∈ A, inCell pos c w ω) :=
    (hprod.const_mul _).stronglyMeasurable
  have hgi : Integrable (fun ω => θ ^ A.card * ∏ w ∈ A, inCell pos c w ω) μ :=
    (integrable_of_bdd (hprod.mono (h.trans h𝒢) le_rfl) 1
      (abs_prod_inCell_le pos c A)).const_mul _
  refine (condExp_condExp_of_le h h𝒢).symm.trans ?_
  refine (condExp_congr_ae (hG A)).trans ?_
  exact EventuallyEq.of_eq (condExp_of_stronglyMeasurable (h.trans h𝒢) hgm hgi)

end Steering

/-! ## 2. Goal 2: reflections of the `so(n)` Euler top -/

section SoN

variable {n : ℕ}

/-- Real `n × n` matrices, as functions of row and column. -/
abbrev Mat (n : ℕ) := Fin n → Fin n → ℝ

lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

/-- `(−1)^a` for `a ∈ ZMod 2`. -/
def eps2 (a : ZMod 2) : ℝ := if a = 0 then 1 else -1

lemma eps2_add (a b : ZMod 2) : eps2 (a + b) = eps2 a * eps2 b := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp (config := { decide := true }) [eps2]

lemma eps2_sq (a : ZMod 2) : eps2 a * eps2 a = 1 := by
  rcases zmod2_cases a with rfl | rfl <;> simp [eps2]

/-- **Reflection** by the diagonal sign matrix `diag((−1)^(d_i))`: `M_ij ↦ (−1)^(d_i + d_j) M_ij`. -/
def refl (d : Fin n → ZMod 2) (M : Mat n) : Mat n := fun i j => eps2 (d i) * eps2 (d j) * M i j

/-- Matrix commutator `[M, N] = MN − NM`. -/
def bracket (M N : Mat n) : Mat n := fun i j => ∑ k, (M i k * N k j - N i k * M k j)

/-- Inertia: `Ω_ij = r_ij · M_ij`. -/
def inertia (r M : Mat n) : Mat n := fun i j => r i j * M i j

/-- The Euler-top vector field `[M, Ω(M)]`. -/
def topField (r M : Mat n) : Mat n := bracket M (inertia r M)

/-- **Goal 2a (vector field).** Reflections commute with the Euler-top vector field, for every
inertia `r` of the form `Ω_ij = r_ij M_ij`. *Known but our reading.* -/
theorem refl_topField (r : Mat n) (d : Fin n → ZMod 2) (M : Mat n) :
    topField r (refl d M) = refl d (topField r M) := by
  funext i j
  simp only [topField, bracket, inertia, refl, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  have h := eps2_sq (d k)
  linear_combination (eps2 (d i) * eps2 (d j) *
    (M i k * (r k j * M k j) - r i k * M i k * M k j)) * h

/-- A solution of the Euler top: every entry has derivative given by `topField`. -/
def IsTopSolution (r : Mat n) (M : ℝ → Mat n) : Prop :=
  ∀ t i j, HasDerivAt (fun s => M s i j) (topField r (M t) i j) t

/-- **Goal 2a (solutions).** A reflected solution is a solution. *Known but our reading.* -/
theorem refl_solution {r : Mat n} {M : ℝ → Mat n} (hM : IsTopSolution r M) (d : Fin n → ZMod 2) :
    IsTopSolution r (fun t => refl d (M t)) := by
  intro t i j
  rw [refl_topField]
  exact (hM t i j).const_mul (eps2 (d i) * eps2 (d j))

/-- Reflections keep matrices antisymmetric (they act on `so(n)`). -/
lemma refl_antisymm {M : Mat n} (h : ∀ i j, M j i = -M i j) (d : Fin n → ZMod 2) :
    ∀ i j, refl d M j i = -refl d M i j := by
  intro i j; simp only [refl, h i j]; ring

lemma refl_add (d : Fin n → ZMod 2) (A B : Mat n) : refl d (A + B) = refl d A + refl d B := by
  funext i j; simp only [refl, Pi.add_apply]; ring

lemma refl_smul (d : Fin n → ZMod 2) (c : ℝ) (A : Mat n) : refl d (c • A) = c • refl d A := by
  funext i j; simp only [refl, Pi.smul_apply, smul_eq_mul]; ring

/-- One explicit Euler step of the top. -/
def eulerStep (h : ℝ) (r M : Mat n) : Mat n := M + h • topField r M

/-- **The Euler integrator respects the reflections.** -/
theorem refl_eulerStep (h : ℝ) (r : Mat n) (d : Fin n → ZMod 2) (M : Mat n) :
    eulerStep h r (refl d M) = refl d (eulerStep h r M) := by
  simp only [eulerStep, refl_topField, refl_add, refl_smul]

/-- One classical Runge–Kutta (RK4) step for a vector field `F`. -/
def rk4Step (F : Mat n → Mat n) (h : ℝ) (M : Mat n) : Mat n :=
  M + (h / 6) • (F M + (2 : ℝ) • F (M + (h / 2) • F M) +
    (2 : ℝ) • F (M + (h / 2) • F (M + (h / 2) • F M)) +
    F (M + h • F (M + (h / 2) • F (M + (h / 2) • F M))))

/-- **RK4 respects the reflections** whenever the vector field does (e.g. `topField r`). -/
theorem refl_rk4Step {F : Mat n → Mat n} (d : Fin n → ZMod 2)
    (hF : ∀ M, F (refl d M) = refl d (F M)) (h : ℝ) (M : Mat n) :
    rk4Step F h (refl d M) = refl d (rk4Step F h M) := by
  simp only [rk4Step, hF, ← refl_smul, ← refl_add]

/-- The share of wall `(i, j)`: `M_ij² / Σ_ab M_ab²`. -/
def share (M : Mat n) (i j : Fin n) : ℝ := M i j ^ 2 / ∑ a, ∑ b, M a b ^ 2

lemma refl_sq (d : Fin n → ZMod 2) (M : Mat n) (i j : Fin n) : refl d M i j ^ 2 = M i j ^ 2 := by
  simp only [refl]
  have h1 := eps2_sq (d i)
  have h2 := eps2_sq (d j)
  linear_combination (M i j ^ 2 * (eps2 (d j) * eps2 (d j))) * h1 + M i j ^ 2 * h2

/-- **Goal 2b.** Reflections leave every share unchanged. -/
theorem share_refl (d : Fin n → ZMod 2) (M : Mat n) : share (refl d M) = share M := by
  funext i j
  simp only [share, refl_sq]

/-- `flipPar d S`: whether `refl d` flips the sign monomial over `S` (`1` = flipped). -/
def flipPar (d : Fin n → ZMod 2) (S : Finset (Fin n × Fin n)) : ZMod 2 := ∑ e ∈ S, (d e.1 + d e.2)

/-- Parity of the number of edge ends of `S` at vertex `v`. -/
def degPar (S : Finset (Fin n × Fin n)) (v : Fin n) : ZMod 2 :=
  ∑ e ∈ S, ((if e.1 = v then 1 else 0) + (if e.2 = v then 1 else 0))

/-- `flipPar d S = Σ_v d_v · degPar S v`: only odd-degree vertices matter. *Textbook* (handshake). -/
theorem flipPar_eq (d : Fin n → ZMod 2) (S : Finset (Fin n × Fin n)) :
    flipPar d S = ∑ v, d v * degPar S v := by
  unfold flipPar degPar
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  simp [mul_add, Finset.sum_add_distrib]

/-- **Goal 2c: which sign monomials can be flipped.** Some reflection flips `Π_{e ∈ S} sign(M_e)`
iff some vertex has odd degree in `S`. *Known but our reading.* -/
theorem sign_flippable_iff (S : Finset (Fin n × Fin n)) :
    (∃ d, flipPar d S = 1) ↔ ∃ v, degPar S v = 1 := by
  constructor
  · rintro ⟨d, hd⟩
    by_contra h
    push Not at h
    have h0 : ∀ v, degPar S v = 0 := fun v => (zmod2_cases _).resolve_right (h v)
    rw [flipPar_eq] at hd
    simp [h0] at hd
  · rintro ⟨v, hv⟩
    refine ⟨Pi.single v 1, ?_⟩
    rw [flipPar_eq, Fintype.sum_eq_single v (fun w hw => by simp [hw])]
    simp [hv]

/-- **Goal 2c: the invariant sign monomials are the closed loops.** No reflection flips
`Π_{e ∈ S} sign(M_e)` iff every vertex has even degree in `S` (`S` is a union of closed loops, e.g. the
triangle `M₁₂ M₂₃ M₃₁`). Such products are never scrambled. *Known but our reading.* -/
theorem sign_invariant_iff (S : Finset (Fin n × Fin n)) :
    (∀ d, flipPar d S = 0) ↔ ∀ v, degPar S v = 0 := by
  constructor
  · intro h v
    by_contra hv
    obtain ⟨d, hd⟩ := (sign_flippable_iff S).mpr ⟨v, (zmod2_cases _).resolve_left hv⟩
    rw [h d] at hd
    exact zero_ne_one hd
  · intro h d
    rw [flipPar_eq]
    simp [h]

/-- Example: the triangle `{(0,1), (1,2), (2,0)}` in `so(4)` is invariant under every reflection. -/
theorem triangle_invariant (d : Fin 4 → ZMod 2) :
    flipPar d ({(0, 1), (1, 2), (2, 0)} : Finset (Fin 4 × Fin 4)) = 0 :=
  (sign_invariant_iff _).mpr (by decide) d

/-- Example: a single wall sign `sign(M₀₁)` is flipped by some reflection. -/
theorem edge_flippable : ∃ d : Fin 4 → ZMod 2,
    flipPar d ({(0, 1)} : Finset (Fin 4 × Fin 4)) = 1 :=
  (sign_flippable_iff _).mpr ⟨0, by decide⟩

/-- `±1` as a sign. -/
def epsS (a : ZMod 2) : SignType := if a = 0 then 1 else -1

lemma epsS_add (a b : ZMod 2) : epsS (a + b) = epsS a * epsS b := by
  revert a b; decide

lemma epsS_sq (a : ZMod 2) : epsS a * epsS a = 1 := by
  rcases zmod2_cases a with rfl | rfl <;> simp [epsS]

lemma sign_eps2 (a : ZMod 2) : SignType.sign (eps2 a) = epsS a := by
  rcases zmod2_cases a with rfl | rfl <;> simp [eps2, epsS]

lemma prod_epsS {α : Type*} (S : Finset α) (f : α → ZMod 2) :
    ∏ e ∈ S, epsS (f e) = epsS (∑ e ∈ S, f e) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [epsS]
  | insert a S ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, epsS_add]

/-- Sign monomial over an edge set `S`. -/
def smono (S : Finset (Fin n × Fin n)) (M : Mat n) : SignType :=
  ∏ e ∈ S, SignType.sign (M e.1 e.2)

/-- **How a reflection acts on a sign monomial**: it multiplies it by `(−1)^(flipPar d S)`. -/
theorem smono_refl (S : Finset (Fin n × Fin n)) (d : Fin n → ZMod 2) (M : Mat n) :
    smono S (refl d M) = epsS (flipPar d S) * smono S M := by
  unfold smono flipPar refl
  have h : ∀ e ∈ S, SignType.sign (eps2 (d e.1) * eps2 (d e.2) * M e.1 e.2) =
      epsS (d e.1 + d e.2) * SignType.sign (M e.1 e.2) := by
    intro e _
    rw [sign_mul, sign_mul, sign_eps2, sign_eps2, epsS_add]
  rw [Finset.prod_congr rfl h, Finset.prod_mul_distrib, prod_epsS]

/-- **At most `n − 1` sign bits can be scrambled jointly.** If reflections can produce every flip
pattern on `k` sign monomials, then `k ≤ n − 1`. (Reflections `d` and `d + 1` act alike, so only
`2^(n−1)` flip patterns exist.) *Known but our reading.* -/
theorem steering_bits_le {m k : ℕ} (S : Fin k → Finset (Fin (m + 1) × Fin (m + 1)))
    (hsurj : ∀ u : Fin k → ZMod 2, ∃ d, ∀ i, flipPar d (S i) = u i) : k ≤ m := by
  have two : (2 : ZMod 2) = 0 := by decide
  have hnorm : ∀ (d : Fin (m + 1) → ZMod 2) (T : Finset (Fin (m + 1) × Fin (m + 1))),
      flipPar (fun v => d v - d 0) T = flipPar d T := by
    intro d T
    unfold flipPar
    refine Finset.sum_congr rfl (fun e _ => ?_)
    linear_combination (-(d 0)) * two
  let φ : (Fin m → ZMod 2) → (Fin k → ZMod 2) := fun x i => flipPar (Fin.cons 0 x) (S i)
  have hφ : Function.Surjective φ := by
    intro u
    obtain ⟨d, hd⟩ := hsurj u
    refine ⟨fun i => d i.succ - d 0, ?_⟩
    have hcons : (Fin.cons 0 (fun i : Fin m => d i.succ - d 0) : Fin (m + 1) → ZMod 2) =
        fun v => d v - d 0 := by
      funext v
      refine Fin.cases ?_ (fun i => ?_) v
      · simp
      · simp
    funext i
    simp only [φ, hcons, hnorm, hd i]
  have hcard := Fintype.card_le_of_surjective φ hφ
  simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin] at hcard
  exact (Nat.pow_le_pow_iff_right (by norm_num)).mp hcard

end SoN

/-! ## 3. Goal 3: a symmetry that fixes the shares makes the steering independent of them -/

section Symmetry

variable {Ω D V : Type*} {mΩ : MeasurableSpace Ω}

/-- **Equidistribution.** If maps `T d` preserve `μ`, an event `E` is invariant under them, and the
steering variable `G` is moved by them through injective maps `act d`, then `G = v` and
`G = act d v` have the same probability on `E`. *Textbook.* -/
theorem equidistributed {μ : Measure Ω} (T : D → Ω → Ω) (hT : ∀ d, MeasurePreserving (T d) μ μ)
    (G : Ω → V) (act : D → V → V) (hact : ∀ d, Function.Injective (act d))
    (hGT : ∀ d ω, G (T d ω) = act d (G ω)) (E : Set Ω) (hE : ∀ d, T d ⁻¹' E = E)
    (hm : ∀ v, MeasurableSet (G ⁻¹' {v} ∩ E)) (d : D) (v : V) :
    μ (G ⁻¹' {act d v} ∩ E) = μ (G ⁻¹' {v} ∩ E) := by
  have hpre : T d ⁻¹' (G ⁻¹' {act d v} ∩ E) = G ⁻¹' {v} ∩ E := by
    rw [Set.preimage_inter, hE d]
    congr 1
    ext ω
    simp [hGT, (hact d).eq_iff]
  rw [← hpre, (hT d).measure_preimage (hm _).nullMeasurableSet]

/-- **Goal 3 (abstract).** If moreover `G` lies almost surely in a set `O` on which the maps act
transitively, then `G` is independent of every invariant event:
`P(G ∈ A, E) = P(G ∈ A)·P(E)`. *Known but our reading.* -/
theorem indep_of_transitive {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype V]
    (T : D → Ω → Ω) (hT : ∀ d, MeasurePreserving (T d) μ μ)
    (G : Ω → V) (act : D → V → V) (hact : ∀ d, Function.Injective (act d))
    (hGT : ∀ d ω, G (T d ω) = act d (G ω)) (hGm : ∀ v, MeasurableSet (G ⁻¹' {v}))
    (O : Set V) (hO : μ (G ⁻¹' Oᶜ) = 0) (htrans : ∀ v ∈ O, ∀ v' ∈ O, ∃ d, act d v' = v)
    (A : Set V) (E : Set Ω) (hEm : MeasurableSet E) (hE : ∀ d, T d ⁻¹' E = E) :
    μ (G ⁻¹' A ∩ E) = μ (G ⁻¹' A) * μ E := by
  classical
  -- O is nonempty
  have hOne : O.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Set.compl_empty, Set.preimage_univ, measure_univ] at hO
    exact one_ne_zero hO
  obtain ⟨v0, hv0⟩ := hOne
  -- the probability of `G = v` on an invariant event
  have hval : ∀ F : Set Ω, MeasurableSet F → (∀ d, T d ⁻¹' F = F) → ∀ v,
      μ (G ⁻¹' {v} ∩ F) = if v ∈ O then μ (G ⁻¹' {v0} ∩ F) else 0 := by
    intro F hFm hF v
    split_ifs with hv
    · obtain ⟨d, hd⟩ := htrans v hv v0 hv0
      rw [← hd]
      exact equidistributed T hT G act hact hGT F hF (fun w => (hGm w).inter hFm) d v0
    · refine measure_mono_null (fun ω hω => ?_) hO
      have : G ω = v := hω.1
      simp [this, hv]
  -- split by the value of `G`
  have hsplit : ∀ (B : Set V) (F : Set Ω), MeasurableSet F → (∀ d, T d ⁻¹' F = F) →
      μ (G ⁻¹' B ∩ F) = ((univ.filter (fun v => v ∈ B ∧ v ∈ O)).card : ENNReal) *
        μ (G ⁻¹' {v0} ∩ F) := by
    intro B F hFm hF
    have hU : G ⁻¹' B ∩ F = ⋃ v ∈ univ.filter (· ∈ B), (G ⁻¹' {v} ∩ F) := by
      ext ω; simp
    rw [hU, measure_biUnion_finset (fun v _ w _ hvw => Set.disjoint_left.mpr
      (fun ω h1 h2 => hvw (h1.1.symm.trans h2.1))) (fun v _ => (hGm v).inter hFm)]
    rw [Finset.sum_congr rfl (fun v _ => hval F hFm hF v)]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      Finset.filter_filter]
  have hEuniv : ∀ d, T d ⁻¹' (Set.univ : Set Ω) = Set.univ := fun _ => Set.preimage_univ
  have h1 := hsplit A E hEm hE
  have h2 := hsplit A Set.univ MeasurableSet.univ hEuniv
  have h3 := hsplit Set.univ E hEm hE
  have h4 := hsplit Set.univ Set.univ MeasurableSet.univ hEuniv
  simp only [Set.inter_univ, Set.preimage_univ, Set.univ_inter, Set.mem_univ, true_and] at h1 h2 h3 h4
  rw [measure_univ] at h4
  rw [h1, h2, h3]
  calc ((univ.filter (fun v => v ∈ A ∧ v ∈ O)).card : ENNReal) * μ (G ⁻¹' {v0} ∩ E)
      = (univ.filter (fun v => v ∈ A ∧ v ∈ O)).card * μ (G ⁻¹' {v0} ∩ E) *
          ((univ.filter (fun v => v ∈ O)).card * μ (G ⁻¹' {v0})) := by rw [← h4, mul_one]
    _ = _ := by ring

end Symmetry


/-! ## 4. The `so(n)` world: sign steering is independent of the shares (Goal 3), and the race
holds for sign-steered walkers (Goal 4) -/

section World

variable {n k : ℕ}

/-- All subsets of `SignType` are events. -/
def signTypeMS : MeasurableSpace SignType := ⊤

attribute [local instance] signTypeMS

lemma signType_msc : MeasurableSingletonClass SignType :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

attribute [local instance] signType_msc

lemma signType_mul2 : MeasurableMul₂ SignType := ⟨measurable_of_countable _⟩

attribute [local instance] signType_mul2

lemma measurable_sign_real : Measurable (fun x : ℝ => SignType.sign x) := by
  refine measurable_to_countable' (fun s => ?_)
  have hs : s = 0 ∨ s = 1 ∨ s = -1 := by revert s; decide
  rcases hs with rfl | rfl | rfl
  · have : (fun x : ℝ => SignType.sign x) ⁻¹' {0} = {0} := by ext x; simp
    rw [this]; exact measurableSet_singleton 0
  · have : (fun x : ℝ => SignType.sign x) ⁻¹' {1} = Set.Ioi 0 := by
      ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ioi]; exact sign_eq_one_iff
    rw [this]; exact measurableSet_Ioi
  · have : (fun x : ℝ => SignType.sign x) ⁻¹' {-1} = Set.Iio 0 := by
      ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Iio]
      exact sign_eq_neg_one_iff
    rw [this]; exact measurableSet_Iio

lemma measurable_coord (i j : Fin n) : Measurable (fun M : Mat n => M i j) :=
  (measurable_pi_apply j).comp (measurable_pi_apply i)

lemma measurable_share : Measurable (share : Mat n → Mat n) := by
  refine measurable_pi_iff.mpr (fun i => measurable_pi_iff.mpr (fun j => ?_))
  exact ((measurable_coord i j).pow_const 2).div
    (Finset.measurable_fun_sum _ fun a _ => Finset.measurable_fun_sum _ fun b _ =>
      (measurable_coord a b).pow_const 2)

/-- **Steering vector**: `k` sign monomials, the `i`-th over edge set `S i` read at step `tS i`. The
walkers move by these signs only. -/
def steer (Φ : Mat n → Mat n) (tS : Fin k → ℕ) (S : Fin k → Finset (Fin n × Fin n)) (M : Mat n) :
    Fin k → SignType :=
  fun i => smono (S i) (Φ^[tS i] M)

/-- How a reflection moves the steering vector. -/
def actSteer (S : Fin k → Finset (Fin n × Fin n)) (d : Fin n → ZMod 2) (v : Fin k → SignType) :
    Fin k → SignType :=
  fun i => epsS (flipPar d (S i)) * v i

lemma measurable_steer {Φ : Mat n → Mat n} (hΦm : Measurable Φ) (tS : Fin k → ℕ)
    (S : Fin k → Finset (Fin n × Fin n)) : Measurable (steer Φ tS S) := by
  refine measurable_pi_iff.mpr (fun i => ?_)
  exact Finset.measurable_fun_prod
    (f := fun (e : Fin n × Fin n) (M : Mat n) => SignType.sign ((Φ^[tS i] M) e.1 e.2)) _
    (fun e _ => measurable_sign_real.comp ((measurable_coord e.1 e.2).comp (hΦm.iterate (tS i))))

lemma iterate_refl {Φ : Mat n → Mat n} (hΦ : ∀ d M, Φ (refl d M) = refl d (Φ M)) (t : ℕ)
    (d : Fin n → ZMod 2) (M : Mat n) : Φ^[t] (refl d M) = refl d (Φ^[t] M) := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [Function.iterate_succ_apply', ih, hΦ]

lemma steer_refl {Φ : Mat n → Mat n} (hΦ : ∀ d M, Φ (refl d M) = refl d (Φ M)) (tS : Fin k → ℕ)
    (S : Fin k → Finset (Fin n × Fin n)) (d : Fin n → ZMod 2) (M : Mat n) :
    steer Φ tS S (refl d M) = actSteer S d (steer Φ tS S M) := by
  funext i
  simp only [steer, actSteer, iterate_refl hΦ, smono_refl]

lemma actSteer_injective (S : Fin k → Finset (Fin n × Fin n)) (d : Fin n → ZMod 2) :
    Function.Injective (actSteer S d) := by
  intro v w h
  funext i
  have h1 := congrArg (fun x => epsS (flipPar d (S i)) * x) (congrFun h i)
  simpa [actSteer, ← mul_assoc, epsS_sq] using h1

lemma sign_pm : ∀ a b : SignType, a ≠ 0 → b ≠ 0 → a ≠ b → a = -b := by decide

lemma actSteer_transitive (S : Fin k → Finset (Fin n × Fin n))
    (hsurj : ∀ u : Fin k → ZMod 2, ∃ d, ∀ i, flipPar d (S i) = u i) :
    ∀ v ∈ {v : Fin k → SignType | ∀ i, v i ≠ 0}, ∀ v' ∈ {v : Fin k → SignType | ∀ i, v i ≠ 0},
      ∃ d, actSteer S d v' = v := by
  classical
  intro v hv v' hv'
  obtain ⟨d, hd⟩ := hsurj (fun i => if v i = v' i then 0 else 1)
  refine ⟨d, funext fun i => ?_⟩
  simp only [actSteer, hd i]
  split_ifs with h
  · simp [epsS, h]
  · rw [sign_pm (v i) (v' i) (hv i) (hv' i) h]
    simp (config := { decide := true }) [epsS]

/-- **Goal 3 (so(n)): sign steering is independent of the shares.** Hypotheses:
* `hinv`: the world's stationary law `μ` is invariant under every reflection (a modelling hypothesis;
  ergodicity is not proved);
* `hΦ`: the world's step map `Φ` commutes with reflections (true for the Euler and RK4 steps of the
  Euler top, `refl_eulerStep`, `refl_rk4Step`);
* `hsurj`: reflections produce every flip pattern on the `k` steering monomials (equivalently: their
  odd-degree vertex sets are linearly independent over `ZMod 2`; at most `n − 1` of them,
  `steering_bits_le`);
* `hnz`: almost surely no steering monomial is `0` (no wall exactly zero).
Then the steering vector is independent of all shares at any step `s`. *New to us.* -/
theorem steer_indep_shares {μ : Measure (Mat n)} [IsProbabilityMeasure μ]
    (hinv : ∀ d, MeasurePreserving (refl d) μ μ) {Φ : Mat n → Mat n} (hΦm : Measurable Φ)
    (hΦ : ∀ d M, Φ (refl d M) = refl d (Φ M)) (tS : Fin k → ℕ)
    (S : Fin k → Finset (Fin n × Fin n))
    (hsurj : ∀ u : Fin k → ZMod 2, ∃ d, ∀ i, flipPar d (S i) = u i)
    (hnz : μ {M | ∃ i, steer Φ tS S M i = 0} = 0) (s : ℕ) :
    Indep (MeasurableSpace.comap (fun M => share (Φ^[s] M)) inferInstance)
      (MeasurableSpace.comap (steer Φ tS S) ⊤) μ := by
  rw [Indep_iff]
  rintro _ _ ⟨B, hB, rfl⟩ ⟨A, -, rfl⟩
  have hGm : ∀ v, MeasurableSet (steer Φ tS S ⁻¹' {v}) := fun v =>
    measurable_steer hΦm tS S (measurableSet_singleton v)
  have hEm : MeasurableSet ((fun M => share (Φ^[s] M)) ⁻¹' B) :=
    (measurable_share.comp (hΦm.iterate s)) hB
  have hE : ∀ d, refl d ⁻¹' ((fun M => share (Φ^[s] M)) ⁻¹' B) =
      (fun M => share (Φ^[s] M)) ⁻¹' B := by
    intro d; ext M; simp [iterate_refl hΦ, share_refl]
  have hO : μ (steer Φ tS S ⁻¹' {v : Fin k → SignType | ∀ i, v i ≠ 0}ᶜ) = 0 := by
    convert hnz using 2
    ext M; simp
  have h := indep_of_transitive (fun d => refl d) hinv (steer Φ tS S) (actSteer S)
    (actSteer_injective S) (fun d M => steer_refl hΦ tS S d M) hGm _ hO
    (actSteer_transitive S hsurj) A _ hEm hE
  rw [Set.inter_comm, h, mul_comm]

/-- **Goal 4: sign-steered walkers keep the memoryless race.** Walkers move by the steering signs only
(`pos t w = Pos t w (steer …)`); the coin of walker `w` at step `s` is any function of the shares at
step `s` (`κ s w`). With the hypotheses of `steer_indep_shares`, and if the coins of distinct walkers
are independent heat coins with probability `θ` in the world's law (`hlaw`), then the race hypothesis
`TypeCoins` holds given all the steering information, hence given past, present and future positions.
*New to us.* -/
theorem sign_steered_race {μ : Measure (Mat n)} [IsProbabilityMeasure μ]
    (hinv : ∀ d, MeasurePreserving (refl d) μ μ) {Φ : Mat n → Mat n} (hΦm : Measurable Φ)
    (hΦ : ∀ d M, Φ (refl d M) = refl d (Φ M)) (tS : Fin k → ℕ)
    (S : Fin k → Finset (Fin n × Fin n))
    (hsurj : ∀ u : Fin k → ZMod 2, ∃ d, ∀ i, flipPar d (S i) = u i)
    (hnz : μ {M | ∃ i, steer Φ tS S M i = 0} = 0)
    {W ι : Type*} [Fintype W] [DecidableEq W] [DecidableEq ι]
    (Pos : ℕ → W → (Fin k → SignType) → ι) (κ : ℕ → W → Mat n → Bool)
    (hκ : ∀ s w, Measurable (κ s w)) {θ : ℝ} (s : ℕ)
    (hlaw : ∀ A : Finset W,
      ∫ M, ∏ w ∈ A, isHeat (fun w M => κ s w (share (Φ^[s] M))) w M ∂μ = θ ^ A.card)
    (c : ι) :
    TypeCoins μ (MeasurableSpace.comap (steer Φ tS S) ⊤)
      (fun w M => Pos s w (steer Φ tS S M)) (fun w M => κ s w (share (Φ^[s] M))) c θ := by
  intro A
  have hShm : Measurable (fun M : Mat n => share (Φ^[s] M)) :=
    measurable_share.comp (hΦm.iterate s)
  have hGm := measurable_steer hΦm tS S
  have h𝒢 : MeasurableSpace.comap (steer Φ tS S) ⊤ ≤ (MeasurableSpace.pi : MeasurableSpace (Mat n)) := by
    rintro _ ⟨A', -, rfl⟩
    exact hGm (Set.toFinite A').measurableSet
  have h𝒮 : MeasurableSpace.comap (fun M : Mat n => share (Φ^[s] M)) inferInstance ≤
      (MeasurableSpace.pi : MeasurableSpace (Mat n)) := hShm.comap_le
  have hind := steer_indep_shares hinv hΦm hΦ tS S hsurj hnz s
  let a : Mat n → ℝ := fun M => ∏ w ∈ A, inCell (fun w M => Pos s w (steer Φ tS S M)) c w M
  let h : Mat n → ℝ := fun M => ∏ w ∈ A, isHeat (fun w M => κ s w (share (Φ^[s] M))) w M
  have hsplit : (fun M => ∏ w ∈ A, inCell (fun w M => Pos s w (steer Φ tS S M)) c w M *
      isHeat (fun w M => κ s w (share (Φ^[s] M))) w M) = a * h := by
    funext M; simp only [a, h, Pi.mul_apply, Finset.prod_mul_distrib]
  have hpos : ∀ w, MeasurableSet[MeasurableSpace.comap (steer Φ tS S) ⊤]
      {M | Pos s w (steer Φ tS S M) = c} := fun w =>
    ⟨{v | Pos s w v = c}, MeasurableSpace.measurableSet_top, rfl⟩
  have htyp : ∀ w, MeasurableSet[MeasurableSpace.comap (fun M : Mat n => share (Φ^[s] M))
      inferInstance] {M | κ s w (share (Φ^[s] M)) = true} := fun w =>
    ⟨{x | κ s w x = true}, hκ s w (measurableSet_singleton true), rfl⟩
  have ham : Measurable[MeasurableSpace.comap (steer Φ tS S) ⊤] a :=
    Finset.measurable_fun_prod
      (f := fun w M => inCell (fun w M => Pos s w (steer Φ tS S M)) c w M) A
      (fun w _ => measurable_inCell (hpos w))
  have hhm : Measurable[MeasurableSpace.comap (fun M : Mat n => share (Φ^[s] M)) inferInstance] h :=
    Finset.measurable_fun_prod
      (f := fun w M => isHeat (fun w M => κ s w (share (Φ^[s] M))) w M) A
      (fun w _ => measurable_isHeat (htyp w))
  have hhb : ∀ M, |h M| ≤ 1 := by
    intro M
    simp only [h]
    rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun w _ => abs_isHeat_le _ _ _)
  have hab : ∀ M, |a M| ≤ 1 := abs_prod_inCell_le _ c A
  have hhi : Integrable h μ := integrable_of_bdd (hhm.mono h𝒮 le_rfl) 1 hhb
  have hahi : Integrable (a * h) μ :=
    integrable_of_bdd ((ham.mono h𝒢 le_rfl).mul (hhm.mono h𝒮 le_rfl)) 1 (fun M => by
      rw [Pi.mul_apply]; exact abs_mul_le_one (hab M) (hhb M))
  have hl : ∫ M, h M ∂μ = θ ^ A.card := hlaw A
  show μ[fun M => ∏ w ∈ A, inCell (fun w M => Pos s w (steer Φ tS S M)) c w M *
      isHeat (fun w M => κ s w (share (Φ^[s] M))) w M | _] =ᵐ[μ] _
  rw [hsplit]
  refine (condExp_mul_of_stronglyMeasurable_left ham.stronglyMeasurable hahi hhi).trans ?_
  filter_upwards [condExp_indep_eq h𝒮 h𝒢 hhm.stronglyMeasurable hind] with M hM
  rw [Pi.mul_apply, hM, hl]
  simp only [a]
  ring

/-- **Goal 4, present and future positions.** The same race holds given any smaller information `𝒢'`
(for example: the present and future positions) that still knows where the walkers are at step `s`.
-/
theorem sign_steered_race_future {μ : Measure (Mat n)} [IsProbabilityMeasure μ]
    (hinv : ∀ d, MeasurePreserving (refl d) μ μ) {Φ : Mat n → Mat n} (hΦm : Measurable Φ)
    (hΦ : ∀ d M, Φ (refl d M) = refl d (Φ M)) (tS : Fin k → ℕ)
    (S : Fin k → Finset (Fin n × Fin n))
    (hsurj : ∀ u : Fin k → ZMod 2, ∃ d, ∀ i, flipPar d (S i) = u i)
    (hnz : μ {M | ∃ i, steer Φ tS S M i = 0} = 0)
    {W ι : Type*} [Fintype W] [DecidableEq W] [DecidableEq ι]
    (Pos : ℕ → W → (Fin k → SignType) → ι) (κ : ℕ → W → Mat n → Bool)
    (hκ : ∀ s w, Measurable (κ s w)) {θ : ℝ} (s : ℕ)
    (hlaw : ∀ A : Finset W,
      ∫ M, ∏ w ∈ A, isHeat (fun w M => κ s w (share (Φ^[s] M))) w M ∂μ = θ ^ A.card)
    (c : ι) {𝒢' : MeasurableSpace (Mat n)} (h𝒢' : 𝒢' ≤ MeasurableSpace.comap (steer Φ tS S) ⊤)
    (hpos : ∀ w, MeasurableSet[𝒢'] {M | Pos s w (steer Φ tS S M) = c}) :
    TypeCoins μ 𝒢' (fun w M => Pos s w (steer Φ tS S M)) (fun w M => κ s w (share (Φ^[s] M)))
      c θ := by
  have hGm := measurable_steer hΦm tS S
  have h𝒢 : MeasurableSpace.comap (steer Φ tS S) ⊤ ≤ (MeasurableSpace.pi : MeasurableSpace (Mat n)) := by
    rintro _ ⟨A', -, rfl⟩
    exact hGm (Set.toFinite A').measurableSet
  exact TypeCoins.mono h𝒢' h𝒢 hpos
    (sign_steered_race hinv hΦm hΦ tS S hsurj hnz Pos κ hκ s hlaw c)

end World

/-! ## 5. Goal 5: share-steered motion, carried pair bias -/

section Carried

variable {Ω W ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype W] [DecidableEq W] [DecidableEq ι]

omit [DecidableEq W] in
/-- **Pair bias bounds `E[Z | 𝒢]`.** Suppose that, given `𝒢`, the heat moment of every pair of walkers
both in cell `c` is within `δ` of `θ²` (`hpair`). This covers motion that depends on the shares, and
coins that are correlated with each other. Then `|E[Z | 𝒢]| ≤ (δ/3)·P`. *New to us.* -/
theorem approx_pairs_Z {μ : Measure Ω} [IsFiniteMeasure μ] {𝒢 : MeasurableSpace Ω}
    (h𝒢 : 𝒢 ≤ mΩ) {pos : W → Ω → ι} {typ : W → Ω → Bool} {c : ι} {θ δ : ℝ}
    (hpos : ∀ w, MeasurableSet[𝒢] {ω | pos w ω = c})
    (htyp : ∀ w, MeasurableSet[mΩ] {ω | typ w ω = true})
    (hpair : ∀ p ∈ (univ : Finset W).offDiag, ∀ᵐ ω ∂μ,
      |μ[fun ω => inCell pos c p.1 ω * isHeat typ p.1 ω * (inCell pos c p.2 ω * isHeat typ p.2 ω) | 𝒢]
        ω - θ ^ 2 * (inCell pos c p.1 ω * inCell pos c p.2 ω)| ≤
        δ * (inCell pos c p.1 ω * inCell pos c p.2 ω)) :
    ∀ᵐ ω ∂μ, |μ[fun ω => (heatPairCount pos typ c ω - θ ^ 2 * pairCount pos c ω) / 3 | 𝒢] ω| ≤
      δ / 3 * pairCount pos c ω := by
  have haG : ∀ w, Measurable[𝒢] (inCell pos c w) := fun w => measurable_inCell (hpos w)
  have ha : ∀ w, Measurable[mΩ] (inCell pos c w) := fun w => (haG w).mono h𝒢 le_rfl
  have hh : ∀ w, Measurable[mΩ] (isHeat typ w) := fun w => measurable_isHeat (htyp w)
  let f1 : W × W → Ω → ℝ := fun p ω =>
    inCell pos c p.1 ω * isHeat typ p.1 ω * (inCell pos c p.2 ω * isHeat typ p.2 ω)
  let f2 : W × W → Ω → ℝ := fun p ω => θ ^ 2 * (inCell pos c p.1 ω * inCell pos c p.2 ω)
  let g : W × W → Ω → ℝ := fun p => f1 p - f2 p
  have hf1i : ∀ p, Integrable (f1 p) μ := fun p =>
    integrable_of_bdd (((ha p.1).mul (hh p.1)).mul ((ha p.2).mul (hh p.2))) 1 (fun ω =>
      abs_mul_le_one (abs_mul_le_one (abs_inCell_le _ _ _ _) (abs_isHeat_le _ _ _))
        (abs_mul_le_one (abs_inCell_le _ _ _ _) (abs_isHeat_le _ _ _)))
  have hf2G : ∀ p, StronglyMeasurable[𝒢] (f2 p) := fun p =>
    (((haG p.1).mul (haG p.2)).const_mul (θ ^ 2)).stronglyMeasurable
  have hf2i : ∀ p, Integrable (f2 p) μ := fun p =>
    (integrable_of_bdd ((ha p.1).mul (ha p.2)) 1 (fun ω =>
      abs_mul_le_one (abs_inCell_le _ _ _ _) (abs_inCell_le _ _ _ _))).const_mul (θ ^ 2)
  have hgi : ∀ p, Integrable (g p) μ := fun p => (hf1i p).sub (hf2i p)
  have hterm : ∀ p ∈ (univ : Finset W).offDiag, ∀ᵐ ω ∂μ,
      |μ[g p | 𝒢] ω| ≤ δ * (inCell pos c p.1 ω * inCell pos c p.2 ω) := by
    intro p hp
    have h2 : μ[f2 p | 𝒢] = f2 p := condExp_of_stronglyMeasurable h𝒢 (hf2G p) (hf2i p)
    filter_upwards [condExp_sub (hf1i p) (hf2i p) 𝒢, hpair p hp] with ω e1 e2
    show |μ[f1 p - f2 p | 𝒢] ω| ≤ _
    rw [e1, Pi.sub_apply, h2]
    exact e2
  have hZ : (fun ω => (heatPairCount pos typ c ω - θ ^ 2 * pairCount pos c ω) / 3) =
      (1 / 6 : ℝ) • ∑ p ∈ (univ : Finset W).offDiag, g p := by
    funext ω
    rw [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    simp only [g, f1, f2, Pi.sub_apply, Finset.sum_sub_distrib, ← Finset.mul_sum,
      heatPairCount, pairCount]
    ring
  rw [hZ]
  have hsum := condExp_finsetSum (μ := μ) (s := (univ : Finset W).offDiag) (f := g)
    (fun p _ => hgi p) 𝒢
  have hall : ∀ᵐ ω ∂μ, ∀ p ∈ (univ : Finset W).offDiag,
      |μ[g p | 𝒢] ω| ≤ δ * (inCell pos c p.1 ω * inCell pos c p.2 ω) :=
    (Filter.eventually_all_finset _).2 hterm
  filter_upwards [condExp_smul (μ := μ) (1 / 6 : ℝ) (∑ p ∈ (univ : Finset W).offDiag, g p) 𝒢,
    hsum, hall] with ω e1 e2 e3
  rw [e1, Pi.smul_apply, e2, Finset.sum_apply, smul_eq_mul]
  unfold pairCount
  calc |1 / 6 * ∑ p ∈ (univ : Finset W).offDiag, μ[g p | 𝒢] ω|
      = 1 / 6 * |∑ p ∈ (univ : Finset W).offDiag, μ[g p | 𝒢] ω| := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6)]
    _ ≤ 1 / 6 * ∑ p ∈ (univ : Finset W).offDiag, |μ[g p | 𝒢] ω| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)
    _ ≤ 1 / 6 * ∑ p ∈ (univ : Finset W).offDiag,
        δ * (inCell pos c p.1 ω * inCell pos c p.2 ω) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum e3) (by norm_num)
    _ = δ / 3 * ((∑ p ∈ (univ : Finset W).offDiag, inCell pos c p.1 ω * inCell pos c p.2 ω) / 2) := by
        rw [← Finset.mul_sum]; ring

omit [DecidableEq W] in
/-- **Goal 5: the merge factor from a carried pair bias.** Stage 8's setting with walker pair counts.
If, given `𝒢 s`, every pair heat moment in the cell is within `δ` of `θ²` and `r = δ/θ² < 1`, then
`|f − 1| ≤ 2r/(1 − r)`. For independent coins whose heat chances are within `ε` of `θ`,
`δ = 2θε + ε²` (`prod_near_sq`), giving run 904's `merge_factor_eps`. *New to us.* -/
theorem merge_factor_pairs {μ : Measure Ω} [IsProbabilityMeasure μ]
    {𝒢 : ℕ → MeasurableSpace Ω} (h𝒢 : ∀ s, 𝒢 s ≤ mΩ) {𝒲 : MeasurableSpace Ω} (h𝒲 : 𝒲 ≤ mΩ)
    {β θ δ : ℝ} (hβ : 0 < β) (hδ : 0 ≤ δ) (hθ : 0 < θ)
    {pos : ℕ → W → Ω → ι} {typ : ℕ → W → Ω → Bool} {c : ι} {n : ℕ → Ω → ℝ}
    (hpos : ∀ s w, MeasurableSet[𝒢 s] {ω | pos s w ω = c})
    (htyp : ∀ s w, MeasurableSet[mΩ] {ω | typ s w ω = true})
    (hpair : ∀ s, ∀ p ∈ (univ : Finset W).offDiag, ∀ᵐ ω ∂μ,
      |μ[fun ω => inCell (pos s) c p.1 ω * isHeat (typ s) p.1 ω *
          (inCell (pos s) c p.2 ω * isHeat (typ s) p.2 ω) | 𝒢 s] ω -
        θ ^ 2 * (inCell (pos s) c p.1 ω * inCell (pos s) c p.2 ω)| ≤
        δ * (inCell (pos s) c p.1 ω * inCell (pos s) c p.2 ω))
    (hPm : ∀ s i, s ≤ i → StronglyMeasurable[𝒢 s] (fun ω => pairCount (pos i) c ω))
    (hPW : ∀ t, StronglyMeasurable[𝒲] (fun ω => pairCount (pos t) c ω))
    (hcap : ∀ i ω, 0 ≤ β * pairCount (pos i) c ω ∧ β * pairCount (pos i) c ω ≤ 1)
    (hrec : ∀ t, μ[n (t + 1) | 𝒲] =ᵐ[μ] fun ω =>
      (1 - β * pairCount (pos t) c ω) * μ[n t | 𝒲] ω + heatPairCount (pos t) (typ t) c ω / 3)
    (hstart : μ[n 0 | 𝒲] =ᵐ[μ] fun _ => θ ^ 2 / (3 * β))
    (hZi : ∀ s, Integrable (fun ω =>
      (heatPairCount (pos s) (typ s) c ω - θ ^ 2 * pairCount (pos s) c ω) / 3) μ)
    (t : ℕ) (hnt : Integrable (n t) μ) (hPpos : 0 < ∫ ω, pairCount (pos t) c ω ∂μ)
    (hr : δ / θ ^ 2 < 1) :
    |(∫ ω, n t ω * pairCount (pos t) c ω ∂μ) /
        ((∫ ω, n t ω ∂μ) * ∫ ω, pairCount (pos t) c ω ∂μ) - 1| ≤
      2 * (δ / θ ^ 2) / (1 - δ / θ ^ 2) := by
  have hZb : ∀ s, ∀ᵐ ω ∂μ, |μ[fun ω => (heatPairCount (pos s) (typ s) c ω -
      θ ^ 2 * pairCount (pos s) c ω) / 3 | 𝒢 s] ω| ≤ δ / 3 * pairCount (pos s) c ω := fun s =>
    approx_pairs_Z (h𝒢 s) (hpos s) (htyp s) (hpair s)
  have hratio : δ / 3 / (β * (θ ^ 2 / (3 * β))) = δ / θ ^ 2 := by
    field_simp
  have h := merge_factor_robust (P := fun s ω => pairCount (pos s) c ω)
    (H := fun s ω => heatPairCount (pos s) (typ s) c ω) h𝒢 h𝒲 hβ (by positivity) hθ.ne' hPm hPW
    hcap hrec hstart hZb hZi t hnt hPpos (by rw [hratio]; exact hr)
  rw [hratio] at h
  exact h

end Carried

end

end TopDown.Quantum.RaceSteering
