import TopDown.Region.RegionIsMembrane
import TopDown.Quantum.GatherAndBell

/-!
# A pair's mark is settled where the two records meet: QUA-089 as a rule on links (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOT-113, QUA-090, QUA-091
**Shows:**
- `within_mono`, `within_self`, `within_link`, `within_trans`, `within_symm` (with every link's reverse, as `RegionBalance.Net` has), `half_way`: `Within t A M` and `Within t B M` give `Within (t + t) A B`.
- `far_change_unseen` (places): for any net, any content type, any sequence of local steps, if two runs differ only at the place `B` (in their start and in `B`'s own step at any tick), then at every place `v` with `B` not within `t` links, the holdings at tick `t` are the same.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

noncomputable section

namespace TopDown.Quantum.RecordsMeet

open Finset TopDown.Region.RegionBalance TopDown.Region.RegionSettles TopDown.Horizon.OnesAndZeros TopDown.Quantum.GatherAndBell

variable {ι L : Type*}

/-! ## 1. At most `k` links -/

/-- `v` is reached from `u` along at most `k` links, each from its start to its end. -/
def Within (N : Net ι L) : ℕ → ι → ι → Prop
  | 0, u, v => u = v
  | k + 1, u, v => Within N k u v ∨ ∃ e, N.dst e = v ∧ Within N k u (N.src e)

variable (N : Net ι L)

theorem within_mono {j k : ℕ} {u v : ι} (hjk : j ≤ k) (h : Within N j u v) : Within N k u v := by
  induction hjk with
  | refl => exact h
  | step _ ih => exact Or.inl ih

theorem within_self (k : ℕ) (u : ι) : Within N k u u :=
  within_mono N (Nat.zero_le k) (show u = u from rfl)

theorem within_link (e : L) : Within N 1 (N.src e) (N.dst e) :=
  Or.inr ⟨e, rfl, show N.src e = N.src e from rfl⟩

theorem within_snoc {k : ℕ} {u : ι} {e : L} (h : Within N k u (N.src e)) :
    Within N (k + 1) u (N.dst e) :=
  Or.inr ⟨e, rfl, h⟩

theorem within_trans {j k : ℕ} {u w v : ι} (h1 : Within N j u w) (h2 : Within N k w v) :
    Within N (j + k) u v := by
  induction k generalizing v with
  | zero =>
    have h2' : w = v := h2
    subst h2'
    simpa using h1
  | succ k ih =>
    rcases h2 with h2 | ⟨e, he, h2⟩
    · exact Or.inl (ih h2)
    · exact Or.inr ⟨e, he, ih h2⟩

/-- With every link's reverse, `Within` goes both ways. -/
theorem within_symm {k : ℕ} {u v : ι} (h : Within N k u v) : Within N k v u := by
  induction k generalizing v with
  | zero => exact (show u = v from h).symm
  | succ k ih =>
    rcases h with h | ⟨e, he, h⟩
    · exact Or.inl (ih h)
    · have h1 : Within N 1 v (N.src e) := by
        have := within_link N (N.rev e)
        rwa [N.src_rev, N.dst_rev, he] at this
      have := within_trans N h1 (ih h)
      rwa [Nat.add_comm] at this

/-- **Half way**: a place within `t` links of both `A` and `B` puts them within `t + t`. -/
theorem half_way {t : ℕ} {A B M : ι} (hA : Within N t A M) (hB : Within N t B M) :
    Within N (t + t) A B :=
  within_trans N hA (within_symm N hB)

/-! ## 2. One link a tick, for holdings at places -/

/-- The state after `t` ticks, one step a tick (the step may change from tick to tick). -/
def run {S : Type*} (step : ℕ → S → S) (s₀ : S) : ℕ → S
  | 0 => s₀
  | t + 1 => step t (run step s₀ t)

theorem run_add {S : Type*} (step : ℕ → S → S) (s₀ : S) (T t : ℕ) :
    run step s₀ (T + t) = run (fun k => step (T + k)) (run step s₀ T) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    show step (T + t) (run step s₀ (T + t)) = step (T + t) (run (fun k => step (T + k)) _ t)
    rw [ih]

theorem run_same_before {S : Type*} (step step' : ℕ → S → S) (s₀ : S) (T : ℕ)
    (h : ∀ k, k < T → step k = step' k) : run step s₀ T = run step' s₀ T := by
  induction T with
  | zero => rfl
  | succ T ih =>
    show step T (run step s₀ T) = step' T (run step' s₀ T)
    rw [ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h T (Nat.lt_succ_self T)]

/-- One link a tick for a place's holding: what `v` holds after the step is fixed by what `v`
held and what the start places of the links arriving at `v` held. -/
def IsLocal {X : Type*} (step : (ι → X) → ι → X) : Prop :=
  ∀ s s' : ι → X, ∀ v, s v = s' v → (∀ e, N.dst e = v → s (N.src e) = s' (N.src e)) →
    step s v = step s' v

/-- **A change at `B` is not seen where `B` is not within `t` links.** Any net, any content, any
sequence of local steps; the two runs may differ in their start at `B` and in `B`'s own step at
any tick, nowhere else. -/
theorem far_change_unseen {X : Type*} (B : ι) (step step' : ℕ → (ι → X) → ι → X)
    (hloc : ∀ t, IsLocal N (step t))
    (hstep : ∀ t s v, v ≠ B → step t s v = step' t s v)
    (s₀ s₀' : ι → X) (hs : ∀ v, v ≠ B → s₀ v = s₀' v) :
    ∀ t v, ¬ Within N t B v → run step s₀ t v = run step' s₀' t v := by
  intro t
  induction t with
  | zero =>
    intro v hv
    apply hs
    rintro rfl
    exact hv (within_self N 0 v)
  | succ t ih =>
    intro v hv
    have hvB : v ≠ B := by
      rintro rfl
      exact hv (within_self N _ v)
    have hv' : ¬ Within N t B v := fun h => hv (Or.inl h)
    have hsrc : ∀ e, N.dst e = v → ¬ Within N t B (N.src e) :=
      fun e he h => hv (Or.inr ⟨e, he, h⟩)
    show step t (run step s₀ t) v = step' t (run step' s₀' t) v
    rw [← hstep t _ v hvB]
    exact hloc t _ _ v (ih v hv') (fun e he => ih _ (hsrc e he))

/-- **A change that starts at tick `T`.** If the two runs are the same everywhere before tick `T`
and differ afterwards only at `B`, a place `v` with `B` not within `t` links holds the same at
tick `T + t`. -/
theorem late_change_unseen {X : Type*} (B : ι) (T : ℕ) (step step' : ℕ → (ι → X) → ι → X)
    (hloc : ∀ t, IsLocal N (step t))
    (hbefore : ∀ k, k < T → step k = step' k)
    (hstep : ∀ t s v, v ≠ B → step t s v = step' t s v) (s₀ : ι → X) :
    ∀ t v, ¬ Within N t B v → run step s₀ (T + t) v = run step' s₀ (T + t) v := by
  intro t v hv
  rw [run_add, run_add, run_same_before step step' s₀ T hbefore]
  exact far_change_unseen N B (fun k => step (T + k)) (fun k => step' (T + k))
    (fun k => hloc (T + k)) (fun k s w hw => hstep (T + k) s w hw) _ _ (fun _ _ => rfl) t v hv

/-! ## 3. One link a tick, for amounts on links; the scattering tick -/

/-- One link a tick for amounts on links: what `m` sends after the step is fixed by what arrived
at the start place of `m` (the form of `RegionIsMembrane.tick_local`). -/
def LinkLocal {Y : Type*} (step : (L → Y) → L → Y) : Prop :=
  ∀ x y : L → Y, ∀ m, (∀ l, N.dst l = N.src m → x l = y l) → step x m = step y m

/-- **A change at `B` reaches a link's end no sooner than the links allow.** The two runs may
differ in what arrived at `B` at the start and in what `B` sends at any tick, nowhere else. -/
theorem far_change_unseen_links {Y : Type*} (B : ι) (step step' : ℕ → (L → Y) → L → Y)
    (hloc : ∀ t, LinkLocal N (step t))
    (hstep : ∀ t x m, N.src m ≠ B → step t x m = step' t x m)
    (x₀ x₀' : L → Y) (hx : ∀ l, N.dst l ≠ B → x₀ l = x₀' l) :
    ∀ t l, ¬ Within N t B (N.dst l) → run step x₀ t l = run step' x₀' t l := by
  intro t
  induction t with
  | zero =>
    intro l hl
    apply hx
    intro h
    exact hl (h ▸ within_self N 0 B)
  | succ t ih =>
    intro l hl
    have hsrc : N.src l ≠ B := by
      intro h
      apply hl
      have := within_mono N (Nat.succ_le_succ (Nat.zero_le t)) (within_link N l)
      rwa [h] at this
    show step t (run step x₀ t) l = step' t (run step' x₀' t) l
    rw [← hstep t _ l hsrc]
    apply hloc t
    intro l' hl'
    apply ih
    intro h
    rw [hl'] at h
    exact hl (within_snoc N h)

section Tick

variable [Fintype L] [DecidableEq ι]

/-- The scattering tick is link-local (`RegionIsMembrane.tick_local`). -/
theorem tick_link_local (q : ℝ) : LinkLocal N (TopDown.Region.RegionSettles.tick N q) :=
  fun x y m h => TopDown.Region.RegionIsMembrane.tick_local N q x y m h

/-- **Under the scattering tick a change at `B` is seen no sooner than the links allow.** Two
starts that differ only on the links arriving at `B`. -/
theorem tick_far_unseen (q : ℝ) (B : ι) (x₀ x₀' : L → ℝ) (hx : ∀ l, N.dst l ≠ B → x₀ l = x₀' l) :
    ∀ t l, ¬ Within N t B (N.dst l) →
      run (fun _ => TopDown.Region.RegionSettles.tick N q) x₀ t l =
        run (fun _ => TopDown.Region.RegionSettles.tick N q) x₀' t l :=
  far_change_unseen_links N B _ _ (fun _ => tick_link_local N q) (fun _ _ _ _ => rfl) x₀ x₀' hx

end Tick

/-! ## 4. The meeting: no sooner than the links allow -/

/-- **A mark at the meeting place that changes with both settings needs both within `t` links.**
The runs are indexed by `A`'s setting `a` and `B`'s setting `b`; `a` enters only at `A` (its start
and `A`'s own step), `b` only at `B`. `mark` is anything read off the meeting place's holding. -/
theorem meeting_no_sooner {X Z α β : Type*} (A B M : ι)
    (step : α → β → ℕ → (ι → X) → ι → X) (s₀ : α → β → ι → X)
    (hloc : ∀ a b t, IsLocal N (step a b t))
    (hA : ∀ a a' b t s v, v ≠ A → step a b t s v = step a' b t s v)
    (hA₀ : ∀ a a' b v, v ≠ A → s₀ a b v = s₀ a' b v)
    (hB : ∀ a b b' t s v, v ≠ B → step a b t s v = step a b' t s v)
    (hB₀ : ∀ a b b' v, v ≠ B → s₀ a b v = s₀ a b' v)
    (mark : X → Z) (t : ℕ)
    (hca : ∃ a a' b, mark (run (step a b) (s₀ a b) t M) ≠ mark (run (step a' b) (s₀ a' b) t M))
    (hcb : ∃ a b b', mark (run (step a b) (s₀ a b) t M) ≠ mark (run (step a b') (s₀ a b') t M)) :
    Within N t A M ∧ Within N t B M := by
  constructor
  · obtain ⟨a, a', b, h⟩ := hca
    by_contra hw
    apply h
    rw [far_change_unseen N A (step a b) (step a' b) (hloc a b) (hA a a' b) _ _ (hA₀ a a' b) t M hw]
  · obtain ⟨a, b, b', h⟩ := hcb
    by_contra hw
    apply h
    rw [far_change_unseen N B (step a b) (step a b') (hloc a b) (hB a b b') _ _ (hB₀ a b b') t M hw]

/-- **And half way**: the two reading places are then within `t + t` links of each other. -/
theorem meeting_half_way {X Z α β : Type*} (A B M : ι)
    (step : α → β → ℕ → (ι → X) → ι → X) (s₀ : α → β → ι → X)
    (hloc : ∀ a b t, IsLocal N (step a b t))
    (hA : ∀ a a' b t s v, v ≠ A → step a b t s v = step a' b t s v)
    (hA₀ : ∀ a a' b v, v ≠ A → s₀ a b v = s₀ a' b v)
    (hB : ∀ a b b' t s v, v ≠ B → step a b t s v = step a b' t s v)
    (hB₀ : ∀ a b b' v, v ≠ B → s₀ a b v = s₀ a b' v)
    (mark : X → Z) (t : ℕ)
    (hca : ∃ a a' b, mark (run (step a b) (s₀ a b) t M) ≠ mark (run (step a' b) (s₀ a' b) t M))
    (hcb : ∃ a b b', mark (run (step a b) (s₀ a b) t M) ≠ mark (run (step a b') (s₀ a b') t M)) :
    Within N (t + t) A B := by
  obtain ⟨h1, h2⟩ := meeting_no_sooner N A B M step s₀ hloc hA hA₀ hB hB₀ mark t hca hcb
  exact half_way N h1 h2

/-- **Nothing at a reading place changes with the far setting before the links allow**, whatever
the meeting place does and whatever it sends back. -/
theorem reading_place_blind {X α β : Type*} (A B : ι)
    (step : α → β → ℕ → (ι → X) → ι → X) (s₀ : α → β → ι → X)
    (hloc : ∀ a b t, IsLocal N (step a b t))
    (hB : ∀ a b b' t s v, v ≠ B → step a b t s v = step a b' t s v)
    (hB₀ : ∀ a b b' v, v ≠ B → s₀ a b v = s₀ a b' v) (a : α) (b b' : β) (t : ℕ)
    (hw : ¬ Within N t B A) :
    run (step a b) (s₀ a b) t A = run (step a b') (s₀ a b') t A :=
  far_change_unseen N B (step a b) (step a b') (hloc a b) (hB a b b') _ _ (hB₀ a b b') t A hw

/-! ## 5. Keep and add: a local rule that reaches the bound and only adds -/

/-- A place keeps what it holds and adds what arrived. -/
def keepAdd {E : Type*} (s : ι → Set E) (v : ι) : Set E :=
  s v ∪ {x | ∃ e, N.dst e = v ∧ x ∈ s (N.src e)}

theorem keepAdd_local {E : Type*} : IsLocal N (keepAdd N (E := E)) := by
  intro s s' v hv he
  unfold keepAdd
  rw [hv]
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨e, h1, h2⟩
    exact ⟨e, h1, he e h1 ▸ h2⟩
  · rintro ⟨e, h1, h2⟩
    exact ⟨e, h1, (he e h1).symm ▸ h2⟩

/-- **Held exactly when within reach**: under `keepAdd` an entry is held at `v` at tick `t`
exactly when it started at a place within `t` links of `v`. -/
theorem keepAdd_holds_iff {E : Type*} (s₀ : ι → Set E) (x : E) :
    ∀ t v, x ∈ run (fun _ => keepAdd N) s₀ t v ↔ ∃ u, x ∈ s₀ u ∧ Within N t u v := by
  intro t
  induction t with
  | zero =>
    intro v
    constructor
    · intro h; exact ⟨v, h, show v = v from rfl⟩
    · rintro ⟨u, hu, huv⟩
      have huv' : u = v := huv
      exact huv' ▸ hu
  | succ t ih =>
    intro v
    show x ∈ keepAdd N (run (fun _ => keepAdd N) s₀ t) v ↔ _
    unfold keepAdd
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro (h | ⟨e, he, h⟩)
      · obtain ⟨u, hu, hw⟩ := (ih v).1 h
        exact ⟨u, hu, Or.inl hw⟩
      · obtain ⟨u, hu, hw⟩ := (ih _).1 h
        exact ⟨u, hu, Or.inr ⟨e, he, hw⟩⟩
    · rintro ⟨u, hu, hw | ⟨e, he, hw⟩⟩
      · exact Or.inl ((ih v).2 ⟨u, hu, hw⟩)
      · exact Or.inr ⟨e, he, (ih _).2 ⟨u, hu, hw⟩⟩

/-- **It only adds**: nothing held is ever lost. -/
theorem keepAdd_only_adds {E : Type*} (s₀ : ι → Set E) (t : ℕ) (v : ι) :
    run (fun _ => keepAdd N) s₀ t v ⊆ run (fun _ => keepAdd N) s₀ (t + 1) v :=
  fun _ h => Or.inl h

/-- **The meeting place holds both records exactly when both reading places are within reach.**
`eA` starts only at `A`, `eB` only at `B`. -/
theorem meeting_holds_both {E : Type*} (s₀ : ι → Set E) (A B M : ι) (eA eB : E)
    (hA : eA ∈ s₀ A) (hA' : ∀ u, u ≠ A → eA ∉ s₀ u)
    (hB : eB ∈ s₀ B) (hB' : ∀ u, u ≠ B → eB ∉ s₀ u) (t : ℕ) :
    (eA ∈ run (fun _ => keepAdd N) s₀ t M ∧ eB ∈ run (fun _ => keepAdd N) s₀ t M) ↔
      (Within N t A M ∧ Within N t B M) := by
  have key : ∀ (e : E) (P : ι), e ∈ s₀ P → (∀ u, u ≠ P → e ∉ s₀ u) →
      (e ∈ run (fun _ => keepAdd N) s₀ t M ↔ Within N t P M) := by
    intro e P hP hP'
    rw [keepAdd_holds_iff]
    constructor
    · rintro ⟨u, hu, hw⟩
      by_cases h : u = P
      · exact h ▸ hw
      · exact absurd hu (hP' u h)
    · intro hw; exact ⟨P, hP, hw⟩
  rw [key eA A hA hA', key eB B hB hB']

/-! ## 6. What a record before it is whole must carry -/

/-- A correlation of marks is at most one in size. -/
theorem corr_abs_le_one (A B : ℕ → Bool) (N : ℕ) (hN : 0 < N) : |corr A B N| ≤ 1 := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  unfold corr
  rw [abs_div, abs_of_pos hN', div_le_one hN']
  calc |∑ n ∈ range N, sgn (A n) * sgn (B n)|
      ≤ ∑ n ∈ range N, |sgn (A n) * sgn (B n)| := abs_sum_le_sum_abs _ _
    _ = ∑ _n ∈ range N, (1 : ℝ) := by
        apply sum_congr rfl
        intro n _
        cases A n <;> cases B n <;> norm_num [sgn]
    _ = N := by simp

/-- **A record blind to its own place's setting gives at most 2.** `rA x` is what reaches the
meeting place from `A` when `A`'s setting is `x`, `rB y` from `B`; the meeting place makes both
marks of pair `n` by any rule `mark` (with anything fixed before inside it). If `rA` is the same for
both of `A`'s settings, Bell's sum of the meeting's marks is at most 2 in size, for every `N ≥ 1`. -/
theorem blind_record_at_most_two {R R' : Type*} (rA : Bool → R) (rB : Bool → R')
    (mark : R → R' → ℕ → Bool × Bool) (hblind : rA false = rA true) (N : ℕ) (hN : 0 < N) :
    |corr (fun n => (mark (rA false) (rB false) n).1) (fun n => (mark (rA false) (rB false) n).2) N
      - corr (fun n => (mark (rA false) (rB true) n).1) (fun n => (mark (rA false) (rB true) n).2) N
      + corr (fun n => (mark (rA true) (rB false) n).1) (fun n => (mark (rA true) (rB false) n).2) N
      + corr (fun n => (mark (rA true) (rB true) n).1) (fun n => (mark (rA true) (rB true) n).2) N|
      ≤ 2 := by
  rw [← hblind]
  have h := corr_abs_le_one (fun n => (mark (rA false) (rB false) n).1)
    (fun n => (mark (rA false) (rB false) n).2) N hN
  have e : ∀ u v : ℝ, u - v + u + v = 2 * u := fun u v => by ring
  rw [e, abs_mul, abs_two]
  linarith

/-- **The share each side alone sees is such a record**: the grid summed over the other side is
the same for both of `A`'s settings (`grid_side_share`), so a meeting fed only the two shares gives
at most 2. -/
theorem share_record_at_most_two (a₀ a₁ b₀ b₁ : ℝ)
    (mark : ℝ → ℝ → ℕ → Bool × Bool) (N : ℕ) (hN : 0 < N) :
    let rA : Bool → ℝ := fun x =>
      Real.cos (b₀ - (if x then a₁ else a₀)) ^ 2 / 2 + Real.sin (b₀ - (if x then a₁ else a₀)) ^ 2 / 2
    let rB : Bool → ℝ := fun y =>
      Real.cos ((if y then b₁ else b₀) - a₀) ^ 2 / 2 + Real.sin ((if y then b₁ else b₀) - a₀) ^ 2 / 2
    |corr (fun n => (mark (rA false) (rB false) n).1) (fun n => (mark (rA false) (rB false) n).2) N
      - corr (fun n => (mark (rA false) (rB true) n).1) (fun n => (mark (rA false) (rB true) n).2) N
      + corr (fun n => (mark (rA true) (rB false) n).1) (fun n => (mark (rA true) (rB false) n).2) N
      + corr (fun n => (mark (rA true) (rB true) n).1) (fun n => (mark (rA true) (rB true) n).2) N|
      ≤ 2 := by
  intro rA rB
  apply blind_record_at_most_two rA rB mark _ N hN
  simp only [rA, Bool.false_eq_true, ite_false, ite_true]
  rw [grid_side_share, grid_side_share]

/-- **A record that is the setting itself passes**: the meeting place, holding both settings, runs
`GatherAndBell`'s pair counter (A's mark `markA`, B's `markB a b`); at Bell's settings Bell's sum is
above 2 from eight pairs on (`pair_bell_above_two`, reused). -/
theorem setting_record_above_two (N : ℕ) (hN : 8 ≤ N) :
    2 < corr markA (markB 0 (Real.pi / 8)) N - corr markA (markB 0 (3 * Real.pi / 8)) N
      + corr markA (markB (Real.pi / 4) (Real.pi / 8)) N
      + corr markA (markB (Real.pi / 4) (3 * Real.pi / 8)) N :=
  pair_bell_above_two N hN

/-! ## 7. The means at the meeting -/

/-- **Ones at the meeting, settings pair by pair**: the counter fed `cos²(bₙ − aₙ)` is never ahead
of the running sum and never a whole one behind (the running sum is the mean of a chance
`cos²(bₙ − aₙ)` a pair). -/
theorem meeting_ones_close (a b : ℕ → ℝ) (N : ℕ) :
    0 ≤ total (fun n => Real.cos (b n - a n) ^ 2) N
        - ones (carry (fun n => Real.cos (b n - a n) ^ 2) 0) N ∧
      total (fun n => Real.cos (b n - a n) ^ 2) N
        - ones (carry (fun n => Real.cos (b n - a n) ^ 2) 0) N < 1 :=
  carry_within_one _ (fun _ => sq_nonneg _) (fun _ => Real.cos_sq_le_one _) N

/-- **At fixed settings**: `N·cos²(b − a) − 1 < ones ≤ N·cos²(b − a)`. -/
theorem meeting_ones_fixed (a b : ℝ) (N : ℕ) :
    (N : ℝ) * Real.cos (b - a) ^ 2 - 1 < ones (same a b) N ∧
      (ones (same a b) N : ℝ) ≤ N * Real.cos (b - a) ^ 2 := by
  obtain ⟨h1, h2⟩ := carry_within_one (fun _ => Real.cos (b - a) ^ 2) (fun _ => sq_nonneg _)
    (fun _ => Real.cos_sq_le_one _) N
  rw [total_const] at h1 h2
  unfold same
  constructor <;> linarith

/-- **The correlation at the meeting**, within `2/N` of `cos 2(b − a)` (`pair_corr_close`, reused). -/
theorem meeting_corr_close (a b : ℝ) (N : ℕ) (hN : 0 < N) :
    Real.cos (2 * (b - a)) - 2 / N < corr markA (markB a b) N ∧
      corr markA (markB a b) N ≤ Real.cos (2 * (b - a)) :=
  pair_corr_close a b N hN

end TopDown.Quantum.RecordsMeet
