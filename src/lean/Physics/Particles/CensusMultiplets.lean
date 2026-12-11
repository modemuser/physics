import Physics.Particles.Census
import Physics.Particles.TwoFives

/-!
# The 248 states as 99 multiplets of colour, weak isospin and hypercharge

**Records:** CRY-892
**Shows:**
- Shown (exact finite checks over the `240` certified roots and `8` Cartan wires; no `sorry`, no new axiom, no `native_decide`).**
- §1 The `248` states (`allStates_length`, `allStates_nodup`): `240` roots `rl` plus `8` Cartan wires `wireList`. `cartanInv30_mul_cartanMat`, `cartan_linear_independent`: the `8` wire vectors have determinant `±30 ≠ 0` and are linearly independent over `ℤ` (spanning the Cartan space).
- §2 Quantum numbers (`smWeight`, `hyp6_eq_neg_pair_hyperY`, `elec3_eq_sm`, `fvecHyp6_eq`, `fvecColZero_eq`): every root's hypercharge and colour-vanishing predicate are read directly off `TwoFives.fvec`, tying `TwoFives.addrTab` to `(colour, weak2, hyp6)`.
- §3 Standard-model representations (`SMRep`, `repWeights`, `repDim`): explicit weight multisets for `(1,1)`, `(3,1)`, `(3bar,1)`, `(1,2)`, `(3,2)`, `(3bar,2)`, `(1,3)`, `(8,1)`.
- §4 The `99` multiplets (`allSpecs`, `allSpecs_counts`, `otherSpecs_breakdown`, `all_multiplets_perm`, `all_multiplets_nodup`, `all_multiplets_sizes`, `other_sizes_detail`):
**Does not show:**
- E8 and its Bourbaki node order (`E8Storeys.E8`).
- Colour (`nodeOne` and `nodeThree`, nodes 1 and 3), weak isospin (`nodeTwo`, node 2), and hypercharge reading A (`Roof.hyperY`, `ChargeAbove.hypAVec`, `TwoFives.hyp6` = `6 Y`), together with the electric charge relation `6 Q = 3 (2 T3) + 6 Y` (`ChargeAbove.elecAVec`).
- The eight Cartan wires `CartanWire` spanning the 8-dimensional Cartan space: two colour wires (`nodeOne`, `nodeThree`), one weak wire (`nodeTwo`), one hypercharge wire (`Roof.hyperY`), and four room wires (`Roof.node 5`, `α7`, `α8`, `Roof.closing`, the simple roots of the room `A4`).
- The standard-model multiplet names (`ColourRep`, `WeakRep`, `SMRep`) and group labels (`gauge`, `matter`, `leptoquark`, `slab5`, `weakpair`, `coltrip`, `nocharge`).
**Rests on:** none (mathematics only)
-/

namespace Physics.Particles.CensusMultiplets

open Physics.E8.Storeys Matrix Physics.E8.Ground
open Physics.Tick.ThreeSixtyFours (V pairD mir)
open Physics.Particles.Families (Trip trip Copy eight lab α7 α8 mem_rl)
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Particles.ThreeAndTheFourth (nodeOne nodeTwo nodeThree)
open Physics.Particles.TwoFives
  (Fw Rw fvec rvec addr zeroVec setVec diffVec negV addrTab addr_table addrTab_nodup hyp6 hyp6_eq)

set_option maxHeartbeats 1000000

/-! ## §1 The 248 states: 240 roots and 8 Cartan wires -/

/-- The eight Cartan wire basis directions of E8, split into standard-model Cartan directions
(`col1`, `col3`, `weak2`, `hyper`) and the four room Cartan directions (`room1`..`room4`). -/
inductive CartanWire : Type
  | col1
  | col3
  | weak2
  | hyper
  | room1
  | room2
  | room3
  | room4
  deriving DecidableEq, Repr

/-- The ordered list of all 8 Cartan wires. -/
def wireList : List CartanWire :=
  [.col1, .col3, .weak2, .hyper, .room1, .room2, .room3, .room4]

theorem wireList_card : wireList.length = 8 ∧ wireList.Nodup := by decide

/-- Coefficient vector in E8 simple-root coordinates of each Cartan wire:
the two colour simple roots, the weak simple root, `Roof.hyperY`, and the four simple roots of
the room's `A4` (`node 6`, `α7`, `α8`, `Roof.closing`). -/
def wireVec : CartanWire → V
  | .col1 => nodeOne
  | .col3 => nodeThree
  | .weak2 => nodeTwo
  | .hyper => Physics.E8.Roof.hyperY
  | .room1 => ![0, 0, 0, 0, 0, 1, 0, 0]
  | .room2 => α7
  | .room3 => α8
  | .room4 => Physics.E8.Roof.closing

/-- The 8 Cartan wire vectors indexed by `Fin 8`. -/
def wireVecAt : Fin 8 → V :=
  ![nodeOne, nodeThree, nodeTwo, Physics.E8.Roof.hyperY,
    ![0, 0, 0, 0, 0, 1, 0, 0], α7, α8, Physics.E8.Roof.closing]

/-- The `8 × 8` matrix whose rows are the 8 Cartan wire vectors. -/
def cartanMat : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of fun i j => wireVecAt i j

/-- `30` times the exact integer inverse of `cartanMat`. -/
def cartanInv30 : Matrix (Fin 8) (Fin 8) ℤ := !![
  30, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 30, 0, 0, 0, 0, 0;
  0, 30, 0, 0, 0, 0, 0, 0;
  -10, -20, -15, 5, 0, 0, 0, 0;
  0, 0, 0, -6, -24, -18, -12, -6;
  0, 0, 0, 0, 30, 0, 0, 0;
  0, 0, 0, 0, 0, 30, 0, 0;
  0, 0, 0, 0, 0, 0, 30, 0]

theorem cartanMat_mul_cartanInv30 :
    ∀ i k : Fin 8, ∑ j : Fin 8, cartanMat i j * cartanInv30 j k = if i = k then 30 else 0 := by
  decide +kernel

theorem cartanInv30_mul_cartanMat :
    ∀ i k : Fin 8, ∑ j : Fin 8, cartanInv30 i j * cartanMat j k = if i = k then 30 else 0 := by
  decide +kernel

/-- The 8 Cartan wire vectors are linearly independent over `ℤ` (hence span the 8-dimensional
Cartan space over `ℚ`). -/
theorem cartan_linear_independent (c : Fin 8 → ℤ) (hc : ∑ i : Fin 8, c i • wireVecAt i = 0) :
    c = 0 := by
  have h1 : ∀ j : Fin 8, ∑ i : Fin 8, c i * cartanMat i j = 0 := by
    intro j
    have hj := congrFun hc j
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, cartanMat, Matrix.of_apply] using hj
  funext k
  have h2 : (30 : ℤ) * c k = ∑ j : Fin 8, (∑ i : Fin 8, c i * cartanMat i j) * cartanInv30 j k := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    have e : ∀ i : Fin 8, ∑ j : Fin 8, c i * cartanMat i j * cartanInv30 j k =
        c i * (if i = k then (30 : ℤ) else 0) := by
      intro i
      rw [← cartanMat_mul_cartanInv30 i k, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp_rw [e]
    simp
    ring
  simp_rw [h1] at h2
  simp at h2
  omega

/-- Orthogonality of the Cartan blocks: hypercharge and the four room wires pair to nought with
colour and weak, the four room wires pair to nought with hypercharge, and colour pairs to nought
with weak. -/
theorem wire_orthogonality :
    (∀ w ∈ [CartanWire.hyper, .room1, .room2, .room3, .room4],
      pairD (wireVec w) nodeOne = 0 ∧ pairD (wireVec w) nodeThree = 0 ∧
      pairD (wireVec w) nodeTwo = 0) ∧
    (∀ w ∈ [CartanWire.room1, .room2, .room3, .room4],
      pairD (wireVec w) Physics.E8.Roof.hyperY = 0) ∧
    (pairD (wireVec .col1) nodeTwo = 0 ∧ pairD (wireVec .col3) nodeTwo = 0) := by
  decide +kernel

/-- The 248 adjoint states of E8: the 240 roots and the 8 Cartan wires. -/
inductive State : Type
  | root (v : V)
  | wire (w : CartanWire)
  deriving DecidableEq

/-- All 248 states: the 240 certified roots followed by the 8 Cartan wires. -/
def allStates : List State := rl.map State.root ++ wireList.map State.wire

theorem rl_length : rl.length = 240 := by
  have h := congrArg List.length addr_table
  simp only [List.length_map] at h
  rw [h]
  decide +kernel

theorem allStates_length : allStates.length = 248 := by
  simp only [allStates, List.length_append, List.length_map, rl_length]
  decide

theorem allStates_nodup : allStates.Nodup := by
  rw [allStates, List.nodup_append]
  refine ⟨cert8.nodup_rootList.map (fun _ _ h => by cases h; rfl), by decide, ?_⟩
  simp only [List.mem_map]
  rintro _ ⟨_, _, rfl⟩ _ ⟨_, _, rfl⟩ h
  cases h

/-! ## §2 Quantum numbers `(colour, weak2, hyp6)` and fast extraction from `TwoFives.fvec` -/

/-- Colour weights: pairings with nodes 1 and 3. -/
def colour (v : V) : ℤ × ℤ := (pairD v nodeOne, pairD v nodeThree)

/-- Weak isospin weight `2 T3`: pairing with node 2 (same as `Census.weak`). -/
def weak2 (v : V) : ℤ := pairD v nodeTwo

/-- Standard-model weight `(colour, 2 T3, 6 Y)` of any of the 248 states.
Cartan wires carry zero weight under the Cartan generators. -/
def smWeight : State → (ℤ × ℤ) × ℤ × ℤ
  | .root v => (colour v, weak2 v, hyp6 v)
  | .wire _ => ((0, 0), 0, 0)

/-- Three times the electric charge (`3 Q`, first reading `ChargeAbove.elecAVec`), zero on Cartan wires. -/
def elec3 : State → ℤ
  | .root v => Physics.Tick.ChargeAbove.elecAVec ⬝ᵥ v
  | .wire _ => 0

theorem hyp6_eq_neg_pair_hyperY (v : V) : hyp6 v = -pairD v Physics.E8.Roof.hyperY := by
  rw [hyp6_eq]
  simp only [pairD, Physics.E8.Roof.hyperY]
  simp
  ring

theorem elec3_eq_sm (v : V) :
    2 * elec3 (.root v) = 3 * weak2 v + hyp6 v := by
  rw [hyp6_eq]
  simp only [elec3, weak2, pairD, nodeTwo, Physics.Tick.ChargeAbove.elecAVec,
    dotProduct, Fin.sum_univ_eight]
  simp
  ring

/-- `6 Y` read off the first three entries of `TwoFives.fvec v`. -/
def fvecHyp6 : List ℤ → ℤ
  | a :: b :: c :: _ => -(a + b + c)
  | _ => 0

/-- Whether colour vanishes, read off the first three entries of `TwoFives.fvec v`. -/
def fvecColZero : List ℤ → Bool
  | a :: b :: c :: _ => decide (a = b ∧ b = c)
  | _ => false

theorem fvecHyp6_eq (v : V) : fvecHyp6 (fvec v) = hyp6 v := by
  rw [hyp6_eq]
  simp only [fvecHyp6, fvec, Fw, List.map_cons, List.map_nil, pairD]
  simp
  ring

private theorem fvec_col_sub0 (v : V) :
    pairD v ![4, 1, 3, 2, 0, 0, 0, 0] - pairD v ![-1, 1, 3, 2, 0, 0, 0, 0] = 5 * (colour v).1 := by
  simp only [colour, pairD, nodeOne]
  simp
  ring

private theorem fvec_col_sub1 (v : V) :
    pairD v ![-1, 1, 3, 2, 0, 0, 0, 0] - pairD v ![-1, 1, -2, 2, 0, 0, 0, 0] = 5 * (colour v).2 := by
  simp only [colour, pairD, nodeThree]
  simp
  ring

theorem fvecColZero_eq (v : V) : fvecColZero (fvec v) = decide (colour v = (0, 0)) := by
  have h1 := fvec_col_sub0 v
  have h2 := fvec_col_sub1 v
  have hiff :
      (pairD v ![4, 1, 3, 2, 0, 0, 0, 0] = pairD v ![-1, 1, 3, 2, 0, 0, 0, 0] ∧
        pairD v ![-1, 1, 3, 2, 0, 0, 0, 0] = pairD v ![-1, 1, -2, 2, 0, 0, 0, 0]) ↔
        colour v = (0, 0) := by
    rw [Prod.ext_iff]
    change _ ↔ (colour v).1 = 0 ∧ (colour v).2 = 0
    omega
  simp only [fvecColZero, fvec, Fw, List.map_cons, List.map_nil]
  by_cases hQ : colour v = (0, 0)
  · simp [hQ, hiff.mpr hQ]
  · simp [hQ, mt hiff.mp hQ]

/-! ## §3 Standard-model representations and their weight multisets -/

/-- Irreducible `SU(3)_c` colour representation appearing in E8. -/
inductive ColourRep : Type
  | one
  | three
  | threeBar
  | eight
  deriving DecidableEq, Repr

/-- Irreducible `SU(2)_L` weak representation appearing in E8. -/
inductive WeakRep : Type
  | wOne
  | wTwo
  | wThree
  deriving DecidableEq, Repr

/-- Standard-model multiplet quantum numbers `(colour, weak, 6 Y)`. -/
structure SMRep where
  col : ColourRep
  wk : WeakRep
  hyp6 : ℤ
  deriving DecidableEq, Repr

/-- Exact weight multiset of each `SU(3)_c` colour representation. -/
def colourWeights : ColourRep → List (ℤ × ℤ)
  | .one => [(0, 0)]
  | .three => [(1, 0), (-1, 1), (0, -1)]
  | .threeBar => [(-1, 0), (1, -1), (0, 1)]
  | .eight => [(-2, 1), (-1, -1), (-1, 2), (0, 0), (0, 0), (1, -2), (1, 1), (2, -1)]

/-- Exact weight multiset (`2 T3`) of each `SU(2)_L` weak representation. -/
def weakWeights : WeakRep → List ℤ
  | .wOne => [0]
  | .wTwo => [-1, 1]
  | .wThree => [-2, 0, 2]

/-- Exact `(colour, 2 T3, 6 Y)` weight multiset of an `SMRep`. -/
def repWeights (r : SMRep) : List ((ℤ × ℤ) × ℤ × ℤ) :=
  (colourWeights r.col).flatMap fun c => (weakWeights r.wk).map fun w => (c, w, r.hyp6)

/-- Dimension of an `SMRep`. -/
def repDim (r : SMRep) : ℕ := (repWeights r).length

/-! ## §4 The 99 multiplets and exact partition of the 248 states -/

/-- The seven `CRY-213` multiplet groups. -/
inductive MultipletGroup : Type
  | gauge
  | matter
  | leptoquark
  | slab5
  | weakpair
  | coltrip
  | nocharge
  deriving DecidableEq, Repr

/-- Specification of one standard-model multiplet inside E8. -/
structure MultipletSpec where
  group : MultipletGroup
  rep : SMRep
  rvecKey : Option (List ℤ)
  hyp6Key : ℤ
  colZeroKey : Bool
  wires : List CartanWire
  deriving DecidableEq, Repr

/-- Certified root-address pairs `(v, addr v)` from `TwoFives.addrTab`. -/
def rootAddrPairs : List (V × (List ℤ × List ℤ)) := rl.zip addrTab

private theorem mem_zip_map {α β : Type*} (f : α → β) :
    ∀ (L : List α) (x : α) (y : β), (x, y) ∈ L.zip (L.map f) → x ∈ L ∧ y = f x
  | [], _, _, h => by simp at h
  | a :: t, x, y, h => by
    simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at h
    rcases h with h0 | ht
    · cases h0
      exact ⟨by simp, rfl⟩
    · obtain ⟨hx, hy⟩ := mem_zip_map f t x y ht
      exact ⟨List.mem_cons_of_mem a hx, hy⟩

private theorem mem_zip_map_of_mem {α β : Type*} (f : α → β) :
    ∀ (L : List α) (x : α), x ∈ L → (x, f x) ∈ L.zip (L.map f)
  | [], _, h => by simp at h
  | a :: t, x, h => by
    simp only [List.mem_cons] at h
    simp only [List.map_cons, List.zip_cons_cons, List.mem_cons]
    rcases h with rfl | ht
    · exact Or.inl rfl
    · exact Or.inr (mem_zip_map_of_mem f t x ht)

theorem mem_rootAddrPairs_iff (v : V) (a : List ℤ × List ℤ) :
    (v, a) ∈ rootAddrPairs ↔ v ∈ rl ∧ a = addr v := by
  unfold rootAddrPairs
  rw [← addr_table]
  exact ⟨fun h => mem_zip_map addr rl v a h,
    fun ⟨hv, ha⟩ => ha ▸ mem_zip_map_of_mem addr rl v hv⟩

/-- The roots belonging to a multiplet specification, selected via `rootAddrPairs`. -/
def MultipletSpec.roots (sp : MultipletSpec) : List V :=
  match sp.rvecKey with
  | none => []
  | some rv =>
      (rootAddrPairs.filter fun p =>
        decide (p.2.2 = rv ∧ fvecHyp6 p.2.1 = sp.hyp6Key ∧
          fvecColZero p.2.1 = sp.colZeroKey)).map Prod.fst

/-- All states (wires and roots) belonging to a multiplet specification. -/
def MultipletSpec.states (sp : MultipletSpec) : List State :=
  sp.wires.map State.wire ++ sp.roots.map State.root

/-- Whether a root address matches a multiplet specification. -/
def MultipletSpec.matchesAddr (sp : MultipletSpec) (a : List ℤ × List ℤ) : Bool :=
  match sp.rvecKey with
  | none => false
  | some rv => decide (a.2 = rv ∧ fvecHyp6 a.1 = sp.hyp6Key ∧ fvecColZero a.1 = sp.colZeroKey)

theorem MultipletSpec.mem_roots_iff (sp : MultipletSpec) (rv : List ℤ)
    (hrv : sp.rvecKey = some rv) (v : V) :
    v ∈ sp.roots ↔ v ∈ rl ∧ rvec v = rv ∧ hyp6 v = sp.hyp6Key ∧
      decide (colour v = (0, 0)) = sp.colZeroKey := by
  simp only [MultipletSpec.roots, hrv, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨w, a⟩, ⟨hp, h1, h2, h3⟩, rfl⟩
    obtain ⟨hw, ha⟩ := (mem_rootAddrPairs_iff w a).1 hp
    subst ha
    simp only [addr, fvecHyp6_eq, fvecColZero_eq] at h1 h2 h3
    exact ⟨hw, h1, h2, h3⟩
  · rintro ⟨hv, h1, h2, h3⟩
    refine ⟨(v, addr v), ⟨(mem_rootAddrPairs_iff v (addr v)).2 ⟨hv, rfl⟩, ?_⟩, rfl⟩
    simp only [addr, fvecHyp6_eq, fvecColZero_eq]
    exact ⟨h1, h2, h3⟩

theorem MultipletSpec.mem_roots_iff_matchesAddr (sp : MultipletSpec) (v : V) :
    v ∈ sp.roots ↔ v ∈ rl ∧ sp.matchesAddr (addr v) = true := by
  cases hrv : sp.rvecKey with
  | none =>
    simp [MultipletSpec.roots, MultipletSpec.matchesAddr, hrv]
  | some rv =>
    rw [sp.mem_roots_iff rv hrv v]
    simp only [MultipletSpec.matchesAddr, hrv, decide_eq_true_eq, addr, fvecHyp6_eq, fvecColZero_eq]

theorem MultipletSpec.mem_roots_imp_rl {sp : MultipletSpec} {v : V} (hv : v ∈ sp.roots) :
    v ∈ rl :=
  ((sp.mem_roots_iff_matchesAddr v).1 hv).1

/-- **The 3 gauge multiplets** (`12` states: `8` roots + `4` wires): `(8,1)_0`, `(1,3)_0`, `(1,1)_0`. -/
def gaugeSpecs : List MultipletSpec :=
  [ ⟨.gauge, ⟨.eight, .wOne, 0⟩, some zeroVec, 0, false, [.col1, .col3]⟩,
    ⟨.gauge, ⟨.one, .wThree, 0⟩, some zeroVec, 0, true, [.weak2]⟩,
    ⟨.gauge, ⟨.one, .wOne, 0⟩, none, 0, true, [.hyper]⟩ ]

/-- The 6 standard-model multiplets of one copy (`mirrored = false`) or its conjugate
(`mirrored = true`), for copy index `i : Fin 4` (`k = i.val + 1`). -/
def copySpecs (i : Fin 4) (mirrored : Bool) : List MultipletSpec :=
  let k := i.val + 1
  if !mirrored then
    [ ⟨.matter, ⟨.three, .wTwo, 1⟩, some (setVec [k]), 1, false, []⟩,
      ⟨.matter, ⟨.threeBar, .wOne, -4⟩, some (setVec [k]), -4, false, []⟩,
      ⟨.matter, ⟨.one, .wOne, 6⟩, some (setVec [k]), 6, true, []⟩,
      ⟨.matter, ⟨.threeBar, .wOne, 2⟩, some (setVec [0, k]), 2, false, []⟩,
      ⟨.matter, ⟨.one, .wTwo, -3⟩, some (setVec [0, k]), -3, true, []⟩,
      ⟨.matter, ⟨.one, .wOne, 0⟩, some (diffVec k 0), 0, true, []⟩ ]
  else
    [ ⟨.matter, ⟨.threeBar, .wTwo, -1⟩, some (negV (setVec [k])), -1, false, []⟩,
      ⟨.matter, ⟨.three, .wOne, 4⟩, some (negV (setVec [k])), 4, false, []⟩,
      ⟨.matter, ⟨.one, .wOne, -6⟩, some (negV (setVec [k])), -6, true, []⟩,
      ⟨.matter, ⟨.three, .wOne, -2⟩, some (negV (setVec [0, k])), -2, false, []⟩,
      ⟨.matter, ⟨.one, .wTwo, 3⟩, some (negV (setVec [0, k])), 3, true, []⟩,
      ⟨.matter, ⟨.one, .wOne, 0⟩, some (diffVec 0 k), 0, true, []⟩ ]

/-- **The 48 matter multiplets** (`8 × 6 = 48` multiplets, `128` roots): the four 16s
(`Families.lab`) and their four mirror conjugates (`-Families.lab`). -/
def matterSpecs : List MultipletSpec :=
  ([(0 : Fin 4), 1, 2, 3].flatMap fun i => copySpecs i false) ++
  ([(0 : Fin 4), 1, 2, 3].flatMap fun i => copySpecs i true)

/-- The 2 leptoquark multiplets in slab 4 (`12` roots). -/
def leptoquarkSpecs : List MultipletSpec :=
  [ ⟨.leptoquark, ⟨.three, .wTwo, -5⟩, some zeroVec, -5, false, []⟩,
    ⟨.leptoquark, ⟨.threeBar, .wTwo, 5⟩, some zeroVec, 5, false, []⟩ ]

/-- The 6 slab-5 multiplets (`10 + 10bar`, `20` roots). -/
def slab5Specs : List MultipletSpec :=
  [ ⟨.slab5, ⟨.three, .wTwo, 1⟩, some (setVec [0]), 1, false, []⟩,
    ⟨.slab5, ⟨.threeBar, .wOne, -4⟩, some (setVec [0]), -4, false, []⟩,
    ⟨.slab5, ⟨.one, .wOne, 6⟩, some (setVec [0]), 6, true, []⟩,
    ⟨.slab5, ⟨.threeBar, .wTwo, -1⟩, some (negV (setVec [0])), -1, false, []⟩,
    ⟨.slab5, ⟨.three, .wOne, 4⟩, some (negV (setVec [0])), 4, false, []⟩,
    ⟨.slab5, ⟨.one, .wOne, -6⟩, some (negV (setVec [0])), -6, true, []⟩ ]

/-- The 6 pairs of places in `{1, 2, 3, 4}`. -/
def pairs14 : List (List ℕ) :=
  [[1, 2], [1, 3], [1, 4], [2, 3], [2, 4], [3, 4]]

/-- The 12 weak-pair doublets at storeys 7 and 8 (`24` roots = `TwoFives.higgsList`). -/
def weakPairSpecs : List MultipletSpec :=
  pairs14.flatMap fun p =>
    [ ⟨.weakpair, ⟨.one, .wTwo, -3⟩, some (setVec p), -3, true, []⟩,
      ⟨.weakpair, ⟨.one, .wTwo, 3⟩, some (negV (setVec p)), 3, true, []⟩ ]

/-- The 12 colour triplets at storeys 7 and 8 (`36` roots). -/
def colTripSpecs : List MultipletSpec :=
  pairs14.flatMap fun p =>
    [ ⟨.coltrip, ⟨.threeBar, .wOne, 2⟩, some (setVec p), 2, false, []⟩,
      ⟨.coltrip, ⟨.three, .wOne, -2⟩, some (negV (setVec p)), -2, false, []⟩ ]

/-- The 12 ordered off-diagonal pairs `(a, b)` in `{1, 2, 3, 4}`. -/
def offDiagPairs14 : List (ℕ × ℕ) :=
  ([1, 2, 3, 4] : List ℕ).flatMap fun a =>
    (([1, 2, 3, 4] : List ℕ).filter fun b => b ≠ a).map fun b => (a, b)

/-- The 16 uncharged singlets (`12` room roots outside the 8 copies + `4` room Cartan wires). -/
def noChargeSpecs : List MultipletSpec :=
  (offDiagPairs14.map fun ab =>
    ⟨.nocharge, ⟨.one, .wOne, 0⟩, some (diffVec ab.1 ab.2), 0, true, []⟩) ++
  ([CartanWire.room1, .room2, .room3, .room4].map fun w =>
    ⟨.nocharge, ⟨.one, .wOne, 0⟩, none, 0, true, [w]⟩)

/-- **The 48 further multiplets** (`108` states = `104` roots + `4` wires). -/
def otherSpecs : List MultipletSpec :=
  leptoquarkSpecs ++ slab5Specs ++ weakPairSpecs ++ colTripSpecs ++ noChargeSpecs

/-- **All 99 multiplets** of `248` states: `3` gauge + `48` matter + `48` others. -/
def allSpecs : List MultipletSpec := gaugeSpecs ++ matterSpecs ++ otherSpecs

theorem allSpecs_counts :
    allSpecs.length = 99 ∧ allSpecs.Nodup ∧
    gaugeSpecs.length = 3 ∧ matterSpecs.length = 48 ∧ otherSpecs.length = 48 := by
  decide

theorem otherSpecs_breakdown :
    leptoquarkSpecs.length = 2 ∧ slab5Specs.length = 6 ∧
    weakPairSpecs.length = 12 ∧ colTripSpecs.length = 12 ∧ noChargeSpecs.length = 16 := by
  decide

private def stateKey : State → ℤ
  | .wire .col1 => 0
  | .wire .col3 => 1
  | .wire .weak2 => 2
  | .wire .hyper => 3
  | .wire .room1 => 4
  | .wire .room2 => 5
  | .wire .room3 => 6
  | .wire .room4 => 7
  | .root v =>
      10 + ((v 0 + 16) + 32 * ((v 1 + 16) + 32 * ((v 2 + 16) + 32 * ((v 3 + 16) +
        32 * ((v 4 + 16) + 32 * ((v 5 + 16) + 32 * ((v 6 + 16) + 32 * (v 7 + 16))))))))

private theorem mem_flatten_iff {α : Type*} :
    ∀ (L : List (List α)) (x : α), x ∈ L.flatten ↔ ∃ l ∈ L, x ∈ l
  | [], _ => by simp
  | a :: t, x => by
    simp only [List.flatten_cons, List.mem_append, List.mem_cons]
    rw [mem_flatten_iff t x]
    constructor
    · rintro (hx | ⟨l, hl, hx⟩)
      · exact ⟨a, Or.inl rfl, hx⟩
      · exact ⟨l, Or.inr hl, hx⟩
    · rintro ⟨l, rfl | hl, hx⟩
      · exact Or.inl hx
      · exact Or.inr ⟨l, hl, hx⟩

private theorem length_flatten {α : Type*} :
    ∀ (L : List (List α)), L.flatten.length = (L.map List.length).sum
  | [] => by simp
  | a :: t => by simp [List.flatten_cons, length_flatten t]

private theorem wires_in_wireList :
    ∀ sp ∈ allSpecs, ∀ w ∈ sp.wires, w ∈ wireList := by
  decide

private theorem addrTab_covered : ∀ a ∈ addrTab,
    ∃ sp ∈ allSpecs, sp.matchesAddr a = true := by
  decide +kernel

private theorem wireList_covered : ∀ w ∈ wireList,
    ∃ sp ∈ allSpecs, w ∈ sp.wires := by
  decide

theorem flatStates_nodup : (allSpecs.map MultipletSpec.states).flatten.Nodup := by
  have hnd : (((allSpecs.map MultipletSpec.states).flatten).map stateKey).Nodup := by
    decide +kernel
  exact List.Nodup.of_map stateKey hnd

/-- **Exact partition of all 248 states:** the 99 multiplets flatten to a permutation of
`allStates` (`240` roots + `8` Cartan wires), with no overlaps and no missing states. -/
theorem all_multiplets_perm :
    (allSpecs.map MultipletSpec.states).flatten.Perm allStates := by
  refine (List.perm_ext_iff_of_nodup flatStates_nodup allStates_nodup).2 fun s => ?_
  constructor
  · intro hs
    rw [mem_flatten_iff] at hs
    obtain ⟨l, hl, hsl⟩ := hs
    rw [List.mem_map] at hl
    obtain ⟨sp, hsp, rfl⟩ := hl
    simp only [MultipletSpec.states, List.mem_append, List.mem_map] at hsl
    rcases hsl with ⟨w, hw, rfl⟩ | ⟨v, hv, rfl⟩
    · exact List.mem_append_right _ (List.mem_map_of_mem (wires_in_wireList sp hsp w hw))
    · exact List.mem_append_left _ (List.mem_map_of_mem (MultipletSpec.mem_roots_imp_rl hv))
  · intro hs
    rw [mem_flatten_iff]
    simp only [allStates, List.mem_append, List.mem_map] at hs
    rcases hs with ⟨v, hv, rfl⟩ | ⟨w, hw, rfl⟩
    · have ha : addr v ∈ addrTab := by
        rw [← addr_table]
        exact List.mem_map_of_mem hv
      obtain ⟨sp, hsp, hm⟩ := addrTab_covered (addr v) ha
      refine ⟨sp.states, List.mem_map_of_mem hsp, ?_⟩
      exact List.mem_append_right _ (List.mem_map_of_mem ((sp.mem_roots_iff_matchesAddr v).2 ⟨hv, hm⟩))
    · obtain ⟨sp, hsp, hmw⟩ := wireList_covered w hw
      refine ⟨sp.states, List.mem_map_of_mem hsp, ?_⟩
      exact List.mem_append_left _ (List.mem_map_of_mem hmw)

/-- Each individual multiplet has no duplicate states, and the flattened 248 states have no duplicates. -/
theorem all_multiplets_nodup :
    (allSpecs.map MultipletSpec.states).flatten.Nodup ∧ ∀ sp ∈ allSpecs, sp.states.Nodup := by
  refine ⟨flatStates_nodup, fun sp hsp => ?_⟩
  have hnd : (sp.states.map stateKey).Nodup := by
    have key : ∀ s ∈ allSpecs, (s.states.map stateKey).Nodup := by decide +kernel
    exact key sp hsp
  exact List.Nodup.of_map stateKey hnd

/-- **Multiplet size sums (`248 = 12 + 128 + 108`, `240` roots + `8` wires).** -/
theorem all_multiplets_sizes :
    ((allSpecs.map MultipletSpec.states).map List.length).sum = 248 ∧
    (gaugeSpecs.map (fun sp => sp.states.length)).sum = 12 ∧
    (gaugeSpecs.map (fun sp => sp.roots.length)).sum = 8 ∧
    (gaugeSpecs.map (fun sp => sp.wires.length)).sum = 4 ∧
    (matterSpecs.map (fun sp => sp.states.length)).sum = 128 ∧
    (matterSpecs.map (fun sp => sp.roots.length)).sum = 128 ∧
    (matterSpecs.map (fun sp => sp.wires.length)).sum = 0 ∧
    (otherSpecs.map (fun sp => sp.states.length)).sum = 108 ∧
    (otherSpecs.map (fun sp => sp.roots.length)).sum = 104 ∧
    (otherSpecs.map (fun sp => sp.wires.length)).sum = 4 := by
  refine ⟨?_, ?_⟩
  · have hlen := all_multiplets_perm.length_eq
    rw [length_flatten, allStates_length] at hlen
    exact hlen
  · decide +kernel

/-- Exact breakdown of the 48 other multiplets (`12 + 20 + 24 + 36 + 16 = 108` states) and the
8 copies (`6` multiplets and `16` roots per copy). -/
theorem other_and_copy_sizes :
    (gaugeSpecs.map (fun sp => sp.states.length)) = [8, 3, 1] ∧
    (∀ i : Fin 4, ∀ b : Bool, (copySpecs i b).length = 6 ∧
      (copySpecs i b).map (fun sp => sp.states.length) = [6, 3, 1, 3, 2, 1] ∧
      ((copySpecs i b).map (fun sp => sp.states.length)).sum = 16) ∧
    (leptoquarkSpecs.map (fun sp => sp.states.length)).sum = 12 ∧
    (slab5Specs.map (fun sp => sp.states.length)).sum = 20 ∧
    (weakPairSpecs.map (fun sp => sp.states.length)).sum = 24 ∧
    (colTripSpecs.map (fun sp => sp.states.length)).sum = 36 ∧
    (noChargeSpecs.map (fun sp => sp.states.length)).sum = 16 ∧
    (noChargeSpecs.map (fun sp => sp.roots.length)).sum = 12 ∧
    (noChargeSpecs.map (fun sp => sp.wires.length)).sum = 4 := by
  decide +kernel

/-! ## §5 Exact SM weights, closure, and identification with `Census` and `TwoFives` -/

/-- **Every one of the 99 multiplets carries the exact `(colour, 2 T3, 6 Y)` weight multiset
of its stated `SMRep`.** -/
theorem all_multiplets_weights :
    ∀ sp ∈ allSpecs, (sp.states.map smWeight).Perm (repWeights sp.rep) ∧
      sp.states.length = repDim sp.rep := by
  decide +kernel

/-- **Weyl closure:** every multiplet's root set is closed under the colour and weak simple
reflections (`mir nodeOne`, `mir nodeThree`, `mir nodeTwo`). -/
theorem sm_weyl_closed :
    ∀ sp ∈ allSpecs, ∀ v ∈ sp.roots,
      mir nodeOne v ∈ sp.roots ∧ mir nodeThree v ∈ sp.roots ∧ mir nodeTwo v ∈ sp.roots := by
  decide +kernel

private theorem pairD_add_left (u w r : V) : pairD (u + w) r = pairD u r + pairD w r := by
  simp only [pairD, Pi.add_apply]
  ring

private theorem rvec_add_eq_left (u α : V) (hα : rvec α = zeroVec) : rvec (u + α) = rvec u := by
  simp only [rvec, Rw, zeroVec, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hα ⊢
  rcases hα with ⟨h0, h1, h2, h3, h4⟩
  simp only [pairD_add_left, h0, h1, h2, h3, h4, add_zero, and_self]

private theorem hyp6_add (u w : V) : hyp6 (u + w) = hyp6 u + hyp6 w := by
  rw [hyp6_eq, hyp6_eq, hyp6_eq]
  simp only [Pi.add_apply]
  ring

private theorem sm_simple_zero_rvec_hyp6 :
    ∀ α ∈ [nodeOne, -nodeOne, nodeThree, -nodeThree, nodeTwo, -nodeTwo],
      rvec α = zeroVec ∧ hyp6 α = 0 := by
  decide +kernel

private theorem gauge_step_closed :
    ∀ sp ∈ gaugeSpecs, ∀ v ∈ sp.roots,
      ∀ α ∈ [nodeOne, -nodeOne, nodeThree, -nodeThree, nodeTwo, -nodeTwo],
        ∀ w ∈ rl, w = v + α → w ∈ sp.roots := by
  decide +kernel

private theorem nongauge_unique_colZero :
    ∀ sp ∈ matterSpecs ++ otherSpecs, ∀ a ∈ addrTab,
      sp.rvecKey = some a.2 → fvecHyp6 a.1 = sp.hyp6Key → fvecColZero a.1 = sp.colZeroKey := by
  decide +kernel

/-- **Root-step closure:** adding any colour or weak simple root (or its negative) to a root of
any multiplet, when the sum is a root of E8, stays inside the same multiplet. -/
theorem sm_step_closed :
    ∀ sp ∈ allSpecs, ∀ v ∈ sp.roots,
      ∀ α ∈ [nodeOne, -nodeOne, nodeThree, -nodeThree, nodeTwo, -nodeTwo],
        v + α ∈ rl → v + α ∈ sp.roots := by
  intro sp hsp v hv α hα hsum
  simp only [allSpecs, List.mem_append] at hsp
  rcases hsp with (hgp | hmp) | hop
  · exact gauge_step_closed sp hgp v hv α hα (v + α) hsum rfl
  · have hmo : sp ∈ matterSpecs ++ otherSpecs := List.mem_append_left _ hmp
    cases hrv : sp.rvecKey with
    | none => simp [MultipletSpec.roots, hrv] at hv
    | some rv =>
      obtain ⟨_, hr, hh, _⟩ := (sp.mem_roots_iff rv hrv v).1 hv
      obtain ⟨hrα, hhα⟩ := sm_simple_zero_rvec_hyp6 α hα
      have hr' : rvec (v + α) = rv := by rw [rvec_add_eq_left v α hrα, hr]
      have hh' : hyp6 (v + α) = sp.hyp6Key := by rw [hyp6_add, hh, hhα, add_zero]
      have ha : addr (v + α) ∈ addrTab := by
        rw [← addr_table]
        exact List.mem_map_of_mem hsum
      have hc' : fvecColZero (fvec (v + α)) = sp.colZeroKey :=
        nongauge_unique_colZero sp hmo (addr (v + α)) ha (by simp only [addr, hr', hrv])
          (by simp only [addr, fvecHyp6_eq]; exact hh')
      rw [fvecColZero_eq] at hc'
      exact (sp.mem_roots_iff rv hrv (v + α)).2 ⟨hsum, hr', hh', hc'⟩
  · have hmo : sp ∈ matterSpecs ++ otherSpecs := List.mem_append_right _ hop
    cases hrv : sp.rvecKey with
    | none => simp [MultipletSpec.roots, hrv] at hv
    | some rv =>
      obtain ⟨_, hr, hh, _⟩ := (sp.mem_roots_iff rv hrv v).1 hv
      obtain ⟨hrα, hhα⟩ := sm_simple_zero_rvec_hyp6 α hα
      have hr' : rvec (v + α) = rv := by rw [rvec_add_eq_left v α hrα, hr]
      have hh' : hyp6 (v + α) = sp.hyp6Key := by rw [hyp6_add, hh, hhα, add_zero]
      have ha : addr (v + α) ∈ addrTab := by
        rw [← addr_table]
        exact List.mem_map_of_mem hsum
      have hc' : fvecColZero (fvec (v + α)) = sp.colZeroKey :=
        nongauge_unique_colZero sp hmo (addr (v + α)) ha (by simp only [addr, hr', hrv])
          (by simp only [addr, fvecHyp6_eq]; exact hh')
      rw [fvecColZero_eq] at hc'
      exact (sp.mem_roots_iff rv hrv (v + α)).2 ⟨hsum, hr', hh', hc'⟩

private theorem mem_storey3_iff (v : V) :
    v ∈ Storey 3 ↔ v ∈ rl ∧ (v 3 = 0 ∧ v 4 = 0 ∧ v 5 = 0 ∧ v 6 = 0 ∧ v 7 = 0) := by
  change IsRoot E8 v ∧ supp 3 v ↔ _
  rw [mem_rl]
  constructor
  · rintro ⟨hv, hs⟩
    exact ⟨hv, hs 3 (by decide), hs 4 (by decide), hs 5 (by decide), hs 6 (by decide), hs 7 (by decide)⟩
  · rintro ⟨hv, h3, h4, h5, h6, h7⟩
    refine ⟨hv, fun j hj => ?_⟩
    fin_cases j <;> simp_all

private theorem mem_slab4_iff (v : V) :
    v ∈ Slab 4 ↔ v ∈ rl ∧ (v 3 ≠ 0 ∧ v 4 = 0 ∧ v 5 = 0 ∧ v 6 = 0 ∧ v 7 = 0) := by
  unfold Slab
  rw [Physics.E8.Storeys.mem_slab 4 (by decide) (by decide), mem_rl]
  constructor
  · rintro ⟨hv, hs, h3⟩
    exact ⟨hv, h3, hs 4 (by decide), hs 5 (by decide), hs 6 (by decide), hs 7 (by decide)⟩
  · rintro ⟨hv, h3, h4, h5, h6, h7⟩
    refine ⟨hv, fun j hj => ?_, h3⟩
    fin_cases j <;> simp_all

private theorem mem_slab5_iff (v : V) :
    v ∈ Slab 5 ↔ v ∈ rl ∧ (v 4 ≠ 0 ∧ v 5 = 0 ∧ v 6 = 0 ∧ v 7 = 0) := by
  unfold Slab
  rw [Physics.E8.Storeys.mem_slab 5 (by decide) (by decide), mem_rl]
  constructor
  · rintro ⟨hv, hs, h4⟩
    exact ⟨hv, h4, hs 5 (by decide), hs 6 (by decide), hs 7 (by decide)⟩
  · rintro ⟨hv, h4, h5, h6, h7⟩
    refine ⟨hv, fun j hj => ?_, h4⟩
    fin_cases j <;> simp_all

private theorem gauge_check : ∀ p ∈ rootAddrPairs,
    (gaugeSpecs.any (fun sp => sp.matchesAddr p.2) = true) ↔
      (p.1 3 = 0 ∧ p.1 4 = 0 ∧ p.1 5 = 0 ∧ p.1 6 = 0 ∧ p.1 7 = 0) := by
  decide +kernel

private theorem leptoquark_check : ∀ p ∈ rootAddrPairs,
    (leptoquarkSpecs.any (fun sp => sp.matchesAddr p.2) = true) ↔
      (p.1 3 ≠ 0 ∧ p.1 4 = 0 ∧ p.1 5 = 0 ∧ p.1 6 = 0 ∧ p.1 7 = 0) := by
  decide +kernel

private theorem slab5_check : ∀ p ∈ rootAddrPairs,
    (slab5Specs.any (fun sp => sp.matchesAddr p.2) = true) ↔
      (p.1 4 ≠ 0 ∧ p.1 5 = 0 ∧ p.1 6 = 0 ∧ p.1 7 = 0) := by
  decide +kernel

private theorem copy_check : ∀ i : Fin 4, ∀ a ∈ addrTab,
    ((copySpecs i false).any (fun sp => sp.matchesAddr a) = true ↔
      a.2 ∈ Physics.Particles.TwoFives.shapesIn (i.val + 1)) ∧
    ((copySpecs i true).any (fun sp => sp.matchesAddr a) = true ↔
      a.2 ∈ (Physics.Particles.TwoFives.shapesIn (i.val + 1)).map negV) := by
  decide +kernel

private theorem weakPair_check : ∀ a ∈ addrTab,
    (weakPairSpecs.any (fun sp => sp.matchesAddr a) = true) ↔
      a ∈ Physics.Particles.TwoFives.higgsList := by
  decide +kernel

private theorem tens_check : ∀ p ∈ rootAddrPairs,
    ((weakPairSpecs ++ colTripSpecs).any (fun sp => sp.matchesAddr p.2) = true) ↔
      trip p.1 ∈ Physics.Particles.Census.tens := by
  decide +kernel

private theorem ones_check : ∀ p ∈ rootAddrPairs,
    (noChargeSpecs.any (fun sp => sp.matchesAddr p.2) = true) ↔
      trip p.1 ∈ Physics.Particles.Census.ones := by
  decide +kernel

private theorem exists_mem_roots_iff_any (L : List MultipletSpec) (v : V) :
    (∃ sp ∈ L, v ∈ sp.roots) ↔ v ∈ rl ∧ L.any (fun sp => sp.matchesAddr (addr v)) = true := by
  simp only [MultipletSpec.mem_roots_iff_matchesAddr, List.any_eq_true]
  constructor
  · rintro ⟨sp, hsp, hv, hm⟩
    exact ⟨hv, sp, hsp, hm⟩
  · rintro ⟨hv, sp, hsp, hm⟩
    exact ⟨sp, hsp, hv, hm⟩

/-- **The 8 gauge roots are exactly `Storey 3`.** -/
theorem gauge_roots_eq_storey3 (v : V) :
    (∃ sp ∈ gaugeSpecs, v ∈ sp.roots) ↔ v ∈ Storey 3 := by
  rw [exists_mem_roots_iff_any, mem_storey3_iff]
  constructor
  · rintro ⟨hv, h⟩
    exact ⟨hv, (gauge_check (v, addr v) ((mem_rootAddrPairs_iff v (addr v)).2 ⟨hv, rfl⟩)).1 h⟩
  · rintro ⟨hv, h⟩
    exact ⟨hv, (gauge_check (v, addr v) ((mem_rootAddrPairs_iff v (addr v)).2 ⟨hv, rfl⟩)).2 h⟩

/-- **Each of the 8 copies of 16 splits into 6 SM multiplets**, matching `Families.lab`, their
mirrors `-Families.lab`, and `TwoFives.copy_rule`. -/
theorem copy_specs_eq_copy (i : Fin 4) (v : V) :
    ((∃ sp ∈ copySpecs i false, v ∈ sp.roots) ↔ v ∈ Copy (lab i)) ∧
    ((∃ sp ∈ copySpecs i true, v ∈ sp.roots) ↔ v ∈ Copy (-lab i)) := by
  rw [exists_mem_roots_iff_any, exists_mem_roots_iff_any]
  simp only [Physics.Particles.ThreeAndFamilies.mem_copy, mem_rl]
  constructor
  · constructor
    · rintro ⟨hv, h⟩
      have ha : addr v ∈ addrTab := by rw [← addr_table]; exact List.mem_map_of_mem hv
      have hsh := (copy_check i (addr v) ha).1.1 h
      exact ⟨hv, (Physics.Particles.TwoFives.copy_rule i v hv).1.2 hsh⟩
    · rintro ⟨hv, ht⟩
      have ha : addr v ∈ addrTab := by rw [← addr_table]; exact List.mem_map_of_mem hv
      have hsh := (Physics.Particles.TwoFives.copy_rule i v hv).1.1 ht
      exact ⟨hv, (copy_check i (addr v) ha).1.2 hsh⟩
  · constructor
    · rintro ⟨hv, h⟩
      have ha : addr v ∈ addrTab := by rw [← addr_table]; exact List.mem_map_of_mem hv
      have hsh := (copy_check i (addr v) ha).2.1 h
      exact ⟨hv, (Physics.Particles.TwoFives.copy_rule i v hv).2.2 hsh⟩
    · rintro ⟨hv, ht⟩
      have ha : addr v ∈ addrTab := by rw [← addr_table]; exact List.mem_map_of_mem hv
      have hsh := (Physics.Particles.TwoFives.copy_rule i v hv).2.1 ht
      exact ⟨hv, (copy_check i (addr v) ha).2.2 hsh⟩

/-- **All 48 matter multiplets cover exactly the 8 copies of the 16 (`128` roots).** -/
theorem matter_roots_eq_eight (v : V) :
    (∃ sp ∈ matterSpecs, v ∈ sp.roots) ↔ IsRoot E8 v ∧ trip v ∈ eight := by
  have he_fwd : ∀ t ∈ eight, ∃ i : Fin 4, t = lab i ∨ t = -lab i := by decide
  have he_bwd : ∀ i : Fin 4, lab i ∈ eight ∧ -lab i ∈ eight := by decide
  have hfin4 : ∀ i : Fin 4, i ∈ ([(0 : Fin 4), 1, 2, 3] : List (Fin 4)) := by decide
  constructor
  · rintro ⟨sp, hsp, hv⟩
    simp only [matterSpecs, List.mem_append, List.mem_flatMap] at hsp
    rcases hsp with ⟨i, _, hspi⟩ | ⟨i, _, hspi⟩
    · obtain ⟨hr, ht⟩ := (copy_specs_eq_copy i v).1.1 ⟨sp, hspi, hv⟩
      exact ⟨hr, by rw [ht]; exact (he_bwd i).1⟩
    · obtain ⟨hr, ht⟩ := (copy_specs_eq_copy i v).2.1 ⟨sp, hspi, hv⟩
      exact ⟨hr, by rw [ht]; exact (he_bwd i).2⟩
  · rintro ⟨hv, ht⟩
    obtain ⟨i, hi | hi⟩ := he_fwd (trip v) ht
    · obtain ⟨sp, hsp, hvr⟩ := (copy_specs_eq_copy i v).1.2 ⟨hv, hi⟩
      exact ⟨sp, List.mem_append_left _ (List.mem_flatMap.2 ⟨i, hfin4 i, hsp⟩), hvr⟩
    · obtain ⟨sp, hsp, hvr⟩ := (copy_specs_eq_copy i v).2.2 ⟨hv, hi⟩
      exact ⟨sp, List.mem_append_right _ (List.mem_flatMap.2 ⟨i, hfin4 i, hsp⟩), hvr⟩

/-- **The 2 leptoquark multiplets (`12` roots) are exactly `Slab 4`.** -/
theorem leptoquark_eq_slab4 (v : V) :
    (∃ sp ∈ leptoquarkSpecs, v ∈ sp.roots) ↔ v ∈ Slab 4 := by
  rw [exists_mem_roots_iff_any, mem_slab4_iff]
  constructor
  · rintro ⟨hv, h⟩
    exact ⟨hv, (leptoquark_check (v, addr v) ((mem_rootAddrPairs_iff v (addr v)).2 ⟨hv, rfl⟩)).1 h⟩
  · rintro ⟨hv, h⟩
    exact ⟨hv, (leptoquark_check (v, addr v) ((mem_rootAddrPairs_iff v (addr v)).2 ⟨hv, rfl⟩)).2 h⟩

/-- **The 6 slab-5 multiplets (`20` roots) are exactly `Slab 5`.** -/
theorem slab5_eq_slab5 (v : V) :
    (∃ sp ∈ slab5Specs, v ∈ sp.roots) ↔ v ∈ Slab 5 := by
  rw [exists_mem_roots_iff_any, mem_slab5_iff]
  constructor
  · rintro ⟨hv, h⟩
    exact ⟨hv, (slab5_check (v, addr v) ((mem_rootAddrPairs_iff v (addr v)).2 ⟨hv, rfl⟩)).1 h⟩
  · rintro ⟨hv, h⟩
    exact ⟨hv, (slab5_check (v, addr v) ((mem_rootAddrPairs_iff v (addr v)).2 ⟨hv, rfl⟩)).2 h⟩

/-- **The 12 weak-pair doublets (`24` roots) are exactly `TwoFives.higgsList`.** -/
theorem weakPair_eq_higgs (v : V) :
    (∃ sp ∈ weakPairSpecs, v ∈ sp.roots) ↔ v ∈ rl ∧ addr v ∈ Physics.Particles.TwoFives.higgsList := by
  rw [exists_mem_roots_iff_any]
  constructor
  · rintro ⟨hv, h⟩
    have ha : addr v ∈ addrTab := by rw [← addr_table]; exact List.mem_map_of_mem hv
    exact ⟨hv, (weakPair_check (addr v) ha).1 h⟩
  · rintro ⟨hv, h⟩
    have ha : addr v ∈ addrTab := by rw [← addr_table]; exact List.mem_map_of_mem hv
    exact ⟨hv, (weakPair_check (addr v) ha).2 h⟩

/-- **The 12 weak pairs and 12 colour triplets (`60` roots) are exactly `Census.tens`.** -/
theorem weakPair_colTrip_eq_tens (v : V) :
    (∃ sp ∈ weakPairSpecs ++ colTripSpecs, v ∈ sp.roots) ↔
      v ∈ rl ∧ trip v ∈ Physics.Particles.Census.tens := by
  rw [exists_mem_roots_iff_any]
  constructor
  · rintro ⟨hv, h⟩
    exact ⟨hv, (tens_check (v, addr v) ((mem_rootAddrPairs_iff v (addr v)).2 ⟨hv, rfl⟩)).1 h⟩
  · rintro ⟨hv, h⟩
    exact ⟨hv, (tens_check (v, addr v) ((mem_rootAddrPairs_iff v (addr v)).2 ⟨hv, rfl⟩)).2 h⟩

/-- **The 12 uncharged room roots outside the 8 copies are exactly `Census.ones` (the 12 carriers).** -/
theorem noCharge_roots_eq_ones (v : V) :
    (∃ sp ∈ noChargeSpecs, v ∈ sp.roots) ↔ v ∈ rl ∧ trip v ∈ Physics.Particles.Census.ones := by
  rw [exists_mem_roots_iff_any]
  constructor
  · rintro ⟨hv, h⟩
    exact ⟨hv, (ones_check (v, addr v) ((mem_rootAddrPairs_iff v (addr v)).2 ⟨hv, rfl⟩)).1 h⟩
  · rintro ⟨hv, h⟩
    exact ⟨hv, (ones_check (v, addr v) ((mem_rootAddrPairs_iff v (addr v)).2 ⟨hv, rfl⟩)).2 h⟩

/-- **The 20 roots with zero colour, weak isospin, and hypercharge** are exactly the 8 singlets
in the 8 copies plus the 12 uncharged roots of `Census.ones`. -/
theorem room_roots_partition :
    (rl.filter fun v => decide (smWeight (.root v) = ((0, 0), 0, 0))).length = 20 ∧
    (∀ v ∈ rl, smWeight (.root v) = ((0, 0), 0, 0) ↔
      (trip v ∈ eight ∧ rvec v ∈ ((List.finRange 4).flatMap fun i =>
        [diffVec (i.val + 1) 0, diffVec 0 (i.val + 1)])) ∨
      trip v ∈ Physics.Particles.Census.ones) := by
  decide +kernel

/-- **Every standard-model quantum number sums to nought over all 248 states and over each of
the 8 copies of 16.** -/
theorem charge_sums_zero :
    (allStates.map fun s => (smWeight s).1.1).sum = 0 ∧
    (allStates.map fun s => (smWeight s).1.2).sum = 0 ∧
    (allStates.map fun s => (smWeight s).2.1).sum = 0 ∧
    (allStates.map fun s => (smWeight s).2.2).sum = 0 ∧
    (allStates.map elec3).sum = 0 ∧
    (∀ i : Fin 4, ∀ b : Bool,
      let cs := ((copySpecs i b).map MultipletSpec.states).flatten
      (cs.map fun s => (smWeight s).1.1).sum = 0 ∧
      (cs.map fun s => (smWeight s).1.2).sum = 0 ∧
      (cs.map fun s => (smWeight s).2.1).sum = 0 ∧
      (cs.map fun s => (smWeight s).2.2).sum = 0 ∧
      (cs.map elec3).sum = 0) := by
  decide +kernel

end Physics.Particles.CensusMultiplets
