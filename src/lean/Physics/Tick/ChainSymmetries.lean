import Physics.Tick.ChargeAbove
import Physics.E8.FirstFiveStoreys

/-!
# The chain's own symmetry, and what it does to the put-in labels

**Records:** CRY-194
**Shows:**
- The chain's symmetry is sixteen elements.* `IsChainIso M`: a whole-number 8 x 8 table `M` with `M^T E8 M = E8` (it keeps the diagram's form) that carries the roots of each storey `n` (`n = 0` to `8`; storeys 1 to 8 are the ones asked for) onto themselves.
- Generators: `s1`, the mirror in node 1 (`α1 -> -α1`, `α3 -> α3 + α1`, every other node fixed); `s2`, the mirror in node 2 (`α2 -> -α2`, `α4 -> α4 + α2`); `sT`, the mirror in the top root `θ` (`α8 -> α8 - θ`, nodes 1 to 7 fixed); and `-1`. The sixteen are `± s1^a s2^b sT^c`, `a b c` in {0, 1} (`iso_eq_product`).
- They keep every storey (`chainIsos_ok`): the form is kept (16 products of 8 x 8 tables); each generator sends the 240 roots to roots and keeps the support of each storey (3 x 240 roots, 9 storeys); the sixteen are the products of the generators (`iso_eq_product`, 16 products), and the property passes to products and.
- There are no others* (`chainIso_unique`). Argument: an isometry keeping storey `k + 1` sends the simple root of node `k + 1` (a root of storey `k + 1`) to a root of storey `k + 1`, and keeps the pairings of the simple roots, which are the entries of E8's table. So a table is its eight columns `c0 ...
- Frames.* Three frames of eight wires put the first four on four wires (`aligned_*`; that there are exactly three such frames among the 135 is computed, run 1348, NOT proved here).
**Does not show:**
- E8 and the order of its nodes (as `Ground`). The two readings of hypercharge are those of `ChargeAbove` (`hypAVec`: 6 Y = -(pair v hyperY), reading A, the first one; `hypBVec`: 6 Y = -5 times the hub's ceiling, reading B, the second).
**Rests on:** none (mathematics only)
-/

namespace Physics.Tick.ChainSymmetries

open Matrix Physics.E8.Storeys Physics.E8.Ground
open Physics.Particles.Sixteen (pr Up Down)
open Physics.Tick.ChargeAbove (hypAVec hypBVec)

/-- A whole-number 8 x 8 table, acting on root coefficients (column vectors). -/
abbrev Mat8 := Matrix (Fin 8) (Fin 8) ℤ

instance (k : ℕ) (v : Fin 8 → ℤ) : Decidable (supp k v) := by unfold supp; infer_instance

/-- The roots of storey `k`, as a list (the 240 certified roots whose coefficients vanish from node
`k + 1` on). -/
def R (k : ℕ) : List (Fin 8 → ℤ) := (rootList (k := 8) P8).filter fun v => decide (supp k v)

theorem mem_R {k : ℕ} {v : Fin 8 → ℤ} : v ∈ R k ↔ v ∈ Storey k := by
  unfold R
  rw [List.mem_filter, ← cert8.mem_rootList]
  simp [Storey, towerSet]

/-- **An isometry keeping every storey.** A table `M` that keeps the diagram's form and carries the
roots of storey `n` onto themselves for each `n` from 0 to 8. -/
def IsChainIso (M : Mat8) : Prop :=
  Mᵀ * E8 * M = E8 ∧ ∀ n : ℕ, n ≤ 8 → (fun v => M *ᵥ v) '' Storey n = Storey n

/-! ## The sixteen, written out -/

/-- A whole-number table written as a list of eight rows (entry `(i, j)` is row `i`, place `j`). -/
def tbl (L : List (List ℤ)) : Mat8 := Matrix.of fun i j => (L.getD i []).getD j 0

/-- The same for a family of eight wires, each a row of eight whole numbers. -/
def rowsOf (L : List (List ℤ)) : Fin 8 → Fin 8 → ℤ := fun i j => (L.getD i []).getD j 0

/-- The mirror in node 1: `α1 -> -α1`, `α3 -> α3 + α1`. -/
def s1 : Mat8 :=
  tbl [[-1, 0, 1, 0, 0, 0, 0, 0],
    [0, 1, 0, 0, 0, 0, 0, 0],
    [0, 0, 1, 0, 0, 0, 0, 0],
    [0, 0, 0, 1, 0, 0, 0, 0],
    [0, 0, 0, 0, 1, 0, 0, 0],
    [0, 0, 0, 0, 0, 1, 0, 0],
    [0, 0, 0, 0, 0, 0, 1, 0],
    [0, 0, 0, 0, 0, 0, 0, 1]]

/-- The mirror in node 2: `α2 -> -α2`, `α4 -> α4 + α2`. -/
def s2 : Mat8 :=
  tbl [[1, 0, 0, 0, 0, 0, 0, 0],
    [0, -1, 0, 1, 0, 0, 0, 0],
    [0, 0, 1, 0, 0, 0, 0, 0],
    [0, 0, 0, 1, 0, 0, 0, 0],
    [0, 0, 0, 0, 1, 0, 0, 0],
    [0, 0, 0, 0, 0, 1, 0, 0],
    [0, 0, 0, 0, 0, 0, 1, 0],
    [0, 0, 0, 0, 0, 0, 0, 1]]

/-- The mirror in the top root `θ = (2, 3, 4, 6, 5, 4, 3, 2)`: `α8 -> α8 - θ`, nodes 1 to 7 fixed. -/
def sT : Mat8 :=
  tbl [[1, 0, 0, 0, 0, 0, 0, -2],
    [0, 1, 0, 0, 0, 0, 0, -3],
    [0, 0, 1, 0, 0, 0, 0, -4],
    [0, 0, 0, 1, 0, 0, 0, -6],
    [0, 0, 0, 0, 1, 0, 0, -5],
    [0, 0, 0, 0, 0, 1, 0, -4],
    [0, 0, 0, 0, 0, 0, 1, -3],
    [0, 0, 0, 0, 0, 0, 0, -1]]

/-- The sign `-1` or `1` for a Boolean. -/
def eps (d : Bool) : ℤ := if d then -1 else 1

/-- **The sixteen, as whole-number tables** (order: `d`, `a`, `b`, `c` from `0` to `1`, `c` fastest). -/
def chainIsos : List Mat8 := [
  -- d=0 a=0 b=0 c=0
  tbl [[1, 0, 0, 0, 0, 0, 0, 0],
    [0, 1, 0, 0, 0, 0, 0, 0],
    [0, 0, 1, 0, 0, 0, 0, 0],
    [0, 0, 0, 1, 0, 0, 0, 0],
    [0, 0, 0, 0, 1, 0, 0, 0],
    [0, 0, 0, 0, 0, 1, 0, 0],
    [0, 0, 0, 0, 0, 0, 1, 0],
    [0, 0, 0, 0, 0, 0, 0, 1]],
  -- d=0 a=0 b=0 c=1
  tbl [[1, 0, 0, 0, 0, 0, 0, -2],
    [0, 1, 0, 0, 0, 0, 0, -3],
    [0, 0, 1, 0, 0, 0, 0, -4],
    [0, 0, 0, 1, 0, 0, 0, -6],
    [0, 0, 0, 0, 1, 0, 0, -5],
    [0, 0, 0, 0, 0, 1, 0, -4],
    [0, 0, 0, 0, 0, 0, 1, -3],
    [0, 0, 0, 0, 0, 0, 0, -1]],
  -- d=0 a=0 b=1 c=0
  tbl [[1, 0, 0, 0, 0, 0, 0, 0],
    [0, -1, 0, 1, 0, 0, 0, 0],
    [0, 0, 1, 0, 0, 0, 0, 0],
    [0, 0, 0, 1, 0, 0, 0, 0],
    [0, 0, 0, 0, 1, 0, 0, 0],
    [0, 0, 0, 0, 0, 1, 0, 0],
    [0, 0, 0, 0, 0, 0, 1, 0],
    [0, 0, 0, 0, 0, 0, 0, 1]],
  -- d=0 a=0 b=1 c=1
  tbl [[1, 0, 0, 0, 0, 0, 0, -2],
    [0, -1, 0, 1, 0, 0, 0, -3],
    [0, 0, 1, 0, 0, 0, 0, -4],
    [0, 0, 0, 1, 0, 0, 0, -6],
    [0, 0, 0, 0, 1, 0, 0, -5],
    [0, 0, 0, 0, 0, 1, 0, -4],
    [0, 0, 0, 0, 0, 0, 1, -3],
    [0, 0, 0, 0, 0, 0, 0, -1]],
  -- d=0 a=1 b=0 c=0
  tbl [[-1, 0, 1, 0, 0, 0, 0, 0],
    [0, 1, 0, 0, 0, 0, 0, 0],
    [0, 0, 1, 0, 0, 0, 0, 0],
    [0, 0, 0, 1, 0, 0, 0, 0],
    [0, 0, 0, 0, 1, 0, 0, 0],
    [0, 0, 0, 0, 0, 1, 0, 0],
    [0, 0, 0, 0, 0, 0, 1, 0],
    [0, 0, 0, 0, 0, 0, 0, 1]],
  -- d=0 a=1 b=0 c=1
  tbl [[-1, 0, 1, 0, 0, 0, 0, -2],
    [0, 1, 0, 0, 0, 0, 0, -3],
    [0, 0, 1, 0, 0, 0, 0, -4],
    [0, 0, 0, 1, 0, 0, 0, -6],
    [0, 0, 0, 0, 1, 0, 0, -5],
    [0, 0, 0, 0, 0, 1, 0, -4],
    [0, 0, 0, 0, 0, 0, 1, -3],
    [0, 0, 0, 0, 0, 0, 0, -1]],
  -- d=0 a=1 b=1 c=0
  tbl [[-1, 0, 1, 0, 0, 0, 0, 0],
    [0, -1, 0, 1, 0, 0, 0, 0],
    [0, 0, 1, 0, 0, 0, 0, 0],
    [0, 0, 0, 1, 0, 0, 0, 0],
    [0, 0, 0, 0, 1, 0, 0, 0],
    [0, 0, 0, 0, 0, 1, 0, 0],
    [0, 0, 0, 0, 0, 0, 1, 0],
    [0, 0, 0, 0, 0, 0, 0, 1]],
  -- d=0 a=1 b=1 c=1
  tbl [[-1, 0, 1, 0, 0, 0, 0, -2],
    [0, -1, 0, 1, 0, 0, 0, -3],
    [0, 0, 1, 0, 0, 0, 0, -4],
    [0, 0, 0, 1, 0, 0, 0, -6],
    [0, 0, 0, 0, 1, 0, 0, -5],
    [0, 0, 0, 0, 0, 1, 0, -4],
    [0, 0, 0, 0, 0, 0, 1, -3],
    [0, 0, 0, 0, 0, 0, 0, -1]],
  -- d=1 a=0 b=0 c=0
  tbl [[-1, 0, 0, 0, 0, 0, 0, 0],
    [0, -1, 0, 0, 0, 0, 0, 0],
    [0, 0, -1, 0, 0, 0, 0, 0],
    [0, 0, 0, -1, 0, 0, 0, 0],
    [0, 0, 0, 0, -1, 0, 0, 0],
    [0, 0, 0, 0, 0, -1, 0, 0],
    [0, 0, 0, 0, 0, 0, -1, 0],
    [0, 0, 0, 0, 0, 0, 0, -1]],
  -- d=1 a=0 b=0 c=1
  tbl [[-1, 0, 0, 0, 0, 0, 0, 2],
    [0, -1, 0, 0, 0, 0, 0, 3],
    [0, 0, -1, 0, 0, 0, 0, 4],
    [0, 0, 0, -1, 0, 0, 0, 6],
    [0, 0, 0, 0, -1, 0, 0, 5],
    [0, 0, 0, 0, 0, -1, 0, 4],
    [0, 0, 0, 0, 0, 0, -1, 3],
    [0, 0, 0, 0, 0, 0, 0, 1]],
  -- d=1 a=0 b=1 c=0
  tbl [[-1, 0, 0, 0, 0, 0, 0, 0],
    [0, 1, 0, -1, 0, 0, 0, 0],
    [0, 0, -1, 0, 0, 0, 0, 0],
    [0, 0, 0, -1, 0, 0, 0, 0],
    [0, 0, 0, 0, -1, 0, 0, 0],
    [0, 0, 0, 0, 0, -1, 0, 0],
    [0, 0, 0, 0, 0, 0, -1, 0],
    [0, 0, 0, 0, 0, 0, 0, -1]],
  -- d=1 a=0 b=1 c=1
  tbl [[-1, 0, 0, 0, 0, 0, 0, 2],
    [0, 1, 0, -1, 0, 0, 0, 3],
    [0, 0, -1, 0, 0, 0, 0, 4],
    [0, 0, 0, -1, 0, 0, 0, 6],
    [0, 0, 0, 0, -1, 0, 0, 5],
    [0, 0, 0, 0, 0, -1, 0, 4],
    [0, 0, 0, 0, 0, 0, -1, 3],
    [0, 0, 0, 0, 0, 0, 0, 1]],
  -- d=1 a=1 b=0 c=0
  tbl [[1, 0, -1, 0, 0, 0, 0, 0],
    [0, -1, 0, 0, 0, 0, 0, 0],
    [0, 0, -1, 0, 0, 0, 0, 0],
    [0, 0, 0, -1, 0, 0, 0, 0],
    [0, 0, 0, 0, -1, 0, 0, 0],
    [0, 0, 0, 0, 0, -1, 0, 0],
    [0, 0, 0, 0, 0, 0, -1, 0],
    [0, 0, 0, 0, 0, 0, 0, -1]],
  -- d=1 a=1 b=0 c=1
  tbl [[1, 0, -1, 0, 0, 0, 0, 2],
    [0, -1, 0, 0, 0, 0, 0, 3],
    [0, 0, -1, 0, 0, 0, 0, 4],
    [0, 0, 0, -1, 0, 0, 0, 6],
    [0, 0, 0, 0, -1, 0, 0, 5],
    [0, 0, 0, 0, 0, -1, 0, 4],
    [0, 0, 0, 0, 0, 0, -1, 3],
    [0, 0, 0, 0, 0, 0, 0, 1]],
  -- d=1 a=1 b=1 c=0
  tbl [[1, 0, -1, 0, 0, 0, 0, 0],
    [0, 1, 0, -1, 0, 0, 0, 0],
    [0, 0, -1, 0, 0, 0, 0, 0],
    [0, 0, 0, -1, 0, 0, 0, 0],
    [0, 0, 0, 0, -1, 0, 0, 0],
    [0, 0, 0, 0, 0, -1, 0, 0],
    [0, 0, 0, 0, 0, 0, -1, 0],
    [0, 0, 0, 0, 0, 0, 0, -1]],
  -- d=1 a=1 b=1 c=1
  tbl [[1, 0, -1, 0, 0, 0, 0, 2],
    [0, 1, 0, -1, 0, 0, 0, 3],
    [0, 0, -1, 0, 0, 0, 0, 4],
    [0, 0, 0, -1, 0, 0, 0, 6],
    [0, 0, 0, 0, -1, 0, 0, 5],
    [0, 0, 0, 0, 0, -1, 0, 4],
    [0, 0, 0, 0, 0, 0, -1, 3],
    [0, 0, 0, 0, 0, 0, 0, 1]]]

/-- The element `(-1)^d s1^a s2^b sT^c`, read off the list of the sixteen (`d`, `a`, `b`, `c` as the
digits of a number from 0 to 15). That it equals the product is `iso_eq_product`, the last theorem. -/
def iso (d a b c : Bool) : Mat8 :=
  chainIsos.getD (8 * d.toNat + 4 * a.toNat + 2 * b.toNat + c.toNat) 1

theorem chainIsos_nodup : chainIsos.Nodup ∧ chainIsos.length = 16 := by decide +kernel

theorem chainIsos_iso : ∀ M ∈ chainIsos, ∃ d a b c : Bool, M = iso d a b c := by decide +kernel

theorem iso_mem : ∀ d a b c : Bool, iso d a b c ∈ chainIsos := by decide +kernel

/-- Each of the sixteen is its own inverse. -/
theorem chainIsos_sq : ∀ M ∈ chainIsos, M * M = 1 := by decide +kernel

/-- The three mirrors commute with each other (and `-1` with everything), so the sixteen commute and
are `(Z/2)^4`. -/
theorem mirrors_commute : s1 * s2 = s2 * s1 ∧ s1 * sT = sT * s1 ∧ s2 * sT = sT * s2 := by
  decide +kernel

theorem mirrors_sq : s1 * s1 = 1 ∧ s2 * s2 = 1 ∧ sT * sT = 1 := by decide +kernel

/-- Minus one is among them. -/
theorem neg_one_mem : (-1 : Mat8) ∈ chainIsos := by decide +kernel

/-- The three mirrors are the mirrors in `α1`, `α2` and `θ`, in orthogonal roots. -/
theorem mirrors_orthogonal :
    pr (Pi.single 0 1) (Pi.single 1 1) = 0 ∧ pr (Pi.single 0 1) θ = 0 ∧ pr (Pi.single 1 1) θ = 0 ∧
      pr θ θ = 2 := by
  decide +kernel

/-! ## They keep the form and every storey -/

theorem chainIsos_form : ∀ M ∈ chainIsos, Mᵀ * E8 * M = E8 := by decide +kernel

/-- The product form `(-1)^d s1^a s2^b sT^c`. -/
def isoP (d a b c : Bool) : Mat8 :=
  if d then -((if a then s1 else 1) * (if b then s2 else 1) * (if c then sT else 1))
  else (if a then s1 else 1) * (if b then s2 else 1) * (if c then sT else 1)

/-- **The sixteen are `± s1^a s2^b sT^c`**: the listed tables are the products of the generators
(16 products of 8 x 8 tables, compared entry by entry). -/
theorem iso_eq_product : ∀ d a b c : Bool, iso d a b c = isoP d a b c := by decide +kernel

/-- `M` sends roots to roots and keeps the support of each storey (storey `n` for `n` from 0 to 8). -/
def GOK (M : Mat8) : Prop :=
  (∀ r ∈ rootList (k := 8) P8, M *ᵥ r ∈ rootList (k := 8) P8) ∧
  ∀ n ∈ List.range 9, ∀ r ∈ rootList (k := 8) P8, supp n r → supp n (M *ᵥ r)

theorem gok_s1 : GOK s1 := ⟨by decide +kernel, by decide +kernel⟩
theorem gok_s2 : GOK s2 := ⟨by decide +kernel, by decide +kernel⟩
theorem gok_sT : GOK sT := ⟨by decide +kernel, by decide +kernel⟩

theorem gok_one : GOK 1 := by
  refine ⟨fun r hr => ?_, fun n _ r _ h => ?_⟩
  · simpa using hr
  · simpa using h

theorem gok_mul {M N : Mat8} (hM : GOK M) (hN : GOK N) : GOK (M * N) := by
  refine ⟨fun r hr => ?_, fun n hn r hr h => ?_⟩
  · rw [← Matrix.mulVec_mulVec]; exact hM.1 _ (hN.1 r hr)
  · rw [← Matrix.mulVec_mulVec]; exact hM.2 n hn _ (hN.1 r hr) (hN.2 n hn r hr h)

theorem neg_mem_rootList {v : Fin 8 → ℤ} (h : v ∈ rootList (k := 8) P8) :
    -v ∈ rootList (k := 8) P8 :=
  cert8.mem_rootList.1 (IsRoot.neg cert8.diag (cert8.mem_rootList.2 h))

theorem gok_neg {M : Mat8} (hM : GOK M) : GOK (-M) := by
  refine ⟨fun r hr => ?_, fun n hn r hr h => ?_⟩
  · rw [Matrix.neg_mulVec]; exact neg_mem_rootList (hM.1 r hr)
  · rw [Matrix.neg_mulVec]
    intro j hj
    have := hM.2 n hn r hr h j hj
    simp [this]

theorem gok_pick (a : Bool) {M : Mat8} (hM : GOK M) : GOK (if a then M else 1) := by
  cases a
  · simpa using gok_one
  · simpa using hM

theorem gok_isoP (d a b c : Bool) : GOK (isoP d a b c) := by
  have h := gok_mul (gok_mul (gok_pick a gok_s1) (gok_pick b gok_s2)) (gok_pick c gok_sT)
  unfold isoP
  cases d
  · simpa using h
  · simpa using gok_neg h

theorem chainIsos_gok : ∀ M ∈ chainIsos, GOK M := by
  intro M hM
  obtain ⟨d, a, b, c, rfl⟩ := chainIsos_iso M hM
  rw [iso_eq_product]; exact gok_isoP d a b c

theorem maps_storey {M : Mat8} (hM : M ∈ chainIsos) {n : ℕ} (hn : n ≤ 8) {v : Fin 8 → ℤ}
    (hv : v ∈ Storey n) : M *ᵥ v ∈ Storey n := by
  obtain ⟨h1, h2⟩ := hv
  have hv' := cert8.mem_rootList.1 h1
  have g := chainIsos_gok M hM
  exact ⟨cert8.mem_rootList.2 (g.1 v hv'),
    g.2 n (by simpa [Nat.lt_succ_iff] using hn) v hv' h2⟩

theorem chainIsos_ok : ∀ M ∈ chainIsos, IsChainIso M := by
  intro M hM
  refine ⟨chainIsos_form M hM, fun n hn => ?_⟩
  ext w
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact maps_storey hM hn hv
  · intro hw
    refine ⟨M *ᵥ w, maps_storey hM hn hw, ?_⟩
    simp only [Matrix.mulVec_mulVec, chainIsos_sq M hM, Matrix.one_mulVec]

/-! ## There are no others -/

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 2000000 in
/-- **The search.** Going down the nodes: a root of storey `k + 1` for column `k`, with the pairings of E8's table
against the columns before it, ends in the columns of one of the sixteen. (Finite check.) -/
theorem columns_search :
    ∀ c0 ∈ R 1, 
    ∀ c1 ∈ R 2, (pr c1 c0 = E8 1 0) →
    ∀ c2 ∈ R 3, (pr c2 c0 = E8 2 0 ∧ pr c2 c1 = E8 2 1) →
    ∀ c3 ∈ R 4, (pr c3 c0 = E8 3 0 ∧ pr c3 c1 = E8 3 1 ∧ pr c3 c2 = E8 3 2) →
    ∀ c4 ∈ R 5, (pr c4 c0 = E8 4 0 ∧ pr c4 c1 = E8 4 1 ∧ pr c4 c2 = E8 4 2 ∧ pr c4 c3 = E8 4 3) →
    ∀ c5 ∈ R 6, (pr c5 c0 = E8 5 0 ∧ pr c5 c1 = E8 5 1 ∧ pr c5 c2 = E8 5 2 ∧ pr c5 c3 = E8 5 3 ∧ pr c5 c4 = E8 5 4) →
    ∀ c6 ∈ R 7, (pr c6 c0 = E8 6 0 ∧ pr c6 c1 = E8 6 1 ∧ pr c6 c2 = E8 6 2 ∧ pr c6 c3 = E8 6 3 ∧ pr c6 c4 = E8 6 4 ∧ pr c6 c5 = E8 6 5) →
    ∀ c7 ∈ R 8, (pr c7 c0 = E8 7 0 ∧ pr c7 c1 = E8 7 1 ∧ pr c7 c2 = E8 7 2 ∧ pr c7 c3 = E8 7 3 ∧ pr c7 c4 = E8 7 4 ∧ pr c7 c5 = E8 7 5 ∧ pr c7 c6 = E8 7 6) →
    ∃ N ∈ chainIsos, (∀ i, N i 0 = c0 i) ∧ (∀ i, N i 1 = c1 i) ∧ (∀ i, N i 2 = c2 i) ∧ (∀ i, N i 3 = c3 i) ∧ (∀ i, N i 4 = c4 i) ∧ (∀ i, N i 5 = c5 i) ∧ (∀ i, N i 6 = c6 i) ∧ (∀ i, N i 7 = c7 i) := by
  decide +kernel

theorem gram_of_iso {M : Mat8} (h : Mᵀ * E8 * M = E8) (i j : Fin 8) :
    pr (fun a => M a i) (fun b => M b j) = E8 i j := by
  have := congrFun (congrFun h i) j
  rw [← this]
  simp only [pr, dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

theorem col_mem {M : Mat8} (h : ∀ n : ℕ, n ≤ 8 → (fun v => M *ᵥ v) '' Storey n = Storey n)
    (k : Fin 8) : (fun i => M i k) ∈ R ((k : ℕ) + 1) := by
  rw [mem_R]
  have hk : (Pi.single k 1 : Fin 8 → ℤ) ∈ Storey ((k : ℕ) + 1) := by
    refine ⟨IsRoot.simple k, fun j hj => ?_⟩
    have : j ≠ k := by
      intro e; subst e; omega
    simp [this]
  have := (h ((k : ℕ) + 1) (by omega)).subset ⟨_, hk, rfl⟩
  convert this using 1
  ext i
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

/-- **There are no others.** A table that keeps the form and every storey is one of the sixteen. -/
theorem chainIso_unique {M : Mat8} (h : IsChainIso M) : M ∈ chainIsos := by
  have g := gram_of_iso h.1
  have hc := col_mem h.2
  obtain ⟨N, hN, h0, h1, h2, h3, h4, h5, h6, h7⟩ := columns_search _ (hc 0) _ (hc 1) (g 1 0) _ (hc 2)
    ⟨g 2 0, g 2 1⟩ _ (hc 3) ⟨g 3 0, g 3 1, g 3 2⟩ _ (hc 4) ⟨g 4 0, g 4 1, g 4 2, g 4 3⟩ _ (hc 5)
    ⟨g 5 0, g 5 1, g 5 2, g 5 3, g 5 4⟩ _ (hc 6) ⟨g 6 0, g 6 1, g 6 2, g 6 3, g 6 4, g 6 5⟩ _ (hc 7)
    ⟨g 7 0, g 7 1, g 7 2, g 7 3, g 7 4, g 7 5, g 7 6⟩
  have : M = N := by
    ext i k
    fin_cases k
    · exact (h0 i).symm
    · exact (h1 i).symm
    · exact (h2 i).symm
    · exact (h3 i).symm
    · exact (h4 i).symm
    · exact (h5 i).symm
    · exact (h6 i).symm
    · exact (h7 i).symm
  rw [this]; exact hN

/-- **The tables with this property are exactly the sixteen.** -/
theorem chainIso_iff {M : Mat8} : IsChainIso M ↔ M ∈ chainIsos :=
  ⟨chainIso_unique, chainIsos_ok M⟩

/-! ## Frames of eight wires -/

/-- The first four: the 24 roots of nodes 2 to 5 (coefficients on nodes 1, 6, 7, 8 are nought). -/
def firstFour : List (Fin 8 → ℤ) :=
  (rootList (k := 8) P8).filter fun v => decide (v 0 = 0 ∧ v 5 = 0 ∧ v 6 = 0 ∧ v 7 = 0)

/-- The wires (of `u`) that some root of the first four pairs with. -/
def touched (u : Fin 8 → Fin 8 → ℤ) : List (Fin 8) :=
  (List.finRange 8).filter fun i => firstFour.any fun r => decide (pr r (u i) ≠ 0)

/-- **Aligned**: the first four lie on exactly four of the eight wires. -/
def Aligned (u : Fin 8 → Fin 8 → ℤ) : Prop := (touched u).length = 4

instance (u : Fin 8 → Fin 8 → ℤ) : Decidable (Aligned u) := by unfold Aligned; infer_instance

/-- **`M` keeps the frame `u` as a set of wires up to sign.** -/
def KeepsWires (M : Mat8) (u : Fin 8 → Fin 8 → ℤ) : Prop :=
  ∀ i, ∃ j, M *ᵥ u i = u j ∨ M *ᵥ u i = -(u j)

instance (M : Mat8) (u : Fin 8 → Fin 8 → ℤ) : Decidable (KeepsWires M u) := by
  unfold KeepsWires; infer_instance

/-- **Put in.** The map's frame: Bourbaki's, the eight doubled wires of `Bridge/RoofIsThePlace.uP`
(restated). -/
def mapFrame : Fin 8 → Fin 8 → ℤ :=
  rowsOf [[0, 1, -1, 0, 0, 0, 0, 0], [0, 1, 1, 0, 0, 0, 0, 0], [0, 1, 1, 2, 0, 0, 0, 0], [0, 1, 1, 2, 2, 0, 0, 0], [0, 1, 1, 2, 2, 2, 0, 0], [0, 1, 1, 2, 2, 2, 2, 0], [0, 1, 1, 2, 2, 2, 2, 2], [4, 5, 7, 10, 8, 6, 4, 2]]

/-- The second aligned frame (moved by `s1`, like the map's). -/
def frameA : Fin 8 → Fin 8 → ℤ :=
  rowsOf [[0, 0, 1, 0, -1, 0, 0, 0], [0, 0, 1, 0, 1, 0, 0, 0], [0, 0, 1, 2, 1, 0, 0, 0], [0, 2, 1, 2, 1, 0, 0, 0], [2, 2, 3, 4, 3, 2, 0, 0], [2, 2, 3, 4, 3, 2, 2, 0], [2, 2, 3, 4, 3, 2, 2, 2], [2, 4, 5, 8, 7, 6, 4, 2]]

/-- **The aligned frame kept by all sixteen.** -/
def keptFrame : Fin 8 → Fin 8 → ℤ :=
  rowsOf [[0, 1, 0, 0, -1, 0, 0, 0], [0, 1, 0, 0, 1, 0, 0, 0], [0, 1, 0, 2, 1, 0, 0, 0], [0, 1, 2, 2, 1, 0, 0, 0], [2, 1, 2, 2, 1, 0, 0, 0], [2, 3, 4, 6, 5, 4, 2, 0], [2, 3, 4, 6, 5, 4, 2, 2], [2, 3, 4, 6, 5, 4, 4, 2]]

theorem firstFour_card : firstFour.length = 24 := by decide +kernel

theorem isFrame_map : Physics.E8.FirstFiveStoreys.IsFrame 8 mapFrame :=
  Physics.E8.FirstFiveStoreys.frame_of_cert 8 _ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem isFrame_A : Physics.E8.FirstFiveStoreys.IsFrame 8 frameA :=
  Physics.E8.FirstFiveStoreys.frame_of_cert 8 _ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem isFrame_kept : Physics.E8.FirstFiveStoreys.IsFrame 8 keptFrame :=
  Physics.E8.FirstFiveStoreys.frame_of_cert 8 _ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem aligned_all : Aligned mapFrame ∧ Aligned frameA ∧ Aligned keptFrame := by decide +kernel

/-- The three are different frames: each has a wire that is no wire of the others, up to sign. -/
theorem three_different :
    (∃ i, ∀ j, mapFrame i ≠ frameA j ∧ mapFrame i ≠ -(frameA j)) ∧
    (∃ i, ∀ j, mapFrame i ≠ keptFrame j ∧ mapFrame i ≠ -(keptFrame j)) ∧
    (∃ i, ∀ j, frameA i ≠ keptFrame j ∧ frameA i ≠ -(keptFrame j)) := by decide +kernel

theorem keptFrame_kept : ∀ M ∈ chainIsos, KeepsWires M keptFrame := by decide +kernel

theorem mapFrame_kept_iff : ∀ d a b c : Bool, KeepsWires (iso d a b c) mapFrame ↔ a = false := by
  decide +kernel

theorem frameA_kept_iff : ∀ d a b c : Bool, KeepsWires (iso d a b c) frameA ↔ a = false := by
  decide +kernel

/-- **Of the three aligned frames exactly one is kept by all sixteen, and the map's is not it.** -/
theorem one_frame_kept :
    (∀ M ∈ chainIsos, KeepsWires M keptFrame) ∧ ¬ (∀ M ∈ chainIsos, KeepsWires M mapFrame) ∧
      ¬ (∀ M ∈ chainIsos, KeepsWires M frameA) := by decide +kernel

/-- `s1` takes the map's frame to a frame that is not aligned: the first four then touch more than
four of its wires. -/
theorem s1_mapFrame_not_aligned : ¬ Aligned (fun i => s1 *ᵥ mapFrame i) := by decide +kernel

/-! ## The labels -/

/-- The five wires of storey 5 (Four's wires): the tower's reading. Wires 0, 1, 2 are the colour
three, wires 3 and 4 the weak pair (wire 3 the lepton's, put in). -/
def five (v : Fin 8 → ℤ) : Fin 5 → ℤ := ![v 0, v 2 - v 0, v 3 - v 2, v 1 + v 4 - v 3, v 4 - v 1]

/-- How the five wires are permuted: `a` swaps wires 0 and 1 (inside the colour three), `b` swaps
wires 3 and 4. -/
def swapIdx (a b : Bool) : Fin 5 → Fin 5 :=
  ![if a then 1 else 0, if a then 0 else 1, 2, if b then 4 else 3, if b then 3 else 4]

/-- **On storey 5 each element permutes the five wires and may turn them all over.** `s1` swaps
the colour wires 0 and 1, `s2` the wires 3 and 4, `sT` does nothing on storey 5 and `-1` turns every
wire over. -/
theorem five_wires : ∀ d a b c : Bool, ∀ r ∈ R 5,
    five (iso d a b c *ᵥ r) = fun i => eps d * five r (swapIdx a b i) := by decide +kernel

/-- Which wire is the lepton's is kept (up to sign) exactly when `b = 0`. -/
theorem lepton_iff : ∀ d a b c : Bool,
    (∀ r ∈ R 5, (five (iso d a b c *ᵥ r) 3 = 0 ↔ five r 3 = 0)) ↔ b = false := by decide +kernel

/-- The sixteen as a list of roots, and their mirror. -/
def Rup : List (Fin 8 → ℤ) :=
  (rootList (k := 8) P8).filter fun v => decide (v 5 = 1 ∧ v 6 = 0 ∧ v 7 = 0)

def Rdn : List (Fin 8 → ℤ) :=
  (rootList (k := 8) P8).filter fun v => decide (v 5 = -1 ∧ v 6 = 0 ∧ v 7 = 0)

theorem mem_Rup {v : Fin 8 → ℤ} : v ∈ Rup ↔ v ∈ Up := by
  unfold Rup
  rw [List.mem_filter, ← cert8.mem_rootList, Physics.Particles.Sixteen.mem_Up]
  simp

theorem mem_Rdn {v : Fin 8 → ℤ} : v ∈ Rdn ↔ v ∈ Down := by
  unfold Rdn
  rw [List.mem_filter, ← cert8.mem_rootList, Physics.Particles.Sixteen.mem_Down]
  simp

theorem rup_card : Rup.length = 16 ∧ Rdn.length = 16 := by decide +kernel

theorem hand_up_list : ∀ d a b c : Bool,
    (∀ v ∈ Rup, iso d a b c *ᵥ v ∈ Rup) ↔ d = false := by decide +kernel

theorem hand_down_list : ∀ d a b c : Bool,
    (∀ v ∈ Rup, iso d a b c *ᵥ v ∈ Rdn) ↔ d = true := by decide +kernel

/-- **The sixteen are kept exactly when `d = 0`.** -/
theorem hand_up (d a b c : Bool) :
    (∀ v ∈ Up, iso d a b c *ᵥ v ∈ Up) ↔ d = false := by
  rw [← hand_up_list d a b c]
  constructor
  · intro h v hv; exact mem_Rup.2 (h v (mem_Rup.1 hv))
  · intro h v hv; exact mem_Rup.1 (h v (mem_Rup.2 hv))

/-- **The sixteen go to their mirror exactly when `d = 1`.** -/
theorem hand_down (d a b c : Bool) :
    (∀ v ∈ Up, iso d a b c *ᵥ v ∈ Down) ↔ d = true := by
  rw [← hand_down_list d a b c]
  constructor
  · intro h v hv; exact mem_Rdn.2 (h v (mem_Rup.1 hv))
  · intro h v hv; exact mem_Rdn.1 (h v (mem_Rup.2 hv))

/-- Reading A of hypercharge: the sixteen's `-1` flips its sign, nothing else touches it. -/
theorem hypA_images : ∀ d a b c : Bool,
    hypAVec ᵥ* iso d a b c = if d then -hypAVec else hypAVec := by decide +kernel

/-- Reading B of hypercharge, second form `hypB'`: `-5` on node 4 and `30` on node 8. -/
def hypB' : Fin 8 → ℤ := ![0, 0, 0, -5, 0, 0, 0, 30]

theorem hypB'_eq : hypB' = hypBVec ᵥ* sT := by decide +kernel

/-- Reading B goes to plus or minus itself or plus or minus `hypB'`: `-1` gives the sign, `sT` the other. -/
theorem hypB_images : ∀ d a b c : Bool,
    hypBVec ᵥ* iso d a b c = (eps d) • (if c then hypB' else hypBVec) := by decide +kernel

theorem hypB_four : hypB' ≠ hypBVec ∧ hypB' ≠ -hypBVec ∧ hypBVec ≠ -hypBVec := by decide +kernel

theorem hypB_kept_iff : ∀ d a b c : Bool,
    (hypBVec ᵥ* iso d a b c = hypBVec ∨ hypBVec ᵥ* iso d a b c = -hypBVec) ↔ c = false := by
  decide +kernel

/-- The χ (root of node 1) and the top root `θ` ride along. -/
theorem iso_node_one : ∀ d a b c : Bool,
    iso d a b c *ᵥ (Pi.single 0 1 : Fin 8 → ℤ) = (eps d * eps a) • (Pi.single 0 1 : Fin 8 → ℤ) := by
  decide +kernel

theorem iso_theta : ∀ d a b c : Bool, iso d a b c *ᵥ θ = (eps d * eps c) • θ := by decide +kernel

/-- **The table: each generator flips exactly one label.** (Frame: `a`; hand: `d`; lepton wire: `b`;
reading B: `c`.) -/
theorem labels_table : ∀ d a b c : Bool,
    (KeepsWires (iso d a b c) mapFrame ↔ a = false) ∧
    ((∀ v ∈ Rup, iso d a b c *ᵥ v ∈ Rup) ↔ d = false) ∧
    ((∀ r ∈ R 5, (five (iso d a b c *ᵥ r) 3 = 0 ↔ five r 3 = 0)) ↔ b = false) ∧
    ((hypBVec ᵥ* iso d a b c = hypBVec ∨ hypBVec ᵥ* iso d a b c = -hypBVec) ↔ c = false) :=
  fun d a b c => ⟨mapFrame_kept_iff d a b c, hand_up_list d a b c, lepton_iff d a b c,
    hypB_kept_iff d a b c⟩

/-- With the map's frame, only the identity keeps all four labels: sixteen alike settings. -/
theorem stab_mapFrame : ∀ d a b c : Bool,
    (KeepsWires (iso d a b c) mapFrame ∧ (∀ v ∈ Rup, iso d a b c *ᵥ v ∈ Rup) ∧
      (∀ r ∈ R 5, (five (iso d a b c *ᵥ r) 3 = 0 ↔ five r 3 = 0)) ∧
      (hypBVec ᵥ* iso d a b c = hypBVec ∨ hypBVec ᵥ* iso d a b c = -hypBVec)) ↔
    (d = false ∧ a = false ∧ b = false ∧ c = false) := by
  intro d a b c
  obtain ⟨h1, h2, h3, h4⟩ := labels_table d a b c
  rw [h1, h2, h3, h4]
  tauto

/-- With the frame kept by all sixteen, the frame label has no second value: the elements that keep
the other three labels are the identity and `s1`. -/
theorem stab_keptFrame : ∀ d a b c : Bool,
    (KeepsWires (iso d a b c) keptFrame ∧ (∀ v ∈ Rup, iso d a b c *ᵥ v ∈ Rup) ∧
      (∀ r ∈ R 5, (five (iso d a b c *ᵥ r) 3 = 0 ↔ five r 3 = 0)) ∧
      (hypBVec ᵥ* iso d a b c = hypBVec ∨ hypBVec ᵥ* iso d a b c = -hypBVec)) ↔
    (d = false ∧ b = false ∧ c = false) := by
  intro d a b c
  have hk : KeepsWires (iso d a b c) keptFrame := keptFrame_kept _ (iso_mem d a b c)
  obtain ⟨-, h2, h3, h4⟩ := labels_table d a b c
  rw [h2, h3, h4]
  constructor
  · rintro ⟨-, h⟩; tauto
  · intro h; exact ⟨hk, by tauto⟩

/-- **Hypercharge A is fixed only up to its sign, and its sign flips exactly when the sixteen go to
their mirror.** For each of the sixteen, either `Y_A` is kept and the sixteen go to themselves, or
`Y_A` changes sign and the sixteen go to their mirror. -/
theorem hypA_sign_iff_hand {M : Mat8} (hM : M ∈ chainIsos) :
    ((∀ v, hypAVec ⬝ᵥ (M *ᵥ v) = hypAVec ⬝ᵥ v) ∧ (∀ v ∈ Up, M *ᵥ v ∈ Up)) ∨
    ((∀ v, hypAVec ⬝ᵥ (M *ᵥ v) = -(hypAVec ⬝ᵥ v)) ∧ (∀ v ∈ Up, M *ᵥ v ∈ Down)) := by
  obtain ⟨d, a, b, c, rfl⟩ := chainIsos_iso M hM
  have hv : ∀ v, hypAVec ⬝ᵥ (iso d a b c *ᵥ v) = (hypAVec ᵥ* iso d a b c) ⬝ᵥ v := fun v => by
    rw [Matrix.dotProduct_mulVec]
  cases d
  · left
    refine ⟨fun v => ?_, (hand_up false a b c).2 rfl⟩
    rw [hv, hypA_images]; simp
  · right
    refine ⟨fun v => ?_, (hand_down true a b c).2 rfl⟩
    rw [hv, hypA_images]; simp

theorem mem_Down_Up_disjoint (v : Fin 8 → ℤ) : ¬ (v ∈ Up ∧ v ∈ Down) := by
  rintro ⟨h1, h2⟩
  have a := (Physics.Particles.Sixteen.mem_Up.1 h1).2.1
  have b := (Physics.Particles.Sixteen.mem_Down.1 h2).2.1
  omega

/-- The two cases exclude each other: `Y_A` is not nought, and the sixteen are not their mirror. -/
theorem hypA_sign_flips_iff {M : Mat8} (hM : M ∈ chainIsos) :
    (∀ v, hypAVec ⬝ᵥ (M *ᵥ v) = -(hypAVec ⬝ᵥ v)) ↔ (∀ v ∈ Up, M *ᵥ v ∈ Down) := by
  rcases hypA_sign_iff_hand hM with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have e4 := h1 (Pi.single 4 1)
    have e5 : ((Pi.single 5 1 : Fin 8 → ℤ)) ∈ Up := by
      rw [Physics.Particles.Sixteen.mem_Up]
      exact ⟨IsRoot.simple 5, by simp, by simp, by simp⟩
    constructor
    · intro h
      have := h (Pi.single 4 1)
      simp [hypAVec, dotProduct, Fin.sum_univ_succ] at this e4
      omega
    · intro h
      have := h _ e5
      have h6 := mem_Down_Up_disjoint (M *ᵥ Pi.single 5 1) ⟨h2 _ e5, this⟩
      exact h6.elim
  · constructor
    · intro _; exact h2
    · intro _; exact h1

end Physics.Tick.ChainSymmetries
