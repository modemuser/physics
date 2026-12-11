import Mathlib

/-!
# The box behind the wall (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOT-019, BOT-062
**Shows:**
- Formalises top-down statements including critCirc_correct, critInvCirc_correct, critCirc_length, crittersInv_critters, critters_crittersInv, critters_bijective.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

noncomputable section

namespace TopDown.Floor.RegionBehindHorizon

open MeasureTheory ProbabilityTheory Finset

/-! ## 1. NOR circuits and the Critters block rule -/

/-- The NOR gate. -/
def norB (x y : Bool) : Bool := !(x || y)

/-- A straight-line circuit of 2-input NOR gates. Wires `0, …, k − 1` are the inputs; gate number `g`
reads wires `i, j` (earlier wires) and its output is the next wire. -/
abbrev Circ := List (ℕ × ℕ)

/-- All wire values of a NOR circuit on the given inputs. -/
def Circ.eval (c : Circ) (inp : List Bool) : List Bool :=
  c.foldl (fun ws g => ws ++ [norB (ws.getD g.1 false) (ws.getD g.2 false)]) inp

/-- The values of the chosen output wires. -/
def Circ.out (c : Circ) (outs : List ℕ) (inp : List Bool) : List Bool :=
  outs.map (fun i => (c.eval inp).getD i false)

/-- A 2×2 block `(a, b, c, d)`: `a` top-left, `b` top-right, `c` bottom-left, `d` bottom-right. -/
abbrev Blk := Bool × Bool × Bool × Bool

def Blk.toList (x : Blk) : List Bool := [x.1, x.2.1, x.2.2.1, x.2.2.2]

/-- `s`, the number of live cells. -/
def Blk.live (x : Blk) : ℕ := x.1.toNat + x.2.1.toNat + x.2.2.1.toNat + x.2.2.2.toNat

/-- **The Critters block rule.** -/
def critters (x : Blk) : Blk :=
  if x.live = 2 then x
  else if x.live = 3 then (!x.2.2.2, !x.2.2.1, !x.2.1, !x.1)
  else (!x.1, !x.2.1, !x.2.2.1, !x.2.2.2)

/-- Its inverse: the same rule with the rotation on `s = 1` instead of `s = 3`. -/
def crittersInv (x : Blk) : Blk :=
  if x.live = 2 then x
  else if x.live = 1 then (!x.2.2.2, !x.2.2.1, !x.2.1, !x.1)
  else (!x.1, !x.2.1, !x.2.2.1, !x.2.2.2)

/-- The NOR circuit for Critters (77 gates; generated and checked by `run914/synth_nor.py`).
Construction: half adders `x₁ = a ⊕ b, y₁ = ab, x₂ = c ⊕ d, y₂ = cd`; `E₂ = [s = 2]`,
`E₃ = [s = 3]`; `out_a = ¬(a ⊕ E₂ ⊕ E₃(a ⊕ d))`, and likewise for `b, c, d`. -/
def critCirc : Circ :=
  [(0, 1), (0, 4), (1, 4), (5, 6), (7, 7), (0, 0), (1, 1), (9, 10), (2, 3), (2, 12), (3, 12),
   (13, 14), (15, 15), (2, 2), (3, 3), (17, 18), (8, 8), (16, 16), (20, 21), (8, 16), (11, 19),
   (11, 24), (19, 24), (25, 26), (27, 27), (23, 23), (28, 28), (29, 30), (22, 31), (32, 32),
   (19, 19), (20, 34), (11, 11), (21, 36), (35, 37), (38, 38), (0, 3), (0, 40), (3, 40),
   (41, 42), (43, 43), (39, 39), (44, 44), (45, 46), (33, 47), (33, 48), (47, 48), (49, 50),
   (51, 51), (1, 2), (1, 53), (2, 53), (54, 55), (56, 56), (57, 57), (45, 58), (33, 59),
   (33, 60), (59, 60), (61, 62), (63, 63), (0, 52), (0, 65), (52, 65), (66, 67), (1, 64),
   (1, 69), (64, 69), (70, 71), (2, 64), (2, 73), (64, 73), (74, 75), (3, 52), (3, 77), (52, 77),
   (78, 79)]

def critCircOuts : List ℕ := [68, 72, 76, 80]

/-- The NOR circuit for the inverse rule (`E₁ = [s = 1]` in place of `E₃`; 77 gates). -/
def critInvCirc : Circ :=
  [(0, 1), (0, 4), (1, 4), (5, 6), (7, 7), (0, 0), (1, 1), (9, 10), (2, 3), (2, 12), (3, 12),
   (13, 14), (15, 15), (2, 2), (3, 3), (17, 18), (8, 8), (16, 16), (20, 21), (8, 16), (11, 19),
   (11, 24), (19, 24), (25, 26), (27, 27), (23, 23), (28, 28), (29, 30), (22, 31), (32, 32),
   (12, 12), (20, 34), (4, 4), (21, 36), (35, 37), (38, 38), (0, 3), (0, 40), (3, 40), (41, 42),
   (43, 43), (39, 39), (44, 44), (45, 46), (33, 47), (33, 48), (47, 48), (49, 50), (51, 51),
   (1, 2), (1, 53), (2, 53), (54, 55), (56, 56), (57, 57), (45, 58), (33, 59), (33, 60),
   (59, 60), (61, 62), (63, 63), (0, 52), (0, 65), (52, 65), (66, 67), (1, 64), (1, 69),
   (64, 69), (70, 71), (2, 64), (2, 73), (64, 73), (74, 75), (3, 52), (3, 77), (52, 77), (78, 79)]

def critInvCircOuts : List ℕ := [68, 72, 76, 80]

/-- **Goal 1 (finite check).** The NOR circuit computes the Critters rule on all 16 block states. -/
theorem critCirc_correct : ∀ a b c d : Bool,
    critCirc.out critCircOuts [a, b, c, d] = (critters (a, b, c, d)).toList := by
  decide +kernel

theorem critInvCirc_correct : ∀ a b c d : Bool,
    critInvCirc.out critInvCircOuts [a, b, c, d] = (crittersInv (a, b, c, d)).toList := by
  decide +kernel

theorem critCirc_length : critCirc.length = 77 ∧ critInvCirc.length = 77 := by decide

/-! ## 2. Bijection -/

theorem crittersInv_critters (x : Blk) : crittersInv (critters x) = x := by
  rcases x with ⟨a, b, c, d⟩; revert a b c d; decide

theorem critters_crittersInv (x : Blk) : critters (crittersInv x) = x := by
  rcases x with ⟨a, b, c, d⟩; revert a b c d; decide

/-- The Critters rule as a bijection of the 16 block states. -/
def critEquiv : Blk ≃ Blk := ⟨critters, crittersInv, crittersInv_critters, critters_crittersInv⟩

/-- **Goal 2a (finite check).** The block rule is a bijection. -/
theorem critters_bijective : Function.Bijective critters := critEquiv.bijective

/-- Block contents as a function of the position `(row, column)` in the block. -/
def blkEquiv : (Fin 2 × Fin 2 → Bool) ≃ Blk where
  toFun f := (f (0, 0), f (0, 1), f (1, 0), f (1, 1))
  invFun x := fun p => if p.1 = 0 then (if p.2 = 0 then x.1 else x.2.1)
    else (if p.2 = 0 then x.2.2.1 else x.2.2.2)
  left_inv f := by
    funext p; rcases p with ⟨r, c⟩
    fin_cases r <;> fin_cases c <;> rfl
  right_inv x := by rcases x with ⟨a, b, c, d⟩; rfl

section Box

variable (m : ℕ)

instance side_neZero : NeZero ((m + 1) * 2) := ⟨by omega⟩

/-- Cells of the torus of side `L = 2(m + 1)`. -/
abbrev Cell := Fin ((m + 1) * 2) × Fin ((m + 1) * 2)

/-- States of the box. -/
abbrev State := Cell m → Bool

/-- **Margolus partition of one axis** with offset `o`: coordinate `i ↦ (block, position)` with
`i − o = 2·block + position (mod L)`. -/
def split (o : ℕ) : Fin ((m + 1) * 2) ≃ Fin (m + 1) × Fin 2 :=
  (Equiv.subRight (Fin.ofNat ((m + 1) * 2) o)).trans finProdFinEquiv.symm

/-- Cell number of position `p` in block `b`: `2b + p + o (mod L)`. -/
lemma split_symm_apply (o : ℕ) (b : Fin (m + 1)) (p : Fin 2) :
    (split m o).symm (b, p) = finProdFinEquiv (b, p) + Fin.ofNat ((m + 1) * 2) o := rfl

/-- Cells ↔ (block of the 2D grid, position inside the block). -/
def cellEquiv (o : ℕ) : Cell m ≃ (Fin (m + 1) × Fin (m + 1)) × (Fin 2 × Fin 2) :=
  ((split m o).prodCongr (split m o)).trans (Equiv.prodProdProdComm _ _ _ _)

/-- Box states ↔ families of block contents (one block per grid block). -/
def blocks (o : ℕ) : State m ≃ (Fin (m + 1) × Fin (m + 1) → Blk) :=
  ((cellEquiv m o).arrowCongr (Equiv.refl Bool)).trans
    ((Equiv.curry _ _ _).trans (Equiv.piCongrRight (fun _ => blkEquiv)))

lemma blocks_apply (o : ℕ) (x : State m) (B : Fin (m + 1) × Fin (m + 1)) :
    blocks m o x B = blkEquiv (fun p => x ((cellEquiv m o).symm (B, p))) := rfl

/-- **One step of the box** with block rule `β` and offset `o`: apply `β` to every block of the
offset-`o` partition. A product of disjoint block bijections. -/
def boxStep (β : Blk ≃ Blk) (o : ℕ) : State m ≃ State m :=
  (blocks m o).trans ((Equiv.piCongrRight (fun _ => β)).trans (blocks m o).symm)

/-- **Goal 2b.** One full step of the box is a bijection, under either offset. *Textbook.* -/
theorem boxStep_bijective (β : Blk ≃ Blk) (o : ℕ) : Function.Bijective (boxStep m β o) :=
  (boxStep m β o).bijective

theorem critters_step_bijective (o : ℕ) : Function.Bijective (boxStep m critEquiv o) :=
  boxStep_bijective m critEquiv o

/-- The box run for `n` steps, alternating offsets `0, 1, 0, 1, …` (Margolus). -/
def evolve (β : Blk ≃ Blk) : ℕ → State m ≃ State m
  | 0 => Equiv.refl _
  | n + 1 => (evolve β n).trans (boxStep m β (n % 2))

end Box

/-! ## 3. Clean uncompute (Bennett) -/

/-- Reversible operations on a register of wires: `norx t i j` sets wire `t ← t ⊕ NOR(i, j)` (a NOR
gate writing into a fresh wire); `cnot t i` sets `t ← t ⊕ i` (copy into a zero wire). -/
inductive ROp
  | norx (t i j : ℕ)
  | cnot (t i : ℕ)

def getW (ws : List Bool) (i : ℕ) : Bool := ws.getD i false

def ROp.apply : ROp → List Bool → List Bool
  | .norx t i j, ws => ws.set t (xor (getW ws t) (norB (getW ws i) (getW ws j)))
  | .cnot t i, ws => ws.set t (xor (getW ws t) (getW ws i))

/-- Well-formed: the target is not one of the read wires. -/
def ROp.ok : ROp → Bool
  | .norx t i j => t != i && t != j
  | .cnot t i => t != i

def ROp.isNor : ROp → Bool
  | .norx .. => true
  | .cnot .. => false

def runR (p : List ROp) (ws : List Bool) : List Bool := p.foldl (fun ws o => o.apply ws) ws

lemma getW_set_ne (ws : List Bool) {t k : ℕ} (v : Bool) (h : t ≠ k) :
    getW (ws.set t v) k = getW ws k := by
  simp [getW, List.getD_eq_getElem?_getD, List.getElem?_set_ne h]

lemma set_xor_twice (ws : List Bool) (t : ℕ) (n : Bool) :
    (ws.set t (xor (getW ws t) n)).set t (xor (getW (ws.set t (xor (getW ws t) n)) t) n) = ws := by
  by_cases ht : t < ws.length
  · have : getW (ws.set t (xor (getW ws t) n)) t = xor (getW ws t) n := by
      simp [getW, List.getD_eq_getElem?_getD, ht]
    rw [this, List.set_set, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    have hg : getW ws t = ws[t] := by simp [getW, List.getD_eq_getElem?_getD, ht]
    rw [hg, List.set_getElem_self]
  · push Not at ht
    rw [List.set_eq_of_length_le ht, List.set_eq_of_length_le ht]

/-- Every well-formed operation is an involution. -/
theorem ROp.apply_apply (o : ROp) (h : o.ok = true) (ws : List Bool) : o.apply (o.apply ws) = ws := by
  cases o with
  | norx t i j =>
    simp only [ROp.ok, Bool.and_eq_true, bne_iff_ne] at h
    simp only [ROp.apply]
    rw [getW_set_ne _ _ h.1, getW_set_ne _ _ h.2]
    exact set_xor_twice ws t _
  | cnot t i =>
    simp only [ROp.ok, bne_iff_ne] at h
    simp only [ROp.apply]
    rw [getW_set_ne _ _ h]
    exact set_xor_twice ws t _

/-- Running a well-formed program backwards undoes it. -/
theorem runR_reverse (p : List ROp) (h : ∀ o ∈ p, o.ok = true) (ws : List Bool) :
    runR p.reverse (runR p ws) = ws := by
  induction p generalizing ws with
  | nil => rfl
  | cons o p ih =>
    have hp : ∀ o ∈ p, o.ok = true := fun o' ho' => h o' (List.mem_cons_of_mem _ ho')
    simp only [runR, List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil] at ih ⊢
    rw [ih hp, ROp.apply_apply o (h o (List.mem_cons_self))]

/-- A well-formed program is a bijection of the wire states (it erases nothing). *Textbook.* -/
def runEquiv (p : List ROp) (h : ∀ o ∈ p, o.ok = true) : List Bool ≃ List Bool where
  toFun := runR p
  invFun := runR p.reverse
  left_inv := runR_reverse p h
  right_inv ws := by
    have h' : ∀ o ∈ p.reverse, o.ok = true := fun o ho => h o (List.mem_reverse.mp ho)
    simpa using runR_reverse p.reverse h' ws

/-- Index map from a circuit's wire numbering (inputs `0..3`, gate `k` = wire `4 + k`) to the
register: inputs at `bin + w`, gate `k` at `bg + k`. -/
def relabel (bin bg w : ℕ) : ℕ := if w < 4 then bin + w else bg + (w - 4)

def fwdOpsAux (bin bg : ℕ) : ℕ → Circ → List ROp
  | _, [] => []
  | k, g :: c => .norx (bg + k) (relabel bin bg g.1) (relabel bin bg g.2) :: fwdOpsAux bin bg (k + 1) c

/-- The circuit as reversible operations writing into scratch wires `bg, bg + 1, …`. -/
def fwdOps (c : Circ) (bin bg : ℕ) : List ROp := fwdOpsAux bin bg 0 c

def copyOpsAux (bin bg dst : ℕ) : ℕ → List ℕ → List ROp
  | _, [] => []
  | k, o :: os => .cnot (dst + k) (relabel bin bg o) :: copyOpsAux bin bg dst (k + 1) os

/-- Copy the outputs into the register at `dst, dst + 1, …`. -/
def copyOps (outs : List ℕ) (bin bg dst : ℕ) : List ROp := copyOpsAux bin bg dst 0 outs

/-- **Bennett's construction** (compute, copy, uncompute). Register layout: main `0..3`, scratch
`4..80`, output `81..84`. Maps `(x, 0, 0) ↦ (x, 0, critters x)`. -/
def bennett : List ROp :=
  fwdOps critCirc 0 4 ++ copyOps critCircOuts 0 4 81 ++ (fwdOps critCirc 0 4).reverse

/-- **The clean in-place block step.** Bennett for `critters` into the auxiliary register, then
Bennett for `crittersInv` from the auxiliary register XORed into the main register (which clears
it, since `crittersInv (critters x) = x`), then move the result back. Layout: main `0..3`, scratch
`4..80`, auxiliary `81..84`, second scratch `85..161`. -/
def cleanStep : List ROp :=
  bennett ++
  fwdOps critInvCirc 81 85 ++ copyOps critInvCircOuts 81 85 0 ++ (fwdOps critInvCirc 81 85).reverse ++
  [.cnot 0 81, .cnot 1 82, .cnot 2 83, .cnot 3 84, .cnot 81 0, .cnot 82 1, .cnot 83 2, .cnot 84 3]

/-- **Goal 3, Bennett (finite check).** Compute, copy, uncompute: every scratch wire returns to `0`
on every input. -/
theorem bennett_correct : ∀ a b c d : Bool,
    runR bennett ([a, b, c, d] ++ List.replicate 81 false) =
      [a, b, c, d] ++ List.replicate 77 false ++ (critters (a, b, c, d)).toList := by
  decide +kernel

/-- **Goal 3, clean in-place step (finite check).** Starting from the block state and all other wires
`0`, the clean step leaves the Critters image in the main register and every other wire (scratch
and auxiliary) at `0`, for all 16 block states. -/
theorem cleanStep_correct : ∀ a b c d : Bool,
    runR cleanStep ([a, b, c, d] ++ List.replicate 158 false) =
      (critters (a, b, c, d)).toList ++ List.replicate 158 false := by
  decide +kernel

theorem cleanStep_ok : ∀ o ∈ cleanStep, o.ok = true := by decide +kernel

/-- **Gate count.** The clean in-place block step uses 308 NOR gates (each applied reversibly as
`t ← t ⊕ NOR(i, j)`) and 16 copy gates; Bennett's compute–copy–uncompute alone uses 154 and 4. -/
theorem cleanStep_count :
    (cleanStep.filter ROp.isNor).length = 308 ∧ (cleanStep.filter (!·.isNor)).length = 16 ∧
    (bennett.filter ROp.isNor).length = 154 ∧ (bennett.filter (!·.isNor)).length = 4 := by
  set_option maxRecDepth 100000 in decide +kernel

lemma runEquiv_coe (p : List ROp) (h : ∀ o ∈ p, o.ok = true) : ⇑(runEquiv p h) = runR p := rfl

/-- **Goal 3, erases nothing.** The clean step is a bijection on all register states (`runEquiv`),
and on the clean inputs it is the Critters rule with every scratch wire back at `0`. -/
theorem cleanStep_equiv :
    Function.Bijective (runR cleanStep) ∧
    ∀ a b c d : Bool, runR cleanStep ([a, b, c, d] ++ List.replicate 158 false) =
      (critters (a, b, c, d)).toList ++ List.replicate 158 false := by
  refine ⟨?_, cleanStep_correct⟩
  rw [← runEquiv_coe cleanStep cleanStep_ok]
  exact (runEquiv cleanStep cleanStep_ok).bijective

/-! ## 4. NAND from NOR -/

/-- NAND from four NOR gates: `¬a`, `¬b`, `a ∧ b = NOR(¬a, ¬b)`, `NAND = NOR(a ∧ b, a ∧ b)`. -/
def nandCirc : Circ := [(0, 0), (1, 1), (2, 3), (4, 4)]

/-- **Goal 4 (finite check).** -/
theorem nandCirc_correct : ∀ a b : Bool, nandCirc.out [5] [a, b] = [!(a && b)] := by decide

end TopDown.Floor.RegionBehindHorizon
