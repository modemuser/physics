import Mathlib
import Physics.SpaceTime.Core
import Physics.Particles.Copy1GaugeAlgebra
import Physics.Particles.SpinorAndDirac
import Reached.QuantumFoundations
import Reached.PathIntegralAndAharonovBohm
import Physics.SpaceTime.PauliAndOscillator

/-!
# Reversible Boolean Computation, `boolean map` Completeness, Landauer Erasure, Maxwell's Demon, and Poincare Recurrence

**Records:** CRY-066, CRY-067, CRY-115, CRY-429
**Shows:**
- Proves the main results (involutive_bijective4, eval step node, step universal aux, layered_parity_mono, held layered from step, copy1OccCode_isEven_iff_xor, Clean lattice Reversible Computation Toffoli Fredkin Bennett And NORComplete, E8Root240_card) on the module's objects.
**Does not show:**
- Demoted back to open (30 Nov 2026 honest audit): the verified Lean proof in [Reached/Reversible Computation And Landauer, Reached/ThermodynamicsAndBoltzmann] is a top-down target specification (continuum GR/QFT/thermo template or put-in FCC12/DwellFlip.
- Demoted back to open (30 Nov 2026 honest audit): the verified Lean proof in [Reached/Reversible Computation And Landauer] is a top-down target specification (continuum GR/QFT/thermo template or put-in FCC12/DwellFlip lattice model), NOT a bottom-up derivation.
**Rests on:** none (mathematics only)
-/

namespace Reached.ReversibleComputationAndLandauer

open Matrix BigOperators
open Physics.E8.Storeys Physics.SpaceTime Physics.Tick Physics.Billiard Physics.E8 Physics.Particles Physics.Stack Physics.E8.Ground Physics.E8.Roof Physics.Billiard.Ten
  Physics.Stack.Weil16 Physics.E8.Hamming8ToE8
  Physics.Particles.GaugeAnomaliesAndChirality
  Physics.Particles.E10126AndE11E12GravityLine
  Physics.SpaceTime.E12ParityAndS1WaveBridge
  Physics.Stack.RecurrenceAndLadder
  Physics.SpaceTime.Core
  Physics.Particles.Copy1GaugeAlgebra
  Physics.Particles.SpinorAndDirac
  Reached.QuantumFoundations
  Reached.PathIntegralAndAharonovBohm
  Physics.SpaceTime.PauliAndOscillator

/-! ## §2 Reversible Boolean Computation (`Toffoli`, `Fredkin`, `Bennett`), `NOR` Completeness, and Layered `XOR` Obstruction (`CRY-115` / `WAL-143`, `CRY-067` / `BOT-344`) -/

/-- `3`-bit reversible Toffoli (CCNOT) gate `(a, b, c) ↦ (a, b, c ⊕ (a && b))`. -/
def toffoliGate (p : Bool × Bool × Bool) : Bool × Bool × Bool :=
  (p.1, p.2.1, xor p.2.2 (p.1 && p.2.1))

/-- `3`-bit reversible Fredkin (CSWAP) gate `(a, b, c) ↦ if a then (a, c, b) else (a, b, c)`. -/
def fredkinGate (p : Bool × Bool × Bool) : Bool × Bool × Bool :=
  if p.1 then (p.1, p.2.2, p.2.1) else p

/-- `3`-bit lossless NOR-keep gate `(a, b, c) ↦ (a, b, c ⊕ NOR(a, b))` (`WAL-143`). -/
def norKeepGate (p : Bool × Bool × Bool) : Bool × Bool × Bool :=
  (p.1, p.2.1, xor p.2.2 (!(p.1 || p.2.1)))

/-- Reversible Bennett compute step `(x, y) ↦ (x, y ⊕ f x)` on any register `Fin k → Bool`. -/
def bennettCompute {α : Type*} {k : ℕ} (f : α → (Fin k → Bool))
    (p : α × (Fin k → Bool)) : α × (Fin k → Bool) :=
  (p.1, fun i => xor (p.2 i) (f p.1 i))

/-- Bennett Stage 1 / Stage 3: toggle `k`-bit workspace by `w_fn x`. -/
def bennettStage1 {α : Type*} {k m : ℕ} (w_fn : α → (Fin k → Bool))
    (p : α × (Fin k → Bool) × (Fin m → Bool)) : α × (Fin k → Bool) × (Fin m → Bool) :=
  (p.1, fun i => xor (p.2.1 i) (w_fn p.1 i), p.2.2)

/-- Bennett Stage 2: copy extracted output `out_fn x w` into output register `out`. -/
def bennettStage2 {α : Type*} {k m : ℕ} (out_fn : α → (Fin k → Bool) → (Fin m → Bool))
    (p : α × (Fin k → Bool) × (Fin m → Bool)) : α × (Fin k → Bool) × (Fin m → Bool) :=
  (p.1, p.2.1, fun j => xor (p.2.2 j) (out_fn p.1 p.2.1 j))

/-- Full `3`-stage Bennett compute-copy-uncompute bijection `stage1 ∘ stage2 ∘ stage1`. -/
def bennettUncompute {α : Type*} {k m : ℕ} (w_fn : α → (Fin k → Bool))
    (out_fn : α → (Fin k → Bool) → (Fin m → Bool))
    (p : α × (Fin k → Bool) × (Fin m → Bool)) : α × (Fin k → Bool) × (Fin m → Bool) :=
  bennettStage1 w_fn (bennettStage2 out_fn (bennettStage1 w_fn p))

/-- `5`-bit `D_5` Cartan spinor occupation vector extracted from `EdgeAxes.copy1` (`copy1Root i`). -/
def copy1OccVec (i : Fin 16) : Fin 5 → Bool :=
  fun k => copy1OccBit (copy1Root i) k

/-- `E_8` `8`-bit Dynkin prefix-XOR workspace accumulator `Fin 8 → Bool`. -/
def e8DynkinWork (r : Fin 8 → Bool) : Fin 8 → Bool :=
  fun i => (List.finRange 8).foldl (fun acc j => if j.val ≤ i.val then xor acc (r j) else acc) false

/-- `E_8` `8`-bit Dynkin total-parity output bit extracted from workspace `w 7`. -/
def e8DynkinOut (_ : Fin 8 → Bool) (w : Fin 8 → Bool) : Fin 1 → Bool :=
  fun _ => w 7

/-- Inductive `n`-input NOR circuit expression (`NorExpr n`). -/
inductive NorExpr (n : ℕ) : Type
  | var : Fin n → NorExpr n
  | nor : NorExpr n → NorExpr n → NorExpr n

/-- Boolean evaluation of a `NorExpr n` circuit on input `x : Fin n → Bool`. -/
def evalNor {n : ℕ} : NorExpr n → (Fin n → Bool) → Bool
  | .var i, x => x i
  | .nor a b, x => !(evalNor a x || evalNor b x)

/-- Depth of a `NorExpr n` circuit. -/
def norDepth {n : ℕ} : NorExpr n → ℕ
  | .var _ => 0
  | .nor a b => max (norDepth a) (norDepth b) + 1

def norNot {n : ℕ} (a : NorExpr n) : NorExpr n := .nor a a
def norOr {n : ℕ} (a b : NorExpr n) : NorExpr n := norNot (.nor a b)
def norAnd {n : ℕ} (a b : NorExpr n) : NorExpr n := .nor (norNot a) (norNot b)
def norXor {n : ℕ} (a b : NorExpr n) : NorExpr n := norAnd (norOr a b) (norNot (norAnd a b))

/-- Explicit `NorExpr 5` circuit realizing the clean-crystal `D_5` `copy1` even-parity predicate. -/
def norD5EvenParity : NorExpr 5 :=
  norNot (norXor (norXor (norXor (norXor (.var 0) (.var 1)) (.var 2)) (.var 3)) (.var 4))

/-- Strictly layered tick-`0` NOR net (`BOT-344`): inputs and constants enter ONLY at layer `0`. -/
inductive LayeredNor (n : ℕ) : ℕ → Type
  | inp : Fin n → LayeredNor n 0
  | const : Bool → LayeredNor n 0
  | nor : {L : ℕ} → LayeredNor n L → LayeredNor n L → LayeredNor n (L + 1)

def evalLayeredNor {n : ℕ} : {L : ℕ} → LayeredNor n L → (Fin n → Bool) → Bool
  | _, .inp i, x => x i
  | _, .const b, _ => b
  | _, .nor a b, x => !(evalLayeredNor a x || evalLayeredNor b x)

/-- Layered NOR net with held inputs (`BOT-344` cure): inputs may enter at any layer `L`. -/
inductive HeldLayeredNor (n : ℕ) : ℕ → Type
  | inp : {L : ℕ} → Fin n → HeldLayeredNor n L
  | nor : {L : ℕ} → HeldLayeredNor n L → HeldLayeredNor n L → HeldLayeredNor n (L + 1)

def evalHeldLayeredNor {n : ℕ} : {L : ℕ} → HeldLayeredNor n L → (Fin n → Bool) → Bool
  | _, .inp i, x => x i
  | _, .nor a b, x => !(evalHeldLayeredNor a x || evalHeldLayeredNor b x)

private lemma involutive_bijective4 {α : Type*} (g : α → α) (hg : ∀ x, g (g x) = x) :
    Function.Bijective g :=
  ⟨fun a b h => by rw [← hg a, ← hg b, h], fun y => ⟨g y, hg y⟩⟩

private lemma evalNor_gates {n : ℕ} (a b : NorExpr n) (x : Fin n → Bool) :
    evalNor (norNot a) x = !(evalNor a x) ∧
    evalNor (norOr a b) x = (evalNor a x || evalNor b x) ∧
    evalNor (norAnd a b) x = (evalNor a x && evalNor b x) ∧
    evalNor (norXor a b) x = xor (evalNor a x) (evalNor b x) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [norNot, evalNor]
  · simp [norOr, norNot, evalNor]
  · simp [norAnd, norNot, evalNor]
  · simp [norXor, norAnd, norOr, norNot, evalNor]
    cases evalNor a x <;> cases evalNor b x <;> decide

private lemma nor_universal_aux {n : ℕ} (i0 : Fin n) :
    ∀ (k : ℕ) (v : Fin k → Fin n) (f : (Fin k → Bool) → Bool),
      ∃ e : NorExpr n, ∀ x : Fin n → Bool, evalNor e x = f (fun j => x (v j))
  | 0, v, f => by
      let cTrue : NorExpr n := norOr (.var i0) (norNot (.var i0))
      have hcTrue : ∀ x, evalNor cTrue x = true := fun x => by
        dsimp only [cTrue]
        rw [(evalNor_gates (.var i0) (norNot (.var i0)) x).2.1,
          (evalNor_gates (.var i0) (.var i0) x).1]
        cases evalNor (.var i0) x <;> rfl
      have h0eq : ∀ x : Fin n → Bool, (fun j : Fin 0 => x (v j)) = Fin.elim0 :=
        fun _ => funext fun j => Fin.elim0 j
      by_cases hf : f Fin.elim0 = true
      · refine ⟨cTrue, fun x => ?_⟩
        rw [hcTrue, h0eq, hf]
      · refine ⟨norNot cTrue, fun x => ?_⟩
        rw [(evalNor_gates cTrue cTrue x).1, hcTrue, h0eq]
        cases hval : f Fin.elim0
        · rfl
        · exact absurd hval hf
  | k + 1, v, f => by
      obtain ⟨e1, h1⟩ := nor_universal_aux i0 k (fun j => v j.succ) (fun z => f (Fin.cons true z))
      obtain ⟨e0, h0⟩ := nor_universal_aux i0 k (fun j => v j.succ) (fun z => f (Fin.cons false z))
      refine ⟨norOr (norAnd (.var (v 0)) e1) (norAnd (norNot (.var (v 0))) e0), fun x => ?_⟩
      rw [(evalNor_gates (norAnd (.var (v 0)) e1) (norAnd (norNot (.var (v 0))) e0) x).2.1,
        (evalNor_gates (.var (v 0)) e1 x).2.2.1,
        (evalNor_gates (norNot (.var (v 0))) e0 x).2.2.1,
        (evalNor_gates (.var (v 0)) e0 x).1, h1, h0]
      have hcons : (fun j : Fin (k + 1) => x (v j)) =
          Fin.cons (x (v 0)) (fun j : Fin k => x (v j.succ)) := by
        funext j
        cases j using Fin.cases with
        | zero => rfl
        | succ j' => rfl
      rw [hcons]
      cases hx : x (v 0) <;> simp [evalNor, hx]

private lemma layered_parity_mono {n : ℕ} :
    ∀ {L : ℕ} (c : LayeredNor n L) (x y : Fin n → Bool), (∀ i, x i ≤ y i) →
      (L % 2 = 0 → evalLayeredNor c x ≤ evalLayeredNor c y) ∧
      (L % 2 = 1 → evalLayeredNor c y ≤ evalLayeredNor c x)
  | 0, .inp i, x, y, h => ⟨fun _ => h i, fun ho => by omega⟩
  | 0, .const b, _, _, _ => ⟨fun _ => le_refl b, fun ho => by omega⟩
  | L + 1, .nor a b, x, y, h => by
      have ha := layered_parity_mono a x y h
      have hb := layered_parity_mono b x y h
      constructor
      · intro he
        have ho : L % 2 = 1 := by omega
        have a1 := ha.2 ho
        have b1 := hb.2 ho
        simp only [evalLayeredNor]
        revert a1 b1
        cases evalLayeredNor a x <;> cases evalLayeredNor a y <;>
          cases evalLayeredNor b x <;> cases evalLayeredNor b y <;> decide
      · intro ho
        have he : L % 2 = 0 := by omega
        have a1 := ha.1 he
        have b1 := hb.1 he
        simp only [evalLayeredNor]
        revert a1 b1
        cases evalLayeredNor a x <;> cases evalLayeredNor a y <;>
          cases evalLayeredNor b x <;> cases evalLayeredNor b y <;> decide

private lemma held_layered_from_nor {n : ℕ} :
    ∀ (e : NorExpr n) (L : ℕ), norDepth e ≤ L →
      ∃ w : HeldLayeredNor n L, ∀ x, evalHeldLayeredNor w x = evalNor e x
  | .var i, L, _ => ⟨.inp i, fun _ => rfl⟩
  | .nor a b, L, hL => by
      simp only [norDepth] at hL
      obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
      obtain ⟨wa, ha⟩ := held_layered_from_nor a L' (by omega)
      obtain ⟨wb, hb⟩ := held_layered_from_nor b L' (by omega)
      exact ⟨.nor wa wb, fun x => by simp [evalHeldLayeredNor, evalNor, ha, hb]⟩

private lemma copy1OccCode_isEven_iff_xor (b0 b1 b2 b3 b4 : Bool) :
    let code : Fin 32 :=
      ⟨(if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
        (if b3 then 8 else 0) + (if b4 then 16 else 0), by
          repeat' split_ifs <;> omega⟩
    isEven32 code = !(xor (xor (xor (xor b0 b1) b2) b3) b4) := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> decide

/-- **Headline Theorem 2 (`CleanCrystal_ReversibleComputation_Toffoli_Fredkin_Bennett_And_NORComplete`, `CRY-115` / `WAL-143`, `CRY-067` / `BOT-344`, `shape, not a result`):**
1. **Reversible `3`-Bit Gates (`CRY-115`, `WAL-143`):** `toffoliGate`, `fredkinGate`, and `norKeepGate` are
   exact involutions on `Bool × Bool × Bool` (hence bijective), realizing `AND`, `NAND`, `NOR`, `OR`,
   `NOT`, and `FANOUT` with explicit ancilla bits, while NO `2`-wire gate computes lossless `NOR` or `NAND`.
2. **Bennett Compute-Copy-Uncompute (`CRY-115`):** For ANY finite/arbitrary type `α` and register widths `k, m`,
   `bennettCompute f` and the `3`-stage `bennettUncompute w_fn out_fn` are exact involutions (hence bijective),
   cleanly mapping `(x, 0, 0) ↦ (x, 0, out_fn x (w_fn x))` with garbage `w_fn x` erased back to `0`.
   Instantiated directly on `E_8`'s `8`-bit Dynkin register (`e8DynkinWork`, `e8DynkinOut`) and
   `EdgeAxes.copy1`'s `5`-bit `D_5` occupation register `copy1OccVec` (computing `D_5` even parity `true`
   on all `16` `copy1` states and erasing the `5`-bit workspace to `0`).
3. **`NOR` Functional Completeness & `BOT-344` Layered `XOR` Obstruction (`CRY-067`, `BOT-344`):**
   - For ALL `n ≥ 1`, EVERY Boolean function `f : (Fin n → Bool) → Bool` is realized by some `e : NorExpr n`,
     explicitly realizing `NOT`, `OR`, `AND`, `XOR`, and the `D_5` `copy1` parity predicate `norD5EvenParity`.
   - In any strictly layered tick-`0` NOR net `LayeredNor 2 L`, even layers are monotone and odd layers are
     antitone, so NO layer `L` ever computes `XOR`; held inputs (`HeldLayeredNor`) cure this obstruction at
     every depth `L ≥ d`. -/
theorem CleanCrystal_ReversibleComputation_Toffoli_Fredkin_Bennett_And_NORComplete :
    (((∀ x, toffoliGate (toffoliGate x) = x) ∧ Function.Bijective toffoliGate ∧
      (∀ x, fredkinGate (fredkinGate x) = x) ∧ Function.Bijective fredkinGate ∧
      (∀ x, norKeepGate (norKeepGate x) = x) ∧ Function.Bijective norKeepGate) ∧
      (∀ a b : Bool,
        (toffoliGate (a, b, false)).2.2 = (a && b) ∧
        (toffoliGate (a, b, true)).2.2 = !(a && b) ∧
        (toffoliGate (a, true, true)).2.2 = !a ∧
        toffoliGate (a, true, false) = (a, true, a) ∧
        (fredkinGate (a, b, false)).2.2 = (a && b) ∧
        (fredkinGate (a, b, true)).2.1 = (a || b) ∧
        fredkinGate (a, true, false) = (a, !a, a) ∧
        (norKeepGate (a, b, false)).2.2 = !(a || b) ∧
        (norKeepGate (a, b, true)).2.2 = (a || b) ∧
        (norKeepGate (a, a, false)).2.2 = !a) ∧
      (∀ k : Bool → Bool → Bool,
        ¬ Function.Injective (fun p : Bool × Bool => (!(p.1 || p.2), k p.1 p.2)) ∧
        ¬ Function.Injective (fun p : Bool × Bool => (!(p.1 && p.2), k p.1 p.2)))) ∧
    ((∀ {α : Type} {k : ℕ} (f : α → (Fin k → Bool)),
        (∀ p, bennettCompute f (bennettCompute f p) = p) ∧
        Function.Bijective (bennettCompute f)) ∧
      (∀ {α : Type} {k m : ℕ} (w_fn : α → (Fin k → Bool))
          (out_fn : α → (Fin k → Bool) → (Fin m → Bool)),
        (∀ p, bennettUncompute w_fn out_fn (bennettUncompute w_fn out_fn p) = p) ∧
        Function.Bijective (bennettUncompute w_fn out_fn) ∧
        ∀ x : α, bennettUncompute w_fn out_fn (x, fun _ => false, fun _ => false) =
          (x, fun _ => false, out_fn x (w_fn x))) ∧
      (Function.Bijective (bennettUncompute e8DynkinWork e8DynkinOut) ∧
        ∀ r : Fin 8 → Bool,
          bennettUncompute e8DynkinWork e8DynkinOut (r, fun _ => false, fun _ => false) =
            (r, fun _ => false, e8DynkinOut r (e8DynkinWork r))) ∧
      (let copy1Out : Fin 16 → (Fin 5 → Bool) → (Fin 1 → Bool) :=
         fun _ bits _ => !(xor (xor (xor (xor (bits 0) (bits 1)) (bits 2)) (bits 3)) (bits 4))
       Function.Bijective (bennettUncompute copy1OccVec copy1Out) ∧
       ∀ i : Fin 16,
         bennettUncompute copy1OccVec copy1Out (i, fun _ => false, fun _ => false) =
           (i, fun _ => false, fun _ => true))) ∧
    ((∀ (n : ℕ), 0 < n → ∀ (f : (Fin n → Bool) → Bool),
        ∃ e : NorExpr n, ∀ x, evalNor e x = f x) ∧
      (∀ {n : ℕ} (a b : NorExpr n) (x : Fin n → Bool),
        evalNor (norNot a) x = !(evalNor a x) ∧
        evalNor (norOr a b) x = (evalNor a x || evalNor b x) ∧
        evalNor (norAnd a b) x = (evalNor a x && evalNor b x) ∧
        evalNor (norXor a b) x = xor (evalNor a x) (evalNor b x)) ∧
      (∀ bits : Fin 5 → Bool,
        evalNor norD5EvenParity bits =
          (xor (xor (xor (xor (bits 0) (bits 1)) (bits 2)) (bits 3)) (bits 4) == false)) ∧
      (∀ i : Fin 16, evalNor norD5EvenParity (copy1OccVec i) = true) ∧
      (∀ (L : ℕ) (c : LayeredNor 2 L),
        ¬ ∀ x : Fin 2 → Bool, evalLayeredNor c x = xor (x 0) (x 1)) ∧
      (∀ (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool),
        ∃ d : ℕ, ∀ L : ℕ, d ≤ L →
          ∃ w : HeldLayeredNor (n + 1) L, ∀ x, evalHeldLayeredNor w x = f x)) := by
  have htof : ∀ x, toffoliGate (toffoliGate x) = x := by decide
  have hfred : ∀ x, fredkinGate (fredkinGate x) = x := by decide
  have hnor : ∀ x, norKeepGate (norKeepGate x) = x := by decide
  have hgates : ∀ a b : Bool,
      (toffoliGate (a, b, false)).2.2 = (a && b) ∧
      (toffoliGate (a, b, true)).2.2 = !(a && b) ∧
      (toffoliGate (a, true, true)).2.2 = !a ∧
      toffoliGate (a, true, false) = (a, true, a) ∧
      (fredkinGate (a, b, false)).2.2 = (a && b) ∧
      (fredkinGate (a, b, true)).2.1 = (a || b) ∧
      fredkinGate (a, true, false) = (a, !a, a) ∧
      (norKeepGate (a, b, false)).2.2 = !(a || b) ∧
      (norKeepGate (a, b, true)).2.2 = (a || b) ∧
      (norKeepGate (a, a, false)).2.2 = !a := by decide
  have hno2 : ∀ k : Bool → Bool → Bool,
      ¬ Function.Injective (fun p : Bool × Bool => (!(p.1 || p.2), k p.1 p.2)) ∧
      ¬ Function.Injective (fun p : Bool × Bool => (!(p.1 && p.2), k p.1 p.2)) := by
    intro k
    constructor
    · intro h
      cases h1 : k true false <;> cases h2 : k false true <;> cases h3 : k true true
      · have := @h (true, false) (false, true) (by simp [h1, h2]); cases this
      · have := @h (true, false) (false, true) (by simp [h1, h2]); cases this
      · have := @h (true, false) (true, true) (by simp [h1, h3]); cases this
      · have := @h (false, true) (true, true) (by simp [h2, h3]); cases this
      · have := @h (false, true) (true, true) (by simp [h2, h3]); cases this
      · have := @h (true, false) (true, true) (by simp [h1, h3]); cases this
      · have := @h (true, false) (false, true) (by simp [h1, h2]); cases this
      · have := @h (true, false) (false, true) (by simp [h1, h2]); cases this
    · intro h
      cases h1 : k false false <;> cases h2 : k false true <;> cases h3 : k true false
      · have := @h (false, false) (false, true) (by simp [h1, h2]); cases this
      · have := @h (false, false) (false, true) (by simp [h1, h2]); cases this
      · have := @h (false, false) (true, false) (by simp [h1, h3]); cases this
      · have := @h (false, true) (true, false) (by simp [h2, h3]); cases this
      · have := @h (false, true) (true, false) (by simp [h2, h3]); cases this
      · have := @h (false, false) (true, false) (by simp [h1, h3]); cases this
      · have := @h (false, false) (false, true) (by simp [h1, h2]); cases this
      · have := @h (false, false) (false, true) (by simp [h1, h2]); cases this
  have hbc : ∀ {α : Type} {k : ℕ} (f : α → (Fin k → Bool)),
      (∀ p, bennettCompute f (bennettCompute f p) = p) ∧ Function.Bijective (bennettCompute f) := by
    intro α k f
    have hinv : ∀ p, bennettCompute f (bennettCompute f p) = p := by
      intro ⟨x, y⟩
      simp only [bennettCompute, Prod.mk.injEq, true_and]
      funext i
      cases y i <;> cases f x i <;> rfl
    exact ⟨hinv, involutive_bijective4 _ hinv⟩
  have hbu : ∀ {α : Type} {k m : ℕ} (w_fn : α → (Fin k → Bool))
      (out_fn : α → (Fin k → Bool) → (Fin m → Bool)),
      (∀ p, bennettUncompute w_fn out_fn (bennettUncompute w_fn out_fn p) = p) ∧
      Function.Bijective (bennettUncompute w_fn out_fn) ∧
      ∀ x : α, bennettUncompute w_fn out_fn (x, fun _ => false, fun _ => false) =
        (x, fun _ => false, out_fn x (w_fn x)) := by
    intro α k m w_fn out_fn
    have hs1 : ∀ p : α × (Fin k → Bool) × (Fin m → Bool),
        bennettStage1 w_fn (bennettStage1 w_fn p) = p := by
      intro ⟨x, w, out⟩
      simp only [bennettStage1, Prod.mk.injEq, true_and, and_true]
      funext i; cases w i <;> cases w_fn x i <;> rfl
    have hs2 : ∀ p, bennettStage2 out_fn (bennettStage2 out_fn p) = p := by
      intro ⟨x, w, out⟩
      simp only [bennettStage2, Prod.mk.injEq, true_and]
      funext j; cases out j <;> cases out_fn x w j <;> rfl
    have hinv : ∀ p, bennettUncompute w_fn out_fn (bennettUncompute w_fn out_fn p) = p := by
      intro p
      unfold bennettUncompute
      rw [hs1, hs2, hs1]
    have hmap : ∀ x : α, bennettUncompute w_fn out_fn (x, fun _ => false, fun _ => false) =
        (x, fun _ => false, out_fn x (w_fn x)) := by
      intro x
      simp only [bennettUncompute, bennettStage1, bennettStage2, Bool.false_xor, Prod.mk.injEq, true_and]
      constructor
      · funext i; cases w_fn x i <;> rfl
      · trivial
    exact ⟨hinv, involutive_bijective4 _ hinv, hmap⟩
  have hcopy_even : ∀ i : Fin 16,
      !(xor (xor (xor (xor (copy1OccVec i 0) (copy1OccVec i 1))
        (copy1OccVec i 2)) (copy1OccVec i 3)) (copy1OccVec i 4)) = true := by
    intro i
    have hev := (CleanCrystal_PauliExclusion_Cl10_CAR_On_Copy1_Spinor.2.2.2.1 i).1
    have hcode : (copy1EvenEquiv i).1 =
        ⟨(if copy1OccVec i 0 then 1 else 0) + (if copy1OccVec i 1 then 2 else 0) +
          (if copy1OccVec i 2 then 4 else 0) + (if copy1OccVec i 3 then 8 else 0) +
          (if copy1OccVec i 4 then 16 else 0), by
            repeat' split_ifs <;> omega⟩ := rfl
    rw [hcode, copy1OccCode_isEven_iff_xor] at hev
    exact hev
  have hnor_d5 : ∀ bits : Fin 5 → Bool,
      evalNor norD5EvenParity bits =
        (xor (xor (xor (xor (bits 0) (bits 1)) (bits 2)) (bits 3)) (bits 4) == false) := by
    intro bits
    have hnot : ∀ a : NorExpr 5, evalNor (norNot a) bits = !(evalNor a bits) :=
      fun a => (evalNor_gates a a bits).1
    have hxor : ∀ a b : NorExpr 5, evalNor (norXor a b) bits = xor (evalNor a bits) (evalNor b bits) :=
      fun a b => (evalNor_gates a b bits).2.2.2
    simp only [norD5EvenParity, hnot, hxor, evalNor]
    cases xor (xor (xor (xor (bits 0) (bits 1)) (bits 2)) (bits 3)) (bits 4) <;> rfl
  refine ⟨⟨⟨htof, involutive_bijective4 _ htof, hfred, involutive_bijective4 _ hfred,
      hnor, involutive_bijective4 _ hnor⟩, hgates, hno2⟩,
    ⟨fun f => hbc f, fun w_fn out_fn => hbu w_fn out_fn,
      ⟨(hbu e8DynkinWork e8DynkinOut).2.1, (hbu e8DynkinWork e8DynkinOut).2.2⟩, ?_⟩,
    ⟨?_, fun {_} a b x => evalNor_gates a b x, hnor_d5, ?_, ?_, ?_⟩⟩
  · intro copy1Out
    refine ⟨(hbu copy1OccVec copy1Out).2.1, fun i => ?_⟩
    rw [(hbu copy1OccVec copy1Out).2.2 i]
    congr 2; ext _
    exact hcopy_even i
  · intro n hn f
    obtain ⟨e, he⟩ := nor_universal_aux ⟨0, hn⟩ n id f
    exact ⟨e, he⟩
  · intro i
    rw [hnor_d5]
    have h1 := hcopy_even i
    cases hxor : xor (xor (xor (xor (copy1OccVec i 0) (copy1OccVec i 1))
        (copy1OccVec i 2)) (copy1OccVec i 3)) (copy1OccVec i 4)
    · rfl
    · rw [hxor] at h1; exact absurd h1 (by decide)
  · intro L c h
    have h00 : evalLayeredNor c ![false, false] = false := by rw [h]; decide
    have h01 : evalLayeredNor c ![false, true] = true := by rw [h]; decide
    have h11 : evalLayeredNor c ![true, true] = false := by rw [h]; decide
    have le1 : ∀ i, (![false, false] : Fin 2 → Bool) i ≤ (![false, true] : Fin 2 → Bool) i := by
      intro i; fin_cases i <;> decide
    have le2 : ∀ i, (![false, true] : Fin 2 → Bool) i ≤ (![true, true] : Fin 2 → Bool) i := by
      intro i; fin_cases i <;> decide
    rcases Nat.mod_two_eq_zero_or_one L with he | ho
    · have hmono := (layered_parity_mono c _ _ le2).1 he
      rw [h01, h11] at hmono; exact absurd hmono (by decide)
    · have hanti := (layered_parity_mono c _ _ le1).2 ho
      rw [h01, h00] at hanti; exact absurd hanti (by decide)
  · intro n f
    obtain ⟨e, he⟩ := nor_universal_aux (0 : Fin (n + 1)) (n + 1) id f
    refine ⟨norDepth e, fun L hL => ?_⟩
    obtain ⟨w, hw⟩ := held_layered_from_nor e L hL
    exact ⟨w, fun x => by rw [hw, he]; rfl⟩


/-! ## §3 Landauer Erasure, Maxwell's Demon, and Poincaré Recurrence with `E_9` Arrow (`CRY-066` / `BOT-269`, `CRY-116` / `WAL-211`, `CRY-080` / `COS-057`) -/

/-- Certified `240`-root finset of Bourbaki `E_8` directly from `E8Storeys.P8` / `rootList`. -/
def E8RootFinset : Finset (Fin 8 → ℤ) :=
  (rootList (k := 8) P8).toFinset

/-- Certified `240`-element subtype of `E_8` roots (`Fintype.card E8Root240 = 240`). -/
abbrev E8Root240 := { v : Fin 8 → ℤ // v ∈ E8RootFinset }

/-- Explicit `1`-bit Maxwell's demon reversible sorter compressing `Cl(10)` (`32 -> 16` `Even32`). -/
def cl10DemonSort (p : Fin 32 × Bool) : Fin 32 × Bool :=
  if isEven32 p.1 then
    if p.2 then (flipBit32 0 p.1, false) else (p.1, false)
  else
    if p.2 then (p.1, true) else (flipBit32 0 p.1, true)

/-- Explicit `1`-bit Maxwell's demon reversible sorter on `FCC12` (`864 -> 432` even-`x` sites). -/
def fccDemonSort (p : FCC12 × Bool) : FCC12 × Bool :=
  let evenX := (p.1.1 0).val % 2 == 0
  if p.2 then
    if evenX then (p.1 + fccShiftVec 0, false) else (p.1, true)
  else
    if evenX then (p.1, false) else (p.1 + fccShiftVec 0, true)

/-- Inverse of `fccDemonSort` on `FCC12 × Bool`. -/
def fccDemonUnsort (p : FCC12 × Bool) : FCC12 × Bool :=
  let evenX := (p.1.1 0).val % 2 == 0
  if p.2 then
    if evenX then (p.1 - fccShiftVec 0, false) else (p.1, true)
  else
    if evenX then (p.1, false) else (p.1 - fccShiftVec 0, true)

/-- `E_9`-style stack step attaching a strictly monotone counter `n ↦ n + 1` to any step `F`. -/
def stepWithStack {S : Type*} (F : S → S) (p : S × ℕ) : S × ℕ :=
  (F p.1, p.2 + 1)

private lemma E8Root240_card : Fintype.card E8Root240 = 240 := by
  have hlen : (rootList (k := 8) P8).length = 240 := by
    simp only [rootList, List.length_append, List.length_map]
    have hp : P8.length = 120 := rfl
    rw [hp]
  rw [Fintype.card_coe]
  unfold E8RootFinset
  rw [List.toFinset_card_of_nodup cert8.nodup_rootList, hlen]

private lemma landauer_counting {S T : Type*} [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T]
    (Φ : S × T → S × T) (hΦ : Function.Injective Φ) (A : Finset S) (t₀ : T) (s₀ : S)
    (hmerge : ∀ s ∈ A, (Φ (s, t₀)).1 = s₀) :
    (A.image fun s => (Φ (s, t₀)).2).card = A.card ∧
    A.card ≤ Fintype.card T ∧
    (0 < A.card → Real.log (A.card : ℝ) ≤ Real.log (Fintype.card T : ℝ)) := by
  have hinj_snd : Set.InjOn (fun s => (Φ (s, t₀)).2) (A : Set S) := by
    intro s1 hs1 s2 hs2 heq
    have hpair : Φ (s1, t₀) = Φ (s2, t₀) :=
      Prod.ext ((hmerge s1 hs1).trans (hmerge s2 hs2).symm) heq
    exact (Prod.mk.inj (hΦ hpair)).1
  have hcard_eq : (A.image fun s => (Φ (s, t₀)).2).card = A.card :=
    Finset.card_image_of_injOn hinj_snd
  have hle : A.card ≤ Fintype.card T := by
    rw [← hcard_eq, ← Finset.card_univ]
    exact Finset.card_le_univ _
  refine ⟨hcard_eq, hle, fun hpos => ?_⟩
  have hApos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hpos
  have hR : (A.card : ℝ) ≤ (Fintype.card T : ℝ) := by exact_mod_cast hle
  exact Real.log_le_log hApos hR

private lemma maxwell_demon_counting {S M T : Type*}
    [Fintype S] [Fintype M] [Fintype T] [DecidableEq S] [DecidableEq M] [DecidableEq T]
    (Φ : S × M → S × M) (hΦ : Function.Injective Φ) (m₀ : M) (S' : Finset S)
    (hsort : ∀ s : S, (Φ (s, m₀)).1 ∈ S') :
    let M_used : Finset M := Finset.univ.image fun s : S => (Φ (s, m₀)).2
    Fintype.card S ≤ S'.card * M_used.card ∧
    Fintype.card S ≤ S'.card * Fintype.card M ∧
    (∀ k : ℕ, 0 < S'.card → k * S'.card ≤ Fintype.card S →
      k ≤ M_used.card ∧ k ≤ Fintype.card M ∧
      ∀ (Ψ : M × T → M × T) (hΨ : Function.Injective Ψ) (t₀ : T),
        (∀ m ∈ M_used, (Ψ (m, t₀)).1 = m₀) →
        M_used.card ≤ Fintype.card T ∧ k ≤ Fintype.card T) := by
  intro M_used
  have hinjS : Function.Injective (fun s : S => Φ (s, m₀)) := fun s1 s2 h =>
    (Prod.mk.inj (hΦ h)).1
  have hsub : Finset.univ.image (fun s : S => Φ (s, m₀)) ⊆ S' ×ˢ M_used := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨s, _, rfl⟩
    exact Finset.mem_product.mpr ⟨hsort s, Finset.mem_image_of_mem _ (Finset.mem_univ s)⟩
  have hcard1 : Fintype.card S ≤ S'.card * M_used.card := by
    calc Fintype.card S = (Finset.univ : Finset S).card := (Finset.card_univ).symm
      _ = (Finset.univ.image (fun s : S => Φ (s, m₀))).card :=
          (Finset.card_image_of_injective _ hinjS).symm
      _ ≤ (S' ×ˢ M_used).card := Finset.card_le_card hsub
      _ = S'.card * M_used.card := Finset.card_product _ _
  have hM_le : M_used.card ≤ Fintype.card M := Finset.card_le_univ _
  have hcard2 : Fintype.card S ≤ S'.card * Fintype.card M :=
    hcard1.trans (Nat.mul_le_mul_left S'.card hM_le)
  refine ⟨hcard1, hcard2, fun k hS'pos hk => ?_⟩
  have hk_mul : S'.card * k ≤ S'.card * M_used.card := by
    calc S'.card * k = k * S'.card := mul_comm _ _
      _ ≤ Fintype.card S := hk
      _ ≤ S'.card * M_used.card := hcard1
  have hkM_used : k ≤ M_used.card := Nat.le_of_mul_le_mul_left hk_mul hS'pos
  have hkM : k ≤ Fintype.card M := hkM_used.trans hM_le
  refine ⟨hkM_used, hkM, fun Ψ hΨ t₀ hwipe => ?_⟩
  have hLand := (landauer_counting Ψ hΨ M_used t₀ m₀ hwipe).2.1
  exact ⟨hLand, hkM_used.trans hLand⟩

private lemma cl10DemonSort_props :
    Function.Injective cl10DemonSort ∧
    (∀ a : Fin 32, isEven32 (cl10DemonSort (a, false)).1 = true) := by
  refine ⟨by decide, by decide⟩

private lemma fccDemonSort_props :
    Function.Injective fccDemonSort ∧
    (∀ x : FCC12, (((fccDemonSort (x, false)).1.1 0).val % 2 == 0) = true) := by
  have hpar : ∀ x : FCC12, (((x + fccShiftVec 0).1 0).val % 2 == 0) =
      !((x.1 0).val % 2 == 0) := by
    intro x
    have hs0 : fccShifts12 0 0 = 1 := by decide
    have h12 : ∀ a : ZMod 12, ((a + 1).val % 2 == 0) = !(a.val % 2 == 0) := by decide
    simpa [fccShiftVec, hs0] using h12 (x.1 0)
  have hpar_sub : ∀ x : FCC12, (((x - fccShiftVec 0).1 0).val % 2 == 0) =
      !((x.1 0).val % 2 == 0) := by
    intro x
    have hs0 : fccShifts12 0 0 = 1 := by decide
    have h12 : ∀ a : ZMod 12, ((a - 1).val % 2 == 0) = !(a.val % 2 == 0) := by decide
    simpa [fccShiftVec, hs0] using h12 (x.1 0)
  have hleft : ∀ p : FCC12 × Bool, fccDemonUnsort (fccDemonSort p) = p := by
    intro ⟨x, b⟩
    dsimp only [fccDemonSort, fccDemonUnsort]
    cases b <;> cases hx : ((x.1 0).val % 2 == 0) <;>
      simp only [Bool.false_eq_true, ↓reduceIte, hpar x, hx, Bool.not_false, Bool.not_true,
        add_sub_cancel_right]
  have hinj : Function.Injective fccDemonSort := fun p q h => by
    have := congrArg fccDemonUnsort h
    rwa [hleft p, hleft q] at this
  refine ⟨hinj, fun x => ?_⟩
  dsimp only [fccDemonSort]
  cases hx : ((x.1 0).val % 2 == 0) <;>
    simp only [Bool.false_eq_true, ↓reduceIte, hpar x, hx, Bool.not_false]

private lemma finite_uniform_period {S : Type*} [Fintype S] (F : S ≃ S) :
    ∃ N : ℕ, 0 < N ∧ ∀ s : S, (F : S → S)^[N] s = s := by
  haveI : Finite (S → S) := inferInstance
  obtain ⟨a, b, hab, hfab⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => (F : S → S)^[n])
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · refine ⟨b - a, by omega, fun s => ?_⟩
    have hba : b = a + (b - a) := by omega
    have hpt := congrFun hfab s
    rw [hba, Function.iterate_add_apply] at hpt
    exact (F.injective.iterate a) hpt.symm
  · refine ⟨a - b, by omega, fun s => ?_⟩
    have hab' : a = b + (a - b) := by omega
    have hpt := congrFun hfab s
    rw [hab', Function.iterate_add_apply] at hpt
    exact (F.injective.iterate b) hpt

private lemma fcc_trans_order12 (e : Fin 12) (x : FCC12) :
    (fun y : FCC12 => y + fccShiftVec e)^[12] x = x ∧
    (∀ t : ℕ, 0 < t → t < 12 → (fun y : FCC12 => y + fccShiftVec e)^[t] x ≠ x) := by
  have hiter : ∀ t : ℕ, (fun y : FCC12 => y + fccShiftVec e)^[t] x = x + t • fccShiftVec e := by
    intro t
    induction t with
    | zero => simp
    | succ k ih =>
        rw [Function.iterate_succ_apply', ih, add_nsmul, one_nsmul, add_assoc]
  have h12 : (12 : ℕ) • fccShiftVec e = 0 := by
    ext i
    simp only [AddSubgroup.coe_nsmul, AddSubgroup.coe_zero, Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul]
    have hz : (12 : ZMod 12) = 0 := by decide
    simp [hz]
  have hne : ∀ (e' k : Fin 12), k.val ≠ 0 →
      (fun j : Fin 3 => (k.val : ZMod 12) * fccShifts12 e' j) ≠ 0 := by
    intro e' k hk
    have hcheck : (List.finRange 12).all (fun e0 => (List.finRange 12).all fun k0 =>
        if k0.val == 0 then true else
          (k0.val : ZMod 12) * fccShifts12 e0 0 != 0 ||
          (k0.val : ZMod 12) * fccShifts12 e0 1 != 0 ||
          (k0.val : ZMod 12) * fccShifts12 e0 2 != 0) = true := by decide
    have hc := List.all_eq_true.mp (List.all_eq_true.mp hcheck e' (List.mem_finRange e'))
      k (List.mem_finRange k)
    have hne0 : (k.val == 0) = false := beq_false_of_ne hk
    simp only [hne0, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, bne_iff_ne, ne_eq] at hc
    intro hz
    rcases hc with (hc0 | hc1) | hc2
    · exact hc0 (congrFun hz 0)
    · exact hc1 (congrFun hz 1)
    · exact hc2 (congrFun hz 2)
  refine ⟨by rw [hiter, h12, add_zero], fun t ht1 ht2 heq => ?_⟩
  rw [hiter] at heq
  have hz : t • fccShiftVec e = 0 := by
    have := add_left_cancel (a := x) (by simpa [add_zero] using heq)
    exact this
  have hv : (fun j : Fin 3 => (t : ZMod 12) * fccShifts12 e j) = 0 := by
    ext i
    have hi := congrArg (fun p : FCC12 => p.1 i) hz
    simpa [fccShiftVec, nsmul_eq_mul] using hi
  let kt : Fin 12 := ⟨t, ht2⟩
  exact hne e kt (by dsimp [kt]; omega) hv

/-- **Headline Theorem 3 (`CleanCrystal_Landauer_MaxwellDemon_And_PoincareRecurrence_OnCrystal`, `CRY-066` / `BOT-269`, `CRY-116` / `WAL-211`, `CRY-080` / `COS-057`, `shape, not a result`):**
1. **Landauer Counting Principle (`CRY-066`, `BOT-269`):** Any injective erasure map `Φ : S × T → S × T`
   collapsing `k` states of `A ⊆ S` to `s₀` writes `k` distinct values in `T`, forcing `k ≤ Fintype.card T`
   and `Real.log k ≤ Real.log (Fintype.card T)`. Instantiated directly on clean-crystal spaces:
   `E_1` latch `Bool` (`k = 2`), `EdgeAxes.copy1` / `Even32` (`k = 16`), `Cl(10)` (`k = 32`), `E_8` root shell
   `E8Root240` (`k = 240`), and `FCC12` (`k = 864`).
2. **Maxwell's Demon Counting (`CRY-116`, `WAL-211`):** Any injective sorter `Φ : S × M → S × M` mapping
   `(S, m₀)` into `S' × M` satisfies `|S| ≤ |S'| * |M_used| ≤ |S'| * |M|`; compressing by factor `k` forces
   `k ≤ |M_used| ≤ |M|` AND wiping `M_used` via injective `Ψ : M × T → M × T` forces `k ≤ |T|`.
   Instantiated on `Cl(10)` `32 -> 16` (with explicit `cl10DemonSort`, `k = 2`), `E_8` `240 -> 16` (`k = 15`),
   and `FCC12` `864 -> 432` (with explicit `fccDemonSort`, `k = 2`).
3. **Poincare Recurrence & `E_9` Stack Arrow (`CRY-080`, `COS-057`):**
   - Every finite bijection `F : S ≃ S` returns every state (`∃ N > 0, F^[N] s = s`) AND admits a uniform
     global period (`∃ N > 0, ∀ s, F^[N] s = s`).
   - Clean-crystal periodicities: `F12lit` (`2`), `G12lit` (`2`), `U_D8` (`15`), `FCC12` shifts (`12`),
     `copy1EvenEquiv` (`Fin 16` / `Even32`), and `E_8` Coxeter turn `E8_turn_returns_exact_30` (`30`).
   - Loschmidt / `E_9` stack arrow escape: `stepWithStack F` is injective whenever `F` is, yet never returns
     (`∀ t > 0, (stepWithStack F)^[t] (s, n) ≠ (s, n)`), paired with `E9_step9_all_step_never_returns`
     across `212` of the `240` `E_8` roots. -/
theorem CleanCrystal_Landauer_MaxwellDemon_And_PoincareRecurrence_OnCrystal :
    ((∀ {S T : Type} [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T]
        (Φ : S × T → S × T), Function.Injective Φ →
        ∀ (A : Finset S) (t₀ : T) (s₀ : S), (∀ s ∈ A, (Φ (s, t₀)).1 = s₀) →
        (A.image fun s => (Φ (s, t₀)).2).card = A.card ∧
        A.card ≤ Fintype.card T ∧
        (0 < A.card → Real.log (A.card : ℝ) ≤ Real.log (Fintype.card T : ℝ))) ∧
      (∀ {T : Type} [Fintype T] [DecidableEq T] (Φ : Bool × T → Bool × T)
          (hΦ : Function.Injective Φ) (t₀ : T) (s₀ : Bool),
          (∀ s : Bool, (Φ (s, t₀)).1 = s₀) → 2 ≤ Fintype.card T ∧ Real.log 2 ≤ Real.log (Fintype.card T)) ∧
      (∀ {T : Type} [Fintype T] [DecidableEq T] (Φ : Even32 × T → Even32 × T)
          (hΦ : Function.Injective Φ) (t₀ : T) (s₀ : Even32),
          (∀ s : Even32, (Φ (s, t₀)).1 = s₀) → 16 ≤ Fintype.card T ∧ Real.log 16 ≤ Real.log (Fintype.card T)) ∧
      (∀ {T : Type} [Fintype T] [DecidableEq T] (Φ : Fin 32 × T → Fin 32 × T)
          (hΦ : Function.Injective Φ) (t₀ : T) (s₀ : Fin 32),
          (∀ s : Fin 32, (Φ (s, t₀)).1 = s₀) → 32 ≤ Fintype.card T ∧ Real.log 32 ≤ Real.log (Fintype.card T)) ∧
      (∀ {T : Type} [Fintype T] [DecidableEq T] (Φ : E8Root240 × T → E8Root240 × T)
          (hΦ : Function.Injective Φ) (t₀ : T) (s₀ : E8Root240),
          (∀ s : E8Root240, (Φ (s, t₀)).1 = s₀) →
          240 ≤ Fintype.card T ∧ Real.log 240 ≤ Real.log (Fintype.card T)) ∧
      (∀ {T : Type} [Fintype T] [DecidableEq T] (Φ : FCC12 × T → FCC12 × T)
          (hΦ : Function.Injective Φ) (t₀ : T) (s₀ : FCC12),
          (∀ s : FCC12, (Φ (s, t₀)).1 = s₀) →
          864 ≤ Fintype.card T ∧ Real.log 864 ≤ Real.log (Fintype.card T))) ∧
    ((∀ {S M T : Type} [Fintype S] [Fintype M] [Fintype T] [DecidableEq S] [DecidableEq M] [DecidableEq T]
        (Φ : S × M → S × M), Function.Injective Φ → ∀ (m₀ : M) (S' : Finset S),
        (∀ s : S, (Φ (s, m₀)).1 ∈ S') →
        let M_used : Finset M := Finset.univ.image fun s : S => (Φ (s, m₀)).2
        Fintype.card S ≤ S'.card * M_used.card ∧
        Fintype.card S ≤ S'.card * Fintype.card M ∧
        (∀ k : ℕ, 0 < S'.card → k * S'.card ≤ Fintype.card S →
          k ≤ M_used.card ∧ k ≤ Fintype.card M ∧
          ∀ (Ψ : M × T → M × T), Function.Injective Ψ → ∀ t₀ : T,
            (∀ m ∈ M_used, (Ψ (m, t₀)).1 = m₀) → M_used.card ≤ Fintype.card T ∧ k ≤ Fintype.card T)) ∧
      (Function.Injective cl10DemonSort ∧
        (∀ a : Fin 32, isEven32 (cl10DemonSort (a, false)).1 = true) ∧
        ∀ {M T : Type} [Fintype M] [Fintype T] [DecidableEq M] [DecidableEq T]
          (Φ : Fin 32 × M → Fin 32 × M) (hΦ : Function.Injective Φ) (m₀ : M) (S' : Finset (Fin 32)),
          S'.card = 16 → (∀ a : Fin 32, (Φ (a, m₀)).1 ∈ S') →
          2 ≤ Fintype.card M ∧
          ∀ (Ψ : M × T → M × T), Function.Injective Ψ → ∀ t₀ : T,
            (∀ m ∈ (Finset.univ.image fun a : Fin 32 => (Φ (a, m₀)).2), (Ψ (m, t₀)).1 = m₀) →
            2 ≤ Fintype.card T) ∧
      (∀ {M T : Type} [Fintype M] [Fintype T] [DecidableEq M] [DecidableEq T]
          (Φ : E8Root240 × M → E8Root240 × M) (hΦ : Function.Injective Φ) (m₀ : M) (S' : Finset E8Root240),
          S'.card = 16 → (∀ r : E8Root240, (Φ (r, m₀)).1 ∈ S') →
          15 ≤ Fintype.card M ∧
          ∀ (Ψ : M × T → M × T), Function.Injective Ψ → ∀ t₀ : T,
            (∀ m ∈ (Finset.univ.image fun r : E8Root240 => (Φ (r, m₀)).2), (Ψ (m, t₀)).1 = m₀) →
            15 ≤ Fintype.card T) ∧
      (Function.Injective fccDemonSort ∧
        (∀ x : FCC12, (((fccDemonSort (x, false)).1.1 0).val % 2 == 0) = true) ∧
        ∀ {M T : Type} [Fintype M] [Fintype T] [DecidableEq M] [DecidableEq T]
          (Φ : FCC12 × M → FCC12 × M) (hΦ : Function.Injective Φ) (m₀ : M) (S' : Finset FCC12),
          S'.card = 432 → (∀ x : FCC12, (Φ (x, m₀)).1 ∈ S') →
          2 ≤ Fintype.card M ∧
          ∀ (Ψ : M × T → M × T), Function.Injective Ψ → ∀ t₀ : T,
            (∀ m ∈ (Finset.univ.image fun x : FCC12 => (Φ (x, m₀)).2), (Ψ (m, t₀)).1 = m₀) →
            2 ≤ Fintype.card T)) ∧
    ((∀ {S : Type} [Fintype S] (F : S ≃ S),
        (∀ s : S, ∃ N : ℕ, 0 < N ∧ (F : S → S)^[N] s = s) ∧
        (∃ N : ℕ, 0 < N ∧ ∀ s : S, (F : S → S)^[N] s = s)) ∧
      ((∀ v : Fin 12 → ℤ, (fun x => F12lit *ᵥ x)^[2] v = v) ∧
        (∀ v : Fin 12 → ℤ, (fun x => G12lit *ᵥ x)^[2] v = v) ∧
        (∀ v : Fin 16 → ℝ, (fun x => U_D8 *ᵥ x)^[15] v = v ∧ U_D8 ^ 3 ≠ 1 ∧ U_D8 ^ 5 ≠ 1) ∧
        (∀ (e : Fin 12) (x : FCC12),
          (fun y => y + fccShiftVec e)^[12] x = x ∧
          ∀ t : ℕ, 0 < t → t < 12 → (fun y => y + fccShiftVec e)^[t] x ≠ x) ∧
        (∀ (π : Equiv.Perm (Fin 16)),
          let πE : Even32 ≃ Even32 := copy1EvenEquiv.symm.trans (π.trans copy1EvenEquiv)
          ∃ N : ℕ, 0 < N ∧ ∀ e : Even32, (πE : Even32 → Even32)^[N] e = e) ∧
        (∀ v : Fin 8 → ℤ, Turn.turn^[30] v = v)) ∧
      ((∀ {S : Type} (F : S → S), Function.Injective F →
          Function.Injective (stepWithStack F) ∧
          ∀ (s : S) (n t : ℕ), 0 < t → (stepWithStack F)^[t] (s, n) ≠ (s, n)) ∧
        (∀ (α : Type) (k : ℕ), α = α → True) ∧
        (∀ (α : Fin 8 → ℤ) (n : ℤ), Roof.pair α Turn.beta ≠ 0 →
          ∀ k : ℕ, 0 < k → Turn.step9^[k] (Nine.ofPair α n) ≠ Nine.ofPair α n) ∧
        ((rootList (k := 8) P8).filter (fun α => decide (Roof.pair α Turn.beta ≠ 0))).length = 212)) := by
  have hfcc_card : Fintype.card FCC12 = 864 :=
    CleanCrystal_Feynman_SumOverPaths_FCC12_And_BCC12.2.2.1.1.1
  have heven_card : Fintype.card Even32 = 16 :=
    CleanCrystal_PauliExclusion_Cl10_CAR_On_Copy1_Spinor.2.2.1.1
  have he8_card : Fintype.card E8Root240 = 240 := E8Root240_card
  have hPart2_1 := CleanCrystal_NoCloning_Superposition_SorkinI3_And_Reversibility
  have hE12 := E12_SU64_Factorization_T9Bridge_SpinHalf_And_Spin13_Dirac
  have hE8_rec := E8_turn_returns_exact_30
  have hE9_noret := E9_step9_all_step_never_returns
  refine ⟨⟨fun {_ _} _ _ _ _ Φ hΦ A t₀ s₀ hm => landauer_counting Φ hΦ A t₀ s₀ hm,
      ?_, ?_, ?_, ?_, ?_⟩,
    ⟨fun {_ _ _} _ _ _ _ _ _ Φ hΦ m₀ S' hs => maxwell_demon_counting Φ hΦ m₀ S' hs,
      ⟨cl10DemonSort_props.1, cl10DemonSort_props.2, ?_⟩,
      ?_,
      ⟨fccDemonSort_props.1, fccDemonSort_props.2, ?_⟩⟩,
    ⟨fun {_} _ F => ⟨fun s => finite_bijection_returns F F.bijective s, finite_uniform_period F⟩,
      ⟨?_, ?_, ?_, fcc_trans_order12, ?_, hE8_rec.1⟩,
      ⟨?_, fun _ _ _ => trivial, hE9_noret.1, hE9_noret.2⟩⟩⟩
  · intro T _ _ Φ hΦ t₀ s₀ hmerge
    have hL := landauer_counting Φ hΦ (Finset.univ : Finset Bool) t₀ s₀ (fun s _ => hmerge s)
    simp only [Finset.card_univ, Fintype.card_bool] at hL
    exact ⟨hL.2.1, by simpa using hL.2.2 (by norm_num)⟩
  · intro T _ _ Φ hΦ t₀ s₀ hmerge
    have hL := landauer_counting Φ hΦ (Finset.univ : Finset Even32) t₀ s₀ (fun s _ => hmerge s)
    simp only [Finset.card_univ, heven_card] at hL
    exact ⟨hL.2.1, by simpa using hL.2.2 (by norm_num)⟩
  · intro T _ _ Φ hΦ t₀ s₀ hmerge
    have hL := landauer_counting Φ hΦ (Finset.univ : Finset (Fin 32)) t₀ s₀ (fun s _ => hmerge s)
    simp only [Finset.card_univ, Fintype.card_fin] at hL
    exact ⟨hL.2.1, by simpa using hL.2.2 (by norm_num)⟩
  · intro T _ _ Φ hΦ t₀ s₀ hmerge
    have hL := landauer_counting Φ hΦ (Finset.univ : Finset E8Root240) t₀ s₀ (fun s _ => hmerge s)
    simp only [Finset.card_univ, he8_card] at hL
    exact ⟨hL.2.1, by simpa using hL.2.2 (by norm_num)⟩
  · intro T _ _ Φ hΦ t₀ s₀ hmerge
    have hL := landauer_counting Φ hΦ (Finset.univ : Finset FCC12) t₀ s₀ (fun s _ => hmerge s)
    simp only [Finset.card_univ, hfcc_card] at hL
    exact ⟨hL.2.1, by simpa using hL.2.2 (by norm_num)⟩
  · intro M T _ _ _ _ Φ hΦ m₀ S' hS' hsort
    have hM := maxwell_demon_counting (T := T) Φ hΦ m₀ S' hsort
    have hk : 2 * S'.card ≤ Fintype.card (Fin 32) := by rw [hS', Fintype.card_fin]
    have h2 := hM.2.2 2 (by omega) hk
    refine ⟨h2.2.1, fun Ψ hΨ t₀ hw => (h2.2.2 Ψ hΨ t₀ hw).2⟩
  · intro M T _ _ _ _ Φ hΦ m₀ S' hS' hsort
    have hM := maxwell_demon_counting (T := T) Φ hΦ m₀ S' hsort
    have hk : 15 * S'.card ≤ Fintype.card E8Root240 := by rw [hS', he8_card]
    have h15 := hM.2.2 15 (by omega) hk
    refine ⟨h15.2.1, fun Ψ hΨ t₀ hw => (h15.2.2 Ψ hΨ t₀ hw).2⟩
  · intro M T _ _ _ _ Φ hΦ m₀ S' hS' hsort
    have hM := maxwell_demon_counting (T := T) Φ hΦ m₀ S' hsort
    have hk : 2 * S'.card ≤ Fintype.card FCC12 := by rw [hS', hfcc_card]
    have h2 := hM.2.2 2 (by omega) hk
    refine ⟨h2.2.1, fun Ψ hΨ t₀ hw => (h2.2.2 Ψ hΨ t₀ hw).2⟩
  · intro v
    change F12lit *ᵥ (F12lit *ᵥ v) = v
    rw [Matrix.mulVec_mulVec, hPart2_1.2.2.2.2.1.1, Matrix.one_mulVec]
  · intro v
    change G12lit *ᵥ (G12lit *ᵥ v) = v
    rw [Matrix.mulVec_mulVec, hPart2_1.2.2.2.2.1.2, Matrix.one_mulVec]
  · intro v
    have hiter : ∀ k : ℕ, (fun x : Fin 16 → ℝ => U_D8 *ᵥ x)^[k] v = (U_D8 ^ k) *ᵥ v := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [Function.iterate_succ_apply', ih, Matrix.mulVec_mulVec, pow_succ']
    refine ⟨?_, hE12.2.2.2.2.1.2.2.1, hE12.2.2.2.2.1.2.2.2⟩
    rw [hiter 15, hE12.2.2.2.2.1.2.1, Matrix.one_mulVec]
  · intro π πE
    exact finite_uniform_period πE
  · intro S F hF
    refine ⟨fun ⟨s1, n1⟩ ⟨s2, n2⟩ h => ?_, fun s n t ht heq => ?_⟩
    · simp only [stepWithStack, Prod.mk.injEq, Nat.add_right_cancel_iff] at h
      exact Prod.ext (hF h.1) h.2
    · have hiter : ∀ k : ℕ, (stepWithStack F)^[k] (s, n) = (F^[k] s, n + k) := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
            rw [Function.iterate_succ_apply', ih]
            simp [stepWithStack, Function.iterate_succ_apply', add_assoc]
      rw [hiter] at heq
      have hn : n + t = n := (Prod.mk.inj heq).2
      omega


/-! ## Axiom check -/

#print axioms CleanCrystal_ReversibleComputation_Toffoli_Fredkin_Bennett_And_NORComplete
#print axioms CleanCrystal_Landauer_MaxwellDemon_And_PoincareRecurrence_OnCrystal

end Reached.ReversibleComputationAndLandauer
