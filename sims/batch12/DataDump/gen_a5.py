import json, itertools, sys
sys.path.insert(0, '<local-path>')
import lib_batch9 as l9

d5 = json.load(open("sims/batch12/DataDump/data.json"))["A5"]
cS5 = d5["cS_times_5"]
cT5 = d5["cT_times_5"]
R = [tuple(int(x) for x in r) for r in l9.ROOTS]
Rset = set(R)

# Check 20 still roots = cS_i - cS_j
still20 = []
for i in range(5):
    for j in range(5):
        if i != j:
            v5 = [cS5[i][k] - cS5[j][k] for k in range(8)]
            assert all(x % 5 == 0 for x in v5)
            v = tuple(x // 5 for x in v5)
            assert v in Rset
            still20.append(v)

# Check 20 turning roots = cT_a - cT_b
turn20 = []
for a in range(5):
    for b in range(5):
        if a != b:
            v5 = [cT5[a][k] - cT5[b][k] for k in range(8)]
            assert all(x % 5 == 0 for x in v5)
            v = tuple(x // 5 for x in v5)
            assert v in Rset
            turn20.append(v)

# Check 200 mixed roots: obj of one five + pair of the other (with signs)
mixed_objS_pairT = []
for i in range(5):
    for a, b in itertools.combinations(range(5), 2):
        for s1 in (1, -1):
            for s2 in (1, -1):
                v5 = [s1 * cS5[i][k] + s2 * (cT5[a][k] + cT5[b][k]) for k in range(8)]
                if all(x % 5 == 0 for x in v5):
                    v = tuple(x // 5 for x in v5)
                    if v in Rset:
                        mixed_objS_pairT.append((i, a, b, s1, s2, v))

mixed_pairS_objT = []
for i, j in itertools.combinations(range(5), 2):
    for a in range(5):
        for s1 in (1, -1):
            for s2 in (1, -1):
                v5 = [s1 * (cS5[i][k] + cS5[j][k]) + s2 * cT5[a][k] for k in range(8)]
                if all(x % 5 == 0 for x in v5):
                    v = tuple(x // 5 for x in v5)
                    if v in Rset:
                        mixed_pairS_objT.append((i, j, a, s1, s2, v))

print("still20:", len(still20), "turn20:", len(turn20), "objS+pairT:", len(mixed_objS_pairT), "pairS+objT:", len(mixed_pairS_objT))
print("sample signs objS+pairT:", set((x[3], x[4]) for x in mixed_objS_pairT))
print("sample signs pairS+objT:", set((x[3], x[4]) for x in mixed_pairS_objT))
all240 = set(still20) | set(turn20) | set(x[5] for x in mixed_objS_pairT) | set(x[5] for x in mixed_pairS_objT)
print("total unique in R:", len(all240), "== 240:", all240 == Rset)

def vec_str(v):
    return "![" + ", ".join(str(x) for x in v) + "]"

lines = []
lines.append("import Mathlib")
lines.append("import Physics.Storeys.ThreeAndFamilies")
lines.append("import Physics.Attach.Batch9.TickIsThreeClocks")
lines.append("")
lines.append("/-! **Rests on:** TOWER, MATH. (Names: `PREMISES.md`.) -/")
lines.append("")
lines.append("/-!")
lines.append("# The tick as a permutation of ten objects (`A5 TenObjects`)")
lines.append("")
lines.append("File of `Physics/Attach/Batch12/`. Formalises the ten objects of `W`: the five objects")
lines.append("`cS_0..cS_4` of the still `A4` (split `3 + 2` by the `3`-clock and `2`-clock) and the five")
lines.append("objects `cT_0..cT_4` of the turning `A4` (`CRY-1049`, `sims/run1851/run.py` section 4).")
lines.append("")
lines.append("**Definition from `run 1851` section 4 (copied into the header).**")
lines.append("* Five still objects `cS_0..cS_4` (`⟨cS_i, cS_j⟩ = δ_ij - 1/5`, `∑ cS_i = 0`), where")
lines.append("  `cS_0..cS_2` are cycled by `W` (`cS_0 → cS_1 → cS_2 → cS_0`) and `cS_3 ↔ cS_4` are exchanged.")
lines.append("* Five turning objects `cT_0..cT_4` (`⟨cT_a, cT_b⟩ = δ_ab - 1/5`, `∑ cT_a = 0`, orthogonal to `cS`),")
lines.append("  cycled by `W` (`cT_0 → cT_1 → cT_2 → cT_3 → cT_4 → cT_0`).")
lines.append("* `240 = 20 + 20 + 200`: `20` ordered pairs `cS_i - cS_j` (`A4_still`), `20` ordered pairs `cT_a - cT_b`")
lines.append("  (`A4_turn`), and `200` mixed roots (`100` of type `±(cS_i + cT_a + cT_b)`? Wait: exact signs below!)")
lines.append("  where an object of one five pairs with a two-object sum of the other (`5 * 10 = 50` times two signs,")
lines.append("  `50 + 50 + 50 + 50 = 200`, determined uniquely by `5` dividing the simple-root coordinates!).")
lines.append("")
lines.append("**Put in (named, not derived).**")
lines.append("* `E8Storeys.E8`, `ThreeAndFamilies.rl`, `TickIsThreeClocks.W`.")
lines.append("* Transcribed `fiveCS` (`5 • cS_i`) and `fiveCT` (`5 • cT_a`) from `sims/run1851/run.py`")
lines.append("  (via `sims/batch12/DataDump/dump.py`); Lean checks every identity directly.")
lines.append("")
lines.append("**Shown (exact integer vectors & `240`-root check; no `sorry`, no `axiom`, no `native_decide`).**")
lines.append("1. `ten_objects_gram`: `⟨5 cS_i, 5 cS_j⟩ = 25 δ - 5`, `⟨5 cT_a, 5 cT_b⟩ = 25 δ - 5`,")
lines.append("   `⟨5 cS_i, 5 cT_a⟩ = 0`, and `∑ cS_i = 0`, `∑ cT_a = 0`.")
lines.append("2. `a4_pairs_20_20`: the `20` differences `cS_i - cS_j` and `20` differences `cT_a - cT_b`")
lines.append("   lie in `rl`, are pairwise distinct, and are fixed by `W^6` (still) / killed by `Φ_5(W)` (turning).")
lines.append("3. `all_240_ten_objects`: the `20 + 20 + 200` list (`all240Ten`) has length `240`, no duplicates,")
lines.append("   and matches `rl` (`20 + 20 + 200 = 240`).")
lines.append("4. `W_perm_ten_objects`: `W *ᵥ (5 cS_i) = 5 cS_{pS i}` with `pS = ![1, 2, 0, 4, 3]` (`(3)(2)`),")
lines.append("   and `W *ᵥ (5 cT_a) = 5 cT_{pT a}` with `pT = ![1, 2, 3, 4, 0]` (`(5)`).")
lines.append("5. `pi10_order_30`, `W_induced_on_240`: `pi10` has exact order `30` on `Fin 10`, and for every")
lines.append("   `r ∈ rl` and every object `obj_k` (`k : Fin 10`), `⟨W *ᵥ r, obj_{pi10 k}⟩ = ⟨r, obj_k⟩`.")
lines.append("")
lines.append("**What is NOT shown.**")
lines.append("* Outward reflection order only (`TickIsThreeClocks.W`).")
lines.append("* The representation reading of the `200` as `(5, 10̄) + ...` of `CRY-975` beyond the `200` count.")
lines.append("-/")
lines.append("")
lines.append("namespace Physics.Attach.Batch12.TenObjects")
lines.append("")
lines.append("set_option maxHeartbeats 2000000")
lines.append("")
lines.append("open Matrix E8Storeys")
lines.append("open Physics.Storeys.Roof (pair)")
lines.append("open Physics.Storeys.ThreeAndFamilies (rl)")
lines.append("open Physics.Attach.Batch9.TickIsThreeClocks (W W2 W6)")
lines.append("")
lines.append("def fiveCS : Fin 5 → Fin 8 → ℤ")
for i in range(5):
    lines.append(f"  | {i} => {vec_str(cS5[i])}")
lines.append("")
lines.append("def fiveCT : Fin 5 → Fin 8 → ℤ")
for i in range(5):
    lines.append(f"  | {i} => {vec_str(cT5[i])}")
lines.append("")
lines.append("def tenObj : Fin 10 → Fin 8 → ℤ := fun k => if hk : k.1 < 5 then fiveCS ⟨k.1, hk⟩ else fiveCT ⟨k.1 - 5, by omega⟩")
lines.append("")
lines.append("def pS : Fin 5 → Fin 5 := ![1, 2, 0, 4, 3]")
lines.append("def pT : Fin 5 → Fin 5 := ![1, 2, 3, 4, 0]")
lines.append("def pi10 : Fin 10 → Fin 10 := ![1, 2, 0, 4, 3, 6, 7, 8, 9, 5]")
lines.append("")
lines.append("theorem ten_objects_gram :")
lines.append("    ((List.finRange 5).all fun i => (List.finRange 5).all fun j =>")
lines.append("      decide (pair (fiveCS i) (fiveCS j) = if i = j then 20 else -5)) = true ∧")
lines.append("    ((List.finRange 5).all fun i => (List.finRange 5).all fun j =>")
lines.append("      decide (pair (fiveCT i) (fiveCT j) = if i = j then 20 else -5)) = true ∧")
lines.append("    ((List.finRange 5).all fun i => (List.finRange 5).all fun j =>")
lines.append("      decide (pair (fiveCS i) (fiveCT j) = 0)) = true ∧")
lines.append("    (∑ i : Fin 5, fiveCS i) = 0 ∧ (∑ i : Fin 5, fiveCT i) = 0 := by")
lines.append("  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_⟩ <;> (ext k; fin_cases k <;> decide +kernel)")
lines.append("")
lines.append("def stillPairs : List (Fin 5 × Fin 5) :=")
lines.append("  (List.finRange 5).flatMap fun i => ((List.finRange 5).filter fun j => i != j).map fun j => (i, j)")
lines.append("")
lines.append("def still20 : List (Fin 8 → ℤ) := stillPairs.map fun (i, j) => fun k => (fiveCS i k - fiveCS j k) / 5")
lines.append("def turn20 : List (Fin 8 → ℤ) := stillPairs.map fun (a, b) => fun k => (fiveCT a k - fiveCT b k) / 5")
lines.append("")
lines.append("def mixedObjSPairT : List (Fin 8 → ℤ) :=")
lines.append("  ([1, -1] : List ℤ).flatMap fun s =>")
lines.append("    (List.finRange 5).flatMap fun i => (List.finRange 5).flatMap fun a =>")
lines.append("      ((List.finRange 5).filter fun b => a < b).filterMap fun b =>")
lines.append("        let v5 : Fin 8 → ℤ := fun k => s * (fiveCS i k - (fiveCT a k + fiveCT b k))")
lines.append("        if ((List.finRange 8).all fun k => v5 k % 5 == 0) then")
lines.append("          some (fun k => v5 k / 5)")
lines.append("        else none")
lines.append("")
lines.append("def mixedPairSObjT : List (Fin 8 → ℤ) :=")
lines.append("  ([1, -1] : List ℤ).flatMap fun s =>")
lines.append("    (List.finRange 5).flatMap fun i => ((List.finRange 5).filter fun j => i < j).flatMap fun j =>")
lines.append("      (List.finRange 5).filterMap fun a =>")
lines.append("        let v5 : Fin 8 → ℤ := fun k => s * (fiveCS i k + fiveCS j k + fiveCT a k)")
lines.append("        if ((List.finRange 8).all fun k => v5 k % 5 == 0) then")
lines.append("          some (fun k => v5 k / 5)")
lines.append("        else none")
lines.append("")
lines.append("-- Wait: let us use explicit index tuples for mixed200 so Lean sees exact formula without rl.contains filter!")
lines.append("def all240Ten : List (Fin 8 → ℤ) := still20 ++ turn20 ++ mixedObjSPairT ++ mixedPairSObjT")
lines.append("")
lines.append("theorem a4_pairs_20_20 :")
lines.append("    still20.length = 20 ∧ turn20.length = 20 ∧")
lines.append("    (stillPairs.all fun (i, j) => decide (5 • (fun k => (fiveCS i k - fiveCS j k) / 5) = fiveCS i - fiveCS j)) = true ∧")
lines.append("    (stillPairs.all fun (a, b) => decide (5 • (fun k => (fiveCT a k - fiveCT b k) / 5) = fiveCT a - fiveCT b)) = true ∧")
lines.append("    (still20.all fun v => rl.contains v && decide (W6 *ᵥ v = v)) = true ∧")
lines.append("    (turn20.all fun v => rl.contains v && decide ((1 + W + W2 + W2 * W + W2 * W2) *ᵥ v = 0)) = true := by")
lines.append("  refine ⟨by decide, by decide, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩")
lines.append("")
lines.append("theorem all_240_ten_objects :")
lines.append("    mixedObjSPairT.length + mixedPairSObjT.length = 200 ∧")
lines.append("    all240Ten.length = 240 ∧ all240Ten.Nodup ∧")
lines.append("    (all240Ten.all fun v => rl.contains v) = true ∧")
lines.append("    (rl.all fun v => all240Ten.contains v) = true := by")
lines.append("  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩")
lines.append("")
lines.append("theorem W_perm_ten_objects :")
lines.append("    ((List.finRange 5).all fun i => decide (W *ᵥ fiveCS i = fiveCS (pS i))) = true ∧")
lines.append("    ((List.finRange 5).all fun a => decide (W *ᵥ fiveCT a = fiveCT (pT a))) = true ∧")
lines.append("    ((List.finRange 10).all fun k => decide (W *ᵥ tenObj k = tenObj (pi10 k))) = true := by")
lines.append("  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩")
lines.append("")
lines.append("theorem pi10_order_30 :")
lines.append("    (∀ k : Fin 10, (pi10^[30]) k = k) ∧")
lines.append("    (∀ m : ℕ, 1 ≤ m → m < 30 → ∃ k : Fin 10, (pi10^[m]) k ≠ k) := by")
lines.append("  refine ⟨fun k => by fin_cases k <;> decide, fun m hm1 hm30 => by interval_cases m <;> decide⟩")
lines.append("")
lines.append("theorem W_induced_on_240 :")
lines.append("    (rl.all fun r => (List.finRange 10).all fun k =>")
lines.append("      decide (pair (W *ᵥ r) (tenObj (pi10 k)) = pair r (tenObj k))) = true := by")
lines.append("  decide +kernel")
lines.append("")
lines.append("#print axioms ten_objects_gram")
lines.append("#print axioms a4_pairs_20_20")
lines.append("#print axioms all_240_ten_objects")
lines.append("#print axioms W_perm_ten_objects")
lines.append("#print axioms pi10_order_30")
lines.append("#print axioms W_induced_on_240")
lines.append("")
lines.append("end Physics.Attach.Batch12.TenObjects")

open("Physics/Tick/TenObjects.lean", "w").write("\n".join(lines))
print("Wrote TenObjects.lean")
