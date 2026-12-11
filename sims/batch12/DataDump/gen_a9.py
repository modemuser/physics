import json, itertools, sys
sys.path.insert(0, '<local-path>')
import lib_batch9 as l9

d9 = json.load(open("sims/batch12/DataDump/data.json"))["A9"]
axes2 = d9["axes_times_2"]
M_PLUS = d9["M_PLUS"]
M_MINUS = d9["M_MINUS"]

def ip8(u, v):
    return sum(u[i] * int(l9.C8[i, j]) * v[j] for i in range(8) for j in range(8))

# Verify 112 roots +-e_i +- e_j
R = [tuple(int(x) for x in r) for r in l9.ROOTS]
Rset = set(R)
roots112 = []
for i in range(8):
    for j in range(i + 1, 8):
        for s1 in (1, -1):
            for s2 in (1, -1):
                v2 = [s1 * axes2[i][k] + s2 * axes2[j][k] for k in range(8)]
                assert all(x % 2 == 0 for x in v2)
                v = tuple(x // 2 for x in v2)
                assert v in Rset
                roots112.append(v)
assert len(roots112) == 112 and len(set(roots112)) == 112
print("Verified 112 D8 roots +-e_i +- e_j in ROOTS!")

def vec_str(v):
    return "![" + ", ".join(str(x) for x in v) + "]"

def list_vec_str(vs):
    return "  [" + ",\n   ".join(vec_str(v) for v in vs) + "]"

lines = []
lines.append("import Mathlib")
lines.append("import Physics.Storeys.ThreeAndFamilies")
lines.append("")
lines.append("/-! **Rests on:** TOWER, MATH. (Names: `PREMISES.md`.) -/")
lines.append("")
lines.append("/-!")
lines.append("# Matter is a spinor of SO(16) (`A9 MatterIsASpinorOfSO16`)")
lines.append("")
lines.append("File of `Physics/Attach/Batch12/`. Formalises the unique `D8` subsystem whose half-spinor")
lines.append("consists of the `128` matter and mirror roots of the old labels (`CRY-1055`, `run 1853` `matter_D8_frame`).")
lines.append("")
lines.append("**Put in (named, not derived).**")
lines.append("* `E8Storeys.E8`, `ThreeAndFamilies.rl` (`240` E8 roots).")
lines.append("* Reading B matter/mirror lists `M_PLUS` (`64`), `M_MINUS` (`64`) from `sims/batch7/lib_hinge.py`,")
lines.append("  and the eight `D8` axes `twoE_0..twoE_7` (`2 • e_i`, `e_0..e_2` in `SU(4)`, `e_3..e_7` in `SO(10)`)")
lines.append("  from `sims/run1853/results.json[\"matter_D8_frame\"]`; Lean checks all identities directly.")
lines.append("")
lines.append("**Shown (exact `ℤ` and `ℚ` checks on all `240` roots; no `sorry`, no `axiom`, no `native_decide`).**")
lines.append("1. `d8_axes_orthonormal`: `⟨e_i, e_j⟩ = δ_ij` (`⟨2 e_i, 2 e_j⟩ = 4 δ_ij`).")
lines.append("2. `d8_112_roots`: the `112` vectors `±e_i ± e_j` (`i < j`) are pairwise distinct, belong to `rl`,")
lines.append("   and are exactly the roots in `rl` with integer coordinates `⟨r, e_i⟩` (`⟨r, 2 e_i⟩` even).")
lines.append("3. `d8_128_half_spinor`: the remaining `128` roots in `rl` all have coordinates `(±1/2, ..., ±1/2)`")
lines.append("   with an even number of minus signs.")
lines.append("4. `matter_128_eq_spinor`, `matter_hands_parity`: those `128` roots equal `M_PLUS ∪ M_MINUS` (`64 + 64`),")
lines.append("   with every root in `M_PLUS` having an odd number of minus signs on the `5` `SO(10)` axes (`3..7`)")
lines.append("   and an odd number on the `3` `SU(4)` axes (`0..2`), and every root in `M_MINUS` even on both.")
lines.append("")
lines.append("**What is NOT shown.**")
lines.append("* Reading B (old labels) only.")
lines.append("* Uniqueness of this `D8` among the `135` `D8`s in `E8` (computed exhaustively in `run 1853`, `matter_D8_count = 1`).")
lines.append("-/")
lines.append("")
lines.append("namespace Physics.Attach.Batch12.MatterIsASpinorOfSO16")
lines.append("")
lines.append("set_option maxHeartbeats 2000000")
lines.append("")
lines.append("open Matrix E8Storeys")
lines.append("open Physics.Storeys.Roof (pair)")
lines.append("open Physics.Storeys.ThreeAndFamilies (rl)")
lines.append("")
lines.append("def twoE : Fin 8 → Fin 8 → ℤ")
for i in range(8):
    lines.append(f"  | {i} => {vec_str(axes2[i])}")
lines.append("")
lines.append("def E8Q : Matrix (Fin 8) (Fin 8) ℚ := E8.map (Int.castRingHom ℚ)")
lines.append("def pairQ (u v : Fin 8 → ℚ) : ℚ := u ⬝ᵥ (E8Q *ᵥ v)")
lines.append("def eAxisQ (i : Fin 8) : Fin 8 → ℚ := fun k => (twoE i k : ℚ) / 2")
lines.append("")
lines.append("theorem d8_axes_orthonormal (i j : Fin 8) :")
lines.append("    pair (twoE i) (twoE j) = (if i = j then 4 else 0) ∧")
lines.append("    pairQ (eAxisQ i) (eAxisQ j) = if i = j then 1 else 0 := by")
lines.append("  fin_cases i <;> fin_cases j <;> refine ⟨by decide +kernel, by decide +kernel⟩")
lines.append("")
lines.append("def d8Pairs : List (Fin 8 × Fin 8 × ℤ × ℤ) :=")
lines.append("  (List.finRange 8).flatMap fun i =>")
lines.append("    ((List.finRange 8).filter fun j => i < j).flatMap fun j =>")
lines.append("      [1, -1].flatMap fun s1 => [1, -1].map fun s2 => (i, j, s1, s2)")
lines.append("")
lines.append("def d8Roots112 : List (Fin 8 → ℤ) :=")
lines.append("  d8Pairs.map fun (i, j, s1, s2) => fun k => (s1 * twoE i k + s2 * twoE j k) / 2")
lines.append("")
lines.append("def isIntCoords (r : Fin 8 → ℤ) : Bool :=")
lines.append("  (List.finRange 8).all fun i => pair r (twoE i) % 2 == 0")
lines.append("")
lines.append("theorem d8_112_roots :")
lines.append("    d8Roots112.length = 112 ∧ d8Roots112.Nodup ∧")
lines.append("    (d8Pairs.all fun (i, j, s1, s2) =>")
lines.append("      decide (2 • (fun k => (s1 * twoE i k + s2 * twoE j k) / 2) = fun k => s1 * twoE i k + s2 * twoE j k)) = true ∧")
lines.append("    (rl.filter isIntCoords).length = 112 ∧")
lines.append("    (d8Roots112.all fun r => rl.contains r && isIntCoords r) = true := by")
lines.append("  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩")
lines.append("")
lines.append("private def spinor128RL : List (Fin 8 → ℤ) := rl.filter fun r => !(isIntCoords r)")
lines.append("private def isHalfSpinor (r : Fin 8 → ℤ) : Bool :=")
lines.append("  ((List.finRange 8).all fun i => let c := pair r (twoE i); (c == 1) || (c == -1)) &&")
lines.append("  (((List.finRange 8).countP fun i => pair r (twoE i) == -1) % 2 == 0)")
lines.append("")
lines.append("theorem d8_128_half_spinor :")
lines.append("    spinor128RL.length = 128 ∧")
lines.append("    (spinor128RL.all isHalfSpinor) = true := by")
lines.append("  refine ⟨by decide +kernel, by decide +kernel⟩")
lines.append("")
lines.append("def mPlus : List (Fin 8 → ℤ) :=\n" + list_vec_str(M_PLUS))
lines.append("def mMinus : List (Fin 8 → ℤ) :=\n" + list_vec_str(M_MINUS))
lines.append("")
lines.append("private def oddNeg5OddNeg3 (r : Fin 8 → ℤ) : Bool :=")
lines.append("  (([3, 4, 5, 6, 7] : List (Fin 8)).countP (fun i => pair r (twoE i) == -1) % 2 == 1) &&")
lines.append("  (([0, 1, 2] : List (Fin 8)).countP (fun i => pair r (twoE i) == -1) % 2 == 1)")
lines.append("")
lines.append("private def evenNeg5EvenNeg3 (r : Fin 8 → ℤ) : Bool :=")
lines.append("  (([3, 4, 5, 6, 7] : List (Fin 8)).countP (fun i => pair r (twoE i) == -1) % 2 == 0) &&")
lines.append("  (([0, 1, 2] : List (Fin 8)).countP (fun i => pair r (twoE i) == -1) % 2 == 0)")
lines.append("")
lines.append("theorem matter_128_eq_spinor :")
lines.append("    mPlus.length = 64 ∧ mMinus.length = 64 ∧ (mPlus ++ mMinus).Nodup ∧")
lines.append("    ((mPlus ++ mMinus).all fun r => spinor128RL.contains r) = true ∧")
lines.append("    (spinor128RL.all fun r => (mPlus ++ mMinus).contains r) = true := by")
lines.append("  refine ⟨by decide, by decide, by decide +kernel, by decide +kernel, by decide +kernel⟩")
lines.append("")
lines.append("theorem matter_hands_parity :")
lines.append("    (mPlus.all oddNeg5OddNeg3) = true ∧")
lines.append("    (mMinus.all evenNeg5EvenNeg3) = true := by")
lines.append("  refine ⟨by decide +kernel, by decide +kernel⟩")
lines.append("")
lines.append("#print axioms d8_axes_orthonormal")
lines.append("#print axioms d8_112_roots")
lines.append("#print axioms d8_128_half_spinor")
lines.append("#print axioms matter_128_eq_spinor")
lines.append("#print axioms matter_hands_parity")
lines.append("")
lines.append("end Physics.Attach.Batch12.MatterIsASpinorOfSO16")

open("Physics/Tick/MatterIsASpinorOfSO16.lean", "w").write("\n".join(lines))
print("Wrote MatterIsASpinorOfSO16.lean")
