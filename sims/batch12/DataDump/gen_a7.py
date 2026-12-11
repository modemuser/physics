import json, sys
sys.path.insert(0, '<local-path>')
sys.path.insert(0, '<local-path>')
import lib_batch9 as l9
import lib_hinge as lh
from fractions import Fraction as F

d6 = json.load(open("sims/batch12/DataDump/data.json"))["A6"]
d7 = json.load(open("sims/batch12/DataDump/data.json"))["A7"]
denoms = d6["denoms"]
c_scaled = []
for n in range(8):
    vec = [F(num, den) for num, den in d6["storeys_frac"][n]]
    c_scaled.append([int(x * denoms[n]) for x in vec])

def ip8(u, v):
    return sum(u[i] * int(l9.C8[i, j]) * v[j] for i in range(8) for j in range(8))

# Verify simple-root coordinate formulas on all 240 roots:
# 6*Yv = (-2, -3, -4, -6, 0, 0, 0, 0)
# 3*BLv = (-2, -3, -4, -6, -3, 0, 0, 0)
# 6*(Y_H - Y_old) = (-omega4) - 6*Yv = (-10,-15,-20,-30,-24,-18,-12,-6) - (-12,-18,-24,-36,0,0,0,0) = (2,3,4,6,-24,-18,-12,-6)
# Wait! Let's check pairing of any root r with Yv, BLv, Y_H - Y_old!
Yv6 = [int(6 * F(x)) for x in lh.Yv]
BLv3 = [int(3 * F(x)) for x in lh.BLv]
YHv6 = [-int(x) for x in l9.OMEGA4]
dYv6 = [YHv6[i] - Yv6[i] for i in range(8)]
print("Yv6:", Yv6)
print("BLv3:", BLv3)
print("dYv6 = -omega4 - 6*Yv:", dYv6)
print("pair(dYv6, dYv6) / 36:", F(ip8(dYv6, dYv6), 36))

for r in l9.ROOTS:
    r = tuple(int(x) for x in r)
    assert ip8(r, Yv6) == -5 * r[3] + 6 * r[4]
    assert ip8(r, BLv3) == -2 * r[3] + 3 * r[5]
    assert ip8(r, dYv6) == 4 * r[3] - 6 * r[4]
print("Verified all 240 roots: <r, Y_old> = -5/6 r_4 + r_5, <r, B-L> = -2/3 r_4 + r_6, <r, Y_H - Y_old> = 2/3 r_4 - r_5!")

# Check values of Y_H - Y_old by kind in copies 1..3 and copy 4
# Also check c_6, c_7, c_8 on copies 1..4
for cp in range(1, 5):
    vals_c6 = {F(ip8(r, c_scaled[5]), denoms[5]) for r in lh.COPIES[cp]}
    vals_c7 = {F(ip8(r, c_scaled[6]), denoms[6]) for r in lh.COPIES[cp]}
    vals_c8 = {F(ip8(r, c_scaled[7]), denoms[7]) for r in lh.COPIES[cp]}
    print(f"Copy {cp}: c6={vals_c6}, c7={vals_c7}, c8={vals_c8}")

kind_dY = {}
for cp in range(1, 5):
    for r in lh.COPIES[cp]:
        nm = lh.NAME_MAP[r][0]
        k = 'Q' if nm in ('u', 'd') else ('L' if nm in ('e', 'nu') else nm)
        val = F(ip8(r, dYv6), 6)
        kind_dY.setdefault((cp if cp < 4 else 4, k) if cp == 4 else ("1..3", k), set()).add(val)
print("dY by copy & kind:", {k: [str(x) for x in v] for k, v in kind_dY.items()})

def vec_str(v):
    return "![" + ", ".join(str(x) for x in v) + "]"

def list_vec_str(vs):
    return "  [" + ",\n   ".join(vec_str(v) for v in vs) + "]"

lines = []
lines.append("import Mathlib")
lines.append("import Physics.Storeys.ThreeAndFamilies")
lines.append("import Physics.Attach.Batch9.HubLessTurn")
lines.append("")
lines.append("/-! **Rests on:** TOWER, MATH. (Names: `PREMISES.md`.) -/")
lines.append("")
lines.append("/-!")
lines.append("# Hypercharge and the SO(10) charge (`A7 HyperchargeAndTheSO10Charge`)")
lines.append("")
lines.append("File of `Physics/Attach/Batch12/`. Formalises the Reading B charge relations on all `240`")
lines.append("roots (`CRY-1048`, `CRY-1054`, `tower/charges.py`, `sims/batch7/lib_hinge.py`, `sims/run1850/run.py`).")
lines.append("")
lines.append("**Reconciliation of CRY-1048 vs CRY-1054 (notation clash noted).**")
lines.append("* `CRY-1048` (`run 1850`) writes `c_n` for the **storey coweight vectors** (`StoreyCoweights.cVec`):")
lines.append("  then `Y_old = -(5/6) c_4`, `B - L = -(2/3) c_4 - (4/5) c_5`, and `c_5 = -(1/4)(5(B-L) - 4 Y_old)`.")
lines.append("* `CRY-1054` (`run 1857`) writes `c_k` for the **simple-root coordinates** `r (k - 1)` of a root `r`")
lines.append("  (= pairings `⟨r, ω_k⟩` with E8's own fundamental coweights): on all `240` roots,")
lines.append("  `⟨r, Y_old⟩ = -(5/6) r_4 + r_5`, `⟨r, B-L⟩ = -(2/3) r_4 + r_6`, and `⟨r, Y_H - Y_old⟩ = (2/3) r_4 - r_5`.")
lines.append("* Both statements are completely consistent and hold identically on all `240` roots (not just the `128`")
lines.append("  matter/mirror roots). In storey coweights, `Y_H - Y_old = (2/3) c_4 - (1/5) c_5 - (1/4) c_6 - (1/3) c_7 - (1/2) c_8`.")
lines.append("")
lines.append("**Put in (named, not derived).**")
lines.append("* `E8Storeys.E8`, `ThreeAndFamilies.rl`, `HubLessTurn.omega4`.")
lines.append("* Reading B charge vectors (`Yv6 = 6 Y_old`, `BLv3 = 3 (B-L)` from `lib_hinge.py`), storey")
lines.append("  coweights `c4, c5, c6, c7, c8` (`run 1850`), and the four 16-root copy lists `copy1..copy4` (`lib_hinge.COPIES`).")
lines.append("")
lines.append("**Shown (exact `ℤ` and `ℚ` identities on all `240` roots and copies; no `sorry`, no `axiom`, no `native_decide`).**")
lines.append("1. `storey_charge_identities`: exact vector equalities `Y_old = -(5/6) c_4`,")
lines.append("   `c_5 = -(1/4)(5 (B-L) - 4 Y_old)`, `B-L = -(2/3) c_4 - (4/5) c_5`, and `Y_H - Y_old` in storey coweights.")
lines.append("2. `coord_charge_identities`: on all `r ∈ rl`, `6 ⟨r, Y_old⟩ = -5 r_4 + 6 r_5`,")
lines.append("   `3 ⟨r, B-L⟩ = -2 r_4 + 3 r_6`, and `6 ⟨r, Y_H - Y_old⟩ = 4 r_4 - 6 r_5`.")
lines.append("3. `copies_valid_and_disjoint`: `copy1..copy4` each have `16` distinct roots in `rl`, pairwise")
lines.append("   disjoint, and disjoint from their negatives (`64 + 64 = 128` matter + mirror roots).")
lines.append("4. `copy_charges_c6_c7_c8`: `c_6, c_7, c_8` are constant on each copy (and opposite on mirrors)")
lines.append("   with exact values `(1, -1/3, -1/3, -1/3)`, `(0, 1, -1/2, -1/2)`, `(0, 0, 1, -1)`.")
lines.append("5. `diff_Y_norm_and_values`: `⟨Y_H - Y_old, Y_H - Y_old⟩ = 4/3`, and on each copy the `16` roots take")
lines.append("   the exact `Y_H - Y_old` values `(-1/3, 1/3, -2/3, 0, -1, 0)` (copies 1..3) and `(2/3, 4/3, 1/3, 1, 0, 1)` (copy 4)")
lines.append("   for `(Q[6], u^c[3], d^c[3], L[2], e^c[1], ν^c[1])`.")
lines.append("")
lines.append("**What is NOT shown.**")
lines.append("* Reading B only; that the copy labels are the physical assignment (`CRY-213`, put in).")
lines.append("-/")
lines.append("")
lines.append("namespace Physics.Attach.Batch12.HyperchargeAndTheSO10Charge")
lines.append("")
lines.append("set_option maxHeartbeats 2000000")
lines.append("")
lines.append("open Matrix E8Storeys")
lines.append("open Physics.Storeys.Roof (pair)")
lines.append("open Physics.Storeys.ThreeAndFamilies (rl)")
lines.append("open Physics.Attach.Batch9.HubLessTurn (omega4)")
lines.append("")
lines.append("def Yv6 : Fin 8 → ℤ := " + vec_str(Yv6))
lines.append("def BLv3 : Fin 8 → ℤ := " + vec_str(BLv3))
lines.append("def YHv6 : Fin 8 → ℤ := -omega4")
lines.append("def dYv6 : Fin 8 → ℤ := YHv6 - Yv6")
lines.append("")
lines.append("-- Storey coweight numerators (c4/5, c5/4, c6/3, c7/2, c8/1)")
lines.append("def c4_5 : Fin 8 → ℤ := " + vec_str(c_scaled[3]))
lines.append("def c5_4 : Fin 8 → ℤ := " + vec_str(c_scaled[4]))
lines.append("def c6_3 : Fin 8 → ℤ := " + vec_str(c_scaled[5]))
lines.append("def c7_2 : Fin 8 → ℤ := " + vec_str(c_scaled[6]))
lines.append("def c8_1 : Fin 8 → ℤ := " + vec_str(c_scaled[7]))
lines.append("")
lines.append("def E8Q : Matrix (Fin 8) (Fin 8) ℚ := E8.map (Int.castRingHom ℚ)")
lines.append("def pairQ (u v : Fin 8 → ℚ) : ℚ := u ⬝ᵥ (E8Q *ᵥ v)")
lines.append("def toQ (v : Fin 8 → ℤ) (d : ℚ) : Fin 8 → ℚ := fun k => (v k : ℚ) / d")
lines.append("")
lines.append("def YoldQ : Fin 8 → ℚ := toQ Yv6 6")
lines.append("def BLQ : Fin 8 → ℚ := toQ BLv3 3")
lines.append("def YHQ : Fin 8 → ℚ := toQ YHv6 6")
lines.append("def dYQ : Fin 8 → ℚ := toQ dYv6 6")
lines.append("def c4Q : Fin 8 → ℚ := toQ c4_5 5")
lines.append("def c5Q : Fin 8 → ℚ := toQ c5_4 4")
lines.append("def c6Q : Fin 8 → ℚ := toQ c6_3 3")
lines.append("def c7Q : Fin 8 → ℚ := toQ c7_2 2")
lines.append("def c8Q : Fin 8 → ℚ := toQ c8_1 1")
lines.append("")
lines.append("theorem storey_charge_identities :")
lines.append("    YoldQ = (-5 / 6 : ℚ) • c4Q ∧")
lines.append("    c5Q = (-1 / 4 : ℚ) • ((5 : ℚ) • BLQ - (4 : ℚ) • YoldQ) ∧")
lines.append("    BLQ = (-2 / 3 : ℚ) • c4Q - (4 / 5 : ℚ) • c5Q ∧")
lines.append("    YHQ - YoldQ = (2 / 3 : ℚ) • c4Q - (1 / 5 : ℚ) • c5Q - (1 / 4 : ℚ) • c6Q - (1 / 3 : ℚ) • c7Q - (1 / 2 : ℚ) • c8Q := by")
lines.append("  refine ⟨?_, ?_, ?_, ?_⟩ <;> (ext k; fin_cases k <;> decide +kernel)")
lines.append("")
lines.append("theorem coord_charge_identities :")
lines.append("    (rl.all fun r =>")
lines.append("      (pair r Yv6 == -5 * r 3 + 6 * r 4) &&")
lines.append("      (pair r BLv3 == -2 * r 3 + 3 * r 5) &&")
lines.append("      (pair r dYv6 == 4 * r 3 - 6 * r 4)) = true := by")
lines.append("  decide +kernel")
lines.append("")
for cp in range(1, 5):
    lines.append(f"def copy{cp} : List (Fin 8 → ℤ) :=\n" + list_vec_str(d7["copies"][str(cp)]))
lines.append("")
lines.append("def allCopies : List (Fin 8 → ℤ) := copy1 ++ copy2 ++ copy3 ++ copy4")
lines.append("def allMirrors : List (Fin 8 → ℤ) := allCopies.map fun r => -r")
lines.append("")
lines.append("theorem copies_valid_and_disjoint :")
lines.append("    copy1.length = 16 ∧ copy2.length = 16 ∧ copy3.length = 16 ∧ copy4.length = 16 ∧")
lines.append("    (allCopies ++ allMirrors).length = 128 ∧")
lines.append("    (allCopies ++ allMirrors).Nodup ∧")
lines.append("    ((allCopies ++ allMirrors).all fun r => rl.contains r) = true := by")
lines.append("  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide +kernel, by decide +kernel⟩")
lines.append("")
lines.append("theorem copy_charges_c6_c7_c8 :")
lines.append("    (copy1.all fun r => (pair r c6_3 == 3) && (pair r c7_2 == 0) && (pair r c8_1 == 0)) = true ∧")
lines.append("    (copy2.all fun r => (pair r c6_3 == -1) && (pair r c7_2 == 2) && (pair r c8_1 == 0)) = true ∧")
lines.append("    (copy3.all fun r => (pair r c6_3 == -1) && (pair r c7_2 == -1) && (pair r c8_1 == 1)) = true ∧")
lines.append("    (copy4.all fun r => (pair r c6_3 == -1) && (pair r c7_2 == -1) && (pair r c8_1 == -1)) = true := by")
lines.append("  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩")
lines.append("")
lines.append("private def countDY_Y (cp : List (Fin 8 → ℤ)) (val6 y6 : ℤ) : Nat :=")
lines.append("  (cp.filter fun r => (pair r dYv6 == val6) && (pair r Yv6 == y6)).length")
lines.append("")
lines.append("-- Multiplicities inside each 16 separated by Y_old (6*Y_old: Q=1, u^c=-4, d^c=2, L=-3, e^c=6, nu^c=0):")
lines.append("-- Copies 1..3: Q(-1/3,1)->6, u^c(1/3,-4)->3, d^c(-2/3,2)->3, L(0,-3)->2, e^c(-1,6)->1, nu^c(0,0)->1")
lines.append("-- Copy 4:      Q(2/3,1)->6,  u^c(4/3,-4)->3, d^c(1/3,2)->3,  L(1,-3)->2, e^c(0,6)->1,  nu^c(1,0)->1")
lines.append("theorem diff_Y_norm_and_values :")
lines.append("    pairQ dYQ dYQ = 4 / 3 ∧")
lines.append("    ([copy1, copy2, copy3].all fun cp =>")
lines.append("      (countDY_Y cp (-2) 1 == 6) && (countDY_Y cp 2 (-4) == 3) && (countDY_Y cp (-4) 2 == 3) &&")
lines.append("      (countDY_Y cp 0 (-3) == 2) && (countDY_Y cp (-6) 6 == 1) && (countDY_Y cp 0 0 == 1)) = true ∧")
lines.append("    (countDY_Y copy4 4 1 == 6) ∧ (countDY_Y copy4 8 (-4) == 3) ∧ (countDY_Y copy4 2 2 == 3) ∧")
lines.append("    (countDY_Y copy4 6 (-3) == 2) ∧ (countDY_Y copy4 0 6 == 1) ∧ (countDY_Y copy4 6 0 == 1) := by")
lines.append("  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩")
lines.append("")
lines.append("#print axioms storey_charge_identities")
lines.append("#print axioms coord_charge_identities")
lines.append("#print axioms copies_valid_and_disjoint")
lines.append("#print axioms copy_charges_c6_c7_c8")
lines.append("#print axioms diff_Y_norm_and_values")
lines.append("")
lines.append("end Physics.Attach.Batch12.HyperchargeAndTheSO10Charge")

open("Physics/Particles/HyperchargeAndTheSO10Charge.lean", "w").write("\n".join(lines))
print("Wrote HyperchargeAndTheSO10Charge.lean")
