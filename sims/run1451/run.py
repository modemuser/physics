"""Run 1451: the place of four by wiring; exclusive outputs; single-gate marks at the two-slit ports.
Exhaustive counts, no random numbers."""
import itertools, json
from fractions import Fraction
from collections import Counter

def sc(p): return sum(1 if b == 0 else -1 for b in p)
def flip(p): return tuple(1 - b for b in p)
out = {}

# ---------- Part A
A = {}
for W in (1, 2, 3, 4):
    pats = list(itertools.product((0, 1), repeat=W))
    bad = 0; nothing_hist = Counter(); one_link = 0; one_link_ok = 0; n = 0; sat_out = 0
    for ins in itertools.product(pats, repeat=4):
        n += 1
        outs = []
        for j in range(4):
            o = flip(ins[j])
            for i in range(4):
                if i != j: o = o + ins[i]
            outs.append(o)
        S = sum(sc(x) for x in ins)
        if any(sc(outs[j]) != S - 2 * sc(ins[j]) for j in range(4)): bad += 1
        if any(len(o) != 4 * W for o in outs): bad += 1
        if sum(Fraction(sc(o) ** 2, 4 * W) for o in outs) != sum(Fraction(sc(x) ** 2, W) for x in ins): bad += 1
        # twice
        outs2 = []
        for j in range(4):
            o = flip(outs[j])
            for i in range(4):
                if i != j: o = o + outs[i]
            outs2.append(o)
        if any(sc(outs2[j]) != 4 * sc(ins[j]) or len(outs2[j]) != 16 * W for j in range(4)): bad += 1
        k = sum(1 for o in outs if sc(o) == 0)
        nothing_hist[k] += 1
        if k == 3:
            one_link += 1
            c = [sc(x) for x in ins]
            m = Counter(c)
            ok = any(m[v] == 3 and m[-v] == 1 and v != 0 for v in m)
            one_link_ok += ok
            if any(abs(sc(o)) == 4 * W for o in outs): sat_out += 1
    A[W] = {"starts": n, "violations": bad, "outputs_nothing_histogram": dict(sorted(nothing_hist.items())),
            "three_nothing": one_link, "of_them_three_equal_one_minus": one_link_ok,
            "of_them_the_lit_link_saturated": sat_out}
    print("A", W, A[W])
out["A"] = A

# W = 1 in detail
det = Counter()
for ins in itertools.product((0, 1), repeat=4):
    s = [1 - 2 * b for b in ins]; S = sum(s)
    outs = tuple(S - 2 * x for x in s)
    kind = {4: "all alike", 2: "three and one", 0: "two and two"}[abs(S)]
    det[(kind, tuple(sorted(map(abs, outs))))] += 1
out["A_W1"] = {f"{k[0]}: sizes {k[1]}": v for k, v in det.items()}
print(out["A_W1"])

# ---------- Part B: unequal bundles at one event of two
B = {}
for WA, WB in ((1, 2), (2, 4), (2, 3), (1, 3)):
    kept = 0; n = 0
    for a in itertools.product((0, 1), repeat=WA):
        for b in itertools.product((0, 1), repeat=WB):
            n += 1
            lhs = Fraction(sc(a) ** 2, WA) + Fraction(sc(b) ** 2, WB)
            rhs = Fraction(sc(a + b) ** 2, WA + WB) + Fraction(sc(a + flip(b)) ** 2, WA + WB)
            kept += (lhs == rhs)
    B[f"{WA},{WB}"] = {"starts": n, "kept": kept}
out["B"] = B
print("B", B)
ex = (Fraction(sc((0, 0, 1)) ** 2, 3) * 2)
out["B_example"] = "one nought (share 1) with nothing (0,1): two outputs of count 1 on 3 wires: total " + str(ex)

# ---------- Part C: single-gate marks at the two-slit ports, n = 2
gates = list(itertools.product((0, 1), repeat=4))   # truth table on (0,0),(0,1),(1,0),(1,1)
def g(t, a, b): return t[2 * a + b]
bal4 = [p for p in itertools.product((0, 1), repeat=4) if sc(p) == 0]
S_all = list(itertools.product((0, 1), repeat=2))
V_all = [(0, 1), (1, 0)]
def ports(P1, P2): return P1 + P2, P1 + flip(P2)
survive1 = 0; survive_both = 0; table = Counter(); nonconst_survivors = []
for t in gates:
    for i in range(8):
        for j in range(8):
            # (1) both shut: never fires at either port
            ok1 = True
            for Z in bal4:
                for Z2 in bal4:
                    br, dk = ports(Z, Z2)
                    if g(t, br[i], br[j]) or g(t, dk[i], dk[j]): ok1 = False; break
                if not ok1: break
            if not ok1: continue
            survive1 += 1
            # (2) both open: fires at bright for some start
            fires = False; fires_any = False
            for S in S_all:
                for V in V_all:
                    br, dk = ports(S + V, S + flip(V))
                    if g(t, br[i], br[j]): fires = True
                    if g(t, dk[i], dk[j]): fires_any = True
                # one shut
                for Z in bal4:
                    for (P1, P2) in ((S + V_all[0], Z), (Z, S + flip(V_all[0]))):
                        br, dk = ports(P1, P2)
                        if g(t, br[i], br[j]) or g(t, dk[i], dk[j]): fires_any = True
            table[(t, fires, fires_any)] += 1
            if fires: survive_both += 1
            if fires_any or fires: nonconst_survivors.append((t, i, j))
out["C"] = {"gate_address_pairs": 16 * 64, "absent_on_nothing": survive1,
            "of_them_fire_at_bright_both_open": survive_both,
            "of_them_fire_anywhere_with_a_source": len(nonconst_survivors),
            "by_gate": {str(k): v for k, v in sorted(table.items())}}
print("C", out["C"])
json.dump(out, open(__file__.replace("run.py", "results.json"), "w"), indent=1)
