"""Run 1481: boxes of k = 2, 3, 4 copies of one gate of two inputs and one output: which are the gate again.
Exact, exhaustive, no random numbers. Truth tables are 4-bit ints over inputs (a,b) = 00,01,10,11 (bit index 2a+b)."""
import itertools, json, os
HERE = os.path.dirname(os.path.abspath(__file__))
TA, TB = 0b1100, 0b1010
NAMES = {0: "const0", 15: "const1", TA: "a", TB: "b", 8: "AND", 14: "OR", 1: "NOR", 7: "NAND", 6: "XOR", 9: "XNOR",
         3: "NOT a", 5: "NOT b", 4: "a AND NOT b", 2: "b AND NOT a", 13: "a OR NOT b", 11: "b OR NOT a"}

def app(g, x, y):
    """apply gate with table g bitwise to tables x, y"""
    out = 0
    for i in range(4):
        a, b = (x >> i) & 1, (y >> i) & 1
        out |= ((g >> (2 * a + b)) & 1) << i
    return out

def dual(g):
    out = 0
    for a in (0, 1):
        for b in (0, 1):
            out |= (1 - ((g >> (2 * (1 - a) + (1 - b))) & 1)) << (2 * a + b)
    return out

def swapab(t):  # table of f(b,a)
    out = 0
    for a in (0, 1):
        for b in (0, 1):
            out |= ((t >> (2 * b + a)) & 1) << (2 * a + b)
    return out

def boxes(g, k):
    """yield (function, wiring, depth, layered) for every box of exactly k gates, last gate the output,
    every gate on a route to the output"""
    def rec(j, tabs, wiring):
        if j == k:
            # every gate used?
            used = {k + 1}
            for idx in range(k - 1, -1, -1):
                if idx + 2 in used:
                    used.update(wiring[idx])
            if all(i + 2 in used for i in range(k)):
                # depth: longest and shortest route from box inputs
                lo = [0, 0]; hi = [0, 0]
                for (p, q) in wiring:
                    lo.append(1 + min(lo[p], lo[q])); hi.append(1 + max(hi[p], hi[q]))
                # strictly layered: every gate's two inputs at the same exact depth (all routes equal)
                ex = [0, 0]; lay = True
                for (p, q) in wiring:
                    if ex[p] is None or ex[q] is None or ex[p] != ex[q]:
                        lay = False; ex.append(None)
                    else: ex.append(ex[p] + 1)
                yield tabs[-1], tuple(wiring), hi[-1], lay
            return
        n = len(tabs)
        for p in range(n):
            for q in range(n):
                yield from rec(j + 1, tabs + [app(g, tabs[p], tabs[q])], wiring + [(p, q)])
    yield from rec(0, [TA, TB], [])

def mirror_sym(wiring, k):
    """does the wiring have the mirror that swaps box inputs a and b (allowing gates to be permuted
    and, for a gate with unordered ports, its two inputs swapped)?  Only meaningful for symmetric g."""
    def canon(w, sw):
        # canonical form of the DAG of the output as a nested tuple with unordered inputs
        memo = {}
        def c(i):
            if i < 2: return ("in", (1 - i) if sw else i)
            if i not in memo:
                p, q = w[i - 2]
                memo[i] = ("g",) + tuple(sorted((c(p), c(q))))
            return memo[i]
        return c(len(w) + 1)
    return canon(wiring, False) == canon(wiring, True)

R = {"self": {}, "dual": {}, "least_nors": {}}
for g in range(16):
    nm = NAMES[g]
    for kind, tgt in (("self", g), ("dual", dual(g))):
        found = None
        for k in (2, 3, 4):
            hits = [(w, d, lay) for (f, w, d, lay) in boxes(g, k) if f == tgt]
            if hits:
                dmin = min(d for _, d, _ in hits)
                layd = sorted({d for _, d, lay in hits if lay})
                found = {"k": k, "boxes": len(hits), "least_depth": dmin, "strictly_layered_depths": layd,
                         "example": min(hits, key=lambda h: (h[1], h[0]))[0]}
                break
        R[kind][nm] = found
        if kind == "dual": R[kind][nm] = {"dual_is": NAMES[tgt], "found": found}

# NOR boxes: all functions by k, depths; the hand
NORG = 1
funcs = {}
hand = {"k": {}, "note": "for boxes of NORs: wiring mirror (a<->b) against function symmetry"}
even_layered_nor_or_nand = 0
for k in (1, 2, 3, 4):
    fs = {}
    sym_w_sym_f = sym_w_asym_f = asym_w_sym_f = asym_w_asym_f = 0
    for (f, w, d, lay) in boxes(NORG, k):
        fs.setdefault(NAMES[f], set()).add((d, lay))
        if lay and d % 2 == 0 and f in (1, 7): even_layered_nor_or_nand += 1
        ms = mirror_sym(list(w), k); fsym = (swapab(f) == f)
        if ms and fsym: sym_w_sym_f += 1
        elif ms: sym_w_asym_f += 1
        elif fsym: asym_w_sym_f += 1
        else: asym_w_asym_f += 1
    funcs[k] = {n: sorted(v) for n, v in fs.items()}
    hand["k"][k] = {"mirror wiring, symmetric function": sym_w_sym_f, "mirror wiring, unsymmetric function": sym_w_asym_f,
                    "no mirror, symmetric function": asym_w_sym_f, "no mirror, unsymmetric function": asym_w_asym_f}
R["nor_boxes_functions_by_k (depth, strictly layered)"] = funcs
R["hand"] = hand
R["even_depth_strictly_layered_boxes_that_are_NOR_or_NAND"] = even_layered_nor_or_nand
least = {}
for k in (1, 2, 3, 4, 5):
    for (f, w, d, lay) in boxes(NORG, k):
        least.setdefault(NAMES[f], k)
R["least_nors"] = least
json.dump(R, open(os.path.join(HERE, "results.json"), "w"), indent=1, default=str)
print("SELF"); [print(" ", n, v) for n, v in R["self"].items()]
print("DUAL"); [print(" ", n, v) for n, v in R["dual"].items()]
print("NOR boxes"); [print(" ", k, v) for k, v in funcs.items()]
print("hand", hand); print("even layered NOR/NAND:", even_layered_nor_or_nand); print("least", least)
