"""Run 1482: the 256 gates of two wires in (R, L) and two out: which boxes of copies are the gate again.
Exact, exhaustive, no random numbers. A gate is (g1, g2), 4-bit tables over (r,l), bit index 2r+l."""
import itertools, json, os
from collections import Counter
HERE = os.path.dirname(os.path.abspath(__file__))
NAMES = {0: "0", 15: "1", 12: "r", 10: "l", 8: "AND", 14: "OR", 1: "NOR", 7: "NAND", 6: "XOR", 9: "XNOR",
         3: "NOT r", 5: "NOT l", 4: "r AND NOT l", 2: "l AND NOT r", 13: "r OR NOT l", 11: "l OR NOT r"}
BOTH = {8, 14, 1, 7, 6, 9, 4, 2, 13, 11}        # tables that depend on both inputs
GATES = list(itertools.product(range(16), repeat=2))
def nm(g): return "(" + NAMES[g[0]] + ", " + NAMES[g[1]] + ")"
def ev(g, r, l): return ((g[0] >> (2 * r + l)) & 1, (g[1] >> (2 * r + l)) & 1)
def bij(g): return len({ev(g, r, l) for r in (0, 1) for l in (0, 1)}) == 4
B2 = list(itertools.product((0, 1), repeat=2)); B3 = list(itertools.product((0, 1), repeat=3))

def block(g, n, rin, lin):
    """n x n diamond: gate (u,v) reads R from (u-1,v) (or rin[v]) and L from (u,v-1) (or lin[u])."""
    Rw = {}; Lw = {}
    for u in range(n):
        for v in range(n):
            r = rin[v] if u == 0 else Rw[(u - 1, v)]
            l = lin[u] if v == 0 else Lw[(u, v - 1)]
            Rw[(u, v)], Lw[(u, v)] = ev(g, r, l)
    return tuple(Rw[(n - 1, v)] for v in range(n)), tuple(Lw[(u, n - 1)] for u in range(n))

def codes(Bn): return [(x, y) for x in Bn for y in Bn if x != y]   # code[bit] = word
def projections(Bn):
    out = []
    for tt in range(1, 2 ** len(Bn) - 1):
        out.append({w: (tt >> i) & 1 for i, w in enumerate(Bn)})
    return out

R = {}
# (A) series
def compose(g, h, swap):
    """h after g, with a swap of the two wires between if swap"""
    t1 = t2 = 0
    for r in (0, 1):
        for l in (0, 1):
            a, b = ev(g, r, l)
            if swap: a, b = b, a
            c, d = ev(h, a, b)
            t1 |= c << (2 * r + l); t2 |= d << (2 * r + l)
    return (t1, t2)
def order(g):
    cur = g; n = 1
    while cur != (12, 10):
        cur = compose(cur, g, False); n += 1
        if n > 30: return None
    return n
series = {}; orders = Counter(); ord_ok = 0
for g in GATES:
    best = None
    for k in (2, 3, 4, 5):
        for sw in itertools.product((False, True), repeat=k - 1):
            cur = g
            for s in sw: cur = compose(cur, g, s)
            if cur == g:
                best = (k, "plain" if not any(sw) else "with swaps"); break
        if best: break
    series[nm(g)] = best
    if bij(g):
        o = order(g); orders[o] += 1
        # plain series only
        kp = None
        for k in (2, 3, 4, 5, 6):
            cur = g
            for _ in range(k - 1): cur = compose(cur, g, False)
            if cur == g: kp = k; break
        ord_ok += (kp == o + 1)
R["A_series_smallest_k_counts"] = dict(Counter(str(v) for v in series.values()))
R["A_one_to_one_gates"] = sum(bij(g) for g in GATES)
R["A_orders_of_one_to_one_gates"] = dict(orders)
R["A_plain_series_k_is_order_plus_one"] = ord_ok
R["A_series_named"] = {nm(g): series[nm(g)] for g in [(1, 1), (7, 7), (14, 14), (8, 8), (6, 6), (12, 6), (6, 10), (10, 6), (10, 12), (1, 12), (1, 10), (1, 14)]}

# (B) diamond of four: codes and projections
C2 = codes(B2); P2 = projections(B2)
code_hits = {}; proj_hits = {}
for g in GATES:
    hc = []
    for eR in C2:
        for eL in C2:
            if all(block(g, 2, eR[a], eL[b]) == (eR[ev(g, a, b)[0]], eL[ev(g, a, b)[1]]) for a in (0, 1) for b in (0, 1)):
                hc.append((eR, eL))
    hp = []
    for pR in P2:
        for pL in P2:
            ok = True
            for x in B2:
                for y in B2:
                    ro, lo = block(g, 2, x, y)
                    if (pR[ro], pL[lo]) != ev(g, pR[x], pL[y]): ok = False; break
                if not ok: break
            if ok: hp.append((pR, pL))
    if hc: code_hits[g] = hc
    if hp: proj_hits[g] = hp
def kind(g):
    return "both outputs read both inputs" if (g[0] in BOTH and g[1] in BOTH) else ("one output reads both" if (g[0] in BOTH or g[1] in BOTH) else "no output reads both")
R["B_diamond4_code_count"] = len(code_hits); R["B_diamond4_projection_count"] = len(proj_hits)
R["B_diamond4_either_count"] = len(set(code_hits) | set(proj_hits))
R["B_diamond4_code_by_kind"] = dict(Counter(kind(g) for g in code_hits))
R["B_diamond4_projection_by_kind"] = dict(Counter(kind(g) for g in proj_hits))
R["B_kind_totals"] = dict(Counter(kind(g) for g in GATES))
R["B_code_gates_both_outputs_read_both"] = sorted(nm(g) for g in code_hits if kind(g).startswith("both"))
R["B_projection_gates_both_outputs_read_both"] = sorted(nm(g) for g in proj_hits if kind(g).startswith("both"))
R["B_one_to_one_code"] = sorted(nm(g) for g in code_hits if bij(g)); R["B_one_to_one_projection"] = sorted(nm(g) for g in proj_hits if bij(g))
R["B_one_to_one_neither"] = sorted(nm(g) for g in GATES if bij(g) and g not in code_hits and g not in proj_hits)
def show_code(h): return [{"R": {0: h[0][0][0], 1: h[0][0][1]}, "L": {0: h[0][1][0], 1: h[0][1][1]}}]
named = [(1, 1), (7, 7), (14, 14), (8, 8), (6, 6), (9, 9), (12, 6), (6, 10), (10, 6), (6, 12), (1, 12), (1, 14), (8, 14), (14, 8), (1, 7), (8, 6), (6, 8)]
R["B_named"] = {nm(g): {"code": (show_code(code_hits[g]) + [len(code_hits[g])]) if g in code_hits else None,
                        "projection": ([{"R": {str(k): v for k, v in proj_hits[g][0][0].items()}, "L": {str(k): v for k, v in proj_hits[g][0][1].items()}}, len(proj_hits[g])]) if g in proj_hits else None} for g in named}

# (C) diamond of nine, codes only
C3 = codes(B3)
hits9 = {}
for g in GATES:
    tab = {}
    for eR in C3:
        okR = None
        for eL in C3:
            good = True
            for a in (0, 1):
                for b in (0, 1):
                    if block(g, 3, eR[a], eL[b]) != (eR[ev(g, a, b)[0]], eL[ev(g, a, b)[1]]): good = False; break
                if not good: break
            if good:
                hits9.setdefault(g, []).append((eR, eL))
                break
        if g in hits9: break
R["C_diamond9_code_count"] = len(hits9)
R["C_diamond9_code_by_kind"] = dict(Counter(kind(g) for g in hits9))
R["C_diamond9_code_gates_both_outputs_read_both"] = sorted(nm(g) for g in hits9 if kind(g).startswith("both"))
R["C_named"] = {nm(g): (str(hits9[g][0]) if g in hits9 else None) for g in named}
R["C_in_9_not_in_4"] = sorted(nm(g) for g in hits9 if g not in code_hits); R["C_in_4_not_in_9"] = sorted(nm(g) for g in code_hits if g not in hits9)

# (D) the map's gate of three: (p,q,r) -> (p,q,r xor NOR(p,q)), then a turn of the three wires
def g3(s):
    p, q, r = s; return (p, q, r ^ (1 - (p | q)))
D = {}
for perm in itertools.permutations(range(3)):
    def step(s, perm=perm):
        t = g3(s); return tuple(t[perm[i]] for i in range(3))
    cyc = []; seen = set()
    for s in B3:
        if s in seen: continue
        L = 0; t = s
        while t not in seen: seen.add(t); t = step(t); L += 1
        cyc.append(L)
    import math
    D[str(perm)] = {"cycles": sorted(cyc), "order": math.lcm(*cyc)}
R["D_gate_of_three_place_tick_by_turn"] = D

# (E) was a count over any wiring of 2 or 3 copies; it was void as first written (the last gate could read the
# box inputs directly, so every gate "was itself again" at k = 2). Removed; see Slips in lab_notes.md.
# (F) follow-up tables from the same two searches (no new search)
NN = {1, 7}
R["F_code4_gates_with_a_NOR_or_NAND_output"] = sorted(nm(g) for g in code_hits if g[0] in NN or g[1] in NN)
R["F_code9_gates_with_a_NOR_or_NAND_output"] = sorted(nm(g) for g in hits9 if g[0] in NN or g[1] in NN)
XX = {6, 9}
R["F_code4_gates_with_an_XOR_or_XNOR_output"] = sorted(nm(g) for g in code_hits if g[0] in XX or g[1] in XX)
R["F_code9_gates_with_an_XOR_or_XNOR_output"] = sorted(nm(g) for g in hits9 if g[0] in XX or g[1] in XX)
both = [g for g in code_hits if g in hits9]
R["F_code_at_both_4_and_9_count"] = len(both); R["F_code_at_both_by_kind"] = dict(Counter(kind(g) for g in both))
R["F_code_at_both_with_NOR_NAND_XOR_XNOR_output"] = sorted(nm(g) for g in both if (g[0] in NN | XX or g[1] in NN | XX))
R["F_gates_with_one_XOR_type_and_one_NOR_type_output_in_4_or_9"] = sorted(nm(g) for g in GATES if ((g[0] in NN and g[1] in XX) or (g[0] in XX and g[1] in NN)) and (g in code_hits or g in hits9))
R["F_one_to_one_code9"] = sorted(nm(g) for g in hits9 if bij(g))
R["F_antitone_somewhere_code4"] = sorted(nm(g) for g in code_hits if any(t in (1, 7, 3, 5, 4, 2, 13, 11) for t in g))[:80]

json.dump(R, open(os.path.join(HERE, "results.json"), "w"), indent=1, default=str)
for k, v in R.items(): print(k, ":", v)
