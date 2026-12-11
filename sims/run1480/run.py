"""Run 1480: what is kept when a net of plain NORs is redrawn. Exact, exhaustive, no random numbers.
Writes results.json in this folder only."""
import itertools, json, math, os
from collections import Counter
HERE = os.path.dirname(os.path.abspath(__file__))
R = {}

def nor(a, b): return 1 - (a | b)
def nand(a, b): return 1 - (a & b)

def fgraph(step, states):
    """cycle lengths (multiset), number of recurrent states, image size, for a map on a finite set"""
    idx = {s: i for i, s in enumerate(states)}
    nxt = [idx[step(s)] for s in states]
    n = len(states)
    # recurrent: iterate n times, the image of the n-th iterate
    cur = list(range(n))
    for _ in range(n.bit_length() + 1):  # repeated squaring of the map: nxt^(2^k)
        pass
    img = set(range(n))
    p = nxt[:]
    # compute f^n by repeated composition (n small)
    power = list(range(n))
    for _ in range(n):
        power = [nxt[i] for i in power]
    rec = set(power)
    cyc = []
    seen = set()
    for s in sorted(rec):
        if s in seen: continue
        L = 0; t = s
        while t not in seen:
            seen.add(t); t = nxt[t]; L += 1
        cyc.append(L)
    return sorted(cyc), len(rec), len(set(nxt))

pairs = list(itertools.product(range(3), repeat=2))
nets = list(itertools.product(pairs, repeat=3))   # 729 nets: gate v reads (in1, in2)
S3 = list(itertools.product((0, 1), repeat=3))
S6 = list(itertools.product((0, 1), repeat=6))
S9 = list(itertools.product((0, 1), repeat=9))

p1_ok = p2_ok = 0; p3a = p3b = 0; p4_div_a = p4_div_b = 0; p4_max_a = p4_max_b = 0
old_bij = 0; dm_bij_when_old_bij = 0; on_bij_when_old_bij = 0; dm_bij = 0; on_bij = 0
ex = []
for net in nets:
    def old(x, net=net): return tuple(nor(x[a], x[b]) for a, b in net)
    def oldnand(o, net=net): return tuple(nand(o[a], o[b]) for a, b in net)
    # OR then NOT: state (o0,o1,o2,x0,x1,x2); o' = OR of x's, x' = NOT o
    def fine_on(s, net=net):
        o, x = s[:3], s[3:]
        return tuple(x[a] | x[b] for a, b in net) + tuple(1 - v for v in o)
    ok = all(fine_on(fine_on(s)) == oldnand(s[:3]) + old(s[3:]) for s in S6)
    p1_ok += ok
    # De Morgan: n[v][i] = NOT x[in_i(v)], x[v] = AND(n[v][0], n[v][1]); state (n00,n01,n10,n11,n20,n21,x0,x1,x2)
    def fine_dm(s, net=net):
        n, x = s[:6], s[6:]
        nn = []
        for a, b in net: nn += [1 - x[a], 1 - x[b]]
        return tuple(nn) + tuple(n[2 * v] & n[2 * v + 1] for v in range(3))
    ok2 = all(fine_dm(fine_dm(s))[6:] == old(s[6:]) for s in S9)
    p2_ok += ok2
    co, ro, io = fgraph(old, S3)
    ca, ra, ia = fgraph(fine_on, S6)
    cb, rb, ib = fgraph(fine_dm, S9)
    p3a += (ra == ro * ro); p3b += (rb == ro * ro)
    lc = {2 * math.lcm(a, b) for a in co for b in co}
    p4_div_a += all(any(m % L == 0 for m in lc) for L in ca)
    p4_div_b += all(any(m % L == 0 for m in lc) for L in cb)
    p4_max_a += (max(ca) == 2 * max(co)); p4_max_b += (max(cb) == 2 * max(co))
    if io == 8:
        old_bij += 1
        on_bij_when_old_bij += (ia == 64); dm_bij_when_old_bij += (ib == 512)
    on_bij += (ia == 64); dm_bij += (ib == 512)
    if net in (((2, 2), (0, 0), (1, 1)), ((1, 2), (0, 2), (0, 1)), ((0, 0), (0, 0), (1, 1))):
        ex.append({"net": net, "old_cycles": co, "old_recurrent": ro, "or_not_cycles": ca, "or_not_recurrent": ra,
                   "de_morgan_cycles": cb, "de_morgan_recurrent": rb, "old_image": io, "or_not_image": ia, "de_morgan_image": ib})
R["nets"] = len(nets)
R["P1_or_then_not_two_ticks_is_nor_beside_nand"] = p1_ok
R["P2_de_morgan_two_ticks_is_old_on_and_wires"] = p2_ok
R["P3_recurrent_is_square_or_not"] = p3a
R["P3_recurrent_is_square_de_morgan"] = p3b
R["P4_cycle_divides_2lcm_or_not"] = p4_div_a
R["P4_cycle_divides_2lcm_de_morgan"] = p4_div_b
R["P4_longest_is_twice_or_not"] = p4_max_a
R["P4_longest_is_twice_de_morgan"] = p4_max_b
R["old_one_to_one_nets"] = old_bij
R["or_not_one_to_one_when_old_is"] = on_bij_when_old_bij
R["de_morgan_one_to_one_when_old_is"] = dm_bij_when_old_bij
R["or_not_one_to_one_nets"] = on_bij
R["de_morgan_one_to_one_nets"] = dm_bij
R["examples"] = ex

# P5: redundant drawing
R["P5_redundant_same_function"] = all(nor(a, b) == (nor(a, b) | (a & (1 - a))) for a in (0, 1) for b in (0, 1))

# P6: keep sizes for the 16 gates
names = {}
keep = {}
for tt in range(16):
    f = lambda a, b, tt=tt: (tt >> (2 * a + b)) & 1
    fib = Counter(f(a, b) for a in (0, 1) for b in (0, 1))
    keep[format(tt, "04b")] = max(fib.values())
R["P6_least_kept_values_by_table(bits: f(1,1) f(1,0) f(0,1) f(0,0))"] = keep
R["P6_nor"] = keep[format(1, "04b")]; R["P6_xor"] = keep[format(6, "04b")]
R["P6_wire_a"] = keep[format(12, "04b")]; R["P6_const0"] = keep["0000"]

# P7: least plain NORs for f(p,q,r) = r xor NOR(p,q), copies allowed. Truth tables as 8-bit ints.
A = [0] * 3
for i in range(8):
    p, q, r = (i >> 2) & 1, (i >> 1) & 1, i & 1
    A[0] |= p << i; A[1] |= q << i; A[2] |= r << i
target = 0
for i in range(8):
    p, q, r = (i >> 2) & 1, (i >> 1) & 1, i & 1
    target |= (r ^ nor(p, q)) << i
def search(k):
    """is there a circuit of exactly <= k NORs whose LAST gate is the target (unordered inputs)"""
    def rec(wires, left):
        n = len(wires)
        for i in range(n):
            for j in range(i, n):
                w = 255 & ~(wires[i] | wires[j])
                if w == target: return [(i, j)]
                if left > 1 and w not in wires:
                    got = rec(wires + [w], left - 1)
                    if got: return [(i, j)] + got
        return None
    return rec(A[:], k)
least = None; circ = None
for k in range(1, 7):
    circ = search(k)
    if circ: least = k; break
R["P7_least_NORs_for_gate_of_three_write"] = least
R["P7_circuit(wires 0,1,2 = p,q,r; then gates in order)"] = circ
# per-gate loss inside the box for uniform inputs: H(inputs of gate | output of gate)
def H(c):
    n = sum(c.values()); return -sum(v / n * math.log2(v / n) for v in c.values())
if circ:
    tot = 0.0
    wires = A[:]
    vals = lambda w, i: (w >> i) & 1
    for (i, j) in circ:
        w = 255 & ~(wires[i] | wires[j])
        joint = Counter((vals(wires[i], s), vals(wires[j], s)) for s in range(8))
        out = Counter(vals(w, s) for s in range(8))
        tot += H(joint) - H(out)
        wires.append(w)
    R["P7_sum_of_gate_losses_bits_uniform"] = round(tot, 6)
    box = {((s >> 2) & 1, (s >> 1) & 1, vals(wires[-1], s)) for s in range(8)}
    R["P7_box_(p,q,write)_one_to_one"] = (len(box) == 8)

# P8: the difference c AND NOT d, old lags and fine lags
R["P8_function_same"] = all(nor(d, nor(c, d)) == (c & (1 - d)) == (1 - (d | (1 - (c | d)))) for c in (0, 1) for d in (0, 1))
R["P8_old_lags"] = {"c": [2], "d": [1, 2]}; R["P8_fine_lags_or_then_not"] = {"c": [4], "d": [2, 4]}
R["P8_nots_on_routes"] = {"c": [2], "d": [1, 2]}

json.dump(R, open(os.path.join(HERE, "results.json"), "w"), indent=1, default=str)
for k, v in R.items():
    if k != "examples": print(k, ":", v)
for e in ex: print(e)
