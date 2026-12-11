"""Run 1420: where a difference comes from in a gate graph that goes one gate a tick (BOT-318).
Every pattern counted on small sizes; whole numbers and exact fractions; no random numbers."""
import itertools, json
from fractions import Fraction as Fr
from collections import defaultdict

R = {}
nor = lambda a, b: 1 if (a == 0 and b == 0) else 0
sg = lambda b: 1 - 2 * b
sc = lambda bits: sum(sg(b) for b in bits)


# ------------------------------------------------------------------ wirings of plain NORs
# a wiring maps a layer size N to (N', list of (a, b)) with a, b indices into the old layer,
# or the string 'F' for a fed tick.
def w_a1(N): return [(j >> 1, ((j >> 1) + 1) % N) for j in range(2 * N)]
def w_a2(N): return [(j >> 1, ((j >> 1) - 1) % N if j % 2 == 0 else ((j >> 1) + 1) % N) for j in range(2 * N)]
def w_a4(N): return [(j >> 1, (3 * (j >> 1) + 1) % N) for j in range(2 * N)]
def w_treefar(N): return [(j >> 1, ((j >> 1) + N // 2) % N) for j in range(2 * N)]
def w_selfpred(N): return [(i, (i - 1) % N) for i in range(N)]
def w_both(N): return [((i - 1) % N, (i + 1) % N) for i in range(N)]

PLAIN = {"a1": (w_a1, [2, 3, 4, 5, 6]), "a2": (w_a2, [2, 3, 4, 5, 6]), "a4": (w_a4, [2, 4, 8]),
         "tree-far": (w_treefar, [2, 4, 6]), "self-pred": (w_selfpred, [3, 4, 5, 6, 7, 8, 9, 10]),
         "both": (w_both, [3, 4, 5, 6, 7, 8, 9, 10])}


def step(bits, pairs):
    return tuple(nor(bits[a], bits[b]) for a, b in pairs)


def first_order(N, f):
    """exact first-order part of f over all patterns: coefficient of s_i = mean of f * s_i."""
    co = [Fr(0)] * N
    for bits in itertools.product((0, 1), repeat=N):
        v = f(bits)
        for i in range(N):
            co[i] += v * sg(bits[i])
    return [c / 2 ** N for c in co]


def is_function(pairs_xy):
    d = defaultdict(set)
    for x, y in pairs_xy:
        d[x].add(y)
    return all(len(v) == 1 for v in d.values()), max(len(v) for v in d.values())


A = {}
for name, (w, sizes) in PLAIN.items():
    out = {"sizes": sizes}
    law = True; link_law = True
    fn_link = True; fn_pair = True; worst_link = 0; worst_pair = 0
    fo = {}
    for N in sizes:
        p1 = w(N); N1 = len(p1); p2 = w(N1); N2 = len(p2)
        k = [sum((a == i) + (b == i) for a, b in p1) for i in range(N)]
        rows_link, rows_pair = [], []
        for bits in itertools.product((0, 1), repeat=N):
            l1 = step(bits, p1); l2 = step(l1, p2)
            T0, T1, T2 = sc(bits), sc(l1), sc(l2)
            D = sum(bits[a] != bits[b] for a, b in p1)
            law &= 2 * T1 + sum(k[i] * sg(bits[i]) for i in range(N)) == 2 * D
            kk = k[0]
            link_law &= all(x == kk for x in k) and (2 * (T0 + T1) == 2 * D + (2 - kk) * T0)
            rows_link.append((T0 + T1, T1 + T2)); rows_pair.append(((T0, T1), T2))
        f1, m1 = is_function(rows_link); f2, m2 = is_function(rows_pair)
        fn_link &= f1; fn_pair &= f2; worst_link = max(worst_link, m1); worst_pair = max(worst_pair, m2)
        if N <= 8:
            depth = {}
            for d in (1, 2, 3):
                def Td(bits, d=d):
                    l = bits; n = N
                    for _ in range(d):
                        l = step(l, w(n)); n = len(l)
                    return sc(l)
                if N * 2 ** d <= 64:
                    co = first_order(N, Td)
                    depth[d] = sorted(set(str(c) for c in co))
            fo[N] = depth
    out.update(layer_law_2T1_plus_sum_k_s_eq_2D=bool(law), every_wire_read_k_times_and_link_is_D_plus_1_minus_k_half_T=bool(link_law),
               reads_per_wire=k[0],
               next_link_is_a_function_of_this_link=bool(fn_link), most_next_links_for_one_link=worst_link,
               T2_is_a_function_of_T0_T1=bool(fn_pair), most_T2_for_one_pair=worst_pair,
               first_order_coefficients_by_size_and_depth=fo)
    A[name] = out

# self-pred: one place over two ticks
ok = True; okD = True
for N in range(3, 11):
    p = w_selfpred(N)
    for bits in itertools.product((0, 1), repeat=N):
        l1 = step(bits, p)
        vals = [sg(bits[i]) + sg(l1[i]) for i in range(N)]
        ok &= all(vals[i] == 2 * (bits[i] == 0 and bits[(i - 1) % N] == 1) for i in range(N))
        okD &= sum(vals) == sum(bits[i] != bits[(i - 1) % N] for i in range(N))
A["self-pred place over two ticks is 2*[own tick and heard bit]"] = bool(ok)
A["self-pred sum over places is D"] = bool(okD)

# the screw on small boxes: gate at v (box side+1 along axis) reads v and v - e_axis; outside = fed tick
def screw_layer(shape, axis):
    new = list(shape); new[axis] += 1
    cells = list(itertools.product(*[range(s) for s in shape]))
    idx = {c: i for i, c in enumerate(cells)}
    pairs = []
    for v in itertools.product(*[range(s) for s in new]):
        u = list(v); u[axis] -= 1; u = tuple(u)
        pairs.append((idx.get(v, 'F'), idx.get(u, 'F')))
    return tuple(new), pairs

scr = {"cases": [], "law_2T1_plus_2T_plus_F_eq_2D": True}
for shape, axis in (((1, 1, 1), 0), ((2, 1, 1), 1), ((2, 2, 1), 2), ((2, 2, 2), 0), ((3, 2, 2), 1)):
    new, pairs = screw_layer(shape, axis)
    n = shape[0] * shape[1] * shape[2]
    F = sum((a == 'F') + (b == 'F') for a, b in pairs)
    k = [sum((a == i) + (b == i) for a, b in pairs) for i in range(n)]
    good = True
    for bits in itertools.product((0, 1), repeat=n):
        g = lambda a: 0 if a == 'F' else bits[a]
        l1 = [nor(g(a), g(b)) for a, b in pairs]
        D = sum(g(a) != g(b) for a, b in pairs)
        good &= 2 * sc(l1) + 2 * sc(bits) + F == 2 * D
    scr["law_2T1_plus_2T_plus_F_eq_2D"] &= good
    scr["cases"].append({"box": shape, "axis": axis, "new_box": new, "fed": F, "reads_per_wire": sorted(set(k))})
A["screw"] = scr

# the floor gate (inputs passed, NOR on a fresh wire), pairings of run 1257
def floor_pairs(W, rule):
    G = W // 2
    if rule == "consecutive": return [(2 * g, 2 * g + 1) for g in range(G)], list(range(2 * G, W))
    if rule == "halves": return [(g, g + G) for g in range(G)], list(range(2 * G, W))
    if rule == "fold": return [(g, W - 1 - g) for g in range(G)], list(range(G, W - G))

def floor_step(bits, rule):
    pr, left = floor_pairs(len(bits), rule)
    out = []
    for a, b in pr:
        out += [bits[a], bits[b], nor(bits[a], bits[b])]
    return tuple(out + [bits[i] for i in left])

FL = {}
for rule in ("consecutive", "halves", "fold"):
    law = True; fo = {}
    for W in (2, 4, 6, 8):
        pr, left = floor_pairs(W, rule)
        for bits in itertools.product((0, 1), repeat=W):
            l1 = floor_step(bits, rule)
            D = sum(bits[a] != bits[b] for a, b in pr)
            # slip fixed after the first run: the right law is 2T' = T + (leftover wires' count) + 2D
            law &= 2 * sc(l1) == sc(bits) + sum(sg(bits[i]) for i in left) + 2 * D
        dd = {}
        for d in (1, 2, 3):
            def Td(bits, d=d):
                l = bits
                for _ in range(d): l = floor_step(l, rule)
                return sc(l)
            co = first_order(W, Td)
            dd[d] = [str(c) for c in co]
        fo[W] = dd
    FL[rule] = {"law_2T1_eq_T_plus_leftover_plus_2D": bool(law), "first_order_by_width_and_depth": fo}
A["floor gate"] = FL
R["A_two_layers"] = A

# ------------------------------------------------------------------ B: parity with entry ticks
def tt(f): return tuple(f(x, y) for x in (0, 1) for y in (0, 1))
X, Y, Z0, Z1 = tt(lambda x, y: x), tt(lambda x, y: y), (0, 0, 0, 0), (1, 1, 1, 1)
def tnor(f, g): return tuple(nor(a, b) for a, b in zip(f, g))
def bundle_counts(funcs, maxsize=4):
    """set of count vectors (over the four settings) of bundles of at most maxsize wires."""
    S = set()
    fl = sorted(funcs)
    for r in range(1, maxsize + 1):
        for comb in itertools.combinations_with_replacement(fl, r):
            S.add(tuple(sum(sg(f[i]) for f in comb) for i in range(4)))
    return S
SUM = tuple(sg(x) + sg(y) for x in (0, 1) for y in (0, 1)); DIF = tuple(sg(x) - sg(y) for x in (0, 1) for y in (0, 1))
neg = lambda v: tuple(-a for a in v)
B = {}
for lagname, entry in (("lag 0", {0: {X, Y}}), ("lag 1", {0: {X}, 1: {Y}}), ("lag 2", {0: {X}, 2: {Y}})):
    layers = []
    cur = set()
    for L in range(0, 5):
        if L > 0:
            cur = {tnor(f, g) for f in cur for g in cur}
        cur |= entry.get(L, set())
        cur_c = cur | {Z0, Z1}     # constants may be fed at any layer
        cur = cur_c
        bc = bundle_counts(cur)
        layers.append({"layer": L, "functions": len(cur), "sum": SUM in bc, "minus_sum": neg(SUM) in bc,
                       "difference": DIF in bc, "minus_difference": neg(DIF) in bc})
    B[lagname] = layers
R["B_entry_ticks"] = B

# ------------------------------------------------------------------ C: the gate of three
C = {}
aff = []
for f in itertools.product((0, 1), repeat=4):
    # sign affine: s(f00)+s(f11) == s(f01)+s(f10)
    if sg(f[0]) + sg(f[3]) == sg(f[1]) + sg(f[2]):
        aff.append("".join(map(str, f)))
C["gates_of_two_inputs_with_sign_a_sum_of_multiples_of_input_signs"] = aff   # tables over 00,01,10,11
ok1 = ok2 = ok3 = okd = True; blind = False
for G in range(1, 7):
    by_ans = defaultdict(set)
    for bits in itertools.product((0, 1), repeat=2 * G):
        a = bits[:G]; b = bits[G:]
        n = [nor(x, y) for x, y in zip(a, b)]
        n00 = sum(1 for x, y in zip(a, b) if (x, y) == (0, 0)); n01 = sum(1 for x, y in zip(a, b) if (x, y) == (0, 1))
        n10 = sum(1 for x, y in zip(a, b) if (x, y) == (1, 0)); n11 = sum(1 for x, y in zip(a, b) if (x, y) == (1, 1))
        ok1 &= sc(a) + sc(n) == 2 * n01
        ok2 &= sc(b) + sc(n) == 2 * n10
        ok3 &= sc(a) + sc(b) == 2 * (n00 - n11)
        okd &= sc(a) - sc(b) == 2 * (n01 - n10)
        by_ans[tuple(n)].add(sc(a) - sc(b))
    blind |= any(len(v) > 1 for v in by_ans.values())
C["row_of_gates_of_three"] = {"gates": "1 to 6, every pattern", "first_inputs_with_answers_is_2n01": bool(ok1),
                              "second_inputs_with_answers_is_2n10": bool(ok2), "inputs_together_is_2(n00-n11)": bool(ok3),
                              "difference_is_2(n01-n10)": bool(okd), "answers_alone_leave_the_difference_open": bool(blind)}
# all lossless keeps of two bits: first-order part of the three wires together
INP = [(0, 0), (0, 1), (1, 0), (1, 1)]
kinds = defaultdict(int); examples = {}
nloss = 0
for vals in itertools.product(range(4), repeat=4):
    table = [(nor(*INP[i]), vals[i] >> 1, vals[i] & 1) for i in range(4)]
    if len(set(table)) != 4: continue
    nloss += 1
    tot = [sum(sg(w) for w in table[i]) for i in range(4)]
    cx = Fr(sum(tot[i] * sg(INP[i][0]) for i in range(4)), 4); cy = Fr(sum(tot[i] * sg(INP[i][1]) for i in range(4)), 4)
    key = tuple(sorted((str(cx), str(cy))))
    kinds[key] += 1
    examples.setdefault(key, ["".join(str(table[i][1]) for i in range(4)), "".join(str(table[i][2]) for i in range(4))])
C["lossless_keeps_of_two_bits"] = nloss
C["first_order_of_the_three_wires_together_(coef x, coef y) -> how many keeps"] = {str(k): v for k, v in sorted(kinds.items())}
C["example_keep_wires_(tables over 00,01,10,11)"] = {str(k): v for k, v in sorted(examples.items())}
C["mixed_sign_keeps"] = sum(v for k, v in kinds.items() if Fr(k[0]) * Fr(k[1]) < 0)
R["C_gate_of_three"] = C

# ------------------------------------------------------------------ D: rings of NOTs
Dd = {"sizes": "2 to 9, every start"}
space_ok = True; time_ok = True; odd2 = True; even2 = True; odd1 = set()
for N in range(2, 10):
    for bits in itertools.product((0, 1), repeat=N):
        st = list(bits); stream = []
        for t in range(2 * N):
            stream.append(st[0])
            st = [1 - st[(i - 1) % N] for i in range(N)]
        TE = sum(sg(bits[i]) for i in range(0, N, 2)); TO = sum(sg(bits[i]) for i in range(1, N, 2))
        space_ok &= sc(bits) == TE + TO
        lap1 = sc(stream[:N]); lap2 = sc(stream)
        if N % 2 == 0:
            time_ok &= lap1 == TE - TO
            even2 &= lap2 == 2 * lap1
        else:
            odd2 &= lap2 == 0
            # one lap of an odd ring: alternating sum round the ring from gate 0 backwards
            odd1.add(lap1 == sum((-1) ** t * sg(bits[(-t) % N]) for t in range(N)))
Dd.update(all_gates_at_one_tick_is_TE_plus_TO=bool(space_ok), one_gate_one_lap_even_ring_is_TE_minus_TO=bool(time_ok),
          even_ring_two_laps_is_twice_one_lap=bool(even2), odd_ring_two_laps_is_nought=bool(odd2),
          odd_ring_one_lap_is_alternating_sum_with_a_seam=bool(odd1 == {True}))
# a fed line: A enters at tick 0, B at tick 1, through NOTs only; layer 2 holds A - B
fed = True
for n in (1, 2, 3, 4):
    for bits in itertools.product((0, 1), repeat=2 * n):
        a, b = bits[:n], bits[n:]
        l2 = [nor(nor(x, x), nor(x, x)) for x in a] + [nor(y, y) for y in b]
        l3 = [nor(z, z) for z in l2]
        fed &= sc(l2) == sc(a) - sc(b) and sc(l3) == -(sc(a) - sc(b))
Dd["fed_line_layer2_is_TA_minus_TB_layer3_its_minus"] = bool(fed)
R["D_rings"] = Dd

json.dump(R, open(__file__.replace("run.py", "results.json"), "w"), indent=1)
print(json.dumps(R, indent=1))
