"""Run 1820: per-tick frame increments e_t = <W^t a, phi> of the 240 roots; empty (0) or carries a bit (+-1)."""
import json, os, sys, itertools
from collections import Counter, defaultdict
from fractions import Fraction as F
sys.path.insert(0, "<local-path>")
import lib_hinge as lh
stack, e8, ip = lh.stack, lh.e8, lh.ip
OUT = os.path.dirname(os.path.abspath(__file__))
C9 = stack.C9
EDGES = [(0, 2), (2, 3), (3, 1), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8)]
ROOTS = lh.ROOTS
def order_of(bits):
    succ = defaultdict(list); indeg = [0]*9
    for (a, b), s in zip(EDGES, bits):
        x, y = (a, b) if s else (b, a); succ[x].append(y); indeg[y] += 1
    av = [i for i in range(9) if indeg[i] == 0]; out = []
    while av:
        i = av.pop(0); out.append(i)
        for j in succ[i]:
            indeg[j] -= 1
            if indeg[j] == 0: av.append(j)
    return out
def tick_cols(order):
    cols = []
    for k in range(9):
        v = tuple(int(i == k) for i in range(9))
        for idx in order: v = stack.mirror(C9, idx, v)
        cols.append(v)
    return cols
def apply_cols(cols, v):
    return tuple(sum(cols[k][i]*v[k] for k in range(9)) for i in range(9))
MATTER = set(lh.NAME_MAP)
CLASS = {a: lh.classify_root(a) for a in ROOTS}
# theta: highest root (max coordinate sum)
THETA = max(ROOTS, key=lambda r: (sum(r), r))
ORDER_HUB = [3, 1, 2, 4, 0, 5, 6, 7, 8]
FAMN = ("e", "e^c", "nu", "nu^c", "u", "u^c", "d", "d^c")
def name_of(a):
    return lh.NAME_MAP[a] if a in MATTER else None

def analyse(bits):
    order = order_of(bits); cols = tick_cols(order)
    Wc = []; phi = []
    for j in range(8):
        t = apply_cols(cols, stack.of_pair(tuple(int(i == j) for i in range(8)), 0))
        Wc.append(stack.w_of(t)); phi.append(stack.frame_of(t))
    W = lambda a: tuple(sum(Wc[j][i]*a[j] for j in range(8)) for i in range(8))
    ph = lambda a: sum(phi[j]*a[j] for j in range(8))
    pv = lh.solve_cartan([F(x) for x in phi])   # <a, pv> = ph(a)
    assert all(ip(a, pv) == ph(a) for a in ROOTS)
    word = {}; orbit = {}; per = {}
    for a in ROOTS:
        cur = a; w = []; seq = []
        for t in range(30):
            w.append(ph(cur)); seq.append(cur); cur = W(cur)
        assert cur == a
        word[a] = tuple(w); per[a] = next(p for p in range(1, 31) if 30 % p == 0 and seq[p % 30] == a if p == 30 or True) if False else None
        orbit[a] = seq
    return order, pv, word, orbit, W, ph

def shares(w):
    n0 = sum(1 for x in w if x == 0); np_ = sum(1 for x in w if x > 0); nm = sum(1 for x in w if x < 0)
    n2 = sum(1 for x in w if abs(x) == 2)
    return n0, np_, nm, n2

def cyc_words(word, orbit):
    seen = set(); out = []
    for a in ROOTS:
        if a in seen: continue
        seq = orbit[a]
        # cycle = distinct roots in the orbit
        cyc = []
        for r in seq:
            if r in cyc: break
            cyc.append(r)
        seen.update(cyc)
        L = len(cyc)
        w = tuple(word[a][:L]) if True else None
        # word around the ring: e_t of ring element t (period L); check 30-day word = L-fold repeat
        assert word[a] == tuple(word[a][:L])*(30//L)
        out.append((L, w, cyc))
    return out
def canon(w):
    n = len(w); return min(w[i:]+w[:i] for i in range(n))

def invariants(bits):
    order, pv, word, orbit, W, ph = analyse(bits)
    # per-tick counts of e at tick 0 (W permutes roots, same at all ticks)
    tickc = Counter(word[a][0] for a in ROOTS)
    tickc_all = [dict(sorted(Counter(word[a][t] for a in ROOTS).items())) for t in range(30)]
    assert all(c == tickc_all[0] for c in tickc_all)
    cw = cyc_words(word, orbit)
    ms = tuple(sorted((L, canon(w)) for L, w, c in cw))
    hist = Counter(shares(word[a])[:4] for a in ROOTS)
    ft = Counter(sum(word[a]) for a in ROOTS)
    return pv, dict(sorted(tickc.items())), ms, hist, ft, (order, word, orbit, cw)

def main():
    inv = {}
    for bits in itertools.product((0, 1), repeat=8):
        pv, tc, ms, hist, ft, aux = invariants(bits)
        inv[bits] = (pv, tc, ms, hist, ft, aux)
    hub_bits = tuple(int({x: i for i, x in enumerate(ORDER_HUB)}[a] < {x: i for i, x in enumerate(ORDER_HUB)}[b]) for a, b in EDGES)
    pv, tc, ms, hist, ft, (order, word, orbit, cw) = inv[hub_bits]
    R = {"hub_bits": hub_bits, "hub_order": order, "THETA": THETA}
    R["phi_vec"] = [str(x) for x in pv]
    R["phi_is_root"] = tuple(int(x) for x in pv) in e8.ROOTSET if all(x.denominator == 1 for x in pv) else False
    R["phi_norm"] = str(ip(pv, pv))
    R["phi_eq_theta"] = tuple(pv) == tuple(F(x) for x in THETA); R["phi_eq_minus_theta"] = tuple(pv) == tuple(F(-x) for x in THETA)
    R["tick_counts_hub"] = tc
    R["values_hub"] = sorted({x for w in word.values() for x in w})
    R["N_hist_hub (N0,N+,N-,N2:roots)"] = {str(k): v for k, v in sorted(hist.items())}
    R["f_hist_hub"] = dict(sorted(ft.items()))
    # shares (a,o) unsigned
    ao = Counter((F(shares(word[a])[0], 30), F(30 - shares(word[a])[0], 30)) for a in ROOTS)
    R["ao_hist_hub"] = {f"a={k[0]} o={k[1]}": v for k, v in sorted(ao.items())}
    prod = [F(shares(word[a])[0], 30) * (1 - F(shares(word[a])[0], 30)) for a in ROOTS]
    R["mean_ao_all"] = str(sum(prod) / 240); R["mean_ao_all_float"] = float(sum(prod) / 240)
    R["any_ao_2_9"] = sum(1 for x in prod if x == F(2, 9))
    third = [a for a in ROOTS if shares(word[a])[0] in (10, 20)]
    R["roots_with_a_1_3_or_2_3"] = [(a, CLASS[a], name_of(a), shares(word[a])[:4], f"{sum(word[a])}") for a in third]
    # classes
    byclass = defaultdict(list)
    for a in ROOTS:
        c = CLASS[a]; k = "matter" if c.startswith("matter(") else c
        byclass[k].append(a)
    cls = {}
    for k, rs in byclass.items():
        n0s = [shares(word[a])[0] for a in rs]
        mean_a = F(sum(n0s), 30*len(rs))
        cls[k] = {"n": len(rs), "N0_hist": dict(sorted(Counter(n0s).items())), "mean_a": str(mean_a),
                  "mean_a_times_o_of_means": str(mean_a*(1-mean_a)),
                  "mean_of_a_times_o": str(sum(F(n,30)*(1-F(n,30)) for n in n0s)/len(rs))}
    R["classes_hub"] = cls
    # subsets
    def sub(rs):
        n0s = [shares(word[a])[0] for a in rs]
        ma = F(sum(n0s), 30*len(rs))
        return {"n": len(rs), "mean_a": str(ma), "mean_o": str(1-ma), "N0_hist": dict(sorted(Counter(n0s).items())),
                "mean_a_o_product": str(sum(F(n,30)*(1-F(n,30)) for n in n0s)/len(rs))}
    R["matter128"] = sub([a for a in ROOTS if a in MATTER])
    R["nonmatter112"] = sub([a for a in ROOTS if a not in MATTER])
    cp = defaultdict(list)
    for a in MATTER: cp[abs(lh.NAME_MAP[a][1])].append(a)
    R["copies"] = {}
    for c, rs in sorted(cp.items()):
        d = sub(rs)
        d["f_hist"] = dict(sorted(Counter(sum(word[a]) for a in rs).items()))
        d["f_mean"] = str(F(sum(sum(word[a]) for a in rs), len(rs)))
        # per-tick (at a fixed tick) shares of the set moved: for t in 0..29
        d["moved_share_by_tick"] = [str(F(sum(1 for a in rs if word[a][t] != 0), len(rs))) for t in range(30)]
        R["copies"][str(c)] = d
    fam = {}
    for nm in ("e", "e^c", "nu", "nu^c"):
        for c in (1, 2, 3, 4):
            r = lh.copy_member(nm, c)
            fam[f"{nm}[{c}]"] = {"f": sum(word[r]), "word": list(word[r]), "N": shares(word[r])}
    R["lepton_family"] = fam
    R["simple_roots"] = {str(i): {"word": list(word[e8.node(i)]), "N": shares(word[e8.node(i)])} for i in range(8)}
    R["simple_roots_moved_share_by_tick"] = [str(F(sum(1 for i in range(8) if word[e8.node(i)][t] != 0), 8)) for t in range(30)]
    # cycles
    cwl = []
    for L, w, c in cw:
        cwl.append({"len": L, "word": "".join({-2:"M",-1:"-",0:"0",1:"+",2:"P"}[x] for x in w), "sum": sum(w),
                    "kinds": dict(Counter(("matter" if x in MATTER else CLASS[x]) for x in c))})
    R["cycles_hub"] = sorted(cwl, key=lambda d: (d["len"], d["word"]))
    R["distinct_cycle_words_hub"] = sorted({(d["len"], canon(tuple(d["word"]))) for d in cwl})
    # first three ticks, electron family and tau-related: copies of e, e^c
    # per-cycle shares
    cs = Counter()
    for d in cwl:
        w = d["word"]; n0 = w.count("0"); cs[(d["len"], F(n0, d["len"]))] += 1
    R["cycle_share_hist"] = {f"len {k[0]} a={k[1]}": v for k, v in sorted(cs.items())}
    R["cycle_share_product_2_9"] = [f"len {k[0]} a={k[1]}" for k in cs if k[1]*(1-k[1]) == F(2, 9)]
    # all 256
    base = inv[hub_bits]
    R["all256"] = {
        "tick_counts_same": all(v[1] == base[1] for v in inv.values()),
        "cycle_word_multiset_same": all(v[2] == base[2] for v in inv.values()),
        "N_hist_same": all(v[3] == base[3] for v in inv.values()),
        "f_hist_same": all(v[4] == base[4] for v in inv.values()),
        "distinct_cycle_word_multisets": len({v[2] for v in inv.values()}),
        "distinct_N_hist": len({tuple(sorted(v[3].items())) for v in inv.values()}),
        "phi_is_root_all": all(all(x.denominator == 1 for x in v[0]) and tuple(int(x) for x in v[0]) in e8.ROOTSET for v in inv.values()),
        "phi_distinct": len({tuple(v[0]) for v in inv.values()}),
    }
    # does label-dependent stuff vary: mean a over matter per order
    mv = Counter()
    for bits, v in inv.items():
        word_b = v[5][1]
        n0 = sum(shares(word_b[a])[0] for a in ROOTS if a in MATTER)
        mv[F(n0, 30*128)] += 1
    R["all256"]["matter_mean_a_values"] = {str(k): c for k, c in sorted(mv.items())}
    # which roots have a=1/3 or 2/3 across orders: count
    cnt = Counter()
    for bits, v in inv.items():
        word_b = v[5][1]
        cnt[sum(1 for a in ROOTS if shares(word_b[a])[0] in (10, 20))] += 1
    R["all256"]["roots_with_a_third_count_hist"] = dict(sorted(cnt.items()))
    # phi vs theta: f(phi), f(theta) under hub tick (invariant of phi modulo the image of 1-W is <phi,b>)
    order_h, pv_h, word_h, orbit_h, W_h, ph_h = analyse(hub_bits)
    fvals = {a: sum(word_h[a]) for a in ROOTS}
    R["phi_vs_theta"] = {"f(phi)": fvals[tuple(int(x) for x in pv_h)], "f(theta)": fvals[THETA], "f(-theta)": fvals[tuple(-x for x in THETA)],
                         "phi_minus_theta": [int(x) - y for x, y in zip(pv_h, THETA)]}
    # copies uniform ticks over all orders
    uni = Counter()
    for bits, v in inv.items():
        word_b = v[5][1]
        k = 0
        for c, rs in sorted(cp.items()):
            for t in range(30):
                m = sum(1 for a in rs if word_b[a][t] != 0)
                if m in (0, len(rs)): k += 1
        uni[k] += 1
    R["all256"]["copy_uniform_(copy,tick)_pairs_hist"] = dict(sorted(uni.items()))
    # class of the 6 third-share roots over orders
    tk = Counter()
    for bits, v in inv.items():
        word_b = v[5][1]
        tk[tuple(sorted(("matter" if a in MATTER else CLASS[a]) for a in ROOTS if shares(word_b[a])[0] in (10,20)))] += 1
    R["all256"]["third_roots_kinds"] = {str(k): c for k, c in tk.items()}
    json.dump(R, open(os.path.join(OUT, "results.json"), "w"), indent=1, default=str)
    for k, v in R.items():
        if k not in ("cycles_hub",): print(k, ":", v)
main()
