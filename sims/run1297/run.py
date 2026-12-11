"""Run 1297: copies, growth and skies. Exact integer counting. Seed 1297 only for choosing which gates to sample."""
import json, math, random, sys, statistics

random.seed(1297)

class W:
    """wiring: start element, fwd(x,t)->list of children elements, par(x,t)->candidate parents at layer t-1."""
    def __init__(s, name, start, fwd, par, Tmax, note=""):
        s.name, s.start, s.fwd, s.par, s.Tmax, s.note = name, start, fwd, par, Tmax, note

def grow(w, T):
    L = [{w.start}]
    for t in range(T):
        n = set()
        for x in L[-1]:
            n.update(w.fwd(x, t))
        L.append(n)
    return L

def cone(w, L, x, T):
    """sizes of cone layers P_T..P_0 as list indexed by layer"""
    P = [None] * (T + 1)
    cur = {x}; P[T] = cur
    for t in range(T, 0, -1):
        nxt = set()
        for y in cur:
            for p in w.par(y, t):
                if p in L[t - 1]:
                    nxt.add(p)
        cur = nxt; P[t - 1] = cur
    return P

def depth_of(P, L):
    d = 0
    for t in range(len(L)):
        if len(P[t]) == len(L[t]): d = t
        else: break
    return d

def analyse(w, T, nsample=300, exhaustive_limit=3000):
    L = grow(w, T)
    sizes = [len(l) for l in L]
    out = {"T": T, "sizes": sizes}
    # overlap of the plain element graph: element in two layers?
    seen = {}; overl = 0
    for t, l in enumerate(L):
        for x in l:
            if x in seen and seen[x] != t: overl += 1
            seen[x] = t
    out["elements_in_two_or_more_layers"] = overl   # counted over (element, later layer) pairs
    out["layered_as_plain_element_graph"] = (overl == 0)
    out["free_like_sizes_2^t"] = all(sizes[t] == 2 ** t for t in range(T + 1))
    ratio = sizes[T] / sizes[T - 1] if sizes[T - 1] else None
    lam = max(ratio, 1.0)
    out["last_ratio"] = ratio
    out["bound_T_over_1_plus_log2_lambda"] = T / (1 + math.log2(lam))
    out["exact_count_bound"] = max(t for t in range(T + 1) if sizes[t] <= 2 ** (T - t))
    gates = sorted(L[T], key=repr)
    exh = len(gates) <= exhaustive_limit
    if not exh: gates = random.sample(gates, nsample)
    best = None; ds = []
    for g in gates:
        P = cone(w, L, g, T)
        d = depth_of(P, L)
        ds.append(d)
        if best is None or d > best[0]: best = (d, g, P)
    out["gates_checked"] = len(ds); out["exhaustive_over_layer_T"] = exh
    out["depth_min"], out["depth_median"], out["depth_max"] = min(ds), statistics.median(ds), max(ds)
    d, g, P = best
    out["best_gate_share_profile"] = [round(len(P[t]) / len(L[t]), 4) for t in range(T + 1)]
    out["best_gate_cone_total"] = sum(len(p) for p in P)
    out["layers_total"] = sum(sizes)
    # copies check: size of the part below sampled gates vs whole, for k up to K
    return out, L

def copies_check(w, L, K=6, nsamp=20):
    """part below (g,s): forward sizes of its layers k=0..K from g, compared with whole layer sizes
    (equal expected for left-cancellative monoid wiring with steps independent of s; screw: after axis renaming)."""
    res = []
    whole = [len(l) for l in L[:K + 1]]
    ok = True
    allg = [(s, x) for s in range(1, len(L) - K) for x in L[s]]
    random.shuffle(allg)
    for s, x in allg[:nsamp]:
        cur = {x}; sz = [1]
        for k in range(K):
            n = set()
            for y in cur: n.update(w.fwd(y, s + k))
            cur = n; sz.append(len(n))
        if sz != whole: ok = False; res.append((s, sz))
    return {"all_sampled_equal_whole": ok, "whole": whole, "mismatches": res[:3], "sampled": min(nsamp, len(allg))}

# --------------------------------------------------------------- wirings
def free():
    return W("free monoid (binary tree)", (), lambda x, t: [x + (0,), x + (1,)], lambda x, t: [x[:-1]] if x else [], 14)

def z2():
    return W("Z^2 steps (1,0),(0,1)", (0, 0), lambda x, t: [(x[0] + 1, x[1]), (x[0], x[1] + 1)],
             lambda x, t: [(x[0] - 1, x[1]), (x[0], x[1] - 1)], 40)

def bs(p, T):
    # element (m,b): z -> m z + b, right multiplication: x*a = (m, b+m), x*t = (p m, b)   (a: z+1, t: p z)
    return W(f"BS(1,{p}) a: x+1, t: {p}x", (1, 0), lambda x, t: [(x[0], x[1] + x[0]), (p * x[0], x[1])],
             lambda x, t: ([(x[0], x[1] - x[0])] + ([(x[0] // p, x[1])] if x[0] % p == 0 else [])), T)

def heis():
    f = lambda x, t: [(x[0] + 1, x[1], x[2]), (x[0], x[1] + 1, x[2] + x[0])]
    p = lambda x, t: [(x[0] - 1, x[1], x[2]), (x[0], x[1] - 1, x[2] - x[0])]
    return W("Heisenberg group, steps x, y", (0, 0, 0), f, p, 30)

def lamp_t_at():
    # (lamps bitmask, pos): a toggles lamp at pos, t moves pos+1
    f = lambda x, t: [(x[0], x[1] + 1), (x[0] ^ (1 << x[1]), x[1] + 1)]
    def p(x, t):
        m, q = x
        if q == 0: return []
        return [(m, q - 1), (m ^ (1 << (q - 1)), q - 1)]
    return W("lamplighter Z2 wr Z, steps t and at", (0, 0), f, p, 14)

def lamp_a_t():
    # positions can drift only forward here (steps a, t, no t^-1 in monoid), positions >= 0
    f = lambda x, t: [(x[0] ^ (1 << x[1]), x[1]), (x[0], x[1] + 1)]
    def p(x, t):
        m, q = x
        out = [(m ^ (1 << q), q)]
        if q > 0: out.append((m, q - 1))
        return out
    return W("lamplighter Z2 wr Z, steps a and t", (0, 0), f, p, 20)

def mat_norm_psl(M):
    a, b, c, d = M
    for v in (a, b, c, d):
        if v != 0:
            if v < 0: return (-a, -b, -c, -d)
            break
    return M

def mm(M, N):
    a, b, c, d = M; e, f, g, h = N
    return (a * e + b * g, a * f + b * h, c * e + d * g, c * f + d * h)

def inv(M):
    a, b, c, d = M
    return (d, -b, -c, a)

def sl2(name, A, B, psl, T):
    nm = mat_norm_psl if psl else (lambda M: M)
    Ai, Bi = inv(A), inv(B)
    f = lambda x, t: [nm(mm(x, A)), nm(mm(x, B))]
    p = lambda x, t: [nm(mm(x, Ai)), nm(mm(x, Bi))]
    return W(name, (1, 0, 0, 1), f, p, T)

def sl2mod(name, A, B, q, T):
    r = lambda M: tuple(v % q for v in M)
    Ai, Bi = inv(A), inv(B)
    f = lambda x, t: [r(mm(x, A)), r(mm(x, B))]
    p = lambda x, t: [r(mm(x, Ai)), r(mm(x, Bi))]
    return W(name, (1, 0, 0, 1), f, p, T)

def screw():
    def e(k): return tuple(1 if i == k else 0 for i in range(3))
    def add(x, v): return tuple(a + b for a, b in zip(x, v))
    def sub(x, v): return tuple(a - b for a, b in zip(x, v))
    f = lambda x, t: [x, add(x, e(t % 3))]
    # parents at layer t-1 -> t: step used is layer t-1's axis
    p = lambda x, t: [x, sub(x, e((t - 1) % 3))]
    return W("screw (Z^3, steps 0 and e_(t mod 3))", (0, 0, 0), f, p, 36)

S = (0, -1, 1, 0); T_ = (1, 1, 0, 1); TL = (1, 0, 1, 1)
ST = mm(S, T_); ST2 = mm(S, mm(T_, T_))
wirings = [free(), z2(), bs(2, 20), bs(3, 15), heis(), lamp_t_at(), lamp_a_t(),
           sl2("PSL(2,Z) steps T=[[1,1],[0,1]] and ST=[[0,-1],[1,1]] (ST has order 3)", T_, ST, True, 20),
           sl2("PSL(2,Z) steps ST and ST^2", ST, ST2, True, 20),
           sl2("SL(2,Z) Sanov steps [[1,1],[0,1]],[[1,0],[1,1]] (free monoid)", T_, TL, False, 18),
           sl2mod("SL(2,7) Sanov steps mod 7 (finite)", T_, TL, 7, 20),
           screw()]

results = {}
for w in wirings:
    print("==", w.name, flush=True)
    Tmax = w.Tmax
    Ls = grow(w, Tmax)
    sizes = [len(l) for l in Ls]
    series = []
    for T in range(4, Tmax + 1, 1 if Tmax <= 14 else (2 if Tmax <= 24 else 4)):
        r, L = analyse(w, T, nsample=200 if T > 14 else 300)
        # keep compact
        series.append({k: r[k] for k in ("T", "last_ratio", "bound_T_over_1_plus_log2_lambda", "exact_count_bound", "depth_min", "depth_median", "depth_max", "gates_checked", "exhaustive_over_layer_T", "best_gate_cone_total", "layers_total")})
        print(T, sizes[T], round(r["last_ratio"], 3), "depth", r["depth_min"], r["depth_median"], r["depth_max"], "bound", round(r["bound_T_over_1_plus_log2_lambda"], 2), "exact", r["exact_count_bound"], flush=True)
        final = r
    cc = copies_check(w, Ls, K=6 if Tmax > 8 else 4)
    results[w.name] = {"layer_sizes": sizes, "series": series,
                       "elements_in_two_or_more_layers_at_Tmax": final["elements_in_two_or_more_layers"],
                       "layered_as_plain_element_graph": final["layered_as_plain_element_graph"],
                       "sizes_equal_2^t": final["free_like_sizes_2^t"],
                       "profile_deepest_gate_at_Tmax": final["best_gate_share_profile"],
                       "copies_check": cc}
    print("copies", cc["all_sampled_equal_whole"], "overlap", final["elements_in_two_or_more_layers"], flush=True)

json.dump(results, open("results.json", "w"), indent=1)
