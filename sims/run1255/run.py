"""Run 1255: the gate's heat as the mark (WAL-142). numpy only.

No chance inside the model. The experimenter's choice of settings in the mixed runs of R4 is
numpy default_rng(1255) (fixed seed); nothing else is random.
A tick is a 0, a bit is a 1. NOR hands on a 1 only when two 0s meet.
"""
import json, math
import numpy as np

G = (math.sqrt(5) - 1) / 2          # golden part
R2 = math.sqrt(2) - 1
EPS = 1e-12
OUT = {}


def nor(x, y):
    return ((x == 0) & (y == 0)).astype(np.int8)


def keep_index(x, y):
    """keep3: -1 = none (bit handed on), 0 = (1,0), 1 = (0,1), 2 = (1,1)."""
    k = np.full(len(x), -1, dtype=np.int8)
    k[(x == 1) & (y == 0)] = 0
    k[(x == 0) & (y == 1)] = 1
    k[(x == 1) & (y == 1)] = 2
    return k


def carry_const(x, c0, n):
    """carry stream of a constant amount x from start c0: ones up to t = floor(c0 + t x)."""
    t = np.arange(n + 1, dtype=np.float64)
    f = np.floor(c0 + t * x + EPS)
    return (f[1:] - f[:-1]).astype(np.int8)


def carry_const_exact(p, q, r, n):
    """amount p/q, start r/q, integer arithmetic."""
    t = np.arange(n + 1, dtype=np.int64)
    f = (r + t * p) // q
    return (f[1:] - f[:-1]).astype(np.int8)


def carry(feed, c0=0.0):
    c = c0; out = np.zeros(len(feed), dtype=np.int8)
    for i, f in enumerate(feed):
        if c + f >= 1 - EPS: out[i] = 1; c = c + f - 1
        else: c = c + f
    return out


def overlap(a, d):
    d = d % 1.0
    return max(0.0, a - d) + max(0.0, a + d - 1)


# ---------------- R1 ----------------
def r1():
    res = []
    N = [100, 1000, 10000, 100000, 1000000]
    cases = []
    # same amount, irrational
    for x in [1 - G, 0.3 + 0 * G, 1 / math.sqrt(2) - 0.5 + 0.2]:
        pass
    xs = {"x=1-g (a=g)": 1 - G, "x=sqrt2-1": R2, "x=0.5+sqrt2/10": 0.5 + math.sqrt(2) / 10}
    for name, x in xs.items():
        for sname, d in [("equal", 0.0), ("shift 1/2", 0.5), ("shift 1/3", 1 / 3), ("shift 1/10", 0.1),
                         ("shift g", G), ("shift sqrt2-1", R2), ("shift 0.05*g", 0.05 * G)]:
            cases.append(dict(kind="same amount, irrational", name=name, x=x, y=x, c0=0.0, c1=d % 1.0, start=sname))
    # different amounts, irrational, rationally independent
    for (x, y, nm) in [(1 - G, R2, "x=1-g, y=sqrt2-1"), (0.5 + math.sqrt(2) / 10, 1 - G, "x=0.5+sqrt2/10, y=1-g"),
                       (math.pi - 3, math.e - 2, "x=pi-3, y=e-2")]:
        for sname, (c0, c1) in [("both 0", (0, 0)), ("0 and g", (0, G)), ("0 and 1/2", (0, 0.5))]:
            cases.append(dict(kind="different amounts, irrational", name=nm, x=x, y=y, c0=c0, c1=c1, start=sname))
    # same amount 'nearly': x and x + tiny irrational
    for eps in [1e-3, 1e-5]:
        cases.append(dict(kind="amounts close", name=f"x=1-g, y=1-g+{eps}*sqrt2", x=1 - G, y=1 - G + eps * math.sqrt(2), c0=0, c1=0, start="both 0"))
    for c in cases:
        a, b = 1 - c["x"], 1 - c["y"]
        row = dict(c); row["a"] = a; row["b"] = b; row["ab"] = a * b
        if c["kind"] == "same amount, irrational":
            row["overlap_prediction"] = overlap(a, c["c1"] - c["c0"])
        row["by_N"] = {}
        for n in N:
            s = carry_const(c["x"], c["c0"], n); u = carry_const(c["y"], c["c1"], n)
            h = nor(s, u)
            row["by_N"][n] = dict(bits_out=float(h.mean()), tick_s=float((s == 0).mean()), tick_u=float((u == 0).mean()),
                                  tick_s_err_count=float((s == 0).sum() - n * a), tick_u_err_count=float((u == 0).sum() - n * b))
        res.append(row)
    # rational amounts, exact integers
    rat = []
    for (p1, q1, p2, q2) in [(1, 3, 1, 3), (1, 3, 2, 5), (2, 5, 2, 5), (1, 2, 1, 2), (3, 7, 2, 7)]:
        q = q1 * q2
        for r1_, r2_ in [(0, 0), (0, q // 2), (0, q // 3), (1, 2)]:
            n = 1000 * q
            s = carry_const_exact(p1 * q2, q, r1_, n); u = carry_const_exact(p2 * q1, q, r2_, n)
            h = nor(s, u)
            a = 1 - p1 / q1; b = 1 - p2 / q2
            rat.append(dict(x=f"{p1}/{q1}", y=f"{p2}/{q2}", starts=f"{r1_}/{q}, {r2_}/{q}", a=a, b=b, ab=a * b,
                            bits_out=float(h.mean()), period=q))
    return dict(irrational=res, rational=rat)


# ---------------- R2 ----------------
def r2():
    out = []
    n = 100000
    for nm, x, y, c0, c1 in [("x=y=1/2 linked (equal start)", 0.5, 0.5, 0, 0),
                             ("x=1-g, y=sqrt2-1", 1 - G, R2, 0, 0),
                             ("x=y=1-g, shift g", 1 - G, 1 - G, 0, G),
                             ("x=0.2, y=0.7 (exact as floats)", 0.2, 0.7, 0, 0),
                             ("x=pi-3, y=e-2", math.pi - 3, math.e - 2, 0, 0)]:
        s = carry_const(x, c0, n); u = carry_const(y, c1, n)
        h = nor(s, u); k = keep_index(s, u)
        heat = (k >= 0)
        B = int(h.sum()); H = int(heat.sum())
        N00 = int(((s == 0) & (u == 0)).sum()); M = int((s != u).sum()); N11 = int(((s == 1) & (u == 1)).sum())
        ticks_in = int((s == 0).sum() + (u == 0).sum()); bits_in = int(s.sum() + u.sum())
        ticks_out = n - B
        out.append(dict(case=nm, n=n,
                        heat_iff_tick_out=bool(np.all(heat == (h == 0))),
                        bits_out=B, heat=H, ticks_out=ticks_out, ticks_in=ticks_in, bits_in=bits_in,
                        N00=N00, Nmixed=M, N11=N11,
                        B_plus_H_eq_n=(B + H == n),
                        ticks_in_eq_2B_plus_M=(ticks_in == 2 * B + M),
                        bits_in_eq_2N11_plus_M=(bits_in == 2 * N11 + M),
                        H_eq_M_plus_N11=(H == M + N11),
                        ticks_in_minus_bits_out_minus_heat=ticks_in - B - H,
                        B_minus_N11=B - N11,
                        ticks_lost=ticks_in - ticks_out, bits_gained=B - bits_in,
                        keep_counts={str(i): int((k == i).sum()) for i in (-1, 0, 1, 2)}))
    return out


# ---------------- R3 ----------------
def layers_tree(leaves, K):
    shares = [float(np.mean([(l == 0).mean() for l in leaves]))]
    cur = leaves
    for _ in range(K):
        cur = [nor(cur[2 * i], cur[2 * i + 1]) for i in range(len(cur) // 2)]
        shares.append(float(np.mean([(l == 0).mean() for l in cur])))
    return shares


def unlinked_map(a, K):
    out = [a]
    for _ in range(K):
        a = 1 - a * a; out.append(a)
    return out


def r3():
    n = 200000; K = 10
    res = {}
    for x in [0.5, 1 - G, 0.3, 0.7]:
        a = 1 - x
        leaves = [carry_const(x, (i * G) % 1.0, n) for i in range(2 ** K)]
        res[f"T one amount x={x:.4f}"] = dict(a=a, shares=layers_tree(leaves, K), unlinked=unlinked_map(a, K))
        leaves = [carry_const((x + i * math.sqrt(2) / 100) % 1.0 if i else x, (i * G) % 1.0, n) for i in range(2 ** K)]
        mean_a = float(np.mean([(l == 0).mean() for l in leaves]))
        res[f"T' amounts all different around x={x:.4f}"] = dict(a=mean_a, shares=layers_tree(leaves, K), unlinked=unlinked_map(mean_a, K),
                                                                 note="leaf amounts frac(x + i*sqrt2/100), i = 0..1023, spread over the whole circle")
        # T'' leaves with amounts close together but rationally independent
        leaves = [carry_const(x + (i * G % 1.0) * 1e-3, (i * G) % 1.0, n) for i in range(2 ** K)]
        mean_a = float(np.mean([(l == 0).mean() for l in leaves]))
        res[f"T'' amounts within 1e-3 of x={x:.4f}"] = dict(a=mean_a, shares=layers_tree(leaves, K), unlinked=unlinked_map(mean_a, K))
        for d in [1, 7]:
            z = carry_const(x, 0.0, n); sh = [float((z == 0).mean())]
            for _ in range(K):
                z = nor(z, np.roll(z, d)); sh.append(float((z == 0).mean()))
            res[f"D delay {d} x={x:.4f}"] = dict(a=a, shares=sh, unlinked=unlinked_map(a, K),
                                                 note="np.roll: the first d ticks wrap round (a ring of n ticks)")
    return res


# ---------------- R4 ----------------
A = [0.0, math.pi / 4]; B = [math.pi / 8, 3 * math.pi / 8]
P = np.array([[math.cos(B[y] - A[x]) ** 2 for y in range(2)] for x in range(2)])
EXACT = np.array([[math.cos(2 * (B[y] - A[x])) for y in range(2)] for x in range(2)])
SIGN = np.array([[1, -1], [1, 1]])
PAIRS = [(0, 0), (0, 1), (1, 0), (1, 1)]


def half_counter(n):
    return carry(np.full(n, 0.5))


def run_M(feed, case, p, n):
    """returns A bits, same (1/0/-1 for no mark), answers, keeps."""
    Abits = half_counter(n)
    same = np.full(n, -1, dtype=np.int8); ans = np.zeros(n, dtype=np.int8); keep = np.full(n, -1, dtype=np.int8)
    cu = 0.0; cv = 0.0; prev_in = (0, 0); prev_keep = -1
    for i in range(n):
        if feed == "E":
            if case in ("C3", "C4a", "C4b"): cu = 0.0; cv = 0.0
            if case == "C4b": cu = 0.0 if prev_keep < 0 else (prev_keep + 1) / 4
            u = 1 if cu + p[i] >= 1 - EPS else 0
            v = 1 if cv + (1 - p[i]) >= 1 - EPS else 0
            cu = cu + p[i] - u; cv = cv + (1 - p[i]) - v
            if case == "C4a": u ^= prev_in[0]; v ^= prev_in[1]
            x, y = u, v
        else:  # feed H
            if case in ("C3", "C4a", "C4b"): cu = 0.0
            if case == "C4b": cu = 0.0 if prev_keep < 0 else (prev_keep + 1) / 4
            sbit = 1 if cu + p[i] >= 1 - EPS else 0
            cu = cu + p[i] - sbit
            x, y = int(Abits[i]), sbit
            if case == "C4a": x ^= prev_in[0]; y ^= prev_in[1]
        a_ = 1 if (x == 0 and y == 0) else 0
        k = -1 if a_ == 1 else (0 if (x, y) == (1, 0) else 1 if (x, y) == (0, 1) else 2)
        ans[i] = a_; keep[i] = k
        prev_keep = k; prev_in = (x, y) if k >= 0 else (0, 0)
        # reading the mark
        if case == "C2":
            same[i] = -1  # heat thrown away: only the answer is there
        elif feed == "E":
            same[i] = 1 if k == 0 else 0 if k == 1 else -1
        else:
            # (answer, keep) gives back (A, same); with no keep the input was (0, 0)
            if k == -1: same[i] = 0
            else: same[i] = (x, y)[1] if case != "C4a" else ((x, y)[1])
    return Abits, same, ans, keep


def corr(Abits, same, sel):
    m = sel & (same >= 0)
    if m.sum() == 0: return None, 0
    a = 2 * Abits[m].astype(int) - 1; s = 2 * same[m].astype(int) - 1
    return float(np.mean(s)), int(m.sum())


def r4_fixed(feed, case, n):
    out = {}; Es = {}
    for (x, y) in PAIRS:
        p = np.full(n, P[x, y])
        Ab, same, ans, keep = run_M(feed, case, p, n)
        E, used = corr(Ab, same, np.ones(n, bool))
        Bb = np.where(same == 1, Ab, np.where(same == 0, 1 - Ab, -1))
        out[f"{x}{y}"] = dict(E=E, marked=used, answers_bits=int(ans.sum()),
                              keeps={str(i): int((keep == i).sum()) for i in (-1, 0, 1, 2)},
                              A_share=float(Ab.mean()), B_share=(float((Bb[Bb >= 0]).mean()) if (Bb >= 0).any() else None))
        Es[(x, y)] = E
    S = None if any(v is None for v in Es.values()) else float(sum(SIGN[x, y] * Es[(x, y)] for (x, y) in PAIRS))
    maxerr = None if S is None else float(max(abs(Es[k] - EXACT[k]) for k in PAIRS))
    return dict(S=S, maxEerr=maxerr, pairs=out)


def r4_mixed(feed, case, n, seed=1255):
    rng = np.random.default_rng(seed)
    xs = rng.integers(0, 2, n); ys = rng.integers(0, 2, n)
    p = P[xs, ys]
    Ab, same, ans, keep = run_M(feed, case, p, n)
    Bb = np.where(same == 1, Ab, np.where(same == 0, 1 - Ab, -1))
    Es = {}; single = {}
    for (x, y) in PAIRS:
        sel = (xs == x) & (ys == y)
        Es[(x, y)] = corr(Ab, same, sel)[0]
    for y in range(2):
        for x in range(2):
            sel = (xs == x) & (ys == y) & (Bb >= 0)
            single[f"B share, own b{y}, far a{x}"] = float(Bb[sel].mean()) if sel.any() else None
            sel = (xs == x) & (ys == y)
            single[f"A share, own a{x}, far b{y}"] = float(Ab[sel].mean())
    S = None if any(v is None for v in Es.values()) else float(sum(SIGN[x, y] * Es[(x, y)] for (x, y) in PAIRS))
    maxerr = None if S is None else float(max(abs(Es[k] - EXACT[k]) for k in PAIRS))
    return dict(S=S, maxEerr=maxerr, E={f"{k[0]}{k[1]}": v for k, v in Es.items()},
                marked=int((same >= 0).sum()), answers_bits=int(ans.sum()),
                keeps={str(i): int((keep == i).sum()) for i in (-1, 0, 1, 2)}, single=single)


def r4():
    res = {}
    for feed in ["E", "H"]:
        for case in ["C1", "C2", "C3", "C4a", "C4b"]:
            key = f"feed {feed} {case}"
            res[key] = dict(fixed={n: r4_fixed(feed, case, n) for n in [8, 100, 1000, 10000, 100000]},
                            mixed={n: r4_mixed(feed, case, n) for n in [1000, 100000]})
    # reference: 1252's K (one counter kept, A half counter): same bits as feed H C1 by construction
    return res


if __name__ == "__main__":
    OUT["R1"] = r1()
    OUT["R2"] = r2()
    OUT["R3"] = r3()
    OUT["R4"] = r4()
    json.dump(OUT, open(__file__.replace("run.py", "results.json"), "w"), indent=1, default=str)
    print("done")
