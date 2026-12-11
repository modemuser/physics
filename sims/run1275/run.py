"""Run 1275: the seam between the gate's NOR form and its NAND form. numpy only, exact, no chance."""
import json, time
from collections import Counter
import numpy as np

PI = [1, 2, 0]          # new slot j takes old slot PI[j]: p from q, q from r, r from p
SH = [-1, 1, -1]        # wire in slot j moves SH[j] places
NOR = lambda p, q: 1 - (p | q)
NAND = lambda p, q: 1 - (p & q)
AND = lambda p, q: p & q
OR = lambda p, q: p | q
FORMS = {"NOR": NOR, "NAND": NAND, "AND": AND, "OR": OR}

# ---------------- exhaustive rings: state bit 3i+j
def machine(N, gs):
    S = 1 << (3 * N)
    xs = np.arange(S, dtype=np.uint32)
    b = [[((xs >> np.uint32(3 * i + j)) & np.uint32(1)).astype(np.uint8) for j in range(3)] for i in range(N)]
    gw = [[b[i][0], b[i][1], b[i][2] ^ gs[i](b[i][0], b[i][1]).astype(np.uint8)] for i in range(N)]
    out = np.zeros(S, dtype=np.uint32)
    for i in range(N):
        for j in range(3):
            src = (i - SH[j]) % N
            out |= gw[src][PI[j]].astype(np.uint32) << np.uint32(3 * i + j)
    return out.astype(np.int64)

def cycle_type(F):
    m = np.arange(len(F), dtype=np.int64); p = F.copy()
    while True:
        m2 = np.minimum(m, m[p])
        if (m2 == m).all(): break
        m = m2; p = p[p]
    cnt = np.bincount(m, minlength=len(F)); lens = cnt[cnt > 0]
    return dict(sorted(Counter(lens.tolist()).items()))

def stretch_gs(N, k):
    return [NAND if i < k else NOR for i in range(N)]

out = {}
t0 = time.time()
ring = {}
for N in range(1, 8):
    for k in range(0, N + 1):
        F = machine(N, stretch_gs(N, k))
        bij = len(np.unique(F)) == len(F)
        fixed = np.nonzero(F == np.arange(len(F)))[0].tolist()
        allones = (1 << (3 * N)) - 1
        # period of the empty start
        x = 0; per = None
        for t in range(1, 1 << 16):
            x = int(F[x])
            if x == 0: per = t; break
        ring[f"{N},{k}"] = {"bijective": bool(bij), "n_fixed": len(fixed), "fixed": fixed[:20],
                           "allones_fixed": allones in fixed, "empty_period": per,
                           "cycle_type": cycle_type(F) if N <= 6 else None}
    print("ring N", N, "t=%.0fs" % (time.time() - t0), flush=True)
out["rings_contiguous"] = ring
# every subset of places, N <= 5: bijective?
sub = {}
for N in range(1, 6):
    ok = True
    for mask in range(1 << N):
        gs = [NAND if (mask >> i) & 1 else NOR for i in range(N)]
        F = machine(N, gs)
        ok &= len(np.unique(F)) == len(F)
    sub[N] = bool(ok)
out["rings_every_subset_bijective"] = sub
print("subsets", sub, flush=True)

# ---------------- S5: fixed relabellings to a one-class machine
def relabel_search(N, k, target):
    Fa = machine(N, stretch_gs(N, k)); Fb = machine(N, [FORMS[target]] * N)
    S = 1 << (3 * N); s = np.arange(S, dtype=np.int64)
    cand = s[(Fa[s] ^ s) == Fb[0]]
    found = []
    xs = np.arange(S, dtype=np.int64)
    for sv in cand:
        if (Fa[xs ^ sv] ^ sv == Fb).all(): found.append(int(sv))
    return len(cand), found

rel = {}
for N in range(2, 7):
    for k in range(1, N):
        for tg in FORMS:
            nc, f = relabel_search(N, k, tg)
            rel[f"{N},{k},{tg}"] = {"passing_filter": int(nc), "found": f}
    print("relabel N", N, "t=%.0fs" % (time.time() - t0), flush=True)
out["relabel_to_one_class"] = rel

# ---------------- open line
def run_line(L, kinds, x0, T, flip=None):
    """kinds: uint8 array, 1 = NAND. Returns written values W[t, i] for t = 0..T-1 (r after the gate at tick t)."""
    x = x0.copy()
    if flip is not None: x[flip[0], flip[1]] ^= 1
    W = np.zeros((T, L), dtype=np.uint8)
    for t in range(T):
        p, q, r = x[:, 0], x[:, 1], x[:, 2]
        g = np.where(kinds == 1, 1 - (p & q), 1 - (p | q)).astype(np.uint8)
        r2 = r ^ g
        W[t] = r2
        gw = [p, q, r2]
        x = np.stack([np.roll(gw[PI[j]], SH[j]) for j in range(3)], axis=1)
    return W, x

def uniform_written(kind, T, start):
    """written stream of one place in a uniform machine from a uniform start (place-local)."""
    w = np.array(start, dtype=np.uint8); res = []
    for t in range(T):
        p, q, r = w
        g = (1 - (p & q)) if kind == 1 else (1 - (p | q))
        r2 = r ^ g; res.append(int(r2))
        gw = [p, q, r2]; w = np.array([gw[PI[j]] for j in range(3)], dtype=np.uint8)
    return np.array(res, dtype=np.uint8)

def period_of(s):
    n = len(s)
    for P in range(1, n // 3):
        if (s[P:] == s[:-P]).all(): return P
    return None

T = 4096
line = {}
for sea, isl in [(0, 1), (1, 0)]:      # sea NOR with NAND stretch, and the mirror
    for w in [1, 2, 3, 4, 8, 16]:
        L = w + 2 * T + 64
        a = T + 32
        kinds = np.full(L, sea, dtype=np.uint8); kinds[a:a + w] = isl
        W, _ = run_line(L, kinds, np.zeros((L, 3), dtype=np.uint8), T)
        bg = np.zeros((T, L), dtype=np.uint8)
        bg[:, :] = uniform_written(sea, T, (0, 0, 0))[:, None]
        bg[:, a:a + w] = uniform_written(isl, T, (0, 0, 0))[:, None]
        D = W != bg
        edges = []
        for t in [64, 256, 1024, 2048, 4095]:
            idx = np.nonzero(D[t])[0]
            edges.append([t, int(idx.min() - a) if len(idx) else None, int(idx.max() - (a + w - 1)) if len(idx) else None])
        # streams at single places outside: last 1024 ticks
        st = {}
        for d in [-200, -50, -10, -1, 1, 10, 50, 200]:
            i = a - 1 + d + 1 if d < 0 else a + w - 1 + d
            s = W[T - 1024:, i]
            st[str(d)] = {"share_ones": [int(s.sum()), 1024], "period_last1024": period_of(s),
                          "differs_from_own_clock_last1024": int(D[T - 1024:, i].sum())}
        # inside the stretch
        s = W[T - 1024:, a]; st["inside0"] = {"share_ones": [int(s.sum()), 1024], "period_last1024": period_of(s)}
        # whole stirred region at the end: share of ones among places that differ
        idx = np.nonzero(D[T - 1])[0]
        reg = W[T - 1024:, idx.min():idx.max() + 1] if len(idx) else None
        line[f"sea={'NAND' if sea else 'NOR'},w={w}"] = {
            "edges_left_right_from_stretch": edges,
            "region_share_last1024": [int(reg.sum()), int(reg.size)] if reg is not None else None,
            "streams": st}
    print("line", sea, "t=%.0fs" % (time.time() - t0), flush=True)
out["line_empty_start"] = line

# also all-bits start: still?
L = 200; kinds = np.zeros(L, dtype=np.uint8); kinds[90:100] = 1
W, xT = run_line(L, kinds, np.ones((L, 3), dtype=np.uint8), 300)
out["line_allbits_still"] = bool((xT == 1).all() and (W == 1).all())

# ---------------- S4: one flip, two backgrounds
s4 = {}
T4 = 2048
for bgname, x0v in [("allbits", 1), ("empty", 0)]:
    for w in [4, 16]:
        for d in [5, 20]:
            for slot in [0, 1, 2]:
                L = w + 2 * T4 + 64; a = T4 + 32
                kinds = np.zeros(L, dtype=np.uint8); kinds[a:a + w] = 1
                x0 = np.full((L, 3), x0v, dtype=np.uint8)
                for side in ["left", "right"]:
                    pos = a - d if side == "left" else a + w - 1 + d
                    W0, _ = run_line(L, kinds, x0, T4)
                    W1, _ = run_line(L, kinds, x0, T4, flip=(pos, slot))
                    D = W0 != W1
                    hit = np.nonzero(D.any(axis=0))[0]
                    first_in = None; first_far = None
                    ins = D[:, a:a + w].any(axis=1)
                    if ins.any(): first_in = int(np.argmax(ins))
                    far = D[:, :a].any(axis=1) if side == "right" else D[:, a + w:].any(axis=1)
                    if far.any(): first_far = int(np.argmax(far))
                    rows = []
                    for t in [0, 10, 50, 200, 1000, T4 - 1]:
                        idx = np.nonzero(D[t])[0]
                        rows.append([t, int(idx.min() - a) if len(idx) else None, int(idx.max() - a) if len(idx) else None, int(len(idx))])
                    s4[f"{bgname},w={w},d={d},slot={slot},{side}"] = {
                        "first_tick_inside_stretch": first_in, "first_tick_beyond_stretch": first_far,
                        "diff_rows_[t,min-a,max-a,count]": rows,
                        "ever_differs_span": [int(hit.min() - a), int(hit.max() - a)] if len(hit) else None}
    print("s4", bgname, "t=%.0fs" % (time.time() - t0), flush=True)
out["one_flip"] = s4

# ---------------- S6: counts per side, two labellings, empty start, w = 16
w = 16; L = w + 2 * 1024 + 64; a = 1024 + 32
kinds = np.zeros(L, dtype=np.uint8); kinds[a:a + w] = 1
x = np.zeros((L, 3), dtype=np.uint8); rows = []
for t in range(1025):
    if t in (0, 1, 2, 3, 4, 16, 64, 256, 1024):
        ins = int(x[a:a + w].sum()); outs = int(x.sum()) - ins
        rows.append({"t": t, "plain_inside": ins, "plain_outside": outs, "complemented_inside": 3 * w - ins})
    p, q, r = x[:, 0], x[:, 1], x[:, 2]
    g = np.where(kinds == 1, 1 - (p & q), 1 - (p | q)).astype(np.uint8)
    gw = [p, q, r ^ g]
    x = np.stack([np.roll(gw[PI[j]], SH[j]) for j in range(3)], axis=1)
out["counts_two_labellings"] = rows

out["uniform_clocks_empty_start"] = {"NOR": uniform_written(0, 8, (0, 0, 0)).tolist(), "NAND": uniform_written(1, 8, (0, 0, 0)).tolist()}
json.dump(out, open("<local-path>", "w"), indent=1)
print("done t=%.0fs" % (time.time() - t0))
