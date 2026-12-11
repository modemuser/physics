"""Run 1263: does a net of the model's own gate, wired alike at every place, give a stream at a place
that forgets in the mean?

Ones and zeros only (tick 0, bit 1). Whole-number rules only. NO random numbers anywhere: every start
is named; the chance reference values are formulas (window ratio 1, neighbours 2*alpha*omega, the
expected count of distinct blocks), computed, never drawn.

Every row or ring is held as one Python whole number, bit i = the value at place i (on a widening
line, bit C + i = cell i). Gates act on all places at once by bitwise operations. NOR(x, y) = ~(x | y).

Parts (run `run.py PART ...`, or all): CTRL A B2A B2B B3 C C5 D
"""
import itertools, json, math, sys, time, os
from multiprocessing import Pool
import numpy as np

T0 = time.time()
HERE = os.path.dirname(os.path.abspath(__file__))
LS = (10, 100, 1000, 10_000, 100_000)
LAGS = (1, 2, 3, 5, 10, 100)
KMAX = 20

def log(*a):
    print(f"[{time.time() - T0:7.1f}s]", *a, flush=True)

# ------------------------------------------------------------------ measures
def chance_blocks(k, M, w):
    a = 1.0 - w; tot = 0.0
    for j in range(k + 1):
        p = (w ** j) * (a ** (k - j))
        if p <= 0: continue
        tot += math.comb(k, j) * (-math.expm1(M * math.log1p(-p)))
    return tot

def wr_of(x, Ls=LS):
    """window ratio at each L (own share); None where fewer than 10 L ticks."""
    x = np.asarray(x, dtype=np.uint8); n = x.size
    c = np.zeros(n + 1, np.int64); np.cumsum(x, out=c[1:])
    w = c[-1] / n if n else 0
    out = {}
    if w <= 0 or w >= 1: return out, w
    for L in Ls:
        if 10 * L > n: continue
        win = (c[L:] - c[:-L]).astype(np.float64) - L * w
        out[str(L)] = float(np.mean(win * win) / (L * (1 - w) * w))
    return out, float(w)

def band(L, n):
    return max(0.05, 3 * math.sqrt(2 * L / n))

def measure(x, period=None, blocks=True):
    x = np.ascontiguousarray(x, dtype=np.uint8); n = x.size
    ones = int(x.sum()); w = ones / n; a = 1 - w
    h = n // 2
    out = dict(ticks=n, ones=ones, share_of_ones=w,
               share_first_half=float(x[:h].mean()), share_second_half=float(x[h:].mean()))
    if period is not None: out["period"] = period
    if w <= 0 or w >= 1:
        out["note"] = "all alike"; out["verdict"] = "rigid"; return out
    wr, _ = wr_of(x); out["window_ratio"] = wr
    th = {}
    for m in (2, 3, 4):
        per_r = []
        for r in range(m):
            sub = x[r::m]; wr_s, ws = wr_of(sub)
            per_r.append(dict(offset=r, share=ws, window_ratio=wr_s))
        Lk = per_r[0]["window_ratio"].keys()
        th[str(m)] = dict(offset0=per_r[0]["window_ratio"], shares=[round(p["share"], 5) for p in per_r],
                          min={L: min(p["window_ratio"].get(L, 9e9) for p in per_r) for L in Lk},
                          max={L: max(p["window_ratio"].get(L, -1) for p in per_r) for L in Lk},
                          n_sub=int(n // m))
    out["thinned"] = th
    out["neighbours_over_2aw"] = {str(d): float(np.count_nonzero(x[d:] != x[:-d]) / (n - d) / (2 * a * w))
                                  for d in LAGS if d < n}
    if blocks:
        bl = {}; codes = x.astype(np.uint32)
        for k in range(1, KMAX + 1):
            if k > 1: codes = (codes[:-1] << np.uint32(1)) | x[k - 1:].astype(np.uint32)
            if k in (1, 2, 4, 8, 12, 16, 20):
                nz = int(np.count_nonzero(np.bincount(codes, minlength=1 << k)))
                bl[str(k)] = [nz, round(chance_blocks(k, codes.size, w), 1)]
        out["blocks_vs_chance"] = bl
    out["verdict"] = verdict(out)
    return out

def verdict(m):
    if m.get("period") is not None and m["period"] * 2 <= m["ticks"]: return "rigid (repeats)"
    wr = m.get("window_ratio", {})
    if not wr: return "rigid"
    if "1000" in wr and wr["1000"] < 0.05: return "rigid"
    n = m["ticks"]
    ok = all(abs(v - 1) <= band(int(L), n) for L, v in wr.items())
    for mm, t in m["thinned"].items():
        ns = t["n_sub"]
        for L in t["min"]:
            if abs(t["min"][L] - 1) > band(int(L), ns) or abs(t["max"][L] - 1) > band(int(L), ns): ok = False
    return "forgets in the mean (within the band)" if ok else "in between"

def short(m):
    wr = m.get("window_ratio", {})
    th = m.get("thinned", {})
    s = (f"w {m['share_of_ones']:.4f} wr {[round(v, 3) for v in wr.values()]} "
         f"th2 {[round(v, 2) for v in th.get('2', {}).get('min', {}).values()]}-{[round(v, 2) for v in th.get('2', {}).get('max', {}).values()]} "
         f"nb1 {m.get('neighbours_over_2aw', {}).get('1', 0):.3f} b20 {m.get('blocks_vs_chance', {}).get('20')} -> {m['verdict']}")
    return s

# ------------------------------------------------------------------ results file (parts merge)
def load():
    try: return json.load(open(f"{HERE}/results.json"))
    except Exception: return {}
def save(part, data):
    R = load(); R[part] = data
    R["seconds_" + part] = round(time.time() - T0, 1)
    json.dump(R, open(f"{HERE}/results.json", "w"), indent=1)

# ------------------------------------------------------------------ shifts
def ring_rot(N, M):
    def R(x, s):
        k = s % N
        if k == 0: return x
        return ((x >> k) | (x << (N - k))) & M   # bit i of result = bit (i + s) of x
    return R

def line_rot(W):
    M = (1 << W) - 1
    def R(x, s):
        if s == 0: return x
        return (x >> s) if s > 0 else ((x << (-s)) & M)
    return R

# 16 two-input gates by truth table over (x, y) = 00, 01, 10, 11 (bit 2x + y)
def gate16(tt, x, y, M):
    out = 0
    for idx in range(4):
        if (tt >> idx) & 1:
            xb, yb = idx >> 1, idx & 1
            out |= (x if xb else (~x & M)) & (y if yb else (~y & M))
    return out
GATE_NAMES = {1: "NOR", 7: "NAND", 6: "XOR", 9: "XNOR", 8: "AND", 14: "OR", 0: "tick", 15: "bit",
              12: "x", 3: "not x", 10: "y", 5: "not y", 2: "not x and y", 4: "x and not y",
              11: "not x or y", 13: "x or not y"}
# check NOR and NAND tables
assert gate16(1, 0b0011, 0b0101, 15) == 0b1000 and gate16(7, 0b0011, 0b0101, 15) == 0b1110

# ------------------------------------------------------------------ period search on a ring
def run_ring(step, state0, read, T, keep_states=False, reversible=False, cap_dict=1 << 17):
    """step: state -> state; read: state -> bit at the place. Returns (stream, leadin, period or None)."""
    s = state0; buf = bytearray(T); seen = {} if not reversible else None
    lead = per = None
    for t in range(T):
        buf[t] = read(s)
        if reversible:
            if t > 0 and s == state0 and per is None:
                per = t; lead = 0
        elif per is None and t < cap_dict:
            if s in seen:
                lead = seen[s]; per = t - lead
            else:
                seen[s] = t
        if per is not None and t >= 4 * (lead + per) and t >= 4096:
            # the stream from here on is known: fill by the period
            base = np.frombuffer(bytes(buf[:t]), np.uint8)
            full = np.empty(T, np.uint8); full[:t] = base
            idx = np.arange(t, T); full[t:] = base[lead + (idx - lead) % per]
            return full, lead, per
        s = step(s)
    return np.frombuffer(bytes(buf), np.uint8).copy(), lead, per

# ------------------------------------------------------------------ A: one two-input gate a cell
# ring sizes: multiples of three, powers of two and others (our note on threes)
RINGS_A = (30, 31, 32, 33, 61, 63, 64, 127, 128, 129, 1021, 1023, 1024)
RINGS_B = (31, 32, 33, 61, 63, 64, 127, 128, 129)
PAIRS = [(a, b) for a in range(-2, 3) for b in range(-2, 3) if a < b]

def A_line(args):
    tt, a, b, T = args
    W = 2 * T + 12; C = T + 6; R = line_rot(W); M = (1 << W) - 1
    x = 1 << C; buf = bytearray(T)
    for t in range(T):
        buf[t] = (x >> C) & 1
        y = gate16(tt, R(x, a), R(x, b), M)
        m = ((1 << (2 * t + 3)) - 1) << (C - t - 1)
        x = y & m
    s = np.frombuffer(bytes(buf), np.uint8).copy()
    # a cheap period check of the tail (a stream that settles to a cycle)
    per = None
    tail = s[T // 2:]
    for p in range(1, 4097):
        if np.array_equal(tail[p:], tail[:-p]): per = p; break
    return (tt, a, b), measure(s, per)

def A_ring(args):
    tt, a, b, N, T = args
    M = (1 << N) - 1; R = ring_rot(N, M)
    step = lambda x: gate16(tt, R(x, a), R(x, b), M)
    st, lead, per = run_ring(step, 1, lambda x: x & 1, T)
    m = measure(st, per, blocks=False); m["leadin"] = lead
    m["exact_share_over_period"] = (f"{int(st[lead:lead + per].sum())}/{per}" if per else None)
    return (tt, a, b, N), m

# ------------------------------------------------------------------ B(ii-a): order-k floor gate
def B2a_line(args):
    k, a, b, T = args
    W = 2 * T + 12; C = T + 6; R = line_rot(W); M = (1 << W) - 1
    hist = [0] * (k - 1) + [1 << C]   # oldest first; newest = x(0) one bit at place 0
    buf = bytearray(T)
    for t in range(T):
        cur = hist[-1]
        buf[t] = (cur >> C) & 1
        new = hist[0] ^ (~(R(cur, a) | R(cur, b)) & M)
        m = ((1 << (2 * t + 3)) - 1) << (C - t - 1)
        hist = hist[1:] + [new & m]
    return (k, a, b), measure(np.frombuffer(bytes(buf), np.uint8).copy())

def B2a_ring(args):
    k, a, b, N, T, place = args
    M = (1 << N) - 1; R = ring_rot(N, M)
    def step(s):
        cur = s[-1]
        return s[1:] + (s[0] ^ (~(R(cur, a) | R(cur, b)) & M),)
    s0 = (0,) * (k - 1) + (1,)
    st, lead, per = run_ring(step, s0, lambda s: (s[-1] >> place) & 1, T, reversible=True)
    m = measure(st, per); m["place"] = place
    if per: m["exact_share_over_period"] = f"{int(st[:per].sum())}/{per}"
    return (k, a, b, N, place), m

def sqrt2_bits(nbits, skip=0):
    """the binary places of sqrt 2 after the point, places skip+1 .. skip+nbits, whole numbers (isqrt); a named start,
    not drawn (that they look like chance is believed, not proven)."""
    v = math.isqrt(2 << (2 * (skip + nbits)))
    return v & ((1 << nbits) - 1)

def B2a_ring_rich(args):
    """added after the one-bit rings came out clumped (a follow-up named in the notes): same machine,
    start = binary places of sqrt 2 on every layer of the ring (layer j takes places j*N+1 .. (j+1)*N)."""
    k, a, b, N, T, place = args
    M = (1 << N) - 1; R = ring_rot(N, M)
    def step(s):
        cur = s[-1]
        return s[1:] + (s[0] ^ (~(R(cur, a) | R(cur, b)) & M),)
    s0 = tuple(sqrt2_bits(N, j * N) for j in range(k))
    st, lead, per = run_ring(step, s0, lambda s: (s[-1] >> place) & 1, T, reversible=True)
    m = measure(st, per); m["place"] = place
    return (k, a, b, N, place), m

def B2a_period(args):
    k, a, b, N, cap = args
    M = (1 << N) - 1; R = ring_rot(N, M)
    hist = [0] * (k - 1) + [1]; s0 = tuple(hist); ones = 0
    for t in range(1, cap + 1):
        cur = hist[-1]; ones += cur & 1
        hist = hist[1:] + [hist[0] ^ (~(R(cur, a) | R(cur, b)) & M)]
        if tuple(hist) == s0:
            return (k, a, b, N), dict(period=t, ones_at_place0_over_period=ones)
    return (k, a, b, N), dict(period=None, cap=cap)

# ------------------------------------------------------------------ B(ii-b): three wires a place, partitioned
PERMS = list(itertools.permutations(range(3)))
SHIFTS = list(itertools.product((-1, 0, 1), repeat=3))

def B2b_step(N, perm, sh):
    M = (1 << N) - 1; R = ring_rot(N, M)
    def step(s):
        p, q, r = s
        r = r ^ (~(p | q) & M)            # the floor gate at every place: r <- r xor NOR(p, q)
        w = (p, q, r)
        w = tuple(w[perm[j]] for j in range(3))   # new slot j takes old wire perm[j]
        return tuple(R(w[j], -sh[j]) for j in range(3))  # slot j moves by sh[j] places
    return step

def B2b_ring(args):
    perm, sh, N, T = args
    step = B2b_step(N, perm, sh)
    s0 = (0, 0, 1)
    st, lead, per = run_ring(step, s0, lambda s: s[2] & 1, T, reversible=True)
    m = measure(st, per, blocks=(T >= 1 << 18))
    if per: m["exact_share_over_period"] = f"{int(st[:per].sum())}/{per}"
    return (perm, sh, N), m

def B2b_period(args):
    perm, sh, N, cap = args
    step = B2b_step(N, perm, sh); s0 = (0, 0, 1); s = step(s0)
    for t in range(1, cap + 1):
        if s == s0: return (perm, sh, N), dict(period=t)
        s = step(s)
    return (perm, sh, N), dict(period=None, cap=cap)

# ------------------------------------------------------------------ D: the best machine, line against doubling
def D_line(args):
    """B(ii-b) role three-cycle on a line widening one place a side a tick: row at tick t = places -t..t, places outside
    hold ticks on all three wires (fed ticks at the edges); start: wire r at place 0 a bit. Reads slot r at the
    given places each tick."""
    perm, sh, T, places = args
    W = 2 * T + 12; C = T + 6; R = line_rot(W); M = (1 << W) - 1
    s = (0, 0, 1 << C); bufs = {p: bytearray(T) for p in places}
    t0 = time.time()
    for t in range(T):
        for p in places: bufs[p][t] = (s[2] >> (C + p)) & 1
        p_, q_, r_ = s
        r_ = r_ ^ (~(p_ | q_) & M)
        w = (p_, q_, r_); w = tuple(w[perm[j]] for j in range(3))
        m = ((1 << (2 * t + 3)) - 1) << (C - t - 1)
        s = tuple(R(w[j], -sh[j]) & m for j in range(3))
    out = {str(p): measure(np.frombuffer(bytes(bufs[p]), np.uint8).copy()) for p in places}
    return (perm, sh, T), dict(places=out, seconds=round(time.time() - t0, 1))

def D_cone(args):
    perm, sh, T, places = args
    N = 2 * T + 16; M = (1 << N) - 1; R = ring_rot(N, M)
    s = (0, 0, 1); bufs = {p: bytearray(T) for p in places}
    t0 = time.time()
    for t in range(T):
        for p in places: bufs[p][t] = (s[2] >> (p % N)) & 1
        p_, q_, r_ = s
        r_ = r_ ^ (~(p_ | q_) & M)
        w = (p_, q_, r_); w = tuple(w[perm[j]] for j in range(3))
        s = tuple(R(w[j], -sh[j]) for j in range(3))
    out = {str(p): measure(np.frombuffer(bytes(bufs[p]), np.uint8).copy()) for p in places}
    return (perm, sh, T), dict(places=out, seconds=round(time.time() - t0, 1))

def D_double(args):
    """The same gate on a graph whose layer doubles: layer L is a ring of 2^L places (layer 0 one place), each with
    three wires. Step: the gate and the role cycle at every place of layer L; then place j of layer L+1 takes slot k's
    wire from place floor(j/2) - sh[k] (mod 2^L) of layer L. Every wire of layer L goes to two places of layer L+1:
    copies, put in (the step is not one-to-one). Start: layer 0 = (0, 0, 1)."""
    perm, sh, Lmax, L0 = args
    # L0 = 0: layer 0 one place (0, 0, 1). L0 > 0 (put in): the first layer has 2^L0 places, all ticks but wire r at place 0
    n0 = 1 << L0
    s = (np.zeros(n0, np.uint8), np.zeros(n0, np.uint8), np.zeros(n0, np.uint8)); s[2][0] = 1
    left = []; right = []; across = {}
    jl = jr = 0
    for L in range(L0, Lmax + 1):
        n = s[0].size
        left.append(int(s[2][jl])); right.append(int(s[2][jr]))
        if L >= 10:
            x = s[2]
            m = measure(x, blocks=False) if x.size >= 1000 else None
            across[str(L)] = dict(width=int(n), share=float(x.mean()),
                                  window_ratio=(m or {}).get("window_ratio"),
                                  thinned_min_max={k: (v["min"], v["max"]) for k, v in (m or {}).get("thinned", {}).items()},
                                  neighbours=(m or {}).get("neighbours_over_2aw"), verdict=(m or {}).get("verdict"))
        if L == Lmax: break
        p_, q_, r_ = s
        r_ = r_ ^ (1 - (p_ | q_))
        w = (p_, q_, r_); w = tuple(w[perm[j]] for j in range(3))
        j = np.arange(2 * n)
        s = tuple(w[k][((j >> 1) - sh[k]) % n] for k in range(3))
        jl = 2 * jl; jr = 2 * jr + 1
    return (perm, sh, L0), dict(left_path=left, right_path=right, across=across,
                            left_share=f"{sum(left)}/{len(left)}", right_share=f"{sum(right)}/{len(right)}")

# ------------------------------------------------------------------ B(iii): heat to the wall
def carry_start(N):
    """bit i = floor((i+1)(sqrt2 - 1)) - floor(i (sqrt2 - 1)), whole numbers (isqrt)."""
    x = 0
    for i in range(N):
        o1 = math.isqrt(2 * (i + 1) ** 2) - (i + 1); o0 = math.isqrt(2 * i * i) - i
        if o1 - o0: x |= 1 << i
    return x

def B3_run(args):
    su, sv, thrown, order, N, start, T = args
    M = (1 << N) - 1; R = ring_rot(N, M)
    def step(s):
        u, v = s
        u = R(u, -su); v = R(v, -sv)          # wires move
        n = ~(u | v) & M                       # the floor gate's third wire
        keep = [w for j, w in enumerate((u, v, n)) if j != thrown]   # one output to the wall
        return (keep[0], keep[1]) if order == 0 else (keep[1], keep[0])
    s0 = (1, 0) if start == "one bit" else (carry_start(N), 0)
    seen = {}; s = s0; ups = []; t = 0
    while s not in seen and t <= T:
        seen[s] = t; ups.append(s); s = step(s); t += 1
    if s not in seen: return (su, sv, thrown, order, N, start), dict(period=None)
    lead = seen[s]; per = t - lead
    cyc = ups[lead:]
    alike = all(c[0] in (0, M) and c[1] in (0, M) for c in cyc)
    distinct_u = len({c[0] for c in cyc})
    st = np.array([c[0] & 1 for c in cyc], np.uint8)
    return (su, sv, thrown, order, N, start), dict(leadin=lead, period=per, cycle_all_alike=alike,
                                                 share_u_place0_over_period=f"{int(st.sum())}/{per}")

# ------------------------------------------------------------------ C: NOR circuits on (l, c, r)
LT, CT, RT = 0b11110000, 0b11001100, 0b10101010   # bit n of a table = value on (l, c, r) with n = 4l + 2c + r

def least_nors(kmax, with_tick, inputs=(LT, CT, RT), full=0xFF):
    best = {}   # table -> (k, circuit)
    base = list(inputs) + ([0] if with_tick else [])
    for t in base: best.setdefault(t, (0, ()))
    def dfs(wires, circ):
        k = len(circ)
        if k == kmax: return
        n = len(wires)
        for i in range(n):
            for j in range(i, n):
                v = ~(wires[i] | wires[j]) & full
                if v in wires: continue
                c2 = circ + ((i, j),)
                if v not in best or best[v][0] > k + 1: best[v] = (k + 1, c2)
                dfs(wires + [v], c2)
    dfs(base, ())
    return best

def eval_circuit(circ, ins, with_tick, M):
    wires = list(ins) + ([0] if with_tick else [])
    for i, j in circ: wires.append(~(wires[i] | wires[j]) & M)
    return wires[-1] if circ else None

def minterm_rule(rule, l, c, r, M):
    out = 0
    for n in range(8):
        if (rule >> n) & 1:
            out |= (l if n & 4 else ~l & M) & (c if n & 2 else ~c & M) & (r if n & 1 else ~r & M)
    return out

def C_line(args):
    rule, T, offsets = args   # offsets: the three cells read as (l, c, r)
    W = 2 * T + 12; C = T + 6; R = line_rot(W); M = (1 << W) - 1
    x = 1 << C; buf = bytearray(T)
    for t in range(T):
        buf[t] = (x >> C) & 1
        y = minterm_rule(rule, R(x, offsets[0]), R(x, offsets[1]), R(x, offsets[2]), M)
        x = y & (((1 << (2 * t + 3)) - 1) << (C - t - 1))
    return rule, measure(np.frombuffer(bytes(buf), np.uint8).copy())

# radius two: functions of x(i-2..i+2) as 32-bit tables, bit n with n = 16 x(-2) + 8 x(-1) + 4 x0 + 2 x1 + x2
IN5 = [sum(1 << n for n in range(32) if (n >> (4 - j)) & 1) for j in range(5)]
def table_line(args):
    tab, T, full = args
    W = 2 * T + 12; C = T + 6; R = line_rot(W); M = (1 << W) - 1
    x = 1 << C; buf = bytearray(T)
    for t in range(T):
        buf[t] = (x >> C) & 1
        xs = [R(x, o) for o in (-2, -1, 0, 1, 2)]
        y = 0
        for n in range(32):
            if (tab >> n) & 1:
                term = M
                for j in range(5):
                    term &= xs[j] if (n >> (4 - j)) & 1 else ~xs[j] & M
                y |= term
        x = y & (((1 << (2 * t + 3)) - 1) << (C - t - 1))
    s = np.frombuffer(bytes(buf), np.uint8).copy()
    return tab, (measure(s, blocks=False) if full else wr_screen(s))

def wr_screen(s):
    wr, w = wr_of(s, (10, 100))
    if not wr: return dict(share=w, wr={}, nb1=None)
    a = 1 - w
    nb1 = float(np.count_nonzero(s[1:] != s[:-1]) / (s.size - 1) / (2 * a * w))
    th = [wr_of(s[r::2], (10,))[0].get("10") for r in range(2)]
    return dict(share=w, wr=wr, nb1=nb1, th2=th)

def screen_pass(d):
    wr = d.get("wr", {})
    return (len(wr) == 2 and all(0.8 <= v <= 1.25 for v in wr.values()) and d["nb1"] is not None
            and 0.9 <= d["nb1"] <= 1.1 and all(v is not None and 0.8 <= v <= 1.25 for v in d["th2"]))

def canon5(tab):
    """smallest table under mirror (x(i+o) -> x(i-o)); shifts are not reduced (a shift moves the read line)."""
    mir = 0
    for n in range(32):
        if (tab >> n) & 1:
            bits = [(n >> (4 - j)) & 1 for j in range(5)][::-1]
            mir |= 1 << sum(b << (4 - j) for j, b in enumerate(bits))
    return min(tab, mir)

# ------------------------------------------------------------------ main
def pool_map(f, jobs, procs=9):
    with Pool(procs) as p:
        return p.map(f, jobs, chunksize=1)

if __name__ == "__main__":
    PARTS = set(sys.argv[1:]) or {"CTRL", "A", "B2A", "B2B", "B3", "C", "C5", "D"}

    if "CTRL" in PARTS:   # rule 30 at the seed's place, the band's control (run 1262's code)
        T = 1 << 20; r = 1; cen = bytearray(T)
        for step in range(T):
            cen[step] = (r >> step) & 1
            r = (r << 2) ^ ((r << 1) | r)
        m = measure(np.frombuffer(bytes(cen), np.uint8).copy())
        log("CTRL rule 30 centre", short(m))
        save("CTRL", {"rule 30 centre, 2^20 ticks": m})

    if "A" in PARTS:
        out = {"definition": "x'(i) = G(x(i + a), x(i + b)), a < b in -2..2; widening line: row at tick t = cells -t..t "
               "from one bit at cell 0, cells outside read as ticks, stream = cell 0 each tick; ring: one bit at place 0, "
               "stream = place 0 each tick, lead-in and period exact (all states kept up to 2^17 ticks)",
               "line": {}, "ring": {}}
        jobs = [(tt, a, b, 1 << 15) for tt in range(16) for (a, b) in PAIRS]
        for key, m in pool_map(A_line, jobs):
            tt, a, b = key
            out["line"][f"{GATE_NAMES[tt]} ({a},{b})"] = m
        nl = {}
        for k, m in out["line"].items():
            nl.setdefault(m["verdict"].split(" (")[0], []).append(k)
        log("A line verdicts", {k: len(v) for k, v in nl.items()})
        log("A line not rigid:", [k for k, m in out["line"].items() if not m["verdict"].startswith("rigid")])
        jobs = [(tt, a, b, N, 1 << 18) for tt in (1, 7, 6, 9) for (a, b) in PAIRS for N in RINGS_A]
        for key, m in pool_map(A_ring, jobs):
            tt, a, b, N = key
            out["ring"][f"{GATE_NAMES[tt]} ({a},{b}) N={N}"] = m
        log("A ring: periods", {k: (m.get("leadin"), m.get("period")) for k, m in out["ring"].items() if "NOR" in k and "N=127" in k})
        log("A ring not repeating within 2^17:", [k for k, m in out["ring"].items() if m.get("period") is None])
        save("A", out)

    if "B2A" in PARTS:
        out = {"definition": "order k: each place holds its last k values; x(t+1, i) = x(t+1-k, i) xor NOR(x(t, i+a), x(t, i+b)) "
               "(the floor gate t <- t xor NOR(x, y), target = the place's oldest value, controls = newest values of i+a, i+b); "
               "start x(0) = one bit at place 0, older layers ticks; stream = x(t, place) each tick",
               "line": {}, "ring": {}, "periods": {}}
        jobs = [(k, a, b, 1 << 16) for k in (2, 3, 4) for (a, b) in PAIRS]
        for key, m in pool_map(B2a_line, jobs):
            out["line"][f"k={key[0]} ({key[1]},{key[2]})"] = m
            log("B2a line", key, short(m))
        jobs = [(k, a, b, N, 1 << 20, 0) for k in (2, 3, 4) for (a, b) in PAIRS for N in RINGS_B]
        for key, m in pool_map(B2a_ring, jobs):
            out["ring"][f"k={key[0]} ({key[1]},{key[2]}) N={key[3]} place {key[4]}"] = m
            log("B2a ring", key, short(m))
        jobs = [(k, a, b, N, 1 << 21) for k in (2,) for (a, b) in PAIRS for N in range(3, 19)]
        jobs += [(k, a, b, N, 1 << 21) for k in (3, 4) for (a, b) in PAIRS for N in range(3, 13)]
        for key, m in pool_map(B2a_period, jobs):
            out["periods"][f"k={key[0]} ({key[1]},{key[2]}) N={key[3]}"] = m
        save("B2A", out)

    if "B2R" in PARTS:
        out = {"definition": "as B2A ring, start = binary places of sqrt 2 laid on every layer (named, not drawn); "
               "place 0 and place N//2", "ring": {}}
        jobs = [(k, a, b, N, 1 << 20, p) for k in (2, 3, 4) for (a, b) in PAIRS for N in (63, 64, 127)
                for p in (0, N // 2)]
        for key, m in pool_map(B2a_ring_rich, jobs):
            out["ring"][f"k={key[0]} ({key[1]},{key[2]}) N={key[3]} place {key[4]}"] = m
            log("B2R", key, short(m))
        save("B2R", out)

    if "B2C" in PARTS:   # follow-up: the role three-cycle class of B(ii-b) across ring sizes (our note on threes)
        reps = [((1, 2, 0), s) for s in ((-1, -1, 0), (-1, -1, 1), (-1, 0, -1), (-1, 1, -1), (0, -1, 0), (0, 0, -1))]
        sizes = (16, 30, 31, 32, 33, 48, 60, 61, 63, 64, 65, 96, 127, 128, 129, 255, 256, 257)
        out = {"definition": "B(ii-b) with roles cycled (new p = old q, new q = old r, new r = old p): every wire takes the "
               "answer one tick in three; six shift classes (the others are mirrors); one bit on wire r at place 0; "
               "stream = slot r at place 0", "ring": {}, "periods": {}}
        jobs = [(p, s, N, 1 << 20) for (p, s) in reps for N in sizes]
        for key, m in pool_map(B2b_ring, jobs):
            out["ring"][f"perm={key[0]} sh={key[1]} N={key[2]}"] = m
            log("B2C", key, short(m))
        jobs = [(p, s, N, 1 << 23) for (p, s) in reps for N in (2, 3, 4, 5, 6, 7, 8)]
        for key, m in pool_map(B2b_period, jobs):
            out["periods"][f"perm={key[0]} sh={key[1]} N={key[2]}"] = m
            log("B2C period", key, m)
        save("B2C", out)

    if "B2L" in PARTS:   # follow-up: the cone stays rigid; do large rings still forget, and when does the seed's wave fill the ring?
        reps = [((1, 2, 0), s) for s in ((-1, -1, 0), (-1, -1, 1), (-1, 0, -1), (-1, 1, -1), (0, -1, 0), (0, 0, -1))]
        out = {"ring": {}}
        for key, m in pool_map(B2b_ring, [(p, s, N, 1 << 20) for (p, s) in reps for N in (1021, 4093)]):
            out["ring"][f"perm={key[0]} sh={key[1]} N={key[2]}"] = m
            log("B2L", key, short(m))
        save("B2L", out)

    if "DC" in PARTS:   # follow-up: the widening line fed ticks at its edges came out rigid; the cone instead
        reps = [((1, 2, 0), s) for s in ((-1, -1, 0), (-1, -1, 1), (-1, 0, -1), (-1, 1, -1), (0, -1, 0), (0, 0, -1))]
        out = {"definition": "every place of an unbounded row started at ticks on all three wires, one bit on wire r at "
               "place 0; nothing masked, nothing fed: the seed's influence widens one link a tick (held as a ring of "
               "2T + 16 places, which the influence never wraps round within T ticks); slot r read at places 0, 10, -10, 100",
               "cone": {}}
        TD = 1 << int(os.environ.get("DLOG", "18"))
        def jobs_():
            return [((p, s, TD + 8, (0, 10, -10, 100)), 2 * TD + 16) for (p, s) in reps]
        for key, m in pool_map(D_cone, [(p, s, TD, (0, 10, -10, 100)) for (p, s) in reps]):
            out["cone"][f"perm={key[0]} sh={key[1]} T={key[2]}"] = m
            for pl, mm in m["places"].items(): log("D cone", key, "place", pl, short(mm))
        save("DC", out)

    if "D" in PARTS:
        reps = [((1, 2, 0), s) for s in ((-1, -1, 0), (-1, -1, 1), (-1, 0, -1), (-1, 1, -1), (0, -1, 0), (0, 0, -1))]
        out = {"line": {}, "double": {}}
        TD = 1 << int(os.environ.get("DLOG", "18"))
        for key, m in pool_map(D_line, [(p, s, TD, (0, 10, -10, 100)) for (p, s) in reps]):
            out["line"][f"perm={key[0]} sh={key[1]} T={key[2]}"] = m
            for pl, mm in m["places"].items(): log("D line", key, "place", pl, short(mm))
        for key, m in pool_map(D_double, [(p, s, 22, L0) for (p, s) in reps for L0 in (0, 4)]):
            out["double"][f"perm={key[0]} sh={key[1]} L0={key[2]}"] = m
            log("D double", key, "left", m["left_share"], "right", m["right_share"],
                {L: (round(a["share"], 4), {k: round(v, 3) for k, v in (a["window_ratio"] or {}).items()}, a["verdict"]) for L, a in m["across"].items() if int(L) in (14, 18, 22)})
        save("D", out)

    if "PH" in PARTS:   # follow-up check: are the clumps of the order-k streams runs of the uniform background's cycle?
        out = {}
        for (k, a, b) in ((2, -2, -1), (2, -1, 2), (3, -2, -1), (4, -1, 2)):
            M = (1 << 127) - 1
            key, m = B2a_ring((k, a, b, 127, 1 << 18, 0))
            # recompute the stream (B2a_ring does not return it)
            R = ring_rot(127, M); s = (0,) * (k - 1) + (1,); xs = bytearray(1 << 18)
            for t in range(1 << 18):
                xs[t] = s[-1] & 1
                s = s[1:] + (s[0] ^ (~(R(s[-1], a) | R(s[-1], b)) & M),)
            x = np.frombuffer(bytes(xs), np.uint8)
            # the all-ticks start runs through a cycle at every place; its period c and the stream's agreement with it
            u = [0] * k; cyc = []
            for t in range(200):
                cyc.append(u[-1]); u = u[1:] + [u[0] ^ 1 ^ (u[-1] | u[-1])]
            c = next(p for p in range(1, 30) if cyc[10:40] == cyc[10 + p:40 + p])
            # a tick n is 'in the background' if x(n .. n + 3c) equals the background cycle in one of its c phases
            pat = [np.array(cyc[10 + ph:10 + ph + 3 * c], np.uint8) for ph in range(c)]
            win = np.lib.stride_tricks.sliding_window_view(x, 3 * c)
            inbg = np.zeros(win.shape[0], bool); phase = np.full(win.shape[0], -1)
            for ph, p in enumerate(pat):
                hit = np.all(win == p, axis=1); inbg |= hit; phase[hit] = ph
            runs = np.diff(np.flatnonzero(np.diff(np.r_[0, inbg.astype(int), 0])))[::2]
            ph_used = [int(np.count_nonzero(phase == ph)) for ph in range(c)]
            out[str((k, a, b))] = dict(background_cycle=cyc[10:10 + c], period=c, share_in_background=float(inbg.mean()),
                                       longest_background_run=int(runs.max()) if runs.size else 0,
                                       mean_background_run=float(runs.mean()) if runs.size else 0,
                                       ticks_by_phase=ph_used, window_ratio=m["window_ratio"],
                                       share_first_quarter_by_1e3_blocks=[round(float(v), 3) for v in x[:(1 << 18) // 1000 * 1000].reshape(-1, 1000).mean(1)[:40]])
            log("PH", (k, a, b), out[str((k, a, b))])
        save("PH", out)

    if "B2B" in PARTS:
        out = {"definition": "three wires a place (p, q, r); each tick: r <- r xor NOR(p, q) at every place; new slot j takes old "
               "wire perm[j]; slot j then moves sh[j] places (bit i -> i + sh); start r at place 0 a bit, all else ticks; "
               "stream = slot r at place 0 each tick", "ring": {}, "periods": {}}
        jobs = [(perm, sh, 61, 1 << 16) for perm in PERMS for sh in SHIFTS]
        for key, m in pool_map(B2b_ring, jobs):
            out["ring"][f"perm={key[0]} sh={key[1]} N=61"] = m
        good = [k for k, m in out["ring"].items() if m["verdict"].startswith("forgets")]
        log("B2b screen N=61 2^16: forgets", len(good), "of", len(out["ring"]),
            "verdicts", {v: sum(1 for m in out["ring"].values() if m["verdict"] == v) for v in {m["verdict"] for m in out["ring"].values()}})
        # the ones that pass the screen: at 2^20 on N = 61 and 127
        sel = [(eval(k.split(" sh=")[0][5:]), eval(k.split(" sh=")[1].split(" N")[0])) for k in good]
        jobs = [(p, s, N, 1 << 20) for (p, s) in sel for N in (61, 63, 64, 127)]
        for key, m in pool_map(B2b_ring, jobs):
            out["ring"][f"perm={key[0]} sh={key[1]} N={key[2]} long"] = m
            log("B2b long", key, short(m))
        jobs = [(perm, sh, N, 1 << 21) for perm in PERMS for sh in SHIFTS for N in (3, 5, 7, 9)]
        for key, m in pool_map(B2b_period, jobs):
            out["periods"][f"perm={key[0]} sh={key[1]} N={key[2]}"] = m
        save("B2B", out)

    if "B3" in PARTS:
        out = {"definition": "two wires a place (u, v); wires move (u by su, v by sv); at each place the floor gate (u, v) -> "
               "(u, v, NOR(u, v)); output 'thrown' (0 = u, 1 = v, 2 = the NOR) goes to the wall; the two kept become (u, v) "
               "in their order (order 0) or swapped (order 1). Lead-in and period exact (every state kept).", "runs": {}}
        jobs = [(su, sv, th, o, N, st, 1 << 17) for su in (-1, 0, 1) for sv in (-1, 0, 1) for th in range(3) for o in range(2)
                for N in (30, 31, 32, 33, 61, 63, 64, 127, 128) for st in ("one bit", "carry sqrt2-1")]
        for key, m in pool_map(B3_run, jobs):
            out["runs"][str(key)] = m
        per = [m["period"] for m in out["runs"].values() if m.get("period")]
        lead = [m["leadin"] for m in out["runs"].values() if m.get("period")]
        log("B3: runs", len(out["runs"]), "max lead-in", max(lead), "max period", max(per),
            "all alike at the end", sum(1 for m in out["runs"].values() if m.get("cycle_all_alike")))
        save("B3", out)

    if "C" in PARTS:
        out = {}
        for wt in (False, True):
            best = least_nors(5, wt)
            least = {r: best[r][0] for r in range(256) if r in best}
            out[f"least_nors_with_tick_{wt}"] = {str(r): least.get(r) for r in range(256)}
            cnt = {k: sum(1 for v in least.values() if v == k) for k in range(6)}
            log("C least NORs, tick allowed" if wt else "C least NORs, no tick", cnt, "not reached by 5:", 256 - len(least),
                "rule 30:", least.get(30), "86:", least.get(86), "135:", least.get(135), "149:", least.get(149))
            out[f"count_by_k_with_tick_{wt}"] = cnt
            out[f"circuit_with_tick_{wt}"] = {str(r): best[r][1] for r in best if r < 256}
        least = {int(k): v for k, v in out["least_nors_with_tick_True"].items()}
        jobs = [(r, 1 << 16, (-1, 0, 1)) for r in range(256)]
        out["line"] = {}
        for rule, m in pool_map(C_line, jobs):
            m["least_nors_with_tick"] = least.get(rule); m["least_nors_no_tick"] = out["least_nors_with_tick_False"][str(rule)]
            out["line"][str(rule)] = m
        fg = sorted(((least.get(int(r)) or 99, int(r)) for r, m in out["line"].items() if m["verdict"].startswith("forgets")))
        out["forgetting_rules_by_least_nors"] = fg
        log("C rules that forget at 2^16 (least NORs, rule):", fg)
        ib = sorted(((least.get(int(r)) or 99, int(r)) for r, m in out["line"].items() if m["verdict"] == "in between"))
        out["in_between_rules_by_least_nors"] = ib
        log("C in between:", ib)
        save("C", out)

    if "C5" in PARTS:   # radius two: the brief's two forms, and every function reached by 3 and by 4 NORs
        best3 = least_nors(3, True, inputs=IN5, full=(1 << 32) - 1)
        tabs3 = {canon5(t) for t, (k, c) in best3.items() if k >= 1}
        log("C5 functions of five cells by <= 3 NORs (mirror-reduced):", len(tabs3))
        res = {}
        for tab, d in pool_map(table_line, [(t, 1 << 12, False) for t in sorted(tabs3)]):
            res[tab] = d
        passed3 = [t for t, d in res.items() if screen_pass(d)]
        log("C5 three NORs: pass the screen at 2^12:", len(passed3))
        best4 = least_nors(4, True, inputs=IN5, full=(1 << 32) - 1)
        tabs4 = {canon5(t) for t, (k, c) in best4.items() if k == 4} - tabs3
        log("C5 functions needing 4 NORs (mirror-reduced):", len(tabs4))
        res4 = {}
        for tab, d in pool_map(table_line, [(t, 1 << 12, False) for t in sorted(tabs4)]):
            res4[tab] = d
        passed4 = [t for t, d in res4.items() if screen_pass(d)]
        log("C5 four NORs: pass the screen at 2^12:", len(passed4))
        full = {}
        for tab, m in pool_map(table_line, [(t, 1 << 16, True) for t in passed3 + passed4]):
            k = best4.get(tab, best4.get(canon5(tab), (None, None)))[0]
            full[hex(tab)] = dict(m, least_nors=min(v[0] for t2, v in best4.items() if canon5(t2) == tab))
            log("C5 full", hex(tab), full[hex(tab)]["least_nors"], short(m))
        save("C5", dict(definition="functions of x(i-2..i+2) as 32-bit tables (bit n, n = 16x(-2)+8x(-1)+4x(0)+2x(1)+x(2)); "
                         "every function some circuit of <= 4 two-input NORs (inputs the five cells and a tick) reaches; "
                         "screen: widening line from one bit, 2^12 ticks, cell 0, WR(10), WR(100) and both thinned-by-2 WR(10) "
                         "in [0.8, 1.25], neighbours in [0.9, 1.1]; passed ones at 2^16 with every measure",
                         n3=len(tabs3), n4=len(tabs4), passed3=[hex(t) for t in passed3], passed4=[hex(t) for t in passed4],
                         full=full))
