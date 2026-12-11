"""Run 1264: the gate of three wires (r <- r xor NOR(p, q), roles turned, wires shifted) on an open
net and on a closed one.

Ones and zeros only (tick 0, bit 1). Whole-number rules only. NO random numbers anywhere: every start
is named; chance reference values are formulas, never drawn.

Engines
- `mk(N, perm, sh)`: the second reader's ring engine (scratchpad second-rows/ring.py), copied: a ring
  of N places, each wire one Python whole number, bit i = place i. A ring of N = 2T + margin started
  all ticks outside a block is exactly the open line OPEN-BG for T ticks (nothing reaches round).
- `HalfLine`: the long engine for odd shifts: one half of the line (place + tick + c even), bit j of
  a whole number = place 2j + parity; the background on the high side by two's complement, on the
  low side set each tick; from T/2 on the part outside the read places' cone of dependence is cut.
  Self-tested against `mk` (part SELFTEST) before use.
- `unpacked_step`: a third, plain implementation on numpy arrays of 0/1 (one entry per place and
  wire), used to check G6 (one bit a place) and the packed engines.

Parts: SELFTEST BENCH R1 R1T R2 R3 R5 R5C R7 R7S
"""
import itertools, json, math, sys, time, os
from multiprocessing import Pool
import numpy as np

T0 = time.time()
HERE = os.path.dirname(os.path.abspath(__file__))
LS = (10, 100, 1000, 10_000, 100_000)
LAGS = (1, 2, 3, 5, 10, 100)

def log(*a):
    print(f"[{time.time() - T0:8.1f}s]", *a, flush=True)

TURN_A = (1, 2, 0)   # new p = old q, new q = old r, new r = old p
TURN_B = (2, 0, 1)   # new p = old r, new q = old p, new r = old q

# ------------------------------------------------------------------ starts (whole-number rules)
def sqrt_bits(m, nbits, skip=0):
    """bits skip .. skip + nbits - 1 of the binary places of sqrt(m) (as the second reader)."""
    v = math.isqrt(m << (2 * (skip + nbits)))
    return v & ((1 << nbits) - 1)

def block_start(k, kind="sqrt2"):
    """returns list of (place offset from block's first place, (p, q, r)) for a block of k places,
    first place at -(k // 2)."""
    if kind in ("sqrt2", "sqrt3"):
        m = 2 if kind == "sqrt2" else 3
        w = [sqrt_bits(m, k, j * k) for j in range(3)]
        return [((w[0] >> i) & 1, (w[1] >> i) & 1, (w[2] >> i) & 1) for i in range(k)]
    if kind == "allbits": return [(1, 1, 1)] * k
    if kind == "quarter": return [(1, 1, 1) if i % 4 == 0 else (0, 0, 0) for i in range(k)]
    if kind == "ronly": return [(0, 0, 1)] * k
    if kind == "ticks": return [(0, 0, 0)] * k
    raise ValueError(kind)

ONE = {"ONE-p": [(1, 0, 0)], "ONE-q": [(0, 1, 0)], "ONE-r": [(0, 0, 1)]}

# ------------------------------------------------------------------ the second reader's ring engine
def mk(N, perm=TURN_A, sh=(0, -1, 0)):
    M = (1 << N) - 1
    def mv(x, s):  # value at place i moves to place i+s
        s %= N
        return ((x << s) | (x >> (N - s))) & M if s else x
    def step(st):
        p, q, r = st
        r = r ^ (~(p | q) & M)
        w = (p, q, r); w = [w[perm[j]] for j in range(3)]
        return tuple(mv(w[j], sh[j]) for j in range(3))
    return step, M

def bg_step(w, perm):
    p, q, r = w
    r = r ^ (1 - (p | q))
    w = (p, q, r)
    return tuple(w[perm[j]] for j in range(3))

def ring_state(N, C, cells, sea=(0, 0, 0)):
    """N-place ring; cells laid from place C - len//2; all other places hold `sea`."""
    k = len(cells); first = C - k // 2
    M = (1 << N) - 1
    st = [M if sea[j] else 0 for j in range(3)]
    for i, w in enumerate(cells):
        for j in range(3):
            b = 1 << ((first + i) % N)
            st[j] = (st[j] | b) if w[j] else (st[j] & ~b)
    return tuple(st)

# ------------------------------------------------------------------ the half-line engine
class HalfLine:
    """One half of the open line (OPEN-BG or OPEN-TICKS) for shifts all odd.
    Half c: at tick t the places i with i = t + c (mod 2); bit k of each slot's number is place
    2 * (k + J0) + e, e = (t + c) % 2."""
    def __init__(self, perm, sh, cells, c, T, read_places, fed="bg", sea=(0, 0, 0)):
        assert all(s in (-1, 1) for s in sh)
        self.perm, self.sh, self.c, self.T, self.fed = perm, sh, c, T, fed
        self.t = 0
        self.bg = tuple(sea)
        k = len(cells); first = -(k // 2)
        self.lo0, self.hi0 = first, first + k - 1         # block's places
        self.reads = sorted(read_places)
        e = c % 2
        # j range: places of this half within the block, with margin
        self.J0 = (self.lo0 - 4096) // 2
        st = [0, 0, 0]
        for j in range(3):
            v = -1 if self.bg[j] else 0
            st[j] = v
        for i, w in enumerate(cells):
            pl = first + i
            if (pl - e) % 2: continue
            kk = (pl - e) // 2 - self.J0
            for j in range(3):
                b = 1 << kk
                st[j] = (st[j] | b) if w[j] else (st[j] & ~b)
        self.st = st
        self.trim_on = (T is not None and fed == "bg")

    def bgval(self, j):
        return -1 if self.bg[j] else 0

    def step(self):
        p, q, r = self.st
        r = r ^ ~(p | q)
        w = (p, q, r); w = [w[self.perm[j]] for j in range(3)]
        e = (self.t + self.c) & 1
        bgn = bg_step(self.bg, self.perm) if self.fed == "bg" else (0, 0, 0)
        out = []
        for j in range(3):
            x = w[j]; s = self.sh[j]
            if s == 1 and e == 1:
                x = x << 1
                if bgn[j]: x |= 1
            elif s == -1 and e == 0:
                x = x >> 1
            out.append(x)
        self.st = out
        self.bg = bgn
        self.t += 1
        if self.fed == "ticks":
            self._mask_cone()
        # keep the low margin: the cone's low edge must stay well above bit 0
        if self.t % 512 == 0:
            self._margins()

    def _jrange_cone(self, t):
        e = (t + self.c) & 1
        lo, hi = self.lo0 - t, self.hi0 + t
        jlo = -((-(lo - e)) // 2); jhi = (hi - e) // 2
        return jlo, jhi

    def _mask_cone(self):
        jlo, jhi = self._jrange_cone(self.t)
        klo, khi = jlo - self.J0, jhi - self.J0
        if klo < 0: raise RuntimeError("low margin lost")
        m = ((1 << (khi - klo + 1)) - 1) << klo
        self.st = [x & m for x in self.st]

    def _margins(self):
        jlo, jhi = self._jrange_cone(self.t)
        T = self.T
        if self.trim_on and self.t >= T // 2:
            # cone of dependence of the read places at tick T, plus margin
            need_lo = (self.reads[0] - (T - self.t)) // 2 - 1024
            need_hi = (self.reads[-1] + (T - self.t)) // 2 + 1024
            if need_lo - self.J0 > 4096 and self.fed == "bg":
                d = need_lo - 2048 - self.J0
                self.st = [x >> d for x in self.st]
                self.J0 += d
            kh = need_hi + 2048 - self.J0
            if kh > 0 and self.fed == "bg":
                hm = (1 << kh) - 1
                self.st = [(x & hm) | (-(1 << kh) if self.bg[j] else 0) for j, x in enumerate(self.st)]
            return
        if jlo - self.J0 < 2048:
            d = 4096
            self.st = [(x << d) | (((1 << d) - 1) if self.bg[j] else 0) for j, x in enumerate(self.st)]
            self.J0 -= d

    def read(self, places):
        """value of slot r at each place of this half at the current tick; None if not in half."""
        e = (self.t + self.c) & 1
        out = {}
        r = self.st[2]
        for P in places:
            if (P - e) % 2: out[P] = None; continue
            k = (P - e) // 2 - self.J0
            out[P] = (r >> k) & 1
        return out

    def active(self, frac=0.25):
        """inner `frac` of the cone: share of places of this half whose wires differ from the
        background, and share of ones on slot r and on the three wires there."""
        jlo, jhi = self._jrange_cone(self.t)
        w = jhi - jlo + 1; a = jlo + int(w * (1 - frac) / 2); b = a + max(1, int(w * frac))
        ka, kb = a - self.J0, b - self.J0
        if ka < 0: return None
        m = (1 << (kb - ka)) - 1
        vals = [(x >> ka) & m for x in self.st]
        bgs = [m if self.bg[j] else 0 for j in range(3)]
        diff = (vals[0] ^ bgs[0]) | (vals[1] ^ bgs[1]) | (vals[2] ^ bgs[2])
        n = kb - ka
        return dict(t=self.t, places=n, off_background=diff.bit_count() / n,
                    share_r=vals[2].bit_count() / n,
                    share_three=sum(v.bit_count() for v in vals) / (3 * n))

def half_job(a):
    """run one half for T ticks; return streams of slot r at the read places (ticks of this half)."""
    name, perm, sh, cells, c, T, places, fed = a
    h = HalfLine(perm, sh, cells, c, T, places, fed=fed)
    streams = {P: np.zeros(T // 2 + 1, np.uint8) for P in places}
    ticks = {P: np.zeros(T // 2 + 1, np.int64) for P in places}
    cnt = {P: 0 for P in places}
    act = []
    chk = set(1 << k for k in range(6, 40))
    places_l = list(places)
    for t in range(T):
        e = (t + c) & 1
        r = h.st[2]
        for P in places_l:
            if (P - e) & 1: continue
            k = (P - e) // 2 - h.J0
            streams[P][cnt[P]] = (r >> k) & 1; ticks[P][cnt[P]] = t; cnt[P] += 1
        if t in chk and t <= T // 2:
            act.append(h.active())
        h.step()
    return name, c, {P: (streams[P][:cnt[P]], ticks[P][:cnt[P]]) for P in places}, act

# ------------------------------------------------------------------ measures
def chance_blocks(k, M, w):
    a = 1.0 - w; tot = 0.0
    for j in range(k + 1):
        p = (w ** j) * (a ** (k - j))
        if p <= 0: continue
        tot += math.comb(k, j) * (-math.expm1(M * math.log1p(-p)))
    return tot

def wr_of(x, Ls=LS):
    x = np.asarray(x, dtype=np.uint8); n = x.size
    c = np.zeros(n + 1, np.int64); np.cumsum(x, out=c[1:])
    w = c[-1] / n if n else 0
    out = {}
    if w <= 0 or w >= 1: return out, float(w)
    for L in Ls:
        if 10 * L > n: continue
        win = (c[L:] - c[:-L]).astype(np.float64) - L * w
        out[str(L)] = round(float(np.mean(win * win) / (L * (1 - w) * w)), 4)
    return out, float(w)

def band(L, n):
    return max(0.05, 3 * math.sqrt(2 * L / n))

def find_period(y, qmax):
    """smallest q <= qmax with y[n + q] == y[n] for all n in y (exact), by FFT of mismatches."""
    y = np.asarray(y, dtype=np.float64); n = y.size
    if n < 2 * qmax: qmax = n // 2
    s = y.sum()
    if s == 0 or s == n: return 1
    L = 1 << int(math.ceil(math.log2(2 * n)))
    F = np.fft.rfft(y, L)
    ac = np.fft.irfft(F * np.conj(F), L)[:qmax + 1]
    cs = np.concatenate([[0], np.cumsum(y)])
    for q in range(1, qmax + 1):
        m = n - q
        mis = (cs[m] - cs[0]) + (cs[n] - cs[q]) - 2 * ac[q]
        if abs(mis) < 0.5:
            if np.array_equal(y[q:], y[:-q]): return q
    return None

def measure(x, blocks=True, lock=True):
    x = np.ascontiguousarray(x, dtype=np.uint8); n = x.size
    ones = int(x.sum()); w = ones / n; a = 1 - w
    q4 = n // 4
    out = dict(ticks=n, share=round(w, 5),
               share_quarters=[round(float(x[i * q4:(i + 1) * q4].mean()), 5) for i in range(4)])
    if lock:
        tail = x[-min(n // 4, 1 << 18):]
        out["tail_period"] = find_period(tail, min(1 << 16, tail.size // 2))
    if w <= 0 or w >= 1:
        out["verdict"] = "rigid (all alike)"; return out
    out["WR"], _ = wr_of(x)
    out["WR_last_half"], _ = wr_of(x[n // 2:])
    th = {}
    for m in (2, 3, 4):
        per = [wr_of(x[r::m])[0] for r in range(m)]
        keys = per[0].keys()
        th[str(m)] = dict(min={L: min(p.get(L, 9e9) for p in per) for L in keys},
                          max={L: max(p.get(L, -1) for p in per) for L in keys},
                          shares=[round(float(x[r::m].mean()), 4) for r in range(m)])
    out["thinned"] = th
    out["NB_over_2aw"] = {str(d): round(float(np.count_nonzero(x[d:] != x[:-d]) / (n - d) / (2 * a * w)), 4)
                          for d in LAGS if d < n}
    if blocks and n > 1 << 17:
        codes = np.zeros(n - 15, np.uint32)
        for j in range(16): codes = (codes << np.uint32(1)) | x[j:n - 15 + j].astype(np.uint32)
        nz = int(np.count_nonzero(np.bincount(codes, minlength=1 << 16)))
        out["blocks16"] = [nz, round(chance_blocks(16, codes.size, w), 1)]
    out["verdict"] = verdict(out)
    return out

def verdict(m):
    if m.get("tail_period") is not None: return "rigid (locks)"
    wr = m.get("WR", {})
    if not wr: return "rigid"
    if "1000" in wr and wr["1000"] < 0.05: return "rigid"
    n = m["ticks"]; ok = True
    for L, v in wr.items():
        if abs(v - 1) > band(int(L), n): ok = False
    for mm, d in m["thinned"].items():
        nn = n // int(mm)
        for L in d["min"]:
            if abs(d["min"][L] - 1) > band(int(L), nn) or abs(d["max"][L] - 1) > band(int(L), nn): ok = False
    return "forgets (within band)" if ok else "in between"

# ------------------------------------------------------------------ unpacked engine (checks)
def unpacked_run(perm, sh, N, cells, T, ring=True):
    """plain arrays: state[t] shape (N, 3); returns written values a[t, m] (slot r after gate)."""
    st = np.zeros((N, 3), np.uint8)
    C = N // 2; first = C - len(cells) // 2
    for i, w in enumerate(cells): st[first + i] = w
    A = np.zeros((T, N), np.uint8)
    for t in range(T):
        p, q, r = st[:, 0], st[:, 1], st[:, 2]
        r2 = r ^ (1 - (p | q))
        A[t] = r2
        w = [p, q, r2]; w = [w[perm[j]] for j in range(3)]
        st = np.stack([np.roll(w[j], sh[j]) for j in range(3)], axis=1)
    return A

def check_G6(perm, sh, N=64, T=60):
    A = unpacked_run(perm, sh, N, block_start(15), T)
    sp, sq, sr = sh
    bad = 0; tot = 0
    for t in range(3, T):
        for m in range(N):
            if perm == TURN_A:
                v = A[t - 3, (m - sr - sp - sq) % N] ^ (1 - (A[t - 2, (m - sp - sq) % N] | A[t - 1, (m - sq) % N]))
            else:
                v = A[t - 3, (m - sr - sq - sp) % N] ^ (1 - (A[t - 1, (m - sp) % N] | A[t - 2, (m - sq - sp) % N]))
            tot += 1; bad += int(v != A[t, m])
    return bad, tot

# ------------------------------------------------------------------ SELFTEST
def selftest():
    res = {}
    T = 1 << 13; places = (0, 10, 100, 1000)
    for perm, sh in ((TURN_A, (-1, 1, -1)), (TURN_A, (1, -1, 1)), (TURN_B, (-1, 1, 1))):
        for name, cells in (("ONE-r", ONE["ONE-r"]), ("ONE-p", ONE["ONE-p"]), ("BLOCK-15", block_start(15))):
            N = 2 * T + 4096; C = T + 2048
            step, M = mk(N, perm, sh)
            s = ring_state(N, C, cells)
            ref = {P: np.zeros(T, np.uint8) for P in places}
            for t in range(T):
                for P in places: ref[P][t] = (s[2] >> (C + P)) & 1
                s = step(s)
            ok = True
            for c in (0, 1):
                _, _, st, _ = half_job((name, perm, sh, cells, c, T, places, "bg"))
                for P in places:
                    x, tk = st[P]
                    if not np.array_equal(ref[P][tk], x): ok = False
            # the half not seeded by one place follows the background exactly (G4)
            res[f"{perm} {sh} {name}"] = ok
            log("selftest", perm, sh, name, ok)
    # fed ticks: half engine with masking against the masked ring
    T = 1 << 12; N = 2 * T + 4096; C = T + 2048; k = 15; cells = block_start(k)
    step, M = mk(N, TURN_A, (-1, 1, -1)); s = ring_state(N, C, cells)
    ref = {P: np.zeros(T, np.uint8) for P in places}
    lo0 = C - k // 2; hi0 = lo0 + k - 1
    for t in range(T):
        for P in places: ref[P][t] = (s[2] >> (C + P)) & 1
        s = step(s)
        m = ((1 << (hi0 - lo0 + 1 + 2 * (t + 1))) - 1) << (lo0 - t - 1)
        s = tuple(v & m for v in s)
    ok = True
    for c in (0, 1):
        _, _, st, _ = half_job(("x", TURN_A, (-1, 1, -1), cells, c, T, places, "ticks"))
        for P in places:
            x, tk = st[P]
            if not np.array_equal(ref[P][tk], x): ok = False
    res["fed ticks BLOCK-15"] = ok; log("selftest fed ticks", ok)
    # G6 on the unpacked engine, all 54 wirings
    g6 = {}
    for perm in (TURN_A, TURN_B):
        for sh in itertools.product((-1, 0, 1), repeat=3):
            b, tot = check_G6(perm, sh)
            g6[f"{perm} {sh}"] = b
    res["G6_mismatches_all_54"] = sum(g6.values()); log("G6 mismatches over 54 wirings:", sum(g6.values()))
    # unpacked against packed ring for two wirings
    for perm, sh in ((TURN_A, (-1, 1, -1)), (TURN_B, (0, -1, 0))):
        N = 64; T = 200; A = unpacked_run(perm, sh, N, block_start(15), T)
        step, M = mk(N, perm, sh); s = ring_state(N, N // 2, block_start(15))
        ok = True
        for t in range(T):
            p, q, r = s
            r2 = r ^ (~(p | q) & M)
            row = np.array([(r2 >> m) & 1 for m in range(N)], np.uint8)
            if not np.array_equal(row, A[t]): ok = False
            s = step(s)
        res[f"unpacked vs packed {perm} {sh}"] = ok
    return res

# ------------------------------------------------------------------ R1
R1_PLACES = (0, 10, 100, 1000)

def r1_jobs(T):
    jobs = []
    A = TURN_A; F = (-1, 1, -1)
    for name in ("ONE-p", "ONE-q", "ONE-r"):
        jobs.append((name, A, F, ONE[name], 0, T, R1_PLACES, "bg"))
    for k in (3, 7, 15, 63):
        for c in (0, 1): jobs.append((f"BLOCK-{k}", A, F, block_start(k), c, T, R1_PLACES, "bg"))
    for c in (0, 1): jobs.append(("ALT-63", A, F, block_start(63, "sqrt3"), c, T, R1_PLACES, "bg"))
    for c in (0, 1): jobs.append(("MIRROR-BLOCK-63", A, (1, -1, 1), block_start(63), c, T, R1_PLACES, "bg"))
    return jobs

def r1_assemble(results, T):
    by = {}
    for name, c, st, act in results:
        by.setdefault(name, {})[c] = (st, act)
    out = {}
    for name, halves in by.items():
        o = {}
        for P in R1_PLACES:
            if len(halves) == 1:
                (c,) = halves.keys(); x, tk = halves[c][0][P]
                o[str(P)] = dict(read=f"half c={c}: ticks t with t = {P} + {c} (mod 2), {x.size} ticks",
                                 m=measure(x))
            else:
                full = np.zeros(T, np.uint8)
                for c in (0, 1):
                    x, tk = halves[c][0][P]; full[tk] = x
                o[str(P)] = dict(read="every tick", m=measure(full))
        o["active"] = {str(c): halves[c][1] for c in halves}
        out[name] = o
    return out

# ------------------------------------------------------------------ R2
def r2_job(a):
    name, cells, T = a
    perm, sh = TURN_A, (-1, 1, -1)
    N = 2 * T + 1024; C = T + 512
    step, M = mk(N, perm, sh); s = ring_state(N, C, cells)
    bg = (0, 0, 0)
    places = (0, T // 16, -T // 16, T // 8, -T // 8, 1, -1)
    rec = {P: np.zeros(T, np.uint8) for P in places}
    edges = []; strips = {}
    checks = set(range(0, T + 1, 1 << 10)) | {1 << k for k in range(4, 17)}
    for t in range(T + 1):
        if t in checks:
            b = [M if v else 0 for v in bg]
            diff = (s[0] ^ b[0]) | (s[1] ^ b[1]) | (s[2] ^ b[2])
            lo = (diff & -diff).bit_length() - 1 - C if diff else None
            hi = diff.bit_length() - 1 - C if diff else None
            edges.append((t, lo, hi))
            if t >= 1 << 12 and t in {1 << k for k in range(12, 17)} and diff:
                L = hi - lo + 1; ss = []
                for i in range(16):
                    a0 = C + lo + i * L // 16; a1 = C + lo + (i + 1) * L // 16
                    mm = (1 << (a1 - a0)) - 1
                    vr = (s[2] >> a0) & mm; d = (diff >> a0) & mm
                    v3 = sum(((x >> a0) & mm).bit_count() for x in s)
                    ss.append(dict(r=round(vr.bit_count() / (a1 - a0), 4), three=round(v3 / (3 * (a1 - a0)), 4),
                                   off_bg=round(d.bit_count() / (a1 - a0), 4)))
                strips[str(t)] = ss
        if t == T: break
        for P in places: rec[P][t] = (s[2] >> (C + P)) & 1
        s = step(s); bg = bg_step(bg, perm)
    ms = {}
    for P in places:
        x = rec[P][T // 2:]
        if name == "ONE-r":
            x = rec[P][T // 2 + ((P - T // 2) % 2)::2]  # seeded half only
        ms[str(P)] = measure(x, blocks=False)
    return name, edges, strips, ms

# ------------------------------------------------------------------ R3
def r3_job(a):
    perm, sh, k, fed, T = a
    N = 2 * T + 1024; C = T + 512
    step, M = mk(N, perm, sh); cells = block_start(k); s = ring_state(N, C, cells)
    bg = (0, 0, 0); lo0 = C - k // 2; hi0 = lo0 + k - 1
    places = (0, 50)
    rec = {P: np.zeros(T, np.uint8) for P in places}
    for t in range(T):
        for P in places: rec[P][t] = (s[2] >> (C + P)) & 1
        s = step(s); bg = bg_step(bg, perm)
        if fed == "ticks":
            m = ((1 << (hi0 - lo0 + 1 + 2 * (t + 1))) - 1) << (lo0 - t - 1)
            s = tuple(v & m for v in s)
    if fed == "bg":
        b = [M if v else 0 for v in bg]
    else:
        b = None
    # inner quarter of the cone off the background (bg) / changing in the last 840 ticks is not kept;
    # we report the place streams' tails
    if b is not None:
        diff = (s[0] ^ b[0]) | (s[1] ^ b[1]) | (s[2] ^ b[2])
        a0 = C - T // 8; mm = (1 << (T // 4)) - 1
        inner = ((diff >> a0) & mm).bit_count() / (T // 4)
    else:
        inner = None
    out = {}
    for P in places:
        y = rec[P][T // 2:]
        per = find_period(y, 2048)
        w, _ = wr_of(y, (10, 100))
        out[str(P)] = dict(tail_period=per, share=round(float(y.mean()), 5),
                           share_over_period=(f"{int(y[-per:].sum())}/{per}" if per else None),
                           WR=w, half_shares=[round(float(y[r::2].mean()), 4) for r in range(2)])
    return dict(perm=perm, sh=sh, k=k, fed=fed, inner_off_bg=inner, places=out,
                offsets_d=d_of(perm, sh))

def d_of(perm, sh):
    sp, sq, sr = sh
    if perm == TURN_A:
        d1, d2 = sq, sp + sq
    else:
        d1, d2 = sp, sp + sq
    return (d1, d2, sp + sq + sr)

# ------------------------------------------------------------------ R5
def r5_job(a):
    name, cells, sea, T = a
    perm, sh = TURN_A, (-1, 1, -1)
    N = 2 * T + 1024; C = T + 512
    step, M = mk(N, perm, sh); s = ring_state(N, C, cells, sea)
    bg = tuple(sea)
    k = len(cells); start_ones = sum(sum(w) for w in cells)
    rec = np.zeros(T, np.uint8)
    snaps = []
    for t in range(T + 1):
        if t in {1 << j for j in range(8, 30)}:
            b = [M if v else 0 for v in bg]
            diff = (s[0] ^ b[0]) | (s[1] ^ b[1]) | (s[2] ^ b[2])
            a0 = C - t // 8; mm = (1 << (t // 4)) - 1
            vals = [(x >> a0) & mm for x in s]
            d = (diff >> a0) & mm
            snaps.append(dict(t=t, inner_off_bg=round(d.bit_count() / (t // 4), 4),
                              share_r=round(vals[2].bit_count() / (t // 4), 4),
                              share_three=round(sum(v.bit_count() for v in vals) / (3 * (t // 4)), 4)))
        if t == T: break
        rec[t] = (s[2] >> C) & 1
        s = step(s); bg = bg_step(bg, perm)
    x = rec[T // 2:]
    return name, dict(start_share_three=round(start_ones / (3 * k), 4), sea=sea, snaps=snaps,
                      place0_last_half=measure(x, blocks=False),
                      place0_halves=[round(float(x[r::2].mean()), 4) for r in range(2)])

def r5_ring_job(a):
    name, N, st, T = a
    step, M = mk(N, TURN_A, (-1, 1, -1))
    s = st; share0 = sum(v.bit_count() for v in s) / (3 * N)
    rec = np.zeros(T, np.uint8); tot = np.zeros(T // 1024, np.float64)
    for t in range(T):
        rec[t] = s[2] & 1
        if t % 1024 == 0: tot[t // 1024] = sum(v.bit_count() for v in s) / (3 * N)
        s = step(s)
    return name, dict(N=N, start_share_three=round(share0, 4), place0=measure(rec[T // 4:], blocks=False),
                      ring_share_three_mean_after_quarter=round(float(tot[len(tot) // 4:].mean()), 4),
                      ring_share_three_min_max_after_quarter=[round(float(tot[len(tot) // 4:].min()), 4),
                                                              round(float(tot[len(tot) // 4:].max()), 4)])

def conserved_counts(N, perm, sh, periods=(1, 2, 3, 4, 6, 12)):
    """additive counts sum_i f_{tau, parity(i)}(w_i) conserved by the step on a ring of N (every
    state), f tick-dependent with period p; returns dimension of solutions beyond those not depending
    on a place's wires."""
    step, M = mk(N, perm, sh)
    S = 1 << (3 * N)
    par = 2 if N % 2 == 0 else 1
    def counts(st):
        v = np.zeros((par, 8))
        for i in range(N):
            w = ((st[0] >> i) & 1) * 4 + ((st[1] >> i) & 1) * 2 + ((st[2] >> i) & 1)
            v[i % par, w] += 1
        return v.ravel()
    rows_now = []; rows_next = []
    for code in range(S):
        st = (code & ((1 << N) - 1), (code >> N) & ((1 << N) - 1), (code >> 2 * N) & ((1 << N) - 1))
        rows_now.append(counts(st)); rows_next.append(counts(step(st)))
    A0 = np.array(rows_now); A1 = np.array(rows_next)
    D = 8 * par
    out = {}
    for p in periods:
        # unknowns f_tau (tau = 0..p-1), each D values; equations A1 f_{tau+1} - A0 f_tau = 0
        nU = D * p
        blocks = []
        for tau in range(p):
            Mx = np.zeros((S, nU))
            Mx[:, ((tau + 1) % p) * D:((tau + 1) % p + 1) * D] += A1
            Mx[:, tau * D:(tau + 1) * D] -= A0
            blocks.append(Mx)
        Mx = np.vstack(blocks)
        sv = np.linalg.svd(Mx, compute_uv=False)
        null = nU if sv[0] == 0 else int(np.sum(sv < 1e-8 * sv[0])) + max(0, nU - len(sv))
        # trivial: f not depending on the wires: per (tau, parity) a constant: these are in the null
        # space only in the combinations that are conserved; count them the same way
        nT = par * p
        Tm = []
        for tau in range(p):
            Mt = np.zeros((S, nT))
            a1 = A1.reshape(S, par, 8).sum(2); a0 = A0.reshape(S, par, 8).sum(2)
            Mt[:, ((tau + 1) % p) * par:((tau + 1) % p + 1) * par] += a1
            Mt[:, tau * par:(tau + 1) * par] -= a0
            Tm.append(Mt)
        Tm = np.vstack(Tm); svt = np.linalg.svd(Tm, compute_uv=False)
        nullt = nT if svt[0] == 0 else int(np.sum(svt < 1e-8 * svt[0])) + max(0, nT - len(svt))
        out[str(p)] = dict(solutions=null, trivial=nullt, beyond_trivial=null - nullt)
    return out

# ------------------------------------------------------------------ R7
def r7_job(a):
    perm, sh, N, k, T, late = a
    cells = block_start(k)
    res = dict(perm=perm, sh=sh, N=N, k=k)
    # (a) open line of N places, places beyond its ends held at ticks: a ring of N + 8, mask [4, N+4)
    NA = N + 8; stepA, MA = mk(NA, perm, sh); off = 4
    maskA = ((1 << N) - 1) << off
    sA = ring_state(NA, off + N // 2, cells); sA = tuple(v & maskA for v in sA)
    # (b) ring of N
    stepB, MB = mk(N, perm, sh); sB = ring_state(N, N // 2, cells)
    nz = [j for j in range(3) if sh[j] != 0]
    xa = np.zeros(T, np.uint8); xb = np.zeros(T, np.uint8)
    crossB = np.zeros(T, np.uint8); leaveA = np.zeros(T, np.uint8)
    histA = {}; lockA = None
    for t in range(T):
        xa[t] = (sA[2] >> (off + N // 2)) & 1; xb[t] = (sB[2] >> (N // 2)) & 1
        # crossing the join in (b): after gate and turn, the wires in slots with s=+1 at place N-1 and
        # with s=-1 at place 0 cross
        p, q, r = sB; r2 = r ^ (~(p | q) & MB); w = (p, q, r2); w = [w[perm[j]] for j in range(3)]
        c = 0
        for j in nz:
            c += (w[j] >> (N - 1)) & 1 if sh[j] == 1 else w[j] & 1
        crossB[t] = c
        p, q, r = sA; r2 = r ^ (~(p | q) & MA); w = (p, q, r2); w = [w[perm[j]] for j in range(3)]
        c = 0
        for j in nz:
            c += (w[j] >> (off + N - 1)) & 1 if sh[j] == 1 else (w[j] >> off) & 1
        leaveA[t] = c
        sB = stepB(sB); sA = tuple(v & maskA for v in stepA(sA))
        if lockA is None:
            key = sA
            if key in histA: lockA = (histA[key], t + 1 - histA[key])
            else:
                histA[key] = t + 1
                if len(histA) > 20000: histA.clear()
    def place_m(x):
        y = x[T // 2:]
        per = find_period(y, 4096)
        w, sh_ = wr_of(y, (10, 100, 1000))
        return dict(tail_period=per, share=round(float(y.mean()), 5), WR=w,
                    verdict=("locks" if per else ("forgets" if w and all(abs(v - 1) < band(int(L), y.size) for L, v in w.items()) else "in between")))
    res["open_fed_ticks"] = place_m(xa); res["ring"] = place_m(xb)
    res["open_line_state_repeats"] = lockA
    nzc = len(nz)
    def cross_stats(c):
        first = int(np.argmax(c > 0)) if c.any() else None
        y = c[T // 2:].astype(np.float64)
        wins = y[: (y.size // N) * N].reshape(-1, N).sum(1) if N <= y.size else y
        ones = (c[T // 2:] > 0).astype(np.uint8)
        wr, _ = wr_of(ones, (10, 100, 1000))
        return dict(wires_crossing_per_tick=nzc, first_tick_a_bit_crosses=first,
                    ones_per_tick_last_half=round(float(y.mean()), 4),
                    share_of_ticks_with_a_one=round(float(ones.mean()), 4),
                    per_window_of_N_mean_sd=[round(float(wins.mean()), 2), round(float(wins.std()), 2)],
                    WR_of_ticks_with_a_one=wr)
    res["join_ring"] = cross_stats(crossB); res["ends_open"] = cross_stats(leaveA)
    if late:
        # (1) late closing: open run until the open line's state repeats (or Tl ticks), then join
        Tl = 1 << 15
        sA = ring_state(NA, off + N // 2, cells); sA = tuple(v & maskA for v in sA)
        hist = {}; t = 0; lock_t = None
        while t < Tl:
            if sA in hist: lock_t = (t, t - hist[sA]); break
            hist[sA] = t
            sA = tuple(v & maskA for v in stepA(sA)); t += 1
        # join: the N places become a ring
        sJ = tuple((v >> off) & ((1 << N) - 1) for v in sA)
        ends = [((v >> 0) & 1, (v >> (N - 1)) & 1) for v in sJ]
        # reference: the open run continued, to find when the place departs from it
        xo = np.zeros(1 << 16, np.uint8); xj = np.zeros(1 << 16, np.uint8)
        sO = sA; sR = sJ
        for u in range(1 << 16):
            xo[u] = (sO[2] >> (off + N // 2)) & 1; xj[u] = (sR[2] >> (N // 2)) & 1
            sO = tuple(v & maskA for v in stepA(sO)); sR = stepB(sR)
        dep = int(np.argmax(xo != xj)) if (xo != xj).any() else None
        y = xj[1 << 15:]; per = find_period(y, 4096); w, _ = wr_of(y, (10, 100, 1000))
        res["late_join"] = dict(open_state_repeats_at=lock_t, ends_at_join=ends,
                                place_departs_from_open_after=dep,
                                departs_in_units_of_N=(round(dep / N, 2) if dep is not None else None),
                                after_join_last_half=dict(tail_period=per, share=round(float(y.mean()), 5), WR=w))
    return res

def smallest_nets():
    out = {}
    for N in (1, 2, 3):
        for perm in (TURN_A, TURN_B):
            for sh in itertools.product((-1, 0, 1), repeat=3):
                if N == 1 and sh != (0, 0, 0): continue
                if N == 2 and any(s == -1 for s in sh): continue   # -1 = +1 on a ring of 2
                step, M = mk(N, perm, sh)
                S = 1 << (3 * N); seen = {}; cycles = []
                def enc(st): return st[0] | (st[1] << N) | (st[2] << 2 * N)
                nxt = []
                for code in range(S):
                    st = (code & M, (code >> N) & M, (code >> 2 * N) & M)
                    nxt.append(enc(step(st)))
                vis = [False] * S
                for c0 in range(S):
                    if vis[c0]: continue
                    L = 0; c = c0
                    while not vis[c]: vis[c] = True; c = nxt[c]; L += 1
                    cycles.append(L)
                def cyc_of(code):
                    c = nxt[code]; L = 1
                    while c != code: c = nxt[c]; L += 1
                    return L
                ones = {f"bit on {'pqr'[j]}": cyc_of(1 << (j * N)) for j in range(3)}
                out[f"N={N} {perm} {sh}"] = dict(states=S, cycle_lengths=sorted(cycles, reverse=True),
                                                 one_bit_cycle=ones, all_ticks_cycle=cyc_of(0))
    return out


# ------------------------------------------------------------------ R7V: the join as a horizon
JOIN_MODES = ("ring", "held", "ticks", "nor2", "nand2", "valve_nor", "valve_nand", "or_dir", "or_all", "clock")
JOIN_DEF = {
    "ring": "(b) plain join: what arrives at one far edge enters at the other unchanged",
    "held": "(a) the open line: places beyond the two ends held at ticks; their gates fire, so every entering wire carries what an all-ticks place hands on after one gate and one turn ((0,1,0) for turn A, (1,0,0) for turn B), whatever arrives (checked equal to the masked line, every tick)",
    "ticks": "(c) passes only ticks: whatever arrives, a tick (0) enters on every crossing wire",
    "nor2": "(d) NOR valve per slot: each crossing slot's entering wire = NOR(this tick's arrival, the same slot's arrival one tick before); one stored bit a crossing slot, put in",
    "nand2": "(d) NAND valve per slot: as nor2 with NAND",
    "valve_nor": "(d') ONE gate at the join: it reads the first two wires arriving this tick (slot order p, q, r over both directions; if only one wire crosses, that wire now and one tick before, a stored bit put in) and writes their NOR into the first entering wire (slot order); every other entering wire carries a tick",
    "valve_nand": "(d') as valve_nor with NAND",
    "or_dir": "(e) a mark that something came: every wire entering in one direction carries the OR of the wires arriving in that direction this tick",
    "or_all": "(e') as or_dir, the OR taken over every wire crossing either way",
    "clock": "(f) lets nothing through, keeps time: every entering wire carries what an all-ticks place carries in that slot at that tick (the background's period-four cycle), independent of what arrives",
}

def r7v_job(a):
    perm, sh, N, cells, T, mode, delay = a[:7]
    M = (1 << N) - 1
    s = ring_state(N, N // 2, cells)
    bg = (0, 0, 0); prev = {j: 0 for j in range(3)}
    held = bg_step((0, 0, 0), perm)
    plus = [j for j in range(3) if sh[j] == 1]; minus = [j for j in range(3) if sh[j] == -1]
    cross = sorted(plus + minus)
    pipe = {j: [0] * delay for j in cross}   # return path of `delay` extra ticks, started all ticks
    x = np.zeros(T, np.uint8); arr = np.zeros(T, np.uint8); ent = np.zeros(T, np.uint8)
    def rot(v, d):
        d %= N
        return ((v << d) | (v >> (N - d))) & M if d else v
    for t in range(T):
        x[t] = (s[2] >> (N // 2)) & 1
        p, q, r = s
        r2 = r ^ (~(p | q) & M)
        w = (p, q, r2); w = [w[perm[j]] for j in range(3)]
        bgn = bg_step(bg, perm)
        A = {}
        for j in plus: A[j] = (w[j] >> (N - 1)) & 1
        for j in minus: A[j] = w[j] & 1
        moved = [rot(w[j], sh[j]) for j in range(3)]
        e = {}
        allarr = [A[j] for j in cross]
        if mode in ("valve_nor", "valve_nand") and cross:
            if len(cross) >= 2: u, v = A[cross[0]], A[cross[1]]
            else: u, v = A[cross[0]], prev[cross[0]]
            g = 1 - (u | v) if mode == "valve_nor" else 1 - (u & v)
            for j in cross: e[j] = 0
            e[cross[0]] = g
        else:
            for j in cross:
                grp = plus if j in plus else minus
                v = A[j]
                if mode == "ring": e[j] = v
                elif mode == "held": e[j] = held[j]
                elif mode == "ticks": e[j] = 0
                elif mode == "nor2": e[j] = 1 - (v | prev[j])
                elif mode == "nand2": e[j] = 1 - (v & prev[j])
                elif mode == "or_dir": e[j] = int(any(A[i] for i in grp))
                elif mode == "or_all": e[j] = int(any(allarr))
                elif mode == "clock": e[j] = bgn[j]
        for j in cross: prev[j] = A[j]
        if delay:
            for j in cross:
                pipe[j].append(e[j]); e[j] = pipe[j].pop(0)
        for j in plus:
            moved[j] = (moved[j] & ~1) | e[j]
        for j in minus:
            moved[j] = (moved[j] & ~(1 << (N - 1))) | (e[j] << (N - 1))
        arr[t] = sum(allarr); ent[t] = sum(e[j] for j in cross)
        s = tuple(moved); bg = bgn
    y = x[T // 2:]
    per = find_period(y, 4096); w, _ = wr_of(y, (10, 100, 1000))
    ok = bool(w) and all(abs(v - 1) < band(int(L), y.size) for L, v in w.items())
    th = [wr_of(y[r::2], (10, 100))[0] for r in range(2)]
    return dict(perm=perm, sh=sh, mode=mode, delay=delay, tag=a[7] if len(a) > 7 else None,
                crossing_wires=len(cross),
                inner=dict(tail_period=per, share=round(float(y.mean()), 5), WR=w, thinned2=th,
                           verdict="locks" if per else ("forgets" if ok else "in between")),
                arriving_ones_per_tick=round(float(arr[T // 2:].mean()), 4),
                entering_ones_per_tick=round(float(ent[T // 2:].mean()), 4))

def many_starts(n):
    """n named starts: a block of 15 places, wire j gets bits (s*45 + j*15) .. of sqrt(2), s = 0..n-1."""
    out = []
    for st in range(n):
        w = [sqrt_bits(2, 15, st * 45 + j * 15) for j in range(3)]
        out.append([((w[0] >> i) & 1, (w[1] >> i) & 1, (w[2] >> i) & 1) for i in range(15)])
    return out

def ways_lost(mode, kp, km):
    """arrival patterns per entering pattern, per tick (worst case over entering values), by hand."""
    k = kp + km
    if k == 0: return "no wire crosses"
    return {"ring": "1 (one-to-one)",
            "ticks": f"all {2**k} arrival patterns give the one entering pattern (everything lost)",
            "held": f"all {2**k} arrival patterns give the one entering pattern (everything lost)",
            "valve_nor": f"of {2**k} arrival patterns (with the stored bit if one wire) the gate reads two: 3 of their 4 values give a tick, 1 a bit; the rest is lost",
            "valve_nand": f"the gate reads two: 3 of 4 give a bit, 1 a tick; the rest is lost",
            "nor2": f"per slot the pair (arrival, last arrival) has 4 values and 2 answers: 3 pairs give a tick, 1 a bit",
            "nand2": f"per slot 4 pairs, 2 answers: 3 pairs give a bit, 1 a tick",
            "or_dir": f"per direction, {2**kp - 1 if kp else 0} of {2**kp} patterns (plus) and {2**km - 1 if km else 0} of {2**km} (minus) give 'a bit came'",
            "or_all": f"{2**k - 1} of {2**k} patterns give 'a bit came', 1 gives a tick",
            "clock": f"all {2**k} arrival patterns give the same entering pattern (the clock's); nothing passes"}[mode]


import pickle
def pmap(fn, jobs, key):
    """parallel by shards launched from the shell (multiprocessing pools do not run here):
    SHARD=k/n computes jobs i with i % n == k and stores them; SHARD=assemble collects; no SHARD: serial."""
    sh = os.environ.get("SHARD")
    d = os.path.join(HERE, "results", "shards"); os.makedirs(d, exist_ok=True)
    if sh == "assemble":
        got = {}
        for fn_ in os.listdir(d):
            if fn_.startswith(key + "__"):
                got.update(pickle.load(open(os.path.join(d, fn_), "rb")))
        missing = [i for i in range(len(jobs)) if i not in got]
        if missing: raise RuntimeError(f"{key}: {len(missing)} jobs missing")
        return [got[i] for i in range(len(jobs))]
    if sh:
        k, n = map(int, sh.split("/"))
        res = {}
        for i, j in enumerate(jobs):
            if i % n == k:
                res[i] = fn(j); log(key, "job", i, "done")
        pickle.dump(res, open(os.path.join(d, f"{key}__{k}.pkl"), "wb"))
        return None
    return [fn(j) for j in jobs]

# ------------------------------------------------------------------ main
def save(key, val):
    os.makedirs(os.path.join(HERE, "results"), exist_ok=True)
    p = os.path.join(HERE, "results", key + ".json")
    json.dump(val, open(p, "w"), indent=1, default=lambda o: o.item() if hasattr(o, "item") else str(o))

if __name__ == "__main__":
    parts = sys.argv[1:]
    if "SELFTEST" in parts and not os.environ.get("SHARD"):
        save("SELFTEST", selftest())
    if "BENCH" in parts:
        for T in (1 << 14, 1 << 15):
            t0 = time.time(); half_job(("b", TURN_A, (-1, 1, -1), block_start(63), 0, T, R1_PLACES, "bg"))
            log("half job T", T, round(time.time() - t0, 1), "s")
    if "R1" in parts or "R1SMALL" in parts:
        T = (1 << 22) if "R1" in parts else (1 << 16)
        jobs = r1_jobs(T)
        key = "R1" if "R1" in parts else "R1SMALL"
        res = pmap(half_job, jobs, key)
        if res is not None: save(key, r1_assemble(res, T))
    if "R1T" in parts:
        T = 1 << 20
        jobs = [("FEDTICKS-BLOCK-63", TURN_A, (-1, 1, -1), block_start(63), c, T, R1_PLACES, "ticks") for c in (0, 1)]
        res = pmap(half_job, jobs, "R1T")
        if res is not None: save("R1T", r1_assemble(res, T))
    if "R2" in parts:
        T = 1 << 16
        res = pmap(r2_job, [("BLOCK-63", block_start(63), T), ("ONE-r", ONE["ONE-r"], T)], "R2")
        if res is not None: save("R2", {n: dict(edges=e, strips=s, places=m) for n, e, s, m in res})
    if "R3" in parts:
        T = 1 << 14
        jobs = [(perm, sh, k, fed, T) for perm in (TURN_A, TURN_B) for sh in itertools.product((-1, 0, 1), repeat=3)
                for k in (15, 63) for fed in ("bg", "ticks")]
        res = pmap(r3_job, jobs, "R3")
        if res is not None: save("R3", res)
    if "R5" in parts:
        T = 1 << 16
        jobs = [("ALLBITS-63", block_start(63, "allbits"), (0, 0, 0), T),
                ("QUARTER-63", block_start(63, "quarter"), (0, 0, 0), T),
                ("RONLY-63", block_start(63, "ronly"), (0, 0, 0), T),
                ("SQRT2-63", block_start(63), (0, 0, 0), T),
                ("SEA-OF-BITS, TICKS-63", block_start(63, "ticks"), (1, 1, 1), T),
                ("SEA-OF-BITS, SQRT2-63", block_start(63), (1, 1, 1), T)]
        res = pmap(r5_job, jobs, "R5open")
        R5 = {n: v for n, v in res} if res is not None else None
        N = 127; T2 = 1 << 18
        w = [sqrt_bits(2, 2 * N, j * 2 * N) for j in range(3)]
        def ev(x): return sum(((x >> (2 * i)) & 1) << i for i in range(N))
        def od(x): return sum(((x >> (2 * i + 1)) & 1) << i for i in range(N))
        M = (1 << N) - 1
        rjobs = [("ring sqrt2 (about 1/2)", N, tuple(ev(x) for x in w), T2),
                 ("ring AND of two sqrt2 bits (about 1/4)", N, tuple(ev(x) & od(x) for x in w), T2),
                 ("ring OR of two sqrt2 bits (about 3/4)", N, tuple(ev(x) | od(x) for x in w), T2),
                 ("ring one bit on r", N, (0, 0, 1), T2),
                 ("ring all bits but one tick on r", N, (M, M, M ^ 1), T2)]
        rr = pmap(r5_ring_job, rjobs, "R5ring")
        if R5 is not None and rr is not None:
            R5["rings"] = {n: v for n, v in rr}
            save("R5", R5)
    if "R5C" in parts and not os.environ.get("SHARD"):
        out = {}
        for N in (3, 4):
            for perm, sh in ((TURN_A, (-1, 1, -1)), (TURN_A, (0, -1, 0)), (TURN_B, (-1, 1, 1))):
                out[f"N={N} {perm} {sh}"] = conserved_counts(N, perm, sh)
                log("R5C", N, perm, sh, out[f"N={N} {perm} {sh}"])
        save("R5C", out)
    if "R7" in parts:
        N = 1 << 10; T = 1 << 16
        jobs = [(perm, sh, N, 15, T, True) for perm in (TURN_A, TURN_B) for sh in itertools.product((-1, 0, 1), repeat=3)]
        res = pmap(r7_job, jobs, "R7")
        if res is not None: save("R7", res)
    if "R7V" in parts:
        N = 1 << 10; T = 1 << 16
        jobs = [(perm, sh, N, block_start(15), T, mode, 0) for perm in (TURN_A, TURN_B) for sh in itertools.product((-1, 0, 1), repeat=3)
                for mode in JOIN_MODES]
        res = pmap(r7v_job, jobs, "R7V")
        for r in (res or []):
            kp = sum(1 for v in r["sh"] if v == 1); km = sum(1 for v in r["sh"] if v == -1)
            r["lost_at_join"] = ways_lost(r["mode"], kp, km)
        if res is not None: save("R7V", dict(definitions=JOIN_DEF, runs=res))
    if "R7M" in parts:
        # how many starts each join keeps alive: 64 named starts, N = 256, 2^14 ticks
        N = 256; T = 1 << 14; ST = many_starts(64)
        jobs = [(perm, sh, N, ST[i], T, mode, 0, i) for perm, sh in ((TURN_A, (-1, 1, -1)), (TURN_A, (0, -1, 0)), (TURN_A, (0, 0, -1)),
                                                              (TURN_A, (-1, 0, -1)), (TURN_A, (-1, -1, 0)), (TURN_A, (-1, -1, 1)))
                for mode in JOIN_MODES for i in range(64)]
        res = pmap(r7v_job, jobs, "R7M")
        if res is not None: save("R7M", res)
    if "R7D" in parts:
        # return path of d extra ticks at a plain join, d = 0..18; 16 named starts; N = 256, 2^14 ticks
        N = 256; T = 1 << 14; ST = many_starts(16)
        jobs = [(perm, sh, N, ST[i], T, "ring", d, i) for perm, sh in ((TURN_A, (-1, 1, -1)), (TURN_A, (0, -1, 0)), (TURN_A, (0, 0, -1)),
                                                             (TURN_A, (-1, 0, -1)), (TURN_A, (-1, -1, 0)), (TURN_A, (-1, -1, 1)))
                for d in range(19) for i in range(16)]
        res = pmap(r7v_job, jobs, "R7D")
        if res is not None: save("R7D", res)
    if "R7S" in parts and not os.environ.get("SHARD"):
        save("R7S", smallest_nets())
    log("done", parts)
