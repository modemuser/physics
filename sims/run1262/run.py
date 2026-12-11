"""Run 1262: can a machine with no chance in it make a stream that strays like chance?

Ones and zeros only (tick 0, bit 1). Whole-number rules only. NO random numbers anywhere: the chance
reference values are textbook formulas (window ratio 1, neighbours 2*alpha*omega, the memoryless gap
law, the expected count of distinct blocks), computed, never drawn.

Straying D(n) = (ones in the first n ticks) - n*omega.
"""
import itertools, json, math, sys, time
import numpy as np

T0 = time.time()
HERE = __file__.rsplit("/", 1)[0]
N = 10_000_000
LS = (10, 100, 1000, 10_000, 100_000)
LAGS = (1, 2, 3, 5, 10, 100)
KMAX = 20
R = {"N_default": N, "streams": {}}

def log(*a):
    print(f"[{time.time() - T0:7.1f}s]", *a, flush=True)

# ------------------------------------------------------------------ whole-number helpers
def isqrt_vec(v):
    """Exact floor square root of an int64 array (values below 2**62)."""
    v = np.asarray(v, dtype=np.int64)
    r = np.floor(np.sqrt(v.astype(np.float64))).astype(np.int64)
    for _ in range(3):
        r = np.where(r * r > v, r - 1, r)
        r = np.where((r + 1) * (r + 1) <= v, r + 1, r)
    assert np.all(r * r <= v) and np.all((r + 1) * (r + 1) > v)
    return r

def carry_sqrt(a, n=N):
    """Carry stream of the amount sqrt(a) - floor(sqrt(a)), counter starting at nothing:
    ones in the first n ticks = isqrt(a n^2) - n*isqrt(a) (= floor(n * amount)), whole numbers only."""
    f = math.isqrt(a)
    k = np.arange(n + 1, dtype=np.int64)
    ones = isqrt_vec(a * k * k) - k * f
    x = np.diff(ones).astype(np.uint8)
    assert x.max() <= 1
    return x

# ------------------------------------------------------------------ the four measures
def chance_blocks(k, M, w):
    a = 1.0 - w
    tot = 0.0
    for j in range(k + 1):
        p = (w ** j) * (a ** (k - j))
        if p <= 0: continue
        tot += math.comb(k, j) * (-math.expm1(M * math.log1p(-p)))
    return tot

def h2(w):
    return 0.0 if w in (0.0, 1.0) else -(w * math.log2(w) + (1 - w) * math.log2(1 - w))

def measure(x, omega=None, omega_note="own share over all ticks"):
    x = np.ascontiguousarray(x, dtype=np.uint8)
    n = x.size
    c = np.zeros(n + 1, dtype=np.int64); np.cumsum(x, out=c[1:])
    own = int(c[-1]) / n
    w = own if omega is None else omega
    a = 1 - w
    out = dict(ticks=n, ones=int(c[-1]), own_share=own, omega_used=w, omega_note=omega_note)
    if w <= 0 or w >= 1:
        out["note"] = "all alike"; return out
    # M1 straying
    D = c[1:] - np.arange(1, n + 1, dtype=np.float64) * w
    cps = [10 ** e for e in range(3, 9) if 10 ** e <= n]
    if cps[-1] != n: cps.append(n)
    absD = np.abs(D)
    mx = {str(m): float(absD[:m].max()) for m in cps}
    out["max_straying"] = mx
    xs = np.log([m for m in cps]); ys = np.log([max(mx[str(m)], 1e-12) for m in cps])
    out["straying_slope_s"] = float(np.polyfit(xs, ys, 1)[0]) if len(cps) >= 2 else None
    out["max_straying_over_root_n_alpha_omega"] = {str(m): mx[str(m)] / math.sqrt(m * a * w) for m in cps}
    wr = {}
    for L in LS:
        if L * 10 > n: continue
        win = (c[L:] - c[:-L]).astype(np.float64) - L * w
        wr[str(L)] = float(np.mean(win * win) / (L * a * w))
    out["window_ratio"] = wr
    Lk = [int(L) for L in wr]
    if len(Lk) >= 2:
        out["window_variance_slope_2H"] = float(np.polyfit(np.log(Lk), np.log([wr[str(L)] * L for L in Lk]), 1)[0])
    # M2 neighbours (and lags)
    out["neighbours_over_2aw"] = {str(d): float(np.count_nonzero(x[d:] != x[:-d]) / (n - d) / (2 * a * w))
                                  for d in LAGS if d < n}
    # M3 gaps: bits between two ticks
    z = np.flatnonzero(x == 0)
    if z.size >= 2:
        g = np.diff(z) - 1
        cnt = np.bincount(g)
        G = cnt.size
        emp = cnt / g.size
        geo = a * w ** np.arange(G)
        tv = 0.5 * (np.abs(emp - geo).sum() + w ** G)
        out["gaps"] = dict(count=int(g.size), distinct_lengths=int(np.count_nonzero(cnt)), longest=int(G - 1),
                           tv_from_memoryless=float(tv),
                           shares_first=[round(float(e), 5) for e in emp[:8]],
                           memoryless_first=[round(float(e), 5) for e in geo[:8]])
    # M4 blocks
    blocks = {}; ent = {}
    codes = x.astype(np.uint32)
    for k in range(1, KMAX + 1):
        if k > 1:
            codes = (codes[:-1] << np.uint32(1)) | x[k - 1:].astype(np.uint32)
        bc = np.bincount(codes, minlength=1 << k)
        nz = bc[bc > 0]
        blocks[str(k)] = [int(nz.size), round(chance_blocks(k, codes.size, w), 1)]
        if k in (4, 8, 12, 16, 20):
            p = nz / codes.size
            ent[str(k)] = round(float(-(p * np.log2(p)).sum() / k) / h2(w), 4)
    out["blocks_distinct_vs_chance"] = blocks
    out["block_entropy_per_tick_over_h"] = ent
    out["verdict"] = verdict(out)
    return out

def verdict(m):
    wr = m["window_ratio"]
    nb = m["neighbours_over_2aw"]
    s = m.get("straying_slope_s")
    small = [wr[k] for k in wr if int(k) <= 10_000]
    if ("1000" in wr and wr["1000"] < 0.05) or (s is not None and s < 0.2):
        return "rigid"
    ok = (all(0.8 <= r <= 1.25 for r in small) and all(0.9 <= v <= 1.1 for v in nb.values())
          and m.get("gaps", {}).get("tv_from_memoryless", 1) < 0.02)
    b20 = m["blocks_distinct_vs_chance"].get("20")
    if b20 and b20[1] > 0:
        ok = ok and abs(b20[0] / b20[1] - 1) < 0.1
    return "chance-like" if ok else "in between"

def add(name, definition, put_in, x, omega=None, omega_note="own share over all ticks", **extra):
    t = time.time()
    m = measure(x, omega, omega_note)
    m.update(dict(exact_definition=definition, put_in=put_in, **extra))
    m["seconds"] = round(time.time() - t, 1)
    R["streams"][name] = m
    wr = m.get("window_ratio", {})
    log(f"{name:28s} share {m['own_share']:.5f} s {m.get('straying_slope_s', 0):.3f} "
        f"wr {[round(v, 3) for v in wr.values()]} nb1 {m.get('neighbours_over_2aw', {}).get('1', 0):.3f} "
        f"gapTV {m.get('gaps', {}).get('tv_from_memoryless', -1):.4f} "
        f"b20 {m.get('blocks_distinct_vs_chance', {}).get('20')} -> {m.get('verdict')}")
    json.dump(R, open(f"{HERE}/results.json", "w"), indent=1)

ONLY = set(sys.argv[1:])
def want(tag): return not ONLY or tag in ONLY
if ONLY:   # a part run adds to the results already there
    try: R = json.load(open(f"{HERE}/results.json"))
    except Exception: pass

# ------------------------------------------------------------------ S1 controls
if want("S1"):
    add("S1a ring of three", "x(n) = 0 if n mod 3 == 0 else 1 (one tick in three)", "the ring",
        np.tile(np.array([0, 1, 1], np.uint8), N // 3 + 1)[:N], omega=2 / 3, omega_note="exact 2/3")
    for a in (2, 3, 5, 7):
        amt = math.sqrt(a) - math.isqrt(a)
        add(f"S1b carry sqrt{a}", f"carry stream of sqrt({a}) - {math.isqrt(a)}: ones(n) = isqrt({a} n^2) - {math.isqrt(a)} n"
            + (" (= BOT-117's rule: x(n)=1 iff isqrt(2(n+1)^2) - isqrt(2n^2) = 2)" if a == 2 else ""),
            "the amount, through a whole-number rule on the tick count n", carry_sqrt(a), omega=amt,
            omega_note="exact amount (float for the reading)")
    k = np.arange(N, dtype=np.uint32)
    par = np.zeros(N, np.uint8)
    kk = k.copy()
    while kk.any():
        par ^= (kk & 1).astype(np.uint8); kk >>= 1
    add("S1c Thue-Morse", "x(n) = parity of the ones in the binary writing of n (the XOR of all wires of a counter)",
        "the counter and its XOR read-out; SECOND RIGID CONTROL", par, omega=0.5, omega_note="exact 1/2")
    m = 1 << 22
    t = time.time()
    r = math.isqrt(2 << (2 * m))       # floor(sqrt(2) * 2^m)
    bits = np.unpackbits(np.frombuffer(r.to_bytes((r.bit_length() + 7) // 8, "big"), np.uint8))
    bits = bits[np.argmax(bits):]       # drop leading zero padding
    digits = bits[1:m + 1]              # drop the integer part 1
    log("sqrt2 digits", round(time.time() - t, 1), "s", digits.size)
    add("S1d binary places of sqrt2", "the first 2^22 binary places of sqrt(2) after the point, floor(sqrt(2) 2^m) by isqrt",
        "CONTROL believed chance-like (normality of sqrt 2 is unproven); not a machine of the model", digits)

# ------------------------------------------------------------------ S2 NOR trees over carry streams
PRIMES = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89,
          97, 101, 103, 107, 109, 113, 127, 131]
if want("S2"):
    leaves = {}
    for depth in range(1, 6):
        lp = PRIMES[: 2 ** depth]
        lay = []; sh = []
        for p in lp:
            if p not in leaves: leaves[p] = carry_sqrt(p)
            lay.append(leaves[p]); sh.append(math.sqrt(p) - math.isqrt(p))
        while len(lay) > 1:
            lay = [(1 - (lay[i] | lay[i + 1])).astype(np.uint8) for i in range(0, len(lay), 2)]
            sh = [(1 - sh[i]) * (1 - sh[i + 1]) for i in range(0, len(sh), 2)]
        add(f"S2 NOR tree depth {depth}",
            f"balanced NOR tree, leaves the carry streams of sqrt(p) - floor(sqrt p) for p in {lp}, paired in order",
            "the tree shape, the leaf amounts (roots of the first primes), tick by tick alignment",
            lay[0], omega=sh[0], omega_note="Weyl limit share by hand: product of tick shares up the tree (WAL-144)")
    del leaves

# ------------------------------------------------------------------ S3 the growing graph (run 1257)
INPUTS = [(0, 0), (0, 1), (1, 0), (1, 1)]
def NOR(x, y): return int(not (x or y))

def pair_index(W, rule):
    G = W // 2
    if rule == "consecutive":
        a = np.arange(0, 2 * G, 2); b = a + 1; left = np.arange(2 * G, W)
    elif rule == "halves":
        a = np.arange(G); b = a + G; left = np.arange(2 * G, W)
    elif rule == "fold":
        a = np.arange(G); b = W - 1 - a; left = np.arange(G, W - G)
    return a, b, left

def grow(tab, nor_pos, rule, maxW):
    """Run 1257's layered graph from one gate fed two ticks. Returns the answers (NOR wires) per layer
    and the last layer."""
    tab = np.array(tab, dtype=np.uint8)
    layer = np.zeros(2, np.uint8)
    answers = []
    while 2 <= layer.size <= maxW:
        a, b, left = pair_index(layer.size, rule)
        out = tab[2 * layer[a] + layer[b]]
        answers.append(out[:, nor_pos].copy())
        layer = np.concatenate([out.reshape(-1), layer[left]])
    return answers, layer

NORX = [(0, 0, 1), (0, 1, 0), (1, 0, 0), (1, 1, 0)]  # inputs passed, NOR on the third wire
if want("S3"):
    for rule in ("halves", "fold", "consecutive"):
        t = time.time()
        answers, last = grow(NORX, 2, rule, 12_000_000)
        log("grew", rule, len(answers), "layers", last.size, "wires", round(time.time() - t, 1), "s")
        stream = np.concatenate(answers)
        add(f"S3 floor gate {rule}: answers in order made",
            "run 1257's floor gate (x, y, NOR(x, y)), one gate fed two ticks, pairing " + rule +
            ", odd wire carried to the end of the next layer; the NOR answers layer by layer, gate by gate",
            "the gate, the pairing, the odd-wire rule, the layering, the order of reading (gate order inside a layer)",
            stream, layers=len(answers))
        add(f"S3 floor gate {rule}: last layer across",
            "the same graph's last layer read across, wire by wire", "as above; a moment is a layer (put in)", last)
        # a place followed in time: gate k of each layer, from the first layer with at least K gates
        G = [x.size for x in answers]
        l0 = next(i for i, g in enumerate(G) if g >= 2000)
        K = G[l0]
        M = np.stack([answers[l][:K] for l in range(l0, len(answers))], axis=1)   # K places x T ticks
        T = M.shape[1]; w = M.mean(); aw = w * (1 - w)
        cnt = M.sum(axis=1)
        nbr = float(np.mean(M[:, 1:] != M[:, :-1]) / (2 * aw))
        ens = float(np.mean((cnt - T * w) ** 2) / (T * aw))
        # the causal chain: answer of gate g goes to the gate that reads its wire next layer
        R["streams"][f"S3 floor gate {rule}: a place in time"] = dict(
            exact_definition=f"place k = the k-th gate of each layer (k < {K}), layers {l0} to {len(answers) - 1}: {T} ticks a place; "
                             "pooled over the K places",
            put_in="which gate of the next layer counts as 'the same place' (gate index k): not causal; the graph does not say",
            ticks_per_place=T, places=K, pooled_share=float(w), neighbours_over_2aw_pooled=nbr,
            spread_over_places_of_count_over_T_a_w=ens,
            note="one tick per layer; a graph that widens by 3/2 a layer gives a place about log N ticks; no growth law can be fitted")
        log(f"place in time {rule}: T={T} K={K} share {w:.4f} nb {nbr:.3f} ens ratio {ens:.3f}")
        # causal chain: follow the NOR wire of gate g to the gate of the next layer that reads it
        Ws = [2]
        for l, ans in enumerate(answers[:-1]):
            Ws.append(3 * ans.size + (Ws[-1] - 2 * ans.size))
        def reader(wi, W):
            Gn = W // 2
            if rule == "halves":
                return wi if wi < Gn else (wi - Gn if wi < 2 * Gn else None)
            if rule == "fold":
                return wi if wi < Gn else (W - 1 - wi if wi >= W - Gn else None)
            return wi // 2 if wi < 2 * Gn else None
        chains = []
        for g0 in range(answers[l0].size):
            g = g0; chain = []
            for l in range(l0, len(answers)):
                chain.append(int(answers[l][g]))
                if l + 1 >= len(answers): break
                g = reader(3 * g + 2, Ws[l + 1])
                if g is None: break
            chains.append(chain)
        lens = [len(ch) for ch in chains]
        full = [ch for ch in chains if len(ch) == T]
        if full:
            Cm = np.array(full, np.uint8); wc = Cm.mean()
            R["streams"][f"S3 floor gate {rule}: a place in time"]["causal_chain"] = dict(
                definition="start at gate g of layer l0; the next tick is the answer of the gate of the next layer that reads "
                           "g's NOR wire (wire 3g + 2); stop if that wire is carried with no gate",
                chains=len(chains), full_length=len(full), length=T, pooled_share=float(wc),
                neighbours_over_2aw_pooled=float(np.mean(Cm[:, 1:] != Cm[:, :-1]) / (2 * wc * (1 - wc))) if 0 < wc < 1 else None,
                pairs_11_share=float(np.mean(Cm[:, 1:] & Cm[:, :-1])),
                note="a NOR fed its own last answer: after a bit always a tick")
            log("causal chains", rule, len(full), "of", len(chains), "share", round(float(wc), 4))
        json.dump(R, open(f"{HERE}/results.json", "w"), indent=1)
        del answers, last, stream, M

# the scan of all 288 lossless 2-in-3-out gates (as run 1257), answers stream to about 2e5 wires
if want("S3scan"):
    keeps2 = []
    for vals in itertools.product(range(4), repeat=4):
        keep = [((v >> 1) & 1, v & 1) for v in vals]
        if len({(NOR(*INPUTS[i]),) + keep[i] for i in range(4)}) == 4: keeps2.append(keep)
    gates = []
    for keep in keeps2:
        for pos in range(3):
            tab = []
            for i in range(4):
                o = list(keep[i]); o.insert(pos, NOR(*INPUTS[i])); tab.append(tuple(o))
            gates.append((pos, tab))
    scan = []
    for gi, (pos, tab) in enumerate(gates):
        for rule in ("halves", "fold", "consecutive"):
            ans, last = grow(tab, pos, rule, 200_000)
            s = np.concatenate(ans).astype(np.uint8)
            n = s.size; w = s.mean()
            if w in (0, 1) or n < 2000:
                scan.append(dict(gate=gi, rule=rule, n=int(n), share=float(w), cls="all alike")); continue
            aw = w * (1 - w)
            c = np.concatenate([[0], np.cumsum(s, dtype=np.int64)])
            wr = {}
            for L in (10, 100, 1000):
                win = (c[L:] - c[:-L]) - L * w; wr[L] = float(np.mean(win * win) / (L * aw))
            nb1 = float(np.mean(s[1:] != s[:-1]) / (2 * aw))
            nb10 = float(np.mean(s[10:] != s[:-10]) / (2 * aw))
            codes = np.zeros(n - 9, np.uint32)
            for j in range(10): codes = (codes << np.uint32(1)) | s[j:n - 9 + j].astype(np.uint32)
            b10 = int(np.count_nonzero(np.bincount(codes, minlength=1024)))
            near = all(0.8 <= wr[L] <= 1.25 for L in wr) and 0.9 <= nb1 <= 1.1 and 0.9 <= nb10 <= 1.1
            scan.append(dict(gate=gi, nor_pos=pos, rule=rule, n=int(n), share=round(float(w), 5),
                             wr10=round(wr[10], 3), wr100=round(wr[100], 3), wr1000=round(wr[1000], 3),
                             nb1=round(nb1, 3), nb10=round(nb10, 3), blocks10=b10, b10_chance=round(chance_blocks(10, n - 9, w), 1),
                             cls="near chance on windows and neighbours" if near else
                             ("rigid (wr1000 < 0.05)" if wr[1000] < 0.05 else "in between")))
    from collections import Counter
    R["S3_scan_all_lossless_gates"] = dict(
        definition="all 288 lossless 2-in-3-out gates with the NOR on one wire x 3 pairings, from one gate on two ticks, "
                   "to about 2e5 wires; the stream of NOR answers in the order made; own share",
        classes=dict(Counter(r["cls"] for r in scan)),
        classes_by_rule={ru: dict(Counter(r["cls"] for r in scan if r["rule"] == ru)) for ru in ("halves", "fold", "consecutive")},
        wr1000_quantiles=[round(float(q), 3) for q in np.quantile([r["wr1000"] for r in scan if "wr1000" in r], [0, .1, .25, .5, .75, .9, 1])],
        nb1_quantiles=[round(float(q), 3) for q in np.quantile([r["nb1"] for r in scan if "nb1" in r], [0, .1, .25, .5, .75, .9, 1])],
        runs=scan)
    log("scan", R["S3_scan_all_lossless_gates"]["classes"], R["S3_scan_all_lossless_gates"]["classes_by_rule"])
    json.dump(R, open(f"{HERE}/results.json", "w"), indent=1)

# ------------------------------------------------------------------ S4 feeding on itself
if want("S4"):
    def selfrule(f, n, start):
        x = bytearray(n)
        for i, v in enumerate(start): x[i] = v
        for i in range(len(start), n): x[i] = f(x, i)
        return np.frombuffer(bytes(x), np.uint8)
    t = time.time()
    xa = selfrule(lambda x, n: 1 if not (x[n - 1] or x[n >> 1]) else 0, N, [0])
    add("S4a NOR(x(n-1), x(n/2))", "x(0) = 0; x(n) = NOR(x(n-1), x(floor(n/2)))", "the two delays (1 and n - floor(n/2), growing)", xa)
    isq = math.isqrt
    def fb(x, n):
        s = isq(n); return 1 if not (x[n - s] or x[n - 2 * s]) else 0
    xb = selfrule(fb, N, [0, 0, 0, 0])
    add("S4b NOR(x(n-s), x(n-2s)), s=isqrt n", "x(0..3) = 0; x(n) = NOR(x(n - s), x(n - 2s)), s = floor(sqrt n)", "the two delays s and 2s, s = floor(sqrt n)", xb)
    xd = selfrule(lambda x, n: 1 if not (x[n - 1] or x[n - 3]) else 0, N, [0, 0, 0])
    add("S4d control NOR(x(n-1), x(n-3))", "x(0..2) = 0; x(n) = NOR(x(n-1), x(n-3)); bounded delays: a finite box, must repeat (BOT-116)",
        "the delays 1 and 3", xd)
    per = next(p for p in range(1, 1000) if np.array_equal(xd[1000:1000 + 5000], xd[1000 + p:6000 + p]))
    R["streams"]["S4d control NOR(x(n-1), x(n-3))"]["period_found"] = per
    # rule 30 from one seed, read at the seed's place
    T30 = 1 << int(sys.argv[-1][3:]) if sys.argv[-1].startswith("r30") else 1 << 20
    t = time.time()
    r = 1; cen = bytearray(T30)
    for step in range(T30):
        cen[step] = (r >> step) & 1
        r = (r << 2) ^ ((r << 1) | r)
    log("rule 30", T30, "steps", round(time.time() - t, 1), "s")
    add("S4c widening row, rule 30 centre",
        "row of cells from one bit at tick 0; each cell of the next row = l XOR (c OR r) of the three cells above it "
        "(Wolfram's rule 30); the stream is the seed's own cell, tick by tick",
        "the three-input gate (XOR and OR, each made of NORs), the row's local wiring, the seed (one bit among ticks), "
        "'the seed's cell' as the place", np.frombuffer(bytes(cen), np.uint8))


# ------------------------------------------------------------------ S1x two controls with proofs (added mid-run, coordinator)
if want("S1x"):
    k = np.arange(N, dtype=np.uint64)
    kk = k & (k >> np.uint64(1))
    rs = np.zeros(N, np.uint8)
    while kk.any():
        rs ^= (kk & np.uint64(1)).astype(np.uint8); kk >>= np.uint64(1)
    add("S1e Rudin-Shapiro", "x(n) = parity of the number of places where two ones stand side by side in the binary writing of n "
        "(popcount(n AND (n >> 1)) mod 2)", "the counter and this read-out; CONTROL WITH A PROOF: its +-1 partial sums stay "
        "within a fixed multiple of root n (Rudin, Shapiro), for every n", rs, omega=0.5, omega_note="exact 1/2 (proven)")
    parts = []; tot = 0; L = 1
    while tot < N:
        nums = np.arange(1 << (L - 1), 1 << L, dtype=np.int64)
        sh = np.arange(L - 1, -1, -1, dtype=np.int64)
        b = ((nums[:, None] >> sh[None, :]) & 1).astype(np.uint8).reshape(-1)
        parts.append(b); tot += b.size; L += 1
    ch = np.concatenate(parts)[:N]
    add("S1f Champernowne base 2", "1, 10, 11, 100, 101, ... (the binary writings of 1, 2, 3, ... one after another), first 1e7 places",
        "the counter and this read-out; CONTROL WITH A PROOF: every block of k places has its fair share 2^-k in the long run "
        "(Champernowne; normal in base 2)", ch, omega=0.5, omega_note="exact 1/2 (limit, proven)")

R["seconds"] = round(time.time() - T0, 1)
json.dump(R, open(f"{HERE}/results.json", "w"), indent=1)
log("done")
