"""Run 1256: the meeting place's counting with ones and zeros and whole-number counts only (WAL-147).

Nothing inside the model is random. The only random draws are the experimenter's choice of
settings (numpy default_rng(1256), fixed seed). Feeds for parts A and B are whole numbers made from
p = cos^2(b - a) with sqrt(2) taken as math.isqrt (whole numbers only, exact). Part D uses floats
only to pick the fraction nearest |cos(b - a)| (put in)."""
import json, math, time
import numpy as np

T0 = time.time()
SQ2 = math.sqrt(2.0)
A0, A1, B0, B1 = 0.0, math.pi / 4, math.pi / 8, 3 * math.pi / 8
SA = [A0, A0, A1, A1]; SB = [B0, B1, B0, B1]
COS2 = [math.cos(2 * (b - a)) for a, b in zip(SA, SB)]
PPLUS = [True, False, True, True]          # p = (2+sqrt2)/4 for 0,2,3 ; (2-sqrt2)/4 for 1
PREAL = [(2 + SQ2) / 4 if q else (2 - SQ2) / 4 for q in PPLUS]
SIG = [1, -1, 1, 1]
TARGET = 2 * SQ2


# ---------- exact whole-number feeds
def near_p(k, m):
    """whole number nearest m*p_k, by whole numbers only (no ties: p irrational)."""
    if m == 0:
        return 0
    up = (2 * m + 2 + math.isqrt(2 * m * m)) // 4      # nearest m (2+sqrt2)/4
    return up if PPLUS[k] else m - up


def floor_p(k, m):
    """floor(m * p_k), whole numbers only."""
    if m == 0:
        return 0
    fu = (2 * m + math.isqrt(2 * m * m)) // 4           # floor m (2+sqrt2)/4
    return fu if PPLUS[k] else m - fu - 1


# ---------- measuring
def measure(pat, s):
    pat = np.asarray(pat); s = np.asarray(s, dtype=np.int64)
    n = len(pat); A = np.arange(n) % 2                     # A's own counter mod 2 fed 1: 0,1,0,1
    B = np.where(s == 1, A, 1 - A)
    pm = 2 * s - 1
    nk = [int((pat == k).sum()) for k in range(4)]
    E = [float(pm[pat == k].mean()) if nk[k] else None for k in range(4)]
    r = {"n_k": nk, "E": E}
    if None not in E:
        r["S"] = E[0] - E[1] + E[2] + E[3]
        r["S_miss"] = r["S"] - TARGET
        r["maxerr_E"] = max(abs(E[k] - COS2[k]) for k in range(4))
    sh = lambda x, m: float(x[m].mean()) if m.sum() else None
    r["A_share_by_ab"] = [sh(A, pat == k) for k in range(4)]
    r["B_share_by_ab"] = [sh(B, pat == k) for k in range(4)]
    r["B_share_by_own"] = [sh(B, np.isin(pat, [0, 2])), sh(B, np.isin(pat, [1, 3]))]
    r["dev_same"] = [float(s[pat == k].sum() - nk[k] * PREAL[k]) for k in range(4)]
    return r


def fixed_E(s, k):
    return float((2 * np.asarray(s) - 1).mean())


def mixed_patterns(n):
    P = {"seed1256": np.random.default_rng(1256).integers(0, 4, n)}
    P["blocks"] = np.repeat([0, 1, 2, 3], [round((j + 1) * n / 4) - round(j * n / 4) for j in range(4)])
    for nm, order in [("cycle0123", [0, 1, 2, 3]), ("cycle0213", [0, 2, 1, 3]), ("cycle0321", [0, 3, 2, 1])]:
        P[nm] = np.array([order[i % 4] for i in range(n)])
    return P


def kept_counter(pat, feeds, b, c0=0):
    """one whole-number counter mod b kept over all pairs: carry when c + a >= b."""
    C = np.concatenate([[c0], c0 + np.cumsum(np.asarray(feeds, dtype=np.int64)[pat])])
    return (C[1:] // b - C[:-1] // b).astype(np.int64)


def clock_counter(pat, feeds, b):
    """no counter kept: the pair's number n is the phase: carry = floor((n+1)a/b) - floor(n a/b)."""
    n = np.arange(len(pat), dtype=np.int64); a = np.asarray(feeds, dtype=np.int64)[pat]
    return ((n + 1) * a // b - n * a // b).astype(np.int64)


res = {"settings": {"cos2": COS2, "p": PREAL}}

# =============== PART A: counter of whole numbers, size b chosen
A = {"fixed": {}, "mixed": {}, "records": []}
BS = [2, 3, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 4096, 16384, 65536, 262144, 1048576]
for b in BS:
    feeds = [near_p(k, b) for k in range(4)]
    row = {"feeds": feeds}
    S_law = sum(SIG[k] * (2 * feeds[k] / b - 1) for k in range(4))
    row["S_law_exact_period"] = S_law; row["S_law_miss"] = S_law - TARGET
    for nm, N in [("one_period", b), ("N1e6", 1_000_000)]:
        E = []
        for k in range(4):
            s = kept_counter(np.full(N, k), feeds, b)
            E.append(fixed_E(s, k))
        row[nm] = {"E": E, "S": E[0] - E[1] + E[2] + E[3], "S_miss": E[0] - E[1] + E[2] + E[3] - TARGET,
                   "maxerr_E": max(abs(E[k] - COS2[k]) for k in range(4))}
    # single ends at fixed settings, N = 1e6: B's share per setting pair
    Bsh = []
    for k in range(4):
        N = 100000; s = kept_counter(np.full(N, k), feeds, b); Av = np.arange(N) % 2
        Bsh.append(float(np.where(s == 1, Av, 1 - Av).mean()))
    row["B_share_fixed_1e5"] = Bsh
    A["fixed"][b] = row
# record b's: smallest miss so far, b up to 2^20 (float for the miss only)
bb = np.arange(1, 2 ** 20 + 1, dtype=np.int64)
aa = (2 * bb + 2 + np.array([math.isqrt(int(2 * x * x)) for x in bb], dtype=np.int64)) // 4
missb = np.abs(8 * aa - 4 * bb - 2 * SQ2 * bb)            # = b * |S_law - 2 sqrt2|
miss = missb / bb
best = np.inf
for i in range(len(bb)):
    if miss[i] < best * (1 - 1e-9):
        best = miss[i]; A["records"].append([int(bb[i]), int(aa[i]), float(miss[i]), float(miss[i] * bb[i]), float(miss[i] * bb[i] ** 2)])
# how the miss goes with b over all b: max and median of b*miss in octaves
A["octaves_b_times_miss"] = []
for j in range(1, 20):
    sl = slice(2 ** j - 1, 2 ** (j + 1) - 1)
    A["octaves_b_times_miss"].append([2 ** j, float(np.max(missb[sl])), float(np.median(missb[sl])), float(np.min(missb[sl]))])
for b in [8, 64, 1024, 65536, 1048576]:
    feeds = [near_p(k, b) for k in range(4)]
    for N in [100000, 1000000]:
        for pn, pat in mixed_patterns(N).items():
            A["mixed"][f"b{b}_N{N}_{pn}_K"] = measure(pat, kept_counter(pat, feeds, b))
        pat = mixed_patterns(N)["seed1256"]
        A["mixed"][f"b{b}_N{N}_seed1256_clock"] = measure(pat, clock_counter(pat, feeds, b))
res["A"] = A
print("A done", round(time.time() - T0, 1))

# =============== PART B: sizes that grow by themselves
CHK = [100, 1000, 10000, 100000, 1000000]


def run_B(pat, way):
    N = len(pat); s = np.empty(N, dtype=np.int64); c = 0; kcur = 0
    reg_bits = np.empty(N, dtype=np.int64); feeddiff_same = 0; lastfeed = [0, 0, 0, 0]
    for i in range(N):
        n = i + 1; k = int(pat[i])
        if way == "B1":                       # size = pairs so far, fed nearest(n p)
            size = n; a = near_p(k, n)
        else:
            kk = n.bit_length() * (2 if way == "B2sq" else 1)
            if kk > kcur:
                c <<= (kk - kcur); kcur = kk    # doubling: shift the register left, c/2^k kept exactly
            size = 1 << kcur; a = floor_p(k, size)
        if c + a >= size:
            s[i] = 1; c = c + a - size
        else:
            s[i] = 0; c = c + a
        reg_bits[i] = max(c, 1).bit_length() if way == "B1" else kcur
    return s, reg_bits


B = {"fixed": {}, "mixed": {}, "B1_feed_is_answer": {}}
for way in ["B1", "B2", "B2sq"]:
    for k in range(4):
        N = CHK[-1]; s, rb = run_B(np.full(N, k), way)
        cs = np.cumsum(s)
        B["fixed"][f"{way}_k{k}"] = {str(n): {"E": float(2 * cs[n - 1] / n - 1),
                                              "Emiss": float(2 * cs[n - 1] / n - 1 - COS2[k]),
                                              "same_minus_Np": float(cs[n - 1] - n * PREAL[k]),
                                              "register_bits": int(rb[n - 1])} for n in CHK}
        if way == "B1":
            d = np.array([near_p(k, n) - near_p(k, n - 1) for n in range(1, N + 1)])
            B["B1_feed_is_answer"][f"k{k}"] = {"feed_diff_share": float(d.mean()),
                                               "pairs_where_B1_mark_differs_from_feed_diff": int((d != s).sum())}
    # S at each checkpoint
    B["fixed"][f"{way}_S"] = {str(n): sum(SIG[k] * B["fixed"][f"{way}_k{k}"][str(n)]["E"] for k in range(4)) - TARGET for n in CHK}
for way in ["B1", "B2", "B2sq"]:
    for pn, pat in [(q, x) for q, x in mixed_patterns(CHK[-1]).items() if q in ("seed1256", "blocks", "cycle0123")]:
        s, rb = run_B(pat, way)
        B["mixed"][f"{way}_{pn}"] = {str(n): measure(pat[:n], s[:n]) for n in CHK}
res["B"] = B
print("B done", round(time.time() - T0, 1))

# =============== PART C: the counter of part A (b = 2^k) as NOR gates
class Circ:
    def __init__(self):
        self.val = []; self.gates = []; self.uses = []

    def wire(self, v):
        self.val.append(v); self.uses.append(0); return len(self.val) - 1

    def nor(self, x, y):
        self.uses[x] += 1; self.uses[y] += 1
        o = self.wire(int(not (self.val[x] or self.val[y])))
        self.gates.append((x, y, o)); return o


def keep3(x, y):
    if x == 0 and y == 0:
        return None                            # a bit handed on: nothing kept
    return {(1, 0): 0, (0, 1): 1, (1, 1): 2}[(x, y)]


def full_adder(C, x, y, ci):
    n1 = C.nor(x, y); n2 = C.nor(x, n1); n3 = C.nor(y, n1); n4 = C.nor(n2, n3)   # n4 = xnor(x, y)
    n5 = C.nor(n4, ci); n6 = C.nor(n4, n5); n7 = C.nor(ci, n5); s = C.nor(n6, n7)  # s = x ^ y ^ ci
    co = C.nor(n1, n5)                                                           # co = maj(x, y, ci)
    return s, co


def counter_step(c, a, k):
    C = Circ()
    cw = [C.wire((c >> i) & 1) for i in range(k)]; aw = [C.wire((a >> i) & 1) for i in range(k)]
    carry = C.wire(0)                           # carry-in: a tick
    ins = cw + aw + [carry]
    sw = []
    for i in range(k):
        si, carry = full_adder(C, cw[i], aw[i], carry); sw.append(si)
    keeps = [keep3(C.val[x], C.val[y]) for (x, y, o) in C.gates]
    return C, ins, sw, carry, keeps


def back_run(C, sw, co, keeps, outvals, k):
    """from the outputs and the keeps, run every gate backwards; wires read more than once must agree."""
    val = {}
    for w, v in zip(sw + [co], outvals):
        val[w] = v
    for (x, y, o), kp in zip(reversed(C.gates), reversed(keeps)):
        if o not in val:
            return None                         # an output never handed anywhere (cannot happen here)
        if kp is None:
            if val[o] != 1: return None
            xi, yi = 0, 0
        else:
            if val[o] != 0: return None
            xi, yi = {0: (1, 0), 1: (0, 1), 2: (1, 1)}[kp]
        for w, v in [(x, xi), (y, yi)]:
            if w in val and val[w] != v:
                return None
            val[w] = v
    return val


Cres = {"check_all_k1_6": {}, "runs": {}, "per_pair_counts": {}, "no_heat_preimages": {}}
for k in range(1, 7):
    b = 1 << k; bad = 0; backbad = 0
    for c in range(b):
        for a in range(b):
            C, ins, sw, co, keeps = counter_step(c, a, k)
            reg = sum(C.val[w] << i for i, w in enumerate(sw)); same = C.val[co]
            if reg != (c + a) % b or same != int(c + a >= b): bad += 1
            val = back_run(C, sw, co, keeps, [C.val[w] for w in sw] + [same], k)
            if val is None or any(val.get(w) != C.val[w] for w in ins): backbad += 1
    Cres["check_all_k1_6"][k] = {"wrong_forward": bad, "wrong_back_with_keeps": backbad, "cases": b * b}
for k in [1, 2, 4, 8, 12, 16, 20]:
    b = 1 << k; a = near_p(0, b); C, ins, sw, co, keeps = counter_step(0, a, k)
    fan = sum(max(u - 1, 0) for u in C.uses)
    Cres["per_pair_counts"][k] = {"b": b, "gates": len(C.gates), "fanout_copies": fan,
                                 "register_wires_handed_on": len(sw), "answer_wires_handed_on": 1,
                                 "keep_slots": len(C.gates)}
for k in [8, 12, 16, 20]:
    b = 1 << k; a = near_p(0, b); c = 0; nk = []; same_n = 0; agree = 0; back_ok = 0; P = 2000
    for i in range(P):
        C, ins, sw, co, keeps = counter_step(c, a, k)
        reg = sum(C.val[w] << j for j, w in enumerate(sw)); same = C.val[co]
        exp_same = int(c + a >= b); agree += int(reg == (c + a) % b and same == exp_same)
        val = back_run(C, sw, co, keeps, [C.val[w] for w in sw] + [same], k)
        back_ok += int(val is not None and all(val.get(w) == C.val[w] for w in ins))
        nk.append(sum(1 for x in keeps if x is not None)); same_n += same; c = reg
    Cres["runs"][k] = {"pairs": P, "feed_a": a, "agree_with_whole_number_counter": agree,
                       "back_runs_exact_with_keeps": back_ok,
                       "keeps_written_per_pair_mean": float(np.mean(nk)), "keeps_min": int(min(nk)), "keeps_max": int(max(nk)),
                       "heat_bits_per_pair_mean (log2 3 per keep)": float(np.mean(nk) * math.log2(3)),
                       "same_share": same_n / P}
# heat thrown away: for each feed a, how many registers in give each (register out, same)?
for k in range(1, 11):
    b = 1 << k; worst = (b, 0)
    for a in range(b):
        cnt = {}
        for c in range(b):
            out = ((c + a) % b, int(c + a >= b)); cnt[out] = cnt.get(out, 0) + 1
        worst = (min(worst[0], min(cnt.values())), max(worst[1], max(cnt.values())))
    Cres["no_heat_preimages"][k] = {"min_registers_in_per_output": worst[0], "max": worst[1]}
# keeps written per step over every (c, a), k = 1..6 (is it the same for every input?)
Cres["keeps_over_all_inputs"] = {}
for k in range(1, 7):
    b = 1 << k; ks = [sum(1 for x in counter_step(c, a, k)[4] if x is not None) for c in range(b) for a in range(b)]
    Cres["keeps_over_all_inputs"][k] = {"min": min(ks), "max": max(ks)}
# back without keeps, gate by gate: how many inputs of the whole circuit fit outputs if each NOR
# that hands on a tick may have had any of its 3 inputs (the plain NOR): count consistent (c, a) at k = 4
k = 4; b = 16; amb = []
for c in range(b):
    for a in range(b):
        out = ((c + a) % b, int(c + a >= b))
        amb.append(sum(1 for c2 in range(b) for a2 in range(b) if ((c2 + a2) % b, int(c2 + a2 >= b)) == out))
Cres["no_heat_no_feed_k4"] = {"mean_inputs_c_a_per_output": float(np.mean(amb)), "min": int(min(amb)), "max": int(max(amb))}
res["C"] = Cres
print("C done", round(time.time() - T0, 1))

# =============== PART D: the square made by one NOR
COSABS = [abs(math.cos(b - a)) for a, b in zip(SA, SB)]


def nearest_frac(x, b):
    a = int(round(x * b)); g = math.gcd(a, b); return a, b, a // g, b // g


def carry_bits_kept(pat, f, b):
    return kept_counter(pat, f, b)


D = {}
for b in [4, 8, 16, 32, 64, 256, 1024]:
    b1, b2 = b, b + 1
    fr1 = [nearest_frac(COSABS[k], b1) for k in range(4)]; fr2 = [nearest_frac(COSABS[k], b2) for k in range(4)]
    a1 = [f[0] for f in fr1]; a2 = [f[0] for f in fr2]
    f1 = [b1 - x for x in a1]; f2 = [b2 - x for x in a2]          # bit (carry) feeds; tick share = a/b
    t1 = [x / b1 for x in a1]; t2 = [x / b2 for x in a2]
    prod = [t1[k] * t2[k] for k in range(4)]
    S_prod = sum(SIG[k] * (2 * prod[k] - 1) for k in range(4))
    # part A at size b1 for comparison
    fa = [near_p(k, b1) for k in range(4)]
    S_A = sum(SIG[k] * (2 * fa[k] / b1 - 1) for k in range(4))
    row = {"a1": a1, "a2": a2, "reduced_denoms": [[fr1[k][3], fr2[k][3]] for k in range(4)],
           "t1t2": prod, "cos2": PREAL, "S_of_product": S_prod, "S_of_product_miss": S_prod - TARGET,
           "S_partA_same_b": S_A}
    for nm, N in [("one_period", b1 * b2), ("N1e5", 100000), ("N1e3", 1000)]:
        E = []; Eov = []
        for k in range(4):
            pat = np.full(N, k)
            u = carry_bits_kept(pat, f1, b1); v = carry_bits_kept(pat, f2, b2)
            same = ((u == 0) & (v == 0)).astype(np.int64)
            E.append(float((2 * same - 1).mean()))
        row["D1_" + nm] = {"E": E, "max_abs_share_minus_t1t2": max(abs((E[k] + 1) / 2 - prod[k]) for k in range(4)), "S": E[0] - E[1] + E[2] + E[3],
                           "share_minus_t1t2": [(E[k] + 1) / 2 - prod[k] for k in range(4)],
                           "maxerr_E_vs_cos": max(abs(E[k] - COS2[k]) for k in range(4))}
    N = 100000
    for pn, pat in mixed_patterns(N).items():
        if pn not in ("seed1256", "cycle0123"): continue
        u = kept_counter(pat, f1, b1); v = kept_counter(pat, f2, b2)
        row[f"D2_mixed_{pn}"] = measure(pat, ((u == 0) & (v == 0)).astype(np.int64))
        u = clock_counter(pat, f1, b1); v = clock_counter(pat, f2, b2)
        row[f"D4_clock_{pn}"] = measure(pat, ((u == 0) & (v == 0)).astype(np.int64))
        u = (np.asarray(f1)[pat] >= b1).astype(np.int64); v = (np.asarray(f2)[pat] >= b2).astype(np.int64)
        row[f"D3_fresh_{pn}"] = measure(pat, ((u == 0) & (v == 0)).astype(np.int64))
        u = kept_counter(pat, f1, b1)
        row[f"D5_linked_{pn}"] = measure(pat, ((u == 0) & (u == 0)).astype(np.int64))
        row[f"D6_opposite_{pn}"] = measure(pat, ((u == 0) & ((1 - u) == 0)).astype(np.int64))
        n = np.arange(N); v = ((n % b2) >= np.asarray(a2)[pat]).astype(np.int64)   # tick iff n mod b2 < a2
        row[f"D7_window_{pn}"] = measure(pat, ((u == 0) & (v == 0)).astype(np.int64))
    # D7 at fixed settings, N = 1e5
    E = []
    for k in range(4):
        pat = np.full(N, k); u = kept_counter(pat, f1, b1); n = np.arange(N)
        v = ((n % b2) >= a2[k]).astype(np.int64); E.append(float((2 * ((u == 0) & (v == 0)) - 1).mean()))
    row["D7_fixed_N1e5"] = {"E": E, "S": E[0] - E[1] + E[2] + E[3], "share_minus_t1t2": [(E[k] + 1) / 2 - prod[k] for k in range(4)]}
    D[b] = row
res["D"] = D
print("D done", round(time.time() - T0, 1))
res["seconds"] = round(time.time() - T0, 1)
json.dump(res, open(__file__.replace("run.py", "results.json"), "w"), indent=1, default=lambda o: int(o) if isinstance(o, np.integer) else float(o))
print("written", res["seconds"])
