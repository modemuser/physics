"""Run 1269: the tower's hub (run 794) and its eight-slot box (runs 833 to 895), rebuilt (stage 4).

Part A (gates): the hub. Plain gates, all firing together on one global tick. Every wiring the extract
leaves open is enumerated; nothing is chosen. Exhaustive over starts unless a line says otherwise.
Part B and C (amounts): the eight-slot box as a wave over n slots. EXACT arithmetic: every amount is
P / sqrt(2)^k with P an integer combination of the 24th roots of one (z = exp(2 pi i / 24), reduced by
z^8 = z^4 - 1), so every equality and every zero below is exact. Floats only where a line says so.
Part D: loss, gate by gate, in the hub. Part E: the threes.
No random numbers. Settings from the register (sims/params.py).
Usage: .venv/bin/python sims/run1269/run.py [A|B|C|D|E ...]
"""
import json, os, sys, itertools, time
from fractions import Fraction as F
from collections import Counter, defaultdict
from math import gcd, comb, log2
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(os.path.dirname(HERE)))
from sims.params import var, variables_used

FLOOR_RING = var('FLOOR_RING')      # 3: the clock triangle
FLOOR_CLOCK = var('FLOOR_CLOCK')    # 6
GEN_RING = var('GEN_RING')          # 3: the generation memory's size (a mutual three)
CHARGED_ROWS = var('CHARGED_ROWS')  # 3: the row memory's size
HUB_RING = var('HUB_RING')          # 5
HUB_BOXES = var('HUB_BOXES')        # 9 (the tower's count, to compare)
BOX_SLOTS = var('BOX_SLOTS')        # 8
BOX_KEYS = var('BOX_KEYS')          # 4 (the tower's, to compare)
BOX_PARTICLES = var('BOX_PARTICLES')  # 16 (the tower's, to compare)
BOX_INNER_TURN = var('BOX_INNER_TURN')  # 1/4
EIGHTH_TURN = var('EIGHTH_TURN')    # 1/8
REFOCUS_ORDER = var('REFOCUS_ORDER')  # 3 (the tower's, to compare)
MIX_OPPOSITE = var('MIX_OPPOSITE')  # True (one of the mixers below)
KINDS = var('KINDS')                # 16 (the map's)
CHI_MATTER = var('CHI_MATTER')      # 5
ALIKE_OF_FIVE = var('ALIKE_OF_FIVE')  # 3
COLOUR_CHARGE_STEP = var('COLOUR_CHARGE_STEP')  # -1/3
CHARGE_UNIT = var('CHARGE_UNIT')    # 1
ROOTS = var('ROOTS')                # 240
E8_RANK = var('E8_RANK')            # 8
assert GEN_RING == FLOOR_RING == CHARGED_ROWS == 3

class _Out(dict):
    mine = set()

    def __setitem__(self, k, v):
        self.mine.add(k)
        dict.__setitem__(self, k, v)


OUT = _Out()
PATH = os.path.join(HERE, 'results.json')
if os.path.exists(PATH):
    dict.update(OUT, json.load(open(PATH)))


def save(path=None):
    path = path or PATH
    # merge: several parts may run at once; each writes only the keys it set
    OUT['variables_used'] = variables_used()
    disk = json.load(open(path)) if os.path.exists(path) else {}
    for k in OUT.mine:
        disk[k] = OUT[k]
    tmp = path + '.tmp'
    json.dump(disk, open(tmp, 'w'), indent=1, default=str)
    os.replace(tmp, path)


# ============================================================================================
# PART A. The hub from gates.
# ============================================================================================
# Gates: triangle c0..c2 (c_i <- NOT c_{i-1}); generation memory G0..G2 and row memory R0..R2, each a
# mutual three (X_i <- NOR(X_{i+1}, X_{i+2})); taps T_i reading clock gate sigma(i) and G_i; one bus B
# reading T0..T2; entry enables E_j = AND(B, R_j); hub ring h_0..h_{H-1}: h_k <- NOR(h_{k-1}, E_j) if
# k = eps(j), else NOT h_{k-1}. Each gate is one tick (a two-input NOR tree would add a fixed delay to
# every path alike, a shift of every phase by the same amount).
# GAPs enumerated (the extract does not give them):
#   sigma: which clock gate each generation taps: all 6 bijections.
#   eps: where each row's entry sits on the hub ring: all injective choices, H(H-1)(H-2).
#   the tap form: 'and' T = AND(c, G); 'andnot' T = AND(NOT c, G); 'inhibit' T = NOR(c, G) (the literal
#      NOR with the memory node; it passes the two clock gates NOT chosen).
#   the bus form: 'or' B = OR(T0, T1, T2); 'nor' B = NOR(T0, T1, T2).
# Nothing feeds back into the clock or the memories (the quote).
TAP_FORMS = ['and', 'andnot', 'inhibit']
BUS_FORMS = ['or', 'nor']


def tri_step(c):
    return np.stack([~c[:, 2], ~c[:, 0], ~c[:, 1]], axis=1)


def tap(form, cbit, gbit):
    if form == 'and':
        return cbit & gbit
    if form == 'andnot':
        return (~cbit) & gbit
    return ~(cbit | gbit)


def elementary_run(H, a, e, tform, bform, ticks_settle, window, inter_starts=None):
    """The hub with the generation memory fixed on gate a of the clock and the row memory on entry e
    (memories one-hot and still: verified below that one-hot is a fixed point). Starts: every triangle
    start x every hub start (and, if inter_starts is given, every start of the tap/bus/entry gates).
    Returns per start the recorded window of (triangle, hub) joint states as integers."""
    hub_states = np.array(list(itertools.product([False, True], repeat=H)), dtype=bool) if H <= 16 else None
    # Triangle starts: 100 stands for all six ticking starts (each passes through 100 within 5 ticks,
    # so the cycles reached from all ticking starts are those reached from 100 with every hub start);
    # 000 stands for the still pair 000/111 (likewise).
    tri = np.array([[True, False, False], [False, False, False]], dtype=bool)
    starts_c, starts_h = [], []
    for ci in range(2):
        for hi in range(2 ** H):
            starts_c.append(tri[ci]); starts_h.append(hub_states[hi])
    c = np.array(starts_c); h = np.array(starts_h)
    S = len(c)
    G = np.zeros((S, 3), bool); G[:, a] = True       # generation memory: node of the chosen gen; sigma folded in
    # The chosen generation's tap reads clock gate a. With 'inhibit' the other two taps pass.
    T = np.zeros((S, 3), bool); B = np.zeros(S, bool); E = np.zeros(S, bool)
    if inter_starts is not None:
        T, B, E = inter_starts
    rec = []
    w = 1 << np.arange(3 + H)
    for t in range(ticks_settle + window):
        if t >= ticks_settle:
            rec.append((np.concatenate([c, h], axis=1) * w).sum(axis=1))
        # all gates at once from the old values
        Tn = np.stack([tap(tform, c[:, i], G[:, i]) for i in range(3)], axis=1)
        Bn = T.any(axis=1)
        if bform == 'nor':
            Bn = ~Bn
        En = B.copy()          # the enable of the chosen row: AND(B, R_e) with R_e = 1; others AND(B, 0) = 0
        hn = np.empty_like(h)
        for k in range(H):
            prev = h[:, (k - 1) % H]
            hn[:, k] = ~(prev | E) if k == e else ~prev
        c = tri_step(c); T, B, E, h = Tn, Bn, En, hn
    return np.array(rec).T, c


def canon_cycle(seq):
    """seq: a periodic sequence of ints (recorded window). Minimal period, then the least rotation."""
    n = len(seq)
    for p in range(1, n // 2 + 1):
        if all(seq[i] == seq[i + p] for i in range(n - p)):
            break
    else:
        raise RuntimeError('not settled')
    cyc = list(seq[:p])
    return min(tuple(cyc[i:] + cyc[:i]) for i in range(p))


def boxes_of(rec, H, tick_mask):
    """Three readings of 'a box' from the recorded windows of all starts.
    D1: the set of cycles of the joint (triangle, hub) state (the box locked to the clock).
    D2: the set of hub-only cycles up to a shift in time.  D3: the set of sets of hub states.
    D1 over ticking triangle starts only (D1t) and over all eight triangle starts (D1a)."""
    uniq, inv = np.unique(rec, axis=0, return_inverse=True)
    inv = inv.ravel()
    cyc_of_row = [canon_cycle(list(u)) for u in uniq]
    D1t, D1a, D2, D3 = set(), set(), set(), set()
    mask = (1 << 3) - 1
    for r in range(len(uniq)):
        rows = np.nonzero(inv == r)[0]
        ticking_any = tick_mask[rows].any()
        cyc = cyc_of_row[r]
        D1a.add(cyc)
        if ticking_any:
            D1t.add(cyc)
            hub = [s >> 3 for s in cyc]
            p = len(hub)
            D2.add(min(tuple(hub[i:] + hub[:i]) for i in range(p)))
            D3.add(frozenset(hub))
    return dict(D1t=frozenset(D1t), D1a=frozenset(D1a), D2=frozenset(D2), D3=frozenset(D3))


def repeats_in_box(cycles, H):
    """BOT-213's test: in some cycle of the box, two hub gates carry the same stream."""
    for cyc in cycles:
        hub = [s >> 3 for s in cyc]
        streams = [tuple((x >> k) & 1 for x in hub) for k in range(H)]
        if len(set(streams)) < H:
            return True
    return False


def part_A():
    t0 = time.time()
    A = {}
    tri = np.array(list(itertools.product([False, True], repeat=3)), dtype=bool)
    # 1. The mutual three: every start (8). Fixed points, cycles, merges.
    mt = {}
    for x in range(8):
        b = [(x >> i) & 1 for i in range(3)]
        nb = [int(not (b[(i + 1) % 3] or b[(i + 2) % 3])) for i in range(3)]
        mt[x] = sum(v << i for i, v in enumerate(nb))
    fixed = [x for x in range(8) if mt[x] == x]
    image = sorted(set(mt.values()))
    A['mutual_three'] = dict(step={format(x, '03b')[::-1]: format(mt[x], '03b')[::-1] for x in range(8)},
                             fixed_points=[format(x, '03b')[::-1] for x in fixed],
                             image_size=len(image), merged_starts=8 - len(image),
                             note='bits written g0 g1 g2; one-hot starts are the only fixed points')
    # 2. Elementary boxes for every H, tap gate a, entry e, tap form, bus form.
    results = {}
    tick_cache = {}
    for H in range(1, 16):
        settle = 8 * H + 40
        per = 2 * H * 6 // gcd(2 * H, 6)          # the hub's own period (2H) with the clock's (6)
        window = 2 * per + 6
        el = {}
        for tf in TAP_FORMS:
            for bf in BUS_FORMS:
                for a in range(3):
                    for e in range(H):
                        rec, _ = elementary_run(H, a, e, tf, bf, settle, window)
                        S = rec.shape[0]
                        ticking = np.repeat(np.array([True, False]), 2 ** H)
                        bx = boxes_of(rec, H, ticking)
                        bx['rep'] = repeats_in_box(bx['D1t'], H)
                        el[(tf, bf, a, e)] = bx
        # 3. Every configuration (sigma, eps) for each form: how many different boxes among the nine.
        hist = {}
        for tf in TAP_FORMS:
            for bf in BUS_FORMS:
                for D in ['D1t', 'D1a', 'D2', 'D3']:
                    cnt = Counter()
                    norep = 0
                    nconf = 0
                    for sigma in itertools.permutations(range(3)):
                        for eps in itertools.permutations(range(H), 3) if H >= 3 else []:
                            # box (g, r) = elementary (tap gate sigma[g], entry eps[r]); with 'inhibit'
                            # the passing gates are the other two, which depend on sigma[g] alone.
                            bxs = [el[(tf, bf, sigma[g], eps[r])][D] for g in range(3) for r in range(3)]
                            cnt[len(set(bxs))] += 1
                            nconf += 1
                            if D == 'D1t' and len(set(bxs)) == 9 and not any(
                                    el[(tf, bf, sigma[g], eps[r])]['rep'] for g in range(3) for r in range(3)):
                                norep += 1
                    hist[f'{tf}/{bf}/{D}'] = dict(configs=nconf, distinct_boxes=dict(sorted(cnt.items())),
                                                  nine_and_no_repeat=norep if D == 'D1t' else None)
        # also: how many different elementary boxes in all (every tap gate x every entry position)
        allel = {f'{tf}/{bf}': len({el[(tf, bf, a, e)]['D1t'] for a in range(3) for e in range(H)})
                 for tf in TAP_FORMS for bf in BUS_FORMS}
        results[H] = dict(hist=hist, elementary_distinct_D1t=allel, n_elementary=3 * H)
        print('A H', H, {k: v['distinct_boxes'] for k, v in hist.items() if k.endswith('D1t')}, f'{time.time()-t0:.0f}s')
    A['by_H'] = {str(k): v for k, v in results.items()}
    # 4. Check at H = 5 that the reduced net (memories one-hot, still) is the full net: every start of the
    #    tap, bus and entry gates (2^7 = 128) times every triangle and hub start, for every form, a, e.
    H = HUB_RING
    ok = True
    for tf in TAP_FORMS:
        for bf in BUS_FORMS:
            for a in range(3):
                for e in range(3):
                    base, _ = elementary_run(H, a, e, tf, bf, 8 * H + 40, 60)
                    ticking = np.repeat(np.array([True, False]), 2 ** H)
                    b0 = boxes_of(base, H, ticking)['D1a']
                    for s in range(128):
                        bits = [(s >> i) & 1 for i in range(7)]
                        S = 2 * 2 ** H
                        T = np.tile(np.array(bits[:3], bool), (S, 1)); B = np.full(S, bool(bits[3]))
                        E = np.full(S, bool(bits[4]))
                        rec, _ = elementary_run(H, a, e, tf, bf, 8 * H + 40, 60, inter_starts=(T, B, E))
                        if boxes_of(rec, H, ticking)['D1a'] != b0:
                            ok = False
    A['intermediate_starts_forgotten_H5'] = ok
    A['note_intermediate_check'] = ('for each of 128 starts of T0..T2, B and the chosen E (the two unchosen '
                                    'enables read R = 0 and are 0 from tick 1), the box is unchanged')
    # 5. Is the bus the six-tick stream at some phase? (ticking triangle, settled)
    bus = {}
    for tf in TAP_FORMS:
        for bf in BUS_FORMS:
            pats = []
            for a in range(3):
                c = tri[[1]]  # triangle start 100 (c0 = 1): bits order c0 c1 c2
                c = np.array([[True, False, False]])
                T = np.zeros((1, 3), bool); B = np.zeros(1, bool)
                G = np.zeros((1, 3), bool); G[0, a] = True
                seq = []
                for t in range(30):
                    seq.append(int(B[0]))
                    Tn = np.stack([tap(tf, c[:, i], G[:, i]) for i in range(3)], axis=1)
                    Bn = T.any(axis=1)
                    if bf == 'nor':
                        Bn = ~Bn
                    c = tri_step(c); T, B = Tn, Bn
                pats.append(''.join(map(str, seq[12:18])))
            bus[f'{tf}/{bf}'] = pats
    A['bus_streams_ticks_12_to_17_triangle_from_100'] = bus
    OUT['A'] = A
    save()
    print('A done', f'{time.time()-t0:.0f}s')


# ============================================================================================
# PART D (hub): merges gate by gate on the full net at H = 5, memories included.
# ============================================================================================
def part_D():
    H = HUB_RING
    D = {}
    # full state: c(3) G(3) R(3) T(3) B(1) E(3) h(H) ; wiring: sigma = id, eps = (0, 1, 2), tap 'and', bus 'or'
    names = ['c0', 'c1', 'c2', 'G0', 'G1', 'G2', 'R0', 'R1', 'R2', 'T0', 'T1', 'T2', 'B', 'E0', 'E1', 'E2'] + \
            [f'h{k}' for k in range(H)]
    nb = len(names)
    X = np.arange(2 ** nb, dtype=np.int64)
    bit = lambda x, i: ((x >> i) & 1).astype(bool)
    def step(x):
        v = [bit(x, i) for i in range(nb)]
        c, G, R, T, B, E, h = v[0:3], v[3:6], v[6:9], v[9:12], v[12], v[13:16], v[16:]
        nv = [None] * nb
        nv[0], nv[1], nv[2] = ~c[2], ~c[0], ~c[1]
        for i in range(3):
            nv[3 + i] = ~(G[(i + 1) % 3] | G[(i + 2) % 3])
            nv[6 + i] = ~(R[(i + 1) % 3] | R[(i + 2) % 3])
            nv[9 + i] = c[i] & G[i]
            nv[13 + i] = B & R[i]
        nv[12] = T[0] | T[1] | T[2]
        for k in range(H):
            prev = h[(k - 1) % H]
            nv[16 + k] = ~(prev | E[k]) if k < 3 else ~prev
        out = np.zeros_like(x)
        for i in range(nb):
            out |= nv[i].astype(np.int64) << i
        return out
    Fx = step(X)
    img = np.unique(Fx)
    D['states'] = int(2 ** nb)
    D['image_one_tick'] = int(len(img))
    cur = img
    sizes = [len(img)]
    for t in range(60):
        nxt = np.unique(step(cur))
        sizes.append(len(nxt))
        if len(nxt) == len(cur):
            break
        cur = nxt
    D['image_sizes_by_tick'] = [int(s) for s in sizes]
    D['recurrent_states'] = int(len(cur))
    D['bits_forgotten_in_all'] = log2(2 ** nb / len(cur))
    # per group: for each state, how many states differing only on that group's OLD values give the
    # same NEW state (the group's old values are overwritten without trace). Mean log2 over all states.
    groups = {'triangle': [0, 1, 2], 'generation memory': [3, 4, 5], 'row memory': [6, 7, 8],
              'taps': [9, 10, 11], 'bus': [12], 'entry enables': [13, 14, 15],
              'hub ring': list(range(16, 16 + H))}
    per = {}
    for gname, idx in groups.items():
        mask = sum(1 << i for i in idx)
        sub = [sum(((s >> j) & 1) << i for j, i in enumerate(idx)) for s in range(2 ** len(idx))]
        base = X & ~mask
        # multiplicity: for each base (others fixed), count distinct new states over the 2^|g| old values
        Fs = np.stack([step(base | v) for v in sub], axis=1)  # (2^nb, 2^|g|), rows repeat per base
        Fs = Fs[(X & mask) == 0]
        Fs.sort(axis=1)
        distinct = 1 + (np.diff(Fs, axis=1) != 0).sum(axis=1)
        per[gname] = dict(bits_overwritten_per_tick_mean=float(np.mean(len(idx) - np.log2(distinct))),
                          gates=len(idx))
    D['per_group'] = per
    # on the attractor: is the step one-to-one there? (it is a union of cycles by construction)
    D['one_to_one_on_recurrent'] = bool(len(np.unique(step(cur))) == len(cur))
    # the hub ring alone, entry gate's erasure on the settled cycle: on how many ticks of the day is the
    # bus on (then NOR(h_{k-1}, 1) = 0 overwrites h_{k-1}, whose value went nowhere else)
    OUT['D_hub'] = D
    save()
    print('D', D)


# ============================================================================================
# PART B / C. The box as a wave: exact arithmetic over Z[z, 1/sqrt 2], z = exp(2 pi i / 24).
# ============================================================================================
NZ = 24
DEG = 8


def _powvecs():
    vs = []
    v = [1] + [0] * 7
    for p in range(3 * NZ):
        vs.append(tuple(v))
        top = v[7]
        v = [0] + v[:7]
        v[4] += top
        v[0] -= top
    return vs


POW = _powvecs()                 # POW[p] = coefficients of z^p
POWT = np.array(POW[:2 * DEG - 1], dtype=object)  # for products of degree < 15


def elem_from_powers(d):
    """d: {power: integer coefficient} -> coefficient tuple"""
    out = [0] * DEG
    for p, c in d.items():
        for i in range(DEG):
            out[i] += c * POW[p % NZ][i]
    return tuple(out)


SQRT2 = elem_from_powers({3: 1, 21: 1})       # z^3 + z^-3 = 2 cos(pi/4) = sqrt 2
I_ = elem_from_powers({6: 1})


def mulmat(el):
    """Matrix M with (row vector a) @ M = a * el."""
    M = np.zeros((DEG, DEG), dtype=object)
    for i in range(DEG):
        prod = [0] * DEG
        for j in range(DEG):
            if el[j]:
                for q in range(DEG):
                    prod[q] += el[j] * POW[i + j][q]
        M[i, :] = prod
    return M


ZMAT = [mulmat(POW[j]) for j in range(NZ)]
SQ2MAT = mulmat(SQRT2)


def conj_vec(a):
    """complex conjugate of rows a (D, 8): z^i -> z^(24 - i)"""
    out = np.zeros_like(a)
    for i in range(DEG):
        out = out + np.outer(a[:, i], np.array(POW[(NZ - i) % NZ], dtype=object))
    return out


def prod_rows(a, b):
    """rowwise product of ring elements"""
    out = np.zeros((a.shape[0], DEG), dtype=object)
    for i in range(DEG):
        for j in range(DEG):
            cij = a[:, i] * b[:, j]
            out += np.outer(cij, POWT[i + j])
    return out


ZC = np.exp(2j * np.pi / NZ) ** np.arange(DEG)


class Wave:
    """amounts = P / sqrt(2)^k; P is (2^n, 8) object array of ints."""

    def __init__(self, n):
        self.n = n
        self.P = np.zeros((2 ** n, DEG), dtype=object)
        self.P[:, :] = 0
        self.P[0, 0] = 1
        self.k = 0
        self.idx = np.arange(2 ** n)

    def copy(self):
        w = Wave.__new__(Wave); w.n = self.n; w.P = self.P.copy(); w.k = self.k; w.idx = self.idx
        return w

    def phase(self, j):
        """multiply row x by z^j[x]"""
        j = np.asarray(j) % NZ
        for v in np.unique(j):
            if v == 0:
                continue
            r = np.nonzero(j == v)[0]
            self.P[r] = self.P[r].dot(ZMAT[v])

    def flip(self, mask):
        if mask:
            self.P = self.P[self.idx ^ mask]

    def hadamard(self, q):
        b = 1 << q
        i0 = self.idx[(self.idx & b) == 0]; i1 = i0 | b
        a, c = self.P[i0].copy(), self.P[i1].copy()
        self.P[i0] = a + c; self.P[i1] = a - c
        self.k += 1

    def pairmix(self, p, q, m):
        """2x2 block m (ring elements, scaled by 1/sqrt 2) on |p=1,q=0>, |p=0,q=1> ... order (01, 10) where
        01 means slot p = 0, slot q = 1. Others times sqrt 2 (so the global 1/sqrt 2 is shared)."""
        bp, bq = 1 << p, 1 << q
        sel01 = self.idx[((self.idx & bp) == 0) & ((self.idx & bq) != 0)]
        sel10 = sel01 ^ bp ^ bq
        rest = self.idx[((self.idx & bp) == 0) == ((self.idx & bq) == 0)]
        a, b = self.P[sel01].copy(), self.P[sel10].copy()
        M = [[mulmat(x) for x in row] for row in m]
        self.P[sel01] = a.dot(M[0][0]) + b.dot(M[0][1])
        self.P[sel10] = a.dot(M[1][0]) + b.dot(M[1][1])
        self.P[rest] = self.P[rest].dot(SQ2MAT)
        self.k += 1

    def normalize(self):
        while self.k >= 2:
            flat = self.P.ravel()
            if all((int(x) % 2 == 0) for x in flat):
                self.P = self.P // 2
                self.k -= 2
            else:
                break

    def zero_rows(self):
        return np.array([not any(r) for r in self.P])

    def probs(self):
        """exact |amount|^2 as (Q rows, k): prob = Q / 2^k"""
        Q = prod_rows(self.P, conj_vec(self.P))
        return Q, self.k

    def floats(self):
        return (self.P.astype(float) @ ZC) / np.sqrt(2.0) ** self.k


ONE = elem_from_powers({0: 1})
M_SQISWAP = [[ONE, I_], [I_, ONE]]               # cos(pi/4) stay, i sin(pi/4) swap: the half swap of run 917
M_HS = [[ONE, I_], [ONE, elem_from_powers({18: 1})]]   # H.S on the pair's (01, 10) block (run 919, read)


def layer_phases(n):
    """S (quarter turn z^6) on every slot, a sign (z^12) on every ring link with both ends on."""
    x = np.arange(2 ** n)
    pc = np.array([bin(v).count('1') for v in x])
    links = np.zeros(2 ** n, dtype=int)
    if n >= 3:
        for k in range(n):
            links += ((x >> k) & 1) & ((x >> ((k + 1) % n)) & 1)
    elif n == 2:
        links += (x & 1) & ((x >> 1) & 1)
    return (int(round(NZ * float(BOX_INNER_TURN))) * pc + 12 * links) % NZ


def make_box(n, mixer, latch_j, chord_mode, order, latch_slot=None):
    """One round = tick A (layer + chord flips) then tick B (layer + latch).
    mixer: 'Hall' (H on every slot, runs 833-845), 'sqiswap' (half swap on each diameter, runs 874, 917),
    'HSd' (H.S on each diameter's (01,10) block, run 919). chord_mode: 'every' (pressed every round) or
    'once' (round 1 only). order: 'layer_first' or 'input_first'."""
    if latch_slot is None:
        latch_slot = n - 2
    ph = layer_phases(n)
    x = np.arange(2 ** n)
    latch_ph = latch_j * ((x >> latch_slot) & 1)

    def layer(w):
        w.phase(ph)
        if mixer == 'Hall':
            for q in range(n):
                w.hadamard(q)
        else:
            assert n % 2 == 0
            m = M_SQISWAP if mixer == 'sqiswap' else M_HS
            for k in range(n // 2):
                w.pairmix(k, k + n // 2, m)
        w.normalize()

    def round_(w, chord, r):
        mask = chord if (chord_mode == 'every' or r == 0) else 0
        if order == 'layer_first':
            layer(w); w.flip(mask); layer(w); w.phase(latch_ph)
        else:
            w.flip(mask); layer(w); w.phase(latch_ph); layer(w)
        w.normalize()
    return round_, layer


def canon_prob(Q, k):
    """canonical exact form of a probability vector: divide by 2 while all even"""
    Q = Q.copy()
    while k >= 1 and all(int(v) % 2 == 0 for v in Q.ravel()):
        Q = Q // 2; k -= 1
    return k, tuple(tuple(int(v) for v in r) for r in Q)


def render(n, chord, rounds, box):
    round_, _ = box
    w = Wave(n)
    for r in range(rounds):
        round_(w, chord, r)
    return w


def prob_key(w):
    Q, k = w.probs()
    return canon_prob(Q, k)


def support(w):
    return tuple(np.nonzero(~w.zero_rows())[0])


def exact_real_float(q):
    return float(np.real(np.array(q, dtype=float) @ ZC))


def kernel(n):
    h = n // 2
    return [sum(((d >> k) & 1) << k | ((d >> k) & 1) << (k + h) for k in range(h)) for d in range(2 ** h)]


def keybits(c, n):
    h = n // 2
    return tuple(((c >> k) & 1) ^ ((c >> (k + h)) & 1) for k in range(h))


def p_target(latch_j):
    """p = cos^2(theta/2), theta = 2 pi latch_j / 24: p = (2 + z^j + z^-j) / 4 ; returns p, 1-p as elems"""
    p = elem_from_powers({0: 2, latch_j: 1, NZ - latch_j: 1})
    q = elem_from_powers({0: 2, latch_j: -1, NZ - latch_j: -1})
    return p, q   # each over 4


def eq_scaled(a, ka, b, kb):
    """a / 2^ka == b / 2^kb for coefficient tuples"""
    if ka > kb:
        return all(x == y * 2 ** (ka - kb) for x, y in zip(a, b))
    return all(x * 2 ** (kb - ka) == y for x, y in zip(a, b))


def mul_el(a, b):
    out = [0] * DEG
    for i in range(DEG):
        for j in range(DEG):
            if a[i] and b[j]:
                for q in range(DEG):
                    out[q] += a[i] * b[j] * POW[i + j][q]
    return tuple(out)


def odds_check(probkey, latch_j):
    """Is the nonzero part {p^2, p(1-p), p(1-p), (1-p)^2}? Exact."""
    k, rows = probkey
    nz = [r for r in rows if any(r)]
    p, q = p_target(latch_j)
    targets = [(mul_el(p, p), 4), (mul_el(p, q), 4), (mul_el(p, q), 4), (mul_el(q, q), 4)]
    if len(nz) != 4:
        return False
    used = [False] * 4
    for r in nz:
        hit = False
        for i, (t, kt) in enumerate(targets):
            if not used[i] and eq_scaled(r, k, t, kt):
                used[i] = True; hit = True; break
        if not hit:
            return False
    return True


def box_study(n, mixer, latch_j, chord_mode, order, rounds=3, scan_rounds=0, chords=None, conserved=False):
    box = make_box(n, mixer, latch_j, chord_mode, order)
    res = {}
    chords = list(range(2 ** n)) if chords is None else chords
    keys = {}
    norm_ok = True
    for c in chords:
        w = render(n, c, rounds, box)
        Q, k = w.probs()
        tot = Q.sum(axis=0)
        if not eq_scaled(tuple(int(v) for v in tot), k, (1, 0, 0, 0, 0, 0, 0, 0), 0):
            norm_ok = False
        keys[c] = canon_prob(Q, k)
    res['norm_kept_exactly'] = norm_ok
    R1 = defaultdict(list)
    for c, kk in keys.items():
        R1[kk].append(c)
    res['renders_R1'] = len(R1)
    res['class_sizes_R1'] = dict(Counter(len(v) for v in R1.values()))
    # does R1 depend only on the key bits (slot k XOR slot k + n/2)?
    if n % 2 == 0 and chords == list(range(2 ** n)):
        kb = {}
        for c in chords:
            kb.setdefault(keybits(c, n), set()).add(keys[c])
        res['R1_function_of_keybits'] = all(len(v) == 1 for v in kb.values())
        res['keybits_classes_equal_R1_classes'] = res['R1_function_of_keybits'] and len(R1) == 2 ** (n // 2)
        # R2: alike up to flipping an opposite pair in the outputs too
        K = kernel(n)
        def r2(c):
            k0, rows = keys[c]
            best = None
            for d in K:
                perm = tuple(rows[x ^ d] for x in range(2 ** n))
                if best is None or perm < best:
                    best = perm
            return (k0, best)
        R2 = defaultdict(list)
        for c in chords:
            R2[r2(c)].append(c)
        res['renders_R2'] = len(R2)
        res['R2_function_of_keybits'] = all(len({r2(c) for c in chords if keybits(c, n) == kk}) == 1
                                            for kk in set(keybits(c, n) for c in chords))
    # odds at the flush
    sup = Counter(sum(1 for r in kk[1] if any(r)) for kk in keys.values())
    res['outputs_per_chord'] = dict(sup)
    res['odds_p2_pq_pq_q2'] = sum(odds_check(kk, latch_j) for kk in keys.values())
    ex = keys[chords[0]]
    res['example_odds_float'] = sorted([round(exact_real_float(r) / 2 ** ex[0], 6) for r in ex[1] if any(r)], reverse=True)
    if scan_rounds:
        reps = chords[:1] if n > 8 else ([c for c in chords if c < 2 ** (n // 2)] if n % 2 == 0 else chords[:8])
        scan = {}
        for c in reps:
            w = Wave(n); rnd = box[0]
            sizes = []
            for r in range(scan_rounds):
                rnd(w, c, r)
                sizes.append(int((~w.zero_rows()).sum()))
            scan[c] = sizes
        res['support_by_round'] = {str(c): v for c, v in scan.items()}
        allsc = list(scan.values())
        res['rounds_with_at_most_4_outputs_all_reps'] = [r + 1 for r in range(scan_rounds)
                                                         if all(s[r] <= 4 for s in allsc)]
        res['rounds_with_one_output_all_reps'] = [r + 1 for r in range(scan_rounds) if all(s[r] == 1 for s in allsc)]
    if conserved:
        res['conserved'] = conserved_counts(n, box)
    return res, keys


def conserved_counts(n, box):
    """Weighted counts sum_i w_i x_i kept by one layer tick (and by the latch tick, diagonal) exactly:
    the null space of all differences x - y with an exact nonzero amount from |x> to |y>; and the
    same over GF(2) (parities)."""
    import sympy
    _, layer = box
    diffs = set()
    for x in range(2 ** n):
        w = Wave(n); w.P[0, 0] = 0; w.P[x, 0] = 1
        layer(w)
        for y in np.nonzero(~w.zero_rows())[0]:
            if y != x:
                d = tuple(((x >> i) & 1) - ((int(y) >> i) & 1) for i in range(n))
                diffs.add(d)
    if not diffs:
        return dict(rational_rank=n, basis=[list(map(str, r)) for r in np.eye(n, dtype=int)])
    M = sympy.Matrix(list(diffs))
    ns = M.nullspace()
    basis = [[str(v) for v in vec] for vec in ns]
    # GF(2)
    Mb = [[abs(v) % 2 for v in d] for d in diffs]
    ns2 = gf2_nullspace(Mb, n)
    return dict(rational_dim=len(ns), rational_basis=basis, gf2_dim=len(ns2),
                gf2_basis=[''.join(map(str, v)) for v in ns2], moves=len(diffs))


def gf2_nullspace(rows, n):
    rows = [r[:] for r in rows]
    piv = []
    r = 0
    A = [list(x) for x in {tuple(x) for x in rows}]
    for col in range(n):
        sel = None
        for i in range(r, len(A)):
            if A[i][col]:
                sel = i; break
        if sel is None:
            continue
        A[r], A[sel] = A[sel], A[r]
        for i in range(len(A)):
            if i != r and A[i][col]:
                A[i] = [(a ^ b) for a, b in zip(A[i], A[r])]
        piv.append(col); r += 1
        if r == len(A):
            break
    free = [c for c in range(n) if c not in piv]
    basis = []
    for f in free:
        v = [0] * n; v[f] = 1
        for i, pc in enumerate(piv):
            if A[i][f]:
                v[pc] = 1
        basis.append(v)
    return basis


VARIANTS = [(m, cm, o) for m in ['Hall', 'sqiswap', 'HSd'] for cm in ['every', 'once']
            for o in ['layer_first', 'input_first']]


def part_B():
    t0 = time.time()
    n = BOX_SLOTS
    lj = int(round(NZ * float(EIGHTH_TURN)))
    B = {}
    for (m, cm, o) in VARIANTS:
        res, keys = box_study(n, m, lj, cm, o, rounds=REFOCUS_ORDER, scan_rounds=24, conserved=(cm == 'every' and o == 'layer_first'))
        name = f'{m}/{cm}/{o}'
        B[name] = res
        print('B', name, {k: v for k, v in res.items() if k not in ('support_by_round',)}, f'{time.time()-t0:.0f}s')
        OUT['B'] = B
        save()


def part_C():
    t0 = time.time()
    CP = os.path.join(HERE, 'results_sizes.json')
    C = json.load(open(CP)).get('C', {}) if os.path.exists(CP) else {}
    lj8 = int(round(NZ * float(EIGHTH_TURN)))
    jobs = []
    for n in [6, 7, 9, 10]:
        for (m, cm, o) in VARIANTS:
            if m != 'Hall' and n % 2:
                continue
            if o != 'layer_first':
                continue
            jobs.append((n, m, cm, o, lj8))
    for lj in [2, 1]:
        for (m, cm, o) in VARIANTS:
            if o == 'layer_first':
                jobs.append((BOX_SLOTS, m, cm, o, lj))
    for (n, m, cm, o, lj) in jobs:
        name = f'n{n}/{m}/{cm}/{o}/latch{lj}of24'
        if name in C:
            continue
        res, keys = box_study(n, m, lj, cm, o, rounds=REFOCUS_ORDER, scan_rounds=12 if n <= 8 else 9)
        C[name] = res
        print('C', name, {k: v for k, v in res.items() if k not in ('support_by_round',)}, f'{time.time()-t0:.0f}s')
        OUT['C'] = C
        save(CP)


# ============================================================================================
# Floats (said as such): all chords at once, for 12 slots, where the exact engine is too slow.
# ============================================================================================
def float_all_chords(n, mixer, latch_j, chord_mode, order, rounds):
    D = 2 ** n
    x = np.arange(D)
    ph = np.exp(2j * np.pi * layer_phases(n) / NZ)
    lat = np.exp(2j * np.pi * latch_j * ((x >> (n - 2)) & 1) / NZ)
    V = np.zeros((D, D), complex)      # column c: the wave of chord c
    V[0, :] = 1
    s = 1 / np.sqrt(2)
    def layer(V):
        V = V * ph[:, None]
        if mixer == 'Hall':
            for q in range(n):
                b = 1 << q
                i0 = x[(x & b) == 0]; i1 = i0 | b
                a, c = V[i0].copy(), V[i1].copy()
                V[i0] = (a + c) * s; V[i1] = (a - c) * s
        else:
            blk = np.array([[1, 1j], [1j, 1]]) * s if mixer == 'sqiswap' else np.array([[1, 1j], [1, -1j]]) * s
            for k in range(n // 2):
                bp, bq = 1 << k, 1 << (k + n // 2)
                s01 = x[((x & bp) == 0) & ((x & bq) != 0)]; s10 = s01 ^ bp ^ bq
                a, c = V[s01].copy(), V[s10].copy()
                V[s01] = blk[0, 0] * a + blk[0, 1] * c; V[s10] = blk[1, 0] * a + blk[1, 1] * c
        return V
    cols = np.arange(D)
    def flip(V, r):
        if chord_mode == 'once' and r > 0:
            return V
        # column c flipped by mask c: new[y, c] = old[y ^ c, c]
        return V[x[:, None] ^ cols[None, :], cols[None, :]]
    for r in range(rounds):
        if order == 'layer_first':
            V = layer(V); V = flip(V, r); V = layer(V); V = V * lat[:, None]
        else:
            V = flip(V, r); V = layer(V); V = V * lat[:, None]; V = layer(V)
    return np.abs(V) ** 2


def float_render_count(P, n, tol=1e-9):
    D = P.shape[0]
    keys = {}
    for c in range(D):
        keys[c] = tuple(np.round(P[:, c] / tol).astype(np.int64))
    R1 = len(set(keys.values()))
    fk = all(len({keys[c] for c in range(D) if keybits(c, n) == kk}) == 1 for kk in set(keybits(c, n) for c in range(D)))
    return R1, fk


def part_C12():
    """12 slots, floats."""
    CP = os.path.join(HERE, 'results_sizes.json')
    C = json.load(open(CP)).get('C12_float', {}) if os.path.exists(CP) else {}
    for (m, cm, o) in VARIANTS:
        if o != 'layer_first':
            continue
        P = float_all_chords(12, m, int(round(NZ * float(EIGHTH_TURN))), cm, o, REFOCUS_ORDER)
        R1, fk = float_render_count(P, 12)
        sup = Counter(int((P[:, c] > 1e-12).sum()) for c in range(P.shape[1]))
        C[f'n12/{m}/{cm}/{o}'] = dict(renders_R1_float=R1, R1_function_of_keybits_float=fk,
                                      outputs_per_chord_float=dict(sup))
        # refocus scan for chord 0 and chord 1, floats
        print('C12', m, cm, o, R1, fk, dict(sup))
    OUT['C12_float'] = C
    save(CP)


# ============================================================================================
# Splits of the chords, the sixteen against the map's sixteen, the threes (part C3, C4, E)
# ============================================================================================
def part_S():
    n = BOX_SLOTS
    h = n // 2
    S = {}
    lj = int(round(NZ * float(EIGHTH_TURN)))
    box = make_box(n, 'Hall', lj, 'every', 'layer_first')
    keys, waves = {}, {}
    for c in range(2 ** n):
        w = render(n, c, REFOCUS_ORDER, box)
        waves[c] = w
        keys[c] = prob_key(w)
    K = kernel(n)
    zero_class = [c for c in range(2 ** n) if keys[c] == keys[0]]
    S['chords_rendering_like_the_empty_chord'] = len(zero_class)
    S['those_are_the_kernel'] = sorted(zero_class) == sorted(K)
    others = [c for c in range(2 ** n) if c not in set(zero_class)]
    wt = lambda c: bin(c).count('1')
    S['others'] = len(others)
    S['others_by_slots_on'] = dict(sorted(Counter(wt(c) for c in others).items()))
    S['others_by_parity'] = dict(even=sum(1 for c in others if wt(c) % 2 == 0), odd=sum(1 for c in others if wt(c) % 2))
    S['others_by_keys_on'] = dict(sorted(Counter(sum(keybits(c, n)) for c in others).items()))
    q = lambda c: sum(((c >> k) & 1) & ((c >> (k + h)) & 1) for k in range(h)) % 2
    S['all_nonzero_by_pair_form_q'] = dict(q1=sum(1 for c in range(1, 2 ** n) if q(c)), q0=sum(1 for c in range(1, 2 ** n) if not q(c)))
    S['others_by_q'] = dict(q1=sum(1 for c in others if q(c)), q0=sum(1 for c in others if not q(c)))
    # what the machine computes per render: the set of four outputs; their weights' parities; the odds
    # placement. Does any of these separate even from odd chords, or the 112 from the 128?
    props = {}
    for c in range(2 ** n):
        k0, rows = keys[c]
        outs = [x for x in range(2 ** n) if any(rows[x])]
        top = max(outs, key=lambda x: exact_real_float(rows[x]))
        props[c] = dict(out_parities=tuple(sorted(wt(x) % 2 for x in outs)),
                        out_weights=tuple(sorted(wt(x) for x in outs)),
                        top_output=top, top_keybits=keybits(top, n),
                        outs=tuple(sorted(outs)))
    # map class -> translation of outputs relative to the empty chord's outputs
    base = set(props[0]['outs'])
    trans = {}
    for c in range(2 ** n):
        o = set(props[c]['outs'])
        ds = [d for d in range(2 ** n) if {x ^ d for x in base} == o]
        trans[keybits(c, n)] = ds
    S['outputs_are_translates_of_the_empty_chords'] = all(len(v) >= 1 for v in trans.values())
    S['translation_by_class'] = {''.join(map(str, kk)): [format(d, '08b')[::-1] for d in v] for kk, v in sorted(trans.items())}
    # is the translation linear in the key bits, and is it a kernel element?
    tr = {kk: v[0] for kk, v in trans.items()}
    lin = all(tr[tuple(a ^ b for a, b in zip(k1, k2))] in [d1 ^ d2 for d1 in trans[k1] for d2 in trans[k2]]
              for k1 in tr for k2 in tr)
    S['translation_linear_in_keybits'] = lin
    S['translation_in_kernel'] = all(any(d in K for d in v) for v in trans.values())
    sep = {}
    for pname in ['out_parities', 'out_weights']:
        ev = {props[c][pname] for c in others if wt(c) % 2 == 0}
        od = {props[c][pname] for c in others if wt(c) % 2 == 1}
        sep[pname] = dict(even_values=sorted(map(str, ev)), odd_values=sorted(map(str, od)), separates=not (ev & od))
    S['does_a_render_property_separate_even_from_odd'] = sep
    # global phases between chords in one class: equal up to a phase? which phase?
    phases = {}
    for c in range(2 ** n):
        rep = c & ((1 << h) - 1) ^ ((c >> h) & ((1 << h) - 1))  # class rep: key bits on the front faces
        w1, w0 = waves[c], waves[rep]
        x0 = next(x for x in range(2 ** n) if any(w0.P[x]))
        a1 = tuple(w1.P[x0]); a0 = tuple(w0.P[x0])
        P0, P1, k0_, k1_ = w0.P, w1.P, w0.k, w1.k
        while k0_ < k1_:
            P0 = P0.dot(SQ2MAT); k0_ += 1
        while k1_ < k0_:
            P1 = P1.dot(SQ2MAT); k1_ += 1
        found = None
        for j in range(NZ):
            if np.array_equal(P0.dot(ZMAT[j]) if j else P0, P1):
                found = j; break
        if found is None:
            # equal up to a phase on each output? (a diagonal of powers of z)
            diag = set()
            okd = True
            for x in range(2 ** n):
                if not any(P0[x]):
                    if any(P1[x]):
                        okd = False
                    continue
                jj = [j for j in range(NZ) if tuple(np.array(P0[x:x+1]).dot(ZMAT[j])[0] if j else P0[x]) == tuple(P1[x])]
                if not jj:
                    okd = False
                else:
                    diag.add(jj[0])
            found = ('diag', tuple(sorted(diag))) if okd else ('other',)
        phases[c] = found
    S['states_in_a_class_equal_up_to_a_phase'] = all(isinstance(v, int) for v in phases.values())
    S['states_in_a_class_equal_up_to_a_phase_on_each_output'] = all(isinstance(v, int) or v[0] == 'diag' for v in phases.values())
    ph_counter = Counter(phases.values())
    S['phase_powers_of_z24_seen'] = dict(sorted((str(k), v) for k, v in ph_counter.items()))
    # does the phase follow (-1)^q(d) for d = c XOR rep?
    def qd(c):
        rep = c & ((1 << h) - 1) ^ ((c >> h) & ((1 << h) - 1))
        return q(c ^ rep)
    if all(isinstance(v, int) for v in phases.values()):
        S['phase_is_minus_one_to_q'] = all((phases[c] % NZ) == (12 * q(c ^ (c & ((1 << h) - 1) ^ ((c >> h) & ((1 << h) - 1))))) % NZ for c in range(2 ** n))
        S['phase_by_q_of_c'] = dict(Counter((q(c), phases[c]) for c in range(2 ** n)).most_common())
        S['phase_by_q_of_c'] = {str(k): v for k, v in S['phase_by_q_of_c'].items()}
    # numbers: 2^(n-1) - 2^(n/2) against 2 n (n - 1) (the roots of D_n), every even n to 40
    S['even_n_where_even_others_equal_Dn_roots'] = [m for m in range(2, 41, 2) if 2 ** (m - 1) - 2 ** (m // 2) == 2 * m * (m - 1)]
    S['even_n_where_others_equal_2n(n-1)+2^(n-1)'] = [m for m in range(2, 41, 2) if 2 ** m - 2 ** (m // 2) == 2 * m * (m - 1) + 2 ** (m - 1)]
    # C4: the box's sixteen (key bits, F2^4) against the map's sixteen (even subsets of five, charges)
    Qw = [F(COLOUR_CHARGE_STEP)] * ALIKE_OF_FIVE + [F(CHARGE_UNIT), F(0)]
    assert len(Qw) == CHI_MATTER
    evens = [s for s in range(2 ** CHI_MATTER) if bin(s).count('1') % 2 == 0]
    assert len(evens) == KINDS
    charge = {s: sum(Qw[i] for i in range(CHI_MATTER) if (s >> i) & 1) for s in evens}
    kb = list(itertools.product([0, 1], repeat=h))
    # (i) coordinate matches: drop one chi as the parity fill, keys onto the other four in some order
    coord = set()
    for drop in range(CHI_MATTER):
        rest = [i for i in range(CHI_MATTER) if i != drop]
        for perm in itertools.permutations(rest):
            mp = []
            for kk in kb:
                s = sum(1 << perm[k] for k in range(h) if kk[k])
                if bin(s).count('1') % 2:
                    s |= 1 << drop
                mp.append(s)
            coord.add(tuple(mp))
    # (ii) linear maps F2^4 -> evens (as F2^4 with basis of pairs): all bijective linear maps
    basis_e = [0b00011, 0b00101, 0b01001, 0b10001]   # pairs {0,i}; evens = their span
    lin = set()
    vecs = list(range(1, 16))
    for imgs in itertools.permutations(range(1, 16), 4):
        # images in coordinates over basis_e
        def comb_(v):
            s = 0
            for i in range(4):
                if (v >> i) & 1:
                    s ^= basis_e[i]
            return s
        cols = [comb_(v) for v in imgs]
        mp = []
        for kk in kb:
            s = 0
            for k in range(h):
                if kk[k]:
                    s ^= cols[k]
            mp.append(s)
        if len(set(mp)) == 16:
            lin.add(tuple(mp))
    # box-side charges: the tower's weights put in on the keys (colour keys -1/3, the weak key 1);
    # which key is weak is the tower's (key 2, the latch's); all four choices counted.
    res = {}
    for weak in range(h):
        wk = [F(COLOUR_CHARGE_STEP)] * h
        wk[weak] = F(CHARGE_UNIT)
        bq = [sum(wk[k] for k in range(h) if kk[k]) for kk in kb]
        res[weak] = dict(coord_matches_keeping_charge=sum(1 for mp in coord if all(charge[mp[i]] == bq[i] for i in range(16))),
                         linear_matches_keeping_charge=sum(1 for mp in lin if all(charge[mp[i]] == bq[i] for i in range(16))))
    S['C4'] = dict(map_kinds=len(evens), coordinate_matches=len(coord), linear_matches=len(lin),
                   charge_kept_by_weak_key=res,
                   all_bijections_keeping_charge='product of factorials of the charge multiplicities',
                   map_charge_multiplicities=dict(sorted((str(k), v) for k, v in Counter(charge.values()).items())))
    # E: symmetries of the box (ring automorphisms that fix the latch slot) acting on the 16 classes
    def rot(c, r):
        return sum(((c >> i) & 1) << ((i + r) % n) for i in range(n))
    def refl(c, a):
        return sum(((c >> i) & 1) << ((a - i) % n) for i in range(n))
    L = n - 2
    syms = [lambda c: c] + [lambda c, a=2 * L: refl(c, a)]
    orb = set()
    for kk in kb:
        c = sum(kk[k] << k for k in range(h))
        o = frozenset(keybits(g(c), n) for g in syms)
        orb.add(o)
    S['E_class_orbits_under_symmetries_fixing_latch'] = sorted(len(o) for o in orb)
    full = set()
    for kk in kb:
        c = sum(kk[k] << k for k in range(h))
        o = frozenset(keybits(g(c), n) for g in [lambda c, r=r: rot(c, r) for r in range(n)] + [lambda c, a=a: refl(c, a) for a in range(n)])
        full.add(o)
    S['E_class_orbits_under_whole_ring'] = sorted(len(o) for o in full)
    OUT['S'] = S
    save()
    for k, v in S.items():
        print(k, v)


# ============================================================================================
# Part F: why the mixer of runs 833-845 refocuses every third round, exactly, in binary arithmetic.
# The layer (S on every slot, a sign on every link of a graph with adjacency A, H on every slot) is a
# Clifford step; it maps the sign-type moves (Z) to sign-type moves (so its power is a permutation with
# phases, "monomial", and the box refocuses) at tick k exactly when U_k(A + I) = 0 over the two-element
# field, U_0 = 0, U_1 = I, U_{k+1} = (A + I) U_k + U_{k-1} (derivation: the step's binary matrix M
# satisfies M^2 = (A + I) M + I, so M^k = U_k M + U_{k-1}; its Z -> X block is U_k). Checked against the
# float layer powers for rings 2 to 10 (crosscheck in part F).
# ============================================================================================
def f2_mat_mul(A, B):
    return (A.astype(np.int64) @ B.astype(np.int64)) % 2


def refocus_ticks(A, kmax=48):
    n = A.shape[0]
    I = np.eye(n, dtype=np.int64)
    Bm = (A + I) % 2
    Uprev, U = np.zeros((n, n), np.int64), I.copy()
    ticks = []
    for k in range(1, kmax + 1):
        if not U.any():
            ticks.append(k)
        Uprev, U = U, (f2_mat_mul(Bm, U) + Uprev) % 2
    return ticks


def ring_adj(n):
    A = np.zeros((n, n), np.int64)
    if n == 2:
        A[0, 1] = A[1, 0] = 1
        return A
    for k in range(n):
        A[k, (k + 1) % n] = A[(k + 1) % n, k] = 1
    return A


def trees(nn):
    """all trees on nn nodes up to shape (Pruefer codes, deduplicated by a canonical form)"""
    import networkx as nx
    return list(nx.nonisomorphic_trees(nn))


def pruefer_edges(code, nn):
    deg = [1] * nn
    for c in code:
        deg[c] += 1
    edges = []
    for c in code:
        leaf = min(i for i in range(nn) if deg[i] == 1)
        edges.append((leaf, c)); deg[leaf] -= 1; deg[c] -= 1
    u, v = [i for i in range(nn) if deg[i] == 1]
    edges.append((u, v))
    return edges


def tree_canon(edges, nn):
    adj = defaultdict(list)
    for i, j in edges:
        adj[i].append(j); adj[j].append(i)
    def enc(v, p):
        return '(' + ''.join(sorted(enc(w, v) for w in adj[v] if w != p)) + ')'
    return min(enc(r, -1) for r in range(nn))


def part_F():
    Fr = {}
    Fr['rings'] = {n: refocus_ticks(ring_adj(n))[:6] for n in range(2, 17)}
    # float cross-check for rings 2..10: the layer power is monomial exactly at these ticks
    import importlib
    chk = {}
    for n in range(2, 11):
        D = 2 ** n; x = np.arange(D)
        V = np.eye(D, dtype=complex) * np.exp(2j * np.pi * layer_phases(n) / NZ)[:, None]
        for q in range(n):
            b = 1 << q; i0 = x[(x & b) == 0]; i1 = i0 | b
            a, c = V[i0].copy(), V[i1].copy(); V[i0] = (a + c) / np.sqrt(2); V[i1] = (a - c) / np.sqrt(2)
        M = np.eye(D, dtype=complex); got = []
        for k in range(1, 25):
            M = V @ M
            if np.all((np.abs(M) > 1e-9).sum(axis=0) == 1):
                got.append(k)
        chk[n] = got == [t for t in refocus_ticks(ring_adj(n)) if t <= 24]
    Fr['float_crosscheck_rings_2_to_10'] = chk
    # graphs on eight nodes: E8's diagram (Bourbaki edges 1-3, 3-4, 4-2, 4-5, 5-6, 6-7, 7-8), every tree
    Fr['trees'] = {}
    for nn in [5, 6, 7, 8]:
        seen = {}
        for code in itertools.product(range(nn), repeat=nn - 2):
            edges = pruefer_edges(list(code), nn)
            key = tree_canon(edges, nn)
            if key in seen:
                continue
            A = np.zeros((nn, nn), np.int64)
            for i, j in edges:
                A[i, j] = A[j, i] = 1
            seen[key] = refocus_ticks(A)[:3]
        Fr['trees'][nn] = dict(trees=len(seen), first_refocus_tick=dict(Counter(str(v[:1]) for v in seen.values())),
                               refocus_at_6_ticks=sum(1 for v in seen.values() if 6 in v))
    OUT['F'] = Fr
    save()
    print(Fr)


def part_R():
    """Renders round by round, every chord, exact: how many different renders at each round, for the
    mixer of runs 833-845 (chord every round, layer first) and the two count-keeping mixers, at sizes
    4 to 10; the comparison is at every round, so each size is also seen at its own refocus round."""
    import hashlib
    RP = os.path.join(HERE, 'results_rounds.json')
    Rr = json.load(open(RP)).get('R', {}) if os.path.exists(RP) else {}
    lj = int(round(NZ * float(EIGHTH_TURN)))
    plan = [(4, 'Hall', 8), (6, 'Hall', 12), (7, 'Hall', 18), (8, 'Hall', 12), (9, 'Hall', 21), (10, 'Hall', 15),
            (6, 'HSd', 9), (8, 'HSd', 9), (10, 'HSd', 9), (6, 'sqiswap', 6), (8, 'sqiswap', 6), (10, 'sqiswap', 6)]
    for (n, m, R_) in plan:
        name = f'n{n}/{m}/every/layer_first'
        if name in Rr:
            continue
        t0 = time.time()
        box = make_box(n, m, lj, 'every', 'layer_first')
        per_round = [set() for _ in range(R_)]
        per_round_kb = [defaultdict(set) for _ in range(R_)]
        supp = [Counter() for _ in range(R_)]
        for c in range(2 ** n):
            w = Wave(n)
            for r in range(R_):
                box[0](w, c, r)
                k0, rows = prob_key(w)
                hsh = hashlib.sha256(repr((k0, rows)).encode()).hexdigest()
                per_round[r].add(hsh)
                if n % 2 == 0:
                    per_round_kb[r][keybits(c, n)].add(hsh)
                supp[r][sum(1 for x in rows if any(x))] += 1
        out = []
        for r in range(R_):
            d = dict(round=r + 1, renders=len(per_round[r]), outputs=dict(supp[r]))
            if n % 2 == 0:
                d['function_of_keybits'] = all(len(v) == 1 for v in per_round_kb[r].values())
            out.append(d)
        Rr[name] = out
        print('R', name, [(d['round'], d['renders'], d.get('function_of_keybits'), sorted(d['outputs'])[:3]) for d in out], f'{time.time()-t0:.0f}s')
        OUT['R'] = Rr
        save(RP)


if __name__ == '__main__':
    parts = sys.argv[1:] or ['A', 'D', 'B', 'C']
    for p in parts:
        {'A': part_A, 'D': part_D, 'B': part_B, 'C': part_C, 'C12': part_C12, 'S': part_S, 'F': part_F, 'R': part_R}[p]()
