"""run2156: section 3 of notes/NUCLEUS.md ("What is exact on five places"), recomputed from physics/ and src/python/physics/engine.py
with integers and Fractions, every statement asserted or its failure recorded; and what depends on a choice.

Words (the working rules): chronon = a root with its opposite; tick W; place = one of five roots with product +1 two by two that the
tick cycles; mover = a difference of two places; nucleon root = a root with product +1 with exactly three places and 0 with the
other two; slot = the two places it leaves empty; closed four = two proton and two neutron roots, product 0 two by two.
STRUCTURE = a count on E8's roots with the tick.  READING = calling a root a proton etc.  Kinds are read from the day's
bit sums on even and odd ticks (EO), a count on the tick; the names proton and neutron are readings.

Run: PYTHONPATH=. .venv/bin/python sims/run2156/run.py > sims/run2156/out.txt
"""
import sys, os, json, itertools, collections, time
from fractions import Fraction
from math import comb
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, ROOT)
sys.path.insert(0, os.path.join(ROOT, 'holodeck'))
import numpy as np
from physics import e8, tick
from physics import engine as E

T0 = time.time()
RES = {}
UNDECIDED = []
DISCREPANCIES = []
FAILS = []


def log(*a):
    print(f'[{time.time() - T0:6.1f}s]', *a, flush=True)


def check(key, cond, detail=''):
    """record a statement of the write-up: reproduced (True) or not"""
    RES.setdefault('statements', {})[key] = {'reproduced': bool(cond), 'detail': str(detail)}
    log(('OK   ' if cond else 'FAIL ') + key + ((' | ' + str(detail)) if detail != '' else ''))
    if not cond:
        FAILS.append(key)


# ----------------------------------------------------------------------------------------------------------- setup
R = np.array(e8.ROOTS, dtype=np.int64)
C = np.array(e8.CARTAN, dtype=np.int64)
G = R @ C @ R.T
idx = lambda v: e8.INDEX[tuple(int(t) for t in v)]
WT = np.array(tick.tick_matrix(), dtype=np.int64)
W = np.array([idx(WT @ R[i]) for i in range(240)])
NEG = np.array([idx(-R[i]) for i in range(240)])
TH = np.array(e8.THETA, dtype=np.int64)
BIT = R @ C @ TH                                    # <a, theta>, the bit a chronon has just hopped on
assert (W == E.WPERM).all() and (BIT == E.BIT).all() and (BIT[W] == E.HOP).all()      # src/python/physics/ and the engine agree
chi = lambda r: min(int(r), int(NEG[r]))
PAIR = -np.ones((240, 240), dtype=np.int64)         # a + b if product -1, a - b if product +1
for a in range(240):
    for b in range(240):
        if G[a, b] == -1:
            PAIR[a, b] = idx(R[a] + R[b])
        elif G[a, b] == 1:
            PAIR[a, b] = idx(R[a] - R[b])


def orbit(r):
    o = [int(r)]
    while W[o[-1]] != r:
        o.append(int(W[o[-1]]))
    return o


def EO(r):
    """bit sums over the even and the odd ticks of a day"""
    s, e, o = r, 0, 0
    for t in range(30):
        s = W[s]
        if t % 2 == 0:
            e += int(BIT[s])
        else:
            o += int(BIT[s])
    return (e, o)


def hops(r):
    out, s = [], r
    for t in range(30):
        s = W[s]
        out.append(int(BIT[s]))
    return out


def close(S):
    """closure under the bracket: product -1 adds, product +1 subtracts, with opposites"""
    S = set(int(a) for a in S) | {int(NEG[a]) for a in S}
    stack = list(S)
    while stack:
        x = stack.pop()
        for y in list(S):
            z = PAIR[x, y]
            if z >= 0 and z not in S:
                for w in (int(z), int(NEG[z])):
                    if w not in S:
                        S.add(w)
                        stack.append(w)
    return S


def lines(S):
    """closed threes: unordered triples of chronons a, b, c in S with a + b + c = 0 for some signs"""
    out = set()
    for a in S:
        for b in S:
            if G[a, b] == -1:
                c = int(NEG[PAIR[a, b]])
                if c in S:
                    out.add(frozenset((chi(a), chi(b), chi(c))))
    return out


# ------------------------------------------------------------------------------------- A. the choice of the five places
log('A. which five roots are the places')
adj = [sum(1 << j for j in range(240) if G[i, j] == 1) for i in range(240)]
fives, kept = [], []


def rec(cl, cand):
    if len(cl) == 5:
        fives.append(tuple(cl))
        return
    c = cand
    while c:
        b = c & -c
        j = b.bit_length() - 1
        c ^= b
        rec(cl + [j], cand & adj[j] & ~((1 << (j + 1)) - 1))


for i in range(240):
    rec([i], adj[i] & ~((1 << (i + 1)) - 1))
kept = [f for f in fives if all(W[a] in f for a in f)]
check('A1 fives of product +1 two by two in E8: 483,840', len(fives) == 483840, len(fives))
check('A2 the tick keeps exactly two of them (a set and its opposite), each cycled as a 5-cycle',
      len(kept) == 2 and {frozenset(int(NEG[a]) for a in kept[0])} == {frozenset(kept[1])}
      and all(len(orbit(f[0])) == 5 for f in kept), kept)
# Weyl orbit of one five under the eight simple reflections
refl = []
for i in range(8):
    col = (R @ C)[:, i]
    refl.append(np.array([idx(R[r] - col[r] * np.eye(8, dtype=np.int64)[i]) for r in range(240)]))
start = frozenset(fives[0])
seen = {start}
frontier = [start]
while frontier:
    nxt = []
    for f in frontier:
        for p in refl:
            g = frozenset(int(p[a]) for a in f)
            if g not in seen:
                seen.add(g)
                nxt.append(g)
    frontier = nxt
check('A3 E8\'s Weyl group is transitive on the 483,840 fives (one orbit)', len(seen) == 483840, len(seen))
RES['A_choice'] = {'fives': len(fives), 'kept_by_tick': [list(map(int, k)) for k in kept], 'weyl_orbit': len(seen),
                   'day_sums_of_the_two': [[int(tick.day_sum(tuple(R[a]))) for a in k] for k in kept]}

# ------------------------------------------------------------------------------------------------- B. the battery
def kind_labelling_table(H, slots, rings10):
    """the four alternating labellings of the two rings of ten, what each gives"""
    out = {}
    for bits_ in itertools.product((0, 1), repeat=2):
        kind = {}
        for o, b0 in zip(rings10, bits_):
            for i, r in enumerate(o):
                kind[r] = (b0 + i) % 2
        P = [r for r in kind if kind[r] == 0]
        N = [r for r in kind if kind[r] == 1]
        ch = {tuple(R[p] - R[next(n for n in slots[s] if kind[n] == 1)]) for s in slots for p in slots[s] if kind[p] == 0}
        fours = [f for f in itertools.combinations(P, 2) for g in itertools.combinations(N, 2)
                 if all(G[a, b] == 0 for a, b in itertools.combinations(f + g, 2))]
        out[str(bits_)] = {'changers': len(ch), 'closed_fours': len(fours),
                           'like_pairs': dict(collections.Counter(int(G[a, b]) for a, b in itertools.combinations(P, 2))),
                           'proton_neutron': dict(collections.Counter(int(G[a, b]) for a in P for b in N))}
    return out


def battery(H0, tag):
    """every statement of section 3 on the five places H0 (ring of the tick); tag '+' = day sum -6 set, '-' = its opposite"""
    log(f'--- battery on the set {tag}: places {sorted(H0)}')
    out = {}
    H = orbit(min(H0))
    sg = 1 if int(BIT[H].sum()) == -1 and int(sum(hops(H[0]))) == -6 else -1      # +1: places step down a frame a day
    ds = int(sum(hops(H[0])))
    check(f'[{tag}] 5 W h_i = h_(i+1), five places, product +1 two by two',
          len(H) == 5 and all(W[H[i]] == H[(i + 1) % 5] for i in range(5)) and all(G[a, b] == 1 for a, b in itertools.combinations(H, 2)))
    movers = {int(idx(R[a] - R[b])) for a in H for b in H if a != b}
    check(f'[{tag}] 5 movers: 20 roots h_i - h_j', len(movers) == 20)
    # nucleon roots
    f3 = [r for r in range(240) if sorted(int(x) for x in G[r, H]) == [0, 0, 1, 1, 1]]
    check(f'[{tag}] 5 nucleon roots: 20, every orbit of length 10', len(f3) == 20 and all(len(orbit(r)) == 10 for r in f3))
    rings10, seen_ = [], set()
    for r in f3:
        if r not in seen_:
            o = orbit(r)
            seen_ |= set(o)
            rings10.append(o)
    empty = {r: tuple(i for i, h in enumerate(H) if G[r, h] == 0) for r in f3}
    slots = collections.defaultdict(list)
    for r in f3:
        slots[empty[r]].append(r)
    check(f'[{tag}] 5 ten slots (the empty pairs), two nucleon roots each, product +1 between the two',
          len(slots) == 10 and all(len(v) == 2 and G[v[0], v[1]] == 1 for v in slots.values()))
    check(f'[{tag}] 5 two rings of ten under the tick', len(rings10) == 2 and all(len(o) == 10 for o in rings10))
    # kinds by the day's bit sums
    eo = {r: EO(r) for r in f3}
    KP = (-9, 6) if sg == 1 else (9, -6)
    KN = (6, -9) if sg == 1 else (-6, 9)
    P = [r for r in f3 if eo[r] == KP]
    N = [r for r in f3 if eo[r] == KN]
    check(f'[{tag}] 5 kind from the bit sums EO: ten roots of one kind, ten of the other, tick swaps kinds',
          len(P) == 10 and len(N) == 10 and all(W[r] in set(N) for r in P) and all(W[r] in set(P) for r in N), (KP, KN))
    kind = {r: 0 for r in P}
    kind.update({r: 1 for r in N})
    # the four alternating labellings
    tab = kind_labelling_table(H, slots, rings10)
    out['labellings'] = tab
    n_ok = sum(1 for v in tab.values() if v['closed_fours'] == 30 and v['changers'] == 1)
    check(f'[{tag}] 5 of the 4 labellings that alternate along the rings, 2 give 30 closed fours and one changer; EO is one of them',
          n_ok == 2 and tab[str((kind[rings10[0][0]], kind[rings10[1][0]]))]['closed_fours'] == 30, {k: (v['closed_fours'], v['changers']) for k, v in tab.items()})
    # slots under the tick
    sl_perm = {}
    for r in f3:
        sl_perm.setdefault(empty[r], set()).add(empty[int(W[r])])
    ok_perm = all(len(v) == 1 for v in sl_perm.values())
    sp = {k: next(iter(v)) for k, v in sl_perm.items()}
    cyc, sn = [], set()
    for k in sp:
        if k not in sn:
            c_, x = [], k
            while x not in sn:
                sn.add(x)
                c_.append(x)
                x = sp[x]
            cyc.append(c_)
    diffs = sorted({min((b - a) % 5, (a - b) % 5) for c_ in cyc for (a, b) in c_})
    check(f'[{tag}] 5 Q1: the tick permutes the ten slots as TWO rings of five (pentagon and pentagram edges), not one ring of ten',
          ok_perm and sorted(len(c_) for c_ in cyc) == [5, 5] and diffs == [1, 2] and all(len({min((b - a) % 5, (a - b) % 5) for (a, b) in c_}) == 1 for c_ in cyc), cyc)
    twin5 = all(W[W[W[W[W[r]]]]] == [x for x in slots[empty[r]] if x != r][0] for r in f3)
    check(f'[{tag}] 5 the twin (other kind, same slot) is five ticks on', twin5)
    # the changer
    c_set = set()
    for s, (a, b) in slots.items():
        p = a if kind[a] == 0 else b
        n = b if kind[a] == 0 else a
        c_set.add(tuple(R[p] - R[n]))
    check(f'[{tag}] 5 changer c = p - n of a slot: one root for all ten slots', len(c_set) == 1 and next(iter(c_set)) in e8.INDEX)
    c = idx(next(iter(c_set)))
    cp = collections.Counter(int(G[c, p]) for p in P)
    cn = collections.Counter(int(G[c, n]) for n in N)
    own_p = {int(G[c, p]) for p in P}
    out['changer'] = {'c.p over the ten proton roots': dict(cp), 'c.n over the ten neutron roots': dict(cn),
                      'c.(own slot p)': 1, 'c squared': int(G[c, c])}
    check(f'[{tag}] 5 DISCREPANCY: with c = p - n (the write-up\'s definition) c.p = +1 for all ten protons and c.n = -1 for all ten neutrons; the write-up says c.p = -1, c.n = +1',
          cp == {1: 10} and cn == {-1: 10}, f'c = p - n: c.p {dict(cp)}, c.n {dict(cn)}')
    DISCREPANCIES.append('c = p - n has c.p = +1, c.n = -1 (write-up has the signs reversed; they hold for c = n - p)')
    cm = int(NEG[c])
    cpm = collections.Counter(int(G[cm, p]) for p in P)
    cnm = collections.Counter(int(G[cm, n]) for n in N)
    check(f'[{tag}] 5 with c = n - p instead, c.p = -1 for all ten protons and c.n = +1 for all ten neutrons', cpm == {-1: 10} and cnm == {1: 10}, f'{dict(cpm)} {dict(cnm)}')
    # closed fours
    fours = [tuple(f) + tuple(g) for f in itertools.combinations(P, 2) for g in itertools.combinations(N, 2)
             if all(G[a, b] == 0 for a, b in itertools.combinations(f + g, 2))]
    half = {}
    for f in fours:
        v = R[list(f)].sum(0)
        half[f] = idx(v // 2) if (v % 2 == 0).all() and tuple(v // 2) in e8.INDEX else None
    byplace = collections.Counter(half[f] for f in fours)
    check(f'[{tag}] 5 30 closed fours, summed root = 2 h (h a place), six at each place',
          len(fours) == 30 and set(byplace) == set(H) and set(byplace.values()) == {6} and all(int(G[r, half[f]]) == 1 for f in fours for r in f))
    CF = [tuple(sorted(f)) for f in fours]
    cplace = [H.index(half[f]) for f in fours]
    # --- closed threes
    log(f'[{tag}] closed threes')
    surv = {}
    for z, n, nm in ((1, 1, 'deuteron'), (1, 2, 'triton'), (2, 1, 'helium-3'), (2, 2, 'helium-4')):
        cnt = collections.Counter()
        for ps in itertools.combinations(P, z):
            for ns in itertools.combinations(N, n):
                cl = close(list(ps) + list(ns))
                cnt[(len(cl) // 2, len(lines(cl)))] += 1
        surv[nm] = sorted(cnt.items())
    out['survey'] = {k: [[list(a), b] for a, b in v] for k, v in surv.items()}
    mx = {nm: max(l for (_, l), _ in v) for nm, v in surv.items()}
    check(f'[{tag}] 3 deuteron, triton, helium-4 make 1, 4, 16 closed threes AT MOST (richest choice of slots)',
          (mx['deuteron'], mx['triton'], mx['helium-4']) == (1, 4, 16), {nm: v for nm, v in surv.items()})
    # the 30 closed fours among the helium-4 choices
    cl4 = collections.Counter()
    for f in CF:
        cl = close(f)
        cl4[(len(cl) // 2, len(lines(cl)))] += 1
    out['closed_fours_closure'] = {str(k): v for k, v in cl4.items()}
    rich = collections.Counter()
    for ps in itertools.combinations(P, 2):
        for ns in itertools.combinations(N, 2):
            cl = close(list(ps) + list(ns))
            if len(lines(cl)) == 16:
                rich[(len(cl & set(H)), len(cl & movers))] += 1
    out['richest_helium4'] = {str(k): v for k, v in rich.items()}
    log(f'[{tag}] the 30 closed fours reach (chi, closed threes):', dict(cl4), '| richest helium-4 choices (places reached, movers reached):', dict(rich))
    ksub = {}
    for k in (2, 3, 4, 5):
        ksub[k] = sorted({len(lines(close(S))) for S in itertools.combinations(H, k)})
    check(f'[{tag}] 3 deuteron roots on 2, 3, 4, 5 places reach 1, 4, 10, 20 closed threes = C(k,2)+C(k,3), every choice of the places',
          all(v == [comb(k, 2) + comb(k, 3)] for k, v in ksub.items()) and [comb(k, 2) + comb(k, 3) for k in (2, 3, 4, 5)] == [1, 4, 10, 20], ksub)
    one = all(lines(close([a, b])) == {frozenset((chi(a), chi(b), chi(int(idx(R[a] - R[b])))))} for a, b in itertools.combinations(H, 2))
    check(f'[{tag}] 3 two places are joined by exactly one closed three (h, -h\', mover)', one)
    tri = all(len(lines(close(S))) - sum(len(lines(close(T))) for T in itertools.combinations(S, 2)) == 1 for S in itertools.combinations(H, 3))
    check(f'[{tag}] 3 three places on a triangle add one more closed three', tri)
    # --- capacity
    out.update(capacity(H, P, N, CF, cplace, tag))
    # --- clocks
    hp = hops(H[0])
    check(f'[{tag}] 3 a place steps one frame on one tick in five, 6 frames a day (down for the set with day sum -6, up for its opposite)',
          sorted(set(hops(h)[t] for h in H for t in range(30))) == ([-1, 0] if sg == 1 else [0, 1]) and all(sum(hops(h)) == ds for h in H)
          and all(sum(1 for x in hops(h) if x) == 6 and sorted({t % 5 for t, x in enumerate(hops(h)) if x}) in ([t % 5] for t in range(5)) for h in H), (ds, [t for t, x in enumerate(hp) if x]))
    dn = {sum(hops(r)) for r in f3}
    check(f'[{tag}] 3 a nucleon root moves -3 frames a day (sign by the set), orbit 10 alternating the kind',
          dn == {-3 * sg} and all(kind[int(W[r])] != kind[r] for r in f3), dn)
    fr = {}
    for r in f3:
        s, n, fl = r, 0, {}
        for t in range(1, 31):
            s = int(W[s])
            n += int(BIT[s])
            if t in (10, 20, 30):
                fl[t] = (n, s == r)
        fr[r] = fl
    check(f'[{tag}] 3 the three holders of one root sit at frames 0, -1, -2 at ticks 0, 10, 20 (the root is itself at 10, 20, 30; frame -1, -2, -3)',
          all(fr[r][10] == (-1 * sg, True) and fr[r][20] == (-2 * sg, True) and fr[r][30] == (-3 * sg, True) for r in f3))
    # rounds of closed fours
    cid = {f: k for k, f in enumerate(CF)}
    Wf = [cid[tuple(sorted(int(W[r]) for r in f))] for f in CF]
    rounds, sn2 = [], set()
    for k in range(30):
        if k not in sn2:
            o = [k]
            while Wf[o[-1]] != k:
                o.append(Wf[o[-1]])
            rounds.append(o)
            sn2 |= set(o)
    pl_seq = [[cplace[k] for k in o] for o in rounds]
    partner = collections.Counter()
    for k in range(30):
        f, g = CF[k], CF[Wf[Wf[Wf[Wf[Wf[k]]]]]]
        partner[(cplace[k] == cplace[Wf[Wf[Wf[Wf[Wf[k]]]]]], tuple(sorted(collections.Counter(int(G[a, b]) for a in f for b in g).items())))] += 1
    check(f'[{tag}] 3 the 30 closed fours are three rounds of ten under the tick (30 = 5 x 2 x 3): a round visits each place twice, five ticks on is another four at the same place',
          sorted(len(o) for o in rounds) == [10, 10, 10] and all(sorted(collections.Counter(p).values()) == [2] * 5 for p in pl_seq) and all(all(p[i] == p[(i + 5) % 10] for i in range(10)) for p in pl_seq),
          {'place sequences': pl_seq, 'a four vs five ticks on (same place?, products)': {str(k): v for k, v in partner.items()}})
    # what distinguishes the three rounds
    out['rounds'] = {'roots_used_per_round': [sorted(collections.Counter(r for k in o for r in CF[k]).values()) for o in rounds],
                     'nucleon_rings_touched': [sorted({i for k in o for r in CF[k] for i, rg in enumerate(rings10) if r in rg}) for o in rounds]}
    st60 = sum(1 for r in f3 for h in H if G[r, h] == 1)
    check(f'[{tag}] 3 a day of nucleon states is 60 (30 of each kind) = 15 fours: root-place incidences 60, 30 a kind, 60 = 4 x 15',
          st60 == 60 and sum(1 for r in P for h in H if G[r, h] == 1) == 30 and 60 == 4 * 15)
    # --- electron, neutrino
    EL = [int(NEG[r]) for r in P]
    NU = [int(NEG[r]) for r in N]
    ELn = [r for r in range(240) if EO(r) == (-KP[0], -KP[1])]
    NUn = [r for r in range(240) if EO(r) == (-KN[0], -KN[1])]
    check(f'[{tag}] 3 electron roots = opposites of the proton roots, neutrino roots = opposites of the neutron roots: they are exactly the roots of E8 with the opposite bit sums (10 each, no colour condition needed)',
          sorted(EL) == sorted(ELn) and sorted(NU) == sorted(NUn) and len(ELn) == len(NUn) == 10)
    check(f'[{tag}] 3 p - n = c = nu - e for all ten slots (nu - e = p - n is an identity once nu = -n, e = -p; the content is that one root serves all ten slots)',
          all(tuple(R[next(a for a in v if kind[a] == 0)] - R[next(a for a in v if kind[a] == 1)]) == tuple(R[NU_] - R[EL_])
              for v in slots.values() for EL_, NU_ in [(int(NEG[next(a for a in v if kind[a] == 0)]), int(NEG[next(a for a in v if kind[a] == 1)]))]) and len(c_set) == 1)
    # --- summed root
    spv, snv = R[P].sum(0), R[N].sum(0)
    sh = R[H].sum(0)
    q = lambda a, b: int(a @ C @ b)
    cv = R[c]
    c_sign = 1 if (spv - snv == 10 * cv).all() else (-1 if (spv - snv == -10 * cv).all() else 0)
    check(f'[{tag}] 3 s_p + s_n = 2 sum h and s_p - s_n = 10 c (c = p - n; sign {c_sign})',
          (spv + snv == 2 * sh).all() and c_sign != 0, f'sign of c in s_p - s_n: {c_sign}')
    check(f'[{tag}] 3 |sum h|^2 = 30, c.sum h = 0, |c|^2 = 2, so |(A/10) sum h + ((Z-N)/2) c|^2 = (3/10) A^2 + (1/2)(N-Z)^2 for any weights Z/10 on the ten proton roots and N/10 on the ten neutron roots',
          q(sh, sh) == 30 and q(cv, sh) == 0 and q(cv, cv) == 2, (q(sh, sh), q(cv, sh), q(cv, cv)))
    exact = all(Fraction(1, 100) * (q(spv, spv) * Z * Z + q(snv, snv) * Nn * Nn + 2 * q(spv, snv) * Z * Nn) == Fraction(3, 10) * (Z + Nn) ** 2 + Fraction(1, 2) * (Nn - Z) ** 2
                for Z in range(0, 21) for Nn in range(0, 21))
    check(f'[{tag}] 3 the formula holds as an identity in (Z, N) for the evenly SMEARED filling', exact, (q(spv, spv), q(snv, snv), q(spv, snv)))
    # true sums for integer fillings: the formula is for the mean root, not the mean of |sum|^2
    dev = {}
    for Z, Nn in ((1, 1), (2, 2), (10, 10), (10, 0), (0, 10)):
        vals = []
        for ps in itertools.combinations(P, Z):
            for ns in itertools.combinations(N, Nn):
                v = R[list(ps) + list(ns)].sum(0) if (ps or ns) else np.zeros(8, dtype=np.int64)
                vals.append(q(v, v))
        mean = Fraction(sum(vals), len(vals))
        dev[f'Z={Z},N={Nn}'] = {'formula': float(Fraction(3, 10) * (Z + Nn) ** 2 + Fraction(1, 2) * (Nn - Z) ** 2), 'mean |sum|^2 over all choices of roots': float(mean), 'min': min(vals), 'max': max(vals)}
    out['formula_vs_integer_fillings'] = dev
    log(f'[{tag}] formula against actual sums of distinct roots:', dev)
    full = dev['Z=10,N=10']['min'] == dev['Z=10,N=10']['max'] == 120 and dev['Z=10,N=0']['min'] == 80
    check(f'[{tag}] 3 the formula is the exact |sum|^2 of an actual set of roots only for the full kinds (Z, N) = (10,10): 120, (10,0): 80; for few nucleons it is the length of the mean root, not the mean length', full)
    # --- pair products
    ppP = collections.Counter(int(G[a, b]) for a, b in itertools.combinations(P, 2))
    ppN = collections.Counter(int(G[a, b]) for a, b in itertools.combinations(N, 2))
    pn = collections.Counter(int(G[a, b]) for a in P for b in N)
    check(f'[{tag}] 3 two of a kind: product +1 for 30 of 45 pairs, 0 for 15 (both kinds); proton with neutron: -1 for 30 of 100, +1 for 10, 0 for 60',
          ppP == {1: 30, 0: 15} and ppN == {1: 30, 0: 15} and pn == {-1: 30, 1: 10, 0: 60}, (dict(ppP), dict(ppN), dict(pn)))
    twin = collections.Counter(int(G[a, b]) for s, (a, b) in slots.items())
    check(f'[{tag}] 3 the +1 proton-neutron pairs are the ten twins', twin == {1: 10} and sum(1 for a in P for b in N if G[a, b] == 1 and empty[a] == empty[b]) == 10)
    # --- alpha in the frames
    spread, pat, who = collections.Counter(), collections.Counter(), collections.Counter()
    ten, five = 0, 0
    runat10 = set()
    for f in CF:
        cur, run = list(f), [0, 0, 0, 0]
        for t in range(1, 31):
            cur = [int(W[r]) for r in cur]
            stp = [int(BIT[r]) for r in cur]
            hh = idx(R[cur].sum(0) // 2)
            assert (R[cur].sum(0) % 2 == 0).all() and sum(stp) == 2 * int(BIT[hh])
            run = [a + b for a, b in zip(run, stp)]
            spread[max(run) - min(run)] += 1
            pat[(int(BIT[hh]), tuple(sorted(stp)))] += 1
            if BIT[hh]:
                who[tuple(sorted('p' if kind[cur[i]] == 0 else 'n' for i in range(4) if stp[i]))] += 1
            if t == 10:
                runat10.add(tuple(run))
                ten += sorted(cur) == sorted(f)
            if t == 5:
                five += sorted(cur) == sorted(f)
    check(f'[{tag}] 3 an alpha in the frames: nucleons lie in the same frame on 162 of 900 ticks, one apart 378, two apart 360',
          dict(spread) == {0: 162, 1: 378, 2: 360}, dict(spread))
    step_ticks = {k: v for k, v in pat.items() if k[0] != 0}
    other_ticks = {k: v for k, v in pat.items() if k[0] == 0}
    check(f'[{tag}] 3 on the tick its place steps (180 of 900 ticks), exactly two nucleons step one frame in the place\'s direction and the other two do not move; always both neutrons on that tick',
          len(step_ticks) == 1 and list(step_ticks)[0][1] == tuple(sorted((-sg, -sg, 0, 0))) and dict(who) == {('n', 'n'): 180}, ({str(k): v for k, v in step_ticks.items()}, dict(who)))
    check(f'[{tag}] 3 NUANCE: on the other 720 ticks the place does not step but two nucleons do, one up and one down (steps -1, 0, 0, +1 as a set), so the four\'s frames are not all still',
          len(other_ticks) == 1 and list(other_ticks)[0][1] == (-1, 0, 0, 1) and sum(other_ticks.values()) == 720, {str(k): v for k, v in other_ticks.items()})
    check(f'[{tag}] 3 after ten ticks a four is itself (one frame down each), after five it is not', ten == 30 and five == 0 and runat10 == {(-sg,) * 4}, runat10)
    RES.setdefault('batteries', {})[tag] = out


# -------------------------------------------------------------------------------------------------------- C. capacity
def usage_vec(f, roots_index):
    v = [0] * 20
    for r in f:
        v[roots_index[r]] += 1
    return tuple(v)


def capacity(H, P, N, CF, cplace, tag):
    log(f'[{tag}] capacity')
    out = {}
    roots20 = sorted(P + N)
    ri = {r: i for i, r in enumerate(roots20)}
    U = [usage_vec(f, ri) for f in CF]
    byplace = [[k for k in range(30) if cplace[k] == i] for i in range(5)]

    # (a) the counting bound and whether it is attained: every root used exactly cap times
    def exact_cover(cap, distinct):
        memo = set()
        sol = []

        def dfs(rem, used):
            if sum(rem) == 0:
                return True
            if rem in memo:
                return False
            r0 = next(i for i in range(20) if rem[i] > 0)
            for k in range(30):
                if U[k][r0] and all(rem[i] >= U[k][i] for i in range(20)) and not (distinct and k in used):
                    nrem = tuple(rem[i] - U[k][i] for i in range(20))
                    sol.append(k)
                    if dfs(nrem, used | {k}):
                        return True
                    sol.pop()
            if not distinct:
                memo.add(rem)
            return False
        ok = dfs(tuple([cap] * 20), frozenset())
        return ok, list(sol)
    ex = {}
    for cap in (1, 2, 3):
        okm, solm = exact_cover(cap, False)
        okd, sold = exact_cover(cap, True)
        ex[cap] = {'bound': 5 * cap, 'attained_with_repeats': okm, 'attained_with_distinct_fours': okd,
                   'places_of_a_solution': collections.Counter(cplace[k] for k in (sold if okd else solm))}
    out['counting'] = {str(k): {kk: (dict(vv) if isinstance(vv, collections.Counter) else vv) for kk, vv in v.items()} for k, v in ex.items()}
    check(f'[{tag}] 3 slots: at most 2 a root gives 10 closed fours (two a place), at most 3 gives 15 (three a place); 20 x cap / 4',
          ex[2]['attained_with_distinct_fours'] and ex[3]['attained_with_distinct_fours'] and
          all(v == 2 for v in ex[2]['places_of_a_solution'].values()) and all(v == 3 for v in ex[3]['places_of_a_solution'].values()), out['counting'])

    # (b) which place-count vectors are feasible at a cap (fours at place i drawn from the six at that place, a root at most cap times)
    fcache = {}
    optcache = {}

    from scipy.optimize import milp, LinearConstraint, Bounds
    Um = np.array(U, dtype=float).T                                   # 20 x 30 root usage
    Pm = np.array([[1.0 if cplace[k] == i else 0.0 for k in range(30)] for i in range(5)])

    def feasible(cv_, cap, distinct):
        """integer programme (scipy milp): x_k copies of closed four k, c_i fours at place i, each root used at most cap times"""
        key = (cv_, cap, distinct)
        if key not in fcache:
            r = milp(np.zeros(30), constraints=[LinearConstraint(Um, 0, cap), LinearConstraint(Pm, list(cv_), list(cv_))],
                     integrality=np.ones(30), bounds=Bounds(0, 1 if distinct else cap), options={'time_limit': 15.0})
            if r.status not in (0, 2):
                UNDECIDED.append(key)
            fcache[key] = bool(r.success)
        return fcache[key]

    def mincap(cv_, distinct=False):
        for cap in range(1, 5):
            if feasible(tuple(cv_), cap, distinct):
                return cap
        return None
    v3 = {}
    for tot in (10, 14, 15):
        v3[tot] = sorted(v for v in itertools.product(range(0, 5), repeat=5) if sum(v) == tot and feasible(v, 3, False))
    out['cap3_feasible_count_vectors'] = {str(t): [list(v) for v in vs] for t, vs in v3.items()}
    out['cap3_feasible_sorted_patterns'] = {str(t): sorted({tuple(sorted(v, reverse=True)) for v in vs}, reverse=True) for t, vs in v3.items()}
    out['cap2_feasible_sorted_patterns_10'] = sorted({tuple(sorted(v, reverse=True)) for v in itertools.product(range(0, 5), repeat=5) if sum(v) == 10 and feasible(v, 2, False)}, reverse=True)
    log(f'[{tag}] count vectors a place can take at cap 3 (sorted patterns):', out['cap3_feasible_sorted_patterns'], '| cap 2, ten fours:', out['cap2_feasible_sorted_patterns_10'])

    # (c) piles on the raster
    AX = [(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1)]
    DG = [p for p in itertools.product((-1, 0, 1), repeat=3) if sum(map(abs, p)) == 2]

    def nbrs(p):
        return [(p[0] + d[0], p[1] + d[1], p[2] + d[2]) for d in DG]

    def counts(S):
        S = set(S)
        Pp = sum(1 for p in S for q in nbrs(p) if q in S) // 2
        Tr = sum(1 for p in S for a, b in itertools.combinations([q for q in nbrs(p) if q in S], 2) if b in set(nbrs(a))) // 3
        return Pp, Tr

    def beam(umax, width=60):
        start = frozenset([(0, 0, 0)])
        bm, outp = [start], {1: start}
        for u in range(2, umax + 1):
            cand = {}
            for pile in bm:
                for p in pile:
                    for q in nbrs(p):
                        if q not in pile:
                            new = pile | {q}
                            m = tuple(min(x[i] for x in new) for i in range(3))
                            m = tuple(v - v % 2 for v in m)
                            k = frozenset((x[0] - m[0], x[1] - m[1], x[2] - m[2]) for x in new)
                            if k not in cand:
                                Pp, Tr = counts(k)
                                cand[k] = (-Pp, -Tr)
            ranked = sorted(cand.items(), key=lambda kv: kv[1])[:width]
            bm = [k for k, _ in ranked]
            outp[u] = bm[0]
        return outp

    def colour_exists(S, sizes):
        """is there a proper colouring of the pile's neighbour graph with exactly these colour-class sizes (exact backtracking)"""
        S = sorted(S)
        ix = set(S)
        cur = max(S, key=lambda p: sum(1 for q in nbrs(p) if q in ix))
        order, seen_, queue = [], {cur}, [cur]
        while queue:
            x = queue.pop(0)
            order.append(x)
            for q in sorted(nbrs(x), key=lambda q: -sum(1 for r in nbrs(q) if r in ix)):
                if q in ix and q not in seen_:
                    seen_.add(q)
                    queue.append(q)
        order += [p for p in S if p not in seen_]
        left = list(sizes)
        col = {}

        def go(i):
            if i == len(order):
                return True
            p = order[i]
            bad = {col[q] for q in nbrs(p) if q in col}
            fresh = set()
            for c in range(5):
                if left[c] == sizes[c]:
                    if sizes[c] in fresh:
                        continue
                    fresh.add(sizes[c])
                if c not in bad and left[c] > 0:
                    col[p] = c
                    left[c] -= 1
                    if go(i + 1):
                        return True
                    left[c] += 1
                    del col[p]
            return False
        return go(0)

    def partitions(u, parts=5, mx=6):
        def rec(u, k, hi):
            if k == 0:
                if u == 0:
                    yield ()
                return
            for x in range(min(u, hi), -1, -1):
                for rest in rec(u - x, k - 1, x):
                    yield (x,) + rest
        return list(rec(u, parts, mx))

    def pile_row(S):
        u = len(S)
        lb = -(-4 * u // 20)                                          # counting bound: 4u root uses over 20 roots
        pts = partitions(u, 5, 6)
        colourable = [pt for pt in sorted(pts, key=lambda p: (p[0], -p[-1])) if colour_exists(S, pt)]
        best = None
        for pt in colourable:
            for perm in set(itertools.permutations(pt)):
                for cap in range(lb, (best[0] if best else 5)):
                    if feasible(perm, cap, False):
                        best = (cap, pt, perm)
                        break
                if best and best[0] == lb:
                    break
            if best and best[0] == lb:
                break
        return colourable, (None if best is None else (best[0], best[2]))

    bm = beam(16)
    rows = {}
    for u in range(2, 17):
        S = bm[u]
        Pp, Tr = counts(S)
        inner = sum(1 for p in S if all(q in S for q in nbrs(p)))
        pats, best = pile_row(S)
        rows[u] = {'pairs': Pp, 'triangles': Tr, 'inside_fours': inner, 'colourable_patterns': len(pats),
                   'most_even_pattern': pats[0] if pats else None, 'least_cap': best[0] if best else None,
                   'count_vector_for_least_cap': best[1] if best else None}
        log(f'[{tag}] beam pile of {u} fours: pairs {Pp} triangles {Tr} inside {inner}; most even colouring {rows[u]["most_even_pattern"]}; least cap {rows[u]["least_cap"]} with {rows[u]["count_vector_for_least_cap"]}')
    out['beam_piles'] = {str(u): {k: (list(v) if isinstance(v, tuple) else v) for k, v in r.items()} for u, r in rows.items()}
    # exact: every connected pile of 13 + k sites that contains an inside four
    centre = (0, 0, 0)
    cluster = {centre} | set(nbrs(centre))
    for extra in (0, 1, 2):
        piles = {frozenset(cluster)}
        for _ in range(extra):
            nxt = set()
            for pl in piles:
                for p in pl:
                    for q in nbrs(p):
                        if q not in pl:
                            nxt.add(pl | {q})
            piles = nxt
        u = 13 + extra
        pats3 = out['cap3_feasible_sorted_patterns'].get(str(u), []) if u in (14, 15) else None
        if pats3 is None:
            pats3 = sorted({tuple(sorted(v, reverse=True)) for v in itertools.product(range(0, 5), repeat=5) if sum(v) == u and feasible(v, 3, False)}, reverse=True)
        fits = 0
        stat = {'all': collections.Counter(), 'fit': collections.Counter()}
        for pl in piles:
            pt_ = counts(pl)
            stat['all'][pt_] += 1
            if any(colour_exists(pl, pt) for pt in pats3):
                fits += 1
                stat['fit'][pt_] += 1
        out[f'inside_plus_{extra}'] = {'sites': u, 'connected piles tested (all, not up to symmetry)': len(piles), 'cap-3 feasible patterns': [list(x) for x in pats3], 'piles with a proper 5-colouring of a cap-3 feasible pattern': fits, 'most (pairs, triangles) among all': max(stat['all']), 'most (pairs, triangles) among the fitting': max(stat['fit']) if stat['fit'] else None, 'beam pile (pairs, triangles)': counts(bm[u]) if u in bm else None}
        log(f'[{tag}] every connected pile of {u} fours containing an inside four: {len(piles)} piles; {fits} have a proper 5-colouring whose class sizes fit three a slot (patterns {pats3})')
    return {'capacity': out}


# ------------------------------------------------------------------------------------------------------------- run
for kset in kept:
    H0 = sorted(kset)
    day = int(sum(hops(H0[0])))
    battery(H0, '+' if day == -6 else '-')

# the two sets are mirror images: the same numbers on both
bs = RES['batteries']
mirror_keys = ['survey', 'closed_fours_closure', 'richest_helium4', 'labellings']
strip = lambda k: k[4:]
same_flags = all(RES['statements']['[+]' + k[3:]]['reproduced'] == RES['statements'][k]['reproduced'] for k in RES['statements'] if k.startswith('[-]'))
check('B1 the two five-sets give identical counts and the same statements reproduce on both (negation commutes with the tick and flips every bit; the frames change sign)',
      all(bs['+'][k] == bs['-'][k] for k in mirror_keys) and same_flags)
RES['discrepancies'] = sorted(set(DISCREPANCIES))
RES['failures'] = FAILS
RES['milp_undecided_after_15s'] = [str(k) for k in UNDECIDED]
log('milp calls undecided (time limit):', len(UNDECIDED))
RES['seconds'] = round(time.time() - T0, 1)
json.dump(RES, open(os.path.join(HERE, 'results.json'), 'w'), indent=1, default=lambda v: int(v) if isinstance(v, np.integer) else str(v))
log('statements:', len(RES['statements']), 'failed:', FAILS)
