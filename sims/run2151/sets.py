"""run2151, threes, fours, collisions, order independence, is a tick a bijection (tasks 3, 4, 5, 7).  Exact integers.
A configuration is a list of chronons (x, a): x in Z^4 (the four link coordinates), a in the E8 root lattice.
One tick on link j = (t mod 4):   a1 = c a for every chronon; then on every pixel holding two or more, from the OLD values:
  two on a pixel: the pair rule: r = a1 + b1 if n(a1 + b1) = 2, else a1 - b1 if n(a1 - b1) = 2 (for roots: products -1, +1),
        p = k S_j(x) - <a1, e r>,  a <- a1 + p e r,  x_j <- x_j + p         (k = 0: D; k = 1: F)
  three or more on a pixel, variants:
    V0 nobody meets;   V1 all are reflected in the sum of all, if the sum is a root;
    V2 every chronon adds the terms of all its pairs (hops add);   V3 pair after pair in a given order, roots updated, hops added;
    V4 a pair meets if each is the other's only partner on the pixel.
  plus1 = 'one': one r = (first) - (second) for both (depends on the order of the two);  'own': each uses own - other.
"""
from common import *
from collections import Counter, defaultdict
from itertools import combinations, permutations
import random
RES = {}
C8L = [[int(v) for v in row] for row in C8]
CML = [[int(v) for v in row] for row in CM]
_c, _d = {}, {}


def cact(a):
    r = _c.get(a)
    if r is None:
        r = _c[a] = tuple(sum(CML[i][k] * a[k] for k in range(8)) for i in range(8))
    return r


def dual(a):
    r = _d.get(a)
    if r is None:
        r = _d[a] = tuple(sum(C8L[i][k] * a[k] for k in range(8)) for i in range(8))
    return r


def ip(a, b):
    d = dual(b)
    return a[0]*d[0] + a[1]*d[1] + a[2]*d[2] + a[3]*d[3] + a[4]*d[4] + a[5]*d[5] + a[6]*d[6] + a[7]*d[7]


def add(a, b, m=1):
    return tuple(u + m * v for u, v in zip(a, b))


def pair_root(a, b):
    """the root a and b make, seen from a (a + b, or a - b), or None"""
    nab = ip(a, b); s = ip(a, a) + ip(b, b)
    if s + 2 * nab == 2: return add(a, b)
    if s - 2 * nab == 2: return add(a, b, -1)
    return None


def tick_cfg(cfg, t, V='V0', k=0, e=1, plus1='one', order=None):
    j = t % 4
    cfg = [(x, cact(a)) for x, a in cfg]
    groups = defaultdict(list)
    for i, (x, a) in enumerate(cfg):
        groups[x].append(i)
    new = list(cfg); met = 0
    for x, g in groups.items():
        if len(g) < 2: continue
        S = k * (sum(x) - x[j])
        da = {i: (0,) * 8 for i in g}; hp = {i: 0 for i in g}

        def meet_pair(i, l, ai, al):
            """returns new roots and hops of i and l for the pair rule on roots ai, al; None if no root is made"""
            r = pair_root(ai, al)
            if r is None: return None
            minus = ip(ai, al) * 2 + ip(ai, ai) + ip(al, al) != 2          # r = ai - al
            ri = add((0,) * 8, r, e)
            rl = add((0,) * 8, r, -e) if (minus and plus1 == 'own') else ri
            pi = S - ip(ai, ri); pl = S - ip(al, rl)
            return add(ai, ri, pi), add(al, rl, pl), pi, pl

        pairs = []
        if len(g) == 2:
            pairs = [(g[0], g[1])]
        elif V == 'V4':
            part = {i: [l for l in g if l != i and pair_root(cfg[i][1], cfg[l][1]) is not None] for i in g}
            pairs = [(i, l) for i, l in combinations(g, 2) if part[i] == [l] and part[l] == [i]]
        elif V in ('V2', 'V3'):
            pairs = list(combinations(g, 2))
            if order is not None: pairs = [pairs[o] for o in order if o < len(pairs)]
        if V == 'V1' and len(g) > 2:
            Rs = (0,) * 8
            for i in g: Rs = add(Rs, cfg[i][1])
            if ip(Rs, Rs) == 2:
                Re = add((0,) * 8, Rs, e)
                for i in g:
                    p = S - ip(cfg[i][1], Re)
                    xn = list(x); xn[j] += p
                    new[i] = (tuple(xn), add(cfg[i][1], Re, p)); met += 1
            continue
        if V == 'V3' and len(g) > 2:
            cur = {i: cfg[i][1] for i in g}; any_ = False
            for i, l in pairs:
                m = meet_pair(i, l, cur[i], cur[l])
                if m is None: continue
                cur[i], cur[l] = m[0], m[1]; hp[i] += m[2]; hp[l] += m[3]; any_ = True
            if any_:
                met += 1
                for i in g:
                    xn = list(x); xn[j] += hp[i]; new[i] = (tuple(xn), cur[i])
            continue
        any_ = False
        for i, l in pairs:                      # all from the old values; terms add (one pair: the pair rule itself)
            m = meet_pair(i, l, cfg[i][1], cfg[l][1])
            if m is None: continue
            da[i] = add(da[i], add(m[0], cfg[i][1], -1)); da[l] = add(da[l], add(m[1], cfg[l][1], -1))
            hp[i] += m[2]; hp[l] += m[3]; any_ = True
        if any_:
            met += 1
            for i in g:
                xn = list(x); xn[j] += hp[i]; new[i] = (tuple(xn), add(cfg[i][1], da[i]))
    return new, met


def run_cfg(cfg, t0, nt, **kw):
    """runs until a tick without a meeting (then nothing ever moves: lemma) or nt ticks; returns cfg, ticks with meetings, alive"""
    nm = 0
    for t in range(nt):
        cfg, met = tick_cfg(cfg, t0 + t, **kw)
        if met == 0:
            return cfg, nm, False
        nm += 1
    return cfg, nm, True


def shape(cfg, alive):
    """what a configuration looks like: sizes of the groups on pixels, how many E8 parts are roots, still meeting?"""
    g = Counter(x for x, a in cfg)
    return (tuple(sorted(g.values(), reverse=True)), sum(1 for x, a in cfg if ip(a, a) == 2), 'meeting' if alive else 'stopped')


ROOTS = [tuple(int(v) for v in r) for r in R]
Z4 = (0, 0, 0, 0)
VARS = ['V0', 'V1', 'V2', 'V3', 'V4']
MODES = [('D', 0, 1), ('D', 0, -1), ('F', 1, 1), ('F', 1, -1)]

# ---------------- threes on one pixel, all products -1 (2,240) -------------------------------------------------------
threes = [(a, b, d) for a, b in combinations(range(240), 2) if PR[a, b] == -1 for d in range(b + 1, 240) if PR[a, d] == -1 and PR[b, d] == -1]
assert len(threes) == 2240 and all((R[a] + R[b] + R[d] == 0).all() for a, b, d in threes)
out = {}
for name, k, e in MODES:
    for V in VARS:
        orders = list(permutations(range(3))) if V == 'V3' else [None]
        tab = Counter(); order_dep = 0; held = 0
        for (a, b, d) in threes:
            for ph in range(4):
                res = set()
                for od in orders:
                    cfg, nm, alive = run_cfg([(Z4, ROOTS[a]), (Z4, ROOTS[b]), (Z4, ROOTS[d])], ph, 120, V=V, k=k, e=e, order=od)
                    sh = shape(cfg, alive) + (nm,)
                    res.add((sh, tuple(sorted(cfg))))
                    tab[sh] += 1
                    held += alive and sh[0] == (3,)
                order_dep += len(res) > 1
        out[f"{name},e={e:+d},{V}"] = dict(outcomes__groups_roots_state_ticks_with_meetings={str(k_): v for k_, v in tab.most_common()},
                                           starts_where_the_order_of_pairs_matters=order_dep, three_on_one_pixel_still_meeting_at_120=held)
        log(f"threes(-1) {name} e={e:+d} {V}: {tab.most_common(4)} order-dep {order_dep}")
RES['threes_all_minus1'] = out
# the first tick of V3 on the roots: which reflection is it?
a, b, d = threes[0]
A, B, D = (cact(ROOTS[i]) for i in (a, b, d))
v3 = {}
for od in permutations(range(3)):
    cfg, met = tick_cfg([(Z4, ROOTS[a]), (Z4, ROOTS[b]), (Z4, ROOTS[d])], 0, V='V3', order=od)
    v3[str(od)] = dict(new_roots_in_terms_of_c_images=[('a', 'b', 'd', '-a', '-b', '-d')[[A, B, D, add((0,)*8, A, -1), add((0,)*8, B, -1), add((0,)*8, D, -1)].index(x[1])] for x in cfg],
                       hops=[x[0][0] for x in cfg])
RES['threes_all_minus1']['V3_first_tick_example (pairs ab, ad, bd in the order given)'] = v3
log(f"V3 one tick: {v3}")

# ---------------- random threes and fours on one pixel ---------------------------------------------------------------
rnd = random.Random(2151)
for K, n in ((3, 1500), (4, 1000)):
    sets_ = [tuple(rnd.sample(range(240), K)) for _ in range(n)]
    out = {}
    for name, k, e in (('D', 0, 1), ('F', 1, 1)):
        for V in VARS:
            tab = Counter(); held = Counter(); byprod = defaultdict(Counter); ex = None
            for s in sets_:
                ph = rnd.randrange(4)
                cfg, nm, alive = run_cfg([(Z4, ROOTS[i]) for i in s], ph, 120, V=V, k=k, e=e)
                sh = shape(cfg, alive)
                tab[sh] += 1
                pk = tuple(sorted(int(PR[i, l]) for i, l in combinations(s, 2)))
                byprod[pk][sh] += 1
                if alive and sh[0][0] >= 3:
                    held[pk] += 1
                    if ex is None: ex = dict(roots=[list(ROOTS[i]) for i in s], phase=ph, products=pk)
            out[f"{name},{V}"] = dict(outcomes__groups_roots_state={str(k_): v for k_, v in tab.most_common()},
                                      three_or_more_on_one_pixel_still_meeting_at_120={str(k_): v for k_, v in held.items()}, example_held=ex,
                                      by_products={str(pk): {str(k_): v for k_, v in c.most_common(4)} for pk, c in sorted(byprod.items(), key=lambda z: -sum(z[1].values()))[:12]})
            log(f"random {K}s {name} {V}: {tab.most_common(5)} held>=3: {sum(held.values())}")
    RES[f'random_{K}s_one_pixel'] = out

# ---------------- a travelling pair meets a resting chronon (D, e = +1: the pair hops -1 on each link in turn) --------
pairs_m1 = [(a, b) for a in range(240) for b in range(240) if PR[a, b] == -1]
pick = rnd.sample(pairs_m1, 40)
out = {}
for V in VARS:
    tab = defaultdict(Counter); exs = {}
    for a, b in pick:
        for d in range(240):
            # the pair starts at 0 at phase 0 and is at (-1, 0, 0, 0) after tick 1; the resting one waits there
            cfg0 = [(Z4, ROOTS[a]), (Z4, ROOTS[b]), ((-1, 0, 0, 0), ROOTS[d])]
            cfg, nm, alive = run_cfg(cfg0, 0, 40, V=V, k=0, e=1)
            # products at the meeting (tick 2, after c): roots then are -c^2 b, -c^2 a, c^2 d
            a2, b2, d2 = add((0,)*8, cact(cact(ROOTS[b])), -1), add((0,)*8, cact(cact(ROOTS[a])), -1), cact(cact(ROOTS[d]))
            key = tuple(sorted((ip(a2, d2), ip(b2, d2))))
            g = defaultdict(list)
            for lab, (x, r) in zip('abd', cfg): g[x].append(lab)
            who = tuple(sorted(''.join(sorted(v)).replace('a', 'p').replace('b', 'p') for v in g.values()))   # p = a member of the pair, d = the resting one
            sh = (who, sum(1 for x, r in cfg if ip(r, r) == 2), 'meeting' if alive else 'stopped')
            tab[key][sh] += 1
            exs.setdefault((key, sh), dict(a=list(ROOTS[a]), b=list(ROOTS[b]), d=list(ROOTS[d]), final=[(list(x), list(r)) for x, r in cfg]))
    out[V] = {str(k_): {str(s): v for s, v in c.most_common()} for k_, c in sorted(tab.items())}
    log(f"pair meets resting, {V}: " + '; '.join(f"{k_}: {c.most_common(3)}" for k_, c in sorted(tab.items())))
RES['pair_meets_resting_D'] = dict(note="key = sorted (<a,d>, <b,d>) at the meeting; outcome = (who shares a pixel at the end: p a member of the pair, d the resting one; roots among 3; still meeting at tick 40). 40 pairs x 240 resting roots",
                                   table=out)

# ---------------- pair against pair -----------------------------------------------------------------------------------
out = {}
offs = [(1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1), (1, -1, 0, 0), (1, 0, -1, 0), (2, 0, 0, 0), (1, 1, 1, 1)]
for name, k, e in MODES:
    tab = Counter()
    for _ in range(150):
        (a, b), (c_, d) = rnd.sample(pairs_m1, 2)
        for off in offs:
            ph = rnd.randrange(4)
            cfg0 = [(Z4, ROOTS[a]), (Z4, ROOTS[b]), (off, ROOTS[c_]), (off, ROOTS[d])]
            cfg, nm, alive = run_cfg(cfg0, ph, 120, V='V0', k=k, e=e)
            rel = tuple(u - v for u, v in zip(cfg[2][0], cfg[0][0]))
            tab[(shape(cfg, alive), 'offset kept' if rel == off else 'offset changed', nm)] += 1
    out[f"{name},e={e:+d}"] = {str(k_): v for k_, v in tab.most_common(8)}
    log(f"pair beside pair {name} e={e:+d}: {tab.most_common(4)}")
RES['two_pairs_on_neighbouring_pixels'] = dict(note='150 x 8 offsets, 120 ticks; in D both pairs hop in step', table=out)
# two bound pairs on ONE pixel (four on a pixel)
out = {}
for V in VARS:
    tab = defaultdict(Counter)
    for _ in range(400):
        (a, b), (c_, d) = rnd.sample(pairs_m1, 2)
        cfg, nm, alive = run_cfg([(Z4, ROOTS[i]) for i in (a, b, c_, d)], rnd.randrange(4), 120, V=V, k=0, e=1)
        cross = tuple(sorted(int(PR[i, l]) for i in (a, b) for l in (c_, d)))
        tab['all'][shape(cfg, alive)] += 1
        if cross == (0, 0, 0, 0): tab['the two pairs orthogonal'][shape(cfg, alive)] += 1
    out[V] = {k_: {str(s): v for s, v in c.most_common(6)} for k_, c in tab.items()}
    log(f"two pairs on one pixel D {V}: {dict(tab['all'].most_common(4))} | orthogonal: {dict(tab['the two pairs orthogonal'])}")
RES['two_pairs_on_one_pixel_D'] = out

# ---------------- order independence -----------------------------------------------------------------------------------
out = {}
for name, k, e in (('D', 0, 1), ('F', 1, 1)):
    for V in VARS:
        for plus1 in ('one', 'own'):
            fails = 0; fails_no_plus = 0; n_no_plus = 0
            for trial in range(300):
                pix = [tuple(rnd.randrange(-1, 2) for _ in range(4)) for _ in range(2)]
                cfg0 = [(rnd.choice(pix), ROOTS[rnd.randrange(240)]) for _ in range(5)]
                # does a product +1 pair or a pixel of three or more occur in the first tick? (to say where failures come from)
                ref = None; bad = False
                for rep in range(4):
                    c2 = cfg0[:]; rnd.shuffle(c2)
                    cf = c2
                    for t in range(6):
                        cf, _ = tick_cfg(cf, t, V=V, k=k, e=e, plus1=plus1)
                    key = tuple(sorted(cf))
                    if ref is None: ref = key
                    elif key != ref: bad = True
                fails += bad
            out[f"{name},{V},plus1={plus1}"] = dict(trials=300, results_that_depend_on_the_order_of_the_chronons=fails)
            log(f"order independence {name} {V} plus1={plus1}: {fails} of 300 depend on the order")
RES['order_independence'] = dict(note='5 chronons on 2 pixels, 6 ticks, the list of chronons shuffled 4 times; pixels are computed from the old values so their order cannot matter by construction', table=out)

# ---------------- is one tick a bijection? two chronons, link 1, D, e = +1 ---------------------------------------------
out = {}
for plus1 in ('one', 'own'):
    img = Counter(); dom = set()
    for a in range(240):
        for b in range(240):
            for off in (-2, -1, 0, 1, 2):
                if off == 0 and b < a: continue                    # unordered when on one pixel ...
                st = tuple(sorted([((0, 0, 0, 0), ROOTS[a]), ((off, 0, 0, 0), ROOTS[b])]))
                if st in dom: continue
                dom.add(st)
                orders = [list(st), list(st)[::-1]] if (plus1 == 'one' and off == 0) else [list(st)]
                for o in orders:                                    # 'one': both signs of r for a +1 pair
                    cf, _ = tick_cfg(o, 0, k=0, e=1, plus1=plus1)
                    x0 = min(x for x, r in cf)
                    key = tuple(sorted((tuple(u - v for u, v in zip(x, x0)), r) for x, r in cf))
                    img[key] += 1
    # normalise the domain the same way
    domn = set()
    for st in dom:
        x0 = min(x for x, r in st)
        domn.add(tuple(sorted((tuple(u - v for u, v in zip(x, x0)), r) for x, r in st)))
    multi = Counter(img.values())
    nopast = [s for s in domn if s not in img]
    np_kinds = Counter((tuple(u - v for u, v in zip(s[1][0], s[0][0])), ip(s[0][1], s[1][1])) for s in nopast)
    two = [s for s, v in img.items() if v > 1]
    two_kinds = Counter((tuple(u - v for u, v in zip(s[1][0], s[0][0])), ip(s[0][1], s[1][1])) for s in two)
    out[plus1] = dict(states=len(domn), distinct_images=len(img), images_by_number_of_pasts=dict(multi), states_without_a_past=len(nopast),
                      without_a_past_by_offset_product={str(k_): v for k_, v in np_kinds.items()},
                      with_two_pasts_by_offset_product={str(k_): v for k_, v in two_kinds.items()})
    log(f"bijection? plus1={plus1}: states {len(domn)}, images {len(img)}, pasts {dict(multi)}, no past {dict(np_kinds)}, two pasts {dict(two_kinds)}")
RES['one_tick_as_a_map_two_chronons_link1_D'] = dict(note="two chronons 0, +-1, +-2 apart along link 1 (states up to translation, unordered); 'one': a +1 pair has two images (the two signs of r), both counted", table=out)
save('sets', RES)
log('sets done')
