"""run2152, sets (tasks 3, 5, 6, 7): threes, fours, light against a bound pair, a small plate, order of the chronons.
Exact integers; [exact] where every case is enumerated, [computed] for seeded samples (seed 2152)."""
from physics.engine import *
from collections import Counter
RES = {}
rng = np.random.default_rng(2152)
cnt = lambda v: {str(k): int(c) for k, c in zip(*np.unique(np.asarray(v), return_counts=True))}
MULT = rng.integers(1, 2 ** 62, 5, dtype=np.int64) | 1


def canon(ia, x, geom):
    """per system: sorted list of (root, n x_i - sum x) in the geometry: the state up to translation and order."""
    n = ia.shape[1]
    y = x if geom == 'link' else x @ LAY2
    rel = n * y - y.sum(1, keepdims=True)
    return np.concatenate([ia[:, :, None], rel], 2)


def fprint(c):
    with np.errstate(over='ignore'):
        h = (c * MULT[:c.shape[2]]).sum(2)
        h = (h ^ (h >> 29)) * np.int64(0x9E3779B97F4A7C15 - 2 ** 64)
        return h.sum(1)


def runN(ia, x, var, plus1='own', multi='V0', e=1, geom='link', L=None, nt=600, phase=0, every=None):
    S, n = ia.shape
    ia = ia.copy(); x = x.copy()
    c0 = canon(ia, x, geom); f0 = fprint(c0)
    nmeet = np.zeros((S, n), np.int64); streak = np.zeros((S, n), np.int64); ret = np.zeros(S, np.int64)
    formed = np.zeros(S, np.int64); broken = np.zeros(S, np.int64); prev = np.zeros((S, n), bool)
    life = Counter(); series = []; light_free_max = np.zeros(S, np.int64)
    for t in range(nt):
        ia, x, m = step(ia, x, t, var, plus1, multi, e, geom, L, phase)
        ended = prev & ~m
        if ended.any():
            life.update(np.minimum(streak[ended], 9999).tolist())
        formed += (m & ~prev).sum(1); broken += ended.sum(1)
        nmeet += m; streak = np.where(m, streak + 1, 0); prev = m
        if (t + 1) % 4 == 0 and L is None:
            cand = np.nonzero((ret == 0) & (fprint(canon(ia, x, geom)) == f0))[0]
            if len(cand):
                c1 = canon(ia[cand], x[cand], geom)
                for q, s in enumerate(cand):
                    if sorted(map(tuple, c1[q].tolist())) == sorted(map(tuple, c0[s].tolist())):
                        ret[s] = t + 1
        if every and (t + 1) % every == 0:
            fr = ~m
            series.append(dict(tick=t + 1, share_meeting=float(m.mean()), light_free=float(((np.abs(SIGMA[ia]) == 2) & fr).sum(1).mean()),
                               light_all=float((np.abs(SIGMA[ia]) == 2).sum(1).mean()),
                               class0_free=float(((SIGMA[ia] == 0) & fr).sum(1).mean()), class1_free=float(((np.abs(SIGMA[ia]) == 1) & fr).sum(1).mean()),
                               E_total=float(COUNTS[ia, 0].sum(1).mean()), formed=float(formed.mean()), broken=float(broken.mean()),
                               distinct_roots=float(np.mean([len(set(r)) for r in ia.tolist()]))))
    y = key(x, geom, L)
    dia = np.abs(y[:, :, None, :] - y[:, None, :, :]).sum(-1).max((1, 2)) if L is None else None
    return dict(ia=ia, x=x, nmeet=nmeet, streak=streak, ret=ret, formed=formed, broken=broken, life=life, series=series, dia=dia, m=m)


VARS = [('A', 'own', 'V0'), ('A', 'own', 'V4'), ('B', 'own', 'V0'), ('B', 'own', 'V4')]


def outcome(Sx, nt):
    b = (Sx['streak'] >= 60).sum(1)
    return dict(systems=int(len(b)), bound_chronons_at_the_end=cnt(b), returned_exactly=int((Sx['ret'] > 0).sum()), return_period=cnt(Sx['ret'][Sx['ret'] > 0]),
                with_a_meeting=int((Sx['nmeet'].sum(1) > 0).sum()), within_20_links_at_the_end=int((Sx['dia'] <= 20).sum()),
                returned_with_meetings=int(((Sx['ret'] > 0) & (Sx['nmeet'].sum(1) > 0)).sum()),
                pairs_formed_total=int(Sx['formed'].sum() // 2), pairs_broken_total=int(Sx['broken'].sum() // 2))


# ---- (a) all 2,240 threes with all products -1, one pixel ---------------------------------------------------------
threes = [(a, b, c) for a in range(240) for b in range(a + 1, 240) if PR[a, b] == -1 for c in range(b + 1, 240) if PR[a, c] == -1 and PR[b, c] == -1]
assert len(threes) == 2240
T3 = np.array(threes)
RES['threes_all_products_minus1'] = {}
for geom, phases in (('link', (0,)), ('plate', (0, 1))):
    for var, p1, mu in VARS:
        for ph in phases:
            Sx = runN(T3, np.zeros((2240, 3, 4), np.int64), var, p1, mu, geom=geom, phase=ph)
            o = outcome(Sx, 600)
            RES['threes_all_products_minus1'][f"{geom},{var},{p1},{mu},phase {ph}"] = o
            log(f"threes -1 {geom} {var} {mu} ph{ph}: bound {o['bound_chronons_at_the_end']} returned {o['returned_exactly']} (with meetings {o['returned_with_meetings']}) near {o['within_20_links_at_the_end']} formed {o['pairs_formed_total']} broken {o['pairs_broken_total']}")
save('sets', RES)

# ---- (b) random threes and fours on one pixel ---------------------------------------------------------------------
for n in (3, 4):
    R3 = np.array([rng.choice(240, n, replace=False) for _ in range(2000)])
    RES[f'random_{n}_on_one_pixel'] = {}
    for geom in ('link', 'plate'):
        for var, p1, mu in VARS:
            Sx = runN(R3, np.zeros((2000, n, 4), np.int64), var, p1, mu, geom=geom)
            o = outcome(Sx, 600)
            RES[f'random_{n}_on_one_pixel'][f"{geom},{var},{p1},{mu}"] = o
            log(f"random {n} {geom} {var} {mu}: bound {o['bound_chronons_at_the_end']} returned {o['returned_exactly']} (with meetings {o['returned_with_meetings']}) near {o['within_20_links_at_the_end']} formed {o['pairs_formed_total']} broken {o['pairs_broken_total']}")
save('sets', RES)

# ---- (c) light against a bound pair (variant B) -------------------------------------------------------------------
m1 = np.argwhere(PR == -1); m1 = m1[m1[:, 0] < m1[:, 1]]
assert len(m1) == 6720
sysL = np.array([(a, b, l) for a, b in m1 for l in PU])
RES['light_on_a_bound_pair_B'] = {}
for geom in ('link', 'plate'):
    for mu in ('V0', 'V4'):
        for p1 in ('own', 'one'):
            if p1 == 'one' and (mu == 'V4' or geom == 'plate'):
                continue
            Sx = runN(sysL, np.zeros((len(sysL), 3, 4), np.int64), 'B', p1, mu, geom=geom, nt=300)
            st = Sx['streak'] >= 60
            kk_ = key(Sx["x"], geom, None); same01 = (kk_[:, 0] == kk_[:, 1]).all(1)
            cat = np.full(len(sysL), 'other', dtype=object)
            never = Sx['nmeet'][:, 0] == 300
            cat[st[:, 0] & st[:, 1] & ~st[:, 2] & same01 & never] = 'pair never disturbed, light goes on'
            cat[st[:, 0] & st[:, 1] & ~st[:, 2] & same01 & ~never] = 'pair broken and together again, light goes on'
            cat[st[:, 2] & (st[:, 0] ^ st[:, 1])] = 'light bound to one of the two, the other free'
            cat[~st.any(1)] = 'all three free'
            cat[st.all(1)] = 'all three in bound states'
            free_light = ((np.abs(SIGMA[Sx['ia']]) == 2) & ~st).sum(1)
            byp = {}
            for kk, cc in zip([f"{min(p, q)},{max(p, q)}" for p, q in zip(PR[sysL[:, 0], sysL[:, 2]], PR[sysL[:, 1], sysL[:, 2]])], cat):
                byp.setdefault(kk, Counter())[cc] += 1
            o = dict(systems=int(len(sysL)), outcome=cnt(cat), free_light_at_the_end=cnt(free_light),
                     by_products_of_light_with_the_two={k: dict(v) for k, v in sorted(byp.items())},
                     pairs_formed_total=int(Sx['formed'].sum() // 2), pairs_broken_total=int(Sx['broken'].sum() // 2))
            RES['light_on_a_bound_pair_B'][f"{geom},{p1},{mu}"] = o
            log(f"light on pair {geom} {p1} {mu}: {o['outcome']} | free light at end {o['free_light_at_the_end']}")
# light against one chronon: same pixel and the eight neighbours along links
offs = [np.zeros(4, np.int64)] + [s * np.eye(4, dtype=np.int64)[i] for i in range(4) for s in (1, -1)]
sys1 = np.array([(l, b) for l in PU for b in range(240) for _ in offs]); x1 = np.zeros((len(sys1), 2, 4), np.int64)
x1[:, 1] = np.array([o for l in PU for b in range(240) for o in offs])
RES['light_on_one_chronon'] = {}
for var in ('A', 'B'):
    Sx = runN(sys1, x1, var, 'own', 'V0', nt=600)
    st = (Sx['streak'] >= 60).all(1)
    cat = np.where(st, 'captured', np.where(Sx['ret'] > 0, 'returned', np.where(Sx['nmeet'][:, 0] > 0, 'met and parted', 'never met, parted')))
    at_start = (x1[:, 1] == 0).all(1)
    byc = {}
    for kk, cc in zip([f"{'same pixel' if s else 'neighbour'}, class of the other {abs(c)}, product {p}" for s, c, p in zip(at_start, SIGMA[sys1[:, 1]], PR[sys1[:, 0], sys1[:, 1]])], cat):
        byc.setdefault(kk, Counter())[cc] += 1
    RES['light_on_one_chronon'][var] = {k: dict(v) for k, v in sorted(byc.items())}
    log(f"light on one chronon {var}: {cnt(cat)}")
save('sets', RES)

# ---- (d) a small plate: 36 random chronons, 2,000 ticks, 6 seeds --------------------------------------------------
RES['small_plate'] = {}
for geom, L in (('plate', 12), ('link', 4)):
    ia0 = rng.integers(0, 240, (6, 36)); x0 = np.zeros((6, 36, 4), np.int64)
    if geom == 'plate':
        x0[:, :, 0] = rng.integers(0, L, (6, 36)); x0[:, :, 2] = rng.integers(0, L, (6, 36))
    else:
        x0[:] = rng.integers(0, L, (6, 36, 4))
    for var, p1, mu in VARS + [('B', 'one', 'V0'), ('free', 'own', 'V0')]:
        Sx = runN(ia0, x0, var, p1, mu, geom=geom, L=L, nt=2000, every=100)
        lf = Sx['life']; tot = sum(lf.values())
        y = key(Sx['x'], geom, L)
        four = 0
        for s in range(6):
            c = Counter(map(tuple, y[s][Sx['m'][s]].tolist())); four += sum(1 for v in c.values() if v >= 4)
        o = dict(series=Sx['series'], bound_at_the_end_per_seed=(Sx['streak'] >= 60).sum(1).tolist(), meeting_at_the_last_tick_per_seed=Sx['m'].sum(1).tolist(),
                 pairs_formed_per_seed=(Sx['formed'] // 2).tolist(), pairs_broken_per_seed=(Sx['broken'] // 2).tolist(),
                 ended_meeting_runs=dict(count=int(tot // 2), length_1=int(lf.get(1, 0) // 2), length_2_to_59=int(sum(v for k, v in lf.items() if 2 <= k < 60) // 2),
                                         length_60_up=int(sum(v for k, v in lf.items() if k >= 60) // 2), longest=int(max(lf) if lf else 0)),
                 longest_running_streak_at_the_end=int(Sx['streak'].max()), pixels_with_four_meeting_at_the_end=int(four))
        RES['small_plate'][f"{geom} torus {L},{var},{p1},{mu}"] = o
        sh = [round(s['share_meeting'], 3) for s in Sx['series']][::4]
        log(f"plate {geom} L={L} {var} {p1} {mu}: share meeting {sh}; light free {[s['light_free'] for s in Sx['series']][::5]}; formed {o['pairs_formed_per_seed']} broken {o['pairs_broken_per_seed']}; runs {o['ended_meeting_runs']}; longest now {o['longest_running_streak_at_the_end']}")
save('sets', RES)

# ---- (e) the order of the chronons ---------------------------------------------------------------------------------
RES['order_of_the_chronons'] = {}
for var in ('A', 'Ap', 'B'):
    for p1 in ('own', 'one'):
        for mu in ('V0', 'V4'):
            ia0 = rng.integers(0, 240, (300, 6)); x0 = np.zeros((300, 6, 4), np.int64); x0[:, :, 0] = rng.integers(0, 2, (300, 6))
            perm = np.array([rng.permutation(6) for _ in range(300)])
            ia1 = np.take_along_axis(ia0, perm, 1); x1_ = np.take_along_axis(x0, perm[:, :, None], 1)
            a, xa = ia0, x0; b, xb = ia1, x1_
            for t in range(6):
                a, xa, _ = step(a, xa, t, var, p1, mu); b, xb, _ = step(b, xb, t, var, p1, mu)
            diff = 0
            for s in range(300):
                diff += sorted(zip(a[s].tolist(), map(tuple, xa[s].tolist()))) != sorted(zip(b[s].tolist(), map(tuple, xb[s].tolist())))
            RES['order_of_the_chronons'][f"{var},{p1},{mu}"] = dict(trials=300, differ=int(diff))
log(f"order: {RES['order_of_the_chronons']}")

# ---- (f) thirds and fifths -----------------------------------------------------------------------------------------
c10 = CPERM.copy(); w10 = WPERM.copy()
for _ in range(9):
    c10 = CPERM[c10]; w10 = WPERM[w10]
fam = dict(period3_pairs=[(a, b) for a in P3 for b in P3 if a != b], period5_pairs=[(a, b) for a in P5 for b in P5 if a != b],
           a_with_W10_a=[(a, int(w10[a])) for a in range(240) if w10[a] != a], a_with_c10_a=[(a, int(c10[a])) for a in range(240)],
           light_with_period3=[(l, a) for l in PU for a in P3], light_with_period5=[(l, a) for l in PU for a in P5])
RES['thirds_and_fifths'] = dict(W10_fixed_roots=int((w10 == np.arange(240)).sum()), c10_fixed_roots=int((c10 == np.arange(240)).sum()))
for nm, pl in fam.items():
    pl = np.array(pl); o = dict(pairs=int(len(pl)), products=cnt(PR[pl[:, 0], pl[:, 1]]), classes=cnt([f"{SIGMA[a]},{SIGMA[b]}" for a, b in pl]))
    for geom in ('link', 'plate'):
        for var in ('A', 'B'):
            Sx = runN(pl, np.zeros((len(pl), 2, 4), np.int64), var, 'own', 'V0', geom=geom, nt=600)
            bd = (Sx['streak'] >= 60).all(1); mt = Sx['nmeet'][:, 0] > 0
            o[f"{geom},{var}"] = dict(bound=int(bd.sum()), returned=int(((Sx['ret'] > 0) & ~bd).sum()), returned_with_meetings=int(((Sx['ret'] > 0) & ~bd & mt).sum()),
                                      periods=cnt(Sx['ret'][(Sx['ret'] > 0) & ~bd]), parted=int(((Sx['ret'] == 0) & ~bd).sum()), with_a_meeting=int(mt.sum()))
    RES['thirds_and_fifths'][nm] = o
    log(f"{nm}: products {o['products']} | " + ' | '.join(f"{k}: {v}" for k, v in o.items() if ',' in k))
# does a bound pair (B) keep to the six or the twenty?  it gets c, which does not keep W's sets
RES['thirds_and_fifths']['c_keeps_period3_set'] = bool(set(CPERM[P3].tolist()) == set(P3)); RES['thirds_and_fifths']['c_keeps_period5_set'] = bool(set(CPERM[P5].tolist()) == set(P5))
RES['thirds_and_fifths']['W_keeps_period3_set'] = bool(set(WPERM[P3].tolist()) == set(P3)); RES['thirds_and_fifths']['W_keeps_period5_set'] = bool(set(WPERM[P5].tolist()) == set(P5))
save('sets', RES)
log('sets done')
