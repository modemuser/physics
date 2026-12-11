"""F: bodies.  Step 1: D2 (after), no meeting rule.  Step 2 (carries run 2152's put-in): either/or meeting on this raster."""
from common import *
from math import gcd
res = {}
PATH = np.load(os.path.join(HERE, 'paths_D2after.npy'))          # 240 x 31 x 8, exact integers
D2 = PATH[:, 30]
n2 = lambda v: int(ip(v, v))
key = [tuple(v) for v in D2]
cls = collections.defaultdict(list)
for i in range(240): cls[key[i]].append(i)
# primitive vectors
prim = {}
for k in cls:
    g = 0
    for v in k: g = gcd(g, int(v))
    p = tuple(int(v) // g for v in k); prim[k] = (g, n2(p), p in INDEX)
res['D2_as_multiple'] = [dict(n=len(cls[k]), multiple=prim[k][0], primitive_norm=prim[k][1], primitive_is_root=prim[k][2], absf=abs(int(FDAY[cls[k][0]]))) for k in cls]
for d in res['D2_as_multiple']: log(d)
# pairs: together for ever iff equal D (positions after n days differ by n (D_a - D_b) + a bounded part)
eq = [(i, j) for i in range(240) for j in range(i + 1, 240) if key[i] == key[j]]
res['pairs_equal_D'] = len(eq); res['pairs_all'] = 240 * 239 // 2
def meets(i, j):
    return [t for t in range(1, 31) if (PATH[i, t] == PATH[j, t]).all()]
stat = collections.Counter(); maxd = collections.Counter(); first = collections.Counter()
for i, j in eq:
    m = meets(i, j)
    d = max(n2(PATH[i, t] - PATH[j, t]) for t in range(31))
    kind = 'opposite' if NEG[i] == j else 'same ring' if j in orbit(i) else 'opposite ring' if int(NEG[j]) in orbit(i) else 'other ring'
    stat[(kind, len(m))] += 1; maxd[(kind, d)] += 1; first[(kind, m[0])] += 1
res['equal_D_pairs_by_kind_and_number_of_ticks_together_in_a_day'] = cnt(stat.elements())
res['equal_D_pairs_by_kind_and_largest_square_distance'] = cnt(maxd.elements())
res['equal_D_pairs_first_tick_together'] = cnt(first.elements())
log('pairs with equal D:', len(eq), 'of', res['pairs_all'])
log('by kind, ticks together a day:', dict(stat))
log('largest squared distance:', dict(maxd))
# pairs with unequal D that still meet inside the first day
other = collections.Counter()
for i in range(240):
    for j in range(i + 1, 240):
        if key[i] != key[j]:
            m = meets(i, j); other[len(m)] += 1
res['unequal_D_pairs_ticks_together_first_day'] = cnt(other.elements()); log('unequal D, ticks together in day one:', dict(sorted(other.items())))
# special sets
cl0 = classes(0)
P3r = [i for i in cl0['mover'] if mover_kind(i, 0) == 'within the three']
P5r = [i for i in cl0['mover'] if mover_kind(i, 0) == 'within the five']
tri = [(a, b_, c) for a, b_, c in itertools.combinations(P3r, 3) if not (R[a] + R[b_] + R[c]).any()]
res['triangles_run2150'] = dict(n=len(tri), equal_D=[len({key[x] for x in t}) == 1 for t in tri],
                                largest_sq_distance=[max(n2(PATH[a, t] - PATH[b_, t]) for t in range(31) for a, b_ in itertools.combinations(tr, 2)) for tr in tri],
                                ticks_all_three_together=[[t for t in range(1, 31) if (PATH[tr[0], t] == PATH[tr[1], t]).all() and (PATH[tr[0], t] == PATH[tr[2], t]).all()] for tr in tri])
log('triangles', res['triangles_run2150'])
# closed threes of movers on the eight places of set 0
S = SETS[0]; c3 = []
for i, j, k in itertools.combinations(S, 3):
    for (p, q, r) in ((i, j, k), (i, k, j)):
        c3.append((idx(R[p] - R[q]), idx(R[q] - R[r]), idx(R[r] - R[p])))
res['closed_threes_of_movers'] = dict(n=len(c3), with_equal_D=sum(1 for t in c3 if len({key[x] for x in t}) == 1),
                                      by_where=cnt((sum(1 for x in (i, j, k) if x in FIVE), len({key[idx(R[i] - R[j])], key[idx(R[j] - R[k])], key[idx(R[k] - R[i])]})) for i, j, k in itertools.combinations(S, 3)))
log('closed threes of movers', res['closed_threes_of_movers'])
# units: closed fours (two proton, two neutron roots, product 0 two by two); run 2153: neutron roots = fill three places of the five (f = -3), proton roots = six-fillers with f = -3 (set 0)
NR = [i for i in cl0['fills three'] if FDAY[i] == -3]; PRo = [i for i in cl0['fills six'] if FDAY[i] == -3]
assert len(NR) == 10 and len(PRo) == 10
fours = [(p, q, m, n) for p, q in itertools.combinations(PRo, 2) for m, n in itertools.combinations(NR, 2)
         if all(PR[a, b_] == 0 for a, b_ in itertools.combinations((p, q, m, n), 2))]
res['closed_fours'] = dict(n=len(fours), sum_is_twice_a_place=sum(1 for f4 in fours if tuple((sum(R[x] for x in f4)) // 2) in INDEX and idx(sum(R[x] for x in f4) // 2) in FIVE),
                           distinct_D_in_a_four=cnt(len({key[x] for x in f4}) for f4 in fours),
                           D_classes_of_nucleon_roots=cnt((('p' if x in PRo else 'n'), key[x]) for x in PRo + NR),
                           largest_sq_distance_in_a_day=cnt(max(n2(PATH[a, t] - PATH[b_, t]) for t in range(31) for a, b_ in itertools.combinations(f4, 2)) for f4 in fours),
                           ticks_all_four_together=cnt(len([t for t in range(1, 31) if all((PATH[f4[0], t] == PATH[x, t]).all() for x in f4[1:])]) for f4 in fours))
log('closed fours', {k: v for k, v in res['closed_fours'].items() if k != 'D_classes_of_nucleon_roots'})
# D12 (pixels turned as well): together iff f a = f b
res['D12_together'] = 'x_a - x_b after n days = n (f(a) a - f(b) b): together iff b = +-a or f(a) = f(b) = 0: the 28 roots at rest (20 + 6 movers, +-u2) and opposite pairs'
# D4 (linear, invertible): together never (D4 a = D4 b iff a = b)
res['D4_together'] = 'D4 is invertible: no two different roots stay together'
save('F1', res)

# ---------------- step 2: either/or meeting (run 2152's put-in, moved to this raster; every choice a put-in) ----------------
# free:    a' = W a = s_theta c a,            x += <a', theta> a'          (D2 after: the hop along the own root)
# meeting (exactly the two on one pixel, product -1 or +1), INSTEAD of the free hop, mirror rho in place of theta:
#   product -1: rho = c a + c b:  a' = -c b, b' = -c a
#   product +1 ('own'): rho_a = c a - c b, rho_b = -rho_a:  a' = c b, b' = c a
#   hop 'own':    x += <a', rho> a'   (as the free hop, along the own new root)
#   hop 'mirror': x += <a', rho> rho  (along the mirror)
def step(a, b_, xa, xb, hop):
    together = (xa == xb).all(1)
    pr = np.einsum('ni,ij,nj->n', a, C8, b_)
    m1 = together & (pr == -1); p1 = together & (pr == 1); fr = ~(m1 | p1)
    ca = a @ CM.T; cb = b_ @ CM.T
    na = a @ WT.T; nb = b_ @ WT.T
    ga = na @ C8 @ TH; gb = nb @ C8 @ TH
    xa2 = xa + ga[:, None] * na; xb2 = xb + gb[:, None] * nb
    # product -1
    rho = ca + cb
    a_m = -cb; b_m = -ca                                    # <a', rho> = -1 for both
    if hop == 'own': xa_m = xa - a_m; xb_m = xb - b_m
    else: xa_m = xa - rho; xb_m = xb - rho
    # product +1
    a_p = cb; b_p = ca                                      # <a', rho_a> = <c b, c a - c b> = -1; <b', rho_b> = -1
    if hop == 'own': xa_p = xa - a_p; xb_p = xb - b_p
    else: xa_p = xa - (ca - cb); xb_p = xb - (cb - ca)
    w = lambda f_, m_, p_: np.where(fr[:, None], f_, np.where(m1[:, None], m_, p_))
    return w(na, a_m, a_p), w(nb, b_m, b_p), w(xa2, xa_m, xa_p), w(xb2, xb_m, xb_p), (m1 | p1)

def experiment(a, b_, xa, xb, hop, ticks):
    n = len(a); met = np.zeros(n, dtype=np.int64); last = np.full(n, -1); first = np.full(n, -1)
    tog = np.zeros(n, dtype=np.int64); a0, b0 = a.copy(), b_.copy(); back = np.full(n, -1)
    for t in range(ticks):
        a, b_, xa, xb, m = step(a, b_, xa, xb, hop)
        met += m; last[m] = t; first[m & (first < 0)] = t
        tog += (xa == xb).all(1)
    return dict(met=met, first=first, last=last, tog=tog, a=a, b=b_, xa=xa, xb=xb)

TICKS = 150
ii, jj = np.array([(i, j) for i in range(240) for j in range(i + 1, 240)]).T
out = {}
for hop in ('own', 'mirror'):
    z = np.zeros((len(ii), 8), dtype=np.int64)
    e = experiment(R[ii], R[jj], z.copy(), z.copy(), hop, TICKS)
    pr0 = PR[ii, jj]
    kinds = []
    for n in range(len(ii)):
        if e['met'][n] == TICKS: k = 'meets every tick (bound)'
        elif e['met'][n] == 0: k = 'never meets'
        elif e['last'][n] >= TICKS - 31: k = 'still meeting in the last 30 ticks'
        else: k = 'meets %s, then parts' % ('once' if e['met'][n] == 1 else 'more than once')
        kinds.append((int(pr0[n]), k))
    out[hop] = cnt(kinds); log('one pixel,', hop, ':', out[hop])
    # the bound ones: displacement of the pair over 15 and 30 ticks
    bound = np.where(e['met'] == TICKS)[0]
    if len(bound):
        e15 = experiment(R[ii[bound]], R[jj[bound]], z[:len(bound)].copy(), z[:len(bound)].copy(), hop, 15)
        e30 = experiment(R[ii[bound]], R[jj[bound]], z[:len(bound)].copy(), z[:len(bound)].copy(), hop, 30)
        out[hop + '_bound'] = dict(n=len(bound), back_on_pixel_after_15=int((~e15['xa'].any(1)).sum()), back_after_30=int((~e30['xa'].any(1)).sum()),
                                   roots_back_after_15=int(((e15['a'] == R[ii[bound]]).all(1) & (e15['b'] == R[jj[bound]]).all(1)).sum()),
                                   roots_exchanged_after_15=int(((e15['a'] == R[jj[bound]]).all(1) & (e15['b'] == R[ii[bound]]).all(1)).sum()),
                                   roots_back_after_30=int(((e30['a'] == R[ii[bound]]).all(1) & (e30['b'] == R[jj[bound]]).all(1)).sum()))
        log('  bound:', out[hop + '_bound'])
res2 = {'one_pixel_all_pairs_150_ticks (start product, outcome)': out}
# pairs started apart: b one root step away (sample), does a pair form?
rng = np.random.default_rng(2154)
N = 300000
ia = rng.integers(0, 240, N); ib = rng.integers(0, 240, N); idd = rng.integers(0, 240, N)
form = {}
for hop in ('own', 'mirror'):
    e = experiment(R[ia], R[ib], np.zeros((N, 8), dtype=np.int64), R[idd].copy(), hop, 120)
    ever = e['met'] > 0
    bound_end = (e['last'] == 119) & (e['met'] >= 30)
    form[hop] = dict(sample=N, ever_meet=int(ever.sum()), meeting_at_the_end_and_30_or_more_meetings=int(bound_end.sum()),
                     meetings_histogram=cnt(np.minimum(e['met'], 5).tolist()), ever_on_one_pixel=int((e['tog'] > 0).sum()))
    log('apart by one root,', hop, ':', form[hop])
res2['apart_by_one_root_sample_120_ticks'] = form
save('F2', res2)
log('done')
