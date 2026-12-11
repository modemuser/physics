"""run2142, ARM B (an exploration; the rule is a PUT-IN): pixels act on each other ONE WAY.
The hop's fixed root theta is replaced by the root b on the neighbouring pixel: reflection in beta = -n_j - b.
(B-still) no move: in each pair (tail, head) of the tick's partition the tail's root a -> s_b(a) = a - <a,b> b, the head's
root b is unchanged.  One root a pixel, L x L periodic plate.  Exact integers (root indices).
Conventions tested (who is the head):
  'plus'   run 2139's X2 partition, the actor is always the +e neighbour:  k = t mod 4: k=0: tail x1 even, head x1+1;
           k=1: tail x2 even, head x2+1; k=2: tail x1 odd, head x1+1; k=3: tail x2 odd, head x2+1.
  'minus'  the same pairs, tail and head exchanged (the actor is always the -e neighbour).
  'links'  the same pairs, head = tail + d_j with the links' own directions of layout (i), d = +e1, +e2, -e1, -e2:
           the tail is always the pixel with the even coordinate.   'links_rev': tail and head exchanged.
(B-move) see the end."""
from common import *
from collections import Counter
RES = {}
rng = np.random.default_rng(2142)
CONVS = ['plus', 'minus', 'links', 'links_rev']


def pairs(L, t, conv):
    """index arrays (tail_y, tail_x), (head_y, head_x); plate[x1, x2]."""
    k = t % 4
    ax = k % 2
    par = 0 if k < 2 else 1
    c = np.arange(par, L, 2)                         # lower pixel of each pair along the axis
    o = np.arange(L)
    if ax == 0:
        lo = np.ix_(c, o); hi = np.ix_((c + 1) % L, o)
    else:
        lo = np.ix_(o, c); hi = np.ix_(o, (c + 1) % L)
    if conv == 'plus':
        return lo, hi
    if conv == 'minus':
        return hi, lo
    even_is_lo = (par == 0)
    if conv == 'links':                               # tail = the even one
        return (lo, hi) if even_is_lo else (hi, lo)
    return (hi, lo) if even_is_lo else (lo, hi)       # links_rev: tail = the odd one


def step(S, t, conv):
    tail, head = pairs(S.shape[0], t, conv)
    S = S.copy()
    S[tail] = REFL[S[head], S[tail]]
    return S


# ---- B0: the vector is a root of E12; the pair map
ok_norm = all(int((-LINKS[j] - np.concatenate([R[b], np.zeros(4, dtype=np.int64)])) @ C12 @ (-LINKS[j] - np.concatenate([R[b], np.zeros(4, dtype=np.int64)]))) == 2
              for j in range(4) for b in range(240))
invol = bool(all((REFL[b, REFL[b]] == np.arange(240)).all() for b in range(240)))
wcomm = bool(all((WPERM[REFL[b]] == REFL[WPERM[b], WPERM]).all() for b in range(240)))
RES['B0'] = dict(beta_norm_2_for_all_240_roots_and_4_links=bool(ok_norm), pair_map_is_an_involution_57600_pairs=invol,
                 W_commutes_with_pair_map=wcomm,
                 pair_map="(a, b) -> (a - <a,b> b, b): <a,b> = 0: a kept (126 of 240 b); +-1: a -+ b (56 + 56); +-2: a -> -a (the same chronon)")
progress('B', 'B0', f"beta = -n_j - b has norm 2 for all roots: {ok_norm}; (a, b) -> (s_b a, b) twice = identity: {invol}; W commutes: {wcomm}")

# ---- B1: reversible, counts, W drops out
B1 = {}
for conv in CONVS:
    okrev = okW = okinv = True
    for L in (8, 16, 32):
        S0 = rng.integers(0, 240, size=(L, L))
        S = S0.copy(); SW = S0.copy()
        for t in range(120):
            S2 = step(S, t, conv)
            okinv &= bool((step(S2, t, conv) == S).all())
            SW = WPERM[step(SW, t, conv)]
            S = S2
        Wt = np.arange(240)
        for t in range(120):
            Wt = WPERM[Wt]
        okW &= bool((SW == Wt[S]).all())
        Sb = S.copy()
        for t in range(119, -1, -1):
            Sb = step(Sb, t, conv)
        okrev &= bool((Sb == S0).all())
    B1[conv] = dict(each_tick_is_its_own_inverse=bool(okinv), run_back_120_ticks_returns_start=bool(okrev),
                    with_W_at_every_pixel_equals_W_t_of_run_without=bool(okW), counts="one root a pixel, kept by construction")
RES['B1'] = B1
progress('B', 'B1 reversible, W', '; '.join(f"{c}: own inverse {B1[c]['each_tick_is_its_own_inverse']}, back {B1[c]['run_back_120_ticks_returns_start']}, W drops out {B1[c]['with_W_at_every_pixel_equals_W_t_of_run_without']}" for c in CONVS))

# ---- B2: who ever changes; freeze; roots in use; period
B2 = {}
for conv in CONVS:
    out = {}
    for L in (8, 16, 32):
        rows = []
        for seed in range(3):
            r2 = np.random.default_rng(100 * L + seed)
            S0 = r2.integers(0, 240, size=(L, L))
            S = S0.copy()
            ever = np.zeros((L, L), dtype=bool)
            ch = []
            cap = 4000
            period = None
            for t in range(cap):
                S2 = step(S, t, conv)
                d = S2 != S
                ever |= d
                ch.append(float(d.mean()))
                S = S2
                if (t + 1) % 4 == 0 and period is None and (S == S0).all():
                    period = t + 1
            par = {f"({a},{b})": float(ever[a::2, b::2].mean()) for a in (0, 1) for b in (0, 1)}
            rows.append(dict(seed=seed, changes_per_pixel_per_tick_first_100=float(np.mean(ch[:100])),
                             changes_per_pixel_per_tick_ticks_3900_4000=float(np.mean(ch[-100:])),
                             share_of_pixels_that_ever_change=float(ever.mean()), ever_change_by_parity_x1_x2=par,
                             roots_in_use_at_end=int(len(set(S.flatten().tolist()))), lines_in_use_at_end=int(len(set(LINE[S].flatten().tolist()))),
                             period_found_within_4000=period))
        out[str(L)] = rows
    B2[conv] = out
RES['B2'] = B2
progress('B', 'B2 freeze, period', '; '.join(f"{c}: L=8 periods {[r['period_found_within_4000'] for r in B2[c]['8']]}, ever-change share {B2[c]['16'][0]['share_of_pixels_that_ever_change']:.3f}, "
         f"changes/pixel/tick late {B2[c]['32'][0]['changes_per_pixel_per_tick_ticks_3900_4000']:.3f}" for c in CONVS))
# longer period search on small plates (one-way conventions)
per = {}
for conv in ('plus', 'links'):
    for L in (2, 4, 6, 8):
        res = []
        for seed in range(3):
            r2 = np.random.default_rng(7000 + 10 * L + seed)
            S0 = r2.integers(0, 240, size=(L, L)); S = S0.copy(); period = None
            cap = 400000 if L <= 6 else 200000
            for t in range(cap):
                S = step(S, t, conv)
                if (t + 1) % 4 == 0 and (S == S0).all():
                    period = t + 1; break
            res.append(period)
        per[f"{conv}_L{L}"] = res
RES['B2_periods_small_plates'] = dict(periods=per, note="None = not back within 400,000 ticks (L <= 6) or 200,000 (L = 8)")
progress('B', 'B2 periods', str(per))

# ---- B3: damage spreading
def damage(conv, L, seed, T=None, new=None, warm=40):
    r2 = np.random.default_rng(seed)
    S = r2.integers(0, 240, size=(L, L))
    for t in range(warm):
        S = step(S, t, conv)
    x0 = (L // 2, L // 2)
    S2 = S.copy()
    old = int(S[x0])
    if new is None:
        new = int(r2.integers(0, 239)); new += new >= old
    S2[x0] = new
    T = T or L
    rec = []
    for t in range(warm, warm + T):
        S = step(S, t, conv); S2 = step(S2, t, conv)
        D = S != S2
        xs, ys = np.nonzero(D)
        if len(xs) == 0:
            rec.append(None); continue
        dx = (xs - x0[0] + L // 2) % L - L // 2; dy = (ys - x0[1] + L // 2) % L - L // 2
        rec.append(dict(n=int(len(xs)), xmin=int(dx.min()), xmax=int(dx.max()), ymin=int(dy.min()), ymax=int(dy.max()),
                        l1=int((np.abs(dx) + np.abs(dy)).max()), at_origin=bool(D[x0])))
    return rec, old, new


B3 = {}
for conv in CONVS:
    rows = []
    for L in (32, 64):
        for seed in range(3):
            T = L // 2 * 2 - 6 if conv in ('plus', 'minus') else 60
            rec, old, new = damage(conv, L, 500 + seed, T=T)
            last = rec[-1]
            healed = sum(1 for r in rec if r is None)
            if last is None:
                rows.append(dict(L=L, seed=seed, healed_ticks=healed, ticks=T)); continue
            box = (last['xmax'] - last['xmin'] + 1) * (last['ymax'] - last['ymin'] + 1)
            rows.append(dict(L=L, seed=seed, ticks=T, extent_minus_x=-last['xmin'], extent_plus_x=last['xmax'], extent_minus_y=-last['ymin'],
                             extent_plus_y=last['ymax'], speed_minus_x=-last['xmin'] / T, speed_plus_x=last['xmax'] / T,
                             speed_minus_y=-last['ymin'] / T, speed_plus_y=last['ymax'] / T, speed_L1=last['l1'] / T,
                             differing=last['n'], filled_share_of_bounding_box=last['n'] / box, ticks_with_no_difference=healed,
                             origin_pixel_differs_at_every_tick=all(r is not None and r['at_origin'] for r in rec),
                             max_differing_any_tick=max(r['n'] for r in rec if r)))
    B3[conv] = rows
RES['B3_damage'] = B3
progress('B', 'B3 damage', '; '.join(f"{c}: speeds -x {B3[c][3].get('speed_minus_x', 0):.2f} +x {B3[c][3].get('speed_plus_x', 0):.2f} -y {B3[c][3].get('speed_minus_y', 0):.2f} +y {B3[c][3].get('speed_plus_y', 0):.2f}, "
         f"differing {B3[c][3].get('differing')}, filled {B3[c][3].get('filled_share_of_bounding_box', 0):.2f}" for c in CONVS))

# ---- B4: does the damage depend on <changed root, u2>, on the bit, or on the product with the old root?
conv = 'plus'; L = 32; T = 24
by_u2new = {}; by_u2old = {}; by_bit = {}; by_prod = {}; by_first = {}
for trial in range(1500):
    rec, old, new = damage(conv, L, 9000 + trial, T=T)
    n = rec[-1]['n'] if rec[-1] else 0
    by_u2new.setdefault(int(U2P[new]), []).append(n)
    by_u2old.setdefault(int(U2P[old]), []).append(n)
    by_bit.setdefault(int(G1[new]), []).append(n)
    by_prod.setdefault(int(PR[new, old]), []).append(n)
summ = lambda d: {str(k): dict(trials=len(v), mean=float(np.mean(v)), sem=float(np.std(v) / max(1, len(v)) ** 0.5)) for k, v in sorted(d.items())}
allv = [n for v in by_u2new.values() for n in v]
RES['B4_dependence'] = dict(convention=conv, L=L, ticks=T, trials=1500, overall_mean=float(np.mean(allv)), overall_sd=float(np.std(allv)),
                            by_u2_of_new_root=summ(by_u2new), by_u2_of_old_root=summ(by_u2old), by_bit_W_new_theta=summ(by_bit),
                            by_product_new_old=summ(by_prod))
progress('B', 'B4 classes', f"damage after {T} ticks (plus, L=32, 1500 trials): mean {np.mean(allv):.1f}; by <new,u2>: "
         + ', '.join(f"{k}: {v['mean']:.1f}+-{v['sem']:.1f}" for k, v in RES['B4_dependence']['by_u2_of_new_root'].items())
         + '; by <new,old>: ' + ', '.join(f"{k}: {v['mean']:.1f}" for k, v in RES['B4_dependence']['by_product_new_old'].items()))

# ---- B5: the signal test: uniform plate with one different pixel
def signal(conv, L, a, c, T, bg=None):
    """returns per tick: the set of pixels whose CHRONON (line) differs from the undisturbed run."""
    S = np.full((L, L), a) if bg is None else bg.copy()
    S2 = S.copy(); x0 = L // 2 + 1 if False else L // 2
    S2[x0, x0] = c
    out = []
    for t in range(T):
        S = step(S, t, conv); S2 = step(S2, t, conv)
        D = LINE[S] != LINE[S2]
        xs, ys = np.nonzero(D)
        dx = (xs - x0 + L // 2) % L - L // 2; dy = (ys - x0 + L // 2) % L - L // 2
        out.append((D.copy(), dx, dy, S2.copy()))
    return out


a = 0
cands = {int(p): int(np.nonzero(PR[a] == p)[0][0]) for p in (-2, -1, 0, 1)}
B5 = {}
for conv in ('plus', 'links'):
    for p, c in cands.items():
        L = 64; T = 56
        out = signal(conv, L, a, c, T)
        ns = [int(o[0].sum()) for o in out]
        rows = []
        for t in (0, 1, 2, 3, 7, 11, 15, 23, 31, 39, 47, 55):
            D, dx, dy, S2 = out[t]
            if len(dx) == 0:
                rows.append(dict(t=t + 1, n=0)); continue
            rows.append(dict(t=t + 1, n=int(len(dx)), x_range=[int(dx.min()), int(dx.max())], y_range=[int(dy.min()), int(dy.max())],
                             centre=[float(dx.mean()), float(dy.mean())]))
        lines = sorted(set(LINE[out[-1][3]].flatten().tolist()))
        B5[f"{conv}_product_{p}"] = dict(differing_chronons_by_tick=ns, snapshots=rows, lines_on_plate_at_end=len(lines),
                                         compact_carrier=bool(max(ns) <= 4 and ns[-1] > 0))
    # the F_3 rule: with <a, c> = -1 the lines are a (0), c (1), a + c (2): x <- -(x + h) mod 3
    c = cands[-1]
    third = INDEX[tuple(int(v) for v in R[a] + R[c])]
    code = {int(LINE[a]): 0, int(LINE[c]): 1, int(LINE[third]): 2}
    L = 32; S = np.full((L, L), a); S[L // 2, L // 2] = c
    X = np.zeros((L, L), dtype=np.int64); X[L // 2, L // 2] = 1
    okf3 = True
    for t in range(200):
        S = step(S, t, conv)
        tail, head = pairs(L, t, conv)
        X2 = X.copy(); X2[tail] = (-(X[tail] + X[head])) % 3; X = X2
        okf3 &= bool((np.vectorize(code.get)(LINE[S]) == X).all())
    B5[f"{conv}_F3_rule_x_to_minus_x_plus_h_mod_3_200_ticks"] = bool(okf3)
# Pascal mod 3 along one axis: a line plate (plus convention), the disturbance read every 4 ticks
out = signal('plus', 128, a, cands[-1], 120)
pic = []
for t in (3, 7, 11, 15, 19, 23, 27, 31, 35):
    D = out[t][0]
    pic.append(''.join('#' if D[128 // 2 - k, 128 // 2] else '.' for k in range(0, 24)))
B5['plus_row_through_the_source_every_4_ticks_towards_minus_x'] = pic
cnts = [int(out[t][0].sum()) for t in range(3, 120, 4)]
B5['plus_differing_count_every_4_ticks'] = cnts
# period-2 background (a, b alternating in a checkerboard, <a,b> = -1 and 0) with one different pixel
for pb in (-1, 0):
    b = int(np.nonzero(PR[a] == pb)[0][3])
    L = 64
    ii, jj = np.indices((L, L))
    bg = np.where((ii + jj) % 2 == 0, a, b)
    cc = int(np.nonzero((PR[a] == -1) & (PR[b] == -1))[0][0]) if pb == 0 else int(np.nonzero((PR[a] == -1) & (PR[b] == 0))[0][0])
    out = signal('plus', L, a, cc, 56, bg=bg)
    ns = [int(o[0].sum()) for o in out]
    last = out[-1]
    B5[f"plus_checkerboard_product_{pb}"] = dict(differing_chronons_by_tick=ns,
                                                x_range=[int(last[1].min()), int(last[1].max())] if len(last[1]) else None,
                                                y_range=[int(last[2].min()), int(last[2].max())] if len(last[2]) else None)
# search for a compact carrier: uniform background a, all 239 other roots at one pixel, and all pairs on two adjacent pixels (sample)
best = {}
for conv in ('plus',):
    for c in range(240):
        out = signal(conv, 32, a, c, 24)
        ns = [int(o[0].sum()) for o in out]
        best[c] = (max(ns), ns[-1])
kinds = Counter((int(PR[a, c]), v) for c, v in best.items())
B5['plus_all_240_single_impurities_(product, (max differing, differing at tick 24))'] = {str(k): v for k, v in sorted(kinds.items())}
RES['B5_signal'] = B5
progress('B', 'B5 signal', f"uniform plate + one pixel, 'plus': differing chronons by tick (product -1): {B5['plus_product_-1']['differing_chronons_by_tick'][:24]}; "
         f"F_3 rule holds: {B5['plus_F3_rule_x_to_minus_x_plus_h_mod_3_200_ticks']}; 'links': {B5['links_product_-1']['differing_chronons_by_tick'][:12]}")

# ---- B-move (small test): the same reflection with the move kept, a sparse gas on M
# RULE (put in): at tick t, link j = 1 + (t mod 4).  A chronon (a, x) is acted on iff EXACTLY ONE other chronon sits at
# x + n_j (in M, all four coordinates); b = its root; then (a, x) -> (a + p b, x + p n_j), p = -<x, n_j> - <a, b>
# (<x, n_j> = -(sum of the other three coordinates)).  No chronon or several at x + n_j: nothing happens.  All from old values.
GM = np.ones((4, 4), dtype=np.int64) * -1 + np.eye(4, dtype=np.int64)       # 1 - J ... <n_i, n_j> = -1, 0 on the diagonal
def bmove(state, j):
    occ = {}
    for (a, x) in state:
        occ.setdefault(x, []).append(a)
    new = []
    for (a, x) in state:
        y = list(x); y[j] += 1; y = tuple(y)
        if len(occ.get(y, [])) == 1:
            b = occ[y][0]
            p = sum(x[k] for k in range(4) if k != j) - int(sum(int(a[i]) * int(C8[i, m]) * int(b[m]) for i in range(8) for m in range(8)))
            a2 = tuple(a[i] + p * b[i] for i in range(8))
            x2 = list(x); x2[j] += p
            new.append((a2, tuple(x2)))
        else:
            new.append((a, x))
    return new
nrm = lambda a: int(np.array(a, dtype=object) @ C8.astype(object) @ np.array(a, dtype=object))
qx = lambda x: sum(v * v for v in x) - sum(x) ** 2
r3 = np.random.default_rng(5)
sample = r3.choice(240, size=40, replace=False)
BM = {}
stats = Counter(); twice_id = 0; total = 0; images = {}; collisions = 0; norm_ok = True; formula_ok = True
bases = [(0, 0, 0, 0), (0, 1, 0, 0), (0, 1, 1, 0), (0, 1, 0, 1), (0, 2, 1, 0), (0, -1, 0, 0)]
for x in bases:
    m = -sum(x[1:])                                    # <x, n_1>
    for ia in sample:
        for ib in sample:
            a = tuple(int(v) for v in R[ia]); b = tuple(int(v) for v in R[ib])
            st = [(a, x), (b, (x[0] + 1,) + x[1:])]
            s1 = bmove(st, 0)
            p = s1[0][1][0] - x[0]
            total += 1
            norm_ok &= nrm(s1[0][0]) + qx(s1[0][1]) == 2 + qx(x)
            formula_ok &= nrm(s1[0][0]) == 2 - 2 * p * m
            stats[(m, 'root' if nrm(s1[0][0]) == 2 else 'not a root')] += 1
            s2 = bmove(s1, 0)
            twice_id += sorted(s2) == sorted(st)
            key = tuple(sorted(s1))
            if key in images and images[key] != tuple(sorted(st)):
                collisions += 1
            images[key] = tuple(sorted(st))
BM['two_chronon_test'] = dict(states=total, hop_twice_gives_back_the_start=twice_id, two_starts_with_one_image=collisions,
                              total_norm_kept=bool(norm_ok), E8_part_norm_is_2_minus_2p_x_n_j=bool(formula_ok),
                              E8_part_by_x_n_j={f"<x,n_1>={k[0]}, {k[1]}": v for k, v in sorted(stats.items())})
# dropped coordinates: two targets that differ by k in ker(pi), each with its actor at +n_1
shown = {}
for li, ln in enumerate(LAYNAMES):
    ker = {'i': [(1, 0, 1, 0), (0, 1, 0, 1)], 'ii': [(1, 1, 0, 0), (0, 0, 1, 1)], 'iii': [(1, 0, 0, 1), (0, 1, 1, 0)]}[ln]
    ok = True; nd = 0; nt = 0
    for (m1, m2) in [(1, 0), (0, 1), (1, 1), (2, -1), (1, -1), (-1, 2)]:
        k = tuple(m1 * ker[0][i] + m2 * ker[1][i] for i in range(4))
        for j in range(4):
            for ia in sample[:10]:
                for ib in sample[:10]:
                    a = tuple(int(v) for v in R[ia]); b = tuple(int(v) for v in R[ib])
                    e = tuple(1 if i == j else 0 for i in range(4))
                    s0 = bmove([(a, (0, 0, 0, 0)), (b, e)], j)
                    s1 = bmove([(a, k), (b, tuple(k[i] + e[i] for i in range(4)))], j)
                    d = np.array(s1[0][1]) - np.array(k) - np.array(s0[0][1])
                    want = sum(k[i] for i in range(4) if i != j)       # -<k, n_j>
                    ok &= bool((d == want * np.array(e)).all())
                    nt += 1; nd += bool((d @ LAYOUTS[li]).any())
    shown[ln] = dict(formula_holds=bool(ok), cases=nt, cases_where_plate_position_differs_after_one_meeting=nd)
BM['dropped_coordinate'] = dict(formula="plate difference after one meeting on link j = -<k, n_j> d_j = (sum of k's other three coordinates) d_j", per_layout=shown)
# a small gas: 6 chronons on a line of link 1 and a few ticks: forward then try the naive inverse (same hops in reverse order)
gas0 = [(tuple(int(v) for v in R[sample[i]]), (i, 0, 0, 0)) for i in range(6)]
g = gas0
hist = []
for t in range(8):
    g = bmove(g, t % 4)
    hist.append(sum(1 for (a, x) in g if nrm(a) == 2))
gb = g
for t in range(7, -1, -1):
    gb = bmove(gb, t % 4)
BM['gas_of_6_on_a_line'] = dict(E8_parts_that_are_roots_by_tick=hist, same_hops_in_reverse_order_return_the_start=sorted(gb) == sorted(gas0),
                                total_norm_kept=all(nrm(a) + qx(x) == 2 + qx(x0) for (a, x), (_, x0) in zip(g, gas0)) if False else 'per chronon: a.a + q(x) is kept by each reflection (checked in the two-chronon test)')
RES['B_move'] = BM
progress('B', 'B-move', f"two chronons: hop twice = start in {twice_id} of {total}; collisions {collisions}; a'.a' = 2 - 2 p <x,n_j>: {formula_ok}; "
         f"dropped coordinate shows after one meeting: " + ', '.join(f"({ln}) {shown[ln]['cases_where_plate_position_differs_after_one_meeting']}/{shown[ln]['cases']}" for ln in LAYNAMES)
         + f"; gas roots by tick {hist}")
save('B', RES)
progress('B', 'done', 'arm B finished')
