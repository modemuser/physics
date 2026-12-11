"""run2151, pairs and lonely chronons (tasks 1, 2, 3, 6).  Exact integers.
One tick t -> t+1, link j = 1 + (t mod 4) (or j fixed, a variant):
    every chronon: a1 = c a.
    two on one pixel that make a root r (r = a1 + b1 if <a1,b1> = -1, a1 - b1 if +1): the E12 reflection in -n_j - e r:
        p = k S_j(x) - <a1, e r>,   a <- a1 + p e r,   x_j <- x_j + p,    S_j(x) = sum_(i != j) x_i
    k = 0: version D (dots only);  k = 1: version F (the position term).  e = +1: run 2142's form with theta -> r;
    e = -1: the brief's g = <a', r>.   Product +1: 'one' = one r = a1 - b1 for both (ordered pair: both signs are run);
    'own' = each uses r = own minus other (two mirrors).
"""
from common import *
from collections import Counter
RES = {}
A0, B0 = np.meshgrid(np.arange(240), np.arange(240), indexing='ij')
A0, B0 = A0.ravel(), B0.ravel()
PR0 = PR[A0, B0]
t2 = lambda x: (x.sum(1), x @ SPACE2)          # lattice time T, twice the space part


def run_D(eps, plus1, link, phase, nt=600):
    N = len(A0)
    ia, ib = A0.copy(), B0.copy()
    xa = np.zeros((N, 4), np.int64); xb = np.zeros((N, 4), np.int64)
    nmeet = np.zeros(N, np.int64); last = np.zeros(N, np.int64); parted = np.zeros(N, np.int64)
    ret = np.zeros(N, np.int64); uret = np.zeros(N, np.int64); swap15 = np.zeros(N, bool)
    bad_diff = np.zeros(N, bool); bad_sum = np.zeros(N, bool); snaps = {}
    for t in range(nt):
        j = (phase + t) % 4 if link == 'cycle' else 0
        ia, ib = CPERM[ia], CPERM[ib]
        same = (xa == xb).all(1)
        pr = PR[ia, ib]
        m1 = same & (pr == -1); m2 = same & (pr == 1)
        # -1: r = a + b, <a,r> = <b,r> = 1: p = -eps for both; (a, b) -> (-b, -a)
        # +1: r = a - b, <a,r> = 1, <b,r> = -1: p_a = -eps, p_b = +eps ('one'); both -eps ('own'); (a, b) -> (b, a)
        na = np.where(m1, NEG[ib], np.where(m2, ib, ia)); nb = np.where(m1, NEG[ia], np.where(m2, ia, ib))
        # kept: -1: a - b -> c(a - b) (new a - new b = old a1 - old b1), a + b -> -(a1 + b1)
        d_new = R[na] - R[nb]; s_new = R[na] + R[nb]; d_old = R[ia] - R[ib]; s_old = R[ia] + R[ib]
        bad_diff |= m1 & (d_new != d_old).any(1); bad_sum |= m1 & (s_new != -s_old).any(1)
        bad_diff |= m2 & (d_new != -d_old).any(1); bad_sum |= m2 & (s_new != s_old).any(1)
        ia, ib = na, nb
        xa[:, j] += np.where(m1 | m2, -eps, 0)
        xb[:, j] += np.where(m1, -eps, np.where(m2, eps if plus1 == 'one' else -eps, 0))
        nmeet += m1 | m2; last[m1 | m2] = t + 1
        apart = ~(xa == xb).all(1)
        parted[(parted == 0) & apart] = t + 1
        rs = (ia == A0) & (ib == B0); us = rs | ((ia == B0) & (ib == A0))
        uret[(uret == 0) & us] = t + 1
        if t + 1 == 15:
            swap15 = (ia == B0) & (ib == A0)
        if (t + 1) % 4 == 0 or link == 'fixed':
            ret[(ret == 0) & rs & ~apart] = t + 1
        if t + 1 in (1, 4, 60, 600):
            snaps[t + 1] = (xa.copy(), xb.copy())
    return dict(ia=ia, ib=ib, xa=xa, xb=xb, nmeet=nmeet, last=last, parted=parted, ret=ret, uret=uret, swap15=swap15,
                bad_diff=bad_diff, bad_sum=bad_sum, snaps=snaps)


def summarize_D(S):
    out = {}
    for prod in (-2, -1, 0, 1, 2):
        m = PR0 == prod
        o = dict(pairs=int(m.sum()), meetings=dict(Counter(S['nmeet'][m].tolist())),
                 parted_at=dict(Counter(S['parted'][m].tolist())), last_meeting=dict(Counter(S['last'][m].tolist())),
                 ordered_return=dict(Counter(S['ret'][m].tolist())), unordered_root_return=dict(Counter(S['uret'][m].tolist())),
                 swapped_at_15=int(S['swap15'][m].sum()),
                 diff_rule_fails=int(S['bad_diff'][m].sum()), sum_rule_fails=int(S['bad_sum'][m].sum()))
        for tt, (xa, xb) in S['snaps'].items():
            Ta, sa = t2(xa[m]); Tb, sb = t2(xb[m])
            pl = {nm: dict(Counter(map(tuple, (xa[m] @ LAYOUTS[k]).tolist()))) for k, nm in enumerate(('i', 'ii'))}
            o[f'at_tick_{tt}'] = dict(x_a=dict(Counter(map(tuple, xa[m].tolist()))), x_b=dict(Counter(map(tuple, xb[m].tolist()))),
                                     T_a=dict(Counter(Ta.tolist())), T_b=dict(Counter(Tb.tolist())),
                                     space2_a=dict(Counter(map(tuple, sa.tolist()))), space2_b=dict(Counter(map(tuple, sb.tolist()))),
                                     plate_a={k: {str(kk): v for kk, v in d.items()} for k, d in pl.items()})
            for kk in ('x_a', 'x_b', 'space2_a', 'space2_b'):
                o[f'at_tick_{tt}'][kk] = {str(a): b for a, b in o[f'at_tick_{tt}'][kk].items()}
        # is the outcome the same for every drift class and day sum?
        key = np.stack([S['nmeet'][m], S['parted'][m], S['ret'][m]] + [S['xa'][m][:, i] for i in range(4)] + [S['xb'][m][:, i] for i in range(4)], 1)
        cls = Counter()
        for (sa_, sb_, fa, fb), k in zip(zip(SIGMA[A0[m]], SIGMA[B0[m]], DAYSUM[A0[m]], DAYSUM[B0[m]]), map(tuple, key.tolist())):
            cls[(int(sa_), int(sb_))] += 1
        o['distinct_outcomes'] = len(set(map(tuple, key.tolist())))
        o['pairs_by_drift_classes'] = {str(k): v for k, v in sorted(cls.items())}
        out[str(prod)] = o
    return out


# ---------------- task 2: lonely chronons ---------------------------------------------------------------------------
ia = np.arange(240); moved = False; per = np.zeros(240, np.int64)
sig_const = np.ones(240, bool); cnt_const = np.ones(240, bool); f_const = np.ones(240, bool)
for t in range(600):
    ia = CPERM[ia]                                   # no meeting possible: nothing else happens, x never changes
    per[(per == 0) & (ia == np.arange(240))] = t + 1
    sig_const &= SIGMA[ia] == SIGMA; cnt_const &= (COUNTS[ia] == COUNTS).all(1); f_const &= DAYSUM[ia] == DAYSUM
orb = []
seen = set()
for i in range(240):
    if i in seen: continue
    o = [i]
    while CPERM[o[-1]] != i: o.append(int(CPERM[o[-1]]))
    seen |= set(o)
    orb.append(dict(length=len(o), sigma=dict(Counter(SIGMA[o].tolist())), counts_E_Q={str(k): v for k, v in Counter(map(tuple, COUNTS[o].tolist())).items()},
                    day_sums=dict(Counter(DAYSUM[o].tolist())), holds_period3=int(len(set(o) & set(P3))), holds_period5=int(len(set(o) & set(P5))), holds_u2=int(len(set(o) & set(PU)))))
RES['lonely'] = dict(note='a lonely chronon only gets c; its pixel never changes (no term moves it); 240 roots x 600 ticks',
                     moved=moved, root_period=dict(Counter(per.tolist())), sigma_kept_roots=int(sig_const.sum()),
                     counts_kept_roots=int(cnt_const.sum()), day_sum_kept_roots=int(f_const.sum()),
                     c_u2=[int(v) for v in CM @ U2], theta_minus_u2=[int(v) for v in TH - U2], c_orbits=orb,
                     c_keeps_period3_set=bool(set(CPERM[P3].tolist()) == set(P3)), c_keeps_period5_set=bool(set(CPERM[P5].tolist()) == set(P5)),
                     c10_keeps_period3_set=bool(set(np.linalg.matrix_power(CM, 10) @ r for r in []) == set()))
c10 = CPERM.copy()
for _ in range(9): c10 = CPERM[c10]
w10 = WPERM.copy()
for _ in range(9): w10 = WPERM[w10]
RES['lonely']['c10_keeps_period3_set'] = bool(set(c10[P3].tolist()) == set(P3))
RES['lonely']['c10_fixed_roots'] = int((c10 == np.arange(240)).sum()); RES['lonely']['W10_fixed_roots'] = int((w10 == np.arange(240)).sum())
log(f"lonely: periods {RES['lonely']['root_period']}, sigma kept by {sig_const.sum()} roots, counts by {cnt_const.sum()}")

# ---------------- task 1: version D, all 57,600 ordered pairs x 4 phases ---------------------------------------------
RES['D'] = {}
for eps in (1, -1):
    for plus1 in ('one', 'own'):
        for link in ('cycle', 'fixed'):
            if link == 'fixed' and (plus1 == 'own' or eps == -1):
                continue
            phases = range(4) if link == 'cycle' else [0]
            for ph in phases:
                S = run_D(eps, plus1, link, ph)
                key = f"e={eps:+d},plus1={plus1},link={link},phase={ph}"
                RES['D'][key] = summarize_D(S)
                s = RES['D'][key]
                log(f"D {key}: -1: meetings {s['-1']['meetings']} parted {s['-1']['parted_at']} ret {s['-1']['ordered_return']} T600 {s['-1']['at_tick_600']['T_a']} | "
                    f"+1: meetings {s['1']['meetings']} parted {s['1']['parted_at']} T600 {s['1']['at_tick_600']['T_a']} | 0: {s['0']['meetings']}")

# ---------------- task 3: what is kept by a bound pair (D, product -1) ----------------------------------------------
m = PR0 == -1
ia, ib = A0[m].copy(), B0[m].copy()
kE = np.ones(m.sum(), bool); kS = kE.copy(); kF = kE.copy(); kEa = kE.copy(); sumroot_counts = Counter(); kR = kE.copy()
sm0 = np.array([idx(R[a] + R[b]) for a, b in zip(ia, ib)])
E0 = COUNTS[ia, 0] + COUNTS[ib, 0]; s0 = SIGMA[ia] + SIGMA[ib]; f0 = DAYSUM[ia] + DAYSUM[ib]
smt = sm0.copy()
for t in range(30):
    ia, ib = NEG[CPERM[ib]], NEG[CPERM[ia]]
    smt = NEG[CPERM[smt]]
    assert (R[ia] + R[ib] == R[smt]).all()
    kE &= COUNTS[ia, 0] + COUNTS[ib, 0] == E0; kS &= SIGMA[ia] + SIGMA[ib] == s0; kF &= DAYSUM[ia] + DAYSUM[ib] == f0
    kR &= (COUNTS[smt] == COUNTS[sm0]).all(1)
RES['kept_bound_pair_D'] = dict(pairs=int(m.sum()), E_sum_kept_all_30_ticks=int(kE.sum()), sigma_sum_kept=int(kS.sum()), day_sum_kept=int(kF.sum()),
                                counts_of_the_sum_root_kept=int(kR.sum()),
                                note='a - b -> c(a - b), a + b -> -c(a + b) checked every tick in run_D (fails listed there); E12 norm of each = 2 + q(x), q of the common pixel')
log(f"kept: {RES['kept_bound_pair_D']}")

# ---------------- task 6: the pure-tone roots in pairs ---------------------------------------------------------------
def kindof(i):
    return 'p3' if i in P3 else 'p5' if i in P5 else 'u2' if i in PU else 'other'
tab = Counter()
for a in P3 + P5 + PU:
    for b in range(240):
        if a != b: tab[(kindof(a), kindof(b), int(PR[a, b]))] += 1
RES['pure_tones'] = dict(products={str(k): v for k, v in sorted(tab.items())},
                         note='under D the outcome of a pair depends on the product only (see D: distinct_outcomes)')
# does a bound pair of two period-3 roots stay inside the six? (a, b) -> (-c b, -c a)
stay = {}
for nm, P in (('p3', P3), ('p5', P5), ('u2', PU)):
    Ps = set(P); n_in = n_all = 0; first_leave = Counter()
    for a in P:
        for b in P:
            if PR[a, b] == -1:
                n_all += 1; x, y = a, b
                for t in range(1, 31):
                    x, y = int(NEG[CPERM[y]]), int(NEG[CPERM[x]])
                    if not (x in Ps and y in Ps):
                        first_leave[t] += 1; break
                else:
                    n_in += 1
    stay[nm] = dict(pairs_product_minus1=n_all, stay_in_the_set_30_ticks=n_in, first_tick_outside=dict(first_leave))
RES['pure_tones']['bound_pairs_within'] = stay
# c^10 on a bound pair: after 10 ticks (a, b) -> (c^10 a, c^10 b); is the triple (pair, c^10 pair, c^20 pair) special?
z = Counter()
for a, b in zip(A0[m], B0[m]):
    a10, b10 = c10[a], c10[b]
    z[(int(PR[a, a10]), int(PR[b, b10]), int(PR[a, b10]))] += 1
RES['pure_tones']['products_of_pair_with_its_c10_image(a.c10a, b.c10b, a.c10b)'] = {str(k): v for k, v in sorted(z.items())}
log(f"pure tones: {stay}")

# ---------------- version F ------------------------------------------------------------------------------------------
G = C8
ip = lambda u, v: np.einsum('ni,ij,nj->n', u, G, v)


def run_F(a, b, x0, phase, eps, strict, nt=600, compact=True):
    """pairs on one pixel x0 (N,4); returns per pair: meetings, tick of last meeting, final x_a, x_b, n(a), n(b), max |p|."""
    N = len(a)
    a = a.copy(); b = b.copy(); xa = x0.copy(); xb = x0.copy()
    nmeet = np.zeros(N, np.int64); last = np.zeros(N, np.int64); maxp = np.zeros(N, np.int64); hops = [[] for _ in range(0)]
    act = np.arange(N)                                  # pairs that met at the last tick (lemma M2: the others are frozen but for c)
    ticks_c = np.zeros(N, np.int64)                     # how many c each has had (to finish frozen ones at the end)
    first_p = np.zeros((N, 2), np.int64)
    for t in range(nt):
        if len(act) == 0: break
        j = (phase + t) % 4
        A = a[act] @ CM.T; B = b[act] @ CM.T; XA = xa[act]; XB = xb[act]
        same = (XA == XB).all(1)
        nab = ip(A, B)
        nA = ip(A, A); nB = ip(B, B)
        rp = nA + nB + 2 * nab == 2; rm = (nA + nB - 2 * nab == 2) & ~rp
        if strict:
            ok = (nA == 2) & (nB == 2); rp &= ok; rm &= ok
        meet = same & (rp | rm)
        r = eps * np.where(rp[:, None], A + B, A - B)
        Sj = XA.sum(1) - XA[:, j]
        pa = np.where(meet, Sj - ip(A, r), 0); pb = np.where(meet, Sj - ip(B, r), 0)
        A = A + pa[:, None] * r; B = B + pb[:, None] * r
        XA[:, j] += pa; XB[:, j] += pb
        a[act] = A; b[act] = B; xa[act] = XA; xb[act] = XB
        if t == 0: first_p[act] = np.stack([pa, pb], 1)
        nmeet[act] += meet; last[act[meet]] = t + 1
        maxp[act] = np.maximum(maxp[act], np.maximum(np.abs(pa), np.abs(pb)))
        assert np.abs(A).max() < 2 ** 40 and np.abs(XA).max() < 2 ** 40
        if compact:
            act = act[meet]
    return dict(a=a, b=b, xa=xa, xb=xb, nmeet=nmeet, last=last, maxp=maxp, na=ip(a, a), nb=ip(b, b), nab=ip(a, b), first_p=first_p)


RES['F'] = {}
Ra, Rb = R[A0], R[B0]
for eps in (1, -1):
    for ph in range(4):
        S = run_F(Ra, Rb, np.zeros((len(A0), 4), np.int64), ph, eps, strict=False)
        S2 = run_F(Ra, Rb, np.zeros((len(A0), 4), np.int64), ph, eps, strict=True)
        same_sl = all((S[k] == S2[k]).all() for k in ('a', 'b', 'xa', 'xb', 'nmeet'))
        out = dict(strict_equals_loose=bool(same_sl))
        for prod in (-2, -1, 0, 1, 2):
            mm = PR0 == prod
            out[str(prod)] = dict(pairs=int(mm.sum()), meetings=dict(Counter(S['nmeet'][mm].tolist())), last_meeting=dict(Counter(S['last'][mm].tolist())),
                                  final_x_a={str(k): v for k, v in Counter(map(tuple, S['xa'][mm].tolist())).items()},
                                  final_x_b={str(k): v for k, v in Counter(map(tuple, S['xb'][mm].tolist())).items()},
                                  final_T_a=dict(Counter(S['xa'][mm].sum(1).tolist())), final_space2_a={str(k): v for k, v in Counter(map(tuple, (S['xa'][mm] @ SPACE2).tolist())).items()},
                                  final_norms_a_b_ab={str(k): v for k, v in Counter(zip(S['na'][mm].tolist(), S['nb'][mm].tolist(), S['nab'][mm].tolist())).items()},
                                  first_hops_pa_pb={str(k): v for k, v in Counter(map(tuple, S['first_p'][mm].tolist())).items()},
                                  E12_norm_kept=bool(((S['na'][mm] + qM(S['xa'][mm])) == 2).all() and ((S['nb'][mm] + qM(S['xb'][mm])) == 2).all()))
        RES['F'][f"x0=0,e={eps:+d},phase={ph}"] = out
        log(f"F x0=0 e={eps:+d} ph={ph}: strict=loose {same_sl}; -1: meetings {out['-1']['meetings']} final x {out['-1']['final_x_a']} norms {out['-1']['final_norms_a_b_ab']} | +1: {out['1']['meetings']} x_a {out['1']['final_x_a']} norms {out['1']['final_norms_a_b_ab']}")

# lemma check: a sample run in full, no compaction
rng = np.random.default_rng(2151)
smp = rng.choice(len(A0), 3000, replace=False)
okl = True
for eps in (1, -1):
    Sa = run_F(Ra[smp], Rb[smp], np.zeros((3000, 4), np.int64), 1, eps, False, compact=False)
    Sb = run_F(Ra[smp], Rb[smp], np.zeros((3000, 4), np.int64), 1, eps, False, compact=True)
    # compact stops applying c to frozen ones: compare positions, meetings and norms (the c-invariants)
    okl &= bool((Sa['xa'] == Sb['xa']).all() and (Sa['xb'] == Sb['xb']).all() and (Sa['nmeet'] == Sb['nmeet']).all() and (Sa['na'] == Sb['na']).all())
RES['F']['lemma_no_meeting_then_frozen_checked_on_3000_pairs_600_ticks'] = okl
log(f"lemma on sample: {okl}")

# F from other start pixels: box {-3..3}^4, 30 pairs of each product +-1, all phases
box = np.array(np.meshgrid(*[np.arange(-3, 4)] * 4, indexing='ij')).reshape(4, -1).T
RES['F_box'] = {}
for prod in (-1, 1):
    cand = np.nonzero(PR0 == prod)[0]; pick = rng.choice(cand, 30, replace=False)
    for eps in (1, -1):
        life = Counter(); alive = 0; uni = True; longest = None; ex_alive = []; by_S = Counter()
        for ph in range(4):
            X = np.repeat(box, 30, 0); pa = np.tile(pick, len(box))
            S = run_F(Ra[pa], Rb[pa], X, ph, eps, False)
            nm = S['nmeet'].reshape(len(box), 30)
            uni &= bool((nm == nm[:, :1]).all())
            life.update(nm[:, 0].tolist())
            al = S['last'].reshape(len(box), 30)[:, 0] == 600
            alive += int(al.sum())
            for xx in box[al][:6]:
                ex_alive.append(dict(x0=xx.tolist(), phase=ph, T0=int(xx.sum()), q0=int(qM(xx))))
            if prod == -1:
                # hop history of the survivors: net motion per 4 ticks
                sel = np.nonzero(al)[0]
                d = (S['xa'].reshape(len(box), 30, 4)[sel, 0] - box[sel])
                by_S.update(map(tuple, d.tolist()))
        RES['F_box'][f"product={prod},e={eps:+d}"] = dict(starts=int(len(box) * 4), same_for_all_30_pairs=uni, meetings_distribution=dict(sorted(life.items())),
                                                        still_meeting_at_tick_600=alive, examples_alive=ex_alive[:12],
                                                        displacement_after_600_ticks_of_survivors={str(k): v for k, v in by_S.most_common(12)})
        log(f"F box prod={prod} e={eps:+d}: universal {uni}; meetings {dict(sorted(life.items()))}; alive at 600: {alive}; disp {by_S.most_common(6)}")
save('pairs', RES)
log('pairs done')
