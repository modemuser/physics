"""run2152, pairs (tasks 1, 2, 4, 6): all 57,600 ordered pairs, each variant; exact integers.
Geometry 'link': a pixel is a point of the link lattice Z^4; the four link phases are one case there (a cyclic
relabelling of the links; checked on one variant).  Geometry 'plate': layout (ii) of run 2139, phases 0 and 1
(phases 2, 3 are 0, 1 with the plate's two axes exchanged; checked on one variant)."""
from physics.engine import *
from collections import Counter
RES = {}
A0, B0 = np.meshgrid(np.arange(240), np.arange(240), indexing='ij')
A0, B0 = A0.ravel(), B0.ravel()
PR0 = PR[A0, B0]
NLINK = np.eye(4, dtype=np.int64)


def run(var, plus1='own', e=1, geom='link', phase=0, off=(0, 0, 0, 0), nt=600, sel=None, multi='V0'):
    a0 = A0 if sel is None else A0[sel]; b0 = B0 if sel is None else B0[sel]
    N = len(a0)
    ia = np.stack([a0, b0], 1); x = np.zeros((N, 2, 4), np.int64); x[:, 1] = np.array(off)
    fa = ia.copy(); fx = x.copy()
    proj = (lambda d: d) if geom == 'link' else (lambda d: d @ LAY2)
    d0 = proj(x[:, 0] - x[:, 1]); c0 = x[:, 0] + x[:, 1]
    nmeet = np.zeros(N, np.int64); first = np.zeros(N, np.int64); last = np.zeros(N, np.int64); streak = np.zeros(N, np.int64)
    ret = np.zeros(N, np.int64); cdisp = np.zeros((N, 4), np.int64); meets_at_ret = np.zeros(N, np.int64)
    sep_free = np.ones(N, bool); kd = np.ones(N, bool); kds = np.ones(N, bool); kss = np.ones(N, bool)
    kcd = np.ones(N, bool); kcs = np.ones(N, bool); kE = np.ones(N, bool); kf = np.ones(N, bool)
    E0 = COUNTS[ia[:, 0], 0] + COUNTS[ia[:, 1], 0]; f0 = DAYSUM[ia[:, 0]] + DAYSUM[ia[:, 1]]
    cd0 = np.abs(SIGMA[ia[:, 0]] - SIGMA[ia[:, 1]]); cs0 = np.abs(SIGMA[ia[:, 0]] + SIGMA[ia[:, 1]])
    maxsep = np.zeros(N, np.int64); sep_half = None
    for t in range(nt):
        ia, x, m = step(ia, x, t, var, plus1, multi, e, geom, None, phase)
        fa, fx, _ = step(fa, fx, t, 'free', phase=phase)
        mm = m[:, 0]
        nmeet += mm; first[(first == 0) & mm] = t + 1; last[mm] = t + 1; streak = np.where(mm, streak + 1, 0)
        s = sep(x, geom); maxsep = np.maximum(maxsep, s)
        sep_free &= (proj(x[:, 0] - x[:, 1]) == proj(fx[:, 0] - fx[:, 1])).all(1) | (proj(x[:, 0] - x[:, 1]) == -proj(fx[:, 0] - fx[:, 1])).all(1)
        dn = R[ia[:, 0]] - R[ia[:, 1]]; df = R[fa[:, 0]] - R[fa[:, 1]]
        sn = R[ia[:, 0]] + R[ia[:, 1]]; sf = R[fa[:, 0]] + R[fa[:, 1]]
        e1 = (dn == df).all(1); kd &= e1; kds &= e1 | (dn == -df).all(1); kss &= (sn == sf).all(1) | (sn == -sf).all(1)
        kcd &= np.abs(SIGMA[ia[:, 0]] - SIGMA[ia[:, 1]]) == cd0; kcs &= np.abs(SIGMA[ia[:, 0]] + SIGMA[ia[:, 1]]) == cs0
        kE &= COUNTS[ia[:, 0], 0] + COUNTS[ia[:, 1], 0] == E0; kf &= DAYSUM[ia[:, 0]] + DAYSUM[ia[:, 1]] == f0
        if t + 1 == nt // 2:
            sep_half = s.copy()
        if (t + 1) % 4 == 0:
            d = proj(x[:, 0] - x[:, 1])
            same = ((ia[:, 0] == a0) & (ia[:, 1] == b0) & (d == d0).all(1)) | ((ia[:, 0] == b0) & (ia[:, 1] == a0) & (d == -d0).all(1))
            new = (ret == 0) & same
            ret[new] = t + 1; cdisp[new] = (x[:, 0] + x[:, 1] - c0)[new]; meets_at_ret[new] = nmeet[new]
    dT = (x.sum((1, 2)) - fx.sum((1, 2)))
    return dict(N=N, a0=a0, b0=b0, nmeet=nmeet, first=first, last=last, streak=streak, ret=ret, cdisp=cdisp, meets_at_ret=meets_at_ret,
                sep_free=sep_free, kd=kd, kds=kds, kss=kss, kcd=kcd, kcs=kcs, kE=kE, kf=kf, maxsep=maxsep, sep_half=sep_half,
                sep_end=sep(x, geom), dT=dT, nt=nt, ia=ia, x=x)


def classify(S):
    nt = S['nt']
    bound = S['streak'] >= 60
    cls = np.full(S['N'], 'undecided', dtype=object)
    parted = (S['last'] <= nt - 300) & (S['sep_end'] > S['sep_half']) & (S['sep_end'] > 40)
    cls[parted] = 'parted'
    cls[S['ret'] > 0] = 'returned'
    cls[bound & (S['nmeet'] == nt)] = 'bound_from_the_start'
    cls[bound & (S['nmeet'] < nt)] = 'captured'
    return cls


def cnt(v):
    u, c = np.unique(np.asarray(v), return_counts=True)
    return {str(a): int(b) for a, b in zip(u.tolist(), c.tolist())}


def summarize(S, cls, e):
    out = dict(starts=int(S['N']), ticks=int(S['nt']))
    for prod in (-2, -1, 0, 1, 2):
        m = PR[S['a0'], S['b0']] == prod
        if not m.any():
            continue
        o = dict(starts=int(m.sum()), outcome=cnt(cls[m]), with_a_meeting=int((S['nmeet'][m] > 0).sum()),
                 separation_is_the_free_pairs_at_every_tick=int(S['sep_free'][m].sum()),
                 kept_a_minus_b_as_the_free_pair=int(S['kd'][m].sum()), kept_a_minus_b_up_to_sign=int(S['kds'][m].sum()),
                 kept_a_plus_b_up_to_sign=int(S['kss'][m].sum()), kept_abs_class_difference=int(S['kcd'][m].sum()),
                 kept_abs_class_sum=int(S['kcs'][m].sum()), kept_E_sum=int(S['kE'][m].sum()), kept_day_sum_sum=int(S['kf'][m].sum()))
        mt = m & (S['nmeet'] > 0)
        if mt.any():
            o['of_those_with_a_meeting'] = dict(outcome=cnt(cls[mt]), kept_E_sum=int(S['kE'][mt].sum()), kept_day_sum_sum=int(S['kf'][mt].sum()),
                                                kept_abs_class_difference=int(S['kcd'][mt].sum()), kept_abs_class_sum=int(S['kcs'][mt].sum()),
                                                separation_free=int(S['sep_free'][mt].sum()),
                                                T_gain_over_free_equals_2e_meetings=int((S['dT'][mt] == 2 * e * S['nmeet'][mt]).sum()),
                                                by_classes={k: cnt(cls[mt][np.array([f"{min(a,b)},{max(a,b)}" for a, b in zip(SIGMA[S['a0'][mt]], SIGMA[S['b0'][mt]])]) == k])
                                                            for k in sorted(set(f"{min(a,b)},{max(a,b)}" for a, b in zip(SIGMA[S['a0'][mt]], SIGMA[S['b0'][mt]])))})
        cap = m & (cls == 'captured')
        if cap.any():
            ct = S['nt'] - S['streak'][cap] + 1
            o['captured_at_tick'] = dict(min=int(ct.min()), median=int(np.median(ct)), max=int(ct.max()),
                                         by_60=cnt((ct - 1) // 60 * 60))
        rm = m & (cls == 'returned') & (S['meets_at_ret'] > 0)
        if rm.any():
            P = S['ret'][rm]; cd = S['cdisp'][rm]
            sp2 = cd @ SPACE2; T = cd.sum(1)
            speed = np.sqrt((sp2 ** 2).sum(1)) / (4 * P)          # of the centre; light is 0.5
            trav = (sp2 != 0).any(1)
            o['returned_with_meetings'] = dict(starts=int(rm.sum()), period=cnt(P), meetings_a_period=cnt(S['meets_at_ret'][rm]),
                                               centre_travels_in_space=int(trav.sum()), centre_back_in_space=int((~trav).sum()),
                                               centre_speed_in_space_light_is_0p5=cnt(np.round(speed, 4)),
                                               T_of_the_two_per_tick=cnt(np.round(T / P, 4)),
                                               max_separation=cnt(S['maxsep'][rm]))
            k = np.nonzero(rm)[0][np.argsort(-speed)[:3]]
            o['returned_with_meetings']['fastest_examples'] = [dict(a=int(S['a0'][i]), b=int(S['b0'][i]), period=int(S['ret'][i]),
                                                                  centre_disp_links=S['cdisp'][i].tolist(), meetings=int(S['meets_at_ret'][i])) for i in k]
        bd = m & ((cls == 'captured') | (cls == 'bound_from_the_start'))
        if bd.any():
            # motion of a bound pair over the last 60 ticks is read in bound_motion() below
            o['bound_total'] = int(bd.sum())
        out[str(prod)] = o
    return out


def full(name, var, plus1='own', e=1, geom='link', phase=0, off=(0, 0, 0, 0), nt=600):
    S = run(var, plus1, e, geom, phase, off, nt)
    cls = classify(S)
    und = np.nonzero(cls == 'undecided')[0]
    n_und = len(und)
    if n_und:
        S2 = run(var, plus1, e, geom, phase, off, 2400, sel=und)
        c2 = classify(S2)
        cls[und] = c2
        for k in ('nmeet', 'first', 'last', 'streak', 'ret', 'cdisp', 'meets_at_ret', 'sep_free', 'kd', 'kds', 'kss', 'kcd', 'kcs', 'kE', 'kf', 'maxsep', 'dT'):
            S[k][und] = S2[k]
        # note: dT and nmeet of these are over 2400 ticks; the relation dT = 2 e nmeet is tick-count free
    o = summarize(S, cls, e)
    o['undecided_at_600_run_to_2400'] = int(n_und); o['undecided_at_2400'] = int((cls == 'undecided').sum())
    o['all'] = cnt(cls)
    RES[name] = o
    line = ' | '.join(f"{p}: {o[p]['outcome']}" for p in ('-1', '1', '0') if p in o)
    log(f"{name}: {line} ; undecided600 {n_und} -> {o['undecided_at_2400']}")
    return S, cls


# ---- same pixel, link lattice ------------------------------------------------------------------------------------
KEEP = {}
for var in ('A', 'Ap', 'B'):
    for plus1 in ('own', 'one'):
        if var == 'Ap' and plus1 == 'one':
            continue
        KEEP[(var, plus1)] = full(f"link,same pixel,{var},{plus1},e=+1", var, plus1)
# the bound pair's motion (B): displacement of a bound-from-the-start pair
S, cls = KEEP[('B', 'own')]
b = cls == 'bound_from_the_start'
RES['B_bound_pair_position_after_600_ticks'] = dict(x_a=cnt([str(v) for v in S['x'][b, 0].tolist()]), same_pixel=int((S['x'][b, 0] == S['x'][b, 1]).all(1).sum()),
                                                   note='e = +1: one link a tick in turn, T + 1 a tick, space back every 4 ticks')
log(f"B bound pairs at 600: {RES['B_bound_pair_position_after_600_ticks']}")
# sign e and the phase symmetry (shorter)
for var in ('A', 'B'):
    full(f"link,same pixel,{var},own,e=-1,300 ticks", var, 'own', e=-1, nt=300)
S1 = run('A', 'own', 1, 'link', 1, nt=240); S0 = run('A', 'own', 1, 'link', 0, nt=240)
RES['phase_symmetry_link_A_own_240_ticks'] = dict(same_meetings=bool((S0['nmeet'] == S1['nmeet']).all()), same_return=bool((S0['ret'] == S1['ret']).all()),
                                                 same_separation=bool((S0['sep_end'] == S1['sep_end']).all()),
                                                 x_is_the_cyclic_shift=bool((np.roll(S0['x'], 1, axis=2) == S1['x']).all()))
log(f"phase symmetry: {RES['phase_symmetry_link_A_own_240_ticks']}")
save('pairs_link_same', RES)

# ---- neighbour starts, link lattice (b one link from a) ----------------------------------------------------------
for i in range(4):
    full(f"link,b at n{i+1},B,own,e=+1", 'B', 'own', off=NLINK[i])
full("link,b at n1,B,one,e=+1", 'B', 'one', off=NLINK[0])
full("link,b at n1,A,own,e=+1", 'A', 'own', off=NLINK[0])
full("link,b at n2,A,own,e=+1", 'A', 'own', off=NLINK[1])
save('pairs', RES)

# ---- the plate, layout (ii) ---------------------------------------------------------------------------------------
for ph in (0, 1):
    for var in ('A', 'B'):
        full(f"plate ii,same pixel,{var},own,phase {ph}", var, 'own', geom='plate', phase=ph)
    full(f"plate ii,b at +e1,B,own,phase {ph}", 'B', 'own', geom='plate', phase=ph, off=NLINK[0])
    full(f"plate ii,b at +e2,B,own,phase {ph}", 'B', 'own', geom='plate', phase=ph, off=NLINK[2])
full("plate ii,same pixel,A,one,phase 0", 'A', 'one', geom='plate')
full("plate ii,same pixel,B,one,phase 0", 'B', 'one', geom='plate')
Sp2 = run('B', 'own', 1, 'plate', 2, nt=240); Sp0 = run('B', 'own', 1, 'plate', 0, nt=240)
RES['phase_symmetry_plate_B_own_240_ticks_phase2_vs_0'] = dict(same_meetings=bool((Sp0['nmeet'] == Sp2['nmeet']).all()), same_separation=bool((Sp0['sep_end'] == Sp2['sep_end']).all()))
log(f"plate phase 2 vs 0: {RES['phase_symmetry_plate_B_own_240_ticks_phase2_vs_0']}")
save('pairs', RES)
log('pairs done')
