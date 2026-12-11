"""run2136: the history of meetings is the state -- locality from who met whom (BRIEF.md).

Rule: run 2133's X2 (reflection exchange), no bodies, synchronized clocks. Things are chi: E8 roots, exact integers
(src/python/physics/e8.py). Each tick a random maximal matching: chi taken in random order, each picks uniformly among the free chi
whose product with it is +-1; then a -> s_b(a) = a - <a,b> b, b -> s_a(b), both from the old values. Start as run 2133:
N/2 random roots with their opposites (repetition above 120 roots). Every meeting is logged
(tick, event, chi_a, chi_b, link_root_a, link_root_b, product) and is an event with links to the two chi's last events.

Measures (all on the logged history):
 1. repeats: per meeting, was the partner met before (ever / k ticks ago); against two nulls: the naive mean field
    (partner uniform over all N-1 chi) and the exact conditional null (partner uniform over the free eligible chi at
    the moment of choice, which IS the rule, so observed = expected in expectation: a check); and the eligibility of a
    pair by the lag since its last meeting (the only place locality could enter).
 2. history graph: weight w_ab(t) = sum_{s in H_ab} lam^(t-s), lam = 1, 0.9, 0.5; edge length -ln(w / w_max)
    (w_max = sum_{s<=t} lam^(t-s), so lengths are >= 0; the run's normalisation of the brief's -ln w); distance =
    shortest chain. Also the window graph of the last L ticks (hop count). Spectral dimension from the lazy random
    walk's return probability; ball growth on the window graph; Myrheim-Meyer on the event net (truncated to
    <= 20 000 events, run 2133's code).
 3. balance: classical MDS (multidimensional scaling) into 3D of each history distance; each chi's last eight
    partners as directions from the chi; design defects D_1..D_4 (run 2133's definition); null: eight random chi.
 4. light: idle spells; idle chi-links in the event net (interval empty? longest chain); idle chi's history distance.
 5. Pauli, reformulated by the coordinator: among pairs now in equal or opposite states, how many got there by
    meeting each other; and are like (blocked) pairs nearer or farther in the history than unblocked ones.
"""
import sys, json, time, os, math, argparse
import numpy as np
sys.path.insert(0, '<local-path>')
import analyse as A2133          # causal, longest, mm_dim, bits_to_idx, legendre (no writes on import)
from net import P, REFL, NEG     # E8 products and reflections, exact integers (run 2133)
from scipy.sparse.csgraph import shortest_path
from scipy.sparse import csr_matrix

HERE = '<local-path>'
LAMS = (1.0, 0.9, 0.5)
WINDOWS = (4, 8)


def progress(key, info):
    fn = f'{HERE}/progress.json'
    try:
        d = json.load(open(fn))
    except Exception:
        d = {'started': time.time(), 'nets': {}}
    d['nets'][key] = info
    d['now'] = time.time()
    tmp = f'{fn}.{os.getpid()}.tmp'
    json.dump(d, open(tmp, 'w'), indent=1)
    os.replace(tmp, fn)
    try:
        dashboard(d)
    except Exception:
        pass


def dashboard(d):
    rows = []
    for k, v in sorted(d['nets'].items(), key=lambda kv: (int(kv[0].split('_')[0][1:]), kv[0])):
        rows.append('<tr><td>%s</td><td>%s</td><td>%s</td><td>%s</td></tr>' % (
            k, v.get('stage', ''), v.get('tick', ''), ', '.join(f'{a}={b}' for a, b in v.items() if a not in ('stage', 'tick'))))
    el = (d['now'] - d['started']) / 60
    html = ("<!doctype html><meta http-equiv=refresh content=15><title>run2136</title>"
            "<style>body{font:14px system-ui;margin:2em}td,th{padding:2px 10px;text-align:left}</style>"
            "<h2>run2136: the history of meetings is the state</h2>"
            f"<p>elapsed {el:.1f} min{' — done' if d.get('done') else ''}</p>"
            "<table><tr><th>net</th><th>stage</th><th>tick</th><th>info</th></tr>" + ''.join(rows) + "</table>")
    if d.get('summary'):
        html += '<h3>summary</h3><pre>' + d['summary'] + '</pre>'
    open(f'{HERE}/dashboard.html', 'w').write(html)


def grow(N, seed, T, key):
    rng = np.random.default_rng(seed)
    starts = rng.choice(240, size=N // 2, replace=N // 2 > 120)
    root = np.array([x for r in starts for x in (r, NEG[r])], dtype=np.int64)
    ev_tick = [0] * N; ev_par = [()] * N
    last = list(range(N)); chi_events = [[i] for i in range(N)]
    log = []
    lastmeet = np.full((N, N), -1, dtype=np.int32)
    W = {lam: np.zeros((N, N)) for lam in LAMS}
    met = np.zeros((N, N), dtype=bool)
    # like-pair origin: 0 not like, 1 like from the start, 2 made like by their own meeting, 3 made like otherwise
    absP = np.abs(P[root][:, root]); np.fill_diagonal(absP, 0)
    origin = np.where(absP == 2, 1, 0).astype(np.int8)
    like_since = np.where(absP == 2, 0, -1).astype(np.int32)
    other_route = {}                 # how pairs became like by other routes: (a met?, b met?) counts
    rep = dict(meetings=0, obs_ever=0, naive_ever=0.0, cond_ever=0.0, lag_obs={}, by_lag_elig={}, by_lag_tot={},
               never_elig=0, never_tot=0)
    idle = np.zeros(N, dtype=np.int64); spell = np.zeros(N, dtype=np.int64); spells = {}
    idle_recent = []                 # unmatched flags per tick (last 20 kept)
    per_tick = []
    snaps = {}
    t0 = time.time()
    IU = np.triu_indices(N, 1)
    for t in range(1, T + 1):
        Pm = P[root][:, root]
        elig = np.abs(Pm) == 1
        # eligibility by lag since last meeting (upper triangle)
        lm = lastmeet[IU]; el = elig[IU]
        lag = np.where(lm >= 0, t - lm, 0)
        lagc = np.minimum(lag, 60)
        tot = np.bincount(lagc[lm >= 0], minlength=61); eg = np.bincount(lagc[(lm >= 0) & el], minlength=61)
        for k in np.nonzero(tot)[0]:
            rep['by_lag_tot'][int(k)] = rep['by_lag_tot'].get(int(k), 0) + int(tot[k])
            rep['by_lag_elig'][int(k)] = rep['by_lag_elig'].get(int(k), 0) + int(eg[k])
        rep['never_tot'] += int((lm < 0).sum()); rep['never_elig'] += int(((lm < 0) & el).sum())
        # matching
        free = np.ones(N, dtype=bool)
        matched = np.zeros(N, dtype=bool)
        pairs = []
        for a in rng.permutation(N):
            if not free[a]:
                continue
            free[a] = False
            cand = np.nonzero(elig[a] & free)[0]
            if len(cand) == 0:
                continue
            b = int(cand[rng.integers(len(cand))])
            free[b] = False
            matched[a] = matched[b] = True
            pairs.append((int(a), b))
            rep['meetings'] += 1
            rep['obs_ever'] += int(met[a, b])
            rep['cond_ever'] += float(met[a, cand].mean())
            rep['naive_ever'] += float(met[a].sum()) / (N - 1)
            if lastmeet[a, b] >= 0:
                k = int(min(t - lastmeet[a, b], 60)); rep['lag_obs'][k] = rep['lag_obs'].get(k, 0) + 1
        # idle bookkeeping
        un = ~matched                # unmatched (idle) this tick
        idle += un
        for i in np.nonzero(~un & (spell > 0))[0]:
            spells[int(spell[i])] = spells.get(int(spell[i]), 0) + 1
        spell = np.where(un, spell + 1, 0)
        idle_recent.append(un); idle_recent = idle_recent[-20:]
        # apply X2
        newroot = root.copy()
        M = np.zeros((N, N))
        for a, b in pairs:
            ra, rb = int(root[a]), int(root[b]); p = int(P[ra, rb])
            e = len(ev_tick); ev_tick.append(t); ev_par.append(tuple(sorted({last[a], last[b]})))
            la = rb if p == -1 else int(NEG[rb]); lb = ra if p == -1 else int(NEG[ra])
            newroot[a] = REFL[ra, rb]; newroot[b] = REFL[rb, ra]
            last[a] = e; last[b] = e; chi_events[a].append(e); chi_events[b].append(e)
            log.append((t, e, a, b, la, lb, p))
            lastmeet[a, b] = lastmeet[b, a] = t; met[a, b] = met[b, a] = True
            M[a, b] = M[b, a] = 1
        for lam in LAMS:
            W[lam] *= lam; W[lam] += M
        # like-pair origin
        absN = np.abs(P[newroot][:, newroot]); np.fill_diagonal(absN, 0)
        likeN = absN == 2; likeO = np.abs(Pm) == 2; np.fill_diagonal(likeO, False)
        new = likeN & ~likeO
        origin[~likeN] = 0; like_since[~likeN] = -1
        origin[new] = 3; like_since[new] = t
        mt = np.zeros(N, dtype=bool)
        for a, b in pairs:
            origin[a, b] = origin[b, a] = 2; mt[a] = mt[b] = True
        nz = np.argwhere(np.triu(new & ~(M > 0), 1))
        for a, b in nz:
            k = (bool(mt[a]), bool(mt[b])); k = '%d%d' % (max(k), min(k))
            other_route[k] = other_route.get(k, 0) + 1
        root = newroot
        per_tick.append(dict(t=t, meetings=len(pairs), distinct_roots=int(len(set(root.tolist()))),
                             like_pairs=int(np.triu(likeN, 1).sum())))
        if t in (T // 2, T):
            snaps[t] = snapshot(N, t, root, origin, like_since, lastmeet, met, W, log, idle_recent, rng)
        if t % 10 == 0:
            progress(key, dict(stage='grow', tick=t, of=T, meetings=len(pairs), secs=round(time.time() - t0, 1)))
        if not pairs and t > 5 and per_tick[-2]['meetings'] == 0:
            # frozen: no pair can meet and nothing changes any more
            snaps[t] = snapshot(N, t, root, origin, like_since, lastmeet, met, W, log, idle_recent, rng)
            break
    G = dict(ev_tick=ev_tick, ev_par=ev_par, chi_events=chi_events, log=log)
    return dict(G=G, rep=rep, idle=idle.tolist(), spells=spells, per_tick=per_tick, snaps=snaps,
                other_route=other_route, grow_secs=time.time() - t0, T_run=t)


# ---------- history-graph measures ----------
def distances(N, t, W, lastmeet):
    out = {}
    for lam in LAMS:
        wmax = t if lam == 1.0 else (1 - lam ** t) / (1 - lam)
        w = W[lam]
        Lw = np.where(w > 0, -np.log(np.maximum(w, 1e-300) / wmax), 0.0)
        Lw[(w > 0) & (Lw <= 0)] = 1e-9
        out[f'lam{lam}'] = shortest_path(csr_matrix(Lw), directed=False)
    for L in WINDOWS:
        A = ((lastmeet > t - L) & (lastmeet >= 0)).astype(float)
        out[f'win{L}'] = shortest_path(csr_matrix(A), directed=False, unweighted=True)
    return out


def spectral(Wmat, steps=(1, 2, 4, 8, 16, 32, 64)):
    """Lazy walk return probability P(s) = (1/N) tr ((I + D^-1 W)/2)^s; d_s = -2 dlnP/dln s (log-centred)."""
    deg = Wmat.sum(1); ok = deg > 0
    Wm = Wmat[ok][:, ok]; d = deg[ok]
    S = Wm / np.sqrt(np.outer(d, d))
    mu = (1 + np.linalg.eigvalsh(S)) / 2
    n = len(mu)
    Ps = {s: float(np.sum(mu ** s) / n) for s in steps}
    ds = {}
    ss = list(steps)
    for i in range(1, len(ss) - 1):
        s0, s1 = ss[i - 1], ss[i + 1]
        ds[ss[i]] = float(-2 * (math.log(Ps[s1]) - math.log(Ps[s0])) / (math.log(s1) - math.log(s0)))
    return dict(P=Ps, ds=ds, floor=1.0 / n, gap=float(1 - sorted(mu)[-2]) if n > 1 else None)


def mds3(D):
    D = np.where(np.isfinite(D), D, np.nanmax(D[np.isfinite(D)]) * 1.5)
    n = len(D); J = np.eye(n) - 1.0 / n
    B = -0.5 * J @ (D ** 2) @ J
    ev, V = np.linalg.eigh(B)
    idx = np.argsort(ev)[::-1]
    ev = ev[idx]; V = V[:, idx]
    pos = V[:, :3] * np.sqrt(np.maximum(ev[:3], 0))
    posev = ev[ev > 0]
    return pos, float(ev[:3].sum() / posev.sum()) if posev.sum() > 0 else None


def defects(vs):
    u = np.array([v / np.linalg.norm(v) for v in vs])
    G = np.clip(u @ u.T, -1, 1)
    return [math.sqrt(max(0.0, A2133.legendre(k, G).mean())) for k in (1, 2, 3, 4)]


def snapshot(N, t, root, origin, like_since, lastmeet, met, W, log, idle_recent, rng):
    s = {}
    iu = np.triu_indices(N, 1)
    Pm = P[root][:, root][iu]
    cls = np.select([Pm == 2, Pm == -2, Pm == 0, np.abs(Pm) == 1], ['equal', 'opposite', 'orth', 'meet'], 'x')
    og = origin[iu]
    # Pauli, reformulated
    pa = {}
    for c in ('equal', 'opposite'):
        m = cls == c
        n = int(m.sum())
        pa[c] = dict(pairs=n,
                     by_own_meeting=int((m & (og == 2)).sum()), by_other_route=int((m & (og == 3)).sum()),
                     from_start=int((m & (og == 1)).sum()),
                     ever_met=int((m & met[iu]).sum()),
                     met_last_tick=int((m & (lastmeet[iu] == t)).sum()))
    pa['all_pairs'] = int(len(Pm)); pa['ever_met_all'] = float(met[iu].mean())
    s['pauli'] = pa
    s['class_counts'] = {c: int((cls == c).sum()) for c in ('equal', 'opposite', 'orth', 'meet')}
    # distances
    Ds = distances(N, t, W, lastmeet)
    dist = {}
    for name, D in Ds.items():
        d = D[iu]
        fin = np.isfinite(d)
        q01 = float(np.percentile(d[fin], 1)) if fin.any() else None
        dsort = np.sort(d[fin])
        row = {'_all': dict(n=int(fin.sum()), min=float(dsort[0]) if len(dsort) else None,
                            p01=q01, median=float(np.median(dsort)) if len(dsort) else None)}
        for c in ('equal', 'opposite', 'orth', 'meet'):
            m = (cls == c)
            mf = m & fin
            row[c] = dict(n=int(m.sum()), finite=int(mf.sum()),
                          mean=float(d[mf].mean()) if mf.any() else None,
                          min=float(d[mf].min()) if mf.any() else None,
                          share_in_nearest_1pct=float((d[mf] <= q01).mean()) if mf.any() and q01 is not None else None,
                          mean_rank_pct=float(np.mean(np.searchsorted(dsort, d[mf]) / len(dsort))) if mf.any() else None)
        for o, lab in ((2, 'like_by_own_meeting'), (3, 'like_by_other_route'), (1, 'like_from_start')):
            m = (og == o) & fin
            row[lab] = dict(n=int(((og == o)).sum()), mean=float(d[m].mean()) if m.any() else None,
                            min=float(d[m].min()) if m.any() else None)
        # unblocked pairs that are not adjacent now: equal/opposite vs meet vs orth with no own-meeting origin
        dist[name] = dict(classes=row, all_mean=float(d[fin].mean()) if fin.any() else None,
                          share_finite=float(fin.mean()), diameter=float(d[fin].max()) if fin.any() else None)
    s['distances'] = dist
    # spectral dimension and ball growth
    spec = {}
    for lam in (0.9, 0.5, 1.0):
        spec[f'lam{lam}'] = spectral(W[lam])
    for L in WINDOWS:
        A = ((lastmeet > t - L) & (lastmeet >= 0)).astype(float)
        spec[f'win{L}'] = spectral(A)
        D = Ds[f'win{L}']
        spec[f'win{L}']['ball'] = {r: float(np.mean((D <= r).sum(1))) for r in range(0, 7)}
        spec[f'win{L}']['mean_degree'] = float(A.sum(1).mean())
    s['spectral'] = spec
    # balance: MDS into 3D, last eight partners
    partners = {}
    for (tt, e, a, b, la, lb, p) in log:
        partners.setdefault(a, []).append(b); partners.setdefault(b, []).append(a)
    bal = {}
    for name in ('lam0.9', 'lam0.5', 'lam1.0', 'win8'):
        pos, share3 = mds3(Ds[name])
        Dd, Dn, Dk = [], [], []
        for c, ps in partners.items():
            if len(ps) < 8:
                continue
            vs = [pos[q] - pos[c] for q in ps[-8:]]
            if min(np.linalg.norm(v) for v in vs) < 1e-9:
                continue
            Dd.append(defects(vs))
            others = rng.choice([x for x in range(N) if x != c], 8, replace=False)
            vn = [pos[q] - pos[c] for q in others]
            if min(np.linalg.norm(v) for v in vn) > 1e-9:
                Dn.append(defects(vn))
            dd = np.linalg.norm(pos - pos[c], axis=1); dd[c] = np.inf
            nn = np.argsort(dd)[:8]
            vk = [pos[q] - pos[c] for q in nn]
            if min(np.linalg.norm(v) for v in vk) > 1e-9:
                Dk.append(defects(vk))
            if len(Dd) >= 600:
                break
        Dd = np.array(Dd); Dn = np.array(Dn); Dk = np.array(Dk)
        bal[name] = dict(mds_top3_share=share3, count=len(Dd),
                         mean=Dd.mean(0).tolist() if len(Dd) else None,
                         null_mean=Dn.mean(0).tolist() if len(Dn) else None,
                         nearest8_mean=Dk.mean(0).tolist() if len(Dk) else None,
                         share_D123_below_0p1=float(((Dd[:, :3] < 0.1).all(1)).mean()) if len(Dd) else None,
                         share_D12_below_0p1=float(((Dd[:, :2] < 0.1).all(1)).mean()) if len(Dd) else None,
                         null_share_D12_below_0p1=float(((Dn[:, :2] < 0.1).all(1)).mean()) if len(Dn) else None)
    s['balance'] = bal
    # light, history side: recent idleness against mean history distance
    idl = np.array(idle_recent).sum(0)
    lt = {}
    for name in ('lam0.9', 'lam0.5', 'win8'):
        D = Ds[name].copy(); np.fill_diagonal(D, np.nan)
        D[~np.isfinite(D)] = np.nan
        md = np.nanmean(D, 1)
        ok = np.isfinite(md)
        r = float(np.corrcoef(idl[ok], md[ok])[0, 1]) if ok.sum() > 2 and idl[ok].std() > 0 and md[ok].std() > 0 else None
        lt[name] = dict(corr_idle_meandist=r, idle_mean=float(idl.mean()), idle_max=int(idl.max()),
                        meandist_idlest=float(md[ok][np.argmax(idl[ok])]) if ok.any() else None,
                        meandist_mean=float(np.nanmean(md)))
    s['light_history'] = lt
    return s


def event_net_measures(G, rng, max_events=20000, n_samples=300, mm_cap=2500, light_samples=800):
    ev_tick = G['ev_tick']
    n = min(len(ev_tick), max_events)
    Tcut = ev_tick[n - 1] - 1 if len(ev_tick) > max_events else ev_tick[-1]
    n = sum(1 for x in ev_tick if x <= Tcut)
    H = dict(ev_tick=ev_tick[:n], ev_par=G['ev_par'][:n])
    anc, desc, kids = A2133.causal(H)
    et = np.array(H['ev_tick']); nbytes = (n + 7) // 8
    by_tick = {}
    for e, t in enumerate(et):
        by_tick.setdefault(int(t), []).append(e)
    T = int(et.max())
    mm = []; tries = 0
    while len(mm) < n_samples and tries < n_samples * 60 and T >= 3:
        tries += 1
        dt = int(rng.integers(2, max(3, min(T - 1, 40)) + 1))
        ty = int(rng.integers(dt, T + 1))
        if ty - dt < 1 or ty not in by_tick or (ty - dt) not in by_tick:
            continue
        y = int(rng.choice(by_tick[ty])); x = int(rng.choice(by_tick[ty - dt]))
        if not (anc[y] >> x) & 1:
            continue
        I = anc[y] & desc[x]; sz = I.bit_count()
        if sz > mm_cap or sz + 2 < 20:
            continue
        idx = A2133.bits_to_idx(I, nbytes)
        Rin = sum((anc[int(z)] & I).bit_count() for z in idx)
        nt = sz + 2; r = (Rin + 2 * sz + 1) / (nt * (nt - 1) / 2)
        mm.append((nt, A2133.mm_dim(r)))
    bins = [(20, 60), (60, 200), (200, 800), (800, 100000)]
    mmt = [dict(n_range=[lo, hi], count=len(v), median_d=float(np.median(v)))
           for lo, hi in bins for v in [[d for nn, d in mm if lo <= nn < hi]] if v]
    # light: idle chi-links in the event net
    long_ = []
    for evs in G['chi_events']:
        evs = [e for e in evs if e < n]
        for e1, e2 in zip(evs[:-1], evs[1:]):
            g = int(et[e2] - et[e1])
            if g >= 2 and et[e1] > 0:
                long_.append((e1, e2, g))
    lt = {}
    for i in rng.permutation(len(long_))[:light_samples]:
        e1, e2, g = long_[i]
        I = anc[e2] & desc[e1]; sz = I.bit_count()
        Lc = 1 if sz == 0 else (A2133.longest(e1, e2, A2133.bits_to_idx(I, nbytes), H['ev_par']) if sz <= mm_cap else None)
        d = lt.setdefault(min(g, 8), dict(n=0, empty=0, L=[]))
        d['n'] += 1; d['empty'] += int(sz == 0)
        if Lc is not None:
            d['L'].append(Lc)
    light = [dict(gap=k, n=v['n'], share_empty=v['empty'] / v['n'], mean_longest_chain=float(np.mean(v['L'])) if v['L'] else None)
             for k, v in sorted(lt.items())]
    return dict(events_used=n, ticks_used=int(Tcut), mm=mmt, idle_links=len(long_), light=light)


def summarize_rep(rep):
    m = max(rep['meetings'], 1)
    lags = sorted(rep['by_lag_tot'])
    return dict(meetings=rep['meetings'],
                repeat_ever_observed=rep['obs_ever'] / m, repeat_ever_conditional_null=rep['cond_ever'] / m,
                repeat_ever_naive_null=rep['naive_ever'] / m,
                lag_of_repeats={k: rep['lag_obs'][k] for k in sorted(rep['lag_obs'])},
                eligibility_by_lag={k: rep['by_lag_elig'][k] / rep['by_lag_tot'][k] for k in lags},
                eligibility_never_met=rep['never_elig'] / max(rep['never_tot'], 1),
                eligibility_all=(sum(rep['by_lag_elig'].values()) + rep['never_elig']) /
                                max(sum(rep['by_lag_tot'].values()) + rep['never_tot'], 1))


def run_one(N, seed, T, event_net=True):
    key = f'N{N}_s{seed}'
    progress(key, dict(stage='start', tick=0))
    R = grow(N, seed, T, key)
    out = dict(N=N, seed=seed, T=T, T_run=R['T_run'], grow_secs=round(R['grow_secs'], 1))
    out['repeats'] = summarize_rep(R['rep'])
    out['per_tick_tail'] = R['per_tick'][-5:]
    out['meetings_per_chi_tick_late'] = float(np.mean([p['meetings'] for p in R['per_tick'][len(R['per_tick']) // 2:]]) / N)
    out['distinct_roots_late'] = R['per_tick'][-1]['distinct_roots']
    out['idle_spells'] = {int(k): v for k, v in sorted(R['spells'].items())}
    out['other_route'] = R['other_route']
    out['snapshots'] = {int(k): v for k, v in R['snaps'].items()}
    if event_net:
        progress(key, dict(stage='event net', tick=R['T_run']))
        t0 = time.time()
        out['event_net'] = event_net_measures(R['G'], np.random.default_rng(seed + 100))
        out['event_net_secs'] = round(time.time() - t0, 1)
    out['log_len'] = len(R['G']['log'])
    np.save(f'{HERE}/log_{key}.npy', np.array(R['G']['log'], dtype=np.int32))
    json.dump(out, open(f'{HERE}/res_{key}.json', 'w'), indent=1, default=float)
    progress(key, dict(stage='done', tick=R['T_run'], secs=out['grow_secs'],
                       repeat_obs=round(out['repeats']['repeat_ever_observed'], 3),
                       repeat_naive=round(out['repeats']['repeat_ever_naive_null'], 3)))
    return out


if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('--N', type=int, nargs='+', default=[16, 32, 64, 128])
    ap.add_argument('--seeds', type=int, nargs='+', default=[1])
    ap.add_argument('--T', type=int, default=100)
    ap.add_argument('--no_event_net', action='store_true')
    a = ap.parse_args()
    for N in a.N:
        for s in a.seeds:
            t0 = time.time()
            o = run_one(N, s, a.T, event_net=not a.no_event_net)
            print(N, s, 'grow', o['grow_secs'], 's, total', round(time.time() - t0, 1), 's',
                  'repeat obs/cond/naive', round(o['repeats']['repeat_ever_observed'], 4),
                  round(o['repeats']['repeat_ever_conditional_null'], 4), round(o['repeats']['repeat_ever_naive_null'], 4),
                  flush=True)
