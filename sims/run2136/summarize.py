"""run2136: tables from res_N*_s*.json (means over seeds; the spread over seeds in brackets where it matters)."""
import json, glob, re
import numpy as np

HERE = '<local-path>'
R = {}
for f in glob.glob(f'{HERE}/res_N*_s*.json'):
    o = json.load(open(f)); R.setdefault(o['N'], []).append(o)
Ns = sorted(R)
L = []
def p(s=''):
    L.append(s)
def m(xs):
    xs = [x for x in xs if x is not None]
    return float(np.mean(xs)) if xs else float('nan')
def last(o):
    return o['snapshots'][str(max(int(k) for k in o['snapshots']))] if isinstance(next(iter(o['snapshots'])), str) else o['snapshots'][max(o['snapshots'])]
def snap(o, which='end'):
    ks = sorted(int(k) for k in o['snapshots'])
    k = ks[-1] if which == 'end' else ks[0]
    return o['snapshots'][str(k)]

p('## A. Repeats and eligibility by lag (mean over seeds)')
p('| N | seeds | ticks run | meetings/χ/tick | roots in use | repeat obs | cond. null | naive null | elig lag 1 | lag 2 | lag 3 | lag 4-10 | lag 11-60 | never met | all pairs |')
p('|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|')
for N in Ns:
    os_ = R[N]
    def el(o, ks):
        e = o['repeats']['eligibility_by_lag']; v = [e[str(k)] for k in ks if str(k) in e]
        return m(v) if v else None
    p(f"| {N} | {len(os_)} | {', '.join(str(o['T_run']) for o in os_)} | {m([o['meetings_per_chi_tick_late'] for o in os_]):.3f} | "
      f"{m([o['distinct_roots_late'] for o in os_]):.0f} | {m([o['repeats']['repeat_ever_observed'] for o in os_]):.4f} | "
      f"{m([o['repeats']['repeat_ever_conditional_null'] for o in os_]):.4f} | {m([o['repeats']['repeat_ever_naive_null'] for o in os_]):.4f} | "
      f"{m([el(o,[1]) for o in os_]):.3f} | {m([el(o,[2]) for o in os_]):.3f} | {m([el(o,[3]) for o in os_]):.3f} | "
      f"{m([el(o,range(4,11)) for o in os_]):.3f} | {m([el(o,range(11,61)) for o in os_]):.3f} | "
      f"{m([o['repeats']['eligibility_never_met'] for o in os_]):.3f} | {m([o['repeats']['eligibility_all'] for o in os_]):.3f} |")
p()
p('Lag of repeats (meetings whose pair last met k ticks before), seed 1, first lags:')
for N in Ns:
    lo = R[N][0]['repeats']['lag_of_repeats']
    p(f"- N = {N}: " + ', '.join(f"{k}: {lo[k]}" for k in sorted(lo, key=int)[:8]))
p()
p('## B. Dimension of the history graph (end snapshot, mean over seeds)')
for g in ('lam0.9', 'lam0.5', 'lam1.0', 'win8', 'win4'):
    p(f'### {g}: spectral dimension d_s(s) (return probability of the lazy walk)')
    p('| N | s=2 | 4 | 8 | 16 | 32 | P(32)·N | spectral gap |' + (' mean degree | ball r=1 | 2 | 3 | 4 |' if g.startswith('win') else ''))
    p('|---|---|---|---|---|---|---|---|' + ('---|---|---|---|---|' if g.startswith('win') else ''))
    for N in Ns:
        ss = [snap(o)['spectral'][g] for o in R[N]]
        row = f"| {N} | " + ' | '.join(f"{m([s['ds'].get(str(k)) for s in ss]):.2f}" for k in (2, 4, 8, 16, 32))
        row += f" | {m([s['P']['32'] * N for s in ss]):.2f} | {m([s['gap'] for s in ss]):.3f} |"
        if g.startswith('win'):
            row += f" {m([s['mean_degree'] for s in ss]):.2f} | " + ' | '.join(f"{m([s['ball'][str(r)] for s in ss]):.1f}" for r in (1, 2, 3, 4)) + ' |'
        p(row)
    p()
p('### Stationarity: d_s(8) at mid-run against the end (lam0.9 / win8)')
p('| N | lam0.9 mid | lam0.9 end | win8 mid | win8 end |')
p('|---|---|---|---|---|')
for N in Ns:
    p(f"| {N} | {m([snap(o,'mid')['spectral']['lam0.9']['ds'].get('8') for o in R[N]]):.2f} | {m([snap(o)['spectral']['lam0.9']['ds'].get('8') for o in R[N]]):.2f} | "
      f"{m([snap(o,'mid')['spectral']['win8']['ds'].get('8') for o in R[N]]):.2f} | {m([snap(o)['spectral']['win8']['ds'].get('8') for o in R[N]]):.2f} |")
p()
p('### MM on the event net (first <= 20 000 events; medians by interval size n; mean over seeds)')
p('| N | ticks used | n 20-60 | 60-200 | 200-800 | >800 |')
p('|---|---|---|---|---|---|')
for N in Ns:
    cells = []
    for lo in (20, 60, 200, 800):
        v = [r['median_d'] for o in R[N] for r in o['event_net']['mm'] if r['n_range'][0] == lo]
        cells.append(f"{m(v):.2f}" if v else '—')
    p(f"| {N} | {m([o['event_net']['ticks_used'] for o in R[N]]):.0f} | " + ' | '.join(cells) + ' |')
p()
p('## C. Balance: last eight partners in the 3D MDS embedding (end snapshot, mean over seeds)')
p('| N | metric | 3D share | count | partners D1/D2/D3/D4 | 8 random χ | 8 nearest χ | share D1,D2 < 0.1 (partners / random) |')
p('|---|---|---|---|---|---|---|---|')
for N in Ns:
    for g in ('lam0.9', 'lam0.5', 'lam1.0', 'win8'):
        bs = [snap(o)['balance'][g] for o in R[N] if snap(o)['balance'][g]['count']]
        if not bs:
            p(f'| {N} | {g} | — | 0 | — | — | — | — |'); continue
        f4 = lambda key: '/'.join(f"{m([b[key][k] for b in bs if b.get(key)]):.2f}" for k in range(4))
        p(f"| {N} | {g} | {m([b['mds_top3_share'] for b in bs]):.2f} | {m([b['count'] for b in bs]):.0f} | {f4('mean')} | {f4('null_mean')} | "
          f"{f4('nearest8_mean')} | {m([b['share_D12_below_0p1'] for b in bs]):.3f} / {m([b['null_share_D12_below_0p1'] for b in bs]):.3f} |")
p()
p('## D. Light')
p('| N | idle χ-ticks share | spells (length: count), seed 1 | idle χ-links (event net) | gap 2: share empty, longest chain | gap 3 | corr(idleness, mean dist) lam0.9 / win8 |')
p('|---|---|---|---|---|---|---|')
for N in Ns:
    os_ = R[N]
    idle = m([1 - 2 * o['meetings_per_chi_tick_late'] for o in os_])
    sp = os_[0]['idle_spells']; sps = ', '.join(f"{k}: {sp[k]}" for k in sorted(sp, key=int)[:6])
    def lg(o, g):
        for r in o['event_net']['light']:
            if r['gap'] == g:
                return r
    g2 = [lg(o, 2) for o in os_]; g3 = [lg(o, 3) for o in os_]
    f = lambda gg: (f"{m([r['share_empty'] for r in gg if r]):.2f}, {m([r['mean_longest_chain'] for r in gg if r]):.2f} (n={sum(r['n'] for r in gg if r)})"
                    if any(gg) else '—')
    p(f"| {N} | {idle:.3f} | {sps} | {m([o['event_net']['idle_links'] for o in os_]):.0f} | {f(g2)} | {f(g3)} | "
      f"{m([snap(o)['light_history']['lam0.9']['corr_idle_meandist'] for o in os_]):.2f} / {m([snap(o)['light_history']['win8']['corr_idle_meandist'] for o in os_]):.2f} |")
p()
p('## E. Pauli, as reformulated (end snapshot, sums over seeds)')
p('| N | like pairs (equal+opp.) | by own meeting | by other route | from start | met last tick | ever met (like) | ever met (all pairs) | other routes: both met thirds / one |')
p('|---|---|---|---|---|---|---|---|---|')
for N in Ns:
    os_ = R[N]
    tot = lambda key: sum(snap(o)['pauli'][c][key] for o in os_ for c in ('equal', 'opposite'))
    lp = tot('pairs')
    orr = {}
    for o in os_:
        for k, v in o['other_route'].items():
            orr[k] = orr.get(k, 0) + v
    p(f"| {N} | {lp} | {tot('by_own_meeting') / max(lp,1):.3f} | {tot('by_other_route') / max(lp,1):.3f} | {tot('from_start') / max(lp,1):.3f} | "
      f"{tot('met_last_tick') / max(lp,1):.3f} | {tot('ever_met') / max(lp,1):.3f} | {m([snap(o)['pauli']['ever_met_all'] for o in os_]):.3f} | "
      f"{orr.get('11',0)} / {orr.get('10',0)} |")
p()
for g in ('lam0.5', 'lam0.9', 'lam1.0', 'win8'):
    p(f'### History distance by class, {g} (mean over seeds; rank = mean percentile among all pairs, 0 = nearest)')
    p('| N | all: min / median | equal: mean (rank) | opposite | meetable (±1) | orthogonal | like by own meeting: mean / min | like by other route: mean / min | like: min | like in nearest 1% |')
    p('|---|---|---|---|---|---|---|---|---|---|')
    for N in Ns:
        cs = [snap(o)['distances'][g]['classes'] for o in R[N]]
        f = lambda c: f"{m([x[c]['mean'] for x in cs]):.2f} ({m([x[c]['mean_rank_pct'] for x in cs]):.2f})"
        likemin = m([min(v for v in (x['equal']['min'], x['opposite']['min']) if v is not None) for x in cs
                     if x['equal']['min'] is not None or x['opposite']['min'] is not None])
        near = m([np.average([x[c]['share_in_nearest_1pct'] or 0 for c in ('equal', 'opposite')],
                             weights=[x[c]['finite'] + 1e-9 for c in ('equal', 'opposite')]) for x in cs])
        p(f"| {N} | {m([x['_all']['min'] for x in cs]):.2f} / {m([x['_all']['median'] for x in cs]):.2f} | {f('equal')} | {f('opposite')} | {f('meet')} | {f('orth')} | "
          f"{m([x['like_by_own_meeting']['mean'] for x in cs]):.2f} / {m([x['like_by_own_meeting']['min'] for x in cs]):.2f} | "
          f"{m([x['like_by_other_route']['mean'] for x in cs]):.2f} / {m([x['like_by_other_route']['min'] for x in cs]):.2f} | {likemin:.2f} | {near:.3f} |")
    p()
txt = '\n'.join(L)
open(f'{HERE}/tables.md', 'w').write(txt)
print(txt)
