"""Post-processing of results.json (exact integers/fractions). Writes analysis.json."""
import json
from fractions import Fraction as Fr
R = json.load(open('results.json'))
def counts(fresh, T):
    W = 2; out = []
    for n in range(T + 1):
        G = (W + 1) // 2 if fresh else W // 2
        out.append(G); W = 3 * G + (0 if fresh else W - 2 * G)
    return out
A = {}
for k, v in R['W_b'].items():
    fresh = k.startswith('b2'); gc = counts(fresh, 38); A[k] = {}
    A[k]['gates_layer38'] = gc[38]
    # forward cone share of last layer
    A[k]['fwd_last_layer_share'] = {n: str(Fr(x[-1], gc[38])) for n, x in v['forward'].items()}
    # bubble total over whole graph to T for observer first, mid, last at T=38
    for ob in ('first', 'last', 'rand0'):
        o = v['by_T']['38'][ob]
        A[k]['bubble38_' + ob] = dict(total=o['total'], whole=o['whole_total'], share=float(Fr(o['total'], o['whole_total'])),
                                       widest=o['widest_layers'], max_width=o['max_width'], n_whole_layers=len(o['whole_layers']),
                                       share_at_layers={s: str(Fr(o['per_layer'][s], gc[s])) for s in (10, 20, 24, 26, 30, 34, 38)})
    t = v['totals_by_T']['first']
    A[k]['ratio_windows_first'] = {f'{a}->{b}': (t[b] / t[a]) ** (1 / (b - a)) for a, b in ((10, 14), (14, 20), (20, 26), (26, 32), (32, 38)) if t[a]}
    A[k]['whole_ratio_windows'] = {f'{a}->{b}': (sum(gc[:b + 1]) / sum(gc[:a + 1])) ** (1 / (b - a)) for a, b in ((10, 14), (14, 20), (20, 26), (26, 32), (32, 38))}
    A[k]['last_layers_by_d'] = {ob: R['W_b'][k]['by_T']['38'][ob]['per_layer'][::-1][:8] for ob in ('first',)}
for k in ('a1', 'a2', 'a3', 'a4'):
    d = R['W_a'][k]; A[k] = {}
    f = d['forward']
    A[k]['fwd_last_layer_share'] = {L: {n: str(Fr(x[-1], 1 << int(L))) for n, x in fl.items()} for L, fl in f.items()}
    for T in d['by_T']:
        pass
    o = d['by_T'][max(d['by_T'], key=int)]
    for ob in ('first', 'rand0', 'rand1'):
        oo = o[ob]; T = len(oo['per_layer']) - 1
        A[k]['bubble_T%d_%s' % (T, ob)] = dict(total=oo['total'], max=oo['max_width'], widest=oo['widest_layers'][:3] + (['...'] if len(oo['widest_layers']) > 3 else []),
                                               whole_layers=oo['whole_layers'], share_layer_T_minus_5=str(Fr(oo['per_layer'][T - 5], 1 << (T - 5))))
# a4 growth per layer of random totals
t = R['W_a']['a4']['totals_by_T']['random25_summary']
A['a4']['median_growth_per_layer'] = {'16->24': (t['24']['total_median'] / t['16']['total_median']) ** (1 / 8),
                                       '24->30': (t['30']['total_median'] / t['24']['total_median']) ** (1 / 6),
                                       '30->36': (t['36']['total_median'] / t['30']['total_median']) ** (1 / 6)}
json.dump(A, open('analysis.json', 'w'), indent=1)
for k in A: print(k, json.dumps(A[k])[:1500]); print()
