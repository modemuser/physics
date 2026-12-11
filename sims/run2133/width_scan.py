"""run2133: the Myrheim-Meyer peak against the number of chi (X2, no bodies): is the ~4 at 512 chi a size effect?"""
import json, time, numpy as np
from net import grow
from analyse import measure
out = {}
for roots, mx, mt in ((32, 8000, 400), (128, 15000, 200), (512, 30000, 100)):
    t0 = time.time()
    G = grow('X2', roots, 0, 11, mx, mt, f'width_{2*roots}')
    r = measure(G, f'width_{2*roots}', np.random.default_rng(211), n_samples=400, mm_cap=6000, light_samples=300)
    out[2 * roots] = dict(events=r['events'], ticks=r['ticks'], mm=r['mm'], size_by_L=r['size_by_L'],
                          meetings_last=r['per_tick'][-1]['meetings'], secs=round(time.time() - t0, 1))
    print(2 * roots, 'chi:', r['events'], 'events', r['ticks'], 'ticks', [(m['n_range'], m['count'], round(m['median_d'], 2)) for m in r['mm']], round(time.time() - t0, 1), 's', flush=True)
json.dump(out, open('width_scan.json', 'w'), indent=1, default=float)
