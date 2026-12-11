"""Run 1260, W5: on the walk cos E = cos m cos k, the phase gathered along a packet's path a tick,
E - k v (v = dE/dk), against m*sqrt(1-v^2) (the root) and m*(1-v^2) (the product); relative misses
as m, k shrink together (s halves). Also the observer-tick form. mpmath, 40 digits."""
import json, mpmath as mp
mp.mp.dps = 40
out = []
for M, K in [(1, 1), (1, 2), (2, 1), (1, 0.3)]:
    for s in [mp.mpf('0.2'), mp.mpf('0.1'), mp.mpf('0.05'), mp.mpf('0.025')]:
        m, k = M * s, K * s
        E = mp.acos(mp.cos(m) * mp.cos(k))
        v = mp.cos(m) * mp.sin(k) / mp.sin(E)
        path = E - k * v
        out.append({'M': M, 'K': K, 's': float(s), 'v': float(v),
                    'rel_miss_root': float(path / (m * mp.sqrt(1 - v**2)) - 1),
                    'rel_miss_product': float(path / (m * (1 - v**2)) - 1),
                    'path_over_m_tau_where_tau_from_v': float(path / (m * mp.sqrt(1 - v**2)))})
for r in out: print(r)
json.dump(out, open('<local-path>', 'w'), indent=1)
q = mp.mpf('0.37'); phi = -mp.log(q)/2
print('q-form check', q/(1+q)**2 - 1/(4*mp.cosh(phi)**2))
