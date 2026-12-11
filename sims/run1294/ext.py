# run 1294 extension: the two growing graphs that do not collapse (D, fd=2, layer 0 'not'), deeper layers, sampled starts (fixed seed)
import sys, os, json
sys.argv = ['x']
src = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'run.py')).read()
cut = src.index("res['iv'] = {}")
exec(src[:cut].replace("res = {}", "res = {}"), globals())
import numpy as np
out = {}
for variant, far_kind in (('D', 'antipode'), ('D', 'random'), ('D', 'bitrev')):
    for L in (8, 10, 12):
        inp, idx = layers_net(L, variant, far_kind, 'not', 2, seed=1)
        n = len(inp); D = 2; rng = np.random.default_rng(11)
        sums = np.zeros(L); found = 0; lens = set()
        mm = [[1, 0] for _ in range(L)]
        for s in range(60):
            st = rng.integers(0, 2, size=(n, D)).astype(np.uint8)
            cyc, t0, ok = sim_cycle(inp, st, 20000)
            if not ok: continue
            found += 1; lens.add(len(cyc)); sh = cyc.mean(axis=0)
            for k in range(L):
                gs = list(range(idx[k], idx[k] + 2 ** k)); sums[k] += sh[gs].mean()
        key = f'{variant}_{far_kind}_L{L}'
        out[key] = dict(found=found, of=60, cycle_lengths=sorted(lens), mean_share_by_layer=[round(float(sums[k] / max(found, 1)), 4) for k in range(L)])
        print(key, out[key], flush=True)
json.dump(out, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'results_ext.json'), 'w'), indent=1)
