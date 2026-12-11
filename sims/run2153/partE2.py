"""run2153 part E, extra (written after partE.py's output): which relative pixels a pair on two places visits under the
plain hop: nought, a link, a difference of two links, or something else."""
from common import *
S8 = np.load(os.path.join(HERE, 'sets.npy')).tolist()
H, six0 = S8[0][:5], S8[0][5:]
BITW = (R @ C8 @ TH); E4 = np.eye(4, dtype=np.int64)
def path(r, ticks):
    x = np.zeros(4, dtype=np.int64); out = [tuple(x.tolist())]
    for t in range(ticks):
        r = int(WPERM[r]); x[t % 4] += BITW[r]; out.append(tuple(x.tolist()))
    return out
def kind(v):
    v = np.array(v); nz = sorted(v[v != 0].tolist())
    if not nz: return 'nought'
    if nz in ([1], [-1]): return 'a link (+ or -)'
    if nz == [-1, 1]: return 'a difference of two links'
    return 'other: ' + str(nz)
out = {}
for name, pp in (('within five', [(a, b) for a in H for b in H if a != b]), ('within three', [(a, b) for a in six0 for b in six0 if a != b])):
    per = 20 if name == 'within five' else 12
    rows = []
    for a, b in pp:
        p = path(sub(a, b), per)
        rows.append({'mover': R[sub(a, b)].tolist(), 'bits_of_one_period': [int(BITW[r]) for r in [int(WPERM[x]) for x in orbit(sub(a, b))]],
                     'visited': cnt(kind(v) for v in set(p)), 'ticks_spent': cnt(kind(v) for v in p[:-1]), 'path': [list(v) for v in p]})
    out[name] = {'period': per, 'by_set_of_kinds_visited': cnt(str(sorted(r['visited'].items())) for r in rows), 'examples': rows[:2] + rows[-1:]}
    log(name, out[name]['by_set_of_kinds_visited'])
    for r in rows[:3]: log('  ', r['bits_of_one_period'], r['ticks_spent'], r['path'])
save('E_extra', out)
# do the 12-tick loops of the six period-3 movers pass through run 2150's six holding offsets?
Koff = [(0, 1, -1, 0), (0, -1, 1, 0), (1, 0, -1, 1), (-1, 0, 1, -1), (1, -1, 0, 1), (-1, 1, 0, -1)]
vis = {}
for a in six0:
    for b in six0:
        if a != b:
            p = set(path(sub(a, b), 12)); vis[str(R[sub(a, b)].tolist())] = [list(k) for k in Koff if k in p]
allv = {tuple(k) for v in vis.values() for k in v}
vis5 = collections.Counter()
for a in H:
    for b in H:
        if a != b: vis5[len([k for k in Koff if k in set(path(sub(a, b), 20))])] += 1
ex = {'K_offsets_on_the_loop_of_each_period3_mover': vis, 'all_six_K_offsets_occur': len(allv) == 6,
      'K_offsets_on_loops_of_period5_movers (how many offsets: movers)': {str(k): v for k, v in sorted(vis5.items())}}
log(ex); save('E_extra2', ex)
