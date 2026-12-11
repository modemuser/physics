"""H-006: is the day a symmetry of the walk at E12, or a relabelling?
E12's lattice = E8 (simple-root coordinates, Cartan form) + four links n_1..n_4 with Gram 1 - J, orthogonal to E8
(CRY-831, CRY-832). The four days of CRY-552: D_j x = x - <x,b> d_j + <x,d_j> b - 15 <x,d_j> d_j, d_j = -n_j,
b = -(1,0,0,3,0,2,0,1) in E8 simple-root coordinates (b.b = 30). The walk's hops: the 960 roots n_j + e (CRY-832).
Exact integers."""
import sys, json, itertools
sys.path.insert(0, '<local-path>')
import numpy as np
from tower import e8
A8 = np.array(e8.CARTAN, dtype=np.int64)
G = np.zeros((12, 12), dtype=np.int64)
G[:8, :8] = A8
G[8:, 8:] = 1 - np.ones((4, 4), dtype=np.int64) - np.eye(4, dtype=np.int64) + np.eye(4, dtype=np.int64)  # placeholder
G[8:, 8:] = np.ones((4, 4), dtype=np.int64) - np.ones((4, 4), dtype=np.int64)
for j in range(4):
    for k in range(4):
        G[8+j, 8+k] = 0 if j == k else -1
print('link Gram:\n', G[8:, 8:], '\neigenvalues', np.round(np.linalg.eigvalsh(G[8:, 8:].astype(float)), 9))
def ip(u, v): return int(u@G@v)
def vec(e=None, c=None):
    v = np.zeros(12, dtype=np.int64)
    if e is not None: v[:8] = e
    if c is not None: v[8:] = c
    return v
n = [vec(c=[1 if k == j else 0 for k in range(4)]) for j in range(4)]
b = vec(e=[-1, 0, 0, -3, 0, -2, 0, -1])
print('b.b =', ip(b, b), ' n_j . b =', [ip(nj, b) for nj in n])
def day(j):
    dj = -n[j]
    M = np.zeros((12, 12), dtype=np.int64)
    for i in range(12):
        x = np.zeros(12, dtype=np.int64); x[i] = 1
        y = x - ip(x, b)*dj + ip(x, dj)*b - 15*ip(x, dj)*dj
        M[:, i] = y
    return M
D = [day(j) for j in range(4)]
out = {}
for j, M in enumerate(D):
    iso = bool((M.T@G@M == G).all()); det = int(round(np.linalg.det(M.astype(float))))
    links = {k: (M@n[k]).tolist() for k in range(4)}
    out[f'D{j+1}'] = dict(isometry=iso, det=det, image_of_links={f'n{k+1}': links[k] for k in range(4)})
print({k: (v['isometry'], v['det']) for k, v in out.items()})
# what D_1 does to the links and to E8
M = D[0]
for k in range(4):
    img = M@n[k]
    print(f'D1 n{k+1} =', 'E8 part', img[:8].tolist(), ' link part', img[8:].tolist())
e_ex = vec(e=e8.ROOTS[100])
print('D1 e (an E8 root) = E8 part', (M@e_ex)[:8].tolist(), ' link part', (M@e_ex)[8:].tolist(), ' e.b =', ip(e_ex, b))
# the hop set
R8 = [np.array(r, dtype=np.int64) for r in e8.ROOTS]
H = [vec(e=r) + n[j] for j in range(4) for r in R8]
Hset = {tuple(h) for h in H}
assert len(Hset) == 960 and all(ip(h, h) == 2 for h in H)
for j, Mj in enumerate(D):
    kept = sum(1 for h in H if tuple(Mj@h) in Hset)
    keptpm = sum(1 for h in H if tuple(Mj@h) in Hset or tuple(-(Mj@h)) in Hset)
    imgs_links = sorted({tuple((Mj@h)[8:]) for h in H})
    out[f'D{j+1}']['hops_kept'] = kept; out[f'D{j+1}']['hops_kept_up_to_sign'] = keptpm
    out[f'D{j+1}']['link_parts_of_images'] = len(imgs_links)
    print(f'D{j+1}: hops mapped to hops: {kept} of 960 (up to sign {keptpm}); distinct link parts among images {len(imgs_links)}')
# which hops are kept by D1: those on link 1 with e.b = 0?
kept1 = [h for h in H if tuple(D[0]@h) in Hset]
print('hops kept by D1: on links', sorted({int(np.argmax(h[8:])) + 1 for h in kept1}), ' with e.b values', sorted({ip(vec(e=h[:8]), b) for h in kept1}))
out['D1_kept_hops'] = dict(count=len(kept1), links=sorted({int(np.argmax(h[8:])) + 1 for h in kept1}), eb=sorted({ip(vec(e=h[:8]), b) for h in kept1}))
# the stabiliser argument: pairs of hops with inner product -3 (also with the backward hops -H)
Hpm = H + [-h for h in H]
sums = set(); cnt = 0
Harr = np.array(Hpm); Gr = Harr@G@Harr.T
idx = np.argwhere(Gr == -3)
for i, k in idx:
    sums.add(tuple(Harr[i] + Harr[k]))
print('inner products between hops (H and -H):', sorted(set(Gr.flatten().tolist())))
print('sums of pairs with inner product -3:', len(sums), 'distinct; E8 parts all zero:', all(all(x == 0 for x in s[:8]) for s in sums),
      '; link parts:', sorted({s[8:] for s in sums}))
rank = np.linalg.matrix_rank(np.array(sorted(sums), dtype=float))
print('their span has rank', rank)
out['stabiliser_argument'] = dict(innerproducts=sorted(set(Gr.flatten().tolist())), n_sums=len(sums), sums_in_link_span=all(all(x == 0 for x in s[:8]) for s in sums), rank=int(rank),
    reading='any isometry that keeps the hop set (with or without the backward hops) permutes these sums, so keeps the span M of the links, hence keeps E8 = M-perp: it is a direct sum of an isometry of E8 and one of M.')
# a day composed with anything that fixes E8 or M cannot help: D_j mixes, so D_j is not in the stabiliser.
# The day's E8 shift as a translation: on hops with e.b = k it adds k n_j (and 15 n_j + b to the other links' hops)
# Also: the reflections that do keep the hop set: W(E8) (fix links) and the reflections in n_j - n_k (permute links)
s = []
for j, k in itertools.combinations(range(4), 2):
    r = n[j] - n[k]
    Mr = np.zeros((12, 12), dtype=np.int64)
    for i in range(12):
        x = np.zeros(12, dtype=np.int64); x[i] = 1
        Mr[:, i] = x - ip(x, r)*r
    s.append(all(tuple(Mr@h) in Hset for h in H))
print('reflections in n_j - n_k keep the hop set:', s, ' (norm of n_j - n_k:', ip(n[0]-n[1], n[0]-n[1]), ')')
out['link_swaps_keep_hops'] = s
json.dump(out, open('<local-path>', 'w'), indent=1, default=int)
