"""Run 1971: the first atom's 14 lowest states on the net, sorted by the net's mirrors, exported for drawing.
Digits (numpy, scipy). Run 1933's atom, imported unchanged. Writes out.txt (printed) and atom.json."""
import sys, os, json, math, base64
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'run1933'))
import numpy as np
from scipy.sparse.linalg import LinearOperator, eigsh
import run as A                      # sims/run1933/run.py

L, aB, m, K, RCUT = 64, 4.0, math.pi / 4, 14, 16.0
RDRAW = 32.0          # second pass: the second shell is wide (mean radius 18 to 20 links); drawn out to the box's half width
g = math.pi / (math.tan(m) * aB)
S = A.setup(L, g, m); M = len(S['V'])
mv = lambda p: A.H0(S, p) + S['V'] * p
op = LinearOperator((M, M), matvec=mv, dtype=float)
rng = np.random.default_rng(1)
ev, vec = eigsh(op, k=K, which='SA', tol=1e-10, ncv=70, maxiter=20000, v0=rng.normal(size=M))
o = np.argsort(ev); ev, vec = ev[o], vec[:, o]
E1c = -math.tan(m) * (g / math.pi) ** 2 / 2
ref = json.load(open(os.path.join(HERE, '..', 'run1933', 'res_L64_a4.json')))
refE = sorted(e for l in ref['levels'] for e in l['E_all'])[:K]
print('P1 levels against run 1933 (L = 64, a_B = 4): largest difference', max(abs(a - b) for a, b in zip(ev, refE)))

c = lambda a: np.where(a <= L // 2, a, a - L)
X, Y, Z = c(S['xs']).astype(int), c(S['ys']).astype(int), c(S['zs']).astype(int)
key = {(x % L, y % L, z % L): i for i, (x, y, z) in enumerate(zip(S['xs'], S['ys'], S['zs']))}
def perm(f): return np.array([key[tuple(int(v) % L for v in f(x, y, z))] for x, y, z in zip(S['xs'], S['ys'], S['zs'])])
PX, PY, PZ = perm(lambda x, y, z: (-x, y, z)), perm(lambda x, y, z: (x, -y, z)), perm(lambda x, y, z: (x, y, -z))
PS = perm(lambda x, y, z: (y, x, z))                                   # swaps x and y

# clusters of equal energy; inside each, the common eigenvectors of the three mirrors (and of the swap, for the two d states with +++)
clusters = []
for i, e in enumerate(ev):
    if clusters and abs(e - ev[clusters[-1][-1]]) < 3e-6: clusters[-1].append(i)
    else: clusters.append([i])
states = []
for cl in clusters:
    V = vec[:, cl]
    G = sum(w * (V.T @ V[P]) for w, P in ((1.0, PX), (2.0, PY), (4.0, PZ), (0.37, PS)))
    G = (G + G.T) / 2
    _, U = np.linalg.eigh(G)
    V = V @ U
    for j in range(V.shape[1]):
        v = V[:, j]; v = v / np.linalg.norm(v)
        sg = tuple(int(round(float(v @ v[P]))) for P in (PX, PY, PZ))
        sw = float(v @ v[PS])
        states.append(dict(E=float(ev[cl[0]]), v=v, sg=sg, sw=sw))
def name(st, shell):
    minus = [a for a, s in zip('xyz', st['sg']) if s < 0]
    if len(minus) == 0: return None
    if len(minus) == 1: return f'{shell}p_{minus[0]}'
    return f'{shell}d_{"".join(minus)}'
# shells by energy: 1 | 4 | 9
order = sorted(range(len(states)), key=lambda i: states[i]['E'])
shells = [order[:1], order[1:5], order[5:14]]
out = []
for n, sh in enumerate(shells, 1):
    plus = [i for i in sh if states[i]['sg'] == (1, 1, 1)]
    for i in sh:
        nm = name(states[i], n)
        if nm is None:
            if n < 3: nm = f'{n}s'
            else:
                # three states with +++ in shell 3: the s state is the lowest alone; the two d states are degenerate
                Es = sorted(states[k]['E'] for k in plus)
                iso = [k for k in plus if all(abs(states[k]['E'] - states[q]['E']) > 3e-6 for q in plus if q != k)]
                nm = '3s' if i in iso else ('3d_x2-y2' if states[i]['sw'] < 0 else '3d_z2')
        states[i]['name'] = nm; states[i]['n'] = n
        out.append(i)
print('P2 shells and mirror signs (x, y, z):')
for n, sh in enumerate(shells, 1):
    print('  shell', n, ':', [(states[i]['name'], states[i]['sg'], round(states[i]['E'] / E1c, 4)) for i in sh])
print('   counts by number of minus signs:', [[sum(1 for i in sh if list(states[i]['sg']).count(-1) == k) for k in range(4)] for sh in shells])
byname = {states[i]['name']: states[i] for i in out}
d = lambda a, b, W: float(byname[a]['v'] @ (W * byname[b]['v']))
print('P3 <2p_z|z|1s> =', d('2p_z', '1s', Z), '  <2s|z|1s> =', d('2s', '1s', Z), '  <2p_x|z|1s> =', d('2p_x', '1s', Z), '  in units of a_B:', d('2p_z', '1s', Z) / aB)
R = np.sqrt(X.astype(float) ** 2 + Y ** 2 + Z ** 2); keep = R <= RCUT
print('P4 norm kept within', RCUT, 'links:', {states[i]['name']: round(float((states[i]['v'][keep] ** 2).sum()), 4) for i in out})
dE = byname['2p_z']['E'] - byname['1s']['E']
print('P5 E(2p) - E(1s) =', dE, ' period', 2 * math.pi / dE, 'ticks;  E(2s) - E(1s) =', byname['2s']['E'] - byname['1s']['E'])
print('   levels in units of the continuum ground level:', {states[i]['name']: round(states[i]['E'] / E1c, 4) for i in out})
print('   mean radius <r> in links:', {states[i]['name']: round(float(states[i]['v'] ** 2 @ R), 2) for i in out})

# export for the page: shells 1 and 2 only (the third is box-limited at L = 64: run 1933 needed 192), within RDRAW,
# and only the places with all coordinates even (half of the places), each amplitude as a signed byte
keepR = R <= RDRAW
print('P4, second pass: norm within', RDRAW, 'links:', {states[i]['name']: round(float((states[i]['v'][keepR] ** 2).sum()), 4) for i in out if states[i]['n'] < 3})
keep = keepR & (X % 2 == 0)
out = [i for i in out if states[i]['n'] < 3]
sites = np.stack([X[keep], Y[keep], Z[keep]], 1).astype(np.int8)
exp = dict(L=L, aB=aB, m=m, g=g, E1c=E1c, rcut=RDRAW, nsites=int(keep.sum()), sites=base64.b64encode(sites.tobytes()).decode(), states=[])
for i in out:
    st = states[i]; v = st['v'][keep]; sc = float(np.abs(v).max())
    q = np.round(v / sc * 127).astype(np.int8)
    exp['states'].append(dict(name=st['name'], n=st['n'], E=st['E'], EoverE1=st['E'] / E1c, scale=sc, kept=float((st['v'][keepR] ** 2).sum()),
                              r=float(st['v'] ** 2 @ R), amp=base64.b64encode(q.tobytes()).decode()))
json.dump(exp, open(os.path.join(HERE, 'atom.json'), 'w'))
print('exported', exp['nsites'], 'sites,', len(exp['states']), 'states;', os.path.getsize(os.path.join(HERE, 'atom.json')), 'bytes')
