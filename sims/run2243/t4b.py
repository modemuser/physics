# T4b: scan two meetings (angles mu, nu at any two seams, or both at one) for a Wilson pattern: all seven corner classes
# heavier than the k = 0 cone. Reports the best ratio min(corner mass) / origin mass and the corner masses at mu = -nu = pi/4.
import sys, json, itertools, numpy as np
sys.path.insert(0, '<local-path>')
import importlib.util
spec = importlib.util.spec_from_file_location('t4', '<local-path>')
src = open('<local-path>').read().split("# sanity")[0]
ns = {}; exec(src, ns)
factors, Mm = ns['factors'], ns['Mm']
classes = [(0,0,0),(0,0,2),(0,1,1),(0,1,3),(1,0,1),(1,0,3),(1,1,0),(1,1,2)]
def masses(s1, s2, mu, nu):
    out = []
    for c in classes:
        fs = factors(np.pi*np.array(c, float)); W = np.eye(16)
        for i, X in enumerate(fs):
            if i == s1: W = W @ Mm(mu)
            if i == s2: W = W @ Mm(nu)
            W = W @ X
        out.append(float(np.min(np.abs(np.angle(np.linalg.eigvals(W))))))
    return out
rng = np.random.default_rng(2)
best = (0, None)
allrows = []
for s1, s2 in itertools.combinations_with_replacement(range(5), 2):
    for _ in range(150):
        mu, nu = rng.uniform(-np.pi/2, np.pi/2, 2)
        ms = masses(s1, s2, mu, nu)
        o = ms[0]; cmin = min(ms[1:])
        r = cmin/max(o, 1e-12)
        allrows.append((s1, s2, mu, nu, o, cmin))
        if o > 1e-3 and r > best[0]: best = (r, (s1, s2, round(mu, 4), round(nu, 4), [round(x, 4) for x in ms]))
print('best min(corner)/origin over 15 seam pairs x 150 angle pairs:', best)
n_all_heavier = sum(1 for (_, _, _, _, o, c) in allrows if c > 2*o and o > 1e-3)
print('cases with every corner class at least twice the origin mass (origin > 1e-3):', n_all_heavier, 'of', len(allrows))
for s1, s2 in [(0, 2), (0, 3), (2, 3)]:
    print(f'seams {s1},{s2} mu = pi/4, nu = -pi/4:', np.round(masses(s1, s2, np.pi/4, -np.pi/4), 4))
json.dump(dict(best=str(best), n_all_heavier=n_all_heavier), open('<local-path>', 'w'))
