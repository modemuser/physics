"""E. The turn per step as the action of E8's torus along the electric charge direction.
(1) Exact Lie check on su(3): Ad(exp(phi H)) rotates the real plane of the pair {alpha, -alpha} by phi*alpha(H); fixes the Cartan.
(2) Charges q = <alpha, w_Q> on the 240 roots of E8 with w_Q = (-1/3,-1/3,-1/3,1,0,0,0,0) on the SU(5) slots (spine/hypercharge.md), exact."""
import numpy as np, itertools, json
from fractions import Fraction as Fr
from scipy.linalg import expm
# (1) su(3): E_ab = unit matrix; roots e_a - e_b; H = diag(h); real plane of the pair: X = E_ab - E_ba, Y = i(E_ab + E_ba) (anti-hermitian)
rng = np.random.default_rng(0)
h = rng.normal(size=3); h -= h.mean(); H = 1j*np.diag(h)   # an element of the torus's Lie algebra (anti-hermitian)
phi = 0.731
g = expm(phi*H)
worst = 0
for a, b in [(0,1),(0,2),(1,2)]:
    E = np.zeros((3,3)); E[a,b] = 1
    X = E - E.T; Y = 1j*(E + E.T)
    ang = phi*(h[a] - h[b])
    AdX = g@X@g.conj().T; AdY = g@Y@g.conj().T
    pred_X = np.cos(ang)*X - np.sin(ang)*Y   # rotation in the (X, Y) plane by ang (orientation fixed below)
    pred_X2 = np.cos(ang)*X + np.sin(ang)*Y
    err = min(abs(AdX - pred_X).max(), abs(AdX - pred_X2).max())
    worst = max(worst, err)
Hc = np.diag(1j*rng.normal(size=3)); Hc -= np.trace(Hc)/3*np.eye(3)
print('su(3): Ad on each root pair plane is a rotation by phi*alpha(H): max error', worst, '; Cartan fixed:', abs(g@Hc@g.conj().T - Hc).max())
# (2) E8 roots
roots = []
for i, j in itertools.combinations(range(8), 2):
    for si in (1, -1):
        for sj in (1, -1):
            v = [Fr(0)]*8; v[i] = Fr(si); v[j] = Fr(sj); roots.append(v)
for s in itertools.product((1, -1), repeat=8):
    if s.count(-1) % 2 == 0: roots.append([Fr(x, 2) for x in s])
assert len(roots) == 240
wQ = [Fr(-1,3)]*3 + [Fr(1), Fr(0)] + [Fr(0)]*3
qs = [sum(a*b for a, b in zip(r, wQ)) for r in roots]
from collections import Counter
C = Counter(qs)
print('charges <alpha, w_Q> on the 240 roots:', sorted(((str(k), v) for k, v in C.items()), key=lambda t: Fr(t[0])))
print('neutral roots:', C[Fr(0)], ' + 8 Cartan directions (q = 0)')
json.dump(dict(su3_err=worst, charges={str(k): v for k, v in C.items()}), open('<local-path>', 'w'), indent=1)
