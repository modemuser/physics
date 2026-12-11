"""Run 1440: symmetry table of the body's walk under the fixed order (BOT-339)."""
import json, itertools, sys
import numpy as np, sympy as sp
sys.path.insert(0, '../run1283')
from lib import qm, Lmat, up, dn, LI, LJ, LK
out = {}
# ---------- A: 48 signed permutations on r
x, y, z = sp.symbols('x y z', real=True)
r  = sp.cos(x)*sp.cos(y)*sp.cos(z) + sp.sin(x)*sp.sin(y)*sp.sin(z)
rm = sp.cos(x)*sp.cos(y)*sp.cos(z) - sp.sin(x)*sp.sin(y)*sp.sin(z)
def cls(perm, sg):
    M = sp.zeros(3, 3)
    for i in range(3): M[i, perm[i]] = sg[i]
    det = M.det(); tr = M.trace()
    name = {(1, 3): 'identity', (1, 0): 'third turn about a body diagonal', (1, -1): 'half turn (axis or face diagonal)',
            (1, 1): 'quarter turn about an axis', (-1, -3): 'inversion', (-1, 0): 'sixth turn with a mirror',
            (-1, 1): 'mirror (coordinate plane or diagonal plane)', (-1, -1): 'quarter turn with a mirror'}[(int(det), int(tr))]
    if (det, tr) == (1, -1): name = 'half turn about an axis' if perm == (0, 1, 2) else 'half turn about a face diagonal'
    if (det, tr) == (-1, 1): name = 'mirror in a coordinate plane' if perm == (0, 1, 2) else 'mirror in a diagonal plane'
    return int(det), name
table = {}
for perm in itertools.permutations(range(3)):
    for sg in itertools.product([1, -1], repeat=3):
        v = [x, y, z]
        img = [sg[i]*v[perm[i]] for i in range(3)]
        rr = r.subs({x: img[0], y: img[1], z: img[2]}, simultaneous=True)
        keep = sp.simplify(rr - r) == 0; flip = sp.simplify(rr - rm) == 0
        assert keep != flip
        det, name = cls(perm, sg)
        k = (name, 'turn' if det == 1 else 'mirror kind')
        t = table.setdefault(k, [0, 0]); t[0 if keep else 1] += 1
out['A_table'] = [{'class': k[0], 'kind': k[1], 'keeps_r': v[0], 'gives_mirror_law': v[1]} for k, v in sorted(table.items())]
out['A_totals'] = {'keep': sum(v[0] for v in table.values()), 'flip': sum(v[1] for v in table.values()),
                   'turns_keep': sum(v[0] for k, v in table.items() if k[1] == 'turn'),
                   'turns_flip': sum(v[1] for k, v in table.items() if k[1] == 'turn')}
for row in out['A_table']: print(row)
print(out['A_totals'])
# ---------- B: quaternion identities
def q(c, i=0., j=0., k=0.): return np.array([c, i, j, k], float)
def qx(p): return q(np.cos(p), -np.sin(p))
def qy(p): return q(np.cos(p), 0, -np.sin(p))
def qz(p): return q(np.cos(p), 0, 0, -np.sin(p))
def star(a): return a*np.array([1, -1, -1, -1])
def weyl(p): return qm(qm(qx(p[0]), qy(p[1])), qz(p[2]))
def weylM(p): return qm(qm(qz(p[2]), qy(p[1])), qx(p[0]))
def hand(f):
    h = 1e-6; J = np.zeros((3, 3))
    for j in range(3):
        e = np.zeros(3); e[j] = h
        J[:, j] = (f(e)[1:] - f(-e)[1:])/(2*h)
    return int(np.sign(np.linalg.det(J)))
rng = np.random.default_rng(1440)
P = rng.uniform(-np.pi, np.pi, (20, 3))
Q = np.full(3, np.pi/2); J_ = q(0, 0, 1, 0); omk = q(1, 0, 0, -1)
errs = dict(T=0, quarter=0, cyc=0, doubler=0, PT=0, bodyP=0)
def step(a, w):  # 2x2 of quaternions as 8x8 real (left mult)
    def L(v): return np.stack([qm(v, e) for e in np.eye(4)], axis=1)
    return np.block([[np.cos(a)*L(w), -np.sin(a)*L(star(w))], [np.sin(a)*L(w), np.cos(a)*L(star(w))]])
SW = np.block([[np.zeros((4, 4)), np.eye(4)], [np.eye(4), np.zeros((4, 4))]])
for p in P:
    errs['T'] = max(errs['T'], np.abs(star(weyl(-p)) - weylM(p)).max())
    yxz = qm(qm(qy(p[1]), qx(p[0])), qz(p[2]))
    errs['quarter'] = max(errs['quarter'], np.abs(qm(omk, weyl(np.array([-p[1], p[0], p[2]]))) - qm(yxz, omk)).max())
    errs['cyc'] = max(errs['cyc'], np.abs(qm(weylM(p), qz(p[2])) - qm(qz(p[2]), yxz)).max())
    errs['doubler'] = max(errs['doubler'], np.abs(qm(weyl(Q + p), J_) - qm(J_, weyl(-p))).max())
    errs['PT'] = max(errs['PT'], np.abs(star(weyl(p)) - weylM(-p)).max())
    errs['bodyP'] = max(errs['bodyP'], np.abs(SW @ step(0.37, weyl(-p)) @ SW - step(-0.37, weylM(p))).max())
out['B_errors'] = {k: float(v) for k, v in errs.items()}
out['B_hands'] = {'walk weyl(p)': hand(weyl), 'time reversed = mirror order weylMirror(p)': hand(weylM),
                  'inverted weyl(-p)': hand(lambda p: weyl(-p)), 'second hand star(weyl p)': hand(lambda p: star(weyl(p))),
                  'doubler weyl(Q+p)': hand(lambda p: weyl(Q + p))}
def cub(f):  # sign of the cubic in 1 - re^2 on the diagonal
    p = np.full(3, 0.05); return '-2xyz' if (1 - f(p)[0]**2) < (1 - f(-p)[0]**2) else '+2xyz'
out['B_cubic_sign'] = {k: cub(f) for k, f in [('walk', weyl), ('mirror order', weylM), ('inverted', lambda p: weyl(-p)),
                       ('second hand', lambda p: star(weyl(p))), ('doubler', lambda p: weyl(Q + p))]}
print(out['B_errors']); print(out['B_hands']); print(out['B_cubic_sign'])
# ---------- C: places. torus (Lx, Ly, Lz), 2 hands x 2 complex
Ls = (8, 4, 4); nS = Ls[0]*Ls[1]*Ls[2]
def idx(n): return ((n[0] % Ls[0])*Ls[1] + (n[1] % Ls[1]))*Ls[2] + (n[2] % Ls[2])
sites = list(itertools.product(range(Ls[0]), range(Ls[1]), range(Ls[2])))
def move_op(L, a, inv=False):
    M = np.zeros((2*nS, 2*nS), complex)
    for n in sites:
        i = idx(n); e = np.zeros(3, int); e[a] = 1
        back = idx(np.array(n) - e); fwd = idx(np.array(n) + e)
        A, B = (up(L), dn(L)) if not inv else (dn(L), up(L))
        M[2*i:2*i+2, 2*back:2*back+2] += A; M[2*i:2*i+2, 2*fwd:2*fwd+2] += B
    return M
MI, MJ, MK = move_op(LI, 0), move_op(LJ, 1), move_op(LK, 2)
W1 = MI @ MJ @ MK                                   # weylMove = move I 0 (move J 1 (move K 2 psi))
W2 = move_op(LK, 2, True) @ move_op(LJ, 1, True) @ move_op(LI, 0, True)
out['C_inverse_check'] = float(np.abs(W2 @ W1 - np.eye(2*nS)).max())
def U_of(a):
    c = np.repeat(np.cos(a), 2); s = np.repeat(np.sin(a), 2)
    return np.block([[np.diag(c) @ W1, -np.diag(s) @ W2], [np.diag(s) @ W1, np.diag(c) @ W2]])
def G_of(axis):
    g = np.zeros((2*nS, 2*nS), complex)
    for n in sites:
        m = list(n); m[axis] = -m[axis]
        g[2*idx(n):2*idx(n)+2, 2*idx(m):2*idx(m)+2] = (1j)**(sum(n) % 4)*np.eye(2)
    return np.block([[g, np.zeros_like(g)], [np.zeros_like(g), g]])
ax = np.array([rng.uniform(-1.5, 1.5) for _ in range(Ls[0])]); az = np.array([rng.uniform(-1.5, 1.5) for _ in range(Ls[2])])
prof = {'flip angle varying with x and z (seeded)': np.array([ax[n[0]] + az[n[2]] for n in sites]),
        'even in y (cos of y), times x profile': np.array([ax[n[0]]*np.cos(2*np.pi*n[1]/Ls[1]) for n in sites]),
        'not even in y (sin of y)': np.array([0.5*np.sin(2*np.pi*n[1]/Ls[1]) for n in sites]),
        'uniform 0.4': np.full(nS, 0.4)}
C = {}
for name, a in prof.items():
    U = U_of(a)
    C[name] = {('reflect ' + 'xyz'[axis]): float(np.abs(U @ G_of(axis) - G_of(axis) @ U).max()) for axis in range(3)}
    print(name, C[name])
out['C_commutators'] = C
# ---------- D: the other pairing: second hand weyl(-p)
def stepc(a, w1, w2):
    L1, L2 = Lmat(w1), Lmat(w2)
    return np.block([[np.cos(a)*L1, -np.sin(a)*L2], [np.sin(a)*L1, np.cos(a)*L2]])
D = []
for a in (0.0, 0.3, 0.8):
    for kk in (0.05, 0.1, 0.2, 0.4):
        n = np.array([1, 1, 1])/np.sqrt(3) if True else None
        for nm, n in (('body diagonal', np.array([1, 1, 1])/np.sqrt(3)), ('generic', np.array([0.48, 0.6, 0.64])), ('axis', np.array([1., 0, 0]))):
            p = kk*n
            e_alt = np.sort(np.abs(np.angle(np.linalg.eigvals(stepc(a, weyl(p), weyl(-p))))))
            e_altm = np.sort(np.abs(np.angle(np.linalg.eigvals(stepc(a, weyl(-p), weyl(p))))))
            e_map = np.sort(np.abs(np.angle(np.linalg.eigvals(stepc(a, weyl(p), star(weyl(p)))))))
            e_mapm = np.sort(np.abs(np.angle(np.linalg.eigvals(stepc(a, weyl(-p), star(weyl(-p)))))))
            D.append({'a': a, 'k': kk, 'dir': nm, 'other_pairing_E': [round(float(v), 10) for v in e_alt],
                      'other_pairing_even_err': float(np.abs(e_alt - e_altm).max()),
                      'map_E_at_p': round(float(e_map[0]), 10), 'map_E_at_minus_p': round(float(e_mapm[0]), 10),
                      'other_split_over_k2': float((e_alt.max() - e_alt.min())/kk**2), 'other_split_over_k': float((e_alt.max() - e_alt.min())/kk)})
out['D'] = D
for d in D:
    if d['dir'] != 'axis' and d['k'] in (0.05, 0.2): print(d)
out['D_rest'] = {str(a): [round(float(v), 10) for v in np.sort(np.abs(np.angle(np.linalg.eigvals(stepc(a, weyl(np.zeros(3)), weyl(np.zeros(3)))))))] for a in (0.3, 0.8)}
print(out['D_rest'])
json.dump(out, open('results.json', 'w'), indent=1)
