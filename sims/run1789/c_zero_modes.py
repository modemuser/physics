"""H-084: zero modes at one smooth wall, per two-component species, with run 1684's own code.
Run 1684's tick: U = e^{-i m(x) X} U0 on 16 components a site, one cube axis (lib84.build_U, tick16).
Here: (1) the commutant of {U0x(k) for all k, X}: the sectors the tick never mixes, for any m(x);
(2) per sector: the free bands, the Dirac crossings at quasi-energy 0 and pi (two-component species),
the flat bands, and the gap with a uniform mass; (3) the smooth wall of run 1684 t3b (N = 128, m0 = 0.3,
tanh width 5): zero modes and pi modes per wall, projected on each sector, extended or compact.
Floating point (1e-9 tolerances), exact diagonalisation."""
import sys, json, os
sys.path.insert(0, '<local-path>')
cwd = os.getcwd()
from lib84 import *          # build_U, tick16, U0x, Umx, X16, swapW, T1 ...
os.chdir('<local-path>')
import numpy as np, scipy.linalg as sl
np.random.seed(1)
I16 = np.eye(16)
X = X16.astype(complex)
print('X Hermitian:', np.abs(X - X.conj().T).max(), ' X^2 = 1:', np.abs(X@X - I16).max())
# (1) commutant: C with C M = M C for M in {U0x(k_i)} and X
ks = [0.0, 0.37, 1.1, 2.3, np.pi, 4.0, 5.5, 2*np.pi+0.4]
Ms = [U0x(k) for k in ks] + [X]
rows = [np.kron(I16, M.T) - np.kron(M, I16) for M in Ms]    # vec(CM - MC) with row-major vec
Abig = np.vstack(rows)
u, s, vh = np.linalg.svd(Abig)
null = vh[s.size - (s < 1e-9).sum():] if False else vh[np.where(np.concatenate([s, np.zeros(vh.shape[0]-s.size)]) < 1e-9)[0]]
dimC = null.shape[0]
Cs = [v.reshape(16, 16) for v in null]
print('commutant dimension:', dimC)
# check it commutes with Umx(k, m) for other k, m
for C in Cs[:3]:
    for k, m in ((0.77, 0.3), (3.3, -0.2)):
        assert np.abs(C@Umx(k, m) - Umx(k, m)@C).max() < 1e-8
# is it abelian?
comm = max(np.abs(a@b - b@a).max() for a in Cs for b in Cs)
print('commutant abelian:', comm < 1e-8, comm)
# sectors: eigenspaces of a generic Hermitian element of the commutant (closed under dagger since all M unitary or Hermitian)
H = sum(np.random.randn()*(C + C.conj().T) + np.random.randn()*1j*(C - C.conj().T) for C in Cs)
ev, V = np.linalg.eigh(H)
groups = []
for i, e in enumerate(ev):
    if groups and abs(e - groups[-1][0]) < 1e-7: groups[-1][1].append(i)
    else: groups.append([e, [i]])
sectors = [V[:, g[1]] for g in groups]
print('sector dimensions:', [S.shape[1] for S in sectors])
# check invariance
for S in sectors:
    P = S@S.conj().T
    for k in (0.4, 2.0):
        U = Umx(k, 0.3)
        assert np.abs(P@U - U@P).max() < 1e-8
# merge sectors with identical spectra? keep as found; record the dispersion per sector
def phases(M): return np.sort(np.angle(np.linalg.eigvals(M)))
kg = np.linspace(0, 4*np.pi, 801)[:-1]
sec_info = []
for si, S in enumerate(sectors):
    d = S.shape[1]
    ph = np.array([np.angle(np.linalg.eigvals(S.conj().T@U0x(k)@S)) for k in kg])   # (nk, d)
    # flat bands: eigenphase present at every k
    flat = {}
    for target in (0.0, np.pi):
        cnt = min(int((np.abs(np.exp(1j*ph[i]) - np.exp(1j*target)) < 1e-7).sum()) for i in range(len(kg)))
        flat[target] = cnt
    # Dirac crossings of dispersive bands at phase 0 and pi: count, at each k where the band passes, minus flats
    cross = {}
    for target in (0.0, np.pi):
        tot = 0; where = []
        for i, k in enumerate(kg):
            c = int((np.abs(np.exp(1j*ph[i]) - np.exp(1j*target)) < 1e-7).sum()) - flat[target]
            if c > 0: tot += c; where.append((round(k/np.pi, 4), c))
        cross[target] = dict(states_crossing=tot, at_k_over_pi=where)
    # gap with uniform mass m = 0.3 (smallest |phase| and |phase - pi| over k, flat bands excluded by count)
    gaps = {}
    for target in (0.0, np.pi):
        mn = 9
        for k in kg:
            p = np.angle(np.linalg.eigvals(S.conj().T@Umx(k, 0.3)@S))
            dd = np.sort(np.abs(np.angle(np.exp(1j*(p - target)))))
            mn = min(mn, dd[flat[target]] if flat[target] < d else 9)
        gaps[target] = float(mn)
    sec_info.append(dict(dim=d, flat=dict(zero=flat[0.0], pi=flat[np.pi]),
                         crossings_zero=cross[0.0], crossings_pi=cross[np.pi], gap_m03=dict(zero=gaps[0.0], pi=gaps[np.pi])))
    print('sector', si, sec_info[-1])

# (3) the smooth wall of run 1684 t3b
N = 128; m0 = 0.3; wid = 5; x = np.arange(N); xa, xb = N//4, 3*N//4
s = np.tanh((x - xa + 0.5)/wid) - np.tanh((x - xb + 0.5)/wid); mx = m0*(1 - s)
U = build_U(N, mx).toarray()
T, Z = sl.schur(U, output='complex'); eps = -np.angle(np.diag(T))
def wnd(cn, Wn): d = np.minimum((x - cn) % N, (cn - x) % N); return (d <= Wn).astype(float)
res_wall = {}
for name, target in (('zero', 0.0), ('pi', np.pi)):
    sel = np.abs(np.exp(1j*eps) - np.exp(1j*target)) < 1e-7
    Z0 = Z[:, sel]
    # orthonormal (Schur vectors of a degenerate unitary eigenspace are an orthonormal basis of it)
    WA = np.tile(wnd(xa, N//4 - 1), 16)
    Mw = Z0.conj().T@(WA[:, None]*Z0); w, v = np.linalg.eigh(Mw)
    ZA = Z0@v[:, w > 0.5]
    far = np.tile((np.minimum((x - xa) % N, (xa - x) % N) > 4).astype(float), 16)
    per = []
    for si, S in enumerate(sectors):
        Pbig = np.kron(S@S.conj().T, np.eye(N))      # index = comp*N + x
        Q = Pbig@ZA
        r = np.linalg.matrix_rank(Q, tol=1e-6)
        # extended vs compact inside this sector: orthonormal basis of the projected space
        if r:
            Uq, sq, _ = np.linalg.svd(Q, full_matrices=False); B = Uq[:, :r]
            M2 = B.conj().T@(far[:, None]*B); w2 = np.linalg.eigvalsh(M2)
            ncomp = int((w2 < 1e-8).sum())
            # decay rate of the extended ones on the +m0 side
            dens = (np.abs(B)**2).reshape(16, N, -1).sum((0, 2))
        else:
            ncomp = 0
        per.append(dict(sector=si, modes=int(r), compact=ncomp, extended=int(r - ncomp)))
    res_wall[name] = dict(total=int(sel.sum()), at_wall_A=int(ZA.shape[1]), per_sector=per)
    print(name, res_wall[name])
json.dump(dict(commutant_dim=dimC, abelian=bool(comm < 1e-8), sectors=sec_info, wall=res_wall),
          open('results_c.json', 'w'), indent=1)
