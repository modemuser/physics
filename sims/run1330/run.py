"""Run 1330: which face marks, and does a hand / particle-or-doubler follow it? Map's body walk (DiracWalk.latticeStep, as run 1283 lib).
Geometry 'z': normal to an axis (lib.build). Geometry 'diag': normal to (1,1,1): layers n = x+y+z, plane waves in x,y."""
import sys, json
import numpy as np
sys.path.insert(0, '../run1283')
import lib
from lib import up, dn, LI, LJ, LK, SZ, Mmove, gamma, sz_full, eig_unitary, angle_profile
pi = np.pi
N, LO, HI = 120, 40, 80

def nshift(L, k, N):
    M = np.zeros((2*N, 2*N), complex)
    for n in range(N):
        nm, npl = (n-1) % N, (n+1) % N
        M[2*n:2*n+2, 2*nm:2*nm+2] += up(L)*np.exp(-1j*k)
        M[2*n:2*n+2, 2*npl:2*npl+2] += dn(L)*np.exp(1j*k)
    return M
def build_diag(kx, ky, a):
    N = len(a)
    W1 = nshift(LI, kx, N) @ nshift(LJ, ky, N) @ nshift(LK, 0.0, N)   # z, then y, then x
    W2 = W1.conj().T
    c = np.repeat(np.cos(a), 2); s = np.repeat(np.sin(a), 2); ch = np.repeat(np.cos(a/2), 2); sh = np.repeat(np.sin(a/2), 2)
    Z = np.zeros_like(W1)
    D = np.block([[W1, Z], [Z, W2]])
    C = np.block([[np.diag(c), -np.diag(s)], [np.diag(s), np.diag(c)]])
    Ch = np.block([[np.diag(ch), -np.diag(sh)], [np.diag(sh), np.diag(ch)]])
    return C @ D, Ch @ D @ Ch, Ch
def builder(geom): return lib.build if geom == 'z' else build_diag
SN_diag = 1j*(LI + LJ + LK)/np.sqrt(3)
def sn_full(geom, N):
    S = np.kron(np.eye(N), SZ if geom == 'z' else SN_diag); Z = np.zeros_like(S)
    return np.block([[S, Z], [Z, S]])
def planes_win(N, e, lo_d, hi_d):  # planes e+lo_d .. e+hi_d-1
    return np.array([(e + j) % N for j in range(lo_d, hi_d)])
def rows_of(N, planes):
    r = (2*planes[:, None] + np.arange(2)[None, :]).ravel(); return np.concatenate([r, r + 2*N])
def T2op(N):
    S = np.zeros((2*N, 2*N));
    for n in range(N):
        S[2*n:2*n+2, 2*((n+2) % N):2*((n+2) % N)+2] = np.eye(2)
    Z = np.zeros_like(S); return np.block([[S, Z], [Z, S]])
T2 = T2op(N)

def face_modes(geom, kx, ky, a, edges, w=12):
    """bound modes near E=0 (cos E>0, |sin E|<0.2), split per face; label by <cos 2kn> content on the two sides of the face"""
    U, Us, Ch = builder(geom)(kx, ky, a)
    E, V, res = eig_unitary(Us)
    sel = np.where((np.abs(np.sin(E)) < 0.2) & (np.cos(E) > 0))[0]
    out = {}
    for fi, e in enumerate(edges):
        Vs = V[:, sel]
        rows = rows_of(N, planes_win(N, e, -w, w)); X = Vs[rows, :]
        ev, R = np.linalg.eigh(X.conj().T @ X)
        keep = ev > 0.5
        Vf = Vs @ R[:, keep]
        # content: Re <psi|T2|psi> over planes e-20..e-3 and e+3..e+20 (original frame)
        psi = Ch @ Vf
        side = np.concatenate([planes_win(N, e, -20, -3), planes_win(N, e, 3, 20)])
        P = np.zeros(2*N, bool)
        for p in side: P[2*p:2*p+2] = True
        P = np.concatenate([P, P])
        Wp = np.diag(P.astype(float))
        H = Wp @ T2; H = (H + H.conj().T)/2
        M = psi.conj().T @ H @ psi; Wn = psi.conj().T @ Wp @ psi
        # generalised: M v = c Wn v
        _, Rc = np.linalg.eigh((M + M.conj().T)/2)
        Vj = Vf @ Rc; pj = Ch @ Vj
        cs = np.real(np.einsum('ij,ij->j', pj.conj(), H @ pj))/np.real(np.einsum('ij,ij->j', pj.conj(), Wp @ pj))
        out[fi] = dict(V=Vj, c=cs, E=np.array([np.real(np.vdot(Vj[:, j], Us @ Vj[:, j])) for j in range(Vj.shape[1])]), Us=Us, U=U, Ch=Ch)
    return out

def labels(geom, Vj, Ch):
    G = gamma(N); S = sn_full(geom, N)
    g = np.real(np.einsum('ij,ij->j', Vj.conj(), G @ Vj)); s = np.real(np.einsum('ij,ij->j', Vj.conj(), S @ Vj))
    return g, s

def survive(U, psi0, m, Ts=(30, 120)):
    keep = np.ones(4*N)
    rr = rows_of(N, np.array([m % N])); keep[rr] = 0
    A = keep[:, None]*U
    res = {}; x = psi0.copy(); t = 0
    for T in Ts:
        while t < T: x = A @ x; t += 1
        res[T] = np.real(np.einsum('ij,ij->j', x.conj(), x))
    return res

def run_point(geom, kx, ky, a, tag):
    edges = [LO, HI]
    fm = face_modes(geom, kx, ky, a, edges)
    rec = dict(geom=geom, kx=float(kx), ky=float(ky), tag=tag, faces={})
    for fi in (0, 1):
        d = fm[fi]; Vj = d['V']; Ch = d['Ch']
        g, s = labels(geom, Vj, Ch)
        psi0 = Ch @ Vj
        norm = np.real(np.einsum('ij,ij->j', psi0.conj(), psi0)); 
        fr = dict(n=int(Vj.shape[1]), c=[round(float(x), 4) for x in d['c']], E=[round(float(x), 5) for x in d['E']], Gamma=[round(float(x), 3) for x in g], Sn=[round(float(x), 3) for x in s], norm=[round(float(x), 6) for x in norm], surv={})
        for m, nm in ((LO-1, 'plane lo-1 (plain side of face lo)'), (LO, 'plane lo (slab side of face lo)'), (HI-1, 'plane hi-1 (slab side of face hi)'), (HI, 'plane hi (plain side of face hi)')):
            r = survive(d['U'], psi0, m)
            fr['surv'][nm] = {str(T): [round(float(x), 6) for x in r[T]] for T in r}
        rec['faces'][f'face{fi}'] = fr
    return rec

def hand_s(geom, kx, ky, a, d=1e-5):
    """winding s = Tr(Omega Gamma)/2 per face and per content class (c>0 particle-like, c<0 doubler-like) at E=0 exactly (run 1283's operator)."""
    out = {}
    b = builder(geom)
    U, Us, Ch = b(kx, ky, a); E, V, res = eig_unitary(Us)
    idx = np.where(np.abs(np.sin(E)) < 1e-4)[0]; idx = idx[np.cos(E[idx]) > 0]
    G = gamma(N)
    dUx = (b(kx+d, ky, a)[1] - b(kx-d, ky, a)[1])/(2*d); dUy = (b(kx, ky+d, a)[1] - b(kx, ky-d, a)[1])/(2*d)
    fm = None
    for fi, e in enumerate([LO, HI]):
        rows = rows_of(N, planes_win(N, e, -12, 12)); Vs = V[:, idx]; X = Vs[rows, :]
        ev, R = np.linalg.eigh(X.conj().T @ X); Vf = Vs @ R[:, ev > 0.5]
        psi = Ch @ Vf
        side = np.concatenate([planes_win(N, e, -20, -3), planes_win(N, e, 3, 20)])
        P = np.zeros(2*N, bool)
        for p in side: P[2*p:2*p+2] = True
        Wp = np.diag(np.concatenate([P, P]).astype(float)); H = Wp @ T2; H = (H + H.conj().T)/2
        M = psi.conj().T @ H @ psi; Wn = psi.conj().T @ Wp @ psi
        _, Rc = np.linalg.eigh((M + M.conj().T)/2); Vj = Vf @ Rc; pj = Ch @ Vj
        cs = np.real(np.einsum('ij,ij->j', pj.conj(), H @ pj))/np.real(np.einsum('ij,ij->j', pj.conj(), Wp @ pj))
        Hx = 1j*(Vj.conj().T @ dUx @ Vj); Hy = 1j*(Vj.conj().T @ dUy @ Vj)   # lam = 1 at E=0
        Hx = (Hx + Hx.conj().T)/2; Hy = (Hy + Hy.conj().T)/2
        Gv = Vj.conj().T @ G @ Vj
        rec = dict(n=int(Vj.shape[1]), c=[round(float(x), 3) for x in cs], classes={})
        for nm, sel in (('c>0 (particle-like)', cs > 0), ('c<0 (doubler-like)', cs < 0)):
            ii = np.where(sel)[0]
            if len(ii) != 2: rec['classes'][nm] = {'dim': int(len(ii))}; continue
            hx = Hx[np.ix_(ii, ii)]; hy = Hy[np.ix_(ii, ii)]; gv = Gv[np.ix_(ii, ii)]
            vx = np.sqrt(abs(np.trace(hx @ hx).real/2)); vy = np.sqrt(abs(np.trace(hy @ hy).real/2))
            if vx < 1e-8 or vy < 1e-8: rec['classes'][nm] = {'dim': 2, 'speeds': [float(vx), float(vy)]}; continue
            Om = -1j*(hx @ hy - hy @ hx)/(2*vx*vy)
            rec['classes'][nm] = dict(dim=2, vx=round(float(vx), 5), vy=round(float(vy), 5), s=round(float(np.trace(Om @ gv).real/2), 4),
                                      cross_block_Hx=round(float(np.linalg.norm(Hx[np.ix_(ii, np.setdiff1d(np.arange(len(cs)), ii))])), 5))
        out[f'face{fi}'] = rec
    return out

if __name__ == '__main__':
    OUT = {}
    # check the diag builder: unitary; plain ring cos E = cos a * r(K) with K = (kx+kn, ky+kn, kn)
    a_pl = np.full(N, 0.4); kx0, ky0 = 0.3, 0.7
    U, Us, Ch = build_diag(kx0, ky0, a_pl); E, _, res = eig_unitary(Us)
    kn = 2*pi*np.arange(N)/N
    r = np.cos(kx0+kn)*np.cos(ky0+kn)*np.cos(kn) + np.sin(kx0+kn)*np.sin(ky0+kn)*np.sin(kn)
    f = lambda q: np.sort(np.concatenate([np.arccos(np.cos(0.4)*q), -np.arccos(np.cos(0.4)*q)]*2))
    OUT['check_diag'] = dict(unitary=float(np.abs(U.conj().T @ U - np.eye(4*N)).max()), eig_res=float(res),
                             dispersion_dev=float(np.abs(np.sort(E) - f(r)).max()))
    print(OUT['check_diag'], flush=True)
    th, tho, thi = 0.4, 0.4, -0.7
    prof_eq = angle_profile(N, 'slab', 0.4, LO, HI)
    prof_un = np.full(N, 0.4); prof_un[LO:HI] = -0.7
    pts = {'z': [(0, 0, 'particle exact'), (0.04, 0.03, 'particle q'), (pi/2, pi/2, 'doubler exact'), (pi/2+0.04, pi/2+0.03, 'doubler q'), (pi/2+0.04, pi/2-0.03, 'doubler q reflected y (G image of particle q)')],
           'diag': [(0, 0, 'in-plane 0 exact'), (0.04, 0.03, 'q'), (-0.04, -0.03, '-q')]}
    OUT['runs'] = []
    for pname, prof in (('equal angles 0.4 / -0.4', prof_eq), ('unequal 0.4 / -0.7', prof_un)):
        for geom in ('z', 'diag'):
            for (kx, ky, tag) in pts[geom]:
                rec = run_point(geom, kx, ky, prof, tag); rec['profile'] = pname
                OUT['runs'].append(rec)
                print(pname, geom, tag, {k: (v['n'], v['c']) for k, v in rec['faces'].items()}, flush=True)
    OUT['hand'] = []
    for pname, prof in (('equal angles 0.4 / -0.4', prof_eq), ('unequal 0.4 / -0.7', prof_un)):
        for geom, pl in (('z', [(0.0, 0.0), (pi/2, pi/2)]), ('diag', [(0.0, 0.0)])):
            for (kx, ky) in pl:
                h = hand_s(geom, kx, ky, prof); OUT['hand'].append(dict(profile=pname, geom=geom, kx=kx, ky=ky, faces=h)); print('hand', pname, geom, kx, ky, h, flush=True)
    json.dump(OUT, open('results.json', 'w'), indent=1)
