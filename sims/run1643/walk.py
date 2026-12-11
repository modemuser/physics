"""run1643 part 1 (passive side): the 4-link alternating walk W_a = D(-k) S_th D(k) S_th of run 1621 on the BCC net
in real space, with the turn following the clock, th(x) = nu N(x), N = (2-U)/(2+U), U = M/r (far form of run 1636),
body of geometric mass M at the origin. A packet at rest at distance d falls; we measure <x>(t) and compare with the
classical ensemble of the exact local dispersion cos E = cos th(x) * sqrt((1+Gamma(k))/4) (Wigner sampled)."""
import numpy as np, json, sys, time, os
os.environ.setdefault('OMP_NUM_THREADS', '2')
OD = '<local-path>'
eps = np.array([(1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)], float)
s4 = eps / 2.0                                   # physical hop vectors (cube side 1), s4.sum(0)=0
Dl = np.array([(1, 0, 0), (0, 1, 0), (0, 0, 1), (-1, -1, -1)])   # shifts in primitive indices (s_i -> e_i, s_4 = -(s1+s2+s3))
S3 = s4[:3]                                       # rows s1,s2,s3: x = n @ S3
L = 128

def phys(n1, n2, n3):
    return n1[..., None] * S3[0] + n2[..., None] * S3[1] + n3[..., None] * S3[2]

def Nfun(r, M):
    U = np.minimum(M / np.maximum(r, 0.4), 1.99)
    return (2 - U) / (2 + U)

def Wq(q, th):
    """4x4 Bloch matrix of one W (two ticks) at primitive momentum q (3-vector), uniform th."""
    S = (np.cos(th) / 2) * np.ones((4, 4)) - np.exp(1j * th) * np.eye(4)
    ph = q @ Dl[:, :3].T if False else np.array([q @ Dl[i] for i in range(4)])
    Dp = np.diag(np.exp(-1j * ph)); Dm = np.diag(np.exp(1j * ph))
    return Dm @ S @ Dp @ S

def E_disp(k, th):
    """exact per-tick energy of the pair band for physical k (cube side 1), uniform th: cos E = cos th sqrt((1+Gamma)/4)."""
    c = np.cos(k)
    Gam = c[..., 0] * c[..., 1] + c[..., 0] * c[..., 2] + c[..., 1] * c[..., 2]
    Q = np.sqrt((1 + Gam) / 4)
    return np.arccos(np.clip(np.cos(th) * Q, -1, 1))

def run_walk(nu, M, n1c, sig, T, nW_store=1, free=False, seed=0):
    """returns times (ticks), <x_par> (along s1 hat), <x_perp> norm, <k> (physical), edge weight, final marginal profile"""
    idx = np.arange(L) - L // 2
    a1, a2, a3 = np.meshgrid(idx, idx, idx, indexing='ij')           # relative primitive indices
    rel = phys(a1, a2, a3)                                            # relative physical position
    xc = n1c * S3[0]                                                  # packet centre (physical), body at origin
    pos = rel + xc
    r = np.linalg.norm(pos, axis=-1)
    N = np.ones_like(r) if free else Nfun(r, M)
    th = nu * N
    cs = np.cos(th) / 2; ex = np.exp(1j * th)
    # initial state: Gaussian times uniform vector, projected on the band e^{-2iE} at k in window
    env = np.exp(-np.sum(rel ** 2, -1) / (4 * sig ** 2))
    psi = np.stack([env / 2] * 4).astype(complex)
    th0 = nu * (1.0 if free else Nfun(np.linalg.norm(xc), M))
    F = np.fft.fftn(psi, axes=(1, 2, 3))
    mm = np.fft.fftfreq(L, 1.0 / L).astype(int)
    qv = 2 * np.pi * mm / L
    Sinv = np.linalg.inv(S3)
    out = np.zeros_like(F)
    qs = np.array(np.meshgrid(qv, qv, qv, indexing='ij')).reshape(3, -1).T
    kph = qs @ Sinv.T                                                   # physical k: q_j = k . s_j  ->  q = S3 k -> k = S3^-1 q
    mask = np.linalg.norm(kph, axis=1) < max(8 * 1 / (2 * sig), 0.6)
    ids = np.where(mask)[0]
    Ff = F.reshape(4, -1)
    Wall = np.array([Wq(qs[i], th0) for i in ids])
    lam, V = np.linalg.eig(Wall)
    u = np.ones(4) / 2
    ov = np.abs(np.einsum('j,nji->ni', u, V))
    b = ov.argmax(1)
    vb = V[np.arange(len(ids)), :, b]
    vb /= np.linalg.norm(vb, axis=1)[:, None]
    coef = np.einsum('nj,jn->n', vb.conj(), Ff[:, ids])
    outf = np.zeros_like(Ff)
    outf[:, ids] = (vb * coef[:, None]).T
    psi = np.fft.ifftn(outf.reshape(F.shape), axes=(1, 2, 3))
    psi /= np.sqrt((np.abs(psi) ** 2).sum())
    # means
    pos_par_hat = S3[0] / np.linalg.norm(S3[0])
    X = pos
    def means(p):
        w = (np.abs(p) ** 2).sum(0)
        xm = np.array([(w * X[..., j]).sum() for j in range(3)])
        # <k> via FFT weights
        Fp = np.fft.fftn(p, axes=(1, 2, 3)); wk = (np.abs(Fp) ** 2).sum(0); wk /= wk.sum()
        qq = np.meshgrid(qv, qv, qv, indexing='ij')
        qm = np.array([(wk * qq[j]).sum() for j in range(3)])
        km = Sinv @ qm
        edge = w[:4].sum() + w[-4:].sum() + w[:, :4].sum() + w[:, -4:].sum() + w[:, :, :4].sum() + w[:, :, -4:].sum()
        return xm, km, edge, w
    nWs = int(T // 2)
    ts = [0]; xs = []; ks = []; eds = []
    xm, km, ed, w0 = means(psi); xs.append(xm); ks.append(km); eds.append(ed)
    for it in range(nWs):
        # step A: scatter at site with th(x), shift +Delta_i
        tot = psi.sum(0)
        psi = cs * tot[None] - ex[None] * psi
        psi = np.stack([np.roll(psi[i], shift=tuple(Dl[i]), axis=(0, 1, 2)) for i in range(4)])
        # step B: scatter, shift -Delta_i
        tot = psi.sum(0)
        psi = cs * tot[None] - ex[None] * psi
        psi = np.stack([np.roll(psi[i], shift=tuple(-Dl[i]), axis=(0, 1, 2)) for i in range(4)])
        if (it + 1) % nW_store == 0:
            xm, km, ed, w = means(psi); ts.append(2 * (it + 1)); xs.append(xm); ks.append(km); eds.append(ed)
    xs = np.array(xs); ks = np.array(ks)
    # marginal along s1 hat of final state (bin width 0.25 cube) and norm
    xpar = (X @ pos_par_hat - xc @ pos_par_hat)
    hist, edges = np.histogram(xpar.ravel(), bins=np.arange(-30, 30.01, 0.5), weights=w.ravel())
    return dict(t=np.array(ts, float), x=xs, k=ks, edge=np.array(eds), hist=hist, norm=float((np.abs(psi) ** 2).sum()),
                xc=xc, pos_hat=pos_par_hat, th0=th0)

def run_ens(nu, M, n1c, sig, T, n=60000, seed=0, free=False, dt=0.5):
    rng = np.random.default_rng(seed)
    xc = n1c * S3[0]
    x = xc + rng.normal(0, sig, (n, 3))
    k = rng.normal(0, 1 / (2 * sig), (n, 3))
    def Eth(xv, kv):
        r = np.linalg.norm(xv, axis=1)
        th = nu * (np.ones_like(r) if free else Nfun(r, M))
        return th
    def rhs(x, k):
        r = np.linalg.norm(x, axis=1)
        th = nu * (np.ones_like(r) if free else Nfun(r, M))
        c = np.cos(k)
        Gam = c[:, 0] * c[:, 1] + c[:, 0] * c[:, 2] + c[:, 1] * c[:, 2]
        Q = np.sqrt((1 + Gam) / 4)
        E = np.arccos(np.clip(np.cos(th) * Q, -1, 1))
        sE = np.sin(E)
        # dE/dk
        dG = np.stack([-np.sin(k[:, 0]) * (c[:, 1] + c[:, 2]), -np.sin(k[:, 1]) * (c[:, 0] + c[:, 2]), -np.sin(k[:, 2]) * (c[:, 0] + c[:, 1])], 1)
        dQ = dG / (8 * Q[:, None])
        v = -np.cos(th)[:, None] * dQ / sE[:, None]
        # dE/dth = sin th Q / sin E ; dth/dx = nu N'(r) rhat
        if free: return v, np.zeros_like(k)
        h = 1e-5
        Np = (Nfun(r + h, M) - Nfun(r - h, M)) / (2 * h)
        dEdth = np.sin(th) * Q / sE
        kd = -(dEdth * nu * Np)[:, None] * (x / r[:, None])
        return v, kd
    ts = [0.0]; xm = [x.mean(0)]; km = [k.mean(0)]
    for it in range(int(round(T / dt))):
        v1, a1 = rhs(x, k)
        v2, a2 = rhs(x + dt / 2 * v1, k + dt / 2 * a1)
        v3, a3 = rhs(x + dt / 2 * v2, k + dt / 2 * a2)
        v4, a4 = rhs(x + dt * v3, k + dt * a3)
        x = x + dt / 6 * (v1 + 2 * v2 + 2 * v3 + v4); k = k + dt / 6 * (a1 + 2 * a2 + 2 * a3 + a4)
        ts.append((it + 1) * dt); xm.append(x.mean(0)); km.append(k.mean(0))
    return dict(t=np.array(ts), x=np.array(xm), k=np.array(km), xf=x)

def fit_a(t, xpar, tmax, deg=(0, 1, 2, 3, 4)):
    """x(t) = sum c_p t^p, p in deg (constant and linear terms absorb the transient offset of the band eigenvector):
    returns a = 2 c_2 (acceleration along +s1hat)."""
    sel = (t <= tmax)
    A = np.stack([t[sel] ** p for p in deg], 1)
    c, *_ = np.linalg.lstsq(A, xpar[sel], rcond=None)
    return 2 * c[list(deg).index(2)]

if __name__ == '__main__':
    # self-tests
    rng = np.random.default_rng(3)
    for th in (0.3, 0.8):
        err = 0
        for _ in range(50):
            q = rng.uniform(-0.5, 0.5, 3)
            ev = np.linalg.eigvals(Wq(q, th))
            k = np.linalg.solve(S3, q)
            E = E_disp(k, th)
            want = np.exp(-2j * E)
            err = max(err, np.abs(ev - want).min())
        print('band check th', th, 'max min-dist of e^{-2iE} to W(q) eigenvalues', err)
