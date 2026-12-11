"""run2191: the walk (A4, 16 components, Gamma valley) and the control B bound to a fixed centre with a scalar AND a
vector part at once (relativistic mean field's picture):

    H = P [ (w(q) - m) - g_s K(r) X + g_v K(r) ] P,   g_v = r_v g_s

the attractive scalar in the mass angle (2187's way S) and a repulsive phase per tick (2187's way V with the opposite
sign). Everything else is run 2187's code, imported read-only (sims/run2187/run.py: Ball, band picks, symmetry
matrices, labels). g_s is set for each r_v by the secant method so that the 1s centroid equals its value at r_v = 0,
g_s = g_0 = pi/(a tan m) (a = 2, m = pi/4 unless given).

Usage:
  run.py scan <model> <L> <qc> <a> <m> <k> <rv,rv,...> [depth_a]    secant for g_s, then the levels, one json per r_v
Output: res_<model>_L<L>_q<qc>_a<a>_rv<rv>.json and lines on stdout.
"""
import sys, os, json, math, time, importlib.util
sys.dont_write_bytecode = True
import numpy as np
from scipy.sparse.linalg import LinearOperator, eigsh

HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(os.path.dirname(HERE))
_s = importlib.util.spec_from_file_location("r2187", os.path.join(ROOT, "sims/run2187/run.py"))
R = importlib.util.module_from_spec(_s); _s.loader.exec_module(R)
# run 1933's infinite-net table K, computed once by its own kinf_table() and cached here (kinf_cache.npz) to keep the
# 256^3 grid (600 MB) out of every process; the values are its, unchanged
_kc = np.load(os.path.join(HERE, "kinf_cache.npz"))
R.r1933._KINF["k"] = (_kc["K"], int(_kc["n"]), json.loads(str(_kc["info"])))


class Ball2(R.Ball):
    """2187's Ball built at g_0 (way S); the potential is lam * [ (-g_0 K) X - r_v (-g_0 K) ], lam = g_s / g_0"""
    def __init__(s, model, L, aB, m, qc):
        super().__init__(model, L, aB, m, "S", qc)
        s.g0 = s.g; s.lam = 1.0; s.rv = 0.0
    def matvec(s, v):
        a = v.reshape(s.nq, s.nb)
        chi = np.einsum("qcb,qb->qc", s.B, a)
        Vc = s.conv(chi)                                   # (-g_0 K) chi
        Vt = s.lam * (Vc @ s.X.T - s.rv * Vc)              # -g_s K X chi + g_v K chi
        return (s.kin * a + np.einsum("qcb,qc->qb", s.Bc, Vt)).reshape(-1)


def lowest(bx, k):
    op = LinearOperator((bx.dim, bx.dim), matvec=bx.matvec, dtype=complex)
    v0 = np.random.default_rng(1).normal(size=bx.dim) + 0j
    return np.sort(eigsh(op, k=k, which="SA", tol=1e-9, ncv=max(2 * k + 1, 30), maxiter=50000, v0=v0, return_eigenvectors=False))


def e1s(bx, per):
    return float(lowest(bx, per + 2)[:per].mean())


def find_gs(bx, rv, target, per, lam0):
    """secant on lam = g_s / g_0 so that the 1s centroid equals target"""
    bx.rv = rv
    hist = []
    def f(lam):
        bx.lam = lam; e = e1s(bx, per); hist.append((lam, e)); return e - target
    x0, x1 = lam0, lam0 * 1.08
    f0, f1 = f(x0), f(x1)
    for it in range(14):
        if abs(f1) < 1e-7 * abs(target): break
        if f1 == f0: break
        x2 = x1 - f1 * (x1 - x0) / (f1 - f0)
        if x2 <= 0: x2 = x1 * 0.5
        x2 = min(x2, 3 * x1)
        x0, f0 = x1, f1; x1, f1 = x2, f(x2)
    bx.lam = x1
    return x1, hist


def full(bx, k):
    """2187's solve(): Lanczos, completion of degenerate spaces with C4y, C2x, P (C3 for B) and T, Rayleigh-Ritz, labels"""
    t0 = time.time()
    op = LinearOperator((bx.dim, bx.dim), matvec=bx.matvec, dtype=complex)
    rng = np.random.default_rng(1)
    a = rng.normal(size=bx.dim) + 1j * rng.normal(size=bx.dim); b = rng.normal(size=bx.dim) + 1j * rng.normal(size=bx.dim)
    herm = abs(np.vdot(a, bx.matvec(b)) - np.vdot(bx.matvec(a), b)) / abs(np.vdot(a, bx.matvec(b)))
    ev, vec = eigsh(op, k=k, which="SA", tol=1e-10, ncv=max(2 * k + 1, 40), maxiter=50000, v0=a)
    t1 = time.time()
    D, Rm = R.sym_mats(bx.model, bx.m)
    P = {kk: bx.perm(r) for kk, r in Rm.items()}; Pm = bx.perm(-np.eye(3))
    nv = vec.shape[1]; nx = len(Rm) + 1
    M = np.empty((bx.dim, nv * (1 + nx)), complex); M[:, :nv] = vec; del vec
    c = nv
    for i in range(nv):
        chi = bx.to_chi(M[:, i])
        for kk in Rm: M[:, c] = bx.to_a(chi[P[kk]] @ D[kk].T); c += 1
        M[:, c] = bx.to_a(np.conj(chi[Pm]) @ D["T"].T); c += 1
    import scipy.linalg as sl
    Q = sl.qr(M, mode="economic", overwrite_a=True, check_finite=False)[0]; del M
    h = np.empty((Q.shape[1], Q.shape[1]), complex)
    for i in range(Q.shape[1]): h[:, i] = Q.conj().T @ bx.matvec(Q[:, i])
    h = (h + h.conj().T) / 2
    e2, c2 = np.linalg.eigh(h)
    keep = e2 <= ev.max() + 1e-9
    e2, c2 = e2[keep], c2[:, keep]
    vec2 = Q @ c2; del Q
    res = np.array([np.linalg.norm(bx.matvec(vec2[:, i]) - e2[i] * vec2[:, i]) for i in range(len(e2))])
    tol = 1e-8; clusters = []
    for i, e in enumerate(e2):
        if clusters and abs(e - e2[clusters[-1][-1]]) < tol: clusters[-1].append(i)
        else: clusters.append([i])
    v0 = vec2[:, clusters[0]]; c0 = [bx.to_chi(v0[:, j]) for j in range(len(clusters[0]))]
    for kk, n, target in (("C4y", 4, math.sqrt(2) / 2), ("C3", 3, 0.5), ("P", 2, 1.0)):
        if kk not in Rm: continue
        t = sum(np.vdot(v0[:, j], bx.to_a(c0[j][P[kk]] @ D[kk].T)) for j in range(len(c0))) / len(c0)
        best = min(range(n), key=lambda j: abs(t * np.exp(2j * np.pi * j / n) - target))
        D[kk] = D[kk] * np.exp(2j * np.pi * best / n)
    levels = []
    for cl in clusters:
        n = len(cl); V = vec2[:, cl]
        chis = [bx.to_chi(V[:, j]) for j in range(n)]
        par = complex(sum(np.vdot(V[:, j], bx.to_a(chis[j][P["P"]] @ D["P"].T)) for j in range(n))).real / n
        J2 = L2 = rr = 0.0
        for j in range(n):
            psi = bx.to_sites(chis[j]); a_, b_, c_, d_ = bx.Jlabels(psi); del psi
            J2 += a_ / n; L2 += b_ / n; rr += d_ / n
        wsh = float(sum((np.abs(V[:, j].reshape(bx.nq, bx.nb)[:, :2]) ** 2).sum() for j in range(n)) / n) if bx.nb == 4 else 1.0
        edge = float(sum((np.abs(V[:, j].reshape(bx.nq, bx.nb)) ** 2).sum(1)[np.sqrt((bx.q ** 2).sum(1)) > 0.9 * bx.qc].sum() for j in range(n)) / n)
        levels.append(dict(E=float(e2[cl[0]]), spread=float(e2[cl[-1]] - e2[cl[0]]), mult=n, res=float(res[cl].max()),
                           P=par, J2=J2, L2=L2, r=rr, wshare=wsh, edge=edge))
    return dict(herm=float(herm), t_eig=t1 - t0, t_all=time.time() - t0, ev_lanczos=[float(x) for x in ev], levels=levels)


def label(l):
    """s, p, d, f by parity and central-difference L^2; j by J^2 (thresholds between the exact l(l+1), j(j+1))"""
    even = l["P"] > 0
    if even: lab = "s" if l["L2"] < 3.0 else ("d" if l["L2"] < 13 else "g")
    else: lab = "p" if l["L2"] < 6.0 else "f"
    J2 = l["J2"]
    j = "1/2" if J2 < 2.3 else ("3/2" if J2 < 6.0 else ("5/2" if J2 < 12.0 else "7/2"))
    return lab + j


def show(o):
    print(f"== {o['model']} L={o['L']} qc={o['qc']} a={o['a']:g} m={o['m']:.4f} rv={o['rv']} g_s/g_0={o['lam']:.5f} "
          f"E1s target={o['target']:+.6f} herm={o['herm']:.1e} t={o['t_all']:.0f}s secant={len(o['hist'])} evals")
    per = 2 if o["model"] == "B" else 4
    cum = 0.0
    for i, l in enumerate(o["levels"]):
        cum += l["mult"] * 2 / per
        print(f" {i:2d} E={l['E']:+.7f} x{l['mult']} sp={l['spread']:.0e} res={l['res']:.0e} P={l['P']:+.2f} L2={l['L2']:.2f} "
              f"J2={l['J2']:.2f} r={l['r']:.1f} w={l['wshare']:.2f} edge={l['edge']:.1e} {label(l):6s} cum/kind={cum:g}")
    sys.stdout.flush()


if __name__ == "__main__":
    A = sys.argv
    if A[1] == "scan":
        model, L, qc, aB, m, k = A[2], int(A[3]), float(A[4]), float(A[5]), float(A[6]), int(A[7])
        rvs = [float(x) for x in A[8].split(",")]
        per = 2 if model == "B" else 4
        t0 = time.time()
        bx = Ball2(model, L, aB, m, qc)
        bx.lam, bx.rv = 1.0, 0.0
        target = e1s(bx, per)
        print(f"# {model} L={L} qc={qc} a={aB} m={m}: nq={bx.nq} dim={bx.dim} N={bx.N} target E1s(rv=0, g_0)={target:+.7f} ({time.time()-t0:.0f}s)"); sys.stdout.flush()
        lam = 1.0
        for rv in rvs:
            if rv == 0: lam, hist = 1.0, [(1.0, target)]
            else: lam, hist = find_gs(bx, rv, target, per, max(lam, 1.0 / (1.0 - rv)))
            bx.lam, bx.rv = lam, rv
            o = full(bx, k)
            o.update(model=model, L=L, qc=qc, a=aB, m=m, rv=rv, lam=lam, g0=bx.g0, target=target, hist=hist, nq=bx.nq)
            json.dump(o, open(os.path.join(HERE, f"res_{model}_L{L}_q{qc:g}_a{aB:g}_rv{rv:g}.json"), "w"))
            show(o)
