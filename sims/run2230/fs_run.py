"""Copied into run 2230 from run2187/run.py (unchanged except: imports fs_bands; output fs_res_*.json here; FS_NOCOMP=1 skips the
symmetry completion to save memory, so levels are Lanczos + Rayleigh-Ritz on the k vectors only).

run2187: run 1803's 16-component walker bound to a fixed centre by the net's kernel (put in), read in the Gamma valley.

No-pair Hamiltonian on positive-energy spin-1/2 bands, written in momentum space on the momenta of the box with
|q| < qc (the Gamma valley; the seven theta-type doubler valleys at the X class and the six (pi/2, pi/2, 0) classes
are left out):
    H = P [ (w_b(q) - m) + Vop ] P,   way V: Vop = -g K(r);   way S: Vop = -g K(r) X   (as run 2185, copied in run2185_copy.py)
The kernel acts as the exact convolution <q|V|q'> = V~(q - q')/N_s with V~ the Fourier sum of run 1933's -g K over
the body-centred sites of the periodic box (FFT on a padded grid, no aliasing).
Bands:  A4 = run 1803's step, w-type and theta-type doublets (4 states; they meet at rest, gap ~ q^4)
        Aw = the w-type doublet alone (its projector has a direction-dependent limit at rest: a probe only)
        B  = run 2185's four-component control step (2 states), the same code, for the cut's effect
Usage: run.py <A4|Aw|B> <L> <aB> <m> <V|S> <k> <qc> [tag]
"""
import sys, os, json, math, time, importlib.util
sys.dont_write_bytecode = True
import numpy as np, scipy.fft as sfft
from scipy.sparse.linalg import LinearOperator, eigsh
HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, HERE)
import fs_bands as Bd
_s = importlib.util.spec_from_file_location("r2185", os.path.join(HERE, "run2185_copy.py")); r2185 = importlib.util.module_from_spec(_s); _s.loader.exec_module(r2185)
r1933 = r2185.r1933
WK = 4

def band_data(model, q, m):
    """B (n, nc, nb), w (n, nb), X (nc, nc), J list, flags"""
    if model in ("A4", "Aw"):
        Bw, Bt, ww, wt, bad = [], [], [], [], []
        for i in range(0, len(q), 20000):
            a, b, c, d, e = Bd.octet(q[i:i + 20000], m); Bw.append(a); Bt.append(b); ww.append(c); wt.append(d); bad.append(e)
        Bw, Bt, ww, wt, bad = map(np.concatenate, (Bw, Bt, ww, wt, bad))
        if model == "A4":
            return np.concatenate([Bw, Bt], 2), np.stack([ww, ww, wt, wt], 1), Bd.X16, Bd.JT, bad
        return Bw, np.stack([ww, ww], 1), Bd.X16, Bd.JT, bad
    M = r2185.model_B()
    U = M["U"](q, m); Uh = np.conj(np.swapaxes(U, 1, 2)); Hh = (U + Uh) / 2 + 0.7 * (U - Uh) / 2j
    _, V = np.linalg.eigh(Hh); lam = np.einsum("mia,mij,mja->ma", V.conj(), U, V); E = -np.angle(lam)
    o = np.argsort(E, 1); E = np.take_along_axis(E, o, 1); V = np.take_along_axis(V, o[:, None, :], 2)
    return V[:, :, 2:4], E[:, 2:4], M["X"], M["J"], np.zeros(len(q), bool)

def sym_mats(model, m):
    """D for C4y, C2x, parity, and the antiunitary T (D U(q)* D^-1 = U(-q)^dag), from the step's own U"""
    if model == "B":
        Uf = lambda q: r2185.model_B()["U"](q, m)
    else:
        Uf = lambda q: Bd.lib03.U_b(q, m)
    nc = 16 if model != "B" else 4; I = np.eye(nc)
    rng = np.random.default_rng(0); qs = rng.uniform(-1.3, 1.3, (8, 3)); U = Uf(qs)
    def solve(U1, U2):
        A = np.concatenate([np.kron(I, b) - np.kron(a.T, I) for a, b in zip(U1, U2)])
        u, s, vh = np.linalg.svd(A); assert s[-1] < 1e-9 and s[-2] > 1e-6, s[-3:]
        D = vh[-1].conj().reshape(nc, nc, order="F"); return D / np.sqrt(abs(np.trace(D.conj().T @ D)) / nc)
    R = {"C4y": np.array([[0, 0, 1], [0, 1, 0], [-1, 0, 0]], float), "C2x": np.diag([1., -1, -1]), "P": -np.eye(3)}
    if model == "B": R["C3"] = np.array([[0, 1, 0], [0, 0, 1], [1, 0, 0]], float)
    D = {k: solve(U, Uf(qs @ r.T)) for k, r in R.items()}
    # phases: a double group: D^n = -1 for a turn of order n (a full turn is -1 on spin 1/2); D_P^2 = +1
    order = {"C4y": 4, "C2x": 2, "C3": 3, "P": 2}
    for kk, n in order.items():
        if kk not in D: continue
        Dn = np.linalg.matrix_power(D[kk], n); c = np.trace(Dn) / nc
        assert abs(Dn - c * I).max() < 1e-9
        D[kk] = D[kk] / c ** (1.0 / n) * (np.exp(1j * np.pi / n) if kk != "P" else 1.0)
    D["T"] = solve(np.conj(U), np.conj(np.swapaxes(Uf(-qs), 1, 2)))
    return D, R

class Ball:
    def __init__(s, model, L, aB, m, way, qc):
        s.model, s.L, s.m, s.way, s.qc = model, L, m, way, qc
        s.g = math.pi / (math.tan(m) * aB)
        S = r1933.setup(L, s.g, m)
        s.xs, s.ys, s.zs, s.Vsite = S["xs"], S["ys"], S["zs"], S["V"]; s.Ns = len(s.Vsite)
        c = lambda a: np.where(a <= L // 2, a, a - L).astype(float)
        s.pos = np.stack([c(s.xs), c(s.ys), c(s.zs)])
        n1 = np.arange(-(L // 2) + 1, L // 2 + 1)
        N3 = np.stack(np.meshgrid(n1, n1, n1, indexing="ij"), -1).reshape(-1, 3)
        q = 2 * np.pi * N3 / L
        s.full = qc <= 0
        if s.full:      # the whole zone: one representative per class {q, q + (pi,pi,0), q + (pi,0,pi), q + (0,pi,pi)}
            h = L // 2; gs = np.array([[0, 0, 0], [h, h, 0], [h, 0, h], [0, h, h]])
            wrap = lambda v: (v + h - 1) % L - h + 1
            cand = np.stack([wrap(N3 + g) for g in gs], 1)                       # (L^3, 4, 3)
            key = (cand ** 2).sum(2) * 10 ** 7 + ((cand[..., 0] + h) * L + cand[..., 1] + h) * L + cand[..., 2] + h
            rep = cand[np.arange(len(N3)), key.argmin(1)]
            keep = (rep == N3).all(1)
            s._canon = {tuple(v): tuple(r) for v, r in zip(N3, rep)}
        else:
            keep = (q ** 2).sum(1) < qc ** 2
        s.n = N3[keep]; s.q = q[keep]; s.nq = len(s.q)
        s.index = {tuple(v): i for i, v in enumerate(s.n)}
        s.B, s.w, s.X, s.J, s.bad = band_data(model, s.q, m)
        s.nc, s.nb = s.B.shape[1], s.B.shape[2]; s.Bc = s.B.conj(); s.kin = s.w - m
        G = np.zeros((L, L, L)); G[s.xs, s.ys, s.zs] = s.Vsite
        FV = sfft.fftn(G, workers=WK); del G
        if s.full:
            s.N = L; Kq = FV / s.Ns
        else:
            dmax = int(np.abs(s.n).max()); s.N = sfft.next_fast_len(4 * dmax + 1)
            k1 = np.arange(-2 * dmax, 2 * dmax + 1)
            Kq = np.zeros((s.N, s.N, s.N), complex)
            Kq[np.ix_(k1 % s.N, k1 % s.N, k1 % s.N)] = FV[np.ix_(k1 % L, k1 % L, k1 % L)] / s.Ns
        del FV
        s.KF = sfft.fftn(Kq, workers=WK); del Kq
        s.gi = tuple((s.n % s.N).T)
        s.dim = s.nq * s.nb
    def conv(s, chi):            # chi (nq, nc) -> (V * chi) (nq, nc), componentwise
        out = np.empty_like(chi)
        for c0 in range(0, s.nc, 4):
            G = np.zeros((min(4, s.nc - c0), s.N, s.N, s.N), complex)
            for j in range(G.shape[0]): G[j][s.gi] = chi[:, c0 + j]
            G = sfft.ifftn(sfft.fftn(G, axes=(1, 2, 3), workers=WK) * s.KF[None], axes=(1, 2, 3), workers=WK)
            for j in range(G.shape[0]): out[:, c0 + j] = G[j][s.gi]
        return out
    def matvec(s, v):
        a = v.reshape(s.nq, s.nb)
        chi = np.einsum("qcb,qb->qc", s.B, a)
        Vc = s.conv(chi)
        if s.way == "S": Vc = Vc @ s.X.T
        return (s.kin * a + np.einsum("qcb,qc->qb", s.Bc, Vc)).reshape(-1)
    # ---- symmetry operations on chi (nq, nc): (R chi)(q) = D chi(R^-1 q); T chi(q) = D_T chi(-q)^*
    def perm(s, R):
        Rinv = np.rint(np.linalg.inv(R)).astype(int)
        if s.full:
            L = s.L; wrap = lambda v: tuple((np.asarray(v) + L // 2 - 1) % L - L // 2 + 1)
            return np.array([s.index[s._canon[wrap(Rinv @ v)]] for v in s.n])
        return np.array([s.index[tuple(Rinv @ v)] for v in s.n])
    def to_chi(s, a): return np.einsum("qcb,qb->qc", s.B, a.reshape(s.nq, s.nb))
    def to_a(s, chi): return np.einsum("qcb,qc->qb", s.Bc, chi).reshape(-1)
    # ---- real space, one vector at a time (for J^2, L^2, radius)
    def to_sites(s, chi):
        L = s.L; psi = np.zeros((s.nc, s.Ns), complex)
        for c in range(s.nc):
            G = np.zeros((L, L, L), complex); G[tuple((s.n % L).T)] = chi[:, c]
            psi[c] = sfft.ifftn(G, workers=WK)[s.xs, s.ys, s.zs] * (L ** 3 / math.sqrt(s.Ns))
        return psi
    def shift(s, p, ax, d):
        L = s.L; G = np.zeros((L, L, L), complex); G[s.xs, s.ys, s.zs] = p
        return np.roll(G, -d, axis=ax)[s.xs, s.ys, s.zs]
    def Jlabels(s, psi):
        r = s.pos; J2 = L2 = 0.0; Ja2 = [0.0, 0.0, 0.0]
        grads = [[(s.shift(psi[c], a, 2) - s.shift(psi[c], a, -2)) / 4 for c in range(s.nc)] for a in range(3)]
        for a in range(3):
            b, cc = (a + 1) % 3, (a + 2) % 3
            Lp = np.array([-1j * (r[b] * grads[cc][c] - r[cc] * grads[b][c]) for c in range(s.nc)])
            Jp = Lp + s.J[a] @ psi
            n2 = np.vdot(Jp, Jp).real; J2 += n2; Ja2[a] = n2; L2 += np.vdot(Lp, Lp).real
        rr = float((np.abs(psi) ** 2).sum(0) @ np.sqrt((r ** 2).sum(0)))
        return J2, L2, Ja2, rr

def solve(model, L, aB, m, way, k, qc, tag=""):
    t0 = time.time(); bx = Ball(model, L, aB, m, way, qc)
    op = LinearOperator((bx.dim, bx.dim), matvec=bx.matvec, dtype=complex)
    rng = np.random.default_rng(1)
    a = rng.normal(size=bx.dim) + 1j * rng.normal(size=bx.dim); b = rng.normal(size=bx.dim) + 1j * rng.normal(size=bx.dim)
    herm = abs(np.vdot(a, bx.matvec(b)) - np.vdot(bx.matvec(a), b)) / abs(np.vdot(a, bx.matvec(b)))
    t1 = time.time()
    ev, vec = eigsh(op, k=k, which="SA", tol=1e-10, ncv=max(2 * k + 1, 40), maxiter=50000, v0=a)
    t2 = time.time()
    # complete the degenerate spaces with the step's symmetries (Lanczos can miss a copy), then Rayleigh-Ritz
    D, R = sym_mats(model, m)
    P = {kk: bx.perm(r) for kk, r in R.items()}; Pm = bx.perm(-np.eye(3))
    Vs = [vec[:, i] for i in range(vec.shape[1])]
    extra = []
    for v in (Vs if (not os.environ.get('FS_NOCOMP')) and (not bx.full or bx.nq * bx.nb * len(Vs) * 6 * 16 < 1.5e9) else []):    # whole zone, large: no completion (memory); its symmetry is broken by the arbitrary picks anyway
        chi = bx.to_chi(v)
        for kk in R: extra.append(bx.to_a(chi[P[kk]] @ D[kk].T))
        extra.append(bx.to_a(np.conj(chi[Pm]) @ D["T"].T))
    Q, _ = np.linalg.qr(np.array(Vs + extra).T)
    HQ = np.array([bx.matvec(Q[:, i]) for i in range(Q.shape[1])]).T
    h = Q.conj().T @ HQ; h = (h + h.conj().T) / 2
    e2, c2 = np.linalg.eigh(h); vec2 = Q @ c2
    res = np.array([np.linalg.norm(HQ @ c2[:, i] - e2[i] * vec2[:, i]) for i in range(len(e2))])
    keep = e2 <= ev.max() + 1e-9
    e2, vec2, res = e2[keep], vec2[:, keep], res[keep]
    t3 = time.time()
    # clusters
    tol = 1e-8; clusters = []
    for i, e in enumerate(e2):
        if clusters and abs(e - e2[clusters[-1][-1]]) < tol: clusters[-1].append(i)
        else: clusters.append([i])
    # the remaining n-th root of unity in each D is fixed by the lowest level (taken as the reference s state:
    # chi(C4y) = +sqrt2 per doublet, chi(C3) = +1 per doublet, even parity); a convention, said in the notes
    v0 = vec2[:, clusters[0]]; c0 = [bx.to_chi(v0[:, j]) for j in range(len(clusters[0]))]
    for kk, n, target in (("C4y", 4, math.sqrt(2) / 2), ("C3", 3, 0.5), ("P", 2, 1.0)):
        if kk not in R: continue
        t = sum(np.vdot(v0[:, j], bx.to_a(c0[j][P[kk]] @ D[kk].T)) for j in range(len(c0))) / len(c0)
        best = min(range(n), key=lambda j: abs(t * np.exp(2j * np.pi * j / n) - target))
        D[kk] = D[kk] * np.exp(2j * np.pi * best / n)
    levels = []
    for cl in clusters:
        n = len(cl); V = vec2[:, cl]
        chis = [bx.to_chi(V[:, j]) for j in range(n)]
        tr = {}
        for kk in ("C4y", "C2x", "P") + (("C3",) if "C3" in R else ()):
            tr[kk] = complex(sum(np.vdot(V[:, j], bx.to_a(chis[j][P[kk]] @ D[kk].T)) for j in range(n)))
        wcont = float(sum((np.abs(V[:, j].reshape(bx.nq, bx.nb)[:, :2]) ** 2).sum() for j in range(n)) / n) if bx.nb == 4 else 1.0
        J2 = L2 = rr = 0.0; Ja2 = np.zeros(3)
        for j in range(n):
            psi = bx.to_sites(chis[j]); a_, b_, c_, d_ = bx.Jlabels(psi)
            J2 += a_ / n; L2 += b_ / n; Ja2 += np.array(c_) / n; rr += d_ / n
        edge = float(sum((np.abs(V[:, j].reshape(bx.nq, bx.nb)) ** 2).sum(1)[np.sqrt((bx.q ** 2).sum(1)) > 0.9 * qc].sum() for j in range(n)) / n)
        # share in the Gamma valley (|q| < 1.1 from the class of 0; the representatives of the whole zone are the shortest q of a class)
        gmask = np.sqrt((bx.q ** 2).sum(1)) < 1.1
        gshare = float(sum((np.abs(V[:, j].reshape(bx.nq, bx.nb)) ** 2).sum(1)[gmask].sum() for j in range(n)) / n)
        levels.append(dict(E=float(e2[cl[0]]), gshare=gshare, spread=float(e2[cl[-1]] - e2[cl[0]]), mult=n, res=float(res[cl].max()),
                           tr={kk: [v.real, v.imag] for kk, v in tr.items()}, wshare=wcont, J2=J2, L2=L2, Ja2=Ja2.tolist(), r=rr, edge=edge))
    out = dict(model=model, L=L, aB=aB, g=bx.g, m=m, way=way, k=k, qc=qc, nq=bx.nq, N=bx.N, herm=float(herm),
               E1c=-math.tan(m) * (bx.g / math.pi) ** 2 / 2, t_setup=t1 - t0, t_eig=t2 - t1, t_rr=t3 - t2,
               ev_lanczos=[float(x) for x in ev], levels=levels, nbad=int(bx.bad.sum()))
    fn = os.path.join(HERE, f"fs_res_{model}_{way}_L{L}_a{aB:g}_m{m:.3f}_q{qc:g}{tag}.json")
    json.dump(out, open(fn, "w")); return out

def show(o):
    print(f"== {o['model']} way {o['way']} L={o['L']} aB={o['aB']:g} m={o['m']:.4f} qc={o['qc']} nq={o['nq']} N={o['N']} herm={o['herm']:.1e} "
          f"E1c={o['E1c']:.6f} t={o['t_setup']:.0f}+{o['t_eig']:.0f}+{o['t_rr']:.0f}s nbad={o['nbad']}")
    s0 = o["levels"][0]
    for i, l in enumerate(o["levels"]):
        print(f" {i:2d} E={l['E']:+.7f} x{l['mult']} sp={l['spread']:.0e} res={l['res']:.0e} P={l['tr']['P'][0]/l['mult']:+.3f} "
              f"C4y={l['tr']['C4y'][0]/l['mult']:+.3f}{l['tr']['C4y'][1]/l['mult']:+.3f}i C2x={l['tr']['C2x'][0]/l['mult']:+.2f}{l['tr']['C2x'][1]/l['mult']:+.2f}i "
              + (f"C3={l['tr']['C3'][0]/l['mult']:+.3f} " if 'C3' in l['tr'] else "")
              + f"w={l['wshare']:.3f} G={l.get('gshare', 1):.3f} L2={l['L2']:.3f} J2={l['J2']:.3f} Jy2={l['Ja2'][1]:.3f} r={l['r']:.1f} edge={l['edge']:.1e}")
    sys.stdout.flush()

if __name__ == "__main__":
    a = sys.argv
    show(solve(a[1], int(a[2]), float(a[3]), float(a[4]), a[5], int(a[6]), float(a[7]), a[8] if len(a) > 8 else ""))
