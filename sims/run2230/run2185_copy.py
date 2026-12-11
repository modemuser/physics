"""run2185: one spin-1/2 walker of the walk bound to a fixed centre by the net's own kernel.

Model A ('walk'):   run 1803's 16-component pair step W(q) = exp(-i m X) (V_L(q) + V_R(q)), unchanged (lib03).
Model B ('control'): a four-component Dirac step with the same shell cos w = cos m cx cy cz and the cube's full
                    symmetry, W(q) = exp(-i m beta) (cos phi - i sin phi alpha.n(q)/|n|), n = (sx cy cz, cx sy cz,
                    cx cy sz) (CRY-734's first-order tick, normalised by hand: NOT a local walk; a control).
Bound states: the no-pair Hamiltonian on the positive-energy spin-1/2 bands,
    H = P [ (w(q) - m) + Vop ] P,   P(q) the band projector,
    way V: Vop = -g K(r)            (phase per tick, as run 1933)
    way S: Vop = -g K(r) X          (the kernel in the mass angle, m -> m - g K(r); X = the swap of the hands)
Usage: run.py <model A|B> <L> <aB> <m> <way V|S> <k> [tag]
"""
import sys, os, json, math, time, importlib.util
sys.dont_write_bytecode = True
import numpy as np
from scipy.sparse.linalg import LinearOperator, eigsh

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
_spec = importlib.util.spec_from_file_location("run1933", os.path.join(ROOT, "sims/run1933/run.py"))
r1933 = importlib.util.module_from_spec(_spec); _spec.loader.exec_module(r1933)

# ---------------------------------------------------------------- the two steps, per momentum
def model_A():
    sys.path.insert(0, os.path.join(ROOT, "sims/run1803"))
    cwd = os.getcwd(); os.chdir(os.path.join(ROOT, "sims/run1803"))
    import lib03
    os.chdir(cwd)
    J = [np.array(j) for j in lib03.JT]
    X = np.array(lib03.X16)
    cas = sum(j @ j for j in J).real
    return dict(name="A", nc=16, nb=4, U=lambda q, m: lib03.U_b(q, m), J=J, X=X, cas=cas)

def model_B():
    s0 = np.eye(2); sx = np.array([[0, 1], [1, 0]], complex); sy = np.array([[0, -1j], [1j, 0]]); sz = np.diag([1, -1]).astype(complex)
    Z2 = np.zeros((2, 2))
    al = [np.block([[s, Z2], [Z2, -s]]) for s in (sx, sy, sz)]
    be = np.block([[Z2, s0], [s0, Z2]]).astype(complex)
    J = [np.block([[s, Z2], [Z2, s]]) / 2 for s in (sx, sy, sz)]
    def U(q, m):
        q = np.asarray(q, float).reshape(-1, 3); c = np.cos(q); s = np.sin(q)
        n = np.stack([s[:, 0] * c[:, 1] * c[:, 2], c[:, 0] * s[:, 1] * c[:, 2], c[:, 0] * c[:, 1] * s[:, 2]], 1)
        nn = np.linalg.norm(n, axis=1); cphi = c.prod(1); sphi = np.sqrt(np.clip(1 - cphi ** 2, 0, 1))
        nh = np.where(nn[:, None] > 1e-12, n / np.maximum(nn, 1e-300)[:, None], np.array([0.0, 0.0, 1.0])[None])   # n = 0 lines (two cosines zero): direction set to z by hand
        U0 = cphi[:, None, None] * np.eye(4)[None] - 1j * sphi[:, None, None] * sum(nh[:, a, None, None] * al[a][None] for a in range(3))
        return (math.cos(m) * np.eye(4) - 1j * math.sin(m) * be)[None] @ U0
    return dict(name="B", nc=4, nb=2, U=U, J=J, X=be, cas=None)

def bands(M, L, m, chunk=40000):
    """B(q): orthonormal positive-energy spin-1/2 band vectors (L^3, nc, nb), w (L^3, nb)"""
    q1 = 2 * np.pi * np.fft.fftfreq(L)
    Q = np.stack(np.meshgrid(q1, q1, q1, indexing="ij"), -1).reshape(-1, 3)
    nc, nb = M["nc"], M["nb"]
    B = np.zeros((len(Q), nc, nb), complex); W = np.zeros((len(Q), nb))
    for i in range(0, len(Q), chunk):
        U = M["U"](Q[i:i + chunk], m)
        Uh = np.conj(np.swapaxes(U, 1, 2))
        Hh = (U + Uh) / 2 + 0.7 * (U - Uh) / 2j
        _, V = np.linalg.eigh(Hh)
        lam = np.einsum("mia,mij,mja->ma", V.conj(), U, V)
        E = -np.angle(lam)
        o = np.argsort(E, axis=1)
        E = np.take_along_axis(E, o, 1); V = np.take_along_axis(V, o[:, None, :], 2)
        if M["name"] == "A":
            B[i:i + chunk] = V[:, :, 9:13]; W[i:i + chunk] = E[:, 9:13]
            deg = np.where(np.abs(E[:, 12] - E[:, 8]) < 1e-9)[0]        # rest points: 5 states at +m
            for d in deg:
                S = V[d][:, 8:13]
                cw, cv = np.linalg.eigh(S.conj().T @ M["cas"] @ S)
                assert abs(cw[0]) < 1e-8 and np.allclose(cw[1:], 0.75, atol=1e-8), cw
                B[i + d] = S @ cv[:, 1:]; W[i + d] = E[d, 9:13]
        else:
            B[i:i + chunk] = V[:, :, 2:4]; W[i:i + chunk] = E[:, 2:4]
    return B, W

# ---------------------------------------------------------------- the box
class Box:
    def __init__(self, M, L, g, m, way, Lam=0.5):
        self.M, self.L, self.g, self.m, self.way, self.Lam = M, L, g, m, way, Lam
        S = r1933.setup(L, g, m)            # sites of the BCC net, V = -g K_inf (run 1933's, unchanged)
        self.xs, self.ys, self.zs, self.V = S["xs"], S["ys"], S["zs"], S["V"]
        c = lambda a: np.where(a <= L // 2, a, a - L).astype(float)
        self.pos = np.stack([c(self.xs), c(self.ys), c(self.zs)])
        self.Ms = len(self.V); self.nc = M["nc"]; self.dim = self.nc * self.Ms
        self.B, self.W = bands(M, L, m)
        self.Bc = self.B.conj()
    def fft(self, psi):           # (nc, Ms) -> amplitudes a (L^3, nb)
        L = self.L; G = np.zeros((self.nc, L, L, L), complex); G[:, self.xs, self.ys, self.zs] = psi
        chi = np.fft.fftn(G, axes=(1, 2, 3)).reshape(self.nc, -1)
        return np.einsum("qcb,cq->qb", self.Bc, chi)
    def ifft(self, a):            # amplitudes -> (nc, Ms)
        L = self.L; chi = np.einsum("qcb,qb->cq", self.B, a).reshape(self.nc, L, L, L)
        return np.fft.ifftn(chi, axes=(1, 2, 3))[:, self.xs, self.ys, self.zs]
    def Vop(self, p):
        if self.way == "V": return self.V[None] * p
        return self.M["X"] @ (self.V[None] * p)
    def matvec(self, v):
        psi = v.reshape(self.nc, self.Ms)
        a = self.fft(psi); pp = self.ifft(a)
        out = self.ifft((self.W - self.m) * a + self.fft(self.Vop(pp)))
        return (out + self.Lam * (psi - pp)).reshape(-1)
    # ---- labels
    def shift(self, p, ax, d):    # p(x + d e_ax) on the sublattice (d even)
        L = self.L; G = np.zeros((self.nc, L, L, L), complex); G[:, self.xs, self.ys, self.zs] = p
        return np.roll(G, -d, axis=ax + 1)[:, self.xs, self.ys, self.zs]
    def grad(self, p, ax): return (self.shift(p, ax, 2) - self.shift(p, ax, -2)) / 4
    def Jops(self, p):
        """(L_a + S_a) p and L_a p for a = x, y, z; L = -i r x grad (two-site central difference)"""
        g = [self.grad(p, a) for a in range(3)]; r = self.pos
        Lp = [-1j * (r[(a + 1) % 3][None] * g[(a + 2) % 3] - r[(a + 2) % 3][None] * g[(a + 1) % 3]) for a in range(3)]
        Jp = [Lp[a] + self.M["J"][a] @ p for a in range(3)]
        return Jp, Lp
    def parity(self, p, DP):      # (P p)(x) = D_P p(-x)
        L = self.L; G = np.zeros((self.nc, L, L, L), complex); G[:, self.xs, self.ys, self.zs] = p
        G = np.roll(G[:, ::-1, ::-1, ::-1], 1, axis=(1, 2, 3))
        return DP @ G[:, self.xs, self.ys, self.zs]

def parity_matrix(M, m):
    """the unitary D with D U(q) D^-1 = U(-q), unique up to a phase (null space of the linear system)"""
    rng = np.random.default_rng(0); qs = rng.uniform(-1, 1, (6, 3)); nc = M["nc"]
    U1 = M["U"](qs, m); U2 = M["U"](-qs, m); I = np.eye(nc)
    A = np.concatenate([np.kron(I, b) - np.kron(a.T, I) for a, b in zip(U1, U2)])
    u, s, vh = np.linalg.svd(A)
    assert s[-1] < 1e-9 and s[-2] > 1e-6, s[-3:]
    D = vh[-1].conj().reshape(nc, nc, order="F"); D = D / np.sqrt(abs(np.trace(D.conj().T @ D)) / nc)
    D2 = D @ D; ph = np.trace(D2) / nc; D = D / np.sqrt(ph)
    assert abs(D @ D - np.eye(nc)).max() < 1e-8
    return D

def solve(model, L, aB, m, way, k, tag=""):
    M = model_A() if model == "A" else model_B()
    g = math.pi / (math.tan(m) * aB)
    t0 = time.time(); bx = Box(M, L, g, m, way)
    op = LinearOperator((bx.dim, bx.dim), matvec=bx.matvec, dtype=complex)
    rng = np.random.default_rng(1)
    a = rng.normal(size=bx.dim) + 1j * rng.normal(size=bx.dim); b = rng.normal(size=bx.dim) + 1j * rng.normal(size=bx.dim)
    herm = abs(np.vdot(a, bx.matvec(b)) - np.vdot(bx.matvec(a), b)) / abs(np.vdot(a, bx.matvec(b)))
    ev, vec = eigsh(op, k=k, which="SA", tol=1e-10, ncv=min(bx.dim - 1, max(3 * k, 40)), maxiter=30000, v0=a)
    o = np.argsort(ev); ev, vec = ev[o], vec[:, o]
    DP = parity_matrix(M, m)
    E1c = -math.tan(m) * (g / math.pi) ** 2 / 2
    tol = 2e-7
    clusters = []
    for i, e in enumerate(ev):
        if clusters and abs(e - ev[clusters[-1][-1]]) < tol: clusters[-1].append(i)
        else: clusters.append([i])
    levels = []
    for cl in clusters:
        n = len(cl); J2 = L2 = Jy2 = par = rr = S2 = 0.0; Jx2 = Jz2 = 0.0
        for i in cl:
            p = vec[:, i].reshape(bx.nc, bx.Ms)
            Jp, Lp = bx.Jops(p)
            J2 += sum(np.vdot(x, x).real for x in Jp) / n; L2 += sum(np.vdot(x, x).real for x in Lp) / n
            Jx2 += np.vdot(Jp[0], Jp[0]).real / n; Jy2 += np.vdot(Jp[1], Jp[1]).real / n; Jz2 += np.vdot(Jp[2], Jp[2]).real / n
            par += np.vdot(p, bx.parity(p, DP)).real / n
            rr += float((np.abs(p) ** 2).sum(0) @ np.sqrt((bx.pos ** 2).sum(0))) / n
        levels.append(dict(E=float(ev[cl[0]]), spread=float(ev[cl[-1]] - ev[cl[0]]), mult=n, J2=J2, L2=L2, Jx2=Jx2, Jy2=Jy2, Jz2=Jz2,
                           parity=par, r=rr, idx=cl))
    # fix the overall sign of parity so that the lowest level is even
    sg = 1.0 if levels[0]["parity"] > 0 else -1.0
    for l in levels: l["parity"] *= sg
    # dipole strengths between clusters: S(a,b) = sum over states and directions |<b| r_mu |a>|^2
    dip = []
    for ia, la in enumerate(levels):
        for ib, lb in enumerate(levels):
            if ib >= ia: continue
            s = 0.0; per = [0.0, 0.0, 0.0]
            for i in la["idx"]:
                pi = vec[:, i].reshape(bx.nc, bx.Ms)
                for j in lb["idx"]:
                    pj = vec[:, j].reshape(bx.nc, bx.Ms)
                    rho = (pj.conj() * pi).sum(0)
                    for mu in range(3):
                        v = abs(rho @ bx.pos[mu]) ** 2; s += v; per[mu] += v
            dip.append(dict(up=ia, down=ib, S=s, per=per, dE=la["E"] - lb["E"]))
    res = dict(model=model, L=L, aB=aB, g=g, m=m, way=way, k=k, herm=float(herm), E1c=E1c, time=time.time() - t0,
               ev=[float(e) for e in ev], levels=levels, dipole=dip)
    fn = os.path.join(HERE, f"res_{model}_{way}_L{L}_a{aB:g}_m{m:.3f}{tag}.json")
    json.dump(res, open(fn, "w"))
    return res

def show(res):
    print(f"== model {res['model']} way {res['way']} L={res['L']} aB={res['aB']:g} g={res['g']:.4f} m={res['m']:.4f} "
          f"herm={res['herm']:.1e} E1c={res['E1c']:.6f} t={res['time']:.0f}s")
    for i, l in enumerate(res["levels"]):
        print(f" {i:2d} E={l['E']:+.7f} E/E1c={l['E'] / res['E1c']:.4f} x{l['mult']} spread={l['spread']:.1e} par={l['parity']:+.3f} "
              f"L2={l['L2']:.3f} J2={l['J2']:.3f} Jx2,Jy2,Jz2={l['Jx2']:.3f},{l['Jy2']:.3f},{l['Jz2']:.3f} r={l['r']:.2f}")
    sys.stdout.flush()

if __name__ == "__main__":
    model, L, aB, m, way, k = sys.argv[1], int(sys.argv[2]), float(sys.argv[3]), float(sys.argv[4]), sys.argv[5], int(sys.argv[6])
    tag = sys.argv[7] if len(sys.argv) > 7 else ""
    show(solve(model, L, aB, m, way, k, tag))
