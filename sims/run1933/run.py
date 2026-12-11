import sys, os, json, math, time
sys.dont_write_bytecode = True
import numpy as np
from scipy.sparse.linalg import LinearOperator, eigsh

OUT = os.path.dirname(os.path.abspath(__file__))
G0 = math.gamma(0.25) ** 4 / (4 * math.pi ** 3)

_KINF = {}
def kinf_table(L2=256, Rmax=40.0):
    """Infinite-net K(x,y,z) for 0<=x,y,z<=64 (sublattice sites) from a big periodic box: K_L2 - b r^2 + c fitted to 1/(pi r) on 12<=r<=40.
    Returns function of arrays (|dx|,|dy|,|dz|)."""
    if "k" in _KINF:
        return _KINF["k"]
    q = 2 * np.pi * np.fft.fftfreq(L2)
    qh = 2 * np.pi * np.fft.rfftfreq(L2)
    c = np.cos(q)[:, None, None] * np.cos(q)[None, :, None] * np.cos(qh)[None, None, :]
    lam = 1 - c
    del c
    mk = lam > 1e-12
    inv = np.zeros_like(lam); inv[mk] = 1 / (2 * lam[mk])
    del lam
    K = np.fft.irfftn(inv, s=(L2, L2, L2), axes=(0, 1, 2))
    del inv
    n = int(Rmax) + 1
    Ks = K[:n, :n, :n].copy()
    del K
    X, Y, Z = np.indices((n, n, n))
    sub = (X % 2 == Y % 2) & (Y % 2 == Z % 2)
    R = np.sqrt(X ** 2 + Y ** 2 + Z ** 2)
    fit = sub & (R >= 12) & (R <= 38)
    A = np.stack([R[fit] ** 2, np.ones(fit.sum())], 1)
    y = 1 / (np.pi * R[fit]) - Ks[fit]
    (b, cc), *_ = np.linalg.lstsq(A, y, rcond=None)
    # note: K_inf = K_L2 + cc + b r^2 with y = 1/(pi r) - K_L2 = b r^2 + cc
    res = np.max(np.abs(A @ np.array([b, cc]) - y))
    Kinf = Ks + cc + b * R ** 2
    _KINF["k"] = (Kinf, n, dict(b=float(b), c=float(cc), fitres=float(res), K0=float(Kinf[0, 0, 0]), G0half=G0 / 2))
    return _KINF["k"]

def setup(L, g, m):
    Kinf, n, info = kinf_table()
    ii = np.indices((L, L, L), dtype=np.int32).reshape(3, -1)
    sel = (ii[0] % 2 == ii[1] % 2) & (ii[1] % 2 == ii[2] % 2)
    xs, ys, zs = ii[0][sel], ii[1][sel], ii[2][sel]
    del ii, sel
    d = lambda a: np.abs(np.where(a <= L // 2, a, a - L))
    dx, dy, dz = d(xs), d(ys), d(zs)
    r = np.sqrt(dx.astype(float) ** 2 + dy ** 2 + dz ** 2)
    Kv = np.where(r < n - 1, Kinf[np.minimum(dx, n - 1), np.minimum(dy, n - 1), np.minimum(dz, n - 1)], 1 / (np.pi * np.maximum(r, 1e-9)))
    V = -g * Kv
    q = 2 * np.pi * np.fft.fftfreq(L)
    qh = 2 * np.pi * np.fft.rfftfreq(L)
    cphi = np.cos(q)[:, None, None] * np.cos(q)[None, :, None] * np.cos(qh)[None, None, :]
    Eq = np.arccos(np.clip(math.cos(m) * cphi, -1, 1)) - m
    return dict(L=L, xs=xs, ys=ys, zs=zs, r=r, V=V, Eq=Eq, Delta=info["c"], info=info)

def H0(S, psi):
    L = S["L"]
    grid = np.zeros((L, L, L)); grid[S["xs"], S["ys"], S["zs"]] = psi
    t = np.fft.irfftn(S["Eq"] * np.fft.rfftn(grid), s=(L, L, L), axes=(0, 1, 2))
    return t[S["xs"], S["ys"], S["zs"]]

def run(L, g, m, k=18, ncv=60):
    S = setup(L, g, m)
    M = len(S["V"])
    mv = lambda p: H0(S, p) + S["V"] * p
    op = LinearOperator((M, M), matvec=mv, dtype=float)
    rng = np.random.default_rng(1)
    # Hermiticity check
    a, b = rng.normal(size=M), rng.normal(size=M)
    herm = abs(a @ mv(b) - b @ mv(a)) / abs(a @ mv(b))
    t0 = time.time()
    ev, vec = eigsh(op, k=k, which="SA", tol=1e-9, ncv=min(M - 1, ncv), maxiter=20000, v0=rng.normal(size=M))
    o = np.argsort(ev); ev, vec = ev[o], vec[:, o]
    # cubic labels per cluster
    clusters = []
    for i, e in enumerate(ev):
        if clusters and abs(e - ev[clusters[-1][-1]]) < 2e-7 * 1 + 1e-4 * abs(e) * 0 + 1e-9:
            clusters[-1].append(i)
        else:
            clusters.append([i])
    out = []
    for cl in clusters:
        V = vec[:, cl]
        lab = irrep(S, V)
        # observables on first member averaged
        T = np.mean([vec[:, i] @ H0(S, vec[:, i]) for i in cl])
        Vv = np.mean([vec[:, i] @ (S["V"] * vec[:, i]) for i in cl])
        rr = np.mean([vec[:, i] ** 2 @ S["r"] for i in cl])
        out.append(dict(E=float(ev[cl[0]]), E_all=[float(ev[i]) for i in cl], mult=len(cl), label=lab, T=float(T), Vexp=float(Vv), r=float(rr)))
    return dict(L=L, g=g, m=m, M=M, herm=float(herm), time=time.time() - t0, levels=out, Delta=float(S["Delta"]))

def op_index(S, f):
    """permutation of site indices under coordinate map f acting on centered coords"""
    L = S["L"]
    key = {}
    for i, (x, y, z) in enumerate(zip(S["xs"], S["ys"], S["zs"])):
        key[(x, y, z)] = i
    P = np.array([key[tuple(int(v) % L for v in f(x, y, z))] for x, y, z in zip(S["xs"], S["ys"], S["zs"])])
    return P

_cache = {}
def irrep(S, V):
    L = S["L"]
    if L not in _cache:
        fs = {
            "E": lambda x, y, z: (x, y, z),
            "C3": lambda x, y, z: (y, z, x),
            "C2": lambda x, y, z: (-x, -y, z),
            "C4": lambda x, y, z: (-y, x, z),
            "C2p": lambda x, y, z: (y, x, -z),
            "i": lambda x, y, z: (-x, -y, -z),
        }
        _cache[L] = {k: op_index(S, f) for k, f in fs.items()}
    P = _cache[L]
    ch = {k: float(np.trace(V.T @ V[P[k]])) for k in P}  # (R psi)(x) = psi(R^-1 x) up to class
    n = len(V[0])
    # characters of O (classes E, C3, C2, C4, C2')
    tab = {"A1": (1, 1, 1, 1, 1), "A2": (1, 1, 1, -1, -1), "E": (2, -1, 2, 0, 0), "T1": (3, 0, -1, 1, -1), "T2": (3, 0, -1, -1, 1)}
    wts = (1, 8, 3, 6, 6)
    chv = (ch["E"], ch["C3"], ch["C2"], ch["C4"], ch["C2p"])
    res = []
    for nm, t in tab.items():
        mult = sum(w * c * tt for w, c, tt in zip(wts, chv, t)) / 24
        if abs(mult) > 0.3:
            res.append(f"{round(mult)}{nm}")
    par = "g" if ch["i"] > 0 else "u"
    return "+".join(res) + par

if __name__ == "__main__":
    L = int(sys.argv[1]); aB = float(sys.argv[2]); m = math.pi / 4
    mode = sys.argv[3] if len(sys.argv) > 3 else "run"
    g = math.pi / (math.tan(m) * aB)
    r = run(L, g, m, k=int(os.environ.get('KEIG', 18)), ncv=int(os.environ.get('NCV', 60)))
    r["aB"] = aB
    with open(os.path.join(OUT, f"res_L{L}_a{aB:g}.json"), "w") as f:
        json.dump(r, f)
    print(L, aB, g, "herm", r["herm"], "t", round(r["time"], 1))
    E1 = -math.tan(m) * (g / math.pi) ** 2 / 2
    print("continuum E1", E1)
    for l in r["levels"]:
        print(f"{l['E']:.6f} x{l['mult']} {l['label']} E/E1c={l['E']/E1:.4f} r={l['r']:.2f}")
