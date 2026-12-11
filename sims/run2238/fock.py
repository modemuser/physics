"""Run 2238, part A: the net's atom states in momentum space against Fock's forms on S^3.

phi_net(q) = sum over the full box of f(x) e^{-i q.x}; on the octant with the mirrors' parities this is
   sum_oct w f prod_i trig_i(q_i x_i)   (trig = cos on an even axis, sin on an odd axis; the factor (-i)^#odd dropped).
Fock: xi = ((p0^2 - p^2), 2 p0 p)/(p0^2 + p^2); phi = (p0^2 + p^2)^-2 Y(xi):
   1s: Y = 1;   2s: Y = -xi_4  (phi prop. to (p^2 - p0^2)/(p0^2+p^2)^3);   2p_z: Y = xi_z (phi prop. to p_z/(p0^2+p^2)^3).
Quadrature on the ball |p| < PMAX: p = P tan(chi/2) (Gauss-Legendre in chi) x a Fibonacci sphere of directions.
Usage: fock.py aB   (reads vec/a<aB>_L256_{eee,eeo}.npz)  -> fock_a<aB>.json, prints a summary
"""
import sys, os, json, math
sys.dont_write_bytecode = True
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
PMAX = 2.0

def load(aB, par, L=256):
    d = np.load(os.path.join(HERE, "vec", f"a{aB:g}_L{L}_{par}.npz"))
    return d

def octgrid(d, i, f=None):
    """Return (A, axes): A[x,y,z] = w f on the octant grid (zeros off the sublattice), axes = coordinate arrays."""
    L = int(d["L"]); h = L // 2; par = str(d["par"])
    axes = [np.arange(0, h + 1) if p == 'e' else np.arange(1, h) for p in par]
    A = np.zeros(tuple(len(a) for a in axes))
    w = d["w"]
    if f is None:
        f = d["vec"][:, i] / np.sqrt(w)
    ix = [np.asarray(c) - (0 if p == 'e' else 1) for c, p in zip((d["x"], d["y"], d["z"]), par)]
    A[ix[0], ix[1], ix[2]] = w * f
    return A, axes, par

def phi_at(A, axes, par, Q, chunk=1500):
    """phi(q) for an array Q (N,3) by contracting the octant grid axis by axis."""
    out = np.empty(len(Q))
    trig = lambda p: np.cos if p == 'e' else np.sin
    for s in range(0, len(Q), chunk):
        q = Q[s:s + chunk]
        Cz = trig(par[2])(np.outer(axes[2], q[:, 2]))          # (nz, nq)
        T = A.reshape(-1, A.shape[2]) @ Cz                     # (nx*ny, nq)
        T = T.reshape(A.shape[0], A.shape[1], -1)
        Cy = trig(par[1])(np.outer(axes[1], q[:, 1]))          # (ny, nq)
        U = np.einsum('xyq,yq->xq', T, Cy)
        Cx = trig(par[0])(np.outer(axes[0], q[:, 0]))
        out[s:s + chunk] = np.einsum('xq,xq->q', U, Cx)
    return out

def fib_sphere(n):
    i = np.arange(n) + 0.5
    th = np.arccos(1 - 2 * i / n); ph = math.pi * (1 + 5 ** 0.5) * i
    return np.stack([np.sin(th) * np.cos(ph), np.sin(th) * np.sin(ph), np.cos(th)], 1)

def quad(P, nchi=96, ndir=400):
    """Nodes and weights for d^3p on |p| < PMAX, with p = P tan(chi/2)."""
    cmax = 2 * math.atan(PMAX / P)
    t, wt = np.polynomial.legendre.leggauss(nchi)
    chi = 0.5 * cmax * (t + 1); wchi = 0.5 * cmax * wt
    p = P * np.tan(chi / 2); dp = P * 0.5 / np.cos(chi / 2) ** 2
    dirs = fib_sphere(ndir)
    Q = (p[:, None, None] * dirs[None, :, :]).reshape(-1, 3)
    W = (wchi * dp * p ** 2)[:, None] * np.full(ndir, 4 * math.pi / ndir)[None, :]
    return Q, W.ravel()

def fock_form(state, Q, p0):
    p2 = np.sum(Q ** 2, 1)
    if state == '1s': return 1 / (p0 ** 2 + p2) ** 2
    if state == '2s': return (p2 - p0 ** 2) / (p0 ** 2 + p2) ** 3
    if state == '2pz': return Q[:, 2] / (p0 ** 2 + p2) ** 3

def xi(Q, p0):
    p2 = np.sum(Q ** 2, 1); den = p0 ** 2 + p2
    return np.column_stack([2 * p0 * Q / den[:, None], (p0 ** 2 - p2) / den])   # (x, y, z, 4)

def ov(a, b, W):
    return float(np.sum(W * a * b) / math.sqrt(np.sum(W * a * a) * np.sum(W * b * b)))

def cont_sample(state, d, aB, i_par):
    """Continuum hydrogen sampled on the net's octant sites, returned as the octant grid of w f (normalised)."""
    x, y, z, w = d["x"].astype(float), d["y"].astype(float), d["z"].astype(float), d["w"]
    r = np.sqrt(x * x + y * y + z * z)
    f = {'1s': np.exp(-r / aB), '2s': (1 - r / (2 * aB)) * np.exp(-r / (2 * aB)), '2pz': z * np.exp(-r / (2 * aB))}[state]
    f = f / math.sqrt(np.sum(w * f * f))
    return f

if __name__ == "__main__":
    aB = float(sys.argv[1]); M = 1.0
    SAMPLED = len(sys.argv) > 2 and sys.argv[2] == "sampled"   # control: continuum hydrogen sampled on the sites
    de, do = load(aB, 'eee'), load(aB, 'eeo')
    states = {'1s': (de, 0, 1), '2s': (de, 1, 2), '2pz': (do, 0, 2)}
    out = dict(aB=aB, PMAX=PMAX, states={})
    for name, (d, i, n) in states.items():
        A, axes, par = octgrid(d, i, cont_sample(name, d, aB, i) if SAMPLED else None)
        E = float(d["E"][i]) if not SAMPLED else -M / (2 * (n * aB) ** 2)
        p0c = 1 / (n * aB * M); p0e = math.sqrt(-2 * M * E)
        # position-space overlap with the continuum state sampled on the sites (Parseval's twin)
        fc = cont_sample(name, d, aB, i)
        v = d["vec"][:, i]; fnet = v / np.sqrt(d["w"])
        ovx = float(np.sum(d["w"] * fnet * fc))
        rec = dict(E_over_E1c=E / (-1 / (2 * M * aB ** 2)), p0_cont=p0c, p0_net=p0e, overlap_position=abs(ovx))
        Q, W = quad(p0c)
        ph = phi_at(A, axes, par, Q)
        rec["captured"] = float(np.sum(W * ph ** 2) / ((2 * math.pi) ** 3 / 4))   # share of the BZ norm in the ball
        for tag, p0 in (("cont", p0c), ("net", p0e)):
            F = fock_form(name, Q, p0)
            rec[f"overlap_p_{tag}"] = abs(ov(ph, F, W))
        # best p0 by a scan
        scan = []
        for s in np.linspace(0.9, 1.15, 26):
            scan.append((abs(ov(ph, fock_form(name, Q, p0c * s), W)), s))
        best = max(scan); rec["p0_best_over_cont"] = best[1]; rec["overlap_p_best"] = best[0]
        p0b = p0c * best[1]
        # --- on Fock's sphere, with p0 = p0c, p0e, p0b: <u> = <xi_4> under |phi|^2 d^3p, and the S^3 function
        for tag, p0 in (("cont", p0c), ("net", p0e), ("best", p0b)):
            X = xi(Q, p0); u = X[:, 3]; F = fock_form(name, Q, p0)
            nrm = np.sum(W * ph ** 2); nF = np.sum(W * F ** 2)
            rec[f"mean_u_{tag}"] = float(np.sum(W * ph ** 2 * u) / nrm)
            rec[f"mean_u_fock_{tag}"] = float(np.sum(W * F ** 2 * u) / nF)
            # S^3 function Phi = phi (p0^2+p^2)^2 ; flat S^3 measure dOmega_3 = (2 p0/(p0^2+p^2))^3 d^3p
            den = p0 ** 2 + np.sum(Q ** 2, 1)
            Phi = ph * den ** 2; dO = W * (2 * p0 / den) ** 3
            basis = [np.ones_like(u)] if n == 1 else [X[:, 3], X[:, 0], X[:, 1], X[:, 2]]
            G = np.array([[np.sum(dO * a * b) for b in basis] for a in basis])
            c = np.linalg.solve(G, np.array([np.sum(dO * a * Phi) for a in basis]))
            proj = float(c @ G @ c); tot = float(np.sum(dO * Phi ** 2))
            rec[f"S3_share_in_level_{tag}"] = proj / tot
            rec[f"S3_coeffs_{tag}"] = [float(t) for t in c]
            rec[f"S3_volume_{tag}"] = float(np.sum(dO))   # 2 pi^2 if the cap is whole
            # the same with the L2 norm of phi fixed to one on the ball (so 2s and 2p are comparable)
            rec[f"S3_coeffs_L2norm_{tag}"] = [float(t / math.sqrt(nrm)) for t in c]
        # --- place by place: phi_net/phi_Fock - 1 along directions, scale fixed by least squares on the ball
        F = fock_form(name, Q, p0e); lam = np.sum(W * ph * F) / np.sum(W * F * F)
        dirs = {'100': (1, 0, 0), '110': (1, 1, 0), '111': (1, 1, 1), '012': (0, 1, 2), '001': (0, 0, 1), '101': (1, 0, 1)}
        if name == '2pz': dirs = {k: v for k, v in dirs.items() if v[2] != 0}
        pr = np.array([0.02, 0.05, 0.1, 0.2, 0.3, 0.5, 0.7, 1.0]) * 1.0
        rows = {}
        for k, dv in dirs.items():
            e = np.array(dv, float); e /= np.linalg.norm(e)
            Qd = pr[:, None] * e[None, :]
            pn = phi_at(A, axes, par, Qd); Fd = lam * fock_form(name, Qd, p0e)
            rows[k] = [float(t) for t in (pn / Fd - 1)]
        rec["ratio_minus_1"] = dict(p=list(map(float, pr)), by_dir=rows,
                                    fock_abs_rel=[float(abs(lam * fock_form(name, (pp * np.array([[0, 0, 1.0]])), p0e)[0]) /
                                                        abs(lam * fock_form(name, np.array([[0, 0, p0e]]), p0e)[0])) for pp in pr])
        out["states"][name] = rec
        print(name, json.dumps({k: (round(v, 6) if isinstance(v, float) else v) for k, v in rec.items() if k != "ratio_minus_1"}), flush=True)
        for k, r in rows.items():
            print("   ", k, " ".join(f"{t:+.4f}" for t in r), flush=True)
    json.dump(out, open(os.path.join(HERE, f"fock_a{aB:g}{'_sampled' if SAMPLED else ''}.json"), "w"), indent=1)
