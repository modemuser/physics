"""run2194: the walk (A4) and the control B bound by a SHORT-RANGE well with an attractive scalar and a repulsive vector:

    H = P [ (w(q) - m) - g_s f(r) X + g_v f(r) ] P ,   g_v = r_v g_s ,   (g_s - g_v) f(0) = D fixed

f = Woods-Saxon 1/(1 + exp((r - R)/d)) (put in), or the net's kernel screened, pi K(r) exp(-mu r) (a second shape),
or a folded Yukawa (a uniform sphere of radius R convolved with e^{-mu r}/r, f(0) = 1; the third shape, added after
the plain Yukawa bound only its 1s).
The solver is run 2191's (Ball2, full(): Lanczos, completion by the step's symmetries, Rayleigh-Ritz, J^2, L^2, parity),
itself run 2187's; both imported read-only. Only the site potential is replaced: run 1933's setup() is swapped for one
that returns f on the body-centred sites (minimum image in the periodic box); the Ball is built with V_site = -f, so
lam = g_s and rv = r_v give exactly the H above.

Usage:
  run.py scan <model> <L> <qc> <shape> <D> <k> <rv,rv,...>      shape: ws:R:d  or  yk:mu:c (c = g_s at rv = 0, else D)
  run.py analyse                                                 reads res_*.json, writes out_table.txt to stdout
"""
import sys, os, json, math, time, glob, importlib.util
sys.dont_write_bytecode = True
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(os.path.dirname(HERE))


def load_solver():
    s = importlib.util.spec_from_file_location("r2191", os.path.join(ROOT, "sims/run2191/run.py"))
    G = importlib.util.module_from_spec(s); s.loader.exec_module(G)
    return G


def make_setup(shape, R1933):
    kind, a, b = shape.split(":"); a, b = float(a), float(b)
    def setup(L, g, m):
        ii = np.indices((L, L, L), dtype=np.int32).reshape(3, -1)
        sel = (ii[0] % 2 == ii[1] % 2) & (ii[1] % 2 == ii[2] % 2)
        xs, ys, zs = ii[0][sel], ii[1][sel], ii[2][sel]; del ii, sel
        dd = lambda v: np.abs(np.where(v <= L // 2, v, v - L))
        dx, dy, dz = dd(xs), dd(ys), dd(zs)
        r = np.sqrt(dx.astype(float) ** 2 + dy ** 2 + dz ** 2)
        if kind == "ws":
            f = 1.0 / (1.0 + np.exp((r - a) / b))
        elif kind == "fy":   # folded Yukawa: a uniform sphere of radius b convolved with e^{-mu r}/r (mu = a), on the cubic grid, f(0) = 1
            n1 = np.fft.fftfreq(L) * 2 * np.pi
            q = np.sqrt(n1[:, None, None] ** 2 + n1[None, :, None] ** 2 + n1[None, None, :] ** 2)
            qs = np.maximum(q, 1e-12)
            sph = np.where(q > 1e-9, 4 * np.pi * (np.sin(qs * b) - qs * b * np.cos(qs * b)) / qs ** 3, 4 * np.pi * b ** 3 / 3)
            F = np.fft.ifftn(sph * 4 * np.pi / (q ** 2 + a ** 2)).real; del q, qs, sph
            F = F / F[0, 0, 0]
            f = F[xs, ys, zs]; del F
        else:   # the net's kernel K (run 1933's table, -> 1/(pi r)), times pi, screened
            Kinf, n, info = R1933.kinf_table()
            Kv = np.where(r < n - 1, Kinf[np.minimum(dx, n - 1), np.minimum(dy, n - 1), np.minimum(dz, n - 1)], 1 / (np.pi * np.maximum(r, 1e-9)))
            f = np.pi * Kv * np.exp(-a * r)
        return dict(L=L, xs=xs, ys=ys, zs=zs, r=r, V=-f)
    f0 = (1.0 / (1.0 + math.exp(-a / b))) if kind == "ws" else (1.0 if kind == "fy" else math.pi * 0.6966034785944007)
    return setup, f0


# ---------------------------------------------------------------- labels and groups
LS = "spdfghi"


def lval(lv):
    even = lv["P"] > 0; L2 = lv["L2"]
    if even: return 0 if L2 < 3 else (2 if L2 < 13 else (4 if L2 < 31 else 6))
    return 1 if L2 < 6 else (3 if L2 < 21 else 5)


def jval(lv):
    J2 = lv["J2"]
    for t, j2 in ((2.3, 1), (6, 3), (12, 5), (20, 7), (30, 9), (42, 11)):
        if J2 < t: return j2
    return 13


def groups(o):
    """(l, 2j) groups of 2j+1 states per kind, in energy order; n counted within (l, 2j); cubic levels merged"""
    per = 1 if o["model"] == "B" else 2      # A4: every state twice (the second spin 1/2, CRY-1979); its levels split by D4h
    open_ = {}; done = []
    for lv in o["levels"]:
        l, j2 = lval(lv), jval(lv)
        key = (l, j2)
        for _ in range(lv["mult"]):
            g = open_.setdefault(key, dict(l=l, j2=j2, E=[], lv=[]))
            g["E"].append(lv["E"]); g["lv"].append(lv)
            if len(g["E"]) == (j2 + 1) * per:
                g["n"] = 1 + sum(1 for x in done if (x["l"], x["j2"]) == key)
                g["Ec"] = sum(g["E"]) / len(g["E"]); g["Emin"], g["Emax"] = min(g["E"]), max(g["E"])
                g["L2"] = sum(x["L2"] for x in g["lv"]) / len(g["lv"]); g["J2"] = sum(x["J2"] for x in g["lv"]) / len(g["lv"])
                g["r"] = sum(x["r"] for x in g["lv"]) / len(g["lv"])
                g["spread"] = g["Emax"] - g["Emin"]
                done.append(g); del open_[key]
    left = sum(len(g["E"]) for g in open_.values())
    # n by radial order within l (both j): nuclear convention 1s, 1p, 1d, 2s ...
    done.sort(key=lambda g: g["Ec"])
    return done, left, open_


def name(g): return f"{g['n']}{LS[g['l']]}{g['j2']}/2"


def analyse(o, frac=1.5, top=6):
    gs, left, op = groups(o)
    Emax_complete = min([min(g["E"]) for g in op.values()], default=1e9)   # an unfinished group above: stop below it
    gs = [g for g in gs if g["Emax"] < Emax_complete and g["Ec"] < 0]       # bound (below the free threshold) and complete
    cum = 0; rows = []
    for i, g in enumerate(gs):
        cum += g["j2"] + 1
        gap = (gs[i + 1]["Emin"] - g["Emax"]) if i + 1 < len(gs) else None
        rows.append(dict(name=name(g), Ec=g["Ec"], spread=g["spread"], cum=cum, gap=gap, r=g["r"], L2=g["L2"], J2=g["J2"]))
    cents = [g["Ec"] for g in gs]
    mean = (cents[-1] - cents[0]) / (len(cents) - 1) if len(cents) > 1 else None
    big = [(r["cum"], r["gap"]) for r in rows if r["gap"] is not None and mean and r["gap"] > frac * mean]
    ranked = sorted([(r["cum"], r["gap"]) for r in rows if r["gap"] is not None], key=lambda x: -x[1])[:top]
    # spin-orbit splits and the major-shell spacing (N = 2(n - 1) + l)
    E = {}
    for g in gs: E[(g["n"], g["l"], g["j2"])] = g
    split = {}
    for l in range(1, 6):
        a, b = E.get((1, l, 2 * l + 1)), E.get((1, l, 2 * l - 1))
        if a and b: split[LS[l]] = b["Ec"] - a["Ec"]
    shells = {}
    for g in gs:
        N = 2 * (g["n"] - 1) + g["l"]; shells.setdefault(N, []).append(g)
    cen = {}
    for N, lst in shells.items():
        full = sum(g["j2"] + 1 for g in lst)
        if full == (N + 1) * (N + 2):
            cen[N] = sum((g["j2"] + 1) * g["Ec"] for g in lst) / full
    hw = {N: cen[N] - cen[N - 1] for N in cen if N - 1 in cen}
    return dict(rows=rows, mean=mean, big=big, ranked=ranked, split=split, cen=cen, hw=hw, left=left, ngroups=len(gs))


def report(o, fh=sys.stdout):
    a = analyse(o)
    P = lambda *x: print(*x, file=fh)
    P(f"== {o['model']} L={o['L']} qc={o['qc']} shape={o['shape']} D={o['D']} rv={o['rv']} g_s={o['lam']:.5f} g_v={o['lam']*o['rv']:.5f} "
      f"herm={o['herm']:.1e} t={o['t_all']:.0f}s levels={len(o['levels'])} unfinished={a['left']}")
    for r in a["rows"]:
        P(f"   {r['name']:7s} Ec={r['Ec']:+.6f} sp={r['spread']:.1e} r={r['r']:5.1f} L2={r['L2']:6.2f} J2={r['J2']:6.2f} cum {r['cum']:3d}  gap above "
          + (f"{r['gap']:+.5f}" if r['gap'] is not None else "  --"))
    P(f"   mean centroid spacing {a['mean']:.5f}; gaps > 1.5 x mean (cum: gap/mean): "
      + ", ".join(f"{c} ({g / a['mean']:.1f})" for c, g in a["big"]))
    P("   ranked gaps (cum: gap/mean): " + ", ".join(f"{c} ({g / a['mean']:.1f})" for c, g in a["ranked"]))
    P("   shell centroids N: " + ", ".join(f"{N}:{v:+.5f}" for N, v in sorted(a["cen"].items()))
      + " | hw: " + ", ".join(f"{N-1}->{N}:{v:.5f}" for N, v in sorted(a["hw"].items())))
    hwm = sum(a["hw"].values()) / len(a["hw"]) if a["hw"] else None
    P("   spin-orbit Delta_l = E(j=l-1/2) - E(j=l+1/2): " + ", ".join(
        f"{k}:{v:+.5f}" + (f" ({v / hwm:.3f} hw)" if hwm else "") + f" /(2l+1)={v / (2 * LS.index(k) + 1):+.6f}" for k, v in a["split"].items()))
    fh.flush()
    return a


def lowest(bx, k):
    from scipy.sparse.linalg import LinearOperator, eigsh
    op = LinearOperator((bx.dim, bx.dim), matvec=bx.matvec, dtype=complex)
    v0 = np.random.default_rng(1).normal(size=bx.dim) + 0j
    return np.sort(eigsh(op, k=k, which="SA", tol=1e-9, ncv=max(2 * k + 1, 30), maxiter=50000, v0=v0, return_eigenvectors=False))


if __name__ == "__main__":
    A = sys.argv
    if A[1] == "scan":
        model, L, qc, shape, D, k = A[2], int(A[3]), float(A[4]), A[5], float(A[6]), int(A[7])
        rvs = [float(x) for x in A[8].split(",")]
        target = float(A[9]) if len(A) > 9 else None       # optional: match the 1s energy at rv = 0 (secant on g_s)
        G = load_solver(); R = G.R
        setup, f0 = make_setup(shape, R.r1933)
        R.r1933.setup = setup
        t0 = time.time()
        bx = G.Ball2(model, L, 2.0, math.pi / 4, qc)
        print(f"# {model} L={L} qc={qc} shape={shape} f(0)={f0:.6f} D={D}: nq={bx.nq} dim={bx.dim} N={bx.N} ({time.time()-t0:.0f}s)"); sys.stdout.flush()
        per = 2 if model == "B" else 4
        if target is not None:          # find D (the centre depth) at rv = 0 so that E(1s) = target
            bx.rv = 0.0
            def f(Dx):
                bx.lam = Dx / f0; return lowest(bx, per + 2)[:per].mean() - target
            x0, x1 = D, D * 1.1; y0, y1 = f(x0), f(x1)
            for it in range(20):
                if abs(y1) < 1e-8: break
                x2 = x1 - y1 * (x1 - x0) / (y1 - y0); x0, y0 = x1, y1; x1 = max(x2, 0.2 * x1); y1 = f(x1)
            D = x1
            print(f"# depth matched to E(1s) = {target}: D = {D:.6f} (g_s at rv=0 = {D/f0:.6f})"); sys.stdout.flush()
        for rv in rvs:
            bx.rv = rv; bx.lam = D / ((1 - rv) * f0)
            o = G.full(bx, k)
            o.update(model=model, L=L, qc=qc, shape=shape, D=D, f0=f0, rv=rv, lam=bx.lam, nq=bx.nq, dim=bx.dim)
            fn = os.path.join(HERE, f"res_{model}_L{L}_q{qc:g}_{shape.replace(':', '_')}_D{D:.4g}_rv{rv:g}.json")
            json.dump(o, open(fn, "w"))
            report(o)
    elif A[1] == "analyse":
        files = sorted(glob.glob(os.path.join(HERE, "res_*.json")))
        for f in files:
            o = json.load(open(f)); print(f"--- {os.path.basename(f)}"); report(o)
