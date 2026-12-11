"""run2200: put-ins out of run 2194's magic numbers.

    H = P [ (w(q) - m) - g_s f(r) X + g_v f(r) ] P ,  g_v = r_v g_s ,  (g_s - g_v) f(0) = D     (run 2194's model)

f = alpha(phi), phi = (r - R)/(2a): the modem's share (identical to Woods-Saxon 1/(1 + e^{(r-R)/a})),
or a folded Yukawa (a uniform sphere of radius R convolved with e^{-mu r}/r, f(0) = 1).

Subcommands
  run.py exact                                    sympy and quadrature: the share's identities, the folded Yukawa
                                                  against the share (test 2); prints to stdout
  run.py scan <L> <qc> <shape> <D> <k> <rvs> <tag> control B; shape ws:R:a or fy:mu:R; one json per r_v here
  run.py analyse                                  re-reads every res_*.json here; gaps, ranks, gap at the target count
The solver is run 2194's set-up (itself 2191's and 2187's), imported read-only; nothing outside this folder is written.
"""
import sys, os, json, math, time, glob, importlib.util
sys.dont_write_bytecode = True
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(os.path.dirname(HERE))


def load2194():
    s = importlib.util.spec_from_file_location("r2194", os.path.join(ROOT, "sims/run2194/run.py"))
    M = importlib.util.module_from_spec(s); s.loader.exec_module(M)
    return M


# ------------------------------------------------------------------------------------------------ test 2, exact
def exact():
    import sympy as sp
    from scipy import integrate, optimize
    P = print
    phi, r, R, a, mu, x, k = sp.symbols("phi r R a mu x k", real=True)
    al = (1 - sp.tanh(phi)) / 2; om = (1 + sp.tanh(phi)) / 2
    P("== 1. the share's identities (sympy, exact)")
    ws = 1 / (1 + sp.exp((r - R) / a))
    d1 = sp.simplify((ws - al.subs(phi, (r - R) / (2 * a))).rewrite(sp.exp))
    P("  1/(1+e^{(r-R)/a}) - alpha((r-R)/2a) =", d1)
    d2 = sp.simplify((sp.diff(al, phi) + 2 * al * om).rewrite(sp.exp))
    P("  d alpha/d phi + 2 alpha omega =", d2)
    th = sp.symbols("theta", real=True)
    P("  4 alpha omega - sech^2 phi =", sp.simplify((4 * al * om - 1 / sp.cosh(phi) ** 2).rewrite(sp.exp)))
    P("  so d alpha/dr = -(1/a) alpha omega: the spin-orbit's (1/r) dV/dr is (V0/(a r)) alpha omega")
    P("  in the X basis: U = -g_s f X + g_v f has phases Sigma = -(g_s - g_v) f on X=+1, Delta = (g_s + g_v) f on X=-1")
    rv = sp.symbols("r_v", positive=True)
    P("  window r_v in [0.8, 0.85]  <=>  Delta/|Sigma| = (1+r_v)/(1-r_v) in", [sp.nsimplify((1 + q) / (1 - q)) for q in (sp.Rational(4, 5), sp.Rational(17, 20))])

    P("\n== 2. candidate ratios (values at the 2/9 point alpha = 1/3, omega = 2/3: a GUIDE)")
    A, O = sp.Rational(1, 3), sp.Rational(2, 3)
    u = O - A; c = 2 * sp.sqrt(A * O)
    cands = [("K1 r_v = u = omega - alpha (scalar = alpha + omega, vector = omega - alpha)", u),
             ("K2 r_v = tan theta = u / cos theta", u / c),
             ("K3 r_v = cos theta = 2 sqrt(alpha omega)", c),
             ("K4 r_v = 4 alpha omega = cos^2 theta", 4 * A * O),
             ("K5 r_v = omega", O)]
    for nm, v in cands:
        P(f"  {nm}: {sp.nsimplify(v)} = {float(v):.4f}  in window: {0.8 <= float(v) <= 0.85}")
    P("  K1 lands in the window only for u in [0.8, 0.85]: alpha in [0.075, 0.1]; u = 4/5 at phi = ln 3:",
      sp.simplify(sp.tanh(sp.log(3)).rewrite(sp.exp)), "; there cos theta =", sp.simplify(1 / sp.cosh(sp.log(3))))

    P("\n== 3. folded Yukawa against the share (test 2)")
    # 3a: planar limit, exact
    lap = sp.Piecewise((1 - sp.exp(mu * x) / 2, x < 0), (sp.exp(-mu * x) / 2, True))
    P("  3a planar fold of a step with the normalised Yukawa mu^2 e^{-mu r}/(4 pi r): f(x) = Laplace profile")
    # check: 1D projection of the 3D Yukawa: int over the plane of mu^2 e^{-mu rho}/(4 pi rho) = (mu/2) e^{-mu |x|}
    s = sp.symbols("s", positive=True)
    proj = sp.integrate(mu ** 2 * sp.exp(-mu * s) / (4 * sp.pi * s) * 2 * sp.pi * s, (s, sp.Abs(x), sp.oo), conds="none")
    P("     1D projection of the Yukawa kernel:", sp.simplify(proj.subs(sp.Abs(x), sp.Symbol("X", positive=True))), "(X = |x|)")
    # share: 1D kernel and its 3D parent
    ker1 = sp.diff(-1 / (1 + sp.exp(x / a)), x)
    P("     the share's edge kernel -d/dx alpha(x/2a) - alpha omega / a =",
      sp.simplify((ker1 - (al * om).subs(phi, x / (2 * a)) / a).rewrite(sp.exp)))
    # 3D parent G(r) of a planar projection P(x): G(r) = -(1/(2 pi r)) P'(r)
    Pk = (al * om).subs(phi, r / (2 * a)) / a
    G = sp.simplify(-sp.diff(Pk, r) / (2 * sp.pi * r))
    q = sp.exp(-r / a)
    tower = sum((-1) ** (n + 1) * n ** 2 * q ** n for n in range(1, 40)) / (2 * sp.pi * a ** 2 * r)
    gv = [float(G.subs({a: 1, r: rr})) for rr in (0.3, 1.0, 2.5, 6.0)]
    tv = [float(tower.subs({a: 1, r: rr})) for rr in (0.3, 1.0, 2.5, 6.0)]
    P("     3D parent G(r) = -(1/2 pi r) d/dr[alpha omega / a] at r/a = 0.3, 1, 2.5, 6:", ["%.6e" % v for v in gv])
    P("     the Yukawa tower (1/(2 pi a^2 r)) sum (-1)^(n+1) n^2 e^{-n r/a}, 39 terms:  ", ["%.6e" % v for v in tv])
    qq = sp.symbols("q", positive=True)
    P("     closed form check: sum (-1)^(n+1) n^2 q^n = q(1-q)/(1+q)^3 :",
      sp.simplify(sp.summation((-1) ** (sp.Symbol('n') + 1) * sp.Symbol('n') ** 2 * qq ** sp.Symbol('n'), (sp.Symbol('n'), 1, sp.oo)) - qq * (1 - qq) / (1 + qq) ** 3))
    P("     G(r) at r -> 0:", sp.limit(G, r, 0), " (finite: no 1/r core); large r: G ~ e^{-r/a}/(2 pi a^2 r), the Yukawa of mass 1/a, weight 2")
    # matching a to mu
    P("  3b matching a share of diffuseness a to the planar Yukawa fold of mass mu (a mu =):")
    m_slope = sp.Rational(1, 2); m_th = sp.log(5) / sp.log(9); m_sig = sp.sqrt(6) / sp.pi; m_tail = 1
    P(f"     slope at the surface: 1/2;  10-90 thickness: ln5/ln9 = {float(m_th):.5f};  surface width sigma: sqrt6/pi = {float(m_sig):.5f};  tail: 1")
    xs = np.linspace(-40, 40, 160001)
    Lp = np.where(xs < 0, 1 - 0.5 * np.exp(np.minimum(xs, 0)), 0.5 * np.exp(-np.maximum(xs, 0)))   # mu = 1
    def lg(z, aa): return 1 / (1 + np.exp(np.clip(z / aa, -700, 700)))
    def l2(aa): return np.trapezoid((Lp - lg(xs, aa)) ** 2, xs)
    best = optimize.minimize_scalar(l2, bounds=(0.3, 1.5), method="bounded")
    P(f"     least squares over x (planar): a mu = {best.x:.5f}, rms over |x| < 4/mu = "
      f"{math.sqrt(np.mean(((Lp - lg(xs, best.x)) ** 2)[np.abs(xs) < 4])):.4f}")
    for nm, mm in (("slope", 0.5), ("thickness", float(m_th)), ("sigma", float(m_sig)), ("least squares", best.x), ("tail", 1.0)):
        d = Lp - lg(xs, mm)
        P(f"     a mu = {mm:.4f} ({nm:13s}): max |f_fold - alpha| = {np.abs(d).max():.4f} at mu x = {xs[np.abs(d).argmax()]:+.2f}; "
          f"surface-derivative overlap int f'_fold f'_alpha / sqrt(..) = "
          f"{np.trapezoid(np.gradient(Lp, xs) * np.gradient(lg(xs, mm), xs), xs) / math.sqrt(np.trapezoid(np.gradient(Lp, xs) ** 2, xs) * np.trapezoid(np.gradient(lg(xs, mm), xs) ** 2, xs)):.4f}")
    # 3c: the curved case, 2194's folded Yukawa (mu = 1/2.4, R = 24) and the sigma-matched one
    P("  3c the sphere, exact profile: r<R: 1 - (1 + mu R) e^{-mu R} sinh(mu r)/(mu r); r>R: (mu R cosh mu R - sinh mu R) e^{-mu r}/(mu r)")
    rr_ = sp.symbols("rr", positive=True)
    fin = 1 - (1 + mu * R) * sp.exp(-mu * R) * sp.sinh(mu * rr_) / (mu * rr_)
    fout = (mu * R * sp.cosh(mu * R) - sp.sinh(mu * R)) * sp.exp(-mu * rr_) / (mu * rr_)
    P("     continuity at r = R:", sp.simplify((fin - fout).subs(rr_, R).rewrite(sp.exp)),
      "; slope continuity:", sp.simplify((sp.diff(fin, rr_) - sp.diff(fout, rr_)).subs(rr_, R).rewrite(sp.exp)))
    # Poisson check: (Lap - mu^2) f = -mu^2 theta(R - r)
    lapin = sp.simplify(sp.diff(rr_ * fin, rr_, 2) / rr_ - mu ** 2 * fin)
    lapout = sp.simplify(sp.diff(rr_ * fout, rr_, 2) / rr_ - mu ** 2 * fout)
    P("     (Lap - mu^2) f inside:", lapin, "; outside:", lapout)

    def fy(rv, m, RR):
        rv = np.asarray(rv, float)
        inn = 1 - (1 + m * RR) * np.exp(-m * RR) * np.sinh(m * rv) / (m * rv)
        out = (m * RR * np.cosh(m * RR) - np.sinh(m * RR)) * np.exp(-m * rv) / (m * rv)
        f = np.where(rv < RR, inn, out); f0 = 1 - (1 + m * RR) * math.exp(-m * RR)
        return f / f0
    for m, RR, lab in ((1 / 2.4, 24.0, "2194's fold, range 2.4"), (float(m_sig) / 2.4, 24.0, "sigma-matched to a = 2.4"),
                       (float(m_th) / 2.4, 24.0, "thickness-matched to a = 2.4")):
        rg = np.linspace(1e-3, 60, 60001); fv = fy(rg, m, RR)
        for wname, w in (("flat", np.ones_like(rg)), ("r^2", rg ** 2)):
            def res(p): return np.trapezoid(w * (fv - 1 / (1 + np.exp(np.clip((rg - p[0]) / p[1], -700, 700)))) ** 2, rg)
            o = optimize.minimize(res, [RR, 0.7 / m], method="Nelder-Mead", options=dict(xatol=1e-7, fatol=1e-14, maxiter=4000))
            Rh, ah = o.x
            d = fv - 1 / (1 + np.exp((rg - Rh) / ah))
            P(f"     {lab:30s} mu = {m:.5f}: logistic fit ({wname:4s}) R_h = {Rh:.4f}, a = {ah:.4f} = {ah * m:.4f}/mu; "
              f"max |diff| = {np.abs(d).max():.4f} at r = {rg[np.abs(d).argmax()]:.2f}")
        # surface width sigma from the derivative distribution, and f(R)
        dfr = -np.gradient(fv, rg)
        mean = np.trapezoid(rg * dfr, rg) / np.trapezoid(dfr, rg)
        sig = math.sqrt(np.trapezoid((rg - mean) ** 2 * dfr, rg) / np.trapezoid(dfr, rg))
        P(f"        derivative distribution: centre {mean:.4f}, sigma = {sig:.4f}; WS a with this sigma: sqrt3 sigma/pi = {math.sqrt(3) * sig / math.pi:.4f}; f(R) = {float(fy([RR], m, RR)[0]):.4f}")


# ------------------------------------------------------------------------------------------------ scans
def scan(L, qc, shape, D, k, rvs, tag):
    M = load2194(); G = M.load_solver(); R = G.R
    kind, p1, p2 = shape.split(":")
    if kind == "fy":
        setup, f0 = M.make_setup(shape, R.r1933)
    else:
        setup, f0 = M.make_setup(shape, R.r1933)
    R.r1933.setup = setup
    t0 = time.time()
    model = os.environ.get("MODEL", "B")          # B (control) or A4 (the walk's 16-component step)
    bx = G.Ball2(model, L, 2.0, math.pi / 4, qc)
    print(f"# {model} L={L} qc={qc} shape={shape} f(0)={f0:.6f} D={D} tag={tag}: nq={bx.nq} dim={bx.dim} N={bx.N} ({time.time()-t0:.0f}s)"); sys.stdout.flush()
    for rv in rvs:
        bx.rv = rv; bx.lam = D / ((1 - rv) * f0)
        o = G.full(bx, k)
        o.update(model=model, L=L, qc=qc, shape=shape, D=D, f0=f0, rv=rv, lam=bx.lam, nq=bx.nq, dim=bx.dim, tag=tag, k=k)
        fn = os.path.join(HERE, f"res_{tag}{'' if model == 'B' else '_' + model}_L{L}_q{qc:g}_{shape.replace(':', '_')}_D{D:g}_rv{rv:.4g}.json")
        json.dump(o, open(fn, "w"))
        M.report(o)
        sys.stdout.flush()


def target_line(M, o, N):
    """the gap above the count N in this well: gap/mean, gap/hw, rank; None if N is not a complete count here"""
    a = M.analyse(o)
    rows = a["rows"]; mean = a["mean"]
    hwm = sum(a["hw"].values()) / len(a["hw"]) if a["hw"] else None
    hit = [r for r in rows if r["cum"] == N]
    if not hit: return dict(N=N, status="no complete count %d (top count %s)" % (N, rows[-1]["cum"] if rows else 0))
    r = hit[0]
    if r["gap"] is None: return dict(N=N, status="count %d is the last bound group (gap not measured)" % N)
    gaps = sorted([x["gap"] for x in rows if x["gap"] is not None], reverse=True)
    rank = 1 + gaps.index(r["gap"])
    return dict(N=N, status="ok", gm=r["gap"] / mean, gh=(r["gap"] / hwm if hwm else None), rank=rank, ngaps=len(gaps),
                clear=r["gap"] > 1.5 * mean)


def analyse():
    M = load2194()
    files = sorted(glob.glob(os.path.join(HERE, "res_*.json")))
    summary = []
    for f in files:
        o = json.load(open(f)); print(f"--- {os.path.basename(f)}"); a = M.report(o)
        tag = o.get("tag", "")
        if tag.startswith("N"):
            N = int("".join(ch for ch in tag[1:] if ch.isdigit())); t = target_line(M, o, N)
            if t["status"] == "ok":
                print(f"   TARGET {N}: gap/mean = {t['gm']:.2f}, gap/hw = " + (f"{t['gh']:.3f}" if t['gh'] is not None else "--")
                      + f", rank {t['rank']} of {t['ngaps']}, clears 1.5 x mean: {t['clear']}")
            else:
                print(f"   TARGET {N}: {t['status']}")
            if tag[1:].isdigit() and o["model"] == "B": summary.append((N, o["rv"], o["shape"], t))
    # every run: the textbook counts, gap/mean and gap/hw (blank: not a complete count with a measured gap above)
    print("\n== textbook counts in every run: gap/mean | gap/hw  (* = over 1.5 x mean; . = count not a group boundary; ? = gap above not measured)")
    print(f"   {'run':58s}" + "".join(f"{n:>14d}" for n in (2, 8, 20, 28, 50, 82)))
    old = sorted(glob.glob(os.path.join(ROOT, "sims/run2194/res_B_L96_q0.8_*_D0.1_rv*.json")))   # run 2194's, read only
    for f in old + files:
        o = json.load(open(f)); line = f"   {('2194:' if 'run2194' in f else '') + os.path.basename(f)[4:-5]:58s}"
        for n in (2, 8, 20, 28, 50, 82):
            t = target_line(M, o, n)
            if t["status"] == "ok": line += f"{('*' if t['clear'] else ' ') + '%.2f|%.2f' % (t['gm'], t['gh'] or 0):>14s}"
            elif t["status"].startswith("count"): line += f"{'?':>14s}"
            else:
                top = t["status"].split("top count ")[-1].rstrip(")")
                line += f"{('.' if top.isdigit() and int(top) > n else '-'):>14s}"
        print(line)
    if summary:
        print("\n== test 3 summary: each closure N in its own well R = r0 (2N)^(1/3), a = 2.4, D = 0.10 (gap/mean, rank; * = clears 1.5 x mean)")
        Ns = sorted(set(s[0] for s in summary)); rvs = sorted(set(s[1] for s in summary))
        print("   r_v   " + "".join(f"{'N=' + str(N):>22s}" for N in Ns))
        for rv in rvs:
            line = f"   {rv:<5g} "
            for N in Ns:
                t = [s[3] for s in summary if s[0] == N and s[1] == rv]
                if not t: line += f"{'':>22s}"; continue
                t = t[0]
                if t["status"] != "ok": line += f"{'(' + t['status'][:18] + ')':>22s}"; continue
                line += f"{('*' if t['clear'] else ' ') + '%.2f r%d hw %.2f' % (t['gm'], t['rank'], t['gh'] or 0):>22s}"
            print(line)


        # threshold-free reading (added after the first look at the table, say so): for each r_v the SMALLEST closure gap
        # over the closures in their own wells, in units of hw and of the mean spacing; and the rank test
        # (the gap at N among the m largest, m = number of textbook counts <= N)
        print("\n== threshold-free readings (post hoc): min over N of gap/hw and of gap/mean; rank test")
        tb = [2, 8, 20, 28, 50, 82, 126]
        for rv in rvs:
            ts = [s[3] for s in summary if s[1] == rv]
            ok = [t for t in ts if t["status"] == "ok"]
            miss = [t["N"] for t in ts if t["status"] != "ok"]
            if not ok: continue
            mh = min(ok, key=lambda t: t["gh"]); mm = min(ok, key=lambda t: t["gm"])
            rk = all(t["rank"] <= sum(1 for n in tb if n <= t["N"]) for t in ok)
            print(f"   r_v = {rv:<5g} min gap/hw = {mh['gh']:.3f} (N = {mh['N']}), min gap/mean = {mm['gm']:.2f} (N = {mm['N']}); "
                  f"rank test passed by all: {rk}" + (f"; not measured: {miss}" if miss else ""))


if __name__ == "__main__":
    A = sys.argv
    if A[1] == "exact": exact()
    elif A[1] == "scan":
        scan(int(A[2]), float(A[3]), A[4], float(A[5]), int(A[6]), [float(x) for x in A[7].split(",")], A[8])
    elif A[1] == "analyse": analyse()
