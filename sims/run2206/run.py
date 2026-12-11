"""run2206: Strutinsky shell correction from the walk's control B in the modem's share well, added to the binding formula of
src/python/physics/nucleus.py (CRY-1869) with one fitted scale; half-lives redone as paper/figures/make_nuclear_chart.py does
(CRY-1912); a candidate chart written HERE only.

    run.py shells      single-particle spectra and dE_shell(Z, N) for 2 <= Z <= 120, 2 <= N <= 180 -> shells.npz (4 workers)
    run.py plateau     dE_shell for a few nuclei at gamma/hw = 0.8 ... 1.5, and the levels of Pb-208 (stdout)
    run.py compare     binding before/after, textbook control, half-lives before/after, candidate svg (stdout)

Nothing outside sims/run2206 is written. holodeck/, paper/figures/ and run 2185's step are imported read-only.
"""
import sys, os, math, json, io, contextlib, time
sys.dont_write_bytecode = True
import numpy as np
from scipy.optimize import brentq, minimize_scalar

HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, HERE)
import solver as S

# ------------------------------------------------------------------ put-ins (all counted in lab_notes.md)
D, RV, A_DIFF = 0.10, 0.8, 2.4             # run 2200 / CRY-2014's well (walk units: kinetic mass 1, hbar = c = 1)
R0 = 24 / 100 ** (1 / 3)                   # R = 24 at A = 100 (CRY-2014)
KAPPA = 33 / 51                            # textbook isospin term of the Woods-Saxon depth (put in)
HW100 = 0.018                              # hw at A = 100, read off run 2200's shell centroids (0.0150 to 0.0194)
GAMMA = 1.1                                # Strutinsky width in hw
MEV_TIE = 938.92                           # the unit if the walk's kinetic mass is the nucleon's (no fitted number)
ZMAX, NMAX = 120, 180


def hw(A): return HW100 * (100 / A) ** (1 / 3)


# ------------------------------------------------------------------ Strutinsky, order 6 (L_3^{1/2}), analytic in tables
_U = np.linspace(-9, 9, 36001)
_P6 = -(_U ** 2) ** 3 / 6 + 1.75 * _U ** 4 - 4.375 * _U ** 2 + 2.1875
_K = np.exp(-_U ** 2) * _P6 / math.sqrt(math.pi)
_N1 = np.concatenate([[0], np.cumsum((_K[1:] + _K[:-1]) / 2 * np.diff(_U))])
_M1 = np.concatenate([[0], np.cumsum(((_U * _K)[1:] + (_U * _K)[:-1]) / 2 * np.diff(_U))])


def _occ(u): return np.interp(u, _U, _N1, left=0.0, right=_N1[-1])
def _mom(u): return np.interp(u, _U, _M1, left=0.0, right=_M1[-1])


def strutinsky(e, g, ef, gf, Nq, gam):
    """e, g: levels and 2j+1 in the well; ef, gf: the free pseudo-levels on the same grid (subtracted). Returns
    (sharp sum, smooth sum, lambda~, flag) ; flag = 1 if the sharp filling reaches a level above 0 (the continuum)."""
    o = np.argsort(e); e, g = e[o], g[o]
    cum = np.cumsum(g); i = np.searchsorted(cum, Nq)          # level index holding the last nucleon
    filled = g[:i].sum(); sharp = (e[:i] * g[:i]).sum() + (Nq - filled) * e[i]
    flag = int(e[i] > 0)
    def Nl(lam): return (g * _occ((lam - e) / gam)).sum() - (gf * _occ((lam - ef) / gam)).sum() - Nq
    grid = np.arange(e[0] - 8 * gam, e[i] + 6 * gam, gam / 25)   # the first upward crossing (the subtracted count is not
    vals = np.array([Nl(x) for x in grid])                         # monotonic far into the continuum)
    j = int(np.argmax(vals > 0))
    if vals[j] <= 0: raise ValueError("no crossing")
    lam = brentq(Nl, grid[j - 1], grid[j], xtol=1e-12)
    u = (lam - e) / gam; uf = (lam - ef) / gam
    smooth = (g * (e * _occ(u) + gam * _mom(u))).sum() - (gf * (ef * _occ(uf) + gam * _mom(uf))).sum()
    return sharp, smooth, lam, flag


_SV = None; _RCACHE = {}


def get_solver():
    global _SV
    if _SV is None:
        t = np.load(os.path.join(HERE, "free_tables.npz")); tab = (t["arr_0"], t["arr_1"], t["arr_2"])
        _SV = S.Solver(nk=56, lmax=15, tables=tab)
    return _SV


def spectrum(Z, N, kind):
    sv = get_solver(); A = Z + N
    R = R0 * A ** (1 / 3); rmax = R + 40.0
    key = round(rmax, 6)
    if key not in _RCACHE:
        sv.setup_r(rmax, 320); _RCACHE.clear(); _RCACHE[key] = (sv.r, sv.wr, sv.J)
    sv.r, sv.wr, sv.J = _RCACHE[key]
    I = (N - Z) / A
    if kind == "n": Sig, Dlt = S.well(sv.r, A, D, RV, R0, A_DIFF, 0, -KAPPA * I)
    else: Sig, Dlt = S.well(sv.r, A, D, RV, R0, A_DIFF, Z, +KAPPA * I)
    lev, free = sv.levels(Sig, Dlt)
    if kind == "p":            # the reference to subtract is the Coulomb field alone (Kruppa's way with a charge), same grid
        R_ = R0 * A ** (1 / 3); r = sv.r
        VC = np.where(r < R_, Z * S.ALPHA_FS / (2 * R_) * (3 - (r / R_) ** 2), Z * S.ALPHA_FS / np.maximum(r, 1e-9))
        free = [(E, l, j2) for E, l, j2, n in sv.levels(VC, VC)[0]]
    e = np.array([x[0] for x in lev]); g = np.array([x[2] + 1 for x in lev], float)
    ef = np.array([x[0] for x in free]); gf = np.array([x[2] + 1 for x in free], float)
    return e, g, ef, gf, lev


def shell(Z, N, gam_hw=GAMMA):
    A = Z + N; gam = gam_hw * hw(A); res = []
    for kind, Nq in (("n", N), ("p", Z)):
        e, g, ef, gf, _ = spectrum(Z, N, kind)
        res.append(strutinsky(e, g, ef, gf, Nq, gam))
    return res


def _row(Z):
    out = np.full((NMAX + 1, 7), np.nan)
    for N in range(2, NMAX + 1):
        try:
            (sn, mn, ln, fn), (sp, mp, lp, fp) = shell(Z, N)
            out[N] = [sn - mn, sp - mp, ln, lp, fn, fp, 0]
        except Exception as ex:
            out[N, 6] = 1
    return Z, out


def run_shells():
    from multiprocessing import Pool
    t0 = time.time()
    tab = np.full((ZMAX + 1, NMAX + 1, 7), np.nan)
    with Pool(4) as p:
        for Z, out in p.imap_unordered(_row, range(2, ZMAX + 1)):
            tab[Z] = out
            if Z % 10 == 0: print(f"  Z = {Z} done, {time.time() - t0:.0f}s", flush=True)
    np.savez(os.path.join(HERE, "shells.npz"), tab=tab)
    print(f"shells.npz written: {np.isfinite(tab[..., 0]).sum()} nuclei, failures {np.nansum(tab[..., 6]):.0f}, {time.time() - t0:.0f}s")


def plateau():
    print("== dE_shell (walk units; x 938.92 MeV in brackets) against gamma/hw, order 6")
    for nm, Z, N in (("O-16", 8, 8), ("Ca-40", 20, 20), ("Ca-48", 20, 28), ("Ni-56", 28, 28), ("Zr-90", 40, 50), ("Sn-100", 50, 50),
                     ("Sn-132", 50, 82), ("Sm-154", 62, 92), ("Pb-208", 82, 126), ("U-238", 92, 146)):
        line = f"   {nm:7s}"
        for gh in (0.8, 1.0, 1.1, 1.2, 1.3, 1.5):
            (sn, mn, ln, fn), (sp, mp, lp, fp) = shell(Z, N, gh)
            d = sn - mn + sp - mp
            line += f"  {gh:.1f}: {d:+.4f} ({d * MEV_TIE:+6.1f})"
        print(line + f"   lambda_n {ln:+.4f} lambda_p {lp:+.4f}" + ("  [filling in continuum]" if fn or fp else ""))
    print("\n== Pb-208 neutron and proton levels below 0 (walk units; tie x 938.92 MeV)")
    for kind in "np":
        e, g, ef, gf, lev = spectrum(82, 126, kind)
        lev = sorted(x for x in lev if x[0] < -1e-5)
        cum = 0; s = []
        for E, l, j2, n in lev:
            cum += j2 + 1; s.append(f"{'spdfghiklmnoqrtu'[l]}{j2}/2 {E:+.4f} [{cum}]")
        print(f"  {kind}: " + ", ".join(s))
    print("   hw(208) =", round(hw(208), 5), " gamma =", round(GAMMA * hw(208), 5))


# ------------------------------------------------------------------ the comparison
def compare():
    sys.path.insert(0, os.path.join(ROOT, "paper", "figures")); sys.path.insert(0, os.path.join(ROOT, "holodeck"))
    buf = io.StringIO()
    with contextlib.redirect_stdout(buf):
        import make_nuclear_chart as MC        # computes the 'before' lifetimes on import; writes nothing (writing is under __main__)
    from physics import nucleus as nu
    M = MC.M; keys = list(M)
    tab = np.load(os.path.join(HERE, "shells.npz"))["tab"]
    def dE(Z, N):
        if Z > ZMAX or N > NMAX or Z < 2 or N < 2: return 0.0
        v = tab[Z, N, 0] + tab[Z, N, 1]
        return float(v) if np.isfinite(v) else 0.0
    n = len(keys)
    flag = sum(1 for k in keys if tab[k[0], k[1], 4] > 0 or tab[k[0], k[1], 5] > 0)
    print(f"measured nuclei: {n};  of them with the sharp filling reaching a level above 0 (continuum): {flag}")
    print(f"dE_shell (walk units) on the measured nuclei: min {min(dE(*k) for k in keys):+.4f}, max {max(dE(*k) for k in keys):+.4f}")

    def make_binding(c):
        held = {}
        def plc(z, n): return nu.payout_less_cost(z, n) - c * dE(z, n)
        def B(Z, N):
            todo = [(Z, N)]
            while todo:
                z, nn = todo[-1]
                if (z, nn) in held: todo.pop(); continue
                below = [k for k in ((z - 1, nn), (z, nn - 1)) if k[0] >= 2 and k[1] >= 2]
                miss = [k for k in below if k not in held]
                if miss: todo.extend(miss); continue
                held[(z, nn)] = max([plc(z, nn)] + [held[k] for k in below]); todo.pop()
            return held[(Z, N)]
        return B, plc

    def stats(B):
        d = np.array([M[k] - B(*k) for k in keys])
        return float(np.mean(np.abs(d))), float(np.sqrt(np.mean(d ** 2))), d

    bands = [('A < 16', lambda Z, N: Z + N < 16), ('16 <= A < 100', lambda Z, N: 16 <= Z + N < 100),
             ('100 <= A < 150', lambda Z, N: 100 <= Z + N < 150), ('150 <= A <= 208', lambda Z, N: 150 <= Z + N <= 208),
             ('A > 208', lambda Z, N: Z + N > 208), ('N = Z', lambda Z, N: N == Z), ('N or Z = 28', lambda Z, N: 28 in (Z, N)),
             ('N or Z = 50', lambda Z, N: 50 in (Z, N)), ('N or Z = 82', lambda Z, N: 82 in (Z, N)), ('N = 126', lambda Z, N: N == 126)]

    def regions(d, label):
        print(f"   by region ({label}): count, mean |miss|, mean signed (measured less calculated)")
        for nm, sel in bands:
            v = [d[i] for i, k in enumerate(keys) if sel(*k)]
            print(f"      {nm:16s} {len(v):5d}  {np.mean(np.abs(v)):5.2f}  {np.mean(v):+5.2f}")

    B0 = nu.binding
    m0, r0_, d0 = stats(B0)
    print(f"\n== BEFORE (src/python/physics/nucleus.py binding, CRY-1869): mean miss {m0:.3f} MeV, rms {r0_:.3f}")
    regions(d0, "before")

    # one fitted scale: least squares (rms) with the no-loss rule inside
    def rms_of(c): return stats(make_binding(c)[0])[1]
    t0 = time.time()
    opt = minimize_scalar(rms_of, bounds=(-500, 3000), method="bounded", options=dict(xatol=0.5))
    c_fit = float(opt.x)
    print(f"\nfitted c (least squares on all {n}, PAIR and UNIT kept): {c_fit:.1f} MeV per walk unit ({time.time() - t0:.0f}s); tie 938.92")
    out = {}
    for lab, c in (("fitted c", c_fit), ("tied c = 938.92 MeV (no fitted number)", MEV_TIE)):
        Bc, plc = make_binding(c)
        m1, r1, d1 = stats(Bc)
        print(f"\n== AFTER, {lab}: c = {c:.1f}: mean miss {m1:.3f} MeV, rms {r1:.3f}; "
              f"within 1 MeV {np.mean(np.abs(d1) < 1) * 100:.1f}%, within 2 {np.mean(np.abs(d1) < 2) * 100:.1f}%")
        regions(d1, lab)
        for nm, (Z, N) in (('O-16', (8, 8)), ('Ca-48', (20, 28)), ('Ni-56', (28, 28)), ('Sn-100', (50, 50)), ('Sn-132', (50, 82)), ('Pb-208', (82, 126))):
            if (Z, N) in M: print(f"      at {nm}: before {M[(Z, N)] - B0(Z, N):+.2f}, after {M[(Z, N)] - Bc(Z, N):+.2f}  (c dE = {-c * dE(Z, N):+.2f})")
        out[lab] = (c, Bc, plc, d1)

    # textbook control: five terms + c dE, all six fitted (least squares on all), against the five alone
    print("\n== CONTROL (not the chart): the textbook five terms, refitted here on the same nuclei, with and without c dE_shell")
    def cols5(Z, N):
        A = Z + N; dl = (1 if (Z % 2 == 0 and N % 2 == 0) else -1 if (Z % 2 and N % 2) else 0) / math.sqrt(A)
        return [A, -A ** (2 / 3), -Z * (Z - 1) / A ** (1 / 3), -(N - Z) ** 2 / A, dl]
    X5 = np.array([cols5(*k) for k in keys]); y = np.array([M[k] for k in keys])
    X6 = np.column_stack([X5, [-dE(*k) for k in keys]])
    for nm, X in (("five terms", X5), ("five terms + c dE_shell", X6)):
        cf = np.linalg.lstsq(X, y, rcond=None)[0]; d = y - X @ cf
        print(f"   {nm:26s}: mean miss {np.mean(np.abs(d)):.3f}, rms {np.sqrt(np.mean(d ** 2)):.3f}; coefficients "
              + ", ".join(f"{v:.4g}" for v in cf))
        if nm.endswith("dE_shell"): regions(d, "textbook + shell")

    # half-lives: before (the chart's own numbers) and after (same function, same refit of the three clock numbers)
    print("\n== HALF-LIVES (paper/figures/make_nuclear_chart.py's lifetimes() and half_life_numbers(), imported)")
    MC.half_life_numbers("BEFORE: src/python/physics/nucleus.py", MC.LIFE, MC.MODE, MC.CLOCK, MC.QB)
    res = {}
    for lab in out:
        c, Bc, plc, d1 = out[lab]
        life, mode, clock, q = MC.lifetimes(Bc, plc)
        MC.half_life_numbers(f"AFTER, {lab}", life, mode, clock, q)
        res[lab] = (life, mode, d1, Bc)

    # candidate chart with the fitted c: the chart's own build(), its module globals swapped (nothing in paper/ written)
    life, mode, d1, Bc = res["fitted c"]
    MC.CALC = {k: Bc(*k) for k in M}; MC.DIFF = {k: M[k] - MC.CALC[k] for k in M}; MC.LIFE = life; MC.MODE = mode
    svg = os.path.join(HERE, "nuclear_chart_candidate.svg")
    open(svg, "w").write(MC.build())
    print("\nwrote", os.path.relpath(svg, ROOT), "(the chart's five panels; (b), (c), (e) from the corrected binding with the fitted c)")
    json.dump(dict(c_fit=c_fit, before=dict(mean=m0, rms=r0_)), open(os.path.join(HERE, "results.json"), "w"), indent=1)


if __name__ == "__main__":
    {"shells": run_shells, "plateau": plateau, "compare": compare}[sys.argv[1]]()
