"""run2209: deformed nuclei from the walk's control B: Nilsson levels, deformed Strutinsky + liquid drop, ground-state beta2.

    run.py check      spherical limit against run 2206; spin and pseudospin symmetry limits; lambda / cut convergence
    run.py nilsson    levels against beta2 (beta4 = 0) for A = 166 and A = 252 -> nilsson.json, nilsson.svg, gaps (stdout)
    run.py set        E(beta2, beta4) for the chosen nuclei -> set.json, table (stdout)
    run.py chart      coarse beta2 grid over the measured even-even nuclei -> chart.npz; correlation with the formula's misses

The well, the solver and the Strutinsky smoothing are run 2206's (imported read-only). Nothing outside sims/run2209 is
written. Deformation: R(theta) = c R0 (1 + b2 Y20 + b4 Y40), volume kept. Basis: run 2206's spherical eigenstates of every
kappa (l <= 15) below a cut; blocks of Omega and parity; the shape's multipoles lambda = 0..LMAXDEF couple them.
Lower component: sigma.p structure (Dirac's), so its angular factor equals the upper one's, with sign S_kappa S_kappa'.
"""
import sys, os, math, json, time, importlib.util
for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "MKL_NUM_THREADS"): os.environ.setdefault(_v, "2")
sys.dont_write_bytecode = True
import numpy as np
from scipy.special import lpmv, gammaln, eval_legendre

HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(os.path.dirname(HERE))
R2206 = os.path.join(ROOT, "sims", "run2206")


def _imp(name, path):
    s = importlib.util.spec_from_file_location(name, path); m = importlib.util.module_from_spec(s)
    s.loader.exec_module(m); return m


sys.path.insert(0, R2206)
S = _imp("solver2206", os.path.join(R2206, "solver.py"))
R6 = _imp("run2206", os.path.join(R2206, "run.py"))      # defines only; nothing runs on import

LMAX = 15
LMAXDEF = 16
NMU = 72
ECUT = 0.10                     # spherical states kept in the deformed basis (walk units); above it levels stay spherical
C_HW = 41.0 / (R6.HW100 * 100 ** (1 / 3))   # MeV per walk unit if hw(A) is the textbook's 41 A^(-1/3) MeV (put in)
C_TIE = R6.MEV_TIE
A_S, KAP_S, A_C = 17.9439, 1.7826, 0.7053   # Myers-Swiatecki 1966 (textbook, from memory; put in)

MU, WMU = np.polynomial.legendre.leggauss(NMU)
Y20 = math.sqrt(5 / (4 * math.pi)) * 0.5 * (3 * MU ** 2 - 1)
Y40 = math.sqrt(9 / (4 * math.pi)) * (35 * MU ** 4 - 30 * MU ** 2 + 3) / 8
PL = np.array([eval_legendre(L, MU) for L in range(LMAXDEF + 1)])      # (L, mu)


def shape(b2, b4):
    """R(mu)/R0 with the volume kept: (1/2) int (R/R0)^3 dmu = 1."""
    s = 1 + b2 * Y20 + b4 * Y40
    c = (0.5 * (WMU * s ** 3).sum()) ** (-1 / 3)
    return c * s


# ------------------------------------------------------------------ liquid drop: surface and Coulomb factors, exact for the shape
def _I_L(L, a, b):
    """int_0^a int_0^b r^2 r'^2 r<^L / r>^(L+1) dr dr' (a, b arrays, broadcast)."""
    lo = np.minimum(a, b); hi = np.maximum(a, b)
    first = lo ** 5 / (5 * (L + 3))
    if L == 2: second = lo ** 5 / 5 * np.log(hi / lo) + lo ** 5 / 25
    else: second = (hi ** (2 - L) * lo ** (L + 3) / (L + 3) - lo ** 5 / 5) / (2 - L)
    return first + second


def ld_factors(b2, b4, Lc=40):
    R = shape(b2, b4)
    th = np.arccos(MU)
    dR = np.gradient(R, th) if False else None
    # dR/dtheta analytically: d/dtheta = -sin(theta) d/dmu
    s = 1 + b2 * Y20 + b4 * Y40; c = R[0] / s[0]
    dY20 = math.sqrt(5 / (4 * math.pi)) * 3 * MU
    dY40 = math.sqrt(9 / (4 * math.pi)) * (140 * MU ** 3 - 60 * MU) / 8
    dRdth = -np.sqrt(1 - MU ** 2) * c * (b2 * dY20 + b4 * dY40)
    area = 2 * math.pi * (WMU * R * np.sqrt(R ** 2 + dRdth ** 2)).sum()
    Bs = area / (4 * math.pi)
    Ra, Rb = np.meshgrid(R, R, indexing="ij")
    W2 = np.outer(WMU, WMU)
    Ec = 0.0
    for L in range(0, Lc + 1, 2):
        Ec += (W2 * np.outer(eval_legendre(L, MU), eval_legendre(L, MU)) * _I_L(L, Ra, Rb)).sum()
    Ec *= 0.5 * (2 * math.pi) ** 2
    Bc = Ec / (16 * math.pi ** 2 / 15)
    return Bs, Bc


def e_ld_def(Z, N, Bs, Bc):
    A = Z + N; I = (N - Z) / A
    return A_S * (1 - KAP_S * I ** 2) * A ** (2 / 3) * (Bs - 1) + A_C * Z ** 2 / A ** (1 / 3) * (Bc - 1)


# ------------------------------------------------------------------ spinor harmonics on the mu grid (phi integrated: 2 pi)
def _theta(l, m):
    if abs(m) > l: return np.zeros_like(MU)
    am = abs(m)
    nrm = math.sqrt((2 * l + 1) / (4 * math.pi) * math.exp(gammaln(l - am + 1) - gammaln(l + am + 1)))
    t = nrm * lpmv(am, l, MU)
    return t if m >= 0 else (-1) ** am * t


def spinor(l, j2, O2):
    """(up, down) theta parts of Omega_{l j Omega}; O2 = 2 Omega (odd, positive)."""
    O = O2 / 2
    if j2 == 2 * l + 1:
        cu = math.sqrt((l + O + 0.5) / (2 * l + 1)); cd = math.sqrt((l - O + 0.5) / (2 * l + 1))
    else:
        cu = -math.sqrt((l - O + 0.5) / (2 * l + 1)); cd = math.sqrt((l + O + 0.5) / (2 * l + 1))
    return cu * _theta(l, int(round(O - 0.5))), cd * _theta(l, int(round(O + 0.5)))


def kappas():
    out = []
    for l in range(LMAX + 1):
        for j2 in ((2 * l + 1, 2 * l - 1) if l > 0 else (1,)):
            out.append((l, j2))
    return out


KAPPAS = kappas()
_ANG = {}


def ang(O2, par):
    """c[lam][a, b] = <Omega_a | P_lam(cos theta) | Omega_b> for the kappas of the block (Omega, parity)."""
    key = (O2, par)
    if key not in _ANG:
        ks = [i for i, (l, j2) in enumerate(KAPPAS) if j2 >= O2 and l % 2 == par]
        if not ks:
            _ANG[key] = (ks, None); return _ANG[key]
        sp = [spinor(*KAPPAS[i], O2) for i in ks]
        U = np.array([s[0] for s in sp]); D = np.array([s[1] for s in sp])
        c = np.array([2 * math.pi * ((U * PL[L] * WMU) @ U.T + (D * PL[L] * WMU) @ D.T) for L in range(0, LMAXDEF + 1, 2)])
        _ANG[key] = (ks, c)
    return _ANG[key]


# ------------------------------------------------------------------ the nucleus: spherical basis, then deformed blocks
class Nucleus:
    def __init__(s, Z, N, kind, ecut=ECUT, cS=None, cD=None, flipS=False):
        s.Z, s.N, s.kind = Z, N, kind; A = Z + N; s.A = A
        sv = R6.get_solver()
        s.e_ref = R6.spectrum(Z, N, kind)          # run 2206's e, g, ef, gf, lev (and its r grid now set in sv)
        s.r, s.wr, s.J = sv.r, sv.wr, sv.J
        I = (N - Z) / A
        iso = -R6.KAPPA * I if kind == "n" else +R6.KAPPA * I
        s.R0 = R6.R0 * A ** (1 / 3)
        f0 = 1 / (1 + math.exp(-s.R0 / R6.A_DIFF))
        Dq = R6.D * (1 + iso); gs = Dq / ((1 - R6.RV) * f0); gv = R6.RV * gs
        s.cS = -(gs - gv) if cS is None else cS; s.cD = (gs + gv) if cD is None else cD      # Sigma = cS f + VC, Delta = cD f + VC
        r = s.r
        s.fsph = 1 / (1 + np.exp(np.clip((r - s.R0) / R6.A_DIFF, -700, 700)))
        VC = 0 * r
        if kind == "p":
            VC = np.where(r < s.R0, Z * S.ALPHA_FS / (2 * s.R0) * (3 - (r / s.R0) ** 2), Z * S.ALPHA_FS / np.maximum(r, 1e-9))
        Sig = s.cS * s.fsph + VC; Dlt = s.cD * s.fsph + VC
        wS = Sig * r ** 2 * s.wr; wD = Dlt * r ** 2 * s.wr
        s.E = []; s.Ekeep = []; Us = []; Ls = []; s.idx = []; s.Eout = []
        pos = 0
        for (l, j2) in KAPPAS:
            lb = l + 1 if j2 == 2 * l + 1 else l - 1
            Sk = (-1.0 if j2 == 2 * l + 1 else 1.0) if not flipS else 1.0
            Ju, Jl = s.J[l], s.J[lb]
            Vu = (Ju * wS) @ Ju.T; Vl = (Jl * wD) @ Jl.T
            H = np.diag(sv.T) + np.outer(sv.sq * sv.a, sv.sq * sv.a) * Vu + np.outer(sv.sq * sv.b, sv.sq * sv.b) * Vl
            e, C = np.linalg.eigh(H)
            keep = e < ecut
            Ck = C[:, keep]
            Us.append(Ju.T @ (sv.sq[:, None] * sv.a[:, None] * Ck))
            Ls.append(Sk * (Jl.T @ (sv.sq[:, None] * sv.b[:, None] * Ck)))
            s.Ekeep.append(e[keep]); s.Eout.append((e[~keep], j2)); s.E.append((e, j2))
            s.idx.append(np.arange(pos, pos + keep.sum())); pos += keep.sum()
        s.U = np.hstack(Us); s.L = np.hstack(Ls); s.nb = pos
        s.rw = r ** 2 * s.wr

    def multipoles(s, b2, b4):
        Rm = s.R0 * shape(b2, b4)                                  # (mu)
        f = 1 / (1 + np.exp(np.clip((s.r[:, None] - Rm[None, :]) / R6.A_DIFF, -700, 700)))   # (r, mu)
        fl = np.array([(2 * L + 1) / 2 * (f * (WMU * PL[L])[None, :]).sum(1) for L in range(0, LMAXDEF + 1, 2)])
        fl[0] -= s.fsph
        return fl                                                   # (lam/2, r): delta f = sum fl[L] P_L

    def levels(s, b2, b4):
        """All levels (E, 2Omega, parity), each twofold (Omega and -Omega)."""
        fl = s.multipoles(b2, b4)
        if b2 == 0 and b4 == 0: fl = 0 * fl
        Ediag = np.concatenate(s.Ekeep)
        out = []
        for par in (0, 1):
            cols = np.concatenate([s.idx[k] for k, (l, j2) in enumerate(KAPPAS) if l % 2 == par])
            Up, Lp = s.U[:, cols], s.L[:, cols]
            MU_ = [s.cS * (Up.T * (s.rw * fl[i])) @ Up + s.cD * (Lp.T * (s.rw * fl[i])) @ Lp for i in range(len(fl))]
            loc = lambda ix: np.searchsorted(cols, ix)
            for O2 in range(1, 2 * LMAX + 2, 2):
                ks, c = ang(O2, par)
                if not ks: continue
                ii = np.concatenate([s.idx[k] for k in ks])
                if len(ii):
                    H = np.diag(Ediag[ii])
                    offs = np.cumsum([0] + [len(s.idx[k]) for k in ks])
                    for a, ka in enumerate(ks):
                        ia = loc(s.idx[ka]); sa = slice(offs[a], offs[a + 1])
                        if len(ia) == 0: continue
                        for b, kb in enumerate(ks):
                            ib = loc(s.idx[kb]); sb = slice(offs[b], offs[b + 1])
                            if len(ib) == 0: continue
                            blk = 0
                            for i in range(len(fl)):
                                if abs(c[i, a, b]) > 1e-13: blk = blk + c[i, a, b] * MU_[i][np.ix_(ia, ib)]
                            H[sa, sb] += blk
                    for E in np.linalg.eigvalsh(H): out.append((E, O2, par))
                for k in ks:                                        # levels above the cut stay spherical
                    for E in s.Eout[k][0]: out.append((E, O2, par))
            del MU_
        return out

    def shell(s, b2, b4, gam_hw=R6.GAMMA):
        lev = s.levels(b2, b4)
        e = np.array([x[0] for x in lev]); g = np.full(len(e), 2.0)
        _, _, ef, gf, _ = s.e_ref
        A = s.A; gam = gam_hw * R6.hw(A)
        Nq = s.N if s.kind == "n" else s.Z
        return R6.strutinsky(e, g, ef, gf, Nq, gam), lev


def check():
    t0 = time.time()
    print("== spherical limit against run 2206 (Pb-208, Sm-154)")
    for Z, N in ((82, 126), (62, 92)):
        for kind in "np":
            nu = Nucleus(Z, N, kind)
            (sh, sm, lam, fl), lev = nu.shell(0.0, 0.0)
            e6, g6, ef, gf, _ = nu.e_ref
            (sh6, sm6, lam6, fl6) = R6.strutinsky(e6, g6, ef, gf, N if kind == "n" else Z, R6.GAMMA * R6.hw(Z + N))
            ours = np.sort(np.repeat([x[0] for x in lev], 2)); theirs = np.sort(np.repeat(e6, g6.astype(int)))
            print(f"   Z={Z} N={N} {kind}: basis {nu.nb}; max |level diff| {np.max(np.abs(ours - theirs)):.2e}; "
                  f"dE ours {sh - sm:+.6f} run2206 {sh6 - sm6:+.6f}")
    tab = np.load(os.path.join(R2206, "shells.npz"))["tab"]
    print(f"   run 2206 shells.npz: Pb-208 dE_n {tab[82,126,0]:+.6f} dE_p {tab[82,126,1]:+.6f}; Sm-154 {tab[62,92,0]:+.6f} {tab[62,92,1]:+.6f}")
    print("\n== symmetry limits at b2 = 0.3, b4 = 0.05, Sm-154 neutrons: all levels below +0.06 (bound and discretised continuum)")
    for lab, cS, cD, flip in (("Delta = 0 (spin symmetry)", None, 0.0, False), ("Sigma = 0 (pseudospin symmetry)", 0.0, None, False),
                              ("Sigma = 0, the sign S_kappa S_kappa' removed (control: should break)", 0.0, None, True)):
        nu = Nucleus(62, 92, "n", ecut=0.2, cS=cS, cD=cD, flipS=flip)
        lev = sorted(x for x in nu.levels(0.3, 0.05) if x[0] < 0.06)
        near = []
        for i, (Ei, O, p) in enumerate(lev):
            d = [abs(Ei - Ej) for j, (Ej, Oj, pj) in enumerate(lev) if j != i and Oj != O and pj == p]
            near.append(min(d) if d else 1.0)
        near = np.array(near)
        print(f"   {lab}: {len(lev)} levels; with a partner at another Omega (same parity) within 1e-9: {(near < 1e-9).sum()}; "
              f"within 1e-6: {(near < 1e-6).sum()}; median partner gap {np.median(near):.2e}")
    print("\n== convergence at b2 = 0.4, b4 = 0.08: dE (walk units) of U-238 by cut and lambda_max")
    global LMAXDEF, PL
    for ec, lmd in ((0.06, 16), (0.10, 12), (0.10, 16), (0.16, 16), (0.10, 20)):
        LMAXDEF = lmd; PL = np.array([eval_legendre(L, MU) for L in range(LMAXDEF + 1)]); _ANG.clear()
        tot = 0; tt = time.time()
        for kind in "np":
            nu = Nucleus(92, 146, kind, ecut=ec)
            (sh, sm, lam, fl), _ = nu.shell(0.4, 0.08); tot += sh - sm
        print(f"   cut {ec:.2f}, lambda_max {lmd}: dE = {tot:+.6f}   ({time.time() - tt:.1f}s, basis n {nu.nb})")
    LMAXDEF = 16; PL = np.array([eval_legendre(L, MU) for L in range(LMAXDEF + 1)]); _ANG.clear()
    print("\n== liquid drop factors: second order would give Bs = 1 + (2/5) a^2, Bc = 1 - (1/5) a^2, a^2 = 5 b2^2/(4 pi)")
    for b2, b4 in ((0.0, 0.0), (0.05, 0.0), (0.1, 0.0), (0.3, 0.0), (0.3, 0.1), (-0.3, 0.0), (0.5, 0.0)):
        Bs, Bc = ld_factors(b2, b4); a2 = 5 * b2 ** 2 / (4 * math.pi)
        print(f"   b2 {b2:+.2f} b4 {b4:+.2f}: Bs {Bs:.6f} (2nd order {1 + 0.4 * a2:.6f}), Bc {Bc:.6f} (2nd order {1 - 0.2 * a2:.6f})")
    print(f"   Bc convergence at b2 0.5: L<=20 {ld_factors(0.5, 0, 20)[1]:.7f}, L<=40 {ld_factors(0.5, 0, 40)[1]:.7f}, L<=60 {ld_factors(0.5, 0, 60)[1]:.7f}")
    print(f"\n({time.time() - t0:.0f}s)")


# ------------------------------------------------------------------ Nilsson diagram
B2N = np.round(np.arange(-0.30, 0.5001, 0.025), 4)


def nilsson():
    res = {}
    for nm, Z, N, kind in (("A166 n (Er-166)", 68, 98, "n"), ("A252 n (Fm-252)", 100, 152, "n"), ("A252 p (Fm-252)", 100, 152, "p"),
                           ("A166 p (Er-166)", 68, 98, "p")):
        t0 = time.time(); nu = Nucleus(Z, N, kind)
        rows = []
        for b2 in B2N:
            lev = sorted(nu.levels(float(b2), 0.0))
            rows.append([[float(E), int(O), int(p)] for E, O, p in lev if E < 0.02])
        res[nm] = dict(Z=Z, N=N, kind=kind, b2=B2N.tolist(), levels=rows)
        print(f"   {nm}: {time.time() - t0:.0f}s", flush=True)
    json.dump(res, open(os.path.join(HERE, "nilsson.json"), "w"))
    gaps_report(res); nilsson_svg(res)


def fill_gaps(rows, lo, hi):
    """gap above particle number n (even) for lo <= n <= hi: e[n/2] - e[n/2 - 1] with twofold levels."""
    E = np.array(sorted(x[0] for x in rows))
    return {n: float(E[n // 2] - E[n // 2 - 1]) for n in range(lo, hi + 1, 2) if n // 2 < len(E)}


def gaps_report(res):
    print("\n== deformed gaps (walk units; x C_HW MeV in brackets), the three largest in each window, beta4 = 0")
    for nm, lo, hi in (("A166 n (Er-166)", 84, 124), ("A252 n (Fm-252)", 130, 170), ("A252 p (Fm-252)", 84, 114), ("A166 p (Er-166)", 52, 80)):
        d = res[nm]
        for b2 in (-0.2, 0.0, 0.1, 0.2, 0.25, 0.3, 0.35):
            i = int(np.argmin(np.abs(np.array(d["b2"]) - b2)))
            g = fill_gaps(d["levels"][i], lo, hi)
            top = sorted(g.items(), key=lambda t: -t[1])[:4]
            print(f"   {nm:18s} b2 {b2:+.2f}: " + ", ".join(f"{n}: {v:.4f} ({v * C_HW:.2f})" for n, v in top))


def nilsson_svg(res):
    W, H = 520, 620; out = [f'<svg xmlns="http://www.w3.org/2000/svg" width="{2 * W}" height="{2 * H}" font-family="sans-serif" font-size="11">']
    panels = [("A166 n (Er-166)", 0, 0, -0.045, 0.0), ("A166 p (Er-166)", W, 0, -0.04, 0.005),
              ("A252 n (Fm-252)", 0, H, -0.025, 0.004), ("A252 p (Fm-252)", W, H, -0.03, 0.006)]
    col = {0: "#1f5fbf", 1: "#c0392b"}
    for nm, x0, y0, emin, emax in panels:
        d = res[nm]; b2 = np.array(d["b2"])
        X = lambda b: x0 + 50 + (b + 0.3) / 0.8 * (W - 70)
        Y = lambda e: y0 + 30 + (emax - e) / (emax - emin) * (H - 70)
        out.append(f'<rect x="{x0 + 50}" y="{y0 + 30}" width="{W - 70}" height="{H - 70}" fill="none" stroke="#888"/>')
        out.append(f'<text x="{x0 + 55}" y="{y0 + 22}" font-size="13">{nm}: levels against beta2 (beta4 = 0); blue +, red - parity</text>')
        for bb in (-0.2, 0.0, 0.2, 0.4):
            out.append(f'<text x="{X(bb) - 10}" y="{y0 + H - 25}">{bb:+.1f}</text><line x1="{X(bb)}" x2="{X(bb)}" y1="{y0 + 30}" y2="{y0 + H - 40}" stroke="#ddd"/>')
        for ee in np.arange(math.ceil(emin / 0.005) * 0.005, emax + 1e-9, 0.005):
            out.append(f'<text x="{x0 + 5}" y="{Y(ee) + 4}">{ee:+.3f}</text>')
        # follow each (Omega, parity) sequence by order within its block
        series = {}
        for i, rows in enumerate(d["levels"]):
            per = {}
            for E, O, p in rows: per.setdefault((O, p), []).append(E)
            for key, Es in per.items():
                for n, E in enumerate(sorted(Es)): series.setdefault((key, n), {})[i] = E
        for (key, n), pts in series.items():
            ii = sorted(pts)
            path = " ".join(f"{X(b2[i]):.1f},{Y(min(max(pts[i], emin), emax)):.1f}" for i in ii if emin <= pts[i] <= emax)
            if path.count(",") > 1:
                out.append(f'<polyline points="{path}" fill="none" stroke="{col[key[1]]}" stroke-width="0.8" stroke-dasharray="{"" if key[0] < 6 else "3,2"}"/>')
    out.append("</svg>")
    open(os.path.join(HERE, "nilsson.svg"), "w").write("\n".join(out))
    print("wrote sims/run2209/nilsson.svg")


# ------------------------------------------------------------------ the set of nuclei
SET = [("O-16", 8, 8), ("Ca-40", 20, 20), ("Sn-132", 50, 82), ("Pb-208", 82, 126),
       ("Gd-156", 64, 92), ("Gd-158", 64, 94), ("Dy-162", 66, 96), ("Dy-164", 66, 98), ("Er-166", 68, 98), ("Er-168", 68, 100),
       ("Yb-172", 70, 102), ("Yb-174", 70, 104), ("Yb-176", 70, 106),
       ("Th-232", 90, 142), ("U-234", 92, 142), ("U-236", 92, 144), ("U-238", 92, 146), ("Pu-240", 94, 146), ("Pu-242", 94, 148),
       ("Pu-244", 94, 150), ("Cm-244", 96, 148), ("Cm-246", 96, 150), ("Cm-248", 96, 152), ("Sm-154", 62, 92), ("Fm-254", 100, 154)]
B2G = np.round(np.arange(-0.30, 0.5001, 0.05), 3)
B4G = np.round(np.array([-0.08, -0.04, 0.0, 0.04, 0.08, 0.12]), 3)
_LD = {}


def ld(b2, b4):
    k = (round(b2, 4), round(b4, 4))
    if k not in _LD: _LD[k] = ld_factors(*k)
    return _LD[k]


def surface(args):
    nm, Z, N, b2g, b4g = args
    t0 = time.time()
    dE = np.zeros((len(b2g), len(b4g)))
    for kind in "np":
        nu = Nucleus(Z, N, kind)
        for i, b2 in enumerate(b2g):
            for j, b4 in enumerate(b4g):
                (sh, sm, lam, fl), _ = nu.shell(float(b2), float(b4)); dE[i, j] += sh - sm
    BsBc = np.array([[ld(float(b2), float(b4)) for b4 in b4g] for b2 in b2g])
    eld = e_ld_def(Z, N, BsBc[..., 0], BsBc[..., 1])
    return nm, Z, N, dE, eld, time.time() - t0


def minimum(dE, eld, c, b2g, b4g):
    E = c * dE + eld
    i, j = np.unravel_index(np.argmin(E), E.shape)
    i0 = int(np.argmin(np.abs(b2g))); j0 = int(np.argmin(np.abs(b4g)))
    # parabolic refinement in b2 at the best b4 (grid step 0.05)
    b2 = b2g[i]
    if 0 < i < len(b2g) - 1:
        y0, y1, y2 = E[i - 1, j], E[i, j], E[i + 1, j]; den = y0 - 2 * y1 + y2
        if den > 0: b2 = b2g[i] + 0.5 * (b2g[1] - b2g[0]) * (y0 - y2) / den
    return float(b2), float(b4g[j]), float(E[i0, j0] - E[i, j]), float(E[i, j])


TEXT_B2 = {  # from memory, NOT checked against a source: (B(E2)-derived beta2, Raman et al. style; FRDM-like beta2)
    "O-16": (0.0, 0.0), "Ca-40": (0.0, 0.0), "Sn-132": (0.0, 0.0), "Pb-208": (0.0, 0.0), "Sm-154": (0.34, 0.27),
    "Gd-156": (0.34, 0.27), "Gd-158": (0.35, 0.28), "Dy-162": (0.34, 0.28), "Dy-164": (0.35, 0.29), "Er-166": (0.34, 0.28),
    "Er-168": (0.34, 0.28), "Yb-172": (0.33, 0.28), "Yb-174": (0.33, 0.28), "Yb-176": (0.31, 0.27),
    "Th-232": (0.26, 0.21), "U-234": (0.27, 0.22), "U-236": (0.28, 0.22), "U-238": (0.29, 0.23), "Pu-240": (0.29, 0.23),
    "Pu-242": (0.29, 0.24), "Pu-244": (0.29, 0.24), "Cm-244": (0.30, 0.23), "Cm-246": (0.30, 0.24), "Cm-248": (0.30, 0.24),
    "Fm-254": (0.0, 0.25)}


def run_set():
    from multiprocessing import Pool
    t0 = time.time(); res = {}
    with Pool(2) as p:
        for nm, Z, N, dE, eld, dt in p.imap_unordered(surface, [(nm, Z, N, B2G, B4G) for nm, Z, N in SET]):
            res[nm] = dict(Z=Z, N=N, dE=dE.tolist(), eld=eld.tolist())
            print(f"  {nm} done ({dt:.0f}s; total {time.time() - t0:.0f}s)", flush=True)
    json.dump(dict(b2=B2G.tolist(), b4=B4G.tolist(), res=res), open(os.path.join(HERE, "set.json"), "w"))
    report_set()


def report_set():
    d = json.load(open(os.path.join(HERE, "set.json"))); b2g = np.array(d["b2"]); b4g = np.array(d["b4"])
    print(f"\n== ground states: E(b2, b4) = c dE_shell + E_LD,def; grid b2 {b2g[0]}..{b2g[-1]} step 0.05 (parabolic refinement), b4 {list(b4g)}")
    print(f"   units: c_hw = {C_HW:.1f} MeV per walk unit (hw matched to 41 A^-1/3; put in), tie = {C_TIE:.2f}")
    print("   textbook beta2 from memory (B(E2)-derived; FRDM-like), NOT checked against a source")
    print(f"   {'nucleus':8s} {'dE_sph':>8s} | {'c_hw: b2':>9s} {'b4':>6s} {'gain':>6s} {'dE_sh(min)MeV':>13s} | {'tie: b2':>8s} {'b4':>6s} {'gain':>6s} | text b2")
    rows = {}
    for nm, Z, N in SET:
        r = d["res"][nm]; dE = np.array(r["dE"]); eld = np.array(r["eld"])
        i0 = int(np.argmin(np.abs(b2g))); j0 = int(np.argmin(np.abs(b4g)))
        a = minimum(dE, eld, C_HW, b2g, b4g); t = minimum(dE, eld, C_TIE, b2g, b4g)
        ia = int(np.argmin(np.abs(b2g - round(a[0] * 20) / 20))); ja = int(np.argmin(np.abs(b4g - a[1])))
        rows[nm] = (a, t)
        tb = TEXT_B2.get(nm, (None, None))
        print(f"   {nm:8s} {dE[i0, j0]:+.4f} | {a[0]:+9.3f} {a[1]:+6.2f} {a[2]:6.2f} {C_HW * dE[ia, ja]:+13.2f} | {t[0]:+8.3f} {t[1]:+6.2f} {t[2]:6.2f} | {tb[0]}; {tb[1]}")
    for lab, names in (("rare earths Gd-Yb", [n for n, *_ in SET[4:13]]), ("actinides Th-Cm", [n for n, *_ in SET[13:23]])):
        for k, u in ((0, "c_hw"), (1, "tie")):
            b = [rows[n][k][0] for n in names]; g = [rows[n][k][2] for n in names]
            print(f"   {lab:18s} {u:4s}: beta2 mean {np.mean(b):.3f} (range {min(b):.3f} to {max(b):.3f}); gain mean {np.mean(g):.2f} MeV (range {min(g):.2f} to {max(g):.2f})")
    print("\n   E(b2) at b4 = 0 and at the best b4, c_hw (MeV, relative to the sphere), for a few:")
    for nm in ("Pb-208", "Sn-132", "Er-166", "U-238", "Pu-240", "Gd-158"):
        r = d["res"][nm]; dE = np.array(r["dE"]); eld = np.array(r["eld"]); E = C_HW * dE + eld
        i0 = int(np.argmin(np.abs(b2g))); j0 = int(np.argmin(np.abs(b4g))); E = E - E[i0, j0]
        jb = int(np.unravel_index(np.argmin(E), E.shape)[1])
        print(f"   {nm:7s} b4=0:   " + " ".join(f"{v:+6.1f}" for v in E[:, j0]))
        print(f"   {'':7s} b4={b4g[jb]:+.2f}:" + " ".join(f"{v:+6.1f}" for v in E[:, jb]))
        print(f"   {'':7s} shell part c_hw dE at b4=0: " + " ".join(f"{v:+6.1f}" for v in C_HW * (dE[:, j0] - dE[i0, j0])))
    print("   b2 grid: " + " ".join(f"{b:+6.2f}" for b in b2g))


# ------------------------------------------------------------------ the chart: measured even-even nuclei, coarse grid
B2C = np.round(np.array([-0.2, -0.1, 0.0, 0.1, 0.2, 0.25, 0.3, 0.35, 0.4]), 3)
B4C = np.array([0.0])


def _chart_one(k):
    Z, N = k
    try:
        nm, Z, N, dE, eld, dt = surface((f"{Z},{N}", Z, N, B2C, B4C))
        return Z, N, dE[:, 0], eld[:, 0]
    except Exception as ex:
        return Z, N, None, None


def run_chart(which="ee"):
    import csv                                   # the measured table read as src/python/physics/tests/nuclei/test_chart.py's load() does (kept light here)
    M = {}
    for r in csv.DictReader(open(os.path.join(ROOT, "registry", "data", "iaea_ground_states.csv"))):
        try: Z, N = int(r["z"]), int(r["n"])
        except ValueError: continue
        if Z < 2 or N < 2 or not r["binding"].strip() or r["me_systematics"].strip() == "Y": continue
        M[(Z, N)] = 1
    keys = sorted(k for k in M if (k[0] % 2 == 0 and k[1] % 2 == 0) and k[0] >= 8 and k[1] >= 8)
    print(f"measured even-even nuclei with Z, N >= 8: {len(keys)}", flush=True)
    from multiprocessing import Pool
    t0 = time.time(); out = {}
    with Pool(2, maxtasksperchild=10) as p:
        for n, (Z, N, dE, eld) in enumerate(p.imap_unordered(_chart_one, keys, chunksize=2)):
            if dE is not None: out[(Z, N)] = (dE, eld)
            if n % 25 == 0: print(f"  {n}/{len(keys)} ({time.time() - t0:.0f}s)", flush=True)
    ks = sorted(out)
    np.savez(os.path.join(HERE, "chart.npz"), keys=np.array(ks), dE=np.array([out[k][0] for k in ks]),
             eld=np.array([out[k][1] for k in ks]), b2=B2C)
    report_chart()


def report_chart():
    sys.path.insert(0, os.path.join(ROOT, "holodeck"))
    import io, contextlib
    with contextlib.redirect_stdout(io.StringIO()):
        from physics.tests.nuclei import test_chart as T, nucleus as nu
    z = np.load(os.path.join(HERE, "chart.npz")); ks = [tuple(k) for k in z["keys"]]; dEs = z["dE"]; elds = z["eld"]; b2 = z["b2"]
    i0 = int(np.argmin(np.abs(b2)))
    print(f"\n== chart (even-even measured, Z, N >= 8): {len(ks)} nuclei; b2 grid {list(b2)}, b4 = 0")
    res = np.array([T.M[k] - nu.binding(*k) for k in ks])           # measured less formula (CRY-1869)
    A = np.array([k[0] + k[1] for k in ks])
    for c, lab in ((C_HW, "c_hw"), (C_TIE, "tie")):
        E = c * dEs + elds; im = np.argmin(E, 1)
        gain = E[np.arange(len(ks)), i0] - E[np.arange(len(ks)), im]; bmin = b2[im]
        emic = E[np.arange(len(ks)), im]                                 # microscopic energy at the minimum, MeV
        print(f"\n   unit {lab}: deformed (|b2| >= 0.1) {np.mean(np.abs(bmin) >= 0.1) * 100:.0f}%; gain mean {gain.mean():.2f}, max {gain.max():.2f} MeV")
        for nm, sel in (("all", A > 0), ("A < 100", A < 100), ("100 <= A < 150", (A >= 100) & (A < 150)), ("150 <= A <= 190", (A >= 150) & (A <= 190)),
                        ("190 < A <= 208", (A > 190) & (A <= 208)), ("A > 208", A > 208)):
            if sel.sum() > 3:
                r1 = np.corrcoef(gain[sel], res[sel])[0, 1]; r2 = np.corrcoef(-emic[sel], res[sel])[0, 1]
                print(f"      {nm:16s} n={sel.sum():4d}: formula residual mean {res[sel].mean():+.2f}; corr(gain, residual) {r1:+.2f}; "
                      f"corr(-E_micro(min), residual) {r2:+.2f}; mean b2_min {bmin[sel].mean():+.3f}; mean gain {gain[sel].mean():.2f}")
        # one-number fits (linear, outside the no-loss rule): formula + c' (-E_micro); textbook five + c' (-E_micro); and spherical
        def five(Z, N):
            AA = Z + N; return [AA, -AA ** (2 / 3), -Z * (Z - 1) / AA ** (1 / 3), -(N - Z) ** 2 / AA, 1 / math.sqrt(AA)]
        y = np.array([T.M[k] for k in ks]); X5 = np.array([five(*k) for k in ks])
        esph = c * dEs[:, i0]
        for nmf, col in (("E_micro at the deformed minimum", -emic), ("E_micro spherical (run 2206's kind)", -esph)):
            cf = np.linalg.lstsq(np.column_stack([X5, col]), y, rcond=None)[0]; d6 = y - np.column_stack([X5, col]) @ cf
            cf5 = np.linalg.lstsq(X5, y, rcond=None)[0]; d5 = y - X5 @ cf5
            k1 = np.dot(col, res) / np.dot(col, col); d1 = res - k1 * col
            print(f"      textbook five: {np.mean(np.abs(d5)):.3f}; + s x {nmf}: {np.mean(np.abs(d6)):.3f} (s = {cf[-1]:.3f});"
                  f"  formula: {np.mean(np.abs(res)):.3f} -> + s x it: {np.mean(np.abs(d1)):.3f} (s = {k1:.3f})")
        for nm, sel in (("N or Z = 50", np.array([50 in k for k in ks])), ("N or Z = 82", np.array([82 in k for k in ks])), ("A > 208", A > 208)):
            print(f"      {nm:12s} n={sel.sum():3d}: residual mean {res[sel].mean():+.2f}; gain mean {gain[sel].mean():.2f}; b2_min mean {bmin[sel].mean():+.3f}")
    np.savez(os.path.join(HERE, "chart_report.npz"), keys=np.array(ks), res=res)


if __name__ == "__main__":
    {"check": check, "nilsson": nilsson, "set": run_set, "report": report_set, "chart": run_chart, "chartreport": report_chart}[sys.argv[1]]()
