"""run2217: BCS pairing (constant strength by the average-gap method, and constant gap) with blocking, in the walk's deformed
Strutinsky sum (run 2209); the deformation minimum redone; the whole measured chart (2540 nuclei, odd ones included) fitted
three ways; half-lives as paper/figures/make_nuclear_chart.py; a candidate chart written HERE only.

    run.py check      vectorised levels against run 2209's; the uniform-spectrum test of the pairing correction
    run.py compute    levels near the Fermi level and Strutinsky numbers: the 25-nucleus set (beta2 x beta4) and the chart
                      (all measured Z, N >= 2 and the neighbours the half-life rules use; beta4 = 0) -> levels_set.npz,
                      levels_chart.npz (3 workers; progress in compute.log)
    run.py set        ground states of the set with and without pairing (stdout)
    run.py fit        pairing over the chart, deformed shares, fits (a), (b), (c), regions, half-lives, the svg (stdout)

A GUIDE throughout: every fitted number is a fit to measured binding. sims/run2206, sims/run2208, sims/run2209, holodeck/ and
paper/figures/ are imported read-only. Nothing outside sims/run2217 is written.
"""
import sys, os, math, json, time, io, contextlib, importlib.util, pickle, csv
for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "MKL_NUM_THREADS"): os.environ.setdefault(_v, "1")
sys.dont_write_bytecode = True
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(os.path.dirname(HERE))


def _imp(name, path):
    s = importlib.util.spec_from_file_location(name, path); m = importlib.util.module_from_spec(s)
    s.loader.exec_module(m); return m


R9 = _imp("run2209", os.path.join(ROOT, "sims", "run2209", "run.py"))     # defines only (imports run 2206's solver and run.py)
R6 = R9.R6
C_HW = R9.C_HW                       # 490.7 MeV per walk unit (run 2209; put in)
DELTA_MEV = 12.0                     # textbook average gap 12 / sqrt(A) MeV (from memory; put in)
NWIN_STORE = 40                      # levels stored each side of the Fermi level
B2C = np.round(np.array([-0.2, -0.1, -0.05, 0.0, 0.05, 0.1, 0.15, 0.2, 0.25, 0.3, 0.35, 0.4]), 3)
B4C = np.array([0.0])
B2S, B4S = R9.B2G, R9.B4G            # run 2209's set grid
SET = R9.SET
NFIELD = 6 + 2 * NWIN_STORE + 1      # sharp, smooth, lambda~, g~, lo, flag, then the stored levels


# ------------------------------------------------------------------ the levels: run 2209's Nucleus with the block assembly vectorised
class Nuc(R9.Nucleus):
    def levels_fast(s, b2, b4):
        fl = s.multipoles(b2, b4)
        if b2 == 0 and b4 == 0: fl = 0 * fl
        Ediag = np.concatenate(s.Ekeep)
        out = []
        for par in (0, 1):
            cols = np.concatenate([s.idx[k] for k, (l, j2) in enumerate(R9.KAPPAS) if l % 2 == par])
            Up, Lp = s.U[:, cols], s.L[:, cols]
            MU_ = [s.cS * (Up.T * (s.rw * fl[i])) @ Up + s.cD * (Lp.T * (s.rw * fl[i])) @ Lp for i in range(len(fl))]
            for O2 in range(1, 2 * R9.LMAX + 2, 2):
                ks, c = R9.ang(O2, par)
                if not ks: continue
                counts = [len(s.idx[k]) for k in ks]
                ii = np.concatenate([s.idx[k] for k in ks])
                if len(ii):
                    loc = np.searchsorted(cols, ii); lab = np.repeat(np.arange(len(ks)), counts)
                    H = np.diag(Ediag[ii]); sub = np.ix_(loc, loc); cl = np.ix_(lab, lab)
                    for i in range(len(fl)):
                        if np.abs(c[i]).max() > 1e-13: H += c[i][cl] * MU_[i][sub]
                    out.append(np.linalg.eigvalsh(H))
                for k in ks: out.append(s.Eout[k][0])
            del MU_
        return np.concatenate(out)

    def numbers(s, b2, b4):
        """[sharp, smooth, lambda~, g~(lambda~), lo, flag, levels lo .. lo + 2 NWIN_STORE] (walk units); NaN if no crossing."""
        e = np.sort(s.levels_fast(b2, b4)); g = np.full(len(e), 2.0)
        _, _, ef, gf, _ = s.e_ref
        Nq = s.N if s.kind == "n" else s.Z; gam = R6.GAMMA * R6.hw(s.A)
        out = np.full(NFIELD, np.nan)
        iF = Nq // 2; lo = max(0, iF - NWIN_STORE); w = e[lo:lo + 2 * NWIN_STORE + 1]
        out[4] = lo; out[6:6 + len(w)] = w
        try: sharp, smooth, lam, flag = R6.strutinsky(e, g, ef, gf, Nq, gam)
        except ValueError: return out
        K = lambda u: np.interp(u, R6._U, R6._K, left=0.0, right=0.0)
        gsm = ((g * K((lam - e) / gam)).sum() - (gf * K((lam - ef) / gam)).sum()) / gam
        out[:4] = sharp, smooth, lam, gsm; out[5] = flag
        return out


def nucleus_numbers(args):
    Z, N, b2g, b4g = args
    t0 = time.time()
    res = np.full((2, len(b2g), len(b4g), NFIELD), np.nan)
    try:
        for q, kind in enumerate("np"):
            nu = Nuc(Z, N, kind)
            for i, b2 in enumerate(b2g):
                for j, b4 in enumerate(b4g):
                    res[q, i, j] = nu.numbers(float(b2), float(b4))
        err = ""
    except Exception as ex:
        err = repr(ex)
    return Z, N, res, err, time.time() - t0


# ------------------------------------------------------------------ the nuclei
OFFS = ((1, -1), (-1, 1), (-2, -2), (0, -1), (0, -2), (-1, 0), (-2, 0))    # neighbours make_nuclear_chart.lifetimes() reads


def measured_keys():
    """The measured table read as src/python/physics/tests/nuclei/test_chart.py does (checked against it in 'fit')."""
    M = set()
    for r in csv.DictReader(open(os.path.join(ROOT, "registry", "data", "iaea_ground_states.csv"))):
        try: Z, N = int(r["z"]), int(r["n"])
        except ValueError: continue
        if Z < 2 or N < 2 or not r["binding"].strip() or r["me_systematics"].strip() == "Y": continue
        M.add((Z, N))
    return M


def chart_keys():
    M = measured_keys(); K = set(M)
    for (Z, N) in M:
        for dz, dn in OFFS:
            if Z + dz >= 2 and N + dn >= 2: K.add((Z + dz, N + dn))
    return sorted(M), sorted(K)


def compute():
    from multiprocessing import Pool
    log = open(os.path.join(HERE, "compute.log"), "a")
    def say(m): print(m, flush=True); log.write(m + "\n"); log.flush()
    M, K = chart_keys()
    jobs = []
    pset = os.path.join(HERE, "levels_set.npz"); pch = os.path.join(HERE, "levels_chart.npz"); part = os.path.join(HERE, "chart_partial.pkl")
    have_set = os.path.exists(pset)
    done = pickle.load(open(part, "rb")) if os.path.exists(part) else {}
    if not have_set: jobs += [("set", Z, N, B2S, B4S) for nm, Z, N in SET]
    jobs += [("chart", Z, N, B2C, B4C) for (Z, N) in sorted(K, key=lambda k: -(k[0] + k[1])) if (Z, N) not in done]
    say(f"compute: measured {len(M)}, with neighbours {len(K)}; already done {len(done)}; jobs {len(jobs)}; set {'kept' if have_set else 'queued'}")
    setres = {}; t0 = time.time(); n = 0
    with Pool(2, maxtasksperchild=40) as p:
        for (tag, *_), (Z, N, res, err, dt) in zip(jobs, p.imap(nucleus_numbers, [j[1:] for j in jobs], chunksize=1)):
            n += 1
            if err: say(f"  ERROR {tag} Z={Z} N={N}: {err}")
            if tag == "set":
                setres[(Z, N)] = res
                if len(setres) == len(SET):
                    np.savez(pset, keys=np.array(sorted(setres)), res=np.array([setres[k] for k in sorted(setres)]), b2=B2S, b4=B4S)
                    say(f"  set written ({time.time() - t0:.0f}s)")
            else:
                done[(Z, N)] = res[:, :, 0, :].astype(np.float64)
                if len(done) % 100 == 0:
                    pickle.dump(done, open(part, "wb"))
                    say(f"  chart {len(done)}/{len(K)} ({time.time() - t0:.0f}s; last Z={Z} N={N} {dt:.1f}s)")
    ks = sorted(done)
    np.savez(pch, keys=np.array(ks), res=np.array([done[k] for k in ks]), b2=B2C)
    say(f"chart written: {len(ks)} nuclei ({time.time() - t0:.0f}s)")


# ------------------------------------------------------------------ BCS, vectorised over problems (bisection; robust)
def _lam(eps, msk, n, D, it=64):
    """lambda with sum (1 - (e - lambda)/E) = n over the masked levels, for gap D (arrays over problems)."""
    big = np.where(msk, eps, np.nan)
    lo = np.nanmin(big, 1) - 2 - 50 * D; hi = np.nanmax(big, 1) + 2 + 50 * D
    for _ in range(it):
        mid = 0.5 * (lo + hi)
        x = eps - mid[:, None]; E = np.sqrt(x * x + (D * D)[:, None])
        Nn = np.where(msk, 1 - x / E, 0).sum(1)
        up = Nn < n; lo = np.where(up, mid, lo); hi = np.where(up, hi, mid)
    return 0.5 * (lo + hi)


def bcs(eps, msk, n, G=None, Dfix=None, it=56):
    """Pairs on twofold levels eps (P, L) with mask; n particles. Constant G (gap equation solved; Delta = 0 if it has no
    solution) or a fixed gap Dfix. Returns (Delta, lambda, E = sum 2 v^2 e - Delta^2 / G_used)."""
    eps = np.where(msk, eps, 0.0)
    if Dfix is not None:
        D = Dfix.copy(); lam = _lam(eps, msk, n, D)
    else:
        lg_lo = np.full(len(n), math.log(1e-7)); lg_hi = np.full(len(n), math.log(1.0))
        def f(D):
            lam = _lam(eps, msk, n, D); x = eps - lam[:, None]; E = np.sqrt(x * x + (D * D)[:, None])
            return 0.5 * G * np.where(msk, 1 / E, 0).sum(1) - 1, lam
        f0, _ = f(np.exp(lg_lo)); has = f0 > 0
        for _ in range(it):
            mid = 0.5 * (lg_lo + lg_hi); fv, _ = f(np.exp(mid))
            lg_lo = np.where(fv > 0, mid, lg_lo); lg_hi = np.where(fv > 0, lg_hi, mid)
        D = np.where(has, np.exp(0.5 * (lg_lo + lg_hi)), 0.0)
        lam = _lam(eps, msk, n, np.maximum(D, 1e-12))
    x = eps - lam[:, None]; E = np.sqrt(x * x + (np.maximum(D, 1e-300) ** 2)[:, None])
    v2 = np.where(msk, 0.5 * (1 - x / E), 0)
    Gu = G if Dfix is None else 2 / np.where(msk, 1 / E, 0).sum(1)
    Eb = (2 * v2 * eps).sum(1) - np.where(D > 0, D * D / Gu, 0)
    sharp_like = D == 0                                     # collapsed: the sharp filling (v2 = 1 below lambda)
    if sharp_like.any():
        srt = np.sort(np.where(msk, eps, np.inf), 1)
        cum = np.cumsum(np.where(np.isfinite(srt), 2 * srt, 0), 1)
        k = (n // 2).astype(int)
        Eb = np.where(sharp_like, np.where(k > 0, cum[np.arange(len(n)), np.maximum(k - 1, 0)], 0), Eb)
    return D, lam, Eb


def pair_correction(win, lo, Nq, A, gsm, mode="G"):
    """delta P = P - P~ for arrays of problems (one nucleus, kind and shape each), walk units.
    win (P, 2W+1) stored levels from absolute index lo; Nq particles of the kind; gsm the smooth density (particles / energy)."""
    P = len(Nq); W = NWIN_STORE
    rho = np.maximum(gsm, 1e-9) / 2                                  # twofold levels per energy
    Om = R6.hw(A)                                                    # window half-width hw(A) (put in)
    nw = np.clip(np.round(rho * Om), 2, W - 2).astype(int)
    iF = (Nq // 2 - lo).astype(int)                                  # stored index of the first level not fully filled
    ndn = np.minimum(nw, iF)
    odd = (Nq % 2).astype(bool)
    Dt = DELTA_MEV / np.sqrt(A) / C_HW
    L = 2 * W + 1; col = np.arange(L)[None, :]
    first = (iF - ndn)[:, None]; last = (iF + nw + odd)[:, None]          # window [first, last)
    inwin = (col >= first) & (col < last) & np.isfinite(win)
    nup = nw.astype(float)
    if mode.endswith("b"):                                           # post hoc: the pseudo-continuum (levels >= 0) left out
        above = col >= (iF + odd)[:, None]
        inwin &= ~above | (np.nan_to_num(win, nan=1.0) < 0)
        nup = (inwin & above).sum(1).astype(float)
    Oup, Odn = nup / rho, ndn / rho
    invG = 0.5 * rho * (np.arcsinh(Oup / Dt) + np.arcsinh(np.maximum(Odn, 1e-12) / Dt))
    G = 1 / invG
    Pt = 0.5 * rho * (Oup * (Oup - np.sqrt(Oup ** 2 + Dt ** 2)) + Odn * (Odn - np.sqrt(Odn ** 2 + Dt ** 2)))
    sharp = np.where((col >= first) & (col < iF[:, None]) & np.isfinite(win), 2 * win, 0).sum(1) \
        + np.where(odd, np.take_along_axis(np.nan_to_num(win), iF[:, None], 1)[:, 0], 0)
    npair = 2 * ndn
    Ebest = np.full(P, np.inf)
    cands = (0,) if not odd.any() else (-1, 0, 1)
    for d in cands:
        if d == 0:
            b = iF
        else:
            b = iF + d
        blk = odd & (b >= first[:, 0]) & (b < last[:, 0])
        msk = inwin.copy()
        msk[blk, b[blk]] = False
        if d != 0:                                                   # candidates off the Fermi level: only the odd problems
            use = blk
        else:
            use = np.ones(P, bool) & (blk | ~odd)
        if not use.any(): continue
        ii = np.where(use)[0]
        kw = dict(G=G[ii]) if mode.startswith("G") else dict(Dfix=np.full(len(ii), 1.0) * Dt[ii])
        D, lam, Eb = bcs(win[ii].copy(), msk[ii], npair[ii].astype(float), **kw)
        eb = np.where(odd[ii], np.take_along_axis(np.nan_to_num(win[ii]), b[ii][:, None], 1)[:, 0], 0)
        Ebest[ii] = np.minimum(Ebest[ii], Eb + eb)
    Pc = Ebest - sharp
    return Pc - Pt, dict(P=Pc, Pt=Pt, G=G, nw=nw)


def check():
    print("== vectorised levels against run 2209's levels()")
    for Z, N, kind, b2, b4 in ((92, 146, "n", 0.3, 0.04), (62, 92, "p", 0.25, 0.08), (8, 8, "n", -0.2, 0.0), (3, 4, "p", 0.4, 0.0)):
        nu = Nuc(Z, N, kind)
        a = np.sort([x[0] for x in nu.levels(b2, b4)]); b = np.sort(nu.levels_fast(b2, b4))
        print(f"   Z={Z} N={N} {kind} b2={b2} b4={b4}: {len(a)} levels; max |diff| {np.max(np.abs(a - b)):.2e}")
    print("\n== uniform spectrum: twofold levels spaced 1/rho around the Fermi level; delta P = P - P~ (MeV at c_hw), constant G")
    for A in (20, 60, 120, 208, 250):
        Dt = DELTA_MEV / math.sqrt(A)
        for rho_mev in (0.5, 1.0, 2.5, 5.0):
            rho = rho_mev * C_HW
            for Nq in (40, 41):
                lo = Nq // 2 - NWIN_STORE
                idx = np.arange(lo, lo + 2 * NWIN_STORE + 1)
                win = ((idx - Nq / 2 + (0.5 if Nq % 2 == 0 else 0.0)) / rho)[None, :]
                gsm = np.array([2 * rho])
                dP, info = pair_correction(win, np.array([lo]), np.array([Nq]), np.array([float(A)]), gsm)
                dPc, _ = pair_correction(win, np.array([lo]), np.array([Nq]), np.array([float(A)]), gsm, mode="D")
                print(f"   A={A:3d} Delta~={Dt:.2f} MeV rho={rho_mev:.1f}/MeV (rho Delta~ {rho_mev * Dt:.1f}) Nq={Nq}: "
                      f"P {info['P'][0] * C_HW:+.3f}, P~ {info['Pt'][0] * C_HW:+.3f}, dP {dP[0] * C_HW:+.3f} MeV (const gap {dPc[0] * C_HW:+.3f}); n_w {info['nw'][0]}")


# ------------------------------------------------------------------ energies over a grid from the stored numbers
def energies(res, Z, N, b2g, b4g, mode):
    """res (2, nb2, nb4, NFIELD) -> E(b2, b4) in MeV = c (dE_sh + dP_n + dP_p) + E_LD,def; mode None (no pairing), 'G', 'D'."""
    A = Z + N
    sh = res[..., 0] - res[..., 1]
    tot = sh.sum(0)
    if mode is not None:
        for q, Nq in ((0, N), (1, Z)):
            r = res[q].reshape(-1, NFIELD)
            dP, _ = pair_correction(r[:, 6:], r[:, 4], np.full(len(r), Nq), np.full(len(r), float(A)), r[:, 3], mode)
            tot = tot + dP.reshape(sh.shape[1:])
    eld = np.array([[R9.e_ld_def(Z, N, *R9.ld(float(b2), float(b4))) for b4 in b4g] for b2 in b2g])
    return C_HW * tot + eld


MODES = ((None, "no pairing"), ("G", "BCS const G"), ("Gb", "const G, bound"), ("D", "const gap"), ("Db", "const gap, bound"))


def set_report():
    z = np.load(os.path.join(HERE, "levels_set.npz")); keys = [tuple(k) for k in z["keys"]]; RES = z["res"]
    b2g, b4g = z["b2"], z["b4"]
    i0 = int(np.argmin(np.abs(b2g))); j0 = int(np.argmin(np.abs(b4g)))
    print("== the 25-nucleus set: ground states on run 2209's grid (beta2 -0.3..0.5 step 0.05, parabolic refinement; beta4 step 0.04)")
    print("   E = c (dE_shell + dP) + E_LD,def, c = 490.7 MeV per walk unit; per mode: beta2, beta4, gain = E(0,0) - E(min) MeV, "
          "and dP(0) = the pairing correction at the sphere (MeV)")
    print("   modes: " + "; ".join(f"{m}: {l}" for m, l in MODES) + "  ('bound': levels >= 0, the pseudo-continuum, left out of BCS; post hoc)")
    print(f"   {'nucleus':8s} | " + " | ".join(f"{str(m):>5s}: b2    b4  gain  dP(0)" for m, _ in MODES) + " | text b2")
    rows = {}
    for nm, Z, N in SET:
        r = RES[keys.index((Z, N))]
        E0 = energies(r, Z, N, b2g, b4g, None)
        out = []; cells = []
        for mode, _ in MODES:
            E = E0 if mode is None else energies(r, Z, N, b2g, b4g, mode)
            m = R9.minimum(np.nan_to_num(E, nan=1e9) / C_HW, np.zeros_like(E), C_HW, b2g, b4g)
            out.append(m); cells.append(f"{m[0]:+.3f} {m[1]:+.2f} {m[2]:5.2f} {E[i0, j0] - E0[i0, j0]:+6.2f}")
        rows[nm] = out
        print(f"   {nm:8s} | " + " | ".join(cells) + f" | {R9.TEXT_B2.get(nm, (None, None))[1]}")
    for lab, names in (("rare earths Gd-Yb", [n for n, *_ in SET[4:13]]), ("actinides Th-Cm", [n for n, *_ in SET[13:23]])):
        for k, (mode, u) in enumerate(MODES):
            b = [rows[n][k][0] for n in names]; g = [rows[n][k][2] for n in names]
            print(f"   {lab:18s} {u:16s}: beta2 mean {np.mean(b):.3f} ({min(b):.3f} to {max(b):.3f}); gain mean {np.mean(g):.2f} MeV ({min(g):.2f} to {max(g):.2f})")
    json.dump({nm: {str(MODES[k][0]): list(map(float, x)) for k, x in enumerate(v)} for nm, v in rows.items()},
              open(os.path.join(HERE, "set_minima.json"), "w"), indent=0)


# ------------------------------------------------------------------ the chart
def chart_micro(mode):
    """{(Z, N): (E_micro, beta2_min, gain)} at c_hw on the chart grid (beta4 = 0). E_micro = E(beta_min), E_LD(0) = 0."""
    z = np.load(os.environ.get("R2217_CHART", os.path.join(HERE, "levels_chart.npz"))); keys = [tuple(k) for k in z["keys"]]; RES = z["res"]; b2g = z["b2"]
    i0 = int(np.argmin(np.abs(b2g)))
    A = np.array([k[0] + k[1] for k in keys], float)
    sh = (RES[..., 0] - RES[..., 1]).sum(1)                                # (nuc, nb2)
    tot = sh.copy()
    if mode is not None:
        for q in (0, 1):
            Nq = np.array([k[1] if q == 0 else k[0] for k in keys])
            r = RES[:, q].reshape(-1, NFIELD)
            NqR, AR = np.repeat(Nq, len(b2g)), np.repeat(A, len(b2g)); dP = np.full(len(r), np.nan)
            for c0 in range(0, len(r), 3000):                       # in chunks (memory)
                sl = slice(c0, c0 + 3000); ok = np.isfinite(r[sl, 3]) & (r[sl, 3] > 0)
                if ok.any():
                    rr = r[sl][ok]; dP[np.arange(len(r))[sl][ok]] = pair_correction(rr[:, 6:], rr[:, 4], NqR[sl][ok], AR[sl][ok], rr[:, 3], mode)[0]
            tot = tot + dP.reshape(sh.shape)
    eld = np.array([[R9.e_ld_def(Z, N, *R9.ld(float(b2), 0.0)) for b2 in b2g] for (Z, N) in keys])
    E = C_HW * tot + eld
    out = {}
    for n, k in enumerate(keys):
        e = E[n]
        if not np.isfinite(e).any(): continue
        im = int(np.nanargmin(e))
        out[k] = (float(e[im]), float(b2g[im]), float(e[i0] - e[im]) if np.isfinite(e[i0]) else float("nan"))
    return out, b2g


def fit_report():
    sys.path.insert(0, os.path.join(ROOT, "paper", "figures")); sys.path.insert(0, os.path.join(ROOT, "holodeck"))
    with contextlib.redirect_stdout(io.StringIO()):
        import make_nuclear_chart as MC
        from physics import nucleus as nu
        R8 = _imp("run2208", os.path.join(ROOT, "sims", "run2208", "run.py"))
    M = MC.M; KEYS = list(M); FIT = R8.FIT
    assert set(KEYS) == set(measured_keys()), "measured table differs from test_nucleus's"
    print(f"measured nuclei {len(KEYS)} (Z, N >= 2); the chart's fit set {len(FIT)} (A >= 16, Z, N >= 8)")
    results = {}
    micro = {}
    for mode, _ in MODES:
        t0 = time.time(); micro[mode], b2g = chart_micro(mode)
        print(f"   E_micro computed, pairing {mode}: {len(micro[mode])} nuclei ({time.time() - t0:.0f}s)")
    miss = [k for k in KEYS if k not in micro["Gb"]]
    print(f"   measured nuclei without E_micro (no Strutinsky crossing at any shape): {len(miss)} {miss[:12]}")

    # ---- deformation with and without pairing
    print("\n== shapes over the chart (beta4 = 0; grid " + " ".join(f"{b:+.2f}" for b in b2g) + ")")
    ee8 = [k for k in KEYS if k[0] % 2 == 0 and k[1] % 2 == 0 and k[0] >= 8 and k[1] >= 8 and k in micro["G"]]
    allk = [k for k in KEYS if k in micro["G"]]
    for mode, lab in MODES:
        m = micro[mode]
        for nm, ks in (("even-even Z,N>=8", ee8), ("all measured", allk)):
            b = np.array([m[k][1] for k in ks]); g = np.array([m[k][2] for k in ks])
            print(f"   {lab:16s} {nm:17s} n={len(ks)}: abs(b2) >= 0.1: {100 * np.mean(np.abs(b) >= 0.1):.0f}%, >= 0.15: "
                  f"{100 * np.mean(np.abs(b) >= 0.15):.0f}%; oblate {100 * np.mean(b < -0.01):.0f}%; gain mean {np.nanmean(g):.2f}, max {np.nanmax(g):.2f} MeV")
        for nm, sel in (("rare earths 150-190 e-e", lambda Z, N: 150 <= Z + N <= 190), ("A > 220 e-e", lambda Z, N: Z + N > 220),
                        ("N or Z magic e-e", lambda Z, N: Z in (8, 20, 28, 50, 82) or N in (8, 20, 28, 50, 82, 126))):
            ks = [k for k in ee8 if sel(*k)]
            b = np.array([m[k][1] for k in ks]); g = np.array([m[k][2] for k in ks])
            print(f"      {nm:24s} n={len(ks):3d}: mean b2 {b.mean():+.3f}; deformed {100 * np.mean(np.abs(b) >= 0.1):.0f}%; gain mean {np.nanmean(g):.2f}")
    for nm, k in (("O-16", (8, 8)), ("Ca-40", (20, 20)), ("Ni-56", (28, 28)), ("Sn-132", (50, 82)), ("Pb-208", (82, 126)), ("Sm-148", (62, 86)),
                  ("Sm-154", (62, 92)), ("Er-166", (68, 98)), ("Er-167", (68, 99)), ("Yb-174", (70, 104)), ("Pt-196", (78, 118)),
                  ("Ra-226", (88, 138)), ("U-238", (92, 146)), ("U-235", (92, 143)), ("Kr-76", (36, 40)), ("Zr-100", (40, 60))):
        if k in micro["G"]:
            print(f"   {nm:7s}: b2 " + ", ".join(f"{m} {micro[m][k][1]:+.2f}" for m, _ in MODES) + ";  gain " +
                  ", ".join(f"{m} {micro[m][k][2]:.2f}" for m, _ in MODES) + ";  E_micro " + ", ".join(f"{m} {micro[m][k][0]:+.2f}" for m, _ in MODES))

    # ---- odd-even staggering in E_micro (a check: blocking should make odd nuclei less bound)
    def stag(m, sel):
        v = []
        for (Z, N) in KEYS:
            if N % 2 == 1 and sel(Z, N) and all(k in m for k in ((Z, N - 1), (Z, N), (Z, N + 1))):
                v.append(m[(Z, N)][0] - 0.5 * (m[(Z, N - 1)][0] + m[(Z, N + 1)][0]))
        return np.mean(v), len(v)
    print("\n== odd-neutron staggering of E_micro, E(odd) - mean of the even neighbours (MeV; the textbook odd-even mass difference is about +12/sqrt(A))")
    for mode, lab in MODES:
        print(f"   {lab:16s}: " + ", ".join(f"{nm} {stag(micro[mode], s)[0]:+.2f} (n={stag(micro[mode], s)[1]})" for nm, s in
                                         (("A 40-100", lambda Z, N: 40 <= Z + N < 100), ("100-150", lambda Z, N: 100 <= Z + N < 150),
                                          ("150-208", lambda Z, N: 150 <= Z + N <= 208), (">208", lambda Z, N: Z + N > 208))) +
              f";  12/sqrt(A) at 70, 125, 180, 230: {12 / math.sqrt(70):.2f}, {12 / math.sqrt(125):.2f}, {12 / math.sqrt(180):.2f}, {12 / math.sqrt(230):.2f}")

    # ---- the fits
    used_zero = set()
    def Em(mode):
        m = micro[mode]
        def f(Z, N):
            if (Z, N) in m: return m[(Z, N)][0]
            used_zero.add((Z, N)); return 0.0
        return f

    def five(Z, N, delta=True):
        A = Z + N; d = (1 if (Z % 2 == 0 and N % 2 == 0) else -1 if (Z % 2 and N % 2) else 0) / math.sqrt(A)
        c = [A, -A ** (2 / 3), -Z * (Z - 1) / A ** (1 / 3), -(N - Z) ** 2 / A]
        return c + [d] if delta else c

    def direct(cols, fitset):
        X = np.array([[c(*k) for c in cols] for k in fitset]); y = np.array([M[k] for k in fitset])
        coef = np.linalg.lstsq(X, y, rcond=None)[0]
        B = lambda Z, N: float(sum(a * c(Z, N) for a, c in zip(coef, cols)))
        return coef, B

    REG = [("all", lambda Z, N: True), ("N or Z = 50", lambda Z, N: 50 in (Z, N)), ("N or Z = 82", lambda Z, N: 82 in (Z, N)),
           ("N = 126", lambda Z, N: N == 126), ("A > 208", lambda Z, N: Z + N > 208), ("rare earths 150-190", lambda Z, N: 150 <= Z + N <= 190),
           ("light 16-60", lambda Z, N: 16 <= Z + N <= 60), ("A < 16", lambda Z, N: Z + N < 16), ("even-even", lambda Z, N: Z % 2 == 0 and N % 2 == 0),
           ("odd A", lambda Z, N: (Z + N) % 2 == 1), ("odd-odd", lambda Z, N: Z % 2 == 1 and N % 2 == 1)]

    def regions(B):
        d = {k: M[k] - B(*k) for k in KEYS}
        out = {}
        for nm, sel in REG:
            v = np.array([d[k] for k in KEYS if sel(*k)])
            out[nm] = (len(v), float(np.mean(np.abs(v))), float(np.sqrt(np.mean(v ** 2))), float(np.mean(v)))
        return out

    VAR = {}
    em = {mode: Em(mode) for mode, _ in MODES}
    # (a) textbook five + s E_micro, on all 2540 (run 2158's way)
    for lab, delta, mode in (("T: textbook five (control)", True, "skip"), ("a: five + s E_micro (BCS const G)", True, "G"),
                             ("a-Gb: five + s E_micro (const G, bound)", True, "Gb"), ("a'-Gb: four (no delta) + s E_micro (const G, bound)", False, "Gb"),
                             ("a-D: five + s E_micro (const gap)", True, "D"), ("a-Db: five + s E_micro (const gap, bound)", True, "Db"),
                             ("a'-Db: four (no delta) + s E_micro (const gap, bound)", False, "Db"),
                             ("a-none: five + s E_micro (no pairing)", True, None)):
        cols = [lambda Z, N, i=i, dl=delta: five(Z, N, dl)[i] for i in range(5 if delta else 4)]
        names = ["a_v", "a_s", "a_c", "a_a"] + (["a_p"] if delta else [])
        if mode != "skip":
            cols.append(lambda Z, N, f=em[mode]: -f(Z, N)); names.append("s")
        coef, B = direct(cols, KEYS)
        VAR[lab] = dict(B=B, Bout=B, coef=dict(zip(names, map(float, coef))), nfit=len(coef), kind="direct")
    # (b), (c): run 2208's columns, fitted on the chart's 2457, the no-loss rule over all 2540
    def nolos(cols, names):
        X = np.array([[c(*k) for c in cols] for k in FIT]); y = np.array([M[k] - R8.fixed(*k) for k in FIT])
        coef = np.linalg.lstsq(X, y, rcond=None)[0]
        B, plc = R8.make(cols, coef)
        return dict(B=B, Bout=plc, coef=dict(zip(names, map(float, coef))), nfit=len(coef), kind="no-loss", cols=cols, c=coef)
    VAR["chart (refit check)"] = nolos([R8.col_pair, R8.col_chart], ["PAIR", "UNIT"])
    VAR["A0: chart without hand shells"] = nolos([R8.col_pair, R8.col_noshell], ["PAIR", "UNIT"])
    VAR["b: A0 + s E_micro (BCS const G)"] = nolos([R8.col_pair, R8.col_noshell, lambda Z, N: -em["G"](Z, N)], ["PAIR", "UNIT", "s"])
    for md in ("Gb", "D", "Db", None):
        VAR[f"b-{md}: A0 + s E_micro"] = nolos([R8.col_pair, R8.col_noshell, lambda Z, N, md=md: -em[md](Z, N)], ["PAIR", "UNIT", "s"])
    for md in ("Gb", "Db"):
        VAR[f"b'-{md}: A0 without odd() + s E_micro"] = nolos([R8.col_pair, R8.col_noodd, lambda Z, N, md=md: -em[md](Z, N)], ["PAIR", "UNIT", "s"])
    VAR["c: chart + s E_micro (BCS const G)"] = nolos([R8.col_pair, R8.col_chart, lambda Z, N: -em["G"](Z, N)], ["PAIR", "UNIT", "s"])
    for md in ("Gb", "D", "Db", None):
        VAR[f"c-{md}: chart + s E_micro"] = nolos([R8.col_pair, R8.col_chart, lambda Z, N, md=md: -em[md](Z, N)], ["PAIR", "UNIT", "s"])

    print("\n== binding on all measured nuclei (MeV, measured less calculated): mean |miss| / rms / mean signed, by region")
    hdr = ["all", "N or Z = 50", "N or Z = 82", "N = 126", "A > 208", "rare earths 150-190", "light 16-60", "A < 16", "even-even", "odd A", "odd-odd"]
    reg_chart = regions(nu.binding)
    print(f"   region counts: " + ", ".join(f"{h} {reg_chart[h][0]}" for h in hdr))
    def show(lab, r):
        print(f"   {lab}")
        print("      " + "; ".join(f"{h}: {r[h][1]:.2f}/{r[h][2]:.2f}/{r[h][3]:+.2f}" for h in hdr))
    show("chart as it is (src/python/physics/nucleus.py, CRY-1869)", reg_chart); results["chart"] = dict(regions=reg_chart)
    for lab, v in VAR.items():
        r = regions(v["B"]); v["regions"] = r
        show(f"{lab}; fitted {v['nfit']}: " + ", ".join(f"{a} = {b:.4f}" for a, b in v["coef"].items()), r)
        results[lab] = dict(regions=r, coef=v["coef"], nfit=v["nfit"])
    print(f"   E_micro set to 0 at {len(used_zero)} nuclei the formulas reached that were not computed (outside the measured table and its neighbours)")

    # where the no-loss rule takes a measured nucleus's binding from an uncomputed one
    for lab in ("b: A0 + s E_micro (BCS const G)", "b-Gb: A0 + s E_micro", "c-Gb: chart + s E_micro"):
        v = VAR[lab]; cnt = 0
        for k in KEYS:
            if abs(v["B"](*k) - v["Bout"](*k)) > 1e-9:
                # held from below: find which nucleus supplies it
                z, n = k; best = None
                for zz in range(2, z + 1):
                    for nn in range(2, n + 1):
                        if abs(v["Bout"](zz, nn) - v["B"](*k)) < 1e-9: best = (zz, nn)
                if best is not None and best not in micro["Gb"]: cnt += 1
        print(f"   {lab}: measured nuclei held from an uncomputed nucleus: {cnt}")

    print("\n== HALF-LIVES (make_nuclear_chart.lifetimes() and half_life_numbers(), imported unchanged; the three clock numbers refitted)")
    buf = io.StringIO()
    with contextlib.redirect_stdout(buf): MC.half_life_numbers("BEFORE: the chart, src/python/physics/nucleus.py", MC.LIFE, MC.MODE, MC.CLOCK, MC.QB)
    print(buf.getvalue(), end=""); results["chart"]["half_lives"] = buf.getvalue()
    lives = {}
    for lab, v in VAR.items():
        if lab.startswith("chart (refit"): continue
        life, mode, clock, q = MC.lifetimes(v["B"], v["Bout"])
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf): MC.half_life_numbers(lab, life, mode, clock, q)
        print(buf.getvalue(), end=""); results[lab]["half_lives"] = buf.getvalue(); lives[lab] = (life, mode)
    # pick the candidate: best mean on all 2540 among the walk-shell formulas (a, a', b, b')
    cand = min([l for l in VAR if l[0] in "ab" and not l.startswith("A0")], key=lambda l: VAR[l]["regions"]["all"][1])
    B = VAR[cand]["B"]; life, mode = lives[cand]
    MC.CALC = {k: B(*k) for k in M}; MC.DIFF = {k: M[k] - MC.CALC[k] for k in M}; MC.LIFE = life; MC.MODE = mode
    svg = os.environ.get("R2217_SVG", os.path.join(HERE, "nuclear_chart_candidate.svg")); open(svg, "w").write(MC.build())
    print(f"\nwrote {os.path.relpath(svg, ROOT)}: the chart's five panels, (b), (c), (e) from '{cand}'")
    results["candidate"] = cand
    json.dump(results, open(os.environ.get("R2217_JSON", os.path.join(HERE, "results.json")), "w"), indent=1)


if __name__ == "__main__":
    {"check": check, "compute": compute, "set": set_report, "fit": fit_report}[sys.argv[1]]()
