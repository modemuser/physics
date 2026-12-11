"""Run 1777: N walkers per chi with the extra (N-1) x 3 copies of the sixteen given their own
mass M_mir (they must not be light: three light generations only). Columns: M_4 (N x copy 4),
M_mir ((N-1) x copies 1..3), M_X (LQ + slab5), M_D, M_T. Gauge loops on. Positivity on the path,
every mass >= 100 GeV, M_4 and M_mir >= 1 TeV. Lambda grid step 0.1 decade from 10^8 to Lambda0."""
import runpy, io, contextlib, json
from fractions import Fraction as F
from itertools import product
import numpy as np
buf = io.StringIO()
with contextlib.redirect_stdout(buf):
    g = runpy.run_path("<local-path>")
bset, add, sc, TH, fl, COEF = (g[k] for k in ("bset", "add", "sc", "TH", "fl", "COEF"))
MZ = float(g["MZ"]); meas = np.array([float(x) for x in g["MEAS"]]); log10L0 = float(g["mp"].log10(g["LAM0"]))

def columns(N, sLQ, s5, s106):
    cf = {"V": F(-11, 3), "F": F(N, 3), "S": F(N, 6)}
    def b(name, s): return sc(cf[s], g["T"][name])
    gauge = sc(F(-11, 3), g["T"]["SM_carriers"])
    copy1 = sc(F(1, 3) * F(1, 4), g["T"]["spinor128"])          # one chiral 16: (2/3) x 2 = 4/3
    bSM = add(gauge, sc(3, copy1), sc(F(1, 6), TH))                # 3 light copies, one light Higgs
    b4 = sc(N, copy1)
    bmir = sc(3 * (N - 1), copy1)
    bLQ5 = add(b("LQ", sLQ), b("slab5", s5))
    if s106 == "S":
        bD = add(b("ten_six_doublets", "S"), sc(-1, sc(F(1, 6), TH)))
    else:
        bD = b("ten_six_doublets", s106)
    bT = b("ten_six_triplets", s106)
    cols = [b4, bLQ5, bD, bT] + ([bmir] if N > 1 else [])
    return fl(bSM), [fl(c) for c in cols]

def window(N, sLQ, s5, s106, lgrid, G=161, P=200):
    bSM, cols = columns(N, sLQ, s5, s106)
    A = np.stack(cols, axis=1); m = A.shape[1]
    out = []
    for lL in lgrid:
        LZ = lL * np.log(10) - np.log(MZ)
        r = 2 * np.pi * meas - bSM * LZ
        Lp, *_ = np.linalg.lstsq(A, r, rcond=None)
        if np.max(np.abs(A @ Lp - r)) > 1e-6:
            continue
        rank = np.linalg.matrix_rank(A, tol=1e-9)
        nulls = np.linalg.svd(A)[2][rank:]
        a = np.linspace(-4 * LZ, 4 * LZ, G if len(nulls) > 1 else 4001)
        if len(nulls) == 1:
            L = Lp[None, :] + a[:, None] * nulls[0][None, :]
        else:
            grids = np.meshgrid(*([a] * len(nulls)))
            L = Lp[None, :] + sum(gr.ravel()[:, None] * nulls[k][None, :] for k, gr in enumerate(grids))
        L = L[np.all((L >= 0) & (L <= LZ), axis=1)]
        if not len(L):
            continue
        logm = lL - L / np.log(10)
        keep = (logm[:, 0] >= 3.0) & (logm.min(axis=1) >= 2.0)
        if m == 5:
            keep &= logm[:, 4] >= 3.0
        L, logm = L[keep], logm[keep]
        if not len(L):
            continue
        l = np.linspace(1e-9, LZ, P)
        ok = np.ones(len(L), bool)
        for i in range(3):
            ai = bSM[i] * l[None, :] + sum(cols[k][i] * np.minimum(l[None, :], L[:, k:k + 1]) for k in range(m))
            ok &= np.all(ai > 0, axis=1)
        logm = logm[ok]
        if len(logm):
            names = ["M4", "MX", "MD", "MT", "Mmir"][:m]
            out.append({"log10_Lambda": round(float(lL), 2), "n": int(len(logm)),
                        **{nm: [round(float(logm[:, k].min()), 2), round(float(logm[:, k].max()), 2)] for k, nm in enumerate(names)}})
    return out

lgrid = np.arange(8.0, log10L0 + 1e-9, 0.1)
RES = {}
for N in (1, 2, 3, 4, 5):
    n_ok = 0
    for sLQ, s5, s106 in product("VFS", "VFS", "FS"):
        r = window(N, sLQ, s5, s106, lgrid)
        RES[f"N={N}|LQ={sLQ}|slab5={s5}|(10,6)={s106}"] = r
        if r:
            n_ok += 1
            top = r[-1]
            print(f"N={N} LQ={sLQ} slab5={s5} (10,6)={s106}: log10 Lambda {r[0]['log10_Lambda']} to {top['log10_Lambda']}; at the top: {top}")
    print(f"N={N}: {n_ok} of 18 spin variants have a solution")
json.dump(RES, open("<local-path>", "w"), indent=1)
