"""Run 1777, part B'''': the window in Lambda for the variants that survive (vectorised).
4 thresholds (M_4, M_X for LQ+slab5, M_D, M_T for the (10,6) doublets and triplets);
alpha_i^{-1}(Lambda) = 0; alpha_i^{-1}(mu) > 0 for every mu in [M_Z, Lambda];
M_4 >= 1 TeV and every mass >= 100 GeV. Measured values from memory (run.py)."""
import runpy, io, contextlib, json
import numpy as np
from itertools import product
buf = io.StringIO()
with contextlib.redirect_stdout(buf):
    g = runpy.run_path("<local-path>")
variant, bset, add, sc, COEF, TH, fl = (g[k] for k in ("variant", "bset", "add", "sc", "COEF", "TH", "fl"))
MZ = float(g["MZ"]); meas = np.array([float(x) for x in g["MEAS"]]); log10L0 = float(g["mp"].log10(g["LAM0"]))

def cols_of(count, loops, sLQ, s5, s106):
    V = variant(count, loops, sLQ, s5, s106)
    if s106 == "S":
        bD = fl(add(bset("ten_six_doublets", "S", count, loops), sc(-1, sc(COEF[count]["S"], TH))))
    else:
        bD = fl(bset("ten_six_doublets", s106, count, loops))
    bT = fl(bset("ten_six_triplets", s106, count, loops))
    return fl(V["bSM"]), [fl(V["b4"]), fl(V["bLQ5"]), bD, bT]

def window(count, loops, sLQ, s5, s106, lgrid, K=4001, P=400):
    bSM, cols = cols_of(count, loops, sLQ, s5, s106)
    A = np.stack(cols, axis=1)
    out = []
    for lL in lgrid:
        LZ = lL * np.log(10) - np.log(MZ)
        r = 2 * np.pi * meas - bSM * LZ
        Lp, *_ = np.linalg.lstsq(A, r, rcond=None)
        if np.max(np.abs(A @ Lp - r)) > 1e-6:
            continue
        rank = np.linalg.matrix_rank(A, tol=1e-9)
        Vt = np.linalg.svd(A)[2]
        nulls = Vt[rank:]
        if len(nulls) == 1:
            t = np.linspace(-4 * LZ, 4 * LZ, K)[:, None]
            L = Lp[None, :] + t * nulls[0][None, :]
        else:
            a = np.linspace(-4 * LZ, 4 * LZ, 401)
            A1, A2 = np.meshgrid(a, a)
            L = Lp[None, :] + A1.ravel()[:, None] * nulls[0][None, :] + A2.ravel()[:, None] * nulls[1][None, :]
        box = np.all((L >= 0) & (L <= LZ), axis=1)
        L = L[box]
        if len(L) == 0:
            continue
        logm = lL - L / np.log(10)
        keep = (logm[:, 0] >= 3.0) & (logm.min(axis=1) >= 2.0)
        L, logm = L[keep], logm[keep]
        if len(L) == 0:
            continue
        l = np.linspace(1e-9, LZ, P)
        okpath = np.ones(len(L), bool)
        for i in range(3):
            a_i = bSM[i] * l[None, :] + sum(cols[k][i] * np.minimum(l[None, :], L[:, k:k + 1]) for k in range(4))
            okpath &= np.all(a_i > 0, axis=1)
        logm = logm[okpath]
        if len(logm):
            out.append({"log10_Lambda": round(float(lL), 3), "n": int(len(logm)),
                        "M4": [round(float(logm[:, 0].min()), 2), round(float(logm[:, 0].max()), 2)],
                        "MX": [round(float(logm[:, 1].min()), 2), round(float(logm[:, 1].max()), 2)],
                        "MD": [round(float(logm[:, 2].min()), 2), round(float(logm[:, 2].max()), 2)],
                        "MT": [round(float(logm[:, 3].min()), 2), round(float(logm[:, 3].max()), 2)]})
    return out

lgrid = np.arange(4.0, log10L0 + 1e-9, 0.02)
RES = {}
for count in ("pair", "double"):
    for loops in ("gauge", "matter"):
        for sLQ, s5, s106 in product("VFS", "VFS", "FS"):
            tag = f"{count}|{loops}|LQ={sLQ}|slab5={s5}|(10,6)={s106}"
            w = window(count, loops, sLQ, s5, s106, lgrid)
            RES[tag] = w
            if w:
                print(tag, "Lambda window log10:", w[0]["log10_Lambda"], "to", w[-1]["log10_Lambda"], "| grid points:", len(w))
                for row in w[::max(1, len(w) // 6)]:
                    print("     ", row)
print("variants with a solution (M4>=1 TeV, masses>=100 GeV, no pole on the path):",
      sum(1 for v in RES.values() if v), "of", len(RES), "; Lambda grid", lgrid[0], "to", round(lgrid[-1], 3), "step 0.02")
json.dump({"grid_step": 0.02, "windows": RES}, open("<local-path>", "w"), indent=1)
