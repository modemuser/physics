"""Run 1029: the local law on the lattice, and the diagonal parts of the stress from squares (see lab_notes.md).
usage: local1029.py identity | smooth | static"""
import itertools, json, math, os, sys
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "run1005"))
from bcc1005 import down, up, gauss_blob, ramp  # noqa: E402
what = sys.argv[1]; OUT = {}
STEPS = list(itertools.product((1, -1), repeat=3))


def nbE(O, e):
    """value at the odd neighbour x + e of every even site"""
    for a in range(3):
        if e[a] == -1:
            O = np.roll(O, 1, axis=a)
    return O


def nbO(E, e):
    """value at the even neighbour x + e of every odd site"""
    for a in range(3):
        if e[a] == 1:
            E = np.roll(E, -1, axis=a)
    return E


def push(E, O, g):
    """(1/16g) sum_e e (U(x+e) - avg U(x))^2 on even and on odd sites"""
    mE, mO = up(O), down(E); pE = np.zeros((3,) + E.shape); pO = np.zeros((3,) + O.shape)
    for e in STEPS:
        sE = (nbE(O, e) - mE) ** 2; sO = (nbO(E, e) - mO) ** 2
        for i in range(3):
            pE[i] += e[i] * sE / (16 * g); pO[i] += e[i] * sO / (16 * g)
    return pE, pO


def squares(E, O, V=None):
    """per site and axis i: the spread of the field among the four neighbours in front and the four behind, each
    about its own mean, summed and divided by 8: (grad U)^2 - (dU/dx_i)^2 for smooth fields. With a second field
    given, the part that needs both."""
    out = []
    for kind, F, nb in (("E", O, nbE), ("O", E, nbO)):
        G = None if V is None else (V[1] if kind == "E" else V[0])
        res = np.zeros((3,) + F.shape)
        for i in range(3):
            for sgn in (1, -1):
                face = [e for e in STEPS if e[i] == sgn]
                vals = [nb(F, e) for e in face]; m = sum(vals) / 4
                if G is None:
                    res[i] += sum((v - m) ** 2 for v in vals) / 8
                else:
                    w = [nb(G, e) for e in face]; mw = sum(w) / 4
                    res[i] += sum(2 * (v - m) * (x - mw) for v, x in zip(vals, w)) / 8
        out.append(res)
    return out


if what == "identity":
    rng = np.random.default_rng(2); n = 8; g = 0.7
    E0, O0, E1, O1 = (rng.standard_normal((n, n, n)) for _ in range(4))     # U(t-1) and U(t)
    E2 = 2 * up(O1) - E0; O2 = 2 * down(E1) - O0                             # U(t+1), empty space
    en = 0.0; mo = 0.0; pE, pO = push(E1, O1, g); tot_in = np.zeros(3)
    ein = np.zeros_like(E1); eout = np.zeros_like(E1); pin = np.zeros((3,) + E1.shape); pout = np.zeros((3,) + E1.shape)
    for e in STEPS:                                           # at the even sites, step t
        d_in = nbE(O1, e) - E0                                # the mover that came from x + e: U(t, x+e) - U(t-1, x)
        d_out = E2 - nbE(O1, e)                               # the one that goes back there: U(t+1, x) - U(t, x+e)
        ein += d_in ** 2; eout += d_out ** 2
        for i in range(3):
            pin[i] += -e[i] * d_in ** 2 / (32 * g); pout[i] += e[i] * d_out ** 2 / (32 * g)
    OUT = dict(energy=float(np.abs(eout - ein).max() / np.abs(ein).max()), momentum=float(np.abs(pout - pin - pE).max() / np.abs(pE).max()),
               push_sum=[float(pE[i].sum() + pO[i].sum()) for i in range(3)], push_size=float(np.abs(pE).mean()))
    print(f"at every even site: |energy out - energy in| / largest energy <= {OUT['energy']:.1e}; |momentum out - momentum in - push| / largest push <= {OUT['momentum']:.1e}; "
          f"sum of the pushes over all sites {np.round(OUT['push_sum'], 12)} (mean size of a push {OUT['push_size']:.3f})")

elif what == "smooth":
    n = 96; g = 1.0; w = 12.0; ax = np.arange(n)
    ce = np.where(2 * ax < n, 2 * ax, 2 * ax - 2 * n).astype(float); co = np.where(2 * ax + 1 < n, 2 * ax + 1, 2 * ax + 1 - 2 * n).astype(float)
    def bump(c):
        X, Y, Z = np.meshgrid(c - 3.0, c + 1.5, c, indexing="ij"); return np.exp(-(X * X + 2 * Y * Y + 0.5 * Z * Z) / (2 * w * w)), X, Y, Z
    (E, X, Y, Z), (O, _, _, _) = bump(ce), bump(co)
    pE, pO = push(E, O, g)
    gx, gy, gz = -X / w ** 2 * E, -2 * Y / w ** 2 * E, -0.5 * Z / w ** 2 * E
    trans = [gy ** 2 + gz ** 2, gx ** 2 + gz ** 2, gx ** 2 + gy ** 2]; res = []
    for i in range(3):
        cont = (np.roll(trans[i], -1, axis=i) - np.roll(trans[i], 1, axis=i)) / 4 / (2 * g)      # (1/2g) d/dx_i, by a difference over four sites
        big = np.abs(cont) > 0.3 * np.abs(cont).max()
        res.append(float(np.median(pE[i][big] / cont[big])))
    OUT = dict(ratio=res)
    print(f"smooth field: push over (1/2g) d/dx_i [transverse gradient squared], where it is large: x {res[0]:.4f}, y {res[1]:.4f}, z {res[2]:.4f}")

elif what == "static":
    N, T, TR, SG, K = 192, 180, 48, 2.0, 1.0
    E = np.ones((N,) * 3); Eo = E.copy(); O = np.ones((N,) * 3); Oo = O.copy()
    bl = gauss_blob((0.0, 0.0, 0.0), SG, K, N)
    for t in range(T):
        uO = up(O); dE = down(E); En = 2 * uO - Eo; On = 2 * dE - Oo; a = ramp(t + 1, TR)
        idx, k = bl["E"]; d1 = 2 * a * k * uO[idx]; np.subtract.at(En, idx, d1)
        idx, k = bl["O"]; d2 = 2 * a * k * dE[idx]; np.subtract.at(On, idx, d2)
        Q = float(d1.sum() + d2.sum()); Eo, E, Oo, O = E, En, O, On
    M = 2 * Q / math.pi; UE = 2 - (E + Eo); UO = 2 - (O + Oo)
    ax = np.arange(N); ce = np.where(2 * ax < N, 2 * ax, 2 * ax - 2 * N).astype(float); co = np.where(2 * ax + 1 < N, 2 * ax + 1, 2 * ax + 1 - 2 * N).astype(float)
    OUT["M"] = M
    for r in ((16, 0, 0), (12, 12, 0), (10, 10, 10), (24, 0, 0)):
        rr = math.sqrt(sum(c * c for c in r)); rh = np.array(r) / rr
        VE = np.roll(UE, tuple(c // 2 for c in r), axis=(0, 1, 2)); VO = np.roll(UO, tuple(c // 2 for c in r), axis=(0, 1, 2)); mid = np.array(r) / 2
        def mask(c):
            X, Y, Z = np.meshgrid(c - mid[0], c - mid[1], c - mid[2], indexing="ij"); return (X * X + Y * Y + Z * Z) < 100.0 ** 2
        AE, AO = squares(UE, UO, (VE, VO)); mE, mO = mask(ce), mask(co)
        A = [float(AE[i][mE].sum()) + float(AO[i][mO].sum()) for i in range(3)]          # sum over sites of (|grad|^2 - (d_i)^2), the part that needs both
        unit = M * M / rr; wid = 1 - 6 * SG ** 2 / rr ** 2
        xx_yy = (A[1] - A[0]) / math.pi / unit; yy_zz = (A[2] - A[1]) / math.pi / unit
        OUT[str(r)] = dict(xx_yy=xx_yy, yy_zz=yy_zz, expect_xx_yy=-(rh[0] ** 2 - rh[1] ** 2) * wid, expect_yy_zz=-(rh[1] ** 2 - rh[2] ** 2) * wid)
        print(f"second body at {r}: from squares, in units of M1 M2 / r: xx - yy {xx_yy:+.4f} (expected {-(rh[0] ** 2 - rh[1] ** 2) * wid:+.4f}), yy - zz {yy_zz:+.4f} ({-(rh[1] ** 2 - rh[2] ** 2) * wid:+.4f})", flush=True)
json.dump(OUT, open(os.path.join(HERE, f"res_{what}.json"), "w"), indent=1)
