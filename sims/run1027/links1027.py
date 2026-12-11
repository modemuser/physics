"""Run 1027: the field's energy, momentum and stress as sums over links (see lab_notes.md).
usage: links1027.py identity | static"""
import itertools, json, math, os, sys
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "run1005"))
from bcc1005 import down, up, gauss_blob, ramp  # noqa: E402
what = sys.argv[1]; OUT = {}
STEPS = list(itertools.product((1, -1), repeat=3))


def nb_of_even(O, e):
    """value at the odd neighbour x + e of every even site"""
    for ax in range(3):
        if e[ax] == -1:
            O = np.roll(O, 1, axis=ax)
    return O


def nb_of_odd(E, e):
    """value at the even neighbour x + e of every odd site"""
    for ax in range(3):
        if e[ax] == 1:
            E = np.roll(E, -1, axis=ax)
    return E


if what == "identity":
    rng = np.random.default_rng(1); n = 8; g = 0.7
    E1, O1, E0, O0 = (rng.standard_normal((n, n, n)) for _ in range(4))
    site_E = ((E1 ** 2).sum() + (O1 ** 2).sum() + (E0 ** 2).sum() + (O0 ** 2).sum() - 2 * (E1 * up(O0)).sum() - 2 * (O1 * down(E0)).sum()) / (4 * g)
    link_E = 0.0; link_P = np.zeros(3); site_P = np.zeros(3)
    for e in STEPS:
        dE = E1 - nb_of_even(O0, e); dO = O1 - nb_of_odd(E0, e)
        q = (dE ** 2).sum() + (dO ** 2).sum()
        link_E += q / (32 * g); link_P += np.array(e) * q / (32 * g)
        site_P += -np.array(e) * ((E1 * nb_of_even(O0, e)).sum() + (O1 * nb_of_odd(E0, e)).sum()) / 8 / (2 * g)
    OUT = dict(energy_sites=float(site_E), energy_links=float(link_E), momentum_sites=site_P.tolist(), momentum_links=link_P.tolist())
    print(f"energy: from the sites {site_E:.12f}, from the links {link_E:.12f}; momentum: from the sites {np.round(site_P, 12)}, from the links {np.round(link_P, 12)}")

elif what == "static":
    N, T, TR, SG, K = 192, 180, 48, 2.0, 1.0
    E = np.ones((N,) * 3); Eo = E.copy(); O = np.ones((N,) * 3); Oo = O.copy()
    bl = gauss_blob((0.0, 0.0, 0.0), SG, K, N)
    for t in range(T):
        uO = up(O); dE = down(E); En = 2 * uO - Eo; On = 2 * dE - Oo; a = ramp(t + 1, TR)
        idx, k = bl["E"]; d1 = 2 * a * k * uO[idx]; np.subtract.at(En, idx, d1)
        idx, k = bl["O"]; d2 = 2 * a * k * dE[idx]; np.subtract.at(On, idx, d2)
        Q = float(d1.sum() + d2.sum()); Eo, E, Oo, O = E, En, O, On
    M = 2 * Q / math.pi
    UE = 2 - (E + Eo); UO = 2 - (O + Oo)                     # U = 2 - 2u, the mean of the last two steps
    ax = np.arange(N); ce = np.where(2 * ax < N, 2 * ax, 2 * ax - 2 * N).astype(float); co = np.where(2 * ax + 1 < N, 2 * ax + 1, 2 * ax + 1 - 2 * N).astype(float)
    print(f"mass {M:.5f}; r U at 16, 32, 64 sites along an axis: {16 * UE[8, 0, 0]:.4f}, {32 * UE[16, 0, 0]:.4f}, {64 * UE[32, 0, 0]:.4f}", flush=True)
    OUT["M"] = M

    def moved(F, r):
        return np.roll(F, (r[0] // 2, r[1] // 2, r[2] // 2), axis=(0, 1, 2))

    for r in ((12, 12, 0), (16, 0, 0), (10, 10, 10)):
        rr = math.sqrt(sum(c * c for c in r)); rh = np.array(r) / rr
        VE, VO = moved(UE, r), moved(UO, r)                   # the field of the second body
        # keep the sites within 110 of the midpoint (the settled part of both fields)
        mid = np.array(r) / 2
        def mask(c):
            X, Y, Z = np.meshgrid(c - mid[0], c - mid[1], c - mid[2], indexing="ij")
            return (X * X + Y * Y + Z * Z) < 100.0 ** 2
        mE, mO = mask(ce), mask(co)
        zero = 0.0; S = np.zeros((3, 3))
        for e in STEPS:
            pE = (UE - nb_of_even(UO, e)) * (VE - nb_of_even(VO, e)); pO = (UO - nb_of_odd(UE, e)) * (VO - nb_of_odd(VE, e))
            q = 2 * (float(pE[mE].sum()) + float(pO[mO].sum())) / (16 * math.pi)
            zero += q; S += np.outer(e, e) * q
        # the diagonal parts from neighbours two sites apart along an axis (same kind of site)
        diag = []
        for i in range(3):
            gU = [(np.roll(F, -1, axis=i) - np.roll(F, 1, axis=i)) / 4 for F in (UE, UO, VE, VO)]
            diag.append(2 * (float((gU[0] * gU[2])[mE].sum()) + float((gU[1] * gU[3])[mO].sum())) * 4 / (4 * math.pi))
        unit = M * M / rr
        OUT[str(r)] = dict(r=rr, zeroth=zero / unit, xy=S[0, 1] / unit, xz=S[0, 2] / unit, yz=S[1, 2] / unit, xx_yy=(diag[0] - diag[1]) / unit, yy_zz=(diag[1] - diag[2]) / unit,
                           expect_xy=-rh[0] * rh[1], expect_xz=-rh[0] * rh[2], expect_yz=-rh[1] * rh[2], expect_xx_yy=-(rh[0] ** 2 - rh[1] ** 2), expect_yy_zz=-(rh[1] ** 2 - rh[2] ** 2),
                           diagonal_of_second_count=[S[0, 0] / unit, S[1, 1] / unit, S[2, 2] / unit])
        o = OUT[str(r)]
        print(f"second body at {r} (distance {rr:.2f}); all in units of M1 M2 / r:\n"
              f"   zeroth count (energy shared) {o['zeroth']:+.4f} (expected +1)\n"
              f"   second count over single links: xy {o['xy']:+.4f} ({o['expect_xy']:+.4f}), xz {o['xz']:+.4f} ({o['expect_xz']:+.4f}), yz {o['yz']:+.4f} ({o['expect_yz']:+.4f}); "
              f"its xx, yy, zz: {S[0, 0] / unit:+.4f}, {S[1, 1] / unit:+.4f}, {S[2, 2] / unit:+.4f}\n"
              f"   from neighbours two sites apart: xx - yy {o['xx_yy']:+.4f} ({o['expect_xx_yy']:+.4f}), yy - zz {o['yy_zz']:+.4f} ({o['expect_yy_zz']:+.4f})", flush=True)
json.dump(OUT, open(os.path.join(HERE, f"res_{what}.json"), "w"), indent=1)
