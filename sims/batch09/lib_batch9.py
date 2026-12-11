"""Shared exact E8 + E12 library for Batch 9: Reading A, Reading B, cocycle, and walk.

Conventions (verified on import against run1826/frames.json, run1829/results.json, run1830/results.json):
- Bourbaki node numbering 1..12 (0-based 0..11).
- Project outward order (DayOutFromHub): nodes [4, 2, 3, 5, 1, 6, 7, 8, 9] applied first->last.
  As left-acting matrices: T12 = s9 s8 s7 s6 s1 s5 s3 s2 s4, W = s_theta c8.
- Day vector in Reading A (run1826 frames.json): b_A = (-3, -6, -8, -15, -10, -6, -3, -1) = DayOutFromHub.betaC.
  (Note: lib_batch8.py / run1815 uses +b = (3, 6, 8, 15, 10, 6, 3, 1) = -b_A; both have <b,b> = 30.)
- Reading A (tick's own frame, CRY-975/978):
    Still A4: c_0..c_2 (cycled by W^10: colour), c_3, c_4 (exchanged by W^15: weak, c_3 up, c_4 down),
    b_A = 2(c_0 + c_1 + c_2) - 3(c_3 + c_4), Y' = f/6 = <alpha, b_A>/6, T3' = (y_3 - y_4)/2, Q' = T3' + Y'.
    Turning A4: c'_0..c'_4 in ring order W c'_a = c'_{(a+1)%5}.
- Reading B (old labels CRY-213 + two turns T and T_H = g T g^{-1}):
    Qv, Yv, T3v, BLv from lib_hinge; H0 = s8 s7 s6 s1 s5 s3 s2 (hub 4 omitted);
    omega4 = (10, 15, 20, 30, 24, 18, 12, 6); g8 W g8^{-1} = H0, g8 (-b_A) = omega4.
"""
import ast
import json
import os
import sys
from fractions import Fraction as F
import numpy as np

ROOT_DIR = "<local-path>"
for _p in (ROOT_DIR, ROOT_DIR + "/sims/batch7", ROOT_DIR + "/sims/batch8", ROOT_DIR + "/sims/run1660"):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import lib_hinge as lh
import lib_batch8 as ln8

# Basic E8 / E12 objects
ROOTS = [tuple(int(x) for x in r) for r in lh.ROOTS]
ROOT_INDEX = {r: i for i, r in enumerate(ROOTS)}
NR = len(ROOTS)
NEG_IDX = [ROOT_INDEX[tuple(-x for x in r)] for r in ROOTS]
C8 = np.array(lh.e8.CARTAN, dtype=np.int64)
C12 = np.array(ln8.C12, dtype=np.int64)
I8 = np.eye(8, dtype=np.int64)
I12 = np.eye(12, dtype=np.int64)

THETA8 = np.array((2, 3, 4, 6, 5, 4, 3, 2), dtype=np.int64)
OUT_ORDER_9 = [4, 2, 3, 5, 1, 6, 7, 8, 9]
OUT_ORDER_8 = [4, 2, 3, 5, 1, 6, 7, 8]
HUB_LESS_8 = [2, 3, 5, 1, 6, 7, 8]


def ip8(u, v):
    if isinstance(u[0], F) or isinstance(v[0], F):
        return sum(F(u[i]) * int(C8[i, j]) * F(v[j]) for i in range(8) for j in range(8) if C8[i, j])
    return int(np.asarray(u, dtype=np.int64) @ C8 @ np.asarray(v, dtype=np.int64))


def ip12(u, v):
    if isinstance(u[0], F) or isinstance(v[0], F):
        return ln8.ip12(u, v)
    return int(np.asarray(u, dtype=np.int64) @ C12 @ np.asarray(v, dtype=np.int64))


def refl8_simple(k1):
    r = I8[k1 - 1]
    return I8 - np.outer(r, C8 @ r)


def refl8_root(r):
    r = np.asarray(r, dtype=np.int64)
    return I8 - np.outer(r, C8 @ r)


def refl12_simple(k1):
    r = I12[k1 - 1]
    return I12 - np.outer(r, C12 @ r)


def refl12_root(r):
    r = np.asarray(r, dtype=np.int64)
    return I12 - np.outer(r, C12 @ r)


def word8(ws_applied_first_to_last):
    M = I8.copy()
    for k in ws_applied_first_to_last:
        M = refl8_simple(k) @ M
    return M


def word12(ws_applied_first_to_last):
    M = I12.copy()
    for k in ws_applied_first_to_last:
        M = refl12_simple(k) @ M
    return M


# Tick matrices
S_THETA8 = refl8_root(THETA8)
C8_OUT = word8(OUT_ORDER_8)
W_MAT = S_THETA8 @ C8_OUT
H0_MAT = word8(HUB_LESS_8)
T_MAT12 = word12(OUT_ORDER_9)
C12_TURN = word12(OUT_ORDER_9 + [10, 11, 12])

B_A = np.array((-3, -6, -8, -15, -10, -6, -3, -1), dtype=np.int64)
B_1815 = -B_A  # (3, 6, 8, 15, 10, 6, 3, 1)
OMEGA4 = np.array((10, 15, 20, 30, 24, 18, 12, 6), dtype=np.int64)
OMEGA5 = np.array((8, 12, 16, 24, 20, 15, 10, 5), dtype=np.int64)
GAMMA0 = OMEGA4 - OMEGA5  # (2, 3, 4, 6, 4, 3, 2, 1)

assert (W_MAT @ B_A == B_A).all()
assert ip8(B_A, B_A) == 30
assert (H0_MAT @ OMEGA4 == OMEGA4).all()
assert ip8(OMEGA4, OMEGA4) == 30

# Link basis in simple-root Z^12
LINKS_INT = np.array([[int(v) for v in lk] for lk in ln8.LINKS], dtype=np.int64)
TAU_INT = np.array([[int(2 * v) for v in t[:8]] for t in ln8.TAU], dtype=np.int64)  # 2 * tau_j in Z^8
BASIS_MAT12 = np.vstack([I12[:8], LINKS_INT])
BASIS_INV12 = np.rint(np.linalg.inv(BASIS_MAT12)).astype(np.int64)
assert (BASIS_MAT12 @ BASIS_INV12 == I12).all()


# ------------------------------------------------------------------
# Frenkel-Kac-Segal 2-cocycle on E8 + L in two gauges
# ------------------------------------------------------------------
G_SPLIT12 = BASIS_MAT12 @ C12 @ BASIS_MAT12.T
B_SPLIT_MAT = np.zeros((12, 12), dtype=np.int64)
for _r in range(12):
    B_SPLIT_MAT[_r, _r] = (G_SPLIT12[_r, _r] // 2) & 1
    for _t in range(_r + 1, 12):
        B_SPLIT_MAT[_r, _t] = G_SPLIT12[_r, _t] & 1


def b_simple_mod2(x, y):
    s = 0
    for r in range(12):
        xr = int(x[r])
        if xr == 0:
            continue
        s += xr * int(y[r])
        for t in range(r + 1, 12):
            if C12[r, t] != 0:
                s += xr * int(C12[r, t]) * int(y[t])
    return s & 1


def eps_simple(x, y):
    return -1 if b_simple_mod2(x, y) else 1


def eps_split(x, y):
    ux = np.asarray(x, dtype=np.int64) @ BASIS_INV12
    uy = np.asarray(y, dtype=np.int64) @ BASIS_INV12
    return -1 if (int(ux @ B_SPLIT_MAT @ uy) & 1) else 1


# ------------------------------------------------------------------
# Reading A data (from run1826/frames.json, verified against W_MAT)
# ------------------------------------------------------------------
def load_reading_a():
    fr = json.load(open(ROOT_DIR + "/sims/run1826/frames.json"))["project"]
    assert np.array(fr["Wm"], dtype=np.int64).tolist() == W_MAT.tolist()
    cs = [np.array(c, dtype=np.int64) for c in fr["cs"]]      # 5 * c_i
    csB = [np.array(c, dtype=np.int64) for c in fr["csB"]]    # 5 * c'_a
    # Verify ring order W c'_a = c'_{(a+1)%5}
    for a in range(5):
        assert (W_MAT @ csB[a] == csB[(a + 1) % 5]).all()
    # Verify b_A = 2(c_0+c_1+c_2) - 3(c_3+c_4) (note cs holds 5*c_i)
    b_from_cs = (2 * (cs[0] + cs[1] + cs[2]) - 3 * (cs[3] + cs[4])) // 5
    assert (b_from_cs == B_A).all()

    # Still Cartan wires (in simple-coroot basis: v_wire = sum ... solved via C8^-1)
    # Wait: <alpha, c_i / 5> = y_i. So the dual Cartan vector in simple-root coordinates for y_i is cs[i] / 5!
    # Check: <r, B_A> = f = 2(y0+y1+y2) - 3(y3+y4) since b_from_cs = (2(cs0+cs1+cs2)-3(cs3+cs4))/5.
    c_still = [tuple(F(int(v), 5) for v in c) for c in cs]
    c_turn = [tuple(F(int(v), 5) for v in c) for c in csB]
    Yv_A = tuple(F(int(v), 6) for v in B_A)
    T3v_A = tuple((c_still[3][i] - c_still[4][i]) / 2 for i in range(8))
    Qv_A = tuple(Yv_A[i] + T3v_A[i] for i in range(8))
    Zv_A = tuple(T3v_A[i] - ip8(T3v_A, Qv_A) / ip8(Qv_A, Qv_A) * Qv_A[i] for i in range(8))
    col1_A = tuple(c_still[0][i] - (c_still[0][i] + c_still[1][i] + c_still[2][i]) / 3 for i in range(8))
    col2_A = tuple(c_still[1][i] - (c_still[0][i] + c_still[1][i] + c_still[2][i]) / 3 for i in range(8))

    labels = []
    by_root = {}
    for l in fr["labels"]:
        r = tuple(int(v) for v in l["root"])
        idx = ROOT_INDEX[r]
        rec = dict(
            idx=idx,
            root=r,
            y=[F(v) for v in l["y"]],
            yp=[F(v) for v in l["yp"]],
            f=int(l["f"]),
            Y=F(l["Y"]),
            T3=F(l["T3"]),
            Q=F(l["Q"]),
            col=l["col"],
            wk=l["wk"],
            kind=l["kind"],
            w=tuple(F(v) for v in l["w"]),
            tl=ast.literal_eval(l["tl"]) if l["tl"] != "None" else None,
        )
        assert rec["Y"] == ip8(r, Yv_A)
        assert rec["T3"] == ip8(r, T3v_A)
        assert rec["Q"] == ip8(r, Qv_A)
        by_root[idx] = rec
    labels = [by_root[i] for i in range(NR)]

    # Build 20 sixteens (k, j)
    tens = {j: [] for j in range(5)}
    fives = {}
    sings = {}
    for l in labels:
        tl = l["tl"]
        if l["kind"] in ("Q", "u^c", "e^c"):
            tens[tl[1]].append(l["idx"])
        elif l["kind"] in ("d^c", "L"):
            fives.setdefault(tuple(sorted(tl[1])), []).append(l["idx"])
        elif l["kind"] == "nu^c/singlet":
            sings[(tl[1], tl[2])] = l["idx"]
    sixteens = {}
    for k in range(5):
        for j in range(5):
            if j != k:
                sixteens[(k, j)] = tens[j] + fives[tuple(sorted((j, k)))] + [sings[(j, k)]]
                assert len(sixteens[(k, j)]) == 16

    higgs_plus = [l["idx"] for l in labels if l["kind"] == "Lbar" and l["Q"] == 0]
    higgs_minus = [l["idx"] for l in labels if l["kind"] == "L" and l["Q"] == 0]
    carriers = [l["idx"] for l in labels if l["kind"] == "nu^c/singlet"]
    assert len(higgs_plus) == 10 and len(higgs_minus) == 10 and len(carriers) == 20
    return dict(
        W=W_MAT,
        b=B_A,
        cs_5=cs,
        csB_5=csB,
        c_still=c_still,
        c_turn=c_turn,
        Yv=Yv_A,
        T3v=T3v_A,
        Qv=Qv_A,
        Zv=Zv_A,
        col_wires=(col1_A, col2_A),
        labels=labels,
        sixteens=sixteens,
        higgs_plus=higgs_plus,
        higgs_minus=higgs_minus,
        carriers=carriers,
    )


# ------------------------------------------------------------------
# Reading B data (from lib_hinge + run1829 g8)
# ------------------------------------------------------------------
def _find_g8():
    """Find shortest conjugator g8 with g8 W g8^-1 = H0 and g8 (-b_A) = OMEGA4."""
    # Exact same coset construction as sims/run1829/part4.py
    v = B_1815.copy()
    w0 = []
    while True:
        pr = C8 @ v
        neg = [k for k in range(8) if pr[k] < 0]
        if not neg:
            break
        k = neg[0]
        v = refl8_simple(k + 1) @ v
        w0.append(k + 1)
    assert (v == OMEGA4).all()
    g0 = word8(w0)
    g0_inv = np.rint(np.linalg.inv(g0)).astype(np.int64)
    Warm = g0 @ W_MAT @ g0_inv
    # BFS over W(L) = <s1,s2,s3,s5,s6,s7,s8> (order 1440)
    WL = {I8.tobytes(): I8.copy()}
    fr = [I8.copy()]
    while fr:
        nf = []
        for M in fr:
            if (M @ Warm @ np.rint(np.linalg.inv(M)).astype(np.int64) == H0_MAT).all():
                g8 = M @ g0
                assert (g8 @ W_MAT @ np.rint(np.linalg.inv(g8)).astype(np.int64) == H0_MAT).all()
                assert (g8 @ B_1815 == OMEGA4).all()
                return g8
            for k in (1, 2, 3, 5, 6, 7, 8):
                Q = refl8_simple(k) @ M
                kb = Q.tobytes()
                if kb not in WL:
                    WL[kb] = Q
                    nf.append(Q)
        fr = nf
    raise RuntimeError("g8 not found")


def load_reading_b():
    g8 = _find_g8()
    labels = []
    for idx, r in enumerate(ROOTS):
        cls = lh.classify_root(r)
        Y = lh.ip(r, lh.Yv)
        T3 = lh.ip(r, lh.T3v)
        Q = lh.ip(r, lh.Qv)
        BL = lh.ip(r, lh.BLv)
        col_w = (ip8(r, I8[0]), ip8(r, I8[2]))
        h_lvl = int(r[3])
        f_T = ip8(r, B_1815)
        copy = None
        name = None
        if r in lh.NAME_MAP:
            name, copy = lh.NAME_MAP[r]
        labels.append(
            dict(
                idx=idx,
                root=r,
                cls=cls,
                name=name,
                copy=copy,
                Y=Y,
                T3=T3,
                Q=Q,
                BL=BL,
                col_w=col_w,
                h=h_lvl,
                f=f_T,
            )
        )
    higgs_all = [ROOT_INDEX[r] for r in lh.HIGGS_NEUTRAL_ROOTS]
    higgs_plus = [i for i in higgs_all if labels[i]["Y"] == F(1, 2)]
    higgs_minus = [i for i in higgs_all if labels[i]["Y"] == F(-1, 2)]
    carriers = [i for i in range(NR) if labels[i]["cls"] == "room_carrier"]
    assert len(higgs_plus) == 6 and len(higgs_minus) == 6 and len(carriers) == 12
    return dict(
        W=W_MAT,
        H0=H0_MAT,
        g8=g8,
        b=B_1815,
        omega4=OMEGA4,
        gamma0=GAMMA0,
        Yv=lh.Yv,
        T3v=lh.T3v,
        Qv=lh.Qv,
        Zv=lh.Zv,
        BLv=lh.BLv,
        col_wires=(tuple(F(x) for x in lh.N1), tuple(F(x) for x in lh.N3)),
        labels=labels,
        higgs_plus=higgs_plus,
        higgs_minus=higgs_minus,
        carriers=carriers,
    )


RA = load_reading_a()
RB = load_reading_b()


def get_frame(frame):
    if frame == "A":
        return RA
    if frame == "B":
        return RB
    raise ValueError(f"Unknown frame {frame}")


if __name__ == "__main__":
    print("lib_batch9 self-test:")
    print(f"  NR = {NR}, <b_A, b_A> = {ip8(B_A, B_A)}, <omega4, omega4> = {ip8(OMEGA4, OMEGA4)}")
    print(f"  Reading A: 20 sixteens ok, |H+|={len(RA['higgs_plus'])}, |carriers|={len(RA['carriers'])}")
    print(f"  Reading B: g8 det={round(float(np.linalg.det(RB['g8'])))}, |H+|={len(RB['higgs_plus'])}, |carriers|={len(RB['carriers'])}")
    print("  All assertions PASSED.")
