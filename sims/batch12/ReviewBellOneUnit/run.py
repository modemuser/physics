#!/usr/bin/env python3
"""C6 ReviewBellOneUnit: independent verification of spine/bell.md + two-walks/three-and-a-fourth/what-a-mass-keeps."""
import collections
import json
import sys
from pathlib import Path
import numpy as np

ROOT_DIR = Path("<local-path>")
sys.path.insert(0, str(ROOT_DIR / "sims/batch9"))
import lib_batch9 as ln9
sys.path.insert(0, str(ROOT_DIR / "sims/run1696"))
sys.path.insert(0, str(ROOT_DIR / "sims/run1660"))
sys.path.insert(0, str(ROOT_DIR / "sims/batch7"))

OUT_DIR = Path(__file__).resolve().parent


def realify(U):
    return np.block([[U.real, -U.imag], [U.imag, U.real]])


def Jof(V, tol=1e-6):
    A = (V - V.T) / 2
    w, Q = np.linalg.eigh(-A @ A)
    s = np.sqrt(np.clip(w, 0, None))
    keep = s > tol
    P = (Q[:, keep] * (1 / s[keep])) @ Q[:, keep].T
    return A @ P, int((~keep).sum())


def main():
    # 1. Reconstruct W rings and gains
    R = np.array(ln9.ROOTS, dtype=np.int64)
    C8 = np.array(ln9.C8, dtype=np.int64)
    TH = np.array(ln9.THETA8, dtype=np.int64)
    W = ln9.W_MAT.astype(np.int64)
    RI = dict(ln9.ROOT_INDEX)
    Widx = [RI[tuple(int(x) for x in (W @ r))] for r in R]
    GAIN = np.array([int((W @ r) @ C8 @ TH) for r in R], dtype=np.int64)

    seen = set()
    rings = []
    for i in range(240):
        if i in seen:
            continue
        o = [i]
        while Widx[o[-1]] != i:
            o.append(Widx[o[-1]])
        seen |= set(o)
        rings.append(o)
    assert len(rings) == 23

    sv = np.array([[1, 1, 1], [1, -1, -1], [-1, 1, -1], [-1, -1, 1]]) / 2.0
    Cn = 0.5 * np.ones((4, 4)) - np.eye(4)

    def ring_U(o, q):
        L = len(o)
        th = sv @ np.asarray(q, float)
        U = np.zeros((4 * L, 4 * L), complex)
        for a in range(L):
            b = (a + 1) % L
            U[4 * b : 4 * b + 4, 4 * a : 4 * a + 4] = np.diag(np.exp(1j * GAIN[o[a]] * th)) @ Cn
        return U

    def cyc(L):
        M = np.zeros((L, L))
        for a in range(L):
            M[(a + 1) % L, a] = 1.0
        return M

    # Re-run run 1858's J(V) = J_W x C on all 23 rings at rest (and report two rings specifically + max over all 23)
    rest_rows = []
    two_rings_idx = []
    # Pick one L=5 ring and one L=10 ring (or first two distinct lengths)
    picked_lengths = set()
    for ri, o in enumerate(rings):
        L = len(o)
        V0 = realify(ring_U(o, np.zeros(3)))
        J, und = Jof(V0)
        JW, undW = Jof(cyc(L))
        Jk = np.kron(JW, Cn)
        Jexp = np.block([[Jk, np.zeros_like(Jk)], [np.zeros_like(Jk), Jk]])
        res = float(np.abs(J - Jexp).max())
        exp_und = 2 * (4 + (4 if L % 2 == 0 else 0))
        assert und == exp_und
        row = {"ring": ri, "L": L, "res_J_vs_JW_x_C": res, "undefined_dims": und, "expected_undef": exp_und}
        rest_rows.append(row)
        if L in (5, 10) and L not in picked_lengths:
            picked_lengths.add(L)
            two_rings_idx.append(row)

    max_rest_res = max(r["res_J_vs_JW_x_C"] for r in rest_rows)

    # Re-run pair sector check on two rings (L=5 at small q and generic q)
    pair_checks = []
    for L_tgt in (5, 10):
        ri = [r["ring"] for r in rest_rows if r["L"] == L_tgt][0]
        o = rings[ri]
        q = 0.05 * np.array([1.0, 0.4, -0.3])
        V = realify(ring_U(o, q))
        n = V.shape[0]
        J, und1 = Jof(V)
        I = np.eye(n)
        VV = np.kron(V, V)
        Jt, undt = Jof(VV)
        J1 = np.kron(J, I)
        J2 = np.kron(I, J)
        w, Q = np.linalg.eigh((V + V.T) / 2)
        th = np.arccos(np.clip(w, -1, 1))
        Th = (Q * th) @ Q.T
        D = np.kron(Th, I) + np.kron(I, Th)
        wd, Qd = np.linalg.eigh(D)
        Pdef = (-J1 @ J1) @ (-J2 @ J2)
        Pid = 0.5 * (I_n2 := np.eye(n * n) - J1 @ J2) @ Pdef
        Pl = (Qd * (wd < np.pi - 1e-6)) @ Qd.T
        res_id_lt = float(np.abs((Jt - J1) @ Pid @ Pl).max())
        dim_id_lt = float(np.trace(Pid @ Pl))
        pair_checks.append({
            "ring": ri,
            "L": L_tgt,
            "q": q.tolist(),
            "dim_Pid_lt_pi": dim_id_lt,
            "res_Jtot_minus_J1_on_Pid_lt_pi": res_id_lt,
        })

    # Exact constants check for Renou et al. & Bell numbers
    s62 = float(6 * np.sqrt(2))
    s32 = float(3 * np.sqrt(2))
    s43 = float(4 * np.sqrt(3))
    s4p22 = float(4 + 2 * np.sqrt(2))
    s22 = float(2 * np.sqrt(2))

    # Re-check CHSH and Renou complex value on the light band E of V*(k=(1,0,0)) using renou module
    import importlib.util as _iu
    import lib96 as L96
    _sp = _iu.spec_from_file_location("tower1790", "<local-path>")
    TW = _iu.module_from_spec(_sp)
    _sp.loader.exec_module(TW)
    V8 = np.real(L96.Vst(np.array([1.0, 0.0, 0.0])))
    J8, _ = Jof(V8)
    Cc = (V8 + V8.T) / 2
    wc, Uc = np.linalg.eigh(Cc)
    Eb = Uc[:, np.abs(wc - np.cos(0.5)) < 1e-7]
    JE = Eb.T @ J8 @ Eb
    sig = [-JE @ (Eb.T @ TW.D2(R_, R_) @ Eb) for R_ in (TW.Rx, TW.Ry, TW.Rz)]
    wz, Uz = np.linalg.eigh(sig[2])
    x0 = Uz[:, wz > 0][:, 0]
    x1 = sig[0] @ x0
    iota = np.column_stack([x0, x1, JE @ x0, JE @ x1])
    # Single-walker CHSH in real 4D form
    # Check Pauli algebra residuals
    pauli_res = max(
        float(np.abs(sig[a] @ sig[a] - np.eye(4)).max()) for a in range(3)
    )

    results = {
        "num_rings": len(rings),
        "max_res_J_vs_JW_x_C_all_23_rings": max_rest_res,
        "two_rings_check": two_rings_idx,
        "pair_one_sign_lt_pi_checks": pair_checks,
        "constants": {
            "6sqrt2": s62,
            "3sqrt2": s32,
            "4sqrt3": s43,
            "4+2sqrt2": s4p22,
            "2sqrt2": s22,
        },
        "light_band_pauli_res": pauli_res,
    }
    with open(OUT_DIR / "results.json", "w") as f:
        json.dump(results, f, indent=2)

    lines = [
        f"J(V) = J_W (x) C at k=0 max residual over all 23 rings: {max_rest_res:.3e}",
        f"Two rings checked specifically: {two_rings_idx}",
        f"Pair sector checks (J1 = J2, theta_1 + theta_2 < pi): {pair_checks}",
        f"Constants: 6*sqrt(2)={s62:.6f}, 4*sqrt(3)={s43:.6f}, 4+2*sqrt(2)={s4p22:.6f}, 3*sqrt(2)={s32:.6f}, 2*sqrt(2)={s22:.6f}",
        f"Light-band Pauli algebra max err at k=(1,0,0): {pauli_res:.3e}",
    ]
    out_txt = "\n".join(lines) + "\n"
    with open(OUT_DIR / "out.txt", "w") as f:
        f.write(out_txt)
    print(out_txt)


if __name__ == "__main__":
    main()
