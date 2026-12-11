#!/usr/bin/env python3
"""N1: Continuous unit spinor phase steps 1, i, -1, -i against fixed reference (Machine side)."""
import json
from pathlib import Path
import numpy as np

HERE = Path(__file__).resolve().parent


def outer(v):
    return np.outer(v, np.conj(v))


def bloch(v):
    M = outer(v)
    bx = float(2 * np.real(M[0, 1]))
    by = float(2 * np.imag(M[0, 1]))  # or -2 Im depending on Pauli convention
    bz = float(np.real(M[1, 1] - M[0, 0]))
    return np.array([bx, by, bz])


def main():
    rng = np.random.default_rng(2401)
    max_phase_err = 0.0
    max_lin_err = 0.0
    max_quad_err = 0.0
    max_tr_err = 0.0

    for _ in range(100):
        z = rng.normal(size=2) + 1j * rng.normal(size=2)
        v = z / np.linalg.norm(z)
        phi = rng.uniform(0, 2 * np.pi)
        max_phase_err = max(max_phase_err, float(np.max(np.abs(outer(np.exp(1j * phi) * v) - outer(v)))))

        rz = rng.normal(size=2) + 1j * rng.normal(size=2)
        r = rz / np.linalg.norm(rz)
        ip = np.vdot(r, v)  # conj(r) . v
        x_lin, y_lin = float(np.real(ip)), float(np.imag(ip))
        # Using (-i)^k gives (x, y, -x, -y)
        lin_steps = [float(np.real(((-1j) ** k) * np.vdot(r, v))) for k in range(4)]
        max_lin_err = max(max_lin_err, float(np.max(np.abs(np.array(lin_steps) - np.array([x_lin, y_lin, -x_lin, -y_lin])))))

        A = float(np.vdot(r, r).real + np.vdot(v, v).real)
        x = 2.0 * x_lin
        y = 2.0 * y_lin
        quad_steps = [float(np.vdot(r + ((-1j) ** k) * v, r + ((-1j) ** k) * v).real) for k in range(4)]
        max_quad_err = max(max_quad_err, float(np.max(np.abs(np.array(quad_steps) - np.array([A + x, A + y, A - x, A - y])))))

        # Compare |<r, v>|^2 = tr(outer(r) @ outer(v)) vs Bloch dot product (1 + b_r . b_v)/2
        # Check exact identity for tr(outer(r) @ outer(v)):
        # (r0 conj r0)(v0 conj v0) + (r0 conj r1)(v1 conj v0) + ... = |<r, v>|^2
        # And 1/2 (1 + b_r.z b_v.z + b_r.x b_v.x + b_r.y b_v.y) = |<r, v>|^2
        br = bloch(r)
        bv = bloch(v)
        prob_tr = float(np.real(np.trace(outer(r) @ outer(v))))
        prob_bloch = 0.5 * (1.0 + float(np.dot(br, bv)))
        max_tr_err = max(max_tr_err, abs((x_lin ** 2 + y_lin ** 2) - prob_tr), abs(prob_tr - prob_bloch))

    # Ambiguity count: fixing <r, v> leaves a circle of v_perp (or full 2 real DOFs if |v|^2 unfixed, 1 DOF for unit v if |<r,v>|<1? Wait: for unit v, |<r,v>|^2 + |<r_perp, v>|^2 = 1, so only the phase of <r_perp, v> (1 real DOF) is free!
    # Wait: verify! If v has norm 1 and <r,v> = z is fixed, |v_perp|^2 = 1 - |z|^2 is fixed, leaving 1 angle exp(i psi) in r_perp!
    # If norm is not fixed (only (A, x, y) known with ||r||^2 known), ||v||^2 = A - ||r||^2 also fixes |v_perp|^2, leaving 1 angle exp(i psi)!
    res = {
        "max_phase_err_outer": max_phase_err,
        "max_lin_err_xy_negx_negy": max_lin_err,
        "max_quad_err_A_pm_xy": max_quad_err,
        "max_table_overlap_err": max_tr_err,
        "free_DOFs_unrecovered_unit_v": 1,
        "recovered_from_Axy": ["normSq_v (= A - normSq_r)", "Re <r, v> (= x/2)", "Im <r, v> (= y/2)", "|<r, v>|^2 = (1 + b_r . b_v)/2"],
        "unrecovered_from_Axy": ["arg <r_perp, v> (1 angle on Bloch circle around b_r, plus any overall phase if only chiTable is kept)"],
    }
    with open(HERE / "results.json", "w") as f:
        json.dump(res, f, indent=2)
    with open(HERE / "out.txt", "w") as f:
        for k, v in res.items():
            f.write(f"{k}: {v}\n")
    print("N1 ok:", res)


if __name__ == "__main__":
    main()
