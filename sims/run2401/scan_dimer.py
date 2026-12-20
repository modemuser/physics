"""Run 2401: water dimer (hydrogen bond) box check, O...O distance scan, Aufbau check, and bent control."""
from __future__ import annotations

import argparse
import json
import math
import time
from pathlib import Path

import numpy as np
import scipy.sparse.linalg as spla

from physics.molecules import hydrogen as molecule
from physics.molecules import water as W

HARTREE_TO_EV = 27.211386245988
KCAL_PER_EV = 23.060547830619

# Winning |b|^2 = 19 (93.0 deg) geometry from run 2400
B1_A = (3, 3, 1)
B2_A = (-3, 3, -1)
# Exact cubic rotation of (B1_A, B2_A): both protons away from O_A, bisector (6,0,0) trans to B2_A
B1_B = (3, 1, 3)
B2_B = (3, -1, -3)

# Bent control donor: cubic rotation of (B1_A, B2_A) giving O-H...O = 126.62 deg at shift=(9,9,3)
B1_BENT = (3, 1, 3)
B2_BENT = (-3, -1, 3)

SHIFTS = [
    (7, 7, 3),    # 4.301 a, 173.79 deg
    (8, 8, 2),    # 4.777 a, 174.79 deg
    (8, 8, 4),    # 4.990 a, 170.27 deg
    (9, 9, 1),    # 5.309 a, 166.74 deg
    (9, 9, 3),    # 5.438 a, 180.00 deg (exact collinear)
    (8, 10, 4),   # 5.579 a, 169.14 deg
    (9, 9, 5),    # 5.686 a, 168.02 deg
    (10, 10, 2),  # 5.939 a, 172.51 deg
    (10, 10, 4),  # 6.111 a, 176.40 deg
    (11, 11, 3),  # 6.588 a, 176.76 deg
    (12, 12, 4),  # 7.250 a, 180.00 deg (exact collinear)
    (15, 15, 5),  # 9.063 a, 180.00 deg (asymptotic tail)
]


def _units(L: int) -> dict[str, float]:
    ref = molecule.atom_reference(L)
    ha = 2.0 * abs(ref["e_1s"])
    return {"e_1s": ref["e_1s"], "a": ref["a"], "ha": ha, "ev_per_net": HARTREE_TO_EV / ha}


def aufbau_check(shift: tuple[int, int, int], orb: np.ndarray, L: int) -> list[float]:
    """Verify the 10 occupied dimer orbitals are the 10 lowest eigenvalues of the converged Fock operator."""
    nt = molecule.net(L)
    g, w = nt.g, nt.c_ee * nt.g
    hb1 = (shift[0] + B1_B[0], shift[1] + B1_B[1], shift[2] + B1_B[2])
    hb2 = (shift[0] + B2_B[0], shift[1] + B2_B[1], shift[2] + B2_B[2])
    nuclei = ((8, (0, 0, 0)), (1, B1_A), (1, B2_A), (8, shift), (1, hb1), (1, hb2))
    v_nuc = np.zeros(len(nt.xs))
    for Z, c in nuclei:
        v_nuc += Z * nt.c_ep * g * nt.kernel(nt.xs - c[0], nt.ys - c[1], nt.zs - c[2])
    vh = w * W._conv(nt, 2.0 * np.sum(orb ** 2, axis=1))

    def fock(p: np.ndarray) -> np.ndarray:
        p = np.ravel(p)
        out = W._fourier_batch(nt, nt.eq, p[:, None])[:, 0] + (v_nuc + vh) * p
        for j in range(orb.shape[1]):
            out -= w * orb[:, j] * W._conv(nt, orb[:, j] * p)
        return out

    n = len(nt.xs)
    e_val, _ = spla.eigsh(spla.LinearOperator((n, n), matvec=fock, dtype=np.float64), k=11, which="SA", tol=1e-7)
    return [float(x) for x in np.sort(e_val)]


def run_box_check() -> dict[str, object]:
    shift = (9, 9, 3)
    rows = []
    aufbau = {}
    for L in (64, 80, 96):
        u = _units(L)
        t0 = time.time()
        res = W.dimer(shift, B1_A, B2_A, B1_B, B2_B, L=L, return_orb=(L == 80))
        dt = time.time() - t0
        bind_ev = res["binding"] * u["ev_per_net"]
        sym_err = abs(res["energy_a"] - res["energy_b"])
        row = {
            "L": L,
            "a": u["a"],
            "e_1s": u["e_1s"],
            "ha": u["ha"],
            "R_oo": res["R_oo"],
            "R_oo_a": res["R_oo"] / u["a"],
            "energy_a": res["energy_a"],
            "energy_b": res["energy_b"],
            "sym_err": sym_err,
            "energy_dimer": res["energy_dimer"],
            "binding_net": res["binding"],
            "binding_ha": res["binding"] / u["ha"],
            "binding_ev": bind_ev,
            "binding_kcal": bind_ev * KCAL_PER_EV,
            "iterations": res["iterations"],
            "iterations_a": res["iterations_a"],
            "iterations_b": res["iterations_b"],
            "time_s": dt,
        }
        rows.append(row)
        print(
            f"BOX L={L:2d}  a={u['a']:.4f}  R_OO={row['R_oo_a']:.3f} a  "
            f"|EA-EB|={sym_err:.2e}  bind={res['binding']:+.6f} net "
            f"({bind_ev:+.4f} eV, {row['binding_kcal']:+.3f} kcal/mol)  "
            f"it=({res['iterations_a']},{res['iterations_b']},{res['iterations']})  {dt:.1f}s",
            flush=True,
        )
        if L == 80:
            t1 = time.time()
            ev11 = aufbau_check(shift, res["orbitals"], L=80)
            aufbau = {"L": 80, "eigsh_k11": ev11, "occupied": res["orbital_energies"], "time_s": time.time() - t1}
            print(f"AUFBAU L=80 k=11 ({aufbau['time_s']:.1f}s): {[round(x, 6) for x in ev11]}", flush=True)
    return {"box_check": rows, "aufbau": aufbau}


def run_scan(L: int) -> dict[str, object]:
    u = _units(L)
    print(f"SCAN L={L}  e_1s={u['e_1s']:.6f}  a={u['a']:.4f}  Ha={u['ha']:.6f}  eV/net={u['ev_per_net']:.3f}", flush=True)
    scan_rows = []
    for shift in SHIFTS:
        t0 = time.time()
        res = W.dimer(shift, B1_A, B2_A, B1_B, B2_B, L=L)
        dt = time.time() - t0
        bind_ev = res["binding"] * u["ev_per_net"]
        sym_err = abs(res["energy_a"] - res["energy_b"])
        row = {
            "shift": list(shift),
            "R_oo": res["R_oo"],
            "R_oo_a": res["R_oo"] / u["a"],
            "oh_o_angle": res["oh_o_angle"],
            "energy_a": res["energy_a"],
            "energy_b": res["energy_b"],
            "sym_err": sym_err,
            "energy_dimer": res["energy_dimer"],
            "binding_net": res["binding"],
            "binding_ha": res["binding"] / u["ha"],
            "binding_ev": bind_ev,
            "binding_kcal": bind_ev * KCAL_PER_EV,
            "iterations": res["iterations"],
            "time_s": dt,
        }
        scan_rows.append(row)
        print(
            f"  shift={str(shift):12s}  R={row['R_oo_a']:5.3f} a  ang={res['oh_o_angle']:6.2f}  "
            f"bind={res['binding']:+.6f} net  {bind_ev:+.4f} eV  {row['binding_kcal']:+.3f} kcal/mol  "
            f"|EA-EB|={sym_err:.1e}  it={res['iterations']:3d}  {dt:.1f}s",
            flush=True,
        )

    best = min(scan_rows, key=lambda r: r["binding_net"])
    print(f"BEST shift={tuple(best['shift'])}  R={best['R_oo_a']:.3f} a  bind={best['binding_ev']:+.4f} eV", flush=True)

    controls = []
    ctrl_shifts = [(9, 9, 3)]
    if tuple(best["shift"]) != (9, 9, 3):
        ctrl_shifts.append(tuple(best["shift"]))
    for cshift in ctrl_shifts:
        t0 = time.time()
        res_bent = W.dimer(cshift, B1_BENT, B2_BENT, B1_B, B2_B, L=L)
        dt = time.time() - t0
        bind_ev = res_bent["binding"] * u["ev_per_net"]
        lin = next(r for r in scan_rows if tuple(r["shift"]) == cshift)
        ctrl = {
            "kind": "bent_donor",
            "shift": list(cshift),
            "b1_a": list(B1_BENT),
            "b2_a": list(B2_BENT),
            "R_oo": res_bent["R_oo"],
            "R_oo_a": res_bent["R_oo"] / u["a"],
            "oh_o_angle": res_bent["oh_o_angle"],
            "energy_a": res_bent["energy_a"],
            "energy_b": res_bent["energy_b"],
            "energy_dimer": res_bent["energy_dimer"],
            "binding_net": res_bent["binding"],
            "binding_ev": bind_ev,
            "binding_kcal": bind_ev * KCAL_PER_EV,
            "linear_binding_ev": lin["binding_ev"],
            "delta_bent_minus_linear_ev": bind_ev - lin["binding_ev"],
            "iterations": res_bent["iterations"],
            "time_s": dt,
        }
        controls.append(ctrl)
        print(
            f"CTRL bent shift={cshift}  ang={res_bent['oh_o_angle']:6.2f}  "
            f"bind={bind_ev:+.4f} eV  (vs linear {lin['binding_ev']:+.4f} eV, diff={ctrl['delta_bent_minus_linear_ev']:+.4f} eV)  {dt:.1f}s",
            flush=True,
        )
    return {"L": L, "units": u, "scan": scan_rows, "best": best, "controls": controls}


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--box-only", action="store_true")
    parser.add_argument("--scan", action="store_true")
    parser.add_argument("--L", type=int, default=80)
    args = parser.parse_args()

    out_dir = Path(__file__).resolve().parent
    res_path = out_dir / "results.json"
    data = json.loads(res_path.read_text()) if res_path.exists() else {}
    if args.box_only or not args.scan:
        data.update(run_box_check())
    if args.scan:
        data.update(run_scan(args.L))
    res_path.write_text(json.dumps(data, indent=2) + "\n")


if __name__ == "__main__":
    main()
