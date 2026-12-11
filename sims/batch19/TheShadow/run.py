import sys
sys.dont_write_bytecode = True

import json
import math
from pathlib import Path
import numpy as np
import sympy as sp

OUT_DIR = Path(__file__).resolve().parent


def symbolic_proof():
    M, rho = sp.symbols("M rho", positive=True)
    u = M / (2 * rho)
    psi = 1 + u
    N = (1 - u) / (1 + u)
    n_opt = sp.simplify(psi ** 2 / N)  # (1+u)^3 / (1-u)
    R_areal = sp.simplify(rho * psi ** 2)
    b_eff = sp.simplify(rho * n_opt)  # R / sqrt(1 - 2M/R)

    # Express in u in (0, 1): rho = M/(2u)
    u_s = sp.symbols("u", positive=True)
    b_u = sp.simplify((M / (2 * u_s)) * ((1 + u_s) ** 3 / (1 - u_s)))
    db_du = sp.factor(sp.diff(b_u, u_s))
    # Numerator has factor (u^2 - 4u + 1): solve u^2 - 4u + 1 = 0 in (0, 1)
    u_roots = [r for r in sp.solve(u_s ** 2 - 4 * u_s + 1, u_s) if float(r.evalf()) < 1.0]
    u_ph = sp.simplify(u_roots[0])
    R_ph = sp.simplify((M / (2 * u_ph)) * (1 + u_ph) ** 2)
    sin_theta_ph = sp.simplify((1 - u_ph) / (1 + u_ph))
    b_crit = sp.simplify(b_u.subs(u_s, u_ph))

    return {
        "n_opt_of_u": str(sp.simplify((1 + u_s) ** 3 / (1 - u_s))),
        "db_du": str(db_du),
        "u_ph": str(u_ph),
        "R_ph": str(R_ph),
        "sin_theta_ph": str(sin_theta_ph),
        "b_crit": str(b_crit),
        "b_crit_sq": str(sp.simplify(b_crit ** 2)),
    }


def n_two_rules(r: float, M: float = 1.0) -> float:
    u = M / (2.0 * r)
    return ((1.0 + u) ** 3) / (1.0 - u)


def grad_n_vec(x: float, y: float, M: float = 1.0):
    r = math.hypot(x, y)
    u = M / (2.0 * r)
    # dn/dr = (dn/du) * (-u/r) = - (1+u)^2 * (4 - 2u) / (1-u)^2 * (u/r)?
    # Check d/du [(1+u)^3 / (1-u)] = [3(1+u)^2 (1-u) + (1+u)^3] / (1-u)^2 = (1+u)^2 (4 - 2u) / (1-u)^2
    dn_du = ((1.0 + u) ** 2) * (4.0 - 2.0 * u) / ((1.0 - u) ** 2)
    dn_dr = dn_du * (-u / r)
    return dn_dr * (x / r), dn_dr * (y / r)


def trace_ray_cartesian(b: float, M: float = 1.0, x0: float = 400.0):
    """
    Integrate Fermat optical geodesics in isotropic 2-rules medium ds_opt = n(r) dl:
    d/ds (n dx/ds) = grad n, parameterized by coordinate arc length l (|dx/dl| = 1):
    Wait: with spatial arc length l, tangent v = dx/dl (|v|=1):
    d/dl (n v) = grad n  =>  dv/dl = (grad n - (v . grad n) v) / n!
    Exact angular momentum conservation r x (n v) = const = b (initially v = (-1, 0), y = b -> b*1 = b).
    """
    # Start far at x0, y0 = b with n(r0) * b_true -> set y0 so exact angular momentum r x (n v) = b!
    r0 = math.hypot(x0, b)
    n0 = n_two_rules(r0, M)
    # Initial impact parameter at infinity corresponds to p_phi = b: with v = (-1, 0) at y = b_init, L = n(r0) * y0 = b!
    y = b / n0
    x = math.sqrt(max(1.0, r0 * r0 - y * y))
    vx, vy = -1.0, 0.0
    r_stop = 0.501 * M  # just outside horizon rho = 0.5 M

    def rhs(sx, sy, svx, svy):
        r = math.hypot(sx, sy)
        n = n_two_rules(r, M)
        gnx, gny = grad_n_vec(sx, sy, M)
        dot = svx * gnx + svy * gny
        dvx = (gnx - dot * svx) / n
        dvy = (gny - dot * svy) / n
        return svx, svy, dvx, dvy

    r_min = r0
    for step in range(45000):
        r = math.hypot(x, y)
        if r < r_min:
            r_min = r
        if r <= r_stop:
            return False, r_min, None  # captured
        if step > 50 and r > x0 + 5.0:
            # Escaped! Compute deflection angle between outgoing v and (-1, 0):
            # outgoing direction angle theta_out = atan2(vy, vx); incoming was pi (vx=-1, vy=0)
            defl = math.atan2(-vy, -vx)
            return True, r_min, defl
        # Adaptive step size: smaller near strong field, larger far out
        h = min(0.5, max(0.008, 0.035 * (r - 0.5 * M)))
        k1 = rhs(x, y, vx, vy)
        k2 = rhs(x + 0.5*h*k1[0], y + 0.5*h*k1[1], vx + 0.5*h*k1[2], vy + 0.5*h*k1[3])
        k3 = rhs(x + 0.5*h*k2[0], y + 0.5*h*k2[1], vx + 0.5*h*k2[2], vy + 0.5*h*k2[3])
        k4 = rhs(x + h*k3[0], y + h*k3[1], vx + h*k3[2], vy + h*k3[3])
        x += (h / 6.0) * (k1[0] + 2*k2[0] + 2*k3[0] + k4[0])
        y += (h / 6.0) * (k1[1] + 2*k2[1] + 2*k3[1] + k4[1])
        vx += (h / 6.0) * (k1[2] + 2*k2[2] + 2*k3[2] + k4[2])
        vy += (h / 6.0) * (k1[3] + 2*k2[3] + 2*k3[3] + k4[3])
        vnorm = math.hypot(vx, vy)
        vx /= vnorm
        vy /= vnorm
    return False, r_min, None


def main():
    sym = symbolic_proof()
    b_crit_exact = math.sqrt(27.0)  # 5.196152422706632

    # Bisection on numerical ray-tracer for b_crit
    lo, hi = 5.0, 5.4
    for _ in range(30):
        mid = 0.5 * (lo + hi)
        esc, _, _ = trace_ray_cartesian(mid, M=1.0, x0=300.0)
        if esc:
            hi = mid
        else:
            lo = mid
    b_crit_num = 0.5 * (lo + hi)

    # Sample trajectories across b
    b_list = [4.0, 5.19, 5.1961, 5.1962, 5.20, 6.0, 10.0, 30.0, 100.0]
    ray_rows = []
    for b in b_list:
        esc, r_min, defl = trace_ray_cartesian(b, M=1.0, x0=300.0)
        u_min = 0.5 / r_min
        R_min = r_min * (1.0 + u_min) ** 2
        ray_rows.append({
            "b": b,
            "outcome": "escape" if esc else "capture",
            "rho_min": r_min,
            "R_areal_min": R_min,
            "deflection_rad": defl,
            "weak_4M_over_b": 4.0 / b,
        })

    lines = []
    lines.append("B8 TheShadow (Optical index n = psi^2/N -> R_ph = 3M, b_crit = sqrt(27) M)")
    lines.append("=" * 76)
    lines.append(f"SymPy proof: n(u) = {sym['n_opt_of_u']}, u_ph = {sym['u_ph']}, R_ph = {sym['R_ph']}")
    lines.append(f"  sin(theta_ph) = {sym['sin_theta_ph']}  |  b_crit = {sym['b_crit']} (b_crit^2 = {sym['b_crit_sq']})")
    lines.append(f"\nNumerical geodesic ray-tracer (2-rules Fermat metric, x0=300M):")
    lines.append(f"  Exact b_crit / M     = {b_crit_exact:.8f}")
    lines.append(f"  Bisected b_crit / M  = {b_crit_num:.8f} (rel err = {abs(b_crit_num - b_crit_exact)/b_crit_exact:.2e})")
    lines.append("\nSample impact parameters b/M:")
    lines.append("    b/M       outcome   rho_min/M   R_min/M    defl(rad)   4M/b(rad)")
    for r in ray_rows:
        d_str = f"{r['deflection_rad']:.6f}" if r["deflection_rad"] is not None else "captured "
        lines.append(
            f"  {r['b']:8.4f}   {r['outcome']:7s}   {r['rho_min']:7.4f}    {r['R_areal_min']:7.4f}   {d_str}   {r['weak_4M_over_b']:.6f}"
        )

    out_text = "\n".join(lines) + "\n"
    (OUT_DIR / "out.txt").write_text(out_text)
    (OUT_DIR / "results.json").write_text(
        json.dumps(
            {
                "symbolic": sym,
                "b_crit_exact": b_crit_exact,
                "b_crit_numeric": b_crit_num,
                "rays": ray_rows,
            },
            indent=2,
        )
    )
    print(out_text)


if __name__ == "__main__":
    main()
