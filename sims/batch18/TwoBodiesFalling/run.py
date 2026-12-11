"""B9 TwoBodiesFalling: two equal bodies falling under CRY-1205 walk Hamiltonian in mutual field."""
import sys
sys.dont_write_bytecode = True

import json
import math
from math import pi, cos, sin, acos
import numpy as np

OUT = {}

def u_ball(r, M, R):
    """Uniform-ball excess u(r) for radius R (R=0 -> point mass)."""
    if R <= 0.0:
        return M / (2.0 * r)
    if r >= R:
        return M / (2.0 * r)
    return (M / (4.0 * R)) * (3.0 - (r / R)**2)

def du_dr_ball(r, M, R):
    if R <= 0.0:
        return -M / (2.0 * r**2)
    if r >= R:
        return -M / (2.0 * r**2)
    return -(M * r) / (2.0 * R**3)

def derivs_two_bodies(z1, p1, z2, p2, M1, M2, R1, R2, m1, m2):
    """Symmetric Hamilton equations for H_i = N_other(d) * w_i(p_i / psi_other(d)^2), d = |z1 - z2|."""
    d = abs(z1 - z2)
    sgn = 1.0 if z1 >= z2 else -1.0  # dz1/dd = +sgn, dz2/dd = -sgn

    def step_one(M_other, R_other, p_self, m_self, dir_sign):
        u_o = min(0.99999999, u_ball(d, M_other, R_other))
        du_dd = du_dr_ball(d, M_other, R_other)
        N_o = (1.0 - u_o) / (1.0 + u_o)
        psi_o = 1.0 + u_o
        dN_dd = -2.0 * du_dd / (psi_o**2)
        q = p_self / (psi_o**2)
        cw = max(-0.999999999999, min(0.999999999999, cos(m_self) * cos(q)))
        w = acos(cw)
        sw = sin(w)
        v_loc = (cos(m_self) * sin(q) / sw) if sw > 1e-13 else 0.0
        dz_dt = (N_o / (psi_o**2)) * v_loc
        # dp_self/dt = -dH/dz_self = dir_sign * (-dN/dd * w + 2*p_self*du_dd/psi_o * dz_dt_signed? Wait:)
        # Let's differentiate H(z1, p1) = N(d) * w(p1 / psi(d)^2) wrt z1:
        # dH/dz1 = dN/dz1 * w + N * (dw/dq) * (-2 p1 / psi^3 * dpsi/dz1)
        # where dN/dz1 = dir_sign * dN_dd, dpsi/dz1 = dir_sign * du_dd, and (N/psi^2)*dw/dq = dz_dt (signed)!
        # Careful: here v_loc carries sign of p_self (since sin(q) has sign of p_self)!
        dH_dz = dir_sign * (dN_dd * w - 2.0 * p_self * (du_dd / psi_o) * (N_o / (psi_o**2)) * v_loc)
        return dz_dt, -dH_dz

    dz1, dp1 = step_one(M2, R2, p1, m1, sgn)
    dz2, dp2 = step_one(M1, R1, p2, m2, -sgn)
    return dz1, dp1, dz2, dp2

def rk4_step(state, dt, M1, M2, R1, R2, m1, m2):
    k1 = derivs_two_bodies(*state, M1, M2, R1, R2, m1, m2)
    s2 = tuple(state[i] + 0.5 * dt * k1[i] for i in range(4))
    k2 = derivs_two_bodies(*s2, M1, M2, R1, R2, m1, m2)
    s3 = tuple(state[i] + 0.5 * dt * k2[i] for i in range(4))
    k3 = derivs_two_bodies(*s3, M1, M2, R1, R2, m1, m2)
    s4 = tuple(state[i] + dt * k3[i] for i in range(4))
    k4 = derivs_two_bodies(*s4, M1, M2, R1, R2, m1, m2)
    return tuple(state[i] + (dt / 6.0) * (k1[i] + 2*k2[i] + 2*k3[i] + k4[i]) for i in range(4))

# 1. EMRI check (M1 = 1e-5, M2 = 1.0, R1=R2=0, m1=0.3) against CRY-1205 v^2 = 1 - sin^2(m)/sin^2(m N0/N)
print("=== 1. EMRI check (M1 = 1e-5 << M2 = 1.0) vs CRY-1205 exact fall law ===")
state = (10.0, 0.0, 0.0, 0.0)
dt = 0.02
N0 = (1.0 - 1.0/20.0) / (1.0 + 1.0/20.0)
max_v2_err = 0.0
for step in range(1, 2500):
    state = rk4_step(state, dt, 1e-5, 1.0, 0.0, 0.0, 0.3, 0.3)
    d = abs(state[0] - state[2])
    if d < 0.7:
        break
    if step % 200 == 0:
        dz1, _, _, _ = derivs_two_bodies(*state, 1e-5, 1.0, 0.0, 0.0, 0.3, 0.3)
        u_o = u_ball(d, 1.0, 0.0)
        N_o = (1.0 - u_o) / (1.0 + u_o)
        psi_o = 1.0 + u_o
        v_loc = abs(dz1) * (psi_o**2) / N_o
        v2_cry1205 = 1.0 - (sin(0.3)**2) / (sin(0.3 * N0 / N_o)**2)
        err = abs(v_loc**2 - v2_cry1205)
        max_v2_err = max(max_v2_err, err)
print(f"  Max |v_loc^2 - v_CRY1205^2| = {max_v2_err:.3e}")
OUT["emri_max_v2_err"] = max_v2_err

# 2. Equal bodies (M1 = M2 = 1.0) falling from rest at d0 = 10.0
#    Compute exact d_crit where linear sum reaches 1:
#    - Point mass: d_crit = 2.0 * M = 2.0 (at midpoint d/2: u_sum = 2 * M / (2*(d/2)) = 2M/d = 1)
#    - Uniform star M/R = 0.98 (R = 1/0.98 = 1.0204): d_crit = 2*R = 2.0408 (at contact, CRY-1232)
#    - Uniform star M/R = 0.80 (R = 1.25): midpoint u_sum(0) = 2 * (M/4R)*(3 - (d/2R)^2) = 1 => 3 - (d/2R)^2 = 2/(M/R) = 2.5 => d_crit = sqrt(2)*R = 1.76777
def find_d_crit_uniform(mr):
    if mr >= 0.978:
        return 2.0 / mr  # roughly 2*R (for M=1)
    # midpoint u_sum = 2 * (mr/4)*(3 - (d/(2R))^2) = 1 -> (d/(2R))^2 = 3 - 2/mr
    R = 1.0 / mr
    return 2.0 * R * math.sqrt(max(0.0, 3.0 - 2.0 / mr))

print("\n=== 2. Two equal bodies (M=1.0, d0=10.0) falling to d_crit & turn-back check ===")
cases_fall = []
for label, mr, m_ang in [
    ("Point (R=0), m=0.05", None, 0.05),
    ("Point (R=0), m=0.60", None, 0.60),
    ("Point (R=0), m=1.25", None, 1.25),
    ("Point (R=0), m=1.48 (bounce!)", None, 1.48),
    ("Star M/R=0.98, m=0.05", 0.98, 0.05),
    ("Star M/R=0.80, m=0.05", 0.80, 0.05),
    ("Star M/R=0.80, m=0.90", 0.80, 0.90),
    ("Star M/R=0.80, m=1.45 (bounce!)", 0.80, 1.45),
]:
    R_val = 0.0 if mr is None else 1.0 / mr
    d_crit = 2.0 if mr is None else find_d_crit_uniform(mr)
    state = (5.0, 0.0, -5.0, 0.0)  # d0 = 10.0
    dt = 0.02
    t_cur = 0.0
    t_crit = None
    d_min = 10.0
    t_turn = None
    bounced_before_crit = False
    for step in range(1, 20000):
        state = rk4_step(state, dt, 1.0, 1.0, R_val, R_val, m_ang, m_ang)
        t_cur += dt
        d = abs(state[0] - state[2])
        if d < d_min:
            d_min = d
        if t_crit is None and d <= d_crit:
            t_crit = t_cur
            break
        # Check if velocities reversed (turn-back bounce!) before reaching d_crit
        dz1, _, _, _ = derivs_two_bodies(*state, 1.0, 1.0, R_val, R_val, m_ang, m_ang)
        if step > 50 and dz1 > 0.0:  # Bloch reflection: body 1 (z1 > 0) reversed outward!
            bounced_before_crit = True
            t_turn = t_cur
            break
        if R_val == 0.0 and d < 0.505:
            break
    # Also for point mass m=0.05, test logarithmic divergence approaching d -> M/2 = 0.5
    row = {
        "case": label, "M_over_R": mr, "m": m_ang, "d_crit": d_crit,
        "t_to_d_crit": t_crit, "bounced_before_crit": bounced_before_crit,
        "d_min_reached": d_min, "t_turn": t_turn,
    }
    cases_fall.append(row)
    print(f"  {label:32s} | d_crit={d_crit:5.3f} | t_crit={str(round(t_crit,2)) if t_crit else 'NEVER':>7s} | "
          f"bounced={str(bounced_before_crit):5s} | d_min={d_min:5.3f}")

# Point-body logarithmic tail as d -> M/2 = 0.5 (m=0.05)
print("\n=== 3. Point-body logarithmic approach d -> M/2 = 0.5 (M=1, m=0.05, d0=10) ===")
state = (5.0, 0.0, -5.0, 0.0)
dt = 0.02
t_cur = 0.0
log_checks = []
targets = [1.0, 0.7, 0.55, 0.51, 0.502]
ti = 0
for step in range(1, 200000):
    state = rk4_step(state, dt, 1.0, 1.0, 0.0, 0.0, 0.05, 0.05)
    t_cur += dt
    d = abs(state[0] - state[2])
    if ti < len(targets) and d <= targets[ti]:
        log_checks.append({"d": targets[ti], "gap_d_minus_M2": d - 0.5, "t": t_cur})
        print(f"  d={targets[ti]:.3f} (d - M/2 = {d - 0.5:.3e}) at t = {t_cur:.2f}")
        ti += 1
        if ti == len(targets):
            break

OUT["fall_cases"] = cases_fall
OUT["point_log_approach"] = log_checks

with open("<local-path>", "w") as f:
    json.dump(OUT, f, indent=2)
print("Saved results.json successfully.")
