"""Run 1008: two free bodies moving by paper I's Hamiltonian in each other's field, with three rules for the
source strength. Quasi-static field U_a = sigma_b / r, no retardation, no label, no self-field."""
import json, math, sys
import numpy as np
from scipy.integrate import solve_ivp

M = np.array([1.0, 0.25])

def parts(x, p, rule):
    """x, p: (2, 2). Returns U, sigma, c, H, E, psi for both bodies (sources solved by iteration)."""
    r = np.linalg.norm(x[0] - x[1])
    pn = np.linalg.norm(p, axis=1)
    sig = M.copy()
    for _ in range(60):
        U = sig[::-1] / r
        psi = 1 + U / 2
        q = pn / psi ** 2
        E = np.sqrt(M ** 2 + q ** 2)
        c = (E + (2 - psi) * q ** 2 / E) / psi ** 2          # -dH/dU, the coupling
        if rule == "forced":
            new = c
        elif rule == "absorber":
            new = M * (1 - U / 2)
        elif rule == "clocked":
            new = M * (2 - psi) / psi
        if np.max(np.abs(new - sig)) < 1e-16:
            sig = new
            break
        sig = new
    U = sig[::-1] / r
    psi = 1 + U / 2
    q = pn / psi ** 2
    E = np.sqrt(M ** 2 + q ** 2)
    c = (E + (2 - psi) * q ** 2 / E) / psi ** 2
    N = (2 - psi) / psi
    return r, U, sig, c, N * E, E, psi, N

def rhs(t, y, rule):
    x = y[:4].reshape(2, 2); p = y[4:].reshape(2, 2)
    r, U, sig, c, H, E, psi, N = parts(x, p, rule)
    xdot = (N / (psi ** 4 * E))[:, None] * p
    d = x[0] - x[1]
    gradU = np.array([-sig[1] * d / r ** 3, sig[0] * d / r ** 3])      # grad of U at body 0 and at body 1
    pdot = c[:, None] * gradU
    return np.concatenate([xdot.ravel(), pdot.ravel()])

def run(rule, a=60.0, e=0.5, orbits=20):
    Mt = M.sum(); mu = M[0] * M[1] / Mt
    rap = a * (1 + e)
    vrel = math.sqrt(Mt * (1 - e) / (a * (1 + e)))
    x0 = np.array([[M[1] / Mt * rap, 0.0], [-M[0] / Mt * rap, 0.0]])
    p0 = np.array([[0.0, mu * vrel], [0.0, -mu * vrel]])
    T = 2 * math.pi * math.sqrt(a ** 3 / Mt)
    ts = np.linspace(0, orbits * T, orbits * 400 + 1)
    sol = solve_ivp(rhs, (0, ts[-1]), np.concatenate([x0.ravel(), p0.ravel()]), t_eval=ts, args=(rule,),
                    method="DOP853", rtol=1e-12, atol=1e-14)
    P = sol.y[4:6] + sol.y[6:8]                                     # total momentum, (2, nt)
    rr = np.linalg.norm(sol.y[0:2] - sol.y[2:4], axis=0)
    W = []
    net = []
    for i in range(len(ts)):
        x = sol.y[:4, i].reshape(2, 2); p = sol.y[4:, i].reshape(2, 2)
        r, U, sig, c, H, E, psi, N = parts(x, p, rule)
        W.append(H.sum() + sig[0] * sig[1] / r)
        # net force along n = (x0 - x1)/r :  sum_a pdot_a . n
        net.append((-c[0] * sig[1] + c[1] * sig[0]) / r ** 2)
    W = np.array(W); net = np.array(net)
    ptyp = mu * vrel
    # periastron of the first orbit
    i0 = int(np.argmin(rr[:400]))
    x = sol.y[:4, i0].reshape(2, 2); p = sol.y[4:, i0].reshape(2, 2)
    r, U, sig, c, H, E, psi, N = parts(x, p, rule)
    v = np.linalg.norm((N / (psi ** 4 * E))[:, None] * p, axis=1)
    pred = {"absorber": M[0] * M[1] * (1.5 * (v[0] ** 2 - v[1] ** 2) - 0.5 * (U[0] - U[1])) / r ** 2,
            "clocked": M[0] * M[1] * 1.5 * (v[0] ** 2 - v[1] ** 2) / r ** 2,
            "forced": 0.0}[rule]
    Pn = np.linalg.norm(P, axis=0)
    per = [P[:, k * 400].tolist() for k in range(orbits + 1)]
    out = dict(rule=rule, ptyp=ptyp, period=T, r_peri=float(rr[i0]), v_peri=v.tolist(), U_peri=U.tolist(),
               net_force_peri=float(net[i0]), net_force_formula=float(pred),
               maxP_over_ptyp=float(Pn.max() / ptyp), P_end_over_ptyp=float(Pn[-1] / ptyp),
               P_first_orbit_swing_over_ptyp=float(Pn[:401].max() / ptyp),
               P_per_orbit=per, W_rel_change=float((W.max() - W.min()) / abs(W[0])),
               r_min=float(rr.min()), r_max=float(rr.max()))
    return out

if __name__ == "__main__":
    res = {}
    for rule in ("forced", "absorber", "clocked"):
        o = run(rule)
        res[rule] = o
        d1 = np.array(o["P_per_orbit"][1]) - np.array(o["P_per_orbit"][0])
        print(f"{rule:9s} max|P|/p = {o['maxP_over_ptyp']:.3e}  |P| after 20 orbits / p = {o['P_end_over_ptyp']:.3e}  "
              f"swing in orbit 1 = {o['P_first_orbit_swing_over_ptyp']:.3e}  W change = {o['W_rel_change']:.2e}")
        print(f"          periastron r = {o['r_peri']:.2f}, v = {o['v_peri'][0]:.4f}, {o['v_peri'][1]:.4f}; net force "
              f"{o['net_force_peri']:.4e}, formula {o['net_force_formula']:.4e}; P after orbit 1 = ({d1[0]:.3e}, {d1[1]:.3e})")
    json.dump(res, open("res_source.json", "w"), indent=1)
