import os, json, math, time
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))

def field_u(x, M):
    return M / (2.0 * np.abs(x))

def field_N(x, M):
    u = field_u(x, M)
    return (1.0 - u) / (1.0 + u)

def field_psi2(x, M):
    u = field_u(x, M)
    return (1.0 + u) ** 2

def build_ruler_map(x_min, x_max, M, S=4):
    """
    Build places j = 0..Np-1 covering [x_min, x_max] with n_p(x) = Sturmian/rounded(S * psi^2(x))
    places per unit x. Returns x_of_place (Np,), N_of_place (Np,), psi2_of_place (Np,).
    """
    xs_list = []
    # For each integer/step dx = 1/S? Wait: between x and x+1 there are round(S * psi^2(x)) places.
    x_edges = np.arange(x_min, x_max, 1.0)
    cum = 0.0
    prev_int = 0
    for x in x_edges:
        xc = x + 0.5
        np_exact = S * field_psi2(xc, M)
        cum += np_exact
        cur_int = int(round(cum))
        cnt = max(1, cur_int - prev_int)
        prev_int = cur_int
        for s in range(cnt):
            xs_list.append(x + (s + 0.5) / cnt)
    x_arr = np.array(xs_list, dtype=float)
    N_arr = field_N(x_arr, M)
    psi2_arr = field_psi2(x_arr, M)
    return x_arr, N_arr, psi2_arr

def build_sturmian_delays(N_arr, scale=1):
    """
    Sturmian / Bresenham integer delay D[j] >= 1 per place with local spatial mean = scale / N[j].
    Wait: for scale=1, D[j] averages 1/N[j] ticks per place (alpha/omega clock).
    """
    invN = scale / N_arr
    cum = np.cumsum(invN)
    rounded = np.round(cum).astype(int)
    D = np.empty(len(N_arr), dtype=int)
    D[0] = max(1, int(rounded[0]))
    D[1:] = np.maximum(1, np.diff(rounded))
    return D

class UniformChain:
    """
    Strictly uniform-step 1D walk on (place j, dir in {R=0, L=1}, slot s in 0..D[j]-1).
    NO clock in the step:
    - mode='A': D[j] = 1 everywhere (ruler-only). Coin C(m) + hop every tick.
    - mode='B1': wait slots s < D[j]-1 do pure identity shift s -> s+1 (zero reflection);
                 exit slot s = D[j]-1 applies C(m) and hops to j +/- 1 (slot 0).
    - mode='B2': wait slots apply C(m) and shift s -> s+1; exit slot applies C(m) and hops.
    Note: for mode='B1' and 'B2', a place's delay queue for R (incoming from j-1) and L (incoming from j+1)
    both have length D[j]. At s = D[j]-1, we apply C(m) to (psi_R[j, D-1], psi_L[j, D-1]), then
    R-out goes to (j+1, R, 0) and L-out goes to (j-1, L, 0).
    This is an EXACT bijection of states up to the unitary 2x2 coin C(m) at each place!
    """
    def __init__(self, Np, D, m, mode="B1"):
        self.Np = Np
        self.D = D.astype(int)
        self.m = float(m)
        self.mode = mode
        self.cm = math.cos(self.m)
        self.sm = math.sin(self.m)
        # Index layout: for each place j, offsets[j]..offsets[j+1] for R, and same for L
        self.offsets = np.zeros(Np + 1, dtype=int)
        self.offsets[1:] = np.cumsum(self.D)
        self.n_half = int(self.offsets[-1])
        self.n_tot = 2 * self.n_half
        # Precompute exit indices (slot D[j]-1) and entry indices (slot 0)
        self.exit_idx = self.offsets[1:] - 1   # length Np
        self.entry_idx = self.offsets[:-1]     # length Np
        # Precompute internal shift mask (indices that are NOT exit slots)
        is_exit = np.zeros(self.n_half, dtype=bool)
        is_exit[self.exit_idx] = True
        self.internal_src = np.where(~is_exit)[0]
        self.internal_dst = self.internal_src + 1
        # Periodic hop destinations for exit slots
        self.hop_R_dst = np.roll(self.entry_idx, -1)  # place j -> j+1
        self.hop_L_dst = np.roll(self.entry_idx, +1)  # place j -> j-1

    def step(self, state):
        # state shape: (2, n_half), row 0 = R, row 1 = L
        out = np.empty_like(state)
        # 1. Internal wait slots: s -> s + 1
        if len(self.internal_src) > 0:
            if self.mode == "B2":
                r_int = state[0, self.internal_src]
                l_int = state[1, self.internal_src]
                out[0, self.internal_dst] = self.cm * r_int + 1j * self.sm * l_int
                out[1, self.internal_dst] = 1j * self.sm * r_int + self.cm * l_int
            else:
                out[0, self.internal_dst] = state[0, self.internal_src]
                out[1, self.internal_dst] = state[1, self.internal_src]
        # 2. Exit slots: apply coin C(m) and hop
        r_ex = state[0, self.exit_idx]
        l_ex = state[1, self.exit_idx]
        r_post = self.cm * r_ex + 1j * self.sm * l_ex
        l_post = 1j * self.sm * r_ex + self.cm * l_ex
        out[0, self.hop_R_dst] = r_post
        out[1, self.hop_L_dst] = l_post
        return out

    def check_unitary(self):
        # Check exact unitarity on random complex vector + column norm test for small Np
        rng = np.random.default_rng(42)
        v = rng.standard_normal((2, self.n_half)) + 1j * rng.standard_normal((2, self.n_half))
        v /= np.linalg.norm(v)
        w = self.step(v)
        err_norm = abs(np.linalg.norm(w) - 1.0)
        if self.n_tot <= 600:
            U = np.zeros((self.n_tot, self.n_tot), dtype=complex)
            for idx in range(self.n_tot):
                e = np.zeros(self.n_tot, dtype=complex)
                e[idx] = 1.0
                U[:, idx] = self.step(e.reshape(2, self.n_half)).ravel()
            err_mat = float(np.linalg.norm(U.conj().T @ U - np.eye(self.n_tot)))
        else:
            err_mat = None
        return float(err_norm), err_mat

    def make_packet(self, j0, sig_j, q0=0.0, band=+1, massless_dir=None):
        """
        Build Gaussian wavepacket centered at place j0 with width sig_j.
        For massless_dir in ('R', 'L'), put pure right/left mover distributed uniformly over delay slots at j.
        For massive packet, project onto upper/lower band eigenvector of U_e(q0, m), distributed smoothly
        across delay slots at place j with phase exp(-i w0 * slot) for frequency matching.
        """
        js = np.arange(self.Np, dtype=float)
        env = np.exp(-((js - j0) ** 2) / (4.0 * sig_j ** 2)) * np.exp(1j * q0 * js)
        state = np.zeros((2, self.n_half), dtype=complex)
        if massless_dir is not None:
            row = 0 if massless_dir == "R" else 1
            for j in range(self.Np):
                if abs(env[j]) < 1e-12:
                    continue
                d = self.D[j]
                s0 = self.offsets[j]
                # Uniform amplitude across the d slots at place j
                state[row, s0:s0 + d] = env[j] / math.sqrt(d)
        else:
            # Upper band eigenvector of U_e(q0, m)
            # U_e(k) = diag(e^{-ik}, e^{ik}) C(m)
            Ue = np.diag([np.exp(-1j * q0), np.exp(1j * q0)]) @ np.array(
                [[self.cm, 1j * self.sm], [1j * self.sm, self.cm]], dtype=complex
            )
            # U_e = exp(-i W) -> eigenvalues exp(-/+ i w)
            # Upper band (+w) has eigenvalue exp(-i w)
            evals, evecs = np.linalg.eig(Ue)
            # Pick eigenvalue with negative imaginary part if band=+1 (since e^{-iw} has sin(-w) < 0 for 0<w<pi)
            # At q0=0, evals are e^{-im}, e^{+im}
            angs = -np.angle(evals)  # +w or -w
            idx = int(np.argmax(angs) if band > 0 else np.argmin(angs))
            v0 = evecs[:, idx]
            w0 = float(angs[idx])
            # In delay line of length D[j], global eigenmode E ~ w0 / D[j0] gives phase e^{-i E s} per slot
            E0 = w0 / float(self.D[int(round(j0))])
            for j in range(self.Np):
                if abs(env[j]) < 1e-12:
                    continue
                d = self.D[j]
                s0 = self.offsets[j]
                for s in range(d):
                    ph = np.exp(-1j * E0 * s) if self.mode == "B1" else 1.0
                    state[0, s0 + s] = env[j] * v0[0] * ph / math.sqrt(d)
                    state[1, s0 + s] = env[j] * v0[1] * ph / math.sqrt(d)
        state /= np.linalg.norm(state)
        return state

    def place_probs(self, state):
        P = np.zeros(self.Np, dtype=float)
        abs2 = np.abs(state[0]) ** 2 + np.abs(state[1]) ** 2
        for j in range(self.Np):
            s0 = self.offsets[j]
            d = self.D[j]
            P[j] = float(np.sum(abs2[s0:s0 + d]))
        return P

def measure_run(x_min=80.0, x_max=560.0, M=20.0, S=4, m=0.1, x0=400.0, q0=0.0,
                sig_x=18.0, n_ticks=2400, rec=40, mode="B1", massless_dir=None, delay_scale=1):
    x_arr, N_arr, psi2_arr = build_ruler_map(x_min, x_max, M, S=S)
    Np = len(x_arr)
    j0 = int(np.argmin(np.abs(x_arr - x0)))
    sig_j = sig_x * S * field_psi2(x0, M)
    if mode == "A":
        D = np.ones(Np, dtype=int)
    else:
        D = build_sturmian_delays(N_arr, scale=delay_scale)
    ch = UniformChain(Np, D, m, mode=mode)
    err_u, _ = ch.check_unitary()
    psi = ch.make_packet(j0, sig_j, q0=q0, band=+1, massless_dir=massless_dir)

    js = np.arange(Np, dtype=float)
    ts, x_mean, j_mean, N_mean, norms = [], [], [], [], []
    for t in range(n_ticks + 1):
        if t % rec == 0:
            P = ch.place_probs(psi)
            norms.append(float(np.sum(P)))
            jm = float(np.sum(js * P))
            xm = float(np.sum(x_arr * P))
            Nm = float(np.sum(N_arr * P))
            ts.append(t)
            j_mean.append(jm)
            x_mean.append(xm)
            N_mean.append(Nm)
        if t < n_ticks:
            psi = ch.step(psi)

    ts = np.array(ts, dtype=float)
    x_mean = np.array(x_mean, dtype=float)
    j_mean = np.array(j_mean, dtype=float)
    N_mean = np.array(N_mean, dtype=float)
    return {
        "mode": mode, "m": m, "M": M, "S": S, "x0": x0, "q0": q0,
        "Np": Np, "total_dim": ch.n_tot, "unitarity_err": err_u,
        "norm_drift": float(np.max(np.abs(np.array(norms) - 1.0))),
        "ts": ts, "x_mean": x_mean, "j_mean": j_mean, "N_mean": N_mean,
        "x_arr": x_arr, "N_arr": N_arr, "psi2_arr": psi2_arr, "D": D
    }

def cry1205_v2(m, N0, N):
    r = N0 / N
    arg = m * r
    return 1.0 - (np.sin(m) ** 2) / (np.sin(arg) ** 2)

def main():
    t0 = time.time()
    out_lines = []
    results = {}

    # Unitarity check on a small inhomogeneous chain
    small_N = np.array([0.8, 0.65, 0.5, 0.4, 0.72])
    small_D = build_sturmian_delays(small_N, scale=1)
    for md in ["A", "B1", "B2"]:
        c_small = UniformChain(len(small_N), np.ones(5, int) if md == "A" else small_D, 0.2, mode=md)
        en, em = c_small.check_unitary()
        line = f"Unitarity check mode={md}: vec_err={en:.2e}, full_mat_err={em:.2e}"
        print(line); out_lines.append(line)

    # Part (b): Light (m = 0) coordinate speed dx/dt vs N/psi^2 and 1/psi^2
    print("\n=== LIGHT (m = 0) ===")
    out_lines.append("\n=== LIGHT (m = 0) ===")
    light_res = {}
    for md in ["A", "B1"]:
        # Launch right-moving massless packet at x0=200 (near M=20 -> u=0.05, N=0.9048, psi^2=1.1025)
        # Wait: also test strong field x0=60, M=20 (u=1/6, N=5/7=0.7143, psi^2=1.3611)
        sub = {}
        for x_start in [200.0, 60.0]:
            res = measure_run(x_min=30.0, x_max=400.0, M=20.0, S=8, m=0.0, x0=x_start,
                              sig_x=12.0, n_ticks=1200, rec=40, mode=md, massless_dir="R", delay_scale=1)
            ts = res["ts"]
            xm = res["x_mean"]
            jm = res["j_mean"]
            # Speed dx/dt and dj/dt from mid-window centered diff
            v_x = np.gradient(xm, ts)
            v_j = np.gradient(jm, ts)
            N_loc = field_N(xm, 20.0)
            psi2_loc = field_psi2(xm, 20.0)
            # In place units (S places per vacuum unit x), dx/dt * S should equal N/psi^2 (B1) or 1/psi^2 (A)
            target_B = N_loc / psi2_loc
            target_A = 1.0 / psi2_loc
            sl = slice(4, -4)
            ratio_to_B = float(np.mean((v_x[sl] * 8.0) / target_B[sl]))
            ratio_to_A = float(np.mean((v_x[sl] * 8.0) / target_A[sl]))
            err_B = float(np.max(np.abs((v_x[sl] * 8.0) / target_B[sl] - 1.0)))
            err_A = float(np.max(np.abs((v_x[sl] * 8.0) / target_A[sl] - 1.0)))
            line = (f"Light {md} x0={x_start:5.1f} (N0={field_N(x_start,20.0):.4f}): "
                    f"(S*dx/dt)/(N/psi^2)={ratio_to_B:.5f} (max_err={err_B:.2e}), "
                    f"(S*dx/dt)/(1/psi^2)={ratio_to_A:.5f} (max_err={err_A:.2e}), "
                    f"norm_drift={res['norm_drift']:.2e}")
            print(line); out_lines.append(line)
            sub[f"x0_{int(x_start)}"] = {
                "ratio_to_N_div_psi2": ratio_to_B, "max_err_N_div_psi2": err_B,
                "ratio_to_1_div_psi2": ratio_to_A, "max_err_1_div_psi2": err_A,
                "norm_drift": res["norm_drift"]
            }
        light_res[md] = sub
    results["light"] = light_res

    # Part (a): Massive fall from rest (q0 = 0), released at x0 = 200, M = 30 -> u0 = 0.075, N0 = 0.8605
    #Wait: test M=40, x0=200 (u0=0.10, N0=0.8182), falls inward toward smaller x!
    # Also test strong field M=40, x0=100 (u0=0.20, N0=2/3)
    print("\n=== MASSIVE FALL FROM REST (q0 = 0) ===")
    out_lines.append("\n=== MASSIVE FALL FROM REST (q0 = 0) ===")
    fall_res = {}
    for md in ["A", "B1", "B2"]:
        sub = {}
        for m_val, delay_scale in [(0.15, 1), (0.05, 1), (0.05, 4)]:
            if md == "A" and delay_scale != 1:
                continue
            if md == "B2" and delay_scale != 1:
                continue
            M_val = 40.0
            x_start = 120.0
            S_val = 8
            n_t = 2400 * delay_scale
            rec_t = 80 * delay_scale
            res = measure_run(x_min=35.0, x_max=220.0, M=M_val, S=S_val, m=m_val, x0=x_start,
                              q0=0.0, sig_x=10.0, n_ticks=n_t, rec=rec_t, mode=md,
                              massless_dir=None, delay_scale=delay_scale)
            ts = res["ts"]
            xm = res["x_mean"]
            jm = res["j_mean"]
            N_m = res["N_mean"]
            N0 = N_m[0]
            dx_tot = float(xm[-1] - xm[0])
            dj_tot = float(jm[-1] - jm[0])
            # Local speed in place units per local tick: v_loc = (dj/dt) / (N_m / delay_scale)
            vj = np.gradient(jm, ts)
            v_loc = vj / (N_m / delay_scale)
            v2_walk = v_loc ** 2
            v2_pred = cry1205_v2(m_val, N0, N_m)
            v2_ein = 1.0 - (N_m / N0) ** 2
            sl = slice(3, -3)
            max_r = float(np.max(N0 / N_m))
            v2_end_walk = float(v2_walk[-4])
            v2_end_pred = float(v2_pred[-4])
            v2_end_ein = float(v2_ein[-4])
            rel_err_pred = abs(v2_end_walk - v2_end_pred) / max(1e-12, abs(v2_end_pred))
            max_abs_diff = float(np.max(np.abs(v2_walk[sl] - v2_pred[sl])))
            line = (f"Fall {md:2s} m={m_val:.2f} scale={delay_scale}: dx={dx_tot:+.4f}, dj={dj_tot:+.2f}, "
                    f"r_end={N0/N_m[-4]:.4f}, v2_walk={v2_end_walk:.6f}, v2_CRY1205={v2_end_pred:.6f}, "
                    f"v2_Ein={v2_end_ein:.6f}, rel_err={rel_err_pred:.3e}, max|dv2|={max_abs_diff:.3e}, "
                    f"norm_drift={res['norm_drift']:.2e}")
            print(line); out_lines.append(line)
            sub[f"m{m_val}_sc{delay_scale}"] = {
                "dx": dx_tot, "dj": dj_tot, "r_max": max_r,
                "v2_walk": v2_end_walk, "v2_CRY1205": v2_end_pred, "v2_Ein": v2_end_ein,
                "rel_err_CRY1205": float(rel_err_pred), "max_abs_dv2": max_abs_diff,
                "norm_drift": res["norm_drift"]
            }
        fall_res[md] = sub
    results["fall"] = fall_res
    results["elapsed_s"] = time.time() - t0
    with open(os.path.join(HERE, "out.txt"), "w") as f:
        f.write("\n".join(out_lines) + "\n")
    with open(os.path.join(HERE, "results.json"), "w") as f:
        json.dump(results, f, indent=2)
    print(f"Done in {results['elapsed_s']:.2f}s")

if __name__ == "__main__":
    main()
