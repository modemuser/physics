import sys
sys.dont_write_bytecode = True

import json
import math
import os
import numpy as np
from scipy.linalg import logm

ROOT = "<local-path>"
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, ROOT + "/sims/run1889")
sys.path.insert(0, ROOT + "/sims/run1887")
sys.path.insert(0, ROOT + "/sims/run1884/pdg")

from walk1d import Wk, shell_w, Chain, cheb_step
from fall1d import Field, point, build_chain, v_lat2, v_ein2
from walk import UL, URlag, swapW, Mm, rebuild_Pi_T1
_, T1 = rebuild_Pi_T1(np.random.default_rng(0))
X16 = swapW(T1)

OUT = []


def say(s=""):
    print(s, flush=True)
    OUT.append(s)


def run_turnback_1d(M_mass, x0, m, sig, T, n=2560, left=1400, tick=5.0, rec=10.0, tag=""):
    F = Field(M_mass)
    y0 = F.y_of_x(x0)
    N0 = float(F.N_x(x0))
    r_max = math.pi / (2.0 * m)
    r_turn = (math.pi - m) / m
    N_max = N0 / r_max
    N_turn = N0 / r_turn
    u_turn = (1.0 - N_turn) / (1.0 + N_turn)
    x_turn = M_mass / (2.0 * u_turn) if u_turn > 0 else float("inf")
    y_turn = F.y_of_x(x_turn)

    ch = build_chain(F, m, y0, n=n, left=left, pad=60)
    psi = ch.packet(left, sig, q0=0.0, band=+1)

    # Point trajectory for comparison
    Pt = point(F, m, x0, T, dt=0.25, rec=rec)
    pt_r = Pt["N"][0] / Pt["N"]

    # Track P_beyond_turn (weight with y < y_turn), upper/lower band decomposition!
    ts = []; ymean = []; qmean = []; Emean = []; P_past = []; P_ret = []; P_band_pos = []
    nsteps = int(round(T / tick))
    per = int(round(rec / tick))
    yy = ch.ylo + np.arange(n, dtype=float)

    # Precompute band eigenvectors at each k for +w vs -w projection
    _, _, _ = ch.Wm, ch.w, None
    ev_all, V_all = np.linalg.eigh(ch.Wm)  # V[:, :, 1] = +w, V[:, :, 0] = -w

    def measure(t_cur, psi_cur):
        P = np.sum(np.abs(psi_cur) ** 2, axis=0)
        yc = float(np.sum(yy * P))
        # k-space weights & band decomposition
        pk = np.fft.fft(psi_cur, axis=1) / math.sqrt(n)
        Pk = np.sum(np.abs(pk) ** 2, axis=0)
        qc = float(np.sum(ch.k * Pk))
        pos_w = float(np.sum(np.abs(np.sum(np.conj(V_all[:, :, 1]).T * pk, axis=0)) ** 2))
        Hp = ch.H(psi_cur)
        E = float(np.real(np.sum(np.conj(psi_cur) * Hp)))
        past = float(np.sum(P[yy < y_turn - 2.0 * sig]))
        near_and_in = float(np.sum(P[yy >= y_turn]))
        ts.append(t_cur); ymean.append(yc); qmean.append(qc); Emean.append(E)
        P_past.append(past); P_ret.append(near_and_in); P_band_pos.append(pos_w)

    t = 0.0
    measure(0.0, psi)
    min_y = ymean[0]
    for i in range(nsteps):
        psi = cheb_step(ch, psi, tick)
        t += tick
        if (i + 1) % per == 0:
            measure(t, psi)
            if ymean[-1] < min_y:
                min_y = ymean[-1]

    norm_end = float(np.sum(np.abs(psi) ** 2))
    idx_min = int(np.argmin(ymean))
    t_turn_obs = ts[idx_min]
    y_min_obs = ymean[idx_min]
    v_end = (ymean[-1] - ymean[-5]) / (ts[-1] - ts[-5]) / float(F.N_y(ymean[-1]))
    # Check far observer signal: does mean y return toward y0?
    frac_recovered = (ymean[-1] - y_min_obs) / max(y0 - y_min_obs, 1e-9)
    max_past = max(P_past)
    lower_band_leak = 1.0 - min(P_band_pos)

    say(f"  [{tag}] M={M_mass:g} x0={x0:g} (y0={y0:.1f}) m={m} sig={sig} | r_turn={r_turn:.3f}, y_turn={y_turn:.1f} (dy={y0-y_turn:.1f})")
    say(f"    y_min={y_min_obs:.1f} at t_turn={t_turn_obs:.0f} (vs y_turn={y_turn:.1f}, offset={y_min_obs - y_turn:+.1f}) | y_end={ymean[-1]:.1f} (recov={frac_recovered*100:.1f}%, v_end={v_end:+.4f})")
    say(f"    norm={norm_end:.12f}, max_P(y < y_turn-2sig)={max_past:.3e}, max_lower_band_leak={lower_band_leak:.3e}, |dE|={max(abs(e - Emean[0]) for e in Emean):.2e}")

    return {
        "tag": tag, "M": M_mass, "x0": x0, "m": m, "sig": sig,
        "y0": y0, "N0": N0, "r_turn": r_turn, "u_turn": u_turn, "x_turn": x_turn, "y_turn": y_turn,
        "y_min_obs": y_min_obs, "t_turn_obs": t_turn_obs, "y_end": ymean[-1],
        "frac_recovered": frac_recovered, "v_end": v_end,
        "max_P_past_turn": max_past, "max_lower_band_leak": lower_band_leak,
        "norm_end": norm_end, "max_E_drift": max(abs(e - Emean[0]) for e in Emean),
    }


def main():
    RES = {}
    say("=== B11: TheTurnBackOfAFallingBody ===")

    # 1. Verify 3D BCC walk along (kx, 0, 0) matches 1D cos w = cos m cos q with q = kx/2 on its 8 spin-1/2 Dirac bands
    say("\n1. Verifying 3D 16-wire BCC walk along axis (k_x, 0, 0) matches 1D mass shell:")
    m_chk = 0.6
    max_shell_err = 0.0
    dirac_band_counts = []
    for q in np.linspace(0.0, math.pi, 17):
        kx = 2.0 * q
        U3d = Mm(X16, m_chk) @ np.block([[UL([kx, 0.0, 0.0]), np.zeros((8, 8))], [np.zeros((8, 8)), URlag([kx, 0.0, 0.0])]])
        cos_3d = np.real(np.linalg.eigvals(U3d))
        tgt = math.cos(m_chk) * math.cos(q)
        errs = np.abs(np.abs(cos_3d) - abs(tgt))
        # Closest 8 bands are the Dirac spin-1/2 doublet (4+ + 4-); the other 8 are longitudinal/0/pi modes
        errs_sorted = np.sort(errs)
        dirac_band_counts.append(int(np.sum(errs < 1e-10)))
        max_shell_err = max(max_shell_err, float(errs_sorted[7]))
    say(f"  Dirac-shell band count out of 16 across q in [0,pi]: min={min(dirac_band_counts)}, max={max(dirac_band_counts)}; max error on 8 Dirac bands = {max_shell_err:.2e}")
    RES["walk_3d_axis_reduction_err"] = max_shell_err
    RES["walk_3d_dirac_band_count"] = dirac_band_counts

    # 2. 1D falling packet across gentle and steep gradients, varying m and sigma:
    say("\n2. Evolving falling wave packets into and past N0/N = (pi - m)/m:")
    cases = [
        (120.0, 300.0, 1.0, 30.0, 3200.0, 2048, 1200, "gentle_M120_m1.0_sig30"),
        (120.0, 300.0, 0.8, 30.0, 4400.0, 2048, 1200, "gentle_M120_m0.8_sig30"),
        (120.0, 300.0, 1.0, 15.0, 3200.0, 2048, 1200, "narrow_M120_m1.0_sig15"),
        (60.0,  120.0, 1.0, 12.0, 1400.0, 2048, 1200, "steep_M60_m1.0_sig12"),
        (30.0,   60.0, 1.0, 8.0,  1000.0, 2048, 1200, "very_steep_M30_m1.0_sig8"),
    ]
    fall_results = []
    for M_mass, x0, m, sig, T, n, left, tag in cases:
        fall_results.append(run_turnback_1d(M_mass, x0, m, sig, T, n=n, left=left, tag=tag))
    RES["packet_runs"] = fall_results

    # 3. Direct 3D-slice (16x16 matrix) packet along x-axis (k_x, 0, 0) verification
    # Construct 16x16 Hermitian H_16(k) = i logm(U_3D(2k, 0, 0)) projected on one positive-w eigenmode vs Chain!
    say("\n3. Direct 16-wire 3D-axis packet check along (k_x, 0, 0) on N(y) gradient:")
    M_test, x0_test, m_test = 200.0, 500.0, 1.0
    n_s, left_s = 512, 340
    F_s = Field(M_test)
    # Build compressed domain just covering turn-back (y_turn at x_turn ~ 170 -> y0 ~ 1660, y_turn ~ 1180 -> dy=480? Use step=2 or M=60, x0=120!)
    F_3 = Field(60.0); x0_3 = 120.0; m_3 = 1.0; sig_3 = 12.0
    y0_3 = F_3.y_of_x(x0_3)
    ch16_grid = np.arange(512, dtype=float)
    ylo3 = y0_3 - 340.0
    yy3 = ylo3 + ch16_grid
    N3 = F_3.N_y(np.maximum(yy3, F_3.ys[0] + 1e-6))
    # Smooth periodic seam on outer 20 sites
    P_pad = 20
    tp = np.linspace(0, 1, 2 * P_pad)
    seam = N3[-1] + (N3[0] - N3[-1]) * (3 * tp**2 - 2 * tp**3)
    N3[-P_pad:] = seam[:P_pad]; N3[:P_pad] = seam[P_pad:]
    ks3 = 2.0 * np.pi * np.fft.fftfreq(512)
    # Exact Hermitian generator W_16(k) = i logm(U_3D(2k, 0, 0)) projected strictly onto Hermitian unitary branch
    # Note: for a unitary matrix U with eigenvalues e^{-i w_a} (w_a in (-pi, pi)), H = V diag(w_a) V^H is strictly Hermitian!
    # We zero any mode at |w| > pi - 1e-6 (so spurious pi-modes cannot branch-jump) and check hermiticity + norm conservation.
    W16_mats = np.zeros((512, 16, 16), dtype=complex)
    for idx_k, kk in enumerate(ks3):
        U3 = Mm(X16, m_3) @ np.block([[UL([2.0 * kk, 0.0, 0.0]), np.zeros((8, 8))], [np.zeros((8, 8)), URlag([2.0 * kk, 0.0, 0.0])]])
        # Orthogonalize degenerate eigenspaces cleanly via Hermitian skew/real split:
        Hm = (U3 + U3.conj().T) / 2.0 + 0.37 * (U3 - U3.conj().T) / (2.0j)
        _, vec = np.linalg.eigh(Hm)
        lam = np.diag(vec.conj().T @ U3 @ vec)
        ang = np.angle(lam)
        ang = np.where(np.abs(np.abs(ang) - math.pi) < 1e-5, 0.0, ang)
        W16 = vec @ np.diag(-ang) @ vec.conj().T
        W16_mats[idx_k] = 0.5 * (W16 + W16.conj().T)
    y_turn_3 = F_3.y_of_x(60.0 / (2.0 * ((1.0 - F_3.N_x(x0_3) * m_3 / (math.pi - m_3)) / (1.0 + F_3.N_x(x0_3) * m_3 / (math.pi - m_3)))))
    # Init Gaussian centered at left=340 strictly in the Dirac +m spin-1/2 state (verify Dirac eigenvalue cos m!)
    U3_0 = Mm(X16, m_3) @ np.block([[UL([0.0, 0.0, 0.0]), np.zeros((8, 8))], [np.zeros((8, 8)), URlag([0.0, 0.0, 0.0])]])
    Hm0 = (U3_0 + U3_0.conj().T) / 2.0 + 0.37 * (U3_0 - U3_0.conj().T) / (2.0j)
    _, vec0 = np.linalg.eigh(Hm0)
    lam0 = np.diag(vec0.conj().T @ U3_0 @ vec0)
    # Pick eigenvector at -m (since U = exp(-i W) -> eigenvalue of U at +m of W is exp(-i m)!! Wait: W16 = diag(-ang) so +ang = -m -> -ang = +m!)
    # Check both ang < -0.1 (where -ang = +m > 0!) vs ang > 0.1 (-ang = -m)! With exp(-i H dt), psi ~ exp(-i E t) moves toward negative y for d(+w)/dk > 0?
    # Note in walk1d: Wk has +w on V[:,:,1] (upper band, w > 0), d(+w)/dk > 0 at small k > 0 -> for k < 0 moving LEFT (-y)! Wait: Hamilton eq dp/dt = -dN/dy * w < 0 -> k moves negative -> d(+w)/dk < 0 -> v < 0 (falls inward toward y_turn!).
    # So pick mode with eigenvalue -ang == +m_3 (i.e. ang == -m_3)!
    idx_pos = [j for j, z in enumerate(lam0) if abs(np.angle(z) + m_3) < 1e-4][0]
    v_spin0 = vec0[:, idx_pos]
    env = np.exp(-(ch16_grid - 340.0) ** 2 / (4.0 * sig_3 ** 2))
    psi16 = np.outer(v_spin0, env)
    psi16 /= np.linalg.norm(psi16)
    def H16(p_arr):
        Wp = np.fft.ifft(np.einsum("kab,bk->ak", W16_mats, np.fft.fft(p_arr, axis=1)), axis=1)
        NWp = np.fft.ifft(np.einsum("kab,bk->ak", W16_mats, np.fft.fft(p_arr * N3[None, :], axis=1)), axis=1)
        return 0.5 * (N3[None, :] * Wp + NWp)
    dt3 = 0.25
    y16_hist = []
    for st in range(5200):  # T = 1300
        if st % 80 == 0:
            P_y = np.sum(np.abs(psi16) ** 2, axis=0)
            y16_hist.append((st * dt3, float(np.sum(yy3 * P_y)), float(np.sum(P_y[yy3 < y_turn_3 - 2*sig_3]))))
        k1 = -1j * H16(psi16)
        k2 = -1j * H16(psi16 + 0.5 * dt3 * k1)
        k3 = -1j * H16(psi16 + 0.5 * dt3 * k2)
        k4 = -1j * H16(psi16 + dt3 * k3)
        psi16 = psi16 + (dt3 / 6.0) * (k1 + 2 * k2 + 2 * k3 + k4)
    y16_min = min(r[1] for r in y16_hist)
    t16_min = min(y16_hist, key=lambda r: r[1])[0]
    y16_end = y16_hist[-1][1]
    say(f"  3D-axis 16-wire packet (M=60, x0=120, m=1.0, sig=12): y0={y0_3:.1f}, y_turn={y_turn_3:.1f}")
    say(f"    y_min={y16_min:.1f} at t={t16_min:.0f}, y_end={y16_end:.1f} (recovered {(y16_end-y16_min)/(y0_3-y16_min)*100:.1f}%), max_past_turn={max(r[2] for r in y16_hist):.3e}, norm_end={float(np.sum(np.abs(psi16)**2)):.10f}")
    RES["walk_16wire_turnback"] = {
        "y0": y0_3, "y_turn": y_turn_3, "y_min": y16_min, "t_min": t16_min, "y_end": y16_end,
        "max_past_turn": max(r[2] for r in y16_hist), "norm_end": float(np.sum(np.abs(psi16)**2)),
    }

    # 4. Turn-back depth u_turn for physical electron vs parametric m & dark hole u -> 1
    say("\n4. Turn-back depth u_turn = (1 - N_turn)/(1 + N_turn) for electron vs parametric m (starting at N0 = 1):")
    with open(ROOT + "/sims/run1884/pdg/S003M.json") as f:
        me_MeV = float(json.load(f)["pdg_values"][0]["value"])
    # Known Planck mass (from memory): M_Pl = 1.22089e22 MeV (sqrt(hbar c / G))
    M_Pl_MeV = 1.22089e22
    m_e_planck = me_MeV / M_Pl_MeV
    say(f"  Cached PDG m_e = {me_MeV:.11f} MeV; Planck ratio (M_Pl known from memory) m_e / M_Pl = {m_e_planck:.6e}")
    depth_rows = []
    for lbl, mv in [("m=1.0", 1.0), ("m=0.5", 0.5), ("m=0.1", 0.1), ("m=1e-3", 1e-3), ("m=1e-6", 1e-6), ("electron (m_e/M_Pl)", m_e_planck)]:
        N_turn = mv / (math.pi - mv)  # from N0/N = (pi - m)/m at N0=1
        u_turn = (1.0 - N_turn) / (1.0 + N_turn)
        one_minus_u = 2.0 * N_turn / (1.0 + N_turn)
        rho_over_rhohole = 1.0 / u_turn
        say(f"    {lbl:22s}: r_turn = {math.pi/mv - 1:.4e}, N_turn = {N_turn:.4e}, 1 - u_turn = {one_minus_u:.4e}, rho_turn/(M/2) = 1 + {rho_over_rhohole - 1:.4e}")
        depth_rows.append({"label": lbl, "m": mv, "r_turn": math.pi/mv - 1.0, "N_turn": N_turn, "one_minus_u": one_minus_u})
    RES["turnback_depths"] = depth_rows

    with open(os.path.join(HERE, "out.txt"), "w") as f:
        f.write("\n".join(OUT) + "\n")
    with open(os.path.join(HERE, "results.json"), "w") as f:
        json.dump(RES, f, indent=2)
    say("\nDone B11.")


if __name__ == "__main__":
    main()
