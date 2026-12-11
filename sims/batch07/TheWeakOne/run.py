"""C3 TheWeakOne: e_L[1] + nu_L[1] -> nu_L[1] + e_L[1] via W = n_2 in F_2 + F_3,
watching the label flip in flight, plus right-handed inert control.

Note on 1D kinematics: in the 16-wire walk V_L, spin-up L (Qm) moves +x and spin-down L (Qp) moves -x.
So for an approaching spin-singlet collision (walker 1 moving +x, walker 2 moving -x):
- Walker 1 uses (w1=0: L moving +1, w1=1: R moving -1) -> positive-energy +q0 is L-dominated (pure w1=0 at m=0).
- Walker 2 uses the spin-flipped 2-block (w2=0: L moving -1, w2=1: R moving +1) -> positive-energy -q0 is L-dominated (pure w2=0 at m=0)!
Thus BOTH e_L and nu_L sit on w=0 (active under W = n_2), while BOTH e_R and nu_R sit on w=1 (inert under W = n_2)!
"""
import json
import os
import sys
import numpy as np
import scipy.sparse as sp
import scipy.sparse.linalg as spla

sys.path.insert(0, "<local-path>")
import lib_hinge as lh
sys.path.insert(0, "<local-path>")
import fock1d

OUT_DIR = os.path.dirname(os.path.abspath(__file__))


class WeakF23FixedP:
    """Exact fixed-P=0 solver for F_2 + F_3 where leg 1 uses spin-up (+x for L) and leg 2 uses spin-down (-x for L),
    matching the two spin projections of the 16-wire 1D walk (B1: Qm/Rm and Qp/Rp)!
    """

    def __init__(self, N, m_e, m_nu, M_W, g):
        self.N = N
        self.g = g
        self.f2_ch = [("e", "nu"), ("nu", "e")]
        self.f3_ch = [("e", "e", "W+"), ("nu", "nu", "W-")]
        self.dim2 = N * 4 * 2
        self.dim3 = N * N * 8 * 2
        self.dim = self.dim2 + self.dim3
        self.off2 = 0
        self.off3 = self.dim2

        eL1 = lh.copy_member("e", 1)
        nuL1 = lh.copy_member("nu", 1)
        n_e_to_nu = float(lh.bracket_N(eL1, lh.N2))
        n_nu_to_e = float(lh.bracket_N(nuL1, lh.e8.neg(lh.N2)))

        # Build U_walk:
        # Leg 1 has d(w=0)=+1, d(w=1)=-1.
        # Leg 2 has d(w=0)=-1, d(w=1)=+1 (spin-down L/R block!).
        # Leg 3 (W boson) has d(w=0)=+1, d(w=1)=-1.
        def m2(m):
            return np.array([[np.cos(m), -1j * np.sin(m)], [-1j * np.sin(m), np.cos(m)]], dtype=complex)

        masses = {"e": m_e, "nu": m_nu, "W+": M_W, "W-": M_W}
        rows, cols, vals = [], [], []
        for c2, (s1, s2) in enumerate(self.f2_ch):
            M12 = np.kron(m2(masses[s1]), m2(masses[s2]))
            for r2 in range(N):
                for w1 in range(2):
                    d1 = 1 if w1 == 0 else -1
                    for w2 in range(2):
                        d2 = -1 if w2 == 0 else 1  # spin-flipped leg 2!
                        r2p = (r2 + d2 - d1) % N
                        col = self.idx2(c2, r2, w1, w2)
                        win = w1 * 2 + w2
                        for wout in range(4):
                            v = M12[wout, win]
                            if abs(v) > 0:
                                rows.append(self.idx2(c2, r2p, wout // 2, wout % 2))
                                cols.append(col)
                                vals.append(v)

        r2_arr = np.arange(N)
        r3_arr = np.arange(N)
        R2, R3 = np.meshgrid(r2_arr, r3_arr, indexing="ij")
        R2f = R2.reshape(-1)
        R3f = R3.reshape(-1)
        for c3, (s1, s2, s3) in enumerate(self.f3_ch):
            M123 = np.kron(np.kron(m2(masses[s1]), m2(masses[s2])), m2(masses[s3]))
            base_c3 = self.off3 + c3 * N * N * 8
            for w1 in range(2):
                d1 = 1 if w1 == 0 else -1
                for w2 in range(2):
                    d2 = -1 if w2 == 0 else 1  # spin-flipped leg 2!
                    for w3 in range(2):
                        d3 = 1 if w3 == 0 else -1
                        win = w1 * 4 + w2 * 2 + w3
                        R2p = (R2f + d2 - d1) % N
                        R3p = (R3f + d3 - d1) % N
                        col_arr = base_c3 + (R2f * N + R3f) * 8 + win
                        for wout in range(8):
                            v = M123[wout, win]
                            if abs(v) > 0:
                                row_arr = base_c3 + (R2p * N + R3p) * 8 + wout
                                rows.extend(row_arr.tolist())
                                cols.extend(col_arr.tolist())
                                vals.extend([v] * len(col_arr))

        self.U_walk = sp.csc_matrix((vals, (rows, cols)), shape=(self.dim, self.dim), dtype=complex)

        # Build Hermitian H_v acting strictly on L-chirality (w=0 only!)
        vr, vc, vv = [], [], []

        def add_pair(r, c, v):
            if abs(v) == 0:
                return
            vr.append(r); vc.append(c); vv.append(v)
            vr.append(c); vc.append(r); vv.append(np.conj(v))

        # From F2[0]=(e,nu): leg 1 (e, w1=0) -> nu(w1=0) + W-(w3=0,1) => F3[1]=(nu,nu,W-)
        #                  leg 2 (nu, w2=0) -> e(w2=0) + W+(w3=0,1) => F3[0]=(e,e,W+)
        # From F2[1]=(nu,e): leg 1 (nu, w1=0) -> e(w1=0) + W+(w3=0,1) => F3[0]=(e,e,W+)
        #                  leg 2 (e, w2=0) -> nu(w2=0) + W-(w3=0,1) => F3[1]=(nu,nu,W-)
        for r2 in range(N):
            for w2 in range(2):
                for wg in range(2):
                    # F2[0] leg 1 (w1=0) -> F3[1] at r3=0
                    add_pair(self.idx3(1, r2, 0, 0, w2, wg), self.idx2(0, r2, 0, w2), n_e_to_nu / np.sqrt(2.0))
                    # F2[1] leg 1 (w1=0) -> F3[0] at r3=0
                    add_pair(self.idx3(0, r2, 0, 0, w2, wg), self.idx2(1, r2, 0, w2), n_nu_to_e / np.sqrt(2.0))
            for w1 in range(2):
                for wg in range(2):
                    # F2[0] leg 2 (w2=0) -> F3[0] at r3=r2
                    add_pair(self.idx3(0, r2, r2, w1, 0, wg), self.idx2(0, r2, w1, 0), n_nu_to_e / np.sqrt(2.0))
                    # F2[1] leg 2 (w2=0) -> F3[1] at r3=r2
                    add_pair(self.idx3(1, r2, r2, w1, 0, wg), self.idx2(1, r2, w1, 0), n_e_to_nu / np.sqrt(2.0))

        self.H_v = sp.csc_matrix((vv, (vr, vc)), shape=(self.dim, self.dim), dtype=complex)

    def idx2(self, c2, r2, w1, w2):
        return self.off2 + ((c2 * self.N + (r2 % self.N)) * 4 + w1 * 2 + w2)

    def idx3(self, c3, r2, r3, w1, w2, w3):
        return self.off3 + (((c3 * self.N + (r2 % self.N)) * self.N + (r3 % self.N)) * 8 + (w1 * 4 + w2 * 2 + w3))

    def step(self, state):
        psi = self.U_walk @ state
        if self.g != 0.0:
            psi = spla.expm_multiply(-1j * self.g * self.H_v, psi)
        return psi


def run_weak_collision(N=40, m_e=0.0, m_nu=0.0, M_W=0.40, q0=0.6, g=0.12, handedness="L"):
    sys_w = WeakF23FixedP(N, m_e, m_nu, M_W, g)

    # Leg 1 moving right (+q0): spinor of standard U_2(+q0, m_e)
    # Leg 2 moving left (-q0): spin-flipped block has d(w=0)=-1, d(w=1)=+1, so moving LEFT (-q0) is
    # identical to standard U_2(+q0, m_nu) (w=0 is the dominant L component for moving left!).
    r0 = 10
    p1 = fock1d.make_1d_packet(N, 0.0, +q0, 3.0, m_e, energy_sign=+1)
    # For leg 2 moving left at -q0 in spin-flipped block: U_2^flip(-q0) == U_2(+q0)!
    # Build p2(x) with spatial envelope centered at r0 and momentum -q0, spinor from dirac_spinor_1d(+q0, m_nu)!
    p2_raw = fock1d.make_1d_packet(N, 0.0, +q0, 3.0, m_nu, energy_sign=+1)
    # Reverse x -> (r0 - x) % N so momentum becomes -q0 while keeping w2=0 (L) dominant!
    p2 = np.zeros_like(p2_raw)
    for x in range(N):
        p2[:, (r0 - x) % N] = p2_raw[:, x]

    if handedness == "R":
        # Swap chirality w <-> 1-w on both walkers (places them on R-wires, which move at the same speed in the opposite spin block!)
        p1 = p1[::-1, :].copy()
        p2 = p2[::-1, :].copy()

    phi = np.zeros((N, 2, 2), dtype=complex)
    for r in range(N):
        p2_shift = np.roll(p2, -r, axis=1)
        phi[r] = p1 @ p2_shift.T
    phi /= np.linalg.norm(phi)

    st = np.zeros(sys_w.dim, dtype=complex)
    st[sys_w.off2 : sys_w.off2 + N * 4] = phi.reshape(-1)

    _, om_e = fock1d.dirac_spinor_1d(q0, m_e, +1)
    _, om_nu = fock1d.dirac_spinor_1d(q0, m_nu, +1)
    vg_e = 1.0 if m_e == 0 else np.cos(m_e) * np.sin(q0) / np.sin(om_e)
    vg_nu = 1.0 if m_nu == 0 else np.cos(m_nu) * np.sin(q0) / np.sin(om_nu)
    T_total = int(round(20.0 / (vg_e + vg_nu)))

    f3_peak = 0.0
    for _ in range(T_total):
        st = sys_w.step(st)
        f3_peak = max(f3_peak, float(np.sum(np.abs(st[sys_w.off3 :]) ** 2)))

    p_in_end = float(np.sum(np.abs(st[sys_w.off2 : sys_w.off2 + N * 4]) ** 2))
    p_flip_end = float(np.sum(np.abs(st[sys_w.off2 + N * 4 : sys_w.off3]) ** 2))
    f3_end = float(np.sum(np.abs(st[sys_w.off3 :]) ** 2))

    flip_vec = st[sys_w.off2 + N * 4 : sys_w.off3].reshape(N, 4)
    wt_r = np.sum(np.abs(flip_vec) ** 2, axis=1)
    tran_frac = float(np.sum(wt_r[N // 2 + 1 :]) / max(p_flip_end, 1e-20))

    return {
        "handedness": handedness,
        "m_e": m_e,
        "q0": q0,
        "g": g,
        "T_steps": T_total,
        "f_L_initial": float(np.sum(np.abs(phi[:, 0, :]) ** 2)),
        "F3_W_peak": f3_peak,
        "F3_W_end": f3_end,
        "P_flipped_nu_e": p_flip_end,
        "flipped_transmitted_frac": tran_frac,
        "P_unflipped_e_nu": p_in_end,
        "norm_err": float(abs(np.linalg.norm(st) - 1.0)),
    }


def main():
    runs = {
        "L_massless_g0.06": run_weak_collision(m_e=0.0, g=0.06, handedness="L"),
        "L_massless_g0.12": run_weak_collision(m_e=0.0, g=0.12, handedness="L"),
        "R_massless_g0.12_control": run_weak_collision(m_e=0.0, g=0.12, handedness="R"),
        "L_massive_m0.25_q0.6_g0.12": run_weak_collision(m_e=0.25, q0=0.6, g=0.12, handedness="L"),
        "R_massive_m0.25_q0.6_g0.12": run_weak_collision(m_e=0.25, q0=0.6, g=0.12, handedness="R"),
        "R_massive_m0.25_q1.0_g0.12": run_weak_collision(m_e=0.25, q0=1.0, g=0.12, handedness="R"),
    }
    with open(os.path.join(OUT_DIR, "results.json"), "w") as f:
        json.dump(runs, f, indent=2)
    print(json.dumps(runs, indent=2))


if __name__ == "__main__":
    main()
