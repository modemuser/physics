"""E1 GaussWithTheTimeWire: adding a negative-norm constraint mode to Batch 7's 1D Fock walk."""
import json
import sys
from fractions import Fraction as F
import numpy as np
import scipy.linalg as sl

sys.path.insert(0, "<local-path>")
import lib_batch8 as ln8
import lib_hinge as lh

out_lines = []


def say(*args):
    s = " ".join(str(a) for a in args)
    print(s)
    out_lines.append(s)


# ==============================================================================
# 1. Exact E12 check on the time wire w = sum n_j (charge -3 T) & run 1818 pairing
# ==============================================================================
say("1. Exact E12 checks on time wire w = n_1 + n_2 + n_3 + n_4:")
w12 = ln8.W12
w_pairs_e8 = {ln8.ip12(ln8.ext8(r), w12) for r in lh.ROOTS}
w_pairs_links = [ln8.ip12(n, w12) for n in ln8.LINKS]
say(f"   <lambda, w> across all 240 E8 roots: {sorted(str(x) for x in w_pairs_e8)}")
say(f"   <n_j, w> for j=1..4: {[str(x) for x in w_pairs_links]}")
assert w_pairs_e8 == {F(0)}
assert w_pairs_links == [F(-3), F(-3), F(-3), F(-3)]

# Check specific SM fermions (copy 1)
e_L_root = np.atleast_2d(lh.copy_member("e", 1, neg=False))[0]
ec_root = np.atleast_2d(lh.copy_member("ec", 1, neg=False))[0]
nu_root = np.atleast_2d(lh.copy_member("nu", 1, neg=False))[0]
u_root = np.atleast_2d(lh.copy_member("u", 1, neg=False))[0]
# Notice <Q, v> and <w, v + n_j> (lh.Qv is float array, compute exact Q from E8 metric)
C8_f = np.array(ln8.C12[:8], dtype=float)[:, :8]
Q_of = {
    "e_L": F(float(np.array(e_L_root, dtype=float) @ C8_f @ lh.Qv)).limit_denominator(12),
    "-e_L (e+)": -F(float(np.array(e_L_root, dtype=float) @ C8_f @ lh.Qv)).limit_denominator(12),
    "nu_L": F(float(np.array(nu_root, dtype=float) @ C8_f @ lh.Qv)).limit_denominator(12),
    "u_L": F(float(np.array(u_root, dtype=float) @ C8_f @ lh.Qv)).limit_denominator(12),
}
say("   SM electric charges Q:", {k: str(v) for k, v in Q_of.items()})

# Run 1818 check: like labels at different places can pair negatively
n1, n2, n3, n4 = ln8.LINKS
e_vec = ln8.ext8(e_L_root)
pair_n1_n2 = ln8.ip12(ln8.lin12((1, e_vec), (1, n1)), ln8.lin12((1, e_vec), (1, n2)))
pair_n1_n234 = ln8.ip12(ln8.lin12((1, e_vec), (1, n1)), ln8.lin12((1, e_vec), (1, n2), (1, n3), (1, n4)))
pair_n1_2n2_n3 = ln8.ip12(ln8.lin12((1, e_vec), (1, n1)), ln8.lin12((1, e_vec), (2, n2), (1, n3)))
say(f"   <e_L + n_1, e_L + n_2> = {pair_n1_n2} (single link neighbours pair positively +1)")
say(f"   <e_L + n_1, e_L + n_2+n_3+n_4> = {pair_n1_n234}; <e_L + n_1, e_L + 2 n_2 + n_3> = {pair_n1_2n2_n3} (run 1818 negative pairing -1)")


# ==============================================================================
# 2. Static 2nd-order / exact Krein-Hamiltonian test (no coupling sign typed in!)
# ==============================================================================
def static_sector_shifts(N, m_c, g, q1, q2, eta_boson=-1.0):
    """Exact (N + 1) x (N + 1) static two-charge + 1 constraint-mode matrix per separation r.

    Basis: |F_2; r> (metric +1) and |F_3; r, q_n> for n=0..N-1 (metric eta_boson in {+1, -1}).
    Constraint dispersion: omega(q) = sqrt(m_c^2 + 4 sin^2(q/2)) > 0.
    Vertex with NO sign typed in:
      For eta = +1 (Euclidean Hermitian): V = (0, W; +W^H, 0).
      For eta = -1 (Krein eta-self-adjoint, (eta V)^H = eta V): V = (0, W; -W^H, 0).
    Returns dict r -> {exact_shift, pt2_shift, cross_pt2, all_real_eigs}.
    """
    qs = 2.0 * np.pi * np.arange(N) / N
    omegas = np.sqrt(m_c ** 2 + 4.0 * np.sin(qs / 2.0) ** 2)
    out = {}
    for r in range(N // 2 + 1):
        # J^0(q) = (q1 + q2 * exp(-i q r)) / sqrt(N)
        W = g * (q1 + q2 * np.exp(-1j * qs * r)) / np.sqrt(N)
        H = np.zeros((N + 1, N + 1), dtype=complex)
        for n in range(N):
            H[n + 1, n + 1] = omegas[n]
        H[0, 1:] = np.conj(W)
        H[1:, 0] = eta_boson * W  # +W for Hermitian (eta=+1), -W for Krein eta-self-adjoint (eta=-1)
        # Verify eta-self-adjointness: H^H eta == eta H
        eta_mat = np.diag([1.0] + [eta_boson] * N)
        assert np.max(np.abs(H.conj().T @ eta_mat - eta_mat @ H)) < 1e-13

        evals = np.linalg.eigvals(H)
        max_imag = float(np.max(np.abs(evals.imag)))
        # Pick the perturbed |F_2; r> branch (eigenvalue nearest 0)
        e0_pert = float(evals[np.argmin(np.abs(evals))].real)
        # Analytic 2nd-order shift: (-eta_boson) * sum_n |W_n|^2 / omega_n
        # Wait: for [[0, W^H], [eta W, D]], (0 - E) = - W^H (D - E)^{-1} (eta W) -> E ~ -eta * sum |W|^2 / omega!
        pt2 = float(np.sum((-eta_boson) * (np.abs(W) ** 2) / omegas))
        cross_pt2 = float(np.sum((-eta_boson) * (2.0 * q1 * q2 * (g ** 2 / N) * np.cos(qs * r)) / omegas))
        out[r] = {
            "E_exact": e0_pert,
            "E_pt2": pt2,
            "E_cross_pt2": cross_pt2,
            "max_imag": max_imag,
        }
    return out


N_stat = 16
m_c_stat = 0.25
g_stat = 0.03

say(f"\n2. Static 2nd-order & exact eigenenergy shifts (N={N_stat}, m_c={m_c_stat}, g={g_stat}, NO sign typed in):")
herm_ee = static_sector_shifts(N_stat, m_c_stat, g_stat, -1.0, -1.0, eta_boson=+1.0)
herm_ep = static_sector_shifts(N_stat, m_c_stat, g_stat, -1.0, +1.0, eta_boson=+1.0)
say("   [Reference: positive-norm photon eta=+1 (Batch 7 sign)]")
say("     r   dE(e-e-)     dE(e-e+)     cross(e-e-)    diff(e-e- - e-e+)/2")
for r in range(6):
    say(f"     {r}  {herm_ee[r]['E_exact']:+.7f}   {herm_ep[r]['E_exact']:+.7f}   "
        f"{herm_ee[r]['E_cross_pt2']:+.7f}   {(herm_ee[r]['E_exact']-herm_ep[r]['E_exact'])/2:+.7f}")

candA_ee = static_sector_shifts(N_stat, m_c_stat, g_stat, -1.0, -1.0, eta_boson=-1.0)
candA_ep = static_sector_shifts(N_stat, m_c_stat, g_stat, -1.0, +1.0, eta_boson=-1.0)
candA_enu = static_sector_shifts(N_stat, m_c_stat, g_stat, -1.0, 0.0, eta_boson=-1.0)
say("\n   [Candidate A: negative-norm constraint eta=-1 coupled to electric charge Q (PUT IN)]")
say("     (Interaction dE_int(r) = dE(q1,q2;r) - 2*dE(q1,0;r) subtracts single-particle self-energy):")
say("     r   dE(e-e-)     dE(e-e+)     dE_int(e-e-)   dE_int(e-e+)   dE_int(e-nu)   max|Im(E)|")
for r in range(6):
    self2 = 2.0 * candA_enu[r]["E_exact"]
    say(f"     {r}  {candA_ee[r]['E_exact']:+.7f}   {candA_ep[r]['E_exact']:+.7f}   "
        f"{candA_ee[r]['E_exact']-self2:+.7f}     {candA_ep[r]['E_exact']-self2:+.7f}     "
        f"{candA_enu[r]['E_exact']-candA_enu[r]['E_exact']:+.7f}     "
        f"{max(candA_ee[r]['max_imag'], candA_ep[r]['max_imag']):.1e}")

# Candidate B: E12 time wire w (charge -3 * T)
# B1: forward walk (T=+1 for all positive-energy fermions e-, e+, nu)
candB_fwd_ee = static_sector_shifts(N_stat, m_c_stat, g_stat, -3.0, -3.0, eta_boson=-1.0)
candB_fwd_ep = static_sector_shifts(N_stat, m_c_stat, g_stat, -3.0, -3.0, eta_boson=-1.0)
candB_fwd_enu = static_sector_shifts(N_stat, m_c_stat, g_stat, -3.0, -3.0, eta_boson=-1.0)
# B2: momentum antiparticle reading (e+ has -p so T=-1, while nu still has T=+1)
candB_mom_ep = static_sector_shifts(N_stat, m_c_stat, g_stat, -3.0, +3.0, eta_boson=-1.0)
say("\n   [Candidate B: negative-norm constraint eta=-1 coupled to E12 time wire w = -3T (NOT put in)]")
say("     (B1) Walk reading (both walkers move forward in time, T=+1 for e-, e+, nu):")
for r in range(4):
    say(f"       r={r}: dE(e-e-)={candB_fwd_ee[r]['E_exact']:+.7f}, dE(e-e+)={candB_fwd_ep[r]['E_exact']:+.7f}, "
        f"dE(e-nu)={candB_fwd_enu[r]['E_exact']:+.7f}, diff(e-e- - e-e+)={candB_fwd_ee[r]['E_exact']-candB_fwd_ep[r]['E_exact']:+.2e}")
say("     (B2) Momentum anti-root reading (T(e-)=+1, T(e+)=-1, T(nu)=+1):")
for r in range(4):
    say(f"       r={r}: dE(e-e-)={candB_fwd_ee[r]['E_exact']:+.7f}, dE(e-e+)={candB_mom_ep[r]['E_exact']:+.7f}, "
        f"dE(e-nu)={candB_fwd_enu[r]['E_exact']:+.7f}, dE(e-e-)-dE(e-nu)={candB_fwd_ee[r]['E_exact']-candB_fwd_enu[r]['E_exact']:+.2e}")


# ==============================================================================
# 3. Full Discrete-Time Krein-Unitary Walk in fock1d.py (F_2 + F_3, P=0)
# ==============================================================================
class KreinWalkF23FixedP:
    """Two Dirac walkers (F_2) + one constraint boson mode (F_3, metric eta_3=-1) on N sites."""

    def __init__(self, N, P, m1, m2, m_c, q1, q2, g, eta3=-1.0):
        self.N = N
        self.P = P
        self.dim2 = N * 4        # (r2, w1, w2)
        self.dim3 = N * N * 8    # (r2, r3, w1, w2, wc)
        self.dim = self.dim2 + self.dim3
        self.eta = np.diag([1.0] * self.dim2 + [eta3] * self.dim3)

        def m2x2(m):
            return np.array([[np.cos(m), -1j * np.sin(m)], [-1j * np.sin(m), np.cos(m)]], dtype=complex)

        M1 = m2x2(m1)
        M2 = m2x2(m2)
        Mc = m2x2(m_c)
        M12 = np.kron(M1, M2)
        M123 = np.kron(M12, Mc)

        U_walk = np.zeros((self.dim, self.dim), dtype=complex)
        # F_2 block
        for r2 in range(N):
            for w1 in range(2):
                d1 = 1 if w1 == 0 else -1
                ph = np.exp(-1j * P * d1)
                for w2 in range(2):
                    d2 = 1 if w2 == 0 else -1
                    r2p = (r2 + d2 - d1) % N
                    col = r2 * 4 + w1 * 2 + w2
                    for wp in range(4):
                        row = r2p * 4 + wp
                        U_walk[row, col] += M12[wp, w1 * 2 + w2] * ph
        # F_3 block
        off = self.dim2
        for r2 in range(N):
            for r3 in range(N):
                for w1 in range(2):
                    d1 = 1 if w1 == 0 else -1
                    ph = np.exp(-1j * P * d1)
                    for w2 in range(2):
                        d2 = 1 if w2 == 0 else -1
                        for wc in range(2):
                            dc = 1 if wc == 0 else -1
                            col = off + (r2 * N + r3) * 8 + w1 * 4 + w2 * 2 + wc
                            r2p = (r2 + d2 - d1) % N
                            r3p = (r3 + dc - d1) % N
                            for wp in range(8):
                                row = off + (r2p * N + r3p) * 8 + wp
                                U_walk[row, col] += M123[wp, w1 * 4 + w2 * 2 + wc] * ph
        self.U_walk = U_walk

        # Constraint vertex H_v (eta-self-adjoint: H_v[F3, F2] = eta3 * H_v[F2, F3]^H)
        # Couples leg 1 at r3=0 with charge q1, leg 2 at r3=r2 with charge q2, into wc=0/1 equally (1/sqrt(2))
        V = np.zeros((self.dim, self.dim), dtype=complex)
        s2 = 1.0 / np.sqrt(2.0)
        for r2 in range(N):
            for w1 in range(2):
                for w2 in range(2):
                    c2_idx = r2 * 4 + w1 * 2 + w2
                    for wc in range(2):
                        # Leg 1 at r3 = 0
                        r3_leg1 = off + (r2 * N + 0) * 8 + w1 * 4 + w2 * 2 + wc
                        V[c2_idx, r3_leg1] += q1 * s2
                        V[r3_leg1, c2_idx] += eta3 * q1 * s2
                        # Leg 2 at r3 = r2
                        r3_leg2 = off + (r2 * N + r2) * 8 + w1 * 4 + w2 * 2 + wc
                        V[c2_idx, r3_leg2] += q2 * s2
                        V[r3_leg2, c2_idx] += eta3 * q2 * s2
        self.V = V
        assert np.max(np.abs(V.conj().T @ self.eta - self.eta @ V)) < 1e-13
        self.U_step = sl.expm(-1j * g * V) @ U_walk
        assert np.max(np.abs(self.U_step.conj().T @ self.eta @ self.U_step - self.eta)) < 1e-12

    def two_walker_rest_shifts(self, m1, m2):
        """Extract exact Floquet phase shifts relative to unperturbed rest band (2*m_f or 0?)
        Actually track eigenstates with >90% weight in F_2 and compare lowest-energy pair eigenphases
        at p=0 (positive-energy rest pair has energy +m1+m2 -> U_walk eigenvalue exp(-i*(m1+m2))).
        Wait: compare the (r=0) vs (r=N//2) expectation of H_eff = i log(U_step), OR compare
        eigenphases in a small arc around exp(-i * (m1 + m2))!
        """
        evals, evecs = np.linalg.eig(self.U_step)
        max_unit_circle_err = float(np.max(np.abs(np.abs(evals) - 1.0)))
        # Also evaluate second-order shift of U_step on positive-energy spinor pair at momentum q=0..N-1:
        # Even cleaner: inspect the branch of eigenphases near exp(-i * (m1 + m2)) with largest F_2 overlap!
        f2_weight = np.sum(np.abs(evecs[:self.dim2, :]) ** 2, axis=0)
        # Positive-energy pair spinors at p_rel: for m1=m2=m_f, zero-momentum spinor is (1,1)/sqrt(2) x (1,1)/sqrt(2)
        target_angle = -(m1 + m2)
        # Select top N eigenmodes in the positive-energy F_2 branch (nearest target_angle with f2_weight > 0.7)
        mask = f2_weight > 0.7
        ang = np.angle(evals)
        # Wrap diff around target_angle
        diff = (ang - target_angle + np.pi) % (2 * np.pi) - np.pi
        pos_branch = [i for i in range(len(evals)) if mask[i] and abs(diff[i]) < 0.35]
        # Order by separation weight <r2> to inspect r=0 vs r=N//2!
        r_vals = []
        for idx in pos_branch:
            v = evecs[:self.dim2, idx]
            v = v / np.linalg.norm(v)
            prob_r = np.sum(np.abs(v.reshape(self.N, 4)) ** 2, axis=1)
            # Expectation value of energy E = -(ang) (since U ~ exp(-i E))
            E_val = -(target_angle + diff[idx])
            r_vals.append((float(E_val - (m1 + m2)), float(prob_r[0]), float(prob_r[self.N // 2])))
        r_vals.sort()
        return {
            "max_eig_modulus_err": max_unit_circle_err,
            "n_pos_branch": len(pos_branch),
            "min_dE": r_vals[0][0] if r_vals else None,
            "max_dE": r_vals[-1][0] if r_vals else None,
            "mean_dE": float(np.mean([x[0] for x in r_vals])) if r_vals else None,
            "r0_max_prob_dE": max(r_vals, key=lambda x: x[1])[0] if r_vals else None,
            "rmid_max_prob_dE": max(r_vals, key=lambda x: x[2])[0] if r_vals else None,
        }


N_w = 10
m_f = 1.25   # heavy Dirac walkers so rest band is well separated from threshold
m_c_w = 0.55 # constraint walk mass gap > 2 * g
g_w = 0.03

say(f"\n3. Full discrete-time Krein-unitary Fock walk (fock1d F_2 + F_3, N={N_w}, m_f={m_f}, m_c={m_c_w}, g={g_w}):")
kw_0 = KreinWalkF23FixedP(N_w, 0.0, m_f, m_f, m_c_w, 0.0, 0.0, 0.0, eta3=-1.0).two_walker_rest_shifts(m_f, m_f)
kw_herm_ee = KreinWalkF23FixedP(N_w, 0.0, m_f, m_f, m_c_w, -1.0, -1.0, g_w, eta3=+1.0).two_walker_rest_shifts(m_f, m_f)
kw_herm_ep = KreinWalkF23FixedP(N_w, 0.0, m_f, m_f, m_c_w, -1.0, +1.0, g_w, eta3=+1.0).two_walker_rest_shifts(m_f, m_f)
kw_A_ee = KreinWalkF23FixedP(N_w, 0.0, m_f, m_f, m_c_w, -1.0, -1.0, g_w, eta3=-1.0).two_walker_rest_shifts(m_f, m_f)
kw_A_ep = KreinWalkF23FixedP(N_w, 0.0, m_f, m_f, m_c_w, -1.0, +1.0, g_w, eta3=-1.0).two_walker_rest_shifts(m_f, m_f)
kw_A_enu = KreinWalkF23FixedP(N_w, 0.0, m_f, m_f, m_c_w, -1.0, 0.0, g_w, eta3=-1.0).two_walker_rest_shifts(m_f, m_f)
kw_B_fwd = KreinWalkF23FixedP(N_w, 0.0, m_f, m_f, m_c_w, -3.0, -3.0, g_w, eta3=-1.0).two_walker_rest_shifts(m_f, m_f)
kw_B_opp = KreinWalkF23FixedP(N_w, 0.0, m_f, m_f, m_c_w, -3.0, +3.0, g_w, eta3=-1.0).two_walker_rest_shifts(m_f, m_f)

say(f"   Unperturbed baseline (g=0) mean_E - 2m_f = {kw_0['mean_dE']:+.6f}, min_dE = {kw_0['min_dE']:+.6f}")
for label, d in [
    ("Hermitian ref (eta=+1) e-e-", kw_herm_ee),
    ("Hermitian ref (eta=+1) e-e+", kw_herm_ep),
    ("Candidate A (Q, eta=-1) e-e-", kw_A_ee),
    ("Candidate A (Q, eta=-1) e-e+", kw_A_ep),
    ("Candidate A (Q, eta=-1) e-nu", kw_A_enu),
    ("Candidate B (w=-3T) fwd e-e-/e-e+/e-nu", kw_B_fwd),
    ("Candidate B (w=-3T) opp-T e-e+", kw_B_opp),
]:
    dm = d["mean_dE"] - kw_0["mean_dE"]
    dr = d["r0_max_prob_dE"] - d["rmid_max_prob_dE"]
    say(f"   {label:40s}: |eig|-1 max={d['max_eig_modulus_err']:.1e}, "
        f"shift(mean)={dm:+.6f}, split(r=0 - r=N/2)={dr:+.6f}")

res = {
    "w_on_E8": [int(x) for x in w_pairs_e8],
    "w_on_links": [int(x) for x in w_pairs_links],
    "static_herm_ee_r0": herm_ee[0]["E_exact"],
    "static_herm_ep_r0": herm_ep[0]["E_exact"],
    "static_candA_ee_r0": candA_ee[0]["E_exact"],
    "static_candA_ep_r0": candA_ep[0]["E_exact"],
    "static_candA_enu_r0": candA_enu[0]["E_exact"],
    "static_candB_fwd_diff_r0": candB_fwd_ee[0]["E_exact"] - candB_fwd_ep[0]["E_exact"],
    "static_candB_mom_enu_r0": candB_fwd_enu[0]["E_exact"],
    "walk_herm_ee": kw_herm_ee,
    "walk_herm_ep": kw_herm_ep,
    "walk_candA_ee": kw_A_ee,
    "walk_candA_ep": kw_A_ep,
    "walk_candA_enu": kw_A_enu,
    "walk_candB_fwd": kw_B_fwd,
    "walk_candB_opp": kw_B_opp,
}
with open("<local-path>", "w") as f:
    json.dump(res, f, indent=2)
with open("<local-path>", "w") as f:
    f.write("\n".join(out_lines) + "\n")
