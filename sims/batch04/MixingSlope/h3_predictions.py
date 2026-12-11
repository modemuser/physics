"""Part H3:
1. Detailed audit of exact fixed-mass scoring vs lib84.py mode P polishing on ca, conj(ca), c0, cb:
   why exact fixed-mass gives chi2 ~ 130 while lib84-P gives chi2 = 0.68, including the sign of J.
   Direct least_squares optimization of the exact-MQ island minimum near ca.
2. Chance hit rate:
   - 1000 random slopes in disk |c| <= 0.5
   - Dense 36000-point (0.01 deg) phase circle at |c| = |ca| (batched exact-MQ + lib84-P).
3. Unused predictions of ca = (1 - e^{-i tau})/(tau sqrt12):
   - Copy 4: 4x4 cyclic hop table (0,1),(1,2),(2,0) + (0,3),(1,3),(2,3) across all 3 k-branches.
"""
import math
import cmath
import itertools
import numpy as np
from scipy.optimize import least_squares

from scorer import score_exact_mass, score_polished_scaled, ckm_res_only, F_U, F_D
from lib84 import score as lib84_score, BRANCHES, V0, ERR, DELTA0, DELTAERR
from lib83 import Mz, lb, mix, MQ, SR_U, SR_D, sector_solutions, zs

out = []
def say(*a):
    s = " ".join(str(x) for x in a)
    print(s, flush=True)
    out.append(s)

tau = 2 * math.pi / 30
ca = (1 - cmath.exp(-1j * tau)) / (tau * math.sqrt(12))
c0 = 1j / math.sqrt(12) * cmath.exp(-1j * math.pi / 30)
EM = 1j * tau / (1 - cmath.exp(-1j * tau))
cb = 1j / math.sqrt(12) * EM.conjugate()

# ------------------------------------------------------------------------------
# 1. Exact fixed-mass vs lib84-P polishing audit + sign of J + exact-MQ optimum
# ------------------------------------------------------------------------------
say("=== 1. Exact fixed-mass vs lib84-P polishing audit ===")
for nm, c in [("ca (chord/arc/sqrt12)", ca), ("conj(ca)", ca.conjugate()), ("c0 (lead)", c0), ("cb (EM conj)", cb)]:
    hu = 1 + c * F_U
    hd = 1 + c * F_D
    ex = score_exact_mass(hu, hd)
    p1 = lib84_score(hu, hd, 'P')
    p01 = score_polished_scaled(hu, hd, q_scale=0.1)
    p001 = score_polished_scaled(hu, hd, q_scale=0.01)
    say(f"\n--- {nm}: c = {c.real:+.6f}{c.imag:+.6f}i ---")
    say(f"  EXACT-MASS: br=({ex['bu']},{ex['bd']}) chi2={ex['chi2']:.4f} max={ex['maxres']:.4f}")
    say(f"    |V|=({ex['Vus']:.5f}, {ex['Vcb']:.5f}, {ex['Vub']:.6f}) signed J={ex['J']:+.4e} delta={ex['delta']:.4f}")
    say(f"    CKM res (Vus,Vcb,Vub,|J|,delta) = {np.round(ex['res'], 3)}")
    say(f"    exact mass ratios mu={np.round(ex['mu'], 7)}, md={np.round(ex['md'], 7)}")
    for lbl, p in [("LIB84-P (SIGQ*1.0)", p1), ("LIB84-P (SIGQ*0.1)", p01), ("LIB84-P (SIGQ*0.01)", p001)]:
        ru = p['mu']; rd = p['md']
        d_mu = [math.log(ru[0]/MQ['u']), math.log(ru[1]/MQ['c'])]
        d_md = [math.log(rd[0]/MQ['d']), math.log(rd[1]/MQ['s'])]
        say(f"  {lbl:20s}: br=({p['bu']},{p['bd']}) chi2={p['chi2']:.4f} max={p['maxres']:.4f}")
        say(f"    |V|=({p['Vus']:.5f}, {p['Vcb']:.5f}, {p['Vub']:.6f}) signed J={p['J']:+.4e} delta={p['delta']:.4f}")
        say(f"    9 res (u,c,d,s, Vus,Vcb,Vub,|J|,delta) = {np.round(p['res'], 3)}")
        say(f"    log mass shifts (u,c; d,s) = ({d_mu[0]:+.4%}, {d_mu[1]:+.4%}; {d_md[0]:+.4%}, {d_md[1]:+.4%})")

# Direct least_squares optimization of exact-MQ island minimum near ca
say("\n--- Exact-MQ island minimum via least_squares (masses held exact at MQ) ---")
def exact_mq_res_vec(xy):
    c = xy[0] + 1j * xy[1]
    ex = score_exact_mass(1 + c * F_U, 1 + c * F_D)
    return ex['res']

best_ls = None
for start in ([ca.real, ca.imag], [0.0310, 0.2922]):
    ls = least_squares(exact_mq_res_vec, np.array(start, float), method='lm', xtol=1e-12, ftol=1e-12, gtol=1e-12, max_nfev=1000)
    c2 = float(np.sum(ls.fun**2))
    if best_ls is None or c2 < best_ls[0]:
        best_ls = (c2, ls.x.copy(), ls)
c_opt = best_ls[1][0] + 1j * best_ls[1][1]
ex_opt = score_exact_mass(1 + c_opt * F_U, 1 + c_opt * F_D)
mod_diff_pct = (abs(c_opt) - abs(ca)) / abs(ca) * 100.0
say(f"  Exact-MQ optimum: c = {c_opt.real:+.6f}{c_opt.imag:+.6f}i, |c|={abs(c_opt):.6f} ({mod_diff_pct:+.3f}% vs |ca|), arg={cmath.phase(c_opt):.6f}")
say(f"  chi2={ex_opt['chi2']:.4f}, max={ex_opt['maxres']:.4f}, hit={ex_opt['hit']}, br=({ex_opt['bu']},{ex_opt['bd']})")
say(f"  |V|=({ex_opt['Vus']:.5f},{ex_opt['Vcb']:.5f},{ex_opt['Vub']:.6f}), signed J={ex_opt['J']:+.4e}, delta={ex_opt['delta']:.4f}")
say(f"  res={np.round(ex_opt['res'], 4)}")

# ------------------------------------------------------------------------------
# 2. Chance hit rate: 1000 random slopes in |c|<=0.5 + dense 36000-point phase circle
# ------------------------------------------------------------------------------
say("\n=== 2. Chance hit rate (1000 random slopes in |c| <= 0.5; dense 36000-point circle at |c|=|ca|) ===")
rng = np.random.default_rng(42)
n_rand = 1000
hits_ex_rand = 0
hits_p_rand = 0
min_ex_chi2 = 1e9
min_p_chi2 = 1e9
for _ in range(n_rand):
    r = 0.5 * math.sqrt(rng.uniform())
    th = rng.uniform(-math.pi, math.pi)
    c = r * cmath.exp(1j * th)
    hu, hd = 1 + c * F_U, 1 + c * F_D
    ex = score_exact_mass(hu, hd)
    if ex['hit']:
        hits_ex_rand += 1
    if ex['chi2'] < min_ex_chi2:
        min_ex_chi2 = ex['chi2']
    if ex['chi2'] < 15000:
        p1 = lib84_score(hu, hd, 'P', polish=6)
        if p1['hit']:
            hits_p_rand += 1
        if p1['chi2'] < min_p_chi2:
            min_p_chi2 = p1['chi2']
say(f"  Disk |c| <= 0.5 (n={n_rand}): EXACT-MASS hits={hits_ex_rand}/{n_rand} (min chi2={min_ex_chi2:.2f});"
    f" LIB84-P hits={hits_p_rand}/{n_rand} (min chi2={min_p_chi2:.2f})")

# Batched exact-MQ evaluation over ALL 36000 angles (0.01 deg step) at |c| = |ca|
def batch_sector_U(phi_batch, SR_dict):
    """For phi_batch shape (N, 3), returns U shape (N, 24, 3, 3) and exact_flag shape (N, 24)."""
    N = phi_batch.shape[0]
    S_phi = np.sum(np.abs(phi_batch)**2, axis=1)  # (N,)
    P_phi = np.prod(phi_batch, axis=1)             # (N,)
    ang_P = np.angle(P_phi)
    abs_P = np.abs(P_phi)
    U_list = []
    ex_list = []
    for br in BRANCHES:
        S0, R0 = SR_dict[br]
        s = np.sqrt(S0 / S_phi)                    # (N,)
        den = s**3 * abs_P
        x = np.where(den > 0, R0 / np.maximum(den, 1e-30), 9.0)
        is_ex = np.abs(x) <= 1.0
        a = np.arccos(np.clip(x, -1.0, 1.0))
        for sg in (1.0, -1.0):
            for k in range(3):
                d = (ang_P - sg * a + 2.0 * math.pi * k) / 3.0
                z = (s * np.exp(-1j * d))[:, None] * phi_batch  # (N, 3)
                M = np.zeros((N, 3, 3), dtype=complex)
                M[:, 0, 0] = 1.0; M[:, 1, 1] = 1.0; M[:, 2, 2] = 1.0
                M[:, 0, 1] = z[:, 0]; M[:, 1, 0] = np.conj(z[:, 0])
                M[:, 1, 2] = z[:, 1]; M[:, 2, 1] = np.conj(z[:, 1])
                M[:, 2, 0] = z[:, 2]; M[:, 0, 2] = np.conj(z[:, 2])
                H = M @ np.conj(M.transpose(0, 2, 1))
                ev, U = np.linalg.eigh(H)          # ev ascending already
                U_list.append(U)
                ex_list.append(is_ex)
    return np.stack(U_list, axis=1), np.stack(ex_list, axis=1)

N_PH = 36000
thetas = 2.0 * math.pi * np.arange(N_PH) / N_PH
cs = abs(ca) * np.exp(1j * thetas)
exact_chi2_arr = np.full(N_PH, 1e12)
exact_hit_arr = np.zeros(N_PH, dtype=bool)

log_up = {k: math.log(1.0 + ERR[k][0] / V0[k]) for k in ('Vus', 'Vcb', 'Vub', 'J')}
log_dn = {k: -math.log(1.0 - ERR[k][1] / V0[k]) for k in ('Vus', 'Vcb', 'Vub', 'J')}

CHUNK = 1800
for i0 in range(0, N_PH, CHUNK):
    i1 = min(i0 + CHUNK, N_PH)
    cc = cs[i0:i1]
    phu_b = 1.0 + cc[:, None] * F_U[None, :]
    phd_b = 1.0 + cc[:, None] * F_D[None, :]
    Uu_b, exu_b = batch_sector_U(phu_b, SR_U)
    Ud_b, exd_b = batch_sector_U(phd_b, SR_D)
    # V: (B, 24, 24, 3, 3)
    V_b = np.einsum('nuik,ndil->nudkl', np.conj(Uu_b), Ud_b)
    aV = np.abs(V_b)
    vus = aV[..., 0, 1]; vcb = aV[..., 1, 2]; vub = aV[..., 0, 2]; vcd = aV[..., 1, 0]
    J_b = np.imag(V_b[..., 0, 1] * V_b[..., 1, 2] * np.conj(V_b[..., 0, 2]) * np.conj(V_b[..., 1, 1]))
    s13 = vub; c13 = np.sqrt(np.maximum(1.0 - s13**2, 1e-30))
    s12 = vus / c13; s23 = vcb / c13
    c12 = np.sqrt(np.maximum(1.0 - s12**2, 0.0)); c23 = np.sqrt(np.maximum(1.0 - s23**2, 0.0))
    den = 2.0 * s12 * c12 * s23 * c23 * s13
    cd = np.where(den > 0, (vcd**2 - s12**2 * c23**2 - c12**2 * s23**2 * s13**2) / np.maximum(den, 1e-30), 2.0)
    delta_b = np.arccos(np.clip(cd, -1.0, 1.0))

    def lg_vec(val, key):
        r = np.log(np.maximum(val, 1e-15) / V0[key])
        return np.where(r > 0, r / log_up[key], r / log_dn[key])

    r_vus = lg_vec(vus, 'Vus')
    r_vcb = lg_vec(vcb, 'Vcb')
    r_vub = lg_vec(vub, 'Vub')
    r_J = lg_vec(np.abs(J_b), 'J')
    r_del = (delta_b - DELTA0) / DELTAERR
    chi2_b = r_vus**2 + r_vcb**2 + r_vub**2 + r_J**2 + r_del**2
    max_b = np.maximum.reduce([np.abs(r_vus), np.abs(r_vcb), np.abs(r_vub), np.abs(r_J), np.abs(r_del)])
    feasible_b = exu_b[:, :, None] & exd_b[:, None, :]
    chi2_masked = np.where(feasible_b, chi2_b, 1e12)
    best_c2 = np.min(chi2_masked, axis=(1, 2))
    hit_b = np.any((max_b < 2.0) & feasible_b, axis=(1, 2))
    exact_chi2_arr[i0:i1] = best_c2
    exact_hit_arr[i0:i1] = hit_b

idx_best_ex = int(np.argmin(exact_chi2_arr))
# Verify LIB84-P on every angle with exact_chi2 < 5000
cand_idx = np.where(exact_chi2_arr < 5000.0)[0]
p_hit_degs = []
for idx in cand_idx:
    c = cs[idx]
    p1 = lib84_score(1 + c * F_U, 1 + c * F_D, 'P', polish=6)
    if p1['hit']:
        p_hit_degs.append(idx * 360.0 / N_PH)

say(f"  Circle |c|=|ca| (n={N_PH}, step 0.01 deg): tested {len(cand_idx)} angles with exact_chi2<5000 in LIB84-P")
say(f"    EXACT-MASS hits={int(np.sum(exact_hit_arr))}/{N_PH} (min chi2={exact_chi2_arr[idx_best_ex]:.4f} at {idx_best_ex*360.0/N_PH:.2f} deg)")
say(f"    LIB84-P    hits={len(p_hit_degs)}/{N_PH} (frac={len(p_hit_degs)/N_PH:.4e}, E[hits|k=28]={28*len(p_hit_degs)/N_PH:.4f})")
if p_hit_degs:
    pos = [d for d in p_hit_degs if d < 180.0]
    neg = [d for d in p_hit_degs if d >= 180.0]
    say(f"    LIB84-P hit intervals: [{min(pos):.2f}, {max(pos):.2f}] deg ({len(pos)} pts) and [{min(neg):.2f}, {max(neg):.2f}] deg ({len(neg)} pts)")

# ------------------------------------------------------------------------------
# 3. Copy 4 predictions under ca (4x4 CYCLIC orientation, all 3 k-branches)
# ------------------------------------------------------------------------------
say("\n=== 3. Unused predictions: Copy 4 (4x4 table, CYCLIC (0,1),(1,2),(2,0), all 3 k-branches) ===")
# CRY-841:
#   u joins {a,b} through r+_{a,b}: f(r+_{jk}) on {12, 13, 23, 14, 24, 34} = (+1, 0, -1, -1, -2, -3).
#   d and e join {a,b} through r- on the COMPLEMENTARY pair {c,d}:
#     {12}->r-_{34} (+3), {23}->r-_{14} (+1), {13}->r-_{24} (+2),
#     {14}->r-_{23} (+1), {24}->r-_{13} (0),  {34}->r-_{12} (-1).
# Cyclic orientation matching Mz in lib.py/lib83.py:
#   (1,2)->(0,1), (2,3)->(1,2), (1,3)->(2,0), and copy-4 links (0,3), (1,3), (2,3).
F_rplus_cyc = {(0, 1): 1, (1, 2): -1, (2, 0): 0, (0, 3): -1, (1, 3): -2, (2, 3): -3}
F_d_comp = {(0, 1): 3, (1, 2): 1, (2, 0): 2, (0, 3): 1, (1, 3): 0, (2, 3): -1}

def build_4x4_cyclic(s, delta, F_dict, c):
    """4x4 hop matrix M4 = I + Z4 + Z4^dagger on copies 1..4 with cyclic 3-gen orientation."""
    M = np.eye(4, dtype=complex)
    for (i, j), Fv in F_dict.items():
        z = s * cmath.exp(-1j * delta) * (1 + c * Fv)
        M[i, j] += z
        M[j, i] += z.conjugate()
    return M

p1_ca = lib84_score(1 + ca * F_U, 1 + ca * F_D, 'P')
ex_ca = score_exact_mass(1 + ca * F_U, 1 + ca * F_D)

for lbl, xvec in [("LIB84-P polished (su,du,sd,dd)", p1_ca['x']), ("EXACT-MASS (su,du,sd,dd)", ex_ca['x'])]:
    su, du, sd, dd = xvec
    say(f"\n  4x4 Copy-4 cyclic table using {lbl}:")
    u_data = []; d_data = []
    for k in range(3):
        M4u = build_4x4_cyclic(su, du + 2 * math.pi * k / 3, F_rplus_cyc, ca)
        evu, U4u = np.linalg.eigh(M4u @ M4u.conj().T)
        sevu = np.linalg.eigvalsh(M4u)
        M4d = build_4x4_cyclic(sd, dd + 2 * math.pi * k / 3, F_d_comp, ca)
        evd, U4d = np.linalg.eigh(M4d @ M4d.conj().T)
        sevd = np.linalg.eigvalsh(M4d)
        u_data.append((k, sevu, evu, U4u))
        d_data.append((k, sevd, evd, U4d))
        say(f"    ku={k}: M4_u eigs={np.round(sevu, 5)} | m_i/m_3(4gen)={np.round(evu/evu[2], 6)}")
        say(f"    kd={k}: M4_d eigs={np.round(sevd, 5)} | m_i/m_3(4gen)={np.round(evd/evd[2], 6)}")
    vus_l, vcb_l, vub_l = [], [], []
    for ku, _, _, U4u in u_data:
        for kd, _, _, U4d in d_data:
            V4 = U4u.conj().T @ U4d
            vus_l.append(abs(V4[0, 1])); vcb_l.append(abs(V4[1, 2])); vub_l.append(abs(V4[0, 2]))
            if ku == kd == 0:
                say("    |V4| at (ku=0, kd=0):")
                for row in np.abs(V4):
                    say("     ", np.round(row, 5))
    say(f"    Across all 9 (ku,kd) pairs: |V4_us| in [{min(vus_l):.4f}, {max(vus_l):.4f}],"
        f" |V4_cb| in [{min(vcb_l):.4f}, {max(vcb_l):.4f}], |V4_ub| in [{min(vub_l):.4f}, {max(vub_l):.4f}]")

# Also check 4x4 cyclic charged lepton
M4e_1 = build_4x4_cyclic(math.sqrt(2) / 2, 2 / 9, F_d_comp, 0.0)
ev_e1 = np.sort(np.linalg.eigvalsh(M4e_1 @ M4e_1.conj().T))
say("\n  4x4 Copy-4 cyclic charged lepton:")
say(f"    At h=1, (sqrt2, 2/9): M4_e eigs={np.round(np.linalg.eigvalsh(M4e_1), 5)} | m_i/m_3(4gen)={np.round(ev_e1/ev_e1[2], 6)}")
for ke in range(3):
    M4e_ca = build_4x4_cyclic(1.15165 / 2, 0.27118 + 2 * math.pi * ke / 3, F_d_comp, ca)
    ev_eca = np.sort(np.linalg.eigvalsh(M4e_ca @ M4e_ca.conj().T))
    say(f"    At h=1+ca F, (1.15165, 0.27118) ke={ke}: M4_e eigs={np.round(np.linalg.eigvalsh(M4e_ca), 5)} | m_i/m_3(4gen)={np.round(ev_eca/ev_eca[2], 6)}")

with open('<local-path>', 'w') as f:
    f.write("\n".join(out) + "\n")
