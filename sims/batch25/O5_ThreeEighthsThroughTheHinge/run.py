"""O5: Three-eighths through the hinge.
Observer side (a reading).
Indexing: Bourbaki 1..8 (Lean 0..7); theta = (2,3,4,6,5,4,3,2); E9 node 0 joins node 8 (Lean 7).
"""
import sys, os, json, math
sys.dont_write_bytecode = True
sys.path[:0] = ["<local-path>", "<local-path>", "<local-path>"]
import lib_batch9 as L

HERE = os.path.dirname(os.path.abspath(__file__))
RB = L.load_reading_b()

# 1. Exact Hinge algebra at omega = 3/8, alpha = 5/8:
omega = 3.0 / 8.0
alpha = 5.0 / 8.0
sin_theta = omega - alpha                 # -1/4
cos_theta = math.sqrt(1.0 - sin_theta**2) # sqrt(15)/4
phi_0 = 0.5 * math.log(omega / alpha)     # (1/2) ln(3/5) = -0.25541281188299536
N_0 = alpha / omega                       # 5/3
sin2_lam = omega                          # 3/8 = (1 + sin_theta)/2 = e^{2 phi} / (1 + e^{2 phi})
alpha_omega = alpha * omega               # 15/64 = 0.234375

assert abs(math.tanh(phi_0) - sin_theta) < 1e-12
assert abs(1.0 / (4.0 * math.cosh(phi_0)**2) - alpha_omega) < 1e-12
assert abs(math.exp(2 * phi_0) / (1.0 + math.exp(2 * phi_0)) - 3/8) < 1e-12

# 2. Repo-recorded PDG MS-bar sin^2(theta_W)(M_Z) (CRY-402, notes/hostile-read-2026-12-02-batch3.md):
# No local PDG JSON cache exists for sin^2(theta_W), and network is disabled.
sin2_MZ_repo = 0.23122
alpha_EM_MZ_inv = 127.951 # standard MS-bar benchmark used alongside CRY-402; track dependence explicitly
alpha_s_MZ = 0.1180       # from notes/hostile-read-2026-12-02-batch3.md line 76

# 3. Express SM 1-loop beta coefficients (b1, b2, b3) strictly from Reading B copy-1 root counts:
# Wait: in Reading B positive sector copy 1 (16 roots):
# Charged SU(2)L doublets: Q (6 roots = 3 colors x 2 weak) + L (2 roots = 2 weak) = 8 roots (4 Weyl doublets).
# Color triplets: Q (6 roots), u^c (3 roots), d^c (3 roots) = 12 roots (4 Weyl triplets).
# Hypercharges (GUT-normalized Y_GUT = sqrt(3/5) * Y_SM, where Y_SM = Q - T3 or 2*Y_norm):
copy1 = [d for d in RB["labels"] if d.get("copy") == 1]
assert len(copy1) == 16
sum_Y2_copy1 = sum(float(d["Y"])**2 for d in copy1)  # Remember RB Y is Q - T3 (so e has Y=-1/2, e^c has Y=+1)!
sum_T32_copy1 = sum(float(d["T3"])**2 for d in copy1)
# Check standard normalization per generation (15 Weyl fermions; nu^c has Y=0, T3=0, color=(0,0)):
# For one LH Weyl fermion multiplet: Delta b_1 = (2/3) * (3/5) * sum Y^2; Delta b_2 = (2/3) * sum T3^2; Delta b_3 = (2/3) * 2 (4 triplets * 1/2? Wait: Q is 2 triplets of T=1/2 -> 2*(1/2)=1, u^c is 1/2, d^c is 1/2 -> sum = 2!)
b1_per_gen = (2.0 / 3.0) * (3.0 / 5.0) * sum_Y2_copy1
b2_per_gen = (2.0 / 3.0) * sum_T32_copy1
# Color Dynkin sum: each triplet contributes 1/2 in b3_Weyl * (2/3) -> Q has 2 weak components (2*1/2=1) + u^c(1/2) + d^c(1/2) -> total T_color = 2 -> (2/3)*2 = 4/3!
n_triplets_copy1 = sum(1 for d in copy1 if d["col_w"] != (0, 0)) // 3
b3_per_gen = (2.0 / 3.0) * 0.5 * n_triplets_copy1
print(f"Copy-1 Weyl counts: 3 gen give b_f = ({3*b1_per_gen:.4f}, {3*b2_per_gen:.4f}, {3*b3_per_gen:.4f})")

# Gauge loops (negative) & 1 Higgs doublet (Higgs_10_6 provides doublet scalars):
# SM 1-loop: b1 = 0 + 3*(4/3) + 1/10 = 41/10 = 4.1
#            b2 = -22/3 + 3*(4/3) + 1/6 = -19/6 = -3.16667
#            b3 = -11 + 3*(4/3) + 0 = -7
b1_sm, b2_sm, b3_sm = 41.0/10.0, -19.0/6.0, -7.0

# 4. 1-loop running prediction from sin^2(M_U) = 3/8 (notes/hostile-read-2026-12-02-batch3.md eq B1):
# With alpha_EM^{-1}(M_Z)=127.95, alpha_s(M_Z)=0.1180:
# Using exact SM B = (b2 - b3)/(b1 - b2) and 1-loop running down to M_Z:
# Notice standard 1-loop GUT relation: s(M_Z) = 3/8 - (5/8) * ... wait let's check both B1 equation and M_U!
# From notes/hostile-read-2026-12-02-batch3.md line 34:
# s / alpha_EM - 1 / alpha_s = B * (3 - 8 s) / (5 alpha_EM), where B = (b2 - b3)/(b1 - b2)
B_sm = (b2_sm - b3_sm) / (b1_sm - b2_sm) # (23/6) / (109/15) = 115 / 218 = 0.527523
# Also compute scale ratio ln(M_U / M_Z) from alpha_1^{-1}(M_Z) - alpha_2^{-1}(M_Z) using alpha_EM(M_Z)=1/127.951:
# s = 3/8 + (3/8)*... Actually exact 1-loop: (3/5)/alpha_1(mu) + 1/alpha_2(mu) = 1/alpha_EM(mu), s = alpha_EM / alpha_2
# So (1/alpha_2 - (3/5)*(5/3? No: 1/alpha_2 - 1/alpha_1)) ...
# Wait: alpha_1^{-1}(M_Z) = (3/5)*(1 - s)/alpha_EM, alpha_2^{-1}(M_Z) = s / alpha_EM.
# At M_U, alpha_1 = alpha_2 = alpha_U -> (3/5)*(1-s) - s = (alpha_EM / (2*pi)) * (b1 - b2) * (-ln(M_U/M_Z))? Wait check sign!
# alpha_i^{-1}(M_Z) = alpha_U^{-1} + (b_i / (2 pi)) ln(M_U / M_Z).
# So alpha_2^{-1}(M_Z) - alpha_1^{-1}(M_Z) = ((b2 - b1)/(2 pi)) ln(M_U / M_Z)
# => (s - (3/5)(1 - s)) * alpha_EM^{-1} = ((8 s - 3)/5) * alpha_EM^{-1} = ((b2 - b1)/(2 pi)) ln(M_U / M_Z).
# Since b2 - b1 = -109/15 < 0 and M_U > M_Z, we need 8 s - 3 < 0 => s < 3/8! Yes!
ln_MU_MZ = (2 * math.pi * alpha_EM_MZ_inv * (3 - 8 * 0.2076) / 5.0) / (b1_sm - b2_sm) # at SM 1-loop s = 0.2076
# Predict SM 1-loop s(M_Z) using alpha_EM^{-1}=127.951, alpha_s=0.1180:
# s / alpha_EM - 1/alpha_s = B * (3 - 8 s)/(5 alpha_EM) => s = (3*B + 5*alpha_EM/alpha_s)/(5 + 8*B) -> wait check!
# Wait: (3 - 8 s)/alpha_EM? Let's check:
# alpha_3^{-1} - alpha_2^{-1} = ((b3 - b2)/(2 pi)) ln(M_U / M_Z)
# alpha_2^{-1} - alpha_1^{-1} = ((b2 - b1)/(2 pi)) ln(M_U / M_Z)
# Ratio: (1/alpha_s - s/alpha_EM) / ((8 s - 3)/(5 alpha_EM)) = (b3 - b2)/(b2 - b1) = -B -> YES! Exact match to hostile-read eq 34!
s_SM_1loop = (3 * B_sm + 5 * (1.0 / (alpha_EM_MZ_inv * alpha_s_MZ))) / (5.0 + 8 * B_sm)
# Check what scale E has sin^2(E) = 15/64 = 0.234375 if starting from sin^2(M_Z) = 0.23122 vs starting from M_U = 10^13.7 GeV:
# Using alpha_U^{-1} fixed at unification of (alpha_1, alpha_2, s=3/8) with M_Z = 91.1876 GeV, ln(M_U/M_Z) from s(M_Z)=0.2076 ->
# At 1 loop with fixed alpha_U^{-1} = (s_SM / alpha_EM) - (b2/(2 pi)) ln(M_U/M_Z):
t_MU = (2 * math.pi * alpha_EM_MZ_inv * (3 - 8 * s_SM_1loop) / 5.0) / (b1_sm - b2_sm)
alpha_U_inv = alpha_EM_MZ_inv * (3.0/8.0) - (b1_sm + (3.0/5.0)*b2_sm) # wait check: 1/alpha_U = 1/alpha_2(M_Z) - (b2/(2pi))*t_MU
alpha_U_inv = s_SM_1loop * alpha_EM_MZ_inv - (b2_sm / (2 * math.pi)) * t_MU
# Along 1-loop SM running down from M_U (t = ln(E/M_U) <= 0), s(t) = 1 / (1 + (5/3) * alpha_1^{-1}(t) / alpha_2^{-1}(t)):
def s_1loop(t_from_MU):
    a1_inv = alpha_U_inv - (b1_sm / (2 * math.pi)) * t_from_MU
    a2_inv = alpha_U_inv - (b2_sm / (2 * math.pi)) * t_from_MU
    return a1_inv / (a1_inv + (5.0 / 3.0) * a2_inv) if False else (1.0 / (1.0 + (5.0 / 3.0) * (a1_inv / a2_inv)))

# Note at M_U (t=0), a1_inv = a2_inv = alpha_U_inv => s = 1/(1 + 5/3) = 3/8! Check!
assert abs(s_1loop(0.0) - 3/8) < 1e-12
assert abs(s_1loop(-t_MU) - s_SM_1loop) < 1e-6

# Find t where s_1loop(t) == 15/64 (0.234375):
lo, hi = -t_MU * 1.5, 0.0
for _ in range(100):
    mid = 0.5 * (lo + hi)
    if s_1loop(mid) < alpha_omega: lo = mid
    else: hi = mid
t_15_64 = 0.5 * (lo + hi)
# Also compute derivative d(sin^2)/d(ln E) at M_U (t=0) and at M_Z:
# At t=0: ds/dt = (5/8) * (3/8) * (b2 - b1) / (2 pi * alpha_U_inv) = (15/64) * (b2 - b1) / (2 pi * alpha_U_inv)
ds_dlnE_MU = (15.0 / 64.0) * (b2_sm - b1_sm) / (2 * math.pi * alpha_U_inv)

# Check half-angle picture: sin^2(lambda) = 3/8 -> lambda_U = arcsin(sqrt(3/8)) = 0.659058 rad (37.76 deg)
# Wait: compare lambda at M_Z (0.23122) vs lambda at alpha*omega (15/64):
lam_U = math.asin(math.sqrt(3.0 / 8.0))
lam_15_64 = math.asin(math.sqrt(15.0 / 64.0))
lam_MZ = math.asin(math.sqrt(sin2_MZ_repo))
# Check phi values where sin^2(lam(phi)) = omega(phi) = e^{2 phi}/(1 + e^{2 phi}) hits 0.23122 and 15/64:
phi_MZ = 0.5 * math.log(sin2_MZ_repo / (1.0 - sin2_MZ_repo))
phi_15_64 = 0.5 * math.log(alpha_omega / (1.0 - alpha_omega))

# Also note: at phi = 0 (symmetric point alpha=omega=1/2), sin^2 = 1/2, alpha*omega = 1/4 = 0.25.
# Notice alpha*omega at phi_0 = 15/64 = 0.234375 is NOT sin^2 lambda (which is 3/8 = 0.375), it is (1/4)(1 - sin^2 theta) = (15/16)/4!
print(f"Hinge at 3/8: theta={math.degrees(math.asin(sin_theta)):.3f} deg, phi={phi_0:.6f}, N={N_0:.6f}, sin^2(lam)=0.375, alpha*omega={alpha_omega:.6f}")
print(f"SM 1-loop from 3/8: s(M_Z)={s_SM_1loop:.5f} vs repo PDG {sin2_MZ_repo} (NO PDG JSON cache / no network), alpha_U_inv={alpha_U_inv:.3f}, ln(M_U/M_Z)={t_MU:.3f}")
print(f"ds/d(ln E) at M_U = {ds_dlnE_MU:.6f} = (15/64)*(b2-b1)/(2 pi alpha_U_inv)")
print(f"15/64 sits at t_from_MU = {t_15_64:.3f} (ratio to M_Z scale t_MU: {(-t_15_64)/t_MU:.4f}) on 1-loop curve; or phi = {phi_15_64:.6f} vs phi(0.23122) = {phi_MZ:.6f}")
print(f"Half-angle shifts from lam_U={math.degrees(lam_U):.3f} deg: d_lam(15/64)={math.degrees(lam_15_64-lam_U):.3f} deg, d_lam(0.23122)={math.degrees(lam_MZ-lam_U):.3f} deg")

res = {
    "pdg_source_status": "no_network_no_local_pdg_json_for_sin2_thetaW; using_repo_CRY402_and_batch3_0.23122_MSbar_MZ",
    "hinge_at_3_8": {
        "omega": omega, "alpha": alpha, "sin_theta": sin_theta, "phi": phi_0, "N": N_0,
        "sin2_lambda": sin2_lam, "alpha_omega": alpha_omega
    },
    "sm_copy1_fermion_betas": {"b1_per_gen": b1_per_gen, "b2_per_gen": b2_per_gen, "b3_per_gen": b3_per_gen},
    "sm_total_betas": {"b1": b1_sm, "b2": b2_sm, "b3": b3_sm, "b2_minus_b1": b2_sm - b1_sm},
    "sm_1loop_from_3_8": {
        "s_MZ_pred": s_SM_1loop, "repo_s_MZ": sin2_MZ_repo, "alpha_U_inv": alpha_U_inv,
        "ln_MU_over_MZ": t_MU, "ds_dlnE_at_MU": ds_dlnE_MU
    },
    "where_15_64_sits": {
        "ln_E_over_MU_on_1loop": t_15_64, "fraction_of_running_from_MU": (-t_15_64)/t_MU,
        "phi_for_omega_15_64": phi_15_64, "phi_for_omega_0.23122": phi_MZ
    },
    "half_angle_deg": {"lam_U": math.degrees(lam_U), "lam_15_64": math.degrees(lam_15_64), "lam_0.23122": math.degrees(lam_MZ)},
    "hinge_adds_slope_dynamics": False
}
with open(os.path.join(HERE, "results.json"), "w") as f:
    json.dump(res, f, indent=2)
print("O5 DONE")
