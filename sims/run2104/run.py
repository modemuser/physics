"""Run 2104: Track 3B-2 — Asymptotic E_infty Pisot rho vs lam38, and T38^6/W^6/Phi5 anatomy."""
import os
for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS',
           'VECLIB_MAXIMUM_THREADS', 'NUMEXPR_NUM_THREADS'):
    os.environ[_v] = '1'
import sys, math, time, warnings
sys.dont_write_bytecode = True
warnings.filterwarnings('ignore')

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
if ROOT not in sys.path:
    sys.path.insert(0, ROOT)

import numpy as np
import scipy.linalg as la
import sims.neu_lib as nl
from sims.run2054.run import (
    NAMES17, P0, Pc, Pcp, CROSS, P10_ORD, eval_from_mats, neu_solve_from_basis, score17,
)
from sims.run2057.run import NUFIT24, SIGMA17_PDG, _make_tier1_ctx
from sims.run2058.run import PHI_GOLD
from scripts.verify_0p_mass_identity import evaluate_0p, load_sm_1e16_boundary, compute_e8_phase_ratio

t0 = time.time()
B0s, Msss, ts = _make_tier1_ctx()
e8_ph = compute_e8_phase_ratio()
tgt16, g16, _, _ = load_sm_1e16_boundary(1e16, 0.1180, 172.57)
g1, g2, g3 = g16[:3]
a1, a2, a3 = g1**2 / (4 * math.pi), g2**2 / (4 * math.pi), g3**2 / (4 * math.pi)
delta = (g2**2 + g3**2) / 8.0
wd_g, wl_g = 3.0 * (a3 + a1 / 15.0), 2.0 * (a2 + 3.0 * a1 / 20.0)
WD, WL = wd_g / (wd_g + wl_g), wl_g / (wd_g + wl_g)
B = 10.0 / math.cos(delta)
Phi = math.pi / 2.0 + delta

def salem_exact(n):
    x = 1.3247179572447460 if n > 38 else nl._salem(n)
    for _ in range(12):
        xp = x**(2 - n)
        f = x**3 - x - 1.0 + (x**3 + x**2 - 1.0) * xp
        df = 3*x**2 - 1.0 + ((5-n)*x**3 + (4-n)*x**2 - (2-n)) * (xp / x)
        x -= f / df
    return float(x)

RHO = (0.5 + math.sqrt(23.0 / 108.0))**(1.0 / 3.0) + (0.5 - math.sqrt(23.0 / 108.0))**(1.0 / 3.0)
for _ in range(4):
    RHO -= (RHO**3 - RHO - 1.0) / (3.0 * RHO**2 - 1.0)
LAM38 = salem_exact(38)
assert abs(LAM38 - nl.LAM38) < 1e-13

_NEU_CACHE = {}
def eval_lam(lam_m2, lam_c25):
    c25 = (lam_c25**6) / B
    key = round(c25, 14)
    if key not in _NEU_CACHE:
        _NEU_CACHE[key] = neu_solve_from_basis(B0s, Msss, {'38': 1.0, '25': c25})
    U10, Unu, r21, _ = _NEU_CACHE[key]
    v0, v8 = U10[:, 0], U10[:, 8]
    U5 = np.tensordot(np.conj(v0), ts['TU'], (0, 0))
    U_sch = U5[:3, 3:5] @ la.inv(U5[3:5, 3:5]) @ U5[3:5, :3]
    xi_u = float(la.svdvals(U_sch)[0] / abs(U_sch[2, 2]))
    M2 = B**lam_m2
    M1 = (PHI_GOLD**2) * (M2**2)
    vd = v0 + (-1.0 / M1) * v8
    vd /= la.norm(vd)
    D5, L5 = np.tensordot(vd, ts['TD'], (0, 0)), np.tensordot(v0, ts['TL'], (0, 0))
    D_sch = D5[:3, 3:] @ la.pinv(D5[3:, 3:]) @ D5[3:, :3]
    L_sch = L5[:3, 3:] @ la.pinv(L5[3:, 3:]) @ L5[3:, :3]
    s10, sdc = np.array([1.0/M1, 1.0/M2, 1.0]), np.array([c25, 1.0/B, B])
    Uc = (s10[:, None] * s10[None, :]) * (U5[:3, :3] - xi_u * np.exp(-1j * Phi) * U_sch)
    Dc = (s10[:, None] * sdc[None, :]) * (D5[:3, :3] - np.exp(1j * WD * Phi) * D_sch)
    Lc = s10[:, None] * (L5[:3, :3] - np.exp(1j * WL * Phi) * L_sch)
    _, f16, pr16, dck, _ = eval_from_mats(Uc, Dc, Lc, Unu, r21, tgt16, math.pi)
    m17, _ = score17(f16, dck, NUFIT24['d_ckm'])
    dt = math.log(dck / NUFIT24['d_ckm']) if dck > 5.0 else -5.0 - (5.0 - dck) / 50.0
    pulls = np.append(np.log(np.maximum(pr16 / tgt16, 1e-12)) / SIGMA17_PDG[:16], dt / SIGMA17_PDG[16])
    return float(np.sum(pulls**2)), m17, pulls

c2_ref, m17_ref, *_ = evaluate_0p(delta, B0s, Msss, ts, g16, tgt16, e8_ph, 'Gauge-1.389')
c2_chk, m17_chk, _ = eval_lam(nl._salem(38), nl.LAM38)
assert abs(c2_ref - c2_chk) < 1e-12 and abs(m17_ref - m17_chk) < 1e-12

print("=== PRE-RUN PREDICTIONS ===")
print("P1: At delta=(g2^2+g3^2)/8, lam38 gives chi2~7.376, max17~1.016x; rho shift (+2.85e-5) keeps chi2 within ~0.5 while n<=30 degrades noticeably.")
print("P2: ln(M1)/ln(M2)~2.3152 sits near 1+lam18 (2.3283) via phi=2*cos(pi/5) in Phi_5; W^6 preserves color and acts as 5-cycles mixing Pcp/CROSS/P0.")

print("\n=== TEST 1: ASYMPTOTIC E_INFTY PISOT CONSTANT RHO VS LAMBDA_N ===")
print(f"rho = {RHO:.16f}, rho^3-rho-1 = {RHO**3-RHO-1:.2e}, rho^6-(rho^2+2rho+1) = {RHO**6-(RHO**2+2*RHO+1):.2e}")
print(f"lam38 = {LAM38:.16f}, lam38 - rho = {LAM38 - RHO:+.6e}")
ns = [13, 18, 25, 30, 34, 38, 42, 50, 60, 'inf']
print(f"{'n':>4s} | {'lam_n':>16s} | {'lam_n - rho':>13s} | {'chi2_A':>9s} | {'max17_A':>8s} | {'chi2_B(M2)':>10s} | {'chi2_C(c25)':>11s}")
res = {}
for n in ns:
    lam = RHO if n == 'inf' else salem_exact(n)
    cA, mA, pA = eval_lam(lam, lam)
    cB, _, _ = eval_lam(lam, LAM38)
    cC, _, _ = eval_lam(LAM38, lam)
    res[n] = (lam, cA, mA, pA, cB, cC)
    print(f"{str(n):>4s} | {lam:16.13f} | {lam-RHO:+13.6e} | {cA:9.4f} | {mA:7.4f}x | {cB:10.4f} | {cC:11.4f}")
wp38 = int(np.argmax(np.abs(res[38][3]))); wpinf = int(np.argmax(np.abs(res['inf'][3])))
print(f"Worst pull @38: {NAMES17[wp38]} ({res[38][3][wp38]:+.3f}s); @inf(rho): {NAMES17[wpinf]} ({res['inf'][3][wpinf]:+.3f}s)")
print(f"Delta chi2 (inf - 38): A={res['inf'][1]-res[38][1]:+.4f}, B={res['inf'][4]-res[38][1]:+.4f}, C={res['inf'][5]-res[38][1]:+.4f}")
for idx in (4, 5, 0, 1, 2, 3, 8, 9, 10, 15):
    print(f"  pull[{NAMES17[idx]:<6s}]: 38={res[38][3][idx]:+.3f}s, rho={res['inf'][3][idx]:+.3f}s, diff={res['inf'][3][idx]-res[38][3][idx]:+.4f}s")

print("\n=== TEST 2: T38^6 / W^6 / PHI_5 ALGEBRAIC & ORBIT ANATOMY ===")
lam18 = salem_exact(18)
M2 = B**LAM38
M1 = (PHI_GOLD**2) * (M2**2)
p_m1 = math.log(M1) / math.log(M2)
print(f"B={B:.8f}, ln(B)={math.log(B):.8f}, M2={M2:.6f}, M1={M1:.4f}, c25={LAM38**6/B:.8f}")
print(f"ln(s10) = ({-math.log(M1):.6f}, {-math.log(M2):.6f}, 0.000000)")
print(f"ln(sdc) = ({6*math.log(LAM38)-math.log(B):.6f}, {-math.log(B):.6f}, {+math.log(B):.6f})")
print(f"ln(M1)/ln(M2) = 2 + 2*ln(phi)/(lam38*ln(B)) = {p_m1:.8f} (at rho: {2+2*math.log(PHI_GOLD)/(RHO*math.log(B)):.8f})")
print(f"Compare: 1+lam18 = {1+lam18:.8f} (diff={p_m1-(1+lam18):+.6f}), 2+1/3 = {7/3:.8f} (diff={p_m1-7/3:+.6f}), 1+rho = {1+RHO:.8f}")
print(f"phi = 2*cos(pi/5) = {PHI_GOLD:.8f}, 2*ln(phi) = {2*math.log(PHI_GOLD):.8f}, lam38*ln(B) = {LAM38*math.log(B):.8f}")
print(f"E18 place mirrors: {nl.PMIR}  (g1='1' -> 18, g2='2' -> 13, g3='3' -> 9, X -> 25, 4 -> 38)")
C38, T38, _ = nl.ops['pockets'][38]
T38_6 = np.linalg.matrix_power(T38, 6)
ev6 = np.linalg.eigvals(T38_6)
n_phi5 = sum(abs(e**2 + e - 1) < 1e-6 or abs(e**2 - e - 1) < 1e-6 for e in ev6)
n_c5 = sum(abs(e**5 - 1) < 1e-6 and abs(e - 1) > 1e-6 for e in ev6)
print(f"T38^6 spectrum: max_real={max(ev6.real):.6f} (lam38^6={LAM38**6:.6f}), min_real={min(ev6.real):.6f}, Phi_5 roots(e^5=1,e!=1)={n_c5}, golden(e^2+-e-1=0)={n_phi5}")

d8 = nl.d8; W = d8['W']; W6 = np.linalg.matrix_power(W, 6)
def act_w6(r): return tuple(int(round(x)) for x in (W6 @ np.array(r, float)))
gluons = [r for r in d8['ROOTS'] if d8['TL'][r].kind == 'gluon']
print(f"W^6 fixed gluons: {sum(act_w6(r)==r for r in gluons)}/{len(gluons)}; total fixed in 240: {sum(act_w6(r)==r for r in d8['ROOTS'])}")
def show_w6(name, roots, opp=False):
    seen, orbs = set(), []
    rset = set(roots)
    for r in roots:
        if r in seen: continue
        orb, cur = [], r
        while cur not in seen:
            seen.add(cur); rr = nl.e8.neg(cur) if opp else cur
            orb.append(f"{d8['places'][rr]}{'(4/5)' if any(p in ('4','X') for p in d8['places'][rr]) else '(g)'}")
            cur = act_w6(cur)
        orbs.append(f"len={len(orb)}(in_set={all(act_w6(x) in rset for x in roots)}): " + " -> ".join(orb))
    print(f"  {name:<10s}: " + " | ".join(orbs))

for c in range(3):
    show_w6(f"QUc[{c}]", nl.get_pl(d8['QUc'][c], Pc + list(P0)))
    show_w6(f"UCc[{c}]", nl.get_pl(d8['UCc'][c], Pc + list(P0)), opp=True)
    show_w6(f"DCc[{c}]", nl.get_pl(d8['DCc'][c], P10_ORD), opp=True)
show_w6("EC", nl.get_pl(d8['EC'], Pc + list(P0)))
show_w6("LM", nl.get_pl(d8['LM'], P10_ORD), opp=True)
print(f"Elapsed: {time.time()-t0:.2f}s")
