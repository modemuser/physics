"""Run 2106: SU(3)_c Chevalley Sign Proof (S_2) & Basis-Free v_8 U(1) Phase Resolution."""
import os
for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'NUMEXPR_NUM_THREADS'):
    os.environ[_v] = '1'
import sys, math, time, warnings
sys.dont_write_bytecode = True
warnings.filterwarnings('ignore')
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
if ROOT not in sys.path:
    sys.path.insert(0, ROOT)
import numpy as np, scipy.linalg as la
import sims.neu_lib as nl
from physics import e8
from sims.run2054.run import P0, Pc, P10_ORD, Pcp_IDX, H_UP_ALL, H_DN_ALL, B_RAW, canon_vecs, mk_m, eval_from_mats, score17
from sims.run2057.run import MT_POLE, NUFIT24, SIGMA17_PDG, _make_tier1_ctx
from sims.run2058.run import PHI_GOLD
from scripts.verify_0p_mass_identity import load_sm_1e16_boundary

t0 = time.time()
print("=== PRE-RUN PREDICTIONS ===")
print("P1: 6 gluons exist; unique g_c maps qu5/qd5 by +g_c and uc5/dc10 by -g_c; Chevalley signs align U5[c]->+-U5[0], D5[c]->+-D5[0] to <1e-14, with s_QU(c=2)[:3]=+-(1,1,-1) and SU(3)_c invariance <1e-13.")
print("P2: chi2 is invariant under overall v0->e^{ia}v0 (with v8->e^{ia}v8); raw_eigh=4.8037 comes purely from rel_phase=-0.1141rad (theta=173.46 deg) near the 1-deg sweep min (~173-174 deg).")
print("P3: At rho, 1-deg sweep min drops to ~4.3-4.5 around 173-174 deg; W^6 closes on L0 and basis-free operators yield phase candidates near 173-180 deg.")

B0s, Msss, ts = _make_tier1_ctx()
tgt16, g16, _, _ = load_sm_1e16_boundary(1e16, 0.1180, MT_POLE)
g1, g2, g3 = g16[:3]; a1, a2, a3 = g1**2/(4*math.pi), g2**2/(4*math.pi), g3**2/(4*math.pi)
delta = (g2**2 + g3**2)/8.0; wd_g, wl_g = 3.0*(a3 + a1/15.0), 2.0*(a2 + 3.0*a1/20.0)
WD, WL = wd_g/(wd_g + wl_g), wl_g/(wd_g + wl_g); B, Phi = 10.0/math.cos(delta), math.pi/2.0 + delta
RHO = (0.5 + math.sqrt(23.0/108.0))**(1.0/3.0) + (0.5 - math.sqrt(23.0/108.0))**(1.0/3.0)
for _ in range(4): RHO -= (RHO**3 - RHO - 1.0)/(3.0*RHO**2 - 1.0)
LAM38 = nl.LAM38

def setup_lam(lam):
    c25 = (lam**6)/B
    B0_m, Mss_m = B0s['38'] + c25*B0s['25'], Msss['38'] + c25*Msss['25']
    Me = -B0_m @ la.inv(Mss_m) @ B0_m.conj().T
    U_sv, sv, _ = la.svd(Me)
    G20i = (U_sv * (1.0/np.maximum(sv, 1e-120)**2)) @ U_sv.conj().T
    G10 = la.pinvh(0.5*(G20i[:10, :10] + G20i[:10, :10].conj().T)); _, U10_raw = np.linalg.eigh(0.5*(G10 + G10.conj().T))
    Gnu = la.inv(G20i[np.ix_(Pcp_IDX, Pcp_IDX)]); evn, Unu = np.linalg.eigh(0.5*(Gnu + Gnu.conj().T))
    M2 = B**lam; M1 = (PHI_GOLD**2)*(M2**2)
    return dict(lam=lam, c25=c25, M1=M1, M2=M2, B0=B0_m, Me=Me, U10_raw=U10_raw, U10=canon_vecs(U10_raw), Unu=Unu, r21=float((evn[1]-evn[0])/max(1e-30, evn[2]-evn[0])))

def eval_vecs(ctx, v0, v8, theta_rad=math.pi):
    M1, M2, c25 = ctx['M1'], ctx['M2'], ctx['c25']
    vd = v0 + (np.exp(1j*theta_rad)/M1)*v8; vd /= la.norm(vd)
    U5 = np.tensordot(np.conj(v0), ts['TU'], (0, 0)); U_sch = U5[:3, 3:5] @ la.inv(U5[3:5, 3:5]) @ U5[3:5, :3]
    xi_u = float(la.svdvals(U_sch)[0]/abs(U_sch[2, 2]))
    D5, L5 = np.tensordot(vd, ts['TD'], (0, 0)), np.tensordot(v0, ts['TL'], (0, 0))
    D_sch, L_sch = D5[:3, 3:] @ la.pinv(D5[3:, 3:]) @ D5[3:, :3], L5[:3, 3:] @ la.pinv(L5[3:, 3:]) @ L5[3:, :3]
    s10, sdc = np.array([1.0/M1, 1.0/M2, 1.0]), np.array([c25, 1.0/B, B])
    Uc = (s10[:, None]*s10[None, :])*(U5[:3, :3] - xi_u*np.exp(-1j*Phi)*U_sch)
    Dc = (s10[:, None]*sdc[None, :])*(D5[:3, :3] - np.exp(1j*WD*Phi)*D_sch)
    Lc = s10[:, None]*(L5[:3, :3] - np.exp(1j*WL*Phi)*L_sch)
    _, f16, pr16, dck, _ = eval_from_mats(Uc, Dc, Lc, ctx['Unu'], ctx['r21'], tgt16, math.pi)
    dt = math.log(dck/NUFIT24['d_ckm']) if dck > 5.0 else -5.0 - (5.0 - dck)/50.0
    pulls = np.append(np.log(np.maximum(pr16/tgt16, 1e-12))/SIGMA17_PDG[:16], dt/SIGMA17_PDG[16])
    return float(np.sum(pulls**2)), score17(f16, dck, NUFIT24['d_ckm'])[0]

print("\n=== PART A: EXACT SU(3)_c CHEVALLEY GLUON-TRANSPORT PROOF ===")
c38 = setup_lam(LAM38)
v0_38, v8_38 = c38['U10'][:, 0], c38['U10'][:, 8]
vd_38 = (v0_38 + (-1.0/c38['M1'])*v8_38); vd_38 /= la.norm(vd_38)
gluons = [r for r in nl.R_LIST if nl.TL[r].kind == 'gluon']
print(f"Gluon count in R_LIST: {len(gluons)}")
qu5 = [nl.get_pl(nl.d8['QUc'][c], Pc + list(P0)) for c in range(3)]
uc5 = [nl.get_pl(nl.d8['UCc'][c], Pc + list(P0)) for c in range(3)]
qd5 = [nl.get_pl(nl.d8['QDc'][c], Pc + list(P0)) for c in range(3)]
dc10 = [nl.get_pl(nl.d8['DCc'][c], P10_ORD) for c in range(3)]
Hu, Hd = (B_RAW['25'] - (1.0/3.0)*B_RAW['18']).conj(), (B_RAW['38'] + (1.0/8.0)*B_RAW['25']).conj()
U5s = [mk_m(Hu, qu5[c], uc5[c], H_UP_ALL, v0_38, 'N_sym') for c in range(3)]
D5s = [mk_m(Hd, qd5[c], dc10[c], H_DN_ALL, vd_38, 'N_sym', None, qu5[c]) for c in range(3)]
s10, sdc = np.array([1.0/c38['M1'], 1.0/c38['M2'], 1.0]), np.array([c38['c25'], 1.0/B, B])
Uc_tr, Dc_tr = [], []
for c in range(3):
    U_sch_c = U5s[c][:3, 3:5] @ la.inv(U5s[c][3:5, 3:5]) @ U5s[c][3:5, :3]
    Uc_c = (s10[:, None]*s10[None, :])*(U5s[c][:3, :3] - float(la.svdvals(U_sch_c)[0]/abs(U_sch_c[2, 2]))*np.exp(-1j*Phi)*U_sch_c)
    D_sch_c = D5s[c][:3, 3:] @ la.pinv(D5s[c][3:, 3:]) @ D5s[c][3:, :3]
    Dc_c = (s10[:, None]*sdc[None, :])*(D5s[c][:3, :3] - np.exp(1j*WD*Phi)*D_sch_c)
    if c == 0: Uc_tr.append(Uc_c); Dc_tr.append(Dc_c); continue
    gc = [g for g in gluons if all(qu5[c][i] == nl.add(qu5[0][i], g) for i in range(5))][0]; mgc = e8.neg(gc)
    s_QU = np.array([nl.eps(gc, qu5[0][i]) for i in range(5)], float)
    s_UC = np.array([nl.eps(mgc, uc5[0][j]) for j in range(5)], float)
    s_QD = np.array([nl.eps(gc, qd5[0][i]) for i in range(5)], float)
    s_DC = np.array([nl.eps(mgc, dc10[0][j]) for j in range(10)], float)
    U_al, D_al = np.diag(s_QU) @ U5s[c] @ np.diag(s_UC), np.diag(s_QD) @ D5s[c] @ np.diag(s_DC)
    su = 1.0 if la.norm(U_al - U5s[0]) < la.norm(U_al + U5s[0]) else -1.0
    sd = 1.0 if la.norm(D_al - D5s[0]) < la.norm(D_al + D5s[0]) else -1.0
    print(f"c={c}: g_c={gc}, qd5==+g_c:{all(qd5[c][i]==nl.add(qd5[0][i],gc) for i in range(5))}, uc5==-g_c:{all(uc5[c][j]==nl.sub(uc5[0][j],gc) for j in range(5))}, dc10==-g_c:{all(dc10[c][j]==nl.sub(dc10[0][j],gc) for j in range(10))}")
    print(f"  s_QU={s_QU.astype(int).tolist()}, s_UC={s_UC.astype(int).tolist()}, s_QD={s_QD.astype(int).tolist()}, s_DC={s_DC.astype(int).tolist()}")
    print(f"  ||U_al-({su:+.0f})U0||_F={la.norm(U_al-su*U5s[0]):.2e}, ||D_al-({sd:+.0f})D0||_F={la.norm(D_al-sd*D5s[0]):.2e}")
    Uc_tr.append(su*np.diag(s_QU[:3]) @ Uc_c @ np.diag(s_UC[:3]))
    Dc_tr.append(sd*np.diag(s_QD[:3]) @ Dc_c @ np.diag(s_DC[:3]))

GU0, GD0 = Uc_tr[0] @ Uc_tr[0].conj().T, Dc_tr[0] @ Dc_tr[0].conj().T
GU_sum, GD_sum = sum(U @ U.conj().T for U in Uc_tr)/3.0, sum(D @ D.conj().T for D in Dc_tr)/3.0
rng = np.random.default_rng(2106); Q_u, R_u = np.linalg.qr(rng.normal(size=(3, 3)) + 1j*rng.normal(size=(3, 3)))
V_su3 = Q_u @ np.diag(np.conj(np.diag(R_u))/np.abs(np.diag(R_u))); V_su3 /= np.linalg.det(V_su3)**(1.0/3.0)
GU_rot = sum((sum(V_su3[c, b]*Uc_tr[b] for b in range(3))) @ (sum(V_su3[c, b]*Uc_tr[b] for b in range(3))).conj().T for c in range(3))/3.0
GD_rot = sum((sum(V_su3[c, b]*Dc_tr[b] for b in range(3))) @ (sum(V_su3[c, b]*Dc_tr[b] for b in range(3))).conj().T for c in range(3))/3.0
print(f"Transported diffs: ||Uc1-Uc0||={la.norm(Uc_tr[1]-Uc_tr[0]):.2e}, ||Uc2-Uc0||={la.norm(Uc_tr[2]-Uc_tr[0]):.2e}, ||Dc1-Dc0||={la.norm(Dc_tr[1]-Dc_tr[0]):.2e}, ||Dc2-Dc0||={la.norm(Dc_tr[2]-Dc_tr[0]):.2e}")
print(f"sum_c/3 vs c0: ||GU_sum-GU0||={la.norm(GU_sum-GU0):.2e}, ||GD_sum-GD0||={la.norm(GD_sum-GD0):.2e}; SU(3) rot: ||GU_rot-GU0||={la.norm(GU_rot-GU0):.2e}, ||GD_rot-GD0||={la.norm(GD_rot-GD0):.2e}")

print("\n=== PART B: RAW_EIGH AUDIT, 1-DEG SWEEP & BASIS-FREE PHASE CANDIDATES ===")
crho = setup_lam(RHO); v0r, v8r = crho['U10'][:, 0], crho['U10'][:, 8]
v0r_raw, v8r_raw = c38['U10_raw'][:, 0], c38['U10_raw'][:, 8]
i0, i8 = int(np.argmax(np.abs(v0r_raw))), int(np.argmax(np.abs(v8r_raw)))
a0_raw, a8_raw = float(np.angle(v0r_raw[i0])), float(np.angle(v8r_raw[i8]))
print(f"raw_eigh: arg(v0[{i0}])={a0_raw:+.6f} rad ({math.degrees(a0_raw):+.2f} deg), arg(v8[{i8}])={a8_raw:+.6f} rad ({math.degrees(a8_raw):+.2f} deg)")
print(f"  chi2(canon)={eval_vecs(c38,v0_38,v8_38,math.pi)[0]:.6f}, chi2(raw_eigh)={eval_vecs(c38,v0r_raw,v8r_raw,math.pi)[0]:.6f}, chi2(theta=180+(a8-a0)={math.degrees(math.pi+a8_raw-a0_raw):.2f}deg)={eval_vecs(c38,v0_38,v8_38,math.pi+a8_raw-a0_raw)[0]:.6f}")
print(f"  overall (v0,v8)->e^{{ia}}(v0,v8) chi2s: {[round(eval_vecs(c38,np.exp(1j*a)*v0_38,np.exp(1j*a)*v8_38,math.pi)[0],6) for a in (0.0, a0_raw, 1.234)]}")
print(f"  v0->e^{{ia}}v0 (v8 fixed) a=(0, a0_raw, a0-a8): {[round(eval_vecs(c38,np.exp(1j*a)*v0_38,v8_38,math.pi)[0],6) for a in (0.0, a0_raw, a0_raw-a8_raw)]}")
for lbl, ctx in (('lam38', c38), ('rho', crho)):
    v0, v8 = ctx['U10'][:, 0], ctx['U10'][:, 8]; th_deg = np.arange(150, 211, 1)
    sw = [eval_vecs(ctx, v0, v8, math.radians(d)) for d in th_deg]; im = int(np.argmin([x[0] for x in sw]))
    print(f"1-deg sweep [{lbl}]: min chi2={sw[im][0]:.6f} (max17={sw[im][1]:.5f}x) @ {th_deg[im]} deg | 170deg={sw[20][0]:.6f}, 180deg={sw[30][0]:.6f}")

L0_L = [nl.L0[p] for p in nl.PAIRS]; L0_set = set(L0_L)
def pw_mat(k):
    Wk = np.linalg.matrix_power(nl.d8['W'], k); P = np.zeros((10, 10), float); hits = 0
    for i, r in enumerate(L0_L):
        rn = tuple(int(round(x)) for x in (Wk @ np.array(r, float)))
        if rn in L0_set: hits += 1; P[L0_L.index(rn), i] = 1.0
    return hits == 10, hits, P
D5_0, D5_8 = np.tensordot(v0_38, ts['TD'], (0, 0)), np.tensordot(v8_38, ts['TD'], (0, 0))
L5_0, L5_8 = np.tensordot(v0_38, ts['TL'], (0, 0)), np.tensordot(v8_38, ts['TL'], (0, 0))
U5_0, U5_8 = np.tensordot(np.conj(v0_38), ts['TU'], (0, 0)), np.tensordot(np.conj(v8_38), ts['TU'], (0, 0))
Dc_0 = (s10[:, None]*sdc[None, :])*(D5_0[:3, :3] - np.exp(1j*WD*Phi)*(D5_0[:3, 3:] @ la.pinv(D5_0[3:, 3:]) @ D5_0[3:, :3]))
Dc_8 = (s10[:, None]*sdc[None, :])*(D5_8[:3, :3] - np.exp(1j*WD*Phi)*(D5_8[:3, 3:] @ la.pinv(D5_8[3:, 3:]) @ D5_8[3:, :3]))
m_L0 = np.array([nl.DIST[nl.mir_of(r, 'max_place')] for r in L0_L], float)
B0_L0, Me_L0 = c38['B0'][:10, :], c38['Me'][:10, :10]
cands = []
for k in (6, 3, 1):
    ok, hits, Pk = pw_mat(k); print(f"W^{k} closes on L0: {ok} ({hits}/10)")
    cands.append((f"P_W^{k}({'closed' if ok else f'{hits}/10'})", complex(np.vdot(v0_38, Pk @ v8_38)), False))
cands += [("Tr(D3^H D3)", complex(np.vdot(D5_0[:3, :3], D5_8[:3, :3])), False), ("Tr(D5^H D5)", complex(np.vdot(D5_0, D5_8)), False),
          ("Tr(Dc^H Dc)", complex(np.vdot(Dc_0, Dc_8)), False), ("Tr(U3*^H U3*)", complex(np.vdot(U5_0[:3, :3], U5_8[:3, :3])), True),
          ("Tr(L3^H L3)", complex(np.vdot(L5_0[:3, :3], L5_8[:3, :3])), False), ("Tr(L5^H L5)", complex(np.vdot(L5_0, L5_8)), False),
          ("B0_L0 B0_L0^H", complex(np.vdot(v0_38, (B0_L0 @ B0_L0.conj().T) @ v8_38)), False), ("diag(D(m_L0))", complex(np.vdot(v0_38, m_L0*v8_38)), False),
          ("Me_L0 Me_L0^H", complex(np.vdot(v0_38, (Me_L0 @ Me_L0.conj().T) @ v8_38)), False), ("(Me Me^H)_L0", complex(np.vdot(v0_38, (c38['Me'] @ c38['Me'].conj().T)[:10, :10] @ v8_38)), False)]
print(f"{'Operator':<18s} | {'|z_op|':>9s} | {'arg(deg)':>8s} | {'th+(deg)':>8s} | {'c2+(38)':>8s} | {'c2+(rho)':>8s} | {'th-(deg)':>8s} | {'c2-(38)':>8s} | {'c2-(rho)':>8s}")
for name, z, is_conj in cands:
    if abs(z) <= 1e-8: print(f"{name:<18s} | {abs(z):9.2e} | {'--':>8s} | {'--':>8s} | {'--':>8s} | {'--':>8s} | {'--':>8s} | {'--':>8s} | {'--':>8s}"); continue
    sh = np.angle(z) if is_conj else -np.angle(z); th_p, th_m = sh % (2*math.pi), (sh + math.pi) % (2*math.pi)
    print(f"{name:<18s} | {abs(z):9.3e} | {math.degrees(np.angle(z)):+8.2f} | {math.degrees(th_p):8.2f} | {eval_vecs(c38,v0_38,v8_38,th_p)[0]:8.4f} | {eval_vecs(crho,v0r,v8r,th_p)[0]:8.4f} | {math.degrees(th_m):8.2f} | {eval_vecs(c38,v0_38,v8_38,th_m)[0]:8.4f} | {eval_vecs(crho,v0r,v8r,th_m)[0]:8.4f}")
print(f"\nElapsed: {time.time() - t0:.2f}s")
