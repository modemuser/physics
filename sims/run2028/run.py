import sys; sys.dont_write_bytecode = True
import os, json, time, itertools, re
from collections import deque
import numpy as np, sympy as sp, mpmath as mp
from sympy import Matrix, Poly, Symbol

mp.mp.dps = 70; T0 = time.time()
HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(os.path.dirname(HERE))
if ROOT not in sys.path: sys.path.insert(0, ROOT)
exec(compile(open(os.path.join(ROOT, 'sims/run1968/run.py')).read().split("say('Run 1968.")[0], 'p1968', 'exec'), globals())
import physics.e8 as e8, physics.tick as tick, physics.spacetime as spacetime

C8, R_LIST = Matrix(e8.CARTAN.tolist()), list(e8.ROOTS); R_IDX = {r: i for i, r in enumerate(R_LIST)}
x_s, t_s, u_s = Symbol('x'), Symbol('t'), Symbol('u'); U0_MP = 2 * mp.cos(mp.pi / 30)
MIN_T, MIN_U = Poly(t_s**4+t_s**3-4*t_s**2-4*t_s+1, t_s, domain='QQ'), Poly(u_s**8-7*u_s**6+14*u_s**4-8*u_s**2+1, u_s, domain='QQ')
red_t, red_u = lambda e: sp.rem(Poly(sp.expand(e), t_s, domain='QQ'), MIN_T).as_expr(), lambda e: sp.rem(Poly(sp.expand(e), u_s, domain='QQ'), MIN_U).as_expr()
def u_mp(expr):
    p, s = Poly(red_u(expr), u_s, domain='QQ'), mp.mpf(0)
    for k in range(7, -1, -1): c = p.nth(k); s = s * U0_MP + mp.mpf(int(c.p)) / mp.mpf(int(c.q))
    return s
refl = lambda C, i0: (lambda M: (M.__setitem__((i0, slice(None)), M[i0, :] - C[i0, :]), M)[1])(sp.eye(C.shape[0]))
def cox(C, o1b):
    M = sp.eye(C.shape[0])
    for i in o1b: M = refl(C, i - 1) * M
    return M
std_ord = lambda N: [i for i in (4, 2, 3, 5, 1, 6, 7, 8) if i <= N] + list(range(9, N + 1))
def bip_ord(N):
    col = {4: 0, 2: 1, 3: 1, 5: 1, 1: 0}
    for i in range(6, N + 1): col[i] = 1 - col[i - 1]
    return [i for i in range(1, N + 1) if col[i] == 1] + [i for i in range(1, N + 1) if col[i] == 0]
chi38, _ = sp.div(Poly(x_s**36*(x_s**3-x_s-1) + x_s**3+x_s**2-1, x_s), Poly(x_s-1, x_s), x_s)
SAL38_P = next(Poly(f, x_s) for f, _ in sp.factor_list(chi38.as_expr())[1] if any(abs(abs(complex(r))-1) > 1e-9 for r in Poly(f, x_s).nroots(n=20)))
SAL38_C = [mp.mpf(int(c)) for c in SAL38_P.all_coeffs()]
LAM38 = mp.findroot(lambda z: mp.polyval(SAL38_C, z), max(float(r.as_real_imag()[0]) for r in SAL38_P.nroots(n=20) if abs(sp.im(r)) < 1e-18), tol=mp.mpf('1e-65'))
t1_u, sig_u = u_s**2 - 2, lambda e: red_u(e**7 - 7*e**5 + 14*e**3 - 7*e)
TM_U = {1: t1_u, 7: sig_u(t1_u), 11: sig_u(sig_u(t1_u)), 13: sig_u(sig_u(sig_u(t1_u)))}
SM_U = {1: -u_s**7+7*u_s**5-13*u_s**3+4*u_s, 7: u_s, 11: u_s**7-7*u_s**5+14*u_s**3-7*u_s, 13: 2*u_s**7-13*u_s**5+22*u_s**3-7*u_s}
inv_dt = sp.invert(Poly(4*t_s**3+3*t_s**2-8*t_s-4, t_s, domain='QQ'), MIN_T, domain='QQ').as_expr()
CT_EX = [red_t((t_s**3+t_s**2-4*t_s-4)*inv_dt), red_t((t_s**2+t_s-4)*inv_dt), red_t((t_s+1)*inv_dt), red_t(inv_dt)]
def pocket(N, part, ofn):
    CN = Matrix(spacetime.cartan(N)); MN, Mp = cox(CN, ofn(N)), sp.zeros(N, N)
    for c in Poly(sp.cyclotomic_poly(part, x_s), x_s, domain='QQ').all_coeffs(): Mp = Mp * MN + c * sp.eye(N)
    B = Matrix.vstack(*[(v * sp.ilcm(*[sp.fraction(e)[1] for e in v])).T for v in Mp.nullspace()])
    return CN, MN, B.T * (B * CN * B.T).inv() * B * CN
def build_ops(ord_name):
    ofn = std_ord if ord_name == 'standard' else bip_ord
    c8 = cox(C8, ofn(8)); c8i = c8.inv(); J8 = c8 + c8i; I8 = sp.eye(8); K8 = 5*I8 + 4*J8 + 2*J8*J8; K8i = (-K8**3 + 34*K8**2 - 336*K8 + 1294*I8) / sp.Integer(1711)
    Jpws, J_mat = [I8, J8, J8*J8, J8*J8*J8], sp.zeros(8, 8)
    for m in (1, 7, 11, 13):
        Pim = sum((red_u(CT_EX[k].subs(t_s, TM_U[m])) * Jpws[k] for k in range(4)), sp.zeros(8, 8)).applyfunc(red_u)
        J_mat = (J_mat + red_u(sp.invert(Poly(SM_U[m], u_s, domain='QQ'), MIN_U).as_expr()) * (c8 - c8i) * Pim).applyfunc(red_u)
    CN13, M13, PR13 = pocket(13, 8, ofn); CN18, _, PR18 = pocket(18, 12, ofn)
    C38_mp, T38_mp = mp.matrix(spacetime.cartan(38)), mp.matrix(cox(Matrix(spacetime.cartan(38)), ofn(38)).tolist())
    def ev38(lv):
        M = T38_mp - lv*mp.eye(38); idx = [i for i in range(38) if i != 8]; sol = mp.lu_solve(mp.matrix([[M[r,c] for c in idx] for r in idx]), mp.matrix([M[r,8] for r in idx]))
        v = mp.zeros(38, 1); v[8,0] = mp.mpf(-1)
        for k, c in enumerate(idx): v[c,0] = sol[k,0]
        return v
    vp = ev38(LAM38); vm = ev38(1/LAM38); vm = vm / (vp.T * C38_mp * vm)[0,0]; kpb, kmb = [(C38_mp*vm)[i,0] for i in range(8)], [(C38_mp*vp)[i,0] for i in range(8)]
    kp_mp, km_mp = {r: sum(r[i]*kpb[i] for i in range(8)) for r in R_LIST}, {r: sum(r[i]*kmb[i] for i in range(8)) for r in R_LIST}
    Q13, Q13_J13, Q18 = (CN13*PR13)[:8,:8], (CN13*M13*M13*PR13)[:8,:8], (CN18*PR18)[:8,:8]
    to_mp = lambda M: mp.matrix([[u_mp(M[i, j]) for j in range(8)] for i in range(8)]); to_np = lambda M: np.array([[float(M[i, j]) for j in range(8)] for i in range(8)])
    ops_mp = {k: (to_mp(R), to_mp(I)) for k, (R, I) in {'I':(C8,(C8*J_mat).applyfunc(red_u)),'K8inv':(C8*K8i,(C8*K8i*J_mat).applyfunc(red_u)),'Q18_skew':(Q18,(((Q18*J_mat)-(Q18*J_mat).T)/2).applyfunc(red_u)),'13_J13':(Q13,Q13_J13)}.items()}
    ops_np = {k: to_np(R) + 1j*to_np(I) for k, (R, I) in ops_mp.items()}
    q1, q2 = to_np(to_mp(C8*K8i)), to_np(to_mp(C8*K8i*K8i)); e38_orb = {r: 1.0 - 2.0*float(np.array(r)@q2@np.array(r))/float(np.array(r)@q1@np.array(r)) for r in R_LIST}
    return dict(c8=c8, W=Matrix(tick.tick_matrix(tuple(tick.STANDARD_ORDER) if ord_name=='standard' else (2,3,5,7,0,1,4,6,8)).tolist()), ops_mp=ops_mp, ops_np=ops_np, kp_mp=kp_mp, km_mp=km_mp, kp_f={r:float(v) for r,v in kp_mp.items()}, km_f={r:float(v) for r,v in km_mp.items()}, e38_orb=e38_orb)

ORD = {'standard': build_ops('standard')}
R_ARR = np.array(R_LIST, dtype=np.float64); EPS_MAT = np.array([[EPS0(a, b) for b in R_LIST] for a in R_LIST], dtype=np.int8); SGM_VEC = np.array([sgm(EPS0, r) for r in R_LIST], dtype=np.int8)
H_NP = {op: R_ARR @ M @ R_ARR.T for op, M in ORD['standard']['ops_np'].items()}
KP_ARR, KM_ARR, LAM_F = np.array([ORD['standard']['kp_f'][r] for r in R_LIST]), np.array([ORD['standard']['km_f'][r] for r in R_LIST]), float(LAM38)
W_np, c8_np = np.array(ORD['standard']['W'].tolist(), dtype=np.int64), np.array(ORD['standard']['c8'].tolist(), dtype=np.int64)
S_e6 = np.eye(8, dtype=np.int64) - np.outer(np.array((0,1,1,1,1,0,0,0)), np.array((0,1,1,1,1,0,0,0)) @ e8.CARTAN.astype(np.int64))
P3_tk, C4_tk, W6_np = gNi @ tick.turn_of_three() @ gN, gNi @ tick.turn_of_four() @ gN, np.linalg.matrix_power(W_np, 6)
def pow_perms(M, T):
    ps, A = [np.arange(240, dtype=np.int32)], np.eye(8, dtype=np.int64)
    for _ in range(T - 1): A = M @ A; ps.append(np.array([R_IDX[e8.act(A, r)] for r in R_LIST], dtype=np.int32))
    return np.stack(ps)
PERMS = {'W': pow_perms(W_np, 30), 'c8': pow_perms(c8_np, 30), 'swap2': pow_perms(S_e6, 2), 'tri3': pow_perms(P3_tk, 3), 'sq4': pow_perms(C4_tk, 4), 'pent5': pow_perms(W6_np, 5)}

qset = lambda kind, ch, c, opp=False: [neg(r) if opp else r for r in R_LIST if TL[r].kind==kind and TL[r].charge==ch and ckey(r)==c]
QUc, UCc, QDc, DCc = [qset('Q', Fr(2,3), c) for c in COLS3], [qset('ubar(u)', Fr(2,3), c, True) for c in COLS3], [qset('Q', Fr(-1,3), c) for c in COLS3], [qset('dbar', Fr(-1,3), c, True) for c in COLS3]
EC, LM = qset('e^c', Fr(1), C0), qset('Lbar', Fr(1), C0, True); get_p = lambda pool, pls: [next(r for r in pool if places(r)==(pl if isinstance(pl, tuple) else (pl,))) for pl in pls]
W_TICK_IDX, H_UP_ALL, PMIR = R_IDX[next(iter({sub(get_p(QDc[c], PN)[i], get_p(QUc[c], PN)[i]) for c in range(3) for i in range(5)}))], set(LB0.values()), {'3':9,'2':13,'1':18,'X':25,'4':38}
mk_ents = lambda rows, cols, Hs, il=False, ru=None: [(i, j, R_IDX[a], R_IDX[b], R_IDX[neg(add(a,b))], R_IDX[ru[i]] if ru else -1, min(PMIR[p] for p in places(b if il else a)) - min(PMIR[p] for p in places(a if il else b))) for i,a in enumerate(rows) for j,b in enumerate(cols) if inner(a,b)==-1 and neg(add(a,b)) in Hs]
PLAIN_E = {}
for P in PAIRS:
    Pc = [p for p in PN if p not in P]; Pcp = [tuple(c) for c in itertools.combinations(Pc, 2)]; Hu, Hds, Hdw = {LB0[pr] for pr in Pcp}, {L0[P]}, {L0[P]}|{L0[pr] for pr in Pcp}
    qu5, uc5, qu3, uc3, qd3, dc3, dc4 = [get_p(QUc[c], PN) for c in range(3)], [get_p(UCc[c], PN) for c in range(3)], [get_p(QUc[c], Pc) for c in range(3)], [get_p(UCc[c], Pc) for c in range(3)], [get_p(QDc[c], Pc) for c in range(3)], [get_p(DCc[c], Pcp) for c in range(3)], [get_p(DCc[c], Pcp+[P]) for c in range(3)]
    PLAIN_E[P] = dict(Pc_idx=[IDX[p] for p in Pc], up3=[mk_ents(qu3[c], uc3[c], Hu) for c in range(3)], up5=[mk_ents(qu5[c], uc5[c], H_UP_ALL) for c in range(3)], dn_s=[mk_ents(qd3[c], dc3[c], Hds, False, qu3[c]) for c in range(3)], dn_w=[mk_ents(qd3[c], dc4[c], Hdw, False, qu3[c]) for c in range(3)], lep_s=mk_ents(get_p(EC, Pc), get_p(LM, Pcp), Hds, True), lep_w=mk_ents(get_p(EC, Pc), get_p(LM, Pcp+[P]), Hdw, True))
colw = lambda l: l.colour if isinstance(l.colour, tuple) else (0, 0); S13 = e8.S[1] @ e8.S[3]; u0_o = next(r for r in R_LIST if OL[r].kind=='u' and OL[r].generation==1)
oc3 = [colw(OL[u0_o]), colw(OL[e8.act(S13, u0_o)]), colw(OL[e8.act(S13, e8.act(S13, u0_o))])]
get_o = lambda k, c: sorted([r for r in R_LIST if OL[r].kind==k and OL[r].generation in (1,2,3) and colw(OL[r])==c], key=lambda r: OL[r].generation)
part_o = lambda ls, k: [next(b for b in R_LIST if OL[b].kind==k and OL[b].generation==g and any(inner(a,b)==-1 for a in ls)) for g in (1,2,3)]
Uo3, Do3, Eo3, MIR_O, W_OLD_IDX = [get_o('u', c) for c in oc3], [get_o('d', c) for c in oc3], get_o('e', (0,0)), {1:18,2:25,3:38}, R_IDX[(0,-1,0,0,0,0,0,0)]
UCo3, DCo3, ECo3 = [part_o(Uo3[c], 'u^c') for c in range(3)], [part_o(Do3[c], 'd^c') for c in range(3)], part_o(Eo3, 'e^c')
mk_old = lambda rows, cols, ru=None: [(i, j, R_IDX[a], R_IDX[b], R_IDX[neg(add(a,b))], R_IDX[ru[i]] if ru else -1, MIR_O[OL[a].generation]-MIR_O[OL[b].generation]) for i,a in enumerate(rows) for j,b in enumerate(cols) if inner(a,b)==-1]
OLDER_E = dict(up=[mk_old(Uo3[c], UCo3[c]) for c in range(3)], dn=[mk_old(Do3[c], DCo3[c], Uo3[c]) for c in range(3)], lep=mk_old(Eo3, ECo3))

OPS_5 = ['I', 'K8inv', 'Q18_skew', '13_J13', 'Bm_min_I', 'Bm_min_real']
def mat_seq(ents, nr, nc, op, Pmat, w_idx):
    out = np.zeros((Pmat.shape[0], nr, nc), dtype=np.complex128)
    if not ents: return out
    ei, ej, ia, ib, ih, iu, mv = [np.array([e[k] for e in ents]) for k in range(7)]; at, bt, ht = Pmat[:, ia], Pmat[:, ib], Pmat[:, ih]
    sgn = EPS_MAT[at, bt].astype(np.float64) * SGM_VEC[ht] * (EPS_MAT[Pmat[:, w_idx][:, None], Pmat[:, iu]] if iu[0] >= 0 else 1.0)
    bm = (LAM_F**mv[None,:])*KM_ARR[at]*KP_ARR[bt] + (LAM_F**-mv[None,:])*KP_ARR[at]*KM_ARR[bt]
    np.add.at(out, (slice(None), ei, ej), sgn * (bm if op=='Bm_min_real' else (bm*H_NP['I'][at,bt] if op=='Bm_min_I' else H_NP[op][at,bt]))); return out

def pdgval(f, desc):
    stk = [json.load(open(os.path.join(ROOT, f'sims/run1926/pdg/{f}.json')))]
    while stk:
        o = stk.pop()
        if isinstance(o, dict) and o.get('description') == desc and o.get('pdg_values'): return o['pdg_values'][0]['value'] * {'MeV':1.0,'GeV':1000.0}[o['pdg_values'][0]['unit']]
        elif isinstance(o, (dict, list)): stk.extend(o.values() if isinstance(o, dict) else o)
M_PDG = {'u':pdgval('Q002','u-QUARK MASS'),'c':pdgval('Q004','c-QUARK MASS'),'t':pdgval('Q007','t-Quark Mass (Direct Measurements)'),'d':pdgval('Q001','d-QUARK MASS'),'s':pdgval('Q003','s-QUARK MASS'),'b':pdgval('Q005','b-QUARK MASS'),'e':pdgval('S003','e MASS'),'mu':pdgval('S004','mu MASS'),'tau':pdgval('S035','tau MASS')}
MZ_MEM = {'u':1.27,'c':619.0,'t':171700.0,'d':2.90,'s':55.0,'b':2890.0,'e':0.48657,'mu':102.718,'tau':1746.24}
VM = {k: float(v) for k, v in re.findall(r'\|V_(\w\w)\| ([0-9.]+)', open(os.path.join(ROOT, 'notes/literature/pdg-ckm-2026.md')).read())}
VMEAS, T9, T9_MZ = np.array([[VM[a+b] for b in 'dsb'] for a in 'uct']), np.array([M_PDG[k] for k in ('u','c','t','d','s','b','e','mu','tau')]), np.array([MZ_MEM[k] for k in ('u','c','t','d','s','b','e','mu','tau')])
def eval_G(GU, GD, GL):
    eu, vu = np.linalg.eigh(GU); ed, vd = np.linalg.eigh(GD); el, _ = np.linalg.eigh(GL)
    su, sd, sl = np.sqrt(np.maximum(0.0, eu.real)), np.sqrt(np.maximum(0.0, ed.real)), np.sqrt(np.maximum(0.0, el.real))
    V = vu.conj().T @ vd; J = float(np.imag(V[0,1]*V[1,2]*np.conj(V[0,2])*np.conj(V[1,1])))
    if any(np.sum(s > 1e-12*max(1e-12, s[2])) < 3 for s in (su, sd, sl)): return int(np.sum(su>1e-12*max(1e-12,su[2]))), 1e9, 1e9, 1e9, J, (0.,0.), (0.,0.), (0.,0.), 0.
    pr = np.concatenate([su, sd, sl]); ew9 = float(np.max(np.maximum(pr/(np.exp(np.mean(np.log(pr/T9)))*T9), (np.exp(np.mean(np.log(pr/T9)))*T9)/pr)))
    ew9_mz = float(np.max(np.maximum(pr/(np.exp(np.mean(np.log(pr/T9_MZ)))*T9_MZ), (np.exp(np.mean(np.log(pr/T9_MZ)))*T9_MZ)/pr)))
    return 3, ew9, ew9_mz, float(np.max(np.abs(np.abs(V) - VMEAS))), J, (su[1]/su[0], su[2]/su[1]), (sd[1]/sd[0], sd[2]/sd[1]), (sl[1]/sl[0], sl[2]/sl[1]), float(abs(V[0,1]))

KS, PART_A = [1, 2, 3, 4, 5, 6, 8, 10, 12, 15, 20, 30], []
print(f"Run 2028 setup in {time.time()-T0:.2f}s | OPS={OPS_5}")
def run_window_scan(lbl, dyn, op, P, cm, wide, up_mode):
    Pmat = PERMS[dyn]; d, wi = (PLAIN_E[P], W_TICK_IDX) if lbl=='tick' else (OLDER_E, W_OLD_IDX)
    slc = PLAIN_E[P]['Pc_idx'] if (lbl=='tick' and up_mode=='5x5') else [0,1,2]; nr_u = 5 if (lbl=='tick' and up_mode=='5x5') else 3; nc_dl = 4 if wide else 3
    U = [mat_seq(d['up5' if nr_u==5 else ('up3' if lbl=='tick' else 'up')][c], nr_u, nr_u, op, Pmat, wi) for c in range(3)]
    D = [mat_seq(d['dn_w' if wide else ('dn_s' if lbl=='tick' else 'dn')][c], 3, nc_dl, op, Pmat, wi) for c in range(3)]
    L = mat_seq(d['lep_w' if wide else ('lep_s' if lbl=='tick' else 'lep')], 3, nc_dl, op, Pmat, wi); cs = [0] if cm=='c0' else [0,1,2]
    cU, cD, cL = np.cumsum(sum(U[c]@U[c].conj().transpose(0,2,1) for c in cs)[:,slc,:][:,:,slc], 0), np.cumsum(sum(D[c]@D[c].conj().transpose(0,2,1) for c in cs), 0), np.cumsum(L@L.conj().transpose(0,2,1), 0)
    mU, mD, mL = [np.cumsum(U[c], 0) for c in cs], [np.cumsum(D[c], 0) for c in cs], np.cumsum(L, 0)
    for k in KS:
        rk_h, ew9_h, ew9mz_h, dv_h, J_h, ru_h, rd_h, rl_h, Vus_h = eval_G(cU[k-1]/k, cD[k-1]/k, cL[k-1]/k)
        rk_l, ew9_l, _, dv_l, J_l, _, _, _, _ = eval_G(sum((mU[i][k-1]/k)@(mU[i][k-1]/k).conj().T for i in range(len(cs)))[np.ix_(slc,slc)], sum((mD[i][k-1]/k)@(mD[i][k-1]/k).conj().T for i in range(len(cs))), (mL[k-1]/k)@(mL[k-1]/k).conj().T)
        PART_A.append(dict(lbl=lbl, dyn=dyn, op=op, P=''.join(P) if P else 'OLD', cm=cm, wide=wide, upm=up_mode, k=k, rk_h=rk_h, ew9_h=ew9_h, ew9mz_h=ew9mz_h, dv_h=dv_h, J_h=J_h, ru_h=ru_h, rd_h=rd_h, rl_h=rl_h, Vus_h=Vus_h, rk_l=rk_l, ew9_l=ew9_l, dv_l=dv_l))

for dyn in ('W', 'c8'):
    for op in OPS_5:
        for cm in ('c0', 'trace'):
            for P in PAIRS:
                for wide in (False, True):
                    for upm in ('3x3', '5x5'): run_window_scan('tick', dyn, op, P, cm, wide, upm)
            run_window_scan('old', dyn, op, None, cm, False, '3x3')

r3_k1 = sum(r['rk_h']==3 for r in PART_A if r['lbl']=='tick' and r['k']==1 and r['upm']=='3x3' and r['op']=='Bm_min_real' and r['cm']=='c0' and not r['wide'])
r3_k5 = sum(r['rk_h']==3 for r in PART_A if r['lbl']=='tick' and r['k']==5 and r['upm']=='3x3' and r['op']=='Bm_min_real' and r['cm']=='c0' and not r['wide'])
lin_k30_c = sum(r['rk_l']<3 for r in PART_A if r['lbl']=='tick' and r['k']==30 and r['dyn']=='W' and r['upm']=='3x3' and not r['wide'])
herm_k30_3 = sum(r['rk_h']==3 for r in PART_A if r['lbl']=='tick' and r['k']==30 and r['dyn']=='W' and r['upm']=='3x3' and not r['wide'])
print(f"[Part A] total={len(PART_A)} | Bm_real 3x3 c0 r3: k=1 -> {r3_k1}/10, k=5 -> {r3_k5}/10 | k=30 W: lin_collapse={lin_k30_c}/120 vs herm_r3={herm_k30_3}/120")
pa_top_ew, pa_top_dv = sorted([r for r in PART_A if r['rk_h']==3], key=lambda r: (r['ew9_h'], r['dv_h'])), sorted([r for r in PART_A if r['rk_h']==3], key=lambda r: (r['dv_h'], r['ew9_h']))
pa_top_j = sorted([r for r in PART_A if r['rk_h']==3 and abs(r['J_h'])>1e-8], key=lambda r: r['ew9_h']*max(1.0, r['dv_h']/0.03))
for tag, r in [('A_ew', pa_top_ew[0]), ('A_dV', pa_top_dv[0]), ('A_jnt', pa_top_j[0])]:
    print(f"  [{tag:5s}] {r['lbl']} {r['dyn']} k={r['k']:2d} {r['op']:11s} P={r['P']} {r['cm']:5s} w={r['wide']} up={r['upm']} | ew9={r['ew9_h']:.3f}(MZ={r['ew9mz_h']:.2f}) dV={r['dv_h']:.4f} Vus={r['Vus_h']:.4f} J={r['J_h']:+.2e} u/c={r['ru_h'][0]:.2f} t/c={r['ru_h'][1]:.1f}")

MODES_4, PART_B_MODES, PART_B_1D, PART_B_MERC = ('swap2', 'tri3', 'sq4', 'pent5'), [], [], []
rg = np.logspace(-2, 2, 41); W_PATS = [('eq', np.ones((1,4))/4), ('ord', np.array([[2,3,4,5]])/14)] + [(f'w{i+2}', (lambda M: (M.__setitem__((slice(None), i), rg), M)[1])(np.ones((41,4)))) for i in range(4)] + [('exp', np.stack([rg**0, rg**1, rg**2, rg**3], 1))]
u_P = {P: ORD['standard']['e38_orb'][L0[P]] for P in PAIRS}; mw = {'1':{P:1.0 for P in PAIRS}, 'N':{P:(1-u_P[P])/(1+u_P[P]) for P in PAIRS}, 'psi2':{P:(1+u_P[P])**2 for P in PAIRS}, 'sech2':{P:1-u_P[P]**2 for P in PAIRS}}
for op in OPS_5:
    for cm in ('c0', 'trace'):
        cs = [0] if cm == 'c0' else [0, 1, 2]
        for wide in (False, True):
            G5_U, G5_D, G5_L, G3_U, G3_D, G3_L = {}, {}, {}, {}, {}, {}
            for P in PAIRS:
                d, wi = PLAIN_E[P], W_TICK_IDX
                for upm in ('3x3', '5x5'):
                    slc, mgs = (d['Pc_idx'] if upm=='5x5' else slice(None)), {}
                    for mn in MODES_4:
                        Pm = PERMS[mn]; U = [mat_seq(d['up5' if upm=='5x5' else 'up3'][c], 5 if upm=='5x5' else 3, 5 if upm=='5x5' else 3, op, Pm, wi) for c in cs]
                        D, L = [mat_seq(d['dn_w' if wide else 'dn_s'][c], 3, 4 if wide else 3, op, Pm, wi) for c in cs], mat_seq(d['lep_w' if wide else 'lep_s'], 3, 4 if wide else 3, op, Pm, wi)
                        mgs[mn] = (sum(np.mean(M@M.conj().transpose(0,2,1), 0) for M in U)[slc,:][:,slc], sum(np.mean(M@M.conj().transpose(0,2,1), 0) for M in D), np.mean(L@L.conj().transpose(0,2,1), 0))
                        rk, ew9, ew9mz, dv, J, ru, _, _, Vus = eval_G(*mgs[mn])
                        if rk == 3: PART_B_MODES.append(dict(kind='single_mode', mode=mn, op=op, P=''.join(P), cm=cm, wide=wide, upm=upm, ew9=ew9, ew9mz=ew9mz, dv=dv, J=J, ru=ru, Vus=Vus))
                    if upm == '3x3':
                        Us, Ds, Ls = np.stack([mgs[m][0] for m in MODES_4]), np.stack([mgs[m][1] for m in MODES_4]), np.stack([mgs[m][2] for m in MODES_4])
                        for pname, Wm in W_PATS:
                            GUs, GDs, GLs = np.einsum('km,mij->kij', Wm, Us), np.einsum('km,mij->kij', Wm, Ds), np.einsum('km,mij->kij', Wm, Ls)
                            for k_i in range(len(Wm)):
                                rk, ew9, ew9mz, dv, J, ru, _, _, Vus = eval_G(GUs[k_i], GDs[k_i], GLs[k_i])
                                if rk == 3 and (pname in ('eq', 'ord') or ew9 < 15.0 or dv < 0.04): PART_B_1D.append(dict(kind='mode_mix', pat=pname, w4=Wm[k_i].tolist(), op=op, P=''.join(P), cm=cm, wide=wide, upm=upm, ew9=ew9, ew9mz=ew9mz, dv=dv, J=J, ru=ru, Vus=Vus))
                Pm1 = PERMS['W'][:1]; U0 = [mat_seq(d['up3'][c], 3, 3, op, Pm1, wi)[0] for c in cs]; D0 = [mat_seq(d['dn_w' if wide else 'dn_s'][c], 3, 4 if wide else 3, op, Pm1, wi)[0] for c in cs]; L0m = mat_seq(d['lep_w' if wide else 'lep_s'], 3, 4 if wide else 3, op, Pm1, wi)[0]
                G3_U[P], G3_D[P], G3_L[P] = sum(m@m.conj().T for m in U0), sum(m@m.conj().T for m in D0), L0m@L0m.conj().T
                G5_U[P], G5_D[P], G5_L[P] = np.zeros((5,5), complex), np.zeros((5,5), complex), np.zeros((5,5), complex)
                ix = np.ix_(d['Pc_idx'], d['Pc_idx']); G5_U[P][ix], G5_D[P][ix], G5_L[P][ix] = G3_U[P], G3_D[P], G3_L[P]
            for mfn, wm in mw.items():
                U5m, D5m, L5m = sum(wm[P]*G5_U[P] for P in PAIRS), sum(wm[P]*G5_D[P] for P in PAIRS), sum(wm[P]*G5_L[P] for P in PAIRS)
                rk3, ew3, ew3mz, dv3, J3, ru3, _, _, Vus3 = eval_G(sum(wm[P]*G3_U[P] for P in PAIRS), sum(wm[P]*G3_D[P] for P in PAIRS), sum(wm[P]*G3_L[P] for P in PAIRS))
                if rk3 == 3: PART_B_MERC.append(dict(kind='merc_slot3', mfn=mfn, op=op, P='ALL', cm=cm, wide=wide, ew9=ew3, ew9mz=ew3mz, dv=dv3, J=J3, ru=ru3, Vus=Vus3))
                for P in PAIRS:
                    ix = np.ix_(PLAIN_E[P]['Pc_idx'], PLAIN_E[P]['Pc_idx']); rk5, ew5, ew5mz, dv5, J5, ru5, _, _, Vus5 = eval_G(U5m[ix], D5m[ix], L5m[ix])
                    if rk5 == 3: PART_B_MERC.append(dict(kind='merc_pent5', mfn=mfn, op=op, P=''.join(P), cm=cm, wide=wide, ew9=ew5, ew9mz=ew5mz, dv=dv5, J=J5, ru=ru5, Vus=Vus5))

PART_B_MODES.sort(key=lambda r: (r['ew9'], r['dv'])); PART_B_1D.sort(key=lambda r: (r['ew9'], r['dv'])); PART_B_MERC.sort(key=lambda r: (r['ew9'], r['dv']))
pb_ckm, pb_jnt = sorted(PART_B_MODES+PART_B_1D+PART_B_MERC, key=lambda r:(r['dv'],r['ew9'])), sorted([r for r in (PART_B_MODES+PART_B_1D+PART_B_MERC) if abs(r['J'])>1e-8], key=lambda r:r['ew9']*max(1.0,r['dv']/0.03))
for tag, lst in [('B_mode_ew', PART_B_MODES), ('B_1D_ew', PART_B_1D), ('B_merc_ew', PART_B_MERC), ('B_dV', pb_ckm), ('B_jnt', pb_jnt)]:
    r = lst[0]; print(f"  [{tag:9s}] {r['kind']} {r.get('mode', r.get('pat', r.get('mfn','')))} {r['op']} P={r['P']} {r['cm']} w={r['wide']} | ew9={r['ew9']:.3f} dV={r['dv']:.4f} Vus={r['Vus']:.4f} J={r['J']:+.2e} u/c={r['ru'][0]:.2f} t/c={r['ru'][1]:.1f}")

json.dump(dict(elapsed=round(time.time()-T0,2), partA_top_ew=pa_top_ew[:5], partA_top_dV=pa_top_dv[:5], partA_top_jnt=pa_top_j[:5], partB_modes_top=PART_B_MODES[:5], partB_1D_top=PART_B_1D[:5], partB_merc_top=PART_B_MERC[:5], partB_jnt_top=pb_jnt[:5], stats=dict(r3_k1=r3_k1, r3_k5=r3_k5, lin_k30_collapse=lin_k30_c, herm_k30_r3=herm_k30_3)), open(os.path.join(HERE,'results.json'), 'w'), indent=2)
print(f"Done in {time.time()-T0:.2f}s.")
