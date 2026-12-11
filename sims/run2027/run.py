import sys; sys.dont_write_bytecode = True
import os, json, math, time, itertools
from collections import deque
from fractions import Fraction as Fr
import numpy as np, sympy as sp, mpmath as mp
from sympy import Matrix, Poly, Symbol
from scipy.optimize import least_squares

mp.mp.dps = 70; T0 = time.time(); LOG = []
def say(*a): s = ' '.join(str(x) for x in a); print(s, flush=True); LOG.append(s)
HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(os.path.dirname(HERE))
if ROOT not in sys.path: sys.path.insert(0, ROOT)
exec(compile(open(os.path.join(ROOT, 'sims/run1968/run.py')).read().split("say('Run 1968.")[0], 'p1968', 'exec'), globals())
import physics.e8 as e8, physics.tick as tick, physics.spacetime as spacetime

C8_SP, C8_MP = Matrix(e8.CARTAN.tolist()), mp.matrix(e8.CARTAN.tolist())
C8I_SP, C8I_MP, R_LIST, R_SET, x_s = C8_SP.inv(), mp.matrix(C8_SP.inv().tolist()), list(e8.ROOTS), set(e8.ROOTS), Symbol('x')
refl = lambda C, i0: (lambda M: (M.__setitem__((i0, slice(None)), M[i0, :] - C[i0, :]), M)[1])(sp.eye(C.shape[0]))
def cox(C, o1b):
    M = sp.eye(C.shape[0])
    for i in o1b: M = refl(C, i - 1) * M
    return M
std_ord = lambda N: [i for i in (4,2,3,5,1,6,7,8) if i<=N] + list(range(9, N+1))
def bip_ord(N):
    col = {4:0, 2:1, 3:1, 5:1, 1:0}
    for i in range(6, N+1): col[i] = 1 - col[i-1]
    return [i for i in range(1,N+1) if col[i]==1] + [i for i in range(1,N+1) if col[i]==0]
def pocket(N, part, ofn):
    CN = Matrix(spacetime.cartan(N)); MN, Mp = cox(CN, ofn(N)), sp.zeros(N, N)
    for c in Poly(sp.cyclotomic_poly(part, x_s), x_s, domain='QQ').all_coeffs(): Mp = Mp*MN + c*sp.eye(N)
    B = Matrix.vstack(*[(v*sp.ilcm(*[sp.fraction(e)[1] for e in v])).T for v in Mp.nullspace()])
    return CN, MN, B.T*(B*CN*B.T).inv()*B*CN
to_mp = lambda M: mp.matrix([[mp.mpf(int(sp.numer(M[i,j])))/mp.mpf(int(sp.denom(M[i,j]))) for j in range(M.cols)] for i in range(M.rows)])
mp2np = lambda M: np.array([[float(M[i,j]) for j in range(M.cols)] for i in range(M.rows)], dtype=np.float64)
chi38, _ = sp.div(Poly(x_s**36*(x_s**3-x_s-1)+x_s**3+x_s**2-1, x_s), Poly(x_s-1, x_s), x_s)
SAL38_C = [mp.mpf(int(c)) for c in [Poly(f, x_s) for f,_ in sp.factor_list(chi38.as_expr())[1] if any(abs(abs(complex(r))-1)>1e-8 for r in Poly(f, x_s).nroots(n=20))][0].all_coeffs()]

def build_ops(ord_name):
    ofn = std_ord if ord_name == 'standard' else bip_ord
    c8 = cox(C8_SP, ofn(8)); c8_mp, c8i_mp = to_mp(c8), to_mp(c8.inv()); J8_mp = c8_mp + c8i_mp
    K8 = 5*sp.eye(8) + 4*(c8 + c8.inv()) + 2*(c8 + c8.inv())**2; K8i = (-K8**3 + 34*K8**2 - 336*K8 + 1294*sp.eye(8))/sp.Integer(1711)
    J_mp = sum(((c8_mp - c8i_mp)*mp.fprod([(J8_mp - 2*mp.cos(2*mp.pi*m2/30)*mp.eye(8))/(2*mp.cos(2*mp.pi*m/30)-2*mp.cos(2*mp.pi*m2/30)) for m2 in (1,7,11,13) if m2!=m])/(2*mp.sin(2*mp.pi*m/30)) for m in (1,7,11,13)), mp.zeros(8,8))
    C13, c13, PR13 = pocket(13, 8, ofn); C18, c18, PR18 = pocket(18, 12, ofn); C25, c25, PR25 = pocket(25, 18, ofn)
    J13_full, J18_full = c13*c13*PR13, (c18**3)*PR18; Q13, Q13_J13 = (C13*PR13)[:8,:8], (C13*J13_full)[:8,:8]; Q18, Q18_J18 = (C18*PR18)[:8,:8], (C18*J18_full)[:8,:8]
    c25_mp, c25i_mp, PR25_mp, C25_mp = to_mp(c25), to_mp(c25.inv()), to_mp(PR25), to_mp(C25); J25_8 = c25_mp + c25i_mp
    J25_full_mp = sum(((c25_mp - c25i_mp)*mp.fprod([(J25_8 - 2*mp.cos(mp.pi*m2/9)*mp.eye(25))/(2*mp.cos(mp.pi*m/9)-2*mp.cos(mp.pi*m2/9)) for m2 in (1,5,7) if m2!=m])*PR25_mp/(2*mp.sin(mp.pi*m/9)) for m in (1,5,7)), mp.zeros(25,25))
    Q25, Q25_J25 = (C25*PR25)[:8,:8], (C25_mp*J25_full_mp)[:8,:8]; Q25_J25s3 = to_mp((C25*(c25**3 - c25.inv()**3)*PR25)[:8,:8])/mp.sqrt(3)
    tJ13_sp, tJ18_sp = C8I_SP*Q13_J13, C8I_SP*Q18_J18; tJ13, tJ18, tJ25, tJ25s3 = to_mp(tJ13_sp), to_mp(tJ18_sp), C8I_MP*Q25_J25, C8I_MP*Q25_J25s3
    QK8i, Q13m, Q18m, Q25m, Q13Jm, Q18Jm = to_mp(C8_SP*K8i), to_mp(Q13), to_mp(Q18), to_mp(Q25), to_mp(Q13_J13), to_mp(Q18_J18); skew = lambda M: (M - M.T)/2
    ops = {'I_J':(C8_MP,C8_MP*J_mp), '13_J13':(Q13m,Q13Jm), '18_J18':(Q18m,Q18Jm), '25_J25':(Q25m,Q25_J25), '25_J25s3':(Q25m,Q25_J25s3),
           'I_J13':(C8_MP,Q13Jm), 'I_J18':(C8_MP,Q18Jm), 'I_J25':(C8_MP,Q25_J25), 'I_cJJ13':(C8_MP,C8_MP*(J_mp*tJ13-tJ13*J_mp)),
           'I_cJJ18':(C8_MP,C8_MP*(J_mp*tJ18-tJ18*J_mp)), 'I_cJJ25':(C8_MP,C8_MP*(J_mp*tJ25-tJ25*J_mp)), 'I_cJ13J18':(C8_MP,C8_MP*(tJ13*tJ18-tJ18*tJ13)),
           'K8i_J':(QK8i,QK8i*J_mp), 'K8i_J18':(QK8i,skew(QK8i*tJ18)), 'K8i_cJJ13':(QK8i,skew(QK8i*(J_mp*tJ13-tJ13*J_mp))), 'sum_J13_18_25':(Q13m+Q18m+Q25m, Q13Jm+Q18Jm+Q25_J25)}
    C38_mp, T38_mp = to_mp(Matrix(spacetime.cartan(38))), to_mp(cox(Matrix(spacetime.cartan(38)), ofn(38))); lam = mp.findroot(lambda z: mp.polyval(SAL38_C, z), 1.4, tol=mp.mpf('1e-65'))
    def ev38(lv):
        M = T38_mp - lv*mp.eye(38); idx = [i for i in range(38) if i!=8]; sol = mp.lu_solve(mp.matrix([[M[r,c] for c in idx] for r in idx]), mp.matrix([M[r,8] for r in idx]))
        v = mp.zeros(38,1); v[8,0] = mp.mpf(-1); [v.__setitem__((c,0), sol[k,0]) for k,c in enumerate(idx)]; return v
    vp, vm = ev38(lam), ev38(1/lam); vm = vm/(vp.T*C38_mp*vm)[0,0]; kp_b, km_b = [(C38_mp*vm)[i,0] for i in range(8)], [(C38_mp*vp)[i,0] for i in range(8)]
    QK8i2 = to_mp(C8_SP*K8i*K8i); e38_orb = {r: 1 - 2*((mp.matrix(r).T*QK8i2*mp.matrix(r))[0,0]/(mp.matrix(r).T*QK8i*mp.matrix(r))[0,0]) for r in R_LIST}
    return dict(c8=c8, W=Matrix(tick.tick_matrix(tuple(tick.STANDARD_ORDER) if ord_name=='standard' else (2,3,5,7,0,1,4,6,8)).tolist()),
                J_mp=J_mp, tJ13=tJ13, tJ18=tJ18, tJ25=tJ25, tJ25s3=tJ25s3, tJ13_sp=tJ13_sp, tJ18_sp=tJ18_sp, J13_full=J13_full, J18_full=J18_full,
                Q13_J13=Q13Jm, Q18_J18=Q18Jm, Q25_J25=Q25_J25, Q25_J25s3=Q25_J25s3, ops=ops, lam38=lam,
                kp={r: sum(r[i]*kp_b[i] for i in range(8)) for r in R_LIST}, km={r: sum(r[i]*km_b[i] for i in range(8)) for r in R_LIST}, e38_orb=e38_orb)

ORD = {nm: build_ops(nm) for nm in ('standard', 'bipartite')}
EDGES = [(1,3),(3,4),(4,2),(4,5),(5,6),(6,7),(7,8)]; orient = lambda o: tuple(0 if o.index(u)<o.index(v) else 1 for u,v in EDGES)
q_bfs, vis, h_word = deque([(orient(std_ord(8)), [])]), {orient(std_ord(8))}, None
while q_bfs:
    co, wl = q_bfs.popleft()
    if co == orient(bip_ord(8)): h_word = wl; break
    for v in range(1, 9):
        inc = [e for e,(x,y) in enumerate(EDGES) if x==v or y==v]
        if all((co[e]==0 if EDGES[e][0]==v else co[e]==1) for e in inc) or not any((co[e]==0 if EDGES[e][0]==v else co[e]==1) for e in inc):
            nc = list(co); [nc.__setitem__(e, 1-nc[e]) for e in inc]
            if tuple(nc) not in vis: vis.add(tuple(nc)); q_bfs.append((tuple(nc), wl+[v]))
h_plus = sp.eye(8)
for nd in h_word: h_plus = refl(C8_SP, nd-1)*h_plus
b_std, b_bip = Matrix(8,1,list(tick.day_vector(tuple(tick.STANDARD_ORDER)))), Matrix(8,1,list(tick.day_vector((2,3,5,7,0,1,4,6,8))))
g8, g8_word = next((h_plus*ORD['standard']['c8']**k, std_ord(8)*k + h_word) for k in range(30)
                   if (h_plus*ORD['standard']['c8']**k)*ORD['standard']['W']*(h_plus*ORD['standard']['c8']**k).inv()==ORD['bipartite']['W'] and (h_plus*ORD['standard']['c8']**k)*b_std==b_bip)
g8_mp, g8_map, g8_tits = to_mp(g8), {r: e8.act(np.array(g8.tolist(), dtype=np.int64), r) for r in R_LIST}, IDL
for nd in g8_word: g8_tits = tits(tuple(1 if j==nd-1 else 0 for j in range(8)), EPS0)*g8_tits
assert is_auto(g8_tits, EPS0); g8_eta = {r: g8_tits.img[r][0] for r in R_LIST}
say(f"Run 2027: Multi-Storey Complex Units & Mirror-Lift i Unification ({time.time()-T0:.2f}s setup)")

# --- PART 1: EXACT ALGEBRA, CONJUGATION & CRY-1698 ---
say("\n=== PART 1: Algebraic Relations, Conjugations & CRY-1698 Sector Symmetry ===")
os_, ob_ = ORD['standard'], ORD['bipartite']; mnorm = lambda M: float(mp.sqrt(sum(abs(M[i,j])**2 for i in range(M.rows) for j in range(M.cols))))
eigs_s = lambda M: sorted([(round(float(mp.re(v)),5), round(float(mp.im(v)),5)) for v in mp.eig(M)[0]])
g8_errs = {qk: float(max(abs((g8_mp.T*ob_[qk]*g8_mp - os_[qk])[i,j]) for i in range(8) for j in range(8))) for qk in ('Q13_J13','Q18_J18','Q25_J25','Q25_J25s3')}
say(f"  g8^T Q_bip g8 == Q_std max errors: {g8_errs}")
J8, J13, J18, J25, J25s = os_['J_mp'], os_['tJ13'], os_['tJ18'], os_['tJ25'], os_['tJ25s3']
say("  Eigenvalues on R^8:", {nm: eigs_s(M) for nm, M in (('J',J8),('tJ13',J13),('tJ18',J18),('tJ25',J25),('tJ25s3',J25s))})
embed25 = lambda M: (lambda Z: (Z.__setitem__((slice(0,M.rows),slice(0,M.cols)), M), Z)[1])(sp.zeros(25,25))
J13_25, J18_25 = embed25(os_['J13_full']), embed25(os_['J18_full'])
say(f"  Exact rational [tJ13,tJ18]!=0? {(os_['tJ13_sp']*os_['tJ18_sp']-os_['tJ18_sp']*os_['tJ13_sp'])!=sp.zeros(8,8)} | R^25 ||[J13,J18]||={float((J13_25*J18_25-J18_25*J13_25).norm()):.4f}, ||{{J13,J18}}||={float((J13_25*J18_25+J18_25*J13_25).norm()):.4f}")
P1_RELS = {}
for (n1, A), (n2, B) in itertools.combinations([('J',J8),('tJ13',J13),('tJ18',J18),('tJ25',J25),('tJ25s3',J25s)], 2):
    cm, ac = A*B - B*A, A*B + B*A; assert mnorm(C8_MP*cm+(C8_MP*cm).T)<1e-60 and mnorm(C8_MP*ac-(C8_MP*ac).T)<1e-60
    P1_RELS[f"{n1}_{n2}"] = dict(comm_norm=mnorm(cm), anti_norm=mnorm(ac), comm_eigs=eigs_s(cm), prod_eigs=eigs_s(A*B))
    say(f"  ({n1:6s},{n2:6s}): ||[A,B]||={mnorm(cm):.4f}, ||{{A,B}}||={mnorm(ac):.4f}, [A,B]_eigs={eigs_s(cm)[:4]}")

GAMMA = (1,2,2,3,2,2,1,1); assert os_['W']**15 == Matrix(e8.reflection(GAMMA).tolist()); w_tits = IDL
for nd in tick.STANDARD_ORDER:
    n = tits(neg(e8.THETA) if nd==0 else tuple(1 if j==nd-1 else 0 for j in range(8)), EPS0); w_tits = (n.inv() if nd==0 else n)*w_tits
n_gamma = tits(GAMMA, EPS0); assert w_tits.order()==60 and w_tits.power(15)==n_gamma.inv() and w_tits.power(30)==n_gamma.power(2)
say(f"  gamma={GAMMA}, tl={TL[GAMMA].kind}, old={OL[GAMMA].kind}: w^^60=1, w^^15==n_gamma^-1, w^^30==n_gamma^2 verified!")
CONJ_RES = {}
for sn, Sm in [('s_gamma',to_mp(Matrix(e8.reflection(GAMMA).tolist()))),('-I',-mp.eye(8)),('c8',to_mp(os_['c8'])),('W',to_mp(os_['W']))]+[('s_'+''.join(P), to_mp(Matrix(e8.reflection(MOV[P]).tolist()))) for P in PAIRS]:
    dm, dp = mnorm(Sm*J8*Sm**-1 - J8), mnorm(Sm*J8*Sm**-1 + J8); ipg = inner(GAMMA, MOV[tuple(sn[2:])]) if sn.startswith('s_') and sn!='s_gamma' else None
    tr = ('commute' if n_gamma*tits(MOV[tuple(sn[2:])],EPS0)==tits(MOV[tuple(sn[2:])],EPS0)*n_gamma else ('braid' if n_gamma*tits(MOV[tuple(sn[2:])],EPS0)*n_gamma==tits(MOV[tuple(sn[2:])],EPS0)*n_gamma*tits(MOV[tuple(sn[2:])],EPS0) else 'other')) if ipg is not None else None
    CONJ_RES[sn] = dict(diff_J=round(dm,4), diff_negJ=round(dp,4), ip_gamma=ipg, tits_vs_ngamma=tr)
    if sn in ('s_gamma','-I','c8','W','s_12','s_34','s_4X'): say(f"  Conj {sn:8s}: ||sJs^-1-J||={dm:.4f}, ||sJs^-1+J||={dp:.4f}"+(f", <gam,m>={ipg}, Tits={tr}" if ipg is not None else ""))

qset = lambda kind, ch, c, opp=False: sorted([neg(r) if opp else r for r in R_LIST if TL[r].kind==kind and TL[r].charge==ch and ckey(r)==c], key=lambda r: [IDX[p] for p in places(r)])
QUc, UCc, QDc, DCc = [qset('Q',Fr(2,3),c) for c in COLS3], [qset('ubar(u)',Fr(2,3),c,True) for c in COLS3], [qset('Q',Fr(-1,3),c) for c in COLS3], [qset('dbar',Fr(-1,3),c,True) for c in COLS3]
EC, LM, get_p = qset('e^c',Fr(1),C0), qset('L',Fr(-1),C0), lambda pool, pls: [next(r for r in pool if places(r)==(pl if isinstance(pl,tuple) else (pl,))) for pl in pls]
W_TICK = next(iter({sub(get_p(QDc[c],PN)[i], get_p(QUc[c],PN)[i]) for c in range(3) for i in range(5)}))
def sec_proj(op_nm, h_mode):
    Rl, Il = os_['ops'][op_nm] if op_nm!='base' else (None, None)
    pv = lambda a, b: mp.mpc(1,0) if Rl is None else mp.mpc(sum(a[i]*Rl[i,j]*b[j] for i in range(8) if a[i] for j in range(8) if b[j]), sum(a[i]*Il[i,j]*b[j] for i in range(8) if a[i] for j in range(8) if b[j]))
    n12, n34 = tits(MOV[('1','2')], EPS0), tits(MOV[('3','4')], EPS0); prj = lambda pr, nm: ([(pr[0],mp.mpf(1)),(pr[1],mp.mpc(0,-nm.img[pr[0]][0]))], [(pr[0],mp.mpf(1)),(pr[1],mp.mpc(0,nm.img[pr[0]][0]))])
    Hs, out_sv = ({LB0[('1','2')],LB0[('3','4')]} if h_mode=='diag' else set(LB0.values())), {}
    for sQ, sU in ((1,-1), (-1,1)):
        rows = [prj(get_p(QUc[0],['1','2']),n12)[0 if sQ==1 else 1], prj(get_p(QUc[0],['3','4']),n34)[0 if sQ==1 else 1]] + ([[(get_p(QUc[0],['X'])[0],mp.mpf(1))]] if h_mode=='3gen' else [])
        cols = [prj(get_p(UCc[0],['1','2']),n12)[0 if sU==1 else 1], prj(get_p(UCc[0],['3','4']),n34)[0 if sU==1 else 1]] + ([[(get_p(UCc[0],['X'])[0],mp.mpf(1))]] if h_mode=='3gen' else [])
        M = mp.matrix([[sum(cq*cu*EPS0(aq,bu)*sgm(EPS0,neg(add(aq,bu)))*pv(aq,bu) for aq,cq in qp for bu,cu in up if inner(aq,bu)==-1 and neg(add(aq,bu)) in Hs)/2 for up in cols] for qp in rows])
        out_sv[f"({sQ:+d}i,{sU:+d}i)"] = sorted([float(mp.sqrt(max(0,mp.re(x)))) for x in mp.eighe(M*M.H)[0]])
    return out_sv
SEC_ASYM = {f"{hm}:{op}": sec_proj(op, hm) for hm in ('diag','all1234','3gen') for op in ('base','I_J','13_J13','18_J18','25_J25','I_cJJ13')}
for k, r in SEC_ASYM.items(): say(f"  CRY-1698 {k:16s}: diff={max(abs(a-b) for a,b in zip(r['(+1i,-1i)'],r['(-1i,+1i)'])):.3e} | (+,-)={[round(x,4) for x in r['(+1i,-1i)']]} (-,+)={[round(x,4) for x in r['(-1i,+1i)']]}")

# --- PART 2: MASS & CKM PROBE ---
say("\n=== PART 2: Mass & CKM Probe across 16 Complex Pairings ===")
OP_LIST, PM12 = list(os_['ops'].keys()), {'3':12,'2':13,'1':18,'X':25,'4':38}
NP_MATS = {op: (mp2np(os_['ops'][op][0]), mp2np(os_['ops'][op][1])) for op in OP_LIST}
def pv_fast(onm, op, a, b, mp_mode=False):
    if not mp_mode: R, I = NP_MATS[op]; va, vb = np.array(a, dtype=np.float64), np.array(b, dtype=np.float64); return complex(float(va@R@vb), float(va@I@vb))
    R, I = ORD[onm]['ops'][op]; return mp.mpc(sum(a[i]*R[i,j]*b[j] for i in range(8) if a[i] for j in range(8) if b[j]), sum(a[i]*I[i,j]*b[j] for i in range(8) if a[i] for j in range(8) if b[j]))
def e38_w(onm, a, b, Lo, Ro, mp_mode=False):
    od = ORD[onm]; m = min(PM12[p] for p in places(Lo)) - min(PM12[p] for p in places(Ro)); uL, uR = od['e38_orb'][a], od['e38_orb'][b]
    v = ((od['lam38']**m)*od['km'][a]*od['kp'][b] + (od['lam38']**-m)*od['kp'][a]*od['km'][b])*(1 - ((uL-uR)/(1-uL*uR))**2); return v if mp_mode else float(v)
def build_p52(reg, op, pairs=PAIRS, merc=False, mp_mode=False):
    onm, ug = ('standard' if reg=='standard' else 'bipartite'), (reg=='bip_g8_tits'); tf = (lambda r: g8_map[r]) if ug else (lambda r: r)
    bs = (lambda a,b,h: g8_eta[a]*g8_eta[b]*g8_eta[h]*EPS0(g8_map[a],g8_map[b])*sgm(EPS0,g8_map[h])) if ug else (lambda a,b,h: EPS0(a,b)*sgm(EPS0,h))
    ws = (lambda u: g8_eta[W_TICK]*g8_eta[u]*g8_eta[add(W_TICK,u)]*EPS0(g8_map[W_TICK],g8_map[u])) if ug else (lambda u: EPS0(W_TICK,u))
    out = {}
    for P in pairs:
        Pc = [p for p in PN if p not in P]; Pc_pr = [tuple(c) for c in itertools.combinations(Pc,2)]; Hdn = {L0[P]}|{L0[pr] for pr in Pc_pr}
        def mk(rows, cols, is_l, Hs, ru=None):
            M = mp.zeros(len(rows),len(cols)) if mp_mode else np.zeros((len(rows),len(cols)),dtype=np.complex128)
            for i, a0 in enumerate(rows):
                rs, a = (ws(ru[i]) if ru else 1), tf(a0)
                for j, b0 in enumerate(cols):
                    b = tf(b0)
                    if inner(a,b)==-1 and neg(add(a0,b0)) in Hs: M[i,j] += rs*bs(a0,b0,neg(add(a0,b0)))*pv_fast(onm,op,a,b,mp_mode)*(e38_w(onm,a,b,b0 if is_l else a0,a0 if is_l else b0,mp_mode) if merc else 1)
            return M
        qu5, uc5 = [get_p(QUc[c],Pc+list(P)) for c in range(3)], [get_p(UCc[c],Pc+list(P)) for c in range(3)]; qd3, dc4 = [get_p(QDc[c],Pc) for c in range(3)], [get_p(DCc[c],Pc_pr+[P]) for c in range(3)]
        out[P] = dict(up=[mk(qu5[c],uc5[c],False,set(LB0.values())) for c in range(3)], dn=[mk(qd3[c],dc4[c],False,Hdn,qu5[c][:3]) for c in range(3)], lep=mk(get_p(EC,Pc),get_p(LM,Pc_pr+[P]),True,Hdn))
    return out

Lo_o = {k: [r for r in R_LIST if OL[r].generation is not None and OL[r].generation>0 and OL[r].kind==k] for k in ('e','d','u')}
Ro_o = {k: [r for r in R_LIST if OL[r].generation is not None and OL[r].generation>0 and OL[r].kind==k+'^c'] for k in ('e','d','u')}
colw = lambda l: l.colour if isinstance(l.colour, tuple) else (0,0); Eo_4, ECo_4 = sorted(Lo_o['e'], key=lambda r: OL[r].generation), sorted(Ro_o['e'], key=lambda r: OL[r].generation)
S13 = e8.S[1]@e8.S[3]; u0 = next(r for r in Lo_o['u'] if OL[r].generation==1 and colw(OL[r])==sorted({colw(OL[x]) for x in Lo_o['u']})[0])
old_cyc = [colw(OL[u0]), colw(OL[e8.act(S13,u0)]), colw(OL[e8.act(S13,e8.act(S13,u0))])]
Do_4, Uo_4 = [sorted([r for r in Lo_o['d'] if colw(OL[r])==c], key=lambda r: OL[r].generation) for c in old_cyc], [sorted([r for r in Lo_o['u'] if colw(OL[r])==c], key=lambda r: OL[r].generation) for c in old_cyc]
prt = lambda ll, rp: [next(b for b in rp if OL[b].generation==g and any(neg(add(a,b)) in R_SET for a in ll)) for g in (1,2,3,4)]
DCo_4, UCo_4, W_OLD = [prt(d,Ro_o['d']) for d in Do_4], [prt(u,Ro_o['u']) for u in Uo_4], (0,-1,0,0,0,0,0,0)
C12 = np.array(spacetime.cartan(12), dtype=np.int64); f12 = [(i,j) for i in range(12) for j in range(12) if i<j and C12[i,j]==-1]
eps12 = lambda a,b: -1 if (sum(a[i]*b[i] for i in range(12))+sum(a[i]*b[j] for i,j in f12))%2 else 1; n1_12, n2_12 = spacetime.null_links(12)[:2]
e12s = lambda a,b: (lambda A,B: eps12(A,B)*eps12(tuple(-(u+v) for u,v in zip(A,B)), tuple(u+v for u,v in zip(A,B))))(tuple(u+v for u,v in zip(list(a)+[0]*4,n1_12)), tuple(u+v for u,v in zip(list(b)+[0]*4,n2_12)))
E12_SGN = dict(e=[e12s(Eo_4[i],ECo_4[i]) for i in range(4)], d=[[e12s(Do_4[c][i],DCo_4[c][i]) for i in range(4)] for c in range(3)], u=[[e12s(Uo_4[c][i],UCo_4[c][i]) for i in range(4)] for c in range(3)])
def build_old(reg, op, mp_mode=False):
    onm, ug = ('standard' if reg=='standard' else 'bipartite'), (reg=='bip_g8_tits'); tf = (lambda r: g8_map[r]) if ug else (lambda r: r)
    bs = (lambda a,b,h: g8_eta[a]*g8_eta[b]*g8_eta[h]*EPS0(g8_map[a],g8_map[b])*sgm(EPS0,g8_map[h])) if ug else (lambda a,b,h: EPS0(a,b)*sgm(EPS0,h))
    ws = (lambda u: g8_eta[W_OLD]*g8_eta[u]*g8_eta[add(W_OLD,u)]*EPS0(g8_map[W_OLD],g8_map[u])) if ug else (lambda u: EPS0(W_OLD,u))
    def mk(rows, cols, ru=None):
        M = mp.zeros(4,4) if mp_mode else np.zeros((4,4), dtype=np.complex128)
        for i, a0 in enumerate(rows):
            for j, b0 in enumerate(cols):
                if inner(tf(a0), tf(b0))==-1: M[i,j] += (ws(ru[i]) if ru else 1)*bs(a0,b0,neg(add(a0,b0)))*pv_fast(onm,op,tf(a0),tf(b0),mp_mode)
        return M
    return dict(e=mk(Eo_4, ECo_4), d=[mk(Do_4[c], DCo_4[c], Uo_4[c]) for c in range(3)], u=[mk(Uo_4[c], UCo_4[c]) for c in range(3)])

P52_NP = {m: {op: {P: dict(up=np.stack(d['up']), dn=np.stack(d['dn']), lep=d['lep'], up_ss=(np.stack([x[:3,3:5]@np.linalg.inv(x[3:5,3:5])@x[3:5,:3] for x in d['up']]) if all(abs(np.linalg.det(x[3:5,3:5]))>1e-10 for x in d['up']) else None)) for P,d in build_p52('standard',op,PAIRS,m,False).items()} for op in OP_LIST} for m in (False,True)}
OLD_NP = {op: (lambda d: dict(e=d['e'], d=np.stack(d['d']), u=np.stack(d['u'])))(build_old('standard',op,False)) for op in OP_LIST}
def pdgval(f, desc):
    stk = [json.load(open(os.path.join(ROOT, f'sims/run1926/pdg/{f}.json')))]
    while stk:
        o = stk.pop()
        if isinstance(o,dict) and o.get('description')==desc and o.get('pdg_values'): return o['pdg_values'][0]['value']*{'MeV':1.0,'GeV':1000.0}[o['pdg_values'][0]['unit']]
        elif isinstance(o,dict): stk.extend(o.values())
        elif isinstance(o,list): stk.extend(o)
MEAS_PDG = np.array([pdgval('Q002','u-QUARK MASS'),pdgval('Q004','c-QUARK MASS'),pdgval('Q007','t-Quark Mass (Direct Measurements)'),pdgval('Q001','d-QUARK MASS'),pdgval('Q003','s-QUARK MASS'),pdgval('Q005','b-QUARK MASS'),pdgval('S003','e MASS'),pdgval('S004','mu MASS'),pdgval('S035','tau MASS')])
PDG_CKM, fac = np.array([0.22517, 0.04189, 0.003763, 3.16e-5]), lambda a,b: max(a/b,b/a) if (a>0 and b>0) else 1e9

def eval_p52(merc, op, P, p, wide=True, ss=True):
    rn = P52_NP[merc][op][P]; s10, s5b = np.array([math.exp(p[0]),math.exp(p[1]),1.0]), np.array([math.exp(p[2]),math.exp(p[3]),math.exp(p[4])]); sP, xi4 = (math.exp(p[5]) if wide else 0.0), (math.exp(p[6 if wide else 5]) if ss else 0.0)
    U3 = np.outer(s10,s10)*(rn['up'][:,:3,:3] - (xi4*rn['up_ss'] if ss else 0.0)); D3 = np.concatenate([np.outer(s10,s5b)*rn['dn'][:,:,:3], ((s10*sP)[None,:,None])*rn['dn'][:,:,3:4]], axis=2) if wide else np.outer(s10,s5b)*rn['dn'][:,:,:3]
    Le = np.column_stack([np.outer(s10,s5b)*rn['lep'][:,:3], (s10*sP)*rn['lep'][:,3]]) if wide else np.outer(s10,s5b)*rn['lep'][:,:3]
    GU, GD, GL = np.einsum('cij,clj->il', U3, U3.conj()), np.einsum('cij,clj->il', D3, D3.conj()), Le@Le.conj().T
    eu, UU = np.linalg.eigh(0.5*(GU+GU.conj().T)); ed, UD = np.linalg.eigh(0.5*(GD+GD.conj().T)); el, _ = np.linalg.eigh(0.5*(GL+GL.conj().T)); V = UU.conj().T@UD
    return np.sqrt(np.maximum(0.0,eu)), np.sqrt(np.maximum(0.0,ed)), np.sqrt(np.maximum(0.0,el)), np.array([abs(V[0,1]),abs(V[1,2]),abs(V[0,2]),abs(np.imag(V[0,1]*V[1,2]*np.conj(V[0,2])*np.conj(V[1,1])))])
def eval_old(op, dm, p):
    rn = OLD_NP[op]; s10, s5b, xi4 = np.array([math.exp(p[0]),math.exp(p[1]),1.0]), np.array([math.exp(p[2]+p[4]),math.exp(p[3]+p[4]),math.exp(p[4])]), math.exp(p[5])
    def eff(Mr, wL, wR, es):
        M3 = np.outer(wL,wR)*Mr[:,:3,:3] - (xi4/es[:,3])[:,None,None]*(wL[None,:,None]*Mr[:,:3,3:4])*(Mr[:,3:4,:3]*wR[None,None,:])
        if dm=='TH_3p1_E12': [M3.__setitem__((slice(None),i,i), -es[:,i]*wL[i]*wR[i]) for i in range(3)]
        return M3
    Le, U3, D3 = eff(rn['e'][None,:,:], s5b, s10, np.array([E12_SGN['e']]))[0], eff(rn['u'], s10, s10, np.array(E12_SGN['u'])), eff(rn['d'], s10, s5b, np.array(E12_SGN['d']))
    GU, GD, GL = np.einsum('cij,clj->il', U3, U3.conj()), np.einsum('cij,clj->il', D3, D3.conj()), Le@Le.conj().T
    eu, UU = np.linalg.eigh(0.5*(GU+GU.conj().T)); ed, UD = np.linalg.eigh(0.5*(GD+GD.conj().T)); el, _ = np.linalg.eigh(0.5*(GL+GL.conj().T)); V = UU.conj().T@UD
    return np.sqrt(np.maximum(0.0,eu)), np.sqrt(np.maximum(0.0,ed)), np.sqrt(np.maximum(0.0,el)), np.array([abs(V[0,1]),abs(V[1,2]),abs(V[0,2]),abs(np.imag(V[0,1]*V[1,2]*np.conj(V[0,2])*np.conj(V[1,1])))])
def res_fn(p, ev):
    mu, md, ml, ckm = ev(p); lr = np.log(np.maximum(np.concatenate([mu,md,ml]),1e-30)/MEAS_PDG); lr -= np.mean(lr)
    return np.concatenate([lr, np.log(np.maximum(ckm,1e-30)/PDG_CKM)])

P52_UNIT, P52_PSS, OLD_C4 = {}, [], []
for op in OP_LIST:
    for merc in (False, True):
        r3c = sum(1 for P in PAIRS if (lambda mu: mu[0]>1e-12*mu[2])(eval_p52(merc,op,P,[0]*7,False,False)[0]))
        js = [eval_p52(merc,op,P,[0]*7,False,False)[3][3] for P in PAIRS]; pss_p = [P for P in PAIRS if P52_NP[merc][op][P]['up_ss'] is not None]
        P52_UNIT[f"{op}{'_M' if merc else ''}"] = dict(up_r3=r3c, J_nz=sum(1 for j in js if j>1e-14), maxJ=round(max(js),6), n_pss=len(pss_p))
        for P in pss_p:
            sol = min((least_squares(res_fn, x0, args=(lambda p,m=merc,o=op,P=P: eval_p52(m,o,P,p),), bounds=([-12,-9,-14,-14,-14,-14,-10],[2,2,4,4,4,4,8]), max_nfev=40, ftol=1e-4, xtol=1e-4) for x0 in ([-6,-3,-4,-2,-1,-2,0],[-3,-1.5,-6,-3,-1,-1,-3])), key=lambda s: float(np.max(np.abs(s.fun))))
            P52_PSS.append((math.exp(float(np.max(np.abs(sol.fun)))), merc, op, P, sol.x))
    for dm in ('TH_3p1_E12', 'only4_E12sgn'):
        sol = min((least_squares(res_fn, x0, args=(lambda p,o=op,d=dm: eval_old(o,d,p),), bounds=([-9,-7,-9,-7,-7,-12],[2,2,4,4,2,4]), max_nfev=80, ftol=1e-5, xtol=1e-5) for x0 in ([-5.6,-2.6,-1,-1,-3.5,0],[-4,-2.5,-1,-2,-3.8,-5])), key=lambda s: float(np.max(np.abs(s.fun))))
        OLD_C4.append((math.exp(float(np.max(np.abs(sol.fun)))), op, dm, sol.x))
for op in OP_LIST:
    u0, um = P52_UNIT[op], P52_UNIT[op+'_M']; bp = min([c for c in P52_PSS if not c[1] and c[2]==op], key=lambda t:t[0]); bm = min([c for c in P52_PSS if c[1] and c[2]==op], key=lambda t:t[0]); bo = min([c for c in OLD_C4 if c[1]==op], key=lambda t:t[0])
    say(f"  {op:14s}: unit_r3=({u0['up_r3']:2d},{um['up_r3']:2d}) Jnz=({u0['J_nz']:2d},{um['J_nz']:2d}) Pss=({u0['n_pss']:2d},{um['n_pss']:2d}) | P52={bp[0]:.3f}x({''.join(bp[3])}) M+P52={bm[0]:.3f}x({''.join(bm[3])}) Old={bo[0]:.3f}x")

p52_bare = sorted([c for c in P52_PSS if not c[1]], key=lambda t:t[0]); p52_merc = sorted([c for c in P52_PSS if c[1]], key=lambda t:t[0]); OLD_C4.sort(key=lambda t:t[0])
def herm70(G):
    H = mp.matrix([[(G[i,j]+mp.conj(G[j,i]))/2 if i!=j else mp.re(G[i,i]) for j in range(3)] for i in range(3)])
    vals, vecs = mp.eigsy(mp.matrix([[mp.re(H[i,j]) for j in range(3)] for i in range(3)])) if all(abs(mp.im(H[i,j]))<mp.mpf('1e-60') for i in range(3) for j in range(3)) else mp.eighe(H)
    idx = sorted(range(3), key=lambda k: mp.re(vals[k])); return [mp.sqrt(max(mp.mpf(0), mp.re(vals[k]))) for k in idx], mp.matrix([[vecs[r,k] for k in idx] for r in range(3)])
def verify_70(kind, merc, op, extra, xs):
    res = {}
    for reg in ('standard', 'bip_g8_tits'):
        if kind == 'p52':
            d = build_p52(reg, op, [extra], merc, True)[extra]; s10, s5b = [mp.exp(mp.mpf(float(xs[0]))),mp.exp(mp.mpf(float(xs[1]))),mp.mpf(1)], [mp.exp(mp.mpf(float(xs[i]))) for i in (2,3,4)]; sP, xi4 = mp.exp(mp.mpf(float(xs[5]))), mp.exp(mp.mpf(float(xs[6])))
            GU = sum(((lambda M5: (lambda M3: M3*M3.H)(mp.matrix([[s10[i]*s10[j]*M5[i,j] for j in range(3)] for i in range(3)]) - xi4*(mp.matrix([[s10[i]*M5[i,3],s10[i]*M5[i,4]] for i in range(3)])*(mp.matrix([[M5[3,3],M5[3,4]],[M5[4,3],M5[4,4]]])**-1)*mp.matrix([[s10[j]*M5[3,j] for j in range(3)],[s10[j]*M5[4,j] for j in range(3)]]))))(d['up'][c]) for c in range(3)), mp.zeros(3,3))
            mk = lambda Mr: mp.matrix([[s10[i]*s5b[j]*Mr[i,j] if j<3 else s10[i]*sP*Mr[i,3] for j in range(4)] for i in range(3)])
            GD, Ml = sum((mk(d['dn'][c])*mk(d['dn'][c]).H for c in range(3)), mp.zeros(3,3)), mk(d['lep'])
        else:
            d = build_old(reg, op, True); s10, s5b, xi4 = [mp.exp(mp.mpf(float(xs[0]))),mp.exp(mp.mpf(float(xs[1]))),mp.mpf(1)], [mp.exp(mp.mpf(float(xs[2]+xs[4]))),mp.exp(mp.mpf(float(xs[3]+xs[4]))),mp.exp(mp.mpf(float(xs[4])))], mp.exp(mp.mpf(float(xs[5])))
            def eff70(Mr, wL, wR, es):
                M3 = mp.matrix([[wL[i]*wR[j]*Mr[i,j] for j in range(3)] for i in range(3)]) - (xi4/es[3])*mp.matrix([[wL[i]*Mr[i,3]*Mr[3,j]*wR[j] for j in range(3)] for i in range(3)])
                if extra=='TH_3p1_E12': [M3.__setitem__((i,i), -es[i]*wL[i]*wR[i]) for i in range(3)]
                return M3
            GU, GD, Ml = sum((eff70(d['u'][c],s10,s10,E12_SGN['u'][c])*eff70(d['u'][c],s10,s10,E12_SGN['u'][c]).H for c in range(3)), mp.zeros(3,3)), sum((eff70(d['d'][c],s10,s5b,E12_SGN['d'][c])*eff70(d['d'][c],s10,s5b,E12_SGN['d'][c]).H for c in range(3)), mp.zeros(3,3)), eff70(d['e'],s5b,s10,E12_SGN['e'])
        mU, UU = herm70(GU); mD, UD = herm70(GD); mL, _ = herm70(Ml*Ml.H); V = UU.H*UD
        res[reg] = ([*mU,*mD,*mL], [abs(V[0,1]),abs(V[1,2]),abs(V[0,2]),abs(mp.im(V[0,1]*V[1,2]*mp.conj(V[0,2])*mp.conj(V[1,1])))])
    td = max(max(abs(a-b)/max(mp.mpf(1),a) for a,b in zip(res['standard'][0],res['bip_g8_tits'][0])), max(abs(a-b) for a,b in zip(res['standard'][1],res['bip_g8_tits'][1])))
    ms = [float(x) for x in res['standard'][0]]; sc = math.exp(sum(math.log(p/b) for p,b in zip(ms, MEAS_PDG))/9)
    return float(td), max([fac(p/sc,b) for p,b in zip(ms,MEAS_PDG)]+[fac(float(res['standard'][1][k]),PDG_CKM[k]) for k in range(4)]), [float(x) for x in res['standard'][1]], [p/sc for p in ms]

say("\n  [Top 3 Winners Polished & Verified at 70-dps mpmath + std == bip_g8_tits]:")
TOP3, WIN_OUT = [('p52',False,p52_bare[0][2],p52_bare[0][3],p52_bare[0][4]), ('p52',True,p52_merc[0][2],p52_merc[0][3],p52_merc[0][4]), ('old',False,OLD_C4[0][1],OLD_C4[0][2],OLD_C4[0][3])], []
for kind, merc, op, extra, xs0 in TOP3:
    lo, hi = ([-12,-9,-14,-14,-14,-14,-10],[2,2,4,4,4,4,8]) if kind=='p52' else ([-9,-7,-9,-7,-7,-12],[2,2,4,4,2,4])
    fn = (lambda p, m=merc, o=op, e=extra: eval_p52(m,o,e,p)) if kind=='p52' else (lambda p, o=op, e=extra: eval_old(o,e,p))
    sol = least_squares(res_fn, xs0, args=(fn,), bounds=(lo, hi), max_nfev=300, ftol=1e-11, xtol=1e-11)
    td, a13, ckm, ms70 = verify_70(kind, merc, op, extra, sol.x); assert td < 1e-50, td
    say(f"    {kind}{'+M' if merc else ''} {op:14s} ({''.join(extra) if kind=='p52' else extra}): all13_70={a13:.4f}x | tits_diff={td:.2e} | V=({ckm[0]:.4f},{ckm[1]:.4f},{ckm[2]:.5f}) |J|={ckm[3]:.3e} | m/PDG={[round(x/y,2) for x,y in zip(ms70,MEAS_PDG)]}")
    WIN_OUT.append(dict(kind=kind, merc=merc, op=op, extra=''.join(extra) if kind=='p52' else extra, all13_70=a13, tits_diff=td, ckm=ckm, masses_scaled=ms70))
say(f"\nElapsed: {time.time()-T0:.2f}s")
with open(os.path.join(HERE, 'out.txt'), 'w') as f: f.write('\n'.join(LOG)+'\n')
with open(os.path.join(HERE, 'results.json'), 'w') as f:
    json.dump(dict(elapsed_s=round(time.time()-T0,2), g8_errs=g8_errs, part1_rels=P1_RELS, conj_res=CONJ_RES, sector_asym=SEC_ASYM, p52_unit=P52_UNIT,
                   p52_bare_top10=[(round(m,4),op,''.join(P)) for m,_,op,P,_ in p52_bare[:10]], p52_merc_top10=[(round(m,4),op,''.join(P)) for m,_,op,P,_ in p52_merc[:10]],
                   old_c4_top10=[(round(m,4),op,dm) for m,op,dm,_ in OLD_C4[:10]], top3_verified=WIN_OUT), f, indent=2)
