"""Run 2026: 16-obs P-seesaw + Mercator Modem + PMNS Anchor Probe (Plain 5-2 & old_label Copy-4)."""
import sys; sys.dont_write_bytecode = True
import os, json, time, itertools, math, warnings, numpy as np, scipy.linalg as la, sympy as sp, mpmath as mp
from scipy.optimize import least_squares; from sympy import Matrix, Poly, Symbol
warnings.filterwarnings('ignore', category=la.LinAlgWarning)
mp.mp.dps = 70; T0 = time.time(); HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(os.path.dirname(HERE))
if ROOT not in sys.path: sys.path.insert(0, ROOT)
_f68 = os.path.join(ROOT, 'sims/run1968/run.py'); _ns = {'__file__': _f68}
exec(compile(open(_f68).read()[:open(_f68).read().index("say('Run 1968.")], 'p68', 'exec'), _ns)
globals().update({k: _ns[k] for k in ('TL','OL','gNi','PN','IDX','places','cls','ckey','PAIRS','L0','LB0','EPS0','QU','UC','QD','DC','EC','LM','IDL','sgm','tits','is_auto','add','sub')})
from physics import e8, tick, spacetime
R_LIST = list(e8.ROOTS); R_SET = set(R_LIST); C8 = Matrix(e8.CARTAN.tolist()); eps = EPS0
x_s, t_s, u_s = Symbol('x'), Symbol('t'), Symbol('u'); U0_MP = 2*mp.cos(mp.pi/30); U0_F = float(U0_MP)
MIN_T, MIN_U = Poly(t_s**4+t_s**3-4*t_s**2-4*t_s+1, t_s, domain='QQ'), Poly(u_s**8-7*u_s**6+14*u_s**4-8*u_s**2+1, u_s, domain='QQ')
red_t = lambda e: sp.rem(Poly(sp.expand(e), t_s, domain='QQ'), MIN_T).as_expr(); red_u = lambda e: sp.rem(Poly(sp.expand(e), u_s, domain='QQ'), MIN_U).as_expr()
refl = lambda C, i0: Matrix(C.shape[0], C.shape[0], lambda r, c: (1 if r==c else 0)-(C[r,c] if r==i0 else 0))
def cox(C, o1): M = sp.eye(C.shape[0]); [M := refl(C, i-1)*M for i in o1]; return M
std_N = lambda N: [i for i in (4,2,3,5,1,6,7,8) if i<=N]+list(range(9,N+1))
def bip_N(N): col = {4:0,2:1,3:1,5:1,1:0}; [col.__setitem__(i, 1-col[i-1]) for i in range(6,N+1)]; return [i for i in range(1,N+1) if col[i]==1]+[i for i in range(1,N+1) if col[i]==0]
LAM = {}
for n in range(13, 39):
    ce, _ = sp.div(Poly(x_s**(n-2)*(x_s**3-x_s-1)+(x_s**3+x_s**2-1), x_s), Poly(x_s-1, x_s), x_s)
    for f, _ in sp.factor_list(ce.as_expr())[1]:
        fp = Poly(f, x_s); rts = fp.nroots(n=25)
        if any(abs(abs(complex(r))-1)>1e-8 for r in rts): LAM[n] = mp.findroot(lambda z: sum(mp.mpf(int(c))*(z**i) for i,c in enumerate(reversed(fp.all_coeffs()))), max(float(r.as_real_imag()[0]) for r in rts if abs(sp.im(r))<1e-18), tol=mp.mpf(10)**(-65)); break
DIST_MP = {9:mp.mpf(1),12:mp.mpf(1),13:LAM[13],18:mp.fprod([LAM[j] for j in range(13,19)]),25:mp.fprod([LAM[j] for j in range(13,26)]),38:mp.fprod([LAM[j] for j in range(13,39)])}
SQRT_MP = {k: mp.sqrt(v) for k, v in DIST_MP.items()}; LAM38_F = float(LAM[38])
t1 = u_s**2-2; su = lambda e: red_u(e**7-7*e**5+14*e**3-7*e); TM_U = {1:t1,7:su(t1),11:su(su(t1)),13:su(su(su(t1)))}
SM_U = {1:-u_s**7+7*u_s**5-13*u_s**3+4*u_s, 7:u_s, 11:u_s**7-7*u_s**5+14*u_s**3-7*u_s, 13:2*u_s**7-13*u_s**5+22*u_s**3-7*u_s}
idt = sp.invert(Poly(4*t_s**3+3*t_s**2-8*t_s-4, t_s, domain='QQ'), MIN_T, domain='QQ').as_expr(); C_T = [red_t(p*idt) for p in (t_s**3+t_s**2-4*t_s-4,t_s**2+t_s-4,t_s+1,1)]

def build_ops(onm):
    ofn = std_N if onm=='standard' else bip_N; wd = tuple(tick.STANDARD_ORDER) if onm=='standard' else (2,3,5,7,0,1,4,6,8)
    c8 = cox(C8, ofn(8)); c8i = c8.inv(); J8 = c8+c8i; K8 = 5*sp.eye(8)+4*J8+2*J8*J8; K8i = (-K8**3+34*K8**2-336*K8+1294*sp.eye(8))/sp.Integer(1711); Jp = [sp.eye(8),J8,J8*J8,J8*J8*J8]; Jm = sp.zeros(8,8)
    for m in (1,7,11,13): Jm = (Jm+red_u(sp.invert(Poly(SM_U[m],u_s,domain='QQ'),MIN_U).as_expr())*(c8-c8i)*sum((red_u(C_T[k].subs(t_s,TM_U[m]))*Jp[k] for k in range(4)),sp.zeros(8,8)).applyfunc(red_u)).applyfunc(red_u)
    def pkt(N, m):
        CN = Matrix(spacetime.cartan(N)); MN = cox(CN, ofn(N)); PM = sp.zeros(N,N); [PM := PM*MN+c*sp.eye(N) for c in Poly(sp.cyclotomic_poly(m,x_s),x_s,domain='QQ').all_coeffs()]
        B = Matrix.vstack(*[(v*sp.ilcm(*[sp.fraction(e)[1] for e in v])).T for v in PM.nullspace()]); PR = B.T*(B*CN*B.T).inv()*B*CN; return CN, MN, PR, (CN*PR)[:8,:8]
    C13, c13, PR13, Q13 = pkt(13,8); Q13J = (C13*c13*c13*PR13)[:8,:8]; _, _, _, Q18 = pkt(18,12); QK, QK2 = C8*K8i, C8*K8i*K8i
    spcs = {'K8inv':(QK,(QK*Jm).applyfunc(red_u)), 'Q18':(Q18,(Q18*Jm).applyfunc(red_u)), 'Q18_skew':(Q18,(((Q18*Jm)-(Q18*Jm).T)/2).applyfunc(red_u)), '13_J13':(Q13,Q13J), 'I_plus_13J13':(C8+Q13,(C8*Jm+Q13J).applyfunc(red_u))}
    to_mp = lambda M: mp.matrix([[sum((mp.mpf(int(Poly(red_u(M[i,j]),u_s,domain='QQ').nth(k).p))/int(Poly(red_u(M[i,j]),u_s,domain='QQ').nth(k).q))*(U0_MP**k) for k in range(8)) for j in range(8)] for i in range(8)])
    to_np = lambda M: np.array([[float(M[i,j].subs(u_s, U0_F)) for j in range(8)] for i in range(8)], dtype=np.float64)
    q1_mp, q2_mp = to_mp(QK), to_mp(QK2); orb_mp = {r: 1-2*((mp.matrix(r).T*q2_mp*mp.matrix(r))[0,0]/(mp.matrix(r).T*q1_mp*mp.matrix(r))[0,0]) for r in R_LIST}
    return dict(c8=c8, W=Matrix(tick.tick_matrix(wd).tolist()), MP={k:(to_mp(R),to_mp(I)) for k,(R,I) in spcs.items()}, NP={k:to_np(R)+1j*to_np(I) for k,(R,I) in spcs.items()}, orb_mp=orb_mp, orb_f={r:float(v) for r,v in orb_mp.items()})
ORD = {nm: build_ops(nm) for nm in ('standard', 'bipartite')}

EDGES = [(1,3),(3,4),(4,2),(4,5),(5,6),(6,7),(7,8)]
def find_conj(o1, o2):
    ori = lambda o: tuple(0 if o.index(u)<o.index(v) else 1 for u,v in EDGES); adj = {v:[(i,v2 if u==v else u) for i,(u,v2) in enumerate(EDGES) if v in (u,v2)] for v in range(1,9)}; q, vis = [(ori(o1),[])], {ori(o1)}
    while q:
        cur, wl = q.pop(0)
        if cur==ori(o2): g = sp.eye(8); [g := refl(C8,nd-1)*g for nd in wl]; return g, wl
        for v in range(1,9):
            ds = [(cur[i]==0 if EDGES[i][0]==v else cur[i]==1) for i,_ in adj[v]]
            if all(ds) or not any(ds): nx = list(cur); [nx.__setitem__(i, 1-nx[i]) for i,_ in adj[v]]; (vis.add(tuple(nx)), q.append((tuple(nx), wl+[v]))) if tuple(nx) not in vis else None
hp, hw = find_conj(std_N(8), bip_N(8)); bs, bb = Matrix(8,1,list(tick.day_vector(tuple(tick.STANDARD_ORDER)))), Matrix(8,1,list(tick.day_vector((2,3,5,7,0,1,4,6,8))))
g8, gw = next((hp*(ORD['standard']['c8']**k), list(std_N(8))*k+list(hw)) for k in range(30) if hp*(ORD['standard']['c8']**k)*ORD['standard']['W']*(hp*(ORD['standard']['c8']**k)).inv()==ORD['bipartite']['W'] and hp*(ORD['standard']['c8']**k)*bs==bb)
g8_np = np.array(g8.tolist(), dtype=np.int64); g8_map = {r: e8.act(g8_np, r) for r in R_LIST}; g8_tits = IDL
[g8_tits := tits(tuple(1 if j==nd-1 else 0 for j in range(8)), eps)*g8_tits for nd in gw]
assert is_auto(g8_tits, eps) and all(g8_tits.img[r][1]==g8_map[r] for r in R_LIST); g8_eta = {r: g8_tits.img[r][0] for r in R_LIST}

PD_DIR = os.path.join(ROOT, 'sims/run1926/pdg')
def pdgval(f, desc):
    stk = [json.load(open(os.path.join(PD_DIR, f+'.json')))]
    while stk:
        o = stk.pop()
        if isinstance(o, dict) and o.get('description')==desc and o.get('pdg_values'): return o['pdg_values'][0]['value']*{'MeV':1.0,'GeV':1000.0}[o['pdg_values'][0]['unit']]
        stk.extend(o.values() if isinstance(o, dict) else (o if isinstance(o, list) else ()))
MEAS_PDG = {'u':pdgval('Q002','u-QUARK MASS'),'c':pdgval('Q004','c-QUARK MASS'),'t':pdgval('Q007','t-Quark Mass (Direct Measurements)'),'d':pdgval('Q001','d-QUARK MASS'),'s':pdgval('Q003','s-QUARK MASS'),'b':pdgval('Q005','b-QUARK MASS'),'e':pdgval('S003','e MASS'),'mu':pdgval('S004','mu MASS'),'tau':pdgval('S035','tau MASS')}
MZ_MEM = {'u':1.27,'c':619.0,'t':171700.0,'d':2.90,'s':55.0,'b':2890.0,'e':0.48657,'mu':102.718,'tau':1746.24}; PDG_CKM = dict(Vus=0.22517,Vcb=0.04189,Vub=0.003763,J=3.16e-5)
_s67 = {p['pdgid']:p for p in json.load(open(os.path.join(PD_DIR,'S067.json')))['summaries']['properties']}; _dm21, _dm32 = _s67['S067DM3']['pdg_values'][0]['value'], [v for v in _s67['S067DM1']['pdg_values'] if 'normal' in v.get('comment','').lower()][0]['value']
PDG_NU = dict(r21_31=_dm21/(_dm21+_dm32), s2_12=_s67['S067P12']['pdg_values'][0]['value'], s2_23=[v for v in _s67['S067P23']['pdg_values'] if 'normal' in v.get('comment','').lower()][0]['value'], s2_13=_s67['S067P13']['pdg_values'][0]['value'])
tgts_of = lambda M: np.array([M['c']/M['u'],M['t']/M['c'],M['s']/M['d'],M['b']/M['s'],M['mu']/M['e'],M['tau']/M['mu'],M['b']/M['t'],M['tau']/M['b']], float)
TGTS, fac = {'PDG':tgts_of(MEAS_PDG),'MZ':tgts_of(MZ_MEM)}, (lambda a, b: max(a/b, b/a) if (a>0 and b>0) else 1e9)
CKM_T, NU_T = np.array([PDG_CKM['Vus'],PDG_CKM['Vcb'],PDG_CKM['Vub'],PDG_CKM['J']]), np.array([PDG_NU['s2_12'],PDG_NU['s2_23'],PDG_NU['s2_13'],PDG_NU['r21_31']])
NAMES16 = ['c/u','t/c','s/d','b/s','mu/e','tau/mu','b/t','tau/b','Vus','Vcb','Vub','|J_CKM|','s2_12','s2_23','s2_13','r21/31']

L0_L, LB0_L, S20_L = [L0[p] for p in PAIRS], [LB0[p] for p in PAIRS], sorted([r for r in R_LIST if cls(r)=='mover'], key=lambda r:[IDX[p] for p in places(r)])
P_L0, P_LB0, PIDX = {L0[p]:p for p in PAIRS}, {LB0[p]:p for p in PAIRS}, {p:i for i,p in enumerate(PAIRS)}; LM_P = {places(r):r for r in LM}; W_ROOT = next(iter({sub(LM_P[p], L0[p]) for p in PAIRS}))
PMIR = {'3':9,'2':13,'1':18,'X':25,'4':38}; R_ST = {r:max(i+1 for i in range(8) if r[i]!=0) for r in R_LIST}; S_MIR = {1:9,2:9,3:9,4:9,5:13,6:18,7:25,8:38}
mir_of = lambda r, rl: S_MIR[R_ST[r]] if rl=='root_storey' else max(PMIR[p] for p in places(r))
NEU_D = [(i,j,a,b,e8.neg(add(a,b)),PIDX[P_L0.get(e8.neg(add(a,b)),P_LB0.get(e8.neg(add(a,b))))],e8.neg(add(a,b)) in P_LB0) for i,a in enumerate(L0_L+LB0_L) for j,b in enumerate(S20_L) if e8.inner(a,b)==-1]
S20_I = {r:j for j,r in enumerate(S20_L)}; NEU_M = [(i,j,a,b,e8.neg(add(a,b))) for i,a in enumerate(S20_L) for j,b in enumerate(S20_L) if e8.inner(a,b)==-1 and e8.neg(add(a,b)) in S20_I]
NU_OLD_I = [PIDX[p] for p in (('1','X'),('2','X'),('3','X'))]; NU_GEN_OF_PI = {PIDX[('1','X')]:0, PIDX[('2','X')]:1, PIDX[('3','X')]:2, PIDX[('4','X')]:3}
orb_wt = lambda fn, uL, uR, mpm=False: (1.0 if not fn else (lambda u: (1+u)**2 if fn=='psi2' else (max(mp.mpf('1e-65') if mpm else 1e-30, 1-u*u) if fn=='sech2' else (1-u)/(1+u)))((uL-uR)/(1-uL*uR)))

NEU_BASE = {}
def build_neu_np(op, bg, lr, usq, mss, w5_vec=None, bH=1.0):
    key = (op, bg, lr, usq, mss)
    if key not in NEU_BASE:
        Hm = ORD['standard']['NP'][op]; sc = {k:float((SQRT_MP if usq else DIST_MP)[k]) for k in DIST_MP}
        w10 = np.array([1.0]*10 if bg=='uniform' else [float(DIST_MP[mir_of(L0[p],'max_place' if bg=='h_mir_max' else 'root_storey')]) for p in PAIRS], dtype=np.complex128)
        B0 = np.zeros((20,20), dtype=np.complex128); [B0.__setitem__((i,j), B0[i,j]+eps(a,b)*sgm(eps,h)*(np.conj(w10[pi]) if ilb else w10[pi])*(np.array(a)@Hm@np.array(b))*(sc[mir_of(a,lr)]*sc[mir_of(b,lr)] if lr else 1.0)) for i,j,a,b,h,pi,ilb in NEU_D]
        if mss=='none': Mi = None
        else: Mss = np.zeros((20,20), dtype=np.complex128); [Mss.__setitem__((i,j), Mss[i,j]+eps(a,b)*sgm(eps,s)*(np.array(a)@Hm@np.array(b))*(sc[mir_of(a,lr)]*sc[mir_of(b,lr)] if lr else 1.0)) for i,j,a,b,s in NEU_M]; Mi = la.inv(Mss)
        NEU_BASE[key] = (B0, Mi, w10)
    B0, Mi, w10 = NEU_BASE[key]; rw = np.array([w5_vec[NU_GEN_OF_PI[i%10]] if (i%10) in NU_GEN_OF_PI else bH for i in range(20)], float) if w5_vec is not None else np.ones(20)
    B = rw[:,None]*B0; Me = B if Mi is None else (-B@Mi@B.conj().T); U, sv, _ = la.svd(Me); G20i = (U*(1.0/np.maximum(sv,1e-140)**2))@U.conj().T
    G10 = la.pinvh(0.5*(G20i[:10,:10]+G20i[:10,:10].conj().T)); _, U10 = np.linalg.eigh(0.5*(G10+G10.conj().T)); return G20i, {'bg':w10/la.norm(w10), 'Schur10_eig0':U10[:,0]/la.norm(U10[:,0])}

COLS3 = sorted(set(ckey(r) for r in R_LIST if TL[r].kind=='Q')); qset = lambda k,q,c,opp=False: sorted([e8.neg(r) if opp else r for r in R_LIST if TL[r].kind==k and TL[r].charge==q and ckey(r)==c], key=lambda r:[IDX[p] for p in places(r)])
QUc, UCc, QDc, DCc = [qset('Q',sp.Rational(2,3),c) for c in COLS3], [qset('ubar(u)',sp.Rational(2,3),c,True) for c in COLS3], [qset('Q',sp.Rational(-1,3),c) for c in COLS3], [qset('dbar',sp.Rational(-1,3),c,True) for c in COLS3]
get_pl = lambda pool, pls: [[r for r in pool if places(r)==(pl if isinstance(pl,tuple) else (pl,))][0] for pl in pls]
W_TICK = next(iter({sub(get_pl(QDc[0], PN)[i], get_pl(QUc[0], PN)[i]) for i in range(5)})); H_UP_ALL = set(LB0.values())

def score16(mU, mD, mL, UU, UD, Ue, Unu, r21, cs=0, scn='PDG'):
    V = UU.conj().T @ UD; Up = Ue.conj().T @ Unu; s13 = float(abs(Up[0,2])**2); s12 = float(abs(Up[0,1])**2)/max(1e-30,1-s13); s23 = float(abs(Up[1,2])**2)/max(1e-30,1-s13)
    if mU[0]<=1e-18*mU[2] or mD[0]<=1e-18*mD[2] or mL[0]<=1e-18*mL[2]: return 1e9, np.ones(16)*1e9, np.zeros(16)
    ckm = (abs(V[0,1]),abs(V[1,2]),abs(V[0,2]),float(np.imag(V[0,1]*V[1,2]*np.conj(V[0,2])*np.conj(V[1,1]))))
    preds = np.array([mU[1]/mU[0],mU[2]/mU[1],mD[1]/mD[0],mD[2]/mD[1],mL[1]/mL[0],mL[2]/mL[1],(mD[2]/mU[2])/(LAM38_F**cs),mL[2]/mD[2],ckm[0],ckm[1],ckm[2],abs(ckm[3]),s12,s23,s13,r21])
    tgts = np.concatenate([TGTS[scn], CKM_T, NU_T]); facs = np.maximum(preds/tgts, tgts/preds); return float(np.max(facs)), facs, preds

p34_cands = []
for bg, lr, usq, mss in itertools.product(('uniform','h_mir_root','h_mir_max'), (None,'max_place','root_storey'), (False,True), ('none','s20_bracket')):
    G20i, v10s = build_neu_np('13_J13', bg, lr, usq, mss); P = ('3','4'); Pc = [p for p in PN if p not in P]; Pcp = [tuple(c) for c in itertools.combinations(Pc,2)]; pi_l = [PIDX[pr] for pr in Pcp]
    Gnu = la.inv(G20i[np.ix_(pi_l,pi_l)]); evn, Unu = np.linalg.eigh(0.5*(Gnu+Gnu.conj().T)); r21 = float((evn[1]-evn[0])/max(1e-30,evn[2]-evn[0])); Hm = ORD['standard']['NP']['13_J13']; sc = {k:float((SQRT_MP if usq else DIST_MP)[k]) for k in DIST_MP}; v10 = v10s['bg']; Ls = np.zeros((3,3), dtype=np.complex128)
    [Ls.__setitem__((i,j), Ls[i,j]+eps(W_ROOT,L0[Pcp[j]])*eps(a,b)*sgm(eps,e8.neg(add(a,b)))*v10[PIDX[P_L0[e8.neg(add(a,b))]]]*(np.array(a)@Hm@np.array(b))*(sc[mir_of(b,lr)] if lr else 1.0)) for i,a in enumerate(get_pl(EC,Pc)) for j,b in enumerate(get_pl(LM,Pcp)) if e8.inner(a,b)==-1 and e8.neg(add(a,b)) in {L0[P]}]
    _, Ue = np.linalg.eigh(Ls.conj().T@Ls); Up = Ue.conj().T@Unu; s13=abs(Up[0,2])**2; fp=max(fac(abs(Up[0,1])**2/(1-s13),PDG_NU['s2_12']),fac(abs(Up[1,2])**2/(1-s13),PDG_NU['s2_23']),fac(s13,PDG_NU['s2_13']),fac(r21,PDG_NU['r21_31']))
    p34_cands.append((fp, f"A4_13J13_34_{bg[:3]}_{str(lr)[:3]}_{'s' if usq else 'p'}_{mss[:2]}", bg, '13_J13', lr, usq, mss, P))
p34_cands.sort(key=lambda x:x[0])
ANCHORS_A = [('A1_K8inv_4X','uniform','K8inv','max_place',True,'s20_bracket',('4','X')),('A2_Q18s_24','uniform','Q18_skew','max_place',True,'none',('2','4')),('A3_Ip13J_24','h_mir_root','I_plus_13J13','root_storey',True,'s20_bracket',('2','4')), p34_cands[0][1:], p34_cands[1][1:]]
print(f"RUN 2026 ({time.time()-T0:.2f}s setup) | 13_J13 P=34 top PMNS anchor={p34_cands[0][0]:.2f}x ({p34_cands[0][1]})", flush=True)

PA_TOP, PA_10ONLY = [], []
for aname, bg, op, lr, usq, mss, P in ANCHORS_A:
    Pc = [p for p in PN if p not in P]; Pcp = [tuple(c) for c in itertools.combinations(Pc,2)]; G20i, v10s = build_neu_np(op, bg, lr, usq, mss)
    pi_l = [PIDX[pr] for pr in Pcp]; Gnu = la.inv(G20i[np.ix_(pi_l,pi_l)]); evn, Unu = np.linalg.eigh(0.5*(Gnu+Gnu.conj().T)); r21 = float((evn[1]-evn[0])/max(1e-30,evn[2]-evn[0]))
    Hm = ORD['standard']['NP'][op]; sc = {k:float((SQRT_MP if usq else DIST_MP)[k]) for k in DIST_MP}; orb = ORD['standard']['orb_f']
    for vs, orbn in itertools.product(('bg', 'Schur10_eig0'), ('none', 'psi2', 'sech2', 'N')):
        v10 = v10s[vs]
        def mk(rows, cols, Hs, cal=None, ru=None, is_lep=False): return np.array([[sum(((eps(W_TICK,ru[i]) if ru else 1)*(eps(W_ROOT,cal[j]) if cal else 1)*eps(a,b)*sgm(eps,e8.neg(add(a,b)))*(np.conj(v10[PIDX[P_LB0[e8.neg(add(a,b))]]]) if e8.neg(add(a,b)) in P_LB0 else v10[PIDX[P_L0[e8.neg(add(a,b))]]])*(np.array(a)@Hm@np.array(b))*(sc[mir_of(b,lr)] if lr else 1.0)*orb_wt(None if orbn=='none' else orbn, orb[b if is_lep else a], orb[a if is_lep else b]) for _ in (0,) if e8.inner(a,b)==-1 and e8.neg(add(a,b)) in Hs), 0.0+0j) for j,b in enumerate(cols)] for i,a in enumerate(rows)], dtype=np.complex128)
        qu5, uc5, qd3, dc4 = [get_pl(QUc[c],Pc+list(P)) for c in range(3)], [get_pl(UCc[c],Pc+list(P)) for c in range(3)], [get_pl(QDc[c],Pc) for c in range(3)], [get_pl(DCc[c],Pcp+[P]) for c in range(3)]
        U5 = [mk(qu5[c],uc5[c],H_UP_ALL) for c in range(3)]
        if any(abs(la.det(m[3:5,3:5]))<1e-12 for m in U5): continue
        U3, Uss = [m[:3,:3] for m in U5], [m[:3,3:5]@la.inv(m[3:5,3:5])@m[3:5,:3] for m in U5]
        Dw0, Ds0 = [mk(qd3[c],dc4[c],{L0[P]}|{L0[pr] for pr in Pcp},None,qu5[c][:3]) for c in range(3)], [mk(qd3[c],dc4[c][:3],{L0[P]},None,qu5[c][:3]) for c in range(3)]
        Lw0, Ls0 = mk(get_pl(EC,Pc),get_pl(LM,Pcp+[P]),{L0[P]}|{L0[pr] for pr in Pcp},[L0[pr] for pr in Pcp+[P]],None,True), mk(get_pl(EC,Pc),get_pl(LM,Pcp),{L0[P]},[L0[pr] for pr in Pcp],None,True)
        def eval_p(ex10, ex5b, kxi, ut, dt, lt, scn='PDG'):
            s10, s5b, xi4 = LAM38_F**np.array(ex10,float), LAM38_F**np.array(ex5b,float), LAM38_F**float(kxi)
            GU = sum(((s10[:,None]*s10[None,:])*(U3[c]-xi4*Uss[c]))@((s10[:,None]*s10[None,:])*(U3[c]-xi4*Uss[c])).conj().T for c in (range(3) if ut=='U_tr' else [0])); evU, UU = np.linalg.eigh(0.5*(GU+GU.conj().T))
            GD = sum((s10[:,None]*M*(s5b if dt=='Dw' else s5b[:3])[None,:])@(s10[:,None]*M*(s5b if dt=='Dw' else s5b[:3])[None,:]).conj().T for M in (Dw0 if dt=='Dw' else Ds0)); evD, UD = np.linalg.eigh(0.5*(GD+GD.conj().T))
            Lm_s = s10[:,None]*Ls0*s5b[:3][None,:]; _, Ue = np.linalg.eigh(Lm_s.conj().T@Lm_s); Lm = (s10[:,None]*Lw0*s5b[None,:]) if lt=='Lw' else Lm_s; evL, _ = np.linalg.eigh(Lm@Lm.conj().T)
            return score16(np.sqrt(np.maximum(evU,0)), np.sqrt(np.maximum(evD,0)), np.sqrt(np.maximum(evL,0)), UU, UD, Ue, Unu, r21, 0, scn)
        for ut, dt, lt in (('U_tr','Dw','Lw'),('U_tr','Ds','Ls'),('U_c0','Dw','Lw')):
            PA_10ONLY.append(min(((eval_p(pr,(0,0,0,0),kxi,ut,dt,lt)[0], aname, vs, orbn, ut, dt, lt, pr, kxi) for k1 in (0,4,8,12,16) for k2 in (k1+4,k1+8,k1+12,24) for pr in itertools.permutations((0,k1,k2)) for kxi in (0,-4,4)), key=lambda t:t[0]))
            res = least_squares(lambda x: np.log(np.maximum(eval_p((x[0],x[1],0),(x[2],x[3],x[4],x[5]),x[6],ut,dt,lt)[1],1e-30)), [-8.,-4.,-6.,-3.,0.,0.,0.], bounds=([-26,-26,-26,-26,-26,-26,-16],[26,26,26,26,26,26,16]), max_nfev=45, ftol=1e-4, xtol=1e-4); xr = [int(round(v)) for v in res.x]
            for _ in range(2): [xr := (c if eval_p((c[0],c[1],0),tuple(c[2:6]),c[6],ut,dt,lt)[0] < eval_p((xr[0],xr[1],0),tuple(xr[2:6]),xr[6],ut,dt,lt)[0] else xr) for idx in range(7) for d in (-1, 1) for c in ([xr[k]+(d if k==idx else 0) for k in range(7)],)]
            for scn in ('PDG', 'MZ'): m16, f16, p16 = eval_p((xr[0],xr[1],0), tuple(xr[2:6]), xr[6], ut, dt, lt, scn); PA_TOP.append((m16, scn, aname, vs, orbn, ut, dt, lt, (xr[0],xr[1],0), tuple(xr[2:6]), xr[6], f16, p16))
PA_10ONLY.sort(key=lambda x:x[0]); PA_TOP.sort(key=lambda x:x[0]); PA_ORB_NONE, PA_ORB_MOD = min((r[0] for r in PA_TOP if r[4]=='none' and r[1]=='PDG'), default=9e9), min((r[0] for r in PA_TOP if r[4]!='none' and r[1]=='PDG'), default=9e9)
print(f"Part A done in {time.time()-T0:.2f}s | 10-only={PA_10ONLY[0][0]:.3f}x | 10+5bar: none={PA_ORB_NONE:.3f}x vs orbLR={PA_ORB_MOD:.3f}x", flush=True)

Lo, Ro = {'e':[],'d':[],'u':[]}, {'e':[],'d':[],'u':[]}
[Lo[OL[r].kind].append(r) if OL[r].kind in Lo else (Ro[OL[r].kind[:-2]].append(r) if OL[r].kind.endswith('^c') and OL[r].kind[:-2] in Ro else None) for r in R_LIST if OL[r].generation and OL[r].generation>0]
colw = lambda l: l.colour if isinstance(l.colour, tuple) else (0,0); S13 = e8.S[1]@e8.S[3]; u0s = [r for r in Lo['u'] if OL[r].generation==1 and colw(OL[r])==sorted({colw(OL[x]) for x in Lo['u']})[0]][0]
ocols = [colw(OL[u0s]), colw(OL[e8.act(S13,u0s)]), colw(OL[e8.act(S13,e8.act(S13,u0s))])]
Eo4, ECo4 = sorted(Lo['e'],key=lambda r:OL[r].generation), sorted(Ro['e'],key=lambda r:OL[r].generation)
Do4, Uo4 = [sorted([r for r in Lo['d'] if colw(OL[r])==c],key=lambda r:OL[r].generation) for c in ocols], [sorted([r for r in Lo['u'] if colw(OL[r])==c],key=lambda r:OL[r].generation) for c in ocols]
part_o = lambda ll, rp: [[b for b in rp if OL[b].generation==g and any(e8.neg(add(a,b)) in R_SET for a in ll)][0] for g in (1,2,3,4)]; DCo4, UCo4, W_OLD = [part_o(dl,Ro['d']) for dl in Do4], [part_o(ul,Ro['u']) for ul in Uo4], (0,-1,0,0,0,0,0,0)
C12 = np.array(spacetime.cartan(12), dtype=np.int64); f12 = [(i,j) for i in range(12) for j in range(12) if i<j and C12[i,j]==-1]; eps12 = lambda a,b: -1 if (sum(a[i]*b[i] for i in range(12))+sum(a[i]*b[j] for i,j in f12))%2 else 1; n1, n2 = spacetime.null_links(12)[0], spacetime.null_links(12)[1]
e12s = lambda a8, b8: (lambda A,B: eps12(A,B)*eps12(tuple(-(u+v) for u,v in zip(A,B)),tuple(u+v for u,v in zip(A,B))))(tuple(u+v for u,v in zip(list(a8)+[0]*4,n1)), tuple(u+v for u,v in zip(list(b8)+[0]*4,n2)))
E12_S = {'e':[e12s(Eo4[i],ECo4[i]) for i in range(4)], 'd':[[e12s(Do4[c][i],DCo4[c][i]) for i in range(4)] for c in range(3)], 'u':[[e12s(Uo4[c][i],UCo4[c][i]) for i in range(4)] for c in range(3)]}

PB_CFGS = [('h_mir_root','root_storey',True,'s20_bracket'), ('uniform','max_place',True,'none'), ('uniform','max_place',True,'s20_bracket')]
w10_exps = [(0,k1,k2,k3) for k1 in range(4,22,4) for k2 in range(k1+2,30,4) for k3 in (k2,k2+6)]; W10_O = np.array([[LAM38_F**e for e in ex] for ex in w10_exps], float); N10 = len(W10_O)
w5b_exps = [(0,b1,b2,b3) for b1 in (0,4,8) for b2 in (b1,b1+4) for b3 in (b2,b2+4)]; PB_TOP = []
for op in ('Q18', 'Q18_skew', '13_J13', 'I_plus_13J13'):
    Hm = ORD['standard']['NP'][op]; basins = []
    for cfg in PB_CFGS:
        bg, lr, usq, mss = cfg
        for b_in40, bnu, bHk in ([(False,(0,0,0,0),0)] + [(True,(0,b1,b2,b2),bh) for b1 in (-1,0,1) for b2 in (-1,0,1) for bh in (0,4)]):
            G20i, v10s = build_neu_np(op, bg, lr, usq, mss, np.array([LAM38_F**e for e in bnu], float) if b_in40 else None, LAM38_F**bHk)
            Gno = la.inv(G20i[np.ix_(NU_OLD_I, NU_OLD_I)]); evno, Unuo = np.linalg.eigh(0.5*(Gno+Gno.conj().T)); r21o = float((evno[1]-evno[0])/max(1e-30,evno[2]-evno[0]))
            if fac(r21o, PDG_NU['r21_31']) > 6.0: continue
            for vt in ('Schur10_eig0', 'bg'):
                vm = v10s[vt]; mko = lambda rows, cols, ru=None: np.array([[sum(((eps(W_OLD,ru[i]) if ru else 1)*eps(a,b)*sgm(eps,e8.neg(add(a,b)))*(np.conj(vm[PIDX[P_LB0[e8.act(gNi,e8.neg(add(a,b)))]]]) if e8.act(gNi,e8.neg(add(a,b))) in P_LB0 else vm[PIDX[P_L0[e8.act(gNi,e8.neg(add(a,b)))]]])*(np.array(a)@Hm@np.array(b)) for _ in (0,) if i!=j and e8.inner(a,b)==-1), 0.0+0j) for j,b in enumerate(cols)] for i,a in enumerate(rows)], dtype=np.complex128)
                raw = dict(e=mko(Eo4,ECo4), d=[mko(Do4[c],DCo4[c],Uo4[c]) for c in range(3)], u=[mko(Uo4[c],UCo4[c]) for c in range(3)])
                for L4k in (8, 16, 24):
                    def bs(Mr, wL, wR, sg, L4v=LAM38_F**L4k): M4 = wL[:,:,None]*Mr[None,:,:]*wR[:,None,:]; [M4[:,i,i].__imul__(0).__iadd__(-sg[i]*wL[:,i]*wR[:,i]) for i in range(3)]; M4[:,3,3] = sg[3]*wL[:,3]*wR[:,3]*L4v; return M4[:,:3,:3]-(M4[:,:3,3:4]@M4[:,3:4,:3])/M4[:,3,3][:,None,None]
                    evU, UU = np.linalg.eigh(sum((lambda M:M@M.conj().transpose(0,2,1))(bs(raw['u'][c],W10_O,W10_O,E12_S['u'][c])) for c in range(3))); mU = np.sqrt(np.maximum(evU,0))
                    for w5ex in ([(0,0,0,0)] if b_in40 else w5b_exps):
                        w5b = np.broadcast_to(np.array([LAM38_F**e for e in (bnu if b_in40 else w5ex)], float), (N10,4)); Le = bs(raw['e'],w5b,W10_O,E12_S['e']); evL, Ue = np.linalg.eigh(Le@Le.conj().transpose(0,2,1)); mL = np.sqrt(np.maximum(evL,0))
                        Gd = sum((lambda M:M@M.conj().transpose(0,2,1))(bs(raw['d'][c],W10_O,w5b,E12_S['d'][c])) for c in range(3)); evD, UD = np.linalg.eigh(Gd); mD = np.sqrt(np.maximum(evD,0))
                        [basins.append((m16, cfg, vt, L4k, b_in40, bHk, cs, w10_exps[i], bnu if b_in40 else w5ex)) for i in range(N10) for cs in (0, 8) for m16 in (score16(mU[i], mD[i], mL[i], UU[i], UD[i], Ue[i], Unuo, r21o, cs, 'PDG')[0],) if m16 < 50.0]
    basins.sort(key=lambda x:x[0]); seen_b = set()
    for rec in basins:
        if rec[1:7] in seen_b or len(seen_b) >= 4: continue
        seen_b.add(rec[1:7]); _, cfg, vt, L4k, b_in40, bHk, cs, w10i, w5i = rec; bg, lr, usq, mss = cfg
        def eval_b(aex, bex, bHe, csh, scn='PDG'):
            w10v, w5v = LAM38_F**np.array([0.0,aex[0],aex[1],aex[2]]), LAM38_F**np.array([0.0,bex[0],bex[1],bex[2]])
            G20i, v10s = build_neu_np(op, bg, lr, usq, mss, w5v if b_in40 else None, LAM38_F**bHe); Gno = la.inv(G20i[np.ix_(NU_OLD_I, NU_OLD_I)]); evno, Unuo = np.linalg.eigh(0.5*(Gno+Gno.conj().T)); r21o = float((evno[1]-evno[0])/max(1e-30,evno[2]-evno[0])); vm = v10s[vt]
            def mks(rows, cols, wL, wR, sg, ru=None): M4 = np.array([[sum(((eps(W_OLD,ru[i]) if ru else 1)*eps(a,b)*sgm(eps,e8.neg(add(a,b)))*(np.conj(vm[PIDX[P_LB0[e8.act(gNi,e8.neg(add(a,b)))]]]) if e8.act(gNi,e8.neg(add(a,b))) in P_LB0 else vm[PIDX[P_L0[e8.act(gNi,e8.neg(add(a,b)))]]])*(np.array(a)@Hm@np.array(b))*wL[i]*wR[j] for _ in (0,) if i!=j and e8.inner(a,b)==-1), 0.0+0j) for j,b in enumerate(cols)] for i,a in enumerate(rows)], dtype=np.complex128); [M4.__setitem__((i,i), -sg[i]*wL[i]*wR[i]) for i in range(3)]; M4[3,3] = sg[3]*wL[3]*wR[3]*(LAM38_F**L4k); return M4[:3,:3]-M4[:3,3:4]@M4[3:4,:3]/M4[3,3]
            Le = mks(Eo4,ECo4,w5v,w10v,E12_S['e']); evL, Ue = np.linalg.eigh(Le@Le.conj().T); Gd = sum((lambda M:M@M.conj().T)(mks(Do4[c],DCo4[c],w10v,w5v,E12_S['d'][c],Uo4[c])) for c in range(3)); evD, UD = np.linalg.eigh(Gd)
            Gu = sum((lambda M:M@M.conj().T)(mks(Uo4[c],UCo4[c],w10v,w10v,E12_S['u'][c])) for c in range(3)); evU, UU = np.linalg.eigh(Gu); return score16(np.sqrt(np.maximum(evU,0)), np.sqrt(np.maximum(evD,0)), np.sqrt(np.maximum(evL,0)), UU, UD, Ue, Unuo, r21o, csh, scn)
        res = least_squares(lambda x: np.log(np.maximum(eval_b(x[:3],x[3:6],x[6],x[7])[1],1e-30)), [float(w10i[1]),float(w10i[2]),float(w10i[3]),float(w5i[1]),float(w5i[2]),float(w5i[3]),float(bHk),float(cs)], bounds=([0,0,0,-8,-8,-8,-12,-16],[30,30,30,24,24,24,16,16]), max_nfev=45, ftol=1e-4, xtol=1e-4); xr = [int(round(v)) for v in res.x]
        for _ in range(2):
            for idx in range(8):
                for d in (-1, 1): c = list(xr); c[idx] += d; xr = c if eval_b(c[:3],c[3:6],c[6],c[7])[0] < eval_b(xr[:3],xr[3:6],xr[6],xr[7])[0] else xr
        for scn in ('PDG','MZ'): m16, f16, p16 = eval_b(xr[:3],xr[3:6],xr[6],xr[7],scn); PB_TOP.append((m16,scn,op,cfg,vt,L4k,b_in40,(0,)+tuple(xr[:3]),(0,)+tuple(xr[3:6]),xr[6],xr[7],f16,p16))
PB_TOP.sort(key=lambda x:x[0]); print(f"Part B done in {time.time()-T0:.2f}s | best={PB_TOP[0][0]:.3f}x ({PB_TOP[0][2]} {PB_TOP[0][1]})", flush=True)

for tag, recs in (('[Part A Top 3 (Plain 5-2 + P-seesaw + Mercator)]', PA_TOP[:3]), ('[Part B Top 4 (old_label Copy-4 + nu_old + 5bar unfrozen)]', PB_TOP[:4])):
    print(f"\n{tag}:")
    for r in recs: fl, pr = r[-2], r[-1]; wi = int(np.argmax(fl)); print(f"  max16={r[0]:.3f}x ({r[1]}) | {r[2:-2]} | worst={NAMES16[wi]}({fl[wi]:.2f}x)"); print("   16-obs:", {n: f"{v:.4g}({f:.2f}x)" for n,v,f in zip(NAMES16, pr, fl)}) if r is recs[0] else None
print("\n[Part B per-operator best (PDG)]:", {op: min((r[0] for r in PB_TOP if r[2]==op and r[1]=='PDG'), default=None) for op in ('Q18','Q18_skew','13_J13','I_plus_13J13')})

def mp_hO(onm, op, a, b): Rm, Im = ORD[onm]['MP'][op]; return mp.mpc(sum(a[i]*b[j]*Rm[i,j] for i in range(8) if a[i] for j in range(8) if b[j]), sum(a[i]*b[j]*Im[i,j] for i in range(8) if a[i] for j in range(8) if b[j]))
def mp_eigs(G):
    nr = G.rows; H = mp.matrix([[mp.re(G[i,j]) if i==j else (G[i,j]+mp.conj(G[j,i]))/2 for j in range(nr)] for i in range(nr)])
    vals, vecs = mp.eighe(H); idx = sorted(range(nr), key=lambda k: mp.re(vals[k])); return [max(mp.mpf(0),mp.re(vals[k])) for k in idx], mp.matrix([[vecs[r,k] for k in idx] for r in range(nr)])
def check_tits(rec, is_b=False):
    diffs = {}
    for reg in ('standard', 'bipartite', 'bip_roots_only'):
        onm = 'standard' if reg=='standard' else 'bipartite'; tr = (lambda r: r) if reg=='standard' else (lambda r: g8_map[r])
        bc = (lambda a,b,h: g8_eta[a]*g8_eta[b]*g8_eta[h]*eps(g8_map[a],g8_map[b])*sgm(eps,g8_map[h])) if reg=='bipartite' else ((lambda a,b,h: eps(g8_map[a],g8_map[b])*sgm(eps,g8_map[h])) if reg=='bip_roots_only' else (lambda a,b,h: eps(a,b)*sgm(eps,h)))
        if not is_b: _, _, aname, vs, orbn, ut, dt, lt, e10, e5b, kxi, _, _ = rec; _, bg, op, lr, usq, mss, P = [a for a in ANCHORS_A if a[0]==aname][0]; Pc = [p for p in PN if p not in P]; Pcp = [tuple(c) for c in itertools.combinations(Pc,2)]; b_in40, bex, bHe = False, (0,0,0,0), 0
        else: _, _, op, cfg, vt, L4k, b_in40, aex, bex, bHe, csh, _, _ = rec; bg, lr, usq, mss = cfg; vs = vt
        w10_bg = [mp.mpf(1) if bg=='uniform' else DIST_MP[mir_of(L0[p],'max_place' if bg=='h_mir_max' else 'root_storey')] for p in PAIRS]; w5v = [LAM[38]**e for e in bex]; B = mp.zeros(20,20)
        for i,j,a0,b0,h0,pi,ilb in NEU_D: B[i,j] += ((w5v[NU_GEN_OF_PI[i%10]] if (i%10) in NU_GEN_OF_PI else LAM[38]**bHe) if b_in40 else 1)*bc(a0,b0,h0)*(mp.conj(w10_bg[pi]) if ilb else w10_bg[pi])*mp_hO(onm,op,tr(a0),tr(b0))*((SQRT_MP if usq else DIST_MP)[mir_of(a0,lr)]*(SQRT_MP if usq else DIST_MP)[mir_of(b0,lr)] if lr else 1)
        if mss=='none': G20 = B*B.H
        else: Mss = mp.zeros(20,20); [Mss.__setitem__((i,j), Mss[i,j]+bc(a0,b0,s0)*mp_hO(onm,op,tr(a0),tr(b0))*((SQRT_MP if usq else DIST_MP)[mir_of(a0,lr)]*(SQRT_MP if usq else DIST_MP)[mir_of(b0,lr)] if lr else 1)) for i,j,a0,b0,s0 in NEU_M]; Me = -B*(Mss**-1)*B.H; G20 = Me*Me.H
        G20i = G20**-1; _, U10 = mp_eigs(mp.matrix([[G20i[i,j] for j in range(10)] for i in range(10)])**-1); v10 = [U10[i,0] for i in range(10)] if vs=='Schur10_eig0' else [x/mp.sqrt(sum(abs(y)**2 for y in w10_bg)) for x in w10_bg]
        if not is_b:
            pci = [PIDX[pr] for pr in Pcp]; evn, _ = mp_eigs(mp.matrix([[G20i[i,j] for j in pci] for i in pci])**-1); orb_m = ORD[onm]['orb_mp']
            def mpm(rows, cols, Hs, cal=None, is_lep=False): return mp.matrix([[sum((((g8_eta[W_ROOT]*g8_eta[cal[j]]*g8_eta[add(W_ROOT,cal[j])]*eps(g8_map[W_ROOT],g8_map[cal[j]]) if reg=='bipartite' else (eps(g8_map[W_ROOT],g8_map[cal[j]]) if reg=='bip_roots_only' else eps(W_ROOT,cal[j]))) if cal else 1)*bc(a0,b0,e8.neg(add(a0,b0)))*(mp.conj(v10[PIDX[P_LB0[e8.neg(add(a0,b0))]]]) if e8.neg(add(a0,b0)) in P_LB0 else v10[PIDX[P_L0[e8.neg(add(a0,b0))]]])*mp_hO(onm,op,tr(a0),tr(b0))*((SQRT_MP if usq else DIST_MP)[mir_of(b0,lr)] if lr else 1)*orb_wt(None if orbn=='none' else orbn, orb_m[tr(b0 if is_lep else a0)], orb_m[tr(a0 if is_lep else b0)], True) for _ in (0,) if e8.inner(a0,b0)==-1 and e8.neg(add(a0,b0)) in Hs), mp.mpc(0)) for j,b0 in enumerate(cols)] for i,a0 in enumerate(rows)])
            s10, s5b, xi4 = [LAM[38]**e for e in e10], [LAM[38]**e for e in e5b], LAM[38]**kxi; U5 = [mpm(get_pl(QUc[c],Pc+list(P)),get_pl(UCc[c],Pc+list(P)),H_UP_ALL) for c in range(3)]
            evu, _ = mp_eigs(sum((M*M.H for M in ([mp.matrix([[s10[i]*s10[j]*(m[i,j]-xi4*(m[:3,3:5]*(m[3:5,3:5]**-1)*m[3:5,:3])[i,j]) for j in range(3)] for i in range(3)]) for m in U5] if ut=='U_tr' else [mp.matrix([[s10[i]*s10[j]*(U5[0][i,j]-xi4*(U5[0][:3,3:5]*(U5[0][3:5,3:5]**-1)*U5[0][3:5,:3])[i,j]) for j in range(3)] for i in range(3)])])), mp.zeros(3,3)))
            Lm = mpm(get_pl(EC,Pc),get_pl(LM,Pcp+[P] if lt=='Lw' else Pcp),{L0[P]}|{L0[pr] for pr in Pcp} if lt=='Lw' else {L0[P]},[L0[pr] for pr in (Pcp+[P] if lt=='Lw' else Pcp)],True)
            for i in range(3): [Lm.__setitem__((i,j), Lm[i,j]*s10[i]*s5b[j]) for j in range(Lm.cols)]
            evl, _ = mp_eigs(Lm*Lm.H); diffs[reg] = (evn, evu, evl)
        else:
            evn, _ = mp_eigs(mp.matrix([[G20i[i,j] for j in NU_OLD_I] for i in NU_OLD_I])**-1); w10v = [LAM[38]**e for e in aex]
            def mpo(rows, cols, wL, wR, sg):
                M4 = mp.matrix([[sum((bc(a0,b0,e8.neg(add(a0,b0)))*(mp.conj(v10[PIDX[P_LB0[e8.act(gNi,e8.neg(add(a0,b0)))]]]) if e8.act(gNi,e8.neg(add(a0,b0))) in P_LB0 else v10[PIDX[P_L0[e8.act(gNi,e8.neg(add(a0,b0)))]]])*mp_hO(onm,op,tr(a0),tr(b0))*wL[i]*wR[j] for _ in (0,) if i!=j and e8.inner(a0,b0)==-1), mp.mpc(0)) for j,b0 in enumerate(cols)] for i,a0 in enumerate(rows)])
                [M4.__setitem__((i,i), -sg[i]*wL[i]*wR[i]) for i in range(3)]; M4[3,3] = sg[3]*wL[3]*wR[3]*(LAM[38]**L4k); return M4[:3,:3]-M4[:3,3:4]*M4[3:4,:3]/M4[3,3]
            Le = mpo(Eo4,ECo4,w5v,w10v,E12_S['e']); evl, _ = mp_eigs(Le*Le.H); evu, _ = mp_eigs(sum((M*M.H for M in [mpo(Uo4[c],UCo4[c],w10v,w10v,E12_S['u'][c]) for c in range(3)]), mp.zeros(3,3))); diffs[reg] = (evn, evu, evl)
    dt, dr = float(max(max(abs(a-b)/b for a,b in zip(diffs['standard'][k], diffs['bipartite'][k])) for k in range(3))), float(max(max(abs(a-b)/b for a,b in zip(diffs['standard'][k], diffs['bip_roots_only'][k])) for k in range(3)))
    print(f"  70dps {'PartB' if is_b else 'PartA'} ({rec[2]}): std==bip_g8_tits rel={dt:.2e} | roots_only={dr:.2e}"); return dt, dr
tits_res = {'partA': check_tits(PA_TOP[0], False), 'partB_1': check_tits(PB_TOP[0], True)}
for op_c in ('13_J13', 'Q18_skew', 'Q18'):
    rc = next((r for r in PB_TOP if r[2]==op_c), None)
    if rc:
        try: tits_res['partB_'+op_c] = check_tits(rc, True)
        except ZeroDivisionError: tits_res['partB_'+op_c] = 'singular_G20_rk36'; print(f"  70dps PartB ({op_c}): G20 singular (40x40 rank < 40, as in run2019)")
pa_mz, pb_mz = next((r[0] for r in PA_TOP if r[1]=='MZ'), None), next((r[0] for r in PB_TOP if r[1]=='MZ'), None)
json.dump(dict(elapsed_s=round(time.time()-T0,2), p34_best=p34_cands[0], pa_10only_top5=PA_10ONLY[:5], pa_orb_none=PA_ORB_NONE, pa_orb_mod=PA_ORB_MOD, pa_mz_best=pa_mz, pb_mz_best=pb_mz, pa_top5=PA_TOP[:5], pb_top10=PB_TOP[:10], tits=tits_res), open(os.path.join(HERE,'results.json'),'w'), indent=1, default=str)
print(f"Best MZ_MEM: PartA={pa_mz:.3f}x | PartB={pb_mz:.3f}x\nDone in {time.time()-T0:.2f}s.")
