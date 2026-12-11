"""Run 2024: Joint 16-observable probe (PMNS Higgs=neutrino + asymmetric 10-vs-5bar scaling)
in tick_frame_label Plain 5-2 and old_label Copy-4 seesaw; 70-dps mpmath + std==bip_g8_tits check.
"""
import sys; sys.dont_write_bytecode = True
import os, json, time, itertools, numpy as np, scipy.linalg as la, sympy as sp, mpmath as mp
from sympy import Matrix, Poly, Symbol
mp.mp.dps = 70; T0 = time.time(); HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(os.path.dirname(HERE))
if ROOT not in sys.path: sys.path.insert(0, ROOT)
_f68 = os.path.join(ROOT, 'sims/run1968/run.py'); _ns = {'__file__': _f68}
exec(compile(open(_f68).read()[:open(_f68).read().index("say('Run 1968.")], 'p68', 'exec'), _ns)
globals().update({k: _ns[k] for k in ('TL','OL','gNi','PN','IDX','places','cls','ckey','PAIRS','L0','LB0','CHI','EPS0','QU','UC','QD','DC','EC','LM','IDL','sgm','tits','is_auto','add','sub')})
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
    C13, c13, PR13, Q13 = pkt(13,8); Q13J = (C13*c13*c13*PR13)[:8,:8]; _, _, _, Q18 = pkt(18,12); QK = C8*K8i
    spcs = {'K8inv':(QK,(QK*Jm).applyfunc(red_u)),'Q18_skew':(Q18,(((Q18*Jm)-(Q18*Jm).T)/2).applyfunc(red_u)),'I_plus_13J13':(C8+Q13,(C8*Jm+Q13J).applyfunc(red_u)),'K8inv_plus_13J13':(QK+Q13,(QK*Jm+Q13J).applyfunc(red_u))}
    to_mp = lambda M: mp.matrix([[sum((mp.mpf(int(Poly(red_u(M[i,j]),u_s,domain='QQ').nth(k).p))/int(Poly(red_u(M[i,j]),u_s,domain='QQ').nth(k).q))*(U0_MP**k) for k in range(8)) for j in range(8)] for i in range(8)])
    to_np = lambda M: np.array([[float(M[i,j].subs(u_s, U0_F)) for j in range(8)] for i in range(8)], dtype=np.float64)
    return dict(c8=c8, W=Matrix(tick.tick_matrix(wd).tolist()), MP={k:(to_mp(R),to_mp(I)) for k,(R,I) in spcs.items()}, NP={k:to_np(R)+1j*to_np(I) for k,(R,I) in spcs.items()})
ORD = {nm: build_ops(nm) for nm in ('standard', 'bipartite')}

EDGES = [(1,3),(3,4),(4,2),(4,5),(5,6),(6,7),(7,8)]
def find_conj(o1, o2):
    ori = lambda o: tuple(0 if o.index(u)<o.index(v) else 1 for u,v in EDGES); adj = {v:[(i,v2 if u==v else u) for i,(u,v2) in enumerate(EDGES) if v in (u,v2)] for v in range(1,9)}
    q, vis = [(ori(o1),[])], {ori(o1)}
    while q:
        cur, wl = q.pop(0)
        if cur==ori(o2): g = sp.eye(8); [g := refl(C8,nd-1)*g for nd in wl]; return g, wl
        for v in range(1,9):
            ds = [(cur[i]==0 if EDGES[i][0]==v else cur[i]==1) for i,_ in adj[v]]
            if all(ds) or not any(ds):
                nx = list(cur); [nx.__setitem__(i, 1-nx[i]) for i,_ in adj[v]]
                if tuple(nx) not in vis: vis.add(tuple(nx)); q.append((tuple(nx), wl+[v]))
hp, hw = find_conj(std_N(8), bip_N(8)); bs, bb = Matrix(8,1,list(tick.day_vector(tuple(tick.STANDARD_ORDER)))), Matrix(8,1,list(tick.day_vector((2,3,5,7,0,1,4,6,8))))
g8, gw = next((hp*(ORD['standard']['c8']**k), list(std_N(8))*k+list(hw)) for k in range(30) if hp*(ORD['standard']['c8']**k)*ORD['standard']['W']*(hp*(ORD['standard']['c8']**k)).inv()==ORD['bipartite']['W'] and hp*(ORD['standard']['c8']**k)*bs==bb)
g8_np, g8_inv_np = np.array(g8.tolist(), dtype=np.int64), np.array(g8.inv().tolist(), dtype=np.int64); g8_map = {r: e8.act(g8_np, r) for r in R_LIST}; g8_tits = IDL
[g8_tits := tits(tuple(1 if j==nd-1 else 0 for j in range(8)), eps)*g8_tits for nd in gw]
assert is_auto(g8_tits, eps) and all(g8_tits.img[r][1]==g8_map[r] for r in R_LIST)
print(f"Run 2024 setup + g8_tits verified in {time.time()-T0:.2f}s.", flush=True)

PD_DIR = os.path.join(ROOT, 'sims/run1926/pdg')
def pdgval(f, desc):
    def wk(o):
        if isinstance(o, dict):
            if o.get('description')==desc and o.get('pdg_values'): yield o
            for v in o.values(): yield from wk(v)
        elif isinstance(o, list):
            for v in o: yield from wk(v)
    v = next(wk(json.load(open(os.path.join(PD_DIR, f+'.json')))))['pdg_values'][0]; return v['value']*{'MeV':1.0,'GeV':1000.0}[v['unit']]
MEAS_PDG = {'u':pdgval('Q002','u-QUARK MASS'),'c':pdgval('Q004','c-QUARK MASS'),'t':pdgval('Q007','t-Quark Mass (Direct Measurements)'),'d':pdgval('Q001','d-QUARK MASS'),'s':pdgval('Q003','s-QUARK MASS'),'b':pdgval('Q005','b-QUARK MASS'),'e':pdgval('S003','e MASS'),'mu':pdgval('S004','mu MASS'),'tau':pdgval('S035','tau MASS')}
MZ_MEM = {'u':1.27,'c':619.0,'t':171700.0,'d':2.90,'s':55.0,'b':2890.0,'e':0.48657,'mu':102.718,'tau':1746.24}; PDG_CKM = dict(Vus=0.22517,Vcb=0.04189,Vub=0.003763,J=3.16e-5)
_s67 = {p['pdgid']:p for p in json.load(open(os.path.join(PD_DIR,'S067.json')))['summaries']['properties']}
_dm21, _dm32 = _s67['S067DM3']['pdg_values'][0]['value'], [v for v in _s67['S067DM1']['pdg_values'] if 'normal' in v.get('comment','').lower()][0]['value']
PDG_NU = dict(r21_31=_dm21/(_dm21+_dm32), s2_12=_s67['S067P12']['pdg_values'][0]['value'], s2_23=[v for v in _s67['S067P23']['pdg_values'] if 'normal' in v.get('comment','').lower()][0]['value'], s2_13=_s67['S067P13']['pdg_values'][0]['value'])
tgts_of = lambda M: (M['c']/M['u'],M['t']/M['c'],M['s']/M['d'],M['b']/M['s'],M['mu']/M['e'],M['tau']/M['mu'],M['b']/M['t'],M['tau']/M['b'])
TGTS = {'PDG':tgts_of(MEAS_PDG),'MZ':tgts_of(MZ_MEM)}; fac = lambda a, b: max(a/b, b/a) if (a>0 and b>0) else 1e9
NAMES16 = ['c/u','t/c','s/d','b/s','mu/e','tau/mu','b/t','tau/b','Vus','Vcb','Vub','|J_CKM|','s2_12','s2_23','s2_13','r21/31']

L0_L, LB0_L, S20_L = [L0[p] for p in PAIRS], [LB0[p] for p in PAIRS], sorted([r for r in R_LIST if cls(r)=='mover'], key=lambda r:[IDX[p] for p in places(r)])
P_L0, P_LB0, PIDX = {L0[p]:p for p in PAIRS}, {LB0[p]:p for p in PAIRS}, {p:i for i,p in enumerate(PAIRS)}
LM_P = {places(r):r for r in LM}; W_ROOT = next(iter({sub(LM_P[p], L0[p]) for p in PAIRS}))
PMIR = {'3':9,'2':13,'1':18,'X':25,'4':38}; R_ST = {r:max(i+1 for i in range(8) if r[i]!=0) for r in R_LIST}; S_MIR = {1:9,2:9,3:9,4:9,5:13,6:18,7:25,8:38}
mir_of = lambda r, rl: S_MIR[R_ST[r]] if rl=='root_storey' else max(PMIR[p] for p in places(r))
NEU_D = [(i,j,a,b,e8.neg(add(a,b)),PIDX[P_L0.get(e8.neg(add(a,b)),P_LB0.get(e8.neg(add(a,b))))],e8.neg(add(a,b)) in P_LB0) for i,a in enumerate(L0_L+LB0_L) for j,b in enumerate(S20_L) if e8.inner(a,b)==-1]
S20_I = {r:j for j,r in enumerate(S20_L)}; NEU_M = [(i,j,a,b,e8.neg(add(a,b))) for i,a in enumerate(S20_L) for j,b in enumerate(S20_L) if e8.inner(a,b)==-1 and e8.neg(add(a,b)) in S20_I]

def build_neu_np(op, bg, lr, usq, mss):
    Hm = ORD['standard']['NP'][op]; sc = {k:float((SQRT_MP if usq else DIST_MP)[k]) for k in DIST_MP}
    w10 = np.array([1.0]*10 if bg=='uniform' else [float(DIST_MP[mir_of(L0[p],'max_place' if bg=='h_mir_max' else 'root_storey')]) for p in PAIRS], dtype=np.complex128)
    B = np.zeros((20,20), dtype=np.complex128); [B.__setitem__((i,j), B[i,j]+eps(a,b)*sgm(eps,h)*(np.conj(w10[pi]) if ilb else w10[pi])*(np.array(a)@Hm@np.array(b))*(sc[mir_of(a,lr)]*sc[mir_of(b,lr)] if lr else 1.0)) for i,j,a,b,h,pi,ilb in NEU_D]
    if mss=='none': G20 = B@B.conj().T
    else: Mss = np.zeros((20,20), dtype=np.complex128); [Mss.__setitem__((i,j), Mss[i,j]+eps(a,b)*sgm(eps,s)*(np.array(a)@Hm@np.array(b))*(sc[mir_of(a,lr)]*sc[mir_of(b,lr)] if lr else 1.0)) for i,j,a,b,s in NEU_M]; Me = -B@la.inv(Mss)@B.conj().T; G20 = Me@Me.conj().T
    G20 = 0.5*(G20+G20.conj().T); _, U20 = np.linalg.eigh(G20); G20i = la.inv(G20); G10 = la.inv(G20i[:10,:10]); _, U10 = np.linalg.eigh(0.5*(G10+G10.conj().T))
    return G20i, {'bg':w10/la.norm(w10), 'G20_eig0':U20[:10,0]/la.norm(U20[:10,0]), 'Schur10_eig0':U10[:,0]/la.norm(U10[:,0])}

ANCHORS = [('A1_K8inv_4X','uniform','K8inv','max_place',True,'s20_bracket',('4','X')),('A2_Q18s_24','uniform','Q18_skew','max_place',True,'none',('2','4')),
           ('A3_Ip13J_24','h_mir_root','I_plus_13J13','root_storey',True,'s20_bracket',('2','4')),('A4_K8Ip13J_12','h_mir_max','K8inv_plus_13J13',None,False,'s20_bracket',('1','2'))]
COLS3 = sorted(set(ckey(r) for r in R_LIST if TL[r].kind=='Q'))
qset = lambda k,q,c,opp=False: sorted([e8.neg(r) if opp else r for r in R_LIST if TL[r].kind==k and TL[r].charge==q and ckey(r)==c], key=lambda r:[IDX[p] for p in places(r)])
QUc, UCc, QDc, DCc = [qset('Q',sp.Rational(2,3),c) for c in COLS3], [qset('ubar(u)',sp.Rational(2,3),c,True) for c in COLS3], [qset('Q',sp.Rational(-1,3),c) for c in COLS3], [qset('dbar',sp.Rational(-1,3),c,True) for c in COLS3]
get_pl = lambda pool, pls: [[r for r in pool if places(r)==(pl if isinstance(pl,tuple) else (pl,))][0] for pl in pls]

def eval_batch(mU, mD, mL, UU, UD, Ue, Unu, r21, meta_fn, out_all, cap, c_sh_list=(0,), out_pm=None):
    Va = UU.conj().transpose(0,2,1)@UD; Up = Ue.conj().transpose(0,2,1)@Unu[None,:,:]
    s13 = np.abs(Up[:,0,2])**2; s12 = np.abs(Up[:,0,1])**2/(1-s13); s23 = np.abs(Up[:,1,2])**2/(1-s13)
    for i in range(len(mU)):
        if mU[i,0]<=1e-18*mU[i,2] or mD[i,0]<=1e-18*mD[i,2] or mL[i,0]<=1e-18*mL[i,2]: continue
        V = Va[i]; ckm = (abs(V[0,1]),abs(V[1,2]),abs(V[0,2]),float(np.imag(V[0,1]*V[1,2]*np.conj(V[0,2])*np.conj(V[1,1])))); pm = (float(s12[i]),float(s23[i]),float(s13[i]))
        fc = [fac(ckm[0],PDG_CKM['Vus']),fac(ckm[1],PDG_CKM['Vcb']),fac(ckm[2],PDG_CKM['Vub']),fac(abs(ckm[3]),PDG_CKM['J'])]
        fp = [fac(pm[0],PDG_NU['s2_12']),fac(pm[1],PDG_NU['s2_23']),fac(pm[2],PDG_NU['s2_13']),fac(r21,PDG_NU['r21_31'])]
        u0, d0, l0 = np.sort(mU[i]), np.sort(mD[i]), np.sort(mL[i])
        for cs in c_sh_list:
            c10 = LAM38_F**cs; preds = (u0[1]/u0[0],u0[2]/u0[1],d0[1]/d0[0],d0[2]/d0[1],l0[1]/l0[0],l0[2]/l0[1],(d0[2]/u0[2])/c10,l0[2]/d0[2])
            for scn in ('PDG','MZ'):
                f8 = [fac(p,t) for p,t in zip(preds, TGTS[scn])]; m16 = max(f8+fc+fp)
                rec = (m16, scn)+meta_fn(i,cs)+(max(f8[:6]),max(f8),max(fc),max(fp),f8+fc+fp,preds+ckm+pm+(r21,))
                if m16 < cap: out_all.append(rec)
                if out_pm is not None and max(fp)<=2.0 and max(f8[:6])<50.0: out_pm.append(rec)

W10_P = [(f'dsqrt^{p}', lambda Pc, pw=p: [float(SQRT_MP[PMIR[p]]**pw) for p in Pc]) for p in range(1,11)]
for a in (1,1.5,2,2.5,3): [W10_P.append((f'E18_25_38^{a}_{pr}', lambda Pc, v=[float(DIST_MP[m]**a) for m in (18,25,38)], pm=pr: [v[pm[i]] for i in range(3)])) for pr in itertools.permutations(range(3))]
for k1 in range(0,18,2): [W10_P.append((f'lam38^{pr}', lambda Pc, pm=pr: [LAM38_F**pm[i] for i in range(3)])) for k2 in range(k1+2,30,2) for pr in itertools.permutations((0,k1,k2))]

P52_TOP, P52_PMNS = [], []
for anc in ANCHORS:
    _, bg, op, lr, usq, mss, P = anc; Pc = [p for p in PN if p not in P]; Pcp = [tuple(c) for c in itertools.combinations(Pc,2)]
    G20i, v10s = build_neu_np(op, bg, lr, usq, mss); pi_l = [PIDX[pr] for pr in Pcp]; Gnu = la.inv(G20i[np.ix_(pi_l,pi_l)]); evn, Unu = np.linalg.eigh(0.5*(Gnu+Gnu.conj().T))
    r21 = float((evn[1]-evn[0])/(evn[2]-evn[0])); sc = {k:float((SQRT_MP if usq else DIST_MP)[k]) for k in DIST_MP}; Hm = ORD['standard']['NP'][op]
    for vs in ('bg','Schur10_eig0'):
        v10 = v10s[vs]
        def mk(rows, cols, Hs, cal=None):
            M = np.zeros((len(rows),len(cols)), dtype=np.complex128)
            for i,a in enumerate(rows):
                for j,b in enumerate(cols):
                    if e8.inner(a,b)==-1 and e8.neg(add(a,b)) in Hs:
                        h = e8.neg(add(a,b)); pi = PIDX[P_L0.get(h,P_LB0.get(h))]; M[i,j] += (eps(W_ROOT,cal[j]) if cal else 1)*eps(a,b)*sgm(eps,h)*(np.conj(v10[pi]) if h in P_LB0 else v10[pi])*(np.array(a)@Hm@np.array(b))*(sc[mir_of(b,lr)] if lr else 1.0)
            return M
        Hup, Hdw, Hds = {LB0[pr] for pr in Pcp}, {L0[P]}|{L0[pr] for pr in Pcp}, {L0[P]}
        U0, Dw0, Ds0 = [mk(get_pl(QUc[c],Pc),get_pl(UCc[c],Pc),Hup) for c in range(3)], [mk(get_pl(QDc[c],Pc),get_pl(DCc[c],Pcp+[P]),Hdw) for c in range(3)], [mk(get_pl(QDc[c],Pc),get_pl(DCc[c],Pcp),Hds) for c in range(3)]
        Lw0, Ls0 = mk(get_pl(EC,Pc),get_pl(LM,Pcp+[P]),Hdw,[L0[pr] for pr in Pcp+[P]]), mk(get_pl(EC,Pc),get_pl(LM,Pcp),Hds,[L0[pr] for pr in Pcp])
        Wmat = np.array([fn(Pc) for _, fn in W10_P], dtype=np.float64); N = len(Wmat); o3, o4 = np.ones((N,3)), np.ones((N,4))
        gb = lambda Ms, rw, cw: sum((rw[:,:,None]*M[None,:,:]*cw[:,None,:])@(rw[:,:,None]*M[None,:,:]*cw[:,None,:]).conj().transpose(0,2,1) for M in Ms)
        Lsb, Lwb = Wmat[:,:,None]*Ls0[None,:,:], Wmat[:,:,None]*Lw0[None,:,:]
        evLs, _ = np.linalg.eigh(Lsb@Lsb.conj().transpose(0,2,1)); _, Ue = np.linalg.eigh(Lsb.conj().transpose(0,2,1)@Lsb); evLw, _ = np.linalg.eigh(Lwb@Lwb.conj().transpose(0,2,1))
        for ut, Ums in (('U_tr',U0),('U_c0',[U0[0]])):
            evU, UU = np.linalg.eigh(gb(Ums,Wmat,Wmat)); mU = np.sqrt(np.maximum(evU,0.0))
            for dt, Dms, cw in (('Dw',Dw0,o4),('Ds',Ds0,o3)):
                evD, UD = np.linalg.eigh(gb(Dms,Wmat,cw)); mD = np.sqrt(np.maximum(evD,0.0))
                [eval_batch(mU,mD,mLa,UU,UD,Ue,Unu,r21, lambda i,cs: (anc[0],vs,ut,dt,lt,W10_P[i][0],tuple(Wmat[i])), P52_TOP, 45.0, (0,), P52_PMNS) for lt, mLa in (('Lw',np.sqrt(np.maximum(evLw,0))),('Ls',np.sqrt(np.maximum(evLs,0))))]
P52_TOP.sort(key=lambda x:x[0]); P52_PMNS.sort(key=lambda x:x[0])

Lo, Ro = {'e':[],'d':[],'u':[]}, {'e':[],'d':[],'u':[]}
for r in R_LIST:
    if OL[r].generation and OL[r].generation>0:
        if OL[r].kind in Lo: Lo[OL[r].kind].append(r)
        if OL[r].kind.endswith('^c') and OL[r].kind[:-2] in Ro: Ro[OL[r].kind[:-2]].append(r)
colw = lambda l: l.colour if isinstance(l.colour, tuple) else (0,0); S13 = e8.S[1]@e8.S[3]
u0s = [r for r in Lo['u'] if OL[r].generation==1 and colw(OL[r])==sorted({colw(OL[x]) for x in Lo['u']})[0]][0]
ocols = [colw(OL[u0s]), colw(OL[e8.act(S13,u0s)]), colw(OL[e8.act(S13,e8.act(S13,u0s))])]
Eo4, ECo4 = sorted(Lo['e'],key=lambda r:OL[r].generation), sorted(Ro['e'],key=lambda r:OL[r].generation)
Do4, Uo4 = [sorted([r for r in Lo['d'] if colw(OL[r])==c],key=lambda r:OL[r].generation) for c in ocols], [sorted([r for r in Lo['u'] if colw(OL[r])==c],key=lambda r:OL[r].generation) for c in ocols]
part_o = lambda ll, rp: [[b for b in rp if OL[b].generation==g and any(e8.neg(add(a,b)) in R_SET for a in ll)][0] for g in (1,2,3,4)]
DCo4, UCo4, W_OLD = [part_o(dl,Ro['d']) for dl in Do4], [part_o(ul,Ro['u']) for ul in Uo4], (0,-1,0,0,0,0,0,0)
C12 = np.array(spacetime.cartan(12), dtype=np.int64); f12 = [(i,j) for i in range(12) for j in range(12) if i<j and C12[i,j]==-1]
eps12 = lambda a,b: -1 if (sum(a[i]*b[i] for i in range(12))+sum(a[i]*b[j] for i,j in f12))%2 else 1; n1, n2 = spacetime.null_links(12)[0], spacetime.null_links(12)[1]
e12s = lambda a8, b8: (lambda A,B: eps12(A,B)*eps12(tuple(-(u+v) for u,v in zip(A,B)),tuple(u+v for u,v in zip(A,B))))(tuple(u+v for u,v in zip(list(a8)+[0]*4,n1)), tuple(u+v for u,v in zip(list(b8)+[0]*4,n2)))
E12_S = {'e':[e12s(Eo4[i],ECo4[i]) for i in range(4)], 'd':[[e12s(Do4[c][i],DCo4[c][i]) for i in range(4)] for c in range(3)], 'u':[[e12s(Uo4[c][i],UCo4[c][i]) for i in range(4)] for c in range(3)]}

OLD_TOP, NU_OLD_I = [], [PIDX[p] for p in (('1','X'),('2','X'),('3','X'))]
w10_exps = [(0,k1,k2,k3) for k1 in range(4,22,2) for k2 in range(k1+2,30,2) for k3 in (k2,k2+6)]
W10_O = np.array([[LAM38_F**e for e in ex] for ex in w10_exps], dtype=np.float64); W5b_O = [('flat',[1.0]*4), ('dsqrt',[float(SQRT_MP[m]) for m in (18,25,38,38)])]
for anc in ANCHORS[:3]:
    G20i, v10s = build_neu_np(anc[2], anc[1], anc[3], anc[4], anc[5]); Gno = la.inv(G20i[np.ix_(NU_OLD_I, NU_OLD_I)]); evno, Unuo = np.linalg.eigh(0.5*(Gno+Gno.conj().T)); r21o = float((evno[1]-evno[0])/(evno[2]-evno[0]))
    Pci = [PIDX[tuple(c)] for c in itertools.combinations([p for p in PN if p not in anc[6]], 2)]; Gna = la.inv(G20i[np.ix_(Pci, Pci)]); evna, Unua = np.linalg.eigh(0.5*(Gna+Gna.conj().T)); r21a = float((evna[1]-evna[0])/(evna[2]-evna[0])); Hm = ORD['standard']['NP'][anc[2]]
    for vt, vm in (('unit_h',None), ('bg',v10s['bg']), ('Schur10_eig0',v10s['Schur10_eig0'])):
        def mko(rows, cols, ru=None):
            M = np.zeros((4,4), dtype=np.complex128)
            for i,a in enumerate(rows):
                for j,b in enumerate(cols):
                    if i!=j and e8.inner(a,b)==-1:
                        h = e8.neg(add(a,b)); ht = e8.act(gNi,h) if vm is not None else None
                        vh = (np.conj(vm[PIDX[P_LB0[ht]]]) if ht in P_LB0 else vm[PIDX[P_L0[ht]]]) if vm is not None else 1.0
                        M[i,j] += (eps(W_OLD,ru[i]) if ru else 1)*eps(a,b)*sgm(eps,h)*vh*(np.array(a)@Hm@np.array(b))
            return M
        raw = dict(e=mko(Eo4,ECo4), d=[mko(Do4[c],DCo4[c],Uo4[c]) for c in range(3)], u=[mko(Uo4[c],UCo4[c]) for c in range(3)])
        for w5n, w5 in W5b_O:
            N = len(W10_O); w5b = np.broadcast_to(np.array(w5, dtype=np.float64), (N,4))
            for dm in ('only4_E12sgn', 'TH_3p1_E12'):
                for L4k in (8, 16, 24, 29):
                    def bs(Mr, wL, wR, sg, L4v=LAM38_F**L4k):
                        M4 = wL[:,:,None]*Mr[None,:,:]*wR[:,None,:]
                        if dm=='TH_3p1_E12': [M4[:,i,i].__imul__(0).__iadd__(-sg[i]*wL[:,i]*wR[:,i]) for i in range(3)]
                        M4[:,3,3] = sg[3]*wL[:,3]*wR[:,3]*L4v; return M4[:,:3,:3]-(M4[:,:3,3:4]@M4[:,3:4,:3])/M4[:,3,3][:,None,None]
                    Le = bs(raw['e'],w5b,W10_O,E12_S['e']); evL, Ue = np.linalg.eigh(Le@Le.conj().transpose(0,2,1)); mL = np.sqrt(np.maximum(evL,0))
                    Gd, Gu = sum((lambda M:M@M.conj().transpose(0,2,1))(bs(raw['d'][c],W10_O,w5b,E12_S['d'][c])) for c in range(3)), sum((lambda M:M@M.conj().transpose(0,2,1))(bs(raw['u'][c],W10_O,W10_O,E12_S['u'][c])) for c in range(3))
                    evD, UD = np.linalg.eigh(Gd); mD = np.sqrt(np.maximum(evD,0)); evU, UU = np.linalg.eigh(Gu); mU = np.sqrt(np.maximum(evU,0))
                    [eval_batch(mU,mD,mL,UU,UD,Ue,Unu,r21, lambda i,cs: (anc[0],vt,w5n,dm,L4k,nut,w10_exps[i],cs), OLD_TOP, 12.0, (0,8)) for nut, Unu, r21 in (('nu_old',Unuo,r21o), ('nu_anc',Unua,r21a))]
OLD_TOP.sort(key=lambda x:x[0])
print(f"Scans done in {time.time()-T0:.2f}s (P52={len(P52_TOP)}, P52_PMNS={len(P52_PMNS)}, OLD={len(OLD_TOP)}).", flush=True)
for tag, recs, off in (('Plain 5-2 Joint',P52_TOP[:3],9), ('Plain 5-2 PMNS<=2x',P52_PMNS[:3],9), ('old_label Joint',OLD_TOP[:3],10)):
    print(f"\n[{tag}]:", flush=True)
    for r in recs:
        fl = r[off+4]; wi = int(np.argmax(fl)); print(f"  max16={r[0]:5.2f}x ({r[1]}) | {r[2:off]} | ew6={r[off]:.2f}x ew8={r[off+1]:.2f}x ckm={r[off+2]:.2f}x pmns={r[off+3]:.2f}x | worst={NAMES16[wi]}({fl[wi]:.2f}x)", flush=True)
        if r is recs[0]: print("    16-obs:", {n: f"{v:.4g} ({f:.2f}x)" for n,v,f in zip(NAMES16, r[off+5], fl)}, flush=True)

def mp_hO(onm, op, a, b):
    Rm, Im = ORD[onm]['MP'][op]
    return mp.mpc(sum(a[i]*b[j]*Rm[i,j] for i in range(8) if a[i] for j in range(8) if b[j]), sum(a[i]*b[j]*Im[i,j] for i in range(8) if a[i] for j in range(8) if b[j]))
def mp_eigs(G):
    nr = G.rows; H = mp.zeros(nr,nr)
    for i in range(nr): H[i,i]=mp.re(G[i,i]); [H.__setitem__((i,j),(G[i,j]+mp.conj(G[j,i]))/2) or H.__setitem__((j,i),mp.conj(H[i,j])) for j in range(i+1,nr)]
    vals, vecs = mp.eighe(H); idx = sorted(range(nr), key=lambda k: mp.re(vals[k])); return [max(mp.mpf(0),mp.re(vals[k])) for k in idx], mp.matrix([[vecs[r,k] for k in idx] for r in range(nr)])

tits_ok = True
for tag, w, is_old in [('P52', P52_TOP[0], False), ('OLD', OLD_TOP[0], True)]:
    anc = [a for a in ANCHORS if a[0]==w[2]][0]; _, bg, op, lr, usq, mss, P = anc; diffs = {}
    for reg in ('standard', 'bip_g8_tits'):
        ug8 = (reg=='bip_g8_tits'); onm = 'bipartite' if ug8 else 'standard'; tr = lambda r: g8_map[r] if ug8 else r; efn = (lambda a,b: eps(e8.act(g8_inv_np,a), e8.act(g8_inv_np,b))) if ug8 else eps
        w10_bg = [mp.mpf(1) if bg=='uniform' else DIST_MP[mir_of(L0[p],'max_place' if bg=='h_mir_max' else 'root_storey')] for p in PAIRS]; B = mp.zeros(20,20)
        [B.__setitem__((i,j), B[i,j]+efn(tr(a0),tr(b0))*sgm(efn,tr(h0))*(mp.conj(w10_bg[pi]) if ilb else w10_bg[pi])*mp_hO(onm,op,tr(a0),tr(b0))*((SQRT_MP if usq else DIST_MP)[mir_of(a0,lr)]*(SQRT_MP if usq else DIST_MP)[mir_of(b0,lr)] if lr else 1)) for i,j,a0,b0,h0,pi,ilb in NEU_D]
        if mss=='none': G20 = B*B.H
        else: Mss = mp.zeros(20,20); [Mss.__setitem__((i,j), Mss[i,j]+efn(tr(a0),tr(b0))*sgm(efn,tr(s0))*mp_hO(onm,op,tr(a0),tr(b0))*((SQRT_MP if usq else DIST_MP)[mir_of(a0,lr)]*(SQRT_MP if usq else DIST_MP)[mir_of(b0,lr)] if lr else 1)) for i,j,a0,b0,s0 in NEU_M]; G20 = (-B*(Mss**(-1))*B.H); G20 = G20*G20.H
        G20i = G20**(-1); _, U10 = mp_eigs(mp.matrix([[G20i[i,j] for j in range(10)] for i in range(10)])**(-1)); v10 = [U10[i,0] for i in range(10)] if w[3]=='Schur10_eig0' else [x/mp.sqrt(sum(abs(y)**2 for y in w10_bg)) for x in w10_bg]
        if not is_old:
            Pc = [p for p in PN if p not in P]; Pcp = [tuple(c) for c in itertools.combinations(Pc,2)]; pci = [PIDX[pr] for pr in Pcp]; evn, _ = mp_eigs(mp.matrix([[G20i[i,j] for j in pci] for i in pci])**(-1)); w10_mp = [mp.mpf(x) for x in w[8]]
            def mpm(rows, cols, Hs, ca=None, cw=w10_mp):
                M = mp.zeros(len(rows), len(cols))
                [M.__setitem__((i,j), M[i,j]+(efn(tr(W_ROOT),tr(ca[j])) if ca else 1)*efn(tr(a0),tr(b0))*sgm(efn,tr(e8.neg(add(a0,b0))))*(mp.conj(v10[PIDX[P_LB0[e8.neg(add(a0,b0))]]]) if e8.neg(add(a0,b0)) in P_LB0 else v10[PIDX[P_L0[e8.neg(add(a0,b0))]]])*mp_hO(onm,op,tr(a0),tr(b0))*w10_mp[i]*(cw[j] if cw else 1)*((SQRT_MP if usq else DIST_MP)[mir_of(b0,lr)] if lr else 1)) for i,a0 in enumerate(rows) for j,b0 in enumerate(cols) if e8.inner(a0,b0)==-1 and e8.neg(add(a0,b0)) in Hs]; return M
            evu, _ = mp_eigs(sum((M*M.H for M in [mpm(get_pl(QUc[c],Pc),get_pl(UCc[c],Pc),{LB0[pr] for pr in Pcp}) for c in range(3)]), mp.zeros(3,3))); Ls = mpm(get_pl(EC,Pc),get_pl(LM,Pcp),{L0[P]},ca=[L0[pr] for pr in Pcp],cw=None); eve, _ = mp_eigs(Ls.H*Ls); diffs[reg] = (evn, evu, eve)
        else:
            evn, _ = mp_eigs(mp.matrix([[G20i[i,j] for j in NU_OLD_I] for i in NU_OLD_I])**(-1)); w10_mp = [LAM[38]**e for e in w[8]]; w5_mp = [mp.mpf(1) if w[4]=='flat' else SQRT_MP[m] for m in (18,25,38,38)]; L4v = LAM[38]**w[6]
            def mpo(rows, cols, wL, wR, sg):
                M4 = mp.zeros(4,4)
                for i,a0 in enumerate(rows):
                    for j,b0 in enumerate(cols):
                        if i!=j and e8.inner(a0,b0)==-1: h0 = e8.neg(add(a0,b0)); ht = e8.act(gNi,h0); pi = PIDX[P_LB0[ht]] if ht in P_LB0 else PIDX[P_L0[ht]]; M4[i,j] += efn(tr(a0),tr(b0))*sgm(efn,tr(h0))*(mp.conj(v10[pi]) if ht in P_LB0 else v10[pi])*mp_hO(onm,op,tr(a0),tr(b0))*wL[i]*wR[j]
                if w[5]=='TH_3p1_E12': [M4.__setitem__((i,i), -sg[i]*wL[i]*wR[i]) for i in range(3)]
                M4[3,3] = sg[3]*wL[3]*wR[3]*L4v; return M4[:3,:3]-M4[:3,3:4]*M4[3:4,:3]/M4[3,3]
            Le = mpo(Eo4,ECo4,w5_mp,w10_mp,E12_S['e']); eve, _ = mp_eigs(Le*Le.H); evu, _ = mp_eigs(sum((M*M.H for M in [mpo(Uo4[c],UCo4[c],w10_mp,w10_mp,E12_S['u'][c]) for c in range(3)]), mp.zeros(3,3))); diffs[reg] = (evn, evu, eve)
    dnu, du, de = [max(abs(a-b)/b for a,b in zip(diffs['standard'][k], diffs['bip_g8_tits'][k])) for k in range(3)]
    print(f"70-dps {tag} std==bip_g8_tits: rel(nu)={float(dnu):.2e}, rel(up)={float(du):.2e}, rel(lep)={float(de):.2e}", flush=True)
    tits_ok = tits_ok and (dnu<mp.mpf('1e-45')) and (du<mp.mpf('1e-45')) and (de<mp.mpf('1e-45'))
json.dump(dict(p52_top10=P52_TOP[:10], p52_pmns_top10=P52_PMNS[:10], old_top10=OLD_TOP[:10], tits_ok=bool(tits_ok), elapsed_s=round(time.time()-T0,2)), open(os.path.join(HERE,'results.json'),'w'), indent=1, default=str)
print(f"Done in {time.time()-T0:.2f}s.", flush=True)
