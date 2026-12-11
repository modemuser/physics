import sys; sys.dont_write_bytecode = True
import os, json, math, time, itertools, re; from fractions import Fraction as Fr; import numpy as np, sympy as sp, mpmath as mp; from sympy import Matrix, Poly, Symbol
mp.mp.dps = 70; T0 = time.time(); HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(os.path.dirname(HERE))
if ROOT not in sys.path: sys.path.insert(0, ROOT)
_f68 = os.path.join(ROOT, 'sims/run1968/run.py'); _ns = {'__file__': _f68}; exec(compile(open(_f68).read()[:open(_f68).read().index("say('Run 1968.")], 'p68', 'exec'), _ns)
globals().update({k: _ns[k] for k in ('TL','OL','PN','IDX','places','ckey','PAIRS','L0','LB0','EPS0','IDL','sgm','tits','is_auto','add','sub','QU','UC','QD','DC','EC','LM','COLS3')})
from physics import e8, tick, spacetime; from physics.e8 import ROOTS, CARTAN, act, neg, inner

R_LIST = list(ROOTS); R_SET = set(R_LIST); R_IDX = {r: i for i, r in enumerate(R_LIST)}; C8 = Matrix(CARTAN.tolist()); C8i = C8.inv(); eps = EPS0
x_s, t_s, u_s = Symbol('x'), Symbol('t'), Symbol('u'); U0_MP = 2*mp.cos(mp.pi/30); U0_F = float(U0_MP)
MIN_T, MIN_U = Poly(t_s**4+t_s**3-4*t_s**2-4*t_s+1, t_s, domain='QQ'), Poly(u_s**8-7*u_s**6+14*u_s**4-8*u_s**2+1, u_s, domain='QQ')
red_t = lambda e: sp.rem(Poly(sp.expand(e), t_s, domain='QQ'), MIN_T).as_expr(); red_u = lambda e: sp.rem(Poly(sp.expand(e), u_s, domain='QQ'), MIN_U).as_expr()
refl = lambda C, i0: Matrix(C.shape[0], C.shape[0], lambda r, c: (1 if r==c else 0)-(C[r,c] if r==i0 else 0))
def cox(C, o1): M = sp.eye(C.shape[0]); [M := refl(C, i-1)*M for i in o1]; return M
std_N = lambda N: [i for i in (4,2,3,5,1,6,7,8) if i<=N] + list(range(9, N+1))
def bip_N(N): col = {4:0,2:1,3:1,5:1,1:0}; [col.__setitem__(i, 1-col[i-1]) for i in range(6,N+1)]; return [i for i in range(1,N+1) if col[i]==1] + [i for i in range(1,N+1) if col[i]==0]

c8_std, c8_bip = cox(C8, std_N(8)), cox(C8, bip_N(8)); gw = list(std_N(8))*15 + [4,2,3,1,5,4,2,3,1,6,5,4,7,6,8]; g8 = sp.eye(8); [g8 := refl(C8, nd-1)*g8 for nd in gw]
assert g8*c8_std*g8.inv()==c8_bip and g8*Matrix(tick.tick_matrix(tuple(tick.STANDARD_ORDER)).tolist())*g8.inv()==Matrix(tick.tick_matrix((2,3,5,7,0,1,4,6,8)).tolist())
g8_np = np.array(g8.tolist(), dtype=np.int64); g8_map = {r: act(g8_np, r) for r in R_LIST}; g8_inv = {v: k for k, v in g8_map.items()}; g8_tits = IDL
[g8_tits := tits(tuple(1 if j==nd-1 else 0 for j in range(8)), eps)*g8_tits for nd in gw]; assert is_auto(g8_tits, eps) and all(g8_tits.img[r][1]==g8_map[r] for r in R_LIST); g8_eta = {r: g8_tits.img[r][0] for r in R_LIST}

t1 = u_s**2-2; su = lambda e: red_u(e**7-7*e**5+14*e**3-7*e); TM_U = {1:t1, 7:su(t1), 11:su(su(t1)), 13:su(su(su(t1)))}
SM_U = {1:-u_s**7+7*u_s**5-13*u_s**3+4*u_s, 7:u_s, 11:u_s**7-7*u_s**5+14*u_s**3-7*u_s, 13:2*u_s**7-13*u_s**5+22*u_s**3-7*u_s}
idt = sp.invert(Poly(4*t_s**3+3*t_s**2-8*t_s-4, t_s, domain='QQ'), MIN_T, domain='QQ').as_expr(); C_T = [red_t(p*idt) for p in (t_s**3+t_s**2-4*t_s-4, t_s**2+t_s-4, t_s+1, 1)]
C38 = Matrix(spacetime.cartan(38)); R_MAT = Matrix([[r[i] for r in R_LIST] for i in range(8)]); POCKETS = [(12,3),(13,8),(14,5),(18,12),(25,18),(38,30)]

def build_order_proj(onm):
    ofn = std_N if onm=='std' else bip_N; c8 = c8_std if onm=='std' else c8_bip; c8i = c8.inv(); J8 = c8 + c8i
    K8 = 5*sp.eye(8)+4*J8+2*J8*J8; K8i = (-K8**3+34*K8**2-336*K8+1294*sp.eye(8))/sp.Integer(1711); Jp = [sp.eye(8), J8, J8*J8, J8*J8*J8]; Jm = sp.zeros(8,8)
    for m in (1,7,11,13): Jm = (Jm + red_u(sp.invert(Poly(SM_U[m],u_s,domain='QQ'),MIN_U).as_expr())*(c8-c8i)*sum((red_u(C_T[k].subs(t_s,TM_U[m]))*Jp[k] for k in range(4)), sp.zeros(8,8)).applyfunc(red_u)).applyfunc(red_u)
    pinfo = {}
    for N, cyc in POCKETS:
        CN = C38[:N,:N]; MN = cox(CN, ofn(N)); PM = sp.zeros(N,N); [PM := PM*MN + c*sp.eye(N) for c in Poly(sp.cyclotomic_poly(cyc, x_s), x_s, domain='QQ').all_coeffs()]
        B = Matrix.vstack(*[(v*sp.ilcm(*[sp.fraction(e)[1] for e in v])).T for v in PM.nullspace()]); G = B*CN*B.T; Gi = G.inv(); B38p = Matrix.hstack(B, sp.zeros(B.rows, 38-N)); Pi38 = B38p.T*Gi*B38p*C38
        pinfo[N] = dict(cyc=cyc, B=B38p, G=G, Gi=Gi, Pi38=Pi38, Qn=(C38*Pi38)[:8,:8])
    return dict(c8=c8, K8i=K8i, Jm=Jm, pinfo=pinfo)

ORD = {nm: build_order_proj(nm) for nm in ('std', 'bip')}; c8_orbs = e8.orbits(np.array(c8_std.tolist(), dtype=np.int64))
print(f"RUN 2025: Built E12..E38 projectors in {time.time()-T0:.2f}s", flush=True)
PROJ_RES, SHARES = {}, {'std': {}, 'bip': {}}
def analyze_proj(onm, key, Pi_op, B_n=None, G_n=None):
    pi38 = ORD[onm]['pinfo'][38]['Pi38']; M_op = pi38 * Pi_op if key != 'E38' else pi38
    Z = np.array((M_op[:, :8] * R_MAT).tolist(), dtype=object); al_ex, blind = [], 0
    for j in range(240):
        z = Z[:, j]; nz = sum(z[a]*C38[a,b]*z[b] for a in range(38) for b in range(38) if C38[a,b])
        if nz == 0: blind += 1; al_ex.append(None)
        else: assert z[8] == 0; nu = sum(z[a]*C8[a,b]*z[b] for a in range(8) for b in range(8) if C8[a,b]); al_ex.append(Fr(int(sp.numer(nu/nz)), int(sp.denom(nu/nz))))
    SHARES[onm][key] = [0.0 if a is None else float(1 - 2*a) for a in al_ex]
    if onm == 'std':
        dir_blind = sum(1 for j in range(240) if all(V_dir[i,j]==0 for i in range(38))) if (key.startswith('E') and key!='E38' and (V_dir:=np.array((Pi_op[:,:8]*R_MAT).tolist(),dtype=object)) is not None) else 0
        orb_const = all(len({al_ex[R_IDX[r]] for r in o}) == 1 for o in c8_orbs); vals = sorted({a for a in al_ex if a is not None})
        cos2_l, pos_sum, rk_op = [], True, int(M_op.rank())
        if B_n is not None:
            B38, G38i, Gi = ORD[onm]['pinfo'][38]['B'], ORD[onm]['pinfo'][38]['Gi'], G_n.inv(); Cn38 = B_n*C38*B38.T
            cos2_l = sorted([round(float(x.real), 8) for x in np.linalg.eigvals(np.array((Gi*Cn38*G38i*Cn38.T).tolist(), dtype=np.float64))], reverse=True)
            pos_sum = bool(np.all(np.linalg.eigvalsh(np.array((Matrix.vstack(B_n,B38)*C38*Matrix.vstack(B_n,B38).T).tolist(), dtype=np.float64)) > -1e-9))
        PROJ_RES[key] = dict(rank=rk_op, dir_blind=dir_blind, e38_blind=blind, n_vals=len(vals), orb_const=orb_const, cos2=cos2_l, pos_sum=pos_sum, al_range=(str(vals[0]),str(vals[-1])))
        print(f"  {key:13s}: rk={rk_op} dir_bl={dir_blind:2d} e38_bl={blind:2d} n_vals={len(vals):2d} orb_c={str(orb_const):5s} pos={str(pos_sum):5s} cos2={cos2_l}", flush=True)

for onm in ('std', 'bip'):
    pi = ORD[onm]['pinfo']
    for N, _ in POCKETS: analyze_proj(onm, f"E{N}", pi[N]['Pi38'], pi[N]['B'] if N<38 else None, pi[N]['G'] if N<38 else None)
    for kn, pr in [('Casc13_18_25', pi[25]['Pi38']*pi[18]['Pi38']*pi[13]['Pi38']), ('Casc12_18_25', pi[25]['Pi38']*pi[18]['Pi38']*pi[12]['Pi38']), ('Casc_all', pi[25]['Pi38']*pi[18]['Pi38']*pi[14]['Pi38']*pi[13]['Pi38']*pi[12]['Pi38'])]: analyze_proj(onm, kn, pr)
G8_CONJ_U = {k: round(max(abs(SHARES['std'][k][i] - SHARES['bip'][k][R_IDX[g8_map[R_LIST[i]]]]) for i in range(240)), 12) for k in SHARES['std']}
print("g8-conjugacy of induced u=omega-alpha:", G8_CONJ_U, flush=True)

def make_ops_8(onm):
    d = ORD[onm]; K8i, Jm, pi = d['K8i'], d['Jm'], d['pinfo']; Q38 = C8*K8i; Pi38 = pi[38]['Pi38']; sym = {'K8inv': Q38}
    for N, _ in POCKETS[:-1]: Qn, Pn = pi[N]['Qn'], pi[N]['Pi38']; sym[f'Qn_{N}'], sym[f'KQK_{N}'], sym[f'P38P_{N}'] = Qn, C8*K8i*C8i*Qn*K8i, (Pn.T*C38*Pi38*Pn)[:8,:8]
    Pc = pi[25]['Pi38']*pi[18]['Pi38']*pi[13]['Pi38']; sym['Casc_13_18_25'] = (Pc.T*C38*Pi38*Pc)[:8,:8]
    sym['KQK_casc'] = sp.Rational(1,2)*C8*K8i*C8i*(pi[25]['Qn']*C8i*pi[18]['Qn']*C8i*pi[13]['Qn'] + pi[13]['Qn']*C8i*pi[18]['Qn']*C8i*pi[25]['Qn'])*K8i
    to_np = lambda M: np.array([[float(M[i,j].subs(u_s, U0_F)) for j in range(8)] for i in range(8)], dtype=np.float64)
    to_mp = lambda M: mp.matrix([[sum((mp.mpf(int(Poly(red_u(M[i,j]),u_s,domain='QQ').nth(k).p))/int(Poly(red_u(M[i,j]),u_s,domain='QQ').nth(k).q))*(U0_MP**k) for k in range(8)) for j in range(8)] for i in range(8)])
    ops_ex, ops_np, ops_mp = {}, {}, {}
    for k, Q in sym.items():
        Im = ((Q*Jm) - (Q*Jm).T)/2
        ops_ex[k+'_real'], ops_ex[k+'_herm'] = (Q, sp.zeros(8,8)), (Q, Im)
        ops_np[k+'_real'], ops_np[k+'_herm'] = to_np(Q)+0j, to_np(Q)+1j*to_np(Im)
        ops_mp[k+'_real'], ops_mp[k+'_herm'] = (to_mp(Q), mp.zeros(8,8)), (to_mp(Q), to_mp(Im))
    return ops_ex, ops_np, ops_mp
OEX, ONP, OMP = {}, {}, {}
for nm in ('std', 'bip'): OEX[nm], ONP[nm], OMP[nm] = make_ops_8(nm)
OP_CONJ = {k: (g8.T*OEX['bip'][k][0]*g8==OEX['std'][k][0] and g8.T*OEX['bip'][k][1]*g8==OEX['std'][k][1]) for k in OEX['std']}
print("g8-conjugacy of 8x8 operators: Qn/KQK/K8inv all=", all(v for k,v in OP_CONJ.items() if 'Qn_' in k or 'KQK_' in k or 'K8inv' in k), "| P38P/Casc any=", any(v for k,v in OP_CONJ.items() if 'P38P_' in k or 'Casc_' in k), flush=True)

qset = lambda k, ch, c=None, op=False: sorted([neg(r) if op else r for r in R_LIST if TL[r].kind==k and TL[r].charge==ch and (c is None or ckey(r)==c)], key=lambda r:[IDX[p] for p in places(r)])
QUc, UCc, QDc, DCc = [qset('Q',Fr(2,3),c) for c in COLS3], [qset('ubar(u)',Fr(2,3),c,True) for c in COLS3], [qset('Q',Fr(-1,3),c) for c in COLS3], [qset('dbar',Fr(-1,3),c,True) for c in COLS3]
EC, LM, W_TICK, H_UP_ALL = qset('e^c', Fr(1)), qset('L', Fr(-1)), sub(QDc[0][0], QUc[0][0]), set(LB0.values())
def get_plain52_ents(P, mode='std', pss=False):
    tf, orig = ((lambda r: r) if mode=='std' else (lambda r: g8_map[r])), ((lambda r: r) if mode=='std' else (lambda r: g8_inv[r]))
    bc = (lambda a,b,h: g8_eta[orig(a)]*g8_eta[orig(b)]*g8_eta[orig(h)]*eps(a,b)*sgm(eps,h)) if mode=='bip_g8_tits' else (lambda a,b,h: eps(a,b)*sgm(eps,h))
    ws = (lambda u: g8_eta[W_TICK]*g8_eta[orig(u)]*g8_eta[add(W_TICK,orig(u))]*eps(tf(W_TICK),u)) if mode=='bip_g8_tits' else (lambda u: eps(W_TICK, orig(u)))
    Pc = [p for p in PN if p not in P]; Pcp = [tuple(c) for c in itertools.combinations(Pc, 2)]; gp = lambda pool, tgs: [tf([r for r in pool if places(r)==(t if isinstance(t,tuple) else (t,))][0]) for t in tgs]
    smap = {LB0[pr]:i for i,pr in enumerate(Pcp)}|{L0[pr]:i for i,pr in enumerate(Pcp)}|{L0[P]:3}
    qu, uc, qd, dc = [gp(QUc[c],Pc+list(P) if pss else Pc) for c in range(3)], [gp(UCc[c],Pc+list(P) if pss else Pc) for c in range(3)], [gp(QDc[c],Pc) for c in range(3)], [gp(DCc[c],Pcp+[P]) for c in range(3)]
    ec, lm, Hdw = gp(EC, Pc), gp(LM, Pcp+[P]), {L0[P]}|{L0[pr] for pr in Pcp}
    mk = lambda rows, cols, is_l, alw, ru=None: [(i,j,smap.get(neg(add(orig(a),orig(b))),0),(ws(ru[i]) if ru else 1)*bc(a,b,tf(neg(add(orig(a),orig(b))))),a,b,b if is_l else a,a if is_l else b,tf(neg(add(orig(a),orig(b))))) for i,a in enumerate(rows) for j,b in enumerate(cols) if inner(a,b)==-1 and neg(add(orig(a),orig(b))) in alw]
    return dict(up=[mk(qu[c],uc[c],False,H_UP_ALL) for c in range(3)], dn_w=[mk(qd[c],dc[c],False,Hdw,qu[c][:3]) for c in range(3)], dn_s=[mk(qd[c],dc[c][:3],False,{L0[P]},qu[c][:3]) for c in range(3)], lep_w=mk(ec,lm,True,Hdw), lep_s=mk(ec,lm[:3],True,{L0[P]}))

Lo, Ro = {'e':[],'d':[],'u':[]}, {'e':[],'d':[],'u':[]}
for r in R_LIST:
    if OL[r].generation and OL[r].generation>0:
        if OL[r].kind in Lo: Lo[OL[r].kind].append(r)
        if OL[r].kind.endswith('^c') and OL[r].kind[:-2] in Ro: Ro[OL[r].kind[:-2]].append(r)
colw = lambda l: l.colour if isinstance(l.colour, tuple) else (0,0); S13 = e8.S[1]@e8.S[3]; u0s = [r for r in Lo['u'] if OL[r].generation==1 and colw(OL[r])==sorted({colw(OL[x]) for x in Lo['u']})[0]][0]
ocols = [colw(OL[u0s]), colw(OL[act(S13,u0s)]), colw(OL[act(S13,act(S13,u0s))])]
Eo4, ECo4 = sorted(Lo['e'],key=lambda r:OL[r].generation), sorted(Ro['e'],key=lambda r:OL[r].generation)
Do4, Uo4 = [sorted([r for r in Lo['d'] if colw(OL[r])==c],key=lambda r:OL[r].generation) for c in ocols], [sorted([r for r in Lo['u'] if colw(OL[r])==c],key=lambda r:OL[r].generation) for c in ocols]
part_o = lambda ll, rp: [[b for b in rp if OL[b].generation==g and any(neg(add(a,b)) in R_SET for a in ll)][0] for g in (1,2,3,4)]
DCo4, UCo4, W_OLD = [part_o(dl,Ro['d']) for dl in Do4], [part_o(ul,Ro['u']) for ul in Uo4], (0,-1,0,0,0,0,0,0)
C12_np = np.array(spacetime.cartan(12), dtype=np.int64); f12 = [(i,j) for i in range(12) for j in range(12) if i<j and C12_np[i,j]==-1]
eps12 = lambda a,b: -1 if (sum(a[i]*b[i] for i in range(12))+sum(a[i]*b[j] for i,j in f12))%2 else 1; n1, n2 = spacetime.null_links(12)[0], spacetime.null_links(12)[1]
e12s = lambda a8, b8: (lambda A,B: eps12(A,B)*eps12(tuple(-(u+v) for u,v in zip(A,B)),tuple(u+v for u,v in zip(A,B))))(tuple(u+v for u,v in zip(list(a8)+[0]*4,n1)), tuple(u+v for u,v in zip(list(b8)+[0]*4,n2)))
E12_S = {'e':[e12s(Eo4[i],ECo4[i]) for i in range(4)], 'd':[[e12s(Do4[c][i],DCo4[c][i]) for i in range(4)] for c in range(3)], 'u':[[e12s(Uo4[c][i],UCo4[c][i]) for i in range(4)] for c in range(3)]}
def get_older_ents(mode='std'):
    tf = (lambda r: r) if mode=='std' else (lambda r: g8_map[r]); bc = (lambda a,b,h: g8_eta[g8_inv[a]]*g8_eta[g8_inv[b]]*g8_eta[g8_inv[h]]*eps(a,b)*sgm(eps,h)) if mode=='bip_g8_tits' else (lambda a,b,h: eps(a,b)*sgm(eps,h))
    ws = (lambda u: g8_eta[W_OLD]*g8_eta[g8_inv[u]]*g8_eta[add(W_OLD,g8_inv[u])]*eps(tf(W_OLD),u)) if mode=='bip_g8_tits' else (lambda u: eps(W_OLD, g8_inv[u] if mode=='bip_g8_tits' else u))
    mk = lambda rows, cols, ru=None: [(i,j,OL[rows[i]].generation-1,(ws(tf(ru[i])) if ru else 1)*bc(tf(a),tf(b),tf(neg(add(a,b)))),tf(a),tf(b),tf(a),tf(b),tf(neg(add(a,b)))) for i,a in enumerate(rows) for j,b in enumerate(cols) if i!=j and inner(a,b)==-1]
    return dict(e=mk(Eo4,ECo4), d=[mk(Do4[c],DCo4[c],Uo4[c]) for c in range(3)], u=[mk(Uo4[c],UCo4[c]) for c in range(3)])

R8_NP = np.array(R_LIST, dtype=np.float64); PAIR_NP = {opk: R8_NP @ ONP['std'][opk] @ R8_NP.T for opk in ONP['std']}
def weight_val_fast(opk, mkey, a, b, L_r, R_r, h):
    val = complex(PAIR_NP[opk][R_IDX[a], R_IDX[b]])
    if mkey == 'none': return val
    msrc, mmode, mfn = mkey.split(':'); sh = SHARES['std'][msrc]; uL, uR, uH = sh[R_IDX[L_r]], sh[R_IDX[R_r]], sh[R_IDX[h]]
    u = max(-1+1e-12, min(1-1e-12, (uL-uR)/(1-uL*uR) if mmode=='LR' else uH)); return val * ({'N':(1-u)/(1+u), 'psi2':(1+u)**2, 'sech2':max(1e-30,1-u*u)}[mfn])
def weight_mp70(onm, opk, mkey, a, b, L_r, R_r, h):
    Rm, Im = OMP[onm][opk]; val = mp.mpc(sum(a[i]*Rm[i,j]*b[j] for i in range(8) if a[i] for j in range(8) if b[j]), sum(a[i]*Im[i,j]*b[j] for i in range(8) if a[i] for j in range(8) if b[j]))
    if mkey == 'none': return val
    msrc, mmode, mfn = mkey.split(':'); sh = SHARES[onm][msrc]; uL, uR, uH = sh[R_IDX[L_r]], sh[R_IDX[R_r]], sh[R_IDX[h]]
    u = max(-1+1e-12, min(1-1e-12, (uL-uR)/(1-uL*uR) if mmode=='LR' else uH)); return val * ({'N':(1-u)/(1+u), 'psi2':(1+u)**2, 'sech2':max(mp.mpf('1e-65'),1-u*u)}[mfn])

def pdgval(f, desc):
    def walk(o):
        if isinstance(o, dict):
            if o.get('description')==desc and o.get('pdg_values'): yield o
            for v in o.values(): yield from walk(v)
        elif isinstance(o, list):
            for v in o: yield from walk(v)
    v = next(walk(json.load(open(os.path.join(ROOT, f'sims/run1926/pdg/{f}.json')))))['pdg_values'][0]; return v['value']*{'MeV':1.0,'GeV':1000.0}[v['unit']]
M_PDG = {'u':pdgval('Q002','u-QUARK MASS'),'c':pdgval('Q004','c-QUARK MASS'),'t':pdgval('Q007','t-Quark Mass (Direct Measurements)'),'d':pdgval('Q001','d-QUARK MASS'),'s':pdgval('Q003','s-QUARK MASS'),'b':pdgval('Q005','b-QUARK MASS'),'e':pdgval('S003','e MASS'),'mu':pdgval('S004','mu MASS'),'tau':pdgval('S035','tau MASS')}
MZ_MEM = {'u':1.27,'c':619.0,'t':171700.0,'d':2.90,'s':55.0,'b':2890.0,'e':0.48657,'mu':102.718,'tau':1746.24}
VMEAS = np.array([[{k: float(v) for k, v in re.findall(r'\|V_(\w\w)\| ([0-9.]+)', open(os.path.join(ROOT, 'notes/literature/pdg-ckm-2026.md')).read())}[a+b] for b in 'dsb'] for a in 'uct']); fac = lambda a, b: max(a/b, b/a) if (a>0 and b>0) else 1e9
def score9(su, sd, sl, absV, MREF):
    tu, td, tl = (MREF['c']/MREF['u'], MREF['t']/MREF['c']), (MREF['s']/MREF['d'], MREF['b']/MREF['s']), (MREF['mu']/MREF['e'], MREF['tau']/MREF['mu'])
    r = lambda s: (s[1]/s[0], s[2]/s[1]) if s[0]>1e-13*max(1e-13,s[2]) else (0.0,0.0); ru, rd, rl = r(su), r(sd), r(sl)
    eu, ed, el = (max(fac(ru[0],tu[0]),fac(ru[1],tu[1])) if ru[0] else 1e9), (max(fac(rd[0],td[0]),fac(rd[1],td[1])) if rd[0] else 1e9), (max(fac(rl[0],tl[0]),fac(rl[1],tl[1])) if rl[0] else 1e9)
    preds = np.concatenate([su,sd,sl]); meass = np.array([MREF[k] for k in ('u','c','t','d','s','b','e','mu','tau')])
    ma = float(np.max(np.maximum(preds/(np.exp(np.mean(np.log(preds/meass)))*meass),(np.exp(np.mean(np.log(preds/meass)))*meass)/preds))) if np.min(preds)>0 else 1e9
    return eu, ed, el, max(eu,ed,el), ma, float(np.max(np.abs(absV-VMEAS))), ru, rd, rl

OMEGA_C = np.exp(2j*np.pi/3.0)
def eval_p52_batch(blk, v4, cm, wide, pss):
    U, D, L = np.einsum('ks,csij->kcij', v4, blk['up']), np.einsum('ks,csij->kcij', v4, blk['dn_w' if wide else 'dn_s']), np.einsum('ks,sij->kij', v4, blk['lep_w' if wide else 'lep_s'])
    if pss:
        d = U[:,:,3:5,3:5]; det = d[:,:,0,0]*d[:,:,1,1] - d[:,:,0,1]*d[:,:,1,0]
        if np.any(np.abs(det) < 1e-12): return None
        U = U[:,:,:3,:3] - U[:,:,:3,3:5] @ (np.stack([np.stack([d[:,:,1,1],-d[:,:,0,1]],-1),np.stack([-d[:,:,1,0],d[:,:,0,0]],-1)],-2)/det[:,:,None,None]) @ U[:,:,3:5,:3]
    GU, GD = (U[:,0]@U[:,0].conj().transpose(0,2,1), D[:,0]@D[:,0].conj().transpose(0,2,1)) if cm=='c0' else ((np.einsum('kcij,kclj->kil',U,U.conj()), np.einsum('kcij,kclj->kil',D,D.conj())) if cm=='trace' else (lambda Uo,Do: (Uo@Uo.conj().transpose(0,2,1), Do@Do.conj().transpose(0,2,1)))(U[:,0]+OMEGA_C*U[:,1]+(OMEGA_C**2)*U[:,2], D[:,0]+OMEGA_C*D[:,1]+(OMEGA_C**2)*D[:,2]))
    eu, vu = np.linalg.eigh(0.5*(GU+GU.conj().transpose(0,2,1))); ed, vd = np.linalg.eigh(0.5*(GD+GD.conj().transpose(0,2,1))); el, _ = np.linalg.eigh(0.5*(L@L.conj().transpose(0,2,1)+(L@L.conj().transpose(0,2,1)).conj().transpose(0,2,1))); V = np.einsum('kji,kjl->kil', vu.conj(), vd)
    return np.sqrt(np.maximum(0.0,eu.real)), np.sqrt(np.maximum(0.0,ed.real)), np.sqrt(np.maximum(0.0,el.real)), np.abs(V), np.imag(V[:,0,1]*V[:,1,2]*np.conj(V[:,0,2])*np.conj(V[:,1,1]))

ALL_COMBOS = ([(f'{pfx}_{N}_{tp}','none') for N in (12,13,14,18,25) for pfx in ('Qn','KQK','P38P') for tp in ('real','herm')] + [('K8inv_herm','none'),('Casc_13_18_25_herm','none'),('KQK_casc_herm','none')]
              + [(f'KQK_{N}_herm', f'E{N}:{mm}:{fn}') for N in (12,13,14,18,25) for mm in ('LR','H') for fn in ('N','psi2','sech2')]
              + [(f'P38P_{N}_herm', f'E{N}:LR:{fn}') for N in (12,13,14,18,25) for fn in ('N','sech2')]
              + [(op, f'Casc13_18_25:{mm}:{fn}') for op in ('KQK_casc_herm','Casc_13_18_25_herm','K8inv_herm') for mm in ('LR','H') for fn in ('N','psi2','sech2')]
              + [('K8inv_herm', f'E{N}:LR:{fn}') for N in (12,13,14,18,25) for fn in ('N','sech2')])
def dec_blk(ents, nr, nc, opk, mkey):
    B = np.zeros((4, nr, nc), dtype=np.complex128)
    for i,j,sl,bc,a,b,L_r,R_r,h in ents: B[sl,i,j] += bc * weight_val_fast(opk, mkey, a, b, L_r, R_r, h)
    return B

RES_UNIT, RES_1D = [], []; v_unit = np.ones((1, 4), dtype=np.complex128); rg, tg = np.logspace(-3, 3, 61), np.linspace(0, 2*np.pi, 37)[:-1]
PATS = [('s0', np.column_stack([rg, np.ones(61), np.ones(61), np.ones(61)])), ('s1', np.column_stack([np.ones(61), rg, np.ones(61), np.ones(61)])), ('s2', np.column_stack([np.ones(61), np.ones(61), rg, np.ones(61)])), ('ph0', np.column_stack([np.exp(1j*tg), np.ones(36), np.ones(36), np.ones(36)]))]
for pss in (False, True):
    for P in PAIRS:
        pd = get_plain52_ents(P, 'std', pss); nu = 5 if pss else 3; ps = ''.join(P)
        for opk, mkey in ALL_COMBOS:
            blk = dict(up=np.stack([dec_blk(pd['up'][c],nu,nu,opk,mkey) for c in range(3)]), dn_s=np.stack([dec_blk(pd['dn_s'][c],3,3,opk,mkey) for c in range(3)]), dn_w=np.stack([dec_blk(pd['dn_w'][c],3,4,opk,mkey) for c in range(3)]), lep_s=dec_blk(pd['lep_s'],3,3,opk,mkey), lep_w=dec_blk(pd['lep_w'],3,4,opk,mkey))
            for cm, wide in itertools.product(('c0','trace','omega'), (False, True)):
                if (out := eval_p52_batch(blk, v_unit, cm, wide, pss)) is None: continue
                su, sd, sl, abV, Jv = out
                if su[0,0]>1e-12*su[0,2] and sd[0,0]>1e-12*sd[0,2] and sl[0,0]>1e-12*sl[0,2]:
                    _,_,_,ew,ma,dv,ru,rd,rl = score9(su[0],sd[0],sl[0],abV[0],M_PDG); _,_,_,ew_mz,_,_,_,_,_ = score9(su[0],sd[0],sl[0],abV[0],MZ_MEM)
                    RES_UNIT.append(dict(fw='P52_Pss' if pss else 'P52_noSS', P=ps, op=opk, m=mkey, cm=cm, wide=wide, ew=ew, ew_mz=ew_mz, ma=ma, dv=dv, J=float(Jv[0]), V=(float(abV[0,0,1]),float(abV[0,1,2]),float(abV[0,0,2])), ru=ru, rd=rd, rl=rl))
for fw_pss in (False, True):
    fwn = 'P52_Pss' if fw_pss else 'P52_noSS'; top_c = sorted({(r['op'], r['m']) for r in RES_UNIT if r['fw']==fwn}, key=lambda km: min(r['ew'] for r in RES_UNIT if r['op']==km[0] and r['m']==km[1] and r['fw']==fwn))[:6]
    best_P = tuple(min((r for r in RES_UNIT if r['fw']==fwn), key=lambda r: r['ew'])['P'])
    for P in sorted({('2','3'), ('2','X'), ('3','4'), best_P}):
        pd = get_plain52_ents(P, 'std', fw_pss); nu = 5 if fw_pss else 3; ps = ''.join(P)
        for opk, mkey in top_c:
            blk = dict(up=np.stack([dec_blk(pd['up'][c],nu,nu,opk,mkey) for c in range(3)]), dn_s=np.stack([dec_blk(pd['dn_s'][c],3,3,opk,mkey) for c in range(3)]), dn_w=np.stack([dec_blk(pd['dn_w'][c],3,4,opk,mkey) for c in range(3)]), lep_s=dec_blk(pd['lep_s'],3,3,opk,mkey), lep_w=dec_blk(pd['lep_w'],3,4,opk,mkey))
            for cm, wide, (pname, vmat) in itertools.product(('c0','trace','omega'), (False, True), PATS):
                if (out := eval_p52_batch(blk, vmat.astype(np.complex128), cm, wide, fw_pss)) is None: continue
                su, sd, sl, abV, Jv = out
                for idx in np.where((su[:,0]>1e-12*su[:,2])&(sd[:,0]>1e-12*sd[:,2])&(sl[:,0]>1e-12*sl[:,2]))[0]:
                    _,_,_,ew,ma,dv,ru,rd,rl = score9(su[idx],sd[idx],sl[idx],abV[idx],M_PDG)
                    if ew <= 35.0 or dv <= 0.03: _,_,_,ew_mz,_,_,_,_,_ = score9(su[idx],sd[idx],sl[idx],abV[idx],MZ_MEM); RES_1D.append(dict(fw=fwn, P=ps, op=opk, m=mkey, cm=cm, wide=wide, pat=pname, v4=vmat[idx].tolist(), ew=ew, ew_mz=ew_mz, ma=ma, dv=dv, J=float(Jv[idx]), V=(float(abV[idx,0,1]),float(abV[idx,1,2]),float(abV[idx,0,2])), ru=ru, rd=rd, rl=rl))

OLD_ENTS = get_older_ents('std'); OLD_UNIT, OLD_1D = [], []
for opk, mkey in ALL_COMBOS[:35]:
    Me0, Md0, Mu0 = dec_blk(OLD_ENTS['e'],4,4,opk,mkey).sum(0), [dec_blk(OLD_ENTS['d'][c],4,4,opk,mkey).sum(0) for c in range(3)], [dec_blk(OLD_ENTS['u'][c],4,4,opk,mkey).sum(0) for c in range(3)]
    for dm in ('only4_E12', 'TH_3p1_E12'):
        def ss3(M4, sg, wL, wR): A = wL[:,None]*M4*wR[None,:]; ([A.__setitem__((i,i), -sg[i]*wL[i]*wR[i]) for i in range(3)] if dm=='TH_3p1_E12' else None); A[3,3] = sg[3]*wL[3]*wR[3]; return A[:3,:3]-A[:3,3:4]@A[3:4,:3]/A[3,3]
        def sc_old(w4):
            Le = ss3(Me0,E12_S['e'],np.ones(4),w4); Gd = sum(ss3(Md0[c],E12_S['d'][c],w4,np.ones(4))@ss3(Md0[c],E12_S['d'][c],w4,np.ones(4)).conj().T for c in range(3)); Gu = sum(ss3(Mu0[c],E12_S['u'][c],w4,w4)@ss3(Mu0[c],E12_S['u'][c],w4,w4).conj().T for c in range(3))
            eu, vu = np.linalg.eigh(0.5*(Gu+Gu.conj().T)); ed, vd = np.linalg.eigh(0.5*(Gd+Gd.conj().T)); el, _ = np.linalg.eigh(0.5*(Le@Le.conj().T+(Le@Le.conj().T).conj().T)); su, sd, sl = np.sqrt(np.maximum(0.0,eu.real)), np.sqrt(np.maximum(0.0,ed.real)), np.sqrt(np.maximum(0.0,el.real)); V = vu.conj().T@vd
            if su[0]>1e-12*su[2] and sd[0]>1e-12*sd[2] and sl[0]>1e-12*sl[2]:
                _,_,_,ew,ma,dv,ru,rd,rl = score9(su,sd,sl,np.abs(V),M_PDG); _,_,_,ew_mz,_,_,_,_,_ = score9(su,sd,sl,np.abs(V),MZ_MEM)
                return dict(fw='old_C4ss', dm=dm, op=opk, m=mkey, ew=ew, ew_mz=ew_mz, ma=ma, dv=dv, J=float(np.imag(V[0,1]*V[1,2]*np.conj(V[0,2])*np.conj(V[1,1]))), V=(float(abs(V[0,1])),float(abs(V[1,2])),float(abs(V[0,2]))), ru=ru, rd=rd, rl=rl)
        if (r0 := sc_old(np.ones(4))) is not None: OLD_UNIT.append(r0)
        for pos, wv in itertools.product((0,1,2,3), rg):
            w4 = np.ones(4); w4[pos] = wv
            if (r1 := sc_old(w4)) is not None and r1['ew'] <= 25.0: r1.update(pos=pos, wv=float(wv)); OLD_1D.append(r1)

for L_ in (RES_UNIT, RES_1D, OLD_UNIT, OLD_1D): L_.sort(key=lambda d: (d['ew'], d['dv']))
for tag, L_ in [('Unit P52_noSS', [r for r in RES_UNIT if r['fw']=='P52_noSS']), ('Unit P52_Pss', [r for r in RES_UNIT if r['fw']=='P52_Pss']), ('1D P52_noSS', [r for r in RES_1D if r['fw']=='P52_noSS']), ('1D P52_Pss', [r for r in RES_1D if r['fw']=='P52_Pss']), ('Unit old_C4ss', OLD_UNIT), ('1D old_C4ss', OLD_1D)]:
    print(f"\n[{tag}] (n={len(L_)}):")
    for r in L_[:2]: print(f"  ew={r['ew']:.3f}(MZ={r['ew_mz']:.2f}) abs={r['ma']:.2f} dV={r['dv']:.4f} J={r['J']:+.2e} | {r['op']} {r['m']} {r.get('P','')} {r.get('cm','')} w={r.get('wide','')} dm={r.get('dm','')} U=({r['ru'][0]:.1f},{r['ru'][1]:.1f}) D=({r['rd'][0]:.1f},{r['rd'][1]:.1f}) L=({r['rl'][0]:.1f},{r['rl'][1]:.1f})", flush=True)
ckm_best = min([r for r in RES_UNIT if r['dv']<0.05] or RES_UNIT, key=lambda d: d['dv'])
print(f"\n[Unit Best CKM]: dV={ckm_best['dv']:.4f} V=({ckm_best['V'][0]:.4f},{ckm_best['V'][1]:.4f},{ckm_best['V'][2]:.5f}) J={ckm_best['J']:+.2e} ew={ckm_best['ew']:.2f} | {ckm_best['fw']} {ckm_best['op']} {ckm_best['m']} P={ckm_best['P']} {ckm_best['cm']}")

WINNERS = [L_[0] for L_ in ([r for r in RES_UNIT if r['fw']=='P52_Pss' and ('KQK' in r['op'] or 'Qn' in r['op']) and r['m']=='none'], [r for r in RES_1D if r['fw']=='P52_Pss'], OLD_1D or OLD_UNIT) if L_][:3]
def mp70_verify(w):
    diffs = {}
    for mode in ('std', 'bip_g8_tits'):
        onm = 'std' if mode=='std' else 'bip'
        if w['fw'].startswith('P52'):
            pss = (w['fw']=='P52_Pss'); pd = get_plain52_ents(tuple(w['P']), mode, pss); v4 = [mp.mpc(complex(x).real, complex(x).imag) for x in w.get('v4', [1,1,1,1])]
            nu = 5 if pss else 3; mk_m = lambda ents, nr, nc: mp.matrix([[sum((bc*v4[sl]*weight_mp70(onm,w['op'],w['m'],a,b,L_r,R_r,h) for i,j,sl,bc,a,b,L_r,R_r,h in ents if i==r0 and j==c0), mp.mpc(0)) for c0 in range(nc)] for r0 in range(nr)])
            Um = [mk_m(pd['up'][c], nu, nu) for c in range(3)]; Um = ([M[:3,:3]-M[:3,3:5]*(M[3:5,3:5]**-1)*M[3:5,:3] for M in Um] if pss else Um); Dm = [mk_m(pd['dn_w' if w['wide'] else 'dn_s'][c], 3, 4 if w['wide'] else 3) for c in range(3)]
            GU, GD = (Um[0]*Um[0].H, Dm[0]*Dm[0].H) if w['cm']=='c0' else ((sum((M*M.H for M in Um), mp.zeros(3,3)), sum((M*M.H for M in Dm), mp.zeros(3,3))) if w['cm']=='trace' else (lambda wp: ((Um[0]+wp*Um[1]+wp**2*Um[2])*(Um[0]+wp*Um[1]+wp**2*Um[2]).H, (Dm[0]+wp*Dm[1]+wp**2*Dm[2])*(Dm[0]+wp*Dm[1]+wp**2*Dm[2]).H))(mp.exp(2j*mp.pi/3)))
        else:
            oe = get_older_ents(mode); w4 = [mp.mpf(1)]*4; w4[w['pos']] = mp.mpf(w['wv']) if 'pos' in w else mp.mpf(1)
            def mko(ents, sg, wL, wR): M4 = mp.zeros(4,4); [M4.__setitem__((i,j), M4[i,j]+bc*weight_mp70(onm,w['op'],w['m'],a,b,L_r,R_r,h)*wL[i]*wR[j]) for i,j,sl,bc,a,b,L_r,R_r,h in ents]; ([M4.__setitem__((i,i), -sg[i]*wL[i]*wR[i]) for i in range(3)] if w['dm']=='TH_3p1_E12' else None); M4[3,3] = sg[3]*wL[3]*wR[3]; return M4[:3,:3]-M4[:3,3:4]*M4[3:4,:3]/M4[3,3]
            GU, GD = sum((M*M.H for M in [mko(oe['u'][c],E12_S['u'][c],w4,w4) for c in range(3)]), mp.zeros(3,3)), sum((M*M.H for M in [mko(oe['d'][c],E12_S['d'][c],w4,[mp.mpf(1)]*4) for c in range(3)]), mp.zeros(3,3))
        evu, VU = mp.eighe(0.5*(GU+GU.H)); evd, VD = mp.eighe(0.5*(GD+GD.H)); V = VU.H * VD
        diffs[mode] = ([mp.sqrt(max(0,mp.re(x))) for x in evu], [mp.sqrt(max(0,mp.re(x))) for x in evd], abs(mp.im(V[0,1]*V[1,2]*mp.conj(V[0,2])*mp.conj(V[1,1]))))
    return float(max(max(abs(a-b)/max(mp.mpf(1),a) for a,b in zip(diffs['std'][0],diffs['bip_g8_tits'][0])), max(abs(a-b)/max(mp.mpf(1),a) for a,b in zip(diffs['std'][1],diffs['bip_g8_tits'][1])), abs(diffs['std'][2]-diffs['bip_g8_tits'][2])))

print("\n[70-dps mpmath std == bip_g8_tits verification]:")
TITS_RES = []
for idx, w in enumerate(WINNERS): dt = mp70_verify(w); TITS_RES.append(dict(winner=idx+1, fw=w['fw'], op=w['op'], m=w['m'], tits_diff=dt)); print(f"  Winner#{idx+1} ({w['fw']} {w['op']} {w['m']}): std==bip_g8_tits diff={dt:.2e}", flush=True)
json.dump(dict(elapsed_s=round(time.time()-T0,2), proj_geometry=PROJ_RES, g8_conj_u=G8_CONJ_U, op_conj_KQK_all=all(v for k,v in OP_CONJ.items() if 'Qn_' in k or 'KQK_' in k or 'K8inv' in k),
               unit_noss_top5=[r for r in RES_UNIT if r['fw']=='P52_noSS'][:5], unit_pss_top5=[r for r in RES_UNIT if r['fw']=='P52_Pss'][:5],
               p52_1d_noss_top5=[r for r in RES_1D if r['fw']=='P52_noSS'][:5], p52_1d_pss_top5=[r for r in RES_1D if r['fw']=='P52_Pss'][:5],
               old_unit_top5=OLD_UNIT[:5], old_1d_top5=OLD_1D[:5], ckm_best=ckm_best, tits_verified=TITS_RES), open(os.path.join(HERE,'results.json'),'w'), indent=1, default=str)
print(f"Done in {time.time()-T0:.2f}s.", flush=True)
