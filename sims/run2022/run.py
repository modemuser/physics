"""Run 2022: Fast 10-vs-5bar Plain 5-2 inversion probe on tick_frame_label (all 10 pairs P)."""
import sys; sys.dont_write_bytecode = True
import os, json, math, time, itertools
from collections import deque
from fractions import Fraction as Fr
import numpy as np, sympy as sp, mpmath as mp
from sympy import Matrix, Poly, Symbol
from scipy.optimize import least_squares

mp.mp.dps = 70
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
if ROOT not in sys.path: sys.path.insert(0, ROOT)
exec(compile(open(os.path.join(ROOT, 'sims/run1968/run.py')).read().split("say('Run 1968.")[0], 'p1968', 'exec'), globals())
import physics.e8 as e8, physics.tick as tick, physics.spacetime as spacetime

T0, LOG = time.time(), []
def say(*a): s = ' '.join(str(x) for x in a); print(s, flush=True); LOG.append(s)

x_s, t_s, u_s = Symbol('x'), Symbol('t'), Symbol('u')
MIN_T = Poly(t_s**4 + t_s**3 - 4*t_s**2 - 4*t_s + 1, t_s, domain='QQ')
MIN_U = Poly(u_s**8 - 7*u_s**6 + 14*u_s**4 - 8*u_s**2 + 1, u_s, domain='QQ')
U0_MP = 2 * mp.cos(mp.pi / 30)
red_t = lambda e: sp.rem(Poly(sp.expand(e), t_s, domain='QQ'), MIN_T).as_expr()
red_u = lambda e: sp.rem(Poly(sp.expand(e), u_s, domain='QQ'), MIN_U).as_expr()
def u_mp(expr):
    p, s = Poly(red_u(expr), u_s, domain='QQ'), mp.mpf(0)
    for k in range(7, -1, -1): c = p.nth(k); s = s * U0_MP + mp.mpf(int(c.p)) / mp.mpf(int(c.q))
    return s

C8, R_LIST = Matrix(e8.CARTAN.tolist()), list(e8.ROOTS)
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
LAM38 = next(mp.findroot(lambda z: sum(mp.mpf(int(c))*(z**i) for i, c in enumerate(reversed(Poly(f, x_s).all_coeffs()))), max(float(r.as_real_imag()[0]) for r in Poly(f, x_s).nroots(n=30) if abs(sp.im(r)) < 1e-20), tol=mp.mpf(10)**(-65)) for f, _ in sp.factor_list(chi38.as_expr())[1] if any(abs(abs(complex(r))-1) > 1e-9 for r in Poly(f, x_s).nroots(n=30)))
LN_LAM38, t1_u, sig_u = float(mp.log(LAM38)), u_s**2 - 2, lambda e: red_u(e**7 - 7*e**5 + 14*e**3 - 7*e)
TM_U = {1: t1_u, 7: sig_u(t1_u), 11: sig_u(sig_u(t1_u)), 13: sig_u(sig_u(sig_u(t1_u)))}
SM_U = {1: -u_s**7+7*u_s**5-13*u_s**3+4*u_s, 7: u_s, 11: u_s**7-7*u_s**5+14*u_s**3-7*u_s, 13: 2*u_s**7-13*u_s**5+22*u_s**3-7*u_s}
inv_dt = sp.invert(Poly(4*t_s**3 + 3*t_s**2 - 8*t_s - 4, t_s, domain='QQ'), MIN_T, domain='QQ').as_expr()
CT_EX = [red_t((t_s**3+t_s**2-4*t_s-4)*inv_dt), red_t((t_s**2+t_s-4)*inv_dt), red_t((t_s+1)*inv_dt), red_t(inv_dt)]
def pocket(N, part, ofn):
    CN = Matrix(spacetime.cartan(N)); MN, Mp = cox(CN, ofn(N)), sp.zeros(N, N)
    for c in Poly(sp.cyclotomic_poly(part, x_s), x_s, domain='QQ').all_coeffs(): Mp = Mp * MN + c * sp.eye(N)
    B = Matrix.vstack(*[(v * sp.ilcm(*[sp.fraction(e)[1] for e in v])).T for v in Mp.nullspace()])
    return CN, MN, B.T * (B * CN * B.T).inv() * B * CN
def build_ops(ord_name):
    ofn = std_ord if ord_name == 'standard' else bip_ord
    c8 = cox(C8, ofn(8)); c8i = c8.inv(); J8 = c8 + c8i; I8 = sp.eye(8)
    K8 = 5*I8 + 4*J8 + 2*J8*J8; K8_inv = (-K8**3 + 34*K8**2 - 336*K8 + 1294*I8) / sp.Integer(1711)
    Jpws, J_mat = [I8, J8, J8*J8, J8*J8*J8], sp.zeros(8, 8)
    for m in (1, 7, 11, 13):
        Pim = sum((red_u(CT_EX[k].subs(t_s, TM_U[m])) * Jpws[k] for k in range(4)), sp.zeros(8, 8)).applyfunc(red_u)
        J_mat = (J_mat + red_u(sp.invert(Poly(SM_U[m], u_s, domain='QQ'), MIN_U).as_expr()) * (c8 - c8i) * Pim).applyfunc(red_u)
    CN13, M13, PR13 = pocket(13, 8, ofn); CN18, _, PR18 = pocket(18, 12, ofn)
    Q13, Q13_J13, Q18 = (CN13*PR13)[:8,:8], (CN13*M13*M13*PR13)[:8,:8], (CN18*PR18)[:8,:8]
    specs = {'I': (C8, (C8*J_mat).applyfunc(red_u)), 'K8inv': (C8*K8_inv, (C8*K8_inv*J_mat).applyfunc(red_u)), 'Q18_skew': (Q18, (((Q18*J_mat)-(Q18*J_mat).T)/2).applyfunc(red_u)), '13_J13': (Q13, Q13_J13)}
    to_mp = lambda M: [[u_mp(M[i, j]) for j in range(8)] for i in range(8)]
    return dict(c8=c8, W=Matrix(tick.tick_matrix(tuple(tick.STANDARD_ORDER) if ord_name=='standard' else (2,3,5,7,0,1,4,6,8)).tolist()), ops={k: (to_mp(R), to_mp(I)) for k, (R, I) in specs.items()})

ORD = {nm: build_ops(nm) for nm in ('standard', 'bipartite')}
EDGES = [(1, 3), (3, 4), (4, 2), (4, 5), (5, 6), (6, 7), (7, 8)]
orient = lambda o: tuple(0 if o.index(u) < o.index(v) else 1 for u, v in EDGES)
q_bfs, vis, h_word = deque([(orient(std_ord(8)), [])]), {orient(std_ord(8))}, None
while q_bfs:
    co, wl = q_bfs.popleft()
    if co == orient(bip_ord(8)): h_word = wl; break
    for v in range(1, 9):
        inc = [e for e, (x, y) in enumerate(EDGES) if x == v or y == v]
        if all((co[e]==0 if EDGES[e][0]==v else co[e]==1) for e in inc) or not any((co[e]==0 if EDGES[e][0]==v else co[e]==1) for e in inc):
            nc = list(co)
            for e in inc: nc[e] = 1 - nc[e]
            if tuple(nc) not in vis: vis.add(tuple(nc)); q_bfs.append((tuple(nc), wl + [v]))
h_plus = sp.eye(8)
for nd in h_word: h_plus = refl(C8, nd - 1) * h_plus
b_std, b_bip = Matrix(8,1,list(tick.day_vector(tuple(tick.STANDARD_ORDER)))), Matrix(8,1,list(tick.day_vector((2,3,5,7,0,1,4,6,8))))
g8, g8_word = next((h_plus*ORD['standard']['c8']**k, std_ord(8)*k + h_word) for k in range(30)
                   if (h_plus*ORD['standard']['c8']**k)*ORD['standard']['W']*(h_plus*ORD['standard']['c8']**k).inv()==ORD['bipartite']['W']
                   and (h_plus*ORD['standard']['c8']**k)*b_std==b_bip)
g8_map = {r: e8.act(np.array(g8.tolist(), dtype=np.int64), r) for r in R_LIST}
g8_tits = IDL
for nd in g8_word: g8_tits = tits(tuple(1 if j == nd - 1 else 0 for j in range(8)), EPS0) * g8_tits
assert is_auto(g8_tits, EPS0)
g8_eta = {r: g8_tits.img[r][0] for r in R_LIST}

OP_LIST = ['I', 'K8inv', 'Q18_skew', '13_J13']
def pair_val(ord_nm, op, a, b, cache={}):
    key = (ord_nm, op, a, b)
    if key not in cache:
        Rl, Il = ORD[ord_nm]['ops'][op]
        cache[key] = mp.mpc(sum(a[i]*Rl[i][j]*b[j] for i in range(8) if a[i] for j in range(8) if b[j]),
                            sum(a[i]*Il[i][j]*b[j] for i in range(8) if a[i] for j in range(8) if b[j]))
    return cache[key]

qset = lambda kind, ch, c, opp=False: [neg(r) if opp else r for r in R_LIST if TL[r].kind==kind and TL[r].charge==ch and ckey(r)==c]
QUc, UCc = [qset('Q', Fr(2,3), c) for c in COLS3], [qset('ubar(u)', Fr(2,3), c, True) for c in COLS3]
QDc, DCc = [qset('Q', Fr(-1,3), c) for c in COLS3], [qset('dbar', Fr(-1,3), c, True) for c in COLS3]
EC, LM = qset('e^c', Fr(1), C0), qset('Lbar', Fr(1), C0, True)
get_p = lambda pool, pls: [next(r for r in pool if places(r) == (pl if isinstance(pl, tuple) else (pl,))) for pl in pls]
W_TICK = next(iter({sub(get_p(QDc[c], PN)[i], get_p(QUc[c], PN)[i]) for c in range(3) for i in range(5)}))
H_UP_ALL = set(LB0.values())

def build_raw_p52(regime, op_nm, pairs=PAIRS):
    ord_nm, use_g8 = ('standard' if regime == 'standard' else 'bipartite'), (regime == 'bipartite_g8_tits')
    bsgn = lambda a, b, h: (g8_eta[a]*g8_eta[b]*g8_eta[h]*EPS0(g8_map[a], g8_map[b])*sgm(EPS0, g8_map[h])) if use_g8 else EPS0(a, b)*sgm(EPS0, h)
    wsgn = lambda u: (g8_eta[W_TICK]*g8_eta[u]*g8_eta[add(W_TICK, u)]*EPS0(g8_map[W_TICK], g8_map[u])) if use_g8 else EPS0(W_TICK, u)
    out = {}
    for P in pairs:
        Pc = [p for p in PN if p not in P]; Pc_pairs = [tuple(c) for c in itertools.combinations(Pc, 2)]; H_dn = {L0[P]} | {L0[pr] for pr in Pc_pairs}
        def mk(rows, cols, row_u=None, H_set=None):
            M = mp.zeros(len(rows), len(cols))
            for i, a0 in enumerate(rows):
                rs, a = (wsgn(row_u[i]) if row_u else 1), (g8_map[a0] if use_g8 else a0)
                for j, b0 in enumerate(cols):
                    b = g8_map[b0] if use_g8 else b0
                    if inner(a, b) == -1 and neg(add(a0, b0)) in H_set: M[i, j] += rs * bsgn(a0, b0, neg(add(a0, b0))) * pair_val(ord_nm, op_nm, a, b)
            return M
        qu5, uc5 = [get_p(QUc[c], Pc+list(P)) for c in range(3)], [get_p(UCc[c], Pc+list(P)) for c in range(3)]
        qd3, dc4 = [get_p(QDc[c], Pc) for c in range(3)], [get_p(DCc[c], Pc_pairs+[P]) for c in range(3)]
        out[P] = dict(up=[mk(qu5[c], uc5[c], None, H_UP_ALL) for c in range(3)], dn=[mk(qd3[c], dc4[c], qu5[c][:3], H_dn) for c in range(3)], lep=mk(get_p(EC, Pc), get_p(LM, Pc_pairs+[P]), None, H_dn))
    return out
RAW_STD = {op: build_raw_p52('standard', op) for op in OP_LIST}
mp2np = lambda M: np.array([[complex(float(mp.re(M[i,j])), float(mp.im(M[i,j]))) for j in range(M.cols)] for i in range(M.rows)], dtype=np.complex128)
RAW_NP = {op: {P: dict(up=[mp2np(m) for m in d['up']], dn=[mp2np(m) for m in d['dn']], lep=mp2np(d['lep']), up_ss=([mp2np(m)[:3,3:5]@np.linalg.inv(mp2np(m)[3:5,3:5])@mp2np(m)[3:5,:3] for m in d['up']] if all(abs(np.linalg.det(mp2np(m)[3:5,3:5]))>1e-10 for m in d['up']) else None)) for P, d in RAW_STD[op].items()} for op in OP_LIST}

PD_DIR = os.path.join(ROOT, 'sims/run1926/pdg')
def pdgval(f, desc):
    stk = [json.load(open(os.path.join(PD_DIR, f + '.json')))]
    while stk:
        o = stk.pop()
        if isinstance(o, dict) and o.get('description') == desc and o.get('pdg_values'): return o['pdg_values'][0]['value'] * ({'MeV': 1.0, 'GeV': 1000.0}[o['pdg_values'][0]['unit']])
        elif isinstance(o, dict): stk.extend(o.values())
        elif isinstance(o, list): stk.extend(o)
MEAS_PDG = {'u': pdgval('Q002','u-QUARK MASS'), 'c': pdgval('Q004','c-QUARK MASS'), 't': pdgval('Q007','t-Quark Mass (Direct Measurements)'), 'd': pdgval('Q001','d-QUARK MASS'), 's': pdgval('Q003','s-QUARK MASS'), 'b': pdgval('Q005','b-QUARK MASS'), 'e': pdgval('S003','e MASS'), 'mu': pdgval('S004','mu MASS'), 'tau': pdgval('S035','tau MASS')}
MZ_MEM, PDG_CKM, NAMES9 = {'u': 1.27, 'c': 619.0, 't': 171700.0, 'd': 2.90, 's': 55.0, 'b': 2890.0, 'e': 0.48657, 'mu': 102.718, 'tau': 1746.24}, dict(Vus=0.22517, Vcb=0.04189, Vub=0.003763, J=3.16e-5), ['u','c','t','d','s','b','e','mu','tau']
fac = lambda a, b: max(a/b, b/a) if (a > 0 and b > 0) else 1e9

def eval_np(op, P, mode, p):
    sh, ss, hm = mode; rn = RAW_NP[op][P]
    s10, s5b = np.array([math.exp(p[0]), math.exp(p[1]), 1.0]), np.array([math.exp(p[2]), math.exp(p[3]), math.exp(p[4])])
    sP, xi4 = (math.exp(p[5]) if sh=='wide' else 0.0), (math.exp(p[6 if sh=='wide' else 5]) if ss else 0.0)
    s10o, s105 = np.outer(s10, s10), np.outer(s10, s5b)
    GU = sum(((s10o*(rn['up'][c][:3,:3]-(xi4*rn['up_ss'][c] if ss else 0.0))) @ (s10o*(rn['up'][c][:3,:3]-(xi4*rn['up_ss'][c] if ss else 0.0))).conj().T for c in range(3)), np.zeros((3,3), dtype=np.complex128))
    vcol = np.array([s5b[2], s5b[1], s5b[0]]) if hm == 'L05b' else np.ones(3)
    mk_dl = lambda Mr: np.column_stack([s105*Mr[:,:3], (s10*sP*vcol)*Mr[:,3]]) if sh=='wide' else s105*Mr[:,:3]
    GD = sum((mk_dl(rn['dn'][c]) @ mk_dl(rn['dn'][c]).conj().T for c in range(3)), np.zeros((3,3), dtype=np.complex128))
    Le = mk_dl(rn['lep']); GL = Le @ Le.conj().T
    evU, UU = np.linalg.eigh(0.5*(GU+GU.conj().T)); evD, UD = np.linalg.eigh(0.5*(GD+GD.conj().T)); evL, _ = np.linalg.eigh(0.5*(GL+GL.conj().T))
    V = UU.conj().T @ UD
    return np.sqrt(np.maximum(0.0, evU)), np.sqrt(np.maximum(0.0, evD)), np.sqrt(np.maximum(0.0, evL)), float(abs(V[0,1])), float(abs(V[1,2])), float(abs(V[0,2])), float(np.imag(V[0,1]*V[1,2]*np.conj(V[0,2])*np.conj(V[1,1])))

def resid(p, op, P, mode, tgts9, use_ckm=True):
    mU, mD, mL, Vus, Vcb, Vub, J = eval_np(op, P, mode, p)
    lr = np.log(np.maximum([mU[0],mU[1],mU[2],mD[0],mD[1],mD[2],mL[0],mL[1],mL[2]], 1e-30) / tgts9); lr -= np.mean(lr)
    return np.concatenate([lr, np.log(np.maximum([Vus,Vcb,Vub,abs(J)], 1e-30) / np.array([PDG_CKM['Vus'],PDG_CKM['Vcb'],PDG_CKM['Vub'],PDG_CKM['J']]))]) if use_ckm else lr

MODES = [('strict', False, 'v1'), ('strict', True, 'v1'), ('wide', False, 'v1'), ('wide', True, 'v1'), ('wide', True, 'L05b')]
TARGETS = {'PDG': np.array([MEAS_PDG[k] for k in NAMES9]), 'MZ_MEM': np.array([MZ_MEM[k] for k in NAMES9])}
say(f"Run 2022: tick_frame_label Plain 5-2 10-vs-5bar ({len(OP_LIST)} ops x {len(PAIRS)} P x {len(MODES)} modes, {time.time()-T0:.1f}s setup)")

ALL_SOLS, OP_BEST = {}, {}
for tname, tgts9 in TARGETS.items():
    ALL_SOLS[tname] = {}
    for m_idx, mode in enumerate(MODES):
        sh, ss, hm = mode
        bnds = [(-12, 2), (-9, 2), (-14, 4), (-14, 4), (-14, 4)] + ([(-14, 4)] if sh=='wide' else []) + ([(-10, 8)] if ss else [])
        inits = [[-6.0,-3.0,-4.0,-2.0,-1.0]+([-2.0] if sh=='wide' else [])+([0.0] if ss else []),
                 [-3.0,-1.5,-6.0,-3.0,-1.0]+([-1.0] if sh=='wide' else [])+([-3.0] if ss else [])]
        lo, hi = [b[0] for b in bnds], [b[1] for b in bnds]; cands = []
        for op in OP_LIST:
            for P in PAIRS:
                if ss and RAW_NP[op][P]['up_ss'] is None: continue
                best = min(((math.exp(float(np.max(np.abs(s.fun)))), s.x) for s in (least_squares(resid, x0, args=(op, P, mode, tgts9), bounds=(lo, hi), max_nfev=80, ftol=1e-6, xtol=1e-6) for x0 in inits)), key=lambda t: t[0])
                cands.append((best[0], op, P, best[1]))
        if tname == 'PDG' and mode == ('wide', True, 'v1'):
            OP_BEST = {op: min((c for c in cands if c[1]==op), key=lambda t: t[0])[:3] for op in OP_LIST}
        cands.sort(key=lambda t: t[0]); rng = np.random.default_rng(2022 + m_idx); polished = []
        for _, op, P, x_init in cands[:3]:
            best = min(((math.exp(float(np.max(np.abs(s.fun)))), s.x) for s in (least_squares(resid, x_init if k==0 else [float(rng.uniform(a,b)) for a,b in bnds], args=(op,P,mode,tgts9), bounds=(lo,hi), max_nfev=300, ftol=1e-11, xtol=1e-11) for k in range(4))), key=lambda t: t[0])
            polished.append((best[0], op, P, best[1]))
        polished.sort(key=lambda t: t[0]); mkey = f"{sh}_{'Pss' if ss else 'noSS'}_{hm}"
        ALL_SOLS[tname][mkey] = (mode, polished[0]); me, op, P, xs = polished[0]
        mU, mD, mL, Vus, Vcb, Vub, J = eval_np(op, P, mode, xs)
        ms = [*mU, *mD, *mL]; sc = math.exp(sum(math.log(a/b) for a, b in zip(ms, tgts9))/9)
        ew9 = max(fac(p/sc, b) for p, b in zip(ms, tgts9)); eckm = max(fac(Vus, PDG_CKM['Vus']), fac(Vcb, PDG_CKM['Vcb']), fac(Vub, PDG_CKM['Vub']), fac(abs(J), PDG_CKM['J']))
        m8 = max(fac(mU[1]/mU[0], tgts9[1]/tgts9[0]), fac(mU[2]/mU[1], tgts9[2]/tgts9[1]), fac(mD[1]/mD[0], tgts9[4]/tgts9[3]), fac(mD[2]/mD[1], tgts9[5]/tgts9[4]),
                 fac(mL[1]/mL[0], tgts9[7]/tgts9[6]), fac(mL[2]/mL[1], tgts9[8]/tgts9[7]), fac(mD[2]/mU[2], tgts9[5]/tgts9[2]), fac(mL[2]/mD[2], tgts9[8]/tgts9[5]))
        say(f"  [{tname:6s} | {mkey:17s}] all13={me:6.3f}x all12={max(m8,eckm):6.3f}x (ew9={ew9:5.2f}x ckm={eckm:5.2f}x) | {op:8s} P={''.join(P)} | 10={(max(xs[0],xs[1],0)-min(xs[0],xs[1],0))/LN_LAM38:5.2f} 5b={(max(xs[2:5])-min(xs[2:5]))/LN_LAM38:5.2f} | V=({Vus:.4f},{Vcb:.4f},{Vub:.5f}) J={J:+.2e}")

say("  [PDG wide_Pss_v1 per-operator best]: " + ", ".join(f"{op}: {v[0]:.3f}x (P={''.join(v[2])})" for op, v in OP_BEST.items()))
# 9-masses-only check on top winner
_, w_op, w_P, w_xs = ALL_SOLS['PDG']['wide_Pss_v1'][1]
s9 = least_squares(resid, w_xs, args=(w_op, w_P, ('wide',True,'v1'), TARGETS['PDG'], False), bounds=([-12,-9,-14,-14,-14,-14,-10],[2,2,4,4,4,4,8]), max_nfev=400)
say(f"  [PDG wide_Pss_v1 {w_op} P={''.join(w_P)} 9-masses-only]: ew9={math.exp(float(np.max(np.abs(s9.fun)))):.4f}x")

def herm70(G):
    vals, vecs = mp.eigsy(mp.matrix([[mp.re(G[i,j]) for j in range(3)] for i in range(3)])) if all(abs(mp.im(G[i,j]))<mp.mpf('1e-60') for i in range(3) for j in range(3)) else mp.eighe(mp.matrix([[(G[i,j]+mp.conj(G[j,i]))/2 if i!=j else mp.re(G[i,i]) for j in range(3)] for i in range(3)]))
    idx = sorted(range(3), key=lambda k: mp.re(vals[k])); return [mp.sqrt(max(mp.mpf(0), mp.re(vals[k]))) for k in idx], mp.matrix([[vecs[r, k] for k in idx] for r in range(3)])
def verify_70_and_tits(op, P, mode, xs, tgts9):
    sh, ss, hm = mode; s10 = [mp.exp(mp.mpf(float(xs[0]))), mp.exp(mp.mpf(float(xs[1]))), mp.mpf(1)]; s5b = [mp.exp(mp.mpf(float(xs[i]))) for i in (2, 3, 4)]
    sP = mp.exp(mp.mpf(float(xs[5]))) if sh == 'wide' else mp.mpf(0); xi4 = mp.exp(mp.mpf(float(xs[6 if sh=='wide' else 5]))) if ss else mp.mpf(0); res_reg = {}
    for reg in ('standard', 'bipartite_g8_tits'):
        d = build_raw_p52(reg, op, [P])[P]; GU = mp.zeros(3, 3); GD = mp.zeros(3, 3)
        for c in range(3):
            M5 = d['up'][c]; M3 = mp.matrix([[s10[i]*s10[j]*M5[i,j] for j in range(3)] for i in range(3)])
            if ss: M3 -= xi4 * (mp.matrix([[s10[i]*M5[i,3], s10[i]*M5[i,4]] for i in range(3)]) * (mp.matrix([[M5[3,3], M5[3,4]], [M5[4,3], M5[4,4]]])**-1) * mp.matrix([[s10[j]*M5[3,j] for j in range(3)], [s10[j]*M5[4,j] for j in range(3)]]))
            GU += M3 * M3.H
            def mk70(Mr):
                M = mp.zeros(3, 4 if sh == 'wide' else 3)
                for i in range(3):
                    for j in range(3): M[i,j] = s10[i]*s5b[j]*Mr[i,j]
                    if sh == 'wide': M[i,3] = s10[i]*sP*(s5b[2-i] if hm=='L05b' else mp.mpf(1))*Mr[i,3]
                return M
            Md = mk70(d['dn'][c]); GD += Md * Md.H
        Ml = mk70(d['lep']); mU, UU = herm70(GU); mD, UD = herm70(GD); mL, _ = herm70(Ml * Ml.H)
        V = UU.H * UD; res_reg[reg] = ([*mU, *mD, *mL], [abs(V[0,1]), abs(V[1,2]), abs(V[0,2]), abs(mp.im(V[0,1]*V[1,2]*mp.conj(V[0,2])*mp.conj(V[1,1])))])
    tdiff = max(max(abs(a-b)/max(mp.mpf(1), a) for a,b in zip(res_reg['standard'][0], res_reg['bipartite_g8_tits'][0])), max(abs(a-b) for a,b in zip(res_reg['standard'][1], res_reg['bipartite_g8_tits'][1])))
    ms = [float(x) for x in res_reg['standard'][0]]; sc = math.exp(sum(math.log(p/b) for p, b in zip(ms, tgts9))/9)
    all13 = max([fac(p/sc, b) for p, b in zip(ms, tgts9)] + [fac(float(res_reg['standard'][1][k]), v) for k, v in enumerate([PDG_CKM['Vus'],PDG_CKM['Vcb'],PDG_CKM['Vub'],PDG_CKM['J']])])
    return float(tdiff), all13, [float(x) for x in res_reg['standard'][1]], [p/sc for p in ms]

say("\n70-dps mpmath + std == bip_g8_tits verification on top winners:")
TOP_VER = {}
for tname in ('PDG', 'MZ_MEM'):
    TOP_VER[tname] = []
    for mkey, (mode, (me, op, P, xs)) in sorted(ALL_SOLS[tname].items(), key=lambda kv: kv[1][1][0])[:3]:
        tdiff, a13_70, ckm70, ms70 = verify_70_and_tits(op, P, mode, xs, TARGETS[tname])
        assert tdiff < 1e-45, tdiff
        say(f"  {tname} {mkey} {op} P={''.join(P)}: 70dps all13={a13_70:.4f}x | std==bip_g8_tits diff={tdiff:.2e} | exps_38={[round(float(x)/LN_LAM38, 2) for x in xs]}")
        say(f"    masses/target: {[round(float(p/b), 3) for p, b in zip(ms70, TARGETS[tname])]} | CKM={[round(c, 6) for c in ckm70]}")
        TOP_VER[tname].append(dict(mode=mkey, op=op, P=''.join(P), all13_70=a13_70, tits_diff=tdiff, ckm70=ckm70, masses_scaled=ms70, exps_lam38=[float(x)/LN_LAM38 for x in xs]))
say(f"\nElapsed: {time.time() - T0:.2f}s")
with open(os.path.join(HERE, 'out.txt'), 'w') as f: f.write('\n'.join(LOG) + '\n')
with open(os.path.join(HERE, 'results.json'), 'w') as f: json.dump({'top_verified': TOP_VER, 'op_best_pdg_wide_pss': {k: {'all13': v[0], 'P': ''.join(v[2])} for k, v in OP_BEST.items()}, 'ew9_only_winner': math.exp(float(np.max(np.abs(s9.fun)))), 'summary': {tn: {mk: {'all13': s[1][0], 'op': s[1][1], 'P': ''.join(s[1][2])} for mk, s in d.items()} for tn, d in ALL_SOLS.items()}, 'elapsed_s': round(time.time()-T0, 2)}, f, indent=2)
