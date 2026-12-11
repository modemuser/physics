import sys; sys.dont_write_bytecode = True
import os, json, math, time, itertools, re
from fractions import Fraction as Fr
import numpy as np, sympy as sp, mpmath as mp

mp.mp.dps = 70; T0 = time.time()
HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(os.path.dirname(HERE))
if ROOT not in sys.path: sys.path.insert(0, ROOT)
from physics import e8, tick, labels, spacetime
from physics.e8 import ROOTS, CARTAN, act, neg, inner

add = lambda a, b: tuple(x + y for x, y in zip(a, b)); sub = lambda a, b: tuple(x - y for x, y in zip(a, b))
R_LIST = list(ROOTS); R_SET = set(R_LIST); C8 = sp.Matrix(CARTAN.tolist()); PAIRS_M1 = [(a, b) for a in ROOTS for b in ROOTS if inner(a, b) == -1]
TL = {r: labels.tick_frame_label(r) for r in ROOTS}; OL = {r: labels.old_label(r) for r in ROOTS}; PN = ['1', '2', '3', '4', 'X']; IDX = {n: i for i, n in enumerate(PN)}; PAIRS = [tuple(c) for c in itertools.combinations(PN, 2)]
places = lambda r: () if TL[r].generation is None else ((PN[TL[r].generation[1]],) if TL[r].generation[0]=='1' else (tuple(sorted((PN[i] for i in TL[r].generation[1]), key=IDX.get)) if TL[r].generation[0]=='2' else (PN[TL[r].generation[1]], PN[TL[r].generation[2]])))
ckey = lambda r: tuple(int(3*(x - sum(labels._y(r, labels.CS5)[:3])/3)) for x in labels._y(r, labels.CS5)[:3]); COLS3 = sorted({ckey(r) for r in ROOTS if TL[r].kind == 'Q'}); PLACE_MIR_12 = {'3': 12, '2': 13, '1': 18, 'X': 25, '4': 38}
FIRST = [(i, j) for i in range(8) for j in range(8) if i < j and CARTAN[i][j] == -1]; eps = lambda a, b: -1 if (sum(a[i]*b[i] for i in range(8)) + sum(a[i]*b[j] for i, j in FIRST)) % 2 else 1; sgm = lambda r: eps(r, neg(r))
class Lift:
    def __init__(self, img): self.img = img
    def __mul__(self, o): return Lift({r: (c * self.img[w][0], self.img[w][1]) for r, (c, w) in o.img.items()})
IDL = Lift({r: (1, r) for r in ROOTS}); tits = lambda beta: (lambda sb, nb: Lift({g: (1, g) if inner(g, beta)==0 else ((-sb, neg(g)) if abs(inner(g, beta))==2 else ((eps(beta, g), add(g, beta)) if inner(g, beta)==-1 else (-sb*eps(nb, g), add(g, nb)))) for g in ROOTS}))(sgm(beta), neg(beta))
std_ord = lambda N: [i for i in (4, 2, 3, 5, 1, 6, 7, 8) if i <= N] + list(range(9, N + 1))
def bip_ord(N):
    col = {4: 0, 2: 1, 3: 1, 5: 1, 1: 0}
    for i in range(6, N + 1): col[i] = 1 - col[i - 1]
    return [i for i in range(1, N + 1) if col[i] == 1] + [i for i in range(1, N + 1) if col[i] == 0]
def refl_np(C, i0): M = np.eye(C.shape[0], dtype=object); M[i0, :] -= C[i0, :]; return M
def cox_np(C, ord1):
    M = np.eye(C.shape[0], dtype=object)
    for i in ord1: M = refl_np(C, i - 1) @ M
    return M
G8_WORD = [4, 2, 3, 1, 5, 4, 2, 3, 1, 6, 5, 4, 7, 6, 8]; G8_NP = np.eye(8, dtype=np.int64); G8_LIFT = IDL
for ni in G8_WORD: G8_NP = refl_np(CARTAN, ni - 1).astype(np.int64) @ G8_NP; G8_LIFT = tits(tuple(1 if j == ni - 1 else 0 for j in range(8))) * G8_LIFT
G8_MAP = {r: act(G8_NP, r) for r in R_LIST}; G8_INV = {v: k for k, v in G8_MAP.items()}; G8_ETA = {r: G8_LIFT.img[r][0] for r in R_LIST}
assert all(G8_ETA[a]*G8_ETA[b]*eps(G8_MAP[a], G8_MAP[b])*sgm(G8_MAP[add(a, b)]) == G8_ETA[add(a, b)]*eps(a, b)*sgm(add(a, b)) for a, b in PAIRS_M1)

x_sym = sp.Symbol('x'); chi38 = sp.div(sp.Poly(x_sym**36*(x_sym**3-x_sym-1)+(x_sym**3+x_sym**2-1), x_sym), sp.Poly(x_sym-1, x_sym))[0]
SAL38_C = [mp.mpf(int(c)) for c in [sp.Poly(f, x_sym) for f, _ in sp.factor_list(chi38.as_expr())[1] if any(abs(abs(complex(r))-1)>1e-8 for r in sp.Poly(f, x_sym).nroots(n=20))][0].all_coeffs()]

def build_order_data(ord_name):
    C8_np = CARTAN.astype(np.int64); c8_obj = cox_np(C8_np.astype(object), std_ord(8) if ord_name == 'std' else bip_ord(8))
    c8_inv = np.array(sp.Matrix(c8_obj.tolist()).inv().tolist(), dtype=object); J8 = c8_obj + c8_inv; I8 = np.eye(8, dtype=object)
    K8 = 5*I8 + 4*J8 + 2*(J8 @ J8); K8_inv_sp = sp.Matrix((-K8@K8@K8 + 34*(K8@K8) - 336*K8 + 1294*I8).tolist()) / sp.Integer(1711)
    Q_K8inv, Q_K8inv2 = C8 * K8_inv_sp, C8 * (K8_inv_sp * K8_inv_sp); c8_f = c8_obj.astype(float); ev, V = np.linalg.eig(c8_f)
    J_np = (V @ np.diag(1j * np.sign(np.angle(ev))) @ np.linalg.inv(V)).real
    c8_mp, c8i_mp = mp.matrix(c8_obj.tolist()), mp.matrix(c8_inv.tolist()); J8_mp = c8_mp + c8i_mp; J_mp = mp.zeros(8, 8)
    for m in (1, 7, 11, 13):
        tm, sm, Pim = 2*mp.cos(2*mp.pi*m/30), 2*mp.sin(2*mp.pi*m/30), mp.eye(8)
        for m2 in (1, 7, 11, 13):
            if m2 != m: Pim = Pim * (J8_mp - 2*mp.cos(2*mp.pi*m2/30)*mp.eye(8)) / (tm - 2*mp.cos(2*mp.pi*m2/30))
        J_mp += (c8_mp - c8i_mp) * Pim / sm
    to_mp = lambda M: mp.matrix([[mp.mpf(int(sp.numer(M[i, j]))) / mp.mpf(int(sp.denom(M[i, j]))) for j in range(8)] for i in range(8)])
    Q_K8inv_mp, Q_K8inv2_mp = to_mp(Q_K8inv), to_mp(Q_K8inv2); Q_J_mp, Q_K8invJ_mp = mp.matrix(C8.tolist()) * J_mp, Q_K8inv_mp * J_mp
    Q_J_np, Q_K8invJ_np = C8_np.astype(float) @ J_np, np.array([[float(Q_K8invJ_mp[i, j]) for j in range(8)] for i in range(8)])
    C38_np = np.array(spacetime.cartan(38), dtype=object); T38 = cox_np(C38_np, std_ord(38) if ord_name == 'std' else bip_ord(38))
    T38_inv = np.array(sp.Matrix(T38.tolist()).inv().tolist(), dtype=object)
    lam_mp = mp.findroot(lambda z: mp.polyval(SAL38_C, z), float(max(np.linalg.eigvals(T38.astype(float)).real)), tol=mp.mpf('1e-65'))
    C38_mp, T38_mp = mp.matrix(C38_np.tolist()), mp.matrix(T38.tolist())
    def solve_ev(lv):
        M = T38_mp - lv*mp.eye(38); idx = [i for i in range(38) if i != 8]; sol = mp.lu_solve(mp.matrix([[M[r, c] for c in idx] for r in idx]), mp.matrix([M[r, 8] for r in idx]))
        v = mp.zeros(38, 1); v[8, 0] = mp.mpf(-1)
        for k, c in enumerate(idx): v[c, 0] = sol[k, 0]
        return v
    vp = solve_ev(lam_mp); vm = solve_ev(1 / lam_mp); vm = vm / (vp.T * C38_mp * vm)[0, 0]
    kp_b, km_b = [((C38_mp * vm)[i, 0]) for i in range(8)], [((C38_mp * vp)[i, 0]) for i in range(8)]
    kp_mp = {r: sum(r[i]*kp_b[i] for i in range(8)) for r in R_LIST}; km_mp = {r: sum(r[i]*km_b[i] for i in range(8)) for r in R_LIST}
    G_8n = C38_np[:8, :]; Q_Tm = {0: C8_np.tolist()}; Tp = Tn = np.eye(38, dtype=object)
    for m in range(1, 27): Tp = Tp @ T38; Tn = Tn @ T38_inv; Q_Tm[m], Q_Tm[-m] = (G_8n @ Tp[:, :8]).tolist(), (G_8n @ Tn[:, :8]).tolist()
    assert abs(sum(R_LIST[0][i]*Q_Tm[25][i][j]*R_LIST[1][j] for i in range(8) for j in range(8)) - float((lam_mp**25)*km_mp[R_LIST[0]]*kp_mp[R_LIST[1]] + (lam_mp**-25)*kp_mp[R_LIST[0]]*km_mp[R_LIST[1]])) < 5.0
    w_ord = tuple(tick.STANDARD_ORDER) if ord_name == 'std' else (2, 3, 5, 7, 0, 1, 4, 6, 8); e9_eq = {r: tick.counts(r, w_ord) for r in R_LIST}
    q1, q2 = np.array([[float(Q_K8inv[i, j]) for j in range(8)] for i in range(8)]), np.array([[float(Q_K8inv2[i, j]) for j in range(8)] for i in range(8)])
    e38_orb = {r: 1.0 - 2.0*(float(np.array(r)@q2@np.array(r))/float(np.array(r)@q1@np.array(r))) for r in R_LIST}
    e38_pkt = {r: float(np.array(r)@q1@np.array(r)) - 1.0 for r in R_LIST}
    e38_orb_mp = {r: 1 - 2*((mp.matrix(r).T*Q_K8inv2_mp*mp.matrix(r))[0,0]/(mp.matrix(r).T*Q_K8inv_mp*mp.matrix(r))[0,0]) for r in R_LIST}
    return dict(c8=c8_f, lam_mp=lam_mp, lam_f=float(lam_mp), kp_mp=kp_mp, km_mp=km_mp, kp_f={r: float(kp_mp[r]) for r in R_LIST}, km_f={r: float(km_mp[r]) for r in R_LIST},
                Q_Tm=Q_Tm, Q_J_np=Q_J_np, Q_K8invJ_np=Q_K8invJ_np, Q_J_mp=Q_J_mp, Q_K8invJ_mp=Q_K8invJ_mp, e9=e9_eq, e38_orb=e38_orb, e38_pkt=e38_pkt, e38_orb_mp=e38_orb_mp)

ORD = {'std': build_order_data('std'), 'bip': build_order_data('bip')}
assert np.allclose(G8_NP @ ORD['std']['c8'] @ np.linalg.inv(G8_NP), ORD['bip']['c8'])

def build_plain52_and_older(mode):
    tf, orig = ((lambda r: r) if mode=='std' else (lambda r: G8_MAP[r])), ((lambda r: r) if mode=='std' else (lambda r: G8_INV[r]))
    bc = (lambda a,b,h: G8_ETA[orig(a)]*G8_ETA[orig(b)]*G8_ETA[orig(h)]*eps(a,b)*sgm(h)) if mode=='bip_g8_tits' else (lambda a,b,h: eps(a,b)*sgm(h))
    gs = lambda k, ch, c=None, op=False: sorted([neg(r) if op else r for r in R_LIST if TL[r].kind==k and TL[r].charge==ch and (c is None or ckey(r)==c)], key=lambda r: [IDX[p] for p in places(r)])
    QU, UC = [[tf(r) for r in gs('Q', Fr(2,3), c)] for c in COLS3], [[tf(r) for r in gs('ubar(u)', Fr(2,3), c, True)] for c in COLS3]
    QD, DC = [[tf(r) for r in gs('Q', Fr(-1,3), c)] for c in COLS3], [[tf(r) for r in gs('dbar', Fr(-1,3), c, True)] for c in COLS3]
    EC, LM = [tf(r) for r in gs('e^c', Fr(1))], [tf(r) for r in gs('L', Fr(-1))]
    L0 = {places(r): tf(r) for r in R_LIST if TL[r].kind=='L' and TL[r].charge==0}; LB0 = {p: neg(r) for p, r in L0.items()}; wr = sub(QD[0][0], QU[0][0])
    out = {}
    for P in PAIRS:
        Pc = [p for p in PN if p not in P]; Pc_pairs = [tuple(c) for c in itertools.combinations(Pc, 2)]
        gp = lambda pool, tgs: [[r for r in pool if tuple(places(orig(r)))==(t if isinstance(t, tuple) else (t,))][0] for t in tgs]
        qu, uc, qd, dc = [gp(QU[c], Pc) for c in range(3)], [gp(UC[c], Pc) for c in range(3)], [gp(QD[c], Pc) for c in range(3)], [gp(DC[c], Pc_pairs+[P]) for c in range(3)]
        ec, lm, ew = gp(EC, Pc), gp(LM, Pc_pairs+[P]), [[eps(orig(wr), orig(qu[c][i])) for i in range(3)] for c in range(3)]
        smap = {LB0[pr]: idx for idx, pr in enumerate(Pc_pairs)} | {L0[pr]: idx for idx, pr in enumerate(Pc_pairs)} | {L0[P]: 3}
        mk = lambda rows, cols, is_l, alw, rs=None: [(i, j, smap[neg(add(a, b))], (1 if rs is None else rs[i])*bc(a, b, neg(add(a, b))), a, b, b if is_l else a, a if is_l else b, neg(add(a, b))) for i, a in enumerate(rows) for j, b in enumerate(cols) if inner(a, b)==-1 and neg(add(a, b)) in alw]
        Hu, Hds = {LB0[pr] for pr in Pc_pairs}, {L0[P]}; Hdw = Hds | {L0[pr] for pr in Pc_pairs}
        out[P] = dict(up=[mk(qu[c], uc[c], False, Hu) for c in range(3)], dn_s=[mk(qd[c], dc[c][:3], False, Hds, ew[c]) for c in range(3)], dn_w=[mk(qd[c], dc[c], False, Hdw, ew[c]) for c in range(3)], lep_s=mk(ec, lm[:3], True, Hds), lep_w=mk(ec, lm, True, Hdw))
    cw = lambda l: l.colour if isinstance(l.colour, tuple) else (0, 0); u_cols = sorted({cw(OL[r]) for r in R_LIST if OL[r].kind=='u' and OL[r].generation==1})
    uo = [[tf(r) for r in sorted([x for x in R_LIST if OL[x].kind=='u' and OL[x].generation in (1,2,3) and cw(OL[x])==c], key=lambda x: OL[x].generation)] for c in u_cols]
    uc_o = [[tf(next(b for b in R_LIST if OL[b].kind=='u^c' and OL[b].generation==g and any(neg(add(a,b)) in R_SET for a in [orig(x) for x in uo[c]]))) for g in (1,2,3)] for c in range(3)]
    return out, dict(up=[[(i, j, 0, bc(a,b,neg(add(a,b))), a, b, a, b, neg(add(a,b))) for i,a in enumerate(uo[c]) for j,b in enumerate(uc_o[c]) if inner(a,b)==-1] for c in range(3)])
PLAIN, OLDER = {}, {}
for m in ('std', 'bip_g8_tits', 'bip_g8_roots_only'): PLAIN[m], OLDER[m] = build_plain52_and_older(m)

def m_val(rname, L_r, R_r, orig, is_older=False):
    if is_older: mir = {1:18, 2:25, 3:38, 4:38}; return mir[OL[orig(L_r)].generation] - mir[OL[orig(R_r)].generation]
    fn = min if rname == 'mir_diff_min' else max
    return fn(PLACE_MIR_12[p] for p in places(orig(L_r))) - fn(PLACE_MIR_12[p] for p in places(orig(R_r)))
def hl_eval(u, fn, use_mp=False):
    m = mp if use_mp else math; s2 = max(mp.mpf('1e-65') if use_mp else 1e-30, 1 - u*u)
    return {'tanh': u, 'sech': m.sqrt(s2), 'sech2': s2, 'sinh': u/m.sqrt(s2), 'cosh2': 1/s2, 'N': (1-u)/(1+u), 'psi2': (1+u)**2}[fn]
def eval_weight(wname, a, b, L_r, R_r, h, ord_name='std', orig=lambda r: r, use_mp=False, is_older=False):
    od = ORD[ord_name]; lam = od['lam_mp'] if use_mp else od['lam_f']; kp, km = od['kp_mp' if use_mp else 'kp_f'], od['km_mp' if use_mp else 'km_f']
    parts = wname.split('|'); m = m_val('mir_diff_max' if 'max' in parts[0] else 'mir_diff_min', L_r, R_r, orig, is_older); t1, t2 = (lam**m)*km[a]*kp[b], (lam**-m)*kp[a]*km[b]
    re = (mp.mpf if use_mp else float)(sum(a[i]*od['Q_Tm'][m][i][j]*b[j] for i in range(8) if a[i] for j in range(8) if b[j])) if parts[0].startswith('T38') else ((mp.mpf if use_mp else float)(m) if parts[0].startswith('m_') else (t1+t2 if parts[0].startswith('Bm') else (km[a]*kp[b]+kp[a]*km[b] if parts[0]=='Pi_boost' else (mp.mpf(1) if use_mp else 1.0))))
    if len(parts) > 1 and parts[1] != 'none':
        msrc, mfn = parts[1].split(':')
        if msrc == 'dy': u = (t1 - t2)/(t1 + t2) if abs(t1 + t2) > (mp.mpf('1e-65') if use_mp else 1e-30) else 0; u = max(-1+1e-12, min(1-1e-12, u)) if not use_mp else u
        elif msrc == 'mlam': u = (mp.tanh if use_mp else math.tanh)(m * (mp.log if use_mp else math.log)(lam))
        elif msrc == 'orbLR': uL, uR = od['e38_orb_mp' if use_mp else 'e38_orb'][L_r], od['e38_orb_mp' if use_mp else 'e38_orb'][R_r]; u = (uL - uR)/(1 - uL*uR)
        elif msrc == 'orbH': u = od['e38_orb_mp' if use_mp else 'e38_orb'][h]
        elif msrc == 'pktLR': uL, uR = od['e38_pkt'][L_r], od['e38_pkt'][R_r]; u = (uL - uR)/(1 - uL*uR)
        elif msrc == 'e9LR': EL, QL = od['e9'][orig(L_r)]; ER, QR = od['e9'][orig(R_r)]; uL, uR = (QL-EL)/30.0, (QR-ER)/30.0; u = (uL-uR)/(1-uL*uR)
        re = re * hl_eval(u, mfn, use_mp)
    ph = parts[2] if len(parts) > 2 else 'real'
    im = 0 if ph == 'real' else ((t1 - t2) if ph == 'iOm_m' else (kp[a]*km[b] - km[a]*kp[b] if ph == 'iOm_0' else sum(a[i]*od['Q_J_mp' if use_mp else 'Q_J_np'][i, j]*b[j] for i in range(8) if a[i] for j in range(8) if b[j]) if ph == 'iJ' else sum(a[i]*od['Q_K8invJ_mp' if use_mp else 'Q_K8invJ_np'][i, j]*b[j] for i in range(8) if a[i] for j in range(8) if b[j])))
    return mp.mpc(re, im) if use_mp else complex(re, im)

def build_blocks(P, wname, mode='std'):
    pd, orig, oname = PLAIN[mode][P], ((lambda r: r) if mode == 'std' else (lambda r: G8_INV[r])), ('std' if mode == 'std' else 'bip')
    def dec(ents, nr, nc):
        B = np.zeros((4, nr, nc), dtype=np.complex128)
        for i, j, sl, bc, a, b, L_r, R_r, h in ents: B[sl, i, j] += bc * eval_weight(wname, a, b, L_r, R_r, h, oname, orig, False)
        return B
    return dict(up=np.stack([dec(pd['up'][c], 3, 3) for c in range(3)]), dn_s=np.stack([dec(pd['dn_s'][c], 3, 3) for c in range(3)]), dn_w=np.stack([dec(pd['dn_w'][c], 3, 4) for c in range(3)]), lep_s=dec(pd['lep_s'], 3, 3), lep_w=dec(pd['lep_w'], 3, 4))

OMEGA_C = np.exp(2j * np.pi / 3.0)
def eval_batch(blk, v4_arr, cmode='trace', wide=False):
    U, D, L = np.einsum('ks,csij->kcij', v4_arr, blk['up']), np.einsum('ks,csij->kcij', v4_arr, blk['dn_w' if wide else 'dn_s']), np.einsum('ks,sij->kij', v4_arr, blk['lep_w' if wide else 'lep_s'])
    if cmode == 'c0': GU, GD = np.einsum('kij,klj->kil', U[:,0], U[:,0].conj()), np.einsum('kij,klj->kil', D[:,0], D[:,0].conj())
    elif cmode == 'trace': GU, GD = np.einsum('kcij,kclj->kil', U, U.conj()), np.einsum('kcij,kclj->kil', D, D.conj())
    else: Uo, Do = U[:,0]+OMEGA_C*U[:,1]+(OMEGA_C**2)*U[:,2], D[:,0]+OMEGA_C*D[:,1]+(OMEGA_C**2)*D[:,2]; GU, GD = np.einsum('kij,klj->kil', Uo, Uo.conj()), np.einsum('kij,klj->kil', Do, Do.conj())
    GL = np.einsum('kij,klj->kil', L, L.conj()); eu, vu = np.linalg.eigh(GU); ed, vd = np.linalg.eigh(GD); el, _ = np.linalg.eigh(GL)
    V = np.einsum('kji,kjl->kil', vu.conj(), vd); return np.sqrt(np.maximum(0.0, eu.real)), np.sqrt(np.maximum(0.0, ed.real)), np.sqrt(np.maximum(0.0, el.real)), np.abs(V), np.imag(V[:,0,1]*V[:,1,2]*np.conj(V[:,0,2])*np.conj(V[:,1,1]))

def pdgval(f, desc):
    dd = json.load(open(os.path.join(ROOT, f'sims/run1926/pdg/{f}.json')))
    def w(o):
        if isinstance(o, dict):
            if o.get('description') == desc and o.get('pdg_values'): yield o
            for v in o.values(): yield from w(v)
        elif isinstance(o, list):
            for v in o: yield from w(v)
    v = next(w(dd))['pdg_values'][0]; return v['value'] * {'MeV': 1.0, 'GeV': 1000.0}[v['unit']]
M_PDG = {'u': pdgval('Q002','u-QUARK MASS'), 'c': pdgval('Q004','c-QUARK MASS'), 't': pdgval('Q007','t-Quark Mass (Direct Measurements)'), 'd': pdgval('Q001','d-QUARK MASS'), 's': pdgval('Q003','s-QUARK MASS'), 'b': pdgval('Q005','b-QUARK MASS'), 'e': pdgval('S003','e MASS'), 'mu': pdgval('S004','mu MASS'), 'tau': pdgval('S035','tau MASS')}
MZ_MEM = {'u':1.27,'c':619.0,'t':171700.0,'d':2.90,'s':55.0,'b':2890.0,'e':0.48657,'mu':102.718,'tau':1746.24}
VM = {k: float(v) for k, v in re.findall(r'\|V_(\w\w)\| ([0-9.]+)', open(os.path.join(ROOT, 'notes/literature/pdg-ckm-2026.md')).read())}
VMEAS = np.array([[VM[a+b] for b in 'dsb'] for a in 'uct']); fac = lambda a, b: max(a/b, b/a) if (a > 0 and b > 0) else 1e9
def score_spec(su, sd, sl, absV, MREF):
    tu, td, tl = (MREF['c']/MREF['u'], MREF['t']/MREF['c']), (MREF['s']/MREF['d'], MREF['b']/MREF['s']), (MREF['mu']/MREF['e'], MREF['tau']/MREF['mu'])
    r = lambda s: (s[1]/s[0], s[2]/s[1]) if s[0] > 1e-13*max(1e-13, s[2]) else (0.0, 0.0); ru, rd, rl = r(su), r(sd), r(sl)
    eu, ed, el = (max(fac(ru[0],tu[0]), fac(ru[1],tu[1])) if ru[0] else 1e9), (max(fac(rd[0],td[0]), fac(rd[1],td[1])) if rd[0] else 1e9), (max(fac(rl[0],tl[0]), fac(rl[1],tl[1])) if rl[0] else 1e9)
    preds = np.concatenate([su, sd, sl]); meass = np.array([MREF[k] for k in ('u','c','t','d','s','b','e','mu','tau')])
    ma = float(np.max(np.maximum(preds/(np.exp(np.mean(np.log(preds/meass)))*meass), (np.exp(np.mean(np.log(preds/meass)))*meass)/preds))) if np.min(preds)>0 else 1e9
    return eu, ed, el, max(eu, ed, el), ma, float(np.max(np.abs(absV - VMEAS))), ru, rd, rl

OP_CATALOG = ['T38_min|none|real','T38_max|none|real','m_min|none|real','Bm_min|none|real','Bm_max|none|real','Pi_boost|none|real','Bm_min|none|iOm_m','Bm_min|none|iOm_0','Bm_min|none|iJ','Bm_min|none|iK8invJ','Bm_max|none|iOm_m','Bm_max|none|iOm_0','Bm_max|none|iJ','Bm_max|none|iK8invJ','Pi_boost|none|iOm_0','T38_min|e9LR:tanh|real','T38_min|dy:tanh|real','T38_min|dy:sech|real','T38_min|dy:sech2|real','T38_min|mlam:sech|real','T38_min|orbLR:N|real','T38_min|orbLR:tanh|real','T38_min|orbLR:sech2|real','T38_min|orbH:N|real','one|dy:tanh|real','one|dy:sech|real','one|dy:sech2|real','one|dy:sinh|real','one|mlam:sech|real','one|orbLR:tanh|real','one|orbLR:sech2|real','one|orbLR:sinh|real','one|orbH:cosh2|real','Bm_min|dy:tanh|real','Bm_min|dy:sech|real','Bm_min|dy:sech2|real','Bm_min|dy:psi2|real','Bm_min|orbLR:N|real','Bm_min|orbLR:psi2|real','Bm_min|orbLR:sech2|real','Bm_min|orbLR:sinh|real','Bm_min|orbLR:cosh2|real','Bm_min|orbH:N|real','Bm_min|orbH:psi2|real','Bm_min|orbH:cosh2|real','Bm_min|pktLR:N|real','Bm_min|pktLR:sech2|real','Bm_max|orbLR:N|real','Bm_max|orbLR:sech2|real','Bm_max|orbLR:sinh|real','Bm_min|orbLR:sech2|iOm_0','Bm_min|orbLR:sech2|iK8invJ','Bm_min|orbH:N|iOm_m','one|dy:sech2|iK8invJ','one|dy:tanh|iK8invJ']
print(f"RUN 2023 (built E8/E9/E38 + Tits in {time.time()-T0:.2f}s) | Ops={len(OP_CATALOG)}")
v_unit = np.ones((1, 4), dtype=np.complex128); UNIT_RECS = []; BY_WP = {}; P2X_SHOW = {}
for wn in OP_CATALOG:
    r3_c0 = r3_tr = r3_om = jnz_tr = jnz_om = lep_dn = 0; bew = bd = 1e9
    for P in PAIRS:
        blk = build_blocks(P, wn, 'std'); ps = ''.join(P); sec_best = {'u':1e9, 'd':1e9, 'l':1e9}
        for cm in ('c0', 'trace', 'omega'):
            for wide in (False, True):
                su, sd, sl, abV, Jv = eval_batch(blk, v_unit, cm, wide); rk = lambda s: int(np.sum(s[0] > 1e-12*max(1e-12, s[0,2])))
                if not wide:
                    r3_c0 += (cm=='c0' and rk(su)==3); r3_tr += (cm=='trace' and rk(su)==3); r3_om += (cm=='omega' and rk(su)==3)
                    jnz_tr += (cm=='trace' and abs(Jv[0])>1e-14); jnz_om += (cm=='omega' and abs(Jv[0])>1e-14)
                    lep_dn += (cm=='trace' and rk(sd)==3 and rk(sl)==3 and np.allclose(sd[0]/sd[0,0], sl[0]/sl[0,0]))
                if rk(su)==3 and rk(sd)==3 and rk(sl)==3:
                    eu, ed, el, ew, ma, dv, ru, rd, rl = score_spec(su[0], sd[0], sl[0], abV[0], M_PDG); _, _, _, ew_mz, _, _, _, _, _ = score_spec(su[0], sd[0], sl[0], abV[0], MZ_MEM)
                    sec_best['u'], sec_best['d'], sec_best['l'] = min(sec_best['u'], eu), min(sec_best['d'], ed), min(sec_best['l'], el)
                    UNIT_RECS.append(dict(wn=wn, P=ps, cm=cm, wide=wide, eu=eu, ed=ed, el=el, ew=ew, ew_mz=ew_mz, ma=ma, dv=dv, J=float(Jv[0]), V=(float(abV[0,0,1]), float(abV[0,1,2]), float(abV[0,0,2])), ru=ru, rd=rd, rl=rl))
                    bew, bd = min(bew, ew), min(bd, dv)
                    if ps=='2X' and cm=='c0' and not wide: P2X_SHOW[wn] = (round(dv,4), round(ru[0],2), round(rd[0],2), round(Jv[0],8))
        BY_WP[(wn, ps)] = max(sec_best.values())
    if wn in ('T38_min|none|real','Bm_min|none|real','Bm_min|none|iOm_m','Bm_min|none|iK8invJ','T38_min|dy:sech2|real','one|dy:sech2|real','Bm_min|orbLR:sech2|real','Bm_min|orbLR:N|real','Bm_min|orbLR:sech2|iK8invJ','Bm_min|orbH:N|iOm_m'):
        print(f"  {wn:26s} | r3=({r3_c0},{r3_tr},{r3_om}) lep=dn={lep_dn} J!=0=({jnz_tr},{jnz_om}) | best_ew={bew:.3f} best_dV={bd:.4f}")

SCAN_OPS = ['Bm_min|none|real','Bm_max|none|real','Bm_min|none|iOm_m','Bm_min|none|iOm_0','Bm_max|none|iOm_0','Bm_min|none|iJ','Bm_min|none|iK8invJ','Bm_min|orbLR:sech2|real','Bm_min|orbLR:N|real','Bm_min|orbLR:sinh|real','Bm_min|orbLR:cosh2|real','Bm_min|orbH:N|real','Bm_min|dy:sech2|real','Bm_min|orbLR:sech2|iK8invJ','Bm_min|orbH:N|iOm_m','one|dy:sech2|iK8invJ']
rg, tg = np.logspace(-3, 3, 121), np.linspace(0, 2*np.pi, 73)[:-1]; SOL_1D = []
for P in (('2','3'), ('2','X')):
    for wn in SCAN_OPS:
        blk = build_blocks(P, wn, 'std')
        for cm in ('c0', 'trace', 'omega'):
            for wide in (False, True):
                pats = [('s0', np.column_stack([rg, np.ones(121), np.ones(121), np.ones(121)])), ('s1', np.column_stack([np.ones(121), rg, np.ones(121), np.ones(121)])), ('s2', np.column_stack([np.ones(121), np.ones(121), rg, np.ones(121)])), ('ph0', np.column_stack([np.exp(1j*tg), np.ones(72), np.ones(72), np.ones(72)])), ('ph1', np.column_stack([np.ones(72), np.exp(1j*tg), np.ones(72), np.ones(72)]))] + ([('sP', np.column_stack([np.ones(121), np.ones(121), np.ones(121), rg])), ('phP', np.column_stack([np.ones(72), np.ones(72), np.ones(72), np.exp(1j*tg)]))] if wide else [])
                for pname, vmat in pats:
                    su, sd, sl, abV, Jv = eval_batch(blk, vmat.astype(np.complex128), cm, wide)
                    for idx in np.where((su[:,0]>1e-12*su[:,2]) & (sd[:,0]>1e-12*sd[:,2]) & (sl[:,0]>1e-12*sl[:,2]))[0]:
                        eu, ed, el, ew, ma, dv, ru, rd, rl = score_spec(su[idx], sd[idx], sl[idx], abV[idx], M_PDG); _, _, _, ew_mz, _, _, _, _, _ = score_spec(su[idx], sd[idx], sl[idx], abV[idx], MZ_MEM)
                        if ew <= 10.0 or dv <= 0.03:
                            SOL_1D.append(dict(P=''.join(P), wn=wn, cm=cm, wide=wide, pat=pname, v4=vmat[idx].tolist(), eu=eu, ed=ed, el=el, ew=ew, ew_mz=ew_mz, ma=ma, dv=dv, J=float(Jv[idx]), V=(float(abV[idx,0,1]), float(abV[idx,1,2]), float(abV[idx,0,2])), ru=ru, rd=rd, rl=rl))

UNIT_RECS.sort(key=lambda d: (d['ew'], d['dv'])); by_dv = sorted([d for d in UNIT_RECS if abs(d['J']) > 1e-12], key=lambda d: d['dv']); by_dv_all = sorted(UNIT_RECS, key=lambda d: d['dv'])
SOL_1D.sort(key=lambda d: (d['ew'], d['dv'])); sol_ckm = sorted([d for d in SOL_1D if abs(d['J']) > 1e-7 and d['dv'] < 0.05], key=lambda d: (d['ew'], d['dv'])); sol_ph = sorted([d for d in SOL_1D if d['pat'].startswith('ph') and abs(d['J']) > 1e-7], key=lambda d: d['dv'])
by_wp_top = sorted([(v, k[0], k[1]) for k, v in BY_WP.items()])
print("\n[Per-Sector Mixed (CRY-1779 metric) Top 4]:", [(round(x[0],3), x[1], x[2]) for x in by_wp_top[:4]])
print("[P=2X c0 BEFORE vs AFTER (max|dV|, u/c, d/s, J)]:", {k: P2X_SHOW.get(k) for k in ('Bm_min|none|real','Bm_min|orbLR:sech2|real','Bm_min|orbLR:N|real','Bm_min|dy:sech2|real','Bm_min|none|iOm_m')})
for d in UNIT_RECS[:3]: print(f"[Unit Top] ew={d['ew']:.3f}(MZ={d['ew_mz']:.2f}) abs={d['ma']:.2f} dV={d['dv']:.4f} J={d['J']:+.2e} | {d['wn']} P={d['P']} {d['cm']} w={d['wide']} U=({d['ru'][0]:.1f},{d['ru'][1]:.1f}) D=({d['rd'][0]:.1f},{d['rd'][1]:.1f}) L=({d['rl'][0]:.1f},{d['rl'][1]:.1f})")
for d in (by_dv_all[:2] + by_dv[:3]): print(f"[Unit CKM] dV={d['dv']:.4f} V=({d['V'][0]:.4f},{d['V'][1]:.4f},{d['V'][2]:.5f}) J={d['J']:+.3e} ew={d['ew']:.2f} | {d['wn']} P={d['P']} {d['cm']} w={d['wide']}")
for d in (SOL_1D[:2] + sol_ph[:2] + sol_ckm[:2]): print(f"[1D Scan] ew={d['ew']:.3f}(MZ={d['ew_mz']:.2f}) abs={d['ma']:.2f} dV={d['dv']:.4f} V=({d['V'][0]:.4f},{d['V'][1]:.4f},{d['V'][2]:.5f}) J={d['J']:+.2e} v4={[round(abs(x),3) if abs(x.imag)<1e-9 else f'{x:.2f}' for x in d['v4']]} | P={d['P']} {d['wn']} {d['cm']} w={d['wide']} {d['pat']}")
print(f"[Unit <=1.3x hits] U={sum(d['eu']<=1.3 for d in UNIT_RECS)} D={sum(d['ed']<=1.3 for d in UNIT_RECS)} L={sum(d['el']<=1.3 for d in UNIT_RECS)} | 1D U={sum(d['eu']<=1.3 for d in SOL_1D)} D={sum(d['ed']<=1.3 for d in SOL_1D)} L={sum(d['el']<=1.3 for d in SOL_1D)}")

WINNERS = [UNIT_RECS[0], by_dv[0], SOL_1D[0]]
def mp70_eval(w_rec, mode):
    P, pd, oname = tuple(w_rec['P']), PLAIN[mode][tuple(w_rec['P'])], ('std' if mode == 'std' else 'bip')
    orig = (lambda r: r) if mode == 'std' else (lambda r: G8_INV[r]); v4 = [mp.mpc(complex(x).real, complex(x).imag) for x in w_rec.get('v4', [1,1,1,1])]
    mk_m = lambda ents, nr, nc: mp.matrix([[sum((bc*v4[sl]*eval_weight(w_rec['wn'],a,b,L_r,R_r,h,oname,orig,True) for i,j,sl,bc,a,b,L_r,R_r,h in ents if i==r0 and j==c0), mp.mpc(0)) for c0 in range(nc)] for r0 in range(nr)])
    Um = [mk_m(pd['up'][c], 3, 3) for c in range(3)]; Dm = [mk_m(pd['dn_w' if w_rec['wide'] else 'dn_s'][c], 3, 4 if w_rec['wide'] else 3) for c in range(3)]
    if w_rec['cm'] == 'c0': GU, GD = Um[0]*Um[0].H, Dm[0]*Dm[0].H
    elif w_rec['cm'] == 'trace': GU, GD = sum((M*M.H for M in Um), mp.zeros(3,3)), sum((M*M.H for M in Dm), mp.zeros(3,3))
    else: w = mp.exp(2j*mp.pi/3); Uo, Do = Um[0]+w*Um[1]+w**2*Um[2], Dm[0]+w*Dm[1]+w**2*Dm[2]; GU, GD = Uo*Uo.H, Do*Do.H
    evU, VU = mp.eighe(GU); evD, VD = mp.eighe(GD); V = VU.H * VD
    return [mp.sqrt(max(0, mp.re(x))) for x in evU], [mp.sqrt(max(0, mp.re(x))) for x in evD], float(mp.im(V[0,1]*V[1,2]*mp.conj(V[0,2])*mp.conj(V[1,1])))

print("\n[70-dps mpmath & std == bip_g8_tits Verification (Plain 5-2 & Older 3x3)]:")
tits_ok = True
for idx, wrec in enumerate(WINNERS):
    su_s, sd_s, js = mp70_eval(wrec, 'std'); su_b, sd_b, jb = mp70_eval(wrec, 'bip_g8_tits'); su_r, _, _ = mp70_eval(wrec, 'bip_g8_roots_only')
    dt = max(float(max(abs(a-b) for a,b in zip(su_s, su_b))), float(max(abs(a-b) for a,b in zip(sd_s, sd_b))), abs(js-jb))
    dr = float(max(abs(a-b) for a,b in zip(su_s, su_r))); tits_ok = tits_ok and (dt < 1e-60)
    M_o_s = [[sum((bc*eval_weight(wrec['wn'],a,b,L_r,R_r,h,'std',lambda r:r,True,True) for i,j,sl,bc,a,b,L_r,R_r,h in OLDER['std']['up'][0] if i==r0 and j==c0), mp.mpc(0)) for c0 in range(3)] for r0 in range(3)]
    M_o_b = [[sum((bc*eval_weight(wrec['wn'],a,b,L_r,R_r,h,'bip',lambda r:G8_INV[r],True,True) for i,j,sl,bc,a,b,L_r,R_r,h in OLDER['bip_g8_tits']['up'][0] if i==r0 and j==c0), mp.mpc(0)) for c0 in range(3)] for r0 in range(3)]
    do = float(max(abs(M_o_s[i][j]-M_o_b[i][j]) for i in range(3) for j in range(3))); tits_ok = tits_ok and (do < 1e-60)
    print(f"  Winner#{idx+1} {wrec['wn']} P={wrec['P']} {wrec['cm']}: Plain diff={dt:.2e} (roots_only={dr:.2e}) | Older3x3 diff={do:.2e} | J_mp70={js:+.6e}")

json.dump(dict(elapsed_s=round(time.time()-T0, 2), tits_ok=tits_ok, by_wp_top=by_wp_top[:15], p2X_show=P2X_SHOW, unit_top=UNIT_RECS[:15], ckm_all_top=by_dv_all[:10], ckm_jnz_top=by_dv[:15], sol_1d_top=SOL_1D[:15], sol_ph_top=sol_ph[:10], sol_ckm_top=sol_ckm[:10]), open(os.path.join(HERE, 'results.json'), 'w'), indent=1, default=str)
print(f"Done in {time.time()-T0:.2f}s.")
