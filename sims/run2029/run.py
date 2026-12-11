"""Run 2029: Fast 16-observable sweep pushing run2026's 2.587x P-seesaw + PMNS anchor (pure float64 numpy/scipy)."""
import sys; sys.dont_write_bytecode = True
import os, json, time, itertools, math, warnings
import numpy as np, scipy.linalg as la
from scipy.optimize import least_squares

warnings.filterwarnings('ignore')
T0 = time.time()
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
if ROOT not in sys.path:
    sys.path.insert(0, ROOT)

import sims.probe_lib as pl
from physics import e8, spacetime

d8 = pl.load_e8()
ops = pl.load_tower_ops(d8)
R_LIST, R_ARR, INNER, INDEX = d8['ROOTS'], d8['R_ARR'], d8['INNER'], d8['INDEX']
PN, PAIRS, IDX = pl.PN, pl.PAIRS, pl.IDX
L0, LB0, TL, W_TICK = d8['L0'], d8['LB0'], d8['TL'], d8['W_TICK']
eps, sgm = pl.eps0, pl.sgm0
add, sub = lambda a, b: tuple(x + y for x, y in zip(a, b)), lambda a, b: tuple(x - y for x, y in zip(a, b))

# Fast tower Salem scales lambda_13..lambda_38 for mirror distances
def _salem(n):
    c = np.zeros(n + 2)
    c[0], c[2], c[3] = 1, -1, -1
    c[-4], c[-3], c[-1] = 1, 1, -1
    q, _ = np.polydiv(c, [1, -1])
    rts = np.roots(q)
    return float(max(r.real for r in rts if abs(r.imag) < 1e-8))

LAMS = {n: _salem(n) for n in range(13, 39)}
DIST = {9: 1.0, 12: 1.0, 13: LAMS[13],
        18: math.prod(LAMS[j] for j in range(13, 19)),
        25: math.prod(LAMS[j] for j in range(13, 26)),
        38: math.prod(LAMS[j] for j in range(13, 39))}
SQRT = {k: math.sqrt(v) for k, v in DIST.items()}
LN38 = ops['ln_lam38']
LAM38 = ops['lam38']
PMIR = {'3': 9, '2': 13, '1': 18, 'X': 25, '4': 38}
R_ST = {r: max(i + 1 for i in range(8) if r[i] != 0) for r in R_LIST}
S_MIR = {1: 9, 2: 9, 3: 9, 4: 9, 5: 13, 6: 18, 7: 25, 8: 38}
mir_of = lambda r, rl: S_MIR[R_ST[r]] if rl == 'root_storey' else max(PMIR[p] for p in d8['places'][r])

L0_L, LB0_L = [L0[p] for p in PAIRS], [LB0[p] for p in PAIRS]
S20_L = sorted([r for r in R_LIST if TL[r].kind == 'nu^c/singlet'], key=lambda r: [IDX[p] for p in d8['places'][r]])
P_L0, P_LB0, PIDX = {L0[p]: p for p in PAIRS}, {LB0[p]: p for p in PAIRS}, {p: i for i, p in enumerate(PAIRS)}
LM_P = {d8['places'][r]: r for r in d8['LM']}
W_ROOT = next(iter({sub(LM_P[p], L0[p]) for p in PAIRS}))
NEU_D = [(i, j, a, b, e8.neg(add(a, b)), PIDX[P_L0.get(e8.neg(add(a, b)), P_LB0.get(e8.neg(add(a, b))))],
          e8.neg(add(a, b)) in P_LB0)
         for i, a in enumerate(L0_L + LB0_L) for j, b in enumerate(S20_L) if e8.inner(a, b) == -1]
S20_I = {r: j for j, r in enumerate(S20_L)}
NEU_M = [(i, j, a, b, e8.neg(add(a, b)))
         for i, a in enumerate(S20_L) for j, b in enumerate(S20_L)
         if e8.inner(a, b) == -1 and e8.neg(add(a, b)) in S20_I]

OP_NAMES = ['I', 'K8inv', 'Q18_skew', '13_J13', 'I+13J13', '18_J18', '25_J25']
H_MATS = {nm: (R_ARR @ (ops['pair_ops'][nm][0] + 1j * ops['pair_ops'][nm][1]) @ R_ARR.T) for nm in OP_NAMES}
H_MATS_ROOT = {nm: ops['pair_ops'][nm][0] + 1j * ops['pair_ops'][nm][1] for nm in OP_NAMES}

def _tgts(M):
    return np.array([M['c']/M['u'], M['t']/M['c'], M['s']/M['d'], M['b']/M['s'],
                     M['mu']/M['e'], M['tau']/M['mu'], M['b']/M['t'], M['tau']/M['b']], float)

CKM_T = np.array([pl.PDG_CKM['Vus'], pl.PDG_CKM['Vcb'], pl.PDG_CKM['Vub'], pl.PDG_CKM['J']])
NU_T = np.array([pl.PDG_PMNS['s2_12'], pl.PDG_PMNS['s2_23'], pl.PDG_PMNS['s2_13'], pl.PDG_PMNS['r21_31']])
TGTS = {'PDG': np.concatenate([_tgts(pl.PDG_MASSES), CKM_T, NU_T]),
        'MZ': np.concatenate([_tgts(pl.MZ_MASSES), CKM_T, NU_T])}
NAMES16 = ['c/u', 't/c', 's/d', 'b/s', 'mu/e', 'tau/mu', 'b/t', 'tau/b',
           'Vus', 'Vcb', 'Vub', '|J_CKM|', 's2_12', 's2_23', 's2_13', 'r21/31']

def score16(mU, mD, mL, UU, UD, Ue, Unu, r21, tgt):
    if mU[0] <= 1e-18*mU[2] or mD[0] <= 1e-18*mD[2] or mL[0] <= 1e-18*mL[2]:
        return 1e9, np.ones(16) * 1e9, np.zeros(16)
    V = UU.conj().T @ UD
    Up = Ue.conj().T @ Unu
    s13 = float(abs(Up[0, 2])**2)
    c13 = max(1e-30, 1.0 - s13)
    s12, s23 = float(abs(Up[0, 1])**2) / c13, float(abs(Up[1, 2])**2) / c13
    J = float(np.imag(V[0, 1] * V[1, 2] * np.conj(V[0, 2]) * np.conj(V[1, 1])))
    preds = np.array([mU[1]/mU[0], mU[2]/mU[1], mD[1]/mD[0], mD[2]/mD[1],
                      mL[1]/mL[0], mL[2]/mL[1], mD[2]/mU[2], mL[2]/mD[2],
                      abs(V[0, 1]), abs(V[1, 2]), abs(V[0, 2]), abs(J),
                      s12, s23, s13, r21])
    facs = np.maximum(preds / tgt, tgt / np.maximum(preds, 1e-30))
    return float(np.max(facs)), facs, preds

NEU_CACHE = {}
def build_neu(op, bg, lr, usq, mss):
    k = (op, bg, lr, usq, mss)
    if k not in NEU_CACHE:
        Hm, sc = H_MATS[op], (SQRT if usq else DIST)
        w10 = np.ones(10, np.complex128) if bg == 'uniform' else np.array(
            [DIST[mir_of(L0[p], 'max_place' if bg == 'h_mir_max' else 'root_storey')] for p in PAIRS], np.complex128)
        B0 = np.zeros((20, 20), np.complex128)
        for i, j, a, b, h, pi, ilb in NEU_D:
            w = (sc[mir_of(a, lr)] * sc[mir_of(b, lr)]) if lr else 1.0
            B0[i, j] += eps(a, b) * sgm(h) * (np.conj(w10[pi]) if ilb else w10[pi]) * Hm[INDEX[a], INDEX[b]] * w
        if mss == 'none':
            Me = B0
        else:
            Mss = np.zeros((20, 20), np.complex128)
            for i, j, a, b, s in NEU_M:
                w = (sc[mir_of(a, lr)] * sc[mir_of(b, lr)]) if lr else 1.0
                Mss[i, j] += eps(a, b) * sgm(s) * Hm[INDEX[a], INDEX[b]] * w
            if np.linalg.cond(Mss) > 1e12:
                NEU_CACHE[k] = None
                return None
            Me = -B0 @ la.inv(Mss) @ B0.conj().T
        U, sv, _ = la.svd(Me)
        G20i = (U * (1.0 / np.maximum(sv, 1e-120)**2)) @ U.conj().T
        G10 = la.pinvh(0.5 * (G20i[:10, :10] + G20i[:10, :10].conj().T))
        _, U10 = np.linalg.eigh(0.5 * (G10 + G10.conj().T))
        NEU_CACHE[k] = (G20i, {'bg': w10 / la.norm(w10), 'Schur10_eig0': U10[:, 0] / la.norm(U10[:, 0])})
    return NEU_CACHE[k]

ORB_U = ops['u_orb']
def orb_wt(fn, uL, uR):
    if fn == 'none': return 1.0
    u = (uL - uR) / (1.0 - uL * uR)
    if fn == 'psi2': return (1.0 + u)**2
    if fn == 'sech2': return max(1e-30, 1.0 - u*u)
    return (1.0 - u) / (1.0 + u)

get_pl = lambda pool, pls: [[r for r in pool if d8['places'][r] == (pl if isinstance(pl, tuple) else (pl,))][0] for pl in pls]
H_UP_ALL = set(LB0.values())

def build_blocks(op, P, lr, usq, v10, orbn):
    Hm, sc = H_MATS[op], (SQRT if usq else DIST)
    Pc = [p for p in PN if p not in P]
    Pcp = [tuple(c) for c in itertools.combinations(Pc, 2)]
    H_dn = {L0[P]} | {L0[pr] for pr in Pcp}
    def mk(rows, cols, Hs, cal=None, ru=None, is_lep=False):
        M = np.zeros((len(rows), len(cols)), np.complex128)
        for i, a in enumerate(rows):
            rs = eps(W_TICK, ru[i]) if ru is not None else 1
            ia = INDEX[a]
            for j, b in enumerate(cols):
                ib = INDEX[b]
                if INNER[ia, ib] != -1: continue
                h = e8.neg(add(a, b))
                if h not in Hs: continue
                cs = eps(W_ROOT, cal[j]) if cal is not None else 1
                vh = np.conj(v10[PIDX[P_LB0[h]]]) if h in P_LB0 else v10[PIDX[P_L0[h]]]
                sw = (sc[mir_of(b, lr)]) if lr else 1.0
                ow = orb_wt(orbn, ORB_U[INDEX[b if is_lep else a]], ORB_U[INDEX[a if is_lep else b]])
                M[i, j] += rs * cs * eps(a, b) * sgm(h) * vh * Hm[ia, ib] * sw * ow
        return M
    qu5 = [get_pl(d8['QUc'][c], Pc + list(P)) for c in range(3)]
    uc5 = [get_pl(d8['UCc'][c], Pc + list(P)) for c in range(3)]
    qd3 = [get_pl(d8['QDc'][c], Pc) for c in range(3)]
    dc4 = [get_pl(d8['DCc'][c], Pcp + [P]) for c in range(3)]
    U5 = [mk(qu5[c], uc5[c], H_UP_ALL) for c in range(3)]
    if any(abs(la.det(m[3:5, 3:5])) < 1e-11 for m in U5):
        return None
    U3 = [m[:3, :3] for m in U5]
    Uss = [m[:3, 3:5] @ la.inv(m[3:5, 3:5]) @ m[3:5, :3] for m in U5]
    Dw0 = [mk(qd3[c], dc4[c], H_dn, None, qu5[c][:3]) for c in range(3)]
    Lw0 = mk(get_pl(d8['EC'], Pc), get_pl(d8['LM'], Pcp + [P]), H_dn, [L0[pr] for pr in Pcp + [P]], None, True)
    Ls0 = Lw0[:, :3]
    return dict(U3=U3, Uss=Uss, Dw0=Dw0, Ds0=[m[:, :3] for m in Dw0], Lw0=Lw0, Ls0=Ls0)

def eval_cfg(blk, Unu, r21, ex, ut, dt, lt, tgt, ph_l0p=1.0):
    s10 = LAM38 ** np.array([ex[0], ex[1], 0.0])
    s5b = LAM38 ** np.array(ex[2:6], float)
    xi4 = LAM38 ** float(ex[6])
    cs = (0, 1, 2) if ut == 'U_tr' else (0,)
    GU = sum(((s10[:, None]*s10[None, :])*(blk['U3'][c] - xi4*blk['Uss'][c])) @
             ((s10[:, None]*s10[None, :])*(blk['U3'][c] - xi4*blk['Uss'][c])).conj().T for c in cs)
    evU, UU = np.linalg.eigh(0.5*(GU + GU.conj().T))
    Dm_list = blk['Dw0'] if dt == 'Dw' else blk['Ds0']
    s5d = s5b if dt == 'Dw' else s5b[:3]
    def _wmat(M, is_w):
        W = s10[:, None] * M * (s5b if is_w else s5b[:3])[None, :]
        if is_w and ph_l0p != 1.0:
            W[:, 3] *= ph_l0p
        return W
    GD = sum((lambda W: W @ W.conj().T)(_wmat(Dm_list[c], dt == 'Dw')) for c in range(3))
    evD, UD = np.linalg.eigh(0.5*(GD + GD.conj().T))
    Ls = _wmat(blk['Ls0'], False)
    _, Ue = np.linalg.eigh(Ls.conj().T @ Ls)
    Lm = _wmat(blk['Lw0'], True) if lt == 'Lw' else Ls
    evL, _ = np.linalg.eigh(Lm @ Lm.conj().T)
    return score16(np.sqrt(np.maximum(evU, 0)), np.sqrt(np.maximum(evD, 0)),
                   np.sqrt(np.maximum(evL, 0)), UU, UD, Ue, Unu, r21, tgt)

# 1. Exact baseline reproduction of run2026 (A1_K8inv_4X, sech2, U_c0, Dw, Lw)
neu1 = build_neu('K8inv', 'uniform', 'max_place', True, 's20_bracket')
Pcp1 = [tuple(c) for c in itertools.combinations([p for p in PN if p not in ('4', 'X')], 2)]
pi1 = [PIDX[pr] for pr in Pcp1]
Gnu1 = la.inv(neu1[0][np.ix_(pi1, pi1)])
evn1, Unu1 = np.linalg.eigh(0.5*(Gnu1 + Gnu1.conj().T))
r21_1 = float((evn1[1] - evn1[0]) / max(1e-30, evn1[2] - evn1[0]))
blk1 = build_blocks('K8inv', ('4', 'X'), 'max_place', True, neu1[1]['bg'], 'sech2')
m_base, f_base, p_base = eval_cfg(blk1, Unu1, r21_1, (-19, -10, -25, -16, -28, -21, 5), 'U_c0', 'Dw', 'Lw', TGTS['PDG'])
print(f"Baseline run2026 repro: {m_base:.4f}x | setup {time.time()-T0:.2f}s", flush=True)

# 2. Fast full anchor screen across all 7 ops x 10 pairs P
anchors = []
for op in OP_NAMES:
    for bg, lr, mss in itertools.product(('uniform', 'h_mir_root', 'h_mir_max'), (None, 'max_place', 'root_storey'), ('none', 's20_bracket')):
        neu = build_neu(op, bg, lr, True, mss)
        if neu is None: continue
        G20i, v10s = neu
        for P in PAIRS:
            Pc = [p for p in PN if p not in P]
            Pcp = [tuple(c) for c in itertools.combinations(Pc, 2)]
            pi_l = [PIDX[pr] for pr in Pcp]
            Gnu = la.inv(G20i[np.ix_(pi_l, pi_l)])
            evn, Unu = np.linalg.eigh(0.5*(Gnu + Gnu.conj().T))
            r21 = float((evn[1] - evn[0]) / max(1e-30, evn[2] - evn[0]))
            # Quick PMNS check using bg Unu, Ue from Ls
            blk_bg = build_blocks(op, P, lr, True, v10s['bg'], 'none')
            if blk_bg is None: continue
            _, Ue = np.linalg.eigh(blk_bg['Ls0'].conj().T @ blk_bg['Ls0'])
            Up = Ue.conj().T @ Unu
            s13 = float(abs(Up[0, 2])**2)
            c13 = max(1e-30, 1.0 - s13)
            fp = max(pl._fac(float(abs(Up[0, 1])**2)/c13, pl.PDG_PMNS['s2_12']),
                     pl._fac(float(abs(Up[1, 2])**2)/c13, pl.PDG_PMNS['s2_23']),
                     pl._fac(s13, pl.PDG_PMNS['s2_13']), pl._fac(r21, pl.PDG_PMNS['r21_31']))
            if fp <= 1.85:
                anchors.append((fp, op, bg, lr, mss, P, Unu, r21, v10s))
anchors.sort(key=lambda x: x[0])
# Deduplicate by (op, P, bg, mss) keeping top 15 + force include A1_K8inv_4X
seen_a, top_a = set(), []
for rec in anchors:
    key = (rec[1], rec[5], rec[2], rec[4])
    if key not in seen_a:
        seen_a.add(key); top_a.append(rec)
    if len(top_a) >= 14: break
print(f"Screened {len(anchors)} anchors <=1.85x PMNS in {time.time()-T0:.2f}s | best PMNS={anchors[0][0]:.3f}x ({anchors[0][1]} P={''.join(anchors[0][5])})", flush=True)

# 3. Sweep A: Fast continuous 7-param least_squares vs 16 PDG observables
cont_hits = []
for fp, op, bg, lr, mss, P, Unu, r21, v10s in top_a:
    for vs in ('bg', 'Schur10_eig0'):
        for orbn in ('none', 'sech2', 'psi2', 'N'):
            blk = build_blocks(op, P, lr, True, v10s[vs], orbn)
            if blk is None: continue
            for ut in ('U_c0', 'U_tr'):
                res = least_squares(lambda x: np.log(np.maximum(eval_cfg(blk, Unu, r21, x, ut, 'Dw', 'Lw', TGTS['PDG'])[1], 1e-20)),
                                    [-19., -10., -25., -16., -28., -21., 5.],
                                    bounds=([-32]*6 + [-20], [32]*6 + [20]), max_nfev=65, ftol=1e-4, xtol=1e-4)
                m16, f16, p16 = eval_cfg(blk, Unu, r21, res.x, ut, 'Dw', 'Lw', TGTS['PDG'])
                cont_hits.append((m16, op, bg, lr, mss, P, vs, orbn, ut, 'Dw/Lw', list(np.round(res.x, 3)), f16, p16, blk, Unu, r21))
cont_hits.sort(key=lambda x: x[0])
print(f"Sweep A (continuous 7-param Dw/Lw) done in {time.time()-T0:.2f}s | best cont={cont_hits[0][0]:.4f}x", flush=True)

# Also check (Ds, Ls) + (Dw, Ls) on top 15 continuous winners
for rec in list(cont_hits[:15]):
    _, op, bg, lr, mss, P, vs, orbn, ut, _, x0, _, _, blk, Unu, r21 = rec
    for dt, lt in (('Ds', 'Ls'), ('Dw', 'Ls')):
        res = least_squares(lambda x: np.log(np.maximum(eval_cfg(blk, Unu, r21, x, ut, dt, lt, TGTS['PDG'])[1], 1e-20)),
                            x0, bounds=([-32]*6 + [-20], [32]*6 + [20]), max_nfev=60, ftol=1e-4, xtol=1e-4)
        m16, f16, p16 = eval_cfg(blk, Unu, r21, res.x, ut, dt, lt, TGTS['PDG'])
        cont_hits.append((m16, op, bg, lr, mss, P, vs, orbn, ut, f"{dt}/{lt}", list(np.round(res.x, 3)), f16, p16, blk, Unu, r21))
cont_hits.sort(key=lambda x: x[0])

# 4. Sweep B: Pure integer lambda_38 rounding + coordinate polish, phase on L0[P], and 2-op blends on top 5
int_hits, phase_hits, blend_hits = [], [], []
for rec in cont_hits[:10]:
    _, op, bg, lr, mss, P, vs, orbn, ut, dlt, x0, _, _, blk, Unu, r21 = rec
    dt, lt = dlt.split('/')
    xr = [int(round(v)) for v in x0]
    best_m, best_f, best_p = eval_cfg(blk, Unu, r21, xr, ut, dt, lt, TGTS['PDG'])
    for _ in range(2):
        for i in range(7):
            for d in (-1, 1):
                c = list(xr); c[i] += d
                cm, cf, cp = eval_cfg(blk, Unu, r21, c, ut, dt, lt, TGTS['PDG'])
                if cm < best_m:
                    xr, best_m, best_f, best_p = c, cm, cf, cp
    mz_m, _, _ = eval_cfg(blk, Unu, r21, xr, ut, dt, lt, TGTS['MZ'])
    int_hits.append((best_m, mz_m, op, bg, lr, mss, P, vs, orbn, ut, dlt, xr, best_f, best_p))
    # Complex phase on L0[P]
    if dt == 'Dw' or lt == 'Lw':
        bp = min((eval_cfg(blk, Unu, r21, xr, ut, dt, lt, TGTS['PDG'], math.cos(th) + 1j*math.sin(th))[0], th)
                 for th in np.linspace(0, 2*math.pi, 36, endpoint=False))
        phase_hits.append((bp[0], op, ''.join(P), orbn, ut, round(bp[1], 3), xr))

int_hits.sort(key=lambda x: x[0]); phase_hits.sort(key=lambda x: x[0])

# 2-op blend test on top 3 anchors (blend op + c * op2 on charged matrix)
for rec in cont_hits[:4]:
    _, op, bg, lr, mss, P, vs, orbn, ut, dlt, x0, _, _, blk, Unu, r21 = rec
    neu = build_neu(op, bg, lr, True, mss)
    v10 = neu[1][vs]
    dt, lt = dlt.split('/')
    for op2 in ('13_J13', 'Q18_skew', 'K8inv', '25_J25'):
        if op2 == op: continue
        blk2 = build_blocks(op2, P, lr, True, v10, orbn)
        if blk2 is None: continue
        for c2 in (-0.5, -0.2, 0.2, 0.5):
            blkm = dict(U3=[blk['U3'][c] + c2*blk2['U3'][c] for c in range(3)],
                        Uss=[blk['Uss'][c] + c2*blk2['Uss'][c] for c in range(3)],
                        Dw0=[blk['Dw0'][c] + c2*blk2['Dw0'][c] for c in range(3)],
                        Ds0=[blk['Ds0'][c] + c2*blk2['Ds0'][c] for c in range(3)],
                        Lw0=blk['Lw0'] + c2*blk2['Lw0'], Ls0=blk['Ls0'] + c2*blk2['Ls0'])
            res = least_squares(lambda x: np.log(np.maximum(eval_cfg(blkm, Unu, r21, x, ut, dt, lt, TGTS['PDG'])[1], 1e-20)),
                                x0, bounds=([-32]*6 + [-20], [32]*6 + [20]), max_nfev=45, ftol=1e-4, xtol=1e-4)
            m16, f16, _ = eval_cfg(blkm, Unu, r21, res.x, ut, dt, lt, TGTS['PDG'])
            blend_hits.append((m16, f"{op}+{c2}*{op2}", ''.join(P), vs, orbn, ut, dlt, list(np.round(res.x, 2)), f16))
blend_hits.sort(key=lambda x: x[0])

print(f"\n=== TOP 5 CONTINUOUS (7 params vs 16 PDG obs) ===")
for r in cont_hits[:5]:
    wi = int(np.argmax(r[11]))
    print(f"  max16={r[0]:.4f}x | {r[1]} {r[2]} lr={r[3]} {r[4]} P={''.join(r[5])} {r[6]} orb={r[7]} {r[8]} {r[9]} | worst={NAMES16[wi]}({r[11][wi]:.2f}x) | ex={r[10]}")
print("\n=== TOP 5 PURE INTEGER lambda_38 ===")
for r in int_hits[:5]:
    wi = int(np.argmax(r[12]))
    print(f"  PDG={r[0]:.4f}x MZ={r[1]:.4f}x | {r[2]} {r[3]} lr={r[4]} {r[5]} P={''.join(r[6])} {r[7]} orb={r[8]} {r[9]} {r[10]} | worst={NAMES16[wi]}({r[12][wi]:.2f}x) | int_ex={r[11]}")
print("  Best integer 16-obs detail:", {n: f"{v:.4g}({f:.2f}x)" for n, v, f in zip(NAMES16, int_hits[0][13], int_hits[0][12])})
print("\n=== TOP 3 L0[P] COMPLEX PHASE ===")
for r in phase_hits[:3]:
    print(f"  max16={r[0]:.4f}x | {r[1]} P={r[2]} orb={r[3]} {r[4]} th={r[5]} ex={r[6]}")
print("\n=== TOP 3 2-OP BLEND ===")
for r in blend_hits[:3]:
    wi = int(np.argmax(r[8]))
    print(f"  max16={r[0]:.4f}x | {r[1]} P={r[2]} {r[3]} orb={r[4]} {r[5]} {r[6]} worst={NAMES16[wi]}({r[8][wi]:.2f}x)")
print(f"\nElapsed: {time.time()-T0:.2f}s")

json.dump({
    'elapsed_s': round(time.time() - T0, 2),
    'baseline_2026': round(m_base, 4),
    'top_cont': [dict(max16=round(r[0], 4), op=r[1], bg=r[2], lr=r[3], mss=r[4], P=''.join(r[5]), vs=r[6], orb=r[7], ut=r[8], dlt=r[9], ex=r[10], facs=[round(float(x), 3) for x in r[11]]) for r in cont_hits[:5]],
    'top_int': [dict(pdg=round(r[0], 4), mz=round(r[1], 4), op=r[2], bg=r[3], lr=r[4], mss=r[5], P=''.join(r[6]), vs=r[7], orb=r[8], ut=r[9], dlt=r[10], ex=r[11], facs=[round(float(x), 3) for x in r[12]], preds=[float(x) for x in r[13]]) for r in int_hits[:5]],
    'top_phase': phase_hits[:3],
    'top_blend': [dict(max16=round(r[0], 4), blend=r[1], P=r[2], vs=r[3], orb=r[4], ut=r[5], dlt=r[6], ex=r[7]) for r in blend_hits[:3]],
}, open(os.path.join(HERE, 'results.json'), 'w'), indent=1)
