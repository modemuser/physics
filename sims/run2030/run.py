"""Run 2030: Fast Observer's Angle pull, sigma^p / Koide readout, and fine multi-storey blend (pure float64)."""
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
from physics import e8, tick

d8 = pl.load_e8()
ops = pl.load_tower_ops(d8)
R_LIST, R_ARR, INNER, INDEX = d8['ROOTS'], d8['R_ARR'], d8['INNER'], d8['INDEX']
PN, PAIRS, IDX = pl.PN, pl.PAIRS, pl.IDX
L0, LB0, TL, W_TICK = d8['L0'], d8['LB0'], d8['TL'], d8['W_TICK']
eps, sgm = pl.eps0, pl.sgm0
add, sub = lambda a, b: tuple(x + y for x, y in zip(a, b)), lambda a, b: tuple(x - y for x, y in zip(a, b))

def _salem(n):
    c = np.zeros(n + 2); c[0], c[2], c[3], c[-4], c[-3], c[-1] = 1, -1, -1, 1, 1, -1
    q, _ = np.polydiv(c, [1, -1])
    return float(max(r.real for r in np.roots(q) if abs(r.imag) < 1e-8))

LAMS = {n: _salem(n) for n in range(13, 39)}
DIST = {9: 1.0, 12: 1.0, 13: LAMS[13],
        18: math.prod(LAMS[j] for j in range(13, 19)),
        25: math.prod(LAMS[j] for j in range(13, 26)),
        38: math.prod(LAMS[j] for j in range(13, 39))}
SQRT = {k: math.sqrt(v) for k, v in DIST.items()}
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

def _tgts(M):
    return np.array([M['c']/M['u'], M['t']/M['c'], M['s']/M['d'], M['b']/M['s'],
                     M['mu']/M['e'], M['tau']/M['mu'], M['b']/M['t'], M['tau']/M['b']], float)
CKM_T = np.array([pl.PDG_CKM['Vus'], pl.PDG_CKM['Vcb'], pl.PDG_CKM['Vub'], pl.PDG_CKM['J']])
NU_T = np.array([pl.PDG_PMNS['s2_12'], pl.PDG_PMNS['s2_23'], pl.PDG_PMNS['s2_13'], pl.PDG_PMNS['r21_31']])
TGTS = {'PDG': np.concatenate([_tgts(pl.PDG_MASSES), CKM_T, NU_T]),
        'MZ': np.concatenate([_tgts(pl.MZ_MASSES), CKM_T, NU_T])}
NAMES16 = ['c/u', 't/c', 's/d', 'b/s', 'mu/e', 'tau/mu', 'b/t', 'tau/b',
           'Vus', 'Vcb', 'Vub', '|J_CKM|', 's2_12', 's2_23', 's2_13', 'r21/31']

# Exact E38 & E9 per-root observer-angle factors (240 roots)
a38, w38, u38 = ops['alpha_orb'], ops['omega_orb'], np.clip(ops['u_orb'], -1 + 1e-12, 1 - 1e-12)
w_std = tuple(tick.STANDARD_ORDER)
cnts = [tick.counts(r, w_std) for r in R_LIST]
a9 = np.array([E / 30.0 for E, Q in cnts], float)
w9 = np.array([Q / 30.0 for E, Q in cnts], float)
u9 = np.clip(w9 - a9, -1 + 1e-12, 1 - 1e-12)

OBS_VEC = {
    'e38_cos': 2.0 * np.sqrt(np.maximum(1e-12, a38 * w38)),
    'e38_step': np.maximum(1e-12, a38 * w38),
    'e38_sqrtN': np.sqrt(np.maximum(1e-12, a38 / np.maximum(1e-12, w38))),
    'e38_psi': 2.0 * w38,
    'e38_tcomp': np.pi / 2.0 - np.abs(np.arcsin(u38)),
    'e9_cos': np.maximum(1e-3, 2.0 * np.sqrt(np.maximum(0.0, a9 * w9))),
    'e9_step': np.maximum(1e-3, a9 * w9),
    'e9_psi': np.maximum(1e-3, 2.0 * w9),
    'e9_tcomp': np.maximum(1e-3, np.pi / 2.0 - np.abs(np.arcsin(u9))),
}
ORB_U = ops['u_orb']

def mod_wt(mode, iL, iR):
    if mode == 'none': return 1.0
    if mode in ('N', 'psi2', 'sech2'):
        u = (ORB_U[iL] - ORB_U[iR]) / (1.0 - ORB_U[iL] * ORB_U[iR])
        if mode == 'psi2': return (1.0 + u)**2
        if mode == 'sech2': return max(1e-30, 1.0 - u*u)
        return (1.0 - u) / (1.0 + u)
    v = OBS_VEC[mode]
    return float(v[iL] * v[iR])

NEU_CACHE = {}
def build_neu(op, bg, lr, mss):
    k = (op, bg, lr, mss)
    if k not in NEU_CACHE:
        Hm, sc = H_MATS[op], SQRT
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
                NEU_CACHE[k] = None; return None
            Me = -B0 @ la.inv(Mss) @ B0.conj().T
        U, sv, _ = la.svd(Me)
        G20i = (U * (1.0 / np.maximum(sv, 1e-120)**2)) @ U.conj().T
        G10 = la.pinvh(0.5 * (G20i[:10, :10] + G20i[:10, :10].conj().T))
        _, U10 = np.linalg.eigh(0.5 * (G10 + G10.conj().T))
        NEU_CACHE[k] = (G20i, {'bg': w10 / la.norm(w10), 'Schur10_eig0': U10[:, 0] / la.norm(U10[:, 0])})
    return NEU_CACHE[k]

get_pl = lambda pool, pls: [[r for r in pool if d8['places'][r] == (pl if isinstance(pl, tuple) else (pl,))][0] for pl in pls]
H_UP_ALL = set(LB0.values())

def build_blocks(op, P, lr, v10, mod='none'):
    Hm, sc = H_MATS[op], SQRT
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
                sw = sc[mir_of(b, lr)] if lr else 1.0
                mw = mod_wt(mod, ib if is_lep else ia, ia if is_lep else ib)
                M[i, j] += rs * cs * eps(a, b) * sgm(h) * vh * Hm[ia, ib] * sw * mw
        return M
    qu5 = [get_pl(d8['QUc'][c], Pc + list(P)) for c in range(3)]
    uc5 = [get_pl(d8['UCc'][c], Pc + list(P)) for c in range(3)]
    qd3 = [get_pl(d8['QDc'][c], Pc) for c in range(3)]
    dc4 = [get_pl(d8['DCc'][c], Pcp + [P]) for c in range(3)]
    U5 = [mk(qu5[c], uc5[c], H_UP_ALL) for c in range(3)]
    if any(abs(la.det(m[3:5, 3:5])) < 1e-11 for m in U5): return None
    Dw0 = [mk(qd3[c], dc4[c], H_dn, None, qu5[c][:3]) for c in range(3)]
    Lw0 = mk(get_pl(d8['EC'], Pc), get_pl(d8['LM'], Pcp + [P]), H_dn, [L0[pr] for pr in Pcp + [P]], None, True)
    return dict(U3=[m[:3, :3] for m in U5], Uss=[m[:3, 3:5]@la.inv(m[3:5, 3:5])@m[3:5, :3] for m in U5],
                Dw0=Dw0, Ds0=[m[:, :3] for m in Dw0], Lw0=Lw0, Ls0=Lw0[:, :3])

def eval_cfg(blk, Unu, r21, ex, ut='U_c0', dt='Dw', lt='Lw', tgt=TGTS['PDG'], p_pow=1.0, sec_scale=(1.0, 1.0, 1.0)):
    s10, s5b, xi4 = LAM38**np.array([ex[0], ex[1], 0.0]), LAM38**np.array(ex[2:6], float), LAM38**float(ex[6])
    cs = (0, 1, 2) if ut == 'U_tr' else (0,)
    GU = sum(((s10[:, None]*s10[None, :])*(blk['U3'][c] - xi4*blk['Uss'][c])) @
             ((s10[:, None]*s10[None, :])*(blk['U3'][c] - xi4*blk['Uss'][c])).conj().T for c in cs)
    evU, UU = np.linalg.eigh(0.5*(GU + GU.conj().T))
    Dm_list = blk['Dw0'] if dt == 'Dw' else blk['Ds0']
    s5d = s5b if dt == 'Dw' else s5b[:3]
    GD = sum((s10[:, None]*Dm_list[c]*s5d[None, :])@(s10[:, None]*Dm_list[c]*s5d[None, :]).conj().T for c in range(3))
    evD, UD = np.linalg.eigh(0.5*(GD + GD.conj().T))
    Ls = s10[:, None] * blk['Ls0'] * s5b[:3][None, :]
    _, Ue = np.linalg.eigh(Ls.conj().T @ Ls)
    Lm = (s10[:, None]*blk['Lw0']*s5b[None, :]) if lt == 'Lw' else Ls
    evL, _ = np.linalg.eigh(Lm @ Lm.conj().T)
    mU = sec_scale[0] * (np.sqrt(np.maximum(evU, 0)) ** p_pow)
    mD = sec_scale[1] * (np.sqrt(np.maximum(evD, 0)) ** p_pow)
    mL = sec_scale[2] * (np.sqrt(np.maximum(evL, 0)) ** p_pow)
    if mU[0] <= 1e-18*mU[2] or mD[0] <= 1e-18*mD[2] or mL[0] <= 1e-18*mL[2]:
        return 1e9, np.ones(16)*1e9, np.zeros(16)
    V, Up = UU.conj().T @ UD, Ue.conj().T @ Unu
    s13 = float(abs(Up[0, 2])**2); c13 = max(1e-30, 1.0 - s13)
    J = float(np.imag(V[0, 1] * V[1, 2] * np.conj(V[0, 2]) * np.conj(V[1, 1])))
    preds = np.array([mU[1]/mU[0], mU[2]/mU[1], mD[1]/mD[0], mD[2]/mD[1], mL[1]/mL[0], mL[2]/mL[1],
                      mD[2]/mU[2], mL[2]/mD[2], abs(V[0, 1]), abs(V[1, 2]), abs(V[0, 2]), abs(J),
                      float(abs(Up[0, 1])**2)/c13, float(abs(Up[1, 2])**2)/c13, s13, r21])
    facs = np.maximum(preds / tgt, tgt / np.maximum(preds, 1e-30))
    return float(np.max(facs)), facs, preds

def fit7(blk, Unu, r21, x0=(-24., -14., -17., -4., -21., -25., 3.), ut='U_c0', p_pow=1.0, max_nfev=50):
    res = least_squares(lambda x: np.log(np.maximum(eval_cfg(blk, Unu, r21, x, ut, 'Dw', 'Lw', TGTS['PDG'], p_pow)[1], 1e-20)),
                        x0, bounds=([-32]*6 + [-20], [32]*6 + [20]), max_nfev=max_nfev, ftol=1e-4, xtol=1e-4)
    m, f, _ = eval_cfg(blk, Unu, r21, res.x, ut, 'Dw', 'Lw', TGTS['PDG'], p_pow)
    return m, f, res.x

def polish_int(blk, Unu, r21, x0, ut='U_c0', p_pow=1.0):
    xr = [int(round(v)) for v in x0]
    bm, bf, bp = eval_cfg(blk, Unu, r21, xr, ut, 'Dw', 'Lw', TGTS['PDG'], p_pow)
    for _ in range(2):
        for i in range(7):
            for d in (-1, 1):
                c = list(xr); c[i] += d
                cm, cf, cp = eval_cfg(blk, Unu, r21, c, ut, 'Dw', 'Lw', TGTS['PDG'], p_pow)
                if cm < bm: xr, bm, bf, bp = c, cm, cf, cp
    mz, _, _ = eval_cfg(blk, Unu, r21, xr, ut, 'Dw', 'Lw', TGTS['MZ'], p_pow)
    return bm, mz, xr, bf, bp

# Widened <= 2.15x PMNS anchor screen
anchors = []
for op in OP_NAMES:
    for bg, lr, mss in itertools.product(('uniform', 'h_mir_root', 'h_mir_max'), (None, 'max_place', 'root_storey'), ('none', 's20_bracket')):
        neu = build_neu(op, bg, lr, mss)
        if neu is None: continue
        G20i, v10s = neu
        for P in PAIRS:
            Pc = [p for p in PN if p not in P]; Pcp = [tuple(c) for c in itertools.combinations(Pc, 2)]
            Gnu = la.inv(G20i[np.ix_([PIDX[pr] for pr in Pcp], [PIDX[pr] for pr in Pcp])])
            evn, Unu = np.linalg.eigh(0.5*(Gnu + Gnu.conj().T))
            r21 = float((evn[1] - evn[0]) / max(1e-30, evn[2] - evn[0]))
            blk = build_blocks(op, P, lr, v10s['bg'], 'none')
            if blk is None: continue
            _, Ue = np.linalg.eigh(blk['Ls0'].conj().T @ blk['Ls0'])
            Up = Ue.conj().T @ Unu; s13 = float(abs(Up[0, 2])**2); c13 = max(1e-30, 1.0 - s13)
            fp = max(pl._fac(float(abs(Up[0, 1])**2)/c13, pl.PDG_PMNS['s2_12']),
                     pl._fac(float(abs(Up[1, 2])**2)/c13, pl.PDG_PMNS['s2_23']),
                     pl._fac(s13, pl.PDG_PMNS['s2_13']), pl._fac(r21, pl.PDG_PMNS['r21_31']))
            if fp <= 2.15:
                anchors.append((fp, op, bg, lr, mss, P, Unu, r21, v10s))
anchors.sort(key=lambda x: x[0])
seen_a, top_a = set(), []
for rec in anchors:
    k = (rec[1], rec[5], rec[2], rec[4])
    if k not in seen_a: seen_a.add(k); top_a.append(rec)
    if len(top_a) >= 16: break
print(f"Widened screen <=2.15x: {len(anchors)} total, {len(top_a)} distinct ({time.time()-T0:.2f}s)", flush=True)

# === TEST 1: Per-leg Observer's Angle pull (E38 & E9) ===
t1_bases = [('K8inv', 'uniform', 'max_place', 's20_bracket', ('4', 'X'), 'Schur10_eig0'),
            ('I+13J13', 'h_mir_root', 'max_place', 'none', ('4', 'X'), 'bg'),
            (top_a[0][1], top_a[0][2], top_a[0][3], top_a[0][4], top_a[0][5], 'Schur10_eig0'),
            (top_a[1][1], top_a[1][2], top_a[1][3], top_a[1][4], top_a[1][5], 'Schur10_eig0')]
t1_hits = []
for op, bg, lr, mss, P, vs in t1_bases:
    G20i, v10s = build_neu(op, bg, lr, mss)
    Pcp = [tuple(c) for c in itertools.combinations([p for p in PN if p not in P], 2)]
    Gnu = la.inv(G20i[np.ix_([PIDX[pr] for pr in Pcp], [PIDX[pr] for pr in Pcp])])
    evn, Unu = np.linalg.eigh(0.5*(Gnu + Gnu.conj().T))
    r21 = float((evn[1] - evn[0]) / max(1e-30, evn[2] - evn[0]))
    for mod in ('none', 'N', 'e38_cos', 'e38_step', 'e38_sqrtN', 'e38_psi', 'e38_tcomp', 'e9_cos', 'e9_step', 'e9_psi', 'e9_tcomp'):
        blk = build_blocks(op, P, lr, v10s[vs], mod)
        if blk is None: continue
        m, f, x = fit7(blk, Unu, r21, max_nfev=45)
        bm, mz, xr, bf, _ = polish_int(blk, Unu, r21, x)
        t1_hits.append((m, bm, mz, op, ''.join(P), vs, mod, xr, bf))
t1_hits.sort(key=lambda r: r[0])
print(f"\n=== TEST 1: Observer's Angle Pull ({time.time()-T0:.2f}s) ===")
for r in t1_hits[:6]:
    wi = int(np.argmax(r[8]))
    print(f"  cont={r[0]:.4f}x | intPDG={r[1]:.4f}x MZ={r[2]:.4f}x | {r[3]} P={r[4]} {r[5]} mod={r[6]} | worst={NAMES16[wi]}({r[8][wi]:.2f}x) | ex={r[7]}")

# === TEST 2: Observer Readout Map (sigma^2, free p, sector angle tilt) ===
print(f"\n=== TEST 2: Readout Power sigma^p & Sector/Observer Angle Pull ===")
t2_bases = []
for op, bg, lr, mss, P, vs, mod in [('K8inv', 'uniform', 'max_place', 's20_bracket', ('4', 'X'), 'Schur10_eig0', 'N'),
                                    ('K8inv', 'uniform', 'max_place', 's20_bracket', ('4', 'X'), 'Schur10_eig0', 'sech2'),
                                    ('I+13J13', 'h_mir_root', 'max_place', 'none', ('4', 'X'), 'bg', 'none')]:
    G20i, v10s = build_neu(op, bg, lr, mss)
    Pcp = [tuple(c) for c in itertools.combinations([p for p in PN if p not in P], 2)]
    Gnu = la.inv(G20i[np.ix_([PIDX[pr] for pr in Pcp], [PIDX[pr] for pr in Pcp])])
    evn, Unu = np.linalg.eigh(0.5*(Gnu + Gnu.conj().T))
    r21 = float((evn[1] - evn[0]) / max(1e-30, evn[2] - evn[0]))
    blk = build_blocks(op, P, lr, v10s[vs], mod)
    t2_bases.append((f"{op}({mod})", blk, Unu, r21))

# Also add K8inv + 0.5*25_J25
neuK = build_neu('K8inv', 'uniform', 'max_place', 's20_bracket')
Pcp4X = [tuple(c) for c in itertools.combinations([p for p in PN if p not in ('4', 'X')], 2)]
GnuK = la.inv(neuK[0][np.ix_([PIDX[pr] for pr in Pcp4X], [PIDX[pr] for pr in Pcp4X])])
evnK, UnuK = np.linalg.eigh(0.5*(GnuK + GnuK.conj().T))
r21K = float((evnK[1] - evnK[0]) / max(1e-30, evnK[2] - evnK[0]))
bK = build_blocks('K8inv', ('4', 'X'), 'max_place', neuK[1]['Schur10_eig0'], 'N')
b25 = build_blocks('25_J25', ('4', 'X'), 'max_place', neuK[1]['Schur10_eig0'], 'N')
b_blend = dict(U3=[bK['U3'][c] + 0.5*b25['U3'][c] for c in range(3)],
               Uss=[bK['Uss'][c] + 0.5*b25['Uss'][c] for c in range(3)],
               Dw0=[bK['Dw0'][c] + 0.5*b25['Dw0'][c] for c in range(3)],
               Ds0=[bK['Ds0'][c] + 0.5*b25['Ds0'][c] for c in range(3)],
               Lw0=bK['Lw0'] + 0.5*b25['Lw0'], Ls0=bK['Ls0'] + 0.5*b25['Ls0'])
t2_bases.append(('K8inv+0.5*25_J25(N)', b_blend, UnuK, r21K))

t2_res = []
for bname, blk, Unu, r21 in t2_bases:
    # p=2 (Koide)
    m2, f2, x2 = fit7(blk, Unu, r21, (-12., -7., -8., -2., -10., -12., 1.5), 'U_c0', 2.0, 50)
    bm2, mz2, xr2, _, _ = polish_int(blk, Unu, r21, x2, 'U_c0', 2.0)
    # free universal p
    res8 = least_squares(lambda x: np.log(np.maximum(eval_cfg(blk, Unu, r21, x[:7], 'U_c0', 'Dw', 'Lw', TGTS['PDG'], x[7])[1], 1e-20)),
                         list(x2) + [1.2], bounds=([-32]*6 + [-20, 0.3], [32]*6 + [20, 3.0]), max_nfev=60, ftol=1e-4, xtol=1e-4)
    mp_f, _, _ = eval_cfg(blk, Unu, r21, res8.x[:7], 'U_c0', 'Dw', 'Lw', TGTS['PDG'], float(res8.x[7]))
    # free sector observer pulls cos(th_u), cos(th_d), cos(th_e) via relative factors (r_d, r_e)
    res9 = least_squares(lambda x: np.log(np.maximum(eval_cfg(blk, Unu, r21, x[:7], 'U_c0', 'Dw', 'Lw', TGTS['PDG'], 1.0, (1.0, math.exp(x[7]), math.exp(x[8])))[1], 1e-20)),
                         [-24., -14., -17., -4., -21., -25., 3., 0.0, 0.0], bounds=([-32]*6 + [-20, -4, -4], [32]*6 + [20, 4, 4]), max_nfev=60, ftol=1e-4, xtol=1e-4)
    ms_f, fs_f, _ = eval_cfg(blk, Unu, r21, res9.x[:7], 'U_c0', 'Dw', 'Lw', TGTS['PDG'], 1.0, (1.0, math.exp(res9.x[7]), math.exp(res9.x[8])))
    t2_res.append((bname, round(m2, 4), round(bm2, 4), xr2, round(mp_f, 4), round(float(res8.x[7]), 4),
                   round(ms_f, 4), round(math.exp(res9.x[7]), 4), round(math.exp(res9.x[8]), 4)))
    print(f"  {bname:22s} | sigma^2: cont={m2:.4f}x int={bm2:.4f}x {xr2} | free p={res8.x[7]:.3f}-> {mp_f:.4f}x | sec_pull (d/u={math.exp(res9.x[7]):.3f}, e/u={math.exp(res9.x[8]):.3f})-> {ms_f:.4f}x")

# === TEST 3: Fine Multi-Storey Operator Blend + Widened Anchors ===
C_RATS = [-3.0, -2.0, -1.5, -1.0, -0.75, -2/3, -0.5, -1/3, -0.25, -0.1, 0.1, 0.2, 0.25, 1/3, 0.5, 2/3, 0.75, 1.0, 1.5, 2.0, 3.0]
t3_hits = []
v10K = neuK[1]['Schur10_eig0']
for mod in ('N', 'sech2', 'none'):
    b0 = build_blocks('K8inv', ('4', 'X'), 'max_place', v10K, mod)
    for op2 in ('25_J25', '18_J18', '13_J13', 'Q18_skew', 'I'):
        b2 = build_blocks(op2, ('4', 'X'), 'max_place', v10K, mod)
        if b2 is None: continue
        for c2 in C_RATS:
            blkm = dict(U3=[b0['U3'][c] + c2*b2['U3'][c] for c in range(3)],
                        Uss=[b0['Uss'][c] + c2*b2['Uss'][c] for c in range(3)],
                        Dw0=[b0['Dw0'][c] + c2*b2['Dw0'][c] for c in range(3)],
                        Ds0=[b0['Ds0'][c] + c2*b2['Ds0'][c] for c in range(3)],
                        Lw0=b0['Lw0'] + c2*b2['Lw0'], Ls0=b0['Ls0'] + c2*b2['Ls0'])
            if any(abs(la.det(m)) < 1e-12 for m in blkm['Uss']): continue
            m, f, x = fit7(blkm, UnuK, r21K, (-24., -14., -17., -4., -21., -25., 3.), 'U_c0', 1.0, 35)
            if m < 2.2:
                bm, mz, xr, bf, bp = polish_int(blkm, UnuK, r21K, x)
                t3_hits.append((m, bm, mz, f"K8inv+{c2:.3g}*{op2}", mod, xr, bf, bp))
t3_hits.sort(key=lambda r: r[0])
print(f"\n=== TEST 3: Fine Multi-Storey Blend K8inv + c*op2 ({time.time()-T0:.2f}s) ===")
for r in t3_hits[:6]:
    wi = int(np.argmax(r[6]))
    print(f"  cont={r[0]:.4f}x | intPDG={r[1]:.4f}x MZ={r[2]:.4f}x | {r[3]:20s} mod={r[4]:5s} | worst={NAMES16[wi]}({r[6][wi]:.2f}x) | ex={r[5]}")
if t3_hits:
    print("  #1 Blend 16-obs detail (int):", {n: f"{v:.4g}({f:.2f}x)" for n, v, f in zip(NAMES16, t3_hits[0][7], t3_hits[0][6])})
print(f"\nElapsed: {time.time()-T0:.2f}s")

json.dump({
    'elapsed_s': round(time.time() - T0, 2),
    't1_top': [dict(cont=round(r[0], 4), int_pdg=round(r[1], 4), mz=round(r[2], 4), op=r[3], P=r[4], vs=r[5], mod=r[6], ex=r[7]) for r in t1_hits[:5]],
    't2_res': t2_res,
    't3_top': [dict(cont=round(r[0], 4), int_pdg=round(r[1], 4), mz=round(r[2], 4), blend=r[3], mod=r[4], ex=r[5], facs=[round(float(x), 3) for x in r[6]], preds=[float(x) for x in r[7]]) for r in t3_hits[:5]],
}, open(os.path.join(HERE, 'results.json'), 'w'), indent=1)
