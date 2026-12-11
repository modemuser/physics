"""Fast shared numpy probe library for E8..E38 discovery runs (no sympy/mpmath)."""
import sys; sys.dont_write_bytecode = True
import os, json, math, itertools, re, time
from fractions import Fraction as Fr
import numpy as np

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
if ROOT not in sys.path:
    sys.path.insert(0, ROOT)

from physics import e8, tick, labels, spacetime

PN = ['1', '2', '3', '4', 'X']
IDX = {n: i for i, n in enumerate(PN)}
PAIRS = [tuple(c) for c in itertools.combinations(PN, 2)]
PLACE_MIR_12 = {'3': 12, '2': 13, '1': 18, 'X': 25, '4': 38}
OMEGA_C = np.exp(2j * np.pi / 3.0)

FIRST = [(i, j) for i in range(8) for j in range(8) if i < j and e8.CARTAN[i, j] == -1]


def eps0(a, b):
    n = sum(a[i] * b[i] for i in range(8)) + sum(a[i] * b[j] for i, j in FIRST)
    return -1 if (n % 2) else 1


def sgm0(r):
    return eps0(r, e8.neg(r))


def std_ord(N):
    return [i for i in (4, 2, 3, 5, 1, 6, 7, 8) if i <= N] + list(range(9, N + 1))


def refl_f(C, i0):
    M = np.eye(C.shape[0], dtype=np.float64)
    M[i0, :] -= C[i0, :]
    return M


def cox_f(C, ord1):
    M = np.eye(C.shape[0], dtype=np.float64)
    for i in ord1:
        M = refl_f(C, i - 1) @ M
    return M


def _places(TL, r):
    tl = TL[r].generation
    if tl is None:
        return ()
    if tl[0] == '1':
        return (PN[tl[1]],)
    if tl[0] == '2':
        return tuple(sorted((PN[i] for i in tl[1]), key=IDX.get))
    return (PN[tl[1]], PN[tl[2]])


def _ckey(r):
    y = labels._y(r, labels.CS5)[:3]
    m = sum(y) / 3
    return tuple(int(3 * (x - m)) for x in y)


def load_e8():
    R_LIST = list(e8.ROOTS)
    R_ARR = e8.ROOT_ARRAY.astype(np.float64)
    C8_int = e8.CARTAN.astype(np.int64)
    C8 = C8_int.astype(np.float64)
    INNER = (e8.ROOT_ARRAY @ C8_int @ e8.ROOT_ARRAY.T)
    INDEX = e8.INDEX
    PAIRS_M1 = []
    for ia in range(240):
        a = R_LIST[ia]
        for ib in np.where(INNER[ia] == -1)[0]:
            b = R_LIST[int(ib)]
            h = tuple(-(a[k] + b[k]) for k in range(8))
            PAIRS_M1.append((ia, int(ib), INDEX[h], eps0(a, b) * sgm0(h)))
    c8 = cox_f(C8, std_ord(8))
    ev, V = np.linalg.eig(c8)
    J = (V @ np.diag(1j * np.sign(np.angle(ev))) @ np.linalg.inv(V)).real
    W = tick.tick_matrix(tuple(tick.STANDARD_ORDER)).astype(np.float64)
    b_vec = np.array(tick.day_vector(tuple(tick.STANDARD_ORDER)), dtype=np.float64)

    TL = {r: labels.tick_frame_label(r) for r in R_LIST}
    OL = {r: labels.old_label(r) for r in R_LIST}
    places_map = {r: _places(TL, r) for r in R_LIST}
    ckey_map = {r: _ckey(r) for r in R_LIST}
    COLS3 = sorted({ckey_map[r] for r in R_LIST if TL[r].kind == 'Q'})
    C0 = (0, 0, 0)

    qset = lambda k, ch, c, opp=False: [
        e8.neg(r) if opp else r for r in R_LIST
        if TL[r].kind == k and TL[r].charge == ch and ckey_map[r] == c
    ]
    QUc = [qset('Q', Fr(2, 3), c) for c in COLS3]
    UCc = [qset('ubar(u)', Fr(2, 3), c, True) for c in COLS3]
    QDc = [qset('Q', Fr(-1, 3), c) for c in COLS3]
    DCc = [qset('dbar', Fr(-1, 3), c, True) for c in COLS3]
    EC = qset('e^c', Fr(1), C0)
    LM = qset('Lbar', Fr(1), C0, True)
    L0 = {places_map[r]: r for r in R_LIST if TL[r].kind == 'L' and TL[r].charge == 0}
    LB0 = {p: e8.neg(r) for p, r in L0.items()}
    W_TICK = tuple(QDc[0][0][k] - next(r for r in QUc[0] if places_map[r] == places_map[QDc[0][0]])[k] for k in range(8))

    gN = np.array(json.load(open(os.path.join(ROOT, 'sims/run1937/results.json')))['gN_matrix'], dtype=np.int64)
    OLD = {r: OL[e8.act(gN, r)] for r in R_LIST}
    return dict(
        ROOTS=R_LIST, R_ARR=R_ARR, C8=C8, C8_int=C8_int, INNER=INNER, INDEX=INDEX,
        PAIRS_M1=PAIRS_M1, c8=c8, J=J, W=W, b=b_vec,
        TL=TL, OL=OL, OLD=OLD, gN=gN, places=places_map, ckey=ckey_map,
        COLS3=COLS3, C0=C0, QUc=QUc, UCc=UCc, QDc=QDc, DCc=DCc, EC=EC, LM=LM,
        L0=L0, LB0=LB0, W_TICK=W_TICK,
    )


_CYCLO = {
    3: [1, 1, 1],
    5: [1, 1, 1, 1, 1],
    8: [1, 0, 0, 0, 1],
    12: [1, 0, -1, 0, 1],
    18: [1, 0, 0, -1, 0, 0, 1],
    30: [1, 1, 0, -1, -1, -1, 0, 1, 1],
}


def pocket_proj(N, m):
    CN = np.array(spacetime.cartan(N), dtype=np.float64)
    MN = cox_f(CN, std_ord(N))
    Mp = np.zeros((N, N), dtype=np.float64)
    for c in _CYCLO[m]:
        Mp = Mp @ MN + c * np.eye(N)
    _, S, Vt = np.linalg.svd(Mp)
    B = Vt[S < 1e-7]
    PR = B.T @ np.linalg.inv(B @ CN @ B.T) @ B @ CN
    return CN, MN, PR


def load_tower_ops(d8):
    C8, J, c8 = d8['C8'], d8['J'], d8['c8']
    c8i = np.linalg.inv(c8)
    J8 = c8 + c8i
    I8 = np.eye(8)
    K8 = 5 * I8 + 4 * J8 + 2 * (J8 @ J8)
    K8inv = (-K8 @ K8 @ K8 + 34 * (K8 @ K8) - 336 * K8 + 1294 * I8) / 1711.0
    C12, M12, PR12 = pocket_proj(12, 3)
    C13, M13, PR13 = pocket_proj(13, 8)
    C14, M14, PR14 = pocket_proj(14, 5)
    C18, M18, PR18 = pocket_proj(18, 12)
    C25, M25, PR25 = pocket_proj(25, 18)
    C38, T38, PR38 = pocket_proj(38, 30)

    Q12 = (C12 @ PR12)[:8, :8]
    Q13 = (C13 @ PR13)[:8, :8]
    Q13_J13 = (C13 @ M13 @ M13 @ PR13)[:8, :8]
    Q14 = (C14 @ PR14)[:8, :8]
    Q18 = (C18 @ PR18)[:8, :8]
    Q18_J18 = (C18 @ M18 @ M18 @ M18 @ PR18)[:8, :8]
    Q25 = (C25 @ PR25)[:8, :8]
    ev25, V25 = np.linalg.eig(M25)
    mask25 = np.abs(np.abs(ev25) - 1.0) < 1e-6
    ang25 = np.angle(ev25)
    eigJ25 = np.where(mask25 & (np.abs(np.sin(ang25)) > 1e-6), 1j * np.sign(np.sin(ang25)), 0.0)
    J25_full = (V25 @ np.diag(eigJ25) @ np.linalg.inv(V25)).real
    Q25_J25 = (C25 @ J25_full @ PR25)[:8, :8]

    Q_K8inv = C8 @ K8inv
    Q_K8inv2 = Q_K8inv @ K8inv
    assert np.allclose(Q_K8inv, (C38 @ PR38)[:8, :8], atol=1e-9)

    ev38, V38 = np.linalg.eig(T38)
    idx_max = int(np.argmax(ev38.real))
    idx_min = int(np.argmin(np.abs(ev38 - 1.0 / ev38[idx_max].real)))
    lam38 = float(ev38[idx_max].real)
    vp = V38[:, idx_max].real
    vm = V38[:, idx_min].real
    vm = vm / float(vp @ C38 @ vm)
    kp_vec = (C38 @ vm)[:8]
    km_vec = (C38 @ vp)[:8]
    # Standard orientation sign for (kp, km) on root 0 matching positive branch
    if float(d8['R_ARR'][0] @ kp_vec) < 0:
        kp_vec, km_vec = -kp_vec, -km_vec
    kp = d8['R_ARR'] @ kp_vec
    km = d8['R_ARR'] @ km_vec

    rQ1 = np.einsum('ni,ij,nj->n', d8['R_ARR'], Q_K8inv, d8['R_ARR'])
    rQ2 = np.einsum('ni,ij,nj->n', d8['R_ARR'], Q_K8inv2, d8['R_ARR'])
    alpha_orb = rQ2 / rQ1
    omega_orb = 1.0 - alpha_orb

    pair_ops = {
        'I': (C8, C8 @ J),
        'K8inv': (Q_K8inv, Q_K8inv @ J),
        'Q18_skew': (Q18, 0.5 * (Q18 @ J - (Q18 @ J).T)),
        '13_J13': (Q13, Q13_J13),
        'I+13J13': (C8 + Q13, C8 @ J + Q13_J13),
        '18_J18': (Q18, Q18_J18),
        '25_J25': (Q25, Q25_J25),
        'Q12': (Q12, 0.5 * (Q12 @ J - (Q12 @ J).T)),
        'Q14': (Q14, 0.5 * (Q14 @ J - (Q14 @ J).T)),
    }
    return dict(
        K8inv=K8inv, Q12=Q12, Q13=Q13, Q13_J13=Q13_J13, Q14=Q14, Q18=Q18, Q18_J18=Q18_J18,
        Q25=Q25, Q25_J25=Q25_J25, Q_K8inv=Q_K8inv, Q_K8inv2=Q_K8inv2,
        pockets={12: (C12, M12, PR12), 13: (C13, M13, PR13), 14: (C14, M14, PR14), 18: (C18, M18, PR18), 25: (C25, M25, PR25), 38: (C38, T38, PR38)},
        lam38=lam38, ln_lam38=math.log(lam38), kp=kp, km=km,
        alpha_orb=alpha_orb, omega_orb=omega_orb, u_orb=omega_orb - alpha_orb,
        pair_ops=pair_ops,
    )


def mercator(alpha, omega):
    a = np.asarray(alpha, dtype=np.float64)
    w = np.asarray(omega, dtype=np.float64)
    u = w - a
    s2 = np.maximum(1e-30, 4.0 * a * w)
    return {
        'u': u, 'tanh': u, 'N': a / np.maximum(1e-30, w),
        'psi2': (2.0 * w) ** 2, 'sech2': s2, 'sech': np.sqrt(s2),
        'sinh': u / np.sqrt(s2), 'cosh2': 1.0 / s2, 'phi': np.arctanh(np.clip(u, -1 + 1e-12, 1 - 1e-12)),
    }


def _get_p(d8, pool, pls):
    pm = d8['places']
    return [next(r for r in pool if pm[r] == (pl if isinstance(pl, tuple) else (pl,))) for pl in pls]


def build_plain52_raw(d8, Re, Im, P):
    IDX_M, TL, pls, L0, LB0, W_TICK = d8['INDEX'], d8['TL'], d8['places'], d8['L0'], d8['LB0'], d8['W_TICK']
    R_ARR = d8['R_ARR']
    pair_mat = (R_ARR @ Re @ R_ARR.T) + 1j * (R_ARR @ Im @ R_ARR.T)
    Pc = [p for p in PN if p not in P]
    Pc_pairs = [tuple(c) for c in itertools.combinations(Pc, 2)]
    H_up = set(LB0.values())
    H_dn = {L0[P]} | {L0[pr] for pr in Pc_pairs}
    smap = {LB0[pr]: idx for idx, pr in enumerate(Pc_pairs)} | {L0[pr]: idx for idx, pr in enumerate(Pc_pairs)}
    for pr in PAIRS:
        if L0[pr] not in smap:
            smap[L0[pr]] = 3
        if LB0[pr] not in smap:
            smap[LB0[pr]] = 3
    wsgn = lambda u: eps0(W_TICK, u)

    def mk(rows, cols, row_u, H_set):
        B = np.zeros((4, len(rows), len(cols)), dtype=np.complex128)
        for i, a in enumerate(rows):
            rs = wsgn(row_u[i]) if row_u is not None else 1
            ia = IDX_M[a]
            for j, b in enumerate(cols):
                if int(d8['INNER'][ia, IDX_M[b]]) != -1:
                    continue
                h = e8.neg(tuple(a[k] + b[k] for k in range(8)))
                if h in H_set:
                    B[smap[h], i, j] += rs * eps0(a, b) * sgm0(h) * pair_mat[ia, IDX_M[b]]
        return B

    qu5 = [_get_p(d8, d8['QUc'][c], Pc + list(P)) for c in range(3)]
    uc5 = [_get_p(d8, d8['UCc'][c], Pc + list(P)) for c in range(3)]
    qd3 = [_get_p(d8, d8['QDc'][c], Pc) for c in range(3)]
    dc4 = [_get_p(d8, d8['DCc'][c], Pc_pairs + [P]) for c in range(3)]
    up = [mk(qu5[c], uc5[c], None, H_up) for c in range(3)]
    dn = [mk(qd3[c], dc4[c], qu5[c][:3], H_dn) for c in range(3)]
    lep = mk(_get_p(d8, d8['EC'], Pc), _get_p(d8, d8['LM'], Pc_pairs + [P]), None, H_dn)
    return {'up': up, 'dn': dn, 'lep': lep, 'Pc': Pc, 'Pc_pairs': Pc_pairs}


def _pdgval(f, desc):
    stk = [json.load(open(os.path.join(ROOT, f'sims/run1926/pdg/{f}.json')))]
    while stk:
        o = stk.pop()
        if isinstance(o, dict) and o.get('description') == desc and o.get('pdg_values'):
            v = o['pdg_values'][0]
            return v['value'] * ({'MeV': 1.0, 'GeV': 1000.0}[v['unit']])
        elif isinstance(o, dict):
            stk.extend(o.values())
        elif isinstance(o, list):
            stk.extend(o)


PDG_MASSES = {k: _pdgval(f, d) for k, f, d in [
    ('u', 'Q002', 'u-QUARK MASS'), ('c', 'Q004', 'c-QUARK MASS'), ('t', 'Q007', 't-Quark Mass (Direct Measurements)'),
    ('d', 'Q001', 'd-QUARK MASS'), ('s', 'Q003', 's-QUARK MASS'), ('b', 'Q005', 'b-QUARK MASS'),
    ('e', 'S003', 'e MASS'), ('mu', 'S004', 'mu MASS'), ('tau', 'S035', 'tau MASS'),
]}
MZ_MASSES = {'u': 1.27, 'c': 619.0, 't': 171700.0, 'd': 2.90, 's': 55.0, 'b': 2890.0, 'e': 0.48657, 'mu': 102.718, 'tau': 1746.24}
_VM = {k: float(v) for k, v in re.findall(r'\|V_(\w\w)\| ([0-9.]+)', open(os.path.join(ROOT, 'notes/literature/pdg-ckm-2026.md')).read())}
PDG_CKM = {'Vus': _VM['us'], 'Vcb': _VM['cb'], 'Vub': _VM['ub'], 'J': 3.16e-5}
PDG_PMNS = {'s2_12': 0.307, 's2_23': 0.533, 's2_13': 0.0217, 'r21_31': 0.0301}
NAMES9 = ['u', 'c', 't', 'd', 's', 'b', 'e', 'mu', 'tau']


def _fac(a, b):
    return max(a / b, b / a) if (a > 0 and b > 0) else 1e9


def score_masses_ckm(Gu, Gd, Ge, targets='pdg'):
    MREF = PDG_MASSES if targets == 'pdg' else MZ_MASSES
    eu, vu = np.linalg.eigh(0.5 * (Gu + Gu.conj().T))
    ed, vd = np.linalg.eigh(0.5 * (Gd + Gd.conj().T))
    el, _ = np.linalg.eigh(0.5 * (Ge + Ge.conj().T))
    su = np.sqrt(np.maximum(0.0, eu.real))
    sd = np.sqrt(np.maximum(0.0, ed.real))
    sl = np.sqrt(np.maximum(0.0, el.real))
    V = vu.conj().T @ vd
    Vus, Vcb, Vub = float(abs(V[0, 1])), float(abs(V[1, 2])), float(abs(V[0, 2]))
    Jckm = float(np.imag(V[0, 1] * V[1, 2] * np.conj(V[0, 2]) * np.conj(V[1, 1])))
    preds = np.concatenate([su, sd, sl])
    meass = np.array([MREF[k] for k in NAMES9])
    if np.min(preds) > 1e-20:
        lr = np.log(preds / meass)
        lr -= 0.5 * (lr.max() + lr.min())
        ew9 = float(np.exp(np.max(np.abs(lr))))
    else:
        ew9 = 1e9
    r8_pred = [su[1]/su[0] if su[0] else 0, su[2]/su[1] if su[1] else 0, sd[1]/sd[0] if sd[0] else 0, sd[2]/sd[1] if sd[1] else 0,
               sl[1]/sl[0] if sl[0] else 0, sl[2]/sl[1] if sl[1] else 0, sd[2]/su[2] if su[2] else 0, sl[2]/sd[2] if sd[2] else 0]
    r8_meas = [MREF['c']/MREF['u'], MREF['t']/MREF['c'], MREF['s']/MREF['d'], MREF['b']/MREF['s'],
               MREF['mu']/MREF['e'], MREF['tau']/MREF['mu'], MREF['b']/MREF['t'], MREF['tau']/MREF['b']]
    ew8 = max(_fac(a, b) for a, b in zip(r8_pred, r8_meas))
    eckm = max(_fac(Vus, PDG_CKM['Vus']), _fac(Vcb, PDG_CKM['Vcb']), _fac(Vub, PDG_CKM['Vub']), _fac(abs(Jckm), PDG_CKM['J']))
    return {'su': su, 'sd': sd, 'sl': sl, 'ew9': ew9, 'ew8': ew8, 'ckm': eckm,
            'all13': max(ew9, eckm), 'all12': max(ew8, eckm),
            'Vus': Vus, 'Vcb': Vcb, 'Vub': Vub, 'J_CKM': Jckm}


def score_pmns(Gnu, Ge):
    enu, vnu = np.linalg.eigh(0.5 * (Gnu + Gnu.conj().T))
    _, vl = np.linalg.eigh(0.5 * (Ge + Ge.conj().T))
    U = vl.conj().T @ vnu
    s2_13 = float(abs(U[0, 2]) ** 2)
    c13 = max(1e-15, 1.0 - s2_13)
    s2_12 = float(abs(U[0, 1]) ** 2) / c13
    s2_23 = float(abs(U[1, 2]) ** 2) / c13
    snu = np.sort(np.maximum(0.0, enu.real))
    r21_31 = float((snu[1] - snu[0]) / max(1e-30, snu[2] - snu[0])) if snu[2] > snu[0] else 0.0
    epmns = max(_fac(s2_12, PDG_PMNS['s2_12']), _fac(s2_23, PDG_PMNS['s2_23']), _fac(s2_13, PDG_PMNS['s2_13']), _fac(r21_31, PDG_PMNS['r21_31']))
    return {'s2_12': s2_12, 's2_23': s2_23, 's2_13': s2_13, 'r21_31': r21_31, 'pmns': epmns}


if __name__ == '__main__':
    t0 = time.time()
    d8 = load_e8()
    ops = load_tower_ops(d8)
    assert len(d8['ROOTS']) == 240 and len(d8['PAIRS_M1']) == 13440
    # Check h_I rank 3 10/10 on unit trace up & 13_J13 unique nonsingular P=34
    r3_I = 0
    ns_13 = []
    for P in PAIRS:
        rI = build_plain52_raw(d8, *ops['pair_ops']['I'], P)
        GuI = sum(rI['up'][c][:3, :3, :3].sum(axis=0) @ rI['up'][c][:3, :3, :3].sum(axis=0).conj().T for c in range(3))
        if np.linalg.matrix_rank(GuI, tol=1e-9) == 3:
            r3_I += 1
        r13 = build_plain52_raw(d8, *ops['pair_ops']['13_J13'], P)
        if all(abs(np.linalg.det(r13['up'][c][:, 3:5, 3:5].sum(axis=0))) > 1e-9 for c in range(3)):
            ns_13.append(P)
    assert r3_I == 10 and ns_13 == [('3', '4')], (r3_I, ns_13)
    print(f"probe_lib smoke test OK in {time.time() - t0:.2f}s | lam38={ops['lam38']:.8f} | ns_13={ns_13}")
