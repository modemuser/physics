"""Run 2008: Mass triangles a + b + h = 0 passed directly through E38's modem and the mirror tower (E13, E18, E25, E38).

Non-separable bilinear pocket pairings (<a, K_k^-1 b>, <a, (I - K_8^-1) b>, <a, K_8 b>, <a, Pi_m b> for m=1,7,11,13,
<a, Pi_A b>, <a, Pi_B b>) and E38 Mercator leg weights (n(a), N_38(a), exp(+-phi_38(a)), 1/kappa_eff), tested in BOTH
standard and bipartite reflection orders and across all three labellings / table setups:
  (A) Tick's five places — plain 5-2 (NO mirrors, all 10 pairs P, strict 3x3 & wide 3x4)
  (B) Tick's five places — Class C (two mirrors + joining root, 5 representative & all 60 placements)
  (C) Older 4 copies (4x4 full table and 4 3x3 copy subtables, for u, d, e)

Exact arithmetic throughout Part 1-3 (sympy Rationals, Q(phi) with sqrt(5) = 2*phi - 1, Q[t]/<MIN_T>, integer matrices;
mpmath 70 dps only for root/eigenvalue evaluation and display). Guide comparison with PDG (sims/run1926/pdg) ONLY in Part 4.
src/python/physics/ strictly read-only. Writes only into sims/run2008/.
"""
import sys; sys.dont_write_bytecode = True
import os, json, time, math, itertools
from collections import Counter, defaultdict
from fractions import Fraction as Fr
import numpy as np
import sympy as sp
from sympy import Rational as R, Matrix, Poly, Symbol
import mpmath as mp
from scipy.optimize import least_squares

mp.mp.dps = 70
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
if ROOT not in sys.path:
    sys.path.insert(0, ROOT)

# Load run1968 preamble (read-only, up to first output line) for bracket sign, Tits lifts, sectors, tick labels
src = open(os.path.join(ROOT, 'sims/run1968/run.py')).read()
src = src[:src.index("say('Run 1968.")]
exec(compile(src, 'run1968-preamble', 'exec'), globals())

import physics.e8 as e8
import physics.tick as tick
import physics.labels as labels
import physics.spacetime as spacetime

T0 = time.time()
LOG = []
def say(*a):
    s = ' '.join(str(x) for x in a)
    print(s, flush=True)
    LOG.append(s)

KQ = {('i', '1'), ('1', 'i'), ('1', '1')}
KU = {('-i', '1'), ('1', '-i'), ('1', '1')}

x_sym = Symbol('x')
t_sym = Symbol('t')
phi_sym = Symbol('phi')  # positive root of phi^2 - phi - 1 = 0, so sqrt(5) = 2*phi - 1
MIN_PHI = Poly(phi_sym**2 - phi_sym - 1, phi_sym, domain='QQ')
MIN_T = Poly(t_sym**4 + t_sym**3 - 4*t_sym**2 - 4*t_sym + 1, t_sym, domain='QQ')
PHI_MP = (1 + mp.sqrt(5)) / 2
T_VALS_MP = {m: 2 * mp.cos(2 * mp.pi * m / 30) for m in (1, 7, 11, 13)}

def red_phi(expr):
    return sp.rem(Poly(sp.expand(expr), phi_sym, domain='QQ'), MIN_PHI).as_expr()

def red_phi_sym(expr):
    expr = sp.expand(expr)
    return sp.rem(Poly(expr, phi_sym), MIN_PHI).as_expr() if expr.has(phi_sym) else expr

def phi_tuple(expr):
    p = Poly(red_phi(expr), phi_sym, domain='QQ')
    return (Fr(int(p.nth(0).p), int(p.nth(0).q)), Fr(int(p.nth(1).p), int(p.nth(1).q)))

def phi_str(ab):
    a, b = ab
    if b == 0:
        return str(a)
    if a == 0:
        return f"{b}*phi"
    return f"{a} {'+' if b > 0 else '-'} {abs(b)}*phi"

def phi_eval_mp(ab):
    a, b = ab
    return mp.mpf(a.numerator) / mp.mpf(a.denominator) + (mp.mpf(b.numerator) / mp.mpf(b.denominator)) * PHI_MP

def red_t(expr):
    return sp.rem(Poly(sp.expand(expr), t_sym, domain='QQ'), MIN_T).as_expr()

def red_t_sym(expr):
    expr = sp.expand(expr)
    return sp.expand(sp.rem(expr, MIN_T.as_expr(), t_sym)) if expr.has(t_sym) else expr

def t_tuple(expr):
    p = Poly(red_t(expr), t_sym, domain='QQ')
    return tuple(Fr(int(p.nth(k).p), int(p.nth(k).q)) for k in range(4))

def t_eval_mp(tup, m):
    tv = T_VALS_MP[m]
    return sum((mp.mpf(c.numerator) / mp.mpf(c.denominator)) * (tv ** k) for k, c in enumerate(tup))

def nf(v, d=8):
    return mp.nstr(v, d)

# ==============================================================================
# PART 0: Exact E8 / E9 / E13 / E18 / E25 / E38 pocket & modem operators
# ==============================================================================
say("Run 2008: Mass triangles a + b + h = 0 through E38's modem and the mirror tower (E13, E18, E25, E38)")
say("Exact arithmetic (sympy Rationals, Q(phi) with sqrt(5) = 2*phi - 1, Q[t]/<MIN_T>, integer matrices).")
say("Orders: standard and bipartite. Labels: tick's five places (plain 5-2 AND Class C) + older 4 copies.")

C8 = Matrix(e8.CARTAN.tolist())
R_LIST = list(e8.ROOTS)
R_SET = set(R_LIST)
R8_SP = [Matrix(8, 1, list(r)) for r in R_LIST]

def refl_mat(C, idx0):
    n = C.shape[0]
    M = sp.eye(n)
    M[idx0, :] = M[idx0, :] - C[idx0, :]
    return M

def coxeter_cartan(C, order_1based):
    M = sp.eye(C.shape[0])
    for i in order_1based:
        M = refl_mat(C, i - 1) * M
    return M

def std_order_N(N):
    return [i for i in (4, 2, 3, 5, 1, 6, 7, 8) if i <= N] + list(range(9, N + 1))

def bip_order_N(N):
    col = {4: 0, 2: 1, 3: 1, 5: 1, 1: 0}
    for i in range(6, N + 1):
        col[i] = 1 - col[i - 1]
    return [i for i in range(1, N + 1) if col[i] == 1] + [i for i in range(1, N + 1) if col[i] == 0]

def rev_bip_order_N(N):
    col = {4: 0, 2: 1, 3: 1, 5: 1, 1: 0}
    for i in range(6, N + 1):
        col[i] = 1 - col[i - 1]
    return [i for i in range(1, N + 1) if col[i] == 0] + [i for i in range(1, N + 1) if col[i] == 1]

def polyat(p_expr, M):
    out = sp.zeros(*M.shape)
    for c in Poly(p_expr, x_sym, domain='QQ').all_coeffs():
        out = out * M + c * sp.eye(M.shape[0])
    return out

def intbasis(K):
    B = []
    for v in K.nullspace():
        d = sp.ilcm(*[sp.fraction(e)[1] for e in v])
        B.append((v * d).T)
    return Matrix.vstack(*B) if B else sp.zeros(0, K.shape[0])

def build_pocket_Q_8x8(N, parts, order_fn):
    """Exact 8x8 symmetric matrix Q_N = (C_N * Pi_P)[:8, :8] so <Pi_P a, Pi_P b>_{E_N} = a^T Q_N b."""
    CN = Matrix(spacetime.cartan(N))
    MN = coxeter_cartan(CN, order_fn(N))
    pol = sp.prod([sp.cyclotomic_poly(m, x_sym) for m in parts])
    B = intbasis(polyat(pol, MN))
    G = B * CN * B.T
    PR = B.T * G.inv() * B * CN
    Q = (CN * PR)[:8, :8]
    assert Q == Q.T
    return Q, B, G

def build_order_operators(ord_name):
    order_fn = std_order_N if ord_name == 'standard' else bip_order_N
    c8 = coxeter_cartan(C8, order_fn(8))
    c8_inv = c8.inv()
    J8 = c8 + c8_inv
    K8 = 5 * sp.eye(8) + 4 * J8 + 2 * J8 * J8
    s8 = J8*J8*J8 - 3 * J8  # c8^3 + c8^-3

    # Exact K8^-1 via Cayley-Hamilton / matrix inverse
    P38_kap = Poly(x_sym**4 - 34*x_sym**3 + 336*x_sym**2 - 1294*x_sym + 1711, x_sym, domain='QQ')
    K8_inv = (-K8**3 + 34*K8**2 - 336*K8 + 1294*sp.eye(8)) / sp.Integer(1711)
    assert K8 * K8_inv == sp.eye(8)

    # E38 pocket via Pi_P in E38 and cross-check Q38 == C8 * K8_inv
    Q38, B38, G38 = build_pocket_Q_8x8(38, [30], order_fn)
    assert Q38 == C8 * K8_inv
    # Verify 1711 * Q38 is integer
    assert all(sp.fraction(e)[1] == 1 for e in (1711 * Q38))

    # Reverse bipartite cross-check
    if ord_name == 'bipartite':
        c8_rb = coxeter_cartan(C8, rev_bip_order_N(8))
        assert c8_rb == c8_inv
        Q38_rb, _, _ = build_pocket_Q_8x8(38, [30], rev_bip_order_N)
        assert Q38_rb == Q38

    # Chain / K8 bilinear forms on E8
    Q_K8inv = Q38                      # <a, K8^-1 b>
    Q_chain = C8 - Q38                 # <a, (I - K8^-1) b>
    Q_K8 = C8 * K8                     # <a, K8 b>
    Q_K8mI = C8 * (K8 - sp.eye(8))     # <a, (K8 - I) b>
    Q_c8 = C8 * c8                     # asymmetric control <a, c8 b>
    Q_K8inv_c8 = Q38 * c8              # asymmetric control <a, K8^-1 c8 b>

    # Q(phi) halves Pi_A (m=1,11) and Pi_B (m=7,13)
    inv_s5 = (2*phi_sym - 1) / 5
    Pi_A = (inv_s5 * (s8 + (phi_sym - 1)*sp.eye(8))).applyfunc(red_phi)
    Pi_B = (inv_s5 * (phi_sym*sp.eye(8) - s8)).applyfunc(red_phi)
    assert (Pi_A + Pi_B).applyfunc(red_phi) == sp.eye(8)
    assert (Pi_A * Pi_B).applyfunc(red_phi).is_zero_matrix
    Q_PiA = (C8 * Pi_A).applyfunc(red_phi)
    Q_PiB = (C8 * Pi_B).applyfunc(red_phi)

    # Single-plane channels Pi_t in Q[t]/<MIN_T>
    d_min = Poly(4*t_sym**3 + 3*t_sym**2 - 8*t_sym - 4, t_sym, domain='QQ')
    inv_d = sp.invert(d_min, MIN_T, domain='QQ').as_expr()
    c0_t = red_t((t_sym**3 + t_sym**2 - 4*t_sym - 4) * inv_d)
    c1_t = red_t((t_sym**2 + t_sym - 4) * inv_d)
    c2_t = red_t((t_sym + 1) * inv_d)
    c3_t = red_t(inv_d)
    I8 = sp.eye(8)
    Pi_t = (c0_t * I8 + c1_t * J8 + c2_t * (J8*J8) + c3_t * (J8*J8*J8)).applyfunc(red_t)
    assert Pi_t.trace() == 2
    Q_Pit = (C8 * Pi_t).applyfunc(red_t)

    # Verify sum_m Pi_m / kappa_m == K8^-1 and sum_m kappa_m Pi_m == K8 (numerically to 60 dps and via t-poly)
    kap_t = 2*t_sym**2 + 4*t_sym + 5
    kap_inv_t = sp.invert(Poly(kap_t, t_sym, domain='QQ'), MIN_T, domain='QQ').as_expr()
    # Trace over the 4 roots of MIN_T in Q[t]: note sum of 4 roots of Q_Pit / kap_t equals Q_K8inv!
    # Check directly at 70 dps:
    kap_mp = {m: float(2*T_VALS_MP[m]**2 + 4*T_VALS_MP[m] + 5) for m in (1, 7, 11, 13)}
    kap_mp_70 = {m: 2*(T_VALS_MP[m]**2) + 4*T_VALS_MP[m] + 5 for m in (1, 7, 11, 13)}
    for i in range(8):
        for j in range(8):
            tup_ij = t_tuple(Q_Pit[i, j])
            s_inv = sum(t_eval_mp(tup_ij, m) / kap_mp_70[m] for m in (1, 7, 11, 13))
            s_dir = sum(t_eval_mp(tup_ij, m) * kap_mp_70[m] for m in (1, 7, 11, 13))
            q_inv_mp = mp.mpf(int(sp.numer(Q_K8inv[i, j]))) / mp.mpf(int(sp.denom(Q_K8inv[i, j])))
            q_dir_mp = mp.mpf(int(Q_K8[i, j]))
            assert abs(s_inv - q_inv_mp) < mp.mpf(10)**(-55)
            assert abs(s_dir - q_dir_mp) < mp.mpf(10)**(-55)

    # Mirror tower pocket matrices Q_N = (C_N * Pi_P)[:8, :8]
    Q_E13_Phi8, _, _ = build_pocket_Q_8x8(13, [8], order_fn)
    Q_E13_full, _, _ = build_pocket_Q_8x8(13, [2, 8], order_fn)
    Q_E18_Phi12, _, _ = build_pocket_Q_8x8(18, [12], order_fn)
    Q_E18_full, _, _ = build_pocket_Q_8x8(18, [3, 12], order_fn)
    Q_E25_Phi18, _, _ = build_pocket_Q_8x8(25, [18], order_fn)
    Q_E25_full, _, _ = build_pocket_Q_8x8(25, [2, 18], order_fn)
    Q_E9_Phi5, _, _ = build_pocket_Q_8x8(9, [5], order_fn)
    Q_E9_E3, _, _ = build_pocket_Q_8x8(9, [2, 3], order_fn)

    # Verify exact matrix denominators of Q_N: 7 for E13, 26 (=2*13) for E18, 219 (=3*73) for E25, 5 for E9/E4
    assert sp.ilcm(*[sp.fraction(e)[1] for e in Q_E13_Phi8]) == 7
    assert sp.ilcm(*[sp.fraction(e)[1] for e in Q_E18_Phi12]) == 26
    assert sp.ilcm(*[sp.fraction(e)[1] for e in Q_E25_Phi18]) == 219
    assert sp.ilcm(*[sp.fraction(e)[1] for e in Q_E9_Phi5]) == 5

    # Precompute root-by-root quantities and pair quantities on all inner(a,b) == -1
    root_Q = {}
    for r, vr in zip(R_LIST, R8_SP):
        n_r = Fr(int(sp.numer((vr.T * Q_K8inv * vr)[0])), int(sp.denom((vr.T * Q_K8inv * vr)[0])))
        k8_r = Fr(int(sp.numer((vr.T * Q_K8 * vr)[0])), int(sp.denom((vr.T * Q_K8 * vr)[0])))
        sa_r = phi_tuple((vr.T * Q_PiA * vr)[0])
        sb_r = phi_tuple((vr.T * Q_PiB * vr)[0])
        assert sa_r[0] + sb_r[0] == 2 and sa_r[1] + sb_r[1] == 0
        # Mercator quantities for E38
        om_r = n_r / 2
        al_r = 1 - om_r  # (2 - n_r) / 2
        u_r = om_r - al_r  # n_r - 1
        N38_r = al_r / om_r  # (2 - n_r) / n_r
        N38_inv_r = om_r / al_r  # n_r / (2 - n_r)
        # tower norms
        n13_r = Fr(int(sp.numer((vr.T * Q_E13_Phi8 * vr)[0])), int(sp.denom((vr.T * Q_E13_Phi8 * vr)[0])))
        n18_r = Fr(int(sp.numer((vr.T * Q_E18_Phi12 * vr)[0])), int(sp.denom((vr.T * Q_E18_Phi12 * vr)[0])))
        n25_r = Fr(int(sp.numer((vr.T * Q_E25_Phi18 * vr)[0])), int(sp.denom((vr.T * Q_E25_Phi18 * vr)[0])))
        n9_4_r = Fr(int(sp.numer((vr.T * Q_E9_Phi5 * vr)[0])), int(sp.denom((vr.T * Q_E9_Phi5 * vr)[0])))
        pm_r = t_tuple((vr.T * Q_Pit * vr)[0])
        root_Q[r] = dict(
            n=n_r, chain=2 - n_r, k8=k8_r, inv_keff=Fr(2, 1)/k8_r,
            sa=sa_r, sb=sb_r,
            omega=om_r, alpha=al_r, u=u_r, N38=N38_r, N38_inv=N38_inv_r,
            exp_pphi_sq=N38_inv_r, exp_mphi_sq=N38_r,
            n13=n13_r, n18=n18_r, n25=n25_r, n9_4=n9_4_r,
            pm_t=pm_r,
            pm_mp={m: t_eval_mp(pm_r, m) for m in (1, 7, 11, 13)},
        )

    # Precompute bilinear pairings on all 13440 pairs with inner(a,b) == -1 (and verify polarization identity!)
    def to_fr_mat(M):
        return [[Fr(int(sp.numer(M[i, j])), int(sp.denom(M[i, j]))) for j in range(8)] for i in range(8)]

    FM = {
        'K8inv': to_fr_mat(Q_K8inv),
        'chain': to_fr_mat(Q_chain),
        'K8': to_fr_mat(Q_K8),
        'K8mI': to_fr_mat(Q_K8mI),
        'c8': to_fr_mat(Q_c8),
        'K8inv_c8': to_fr_mat(Q_K8inv_c8),
        'E13_Phi8': to_fr_mat(Q_E13_Phi8),
        'E13_full': to_fr_mat(Q_E13_full),
        'E18_Phi12': to_fr_mat(Q_E18_Phi12),
        'E18_full': to_fr_mat(Q_E18_full),
        'E25_Phi18': to_fr_mat(Q_E25_Phi18),
        'E25_full': to_fr_mat(Q_E25_full),
        'E9_Phi5': to_fr_mat(Q_E9_Phi5),
        'E9_E3': to_fr_mat(Q_E9_E3),
    }

    def pair_fr(mat, a, b):
        s = Fr(0)
        for i in range(8):
            ai = a[i]
            if ai:
                row = mat[i]
                for j in range(8):
                    if b[j]:
                        s += ai * row[j] * b[j]
        return s

    Q_PiA_tups = [[phi_tuple(Q_PiA[i, j]) for j in range(8)] for i in range(8)]
    Q_PiB_tups = [[phi_tuple(Q_PiB[i, j]) for j in range(8)] for i in range(8)]
    Q_Pit_tups = [[t_tuple(Q_Pit[i, j]) for j in range(8)] for i in range(8)]

    def pair_phi(tups, a, b):
        s0, s1 = Fr(0), Fr(0)
        for i in range(8):
            ai = a[i]
            if ai:
                row = tups[i]
                for j in range(8):
                    if b[j]:
                        t0, t1 = row[j]
                        ab = ai * b[j]
                        s0 += ab * t0
                        s1 += ab * t1
        return (s0, s1)

    def pair_t(tups, a, b):
        s0 = s1 = s2 = s3 = Fr(0)
        for i in range(8):
            ai = a[i]
            if ai:
                row = tups[i]
                for j in range(8):
                    if b[j]:
                        t0, t1, t2, t3 = row[j]
                        ab = ai * b[j]
                        s0 += ab * t0
                        s1 += ab * t1
                        s2 += ab * t2
                        s3 += ab * t3
        return (s0, s1, s2, s3)

    pair_B = {}
    for a, b in PAIRS_M1:
        h = neg(add(a, b))
        d = {k: pair_fr(mat, a, b) for k, mat in FM.items()}
        pa = pair_phi(Q_PiA_tups, a, b)
        pb = pair_phi(Q_PiB_tups, a, b)
        assert pa[0] + pb[0] == -1 and pa[1] + pb[1] == 0
        assert pb[0] == pa[0] + pa[1] and pb[1] == -pa[1]
        # Polarization identity verification on K8inv, K8, E13, E18, E25, PiA
        assert 2 * d['K8inv'] == root_Q[h]['n'] - root_Q[a]['n'] - root_Q[b]['n']
        assert 2 * d['K8'] == root_Q[h]['k8'] - root_Q[a]['k8'] - root_Q[b]['k8']
        assert 2 * d['E13_Phi8'] == root_Q[h]['n13'] - root_Q[a]['n13'] - root_Q[b]['n13']
        assert 2 * d['E18_Phi12'] == root_Q[h]['n18'] - root_Q[a]['n18'] - root_Q[b]['n18']
        assert 2 * d['E25_Phi18'] == root_Q[h]['n25'] - root_Q[a]['n25'] - root_Q[b]['n25']
        assert 2 * pa[0] == root_Q[h]['sa'][0] - root_Q[a]['sa'][0] - root_Q[b]['sa'][0]
        assert 2 * pa[1] == root_Q[h]['sa'][1] - root_Q[a]['sa'][1] - root_Q[b]['sa'][1]

        pt = pair_t(Q_Pit_tups, a, b)
        d['Pi_A'] = pa
        d['Pi_B'] = pb
        d['Pi_t'] = pt
        for m in (1, 7, 11, 13):
            val_m = t_eval_mp(pt, m)
            d[f'Pi_m{m}'] = val_m
            d[f'Pi_m{m}_divk'] = val_m / kap_mp_70[m]
        pair_B[(a, b)] = d

    return dict(
        ord_name=ord_name,
        Q=dict(K8inv=Q_K8inv, chain=Q_chain, K8=Q_K8, PiA=Q_PiA, PiB=Q_PiB, Pit=Q_Pit,
               E13=Q_E13_Phi8, E18=Q_E18_Phi12, E25=Q_E25_Phi18, E9_4=Q_E9_Phi5),
        FM=FM,
        kap_mp=kap_mp_70,
        root_Q=root_Q,
        pair_B=pair_B,
    )

say("\nBuilding exact pocket and modem operators for standard and bipartite orders...")
OPS = {nm: build_order_operators(nm) for nm in ('standard', 'bipartite')}
say(f"  Built & verified exact operators (polarization identity, sum_m Pi_m/kappa_m == K8^-1, denoms 1711, 73, 13, 7, 5) in {time.time() - T0:.1f}s")

# ==============================================================================
# PART 0B: Exact Algebraic Root/Leg Census & Triangle Value Census
# ==============================================================================
say("\n" + "=" * 95)
say("PART 0: Exact E38 Pocket & Mercator Leg Census across Labels")
say("=" * 95)

# Tick label sets by colour (3 colours for Q, d^c, u^c)
def qset(kind, charge, c, opp=False):
    if opp:
        rs = [neg(r) for r in ROOTS if TL[r].kind == kind and TL[r].charge == charge and ckey(r) == c]
    else:
        rs = [r for r in ROOTS if TL[r].kind == kind and TL[r].charge == charge and ckey(r) == c]
    return sorted(rs, key=lambda r: [IDX[p] for p in places(r)])

QUc = [qset('Q', Fr(2, 3), c) for c in COLS3]
UCc = [qset('ubar(u)', Fr(2, 3), c, opp=True) for c in COLS3]
QDc = [qset('Q', Fr(-1, 3), c) for c in COLS3]
DCc = [qset('dbar', Fr(-1, 3), c, opp=True) for c in COLS3]
assert QUc[0] == QU and UCc[0] == UC and QDc[0] == QD and DCc[0] == DC

# Older labels sets (copies 1..4) for e, d (all 3 colours), u (all 3 colours)
Lo_old = {'e': [], 'd': [], 'u': []}
Ro_old = {'e': [], 'd': [], 'u': []}
for r in ROOTS:
    l = OL[r]
    if l.generation is None or l.generation < 0:
        continue
    if l.kind in Lo_old:
        Lo_old[l.kind].append(r)
    if l.kind.endswith('^c') and l.kind[:-2] in Ro_old:
        Ro_old[l.kind[:-2]].append(r)
colw = lambda l: l.colour if isinstance(l.colour, tuple) else (0, 0)
Eo_4 = sorted(Lo_old['e'], key=lambda r: OL[r].generation)
ECo_4 = sorted(Ro_old['e'], key=lambda r: OL[r].generation)
dcols_old = sorted({colw(OL[r]) for r in Lo_old['d']})
ucols_old = sorted({colw(OL[r]) for r in Lo_old['u']})
assert dcols_old == ucols_old
Do_4 = [sorted([r for r in Lo_old['d'] if colw(OL[r]) == c], key=lambda r: OL[r].generation) for c in dcols_old]
Uo_4 = [sorted([r for r in Lo_old['u'] if colw(OL[r]) == c], key=lambda r: OL[r].generation) for c in ucols_old]

def partner_old(left_list, right_pool):
    out = []
    for g in (1, 2, 3, 4):
        cand = [b for b in right_pool if OL[b].generation == g and any(neg(add(a, b)) in R_SET for a in left_list)]
        assert len(cand) == 1, (g, len(cand))
        out.append(cand[0])
    return out

DCo_4 = [partner_old(dl, Ro_old['d']) for dl in Do_4]
UCo_4 = [partner_old(ul, Ro_old['u']) for ul in Uo_4]
HJ_old = sorted({neg(add(a, b)) for a in Eo_4 for b in ECo_4 if neg(add(a, b)) in R_SET})
assert len(HJ_old) == 6
assert all(neg(add(a, b)) in set(HJ_old) for dl, dr in zip(Do_4, DCo_4) for a in dl for b in dr if inner(a, b) == -1)
# Check u+u^c joining roots are exact negatives of HJ_old
HJ_up_old = sorted({neg(add(a, b)) for ul, ur in zip(Uo_4, UCo_4) for a in ul for b in ur if inner(a, b) == -1})
assert set(HJ_up_old) == {neg(h) for h in HJ_old}
# Check diagonal entries in older 4 copies are always 0 (no root for copy i + copy i)
for i in range(4):
    assert inner(Eo_4[i], ECo_4[i]) != -1
    for c in range(3):
        assert inner(Do_4[c][i], DCo_4[c][i]) != -1
        assert inner(Uo_4[c][i], UCo_4[c][i]) != -1

# Print exact root/pair value census at E38
for ord_name in ('standard', 'bipartite'):
    op = OPS[ord_name]
    rq = op['root_Q']
    pb = op['pair_B']
    n_vals = sorted({rq[r]['n'] for r in R_LIST})
    k8_vals = sorted({rq[r]['k8'] for r in R_LIST})
    N38_vals = sorted({rq[r]['N38'] for r in R_LIST})
    say(f"\n  [{ord_name}] E38 root leg values over 240 roots:")
    say(f"    n(r) = <r, K8^-1 r> ({len(n_vals)} values): {[str(v) for v in n_vals]}")
    say(f"    <r, K8 r> ({len(k8_vals)} values): {[int(v) for v in k8_vals]}")
    say(f"    N_38(r) = (2-n)/n ({len(N38_vals)} values): {[str(v) for v in N38_vals]}")
    k8inv_tri = sorted({pb[(a, b)]['K8inv'] for a, b in PAIRS_M1})
    k8_tri = sorted({pb[(a, b)]['K8'] for a, b in PAIRS_M1})
    pia_tri = sorted({pb[(a, b)]['Pi_A'] for a, b in PAIRS_M1}, key=lambda v: float(phi_eval_mp(v)))
    say(f"    On 13,440 triangles (a+b+h=0):")
    say(f"      <a, K8^-1 b> ({len(k8inv_tri)} distinct rationals): min={k8inv_tri[0]}, max={k8inv_tri[-1]}")
    say(f"      <a, K8 b> ({len(k8_tri)} integers): {[int(v) for v in k8_tri]}")
    say(f"      <a, Pi_A b> ({len(pia_tri)} distinct Q(phi) values): {[phi_str(v) for v in pia_tri]}")

# ==============================================================================
# Helper: Catalog of pairings & Mercator weights W(a, b, L, R, t, f, h, op)
# ==============================================================================
# Notice:
#   For tick's labels, when calling W for lepton: (ten = e^c, five = L(-1)), so L = five, R = ten;
#                      for down/up: (ten = Q, five = d^c/u^c), so L = ten, R = five.
#   For older labels: L = row (e, d, u), R = col (e^c, d^c, u^c), ten/five = L/R.
def build_weight_catalog(ord_name):
    op = OPS[ord_name]
    rq = op['root_Q']
    pb = op['pair_B']

    # Helper to wrap exact values cleanly as (sympy_expr_or_Fr, mpmath_eval_fn_val)
    # Actually, for fast exact matrix arithmetic, we separate weights into:
    #   'QQ': exact Fraction!
    #   'Qphi': exact (Fr, Fr) in Q(phi)!
    #   'Qt': exact 4-tuple in Q[t]/<MIN_T> (and specific m in {1,7,11,13})!
    #   'rad': exact sympy expression (for sqrt(n/(2-n)), cos_K8inv, etc.) + 70-dps mpmath float!
    CAT = []

    # 1. Exact QQ bilinear operators
    for name, pkey in [
        ('base', None),
        ('K8inv', 'K8inv'),
        ('chain_ImK8inv', 'chain'),
        ('K8', 'K8'),
        ('K8mI', 'K8mI'),
        ('E13_Phi8', 'E13_Phi8'),
        ('E13_full', 'E13_full'),
        ('E18_Phi12', 'E18_Phi12'),
        ('E18_full', 'E18_full'),
        ('E25_Phi18', 'E25_Phi18'),
        ('E25_full', 'E25_full'),
        ('E9_Phi5', 'E9_Phi5'),
        ('E9_E3', 'E9_E3'),
        ('c8_asym', 'c8'),
        ('K8inv_c8_asym', 'K8inv_c8'),
    ]:
        if pkey is None:
            CAT.append((name, 'QQ', lambda a, b, L, Rr, t, f, h: Fr(1), 'bilinear'))
        else:
            CAT.append((name, 'QQ', lambda a, b, L, Rr, t, f, h, pk=pkey: pb[(a, b)][pk], 'bilinear'))

    # 2. Exact Q(phi) bilinear operators <a, Pi_A b>, <a, Pi_B b>
    CAT.append(('Pi_A', 'Qphi', lambda a, b, L, Rr, t, f, h: pb[(a, b)]['Pi_A'], 'bilinear'))
    CAT.append(('Pi_B', 'Qphi', lambda a, b, L, Rr, t, f, h: pb[(a, b)]['Pi_B'], 'bilinear'))

    # 3. Single-plane channels <a, Pi_m b> (m = 1, 7, 11, 13) & divided by kappa_m
    # Store as 'Qt' (polynomial in t) evaluated at each m, OR 'mp' 70 dps
    for m in (1, 7, 11, 13):
        CAT.append((f'Pi_m{m}', f'Qt_{m}', lambda a, b, L, Rr, t, f, h, m=m: (pb[(a, b)]['Pi_t'], m), 'bilinear'))
        CAT.append((f'Pi_m{m}_divk', f'mp_{m}', lambda a, b, L, Rr, t, f, h, m=m: pb[(a, b)][f'Pi_m{m}_divk'], 'bilinear'))

    # 4. Exact QQ leg & two-leg Mercator weights (n, 2-n, N38, 1/N38, 1/keff, k8)
    LEG_QQ = [
        ('n', lambda r: rq[r]['n']),
        ('chain_norm', lambda r: rq[r]['chain']),
        ('N38', lambda r: rq[r]['N38']),
        ('N38_inv', lambda r: rq[r]['N38_inv']),
        ('inv_keff', lambda r: rq[r]['inv_keff']),
        ('k8_norm', lambda r: rq[r]['k8']),
    ]
    for nm, fn in LEG_QQ:
        CAT.append((f'{nm}(L)', 'QQ', lambda a, b, L, Rr, t, f, h, fn=fn: fn(L), 'sep_leg'))
        CAT.append((f'{nm}(R)', 'QQ', lambda a, b, L, Rr, t, f, h, fn=fn: fn(Rr), 'sep_leg'))
        CAT.append((f'{nm}(ten)', 'QQ', lambda a, b, L, Rr, t, f, h, fn=fn: fn(t), 'sep_leg'))
        CAT.append((f'{nm}(five)', 'QQ', lambda a, b, L, Rr, t, f, h, fn=fn: fn(f), 'sep_leg'))
        CAT.append((f'{nm}(L)*{nm}(R)', 'QQ', lambda a, b, L, Rr, t, f, h, fn=fn: fn(L) * fn(Rr), 'sep_leg'))
        CAT.append((f'{nm}(L)/{nm}(R)', 'QQ', lambda a, b, L, Rr, t, f, h, fn=fn: fn(L) / fn(Rr), 'sep_leg'))
        CAT.append((f'{nm}(L)+{nm}(R)', 'QQ', lambda a, b, L, Rr, t, f, h, fn=fn: fn(L) + fn(Rr), 'nonsep_leg'))
        CAT.append((f'{nm}(L)-{nm}(R)', 'QQ', lambda a, b, L, Rr, t, f, h, fn=fn: fn(L) - fn(Rr), 'nonsep_leg'))
        CAT.append((f'{nm}(h)', 'QQ', lambda a, b, L, Rr, t, f, h, fn=fn: fn(h), 'h_only'))

    # 5. Radical Mercator leg weights: exp(+phi_38(r)) = sqrt(n/(2-n)), exp(-phi_38(r)) = sqrt((2-n)/n)
    #    and cosh/sinh of phi_38(L) - phi_38(R), and pocket/chain/K8/Pi_A cosines
    def mp_frac(q):
        return mp.mpf(q.numerator) / mp.mpf(q.denominator)

    def exp_pphi_mp(r):
        return mp.sqrt(mp_frac(rq[r]['N38_inv']))

    def exp_mphi_mp(r):
        return mp.sqrt(mp_frac(rq[r]['N38']))

    CAT.append(('exp(+phi38(L))', 'mp', lambda a, b, L, Rr, t, f, h: exp_pphi_mp(L), 'sep_leg'))
    CAT.append(('exp(+phi38(R))', 'mp', lambda a, b, L, Rr, t, f, h: exp_pphi_mp(Rr), 'sep_leg'))
    CAT.append(('exp(-phi38(L))', 'mp', lambda a, b, L, Rr, t, f, h: exp_mphi_mp(L), 'sep_leg'))
    CAT.append(('exp(-phi38(R))', 'mp', lambda a, b, L, Rr, t, f, h: exp_mphi_mp(Rr), 'sep_leg'))
    CAT.append(('exp(+phi38(L)+phi38(R))', 'mp', lambda a, b, L, Rr, t, f, h: exp_pphi_mp(L) * exp_pphi_mp(Rr), 'sep_leg'))
    CAT.append(('exp(-phi38(L)-phi38(R))', 'mp', lambda a, b, L, Rr, t, f, h: exp_mphi_mp(L) * exp_mphi_mp(Rr), 'sep_leg'))
    CAT.append(('exp(+phi38(L)-phi38(R))', 'mp', lambda a, b, L, Rr, t, f, h: exp_pphi_mp(L) * exp_mphi_mp(Rr), 'sep_leg'))
    CAT.append(('cosh(phi38(L)-phi38(R))', 'mp', lambda a, b, L, Rr, t, f, h: (exp_pphi_mp(L)*exp_mphi_mp(Rr) + exp_mphi_mp(L)*exp_pphi_mp(Rr)) / 2, 'nonsep_leg'))
    CAT.append(('sinh(phi38(L)-phi38(R))', 'mp', lambda a, b, L, Rr, t, f, h: (exp_pphi_mp(L)*exp_mphi_mp(Rr) - exp_mphi_mp(L)*exp_pphi_mp(Rr)) / 2, 'nonsep_leg'))
    CAT.append(('exp(+phi38(h))', 'mp', lambda a, b, L, Rr, t, f, h: exp_pphi_mp(h), 'h_only'))
    CAT.append(('exp(-phi38(h))', 'mp', lambda a, b, L, Rr, t, f, h: exp_mphi_mp(h), 'h_only'))

    # Normalized cosines
    CAT.append(('cos_K8inv', 'mp', lambda a, b, L, Rr, t, f, h: mp_frac(pb[(a, b)]['K8inv']) / mp.sqrt(mp_frac(rq[a]['n'] * rq[b]['n'])), 'cos_bilinear'))
    CAT.append(('cos_chain', 'mp', lambda a, b, L, Rr, t, f, h: mp_frac(pb[(a, b)]['chain']) / mp.sqrt(mp_frac(rq[a]['chain'] * rq[b]['chain'])), 'cos_bilinear'))
    CAT.append(('cos_K8', 'mp', lambda a, b, L, Rr, t, f, h: mp_frac(pb[(a, b)]['K8']) / mp.sqrt(mp_frac(rq[a]['k8'] * rq[b]['k8'])), 'cos_bilinear'))
    CAT.append(('cos_PiA', 'mp', lambda a, b, L, Rr, t, f, h: phi_eval_mp(pb[(a, b)]['Pi_A']) / mp.sqrt(phi_eval_mp(rq[a]['sa']) * phi_eval_mp(rq[b]['sa'])), 'cos_bilinear'))
    CAT.append(('cos_PiB', 'mp', lambda a, b, L, Rr, t, f, h: phi_eval_mp(pb[(a, b)]['Pi_B']) / mp.sqrt(phi_eval_mp(rq[a]['sb']) * phi_eval_mp(rq[b]['sb'])), 'cos_bilinear'))

    # 6. Hybrid bilinear x Mercator leg weights
    CAT.append(('K8inv*N38(L)', 'QQ', lambda a, b, L, Rr, t, f, h: pb[(a, b)]['K8inv'] * rq[L]['N38'], 'hybrid'))
    CAT.append(('K8inv*N38(R)', 'QQ', lambda a, b, L, Rr, t, f, h: pb[(a, b)]['K8inv'] * rq[Rr]['N38'], 'hybrid'))
    CAT.append(('K8inv*N38(ten)', 'QQ', lambda a, b, L, Rr, t, f, h: pb[(a, b)]['K8inv'] * rq[t]['N38'], 'hybrid'))
    CAT.append(('K8inv*N38(five)', 'QQ', lambda a, b, L, Rr, t, f, h: pb[(a, b)]['K8inv'] * rq[f]['N38'], 'hybrid'))
    CAT.append(('K8inv*N38(h)', 'QQ', lambda a, b, L, Rr, t, f, h: pb[(a, b)]['K8inv'] * rq[h]['N38'], 'hybrid'))
    CAT.append(('K8inv*invk(L)', 'QQ', lambda a, b, L, Rr, t, f, h: pb[(a, b)]['K8inv'] * rq[L]['inv_keff'], 'hybrid'))
    CAT.append(('K8inv*invk(R)', 'QQ', lambda a, b, L, Rr, t, f, h: pb[(a, b)]['K8inv'] * rq[Rr]['inv_keff'], 'hybrid'))
    CAT.append(('K8inv*exp(+phi38(L))', 'mp', lambda a, b, L, Rr, t, f, h: mp_frac(pb[(a, b)]['K8inv']) * exp_pphi_mp(L), 'hybrid'))
    CAT.append(('K8inv*exp(-phi38(L))', 'mp', lambda a, b, L, Rr, t, f, h: mp_frac(pb[(a, b)]['K8inv']) * exp_mphi_mp(L), 'hybrid'))
    CAT.append(('K8inv*exp(+phi38(R))', 'mp', lambda a, b, L, Rr, t, f, h: mp_frac(pb[(a, b)]['K8inv']) * exp_pphi_mp(Rr), 'hybrid'))
    CAT.append(('K8inv*exp(-phi38(R))', 'mp', lambda a, b, L, Rr, t, f, h: mp_frac(pb[(a, b)]['K8inv']) * exp_mphi_mp(Rr), 'hybrid'))
    CAT.append(('K8*N38(L)', 'QQ', lambda a, b, L, Rr, t, f, h: pb[(a, b)]['K8'] * rq[L]['N38'], 'hybrid'))
    CAT.append(('K8*exp(+phi38(L))', 'mp', lambda a, b, L, Rr, t, f, h: mp_frac(pb[(a, b)]['K8']) * exp_pphi_mp(L), 'hybrid'))
    CAT.append(('K8*exp(-phi38(L))', 'mp', lambda a, b, L, Rr, t, f, h: mp_frac(pb[(a, b)]['K8']) * exp_mphi_mp(L), 'hybrid'))
    CAT.append(('PiA*exp(+phi38(L))', 'mp', lambda a, b, L, Rr, t, f, h: phi_eval_mp(pb[(a, b)]['Pi_A']) * exp_pphi_mp(L), 'hybrid'))
    CAT.append(('PiA*exp(-phi38(L))', 'mp', lambda a, b, L, Rr, t, f, h: phi_eval_mp(pb[(a, b)]['Pi_A']) * exp_mphi_mp(L), 'hybrid'))
    CAT.append(('PiB*exp(+phi38(L))', 'mp', lambda a, b, L, Rr, t, f, h: phi_eval_mp(pb[(a, b)]['Pi_B']) * exp_pphi_mp(L), 'hybrid'))
    CAT.append(('PiB*exp(-phi38(L))', 'mp', lambda a, b, L, Rr, t, f, h: phi_eval_mp(pb[(a, b)]['Pi_B']) * exp_mphi_mp(L), 'hybrid'))

    return CAT

# ==============================================================================
# Exact matrix spectrum helpers (QQ, Qphi, Qt, mpmath 70 dps)
# ==============================================================================
def exact_spec_3xN_QQ(M_fr):
    """M_fr: list of lists of Fr (3 x nc). Compute exact c1, c2, c3 of G = M M^T and 70-dps singular values."""
    nr = len(M_fr)
    nc = len(M_fr[0])
    assert nr == 3
    G = [[sum(M_fr[i][k] * M_fr[j][k] for k in range(nc)) for j in range(3)] for i in range(3)]
    c1 = G[0][0] + G[1][1] + G[2][2]
    c2 = (G[0][0]*G[1][1] - G[0][1]*G[1][0]) + (G[0][0]*G[2][2] - G[0][2]*G[2][0]) + (G[1][1]*G[2][2] - G[1][2]*G[2][1])
    c3 = (G[0][0]*(G[1][1]*G[2][2] - G[1][2]*G[2][1])
        - G[0][1]*(G[1][0]*G[2][2] - G[1][2]*G[2][0])
        + G[0][2]*(G[1][0]*G[2][1] - G[1][1]*G[2][0]))
    det_M = None
    if nc == 3:
        det_M = (M_fr[0][0]*(M_fr[1][1]*M_fr[2][2] - M_fr[1][2]*M_fr[2][1])
               - M_fr[0][1]*(M_fr[1][0]*M_fr[2][2] - M_fr[1][2]*M_fr[2][0])
               + M_fr[0][2]*(M_fr[1][0]*M_fr[2][1] - M_fr[1][1]*M_fr[2][0]))
        assert det_M * det_M == c3
    rank = 3 if c3 != 0 else (2 if c2 != 0 else (1 if c1 != 0 else 0))
    # 70-dps eigenvalues of G via mpmath
    G_mp = mp.matrix([[mp.mpf(G[i][j].numerator)/mp.mpf(G[i][j].denominator) for j in range(3)] for i in range(3)])
    evals = sorted([max(mp.mpf(0), mp.re(v)) for v in mp.eigsy(G_mp, eigvals_only=True)])
    svs = [mp.sqrt(v) for v in evals]
    return dict(c1=c1, c2=c2, c3=c3, det_M=det_M, rank=rank, svs=svs, G=G)

def phi_add(u, v): return (u[0] + v[0], u[1] + v[1])
def phi_sub(u, v): return (u[0] - v[0], u[1] - v[1])
def phi_mul(u, v):
    # (a + b phi)(c + d phi) = ac + (ad+bc) phi + bd (phi + 1) = (ac + bd) + (ad + bc + bd) phi
    return (u[0]*v[0] + u[1]*v[1], u[0]*v[1] + u[1]*v[0] + u[1]*v[1])

def exact_spec_3xN_Qphi(M_phi):
    """M_phi: 3 x nc of (Fr, Fr) in Q(phi)."""
    nc = len(M_phi[0])
    z = (Fr(0), Fr(0))
    G = [[z]*3 for _ in range(3)]
    for i in range(3):
        for j in range(3):
            s = z
            for k in range(nc):
                s = phi_add(s, phi_mul(M_phi[i][k], M_phi[j][k]))
            G[i][j] = s
    c1 = phi_add(phi_add(G[0][0], G[1][1]), G[2][2])
    m01 = phi_sub(phi_mul(G[0][0], G[1][1]), phi_mul(G[0][1], G[1][0]))
    m02 = phi_sub(phi_mul(G[0][0], G[2][2]), phi_mul(G[0][2], G[2][0]))
    m12 = phi_sub(phi_mul(G[1][1], G[2][2]), phi_mul(G[1][2], G[2][1]))
    c2 = phi_add(phi_add(m01, m02), m12)
    t0 = phi_mul(G[0][0], m12)
    t1 = phi_mul(G[0][1], phi_sub(phi_mul(G[1][0], G[2][2]), phi_mul(G[1][2], G[2][0])))
    t2 = phi_mul(G[0][2], phi_sub(phi_mul(G[1][0], G[2][1]), phi_mul(G[1][1], G[2][0])))
    c3 = phi_add(phi_sub(t0, t1), t2)
    det_M = None
    if nc == 3:
        d0 = phi_mul(M_phi[0][0], phi_sub(phi_mul(M_phi[1][1], M_phi[2][2]), phi_mul(M_phi[1][2], M_phi[2][1])))
        d1 = phi_mul(M_phi[0][1], phi_sub(phi_mul(M_phi[1][0], M_phi[2][2]), phi_mul(M_phi[1][2], M_phi[2][0])))
        d2 = phi_mul(M_phi[0][2], phi_sub(phi_mul(M_phi[1][0], M_phi[2][1]), phi_mul(M_phi[1][1], M_phi[2][0])))
        det_M = phi_add(phi_sub(d0, d1), d2)
        assert phi_mul(det_M, det_M) == c3
    rank = 3 if c3 != z else (2 if c2 != z else (1 if c1 != z else 0))
    G_mp = mp.matrix([[phi_eval_mp(G[i][j]) for j in range(3)] for i in range(3)])
    evals = sorted([max(mp.mpf(0), mp.re(v)) for v in mp.eigsy(G_mp, eigvals_only=True)])
    svs = [mp.sqrt(v) for v in evals]
    return dict(c1=c1, c2=c2, c3=c3, det_M=det_M, rank=rank, svs=svs, G=G)

# Q[t]/<t^4 + t^3 - 4t^2 - 4t + 1> arithmetic
def t_add(u, v): return tuple(u[i] + v[i] for i in range(4))
def t_sub(u, v): return tuple(u[i] - v[i] for i in range(4))
def t_mul(u, v):
    # t^4 = -t^3 + 4t^2 + 4t - 1
    p = [Fr(0)] * 7
    for i in range(4):
        if u[i]:
            for j in range(4):
                p[i + j] += u[i] * v[j]
    for deg in range(6, 3, -1):
        c = p[deg]
        if c:
            p[deg - 4] += -c
            p[deg - 3] += 4 * c
            p[deg - 2] += 4 * c
            p[deg - 1] += -c
    return tuple(p[:4])

def exact_spec_3xN_Qt(M_t, m):
    """M_t: 3 x nc of 4-tuples in Q[t]/<MIN_T>, evaluated at Coxeter exponent m in {1,7,11,13}."""
    nc = len(M_t[0])
    z = (Fr(0), Fr(0), Fr(0), Fr(0))
    G = [[z]*3 for _ in range(3)]
    for i in range(3):
        for j in range(3):
            s = z
            for k in range(nc):
                s = t_add(s, t_mul(M_t[i][k], M_t[j][k]))
            G[i][j] = s
    c1 = t_add(t_add(G[0][0], G[1][1]), G[2][2])
    m01 = t_sub(t_mul(G[0][0], G[1][1]), t_mul(G[0][1], G[1][0]))
    m02 = t_sub(t_mul(G[0][0], G[2][2]), t_mul(G[0][2], G[2][0]))
    m12 = t_sub(t_mul(G[1][1], G[2][2]), t_mul(G[1][2], G[2][1]))
    c2 = t_add(t_add(m01, m02), m12)
    t0 = t_mul(G[0][0], m12)
    t1 = t_mul(G[0][1], t_sub(t_mul(G[1][0], G[2][2]), t_mul(G[1][2], G[2][0])))
    t2 = t_mul(G[0][2], t_sub(t_mul(G[1][0], G[2][1]), t_mul(G[1][1], G[2][0])))
    c3 = t_add(t_sub(t0, t1), t2)
    det_M = None
    if nc == 3:
        d0 = t_mul(M_t[0][0], t_sub(t_mul(M_t[1][1], M_t[2][2]), t_mul(M_t[1][2], M_t[2][1])))
        d1 = t_mul(M_t[0][1], t_sub(t_mul(M_t[1][0], M_t[2][2]), t_mul(M_t[1][2], M_t[2][0])))
        d2 = t_mul(M_t[0][2], t_sub(t_mul(M_t[1][0], M_t[2][1]), t_mul(M_t[1][1], M_t[2][0])))
        det_M = t_add(t_sub(d0, d1), d2)
        assert t_mul(det_M, det_M) == c3
    rank = 3 if c3 != z else (2 if c2 != z else (1 if c1 != z else 0))
    G_mp = mp.matrix([[t_eval_mp(G[i][j], m) for j in range(3)] for i in range(3)])
    evals = sorted([max(mp.mpf(0), mp.re(v)) for v in mp.eigsy(G_mp, eigvals_only=True)])
    svs = [mp.sqrt(v) for v in evals]
    return dict(c1=c1, c2=c2, c3=c3, det_M=det_M, rank=rank, svs=svs, G=G)

def hermitian_evals_mp(G):
    nr = G.rows
    is_real = all(mp.im(G[i, j]) == 0 for i in range(nr) for j in range(i + 1, nr))
    if is_real:
        Gr = mp.matrix([[mp.re(G[i, j]) for j in range(nr)] for i in range(nr)])
        vals = mp.eigsy(Gr, eigvals_only=True)
    else:
        vals = mp.eighe(G, eigvals_only=True)
    return sorted([max(mp.mpf(0), mp.re(v)) for v in vals])

def spec_mp(M_mp):
    """M_mp: nr x nc mpmath matrix (real or complex). Computes G = M M^H eigenvalues at 70 dps."""
    nr, nc = M_mp.rows, M_mp.cols
    G = M_mp * M_mp.H
    # Force exact Hermiticity
    for i in range(nr):
        G[i, i] = mp.re(G[i, i])
        for j in range(i + 1, nr):
            v = (G[i, j] + mp.conj(G[j, i])) / 2
            G[i, j] = v
            G[j, i] = mp.conj(v)
    evals = hermitian_evals_mp(G)
    svs = [mp.sqrt(v) for v in evals]
    tol = mp.mpf(10)**(-25) * (svs[-1] if svs[-1] > 0 else mp.mpf(1))
    rank = sum(1 for s in svs if s > tol)
    if nr == nc:
        if nr == 3:
            m = M_mp
            d3 = (m[0, 0] * (m[1, 1] * m[2, 2] - m[1, 2] * m[2, 1])
                  - m[0, 1] * (m[1, 0] * m[2, 2] - m[1, 2] * m[2, 0])
                  + m[0, 2] * (m[1, 0] * m[2, 1] - m[1, 1] * m[2, 0]))
            det_val = abs(d3)
        else:
            try:
                det_val = abs(mp.det(M_mp.copy()))
            except TypeError:
                det_val = mp.mpf(0)
        if det_val <= mp.mpf(10)**(-50) * (svs[-1]**nr if svs[-1] > 0 else mp.mpf(1)):
            rank = min(rank, nr - 1)
    return dict(rank=rank, svs=svs, G=G)

def trace_spec_mp(M_list_mp):
    """Colour trace G = sum_c M_c M_c^H."""
    nr = M_list_mp[0].rows
    G = mp.zeros(nr, nr)
    for M in M_list_mp:
        G += M * M.H
    for i in range(nr):
        G[i, i] = mp.re(G[i, i])
        for j in range(i + 1, nr):
            v = (G[i, j] + mp.conj(G[j, i])) / 2
            G[i, j] = v
            G[j, i] = mp.conj(v)
    evals = hermitian_evals_mp(G)
    svs = [mp.sqrt(v) for v in evals]
    tol = mp.mpf(10)**(-25) * (svs[-1] if svs[-1] > 0 else mp.mpf(1))
    rank = sum(1 for s in svs if s > tol)
    return dict(rank=rank, svs=svs, G=G)

def to_mp_matrix(M_raw, ftype):
    nr = len(M_raw)
    nc = len(M_raw[0])
    out = mp.zeros(nr, nc)
    for i in range(nr):
        for j in range(nc):
            v = M_raw[i][j]
            if ftype == 'QQ':
                out[i, j] = mp.mpf(v.numerator) / mp.mpf(v.denominator)
            elif ftype == 'Qphi':
                out[i, j] = phi_eval_mp(v)
            elif ftype.startswith('Qt_'):
                m = int(ftype.split('_')[1])
                out[i, j] = t_eval_mp(v, m)
            else:
                out[i, j] = mp.mpf(v)
    return out

def eval_spec_3xN(M_raw, ftype):
    if ftype == 'QQ':
        return exact_spec_3xN_QQ(M_raw)
    if ftype == 'Qphi':
        return exact_spec_3xN_Qphi(M_raw)
    if ftype.startswith('Qt_'):
        m = int(ftype.split('_')[1])
        return exact_spec_3xN_Qt(M_raw, m)
    return spec_mp(to_mp_matrix(M_raw, ftype))

def sv_ratios(svs, rank=None):
    if rank is not None and rank < 3:
        return None
    if len(svs) != 3 or svs[-1] <= 0 or svs[0] <= mp.mpf(10)**(-25) * svs[-1]:
        return None
    return (float(svs[1] / svs[0]), float(svs[2] / svs[1]), float(svs[2] / svs[0]))

def sv_ratios_any(svs):
    ref = svs[-1] if svs and svs[-1] > 0 else mp.mpf(1)
    nz = [s for s in svs if s > mp.mpf(10)**(-25) * ref]
    if len(nz) < 2:
        return None
    return tuple(float(nz[i+1]/nz[i]) for i in range(len(nz)-1)) + (float(nz[-1]/nz[0]),)

# ==============================================================================
# PART 1: PLAIN 5-2 (NO MIRRORS) — Tick's five places
# ==============================================================================
say("\n" + "=" * 95)
say("PART 1: PLAIN 5-2 (NO MIRRORS) — Tick's five places, all 10 joining pairs P")
say("=" * 95)

# Verify plain 5-2 tables for all 10 pairs P = (p1, p2)
# For P, P^c has 3 places k1 < k2 < k3; pairs inside P^c are 3 pairs.
# Up: rows = QUc[c] at P^c (3 roots), cols = UCc[c] at P^c (3 roots). Joining roots = LB0[pair inside P^c].
# Down strict: rows = QDc[c] at P^c (3 roots), cols = DCc[c] on pairs inside P^c (3 roots). Joining root = L0[P] (conj of LB0[P]).
# Down wide: cols = pairs inside P^c PLUS pair P itself (4 roots).
# Lepton strict/wide: rows = EC at P^c (3 roots), cols = LM on pairs inside P^c (+ P for wide).
# Note: for lepton, L root = LM col, R root = EC row!
def build_plain52_data(P):
    Pc = [p for p in PN if p not in P]
    Pc_pairs = [tuple(c) for c in itertools.combinations(Pc, 2)]
    # Check Up
    def get_by_places(pool, target_places_list):
        out = []
        for pl in target_places_list:
            cand = [r for r in pool if tuple(places(r)) == (pl if isinstance(pl, tuple) else (pl,))]
            assert len(cand) == 1
            out.append(cand[0])
        return out

    ec_3 = get_by_places(EC, Pc)
    lm_3 = get_by_places(LM, Pc_pairs)
    lm_4 = lm_3 + get_by_places(LM, [P])

    qu_3 = [get_by_places(QUc[c], Pc) for c in range(3)]
    uc_3 = [get_by_places(UCc[c], Pc) for c in range(3)]
    qd_3 = [get_by_places(QDc[c], Pc) for c in range(3)]
    dc_3 = [get_by_places(DCc[c], Pc_pairs) for c in range(3)]
    dc_4 = [dc_3[c] + get_by_places(DCc[c], [P]) for c in range(3)]

    def make_tri_entries(rows, cols, is_lep, allowed_H):
        entries = []
        for i, a in enumerate(rows):
            for j, b in enumerate(cols):
                if inner(a, b) == -1:
                    h = neg(add(a, b))
                    if h in allowed_H:
                        sgn = eps(a, b) * sgm(eps, h)
                        L_r, R_r = (b, a) if is_lep else (a, b)
                        entries.append((i, j, sgn, a, b, L_r, R_r, a, b, h))
        return entries

    H_up = {LB0[pr] for pr in Pc_pairs}
    H_dn_strict = {L0[P]}
    H_dn_wide = {L0[P]} | {L0[pr] for pr in Pc_pairs}
    return dict(
        P=P, Pstr=''.join(P), Pc=Pc, Pc_pairs=Pc_pairs,
        up=[make_tri_entries(qu_3[c], uc_3[c], False, H_up) for c in range(3)],
        dn_strict=[make_tri_entries(qd_3[c], dc_3[c], False, H_dn_strict) for c in range(3)],
        dn_wide=[make_tri_entries(qd_3[c], dc_4[c], False, H_dn_wide) for c in range(3)],
        lep_strict=make_tri_entries(ec_3, lm_3, True, H_dn_strict),
        lep_wide=make_tri_entries(ec_3, lm_4, True, H_dn_wide),
    )

PLAIN52 = {P: build_plain52_data(P) for P in PAIRS}

def eval_plain_mat(entries, nr, nc, ftype, W_fn):
    zero_val = Fr(0) if ftype == 'QQ' else ((Fr(0), Fr(0)) if ftype == 'Qphi' else ((Fr(0), Fr(0), Fr(0), Fr(0)) if ftype.startswith('Qt_') else mp.mpf(0)))
    M = [[zero_val for _ in range(nc)] for _ in range(nr)]
    for (i, j, sgn, a, b, L_r, R_r, ten_r, five_r, h) in entries:
        w = W_fn(a, b, L_r, R_r, ten_r, five_r, h)
        if ftype == 'QQ':
            M[i][j] += sgn * w
        elif ftype == 'Qphi':
            M[i][j] = phi_add(M[i][j], (sgn * w[0], sgn * w[1]))
        elif ftype.startswith('Qt_'):
            wt = w[0]
            M[i][j] = t_add(M[i][j], tuple(sgn * c for c in wt))
        else:
            M[i][j] += sgn * w
    return M

ALL_UNIT_SPECTRA = []  # Collect all unit-amount rank-3 spectra for Part 4 (GUIDE LAST)

PLAIN52_SUMMARY = {}
for ord_name in ('standard', 'bipartite'):
    say(f"\n--- Plain 5-2 Order: {ord_name} ---")
    CAT = build_weight_catalog(ord_name)
    ord_summary = {}

    for (wname, ftype, W_fn, wclass) in CAT:
        up_r3_c0 = 0
        up_r3_all3 = 0
        up_r3_trace = 0
        lep_eq_dn_strict = 0
        lep_eq_dn_wide = 0
        lep_c_dn_strict = 0
        max_up_ratio = 0.0
        max_dn_ratio = 0.0
        max_lep_ratio = 0.0
        p4X_rec = None
        all_up_sv_sets = []
        all_dn_sv_sets = []
        all_lep_sv_sets = []

        for P in PAIRS:
            pd = PLAIN52[P]
            # Up: 3 colours + trace
            U_mats = [eval_plain_mat(pd['up'][c], 3, 3, ftype, W_fn) for c in range(3)]
            U_specs = [eval_spec_3xN(U_mats[c], ftype) for c in range(3)]
            U_tr = trace_spec_mp([to_mp_matrix(M, ftype) for M in U_mats])

            # Down strict & wide
            Ds_mats = [eval_plain_mat(pd['dn_strict'][c], 3, 3, ftype, W_fn) for c in range(3)]
            Ds_specs = [eval_spec_3xN(Ds_mats[c], ftype) for c in range(3)]
            Ds_tr = trace_spec_mp([to_mp_matrix(M, ftype) for M in Ds_mats])

            Dw_mats = [eval_plain_mat(pd['dn_wide'][c], 3, 4, ftype, W_fn) for c in range(3)]
            Dw_tr = trace_spec_mp([to_mp_matrix(M, ftype) for M in Dw_mats])

            # Lepton strict & wide
            Ls_mat = eval_plain_mat(pd['lep_strict'], 3, 3, ftype, W_fn)
            Ls_spec = eval_spec_3xN(Ls_mat, ftype)
            Lw_mat = eval_plain_mat(pd['lep_wide'], 3, 4, ftype, W_fn)
            Lw_spec = eval_spec_3xN(Lw_mat, ftype)

            if U_specs[0]['rank'] == 3:
                up_r3_c0 += 1
            if all(sp_['rank'] == 3 for sp_ in U_specs):
                up_r3_all3 += 1
            if U_tr['rank'] == 3:
                up_r3_trace += 1

            # Check lepton == down (against col 0 or trace/sqrt(3) or trace)
            l_s = Ls_spec['svs']
            d_s0 = Ds_specs[0]['svs']
            d_tr_s = Ds_tr['svs']
            if all(abs(l_s[i] - d_s0[i]) < mp.mpf(10)**(-25) * max(l_s[-1], d_s0[-1], mp.mpf(1)) for i in range(3)) or all(abs(l_s[i] - d_tr_s[i]) < mp.mpf(10)**(-25) * max(l_s[-1], d_tr_s[-1], mp.mpf(1)) for i in range(3)):
                lep_eq_dn_strict += 1
            l_w = Lw_spec['svs']
            d_tr_w = Dw_tr['svs']
            if all(abs(l_w[i] - d_tr_w[i]) < mp.mpf(10)**(-25) * max(l_w[-1], d_tr_w[-1], mp.mpf(1)) for i in range(3)):
                lep_eq_dn_wide += 1
            # Check proportionality l_s = c * d_tr_s
            if d_tr_s[0] > mp.mpf(10)**(-25) * max(d_tr_s[-1], mp.mpf(1)) and l_s[0] > mp.mpf(10)**(-25) * max(l_s[-1], mp.mpf(1)):
                rats = [l_s[i] / d_tr_s[i] for i in range(3)]
                if all(abs(rats[i] - rats[0]) < mp.mpf(10)**(-25) * rats[0] for i in range(3)):
                    lep_c_dn_strict += 1

            # Track ratios and store unit-amount spectra for Part 4
            for c_idx, usp in enumerate(U_specs):
                rt = sv_ratios(usp['svs'], usp['rank'])
                if rt:
                    max_up_ratio = max(max_up_ratio, rt[2])
                    ALL_UNIT_SPECTRA.append(('plain52_up_col', ord_name, wname, f'{pd["Pstr"]}_c{c_idx}', [float(v) for v in usp['svs']], rt))
            rt_ut = sv_ratios(U_tr['svs'], U_tr['rank'])
            if rt_ut:
                max_up_ratio = max(max_up_ratio, rt_ut[2])
                ALL_UNIT_SPECTRA.append(('plain52_up_trace', ord_name, wname, pd['Pstr'], [float(v) for v in U_tr['svs']], rt_ut))
            all_up_sv_sets.append(tuple(round(float(v), 8) for v in U_specs[0]['svs']))

            for c_idx, dsp in enumerate(Ds_specs):
                rt = sv_ratios(dsp['svs'], dsp['rank'])
                if rt:
                    max_dn_ratio = max(max_dn_ratio, rt[2])
            rt_dt = sv_ratios(Ds_tr['svs'], Ds_tr['rank'])
            if rt_dt:
                max_dn_ratio = max(max_dn_ratio, rt_dt[2])
                ALL_UNIT_SPECTRA.append(('plain52_dn_strict_trace', ord_name, wname, pd['Pstr'], [float(v) for v in Ds_tr['svs']], rt_dt))
            rt_dwt = sv_ratios(Dw_tr['svs'], Dw_tr['rank'])
            if rt_dwt:
                max_dn_ratio = max(max_dn_ratio, rt_dwt[2])
                ALL_UNIT_SPECTRA.append(('plain52_dn_wide_trace', ord_name, wname, pd['Pstr'], [float(v) for v in Dw_tr['svs']], rt_dwt))
            all_dn_sv_sets.append(tuple(round(float(v), 8) for v in Ds_tr['svs']))

            rt_ls = sv_ratios(l_s, Ls_spec['rank'])
            if rt_ls:
                max_lep_ratio = max(max_lep_ratio, rt_ls[2])
                ALL_UNIT_SPECTRA.append(('plain52_lep_strict', ord_name, wname, pd['Pstr'], [float(v) for v in l_s], rt_ls))
            rt_lw = sv_ratios(l_w, Lw_spec['rank'])
            if rt_lw:
                max_lep_ratio = max(max_lep_ratio, rt_lw[2])
                ALL_UNIT_SPECTRA.append(('plain52_lep_wide', ord_name, wname, pd['Pstr'], [float(v) for v in l_w], rt_lw))
            all_lep_sv_sets.append(tuple(round(float(v), 8) for v in l_s))

            if P == ('4', 'X'):
                p4X_rec = dict(
                    U_c0_rank=U_specs[0]['rank'], U_c0_det=str(U_specs[0].get('det_M')),
                    U_c_ranks=[sp_['rank'] for sp_ in U_specs],
                    U_c0_svs=[float(v) for v in U_specs[0]['svs']],
                    U_tr_svs=[float(v) for v in U_tr['svs']],
                    Ds_c0_svs=[float(v) for v in Ds_specs[0]['svs']],
                    Ds_tr_svs=[float(v) for v in Ds_tr['svs']],
                    Dw_tr_svs=[float(v) for v in Dw_tr['svs']],
                    Ls_svs=[float(v) for v in l_s],
                    Lw_svs=[float(v) for v in l_w],
                )

        ord_summary[wname] = dict(
            wclass=wclass, ftype=ftype,
            up_r3_c0=up_r3_c0, up_r3_all3=up_r3_all3, up_r3_trace=up_r3_trace,
            lep_eq_dn_strict=lep_eq_dn_strict, lep_eq_dn_wide=lep_eq_dn_wide, lep_c_dn_strict=lep_c_dn_strict,
            max_up_ratio=max_up_ratio, max_dn_ratio=max_dn_ratio, max_lep_ratio=max_lep_ratio,
            p4X=p4X_rec,
            up_multiset=sorted(all_up_sv_sets), dn_multiset=sorted(all_dn_sv_sets), lep_multiset=sorted(all_lep_sv_sets),
        )
        if wclass in ('bilinear', 'cos_bilinear', 'nonsep_leg', 'h_only') or up_r3_c0 > 0 or up_r3_trace > 0:
            p4 = p4X_rec
            say(f"  {wname:20s} [{wclass:10s}]: up_r3(c0/all3/tr)=({up_r3_c0:2d},{up_r3_all3:2d},{up_r3_trace:2d})/10 | lep=dn({lep_eq_dn_strict},{lep_eq_dn_wide}) | max m3/m1 (U,D,L)=({max_up_ratio:.3g},{max_dn_ratio:.3g},{max_lep_ratio:.3g}) | P=4X U_c0={ [round(z,4) for z in p4['U_c0_svs']] } det={p4['U_c0_det']}")

    PLAIN52_SUMMARY[ord_name] = ord_summary

# ==============================================================================
# PART 1B: EXACT SYMBOLIC CHECK OF PLAIN 5-2 WITH ARBITRARY AMOUNTS (a, b, c)
# ==============================================================================
say("\n--- Plain 5-2 Symbolic Check: Up det(a,b,c) & Down/Lepton for arbitrary amounts ---")
a_s, b_s, c_s, v_s = sp.symbols('a b c v', real=True)
pd4X = PLAIN52[('4', 'X')]
# Joining pairs in Pc = ('1', '2', '3'): {2,3}->a, {1,3}->b, {1,2}->c
H_sym_map = {LB0[('2', '3')]: a_s, LB0[('1', '3')]: b_s, LB0[('1', '2')]: c_s,
             L0[('2', '3')]: a_s, L0[('1', '3')]: b_s, L0[('1', '2')]: c_s,
             L0[('4', 'X')]: v_s}

for ord_name in ('standard', 'bipartite'):
    op = OPS[ord_name]
    pb = op['pair_B']
    rq = op['root_Q']
    say(f"  [{ord_name}] P = 4X symbolic det(U_c0)(a, b, c):")
    for wname in ('base', 'K8inv', 'chain_ImK8inv', 'K8', 'Pi_A', 'Pi_B', 'E13_Phi8', 'E18_Phi12', 'E25_Phi18'):
        M = sp.zeros(3, 3)
        for (i, j, sgn, a, b, L_r, R_r, t_r, f_r, h) in pd4X['up'][0]:
            w = 1 if wname == 'base' else (pb[(a, b)][wname] if wname != 'chain_ImK8inv' else pb[(a, b)]['chain'])
            if isinstance(w, Fr):
                w = sp.Rational(w.numerator, w.denominator)
            elif isinstance(w, tuple):
                w = sp.Rational(w[0].numerator, w[0].denominator) + sp.Rational(w[1].numerator, w[1].denominator) * phi_sym
            M[i, j] += sgn * H_sym_map[h] * w
        dM = sp.factor(red_phi_sym(M.det()) if wname in ('Pi_A', 'Pi_B') else M.det())
        say(f"    {wname:15s}: det(U_c0) = {dM}")

# Also test symbolic Pi_m determinant for P=4X in standard order
for ord_name in ('standard', 'bipartite'):
    pb = OPS[ord_name]['pair_B']
    M_t = sp.zeros(3, 3)
    for (i, j, sgn, a, b, L_r, R_r, t_r, f_r, h) in pd4X['up'][0]:
        tup = pb[(a, b)]['Pi_t']
        w = sum(sp.Rational(tup[k].numerator, tup[k].denominator) * (t_sym ** k) for k in range(4))
        M_t[i, j] += sgn * H_sym_map[h] * w
    dM_t = red_t_sym(M_t.det())
    say(f"  [{ord_name}] P = 4X symbolic Pi_t: det(U_c0)/(a*b*c) in Q[t] = {sp.collect(sp.expand(dM_t / (a_s*b_s*c_s)), t_sym)}")

# ==============================================================================
# PART 2: CLASS C (TWO MIRRORS + JOINING ROOT) — Tick's five places
# ==============================================================================
say("\n" + "=" * 95)
say("PART 2: CLASS C (TWO MIRRORS + JOINING ROOT) — 5 canonical + all 60 placements")
say("=" * 95)

# Build ALL 60 Class C placements
TWO_PAIRS = [(p, q) for p, q in itertools.combinations(PAIRS, 2) if not set(p) & set(q)]
CANONICAL_5 = {
    (('1', '4'), ('2', '3'), ('1', 'X')): 'frame 14,23 J=1X',
    (('1', '4'), ('2', '3'), ('4', 'X')): 'frame 14,23 J=4X',
    (('1', '4'), ('2', '3'), ('2', 'X')): 'frame 14,23 J=2X',
    (('1', '4'), ('2', '3'), ('3', 'X')): 'frame 14,23 J=3X',
    (('1', '2'), ('3', '4'), ('1', 'X')): 'run1968 12,34 J=1X',
}

def extract_classC_terms(Rk, Ck, phi):
    """Return list of (row_p, col_q, sym_idx (0=a,1=b,2=v), complex_coeff_sp, x_root, y_root, h_root)."""
    sym_map = {a_: 0, b_: 1, v_: 2}
    out = []
    for p, (_, vv) in enumerate(Rk):
        for q, (_, uu) in enumerate(Ck):
            for x, cv in vv.items():
                for y, cu in uu.items():
                    if inner(x, y) == -1:
                        h = neg(add(x, y))
                        if h in phi:
                            expr = sp.expand(cv * cu * eps(x, y) * sgm(eps, h) * phi[h])
                            for s_sym, s_idx in sym_map.items():
                                c_s = expr.coeff(s_sym)
                                if c_s != 0:
                                    out.append((p, q, s_idx, c_s, x, y, h))
    return out

CFG_ALL60 = []
for P1, P2 in TWO_PAIRS:
    kleft = [k for k in PN if k not in P1 + P2][0]
    n1, n2 = mirror(*P1), mirror(*P2)
    two = [(n1, 4), (n2, 4)]
    ECk = keep(sector_basis(two, EC), KQ)
    LMk = keep(sector_basis(two, LM), KU)
    QDk_all = [keep(sector_basis(two, QDc[c]), KQ) for c in range(3)]
    DCk_all = [keep(sector_basis(two, DCc[c]), KU) for c in range(3)]
    QUk_all = [keep(sector_basis(two, QUc[c]), KQ) for c in range(3)]
    UCk_all = [keep(sector_basis(two, UCc[c]), KU) for c in range(3)]

    for Jp in PAIRS:
        if Jp in (P1, P2) or kleft not in Jp:
            continue
        Pa, Pb = (P1, P2) if set(Jp) & set(P1) else (P2, P1)
        phiB = {LB0[Jp]: v_, LB0[Pa]: a_, LB0[Pb]: b_}
        ph0 = conj_field(phiB, eps)
        t_lep = extract_classC_terms(ECk, LMk, ph0)
        t_down = [extract_classC_terms(QDk_all[c], DCk_all[c], ph0) for c in range(3)]
        t_up = [extract_classC_terms(QUk_all[c], UCk_all[c], phiB) for c in range(3)]
        cname = CANONICAL_5.get((P1, P2, Jp), f'P={"".join(P1)},{"".join(P2)} J={"".join(Jp)}')

        # Identify 1+2 pattern slots (as in run2003)
        def inspect_pattern(tm_list):
            slots = {}
            for p, q, si, cf, _, _, _ in tm_list:
                slots.setdefault((p, q), set()).add(si)
            assert all(len(v) == 1 for v in slots.values())
            slots = {k: next(iter(v)) for k, v in slots.items()}
            by_row = defaultdict(list)
            by_col = defaultdict(list)
            for (p, q), si in slots.items():
                by_row[p].append((q, si))
                by_col[q].append((p, si))
            return slots, by_row, by_col

        sl_L, br_L, bc_L = inspect_pattern(t_lep)
        r_solo = [r for r in range(3) if len(br_L[r]) == 1][0]
        r_pair = [r for r in range(3) if r != r_solo]
        rA, rB = r_pair[0], r_pair[1]
        c_sh = [q for q in range(4) if len(bc_L[q]) == 2][0]
        c_A, s_A = [t for t in br_L[rA] if t[0] != c_sh][0]
        _, s_A_sh = [t for t in br_L[rA] if t[0] == c_sh][0]
        c_B, s_B = [t for t in br_L[rB] if t[0] != c_sh][0]
        _, s_B_sh = [t for t in br_L[rB] if t[0] == c_sh][0]
        c_S, s_S = br_L[r_solo][0]
        if s_A_sh == 0:
            rA, rB = rB, rA
            c_A, c_B = c_B, c_A
            s_A_sh, s_B_sh = s_B_sh, s_A_sh
        assert s_S == 0 and s_A == 1 and s_B == 1 and s_A_sh == 2 and s_B_sh == 0

        sl_U, br_U, bc_U = inspect_pattern(t_up[0])
        u_solo = [r for r in range(3) if len(br_U[r]) == 1 and len(bc_U[br_U[r][0][0]]) == 1][0]
        u_pair = [r for r in range(3) if r != u_solo]
        uc_sh = [q for q in range(3) if len(bc_U[q]) == 2][0]
        uA, uB = (u_pair[0], u_pair[1]) if len(br_U[u_pair[0]]) == 2 else (u_pair[1], u_pair[0])

        # Convert complex coeff cf_sp to exact complex pair in mpmath and float
        def cvt_terms(tm_list):
            out = []
            for p, q, si, cf, x, y, h in tm_list:
                cf_c = complex(sp.N(cf, 30))
                cf_mp = mp.mpc(str(sp.re(sp.N(cf, 75))), str(sp.im(sp.N(cf, 75))))
                out.append((p, q, si, cf, cf_c, cf_mp, x, y, h))
            return out

        CFG_ALL60.append(dict(
            name=cname, is_canon=(P1, P2, Jp) in CANONICAL_5,
            P1=P1, P2=P2, Jp=Jp,
            t_lep=cvt_terms(t_lep),
            t_down=[cvt_terms(t) for t in t_down],
            t_up=[cvt_terms(t) for t in t_up],
            d_info=dict(r_solo=r_solo, c_S=c_S, rA=rA, c_A=c_A, c_sh=c_sh, rB=rB, c_B=c_B, base_slots=set(sl_L.keys())),
            u_info=dict(u_solo=u_solo, uc_S=br_U[u_solo][0][0], uA=uA, uc_A=[t[0] for t in br_U[uA] if t[0] != uc_sh][0], uc_sh=uc_sh, uB=uB, base_slots=set(sl_U.keys())),
        ))

assert len(CFG_ALL60) == 60
CFG_CANON = [d for d in CFG_ALL60 if d['is_canon']]
assert len(CFG_CANON) == 5
say(f"  Built all {len(CFG_ALL60)} Class C placements (including 5 canonical) in {time.time() - T0:.1f}s")

def eval_classC_3mats_mp(tm_list, nr, nc, is_lep, ftype, W_fn):
    mats = [mp.zeros(nr, nc) for _ in range(3)]
    for (p, q, si, cf_sp, cf_c, cf_mp, x, y, h) in tm_list:
        L_r, R_r = (y, x) if is_lep else (x, y)
        w = W_fn(x, y, L_r, R_r, x, y, h)
        if ftype == 'QQ':
            w_mp = mp.mpf(w.numerator) / mp.mpf(w.denominator)
        elif ftype == 'Qphi':
            w_mp = phi_eval_mp(w)
        elif ftype.startswith('Qt_'):
            m = int(ftype.split('_')[1])
            w_mp = t_eval_mp(w[0], m)
        else:
            w_mp = w
        mats[si][p, q] += cf_mp * w_mp
    return mats

def eval_classC_3mats_np(tm_list, nr, nc, is_lep, ftype, W_fn):
    mats = [np.zeros((nr, nc), dtype=complex) for _ in range(3)]
    for (p, q, si, cf_sp, cf_c, cf_mp, x, y, h) in tm_list:
        L_r, R_r = (y, x) if is_lep else (x, y)
        w = W_fn(x, y, L_r, R_r, x, y, h)
        if ftype == 'QQ':
            w_f = w.numerator / w.denominator
        elif ftype == 'Qphi':
            w_f = float(phi_eval_mp(w))
        elif ftype.startswith('Qt_'):
            m = int(ftype.split('_')[1])
            w_f = float(t_eval_mp(w[0], m))
        else:
            w_f = float(w)
        mats[si][p, q] += cf_c * w_f
    return mats

def classC_check_pattern_and_Delta(mats_list, info_d, is_up=False):
    """Check if zero pattern is kept across a+b+v and return S_ii, Delta."""
    M_sum_abs = np.zeros_like(mats_list[0][0], dtype=float)
    for ms in mats_list:
        for m in ms:
            M_sum_abs += np.abs(m)
    nr, nc = M_sum_abs.shape
    base_slots = info_d['base_slots']
    kept = True
    for i in range(nr):
        for j in range(nc):
            if (i, j) not in base_slots and M_sum_abs[i, j] > 1e-11:
                kept = False
            if (i, j) in base_slots and M_sum_abs[i, j] <= 1e-11:
                kept = False
    if not is_up:
        S11 = sum(abs(M[1][info_d['rA'], info_d['c_A']])**2 for M in mats_list)
        S22 = sum(2.0 * abs(M[2][info_d['rA'], info_d['c_sh']])**2 for M in mats_list)
        S33 = sum(abs(M[0][info_d['r_solo'], info_d['c_S']])**2 for M in mats_list)
        S44 = sum(abs(M[1][info_d['rB'], info_d['c_B']])**2 for M in mats_list)
        S55 = sum(abs(M[0][info_d['rB'], info_d['c_sh']])**2 for M in mats_list)
        S25 = sum(math.sqrt(2.0) * M[2][info_d['rA'], info_d['c_sh']] * np.conj(M[0][info_d['rB'], info_d['c_sh']]) for M in mats_list)
        Delta = S22 * S55 - abs(S25)**2
        return kept, (S11, S22, S33, S44, S55), Delta
    return kept, None, None

# Exact Class C evaluation at unit amounts (a=b=v=1) & arbitrary PTS_RAND across 5 canonical AND 60 placements
CLASSC_SUMMARY = {}
CLASSC_G2_CANDIDATES = []  # store (ord_name, wname, cfg_obj, L_mats_np, D_mats_np, U_mats_np, pat_kept)

PTS_CC = [(1.0, 1.0, 1.0), (3.0, 5.0, 7.0), (0.37, 2.9, 11.3)]

for ord_name in ('standard', 'bipartite'):
    say(f"\n--- Class C Order: {ord_name} ---")
    CAT = build_weight_catalog(ord_name)
    ord_sum = {}

    for (wname, ftype, W_fn, wclass) in CAT:
        # First run all 60 placements cleanly in numpy (fast) + 70-dps mpmath on the 5 canonical placements
        pat_kept_cnt = 0
        pat_broken_cnt = 0
        lep_eq_dn_cnt = 0
        lep_c_dn_cnt = 0
        z_lep_cnt = 0
        z_dn_cnt = 0
        z_up_cnt = 0
        delta_nz_cnt = 0
        max_lep_unit_r = 0.0
        max_dn_unit_r = 0.0
        max_up_unit_r = 0.0
        canon_details = []

        for d in CFG_ALL60:
            ML_np = eval_classC_3mats_np(d['t_lep'], 3, 4, True, ftype, W_fn)
            MD_np = [eval_classC_3mats_np(d['t_down'][c], 3, 4, False, ftype, W_fn) for c in range(3)]
            MU_np = [eval_classC_3mats_np(d['t_up'][c], 3, 3, False, ftype, W_fn) for c in range(3)]

            kept_D, S_dn, Delta_D = classC_check_pattern_and_Delta(MD_np, d['d_info'], is_up=False)
            kept_L, S_lep, _ = classC_check_pattern_and_Delta([ML_np], d['d_info'], is_up=False)
            kept_U, _, _ = classC_check_pattern_and_Delta(MU_np, d['u_info'], is_up=True)
            if kept_D and kept_L:
                pat_kept_cnt += 1
            else:
                pat_broken_cnt += 1
            if Delta_D > 1e-10 * max(1e-15, S_dn[1]*S_dn[4]):
                delta_nz_cnt += 1

            def sv_tr_np(mats_list, p):
                G = np.zeros((mats_list[0][0].shape[0], mats_list[0][0].shape[0]), dtype=complex)
                for ms in mats_list:
                    M = p[0]*ms[0] + p[1]*ms[1] + p[2]*ms[2]
                    G += M @ M.conj().T
                return np.sqrt(np.maximum(0.0, np.sort(np.linalg.eigvalsh(G).real)))

            sl = [sv_tr_np([ML_np], p) for p in PTS_CC]
            sd = [sv_tr_np(MD_np, p) for p in PTS_CC]
            su = [sv_tr_np(MU_np, p) for p in PTS_CC]
            zl = all(s[0] <= 1e-7 * max(s[-1], 1e-12) for s in sl)
            zd = all(s[0] <= 1e-7 * max(s[-1], 1e-12) for s in sd)
            zu = all(s[0] <= 1e-7 * max(s[-1], 1e-12) for s in su)
            if zl: z_lep_cnt += 1
            if zd: z_dn_cnt += 1
            if zu: z_up_cnt += 1

            # Check lepton = down (both trace and 1/3 trace i.e. per-colour!)
            eq = all(np.allclose(a, b, rtol=1e-7, atol=1e-11) for a, b in zip(sl, sd))
            if eq:
                lep_eq_dn_cnt += 1
            rat = [a[i] / b[i] for a, b in zip(sl, sd) for i in range(3) if b[i] > 1e-11]
            prop = (not zd) and len(rat) == 9 and np.allclose(rat, rat[0], rtol=1e-7)
            if prop:
                lep_c_dn_cnt += 1

            # Unit-amount spectra at a=b=v=1
            if not zl and sl[0][0] > 1e-12:
                rl = (sl[0][1]/sl[0][0], sl[0][2]/sl[0][1], sl[0][2]/sl[0][0])
                max_lep_unit_r = max(max_lep_unit_r, rl[2])
                ALL_UNIT_SPECTRA.append(('classC_lep_unit', ord_name, wname, d['name'], sl[0].tolist(), rl))
            if not zd and sd[0][0] > 1e-12:
                rd = (sd[0][1]/sd[0][0], sd[0][2]/sd[0][1], sd[0][2]/sd[0][0])
                max_dn_unit_r = max(max_dn_unit_r, rd[2])
                ALL_UNIT_SPECTRA.append(('classC_dn_trace_unit', ord_name, wname, d['name'], sd[0].tolist(), rd))
            if not zu and su[0][0] > 1e-12:
                ru = (su[0][1]/su[0][0], su[0][2]/su[0][1], su[0][2]/su[0][0])
                max_up_unit_r = max(max_up_unit_r, ru[2])
                ALL_UNIT_SPECTRA.append(('classC_up_trace_unit', ord_name, wname, d['name'], su[0].tolist(), ru))

            if d['is_canon']:
                # Exact 70-dps mpmath check on a=b=v=1
                ML_mp = eval_classC_3mats_mp(d['t_lep'], 3, 4, True, ftype, W_fn)
                MD_mp = [eval_classC_3mats_mp(d['t_down'][c], 3, 4, False, ftype, W_fn) for c in range(3)]
                MU_mp = [eval_classC_3mats_mp(d['t_up'][c], 3, 3, False, ftype, W_fn) for c in range(3)]
                L_unit = trace_spec_mp([sum(ML_mp, mp.zeros(3, 4))])
                D_unit = trace_spec_mp([sum(mc, mp.zeros(3, 4)) for mc in MD_mp])
                U_unit = trace_spec_mp([sum(mc, mp.zeros(3, 3)) for mc in MU_mp])
                canon_details.append(dict(
                    cfg=d['name'], kept=(kept_L, kept_D, kept_U),
                    Delta=round(float(Delta_D), 6),
                    S_dn=[round(float(z), 6) for z in S_dn],
                    S_lep=[round(float(z), 6) for z in S_lep],
                    L_unit=[float(v) for v in L_unit['svs']],
                    D_unit=[float(v) for v in D_unit['svs']],
                    U_unit=[float(v) for v in U_unit['svs']],
                    lep_over_dn_unit=[float(L_unit['svs'][i]/D_unit['svs'][i]) if D_unit['svs'][i] > 1e-30 else None for i in range(3)],
                ))

            if not zl and not zd:
                CLASSC_G2_CANDIDATES.append((ord_name, wname, d, ML_np, MD_np, MU_np, kept_D, kept_L, kept_U, zl, zd, zu))

        ord_sum[wname] = dict(
            wclass=wclass,
            pat_kept_60=pat_kept_cnt, pat_broken_60=pat_broken_cnt,
            lep_eq_dn_60=lep_eq_dn_cnt, lep_c_dn_60=lep_c_dn_cnt,
            zero_L_D_U=(z_lep_cnt, z_dn_cnt, z_up_cnt),
            delta_nz_60=delta_nz_cnt,
            max_unit_ratios=(max_up_unit_r, max_dn_unit_r, max_lep_unit_r),
            canon=canon_details,
        )
        if wclass in ('bilinear', 'cos_bilinear', 'nonsep_leg', 'h_only') or pat_broken_cnt > 0:
            c0 = canon_details[0]
            say(f"  {wname:20s}: kept={pat_kept_cnt:2d}/60 | lep=dn={lep_eq_dn_cnt:2d}, lep=c*dn={lep_c_dn_cnt:2d} | zero(L,D,U)={ (z_lep_cnt,z_dn_cnt,z_up_cnt) } | Delta>0={delta_nz_cnt:2d} | c0 L/D={[round(z,3) if z else None for z in c0['lep_over_dn_unit']]} | max_r3/1(U,D,L)=({max_up_unit_r:.2f},{max_dn_unit_r:.2f},{max_lep_unit_r:.2f})")

    CLASSC_SUMMARY[ord_name] = ord_sum

# ==============================================================================
# PART 3: OLDER 4 COPIES (4x4 AND 4 3x3 COPY SUBTABLES) FOR u, d, e
# ==============================================================================
say("\n" + "=" * 95)
say("PART 3: OLDER 4 COPIES (4x4 AND 3x3 SUBTABLES) FOR u, d (3 COLOURS + TRACE), e")
say("=" * 95)

# Note: In older labels we also have TOWER-MATCHED pairings using E18 (copy 1), E25 (copy 2), E38 (copies 3,4)!
MIR_OLD = {1: 18, 2: 25, 3: 38, 4: 38}

def build_older_entries(rows, cols, is_up=False):
    entries = []
    for i, a in enumerate(rows):
        for j, b in enumerate(cols):
            if inner(a, b) == -1:
                h = neg(add(a, b))
                if h in R_SET:
                    sgn = eps(a, b) * sgm(eps, h)
                    entries.append((i, j, sgn, a, b, h))
    return entries

OLD_ENTRIES = dict(
    e=build_older_entries(Eo_4, ECo_4),
    d=[build_older_entries(Do_4[c], DCo_4[c]) for c in range(3)],
    u=[build_older_entries(Uo_4[c], UCo_4[c], is_up=True) for c in range(3)],
)
assert len(OLD_ENTRIES['e']) == 12
assert all(len(OLD_ENTRIES['d'][c]) == 12 and len(OLD_ENTRIES['u'][c]) == 12 for c in range(3))

# Also verify base 4x4 spectra are equal pairs and base 3x3 have rank 2 (det = 0) for u, d, e!
def eval_older_4x4_mp(entries, ftype, W_fn):
    M = mp.zeros(4, 4)
    for (i, j, sgn, a, b, h) in entries:
        w = W_fn(a, b, a, b, a, b, h)
        if ftype == 'QQ':
            w_mp = mp.mpf(w.numerator) / mp.mpf(w.denominator)
        elif ftype == 'Qphi':
            w_mp = phi_eval_mp(w)
        elif ftype.startswith('Qt_'):
            m = int(ftype.split('_')[1])
            w_mp = t_eval_mp(w[0], m)
        else:
            w_mp = w
        M[i, j] += sgn * w_mp
    return M

OLDER_SUMMARY = {}
OLDER_3X3_G2 = []
SUB_3X3 = list(itertools.combinations(range(4), 3))

for ord_name in ('standard', 'bipartite'):
    say(f"\n--- Older 4 Copies Order: {ord_name} ---")
    op = OPS[ord_name]
    CAT = list(build_weight_catalog(ord_name))
    # Add tower-matched bilinear pairings for older copies (copy 1->E18, 2->E25, 3,4->E38)
    Q_BY_MIR = {18: op['FM']['E18_Phi12'], 25: op['FM']['E25_Phi18'], 38: op['FM']['K8inv']}
    def pair_q_mir(mir, a, b, qmap=Q_BY_MIR):
        mat = qmap[mir]
        s = Fr(0)
        for i in range(8):
            if a[i]:
                for j in range(8):
                    if b[j]:
                        s += a[i] * mat[i][j] * b[j]
        return s

    CAT.append(('tower_L_mir', 'QQ', lambda a, b, L, Rr, t, f, h, fn=pair_q_mir: fn(MIR_OLD[OL[a].generation], a, b), 'tower'))
    CAT.append(('tower_R_mir', 'QQ', lambda a, b, L, Rr, t, f, h, fn=pair_q_mir: fn(MIR_OLD[OL[b].generation], a, b), 'tower'))
    CAT.append(('tower_max_mir', 'QQ', lambda a, b, L, Rr, t, f, h, fn=pair_q_mir: fn(max(MIR_OLD[OL[a].generation], MIR_OLD[OL[b].generation]), a, b), 'tower'))
    CAT.append(('tower_mean_mir', 'QQ', lambda a, b, L, Rr, t, f, h, fn=pair_q_mir: (fn(MIR_OLD[OL[a].generation], a, b) + fn(MIR_OLD[OL[b].generation], a, b)) / 2, 'tower'))

    ord_sum = {}
    for (wname, ftype, W_fn, wclass) in CAT:
        ML4 = eval_older_4x4_mp(OLD_ENTRIES['e'], ftype, W_fn)
        MD4 = [eval_older_4x4_mp(OLD_ENTRIES['d'][c], ftype, W_fn) for c in range(3)]
        MU4 = [eval_older_4x4_mp(OLD_ENTRIES['u'][c], ftype, W_fn) for c in range(3)]

        sp_L4 = spec_mp(ML4)
        sp_D4_c0 = spec_mp(MD4[0])
        sp_D4_tr = trace_spec_mp(MD4)
        sp_U4_c0 = spec_mp(MU4[0])
        sp_U4_tr = trace_spec_mp(MU4)

        t_eq = mp.mpf(10)**(-25)
        eq_pair_L4 = abs(sp_L4['svs'][0] - sp_L4['svs'][1]) < t_eq * max(sp_L4['svs'][-1], mp.mpf(1)) and abs(sp_L4['svs'][2] - sp_L4['svs'][3]) < t_eq * max(sp_L4['svs'][-1], mp.mpf(1))
        eq_pair_D4 = abs(sp_D4_tr['svs'][0] - sp_D4_tr['svs'][1]) < t_eq * max(sp_D4_tr['svs'][-1], mp.mpf(1)) and abs(sp_D4_tr['svs'][2] - sp_D4_tr['svs'][3]) < t_eq * max(sp_D4_tr['svs'][-1], mp.mpf(1))
        eq_pair_U4 = abs(sp_U4_tr['svs'][0] - sp_U4_tr['svs'][1]) < t_eq * max(sp_U4_tr['svs'][-1], mp.mpf(1)) and abs(sp_U4_tr['svs'][2] - sp_U4_tr['svs'][3]) < t_eq * max(sp_U4_tr['svs'][-1], mp.mpf(1))

        # Check all 4 3x3 copy subtables
        r3_3x3 = dict(L=0, D_c0=0, D_tr=0, U_c0=0, U_tr=0)
        lep_eq_dn_3x3 = 0
        max_r3_L = 0.0
        max_r3_D = 0.0
        max_r3_U = 0.0
        sub3_recs = []
        for tr in SUB_3X3:
            idx = list(tr)
            ML3 = mp.matrix([[ML4[i, j] for j in idx] for i in idx])
            MD3 = [mp.matrix([[M[i, j] for j in idx] for i in idx]) for M in MD4]
            MU3 = [mp.matrix([[M[i, j] for j in idx] for i in idx]) for M in MU4]

            spL3 = spec_mp(ML3)
            spDc0 = spec_mp(MD3[0])
            spDtr = trace_spec_mp(MD3)
            spUc0 = spec_mp(MU3[0])
            spUtr = trace_spec_mp(MU3)

            if spL3['rank'] == 3:
                r3_3x3['L'] += 1
                rt = sv_ratios(spL3['svs'], spL3['rank'])
                if rt:
                    max_r3_L = max(max_r3_L, rt[2])
                    ALL_UNIT_SPECTRA.append(('old_3x3_lep', ord_name, wname, str(tuple(i+1 for i in tr)), [float(v) for v in spL3['svs']], rt))
            if spDc0['rank'] == 3:
                r3_3x3['D_c0'] += 1
            if spDtr['rank'] == 3:
                r3_3x3['D_tr'] += 1
                rt = sv_ratios(spDtr['svs'], spDtr['rank'])
                if rt:
                    max_r3_D = max(max_r3_D, rt[2])
                    ALL_UNIT_SPECTRA.append(('old_3x3_dn_trace', ord_name, wname, str(tuple(i+1 for i in tr)), [float(v) for v in spDtr['svs']], rt))
            if spUc0['rank'] == 3:
                r3_3x3['U_c0'] += 1
                rt = sv_ratios(spUc0['svs'], spUc0['rank'])
                if rt:
                    ALL_UNIT_SPECTRA.append(('old_3x3_up_c0', ord_name, wname, str(tuple(i+1 for i in tr)), [float(v) for v in spUc0['svs']], rt))
            if spUtr['rank'] == 3:
                r3_3x3['U_tr'] += 1
                rt = sv_ratios(spUtr['svs'], spUtr['rank'])
                if rt:
                    max_r3_U = max(max_r3_U, rt[2])
                    ALL_UNIT_SPECTRA.append(('old_3x3_up_trace', ord_name, wname, str(tuple(i+1 for i in tr)), [float(v) for v in spUtr['svs']], rt))
            if all(abs(spL3['svs'][k] - spDtr['svs'][k]) < t_eq * max(spDtr['svs'][-1], mp.mpf(1)) for k in range(3)):
                lep_eq_dn_3x3 += 1

            sub3_recs.append(dict(
                copies=tuple(i+1 for i in tr),
                ranks=(spL3['rank'], spDtr['rank'], spUtr['rank']),
                sv_L=[float(v) for v in spL3['svs']],
                sv_D_tr=[float(v) for v in spDtr['svs']],
                sv_U_tr=[float(v) for v in spUtr['svs']],
            ))
            if spL3['rank'] == 3 and spDtr['rank'] == 3:
                OLDER_3X3_G2.append((ord_name, wname, tuple(i+1 for i in tr), tr, W_fn, ftype))

        ord_sum[wname] = dict(
            wclass=wclass,
            ranks_4x4=(sp_L4['rank'], sp_D4_tr['rank'], sp_U4_tr['rank']),
            eq_pairs_4x4=(eq_pair_L4, eq_pair_D4, eq_pair_U4),
            sv4_L=[float(v) for v in sp_L4['svs']],
            sv4_D_tr=[float(v) for v in sp_D4_tr['svs']],
            sv4_U_tr=[float(v) for v in sp_U4_tr['svs']],
            r3_3x3=r3_3x3,
            lep_eq_dn_3x3=lep_eq_dn_3x3,
            max_r3_3x3=(max_r3_U, max_r3_D, max_r3_L),
            sub3=sub3_recs,
        )
        if wclass in ('bilinear', 'cos_bilinear', 'nonsep_leg', 'h_only', 'tower') or any(v > 0 for v in r3_3x3.values()):
            say(f"  {wname:20s} [{wclass:10s}]: 4x4 eq={ (eq_pair_L4,eq_pair_D4,eq_pair_U4) } | 3x3 r3 (L,Dc0,Dtr,Uc0,Utr)={ (r3_3x3['L'],r3_3x3['D_c0'],r3_3x3['D_tr'],r3_3x3['U_c0'],r3_3x3['U_tr']) }/4 | max m3/m1(U,D,L)=({max_r3_U:.2f},{max_r3_D:.2f},{max_r3_L:.2f})")

    OLDER_SUMMARY[ord_name] = ord_sum

# ==============================================================================
# PART 3B: ORDER INVARIANCE COMPARISON (standard vs bipartite)
# ==============================================================================
say("\n" + "=" * 95)
say("PART 3B: STANDARD vs BIPARTITE ORDER INVARIANCE CHECK (STRUCTURE)")
say("=" * 95)

std_p = PLAIN52_SUMMARY['standard']
bip_p = PLAIN52_SUMMARY['bipartite']
p52_fixed_invar = []
p52_multiset_invar = []
for wname in std_p:
    if std_p[wname]['p4X']['U_c0_svs'] and bip_p[wname]['p4X']['U_c0_svs']:
        same_4X = all(abs(a - b) < 1e-10 for a, b in zip(std_p[wname]['p4X']['U_c0_svs'], bip_p[wname]['p4X']['U_c0_svs'])) and \
                  all(abs(a - b) < 1e-10 for a, b in zip(std_p[wname]['p4X']['Ls_svs'], bip_p[wname]['p4X']['Ls_svs']))
        if same_4X:
            p52_fixed_invar.append(wname)
    if std_p[wname]['up_multiset'] == bip_p[wname]['up_multiset'] and std_p[wname]['lep_multiset'] == bip_p[wname]['lep_multiset']:
        p52_multiset_invar.append(wname)

say(f"  Plain 5-2 fixed P=4X spectra identical std vs bip: {len(p52_fixed_invar)}/{len(std_p)}: {p52_fixed_invar}")
say(f"  Plain 5-2 unordered multiset over 10 P identical std vs bip: {len(p52_multiset_invar)}/{len(std_p)}: {p52_multiset_invar}")
say(f"  Plain 5-2 up rank-3 counts match std vs bip across pairings: {all((std_p[w]['up_r3_c0'], std_p[w]['up_r3_trace']) == (bip_p[w]['up_r3_c0'], bip_p[w]['up_r3_trace']) for w in std_p)}")
for wname in std_p:
    if (std_p[wname]['up_r3_c0'], std_p[wname]['up_r3_trace']) != (bip_p[wname]['up_r3_c0'], bip_p[wname]['up_r3_trace']):
        say(f"    RANK DIFFERENCE std vs bip on {wname}: std=({std_p[wname]['up_r3_c0']},{std_p[wname]['up_r3_trace']}), bip=({bip_p[wname]['up_r3_c0']},{bip_p[wname]['up_r3_trace']})")

std_o = OLDER_SUMMARY['standard']
bip_o = OLDER_SUMMARY['bipartite']
old_fixed_invar = [w for w in std_o if all(abs(a-b)<1e-10 for a,b in zip(std_o[w]['sv4_L'], bip_o[w]['sv4_L'])) and all(abs(a-b)<1e-10 for a,b in zip(std_o[w]['sv4_U_tr'], bip_o[w]['sv4_U_tr']))]
say(f"  Older 4x4 spectra (L and U_tr) identical std vs bip: {len(old_fixed_invar)}/{len(std_o)}: {old_fixed_invar}")

# Check Class C order invariance on canonical placements
cc_canon_invar = []
for wname in CLASSC_SUMMARY['standard']:
    s_c = CLASSC_SUMMARY['standard'][wname]['canon']
    b_c = CLASSC_SUMMARY['bipartite'][wname]['canon']
    ok = all(
        all(abs(a-b)<1e-10 for a,b in zip(sc['L_unit'], bc['L_unit'])) and
        all(abs(a-b)<1e-10 for a,b in zip(sc['D_unit'], bc['D_unit'])) and
        all(abs(a-b)<1e-10 for a,b in zip(sc['U_unit'], bc['U_unit']))
        for sc, bc in zip(s_c, b_c)
    )
    if ok:
        cc_canon_invar.append(wname)
say(f"  Class C canonical unit spectra identical std vs bip: {len(cc_canon_invar)}/{len(CLASSC_SUMMARY['standard'])}: {cc_canon_invar}")

# ==============================================================================
# PART 4: GUIDE LAST — PDG COMPARISON (never fitted; pre-committed tolerances)
# ==============================================================================
say("\n" + "=" * 95)
say("PART 4: GUIDE LAST — PDG Comparison (sims/run1926/pdg; tolerances pre-committed in predictions.md)")
say("=" * 95)

PD_DIR = os.path.join(ROOT, 'sims/run1926/pdg')
def pdgval(f, desc):
    dd = json.load(open(os.path.join(PD_DIR, f + '.json')))
    def walk(o):
        if isinstance(o, dict):
            if o.get('description') == desc and o.get('pdg_values'):
                yield o
            for v in o.values():
                yield from walk(v)
        elif isinstance(o, list):
            for v in o:
                yield from walk(v)
    p = next(walk(dd))
    v = p['pdg_values'][0]
    sc = {'MeV': 1.0, 'GeV': 1000.0}[v['unit']]
    ep = v['error_positive'] * sc
    en = (v.get('error_negative') or ep / sc) * sc
    return v['value'] * sc, max(ep, en), f'sims/run1926/pdg/{f}.json "{desc}"'

MEAS = {
    'u': pdgval('Q002', 'u-QUARK MASS'),
    'c': pdgval('Q004', 'c-QUARK MASS'),
    't': pdgval('Q007', 't-Quark Mass (Direct Measurements)'),
    'd': pdgval('Q001', 'd-QUARK MASS'),
    's': pdgval('Q003', 's-QUARK MASS'),
    'b': pdgval('Q005', 'b-QUARK MASS'),
    'e': pdgval('S003', 'e MASS'),
    'mu': pdgval('S004', 'mu MASS'),
    'tau': pdgval('S035', 'tau MASS'),
}
m_pdg = {k: v[0] for k, v in MEAS.items()}
DN_MEAS = np.array([m_pdg['d'], m_pdg['s'], m_pdg['b']])
LP_MEAS = np.array([m_pdg['e'], m_pdg['mu'], m_pdg['tau']])
UP_MEAS = np.array([m_pdg['u'], m_pdg['c'], m_pdg['t']])

say("  Measured masses [MeV]: " + ", ".join(f"{k}={m_pdg[k]:.5g}" for k in ('u','c','t','d','s','b','e','mu','tau')))
MEAS_RATS = {
    'up': (m_pdg['c']/m_pdg['u'], m_pdg['t']/m_pdg['c']),
    'dn': (m_pdg['s']/m_pdg['d'], m_pdg['b']/m_pdg['s']),
    'lep': (m_pdg['mu']/m_pdg['e'], m_pdg['tau']/m_pdg['mu']),
}
say(f"  Measured ratios (m2/m1, m3/m2): up=({MEAS_RATS['up'][0]:.3f}, {MEAS_RATS['up'][1]:.3f}), dn=({MEAS_RATS['dn'][0]:.3f}, {MEAS_RATS['dn'][1]:.3f}), lep=({MEAS_RATS['lep'][0]:.3f}, {MEAS_RATS['lep'][1]:.3f})")

def fac(x, y):
    return max(abs(x / y), abs(y / x)) if x > 0 and y > 0 else float('inf')

# --- Gate G1: Unit-amount spectra
g1_hits = []
g1_best = {k: None for k in ('up', 'dn', 'lep')}
for (src_kind, ord_name, wname, place_tag, svs_f, rt) in ALL_UNIT_SPECTRA:
    r1, r2, r13 = rt
    if 'up' in src_kind:
        targets = [('up', MEAS_RATS['up'])]
    elif 'dn' in src_kind:
        targets = [('dn', MEAS_RATS['dn'])]
    else:
        targets = [('lep', MEAS_RATS['lep'])]
    for tkey, (t1, t2) in targets:
        d1 = fac(r1, t1)
        d2 = fac(r2, t2)
        worst = max(d1, d2)
        if worst <= 1.3:
            g1_hits.append((tkey, ord_name, src_kind, wname, place_tag, (round(r1,3), round(r2,3)), (round(d1,3), round(d2,3))))
        if g1_best[tkey] is None or worst < g1_best[tkey][0]:
            g1_best[tkey] = (worst, ord_name, src_kind, wname, place_tag, (round(r1,3), round(r2,3)), (round(d1,3), round(d2,3)))

say(f"\n  Gate G1 (unit-amount rank-3 within-kind ratios <= 1.3 across {len(ALL_UNIT_SPECTRA)} spectra): {len(g1_hits)} PASSES")
for h in g1_hits[:10]:
    say("    G1 PASS:", h)
for tkey in ('up', 'dn', 'lep'):
    say(f"    G1 closest ({tkey}): {g1_best[tkey]}")

# --- Gate G2: Free-amount Class C & older 3x3
# Reuse run2003's exact analytical solver for pattern-kept Class C and least_squares fallback
def trace_svs_np(G_mats, p):
    G_tot = np.zeros((G_mats[0][0].shape[0], G_mats[0][0].shape[0]), dtype=complex)
    for M_list in G_mats:
        M = sum(p[k] * M_list[k] for k in range(len(p)))
        G_tot += M @ M.conj().T
    return np.sqrt(np.maximum(0.0, np.sort(np.linalg.eigvalsh(G_tot).real)))

def solve_classC_down_exact(G_mats, di, target_m):
    r_solo, c_S = di['r_solo'], di['c_S']
    rA, c_A, c_sh = di['rA'], di['c_A'], di['c_sh']
    rB, c_B = di['rB'], di['c_B']
    S11 = sum(abs(M[1][rA, c_A])**2 for M in G_mats)
    S22 = sum(2.0 * abs(M[2][rA, c_sh])**2 for M in G_mats)
    S33 = sum(abs(M[0][r_solo, c_S])**2 for M in G_mats)
    S44 = sum(abs(M[1][rB, c_B])**2 for M in G_mats)
    S55 = sum(abs(M[0][rB, c_sh])**2 for M in G_mats)
    S25 = sum(math.sqrt(2.0) * M[2][rA, c_sh] * np.conj(M[0][rB, c_sh]) for M in G_mats)
    if min(S11, S22, S33, S44, S55) < 1e-18:
        return None
    S25sq = abs(S25)**2
    Delta = S22 * S55 - S25sq
    m2_t = [m**2 for m in target_m]
    sols = []
    for idx_solo in range(3):
        m1_sq = m2_t[idx_solo]
        others = [m2_t[j] for j in range(3) if j != idx_solo]
        SD = others[0] + others[1]
        PD = others[0] * others[1]
        y = m1_sq / S33
        if y < -1e-15:
            continue
        y = max(0.0, y)
        A_q = S22 * (S44**2)
        B_q = -(S22 * S44 * SD + y * (S25sq * (S11 + S44) - 2.0 * S22 * S44 * S55))
        C_q = S22 * PD - y * (SD - y * S55) * Delta
        disc = B_q**2 - 4.0 * A_q * C_q
        if disc < -1e-14 * (B_q**2 + abs(A_q * C_q) + 1e-30):
            continue
        sqd = math.sqrt(max(0.0, disc))
        for z in [(-B_q + sqd) / (2.0 * A_q), (-B_q - sqd) / (2.0 * A_q)]:
            if z < -1e-14 * max(1.0, SD / S44):
                continue
            z = max(0.0, z)
            u = (SD - z * (S11 + S44) - y * S55) / S22
            if u < -1e-14 * max(1.0, SD / S22):
                continue
            u = max(0.0, u)
            a, b, v = math.sqrt(y), math.sqrt(z), math.sqrt(2.0 * u)
            ev_chk = trace_svs_np(G_mats, (a, b, v))
            if np.allclose(ev_chk, np.sort(target_m), rtol=1e-6, atol=1e-9):
                if not any(np.allclose((a, b, v), s, rtol=1e-5, atol=1e-8) for s in sols):
                    sols.append((a, b, v))
    return sols

def solve_classC_up_exact(G_mats, ui, target_m):
    u_solo, uc_S = ui['u_solo'], ui['uc_S']
    uA, uc_A, uc_sh = ui['uA'], ui['uc_A'], ui['uc_sh']
    uB = ui['uB']
    S11 = sum(abs(M[0][uA, uc_sh])**2 for M in G_mats)
    S22 = sum(2.0 * abs(M[2][uA, uc_A])**2 for M in G_mats)
    S33 = sum(abs(M[1][u_solo, uc_S])**2 for M in G_mats)
    S44 = sum(2.0 * abs(M[2][uB, uc_sh])**2 for M in G_mats)
    S14 = sum(math.sqrt(2.0) * M[0][uA, uc_sh] * np.conj(M[2][uB, uc_sh]) for M in G_mats)
    if min(S11, S22, S33, S44) < 1e-18:
        return None
    S14sq = abs(S14)**2
    DeltaU = S11 * S44 - S14sq
    m2_t = [m**2 for m in target_m]
    sols = []
    for idx_solo in range(3):
        m1_sq = m2_t[idx_solo]
        others = [m2_t[j] for j in range(3) if j != idx_solo]
        SU = others[0] + others[1]
        PU = others[0] * others[1]
        z = m1_sq / S33
        if z < -1e-15:
            continue
        z = max(0.0, z)
        A_q = S11 * S22 * S44 - (S22 + S44) * DeltaU
        B_q = SU * DeltaU
        C_q = -S11 * PU
        if abs(A_q) < 1e-18 * (abs(B_q) + abs(C_q) + 1.0):
            u_cands = [-C_q / B_q] if abs(B_q) > 1e-30 else []
        else:
            disc = B_q**2 - 4.0 * A_q * C_q
            if disc < -1e-14 * (B_q**2 + abs(A_q * C_q) + 1e-30):
                continue
            sqd = math.sqrt(max(0.0, disc))
            u_cands = [(-B_q + sqd) / (2.0 * A_q), (-B_q - sqd) / (2.0 * A_q)]
        for u in u_cands:
            if u < -1e-14 * max(1.0, SU / max(S22, S44)):
                continue
            u = max(0.0, u)
            y = (SU - u * (S22 + S44)) / S11
            if y < -1e-14 * max(1.0, SU / S11):
                continue
            y = max(0.0, y)
            a, b, v = math.sqrt(y), math.sqrt(z), math.sqrt(2.0 * u)
            ev_chk = trace_svs_np(G_mats, (a, b, v))
            if np.allclose(ev_chk, np.sort(target_m), rtol=1e-6, atol=1e-9):
                if not any(np.allclose((a, b, v), s, rtol=1e-5, atol=1e-8) for s in sols):
                    sols.append((a, b, v))
    return sols

rng = np.random.default_rng(2008)
def solve_amounts_num(G_mats, target, nstart=12):
    lt = np.log(target)
    npar = len(G_mats[0])
    sols = []
    def res(p):
        s = trace_svs_np(G_mats, np.exp(p))
        if s[0] <= 1e-15:
            return np.full(len(target), 50.0)
        return np.log(s) - lt
    for _ in range(nstart):
        p0 = rng.uniform(lt[0] - 5, lt[-1] + 5, size=npar)
        try:
            r = least_squares(res, p0, xtol=1e-12, ftol=1e-12, gtol=1e-12, max_nfev=250)
        except Exception:
            continue
        if r.cost < 1e-15:
            cand = np.exp(r.x)
            if not any(np.allclose(cand, s, rtol=1e-4, atol=1e-8) for s in sols):
                sols.append(cand)
    return sols

def judge_g2(pred, meas, tol_across=2.0, tol_within=1.3):
    f = [pred[i] / meas[i] for i in range(3)]
    w1 = fac(pred[0] / pred[1], meas[0] / meas[1]) if pred[0] > 0 and pred[1] > 0 else float('inf')
    w2 = fac(pred[1] / pred[2], meas[1] / meas[2]) if pred[1] > 0 and pred[2] > 0 else float('inf')
    ok = all(fac(pred[i], meas[i]) <= tol_across for i in range(3)) and w1 <= tol_within and w2 <= tol_within
    return ok, f, (w1, w2)

g2_cc_trace = []
g2_cc_mean = []
g2_cc_up = []
g2_cc_within13 = []

for (ord_name, wname, d, ML_np, MD_np, MU_np, kept_D, kept_L, kept_U, zl, zd, zu) in CLASSC_G2_CANDIDATES:
    sols = solve_classC_down_exact(MD_np, d['d_info'], DN_MEAS) if kept_D else solve_amounts_num(MD_np, DN_MEAS, nstart=12)
    if sols:
        best_w = None
        for s in sols:
            pred_tr = trace_svs_np([ML_np], s)
            if pred_tr[0] <= 1e-15:
                continue
            j_tr = judge_g2(pred_tr, LP_MEAS)
            pred_mn = pred_tr * math.sqrt(3.0)
            j_mn = judge_g2(pred_mn, LP_MEAS)
            if j_tr[0]:
                g2_cc_trace.append((ord_name, wname, d['name'], d['is_canon'], kept_D and kept_L, [round(float(z), 4) for z in j_tr[1]], [round(float(z), 4) for z in j_tr[2]]))
            if j_mn[0]:
                g2_cc_mean.append((ord_name, wname, d['name'], d['is_canon'], kept_D and kept_L, [round(float(z), 4) for z in j_mn[1]], [round(float(z), 4) for z in j_mn[2]]))
            kw = float(max(j_tr[2]))
            if best_w is None or kw < best_w[0]:
                best_w = (kw, j_tr, j_mn)
        if best_w is not None and best_w[0] <= 1.3:
            g2_cc_within13.append((ord_name, wname, d['name'], round(best_w[0], 4), [round(float(z), 3) for z in best_w[1][1]]))

    if not zu and not zd:
        sols_u = solve_classC_up_exact(MU_np, d['u_info'], UP_MEAS) if kept_U else solve_amounts_num(MU_np, UP_MEAS, nstart=10)
        if sols_u:
            for s in sols_u:
                pred_d = trace_svs_np(MD_np, s)
                if pred_d[0] > 1e-15:
                    ju = judge_g2(pred_d, DN_MEAS)
                    if ju[0]:
                        g2_cc_up.append((ord_name, wname, d['name'], [round(float(z), 4) for z in ju[1]], [round(float(z), 4) for z in ju[2]]))

say(f"\n  Gate G2 Class C ({len(CLASSC_G2_CANDIDATES)} valid rank-3 candidates out of {2 * len(build_weight_catalog('standard')) * 60}):")
say(f"    PASS literal trace (sum_c M_c M_c^+): {len(g2_cc_trace)} (canon: {sum(1 for p in g2_cc_trace if p[3])})")
for p in g2_cc_trace[:15]:
    say("      CC TRACE PASS:", p)
say(f"    PASS colour mean ((1/3) sum_c M_c M_c^+): {len(g2_cc_mean)} (canon: {sum(1 for p in g2_cc_mean if p[3])})")
for p in g2_cc_mean[:15]:
    say("      CC MEAN PASS:", p)
say(f"    Within-kind ratios <= 1.3 (any scale): {len(g2_cc_within13)}")
say(f"    PASS tied up -> down: {len(g2_cc_up)}")

# Check which (wname, cfg_name) pass in BOTH standard and bipartite orders!
tr_std = {(p[1], p[2]) for p in g2_cc_trace if p[0] == 'standard'}
tr_bip = {(p[1], p[2]) for p in g2_cc_trace if p[0] == 'bipartite'}
mn_std = {(p[1], p[2]) for p in g2_cc_mean if p[0] == 'standard'}
mn_bip = {(p[1], p[2]) for p in g2_cc_mean if p[0] == 'bipartite'}
say(f"    Survive BOTH standard AND bipartite: trace={len(tr_std & tr_bip)} {sorted(tr_std & tr_bip)}, mean={len(mn_std & mn_bip)} {sorted(mn_std & mn_bip)}")

# Also check Gate G2 on Older 3x3 rank-3 subtables (for bilinear, nonsep_leg, tower, hybrid weights)
def older_3mats(entries, idx3, W_fn, ftype, act_h):
    hmap = {h: k for k, h in enumerate(act_h)}
    pos = {g: k for k, g in enumerate(idx3)}
    mats = [np.zeros((3, 3), dtype=complex) for _ in range(len(act_h))]
    for (i, j, sgn, a, b, h) in entries:
        if i in pos and j in pos and h in hmap:
            w = W_fn(a, b, a, b, a, b, h)
            if ftype == 'QQ': wf = w.numerator / w.denominator
            elif ftype == 'Qphi': wf = float(phi_eval_mp(w))
            elif ftype.startswith('Qt_'): wf = float(t_eval_mp(w[0], int(ftype.split('_')[1])))
            else: wf = float(w)
            mats[hmap[h]][pos[i], pos[j]] += sgn * wf
    return mats

g2_old_trace = []
g2_old_mean = []
g2_old_within13 = []
for (ord_name, wname, copies_tup, idx3, W_fn, ftype) in OLDER_3X3_G2:
    act_h = sorted({h for src in ([OLD_ENTRIES['e']] + OLD_ENTRIES['d']) for (i, j, sgn, a, b, h) in src if i in idx3 and j in idx3})
    ML3 = older_3mats(OLD_ENTRIES['e'], idx3, W_fn, ftype, act_h)
    MD3 = [older_3mats(OLD_ENTRIES['d'][c], idx3, W_fn, ftype, act_h) for c in range(3)]
    sols = solve_amounts_num(MD3, DN_MEAS, nstart=12)
    best_w = None
    for s in sols:
        pred_tr = trace_svs_np([ML3], s)
        if pred_tr[0] <= 1e-15: continue
        j_tr = judge_g2(pred_tr, LP_MEAS)
        j_mn = judge_g2(pred_tr * math.sqrt(3.0), LP_MEAS)
        if j_tr[0]: g2_old_trace.append((ord_name, wname, copies_tup, [round(float(z), 4) for z in j_tr[1]], [round(float(z), 4) for z in j_tr[2]]))
        if j_mn[0]: g2_old_mean.append((ord_name, wname, copies_tup, [round(float(z), 4) for z in j_mn[1]], [round(float(z), 4) for z in j_mn[2]]))
        kw = float(max(j_tr[2]))
        if best_w is None or kw < best_w[0]:
            best_w = (kw, j_tr)
    if best_w is not None and best_w[0] <= 1.3:
        g2_old_within13.append((ord_name, wname, copies_tup, round(best_w[0], 4), [round(float(z), 3) for z in best_w[1][1]]))

say(f"\n  Gate G2 Older 3x3 ({len(OLDER_3X3_G2)} rank-3 candidates): trace PASS={len(g2_old_trace)}, mean PASS={len(g2_old_mean)}, within<=1.3={len(g2_old_within13)}")
for p in g2_old_trace[:10]: say("    OLD TRACE PASS:", p)
for p in g2_old_mean[:10]: say("    OLD MEAN PASS:", p)

# Save results.json & out.txt
RESULTS = {
    'plain52': PLAIN52_SUMMARY,
    'classC': CLASSC_SUMMARY,
    'older': OLDER_SUMMARY,
    'order_invariance': {
        'plain52_P4X_invar': p52_fixed_invar,
        'plain52_multiset_invar': p52_multiset_invar,
        'older_4x4_invar': old_fixed_invar,
        'classC_canon_invar': cc_canon_invar,
    },
    'guide': {
        'meas': {k: v[0] for k, v in MEAS.items()},
        'G1_total_unit_spectra': len(ALL_UNIT_SPECTRA),
        'G1_passes': g1_hits,
        'G1_best': g1_best,
        'G2_cc_candidates': len(CLASSC_G2_CANDIDATES),
        'G2_cc_trace_passes': g2_cc_trace,
        'G2_cc_mean_passes': g2_cc_mean,
        'G2_cc_within13': g2_cc_within13,
        'G2_cc_up_passes': g2_cc_up,
        'G2_cc_trace_both_orders': sorted(tr_std & tr_bip),
        'G2_cc_mean_both_orders': sorted(mn_std & mn_bip),
        'G2_old_candidates': len(OLDER_3X3_G2),
        'G2_old_trace_passes': g2_old_trace,
        'G2_old_mean_passes': g2_old_mean,
        'G2_old_within13': g2_old_within13,
    },
    'elapsed_s': round(time.time() - T0, 2),
}

say(f"\nTotal elapsed: {time.time() - T0:.1f}s")
with open(os.path.join(HERE, 'out.txt'), 'w') as f:
    f.write('\n'.join(LOG) + '\n')
with open(os.path.join(HERE, 'results.json'), 'w') as f:
    json.dump(RESULTS, f, indent=1, default=str)
say("Saved sims/run2008/out.txt and sims/run2008/results.json.")
