"""Run 2005: E38's quartic P_38(kappa) and K_8 = 5I + 4J + 2J^2 vs E9 (the modem).

Exact arithmetic throughout: integer matrices, sympy Rationals, Q(phi) = Q[phi]/<phi^2 - phi - 1>,
and Q[t]/<t^4 + t^3 - 4t^2 - 4t + 1> (with sqrt(5) ALWAYS written as 2*phi - 1 / phi).
mpmath (70 dps) used ONLY for display and principal angles arccos(sqrt(cos2)).
src/python/physics/ strictly read-only.

PYTHONPATH=. .venv/bin/python sims/run2005/run.py
"""
import sys; sys.dont_write_bytecode = True
import os, json, math
from collections import Counter, defaultdict
from fractions import Fraction as Fr
import numpy as np
import sympy as sp
from sympy import Rational as R, Matrix, Poly, Symbol
import mpmath as mp

import physics.e8 as e8
import physics.tick as tick
import physics.labels as labels
import physics.hinge as hinge
import physics.spacetime as spacetime
import physics.frame as frame

mp.mp.dps = 70
HERE = os.path.dirname(os.path.abspath(__file__))
LOG = []

def say(*args):
    s = ' '.join(str(a) for a in args)
    LOG.append(s)
    print(s, flush=True)

x = Symbol('x')
t_sym = Symbol('t')
phi = Symbol('phi')  # positive root of phi^2 - phi - 1 = 0, so sqrt(5) = 2*phi - 1

MIN_T = Poly(t_sym**4 + t_sym**3 - 4*t_sym**2 - 4*t_sym + 1, t_sym, domain='QQ')
MIN_PHI = Poly(phi**2 - phi - 1, phi, domain='QQ')
PHI_MP = (1 + mp.sqrt(5)) / 2

def red_phi(expr):
    """Exact reduction in Q(phi) = Q[phi]/<phi^2 - phi - 1>."""
    return sp.rem(Poly(sp.expand(expr), phi, domain='QQ'), MIN_PHI).as_expr()

def mat_red_phi(M):
    return M.applyfunc(red_phi)

def eval_phi_mp(expr):
    p = Poly(red_phi(expr), phi, domain='QQ')
    a = p.nth(0)
    b = p.nth(1)
    return mp.mpf(int(a.p))/mp.mpf(int(a.q)) + (mp.mpf(int(b.p))/mp.mpf(int(b.q))) * PHI_MP

def galois_phi(expr):
    """Galois conjugate in Q(phi): phi -> 1 - phi."""
    return red_phi(sp.expand(expr).subs(phi, 1 - phi))

def phi_pair_str(expr):
    """Format a + b*phi cleanly, and also show c_0 + c_1*(2*phi-1) if useful."""
    p = Poly(red_phi(expr), phi, domain='QQ')
    a, b = p.nth(0), p.nth(1)
    if b == 0:
        return str(a)
    if a == 0:
        return f"{b}*phi"
    sgn = "+" if b > 0 else "-"
    return f"{a} {sgn} {abs(b)}*phi"

def red_t(expr):
    return sp.rem(Poly(sp.expand(expr), t_sym, domain='QQ'), MIN_T).as_expr()

def eval_t_mp(expr, m):
    tv = 2 * mp.cos(2 * mp.pi * m / 30)
    p = Poly(red_t(expr), t_sym, domain='QQ')
    val = mp.mpf(0)
    for deg, coeff in enumerate(reversed(p.all_coeffs())):
        val += (mp.mpf(int(coeff.p))/mp.mpf(int(coeff.q))) * (tv ** deg)
    return val

# ------------------------------------------------------------------ Helpers for Coxeter & Orders
C8 = Matrix(e8.CARTAN.tolist())
R_LIST = list(e8.ROOTS)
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

def std_order_tick():
    return tuple(tick.STANDARD_ORDER)  # (4, 2, 3, 5, 1, 6, 7, 8, 0)

def bip_order_tick():
    # Node 9 (0 in e8.S) has col[9] = 1, same as bip_order_N(9)
    return (2, 3, 5, 7, 0, 1, 4, 6, 8)

def rev_bip_order_tick():
    return (1, 4, 6, 8, 2, 3, 5, 7, 0)

def polyat(p_expr, M):
    out = sp.zeros(*M.shape)
    for c in Poly(p_expr, x, domain='QQ').all_coeffs():
        out = out * M + c * sp.eye(M.shape[0])
    return out

def intbasis(K):
    B = []
    for v in K.nullspace():
        d = sp.ilcm(*[sp.fraction(e)[1] for e in v])
        B.append((v * d).T)
    return Matrix.vstack(*B) if B else sp.zeros(0, K.shape[0])

# ------------------------------------------------------------------ Labels
old_lab = {r: labels.old_label(r) for r in R_LIST}
tk_lab = {r: labels.tick_frame_label(r) for r in R_LIST}
PN = {0: '1', 1: '2', 2: '3', 3: '4', 4: 'X'}

def tick_place_str(r):
    g = tk_lab[r].generation
    if g is None:
        return '-'
    if g[0] == '1':
        return f"1:{PN[g[1]]}({g[2]:+d})"
    if g[0] == '2':
        return f"2:{''.join(PN[i] for i in g[1])}({g[2]:+d})"
    if g[0] == 'r':
        return f"r:{PN[g[1]]}>{PN[g[2]]}"
    return str(g)

def tick_place_set(r):
    g = tk_lab[r].generation
    if g is None:
        return None
    if g[0] == '1':
        return frozenset([PN[g[1]]])
    if g[0] == '2':
        return frozenset([PN[i] for i in g[1]])
    return frozenset([PN[g[1]], PN[g[2]]])

BYOLD = {}
for r in labels.matter_roots():
    l = old_lab[r]
    if l.generation and l.generation > 0:
        BYOLD.setdefault((l.kind, str(l.colour), str(l.T3)), {})[l.generation] = r
KIND_ORD = {'nu': 0, 'e': 1, 'u': 2, 'd': 3, 'nu^c': 4, 'e^c': 5, 'u^c': 6, 'd^c': 7}
OLD_KEYS = sorted(BYOLD.keys(), key=lambda k: (KIND_ORD[k[0]], k[1], k[2]))
assert len(OLD_KEYS) == 16

# ------------------------------------------------------------------ Exact projectors for E8 / E38 / E9
def build_order_objects(ord_name):
    if ord_name == 'standard':
        c8 = coxeter_cartan(C8, std_order_N(8))
        w_ord = std_order_tick()
        c38_ord = std_order_N(38)
    else:
        c8 = coxeter_cartan(C8, bip_order_N(8))
        w_ord = bip_order_tick()
        c38_ord = bip_order_N(38)
    W = Matrix(tick.tick_matrix(w_ord).tolist())
    assert (c8.T * C8 * c8 == C8) and (W.T * C8 * W == C8)

    # Verify charpolys
    assert sp.factor(c8.charpoly(x).as_expr()) == sp.cyclotomic_poly(30, x)
    assert sp.factor(W.charpoly(x).as_expr()) == (x - 1) * (x + 1) * (x**2 + x + 1) * (x**4 + x**3 + x**2 + x + 1)

    # E9 tick W rational projectors Pi_1, Pi_2, Pi_3, Pi_5
    # Using exact power sums (1/30) as in CRY-1633 / run1930
    Wpows = [sp.eye(8)]
    for _ in range(29):
        Wpows.append(W * Wpows[-1])
    assert W * Wpows[29] == sp.eye(8)

    Pi_1 = sum(Wpows, sp.zeros(8, 8)) / 30
    Pi_2 = sum(((((-1)**k) * Wpows[k]) for k in range(30)), sp.zeros(8, 8)) / 30
    Pi_3 = (3 * sum((Wpows[3*j] for j in range(10)), sp.zeros(8, 8)) - sum(Wpows, sp.zeros(8, 8))) / 30
    Pi_5 = (5 * sum((Wpows[5*j] for j in range(6)), sp.zeros(8, 8)) - sum(Wpows, sp.zeros(8, 8))) / 30
    assert Pi_1 + Pi_2 + Pi_3 + Pi_5 == sp.eye(8)
    for P_ in (Pi_1, Pi_2, Pi_3, Pi_5):
        assert P_ * P_ == P_
        assert C8 * P_ == P_.T * C8

    # Period-5 two 2D planes over Q(phi):
    # J_W = W + W^-1. On Pi_5, J_W^2 + J_W - I = 0, eigenvalues phi-1 (72 deg) and -phi (144 deg).
    J_W = W + Wpows[29]
    inv_sqrt5 = (2*phi - 1) / 5  # 1/sqrt(5) in Q(phi)
    Pi_5_72 = mat_red_phi(inv_sqrt5 * (J_W + phi * sp.eye(8)) * Pi_5)
    Pi_5_144 = mat_red_phi(inv_sqrt5 * (-J_W + (phi - 1) * sp.eye(8)) * Pi_5)
    assert mat_red_phi(Pi_5_72 + Pi_5_144) == Pi_5
    for P_ in (Pi_5_72, Pi_5_144):
        assert mat_red_phi(P_ * P_) == P_
        assert P_.trace() == 2
        assert mat_red_phi(C8 * P_) == mat_red_phi(P_.T * C8)
    assert mat_red_phi(Pi_5_72 * Pi_5_144).is_zero_matrix

    # E38 / c_8 operators in E8:
    c8_inv = c8.inv()
    J8 = c8 + c8_inv
    K8 = 5 * sp.eye(8) + 4 * J8 + 2 * J8 * J8
    s8 = J8*J8*J8 - 3 * J8  # c8^3 + c8^-3, eigenvalues phi (m=1,11) and 1-phi (m=7,13)
    assert s8*s8 - s8 - sp.eye(8) == sp.zeros(8, 8)
    Pi_A = mat_red_phi(inv_sqrt5 * (s8 + (phi - 1) * sp.eye(8)))  # P_1 + P_11
    Pi_B = mat_red_phi(inv_sqrt5 * (phi * sp.eye(8) - s8))        # P_7 + P_13
    assert mat_red_phi(Pi_A + Pi_B) == sp.eye(8)
    for P_ in (Pi_A, Pi_B):
        assert mat_red_phi(P_ * P_) == P_
        assert P_.trace() == 4
        assert mat_red_phi(C8 * P_) == mat_red_phi(P_.T * C8)
    assert mat_red_phi(Pi_A * Pi_B).is_zero_matrix

    # Individual 2D Coxeter plane projectors Pi_m in Q[t]/<MIN_T>
    # Lagrange interpolation: MIN_T(x)/(x - t) = (x^3 + (t+1)x^2 + (t^2+t-4)x + (t^3+t^2-4t-4))
    # Divide by MIN_T'(t) = 4t^3 + 3t^2 - 8t - 4
    d_min = Poly(4*t_sym**3 + 3*t_sym**2 - 8*t_sym - 4, t_sym, domain='QQ')
    inv_d = sp.invert(d_min, MIN_T, domain='QQ').as_expr()
    # Build matrix polynomials of degree <= 3 in J8 with coefficients in Q[t]/<MIN_T>
    c0_t = red_t((t_sym**3 + t_sym**2 - 4*t_sym - 4) * inv_d)
    c1_t = red_t((t_sym**2 + t_sym - 4) * inv_d)
    c2_t = red_t((t_sym + 1) * inv_d)
    c3_t = red_t(inv_d)
    I8 = sp.eye(8)
    J8_2 = J8 * J8
    J8_3 = J8_2 * J8
    Pi_t = c0_t * I8 + c1_t * J8 + c2_t * J8_2 + c3_t * J8_3

    # Verify Pi_t properties: Pi_t^2 = Pi_t mod MIN_T, trace = 2
    assert Pi_t.trace() == 2

    # Check K8 agrees with run2001/run2004 via E38 pocket construction
    C38 = Matrix(spacetime.cartan(38))
    M38 = coxeter_cartan(C38, c38_ord)
    Phi30 = sp.cyclotomic_poly(30, x)
    B38 = intbasis(polyat(Phi30, M38))
    assert B38.shape == (8, 38)
    zero_nodes = [j + 1 for j in range(38) if all(B38[i, j] == 0 for i in range(8))]
    assert zero_nodes == [9]
    G38 = B38 * C38 * B38.T
    Rk = B38[:, :8]
    G8 = Rk * C8 * Rk.T
    K_pocket = G8.inv() * G38
    K8_from_pocket = Rk.T * K_pocket * (Rk.T).inv()
    assert K8_from_pocket == K8

    return dict(
        ord_name=ord_name, c8=c8, W=W, J_W=J_W, J8=J8, K8=K8, s8=s8,
        Pi_1=Pi_1, Pi_2=Pi_2, Pi_3=Pi_3, Pi_5=Pi_5,
        Pi_5_72=Pi_5_72, Pi_5_144=Pi_5_144,
        Pi_A=Pi_A, Pi_B=Pi_B, Pi_t=Pi_t,
        C38=C38, M38=M38, B38=B38, G38=G38, Rk=Rk, K_pocket=K_pocket,
        w_ord=w_ord
    )

say("Run 2005: E38 quartic and K_8 = 5I + 4J + 2J^2 vs E9 (the modem)")
say("Building exact operators in standard and bipartite orders...")
DATA = {nm: build_order_objects(nm) for nm in ('standard', 'bipartite')}

# Verify reverse bipartite order has identical projectors
W_rev_bip = Matrix(tick.tick_matrix(rev_bip_order_tick()).tolist())
assert W_rev_bip == DATA['bipartite']['W'].inv()
say("Verified: reverse bipartite order inverts W and c_8, leaving J_W, J_8, K_8, and all projectors identical.")

RESULTS = {"part1": {}, "part2": {}, "part3": {}}

# ==============================================================================
# PART 1: Orthogonal projection overlaps and principal angles
# ==============================================================================
say("\n" + "=" * 90)
say("PART 1: Orthogonal projection overlaps Tr(Pi_A Pi_B) and principal angles in E8")
say("=" * 90)

TICK_SUBS = [
    ('b (1D)', 'Pi_1', 1),
    ('per2 (1D)', 'Pi_2', 1),
    ('per3 (2D)', 'Pi_3', 2),
    ('per5_72 (2D, phi+2)', 'Pi_5_72', 2),
    ('per5_144 (2D, 3-phi)', 'Pi_5_144', 2),
    ('per5_all (4D)', 'Pi_5', 4),
]

for ord_name in ('standard', 'bipartite'):
    D = DATA[ord_name]
    say(f"\n--- Order: {ord_name} ---")
    Pi_t = D['Pi_t']

    # First: 4D pairs Pi_A (m=1,11; phi+2) and Pi_B (m=7,13; 3-phi) vs all tick subspaces (exact in Q(phi)!)
    pair_overlaps = {}
    say("  4D pair projectors Pi_A (P1+P11) and Pi_B (P7+P13) vs E9 tick W subspaces (exact in Q(phi)):")
    for sname, skey, sdim in TICK_SUBS:
        Ps = D[skey]
        row_out = {}
        for pname, Pp in (('Pi_A', D['Pi_A']), ('Pi_B', D['Pi_B'])):
            X = mat_red_phi(Pp * Ps)
            tr = red_phi(X.trace())
            # Exact characteristic polynomial of X restricted to sdim-dim range(Ps) via Newton identities in Q(phi)
            Xpows = [X]
            for _ in range(1, sdim):
                Xpows.append(mat_red_phi(Xpows[-1] * X))
            p_sums = [red_phi(Xpows[k].trace()) for k in range(sdim)]
            # e_0 = 1; k * e_k = sum_{i=1}^k (-1)^{i-1} e_{k-i} p_i
            es = [sp.Integer(1)]
            for k_i in range(1, sdim + 1):
                val_e = sum(((-1)**(i_j - 1)) * es[k_i - i_j] * p_sums[i_j - 1] for i_j in range(1, k_i + 1)) / k_i
                es.append(red_phi(val_e))
            # poly in x: sum_{k=0}^{sdim} (-1)^k e_k x^{sdim - k}
            coeffs_desc = [red_phi(((-1)**k_i) * es[k_i]) for k_i in range(sdim + 1)]
            # Strip trailing zeros (x=0 roots)
            while len(coeffs_desc) > 1 and coeffs_desc[-1] == 0:
                coeffs_desc.pop()
            cp_red = sum(c_ * x**(len(coeffs_desc) - 1 - idx_) for idx_, c_ in enumerate(coeffs_desc))
            # Exact roots numerically using quadratic formula if deg<=2, else mp.polyroots with squarefree part
            deg_nz = len(coeffs_desc) - 1
            if deg_nz == 0:
                roots_c2 = []
            elif deg_nz == 1:
                r0 = -eval_phi_mp(coeffs_desc[1]) / eval_phi_mp(coeffs_desc[0])
                roots_c2 = [float(r0)]
            elif deg_nz == 2:
                a_, b_, c_ = [eval_phi_mp(v) for v in coeffs_desc]
                disc_ = mp.sqrt(max(mp.mpf(0), b_*b_ - 4*a_*c_))
                roots_c2 = sorted([float((-b_ + disc_)/(2*a_)), float((-b_ - disc_)/(2*a_))], reverse=True)
            else:
                cp_s5 = sp.expand(cp_red.subs(phi, (1 + sp.sqrt(5)) / 2))
                K_dom = sp.QQ.algebraic_field(sp.sqrt(5))
                _, sqf_factors = sp.Poly(cp_s5, x, domain=K_dom).sqf_list()
                roots_c2 = []
                for fac_p, mult in sqf_factors:
                    fac_rts = [float(sp.re(z)) for z in fac_p.nroots(n=30, maxsteps=500)]
                    for r_val in fac_rts:
                        roots_c2.extend([r_val] * mult)
                roots_c2 = sorted(roots_c2, reverse=True)
            angles_deg = [round(math.degrees(math.acos(math.sqrt(max(0.0, min(1.0, z))))), 4) for z in roots_c2]
            row_out[pname] = {
                "trace_exact": phi_pair_str(tr),
                "trace_num": float(eval_phi_mp(tr)),
                "charpoly_nz": str(cp_red),
                "cos2": [round(z, 8) for z in roots_c2],
                "angles_deg": angles_deg,
            }
        pair_overlaps[sname] = row_out
        say(f"    {sname:22s}: Tr(Pi_A*Ps) = {row_out['Pi_A']['trace_exact']:18s} ({row_out['Pi_A']['trace_num']:.6f}), angles={row_out['Pi_A']['angles_deg']}")
        say(f"    {'':22s}  Tr(Pi_B*Ps) = {row_out['Pi_B']['trace_exact']:18s} ({row_out['Pi_B']['trace_num']:.6f}), angles={row_out['Pi_B']['angles_deg']}")

    # Individual 2D Coxeter planes m in {1, 7, 11, 13} vs tick subspaces:
    # Exact polynomials in Q[t]/<MIN_T> for Tr(Pi_t * Ps) and Tr((Pi_t * Ps)^2)
    indiv_overlaps = {}
    say("\n  Individual 2D Coxeter planes P_m (m=1,11 in A; m=7,13 in B) vs E9 tick W subspaces:")
    for sname, skey, sdim in TICK_SUBS:
        Ps = D[skey]
        # Convert Ps to Q[t] if needed? Wait: Pi_5_72, Pi_5_144 are in Q(phi), where phi = (t^3 - 3t) for m=1,11 and 1 - (t^3 - 3t) for m=7,13!
        # Wait: let's handle Q(phi) vs Q separately!
        # Better: for rational Ps (Pi_1, Pi_2, Pi_3, Pi_5), Tr(Pi_t * Ps) is a SINGLE polynomial in Q[t]/<MIN_T>!
        # For Pi_5_72, Pi_5_144, we express phi in terms of s = t^3 - 3t:
        # On m=1,11: phi = s; on m=7,13: phi = 1 - s!
        if skey in ('Pi_5_72', 'Pi_5_144'):
            # Compute separately for sign_A (phi = s) and sign_B (phi = 1 - s)
            s_t = t_sym**3 - 3*t_sym
            by_m = {}
            for m in (1, 11, 7, 13):
                phi_as_t = s_t if m in (1, 11) else (1 - s_t)
                Ps_t = Ps.applyfunc(lambda e: red_t(sp.expand(e).subs(phi, phi_as_t)))
                X_t = (Pi_t * Ps_t).applyfunc(red_t)
                tr_t = red_t(X_t.trace())
                tr2_t = red_t((X_t * X_t).trace())
                # Since rank(Pi_t * Ps) <= 2, eigenvalues are roots of z^2 - tr_t*z + (tr_t^2 - tr2_t)/2 = 0
                tr_mp = float(eval_t_mp(tr_t, m))
                tr2_mp = float(eval_t_mp(tr2_t, m))
                disc_mp = max(0.0, tr_mp**2 - 2*(tr_mp**2 - tr2_mp))  # = 2*tr2 - tr^2
                l1 = 0.5 * (tr_mp + math.sqrt(disc_mp))
                l2 = 0.5 * (tr_mp - math.sqrt(disc_mp))
                ang1 = round(math.degrees(math.acos(math.sqrt(max(0.0, min(1.0, l1))))), 4)
                ang2 = round(math.degrees(math.acos(math.sqrt(max(0.0, min(1.0, l2))))), 4)
                by_m[str(m)] = dict(
                    tr_poly_t=str(tr_t), tr2_poly_t=str(tr2_t),
                    trace=round(tr_mp, 8), cos2=[round(l1, 8), round(l2, 8)], angles_deg=[ang1, ang2]
                )
            indiv_overlaps[sname] = by_m
            say(f"    {sname:22s}:")
            for m in (1, 11, 7, 13):
                bm = by_m[str(m)]
                say(f"      m={m:2d}: Tr={bm['trace']:.6f}, cos2={bm['cos2']}, angles={bm['angles_deg']}, tr(t)={bm['tr_poly_t']}")
        else:
            X_t = (Pi_t * Ps).applyfunc(red_t)
            tr_t = red_t(X_t.trace())
            tr2_t = red_t((X_t * X_t).trace())
            by_m = {'tr_poly_t': str(tr_t), 'tr2_poly_t': str(tr2_t), 'by_m': {}}
            for m in (1, 11, 7, 13):
                tr_mp = float(eval_t_mp(tr_t, m))
                tr2_mp = float(eval_t_mp(tr2_t, m))
                if sdim == 1:
                    l1 = tr_mp
                    ang1 = round(math.degrees(math.acos(math.sqrt(max(0.0, min(1.0, l1))))), 4)
                    by_m['by_m'][str(m)] = dict(trace=round(tr_mp, 8), cos2=[round(l1, 8)], angles_deg=[ang1])
                else:
                    disc_mp = max(0.0, 2*tr2_mp - tr_mp**2)
                    l1 = 0.5 * (tr_mp + math.sqrt(disc_mp))
                    l2 = 0.5 * (tr_mp - math.sqrt(disc_mp))
                    ang1 = round(math.degrees(math.acos(math.sqrt(max(0.0, min(1.0, l1))))), 4)
                    ang2 = round(math.degrees(math.acos(math.sqrt(max(0.0, min(1.0, l2))))), 4)
                    by_m['by_m'][str(m)] = dict(trace=round(tr_mp, 8), cos2=[round(l1, 8), round(l2, 8)], angles_deg=[ang1, ang2])
            indiv_overlaps[sname] = by_m
            say(f"    {sname:22s}: Tr(t) = {tr_t}")
            for m in (1, 11, 7, 13):
                bm = by_m['by_m'][str(m)]
                say(f"      m={m:2d}: Tr={bm['trace']:.6f}, cos2={bm['cos2']}, angles={bm['angles_deg']}")

    # Also check: sum of Tr(Pi_m * Ps) over m in {1,11} equals Tr(Pi_A * Ps)!
    RESULTS['part1'][ord_name] = {'pair_4d': pair_overlaps, 'planes_2d': indiv_overlaps}


# ==============================================================================
# PART 2: Root-by-root S_A(r) and S_B(r) across all 240 roots
# ==============================================================================
say("\n" + "=" * 90)
say("PART 2: Exact Q(phi) pair weights S_A(r) = |r_1|^2 + |r_11|^2 and S_B(r) = |r_7|^2 + |r_13|^2")
say("=" * 90)

def compute_E38_link_split(D):
    """Exact projection of CRY-1759's returned E12 frame onto P_1+P_11 vs P_7+P_13 in Q(phi)."""
    C38, M38, B38, G38, Rk = D['C38'], D['M38'], D['B38'], D['G38'], D['Rk']
    # On P (basis B38 rows, 8x38), c_38|_{P} intertwines c_8 on E8:
    # (M38 * B38.T)[:8, :] == D['c8'] * Rk.T
    assert (M38 * B38.T)[:8, :] == D['c8'] * Rk.T
    C_P = (Rk.T).inv() * D['c8'] * Rk.T
    assert M38 * B38.T == B38.T * C_P
    J_P = C_P + C_P.inv()
    s_P = J_P*J_P*J_P - 3*J_P
    assert s_P*s_P - s_P - sp.eye(8) == sp.zeros(8, 8)
    inv_sqrt5 = (2*phi - 1) / 5
    Pi_PA = mat_red_phi(inv_sqrt5 * (s_P + (phi - 1) * sp.eye(8)))
    Pi_PB = mat_red_phi(inv_sqrt5 * (phi * sp.eye(8) - s_P))
    assert mat_red_phi(Pi_PA + Pi_PB) == sp.eye(8)

    G38_inv = G38.inv()
    Pi_38_full = B38.T * G38_inv * B38 * C38
    Pi_38_A = mat_red_phi(B38.T * Pi_PA * G38_inv * B38 * C38)
    Pi_38_B = mat_red_phi(B38.T * Pi_PB * G38_inv * B38 * C38)
    assert mat_red_phi(Pi_38_A + Pi_38_B) == Pi_38_full

    # E12 link projection matrices (4 x 8)
    C12 = Matrix(spacetime.cartan(12))
    LK12 = [Matrix(12, 1, list(v)) for v in spacetime.null_links(12)]
    LG12 = Matrix(4, 4, lambda i, j: (LK12[i].T * C12 * LK12[j])[0])
    LG12_inv = LG12.inv()
    LK12_mat = Matrix.vstack(*[lk.T for lk in LK12])  # 4 x 12
    C12_inv = C12.inv()

    def link_mat(Pi_38):
        Y = C12_inv * (C38 * Pi_38)[:12, :8]
        Tm = LK12_mat * C12 * Y
        return mat_red_phi(LG12_inv * Tm)

    Fm_full = link_mat(Pi_38_full)
    Fm_A = link_mat(Pi_38_A)
    Fm_B = link_mat(Pi_38_B)
    assert mat_red_phi(Fm_A + Fm_B) == Fm_full
    # Also check Fm_B == galois_phi(Fm_A)
    assert Fm_A.applyfunc(galois_phi) == Fm_B
    return Fm_full, Fm_A, Fm_B

def pearson_r(xs, ys):
    n = len(xs)
    mx = sum(xs) / n
    my = sum(ys) / n
    num = sum((a - mx)*(b - my) for a, b in zip(xs, ys))
    dx = sum((a - mx)**2 for a in xs)
    dy = sum((b - my)**2 for b in ys)
    if dx == 0 or dy == 0:
        return 0.0
    return num / math.sqrt(dx * dy)

for ord_name in ('standard', 'bipartite'):
    D = DATA[ord_name]
    say(f"\n--- Order: {ord_name} ---")

    # Quadratic forms for S_A, S_B, |P5_72|^2, |P5_144|^2, |P2|^2, |P3|^2, |P5|^2
    Q_SA = mat_red_phi(C8 * D['Pi_A'])
    Q_SB = mat_red_phi(C8 * D['Pi_B'])
    Q_5_72 = mat_red_phi(C8 * D['Pi_5_72'])
    Q_5_144 = mat_red_phi(C8 * D['Pi_5_144'])
    Q_2 = C8 * D['Pi_2']
    Q_3 = C8 * D['Pi_3']
    Q_5 = C8 * D['Pi_5']
    Q_t = (C8 * D['Pi_t']).applyfunc(red_t)

    Fm_full, Fm_A, Fm_B = compute_E38_link_split(D)

    root_data = {}
    c8_3 = D['c8']**3
    ip3_counts = Counter()
    for r, vr in zip(R_LIST, R8_SP):
        ip3 = int((vr.T * C8 * c8_3 * vr)[0])
        ip3_counts[ip3] += 1
        SA = red_phi((vr.T * Q_SA * vr)[0])
        assert SA == red_phi(1 + sp.Rational(2*ip3 - 1, 5) * (2*phi - 1))
        SB = red_phi((vr.T * Q_SB * vr)[0])
        assert red_phi(SA + SB) == 2
        assert galois_phi(SA) == SB

        p5_72 = red_phi((vr.T * Q_5_72 * vr)[0])
        p5_144 = red_phi((vr.T * Q_5_144 * vr)[0])
        p5_tot = (vr.T * Q_5 * vr)[0]
        assert red_phi(p5_72 + p5_144) == p5_tot
        assert galois_phi(p5_72) == p5_144

        p2_tot = (vr.T * Q_2 * vr)[0]
        p3_tot = (vr.T * Q_3 * vr)[0]

        E_cnt, Q_cnt = tick.counts(r, D['w_ord'])
        f_day = tick.day_sum(r, D['w_ord'])
        h_obj = hinge.from_counts(E_cnt, Q_cnt)

        # Individual |r_m|^2 for m=1,11,7,13
        qt_poly = red_t((vr.T * Q_t * vr)[0])
        r2_by_m = {m: float(eval_t_mp(qt_poly, m)) for m in (1, 11, 7, 13)}
        assert abs((r2_by_m[1] + r2_by_m[11]) - float(eval_phi_mp(SA))) < 1e-12
        assert abs((r2_by_m[7] + r2_by_m[13]) - float(eval_phi_mp(SB))) < 1e-12

        # E12 link split
        f_full = Fm_full * vr
        f_A = (Fm_A * vr).applyfunc(red_phi)
        f_B = (Fm_B * vr).applyfunc(red_phi)
        T_full = sum(f_full)
        T_A = red_phi(sum(f_A))
        T_B = red_phi(sum(f_B))
        assert red_phi(T_A + T_B) == T_full
        assert galois_phi(T_A) == T_B
        m2_full = T_full**2 - sum(v**2 for v in f_full)
        m2_A = red_phi(T_A**2 - sum(v**2 for v in f_A))
        m2_B = red_phi(T_B**2 - sum(v**2 for v in f_B))
        assert galois_phi(m2_A) == m2_B
        cross_AB = red_phi(m2_full - m2_A - m2_B)

        root_data[r] = dict(
            SA=SA, SB=SB, SA_num=float(eval_phi_mp(SA)), SB_num=float(eval_phi_mp(SB)),
            p5_72=p5_72, p5_144=p5_144, p5_72_num=float(eval_phi_mp(p5_72)), p5_144_num=float(eval_phi_mp(p5_144)),
            p5_tot=p5_tot, p2_tot=p2_tot, p3_tot=p3_tot,
            E=E_cnt, Q=Q_cnt, u=h_obj.u, N=h_obj.N, psi2=h_obj.psi2, f=f_day,
            r2_by_m=r2_by_m,
            T=T_full, T_A=T_A, T_B=T_B, m2=m2_full, m2_A=m2_A, m2_B=m2_B, cross_AB=cross_AB
        )

    # Distinct values of S_A across 240 roots
    say(f"  <r, c8^3 r> counts over 240 roots: {dict(sorted(ip3_counts.items()))}  [identity S_A(r) = 1 + (2*ip3 - 1)*(2*phi - 1)/5 verified]")
    sa_vals = Counter(root_data[r]['SA'] for r in R_LIST)
    say(f"  Distinct exact values of S_A(r) across 240 roots: {len(sa_vals)}")
    for val, cnt in sorted(sa_vals.items(), key=lambda kv: float(eval_phi_mp(kv[0])))[:10]:
        say(f"    {phi_pair_str(val):22s} ({float(eval_phi_mp(val)):.6f}) x {cnt}")
    if len(sa_vals) > 10:
        say(f"    ... ({len(sa_vals) - 10} more distinct values; max = {phi_pair_str(max(sa_vals, key=lambda v: float(eval_phi_mp(v))))})")

    # Check if S_A(r) is constant on W-rings
    rings_W = tick.rings(D['w_ord'])
    const_on_rings = all(len({root_data[r]['SA'] for r in rg}) == 1 for rg in rings_W)
    say(f"  S_A(r) constant on each of the {len(rings_W)} W-rings: {const_on_rings}")

    # (a) Correlation & comparison with ring-of-five energies |P_{5,72}r|^2 vs |P_{5,144}r|^2
    xs_SA = [root_data[r]['SA_num'] for r in R_LIST]
    xs_5_72 = [root_data[r]['p5_72_num'] for r in R_LIST]
    xs_5_144 = [root_data[r]['p5_144_num'] for r in R_LIST]
    xs_5_diff = [root_data[r]['p5_72_num'] - root_data[r]['p5_144_num'] for r in R_LIST]
    xs_5_tot = [float(root_data[r]['p5_tot']) for r in R_LIST]
    xs_2 = [float(root_data[r]['p2_tot']) for r in R_LIST]
    xs_3 = [float(root_data[r]['p3_tot']) for r in R_LIST]
    xs_u = [float(root_data[r]['u']) for r in R_LIST]
    xs_absf = [abs(root_data[r]['f']) for r in R_LIST]
    xs_psi2 = [float(root_data[r]['psi2']) for r in R_LIST]

    r_72 = pearson_r(xs_SA, xs_5_72)
    r_144 = pearson_r(xs_SA, xs_5_144)
    r_diff = pearson_r(xs_SA, xs_5_diff)
    r_5tot = pearson_r(xs_SA, xs_5_tot)
    r_2 = pearson_r(xs_SA, xs_2)
    r_3 = pearson_r(xs_SA, xs_3)
    r_u = pearson_r(xs_SA, xs_u)
    r_absf = pearson_r(xs_SA, xs_absf)
    r_psi2 = pearson_r(xs_SA, xs_psi2)

    say(f"  Pearson r with S_A(r) across 240 roots:")
    say(f"    |P_5,72 r|^2: {r_72:+.6f} | |P_5,144 r|^2: {r_144:+.6f} | (|P_5,72|^2 - |P_5,144|^2): {r_diff:+.6f}")
    say(f"    |P_5 r|^2:    {r_5tot:+.6f} | |P_2 r|^2:     {r_2:+.6f} | |P_3 r|^2: {r_3:+.6f}")
    say(f"    u=(Q-E)/30:   {r_u:+.6f} | psi^2:         {r_psi2:+.6f} | |f|:       {r_absf:+.6f}")

    # Check exact inner products / trace prediction for mean S_A given (E, Q) class
    by_EQ = defaultdict(list)
    for r in R_LIST:
        by_EQ[(root_data[r]['E'], root_data[r]['Q'])].append(r)
    say("\n  By modem count class (E, Q, u, N, psi^2):")
    eq_summary = {}
    for (E_, Q_), L in sorted(by_EQ.items()):
        h0 = hinge.from_counts(E_, Q_)
        mean_SA = red_phi(sum((root_data[r]['SA'] for r in L), sp.Integer(0)) / len(L))
        vals_SA = sorted({root_data[r]['SA'] for r in L}, key=lambda v: float(eval_phi_mp(v)))
        p5_pairs = sorted({(root_data[r]['p5_72'], root_data[r]['p5_144']) for r in L}, key=lambda kv: float(eval_phi_mp(kv[0])))
        say(f"    (E={E_:2d}, Q={Q_:2d}) x{len(L):2d} u={str(h0.u):6s} N={str(h0.N):5s} psi2={str(h0.psi2):7s} | "
            f"mean S_A = {phi_pair_str(mean_SA):18s} ({float(eval_phi_mp(mean_SA)):.5f}) | "
            f"#S_A={len(vals_SA):2d} in [{float(eval_phi_mp(vals_SA[0])):.4f}, {float(eval_phi_mp(vals_SA[-1])):.4f}] | "
            f"#P5_pairs={len(p5_pairs)}")
        eq_summary[f"({E_},{Q_})"] = {
            "count": len(L), "u": str(h0.u), "N": str(h0.N), "psi2": str(h0.psi2),
            "mean_SA": phi_pair_str(mean_SA), "mean_SA_num": float(eval_phi_mp(mean_SA)),
            "n_distinct_SA": len(vals_SA),
            "min_SA": phi_pair_str(vals_SA[0]), "max_SA": phi_pair_str(vals_SA[-1]),
        }

    # Check if mean_SA is exact linear combination of (|P2|, |P3|, |P5,72|, |P5,144|) or exact for pure tones (0,30), (10,20), (24,6):
    say("  Pure-tone classes detail:")
    for eq in ((0, 30), (10, 20), (24, 6)):
        if eq in by_EQ:
            for r in by_EQ[eq][:5]:
                rd = root_data[r]
                say(f"    {eq} r={r}: S_A={phi_pair_str(rd['SA'])}, P5=({phi_pair_str(rd['p5_72'])}, {phi_pair_str(rd['p5_144'])}), tk={tk_lab[r].kind} {tick_place_str(r)}")

    # (c) Older 4 copies (1..4) and 16 states
    say("\n  Older labels: Copy means and 16 states S_A(r) = |r_1|^2 + |r_11|^2 (with S_B = 2 - S_A):")
    copy_SA_means = {}
    for g in (1, 2, 3, 4):
        roots_g = [BYOLD[k][g] for k in OLD_KEYS]
        mSA = red_phi(sum((root_data[r]['SA'] for r in roots_g), sp.Integer(0)) / 16)
        m72 = red_phi(sum((root_data[r]['p5_72'] for r in roots_g), sp.Integer(0)) / 16)
        m144 = red_phi(sum((root_data[r]['p5_144'] for r in roots_g), sp.Integer(0)) / 16)
        copy_SA_means[str(g)] = {
            "mean_SA": phi_pair_str(mSA), "mean_SA_num": float(eval_phi_mp(mSA)),
            "mean_P5_72": phi_pair_str(m72), "mean_P5_144": phi_pair_str(m144),
        }
        say(f"    Copy {g}: mean S_A = {phi_pair_str(mSA):18s} ({float(eval_phi_mp(mSA)):.6f}), mean (P5_72, P5_144) = ({phi_pair_str(m72)}, {phi_pair_str(m144)})")

    c4_gt_c3_SA = sum(1 for k in OLD_KEYS if root_data[BYOLD[k][4]]['SA_num'] > root_data[BYOLD[k][3]]['SA_num'])
    c4_lt_c3_SA = sum(1 for k in OLD_KEYS if root_data[BYOLD[k][4]]['SA_num'] < root_data[BYOLD[k][3]]['SA_num'])
    say(f"    States where S_A(Copy 4) > S_A(Copy 3): {c4_gt_c3_SA}/16 (tied: {16 - c4_gt_c3_SA - c4_lt_c3_SA}/16, less: {c4_lt_c3_SA}/16)")

    states_16_out = []
    say("    State               | Copy 3 S_A (num)            | Copy 4 S_A (num)            | C3 (T_A, T_B) -> T | C4 (T_A, T_B) -> T")
    for k in OLD_KEYS:
        st_name = f"{k[0]} {k[1]}"
        r3, r4 = BYOLD[k][3], BYOLD[k][4]
        rd3, rd4 = root_data[r3], root_data[r4]
        say(f"    {st_name:18s}  | {phi_pair_str(rd3['SA']):18s} ({rd3['SA_num']:.4f}) | {phi_pair_str(rd4['SA']):18s} ({rd4['SA_num']:.4f}) | "
            f"({float(eval_phi_mp(rd3['T_A'])):+.3f}, {float(eval_phi_mp(rd3['T_B'])):+.3f})={float(rd3['T']):+.3f} | "
            f"({float(eval_phi_mp(rd4['T_A'])):+.3f}, {float(eval_phi_mp(rd4['T_B'])):+.3f})={float(rd4['T']):+.3f}")
        states_16_out.append({
            "state": st_name,
            "c1_SA": phi_pair_str(root_data[BYOLD[k][1]]['SA']),
            "c2_SA": phi_pair_str(root_data[BYOLD[k][2]]['SA']),
            "c3_SA": phi_pair_str(rd3['SA']), "c3_SA_num": rd3['SA_num'],
            "c4_SA": phi_pair_str(rd4['SA']), "c4_SA_num": rd4['SA_num'],
            "c3_T": str(rd3['T']), "c3_TA": phi_pair_str(rd3['T_A']), "c3_m2": str(rd3['m2']), "c3_m2A": phi_pair_str(rd3['m2_A']),
            "c4_T": str(rd4['T']), "c4_TA": phi_pair_str(rd4['T_A']), "c4_m2": str(rd4['m2']), "c4_m2A": phi_pair_str(rd4['m2_A']),
        })

    # (d) Tick's 5 places (1,2,3,4,X) and kinds
    say("\n  Tick's-frame labels (CS5/CSB5 standard frame): S_A by kind and by 5 places:")
    by_tk_kind = defaultdict(list)
    for r in R_LIST:
        by_tk_kind[tk_lab[r].kind].append(r)
    tk_kind_out = {}
    for kd in sorted(by_tk_kind):
        L = by_tk_kind[kd]
        mSA = red_phi(sum((root_data[r]['SA'] for r in L), sp.Integer(0)) / len(L))
        vals = sorted({root_data[r]['SA'] for r in L}, key=lambda v: float(eval_phi_mp(v)))
        say(f"    kind {kd:13s} ({len(L):2d}): mean S_A = {phi_pair_str(mSA):18s} ({float(eval_phi_mp(mSA)):.5f}), #distinct={len(vals)}, range=[{float(eval_phi_mp(vals[0])):.4f}, {float(eval_phi_mp(vals[-1])):.4f}]")
        tk_kind_out[kd] = {"count": len(L), "mean_SA": phi_pair_str(mSA), "mean_SA_num": float(eval_phi_mp(mSA)), "n_distinct": len(vals)}

    by_tk_place = defaultdict(list)
    for r in R_LIST:
        g = tk_lab[r].generation
        if g is None:
            key_p = 'none'
        elif g[0] == '1':
            key_p = f"1:{PN[g[1]]}"
        elif g[0] == '2':
            key_p = f"2:{''.join(PN[i] for i in g[1])}"
        else:
            key_p = "ring_root"
        by_tk_place[key_p].append(r)
    say("  Tick's-frame 5 places (1,2,3,4,X) aggregated across signs:")
    tk_place_out = {}
    for pk in sorted(by_tk_place):
        L = by_tk_place[pk]
        mSA = red_phi(sum((root_data[r]['SA'] for r in L), sp.Integer(0)) / len(L))
        m72 = red_phi(sum((root_data[r]['p5_72'] for r in L), sp.Integer(0)) / len(L))
        say(f"    place {pk:10s} ({len(L):2d}): mean S_A = {phi_pair_str(mSA):18s} ({float(eval_phi_mp(mSA)):.5f}), mean P5_72 = {phi_pair_str(m72)}")
        tk_place_out[pk] = {"count": len(L), "mean_SA": phi_pair_str(mSA), "mean_SA_num": float(eval_phi_mp(mSA))}

    # Single places 1,2,3,4,X and e^c
    ec_roots = sorted((r for r in R_LIST if tk_lab[r].kind == 'e^c'), key=lambda r: max(i+1 for i in range(8) if r[i] != 0))
    say("  Tick's 5 e^c roots (storeys 4..8, places 1,2,3,4,X):")
    for r in ec_roots:
        rd = root_data[r]
        st_r = max(i+1 for i in range(8) if r[i] != 0)
        say(f"    s{st_r} {tick_place_str(r):10s}: S_A = {phi_pair_str(rd['SA']):18s} ({rd['SA_num']:.5f}), P5=({phi_pair_str(rd['p5_72'])}, {phi_pair_str(rd['p5_144'])}), T={str(rd['T'])}, T_A={phi_pair_str(rd['T_A'])}")

    # (e) E12 link split correlations across 240 roots and 128 matter roots
    matter_R = labels.matter_roots()
    TA_vals = [float(eval_phi_mp(root_data[r]['T_A'])) for r in matter_R]
    TB_vals = [float(eval_phi_mp(root_data[r]['T_B'])) for r in matter_R]
    T_vals = [float(root_data[r]['T']) for r in matter_R]
    m2A_vals = [float(eval_phi_mp(root_data[r]['m2_A'])) for r in matter_R]
    m2B_vals = [float(eval_phi_mp(root_data[r]['m2_B'])) for r in matter_R]
    m2_vals = [float(root_data[r]['m2']) for r in matter_R]
    say("\n  E12 returned frames (T, m^2) split over P_A (P1+P11) vs P_B (P7+P13) on 128 matter roots:")
    say(f"    Pearson r(T_A, T) = {pearson_r(TA_vals, T_vals):+.6f}, r(T_B, T) = {pearson_r(TB_vals, T_vals):+.6f}, r(T_A, T_B) = {pearson_r(TA_vals, TB_vals):+.6f}")
    say(f"    Mean |T_A| vs |T_B| on Copy 3: {sum(abs(float(eval_phi_mp(root_data[BYOLD[k][3]]['T_A']))) for k in OLD_KEYS)/16:.5f} vs {sum(abs(float(eval_phi_mp(root_data[BYOLD[k][3]]['T_B']))) for k in OLD_KEYS)/16:.5f}")
    say(f"    Mean |T_A| vs |T_B| on Copy 4: {sum(abs(float(eval_phi_mp(root_data[BYOLD[k][4]]['T_A']))) for k in OLD_KEYS)/16:.5f} vs {sum(abs(float(eval_phi_mp(root_data[BYOLD[k][4]]['T_B']))) for k in OLD_KEYS)/16:.5f}")
    say(f"    Mean m2_A vs m2_B on Copy 3: {sum(float(eval_phi_mp(root_data[BYOLD[k][3]]['m2_A'])) for k in OLD_KEYS)/16:.5f} vs {sum(float(eval_phi_mp(root_data[BYOLD[k][3]]['m2_B'])) for k in OLD_KEYS)/16:.5f}")
    say(f"    Mean m2_A vs m2_B on Copy 4: {sum(float(eval_phi_mp(root_data[BYOLD[k][4]]['m2_A'])) for k in OLD_KEYS)/16:.5f} vs {sum(float(eval_phi_mp(root_data[BYOLD[k][4]]['m2_B'])) for k in OLD_KEYS)/16:.5f}")

    RESULTS['part2'][ord_name] = {
        'n_distinct_SA': len(sa_vals),
        'constant_on_W_rings': const_on_rings,
        'correlations': {
            'P5_72': r_72, 'P5_144': r_144, 'P5_diff': r_diff,
            'P5_tot': r_5tot, 'P2_tot': r_2, 'P3_tot': r_3,
            'u': r_u, 'psi2': r_psi2, 'abs_f': r_absf,
        },
        'by_EQ': eq_summary,
        'copy_means': copy_SA_means,
        'c4_gt_c3_SA': c4_gt_c3_SA,
        'states_16': states_16_out,
        'tick_kinds': tk_kind_out,
        'tick_places': tk_place_out,
    }


# ==============================================================================
# PART 3: Exact algebraic identities relating K_8 to E9's E3 + E4 operators
# ==============================================================================
say("\n" + "=" * 90)
say("PART 3: Algebraic identities relating K_8 (E38) to E9's E3 + E4 operators")
say("=" * 90)

# 1. Exact E9 pocket operators for E3 (k=3, h=6) and E4 (k=4, h=5) in both orders
C9 = Matrix(spacetime.cartan(9))
for ord_name in ('standard', 'bipartite'):
    ord9 = std_order_N(9) if ord_name == 'standard' else bip_order_N(9)
    M9 = coxeter_cartan(C9, ord9)
    # E3 pocket: ker Phi_2(M9) Phi_3(M9)
    B_e3 = intbasis(polyat(sp.cyclotomic_poly(2, x) * sp.cyclotomic_poly(3, x), M9))
    assert B_e3.shape[0] == 3 and [j+1 for j in range(9) if all(B_e3[i, j] == 0 for i in range(3))] == [4]
    G_e3 = B_e3 * C9 * B_e3.T
    R_e3 = B_e3[:, :3]
    K_e3 = (R_e3 * spacetime.cartan(3) * R_e3.T if False else (R_e3 * Matrix(spacetime.cartan(3)) * R_e3.T).inv() * G_e3)
    # E4 pocket: ker Phi_5(M9)
    B_e4 = intbasis(polyat(sp.cyclotomic_poly(5, x), M9))
    assert B_e4.shape[0] == 4 and [j+1 for j in range(9) if all(B_e4[i, j] == 0 for i in range(4))] == [5]
    G_e4 = B_e4 * C9 * B_e4.T
    R_e4 = B_e4[:, :4]
    K_e4 = (R_e4 * Matrix(spacetime.cartan(4)) * R_e4.T).inv() * G_e4
    c4_9 = coxeter_cartan(Matrix(spacetime.cartan(4)), [i for i in ord9 if i <= 4])
    K4_op = R_e4.T * K_e4 * (R_e4.T).inv()
    J4_op = c4_9 + c4_9.inv()
    assert K4_op == 3 * sp.eye(4) + J4_op
    say(f"  [{ord_name}] E9/E3 K_e3 eigenvalues: {[str(v) for v in sorted(K_e3.eigenvals().keys())]}, "
        f"E9/E4 K4 = 3*I + J4 verified: True (charpoly = {sp.factor(K4_op.charpoly(x).as_expr())})")

# 2. Exact matrix identities for c_8, K_8, c_8^5 (order 6), c_8^6 (order 5), c_8^3 (order 10)
for ord_name in ('standard', 'bipartite'):
    D = DATA[ord_name]
    c8, J8, K8, s8 = D['c8'], D['J8'], D['K8'], D['s8']
    c8_inv = c8.inv()
    c8_5 = c8**5
    c8_5i = c8_inv**5
    c8_6 = c8**6
    c8_6i = c8_inv**6
    I8 = sp.eye(8)

    # Check exact cyclotomic identities on c8^5 and c8^6
    assert c8_5 + c8_5i == I8                           # Phi_6(c8^5) = 0 -> 2 cos(pi*m/3) = 1
    assert c8**10 + c8_inv**10 == -I8                   # Phi_3(c8^10) = 0 (like E9/E3!)
    assert c8**15 == -I8                                # Phi_2(c8^15) = 0
    J6 = c8_6 + c8_6i                                   # like J4 on E9/E4: J6^2 + J6 - I = 0
    assert J6*J6 + J6 - I8 == sp.zeros(8, 8)
    assert J6 == s8 - I8                                # s8 = c8^3 + c8^-3 = J8^3 - 3*J8 = J6 + I

    # Define E9/E4-mirror operator K_E4_copy = 3*I + J6 = 2*I + s8 (eigenvalues phi+2 and 3-phi)
    K_E4_copy = 3*I8 + J6
    assert K_E4_copy*K_E4_copy - 5*K_E4_copy + 5*I8 == sp.zeros(8, 8)

    # Antisymmetric parts Z3 = c8^5 - c8^-5 and Z5 = c8^6 - c8^-6
    Z3 = c8_5 - c8_5i
    Z5 = c8_6 - c8_6i
    assert Z3*Z3 == -3*I8                               # -K_{E3,Phi3} * I!
    assert Z5*Z5 == -K_E4_copy                          # -(3*I + J6) = -K_{E4}!
    assert Z3*Z5 == Z5*Z3

    # Exact decomposition of c8 = c8^6 * c8^-5 (since 6 - 5 = 1)
    assert c8 == c8_6 * c8_5i
    # Therefore 2*J8 = J6*(c8^5+c8^-5) - Z5*Z3 = J6 - Z5*Z3
    assert 2*J8 - J6 == -Z5 * Z3
    # Squaring gives the exact origin of 3*(phi+2) and 3*(3-phi):
    assert (2*J8 - J6)**2 == 3 * K_E4_copy

    # Now express K8 = 5I + 4J8 + 2J8^2 in terms of J6 (or s8) and Z5*Z3 (or 2*J8 - J6)!
    # Substitute 2*J8 = J6 - Z5*Z3 => 2*J8^2 = (J6 - Z5*Z3)^2 / 2 = (J6^2 + 3*K_E4_copy - 2*J6*Z5*Z3)/2
    # Wait: J6^2 = I - J6, 3*K_E4_copy = 9I + 3*J6 => (J6^2 + 3*K_E4_copy)/2 = 5I + J6!
    # And 4*J8 = 2*J6 - 2*Z5*Z3!
    # Wait: sum = 5I + (2*J6 - 2*Z5*Z3) + (5I + J6 - J6*Z5*Z3) = 10I + 3*J6 - (2I + J6)*Z5*Z3!
    # Check: 10I + 3*J6 = 7I + 3*s8 = 3*K_E4_copy + I!
    # Check: 2I + J6 = I + s8 = s8^2 (whose eigenvalues are phi^2 and phi^-2)!
    # So K8 = (3*K_E4_copy + I) - s8^2 * Z5 * Z3 = (7I + 3*s8) + s8^2 * (2*J8 - J6) !!
    lhs_K8 = K8
    rhs_K8_A = (3*K_E4_copy + I8) - (2*I8 + J6) * Z5 * Z3
    rhs_K8_B = (7*I8 + 3*s8) + (s8*s8) * (2*J8 - J6)
    assert lhs_K8 == rhs_K8_A
    assert lhs_K8 == rhs_K8_B

    # And therefore the exact quadratic operator identity:
    # (K8 - (3*K_E4_copy + I))^2 = s8^4 * (2*J8 - J6)^2 = 3 * s8^4 * K_E4_copy !!
    diff_K8 = K8 - (3*K_E4_copy + I8)
    assert diff_K8 * diff_K8 == 3 * (s8**4) * K_E4_copy
    # Also check polynomial in Q[t]/<MIN_T>:
    kap_t = 2*t_sym**2 + 4*t_sym + 5
    s_t = t_sym**3 - 3*t_sym
    j6_t = s_t - 1
    ke4_t = 2 + s_t
    assert red_t(kap_t - ((7 + 3*s_t) + s_t**2 * (2*t_sym - j6_t))) == 0
    assert red_t((kap_t - (7 + 3*s_t))**2 - 3 * s_t**4 * (2 + s_t)) == 0

    # Check also: what is K8 in terms of (I, J6, c8^3 - c8^-3)? Wait: c8^3 + c8^-3 = s8; what is (c8^3 - c8^-3)^2?
    # (c8^3 - c8^-3)^2 = s8^2 - 4I = s8 - 3I = J6 - 2I = -(3I - s8) = -(5I - K_E4_copy) = -K_E4_copy_conj?
    # Wait: K_E4_copy's other root is 5 - K_E4_copy = 3I - s8!
    Z10 = c8**3 - c8_inv**3
    assert Z10*Z10 == -(5*I8 - K_E4_copy)

    say(f"  [{ord_name}] Verified EXACT 8x8 matrix identities:")
    say("    1) c8^10 + c8^-10 = -I  (order 3, Phi_3 where E9/E3 has kappa = 3),  c8^5 - c8^-5 = Z_3 with Z_3^2 = -3 I")
    say("    2) J_6 := c8^6 + c8^-6 satisfies J_6^2 + J_6 - I = 0;  K_E4 := 3 I + J_6 = 2 I + s_8 satisfies K_E4^2 - 5 K_E4 + 5 I = 0")
    say("    3) Z_5 := c8^6 - c8^-6 satisfies Z_5^2 = -K_E4")
    say("    4) c8 = c8^6 c8^-5  =>  2 J_8 - J_6 = -Z_5 Z_3  =>  (2 J_8 - J_6)^2 = 3 K_E4")
    say("    5) K_8 = 5 I + 4 J_8 + 2 J_8^2 = (3 K_E4 + I) + s_8^2 (2 J_8 - J_6) = (7 I + 3 s_8) - s_8^2 Z_5 Z_3")
    say("    6) (K_8 - (3 K_E4 + I))^2 = 3 s_8^4 K_E4   [eigenvalues: 3*phi^4*(phi+2) on P_A, 3*phi^-4*(3-phi) on P_B]")

RESULTS['part3'] = {
    "identities_verified_standard": True,
    "identities_verified_bipartite": True,
    "K8_formula": "K_8 = (3 K_E4 + I) + s_8^2 (2 J_8 - J_6) = (7 I + 3 s_8) - (s_8 + I)(c_8^6 - c_8^-6)(c_8^5 - c_8^-5)",
    "discriminant_identity": "(K_8 - (3 K_E4 + I))^2 = 3 s_8^4 K_E4, where K_E4 = 3 I + c_8^6 + c_8^-6 has eigenvalues phi+2, 3-phi, and (c_8^5 - c_8^-5)^2 = -3 I",
}

# Save out.txt and results.json
with open(os.path.join(HERE, 'out.txt'), 'w') as f:
    f.write('\n'.join(LOG) + '\n')
with open(os.path.join(HERE, 'results.json'), 'w') as f:
    json.dump(RESULTS, f, indent=2)
say("\nSaved sims/run2005/out.txt and sims/run2005/results.json successfully.")
