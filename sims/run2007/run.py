"""Run 2007: Map E38 as a complete modem — its 8 c_8-orbits, E8/chain shares (alpha, omega),
30-step wave on A_29, and order-invariance.

Exact arithmetic throughout: sympy Rationals, integer matrices, Q(phi) = Q[phi]/<phi^2 - phi - 1>
(with sqrt(5) ALWAYS written via phi, sqrt(5) = 2*phi - 1),
Q[t]/<t^4 + t^3 - 4*t^2 - 4*t + 1>, and Q[kappa]/<kappa^4 - 34*kappa^3 + 336*kappa^2 - 1294*kappa + 1711>.
mpmath (70 dps) used ONLY for display (ln, angles, numerical cross-checks).
src/python/physics/ strictly read-only.

PYTHONPATH=. .venv/bin/python sims/run2007/run.py
"""
import sys; sys.dont_write_bytecode = True
import os, json, math, time
from collections import Counter, defaultdict, deque
from fractions import Fraction as Fr
import sympy as sp
from sympy import Rational as R, Matrix, Poly, Symbol
import mpmath as mp

import physics.e8 as e8
import physics.tick as tick
import physics.labels as labels
import physics.spacetime as spacetime

mp.mp.dps = 70
HERE = os.path.dirname(os.path.abspath(__file__))
LOG = []

def say(*args):
    s = ' '.join(str(a) for a in args)
    LOG.append(s)
    print(s, flush=True)

x = Symbol('x')
t_sym = Symbol('t')
k_sym = Symbol('kappa')
phi = Symbol('phi')  # positive root of phi^2 - phi - 1 = 0; sqrt(5) = 2*phi - 1

MIN_PHI = Poly(phi**2 - phi - 1, phi, domain='QQ')
MIN_T = Poly(t_sym**4 + t_sym**3 - 4*t_sym**2 - 4*t_sym + 1, t_sym, domain='QQ')
MIN_KAP = Poly(k_sym**4 - 34*k_sym**3 + 336*k_sym**2 - 1294*k_sym + 1711, k_sym, domain='QQ')
PHI_MP = (1 + mp.sqrt(5)) / 2

def red_phi(expr):
    return sp.rem(Poly(sp.expand(expr), phi, domain='QQ'), MIN_PHI).as_expr()

def mat_red_phi(M):
    return M.applyfunc(red_phi)

def eval_phi_mp(expr):
    p = Poly(red_phi(expr), phi, domain='QQ')
    a, b = p.nth(0), p.nth(1)
    return mp.mpf(int(a.p))/mp.mpf(int(a.q)) + (mp.mpf(int(b.p))/mp.mpf(int(b.q))) * PHI_MP

def phi_str(expr):
    p = Poly(red_phi(expr), phi, domain='QQ')
    a, b = p.nth(0), p.nth(1)
    if b == 0:
        return str(a)
    if a == 0:
        return f"{b}*phi"
    return f"{a} + {b}*phi" if b > 0 else f"{a} - {-b}*phi"

def red_t(expr):
    return sp.rem(Poly(sp.expand(expr), t_sym, domain='QQ'), MIN_T).as_expr()

def eval_t_mp(expr, m):
    tv = 2 * mp.cos(2 * mp.pi * m / 30)
    p = Poly(red_t(expr), t_sym, domain='QQ')
    val = mp.mpf(0)
    for deg, c in enumerate(reversed(p.all_coeffs())):
        val += (mp.mpf(int(c.p))/mp.mpf(int(c.q))) * (tv ** deg)
    return val

def red_kap(expr):
    return sp.rem(Poly(sp.expand(expr), k_sym, domain='QQ'), MIN_KAP).as_expr()

def poly_t_to_kap(expr_t):
    """Express an element of Q[t]/<MIN_T> as an element of Q[kappa]/<MIN_KAP> via kappa = 2*t^2 + 4*t + 5."""
    kap_of_t = 2*t_sym**2 + 4*t_sym + 5
    # Build 4x4 change-of-basis matrix from {1, kap, kap^2, kap^3} to {1, t, t^2, t^3}
    cols = []
    cur = sp.Integer(1)
    for _ in range(4):
        p = Poly(red_t(cur), t_sym, domain='QQ')
        cols.append([p.nth(d) for d in range(4)])
        cur = red_t(cur * kap_of_t)
    M = Matrix(cols).T
    assert M.det() != 0
    pt = Poly(red_t(expr_t), t_sym, domain='QQ')
    rhs = Matrix([pt.nth(d) for d in range(4)])
    sol = M.LUsolve(rhs)
    return sum(sol[d] * k_sym**d for d in range(4))

# ------------------------------------------------------------------ Core helpers
C8 = Matrix(e8.CARTAN.tolist())
R_LIST = list(e8.ROOTS)
R_SET = set(R_LIST)
R8_SP = [Matrix(8, 1, list(r)) for r in R_LIST]

def sto(r):
    return max(i + 1 for i in range(8) if r[i] != 0)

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

def std_order_tick():
    return tuple(tick.STANDARD_ORDER)  # (4, 2, 3, 5, 1, 6, 7, 8, 0)

def bip_order_tick():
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

# ------------------------------------------------------------------ Labels & special sets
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

def tick_place_nosign(r):
    g = tk_lab[r].generation
    if g is None:
        return '-'
    if g[0] == '1':
        return f"1:{PN[g[1]]}"
    if g[0] == '2':
        return f"2:{''.join(PN[i] for i in g[1])}"
    if g[0] == 'r':
        return f"r:{PN[g[1]]}>{PN[g[2]]}"
    return str(g)

BYOLD = {}
for r in labels.matter_roots():
    l = old_lab[r]
    if l.generation and l.generation > 0:
        BYOLD.setdefault((l.kind, str(l.colour), str(l.T3)), {})[l.generation] = r
KIND_ORD = {'nu': 0, 'e': 1, 'u': 2, 'd': 3, 'nu^c': 4, 'e^c': 5, 'u^c': 6, 'd^c': 7}
OLD_KEYS = sorted(BYOLD.keys(), key=lambda k: (KIND_ORD[k[0]], k[1], k[2]))
assert len(OLD_KEYS) == 16

HALF_TURN_6_STATES = {
    ('e', '(0, 0)', '-1/2'),
    ('e^c', '(0, 0)', '0'),
    ('nu^c', '(0, 0)', '0'),
    ('u', '(1, 0)', '1/2'),
    ('u^c', '(-1, 0)', '0'),
    ('d', '(0, -1)', '-1/2'),
}

# Plastic-divisible A_5 roots and their reversals (from run2000) in any W order
def plastic_sets(w_ord):
    p_plas = Poly(x**3 - x - 1, x, domain='ZZ')
    p_rev = Poly(x**3 + x**2 - 1, x, domain='ZZ')
    plas_std, plas_rev = set(), set()
    for r in R_LIST:
        g = tick.bits(r, w_ord)
        B_poly = Poly([g[t_] for t_ in range(30)], x, domain='ZZ')  # sum g_t x^(29-t)
        if sp.rem(B_poly, p_plas) == 0:
            plas_std.add(r)
        if sp.rem(B_poly, p_rev) == 0:
            plas_rev.add(r)
    assert len(plas_std) == 30 and len(plas_rev) == 30
    plas_A4 = {r for r in plas_std if sto(r) <= 7}
    assert len(plas_A4) == 20
    return plas_std, plas_rev, plas_A4

PLAS_STD, PLAS_STD_REV, PLAS_STD_A4 = plastic_sets(std_order_tick())
PLAS_BIP, PLAS_BIP_REV, PLAS_BIP_A4 = plastic_sets(bip_order_tick())

# Galois automorphism sigma of Q[t]/<MIN_T> sending m=1 -> m=7 -> m=11 -> m=13 -> m=1
# Note: cos(2*pi*7/30) = cos(2*pi*7/30), 2*cos(14*pi/30) = T_7(t/2)*2? Or let's find poly s(t) with s(t_1) = t_7!
# Wait: T_7(cos a) = 64 c^7 - 112 c^5 + 56 c^3 - 7 c, so 2*T_7(t/2) = t^7 - 7 t^5 + 14 t^3 - 7 t!
sigma_expr = red_t(t_sym**7 - 7*t_sym**5 + 14*t_sym**3 - 7*t_sym)
# Verify cycle 1 -> 7 -> 11 (=19) -> 13 (=17) -> 1 numerically and algebraically
assert red_t(sigma_expr.subs(t_sym, sigma_expr).subs(t_sym, sigma_expr).subs(t_sym, sigma_expr) - t_sym) == 0
# Let's check order on m = 1, 7, 11, 13:
# At m=1: 7*1 = 7. At m=7: 7*7 = 49 = 30 + 19 -> cos(19*2pi/30) = cos(11*2pi/30).
# At m=11: 7*11 = 77 = 60 + 17 -> cos(13*2pi/30). At m=13: 7*13 = 91 -> 1.

# ------------------------------------------------------------------ Build order structure
def build_order(ord_name):
    if ord_name == 'standard':
        c8_ord = std_order_N(8)
        w_ord = std_order_tick()
        c38_ord = std_order_N(38)
    elif ord_name == 'bipartite':
        c8_ord = [i for i in bip_order_N(8)]
        w_ord = bip_order_tick()
        c38_ord = bip_order_N(38)
    else:
        raise ValueError(ord_name)

    c8 = coxeter_cartan(C8, c8_ord)
    W = Matrix(tick.tick_matrix(w_ord).tolist())
    assert (c8.T * C8 * c8 == C8) and (W.T * C8 * W == C8)

    c8_inv = c8.inv()
    J8 = c8 + c8_inv
    K8 = 5 * sp.eye(8) + 4 * J8 + 2 * J8 * J8
    K8_inv = K8.inv()
    K8_inv2 = K8_inv * K8_inv
    s8 = c8**3 + c8_inv**3  # eigenvalues phi (m=1,11) and 1-phi (m=7,13)
    inv_sqrt5 = (2*phi - 1) / 5
    Pi_A = mat_red_phi(inv_sqrt5 * (s8 + (phi - 1) * sp.eye(8)))
    Pi_B = mat_red_phi(inv_sqrt5 * (phi * sp.eye(8) - s8))

    # Plane projector Pi_t in Q[t]/<MIN_T>
    d_min = Poly(4*t_sym**3 + 3*t_sym**2 - 8*t_sym - 4, t_sym, domain='QQ')
    inv_d = sp.invert(d_min, MIN_T, domain='QQ').as_expr()
    c0_t = red_t((t_sym**3 + t_sym**2 - 4*t_sym - 4) * inv_d)
    c1_t = red_t((t_sym**2 + t_sym - 4) * inv_d)
    c2_t = red_t((t_sym + 1) * inv_d)
    c3_t = red_t(inv_d)
    I8 = sp.eye(8)
    J8_2 = J8 * J8
    J8_3 = J8_2 * J8
    Pi_t = c0_t * I8 + c1_t * J8 + c2_t * J8_2 + c3_t * J8_3
    Q_t = (C8 * Pi_t).applyfunc(red_t)

    # E38 pocket P = ker Phi_30(c_38)
    C38 = Matrix(spacetime.cartan(38))
    M38 = coxeter_cartan(C38, c38_ord)
    Phi30 = sp.cyclotomic_poly(30, x)
    B38 = intbasis(polyat(Phi30, M38))
    assert B38.shape == (8, 38)
    assert [j + 1 for j in range(38) if all(B38[i, j] == 0 for i in range(8))] == [9]
    G38 = B38 * C38 * B38.T
    Rk = B38[:, :8]
    assert Rk.rank() == 8
    G8 = Rk * C8 * Rk.T
    assert (Rk.T * (G8.inv() * G38) * (Rk.T).inv()) == K8
    # Exact projector Pi_P onto P in E38: Pi_P = B38.T * G38.inv() * B38 * C38
    G38_inv = G38.inv()
    Pi_P_38 = B38.T * G38_inv * B38 * C38
    assert Pi_P_38 * Pi_P_38 == Pi_P_38
    # Verify exact reduction of Pi_P on E8 vectors r -> (r, 0...):
    # Pi_P * [r; 0] = B38.T * (Rk.T).inv() * K8_inv * r
    Lift_from_u = B38.T * (Rk.T).inv()  # 38 x 8 rational matrix: u in E8 -> (u, 0, w) in P!
    assert Lift_from_u[:8, :] == sp.eye(8)
    assert all(Lift_from_u[8, j] == 0 for j in range(8))
    assert Pi_P_38[:, :8] == Lift_from_u * K8_inv
    assert M38 * Lift_from_u == Lift_from_u * c8

    # E38 links n_1..n_30 for comparison with CRY-684
    L38 = Matrix([list(v) for v in spacetime.null_links(38)])  # 30 x 38

    return dict(
        ord_name=ord_name, c8_ord=c8_ord, w_ord=w_ord, c38_ord=c38_ord,
        c8=c8, c8_inv=c8_inv, W=W, J8=J8, K8=K8, K8_inv=K8_inv, K8_inv2=K8_inv2,
        s8=s8, Pi_A=Pi_A, Pi_B=Pi_B, Pi_t=Pi_t, Q_t=Q_t,
        C38=C38, M38=M38, B38=B38, G38=G38, Rk=Rk, Pi_P_38=Pi_P_38, Lift_from_u=Lift_from_u, L38=L38
    )

say("Run 2007: Mapping E38 as a complete modem")
t_start = time.time()
ORD = {nm: build_order(nm) for nm in ('standard', 'bipartite')}
say(f"Built exact E8/E9/E38 operators for standard and bipartite orders ({time.time()-t_start:.2f}s).")

RESULTS = {"part1": {}, "part2": {}, "part3": {}, "part4": {}}

# ==============================================================================
# PART 1: All 8 c_8-orbits of 30 roots in E8
# ==============================================================================
say("\n" + "=" * 95)
say("PART 1: All 8 c_8-orbits of 30 roots in E8 (standard and bipartite orders)")
say("=" * 95)

# Precompute kappa roots numerically for display sorting
kap_poly_rts = sorted([mp.mpf(str(z)) for z in Poly(MIN_KAP, k_sym).nroots(n=70)])
kap_by_m_num = {}
for m in (1, 7, 11, 13):
    tv = 2 * mp.cos(2 * mp.pi * m / 30)
    kap_by_m_num[m] = 2*tv*tv + 4*tv + 5

for ord_name in ('standard', 'bipartite'):
    D = ORD[ord_name]
    c8 = D['c8']
    C38 = D['C38']
    K8_inv = D['K8_inv']
    K8_inv2 = D['K8_inv2']
    Q_t = D['Q_t']
    Lift = D['Lift_from_u']
    w_ord = D['w_ord']

    # Orbits of c_8 on the 240 roots
    import numpy as np
    c8_np = np.array(c8.tolist(), dtype=np.int64)
    raw_orbs = e8.orbits(c8_np)
    assert len(raw_orbs) == 8 and all(len(o) == 30 for o in raw_orbs)
    for o in raw_orbs:
        assert all(e8.neg(r) in o for r in o)
        # Check c_8^15 r == -r
        for r in o:
            idx_r = o.index(r)
            assert o[(idx_r + 15) % 30] == e8.neg(r)

    # Exact quantities for every root (verify constancy on each orbit!)
    c8_3 = c8**3
    Q_SA = mat_red_phi(C8 * D['Pi_A'])
    Q_SB = mat_red_phi(C8 * D['Pi_B'])

    orb_records = []
    for raw_o in raw_orbs:
        r0 = raw_o[0]
        v0 = Matrix(8, 1, list(r0))
        n_exact = sp.Rational((v0.T * C8 * K8_inv * v0)[0])
        uu_exact = sp.Rational((v0.T * C8 * K8_inv2 * v0)[0])
        ww_exact = n_exact - uu_exact
        # Direct E38 check on r0: v = Lift * K8_inv * v0 = (u, 0, w)
        v_38 = Lift * (K8_inv * v0)
        u_38 = v_38[:8, :]
        w_38 = v_38[9:, :]
        CA29 = C38[9:, 9:]
        assert u_38 == K8_inv * v0
        assert v_38[8, 0] == 0
        assert sp.Rational((v_38.T * C38 * v_38)[0]) == n_exact
        assert sp.Rational((u_38.T * C8 * u_38)[0]) == uu_exact
        assert sp.Rational((w_38.T * CA29 * w_38)[0]) == ww_exact

        alpha_exact = uu_exact / n_exact
        omega_exact = ww_exact / n_exact
        assert alpha_exact + omega_exact == 1
        N38_exact = alpha_exact / omega_exact
        # Mercator height phi_38 = (1/2) ln(omega/alpha)
        om_over_al = omega_exact / alpha_exact
        phi38_num = mp.mpf('0.5') * mp.log(mp.mpf(int(om_over_al.p)) / mp.mpf(int(om_over_al.q)))

        # 4-plane weights in Q[t]/<MIN_T> and Q[kappa]/<MIN_KAP>
        rt_poly = red_t((v0.T * Q_t * v0)[0])
        rkap_poly = red_kap(poly_t_to_kap(rt_poly))
        r2_num = {m: eval_t_mp(rt_poly, m) for m in (1, 7, 11, 13)}
        # Verify sum |r_m|^2 = 2, sum |r_m|^2 / kap_m = n_exact, sum |r_m|^2 / kap_m^2 = uu_exact
        assert abs(sum(r2_num.values()) - 2) < mp.mpf(10)**(-55)
        assert abs(sum(r2_num[m] / kap_by_m_num[m] for m in (1, 7, 11, 13)) - mp.mpf(int(n_exact.p))/mp.mpf(int(n_exact.q))) < mp.mpf(10)**(-55)
        assert abs(sum(r2_num[m] / (kap_by_m_num[m]**2) for m in (1, 7, 11, 13)) - mp.mpf(int(uu_exact.p))/mp.mpf(int(uu_exact.q))) < mp.mpf(10)**(-55)

        ip3 = int((v0.T * C8 * c8_3 * v0)[0])
        SA_exact = red_phi((v0.T * Q_SA * v0)[0])
        SB_exact = red_phi((v0.T * Q_SB * v0)[0])
        assert SA_exact == red_phi(1 + sp.Rational(2*ip3 - 1, 5) * (2*phi - 1))

        # Verify constancy across ALL 30 roots in the orbit
        for rr in raw_o[1:]:
            vr = Matrix(8, 1, list(rr))
            assert sp.Rational((vr.T * C8 * K8_inv * vr)[0]) == n_exact
            assert sp.Rational((vr.T * C8 * K8_inv2 * vr)[0]) == uu_exact
            assert red_t((vr.T * Q_t * vr)[0]) == rt_poly
            assert int((vr.T * C8 * c8_3 * vr)[0]) == ip3

        orb_records.append(dict(
            roots=raw_o, r0=r0, n=n_exact, uu=uu_exact, ww=ww_exact,
            alpha=alpha_exact, omega=omega_exact, N38=N38_exact, phi38_num=phi38_num,
            rt_poly=rt_poly, rkap_poly=rkap_poly, r2_num=r2_num,
            ip3=ip3, SA=SA_exact, SB=SB_exact
        ))

    # Sort canonically by n(r)
    orb_records.sort(key=lambda d: d['n'])
    assert len({d['n'] for d in orb_records}) == 8

    # Check Galois quartets via sigma_expr: t -> t^7 - 7t^5 + 14t^3 - 7t
    # Note: if p(t) is the 4-plane polynomial of an orbit, sigma(p) gives another orbit's polynomial!
    poly_to_oidx = {d['rt_poly']: i for i, d in enumerate(orb_records)}
    assert len(poly_to_oidx) == 8
    galois_cycles = []
    seen_gal = set()
    for i in range(8):
        if i in seen_gal:
            continue
        cyc = []
        cur_p = orb_records[i]['rt_poly']
        for _ in range(4):
            idx_cur = poly_to_oidx[cur_p]
            cyc.append(idx_cur)
            seen_gal.add(idx_cur)
            cur_p = red_t(cur_p.subs(t_sym, sigma_expr))
        assert cur_p == orb_records[i]['rt_poly']
        galois_cycles.append(cyc)

    say(f"\n--- Order: {ord_name} ---")
    say("Galois Z_4 cycles under sigma (m: 1 -> 7 -> 11 -> 13 -> 1):", galois_cycles)
    say("  (Verified exact constancy of n, <u,u>, <w,w>, alpha, omega, N_38, |r_m|^2, <r,c8^3 r> on every 30-root orbit)")
    say("\n  Orb | n(r) = <v,v>     | <u,u> = <r,K8^-2 r> | <w,w>            | alpha      | omega      | N_38 = a/w | phi_38    | ip3 | S_A")
    say("  " + "-" * 130)

    part1_orbs_json = []
    for idx, d in enumerate(orb_records):
        al_f = float(mp.mpf(int(d['alpha'].p))/mp.mpf(int(d['alpha'].q)))
        om_f = float(mp.mpf(int(d['omega'].p))/mp.mpf(int(d['omega'].q)))
        N_f = float(mp.mpf(int(d['N38'].p))/mp.mpf(int(d['N38'].q)))
        n_f = float(mp.mpf(int(d['n'].p))/mp.mpf(int(d['n'].q)))
        say(f"  O{idx}  | {str(d['n']):16s} ({n_f:.6f}) | {str(d['uu']):18s} | {str(d['ww']):18s} | {al_f:.8f} | {om_f:.8f} | {N_f:.8f} | {float(d['phi38_num']):.7f} |  {d['ip3']}  | {phi_str(d['SA'])}")
        say(f"      exact alpha = {d['alpha']},  omega = {d['omega']},  N_38 = {d['N38']}")
        say(f"      |r_m|^2 (m=1, 7, 11, 13) = ({mp.nstr(d['r2_num'][1],10)}, {mp.nstr(d['r2_num'][7],10)}, {mp.nstr(d['r2_num'][11],10)}, {mp.nstr(d['r2_num'][13],10)})")
        say(f"      |r_m|^2 in Q[t]:     {d['rt_poly']}")
        say(f"      |r_m|^2 in Q[kappa]: {d['rkap_poly']}")

        # Classify contents of this orbit
        rset = set(d['roots'])
        has_theta = (e8.THETA in rset)
        # Older labels: copies 1..4 (16 states) and -1..-4, plus non-matter
        old_pos_copies = defaultdict(list)
        old_neg_copies = defaultdict(list)
        old_gauge = Counter()
        for rr in d['roots']:
            ol = old_lab[rr]
            if ol.generation and ol.generation > 0:
                old_pos_copies[ol.generation].append(f"{ol.kind}{ol.colour}")
            elif ol.generation and ol.generation < 0:
                old_neg_copies[ol.generation].append(f"{ol.kind}{ol.colour}")
            else:
                old_gauge[ol.kind] += 1

        # Tick labels (standard CS5/CSB5)
        tk_kinds = Counter(tk_lab[rr].kind for rr in d['roots'])
        tk_places_count = Counter(tick_place_nosign(rr) for rr in d['roots'])
        tk_kind_place = Counter((tk_lab[rr].kind, tick_place_nosign(rr)) for rr in d['roots'])

        # (E, Q) modem count classes under w_ord
        eq_counts = Counter(tick.counts(rr, w_ord) for rr in d['roots'])

        # Plastic A5 roots (both std and bip own)
        in_plas_std = len(rset & PLAS_STD)
        in_plas_std_A4 = len(rset & PLAS_STD_A4)
        in_plas_std_rev = len(rset & PLAS_STD_REV)
        in_plas_bip = len(rset & PLAS_BIP)
        in_plas_bip_A4 = len(rset & PLAS_BIP_A4)

        say(f"      +-theta: {has_theta} | older pos copies: { {c: len(old_pos_copies[c]) for c in sorted(old_pos_copies)} } | gauge: {dict(sorted(old_gauge.items()))}")
        say(f"      tick kinds: {dict(sorted(tk_kinds.items()))}")
        say(f"      tick places: {dict(sorted(tk_places_count.items()))}")
        say(f"      (E, Q) in {ord_name}: {dict(sorted(eq_counts.items()))}")
        say(f"      plastic A5 (std): {in_plas_std} (A4: {in_plas_std_A4}, sto8: {in_plas_std - in_plas_std_A4}), rev_std: {in_plas_std_rev}; plastic A5 (bip): {in_plas_bip} (A4: {in_plas_bip_A4})")

        part1_orbs_json.append(dict(
            orbit=idx,
            r0=list(d['r0']),
            has_pm_theta=has_theta,
            n_exact=str(d['n']), n_float=n_f,
            uu_exact=str(d['uu']), ww_exact=str(d['ww']),
            alpha_exact=str(d['alpha']), alpha_float=al_f,
            omega_exact=str(d['omega']), omega_float=om_f,
            N38_exact=str(d['N38']), N38_float=N_f,
            phi38_float=float(d['phi38_num']),
            r2_by_m={str(m): mp.nstr(d['r2_num'][m], 18) for m in (1, 7, 11, 13)},
            r2_poly_t=str(d['rt_poly']),
            r2_poly_kappa=str(d['rkap_poly']),
            ip3=d['ip3'], SA=phi_str(d['SA']), SB=phi_str(d['SB']),
            older_pos_counts={str(c): len(old_pos_copies[c]) for c in sorted(old_pos_copies)},
            older_pos_states={str(c): sorted(old_pos_copies[c]) for c in sorted(old_pos_copies)},
            older_gauge=dict(sorted(old_gauge.items())),
            tick_kinds=dict(sorted(tk_kinds.items())),
            tick_places=dict(sorted(tk_places_count.items())),
            eq_counts={str(k): v for k, v in sorted(eq_counts.items())},
            plastic_std=in_plas_std, plastic_std_A4=in_plas_std_A4, plastic_std_rev=in_plas_std_rev,
            plastic_bip=in_plas_bip, plastic_bip_A4=in_plas_bip_A4,
        ))

    # Full 16-state x 4-copy -> orbit map
    say(f"\n  Older 16 states x Copies 1..4 -> Orbit O_0..O_7 ({ord_name}):")
    root_to_orb = {rr: idx for idx, d in enumerate(orb_records) for rr in d['roots']}
    copy_state_table = {}
    for key in OLD_KEYS:
        st_name = f"{key[0]} {key[1]}"
        orbs_14 = [root_to_orb[BYOLD[key][g]] for g in (1, 2, 3, 4)]
        ht_mark = "*" if key in HALF_TURN_6_STATES else " "
        say(f"   {ht_mark} {st_name:18s}: C1..C4 -> {orbs_14}")
        copy_state_table[st_name] = orbs_14

    RESULTS['part1'][ord_name] = dict(
        galois_cycles=galois_cycles,
        orbits=part1_orbs_json,
        copy_state_table=copy_state_table,
    )

# Verify standard vs bipartite multiset identity of orbits
assert [d['n_exact'] for d in RESULTS['part1']['standard']['orbits']] == [d['n_exact'] for d in RESULTS['part1']['bipartite']['orbits']]
assert [d['alpha_exact'] for d in RESULTS['part1']['standard']['orbits']] == [d['alpha_exact'] for d in RESULTS['part1']['bipartite']['orbits']]
assert [d['r2_poly_t'] for d in RESULTS['part1']['standard']['orbits']] == [d['r2_poly_t'] for d in RESULTS['part1']['bipartite']['orbits']]
say("\nVERIFIED: Standard and bipartite orders give IDENTICAL sorted 8-orbit invariants (n, <u,u>, <w,w>, alpha, omega, N_38, |r_m|^2, S_A).")


# ==============================================================================
# PART 2: Explain the 370/1711 nexus orbit
# ==============================================================================
say("\n" + "=" * 95)
say("PART 2: Explaining the 370/1711 nexus orbit O_0 (containing +-theta)")
say("=" * 95)

for ord_name in ('standard', 'bipartite'):
    D = ORD[ord_name]
    c8, c8_inv, W, K8 = D['c8'], D['c8_inv'], D['W'], D['K8']
    w_ord = D['w_ord']
    say(f"\n--- Nexus orbit O_0 in {ord_name} order ---")

    # 1. Exact outer-product identity: sum_{k=0}^{29} (c_8^k theta)(c_8^k theta)^T C8 == K8 - I
    th_col = Matrix(8, 1, list(e8.THETA))
    sum_outer = sp.zeros(8, 8)
    orb_theta = []
    cur = th_col
    for k in range(30):
        orb_theta.append(tuple(int(cur[i, 0]) for i in range(8)))
        sum_outer += cur * (cur.T * C8)
        cur = c8 * cur
    assert cur == th_col
    assert sum_outer == K8 - sp.eye(8)
    say("  1) Verified EXACT matrix identity: sum_{k=0}^{29} (c_8^k theta)(c_8^k theta)^T C_8 == K_8 - I_8")

    # Verify |theta_m|^2 = (kappa_m - 1)/15 from Q[t]/<MIN_T>
    rt_th = red_t((th_col.T * D['Q_t'] * th_col)[0])
    rkap_th = red_kap(poly_t_to_kap(rt_th))
    assert rkap_th == (k_sym - 1) / 15
    say(f"  2) Verified EXACT 4-plane weight in O_0: |r_m|^2 = {rkap_th} = (kappa_m - 1)/15; n(r) = (4 - sum 1/kappa_m)/15 = (4 - 1294/1711)/15 = 370/1711")

    # 3. Walk along k = 0..29 of O_0 = {c_8^k theta}
    say("  3) Complete 30-root enumeration r_k = c_8^k theta (k = 0..29):")
    nexus_rows = []
    ec_indices = []
    ebar_indices = []
    c4_indices = []
    for k in range(30):
        rk = orb_theta[k]
        ol = old_lab[rk]
        tl = tk_lab[rk]
        old_s = f"{ol.kind}{ol.colour} C{ol.generation}" if ol.generation else ol.kind
        tk_s = f"{tl.kind} {tick_place_str(rk)}"
        eq_s = tick.counts(rk, w_ord)
        f_day = tick.day_sum(rk, w_ord)
        ip_th = e8.inner(rk, e8.THETA)
        if tl.kind == 'e^c':
            ec_indices.append((k, sto(rk), tick_place_nosign(rk)))
        if tl.kind == 'ebar':
            ebar_indices.append((k, sto(rk), tick_place_nosign(rk)))
        if ol.generation == 4:
            c4_indices.append((k, ol.kind, str(ol.colour), (ol.kind, str(ol.colour), str(ol.T3)) in HALF_TURN_6_STATES))
        say(f"     k={k:2d} | sto={sto(rk)} <r,th>={ip_th:+2d} f={f_day:+3d} {str(eq_s):8s} | old: {old_s:26s} | tick: {tk_s:22s} | {rk}")
        nexus_rows.append(dict(
            k=k, root=list(rk), sto=sto(rk), ip_theta=ip_th, f=f_day, EQ=list(eq_s),
            old_kind=ol.kind, old_gen=ol.generation, old_col=str(ol.colour),
            tick_kind=tl.kind, tick_place=tick_place_str(rk),
        ))

    say(f"  Summary in O_0 ({ord_name}):")
    say(f"    +-theta at k = 0, 15")
    say(f"    tick e^c at (k, sto, place): {ec_indices}")
    say(f"    tick ebar at (k, sto, place): {ebar_indices}")
    say(f"    older Copy 4 states at (k, kind, col, is_half_turn_6): {c4_indices}")

    # 4. Algebraic pinning of why tick e^c and Copy 4 half-turn 6 sit in O_0!
    # Check W vs c_8 relation: W = s_theta c_8 in standard; W = s_{s8(theta)} c_8 in bipartite!
    S0 = Matrix(e8.S[0].tolist())
    S8 = Matrix(e8.S[8].tolist())
    if ord_name == 'standard':
        assert W == S0 * c8
        closing_v = th_col
    else:
        assert W == (S8 * S0 * S8) * c8
        closing_v = S8 * th_col

    # Check how c_8^6 vs W^6 acts on tick e^c (and which root is c_8^-1(theta) etc.)
    if ord_name == 'standard':
        # Check which k is e^c place 4 (sto 8) and how the other 4 e^c sit
        # Wait: let's compute s_theta(c_8^k theta) for all k=0..29 and W(c_8^k theta)!
        s0_on_O0 = []
        W_on_O0 = []
        for k, rk in enumerate(orb_theta):
            rk_s0 = e8.act(e8.S[0], rk)
            rk_W = e8.act(np.array(W.tolist(), dtype=np.int64), rk)
            j_s0 = orb_theta.index(rk_s0) if rk_s0 in orb_theta else None
            j_W = orb_theta.index(rk_W) if rk_W in orb_theta else None
            s0_on_O0.append((k, j_s0))
            W_on_O0.append((k, j_W))
        say("  4) Standard-order algebraic mechanism inside O_0:")
        say("     W_std = s_theta * c_{8,std}. On O_0, s_theta preserves O_0 at k -> j:", [p for p in s0_on_O0 if p[1] is not None])
        say("     W_std preserves O_0 at k -> j:", [p for p in W_on_O0 if p[1] is not None])
        # Check if {c_8^k theta} at k in e^c is generated by W_std^6 from ONE root, e.g. c_8^-1(theta) or similar!
        # Wait: check c_8^-1(theta) and s_8(theta)!
        for label_sp, v_sp in (("c_8(theta)", orb_theta[1]), ("c_8^-1(theta)", orb_theta[29]), ("c_8^2(theta)", orb_theta[2]), ("c_8^-2(theta)", orb_theta[28]), ("s_8(theta)", e8.act(e8.S[8], e8.THETA))):
            tl_sp = tk_lab[v_sp]
            ol_sp = old_lab[v_sp]
            in_O0 = orb_theta.index(v_sp) if v_sp in orb_theta else None
            say(f"     {label_sp:14s}: k={in_O0}, old=({ol_sp.kind}, C{ol_sp.generation}, {ol_sp.colour}), tick=({tl_sp.kind}, {tick_place_str(v_sp)})")

    # Check the 6 Copy-4 states in O_0: what defines them in terms of D5 weights, W, C4, or <r, c8^t theta>?
    # Note: in BOTH standard and bipartite, let's check which Copy 4 states are in O_0, and compare with Copy 3!
    c4_all_in_O0 = [key for key in OLD_KEYS if BYOLD[key][4] in orb_theta]
    c3_all_in_O0 = [key for key in OLD_KEYS if BYOLD[key][3] in orb_theta]
    c2_all_in_O0 = [key for key in OLD_KEYS if BYOLD[key][2] in orb_theta]
    c1_all_in_O0 = [key for key in OLD_KEYS if BYOLD[key][1] in orb_theta]
    say(f"  5) Older states in O_0 ({ord_name}):")
    say(f"     Copy 1 ({len(c1_all_in_O0)}): {[f'{k[0]}{k[1]}' for k in c1_all_in_O0]}")
    say(f"     Copy 2 ({len(c2_all_in_O0)}): {[f'{k[0]}{k[1]}' for k in c2_all_in_O0]}")
    say(f"     Copy 3 ({len(c3_all_in_O0)}): {[f'{k[0]}{k[1]}' for k in c3_all_in_O0]}")
    say(f"     Copy 4 ({len(c4_all_in_O0)}): {[f'{k[0]}{k[1]}' for k in c4_all_in_O0]}")

    # Check C4, s_8, s_7, s_0 on Copy 4 states in O_0 and relation to tick/day/y!
    if ord_name == 'standard':
        # Check which Copy 4 states equal -c_8^k theta or C4(...)!
        # Wait: Copy 4 has c_678 = (-3,-2,-1). What are the coordinates of the 6 Copy 4 states in O_0?
        # Also check: why are the 6 half-turn states EXACTLY the 6 Copy 4 states in O_0?!
        # Remember in run2000/run1998: half-turn ladder on 1->2->3 means y(C2)-y(C1) = -1/2, y(C3)-y(C2) = -1/2!
        # Wait: what is C4 on Copy 4? Look at src/python/physics/tick.py: C4 = s_0 s_8 s_7!
        # What is C4(Copy 4) -> Copy 1! Wait: C4 cycles 1 -> 2 -> 3 -> 4 -> 1 or 1 -> 3 -> 4 -> 2 -> 1? Let's check!
        C4_np = tick.turn_of_four()
        for key in c4_all_in_O0:
            r4 = BYOLD[key][4]
            r1 = BYOLD[key][1]
            r2 = BYOLD[key][2]
            r3 = BYOLD[key][3]
            # Check images of r4 under C4, W, s_0, s_8, s_7
            k4 = orb_theta.index(r4)
            # Check day sums f(r1..r4) and bits g_t(r4)
            fs = [tick.day_sum(rr, w_ord) for rr in (r1, r2, r3, r4)]
            say(f"     C4-HT6 {key[0]:4s}{key[1]:8s}: k={k4:2d}, f(C1..C4)={fs}, tick(C4)=({tk_lab[r4].kind}, {tick_place_str(r4)}), tick(C1..C3)=({tk_lab[r1].kind},{tk_lab[r2].kind},{tk_lab[r3].kind})")

    RESULTS['part2'][ord_name] = dict(
        ec_indices=ec_indices,
        ebar_indices=ebar_indices,
        copy4_in_O0=[f"{k[0]} {k[1]}" for k in c4_all_in_O0],
        copy3_in_O0=[f"{k[0]} {k[1]}" for k in c3_all_in_O0],
        copy2_in_O0=[f"{k[0]} {k[1]}" for k in c2_all_in_O0],
        copy1_in_O0=[f"{k[0]} {k[1]}" for k in c1_all_in_O0],
        nexus_rows=nexus_rows,
    )

# Deeper algebraic check in standard order: WHY are those exact 6 states in O_0 AND half-turn states, and WHY are all 5 e^c in O_0?
say("\n--- Part 2 Algebraic Deep-Dive (Standard Order) ---")
D_std = ORD['standard']
c8_std = D_std['c8']
W_std = D_std['W']
orb0_std = [tuple(int(v) for v in (c8_std**k * Matrix(8, 1, list(e8.THETA)))) for k in range(30)]
# Check action of c_8 on CS5 and CSB5!
CS5_m = Matrix([list(c) for c in labels.CS5])   # 5 x 8 (5 c_i)
CSB5_m = Matrix([list(c) for c in labels.CSB5]) # 5 x 8 (5 c'_a)
# Wait: what is <theta, CS5> and <theta, CSB5>?
th_y5 = labels._y(e8.THETA, labels.CS5)
th_yb5 = labels._y(e8.THETA, labels.CSB5)
say("  theta in CS5 (y_0..y_4):", [str(v) for v in th_y5], "; in CSB5 (y'_0..y'_4):", [str(v) for v in th_yb5])
say("  theta tick label:", tk_lab[e8.THETA])
# Check e^c_s (s=4..8) differences and c_8 powers vs W powers:
ec_std = sorted((r for r in R_LIST if tk_lab[r].kind == 'e^c'), key=sto)
say("  5 e^c roots in O_0: k in", [orb0_std.index(r) for r in ec_std], "(for sto 4, 5, 6, 7, 8)")
# Check W_std vs c_{8,std} on each e^c_s!
for r in ec_std:
    k_r = orb0_std.index(r)
    Wr = e8.act(np.array(W_std.tolist(), dtype=np.int64), r)
    W6r = e8.act(np.linalg.matrix_power(np.array(W_std.tolist(), dtype=np.int64), 6), r)
    c8r = orb0_std[(k_r + 1) % 30]
    say(f"    e^c sto={sto(r)} {tick_place_str(r):8s} (k={k_r:2d}): W(r) in O_0? {orb0_std.index(Wr) if Wr in orb0_std else None}; W^6(r) in O_0? {orb0_std.index(W6r) if W6r in orb0_std else None}; <c8(r), theta>={e8.inner(c8r, e8.THETA)}")

# Reversal R_std, C4 carriers, and exact B1760 bit polynomial identities for HT6
say("  C4 carriers and reversal R_std mechanism:")
for g1, g2 in ((1, 2), (2, 3), (3, 4)):
    diffs = {tuple(b - a for a, b in zip(BYOLD[key][g1], BYOLD[key][g2])) for key in OLD_KEYS}
    say(f"    Carrier C{g2} - C{g1} (constant over all 16 states): {diffs}")

# Reversal R_std: g_t(R_std a) = g_{(1-t) mod 30}(a)
bits_std = {r: tick.bits(r, D_std['w_ord']) for r in R_LIST}
bmap_std = {bits_std[r]: r for r in R_LIST}
R_std_mat = Matrix([list(bmap_std[tuple(bits_std[tuple(int(v) for v in e8.I8[i])][(1 - t) % 30] for t in range(30))]) for i in range(8)]).T
assert (R_std_mat.T * C8 * R_std_mat == C8) and (R_std_mat * R_std_mat == sp.eye(8))
assert R_std_mat * c8_std * R_std_mat.inv() == c8_std.inv()
assert R_std_mat * W_std * R_std_mat.inv() == W_std.inv()
R_std_np = np.array(R_std_mat.tolist(), dtype=np.int64)
assert e8.act(R_std_np, e8.THETA) == orb0_std[14]
for k_ in range(30):
    assert e8.act(R_std_np, orb0_std[k_]) == orb0_std[(14 - k_) % 30]
say("  Verified R_std (g_t(Ra) = g_{(1-t) mod 30}(a)): R_std in W(E8), R_std^2 = I, R c8 R^-1 = c8^-1, R W R^-1 = W^-1, and R(c8^k theta) = c8^(14-k) theta!")

# Exact CRY-1760 bit polynomial identities P12 = x B2 B1* - B1 B2* == 0 and P23 == 0 in Z[x]
def B1760(r):
    b = bits_std[r]
    return Poly(sum(b[t % 30] * x**(30 - t) for t in range(1, 31)), x, domain='ZZ')
def B1760_inv(r):
    b = bits_std[r]
    return Poly(sum(b[t % 30] * x**(t - 1) for t in range(1, 31)), x, domain='ZZ')

ht6_verified = []
for key in OLD_KEYS:
    r1, r2, r3, r4 = [BYOLD[key][g] for g in (1, 2, 3, 4)]
    B1, B2, B3 = B1760(r1), B1760(r2), B1760(r3)
    B1i, B2i, B3i = B1760_inv(r1), B1760_inv(r2), B1760_inv(r3)
    p12_0 = (x * B2 * B1i - B1 * B2i).is_zero
    p23_0 = (x * B3 * B2i - B2 * B3i).is_zero
    in_ht = key in HALF_TURN_6_STATES
    in_o0 = r4 in orb0_std
    assert p12_0 == in_ht and p23_0 == in_ht and in_o0 == in_ht
    if in_ht:
        R_imgs = [old_lab[e8.act(R_std_np, r)].kind + f" C{old_lab[e8.act(R_std_np, r)].generation}" for r in (r1, r2, r3, r4)]
        ht6_verified.append((f"{key[0]} {key[1]}", orb0_std.index(r4), R_imgs))
say("  Verified EXACT equivalence across all 16 states: (P12 == 0 in Z[x]) <=> (P23 == 0 in Z[x]) <=> (Copy 4 in O_0(std)) <=> HT6!")
for st_n, k4, rimgs in ht6_verified:
    say(f"    {st_n:14s}: k4={k4:2d}, R_std(C1..C4)={rimgs}")
RESULTS['part2']['standard_HT6_mechanism'] = {
    "R_std_c8_conj": "c8^-1", "R_std_W_conj": "W^-1", "R_std_on_O0": "k -> 14 - k (mod 30)",
    "P12_P23_zero_iff_C4_in_O0": True,
    "ht6_details": [dict(state=st_n, k4=k4, R_imgs=rimgs) for st_n, k4, rimgs in ht6_verified],
}

# Check D5 weights (p_1..p_5) of the 6 half-turn states vs the 10 others!
say("  D5 weights (p1..p5) of the 6 half-turn states vs other 10 states:")
for key in OLD_KEYS:
    r1, r4 = BYOLD[key][1], BYOLD[key][4]
    p15 = e8.labels_p(r1)[:5]
    p4_all = e8.labels_p(r4)
    in_ht = key in HALF_TURN_6_STATES
    in_O0_std = r4 in orb0_std
    assert in_ht == in_O0_std
    say(f"    {'HT6' if in_ht else '   '} {key[0]:4s}{key[1]:8s}: p1..5={p15}, p(C4)={p4_all}, f(C4)={tick.day_sum(r4, D_std['w_ord'])}")


# ==============================================================================
# PART 3: The 30-step wave on the 29-node chain A_29 (nodes 10..38)
# ==============================================================================
say("\n" + "=" * 95)
say("PART 3: The 30-step wave v_t = c_38^t Pi_P r = (u(t), 0, w(t)) on A_29 (nodes 10..38)")
say("=" * 95)

for ord_name in ('standard', 'bipartite'):
    D = ORD[ord_name]
    c8, W, K8_inv, C38, M38, Lift, L38 = D['c8'], D['W'], D['K8_inv'], D['C38'], D['M38'], D['Lift_from_u'], D['L38']
    w_ord = D['w_ord']
    CA29 = C38[9:, 9:]

    # Re-sort orbits by n(r)
    orbs_sorted = sorted(RESULTS['part1'][ord_name]['orbits'], key=lambda d: Fr(d['n_exact']))
    say(f"\n--- Order: {ord_name} ---")

    part3_orbs_json = []
    # Also test link shift behavior of c_38 on P: L38 * M38 * v_0 vs cyclic shift of L38 * v_0
    for o_rec in orbs_sorted:
        idx = o_rec['orbit']
        # Pick representative r: THETA for O_0, else first positive root (or r0) in orbit
        if o_rec['has_pm_theta']:
            r_rep = e8.THETA
        else:
            # pick positive root with smallest (sto, tuple) if available
            c8_np = np.array(c8.tolist(), dtype=np.int64)
            o_list = []
            cur_r = tuple(o_rec['r0'])
            for _ in range(30):
                o_list.append(cur_r)
                cur_r = e8.act(c8_np, cur_r)
            pos_r = [rr for rr in o_list if sum(rr) > 0]
            r_rep = min(pos_r, key=lambda rr: (sto(rr), rr))

        v_rep = Matrix(8, 1, list(r_rep))
        u0 = K8_inv * v_rep
        v0_38 = Lift * u0
        # Verify v0_38 == Pi_P * r_rep_38
        r38 = Matrix(38, 1, list(r_rep) + [0]*30)
        assert D['Pi_P_38'] * r38 == v0_38

        # Compute v_t = c_38^t Pi_P r over t = 0..29 (and verify M38^t v0_38 == Lift * c8^t * u0!)
        v_seq = []
        cur_38 = v0_38
        cur_u = u0
        for t in range(30):
            assert cur_38 == Lift * cur_u
            assert cur_38[8, 0] == 0
            v_seq.append(cur_38)
            cur_38 = M38 * cur_38
            cur_u = c8 * cur_u
        assert cur_38 == v0_38
        assert sum(v_seq, sp.zeros(38, 1)).is_zero_matrix

        # w(t) on A_29 (indices 9..37, nodes 10..38)
        w10_seq = [sp.Rational(v_seq[t][9, 0]) for t in range(30)]
        # Verify half-day antisymmetry w10(t + 15) == -w10(t)
        assert all(w10_seq[t + 15] == -w10_seq[t] for t in range(15))

        # Node energies across nodes 10..38: E_j = sum_{t=0}^{29} w_j(t)^2
        node_energies = []
        for j in range(29):  # node = j + 10
            ej = sum(sp.Rational(v_seq[t][9 + j, 0])**2 for t in range(30))
            node_energies.append(ej)
        # Check palindrome symmetry E_j == E_{28-j} (node 10+j vs node 38-j)
        sym_nodes = all(node_energies[j] == node_energies[28 - j] for j in range(29))

        # Total chain energy per step <w(t), w(t)>_A29 (must be constant over t=0..29)
        ww_const = sp.Rational((v_seq[0][9:, :].T * CA29 * v_seq[0][9:, :])[0])
        assert all(sp.Rational((v_seq[t][9:, :].T * CA29 * v_seq[t][9:, :])[0]) == ww_const for t in range(30))
        sum_w10_sq = sum(val**2 for val in w10_seq)
        # Check relation between w10(t) and <u(t), theta> or <u0, c_8^{+-t} theta>
        th_c8_p = [sp.Rational((v_seq[t][:8, :].T * C8 * Matrix(8, 1, list(e8.THETA)))[0]) for t in range(30)]
        th_c8_m = [sp.Rational((u0.T * C8 * (c8**((-t) % 30)) * Matrix(8, 1, list(e8.THETA)))[0]) for t in range(30)]
        # Also check all signs +- and shifts
        match_u_th = None
        for sgn in (1, -1):
            for sh in range(30):
                if all(w10_seq[t] == sgn * th_c8_p[(t + sh) % 30] for t in range(30)):
                    match_u_th = f"{'+' if sgn>0 else '-'}<u(t+{sh}), theta>"
                    break
                if all(w10_seq[t] == sgn * th_c8_m[(t + sh) % 30] for t in range(30)):
                    match_u_th = f"{'+' if sgn>0 else '-'}<u(0), c_8^-(t+{sh}) theta>"
                    break
            if match_u_th:
                break

        # Sign counts of w10(t)
        w10_neg = sum(1 for z in w10_seq if z < 0)
        w10_zero = sum(1 for z in w10_seq if z == 0)
        w10_pos = sum(1 for z in w10_seq if z > 0)

        # E9's 30-bit wave g_t(r)
        g_seq = tick.bits(r_rep, w_ord)
        g_neg = sum(1 for z in g_seq if z < 0)
        g_zero = sum(1 for z in g_seq if z == 0)
        g_pos = sum(1 for z in g_seq if z > 0)
        dot_g_w10 = sum(g_seq[t] * w10_seq[t] for t in range(30))
        assert dot_g_w10 == 0  # strict DFT orthogonality!

        # 30-point DFT power spectrum of w10(t) and g_t(r) at 70 dps
        # P(m) = |(1/30) sum_{t=0}^{29} x_t exp(-2*pi*i*m*t/30)|^2 (for conjugate pairs m, 30-m, total power is 2*P(m) for 1<=m<=14)
        def dft_power(seq):
            N_ = 30
            pw = {}
            for m in range(N_):
                re_ = sum(mp.mpf(int(sp.Rational(seq[t]).p))/mp.mpf(int(sp.Rational(seq[t]).q)) * mp.cos(2 * mp.pi * m * t / N_) for t in range(N_)) / N_
                im_ = -sum(mp.mpf(int(sp.Rational(seq[t]).p))/mp.mpf(int(sp.Rational(seq[t]).q)) * mp.sin(2 * mp.pi * m * t / N_) for t in range(N_)) / N_
                pw[m] = re_**2 + im_**2
            return pw

        pw_w10 = dft_power(w10_seq)
        pw_g = dft_power(g_seq)
        # Check non-primitive modes vanish in w10, primitive modes vanish in g
        non_prim = [m for m in range(30) if math.gcd(m, 30) != 1]
        prim_pairs = (1, 7, 11, 13)
        assert max(pw_w10[m] for m in non_prim) < mp.mpf(10)**(-55)
        assert max(pw_g[m] for m in (1, 7, 11, 13, 17, 19, 23, 29)) < mp.mpf(10)**(-55)
        # Check exact Parseval contribution of each pair {m, 30-m}:
        # Since 2 * 30 * pw_w10[m] should equal |r_m|^2 * (kappa_m - 1) / kappa_m^2 ? Wait: let's check!
        # Let's compute 30 * (pw_w10[m] + pw_w10[30 - m]) vs |r_m|^2 * (kappa_m - 1) / kappa_m^2!
        pair_pw_w10 = {m: 30 * (pw_w10[m] + pw_w10[30 - m]) for m in prim_pairs}
        # Compare with |r_m|^2 * (kappa_m - 1) / kappa_m^2
        rt_p = D['Q_t']
        r2_rep = {m: eval_t_mp(red_t((v_rep.T * rt_p * v_rep)[0]), m) for m in prim_pairs}
        exp_pw = {m: r2_rep[m] * (kap_by_m_num[m] - 1) / (kap_by_m_num[m]**2) for m in prim_pairs}
        max_parseval_err = max(abs(pair_pw_w10[m] - exp_pw[m]) for m in prim_pairs)

        max_node_idx = max(range(29), key=lambda j: node_energies[j])
        E10_f = float(mp.mpf(int(node_energies[0].p))/mp.mpf(int(node_energies[0].q)))
        Emax_f = float(mp.mpf(int(node_energies[max_node_idx].p))/mp.mpf(int(node_energies[max_node_idx].q)))
        ww_f = float(mp.mpf(int(ww_const.p))/mp.mpf(int(ww_const.q)))

        say(f"  O{idx} rep={r_rep} (sto={sto(r_rep)}, tk={tk_lab[r_rep].kind} {tick_place_str(r_rep)}, old={old_lab[r_rep].kind} C{old_lab[r_rep].generation}):")
        say(f"    w_10(t) identity: {match_u_th} | sum_t w_10(t)^2 = {sum_w10_sq} == <w,w>_A29 ({ww_const}): {sum_w10_sq == ww_const}")
        say(f"    signs w_10 (-,0,+): ({w10_neg}, {w10_zero}, {w10_pos}) | signs g_t (-,0,+): ({g_neg}, {g_zero}, {g_pos}) | (E,Q)={tick.counts(r_rep, w_ord)} | <g, w_10>={dot_g_w10}")
        say(f"    node energies E_10..E_38: sym_palindrome={sym_nodes}, E_10={E10_f:.6f}, peak at node {max_node_idx+10} ({Emax_f:.6f}, ratio E_peak/E_10={Emax_f/E10_f:.4f}), <w,w>={ww_f:.6f}")
        say(f"    DFT energy split (m=1,7,11,13): {[round(float(pair_pw_w10[m]), 6) for m in prim_pairs]} (max err vs |r_m|^2(k-1)/k^2: {mp.nstr(max_parseval_err, 3)})")
        say(f"    E9 g_t(0..29)  : {list(g_seq)}")
        say(f"    E38 w_10(0..14): {[round(float(z), 5) for z in w10_seq[:15]]} (and -w_10(0..14) on 15..29)")

        part3_orbs_json.append(dict(
            orbit=idx, rep=list(r_rep),
            w10_identity=match_u_th,
            sum_w10_sq_exact=str(sum_w10_sq), ww_const_exact=str(ww_const),
            sum_w10_sq_equals_ww=(sum_w10_sq == ww_const),
            w10_exact_first15=[str(z) for z in w10_seq[:15]],
            w10_signs=[w10_neg, w10_zero, w10_pos],
            g_seq=list(g_seq),
            g_signs=[g_neg, g_zero, g_pos],
            dot_g_w10=str(dot_g_w10),
            sym_nodes=sym_nodes,
            E10_exact=str(node_energies[0]), E10_float=E10_f,
            peak_node=max_node_idx + 10, E_peak_exact=str(node_energies[max_node_idx]), E_peak_float=Emax_f,
            node_energies_float=[float(mp.mpf(int(e.p))/mp.mpf(int(e.q))) for e in node_energies],
            dft_pair_energies={str(m): float(pair_pw_w10[m]) for m in prim_pairs},
            parseval_err=mp.nstr(max_parseval_err, 4),
        ))
    RESULTS['part3'][ord_name] = part3_orbs_json


# ==============================================================================
# PART 4: Order-invariance — simultaneous conjugacy in W(E8) and 16 E9 orientations
# ==============================================================================
say("\n" + "=" * 95)
say("PART 4: Order-invariance — W(E8) conjugacy of (c_8, W) and Tr(Pi_A Pi_b) across 16+ E9 orders")
say("=" * 95)

# 4a. Find ALL g in W(E8) conjugating c_{8,std} to c_{8,bip} or c_{8,bip}^-1
# BFS over the 2^7 = 128 orientations of E8's tree via source/sink reflections s_i (i=1..8)!
EDGES_E8 = [(1, 3), (3, 4), (4, 2), (4, 5), (5, 6), (6, 7), (7, 8)]
def e8_tree_orient(order_1to8):
    pos = {n: idx for idx, n in enumerate(order_1to8)}
    return tuple(0 if pos[u] < pos[v] else 1 for u, v in EDGES_E8)

def find_e8_conjugator(ord_src, ord_dst):
    """Find shortest word g in W(E8) (as 8x8 matrix and node list) with g * c(ord_src) * g^-1 = c(ord_dst)."""
    # Note: applying s_i on the left to c = s_k ... s_i (i first) -> s_i c s_i^-1 moves i from first to last,
    # which flips all edges incident to i (when i is a source, all edges point away from i -> now toward i)!
    # More generally, conjugating ANY Coxeter matrix M by s_i flips edges incident to i ONLY if i is source or sink!
    # Wait: let's work directly on 8x8 matrices! Given orient state, canonical order is topological sort of orient.
    # If vertex i is a source (all edges out) or sink (all edges in), conjugating c by s_i corresponds to flipping all edges incident to i!
    target_c = coxeter_cartan(C8, ord_dst)
    start_or = e8_tree_orient(ord_src)
    target_or = e8_tree_orient(ord_dst)
    assert coxeter_cartan(C8, ord_src) == ORD['standard']['c8']

    # Build neighbor map
    adj = defaultdict(list)
    for e_idx, (u, v) in enumerate(EDGES_E8):
        adj[u].append((e_idx, v))
        adj[v].append((e_idx, u))

    q = deque([(start_or, [])])
    vis = {start_or}
    while q:
        cur_or, word_list = q.popleft()
        if cur_or == target_or:
            # Check matrix conjugation: let's build g!
            # Wait: if i is a source (cur_or has edge from i to nb), moving s_i from right to left means:
            # c_new = s_i * c_old * s_i^-1!
            # If i is a sink (all edges into i, so s_i is on the left), moving s_i from left to right means:
            # c_new = s_i^-1 * c_old * s_i = s_i * c_old * s_i^-1 (since s_i^2 = I)!
            # So BOTH source and sink moves conjugate c_old by s_i: c_new = s_i * c_old * s_i^-1!
            # Thus if word_list = [i_1, i_2, ...], g = ... * s_{i_2} * s_{i_1}!
            g = sp.eye(8)
            for node in word_list:
                g = refl_mat(C8, node - 1) * g
            assert g * coxeter_cartan(C8, ord_src) * g.inv() == target_c
            return g, word_list
        # Try flipping any source or sink
        for v in range(1, 9):
            out_all = True
            in_all = True
            for e_idx, nb in adj[v]:
                u, w = EDGES_E8[e_idx]
                # orient 0 means u -> w, 1 means w -> u
                dir_is_v_to_nb = (cur_or[e_idx] == 0) if u == v else (cur_or[e_idx] == 1)
                if dir_is_v_to_nb:
                    in_all = False
                else:
                    out_all = False
            if out_all or in_all:
                nxt_or = list(cur_or)
                for e_idx, _ in adj[v]:
                    nxt_or[e_idx] = 1 - nxt_or[e_idx]
                nxt_t = tuple(nxt_or)
                if nxt_t not in vis:
                    vis.add(nxt_t)
                    q.append((nxt_t, word_list + [v]))
    raise RuntimeError("No conjugator found")

c8_std = ORD['standard']['c8']
W_std = ORD['standard']['W']
c8_bip = ORD['bipartite']['c8']
W_bip = ORD['bipartite']['W']
c8_bip_inv = c8_bip.inv()
W_bip_inv = W_bip.inv()

ord8_std = std_order_N(8)
ord8_bip = bip_order_N(8)
ord8_rbip = rev_bip_order_N(8)

h_plus, word_plus = find_e8_conjugator(ord8_std, ord8_bip)
h_minus, word_minus = find_e8_conjugator(ord8_std, ord8_rbip)  # note c(rev_bip) == c(bip)^-1!
assert h_plus * c8_std * h_plus.inv() == c8_bip
assert h_minus * c8_std * h_minus.inv() == c8_bip_inv

# Enumerate all 30 elements in each coset: g = h * c8_std^k for k = 0..29
# Note: since centralizer of c8_std in O(E8) is <c8_std> (order 30, proved via distinct 4-plane norms of O_0 and full rank of {c8^t theta}),
# these 60 matrices are ALL elements of O(E8) = W(E8) sending c8_std to c8_bip or c8_bip^-1!
sim_hits = []
for sign_c, h0, w_list in (('+', h_plus, word_plus), ('-', h_minus, word_minus)):
    for k in range(30):
        g = h0 * (c8_std ** k)
        assert (g.T * C8 * g == C8)
        gW = g * W_std * g.inv()
        if gW == W_bip:
            sim_hits.append((sign_c, '+', k, int(g.det()), w_list, g))
        elif gW == W_bip_inv:
            sim_hits.append((sign_c, '-', k, int(g.det()), w_list, g))

say(f"\n4a) Exhaustive search over all 60 elements g in O(E8) = W(E8) with g c_{{8,std}} g^-1 in {{c_{{8,bip}}, c_{{8,bip}}^-1}}:")
say(f"    Base word std -> bip: {word_plus}; std -> bip^-1 (rev_bip): {word_minus}")
say(f"    Simultaneous conjugacy hits (sign_c8, sign_W, k_pow_c8, det(g)): {len(sim_hits)}")
for sc, sw, k, detg, wl, gmat in sim_hits:
    # Check what g does to b_std, Pi_A_std, Pi_1_std, etc.
    b_std = Matrix(8, 1, list(tick.day_vector(std_order_tick())))
    b_bip = Matrix(8, 1, list(tick.day_vector(bip_order_tick())))
    gb = gmat * b_std
    # Also check how g acts on CS5, CSB5, and the 30-root orbits!
    say(f"    HIT: g c_{{8,std}} g^-1 = c_{{8,bip}}^{'1' if sc=='+' else '-1'},  g W_std g^-1 = W_bip^{'1' if sw=='+' else '-1'},  k={k}, det(g)={detg}")
    say(f"         g(b_std) == b_bip: {gb == b_bip}; g(b_std) == -b_bip: {gb == -b_bip}; g(theta) in O_0(bip) -> {gb.T.tolist()}")
    # Wait: check g * Pi_t_std * g^-1 == Pi_t_bip!
    assert (gmat * ORD['standard']['Pi_t'] * gmat.inv()).applyfunc(red_t) == ORD['bipartite']['Pi_t']
    assert mat_red_phi(gmat * ORD['standard']['Pi_A'] * gmat.inv()) == ORD['bipartite']['Pi_A']
    say("         Verified: g Pi_m_std g^-1 == Pi_m_bip and g Pi_A_std g^-1 == Pi_A_bip identically!")

if not sim_hits:
    say("    NO simultaneous conjugator found among the 60! Checking weaker conjugacy (e.g. W_bip's conjugate orientations)...")
else:
    # Verify g(O_0(std)) == O_0(bip) and g(e^c_std) -> W_bip's (24,6) 5-cycle in O_0(bip)
    g_pos = next(gmat for sc, sw, k, detg, wl, gmat in sim_hits if sc == '+' and sw == '+' and (gmat * Matrix(8, 1, list(tick.day_vector(std_order_tick()))) == Matrix(8, 1, list(tick.day_vector(bip_order_tick())))))
    g_pos_np = np.array(g_pos.tolist(), dtype=np.int64)
    orb0_bip = [tuple(int(v) for v in (c8_bip**k * Matrix(8, 1, list(e8.THETA)))) for k in range(30)]
    g_orb0 = {e8.act(g_pos_np, r) for r in orb0_std}
    assert g_orb0 == set(orb0_bip)
    ec_std_list = sorted((r for r in R_LIST if tk_lab[r].kind == 'e^c'), key=sto)
    g_ec_indices = [orb0_bip.index(e8.act(g_pos_np, r)) for r in ec_std_list]
    assert all(tick.counts(orb0_bip[idx], bip_order_tick()) == (24, 6) for idx in g_ec_indices)
    say(f"    Verified g(O_0(std)) == O_0(bip), and g(e^c_std) sits in O_0(bip) at k_bip = {g_ec_indices} (all (24, 6) in W_bip)!")

# Prove and verify across ALL 256 orientations of E9 that every (c_8(ord), W(ord)) is simultaneously W(E8)-conjugate to (c_{8,std}, W_std)!
EDGES_E9 = [(0, 8), (8, 7), (7, 6), (6, 5), (5, 4), (4, 3), (4, 2), (3, 1)]
def e9_orient_bits(ord9):
    pos = {n: i for i, n in enumerate(ord9)}
    return tuple(0 if pos[u] < pos[v] else 1 for u, v in EDGES_E9)

by_bits = {e9_orient_bits(o): o for o in tick.all_orders()}
assert len(by_bits) == 256
adj9 = defaultdict(list)
for e_idx, (u, v) in enumerate(EDGES_E9):
    adj9[u].append((e_idx, v))
    adj9[v].append((e_idx, u))

std_bits9 = e9_orient_bits(std_order_tick())
conj_256 = {std_bits9: sp.eye(8)}
q9 = deque([std_bits9])
while q9:
    cur_b = q9.popleft()
    g_cur = conj_256[cur_b]
    cur_ord = by_bits[cur_b]
    cur_c8 = coxeter_cartan(C8, [i for i in cur_ord if i != 0])
    for v in range(9):
        # Check if v is a source (all edges out) or sink (all edges in)
        out_all = True
        in_all = True
        for e_idx, nb in adj9[v]:
            u, w = EDGES_E9[e_idx]
            dir_v_to_nb = (cur_b[e_idx] == 0) if u == v else (cur_b[e_idx] == 1)
            if dir_v_to_nb:
                in_all = False
            else:
                out_all = False
        if out_all or in_all:
            nxt_b = list(cur_b)
            for e_idx, _ in adj9[v]:
                nxt_b[e_idx] = 1 - nxt_b[e_idx]
            nxt_t = tuple(nxt_b)
            if nxt_t not in conj_256:
                if v != 0:
                    step_g = refl_mat(C8, v - 1)
                else:
                    # Flipping (0,8): if out_all (0->8, 0 before 8: W = c8 s0 -> W' = s0 c8 = c8^-1 W c8)
                    # if in_all (8->0, 8 before 0: W = s0 c8 -> W' = c8 s0 = c8 W c8^-1)
                    step_g = cur_c8.inv() if out_all else cur_c8
                conj_256[nxt_t] = step_g * g_cur
                q9.append(nxt_t)

assert len(conj_256) == 256
for b9, g9 in conj_256.items():
    ord9 = by_bits[b9]
    c8_9 = coxeter_cartan(C8, [i for i in ord9 if i != 0])
    W_9 = Matrix(tick.tick_matrix(ord9).tolist())
    assert (g9.T * C8 * g9 == C8)
    assert g9 * c8_std * g9.inv() == c8_9
    assert g9 * W_std * g9.inv() == W_9
say("    PROVED & VERIFIED across all 256/256 orientations of E9: every pair (c_8(ord), W(ord)) is simultaneously W(E8)-conjugate to (c_{8,std}, W_std)!")

# 4b. Check Tr(Pi_A Pi_b) across 16 diverse E9 orientations from Tk.all_orders() (and summary over all 256!)
all_256 = tick.all_orders()
assert len(all_256) == 256

chosen_16_bits = [
    e9_orient_bits(std_order_tick()),
    e9_orient_bits(bip_order_tick()),
    e9_orient_bits(rev_bip_order_tick()),
    e9_orient_bits(tick.LITERAL_ORDER),
    (0, 0, 0, 0, 0, 0, 0, 0),
    (1, 1, 1, 1, 1, 1, 1, 1),
    (0, 1, 0, 1, 0, 1, 0, 1),
    (1, 0, 1, 0, 1, 0, 1, 0),
    (0, 0, 0, 0, 1, 1, 1, 1),
    (1, 1, 1, 1, 0, 0, 0, 0),
    (1, 0, 0, 0, 0, 0, 0, 0),  # only (0,8) flipped relative to 00000000
    (0, 1, 0, 0, 0, 0, 0, 0),  # only (8,7) flipped
    (0, 0, 1, 0, 0, 0, 0, 0),  # only (7,6) flipped
    (0, 0, 0, 0, 1, 0, 0, 0),  # only (5,4) flipped
    (0, 0, 0, 0, 0, 1, 1, 1),  # short arms flipped
    (1, 1, 0, 0, 1, 1, 0, 0),
]
# Deduplicate if any overlapped (make sure we have 16 distinct orientations)
seen_b = set()
diverse_16 = []
for b_ in chosen_16_bits:
    if b_ not in seen_b:
        seen_b.add(b_)
        diverse_16.append(by_bits[b_])
for o in all_256:
    if len(diverse_16) >= 16:
        break
    b_ = e9_orient_bits(o)
    if b_ not in seen_b:
        seen_b.add(b_)
        diverse_16.append(o)
assert len(diverse_16) == 16

Pi_A_std = ORD['standard']['Pi_A']
inv_sqrt5 = (2*phi - 1) / 5

def tr_piA_pib(ord9, Pi_A_override=None):
    b_vec = Matrix(8, 1, list(tick.day_vector(ord9)))
    assert (b_vec.T * C8 * b_vec)[0] == 30
    if Pi_A_override is None:
        c8_ord9 = [i for i in ord9 if i != 0]
        c8_9 = coxeter_cartan(C8, c8_ord9)
        s8_9 = c8_9**3 + c8_9.inv()**3
        Pi_A_9 = mat_red_phi(inv_sqrt5 * (s8_9 + (phi - 1) * sp.eye(8)))
    else:
        Pi_A_9 = Pi_A_override
    # Tr(Pi_A * Pi_b) = <b, Pi_A b> / 30
    tr_val = red_phi((b_vec.T * C8 * Pi_A_9 * b_vec)[0] / 30)
    return tr_val

say("\n4b) Tr(Pi_A Pi_b) across 16 diverse E9 orientations (both matched c8(ord9) and fixed Pi_{A,std}):")
say("    idx | bits (08,87,76,65,54,43,42,31) | order                         | matched Tr(Pi_A Pi_b) (angle deg)       | vs Pi_A_std (angle deg)")
tr16_out = []
for idx, ord9 in enumerate(diverse_16):
    bits = e9_orient_bits(ord9)
    tr_match = tr_piA_pib(ord9, None)
    tr_fixed = tr_piA_pib(ord9, Pi_A_std)
    ang_m = math.degrees(math.acos(math.sqrt(max(0.0, min(1.0, float(eval_phi_mp(tr_match)))))))
    ang_f = math.degrees(math.acos(math.sqrt(max(0.0, min(1.0, float(eval_phi_mp(tr_fixed)))))))
    say(f"    {idx:2d}  | {''.join(map(str, bits))}                      | {str(ord9):29s} | {phi_str(tr_match):22s} ({ang_m:7.4f} deg) | {phi_str(tr_fixed):22s} ({ang_f:7.4f} deg)")
    tr16_out.append(dict(
        idx=idx, bits=''.join(map(str, bits)), order=list(ord9),
        matched_tr=phi_str(tr_match), matched_num=float(eval_phi_mp(tr_match)), matched_angle_deg=round(ang_m, 4),
        fixed_std_tr=phi_str(tr_fixed), fixed_std_num=float(eval_phi_mp(tr_fixed)), fixed_std_angle_deg=round(ang_f, 4),
    ))

# Quick full 256 census of matched Tr(Pi_A Pi_b) and fixed Tr(Pi_A_std Pi_b)!
matched_256_counts = Counter()
fixed_256_counts = Counter()
matched_by_bits_pat = defaultdict(list)
for ord9 in all_256:
    tm = tr_piA_pib(ord9, None)
    tf = tr_piA_pib(ord9, Pi_A_std)
    matched_256_counts[tm] += 1
    fixed_256_counts[tf] += 1
    matched_by_bits_pat[tm].append(e9_orient_bits(ord9))

say("\n  Full 256-orientation census of matched Tr(Pi_A(ord) Pi_b(ord)):")
for val, cnt in sorted(matched_256_counts.items(), key=lambda kv: float(eval_phi_mp(kv[0]))):
    ang = math.degrees(math.acos(math.sqrt(max(0.0, min(1.0, float(eval_phi_mp(val)))))))
    say(f"    {phi_str(val):22s} ({float(eval_phi_mp(val)):.6f}, {ang:7.4f} deg) x {cnt:3d} orientations")

say("  Full 256-orientation census of fixed Tr(Pi_A_std Pi_b(ord)):")
say(f"    {len(fixed_256_counts)} distinct exact values across 256 orientations (range: [{min(float(eval_phi_mp(v)) for v in fixed_256_counts):.6f}, {max(float(eval_phi_mp(v)) for v in fixed_256_counts):.6f}])")

# Check which edge-flip pattern determines matched Tr(Pi_A Pi_b)!
# Let's check parity / combinations of bits[0..7] on matched_by_bits_pat
say("  Wait: checking which edge-orientation bits determine matched Tr(Pi_A Pi_b):")
for val, blist in sorted(matched_by_bits_pat.items(), key=lambda kv: float(eval_phi_mp(kv[0]))):
    # Check bits (08, 87, 76, 65, 54, 43, 42, 31) XOR or subsets!
    b01 = Counter((b[0]^b[1], b[2], b[3], b[4]) for b in blist)
    say(f"    {phi_str(val):20s} ({len(blist):3d}): sample bits = {blist[:3]}")

RESULTS['part4'] = dict(
    simultaneous_conjugacy_hits=[
        dict(sign_c8=sc, sign_W=sw, k_pow=k, det_g=detg, word_base=wl, matrix=[[int(gmat[i,j]) for j in range(8)] for i in range(8)])
        for sc, sw, k, detg, wl, gmat in sim_hits
    ],
    diverse_16=tr16_out,
    all_256_matched_counts={phi_str(k): v for k, v in sorted(matched_256_counts.items(), key=lambda kv: float(eval_phi_mp(kv[0])))},
    all_256_fixed_distinct=len(fixed_256_counts),
)

# Save out.txt and results.json
with open(os.path.join(HERE, 'out.txt'), 'w') as f:
    f.write('\n'.join(LOG) + '\n')
with open(os.path.join(HERE, 'results.json'), 'w') as f:
    json.dump(RESULTS, f, indent=2)
say(f"\nDone in {time.time()-t_start:.2f}s. Saved sims/run2007/out.txt and sims/run2007/results.json.")
