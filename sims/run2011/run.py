"""Run 2011: Complete 30-mode DFT decomposition (E9, E38, mixed-period Phi_6/10/15)
and projection of E38's 30-step pocket wave onto E12's four null links n_1..n_4.

Exact arithmetic throughout: integer matrices, sympy Rationals, Z[x],
Q[z]/<Phi_30(z)> for exact 30-point DFT, Q[t]/<t^4 + t^3 - 4*t^2 - 4*t + 1>,
and Q(phi) = Q[phi]/<phi^2 - phi - 1> (sqrt(5) = 2*phi - 1).
mpmath (70 dps) used ONLY for numerical display and sanity cross-checks.
src/python/physics/ strictly read-only.

PYTHONPATH=. .venv/bin/python sims/run2011/run.py
"""
import sys; sys.dont_write_bytecode = True
import os, json, math, time
from collections import Counter, defaultdict
from fractions import Fraction as Fr
import numpy as np
import sympy as sp
from sympy import Rational as R, Matrix, Poly, Symbol
import mpmath as mp

import physics.e8 as e8
import physics.tick as tick
import physics.labels as labels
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
z = Symbol('z')         # primitive 30th root of unity mod Phi_30(z)
t_sym = Symbol('t')     # t = z + z^-1 = 2*cos(2*pi*m/30)
phi = Symbol('phi')     # phi^2 - phi - 1 = 0; sqrt(5) = 2*phi - 1

PHI30_Z = Poly(sp.cyclotomic_poly(30, z), z, domain='QQ')  # z^8 + z^7 - z^5 - z^4 - z^3 + z + 1
MIN_T = Poly(t_sym**4 + t_sym**3 - 4*t_sym**2 - 4*t_sym + 1, t_sym, domain='QQ')
MIN_PHI = Poly(phi**2 - phi - 1, phi, domain='QQ')
PHI_MP = (1 + mp.sqrt(5)) / 2

def red_z(expr):
    return sp.rem(Poly(sp.expand(expr), z, domain='QQ'), PHI30_Z).as_expr()

def red_t(expr):
    return sp.rem(Poly(sp.expand(expr), t_sym, domain='QQ'), MIN_T).as_expr()

def red_phi(expr):
    return sp.rem(Poly(sp.expand(expr), phi, domain='QQ'), MIN_PHI).as_expr()

def eval_z_mp(expr, m=1):
    zv = mp.expj(2 * mp.pi * m / 30)
    p = Poly(red_z(expr), z, domain='QQ')
    val = mp.mpc(0)
    for deg, c in enumerate(reversed(p.all_coeffs())):
        val += (mp.mpf(int(c.p)) / mp.mpf(int(c.q))) * (zv ** deg)
    return val

# Precompute powers z^0..z^29 mod Phi_30(z)
Z_POWS = [sp.Integer(1)]
for _ in range(29):
    Z_POWS.append(red_z(Z_POWS[-1] * z))
assert red_z(Z_POWS[29] * z) == 1

# Express z^k + z^-k (real part * 2) in Q[t]/<MIN_T> via Chebyshev polynomials
# 2*cos(k*theta) = T_k(t/2)*2: c_0 = 2, c_1 = t, c_k = t*c_{k-1} - c_{k-2}
T_CHEB = [sp.Integer(2), t_sym]
for _ in range(2, 30):
    T_CHEB.append(red_t(t_sym * T_CHEB[-1] - T_CHEB[-2]))

# Build exact isomorphism between symmetric elements of Q[z]/<Phi_30> and Q[t]/<MIN_T>
# Map t -> z + z^29: T_basis_z[d] = red_z((z + Z_POWS[29])**d) for d=0..3
# Plus antisymmetric basis if needed; for real DFT power P(k) = P(-k), P(k) is symmetric in z <-> z^-1!
_tz = Z_POWS[1] + Z_POWS[29]
_t_cols = []
_cur = sp.Integer(1)
for _ in range(4):
    _pz = Poly(red_z(_cur), z, domain='QQ')
    _t_cols.append([_pz.nth(d) for d in range(8)])
    _cur = red_z(_cur * _tz)
_M_T_TO_Z = Matrix(_t_cols).T  # 8 x 4

def z_sym_to_t(expr_z):
    """Convert a z <-> z^-1 symmetric element of Q[z]/<Phi_30> to Q[t]/<MIN_T>."""
    pz = Poly(red_z(expr_z), z, domain='QQ')
    rhs = Matrix([pz.nth(d) for d in range(8)])
    sol = (_M_T_TO_Z.T * _M_T_TO_Z).LUsolve(_M_T_TO_Z.T * rhs)
    assert _M_T_TO_Z * sol == rhs, f"Element {expr_z} is not symmetric in z <-> z^-1"
    return sum(sol[d] * t_sym**d for d in range(4))

def exact_dft_power(seq):
    """Exact 30-point DFT power P(k) = | (1/30) sum_{t=0}^{29} seq[t] * zeta_30^(-k*t) |^2
    for k = 0..29, computed exactly in Q[z]/<Phi_30(z)> and converted to Q[t]/<MIN_T> (and QQ when rational).
    """
    assert len(seq) == 30
    qseq = [sp.Rational(v) for v in seq]
    xhat = []
    for k in range(30):
        s = sp.Integer(0)
        for t_idx in range(30):
            if qseq[t_idx] != 0:
                s += qseq[t_idx] * Z_POWS[(-k * t_idx) % 30]
        xhat.append(red_z(s / 30))
    pw_z = []
    pw_t = []
    for k in range(30):
        pk_z = red_z(xhat[k] * xhat[(-k) % 30])
        pw_z.append(pk_z)
        pw_t.append(z_sym_to_t(pk_z))
    return pw_t, pw_z

def frac_str(q):
    q = sp.Rational(q)
    return str(q.p) if q.q == 1 else f"{q.p}/{q.q}"

# ------------------------------------------------------------------ Coxeter & E38/E12 helpers
C8 = Matrix(e8.CARTAN.tolist())
C38 = Matrix(spacetime.cartan(38))
R_LIST = list(e8.ROOTS)
MATTER_OLD = labels.matter_roots()
MATTER_OLD_SET = set(MATTER_OLD)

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

def c_rev_chain_order_N(N):
    """Order c' from run1996: standard E8, then 9, then N..10 descending."""
    base = [i for i in (4, 2, 3, 5, 1, 6, 7, 8) if i <= N]
    if N >= 9:
        base.append(9)
    if N >= 10:
        base += list(range(N, 9, -1))
    return base

def lit_order_N(N):
    """Literal reverse order N..1 (run1996)."""
    return list(range(N, 0, -1))

def tick_order_for(ord_name):
    if ord_name in ('standard', 'c_rev_chain'):
        return tuple(tick.STANDARD_ORDER)  # (4,2,3,5,1,6,7,8,0)
    if ord_name == 'bipartite':
        return (2, 3, 5, 7, 0, 1, 4, 6, 8)
    if ord_name == 'literal':
        return tuple(tick.LITERAL_ORDER)   # (8,7,6,5,4,3,2,1,0)
    raise ValueError(ord_name)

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

# Labels
old_lab = {r: labels.old_label(r) for r in R_LIST}
tk_lab = {r: labels.tick_frame_label(r) for r in R_LIST}
PN = {0: '1', 1: '2', 2: '3', 3: '4', 4: 'X'}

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

# E12's 4 null links embedded in E38 (zeros on nodes 13..38)
L12_38 = Matrix([list(v) + [0] * 26 for v in spacetime.null_links(12)])  # 4 x 38
G_L4 = L12_38 * C38 * L12_38.T
assert G_L4 == Matrix([[0 if i == j else -1 for j in range(4)] for i in range(4)])
G_L4_inv = G_L4.inv()
assert G_L4_inv == sp.eye(4) - sp.Rational(1, 3) * sp.ones(4, 4)
# Projector onto L4 coordinates: given v in Q^38, f = G_L4_inv * (L12_38 * C38 * v)
PROJ_L4 = G_L4_inv * L12_38 * C38  # 4 x 38 exact rational matrix!
assert PROJ_L4[:, :8].is_zero_matrix  # E8 is orthogonal to L4!

RESULTS = {"part1": {}, "part2": {}}
t0 = time.time()

# ==============================================================================
# PART 1: Complete 30-DFT-mode decomposition & mapping to E1..E39 + all N >= 1
# ==============================================================================
say("=" * 100)
say("PART 1: 30-MODE DFT GALOIS DECOMPOSITION & MAPPING TO REPEATED RETURNS E1..E39 (AND ALL N>=1)")
say("=" * 100)

units_30 = [u for u in range(1, 30) if math.gcd(u, 30) == 1]
assert units_30 == [1, 7, 11, 13, 17, 19, 23, 29]

divisors_30 = [1, 2, 3, 5, 6, 10, 15, 30]
mode_orbits = []
for d in divisors_30:
    modes = sorted(k for k in range(30) if 30 // math.gcd(k, 30) == d)
    assert len(modes) == sp.totient(d)
    # Verify single (Z/30Z)^x orbit
    orb_check = sorted({(u * modes[0]) % 30 for u in units_30})
    assert orb_check == modes
    # Real conjugate pairs {k, 30-k}
    pairs = []
    seen_k = set()
    for k in modes:
        if k not in seen_k:
            kc = (30 - k) % 30
            if kc == k:
                pairs.append((k,))
                seen_k.add(k)
            else:
                pairs.append((k, kc))
                seen_k.add(k)
                seen_k.add(kc)
    # Action of generator 7 mod 30 on real pairs
    pair_of = {}
    for idx_p, pr in enumerate(pairs):
        for kk in pr:
            pair_of[kk] = pr
    cyc7_pairs = []
    seen_p = set()
    for pr in pairs:
        if pr in seen_p:
            continue
        cyc = []
        cur = pr
        while cur not in seen_p:
            seen_p.add(cur)
            cyc.append(cur)
            cur = pair_of[(7 * cur[0]) % 30]
        cyc7_pairs.append(cyc)

    role = "E9 (still/carriers)" if d in (1, 2, 3, 5) else ("E38 (primitive pocket)" if d == 30 else "mixed-period")
    mode_orbits.append(dict(
        period=d, phi_deg=int(sp.totient(d)), modes=modes,
        real_pairs=[list(p) for p in pairs],
        cycles_under_7=[[list(p) for p in cyc] for cyc in cyc7_pairs],
        role=role,
        cyc_poly=str(sp.cyclotomic_poly(d, x)),
    ))

say("\n1a) Decomposition of all 30 DFT modes (k = 0..29) into 8 (Z/30Z)^x Galois orbits:")
say("    d  | phi(d) | role                    | modes (k mod 30)          | real pairs {k, 30-k} & action of x7 mod 30")
say("    " + "-" * 105)
for mo in mode_orbits:
    say(f"    {mo['period']:2d} | {mo['phi_deg']:6d} | {mo['role']:23s} | {str(mo['modes']):25s} | 7-cycles: {mo['cycles_under_7']}")

# 1b) Exact Coxeter polynomials P_N(x) for N = 1..39 and check across ALL 4 reflection orders
say("\n1b) Exact Coxeter polynomials P_N(x) for N = 1..39 (checking standard, bipartite, c_rev_chain, literal):")
cyc_map = {Poly(sp.cyclotomic_poly(m, x), x, domain='QQ'): m for m in range(1, 150)}

def factor_cox(cp):
    facs = sp.factor_list(cp, x)[1]
    cycs, noncycs = [], []
    for f, mu in facs:
        pf = Poly(f, x, domain='QQ')
        if pf in cyc_map:
            cycs.append((cyc_map[pf], mu))
        else:
            noncycs.append((str(f), mu, pf.total_degree()))
    cycs.sort()
    return cycs, noncycs

cox_by_N = {}
for N in range(1, 40):
    CN = Matrix(spacetime.cartan(N))
    cp_s = coxeter_cartan(CN, std_order_N(N)).charpoly(x).as_expr()
    cp_b = coxeter_cartan(CN, bip_order_N(N)).charpoly(x).as_expr()
    cp_c = coxeter_cartan(CN, c_rev_chain_order_N(N)).charpoly(x).as_expr()
    cp_l = coxeter_cartan(CN, lit_order_N(N)).charpoly(x).as_expr()
    assert sp.expand(cp_s - cp_b) == 0 and sp.expand(cp_s - cp_c) == 0 and sp.expand(cp_s - cp_l) == 0
    # Also check universal recurrence for N >= 3: (x - 1)*P_N(x) = x^(N-2)*(x^3 - x - 1) + (x^3 + x^2 - 1)
    if N >= 3:
        univ = sp.expand(x**(N - 2) * (x**3 - x - 1) + (x**3 + x**2 - 1))
        assert sp.expand((x - 1) * cp_s - univ) == 0
    cycs, noncycs = factor_cox(cp_s)
    cox_by_N[N] = dict(cycs=cycs, noncycs=noncycs, cp=cp_s)

# Map repeated returns of CRY-1769
CRY1769_STOREYS = [9, 13, 14, 15, 18, 21, 25, 30, 38, 39]
say("\n1c) Repeated returns of CRY-1769 mapped to 30 DFT modes and off-cycle cyclotomic factors:")
say("    N  | Coxeter factorization P_N(x)                           | 30th-root modes (d | 30)        | off-cycle cyclotomics")
say("    " + "-" * 110)
cry1769_map = {}
for N in CRY1769_STOREYS:
    info = cox_by_N[N]
    cycs = info['cycs']
    on30 = [(m, mu) for m, mu in cycs if 30 % m == 0]
    off30 = [(m, mu) for m, mu in cycs if 30 % m != 0]
    modes_active = sorted(k for m, _ in on30 for k in range(30) if 30 // math.gcd(k, 30) == m)
    cyc_str = ' * '.join(f"Phi_{m}^{mu}" if mu > 1 else f"Phi_{m}" for m, mu in cycs)
    noncyc_str = ' * '.join(f"[deg {d}]" for _, _, d in info['noncycs'])
    full_str = cyc_str + (" * " + noncyc_str if noncyc_str else "")
    on_str = ', '.join(f"Phi_{m}" for m, _ in on30) + f" -> k={modes_active}"
    off_str = ', '.join(f"Phi_{m} (h={m})" for m, _ in off30) or "-"
    say(f"    {N:2d} | {full_str:56s} | {on_str:31s} | {off_str}")
    cry1769_map[f"E{N}"] = dict(
        N=N, cycs=cycs, noncyc_degs=[d for _, _, d in info['noncycs']],
        on_30_phis=[m for m, _ in on30], active_30_modes=modes_active,
        off_30_phis=[m for m, _ in off30],
    )

# Also list ALL N in 1..39 for each d | 30
say("\n1d) Exact vanishing of P_N(x) across ALL N = 1..39 and ALL N >= 1 (algebraic proof via N mod d):")
# For N >= 3, (x - 1)*P_N(x) = x^(N-2)*(x^3 - x - 1) + (x^3 + x^2 - 1).
# At x = zeta_d = z^(30/d):
#   If d = 1: use direct P_N(1) from N mod ... wait: P_N(1) = lim_{x->1} (x^(N-2)(x^3-x-1)+x^3+x^2-1)/(x-1)
#             = d/dx [x^(N-2)(x^3-x-1)+x^3+x^2-1] at x=1 = (N-2)(-1) + (2) + (5) = 9 - N!
#             (Which matches det(E_N) = 9 - N!! So Phi_1 | P_N iff N == 9!)
#   If d > 1 (d | 30, d in {2,3,5,6,10,15,30}): zeta_d != 1, so P_N(zeta_d) == 0 iff
#             zeta_d^(N-2)*(zeta_d^3 - zeta_d - 1) + (zeta_d^3 + zeta_d^2 - 1) == 0!
#             Since zeta_d^N depends ONLY on N mod d, checking r = 0..d-1 decides ALL N >= 3!
#             And N = 1, 2 are checked directly from cox_by_N[1], cox_by_N[2]!
vanishing_all_N = {}
for d in divisors_30:
    if d == 1:
        # Check P_N(1) = 9 - N for N >= 3, plus N=1,2
        hits_1_39 = [N for N in range(1, 40) if any(m == 1 for m, _ in cox_by_N[N]['cycs'])]
        rule = "N == 9 only (P_N(1) = 9 - N for all N >= 3; mult 2 at N=9)"
        say(f"    Phi_1  (d= 1, k=[0]): N<=39 hits = {hits_1_39} | ALL N>=1: {rule}")
        vanishing_all_N["Phi_1"] = dict(d=1, hits_1_to_39=hits_1_39, residues_mod_d=[0], rule=rule)
        continue
    zd = Z_POWS[30 // d]
    A_d = red_z(zd**3 - zd - 1)
    B_d = red_z(zd**3 + zd**2 - 1)
    good_res = []
    for r in range(d):
        val = red_z((Z_POWS[((30 // d) * ((r - 2) % d)) % 30]) * A_d + B_d)
        if val == 0:
            good_res.append(r)
    hits_1_39 = [N for N in range(1, 40) if any(m == d for m, _ in cox_by_N[N]['cycs'])]
    # Verify N=3..39 matches good_res
    assert [N for N in range(3, 40) if (N % d) in good_res] == [N for N in hits_1_39 if N >= 3]
    norm_A = red_z(A_d * red_z(A_d.subs(z, Z_POWS[29])))
    norm_B = red_z(B_d * red_z(B_d.subs(z, Z_POWS[29])))
    rule = (f"N >= 3: N mod {d} in {good_res}" if good_res else f"NEVER vanishes for ANY N >= 1 (A_d, B_d not unit-multiple; |A|^2={z_sym_to_t(norm_A)}, |B|^2={z_sym_to_t(norm_B)})")
    say(f"    Phi_{d:<2d} (d={d:2d}, k={mode_orbits[divisors_30.index(d)]['modes']}): N<=39 hits = {hits_1_39} | ALL N>=1: {rule}")
    vanishing_all_N[f"Phi_{d}"] = dict(d=d, hits_1_to_39=hits_1_39, residues_mod_d=good_res, rule=rule)

# Also record ALL cyclotomics appearing anywhere in N=1..39 (including Phi_8, Phi_12, Phi_18)
all_cycs_1_39 = defaultdict(list)
for N in range(1, 40):
    for m, mu in cox_by_N[N]['cycs']:
        all_cycs_1_39[m].append((N, mu))
say("\n1e) Summary of ALL cyclotomic factors appearing in E_1..E_39:")
for m in sorted(all_cycs_1_39):
    say(f"    Phi_{m:<2d} (h={m:2d}, on 30-cycle? {30 % m == 0}): appears at (N, mult) = {all_cycs_1_39[m]}")

RESULTS["part1"] = dict(
    mode_orbits=mode_orbits,
    cry1769_map=cry1769_map,
    vanishing_all_N=vanishing_all_N,
    all_cycs_1_39={str(m): v for m, v in sorted(all_cycs_1_39.items())},
)

# ==============================================================================
# PART 2: Project E38's 30-step pocket wave onto E12's 4 null links n_1..n_4
# ==============================================================================
say("\n" + "=" * 100)
say("PART 2: PROJECTING E38 POCKET WAVE v_t = c_38^t Pi_P r ONTO E12's 4 NULL LINKS n_1..n_4")
say("=" * 100)

ORDERS_TO_TEST = [
    ("standard", std_order_N),
    ("bipartite", bip_order_N),
    ("c_rev_chain", c_rev_chain_order_N),
    ("literal", lit_order_N),
]

Phi30_x = sp.cyclotomic_poly(30, x)

def build_order_data(ord_name, ord_fn):
    c8_ord = ord_fn(8)
    c38_ord = ord_fn(38)
    w_ord = tick_order_for(ord_name)

    c8 = coxeter_cartan(C8, c8_ord)
    c8_inv = c8.inv()
    J8 = c8 + c8_inv
    K8 = 5 * sp.eye(8) + 4 * J8 + 2 * J8 * J8
    K8_inv = K8.inv()

    M38 = coxeter_cartan(C38, c38_ord)
    B38 = intbasis(polyat(Phi30_x, M38))
    assert B38.shape == (8, 38)
    zero_nodes = [j + 1 for j in range(38) if all(B38[i, j] == 0 for i in range(8))]
    assert zero_nodes == [9], f"{ord_name}: zero_nodes = {zero_nodes}"
    G38 = B38 * C38 * B38.T
    Rk = B38[:, :8]
    assert Rk.rank() == 8
    G8 = Rk * C8 * Rk.T
    assert (Rk.T * (G8.inv() * G38) * (Rk.T).inv()) == K8
    Lift = B38.T * (Rk.T).inv()  # 38 x 8 rational: u in E8 -> (u, 0, w) in P
    assert Lift[:8, :] == sp.eye(8)
    assert all(Lift[8, j] == 0 for j in range(8))
    assert M38 * Lift == Lift * c8

    Pi_P_38 = B38.T * G38.inv() * B38 * C38
    assert Pi_P_38[:, :8] == Lift * K8_inv

    # Orbits of c_8 on 240 roots, canonically sorted by n(r) = <r, K8^-1 r>
    c8_np = np.array(c8.tolist(), dtype=np.int64)
    raw_orbs = e8.orbits(c8_np)
    assert len(raw_orbs) == 8 and all(len(o) == 30 for o in raw_orbs)

    orb_list = []
    for o in raw_orbs:
        r0 = o[0]
        v0 = Matrix(8, 1, list(r0))
        n_val = sp.Rational((v0.T * C8 * K8_inv * v0)[0])
        # Pick canonical representative: THETA if in orbit, else positive root with smallest (sto, tuple)
        if e8.THETA in o:
            r_rep = e8.THETA
        else:
            pos_r = [rr for rr in o if sum(rr) > 0]
            r_rep = min(pos_r, key=lambda rr: (max(i + 1 for i in range(8) if rr[i] != 0), rr))
        # Re-index orbit starting from r_rep: o_ordered[k] = c8^k r_rep
        idx_rep = o.index(r_rep)
        o_ordered = [o[(idx_rep + k) % 30] for k in range(30)]
        orb_list.append(dict(n=n_val, r_rep=r_rep, roots=o_ordered, has_theta=(e8.THETA in o)))
    orb_list.sort(key=lambda d: d['n'])
    assert len({d['n'] for d in orb_list}) == 8

    return dict(
        ord_name=ord_name, c8_ord=c8_ord, c38_ord=c38_ord, w_ord=w_ord,
        c8=c8, c8_np=c8_np, K8=K8, K8_inv=K8_inv,
        M38=M38, Lift=Lift, Pi_P_38=Pi_P_38, orbs=orb_list
    )

# Build all 4 orders
ORD_DATA = {nm: build_order_data(nm, fn) for nm, fn in ORDERS_TO_TEST}
say(f"\nBuilt exact E8/E38 pocket data for 4 reflection orders in {time.time()-t0:.2f}s.")

# Check exact L4 projection identity in terms of w_10..w_13:
# Since PROJ_L4 * v_t = G_L4^-1 * L12_38 * C38 * v_t, extract columns 9..12 (nodes 10..13) of PROJ_L4!
P_L4_doorway = PROJ_L4[:, 9:13]  # 4 x 4
say("\nExact PROJ_L4 matrix on doorway nodes (w_10, w_11, w_12, w_13) for any vector (u, 0, w):")
assert PROJ_L4[:, :8].is_zero_matrix
assert PROJ_L4[:, 13:].is_zero_matrix
# Check col 8 (node 9): wait - node 9 is 0 on P, what is col 8 on unprojected c_38^t r?
say("  PROJ_L4[:, :8] == 0 (E8 orthogonal to L4); PROJ_L4[:, 13:] == 0 (nodes >=14 orthogonal to L4).")
say("  PROJ_L4[:, 8] (node 9):", list(PROJ_L4[:, 8]))
say("  PROJ_L4[:, 9:13] (nodes 10..13):\n", sp.pretty(P_L4_doorway))

def dft_by_orbit_sums(pw_t):
    """Given 30 exact elements of Q[t]/<MIN_T> for modes k=0..29, return:
    - exact rational power summed over each of the 8 Galois orbits Phi_d (d | 30)
    - total power sum_{k=0}^{29} P(k)
    - exact Q[t] powers for the 4 Phi_30 pairs and 4 Phi_15 pairs
    """
    by_d = {}
    for mo in mode_orbits:
        d = mo['period']
        s_t = sp.expand(sum(pw_t[k] for k in mo['modes']))
        s_red = red_t(s_t)
        # Orbit sum MUST be a pure rational (degree 0 in t)!
        pt = Poly(s_red, t_sym, domain='QQ')
        assert pt.total_degree() <= 0, f"Orbit sum for d={d} is not rational: {s_red}"
        by_d[d] = sp.Rational(pt.nth(0))
    tot = sum(by_d.values())
    return by_d, tot

def eval_frame_exact(fr4):
    """Given 4-tuple fr = (f1, f2, f3, f4) of Rationals, return T, m2."""
    T = sum(fr4)
    m2 = T * T - sum(f * f for f in fr4)
    return T, m2

# Also compute static physics.frame.frame(r) on all 240 roots per order, and linear frame(u(t))!
def frame_matrix_for_order(w_ord):
    """Build 4 x 8 exact rational matrix F_MAT such that F_MAT * r = physics.frame.frame(r, w_ord)."""
    b_vec = Matrix(8, 1, list(tick.day_vector(w_ord)))
    C4 = Matrix(tick.turn_of_four().tolist())
    rows = []
    cur = sp.eye(8)
    for _ in range(4):
        row = (b_vec.T * C8 * cur)  # 1 x 8: <C4^i r, b>
        rows.append([sp.Rational(row[0, j]) for j in range(8)])
        cur = C4 * cur
    F_MAT = Matrix(rows)
    # Spot check against physics.frame.frame
    for rr in R_LIST[:10]:
        got = tuple(int(v) for v in F_MAT * Matrix(8, 1, list(rr)))
        assert got == frame.frame(rr, w_ord)
    return F_MAT

for ord_name, D in ORD_DATA.items():
    say("\n" + "-" * 95)
    say(f"ORDER: {ord_name}  |  c_8 order = {D['c8_ord']}  |  w_ord = {D['w_ord']}")
    say("-" * 95)

    c8 = D['c8']
    K8_inv = D['K8_inv']
    M38 = D['M38']
    Lift = D['Lift']
    w_ord = D['w_ord']
    F_MAT = frame_matrix_for_order(w_ord)

    # Check exact c_8 equivariance of v_t(r) on O_0: Pi_P(c_8 r) == c_38 Pi_P(r)
    for rr in D['orbs'][0]['roots'][:5]:
        rr_nxt = e8.act(D['c8_np'], rr)
        v_nxt = Lift * (K8_inv * Matrix(8, 1, list(rr_nxt)))
        v_step = M38 * Lift * (K8_inv * Matrix(8, 1, list(rr)))
        assert v_nxt == v_step

    say("\n  2a) Projected pocket wave v_t = c_38^t Pi_P r -> Pi_L4(v_t) = sum_{i=1}^4 f_{38,i}(t) n_i:")
    say("      (Verified v_t(c_8^s r) = v_{t+s}(r), so all time-averages, RMS sums, and DFT powers are constant on each orbit)")

    orbs_json = []
    for o_idx, o_info in enumerate(D['orbs']):
        r_rep = o_info['r_rep']
        u0 = K8_inv * Matrix(8, 1, list(r_rep))
        v0 = Lift * u0

        # Generate v_t for t = 0..29 (via u(t) = c_8^t u0 and Lift)
        u_seq = []
        v_seq = []
        cur_u = u0
        for t_idx in range(30):
            u_seq.append(cur_u)
            v_seq.append(Lift * cur_u)
            cur_u = c8 * cur_u
        assert cur_u == u0

        # Project v_t onto L4 (n_1..n_4)
        f38_seq = []
        T_seq = []
        m2_seq = []
        for t_idx in range(30):
            fr = tuple(sp.Rational(val) for val in PROJ_L4 * v_seq[t_idx])
            T_val, m2_val = eval_frame_exact(fr)
            # Check exact T == -w_13 / 3
            assert T_val == -sp.Rational(v_seq[t_idx][12, 0]) / 3
            f38_seq.append(fr)
            T_seq.append(T_val)
            m2_seq.append(m2_val)

        # Verify t+15 antisymmetry for f38 and T, and period 15 for m2
        assert all(f38_seq[t + 15][i] == -f38_seq[t][i] for t in range(15) for i in range(4))
        assert all(T_seq[t + 15] == -T_seq[t] for t in range(15))
        assert all(m2_seq[t + 15] == m2_seq[t] for t in range(15))

        # Averages and RMS / squared sums
        avg_f = [sum(f38_seq[t][i] for t in range(30)) / 30 for i in range(4)]
        avg_T = sum(T_seq) / 30
        avg_m2 = sum(m2_seq) / 30
        assert all(v == 0 for v in avg_f) and avg_T == 0

        sum_fi_sq = [sum(f38_seq[t][i]**2 for t in range(30)) for i in range(4)]
        sum_f_sq_tot = sum(sum_fi_sq)
        sum_T_sq = sum(val**2 for val in T_seq)
        sum_m2 = sum(m2_seq)
        sum_m2_sq = sum(val**2 for val in m2_seq)
        # Note exact identity: sum_t m^2(t) = sum_t T(t)^2 - sum_t sum_i f_i(t)^2!
        assert sum_m2 == sum_T_sq - sum_f_sq_tot

        m2_signs = (sum(1 for v in m2_seq if v < 0), sum(1 for v in m2_seq if v == 0), sum(1 for v in m2_seq if v > 0))
        T_signs = (sum(1 for v in T_seq if v < 0), sum(1 for v in T_seq if v == 0), sum(1 for v in T_seq if v > 0))

        # Exact DFT power of f_{38, i} (i=0..3), T(t), and m^2(t) across all 30 modes
        dft_f_by_d = []
        dft_f_tot = []
        for i in range(4):
            pw_t, _ = exact_dft_power([f38_seq[t][i] for t in range(30)])
            by_d, tot_pw = dft_by_orbit_sums(pw_t)
            # Parseval check: 30 * sum_k P(k) == sum_t f_i(t)^2
            assert 30 * tot_pw == sum_fi_sq[i]
            # Check only Phi_30 (d=30) nonzero!
            assert all(by_d[d] == 0 for d in divisors_30 if d != 30)
            dft_f_by_d.append(by_d)
            dft_f_tot.append(tot_pw)

        pw_T_t, _ = exact_dft_power(T_seq)
        by_d_T, tot_pw_T = dft_by_orbit_sums(pw_T_t)
        assert 30 * tot_pw_T == sum_T_sq
        assert all(by_d_T[d] == 0 for d in divisors_30 if d != 30)

        pw_m2_t, _ = exact_dft_power(m2_seq)
        by_d_m2, tot_pw_m2 = dft_by_orbit_sums(pw_m2_t)
        assert 30 * tot_pw_m2 == sum_m2_sq
        assert by_d_m2[1] == avg_m2**2
        # Check odd modes (d in {2, 6, 10, 30}) vanish identically in m^2(t)!
        assert all(by_d_m2[d] == 0 for d in (2, 6, 10, 30))

        # Also compare with physics.frame.frame(u(t)) (E8-side frame!) and static frame(r) on orbit
        fu_seq = [tuple(sp.Rational(val) for val in F_MAT * u_seq[t]) for t in range(30)]
        Tu_seq = [sum(fr) for fr in fu_seq]
        m2u_seq = [Tu_seq[t]**2 - sum(x_**2 for x_ in fu_seq[t]) for t in range(30)]
        sum_fu_sq = [sum(fu_seq[t][i]**2 for t in range(30)) for i in range(4)]
        sum_Tu_sq = sum(val**2 for val in Tu_seq)
        avg_m2u = sum(m2u_seq) / 30
        pw_Tu_t, _ = exact_dft_power(Tu_seq)
        by_d_Tu, _ = dft_by_orbit_sums(pw_Tu_t)
        assert all(by_d_Tu[d] == 0 for d in divisors_30 if d != 30)
        pw_m2u_t, _ = exact_dft_power(m2u_seq)
        by_d_m2u, _ = dft_by_orbit_sums(pw_m2u_t)
        assert all(by_d_m2u[d] == 0 for d in (2, 6, 10, 30))

        # Unprojected c_38^t r for t = 0..29 (projected onto L4 via PROJ_L4)
        cur_unp = Matrix(38, 1, list(r_rep) + [0] * 30)
        f_unp_seq = []
        T_unp_seq = []
        m2_unp_seq = []
        for t_idx in range(30):
            fr_u = tuple(sp.Rational(val) for val in PROJ_L4 * cur_unp)
            Tu_val, m2u_val = eval_frame_exact(fr_u)
            f_unp_seq.append(fr_u)
            T_unp_seq.append(Tu_val)
            m2_unp_seq.append(m2u_val)
            cur_unp = M38 * cur_unp
        avg_T_unp = sum(T_unp_seq) / 30
        avg_m2_unp = sum(m2_unp_seq) / 30
        sum_f_unp_sq = [sum(f_unp_seq[t][i]**2 for t in range(30)) for i in range(4)]
        pw_Tunp_t, _ = exact_dft_power(T_unp_seq)
        by_d_Tunp, tot_Tunp = dft_by_orbit_sums(pw_Tunp_t)
        # Check which d modes are nonzero in unprojected T(t)
        unp_nonzero_d = [d for d in divisors_30 if by_d_Tunp[d] != 0]

        # Classify orbit roots in BOTH old_label and tick_frame_label
        old_matter = Counter()
        old_matter_by_copy = defaultdict(list)
        old_gauge = Counter()
        tk_kinds = Counter()
        tk_places = Counter()
        for rr in o_info['roots']:
            ol = old_lab[rr]
            if ol.generation is not None:
                old_matter[f"{ol.kind}(C{ol.generation})"] += 1
                old_matter_by_copy[ol.generation].append(f"{ol.kind}{ol.colour}")
            else:
                old_gauge[ol.kind] += 1
            tl = tk_lab[rr]
            tk_kinds[tl.kind] += 1
            tk_places[tick_place_nosign(rr)] += 1

        # Print crisp summary for this orbit
        say(f"\n  O{o_idx} (n={frac_str(o_info['n'])}, rep={r_rep}):")
        say(f"    Pi_L4(v_t): avg(f)=0, avg(T)=0, avg(m^2) = {frac_str(avg_m2)} ({float(avg_m2):.6f}), signs m^2 (-,0,+)={m2_signs}, T (-,0,+)={T_signs}")
        say(f"    sum_t f_i^2 = {[frac_str(v) for v in sum_fi_sq]} (floats: {[round(float(v), 5) for v in sum_fi_sq]}), total={frac_str(sum_f_sq_tot)} ({float(sum_f_sq_tot):.6f})")
        say(f"    sum_t T^2   = {frac_str(sum_T_sq)} ({float(sum_T_sq):.6f}), sum_t m^2 = {frac_str(sum_m2)} ({float(sum_m2):.6f})")
        say(f"    DFT power T(t)   by d (sum=sum_T_sq/30): Phi_30 = {frac_str(by_d_T[30])} (all others 0)")
        say(f"    DFT power m^2(t) by d: d=1: {float(by_d_m2[1]):.6f}, d=3: {float(by_d_m2[3]):.6f}, d=5: {float(by_d_m2[5]):.6f}, d=15: {float(by_d_m2[15]):.6f} (odd d=2,6,10,30: 0)")
        say(f"    Exact DFT m^2(t) fractions: d=1: {frac_str(by_d_m2[1])}, d=3: {frac_str(by_d_m2[3])}, d=5: {frac_str(by_d_m2[5])}, d=15: {frac_str(by_d_m2[15])}")
        say(f"    E8-frame(u(t)): avg(m^2_u) = {frac_str(avg_m2u)} ({float(avg_m2u):.6f}), sum_t T_u^2 = {frac_str(sum_Tu_sq)} ({float(sum_Tu_sq):.6f}), sum_t fu_i^2 = {[round(float(v), 5) for v in sum_fu_sq]}")
        say(f"    Unprojected c_38^t r -> Pi_L4: T(0)={T_unp_seq[0]}, T(1)={T_unp_seq[1]}, T(29)={T_unp_seq[29]}, avg(m^2)={float(avg_m2_unp):.4f}, nonzero DFT d={unp_nonzero_d}")
        say(f"    old_label matter (pos copies): { {c: sorted(old_matter_by_copy[c]) for c in sorted(old_matter_by_copy) if c > 0} }")
        say(f"    tick_frame_label kinds: {dict(sorted(tk_kinds.items()))} | places: {dict(sorted(tk_places.items()))}")

        orbs_json.append(dict(
            orbit=o_idx, n_exact=frac_str(o_info['n']), n_float=float(o_info['n']),
            r_rep=list(r_rep), has_theta=o_info['has_theta'],
            f38_t=[ [frac_str(x_) for x_ in fr] for fr in f38_seq ],
            T_t=[frac_str(v) for v in T_seq],
            m2_t=[frac_str(v) for v in m2_seq],
            avg_m2_exact=frac_str(avg_m2), avg_m2_float=float(avg_m2),
            m2_signs=list(m2_signs), T_signs=list(T_signs),
            sum_fi_sq_exact=[frac_str(v) for v in sum_fi_sq],
            sum_fi_sq_float=[float(v) for v in sum_fi_sq],
            sum_f_sq_tot_exact=frac_str(sum_f_sq_tot),
            sum_T_sq_exact=frac_str(sum_T_sq), sum_T_sq_float=float(sum_T_sq),
            sum_m2_exact=frac_str(sum_m2), sum_m2_sq_exact=frac_str(sum_m2_sq),
            dft_T_by_d={str(d): frac_str(by_d_T[d]) for d in divisors_30},
            dft_f_by_d=[{str(d): frac_str(dft_f_by_d[i][d]) for d in divisors_30} for i in range(4)],
            dft_m2_by_d={str(d): frac_str(by_d_m2[d]) for d in divisors_30},
            dft_m2_by_d_float={str(d): float(by_d_m2[d]) for d in divisors_30},
            dft_T_Phi30_pairs={str(m): str(pw_T_t[m]) for m in (1, 7, 11, 13)},
            dft_m2_Phi15_pairs={str(m): str(pw_m2_t[m]) for m in (2, 4, 8, 14)},
            frame_u_avg_m2_exact=frac_str(avg_m2u), frame_u_avg_m2_float=float(avg_m2u),
            frame_u_sum_T_sq_exact=frac_str(sum_Tu_sq),
            frame_u_sum_fi_sq_exact=[frac_str(v) for v in sum_fu_sq],
            frame_u_dft_m2_by_d={str(d): frac_str(by_d_m2u[d]) for d in divisors_30},
            unprojected_T_first5=[frac_str(T_unp_seq[t]) for t in range(5)],
            unprojected_T_29=frac_str(T_unp_seq[29]),
            unprojected_avg_m2_float=float(avg_m2_unp),
            unprojected_nonzero_d=unp_nonzero_d,
            old_matter_pos={str(c): sorted(old_matter_by_copy[c]) for c in sorted(old_matter_by_copy) if c > 0},
            old_gauge=dict(sorted(old_gauge.items())),
            tick_kinds=dict(sorted(tk_kinds.items())),
            tick_places=dict(sorted(tk_places.items())),
        ))

    # Also test unprojected c_38^t r variation across roots within O_0!
    unp_O0_T_norms = set()
    for rr in D['orbs'][0]['roots'][:6]:
        cur_u = Matrix(38, 1, list(rr) + [0] * 30)
        tsq = sp.Integer(0)
        for _ in range(30):
            fr_u = PROJ_L4 * cur_u
            tsq += sum(fr_u)**2
            cur_u = M38 * cur_u
        unp_O0_T_norms.add(tsq)
    say(f"\n  2b) Unprojected c_38^t r within O_0 (first 6 roots): distinct sum_t T_unp^2 values = {len(unp_O0_T_norms)} (NOT orbit-invariant!)")

    RESULTS['part2'][ord_name] = dict(
        c8_order=D['c8_ord'],
        w_order=list(D['w_ord']),
        orbits=orbs_json,
        unproj_O0_first6_distinct_sumTsq=len(unp_O0_T_norms),
    )

# Compare the 4 orders!
say("\n" + "=" * 100)
say("CROSS-ORDER COMPARISON (standard vs bipartite vs c_rev_chain vs literal)")
say("=" * 100)
for metric_name, key in [
    ("avg(m^2) of Pi_L4(v_t)", "avg_m2_exact"),
    ("sum_t T(t)^2 of Pi_L4(v_t)", "sum_T_sq_exact"),
    ("sum_t f_tot^2 of Pi_L4(v_t)", "sum_f_sq_tot_exact"),
    ("avg(m^2_u) of frame(u(t))", "frame_u_avg_m2_exact"),
    ("sum_t T_u^2 of frame(u(t))", "frame_u_sum_T_sq_exact"),
]:
    say(f"\n  Metric: {metric_name}")
    for ord_name, _ in ORDERS_TO_TEST:
        vals = [o[key] for o in RESULTS['part2'][ord_name]['orbits']]
        say(f"    {ord_name:12s}: {vals}")

# Check exact equality of sorted multisets across orders
for o1, o2 in [('standard', 'bipartite'), ('standard', 'c_rev_chain'), ('standard', 'literal'), ('bipartite', 'literal')]:
    m1 = sorted(sp.Rational(o['avg_m2_exact']) for o in RESULTS['part2'][o1]['orbits'])
    m2 = sorted(sp.Rational(o['avg_m2_exact']) for o in RESULTS['part2'][o2]['orbits'])
    t1 = sorted(sp.Rational(o['sum_T_sq_exact']) for o in RESULTS['part2'][o1]['orbits'])
    t2 = sorted(sp.Rational(o['sum_T_sq_exact']) for o in RESULTS['part2'][o2]['orbits'])
    u1 = sorted(sp.Rational(o['frame_u_avg_m2_exact']) for o in RESULTS['part2'][o1]['orbits'])
    u2 = sorted(sp.Rational(o['frame_u_avg_m2_exact']) for o in RESULTS['part2'][o2]['orbits'])
    say(f"  Compare {o1} vs {o2}: Pi_L4 avg(m^2) multiset equal? {m1 == m2} | sum_T_sq equal? {t1 == t2} | frame(u) avg(m^2) equal? {u1 == u2}")

# Save out.txt and results.json
with open(os.path.join(HERE, 'out.txt'), 'w') as f:
    f.write('\n'.join(LOG) + '\n')
with open(os.path.join(HERE, 'results.json'), 'w') as f:
    json.dump(RESULTS, f, indent=2)
say(f"\nDone in {time.time()-t0:.2f}s. Saved sims/run2011/out.txt and sims/run2011/results.json.")
