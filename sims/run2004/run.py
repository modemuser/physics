"""Run 2004: Lead G1 — Exact algebraic expressions for the mirrors' factors kappa
and where the E8 branch (E38) breaks uniformity.

Exact arithmetic only (sympy rationals, integer matrices, algebraic extensions Q(phi),
cyclotomic polynomials, and exact quotient rings Q[c]/<minpoly>).
Float/mpmath (70 dps) used ONLY for display ordering and sanity prints.
PYTHONPATH=. .venv/bin/python sims/run2004/run.py
"""
import sys; sys.dont_write_bytecode = True
import os, json
import sympy as sp
from sympy import Rational as R, Matrix, Poly, Symbol, factor, simplify, expand, cos, sin, pi, sqrt
import mpmath as mp
import physics.spacetime as S

mp.mp.dps = 70
HERE = os.path.dirname(os.path.abspath(__file__))
LOG = []

def P(*args):
    s = ' '.join(str(a) for a in args)
    LOG.append(s)
    print(s, flush=True)

x = Symbol('x')
kappa_sym = Symbol('kappa')
phi_sym = Symbol('phi')   # golden ratio: phi^2 - phi - 1 = 0, so sqrt(5) = 2*phi - 1
t_sym = Symbol('t')       # t = 2*cos(2*pi*m/h)
u_sym = Symbol('u')       # u = cos(2*pi*m/h) = t/2

def to_phi_str(expr):
    """Rewrite any sympy expression in Q(sqrt(5), ...) replacing sqrt(5) by (2*phi - 1)."""
    e = sp.expand(expr.subs(sqrt(5), 2 * phi_sym - 1))
    return str(e)

# ------------------------------------------------------------------ Coxeter helpers (as in run1997)
def cartanN(n):
    return Matrix(S.cartan(n))

def refl(C, i):
    n = C.shape[0]
    M = sp.eye(n)
    M[i, :] = M[i, :] - C[i, :]
    return M

def coxeter(C, order):
    M = sp.eye(C.shape[0])
    for i in order:
        M = refl(C, i - 1) * M
    return M

def std_order(n):
    return [i for i in (4, 2, 3, 5, 1, 6, 7, 8) if i <= n] + list(range(9, n + 1))

def bip_order(n):
    col = {4: 0, 2: 1, 3: 1, 5: 1, 1: 0}
    for i in range(6, n + 1):
        col[i] = 1 - col[i - 1]
    return [i for i in range(1, n + 1) if col[i] == 1] + [i for i in range(1, n + 1) if col[i] == 0]

def polyat(p, M):
    out = sp.zeros(*M.shape)
    for c in Poly(p, x).all_coeffs():
        out = out * M + c * sp.eye(M.shape[0])
    return out

def intbasis(K):
    B = []
    for v in K.nullspace():
        d = sp.ilcm(*[sp.fraction(e)[1] for e in v])
        B.append((v * d).T)
    return Matrix.vstack(*B) if B else sp.zeros(0, K.shape[0])

cyc = lambda m: sp.cyclotomic_poly(m, x)

# ==================================================================
# PART 1: Exact pocket Gram ratio Gk^-1 G in standard & bipartite orders
# ==================================================================
P("================ PART 1: EXACT POCKET CHARPOLYS (STANDARD vs BIPARTITE) ================")
MIRRORS = [
    ("E9/E3",  9, 3, 6,  [2, 3]),
    ("E9/E4",  9, 4, 5,  [5]),
    ("E13",   13, 5, 8,  [8]),
    ("E13_full", 13, 5, 8, [2, 8]),
    ("E18",   18, 6, 12, [12]),
    ("E18_full", 18, 6, 12, [3, 12]),
    ("E25",   25, 7, 18, [18]),
    ("E25_full", 25, 7, 18, [2, 18]),
    ("E38",   38, 8, 30, [30]),
]

RES = {"mirrors": {}, "E38": {}, "uniformity": {}}

for name, N, k, h, parts in MIRRORS:
    C = cartanN(N)
    Ck = cartanN(k)
    pol = sp.prod([cyc(m) for m in parts])
    polys_by_order = {}
    for ord_name, ord_fn in (("standard", std_order), ("bipartite", bip_order)):
        M = coxeter(C, ord_fn(N))
        B = intbasis(polyat(pol, M))
        zero_nodes = [j + 1 for j in range(N) if all(B[i, j] == 0 for i in range(B.shape[0]))]
        assert zero_nodes == [k + 1], f"{name} {ord_name}: zero nodes {zero_nodes}"
        G = B * C * B.T
        Rk = B[:, :k]
        Gk = Rk * Ck * Rk.T
        Kmat = Gk.inv() * G
        cp = factor(Kmat.charpoly(kappa_sym).as_expr())
        polys_by_order[ord_name] = cp
    assert polys_by_order["standard"] == polys_by_order["bipartite"], f"Mismatch for {name}"
    P(f"  {name:10s} (N={N:2d}, k={k}, h={h:2d}, parts={parts}): charpoly(Gk^-1 G) = {polys_by_order['standard']}")
    RES["mirrors"][name] = {
        "N": N, "k": k, "h": h, "parts": parts,
        "charpoly_Gk_inv_G": str(polys_by_order["standard"]),
        "same_for_standard_and_bipartite": True,
    }

# ==================================================================
# PART 2: Exact verification of kappa_m = 1 + h u_end(m)^2 / (2 sin^2(pi m/h))
# via exact adjacency eigenvectors over cyclotomic fields
# ==================================================================
P("\n================ PART 2: EXACT ADJACENCY EIGENVECTORS & KAPPA_M ================")

def adj_matrix(k):
    Ck = cartanN(k)
    return 2 * sp.eye(k) - Ck

def exact_kappa_for_m(k, h, m):
    """Compute exact kappa_m in Q(cos(pi*m/h)) directly from A_k = 2I - C_k."""
    theta = pi * m / h
    lam = 2 * cos(theta)
    Ak = adj_matrix(k)
    # Build (Ak - lam*I) over exact trig field; use sp.nsimplify or trigsimp carefully,
    # OR even better: work purely algebraically in the minimal polynomial of lam!
    return theta, lam

def exact_nullvec_poly(Ak, minpoly_lam):
    """Wait: work in Q[s]/<minpoly_lam(s)> for exactness without trig expression swell."""
    pass

# Better: for each (name, k, h, m_list), work cleanly with exact cyclotomic / algebraic numbers!
# Notice that for E_k (k >= 4), all eigenvalues of A_k are simple!
# Let's check simplicity of eigenvalues of A_k for k = 3..8 first!
for k in range(3, 9):
    Ak = adj_matrix(k)
    cp_A = factor(Ak.charpoly(x).as_expr())
    P(f"  Adjacency matrix A_{k} charpoly: {cp_A}")

# For E3 = A2 x A1:
#   A2 (nodes 1, 3): eigenvalues +1 (m=2, h=6) and -1 (m=4, h=6).
#   A1 (node 2): eigenvalue 0 (m=3, h=6).
# For E4..E8: ALL eigenvalues of A_k are SIMPLE (squarefree charpoly)!
# Let's verify squarefreeness!
for k in range(3, 9):
    Ak = adj_matrix(k)
    p = Poly(Ak.charpoly(x).as_expr(), x)
    assert p.is_sqf, f"A_{k} not squarefree!"
P("  All A_3..A_8 characteristic polynomials are squarefree (all eigenvalues simple).")

def kappa_from_adj_exact(k, h, m):
    """
    Exact algebraic computation of u_end(m)^2 and kappa_m using exact minimal polynomial
    of z = exp(i*pi*m/h) or directly using exact cofactor / adjugate of (x*I - A_k)!
    Wait: since every eigenvalue lambda_m of A_k is SIMPLE, the projector onto the lambda_m
    eigenspace is P_m = prod_{j != m} (A_k - lambda_j I) / prod_{j != m} (lambda_m - lambda_j),
    or equivalently the residue of (x*I - A_k)^{-1} at x = lambda_m:
        u_i(m)^2 = (P_m)_{i,i} = adj(lambda_m I - A_k)_{i,i} / p'(lambda_m)  !!
    THIS IS PURELY POLYNOMIAL IN lambda_m = 2 cos(pi*m/h) WITH RATIONAL COEFFICIENTS!
    """
    Ak = adj_matrix(k)
    p_expr = Ak.charpoly(x).as_expr()
    p_poly = Poly(p_expr, x)
    dp_expr = sp.diff(p_expr, x)
    # Adjugate diagonal entries at end node(s)
    M = x * sp.eye(k) - Ak
    if k >= 4:
        # end node is node k (index k-1)
        minor_mat = M[:k-1, :k-1]
        num_expr = minor_mat.det()
    else:
        # k == 3: E3 = A2 x A1. Component A2 has end node 3 (index 2), component A1 has node 2 (index 1).
        # Wait: for m=2,4 (A2, lam = +-1), minor at node 3; for m=3 (A1, lam = 0), minor at node 2.
        num_expr = None
    return p_expr, dp_expr, num_expr

# Let's test this exact adjugate/resolvent identity!
# Note: for x = 2*cos(theta), 2*sin^2(theta) = 2 - 2*cos^2(theta) = (4 - x^2)/2 !
# So kappa_m = 1 + h * u_end(m)^2 / ((4 - x^2)/2) = 1 + 2*h * u_end(m)^2 / (4 - x^2) !
# Notice x^2 = 4 cos^2(pi*m/h) = 2 + 2 cos(2*pi*m/h) = 2 + t, where t = 2 cos(2*pi*m/h)!
# So 4 - x^2 = 2 - t = 4 sin^2(pi*m/h)!
# And u_end(m)^2 = num(x) / p'(x) is EVEN in x (since A_k is bipartite), so it's a rational function of x^2 = 2 + t!

P("\n  Exact rational formula kappa(x) = 1 + 2*h * minor(x) / ((4 - x^2) * p'(x)) evaluated mod each irreducible factor:")

def mod_reduce(rat_expr, mod_poly, var):
    """Reduce rational function num(var)/den(var) modulo irreducible polynomial mod_poly(var) over Q."""
    num, den = sp.fraction(sp.together(rat_expr))
    Pnum = Poly(num, var, domain='QQ')
    Pden = Poly(den, var, domain='QQ')
    Pmod = Poly(mod_poly, var, domain='QQ')
    inv_den = sp.invert(Pden, Pmod)
    rem = (Pnum * inv_den) % Pmod
    return rem.as_expr()

# Special check for E3 (k=3, h=6)
P("\n--- E9 / E3 (k=3, h=6, E3 = A2 x A1) ---")
# A2 = [[0,1],[1,0]], charpoly x^2-1, p'(x)=2x, minor at node 3 = x -> u_3^2 = x/(2x) = 1/2 for x=+-1 (m=2,4)
# A1 = [[0]], charpoly x, p'(x)=1, minor=1 -> u_2^2 = 1 for x=0 (m=3)
kap_E3_Phi3 = 1 + 2 * 6 * R(1, 2) / (4 - 1)
kap_E3_Phi2 = 1 + 2 * 6 * R(1, 1) / (4 - 0)
P(f"  E3 in E9, Phi_3 (m=2,4; lam=+-1): u_3^2 = 1/2, kappa = {kap_E3_Phi3}")
P(f"  E3 in E9, Phi_2 (m=3; lam=0):   u_2^2 = 1,   kappa = {kap_E3_Phi2}")
assert (kappa_sym - kap_E3_Phi3)**2 * (kappa_sym - kap_E3_Phi2) == Poly(RES["mirrors"]["E9/E3"]["charpoly_Gk_inv_G"], kappa_sym).as_expr() or \
       sp.expand((kappa_sym - 3)**2 * (kappa_sym - 4)) == sp.expand(sp.sympify(RES["mirrors"]["E9/E3"]["charpoly_Gk_inv_G"]))
RES["mirrors"]["E9/E3"]["kappa_exact"] = {"Phi_3 (m=2,4)": "3", "Phi_2 (m=3)": "4"}

# Now E4..E8 uniformly!
MIRROR_SPECS = [
    ("E9/E4", 4, 5,  [(5,  [1, 2])]),
    ("E13",   5, 8,  [(8,  [1, 3]), (2, [4])]),
    ("E18",   6, 12, [(12, [1, 5]), (3, [4])]),
    ("E25",   7, 18, [(18, [1, 5, 7]), (2, [9])]),
    ("E38",   8, 30, [(30, [1, 7, 11, 13])]),
]

# Also let's compute the minimal polynomial of x = 2*cos(pi*m/h) and t = 2*cos(2*pi*m/h)
# Note: T_2(x/2) = x^2/2 - 1, so t = 2*cos(2*pi*m/h) = x^2 - 2!
for name, k, h, fac_list in MIRROR_SPECS:
    P(f"\n--- {name} (k={k}, h={h}) ---")
    p_expr, dp_expr, minor_expr = kappa_from_adj_exact(k, h, None)
    # Express p_expr, dp_expr, minor_expr in terms of t = x^2 - 2 (since A_k is bipartite, minor/dp is even in x!)
    # Wait: p_expr(x) for odd k has a factor x; p_expr/dp_expr or minor/dp_expr is ALWAYS even in x!
    u_sq_rat = sp.together(minor_expr / dp_expr)
    # Check it is even in x:
    assert simplify(u_sq_rat - u_sq_rat.subs(x, -x)) == 0, f"{name}: u_end^2 not even in x!"
    # Substitute x^2 -> t + 2:
    # Since u_sq_rat is even in x, write numerator and denominator as polynomials in x^2
    num_u, den_u = sp.fraction(u_sq_rat)
    Pnum_u = Poly(num_u, x)
    Pden_u = Poly(den_u, x)
    # Check whether num_u and den_u are both even or both odd in x
    if all(deg % 2 == 1 for (deg,), _ in Pnum_u.terms()):
        num_u = expand(num_u / x)
        den_u = expand(den_u / x)
    y = Symbol('y') # y = x^2 = t + 2
    num_y = Poly(num_u, x).subs(x**2, y) # Wait: let's substitute degree by degree cleanly
    def to_y(expr_even):
        terms = Poly(expr_even, x, domain='QQ').terms()
        return sum(coeff * y**(deg // 2) for (deg,), coeff in terms)
    u_sq_t = sp.together(to_y(num_u).subs(y, t_sym + 2) / to_y(den_u).subs(y, t_sym + 2))
    kap_t_rat = sp.together(1 + 2 * h * u_sq_t / (2 - t_sym))
    P(f"  u_end^2 as rational function of t = 2 cos(2*pi*m/{h}): {factor(u_sq_t)}")
    P(f"  kappa(t) as rational function of t = 2 cos(2*pi*m/{h}): {factor(kap_t_rat)}")

    # Factor charpoly of A_k into irreducibles over QQ
    cp_factors = sp.factor_list(p_expr, x)[1]
    P(f"  Irreducible factors of charpoly(A_{k}): {[(str(f), mult) for f, mult in cp_factors]}")

    # For each cyclotomic factor q in fac_list, find exact minimal polynomial of t = 2*cos(2*pi*m/h)
    # Note: 2*cos(2*pi*m/h) has minimal polynomial obtained from Phi_{h_eff} or Psi_n:
    # Specifically, for m with gcd(m, h) = h/q, 2*pi*m/h = 2*pi*m'/q with gcd(m', q) = 1.
    # Let zeta_q = exp(2*pi*i/q). Minimal poly of t = zeta_q + zeta_q^-1 over Q:
    # We can get it directly from the factor of p_expr(x) containing 2*cos(pi*m/h)!
    for q, m_list in fac_list:
        m0 = m_list[0]
        val_lam = mp.mpf(2) * mp.cos(mp.pi * m0 / h)
        # Pick the irreducible factor of p_expr satisfied by val_lam
        matched_f = None
        for f_expr, _ in cp_factors:
            # evaluate f_expr at val_lam in 70 dps
            poly_f = Poly(f_expr, x, domain='QQ')
            v = mp.mpf(0)
            for c in poly_f.all_coeffs():
                v = v * val_lam + mp.mpf(int(c))
            if abs(v) < mp.mpf('1e-50'):
                matched_f = f_expr
                break
        assert matched_f is not None, f"No factor matched m={m0} for {name}"
        # Now reduce u_sq_rat and kappa_rat mod matched_f in x, AND convert to t = x^2 - 2!
        # Find minimal poly of t = x^2 - 2:
        # Since matched_f(x) is irreducible and x^2 = t + 2:
        # If matched_f is even in x, substitute x^2 -> t + 2; else resultant_x(matched_f(x), t - (x^2 - 2))
        res_t = sp.resultant(matched_f, t_sym - (x**2 - 2), x)
        fac_t = sp.factor_list(res_t, t_sym)[1][0][0] # irreducible minimal poly of t = 2*cos(2*pi*m/h)
        u_sq_mod_t = mod_reduce(u_sq_rat.subs(x**2, t_sym + 2) if Poly(sp.fraction(u_sq_rat)[0], x).total_degree() % 2 == 0 and Poly(sp.fraction(u_sq_rat)[1], x).total_degree() % 2 == 0 else u_sq_t, fac_t, t_sym)
        # Safer: always reduce u_sq_t mod fac_t!
        u_sq_mod_t = mod_reduce(u_sq_t, fac_t, t_sym)
        kap_mod_t = mod_reduce(kap_t_rat, fac_t, t_sym)
        kap_mod_u = expand(kap_mod_t.subs(t_sym, 2 * u_sym))

        P(f"  Part Phi_{q} (m in {m_list}):")
        P(f"    minpoly of lambda = 2 cos(pi*m/{h}): {matched_f}")
        P(f"    minpoly of t = 2 cos(2*pi*m/{h}): {fac_t}")
        P(f"    u_end(m)^2 mod minpoly(t) = {u_sq_mod_t}")
        P(f"    kappa_m as poly in t = 2 cos(2*pi*m/{h}): {kap_mod_t}")
        P(f"    kappa_m as poly in u = cos(2*pi*m/{h}):   {kap_mod_u}")

        # Verify that the minimal polynomial of kap_mod_t over Q divides charpoly(Gk^-1 G)!
        minpoly_kap = sp.resultant(Poly(fac_t, t_sym).as_expr(), kappa_sym - kap_mod_t, t_sym)
        minpoly_kap_irred = sp.factor_list(minpoly_kap, kappa_sym)[1][0][0]
        # Check exact divisibility in charpoly(Gk^-1 G)
        cp_key = name + ("_full" if len(fac_list) > 1 and name in ("E13", "E18", "E25") else "")
        target_cp = sp.sympify(RES["mirrors"][cp_key if cp_key in RES["mirrors"] else name]["charpoly_Gk_inv_G"])
        quo, rem_cp = sp.div(Poly(target_cp, kappa_sym), Poly(minpoly_kap_irred, kappa_sym))
        assert rem_cp.is_zero, f"minpoly {minpoly_kap_irred} does not divide {target_cp}!"
        P(f"    minpoly(kappa) = {minpoly_kap_irred}  [EXACTLY divides charpoly(Gk^-1 G)]")

        # Also check each m in m_list numerically to 70 dps to confirm the exact assignment m -> root!
        vals_str = []
        for m in m_list:
            t_val = mp.mpf(2) * mp.cos(2 * mp.pi * m / h)
            u_val = mp.cos(2 * mp.pi * m / h)
            # evaluate kap_mod_t at t_val
            coeffs_k = Poly(kap_mod_t, t_sym).all_coeffs()
            kv = mp.mpf(0)
            for c in coeffs_k:
                kv = kv * t_val + mp.mpf(sp.Rational(c).p) / mp.mpf(sp.Rational(c).q)
            # evaluate minpoly_kap_irred at kv
            mk_coeffs = Poly(minpoly_kap_irred, kappa_sym).all_coeffs()
            mv = mp.mpf(0)
            for c in mk_coeffs:
                mv = mv * kv + mp.mpf(int(c))
            assert abs(mv) < mp.mpf('1e-55')
            vals_str.append((m, mp.nstr(kv, 15)))
        P(f"    m -> kappa (15 digits): {vals_str}")

# ==================================================================
# PART 3: Explicit radical / phi / cos forms for E9, E13, E18, E25, E38
# ==================================================================
P("\n================ PART 3: EXACT RADICAL / PHI / COS FORMS ================")

# E9/E4: t^2 + t - 1 = 0, t = 2 cos(2*pi*m/5)
# For m=1: t = phi - 1 (since phi^2 - phi - 1 = 0 => (phi-1)^2 + (phi-1) - 1 = phi^2 - phi - 1 = 0, positive)
# For m=2: t = -phi
P("  E9/E4 (k=4, h=5): kappa = 3 + t = 3 + 2 cos(2*pi*m/5)")
P("    m=1,4: t = phi - 1  =>  kappa = phi + 2  (check: (phi+2)^2 - 5(phi+2) + 5 =", expand((phi_sym + 2)**2 - 5*(phi_sym + 2) + 5).subs(phi_sym**2, phi_sym + 1), ")")
P("    m=2,3: t = -phi     =>  kappa = 3 - phi  (check: (3-phi)^2 - 5(3-phi) + 5 =", expand((3 - phi_sym)**2 - 5*(3 - phi_sym) + 5).subs(phi_sym**2, phi_sym + 1), ")")

# E13: kappa^2 - 6*kappa + 7 = 0
P("  E13 (k=5, h=8): kappa = 3 + t = 3 + 2 cos(2*pi*m/8)")
P("    m=1,7: t = sqrt(2)   =>  kappa = 3 + sqrt(2)")
P("    m=3,5: t = -sqrt(2)  =>  kappa = 3 - sqrt(2)")
P("    m=4 (Phi_2): kappa = 3")

# E18: kappa^2 - 8*kappa + 13 = 0
P("  E18 (k=6, h=12): kappa = 4 + t = 4 + 2 cos(2*pi*m/12)")
P("    m=1,11: t = sqrt(3)  =>  kappa = 4 + sqrt(3)")
P("    m=5,7:  t = -sqrt(3) =>  kappa = 4 - sqrt(3)")
P("    m=4,8 (Phi_3): kappa = 3")

# E25: kappa^3 - 15*kappa^2 + 63*kappa - 73 = 0
P("  E25 (k=7, h=18): kappa = 5 + 2*t = 5 + 4 cos(2*pi*m/18) for m=1,5,7 (and 17,13,11)")
P("    m=9 (Phi_2): kappa = 4")

# E38: kappa^4 - 34*kappa^3 + 336*kappa^2 - 1294*kappa + 1711 = 0
P("\n--- E38 (k=8, h=30) DEEP ALGEBRAIC ANALYSIS ---")
P38 = kappa_sym**4 - 34*kappa_sym**3 + 336*kappa_sym**2 - 1294*kappa_sym + 1711
disc38 = sp.discriminant(P38, kappa_sym)
P(f"  P38(kappa) = {P38}")
P(f"  discriminant(P38) = {disc38} = {sp.factorint(disc38)}")
P(f"  Note: 1711 = 29 * 59; sqrt(disc) is rational? {sp.integer_nthroot(disc38, 2)[1]}")

# Galois group / factorization over Q(phi) (where phi^2 - phi - 1 = 0):
# Let's factor P38 over Q(sqrt(5)), then rewrite sqrt(5) -> 2*phi - 1!
fac_Qphi = sp.factor(P38, extension=[sqrt(5)])
P(f"  Factorization of P38 over Q(phi) (where phi^2 - phi - 1 = 0):")
factors_over_phi = sp.factor_list(P38, extension=[sqrt(5)])[1]
q_factors = []
for f_e, mult in factors_over_phi:
    f_phi = sp.collect(expand(f_e.subs(sqrt(5), 2*phi_sym - 1)), kappa_sym)
    q_factors.append(f_phi)
    P(f"    quadratic factor: {f_phi}")

# Verify product of the two quadratics mod (phi^2 - phi - 1) equals P38!
prod_check = expand(q_factors[0] * q_factors[1])
prod_mod = sp.rem(Poly(prod_check, phi_sym), Poly(phi_sym**2 - phi_sym - 1, phi_sym)).as_expr()
assert expand(prod_mod - P38) == 0
P(f"  Verified product mod (phi^2 - phi - 1) == P38 identically.")

# Solve each quadratic over Q(phi) explicitly (never writing sqrt(5)!):
roots_E38_phi = []
for idx, qf in enumerate(q_factors):
    p_qf = Poly(qf, kappa_sym)
    a, b, c = p_qf.all_coeffs()
    disc_q = expand(b**2 - 4*a*c)
    disc_q_mod = sp.rem(Poly(disc_q, phi_sym), Poly(phi_sym**2 - phi_sym - 1, phi_sym)).as_expr()
    # Check norm of disc_q_mod in Q(phi): N(u + v*phi) = u^2 + u*v - v^2
    pc = Poly(disc_q_mod, phi_sym).all_coeffs()
    v_c, u_c = (pc[0], pc[1]) if len(pc) == 2 else (0, pc[0])
    norm_d = u_c**2 + u_c*v_c - v_c**2
    P(f"  Quadratic {idx+1}: ({qf}) = 0")
    P(f"    discriminant in Z[phi]: {disc_q_mod}, norm = {norm_d} = {sp.factorint(abs(norm_d))}")
    for sgn in (+1, -1):
        # evaluate numerically in 70 dps with phi = (1 + sqrt(5))/2
        phi_val = (1 + mp.sqrt(5)) / 2
        b_v = mp.mpf(Poly(b, phi_sym).eval(phi_val))
        d_v = mp.mpf(Poly(disc_q_mod, phi_sym).eval(phi_val))
        r_v = (-b_v + sgn * mp.sqrt(d_v)) / 2
        roots_E38_phi.append((str(simplify((-b)/(2*a))) + (" + " if sgn > 0 else " - ") + f"sqrt({disc_q_mod})/2", r_v))
        P(f"    root ({'+' if sgn>0 else '-'}): ({-b} {'+' if sgn>0 else '-'} sqrt({disc_q_mod})) / 2  ~  {mp.nstr(r_v, 18)}")

# Check square factors in Z[phi] inside the two discriminants:
# 132*phi + 84 = 4 * 3 * phi^4 * (phi + 2)
# 216 - 132*phi = 4 * 3 * (2 - phi)^2 * (3 - phi) = 4 * 3 * phi^-4 * (3 - phi)
d1_check = sp.rem(Poly(4 * 3 * (phi_sym**4) * (phi_sym + 2), phi_sym), Poly(phi_sym**2 - phi_sym - 1, phi_sym)).as_expr()
d2_check = sp.rem(Poly(4 * 3 * (2 - phi_sym)**2 * (3 - phi_sym), phi_sym), Poly(phi_sym**2 - phi_sym - 1, phi_sym)).as_expr()
assert expand(d1_check - (132*phi_sym + 84)) == 0
assert expand(d2_check - (216 - 132*phi_sym)) == 0
P("  Exact Z[phi] square extraction in E38 roots (with E9 factors kappa_E9 in {phi + 2, 3 - phi}):")
P("    m=1,11: kappa = 3*phi + 7 +- phi^2 * sqrt(3*(phi + 2))      [since 132*phi + 84 = 4 * 3 * phi^4 * (phi + 2)]")
P("    m=7,13: kappa = 10 - 3*phi +- phi^-2 * sqrt(3*(3 - phi))   [since 216 - 132*phi = 4 * 3 * (2 - phi)^2 * (3 - phi), phi^-2 = 2 - phi]")

# Also check if disc_q_mod simplifies by factoring out a square in Z[phi] (e.g. (a + b*phi)^2)!
# Test small squares in Z[phi]: wait, norm_d is 2*7*... or prime? Let's print factorint(norm_d) above.
# Also express kappa_m for E38 in cos(2*pi*m/30) AND in (cos(2*pi*m/30), phi)!
# Wait: earlier we computed kap_mod_t for E38 in t = 2*cos(2*pi*m/30) (degree <= 3 in t)!
# Let's match which m in {1, 7, 11, 13} corresponds to which root!
# Let's get kap_mod_t for E38 specifically:
p38_expr, dp38_expr, minor38_expr = kappa_from_adj_exact(8, 30, None)
u38_sq = sp.together(minor38_expr / dp38_expr)
num38, den38 = sp.fraction(u38_sq)
y = Symbol('y')
num38_y = sum(c * y**(d[0]//2) for d, c in Poly(num38, x, domain='QQ').terms())
den38_y = sum(c * y**(d[0]//2) for d, c in Poly(den38, x, domain='QQ').terms())
kap38_t_rat = sp.together(1 + 2 * 30 * (num38_y / den38_y).subs(y, t_sym + 2) / (2 - t_sym))
# Minpoly of t = 2*cos(2*pi*m/30) for gcd(m, 30) = 1:
# Note: 2*cos(2*pi*m/30) = 2*cos(pi*m/15) has minpoly of degree 4:
# Phi_30(z) = z^8 + z^7 - z^5 - z^4 - z^3 + z + 1 -> in t = z + z^-1:
# Wait: cos(pi*m/15) has 2*cos(pi*m/15) = -(zeta_15^m' + zeta_15^-m')? Yes, exp(i*pi/15) = -exp(i*pi*16/15) = -zeta_15^8.
# Anyway, minpoly of t = 2*cos(2*pi*m/30) is t^4 - t^3 - 4*t^2 + 4*t + 1 (let's verify!):
cp38_factors = sp.factor_list(p38_expr, x)[1]
# For E38, charpoly of A_8 is irreducible of degree 8 (all 8 eigenvalues are Phi_30!), let's check!
assert len(cp38_factors) == 1
minpoly_lam38 = cp38_factors[0][0]
res_t38 = sp.resultant(minpoly_lam38, t_sym - (x**2 - 2), x)
minpoly_t38 = sp.factor_list(res_t38, t_sym)[1][0][0]
kap38_mod_t = mod_reduce(kap38_t_rat, minpoly_t38, t_sym)
kap38_mod_u = expand(kap38_mod_t.subs(t_sym, 2 * u_sym))
P(f"\n  E38 minpoly of t = 2 cos(2*pi*m/30): {minpoly_t38}")
P(f"  E38 kappa_m as unique degree<=3 poly in t = 2 cos(2*pi*m/30):")
P(f"    kappa_m = {kap38_mod_t}")
P(f"  E38 kappa_m as unique degree<=3 poly in u = cos(2*pi*m/30):")
P(f"    kappa_m = {kap38_mod_u}")

# Also express kappa_m as a Fourier sum: c0 + c1 cos(2*pi*m/30) + c2 cos(4*pi*m/30) + c3 cos(6*pi*m/30)
# Using Chebyshev: t = 2 cos(a), t^2 = 2 + 2 cos(2a), t^3 = 6 cos(a) + 2 cos(3a)
c1_sym, c2_sym, c3_sym = sp.symbols('c1 c2 c3') # c_r = cos(2*pi*r*m/30)
kap38_fourier = expand(kap38_mod_t.subs({t_sym**3: 6*c1_sym + 2*c3_sym, t_sym**2: 2 + 2*c2_sym, t_sym: 2*c1_sym}))
# Wait: sympy subs order matters if t_sym is substituted first; do polynomial coefficients explicitly!
poly_k38 = Poly(kap38_mod_t, t_sym, domain='QQ')
a3, a2, a1, a0 = [poly_k38.nth(i) for i in (3, 2, 1, 0)]
fourier_0 = a0 + 2*a2
fourier_1 = 2*a1 + 6*a3
fourier_2 = 2*a2
fourier_3 = 2*a3
P(f"  E38 kappa_m in harmonics cos(2*pi*r*m/30):")
P(f"    kappa_m = ({fourier_0}) + ({fourier_1})*cos(2*pi*m/30) + ({fourier_2})*cos(4*pi*m/30) + ({fourier_3})*cos(6*pi*m/30)")

# Also test expressing E38 kappa_m in (1, cos(2*pi*m/30), phi, phi*cos(2*pi*m/30))!
# Wait: since Q(phi) is the quadratic subfield of Q(cos(2*pi/30)), {1, phi, u, phi*u} spans Q(cos(2*pi/30)) over Q!
# Let's express phi in terms of t = 2*cos(2*pi*m/30) for each m in {1, 7, 11, 13}:
# Note: cos(2*pi/5) = (phi - 1)/2, so 2*cos(6*pi/15) = 2*cos(2*pi/5) = phi - 1!
# Wait: 6*pi*m/30 = pi*m/5! Wait: 2*pi*(3m)/30 = pi*m/5: for m=1, 3m=3, cos(6*pi/30) = cos(pi/5) = phi/2!
# So 2*cos(3 * 2*pi*m/30) = 2*cos(pi*m/5):
#   for m=1: 2*cos(pi/5) = phi
#   for m=7: 2*cos(7*pi/5) = 2*cos(3*pi/5) = -(phi - 1) = 1 - phi
#   for m=11: 2*cos(11*pi/5) = 2*cos(pi/5) = phi
#   for m=13: 2*cos(13*pi/5) = 2*cos(3*pi/5) = 1 - phi
# Wait: let's express kappa_m in terms of phi(m) = 2*cos(pi*m/5) and u = cos(2*pi*m/30)!
# Notice t^3 - 3t = 2*cos(3 * 2*pi*m/30) = 2*cos(pi*m/5) = s_m, where s_m = phi for m in {1,11} and s_m = 1 - phi for m in {7,13}!
# Let's check exact identity in Q[t]/<minpoly_t38>:
# Since minpoly_t38 = t^4 - t^3 - 4*t^2 + 4*t + 1, does s = t^3 - 3*t satisfy s^2 - s - 1 = 0 mod minpoly_t38?
s_in_t = t_sym**3 - 3*t_sym
rem_s = sp.rem(Poly(s_in_t**2 - s_in_t - 1, t_sym), Poly(minpoly_t38, t_sym))
assert rem_s.is_zero
P("  Verified: s = t^3 - 3*t = 2*cos(pi*m/5) satisfies s^2 - s - 1 = 0 identically mod minpoly_t38!")
# And notice t^2 - t - 1? No, what is {1, s, t, s*t} basis?
# Solve kappa_m = A + B*s + C*t + D*s*t mod minpoly_t38!
A_s, B_s, C_s, D_s = sp.symbols('A_s B_s C_s D_s')
ansatz = A_s + B_s * s_in_t + C_s * t_sym + D_s * t_sym * s_in_t
rem_ans = Poly(sp.rem(Poly(ansatz, t_sym), Poly(minpoly_t38, t_sym)).as_expr() - kap38_mod_t, t_sym)
sol_ABCD = sp.solve([rem_ans.nth(i) for i in range(4)], [A_s, B_s, C_s, D_s])
P(f"  E38 kappa_m in basis (1, s, t, s*t) where s = 2*cos(pi*m/5) in {{phi, 1-phi}}, t = 2*cos(2*pi*m/30):")
P(f"    A={sol_ABCD[A_s]}, B={sol_ABCD[B_s]}, C={sol_ABCD[C_s]}, D={sol_ABCD[D_s]}")
P(f"    => kappa_m = ({sol_ABCD[A_s]} + {sol_ABCD[B_s]}*s) + ({sol_ABCD[C_s]} + {sol_ABCD[D_s]}*s)*2*cos(2*pi*m/30)")
# Also check in terms of u = cos(2*pi*m/30) = t/2:
P(f"    => kappa_m = ({sol_ABCD[A_s]} + {sol_ABCD[B_s]}*s) + ({2*sol_ABCD[C_s]} + {2*sol_ABCD[D_s]}*s)*cos(2*pi*m/30)")

# Match each m in {1, 7, 11, 13} to its exact (s, root, numeric value, quadratic factor)
P("\n  Exact correspondence m -> (s = 2 cos(pi*m/5), exact kappa_m in cos(2*pi*m/30) and phi, numeric value):")
phi_mp = (1 + mp.sqrt(5)) / 2
e38_by_m = {}
for m in (1, 7, 11, 13):
    # exact s value
    s_val = phi_sym if m in (1, 11) else (1 - phi_sym)
    s_mp = phi_mp if m in (1, 11) else (1 - phi_mp)
    t_mp = 2 * mp.cos(2 * mp.pi * m / 30)
    k_mp = mp.mpf(sp.Rational(sol_ABCD[A_s]).p)/sp.Rational(sol_ABCD[A_s]).q \
         + (mp.mpf(sp.Rational(sol_ABCD[B_s]).p)/sp.Rational(sol_ABCD[B_s]).q) * s_mp \
         + (mp.mpf(sp.Rational(sol_ABCD[C_s]).p)/sp.Rational(sol_ABCD[C_s]).q \
            + (mp.mpf(sp.Rational(sol_ABCD[D_s]).p)/sp.Rational(sol_ABCD[D_s]).q) * s_mp) * t_mp
    # check which quadratic factor over Q(phi) vanishes at k_mp!
    matched_qf = None
    for idx, qf in enumerate(q_factors):
        val_qf = sum(mp.mpf(Poly(c, phi_sym).eval(phi_mp)) * (k_mp ** (2 - p_i)) for p_i, c in enumerate(Poly(qf, kappa_sym).all_coeffs()))
        if abs(val_qf) < mp.mpf('1e-50'):
            matched_qf = idx + 1
    P(f"    m={m:2d}: s={str(s_val):7s}, quad_factor={matched_qf}, kappa = ({sol_ABCD[A_s] + sol_ABCD[B_s]*s_val}) + ({2*(sol_ABCD[C_s] + sol_ABCD[D_s]*s_val)})*cos(2*pi*{m}/30)  ~  {mp.nstr(k_mp, 16)}")
    e38_by_m[m] = {
        "s": str(s_val),
        "quadratic_factor_index": matched_qf,
        "numeric": mp.nstr(k_mp, 20),
    }

RES["E38"] = {
    "minpoly": str(P38),
    "discriminant": str(disc38),
    "discriminant_factors": {str(k_): v_ for k_, v_ in sp.factorint(disc38).items()},
    "quadratic_factors_over_Q_phi": [str(q) for q in q_factors],
    "roots_over_Q_phi": [r[0] for r in roots_E38_phi],
    "minpoly_t": str(minpoly_t38),
    "kappa_in_t": str(kap38_mod_t),
    "kappa_in_u": str(kap38_mod_u),
    "kappa_fourier": f"({fourier_0}) + ({fourier_1})*cos(2*pi*m/30) + ({fourier_2})*cos(4*pi*m/30) + ({fourier_3})*cos(6*pi*m/30)",
    "kappa_in_s_and_cos": f"({sol_ABCD[A_s]} + {sol_ABCD[B_s]}*s) + ({2*sol_ABCD[C_s]} + {2*sol_ABCD[D_s]}*s)*cos(2*pi*m/30)  [s = 2*cos(pi*m/5) in {{phi, 1-phi}}]",
    "by_m": e38_by_m,
}

# ==================================================================
# PART 4: Algebraic anatomy across k = 3..8 — why E8 breaks uniformity!
# ==================================================================
P("\n================ PART 4: ALGEBRAIC ANATOMY OF THE UNIFORMITY BREAK AT E8 ================")
# Let's compute the exact general tree T(3, 2, r) eigenvector norm and end-entry formula
# for k = 4, 5, 6, 7, 8 (so r = k - 3 = 1, 2, 3, 4, 5)!
# Set hub entry v_4 = 1, theta = pi*m/h, z = exp(i*theta).
# On arm 1 (nodes 1, 3; l1 = 2): v_3 = sin(2t)/sin(3t), v_1 = sin(t)/sin(3t).
#   sum sq on arm 1 = (sin^2(t) + sin^2(2t))/sin^2(3t).
# On arm 2 (node 2; l2 = 1): v_2 = sin(t)/sin(2t) = 1/(2 cos t).
#   sum sq on arm 2 = sin^2(t)/sin^2(2t).
# On arm 3 (nodes 5..k; l3 = k-4 = r-1): v_k = sin(t)/sin(r*t),
#   sum sq on arm 3 = sum_{j=1}^{r-1} sin^2(j*t) / sin^2(r*t).
# Total ||v||^2 = 1 + (sin^2(t)+sin^2(2t))/sin^2(3t) + sin^2(t)/sin^2(2t) + sum_{j=1}^{r-1} sin^2(j*t)/sin^2(r*t).
# Wait: for r = 1 (k = 4), arm 3 is empty and the end node IS node 4 (v_end = 1)!
# Let's check this general arm formula symbolically for k = 4..8!

th = Symbol('theta')
# Express everything in c = cos(theta) = x/2, and check against our exact kappa(t) above!
# Better: use trig functions expanded in x = 2*cos(theta) via Chebyshev U_n(x/2) = sin((n+1)theta)/sin(theta)!
def U_cheb(n, x_var):
    """U_n(x_var/2) = sin((n+1)*theta)/sin(theta) as a polynomial in x_var = 2*cos(theta)."""
    if n < 0:
        return sp.Integer(0)
    if n == 0:
        return sp.Integer(1)
    if n == 1:
        return x_var
    u0, u1 = sp.Integer(1), x_var
    for _ in range(2, n + 1):
        u0, u1 = u1, expand(x_var * u1 - u0)
    return u1

# Wait: v_j / v_hub = U_{j-1}(x) / U_l(x)!
# So sum_{j=1}^l (v_j / v_hub)^2 = sum_{j=1}^l U_{j-1}(x)^2 / U_l(x)^2!
# And (v_end / v_hub)^2 = 1 / U_{r-1}(x)^2 (for k >= 5; and 1 for k = 4 since r-1 = 0 and U_0 = 1)!
# Look at the hub equation: x = U_1(x)/U_2(x) + U_0(x)/U_1(x) + U_{r-2}(x)/U_{r-1}(x)
# Let's verify that clearing denominators gives the EXACT characteristic polynomial (up to sign/constant) of A_k!
# And let's compute S_k(x) = ||v||^2 * U_{r-1}(x)^2  (so u_end(m)^2 = 1 / S_k(x))!
# Wait: u_end(m)^2 = v_end^2 / ||v||^2 = (1/U_{r-1}^2) / ||v||^2 = 1 / (U_{r-1}^2 * ||v||^2)!
# Wait: does the hub equation eliminate U_2(x) or simplify S_k(x)? Let's check!

def even_x_to_t(expr):
    """Convert an even polynomial in x to a polynomial in t = x^2 - 2."""
    p = Poly(expand(expr), x, domain='QQ')
    for (deg,), _ in p.terms():
        assert deg % 2 == 0, f"Expression {expr} is not even in x!"
    return expand(sum(c * (t_sym + 2)**(deg // 2) for (deg,), c in p.terms()))

for k in range(4, 9):
    r = k - 3
    arm1_sq = (U_cheb(0, x)**2 + U_cheb(1, x)**2) / U_cheb(2, x)**2
    arm2_sq = U_cheb(0, x)**2 / U_cheb(1, x)**2
    arm3_sq = sum(U_cheb(j - 1, x)**2 for j in range(1, r)) / U_cheb(r - 1, x)**2
    norm_sq_over_vhub = sp.together(1 + arm1_sq + arm2_sq + arm3_sq)
    # Also note the hub equation:
    hub_eq = sp.together(x - U_cheb(1, x)/U_cheb(2, x) - U_cheb(0, x)/U_cheb(1, x) - U_cheb(r - 2, x)/U_cheb(r - 1, x))
    num_hub, den_hub = sp.fraction(hub_eq)
    cp_Ak = adj_matrix(k).charpoly(x).as_expr()
    # num_hub divides cp_Ak (the quotient holds eigenvalues with v_hub = 0, e.g. x=0 for k=5,7 and x^2-1 for k=6)
    _, rem_hub = sp.div(Poly(cp_Ak, x, domain='QQ'), Poly(num_hub, x, domain='QQ'))
    assert rem_hub.is_zero, f"k={k}: num_hub={num_hub} does not divide cp={cp_Ak}"
    # u_end^2 = (1 / U_{r-1}^2) / norm_sq_over_vhub
    u_sq_arm = sp.together(1 / (U_cheb(r - 1, x)**2 * norm_sq_over_vhub))
    h_vals = {4: 5, 5: 8, 6: 12, 7: 18, 8: 30}[k]
    P(f"\n  k={k} (r = k-3 = {r}, h = {h_vals}):")
    P(f"    hub equation numerator: {factor(num_hub)} (matches Phi_h factor of charpoly(A_{k}))")
    # Pick the Phi_h factor of cp_Ak in x (which is ALWAYS even in x!):
    # For k=4: x^4 - 3*x^2 + 1; for k=5..8: the highest-degree factor of cp_Ak.
    if k == 4:
        main_fac = cp_Ak
    else:
        main_fac = sorted(sp.factor_list(cp_Ak, x)[1], key=lambda fm: Poly(fm[0], x).total_degree(), reverse=True)[0][0]
    minp_t_m = sp.factor_list(sp.resultant(main_fac, t_sym - (x**2 - 2), x), t_sym)[1][0][0]

    inv_u_sq_mod = mod_reduce(1 / u_sq_arm, main_fac, x)
    inv_u_t = mod_reduce(even_x_to_t(inv_u_sq_mod), minp_t_m, t_sym)
    P(f"    1 / u_end(m)^2 mod Phi_{h_vals} factor (in t = 2 cos(2*pi*m/{h_vals})): {inv_u_t}  [factor: {factor(inv_u_t)}]")
    kap_check = mod_reduce(1 + 2 * h_vals / ((2 - t_sym) * inv_u_t), minp_t_m, t_sym)
    P(f"    kappa_m = {kap_check}")

    u_sq_times_h = mod_reduce(h_vals / inv_u_t, minp_t_m, t_sym)
    P(f"    h * u_end(m)^2 = {u_sq_times_h}   [factor: {factor(u_sq_times_h)}]")
    P(f"    4*sin^2(pi*m/h) = 2 - t;  (kappa - 1)/2 = {expand((kap_check - 1)/2)}")

    p_hub_sq = mod_reduce(1 / norm_sq_over_vhub, main_fac, x)  # u_hub(m)^2
    u_hub_t = mod_reduce(even_x_to_t(p_hub_sq), minp_t_m, t_sym)
    P(f"    h * u_hub(m)^2 = {mod_reduce(h_vals * u_hub_t, minp_t_m, t_sym)}")
    ratio_end_hub = mod_reduce(1 / U_cheb(r - 1, x)**2, main_fac, x)
    ratio_t = mod_reduce(even_x_to_t(ratio_end_hub), minp_t_m, t_sym)
    P(f"    u_end(m)^2 / u_hub(m)^2 = 1 / U_{r-1}(x)^2 = {ratio_t}")

    RES["uniformity"][f"E{k}"] = {
        "k": k, "r": r, "h": h_vals,
        "minpoly_t": str(minp_t_m),
        "kappa_mod_t": str(kap_check),
        "h_u_end_sq_mod_t": str(u_sq_times_h),
        "h_u_hub_sq_mod_t": str(mod_reduce(h_vals * u_hub_t, minp_t_m, t_sym)),
        "u_end_over_u_hub_sq_mod_t": str(ratio_t),
    }

# ==================================================================
# PART 5: Why is kappa_m linear in t for k=4,5,6,7 and cubic in t for k=8?
# Check the constant term (det = product of roots), trace (sum of roots),
# and check the norm / discriminant of (kappa - 1) and (2 - t)!
# ==================================================================
P("\n================ PART 5: TESTING STRUCTURAL FORMULAS IN (k, h, m) ================")
# Notice:
#   E4 (k=4, h=5):  kappa_m = 3 + t     = (k-1) + t         [linear in t]
#   E5 (k=5, h=8):  kappa_m = 3 + t     = (k-2) + t         [linear in t]
#   E6 (k=6, h=12): kappa_m = 4 + t     = (k-2) + t         [linear in t]
#   E7 (k=7, h=18): kappa_m = 5 + 2*t   = (k-2) + 2*t       [linear in t, coeff 2!]
#   E8 (k=8, h=30): kappa_m = polynomial of degree 3 in t!
# Wait: look at (kappa_m - 1) = h * u_end(m)^2 / (2 * sin^2(pi*m/h)) = 2 * h * u_end(m)^2 / (2 - t)!
# Why did 2 * h * u_end(m)^2 divide cleanly by (2 - t) to give:
#   k=4: (2 + t)*(2 - t) = 4 - t^2 ... wait:
#   For k=4: h*u_4^2 = (2+t)*(2-t) / 2 ? Let's check what h*u_end^2 is for each k!
#   Notice above we printed h * u_end(m)^2 for each k! Let's inspect what it equals:
#   For k=4: kappa - 1 = 2 + t => h*u_4^2 = (2 - t)*(2 + t)/2 = 2 - t^2/2 = 2*sin^2(2*pi*m/5)!
#   For k=5: kappa - 1 = 2 + t => h*u_5^2 = (2 - t)*(2 + t)/2? Wait: for k=5, u_5^2 = 1/8 => h*u_5^2 = 1!
#   Wait: if h*u_5^2 = 1, then (kappa - 1) = 2 / (2 - t)!
#   WAIT A SECOND! For t = 2*cos(2*pi*m/8) = +-sqrt(2):
#   2 / (2 - t) = 2*(2 + t) / (4 - t^2) = 2*(2 + t) / (4 - 2) = 2 + t!!
#   HOLD EVERYTHING!! Look at k=5:
#     h*u_5^2 = 1, and 4 - t^2 = 2 (constant!) so 2 / (2 - t) happens to be LINEAR 2 + t!
#   Look at k=6:
#     If kappa - 1 = 3 + t, then h*u_6^2 = (3 + t)*(2 - t)/2 = (6 - t - t^2)/2!
#     With t^2 = 3, (6 - t - 3)/2 = (3 - t)/2! (matches u_6^2 = (3 - sqrt(3))/24 => 12*u_6^2 = (3 - t)/2!)
#   Look at k=7:
#     If kappa - 1 = 4 + 2*t, then h*u_7^2 = (4 + 2*t)*(2 - t)/2 = (2 + t)*(2 - t) = 4 - t^2!
#   Look at k=8:
#     Why does k=8 break?
#     Because for k=4,5,6 the degree of Q(t) is 2 (ANY element of a quadratic field is linear in t!),
#     for k=7 (degree 3) it is a special cancellation in Q(cos(2*pi/18)) where the t^2 coefficient happens to be 0,
#     AND for k=8 (degree 4) neither of those holds!

# Let's check this explicitly in Python! Check the degree of Q(t) = phi(h)/2 for h = 5, 8, 12, 18, 30,
# and check the EXACT formula for h * u_end(m)^2 in terms of (k, h, t) or Chebyshev polynomials!
for name, k, h, fac_list in MIRROR_SPECS:
    q = fac_list[0][0]
    deg_t = Poly(RES["uniformity"][f"E{k}"]["minpoly_t"], t_sym).total_degree()
    P(f"  E{k} (h={h}, Phi_{q}): [Q(cos(2*pi/{h})) : Q] = {deg_t} (since phi({q})/2 = {sp.totient(q)//2})")

# Also check whether kappa - 1 or kappa has a simple trace/sum over m, or if 1/(kappa-1) or something is simpler!
for k in range(4, 9):
    info = RES["uniformity"][f"E{k}"]
    kap_t = Poly(info["kappa_mod_t"], t_sym, domain='QQ')
    minp_t = Poly(info["minpoly_t"], t_sym, domain='QQ')
    # Check 1/(kappa - 1) mod minp_t AND 1/kappa mod minp_t!
    inv_km1 = mod_reduce(1 / (kap_t.as_expr() - 1), minp_t.as_expr(), t_sym)
    inv_k = mod_reduce(1 / kap_t.as_expr(), minp_t.as_expr(), t_sym)
    # Check norm (product over m) of kappa, kappa - 1, and h * u_end^2!
    P(f"  E{k}: 1/(kappa - 1) = {inv_km1} ; 1/kappa = {inv_k}")

# Wait: what is the general formula for u_end(m)^2 on ANY ADE diagram?
# Let's check for A_k, D_k, and E_6, E_7, E_8:
# In run1997, what is the trace of kappa_m^{-1} = sum_m |r_m|^2 / kappa_m?
# Wait: look at the constant terms of the minimal polynomials of kappa in CRY-1759:
#   E9/E4: 5   = det(pocket)/... wait: det(A4) = 5!
#   E13:   7   = ? (det(D5) = 4, det(A7) = 8, det(pocket) = 196 = 14^2 = (2*7)^2)
#   E18:   13  = ? (det(E6) = 3, det(A11) = 12, det(pocket) = 676 = 26^2 = (2*13)^2)
#   E25:   73  = ? (det(E7) = 2, det(A17) = 18, det(pocket) = 3 * 73^2)
#   E38:   1711 = 29 * 59! (det(E8) = 1, det(A29) = 30, det(pocket) = 1711^2)
# Notice: det(E_k) + det(A_{h-1})? No: 5+5? No: det(C_{N-1})? No:
# Let's check product of roots of minpoly(kappa) = const term:
#   E4 (h=5): 5
#   E5 (h=8): 7 = h - 1? No, E6 (h=12): 13 = h + 1? E7 (h=18): 73? E8 (h=30): 1711 = 29 * 59 = (h-1)*(2h-1)!
# Wait: 5 = 5, 7 = 7, 13 = 13, 73 = 73, 1711 = 29*59! What about sum of roots (trace of kappa)?
#   E4: 5  (2 roots, mean 5/2 = 2.5)
#   E5: 6  (2 roots, mean 3)
#   E6: 8  (2 roots, mean 4)
#   E7: 15 (3 roots, mean 5)
#   E8: 34 (4 roots, mean 17/2 = 8.5)
P("\n  Sum of kappa_m over each Phi_h pocket (trace) and product (norm):")
for k, h, tr, nm in [(4, 5, 5, 5), (5, 8, 6, 7), (6, 12, 8, 13), (7, 18, 15, 73), (8, 30, 34, 1711)]:
    P(f"    E{k} (h={h:2d}): trace = {tr}, norm = {nm} = {sp.factorint(nm)}")

# Also check if there is ANY simple expression for kappa_m in terms of (k, h, m) by checking
# the polynomial in (h, k) or checking how the other Coxeter planes of E8 behave? No, E8 only has Phi_30!
# Wait: what about the OTHER mirror formula? Notice:
#   kappa_m = 1 + h * u_end(m)^2 / (2 * sin^2(pi*m/h))
# Let's check what 1 / u_end(m)^2 is! Wait: in a tree T(3, 2, r), is there a general closed form
# for u_end(m)^2 in terms of theta = pi*m/h?
# Recall: for ANY graph G and vertex v, if lambda = 2 cos(theta) is a simple eigenvalue of A_G,
#   u_v(m)^2 = det(lambda I - A_{G \ v}) / P_G'(lambda).
# Here G = E_k and v = node k (for k >= 5), so G \ {k} IS E_{k-1}!!
# WAIT A SECOND!
# G \ {k} IS E_{k-1}!!
# Let's check that! Removing node k from E_k leaves E_{k-1}!!
# That means:
#   u_end(m)^2 = P_{E_{k-1}}(lambda_m) / P_{E_k}'(lambda_m) !!
# LET'S VERIFY THIS IN PYTHON! That is an AMAZING exact structural identity!
P("\n  Checking u_k(m)^2 = P_{E_{k-1}}(lambda_m) / P_{E_k}'(lambda_m) for k = 4..8:")
for k in range(4, 9):
    Ak = adj_matrix(k)
    Ak_prev = adj_matrix(k - 1)
    pk = Ak.charpoly(x).as_expr()
    pk_prev = Ak_prev.charpoly(x).as_expr()
    dpk = sp.diff(pk, x)
    # Wait: for k = 4, node 4 is the HUB, so E_4 \ {4} = A_2 + A_1 = E_3!
    # So for ALL k = 4..8, removing node k from E_k leaves E_{k-1}!
    _, dpk2, minor_k = kappa_from_adj_exact(k, None, None)
    assert simplify(minor_k - pk_prev) == 0, f"k={k}: minor={minor_k}, pk_prev={pk_prev}"
    P(f"    k={k}: det(x*I - A_{k} \\ {{node {k}}}) == charpoly(A_{k-1}) = {factor(pk_prev)}  [EXACT]")

# AND WHAT ABOUT E_N = E_{k+h}?!
# Recall: removing node k+1 from E_N leaves E_k + A_{h-1}!
# Wait: what is charpoly(A_{E_k}) vs charpoly(A_{E_{k-1}}) in terms of Chebyshev polynomials U_n(x)?
# Standard tree recurrence for E_k:
#   P_{E_k}(x) = x P_{E_{k-1}}(x) - P_{E_{k-2}}(x)  for k >= 6! (And let's check k=5!)
# Let's check the exact recurrence for P_{E_k}(x) for k = 3..8!
P("\n  Tree recurrence P_{E_k}(x) = x P_{E_{k-1}}(x) - P_{E_{k-2}}(x):")
P_E = {k: adj_matrix(k).charpoly(x).as_expr() for k in range(1, 9)}
P_E[0] = sp.Integer(1)
for k in range(5, 9):
    diff_rec = expand(P_E[k] - (x * P_E[k - 1] - P_E[k - 2]))
    P(f"    k={k}: P_E{k} - (x P_E{k-1} - P_E{k-2}) = {diff_rec}")

# ==================================================================
# PART 6: Exact verification of kappa_m = 1 + h * u_hub(m)^2 / (2 * sin^2((k-3)*pi*m/h))
# ==================================================================
P("\n================ PART 6: HUB FORMULA kappa_m = 1 + h u_hub^2 / (2 sin^2((k-3) pi m / h)) ================")
for k, h, m_list in [(4, 5, [1, 2]), (5, 8, [1, 3]), (6, 12, [1, 5]), (7, 18, [1, 5, 7]), (8, 30, [1, 7, 11, 13])]:
    r = k - 3
    info = RES["uniformity"][f"E{k}"]
    minp_t = sp.sympify(info["minpoly_t"])
    h_uhub_sq = sp.sympify(info["h_u_hub_sq_mod_t"])
    kap_t = sp.sympify(info["kappa_mod_t"])
    # 2 * sin^2(r * theta) = 1 - cos(2*r*theta) = 1 - T_r(t/2) where T_r(cos(alpha)) = cos(r*alpha), alpha = 2*pi*m/h!
    # Wait: 2*r*theta = r * (2*pi*m/h) = r * alpha, and cos(alpha) = t/2!
    # So 2 * sin^2(r*pi*m/h) = 1 - T_r(t/2) in Q[t]!
    two_sin_r_sq = expand(1 - sp.chebyshevt(r, t_sym / 2))
    two_sin_r_sq_mod = sp.rem(Poly(two_sin_r_sq, t_sym, domain='QQ'), Poly(minp_t, t_sym, domain='QQ')).as_expr()
    kap_from_hub = mod_reduce(1 + h_uhub_sq / two_sin_r_sq_mod, minp_t, t_sym)
    assert simplify(kap_from_hub - kap_t) == 0, f"E{k}: {kap_from_hub} != {kap_t}"
    P(f"  E{k} (k={k}, r={r}, h={h:2d}):")
    P(f"    h * u_hub(m)^2          = {h_uhub_sq}")
    P(f"    2 * sin^2({r}*pi*m/{h})    = {two_sin_r_sq_mod}  (constant? {Poly(two_sin_r_sq_mod, t_sym).total_degree() == 0})")
    P(f"    1 + h*u_hub^2 / (2 sin^2({r}*pi*m/{h})) = {kap_from_hub}  [EXACT MATCH]")
    RES["uniformity"][f"E{k}"]["two_sin_r_sq_mod_t"] = str(two_sin_r_sq_mod)

# Save results.json and out.txt
open(os.path.join(HERE, 'out.txt'), 'w').write('\n'.join(LOG) + '\n')
json.dump(RES, open(os.path.join(HERE, 'results.json'), 'w'), indent=2)
P(f"\nSaved out.txt ({len(LOG)} lines) and results.json.")
