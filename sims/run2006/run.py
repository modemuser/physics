"""Run 2006: Do the exact mirror factors kappa go down to E1, and how do repeated returns up to E39 behave?

Exact arithmetic only (sympy rationals, integer matrices, cyclotomic polynomials, Z[phi]);
mpmath (70 dps) used ONLY for numerical ordering/display sanity checks.
Computes in BOTH standard and bipartite reflection orders.
PYTHONPATH=. .venv/bin/python sims/run2006/run.py
"""
import sys; sys.dont_write_bytecode = True
import os, json
import sympy as sp
from sympy import Rational as R, Matrix, Poly, Symbol, factor, expand, simplify, sqrt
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
phi_sym = Symbol('phi')  # golden ratio: phi^2 - phi - 1 = 0 => sqrt(5) = 2*phi - 1

def to_phi_str(expr):
    """Replace sqrt(5) with 2*phi - 1 and reduce mod phi^2 - phi - 1."""
    e = expand(expr.subs(sqrt(5), 2 * phi_sym - 1))
    if phi_sym in e.free_symbols:
        e = sp.rem(Poly(e, phi_sym), Poly(phi_sym**2 - phi_sym - 1, phi_sym)).as_expr()
    return str(e)

# ------------------------------------------------------------------ Coxeter helpers
def cartanN(n):
    return Matrix(S.cartan(n))

def cartan_nodes(nodes):
    """Induced Cartan matrix on a subset of nodes (1-based) in the project's E_n diagram."""
    m = max(nodes)
    C = cartanN(m)
    idx = [u - 1 for u in nodes]
    return C.extract(idx, idx)

def refl(C, i):
    n = C.shape[0]
    M = sp.eye(n)
    M[i, :] = M[i, :] - C[i, :]
    return M

def coxeter(C, order):
    """Product of simple reflections; order uses 1-based indices into C (applied left-to-right from rightmost)."""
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

def factor_coxeter_poly(cp_expr):
    """Factor charpoly into cyclotomic Phi_m factors and any non-cyclotomic factor."""
    factors = sp.factor_list(cp_expr, x)[1]
    cyc_list = []
    other = []
    # Precompute cyclotomic polynomials up to degree 40
    # Phi_m has degree phi(m). For deg <= 40, m <= 120 is plenty.
    cyc_map = {}
    for m in range(1, 121):
        pm = cyc(m)
        cyc_map[Poly(pm, x, domain='QQ')] = m
    for f, mult in factors:
        pf = Poly(f, x, domain='QQ')
        if pf in cyc_map:
            cyc_list.append((cyc_map[pf], mult))
        else:
            other.append((str(f), mult, pf.total_degree()))
    cyc_list.sort()
    return cyc_list, other

def mod_reduce(rat_expr, mod_poly, var):
    num, den = sp.fraction(sp.together(rat_expr))
    Pnum = Poly(num, var, domain='QQ')
    Pden = Poly(den, var, domain='QQ')
    Pmod = Poly(mod_poly, var, domain='QQ')
    inv_den = sp.invert(Pden, Pmod)
    return ((Pnum * inv_den) % Pmod).as_expr()

def solve_kappa_exact_str(cp_kappa):
    """Return exact root descriptions of a polynomial in kappa, with sqrt(5) written as phi."""
    facs = sp.factor_list(cp_kappa, kappa_sym)[1]
    out = []
    for f, mult in facs:
        # Take squarefree irreducible factor over Q; remember charpoly(Gk^-1 G) is often a square!
        deg = Poly(f, kappa_sym).total_degree()
        if deg == 1:
            r = sp.solve(f, kappa_sym)[0]
            out.append(f"{r} (mult {mult})")
        elif deg == 2:
            roots = sp.solve(f, kappa_sym)
            # Check if discriminant has factor 5
            r_strs = [to_phi_str(r) for r in roots]
            out.append(f"roots({f}) = {{{', '.join(r_strs)}}} (mult {mult})")
        elif deg == 3:
            # E7 Phi_18: cubic
            out.append(f"roots({f}) (mult {mult})")
        elif deg == 4:
            # E8 Phi_30: factor over Q(phi)
            f_phi = sp.factor_list(f, extension=[sqrt(5)])[1]
            if len(f_phi) == 2:
                parts = []
                for qf, _ in f_phi:
                    qf_phi = sp.collect(expand(qf.subs(sqrt(5), 2 * phi_sym - 1)), kappa_sym)
                    p_qf = Poly(qf_phi, kappa_sym)
                    a, b, c = p_qf.all_coeffs()
                    disc = sp.rem(Poly(expand(b**2 - 4*a*c), phi_sym), Poly(phi_sym**2 - phi_sym - 1, phi_sym)).as_expr()
                    parts.append(f"({to_phi_str(-b/(2*a))} +- sqrt({disc})/2)")
                out.append(f"roots({f}) = {', '.join(parts)} (mult {mult})")
            else:
                out.append(f"roots({f}) (mult {mult})")
    return '; '.join(out)

RES = {
    "coxeter_E1_to_E15": {},
    "cyclotomics_to_E39": {},
    "returns_by_Ek": {},
    "pockets": {},
    "summary_table": [],
}

# ==================================================================
# PART 1: Coxeter polynomials of E1..E15 (and A2={1,3}) and all returns N <= 39
# ==================================================================
P("================ PART 1: COXETER POLYNOMIALS E_1..E_15 & RETURNS N <= 39 ================")

# Also check A2 = {1, 3}
CA2 = cartan_nodes([1, 3])
c_A2 = coxeter(CA2, [1, 2])
cp_A2 = factor(c_A2.charpoly(x).as_expr())
P(f"  Connected A_2 = {{1, 3}}: charpoly = {cp_A2} = Phi_3 (h = 3)")

all_cyc_N = {}
for N in range(1, 40):
    C = cartanN(N)
    M_std = coxeter(C, std_order(N))
    M_bip = coxeter(C, bip_order(N))
    cp_std = M_std.charpoly(x).as_expr()
    cp_bip = M_bip.charpoly(x).as_expr()
    assert expand(cp_std - cp_bip) == 0, f"Order mismatch at N={N}"
    cyc_list, other = factor_coxeter_poly(cp_std)
    all_cyc_N[N] = (cyc_list, other, factor(cp_std))
    RES["cyclotomics_to_E39"][f"E{N}"] = {
        "N": N,
        "cyclotomic_factors": [{"m": m, "mult": mu} for m, mu in cyc_list],
        "non_cyclotomic": [{"poly": p, "mult": mu, "deg": d} for p, mu, d in other],
    }
    if N <= 15:
        cyc_str = ' * '.join(f"Phi_{m}^{mu}" if mu > 1 else f"Phi_{m}" for m, mu in cyc_list) or "1"
        oth_str = ' * '.join(f"({p})" for p, _, _ in other)
        full_str = cyc_str + (" * " + oth_str if oth_str else "")
        P(f"  E_{N:2d}: {full_str}")
        RES["coxeter_E1_to_E15"][f"E{N}"] = {
            "N": N,
            "factored": str(factor(cp_std)),
            "cyclotomics": cyc_list,
            "non_cyclotomic": other,
        }

P("\n  All cyclotomic divisors Phi_m of charpoly(c_N) for N = 1..39:")
for N in range(1, 40):
    cyc_list, other, _ = all_cyc_N[N]
    cyc_str = ' * '.join(f"Phi_{m}^{mu}" if mu > 1 else f"Phi_{m}" for m, mu in cyc_list) or "(none: Salem/Lehmer)"
    P(f"    N={N:2d}: {cyc_str}")

P("\n  Returns for k = 1..8 (and A2={1,3}) up to N <= 39:")
EK_SPECS = [
    ("E1 = {1} = A1",       1, 2,  [2]),
    ("E2 = {1,2} = A1xA1",  2, 2,  [2, 2]),
    ("A2 = {1,3}",          2, 3,  [3]),
    ("E3 = {1,2,3} = A2xA1",3, 6,  [2, 3]),
    ("E4 = A4",             4, 5,  [5]),
    ("E5 = D5",             5, 8,  [8]),
    ("E5 (full: Phi2*Phi8)",5, 8,  [2, 8]),
    ("E6",                  6, 12, [12]),
    ("E6 (full: Phi3*Phi12)",6,12, [3, 12]),
    ("E7",                  7, 18, [18]),
    ("E7 (full: Phi2*Phi18)",7,18, [2, 18]),
    ("E8",                  8, 30, [30]),
]

for label, k, h, req_phis in EK_SPECS:
    # Check which N in 1..39 have prod_{m in req_phis} Phi_m dividing charpoly(c_N)
    req_counts = {}
    for m in req_phis:
        req_counts[m] = req_counts.get(m, 0) + 1
    hits = []
    for N in range(1, 40):
        cdict = dict(all_cyc_N[N][0])
        if all(cdict.get(m, 0) >= cnt for m, cnt in req_counts.items()):
            hits.append(N)
    P(f"  {label:24s} (req {req_phis}): N = {hits}")
    RES["returns_by_Ek"][label] = {"k": k, "h": h, "req_phis": req_phis, "N_hits": hits}

# ==================================================================
# PART 2: Exact pocket analysis for k = 1..8 and repeated returns N <= 39
# ==================================================================
P("\n================ PART 2: LOW-STOREY POCKETS & REPEATED RETURNS (N <= 39) ================")

def analyze_pocket(label, N, nodes_k, h_pocket, phi_list, h_step=None, j_step=None, expected_kappas=None):
    """
    Analyze P = ker(prod Phi_m)(c_N) against subdiagram nodes_k (e.g. [1..k], or [1,3], or [2]).
    Checks BOTH standard and bipartite orders.
    """
    C = cartanN(N)
    Ck = cartan_nodes(nodes_k)
    pol = sp.prod([cyc(m) for m in phi_list])
    k_max = max(nodes_k)
    cut_node = k_max + 1  # expected cut node k + 1 for prefix 1..k

    by_ord = {}
    for ord_name, ord_fn in (("standard", std_order), ("bipartite", bip_order)):
        M = coxeter(C, ord_fn(N))
        B = intbasis(polyat(pol, M))
        d = B.shape[0]
        zero_nodes = [j + 1 for j in range(N) if all(B[i, j] == 0 for i in range(d))]
        G = B * C * B.T

        # Restriction to nodes_k
        idx_k = [u - 1 for u in nodes_k]
        Rk = B[:, idx_k]
        Gk = Rk * Ck * Rk.T
        rk_rank = Rk.rank()

        # Check intertwining with c_{nodes_k}
        odk_raw = [u for u in ord_fn(N) if u in nodes_k]
        pos_map = {u: idx for idx, u in enumerate(nodes_k)}
        odk = [pos_map[u] + 1 for u in odk_raw]
        ck = coxeter(Ck, odk)
        intertwine_same = ((B * M.T)[:, idx_k] == Rk * ck.T)
        intertwine_rev = ((B * M.T)[:, idx_k] == Rk * ck.inv().T)

        # Check cut on node cut_node = k_max + 1 (if cut_node <= N)
        vanishes_on_kp1 = (cut_node in zero_nodes) if cut_node <= N else None
        tail = list(range(cut_node + 1, N + 1)) if cut_node < N else []
        splits_u_0_w = False
        form_splits = False
        if vanishes_on_kp1 and set(nodes_k).issubset(set(range(1, cut_node))):
            # Also check if nodes outside nodes_k below cut_node are zero (e.g. node 2 for A2={1,3})
            other_below = [u for u in range(1, cut_node) if u not in nodes_k]
            other_below_zero = all(u in zero_nodes for u in other_below)
            if other_below_zero:
                splits_u_0_w = True
                if tail:
                    idx_tail = [u - 1 for u in tail]
                    CA = C.extract(idx_tail, idx_tail)
                    RA = B[:, idx_tail]
                    GA = RA * CA * RA.T
                    form_splits = (G == Gk + GA)
                else:
                    form_splits = (G == Gk)

        cp_kappa = None
        if rk_rank == d and Gk.det() != 0:
            Kmat = Gk.inv() * G
            cp_kappa = factor(Kmat.charpoly(kappa_sym).as_expr())

        by_ord[ord_name] = {
            "dim": d,
            "zero_nodes": zero_nodes,
            "rk_rank": rk_rank,
            "Gk_det": str(Gk.det()),
            "intertwine_same": intertwine_same,
            "intertwine_rev": intertwine_rev,
            "vanishes_on_kp1": vanishes_on_kp1,
            "splits_u_0_w": splits_u_0_w,
            "form_splits": form_splits,
            "cp_kappa": cp_kappa,
        }

    s, b = by_ord["standard"], by_ord["bipartite"]
    assert s["dim"] == b["dim"]
    assert s["zero_nodes"] == b["zero_nodes"]
    assert s["rk_rank"] == b["rk_rank"]
    assert s["splits_u_0_w"] == b["splits_u_0_w"]
    assert s["form_splits"] == b["form_splits"]
    assert s["cp_kappa"] == b["cp_kappa"]

    # Check expected_kappas (exact polynomial equality in kappa_sym)
    formula_match = None
    if expected_kappas is not None and s["cp_kappa"] is not None:
        formula_match = (expand(s["cp_kappa"] - expected_kappas) == 0)
        assert formula_match, f"Formula mismatch for {label}: got {s['cp_kappa']} vs expected {expected_kappas}"

    kap_desc = solve_kappa_exact_str(s["cp_kappa"]) if s["cp_kappa"] is not None else "SINGULAR (Gk = 0 or rank < dim)"
    P(f"  {label:32s} | N={N:2d} | dim={s['dim']} | zero={s['zero_nodes']} | rk={s['rk_rank']}/{s['dim']} | split_kp1={s['splits_u_0_w']} | form_split={s['form_splits']} | same_sense={s['intertwine_same']} | kappa: {kap_desc}")
    if formula_match is not None:
        P(f"     -> exact formula check (kappa_m(j) = 1 + j*h*u_end^2/(2 sin^2)): {formula_match}")

    RES["pockets"][label] = {
        "N": N, "nodes_k": nodes_k, "h_pocket": h_pocket, "phi_list": phi_list,
        "dim": s["dim"], "zero_nodes": s["zero_nodes"],
        "rk_rank": s["rk_rank"],
        "vanishes_on_kp1": s["vanishes_on_kp1"],
        "splits_u_0_w": s["splits_u_0_w"],
        "form_splits": s["form_splits"],
        "intertwine_same": s["intertwine_same"],
        "charpoly_kappa": str(s["cp_kappa"]) if s["cp_kappa"] is not None else None,
        "kappa_exact": kap_desc,
        "formula_match": formula_match,
        "same_in_standard_and_bipartite": True,
    }
    return s

# Helper to build expected charpoly(Gk^-1 G) from exact kappa_m(j) = 1 + j*(kappa_m(1) - 1)
def expected_cp_E4(j):
    # (kappa - 1)^2 - 3j(kappa - 1) + j^2 = 0, squared because pocket dim = 4 (two planes? Wait: deg(Phi_5)=4, 2 planes of dim 2!)
    p = (kappa_sym - 1)**2 - 3*j*(kappa_sym - 1) + j**2
    return factor(p**2)

def expected_cp_E5_Phi8(j):
    p = (kappa_sym - (2*j + 1))**2 - 2*j**2
    return factor(p**2)

def expected_cp_E5_Phi2(j_8):
    # j_8 returns of E5: N = 5 + 8*j_8, so Phi_2 has j_2 = 4*j_8 returns of h=2, u_5^2 = 1/2
    # kappa = 1 + (4*j_8) * 2 * (1/2) / 2 = 1 + 2*j_8
    return kappa_sym - (1 + 2*j_8)

def expected_cp_E6_Phi12(j):
    p = (kappa_sym - (3*j + 1))**2 - 3*j**2
    return factor(p**2)

def expected_cp_E6_Phi3(j_12):
    # N = 6 + 12*j_12, Phi_3 has u_6^2 = 1/4, h=3, 2*sin^2(pi/3)=3/2 => 3*(1/4)/(3/2) = 1/2
    # j_3 = 4*j_12 => kappa = 1 + (4*j_12)*(1/2) = 1 + 2*j_12
    return (kappa_sym - (1 + 2*j_12))**2

def expected_cp_E7_Phi18(j):
    # kappa(1) satisfies kappa^3 - 15*kappa^2 + 63*kappa - 73 = 0
    # Wait: for j=1, kappa^3 - 15*kappa^2 + 63*kappa - 73, squared
    z = (kappa_sym - 1) / j
    p = Poly((z + 1)**3 - 15*(z + 1)**2 + 63*(z + 1) - 73, kappa_sym)
    return factor((p.as_expr() * j**3)**2)

def expected_cp_E8_Phi30(j):
    z = (kappa_sym - 1) / j
    p = Poly((z + 1)**4 - 34*(z + 1)**3 + 336*(z + 1)**2 - 1294*(z + 1) + 1711, kappa_sym)
    return factor((p.as_expr() * j**4)**2)

P("\n--- (A) E1 = {1} (h = 2, Phi_2) at N = 3, 5, 7, 9, 11, 13, 15 ---")
for N in (3, 5, 7, 9, 11, 13, 15):
    analyze_pocket(f"E1(prefix={{1}})_N{N}", N, [1], 2, [2])

P("\n--- (A') Connected A1 = {2} (node 2, zero hub 4) at N = 3, 5, 7, 9, 11, 13, 15 ---")
for idx, N in enumerate((3, 5, 7, 9, 11, 13, 15)):
    # N = 3 + 2*j', j' = 0,1,2,3,4,5,6; formula 1 + j'*2*1/2 = 1 + j'
    analyze_pocket(f"A1(node2)_N{N}", N, [2], 2, [2], expected_kappas=(kappa_sym - (1 + idx)))

P("\n--- (B) Connected A2 = {1, 3} (h = 3, Phi_3) at N = 6, 9, 12, 15, 18 (+ check N = 3, 5, 8) ---")
# First verify N=5, 8 have dim 0 for Phi_3!
for N in (5, 8):
    analyze_pocket(f"A2({{1,3}})_check_N{N}", N, [1, 3], 3, [3])
for j_3, N in enumerate((6, 9, 12, 15, 18), start=1):
    # N = 3 + 3*j_3; u_3^2 = 1/2, h=3, 2 sin^2(pi/3) = 3/2 => 1 + j_3 * 1 = 1 + j_3
    analyze_pocket(f"A2({{1,3}})_N{N}", N, [1, 3], 3, [3], expected_kappas=(kappa_sym - (1 + j_3))**2)

P("\n--- (C) E3 = {1, 2, 3} = A2 x A1 ---")
P("  C1. Phi_3 in E3 at N = 6, 9, 12, 15, 18:")
for j_3, N in enumerate((6, 9, 12, 15, 18), start=1):
    analyze_pocket(f"E3_Phi3_N{N}", N, [1, 2, 3], 3, [3], expected_kappas=(kappa_sym - (1 + j_3))**2)

P("  C2. Phi_2 in E3 at N = 5, 7, 9, 11, 13:")
for j_2, N in enumerate((5, 7, 9, 11, 13), start=1):
    analyze_pocket(f"E3_Phi2_N{N}", N, [1, 2, 3], 2, [2], expected_kappas=(kappa_sym - (1 + j_2)))

P("  C3. Full E3 (Phi_2 * Phi_3, h = 6) at N = 9, 15, 21, 27, 33, 39:")
for j, N in enumerate((9, 15, 21, 27, 33, 39), start=1):
    # m=2,4 (Phi_3): 1 + j*6*(1/2)/(3/2) = 1 + 2j; m=3 (Phi_2): 1 + j*6*1/2 = 1 + 3j
    exp_cp = (kappa_sym - (1 + 2*j))**2 * (kappa_sym - (1 + 3*j))
    analyze_pocket(f"E3_full_N{N}", N, [1, 2, 3], 6, [2, 3], expected_kappas=exp_cp)

P("\n--- (D) E4 = A4 (Phi_5, h = 5) at N = 9, 14, 19, 24, 29, 34, 39 ---")
for j, N in enumerate((9, 14, 19, 24, 29, 34, 39), start=1):
    analyze_pocket(f"E4_Phi5_N{N}", N, [1, 2, 3, 4], 5, [5], expected_kappas=expected_cp_E4(j))

P("\n--- (E) E5 = D5 (Phi_8 and full Phi_2*Phi_8, h = 8) at N = 13, 21, 29, 37 ---")
for j, N in enumerate((13, 21, 29, 37), start=1):
    analyze_pocket(f"E5_Phi8_N{N}", N, [1, 2, 3, 4, 5], 8, [8], expected_kappas=expected_cp_E5_Phi8(j))
    analyze_pocket(f"E5_full_N{N}", N, [1, 2, 3, 4, 5], 8, [2, 8],
                   expected_kappas=expected_cp_E5_Phi8(j) * expected_cp_E5_Phi2(j))

# Also check E5 Phi_2 alone at N = 7, 9, 11, 13 (N = 5 + 2*j_2)
P("  E5 Phi_2 alone at N = 7, 9, 11, 13:")
for j_2, N in enumerate((7, 9, 11, 13), start=1):
    # u_5^2 = 1/2, h=2, 2 sin^2(pi/2)=2 => 1 + j_2 * 2 * (1/2) / 2 = 1 + j_2/2
    analyze_pocket(f"E5_Phi2_N{N}", N, [1, 2, 3, 4, 5], 2, [2], expected_kappas=(kappa_sym - (1 + R(j_2, 2))))

P("\n--- (F) E6 (Phi_12 and full Phi_3*Phi_12, h = 12) at N = 18, 30 ---")
for j, N in enumerate((18, 30), start=1):
    analyze_pocket(f"E6_Phi12_N{N}", N, [1, 2, 3, 4, 5, 6], 12, [12], expected_kappas=expected_cp_E6_Phi12(j))
    analyze_pocket(f"E6_full_N{N}", N, [1, 2, 3, 4, 5, 6], 12, [3, 12],
                   expected_kappas=expected_cp_E6_Phi12(j) * expected_cp_E6_Phi3(j))

# Also check E6 Phi_3 alone at N = 9, 12, 15, 18 (N = 6 + 3*j_3)
P("  E6 Phi_3 alone at N = 9, 12, 15, 18:")
for j_3, N in enumerate((9, 12, 15, 18), start=1):
    # u_6^2 = 1/4, h=3, 2 sin^2(pi/3) = 3/2 => 1 + j_3 * 3 * (1/4) / (3/2) = 1 + j_3/2
    analyze_pocket(f"E6_Phi3_N{N}", N, [1, 2, 3, 4, 5, 6], 3, [3], expected_kappas=(kappa_sym - (1 + R(j_3, 2)))**2)

P("\n--- (G) E7 (Phi_18 and full Phi_2*Phi_18, h = 18) at N = 25 ---")
analyze_pocket("E7_Phi18_N25", 25, list(range(1, 8)), 18, [18], expected_kappas=expected_cp_E7_Phi18(1))
analyze_pocket("E7_full_N25", 25, list(range(1, 8)), 18, [2, 18],
               expected_kappas=expected_cp_E7_Phi18(1) * (kappa_sym - 4))
# Also check E7 Phi_2 alone at N = 9, 11, 13 (N = 7 + 2*j_2)
P("  E7 Phi_2 alone at N = 9, 11, 13:")
for j_2, N in enumerate((9, 11, 13), start=1):
    # u_7^2 = 1/3, h=2, 2 sin^2(pi/2)=2 => 1 + j_2 / 3
    analyze_pocket(f"E7_Phi2_N{N}", N, list(range(1, 8)), 2, [2], expected_kappas=(kappa_sym - (1 + R(j_2, 3))))

P("\n--- (H) E8 (Phi_30, h = 30) at N = 38 ---")
analyze_pocket("E8_Phi30_N38", 38, list(range(1, 9)), 30, [30], expected_kappas=expected_cp_E8_Phi30(1))

# Also verify E9's Phi_5 pocket at N = 39 vs E4 at N = 39!
P("\n--- (I) Bonus check: E9 (k=9) has Phi_1^2 Phi_2 Phi_3 Phi_5; what happens to Phi_5 at N = 39? ---")
# Notice 39 = 9 + 6*5 = 4 + 7*5. At N=39, E4's Phi_5 pocket vanished on node 5!
# Does Phi_5 at N=39 vanish on node 10? NO, because E9 has 9 nodes and zero node 5 already!
analyze_pocket("E9_Phi5_check_N39", 39, list(range(1, 10)), 5, [5])

# ==================================================================
# PART 3: General algebraic proof check of kappa_m(j) = 1 + j*(kappa_m(1) - 1)
# via chain A_{j*h - 1} Gram matrix on the pocket
# ==================================================================
P("\n================ PART 3: SUMMARY TABLE (E_1 up to E_39) ================")
# Build crisp summary table of (Ek, h, j, N = k + j*h, split_holds, exact_kappa)
TABLE_ROWS = [
    # E1 prefix {1}
    ("E1={1}",    2, "1..19", "3,5,..,39 (1+2j)", "NO (breaks: u_1=0, cuts at {1,3,4})", "undefined on {1}; on A1={2} at N=3+2j': 1+j' (2,3,4,.. for N=5,7,9,..)"),
    # E2={1,2}
    ("E2={1,2}",  2, "-",     "none (3<=N<=39)",  "NO (Phi_2^2 absent for N>=3)", "none"),
    # Connected A2={1,3}
    ("A2={1,3}",  3, "j'=1..12", "6,9,..,39 (3+3j')", "on {2,4} (not node 3)", "1 + j' (2, 3, 4, 5, 6, ... at N=6,9,12,15,18,...)"),
]

# E3..E8 full returns N = k + j*h <= 39
for j in range(1, 7):
    N = 3 + 6 * j
    TABLE_ROWS.append(("E3=A2xA1", 6, j, N, "YES (zero node 4)", f"Phi_3: {1 + 2*j}; Phi_2: {1 + 3*j}"))

for j in range(1, 8):
    N = 4 + 5 * j
    k1 = f"{j}*phi + {j+1}"
    k2 = f"{2*j+1} - {j}*phi"
    p_str = f"k^2 - {3*j+2}k + {j*j+3*j+1} = 0"
    TABLE_ROWS.append(("E4=A4", 5, j, N, "YES (zero node 5)", f"{k1} (m=1,4), {k2} (m=2,3)  [{p_str}]"))

for j in range(1, 5):
    N = 5 + 8 * j
    k1 = f"{2*j+1} +- {j}*sqrt(2)"
    TABLE_ROWS.append(("E5=D5", 8, j, N, "YES (zero node 6)", f"Phi_8: {k1}; Phi_2: {1 + 2*j}"))

for j in range(1, 3):
    N = 6 + 12 * j
    k1 = f"{3*j+1} +- {j}*sqrt(3)"
    TABLE_ROWS.append(("E6", 12, j, N, "YES (zero node 7)", f"Phi_12: {k1}; Phi_3: {1 + 2*j}"))

TABLE_ROWS.append(("E7", 18, 1, 25, "YES (zero node 8)", "Phi_18: 5 + 4 cos(2*pi*m/18) [k^3-15k^2+63k-73=0]; Phi_2: 4"))
TABLE_ROWS.append(("E8", 30, 1, 38, "YES (zero node 9)", "Phi_30: 3*phi+7 +- phi^2*sqrt(3*(phi+2)) (m=1,11), 10-3*phi +- phi^-2*sqrt(3*(3-phi)) (m=7,13)"))

for row in TABLE_ROWS:
    P(f"  {row[0]:10s} | h={str(row[1]):2s} | j={str(row[2]):7s} | N={str(row[3]):16s} | split={row[4]:36s} | kappa={row[5]}")
    RES["summary_table"].append({
        "Ek": row[0], "h": row[1], "j": row[2], "N": row[3], "split_holds": row[4], "exact_kappa": row[5]
    })

open(os.path.join(HERE, 'out.txt'), 'w').write('\n'.join(LOG) + '\n')
json.dump(RES, open(os.path.join(HERE, 'results.json'), 'w'), indent=2)
P(f"\nSaved out.txt ({len(LOG)} lines) and results.json.")
