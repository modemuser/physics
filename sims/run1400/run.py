"""Run 1400: the two-slit count in whole counts, made of NOR gates only; and what share-reading nets cannot do.

Whole numbers only. Every start counted. No random numbers. See lab_notes.md (predictions saved before the run).
"""
import itertools
import json
from fractions import Fraction

import numpy as np
import sympy as sp

NOR_CALLS = 0


def nor(a, b):
    global NOR_CALLS
    NOR_CALLS += 1
    return 1 if (a == 0 and b == 0) else 0


def NOT(a):
    return nor(a, a)


def xnor(a, b):
    n1 = nor(a, b)
    return nor(nor(a, n1), nor(b, n1))


def sc(bundle):
    """signed count: noughts minus ones"""
    return sum(1 - 2 * b for b in bundle)


def flip(bundle):
    return [NOT(b) for b in bundle]


def grid(A, B):
    return [xnor(a, b) for a in A for b in B]


out = {}

# ---------------- A. the event of two by wiring -----------------
okA = True
casesA = 0
for n in (1, 2, 3, 4, 5):
    for A in itertools.product((0, 1), repeat=n):
        for B in itertools.product((0, 1), repeat=n):
            A, B = list(A), list(B)
            T, Bc = sc(A), sc(B)
            A1 = A + B
            B1 = A + flip(B)
            casesA += 1
            okA &= sc(A1) == T + Bc and sc(B1) == T - Bc
            okA &= sc(A1) ** 2 + sc(B1) ** 2 == 2 * (T * T + Bc * Bc)
            okA &= len(A1) == 2 * n and len(B1) == 2 * n
            A2 = A1 + B1
            B2 = A1 + flip(B1)
            okA &= sc(A2) == 2 * T and sc(B2) == 2 * Bc and len(A2) == 4 * n
out["A_event_by_wiring"] = {"cases": casesA, "sizes": [1, 2, 3, 4, 5], "all_hold": bool(okA)}

# ---------------- B. the pair grid -----------------
okB = True
casesB = 0
for n in (1, 2, 3, 4, 5, 6):
    for A in itertools.product((0, 1), repeat=n):
        A = list(A)
        G = grid(A, A)
        T = sc(A)
        ones = sum(A)
        zeros = n - ones
        differ = sum(G_i == 0 for G_i in G)
        # xnor = 1 on agreement and a one is the sign -1, so the grid's signed count is -T^2
        okB &= sc(G) == -T * T
        agree = len(G) - differ
        okB &= (agree - differ) == T * T
        okB &= differ == 2 * zeros * ones
        casesB += 1
out["B_pair_grid"] = {"cases": casesB, "sizes": [1, 2, 3, 4, 5, 6], "agree_minus_differ_is_T_squared_and_differ_is_2_zeros_ones": bool(okB)}

# ---------------- C. the two-slit net, NOR gates only -----------------


def excess(G):
    """agreements minus differences of a grid of XNOR answers"""
    return sum(1 if g == 1 else -1 for g in G)


def two_slit(S, W, shut1, shut2):
    n = len(S)
    V = W + flip(W)                    # nothing: a balanced bundle
    P1 = S + V                         # event of two on (S, V)
    P2 = S + flip(V)
    absorbed = []
    if shut1:
        absorbed.append(sc(P1))
        H = P1[: len(P1) // 2]
        P1 = H + flip(H)
    if shut2:
        absorbed.append(sc(P2))
        H = P2[: len(P2) // 2]
        P2 = H + flip(H)
    bright = P1 + P2                   # second event of two
    dark = P1 + flip(P2)
    return sc(bright), sc(dark), excess(grid(bright, bright)), excess(grid(dark, dark)), absorbed, len(bright), len(P1)


resC = {}
for n in (2, 4, 6):
    ok = True
    cases = 0
    NOR_CALLS = 0
    table = set()
    for S in itertools.product((0, 1), repeat=n):
        for W in itertools.product((0, 1), repeat=n // 2):
            S, W = list(S), list(W)
            T = sc(S)
            for (s1, s2) in ((0, 0), (1, 0), (0, 1), (1, 1)):
                b, d, gb, gd, ab, wires, pw = two_slit(S, W, s1, s2)
                cases += 1
                if (s1, s2) == (0, 0):
                    exp = (2 * T, 0, 4 * T * T, 0)
                elif (s1, s2) == (1, 0):
                    exp = (T, -T, T * T, T * T)
                elif (s1, s2) == (0, 1):
                    exp = (T, T, T * T, T * T)
                else:
                    exp = (0, 0, 0, 0)
                ok &= (b, d, gb, gd) == exp
                # the squares over the wires of a link, in units of the source's T^2/n
                tot = Fraction(b * b, wires) + Fraction(d * d, wires) + sum(Fraction(a * a, pw) for a in ab)
                ok &= tot == Fraction(T * T, n)
                table.add((s1, s2, T, b, d, gb, gd))
    resC[str(n)] = {"cases": cases, "all_as_predicted": bool(ok), "nor_gates_evaluated": NOR_CALLS,
                    "port_wires": 4 * n, "grid_xnors_per_port": (4 * n) ** 2}
    if n == 4:
        resC["rows_n4_T4"] = sorted([r for r in table if r[2] == 4])
out["C_two_slit"] = resC

# ---------------- D. nets that read only shares: all functions of two reads of each of two paths ---------
p = sp.symbols("p")
# inputs indexed by (x1,x2,y1,y2); weight on the diagonal q = p, on the axis q = 0, on the axis p = 0


def poly_coeffs(expr, deg=4):
    c = sp.Poly(sp.expand(expr), p).all_coeffs()[::-1]
    c = [int(v) for v in c] + [0] * (deg + 1 - len(c))
    return c


inputs = list(itertools.product((0, 1), repeat=4))
Mdiag = np.zeros((16, 5), dtype=np.int64)
Max1 = np.zeros((16, 5), dtype=np.int64)   # path 2 closed (share nought)
Max2 = np.zeros((16, 5), dtype=np.int64)   # path 1 closed
for k, (x1, x2, y1, y2) in enumerate(inputs):
    i, j = x1 + x2, y1 + y2
    Mdiag[k] = poly_coeffs(p ** (i + j) * (1 - p) ** (4 - i - j))
    if j == 0:
        Max1[k] = poly_coeffs(p ** i * (1 - p) ** (2 - i))
    if i == 0:
        Max2[k] = poly_coeffs(p ** j * (1 - p) ** (2 - j))
allf = ((np.arange(65536)[:, None] >> np.arange(16)[None, :]) & 1).astype(np.int64)   # 65536 x 16
Fd = allf @ Mdiag
F1 = allf @ Max1
F2 = allf @ Max2
f00 = allf[:, 0]
# (i) exact darkness at an inner share: f(1/2,1/2) = (#ones)/16
dark_inner = int(np.sum((allf.sum(1) == 0)))
vals_half = allf.sum(1)
n_zero_at_half = int(np.sum(vals_half == 0))
# (ii) first order of D(p) = f(p,p) - f(p,0) - f(0,p) + f(0,0)
Dp = Fd - F1 - F2
Dp[:, 0] += f00
first_order_zero = bool(np.all(Dp[:, 0] == 0) and np.all(Dp[:, 1] == 0))
# (iii) functions empty at nothing (f(0,0)=0), same single-path share for both paths, first-order strength k>0
sym = np.all(F1 == F2, axis=1) & (f00 == 0)
k1 = F1[:, 1]
strong = sym & (k1 > 0)
ratio_limit = set((Fd[strong, 1] / k1[strong]).tolist())
# (iv) among symmetric ones with f(0,0)=0, which have f(p,p) identically 0 with a single-path share not 0
ident_dark = sym & np.all(Fd == 0, axis=1) & np.any(F1 != 0, axis=1)
# XOR of one read each as a named example
xor_idx = sum(1 << k for k, (x1, x2, y1, y2) in enumerate(inputs) if x1 ^ y1)
out["D_share_nets"] = {
    "functions": 65536,
    "zero_share_at_p_half_on_diagonal": n_zero_at_half,
    "of_which_constant_nought": dark_inner,
    "first_order_of_f(p,p)-f(p,0)-f(0,p)+f(0,0)_is_zero_for_all": first_order_zero,
    "symmetric_empty_at_nothing": int(sym.sum()),
    "of_those_with_first_order_single_path_strength": int(strong.sum()),
    "limit_of_f(p,p)/f(p,0)_as_p_to_0_for_those": sorted(ratio_limit),
    "identically_dark_with_a_single_path_share": int(ident_dark.sum()),
    "xor_example_coeffs_low_to_high": {"f(p,p)": Fd[xor_idx].tolist(), "f(p,0)": F1[xor_idx].tolist()},
}

# ---------------- E. the plain NOR in signs; its linear part about the golden share ---------
sx, sy, dx, dy = sp.symbols("s_x s_y d_x d_y")
okE = all(
    (1 - 2 * (1 if (a == 0 and b == 0) else 0)) * 2 == (1 - (1 - 2 * a) - (1 - 2 * b) - (1 - 2 * a) * (1 - 2 * b))
    for a in (0, 1) for b in (0, 1)
)
mstar = sp.sqrt(5) - 2
step = sp.Rational(1, 2) * (1 - sx - sy - sx * sy)
fixed = sp.simplify(step.subs({sx: mstar, sy: mstar}) - mstar)
lin = sp.expand(step.subs({sx: mstar + dx, sy: mstar + dy}) - mstar)
coef = sp.simplify(sp.Poly(lin, dx, dy).coeff_monomial(dx))
phi = (1 + sp.sqrt(5)) / 2
# grid form checked on counts
okE2 = True
for nA in (1, 2, 3, 4):
    for nB in (1, 2, 3):
        for A in itertools.product((0, 1), repeat=nA):
            for B in itertools.product((0, 1), repeat=nB):
                G = [nor(a, b) for a in A for b in B]
                okE2 &= 2 * sc(G) == nA * nB - nB * sc(A) - nA * sc(B) - sc(A) * sc(B)
out["E_nor_in_signs"] = {
    "sign_of_nor_is_(1-sx-sy-sx*sy)/2_on_four_rows": bool(okE),
    "grid_form_2T'=nAnB-nB*TA-nA*TB-TA*TB (sizes 1..4 x 1..3, all patterns)": bool(okE2),
    "fixed_mean_sqrt5-2": str(fixed) == "0",
    "linear_coefficient_about_it": str(coef),
    "equals_minus_one_over_golden_ratio": bool(sp.simplify(coef + 1 / phi) == 0),
    "share_of_ones_at_fixed_mean": str(sp.simplify((1 - mstar) / 2)),
}

# ---------------- F. whole-number turns by copies and NOTs: padding ---------
rowsF = []
for a in range(0, 7):
    for b in range(0, 7):
        if (a, b) == (0, 0):
            continue
        g = a * a + b * b
        rowsF.append((a, b, g, a + b, g - (a + b)))
no_pad = [(a, b) for (a, b, g, w, padn) in rowsF if padn == 0]
okF = True
for (a, b) in ((1, 1), (2, 1), (3, 4)):
    for n in (1, 2, 3):
        for A in itertools.product((0, 1), repeat=n):
            for B in itertools.product((0, 1), repeat=n):
                A, B = list(A), list(B)
                g = a * a + b * b
                padw = (g - a - b) * n
                assert padw % 2 == 0
                pad = [0, 1] * (padw // 2)
                X = A * a + flip(B) * b + pad
                Y = B * a + A * b + pad
                okF &= sc(X) == a * sc(A) - b * sc(B) and sc(Y) == b * sc(A) + a * sc(B)
                okF &= len(X) == g * n and sc(X) ** 2 + sc(Y) ** 2 == g * (sc(A) ** 2 + sc(B) ** 2)
out["F_whole_turns"] = {"no_padding_pairs_a_b_up_to_6": no_pad, "examples_hold_(1,1),(2,1),(3,4)_n_1..3": bool(okF),
                        "rows_a_b_growth_wiresused_padding": rowsF[:12]}

# ---------------- G. in time: a stream met with a copy slowed n-fold ---------
okG = True
casesG = 0
for n in range(1, 7):
    for x in itertools.product((0, 1), repeat=n):
        T = sc(x)
        tot = 0
        for t in range(n * n):
            tot += 1 if xnor(x[t % n], x[(t // n) % n]) == 1 else -1
        okG &= tot == T * T
        casesG += 1
out["G_in_time"] = {"cases": casesG, "periods": list(range(1, 7)), "excess_over_n_squared_ticks_is_T_squared": bool(okG)}

json.dump(out, open(__file__.replace("run.py", "results.json"), "w"), indent=1, default=str)
print(json.dumps(out, indent=1, default=str))
