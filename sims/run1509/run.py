"""Run 1509: Observer-centered tenth mirror, co-moving step, and discrete scattering in E10.

Clean crystal only (tower/e8.py, tower/stack.py, tower/charges.py, tower/standard_model.py).
Exact integers and Fractions throughout (floats only for clearly labelled approximations).
"""
import json
import math
import sys
import time
from collections import Counter, defaultdict
from fractions import Fraction as F

sys.path.insert(0, "<local-path>")

from tower import e8, stack, charges, standard_model

t0 = time.time()

R = e8.ROOTS
RS = set(R)
P8 = e8.pair
C8 = e8.CARTAN
C10 = stack.C10


def fr(x):
    x = F(x)
    return int(x) if x.denominator == 1 else f"{x.numerator}/{x.denominator}"


def frv(v):
    return [fr(c) for c in v]


# ------------------------------------------------------------------
# E10 coordinates and exact matrix utilities
# ------------------------------------------------------------------
def h8(x):
    """Half-square pair8(x, x) / 2."""
    return F(sum(x[i] * C8[i][j] * x[j] for i in range(8) for j in range(8)), 2)


def h8_int(x):
    s = sum(x[i] * C8[i][j] * x[j] for i in range(8) for j in range(8))
    assert s % 2 == 0
    return s // 2


def to_e10(x, L, f):
    v8 = F(f) + F(L)
    v9 = F(L)
    vs = [F(x[i]) + v8 * F(stack.DELTA[i]) for i in range(8)] + [v8, v9]
    if all(c.denominator == 1 for c in vs):
        return tuple(int(c) for c in vs)
    return tuple(vs)


def from_e10(v10):
    x = tuple(F(v10[i]) - F(v10[8]) * F(stack.DELTA[i]) for i in range(8))
    L = F(v10[9])
    f = F(v10[8]) - F(v10[9])
    if all(c.denominator == 1 for c in x) and L.denominator == 1 and f.denominator == 1:
        return (tuple(int(c) for c in x), int(L), int(f))
    return (x, L, f)


def pair10(v, w):
    """Exact C10 pairing on 10-vectors."""
    return sum(v[i] * C10[i][j] * w[j] for i in range(10) for j in range(10))


def web_pair10(a, b):
    """Pair10 directly in (x, L, f) coordinates."""
    xa, La, fa = a
    xb, Lb, fb = b
    return P8(xa, xb) - La * fb - fa * Lb


def web_M2(x, L, f):
    return 2 * L * f - P8(x, x)


def rel_speed_sq(b1, b2):
    """Exact squared speed of b2 in b1's rest frame (motion-read-off.md)."""
    s1 = -web_M2(*b1)
    s2 = -web_M2(*b2)
    p = web_pair10(b1, b2)
    assert p != 0
    return F(1) - F(s1 * s2, p * p)


def mat_mul(A, B):
    n = len(A)
    return [[sum(A[i][k] * B[k][j] for k in range(n)) for j in range(n)] for i in range(n)]


def mat_vec(M, v):
    return tuple(sum(M[i][j] * v[j] for j in range(len(v))) for i in range(len(M)))


def mat_pow(M, p):
    n = len(M)
    res = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    base = [list(row) for row in M]
    while p > 0:
        if p & 1:
            res = mat_mul(res, base)
        base = mat_mul(base, base)
        p >>= 1
    return res


def mat_of_e10(fn):
    cols = []
    for j in range(10):
        ej = tuple(1 if i == j else 0 for i in range(10))
        cols.append(fn(ej))
    return [[cols[j][i] for j in range(10)] for i in range(10)]


def preserves_c10(M):
    # M^T C10 M == C10
    n = 10
    MT_C = [[sum(M[k][i] * C10[k][j] for k in range(n)) for j in range(n)] for i in range(n)]
    prod = mat_mul(MT_C, M)
    return prod == C10


def mirror10_node_mat(idx):
    return mat_of_e10(lambda v: stack.mirror(C10, idx, v))


def mirror10_root_mat(r10):
    assert pair10(r10, r10) == 2
    return mat_of_e10(lambda v: tuple(v[i] - pair10(v, r10) * r10[i] for i in range(10)))


def shift_mat(u):
    def f(v10):
        x, L, f_ = from_e10(v10)
        x_new = tuple(x[i] + L * u[i] for i in range(8))
        f_new = f_ + P8(x, u) + L * h8_int(u)
        return to_e10(x_new, L, f_new)
    return mat_of_e10(f)


def place_of(x0):
    return (tuple(x0), 1, h8_int(x0) - 1)


# ------------------------------------------------------------------
# Exact charpoly (Faddeev-LeVerrier) + polynomial factoring + Sturm
# ------------------------------------------------------------------
def charpoly_int(M):
    """Return coefficients [1, c1, ..., cn] of det(t*I - M) for integer matrix M."""
    n = len(M)
    coeffs = [1]
    B = [list(row) for row in M]
    for k in range(1, n + 1):
        tr = sum(B[i][i] for i in range(n))
        assert tr % k == 0
        ck = -tr // k
        coeffs.append(ck)
        if k < n:
            Bp = [[B[i][j] + (ck if i == j else 0) for j in range(n)] for i in range(n)]
            B = mat_mul(M, Bp)
        else:
            for i in range(n):
                for j in range(n):
                    assert B[i][j] + (ck if i == j else 0) == 0
    return coeffs


def poly_eval(p, t):
    res = F(0)
    for c in p:
        res = res * t + c
    return res


def poly_div_linear(p, r):
    """Divide p(t) by (t - r); returns (quotient, remainder)."""
    q = []
    acc = 0
    for c in p:
        acc = acc * r + c
        q.append(acc)
    rem = q.pop()
    return q, rem


def poly_div_exact(p, d):
    """Divide integer polynomial p by monic integer polynomial d; returns (q, rem)."""
    p = list(p)
    deg_p = len(p) - 1
    deg_d = len(d) - 1
    if deg_p < deg_d:
        return [0], p
    q = [0] * (deg_p - deg_d + 1)
    for i in range(deg_p - deg_d + 1):
        lead = p[i]
        assert d[0] == 1
        q[i] = lead
        if lead != 0:
            for j in range(len(d)):
                p[i + j] -= lead * d[j]
    rem = p[deg_p - deg_d + 1:]
    while rem and rem[0] == 0:
        rem.pop(0)
    return q, rem


def poly_deriv(p):
    n = len(p) - 1
    return [p[i] * (n - i) for i in range(n)]


def poly_rem_frac(a, b):
    a = [F(x) for x in a]
    b = [F(x) for x in b]
    while b and b[0] == 0:
        b.pop(0)
    while len(a) >= len(b) and a:
        if a[0] != 0:
            fac = a[0] / b[0]
            for j in range(len(b)):
                a[j] -= fac * b[j]
        a.pop(0)
    while a and a[0] == 0:
        a.pop(0)
    return a


def sturm_chain(p):
    chain = [[F(x) for x in p], [F(x) for x in poly_deriv(p)]]
    while len(chain[-1]) > 1:
        r = poly_rem_frac(chain[-2], chain[-1])
        if not r:
            break
        chain.append([-x for x in r])
    return chain


def sign_changes(vals):
    nz = [v for v in vals if v != 0]
    if len(nz) <= 1:
        return 0
    return sum(1 for i in range(len(nz) - 1) if (nz[i] > 0) != (nz[i + 1] > 0))


def sturm_count(chain, a, b):
    va = [poly_eval(f, F(a)) for f in chain]
    vb = [poly_eval(f, F(b)) for f in chain]
    return sign_changes(va) - sign_changes(vb)


def squarefree_part_and_roots(p):
    """Extract (t-1)^a (t+1)^b and find real roots of remaining factor."""
    rem_p = list(p)
    mult_1 = 0
    while True:
        q, rem = poly_div_linear(rem_p, 1)
        if rem == 0:
            mult_1 += 1
            rem_p = q
        else:
            break
    mult_m1 = 0
    while True:
        q, rem = poly_div_linear(rem_p, -1)
        if rem == 0:
            mult_m1 += 1
            rem_p = q
        else:
            break
    # Check small cyclotomic factors Phi_3..Phi_30
    cyclos = {
        "Phi_3": [1, 1, 1],
        "Phi_4": [1, 0, 1],
        "Phi_5": [1, 1, 1, 1, 1],
        "Phi_6": [1, -1, 1],
        "Phi_8": [1, 0, 0, 0, 1],
        "Phi_10": [1, -1, 1, -1, 1],
        "Phi_12": [1, 0, -1, 0, 1],
    }
    cyc_found = []
    for cname, cpoly in cyclos.items():
        while len(rem_p) >= len(cpoly):
            q, r = poly_div_exact(rem_p, cpoly)
            if not r:
                cyc_found.append(cname)
                rem_p = q
            else:
                break

    real_roots = []
    if len(rem_p) > 1:
        # Cauchy bound for roots
        bound = 1 + max(abs(c) for c in rem_p[1:])
        chain = sturm_chain(rem_p)
        # Check if squarefree: last term in Sturm chain has degree 0
        # Isolate intervals recursively
        n_real = sturm_count(chain, -bound, bound)

        def isolate(lo, hi, cnt):
            if cnt == 0:
                return []
            if cnt == 1:
                return [(lo, hi)]
            mid = (lo + hi) / 2
            while poly_eval(rem_p, mid) == 0:
                mid = (mid + hi) / 2
            c_left = sturm_count(chain, lo, mid)
            c_right = cnt - c_left
            return isolate(lo, mid, c_left) + isolate(mid, hi, c_right)

        intervals = isolate(F(-bound), F(bound), n_real)
        for lo, hi in intervals:
            for _ in range(70):
                mid = (lo + hi) / 2
                v_lo = poly_eval(rem_p, lo)
                v_mid = poly_eval(rem_p, mid)
                if v_mid == 0:
                    lo = hi = mid
                    break
                if (v_lo > 0) != (v_mid > 0):
                    hi = mid
                else:
                    lo = mid
            real_roots.append(float((lo + hi) / 2))

    return {
        "poly": p,
        "mult_plus1": mult_1,
        "mult_minus1": mult_m1,
        "cyclotomic_factors": cyc_found,
        "core_poly": rem_p,
        "core_deg": len(rem_p) - 1,
        "core_real_roots_approx": sorted(real_roots),
        "max_real_root_approx": max(real_roots) if real_roots else 1.0,
    }


def poly_str(p):
    deg = len(p) - 1
    terms = []
    for i, c in enumerate(p):
        if c == 0:
            continue
        k = deg - i
        sign = "+" if c > 0 else "-"
        ac = abs(c)
        if k == 0:
            t = f"{ac}"
        elif k == 1:
            t = "t" if ac == 1 else f"{ac}*t"
        else:
            t = f"t^{k}" if ac == 1 else f"{ac}*t^{k}"
        if not terms:
            terms.append(t if c > 0 else f"-{t}")
        else:
            terms.append(f" {sign} {t}")
    return "".join(terms) if terms else "0"


# ------------------------------------------------------------------
# Setup SM data and named test vectors
# ------------------------------------------------------------------
sm = standard_model.build()
sm_by_idx = {r["i"]: r for r in sm["rows"]}

r_e = e8.ROOTS[70]
r_u = e8.ROOTS[60]
r_nu_c1 = next(e8.ROOTS[r["i"]] for r in sm["rows"] if r["cp"] == [1, 0, 0] and r["mem"] == "nu")
r_nuc_c1 = next(e8.ROOTS[r["i"]] for r in sm["rows"] if r["cp"] == [1, 0, 0] and r["mem"] == "nu^c")
r_gluon = next(e8.ROOTS[r["i"]] for r in sm["rows"] if r["g"] == "carriers" and r["c"] != [0, 0])
r_Wplus = next(e8.ROOTS[r["i"]] for r in sm["rows"] if r["g"] == "carriers" and r["Q"] == "1")
r_cc = next(e8.ROOTS[r["i"]] for r in sm["rows"] if r["g"] == "nocharge")
x_h2_matter = (0, 1, 0, 0, 1, 0, 0, 0)  # unique matter-sign coset vector of h = 2
assert h8_int(x_h2_matter) == 2
T_bip = (1, 0, 0, 3, 0, 2, 0, 1)
assert P8(T_bip, T_bip) == 30

assert sm_by_idx[e8.INDEX[r_e]]["mem"] == "e" and sm_by_idx[e8.INDEX[r_e]]["Q"] == "-1"
assert sm_by_idx[e8.INDEX[r_u]]["mem"] == "u" and sm_by_idx[e8.INDEX[r_u]]["Q"] == "2/3"


def sm_desc(x):
    """Describe any E8 vector x by charges and (if root) member/class."""
    c1, c2 = charges.colour(x)
    t3 = charges.weak(x)
    y = charges.hyper_A(x)
    q = charges.electric(x)
    info = {
        "h": h8_int(x),
        "c": [c1, c2],
        "T3": fr(t3),
        "Y": fr(y),
        "Q": fr(q),
    }
    if x in e8.INDEX:
        r = sm_by_idx[e8.INDEX[x]]
        info["root_idx"] = r["i"]
        info["group"] = r["g"]
        info["mem"] = r["mem"]
        info["copy"] = r["cp"]
        info["copy_kind"] = r["ck"]
    return info


# ==================================================================
# PART 1: Observer-centered tenth mirror s_{p(x_0)}, T10(x_0), D10(x_0)
# ==================================================================
print("=== PART 1: Observer-centered mirror and step ===")

F_IDX = [8, 6, 4, 1, 2]  # 0-based nodes {9, 7, 5, 2, 3}
G9_IDX = [7, 5, 3, 0]    # 0-based nodes {8, 6, 4, 1}

M_F = [[1 if i == j else 0 for j in range(10)] for i in range(10)]
for idx in F_IDX:
    M_F = mat_mul(mirror10_node_mat(idx), M_F)

M_G9 = [[1 if i == j else 0 for j in range(10)] for i in range(10)]
for idx in G9_IDX:
    M_G9 = mat_mul(mirror10_node_mat(idx), M_G9)

M_s10 = mirror10_node_mat(9)
M_T9 = mat_mul(M_G9, M_F)
M_T9_30 = mat_pow(M_T9, 30)
assert M_T9_30 == shift_mat(T_bip)

M_T10_raw = mat_mul(M_s10, M_T9)
M_D10_raw = mat_mul(M_s10, M_T9_30)

observers = [
    ("zero", (0,) * 8),
    ("a_e", r_e),
    ("a_u", r_u),
    ("x_h2_matter", x_h2_matter),
    ("T_bip", T_bip),
]

part1_results = {}
sample_body = (r_u, 1, 2)  # (x, L, f)
sample_v10 = to_e10(*sample_body)

for label, x0 in observers:
    px0 = place_of(x0)
    px0_10 = to_e10(*px0)
    M_Tx0 = shift_mat(x0)
    M_Tmx0 = shift_mat(tuple(-c for c in x0))
    assert mat_mul(M_Tx0, M_Tmx0) == [[1 if i == j else 0 for j in range(10)] for i in range(10)]

    # Check s_{p(x0)} == T_{x0} * s_10 * T_{-x0}
    M_sp = mirror10_root_mat(px0_10)
    M_sp_conj = mat_mul(M_Tx0, mat_mul(M_s10, M_Tmx0))
    assert M_sp == M_sp_conj, f"Conjugation mismatch for {label}"

    # Check co-moving action of s_{p(x0)} on sample_body
    x_rel_before = tuple(sample_body[0][i] - sample_body[1] * x0[i] for i in range(8))
    f_rel_before = sample_body[2] - P8(sample_body[0], x0) + sample_body[1] * h8_int(x0)
    after_sp = from_e10(mat_vec(M_sp, sample_v10))
    x_rel_after = tuple(after_sp[0][i] - after_sp[1] * x0[i] for i in range(8))
    f_rel_after = after_sp[2] - P8(after_sp[0], x0) + after_sp[1] * h8_int(x0)
    assert x_rel_after == x_rel_before
    assert after_sp[1] == f_rel_before and f_rel_after == sample_body[1]

    # Check whether G_10(x0) = s_{p(x0)} * G_9 is an involution
    M_G10_left = mat_mul(M_sp, M_G9)
    G10_is_involution = (mat_mul(M_G10_left, M_G10_left) == [[1 if i == j else 0 for j in range(10)] for i in range(10)])

    M_T10_left = mat_mul(M_sp, M_T9)
    M_T10_right = mat_mul(M_G9, mat_mul(M_sp, M_F))
    M_T10_conj = mat_mul(M_Tx0, mat_mul(M_T10_raw, M_Tmx0))
    M_D10_x0 = mat_mul(M_sp, M_T9_30)
    M_D10_conj = mat_mul(M_Tx0, mat_mul(M_D10_raw, M_Tmx0))
    assert M_D10_x0 == M_D10_conj

    assert preserves_c10(M_T10_left) and preserves_c10(M_T10_right) and preserves_c10(M_D10_x0)

    sp_T10_left = squarefree_part_and_roots(charpoly_int(M_T10_left))
    sp_T10_right = squarefree_part_and_roots(charpoly_int(M_T10_right))
    sp_T10_conj = squarefree_part_and_roots(charpoly_int(M_T10_conj))
    sp_D10 = squarefree_part_and_roots(charpoly_int(M_D10_x0))

    # Format summary
    sp_T10_left["poly_str"] = poly_str(sp_T10_left["poly"])
    sp_T10_left["core_poly_str"] = poly_str(sp_T10_left["core_poly"])
    sp_T10_right["poly_str"] = poly_str(sp_T10_right["poly"])
    sp_T10_right["core_poly_str"] = poly_str(sp_T10_right["core_poly"])
    sp_D10["poly_str"] = poly_str(sp_D10["poly"])
    sp_D10["core_poly_str"] = poly_str(sp_D10["core_poly"])

    part1_results[label] = {
        "x0": list(x0),
        "h_x0": h8_int(x0),
        "p_x0": [list(px0[0]), px0[1], px0[2]],
        "G10_left_is_involution": G10_is_involution,
        "D10_x0_equals_T_D10_Tinv": True,
        "T10_left": sp_T10_left,
        "T10_right": sp_T10_right,
        "T10_conj_matches_raw": (sp_T10_conj["poly"] == squarefree_part_and_roots(charpoly_int(M_T10_raw))["poly"]),
        "D10_x0": sp_D10,
    }
    print(f"obs={label:12s} | G10^2=I? {str(G10_is_involution):5s} | "
          f"T10_left max_root={sp_T10_left['max_real_root_approx']:.9f} core={sp_T10_left['core_poly_str']} | "
          f"T10_right max_root={sp_T10_right['max_real_root_approx']:.9f} | "
          f"D10 max_root={sp_D10['max_real_root_approx']:.9f}")

# 240-root census of T10_left(r) = s_{p(r)} * T9
raw_T10_cp = tuple(charpoly_int(M_T10_raw))
root_poly_counts = Counter()
root_poly_info = {}
lehmer_roots = []
for r in R:
    M_sp_r = mirror10_root_mat(to_e10(*place_of(r)))
    M_T10_r = mat_mul(M_sp_r, M_T9)
    cp_r = tuple(charpoly_int(M_T10_r))
    if cp_r == raw_T10_cp:
        lehmer_roots.append((r, P8(r, T_bip), sm_desc(r)))
    root_poly_counts[cp_r] += 1
    if cp_r not in root_poly_info:
        sp_r = squarefree_part_and_roots(list(cp_r))
        root_poly_info[cp_r] = {
            "poly_str": poly_str(list(cp_r)),
            "mult_plus1": sp_r["mult_plus1"],
            "mult_minus1": sp_r["mult_minus1"],
            "cyclotomic_factors": sp_r["cyclotomic_factors"],
            "core_deg": sp_r["core_deg"],
            "core_poly_str": poly_str(sp_r["core_poly"]),
            "max_real_root_approx": sp_r["max_real_root_approx"],
            "example_root": list(r),
            "example_pair8_with_Tbip": P8(r, T_bip),
        }

part1_root_census = []
for cp_r, cnt in sorted(root_poly_counts.items(), key=lambda kv: (root_poly_info[kv[0]]["max_real_root_approx"], -kv[1])):
    info = dict(root_poly_info[cp_r])
    info["count_of_240"] = cnt
    part1_root_census.append(info)
print(f"240-root T10_left(r) census: {len(part1_root_census)} distinct charpolys; Lehmer count={len(lehmer_roots)}")
print("Lehmer roots pair8 with T_bip:", Counter(x[1] for x in lehmer_roots))
print("Lehmer roots groups:", Counter(x[2]["group"] for x in lehmer_roots))
for info in part1_root_census[:5] + part1_root_census[-3:]:
    print(f"  cnt={info['count_of_240']:3d} | max_root={info['max_real_root_approx']:.9f} | (t-1)^{info['mult_plus1']} (t+1)^{info['mult_minus1']} cyc={info['cyclotomic_factors']} | {info['poly_str']}")




# ==================================================================
# PART 2: Exact discrete Compton-like scattering B + gamma -> B' + gamma'
# ==================================================================
print("\n=== PART 2: Discrete Compton-like scattering ===")

# 2A. B = (0, 1, 1) + gamma = (a, 0, m)
a0 = r_u
compton_shells = []
for pval in [2, 1, 0, -1, -2]:
    roots_in_shell = [ap for ap in R if P8(a0, ap) == pval]
    h_diff = 2 - pval
    # B' = (a - a', 1, h_diff + 1)
    # In B = (0, 1, 1) rest frame:
    # P0(B') = (1 + h_diff + 1) / sqrt(2) = (2 + h_diff) / sqrt(2)
    # gamma_B' = (2 + h_diff) / 2
    gamma_recoil = F(2 + h_diff, 2)
    v2_recoil = F(h_diff * (4 + h_diff), (2 + h_diff) ** 2)
    assert F(1) - 1 / (gamma_recoil * gamma_recoil) == v2_recoil
    # Check via rel_speed_sq
    b_rest = ((0,) * 8, 1, 1)
    b_prime = (tuple(a0[i] - roots_in_shell[0][i] for i in range(8)), 1, h_diff + 1)
    assert web_M2(*b_prime) == 2
    assert rel_speed_sq(b_rest, b_prime) == v2_recoil

    # Angles at m = 1, 2, 3, 4, 5, 10
    m_table = {}
    for m_in in [1, 2, 3, 4, 5, 10]:
        m_out = m_in - h_diff
        # p_gamma . p_gamma' = pair8(a, a') + m_in * m_out / 2
        dot_9 = F(pval) + F(m_in * m_out, 2)
        n2_in = F(2) + F(m_in * m_in, 2)
        n2_out = F(2) + F(m_out * m_out, 2)
        cos_theta9_sq_signed = (dot_9 * abs(dot_9)) / (n2_in * n2_out)
        cos_theta9 = float(dot_9) / math.sqrt(float(n2_in * n2_out))
        m_table[str(m_in)] = {
            "m_out": m_out,
            "forward_time_in_B": (m_out >= 1),
            "nonneg_in_B": (m_out >= 0),
            "cos_theta9_approx": round(cos_theta9, 8),
            "one_minus_cos_theta9_approx": round(1.0 - cos_theta9, 8),
            "Delta_E_over_EE_approx": round(math.sqrt(2.0) * h_diff / (m_in * m_out), 8) if m_out != 0 else None,
        }
    compton_shells.append({
        "pair8_a_ap": pval,
        "count": len(roots_in_shell),
        "Delta_f_equals_h_diff": h_diff,
        "cos_theta8": fr(F(pval, 2)),
        "two_one_minus_cos8": fr(2 * (1 - F(pval, 2))),
        "recoil_gamma": fr(gamma_recoil),
        "recoil_v2": fr(v2_recoil),
        "m_dependence": m_table,
    })

forward_counts_by_m = {}
for m_in in range(1, 7):
    cnt_pos = sum(s["count"] for s in compton_shells if m_in - s["Delta_f_equals_h_diff"] >= 1)
    cnt_nonneg = sum(s["count"] for s in compton_shells if m_in - s["Delta_f_equals_h_diff"] >= 0)
    forward_counts_by_m[str(m_in)] = {"m_out_ge_1": cnt_pos, "m_out_ge_0": cnt_nonneg}
print("2A Compton B=(0,1,1) forward counts (m=1..6):", forward_counts_by_m)

# 2B. Charged body B = (r_e, 1, 2) + gamma = (a, 0, m) -> B' + gamma'
B_elec = (r_e, 1, 2)
assert web_M2(*B_elec) == 2

incoming_gammas = [
    ("r_nu_c1", r_nu_c1),
    ("r_nuc_c1", r_nuc_c1),
    ("r_gluon", r_gluon),
    ("r_Wplus", r_Wplus),
    ("r_u", r_u),
    ("r_e", r_e),
    ("neg_r_e", tuple(-c for c in r_e)),
]

compton_charged_summary = {}
for gname, a_in in incoming_gammas:
    h_counts = Counter()
    root_transitions = []
    zero_count = 0
    for ap in R:
        xp = tuple(r_e[i] + a_in[i] - ap[i] for i in range(8))
        hp = h8_int(xp)
        h_counts[hp] += 1
        if hp == 0:
            zero_count += 1
        elif hp == 1:
            bp_info = sm_desc(xp)
            gp_info = sm_desc(ap)
            root_transitions.append({
                "Bp_group": bp_info["group"],
                "Bp_mem": bp_info["mem"],
                "Bp_copy": bp_info["copy"],
                "Bp_Q": bp_info["Q"],
                "gp_group": gp_info["group"],
                "gp_mem": gp_info["mem"],
                "gp_Q": gp_info["Q"],
            })
    bp_group_counts = Counter((t["Bp_group"], t["Bp_mem"], t["Bp_Q"]) for t in root_transitions)
    compton_charged_summary[gname] = {
        "pair8_re_ain": P8(r_e, a_in),
        "h_sum": h8_int(tuple(r_e[i] + a_in[i] for i in range(8))),
        "incoming_gamma_desc": sm_desc(a_in),
        "outgoing_h_Bp_counts": dict(sorted(h_counts.items())),
        "elastic_root_place_channels_h1": h_counts[1],
        "neutral_rest_channels_h0": zero_count,
        "Bp_h1_species_counts": {f"{k[0]}|{k[1]}|Q={k[2]}": v for k, v in sorted(bp_group_counts.items(), key=lambda kv: str(kv[0]))},
    }
    print(f"2B B=(r_e,1,2) + {gname:8s} (pair={P8(r_e, a_in):2d}): h(x') counts={dict(sorted(h_counts.items()))}")

# 2C. Level-2 Compton: B = (0, 2, 1) (first kind) and B = (x_{h=2}, 2, 2) (second kind)
# Classify M^2 = 4, L = 2 body kinds by x mod 2:
#   x == 0 (mod 2) -> first kind (240 decompositions, 240 orth roots)
#   x != 0 (mod 2) -> second kind (336 decompositions, 144 orth roots)
def is_in_2E8(x):
    return all(c % 2 == 0 for c in x)

def mod2_key(x):
    return tuple(c % 2 for c in x)

# Verify for B = (0, 2, 1) + (a, 0, m)
compton_L2_first = Counter()
for ap in R:
    xp = tuple(r_u[i] - ap[i] for i in range(8))
    hp = h8_int(xp)
    if hp % 2 == 0:
        kind = "first_kind" if is_in_2E8(xp) else "second_kind"
        compton_L2_first[(hp, kind)] += 1
    else:
        compton_L2_first[(hp, "forbidden_odd_h")] += 1
print("2C Level-2 first kind (0,2,1) + (r_u,0,m):", dict(sorted(compton_L2_first.items())))

# Verify for B = (x_h2, 2, 2) (second kind)
# Build a second-kind x_h2 from copy-1 u + d as well as x_h2_matter
r_d_c1 = next(e8.ROOTS[r["i"]] for r in sm["rows"] if r["cp"] == [1, 0, 0] and r["mem"] == "d" and r["c"] == [1, 0])
r_u_c1 = next(e8.ROOTS[r["i"]] for r in sm["rows"] if r["cp"] == [1, 0, 0] and r["mem"] == "u" and r["c"] == [-1, 1])
assert P8(r_u_c1, r_d_c1) == 0
x_h2_ud = tuple(r_u_c1[i] + r_d_c1[i] for i in range(8))
assert h8_int(x_h2_ud) == 2

compton_L2_second = {}
for bname, x_b in [("special_matter_coset", x_h2_matter), ("u_plus_d", x_h2_ud)]:
    cases = {}
    test_gammas = [("matter_r_e", r_e), ("matter_r_u", r_u), ("nonmatter_gluon", r_gluon), ("nonmatter_cc", r_cc)]
    # Also find one orthogonal pair r1 + r2 = x_b
    orth_pairs = [(r1, tuple(x_b[i] - r1[i] for i in range(8))) for r1 in R if tuple(x_b[i] - r1[i] for i in range(8)) in RS and P8(r1, tuple(x_b[i] - r1[i] for i in range(8))) == 0]
    assert len(orth_pairs) == 14
    test_gammas.append(("neg_constituent_r1", tuple(-c for c in orth_pairs[0][0])))
    for gname, a_in in test_gammas:
        allowed = 0
        to_first_zero = 0
        to_first_nonzero = 0
        to_second_same_coset = 0
        to_second_diff_coset = 0
        h_allowed = Counter()
        for ap in R:
            xp = tuple(x_b[i] + a_in[i] - ap[i] for i in range(8))
            hp = h8_int(xp)
            if hp % 2 != 0:
                continue
            allowed += 1
            h_allowed[hp] += 1
            if is_in_2E8(xp):
                if hp == 0:
                    to_first_zero += 1
                else:
                    to_first_nonzero += 1
            else:
                if mod2_key(xp) == mod2_key(x_b):
                    to_second_same_coset += 1
                else:
                    to_second_diff_coset += 1
        cases[gname] = {
            "pair8_xb_ain": P8(x_b, a_in),
            "allowed_total": allowed,
            "h_allowed": dict(sorted(h_allowed.items())),
            "to_first_kind_x0": to_first_zero,
            "to_first_kind_x2r": to_first_nonzero,
            "to_second_kind_same_coset": to_second_same_coset,
            "to_second_kind_diff_coset": to_second_diff_coset,
        }
    compton_L2_second[bname] = cases
    print(f"2C Level-2 second kind ({bname}):", {k: v["allowed_total"] for k, v in cases.items()})


# ==================================================================
# PART 3: Exact two-body scattering B1 + B2 -> B1' + B2' (and inelastic)
# ==================================================================
print("\n=== PART 3: Discrete two-body scattering ===")

# Precompute C8 * r for fast pair8(v, r)
R_DUAL = [tuple(sum(C8[i][j] * r[j] for j in range(8)) for i in range(8)) for r in R]
R_AND_DUAL = list(zip(R, R_DUAL))

# Generate ALL E8 vectors in shells h = 0..4, verifying exact counts 240 * sigma_3(h)
shells = {0: {(0,) * 8}, 1: set(R)}
for h_target in (2, 3, 4):
    s = set()
    for v in shells[h_target - 1]:
        v0, v1, v2, v3, v4, v5, v6, v7 = v
        for r, rd in R_AND_DUAL:
            if v0*rd[0] + v1*rd[1] + v2*rd[2] + v3*rd[3] + v4*rd[4] + v5*rd[5] + v6*rd[6] + v7*rd[7] == 0:
                s.add((v0+r[0], v1+r[1], v2+r[2], v3+r[3], v4+r[4], v5+r[5], v6+r[6], v7+r[7]))
    if h_target == 4:
        for r in R:
            s.add(tuple(2 * r[i] for i in range(8)))
    expected_cnt = stack.roots_at(1, h_target - 1)
    assert len(s) == expected_cnt, (h_target, len(s), expected_cnt)
    shells[h_target] = s
print("Generated E8 shells h=0..4 exact counts:", {k: len(v) for k, v in shells.items()})

# Choose representatives for h = 0, 1, 2, 3, and BOTH orbits of h = 4
x_h0 = (0,) * 8
x_h1 = r_u
x_h2 = x_h2_matter
x_h3 = tuple(r_u[i] + r_e[i] for i in range(8))
if h8_int(x_h3) != 3:
    # find root pairing to +1 with r_u
    r_p1 = next(r for r in R if P8(r_u, r) == 1)
    x_h3 = tuple(r_u[i] + r_p1[i] for i in range(8))
assert h8_int(x_h3) == 3

x_h4_2r = tuple(2 * r_u[i] for i in range(8))
x_h4_other = next(v for v in shells[4] if not is_in_2E8(v))
assert h8_int(x_h4_2r) == 4 and h8_int(x_h4_other) == 4

# 3A. Elastic M1^2 = M2^2 = 2 (L1 = L2 = 1)
b1_rest = ((0,) * 8, 1, 1)
two_body_2_2 = {}
for name, x2 in [("h0_zero", x_h0), ("h1_root", x_h1), ("h2_sq4", x_h2), ("h3_sq6", x_h3), ("h4_2r", x_h4_2r), ("h4_non2E8", x_h4_other)]:
    h2 = h8_int(x2)
    b2_in = (x2, 1, h2 + 1)
    v2 = rel_speed_sq(b1_rest, b2_in) if h2 > 0 else F(0)
    ordered = []
    unordered = set()
    by_split = Counter()
    for h1p in range(h2 + 1):
        h2p = h2 - h1p
        for x1p in shells[h1p]:
            x2p = tuple(x2[i] - x1p[i] for i in range(8))
            if x2p in shells[h2p]:
                assert P8(x1p, x2p) == 0
                ordered.append((x1p, x2p))
                pair_u = tuple(sorted((x1p, x2p)))
                unordered.add(pair_u)
                by_split[(min(h1p, h2p), max(h1p, h2p))] += 1
    two_body_2_2[name] = {
        "h2": h2,
        "v2": fr(v2),
        "M_tot_sq": 2 * h2 + 8,
        "ordered_channels": len(ordered),
        "unordered_channels": len(unordered),
        "nontrivial_unordered": len(unordered) - 1,
        "ordered_by_h_pair": {f"({k[0]},{k[1]})": v for k, v in sorted(by_split.items())},
    }
    print(f"3A (M1^2=2,M2^2=2) {name:10s}: v^2={str(fr(v2)):5s} | ordered={len(ordered):4d} | unordered={len(unordered):4d} (nontrivial={len(unordered)-1:4d}) | splits={dict(sorted(by_split.items()))}")

# Also inspect SM charges of the 7 nontrivial channels at h=2 for x_h2_matter vs x_h2_ud
sm_h2_channels = {}
for cname, x2 in [("special_matter_coset", x_h2_matter), ("u_plus_d", x_h2_ud)]:
    chans = []
    seen_u = set()
    for x1p in shells[1]:
        x2p = tuple(x2[i] - x1p[i] for i in range(8))
        if x2p in shells[1]:
            key = tuple(sorted((x1p, x2p)))
            if key in seen_u:
                continue
            seen_u.add(key)
            d1, d2 = sm_desc(x1p), sm_desc(x2p)
            chans.append({
                "x1p": f"{d1['group']}:{d1['mem']}:Q={d1['Q']}",
                "x2p": f"{d2['group']}:{d2['mem']}:Q={d2['Q']}",
            })
    sm_h2_channels[cname] = chans

# 3B. Elastic M1^2 = 2, M2^2 = 4 (L1 = 1, L2 = 2)
# First: B2 = (0, 2, 1) (first kind, M^2 = 4) hit by B1 = (x1, 1, h1 + 1)
two_body_2_4_first = {}
b2_fk = ((0,) * 8, 2, 1)
for name, x1 in [("h0_zero", x_h0), ("h1_root", x_h1), ("h2_sq4", x_h2), ("h3_sq6", x_h3), ("h4_2r", x_h4_2r), ("h4_non2E8", x_h4_other)]:
    h1 = h8_int(x1)
    b1_in = (x1, 1, h1 + 1)
    v2 = rel_speed_sq(b2_fk, b1_in)
    # Conservation: 2*h(x1') + h(x1 - x1') = 2*h1, h(x1 - x1') even
    channels = []
    kind_counts = Counter()
    for h1p in range(h1 + 1):
        h2p = 2 * h1 - 2 * h1p
        if h2p not in shells:
            continue
        for x1p in shells[h1p]:
            x2p = tuple(x1[i] - x1p[i] for i in range(8))
            if x2p in shells[h2p]:
                b2p_kind = "first_kind" if is_in_2E8(x2p) else "second_kind"
                kind_counts[(h1p, h2p, b2p_kind)] += 1
                channels.append((h1p, h2p, b2p_kind))
    two_body_2_4_first[name] = {
        "h1": h1,
        "v2": fr(v2),
        "total_elastic_channels": len(channels),
        "by_h_and_B2p_kind": {f"h1p={k[0]},h2p={k[1]},{k[2]}": v for k, v in sorted(kind_counts.items())},
    }
    print(f"3B (2, 4 first-kind) {name:10s}: v^2={str(fr(v2)):5s} | channels={len(channels):4d} | detail={dict(sorted(kind_counts.items()))}")

# Second: B2 = (x_h2_matter, 2, 2) (second kind, M^2 = 4) hit by B1 = (x1, 1, h1 + 1)
two_body_2_4_second = {}
b2_sk = (x_h2_matter, 2, 2)
r_sk_m2 = next(r for r in R if P8(r, x_h2_matter) == -2)
r_sk_m1 = next(r for r in R if P8(r, x_h2_matter) == -1)
r_sk_0 = next(r for r in R if P8(r, x_h2_matter) == 0)
r_sk_p1 = r_u
r_sk_p2 = next(r for r in R if P8(r, x_h2_matter) == 2)
assert P8(r_sk_p1, x_h2_matter) == 1
for name, x1 in [("h0_zero", x_h0), ("h1_pair_m2", r_sk_m2), ("h1_pair_m1", r_sk_m1), ("h1_pair_0", r_sk_0), ("h1_pair_p1", r_sk_p1), ("h1_pair_p2", r_sk_p2), ("h2_sq4_same", x_h2_matter), ("h2_sq4_ud", x_h2_ud)]:
    h1 = h8_int(x1)
    b1_in = (x1, 1, h1 + 1)
    v2 = rel_speed_sq(b2_sk, b1_in)
    f_tot = h1 + 3
    x_tot = tuple(x1[i] + x_h2_matter[i] for i in range(8))
    # 2*h(x1') + h(x_tot - x1') = 2*h1 + 2
    max_h1p = h1 + 1
    channels = 0
    kind_counts = Counter()
    for h1p in range(max_h1p + 1):
        h2p = 2 * h1 + 2 - 2 * h1p
        if h2p not in shells:
            continue
        for x1p in shells[h1p]:
            x2p = tuple(x_tot[i] - x1p[i] for i in range(8))
            if x2p in shells[h2p]:
                b2p_kind = "first_kind" if is_in_2E8(x2p) else "second_kind"
                kind_counts[(h1p, h2p, b2p_kind)] += 1
                channels += 1
    two_body_2_4_second[name] = {
        "h1": h1,
        "v2": fr(v2),
        "total_elastic_channels": channels,
        "by_h_and_B2p_kind": {f"h1p={k[0]},h2p={k[1]},{k[2]}": v for k, v in sorted(kind_counts.items())},
    }
    print(f"3B (2, 4 second-kind) {name:11s}: v^2={str(fr(v2)):5s} | channels={channels:4d} | detail={dict(sorted(kind_counts.items()))}")

# 3C. Inelastic thresholds for B1=(0,1,1), B2=(x2,1,h2+1)
# (i) B1 + B2 -> B1' + B2' (L1'=L2'=1, M1'^2>=2, M2'^2>=2)
#     M1'^2 + M2'^2 = 2*(h2 + 2 - h1p - h2p) >= 4 => h1p + h2p <= h2
inelastic_1_1 = {}
for name, x2 in [("h0_zero", x_h0), ("h1_root", x_h1), ("h2_sq4", x_h2), ("h3_sq6", x_h3), ("h4_2r", x_h4_2r), ("h4_non2E8", x_h4_other)]:
    h2 = h8_int(x2)
    sum_m2_counts = Counter()
    for h1p in range(h2 + 1):
        for x1p in shells[h1p]:
            x2p = tuple(x2[i] - x1p[i] for i in range(8))
            h2p = h8_int(x2p)
            if h1p + h2p <= h2:
                m_sum = 2 * (h2 + 2 - h1p - h2p)
                sum_m2_counts[m_sum] += 1
    inelastic_1_1[name] = {
        "h2": h2,
        "M1p_sq_plus_M2p_sq_counts": dict(sorted(sum_m2_counts.items())),
        "max_M_sum": max(sum_m2_counts),
    }
    print(f"3C (1,1 -> 1,1 inelastic) {name:10s}: M1'^2+M2'^2 counts={dict(sorted(sum_m2_counts.items()))}")

# (ii) B1 + B2 -> B3 + gamma (L3=2, L_gamma=0, M3^2 >= 2, m_g >= 1)
inelastic_B3_gamma = {}
for name, x2 in [("h0_zero", x_h0), ("h1_root", x_h1), ("h2_sq4", x_h2), ("h3_sq6", x_h3), ("h4_2r", x_h4_2r), ("h4_non2E8", x_h4_other)]:
    h2 = h8_int(x2)
    m3_sq_counts = Counter()
    for a_out in R:
        x3 = tuple(x2[i] - a_out[i] for i in range(8))
        h3 = h8_int(x3)
        # M3^2 = 4*f3 - 2*h3 >= 2, with f3 = h2 + 2 - m_g, m_g >= 1 => f3 <= h2 + 1
        for f3 in range(1, h2 + 2):
            m3_sq = 4 * f3 - 2 * h3
            if m3_sq >= 2:
                b3_kind = "first_kind" if is_in_2E8(x3) else "second_kind"
                m3_sq_counts[(m3_sq, b3_kind)] += 1
    inelastic_B3_gamma[name] = {
        "h2": h2,
        "max_M3_sq": max(k[0] for k in m3_sq_counts),
        "M3_sq_by_kind_counts": {f"M3^2={k[0]},{k[1]}": v for k, v in sorted(m3_sq_counts.items())},
    }
    print(f"3C (1,1 -> B3+gamma, m_g>=1) {name:10s}: max_M3^2={inelastic_B3_gamma[name]['max_M3_sq']} | counts={dict(sorted(m3_sq_counts.items()))}")

results = {
    "meta": {
        "run": "run1509",
        "elapsed_sec": round(time.time() - t0, 3),
        "python": sys.version.split()[0],
    },
    "part1_observer_mirror_and_steps": part1_results,
    "part1_240_root_T10_census": part1_root_census,
    "part2_compton_scattering": {
        "2A_B_rest_0_1_1_shells": compton_shells,
        "2A_forward_time_counts_by_m": forward_counts_by_m,
        "2B_B_elec_r_e_1_2": compton_charged_summary,
        "2C_L2_first_kind_0_2_1": {f"h={k[0]}|{k[1]}": v for k, v in sorted(compton_L2_first.items())},
        "2C_L2_second_kind_x_h2_2_2": compton_L2_second,
    },
    "part3_two_body_scattering": {
        "shell_counts_h0_to_h4": {str(k): len(v) for k, v in shells.items()},
        "3A_elastic_2_and_2": two_body_2_2,
        "3A_h2_unordered_SM_channels": sm_h2_channels,
        "3B_elastic_2_and_4_first_kind": two_body_2_4_first,
        "3B_elastic_2_and_4_second_kind": two_body_2_4_second,
        "3C_inelastic_1_1_to_1_1": inelastic_1_1,
        "3C_inelastic_1_1_to_B3_gamma_mg_ge_1": inelastic_B3_gamma,
    },
}

with open("<local-path>", "w") as f:
    json.dump(results, f, indent=2)

print(f"\nDone in {results['meta']['elapsed_sec']}s.")
