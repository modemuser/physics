"""Run 1500: Gravity and curvature probes in the web (E10) and eleven nodes (E11).

Clean crystal only: tower.e8 and tower.stack.
Exact integers and Fractions throughout; float used only for clearly labelled approximate outputs.
"""
import json
import math
import os
import sys
import time
from collections import deque
from fractions import Fraction as F

sys.path.insert(0, "<local-path>")
from tower import e8, stack

OUT_PATH = "<local-path>"

# ---------------------------------------------------------------------------
# E10 and E11 helpers
# ---------------------------------------------------------------------------

def cartan_11():
    C = [[0] * 11 for _ in range(11)]
    for i in range(10):
        for j in range(10):
            C[i][j] = stack.C10[i][j]
    C[10][10] = 2
    C[9][10] = C[10][9] = -1  # 11th node hangs on 10th node only
    return C

C10 = stack.C10
C11 = cartan_11()

def h_e8(x):
    sq = e8.pair(x, x)
    assert sq % 2 == 0
    return sq // 2

def place10(x):
    """Web coordinates (x, L, f) of place p(x) in E10."""
    return (tuple(x), 1, h_e8(x) - 1)

def web_to_nodes10(y):
    """Convert (x, L, f) to 10-node Cartan coefficients."""
    x, L, f = y
    c9 = L + f
    c10 = L
    c = [x[i] + c9 * e8.THETA[i] for i in range(8)] + [c9, c10]
    return tuple(c)

def nodes10_to_web(c):
    """Convert 10-node Cartan coefficients to (x, L, f)."""
    L = c[9]
    f = c[8] - c[9]
    x = tuple(c[i] - c[8] * e8.THETA[i] for i in range(8))
    return (x, L, f)

def form10_web(y1, y2):
    x1, L1, f1 = y1
    x2, L2, f2 = y2
    return e8.pair(x1, x2) - L1 * f2 - L2 * f1

def mirror10_web(r, v):
    """Mirror of v in root r of square 2 in web coordinates."""
    assert form10_web(r, r) == 2
    c = form10_web(v, r)
    return (
        tuple(v[0][i] - c * r[0][i] for i in range(8)),
        v[1] - c * r[1],
        v[2] - c * r[2],
    )

def mirror10_nodes(r_nodes, v_nodes):
    c = stack.form(C10, v_nodes, r_nodes)
    return tuple(v_nodes[i] - c * r_nodes[i] for i in range(10))

# E11 in orthogonal split (y, k) where y = (x, L, f) and v = e11 + omega (omega = (0, 0, -1))
def form11_split(w1, w2):
    y1, k1 = w1
    y2, k2 = w2
    return form10_web(y1, y2) + 2 * k1 * k2

def split11_to_nodes11(w):
    """Convert ((x, L, f), k) to 11-node Cartan coefficients."""
    y, k = w
    # v = (-THETA, -1, 0, 1) on the 11 nodes
    c10 = web_to_nodes10(y)
    omega10 = (-2, -3, -4, -6, -5, -4, -3, -2, -1, 0)
    return tuple(c10[i] + k * omega10[i] for i in range(10)) + (k,)

def nodes11_to_split11(c):
    k = c[10]
    omega10 = (-2, -3, -4, -6, -5, -4, -3, -2, -1, 0)
    c10 = tuple(c[i] - k * omega10[i] for i in range(10))
    return (nodes10_to_web(c10), k)

def mirror11_split(r, w):
    assert form11_split(r, r) == 2
    c = form11_split(w, r)
    y_new = (
        tuple(w[0][0][i] - c * r[0][0][i] for i in range(8)),
        w[0][1] - c * r[0][1],
        w[0][2] - c * r[0][2],
    )
    return (y_new, w[1] - c * r[1])

def is_real_root_11(c_nodes):
    """Check if an 11-node vector of square 2 is reached from the 11 node roots."""
    if stack.form(C11, c_nodes, c_nodes) != 2:
        return False
    if all(x <= 0 for x in c_nodes):
        c_nodes = tuple(-x for x in c_nodes)
    if not all(x >= 0 for x in c_nodes):
        return False
    cur = list(c_nodes)
    for _ in range(1000):
        if sum(cur) == 1 and cur.count(1) == 1:
            return True
        moved = False
        for i in range(11):
            p = sum(C11[i][j] * cur[j] for j in range(11))
            if p > 0:
                cur[i] -= p
                if cur[i] < 0:
                    return False
                moved = True
                break
        if not moved:
            return False
    return False

# ---------------------------------------------------------------------------
# Exact integer 10x10 matrix operations and Faddeev-LeVerrier
# ---------------------------------------------------------------------------

def mat_eye(n=10):
    return [[1 if i == j else 0 for j in range(n)] for i in range(n)]

def mat_mul(A, B):
    n = len(A)
    return [[sum(A[i][k] * B[k][j] for k in range(n)) for j in range(n)] for i in range(n)]

def mat_sub(A, B):
    n = len(A)
    return [[A[i][j] - B[i][j] for j in range(n)] for i in range(n)]

def mat_add(A, B):
    n = len(A)
    return [[A[i][j] + B[i][j] for j in range(n)] for i in range(n)]

def mat_scale(c, A):
    return [[c * x for x in row] for row in A]

def mat_trace(A):
    return sum(A[i][i] for i in range(len(A)))

def mat_vec(A, v):
    return tuple(sum(A[i][j] * v[j] for j in range(len(v))) for i in range(len(A)))

def mat_is_zero(A):
    return all(x == 0 for row in A for x in row)

def mat_of_mirror10_nodes(r_nodes):
    cols = [mirror10_nodes(r_nodes, tuple(1 if i == j else 0 for i in range(10))) for j in range(10)]
    return [[cols[j][i] for j in range(10)] for i in range(10)]

def mat_of_place_mirror(x):
    return mat_of_mirror10_nodes(web_to_nodes10(place10(x)))

def charpoly_faddeev_leverrier(A):
    """Exact characteristic polynomial det(t I - A) = sum_{k=0}^n coeffs[k] t^{n-k}.
    Returns list [1, c_1, ..., c_n] of integers (exact Fractions divided cleanly).
    """
    n = len(A)
    I = mat_eye(n)
    M = [[0] * n for _ in range(n)]
    coeffs = [1]
    for k in range(1, n + 1):
        if k == 1:
            M = I
        else:
            M = mat_add(mat_mul(A, M), mat_scale(coeffs[-1], I))
        AM = mat_mul(A, M)
        tr = mat_trace(AM)
        assert tr % k == 0, f"Non-integer trace division at k={k}: {tr}"
        ck = -(tr // k)
        coeffs.append(ck)
    return coeffs

def poly_eval(coeffs, t):
    res = 0
    for c in coeffs:
        res = res * t + c
    return res

def poly_div_linear(coeffs, root):
    """Divide polynomial by (t - root); returns (quotient, remainder)."""
    q = []
    rem = 0
    for c in coeffs:
        val = c + rem * root
        q.append(val)
        rem = val
    return q[:-1], q[-1]

def poly_strip_pm1(coeffs):
    """Factor out all (t - 1) and (t + 1) factors."""
    m_plus = 0
    p = list(coeffs)
    while len(p) > 1 and poly_eval(p, 1) == 0:
        p, r = poly_div_linear(p, 1)
        assert r == 0
        m_plus += 1
    m_minus = 0
    while len(p) > 1 and poly_eval(p, -1) == 0:
        p, r = poly_div_linear(p, -1)
        assert r == 0
        m_minus += 1
    return m_plus, m_minus, p

def poly_str(coeffs):
    deg = len(coeffs) - 1
    terms = []
    for i, c in enumerate(coeffs):
        if c == 0:
            continue
        p = deg - i
        sign = "+" if c > 0 else "-"
        ac = abs(c)
        if p == 0:
            t = f"{ac}"
        elif p == 1:
            t = "t" if ac == 1 else f"{ac}*t"
        else:
            t = f"t^{p}" if ac == 1 else f"{ac}*t^{p}"
        if not terms:
            terms.append(t if c > 0 else f"-{t}")
        else:
            terms.append(f"{sign} {t}")
    return " ".join(terms) if terms else "0"

def largest_real_root_approx(coeffs):
    """Find largest real root > 1 of a monic polynomial with integer coefficients via Cauchy bound + Sturm/bisection."""
    if len(coeffs) <= 1:
        return None
    bound = 1 + max(abs(c) for c in coeffs[1:])
    # Scan grid to locate sign changes, plus check derivative/fine grid near large t
    # Since reciprocal/palindromic polynomials have roots >= 1, scan [1, bound]
    if poly_eval(coeffs, 1) == 0:
        return 1.0
    # Check if largest root > 1: for monic poly, poly(bound) > 0.
    # Evaluate on a fine log/linear grid on (1, bound]
    steps = 2000
    best_root = None
    pts = [1.0 + (bound - 1.0) * (i / steps) ** 2 for i in range(steps + 1)]
    vals = [poly_eval(coeffs, t) for t in pts]
    for i in range(steps):
        if vals[i] * vals[i + 1] <= 0:
            lo, hi = pts[i], pts[i + 1]
            vlo = vals[i]
            for _ in range(80):
                mid = 0.5 * (lo + hi)
                vmid = poly_eval(coeffs, mid)
                if vmid == 0:
                    lo = hi = mid
                    break
                if vlo * vmid <= 0:
                    hi = mid
                else:
                    lo = mid
                    vlo = vmid
            best_root = 0.5 * (lo + hi)
    return best_root

def classify_matrix(A, max_order=120):
    cp = charpoly_faddeev_leverrier(A)
    m_plus, m_minus, rem = poly_strip_pm1(cp)
    I = mat_eye(len(A))
    stretch = None
    if rem != [1]:
        stretch = largest_real_root_approx(rem)
    # Check finite order ONLY if no eigenvalue > 1 (avoids 120 mat_muls on hyperbolic boosts)
    order = None
    if stretch is None or stretch <= 1.0 + 1e-6:
        cur = I
        for k in range(1, max_order + 1):
            cur = mat_mul(A, cur)
            if cur == I:
                order = k
                break
    # Check unipotent (parabolic): rem == [1] and m_minus == 0, or glide-parabolic (A^2 unipotent)
    nilp_deg = None
    nilp_sq_deg = None
    if rem == [1] and order is None:
        if m_minus == 0:
            N = mat_sub(A, I)
            P = N
            for k in range(1, 11):
                if mat_is_zero(P):
                    nilp_deg = k
                    break
                P = mat_mul(P, N)
        else:
            N2 = mat_sub(mat_mul(A, A), I)
            P = N2
            for k in range(1, 11):
                if mat_is_zero(P):
                    nilp_sq_deg = k
                    break
                P = mat_mul(P, N2)
    det_val = cp[-1] if len(A) % 2 == 0 else -cp[-1]
    if order is not None:
        kind = f"finite_order_{order}"
    elif nilp_deg is not None:
        kind = f"parabolic_shift_nilp_{nilp_deg}"
    elif nilp_sq_deg is not None:
        kind = f"parabolic_glide_sq_nilp_{nilp_sq_deg}"
    elif stretch is not None and stretch > 1.0 + 1e-9:
        kind = "hyperbolic_boost"
    else:
        kind = "infinite_elliptic_or_other"
    return {
        "kind": kind,
        "det": det_val,
        "trace": mat_trace(A),
        "charpoly": cp,
        "mult_plus1": m_plus,
        "mult_minus1": m_minus,
        "reduced_poly": rem,
        "reduced_poly_str": poly_str(rem),
        "order": order,
        "nilpotency_degree": nilp_deg,
        "stretch_approx": round(stretch, 8) if stretch is not None else None,
    }

def gram_matrix_web(vecs):
    return [[form10_web(v1, v2) for v2 in vecs] for v1 in vecs]

# ---------------------------------------------------------------------------
# Helpers to find E8 vectors of desired squared norm d and pairing g
# ---------------------------------------------------------------------------

def build_e8_vectors_up_to_h(max_h=12):
    """Find E8 lattice vectors covering h = 0..max_h, with g = pair(x, r0) including 0, >0, <0."""
    r0 = e8.node(0)
    # Build a small generating set: 8 mutually orthogonal roots starting at r0, plus all 8 simple nodes
    ortho = [r0]
    for r in e8.ROOTS:
        if all(e8.pair(r, q) == 0 for q in ortho):
            ortho.append(r)
            if len(ortho) == 8:
                break
    gens = list({r0, e8.neg(r0)} | set(ortho) | {e8.neg(q) for q in ortho} | {e8.node(j) for j in range(8)})
    by_h = {h: {} for h in range(max_h + 1)}  # h -> {g: example_x}
    seen = {(0,) * 8}
    by_h[0][0] = (0,) * 8
    frontier = [(0,) * 8]
    for _step in range(8):
        new_front = []
        for x in frontier:
            for r in gens:
                y = e8.add(x, r)
                if y in seen:
                    continue
                hx = h_e8(y)
                if hx <= max_h:
                    seen.add(y)
                    new_front.append(y)
                    g = e8.pair(y, r0)
                    if g not in by_h[hx]:
                        by_h[hx][g] = y
            if len(seen) >= 4000:
                break
        frontier = new_front
        if not frontier or len(seen) >= 4000:
            break
    # Ensure g=0 (orthogonal to r0) exists for every h=1..max_h using ortho[1:] (all orthogonal to r0)
    # Four-square / greedy BFS on ortho[1:] reaches every h <= max_h cleanly
    if any(0 not in by_h[h] for h in range(1, max_h + 1)):
        o_sub = ortho[1:]
        seen0 = {(0,) * 8}
        q0 = deque([(0,) * 8])
        while q0 and any(0 not in by_h[h] for h in range(1, max_h + 1)):
            cur = q0.popleft()
            for qv in o_sub:
                y = e8.add(cur, qv)
                hy = h_e8(y)
                if hy <= max_h and y not in seen0:
                    seen0.add(y)
                    q0.append(y)
                    if 0 not in by_h[hy]:
                        assert e8.pair(y, r0) == 0
                        by_h[hy][0] = y
    return r0, by_h

# ---------------------------------------------------------------------------
# Main computations
# ---------------------------------------------------------------------------

def run_part1():
    print("=== PART 1: Place-mirror pairs and loops in E10 ===")
    r0, by_h = build_e8_vectors_up_to_h(max_h=12)

    # 1a: Pairs M(0, x) = s_{p(0)} * s_{p(x)} at d = 2, 4, 6, 8, 10, 12
    pairs_out = []
    for d in [2, 4, 6, 8, 10, 12]:
        h = d // 2
        # pick an example x
        x = next(iter(by_h[h].values()))
        assert e8.pair(x, x) == d
        pairing = form10_web(place10((0,) * 8), place10(x))
        M = mat_mul(mat_of_place_mirror((0,) * 8), mat_of_place_mirror(x))
        info = classify_matrix(M)
        # Test action on an E8 root and on observer (0, 1, 1)
        a_probe = web_to_nodes10((e8.node(0), 0, 0))
        obs_probe = web_to_nodes10(((0,) * 8, 1, 1))
        a_img = nodes10_to_web(mat_vec(M, a_probe))
        obs_img = nodes10_to_web(mat_vec(M, obs_probe))
        obs_img2 = nodes10_to_web(mat_vec(M, web_to_nodes10(obs_img)))
        rec = {
            "d": d,
            "h": h,
            "x": list(x),
            "pairing": pairing,
            "classification": info,
            "probe_root_node1_out": [list(a_img[0]), a_img[1], a_img[2]],
            "probe_obs_1": [list(obs_img[0]), obs_img[1], obs_img[2]],
            "probe_obs_2": [list(obs_img2[0]), obs_img2[1], obs_img2[2]],
        }
        pairs_out.append(rec)
        print(f"Pair d={d} (pairing={pairing}): {info['kind']}, red_poly={info['reduced_poly_str']}, stretch={info['stretch_approx']}")

    # Find u, w roots with pair8(u, w) in {1, 0, -1}
    u = e8.node(0)
    w_plus = next(r for r in e8.ROOTS if e8.pair(u, r) == 1)
    w_zero = next(r for r in e8.ROOTS if e8.pair(u, r) == 0)
    w_minus = next(r for r in e8.ROOTS if e8.pair(u, r) == -1)
    w_choices = [(1, w_plus), (0, w_zero), (-1, w_minus)]

    # 1b: Triangles L_tri = s_{p(0)} s_{p(u)} s_{p(v)}
    tri_out = []
    for ang, v in w_choices:
        d_uv = e8.pair(e8.sub(u, v), e8.sub(u, v))
        L_tri = mat_mul(mat_of_place_mirror((0,) * 8),
                        mat_mul(mat_of_place_mirror(u), mat_of_place_mirror(v)))
        info = classify_matrix(L_tri)
        L_tri_sq = mat_mul(L_tri, L_tri)
        info_sq = classify_matrix(L_tri_sq)
        G = gram_matrix_web([place10((0,) * 8), place10(u), place10(v)])
        det_G = int(e8.det(G))
        # Check 6-mirror even loop (s_0 s_u)(s_u s_v)(s_v s_0)
        M0u = mat_mul(mat_of_place_mirror((0,) * 8), mat_of_place_mirror(u))
        Muv = mat_mul(mat_of_place_mirror(u), mat_of_place_mirror(v))
        Mv0 = mat_mul(mat_of_place_mirror(v), mat_of_place_mirror((0,) * 8))
        six_loop = mat_mul(M0u, mat_mul(Muv, Mv0))
        is_id_6 = (six_loop == mat_eye(10))
        tri_out.append({
            "pair_u_v": ang,
            "d_uv": d_uv,
            "gram_det_3": det_G,
            "L_tri": info,
            "L_tri_squared": info_sq,
            "six_mirror_pair_loop_is_identity": is_id_6,
        })
        print(f"Tri pair(u,v)={ang} (d_uv={d_uv}, GramDet={det_G}): L_tri={info['kind']}, L_tri^2={info_sq['kind']}, red={info['reduced_poly_str']}")

    # 1c: Parallelograms L_sq(n) = s_{p(0)} s_{p(nu)} s_{p(nu+nw)} s_{p(nw)} for n = 1, 2, 3
    # and commutators [M(0, nu), M(0, nw)]
    sq_out = []
    comm_out = []
    for ang, w in w_choices:
        for n in [1, 2, 3]:
            nu = e8.scale(n, u)
            nw = e8.scale(n, w)
            nuw = e8.add(nu, nw)
            places = [place10((0,) * 8), place10(nu), place10(nuw), place10(nw)]
            G4 = gram_matrix_web(places)
            det_G4 = int(e8.det(G4))
            S0 = mat_of_place_mirror((0,) * 8)
            Su = mat_of_place_mirror(nu)
            Suw = mat_of_place_mirror(nuw)
            Sw = mat_of_place_mirror(nw)
            L_sq = mat_mul(S0, mat_mul(Su, mat_mul(Suw, Sw)))
            info = classify_matrix(L_sq)

            # Pair loop check (at n=1)
            pair_loop_id = None
            if n == 1:
                M0u = mat_mul(S0, Su)
                Muuw = mat_mul(Su, Suw)
                Muww = mat_mul(Suw, Sw)
                Mw0 = mat_mul(Sw, S0)
                pair_loop_id = (mat_mul(M0u, mat_mul(Muuw, mat_mul(Muww, Mw0))) == mat_eye(10))

            # Probes: E8 root (u,0,0), orthogonal E8 root (a_perp,0,0), observer (0,1,1)
            a_orth = next(r for r in e8.ROOTS if e8.pair(r, u) == 0 and e8.pair(r, w) == 0)
            probes = {}
            for pname, pvec in [("root_u", (u, 0, 0)), ("root_orth", (a_orth, 0, 0)), ("obs_0_1_1", ((0,) * 8, 1, 1))]:
                v0 = web_to_nodes10(pvec)
                v1 = mat_vec(L_sq, v0)
                v2 = mat_vec(L_sq, v1)
                v3 = mat_vec(L_sq, v2)
                w1, w2, w3 = nodes10_to_web(v1), nodes10_to_web(v2), nodes10_to_web(v3)
                probes[pname] = {
                    "step1": [list(w1[0]), w1[1], w1[2]],
                    "step2": [list(w2[0]), w2[1], w2[2]],
                    "step3": [list(w3[0]), w3[1], w3[2]],
                }

            sq_out.append({
                "pair_u_w": ang,
                "n": n,
                "edge_d": 2 * n * n,
                "diag_0_uw_d": e8.pair(nuw, nuw),
                "gram_det_4": det_G4,
                "pair_loop_is_identity": pair_loop_id,
                "L_sq": info,
                "probes": probes,
            })
            print(f"Para ang={ang:+d} n={n} (edge_d={2*n*n}, detG4={det_G4}): {info['kind']}, red={info['reduced_poly_str']}, stretch={info['stretch_approx']}")

            # Commutator [M(0, nu), M(0, nw)] = M(0, nu) M(0, nw) M(nu, 0) M(nw, 0)
            M0u = mat_mul(S0, Su)
            M0w = mat_mul(S0, Sw)
            Mu0 = mat_mul(Su, S0)
            Mw0 = mat_mul(Sw, S0)
            Comm = mat_mul(M0u, mat_mul(M0w, mat_mul(Mu0, Mw0)))
            cinfo = classify_matrix(Comm)
            G3 = gram_matrix_web([place10((0,) * 8), place10(nu), place10(nw)])
            det_G3 = int(e8.det(G3))
            obs_c1 = nodes10_to_web(mat_vec(Comm, web_to_nodes10(((0,) * 8, 1, 1))))
            obs_c2 = nodes10_to_web(mat_vec(Comm, web_to_nodes10(obs_c1)))
            comm_out.append({
                "pair_u_w": ang,
                "n": n,
                "gram_det_3": det_G3,
                "commutator": cinfo,
                "obs_step1": [list(obs_c1[0]), obs_c1[1], obs_c1[2]],
                "obs_step2": [list(obs_c2[0]), obs_c2[1], obs_c2[2]],
            })
            print(f"  Comm[M(0,{n}u), M(0,{n}w)] ang={ang:+d} n={n} (detG3={det_G3}): {cinfo['kind']}, red={cinfo['reduced_poly_str']}, stretch={cinfo['stretch_approx']}")

    # Stack shift check: T_u(x, L, f) = (x + L*u, L, f + pair(x,u) + L*h(u))
    def stack_shift(s_vec, v):
        x, L, f = v
        hs = h_e8(s_vec)
        return (e8.add(x, e8.scale(L, s_vec)), L, f + e8.pair(x, s_vec) + L * hs)

    shift_loop_ok = True
    for ang, w in w_choices:
        for probe in [(u, 0, 0), ((0,) * 8, 1, 1), place10(w_plus)]:
            v = stack_shift(u, probe)
            v = stack_shift(w, v)
            v = stack_shift(e8.neg(u), v)
            v = stack_shift(e8.neg(w), v)
            if v != probe:
                shift_loop_ok = False
    print(f"Stack shift loop returns unchanged (CRY-185 check): {shift_loop_ok}")

    return {
        "pairs": pairs_out,
        "triangles": tri_out,
        "parallelograms": sq_out,
        "commutators": comm_out,
        "stack_shift_loop_identity": shift_loop_ok,
    }


def run_part2():
    print("\n=== PART 2: Body operators on test places at distance r = sqrt(d) ===")
    r0, by_h = build_e8_vectors_up_to_h(max_h=12)
    # r0 is e8.node(0), square 2

    # Verify body roots in E10 and E11
    a1 = (r0, 0, 1)
    a2 = (e8.neg(r0), 1, 0)
    assert form10_web(a1, a1) == 2
    assert form10_web(a2, a2) == 2
    assert form10_web(a1, a2) == -3
    body_sum = (e8.add(a1[0], a2[0]), a1[1] + a2[1], a1[2] + a2[2])
    assert body_sum == ((0,) * 8, 1, 1)
    assert form10_web(body_sum, body_sum) == -2

    # Matrix classification of B_body = s_{a1} * s_{a2}
    M_body = mat_mul(mat_of_mirror10_nodes(web_to_nodes10(a1)),
                     mat_of_mirror10_nodes(web_to_nodes10(a2)))
    body_mat_info = classify_matrix(M_body)
    print(f"B_body = s_a1 * s_a2: {body_mat_info['kind']}, stretch={body_mat_info['stretch_approx']}")

    # E11 single body root b = (r0, 2, 2, k=2)
    b11 = ((r0, 2, 2), 2)
    b11_nodes = split11_to_nodes11(b11)
    b11_is_real = is_real_root_11(b11_nodes)
    assert b11_is_real, "b11 must be an E11 real root!"
    print(f"E11 body root b = (r0, 2, 2, k=2): square={form11_split(b11, b11)}, is_real_root={b11_is_real}, nodes11={list(b11_nodes)}")

    d_list = [2, 4, 6, 8, 10, 12, 14, 16, 20, 24]
    op_a_rows = []
    op_b_rows = []
    op_c_rows = []

    p0 = place10((0,) * 8)

    for d in d_list:
        h = d // 2
        g_map = by_h[h]
        # Pick representative g values: g=0 (orthogonal), plus min and max g available
        g_keys = sorted(g_map.keys())
        chosen_gs = []
        if 0 in g_map:
            chosen_gs.append(0)
        if g_keys[0] not in chosen_gs:
            chosen_gs.append(g_keys[0])
        if g_keys[-1] not in chosen_gs:
            chosen_gs.append(g_keys[-1])
        chosen_gs.sort()

        for g in chosen_gs:
            x = g_map[g]
            px = place10(x)
            assert e8.pair(x, x) == d
            assert e8.pair(x, r0) == g

            # (a) Single place mirror s_{p(0)} (only depends on d)
            if g == chosen_gs[0]:
                ya = mirror10_web(p0, px)
                assert form10_web(ya, ya) == 2
                La, fa = ya[1], ya[2]
                tilt_sq_a = F(e8.pair(ya[0], ya[0]), La * La) if La != 0 else None
                op_a_rows.append({
                    "d": d,
                    "r_approx": round(math.sqrt(d), 6),
                    "L_out": La,
                    "f_out": fa,
                    "x_out_equals_x": (ya[0] == x),
                    "tilt_norm_sq": str(tilt_sq_a) if tilt_sq_a is not None else None,
                    "tilt_norm_approx": round(math.sqrt(float(tilt_sq_a)), 6) if tilt_sq_a is not None else None,
                    "two_over_r_approx": round(2.0 / math.sqrt(d), 6),
                    "f_over_L": str(F(fa, La)) if La != 0 else None,
                    "L_plus_f": La + fa,
                })

            # (b) Web body boost B_body = s_{a1} * s_{a2}
            yb = mirror10_web(a1, mirror10_web(a2, px))
            assert form10_web(yb, yb) == 2
            xb, Lb, fb = yb
            # Asymptotic tilt limit is 2*r0
            dev_b = e8.sub(xb, e8.scale(2 * Lb, r0))
            tilt_sq_b = F(e8.pair(xb, xb), Lb * Lb) if Lb != 0 else None
            dev_sq_b = F(e8.pair(dev_b, dev_b), Lb * Lb) if Lb != 0 else None
            op_b_rows.append({
                "d": d,
                "g": g,
                "L_out": Lb,
                "f_out": fb,
                "coeff_of_r0_in_x_out": d + g - 1,
                "x_out_matches_formula": (xb == e8.add(x, e8.scale(d + g - 1, r0))),
                "tilt_norm_sq": str(tilt_sq_b) if tilt_sq_b is not None else None,
                "tilt_norm_approx": round(math.sqrt(float(tilt_sq_b)), 6) if tilt_sq_b is not None else None,
                "dev_from_2r_norm_sq": str(dev_sq_b) if dev_sq_b is not None else None,
                "dev_from_2r_norm_approx": round(math.sqrt(float(dev_sq_b)), 6) if dev_sq_b is not None else None,
                "f_over_L": str(F(fb, Lb)) if Lb != 0 else None,
                "f_over_L_approx": round(float(F(fb, Lb)), 6) if Lb != 0 else None,
            })

            # (c) E11 body root mirror s_b on (px, 0)
            w_in = (px, 0)
            yc, kc = mirror11_split(b11, w_in)
            assert form11_split((yc, kc), (yc, kc)) == 2
            xc, Lc, fc = yc
            mc = Lc * fc - h_e8(xc)
            assert mc == kc * kc - 1
            tilt_sq_c = F(e8.pair(xc, xc), Lc * Lc) if Lc != 0 else None
            dev_c_num = e8.sub(e8.scale(2, xc), e8.scale(Lc, r0))
            dev_sq_c = F(e8.pair(dev_c_num, dev_c_num), 4 * Lc * Lc) if Lc != 0 else None
            op_c_rows.append({
                "d": d,
                "g": g,
                "L_out": Lc,
                "f_out": fc,
                "k_out": kc,
                "m_out": mc,
                "x_out_matches_formula": (xc == e8.add(x, e8.scale(d - g, r0))),
                "tilt_norm_sq": str(tilt_sq_c) if tilt_sq_c is not None else None,
                "tilt_norm_approx": round(math.sqrt(float(tilt_sq_c)), 6) if tilt_sq_c is not None else None,
                "dev_from_half_r_norm_sq": str(dev_sq_c) if dev_sq_c is not None else None,
                "dev_from_half_r_norm_approx": round(math.sqrt(float(dev_sq_c)), 6) if dev_sq_c is not None else None,
                "f_over_L": str(F(fc, Lc)) if Lc != 0 else None,
                "f_over_L_approx": round(float(F(fc, Lc)), 6) if Lc != 0 else None,
                "k_over_L": str(F(kc, Lc)) if Lc != 0 else None,
                "k_over_L_approx": round(float(F(kc, Lc)), 6) if Lc != 0 else None,
            })

    # Also compute exact average over ALL 240 roots at d = 2 for (b) and (c)
    avg_d2_b_L = F(sum((1 + e8.pair(r, r0)) for r in e8.ROOTS), 240)
    avg_d2_b_f = F(sum((1 + 2 * e8.pair(r, r0)) for r in e8.ROOTS), 240)
    avg_d2_c_L = F(sum((5 - 2 * e8.pair(r, r0)) for r in e8.ROOTS), 240)
    avg_d2_c_k = F(sum((4 - 2 * e8.pair(r, r0)) for r in e8.ROOTS), 240)
    # Distribution of g = pair(r, r0) on 240 roots
    g_dist_240 = {}
    for r in e8.ROOTS:
        g = e8.pair(r, r0)
        g_dist_240[g] = g_dist_240.get(g, 0) + 1

    print("\nSample (a) s_{p(0)} on p(x):")
    for row in op_a_rows:
        t_str = f"{row['tilt_norm_approx']:.5f}" if row["tilt_norm_approx"] is not None else "None (L'=0)"
        print(f"  d={row['d']:2d}: L'={row['L_out']:2d}, f'={row['f_out']}, |x'/L'|={t_str} (2/r={row['two_over_r_approx']:.5f}), f'/L'={row['f_over_L']}")

    print("\nSample (b) B_body on p(x) for g=0:")
    for row in [r for r in op_b_rows if r["g"] == 0]:
        print(f"  d={row['d']:2d}: L'={row['L_out']:2d}, f'={row['f_out']:2d}, |x'/L'|={row['tilt_norm_approx']}, |x'/L'-2r|={row['dev_from_2r_norm_approx']}, f'/L'={row['f_over_L_approx']}")

    print("\nSample (c) E11 s_b on (p(x), 0) for g=0:")
    for row in [r for r in op_c_rows if r["g"] == 0]:
        print(f"  d={row['d']:2d}: L'={row['L_out']:2d}, f'={row['f_out']:2d}, k'={row['k_out']:2d}, m'={row['m_out']:4d}, |x'/L'|={row['tilt_norm_approx']}, |x'/L'-r/2|={row['dev_from_half_r_norm_approx']}, f'/L'={row['f_over_L_approx']}, k'/L'={row['k_over_L_approx']}")

    return {
        "B_body_matrix": body_mat_info,
        "b11_is_real_root": b11_is_real,
        "b11_nodes": list(b11_nodes),
        "op_a_tenth_mirror": op_a_rows,
        "op_b_web_body": op_b_rows,
        "op_c_e11_body": op_c_rows,
        "d2_avg_check": {
            "g_dist_240": {str(k): v for k, v in sorted(g_dist_240.items())},
            "b_avg_L": str(avg_d2_b_L),
            "b_avg_f": str(avg_d2_b_f),
            "c_avg_L": str(avg_d2_c_L),
            "c_avg_k": str(avg_d2_c_k),
        },
    }


def run_part3():
    print("\n=== PART 3: Mirror-word distance vs E8 distance from p(0) ===")
    # 3a: Exact E8 Weyl distance from -THETA on the 240 roots (all h=1 places), +1 for s_9(p(0)) = p(-THETA)
    minus_theta = e8.neg(e8.THETA)
    e8_dist = {minus_theta: 0}
    q = deque([minus_theta])
    while q:
        v = q.popleft()
        d = e8_dist[v]
        for j in range(8):
            w = e8.mirror_node(j, v)
            if w not in e8_dist:
                e8_dist[w] = d + 1
                q.append(w)
    assert len(e8_dist) == 240
    h1_e8_hist = {}
    for x, d8 in e8_dist.items():
        wlen = 1 + d8  # using s_9 once then s_1..s_8
        h1_e8_hist[wlen] = h1_e8_hist.get(wlen, 0) + 1
    print(f"h=1 (240 roots) via s_9 then s_1..s_8: min={min(h1_e8_hist)}, max={max(h1_e8_hist)}, dist(+THETA)={1 + e8_dist[e8.THETA]}")

    # 3b: Bounded BFS in E10 node mirrors s_1..s_{10} starting from p(0) = e_10
    e10 = (0,) * 9 + (1,)
    dist10 = {e10: 0}
    frontier = [e10]
    cap_nodes = 100000
    t_bfs0 = time.time()
    max_depth_reached = 0
    places_by_h = {1: {}, 2: {}, 3: {}, 4: {}}  # h -> {word_len: count}
    h1_shorter_than_e8 = 0
    for step in range(1, 75):
        if len(dist10) >= cap_nodes or (time.time() - t_bfs0) > 10.0:
            break
        new_front = []
        for v in frontier:
            for i in range(10):
                w = stack.mirror(C10, i, v)
                if w not in dist10:
                    dist10[w] = step
                    new_front.append(w)
                    # check if w is a place p(x) (L = 1)
                    if w[9] == 1:
                        x, L, f = nodes10_to_web(w)
                        hx = f + 1
                        if hx in places_by_h and hx == h_e8(x):
                            places_by_h[hx][step] = places_by_h[hx].get(step, 0) + 1
                            if hx == 1 and step < 1 + e8_dist[x]:
                                h1_shorter_than_e8 += 1
            if len(dist10) >= cap_nodes:
                break
        frontier = new_front
        max_depth_reached = step
        if not frontier:
            break

    print(f"E10 BFS from p(0): reached {len(dist10)} roots up to depth {max_depth_reached}")
    for h in [1, 2, 3, 4]:
        tot = sum(places_by_h[h].values())
        d_items = sorted(places_by_h[h].items())
        d_summary = f"min={d_items[0][0]}, max={d_items[-1][0]}" if d_items else "none"
        print(f"  h={h} (d={2*h}): found {tot} places in BFS ({d_summary})")
    print(f"  h=1 places strictly shorter via E10 than (1 + E8_dist): {h1_shorter_than_e8}")

    # 3c: Bounded BFS in E9 (s_1..s_9 on places) directly on x in E8
    def s9_on_x(x):
        c = e8.pair(x, e8.THETA) + 1
        return e8.sub(x, e8.scale(c, e8.THETA))

    dist_e9 = {(0,) * 8: 0}
    front9 = [(0,) * 8]
    places9_by_h = {1: {}, 2: {}, 3: {}, 4: {}}
    max_depth_9 = 0
    t_bfs9 = time.time()
    for step in range(1, 75):
        if len(dist_e9) >= cap_nodes or (time.time() - t_bfs9) > 10.0:
            break
        new_front = []
        for x in front9:
            for j in range(9):
                y = e8.mirror_node(j, x) if j < 8 else s9_on_x(x)
                if y not in dist_e9:
                    dist_e9[y] = step
                    new_front.append(y)
                    hy = h_e8(y)
                    if hy in places9_by_h:
                        places9_by_h[hy][step] = places9_by_h[hy].get(step, 0) + 1
            if len(dist_e9) >= cap_nodes:
                break
        front9 = new_front
        max_depth_9 = step
        if not front9:
            break

    print(f"E9 (s_1..s_9 on places) BFS: reached {len(dist_e9)} places up to depth {max_depth_9}")
    for h in [1, 2, 3, 4]:
        tot = sum(places9_by_h[h].values())
        d_items = sorted(places9_by_h[h].items())
        d_summary = f"min={d_items[0][0]}, max={d_items[-1][0]}" if d_items else "none"
        print(f"  h={h} (d={2*h}): found {tot} places ({d_summary})")

    # 3d: Check for representative x at h = 1, 2, 3, 4 the E10 height of p(x) and minimum height-descent to a simple root
    _, by_h = build_e8_vectors_up_to_h(max_h=4)
    sample_heights = []
    for h in [1, 2, 3, 4]:
        # Take min-height and max-height representatives among those in by_h[h], plus -THETA / +THETA for h=1
        candidates = list(by_h[h].values())
        if h == 1:
            candidates = list(e8.ROOTS)
        candidates.sort(key=lambda x: sum(web_to_nodes10(place10(x))))
        for label, x in [("min_height", candidates[0]), ("max_height", candidates[-1])]:
            c = web_to_nodes10(place10(x))
            ht = sum(c)
            # Find shortest height-reducing path to any simple root e_j (via BFS downwards)
            d_down = {c: 0}
            dq = deque([c])
            reached_simple = {}
            while dq and len(d_down) < 25000:
                cur = dq.popleft()
                cd = d_down[cur]
                if sum(cur) == 1 and cur.count(1) == 1:
                    j = cur.index(1) + 1
                    if j not in reached_simple:
                        reached_simple[j] = cd
                    continue
                for i in range(10):
                    p = sum(C10[i][k] * cur[k] for k in range(10))
                    if p > 0:
                        nxt = list(cur)
                        nxt[i] -= p
                        nxt = tuple(nxt)
                        if all(z >= 0 for z in nxt) and nxt not in d_down:
                            d_down[nxt] = cd + 1
                            dq.append(nxt)
            best_ub = min(cd + 2 * (10 - j) for j, cd in reached_simple.items()) if reached_simple else None
            exact_bfs = dist10.get(c, None)
            sample_heights.append({
                "h": h,
                "d": 2 * h,
                "label": label,
                "x": list(x),
                "e10_height": ht,
                "descent_to_simple": {str(j): cd for j, cd in sorted(reached_simple.items())},
                "upper_bound_via_simple": best_ub,
                "exact_bfs_if_found": exact_bfs,
            })
            print(f"  h={h} {label}: E10_height={ht}, descent={reached_simple}, UB={best_ub}, exact_BFS={exact_bfs}")

    # 3e: Place-mirror (s_{p(y)}) reachability of places from p(0): can 1 or 2 place mirrors map p(0) to another place?
    # s_{p(y)}(p(0)) has L = h(y) - 1; equals 1 iff h(y) = 2 (in which case it fixes p(0)).
    # For 2 place mirrors s_{p(z)} s_{p(y)}(p(0)) at h(y) <= 4, h(z) <= 4: check sample
    two_place_mirror_targets = {}
    p0 = place10((0,) * 8)
    # Test y at h=1, 2, 3, 4 (one per h) and z at h=1..4 from by_h
    sample_ys = [next(iter(by_h[h].values())) for h in [1, 2, 3, 4]]
    for hy, y in enumerate(sample_ys, start=1):
        py = place10(y)
        v1 = mirror10_web(py, p0)
        # To get L=1 after s_{p(z)}, need v1[1] - form(v1, pz) = 1
        # Check against all roots z at h=1 (240 roots)
        hits = []
        for z in e8.ROOTS:
            pz = place10(z)
            v2 = mirror10_web(pz, v1)
            if v2[1] == 1:
                hits.append((h_e8(v2[0]), v2[0]))
        two_place_mirror_targets[f"y_h={hy}"] = {
            "count_L1": len(hits),
            "h_values": sorted(list({hh for hh, _ in hits})),
        }
    print("Two place mirrors s_{p(z)} s_{p(y)}(p(0)) landing on L=1 (z in h=1):", two_place_mirror_targets)

    return {
        "h1_via_s9_then_e8": {str(k): v for k, v in sorted(h1_e8_hist.items())},
        "e10_bfs_nodes": len(dist10),
        "e10_bfs_max_depth": max_depth_reached,
        "e10_places_by_h": {str(h): {str(k): v for k, v in sorted(d.items())} for h, d in places_by_h.items()},
        "h1_shorter_than_e8": h1_shorter_than_e8,
        "e9_bfs_nodes": len(dist_e9),
        "e9_bfs_max_depth": max_depth_9,
        "e9_places_by_h": {str(h): {str(k): v for k, v in sorted(d.items())} for h, d in places9_by_h.items()},
        "sample_heights": sample_heights,
        "two_place_mirrors_from_p0": two_place_mirror_targets,
    }


def main():
    t0 = time.time()
    res = {
        "part1_holonomy": run_part1(),
        "part2_body_probes": run_part2(),
        "part3_word_distance": run_part3(),
    }
    elapsed = round(time.time() - t0, 3)
    res["elapsed_seconds"] = elapsed
    os.makedirs(os.path.dirname(OUT_PATH), exist_ok=True)
    with open(OUT_PATH, "w") as f:
        json.dump(res, f, indent=2)
    print(f"\nSaved {OUT_PATH} in {elapsed} s")


if __name__ == "__main__":
    main()
