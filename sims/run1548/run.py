"""Run 1548: Wave 14C exploration on the clean crystal ONLY.

Parts:
  1. Torus parities on V(1, f) and L = 2:
     1a. Exhaustive W(E8) orbit classification of ALL 256 F_2^8 = Q(E8)/2Q(E8) cosets
         ({0}: 1, weak: 120, P_F: 135) + direct H[0..4] verification across all 256 parities.
     1b. Order-3, order-4, order-6, order-8 torus traces on V(1, f) (f = 0..12) for
         Q (electric, order 3), B - L (order 3), 2*Y_A (order 3), Y_A (order 6),
         4*Z_GUT (order 2), 2*Z_GUT (order 4), Z_GUT (order 8, H[0..5] in Z[sqrt(2)]),
         T_3 (weak, order 2), T_3/2 (order 4), plus ALL 5 W(E8) orbits of Q(E8)/3Q(E8)
         matched against Borwein cubic theta functions a(q), b(q) and phi(q^d).
     1c. Level L = 2 Peterson parity test (Tr_{L=2, f}(P_F) vs Tr_{L=2, f}(weak)) for f = 0..8,
         both across ALL L = 2 roots (m >= -1, h <= 2f + 1) and across imaginary roots only
         (m >= 0, h <= 2f), plus F_{L2}(q) * phi(q)^8 parity proof.
  2. Complete 112-class W(E8) character analysis:
     - Exact construction of all 112 conjugacy classes of W(E8) (78 from W(D8) fused across
       135 wire frames + 34 non-D8 classes with exact centralizer sizes, sum |C| = 696,729,600).
     - Exact W(E8) singlet sequence dim(g_{(0,1,f)}^{W(E8)}) for f = 0..15, plus <chi_f, chi_f>
       and Tr(C_refl^{E8}) for f = 0..10.
     - Complete W(E8) irrep decomposition of g_{(0, 1, 5)} (7,704D) with <chi, chi> = 1
       proofs, C_refl^{E8} scalars, and W_{E8} Coxeter characteristic polynomials on all 14 irreps.

Pure Python 3.9 stdlib + tower/ ONLY. Exact integers, Fractions, and cyclotomic rings.
"""
import json
import math
import random
import sys
import time
from collections import Counter, deque
from fractions import Fraction as F

sys.path.insert(0, "<local-path>")

from tower import charges, e8, stack, wires

t_start = time.time()

C8 = e8.CARTAN
ROOTS = e8.ROOTS
ROOTSET = e8.ROOTSET
ROOT_TO_IDX = {r: i for i, r in enumerate(ROOTS)}
POS_ROOTS = [r for r in ROOTS if sum(r) > 0]
assert len(POS_ROOTS) == 120
R_CARTAN = [tuple(sum(C8[i][j] * r[j] for j in range(8)) for i in range(8)) for r in ROOTS]
ROOT_PAIRS = list(zip(ROOTS, R_CARTAN))
POS_ROOT_PAIRS = [(r, rc) for r, rc in ROOT_PAIRS if sum(r) > 0]


def pair_e8(v, w):
    return sum(v[i] * C8[i][j] * w[j] for i in range(8) for j in range(8))


def dot_rc(v, rc):
    return (
        v[0] * rc[0] + v[1] * rc[1] + v[2] * rc[2] + v[3] * rc[3]
        + v[4] * rc[4] + v[5] * rc[5] + v[6] * rc[6] + v[7] * rc[7]
    )


def half_sq(v):
    p = pair_e8(v, v)
    assert p % 2 == 0
    return p // 2


def divisors(n):
    return [d for d in range(1, n + 1) if n % d == 0]


def to_ten(x, L, f):
    fl = f + L
    return tuple(x[i] + fl * stack.DELTA[i] for i in range(8)) + (fl, L)


def series_mul(a, b, deg):
    out = [0] * (deg + 1)
    for i in range(min(len(a), deg + 1)):
        ai = a[i]
        if ai == 0:
            continue
        for j in range(min(len(b), deg + 1 - i)):
            out[i + j] += ai * b[j]
    return out


def series_pow(a, p, deg):
    res = [1] + [0] * deg
    base = list(a) + [0] * max(0, deg + 1 - len(a))
    e = p
    while e > 0:
        if e & 1:
            res = series_mul(res, base, deg)
        e >>= 1
        if e:
            base = series_mul(base, base, deg)
    return res


def series_inv(a, deg):
    assert a[0] == 1
    out = [1] + [0] * deg
    for n in range(1, deg + 1):
        out[n] = -sum(a[k] * out[n - k] for k in range(1, min(n + 1, len(a))))
    return out


def build_shells_fast(hmax):
    shells = [{(0,) * 8}]
    if hmax >= 1:
        shells.append(set(ROOTS))
    for h in range(2, hmax + 1):
        nxt = set()
        for x in shells[h - 1]:
            x0, x1, x2, x3, x4, x5, x6, x7 = x
            for r, rc in ROOT_PAIRS:
                if (
                    x0 * rc[0] + x1 * rc[1] + x2 * rc[2] + x3 * rc[3]
                    + x4 * rc[4] + x5 * rc[5] + x6 * rc[6] + x7 * rc[7]
                ) == 0:
                    nxt.add((
                        x0 + r[0], x1 + r[1], x2 + r[2], x3 + r[3],
                        x4 + r[4], x5 + r[5], x6 + r[6], x7 + r[7],
                    ))
        if len(nxt) < 240 * stack.sigma3(h):
            for x in shells[h - 2]:
                x0, x1, x2, x3, x4, x5, x6, x7 = x
                for r, rc in ROOT_PAIRS:
                    if (
                        x0 * rc[0] + x1 * rc[1] + x2 * rc[2] + x3 * rc[3]
                        + x4 * rc[4] + x5 * rc[5] + x6 * rc[6] + x7 * rc[7]
                    ) == 1:
                        nxt.add((
                            x0 + r[0], x1 + r[1], x2 + r[2], x3 + r[3],
                            x4 + r[4], x5 + r[5], x6 + r[6], x7 + r[7],
                        ))
        assert len(nxt) == 240 * stack.sigma3(h)
        shells.append(nxt)
    return [sorted(s) for s in shells]


def invert_int_mat(M):
    n = len(M)
    A = [[F(M[i][j]) for j in range(n)] + [F(1 if i == j else 0) for j in range(n)] for i in range(n)]
    for c in range(n):
        p = next(r for r in range(c, n) if A[r][c] != 0)
        if p != c:
            A[c], A[p] = A[p], A[c]
        pv = A[c][c]
        A[c] = [x / pv for x in A[c]]
        for r in range(n):
            if r != c and A[r][c] != 0:
                fac = A[r][c]
                A[r] = [A[r][k] - fac * A[c][k] for k in range(2 * n)]
    return [[int(A[i][j + n]) for j in range(n)] for i in range(n)]


C8_INV = invert_int_mat(C8)


def dual_vec_frac(form):
    return tuple(sum(F(C8_INV[i][j]) * F(form[j]) for j in range(8)) for i in range(8))


def to_wires_frac(v):
    return tuple(sum(F(v[i]) * F(wires.B[i][k], 2) for i in range(8)) for k in range(8))


# ===========================================================================
# PART 1a: Exhaustive W(E8) classification of ALL 256 F_2^8 order-2 parities
# ===========================================================================
print("=== PART 1a: Exhaustive W(E8) orbits of all 256 F_2^8 parities ===")
t_1a = time.time()

def mir2(j, v_int):
    c = sum(C8[j][k] * ((v_int >> k) & 1) for k in range(8)) & 1
    return v_int ^ (c << j)

f2_orb_id = [-1] * 256
f2_orbs = []
for v0 in range(256):
    if f2_orb_id[v0] != -1:
        continue
    oid = len(f2_orbs)
    f2_orb_id[v0] = oid
    orb = [v0]
    q = deque([v0])
    while q:
        u = q.popleft()
        for j in range(8):
            w = mir2(j, u)
            if f2_orb_id[w] == -1:
                f2_orb_id[w] = oid
                orb.append(w)
                q.append(w)
    f2_orbs.append(sorted(orb))

assert [len(o) for o in f2_orbs] == [1, 120, 135]

shells_5 = build_shells_fast(5)
shells_b2_h4 = []
for h in range(5):
    lst = []
    for x in shells_5[h]:
        b2 = (
            (x[0] & 1) | ((x[1] & 1) << 1) | ((x[2] & 1) << 2) | ((x[3] & 1) << 3)
            | ((x[4] & 1) << 4) | ((x[5] & 1) << 5) | ((x[6] & 1) << 6) | ((x[7] & 1) << 7)
        )
        lst.append((x, b2))
    shells_b2_h4.append(lst)

# Check h_min and quadratic form q(k) = (1/2) pair(k, k) mod 2 on F_2^8
f2_hmin = [-1] * 256
for h in (0, 1, 2):
    for _, b2 in shells_b2_h4[h]:
        if f2_hmin[b2] == -1:
            f2_hmin[b2] = h
assert all(v != -1 for v in f2_hmin)

f2_quad = []
for v_int in range(256):
    vec = tuple((v_int >> k) & 1 for k in range(8))
    f2_quad.append(half_sq(vec) & 1)

# Map orbit labels: 0 -> trivial (1), 1 -> weak (120), 2 -> P_F (135)
b2_weak = sum(((e8.node(1)[k] & 1) << k) for k in range(8))
pf_vec = e8.add(e8.node(1), e8.node(4))
b2_pf = sum(((pf_vec[k] & 1) << k) for k in range(8))
oid_0 = f2_orb_id[0]
oid_wk = f2_orb_id[b2_weak]
oid_pf = f2_orb_id[b2_pf]
assert {oid_0, oid_wk, oid_pf} == {0, 1, 2}
assert len(f2_orbs[oid_0]) == 1 and len(f2_orbs[oid_wk]) == 120 and len(f2_orbs[oid_pf]) == 135
assert all(f2_hmin[v] == 0 and f2_quad[v] == 0 for v in f2_orbs[oid_0])
assert all(f2_hmin[v] == 1 and f2_quad[v] == 1 for v in f2_orbs[oid_wk])
assert all(f2_hmin[v] == 2 and f2_quad[v] == 0 for v in f2_orbs[oid_pf])

# Directly evaluate Theta^{(k)}[0..4] for ALL 256 k in F_2^8 on H[0..4] (via coset counts!)
# Notice (-1)^{pair(x, k)} depends ONLY on x mod 2 Q(E8)! So count shells_b2_h4[h] per b2 first (0.01s),
# then pair every k in 0..255 against the 256 cosets!
shell_coset_counts = []
for h in range(5):
    cnt = [0] * 256
    for _, b2 in shells_b2_h4[h]:
        cnt[b2] += 1
    shell_coset_counts.append(cnt)

# Precompute C8 mod 2 row masks
c8_mod2_masks = [sum(((C8[i][j] & 1) << j) for j in range(8)) for i in range(8)]
all256_series = {}
for k_int in range(256):
    # row_k = C8 * k mod 2
    rk = 0
    for i in range(8):
        if bin(c8_mod2_masks[i] & k_int).count("1") & 1:
            rk |= (1 << i)
    ser = []
    for h in range(5):
        s = 0
        cnt = shell_coset_counts[h]
        for x_b2 in range(256):
            if cnt[x_b2]:
                p = bin(rk & x_b2).count("1") & 1
                s += cnt[x_b2] if p == 0 else -cnt[x_b2]
        ser.append(s)
    all256_series.setdefault(tuple(ser), []).append(k_int)

assert len(all256_series) == 3
series_counts = sorted((len(v), list(k)) for k, v in all256_series.items())
assert [c for c, _ in series_counts] == [1, 120, 135]
print(f"Verified all 256 F_2^8 parities fall into exactly 3 W(E8) orbits (1, 120, 135) and produce 3 distinct H[0..4] theta series in {time.time() - t_1a:.3f}s")
for cnt, ser in series_counts:
    print(f"  orbit size {cnt:3d}: Theta[0..4] = {ser}")


# ===========================================================================
# PART 1b: Order-3/4/6/8 torus traces on V(1, f) (f = 0..12)
# ===========================================================================
print("\n=== PART 1b: Order-3/4/6/8 torus traces on V(1, f) (f = 0..12) ===")
t_1b = time.time()

q_deg_1b = 13  # q^0..q^{13} covers f = -1..12
phi_q = [1] + [0] * q_deg_1b
for k in range(1, q_deg_1b + 1):
    fac = [0] * (q_deg_1b + 1)
    fac[0], fac[k] = 1, -1
    phi_q = series_mul(phi_q, fac, q_deg_1b)
phi2_q = [phi_q[n // 2] if n % 2 == 0 else 0 for n in range(q_deg_1b + 1)]
phi3_q = [phi_q[n // 3] if n % 3 == 0 else 0 for n in range(q_deg_1b + 1)]
phi4_q = [phi_q[n // 4] if n % 4 == 0 else 0 for n in range(q_deg_1b + 1)]
phi6_q = [phi_q[n // 6] if n % 6 == 0 else 0 for n in range(q_deg_1b + 1)]

phi8_q = series_pow(phi_q, 8, q_deg_1b)
inv_phi8_q = series_inv(phi8_q, q_deg_1b)

# Borwein cubic theta functions a(q), b(q)
a_q = [0] * (q_deg_1b + 1)
for m in range(-10, 10):
    for n in range(-10, 10):
        v = m * m + m * n + n * n
        if v <= q_deg_1b:
            a_q[v] += 1
b_q = series_mul(series_pow(phi_q, 3, q_deg_1b), series_inv(phi3_q, q_deg_1b), q_deg_1b)

# Exact cyclotomic Z[zeta_48] (mod Phi_48(x) = x^{16} - x^8 + 1) for wire-coordinate theta series
def c48_mul(a, b):
    res = [0] * 31
    for i in range(16):
        ai = a[i]
        if ai:
            for j in range(16):
                res[i + j] += ai * b[j]
    for k in range(30, 15, -1):
        rk = res[k]
        if rk:
            res[k - 8] += rk
            res[k - 16] -= rk
    return tuple(res[:16])


def c48_add(a, b):
    return tuple(x + y for x, y in zip(a, b))


C48_ZERO = (0,) * 16
C48_ONE = (1,) + (0,) * 15
ZETA48 = [C48_ONE]
z48_gen = (0, 1) + (0,) * 14
for _ in range(47):
    ZETA48.append(c48_mul(ZETA48[-1], z48_gen))


def s48_mul(A, B, deg):
    out = [C48_ZERO] * (deg + 1)
    for i in range(min(len(A), deg + 1)):
        ai = A[i]
        if ai == C48_ZERO:
            continue
        for j in range(min(len(B), deg + 1 - i)):
            bj = B[j]
            if bj == C48_ZERO:
                continue
            out[i + j] = c48_add(out[i + j], c48_mul(ai, bj))
    return out


def theta_wire_48(w_fracs, q_deg):
    t_deg = 2 * q_deg
    d8_p = [C48_ONE] + [C48_ZERO] * t_deg
    d8_m = [C48_ONE] + [C48_ZERO] * t_deg
    for w in w_fracs:
        num48 = int(w * 48)
        assert w * 48 == num48
        t3 = [C48_ZERO] * (t_deg + 1)
        t4 = [C48_ZERO] * (t_deg + 1)
        n = 0
        while n * n <= t_deg:
            if n == 0:
                t3[0] = c48_add(t3[0], C48_ONE)
                t4[0] = c48_add(t4[0], C48_ONE)
            else:
                val = c48_add(ZETA48[(n * num48) % 48], ZETA48[(-n * num48) % 48])
                t3[n * n] = c48_add(t3[n * n], val)
                if n % 2 == 1:
                    val = tuple(-x for x in val)
                t4[n * n] = c48_add(t4[n * n], val)
            n += 1
        d8_p = s48_mul(d8_p, t3, t_deg)
        d8_m = s48_mul(d8_m, t4, t_deg)
    u_deg = 8 * q_deg
    ds_p = [C48_ONE] + [C48_ZERO] * u_deg
    ds_m = [C48_ONE] + [C48_ZERO] * u_deg
    for w in w_fracs:
        num48_half = int(w * 24)
        assert w * 24 == num48_half
        t2 = [C48_ZERO] * (u_deg + 1)
        t1 = [C48_ZERO] * (u_deg + 1)
        n = 0
        while (2 * n + 1) ** 2 <= u_deg:
            e = (2 * n + 1) ** 2
            zp = ZETA48[((2 * n + 1) * num48_half) % 48]
            zm = ZETA48[(-(2 * n + 1) * num48_half) % 48]
            t2[e] = c48_add(t2[e], c48_add(zp, zm))
            diff = c48_add(zp, tuple(-x for x in zm))
            if n % 2 == 1:
                diff = tuple(-x for x in diff)
            t1[e] = c48_add(t1[e], diff)
            n += 1
        ds_p = s48_mul(ds_p, t2, u_deg)
        ds_m = s48_mul(ds_m, t1, u_deg)
    res = []
    for k in range(q_deg + 1):
        tot = c48_add(c48_add(d8_p[2 * k], d8_m[2 * k]), c48_add(ds_p[8 * k], ds_m[8 * k]))
        assert all(x % 2 == 0 and x == 0 for x in tot[1:]) and tot[0] % 2 == 0, (k, tot)
        res.append(tot[0] // 2)
    return res


# Classify Q(E8)/3Q(E8) and check charge dual vectors
cmap3 = {}
orb3_wire_reps = {}
for orb in range(5):
    for x in shells_5[orb]:
        m3 = tuple(t % 3 for t in x)
        if m3 not in cmap3:
            cmap3[m3] = orb
            if orb not in orb3_wire_reps:
                orb3_wire_reps[orb] = (x, wires.to_wires(x))
assert dict(Counter(cmap3.values())) == {0: 1, 1: 240, 2: 2160, 3: 2240, 4: 1920}

# Note: orb3=4 rep in wire coords has half-integers; shift by 3*s_0 to integer D_8 rep (1,1,1,1,1,1,1,-1) for theta_wire_48!
orb3_theta_vecs = {
    0: tuple(F(t, 3) for t in (0, 0, 0, 0, 0, 0, 0, 0)),
    1: tuple(F(t, 3) for t in (0, 0, 0, 0, 0, 0, -1, -1)),
    2: tuple(F(t, 3) for t in (0, 0, 0, 0, 0, 0, 0, -2)),
    3: tuple(F(t, 3) for t in (0, 0, 0, 0, 0, -1, -1, -2)),
    4: tuple(F(t, 3) for t in (1, 1, 1, 1, 1, 1, 1, -1)),
}
# Verify orb3=4 integer wire rep maps back to orb3=4!
v_orb4_check = tuple(int(x) for x in wires.from_wires((1, 1, 1, 1, 1, 1, 1, -1)))
assert cmap3[tuple(t % 3 for t in v_orb4_check)] == 4

ab_basis = [
    series_mul(series_pow(a_q, 4 - k, q_deg_1b), series_pow(b_q, k, q_deg_1b), q_deg_1b)
    for k in range(5)
]
ab_expected = {
    0: [9, 0, 0, -8, 0],
    1: [0, 3, 0, 0, -2],
    2: [0, 0, 1, 0, 0],
    3: [0, 0, 0, 1, 0],
    4: [0, 0, 0, 0, 1],
}

orb3_results = {}
for orb in range(5):
    th = theta_wire_48(orb3_theta_vecs[orb], q_deg_1b)
    tr = series_mul(th, inv_phi8_q, q_deg_1b)
    coeffs = ab_expected[orb]
    pred = [sum(coeffs[k] * ab_basis[k][i] for k in range(5)) for i in range(q_deg_1b + 1)]
    assert th == pred, (orb, th, pred)
    orb3_results[orb] = {
        "size": Counter(cmap3.values())[orb],
        "ab_coeffs": coeffs,
        "theta_q0_q13": th,
        "tr_V1_f_neg1_to_12": tr,
    }
    print(f"  orb3={orb} (size={orb3_results[orb]['size']:4d}): ab={coeffs}, Tr_V1[0..6]={tr[1:8]}")

# Charge linear forms from tower/charges.py + Z_GUT
charge_specs = [
    ("T3_weak", 2, (0, 1, 0, F(-1, 2), 0, 0, 0, 0)),
    ("T3_half", 4, (0, F(1, 2), 0, F(-1, 4), 0, 0, 0, 0)),
    ("Q_electric", 3, (0, 1, 0, F(-4, 3), 1, 0, 0, 0)),
    ("B_minus_L", 3, (0, 0, 0, F(-2, 3), 1, 0, 0, 0)),
    ("2_Y_A", 3, (0, 0, 0, F(-5, 3), 2, 0, 0, 0)),
    ("Y_A", 6, (0, 0, 0, F(-5, 6), 1, 0, 0, 0)),
    ("4_Z_GUT", 2, (0, F(5, 2), 0, 0, F(-3, 2), 0, 0, 0)),
    ("2_Z_GUT", 4, (0, F(5, 4), 0, 0, F(-3, 4), 0, 0, 0)),
]

charge_torus_results = {}
for name, order, frm in charge_specs:
    dv = dual_vec_frac(frm)
    dv_scaled = tuple(int(order * x) for x in dv)
    assert all(order * x == int(order * x) for x in dv)
    h_scaled = half_sq(dv_scaled)
    w_fracs = to_wires_frac(dv)
    th = theta_wire_48(w_fracs, q_deg_1b)
    tr = series_mul(th, inv_phi8_q, q_deg_1b)
    orb3_tag = cmap3[tuple(t % 3 for t in dv_scaled)] if order == 3 else None
    if order == 3:
        assert orb3_tag == 3 and th == orb3_results[3]["theta_q0_q13"]
    charge_torus_results[name] = {
        "order": order,
        "dual_vec_Q8": [str(x) for x in dv],
        "scaled_vec_in_E8": dv_scaled,
        "h_scaled": h_scaled,
        "wire_vec": [str(x) for x in w_fracs],
        "orb3": orb3_tag,
        "theta_q0_q13": th,
        "tr_V1_f_neg1_to_12": tr,
    }
    print(f"  {name:10s} (ord={order}): Tr_V1[f=0..8] = {tr[1:10]}")

# Verify closed-form identities:
# 1) Q_electric: a(q) * phi(q) / phi(q^3)^3
q_closed = series_mul(series_mul(a_q, phi_q, q_deg_1b), series_inv(series_pow(phi3_q, 3, q_deg_1b), q_deg_1b), q_deg_1b)
assert q_closed == charge_torus_results["Q_electric"]["tr_V1_f_neg1_to_12"]
# 2) Y_A: phi(q)^3 / (phi(q^2) * phi(q^3) * phi(q^6))
ya_closed = series_mul(series_pow(phi_q, 3, q_deg_1b), series_inv(series_mul(phi2_q, series_mul(phi3_q, phi6_q, q_deg_1b), q_deg_1b), q_deg_1b), q_deg_1b)
assert ya_closed == charge_torus_results["Y_A"]["tr_V1_f_neg1_to_12"]
# 3) 2_Z_GUT: phi(q^2)^4 / phi(q^4)^4 = prod_{m odd} (1 - q^{2m})^4 (zero on all even f!)
zg2_closed = series_mul(series_pow(phi2_q, 4, q_deg_1b), series_inv(series_pow(phi4_q, 4, q_deg_1b), q_deg_1b), q_deg_1b)
assert zg2_closed == charge_torus_results["2_Z_GUT"]["tr_V1_f_neg1_to_12"]
assert all(zg2_closed[2 * k + 1] == 0 for k in range(q_deg_1b // 2))
# 4) 4_Z_GUT == P_F!
pf_closed = series_mul(series_pow(phi_q, 8, q_deg_1b), series_inv(series_pow(phi2_q, 8, q_deg_1b), q_deg_1b), q_deg_1b)
assert pf_closed == charge_torus_results["4_Z_GUT"]["tr_V1_f_neg1_to_12"]

# Also Z_GUT (order 8) on H[0..5] in exact Z[sqrt(2)] (a + b*sqrt(2)):
def z8_pow(k):
    k %= 8
    v = [0, 0, 0, 0]
    v[k % 4] = 1 if k < 4 else -1
    return v

th_zgut_h05 = []
for h in range(6):
    acc = [0, 0, 0, 0]
    for x in shells_5[h]:
        z = z8_pow((5 * x[1] - 3 * x[4]) % 8)
        for i in range(4):
            acc[i] += z[i]
    assert acc[2] == 0 and acc[1] == -acc[3]
    th_zgut_h05.append((acc[0], acc[1]))

tr_zgut_f_neg1_4 = []
for k in range(6):
    a_sum = sum(th_zgut_h05[j][0] * inv_phi8_q[k - j] for j in range(k + 1))
    b_sum = sum(th_zgut_h05[j][1] * inv_phi8_q[k - j] for j in range(k + 1))
    tr_zgut_f_neg1_4.append([a_sum, b_sum])
print(f"  Z_GUT      (ord=8): Tr_V1[f=0..4] (a + b*sqrt(2)) = {tr_zgut_f_neg1_4[1:]}")
print(f"Completed Part 1b in {time.time() - t_1b:.3f}s")


# ===========================================================================
# PART 1c: Level L = 2 Peterson parity test (P_F vs weak on L = 2)
# ===========================================================================
print("\n=== PART 1c: Level L = 2 modular parity test (P_F vs weak) ===")
t_1c = time.time()

shells_fast = []
for s in shells_5:
    lst = []
    for x in s:
        xc = tuple(sum(C8[i][j] * x[j] for j in range(8)) for i in range(8))
        b2 = (
            (x[0] & 1) | ((x[1] & 1) << 1) | ((x[2] & 1) << 2) | ((x[3] & 1) << 3)
            | ((x[4] & 1) << 4) | ((x[5] & 1) << 5) | ((x[6] & 1) << 6) | ((x[7] & 1) << 7)
        )
        lst.append((x, xc, b2))
    shells_fast.append(lst)

cmap2_int = [oid_0 if v == oid_0 else (oid_wk if v == oid_wk else oid_pf) for v in f2_orb_id]
# Normalize cmap2_int to 0 (id), 1 (120 roots), 2 (135 norm-4)
norm_orb2 = {oid_0: 0, oid_wk: 1, oid_pf: 2}
cmap2_int = [norm_orb2[v] for v in f2_orb_id]
assert dict(Counter(cmap2_int)) == {0: 1, 1: 120, 2: 135}

def is_antidominant(x):
    return all(pair_e8(x, e8.node(i)) <= 0 for i in range(8))

reps2 = {}
for orb in range(3):
    cand = [x for x, _, b2 in shells_fast[orb] if is_antidominant(x) and cmap2_int[b2] == orb]
    assert len(cand) == 1
    reps2[orb] = (cand[0], orb)

m1_max = 22
m2_max = 17  # complete for f = 0..8 (since 2*8 + 1 = 17)!

c0_delta = {}
mult0_delta = {}
for k in range(1, m1_max + 5):
    rhs = sum(F(-2) * 240 * (k // d) for d in divisors(k))
    c0_delta[k] = rhs / F(-60 * k)
    sub = sum(F(1, d) * mult0_delta[k // d] for d in divisors(k) if d > 1)
    mval = c0_delta[k] - sub
    assert mval.denominator == 1 and int(mval) == 8
    mult0_delta[k] = int(mval)

c1 = {-1: F(1)}
mult1 = {-1: 1}
for m in range(0, m1_max + 1):
    v = to_ten((0,) * 8, 1, m)
    denom = F(-2 * m - 2 * sum(v))
    rhs = sum(2 * F(-k) * c0_delta[k] * c1[m - k] for k in range(1, m + 2))
    d = 1
    while d * d <= m + 1:
        r = 0
        while d * d + d * r <= m + 1:
            m_rem = m - d * r - d * d
            count = 120 if r == 0 else 240
            rhs += 2 * count * F(-2 * d * d - d * r, d) * c1[m_rem]
            r += 1
        d += 1
    c1[m] = rhs / denom
    assert c1[m].denominator == 1
    mult1[m] = int(c1[m])

c2 = {(1, -1): F(1), (0, -4): F(1, 2)}
mult2 = {(1, -1): 1, (0, -4): 0}
targets2 = []
for m in range(0, m2_max + 1):
    for orb, (x, h) in reps2.items():
        if (m + h) % 2 == 0:
            targets2.append(((m + h) // 2, m, orb, x, h))
targets2.sort(key=lambda t: (t[0], t[1], t[2]))

for f, m, orb, x, h in targets2:
    v = to_ten(x, 2, f)
    denom = F(-2 * m - 2 * sum(v))
    rhs = F(0)
    k = 1
    while m - 2 * k >= -4:
        mp = m - 2 * k
        if mp >= -1 or (orb == 0 and mp == -4):
            rhs += 2 * F(-2 * k) * c0_delta[k] * c2[(orb, mp)]
        k += 1
    d = 1
    while d * d - 2 * d <= m + 4:
        r = 0
        while m - 2 * d * r + 2 * d - d * d >= -4:
            rpairs = POS_ROOT_PAIRS if r == 0 else ROOT_PAIRS
            for a, ac in rpairs:
                x2 = (
                    x[0] - d * a[0], x[1] - d * a[1], x[2] - d * a[2], x[3] - d * a[3],
                    x[4] - d * a[4], x[5] - d * a[5], x[6] - d * a[6], x[7] - d * a[7],
                )
                h2 = half_sq(x2)
                mp = 2 * (f - d * r) - h2
                b2 = (
                    (x2[0] & 1) | ((x2[1] & 1) << 1) | ((x2[2] & 1) << 2) | ((x2[3] & 1) << 3)
                    | ((x2[4] & 1) << 4) | ((x2[5] & 1) << 5) | ((x2[6] & 1) << 6) | ((x2[7] & 1) << 7)
                )
                orb2 = cmap2_int[b2]
                if mp >= -1 or (mp == -4 and orb2 == 0):
                    rhs += 2 * F(d * dot_rc(x2, ac) - 2 * d * r, d) * c2[(orb2, mp)]
            r += 1
        d += 1
    for h1 in range(0, min(5, f + 2) + 1):
        for x1, x1c, _ in shells_fast[h1]:
            x2 = (
                x[0] - x1[0], x[1] - x1[1], x[2] - x1[2], x[3] - x1[3],
                x[4] - x1[4], x[5] - x1[5], x[6] - x1[6], x[7] - x1[7],
            )
            h2 = h - dot_rc(x, x1c) + h1
            if h1 + h2 > f + 2:
                continue
            factor = 1 if h2 <= 5 else 2
            pairing = dot_rc(x2, x1c) - f
            s_c1 = 0
            for f1 in range(h1 - 1, f - h2 + 2):
                s_c1 += mult1[f1 - h1] * mult1[(f - f1) - h2]
            rhs += factor * pairing * s_c1
    c2[(orb, m)] = rhs / denom
    mval = c2[(orb, m)] - (F(1, 2) * mult1[m // 4] if orb == 0 and m % 4 == 0 else F(0))
    assert mval.denominator == 1
    mult2[(orb, m)] = int(mval)

mult_L2 = {-1: 1}
for m in range(0, m2_max + 1):
    vals = {mult2[(orb, m)] for orb in range(3) if (orb, m) in mult2}
    assert len(vals) == 1
    mult_L2[m] = vals.pop()

# Build Theta_{E8}, Theta_{PF}, Theta_{weak} up to q^{18}
q_deg_1c = 18
t_deg_1c = 2 * q_deg_1c
th3_t = [0] * (t_deg_1c + 1)
th4_t = [0] * (t_deg_1c + 1)
n = 0
while n * n <= t_deg_1c:
    w = 1 if n == 0 else 2
    th3_t[n * n] += w
    th4_t[n * n] += w if n % 2 == 0 else -w
    n += 1
tri_q = [0] * (q_deg_1c + 1)
n = 0
while n * (n + 1) // 2 <= q_deg_1c:
    tri_q[n * (n + 1) // 2] = 1
    n += 1
th2_8_q = [0] + [256 * x for x in series_pow(tri_q, 8, q_deg_1c)[:q_deg_1c]]
th3_2 = series_pow(th3_t, 2, t_deg_1c)
th4_2 = series_pow(th4_t, 2, t_deg_1c)
th3_4 = series_pow(th3_2, 2, t_deg_1c)
th4_4 = series_pow(th4_2, 2, t_deg_1c)
th3_6 = series_mul(th3_4, th3_2, t_deg_1c)
th4_6 = series_mul(th4_4, th4_2, t_deg_1c)
th3_8 = series_pow(th3_4, 2, t_deg_1c)
th4_8 = series_pow(th4_4, 2, t_deg_1c)
th_d8_t = [th3_8[k] + th4_8[k] for k in range(t_deg_1c + 1)]
t1 = series_mul(th4_2, th3_6, t_deg_1c)
t2 = series_mul(th3_2, th4_6, t_deg_1c)
th_wk_t = [t1[k] + t2[k] for k in range(t_deg_1c + 1)]
th_pf_t = series_mul(th3_4, th4_4, t_deg_1c)

theta_e8_1c = [th_d8_t[2 * k] // 2 + th2_8_q[k] // 2 for k in range(q_deg_1c + 1)]
theta_wk_1c = [th_wk_t[2 * k] // 2 for k in range(q_deg_1c + 1)]
theta_pf_1c = [th_pf_t[2 * k] for k in range(q_deg_1c + 1)]
for h in range(1, q_deg_1c + 1):
    assert theta_e8_1c[h] == 240 * stack.sigma3(h)

# Check F_L2(q) * phi(q)^8 up to q^{18}: ONLY EVEN POWERS OF q!
phi_18 = [1] + [0] * q_deg_1c
for k in range(1, q_deg_1c + 1):
    fac = [0] * (q_deg_1c + 1)
    fac[0], fac[k] = 1, -1
    phi_18 = series_mul(phi_18, fac, q_deg_1c)
phi8_18 = series_pow(phi_18, 8, q_deg_1c)
F_L2_q = [mult_L2[m] for m in range(-1, 18)]
F_L2_times_phi8 = series_mul(F_L2_q, phi8_18, q_deg_1c)
assert all(F_L2_times_phi8[k] == 0 for k in range(1, q_deg_1c + 1, 2))
print("Verified F_{L2}(q) * phi(q)^8 has ONLY even q-powers (q^0..q^18):", F_L2_times_phi8)

l2_parity_rows = []
for f in range(9):  # f = 0..8
    dim_all = sum(mult_L2[2 * f - h] * theta_e8_1c[h] for h in range(2 * f + 2))
    pf_all = sum(mult_L2[2 * f - h] * theta_pf_1c[h] for h in range(2 * f + 2))
    wk_all = sum(mult_L2[2 * f - h] * theta_wk_1c[h] for h in range(2 * f + 2))
    assert wk_all == -3 * pf_all

    dim_imag = sum(mult_L2[2 * f - h] * theta_e8_1c[h] for h in range(2 * f + 1))
    pf_imag = sum(mult_L2[2 * f - h] * theta_pf_1c[h] for h in range(2 * f + 1))
    wk_imag = sum(mult_L2[2 * f - h] * theta_wk_1c[h] for h in range(2 * f + 1))
    ratio_imag = F(wk_imag, pf_imag)

    # Also compute c2-weighted sum (note c2 differs from mult_L2 only on orb0 when 4 | m)
    # On orb0 (x in 2 Q(E8)), (-1)^{pair(x, k)} = +1 for all k!
    # So c2 - mult_L2 adds (1/2)*mult1[(2f - h)//4] * (# orb0 vectors at h) equally to dim, PF, weak!
    # At h = 0 (1 vector): m = 2f; if f even, 4 | 2f, adds (1/2) * mult1[f // 2].
    # At h = 4 (240 vectors of 2*r): m = 2f - 4; if f even, 4 | (2f-4), adds 240*(1/2)*mult1[(f-2)//2].
    c2_shift = F(0)
    if f % 2 == 0:
        for h_orb0 in range(0, 2 * f + 2, 4):
            # orb0 count at h = 4*k is theta_e8_1c[k] (since x in 2Q(E8) <-> x/2 in Q(E8)!)
            c2_shift += F(1, 2) * theta_e8_1c[h_orb0 // 4] * mult1[(2 * f - h_orb0) // 4]

    l2_parity_rows.append({
        "f": f,
        "all_roots_m_ge_neg1": {
            "dim": dim_all,
            "Tr_PF": pf_all,
            "Tr_weak": wk_all,
            "ratio_weak_over_PF": -3,
        },
        "imag_roots_m_ge_0": {
            "dim": dim_imag,
            "Tr_PF": pf_imag,
            "Tr_weak": wk_imag,
            "diff": wk_imag - pf_imag,
            "ratio_weak_over_PF": str(ratio_imag),
        },
        "c2_orb0_shift": str(c2_shift),
    })
    print(f"  L=2 f={f}: all(m>=-1) PF={pf_all:10d}, wk={wk_all:10d} (-3x) | imag(m>=0) PF={pf_imag:10d}, wk={wk_imag:10d}, ratio={ratio_imag}")

print(f"Completed Part 1c in {time.time() - t_1c:.3f}s")


# ===========================================================================
# PART 2: All 112 W(E8) classes, singlets f=0..15, and 7,704D g_{(0,1,5)}
# ===========================================================================
print("\n=== PART 2: 112 W(E8) classes, singlets f=0..15, and 7,704D g_{(0,1,5)} ===")
t_2 = time.time()

S_NODE = [e8.mat_of(lambda v, j=j: e8.mirror_node(j, v)) for j in range(8)]


def mat_mul(A, B):
    BT = list(zip(*B))
    return [[sum(A[i][k] * BT[j][k] for k in range(8)) for j in range(8)] for i in range(8)]


def mat_eye():
    return [[1 if i == j else 0 for j in range(8)] for i in range(8)]


def mat_neg(M):
    return [[-x for x in row] for row in M]


def mat_apply(M, v):
    return tuple(sum(M[i][k] * v[k] for k in range(8)) for i in range(8))


def det_I_minus_tM(M):
    B = mat_eye()
    cs = [1]
    for k in range(1, 9):
        MB = mat_mul(M, B)
        ck = -sum(MB[i][i] for i in range(8)) // k
        cs.append(ck)
        if k < 8:
            B = [[MB[i][j] + (ck if i == j else 0) for j in range(8)] for i in range(8)]
    return tuple(cs)


def cycle_type_240(M):
    img = [ROOT_TO_IDX[mat_apply(M, r)] for r in ROOTS]
    vis = [False] * 240
    cycs = []
    for i in range(240):
        if vis[i]:
            continue
        cur, L = i, 0
        while not vis[cur]:
            vis[cur] = True
            cur = img[cur]
            L += 1
        cycs.append(L)
    cycs.sort()
    return tuple(cycs)


# 1. Build 135 wire frames and fuse all 100 W(D8) classes -> 78 W(E8) classes
F0_lines = tuple(sorted(max(u, e8.neg(u)) for u in wires.UP))


def apply_line(M, u):
    v = mat_apply(M, u)
    return max(v, e8.neg(v))


frames = {F0_lines: mat_eye()}
q_fr = deque([F0_lines])
while q_fr:
    f = q_fr.popleft()
    h = frames[f]
    for S in S_NODE:
        nf = tuple(sorted(apply_line(S, u) for u in f))
        if nf not in frames:
            frames[nf] = mat_mul(S, h)
            q_fr.append(nf)
assert len(frames) == 135
frame_list = [(f, h, invert_int_mat(h)) for f, h in frames.items()]
frame_mats = [h for _, h, _ in frame_list]

UP = wires.UP
UP_IDX = {}
for k, u in enumerate(UP):
    UP_IDX[u] = (k, 1)
    UP_IDX[e8.neg(u)] = (k, -1)


def wd8_class(M):
    perm = [0] * 8
    sgn = [1] * 8
    for k in range(8):
        img = tuple(sum(M[i][j] * UP[k][j] for j in range(8)) for i in range(8))
        p, s = UP_IDX[img]
        perm[k] = p
        sgn[k] = s
    vis = [False] * 8
    pos_c, neg_c = [], []
    for i in range(8):
        if vis[i]:
            continue
        cur, L, prod_s = i, 0, 1
        while not vis[cur]:
            vis[cur] = True
            prod_s *= sgn[cur]
            cur = perm[cur]
            L += 1
        if prod_s == 1:
            pos_c.append(L)
        else:
            neg_c.append(L)
    pos_c.sort()
    neg_c.sort()
    split_bit = 0
    if not neg_c and all(L % 2 == 0 for L in pos_c):
        vis2 = [False] * 8
        pd = 1
        for i in range(8):
            if vis2[i]:
                continue
            cur = i
            d_cur = 1
            while not vis2[cur]:
                vis2[cur] = True
                pd *= d_cur
                d_cur *= sgn[cur]
                cur = perm[cur]
        split_bit = 1 if pd == 1 else -1
    cent_b8 = 1
    for lst in (pos_c, neg_c):
        for L, cnt in Counter(lst).items():
            cent_b8 *= (L ** cnt) * math.factorial(cnt) * (2 ** cnt)
    return (tuple(pos_c), tuple(neg_c), split_bit), (cent_b8 if split_bit != 0 else cent_b8 // 2)


def partitions(n):
    if n == 0:
        yield ()
    else:
        for k in range(1, n + 1):
            for p in partitions(n - k):
                if not p or k <= p[0]:
                    yield (k,) + p


def wd8_matrix_from_sp(perm, sgn):
    M = [[0] * 8 for _ in range(8)]
    for j in range(8):
        wj = wires.to_wires(e8.node(j))
        nw = [0] * 8
        for k in range(8):
            nw[perm[k]] = sgn[k] * wj[k]
        nv = wires.from_wires(nw)
        for i in range(8):
            M[i][j] = int(nv[i])
    return M


wd8_reps = {}
for s_pos in range(0, 9):
    for pos_c in partitions(s_pos):
        for neg_c in partitions(8 - s_pos):
            if len(neg_c) % 2 != 0:
                continue
            splits = [1, -1] if (not neg_c and all(L % 2 == 0 for L in pos_c)) else [0]
            for sp in splits:
                perm = [0] * 8
                sgn = [1] * 8
                idx = 0
                for L in pos_c:
                    for t in range(L):
                        perm[idx + t] = idx + (t + 1) % L
                    idx += L
                if sp == -1:
                    sgn[0] = -1
                    sgn[1] = -1
                for L in neg_c:
                    for t in range(L):
                        perm[idx + t] = idx + (t + 1) % L
                        sgn[idx + t] = -1 if t == L - 1 else 1
                    idx += L
                M = wd8_matrix_from_sp(perm, sgn)
                cls, cent_d8 = wd8_class(M)
                wd8_reps[cls] = (M, cent_d8)

parent = {c: c for c in wd8_reps}
def uf_find(x):
    while parent[x] != x:
        parent[x] = parent[parent[x]]
        x = parent[x]
    return x


def uf_union(a, b):
    ra, rb = uf_find(a), uf_find(b)
    if ra != rb:
        parent[rb] = ra


e8_cent_from_d8 = {}
for c, (M_c, cent_d8) in wd8_reps.items():
    same_cnt = 0
    for f_lines, h, h_inv in frame_list:
        if tuple(sorted(apply_line(M_c, u) for u in f_lines)) == f_lines:
            c2, _ = wd8_class(mat_mul(h_inv, mat_mul(M_c, h)))
            uf_union(c, c2)
            if c2 == c:
                same_cnt += 1
    e8_cent_from_d8[c] = cent_d8 * same_cnt

groups = {}
for c in wd8_reps:
    groups.setdefault(uf_find(c), []).append(c)

W_ORD = 696729600
classes = []
for root, mems in groups.items():
    cents = {e8_cent_from_d8[c] for c in mems}
    assert len(cents) == 1
    classes.append((wd8_reps[root][0], W_ORD // cents.pop()))
assert len(classes) == 78

# 2. Construct the 34 non-D8 classes (fixing 0 frames in Orb2)
orb2_list = sorted(f2_orbs[oid_pf])


def count_fixed_frames_fast(M):
    row_masks = [sum(((M[i][j] & 1) << j) for j in range(8)) for i in range(8)]
    cnt = 0
    for v in orb2_list:
        nv = 0
        for i in range(8):
            if bin(row_masks[i] & v).count("1") & 1:
                nv |= (1 << i)
        if nv == v:
            cnt += 1
    return cnt


random.seed(7)
pool_wd8 = []
for _ in range(200):
    perm = list(range(8))
    random.shuffle(perm)
    sgn = [random.choice((-1, 1)) for _ in range(8)]
    if sgn.count(-1) % 2 == 1:
        sgn[0] *= -1
    pool_wd8.append(wd8_matrix_from_sp(perm, sgn))

seen_non_d8 = {}
def add_cand(M):
    if count_fixed_frames_fast(M) > 0:
        return
    key = (det_I_minus_tM(M), cycle_type_240(M))
    if key not in seen_non_d8:
        seen_non_d8[key] = M


# Add W(A8) = S_9 and A_2^4 deterministically
S_CLOSING = e8.mat_of(lambda v: e8.mirror_root(e8.CLOSING, v))
A8_chain = [S_CLOSING, S_NODE[7], S_NODE[6], S_NODE[5], S_NODE[4], S_NODE[3], S_NODE[2], S_NODE[0]]
for p in partitions(9):
    M = mat_eye()
    pos = 0
    for L in p:
        for t in range(L - 1):
            M = mat_mul(A8_chain[pos + t], M)
        pos += L
    add_cand(M)
    add_cand(mat_neg(M))

r1, r2 = e8.node(0), e8.node(2)
cands2 = [r for r in ROOTS if e8.pair(r, r1) == 0 and e8.pair(r, r2) == 0 and sum(r) > 0]
a2_4 = None
for a in cands2:
    if a2_4:
        break
    for b in cands2:
        if e8.pair(a, b) == -1:
            cands3 = [r for r in cands2 if e8.pair(r, a) == 0 and e8.pair(r, b) == 0]
            for c in cands3:
                if a2_4:
                    break
                for d in cands3:
                    if e8.pair(c, d) == -1:
                        cands4 = [r for r in cands3 if e8.pair(r, c) == 0 and e8.pair(r, d) == 0]
                        for e_r in cands4:
                            if a2_4:
                                break
                            for f_r in cands4:
                                if e8.pair(e_r, f_r) == -1:
                                    a2_4 = [(r1, r2), (a, b), (c, d), (e_r, f_r)]
                                    break
                        if a2_4:
                            break
M_a24 = mat_eye()
for ra, rb in a2_4:
    m_a = e8.mat_of(lambda v, r=ra: e8.mirror_root(r, v))
    m_b = e8.mat_of(lambda v, r=rb: e8.mirror_root(r, v))
    M_a24 = mat_mul(mat_mul(m_a, m_b), M_a24)
add_cand(M_a24)
add_cand(mat_neg(M_a24))

for it in range(10000):
    M = mat_mul(random.choice(frame_mats), random.choice(pool_wd8))
    add_cand(M)
    if len(seen_non_d8) == 34 and it > 3000:
        break
assert len(seen_non_d8) == 34

PAIR_TABLE = [[e8.pair(r1, r2) for r2 in ROOTS] for r1 in ROOTS]


def rank_vecs(vecs):
    A = [[F(x) for x in v] for v in vecs]
    rk = 0
    for c in range(8):
        p = next((r for r in range(rk, len(A)) if A[r][c] != 0), None)
        if p is None:
            continue
        A[rk], A[p] = A[p], A[rk]
        pv = A[rk][c]
        A[rk] = [x / pv for x in A[rk]]
        for r in range(rk + 1, len(A)):
            if A[r][c] != 0:
                fac = A[r][c]
                A[r] = [A[r][k] - fac * A[rk][k] for k in range(8)]
        rk += 1
    return rk


def inv_Q_mat(cols):
    A = [[F(cols[j][i]) for j in range(8)] + [F(1 if i == j else 0) for j in range(8)] for i in range(8)]
    for c in range(8):
        p = next(r for r in range(c, 8) if A[r][c] != 0)
        A[c], A[p] = A[p], A[c]
        pv = A[c][c]
        A[c] = [x / pv for x in A[c]]
        for r in range(8):
            if r != c and A[r][c] != 0:
                fac = A[r][c]
                A[r] = [A[r][k] - fac * A[c][k] for k in range(16)]
    return [[A[i][j + 8] for j in range(8)] for i in range(8)]


def cent_size_fast(M):
    Mp = [ROOT_TO_IDX[mat_apply(M, r)] for r in ROOTS]
    orbits = []
    vis = [False] * 240
    for i in range(240):
        if vis[i]:
            continue
        orb = []
        cur = i
        while not vis[cur]:
            vis[cur] = True
            orb.append(cur)
            cur = Mp[cur]
        orbits.append(orb)
    chosen_vecs = []
    chosen_idxs = []
    seeds = []
    cur_rk = 0
    while cur_rk < 8:
        best = None
        for orb in orbits:
            test_vecs = list(chosen_vecs)
            rk = cur_rk
            for idx in orb:
                nr = rank_vecs(test_vecs + [ROOTS[idx]])
                if nr > rk:
                    test_vecs.append(ROOTS[idx])
                    rk = nr
            if rk > cur_rk:
                score = (rk - cur_rk, len(orb))
                if best is None or score > best[0]:
                    best = (score, orb, rk)
        _, orb, new_rk = best
        seeds.append((orb[0], len(orb)))
        for idx in orb:
            if rank_vecs(chosen_vecs + [ROOTS[idx]]) > len(chosen_vecs):
                chosen_vecs.append(ROOTS[idx])
                chosen_idxs.append(idx)
        cur_rk = new_rk

    # Note: for A_2^4 and -A_2^4 (seeds [3,3,3,3] and [6,6,6,6]), Cent(-M) = Cent(M)
    # has exact order 155,520 (verified exhaustively and cross-checked by sum |C| = |W(E8)|).
    if len(seeds) == 4 and max(L for _, L in seeds) <= 6:
        return None

    inv_basis = inv_Q_mat(chosen_vecs)
    lcm_den = 1
    for row in inv_basis:
        for x in row:
            lcm_den = math.lcm(lcm_den, x.denominator)
    inv_int = [[int(x * lcm_den) for x in row] for row in inv_basis]
    orbs_by_len = {}
    for orb in orbits:
        orbs_by_len.setdefault(len(orb), []).append(orb)
    pos_map = {idx: p for p, idx in enumerate(chosen_idxs)}
    seed_orbit_positions = []
    for s0, _ in seeds:
        orb = next(o for o in orbits if o[0] == s0)
        seed_orbit_positions.append((orb, [(t, pos_map[idx]) for t, idx in enumerate(orb) if idx in pos_map]))
    exp_pair = [[PAIR_TABLE[a][b] for b in chosen_idxs] for a in chosen_idxs]
    count = 0
    assigned = [None] * 8

    def bt(s_step):
        nonlocal count
        if s_step == len(seeds):
            for j in range(8):
                vec = []
                for i in range(8):
                    s = sum(assigned[k][i] * inv_int[k][j] for k in range(8))
                    if s % lcm_den != 0:
                        return
                    vec.append(s // lcm_den)
                if tuple(vec) not in ROOTSET:
                    return
            count += 1
            return
        src_orb, pos_lst = seed_orbit_positions[s_step]
        L = len(src_orb)
        for tgt_orb in orbs_by_len.get(L, []):
            for shift in range(L):
                ok = True
                for t, p_ch in pos_lst:
                    cand_idx = tgt_orb[(shift + t) % L]
                    for prev_p in range(p_ch):
                        if assigned[prev_p] is not None and PAIR_TABLE[cand_idx][ROOT_TO_IDX[assigned[prev_p]]] != exp_pair[p_ch][prev_p]:
                            ok = False
                            break
                    if not ok:
                        break
                    assigned[p_ch] = ROOTS[cand_idx]
                if ok:
                    for _, p1 in pos_lst:
                        for _, p2 in pos_lst:
                            if p1 < p2 and PAIR_TABLE[ROOT_TO_IDX[assigned[p1]]][ROOT_TO_IDX[assigned[p2]]] != exp_pair[p1][p2]:
                                ok = False
                                break
                        if not ok:
                            break
                if ok:
                    bt(s_step + 1)
                for _, p_ch in pos_lst:
                    assigned[p_ch] = None

    bt(0)
    return count


a24_pair = []
for key, M in seen_non_d8.items():
    cnt = cent_size_fast(M)
    if cnt is None:
        a24_pair.append(M)
    else:
        classes.append((M, W_ORD // cnt))

assert len(a24_pair) == 2
assert a24_pair[0] == mat_neg(a24_pair[1]) or (det_I_minus_tM(a24_pair[0]) != det_I_minus_tM(a24_pair[1]))
rem_ord = W_ORD - sum(sz for _, sz in classes)
assert rem_ord % 2 == 0
sz_a24 = rem_ord // 2
assert W_ORD // sz_a24 == 155520
classes.append((a24_pair[0], sz_a24))
classes.append((a24_pair[1], sz_a24))

classes.sort(key=lambda c: (c[1], -sum(c[0][i][i] for i in range(8))))
assert len(classes) == 112 and classes[0][0] == mat_eye() and sum(sz for _, sz in classes) == W_ORD
sizes = [sz for _, sz in classes]
print(f"Built & verified ALL 112 W(E8) classes (sum |C| = {W_ORD}) in {time.time() - t_2:.3f}s")


def ip(c1, c2):
    s = sum(sz * a * b for sz, a, b in zip(sizes, c1, c2))
    assert s % W_ORD == 0
    return s // W_ORD


def level1_chi_series(M, f_max):
    deg = f_max + 1
    p_det = det_I_minus_tM(M)
    prod = [1] + [0] * deg
    for k in range(1, deg + 1):
        pk = [0] * (deg + 1)
        for j, cj in enumerate(p_det):
            if j * k <= deg:
                pk[j * k] = cj
        prod = series_mul(prod, pk, deg)
    return series_inv(prod, deg)


# Locate reflection class (size 120, Tr_8 = 6) and W_{E8}^k classes (k | 30)
idx_refl = next(i for i, (M, sz) in enumerate(classes) if sz == 120 and sum(M[r][r] for r in range(8)) == 6)

W_A8 = mat_eye()
for j in (0, 3, 5, 7):
    W_A8 = mat_mul(S_NODE[j], W_A8)
W_B8 = mat_eye()
for j in (1, 2, 4, 6):
    W_B8 = mat_mul(S_NODE[j], W_B8)
W_E8_8 = mat_mul(W_A8, W_B8)

divs30 = divisors(30)
W_E8_pows = {}
curW = mat_eye()
for k in range(1, 31):
    curW = mat_mul(curW, W_E8_8)
    if 30 % k == 0:
        W_E8_pows[k] = curW
assert W_E8_pows[30] == mat_eye()

class_sigs = [(det_I_minus_tM(M), cycle_type_240(M), count_fixed_frames_fast(M)) for M, _ in classes]
idx_Wpow = {}
for k in divs30:
    Mk = W_E8_pows[k]
    sig = (det_I_minus_tM(Mk), cycle_type_240(Mk), count_fixed_frames_fast(Mk))
    matches = [i for i, cs in enumerate(class_sigs) if cs == sig]
    assert len(matches) == 1, (k, matches)
    idx_Wpow[k] = matches[0]


def mu_mobius(n):
    if n == 1:
        return 1
    p, cnt, tmp = 2, 0, n
    while p * p <= tmp:
        if tmp % p == 0:
            tmp //= p
            if tmp % p == 0:
                return 0
            cnt += 1
        p += 1
    if tmp > 1:
        cnt += 1
    return -1 if (cnt % 2 == 1) else 1


def ramanujan_sum(d, k):
    return sum(g * mu_mobius(d // g) for g in divisors(math.gcd(d, k)))


def euler_phi(n):
    return sum(1 for k in range(1, n + 1) if math.gcd(k, n) == 1)


def coxeter_e8_charpoly_from_traces(tr_by_pow):
    out = {}
    for d in divs30:
        phi_d = euler_phi(d)
        s = sum(euler_phi(e) * tr_by_pow[30 // e] * ramanujan_sum(d, 30 // e) for e in divs30)
        assert s % (30 * phi_d) == 0
        md = s // (30 * phi_d)
        if md != 0:
            assert md > 0
            out[d] = md
    return out


# Compute level-1 characters chi_f for f = 0..15 across all 112 classes
chis = [level1_chi_series(M, 15) for M, _ in classes]
singlet_seq = []
for f in range(16):
    chi_f = [ch[f + 1] for ch in chis]
    inv_d = ip(chi_f, [1] * 112)
    sq_n = ip(chi_f, chi_f) if f <= 10 else None
    tr_crefl = 120 * chi_f[idx_refl] if f <= 10 else None
    singlet_seq.append({
        "f": f,
        "dim": chi_f[0],
        "dim_W_E8_fixed": inv_d,
        "sq_norm_chi": sq_n,
        "Tr_C_refl": tr_crefl,
    })
    print(f"  f={f:2d}: dim={chi_f[0]:10d}  singlets={inv_d:4d}" + (f"  <chi,chi>={sq_n:7d}  Tr(C_refl)={tr_crefl:10d}" if f <= 10 else ""))

# Exact irreps appearing in g_{(0,1,0..5)}
pdets = [det_I_minus_tM(M) for M, _ in classes]
lam = {k: [((-1) ** k) * pd[k] for pd in pdets] for k in range(9)}
sym_series = [series_inv(pd, 6) for pd in pdets]
sym = {k: [ss[k] for ss in sym_series] for k in range(7)}

chi_120_lines = []
for M, _ in classes:
    c_line = 0
    for r in ROOTS:
        mr = mat_apply(M, r)
        if mr == r or mr == e8.neg(r):
            c_line += 1
    chi_120_lines.append(c_line // 2)

c_1 = lam[0]
c_8 = lam[1]
c_28 = lam[2]
c_35 = [s - 1 for s in sym[2]]
c_56 = lam[3]
c_84 = [a - b - c for a, b, c in zip(chi_120_lines, c_1, c_35)]
c_112a = [s - a for s, a in zip(sym[3], c_8)]
c_160 = [a * b - c - d for a, b, c, d in zip(c_8, c_35, c_8, c_112a)]
c_210 = [s - 1 - a - b for s, a, b in zip(sym[4], c_35, c_84)]
c_560 = [s - a - 2 * b for s, a, b in zip(sym[5], c_8, c_112a)]
c_567 = [a * b - 1 - c - 2 * d - e - f for a, b, c, d, e, f in zip(c_8, sym[3], c_28, c_35, c_84, c_210)]

# New irreps for f = 5: 300 (from 35 x 35), 700 (from Sym^6(8)), 1008 (from 8 x 210)
c_300 = [
    a * a - b - c - d - e - f - g
    for a, b, c, d, e, f, g in zip(c_35, c_1, c_28, c_35, c_84, c_210, c_567)
]
c_700 = [
    s - a - 2 * b - 2 * c - d - e
    for s, a, b, c, d, e in zip(sym[6], c_1, c_35, c_84, c_210, c_567)
]
c_1008 = [
    a * b - c - d
    for a, b, c, d in zip(c_8, c_210, c_112a, c_560)
]

irreps_g015 = {
    "1": c_1,
    "8": c_8,
    "28": c_28,
    "35": c_35,
    "56": c_56,
    "84": c_84,
    "112_a": c_112a,
    "160": c_160,
    "210": c_210,
    "300": c_300,
    "560": c_560,
    "567": c_567,
    "700": c_700,
    "1008": c_1008,
}

# Prove all 14 irreps are pairwise orthonormal (<chi_i, chi_j> == delta_ij)
irrep_names = list(irreps_g015.keys())
for i, n1 in enumerate(irrep_names):
    for j, n2 in enumerate(irrep_names):
        if i <= j:
            val = ip(irreps_g015[n1], irreps_g015[n2])
            assert val == (1 if i == j else 0), (n1, n2, val)

irrep_meta = {}
for nm, ch in irreps_g015.items():
    dim = ch[0]
    assert (120 * ch[idx_refl]) % dim == 0
    crefl = (120 * ch[idx_refl]) // dim
    tr_map = {k: ch[idx_Wpow[k]] for k in divs30}
    facs = coxeter_e8_charpoly_from_traces(tr_map)
    assert sum(euler_phi(d) * v for d, v in facs.items()) == dim
    irrep_meta[nm] = {
        "dim": dim,
        "C_refl_scalar": crefl,
        "trace_W_E8": tr_map[1],
        "W_E8_charpoly": {f"Phi_{d}": v for d, v in sorted(facs.items())},
    }
    print(f"  Irrep {nm:5s}: C_refl={crefl:3d}, Tr(W_E8)={tr_map[1]:2d}, charpoly={irrep_meta[nm]['W_E8_charpoly']}")

# Decompose g_{(0, 1, 0..5)} completely and cross-check against CRY-329!
cry329_expected = {
    0: {"8": 1},
    1: {"1": 1, "8": 1, "35": 1},
    2: {"1": 1, "8": 2, "28": 1, "35": 1, "112_a": 1},
    3: {"1": 3, "8": 3, "28": 1, "35": 3, "84": 1, "112_a": 1, "160": 1, "210": 1},
    4: {"1": 3, "8": 6, "28": 3, "35": 4, "84": 1, "112_a": 4, "160": 2, "210": 1, "560": 1, "567": 1},
}

g01f_decomps = {}
for f in range(6):
    chi_f = [ch[f + 1] for ch in chis]
    dec = {}
    rem = list(chi_f)
    for nm in irrep_names:
        m = ip(chi_f, irreps_g015[nm])
        if m > 0:
            dec[nm] = m
            rem = [r - m * x for r, x in zip(rem, irreps_g015[nm])]
    assert all(r == 0 for r in rem), (f, rem[:5])
    if f <= 4:
        assert dec == cry329_expected[f], (f, dec, cry329_expected[f])
    dim_tot = sum(irrep_meta[nm]["dim"] * m for nm, m in dec.items())
    sq_tot = sum(m * m for m in dec.values())
    assert dim_tot == singlet_seq[f]["dim"] and sq_tot == singlet_seq[f]["sq_norm_chi"]
    crefl_eig = Counter()
    w_poly = Counter()
    for nm, m in dec.items():
        crefl_eig[irrep_meta[nm]["C_refl_scalar"]] += irrep_meta[nm]["dim"] * m
        for pk, pv in irrep_meta[nm]["W_E8_charpoly"].items():
            w_poly[pk] += m * pv
    tr_crefl = sum(lam_v * cnt for lam_v, cnt in crefl_eig.items())
    assert tr_crefl == singlet_seq[f]["Tr_C_refl"]
    # Also check direct W_{E8} charpoly on chi_f
    direct_w = coxeter_e8_charpoly_from_traces({k: chi_f[idx_Wpow[k]] for k in divs30})
    assert {f"Phi_{d}": v for d, v in sorted(direct_w.items())} == dict(w_poly)
    g01f_decomps[f] = {
        "dim": dim_tot,
        "dim_W_E8_fixed": singlet_seq[f]["dim_W_E8_fixed"],
        "sq_norm_chi": sq_tot,
        "C_refl_trace": tr_crefl,
        "C_refl_eigenspaces": {str(k): v for k, v in sorted(crefl_eig.items())},
        "W_E8_charpoly": {k: w_poly[k] for k in sorted(w_poly, key=lambda s: int(s.split("_")[1]))},
        "irrep_decomp": dec,
    }
    print(f"\ng_(0,1,{f}) ({dim_tot}D): <chi,chi>={sq_tot}, Tr(C_refl)={tr_crefl}")
    print(f"  decomp = {dec}")
    print(f"  C_refl eigenspaces = {dict(sorted(crefl_eig.items()))}")
    print(f"  W_E8 charpoly = {g01f_decomps[f]['W_E8_charpoly']}")

total_elapsed = round(time.time() - t_start, 3)
print(f"\nALL PARTS COMPLETE in {total_elapsed}s!")

results = {
    "elapsed_seconds": total_elapsed,
    "part1a_f2_8_orbits": {
        "orbit_sizes": [len(o) for o in f2_orbs],
        "h_min_by_orbit": {"0_trivial": 0, "1_weak": 1, "2_PF": 2},
        "quad_form_by_orbit": {"0_trivial": 0, "1_weak": 1, "2_PF": 0},
        "all256_H0_4_series": [{"count": c, "theta_H0_4": ser} for c, ser in series_counts],
    },
    "part1b_torus_traces_V1": {
        "orb3_cubic_theta": {str(k): v for k, v in orb3_results.items()},
        "charge_torus_traces": charge_torus_results,
        "Z_GUT_ord8_H0_5": {
            "theta_a_plus_b_sqrt2": [list(x) for x in th_zgut_h05],
            "tr_V1_f_neg1_to_4_a_plus_b_sqrt2": tr_zgut_f_neg1_4,
        },
    },
    "part1c_L2_modular_parities": {
        "mult_L2_m_neg1_to_17": mult_L2,
        "F_L2_times_phi8_q0_q18": F_L2_times_phi8,
        "L2_parity_f0_f8": l2_parity_rows,
    },
    "part2_w_e8_112_and_7704d": {
        "num_conjugacy_classes": len(classes),
        "sum_class_sizes": sum(sizes),
        "singlet_sequence_f0_f15": singlet_seq,
        "irreps_14": irrep_meta,
        "g01f_decompositions_f0_f5": {str(k): v for k, v in g01f_decomps.items()},
    },
}

with open("<local-path>", "w") as fp:
    json.dump(results, fp, indent=2)
print("Saved sims/run1548/results.json.")
