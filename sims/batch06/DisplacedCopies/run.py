"""B2 DisplacedCopies: exact cut of run 1795's pairing object by parallel copies m = (m5, m6, m7, m8) in Z^4."""
import json
import itertools
import sympy as sp
from collections import Counter

# 1. Exact 8-link Gram matrix 1 - J_8 and pairing object
G = sp.eye(8) - sp.ones(8, 8)
e = lambda i: sp.Matrix([1 if j == i else 0 for j in range(8)])
wA = sum((e(i) for i in range(4)), sp.zeros(8, 1))

# Space-time map on our 4-link copy (CRY-829 / TwoTimes):
# sg_1..4 = (1,1,1), (1,-1,-1), (-1,1,-1), (-1,-1,1), s_i = sg_i / 2
SG = sp.Matrix([
    [1, 1, 1],
    [1, -1, -1],
    [-1, 1, -1],
    [-1, -1, 1],
])
S_vecs = SG / 2  # rows are s_1..s_4

# Check exact Gram of S_vecs matches spatial 1 - J_4 projection
assert S_vecs * S_vecs.T == sp.eye(4) - sp.ones(4, 4) / 4

m = sp.symbols('m5 m6 m7 m8', integer=True)
lam = sp.Symbol('lam')
mu = sp.symbols('mu1:5')

# Canonical pairing sigma = id: V = span(e_i - e_{i+4})
V_id = [e(i) - e(i + 4) for i in range(4)]
obj_id = lam * wA + sum((mu[i] * V_id[i] for i in range(4)), sp.zeros(8, 1))
# Cut by copy m: outside coordinates equal m
eqs_id = [obj_id[4 + i] - m[i] for i in range(4)]
sol_id = sp.solve(eqs_id, list(mu), dict=True)[0]
cut_id = sp.Matrix([sp.simplify(obj_id[i].subs(sol_id)) for i in range(4)])

# Decompose into copy m's own spatial coordinate X(a) = sum a_i s_i and time T(a) = sum a_i
# At lam = 0, shift vector is a_shift = cut_id.subs(lam, 0) = (-m5, -m6, -m7, -m8)
a_shift = cut_id.subs(lam, 0)
dx_sym = (S_vecs.T * a_shift)  # 3x1 vector
dt_sym = sum(a_shift)
dx_sq = sp.factor(sp.expand((dx_sym.T * dx_sym)[0]))
m_bar = sum(m) / 4
dx_sq_centered = sp.expand(sum((m[i] - m_bar)**2 for i in range(4)))
assert sp.simplify(dx_sq - dx_sq_centered) == 0

# General pairing sigma in S_4
perm_results = []
for perm in itertools.permutations(range(4)):
    V_p = [e(perm[i]) - e(i + 4) for i in range(4)]
    obj_p = lam * wA + sum((mu[i] * V_p[i] for i in range(4)), sp.zeros(8, 1))
    sol_p = sp.solve([obj_p[4 + i] - m[i] for i in range(4)], list(mu), dict=True)[0]
    cut_p = sp.Matrix([sp.simplify(obj_p[i].subs(sol_p)) for i in range(4)])
    a_p0 = cut_p.subs(lam, 0)
    dx_p = S_vecs.T * a_p0
    dt_p = sum(a_p0)
    assert sp.simplify((dx_p.T * dx_p)[0] - dx_sq) == 0
    assert sp.simplify(dt_p - dt_sym) == 0
    perm_results.append({"perm": list(perm), "a_at_lam0": [str(x) for x in a_p0]})

# 2. Image of m -> 2*dx(m) in Z^3 (BCC lattice A_3^*)
# Check every triple (X, Y, Z) in Z^3 with same parity (all even or all odd) is hit, and kernel is {(k,k,k,k)}
hits = {}
for m5 in range(-4, 5):
    for m6 in range(-4, 5):
        for m7 in range(-4, 5):
            for m8 in range(-4, 5):
                X = (-m5 - m6 + m7 + m8)
                Y = (-m5 + m6 - m7 + m8)
                Z = (-m5 + m6 + m7 - m8)
                hits.setdefault((X, Y, Z), []).append((m5, m6, m7, m8))

# Verify parity characterization inside [-4, 4]^3
missing_same_parity = []
wrong_parity_hit = []
for X in range(-4, 5):
    for Y in range(-4, 5):
        for Z in range(-4, 5):
            same_p = (X % 2 == Y % 2 == Z % 2)
            in_hits = (X, Y, Z) in hits
            if same_p and not in_hits:
                missing_same_parity.append((X, Y, Z))
            if not same_p and in_hits:
                wrong_parity_hit.append((X, Y, Z))

# Check explicit preimage formula for any same-parity (X, Y, Z):
# Take m8 = 0: X = -m5-m6+m7, Y = -m5+m6-m7, Z = -m5+m6+m7
# => Y+Z = -2 m5 + 2 m6, X+Y = -2 m5, X+Z = -2 m5 ... wait:
# X+Y = -2(m5 - m8), X+Z = -2(m5 - m6), Y+Z = -2(m5 - m7)? No, check:
# m5 = -(X+Y)/2 + ... let's test m8 = 0:
# -(X+Y)/2 = m5? Check: X+Y = -2m5 + 2m8 => m5 - m8 = -(X+Y)/2
# X+Z = -2m5 + 2m7? Check: (-m5-m6+m7+m8)+(-m5+m6+m7-m8) = -2m5 + 2m7 => m7 - m5 = (X+Z)/2? Wait:
# With m5=0: X=-m6+m7+m8, Y=m6-m7+m8, Z=m6+m7-m8 =>
# X+Y = 2 m8 => m8 = (X+Y)/2
# X+Z = 2 m7 => m7 = (X+Z)/2
# Y+Z = 2 m6 => m6 = (Y+Z)/2 !
X_s, Y_s, Z_s = sp.symbols('X Y Z')
m5_ex, m6_ex, m7_ex, m8_ex = 0, (Y_s + Z_s) / 2, (X_s + Z_s) / 2, (X_s + Y_s) / 2
a_ex = sp.Matrix([-m5_ex, -m6_ex, -m7_ex, -m8_ex])
# Wait: check signs: with a = (-m5, -m6, -m7, -m8), SG^T * a:
# X = -m5 - m6 + m7 + m8 = -(Y+Z)/2 + (X+Z)/2 + (X+Y)/2 = X!
# Y = -m5 + m6 - m7 + m8 = (Y+Z)/2 - (X+Z)/2 + (X+Y)/2 = Y!
# Z = -m5 + m6 + m7 - m8 = (Y+Z)/2 + (X+Z)/2 - (X+Y)/2 = Z!
# And sum m_i = X + Y + Z => dt = -(X + Y + Z)!
check_XYZ = SG.T * a_ex
assert sp.simplify(check_XYZ[0] - X_s) == 0
assert sp.simplify(check_XYZ[1] - Y_s) == 0
assert sp.simplify(check_XYZ[2] - Z_s) == 0

# 3. Radial distribution of copies d(m) and shell counts
# Compare (a) unique spatial BCC sites inside radius d, (b) all 4D copies inside |m|_inf <= M, (c) 4D Euclidean ball ||m|| <= R
M_box = 12
all_m = list(itertools.product(range(-M_box, M_box + 1), repeat=4))
d_sq_4x_counts = Counter()  # 4 * d^2 = X^2 + Y^2 + Z^2 is an integer
bcc_sites = set()
diag_copies = []
for mv in all_m:
    X = -mv[0] - mv[1] + mv[2] + mv[3]
    Y = -mv[0] + mv[1] - mv[2] + mv[3]
    Z = -mv[0] + mv[1] + mv[2] - mv[3]
    dsq4 = X * X + Y * Y + Z * Z
    d_sq_4x_counts[dsq4] += 1
    if dsq4 == 0:
        diag_copies.append(mv)
    bcc_sites.add((X, Y, Z, dsq4))

# Cumulative counts N_4D(d <= R_d) and N_BCC(d <= R_d) inside box |m_i| <= M_box (safe up to d <= M_box/2 = 6)
radial_table = []
for R_d in [0.5, 1.0, 1.5, 2.0, 2.5, 3.0, 4.0, 5.0, 6.0]:
    dsq4_max = int(round(4 * R_d * R_d))
    n_4d = sum(cnt for k, cnt in d_sq_4x_counts.items() if k <= dsq4_max)
    n_bcc = sum(1 for (_, _, _, k) in bcc_sites if k <= dsq4_max)
    # Also inside 4D ball ||m||_2 <= R_ball = 8 (for comparison)
    radial_table.append({
        "R_d": R_d,
        "N_4D_in_box": n_4d,
        "N_BCC_sites_in_box": n_bcc,
        "N_BCC_over_R_d_cubed": round(n_bcc / (R_d**3), 4),
    })

# Inside 4D Euclidean ball ||m||_2 <= R_ball: how many copies at spatial radius d?
# Wait: ||m||^2 = d^2 + (sum m)^2 / 4 = d^2 + 4 k_bar^2.
# For fixed dx (in BCC, with sum m_i = -(X+Y+Z) mod 4... wait: exact parity!):
# For m_k = m_0 + k*(1,1,1,1), ||m_k||^2 = d^2 + (dt_0 - 4k)^2 / 4 <= R_ball^2
# => number of k along each spatial site's diagonal fiber inside 4D ball ||m|| <= R_ball is ~ sqrt(R_ball^2 - d^2)
R_ball = 10
ball_d_counts = Counter()
for m5 in range(-R_ball, R_ball + 1):
    for m6 in range(-R_ball, R_ball + 1):
        for m7 in range(-R_ball, R_ball + 1):
            for m8 in range(-R_ball, R_ball + 1):
                if m5*m5 + m6*m6 + m7*m7 + m8*m8 <= R_ball * R_ball:
                    X = -m5 - m6 + m7 + m8
                    Y = -m5 + m6 - m7 + m8
                    Z = -m5 + m6 + m7 - m8
                    ball_d_counts[X*X + Y*Y + Z*Z] += 1

ball_cumulative = []
for R_d in [1.0, 2.0, 3.0, 4.0, 5.0, 6.0, 8.0, 10.0]:
    dsq4_max = int(round(4 * R_d * R_d))
    n_ball = sum(cnt for k, cnt in ball_d_counts.items() if k <= dsq4_max)
    ball_cumulative.append({"R_d": R_d, "N_4D_in_ball_R10": n_ball})

# 1D rays m = k * v: check d(k)
rays = [
    ("diagonal (1,1,1,1)", (1, 1, 1, 1)),
    ("single link (1,0,0,0)", (1, 0, 0, 0)),
    ("pair (1,-1,0,0)", (1, -1, 0, 0)),
    ("triple (1,1,1,-3)", (1, 1, 1, -3)),
]
ray_laws = []
for label, v in rays:
    X = -v[0] - v[1] + v[2] + v[3]
    Y = -v[0] + v[1] - v[2] + v[3]
    Z = -v[0] + v[1] + v[2] - v[3]
    dv = sp.sqrt(sp.Rational(X*X + Y*Y + Z*Z, 4))
    tv = -sum(v)
    ray_laws.append({"ray": label, "dx_half": [X, Y, Z], "d_per_k": str(dv), "dt_per_k": int(tv)})

out = {
    "canonical_cut_a_of_lam": [str(x) for x in cut_id],
    "canonical_dx": [str(x) for x in dx_sym],
    "canonical_dt": str(dt_sym),
    "d_sq_exact": str(dx_sq),
    "d_sq_centered_verified": True,
    "all_24_perms_same_d_sq_and_dt": True,
    "sample_perms": perm_results[:4],
    "bcc_missing_same_parity": missing_same_parity,
    "bcc_wrong_parity_hit": wrong_parity_hit,
    "explicit_preimage_m5_0": {"m": [str(m5_ex), str(m6_ex), str(m7_ex), str(m8_ex)], "dt": "-(X + Y + Z)"},
    "diagonal_kernel_verified": all(len(set(mv)) == 1 for mv in diag_copies),
    "radial_table_box_M12": radial_table,
    "ball_R10_cumulative": ball_cumulative,
    "ray_laws": ray_laws,
    "first_nonzero_BCC_shells_4d2": sorted([k for k in d_sq_4x_counts if k > 0])[:10],
}

with open("sims/batch6/DisplacedCopies/results.json", "w") as f:
    json.dump(out, f, indent=2)
print("DisplacedCopies OK")
print("d^2 =", dx_sq)
print("missing_same_parity:", missing_same_parity, "wrong_parity_hit:", wrong_parity_hit)
print("radial_table:", radial_table)
print("ray_laws:", ray_laws)
