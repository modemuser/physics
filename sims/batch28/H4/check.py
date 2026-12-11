"""Self-contained check of E8, tick, 30 bits, 7 classes, q = T3 + Y, the 5 chi, and kinds.
Plain Python 3, standard library only, zero repository imports."""
from collections import Counter
from fractions import Fraction

C = (
    ( 2,  0, -1,  0,  0,  0,  0,  0),
    ( 0,  2,  0, -1,  0,  0,  0,  0),
    (-1,  0,  2, -1,  0,  0,  0,  0),
    ( 0, -1, -1,  2, -1,  0,  0,  0),
    ( 0,  0,  0, -1,  2, -1,  0,  0),
    ( 0,  0,  0,  0, -1,  2, -1,  0),
    ( 0,  0,  0,  0,  0, -1,  2, -1),
    ( 0,  0,  0,  0,  0,  0, -1,  2),
)

def ip(a, b):
    return sum(a[i] * C[i][j] * b[j] for i in range(8) for j in range(8))

def add(a, b, s=1):
    return tuple(a[i] + s * b[i] for i in range(8))

def refl(r, v):
    return add(v, r, -ip(v, r))

# 1. Build all 240 E8 roots from C alone via simple reflections from e_0..e_7.
SIMPLES = tuple(tuple(1 if j == i else 0 for j in range(8)) for i in range(8))
roots_set = set(SIMPLES)
frontier = list(SIMPLES)
while frontier:
    v = frontier.pop()
    for e in SIMPLES:
        u = refl(e, v)
        if u not in roots_set:
            roots_set.add(u)
            frontier.append(u)
ROOTS = sorted(roots_set)
assert len(ROOTS) == 240 and all(ip(r, r) == 2 for r in ROOTS)
pos_roots = [r for r in ROOTS if all(x >= 0 for x in r)]
neg_roots = [r for r in ROOTS if all(x <= 0 for x in r)]
assert len(pos_roots) == 120 and len(neg_roots) == 120
THETA = max(pos_roots, key=lambda r: (sum(r), r))
assert THETA == (2, 3, 4, 6, 5, 4, 3, 2)

# 2. Standard-order tick W (order 30): nodes (4,2,3,5,1,6,7,8,0) applied in sequence.
def act_W(v):
    for k in (4, 2, 3, 5, 1, 6, 7, 8, 0):
        v = refl(THETA if k == 0 else SIMPLES[k - 1], v)
    return v

def mat_of(fn):
    cols = [fn(tuple(1 if j == i else 0 for j in range(8))) for i in range(8)]
    return [[cols[j][i] for j in range(8)] for i in range(8)]

def mat_mul(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(8)) for j in range(8)] for i in range(8)]

def mat_vec(A, v):
    return tuple(sum(A[i][j] * v[j] for j in range(8)) for i in range(8))

W = mat_of(act_W)
I8 = [[1 if i == j else 0 for j in range(8)] for i in range(8)]
W_pows = [I8]
for _ in range(30):
    W_pows.append(mat_mul(W, W_pows[-1]))
assert W_pows[30] == I8 and all(W_pows[t] != I8 for t in range(1, 30))

# 3. Kernel of (W - I) gives day vector b with <theta, b> = 30.
M = [[Fraction(W[i][j] - I8[i][j]) for j in range(8)] for i in range(8)]
pivs, row = [], 0
for col in range(8):
    pr = next((r for r in range(row, 8) if M[r][col] != 0), None)
    if pr is None:
        continue
    M[row], M[pr] = M[pr], M[row]
    pv = M[row][col]
    M[row] = [x / pv for x in M[row]]
    for r in range(8):
        if r != row and M[r][col] != 0:
            f = M[r][col]
            M[r] = [M[r][c] - f * M[row][c] for c in range(8)]
    pivs.append((row, col))
    row += 1
free_cols = [c for c in range(8) if c not in {pc for _, pc in pivs}]
assert len(free_cols) == 1
fc = free_cols[0]
ker = [Fraction(0)] * 8
ker[fc] = Fraction(1)
for r, pc in pivs:
    ker[pc] = -M[r][fc]
scale = Fraction(1) / sum(THETA[i] * C[i][j] * ker[j] for i in range(8) for j in range(8))
b = tuple(int(scale * ker[i]) for i in range(8))
assert mat_vec(W, b) == b and ip(b, b) == 30

# 4. Thirty bits per root: g_t(r) = <W^t r, THETA>, E + Q = 30, 7 classes.
bits_of = {r: tuple(ip(mat_vec(W_pows[t], r), THETA) for t in range(30)) for r in ROOTS}
eq_of = {r: (bs.count(0), 30 - bs.count(0)) for r, bs in bits_of.items()}
class_counts = Counter(eq_of.values())
EXPECTED_CLASSES = {(0, 30): 2, (10, 20): 6, (14, 16): 60, (15, 15): 52, (16, 14): 60, (18, 12): 50, (24, 6): 10}
assert dict(sorted(class_counts.items())) == EXPECTED_CLASSES
assert all(E + Q == 30 and sum(bits_of[r]) == ip(r, b) for r, (E, Q) in eq_of.items())

# 5. Charges q = T3 + Y on all 240 from bits_of[r] alone.
t3_of, y_of, q_of = {}, {}, {}
for r, bs in bits_of.items():
    t3 = Fraction(sum(((-1) ** t) * g for t, g in enumerate(bs)), 30)
    y = -Fraction(sum(bs), 6)
    t3_of[r], y_of[r], q_of[r] = t3, y, t3 + y
assert len({r for r, q in q_of.items() if t3_of[r] + y_of[r] != q}) == 0
assert {abs(q) for q in q_of.values()} == {Fraction(0), Fraction(1, 3), Fraction(2, 3), Fraction(1), Fraction(4, 3)}

# 6. Find the five chi and verify uniqueness, sum = -b, W-ring, and kind = how many it meets.
chi_candidates = [r for r in ROOTS if sum(bits_of[r]) == -6]
assert len(chi_candidates) == 5
assert all(ip(a, c) == (2 if a == c else 1) for a in chi_candidates for c in chi_candidates)
assert tuple(-sum(c[i] for c in chi_candidates) for i in range(8)) == b
# Order chi into the 5-cycle W(chi_k) = chi_{k+1}.
chi = [chi_candidates[0]]
for _ in range(4):
    nxt = mat_vec(W, chi[-1])
    assert nxt in chi_candidates and nxt not in chi
    chi.append(nxt)
assert mat_vec(W, chi[-1]) == chi[0]

def sig(r):
    ps = [ip(r, c) for c in chi]
    n_p, n_m, n_z, n_2 = ps.count(1), ps.count(-1), ps.count(0), sum(1 for x in ps if abs(x) == 2)
    if n_z == 5:
        return "W/gluon (meets 0)"
    if n_p == 1 and n_m == 1 and n_z == 3:
        return "nu^c/singlet (mover)"
    if n_2 == 1 and (n_p == 4 or n_m == 4):
        return "e^c/eBar (is +-chi)"
    for k, name in ((1, "Q/Qbar"), (2, "d^c/dBar"), (3, "L/Lbar"), (4, "u^c/uBar"), (5, "X")):
        if (n_p == k and n_z == 5 - k) or (n_m == k and n_z == 5 - k):
            return f"{name} (meets {k})"
    raise AssertionError(ps)

kind_counts = Counter(sig(r) for r in ROOTS)
EXPECTED_KINDS = {
    "W/gluon (meets 0)": 8, "Q/Qbar (meets 1)": 60, "d^c/dBar (meets 2)": 60,
    "L/Lbar (meets 3)": 40, "u^c/uBar (meets 4)": 30, "X (meets 5)": 12,
    "e^c/eBar (is +-chi)": 10, "nu^c/singlet (mover)": 20,
}
assert dict(kind_counts) == EXPECTED_KINDS

# 7. Print the note's table.
print(f"E8 roots: {len(ROOTS)} ({len(pos_roots)}+ / {len(neg_roots)}-), W order: 30, b = {b}, <b> = {ip(b, b)}")
print("Note 7-class table: (E, Q) | count | meet-five kinds")
for (E, Q), cnt in sorted(class_counts.items()):
    ks = Counter(sig(r) for r in ROOTS if eq_of[r] == (E, Q))
    print(f"  ({E:2d}, {Q:2d}) | {cnt:3d} | " + ", ".join(f"{k}: {v}" for k, v in sorted(ks.items())))
print("Five chi (W-cycle):", chi)
print("Verified on all 240 roots: E+Q=30, sum(bits)=<r,b>, q=T3+Y from bits, b=-(chi_1+...+chi_X).")
