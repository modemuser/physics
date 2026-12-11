"""Run 1351: candidate C. Amounts on the 240. Exact: integers; ranks modulo a prime, made exact by
the multiplicities adding to 240 (a rank modulo a prime is never above the true rank, so a kernel
modulo a prime is never below the true kernel; kernels adding to exactly 240 are therefore exact).
A fixed-seed random choice of test patterns (settings, not chance in the model)."""
import json, sys, os, random
sys.path.insert(0, os.path.join(os.path.dirname(__file__), "..", ".."))
from tower import e8
P = 2_147_483_629  # a prime
R = e8.ROOTS; n = len(R); RHO = e8.RHO
def rule(v):
    c = e8.pair(v, RHO); return tuple(c * r - a for a, r in zip(v, RHO))
def moment(a):  # a: dict root -> int
    return tuple(sum(a[r] * r[i] for r in R) for i in range(8))
def rank_mod(M):
    M = [[x % P for x in row] for row in M]; rk = 0; rows = len(M); cols = len(M[0])
    for c in range(cols):
        p = next((r for r in range(rk, rows) if M[r][c]), None)
        if p is None: continue
        M[rk], M[p] = M[p], M[rk]
        inv = pow(M[rk][c], P - 2, P)
        M[rk] = [x * inv % P for x in M[rk]]
        for r in range(rows):
            if r != rk and M[r][c]:
                f = M[r][c]; Mr = M[rk]
                M[r] = [(x - f * y) % P for x, y in zip(M[r], Mr)]
        rk += 1
    return rk
out = {}
# 1. moving amounts with the roots, then summing = summing, then moving the vector
random.seed(1351)
ok = True
for trial in range(20):
    a = {r: random.randint(-9, 9) for r in R}
    for g in [rule] + [lambda v, j=j: e8.mirror_node(j, v) for j in range(8)]:
        moved = {g(r): a[r] for r in R}            # the amount on r goes to g(r)
        ok &= moment(moved) == g(moment(a))
out["moment_goes_with_rule_and_8_mirrors_on_20_patterns"] = ok
# 2. rank of the first moment (240 -> 8)
out["first_moment_rank_mod_p"] = rank_mod([list(r) for r in R])
# 3. spread by pairing and sum back
out["spread_and_back_is_60"] = all(moment({r: e8.pair(e8.node(j), r) for r in R}) == e8.scale(60, e8.node(j)) for j in range(8))
# 4. kinds of pairs of roots (the mirrors carry any root to any root, Chi.one_orbit; so count the
#    kinds seen from one root, under the mirrors that keep it: here only the pairing values, with counts)
vals = {}
for s in R: vals[e8.pair(R[0], s)] = vals.get(e8.pair(R[0], s), 0) + 1
out["pairing_values_from_one_root"] = vals
# 5. the pairing to the power k as a 240 x 240 table: eigenvalues and how often
Gm = [[e8.pair(r, s) for s in R] for r in R]
pred = {1: [60, 0], 2: [120, 24, 0], 3: [72, 12, 0], 4: [144, 48, 24, 0]}
table = {}
for k, lams in pred.items():
    Pk = [[x ** k for x in row] for row in Gm]
    mult = {}
    for lam in lams:
        mult[lam] = n - rank_mod([[Pk[i][j] - (lam if i == j else 0) for j in range(n)] for i in range(n)])
    table[k] = {"eigen_multiplicities_mod_p": mult, "sum": sum(mult.values()), "exact": sum(mult.values()) == n,
                "trace": sum(Pk[i][i] for i in range(n)), "trace_from_eigen": sum(l * m for l, m in mult.items())}
out["power_tables"] = table
# 6. second moment: amounts -> symmetric 8x8 table sum a(r) r r^T (36 numbers)
out["second_moment_rank_mod_p"] = rank_mod([[r[i] * r[j] for i in range(8) for j in range(i, 8)] for r in R])
# 7. even and odd patterns: the first moment of a pattern alike on r and -r is nought
a = {}
for r in R:
    key = max(r, e8.neg(r)); a[r] = (hash(key) % 7) + 1
out["first_moment_of_an_even_pattern"] = moment(a)
# 8. the adjoint's count: 240 + 8
out["counts"] = {"amounts_on_240": 240, "wire_amounts": 8, "kernel_of_first_moment": 240 - out["first_moment_rank_mod_p"], "240_plus_8": 248}
json.dump(out, open(os.path.join(os.path.dirname(__file__), "results.json"), "w"), indent=1, default=str)
for k, v in out.items(): print(k, ":", v)
