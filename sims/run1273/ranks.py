"""Run 1273 box 2: BOT-098, exact rank of the link map at rational witness points. Fractions only."""
import json, itertools
from fractions import Fraction as Fr

def rank(M):
    M = [r[:] for r in M]; r = 0
    rows = len(M); cols = len(M[0]) if M else 0
    for c in range(cols):
        p = next((i for i in range(r, rows) if M[i][c] != 0), None)
        if p is None: continue
        M[r], M[p] = M[p], M[r]
        for i in range(r + 1, rows):
            if M[i][c] != 0:
                f = M[i][c] / M[r][c]
                M[i] = [a - f * b for a, b in zip(M[i], M[r])]
        r += 1
    return r

def chi_rank(P, free_t):
    """P: list of (t,x1,x2,x3) Fractions. Links det(diff) = dt^2 - |dx|^2 for every pair; exact derivatives."""
    n = len(P)
    comps = range(4) if free_t else range(1, 4)
    cols = [(a, c) for a in range(n) for c in comps]
    J = []
    for a, b in itertools.combinations(range(n), 2):
        row = []
        for (k, c) in cols:
            if k == a: s = 1
            elif k == b: s = -1
            else: s = 0
            d = P[a][c] - P[b][c]
            sign = 1 if c == 0 else -1
            row.append(Fr(2 * s * sign) * d)
        J.append(row)
    return rank(J), len(J), len(cols)

def line_rank(F, B, M, kind):
    n = len(F)
    P = [(F[k] + B[k],) + tuple((F[k] - B[k]) * m for m in M[k]) for k in range(n)]
    # d chi_k / d f_k = (1; m_k), d chi_k / d b_k = (1; -m_k)
    J = []
    for a, b in itertools.combinations(range(n), 2):
        row = [Fr(0)] * (2 * n)
        row = list(row)
        for k in (a, b):
            for j, sg in ((0, 1), (1, -1)):
                dchi = (Fr(1),) + tuple(sg * m for m in M[k])
                other = b if k == a else a
                if kind == "meeting":
                    # t_a t_b - x_a.x_b: derivative w.r.t. chi_k = (t_o; -x_o)
                    val = dchi[0] * P[other][0] - sum(dchi[i] * P[other][i] for i in (1, 2, 3))
                else:
                    # det(chi_a - chi_b): derivative w.r.t. chi_k = +-2 (dt; -dx) . dchi
                    d = [P[a][i] - P[b][i] for i in range(4)]
                    s = 1 if k == a else -1
                    val = 2 * s * (dchi[0] * d[0] - sum(dchi[i] * d[i] for i in (1, 2, 3)))
                row[2 * k + j] += val
        J.append(row)
    return rank(J), len(J), 2 * n

# rational unit directions (Pythagorean quadruples) and generic rational points
DIRS = [(Fr(2, 3), Fr(2, 3), Fr(1, 3)), (Fr(1, 3), Fr(2, 3), Fr(-2, 3)), (Fr(6, 7), Fr(3, 7), Fr(2, 7)),
        (Fr(-2, 7), Fr(3, 7), Fr(6, 7)), (Fr(3, 7), Fr(-6, 7), Fr(2, 7)), (Fr(4, 9), Fr(1, 9), Fr(8, 9)),
        (Fr(8, 9), Fr(-4, 9), Fr(1, 9))]
for d in DIRS: assert sum(v * v for v in d) == 1

def pts(seed, n):
    import random
    r = random.Random(seed)
    return [tuple(Fr(r.randint(-9, 9), r.randint(1, 5)) for _ in range(4)) for _ in range(n)]

out = {"chi": {}, "lines": {}}
for seed in (1, 2, 3):
    for n in (2, 3, 4, 5, 6, 7):
        P = pts(seed * 100 + n, n)
        rt, nl, nc = chi_rank(P, True)
        Q = [(Fr(1, 2),) + p[1:] for p in P]
        ro, nl2, nc2 = chi_rank(Q, False)
        out["chi"].setdefault(str(n), {})[f"point{seed}"] = {"links": nl, "unknowns_own_budgets": nc, "rank_own_budgets": rt,
                                                             "unknowns_one_budget": nc2, "rank_one_budget": ro,
                                                             "point": [[str(v) for v in p] for p in P]}
    for n in (3, 4, 5, 6):
        import random
        r = random.Random(seed * 1000 + n)
        F = [Fr(r.randint(3, 10), 10) for _ in range(n)]
        B = [Fr(r.randint(3, 10), 10) for _ in range(n)]
        M = DIRS[:n]
        rl, nl, na = line_rank(F, B, M, "link")
        rm, _, _ = line_rank(F, B, M, "meeting")
        out["lines"].setdefault(str(n), {})[f"point{seed}"] = {"readings": nl, "amounts": na, "rank_links": rl, "rank_meetings": rm,
                                                               "f": [str(v) for v in F], "b": [str(v) for v in B],
                                                               "directions": [[str(v) for v in d] for d in M]}
for n, v in out["chi"].items():
    print("chi n=%s" % n, {k: (x["rank_one_budget"], x["rank_own_budgets"], x["links"]) for k, x in v.items()})
for n, v in out["lines"].items():
    print("lines n=%s" % n, {k: (x["rank_links"], x["rank_meetings"], x["readings"], x["amounts"]) for k, x in v.items()})
json.dump(out, open("results_ranks.json", "w"), indent=1)
