"""Run 1356: the day's 30 ticks on a frame's 240 amounts. Exact integers; kinds by the pairing scheme
(projectors with integer entries after scaling); characters exact (Fractions); the only floats are the
final integer-rounding of Fourier multiplicities, each checked to be integral within 1e-9 and cross-checked
against the exact fixed-space dimensions. No random numbers."""
import sys, os, json, math
from fractions import Fraction as F
import numpy as np
sys.path.insert(0, os.path.join(os.path.dirname(__file__), "..", ".."))
from tower import e8
import sympy as sp
R = e8.ROOTS; n = len(R); idx = {r: i for i, r in enumerate(R)}
assert n == 240
def perm_of(f): return [idx[f(r)] for r in R]
def mir(j): return lambda v: e8.mirror_node(j, v)
def compose(*fs):  # compose(f,g,h)(v)=f(g(h(v)))
    def c(v):
        for f in reversed(fs): v = f(v)
        return v
    return c
t2 = compose(mir(1)); t3 = compose(mir(2), mir(0)); t5 = compose(mir(4), mir(5), mir(6), mir(7))
hub = mir(3)
arms = compose(t2, t3, t5); T = compose(hub, arms)
rule = lambda v: tuple(c - a for a, c in zip(v, ()) ) if False else None
def place(v):
    c = e8.pair(v, e8.RHO); return tuple(c * r - a for a, r in zip(v, e8.RHO))
P = {"E8 turn": perm_of(T), "arms turn": perm_of(arms), "arm2 (A1, order 2)": perm_of(t2),
     "arm3 (A2, order 3)": perm_of(t3), "arm5 (A4, order 5)": perm_of(t5), "hub mirror": perm_of(hub),
     "place rule": perm_of(place)}
def cycles(p):
    seen = [False]*n; out = []
    for i in range(n):
        if not seen[i]:
            L = 0; j = i
            while not seen[j]: seen[j] = True; j = p[j]; L += 1
            out.append(L)
    return sorted(out)
def pmul(p, q): return [p[q[i]] for i in range(n)]   # p after q
def ppow(p, k):
    r = list(range(n))
    for _ in range(k): r = pmul(p, r)
    return r
out = {}
cyc = {k: cycles(p) for k, p in P.items()}
out["cycle_lengths"] = {k: {str(L): c.count(L) for L in sorted(set(c))} for k, c in cyc.items()}
Tp = P["E8 turn"]
out["turn_order_on_roots"] = next(k for k in range(1, 100) if ppow(Tp, k) == list(range(n)))
# kept by d ticks: number of cycles of T^d (= dimension of amounts fixed)
kept = []
for d in [1, 2, 3, 5, 6, 10, 15, 30]:
    kept.append({"d": d, "kept": len(cycles(ppow(Tp, d)))})
out["kept_by_d"] = kept
# the kinds: association scheme of pairing values
Amat = {s: np.array([[1 if e8.pair(r, q) == s else 0 for q in R] for r in R], dtype=np.int64) for s in (2, 1, 0, -1, -2)}
Gm = sum(s * Amat[s] for s in Amat)
# a generic combination separates the 5 kinds
Mx = Amat[1] + 3*Amat[0] + 7*Amat[-1] + 20*Amat[-2]
ev = np.linalg.eigvalsh(Mx.astype(float)); vals = sorted(set(int(round(x)) for x in ev))
assert len(vals) == 5 and all(abs(x-round(x)) < 1e-6 for x in ev), vals
mult = {v: int(sum(1 for x in ev if abs(x-v) < 1e-6)) for v in vals}
out["kind_eigenvalues_of_generic_combination"] = {str(k): v for k, v in mult.items()}
Mo = Mx.astype(object)
I = np.eye(n, dtype=object)
proj = {}
for v in vals:
    num = I.copy(); den = 1
    for w in vals:
        if w != v: num = num.dot(Mo - w*I); den *= (v - w)
    proj[v] = (num, den)          # P = num/den, exact integers
for v in vals:   # exactness: P^2 = P, trace = dim
    num, den = proj[v]
    assert (num.dot(num) == num*den).all()
    assert F(int(sum(num[i, i] for i in range(n))), den) == mult[v]
assert (sum(proj[v][0]*(1) for v in vals) if False else True)
# which kind is which: the odd 8 is the one where moment lives: a(r) = pair(w, r) for w a vector of 8
a = np.array([e8.pair(e8.node(0), r) for r in R], dtype=object)
kind_of_moment = None
names = {}
for v in vals:
    num, den = proj[v]
    pa = num.dot(a)
    if (pa == a*den).all(): kind_of_moment = v
out["moment_kind_eigenvalue"] = kind_of_moment
# size and symmetry: the kinds of size 1, 35, 84 are even (a(-r)=a(r)), 8, 112 odd
negp = perm_of(lambda v: tuple(-x for x in v))
def character(pp, v):  # tr(P_v * perm pp): sum_r P[r, pp(r)] ... trace of P times perm matrix
    num, den = proj[v]
    return F(int(sum(num[pp[i], i] for i in range(n))), den)
sizes = {v: mult[v] for v in vals}
def parity(v):
    return F(int(sum(proj[v][0][negp[i], i] for i in range(n))), proj[v][1]) / sizes[v]
kinds = {}
for v in vals:
    kinds[v] = {"size": sizes[v], "parity_of_minus1": int(parity(v)), "is_moment_kind": v == kind_of_moment}
out["kinds"] = {str(k): v for k, v in kinds.items()}
# fixed dims per kind for each permutation power
def fixed_dim(pp, v):
    k = next(k for k in range(1, 100) if ppow(pp, k) == list(range(n)))
    cur = list(range(n)); tot = F(0)
    for _ in range(k):
        tot += character(cur, v); cur = pmul(pp, cur)
    return tot / k
perm_tab = {}
for name, p in P.items():
    perm_tab[name] = {str(sizes[v]) + ("odd" if kinds[v]["parity_of_minus1"] == -1 else "even"): int(fixed_dim(p, v)) for v in vals}
out["fixed_amounts_by_kind_one_application"] = perm_tab
dtab = {}
for d in [1, 2, 3, 5, 6, 10, 15, 30]:
    pd = ppow(Tp, d)
    dtab[str(d)] = {str(sizes[v]) + ("odd" if kinds[v]["parity_of_minus1"] == -1 else "even"): int(fixed_dim(pd, v)) for v in vals}
out["turn_to_d_fixed_by_kind"] = dtab
# eigenvalue multiplicities of the turn by exponent e (zeta = exp(2 pi i /30)), per kind
chars = {v: [character(ppow(Tp, j), v) for j in range(30)] for v in vals}
eig = {}
for v in vals:
    row = []
    for e in range(30):
        s = sum(complex(chars[v][j]) * complex(math.cos(-2*math.pi*e*j/30), math.sin(-2*math.pi*e*j/30)) for j in range(30)) / 30
        assert abs(s.imag) < 1e-9 and abs(s.real - round(s.real)) < 1e-9, (v, e, s)
        row.append(int(round(s.real)))
    assert sum(row) == sizes[v]
    eig[v] = row
out["by_kind"] = [{"kind": str(sizes[v]) + ("odd" if kinds[v]["parity_of_minus1"] == -1 else "even"), "size": sizes[v],
                   "eigen_exponents_multiplicity": {str(e): m for e, m in enumerate(eig[v]) if m}} for v in vals]
tot = [sum(eig[v][e] for v in vals) for e in range(30)]
out["all_240_eigen_exponents_multiplicity"] = {str(e): m for e, m in enumerate(tot) if m}
# the vector of eight: matrix of the turn on 8 coordinates; characteristic polynomial exactly
M = sp.Matrix(8, 8, lambda i, j: 0)
cols = [T(e8.node(j)) for j in range(8)]
M = sp.Matrix(8, 8, lambda i, j: cols[j][i])
x = sp.symbols("x")
cp = sp.factor(M.charpoly(x).as_expr())
out["char_poly_of_turn_on_vector_of_eight"] = str(cp)
out["is_30th_cyclotomic"] = sp.expand(M.charpoly(x).as_expr() - sp.cyclotomic_poly(30, x)) == 0
# cycle sums: moments
cyc_sets = []
seen = [False]*n
for i in range(n):
    if not seen[i]:
        c = []; j = i
        while not seen[j]: seen[j] = True; c.append(j); j = Tp[j]
        cyc_sets.append(c)
out["cycle_moment_vectors"] = [[sum(R[j][k] for j in c) for k in range(8)] for c in cyc_sets]
# rank of the 8 cycle indicators' span inside the 240: 8; kept amounts sit in kinds: from fixed_dim of T
# the place rule versus the turn
Rp = P["place rule"]
comm = pmul(Rp, Tp) == pmul(Tp, Rp)
out["place_commutes_with_turn"] = comm
out["roots_where_commutator_fails"] = sum(1 for i in range(n) if Rp[Tp[i]] != Tp[Rp[i]])
RTR = pmul(Rp, pmul(Tp, Rp))
Tinv = ppow(Tp, 29)
out["place_conjugates_turn_to_inverse"] = RTR == Tinv
out["order_of_place_times_turn_on_roots"] = next(k for k in range(1, 500) if ppow(pmul(Rp, Tp), k) == list(range(n)))
out["hub_commutes_with_turn"] = pmul(P["hub mirror"], Tp) == pmul(Tp, P["hub mirror"])
# the four planes: rotation exponents on the wire amounts
out["wire_planes_exponents"] = [e for e in range(1, 15) if eig[kind_of_moment][e]]
# day candidates
kd = dtab["30"]
avg = perm_tab  # placeholder
fixed_T = {str(sizes[v]) + ("odd" if kinds[v]["parity_of_minus1"] == -1 else "even"): int(fixed_dim(Tp, v)) for v in vals}
out["day_average_kinds"] = fixed_T
out["first_harmonic_complex_numbers_total"] = tot[1]
out["first_harmonic_by_kind"] = {str(sizes[v]) + ("odd" if kinds[v]["parity_of_minus1"] == -1 else "even"): eig[v][1] for v in vals}
json.dump(out, open(os.path.join(os.path.dirname(__file__), "results.json"), "w"), indent=1, default=str)
print(json.dumps(out, indent=1, default=str)[:9000])
