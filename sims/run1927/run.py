"""Run 1927: the 70 four-link stages of E16 seen from ours. Exact (sympy/fractions). Form 1 - J on the eight null links."""
import sympy as sp, json, os, itertools
from fractions import Fraction as Fr
HERE = os.path.dirname(os.path.abspath(__file__))
G = sp.eye(8) - sp.ones(8, 8)
vec = lambda S: sp.Matrix([1 if i in S else 0 for i in range(8)])
ip = lambda a, b: (a.T*G*b)[0]
OURS = frozenset(range(4)); w = vec(OURS)
sets = [frozenset(c) for c in itertools.combinations(range(8), 4)]
assert len(sets) == 70
Sm = sp.Matrix.hstack(*[vec({i}) for i in range(4)])
GS = Sm.T*G*Sm
def Pproj(v):                       # orthogonal projection onto span of our four links (form G)
    c = GS.solve(Sm.T*G*v); return Sm*c
out = {"counts": {}, "kinds": {}}
for B in sets:
    k = len(B & OURS); out["counts"][k] = out["counts"].get(k, 0)+1
print("counts by k:", out["counts"])
tab = {}
for k, B in [(4, set(range(4))), (3, {0,1,2,4}), (2, {0,1,4,5}), (1, {0,4,5,6}), (0, {4,5,6,7})]:
    B = frozenset(B); wp = vec(B)
    union = sorted(B | OURS); Bm = sp.Matrix.hstack(*[vec({i}) for i in union])
    gram_u = Bm.T*G*Bm
    Gk = sp.eye(k) - sp.ones(k, k) if k else sp.zeros(0, 0)
    eig = Gk.eigenvals() if k else {}
    sig = (sum(m for e, m in eig.items() if e > 0), sum(m for e, m in eig.items() if e < 0), sum(m for e, m in eig.items() if e == 0))
    gamma = abs(ip(w, wp))/12
    v_rest = sp.sqrt(1-1/gamma**2)
    P = Pproj(wp); M2 = -ip(P, P)/12; Q2 = -ip(wp, wp)/12 - M2   # Q2 = |Q w'|^2 /12 sign: w'^2 = P^2 + Q^2
    Qv = wp - P; Q2 = ip(Qv, Qv)
    E = gamma; M = sp.sqrt(M2)
    p2 = sp.nsimplify(E**2 - M2)
    # shared sheet on our slice: shared lattice x = sum c_i n_i (i shared), observer time s = -w.x/|w|... w.x = -(4-1)... compute drift
    shared = sorted(B & OURS)
    d = {}
    if 0 < k < 4:
        # centre of sheet at time s: x_s = s*(sum shared)/k projected to w-perp at time s: spatial = x - (w.x/w.w) w
        xs = sum((vec({i}) for i in shared), sp.zeros(8, 1))/k       # one unit of sum c = 1 -> s = 1 unit
        spat = xs - (ip(w, xs)/ip(w, w))*w
        # time elapsed: unit time = -(w.x)/|w| in norm of w; speed = |spatial| / (time) ; time measured along w-hat: tau = -w.xs/sqrt(12)
        tau = -ip(w, xs)/sp.sqrt(12)
        d["sheet_drift_speed"] = str(sp.simplify(sp.sqrt(ip(spat, spat))/tau))
        # sheet's own invariant: is the sheet's normal direction ...; spatial dim of sheet on a slice
    d["sheet_slice_dim"] = max(k-1, 0) if k < 4 else 3
    tab[k] = dict(N=out["counts"][k], union_links=len(union), det_union=str(gram_u.det()) if len(union) <= 8 else "",
                  sig_intersection_pos_neg_null=sig, gamma_rest=str(sp.nsimplify(gamma)), v_rest=str(sp.simplify(v_rest)), v_rest_f=float(v_rest),
                  M2_over_m2=str(sp.nsimplify(M2)), M_over_m_f=float(M), Q2=str(Q2), E_over_m=str(sp.nsimplify(E)),
                  p2_over_m2=str(p2), p_over_m_f=float(sp.sqrt(p2)) if p2 >= 0 else None, v_proj=str(sp.simplify(sp.sqrt(1 - M2/E**2))), v_proj_f=float(sp.sqrt(1 - M2/E**2)),
                  proj_norm_sign="time-like" if ip(P, P) < 0 else ("null" if ip(P, P) == 0 else "space-like"), **d)
    print(k, tab[k])
out["kinds"] = tab
# time-like/null/space-like content of the shared lattice: does it contain time-like vectors?
for k in (3, 2, 1, 0):
    Gk = sp.eye(k) - sp.ones(k, k) if k else None
    out["kinds"][k]["shared_contains"] = {3: "time-like, null (3 links), space-like", 2: "time-like, null, space-like (1+1)", 1: "one null line only", 0: "a point only"}[k]
# guide
Ns = {3: 16, 2: 36, 1: 16, 0: 1}
fA = lambda k: Fr(k, 4); fB = lambda k: Fr(1, 2)
rules = {"A (k/4)": fA, "B (4/8)": fB}
Wt = {"W0 = 1": lambda k: Fr(1), "W1 = k/4": lambda k: Fr(k, 4), "W2 = (k/4)^2": lambda k: Fr(k, 4)**2,
      "W3 = gamma^2": lambda k: Fr((16-k), 12)**2, "W4 = M^2/m^2": lambda k: Fr(str(tab[k]["M2_over_m2"]))}
guide = {}
for rn, f in rules.items():
    for wn, W in Wt.items():
        tot = sum(Ns[k]*f(k)*W(k) for k in Ns); fano = 6*f(2)*W(2)
        per = {k: float(Ns[k]*f(k)*W(k)) for k in Ns}
        guide[f"{rn} | {wn}"] = dict(total=str(tot), total_f=float(tot), fano_six=str(fano), fano_f=float(fano), per_k=per)
        print(f"{rn:8s} {wn:14s} total {float(tot):9.4f}  Fano six {float(fano):7.4f}  per k {per}")
out["guide"] = guide
json.dump(out, open(os.path.join(HERE, "results.json"), "w"), indent=1, default=str)
