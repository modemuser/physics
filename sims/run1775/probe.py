"""Run 1775: is a frame number position-like or momentum-like?  Exact integer / Fraction / sympy.

Conventions: E8 nodes 0..7 (0-based) = Mathlib/Bourbaki nodes 1..8 with the Cartan matrix E8lit of
Physics/Billiard/Ten.lean; node 8 the closing node on node 7; nodes 9, 10, 11 continue the chain (E10..E12).
Vectors are coefficient vectors on simple roots; form(v,w) = v^T C w.
"""
from fractions import Fraction as Fr
from itertools import product
import json, sys
import sympy as sp

OUT = {}
def say(*a):
    print(*a); sys.stdout.flush()

E8lit = [[2,0,-1,0,0,0,0,0],[0,2,0,-1,0,0,0,0],[-1,0,2,-1,0,0,0,0],[0,-1,-1,2,-1,0,0,0],
         [0,0,0,-1,2,-1,0,0],[0,0,0,0,-1,2,-1,0],[0,0,0,0,0,-1,2,-1],[0,0,0,0,0,0,-1,2]]

def cartan(n):
    C = [[0]*n for _ in range(n)]
    for i in range(min(n,8)):
        for j in range(min(n,8)):
            C[i][j] = E8lit[i][j]
    for i in range(8, n):
        C[i][i] = 2; C[i][i-1] = C[i-1][i] = -1
    return C

C8, C10, C12 = cartan(8), cartan(10), cartan(12)
def form(C, v, w):
    n = len(C)
    return sum(v[i]*C[i][j]*w[j] for i in range(n) for j in range(n) if C[i][j] and v[i] and w[j])
def pair8(v, w): return form(C8, v, w)
def add(a, b): return tuple(x+y for x, y in zip(a, b))
def sub(a, b): return tuple(x-y for x, y in zip(a, b))
def scal(k, a): return tuple(k*x for x in a)
def unit(n, i): return tuple(1 if j == i else 0 for j in range(n))

# ---- E8 roots (240) by reflections
def refl(C, i, v):
    n = len(C); c = sum(C[i][j]*v[j] for j in range(n))
    return tuple(v[j] - (c if j == i else 0) for j in range(n))
roots = set(unit(8, i) for i in range(8)); frontier = list(roots)
while frontier:
    new = []
    for v in frontier:
        for i in range(8):
            w = refl(C8, i, v)
            if w not in roots: roots.add(w); new.append(w)
    frontier = new
roots = sorted(roots); assert len(roots) == 240
theta = (2,3,4,6,5,4,3,2); assert theta in roots

# =====================================================================================
say("=== Setup E12: delta_j, n_j, M, dual ===")
delta = (2,3,4,6,5,4,3,2,1,0,0,0)
assert all(form(C12, unit(12,i), delta) == 0 for i in range(9))
dl = [delta]
for j in range(3):
    dl.append(add(dl[-1], unit(12, 9+j)))
nlink = [scal(-1, d) for d in dl]
G = [[form(C12, nlink[a], nlink[b]) for b in range(4)] for a in range(4)]
say("Gram of n_j:", G)
assert all(form(C12, unit(12,i), nlink[j]) == 0 for i in range(8) for j in range(4))
Bm = sp.Matrix([list(unit(12,i)) for i in range(8)] + [list(n) for n in nlink]).T  # columns
detB = Bm.det(); say("det of basis (e_1..e_8, n_1..n_4) in simple-root coords:", detB)
detC12 = sp.Matrix(C12).det(); GM = sp.Matrix(G)
say("det C12 =", detC12, " det M =", GM.det(), " Ginv =", GM.inv().tolist())
OUT['setup'] = dict(G=G, detB=int(detB), detC12=int(detC12), detM=int(GM.det()),
                    Ginv=[[str(x) for x in r] for r in GM.inv().tolist()])
Binv = Bm.inv()
def to_e_c(v):
    """E12 coefficient vector -> (E8 part e in simple-root coords, link coefficients c)."""
    co = Binv * sp.Matrix(v)
    return tuple(int(x) for x in co[:8]), tuple(int(x) for x in co[8:])
def from_e_c(e, c):
    v = (0,)*12
    v = add(v, tuple(e) + (0,)*4)
    for j in range(4): v = add(v, scal(c[j], nlink[j]))
    return v
# dual of M: n_j^* = sum_k Ginv_jk n_k  -> check = n_j - w/3
w = tuple(sum(nlink[j][i] for j in range(4)) for i in range(12))
for j in range(4):
    star = [sum(Fr(GM.inv()[j,k].p, GM.inv()[j,k].q)*nlink[k][i] for k in range(4)) for i in range(12)]
    assert star == [Fr(nlink[j][i]) - Fr(w[i], 3) for i in range(12)]
say("n_j^* = n_j - w/3 checked; w.w =", form(C12, w, w))
# coefficient vs pairing on random vectors
import random; random.seed(1775)
for _ in range(200):
    e = random.choice(roots); c = tuple(random.randint(-5,5) for _ in range(4))
    v = from_e_c(e, c); e2, c2 = to_e_c(v); assert (e2, c2) == (tuple(e), c)
    p = [form(C12, v, nlink[j]) for j in range(4)]; T = sum(c)
    assert p == [c[j] - T for j in range(4)]
say("checked on 200 vectors: <v,n_j> = c_j - T, T = sum c (pairings with links are c_j - T)")
# image of the pairings: p = G c ; sum p = -3T
OUT['pairing_rule'] = "<v,n_j> = c_j - T; sum_j <v,n_j> = -3T; c_j = <v, n_j - w/3>"

# =====================================================================================
say("\n=== Part B/D: thirty turns of the nine on E12 = Eichler(delta_1, b) ===")
def reflM(C, i):
    n = len(C); M = sp.eye(n)
    for j in range(n): M[i, j] -= C[i][j]
    return M
def prodM(C, idx):
    n = len(C); M = sp.eye(n)
    for i in idx: M = M * reflM(C, i)
    return M
MF = prodM(C12, [1,2,4,6,8]); MG = prodM(C12, [0,3,5,7])
Mday = MG * MF          # F first (as WebMotion.M_dayStep = M_G9 * M_F)
D1 = Mday**30
Tday = (1,0,0,3,0,2,0,1)
def eichler(dlt, b):
    bb = tuple(b) + (0,)*(12-len(b))
    def f(x):
        xb = form(C12, x, bb); xd = form(C12, x, dlt)
        return add(add(sub(x, scal(xb, dlt)), scal(xd, bb)), scal(-15*xd, dlt))
    return f
def mat_of(f):
    return sp.Matrix([list(f(unit(12, i))) for i in range(12)]).T
sign_found = None
for sgn in (1, -1):
    E1 = mat_of(eichler(dl[0], scal(sgn, Tday)))
    if E1 == D1: sign_found = sgn
say("(G F)^30 on E12 equals Eichler(delta_1, b) with b =", scal(sign_found, Tday) if sign_found else None)
assert sign_found is not None
b8 = scal(sign_found, Tday); OUT['b_E12'] = b8
assert pair8(b8, b8) == 30
# the four days
Dm = [D1]
for j in range(3):
    s = reflM(C12, 9+j); Dm.append(s * Dm[-1] * s)
for j in range(4):
    assert Dm[j] == mat_of(eichler(dl[j], b8)), j
say("D_j = s D_{j-1} s = Eichler(delta_j, b) for j = 1..4 (same b): checked as 12x12 matrices")
# commute?
say("D1 D2 == D2 D1 ?", Dm[0]*Dm[1] == Dm[1]*Dm[0])

# action on light roots n_k + e: change of c and of pairings
tab = {}
for j in range(4):
    for k in range(4):
        for e in roots:
            v = add(nlink[k], tuple(e)+(0,)*4)
            v2 = tuple(int(x) for x in Dm[j]*sp.Matrix(v)) if False else None
    # faster: use the Eichler function
D = [eichler(dl[j], b8) for j in range(4)]
pat = {}
for j in range(4):
    for k in range(4):
        for e in roots:
            v = add(nlink[k], tuple(e)+(0,)*4)
            v2 = D[j](v)
            e1, c1 = to_e_c(v); e2, c2 = to_e_c(v2)
            dc = sub(c2, c1); de = sub(e2, e1)
            p1 = [form(C12, v, nlink[m]) for m in range(4)]; p2 = [form(C12, v2, nlink[m]) for m in range(4)]
            fe = pair8(e, b8)
            # predicted
            exp_dc = [0]*4; exp_dc[j] = fe + (15 if k != j else 0)
            exp_de = b8 if k != j else (0,)*8
            assert list(dc) == exp_dc and de == tuple(exp_de), (j, k, e)
            dp = sub(p2, p1)
            assert dp[j] == 0 and all(dp[m] == -exp_dc[j] for m in range(4) if m != j)
say("Under D_j on n_k + e (all 4x4x240): only c_j moves, by e.b (k = j) or e.b + 15 (k != j);"
    " the E8 part moves by b iff k != j; <v,n_j> unchanged, <v,n_m> (m != j) move by -(change of c_j).")
OUT['day_on_light_roots'] = "dc_j = e.b (+15 off-link), de = b off-link, <v,n_j> fixed"

# Is the day thirty ticks of the walk? Parity of T and step-to-step test
odd = sum(1 for e in roots if pair8(e, b8) % 2)
say("kinds with odd e.b (link-1 walker moved an odd number of links by D_1):", odd, "of 240")
steps = [add(scal(s, nlink[k]), tuple(scal(s, e))+(0,)*4) for k in range(4) for e in roots for s in (1,-1)]
stepset = set(steps)
img = [D[0](st) for st in steps]
n_on = sum(1 for st, im in zip(steps, img) if im in stepset)
n_on_link = sum(1 for st, im in zip(steps, img) if im in stepset and to_e_c(st)[1][0] != 0)
n_fixed = sum(1 for st, im in zip(steps, img) if im == st)
say("D_1 on the 1920 steps +-(n_k+e): to a step:", n_on, "(on link 1:", n_on_link, "), fixed:", n_fixed)
OUT['walk_vs_day'] = dict(odd_eb=odd, steps_to_steps=n_on, on_link1=n_on_link, fixed=n_fixed)

# =====================================================================================
say("\n=== Part A: E10, translations, places, waves ===")
def ofWeb(x, L, f):
    m = (2,3,4,6,5,4,3,2)
    return tuple(x[i] + (f+L)*m[i] for i in range(8)) + (f+L, L)
def xpart(v): m=(2,3,4,6,5,4,3,2); return tuple(v[i]-v[8]*m[i] for i in range(8))
def level(v): return v[9]
def frame(v): return v[8]-v[9]
def nrm10(v): return form(C10, v, v)
def shiftBy(u, v):
    x, L, f = xpart(v), level(v), frame(v)
    return ofWeb(add(x, scal(L, u)), L, f + pair8(x, u) + L*(pair8(u,u)//2))
# form check
for _ in range(300):
    x = tuple(random.randint(-3,3) for _ in range(8)); L = random.randint(-3,3); f = random.randint(-3,3)
    v = ofWeb(x, L, f); assert nrm10(v) == pair8(x,x) - 2*L*f
    assert (xpart(v), level(v), frame(v)) == (x, L, f)
# E8 lattice vectors up to norm 4
lat = {(0,)*8} | set(roots)
for a in roots:
    for c in roots:
        s = add(a, c)
        if pair8(s, s) == 4: lat.add(s)
lat = sorted(lat); say("E8 lattice vectors of norm <= 4:", len(lat))
places = [ofWeb(x, 1, pair8(x,x)//2 - 1) for x in lat]
assert all(nrm10(p) == 2 for p in places)
stackw = [ofWeb(a, 0, n) for a in roots for n in range(-4, 5)]
# pairing stack root (a,0,n) with place (x,1,f): a.x - n
bad = 0
for p in places[:600]:
    x = xpart(p)
    for s in stackw:
        if form(C10, s, p) != pair8(xpart(s), x) - frame(s): bad += 1
say("<(a,0,n),(x,1,f)> = a.x - n on 600 places x 2160 stack roots: failures", bad)
# orthogonal count per place (window n in -4..4 is enough for norm<=4: |a.x| <= 2*... check)
perp_counts = set()
for p in places:
    x = xpart(p); cnt = sum(1 for a in roots if abs(pair8(a, x)) <= 4)
    perp_counts.add(cnt)
say("each place: number of roots a whose wavefront n = a.x lies in the window:", perp_counts)
# translations: what moves
moves = {'L0_x_fixed': True, 'L0_f_shift_x.u': True, 'L1_x_shift_u': True, 'L1_f_follows': True}
for u in roots[:60] + [theta, b8]:
    for s in stackw[::7]:
        t = shiftBy(u, s)
        moves['L0_x_fixed'] &= xpart(t) == xpart(s)
        moves['L0_f_shift_x.u'] &= frame(t) - frame(s) == pair8(xpart(s), u)
    for p in places[::5]:
        t = shiftBy(u, p)
        moves['L1_x_shift_u'] &= xpart(t) == add(xpart(p), u)
        moves['L1_f_follows'] &= frame(t) == pair8(xpart(t), xpart(t))//2 - 1
        # invariance of the wave phase a.x - n under joint translation
    for s in stackw[::11]:
        for p in places[::37]:
            assert form(C10, shiftBy(u, s), shiftBy(u, p)) == form(C10, s, p)
say("translations t_u:", moves, "; pairings of stack roots with places invariant: yes")
OUT['E10_translations'] = moves
# tenth mirror swaps L and f
def mirror10(v): return refl(C10, 9, v)
for _ in range(200):
    x = random.choice(lat); L = random.randint(-3,3); f = random.randint(-3,3)
    v = ofWeb(x, L, f); t = mirror10(v)
    assert (xpart(t), level(t), frame(t)) == (x, f, L)
say("tenth mirror: (x, L, f) -> (x, f, L) checked")
# level and frame as pairings
dV = ofWeb((0,)*8, 0, 1); lV = ofWeb((0,)*8, 1, 0)
for _ in range(200):
    x = random.choice(lat); L = random.randint(-3,3); f = random.randint(-3,3); v = ofWeb(x, L, f)
    assert form(C10, v, dV) == -L and form(C10, v, lV) == -f
say("level = -<v, delta>, frame = -<v, lambda> with lambda = (0,1,0) the null partner (alpha_10 + delta)")

# Additivity in meetings (E9 window, E10 sample, E12 light roots)
cnt9 = 0
st9 = [(a, n) for a in roots for n in range(-2, 3)]
for (a, n) in st9[::3]:
    for (c, m) in st9[::5]:
        if pair8(a, c) == -1:
            s = add(a, c); assert s in roots or s == (0,)*8
            cnt9 += 1
say("E9 meetings checked (pairing -1 => sum is a root at frame n+m):", cnt9)
cnt12 = 0
lr = [(k, e) for k in range(4) for e in roots]
for (k, e) in lr[::7]:
    for (k2, e2) in lr[::11]:
        if k != k2 and pair8(e, e2) == 0:
            v = add(add(nlink[k], tuple(e)+(0,)*4), add(nlink[k2], tuple(e2)+(0,)*4))
            ee, cc = to_e_c(v)
            assert cc == tuple((1 if i in (k, k2) else 0) for i in range(4)) and ee == add(e, e2)
            cnt12 += 1
say("E12 fusions of light roots on two links checked (all coordinates add):", cnt12)

# =====================================================================================
say("\n=== Part B: light-front boost and spectral flow, symbolic ===")
x = sp.Matrix(sp.symbols('x1:9')); v = sp.Matrix(sp.symbols('v1:9'))
L, f, k_ = sp.symbols('L f k')
Cm = sp.Matrix(C8)
dot = lambda a, c: (a.T*Cm*c)[0]
# day on web (Lean day9_action) with T = v, |v|^2 = 30 -> 15 = |v|^2/2
day = (x + L*v, L, f + dot(x, v) + L*dot(v, v)/2)
lf = (x + L*v, L, f + dot(x, v) + L*dot(v, v)/2)   # p_perp -> p_perp + p+ v ; p- -> p- + p_perp.v + p+ v^2/2
inv0 = dot(x, x) - 2*L*f
inv1 = sp.expand(dot(day[0], day[0]) - 2*day[1]*day[2])
say("light-front boost == day map: identical expressions; invariant kept:", sp.simplify(inv1 - inv0) == 0)
# spectral flow: weight lambda -> lambda + k b, L0 -> L0 + lambda.b + k|b|^2/2 ; mode n of J^alpha -> n + alpha.b
say("spectral flow at level k by b: (weight, k, L0) -> (weight + k b, k, L0 + weight.b + k b^2/2): same map with"
    " (x, L, f) = (weight, k, L0); on currents (k = 0) n -> n + alpha.b = the stack day")

# =====================================================================================
say("\n=== Part C: frames a day as charge (out from the hub, Tvec of DayClosedForm) ===")
Tvec = (3,6,8,15,10,6,3,1)
Fw = [(4,1,3,2,0,0,0,0),(-1,1,3,2,0,0,0,0),(-1,1,-2,2,0,0,0,0),(-1,1,-2,-3,0,0,0,0),(-1,-4,-2,-3,0,0,0,0)]
Rw = [(2,3,4,6,5,0,0,0),(2,3,4,6,5,5,0,0),(2,3,4,6,5,5,5,0),(2,3,4,6,5,5,5,5),(-8,-12,-16,-24,-20,-15,-10,-5)]
dotv = lambda a, c: sum(p*q for p, q in zip(a, c))
def Q3(v): return dotv((0,3,0,-4,3,0,0,0), v)           # 3Q, ChargeAbove.elecAVec
def Y6(v): return dotv((0,0,0,-5,6,0,0,0), v)           # 6Y, hypAVec
def T2(v): return dotv((0,2,0,-1,0,0,0,0), v)           # 2 T3L, weakVec
def BL(v): return Fr(-2,3)*v[3] + v[5]                  # B - L (GaugeAnomaliesAndChirality hBL2, x2)
def T3R2(v): return 2*v[4] - v[3] - v[5]
def c1(v): return [pair8(Fw[i], v) for i in range(5)]
def colour5(v): fv = [pair8(F, v) for F in Fw]; return dotv((-2,0,2,0,0), fv)
def room5(v): rv = [pair8(R, v) for R in Rw]; return dotv((2,1,0,-1,-2), rv)
def colour_lab(v): fv = [Fr(pair8(F, v), 5) for F in Fw]; return tuple(fv[:3])
def weak_lab(v): fv = [Fr(pair8(F, v), 5) for F in Fw]; return tuple(fv[3:])
def room_lab(v): rv = [Fr(pair8(R, v), 5) for R in Rw]; return tuple(rv)
ok = all(5*pair8(Tvec, a) == -5*Q3(a) + colour5(a) + room5(a) for a in roots)
say("f = -3Q + colour rung + room rung on all 240:", ok, "; |Tvec|^2 =", pair8(Tvec, Tvec))
# A3 (room/copy) labels: pairings with node 7, node 8 and -theta (the extended node)
def a3lab(v): return (pair8(unit(8,6), v), pair8(unit(8,7), v), pair8(scal(-1, theta), v))
up16 = [a for a in roots if all(a[j] == 0 for j in range(6, 8)) and a[5] == 1]
assert len(up16) == 16
say("A3 labels of the sixteen 'Up' (SlabAt 6 +1):", sorted(set(a3lab(a) for a in up16)))
from collections import defaultdict
groups = defaultdict(list)
for a in roots: groups[a3lab(a)].append(a)
copies = {lab: g for lab, g in groups.items() if len(g) == 16}
say("A3-label classes with 16 roots:", sorted(copies.keys()))
# D5 spinor check: the 16 classes; which are 4 and which 4bar
four = [(1,0,0), (-1,1,0), (0,-1,1), (0,0,-1)]
fourbar = [(-1,0,0), (1,-1,0), (0,1,-1), (0,0,1)]
say("4-weights present:", [l in copies for l in four], " 4bar-weights:", [l in copies for l in fourbar])
upl = a3lab(up16[0]); fam = four if upl in four else fourbar
say("the Up sixteen sits in A3 weight", upl, "of the", "4" if fam is four else "4bar")
# Table of f with names for every root
rows = []
for a in roots:
    rows.append(dict(root=a, f=pair8(Tvec, a), Q=str(Fr(Q3(a), 3)), Y=str(Fr(Y6(a), 6)), T3=str(Fr(T2(a), 2)),
                     BL=str(BL(a)), colour=[str(c) for c in colour_lab(a)], weak=[str(c) for c in weak_lab(a)],
                     room=[str(c) for c in room_lab(a)], colour_rung=str(Fr(colour5(a), 5)),
                     room_rung=str(Fr(room5(a), 5)), A3=a3lab(a)))
json.dump(rows, open('<local-path>', 'w'), indent=0)
# Express f as combination of named directions: colour T3c, H8c (Gauge file), T3L, T3R, B-L, and A3 room (3)
def T3c2(v): return v[0]                      # 2 T3c = c1 v  (GaugeAnomalies twoT3c = c1 v -> v[0]? check below)
named = {
 '3Q': Q3, '2T3L': T2, '2T3R': T3R2, 'B-L': BL,
 'a7': lambda v: pair8(unit(8,6), v), 'a8': lambda v: pair8(unit(8,7), v), 'a0': lambda v: pair8(scal(-1,theta), v),
}
# colour directions from the wires: colour rung itself and the colour difference F0-F1
named['colour_rung'] = lambda v: Fr(colour5(v), 5)
named['colour_F0-F1'] = lambda v: Fr(pair8(Fw[0], v) - pair8(Fw[1], v), 5)
keys = list(named.keys())
A = sp.Matrix([[sp.nsimplify(named[kk](a)) for kk in keys] for a in roots])
y = sp.Matrix([pair8(Tvec, a) for a in roots])
say("rank of named functions on roots:", A.rank())
# minimal: f = -3Q + colour rung + room rung ; room rung in A3 labels?
Ar = sp.Matrix([[named['a7'](a), named['a8'](a), named['a0'](a), Q3(a), T2(a), BL(a), 1] for a in roots])
yr = sp.Matrix([Fr(room5(a), 5) for a in roots])
try:
    sol = (Ar.T*Ar).LUsolve(Ar.T*yr); res = Ar*sol - yr
    say("room rung as combination of (a7, a8, a0, 3Q, 2T3L, B-L, 1):", [sp.nsimplify(s) for s in sol],
        "exact:", all(r == 0 for r in res))
except Exception as ex:
    say("room rung fit failed", ex)
# the 28 at rest, by name
rest = [a for a in roots if pair8(Tvec, a) == 0]
say("roots at rest:", len(rest))
# components by non-orthogonality
comp = []; seen = set()
for a in rest:
    if a in seen: continue
    stack = [a]; c = []
    while stack:
        z = stack.pop()
        if z in seen: continue
        seen.add(z); c.append(z)
        stack += [t for t in rest if t not in seen and pair8(t, z) != 0]
    comp.append(c)
say("components sizes:", sorted(len(c) for c in comp))
restnames = []
for c in sorted(comp, key=len):
    say(" component of", len(c))
    for a in sorted(c):
        nm = dict(root=a, Q=str(Fr(Q3(a),3)), Y=str(Fr(Y6(a),6)), T3=str(Fr(T2(a),2)), BL=str(BL(a)),
                  colour=[str(x_) for x_ in colour_lab(a)], weak=[str(x_) for x_ in weak_lab(a)],
                  room=[str(x_) for x_ in room_lab(a)], A3=a3lab(a))
        restnames.append(nm)
        say("   ", a, "Q", nm['Q'], "Y", nm['Y'], "T3", nm['T3'], "B-L", nm['BL'], "colour", nm['colour'],
            "weak", nm['weak'], "room", nm['room'])
OUT['rest'] = restnames
# SM gauge roots: colour (differences of colour wires, weak 0, room 0), weak, and their f
def is_colour_root(a): return all(x_ == 0 for x_ in weak_lab(a)) and all(x_ == 0 for x_ in room_lab(a))
def is_weak_root(a): return all(x_ == 0 for x_ in colour_lab(a)) and all(x_ == 0 for x_ in room_lab(a)) and any(weak_lab(a))
col = [a for a in roots if is_colour_root(a) and any(colour_lab(a))]
wk = [a for a in roots if is_weak_root(a)]
roomr = [a for a in roots if all(x_ == 0 for x_ in colour_lab(a)) and all(x_ == 0 for x_ in weak_lab(a))]
say("colour roots:", len(col), "f values", sorted(pair8(Tvec, a) for a in col))
say("weak roots:", len(wk), "f values", sorted(pair8(Tvec, a) for a in wk))
say("room roots (colour and weak blind):", len(roomr), "f values", sorted(pair8(Tvec, a) for a in roomr))
# share of f^2 by part: sum_a (a.u)^2 = 60 |u|^2
say("sum f^2 =", sum(pair8(Tvec, a)**2 for a in roots), "; share of -3Q part = 12/30, colour 8/30, room 10/30 (Lean parts_sq)")

# 256 orders: f on each sixteen proportional to Q, Y, B-L ?
Jv = [(2,0,0,0,0,0,0,0),(2,0,4,0,0,0,0,0),(0,-3,0,0,0,0,0,0),(2,3,4,6,0,0,0,0),(2,3,4,6,5,0,0,0),
      (2,3,4,6,5,4,0,0),(2,3,4,6,5,4,3,0),(-2,-3,-4,-6,-5,-4,-3,-2)]
def bvec(e): return tuple(Fr(sum(e[i]*Jv[i][kk] for i in range(8)), 2) for kk in range(8))
outE = (-1,-1,1,1,1,1,1,-1)
assert bvec(outE) == tuple(Fr(t) for t in Tvec)
sixteens = list(copies.values())
charges = {'Q': lambda a: Fr(Q3(a), 3), 'Y': lambda a: Fr(Y6(a), 6), 'B-L': BL, 'T3L': lambda a: Fr(T2(a), 2)}
best = {kk: (Fr(-1), None) for kk in charges}
exact_hits = {kk: 0 for kk in charges}
for e in product((1,-1), repeat=8):
    b = bvec(e)
    for si, S in enumerate(sixteens):
        fv = [sum(Fr(x_) for x_ in []) for _ in []]
        fv = [pair8(b, a) for a in S]
        for kk, ch in charges.items():
            cv = [ch(a) for a in S]
            ff = sum(p*p for p in fv); cc = sum(q*q for q in cv); fc = sum(p*q for p, q in zip(fv, cv))
            if ff == 0 or cc == 0: continue
            cos2 = fc*fc/(ff*cc)
            if cos2 == 1: exact_hits[kk] += 1
            if cos2 > best[kk][0]: best[kk] = (cos2, (e, si, fc/cc))
say("exact proportional hits (order, sixteen) over 256 x", len(sixteens), ":", exact_hits)
for kk, (c2, info) in best.items():
    say("  best squared cosine with", kk, "=", c2, "=", float(c2), "at order", info[0], "sixteen", info[1], "slope", info[2])
OUT['proportional'] = {kk: dict(exact=exact_hits[kk], best_cos2=str(best[kk][0]), order=best[kk][1][0],
                                slope=str(best[kk][1][2])) for kk in charges}
# f on the Up sixteen with names, out from the hub
say("f on the Up sixteen (out from the hub):")
for a in sorted(up16, key=lambda a: pair8(Tvec, a)):
    say("   f", pair8(Tvec, a), "Q", Fr(Q3(a),3), "Y", Fr(Y6(a),6), "B-L", BL(a), "colour", [str(x_) for x_ in colour_lab(a)],
        "colour_rung", Fr(colour5(a),5), "room_rung", Fr(room5(a),5))

# =====================================================================================
say("\n=== Part A on E9: the day on amounts over (alpha, n), periodic mod N ===")
N = 7
# day as permutation; Fourier modes psi_{alpha,k}(beta,n) = [beta=alpha] z^{k n}, z = e^{2 pi i/N}
# P psi (beta, n) = psi(beta, n - f(beta)) = z^{-k f(alpha)} psi : eigenvalue exponent -k f mod N
ok = True
for a in roots[:40]:
    fa = pair8(Tvec, a)
    for kk in range(N):
        vec = {n: (kk*n) % N for n in range(N)}                    # exponents of psi on (a, n)
        img = {(n + fa) % N: vec[n] for n in range(N)}             # (P psi)(a, n + f) = psi(a, n)
        diffs = {(img[n] - vec[n]) % N for n in range(N)}
        ok &= diffs == {(-kk*fa) % N}
say("day on amounts: shifts the frame index by f(alpha) (a translation of n); Fourier modes in n are eigenvectors"
    " with eigenvalue z^{-k f(alpha)}:", ok)

json.dump(OUT, open('<local-path>', 'w'), indent=1, default=str)
say("\nwritten results.json")
