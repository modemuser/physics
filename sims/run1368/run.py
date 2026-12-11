"""Setup copied from run 1367; run 1368: the 64 ordered pairs of hops at rOne (the stack's two 9-dimensional mirrors) against the
split chi -> q chi c. Exact (whole numbers, fractions). One round. From the repo root:

    .venv/bin/python sims/run1367/run.py

Set-up code (frames, quaternion coordinates, L_q, R_q, blocks, copies) is COPIED from sims/run1365/run.py
(importing it would rewrite its results.json).
"""
import itertools, json, os, sys
from fractions import Fraction as F
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))))
from tower import e8, stack  # noqa: E402

pair, ROOTS, RSET = e8.pair, e8.ROOTS, e8.ROOTSET
OUT = {}
def say(k, v):
    OUT[k] = v; print(k, ":", v)

F_v0 = [(0,1,0,0,-1,0,0,0),(0,1,0,0,1,0,0,0),(0,1,0,2,1,0,0,0),(0,1,2,2,1,0,0,0)]
rOne, rI, rJ, rK = (0,1,0,0,0,0,0,0),(0,0,1,0,0,0,0,0),(0,0,0,0,-1,0,0,0),(0,1,1,2,1,0,0,0)
UNITS = [rOne, rI, rJ, rK]
EIGHT = [(1,0,0),(-1,0,0),(1,1,0),(-1,-1,0),(1,1,1),(-1,-1,-1),(-3,-2,-1),(3,2,1)]
FIRST = [v for v in ROOTS if v[0]==0 and v[5]==0 and v[6]==0 and v[7]==0]
SECOND = [v for v in ROOTS if all(pair(v,r)==0 for r in FIRST)]
def dpat(fr, v): return tuple(pair(v,u) for u in fr)
def prod(p):
    o = 1
    for x in p: o *= x
    return o
def block(v):
    if v in FIRST: return "F"
    if v in SECOND: return "S"
    p = dpat(F_v0, v)
    if sorted(abs(x) for x in p) == [0,0,0,2]: return 0
    assert all(abs(x)==1 for x in p)
    return 1 if prod(p)==1 else 2
trip = lambda v: (v[5],v[6],v[7])
COPY = {t: [v for v in ROOTS if trip(v)==t] for t in EIGHT}
def qcoords(v): return tuple(F(pair(v,r),2) for r in UNITS)
def qmul(a,b):
    return (a[0]*b[0]-a[1]*b[1]-a[2]*b[2]-a[3]*b[3], a[0]*b[1]+a[1]*b[0]+a[2]*b[3]-a[3]*b[2],
            a[0]*b[2]-a[1]*b[3]+a[2]*b[0]+a[3]*b[1], a[0]*b[3]+a[1]*b[2]-a[2]*b[1]+a[3]*b[0])
def qconj(a): return (a[0],-a[1],-a[2],-a[3])
def qbasis(m): return tuple(F(int(m==n)) for n in range(4))
def mat4(f):
    cols = [f(qbasis(m)) for m in range(4)]
    return [[cols[n][m] for n in range(4)] for m in range(4)]
def mul(A,B): return [[sum(A[i][k]*B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]
def app4(A,x): return tuple(sum(A[m][n]*x[n] for n in range(4)) for m in range(4))
I4 = [[F(int(i==j)) for j in range(4)] for i in range(4)]
neg4 = lambda A: [[-x for x in r] for r in A]
QU = {"i": qbasis(1), "j": qbasis(2), "k": qbasis(3)}
L4 = {q: mat4(lambda x,u=u: qmul(u,x)) for q,u in QU.items()}
R4 = {q: mat4(lambda x,u=u: qmul(x,u)) for q,u in QU.items()}
NINE = {}
for q in "ijk":
    for c in "ijk":
        for s in (1,-1):
            A = mul(L4[q], R4[c])
            NINE[(("+" if s>0 else "-")+q, c)] = A if s>0 else neg4(A)
def which_nine(A):
    return [f"{s}: x -> {q[1]} x {c}" if False else f"{q} x {c}" for (q,c),B in NINE.items() if B==A]
def qname(p):
    names = {}
    for sgn in (1,-1):
        for nm,u in (("1",(1,0,0,0)),("i",(0,1,0,0)),("j",(0,0,1,0)),("k",(0,0,0,1))):
            names[tuple(F(sgn*x) for x in u)] = ("+" if sgn>0 else "-")+nm
    return names.get(tuple(p)) or "(" + ",".join(str(x) for x in p) + ")"

# ================= run 1368 =================
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
HALVES = [r for r in FIRST if pair(r, rOne)==1]
emb = lambda t: tuple(sum(t[m]*(rI,rJ,rK)[m][i] for m in range(3)) for i in range(8))
def tcoord(d):
    for t in itertools.product((-1,0,1),repeat=3):
        if emb(t)==d: return t
def N(v): return qcoords(v)
def refl4(n):
    q = N(n)
    return mat4(lambda x: tuple(x[m]-2*sum(x[k]*q[k] for k in range(4))*q[m] for m in range(4)))
def tstr(t): return "(" + ",".join(map(str,t)) + ")"
AX = "ijk"
def nine_name(A):
    for (q,c),B in NINE.items():
        if B==A: return q[0]+" "+q[1]+" x "+c    # e.g. "+ i x j": x -> +i x j
    return None
# lines of half blocks in each copy
def lines_of(tc, b):
    H = [v for v in COPY[tc] if block(v)==b]
    L = {}
    for v in H:
        q = qcoords(v); nq = tuple(-x for x in q)
        key = max(q, nq); L[key] = key
    return sorted(L)
def apply_line_perm(A, lines):
    idx = {}
    out = []
    for l in lines:
        im = app4(A, l)
        found = None
        for k, m in enumerate(lines):
            if im == m: found = (k, 1)
            if im == tuple(-x for x in m): found = (k, -1)
        out.append(found)
    return out
rows = []
for n in HALVES:
    for n2 in HALVES:
        t = tcoord(tuple(a-b for a,b in zip(n,n2)))
        if sum(x!=0 for x in t) != 2: continue
        A = mul(refl4(n2), refl4(n))
        assert mul(A,A)==I4
        # frame change at the place (FairHops item 4): 2 - pair(n,n2)
        fr = 2 - pair(n,n2)
        perms = {}
        for tc in EIGHT:
            for b in (1,2):
                P = apply_line_perm(A, lines_of(tc,b))
                perms[(tc,b)] = P
        rows.append({"n":n,"n2":n2,"e":t,"A":A,"name":nine_name(A),"frame":fr,"perms":perms,
                     "Nn":tuple(str(x) for x in N(n)),"Nn2":tuple(str(x) for x in N(n2))})
assert len(rows)==24
by = {}
for r in rows: by.setdefault(r["e"],[]).append(r)
assert len(by)==12 and all(len(v)==2 for v in by.values())
table = {}
for e, rs in sorted(by.items()):
    table[tstr(e)] = {"maps": sorted(r["name"] for r in rs), "frames": [r["frame"] for r in rs],
        "pair_halves": [[r["Nn"], r["Nn2"]] for r in rs],
        "line_perm_copy100_blocks": {str(b): [r["perms"][((1,0,0),b)] for r in rs] for b in (1,2)}}
OUT = {"table": table}
# function of e? same set for e and -e
func = all(sorted(r["name"] for r in by[e]) == sorted(r["name"] for r in by[tuple(-x for x in e)]) for e in by)
OUT["set_of_maps_is_function_of_e_and_same_for_minus_e"] = func
# expected: e = s a + t b, maps sigma a x b, sigma b x a, sigma = + iff s t > 0
expected_ok = True
for e, rs in by.items():
    ax = [i for i in range(3) if e[i]!=0]; a,b = ax; s,t = e[a], e[b]; sg = "+" if s*t>0 else "-"
    want = sorted([sg+" "+AX[a]+" x "+AX[b], sg+" "+AX[b]+" x "+AX[a]])
    expected_ok &= (sorted(r["name"] for r in rs)==want)
OUT["maps_are_sigma_a_x_b_and_sigma_b_x_a_with_sigma_=_sign(s t)"] = expected_ok
# do all maps keep the lines (signed permutation) in all copies and blocks? and do all 8 copies see the same signed perm?
OUT["all_perm_lines_all_copies"] = all(p is not None and None not in p for r in rows for p in r["perms"].values())
same = all(len({str(r["perms"][(tc,b)]) for tc in EIGHT})==1 for r in rows for b in (1,2))
OUT["same_line_perm_in_all_8_copies_per_block(index by sorted line list)"] = same
# are the four lines orthogonal frames in the quaternion coordinates?
def gram_ok(tc,b):
    L = lines_of(tc,b)
    return len(L)==4 and all(sum(L[i][k]*L[j][k] for k in range(4))==(0 if i!=j else sum(x*x for x in L[i])) for i in range(4) for j in range(4))
OUT["lines_orthogonal_frames_all_copies_blocks"] = all(gram_ok(tc,b) for tc in EIGHT for b in (1,2))
# frame difference between the two pairs of one e
OUT["frame_same_for_both_pairs_and_all"] = all(len(set(r["frame"] for r in rs))==1 and rs[0]["frame"]==2 for rs in by.values())
# what tells them apart: the halves taken first; record: for pair type 'a x b' with a<b which unit is first
tell = {}
for e, rs in sorted(by.items()):
    tell[tstr(e)] = [(r["name"], "first half n=" + str(r["Nn"]), "second n'=" + str(r["Nn2"])) for r in rs]
OUT["pairs_told_apart_by_halves"] = tell
# does the map depend on the line basis? is p x q structure: p = n2 n^-1, q = n^-1 n2
# ---------- the walk
# matrices (integers), complex amplitudes
def toint(A): return np.array([[int(x) for x in r] for r in A], dtype=np.int64)
DIRS = [(a,b,sg) for (a,b) in ((0,1),(0,2),(1,2)) for sg in (1,-1)]   # e = a + sg b   (6 directions)
def evec(d):
    a,b,sg = d; v = [0,0,0]; v[a] = 1; v[b] = sg; return tuple(v)
def S_of(e, typ):
    rs = by[e]
    ax = [i for i in range(3) if e[i]!=0]; a,b = ax
    want = ("+" if e[a]*e[b]>0 else "-") + " " + (AX[a]+" x "+AX[b] if typ==1 else AX[b]+" x "+AX[a])
    return toint(next(r["A"] for r in rs if r["name"]==want))
S = {(d,typ): S_of(evec(d),typ) for d in DIRS for typ in (1,2)}
# first order: H(p) = sum_k eps_k (p.e_k) S_k ; matrices C_x, C_y, C_z with H = p_x C_x + p_y C_y + p_z C_z
def Cs(choice):
    C = [np.zeros((4,4),dtype=np.int64) for _ in range(3)]
    for d, eps, typ in choice:
        e = evec(d)
        for typ_ in ((1,),(2,),(1,2))[typ]:
            for k in range(3): C[k] += eps*e[k]*S[(d,typ_)]
    return C
I = np.eye(4,dtype=np.int64)
def classify(C):
    # H^2 = sum p_k p_l (C_k C_l + C_l C_k)/2 ; need scalar for all k,l
    Q = {}
    for k in range(3):
        for l in range(k,3):
            M = C[k]@C[l] + C[l]@C[k]
            if not np.array_equal(M, (M[0,0])*I): return None
            Q[(k,l)] = int(M[0,0])
    return Q
survive = []; nzero = 0; tot = 0
for eps in itertools.product((1,-1), repeat=6):
    for typ in itertools.product((0,1,2), repeat=6):
        tot += 1
        choice = [(DIRS[i], eps[i], typ[i]) for i in range(6)]
        C = Cs(choice)
        if all(not c.any() for c in C): nzero += 1; continue
        Q = classify(C)
        if Q is not None: survive.append((eps, typ, Q))
OUT["n_choices"] = tot; OUT["n_choices_H_zero"] = nzero
OUT["n_survivors_H2_scalar"] = len(survive)
def isotropic(Q): # H^2 = c|p|^2 : Q[kk] equal, Q[kl]=0 (k!=l) (M = 2 q_kl for k<l ... M=C_kC_l+C_lC_k)
    return Q[(0,0)]==Q[(1,1)]==Q[(2,2)] and Q[(0,1)]==Q[(0,2)]==Q[(1,2)]==0 and Q[(0,0)]!=0
iso = [s for s in survive if isotropic(s[2])]
OUT["n_isotropic_dirac_cone"] = len(iso)
OUT["survivor_examples"] = [{"eps":s[0],"typ":s[1],"Q":{str(k):v for k,v in s[2].items()}} for s in survive[:5]]
OUT["isotropic_examples"] = [{"eps":s[0],"typ":s[1],"Q":{str(k):v for k,v in s[2].items()}} for s in iso[:5]]
# the speed squared among isotropic (H^2 = (Q00/2)|p|^2)
OUT["isotropic_speed_squared_set"] = sorted({s[2][(0,0)]//2 for s in iso})
# the typ pattern of isotropic ones
OUT["isotropic_typ_set"] = sorted({s[1] for s in iso})[:20]
# ---- spectrum anisotropy of H for each choice (floats): ratio of the largest to smallest of max|eig|/|p| over directions
rng = np.random.default_rng(1368)    # fixed seed, directions only
dirs = rng.normal(size=(200,3)); dirs /= np.linalg.norm(dirs,axis=1)[:,None]
dirs = np.vstack([dirs, np.eye(3), [[1,1,0],[1,0,1],[0,1,1],[1,1,1]]/np.sqrt([[2],[2],[2],[3]])])
def spread(C):
    mx = []; zero_dirs = 0
    for d in dirs:
        H = sum(d[k]*C[k] for k in range(3)).astype(float)
        ev = np.linalg.eigvalsh((H+H.T)/2) if np.allclose(H,H.T) else None
        if ev is None: ev = np.sort(np.abs(np.linalg.eigvals(H)))   # H real: S involutions; H need not be symmetric
        m = np.max(np.abs(ev)); mx.append(m)
    mx = np.array(mx)
    return mx.min(), mx.max()
sp = {}
# summary over all choices with H != 0: how many have a direction with H = 0 (flat) and distribution of max/min
flat = 0; ratios = []
for eps in itertools.product((1,-1), repeat=6):
    for typ in itertools.product((0,1,2), repeat=6):
        pass
# (the full spread scan is done only for the choices below to keep it cheap)
sel = {"type1_only_all_eps_plus": ((1,)*6, (0,)*6), "type2_only_all_eps_plus": ((1,)*6,(1,)*6), "both_all_eps_plus": ((1,)*6,(2,)*6)}
for k,(eps,typ) in sel.items():
    C = Cs([(DIRS[i],eps[i],typ[i]) for i in range(6)])
    lo,hi = spread(C)
    sp[k] = {"min_over_dirs": float(lo), "max_over_dirs": float(hi), "C": [c.tolist() for c in C]}
OUT["spread_examples_floats"] = sp
# how many of all choices have min over directions ~0 while max>0 (flat directions) -- floats, sampled with fixed seed
rs2 = np.random.default_rng(7)
samp = []
for _ in range(2000):
    eps = tuple(int(x) for x in rs2.choice((1,-1),size=6)); typ = tuple(int(x) for x in rs2.choice((0,1,2),size=6))
    C = Cs([(DIRS[i],eps[i],typ[i]) for i in range(6)])
    if all(not c.any() for c in C): samp.append(("zero",)); continue
    lo,hi = spread(C); samp.append(("flat" if lo < 1e-9 else ("iso" if hi-lo<1e-9 else "aniso"),))
from collections import Counter
OUT["sample2000_floats_flat_iso_aniso_zero"] = dict(Counter(s[0] for s in samp))
# the commutation structure of the six splits (type 1 and 2), exact
names = [(d,t) for d in DIRS for t in (1,2)]
comm = {}
for (x,y) in itertools.combinations(names,2):
    M = S[x]@S[y]; Nn = S[y]@S[x]
    rel = "commute" if np.array_equal(M,Nn) else ("anticommute" if np.array_equal(M,-Nn) else "neither")
    comm.setdefault(rel,0); comm[rel]+=1
OUT["pair_relations_among_the_12_maps_(66 pairs)"] = comm
# ---------- the full step (floats)
def Wmove(order, eps, typ, p, inverse=False):
    # order: list of (dir index); each move: exp(-i eps (p.e) S) for hand 1; hand 2: inverse product
    W = np.eye(4,dtype=complex)
    mats = []
    for i in order:
        d = DIRS[i]; e = np.array(evec(d)); th = eps[i]*float(np.dot(p,e))
        for typ_ in ((1,),(2,),(1,2))[typ[i]]:
            Sm = S[(d,typ_)].astype(float)
            mats.append(np.cos(th)*np.eye(4) - 1j*np.sin(th)*Sm)
    for M in mats: W = M@W       # first listed move applied first
    return W
def step_matrix(W, a):
    Wi = np.linalg.inv(W)
    return np.block([[np.cos(a)*W, -np.sin(a)*Wi],[np.sin(a)*W, np.cos(a)*Wi]])
def phases(V): return np.sort(np.angle(np.linalg.eigvals(V)))
# old walk (hand = quaternion, i -> -i s_x style 2x2 complex), step matrix 4x4
s1 = np.array([[0,1],[1,0]],dtype=complex); s2 = np.array([[0,-1j],[1j,0]]); s3 = np.array([[1,0],[0,-1]],dtype=complex)
qi, qj, qk = -1j*s1, -1j*s2, -1j*s3     # i j = k : (-i s1)(-i s2) = - s1 s2 = -i s3 = qk ok
def qx_(t): return np.cos(t)*np.eye(2) - np.sin(t)*qi
def qy_(t): return np.cos(t)*np.eye(2) - np.sin(t)*qj
def qz_(t): return np.cos(t)*np.eye(2) - np.sin(t)*qk
def old_step(p, a):
    w = qx_(p[0])@qy_(p[1])@qz_(p[2]); wi = np.linalg.inv(w)
    return np.block([[np.cos(a)*w, -np.sin(a)*wi],[np.sin(a)*w, np.cos(a)*wi]])
OUT["old_walk_symbol_floats"] = {}
for a in (0.0, 0.2):
    for eps_ in (0.01, 0.02):
        p = eps_*np.array([1,0,0])
        OUT["old_walk_symbol_floats"][f"a={a},|p|={eps_},dir=x"] = [float(x) for x in phases(old_step(p,a))]
# compare ours on selected combos, first the isotropic ones if any, else type1/type2/both with all eps +, in fixed order of the six directions
def lawtest(eps, typ, order, label):
    res = {}
    for a in (0.0, 0.2):
        for dname, d in (("x",(1,0,0)),("y",(0,1,0)),("z",(0,0,1)),("xy",(1,1,0)),("xyz",(1,1,1))):
            d = np.array(d,dtype=float); d/=np.linalg.norm(d)
            for e_ in (0.01, 0.02):
                V = step_matrix(Wmove(order,eps,typ,e_*d), a)
                assert np.allclose(V@V.conj().T, np.eye(8), atol=1e-9)
                ph = phases(V)
                res[f"a={a},dir={dname},|p|={e_}"] = [round(float(x),6) for x in ph]
    return res
order0 = list(range(6))
sel2 = {"type1_eps+": ((1,)*6,(0,)*6), "type2_eps+": ((1,)*6,(1,)*6), "both_eps+": ((1,)*6,(2,)*6)}
OUT["walk_phases_floats"] = {k: lawtest(eps,typ,order0,k) for k,(eps,typ) in sel2.items()}
if iso:
    s = iso[0]
    OUT["walk_phases_floats"]["first_isotropic_choice"] = lawtest(s[0], s[1], order0, "iso")
# unitarity of the fair mix: average of the six moves (floats)
p = np.array([0.3,0.2,0.1])
avg = sum(Wmove([i],(1,)*6,(0,)*6,p) for i in range(6))/6
OUT["fair_mix_average_of_six_moves_unitary"] = bool(np.allclose(avg@avg.conj().T, np.eye(4), atol=1e-9))
OUT["fair_mix_singular_values_floats"] = [round(float(x),4) for x in np.linalg.svd(avg)[1]]
json.dump(OUT, open(os.path.join(HERE,"results.json"),"w"), indent=1, default=str)
for k,v in OUT.items():
    if k not in ("table","walk_phases_floats","pairs_told_apart_by_halves"): print(k, ":", v)
print("table sample:", list(table.items())[:2])

# ---------- extra (one round): subsets of the six directions, and the flat x direction under all 720 orders
sub_surv = 0; sub_tot = 0; sub_iso = 0
for eps in itertools.product((1,-1), repeat=6):
    for typ in itertools.product((None,0,1,2), repeat=6):
        if all(t is None for t in typ): continue
        ch = [(DIRS[i], eps[i], typ[i]) for i in range(6) if typ[i] is not None]
        C = Cs(ch)
        if all(not c.any() for c in C): continue
        sub_tot += 1
        Q = classify(C)
        if Q is not None:
            sub_surv += 1; sub_iso += isotropic(Q)
OUT["subsets_of_directions_n_choices_H_nonzero"] = sub_tot
OUT["subsets_n_H2_scalar"] = sub_surv; OUT["subsets_n_isotropic"] = sub_iso
flat = {}
for k,(eps,typ) in sel2.items():
    mx = {}
    for order in itertools.permutations(range(6)):
        for e_ in (0.01, 0.02):
            V = step_matrix(Wmove(list(order),eps,typ,np.array([e_,0,0])), 0.0)
            ph = phases(V); mx.setdefault(e_, 0.0); mx[e_] = max(mx[e_], float(np.max(np.abs(ph))))
    flat[k] = mx
OUT["x_direction_max_phase_over_720_orders_floats"] = flat
json.dump(OUT, open(os.path.join(HERE,"results.json"),"w"), indent=1, default=str)
print("subsets", sub_tot, sub_surv, sub_iso); print("flat x", flat)

# rank of the quadratic form q(p) among the subset choices with H^2 scalar (exact)
ranks = Counter(); best = None
for eps in itertools.product((1,-1), repeat=6):
    for typ in itertools.product((None,0,1,2), repeat=6):
        if all(t is None for t in typ): continue
        ch = [(DIRS[i], eps[i], typ[i]) for i in range(6) if typ[i] is not None]
        C = Cs(ch)
        if all(not c.any() for c in C): continue
        Q = classify(C)
        if Q is None: continue
        M = np.array([[Q[(min(k,l),max(k,l))] for l in range(3)] for k in range(3)])
        # M_kl = C_kC_l + C_lC_k scalar; q(p) = (1/2) p M p
        r = int(np.linalg.matrix_rank(M)); ranks[r] += 1
        if best is None or r > best[0]: best = (r, ch, M.tolist())
OUT["subsets_H2_scalar_rank_of_q"] = dict(ranks)
OUT["subsets_best_rank_example"] = {"rank": best[0], "choice": [(d, e, t) for d, e, t in best[1]], "M": best[2]}
json.dump(OUT, open(os.path.join(HERE,"results.json"),"w"), indent=1, default=str)
print("ranks", dict(ranks), best[2])
