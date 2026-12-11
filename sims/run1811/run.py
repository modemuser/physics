"""Run 1811: what is it to be at rest in another cut (exact). Head of sims/run1809/run.py exec'd."""
import sys, io, contextlib
src = open('<local-path>').read().split("# ===================================================================== 1")[0]
with contextlib.redirect_stdout(io.StringIO()):
    exec(src)
OUT.clear()
import sympy as sp
from fractions import Fraction as Fr
import base
from base import copy_of as cof, name as nm
RES = {}
def ipF(x, y): return Fr(F(x) @ Cn @ F(y))
def S_(x): return str(Fr(x))
def sq(x):  # exact sqrt of rational as string
    x = sp.Rational(x.numerator, x.denominator) if isinstance(x, Fr) else sp.nsimplify(x); return str(sp.sqrt(x))
# tau Gram (our copies)
Tg = [[ipF(Tn[i], Tn[j]) for j in range(4)] for i in range(4)]
say("Gram of tau_1..4:", [[S_(x) for x in r] for r in Tg])
Tg_inv = sp.Matrix(4, 4, lambda i, j: sr(Tg[i][j])).inv()
def tau_coords(lam):
    pr = sp.Matrix([sr(ipF(lam, Tn[j])) for j in range(4)])
    t = Tg_inv * pr
    rec = sum((t[j] * sp.Matrix([sr(Fr(x)) for x in Tn[j]]) for j in range(4)), sp.zeros(12, 1))
    ok = all(rec[i] == sr(Fr(lam[i])) for i in range(12))
    return [Fr(int(sp.numer(x)), int(sp.denom(x))) for x in t], ok
def tau_str(t):
    s = " ".join(("%+s·τ%d" % (x, j + 1)) for j, x in enumerate(t) if x != 0)
    return s or "0"
def pl_norm(c): T = sum(c); return sum(x * x for x in c) - T * T   # <x,x> for x = sum c_j n_j  (n_i.n_j = -1)
def cs(c): return "(" + ",".join(S_(x) for x in c) + ")"
perm = {}
import itertools
sigma_perm_ = sigma_perm
Sreps = {3: (1, 4, 5, 6), 2: (1, 2, 4, 5), 1: (1, 2, 3, 4)}
w12 = Fr(12)
# ======================================================= 0 classification
say("\n=== 0. classification: k = |S cap {4..7}|, shared generation seats = 3 - |S cap {1,2,3}| = k-1")
for S in subsets:
    k = kof(S); assert len(set(S) & {1, 2, 3}) == 4 - k
say("   checked for all 35 S: |S cap {1,2,3}| = 4 - k, so shared generations (seats 1,2,3 outside S) = 3-(4-k) = k-1")
# ======================================================= 1 world-lines
say("\n=== 1. world-line of a body at rest in S: four hops n_{S,a} = sigma_S(n_j), written in our terms")
R1 = {}
speeds1794 = {"3 shared": Fr(5, 13), "2 shared": "sqrt13/7", "1 shared": Fr(3, 5), "0 shared": "sqrt7/4"}
for k, S in Sreps.items():
    pm = sigma_perm(S)
    say(f"S={S} (k={k}, shares {k-1} generations): hop j = sigma_S(n_j), our link seat 3+j -> S seat {[pm[3+j]+1 for j in range(4)]}")
    tot_c = [Fr(0)] * 4; tot_lam = [Fr(0)] * 12; rows = []
    for j in range(4):
        v = Msig[S] @ Nn[j]; c, lam = decf(v)
        t, ok = tau_coords(lam); assert ok
        l2 = lam2(lam)
        isroot = (l2 == 2)
        rows.append(dict(j=j + 1, links=[str(x) for x in c], label_tau=tau_str(t), label_norm=str(l2), root=isroot, T=str(sum(c))))
        say(f"   hop {j+1}: our link part {cs(c)} (T={S_(sum(c))}, norm {pl_norm(c)}); label {tau_str(t)} (norm {l2}, {'a ROOT' if isroot else 'not a root'})")
        for i in range(4): tot_c[i] += c[i]
        for i in range(12): tot_lam[i] += lam[i]
    # round
    wS = Msig[S] @ w_i
    assert all(sum(Msig[S] @ Nn[j] for j in range(4)) == wS)
    cw, lw = decf(wS)
    a = -ipF(w_i, wS) / w12
    T = sum(cw)
    link_norm = pl_norm(cw)               # <x,x>, x = a w + s
    s2 = link_norm + w12 * a * a           # |s|^2
    lamn = lam2(lw)
    assert cw == tot_c and -w12 + 0 == ipF(wS, wS)
    assert -w12 * a * a + s2 + lamn == -12
    s_coef = [cw[i] - a for i in range(4)]
    t, ok = tau_coords(lw); assert ok
    v_proj2 = s2 / (w12 * a * a); v_boost2 = 1 - 1 / (a * a)
    ts = tau_str(t)
    say(f"   ROUND = w_S: links {cs(cw)} = {S_(a)} w + s, s coefficients {cs(s_coef)}; T = {S_(T)} = 4a; label {ts}; |label|^2 = {lamn}; |s|^2 = {S_(s2)}")
    say(f"   speed in our space |s|/(a sqrt12) = sqrt({S_(v_proj2)}) = {sq(v_proj2)} = {float(v_proj2)**.5:.4f}; if all a boost: sqrt({S_(v_boost2)}) = {float(v_boost2)**.5:.4f}")
    # lattice-time speed: our T-displacement per S-T: ratio
    v_lam2 = lamn / (w12 * a * a)
    say(f"   speed along the copies (label) |lambda|/(a sqrt12) = sqrt({S_(v_lam2)}) = {sq(v_lam2)}; v_s^2 + v_lam^2 = {S_(v_proj2 + v_lam2)} = 1 - 1/a^2 = {S_(v_boost2)}")
    R1[k] = dict(S=S, hops=rows, a=str(a), s2=str(s2), label_norm=str(lamn), label=ts, T=str(T), links=[str(x) for x in cw],
                 speed=sq(v_proj2), speed_f=float(v_proj2) ** .5, boost=sq(v_boost2), boost_f=float(v_boost2) ** .5)
RES["item1"] = R1
say("   run 1794 speeds (E16 kinds sharing 3,2,1,0 links): 5/13=%.4f, sqrt13/7=%.4f, 3/5=%.4f, sqrt7/4=%.4f" % (5/13, 13**.5/7, .6, 7**.5/4))
mine = {k: R1[k]["speed_f"] for k in R1}; mine_b = {k: R1[k]["boost_f"] for k in R1}
ref = [5/13, 13**.5/7, .6, 7**.5/4, 1/10**.5, 115**.5/23, 1/3**.5]
say("   any equal (to 1e-9)?", any(abs(m - r) < 1e-9 for m in list(mine.values()) + list(mine_b.values()) for r in ref))

# ======================================================= 2 label drift
say("\n=== 2. a particle of S at rest: sigma_S(e_L) + m n_{S,a}, m=0..4, written as (our label, our place)")
eL = None
for v in R8:
    if cof(v) == 1 and nm(v) == 'e': eL = I(ext(v)); break
say("e_L (copy 1 electron root) found:", eL is not None)
R2 = {}
for k, S in Sreps.items():
    base_v = Msig[S] @ eL
    cb, lb = decf(base_v)
    say(f"S={S} (k={k}): sigma_S(e_L) = (our label norm {lam2(lb)}, our place {cs(cb)})")
    tabS = {}
    for a in range(4):
        nS = Msig[S] @ Nn[a]
        say(f"   along S-link {a+1} (our terms: {cs(decf(nS)[0])} + label of norm {lam2(decf(nS)[1])}):")
        for m in range(0, 5):
            v = base_v + m * nS
            r = classify_i(tuple(int(x) for x in v))
            c, lam = decf(v); l2 = lam2(lam); pn_ = pl_norm(c); T = sum(c)
            assert l2 == 2 - pn_ and r == 'real'
            nz = [x for x in c if x != 0]
            ab = ""
            if len(nz) == 2: ab = f" two-link a*b={S_(nz[0]*nz[1])}, (label norm/2 - 1)={S_(Fr(l2)/2-1)}"
            say(f"     m={m}: our place {cs(c)}  T={S_(T)}  tau^2=-<x,x>={S_(-pn_)}  label norm {l2} (=2+tau^2: {l2 == 2 - pn_}){ab}")
            tabS[(a + 1, m)] = dict(c=[str(x) for x in c], T=str(T), tau2=str(-pn_), label_norm=str(l2))
    R2[k] = {f"{a}_{m}": v for (a, m), v in tabS.items()}
    # staircase (four hops in turn)
    v = base_v.copy(); st = []
    for a in range(4):
        v = v + Msig[S] @ Nn[a]
        r = classify_i(tuple(int(x) for x in v)); c, lam = decf(v)
        st.append((r, cs(c), lam2(lam)))
    say(f"   staircase sigma_S(e_L) + first t hops (t=1..4) classify / our place / label norm: {st}")
    R2[k]["staircase"] = [list(map(str, x)) for x in st]
RES["item2"] = R2

# ======================================================= 3 our electron in S's description
say("\n=== 3. our electron e_L + m n_j in S's description: (S-label norm, S-place in S's links)")
R3 = {}
def S_desc(S, v):
    c, lam = decf(Minv[S] @ v); return c, lam2(lam), pl_norm(c)
for k, S in Sreps.items():
    R3[k] = {}
    for j in range(4):
        say(f"S={S} (k={k}), our link {j+1}:")
        for m in range(0, 5):
            v = eL + m * Nn[j]
            c, l2, pn_ = S_desc(S, v)
            nz = [x for x in c if x != 0]
            kind = cat(c, l2)
            say(f"     m={m}: S-place {cs(c)} (S-lattice T={S_(sum(c))}, tau_S^2={S_(-pn_)}), S-label norm {l2} = 2+tau_S^2: {l2 == 2 - pn_}; {kind}")
            R3[k][f"{j+1}_{m}"] = dict(c=[str(x) for x in c], l2=str(l2), kind=kind)
RES["item3"] = R3
# summary: for each class, number of (j,m) with S-particle
for k, S in Sreps.items():
    cnt = {}
    for j in range(4):
        cnt[j + 1] = sum(1 for m in range(0, 5) if R3[k][f"{j+1}_{m}"]["kind"] in ("origin",) or R3[k][f"{j+1}_{m}"]["kind"].startswith("axis"))
    say(f"   k={k}: along our link j, number of m in 0..4 at which e_L+m n_j is an S-particle (S-root label on an S-axis):", cnt)
    RES.setdefault("item3_counts", {})[k] = cnt

# ======================================================= 4 shared null line
say("\n=== 4. shared null directions between cuts: intersection of link spans")
def linkspan(S): return sp.Matrix([[sr(Fr(int(x))) for x in (Msig[S] @ Nn[j])] for j in range(4)])
def inter(S1, S2):
    A = linkspan(S1); B = linkspan(S2)
    d = A.rank() + B.rank() - sp.Matrix.vstack(A, B).rank()
    return d
R4 = {}
cls_pairs = {}
for S1, S2 in itertools.combinations(subsets, 2):
    ov = len(set(S1) & set(S2)); cls_pairs.setdefault(ov, []).append((S1, S2))
for ov in sorted(cls_pairs):
    ds = Counter(inter(*p) for p in cls_pairs[ov][:40])
    say(f"   |S cap S'| = {ov}: {len(cls_pairs[ov])} pairs; dim(link span cap link span') over first 40: {dict(ds)}")
    R4[f"inter_dim_{ov}"] = dict(ds)
# explicit: ours vs k-class
for k, S in Sreps.items():
    A = linkspan(S0); B = linkspan(S)
    d = inter(S0, S)
    say(f"   ours vs S={S} (k={k}): dim of intersection of link spans = {d}; shared link vectors (integer) among n_{{S,a}} equal to our n_j: "
        f"{[(a+1, j+1) for a in range(4) for j in range(4) if all(Msig[S] @ Nn[a] == Nn[j])]}")
    R4[f"k{k}_dim"] = d
    # also: any of our 12 hop vectors / integer vectors of Z-span in both
# the shared link for k=3
S = Sreps[3]
sh = [(a + 1, j + 1) for a in range(4) for j in range(4) if all(Msig[S] @ Nn[a] == Nn[j])]
a_, j_ = sh[0]
say(f"   k=3, S={S}: shared null link is n_{{S,{a_}}} = our n_{j_} (seat 3+{j_}={3+j_} is the one of ours not in S); formula: sum_A E + rho, A = S cap S0")
xA = lin(*[(1, rowE[b - 1]) for b in set(S) & set(S0)], (1, rho))
say("   sum_A E + rho == our n_{j}:", tuple(xA) == tuple(Fr(int(v)) for v in Nn[j_ - 1]))
RES["shared_link"] = dict(S=S, ours_j=j_)
# S-label and S-place of alpha + m n_4 along the shared link (k=3): label constant in m?
S = Sreps[3]; j4 = j_ - 1
shifts = Counter(); const = True; relation = Counter()
for r in Rn:
    labs = set(); places = []
    for m in range(-4, 5):
        c, lam = decf(Minv[S] @ (r + m * Nn[j4])); labs.add(tuple(lam))
        assert c[1] == c[2] == c[3] == 0 and lam2(lam) == 2
        places.append(c[0] - m)
    const &= (len(labs) == 1) and len(set(places)) == 1
    shifts[int(places[0])] += 1
    # S's own label = sigma_S(lam) ; compare with alpha and alpha + n_4
    lamS = tuple(Msig[S] @ np.array([int(x) for x in list(labs)[0]], dtype=np.int64)) if all(Fr(x).denominator == 1 for x in list(labs)[0]) else None
    if lamS is not None:
        d = tuple(int(a_ - b_) for a_, b_ in zip(lamS, r))
        relation["same" if not any(d) else ("alpha+n4" if d == tuple(int(x) for x in Nn[j4]) else ("alpha-n4" if d == tuple(-int(x) for x in Nn[j4]) else "other"))] += 1
say(f"   k=3 along the shared link: S-label constant in m and S-place = (m + s) on S-link 1 for every alpha: {const}; s over the 240 alpha: {dict(shifts)}; S's own label vs alpha: {dict(relation)}")
RES["shared_shift"] = dict(const=const, shifts={str(k_): v for k_, v in shifts.items()}, relation=dict(relation))
# how many of the 35 cuts have one of our four links among their links
cntlinks = Counter()
for S in subsets:
    sh_ = [(a, j) for a in range(4) for j in range(4) if all(Msig[S] @ Nn[a] == Nn[j])]
    cntlinks[(kof(S), len(sh_))] += 1
say("   (k, number of our links that are also S-links) over the 35 cuts:", dict(cntlinks))
RES["links_shared_count"] = {str(k_): v for k_, v in cntlinks.items()}
# explicit intersection of link spans in OUR link coordinates c (v = sum c_j n_j also in the S link span)
say("   intersection of link spans in our coordinates c (v = sum c_j n_j lies in S's link span), Gram, null vectors:")
Gc = sp.Matrix(4, 4, lambda i, j: 0 if i == j else -1)
R4k = {}
for k, S in Sreps.items():
    Mlab = sp.Matrix([[sr(Fr(x)) for x in decf(Minv[S] @ Nn[j])[1]] for j in range(4)]).T   # label part of sigma_S^{-1} n_j (8 rows..12)
    ker = Mlab.nullspace()
    # S-link coordinates d of the same vector: d = place of sigma_S^{-1}(v) in S links = c-part of decf(Minv v): linear in c
    G_ker = sp.Matrix(len(ker), len(ker), lambda i, j: (ker[i].T * Gc * ker[j])[0])
    ev = G_ker.eigenvals() if len(ker) else {}
    sig_ = (sum(m for e_, m in ev.items() if e_ > 0), sum(m for e_, m in ev.items() if e_ < 0), sum(m for e_, m in ev.items() if e_ == 0))
    say(f"   k={k}: kernel basis {[list(v.T) for v in ker]}, Gram {G_ker.tolist()}, signature (+,-,0) = {sig_}")
    # integer vectors c in the kernel, |c_j| <= 4, null / norm
    nulls = []; norms = Counter()
    for c in itertools.product(range(-4, 5), repeat=4):
        v = sp.Matrix(c)
        if (Mlab * v).is_zero_matrix and any(c):
            nn_ = (v.T * Gc * v)[0]; norms[nn_] += 1
            if nn_ == 0: nulls.append(c)
    say(f"      integer c in the box |c|<=4 inside the intersection: norms {dict(norms)}; null ones {nulls[:12]}{'...' if len(nulls)>12 else ''} ({len(nulls)})")
    R4k[k] = dict(dim=len(ker), sig=sig_, norms=dict(norms), nulls=[list(x) for x in nulls])
RES["item4_intersection"] = R4k
# counts: how many of our 240 alpha have alpha + m x an S-particle (S root label on a single S-axis) for all m in -4..4
def is_S_particle(S, v):
    c, lam = decf(Minv[S] @ v); l2 = lam2(lam); nz = [x for x in c if x != 0]
    return l2 == 2 and len(nz) <= 1
R4c = {}
for k, S in Sreps.items():
    # candidate shared directions: for k=3 our link j_; otherwise none exist. For comparison count along each of our four links
    res = {}
    for j in range(4):
        allm = 0; m0 = 0; ours_all = 0
        for r in Rn:
            okm = all(is_S_particle(S, r + m * Nn[j]) for m in range(-4, 5))
            allm += okm; m0 += is_S_particle(S, r)
            ours_all += all(classify_i(tuple(int(x) for x in (r + m * Nn[j]))) == 'real' for m in range(-4, 5))
        res[j + 1] = dict(particle_all_m=allm, particle_m0=m0, real_in_E12_all_m=ours_all)
    say(f"   k={k} S={S}: per our link j: #alpha with alpha + m n_j an S-particle for all m=-4..4 / at m=0 / real roots of E12 for all m: {res}")
    R4c[k] = res
RES["item4_counts"] = R4c
# alpha + m x where x is the shared link, label shared root: those which are particles in both
# which of S's own roots (S-E8 roots sigma_S(r)) are our particles along x?
for k, S in Sreps.items():
    cnt = {}
    for j in range(4):
        n_ok = 0
        for r in Rn:
            v = Msig[S] @ r
            okm = all(classify_i(tuple(int(x) for x in (v + m * Nn[j]))) == 'real' for m in range(-4, 5))
            c, lam = decf(v + 0 * Nn[j])
            ours = all(((lambda cc, ll: lam2(ll) == 2 and len([y for y in cc if y != 0]) <= 1)(*decf(v + m * Nn[j]))) for m in range(-4, 5))
            n_ok += ours
        cnt[j + 1] = n_ok
    say(f"   k={k}: S-roots sigma_S(r) that are OUR particles for all m along our link j: {cnt}")
    RES.setdefault("item4_Sroots", {})[k] = cnt

# ======================================================= 5 invariants
say("\n=== 5. rho, u and a rho + b u as world-lines")
rho_i = F(rho)
say("   <rho,rho> =", S_(ipF(rho_i, rho_i)), "; <rho,w> =", S_(ipF(rho_i, w_i)), "; <w,w> =", S_(ipF(w_i, w_i)))
den = max(Fr(x).denominator for x in rho_i)
say("   denominators of rho in simple-root coordinates: max", den)
vs = [ipF(rho_i, Msig[S] @ w_i) for S in subsets]
say("   <rho,w_S> over all 35:", sorted(set(S_(x) for x in vs)))
Ss_ok = all(tuple(Msig[S] @ rho_i) == tuple(rho_i) for S in subsets)
say("   sigma_S(rho) = rho for all 35:", Ss_ok)
tau4S = lambda S: Msig[S] @ Tn[3]
ok_rho = all(tuple(F(rho_i)) == tuple(F(Msig[S] @ w_i) - 3 * F(Msig[S] @ Tn[3])) for S in subsets)
say("   rho = w_S - 3 tau^S_4 for all 35 S (tau^S_4 = sigma_S(tau_4)):", ok_rho)
# proportional to any w_S ?
prop = any(all(Fr(rho_i[i]) * Fr(wsv[j]) == Fr(rho_i[j]) * Fr(wsv[i]) for i in range(12) for j in range(12)) for wsv in [Msig[S] @ w_i for S in subsets])
say("   rho proportional to some w_S:", prop)
gam = abs(Fr(vs[0])) / (sp.sqrt(12) * sp.sqrt(3))
say("   gamma between rho and each rest direction w_S: |<rho,w_S>|/(sqrt12 sqrt3) =", sp.nsimplify(12 / (sp.sqrt(12) * sp.sqrt(3))), "; speed sqrt(1-1/gamma^2) = sqrt3/2 =", float(sp.sqrt(3) / 2))
cr, lr = decf(rho_i)
tr, okk = tau_coords(lr); assert okk
say(f"   rho in OUR description: links {cs(cr)} (= w, T={S_(sum(cr))}), label {tau_str(tr)} (norm {lam2(lr)}); per our round (four links): label drift -3 tau_4 (norm 9) against time^2 12")
# u
u_ = F(u2) / 2
uu = (sum((F(E_) for E_ in E), F([0]*12)) + rho_i) / 2
say("   u = (sum E_a + rho)/2 equals 1804's u = (1/2) sum tau_j:", tuple(u_) == tuple(uu), "; <u,u> =", S_(ipF(u_, u_)), "; <u,rho> =", S_(ipF(u_, rho_i)), "; <u,w> =", S_(ipF(u_, w_i)))
say("   sigma_S(u) = u for all 35:", all(tuple(Msig[S] @ u_) == tuple(u_) for S in subsets))
uw = ipF(u_, w_i)
a_, b_ = sp.symbols('a b')
G = sp.Matrix([[-3, sr(ipF(u_, rho_i))], [sr(ipF(u_, rho_i)), sr(ipF(u_, u_))]])
nrm = sp.expand((sp.Matrix([a_, b_]).T * G * sp.Matrix([a_, b_]))[0])
inner = -12 * a_ + sr(uw) * b_
say("   norm of a rho + b u =", nrm, "; <a rho + b u, w_S> (same for all S) =", inner)
sol = sp.solve(sp.Eq(nrm, 0).subs(a_, 1), b_)
say("   time-like iff b/a in (", sol[0], ",", sol[1], ") ; numeric", [float(x) for x in sol])
# common shadow of all w_S in the fixed plane
shadow = sp.Matrix(2, 1, sp.symbols('x y'))
P = sp.Matrix([[-12], [sr(uw)]])
xy = G.inv() * P
sh_norm = sp.simplify((xy.T * G * xy)[0])
say("   common shadow of every w_S in span(rho,u): p = x rho + y u with (x,y) =", list(xy), ", <p,p> =", sh_norm,
    "; relative to w_S (norm -12): shadow-speed sqrt(1 - <p,p>/-12 ...) :", sp.nsimplify(sp.sqrt(1 - sh_norm / (-12) * 1)) if False else "")
# slowest possible: gamma min over directions in the plane is gamma of the shadow
gam_sh = sp.sqrt(sp.Rational(12) / (-sh_norm)) if sh_norm < 0 else None
say("   gamma of w_S against its shadow p:", sp.nsimplify(12 / (sp.sqrt(12) * sp.sqrt(-sh_norm))) if sh_norm < 0 else "shadow not time-like", "; speed between each rest frame and the shadow direction:",
    sp.nsimplify(sp.sqrt(1 - 12 * sh_norm / (-1) / 144 * (-1))) if False else "")
if sh_norm < 0:
    g2 = sp.Rational(144) / (12 * (-sh_norm)) * 1
    # gamma = <p,w_S>/(|p||w_S|), <p,w_S> = <p,w> = x*(-12) + y*uw ... use: <p, w_S> = P^T G^{-1} P = sh_norm (since p in plane) -> gamma = |sh_norm|/ (sqrt(-sh_norm) sqrt12)
    g = sp.sqrt(-sh_norm) / sp.sqrt(12)
    say("   gamma(rest frame S, shadow) = sqrt(-<p,p>/12) =", sp.nsimplify(g), "; speed =", sp.nsimplify(sp.sqrt(1 - 1 / g ** 2)), float(sp.sqrt(1 - 1 / g ** 2)))
    RES["shadow"] = dict(p_norm=str(sh_norm), xy=[str(z) for z in xy], gamma=str(sp.nsimplify(g)), speed=str(sp.nsimplify(sp.sqrt(1 - 1 / g ** 2))))
# lattice multiples of rho
for N in (1, 2, 3, 4, 6, 12):
    if all((N * Fr(x)).denominator == 1 for x in rho_i): say("   smallest N with N rho in the E12 lattice: ", N); RES["rho_N"] = N; break
for N in (1, 2, 3, 4, 6, 12):
    if all((N * Fr(x)).denominator == 1 for x in u_): say("   smallest N with N u in the lattice: ", N); break
# tau4 integrality
for N in (1, 2, 3, 4, 6, 12):
    if all((N * Fr(x)).denominator == 1 for x in Tn[3]): say("   smallest N with N tau_4 in the lattice:", N); break
# is rho null-ish world-line: lattice time per unit
RES["rho"] = dict(norm=S_(ipF(rho_i, rho_i)), ok_rho=ok_rho, prop=prop, gamma=2)
open('<local-path>', 'w').write("\n".join(OUT))
def strk(o):
    if isinstance(o, dict): return {str(k): strk(v) for k, v in o.items()}
    if isinstance(o, (list, tuple)): return [strk(x) for x in o]
    return o
json.dump(strk(RES), open('<local-path>', 'w'), indent=1, default=str)
