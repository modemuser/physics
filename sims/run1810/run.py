"""Run 1810: the tick and the day on the row of seven (exact). Head of sims/run1804/run.py exec'd (setup)."""
import sys, itertools, json, io, contextlib
src = open('<local-path>').read().split("# ---------------- 1. carriers")[0]
with contextlib.redirect_stdout(io.StringIO()):
    exec(src)
out.clear()
RES = {}
def say(*a):
    s = " ".join(str(x) for x in a); print(s); out.append(s)
def R(f): return sp.Rational(f.numerator, f.denominator)
def vec(x): return sp.Matrix([R(Fr(v)) for v in x])
def tup(M): return tuple(Fr(int(sp.numer(v)), int(sp.denom(v))) for v in M)
def Mof(fn):
    return sp.Matrix.hstack(*[vec(fn(e(j+1))) for j in range(N)])
rho = lin((1, w), (-3, tau[3])); rowE = E
Z0 = tuple([Fr(0)]*N)
say("0. checks: Gram(E1..E7,rho) diag:", [ip(x, x) for x in rowE + [rho]], "; <E_a,rho>=0:", all(ip(x, rho) == 0 for x in rowE))
# ---------------- seats and permutations
trans = {}
for k in range(7, 13):
    for a in range(7):
        im = refl(k, rowE[a])
        for bb in range(7):
            if im == rowE[bb]: trans[(k, a)] = bb
T = {k: [trans[(k, a)] for a in range(7)] for k in range(7, 13)}
words = {tuple(range(7)): []}; fr = [tuple(range(7))]
while fr:
    nf = []
    for p in fr:
        for k in range(7, 13):
            q = tuple(T[k][p[a]] for a in range(7))
            if q not in words: words[q] = [k] + words[p]; nf.append(q)
    fr = nf
say("   |S7| =", len(words))
# ---------------- 1. stabiliser of b
rd = [ip(b, x) for x in rowE]
say("\n1. readings <b,E_a> =", [str(x) for x in rd], "; <b,rho> =", ip(b, rho), "; <b,u> =", ip(b, u), "; <b,w> =", ip(b, w),
    "; <b,tau_j> =", [str(ip(b, x)) for x in tau], "; <b,n_j> =", [str(ip(b, x)) for x in n], "; <b,delta> =", ip(b, delta[0]), "; <b,b> =", ip(b, b))
stab_b = []; stab_neg = []; stab_aff = {}; stab_span = []
for p, ws in words.items():
    img = word(ws, b)
    if img == b: stab_b.append(p)
    if img == lin((-1, b)): stab_neg.append(p)
    # readings affine: rd[p^-1 ...]: sigma(b) has <sigma b, E_{p[a]}> = rd[a]; compare readings of b with those of sigma b on E
    rb2 = [ip(img, x) for x in rowE]
    # rb2 = lambda*rd + c ?
    M = sp.Matrix([[R(rd[a]), 1] for a in range(7)]); y = sp.Matrix([R(rb2[a]) for a in range(7)])
    try:
        sol = M.gauss_jordan_solve(y)[0]
        stab_aff[p] = (sol[0], sol[1])
    except Exception: pass
    # sigma(b) in span(b, rho, u, delta)?  (all in E12: solve rank)
    B = sp.Matrix.hstack(vec(b), vec(rho), vec(u), vec(delta[0]))
    if sp.Matrix.hstack(B, vec(img)).rank() == B.rank(): stab_span.append(p)
say("   sigma(b) = b for exactly", len(stab_b), "permutations; their action on the seats: all fix seats 1,2,3 pointwise:", all(p[:3] == (0, 1, 2) for p in stab_b), "; all permute 4..7:", all(set(p[3:]) == {3, 4, 5, 6} for p in stab_b))
say("   sigma(b) = -b:", len(stab_neg), "; sigma(b) readings = lambda*readings + c: (lambda,c) values:", sorted(set((str(a), str(c)) for a, c in stab_aff.values())), "count", len(stab_aff))
nonid = [p for p, (a, c) in stab_aff.items() if (a, c) != (1, 0)]
say("   readings equal up to affine shift, non-trivial (lambda,c) != (1,0):", len(nonid), "; lambda=-1 cases:", sum(1 for p, (a, c) in stab_aff.items() if a == -1))
say("   sigma(b) in span(b,rho,u,delta):", len(stab_span), "(of 5040)")
# readings multiset check for the 1<->3 swap directly
swap13 = (2, 1, 0, 3, 4, 5, 6)
say("   sigma = (1 3): sigma(b) readings:", [str(ip(word(words[swap13], b), x)) for x in rowE], "; sigma(b)-b =", fmt(lin((1, word(words[swap13], b)), (-1, b))), "; <sigma b - b, sigma b - b> =", ip(lin((1, word(words[swap13], b)), (-1, b)), lin((1, word(words[swap13], b)), (-1, b))))
RES["stab_b_order"] = len(stab_b); RES["stab_aff_count"] = len(stab_aff); RES["stab_span"] = len(stab_span)
# ---------------- 2. the tick
CW = [9, 8, 7, 6, 1, 5, 3, 2, 4]   # word applied right to left: mirror of node 4 first ... node 9 last
def c(x): return word(CW, x)
def cinv(x):
    for k in [9, 8, 7, 6, 1, 5, 3, 2, 4][::-1][::-1]: pass
    for k in [9, 8, 7, 6, 1, 5, 3, 2, 4]: x = refl(k, x)   # inverse: apply mirrors in reverse of application order = leftmost word entry first
    return x
Mc = Mof(c)
say("\n2. tick c = s9 s8 s7 s6 s1 s5 s3 s2 s4 (node 4 applied first; DayOutFromHub.turn9c). det =", Mc.det(), "; c^-1 check:", all(cinv(c(e(j))) == e(j) for j in range(1, 13)))
# day on E8 roots / simple roots: c^30 = translation?
d0 = delta[0]
Mc30 = Mc**30
def apply(M, x): return tup(M*vec(x))
# translation by beta: x -> x + <x,beta> d - <x,d> beta - (|beta|^2/2) <x,d> d
for sgn in (1, -1):
    beta = lin((sgn, b))
    def tr(x): return lin((1, x), (ip(x, beta), d0), (-ip(x, d0), beta), (-Fr(ip(beta, beta), 2) * ip(x, d0), d0))
    ok = all(apply(Mc30, e(j)) == tr(e(j)) for j in range(1, 13))
    say(f"   c^30 = translation by beta = {'+' if sgn==1 else '-'}b (x -> x + <x,beta>d - <x,d>beta - (|beta|^2/2)<x,d>d), on all 12 simple roots:", ok, "; |beta|^2 =", ip(beta, beta))
    if ok: RES["day_translation_sign"] = sgn
sgn = RES.get("day_translation_sign", 1); beta = lin((sgn, b))
say("   c^30 order check: c(delta) = delta:", c(d0) == d0, "; c(n_1) = n_1:", c(n[0]) == n[0])
# decompose images in span(tau,n) + Z
Bs = tau + n
G8 = sp.Matrix(8, 8, lambda i, j: R(ip(Bs[i], Bs[j])))
def decomp(x):
    pr = sp.Matrix([R(ip(x, z)) for z in Bs]); cf = G8.inv() * pr
    nz = R(ip(x, x)) - (cf.T * G8 * cf)[0]
    return [str(v) for v in cf], str(nz)
def names(x):  # try to name x as seat / rho / u / tau / n
    for a in range(7):
        if x == rowE[a]: return f"E{a+1}"
    if x == rho: return "rho"
    if x == u: return "u"
    for j in range(4):
        if x == tau[j]: return f"tau{j+1}"
        if x == n[j]: return f"n{j+1}"
    if x == w: return "w"
    return None
objs = [("E%d" % (a+1), rowE[a]) for a in range(7)] + [("rho", rho), ("u", u), ("w", w)] + [("tau%d" % (j+1), tau[j]) for j in range(4)] + [("n%d" % (j+1), n[j]) for j in range(4)]
say("   c(x) decomposed as (coeffs on tau1..4, n1..4 | |Z-part|^2), Z = E8 directions orthogonal to tau,n:")
for nm, x in objs:
    y = c(x); cf, nz = decomp(y)
    say(f"     c({nm}) = {names(y)}  coeffs {cf}  |Z|^2 = {nz}; <c x,c x> = {ip(y,y)}")
# fixed vectors of c: kernel of Mc - 1
ker = (Mc - sp.eye(12)).nullspace()
say("   fixed space of c: dimension", len(ker), "; basis:", [fmt(tup(k)) for k in ker])
Gram12 = sp.Matrix(12, 12, lambda i, j: C[i][j])
say("   fixed space of c = vectors orthogonal to e1..e9 (E9's nodes):", all(all(ip(tup(k), e(j)) == 0 for j in range(1, 10)) for k in ker), "; rho, u fixed by c:", c(rho) == rho, c(u) == u)
say("   <rho, e_k> k=1..12:", [str(ip(rho, e(k))) for k in range(1, 13)])
# powers
set_rowE = {x: a for a, x in enumerate(rowE)}
Lbasis = sp.Matrix.hstack(*[vec(x) for x in rowE + [rho]])
Lrank = Lbasis.rank()
cutset = frozenset(n)
allcuts = {}
subsets = list(itertools.combinations(range(1, 8), 4))
def vS(S): return lin(*[(1, rowE[a-1]) for a in S], (1, rho))
def nS(S): return [lin((1, vS(S)), (-1, rowE[a-1])) for a in S]
for S in subsets: allcuts[S] = frozenset(nS(S))
vec_to_cut = {}
for S, fs in allcuts.items():
    for x in fs: vec_to_cut.setdefault(x, set()).add(S)
all140 = set(vec_to_cut)
R8x = [ext(r) for r in R8]; R8set = set(R8x)
say("   k : #seats mapped to seats | c^k L in L | c^k rho = rho | c^k u = u | our cut -> itself | our cut -> a cut S | c^k(140 cut vectors) in 140 | c^k E8 = E8")
rows = []
Mk = sp.eye(12)
for k in range(1, 31):
    Mk = Mc * Mk
    img = lambda x: tup(Mk*vec(x))
    ns = sum(1 for a in range(7) if img(rowE[a]) in set_rowE)
    inL = (Lbasis.rank() == sp.Matrix.hstack(Lbasis, *[Mk*vec(x) for x in rowE + [rho]]).rank())
    ci = frozenset(img(x) for x in n)
    cutS = [S for S, fs in allcuts.items() if fs == ci]
    n140 = sum(1 for x in all140 if img(x) in all140)
    e8 = all(img(r) in R8set for r in R8x[:]) if k in (1, 2, 30) else None
    rows.append((k, ns, inL, img(rho) == rho, img(u) == u, ci == cutset, cutS, n140, e8))
    say(f"   {k:2d}: {ns} | {inL} | {img(rho)==rho} | {img(u)==u} | {ci==cutset} | {cutS} | {n140}/140 | {e8}")
for k in (15, 30):
    Mk = Mc**k
    say(f"   seats mapped to seats by c^{k}:", [a+1 for a in range(7) if tup(Mk*vec(rowE[a])) in set_rowE])
Mk = Mc**30
say("   c^30(E_a) = E_a + r_a n_1 (r_a = <b,E_a>) for all seats:", all(tup(Mk*vec(rowE[a])) == lin((1, rowE[a]), (rd[a], n[0])) for a in range(7)), "; c^30(tau_j) = tau_j + <b,tau_j> n_1:", all(tup(Mk*vec(tau[j])) == lin((1, tau[j]), (ip(b, tau[j]), n[0])) for j in range(4)), "; c^30(rho) = rho + 6 n_1:", tup(Mk*vec(rho)) == lin((1, rho), (6, n[0])), "; c^30(u) = u - n_1:", tup(Mk*vec(u)) == lin((1, u), (-1, n[0])))
RES["tick_powers"] = [(r[0], r[1], bool(r[2]), bool(r[3]), bool(r[4]), bool(r[5]), [list(s) for s in r[6]], r[7]) for r in rows]
# n_j tick by tick
say("   n_2,n_3,n_4 tick by tick: c^k(n_j) - n_j in terms of (coeffs on tau, n | |Z|^2) and <.,b>, <., delta>")
for k in (1, 2, 3, 5, 10, 15, 30):
    Mk = Mc**k
    for j in (1, 2, 3):
        y = tup(Mk*vec(n[j])); dv = lin((1, y), (-1, n[j])); cf, nz = decomp(dv)
        say(f"     k={k}, n_{j+1}: shift {cf} |Z|^2={nz}; <y,b>={ip(y,b)}, <y,delta>={ip(y,d0)}")
# day on 35 cuts' links: shift vector of c^30
say("   c^30 on n_j: shift = <n,beta> delta - <n,delta> beta - 15 <n,delta> delta; n_1:", fmt(lin((1, tup(Mc30*vec(n[0]))), (-1, n[0]))), "; n_2 shift:", fmt(lin((1, tup(Mc30*vec(n[1]))), (-1, n[1]))))
# ---------------- 3. F and the tick
F = lambda x: word([7, 8], x)
MF = Mof(F)
say("\n3. F = s7 s8: F(tau1,tau2,tau3) =", [names(F(tau[j])) for j in range(3)], "; F(tau4) =", names(F(tau[3])), "; F(n_j) fixed:", all(F(x) == x for x in n), "; order of F:", next(k for k in (1, 2, 3) if (MF**k) == sp.eye(12)))
for k in (1, 2, 10, 30):
    Mk = Mc**k
    comm = (Mk*MF - MF*Mk)
    say(f"   [c^{k}, F] = 0: {comm == sp.zeros(12,12)}; rank of commutator {comm.rank()}")
Mcinv = Mc.inv(); CF = Mc*MF*Mcinv
say("   c F c^-1 acts as: ", {nm: names(tup(CF*vec(x))) for nm, x in [(f"c(tau{j+1})", c(tau[j])) for j in range(3)]})
conjvecs = [c(tau[j]) for j in range(3)]
say("   the cycle c F c^-1 is on c(tau_1), c(tau_2), c(tau_3) (images of tau_1..3):")
for j in range(3):
    cf, nz = decomp(conjvecs[j]); say(f"      c(tau_{j+1}): coeffs {cf} |Z|^2={nz}; names {names(conjvecs[j])}; <.,b> = {ip(conjvecs[j], b)}")
say("   c F c^-1 (c tau_1) = c tau_2, etc:", [tup(CF*vec(conjvecs[j])) == conjvecs[(j+1)%3] for j in range(3)], "; c F c^-1 preserves the seven E_a:", all(tup(CF*vec(x)) in set_rowE for x in rowE), "; equals F:", CF == MF)
# F tick F^-1 and its relation; Coxeter-element variants
EDG9 = [(1, 3), (3, 4), (4, 2), (4, 5), (5, 6), (6, 7), (7, 8), (8, 9)]
def topo(orient):  # orient[i]=1: first node of edge i before second
    succ = {k: [] for k in range(1, 10)}; ind = {k: 0 for k in range(1, 10)}
    for (a, bb), o in zip(EDG9, orient):
        u_, v_ = (a, bb) if o else (bb, a); succ[u_].append(v_); ind[v_] += 1
    order = []; ready = sorted(k for k in ind if ind[k] == 0)
    while ready:
        k = ready.pop(0); order.append(k)
        for v_ in succ[k]:
            ind[v_] -= 1
            if ind[v_] == 0: ready.append(v_)
    return order
# outE orientation: nearer hub first. edges: (1,3): 3 nearer hub (dist 1) vs 1 (dist 2): 3 before 1 -> o=0; (3,4): 4 first -> 0; (4,2): 4 first -> 1; (4,5): 4 first -> 1; (5,6): 1; (6,7): 1; (7,8): 1; (8,9): 1
OUT = [0, 0, 1, 1, 1, 1, 1, 1]
say("   outE orientation topological order:", topo(OUT), "(the project's order is 4,2,3,5,1,6,7,8,9; same element if same orientation)")
def mat_order(order):  # apply order[0] first
    ws = list(reversed(order)); return Mof(lambda x: word(ws, x))
Mout = mat_order(topo(OUT)); say("   matrix of topo(OUT) equals c:", Mout == Mc)
variants = {}
for o in itertools.product((0, 1), repeat=3):
    orient = OUT[:5] + list(o)
    variants[o] = mat_order(topo(orient))
distinct = {}
for o, M in variants.items(): distinct.setdefault(tuple(M), []).append(o)
say("   reorderings of mirrors 6,7,8,9 (orientations of joins 6-7,7-8,8-9; 5 before 6 and the rest as in c): 8 orientations ->", len(distinct), "distinct matrices; all of order 30 on E12 translation part? (orders of the 9x9 projection below)")
Mlist = {o: M for o, M in variants.items()}
for o, M in Mlist.items():
    # E8-projection order: e1..e8 block? use the action on the quotient by delta: order of M restricted mod delta. compute via 8x8 block of action on e1..e8 coords mod delta(=theta+e9)?? simply compute order of M^k acting as translation
    dv = sp.Matrix(vec(d0))
    def in_delta(v):
        return sp.Matrix.hstack(dv, v).rank() <= 1
    kk = next(k for k in range(1, 121) if all(in_delta((M**k)*vec(e(j)) - vec(e(j))) for j in range(1, 9)))
    say(f"      orient (6-7,7-8,8-9) = {o}: order of the isometry modulo translations = {kk}")
conj = {}
for o, M in Mlist.items():
    for nm, G in (("F", MF), ("s7", Mof(lambda x: refl(7, x))), ("s8", Mof(lambda x: refl(8, x))), ("s9", Mof(lambda x: refl(9, x)))):
        img = G*M*G.inv()
        found = [o2 for o2, M2 in Mlist.items() if M2 == img]
        conj[(o, nm)] = found
        say(f"      {nm} c_{o} {nm}^-1 = c_{found}" if found else f"      {nm} c_{o} {nm}^-1 is none of the 8")
# the six/three: orbit of c under conjugation by S3 = <s7,s8>
S3 = [sp.eye(12)]; 
gens = [Mof(lambda x: refl(7, x)), Mof(lambda x: refl(8, x))]
fr = [sp.eye(12)]; seen = {tuple(sp.eye(12))}; 
while fr:
    nf = []
    for g in fr:
        for h in gens:
            q = h*g
            if tuple(q) not in seen: seen.add(tuple(q)); S3.append(q); nf.append(q)
    fr = nf
say("   |<s7,s8>| =", len(S3))
orbit = {}
for g in S3:
    img = g*Mc*g.inv(); orbit[tuple(img)] = img
say("   orbit of the tick under conjugation by S3=<s7,s8>: size", len(orbit), "; members that are among the 8 variants:", sum(1 for k in orbit if k in distinct))
# conjugate in all 256 orientations? are the 256 Coxeter elements distinct, and which are in the orbit
all256 = {}
for o in itertools.product((0, 1), repeat=8):
    M = mat_order(topo(list(o))); all256.setdefault(tuple(M), []).append(o)
say("   all 256 orientations give", len(all256), "distinct matrices; orbit of c under S3 inside them:", sum(1 for k in orbit if k in all256))
# orbit of c under conjugation by S3 -> which orientation(s)?
for k, M in orbit.items():
    say("      conjugate is the Coxeter element of orientation", all256.get(k))
# conjugation by F of c: relation to inverse etc
say("   F c F^-1 = c ?", MF*Mc*MF.inv() == Mc, "; c F c^-1 F^-1 = ", "identity" if (Mc*MF*Mcinv*MF.inv()) == sp.eye(12) else "not identity")
# the six orders: F-orbit of the 8 variants under conjugation by F: size
orbF = {}
for M in Mlist.values():
    for k in range(3):
        img = MF**k*M*MF.inv()**k; orbF[tuple(img)] = 1
say("   conjugation of the 8 variants by <F> stays inside the 8:", all(k in distinct for k in orbF), "; orbit sizes:", len(orbF))
# ---------------- 4. other cuts
say("\n4. every cut S: generation readings (complement seats), link readings (S seats), <b,n_{S,a}>, <delta,n_{S,a}>")
rd_ = rd
classes = {}
for S in subsets:
    k = len(set(S) & {4, 5, 6, 7})
    comp = [a for a in range(1, 8) if a not in S]
    gen = tuple(sorted(rd_[a-1] for a in comp)); lk = tuple(sorted(rd_[a-1] for a in S))
    bn = tuple(sorted(ip(b, x) for x in nS(S))); dn = tuple(sorted(ip(d0, x) for x in nS(S)))
    key = (k, tuple(map(str, gen)), tuple(map(str, lk)), tuple(map(str, bn)))
    classes.setdefault(key, []).append(S)
for key, Ss in sorted(classes.items()):
    say(f"   k={key[0]}: gens readings {key[1]}, links readings {key[2]}, <b,n_Sa> {key[3]}: {len(Ss)} cuts, e.g. {Ss[0]}")
RES["classes"] = [dict(k=key[0], gens=key[1], links=key[2], bn=key[3], count=len(Ss), ex=Ss[0]) for key, Ss in sorted(classes.items())]
# <b,n_Sa> formula check
fm = all(ip(b, nS(S)[i]) == sum(rd_[a-1] for a in S) + 6 - rd_[S[i]-1] for S in subsets for i in range(4))
say("   <b,n_{S,a}> = sum_{b in S} r_b + 6 - r_a for all 140:", fm)
# day shift of each cut under c^30 : c^30 n_{S,a} - n_{S,a}
say("   c^30 n_{S,a} - n_{S,a} = <n,beta> delta - <n,delta> beta - 15<n,delta> delta; <n_{S,a},delta> values by k:")
for k in (1, 2, 3, 4):
    S = next(S for S in subsets if len(set(S) & {4,5,6,7}) == k)
    print("  ", S, "<n,delta>:", [str(ip(x, d0)) for x in nS(S)])
    out.append(f"   S={S}: <n,delta> = {[str(ip(x, d0)) for x in nS(S)]}, <n,b> = {[str(ip(x, b)) for x in nS(S)]}")

# ---------------- extras
say("\n5. extras")
bc = c(b); say("   c(b) - b =", fmt(lin((1, bc), (-1, b))), "; <c b,b> =", ip(bc, b), "; c(b) = b + m delta for m:", [m for m in range(-40, 41) if lin((1, b), (m, d0)) == bc])
Mk = Mc**30
for a in range(7):
    dv_ = lin((1, tup(Mk*vec(rowE[a]))), (-1, rowE[a]))
    say(f"   c^30(E_{a+1}) - E_{a+1}: r_a n_1 form: {dv_ == lin((rd[a], n[0]))}; = r_a n_1 + (-<E_a,delta>) beta' ... <E_a,delta> = {ip(rowE[a], d0)}; shift = {fmt(dv_)}")
    # shift predicted: <E,beta> delta - <E,delta> beta - 15 <E,delta> delta
    pred = lin((ip(rowE[a], beta), d0), (-ip(rowE[a], d0), beta), (-15*ip(rowE[a], d0), d0))
    assert pred == dv_
M15 = Mc**15
say("   c^15(E_2) = E_2:", tup(M15*vec(rowE[1])) == rowE[1], "; c^15(tau_2) =", names(tup(M15*vec(tau[1]))), "; c^15 on E8-roots mod delta: W^15 =", "-1?" , all(in_delta((M15*vec(e(j))) + vec(e(j))) for j in range(1, 9)) if 'in_delta' in dir() else "n/a")
say("   c(tau_2) - c(tau_1) = tau_1:", lin((1, c(tau[1])), (-1, c(tau[0]))) == tau[0], "; c(tau_3) - c(tau_1) = tau_2:", lin((1, c(tau[2])), (-1, c(tau[0]))) == tau[1], "; c(tau_1) - c(tau_3) = -tau_1-tau_2... :", lin((1, c(tau[0])), (-1, c(tau[2]))) == lin((-1, tau[1])))
# centraliser of c in S7, and of the day's group S4
cent = []; conj_in_256 = []
basis = [e(j) for j in range(1, 13)]
for p_, ws in words.items():
    ok = all(word(ws, c(x)) == c(word(ws, x)) for x in basis)
    if ok: cent.append(p_)
say("   centraliser of c in S7 (sigma c = c sigma on all 12 simple roots): order", len(cent), "; permutations (1-based images of seats):", [tuple(a+1 for a in q) for q in cent][:8])
say("   all of S3 on seats 5,6,7 = <s11,s12> commute with c (nodes 11, 12 not adjacent to 1..9):", all(Mof(lambda x: refl(k, x))*Mc == Mc*Mof(lambda x: refl(k, x)) for k in (11, 12)), "; s10 commutes with c:", Mof(lambda x: refl(10, x))*Mc == Mc*Mof(lambda x: refl(10, x)))
cent_in_S4 = [q for q in cent if q in set(stab_b)]
say("   centraliser of c inside the day's S4 (seats 4..7):", len(cent_in_S4))
# which sigma in S4 (stab of b) send c to a Coxeter element of the 256, or keep the family of 35 cuts' orbit chain
cnt256 = 0; chain_keep = 0
chain = [frozenset(n)]
for k in (1, 2, 3):
    chain.append(frozenset(tup((Mc**k)*vec(x)) for x in n))
for q in stab_b:
    ws = words[q]; Ms = Mof(lambda x: word(ws, x))
    img = Ms*Mc*Ms.inv()
    if tuple(img) in all256: cnt256 += 1
say("   sigma in S4 with sigma c sigma^-1 a Coxeter element (one of the 256 products of the nine mirrors):", cnt256, "of 24")
# the tick's cut sequence and the seats
seq = [next(S for S, fs in allcuts.items() if fs == ch) for ch in chain]
say("   cuts along ticks 0,1,2,3:", seq, "; day readings of the leaving seat:", [rd[(set(S0) - set(S1)).pop()-1] if False else None for S0, S1 in [((4,5,6,7), seq[0])]])

json.dump(RES, open('<local-path>', 'w'), default=str)
open('<local-path>', 'w').write("\n".join(out))
