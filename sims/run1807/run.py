"""Run 1807: the sign of time in g_beta against the five signs of the sixteen (exact; exploration).
Reuses the set-up of sims/run1804/run.py (exec of its text up to section 1)."""
import sys, json, itertools
src = open('<local-path>').read()
exec(src.split("# ---------------- 1. carriers")[0])
out = []
def say(*a):
    s_ = " ".join(str(x) for x in a); print(s_); out.append(s_)
RES = {}
from common import Q3, Y6, T2
from base import colour
C8inv = C8.inv()
C8i = [[Fr(int(sp.numer(C8inv[i, j])), int(sp.denom(C8inv[i, j]))) for j in range(8)] for i in range(8)]
def minusE8(x):
    r = [sum(C[i][k]*x[k] for k in range(N) if C[i][k]) for i in range(8)]
    pr = [sum(C8i[i][j]*r[j] for j in range(8)) for i in range(8)]
    return tuple(x[i] - 2*pr[i] if i < 8 else x[i] for i in range(N))
def make_g(be):
    dbb = lin((1, delta[0]), (-1, be))
    gg = lambda x: word(w0, reflv(dbb, reflv(be, minusE8(x))))
    return gg
def matof(gg): return sp.Matrix(N, N, lambda i, j: gg(e(j+1))[i])
Cm12 = sp.Matrix(C)
def inv_iso(G): return Cm12.inv()*G.T*Cm12   # isometry of the form
def Mx(x): return sp.Matrix(list(x))
def vec(M): return tuple(Fr(int(sp.numer(v)), int(sp.denom(v))) for v in M)
# D5 coordinates eps_0..eps_4 (coefficient vectors; nodes 1..5; alpha5 = node 5, alpha2 = node 2)
a1, a2, a3, a4, a5 = e(1), e(2), e(3), e(4), e(5)
eps = [None]*5
eps[4] = lin((Fr(1, 2), a5), (Fr(-1, 2), a2)); eps[3] = lin((Fr(1, 2), a5), (Fr(1, 2), a2))
eps[2] = lin((1, eps[3]), (1, a4)); eps[1] = lin((1, eps[2]), (1, a3)); eps[0] = lin((1, eps[1]), (1, a1))
say("eps orthonormal:", all(ip(eps[a], eps[b]) == (1 if a == b else 0) for a in range(5) for b in range(5)))
def signs(v8): return tuple(int(2*ip(ext(v8), eps[a])) if (2*ip(ext(v8), eps[a])).denominator == 1 else None for a in range(5))
members4 = [v for v in R8 if copy_of(v) == 4]
def lab_of(m): return name(m)
def T3(m): return Fr(T2(m), 2)
def Y(m): return Fr(Y6(m), 6)
def Qc(m): return Fr(Q3(m), 3)
qs = (Fr(-1, 3),)*3 + (Fr(1), Fr(0)); Ys = (Fr(-1, 3),)*3 + (Fr(1, 2), Fr(1, 2))
chk = True; par4 = set()
for m in members4:
    sg = signs(m)
    if None in sg: chk = False
    par4.add(sg[0]*sg[1]*sg[2]*sg[3]*sg[4])
    Qm = sum(q*sgn/2 for q, sgn in zip(qs, sg)); Ym = sum(y*sgn/2 for y, sgn in zip(Ys, sg))
    if Qm != Qc(m) or Ym != Y(m): chk = False
say("copy 4: all 16 have five signs +-1, and Q, Y from the signs equal Q, Y of the labels:", chk, "; product of the five signs over copy 4:", par4, "(-1: odd number of minus signs = the plus-set S even, as in one-generation.md)")
say("   (the earlier run printed False because I also demanded product +1)")
# one more check: copy 1 too
chk1 = True
for m in R8:
    if copy_of(m) in (1, 2, 3):
        sg = signs(m)
        Qm = sum(q*sgn/2 for q, sgn in zip(qs, sg)); Ym = sum(y*sgn/2 for y, sgn in zip(Ys, sg))
        if None in sg or Qm != Qc(m) or Ym != Y(m): chk1 = False
say("same check for copies 1-3:", chk1)
def flip(x, F):
    x = tuple(x)
    for a in F: x = lin((1, x), (-2*ip(x, eps[a]), eps[a]))
    return x
def partner(m): return tuple(-q for q in flip(ext(m), [0, 1, 2, 3])[:8]) if False else flip(ext(m), [0, 1, 2, 3])
def updown(m): return flip(ext(m), [3, 4])
P_ = lin((1, tau[0]), (1, tau[1]), (1, tau[2]), (-3, tau[3]))
def desc(x):
    c, r8 = dec(x); r8e = ext(r8)
    a = [ip(r8e, z) for z in tau]
    rem = ip(r8e, r8e) - sum(q*q for q in a)
    return dict(links=[str(z) for z in c], tau=[str(q) for q in a], rem=str(rem))
def short(d): return "links " + ",".join(d['links']) + " | <.,tau_j> " + ",".join(d['tau']) + " | rest^2 " + d['rem']
# ---------- 1. table over the 16
say("\n=== 1. the 16 choices beta = -m, m in copy 4")
rows = []; Gs = {}; gfun = {}
order4 = sorted(members4, key=lambda m: (name(m), colour(m)))
for m in order4:
    be = ext(tuple(-x for x in m)); gg = make_g(be); gfun[tuple(m)] = gg
    G = matof(gg); Gs[tuple(m)] = G
    sg = signs(m)
    tet = all(gg(t[j]) == s[3-j] for j in range(4))
    gu = gg(u); tu = [ip(be, z) for z in tau]
    # time part sign of g(u): coefficient of w in dec: links c (all equal?) 
    cu, _ = dec(gu)
    row = dict(name=name(m), colour=colour(m), T3=str(T3(m)), Y=str(Y(m)), Q=str(Qc(m)), s=sg, ub=str(ip(u, be)), taub=[str(q) for q in tu], tetra=tet,
               gu=short(desc(gu)), gtau=[short(desc(gg(z))) for z in tau], gw=short(desc(gg(w))), gn=[short(desc(gg(z))) for z in n],
               gu_time=str(cu[0]) if len(set(cu)) == 1 else "mixed " + str(cu))
    rows.append(row)
    say(f"{row['name']:>3} col{row['colour']} T3={row['T3']:>4} Y={row['Y']:>4} Q={row['Q']:>4} s={''.join('+' if x>0 else '-' for x in sg)} <u,beta>={row['ub']:>4} <tau_j,beta>={row['taub']} tetra:{tet} time(g u)={row['gu_time']}")
RES['rows'] = rows
say("\nsign of time of g_beta(u) (coefficient of w, i.e. of each n_j, in g(u)) against labels:")
def sgn(x): return (x > 0) - (x < 0)
timesign = {tuple(m): sgn(Fr(dec(gfun[tuple(m)](u))[0][0])) for m in members4}
for lbl, f in [("s_4 (negated)", lambda m: -signs(m)[4]), ("T3 sign", lambda m: sgn(T3(m))), ("hand s3*s4 (negated)", lambda m: -signs(m)[3]*signs(m)[4]),
               ("s_3 (negated)", lambda m: -signs(m)[3]), ("Q>0 or Q=0?", lambda m: 1 if Qc(m) > 0 else -1), ("-sign(<u,m>)", lambda m: -sgn(ip(u, ext(m))) )]:
    say(f"  time sign == {lbl}: ", all(timesign[tuple(m)] == f(m) for m in members4))
say("  <u,m> for the 16 vs s_4:", sorted({(str(ip(u, ext(m))), signs(m)[4]) for m in members4}))
for r_, m in zip(rows, order4):
    pass
say("  g(u) detail first of each sign:")
for m in order4:
    say("   ", name(m), signs(m)[4], short(desc(gfun[tuple(m)](u))))
# g(tau_j) etc. for the two classes
for m in (order4[0], [x for x in order4 if signs(x)[4] == -timesign[tuple(order4[0])]*(-1) and timesign[tuple(x)] != timesign[tuple(order4[0])]][0]):
    gg = gfun[tuple(m)]; say("  class of", name(m), "(s_4 =", signs(m)[4], ")")
    say("    g(u):", short(desc(gg(u))), "; norm", ip(gg(u), gg(u)))
    for j in range(4): say(f"    g(tau_{j+1}):", short(desc(gg(tau[j]))), "; norm", ip(gg(tau[j]), gg(tau[j])), "; <.,w> =", ip(gg(tau[j]), w))
    say("    g(w):", short(desc(gg(w))), "; <g w, w> =", ip(gg(w), w))
    for j in range(4): say(f"    g(n_{j+1}):", short(desc(gg(n[j]))))
# other copies
say("\n--- beta from other copies / all roots of E8: g(t_j) = s_{5-j} for beta = -r and beta = +r ?")
cnt = {}
for r in R8:
    for sg_ in (-1, 1):
        be = ext(tuple(sg_*x for x in r)); gg = make_g(be)
        ok = all(gg(t[j]) == s[3-j] for j in range(4))
        key = (copy_of(r) if copy_of(r) else ('neg%s' % copy_of(tuple(-x for x in r)) if copy_of(tuple(-x for x in r)) else kind(r)), sg_)
        cnt.setdefault(key, [0, 0]); cnt[key][1] += 1; cnt[key][0] += ok
say("  (class of r, sign of beta = sign*r): [works, total]:", {str(k): v for k, v in sorted(cnt.items(), key=lambda kv: str(kv[0]))})
RES['other_beta'] = {str(k): v for k, v in cnt.items()}
# ---------- 2. distinct maps; h
say("\n=== 2. the 16 maps")
keys = {}
for m in order4: keys.setdefault(tuple(Gs[tuple(m)]), []).append(name(m) + str(colour(m)))
say("number of distinct matrices g_beta among 16:", len(keys))
Gi = {tuple(m): inv_iso(Gs[tuple(m)]) for m in order4}
assert all(Gs[tuple(m)]*Gi[tuple(m)] == sp.eye(N) for m in order4)
def classify_h(H):
    I = sp.eye(N)
    rk1 = (H - I).rank(); rk2 = (H + I).rank()
    od = None; Pk = H
    for k in range(1, 400):
        if Pk == I: od = k; break
        Pk = Pk*H
    fixlinks = all(H*Mx(z) == Mx(z) for z in n)
    fixE8 = all(H*Mx(e(k)) == Mx(e(k)) for k in range(1, 9))
    pres = all(all(v == 0 for v in list(H*Mx(e(k)))[8:]) for k in range(1, 9))
    return dict(rank_H_minus_1=rk1, rank_H_plus_1=rk2, order=od, trace=str(H.trace()), fixes_all_links=fixlinks, fixes_E8_pointwise=fixE8, preserves_E8_span=pres)
def hinfo(H):
    d = classify_h(H)
    d['h(w)'] = short(desc(vec(H*Mx(w)))) if True else None
    return d
sg4 = {tuple(m): signs(m)[4] for m in members4}
pairs = {"same": [], "opp": []}
hdata = {}
for i, m1 in enumerate(order4):
    for m2 in order4[i+1:]:
        H = Gs[tuple(m2)]*Gi[tuple(m1)]
        kind_ = "same" if sg4[tuple(m1)] == sg4[tuple(m2)] else "opp"
        d = classify_h(H)
        # effect on w and s_j
        d['h(s_j)=s_j'] = all(vec(H*Mx(z)) == z for z in s)
        d['h(w)=-w'] = vec(H*Mx(w)) == lin((-1, w)); d['h(w)=w'] = vec(H*Mx(w)) == w
        d['h(n_j) perm of n?'] = [([k for k in range(4) if vec(H*Mx(n[j])) == n[k]] or None) for j in range(4)]
        d['h(u)=u'] = vec(H*Mx(u)) == u; d['h(tau_j)=tau_j'] = all(vec(H*Mx(z)) == z for z in tau)
        pairs[kind_].append(((name(m1), name(m2)), d))
for kind_ in ("same", "opp"):
    sig = {}
    for pr, d in pairs[kind_]:
        k = json.dumps({a: b for a, b in d.items()}, default=str, sort_keys=True); sig.setdefault(k, []).append(pr)
    say(f"\n{kind_}-sign pairs: {len(pairs[kind_])}; distinct signature classes: {len(sig)}")
    for k, v in sig.items(): say("  ", len(v), "pairs:", k)
RES['h_classes'] = {kind_: len(pairs[kind_]) for kind_ in pairs}
# explicit h for beta_0 (nuc, class +) and one opposite: describe action fully
def explicit(m1, m2, label):
    H = Gs[tuple(m2)]*Gi[tuple(m1)]
    say(f"\n--- h = g_({name(m2)}) g_({name(m1)})^-1  ({label})")
    say("  rank(h-1):", (H - sp.eye(N)).rank())
    for j in range(4): say(f"  h(n_{j+1}) =", short(desc(vec(H*Mx(n[j])))))
    say("  h(w) =", short(desc(vec(H*Mx(w)))))
    say("  h(u) =", short(desc(vec(H*Mx(u)))))
    for j in range(4): say(f"  h(tau_{j+1}) =", short(desc(vec(H*Mx(tau[j])))))
    for j in range(4): say(f"  h(s_{j+1}) = s_{j+1}:", vec(H*Mx(s[j])) == s[j])
    say("  h on E8 simple roots: fixes all 8:", all(H*Mx(e(k)) == Mx(e(k)) for k in range(1, 9)), "; those moved:", [k for k in range(1, 9) if H*Mx(e(k)) != Mx(e(k))])
    return H
mA = [m for m in order4 if name(m) == 'nuc'][0]
mB = [m for m in order4 if name(m) == 'ec'][0]   # opposite sign, s_4 = +1
mC = [m for m in order4 if name(m) == 'uc' and colour(m) == (-1, 0)][0]
Hopp = explicit(mA, mB, "opposite sign: nu^c -> e^c")
# reflection root if rank 1
def refl_root(H):
    Mi = H - sp.eye(N)
    if Mi.rank() != 1: return None
    col = next(Mi[:, j] for j in range(N) if any(Mi[:, j]))
    v = vec(col); nr = ip(v, v)
    return v, nr
rr = refl_root(Hopp); say("  if a reflection: root vector", rr)
Hsame = explicit(mA, mC, "same sign: nu^c -> u^c")
say("  reflection?", refl_root(Hsame))
# ---------- up/down and partner
say("\n=== 2b. h for the labelled exchanges: updown (flip s_3,s_4 together: u<->d, nu<->e, uc<->dc, nuc<->ec) and pi (flip s_0..s_3)")
Rset = {tuple(Fr(x) for x in r) for r in R8}
def as_member(x):
    x8 = tuple(x[:8]); 
    for m in members4:
        if tuple(Fr(q) for q in m) == tuple(x8): return m
    return None
rows2 = []
for m in order4:
    for tag, f in (("updown", updown), ("pi", partner)):
        m2 = as_member(f(m))
        assert m2 is not None
        H = Gs[tuple(m2)]*Gi[tuple(m)]
        d = classify_h(H); rr_ = refl_root(H)
        d['h(w)=-w'] = vec(H*Mx(w)) == lin((-1, w)); d['h(w)=w'] = vec(H*Mx(w)) == w
        d['h(s_j)=s_j'] = all(vec(H*Mx(z)) == z for z in s)
        d['h(u)=u'] = vec(H*Mx(u)) == u
        rows2.append((tag, name(m), colour(m), name(m2), colour(m2), signs(m)[4], signs(m2)[4], d, rr_))
for tag in ("updown", "pi"):
    sigs = {}
    for r_ in rows2:
        if r_[0] != tag: continue
        k = json.dumps(r_[7], default=str, sort_keys=True); sigs.setdefault(k, []).append((r_[1] + str(r_[2]), r_[3] + str(r_[4]), r_[5], r_[6]))
    say(f"\n{tag}: m -> partner; classes of h = g_partner g_m^-1: {len(sigs)}")
    for k, v in sigs.items(): say("  ", len(v), "cases e.g.", v[:3], "->", k)
# all reflections: root
for r_ in rows2:
    if r_[8] is not None and r_[0] == "updown": say("  updown reflection", r_[1], r_[2], "root", r_[8][0], "norm", r_[8][1]); break
# ---------- 2c. structure of h: unipotent? image plane, common isotropic vector
say("\n=== 2c. structure of h_(beta',beta) = g_beta' g_beta^-1")
I12 = sp.eye(N)
ref = order4[0]  # beta_0 side: nuc? first by sort is d; use nuc explicitly
ref = [m for m in order4 if name(m) == 'nuc'][0]
planes = {}
for m in order4:
    if m is ref: continue
    H = Gs[tuple(m)]*Gi[tuple(ref)]
    D = H - I12
    planes[(name(m), colour(m))] = (D, D.rank(), (D*D).rank(), (D*D*D).rank())
say("ranks of (h-1), (h-1)^2, (h-1)^3 for h = g_m g_nuc^-1 over the 15 others:", sorted({(v[1], v[2], v[3]) for v in planes.values()}))
# common isotropic vector: intersect column spaces
cols = None
for key, (D, rk, _, _) in planes.items():
    cs = D.columnspace()
    B = sp.Matrix.hstack(*cs)
    if cols is None: cols = B
    else:
        # intersection of column spaces of cols and B
        M = sp.Matrix.hstack(cols, -B)
        ns = M.nullspace()
        if not ns: cols = sp.zeros(N, 0); break
        newc = [cols*v[:cols.shape[1], :] for v in ns]
        cols = sp.Matrix.hstack(*newc)
        cs2 = cols.columnspace(); cols = sp.Matrix.hstack(*cs2) if cs2 else sp.zeros(N, 0)
say("dimension of the intersection of the 15 image planes:", cols.shape[1])
if cols.shape[1] >= 1:
    a_ = vec(cols[:, 0]); 
    # scale to integer
    from math import gcd
    dens = [x.denominator for x in a_]; L = 1
    for d_ in dens: L = L*d_//gcd(L, d_)
    a_ = tuple(x*L for x in a_)
    g_ = 0
    for x in a_: g_ = gcd(g_, int(x))
    a_ = tuple(x/g_ for x in a_)
    say("common vector a =", fmt(a_), "; <a,a> =", ip(a_, a_), "; desc:", short(desc(a_)), "; <a,w> =", ip(a_, w), "; <a,u> =", ip(a_, u), "; <a,tau_j> =", [str(ip(a_, z)) for z in tau], "; <a,s_j> =", [str(ip(a_, z)) for z in s])
    RES['a'] = fmt(a_)
    # test Eichler form for pair nuc -> ec
    for tgt in ('ec', 'uc'):
        m2 = [m for m in order4 if name(m) == tgt][0]
        H = Gs[tuple(m2)]*Gi[tuple(ref)]; D = H - I12
        # b: choose x0 with <x0,a>=1 : x0 = n_j/...; b = D x0 + <x0,b>a ... use image
        import itertools as it
        A_ = Mx(a_)
        x0 = None
        for cand in [n[0], n[1], tau[0], tau[3], w, u]:
            if ip(cand, a_) != 0: x0 = cand; break
        c0 = ip(x0, a_)
        Dx = vec(D*Mx(x0))
        # Eichler: h x = x + <x,a> b - <x,b> a - 1/2 <b,b><x,a> a ; image plane = span(a,b). Try b = Dx / c0 + k a, <b,a>=0
        b_ = tuple(q/c0 for q in Dx)
        say(f"  pair nuc -> {tgt}: <D x0,a> =", ip(Dx, a_), "(0 for a transvection with isotropic a); trial b =", short(desc(b_)), "; <b,b> =", ip(b_, b_), "; <b,a> =", ip(b_, a_))
        # check formula on all basis vectors with b adjusted: b' = b + k a so <x0,b'> consistent
        ok = None
        for kk in range(-40, 41):
            bb = lin((1, b_), (kk, a_))
            good = True
            for j in range(1, N+1):
                x = e(j); hx = vec(H*Mx(x))
                f = lin((1, x), (ip(x, a_), bb), (-ip(x, bb), a_), (-Fr(1, 2)*ip(bb, bb)*ip(x, a_), a_))
                if f != hx: good = False; break
            if good: ok = kk; break
        say("   Eichler transvection form E(a,b) with b = trial + k a, k =", ok)
        if ok is not None:
            bb = lin((1, b_), (ok, a_))
            say("   b =", short(desc(bb)), "; <b,b> =", ip(bb, bb), "; <b,w> =", ip(bb, w), "; <b,u> =", ip(bb, u), "; b - (mult) ...", fmt(bb))
            RES[f'b_{tgt}'] = fmt(bb)
# the linear structure: g_beta(x) = -w0(x) - <x,beta> A on E8, A = w + P (null); so g_beta' = g_beta - (<.,beta'-beta>) A on E8 span
A_ = lin((1, w), (1, P_))
say("A = w + P: <A,A> =", ip(A_, A_), "(null); a = -A:", lin((-1, A_)) == a_ if cols.shape[1] >= 1 else None)
okl = True
for m in order4:
    be = ext(tuple(-x for x in m)); gg = gfun[tuple(m)]
    for r in R8:
        x = ext(r)
        if gg(x) != lin((-1, word(w0, x)), (-ip(x, be), A_)): okl = False
say("g_beta(x) = -w0(x) - <x,beta> A for all 240 roots x and all 16 beta:", okl)
# h as product of two reflections and b = +- g_ref(beta'-beta) mod a
for tgt in ('ec', 'uc', 'd', 'u'):
    m2 = [m for m in order4 if name(m) == tgt][0]
    H = Gs[tuple(m2)]*Gi[tuple(ref)]
    be0 = ext(tuple(-x for x in ref)); be2 = ext(tuple(-x for x in m2))
    db_ = lin((1, be2), (-1, be0)); gdb = gfun[tuple(ref)](db_)
    found = None
    for sgn_ in (1, -1):
        for kk in range(-3, 4):
            b0 = lin((sgn_, gdb), (kk, a_))
            if ip(b0, a_) == 0 and ip(b0, b0) == 2:
                if all(x.denominator == 1 for x in b0):
                    def rm(r): return sp.Matrix(N, N, lambda i, j: reflv(r, e(j+1))[i])
                    for k2 in range(-3, 4):
                        b1 = lin((1, b0), (k2, a_))
                        if rm(b1)*rm(b0) == H: found = (sgn_, kk, k2, 'r_{b+k2 a} r_b')
    say(f"  nuc -> {tgt}: g_nuc(beta'-beta) = ", short(desc(gdb)), "; norm", ip(gdb, gdb), "; h = product of two root reflections of that form:", found)
# k = g_beta^{-1} g_beta' on the E8 side
say("\n--- k = g_beta^-1 g_beta' (acts on the copies' side): invariants")
for tgt in ('ec', 'uc', 'u', 'd'):
    m2 = [m for m in order4 if name(m) == tgt][0]
    K = Gi[tuple(ref)]*Gs[tuple(m2)]; D = K - I12
    pres = all(all(v == 0 for v in list(K*Mx(e(k_)))[8:]) for k_ in range(1, 9))
    say(f"  k(nuc <- {tgt}): rank(k-1) =", D.rank(), "; rank (k-1)^2 =", (D*D).rank(), "; preserves E8 span:", pres, "; k(n_j) = n_j:", all(K*Mx(z) == Mx(z) for z in n), "; k(tau_j)=tau_j:", all(K*Mx(z) == Mx(z) for z in tau), "; k(u) =", short(desc(vec(K*Mx(u)))), "; k(w) = w:", vec(K*Mx(w)) == w)
# ---------- 3. forward and backward links under g^-1
say("\n=== 3. g_beta^{-1} of the forward links n_j and backward links -n_j")
inv_rows = []
for m in order4:
    Gv = Gi[tuple(m)]
    ims = [vec(Gv*Mx(z)) for z in n]
    ds = [desc(x) for x in ims]
    inv_rows.append((name(m), colour(m), signs(m)[4], ds))
    say(f"  beta=-{name(m)}{colour(m)} s_4={signs(m)[4]:+d}: g^-1(n_1):", short(ds[0]), "| norms", [ip(x, x) for x in ims][:1])
RES['inv_links'] = [(a, str(b), c, [short(d) for d in ds]) for a, b, c, ds in inv_rows]
# time vector coefficient: g^{-1}(n_j) = c w + E8 part ? links of the decomposition; show for one in each class
for m in (mP_ := [m for m in order4 if signs(m)[4] == -1][0], [m for m in order4 if signs(m)[4] == 1][0]):
    gw = vec(Gi[tuple(m)]*Mx(w)); say("  class s_4 =", signs(m)[4], ": g^-1(w):", short(desc(gw)), "; <g^-1 w, u> =", ip(gw, u), "; <g^-1 w, e_4> =", ip(gw, eps[4]))
say("  (dec gives link coefficients c_j in x = E8 part + sum c_j n_j; time coefficient = c for g^-1 n_j with c = (1,1,1,1)?)")
# compare class +: g^-1(n_j) vs class -: g'^-1(n_j): relation?
mP = [m for m in order4 if signs(m)[4] == -1][0]; mM = [m for m in order4 if signs(m)[4] == 1][0]
for j in range(4):
    xP = vec(Gi[tuple(mP)]*Mx(n[j])); xM = vec(Gi[tuple(mM)]*Mx(n[j]))
    say(f"  j={j+1}: g_+^-1(n_j) + g_-^-1(n_j) =", short(desc(lin((1, xP), (1, xM)))), "; difference: ", short(desc(lin((1, xP), (-1, xM)))))
# E8 part vs tau_j -type and the 'taus'
for m in (mP, mM):
    say(" class", name(m), ": E8 part of g^-1(n_j) pairing with E8 roots? is E8 part a root of E8 (norm)?")
    for j in range(4):
        x = vec(Gi[tuple(m)]*Mx(n[j])); c, r8 = dec(x)
        say(f"   j={j+1}: links {[str(z) for z in c]}, |E8 part|^2 = {ip(ext(r8), ext(r8))}, E8 part = (sum over tau) + rest as above; <E8part, u> = {ip(ext(r8), u)}, <E8part, eps_4> = {ip(ext(r8), eps[4])}")
# ---------- 4. e_4
say("\n=== 4. e_4 = eps_4")
say("<eps_a, u> for a=0..4:", [str(ip(eps[a], u)) for a in range(5)], "; <eps_a, tau_j>:", [[str(ip(eps[a], z)) for z in tau] for a in range(5)])
say("|u|^2 =", ip(u, u), "; |eps_4|^2 =", ip(eps[4], eps[4]))
projt = [ip(eps[4], z) for z in tau]; rem = ip(eps[4], eps[4]) - sum(q*q for q in projt)
say("e_4 projected on span(tau): coefficients", [str(q) for q in projt], "; remainder norm^2", rem)
say("is e_4 a multiple of u?", all(ip(eps[4], z) * ip(u, u) == ip(u, z) * ip(eps[4], u) for z in tau) and rem == 0)
# v + pi(v) as E8 vectors vs s_4 e_4 : the D5-part and the copy-part
for m in order4[:3]:
    sm = lin((1, ext(m)), (1, partner(m)))
    say(" ", name(m), colour(m), "v+pi(v) = s4 e4 + 2*(copy part):", "D5 part == s4*eps4:", lin((1, sm), (-signs(m)[4], eps[4])) == tuple(x*0 for x in sm) or "diff = " + fmt(lin((1, sm), (-signs(m)[4], eps[4]))), "; <v+pi v, u> =", ip(sm, u))
for m in order4:
    pass
say("g_beta(e_4) for each beta = -m: link part and E8 part (formula: g(e4) = -w0(e4) - <e4,beta>(w+P)):")
for m in order4:
    gg = gfun[tuple(m)]; be = ext(tuple(-x for x in m)); ge = gg(eps[4])
    form = lin((-1, word(w0, eps[4])), (-ip(eps[4], be), lin((1, w), (1, P_))))
    say(f"  {name(m)}{colour(m)} s_4={signs(m)[4]:+d}: <e4,beta>={ip(eps[4], be)}, formula holds: {form == ge}, g(e4): {short(desc(ge))}, <g e4,w> = {ip(ge, w)}")
say("  w0(e4) = e4?", word(w0, eps[4]) == eps[4], "; w0(u) =", short(desc(word(w0, u))), "; w0(e4) detail:", short(desc(word(w0, eps[4]))))
say("\nT3(m)+T3(pi m) = -s_4(m)/2 and Y(m)+Y(pi m) = s_4(m)/2 on all 16:", all(T3(m) + T3(as_member(partner(m))) == Fr(-signs(m)[4], 2) and Y(m) + Y(as_member(partner(m))) == Fr(signs(m)[4], 2) for m in members4))
say("e_4 = -u exactly (as vectors of E8 x Q):", eps[4] == lin((-1, u)))
say("g_beta(s_4(m) e_4) has time part +1/2 w for all 16:", all(Fr(dec(gfun[tuple(m)](lin((signs(m)[4], eps[4]))))[0][0]) == Fr(1, 2) for m in members4))
say("g_beta(x) - g_beta'(x) = <x, beta'-beta> A on every E8 vector: shown by the formula check above")
open('<local-path>', 'w').write("\n".join(out) + "\n")
json.dump(RES, open('<local-path>', 'w'), default=str, indent=1)
