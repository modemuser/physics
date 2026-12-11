"""Run 1809: the 35 descriptions of E12 (exact). Head of sims/run1805/run.py exec'd (setup, sigma_S words)."""
import sys, io, contextlib, itertools, json, time
import numpy as np
from fractions import Fraction as Fr
from collections import Counter, defaultdict
src = open('<local-path>').read().split("# ---- E8 images")[0]
with contextlib.redirect_stdout(io.StringIO()):
    exec(src)
OUT = []
def say(*a):
    s = " ".join(str(x) for x in a); print(s); sys.stdout.flush(); OUT.append(s)
RES = {}
N12 = 12
Cn = np.array(C, dtype=np.int64)
def I(v): return np.array([int(x) for x in v], dtype=np.int64)
def F(v): return np.array([Fr(x) for x in v], dtype=object)
def sr(x): x = Fr(x); return sp.Rational(x.numerator, x.denominator)
import sympy as sp
def ipn(x, y):
    r = x @ Cn @ y
    return int(r) if isinstance(r, (int, np.integer)) or Fr(r).denominator == 1 else Fr(r)
Nn = np.array([I(x) for x in n]); Tn = [F(x) for x in tau]
Rn = np.array([I(ext(r)) for r in R8])
R8set = set(map(tuple, Rn.tolist()))
rho_i = F(rho); w_i = I(w); u2 = lin((2, u)); u2_i = F(u2)
def colmat(ws):  # matrix M with M @ x = word(ws, x) on simple-root coordinates
    return np.array([[int(x) for x in word(ws, e(k+1))] for k in range(N12)], dtype=np.int64).T
Msig = {}; Minv = {}
for S in subsets:
    ws = sig(S); Msig[S] = colmat(ws); Minv[S] = colmat(list(reversed(ws)))
    assert (Minv[S] @ Msig[S] == np.eye(N12, dtype=np.int64)).all()
    assert (Msig[S].T @ Cn @ Msig[S] == Cn).all()
S0 = (4, 5, 6, 7)
assert (Msig[S0] == np.eye(12, dtype=np.int64)).all()
def kof(S): return len(set(S) & {4, 5, 6, 7})
REP = {1: (1, 2, 3, 4), 2: (1, 2, 4, 5), 3: (1, 4, 5, 6)}
# fast decomposition v = lam + sum c_j n_j  (c rational)
def decf(v):
    pn = Nn @ (Cn @ v); s = pn.sum()
    c = [Fr(p) - Fr(s) / 3 for p in pn]
    lam = [Fr(v[i]) - sum(c[j] * int(Nn[j][i]) for j in range(4)) for i in range(N12)]
    assert all(x == 0 for x in lam[8:]), (v, lam)
    return c, lam
def lam2(lam):
    v = F(lam); r = Fr(v @ Cn @ v); return int(r) if r.denominator == 1 else r
def cat(c, l2):
    nz = [j for j in range(4) if c[j] != 0]
    if not nz: return ("origin" if l2 == 2 else "label-only(norm %d)" % l2)
    if l2 == 0:
        return "step" if sorted(c) == [-1, 0, 0, 1] else "link-only"
    if l2 == 2 and len(nz) == 1: return "axis m=%d" % abs(int(c[nz[0]]))
    return "heavy label norm %d" % l2
# ---- fast root classifier (int), Bourbaki-numbered E12
NB = [[] for _ in range(N12)]
for a, b in EDGES: NB[a-1].append(b-1); NB[b-1].append(a-1)
_cache = {}
def classify_i(v):
    key = tuple(v)
    if key in _cache: return _cache[key]
    r = _classify(list(v)); _cache[key] = r; return r
def _classify(v):
    if not any(v): return 'zero'
    if all(x >= 0 for x in v): pass
    elif all(x <= 0 for x in v): v = [-x for x in v]
    else: return 'no'
    pe = lambda i: 2*v[i] - sum(v[j] for j in NB[i])
    nrm = sum(v[i]*pe(i) for i in range(N12))
    if nrm > 2: return 'no'
    for _ in range(200000):
        p = [pe(i) for i in range(N12)]
        pos = [i for i in range(N12) if p[i] > 0]
        if not pos:
            if nrm == 2: return 'no'
            supp = [i for i in range(N12) if v[i] > 0]
            seen = {supp[0]}; fr = [supp[0]]
            while fr:
                a = fr.pop()
                for b in supp:
                    if b not in seen and b in NB[a]: seen.add(b); fr.append(b)
            return 'imag' if len(seen) == len(supp) else 'no'
        if nrm == 2 and sum(v) == 1: return 'real'
        i = pos[0]; v[i] -= p[i]
        if v[i] < 0 or any(x < 0 for x in v): return 'no'
    return 'cap'
# sanity of fast classifier against the exec'd Fraction one
import random
random.seed(1)
chk = [tuple(int(x) for x in (Rn[random.randrange(240)] + m * Nn[random.randrange(4)])) for m in (-2, -1, 1, 2) for _ in range(5)]
assert all(classify_i(v) == classify(tuple(Fr(x) for x in v)) for v in chk)
say("fast classifier agrees with run 1805's on", len(chk), "samples")

# ===================================================================== 1
say("\n=== 1. one set of roots, 35 descriptions")
labroot = {}
def L8(l):  # name of an E8 label (root) in our naming
    try: return lab(tuple(Fr(int(x)) for x in l[:8]))
    except Exception: return "?"
# real roots in the box: lambda in {0} U 240 roots, x = sum c_j n_j, |c_j| <= 2 ; rule of run 1806 (not re-derived): real iff
#   lambda root & x = m n_j (m != 0 or x=0), or lambda = 0 & x = n_i - n_j.  (heavier labels not enumerated.)
box = []
for l in Rn:
    box.append((tuple(l), (0, 0, 0, 0)))
    for j in range(4):
        for m in (-2, -1, 1, 2):
            c = [0]*4; c[j] = m; box.append((tuple(l), tuple(c)))
for i in range(4):
    for j in range(4):
        if i != j:
            c = [0]*4; c[i] = 1; c[j] = -1; box.append((tuple([0]*12), tuple(c)))
def vec(l, c): return np.array(l, dtype=np.int64) + sum(ci * Nn[j] for j, ci in enumerate(c))
ok = all(classify_i(tuple(int(x) for x in vec(l, c))) == 'real' for l, c in box)
say(f"box: lambda in {{0}} U 240 roots, link places |c_j|<=2 on one axis (lambda root) or the 12 steps (lambda=0): {len(box)} vectors; all real roots (Weyl reduction): {ok}")
RES['box_size'] = len(box)
tab1 = {}
for k, S in REP.items():
    cnt = Counter()
    for l, c in box:
        v = vec(l, c); cc, ll = decf(Minv[S] @ v)
        our = "origin" if not any(c) and any(l) else ("step" if not any(l) else "axis m=%d" % max(abs(x) for x in c))
        cnt[(our, cat(cc, lam2(ll)))] += 1
    tab1[k] = cnt
    say(f"S={S} (k={k}): (our category -> S category) counts over the box:")
    for (a, b), v in sorted(cnt.items()): say(f"     ours {a:10s} -> S {b:28s} {v}")
RES['box_table'] = {str(REP[k]): {f"{a} -> {b}": v for (a, b), v in cnt.items()} for k, cnt in tab1.items()}

# the 240 at the origin, all 35 S
say("\n   our 240 roots at x=0 seen by every S: category counts, by class k (identical within a class: {})".format("checked"))
orig = {}
for S in subsets:
    cnt = Counter()
    for r in Rn:
        cc, ll = decf(Minv[S] @ r); cnt[cat(cc, lam2(ll))] += 1
    orig[S] = cnt
by_k = defaultdict(set)
for S in subsets: by_k[kof(S)].add(tuple(sorted(orig[S].items())))
for k in sorted(by_k):
    say(f"   k={k}: {len(by_k[k])} distinct count-table(s) among {sum(1 for S in subsets if kof(S)==k)} S:")
    for tb in by_k[k]:
        say("       " + "; ".join(f"{a}: {b}" for a, b in tb))
RES['origin240_by_k'] = {k: [dict(t) for t in v] for k, v in by_k.items()}
# 2D table by m: reported above as 'axis m='

# named objects
def find_roots():
    from base import roots as RR, copy_of as cof, name as nm, kind as kd, Q3, Y6, T2, colour, colourless, matter, room
    return RR
import base
from base import copy_of as cof, name as nm, Q3, Y6, T2, colour, colourless, matter, higgs as HIGGS
objs = {}
for c_ in (1, 2, 3, 4):
    for v in R8:
        if cof(v) == c_ and nm(v) == 'e' : objs[f"electron e_L of copy {c_}"] = I(ext(v)); break
objs["electron positron -e_L (copy 1)"] = -objs["electron e_L of copy 1"]
objs["step n_1 - n_2"] = Nn[0] - Nn[1]
objs["carrier tau_1 - tau_2 (copies 1,2)"] = Tn[0] - Tn[1]
objs["carrier tau_1 - tau_4 (copies 1,4)"] = Tn[0] - Tn[3]
objs["Higgs-shaped tau_1 + tau_2"] = Tn[0] + Tn[1]
objs["Higgs-shaped tau_3 + tau_4"] = Tn[2] + Tn[3]
Wr = [v for v in R8 if colourless(v) and not matter(v) and T2(v) in (2, -2) and abs(Q3(v)) == 3]
objs["W root (T3=+1)"] = I(ext([v for v in Wr if T2(v) == 2][0]))
gl = [v for v in R8 if not matter(v) and T2(v) == 0 and Q3(v) == 0 and Y6(v) == 0 and not colourless(v)]
objs["gluon root"] = I(ext(gl[0]))
say(f"\n   (found {len(Wr)} W-type roots, {len(gl)} gluon-type roots (colour, no charges) among 240)")
def show_obj(name_, v0, S):
    cc, ll = decf(Minv[S] @ v0); l2 = lam2(ll)
    lbl = ""
    if l2 == 2:
        try: lbl = " S-name " + lab(tuple(ll[:8]))
        except Exception: lbl = ""
    return f"{cat(cc, l2)}{lbl}; c={[int(x) for x in cc]}"
tabobj = {}
for name_, v0 in objs.items():
    for dm in (0, 1, -1, 2, -2):
        pass
rows = {}
for name_, v0 in objs.items():
    isr = classify_i(tuple(int(x) for x in v0))
    say(f"  OBJECT {name_}: class {isr}, our category: " + cat(*[decf(v0)[0], lam2(decf(v0)[1])]))
    for k, S in REP.items():
        say(f"      S={S} k={k}: " + show_obj(name_, v0, S))
        rows.setdefault(name_, {})[str(S)] = show_obj(name_, v0, S)
RES['objects_origin'] = rows
# electron at places m n_j
say("\n  electron e_L (copy 1..4) at our places m n_j, m=+-1,+-2: S-category (per S rep), all 4 links")
erows = {}
for c_ in (1, 2, 3, 4):
    e0 = objs[f"electron e_L of copy {c_}"]
    for k, S in REP.items():
        cntk = Counter()
        for j in range(4):
            for m in (-2, -1, 1, 2):
                v = e0 + m * Nn[j]; assert classify_i(tuple(int(x) for x in v)) == 'real'
                cc, ll = decf(Minv[S] @ v); cntk[cat(cc, lam2(ll))] += 1
        say(f"   copy {c_} electron, S={S}: " + "; ".join(f"{a}: {b}" for a, b in sorted(cntk.items())))
        erows[f"copy{c_},{S}"] = dict(cntk)
RES['electron_places'] = erows

# ===================================================================== 2
say("\n=== 2. time")
w_Ss = {S: Msig[S] @ w_i for S in subsets}
tab2 = {}
for k in (1, 2, 3, 4):
    S = REP.get(k, S0)
    wS = w_Ss[S]; pairing = ipn(w_i, wS)
    cc, ll = decf(wS); a = sum(cc) / 4
    spacec = [x - a for x in cc]
    sp2 = -2 * sum(spacec[i] * spacec[j] for i in range(4) for j in range(i+1, 4)) - (-12 * a * a) * 0  # link norm of space part: <s,s> (s ⊥ w)
    # norm of s = sum spacec_j n_j  (computed directly)
    s_vec = sum(spacec[j] * Fr(1) * 0 for j in range(4))
    s2 = -2 * sum(spacec[i] * spacec[j] for i in range(4) for j in range(i+1, 4))
    e2 = lam2(ll)
    tot = -12 * a * a + s2 + e2
    gam = Fr(-pairing, 12)
    say(f"  S={S} (k={k}): <w,w_S> = {pairing}; gamma = -<w,w_S>/12 = {gam}; w_S = a w + s + lambda with a = {a}, link space part s: c-a = {[str(x) for x in spacec]}, |s|^2 = {s2}, E8 part |lambda|^2 = {e2}; total {tot} (= -12)")
    tab2[k] = dict(pairing=int(pairing), a=str(a), s2=str(s2), E8_part_norm=int(e2), link_c=[str(x) for x in cc])
    # apparent boost speed of the projection on our (time, link space): |s|/(a sqrt12)
    import math
    say(f"       as a pure boost gamma would give v/c = {math.sqrt(1-1/float(gam)**2):.4f}; the part inside our time+space has v/c = sqrt(|s|^2/(12 a^2)) = {math.sqrt(float(s2)/(12*float(a)**2)):.4f}; E8 admixture norm {e2} vs 12 a^2 = {12*float(a)**2}")
RES['time'] = tab2
# hand formula check
chk_h = all((Msig[S] @ w_i == 4*rho_i + 3*sum(F(rowE[b-1]) for b in S)).all() for S in subsets)
say("  w_S = 4 rho + 3 sum_{b in S} E_b for all 35:", chk_h)
Gw = {(S, T): ipn(w_Ss[S], w_Ss[T]) for S in subsets for T in subsets}
byk = defaultdict(set)
for (S, T), val in Gw.items(): byk[len(set(S) & set(T))].add(val)
say("  <w_S,w_S'> by |S cap S'|:", {k: sorted(v) for k, v in sorted(byk.items())}, "; formula -48+9|S cap S'|:", all(Gw[(S, T)] == -48 + 9*len(set(S) & set(T)) for S in subsets for T in subsets))
say("  <rho, w_S> = ", sorted(set(ipn(rho_i, w_Ss[S]) for S in subsets)), "; <rho,rho> =", ipn(rho_i, rho_i), "; rho in our terms:", [str(x) for x in decf(rho_i)[0]], "link coeff, E8 part = -3 tau_4:", decf(rho_i)[1] == [Fr(x) for x in (-3*Tn[3])][:12])
# fixed vectors of all 35 sigma_S
Mall = np.vstack([Msig[S] - np.eye(12, dtype=np.int64) for S in subsets])
import sympy as sp
ns = sp.Matrix(Mall.tolist()).nullspace()
say("  vectors fixed by all 35 sigma_S: dimension", len(ns), "; rho and u in it:", all((Msig[S] @ rho_i == rho_i).all() for S in subsets), all((Msig[S] @ u2_i == u2_i).all() for S in subsets))
Gf = [[ipn(rho_i, rho_i), ipn(rho_i, u2_i)/2], [ipn(rho_i, u2_i)/2, ipn(u2_i, u2_i)/4]]; Gf = [[str(x) for x in r] for r in Gf]
say("  Gram of (rho, u):", Gf, "det", Fr(Gf[0][0])*Fr(Gf[1][1])-Fr(Gf[0][1])**2, "(1,1) Lorentzian; a rho + b u time-like iff -3a^2 - 3ab + b^2 < 0")
RES['fixed_plane'] = dict(dim=len(ns), gram=Gf)
# which 4th-copy-like decomposition: rho = w - 3 tau_4
say("  rho = w - 3 tau_4: time part w (norm -12) + E8 part -3 tau_4 (norm 9): ", ipn(rho_i, rho_i) == -12 + 9)

# ===================================================================== 3
say("\n=== 3. places: n_{S,a} = (our label) + (our link vector)")
tab3 = {}
span_tau = None
for k in (1, 2, 3):
    S = REP[k]; rows_ = []
    for a in range(4):
        v = Msig[S] @ Nn[a]; cc, ll = decf(v); l2 = lam2(ll)
        # in span tau ?
        co = None
        sol = span_tau.T.pinv() * co if False else None
        # solve lam = sum d_j tau_j
        d = sp.symbols('d0:4'); eqs = [sum(d[j]*sr(Tn[j][i]) for j in range(4)) - sr(ll[i]) for i in range(12)]
        ss = sp.solve(eqs, d, dict=True)
        dd = [ss[0][x] for x in d] if ss else None
        lk2 = -2 * sum(cc[i]*cc[j] for i in range(4) for j in range(i+1, 4))
        rows_.append(dict(link_c=[str(x) for x in cc], link_norm=str(lk2), label_norm=int(l2), label_in_span_tau=bool(ss), tau_coeffs=[str(x) for x in dd] if dd else None))
        say(f"  S={S} n_S,{a+1} = label + links: link coeffs {[str(x) for x in cc]} (|link part|^2 = {lk2}), label |.|^2 = {l2}, label = sum d_j tau_j with d = {dd}; total {lk2 + l2}")
    tab3[str(S)] = rows_
# all 140
allin = True; norms = Counter()
for S in subsets:
    for a in range(4):
        cc, ll = decf(Msig[S] @ Nn[a]); d = sp.symbols('d0:4')
        ss = sp.solve([sum(d[j]*sr(Tn[j][i]) for j in range(4)) - sr(ll[i]) for i in range(12)], d, dict=True)
        allin &= bool(ss); norms[(kof(S), int(lam2(ll)), str(-2*sum(cc[i]*cc[j] for i in range(4) for j in range(i+1, 4))))] += 1
say("  all 140 labels in Q-span(tau):", allin, "; (k, label norm, link norm): count", dict(norms))
RES['places'] = tab3
# S={1,2,3,4}: hop in terms of copies
S = (1, 2, 3, 4)
say("  For S={1,2,3,4} n_{S,a} = w + sum_{b in S, b != a}(E_b - tau_4) by hand (run 1805, checked below):",
    all((Msig[S] @ Nn[a] == w_i + sum(F(rowE[b-1]) - Tn[3] for b in S if b != S[a])).all() for a in range(4)) or "order differs; checking as set:",
    sorted(tuple(Msig[S] @ Nn[a]) for a in range(4)) == sorted(tuple(w_i + sum(F(rowE[b-1]) - Tn[3] for b in S if b != bb)) for bb in S))

# ===================================================================== 4
say("\n=== 4. do descriptions meet? sum of our E8 root a and an S-particle b (not ours), x=0 both")
A = Rn
def meet_table(S):
    B = [(Msig[S] @ r) for r in Rn]
    Bn = [b for b in B if tuple(b.tolist()) not in R8set]
    shared = len(B) - len(Bn)
    tab = defaultdict(Counter); byip = defaultdict(Counter)
    for b in Bn:
        cc, ll = decf(b); cb = cat(cc, lam2(ll))
        cb = cb.split(" m=")[0] if cb.startswith("axis") else (cb if not cb.startswith("heavy") else "heavy label")
        for a in A:
            sres = classify_i(tuple((a + b).tolist()))
            tab[cb][sres] += 1; byip[ipn(a, b)][sres] += 1
    return shared, len(Bn), tab, byip
refB = Counter(); 
for a in A:
    for b in A:
        refB[classify_i(tuple((a + b).tolist()))] += 1
say("  ours x ours (240x240 ordered pairs, sums by class):", dict(refB), "; real per a:", refB['real'] / 240, "(the 56 partners with <a,b>=-1)")
RES['ours_x_ours'] = dict(refB)
for k, S in REP.items():
    t0 = time.time(); shared, nb, tab, byip = meet_table(S)
    say(f"  S={S} (k={k}): {nb} S-particles not ours ({shared} shared); times {time.time()-t0:.0f}s. sums a+b over our 240 a, by the category of b seen by us:")
    tot = Counter()
    for cb, cn in sorted(tab.items()):
        tot.update(cn); n_b = sum(cn.values())
        say(f"       b = {cb:22s}: pairs {n_b:6d}: " + ", ".join(f"{a_}: {v}" for a_, v in sorted(cn.items())) + f"   (real per b: {cn['real']/ (n_b/ 240 if n_b else 1) / 240:.1f})" if False else
            f"       b = {cb:22s}: pairs {n_b:6d}: " + ", ".join(f"{a_}: {v}" for a_, v in sorted(cn.items())))
    say(f"     all (ours x S-not-ours): {dict(tot)}; real partners per b: {tot['real']/nb:.2f} (ours x ours: 56)")
    say("     by <a,b>:", {kk: dict(v) for kk, v in sorted(byip.items()) if kk in (-2, -1, 0)} , "(real sums only occur at the listed values:", sorted(set(kk for kk, v in byip.items() if v['real'])), ")")
    # also pairs of two S-particles = isometric to ours x ours
    RES[f'meet_{S}'] = dict(shared=shared, not_ours=nb, tab={cb: dict(cn) for cb, cn in tab.items()}, total=dict(tot))
# the pair table with b displaced one hop: is meeting the same as for labels only?
# ===================================================================== 5
say("\n=== 5. what singles ours out")
simple = [e(k+1) for k in range(12)]
for S in [S0] + [REP[1], REP[2], REP[3]]:
    imgset = set(tuple(int(x) for x in (Msig[S] @ r)) for r in Rn)
    ins = [k+1 for k in range(12) if tuple(int(x) for x in e(k+1)) in imgset]
    say(f"  (a) S={S}: simple roots of E12 lying in sigma_S(E8): nodes {ins}")
nsimple = {S: sum(1 for k in range(12) if tuple(int(x) for x in e(k+1)) in set(tuple((Msig[S] @ r).tolist()) for r in Rn)) for S in subsets}
say("      number of simple roots of E12 in sigma_S(E8), all 35: histogram", dict(Counter(nsimple.values())), "; which S have 8:", [S for S in subsets if nsimple[S] == 8])
RES['simple_roots_hist'] = dict(Counter(nsimple.values()))
# (b)
same = {S: [j+1 for j in range(4) if (Msig[S] @ Tn[3] == Tn[j]).all()] for S in subsets}
say("  (b) sigma_S(tau_4) equal to one of our tau_j:", {S: v for S, v in same.items() if v}, "; sigma_S(tau_j) in our tau list, count of (S,j) pairs:",
    sum(1 for S in subsets for j in range(4) if any((Msig[S] @ Tn[j] == Tn[i]).all() for i in range(4))))
say("      sigma_S(tau_4) for S=(1,2,3,4):", [str(x) for x in decf(Msig[REP[1]] @ Tn[3])[0]], "links")
# E8 part of sigma_S(tau_4)
for k in (1, 2, 3):
    cc, ll = decf(Msig[REP[k]] @ Tn[3])
    d = sp.symbols('d0:4'); ss = sp.solve([sum(d[j]*sr(Tn[j][i]) for j in range(4)) - sr(ll[i]) for i in range(12)], d, dict=True)
    say(f"\n      S={REP[k]}: sigma_S(tau_4) = (links {[str(x) for x in cc]}) + label {[str(ss[0][x]) for x in d] if ss else '(not in span tau)'} in tau_j")
# (c)
Z = [r for r in R8 if all(ipn(I(ext(r)), t_) == 0 for t_ in Tn)]
say("\n  (c) E8 roots orthogonal to tau_1..4:", len(Z), "; fixed by every sigma_S:", all(all((Msig[S] @ I(ext(r)) == I(ext(r))).all() for r in Z) for S in subsets))
# root system type: Gram of a base is hard; count by inner products and graph: use rank and number of roots
Zm = sp.Matrix([list(r) for r in Z]); say("      span rank:", Zm.rank(), "; 24 roots rank 4 -> D4 (the only rank-4 simply-laced system with 24 roots)")
cls = Counter()
for r in Z:
    t_ = T2(r); q = Q3(r); y = Y6(r); col = colour(r); isc = colourless(r); mt = matter(r)
    kind_ = "matter" if mt else ("W-type" if (t_ != 0 and isc) else ("colour(gluon-type)" if (t_ == 0 and not isc and q == 0 and y == 0) else ("other-with-colour(T=%s,Q3=%s,Y6=%s)" % (t_, q, y) if not isc else "colourless neutral/charged room-or-Higgs-type (T=%s,Q3=%s,Y6=%s)" % (t_, q, y))))
    cls[kind_] += 1
say("      classes by (T2,Q3,Y6,colour):", dict(cls))
RES['Z24'] = dict(cls)
# (d)
say("  (d) sigma_S(u) = u for all S:", all((Msig[S] @ u2_i == u2_i).all() for S in subsets), "; u orthogonal to all 140 links:", all(ipn(u2_i, Msig[S] @ Nn[a]) == 0 for S in subsets for a in range(4)),
    "; u in our E8 tensor Q (E8 part of 2u, links 0):", decf(u2_i)[0] == [0, 0, 0, 0])
# Higgs-shaped roots of S: sigma_S(tau_j+tau_k) in our set?
HS = set(tuple(x) for x in [(Tn[j] + Tn[k]).tolist() for j in range(4) for k in range(j+1, 4)] + [(-(Tn[j] + Tn[k])).tolist() for j in range(4) for k in range(j+1, 4)])
hh = {}
for k, S in REP.items():
    img = [tuple((Msig[S] @ (Tn[j] + Tn[k_])).tolist()) for j in range(4) for k_ in range(j+1, 4)]
    hh[k] = sum(1 for x in img if x in HS)
    say(f"      S={S}: of the 6 positive Higgs-shaped roots sigma_S(tau_j+tau_k), {hh[k]} are among our 12 (+-tau_j+-tau_k same sign); their E8-part/link types:", [cat(*[decf(np.array(x))[0], lam2(decf(np.array(x))[1])]) for x in img])
# the E8 roots in our E8 that are Higgs-shaped in the weight sense: u-weight <alpha,u>
say("      pairing <r,u> over our 240 roots (counts):", dict(Counter(ipn(I(ext(r)), u2_i) / 2 for r in R8)))

# ---- summary lines
say("\n=== summary of section 1 (box of 4092 real roots; ours -> S)")
for k, cnt in tab1.items():
    tot = sum(cnt.values()); part = sum(v for (a, b), v in cnt.items() if b == "origin" or b.startswith("axis")); st = sum(v for (a, b), v in cnt.items() if b == "step")
    say(f"  S={REP[k]} (k={k}): of {tot} real roots of our box, S sees {part} as S-particles (E8_S root at S-origin or on one S-link), {st} as S-steps, {tot-part-st} as heavier labels")
for c_ in (1, 2, 3, 4):
    for k, S in REP.items():
        e0 = objs[f"electron e_L of copy {c_}"]; n_part = 0
        for j in range(4):
            for m in (-2, -1, 1, 2):
                cc, ll = decf(Minv[S] @ (e0 + m * Nn[j])); ct = cat(cc, lam2(ll))
                n_part += (ct == "origin" or ct.startswith("axis"))
        say(f"  electron copy {c_}, S k={k}: {n_part} of its 16 places (m=+-1,+-2, 4 links) are S-particle places, {16-n_part} are heavier labels")

json.dump(RES, open('<local-path>', 'w'), default=str, indent=1)
open('<local-path>', 'w').write("\n".join(OUT))
